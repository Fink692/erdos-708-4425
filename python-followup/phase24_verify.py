"""Phase 24 rational refinements of the Phase 23 calculator."""

import sys
from functools import cache
from math import perm
import phase23_verify as prev
from phase23_verify import F, fl, nano
from phase23_verify import (
    W,
    prod,
    P,
    polymean,
    geom,
    discrepancy,
    outside_density,
    _label_sets,
)

single_moment = prev.moment


@cache
def moment(a, u, h, labels, H):
    original = single_moment(a, u, h, labels, H)
    m = fl(a) + 1
    r0 = max(2, min(m, fl(a - H / u)))
    best = original
    for r in range(max(2, r0 - 2), min(m, r0 + 4)):
        # Adjacent factorial polynomials meeting the payoff at n and n+1.
        A = (H / u) ** r * prev.sieve(h, labels, m - r)
        B = (H / u) ** (r + 1) * prev.sieve(h, labels, m - r - 1)
        for n in range(max(m, fl((r + 1) * a / r) - 1), fl(r * a / (r - 1)) + 1):
            slope = (n + 1 - a) / perm(n + 1, r) - (n - a) / perm(n, r)
            intercept = (n - a) / perm(n, r) - slope * (n - r)
            if slope >= 0 and intercept >= 0:
                # Discrete second differences of a nonnegative factorial
                # polynomial are nonnegative on all nonnegative integers.
                best = min(best, u * (intercept * A + slope * B))
    return best


original_tuple = prev.anchor_tuple


def geometric_tail(r, h, count=32):
    """Sum r^j h/(h+j), keeping a constant upper bound after count."""
    return sum(r**j * F(h, h + j) for j in range(count)) + r**count * F(
        h, h + count
    ) / (1 - r)


@cache
def finite_tuple(c, H, lo, hi, cap, small=False):
    # Evaluate the longer sum only when its first term can beat the incumbent.
    # This avoids extra arithmetic during
    # the threshold search.
    best = original_tuple(c, H, lo, hi, cap, small)
    for m in (12, 40, 160, 640):
        b = 1 - F(1, m)
        loss = (
            prev.W
            if small == "general"
            else prev.W - (prev.W - hi) * cap / hi
            if small
            else min(prev.W, cap + prev.W * (1 - cap / hi))
        )
        for j in range(1, 17):
            A = 1 - lo + lo * j / 12
            gain = min(lo, lo + A - 1)
            s = A + cap
            D = b * (c - hi - loss) - s
            h = fl(A / cap) + 1
            for e in (F(".001"), F(".01"), F(".04")):
                U = H * (1 + e) / (1 - e)
                if D <= U or not prev.anchor_error_ok(m, prev.ce(D / cap), e):
                    continue
                r = (s + U) / (s + D)
                price = (
                    (1 + e)
                    / (1 - e)
                    * (s + D)
                    / (b * h * gain)
                    * F(h - 1, h) ** (h - 1)
                    * prev.prod(
                        (min(s, i * cap) + U) / (min(s, i * cap) + D)
                        for i in range(1, h + 1)
                    )
                )
                if best is None or price < best:
                    price *= geometric_tail(r, h)
                    if best is None or price < best:
                        best = price
    return best


prev.anchor_tuple = finite_tuple
old_payment = prev.payment


@cache
def clock_payment(k, rate_floor, mu, beta, g, first):
    baseline = old_payment(k, rate_floor, mu, beta, g, first)
    big = first - (k - 1) * rate_floor
    if big <= rate_floor:
        return baseline

    def laplace(y):
        a = F(1) / prev.polymean(k - 1, rate_floor, y)
        t = y + big
        b = F(1) / prev.polymean(k - 1, rate_floor, t)
        v = a - y / t * b
        decay = (
            a * sum(1 / (y + i * rate_floor) for i in range(1, k))
            + big / t**2 * b
            - y / t * b * sum(1 / (t + i * rate_floor) for i in range(1, k))
        )
        return v, decay

    v, _ = laplace(mu)
    best = max(baseline, min(beta, g) * v)
    if g >= beta:
        return best
    pieces = 6
    cap = beta - g
    guard = min(
        (g + cap * i / pieces) * laplace(cap * (i + 1) / pieces)[0]
        for i in range(pieces)
    )
    for z in (mu, mu * F(3, 2), 2 * mu, 3 * mu, 4 * mu):
        v, slope = laplace(z)
        intercept = beta * (v + slope * z)
        best = max(best, min(1, guard / intercept) * (intercept - beta * slope * mu))
    return best


prev.payment = clock_payment

prev.moment = moment


payment = clock_payment


def anchor(c, H, lo, hi, cut, d):
    D = c - hi - W
    E = W - lo
    limits = {}
    # dyadic-ish geometric mesh with outward rational endpoints
    top = cut
    while top > d:
        bot = max(d, top * F(39, 40))
        for overflow in [False, True] if top == cut else [False]:
            rate_floor, u = (cut, cut) if overflow else (bot, top)
            for i in range(1) if overflow else range(8):
                bonus = F(0) if overflow else F(7 - i, 8)
                g = W - 1 + (0 if overflow else rate_floor * i / 8)
                a = D / u + bonus
                for k in range(1, fl(E / rate_floor + 1 - bonus) + 1):
                    cap = cut if k == 1 else min(cut, E / (k - 1))
                    j = fl(D / cap)
                    # common reserve product = first j primes
                    err = F((k + 2) * 2 ** (k + 1), prod(P[:j]))
                    if err >= 1:
                        raise ValueError("anchor discrepancy")
                    mu = H * (1 + err) / (1 - err)
                    # very cheap Jensen check first
                    key = (k, rate_floor, mu)
                    J = polymean(*key)
                    gap = max(g, lo + k * rate_floor - 1)
                    if (
                        not overflow
                        and k == 1
                        and (
                            hi + u < W + rate_floor * i / 8
                            or lo + rate_floor > W + u * (1 - bonus)
                        )
                    ):
                        continue
                    if hi + (k - 1) * hi + u < W + rate_floor * i / 8 and not overflow:
                        continue
                    tiles = [(a, gap)]
                    if overflow:
                        # Companion total lies in [k*cut,W]. Any outside
                        # weight above cut saves at least cut in the loss.
                        tiles = []
                        low_total = max(k * cut, W - hi)
                        high_total = min(W, k * hi, W - lo + hi)
                        for z in range(16):
                            lower = low_total + (high_total - low_total) * z / 16
                            upper = low_total + (high_total - low_total) * (z + 1) / 16
                            if lower > upper:
                                continue
                            rem = W - upper
                            full = fl(rem / hi)
                            clipped_loss = full * max(0, hi - cut) + max(
                                0, rem - full * hi - cut
                            )
                            tiles.append(
                                (
                                    (c - hi - (upper + clipped_loss)) / cut,
                                    max(gap, lo + lower - 1),
                                )
                            )
                    for bound, gain in tiles:
                        M = moment(bound, rate_floor, k + 1, (), H)
                        if M * J <= limits.get(k, 0) * (1 - err) * min(lo, gain):
                            continue
                        pay = (
                            payment(k, rate_floor, mu, lo, gain, W - hi)
                            if gain < lo
                            else lo / J
                        )
                        limits[k] = max(limits.get(k, 0), M / ((1 - err) * pay))
        top = bot
    return sum(limits.values())


def ordinary(
    c, H, t, cut, t2, cut2, t3, cut3, d, edges, budgets, layers=None, second=None
):
    layers = layers or [(t, cut), (t2, cut2), (t3, cut3)]
    worst = [0] * len(budgets)
    accepted = 0

    def cell(rate_floor, u, h, f0, f1, depth, ids):
        nonlocal accepted
        if (h - 1) * rate_floor >= W:
            return  # theta is strictly above rate_floor
        lower = max(W, h * rate_floor)
        upper = min(W + u, h - 1 + u)
        if lower > upper:
            return
        sl = max(lower, W + f0 * rate_floor)
        su = min(upper, W + f1 * u)
        if sl > su:
            return
        piv = min(1, su - (h - 1) * rate_floor)
        for idx in ids:
            blo, bhi = edges[idx : idx + 2]
            if rate_floor >= bhi or piv <= blo:
                continue
            if h == 2 and blo >= u and sl > bhi + u:
                continue
            beta = max(rate_floor, blo, sl - u if h == 2 and blo >= u else 0)
            # Largest member either pays or is one of the other h-1 bases.
            L = max(
                next((v for v, stop in layers if u <= stop), 1),
                min(piv, max(bhi, su - beta - (h - 2) * rate_floor)),
            )
            if second and u <= second[0] and L <= second[1]:
                continue
            a = max(c - L - W, c - L + rate_floor - su) / u
            m0 = fl((c - L - W) / u) + 1
            val = 0
            for labels in _label_sets(h, h <= 6 and rate_floor >= F(1, 8)):
                mass = H - rate_floor * sum(F(1, q) for q in labels if q > 0)
                if mass <= 0:
                    continue
                q = max(labels) if labels and labels[0] > 0 else (8 if h <= 3 else 1)
                B = geom(h, labels, m0 - 1)
                err = discrepancy(h, labels)[0]
                y = 1 - err / max(geom(h, labels, m0), q * B)
                if y <= 0 or a < 1:
                    val = 10**12
                    break
                mu = (mass + err * outside_density(h, labels) / B) / y
                M = min(
                    moment(a, u, h, labels, mass),
                    moment((c - L - W) / u + 1 - f1, rate_floor, h, labels, mass),
                )
                g = sl - 1
                if M * polymean(h - 1, rate_floor, mu) <= budgets[idx] * y * min(
                    beta, g
                ):
                    # record this actual rational upper bound
                    val = max(
                        val, M * polymean(h - 1, rate_floor, mu) / (y * min(beta, g))
                    )
                else:
                    pay = payment(h - 1, rate_floor, mu, beta, g, sl - bhi)
                    val = max(val, M / (y * pay))
                if val > budgets[idx]:
                    break
            if val <= budgets[idx]:
                accepted += 1
                worst[idx] = max(worst[idx], val)
            elif depth >= 19:
                raise ValueError(
                    (
                        "ordinary envelope",
                        idx,
                        float(rate_floor),
                        h,
                        float(sl),
                        float(val),
                    )
                )
            elif depth % 3 == 2:
                fm = (f0 + f1) / 2
                for x, y in [(f0, fm), (fm, f1)]:
                    cell(rate_floor, u, h, x, y, depth + 1, [idx])
            else:
                mid = (rate_floor + u) / 2
                for x, y in [(rate_floor, mid), (mid, u)]:
                    cell(x, y, h, f0, f1, depth + 1, [idx])

    pts = sorted(
        {d, F(1, 8), F(1, 4), F(1, 2), *(stop for v, stop in layers), F(1), F(1, 16)}
        - {x for x in (F(1, 16), F(1, 8)) if x < d}
    )
    for rate_floor, u in zip(pts, pts[1:]):
        for h in range(2, 2 + fl(W / rate_floor)):
            cell(rate_floor, u, h, F(0), F(1), 0, range(len(worst)))
    print("accepted ordinary payment boxes", accepted, flush=True)
    return worst


prev.anchor = anchor
prev.ordinary = ordinary


def refined(c):
    assert 4 <= c < 5
    W = prev.W
    d = F(1, 64)
    d2 = F(1, 16)
    B = F(".65")
    H = F("1.006")

    def margin(H):
        return H - F(1, 420) - (5 - c) * H**5 / 120 - (c - 4) * H**6 / 720 - 1

    while margin(H) <= 0:
        H += F(1, 10000)
    layers = [
        (F(v), F(z))
        for v, z in [
            (".24", ".12975"),
            (".42", ".173"),
            (".52", ".20"),
            (".60", ".26"),
            (".68", ".30"),
            (".75", ".35"),
            (".80", ".519"),
        ]
    ]
    if "fourcut" in sys.argv:
        B = F(".50")
        layers = [(F(".24"), F(".125"))]
    if "tight" in sys.argv:
        layers = [
            (F(".24"), W / 8),
            (F(".42"), W / 6),
            (F(".52"), W / 5),
            (F(".60"), F(".26")),
            (F(".68"), W / 3),
            (F(".73"), F(".415")),
            (F(".78"), W / 2),
        ]
    if "staged" in sys.argv:
        layers = layers[:-1] + [
            (F(".792"), F(".475")),
            (F(".81"), F(".50")),
            (F(".825"), W / 2),
        ]

    def charge(cap, loss):
        return min(
            x
            for m in (8, 12, 20, 40, 80, 160, 320, 640)
            if (x := prev.fine(c, H, cap, loss, m)) is not None
        )

    first, second = charge(d, B if "fourcut" in sys.argv else 1), charge(d2, B)
    edges = sorted(
        {F(0), F(1), B, *(v for v, _ in layers), *(F(i, 80) for i in range(20, 81))}
    )
    if "fineedges" in sys.argv:
        edges = sorted(
            set(edges) | {F(i, 400) for i in (*range(200, 221), *range(312, 341))}
        )
    jobs = [
        (
            c,
            H,
            lo,
            u,
            max((stop for v, stop in layers if v <= lo), default=0),
            d2 if u <= B else d,
        )
        for lo, u in zip(edges, edges[1:])
    ]
    from concurrent.futures import ProcessPoolExecutor

    with ProcessPoolExecutor(max_workers=8) as pool:
        anchors = list(pool.map(prev.anchor_job, jobs))
    budgets = []
    for lo, hi, anc in zip(edges, edges[1:], anchors):
        price = first * (min(1, d / lo) if lo else 1) + second * (
            min(1, d2 / lo) if lo else 1
        )
        if "fourcut" in sys.argv and lo >= B:
            price += finite_tuple(c, H, lo, hi, d, small="general")
        budgets.append(F(10**9 - 1 - nano(price) - anc, 10**9))
        if budgets[-1] <= 0:
            raise ValueError(("anchor", lo, hi, anc))
    rows = prev.ordinary(
        c,
        H,
        *sum(([v, z] for v, z in (layers * 3)[:3]), []),
        d,
        edges,
        budgets,
        layers,
        (d2, B),
    )
    totals = [nano(v) + 10**9 - 1 - nano(b) for v, b in zip(rows, budgets)]
    assert max(totals) < 10**9
    print(
        "PASS",
        c,
        "H",
        H,
        "margin",
        margin(H),
        "fine",
        nano(first),
        nano(second),
        "totals",
        totals,
    )


if __name__ == "__main__":
    if len(sys.argv) == 1:
        sys.argv.extend(["4.235", "refined", "fineedges"])
    elif len(sys.argv) == 2:
        sys.argv.append("mesh4")
    if any(mode in sys.argv for mode in ("refined", "staged", "tight", "fourcut")):
        refined(F(sys.argv[1]))
    else:
        prev.solve(F(sys.argv[1]))
