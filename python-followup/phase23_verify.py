"""Phase 23 exact hinge bounds. Usage: py -B phase23_verify.py 4.26 mesh4
Uses gmpy2 for exact rational arithmetic. See phase23_report.md.
Moment and target envelopes adapted from Huang (CC BY 4.0) and Phase 19.
"""

import sys
from math import prod, perm, factorial, comb, gcd
from functools import cache
from gmpy2 import mpq as F
from phase19_optimize import _primeset, _geometry, _sieve_choice, _label_sets

P = _primeset(600)
W = F(519, 500)
assert sum(F(1, p) for p in P[:128]) < 3 and P[-1] > 2100


def fl(x):
    return int(x // 1)


def ce(x):
    return -fl(-x)


def nano(x):
    return ce(x * 10**9)


@cache
def geom(h, labels, j):
    # Generic prime product geometry also valid beyond the Phase 19 prime cache.
    assert 0 <= j and h + j <= len(P)
    if not labels:
        return prod(P[:j]) * prod(F(p - 1, p) for p in P[j : j + h])
    return F(_geometry(h, labels, j))


@cache
def discrepancy(h, labels):
    if not labels:
        return 2**h, 2 ** (h - 1)
    ps = (
        [p for i, p in enumerate((2, 3, 5, 7)) if (-1 - labels[0]) >> i & 1]
        if labels[0] < 0
        else [2 if q == 4 else q for q in labels]
    )
    period = prod(ps)
    rho = prod((F(p - 1, p) for p in ps), start=F(1))
    count = 0
    upper = lower = F(0)
    for i in range(1, period + 1):
        lower = min(lower, count - rho * i)
        count += int(gcd(i, period) == 1)
        upper = max(upper, count - rho * i)
    other = h - len(ps)
    width = upper - lower
    return 2**other * width, (2 ** (other - 1) * width if other else upper)


@cache
def sieve(h, labels, j):
    if labels:
        return min(
            F(_sieve_choice(h, labels, j)),
            1 + discrepancy(h, labels)[1] / geom(h, labels, j),
        )
    B = geom(h, (), j)
    tail = F(1)
    costs = []
    for i in range(h, -1, -1):
        costs.append(tail + (F(2 ** (i - 1), B) if i else 0))
        if i:
            tail *= F(P[i - 1], P[i - 1] - 1)
    return min(costs)


def fine(c, H, d, L, m, clip_loss=W, e=F(1, 1000)):
    b = 1 - F(1, m)
    s = 1 + 2 * d
    D = b * (c - L - clip_loss) - s
    if D <= H:
        return None
    # n unreserved positive bases. k=floor(n/m) omitted. There are also
    # at least ceil(D/d) retained exterior bases after the crossing.
    extra = ce(D / d)
    # integer-only starting index
    nmin = fl((c - L - clip_loss) / d) + 1
    # Dyadic Bonferroni sieve; both parity truncations have the same envelope.
    for t in range(1, 25):
        nmax = 2**t
        if nmax < nmin:
            continue
        j = max(nmin, nmax // 2) // m + extra
        h = nmax - j
        if h < 1:
            continue
        rsum = min(F(3) + F(max(0, t - 7), 2), F(t + 2, 2))
        if j >= 2 + (t + 1) * (8 * (t + 1) + 2) + 15:
            continue
        J = prod(P[: min(j, 600)]) * 2 ** max(0, j - 600)
        for r in range(2, min(h, 8 * (t + 1)) + 1, 2):
            rem = F(0) if r == h else rsum**r / factorial(r)
            if (h + 1) * (rem + F(sum(comb(h, i) for i in range(r + 1)), J)) <= e:
                break
        else:
            if h > J.bit_length() or (h + 1) * 2**h > e * J:
                return None
    # For t>=25 the trivial prime product 2^j beats h^(r+2).
    assert 2**24 // m >= 2 + 26 * (8 * 26 + 2) + 15 and m <= 1000
    U = H * (1 + e) / (1 - e)
    h = fl((1 + d) / d) + 1
    best = None
    for f in [F(i, 1000) for i in range(2, 151, 2)]:
        if U + f >= D:
            continue
        fac = prod(
            (min(s, j * d) + U + f) / (min(s, j * d) + D) for j in range(1, h + 1)
        )
        val = (1 + e) / (1 - e) * (s + D) / (b * h) * F(h - 1, h) ** (h - 1) * fac / f
        if best is None or val < best:
            best = val
    return best


@cache
def rawmoment(a, u, r, H):
    v = fl(r * a / (r - 1))
    return u * (v - a) * (H / u) ** r / perm(v, r)


@cache
def moment(a, u, h, labels, H):
    m = fl(a) + 1
    mid = fl(a - H / u)

    def cost(r):
        return rawmoment(a, u, r, H) * sieve(h, labels, m - r)

    return min(
        cost(r) for r in {2, *range(max(2, mid - 2), min(m, mid + 5) + 1)} if r <= m
    )


@cache
def payment(k, rate_floor, mu, beta, g, first):
    # First remaining sum optionally sharper than k*rate_floor.
    rates = [i * rate_floor for i in range(1, k)] + [max(first, k * rate_floor)]

    def pol(z):
        return prod(1 + z / r for r in rates)

    f = beta / pol(mu)
    if g >= beta:
        return f
    A = min(g, beta / pol(beta - g))
    best = min(g, beta) / pol(mu)
    for mul in (1, F(5, 4), F(3, 2), 2, 3, 4, 6, 8):
        z = mul * mu
        val = beta / pol(z)
        slope = val * sum(1 / (r + z) for r in rates)
        intercept = val + slope * z
        best = max(best, min(1, A / intercept) * (intercept - slope * mu))
    return best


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
                    tiles = [(a, gap)]
                    if overflow:
                        # Companion total lies in [k*cut,W]. Any outside
                        # weight above cut saves at least cut in the loss.
                        tiles = []
                        for z in range(8):
                            lower = k * cut + (W - k * cut) * z / 8
                            upper = k * cut + (W - k * cut) * (z + 1) / 8
                            if lower > upper:
                                continue
                            tiles.append(
                                (
                                    (c - hi - max(W - cut, upper)) / cut,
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


@cache
def outside_density(h, labels):
    if labels and labels[0] > 0:
        q = max(labels)
        return F(sum(p <= q for p in P[:q]) - h, q)
    # For q>=2100 use the 48 survivors per period of the 210-wheel plus
    # four possible wheel primes. Enumerate smaller q at primes only.
    return max(
        F(48, 210) + F(52, 2100),
        max((F(i - h, p) for i, p in enumerate(P, 1) if p < 2100), default=F(0)),
    )


@cache
def polymean(k, rate_floor, mu):
    return prod(1 + mu / (j * rate_floor) for j in range(1, k + 1))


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
            beta = max(rate_floor, blo)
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


@cache
def anchor_error_ok(m, extra, e):
    for t in range(1, 26):
        # n here denotes tuple size, independently of source support size.
        low = 1 if t == 1 else 2 ** (t - 1)
        h = 2**t + 1
        j = max(0, (low - 1) // (m - 1)) + extra
        if j >= (t + 2) * (8 * (t + 2) + 2) + 20:
            continue
        J = prod(P[: min(j, 600)]) * 2 ** max(0, j - 600)
        if h + 1 < J.bit_length() and (h + 1) * 2**h <= e * J:
            continue
        S = 3 + F(max(0, t + 1 - 7), 2)
        for r in range(2, min(h, 8 * (t + 2)) + 1, 2):
            if (h + 1) * (
                S**r / factorial(r) + F(sum(comb(h, i) for i in range(r + 1)), J)
            ) <= e:
                break
        else:
            return False
    return m <= 640


def anchor_tuple(c, H, lo, hi, cap, small=False):
    best = None
    for m in (4, 6, 8, 12, 20, 40, 80, 160, 320, 640):
        b = 1 - F(1, m)
        for threshold in (
            F(".65"),
            F(".8"),
            F(".9"),
            F(1),
            F("1.1"),
            F("1.25"),
            F("1.5"),
        ):
            gain = min(lo, lo + threshold - 1)
            if gain <= 0:
                continue
            s = threshold + cap
            loss = (
                W
                if small == "general"
                else (
                    W - (W - hi) * cap / hi
                    if small
                    else min(W, cap + W * (1 - cap / hi))
                )
            )
            D = b * (c - hi - loss) - s
            h = fl(threshold / cap) + 1
            for e in (F(".001"), F(".01"), F(".04")):
                U = H * (1 + e) / (1 - e)
                if D <= U or not anchor_error_ok(m, ce(D / cap), e):
                    continue
                r = (s + U) / (s + D)
                v = prod(
                    (min(s, j * cap) + U) / (min(s, j * cap) + D)
                    for j in range(1, h + 1)
                )
                val = (
                    (1 + e)
                    / (1 - e)
                    * (s + D)
                    / (b * h)
                    * F(h - 1, h) ** (h - 1)
                    * v
                    / ((1 - r) * gain)
                )
                if best is None or val < best:
                    best = val
    return best


def anchor_job(args):
    c, H, lo, hi, cut, d = args
    if not cut:
        return 0
    # The tuple scheme covers every source in the anchor bucket. The alternative
    # fixed-count scheme only needs its complement to the two clipped races.
    alt = anchor_tuple(c, H, lo, hi, cut)
    old = anchor(c, H, lo, hi, cut, d)
    bill = min(old, alt) if alt is not None else old
    for split in (F(".08"), F(".10"), F(".12")):
        if not d < split < cut:
            continue
        part = anchor_tuple(c, H, lo, hi, split, small=True)
        if part is not None and part < bill:
            bill = min(bill, part + anchor(c, H, lo, hi, cut, split))
    return nano(bill)


def solve(
    c,
    t=F("0.24"),
    cut=F(".12"),
    t2=F(".58"),
    cut2=F(".18"),
    t3=F(".75"),
    cut3=F(".355"),
):
    layers = [(t, cut), (t2, cut2), (t3, cut3)]
    if len(sys.argv) > 2 and sys.argv[2] in (
        "mesh",
        "mesh2",
        "mesh3",
        "mesh4",
        "mesh5",
    ):
        layers = [
            (F(v), F(u))
            for v, u in [
                (".24", ".125"),
                (".42", ".15"),
                (".52", ".18"),
                (".60", ".26"),
                (".68", ".30"),
                (".75", ".35"),
                (".83", ".415"),
                (".90", ".51"),
            ]
        ]
    if any(v in sys.argv for v in ("mesh2", "mesh3", "mesh4", "mesh5")):
        layers = [
            (v, F(".49") if v == F(".83") else W / 2 if v == F(".90") else u)
            for v, u in layers
        ]
    if "mesh4" in sys.argv or "mesh5" in sys.argv:
        layers = [(v, W / 2 if v == F(".83") else u) for v, u in layers]
    if "mesh5" in sys.argv:
        changes = {F(".24"): W / 8, F(".42"): F(".16"), F(".52"): W / 5}
        layers = [(v, changes.get(v, u)) for v, u in layers]
    assert 4 <= c < 5
    H = F("1.006")
    while H - F(1, 420) - (5 - c) * H**5 / 120 - (c - 4) * H**6 / 720 <= 1:
        H += F(1, 10000)
    margin = H - F(1, 420) - (5 - c) * H**5 / 120 - (c - 4) * H**6 / 720 - 1
    print("high-mass margin", str(margin), flush=True)
    d = F(1, 64)
    general = "mesh3" in sys.argv
    B = F(".50") if general and c <= F("4.2") else F(".65")
    charges = [
        v
        for m in (8, 12, 20, 40, 80, 160, 320, 640)
        if (v := fine(c, H, d, B if general else 1, m)) is not None
    ]
    if not charges:
        raise ValueError("no tail contraction")
    tail = min(charges)
    d2 = F(1, 16)
    tail2 = min(
        v
        for m in (8, 12, 20, 40, 80, 160, 320, 640)
        if (v := fine(c, H, d2, B, m)) is not None
    )
    edges = sorted(
        {F(0), B, *(v for v, u in layers), F(1)}
        | {F(i, 40) for i in range(41) if F(i, 40) > t}
    )
    anchors = []
    budgets = []
    from concurrent.futures import ProcessPoolExecutor

    jobs = [
        (
            c,
            H,
            lo,
            hi,
            max((u for v, u in layers if v <= lo), default=0),
            d2 if hi <= B else d,
        )
        for lo, hi in zip(edges, edges[1:])
    ]
    with ProcessPoolExecutor(max_workers=8) as pool:
        anchors = list(pool.map(anchor_job, jobs))
    for lo, hi, anc in zip(edges, edges[1:], anchors):
        price = tail * min(1, d / lo) if lo else tail
        if general and lo >= B:
            price += anchor_tuple(c, H, lo, hi, d, small="general")
        price += tail2 * (min(1, d2 / lo) if lo else 1)
        budgets.append(F(10**9 - 1 - nano(price) - anc, 10**9))
        print(
            "bucket",
            str(lo),
            str(hi),
            "anchor",
            anc,
            "available",
            nano(budgets[-1]),
            flush=True,
        )
        if budgets[-1] <= 0:
            raise ValueError("negative budget")
    rows = ordinary(
        c, H, t, cut, t2, cut2, t3, cut3, d, edges, budgets, layers, (d2, B)
    )
    totals = [nano(v) + 10**9 - 1 - nano(b) for v, b in zip(rows, budgets)]
    assert max(totals) < 10**9
    print(
        "PASS",
        str(c),
        "H",
        str(H),
        "tail",
        nano(tail),
        "second",
        nano(tail2),
        "totals",
        totals,
        flush=True,
    )


if __name__ == "__main__":
    solve(
        *map(
            F,
            [
                v
                for v in sys.argv[1:]
                if v not in ("mesh", "mesh2", "mesh3", "mesh4", "mesh5")
            ],
        )
    )
