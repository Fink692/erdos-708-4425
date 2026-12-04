"""Phase 26 replay. All bounds, including bucket checks, use exact rationals."""
import sys
from phase24_verify import _label_sets, discrepancy, outside_density, moment, polymean, payment
from phase24_verify import F, W, prev, nano, fl, finite_tuple, prod, geom

BANDS = ((3, F(".49"), F(1,2)), (7, F(".16"), F(1,6)))


from functools import cache
from itertools import combinations
from math import gcd, perm


@cache
def short_sieve(h, labels, j):
    old = prev.sieve(h, labels, j)
    if h > 3 or not labels or labels[0] >= 0 or j < 0:
        return old
    tagged = [p for i,p in enumerate((2,3,5,7)) if (-1-labels[0]) >> i & 1]
    extra = h-len(tagged)
    maximum = F(0)
    for k in range(extra+1):
        for subset in combinations((11,13,17,19), k):
            known = tagged+list(subset)
            omitted = (23,29,31)[:extra-k]
            rho = prod((F(p-1,p) for p in known),start=F(1))
            unknown_density = prod((F(p-1,p) for p in omitted),start=F(1))
            mod = prod(known)
            J = prod([p for p in prev.P if p not in known][:j])
            start = max(200,J)
            tail = 1 + (F(2**max(0,len(known)-1),start)/rho if known else 0)
            ncount = 0
            for n in range(1,201) if J<=200 else ():
                ncount += gcd(n,mod)==1
                if n>=J:
                    tail=max(tail,F(ncount,n)/rho)
            maximum=max(maximum,tail/unknown_density)
    return min(old,maximum)


@cache
def source_moment(a,u,h,labels,mass):
    best = moment(a,u,h,labels,mass)
    if "original-sieve" in sys.argv or h>3 or not labels or labels[0]>=0:
        return best
    m=fl(a)+1
    for r in range(2,min(12,m)+1):
        best=min(best,prev.rawmoment(a,u,r,mass)*short_sieve(h,labels,m-r))
        if r==m:
            continue
        A=(mass/u)**r*short_sieve(h,labels,m-r)
        B=(mass/u)**(r+1)*short_sieve(h,labels,m-r-1)
        for n in range(max(m,fl((r+1)*a/r)-1),fl(r*a/(r-1))+1):
            slope=(n+1-a)/perm(n+1,r)-(n-a)/perm(n,r)
            intercept=(n-a)/perm(n,r)-slope*(n-r)
            if slope>=0 and intercept>=0:
                best=min(best,u*(intercept*A+slope*B))
    return best


def band_price(c, H, h, low, high):
    """One minimal crossing length for every ordering of the unreserved rates."""
    assert (h-1)*high <= W < h*low
    s = h*high
    D = c-1-s
    if D <= 0:
        return None
    j = fl(D/high)+1
    e = F(2**h)/geom(h, (), j)
    if e >= 1:
        return None
    U = H*(1+e)/(1-e)
    if U >= D:
        return None
    gain = min(low, h*low-1)
    return ((1+e)/(1-e) * (s+D)/(h*gain) * F(h-1,h)**(h-1)
            * prod((i*high+U)/(i*high+D) for i in range(1,h+1)))


def ordinary(
    c, H, t, cut, t2, cut2, t3, cut3, d, edges, budgets, layers=None, second=None, probe=None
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
                # Split unknown maximum power. Every carrier increment used
                # to realize its weight has modulus at most that maximum.
                original_mass = mass
                split = ((q, None),) if labels and labels[0] > 0 else (
                    (q, 12), (13, 20), (21, 32), (33, 64), (65, 128), (129, 256), (257, 512), (513, None))
                for q, upper_q in split:
                    mass = original_mass if upper_q is None else min(original_mass, H - sl / upper_q)
                    if mass <= 0:
                        continue
                    B = geom(h, labels, m0 - 1)
                    err = discrepancy(h, labels)[0]
                    y = 1 - err / max(geom(h, labels, m0), q * B)
                    if y <= 0 or a < 1:
                        val = 10**12
                        break
                    mu = (mass + err * outside_density(h, labels) / B) / y
                    M = min(
                        source_moment(a, u, h, labels, mass),
                        source_moment((c - L - W) / u + 1 - f1, rate_floor, h, labels, mass),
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
            elif depth >= 23:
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

    if probe is not None:
        cell(*probe, range(len(worst)))
        return worst

    pts = sorted(
        {d, F(1, 8), F(1, 4), F(1, 2), *(stop for v, stop in layers), F(1), F(1, 16)}
        - {x for x in (F(1, 16), F(1, 8)) if x < d}
    )
    for rate_floor, u in zip(pts, pts[1:]):
        for h in range(2, 2 + fl(W / rate_floor)):
            cell(rate_floor, u, h, F(0), F(1), 0, range(len(worst)))
    print("accepted ordinary payment boxes", accepted, flush=True)
    return worst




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
        H += F(1, 100000)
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
    if "four-full" in sys.argv:
        assert c == 4
        H, B, d2 = F(632,625), F(41,80), F(1,20)
        layers = [(F(".24"),F(".10")), (B,F(".519"))]
    elif "fourcut" in sys.argv:
        B = F(".50")
        layers = [(F(".24"), F(".10"))]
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

    first, second = charge(d, B if ("fourcut" in sys.argv or "four-full" in sys.argv) else 1), charge(d2, B)
    edges = sorted(
        {F(0), F(1), B, *(v for v, _ in layers), *(F(i, 80) for i in range(20, 81))}
    )
    if "fineedges" in sys.argv:
        edges = sorted(
            set(edges) | {F(i, 800) for i in range(400, 421)} | {F(i, 800) for i in range(624, 681)} | {F(i, 400) for i in (*range(200, 221), *range(312, 341))}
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

    if "four-full" in sys.argv:
        # Try the expensive reserve transition first; a failed necessary
        # budget check rejects the entire partition.
        job = next(job for job in jobs if job[2] == B)
        bill = prev.anchor_job(job)
        print("full schedule first anchor", job[2], job[3], bill, flush=True)
        if bill >= 10**9:
            raise SystemExit("FAIL: finite anchor exceeds unit capacity")
    with ProcessPoolExecutor(max_workers=8) as pool:
        anchors = list(pool.map(prev.anchor_job, jobs))
    budgets = []
    for lo, hi, anc in zip(edges, edges[1:], anchors):
        price = first * (min(1, d / lo) if lo else 1) + second * (
            min(1, d2 / lo) if lo else 1
        )
        if ("fourcut" in sys.argv or "four-full" in sys.argv) and lo >= B:
            price += finite_tuple(c, H, lo, hi, d, small="general")
        budgets.append(F(10**9 - 1 - nano(price) - anc, 10**9))
        if budgets[-1] <= 0:
            raise ValueError(("anchor", lo, hi, anc))
    rows = ordinary(
        c,
        H,
        *sum(([v, z] for v, z in (layers * 3)[:3]), []),
        d,
        edges,
        budgets,
        layers,
        (d2, B),
    )
    for h, low, high in BANDS:
        price = band_price(c, H, h, low, high)
        hits = [i for i in range(len(rows)) if edges[i] <= high and edges[i+1] >= low
                and edges[i] < high]
        if price is not None and all(price <= budgets[i] for i in hits):
            print("eligible ordered band", h, low, high, "price billionths", nano(price))
            for i in hits:
                rows[i] = max(rows[i], price)
    totals = [nano(v) + 10**9 - 1 - nano(b) for v, b in zip(rows, budgets)]
    peak = totals.index(max(totals))
    print("peak bucket", edges[peak], edges[peak+1], "upper billionths", totals[peak])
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


def four_bucket():
    c, H = F(4), F(632, 625)
    lo, hi = F(1, 2), F(41, 80)
    d, d2, cut = F(1, 64), F(1, 16), F(1, 10)
    layers = [(F(".24"), cut), (hi, F(".519"))]
    fine = F(0)
    for cap in (d, d2):
        costs = [prev.fine(c, H, cap, hi, m) for m in (8, 12, 20, 40, 80, 160, 320, 640)]
        fine += min(cost for cost in costs if cost is not None) * cap / lo
    anchor = prev.anchor_job((c, H, lo, hi, cut, d2))
    rows = ordinary(c, H, *list(layers[0])*3, d, [lo, hi], [F(".8")], layers, (d2, hi))
    total = nano(rows[0]) + anchor + nano(fine)
    assert total < 10**9
    print("LOCAL PASS", lo, hi, "fine", nano(fine), "anchor", anchor,
          "ordinary", nano(rows[0]), "total billionths", total)


def four_diagnostic():
    c, H, b = F(4), F(632,625), F(41,80)
    layers = [(F(".24"),F(".10")), (b,F(".519"))]
    d, d2 = F(1,64), F(1,16)
    l = F(".056812286376953125")
    u = l+(d2-d)/8192
    edges = [F(i,100) for i in range(25)]
    rows = ordinary(c,H,*list(layers[0])*3,d,edges,[F(1)]*24,layers,(d2,b),
                    probe=(l,u,7,F(63,64),F(1),19))
    print("former seven-member cell max ordinary billionths", max(map(nano, rows)), flush=True)
    smaller = F(1,20)
    caps = (d, smaller)
    costs = [min(x for m in (8,12,20,40,80,160,320,640)
                 if (x:=prev.fine(c,H,cap,b,m)) is not None) for cap in caps]
    fees = [sum(x*(min(1,cap/lo) if lo else 1) for cap,x in zip(caps,costs))
            for lo in edges[:-1]]
    rows = ordinary(c,H,*list(layers[0])*3,d,edges,[1-x for x in fees],layers,
                    (smaller,b),probe=(l,u,7,F(63,64),F(1),19))
    total=max(nano(x)+nano(fee) for x,fee in zip(rows,fees))
    assert total<10**9
    print("former seven-member cell with fine bills at cutoff 1/20", total, flush=True)
    # A universal run must pass this bucket even if ordinary charges are zero.
    anc = prev.anchor_job((c,H,b,F(42,80),F(".519"),d))
    print("four anchor obstruction", b, F(42,80), anc, flush=True)
    assert anc >= 10**9


def check_track_two():
    kappa = F(1, 10000)
    H = 1 + kappa/8
    for c, b, mass in [(F(23,8), F(1), F(5,4)), (F(3), F(".92"), F("1.10"))]:
        eta = 3-c
        margin = (mass-F(1,9) if c<3 else F(29,30)*mass)-eta*mass**3/6-(1-eta)*mass**4/24-1
        L = mass/b
        # Bound the cubic on closed rational tiles of the mass interval.
        third = max(F(11,10)*(1+F(33,20)*L*(i+1)/1024)*L*(i+1)/1024
                    *(L-L*i/1024)/(2*(2*b-1)) for i in range(1024))
        # (1+z)(L-z) <= L+(L-1)^2/4.
        middle = (1+2*(L+(L-1)**2/4))**2/(8*(2*b-1))
        rough = (eta+1-b+kappa)*middle
        light = max(H/(3*b), (2+H-c)/b)+F(".001")
        assert margin>0 and third+rough+light<1
        print("unbounded", c, "b", b, "margin", margin, "billionths third, middle, light, total",
              nano(third), nano(rough), nano(light), nano(third+rough+light))
    c, b, mass = F("2.96"), F(".785"), F(5,4)
    eta = 3-c
    margin = mass-F(1,9)-eta*mass**3/6-(1-eta)*mass**4/24-1
    L = mass/b
    middle = (1+2*(L+(L-1)**2/4))**2/(8*(2*b-1))
    light = max(1-(c-b-1-H), H/(2*b), F(1,2))+F(".001")
    total = (eta+kappa)*middle+light
    assert margin>0 and total<1 and c-b>2+kappa
    print("three arbitrary", c, "margin", margin, "total billionths", nano(total))


if __name__ == "__main__":
    if sys.argv[1:] == ["four-diagnostic"]:
        four_diagnostic()
        sys.exit(0)
    if sys.argv[1:] == ["track-two"]:
        check_track_two()
        sys.exit(0)
    if sys.argv[1:] == ["four-bucket"]:
        four_bucket()
        sys.exit(0)
    if len(sys.argv) == 1:
        sys.argv.extend(["4.23", "refined", "fineedges"])
    elif len(sys.argv) == 2:
        sys.argv.extend(["refined", "fineedges"])
    if any(mode in sys.argv for mode in ("refined", "staged", "tight", "fourcut", "four-full")):
        refined(F(sys.argv[1]))
    else:
        raise SystemExit("usage: phase25_verify.py [coefficient [refined fineedges] | four-bucket | track-two]")


