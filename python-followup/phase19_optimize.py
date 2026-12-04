"""Phase 19 optimize for c = 177/40.

Adapted from Hanchu Huang, https://doi.org/10.5281/zenodo.24784007
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Revised mesh compatibility, tail prefactor, payment bounds and threshold.
"""
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from functools import cache, lru_cache
from itertools import combinations, product
from math import ceil, factorial, floor, isqrt, lcm, perm, prod
from pathlib import Path
import hashlib
import json
import os
import time


# ---------------------------------------------------------------------------
# Phase 19 parameters (c = 177/40)
# ---------------------------------------------------------------------------
PARAMS = {
    "Q": 210,
    "c": (177, 40),
    "t": (6, 25),
    "tau": (3, 25),
    "t2": (29, 50),
    "tau2": (9, 50),
    "t3": (3, 4),
    "tau3": (71, 200),
    "H": (1011, 1000),
    "eta": (19, 500),
    "subdiv": 40,
    "s_parts": 10,
    "by_weight": True,
    "mask_split": True,
    "tangent": True,
    "pi_multiplier": 9,
}


def _ratio(x):
    return [x.numerator, x.denominator]


# ---------------------------------------------------------------------------
# Component 1: Ordinary fine-scale analytic tail (theta < 1/64)
# ---------------------------------------------------------------------------
def generate_weight_tail(c, t, H, eta, inverse_cutoff=64, slabs=16):
    eps = F(1, 10000)
    cap = F(1, inverse_cutoff)
    mean = H * (1 + eps) / (1 - eps)
    assert cap <= min(t, eta, F(1, 64)) and 2 * mean >= 1 + eta
    assert c - 3 - 2 * eta >= 10 * cap
    ends = [F(0)] + [t + (1 - t) * j / slabs for j in range(slabs + 1)]
    rows = []
    grid = 1024
    for lower, upper in zip(ends, ends[1:]):
        D = F(floor(grid * (c - 1 - eta - max(t, upper))), grid)
        K = F(ceil(grid * (1 + eta - max(F(0), lower - cap))), grid)
        V = F(ceil(grid * mean), grid)
        z = F(floor(64 * D / H + F(1, 2)), 64)
        alpha = F(floor(128 * K / (K + V) + F(1, 2)), 128)
        assert z >= 2 and 0 < alpha < 1
        x = (z - 1) * H
        assert 0 < x < 25
        terms = sum(x ** j / factorial(j) for j in range(25))
        E = F(ceil((terms + x ** 25 / factorial(25) / (1 - x / 26)) * 2 ** 30), 2 ** 30)
        power = lcm(D.denominator, K.denominator, V.denominator)
        lhs = E ** power
        factor = z ** int(D * power) * alpha ** int(K * power) * (1 - alpha) ** int(V * power)
        if lhs >= factor:
            raise ValueError(("ordinary tail rate fails", str(lower), str(upper)))
        u, v = 0, grid
        while v - u > 1:
            m = (u + v) // 2
            if F(m, grid) ** power * factor >= lhs:
                v = m
            else:
                u = m
        radius = F(v, grid)
        assert radius < 1
        divisor = 3 if z >= F(31, 10) else 1
        bound = F(3, divisor) * radius ** inverse_cutoff / ((1 - alpha) * (1 - eps))
        rows.append([
            str(lower), str(upper), str(D), str(K), str(V), str(z),
            str(alpha), str(E), power, str(radius), ceil(bound * 10 ** 9),
        ])
    return {
        "inverse_cutoff": inverse_cutoff,
        "slabs": slabs,
        "eps": str(eps),
        "rows": rows,
        "budget_nano": max(row[-1] for row in rows),
    }


# ---------------------------------------------------------------------------
# Component 2: Ordinary finite-grid carriers (theta in [1/64, 1])
# ---------------------------------------------------------------------------
@cache
def _primeset(n):
    out = []
    p = 2
    while len(out) < n:
        if all(p % q for q in out if q * q <= p):
            out.append(p)
        p += 1
    return out


_SMALL_POWERS = (2, 3, 4, 5, 7)


@cache
def _mask_data(h, mask):
    ps = _primeset(320)
    tagged = [p for i, p in enumerate((2, 3, 5, 7)) if (mask >> i) & 1]
    lower = tagged + ps[4:4 + h - len(tagged)]
    return lower, [p for p in ps if p not in tagged]


@cache
def _geometry(h, labels, j):
    primes = _primeset(320)
    if labels and labels[0] < 0:
        lower, allowed = _mask_data(h, -1 - labels[0])
        rough = prod(F(p - 1, p) for p in lower) * prod(allowed[:j])
        return max(rough, _geometry(h, (), j))
    if not labels:
        return prod(primes[:j]) * prod(F(p - 1, p) for p in primes[j:j + h])
    bases = tuple(2 if q == 4 else q for q in labels)
    outside = [p for p in primes if p not in bases]
    return prod(outside[:j]) * prod(F(p - 1, p) for p in bases)


@cache
def _sieve_choice(h, labels, j):
    base = _geometry(h, labels, 0)
    B = _geometry(h, labels, j)
    if labels and labels[0] < 0:
        lower, _ = _mask_data(h, -1 - labels[0])
        return min(
            prod(F(p, p - 1) for p in lower[k:]) + (F(2 ** (k - 1), B) if k else 0)
            for k in range(h + 1)
        )
    return min(1 / base, 1 + F(2 ** (h - 1), B))


@cache
def _label_sets(h, masked):
    choices = [()]
    if h <= 3:
        choices = [t for t in combinations(_SMALL_POWERS, h) if not (2 in t and 4 in t)] + choices
    if masked:
        choices = choices[:-1] + [(-1 - mask,) for mask in range(16) if mask.bit_count() <= h]
    return choices


@cache
def _shapes(h, m, m0, labels, mass, low):
    base = _geometry(h, labels, 0)
    P = _geometry(h, labels, m0 - 1)
    q = max(labels) if labels and labels[0] > 0 else (8 if h <= 3 else 1)
    y = 1 - F(2 ** h, max(_geometry(h, labels, m0), q * P))
    average = mass * (1 + F(2 ** h, P)) / y
    paymult = prod(1 + average / (i * low) for i in range(1, h)) / y
    return base, y, paymult, average


def generate_ordinary(c, t, tau, H, eta, subdiv=40, s_parts=10,
                      tau2=None, t2=None, by_weight=True, mask_split=True,
                      tau3=None, t3=None, tangent=False):
    rows = []
    top = (0, None)
    ends = sorted({F(1, 64), F(1, 32), F(1, 16), tau, F(1, 8), F(1, 4), F(1, 2), F(1)})
    if tau2 is not None:
        ends = sorted(set(ends + [tau2]))
    if tau3 is not None:
        ends = sorted(set(ends + [tau3]))
    buckets = sorted(
        {F(0), t, F(1)}
        | {F(i, 40) for i in range(1, 41) if F(i, 40) > t}
        | ({t2} if t2 is not None else set())
        | ({t3} if t3 is not None else set())
    )
    maxima = [0] * (len(buckets) - 1)
    step_id = -1
    for left, right in zip(ends, ends[1:]):
        for i in range(subdiv):
            step_id += 1
            low = left + (right - left) * i / subdiv
            high = left + (right - left) * (i + 1) / subdiv
            if high <= tau:
                base_loss = t
            elif tau2 is not None and high <= tau2:
                base_loss = t2
            elif tau3 is not None and high <= tau3:
                base_loss = t3
            else:
                base_loss = F(1)
            for h in range(2, 2 + floor((1 + eta) / low)):
                smin = max(1 + eta, h * low)
                smax = min(1 + eta + high, h - 1 + high)
                if smax < smin:
                    continue
                count = s_parts if smin < smax else 1
                for j in range(count):
                    sl = smin + j * (smax - smin) / count
                    su = smin + (j + 1) * (smax - smin) / count
                    loss = max(base_loss, min(1, su - (h - 1) * low)) if by_weight else base_loss
                    m0 = floor((c - loss - 1 - eta) / high) + 1
                    a = (c - loss + low - su) / high
                    m = floor(a) + 1
                    for labels in _label_sets(h, mask_split and h <= 6 and low >= F(1, 8)):
                        mass = H - low * sum((F(1, q) for q in labels if q > 0), F(0))
                        if mass <= 0:
                            rows.append([step_id, h, j, prod(labels) if labels else 0, 0, 0])
                            continue
                        _, y, mult, mean = _shapes(h, m, m0, labels, mass, low)
                        assert y > 0

                        def charge(r):
                            v = floor(r * a / (r - 1))
                            return (v - a) * (mass / high) ** r * _sieve_choice(h, labels, m - r) / perm(v, r)

                        mid = floor(a - mass / high)
                        candidates = sorted(
                            {r for d in range(-2, 6) for r in (mid + d, m + d) if 2 <= r <= m}
                            | {2}
                        )
                        r = min(candidates, key=charge)
                        v = floor(r * a / (r - 1))
                        err = _sieve_choice(h, labels, m - r)
                        E = high * (v - a) * (mass / high) ** r * F(1, perm(v, r)) * err
                        payment = E * mult / min(low, sl - 1)
                        if sl - 1 < low:
                            steps = []
                            for factor in (2, 4, 8, 16):
                                X = factor * mean
                                phi_inv = prod(1 + X / (i * low) for i in range(1, h))
                                steps.append(min(sl - 1, low / phi_inv))
                                sure = steps[-1] * (1 - F(1, factor))
                                payment = min(payment, E / (y * sure))
                            steps.append(F(0))
                            stairs = sum(
                                (steps[idx] - steps[idx + 1]) * (1 - F(1, 2 ** (idx + 1)))
                                for idx in range(4)
                            )
                            payment = min(payment, E / (y * stairs))
                            if tangent and payment > F(2, 5):
                                before = min(
                                    sl - 1,
                                    low / prod(1 + (low - sl + 1) / (i * low) for i in range(1, h)),
                                )
                                for multiple in (1, F(3, 2), 2, 3, 4, 6, 8):
                                    z = multiple * mean
                                    den = prod(1 + z / (i * low) for i in range(1, h))
                                    slope = low * sum(1 / (i * low + z) for i in range(1, h)) / den
                                    intercept = low / den + z * slope
                                    guarantee = min(1, before / intercept) * (intercept - slope * mean)
                                    payment = min(payment, E / (y * guarantee))
                        num = ceil(payment * 10 ** 8)
                        row = [step_id, h, j, prod(labels) if labels else 0, r, num]
                        rows.append(row)
                        pivot_hi = min(1, su - (h - 1) * low)
                        for bindex, (bmin, bmax) in enumerate(zip(buckets, buckets[1:])):
                            if (low < bmax or (step_id == 0 and low == bmax)) and pivot_hi > bmin:
                                maxima[bindex] = max(maxima[bindex], num)
                        if num > top[0]:
                            top = (num, (low, h, sl, row))
    pivot_maxima = [
        {"lo": _ratio(a), "hi": _ratio(b), "max_num": n}
        for (a, b), n in zip(zip(buckets, buckets[1:]), maxima)
    ]
    return {
        "pivot_maxima": pivot_maxima,
        "subdiv": subdiv,
        "s_parts": s_parts,
        "rows": rows,
        "max_num": top[0],
    }


# ---------------------------------------------------------------------------
# Component 3: Distinguished-pivot anchor certificates (17 beta buckets)
# Uses exact unreduced integer numerator/denominator arithmetic (zero-GCD,
# bit-for-bit identical to Fraction arithmetic) parallelized per bucket.
# ---------------------------------------------------------------------------
def _generate_one_anchor_bucket(args):
    c, low, high, cut, H, eta, ratio, alpha, race_count = args
    grain, cutoff, scale = 32, 18, 10 ** 9
    D, extra = c - 1 - high - eta, 1 + eta - low
    offset = floor((D - extra) / cut) - 2
    err = max(F(1, 10000), F(12, factorial(offset + 3)))
    mean = H * (1 + err) / (1 - err)
    assert offset >= 4 and 0 < eta <= low < 1 and 0 < cut <= 1
    alpha_inv = 1 / alpha
    miss_inv = 1 / (1 - alpha)
    y = 2 * H
    exp_bound = sum(y ** i / factorial(i) for i in range(21)) + y ** 21 / factorial(21) / (1 - y / 22)
    denominator = 200
    lower_exp = floor(denominator * D)
    in_power = ceil(denominator * extra)
    out_power = ceil(denominator * mean / ratio)
    operator = exp_bound ** denominator * alpha_inv ** in_power * miss_inv ** out_power / 3 ** lower_exp
    if operator >= 1:
        raise ValueError("anchor tail exponential exceeds one")
    a_b, b_b = 0, 1000
    while b_b - a_b > 1:
        m = (a_b + b_b) // 2
        if F(m, 1000) ** denominator > operator:
            b_b = m
        else:
            a_b = m
    radius = F(b_b, 1000)
    while True:
        n0 = floor(1 / (cut * ratio ** cutoff))
        tail_pitch = floor(n0 * (1 / ratio - 1))
        assert extra + 3 * cut * ratio ** cutoff <= 1
        tail = radius ** n0 / (1 - radius ** tail_pitch) / (eta * (1 - err) * alpha)
        if tail < F(1, 5000):
            break
        cutoff += 1

    @lru_cache(None)
    def race_factors(k, l):
        cap_theta = min(cut, extra / (k - 1)) if k > 5 else cut
        e = F((k + 2) * 2 ** (k + 1), factorial(floor(D / cap_theta) + 1))
        assert e < 1
        mean_k = H * (1 + e) / (1 - e)
        poly = [F(1)]
        for j in range(1, k + 1):
            old = poly
            poly = [left + right / (j * l) for left, right in zip([*old, 0], [0, *old])]

        def evaluate(v):
            return sum(coef * v ** j for j, coef in enumerate(poly))

        caps = []
        for mult in (F(5, 4), F(3, 2), F(2), F(5, 2), F(3), F(4)):
            cap = mean_k * mult
            peak = sum(coef * cap ** j * F(j ** j, (j + 1) ** (j + 1)) for j, coef in enumerate(poly))
            if k == 1 and cap > l:
                peak = (cap + l) ** 2 / (4 * cap * l)
            caps.append((mult / (mult - 1), peak / low))
        return e, evaluate(mean_k), evaluate(low) / low, caps

    one_minus_err = 1 - err
    H_n, H_d = H.numerator, H.denominator

    def ceil_mul(m_n, m_d, q):
        num = scale * m_n * q.numerator
        den = m_d * q.denominator
        return -(-num // den)

    def one_cell(l, u, lower_gap, bonus, power_discount, signed_bounds, overflow=False):
        a = D / u + bonus
        m = floor(a) + 1
        r = floor((D - H) / u) + 2
        assert 2 <= r <= m
        v = floor(r * a / (r - 1))
        assert v >= r and v > a
        va = v - a
        l_n, l_d = l.numerator, l.denominator
        m_n = (H_n ** r) * (l_d ** (r - 1)) * va.numerator
        m_d = (H_d ** r) * (l_n ** (r - 1)) * va.denominator * perm(v, r)
        kmax = (1 + floor(extra / l)) if overflow else floor(extra / l + 1 - bonus)
        if not kmax:
            return [r, 0, *([0] * race_count)]
        candidates = (max(1, kmax - 1), kmax)
        worst = 0
        for k in candidates:
            if k <= race_count:
                continue
            g = max(lower_gap, low + k * l - 1)
            inc = 1 + F((k + 2) * 2 ** k, factorial(m - r + 1))
            tf = power_discount / min(low, g)
            for loss, peak, before_t in signed_bounds:
                piece = max(1 / g, before_t, peak) if g < low else peak
                tf = min(tf, piece / loss)
            q = inc * (alpha_inv ** k) * tf / one_minus_err
            ch = ceil_mul(m_n, m_d, q)
            if ch > worst:
                worst = ch
        races = []
        for k in range(1, race_count + 1):
            if k > kmax:
                races.append(0)
                continue
            g = max(lower_gap, low + k * l - 1)
            e, at_mean, early, caps = race_factors(k, l)
            cost = at_mean / min(g, low)
            for mult, peak in caps:
                cost = min(cost, mult * (max(1 / g, early, peak) if g < low else peak))
            q = (1 + F((k + 2) * 2 ** k, factorial(m - r + 1))) * cost / (1 - e)
            races.append(ceil_mul(m_n, m_d, q))
        return [r, worst, *races]

    rows, total = [], ceil(scale * tail)
    race_limits = [0] * race_count
    top = cut
    for index in range(cutoff):
        lo_band = top * ratio

        def exponential(yv):
            exponent_val = yv / lo_band
            integer = floor(exponent_val)
            return miss_inv ** integer * (1 + (exponent_val - integer) * (miss_inv - 1))

        exponent = mean / lo_band
        power_discount = exponential(mean)
        signed = []
        for step_count in (2, 3, 4, 6, 8, 10, 12):
            cap = mean + step_count * lo_band
            step = lo_band / 8
            peak = max(
                (1 - i * step / cap) * exponential((i + 1) * step) / low
                for i in range(ceil(cap / step))
            )
            signed.append((1 - mean / cap, peak, exponential(low) / low))
        children = []
        for part in range(grain):
            l = lo_band + (top - lo_band) * part / grain
            u = lo_band + (top - lo_band) * (part + 1) / grain
            children.append([
                one_cell(l, u, eta + l * F(j, 8), F(7 - j, 8), power_discount, signed)
                for j in range(8)
            ])
        upper = max(cell[1] for theta_row in children for cell in theta_row)
        overflow = (
            one_cell(cut, cut, eta, F(0), power_discount, signed, True)
            if index == 0 and high > cut
            else None
        )
        if overflow is not None:
            upper = max(upper, overflow[1])
        for k in range(race_count):
            race_limits[k] = max(
                race_limits[k],
                max(cell[k + 2] for row in children for cell in row),
                overflow[k + 2] if overflow else 0,
            )
        rows.append({
            "index": index,
            "exponent": _ratio(exponent),
            "bound": upper,
            "cells": children,
            "overflow": overflow,
        })
        total += upper
        top = lo_band
    power_test = {
        "base": _ratio(exp_bound),
        "exponents": [denominator, in_power, out_power, lower_exp],
        "radius": _ratio(radius),
        "start": n0,
        "step": tail_pitch,
    }
    record = {
        "scale": scale,
        "mesh": grain,
        "bands": rows,
        "tail_bound": ceil(scale * tail),
        "total_bound": total + sum(race_limits),
        "race_limits": race_limits,
        "power_test": power_test,
        "tail_fraction": _ratio(tail),
    }
    return {
        "lo": _ratio(low),
        "hi": _ratio(high),
        "tau": _ratio(cut),
        "alpha": _ratio(alpha),
        "certificate": record,
    }


def generate_beta_anchor(c, t, tau, H, eta, extra_layers, ratio=F(9, 10), mesh=40):
    layers = [(t, tau), *extra_layers]
    endpoints = sorted(
        {F(j, mesh) for j in range(floor(t * mesh) + 1, mesh + 1)}
        | {v for v, _ in extra_layers}
    )
    tasks = []
    low = t
    for high in endpoints:
        cut = max(u for v, u in layers if v <= low)
        a = 1 + eta - low + cut
        alpha = F(max(3, min(9, round(20 * a / (a + H / ratio)))), 20)
        rc = 11 if cut <= F(1, 5) else 5
        tasks.append((c, low, high, cut, H, eta, ratio, alpha, rc))
        low = high
    workers = min(len(tasks), max(1, os.cpu_count() or 1))
    with ProcessPoolExecutor(max_workers=workers) as ex:
        buckets = list(ex.map(_generate_one_anchor_bucket, tasks))
    return {
        "mesh": mesh,
        "ratio": _ratio(ratio),
        "buckets": buckets,
        "total_bound": max(b["certificate"]["total_bound"] for b in buckets),
    }


# ---------------------------------------------------------------------------
def log_interval(x):
    """Rational enclosure for log(x), x >= 1, from the atanh series."""
    if x < 1:
        raise ValueError("log enclosure expects x >= 1")
    y = (x - 1) / (x + 1)
    low = 2 * sum(y ** (2*k+1) / (2*k+1) for k in range(32))
    return low, low + 2*y**65 / (65*(1-y*y))


def check_rate_brackets():
    """Bracket the zero of the optimized first-slab rate in each regime."""
    for W, t, H, U, left in [
        (F(1), F(0), F(1), F(1), F(4081343, 10**6)),
        (F(519,500), F(6,25), F(1011,1000), F(1011,1000)*10001/9999, F(4409797, 10**6)),
    ]:
        def margin(c):
            D = c - W - t
            ls = log_interval(D/H)
            lk = log_interval((W+U)/W)
            lu = log_interval((W+U)/U)
            return (D*ls[0]-D+H-W*lk[1]-U*lu[1],
                    D*ls[1]-D+H-W*lk[0]-U*lu[0])
        right = left + F(1, 10**6)
        if not (margin(left)[1] < 0 < margin(right)[0]):
            raise ValueError("rate sign enclosure failed")
        print(f"first-slab critical coefficient in ({left}, {right})")


def main():
    t0 = time.perf_counter()
    c = F(*PARAMS["c"])
    t = F(*PARAMS["t"])
    tau = F(*PARAMS["tau"])
    t2 = F(*PARAMS["t2"])
    tau2 = F(*PARAMS["tau2"])
    t3 = F(*PARAMS["t3"])
    tau3 = F(*PARAMS["tau3"])
    H = F(*PARAMS["H"])
    eta = F(*PARAMS["eta"])
    Q = PARAMS["Q"]

    hm_margin = (1 - F(1, Q)) * H - (5 - c) * H ** 5 / 120 - (c - 4) * H ** 6 / 720 - 1
    assert hm_margin > 0

    tail = generate_weight_tail(c, t, H, eta)
    ordinary = generate_ordinary(
        c, t, tau, H, eta,
        subdiv=PARAMS["subdiv"], s_parts=PARAMS["s_parts"],
        tau2=tau2, t2=t2, by_weight=PARAMS["by_weight"],
        mask_split=PARAMS["mask_split"], tau3=tau3, t3=t3,
        tangent=PARAMS["tangent"],
    )
    anchor = generate_beta_anchor(c, t, tau, H, eta, extra_layers=((t2, tau2), (t3, tau3)))

    anc_map = {
        (tuple(b["lo"]), tuple(b["hi"])): b["certificate"]["total_bound"]
        for b in anchor["buckets"]
    }
    buckets = []
    for b in ordinary["pivot_maxima"]:
        key = (tuple(b["lo"]), tuple(b["hi"]))
        ord_nano = b["max_num"] * 10
        anc_nano = 0 if F(*b["hi"]) <= t else anc_map[key]
        local_tail = max(row[-1] for row in tail["rows"] if F(row[1]) > F(*b["lo"]))
        eff_ord = max(ord_nano, local_tail)
        tot = eff_ord + anc_nano
        print(key, ord_nano, anc_nano, tot, flush=True)
        buckets.append({
            "lo": b["lo"],
            "hi": b["hi"],
            "ordinary_max_1e8": b["max_num"],
            "ordinary_max_nano": ord_nano,
            "tail_nano": local_tail,
            "anchor_nano": anc_nano,
            "combined_nano": tot,
        })

    payload = {
        "problem": "Erdos 708 Phase 19",
        "parameters": {k: list(v) if isinstance(v, tuple) else v for k, v in PARAMS.items()},
        "high_mass": {
            "Q": Q,
            "margin_num": hm_margin.numerator,
            "margin_den": hm_margin.denominator,
            "margin_str": str(hm_margin),
        },
        "combined_summary": {
            "scale": 10 ** 9,
            "max_combined_nano": max(x["combined_nano"] for x in buckets),
            "safety_margin_nano": 10 ** 9 - max(x["combined_nano"] for x in buckets),
            "buckets": buckets,
        },
        "ordinary_tail": tail,
        "ordinary": ordinary,
        "anchor": anchor,
        "lower": {},
    }
    out_path = Path(__file__).with_name("phase19_witness.json")
    raw = json.dumps(payload, separators=(",", ":"))
    out_path.write_text(raw, encoding="utf-8")
    sha = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    dt = time.perf_counter() - t0
    if payload["combined_summary"]["safety_margin_nano"] <= 0:
        raise ValueError("combined price reaches one")
    print(
        f"GENERATED {out_path.name} bytes={len(raw)} sha256={sha} "
        f"max_combined_nano={payload['combined_summary']['max_combined_nano']} "
        f"elapsed={dt:.1f}s"
    )


if __name__ == "__main__":
    import sys
    if sys.argv[1:] == ["--barriers"]:
        check_rate_brackets()
    else:
        main()
