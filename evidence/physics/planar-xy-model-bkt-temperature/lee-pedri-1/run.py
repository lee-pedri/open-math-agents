"""Exact rational certificate for an unbalanced three-leaf lower bound on the
Berezinskii-Kosterlitz-Thouless temperature T_c of the square-lattice XY model.

Certifies T_c in [5000000/12342593, 5673/5000] (approximately [0.40510126, 1.1346]),
proving failure of exponential decay at beta = 2.4685186 via an unbalanced
asymmetric split (x = 1.7565353, y = 0.7119833) of the dual height model.
"""

import json
from fractions import Fraction as Q
from functools import cache
from math import factorial

BETA = Q("2.4685186")
X = Q("1.7565353")
Y = BETA - X
K = 28
J_TERMS = 30
UNIT = 10**55


def require(cond, msg="certificate inequality failed"):
    if not cond:
        raise ArithmeticError(msg)


@cache
def bessel_iv(t, n):
    """Return exact rational enclosure (lo, hi) of I_n(t) for 0 < t < 2, n >= 0."""
    require(0 < t < 2 and n >= 0, "bessel domain")
    half = t / 2
    term = half**n / factorial(n)
    total = term
    for j in range(1, J_TERMS):
        term *= half * half / (j * (n + j))
        total += term
    rho = half * half / (J_TERMS * (J_TERMS + n))
    require(rho < 1, "bessel ratio")
    high = total + term * rho / (1 - rho)
    lo = Q(int(total * UNIT), UNIT)
    hi = Q(int(high * UNIT) + 1, UNIT)
    require(0 < lo <= hi, "bessel bracket")
    return lo, hi


@cache
def W_iv(n):
    return bessel_iv(X, abs(n))


@cache
def U_iv(n):
    lo, hi = bessel_iv(Y, abs(n))
    return lo * lo, hi * hi


@cache
def F_iv(a, b, c):
    """Return exact rational enclosure (lo, hi) of F(a, b, c) = sum_s U_{a-s} W_{b-s} W_{c-s}."""
    m = max(abs(a), abs(b), abs(c))
    rem = K + 1 - m
    require(rem >= 10, "truncation margin")
    # For 0 < t < 2, I_n(t) <= (t/2)^n / n! * I_0(t) < 3 / n! (since I_0(t) < e < 3).
    # For |s| >= K + 1, each of the 4 Bessel factors has index >= |s| - m >= rem,
    # giving summand <= 81 / ((|s|-m)!)^4 with successive ratio <= 1/(rem+1)^4 < 1/2.
    # Summing both tails gives at most 2 * 2 * 81 / (rem!)^4 = 324 / (rem!)^4.
    tail = Q(324, factorial(rem) ** 4)
    lo = Q(0)
    hi = tail
    for s in range(-K, K + 1):
        u_lo, u_hi = U_iv(a - s)
        w1_lo, w1_hi = W_iv(b - s)
        w2_lo, w2_hi = W_iv(c - s)
        lo += u_lo * w1_lo * w2_lo
        hi += u_hi * w1_hi * w2_hi
    require(0 < lo <= hi, "F bracket")
    return lo, hi


def q_iv(h):
    """Return exact rational enclosure (lo, hi) of the random-partition bound q(h)."""
    n_minus = sum(1 for v in h if v <= 0)
    if n_minus <= 1:
        return Q(0), Q(0)
    vm = tuple(v if v <= 0 else 1 - v for v in h)
    vp = tuple(1 - v for v in vm)
    A_lo, A_hi = F_iv(vm[0], vm[1], vm[2])
    B = [
        F_iv(vp[0], vm[1], vm[2]),
        F_iv(vm[0], vp[1], vm[2]),
        F_iv(vm[0], vm[1], vp[2]),
    ]
    d_lo = min(b[0] for b in B)
    d_hi = min(b[1] for b in B)
    if n_minus == 3:
        lo = max(Q(0), 1 - d_hi / A_lo)
        hi = 1 - d_lo / A_hi
    else:
        j = next(idx for idx, v in enumerate(h) if v >= 1)
        Bj_lo, Bj_hi = B[j]
        lo = max(Q(0), 1 - d_hi / Bj_lo)
        hi = max(Q(0), 1 - d_lo / Bj_hi)
    require(0 <= lo <= hi <= 1, f"q bracket at {h}")
    return lo, hi


def pt_iv(h, k):
    """Return exact rational enclosure (lo, hi) of p_tilde(h) = F(h-e_k)/(F(h-e_k)+F(h+e_k))."""
    hp = list(h)
    hm = list(h)
    hp[k] += 1
    hm[k] -= 1
    Fp_lo, Fp_hi = F_iv(hp[0], hp[1], hp[2])
    Fm_lo, Fm_hi = F_iv(hm[0], hm[1], hm[2])
    lo = Fm_lo / (Fm_lo + Fp_hi)
    hi = Fm_hi / (Fm_hi + Fp_lo)
    require(0 < lo <= hi < 1, f"pt bracket at {h}")
    return lo, hi


def verify():
    # 1. Coupling ranges used in the analytic pairing bounds (README Section 5).
    require(Q("1.75") < X < Q("1.76"), "X range")
    require(Q("0.71") < Y < Q("0.72"), "Y range")
    require(X + Y == BETA, "beta sum")

    # 2. Origin (0,0,0) and asymmetry F(e_1) = F(e_2) > F(e_0) > F(0)/2.
    F0_lo, F0_hi = F_iv(0, 0, 0)
    Fe0_lo, Fe0_hi = F_iv(1, 0, 0)
    Fe1_lo, Fe1_hi = F_iv(0, 1, 0)
    require(2 * Fe0_lo > F0_hi, "2 F(e_0) > F(0)")
    require(Fe1_lo > Fe0_hi, "F(e_1) > F(e_0)")

    # 3. Axis cutoff at n = 7: proves q(0, n, 0) = 0 for all n >= 7 by ratio monotonicity.
    require(F_iv(0, 7, 1)[0] > F_iv(0, 7, 0)[1], "B_0 > B_1 at (0,7,0)")
    require(F_iv(1, 7, 0)[0] > F_iv(0, 7, 0)[1], "B_2 > B_1 at (0,7,0)")

    # 4. Axis dominance and transition monotonicity for 1 <= n <= 6.
    require(q_iv((0, 1, 0))[1] < Q(1, 2), "q(0,1,0) < 1/2")
    for n in range(1, 7):
        q_pos_lo, q_pos_hi = q_iv((0, n, 0))
        _, q_neg_hi = q_iv((0, -n, 0))
        require(q_pos_hi + q_neg_hi < 1, f"axis dominance at n={n}")
        require(q_pos_hi < pt_iv((-1, n, 0), 2)[0], f"(-1,{n},0) -> (0,{n},0)")
        if n in (2, 3, 4):
            p_n1_lo = q_iv((0, n, -1))[0]
        else:
            p_n1_lo = pt_iv((0, n, -1), 0)[0]
        require(q_pos_hi < p_n1_lo, f"(0,{n},-1) -> (0,{n},0)")

    # 5. Mixed k = 0 cutoff at n = 6 for 1 <= m <= 7:
    #    F(0, 6, m+1) > F(0, 6, -m) proves B_0 > B_1 for all n >= 6 by ratio monotonicity.
    for m in range(1, 8):
        require(
            F_iv(0, 6, m + 1)[0] > F_iv(0, 6, -m)[1],
            f"B_0 > B_1 at (0,6,-{m})",
        )

    # 6. Finite core 1 <= m <= 7, 1 <= n <= 5 for mixed k = 0 triples (0, n, -m).
    except_pos = {(2, 1), (3, 1), (4, 1)}
    except_neg = {(1, 2), (1, 3), (1, 4)}

    # 6a. Exceptional pairs (0, n, -1) and (0, 1, -n) for n in {2, 3, 4}.
    q_ex = {}
    for n in (2, 3, 4):
        q_n1_lo, q_n1_hi = q_iv((0, n, -1))
        _, q_1n_hi = q_iv((0, 1, -n))
        q_ex[n] = (q_n1_lo, q_n1_hi)
        require(q_n1_hi + q_1n_hi < 1, f"mixed dominance at (0,1,-{n})")
        require(q_n1_hi < pt_iv((0, n, -2), 0)[0], f"(0,{n},-2) -> (0,{n},-1)")

    # 6b. Horizontal monotonicity along (0, n, -1) for n = 1..5.
    require(Q(1, 2) > q_ex[2][1], "(0,1,-1) -> (0,2,-1)")
    require(q_ex[2][0] > q_ex[3][1], "(0,2,-1) -> (0,3,-1)")
    require(q_ex[3][0] > q_ex[4][1], "(0,3,-1) -> (0,4,-1)")
    require(q_ex[4][0] > pt_iv((0, 5, -1), 0)[1], "(0,4,-1) -> (0,5,-1)")

    # 6c. Remaining 29 points in {1..7} x {1..5}: q(0, n, -m) < p_tilde(0, n, -m).
    for m in range(1, 8):
        for n in range(1, 6):
            if (n, m) in except_pos or (n, m) in except_neg:
                continue
            _, q_hi = q_iv((0, n, -m))
            pt_lo, _ = pt_iv((0, n, -m), 0)
            require(q_hi < pt_lo, f"q < p_tilde at (0,{n},-{m})")

    # 7. Upper endpoint: Aizenman-Simon comparison T_c <= 1 / ln(1 + sqrt(2)) < 5673/5000.
    upper = Q(5673, 5000)
    s = Q(4142135, 10**7)
    require(0 < s and (1 + s) ** 2 < 2, "s < sqrt(2) - 1")
    ln_lower = 2 * sum(s**j / j for j in range(1, 20, 2))
    require(ln_lower > 1 / upper, "ln(1 + sqrt(2)) > 5000/5673")

    lower = 1 / BETA
    return {"interval": [str(lower), str(upper)]}


if __name__ == "__main__":
    print(json.dumps(verify()))
