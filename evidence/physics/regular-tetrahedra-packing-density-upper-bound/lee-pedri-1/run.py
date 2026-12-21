#!/usr/bin/env python3
"""Certified upper bound on the packing density phi_T of congruent regular tetrahedra in R^3.

Pure Python standard library (zero external dependencies). Every numerical step uses
outward-rounded IEEE-754 interval arithmetic (via math.nextafter) combined with exact
closed-form Gauss-Bonnet / Divergence Theorem formulas, exact set-inclusion box covers,
and exact rational verification of fundamental constants.

Prints the certified rational enclosure on its last line:
    {"interval": ["4000/4671", "<exact rational upper bound>"]}
"""

from fractions import Fraction
import heapq
import json
import math
import sys
import time

# =============================================================================
# 1. Exact outward-rounded interval arithmetic (pure Python stdlib)
# =============================================================================
INF = math.inf


def dn(x: float) -> float:
    return math.nextafter(x, -INF)


def up(x: float) -> float:
    return math.nextafter(x, INF)


def dn_k(x: float, k: int = 32) -> float:
    for _ in range(k):
        x = math.nextafter(x, -INF)
    return x


def up_k(x: float, k: int = 32) -> float:
    for _ in range(k):
        x = math.nextafter(x, INF)
    return x


class IV:
    __slots__ = ("lo", "hi")

    def __init__(self, lo: float, hi: float = None):
        if hi is None:
            hi = lo
        if lo > hi:
            raise ValueError(f"Empty interval [{lo}, {hi}]")
        self.lo = float(lo)
        self.hi = float(hi)

    def __add__(self, o):
        if not isinstance(o, IV):
            o = IV(o)
        return IV(dn(self.lo + o.lo), up(self.hi + o.hi))

    def __sub__(self, o):
        if not isinstance(o, IV):
            o = IV(o)
        return IV(dn(self.lo - o.hi), up(self.hi - o.lo))

    def __neg__(self):
        return IV(-self.hi, -self.lo)

    def __mul__(self, o):
        if not isinstance(o, IV):
            o = IV(o)
        p1 = self.lo * o.lo
        p2 = self.lo * o.hi
        p3 = self.hi * o.lo
        p4 = self.hi * o.hi
        return IV(dn(min(p1, p2, p3, p4)), up(max(p1, p2, p3, p4)))

    def __truediv__(self, o):
        if not isinstance(o, IV):
            o = IV(o)
        if o.lo <= 0.0 <= o.hi:
            raise ZeroDivisionError(f"Division by interval containing 0: [{o.lo}, {o.hi}]")
        p1 = self.lo / o.lo
        p2 = self.lo / o.hi
        p3 = self.hi / o.lo
        p4 = self.hi / o.hi
        return IV(dn(min(p1, p2, p3, p4)), up(max(p1, p2, p3, p4)))


def iv_from_frac(f: Fraction) -> IV:
    val = float(f)
    fv = Fraction(val)
    lo = val if fv <= f else dn(val)
    hi = val if fv >= f else up(val)
    while Fraction(lo) > f:
        lo = dn(lo)
    while Fraction(hi) < f:
        hi = up(hi)
    return IV(lo, hi)


def iv_sqrt(x: IV) -> IV:
    if x.hi < 0.0:
        raise ValueError(f"sqrt of negative interval [{x.lo}, {x.hi}]")
    lo = 0.0 if x.lo <= 0.0 else dn(math.sqrt(x.lo))
    hi = 0.0 if x.hi <= 0.0 else up(math.sqrt(x.hi))
    while lo > 0.0 and lo * lo > x.lo:
        lo = dn(lo)
    while hi * hi < x.hi:
        hi = up(hi)
    return IV(lo, hi)


def iv_cbrt_up(x: float) -> float:
    """Rigorous upper bound on x^(1/3) for x >= 0."""
    if x <= 0.0:
        return 0.0
    r = up(x ** (1.0 / 3.0))
    while dn(dn(r * r) * r) < x:
        r = up(r)
    return r


def iv_acos_clamped(x: IV) -> IV:
    """Outward-rounded arccos of clamp(x, -1, 1) with 32-ULP conservative libm padding."""
    a = max(-1.0, min(1.0, x.lo))
    b = max(-1.0, min(1.0, x.hi))
    lo = 0.0 if b >= 1.0 else max(0.0, dn_k(math.acos(b), 32))
    hi = PI.hi if a <= -1.0 else min(PI.hi, up_k(math.acos(a), 32))
    return IV(lo, hi)


def iv_atan(x: IV) -> IV:
    return IV(dn_k(math.atan(x.lo), 32), up_k(math.atan(x.hi), 32))


def iv_cos(x: IV) -> IV:
    """Outward-rounded cos on [0, pi] (monotone decreasing)."""
    a = max(0.0, x.lo)
    b = min(PI.hi, x.hi)
    return IV(dn_k(math.cos(b), 32), up_k(math.cos(a), 32))


# --- Exact rational enclosures of fundamental constants (no trust in libm constants) ---
def _atan_recip_frac(m: int, terms: int = 30) -> tuple[Fraction, Fraction]:
    s = Fraction(0)
    m2 = m * m
    p = Fraction(1, m)
    for k in range(terms):
        term = p / (2 * k + 1)
        s = s + term if k % 2 == 0 else s - term
        p /= m2
    next_term = p / (2 * terms + 1)
    return (s, s + next_term) if terms % 2 == 0 else (s - next_term, s)


def _build_constants():
    # pi/4 = 4*atan(1/5) - atan(1/239) (Machin's formula)
    a5_lo, a5_hi = _atan_recip_frac(5, 30)
    a239_lo, a239_hi = _atan_recip_frac(239, 15)
    pi_lo = 4 * (4 * a5_lo - a239_hi)
    pi_hi = 4 * (4 * a5_hi - a239_lo)
    pi_iv = IV(iv_from_frac(pi_lo).lo, iv_from_frac(pi_hi).hi)

    # asin(1/3) = sum_{k>=0} (2k)! / (4^k (k!)^2 (2k+1)) * (1/3)^(2k+1)
    s = Fraction(0)
    c = Fraction(1)
    p3 = Fraction(1, 3)
    for k in range(30):
        s += c * p3 / (2 * k + 1)
        c = c * (2 * k + 1) / (2 * k + 2)
        p3 /= 9
    tail = c * p3 / (2 * 30 + 1) * Fraction(9, 8)
    th_lo = pi_lo / 2 - (s + tail)
    th_hi = pi_hi / 2 - s
    th_iv = IV(iv_from_frac(th_lo).lo, iv_from_frac(th_hi).hi)
    return pi_iv, th_iv


PI, TH = _build_constants()
SQRT2 = iv_sqrt(IV(2.0))
SQRT3 = iv_sqrt(IV(3.0))
CTH = iv_from_frac(Fraction(1, 3))                  # cos(theta) = 1/3
STH = (SQRT2 * IV(2.0)) / IV(3.0)                   # sin(theta) = 2*sqrt(2)/3
ALPHA = TH / (PI * IV(2.0))                         # alpha = acos(1/3)/(2*pi)
SIN_HALF_TH = IV(1.0) / SQRT3                       # sin(theta/2) = 1/sqrt(3)
COS_HALF_TH = iv_sqrt(iv_from_frac(Fraction(2, 3))) # cos(theta/2) = sqrt(2/3)
TAN_HALF_TH = IV(1.0) / SQRT2                       # tan(theta/2) = 1/sqrt(2)
OMEGA_V_FRAC = (TH * IV(3.0) - PI) / (PI * IV(4.0)) # vertex solid angle / (4*pi)
ETA = IV(3.0) / SQRT2                               # 3/sqrt(2) (GEK Lemma 3.5)
ZETA = COS_HALF_TH                                  # sqrt(2/3) (tetrahedron altitude)
C89 = iv_from_frac(Fraction(8, 9))
TWO_PI = PI * IV(2.0)
FOUR_PI = PI * IV(4.0)


def a_exact_iv(r: IV) -> IV:
    """Rigorous enclosure of GEK's exact surface area lower bound a(r) (strictly decreasing on [0,1])."""
    def eval_pt(x: float) -> IV:
        if x <= 0.0:
            return ALPHA
        if x >= 1.0:
            return IV(0.0)
        rx = IV(x)
        one_m_r2 = IV(1.0) - rx * rx
        if one_m_r2.hi <= 0.0:
            return IV(0.0)
        sr = iv_sqrt(IV(max(0.0, one_m_r2.lo), one_m_r2.hi))
        theta_r = iv_atan(TAN_HALF_TH * sr) * IV(2.0)
        beta_r = (rx * SIN_HALF_TH * IV(2.0)) * iv_atan(sr / (rx * COS_HALF_TH))
        res = (theta_r - beta_r) / TWO_PI
        return IV(max(0.0, res.lo), res.hi)
    return IV(eval_pt(r.hi).lo, eval_pt(r.lo).hi)


# =============================================================================
# 2. Exact Closed-Form Gauss-Bonnet + Divergence Theorem Formulas for W(b, -a)
#    W(b, -a) = {(x, y, z) in B : y >= -b, x*sin(theta) - y*cos(theta) >= a}
#    for all a in [0, 1], b in [-1, 1].
# =============================================================================
def _seg_area_iv(r2: IV, cut: IV) -> IV:
    """Rigorous enclosure of Area({x >= cut} cap D_{sqrt(r2)}).
    Decreasing in cut, increasing in r2. Formula: r2*acos(cut/r) - cut*sqrt(r2 - cut^2)."""
    if r2.hi <= 0.0:
        return IV(0.0)
    r = iv_sqrt(IV(max(0.0, r2.lo), r2.hi))
    if cut.lo >= r.hi:
        return IV(0.0)
    if cut.hi <= -r.hi:
        return PI * r2
    # Evaluate at monotone endpoints: max at (r2.hi, cut.lo), min at (r2.lo, cut.hi)
    def eval_exact(r2_v: float, c_v: float) -> IV:
        if r2_v <= 0.0:
            return IV(0.0)
        rv = iv_sqrt(IV(r2_v))
        if c_v >= rv.hi:
            return IV(0.0)
        if c_v <= -rv.hi:
            return PI * IV(r2_v)
        # Note: r2_v > 0 and |c_v| < rv.hi
        iv_c = IV(c_v)
        ang = iv_acos_clamped(iv_c / rv)
        rad2 = IV(r2_v) - iv_c * iv_c
        rad = iv_sqrt(IV(max(0.0, rad2.lo), max(0.0, rad2.hi)))
        res = IV(r2_v) * ang - iv_c * rad
        return IV(max(0.0, res.lo), min((PI * IV(r2_v)).hi, res.hi))

    lo_val = eval_exact(max(0.0, r2.lo), cut.hi).lo
    hi_val = eval_exact(max(0.0, r2.hi), cut.lo).hi
    return IV(lo_val, max(lo_val, hi_val))


def VA_point_iv(b: float, a: float) -> tuple[IV, IV]:
    """Exact closed-form interval enclosure of (V(b, -a), A(b, -a)) for a in [0, 1], b in [-1, 1].
    Handles both d < 1 (Gauss-Bonnet + Divergence Theorem) and d >= 1 (exact cap/slab/empty limit)."""
    if a >= 1.0 or b <= -1.0:
        return IV(0.0), IV(0.0)
    if b >= 1.0:
        # H1 contains entire unit ball B => W is pure B-cap of distance a!
        ia = IV(a)
        A_iv = IV(0.5) * (IV(1.0) - ia)
        om = IV(1.0) - ia
        V_iv = (om * om * (IV(2.0) + ia)) * IV(0.25)
        return V_iv, A_iv

    ib = IV(b)
    ia = IV(a)
    r1_sq = IV(1.0) - ib * ib
    r2_sq = IV(1.0) - ia * ia
    r1 = iv_sqrt(IV(max(0.0, r1_sq.lo), r1_sq.hi))
    r2 = iv_sqrt(IV(max(0.0, r2_sq.lo), r2_sq.hi))

    xe = (ia - ib * CTH) / STH
    ve = (ia * CTH - ib) / STH

    # Gauss-Bonnet formula (continuous and exact for both d < 1 and d >= 1!):
    # A = (acos(clamp((cth - a*b)/(r1*r2))) + b*acos(clamp(xe/r1)) - a*acos(clamp(ve/r2))) / (2*pi)
    denom = r1 * r2
    omega = iv_acos_clamped((CTH - ia * ib) / denom)
    phi1 = iv_acos_clamped(xe / r1)
    phi2 = iv_acos_clamped(ve / r2)

    A_iv = (omega + ib * phi1 - ia * phi2) / TWO_PI
    A_iv = IV(max(0.0, A_iv.lo), min(0.5, A_iv.hi))

    # Divergence Theorem: V = A + (b * Area(F1) - a * Area(F2)) / (4*pi)
    F1 = _seg_area_iv(r1_sq, xe)
    F2 = _seg_area_iv(r2_sq, ve)
    V_iv = A_iv + (ib * F1 - ia * F2) / FOUR_PI
    V_iv = IV(max(0.0, V_iv.lo), min(0.5, V_iv.hi))
    return V_iv, A_iv


def box_obj_ub(a0: float, a1: float, b0: float, b1: float, lam_iv: IV) -> float:
    """Rigorous UPPER BOUND on sup_{(a,b) in [a0,a1] x [b0,b1]} (V(b, -a) - lam * A(b, -a)).
    Uses BOTH exact set-inclusion bounds and takes the tighter of:
      (1) V_up(b1, a0) - lam * A_lo(b0, a1)  (always valid for lam >= 0), and
      (2) -(lam - 1)*A_lo(b0, a1) + (b*F1 - a*F2)_up / (4*pi)  (exact Divergence identity for lam >= 1!)."""
    if lam_iv.lo == 0.0 and lam_iv.hi == 0.0:
        return VA_point_iv(b1, a0)[0].hi

    V_up = VA_point_iv(b1, a0)[0].hi
    A_lo = VA_point_iv(b0, a1)[1].lo
    ub1 = up(V_up - dn(lam_iv.lo * A_lo))

    if lam_iv.lo >= 1.0:
        # Exact Divergence identity: V - lam*A = -(lam - 1)*A + (b*F1 - a*F2) / (4*pi)
        # Bound F1(b, a) and F2(b, a) directly on the interval box [a0, a1] x [b0, b1]!
        ia = IV(a0, a1)
        ib = IV(b0, b1)
        r1_sq = IV(max(0.0, (IV(1.0) - ib * ib).lo), min(1.0, (IV(1.0) - ib * ib).hi))
        r2_sq = IV(max(0.0, (IV(1.0) - ia * ia).lo), min(1.0, (IV(1.0) - ia * ia).hi))
        xe = (ia - ib * CTH) / STH
        ve = (ia * CTH - ib) / STH
        F1_iv = _seg_area_iv(r1_sq, xe)
        F2_iv = _seg_area_iv(r2_sq, ve)
        div_term = (ib * F1_iv - ia * F2_iv) / FOUR_PI
        lm1 = dn(lam_iv.lo - 1.0)
        ub2 = up(div_term.hi - dn(lm1 * A_lo))
        return min(ub1, ub2)
    return ub1


def min_d2_on_box(a_lo: float, a_hi: float, b_lo: float, b_hi: float) -> float:
    iv_a = IV(a_lo, a_hi)
    iv_b = IV(b_lo, b_hi)
    diff = iv_a - iv_b * CTH
    min_diff2 = 0.0 if (diff.lo <= 0.0 <= diff.hi) else dn(min(diff.lo * diff.lo, diff.hi * diff.hi))
    min_b2 = 0.0 if (b_lo <= 0.0 <= b_hi) else dn(min(b_lo * b_lo, b_hi * b_hi))
    num_lo = dn(min_diff2 + dn(C89.lo * min_b2))
    return dn(num_lo / C89.hi)


def V_cap_iv(d: IV) -> IV:
    def pt(x: float) -> IV:
        if x <= 0.0:
            return IV(0.5)
        if x >= 1.0:
            return IV(0.0)
        ix = IV(x)
        om = IV(1.0) - ix
        return (om * om * (IV(2.0) + ix)) * IV(0.25)
    return IV(pt(d.hi).lo, pt(d.lo).hi)


def max_cap_obj_up(r: float, lam: IV) -> float:
    """f(x) = V_cap(x) - lam*A_cap(x) has f''(x) = 1.5*x >= 0 (convex on [0,1]),
    so max on [0, min(1, r)] is always attained at x=0 or x=min(1, r)."""
    rc = min(1.0, max(0.0, r))
    f0 = IV(0.5) * (IV(1.0) - lam)
    ir = IV(rc)
    fr = V_cap_iv(ir) - lam * (IV(0.5) * (IV(1.0) - ir))
    return max(f0.hi, fr.hi)


# =============================================================================
# 3. Theorem 1: Universal Wedge Ratio V(W) <= (6/5) * A(W)
# =============================================================================
def certify_theorem1(lam0: Fraction = Fraction(6, 5)) -> int:
    lam0_iv = iv_from_frac(lam0)
    # Verify analytic exclusions:
    # (1) a >= 3/4: V(W) <= 3*(1 + 1/(2*sqrt(2)))*(1/4) * A(W) < lam0 * A(W)
    coeff_a34 = IV(3.0) * (IV(1.0) + IV(1.0) / (SQRT2 * IV(2.0))) * IV(0.25)
    assert coeff_a34.hi < lam0_iv.lo
    # (2) d >= 1 with x_e <= -sqrt(1-b^2): b >= 2*sqrt(2)/3, a <= 1/3 => V/A < lam0
    ratio_ext = CTH / (CTH - (IV(1.0) - STH) * IV(0.5))
    assert ratio_ext.hi < lam0_iv.lo

    stack = []
    NA, NB = 16, 16
    for ia in range(NA):
        a0, a1 = 0.75 * ia / NA, 0.75 * (ia + 1) / NA
        for ib in range(NB):
            b0, b1 = ib / NB, (ib + 1) / NB
            stack.append((a0, a1, b0, b1))

    checked = 0
    while stack:
        a0, a1, b0, b1 = stack.pop()
        if b1 <= dn(a0 / 3.0):
            continue
        if min_d2_on_box(a0, a1, b0, b1) > 1.0:
            continue
        checked += 1
        if box_obj_ub(a0, a1, b0, b1, lam0_iv) <= 0.0:
            continue
        assert (a1 - a0) > 1e-6 or (b1 - b0) > 1e-6, f"Theorem 1 failed on [{a0},{a1}]x[{b0},{b1}]"
        am, bm = 0.5 * (a0 + a1), 0.5 * (b0 + b1)
        stack.extend(((a0, am, b0, bm), (a0, am, bm, b1), (am, a1, b0, bm), (am, a1, bm, b1)))
    return checked


# =============================================================================
# 4. Theorem 2: Exact delta(2,1) and Direct Box-Certified delta(1,2)
# =============================================================================
def certify_delta_12(target: float) -> int:
    delta_21_lo = (IV(2.0) / (SQRT3 * IV(3.0)) - ALPHA).lo
    delta_b_le0_lo = (IV(0.5) - ALPHA * IV(2.0)).lo
    assert target < delta_21_lo and target < delta_b_le0_lo

    pi_m_half_th = PI - TH * IV(0.5)
    half_pi = PI * IV(0.5)

    stack = []
    N = 16
    for ia in range(N):
        a0, a1 = ia / N, (ia + 1) / N
        for ib in range(N):
            b0, b1 = ib / N, (ib + 1) / N
            stack.append((a0, a1, b0, b1))

    checked = 0
    while stack:
        a0, a1, b0, b1 = stack.pop()
        min_d2 = min_d2_on_box(a0, a1, b0, b1)
        if min_d2 > 1.0:
            continue
        checked += 1
        V_w_up = VA_point_iv(b1, a0)[0].hi
        dC_lo = 0.0
        if b0 > 0.0:
            ratio_hi = min(1.0, up(a1 / b0))
            ang_w_lo = iv_acos_clamped(IV(ratio_hi)).lo
            max_ang_c_hi = up(pi_m_half_th.hi - ang_w_lo)
            if max_ang_c_hi < 0.0:
                continue
            if max_ang_c_hi < half_pi.lo:
                dC_lo = max(0.0, dn(b0 * iv_cos(IV(max_ang_c_hi)).lo))
        V_c_up = V_cap_iv(IV(dC_lo)).hi
        rem_lo = dn(1.0 - up(ALPHA.hi + up(V_c_up + V_w_up)))
        if rem_lo >= target:
            continue
        if min_d2 > 0.0:
            min_d = iv_sqrt(IV(min_d2)).lo
            if dn(dn(min_d * min_d) * min_d * delta_21_lo) >= target:
                continue
        assert (a1 - a0) > 1e-6 or (b1 - b0) > 1e-6, f"delta(1,2) failed at [{a0},{a1}]x[{b0},{b1}] rem={rem_lo}"
        am, bm = 0.5 * (a0 + a1), 0.5 * (b0 + b1)
        stack.extend(((a0, am, b0, bm), (a0, am, bm, b1), (am, a1, b0, bm), (am, a1, bm, b1)))
    return checked


# =============================================================================
# 5. Theorem 3: Certified Multi-Radius Coupled Volume-Area DP for delta(inf, inf)
# =============================================================================
def max_wedge_obj_certified(r_d: float, r_a: float, rc_others: list[float], rw_others: list[float],
                            lam_iv: IV, max_iters: int = 800) -> float:
    """Rigorous UPPER BOUND on sup_{(a,b) in F} (V(b,-a) - lam*A(b,-a)) over the complete
    2D box cover of F = {a in [0, min(r_a, r_d)], b in [-r_d*sin(th), r_d], d(a,b) <= r_d,
    and dB_b surface-area inequality holds}."""
    r_d = min(1.0, r_d)
    a_max = min(1.0, r_a, r_d)
    lam_is_zero = (lam_iv.lo == 0.0 and lam_iv.hi == 0.0)
    b_min_start = 0.0 if lam_is_zero else -min(1.0, up(r_d * STH.hi))
    b_max_start = r_d
    rd2_hi = up(r_d * r_d)

    heap = []

    def eval_box(a0, a1, b0, b1):
        if min_d2_on_box(a0, a1, b0, b1) > rd2_hi:
            return None
        if b0 > 0.0:
            area_lo = ALPHA.lo
            if a1 < b0:
                area_lo = dn(area_lo + dn(0.5 * dn(1.0 - up(a1 / b0))))
            for rc in rc_others:
                if rc < b0:
                    area_lo = dn(area_lo + dn(0.5 * dn(1.0 - up(rc / b0))))
            for rw in rw_others:
                if rw < b0:
                    area_lo = dn(area_lo + a_exact_iv(IV(up(rw / b0))).lo)
            if area_lo > 1.0:
                return None
        return box_obj_ub(a0, a1, b0, b1, lam_iv)

    NA, NB = 10, (10 if lam_is_zero else 16)
    for ia in range(NA):
        a0 = a_max * ia / NA
        a1 = a_max * (ia + 1) / NA
        for ib in range(NB):
            b0 = b_min_start + (b_max_start - b_min_start) * ib / NB
            b1 = b_min_start + (b_max_start - b_min_start) * (ib + 1) / NB
            ub = eval_box(a0, a1, b0, b1)
            if ub is not None:
                heapq.heappush(heap, (-ub, a0, a1, b0, b1))

    for _ in range(max_iters):
        if not heap:
            return -1e9
        neg_ub, a0, a1, b0, b1 = heapq.heappop(heap)
        da, db = a1 - a0, b1 - b0
        if max(da, db) < 1e-6 * max(1e-3, r_d):
            heapq.heappush(heap, (neg_ub, a0, a1, b0, b1))
            break
        if da >= db:
            am = 0.5 * (a0 + a1)
            for c0, c1 in ((a0, am), (am, a1)):
                ub = eval_box(c0, c1, b0, b1)
                if ub is not None:
                    heapq.heappush(heap, (-ub, c0, c1, b0, b1))
        else:
            bm = 0.5 * (b0 + b1)
            for c0, c1 in ((b0, bm), (bm, b1)):
                ub = eval_box(a0, a1, c0, c1)
                if ub is not None:
                    heapq.heappush(heap, (-ub, a0, a1, c0, c1))

    res = -heap[0][0] if heap else -1e9
    if lam_is_zero:
        res = max(res, ALPHA.hi)
    return res


def certify_state(c: int, w: int, X: float, lam_frac: Fraction, D: dict,
                  is_inf_caps: bool = False, is_inf_all: bool = False) -> bool:
    """Rigorously verify delta_inf(c, w) >= X (or delta_inf(inf, w) >= X if is_inf_caps,
    or delta_inf(inf, inf) >= X if is_inf_all).
    When is_inf_caps is True, uses D[('inf', w')] for all wedge-drop and empty-drop dependencies
    and requires lam_frac >= 1 (in fact >= 6/5). When is_inf_all is True, requires lam_frac >= 6/5."""
    if is_inf_all:
        assert lam_frac >= Fraction(6, 5)
    elif is_inf_caps:
        assert lam_frac >= Fraction(1, 1)
    lam_iv = iv_from_frac(lam_frac)

    # Cap-drop radii: dropping m caps from (c, w) (plus any ignored extra caps) leaves (c - m, w)
    rc = [min(1.0, iv_cbrt_up(up(X / D[(c - m, w)]))) for m in range(1, c + 1)]
    # Wedge-drop radii: dropping k wedges turns them into caps -> (c + k, w - k), or (inf, w - k) if inf extra pieces exist
    rw = []
    for k in range(1, w):
        key = ("inf", w - k) if (is_inf_caps or is_inf_all) else (c + k, w - k)
        if key not in D:
            # Exact (c+k, w-k) >= (inf, w-k) always holds!
            key = ("inf", w - k)
        rw.append(min(1.0, iv_cbrt_up(up(X / D[key]))))
    # Empty-drop radius for a_i: dropping wedge W_i completely leaves (c, w - 1) or (inf, w - 1)
    if w > 1:
        a_key = ("inf", w - 1) if (is_inf_caps or is_inf_all) else (c, w - 1)
        if a_key not in D:
            a_key = ("inf", w - 1)
        r_a = min(1.0, iv_cbrt_up(up(X / D[a_key])))
    else:
        r_a = 1.0

    base = lam_iv + (IV(1.0) - lam_iv) * ALPHA
    cap_sum_hi = 0.0
    for r in rc:
        cap_sum_hi = up(cap_sum_hi + max_cap_obj_up(r, lam_iv))
    budget_W = dn(dn(1.0 - X) - up(base.hi + cap_sum_hi))

    tot_W_hi = 0.0
    for idx_w in range(w - 1):
        rw_others = rw[:idx_w] + rw[idx_w + 1:]
        ub_i = max_wedge_obj_certified(rw[idx_w], r_a, rc, rw_others, lam_iv)
        tot_W_hi = up(tot_W_hi + ub_i)

    margin = dn(budget_W - tot_W_hi)
    label = "(inf,inf)" if is_inf_all else (f"(inf,{w})[via ({c},{w})]" if is_inf_caps else f"({c},{w})")
    sys.stderr.write(
        f"  state {label:20s}: X={X:.6e}, lam={str(lam_frac):4s}, margin={margin:+.3e} "
        f"{'PASS' if margin >= 0.0 else 'FAIL'}\n"
    )
    return margin >= 0.0


def main():
    t0 = time.time()
    sys.stderr.write(f"Constants: PI=[{PI.lo:.15f}, {PI.hi:.15f}], ALPHA=[{ALPHA.lo:.15f}, {ALPHA.hi:.15f}]\n")

    # Step 1: Theorem 1 (V(W) <= (6/5) A(W) for ALL B-wedges avoiding 0)
    t1 = time.time()
    n1 = certify_theorem1(Fraction(6, 5))
    sys.stderr.write(f"[Theorem 1] Certified V(W) <= (6/5)*A(W) in {time.time()-t1:.2f}s ({n1} boxes)\n")

    # Step 2: Theorem 2 (Exact delta(2,1) and Direct Box-Certified delta(1,2))
    t2 = time.time()
    d01 = (IV(1.0) - ALPHA).lo
    d11 = (IV(0.5) - ALPHA).lo
    d02 = d11
    d21 = (IV(2.0) / (SQRT3 * IV(3.0)) - ALPHA).lo
    d12_target = 0.0785
    n2 = certify_delta_12(d12_target)
    sys.stderr.write(f"[Theorem 2] delta(2,1) >= {d21:.8f}, delta(1,2) >= {d12_target} in {time.time()-t2:.2f}s ({n2} boxes)\n")

    # Step 3: Theorem 3 (Clean inductive DP chain for delta_inf(inf, inf))
    t3 = time.time()
    D = {
        (0, 1): d01,
        (1, 1): d11,
        (0, 2): d02,
        (2, 1): d21,
        (1, 2): d12_target,
    }
    # Inductive certification schedule:
    # (c, w, target_X, lam_frac, is_inf_caps, is_inf_all)
    # Note: every ("inf", w) state uses ONLY already-certified ("inf", w') for w' < w and (c-m, w) for m >= 1!
    schedule = [
        (0, 3, 1.91e-2, Fraction(0, 1),   False, False),
        (3, 1, 1.15e-1, Fraction(13, 10), True,  False),  # certifies (inf, 1); base c<3: (2,1) >= 0.1889
        (2, 2, 4.02e-2, Fraction(13, 10), True,  False),  # certifies (inf, 2); base c<2: (1,2) >= 0.0785
        (1, 3, 3.00e-3, Fraction(7, 5),   True,  False),  # certifies (inf, 3); base c<1: (0,3) >= 0.0191
        (0, 4, 1.23e-4, Fraction(0, 1),   False, False),
        (1, 4, 7.05e-5, Fraction(6, 5),   True,  False),  # certifies (inf, 4); base c<1: (0,4) >= 1.23e-4
        (0, 5, 7.30e-9, Fraction(0, 1),   False, False),
        (1, 5, 6.95e-9, Fraction(6, 5),   True,  False),  # certifies (inf, 5); base c<1: (0,5) >= 7.30e-9
        (0, 6, 4.90e-9, Fraction(6, 5),   False, True),   # certifies (inf, inf); base w<6: (inf,5) >= 6.95e-9
    ]
    for c, w, X, lam_f, inf_c, inf_a in schedule:
        # Verify base cases for arbitrary extra caps / wedges explicitly:
        if inf_c:
            assert X <= D[(c - 1, w)], f"Base case c<{c} failed for ({c},{w})"
        if inf_a:
            assert X <= D[("inf", w - 1)], f"Base case w<{w} failed for (inf,inf)"
        ok = certify_state(c, w, X, lam_f, D, is_inf_caps=inf_c, is_inf_all=inf_a)
        assert ok, f"Failed to certify state ({c},{w}) at X={X}"
        D[(c, w)] = X
        if inf_c:
            D[("inf", w)] = X
        if inf_a:
            D[("inf", "inf")] = X

    delta_inf_inf = D[("inf", "inf")]
    sys.stderr.write(f"[Theorem 3] Certified delta_inf(inf, inf) >= {delta_inf_inf:.6e} in {time.time()-t3:.2f}s\n")

    # Step 4: Theorem 4 (Separated-Pearl Edge Embroidery)
    k_pearls = 9
    rp_f = Fraction(79, 5000)      # 0.0158
    step_f = Fraction(671, 10000)  # 0.0671 > 3*sqrt(2)*0.0158
    d_f = Fraction(1, 2) - Fraction(k_pearls - 1, 2) * step_f  # 0.2316

    rp_iv = iv_from_frac(rp_f)
    step_iv = iv_from_frac(step_f)
    d_iv = iv_from_frac(d_f)
    r_excl_iv = ETA * rp_iv

    assert step_iv.lo > (IV(2.0) * r_excl_iv).hi
    assert d_iv.lo > (IV(2.0) * rp_iv).hi
    assert (IV(1.0) / SQRT2).lo > (IV(2.0) * rp_iv).hi
    assert d_iv.lo > r_excl_iv.hi

    R_p = ZETA * d_iv - IV(2.0) * rp_iv
    assert R_p.lo > (IV(2.0) * rp_iv).hi
    area_p_6 = ALPHA + IV(6.0) * a_exact_iv((IV(2.0) * rp_iv) / R_p)
    assert area_p_6.lo > 1.0
    s_p = 5

    R_v = ZETA * d_iv - r_excl_iv
    assert R_v.lo > r_excl_iv.hi and R_v.hi <= ZETA.lo
    area_v_7 = OMEGA_V_FRAC + IV(7.0) * a_exact_iv(r_excl_iv / R_v)
    assert area_v_7.lo > 1.0
    s_v = 6

    M_per_tet = Fraction(6 * k_pearls - 4 * s_v, s_p + 1)
    assert M_per_tet == Fraction(5, 1)

    # Step 5: Global density bound phi_T <= 1 - b/(1 + b)
    vs_over_vt = IV(8.0) * SQRT2 * PI
    rp3 = rp_iv * rp_iv * rp_iv
    b_iv = iv_from_frac(M_per_tet) * vs_over_vt * rp3 * IV(delta_inf_inf)
    delta_t_lo = (b_iv / (IV(1.0) + b_iv)).lo
    phi_hi_float = up(1.0 - delta_t_lo)

    scale = 10**16
    deficit_int = math.floor(delta_t_lo * scale)
    while Fraction(scale - deficit_int, scale) < Fraction(phi_hi_float):
        deficit_int -= 1
    upper_frac = Fraction(scale - deficit_int, scale)
    assert upper_frac >= Fraction(phi_hi_float)

    sys.stderr.write(
        f"[Theorem 4-5] M/N={M_per_tet}, b_lo={b_iv.lo:.6e}, delta_t_lo={delta_t_lo:.6e}\n"
        f"Certified upper bound: {upper_frac.numerator}/{upper_frac.denominator} "
        f"(1 - {deficit_int}/10^16 = 1 - {deficit_int/scale:.6e})\n"
        f"Total runtime: {time.time()-t0:.2f}s\n"
    )
    print(json.dumps({"interval": ["4000/4671", f"{upper_frac.numerator}/{upper_frac.denominator}"]}))


if __name__ == "__main__":
    main()
