"""Certified interval enclosure for the monomer-dimer entropy h_hc of the honeycomb lattice."""

from fractions import Fraction
import json
import mpmath
from mpmath import iv
import numpy as np


# Exact 1-column vertical-pair factor M4 on {00, 01, 10, 11}:
# (u, v) = 2^(# pairs with both vertices free in u|v) if u & v == 0 else 0.
M4_F = np.array(
    [[2, 1, 1, 1], [1, 0, 1, 0], [1, 1, 0, 0], [1, 0, 0, 0]],
    dtype=np.float64,
)
M4_I = np.array(
    [[2, 1, 1, 1], [1, 0, 1, 0], [1, 1, 0, 0], [1, 0, 0, 0]],
    dtype=np.int64,
)
LIMB_BITS = 28
LIMB_BASE = 1 << LIMB_BITS


def apply_float(v, p):
    """Untrusted float64 power-iteration step w = (A_0 S) v for width 2p."""
    n_states = 1 << (2 * p)
    idx = np.arange(n_states, dtype=np.int64)
    s_idx = ((idx << 1) & (n_states - 1)) | (idx >> (2 * p - 1))
    w = v[s_idx].reshape([4] * p)
    for axis in range(p):
        w = np.moveaxis(np.tensordot(M4_F, w, axes=([1], [axis])), 0, axis)
    return w.reshape(n_states)


def apply_exact_limbs(v_hi, v_lo, p):
    """Exact overflow-checked integer product w = (A_0 S)(v_hi * 2^28 + v_lo).

    Each limb stays strictly below 2^60 throughout the Kronecker contractions,
    so NumPy int64 arithmetic is 100% exact with zero overflow.
    """
    n_states = 1 << (2 * p)
    idx = np.arange(n_states, dtype=np.int64)
    s_idx = ((idx << 1) & (n_states - 1)) | (idx >> (2 * p - 1))

    w_hi = v_hi[s_idx].reshape([4] * p)
    w_lo = v_lo[s_idx].reshape([4] * p)
    for axis in range(p):
        w_hi = np.moveaxis(np.tensordot(M4_I, w_hi, axes=([1], [axis])), 0, axis)
        w_lo = np.moveaxis(np.tensordot(M4_I, w_lo, axes=([1], [axis])), 0, axis)
        assert int(w_hi.max()) < (1 << 60) and int(w_hi.min()) >= 0
        assert int(w_lo.max()) < (1 << 60) and int(w_lo.min()) >= 0
    return w_hi.reshape(n_states), w_lo.reshape(n_states)


def certify_perron_root(p, iters=70):
    """Certify exact rational bounds lo <= rho(A_0^{(2p)} S) <= hi via Collatz-Wielandt."""
    n_states = 1 << (2 * p)
    v = np.ones(n_states, dtype=np.float64)
    v /= np.linalg.norm(v)
    for _ in range(iters):
        v2 = apply_float(v, p)
        v = v2 / np.linalg.norm(v2)

    # Convert float64 heuristic eigenvector to an exact positive 54-bit integer vector
    # split into two 28-bit limbs: vi = v_hi * 2^28 + v_lo.
    scale = float(1 << 54) / float(v.max())
    v_scaled = np.rint(v * scale)
    assert float(v_scaled.min()) >= 1.0
    v_hi = np.floor(v_scaled / float(LIMB_BASE)).astype(np.int64)
    v_lo = np.rint(v_scaled - v_hi.astype(np.float64) * float(LIMB_BASE)).astype(np.int64)
    carry = v_lo >> LIMB_BITS
    v_hi = v_hi + carry
    v_lo = v_lo - (carry << LIMB_BITS)
    assert int(v_hi.min()) >= 0 and int(v_lo.min()) >= 0 and int(v_lo.max()) < LIMB_BASE

    w_hi, w_lo = apply_exact_limbs(v_hi, v_lo, p)

    # Exact Python-int Collatz-Wielandt min and max of w_i / v_i over all i
    vh_list = v_hi.tolist()
    vl_list = v_lo.tolist()
    wh_list = w_hi.tolist()
    wl_list = w_lo.tolist()

    a_min = None
    b_min = None
    a_max = None
    b_max = None
    for vh, vl, wh, wl in zip(vh_list, vl_list, wh_list, wl_list):
        vk = (vh << LIMB_BITS) + vl
        wk = (wh << LIMB_BITS) + wl
        assert vk > 0 and wk > 0
        if a_min is None:
            a_min = a_max = wk
            b_min = b_max = vk
        else:
            if wk * b_min < a_min * vk:
                a_min, b_min = wk, vk
            if wk * b_max > a_max * vk:
                a_max, b_max = wk, vk

    return Fraction(a_min, b_min), Fraction(a_max, b_max)


def verify_small_counts():
    """Sanity-check exact open-boundary matching counts M(1,2)=2, M(2,3)=18, M(2,5)=148, M(4,4)=2679."""
    def m_open(m, n):
        dp = {0: 1}
        for j in range(1, n + 1):
            ndp = {}
            v_edges = [i - 1 for i in range(1, m) if (i + j) % 2 == 0]
            for u, cnt in dp.items():
                if j == n:
                    vs = [0]
                else:
                    comp = ((1 << m) - 1) ^ u
                    vs = []
                    sub = comp
                    while True:
                        vs.append(sub)
                        if sub == 0:
                            break
                        sub = (sub - 1) & comp
                for v in vs:
                    used = u | v
                    ways = 1
                    for i in v_edges:
                        if not (used & (1 << i)) and not (used & (1 << (i + 1))):
                            ways *= 2
                    ndp[v] = ndp.get(v, 0) + cnt * ways
            dp = ndp
        return dp.get(0, 0)

    assert m_open(1, 2) == 2
    assert m_open(2, 3) == 18
    assert m_open(2, 5) == 148
    assert m_open(4, 4) == 2679


def main():
    verify_small_counts()

    # Certify exact rational Collatz-Wielandt bounds on rho(A_0^{(2p)} S) for p = 7 (2p = 14) and p = 8 (2p = 16)
    r7_lo, r7_hi = certify_perron_root(7)
    r8_lo, r8_hi = certify_perron_root(8)

    iv.dps = 50
    mpmath.mp.dps = 50
    h7_hi = iv.log(iv.mpf(r7_hi.numerator) / iv.mpf(r7_hi.denominator)) / iv.mpf(14)
    h8_lo = iv.log(iv.mpf(r8_lo.numerator) / iv.mpf(r8_lo.denominator)) / iv.mpf(16)
    h8_hi = iv.log(iv.mpf(r8_hi.numerator) / iv.mpf(r8_hi.denominator)) / iv.mpf(16)

    # Reflection-positivity / log-convexity theorem (Friedland-Peled 2005):
    #   p * h_per(2p) - (p - 1) * h_per(2p - 2) <= h_hc <= h_per(2p)
    lb_iv = iv.mpf(8) * h8_lo - iv.mpf(7) * h7_hi
    ub_iv = h8_hi

    # Outward-round to exact decimal rationals at 10^-15 precision, verified in interval arithmetic
    scale = 10**15
    lo_int = int(float(lb_iv.a) * scale) - 1
    hi_int = int(float(ub_iv.b) * scale) + 1
    while not (iv.mpf(lo_int) / iv.mpf(scale) <= lb_iv.a):
        lo_int -= 1
    while not (iv.mpf(hi_int) / iv.mpf(scale) >= ub_iv.b):
        hi_int += 1

    lo_rat = Fraction(lo_int, scale)
    hi_rat = Fraction(hi_int, scale)
    assert lo_rat < hi_rat

    print(f"Verified h_per(14) <= {float(h7_hi.b):.16f}")
    print(f"Verified h_per(16) in [{float(h8_lo.a):.16f}, {float(h8_hi.b):.16f}]")
    print(f"Certified interval: [{lo_int / scale:.15f}, {hi_int / scale:.15f}], width = {float(hi_rat - lo_rat):.3e}")
    print(json.dumps({"interval": [f"{lo_rat.numerator}/{lo_rat.denominator}", f"{hi_rat.numerator}/{hi_rat.denominator}"]}))


if __name__ == "__main__":
    main()
