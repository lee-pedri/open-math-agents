"""Certified exact-rational upper bound for the two-electron critical nuclear charge Z_c."""

from fractions import Fraction
import json
import math
import numpy as np


FACT = [math.factorial(k) for k in range(45)]
COMB = [[math.comb(n, k) for k in range(n + 1)] for n in range(20)]


def build_m_table_float(a, b, max_i, max_j, max_k):
    """Float64 table of M(i, j, k; a, b) = 8 * int r1^i r2^j r12^k e^{-a r1 - b r2} dr1 dr2 dr12."""
    p, q, w = b / 2.0, a / 2.0, (a + b) / 2.0
    fx = [FACT[n] / (p ** (n + 1)) for n in range(max_j + max_k + 2)]
    fy = [FACT[n] / (q ** (n + 1)) for n in range(max_i + max_k + 2)]
    fz = [FACT[n] / (w ** (n + 1)) for n in range(max_i + max_j + 2)]
    sxy = {}
    for k in range(max_k + 1):
        for a0 in range(max_j + 1):
            for b0 in range(max_i + 1):
                sxy[(a0, b0, k)] = sum(COMB[k][p3] * fx[a0 + p3] * fy[b0 + k - p3] for p3 in range(k + 1))
    m_tab = {}
    for i in range(max_i + 1):
        for j in range(max_j + 1):
            for k in range(max_k + 1):
                s = 0.0
                for p1 in range(i + 1):
                    ci = COMB[i][p1]
                    for p2 in range(j + 1):
                        s += ci * COMB[j][p2] * sxy[(p2, p1, k)] * fz[i - p1 + j - p2]
                m_tab[(i, j, k)] = s * (2.0 / (2.0 ** (i + j + k)))
    return m_tab


def build_m_table_exact(a, b, max_i, max_j, max_k):
    """Exact Fraction table of M(i, j, k; a, b) via perimetric coordinates x, y, z in [0, inf)."""
    p, q, w = b / 2, a / 2, (a + b) / 2
    fx = [Fraction(FACT[n]) / (p ** (n + 1)) for n in range(max_j + max_k + 2)]
    fy = [Fraction(FACT[n]) / (q ** (n + 1)) for n in range(max_i + max_k + 2)]
    fz = [Fraction(FACT[n]) / (w ** (n + 1)) for n in range(max_i + max_j + 2)]
    sxy = {}
    for k in range(max_k + 1):
        for a0 in range(max_j + 1):
            for b0 in range(max_i + 1):
                acc = Fraction(0)
                for p3 in range(k + 1):
                    acc += COMB[k][p3] * fx[a0 + p3] * fy[b0 + k - p3]
                sxy[(a0, b0, k)] = acc
    m_tab = {}
    for i in range(max_i + 1):
        for j in range(max_j + 1):
            for k in range(max_k + 1):
                acc = Fraction(0)
                for p1 in range(i + 1):
                    ci = COMB[i][p1]
                    for p2 in range(j + 1):
                        acc += ci * COMB[j][p2] * sxy[(p2, p1, k)] * fz[i - p1 + j - p2]
                m_tab[(i, j, k)] = acc * Fraction(2, 1 << (i + j + k))
    return m_tab


def elem_unsym(t1, t2, m_cache, exact=False):
    """Matrix elements <t1 | (1, T, V_nuc, V_ee) | t2> / pi^2 for e^{-a r1 - b r2} r1^i r2^j u^k."""
    a1, b1, i1, j1, k1 = t1
    a2, b2, i2, j2, k2 = t2
    if exact:
        key = (a1 + a2, b1 + b2)
        if key not in m_cache:
            m_cache[key] = build_m_table_exact(a1 + a2, b1 + b2, 11, 11, 11)
        zero = Fraction(0)
        half = Fraction(1, 2)
        quarter = Fraction(1, 4)
    else:
        key = (round(a1 + a2, 12), round(b1 + b2, 12))
        if key not in m_cache:
            m_cache[key] = build_m_table_float(a1 + a2, b1 + b2, 11, 11, 11)
        zero = 0.0
        half = 0.5
        quarter = 0.25

    m_tab = m_cache[key]
    ii = i1 + i2
    jj = j1 + j2
    kk = k1 + k2

    def g(di, dj, dk):
        if ii + di < 0 or jj + dj < 0 or kk + dk < 0:
            return zero
        return m_tab[(ii + di, jj + dj, kk + dk)]

    s = g(1, 1, 1)
    vn = -(g(1, 0, 1) + g(0, 1, 1))
    ve = g(1, 1, 0)

    def d1d1(di, dj, dk):
        r = a1 * a2 * g(di, dj, dk)
        if i1:
            r -= i1 * a2 * g(di - 1, dj, dk)
        if i2:
            r -= a1 * i2 * g(di - 1, dj, dk)
        if i1 and i2:
            r += i1 * i2 * g(di - 2, dj, dk)
        return r

    def d2d2(di, dj, dk):
        r = b1 * b2 * g(di, dj, dk)
        if j1:
            r -= j1 * b2 * g(di, dj - 1, dk)
        if j2:
            r -= b1 * j2 * g(di, dj - 1, dk)
        if j1 and j2:
            r += j1 * j2 * g(di, dj - 2, dk)
        return r

    def d1du(di, dj, dk, ia, aa, kb):
        if not kb:
            return zero
        r = -aa * kb * g(di, dj, dk - 1)
        if ia:
            r += ia * kb * g(di - 1, dj, dk - 1)
        return r

    def d2du(di, dj, dk, jb, bb, ka):
        if not ka:
            return zero
        r = -bb * ka * g(di, dj, dk - 1)
        if jb:
            r += jb * ka * g(di, dj - 1, dk - 1)
        return r

    t_val = half * (d1d1(1, 1, 1) + d2d2(1, 1, 1))
    if k1 and k2:
        t_val += k1 * k2 * g(1, 1, -1)
    for ia, aa, kb in ((i1, a1, k2), (i2, a2, k1)):
        t_val += quarter * (d1du(2, 1, 0, ia, aa, kb) + d1du(0, 1, 2, ia, aa, kb) - d1du(0, 3, 0, ia, aa, kb))
    for jb, bb, ka in ((j1, b1, k2), (j2, b2, k1)):
        t_val += quarter * (d2du(1, 2, 0, jb, bb, ka) + d2du(1, 0, 2, jb, bb, ka) - d2du(3, 0, 0, jb, bb, ka))
    return s, t_val, vn, ve


def solve_gen_eigh_numpy(h_mat, s_mat, rcond=1e-11):
    """Pure-NumPy untrusted heuristic solver with diagonal preconditioning."""
    d_inv = 1.0 / np.sqrt(np.diag(s_mat))
    s_n = (d_inv[:, None] * s_mat) * d_inv[None, :]
    h_n = (d_inv[:, None] * h_mat) * d_inv[None, :]
    evals, evecs = np.linalg.eigh(s_n)
    keep = evals > rcond * float(evals.max())
    w_inv_sqrt = evecs[:, keep] / np.sqrt(evals[keep])
    h_red = w_inv_sqrt.T @ h_n @ w_inv_sqrt
    h_red = 0.5 * (h_red + h_red.T)
    _, y = np.linalg.eigh(h_red)
    return d_inv * (w_inv_sqrt @ y[:, 0])


def main():
    # Multi-scale exact rational asymmetric basis:
    # phi_p = e^{-a r1 - b r2} r1^i r2^j r12^k + e^{-b r1 - a r2} r1^j r2^i r12^k
    scales = [
        (Fraction(91, 100), Fraction(1, 4), 4),
        (Fraction(91, 100), Fraction(7, 100), 4),
        (Fraction(19, 20), Fraction(3, 5), 3),
    ]
    basis_r = []
    for a, b, om in scales:
        for i in range(om + 1):
            for j in range(om + 1):
                for k in range(om + 1):
                    if i + j + k <= om:
                        basis_r.append((a, b, i, j, k))
    basis_f = [(float(a), float(b), i, j, k) for (a, b, i, j, k) in basis_r]
    n_basis = len(basis_r)

    # Step 1 (untrusted float64 heuristic): find trial vector c near Z = 0.911035
    s_f = np.zeros((n_basis, n_basis))
    t_f = np.zeros((n_basis, n_basis))
    vn_f = np.zeros((n_basis, n_basis))
    ve_f = np.zeros((n_basis, n_basis))
    cache_f = {}
    for p in range(n_basis):
        t1 = basis_f[p]
        for q in range(p, n_basis):
            t2 = basis_f[q]
            t2s = (t2[1], t2[0], t2[3], t2[2], t2[4])
            s1, k1, n1, e1 = elem_unsym(t1, t2, cache_f, exact=False)
            s2, k2, n2, e2 = elem_unsym(t1, t2s, cache_f, exact=False)
            s_f[p, q] = s_f[q, p] = 2.0 * (s1 + s2)
            t_f[p, q] = t_f[q, p] = 2.0 * (k1 + k2)
            vn_f[p, q] = vn_f[q, p] = 2.0 * (n1 + n2)
            ve_f[p, q] = ve_f[q, p] = 2.0 * (e1 + e2)

    z_search = 0.911035
    c_f = solve_gen_eigh_numpy(t_f + z_search * vn_f + ve_f, s_f)
    scale = 1e12 / float(np.max(np.abs(c_f)))
    c_int = [int(round(x * scale)) for x in c_f]

    # Step 2 (100% exact rational verification): evaluate quadratic forms in fractions.Fraction
    cache_r = {}
    q_s = Fraction(0)
    q_t = Fraction(0)
    q_vn = Fraction(0)
    q_ve = Fraction(0)
    for p in range(n_basis):
        cp = c_int[p]
        if cp == 0:
            continue
        t1 = basis_r[p]
        for q in range(p, n_basis):
            cq = c_int[q]
            if cq == 0:
                continue
            t2 = basis_r[q]
            t2s = (t2[1], t2[0], t2[3], t2[2], t2[4])
            s1, k1, n1, e1 = elem_unsym(t1, t2, cache_r, exact=True)
            s2, k2, n2, e2 = elem_unsym(t1, t2s, cache_r, exact=True)
            mult = 2 * cp * cq if p == q else 4 * cp * cq
            q_s += mult * (s1 + s2)
            q_t += mult * (k1 + k2)
            q_vn += mult * (n1 + n2)
            q_ve += mult * (e1 + e2)

    assert q_s > 0

    # Find exact rational Z_hi where Q(Z) = q_t + Z*q_vn + q_ve + (Z^2/2)*q_s < 0
    a_coef = 0.5 * float(q_s)
    b_coef = float(q_vn)
    c_coef = float(q_t + q_ve)
    disc = b_coef * b_coef - 4.0 * a_coef * c_coef
    assert disc > 0
    z_root = (-b_coef - math.sqrt(disc)) / (2.0 * a_coef)

    grid = 10**7
    hi_int = int(math.floor(z_root * grid)) + 1
    while True:
        z_hi = Fraction(hi_int, grid)
        val = q_t + z_hi * q_vn + q_ve + (z_hi * z_hi * q_s) / 2
        if val < 0:
            break
        hi_int += 1

    # Lower bound: Lieb's theorem N < 2Z + 1 => Z_c >= 1/2
    z_lo = Fraction(1, 2)
    assert z_lo < z_hi
    e_hi = (q_t + z_hi * q_vn + q_ve) / q_s
    thr_hi = -(z_hi * z_hi) / 2
    assert e_hi < thr_hi

    print(f"Basis size: {n_basis} symmetric asymmetric-scale Hylleraas terms")
    print(f"Certified Z_c <= {z_hi} ({float(z_hi):.7f}): E - (-Z^2/2) = {float(e_hi - thr_hi):.3e} < 0")
    print(json.dumps({"interval": [f"{z_lo.numerator}/{z_lo.denominator}", f"{z_hi.numerator}/{z_hi.denominator}"]}))


if __name__ == "__main__":
    main()
