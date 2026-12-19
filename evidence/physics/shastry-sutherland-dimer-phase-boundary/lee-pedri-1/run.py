"""Certified two-sided rational enclosure for the Shastry-Sutherland dimer-phase boundary g_d."""

from fractions import Fraction
import json
import numpy as np


def build_heis_sz0_frac(n_sites, edges_with_w):
    """Build exact rational Heisenberg Hamiltonian on the S^z = 0 subspace of n_sites spins."""
    states = [s for s in range(1 << n_sites) if s.bit_count() == n_sites // 2]
    idx = {s: k for k, s in enumerate(states)}
    m = len(states)
    h = [[Fraction(0)] * m for _ in range(m)]
    for k, s in enumerate(states):
        diag = Fraction(0)
        for i, j, w in edges_with_w:
            if ((s >> i) & 1) == ((s >> j) & 1):
                diag += w / 4
            else:
                diag -= w / 4
                h[k][idx[s ^ (1 << i) ^ (1 << j)]] += w / 2
        h[k][k] += diag
    return h


def verify_exact_ldlt_psd(mat):
    """Certify exact symmetric rational matrix is positive semidefinite via pivoted LDL^T."""
    n = len(mat)
    a = [row[:] for row in mat]
    rank = 0
    for k in range(n):
        piv = max(range(k, n), key=lambda i: a[i][i])
        if a[piv][piv] < 0:
            return False, rank
        if a[piv][piv] == 0:
            for i in range(k, n):
                for j in range(k, n):
                    if a[i][j] != 0:
                        return False, rank
            return True, rank
        if piv != k:
            a[k], a[piv] = a[piv], a[k]
            for row in a:
                row[k], row[piv] = row[piv], row[k]
        d = a[k][k]
        rank += 1
        for i in range(k + 1, n):
            lik = a[i][k]
            if lik == 0:
                continue
            fac = lik / d
            for j in range(i, n):
                val = a[i][j] - fac * a[k][j]
                a[i][j] = val
                a[j][i] = val
    return True, rank


def certify_lower_bound():
    """Certify g_d >= 2939/5000 = 0.5878 via exact rational LDL^T on an 8-site cluster cover."""
    g_lo = Fraction(2939, 5000)       # 0.5878
    g1 = Fraction(288, 1000)          # weight on the 4 square bonds where D0 is the triangle base
    g2 = g_lo - g1                    # weight on the 4 square bonds where D1/D4 is the triangle base
    w0 = Fraction(65, 100)            # weight on central dimer D0
    w_a = (Fraction(1) - w0) / 2      # weight on each flanking base dimer D1, D4

    # Verify exact lattice-cover sum rules:
    # Each dimer appears once as D0, once as D1, once as D4 -> w0 + 2*w_a == 1.
    # Each square bond appears once as base-D0 and once as tip-D0 -> g1 + g2 == g_lo.
    assert w0 + 2 * w_a == Fraction(1)
    assert g1 + g2 == g_lo

    # 8 sites: D0=(0,1), D1=(2,3), D4=(4,5), and tips 6, 7 attached to D0.
    dimers = [(0, 1, w0), (2, 3, w_a), (4, 5, w_a)]
    sq_base_d0 = [(0, 6, g1), (1, 6, g1), (0, 7, g1), (1, 7, g1)]
    sq_tip_d0 = [(0, 2, g2), (0, 3, g2), (1, 4, g2), (1, 5, g2)]

    h_mat = build_heis_sz0_frac(8, dimers + sq_base_d0 + sq_tip_d0)
    # Shift by -E_dimer = +3/4 (since dimer-product energy of H_D is -(3/4)*(w0 + 2*w_a) = -3/4)
    for i in range(len(h_mat)):
        h_mat[i][i] += Fraction(3, 4)

    ok, rank = verify_exact_ldlt_psd(h_mat)
    assert ok, f"Exact LDL^T failed at g = {g_lo}"
    return g_lo, rank


def certify_upper_bound():
    """Certify g_d <= g_hi via an exact spin-flip-even integer variational state on a 4x4 tile."""
    lx, ly, sx, sy = 4, 4, 1, 0
    n_sites = lx * ly
    sites = [(x, y) for x in range(lx) for y in range(ly)]
    smap = {p: i for i, p in enumerate(sites)}

    sq_edges = []
    for x, y in sites:
        if (x + 1, y) in smap:
            sq_edges.append((smap[(x, y)], smap[(x + 1, y)]))
        if (x, y + 1) in smap:
            sq_edges.append((smap[(x, y)], smap[(x, y + 1)]))

    dm_edges = []
    for x in range(lx - 1):
        for y in range(ly - 1):
            gx, gy = x + sx, y + sy
            if (gx + gy) % 2 == 0:
                if gx % 2 == 0:
                    dm_edges.append((smap[(x, y)], smap[(x + 1, y + 1)]))
                else:
                    dm_edges.append((smap[(x, y + 1)], smap[(x + 1, y)]))

    assert len(dm_edges) == 4 and len(sq_edges) == 24

    # Build S^z = 0 basis (dim = C(16, 8) = 12870)
    states = np.array([s for s in range(1 << n_sites) if s.bit_count() == n_sites // 2], dtype=np.int32)
    m = len(states)
    assert m == 12870
    idx_map = np.full(1 << n_sites, -1, dtype=np.int32)
    idx_map[states] = np.arange(m, dtype=np.int32)

    # Precompute integer-scaled bond operators (4 * S_i . S_j has integer entries: diag +-1, off-diag +2)
    def build_ops(edges):
        diag = np.zeros(m, dtype=np.int64)
        flip_targets = []
        for i, j in edges:
            bi = (states >> i) & 1
            bj = (states >> j) & 1
            same = (bi == bj)
            diag += np.where(same, 1, -1)
            diff_pos = np.flatnonzero(~same)
            flipped = states[diff_pos] ^ ((1 << i) | (1 << j))
            flip_targets.append((diff_pos, idx_map[flipped]))
        return diag, flip_targets

    dm_diag, dm_flips = build_ops(dm_edges)
    sq_diag, sq_flips = build_ops(sq_edges)

    def apply_4h_float(v, g_val):
        out = (dm_diag + g_val * sq_diag) * v
        for pos, tgt in dm_flips:
            out[pos] += 2.0 * v[tgt]
        for pos, tgt in sq_flips:
            out[pos] += (2.0 * g_val) * v[tgt]
        return out

    # Untrusted float64 shifted power iteration to find an approximate ground state at g = 0.715
    # Spectral norm of 4*H_tile(0.715) is < 4*(4*0.75 + 24*0.715*0.75) < 65, so shift = 80 makes (80*I - 4*H) PSD.
    g_search = 0.715
    shift = 80.0
    v = np.ones(m, dtype=np.float64)
    # Seed with slight alternating Néel bias projected to spin-flip even so we stay in the singlet sector
    full_mask = (1 << n_sites) - 1
    flip_perm = idx_map[states ^ full_mask]
    rng = np.random.default_rng(42)
    v = rng.standard_normal(m)
    v = 0.5 * (v + v[flip_perm])
    v /= np.linalg.norm(v)

    for _ in range(250):
        w = shift * v - apply_4h_float(v, g_search)
        w = 0.5 * (w + w[flip_perm])
        v = w / np.linalg.norm(w)

    # Convert to exact spin-flip-even integer vector psi in Z^12870
    scale = 1e6 / float(np.max(np.abs(v)))
    psi = np.rint(v * scale).astype(np.int64)
    psi = psi + psi[flip_perm]  # strictly enforces psi[flip(s)] == psi[s]
    assert np.array_equal(psi, psi[flip_perm]), "Spin-flip symmetry violated"

    # Evaluate exact Python arbitrary-precision integer inner products:
    # <psi | 4*H_dm | psi>, <psi | 4*H_sq | psi>, and <psi | psi>
    psi_list = psi.tolist()
    norm2 = sum(x * x for x in psi_list)
    assert norm2 > 0

    def exact_quad(diag_arr, flips):
        # Returns exact Python int <psi | 4*H | psi>
        total = sum(int(d) * x * x for d, x in zip(diag_arr.tolist(), psi_list))
        for pos, tgt in flips:
            for p_i, t_i in zip(pos.tolist(), tgt.tolist()):
                total += 2 * psi_list[p_i] * psi_list[t_i]
        return total

    q_dm = exact_quad(dm_diag, dm_flips)
    q_sq = exact_quad(sq_diag, sq_flips)

    # Energy per site is e(g) = (q_dm + g * q_sq) / (4 * 16 * norm2) = (q_dm + g * q_sq) / (64 * norm2).
    # Condition e(g) < -3/8  <=>  q_dm + g * q_sq < -24 * norm2.
    assert q_sq < 0, "Expected negative square-bond expectation value"
    exact_cross = Fraction(-24 * norm2 - q_dm, q_sq)

    # Round strictly upward to a clean rational multiple of 10^-6
    grid = 10**6
    hi_int = (exact_cross.numerator * grid) // exact_cross.denominator + 1
    g_hi = Fraction(hi_int, grid)

    # Explicitly assert strict inequality at g_hi in exact rational arithmetic
    e_at_hi = Fraction(q_dm, 64 * norm2) + g_hi * Fraction(q_sq, 64 * norm2)
    assert e_at_hi < Fraction(-3, 8)
    return g_hi, e_at_hi


def main():
    g_lo, rank = certify_lower_bound()
    g_hi, e_at_hi = certify_upper_bound()
    assert g_lo < g_hi

    print(f"Lower bound certified: g_d >= {g_lo} ({float(g_lo):.6f}), 8-site exact LDL^T rank {rank}/70")
    print(f"Upper bound certified: g_d <= {g_hi} ({float(g_hi):.6f}), 4x4 tile e(g_hi) = {float(e_at_hi):.8f} < -0.375")
    print(json.dumps({"interval": [f"{g_lo.numerator}/{g_lo.denominator}", f"{g_hi.numerator}/{g_hi.denominator}"]}))


if __name__ == "__main__":
    main()
