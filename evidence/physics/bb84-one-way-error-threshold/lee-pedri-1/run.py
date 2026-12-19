"""Certified interval enclosure for the one-way BB84 error threshold p*."""

from fractions import Fraction
import json
from mpmath import iv


def h2_point_iv(t_iv):
    """Rigorous interval enclosure of binary entropy h2(t) at a point interval t_iv subset [0, 1]."""
    lo = max(iv.mpf(0), iv.mpf(t_iv.a))
    hi = min(iv.mpf(1), iv.mpf(t_iv.b))
    assert lo <= hi
    box = iv.mpf([lo.a, hi.b])
    if box.b == 0 or box.a == 1:
        return iv.mpf(0)
    ln2 = iv.log(iv.mpf(2))
    term1 = iv.mpf(0) if box.b == 0 else -box * iv.log(box) / ln2
    one_minus = iv.mpf(1) - box
    term2 = iv.mpf(0) if one_minus.b == 0 else -one_minus * iv.log(one_minus) / ln2
    return term1 + term2


def chi_upper_iv(s_iv, c_iv):
    """Rigorous upper bound on chi(s, c) for all c in c_iv subset [0, 1].

    By unitary dilation |phi_x>|0> -> |phi'_x>|e_x> with <e_0|e_1> = c/c' in [0, 1]
    and the Data Processing Inequality for Holevo information, chi(s, c) is
    monotonically non-increasing in c on [0, 1]. Hence max_{c in [c_lo, c_hi]} chi(s, c)
    is attained at the point c = c_lo.
    """
    c_lo = max(iv.mpf(0), iv.mpf(c_iv.a))
    c_pt = iv.mpf([c_lo.a, c_lo.a])
    c2 = c_pt * c_pt
    eps = iv.mpf(1) - iv.mpf(2) * s_iv
    rad_arg = c2 + (eps * eps) * (iv.mpf(1) - c2)
    rad_arg = iv.mpf([max(iv.mpf(0).a, rad_arg.a), min(iv.mpf(1).b, rad_arg.b)])
    rad = iv.sqrt(rad_arg)
    arg1 = (iv.mpf(1) + c_pt) / iv.mpf(2)
    arg2 = (iv.mpf(1) + rad) / iv.mpf(2)
    return h2_point_iv(arg1) - h2_point_iv(arg2)


def abs_iv(x):
    if x.a >= 0:
        return x
    if x.b <= 0:
        return -x
    return iv.mpf([0, max(-x.a, x.b)])


def certify_lower_bound(p_rat, s_rat, max_depth=22):
    """Certify r_{1, s}(p, y) > 0 for all y in [0, p] via adaptive mpmath.iv subdivision."""
    iv.dps = 50
    p_iv = iv.mpf(p_rat.numerator) / iv.mpf(p_rat.denominator)
    s_iv = iv.mpf(s_rat.numerator) / iv.mpf(s_rat.denominator)
    one_minus_p = iv.mpf(1) - p_iv
    p_tilde = p_iv * (iv.mpf(1) - s_iv) + one_minus_p * s_iv
    bob_info = iv.mpf(1) - h2_point_iv(p_tilde)

    # Adaptive cover of [0, p_rat] in exact rationals
    stack = [(Fraction(0), p_rat, 0)]
    min_lb = None
    cells = 0
    while stack:
        y0, y1, depth = stack.pop()
        y_lo = iv.mpf(y0.numerator) / iv.mpf(y0.denominator)
        y_hi = iv.mpf(y1.numerator) / iv.mpf(y1.denominator)
        y_box = iv.mpf([y_lo.a, y_hi.b])

        c0 = abs_iv((iv.mpf(1) - iv.mpf(3) * p_iv + iv.mpf(2) * y_box) / one_minus_p)
        c1 = abs_iv((p_iv - iv.mpf(2) * y_box) / p_iv)
        eve_info = one_minus_p * chi_upper_iv(s_iv, c0) + p_iv * chi_upper_iv(s_iv, c1)
        rate = bob_info - eve_info

        if rate.a > 0:
            cells += 1
            if min_lb is None or rate.a < min_lb:
                min_lb = rate.a
        else:
            if depth >= max_depth:
                raise AssertionError(f"Failed to certify positivity on [{y0}, {y1}]: {rate}")
            mid = (y0 + y1) / 2
            stack.append((y0, mid, depth + 1))
            stack.append((mid, y1, depth + 1))
    assert cells > 0 and min_lb is not None and min_lb > 0
    return cells, float(min_lb)


class QSqrt2:
    """Exact arithmetic in Q(sqrt(2)): represents a + b*sqrt(2) with exact Fractions."""

    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a = Fraction(a)
        self.b = Fraction(b)

    def __add__(self, o):
        return QSqrt2(self.a + o.a, self.b + o.b)

    def __sub__(self, o):
        return QSqrt2(self.a - o.a, self.b - o.b)

    def __mul__(self, o):
        return QSqrt2(self.a * o.a + 2 * self.b * o.b, self.a * o.b + self.b * o.a)

    def __eq__(self, o):
        return self.a == o.a and self.b == o.b


def certify_upper_bound(u_rat):
    """Certify p* <= u_rat via exact Q(sqrt(2)) verification of the rank-2 symmetric extension."""
    # Exact p0 = (2 - sqrt(2))/4 = 1/2 - (1/4)*sqrt(2)
    p0 = QSqrt2(Fraction(1, 2), Fraction(-1, 4))
    one = QSqrt2(1, 0)
    half = QSqrt2(Fraction(1, 2), 0)

    # Verify (2 - sqrt(2))/4 < u_rat <= 1/2 in exact rational arithmetic:
    # (2 - sqrt(2))/4 < u  <=>  2 - 4u < sqrt(2).
    assert Fraction(0) < u_rat <= Fraction(1, 2)
    rhs = Fraction(2) - 4 * u_rat
    assert rhs > 0 and rhs * rhs < 2

    # Rank-2 symmetric extension rho_{ABB'} = |v0><v0| + |v1><v1|
    # with a = (2 + sqrt(2))/4, b = sqrt(2)/4, c = (2 - sqrt(2))/4.
    a = QSqrt2(Fraction(1, 2), Fraction(1, 4))
    b = QSqrt2(0, Fraction(1, 4))
    c = QSqrt2(Fraction(1, 2), Fraction(-1, 4))
    zero = QSqrt2(0, 0)

    # Normalization: a^2 + 2*b^2 + c^2 = 1
    assert a * a + QSqrt2(2) * b * b + c * c == one

    # Unnormalized vectors sqrt(2)|v0>, sqrt(2)|v1> in computational basis 4*A + 2*B + B'
    v0 = [zero] * 8
    v1 = [zero] * 8
    v0[0], v0[5], v0[6], v0[3] = a, b, b, c
    v1[7], v1[1], v1[2], v1[4] = a, b, b, c

    # rho3[i][j] = (v0[i]*v0[j] + v1[i]*v1[j]) / 2  (manifestly PSD of rank 2)
    rho3 = [[half * (v0[i] * v0[j] + v1[i] * v1[j]) for j in range(8)] for i in range(8)]

    # Verify trace = 1
    tr = zero
    for i in range(8):
        tr = tr + rho3[i][i]
    assert tr == one

    # Verify exact B <-> B' exchange symmetry: swap bits 0 and 1 of 3-bit index
    def swap_bbp(idx):
        return (idx & 4) | ((idx & 1) << 1) | ((idx & 2) >> 1)

    for i in range(8):
        for j in range(8):
            assert rho3[i][j] == rho3[swap_bbp(i)][swap_bbp(j)]

    # Compute exact partial trace Tr_{B'}(rho3)
    rho2 = [[rho3[2 * i][2 * j] + rho3[2 * i + 1][2 * j + 1] for j in range(4)] for i in range(4)]

    # Target Bell-diagonal state at p0 with y = p0^2:
    # qI = (1-p0)^2, qX = qZ = p0*(1-p0), qY = p0^2
    qI = (one - p0) * (one - p0)
    qX = p0 * (one - p0)
    qY = p0 * p0
    qZ = qX
    assert qI + qX + qY + qZ == one
    assert qX + qY == p0 and qZ + qY == p0

    target = [[zero] * 4 for _ in range(4)]
    target[0][0] = target[3][3] = half * (qI + qZ)
    target[0][3] = target[3][0] = half * (qI - qZ)
    target[1][1] = target[2][2] = half * (qX + qY)
    target[1][2] = target[2][1] = half * (qX - qY)

    for i in range(4):
        for j in range(4):
            assert rho2[i][j] == target[i][j]

    return True


def main():
    p_lo = Fraction(12412, 100000)       # 0.12412 = 3103/25000
    s_opt = Fraction(4999, 10000)        # noisy preprocessing parameter
    p_hi = Fraction(146446609407, 10**12)  # strict rational upper bound on (2 - sqrt(2))/4

    cells, min_rate = certify_lower_bound(p_lo, s_opt)
    assert certify_upper_bound(p_hi)

    print(f"Lower bound certified at p = {p_lo} (s = {s_opt}): {cells} interval cells, min rate >= {min_rate:.3e}")
    print(f"Upper bound certified at p = {p_hi} via exact Q(sqrt(2)) rank-2 symmetric extension at (2 - sqrt(2))/4")
    print(json.dumps({"interval": [f"{p_lo.numerator}/{p_lo.denominator}", f"{p_hi.numerator}/{p_hi.denominator}"]}))


if __name__ == "__main__":
    main()
