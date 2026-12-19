# Certified Enclosure for the Diamond-Lattice Ice Residual Entropy

## Claim

$$w \in \left[\frac{3}{2},\; \frac{1525139}{1000000}\right] = [1.5,\; 1.525139]$$

This strictly improves the refereed upper bound $w \le (9/2)^{1/3} \approx 1.650964$ (Las Vergnas 1990), the 2D square-ice upper bound $(4/3)^{3/2} \approx 1.539601$, and the preprint upper bound $w \le 1.52769873835$ (Chen & Ran, arXiv:2608.07613).

## Proof

### 1. Lower bound
For every finite 4-regular graph $G$ on $N$ vertices, the number of Eulerian orientations satisfies $E(G) \ge (3/2)^N$ (Lieb–Wu; Schrijver 1983). Taking $N$-th roots gives $w \ge 3/2$.

### 2. Coordinate system and periodic torus
Use the orthogonal integer coordinates $(u, v, z)$ aligned with $[110]$, $[1\bar{1}0]$, and $[001]$ via $x = u + v$, $y = u - v$, $z = z$. The periodic diamond lattice $D(2p, 2q, 4r)$ has $N = 4pqr$ vertices:
- $z \equiv 0 \pmod 4$: $u$ even, $v$ even ($A$-sites),
- $z \equiv 1 \pmod 4$: $u$ odd, $v$ even ($B$-sites),
- $z \equiv 2 \pmod 4$: $u$ odd, $v$ odd ($A$-sites),
- $z \equiv 3 \pmod 4$: $u$ even, $v$ odd ($B$-sites).

Edges connect each vertex to two neighbors in $u \pm 1$ (fixed $v$) and two neighbors in $v \pm 1$ (fixed $u$):
- At $u$ even: in-plane $v$-edges connect $(u, v_{\text{even}}, 4k) \leftrightarrow (u, v_{\text{even}} \pm 1, 4k - 1)$; cut $u$-edges connect $(u, v_{\text{even}}, 4k) \leftrightarrow (u \pm 1, v_{\text{even}}, 4k + 1)$ and $(u, v_{\text{odd}}, 4k + 3) \leftrightarrow (u \pm 1, v_{\text{odd}}, 4k + 2)$.
- At $u$ odd: in-plane $v$-edges connect $(u, v_{\text{even}}, 4k + 1) \leftrightarrow (u, v_{\text{even}} \pm 1, 4k + 2)$.

### 3. Schatten–Hölder reduction along $[110]$ ($u$-direction)
Let $A$ and $B$ be the slice-to-slice transfer matrices along $u$ for even and odd $u$, respectively, indexed by the $2qr$ edges crossing a half-integer plane $u = k + 1/2$ (oriented $+1$ in the $+u$ direction).
- **Symmetry:** Under reflection $u \mapsto -u$ (fixing slice $u = 0$) combined with reversing all in-plane arrows, left and right cut configurations swap bijectively, so $A = A^T$. Likewise $B = B^T$.
- **Orthogonal similarity:** The lattice shift $S : (v, z) \mapsto (v + 1, z + 2)$ is a permutation matrix satisfying $B = S A S^{-1}$.

For $L_u = 10a$ ($2p = 10a$), define $X = B A B A B$ and $Y = A B A B A$. Both $X$ and $Y$ are real symmetric ($X^T = X$, $Y^T = Y$) and orthogonally similar ($Y = S^{-1} X S$). By the Schatten $2a$-norm Hölder (von Neumann trace) inequality,
$$E(D(10a, 2q, 4r)) = \operatorname{Tr}\big((A B)^{5a}\big) = \operatorname{Tr}\big((X Y)^a\big) \le \| X \|_{2a}^a \| Y \|_{2a}^a = \operatorname{Tr}(X^{2a}).$$
Since $X$ is real symmetric, $X^2 \succeq 0$ has nonnegative real eigenvalues, so
$$\operatorname{Tr}(X^{2a}) = \sum_i \lambda_i(X^2)^a \le \left(\sum_i \lambda_i(X^2)\right)^a = \big(\operatorname{Tr}(X^2)\big)^a.$$
Here $\operatorname{Tr}(X^2) = \operatorname{Tr}(B A B A B B A B A B) = E(G_{10}(10, 2q, 4r))$ is the number of Eulerian orientations of the 4-regular periodic graph $G_{10}(10, 2q, 4r)$ with $u$-slice sequence `B A B A B B A B A B`.

### 4. Schatten–Hölder reduction along $[1\bar{1}0]$ ($v$-direction)
In $G_{10}(10, 2q, 4r)$, let $C$ and $D$ be the slice-to-slice transfer matrices along $v$ for even and odd $v$, respectively, indexed by the $10r$ cut edges crossing a half-integer plane $v = m + 1/2$.
- **Symmetry:** Reflection $v \mapsto -v$ combined with in-plane arrow reversal shows $C = C^T$ and $D = D^T$.
- **Orthogonal similarity:** In the cut-edge basis, $C = C_{10}^{\otimes r}$ (disjoint 10-cycles along $u$, one at each $k \in \mathbb{Z}/r\mathbb{Z}$), and $D = S_A C S_A^{-1}$ where $S_A$ shifts $k \mapsto k + 1$ on the four $A$-slices $u \in \{1, 3, 6, 8\}$ and fixes $k$ on the six $B$-slices. Let $P_z$ be the $z$-reversal permutation $k \mapsto -k \pmod r$, which satisfies $P_z C P_z^{-1} = C$ and $P_z S_A P_z^{-1} = S_A^{-1}$. Then the permutation matrix $Q = S_A P_z$ satisfies $Q C Q^{-1} = D$ and $Q D Q^{-1} = C$.

For $L_v = 6b$ ($2q = 6b$), define $U = C D C$ and $V = D C D$. Both are real symmetric and orthogonally similar ($Q U Q^{-1} = V$). Applying the same Schatten $2b$-norm Hölder inequality and positivity of $U^2 \succeq 0$ gives
$$E(G_{10}(10, 6b, 4r)) = \operatorname{Tr}\big((C D)^{3b}\big) = \operatorname{Tr}\big((U V)^b\big) \le \operatorname{Tr}(U^{2b}) \le \big(\operatorname{Tr}(U^2)\big)^b.$$
Here $\operatorname{Tr}(U^2) = E(G_{10, 6}(10, 6, 4r))$ is the Eulerian orientation count of the periodic tube $G_{10, 6}(10, 6, 4r)$ with $u$-sequence `B A B A B B A B A B` and $v$-sequence `C D C C D C` ($60r$ vertices).

Combining Steps 3 and 4,
$$E(D(10a, 6b, 4r))^{1 / (60 a b r)} \le E(G_{10, 6}(10, 6, 4r))^{1 / (60 r)}.$$

### 5. Transfer matrix along $z$ and exact Collatz–Wielandt certification
In $G_{10, 6}(10, 6, 4r)$, each $z$-period $k \in \mathbb{Z}/r\mathbb{Z}$ has $60$ vertices. Grouping $(A, C)$ at $4k$, $(A, D)$ at $4k - 1$, $(B, C)$ at $4k + 1$, and $(B, D)$ at $4k + 2$, the only edges crossing between cell $k$ and cell $k + 1$ are the $8$ $A$–$B$ $u$-edges in each of the two $D$-slices ($v \in \{1, 4\}$), giving $16$ crossing edges total. Thus $E(G_{10, 6}(10, 6, 4r)) = \operatorname{Tr}(T_z^r)$ for a nonnegative integer transfer matrix $T_z$ of size $2^{16} \times 2^{16} = 65536 \times 65536$, and taking $a, b, r \to \infty$ yields
$$w \le \rho(T_z)^{1/60} = \rho(T_z^T)^{1/60}.$$

In `run.py`, $T_z^T$ is factored through exact `int64` tensors (`C2_int`, `M_DA`, `M_DB`), with an exact $r = 1$ gluing check verifying $\sum_s (M_{DA}[s] \otimes M_{DB}[s]) = M_C$. An untrusted floating-point power iteration across all 17 conserved upward-flux sectors proposes a strictly positive integer vector $v > 0$, and one exact `int64` matrix-vector product $y = T_z^T v$ (guarded by arbitrary-precision Python `int` overflow-freedom assertions before every multiplication) certifies
$$\rho(T_z^T) \le \max_i \frac{y_i}{v_i} = \frac{69866431776944}{701} \implies w \le \left(\frac{69866431776944}{701}\right)^{1/60} < \frac{1525139}{1000000}.$$
The final inequality $69866431776944 \cdot 1000000^{60} \le 701 \cdot 1525139^{60}$ is checked in exact arbitrary-precision integer arithmetic.
