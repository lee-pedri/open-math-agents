# Certified Enclosure for the Spin-1/2 Triangular-Lattice Heisenberg Antiferromagnet

We prove that the ground-state energy per site $e_0 = \lim_{L\to\infty} E_0(L)/L^2$ of the spin-$1/2$ nearest-neighbour Heisenberg antiferromagnet $H_L = \sum_{\langle i,j\rangle} \mathbf{S}_i \cdot \mathbf{S}_j$ ($J=1$, $\mathbf{S}_i = \frac{1}{2}\boldsymbol{\sigma}_i$) on the periodic $L \times L$ triangular lattice $\Lambda_L$ satisfies

$$e_0 \in \left[-\frac{5961}{10000},\ -\frac{7}{16}\right] = [-0.5961,\ -0.4375].$$

The lower end $a = -5961/10000 = -0.5961$ clears the problem's progress bar ($a \ge -0.60$) and improves upon the elementary 21-site triangle cluster bound ($-0.64135$) by $+0.04525$. Every step of the proof is checked in exact integer/rational arithmetic by `run.py` with zero floating-point trust.

## 1. Lower Bound: $e_0 \ge -5961/10000$

Consider the 12-site $4 \times 3$ rhombus cluster
$$C = \{(u, v) \in \mathbb{Z}^2 : 0 \le u \le 3,\ 0 \le v \le 2\}$$
embedded injectively into $\Lambda_L$ for every $L \ge 5$, with nearest-neighbour directions $d \in \{(1,0), (0,1), (-1,1)\}$.

### Symmetry-averaged ground state and zero-sum dual operators
Let $|\psi_0\rangle$ be any ground state of $H_L$ on $\Lambda_L$ ($H_L|\psi_0\rangle = E_0(L)|\psi_0\rangle$), and let $\rho_0$ be its average over the full lattice symmetry group $T_L \rtimes D_6$ (translations and the 12-element point group of the triangular lattice). Since every $g \in T_L \rtimes D_6$ commutes with $H_L$, $\rho_0$ is a valid density matrix ($\rho_0 \succeq 0$, $\operatorname{Tr}(\rho_0) = 1$) with $\operatorname{Tr}(\rho_0 H_L) = E_0(L)$ and $\operatorname{Tr}(\rho_0 \, U_g A U_g^\dagger) = \operatorname{Tr}(\rho_0 A)$ for every local operator $A$.

Define the base cluster Hamiltonian
$$H_0 = \sum_{d \in \{(1,0),(0,1),(-1,1)\}} \frac{1}{|B_d|} \sum_{(i,j) \in B_d} \mathbf{S}_i \cdot \mathbf{S}_j,$$
where $B_d$ is the set of nearest-neighbour bonds of direction $d$ contained in $C$ ($|B_{(1,0)}| = 9$, $|B_{(0,1)}| = 8$, $|B_{(-1,1)}| = 6$). Because all nearest-neighbour bonds are equivalent under $T_L \rtimes D_6$ and the weights sum to $1$ in each of the three directions,
$$\operatorname{Tr}(\rho_0 H_0) = 3 \cdot \frac{E_0(L)}{3 L^2} = \frac{E_0(L)}{L^2}.$$

Next, let $I : (u,v) \mapsto (3-u, 2-v)$ denote spatial inversion of $C$. We construct $101$ inversion-symmetric, $SU(2)$-invariant zero-sum difference operators $D_k = O_k - O_k^{\mathrm{ref}}$ supported on $C$:
- **28 two-body differences** of inversion-symmetrized pair operators $\frac{1}{2}(\mathbf{S}_i\cdot\mathbf{S}_j + \mathbf{S}_{I(i)}\cdot\mathbf{S}_{I(j)})$, and
- **73 four-body differences** of inversion-symmetrized products of two disjoint nearest-neighbour bonds $\frac{1}{2}\big((\mathbf{S}_i\cdot\mathbf{S}_j)(\mathbf{S}_k\cdot\mathbf{S}_l) + (\mathbf{S}_{I(i)}\cdot\mathbf{S}_{I(j)})(\mathbf{S}_{I(k)}\cdot\mathbf{S}_{I(l)})\big)$.

For every $k \in \{1, \dots, 101\}$, `run.py` explicitly finds and verifies a lattice isometry $g \in T_L \rtimes D_6$ mapping the support of $O_k^{\mathrm{ref}}$ onto the support of each term in $O_k$, guaranteeing $\operatorname{Tr}(\rho_0 D_k) = 0$ identically. For exact rational multipliers $\lambda_k \in \frac{1}{10000}\mathbb{Z}$, the modified cluster Hamiltonian
$$H_{\mathrm{cluster}}(\lambda) = H_0 + \sum_{k=1}^{101} \lambda_k D_k$$
therefore satisfies
$$\frac{E_0(L)}{L^2} = \operatorname{Tr}\!\big(\rho_0 H_{\mathrm{cluster}}(\lambda)\big) \ge \lambda_{\min}\!\big(H_{\mathrm{cluster}}(\lambda)\big)$$
for every $L \ge 5$, and hence $e_0 = \lim_{L\to\infty} E_0(L)/L^2 \ge \lambda_{\min}(H_{\mathrm{cluster}}(\lambda))$.

### Exact $SU(2)$ and $(P_z, I)$ reduction
Because $H_{\mathrm{cluster}}(\lambda)$ is a linear combination of $\mathbf{S}_i\cdot\mathbf{S}_j$ and $(\mathbf{S}_i\cdot\mathbf{S}_j)(\mathbf{S}_k\cdot\mathbf{S}_l)$, it commutes with total spin $\mathbf{S}_{\mathrm{tot}}$. Since $N = 12$ is even, every irreducible $SU(2)$ representation has integer spin $S \in \{0, 1, \dots, 6\}$ and therefore contains a state with $S_{\mathrm{tot}}^z = 0$. Consequently, every eigenvalue of $H_{\mathrm{cluster}}(\lambda)$ on $\mathbb{C}^{2^{12}}$ occurs in the $924$-dimensional $S_{\mathrm{tot}}^z = 0$ subspace.

Within $S_{\mathrm{tot}}^z = 0$, $H_{\mathrm{cluster}}(\lambda)$ commutes with global spin flip $P_z$ and spatial inversion $I$ ($[P_z, I] = 0$, $P_z^2 = I^2 = \mathbf{1}$). We construct exact integer orthogonal basis matrices $V_s \in \{-1, 0, 1\}^{924 \times d_s}$ for the four simultaneous eigenspaces $(P_z, I) \in \{+1,-1\}^2$ of dimensions $252, 210, 220, 242$ ($252 + 210 + 220 + 242 = 924$). Scaling by the exact common denominator $C_{\mathrm{mat}} = 2{,}880{,}000$, the matrix
$$M = C_{\mathrm{mat}} \big(H_{\mathrm{cluster}}(\lambda) - a \mathbf{1}\big), \qquad a = -\frac{5961}{10000},$$
has exact integer entries. `run.py` verifies in exact integer arithmetic that $V_s^T V_s$ is positive diagonal, $V_s^T V_{s'} = 0$ and $V_s^T M V_{s'} = 0$ for all $s \ne s'$. Thus $M \succ 0$ if and only if each of the four exact integer symmetric blocks $A_s = V_s^T M V_s$ is positive definite.

### Exact integer Cholesky + Gershgorin certificate
For each block $A_s$, an approximate floating-point Cholesky factorization is used solely as an untrusted oracle to produce an integer matrix $L_{\mathrm{int}}$ scaled by $S = 2^{20}$. Splitting $L_{\mathrm{int}} = L_{\mathrm{hi}} \cdot 2^{20} + L_{\mathrm{lo}}$ guarantees provably overflow-free `int64` sub-products, which are reassembled in exact arbitrary-precision Python integers to form
$$E = S^2 A_s - L_{\mathrm{int}} L_{\mathrm{int}}^T.$$
`run.py` verifies in exact Python integer arithmetic that every row $i$ of $E$ is strictly diagonally dominant:
$$E_{ii} > \sum_{j \ne i} |E_{ij}|.$$
By the Gershgorin Circle Theorem, $E \succ 0$. Since $L_{\mathrm{int}} L_{\mathrm{int}}^T \succeq 0$, it follows that $S^2 A_s = L_{\mathrm{int}} L_{\mathrm{int}}^T + E \succ 0$, hence $A_s \succ 0$ for all four blocks, proving $H_{\mathrm{cluster}}(\lambda) \succ a \mathbf{1}$ and $e_0 \ge -5961/10000$.

## 2. Upper Bound: $e_0 \le -7/16$

For every even $L \ge 2$, the periodic torus $\Lambda_L$ partitions into $L^2 / 4$ disjoint translates of the 4-site $2 \times 2$ rhombus $\{(0,0), (1,0), (0,1), (1,1)\}$, which contains $5$ internal nearest-neighbour bonds. Placing each tile independently in the exact $SU(2)$ singlet state $|v\rangle$ (coupling pairs $(0,3)$ and $(1,2)$ each to spin $1$, and combining them to $S_{\mathrm{tot}} = 0$), `run.py` verifies in exact integer arithmetic that:
1. $S_{\mathrm{tot}}^2 |v\rangle = 0$, which implies $\langle v | \mathbf{S}_i | v \rangle = \mathbf{0}$ for every site $i$ in the tile and hence zero expectation value on every inter-tile bond;
2. $\dfrac{\langle v | H_{\mathrm{rhom4}} | v \rangle}{4 \langle v | v \rangle} = -\dfrac{7}{16}$.

Therefore $E_0(L)/L^2 \le -7/16$ for all even $L \ge 2$, and taking $L \to \infty$ gives $e_0 \le -7/16$.
