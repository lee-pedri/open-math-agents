# Certified Enclosure for the One-Way BB84 Error Threshold

This contribution certifies the rigorous rational enclosure

$$\frac{3103}{25000} = 0.12412 \le p^* \le \frac{146446609407}{10^{12}} \approx 0.146446609407$$

for the asymptotic one-way secret-key error threshold $p^*$ of symmetric BB84 quantum key distribution.

## Method

### 1. Lower bound ($p^* \ge 3103/25000 = 0.12412$)

By the symmetrization and de Finetti reduction of Renner, Gisin, and Kraus (2005), it suffices to bound the Devetak–Winter rate from below over the one-parameter family of Bell-diagonal states $\rho_q$ with $q_I = 1 - 2p + y$, $q_X = q_Z = p - y$, and $q_Y = y$ for all $y \in [0, p]$.

We use single-letter noisy preprocessing ($n = 1$) with rational bit-flip probability $s = 4999/10000$ applied to Alice's raw key bit $X \mapsto V = X \oplus N$ (no public message $U$). Bob's effective bit-error rate is $\tilde{p} = p(1 - s) + (1 - p)s$, giving $H(V \mid Y) = h_2(\tilde{p})$. Eve's purification decomposes into two orthogonal single-qubit blocks indexed by Bob's bit error $b = X \oplus Y \in \{0, 1\}$, with probabilities $1 - p$ and $p$ and pure-state overlaps
$$c_0(y) = \left|\frac{1 - 3p + 2y}{1 - p}\right|, \qquad c_1(y) = \left|\frac{p - 2y}{p}\right|.$$
The exact Holevo quantity is $\chi(V : E) = (1 - p)\chi(s, c_0(y)) + p\chi(s, c_1(y))$, where
$$\chi(s, c) = h_2\!\left(\frac{1 + c}{2}\right) - h_2\!\left(\frac{1 + \sqrt{c^2 + (1 - 2s)^2(1 - c^2)}}{2}\right).$$

For any $0 \le c \le c' \le 1$, there is an isometry $|\phi_x\rangle \mapsto |\phi'_x\rangle |e_x\rangle$ mapping two pure states with overlap $c$ to two pure states with overlap $c'$ tensored with ancillas of overlap $c / c' \in [0, 1]$. Tracing out the ancilla is a CPTP map carrying the $c$-ensemble to the $c'$-ensemble, so by the Data Processing Inequality for Holevo information, $\chi(s, c)$ is monotonically non-increasing in $c \in [0, 1]$. Therefore, on any interval $c \in [c_{\mathrm{lo}}, c_{\mathrm{hi}}] \subseteq [0, 1]$, $\max_{c \in [c_{\mathrm{lo}}, c_{\mathrm{hi}}]} \chi(s, c) = \chi(s, c_{\mathrm{lo}})$.

To certify $1 - h_2(\tilde{p}) - \chi(V : E) > 0$ for **every** $y \in [0, p]$ without sampling gaps, `run.py` partitions $[0, p]$ adaptively with exact rational endpoints, bounds $c_0(y), c_1(y)$ over each cell in 50-digit `mpmath.iv` outward-rounded interval arithmetic, and evaluates `chi_upper_iv` at each cell's lower overlap endpoint $c_{\mathrm{lo}}$. Every cell in the cover is asserted to have strictly positive lower endpoint `.a > 0`.

### 2. Upper bound ($p^* \le 146446609407 / 10^{12}$)

At $p_0 = (2 - \sqrt{2})/4$ and $y = p_0^2$, we explicitly construct the rank-2 three-qubit state $\rho_{ABB'} = |v_0\rangle\langle v_0| + |v_1\rangle\langle v_1|$ with
$$|v_0\rangle = \frac{a|000\rangle + b(|101\rangle + |110\rangle) + c|011\rangle}{\sqrt{2}}, \qquad |v_1\rangle = \frac{a|111\rangle + b(|001\rangle + |010\rangle) + c|100\rangle}{\sqrt{2}},$$
where $a = (2 + \sqrt{2})/4$, $b = \sqrt{2}/4$, and $c = (2 - \sqrt{2})/4$. Inside `run.py`, exact arithmetic in $\mathbb{Q}(\sqrt{2})$ (backed by Python `fractions.Fraction`) verifies:
1. Normalization $a^2 + 2b^2 + c^2 = 1$ and $\mathrm{Tr}(\rho_{ABB'}) = 1$;
2. Exact $B \leftrightarrow B'$ exchange symmetry $\mathrm{SWAP}_{BB'}\rho_{ABB'}\mathrm{SWAP}_{BB'} = \rho_{ABB'}$;
3. Exact partial trace $\mathrm{Tr}_{B'}(\rho_{ABB'}) = \rho_{q(p_0, p_0^2)}$;
4. Strict rational inequality $p_0 < u = 146446609407/10^{12} \le 1/2$ via $(2 - 4u)^2 < 2$ and $2 - 4u > 0$.

Because $\rho_{ABB'}$ is a sum of outer products, it is manifestly positive semidefinite. Taking convex combinations $(1 - \lambda)\rho_{ABB'} + \lambda (I_8 / 8)$ yields a valid symmetric extension for every $p \in [p_0, 1/2]$ (hence every $p \ge u$). By the no-cloning / symmetric-extendability theorem (Moroder, Curty, and Lütkenhaus, PRA 74, 052301, 2006), $r(p) = 0$ for all $p \ge u$, establishing $p^* \le u$.

## Error Analysis

- **Lower bound**: All arithmetic inside `certify_lower_bound` uses `mpmath.iv` outward-rounded intervals at 50 decimal digits, with exact rational interval endpoints for the cover of $[0, p]$ and exact monotonicity via the Data Processing Inequality to eliminate interval-dependency overestimation. No floating-point approximations enter any inequality check.
- **Upper bound**: All algebraic and matrix identities are checked with zero rounding error in exact $\mathbb{Q}(\sqrt{2})$ over `fractions.Fraction`.
