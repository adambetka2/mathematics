# Hadamard's maximal determinant problem: classical bounds and small orders

The [maximal determinant problem](https://www.proofatlas.ai/open-problems/) asks for $`D(n)=\max\{|\det A|:A\in\{\pm1\}^{n\times n}\}`$ for every $n$. The Hadamard conjecture asks for a Hadamard matrix of every order $4k$.

**Proved.** For every $\pm1$ matrix $A$ of order $n$:

1. $(\det A)^2\le n^n$, with equality for $n\ge1$ exactly when $AA^\top=nI$. (`hadamard_sign_bound`, `hadamard_sign_eq_iff`)
2. $2^{n-1}$ divides $\det A$ for integer $\pm1$ matrices, $n\ge1$. (`two_pow_sub_one_dvd_det`)
3. A Hadamard matrix of order $n\ge3$ has $4\mid n$. (`hadamard_order_dvd_four`)
4. For odd $n$, $(\det A)^2\le(2n-1)(n-1)^{n-1}$ (Barba). (`barba_odd_bound`)
5. For $n\equiv2\pmod4$, $(\det A)^2\le(2n-2)^2(n-2)^{n-2}$ (Ehlich, Wojtas). (`ehlich_wojtas_mod4_bound`)
6. Sylvester matrices are Hadamard of every order $2^k$, and Paley matrices are Hadamard of order $p+1$ for every prime $p\equiv3\pmod4$. There are infinitely many such primes. (`sylvester_isHadamard`, `paley_isHadamard`, `infinitely_many_paley_hadamard`)
7. $D(1),\dots,D(6)=1,2,4,16,48,160$. (`exact_D1`, …, `exact_D6`)

**Open.** $D(n)$ in general, and the existence of Hadamard matrices of every order $4k$ (`HadamardExistenceConjecture`).

## Proof

**Step 1. Fischer and Hadamard inequalities.** For a positive semidefinite matrix and any splitting of the index set, $\det M\le\det M_{11}\det M_{22}$. The proof reduces to the positive definite case and uses the Schur complement and monotonicity of the determinant in the Loewner order. Iterating gives $\det M\le\prod_iM_{ii}$. (`posSemidef_det_le_of_sub`, `fischer_fromBlocks`, `fischer_partition`, `posSemidef_det_le_prod_diag`)

**Step 2. Item 1.** Apply Step 1 to $AA^\top$, whose diagonal entries are $n$. Equality forces the off-diagonal entries to vanish. (`hadamard_det_sq_le_prod_row_sq`, `hadamard_sign_eq_iff`)

**Step 3. Items 2 and 3.** Subtract the first row from the others. All other rows become even, so $2^{n-1}\mid\det A$. For a Hadamard matrix, summing $(a_{0j}+a_{1j})(a_{0j}+a_{2j})$ over the columns and using orthogonality of the first three rows gives $4\mid n$. (`two_pow_sub_one_dvd_det`, `hadamard_order_dvd_four`)

**Step 4. Two-moment maximization.** For nonnegative $\lambda_1,\dots,\lambda_n$ with $\sum\lambda_i=S$ and $\sum\lambda_i^2\ge Q$, where $S^2/n<Q<S^2$,
```math
\prod_i\lambda_i\le\frac{S+\sqrt{(n-1)(nQ-S^2)}}{n}\left(\frac{S-\sqrt{(nQ-S^2)/(n-1)}}{n}\right)^{n-1}.
```
A maximizer takes at most two distinct values, since three distinct values can be moved along a circle of fixed first and second moments to increase the product. Among two-value configurations the product is monotone, using $\log t<(t-t^{-1})/2$ for $t>1$. Applied to the eigenvalues of a positive semidefinite matrix this bounds its determinant by its trace and the trace of its square. (`prod_le_of_sum_and_sum_sq`, `posSemidef_det_le_of_trace_sq`)

**Step 5. Barba.** For odd $n$ every entry of $G=AA^\top$ is odd, so the off-diagonal entries have absolute value at least one and $\mathop{\mathrm{tr}}G^2\ge n^2+n(n-1)$. Step 4 with $S=n^2$ gives the bound. (`barba_odd_bound`)

**Step 6. Ehlich–Wojtas.** For $n\equiv2\pmod4$ split the rows by the parity of their Hamming distance to the first row. Within each part the Gram entries are $\equiv2\pmod4$, so their squares are at least $4$. Apply Fischer's inequality to the splitting and Step 4 to each diagonal block, and combine the two bounds. (`ehlich_wojtas_mod4_bound`)

**Step 7. Constructions.** Sylvester matrices are Kronecker powers of $`\begin{pmatrix}1&1\\1&-1\end{pmatrix}`$. For Paley matrices the quadratic character $\chi$ satisfies $\sum_x\chi(x)\chi(x+d)=-1$ for $d\ne0$. Every number $\equiv3\pmod4$ has a prime factor $\equiv3\pmod4$, so Euclid's argument gives infinitely many such primes. (`sylvester_det_sq`, `paley_det_sq`, `infinitely_many_paley_hadamard`)

**Step 8. Small orders.** For $n=1,2,4$ Sylvester matrices attain $n^{n/2}$. For $n=3$ the Barba bound gives $|\det A|\le\sqrt{20}$ and $4\mid\det A$, so $|\det A|\le4$. For $n=5$ Barba gives $\sqrt{9\cdot4^4}=48$, and for $n=6$ Ehlich–Wojtas gives $\sqrt{10^2\cdot4^4}=160$. Explicit matrices attain these values. For $n=5$ the matrix $J-2I$ has determinant $(-2)^4\cdot3=48$ by $\det(cI+aJ)=c^{n-1}(c+na)$, and for $n=6$ a block matrix built from $J_3-2I_3$ gives $160$. $\qquad\blacksquare$ (`det_diag_add_const`, `exact_D3`, `exact_D5`, `exact_D6`)

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/HadamardDet/Statement.lean) | Sign matrices, Hadamard matrices, the existence conjecture |
| [FischerHadamard.lean](lean/HadamardDet/FischerHadamard.lean) | Fischer and Hadamard inequalities, divisibility, order divisible by four |
| [EigenvalueMax.lean](lean/HadamardDet/EigenvalueMax.lean) | Two-moment maximization, Barba and Ehlich–Wojtas bounds |
| [Constructions.lean](lean/HadamardDet/Constructions.lean) | Sylvester and Paley matrices, $D(1)$ through $D(6)$ |
| [HadamardDet.lean](lean/HadamardDet.lean) | Root module |
| [Audit.lean](lean/HadamardDet/Audit.lean) | The main statements written out, with axiom reports |
