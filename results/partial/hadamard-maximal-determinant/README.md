# Hadamard Maximal Determinant Problem & Hadamard Matrix Existence (ProofAtlas #372 & #234)

Sources:
- ProofAtlas `#372`: [Hadamard Maximal Determinant Problem](https://www.proofatlas.ai/open-problems/) (`problem.hadamard-maximal-determinant-problem`)
- ProofAtlas `#234`: [The Hadamard Matrix Existence Conjecture](https://www.proofatlas.ai/open-problems/) (`problem.the-hadamard-matrix-existence-conjecture`)

## Honest Resolution Status

Determining $D(n) = \max \{ |\det A| : A \in \{\pm 1\}^{n \times n} \}$ for every $n \ge 1$ (including
existence of a Hadamard matrix of every order $4k$) remains open in full generality. This Lean 4
package formally verifies, unconditionally and with zero custom axioms, the classical sharp
spectral upper bounds across residue classes, the congruence obstructions, two infinite equality
families (Sylvester and Paley Type I), and exact certified values $D(1)$ through $D(6)$.

## Verified Modules & Theorems (`namespace HadamardDet`)

1. **[statement.lean](lean/hadamard_det/statement.lean)**:
   Core definitions `IsSignMatrix`, `IsIntSignMatrix`, `IsHadamard`, and `HadamardExistenceConjecture`.
2. **[fischer_hadamard.lean](lean/hadamard_det/fischer_hadamard.lean)**:
   - `isHermitian_trace_mul_self_eq_sum_sq`: $\operatorname{Tr}(M^2) = \sum_i \lambda_i^2$.
   - `posSemidef_det_le_of_sub`: Loewner monotonicity $0 \le S \le D \implies \det S \le \det D$.
   - `fischer_fromBlocks`, `fischer_partition`: Fischer's block-determinant inequality for arbitrary
     index bipartitions of any real positive-semidefinite matrix.
   - `posSemidef_det_le_prod_diag`, `hadamard_det_sq_le_prod_row_sq`, `hadamard_sign_bound`,
     `hadamard_sign_eq_iff`: Hadamard's determinant inequality $(\det A)^2 \le n^n$ with exact
     equality iff `IsHadamard A`.
   - `two_pow_sub_one_dvd_det`: $2^{n-1} \mid \det A$ for every integer $\pm 1$ matrix ($n \ge 1$).
   - `hadamard_order_dvd_four`: Every Hadamard matrix of order $n \ge 3$ satisfies $4 \mid n$.
3. **[eigenvalue_max.lean](lean/hadamard_det/eigenvalue_max.lean)**:
   - `prod_le_of_sum_and_sum_sq` & `posSemidef_det_le_of_trace_sq`: Universal two-moment eigenvalue
     product maximization theorem proved via exact circle deformation (eliminating $\ge 3$ distinct
     values) and exact calculus monotonicity of the two-value log-product (using
     $\log t < (t - t^{-1})/2$ for $t > 1$).
   - `barba_odd_bound` (Barba, 1933): For every odd $n \ge 1$ and every $\pm 1$ matrix $A$,
     $(\det A)^2 \le (2n - 1)(n - 1)^{n - 1}$.
   - `ehlich_wojtas_mod4_bound` (Ehlich 1964, Wojtas 1964): For every $n \equiv 2 \pmod 4$ and
     every $\pm 1$ matrix $A$, $(\det A)^2 \le (2n - 2)^2 (n - 2)^{n - 2}$ (via Hamming-parity
     bipartition + Fischer's inequality + two-moment eigenvalue maximization).
4. **[constructions.lean](lean/hadamard_det/constructions.lean)**:
   - `sylvester_isHadamard`, `sylvester_det_sq`: Infinite Sylvester Hadamard family of order $2^k$.
   - `paley_isHadamard`, `paley_det_sq`, `infinitely_many_paley_hadamard`: Infinite Paley Type I
     Hadamard family of order $p + 1$ for every prime $p \equiv 3 \pmod 4$ via quadratic character
     shift orthogonality $\sum_x \chi(x)\chi(x + d) = -1$ plus Euclid's infinitude proof.
   - `det_diag_add_const`: Exact formula $\det(c I_n + a J_n) = c^{n-1}(c + n a)$.
   - `exact_D1` – `exact_D6`: Exact certified maximal determinants $D(1)=1$, $D(2)=2$, $D(3)=4$,
     $D(4)=16$, $D(5)=48$ (attaining Barba), and $D(6)=160$ (attaining Ehlich–Wojtas).

## Verification

```sh
lake build Res_hadamard_det
lake env lean --root=results/hadamard-maximal-determinant/lean -DwarningAsError=true results/hadamard-maximal-determinant/lean/hadamard_det/audit.lean
```

All 27 exported theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
