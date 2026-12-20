module

public import gromov.local_decomp.spacetime_germ.reduction
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
Non-flat upper bound on the rank of the `5460 × 5460` reduced tangential jet matrix `M_jet(z)`
and smooth row-combination inversion theorem on open jet neighborhoods:

1. Exact multi-index cardinalities `card_HomMI`, `card_LeMI`, `card_ColIdx = 5460`,
   `card_TopRow = 2600`, `card_TopCol = 2457`, and homogeneous polynomial utilities `IsDeg`,
   `polyOfHom`, `homOfPoly`.
2. Principal symbol `P_poly`, first-derivative symbol `P1_poly`, signed `3×3` minors
   `w_vec P : Fin 4 → MvPolynomial (Fin 4) K`, and Cramer adjugate `A_cof P : Fin 4 → Matrix 3 4`
   satisfying `A_cof P k * P = w_vec P k • 1` and `∑ k, w_vec P k * P k c = 0`, plus the
   degree-8 ideal matrix `I8_mat` with ring-hom naturality and smoothness on `U0_14`.
3. Exact block identities for `M_jet(z)` (vanishing for `|β| ≥ |α| + 2`, principal `P`-action
   for `|β| = |α| + 1`, sub-principal `Q`-action for `|β| = |α|`), and the two explicit
   syzygy families in `ker (T_mat z)ᵀ`:
   - Family 1 (`g • w`, `deg 7`, dim `120` in `ker π₁₁`)
   - Family 2 (`(p₁₀, (H • w))` for `H ∈ I_8`, image under `π₁₁` has dim `= rank (I8_mat (B0_jet z))`)
   yielding `finrank (ker (T_mat z)) ≥ 96` and `finrank (ker (M_jet z)) ≥ 96` on `U_upper`.
4. **Smooth Row-Combination Theorem**: whenever `z` lies in the open set
   `U_good := U_upper ∩ {z | ((M_jet z).submatrix I J).det ≠ 0}` for a `5364 × 5364` submatrix
   `(I, J)`, `ker (M_jet z) = ker ((M_jet z).submatrix I id) = embedTopCol (ker (T_mat z))`
   forces every kernel vector to vanish at degree 0, so the explicit smooth row combination
   `u_c(z) := w_c ᵥ* ((M_jet z).submatrix I J)⁻¹` satisfies
     `∑ i : Fin 5364, u_c z i * M_jet z (I i) col = if col = (zeroLeMI 12, c) then 1 else 0`
   across ALL `5460` columns `col : ColIdx`!
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix
open Filter Metric Set Topology
open Gromov Gromov.Jets Gromov.Jets.RealChart Gromov.Universal Gromov.Targets Gromov.Nash

namespace Gromov.LocalDecomp.SpacetimeGerm

/-! ### 1. Exact Cardinalities and Homogeneous Degree-`d` Polynomials -/

section CardAndHom

/-- Explicit bijection between `HomMI d` and nested finite simplex indices. -/
def homMIEquiv (d : ℕ) :
    HomMI d ≃ Σ a0 : Fin (d + 1), Σ a1 : Fin (d + 1 - a0.val), Fin (d + 1 - a0.val - a1.val) where
  toFun := fun ⟨α, hα⟩ =>
    have hsum : α 0 + α 1 + α 2 + α 3 = d := by rw [← miDeg_eq]; exact hα
    ⟨⟨α 0, by omega⟩, ⟨α 1, by dsimp; omega⟩, ⟨α 2, by dsimp; omega⟩⟩
  invFun := fun ⟨a0, a1, a2⟩ =>
    ⟨![a0.val, a1.val, a2.val, d - a0.val - a1.val - a2.val], by
      rw [miDeg_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      omega⟩
  left_inv := fun ⟨α, hα⟩ => by
    have hsum : α 0 + α 1 + α 2 + α 3 = d := by rw [← miDeg_eq]; exact hα
    apply Subtype.ext
    funext i
    fin_cases i <;> simp; omega
  right_inv := fun ⟨a0, a1, a2⟩ => by
    dsimp only
    exact Sigma.ext (Fin.ext rfl) (heq_of_eq (Sigma.ext (Fin.ext rfl) (heq_of_eq (Fin.ext rfl))))

lemma card_HomMI_formula (d : ℕ) :
    Fintype.card (HomMI d) =
      ∑ a0 : Fin (d + 1), ∑ a1 : Fin (d + 1 - a0.val), (d + 1 - a0.val - a1.val) := by
  rw [Fintype.card_congr (homMIEquiv d), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun a0 _ => ?_
  rw [Fintype.card_sigma]
  refine Finset.sum_congr rfl fun a1 _ => ?_
  exact Fintype.card_fin _

/-- Bijection `LeMI d ≃ Σ k : Fin (d + 1), HomMI k.val`. -/
def leMIEquiv (d : ℕ) : LeMI d ≃ Σ k : Fin (d + 1), HomMI k.val where
  toFun := fun ⟨α, hα⟩ => ⟨⟨miDeg α, Nat.lt_succ_of_le hα⟩, ⟨α, rfl⟩⟩
  invFun := fun ⟨k, ⟨α, hα⟩⟩ => ⟨α, by omega⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨k, ⟨α, hα⟩⟩ => by
    have hk : (⟨miDeg α, Nat.lt_succ_of_le (by omega : miDeg α ≤ d)⟩ : Fin (d + 1)) = k :=
      Fin.ext hα
    cases k with
    | mk kv hklt =>
      dsimp only at hα
      subst hα
      rfl

lemma card_LeMI_formula (d : ℕ) :
    Fintype.card (LeMI d) = ∑ k : Fin (d + 1), Fintype.card (HomMI k.val) := by
  rw [Fintype.card_congr (leMIEquiv d), Fintype.card_sigma]

lemma card_HomMI_7 : Fintype.card (HomMI 7) = 120 := by
  rw [card_HomMI_formula]; decide

lemma card_HomMI_10 : Fintype.card (HomMI 10) = 286 := by
  rw [card_HomMI_formula]; decide

lemma card_HomMI_11 : Fintype.card (HomMI 11) = 364 := by
  rw [card_HomMI_formula]; decide

lemma card_HomMI_12 : Fintype.card (HomMI 12) = 455 := by
  rw [card_HomMI_formula]; decide

lemma card_LeMI_12 : Fintype.card (LeMI 12) = 1820 := by
  rw [card_LeMI_formula]
  simp_rw [card_HomMI_formula]
  decide

lemma card_ColIdx : Fintype.card ColIdx = 5460 := by
  simp [ColIdx, Fintype.card_prod, card_LeMI_12]

/-- Top-two-layer row index: degrees 10 and 11 (`4 × 286 + 4 × 364 = 2600`). -/
abbrev TopRow := (HomMI 10 × Fin 4) ⊕ (HomMI 11 × Fin 4)

/-- Top-two-layer column index: degrees 11 and 12 (`3 × 364 + 3 × 455 = 2457`). -/
abbrev TopCol := (HomMI 11 × Fin 3) ⊕ (HomMI 12 × Fin 3)

lemma card_TopRow : Fintype.card TopRow = 2600 := by
  simp [TopRow, Fintype.card_sum, Fintype.card_prod, card_HomMI_10, card_HomMI_11]

lemma card_TopCol : Fintype.card TopCol = 2457 := by
  simp [TopCol, Fintype.card_sum, Fintype.card_prod, card_HomMI_11, card_HomMI_12]

variable {K : Type*} [CommRing K]

/-- Predicate that a 4-variable polynomial is homogeneous of total degree `d`. -/
def IsDeg (d : ℕ) (P : MvPolynomial (Fin 4) K) : Prop :=
  ∀ α : Fin 4 →₀ ℕ, P.coeff α ≠ 0 → (∑ i : Fin 4, α i) = d

lemma isDeg_zero (d : ℕ) : IsDeg (K := K) d 0 := by
  intro α h; simp at h

lemma isDeg_add {d : ℕ} {P Q : MvPolynomial (Fin 4) K} (hP : IsDeg d P) (hQ : IsDeg d Q) :
    IsDeg d (P + Q) := by
  intro α hne
  have h : P.coeff α + Q.coeff α ≠ 0 := by
    change (P + Q).coeff α ≠ 0 at hne
    rw [AddMonoidAlgebra.coeff_add, add_apply] at hne
    exact hne
  by_cases h1 : P.coeff α ≠ 0
  · exact hP α h1
  · push Not at h1
    rw [h1, zero_add] at h
    exact hQ α h

lemma isDeg_neg {d : ℕ} {P : MvPolynomial (Fin 4) K} (hP : IsDeg d P) : IsDeg d (-P) := by
  intro α hne
  apply hP α
  intro h0
  apply hne
  rw [AddMonoidAlgebra.coeff_neg, neg_apply]
  change -(P.coeff α) = 0
  rw [h0, neg_zero]

lemma isDeg_sub {d : ℕ} {P Q : MvPolynomial (Fin 4) K} (hP : IsDeg d P) (hQ : IsDeg d Q) :
    IsDeg d (P - Q) := by
  rw [sub_eq_add_neg]; exact isDeg_add hP (isDeg_neg hQ)

lemma isDeg_sum {ι : Type*} (s : Finset ι) {d : ℕ} (f : ι → MvPolynomial (Fin 4) K)
    (hf : ∀ i ∈ s, IsDeg d (f i)) : IsDeg d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDeg_zero d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isDeg_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isDeg_C (c : K) : IsDeg 0 (MvPolynomial.C c) := by
  intro α hne
  rw [MvPolynomial.coeff_C] at hne
  split_ifs at hne with h0
  · subst h0; simp
  · exact (hne rfl).elim

lemma isDeg_X (i : Fin 4) : IsDeg (K := K) 1 (MvPolynomial.X i) := by
  intro α hne
  rw [MvPolynomial.X, MvPolynomial.coeff_monomial] at hne
  split_ifs at hne with h0
  · subst h0; simp [Finsupp.single_apply]
  · exact (hne rfl).elim

lemma isDeg_monomial (α : MI 4) (c : K) :
    IsDeg (miDeg α) (MvPolynomial.monomial (miToFinsupp α) c) := by
  intro β hne
  rw [MvPolynomial.coeff_monomial] at hne
  split_ifs at hne with h0
  · subst h0; rfl
  · exact (hne rfl).elim

lemma isDeg_mul {d₁ d₂ : ℕ} {P Q : MvPolynomial (Fin 4) K}
    (hP : IsDeg d₁ P) (hQ : IsDeg d₂ Q) : IsDeg (d₁ + d₂) (P * Q) := by
  intro α hne
  rw [MvPolynomial.coeff_mul] at hne
  obtain ⟨p, hp, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hp1 : P.coeff p.1 ≠ 0 := left_ne_zero_of_mul hterm
  have hp2 : Q.coeff p.2 ≠ 0 := right_ne_zero_of_mul hterm
  have hadd : p.1 + p.2 = α := Finset.mem_antidiagonal.mp hp
  have hsum : (∑ i : Fin 4, α i) = (∑ i : Fin 4, p.1 i) + (∑ i : Fin 4, p.2 i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (congrFun (congrArg DFunLike.coe hadd) i).symm
  rw [hsum, hP p.1 hp1, hQ p.2 hp2]

lemma isDeg_C_mul {d : ℕ} (c : K) {P : MvPolynomial (Fin 4) K} (hP : IsDeg d P) :
    IsDeg d (MvPolynomial.C c * P) := by
  simpa using isDeg_mul (isDeg_C c) hP

lemma isDeg_smul {d : ℕ} (c : K) {P : MvPolynomial (Fin 4) K} (hP : IsDeg d P) :
    IsDeg d (c • P) := by
  rw [MvPolynomial.smul_eq_C_mul]; exact isDeg_C_mul c hP

lemma isDeg_finset_prod {ι : Type*} (s : Finset ι) (deg : ι → ℕ)
    (f : ι → MvPolynomial (Fin 4) K) (hf : ∀ i ∈ s, IsDeg (deg i) (f i)) :
    IsDeg (∑ i ∈ s, deg i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDeg_C (1 : K)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact isDeg_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isDeg_pderiv {d : ℕ} (b : Fin 4) {P : MvPolynomial (Fin 4) K} (hP : IsDeg (d + 1) P) :
    IsDeg d (MvPolynomial.pderiv b P) := by
  intro α hne
  rw [MvPolynomial.coeff_pderiv] at hne
  have hp : P.coeff (α + Finsupp.single b 1) ≠ 0 := left_ne_zero_of_mul hne
  have hdeg := hP (α + Finsupp.single b 1) hp
  have hsum : (∑ i : Fin 4, (α + Finsupp.single b (1 : ℕ)) i) = (∑ i : Fin 4, α i) + 1 := by
    simp only [add_apply, Finset.sum_add_distrib, Finsupp.single_apply, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  omega

/-- Homogeneous polynomial of degree `d` associated with coefficient vector `v : HomMI d → K`. -/
def polyOfHom {d : ℕ} (v : HomMI d → K) : MvPolynomial (Fin 4) K :=
  ∑ α : HomMI d, MvPolynomial.monomial (miToFinsupp α.val) (v α)

lemma isDeg_polyOfHom {d : ℕ} (v : HomMI d → K) : IsDeg d (polyOfHom v) :=
  isDeg_sum Finset.univ _ fun α _ => by
    have h := isDeg_monomial α.val (v α)
    rw [α.property] at h
    exact h

lemma coeff_polyOfHom_eq {d : ℕ} (v : HomMI d → K) (α : HomMI d) :
    (polyOfHom v).coeff (miToFinsupp α.val) = v α := by
  unfold polyOfHom
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single α]
  · simp [MvPolynomial.coeff_monomial]
  · intro β _ hne
    have hne' : miToFinsupp β.val ≠ miToFinsupp α.val := by
      intro h; apply hne
      apply Subtype.ext; funext i
      exact congrFun (congrArg DFunLike.coe h) i
    simp [MvPolynomial.coeff_monomial, Ne.symm hne']
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma polyOfHom_homOfPoly {d : ℕ} {P : MvPolynomial (Fin 4) K} (hP : IsDeg d P) :
    polyOfHom (fun α : HomMI d => P.coeff (miToFinsupp α.val)) = P := by
  ext β
  by_cases hdeg : (∑ i : Fin 4, β i) = d
  · let α : HomMI d := ⟨fun i => β i, hdeg⟩
    have hβ : miToFinsupp α.val = β := by ext i; rfl
    rw [← hβ, coeff_polyOfHom_eq]
  · have h1 : (polyOfHom (fun α : HomMI d => P.coeff (miToFinsupp α.val))).coeff β = 0 := by
      by_contra hne
      exact hdeg (isDeg_polyOfHom _ β hne)
    have h2 : P.coeff β = 0 := by
      by_contra hne
      exact hdeg (hP β hne)
    rw [h1, h2]

lemma polyOfHom_injective {d : ℕ} : Function.Injective (polyOfHom (K := K) (d := d)) := by
  intro u v h
  funext α
  have := congrArg (fun P => P.coeff (miToFinsupp α.val)) h
  simpa [coeff_polyOfHom_eq] using this

end CardAndHom

/-! ### 2. Principal Symbol `P_poly`, Signed Cubic Minors `w_vec`, Cramer `A_cof`, and `I8_mat` -/

section SymbolAndMinors

variable {K : Type*} [CommRing K]

/-- Principal linear `4 × 3` symbol matrix `P_{m, c}(ξ) = ∑_i B_0(symId i m, c) ξ_i`. -/
def P_poly (B0 : Fin 10 → Fin 3 → K) : Matrix (Fin 4) (Fin 3) (MvPolynomial (Fin 4) K) :=
  Matrix.of fun m c => ∑ i : Fin 4, MvPolynomial.C (B0 (symId i m) c) * MvPolynomial.X i

/-- First-derivative linear `4 × 3` symbol matrix `P^{(b)}_{m, c}(ξ) = ∑_i B_1(b, symId i m, c) ξ_i`. -/
def P1_poly (B1 : Fin 4 → Fin 10 → Fin 3 → K) (b : Fin 4) :
    Matrix (Fin 4) (Fin 3) (MvPolynomial (Fin 4) K) :=
  Matrix.of fun m c => ∑ i : Fin 4, MvPolynomial.C (B1 b (symId i m) c) * MvPolynomial.X i

lemma isDeg_P_poly (B0 : Fin 10 → Fin 3 → K) (m : Fin 4) (c : Fin 3) :
    IsDeg 1 (P_poly B0 m c) :=
  isDeg_sum Finset.univ _ fun i _ => isDeg_C_mul _ (isDeg_X i)

lemma isDeg_P1_poly (B1 : Fin 4 → Fin 10 → Fin 3 → K) (b m : Fin 4) (c : Fin 3) :
    IsDeg 1 (P1_poly B1 b m c) :=
  isDeg_sum Finset.univ _ fun i _ => isDeg_C_mul _ (isDeg_X i)

/-- `3 × 3` submatrix of `P : Matrix (Fin 4) (Fin 3) R` obtained by deleting row `k`. -/
def subP {R : Type*} (P : Matrix (Fin 4) (Fin 3) R) (k : Fin 4) : Matrix (Fin 3) (Fin 3) R :=
  P.submatrix k.succAbove id

/-- Signed cubic minor `w_k(P) = (-1)^k det(P_{\hat{k}})`. -/
def w_vec {R : Type*} [CommRing R] (P : Matrix (Fin 4) (Fin 3) R) (k : Fin 4) : R :=
  (-1 : R) ^ k.val * (subP P k).det

/-- Cramer cofactor matrix `A_cof P k : Matrix (Fin 3) (Fin 4) R` satisfying
`A_cof P k * P = w_vec P k • 1`. -/
def A_cof {R : Type*} [CommRing R] (P : Matrix (Fin 4) (Fin 3) R) (k : Fin 4) :
    Matrix (Fin 3) (Fin 4) R :=
  Matrix.of fun c m =>
    ∑ i : Fin 3, if k.succAbove i = m then (-1 : R) ^ k.val * (subP P k).adjugate c i else 0

/-- Exact Cramer identity `A_cof P k * P = w_vec P k • 1` over ANY commutative ring `R`. -/
theorem A_cof_mul_P {R : Type*} [CommRing R] (P : Matrix (Fin 4) (Fin 3) R) (k : Fin 4) :
    A_cof P k * P = w_vec P k • (1 : Matrix (Fin 3) (Fin 3) R) := by
  ext c₁ c₂
  simp only [Matrix.mul_apply, A_cof, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, w_vec]
  calc (∑ m : Fin 4, (∑ i : Fin 3, if k.succAbove i = m then
          (-1 : R) ^ k.val * (subP P k).adjugate c₁ i else 0) * P m c₂)
      = ∑ m : Fin 4, ∑ i : Fin 3, (if k.succAbove i = m then
          (-1 : R) ^ k.val * (subP P k).adjugate c₁ i * P m c₂ else 0) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
    _ = ∑ i : Fin 3, ∑ m : Fin 4, (if k.succAbove i = m then
          (-1 : R) ^ k.val * (subP P k).adjugate c₁ i * P m c₂ else 0) := Finset.sum_comm
    _ = ∑ i : Fin 3, (-1 : R) ^ k.val * (subP P k).adjugate c₁ i * subP P k i c₂ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single (k.succAbove i)]
        · simp [subP]
        · intro m _ hm; simp [Ne.symm hm]
        · intro h; exact (h (Finset.mem_univ _)).elim
    _ = (-1 : R) ^ k.val * ((subP P k).adjugate * subP P k) c₁ c₂ := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
    _ = (-1 : R) ^ k.val * (subP P k).det * (if c₁ = c₂ then 1 else 0) := by
        rw [Matrix.adjugate_mul]
        simp [Matrix.smul_apply, Matrix.one_apply]

/-- Exact syzygy identity `∑ k, w_vec P k * P k c = 0` over ANY commutative ring `R`. -/
theorem w_vec_dot_P {R : Type*} [CommRing R] (P : Matrix (Fin 4) (Fin 3) R) (c : Fin 3) :
    ∑ k : Fin 4, w_vec P k * P k c = 0 := by
  let Q : Matrix (Fin 4) (Fin 4) R := Matrix.of fun i j =>
    Fin.cases (P i c) (fun c' => P i c') j
  have hdet0 : Q.det = 0 := by
    refine Matrix.det_zero_of_column_eq (i := 0) (j := c.succ) (Fin.succ_ne_zero c).symm ?_
    intro i
    simp [Q]
  rw [Matrix.det_succ_column_zero Q] at hdet0
  have heq :
      (∑ k : Fin 4, (-1 : R) ^ k.val * Q k 0 * (Q.submatrix k.succAbove Fin.succ).det) =
      ∑ k : Fin 4, w_vec P k * P k c := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsub : Q.submatrix k.succAbove Fin.succ = subP P k := by
      ext i j; simp [Q, subP]
    rw [hsub]
    simp only [Q, Matrix.of_apply, Fin.cases_zero, w_vec]
    ring
  rw [← heq]
  exact hdet0

lemma isDeg_det_3 {M : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 4) K)}
    (hM : ∀ i j, IsDeg 1 (M i j)) : IsDeg 3 M.det := by
  rw [Matrix.det_apply]
  refine isDeg_sum Finset.univ _ fun σ _ => ?_
  have hprod : IsDeg 3 (∏ i : Fin 3, M (σ i) i) := by
    have h := isDeg_finset_prod (Finset.univ : Finset (Fin 3)) (fun _ => 1)
      (fun i => M (σ i) i) (fun i _ => hM (σ i) i)
    simpa using h
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul K]
  exact isDeg_smul _ hprod

lemma isDeg_w_vec {P : Matrix (Fin 4) (Fin 3) (MvPolynomial (Fin 4) K)}
    (hP : ∀ m c, IsDeg 1 (P m c)) (k : Fin 4) : IsDeg 3 (w_vec P k) := by
  unfold w_vec
  have hdet : IsDeg 3 (subP P k).det := isDeg_det_3 fun i j => hP (k.succAbove i) j
  have hs : (-1 : MvPolynomial (Fin 4) K) ^ k.val = MvPolynomial.C ((-1 : K) ^ k.val) := by
    rw [map_pow, map_neg, map_one]
  rw [hs]
  exact isDeg_C_mul _ hdet

lemma isDeg_adjugate_3 {M : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 4) K)}
    (hM : ∀ i j, IsDeg 1 (M i j)) (i j : Fin 3) : IsDeg 2 (M.adjugate i j) := by
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  refine isDeg_sum Finset.univ _ fun σ _ => ?_
  have hprod : IsDeg 2 (∏ r : Fin 3, Matrix.updateRow M j (Pi.single i 1) (σ r) r) := by
    by_cases hσ : σ i = j
    · have hsingle : (∏ r : Fin 3, Matrix.updateRow M j (Pi.single i 1) (σ r) r) =
          ∏ r ∈ Finset.univ.erase i, M (σ r) r := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hi : Matrix.updateRow M j (Pi.single i 1) (σ i) i = 1 := by
          rw [hσ, Matrix.updateRow_self, Pi.single_eq_same]
        rw [hi, one_mul]
        refine Finset.prod_congr rfl fun r hr => ?_
        have hri : r ≠ i := (Finset.mem_erase.mp hr).1
        have hne : σ r ≠ j := by intro heq; exact hri (σ.injective (heq.trans hσ.symm))
        rw [Matrix.updateRow_ne hne]
      rw [hsingle]
      have hcard : (∑ _r ∈ Finset.univ.erase i, (1 : ℕ)) = 2 := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
      rw [← hcard]
      exact isDeg_finset_prod _ (fun _ => 1) _ fun r _ => hM (σ r) r
    · have hzero : (∏ r : Fin 3, Matrix.updateRow M j (Pi.single i 1) (σ r) r) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm j)) ?_
        rw [Equiv.apply_symm_apply, Matrix.updateRow_self]
        have hne : σ.symm j ≠ i := fun h => hσ (by rw [← h, Equiv.apply_symm_apply])
        exact Pi.single_eq_of_ne hne _
      rw [hzero]
      exact isDeg_zero 2
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul K]
  exact isDeg_smul _ hprod

lemma isDeg_A_cof {P : Matrix (Fin 4) (Fin 3) (MvPolynomial (Fin 4) K)}
    (hP : ∀ m c, IsDeg 1 (P m c)) (k : Fin 4) (c : Fin 3) (m : Fin 4) :
    IsDeg 2 (A_cof P k c m) := by
  unfold A_cof
  simp only [Matrix.of_apply]
  refine isDeg_sum Finset.univ _ fun i _ => ?_
  split_ifs
  · have hs : (-1 : MvPolynomial (Fin 4) K) ^ k.val = MvPolynomial.C ((-1 : K) ^ k.val) := by
      rw [map_pow, map_neg, map_one]
    rw [hs]
    exact isDeg_C_mul _ (isDeg_adjugate_3 (fun a b => hP (k.succAbove a) b) c i)
  · exact isDeg_zero 2

/-- Ring-homomorphism naturality of `P_poly` and `w_vec`. -/
lemma map_P_poly {K₁ K₂ : Type*} [CommRing K₁] [CommRing K₂] (φ : K₁ →+* K₂)
    (B0 : Fin 10 → Fin 3 → K₁) :
    (P_poly B0).map (MvPolynomial.map φ) = P_poly (fun s c => φ (B0 s c)) := by
  ext m c
  simp [P_poly, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]

lemma map_w_vec {K₁ K₂ : Type*} [CommRing K₁] [CommRing K₂] (φ : K₁ →+* K₂)
    (B0 : Fin 10 → Fin 3 → K₁) (k : Fin 4) :
    MvPolynomial.map φ (w_vec (P_poly B0) k) = w_vec (P_poly (fun s c => φ (B0 s c))) k := by
  unfold w_vec
  rw [map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  have hsub : (MvPolynomial.map φ).mapMatrix (subP (P_poly B0) k) =
      subP (P_poly (fun s c => φ (B0 s c))) k := by
    refine Matrix.ext fun i j => ?_
    change MvPolynomial.map φ (P_poly B0 (k.succAbove i) j) =
      P_poly (fun s c => φ (B0 s c)) (k.succAbove i) j
    exact congrFun (congrFun (map_P_poly φ B0) (k.succAbove i)) j
  rw [hsub]

/-- Degree-8 ideal multiplication matrix `I8_mat B0 : Matrix (HomMI 8) (Fin 4 × HomMI 5) K`
representing `(g₀, g₁, g₂, g₃) ↦ ∑_k g_k * w_k(P_poly B0)`. -/
def I8_mat (B0 : Fin 10 → Fin 3 → K) : Matrix (HomMI 8) (Fin 4 × HomMI 5) K :=
  Matrix.of fun α p =>
    (MvPolynomial.monomial (miToFinsupp p.2.val) (1 : K) * w_vec (P_poly B0) p.1).coeff
      (miToFinsupp α.val)

lemma map_I8_mat {K₁ K₂ : Type*} [CommRing K₁] [CommRing K₂] (φ : K₁ →+* K₂)
    (B0 : Fin 10 → Fin 3 → K₁) :
    (I8_mat B0).map φ = I8_mat (fun s c => φ (B0 s c)) := by
  ext α p
  simp only [I8_mat, Matrix.map_apply, Matrix.of_apply, ← MvPolynomial.coeff_map, map_mul,
    MvPolynomial.map_monomial, map_one, map_w_vec]

/-- Jet-space zero-order coefficient extraction `B0_jet z s c = B_der z s c 0`. -/
def B0_jet (z : Tower 4 14 (R 11)) (s : Fin 10) (c : Fin 3) : ℝ :=
  B_der z s c 0

/-- Jet-space first-order coefficient extraction `B1_jet z b s c = B_der z s c (unitMI b)`. -/
def B1_jet (z : Tower 4 14 (R 11)) (b : Fin 4) (s : Fin 10) (c : Fin 3) : ℝ :=
  B_der z s c (unitMI b)

/-- Jet-space zero-order `C_jet` extraction `C0_jet z m c = C_der z m c 0`. -/
def C0_jet (z : Tower 4 14 (R 11)) (m : Fin 4) (c : Fin 3) : ℝ :=
  C_der z m c 0

/-- Smoothness of every coefficient of `w_vec (P_poly (B0_jet z)) k` on `U0_14`. -/
lemma contDiffOn_w_vec_coeff (k : Fin 4) (γ : Fin 4 →₀ ℕ) :
    ContDiffOn ℝ ∞ (fun z => (w_vec (P_poly (B0_jet z)) k).coeff γ) U0_14 := by
  have hP_coeff (m : Fin 4) (c : Fin 3) (β : Fin 4 →₀ ℕ) :
      ContDiffOn ℝ ∞ (fun z => (P_poly (B0_jet z) m c).coeff β) U0_14 := by
    have heq : (fun z => (P_poly (B0_jet z) m c).coeff β) =
        fun z => ∑ i : Fin 4, B0_jet z (symId i m) c *
          (MvPolynomial.X i : MvPolynomial (Fin 4) ℝ).coeff β := by
      funext z
      simp [P_poly, MvPolynomial.coeff_C_mul]
    rw [heq]
    exact ContDiffOn.sum fun i _ => (contDiffOn_B_der (symId i m) c 0).mul contDiffOn_const
  have hmul_coeff {f g : Tower 4 14 (R 11) → MvPolynomial (Fin 4) ℝ}
      (hf : ∀ β, ContDiffOn ℝ ∞ (fun z => (f z).coeff β) U0_14)
      (hg : ∀ β, ContDiffOn ℝ ∞ (fun z => (g z).coeff β) U0_14)
      (β : Fin 4 →₀ ℕ) :
      ContDiffOn ℝ ∞ (fun z => (f z * g z).coeff β) U0_14 := by
    have heq : (fun z => (f z * g z).coeff β) =
        fun z => ∑ p ∈ Finset.antidiagonal β, (f z).coeff p.1 * (g z).coeff p.2 :=
      funext fun z => MvPolynomial.coeff_mul (f z) (g z) β
    rw [heq]
    exact ContDiffOn.sum fun p _ => (hf p.1).mul (hg p.2)
  have hdet_coeff : ContDiffOn ℝ ∞ (fun z => ((subP (P_poly (B0_jet z)) k).det).coeff γ) U0_14 := by
    have heq : (fun z => ((subP (P_poly (B0_jet z)) k).det).coeff γ) =
        fun z => ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (∏ i : Fin 3, subP (P_poly (B0_jet z)) k (σ i) i).coeff γ := by
      funext z
      rw [Matrix.det_apply, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, AddMonoidAlgebra.coeff_smul, smul_apply,
        smul_eq_mul]
    rw [heq]
    refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul ?_
    have hprod3 (z : Tower 4 14 (R 11)) :
        (∏ i : Fin 3, subP (P_poly (B0_jet z)) k (σ i) i) =
        (P_poly (B0_jet z) (k.succAbove (σ 0)) 0 * P_poly (B0_jet z) (k.succAbove (σ 1)) 1) *
          P_poly (B0_jet z) (k.succAbove (σ 2)) 2 := by
      rw [Fin.prod_univ_three]; rfl
    simp_rw [hprod3]
    exact hmul_coeff (hmul_coeff (hP_coeff _ _) (hP_coeff _ _)) (hP_coeff _ _) γ
  have hw_eq : (fun z => (w_vec (P_poly (B0_jet z)) k).coeff γ) =
      fun z => (-1 : ℝ) ^ k.val * ((subP (P_poly (B0_jet z)) k).det).coeff γ := by
    funext z
    unfold w_vec
    have hs : (-1 : MvPolynomial (Fin 4) ℝ) ^ k.val = MvPolynomial.C ((-1 : ℝ) ^ k.val) := by
      rw [map_pow, map_neg, map_one]
    rw [hs, MvPolynomial.coeff_C_mul]
  rw [hw_eq]
  exact contDiffOn_const.mul hdet_coeff

lemma contDiffOn_I8_mat (α : HomMI 8) (p : Fin 4 × HomMI 5) :
    ContDiffOn ℝ ∞ (fun z => I8_mat (B0_jet z) α p) U0_14 := by
  have heq : (fun z => I8_mat (B0_jet z) α p) =
      fun z => ∑ q ∈ Finset.antidiagonal (miToFinsupp α.val),
        (MvPolynomial.monomial (miToFinsupp p.2.val) (1 : ℝ)).coeff q.1 *
          (w_vec (P_poly (B0_jet z)) p.1).coeff q.2 := by
    funext z
    simp only [I8_mat, Matrix.of_apply, MvPolynomial.coeff_mul]
  rw [heq]
  exact ContDiffOn.sum fun q _ => contDiffOn_const.mul (contDiffOn_w_vec_coeff p.1 q.2)

/-- Open upper-bound certificate domain on `Tower 4 14 (R 11)`:
`z ∈ U0_14` where a chosen coefficient of `w_vec` is nonzero and a chosen `119 × 119` minor
of `I8_mat (B0_jet z)` is invertible. -/
def U_upper (m₀ : Fin 4) (γ₀ : MI 4)
    (I8 : Fin 119 → HomMI 8) (J8 : Fin 119 → Fin 4 × HomMI 5) : Set (Tower 4 14 (R 11)) :=
  {z ∈ U0_14 |
    (w_vec (P_poly (B0_jet z)) m₀).coeff (miToFinsupp γ₀) ≠ 0 ∧
    ((I8_mat (B0_jet z)).submatrix I8 J8).det ≠ 0}

theorem isOpen_U_upper (m₀ : Fin 4) (γ₀ : MI 4)
    (I8 : Fin 119 → HomMI 8) (J8 : Fin 119 → Fin 4 × HomMI 5) :
    IsOpen (U_upper m₀ γ₀ I8 J8) := by
  have h1 : IsOpen {z ∈ U0_14 | (w_vec (P_poly (B0_jet z)) m₀).coeff (miToFinsupp γ₀) ≠ 0} :=
    (contDiffOn_w_vec_coeff m₀ (miToFinsupp γ₀)).continuousOn.isOpen_inter_preimage
      isOpen_U0_14 isOpen_compl_singleton
  have h2 : IsOpen {z ∈ U0_14 | ((I8_mat (B0_jet z)).submatrix I8 J8).det ≠ 0} :=
    (contDiffOn_matrix_det (fun i j => contDiffOn_I8_mat (I8 i) (J8 j))).continuousOn.isOpen_inter_preimage
      isOpen_U0_14 isOpen_compl_singleton
  have heq : U_upper m₀ γ₀ I8 J8 =
      {z ∈ U0_14 | (w_vec (P_poly (B0_jet z)) m₀).coeff (miToFinsupp γ₀) ≠ 0} ∩
      {z ∈ U0_14 | ((I8_mat (B0_jet z)).submatrix I8 J8).det ≠ 0} := by
    ext z; simp [U_upper, and_assoc, and_left_comm]
  rw [heq]
  exact h1.inter h2

end SymbolAndMinors

/-! ### 3. Exact Block Identities on `M_jet(z)` and Top-Two-Layer Syzygies -/

section TopTwoLayers

/-- Embedding of `TopRow` into `RowIdx`. -/
def topRowEmbed : TopRow → RowIdx
  | Sum.inl (α, m) => (⟨α.val, by have := α.property; omega⟩, m)
  | Sum.inr (α, m) => (⟨α.val, by have := α.property; omega⟩, m)

/-- Embedding of `TopCol` into `ColIdx`. -/
def topColEmbed : TopCol → ColIdx
  | Sum.inl (β, c) => (⟨β.val, by have := β.property; omega⟩, c)
  | Sum.inr (β, c) => (⟨β.val, by have := β.property; omega⟩, c)

lemma topColEmbed_injective : Function.Injective topColEmbed := by
  rintro (⟨⟨β₁, h1⟩, c₁⟩ | ⟨⟨β₁, h1⟩, c₁⟩) (⟨⟨β₂, h2⟩, c₂⟩ | ⟨⟨β₂, h2⟩, c₂⟩) h
  · simp only [topColEmbed, Prod.mk.injEq, Subtype.mk.injEq] at h
    exact congrArg Sum.inl (Prod.ext (Subtype.ext h.1) h.2)
  · simp only [topColEmbed, Prod.mk.injEq, Subtype.mk.injEq] at h
    have := h.1; subst this; omega
  · simp only [topColEmbed, Prod.mk.injEq, Subtype.mk.injEq] at h
    have := h.1; subst this; omega
  · simp only [topColEmbed, Prod.mk.injEq, Subtype.mk.injEq] at h
    exact congrArg Sum.inr (Prod.ext (Subtype.ext h.1) h.2)

/-- Top-two-layer `2600 × 2457` submatrix `T_mat z` of `M_jet z`. -/
def T_mat (z : Tower 4 14 (R 11)) : Matrix TopRow TopCol ℝ :=
  (M_jet z).submatrix topRowEmbed topColEmbed

/-- Block-lower-triangular vanishing: `M_jet z (α, m) (β, c) = 0` whenever `|β| ≥ |α| + 2`. -/
lemma M_jet_eq_zero_of_deg_gt (z : Tower 4 14 (R 11)) (row : RowIdx) (col : ColIdx)
    (hgt : miDeg row.1.val + 2 ≤ miDeg col.1.val) :
    M_jet z row col = 0 := by
  obtain ⟨⟨α, hα⟩, m⟩ := row
  obtain ⟨⟨β, hβ⟩, c⟩ := col
  dsimp only at hgt
  unfold M_jet
  simp only [Matrix.of_apply]
  have h1 : ¬(∀ k : Fin 4, β k ≤ α k) := by
    intro hle
    have := miDeg_le_of_le hle
    omega
  simp only [h1, ↓reduceIte, zero_add]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h2 : ¬(1 ≤ β i ∧ ∀ k : Fin 4, (β - unitMI i) k ≤ α k) := by
    rintro ⟨hbi, hle⟩
    have hdeg_sub : miDeg (β - unitMI i) + 1 = miDeg β := by
      unfold miDeg
      rw [← Finset.add_sum_erase Finset.univ (fun k => (β - unitMI i) k) (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ (fun k => β k) (Finset.mem_univ i)]
      have hrest : (∑ k ∈ Finset.univ.erase i, (β - unitMI i) k) =
          ∑ k ∈ Finset.univ.erase i, β k :=
        Finset.sum_congr rfl fun k hk => by
          have hki : k ≠ i := (Finset.mem_erase.mp hk).1
          simp [unitMI, hki]
      rw [hrest]
      have hi : (β - unitMI i) i = β i - 1 := by simp [unitMI]
      rw [hi]; omega
    have hle_deg := miDeg_le_of_le hle
    omega
  simp only [h2, ↓reduceIte]

/-- Principal block identity (`|β| = d + 1`, `|α| = d`): left multiplication by homogeneous
degree-`d` vector `v` equals polynomial multiplication by `P_poly (B0_jet z)`. -/
lemma sum_M_jet_principal (z : Tower 4 14 (R 11)) {d : ℕ} (hd : d ≤ 11)
    (v : HomMI d × Fin 4 → ℝ) (β : HomMI (d + 1)) (c : Fin 3) :
    (∑ p : HomMI d × Fin 4,
        v p * M_jet z (⟨p.1.val, le_trans (le_of_eq p.1.property) hd⟩, p.2)
          (⟨β.val, by have := β.property; omega⟩, c)) =
      (∑ m : Fin 4, polyOfHom (fun α : HomMI d => v (α, m)) * P_poly (B0_jet z) m c).coeff
        (miToFinsupp β.val) := by
  have hentry (α : HomMI d) (m : Fin 4) :
      M_jet z (⟨α.val, le_trans (le_of_eq α.property) hd⟩, m)
        (⟨β.val, by have := β.property; omega⟩, c) =
      ∑ i : Fin 4,
        if β.val = α.val + unitMI i then B0_jet z (symId i m) c else 0 := by
    unfold M_jet B0_jet
    simp only [Matrix.of_apply]
    have hnotle : ¬(∀ k : Fin 4, β.val k ≤ α.val k) := by
      intro hle
      have := miDeg_le_of_le hle
      rw [β.property, α.property] at this
      omega
    simp only [hnotle, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hiff : (1 ≤ β.val i ∧ ∀ k : Fin 4, (β.val - unitMI i) k ≤ α.val k) ↔
        β.val = α.val + unitMI i := by
      constructor
      · rintro ⟨hbi, hle⟩
        have hdeg_sub : miDeg (β.val - unitMI i) = d := by
          unfold miDeg
          rw [← Finset.add_sum_erase Finset.univ (fun k => (β.val - unitMI i) k) (Finset.mem_univ i)]
          have hrest : (∑ k ∈ Finset.univ.erase i, (β.val - unitMI i) k) =
              ∑ k ∈ Finset.univ.erase i, β.val k :=
            Finset.sum_congr rfl fun k hk => by
              have hki : k ≠ i := (Finset.mem_erase.mp hk).1
              simp [unitMI, hki]
          rw [hrest]
          have hβsum : β.val i + ∑ k ∈ Finset.univ.erase i, β.val k = d + 1 := by
            rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            exact β.property
          have hi : (β.val - unitMI i) i = β.val i - 1 := by simp [unitMI]
          rw [hi]; omega
        have heq_sub : β.val - unitMI i = α.val := by
          by_contra hne
          have hex : ∃ k, (β.val - unitMI i) k < α.val k := by
            by_contra hall; push Not at hall
            exact hne (funext fun k => le_antisymm (hle k) (hall k))
          obtain ⟨k₀, hk₀⟩ := hex
          have hlt : miDeg (β.val - unitMI i) < miDeg α.val :=
            Finset.sum_lt_sum (fun k _ => hle k) ⟨k₀, Finset.mem_univ k₀, hk₀⟩
          rw [hdeg_sub, α.property] at hlt
          omega
        funext k
        have hk := congrFun heq_sub k
        by_cases hki : k = i
        · subst hki; simp [unitMI] at hk ⊢; omega
        · simp [unitMI, hki] at hk ⊢; exact hk
      · intro hbe
        rw [hbe]
        have hsub : α.val + unitMI i - unitMI i = α.val := by
          funext k; by_cases hki : k = i <;> simp [unitMI, hki]
        rw [hsub]
        exact ⟨by simp [unitMI], fun _ => le_rfl⟩
    by_cases h : β.val = α.val + unitMI i
    · have hcond : 1 ≤ β.val i ∧ ∀ k : Fin 4, (β.val - unitMI i) k ≤ α.val k := hiff.mpr h
      have hsub : β.val - unitMI i = α.val := by
        rw [h]; funext k; by_cases hki : k = i <;> simp [unitMI, hki]
      have hsub2 : α.val - α.val = 0 := funext fun k => Nat.sub_self _
      rw [ite_eq_left_iff.mpr (fun hn => (hn hcond).elim),
        ite_eq_left_iff.mpr (fun hn => (hn h).elim),
        hsub, hsub2, miChoose_self, Nat.cast_one, one_mul]
    · simp only [mt hiff.mp h, h, ↓reduceIte]
  rw [Fintype.sum_prod_type_right]
  simp_rw [hentry, Finset.mul_sum]
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [polyOfHom, P_poly, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum,
    MvPolynomial.coeff_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => ?_
  have hmon :
      MvPolynomial.monomial (miToFinsupp α.val) (v (α, m)) *
        (MvPolynomial.C (B0_jet z (symId i m) c) * MvPolynomial.X i) =
      MvPolynomial.monomial (miToFinsupp (α.val + unitMI i))
        (v (α, m) * B0_jet z (symId i m) c) := by
    rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial]
    have hexp : miToFinsupp α.val + Finsupp.single i 1 = miToFinsupp (α.val + unitMI i) := by
      ext k; by_cases hki : k = i <;> simp [miToFinsupp, unitMI, hki]
    rw [hexp]
  rw [hmon, MvPolynomial.coeff_monomial]
  have hiff : miToFinsupp β.val = miToFinsupp (α.val + unitMI i) ↔ β.val = α.val + unitMI i := by
    constructor
    · intro h; funext k; exact congrFun (congrArg DFunLike.coe h) k
    · intro h; rw [h]
  by_cases h : β.val = α.val + unitMI i
  · rw [ite_eq_left_iff.mpr (fun hn => (hn h).elim),
      ite_eq_left_iff.mpr (fun hn => (hn (hiff.mpr h)).elim)]
  · rw [ite_eq_right_iff.mpr (fun hp => (h hp).elim),
      ite_eq_right_iff.mpr (fun hp => (h (hiff.mp hp)).elim), mul_zero]

/-- Sub-principal block identity (`|β| = d`, `|α| = d`): left multiplication by homogeneous
degree-`d` vector `v` equals `C(C0) * v + ∑_b pderiv b v * P1_poly b`. -/
lemma sum_M_jet_subprincipal (z : Tower 4 14 (R 11)) {d : ℕ} (hd : d ≤ 11)
    (v : HomMI d × Fin 4 → ℝ) (β : HomMI d) (c : Fin 3) :
    (∑ p : HomMI d × Fin 4,
        v p * M_jet z (⟨p.1.val, le_trans (le_of_eq p.1.property) hd⟩, p.2)
          (⟨β.val, by have := β.property; omega⟩, c)) =
      (∑ m : Fin 4,
        (MvPolynomial.C (C0_jet z m c) * polyOfHom (fun α : HomMI d => v (α, m)) +
          ∑ b : Fin 4,
            MvPolynomial.pderiv b (polyOfHom (fun α : HomMI d => v (α, m))) *
              P1_poly (B1_jet z) b m c)).coeff (miToFinsupp β.val) := by
  have hentry (α : HomMI d) (m : Fin 4) :
      M_jet z (⟨α.val, le_trans (le_of_eq α.property) hd⟩, m)
        (⟨β.val, by have := β.property; omega⟩, c) =
      (if α.val = β.val then C0_jet z m c else 0) +
      ∑ b : Fin 4, ∑ i : Fin 4,
        if 1 ≤ α.val b ∧ β.val = (α.val - unitMI b) + unitMI i then
          (α.val b : ℝ) * B1_jet z b (symId i m) c
        else 0 := by
    unfold M_jet C0_jet B1_jet
    simp only [Matrix.of_apply]
    congr 1
    · have hiff : (∀ k : Fin 4, β.val k ≤ α.val k) ↔ α.val = β.val := by
        constructor
        · intro hle
          by_contra hne
          have hex : ∃ k, β.val k < α.val k := by
            by_contra hall; push Not at hall
            exact hne (funext fun k => le_antisymm (hall k) (hle k))
          obtain ⟨k₀, hk₀⟩ := hex
          have hlt : miDeg β.val < miDeg α.val :=
            Finset.sum_lt_sum (fun k _ => hle k) ⟨k₀, Finset.mem_univ k₀, hk₀⟩
          rw [β.property, α.property] at hlt; omega
        · intro h; rw [h]; intro _; exact le_rfl
      by_cases h : α.val = β.val
      · have hle : ∀ k : Fin 4, β.val k ≤ α.val k := hiff.mpr h
        have h0 : α.val - β.val = 0 := by rw [h]; funext k; exact Nat.sub_self _
        rw [ite_eq_left_iff.mpr (fun hn => (hn hle).elim),
          ite_eq_left_iff.mpr (fun hn => (hn h).elim),
          h0, h, miChoose_self, Nat.cast_one, one_mul]
      · simp only [mt hiff.mp h, h, ↓reduceIte]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hcond : 1 ≤ β.val i ∧ ∀ k : Fin 4, (β.val - unitMI i) k ≤ α.val k
      · simp only [hcond]
        have hdeg_diff : miDeg (α.val - (β.val - unitMI i)) = 1 := by
          have hsub_add : (β.val - unitMI i) + (α.val - (β.val - unitMI i)) = α.val := by
            funext k; exact Nat.add_sub_of_le (hcond.2 k)
          have hdeg_sub : miDeg (β.val - unitMI i) + 1 = d := by
            unfold miDeg
            rw [← Finset.add_sum_erase Finset.univ (fun k => (β.val - unitMI i) k) (Finset.mem_univ i)]
            have hrest : (∑ k ∈ Finset.univ.erase i, (β.val - unitMI i) k) =
                ∑ k ∈ Finset.univ.erase i, β.val k :=
              Finset.sum_congr rfl fun k hk => by
                have hki : k ≠ i := (Finset.mem_erase.mp hk).1
                simp [unitMI, hki]
            rw [hrest]
            have hβsum : β.val i + ∑ k ∈ Finset.univ.erase i, β.val k = d := by
              rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]
              exact β.property
            have hi : (β.val - unitMI i) i = β.val i - 1 := by simp [unitMI]
            rw [hi]; have := hcond.1; omega
          have hsum := congrArg miDeg hsub_add
          rw [miDeg_add, α.property] at hsum
          omega
        have hex_b : ∃ b : Fin 4, α.val - (β.val - unitMI i) = unitMI b := by
          have hpos : ∃ b : Fin 4, 1 ≤ (α.val - (β.val - unitMI i)) b := by
            by_contra hall; push Not at hall
            have hz : miDeg (α.val - (β.val - unitMI i)) = 0 :=
              Finset.sum_eq_zero fun k _ => by have := hall k; omega
            omega
          obtain ⟨b, hb⟩ := hpos
          refine ⟨b, funext fun k => ?_⟩
          have hsum : (α.val - (β.val - unitMI i)) b +
              ∑ j ∈ Finset.univ.erase b, (α.val - (β.val - unitMI i)) j = 1 := by
            rw [Finset.add_sum_erase _ _ (Finset.mem_univ b)]
            exact hdeg_diff
          by_cases hkb : k = b
          · subst hkb; simp only [unitMI, ↓reduceIte]; omega
          · simp only [unitMI, hkb, ↓reduceIte]
            have hle_sum : (α.val - (β.val - unitMI i)) k ≤
                ∑ j ∈ Finset.univ.erase b, (α.val - (β.val - unitMI i)) j :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hkb, Finset.mem_univ k⟩)
            omega
        obtain ⟨b₀, hb₀⟩ := hex_b
        have hsub_eq : β.val - unitMI i = α.val - unitMI b₀ := by
          funext k
          have hk := congrFun hb₀ k
          have hle := hcond.2 k
          simp only [Pi.sub_apply] at hk hle ⊢
          omega
        have hαb₀ : 1 ≤ α.val b₀ := by
          have hk := congrFun hb₀ b₀
          simp only [Pi.sub_apply, unitMI, ↓reduceIte] at hk
          omega
        have hβ_eq : β.val = (α.val - unitMI b₀) + unitMI i := by
          funext k
          have hk := congrFun hsub_eq k
          by_cases hki : k = i
          · subst hki; simp only [Pi.sub_apply, Pi.add_apply, unitMI, ↓reduceIte] at hk ⊢
            have := hcond.1; omega
          · simp only [Pi.sub_apply, Pi.add_apply, unitMI, hki, ↓reduceIte, Nat.sub_zero, add_zero] at hk ⊢
            exact hk
        rw [Finset.sum_eq_single b₀]
        · rw [hb₀, hsub_eq, miChoose_sub_unitMI hαb₀]
          simp [hαb₀, hβ_eq]
        · intro b _ hne
          have hnot : ¬(1 ≤ α.val b ∧ β.val = (α.val - unitMI b) + unitMI i) := by
            rintro ⟨hαb, hβb⟩
            have hsub_b : α.val - unitMI b = α.val - unitMI b₀ := by
              have := congrArg (fun x => x - unitMI i) (hβb.symm.trans hβ_eq)
              funext k
              have hk := congrFun this k
              by_cases hki : k = i
              · subst hki; simp [unitMI] at hk; exact hk
              · simp [unitMI, hki] at hk; exact hk
            have hkb := congrFun hsub_b b
            simp only [Pi.sub_apply, unitMI, ↓reduceIte, hne, Nat.sub_zero] at hkb
            omega
          simp only [hnot, ↓reduceIte]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hcond, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun b _ => ?_
        have hnot : ¬(1 ≤ α.val b ∧ β.val = (α.val - unitMI b) + unitMI i) := by
          rintro ⟨hαb, hβb⟩
          apply hcond
          rw [hβb]
          have hsub : (α.val - unitMI b) + unitMI i - unitMI i = α.val - unitMI b := by
            funext k; by_cases hki : k = i <;> simp [unitMI, hki]
          rw [hsub]
          exact ⟨by simp [unitMI], fun k => Nat.sub_le _ _⟩
        simp only [hnot, ↓reduceIte]
  rw [Fintype.sum_prod_type_right]
  simp_rw [hentry, mul_add]
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_add_distrib]
  rw [AddMonoidAlgebra.coeff_add, add_apply]
  congr 1
  · change (∑ α : HomMI d, v (α, m) * if α.val = β.val then C0_jet z m c else 0) =
      (MvPolynomial.C (C0_jet z m c) * polyOfHom (fun α : HomMI d => v (α, m))).coeff (miToFinsupp β.val)
    rw [MvPolynomial.coeff_C_mul, coeff_polyOfHom_eq, Finset.sum_eq_single β]
    · simp [mul_comm]
    · intro α _ hne
      have hnv : α.val ≠ β.val := fun h => hne (Subtype.ext h)
      simp [hnv]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · change (∑ α : HomMI d, v (α, m) * ∑ b : Fin 4, ∑ i : Fin 4,
        if 1 ≤ α.val b ∧ β.val = (α.val - unitMI b) + unitMI i then
          (α.val b : ℝ) * B1_jet z b (symId i m) c else 0) =
      (∑ b : Fin 4, MvPolynomial.pderiv b (polyOfHom (fun α : HomMI d => v (α, m))) *
        P1_poly (B1_jet z) b m c).coeff (miToFinsupp β.val)
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [polyOfHom, P1_poly, Matrix.of_apply, map_sum, Finset.sum_mul, Finset.mul_sum,
      MvPolynomial.coeff_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => ?_
    by_cases hαb : 1 ≤ α.val b
    · have hpd : MvPolynomial.pderiv b (MvPolynomial.monomial (miToFinsupp α.val) (v (α, m))) =
          MvPolynomial.monomial (miToFinsupp (α.val - unitMI b)) (v (α, m) * (α.val b : ℝ)) := by
        ext γ
        rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        have hiff : miToFinsupp α.val = γ + Finsupp.single b 1 ↔ miToFinsupp (α.val - unitMI b) = γ := by
          constructor
          · intro h
            ext k
            have hk := congrFun (congrArg DFunLike.coe h) k
            by_cases hkb : k = b
            · subst hkb; simp only [miToFinsupp_apply, Pi.sub_apply, unitMI, ↓reduceIte,
                add_apply, Finsupp.single_eq_same] at hk ⊢; omega
            · simp only [miToFinsupp_apply, add_apply, Finsupp.single_apply,
                hkb, ↓reduceIte, add_zero] at hk
              simp only [miToFinsupp_apply, Pi.sub_apply, unitMI, hkb, ↓reduceIte, Nat.sub_zero]
              exact hk
          · intro h
            ext k
            have hk := congrFun (congrArg DFunLike.coe h) k
            by_cases hkb : k = b
            · subst hkb; simp only [miToFinsupp_apply, Pi.sub_apply, unitMI, ↓reduceIte,
                add_apply, Finsupp.single_eq_same] at hk ⊢; omega
            · simp only [miToFinsupp_apply, Pi.sub_apply, unitMI, hkb, ↓reduceIte, Nat.sub_zero] at hk
              simp only [miToFinsupp_apply, add_apply, Finsupp.single_apply,
                hkb, ↓reduceIte, add_zero]
              exact hk
        by_cases h : miToFinsupp (α.val - unitMI b) = γ
        · rw [ite_eq_left_iff.mpr (fun hn => (hn (hiff.mpr h).symm).elim),
            ite_eq_left_iff.mpr (fun hn => (hn h.symm).elim)]
          have hγb : γ b = α.val b - 1 := by
            rw [← h]; simp [unitMI]
          rw [hγb]
          have hnat : (α.val b - 1 : ℕ) + 1 = α.val b := by omega
          have hcast : ((α.val b - 1 : ℕ) : ℝ) + 1 = (α.val b : ℝ) := by exact_mod_cast hnat
          rw [hcast]
        · rw [ite_eq_right_iff.mpr (fun hp => (h (hiff.mp hp.symm)).elim),
            ite_eq_right_iff.mpr (fun hp => (h hp.symm).elim), zero_mul]
      rw [hpd]
      have hmon :
          MvPolynomial.monomial (miToFinsupp (α.val - unitMI b)) (v (α, m) * (α.val b : ℝ)) *
            (MvPolynomial.C (B1_jet z b (symId i m) c) * MvPolynomial.X i) =
          MvPolynomial.monomial (miToFinsupp ((α.val - unitMI b) + unitMI i))
            (v (α, m) * ((α.val b : ℝ) * B1_jet z b (symId i m) c)) := by
        rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial]
        have hexp : miToFinsupp (α.val - unitMI b) + Finsupp.single i 1 =
            miToFinsupp ((α.val - unitMI b) + unitMI i) := by
          ext k; by_cases hki : k = i <;> simp [miToFinsupp, unitMI, hki]
        rw [hexp]
        congr 1; ring
      rw [hmon, MvPolynomial.coeff_monomial]
      have hiff : miToFinsupp β.val = miToFinsupp ((α.val - unitMI b) + unitMI i) ↔
          β.val = (α.val - unitMI b) + unitMI i := by
        constructor
        · intro h; funext k; exact congrFun (congrArg DFunLike.coe h) k
        · intro h; rw [h]
      by_cases h : β.val = (α.val - unitMI b) + unitMI i
      · rw [ite_eq_left_iff.mpr (fun hn => (hn ⟨hαb, h⟩).elim),
          ite_eq_left_iff.mpr (fun hn => (hn (hiff.mpr h)).elim)]
      · rw [ite_eq_right_iff.mpr (fun hp => (h hp.2).elim),
          ite_eq_right_iff.mpr (fun hp => (h (hiff.mp hp)).elim), mul_zero]
    · have h0 : α.val b = 0 := by omega
      have hpd0 : MvPolynomial.pderiv b (MvPolynomial.monomial (miToFinsupp α.val) (v (α, m))) = 0 := by
        ext γ
        rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_monomial]
        have hne : γ + Finsupp.single b 1 ≠ miToFinsupp α.val := by
          intro h
          have hk := congrFun (congrArg DFunLike.coe h) b
          simp only [miToFinsupp_apply, add_apply, Finsupp.single_eq_same, h0] at hk
          omega
        simp [hne]
      rw [hpd0, zero_mul]
      simp [hαb]

/-- Exact characterization of `v ∈ ker (T_mat z)ᵀ` in terms of homogeneous polynomials
`p₁₀ m` (deg 10) and `p₁₁ m` (deg 11). -/
lemma mem_ker_T_mat_transpose_iff (z : Tower 4 14 (R 11)) (v : TopRow → ℝ) :
    v ∈ LinearMap.ker (T_mat z)ᵀ.mulVecLin ↔
      (∀ c : Fin 3,
        ∑ m : Fin 4, polyOfHom (fun α : HomMI 11 => v (Sum.inr (α, m))) *
          P_poly (B0_jet z) m c = 0) ∧
      (∀ c : Fin 3,
        (∑ m : Fin 4, polyOfHom (fun α : HomMI 10 => v (Sum.inl (α, m))) *
          P_poly (B0_jet z) m c) +
        (∑ m : Fin 4,
          (MvPolynomial.C (C0_jet z m c) * polyOfHom (fun α : HomMI 11 => v (Sum.inr (α, m))) +
            ∑ b : Fin 4,
              MvPolynomial.pderiv b (polyOfHom (fun α : HomMI 11 => v (Sum.inr (α, m)))) *
                P1_poly (B1_jet z) b m c)) = 0) := by
  have hcoord (col : TopCol) :
      ((T_mat z)ᵀ.mulVecLin v) col =
      (∑ p : HomMI 10 × Fin 4,
        v (Sum.inl p) * M_jet z (topRowEmbed (Sum.inl p)) (topColEmbed col)) +
      (∑ p : HomMI 11 × Fin 4,
        v (Sum.inr p) * M_jet z (topRowEmbed (Sum.inr p)) (topColEmbed col)) := by
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      T_mat, Matrix.submatrix_apply]
    rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun p _ => mul_comm _ _)
      (Finset.sum_congr rfl fun p _ => mul_comm _ _)
  have h12 (β : HomMI 12) (c : Fin 3) :
      ((T_mat z)ᵀ.mulVecLin v) (Sum.inr (β, c)) =
      (∑ m : Fin 4, polyOfHom (fun α : HomMI 11 => v (Sum.inr (α, m))) *
        P_poly (B0_jet z) m c).coeff (miToFinsupp β.val) := by
    rw [hcoord]
    have hzero : (∑ p : HomMI 10 × Fin 4,
        v (Sum.inl p) * M_jet z (topRowEmbed (Sum.inl p)) (topColEmbed (Sum.inr (β, c)))) = 0 := by
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [M_jet_eq_zero_of_deg_gt, mul_zero]
      change miDeg p.1.val + 2 ≤ miDeg β.val
      rw [p.1.property, β.property]
    rw [hzero, zero_add]
    exact sum_M_jet_principal z (d := 11) (by omega) (fun p => v (Sum.inr p)) β c
  have h11 (β : HomMI 11) (c : Fin 3) :
      ((T_mat z)ᵀ.mulVecLin v) (Sum.inl (β, c)) =
      ((∑ m : Fin 4, polyOfHom (fun α : HomMI 10 => v (Sum.inl (α, m))) *
          P_poly (B0_jet z) m c) +
       (∑ m : Fin 4,
          (MvPolynomial.C (C0_jet z m c) * polyOfHom (fun α : HomMI 11 => v (Sum.inr (α, m))) +
            ∑ b : Fin 4,
              MvPolynomial.pderiv b (polyOfHom (fun α : HomMI 11 => v (Sum.inr (α, m)))) *
                P1_poly (B1_jet z) b m c))).coeff (miToFinsupp β.val) := by
    rw [hcoord]
    unfold topRowEmbed topColEmbed
    have hs1 := sum_M_jet_principal z (d := 10) (by omega) (fun p => v (Sum.inl p)) β c
    have hs2 := sum_M_jet_subprincipal z (d := 11) (by omega) (fun p => v (Sum.inr p)) β c
    rw [hs1, hs2, AddMonoidAlgebra.coeff_add, add_apply]
  have hdeg12 (c : Fin 3) :
      IsDeg 12 (∑ m : Fin 4, polyOfHom (fun α : HomMI 11 => v (Sum.inr (α, m))) *
        P_poly (B0_jet z) m c) :=
    isDeg_sum Finset.univ _ fun m _ =>
      isDeg_mul (isDeg_polyOfHom _) (isDeg_P_poly _ m c)
  have hdeg11 (c : Fin 3) :
      IsDeg 11 ((∑ m : Fin 4, polyOfHom (fun α : HomMI 10 => v (Sum.inl (α, m))) *
          P_poly (B0_jet z) m c) +
        (∑ m : Fin 4,
          (MvPolynomial.C (C0_jet z m c) * polyOfHom (fun α : HomMI 11 => v (Sum.inr (α, m))) +
            ∑ b : Fin 4,
              MvPolynomial.pderiv b (polyOfHom (fun α : HomMI 11 => v (Sum.inr (α, m)))) *
                P1_poly (B1_jet z) b m c))) :=
    isDeg_add
      (isDeg_sum Finset.univ _ fun m _ => isDeg_mul (isDeg_polyOfHom _) (isDeg_P_poly _ m c))
      (isDeg_sum Finset.univ _ fun m _ =>
        isDeg_add (isDeg_C_mul _ (isDeg_polyOfHom _))
          (isDeg_sum Finset.univ _ fun b _ =>
            isDeg_mul (isDeg_pderiv b (isDeg_polyOfHom _)) (isDeg_P1_poly _ b m c)))
  rw [LinearMap.mem_ker]
  constructor
  · intro hv
    constructor
    · intro c
      ext γ
      rw [AddMonoidAlgebra.coeff_zero, zero_apply]
      by_cases hg : (∑ i : Fin 4, γ i) = 12
      · let β : HomMI 12 := ⟨fun i => γ i, hg⟩
        have hγ : miToFinsupp β.val = γ := by ext i; rfl
        rw [← hγ, ← h12 β c, hv]; rfl
      · by_contra hne; exact hg (hdeg12 c γ hne)
    · intro c
      ext γ
      rw [AddMonoidAlgebra.coeff_zero, zero_apply]
      by_cases hg : (∑ i : Fin 4, γ i) = 11
      · let β : HomMI 11 := ⟨fun i => γ i, hg⟩
        have hγ : miToFinsupp β.val = γ := by ext i; rfl
        rw [← hγ, ← h11 β c, hv]; rfl
      · by_contra hne; exact hg (hdeg11 c γ hne)
  · rintro ⟨hz12, hz11⟩
    funext col
    rcases col with ⟨β, c⟩ | ⟨β, c⟩
    · change ((T_mat z)ᵀ.mulVecLin v) (Sum.inl (β, c)) = 0
      rw [h11 β c, hz11 c]; simp
    · change ((T_mat z)ᵀ.mulVecLin v) (Sum.inr (β, c)) = 0
      rw [h12 β c, hz12 c]; simp

/-- **Top-two-layer kernel lower bound**:
whenever `w_vec (P_poly (B0_jet z)) m₀ ≠ 0`, `finrank (ker (T_mat z)ᵀ) ≥ 120 + rank (I8_mat (B0_jet z))`,
and when `rank (I8_mat (B0_jet z)) ≥ 119`, `finrank (ker (T_mat z)) ≥ 96`. -/
theorem finrank_ker_T_mat_ge (z : Tower 4 14 (R 11))
    {m₀ : Fin 4} (hw0 : w_vec (P_poly (B0_jet z)) m₀ ≠ 0)
    (hI8 : 119 ≤ (I8_mat (B0_jet z)).rank) :
    96 ≤ Module.finrank ℝ (LinearMap.ker (T_mat z).mulVecLin) := by
  let P := P_poly (B0_jet z)
  let P1 := P1_poly (B1_jet z)
  let w := w_vec P
  let A := A_cof P
  have hw_deg (m : Fin 4) : IsDeg 3 (w m) := isDeg_w_vec (isDeg_P_poly _) m
  have hA_deg (k : Fin 4) (c : Fin 3) (m : Fin 4) : IsDeg 2 (A k c m) :=
    isDeg_A_cof (isDeg_P_poly _) k c m
  -- Projection `π₁₁ : ker (T_mat z)ᵀ →ₗ[ℝ] (HomMI 11 × Fin 4 → ℝ)`
  let π₁₁ : LinearMap.ker (T_mat z)ᵀ.mulVecLin →ₗ[ℝ] (HomMI 11 × Fin 4 → ℝ) :=
    { toFun := fun v p => v.val (Sum.inr p)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- Family 1: `φ₁ : (HomMI 7 → ℝ) →ₗ[ℝ] LinearMap.ker (T_mat z)ᵀ.mulVecLin`
  let φ₁_raw : (HomMI 7 → ℝ) →ₗ[ℝ] (TopRow → ℝ) :=
    { toFun := fun g r => match r with
        | Sum.inl (α, m) => (polyOfHom g * w m).coeff (miToFinsupp α.val)
        | Sum.inr _ => 0
      map_add' := fun g₁ g₂ => by
        funext r; rcases r with ⟨α, m⟩ | ⟨α, m⟩
        · have hpoly : polyOfHom (g₁ + g₂) = polyOfHom g₁ + polyOfHom g₂ := by
            unfold polyOfHom
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun β _ => map_add (MvPolynomial.monomial _) _ _
          simp only [hpoly, add_mul]
          rw [AddMonoidAlgebra.coeff_add, add_apply]; rfl
        · simp
      map_smul' := fun t g => by
        funext r; rcases r with ⟨α, m⟩ | ⟨α, m⟩
        · have hpoly : polyOfHom (t • g) = t • polyOfHom g := by
            unfold polyOfHom
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun β _ => by
              rw [Pi.smul_apply, MvPolynomial.smul_monomial]
          simp only [hpoly, smul_mul_assoc, RingHom.id_apply]
          rw [AddMonoidAlgebra.coeff_smul, smul_apply]; rfl
        · simp }
  have hφ₁_mem (g : HomMI 7 → ℝ) : φ₁_raw g ∈ LinearMap.ker (T_mat z)ᵀ.mulVecLin := by
    rw [mem_ker_T_mat_transpose_iff]
    have h11_zero (m : Fin 4) : polyOfHom (fun α : HomMI 11 => φ₁_raw g (Sum.inr (α, m))) = 0 := by
      simp [φ₁_raw, polyOfHom]
    have h10_eq (m : Fin 4) :
        polyOfHom (fun α : HomMI 10 => φ₁_raw g (Sum.inl (α, m))) = polyOfHom g * w m :=
      polyOfHom_homOfPoly (isDeg_mul (isDeg_polyOfHom g) (hw_deg m))
    constructor
    · intro c; simp [h11_zero]
    · intro c
      simp only [h11_zero, h10_eq, mul_zero, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
      have hfac : (∑ m : Fin 4, polyOfHom g * w m * P m c) =
          polyOfHom g * ∑ m : Fin 4, w m * P m c := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      rw [hfac, w_vec_dot_P P c, mul_zero]
  let φ₁ : (HomMI 7 → ℝ) →ₗ[ℝ] LinearMap.ker π₁₁ :=
    { toFun := fun g => ⟨⟨φ₁_raw g, hφ₁_mem g⟩, by
        rw [LinearMap.mem_ker]; funext p; rfl⟩
      map_add' := fun g₁ g₂ => by apply Subtype.ext; apply Subtype.ext; exact φ₁_raw.map_add g₁ g₂
      map_smul' := fun t g => by apply Subtype.ext; apply Subtype.ext; exact φ₁_raw.map_smul t g }
  have hφ₁_inj : Function.Injective φ₁ := by
    intro g₁ g₂ h
    have hraw : φ₁_raw g₁ = φ₁_raw g₂ := congrArg (fun x => x.val.val) h
    have hpoly : polyOfHom g₁ * w m₀ = polyOfHom g₂ * w m₀ := by
      have h1 : polyOfHom (fun α : HomMI 10 => φ₁_raw g₁ (Sum.inl (α, m₀))) = polyOfHom g₁ * w m₀ :=
        polyOfHom_homOfPoly (isDeg_mul (isDeg_polyOfHom g₁) (hw_deg m₀))
      have h2 : polyOfHom (fun α : HomMI 10 => φ₁_raw g₂ (Sum.inl (α, m₀))) = polyOfHom g₂ * w m₀ :=
        polyOfHom_homOfPoly (isDeg_mul (isDeg_polyOfHom g₂) (hw_deg m₀))
      rw [← h1, ← h2, hraw]
    have hsub : (polyOfHom g₁ - polyOfHom g₂) * w m₀ = 0 := by rw [sub_mul, hpoly, sub_self]
    have hg : polyOfHom g₁ = polyOfHom g₂ := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hw0)
    exact polyOfHom_injective hg
  have hker_π₁₁ : 120 ≤ Module.finrank ℝ (LinearMap.ker π₁₁) := by
    have h1 : Module.finrank ℝ (HomMI 7 → ℝ) = 120 := by
      rw [Module.finrank_fintype_fun_eq_card ℝ]; exact card_HomMI_7
    rw [← h1, ← LinearMap.finrank_range_of_inj hφ₁_inj]
    exact Submodule.finrank_le (LinearMap.range φ₁)
  -- Family 2: `mulW ∘ L_I8` lands inside `LinearMap.range π₁₁`
  let L_I8 := (I8_mat (B0_jet z)).mulVecLin
  let mulW : (HomMI 8 → ℝ) →ₗ[ℝ] (HomMI 11 × Fin 4 → ℝ) :=
    { toFun := fun h p => (polyOfHom h * w p.2).coeff (miToFinsupp p.1.val)
      map_add' := fun h₁ h₂ => by
        funext ⟨α, m⟩
        have hpoly : polyOfHom (h₁ + h₂) = polyOfHom h₁ + polyOfHom h₂ := by
          unfold polyOfHom
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun β _ => map_add (MvPolynomial.monomial _) _ _
        simp only [hpoly, add_mul]
        rw [AddMonoidAlgebra.coeff_add, add_apply]; rfl
      map_smul' := fun t h => by
        funext ⟨α, m⟩
        have hpoly : polyOfHom (t • h) = t • polyOfHom h := by
          unfold polyOfHom
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun β _ => by
            rw [Pi.smul_apply, MvPolynomial.smul_monomial]
        simp only [hpoly, smul_mul_assoc, RingHom.id_apply]
        rw [AddMonoidAlgebra.coeff_smul, smul_apply]; rfl }
  have hmulW_inj : Function.Injective mulW := by
    intro h₁ h₂ heq
    have hpoly : polyOfHom h₁ * w m₀ = polyOfHom h₂ * w m₀ := by
      have p1 : polyOfHom (fun α : HomMI 11 => mulW h₁ (α, m₀)) = polyOfHom h₁ * w m₀ :=
        polyOfHom_homOfPoly (isDeg_mul (isDeg_polyOfHom h₁) (hw_deg m₀))
      have p2 : polyOfHom (fun α : HomMI 11 => mulW h₂ (α, m₀)) = polyOfHom h₂ * w m₀ :=
        polyOfHom_homOfPoly (isDeg_mul (isDeg_polyOfHom h₂) (hw_deg m₀))
      rw [← p1, ← p2, heq]
    have hsub : (polyOfHom h₁ - polyOfHom h₂) * w m₀ = 0 := by rw [sub_mul, hpoly, sub_self]
    exact polyOfHom_injective (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hw0))
  have hrange_le : LinearMap.range (mulW.comp L_I8) ≤ LinearMap.range π₁₁ := by
    rintro y ⟨g, rfl⟩
    let G : Fin 4 → MvPolynomial (Fin 4) ℝ := fun k => polyOfHom (fun α : HomMI 5 => g (k, α))
    let H : MvPolynomial (Fin 4) ℝ := ∑ k : Fin 4, G k * w k
    have hG_deg (k : Fin 4) : IsDeg 5 (G k) := isDeg_polyOfHom _
    have hH_deg : IsDeg 8 H := isDeg_sum Finset.univ _ fun k _ => isDeg_mul (hG_deg k) (hw_deg k)
    have hL_I8_eq : polyOfHom (L_I8 g) = H := by
      rw [← polyOfHom_homOfPoly hH_deg]
      congr 1
      funext α
      change (∑ p : Fin 4 × HomMI 5, I8_mat (B0_jet z) α p * g p) = H.coeff (miToFinsupp α.val)
      rw [Fintype.sum_prod_type]
      simp only [H, G, polyOfHom, Finset.sum_mul, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun β _ => ?_
      have hsm : MvPolynomial.monomial (miToFinsupp β.val) (g (k, β)) * w k =
          g (k, β) • (MvPolynomial.monomial (miToFinsupp β.val) (1 : ℝ) * w k) := by
        rw [← smul_mul_assoc, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hsm, AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul, mul_comm]
      rfl
    let rA : Fin 4 → Fin 3 → MvPolynomial (Fin 4) ℝ := fun m c =>
      MvPolynomial.C (C0_jet z m c) * H + ∑ b : Fin 4, MvPolynomial.pderiv b H * P1 b m c
    let rB : Fin 4 → Fin 3 → MvPolynomial (Fin 4) ℝ := fun k c =>
      ∑ b : Fin 4, ∑ m : Fin 4, G k * MvPolynomial.pderiv b (w m) * P1 b m c
    let p10 : Fin 4 → MvPolynomial (Fin 4) ℝ := fun m' =>
      -(∑ m : Fin 4, ∑ c : Fin 3, rA m c * A m c m') -
       (∑ k : Fin 4, ∑ c : Fin 3, rB k c * A k c m')
    have hrA_deg (m : Fin 4) (c : Fin 3) : IsDeg 8 (rA m c) :=
      isDeg_add (isDeg_C_mul _ hH_deg)
        (isDeg_sum Finset.univ _ fun b _ => isDeg_mul (isDeg_pderiv b hH_deg) (isDeg_P1_poly _ b m c))
    have hrB_deg (k : Fin 4) (c : Fin 3) : IsDeg 8 (rB k c) :=
      isDeg_sum Finset.univ _ fun b _ => isDeg_sum Finset.univ _ fun m _ =>
        isDeg_mul (isDeg_mul (hG_deg k) (isDeg_pderiv b (hw_deg m))) (isDeg_P1_poly _ b m c)
    have hp10_deg (m' : Fin 4) : IsDeg 10 (p10 m') :=
      isDeg_sub
        (isDeg_neg (isDeg_sum Finset.univ _ fun m _ => isDeg_sum Finset.univ _ fun c _ =>
          isDeg_mul (hrA_deg m c) (hA_deg m c m')))
        (isDeg_sum Finset.univ _ fun k _ => isDeg_sum Finset.univ _ fun c _ =>
          isDeg_mul (hrB_deg k c) (hA_deg k c m'))
    let v : TopRow → ℝ := fun r => match r with
      | Sum.inl (α, m) => (p10 m).coeff (miToFinsupp α.val)
      | Sum.inr p => (mulW (L_I8 g)) p
    have hv_mem : v ∈ LinearMap.ker (T_mat z)ᵀ.mulVecLin := by
      rw [mem_ker_T_mat_transpose_iff]
      have h10_eq (m : Fin 4) : polyOfHom (fun α : HomMI 10 => v (Sum.inl (α, m))) = p10 m :=
        polyOfHom_homOfPoly (hp10_deg m)
      have h11_eq (m : Fin 4) : polyOfHom (fun α : HomMI 11 => v (Sum.inr (α, m))) = H * w m := by
        rw [← hL_I8_eq]
        exact polyOfHom_homOfPoly (isDeg_mul (isDeg_polyOfHom _) (hw_deg m))
      constructor
      · intro c
        simp_rw [h11_eq]
        have hfac : (∑ m : Fin 4, H * w m * P m c) = H * ∑ m : Fin 4, w m * P m c := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
        rw [hfac, w_vec_dot_P P c, mul_zero]
      · intro c₀
        simp_rw [h10_eq, h11_eq]
        have hsum_p10 :
            (∑ m' : Fin 4, p10 m' * P m' c₀) =
            -(∑ m : Fin 4, w m * rA m c₀) - (∑ k : Fin 4, w k * rB k c₀) := by
          have hA_col (idx : Fin 4) (c : Fin 3) :
              (∑ m' : Fin 4, A idx c m' * P m' c₀) = if c = c₀ then w idx else 0 := by
            have h := congrFun (congrFun (A_cof_mul_P P idx) c) c₀
            simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, A, w] using h
          have h1 (r : Fin 4 → Fin 3 → MvPolynomial (Fin 4) ℝ) :
              (∑ m' : Fin 4, (∑ idx : Fin 4, ∑ c : Fin 3, r idx c * A idx c m') * P m' c₀) =
              ∑ idx : Fin 4, w idx * r idx c₀ := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun idx _ => ?_
            rw [Finset.sum_comm]
            have hinner (c : Fin 3) :
                (∑ m' : Fin 4, r idx c * A idx c m' * P m' c₀) =
                r idx c * if c = c₀ then w idx else 0 := by
              rw [← hA_col idx c, Finset.mul_sum]
              refine Finset.sum_congr rfl fun m' _ => by ring
            simp_rw [hinner]
            rw [Finset.sum_eq_single c₀]
            · simp [mul_comm]
            · intro c _ hne; simp [hne]
            · intro h; exact (h (Finset.mem_univ _)).elim
          have hsplit : (∑ m' : Fin 4, p10 m' * P m' c₀) =
              -(∑ m' : Fin 4, (∑ m : Fin 4, ∑ c : Fin 3, rA m c * A m c m') * P m' c₀) -
              (∑ m' : Fin 4, (∑ k : Fin 4, ∑ c : Fin 3, rB k c * A k c m') * P m' c₀) := by
            simp only [p10, sub_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
          rw [hsplit, h1 rA, h1 rB]
        have hsum_Q :
            (∑ m : Fin 4,
              (MvPolynomial.C (C0_jet z m c₀) * (H * w m) +
                ∑ b : Fin 4, MvPolynomial.pderiv b (H * w m) * P1 b m c₀)) =
            (∑ m : Fin 4, w m * rA m c₀) + (∑ k : Fin 4, w k * rB k c₀) := by
          have hleib (m b : Fin 4) :
              MvPolynomial.pderiv b (H * w m) * P1 b m c₀ =
              w m * (MvPolynomial.pderiv b H * P1 b m c₀) +
              ∑ k : Fin 4, w k * (G k * MvPolynomial.pderiv b (w m) * P1 b m c₀) := by
            rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_mul, add_comm]
            congr 1
            · ring
            · simp only [H, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => by ring
          simp_rw [hleib]
          have hrearr :
              (∑ m : Fin 4, (MvPolynomial.C (C0_jet z m c₀) * (H * w m) +
                ∑ b : Fin 4, (w m * (MvPolynomial.pderiv b H * P1 b m c₀) +
                 ∑ k : Fin 4, w k * (G k * MvPolynomial.pderiv b (w m) * P1 b m c₀)))) =
              (∑ m : Fin 4, (MvPolynomial.C (C0_jet z m c₀) * (H * w m) +
                ∑ b : Fin 4, w m * (MvPolynomial.pderiv b H * P1 b m c₀))) +
              (∑ m : Fin 4, ∑ b : Fin 4, ∑ k : Fin 4,
                w k * (G k * MvPolynomial.pderiv b (w m) * P1 b m c₀)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.sum_add_distrib]
            ring
          rw [hrearr]
          congr 1
          · refine Finset.sum_congr rfl fun m _ => ?_
            simp only [rA, mul_add, Finset.mul_sum]
            congr 1; ring
          · calc (∑ m : Fin 4, ∑ b : Fin 4, ∑ k : Fin 4,
                  w k * (G k * MvPolynomial.pderiv b (w m) * P1 b m c₀))
                = ∑ b : Fin 4, ∑ m : Fin 4, ∑ k : Fin 4,
                  w k * (G k * MvPolynomial.pderiv b (w m) * P1 b m c₀) := Finset.sum_comm
              _ = ∑ b : Fin 4, ∑ k : Fin 4, ∑ m : Fin 4,
                  w k * (G k * MvPolynomial.pderiv b (w m) * P1 b m c₀) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ k : Fin 4, ∑ b : Fin 4, ∑ m : Fin 4,
                  w k * (G k * MvPolynomial.pderiv b (w m) * P1 b m c₀) := Finset.sum_comm
              _ = ∑ k : Fin 4, w k * rB k c₀ := by
                  refine Finset.sum_congr rfl fun k _ => ?_
                  simp only [rB, Finset.mul_sum]
        rw [hsum_p10, hsum_Q]
        ring
    exact ⟨⟨v, hv_mem⟩, rfl⟩
  have hrange_π₁₁ : (I8_mat (B0_jet z)).rank ≤ Module.finrank ℝ (LinearMap.range π₁₁) := by
    have hcomp : Module.finrank ℝ (LinearMap.range (mulW.comp L_I8)) = (I8_mat (B0_jet z)).rank := by
      rw [LinearMap.range_comp, (Submodule.equivMapOfInjective mulW hmulW_inj _).finrank_eq.symm]
      exact Matrix.finrank_range_mulVecLin (I8_mat (B0_jet z))
    rw [← hcomp]
    exact Submodule.finrank_mono hrange_le
  -- Rank-nullity on `π₁₁`: `finrank (ker (T_mat z)ᵀ) ≥ 120 + 119 = 239`
  have hkerT_trans : 239 ≤ Module.finrank ℝ (LinearMap.ker (T_mat z)ᵀ.mulVecLin) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker π₁₁
    omega
  -- Rank-nullity on `(T_mat z)ᵀ` and `T_mat z`:
  have hrn_trans := LinearMap.finrank_range_add_finrank_ker (T_mat z)ᵀ.mulVecLin
  have hrn_T := LinearMap.finrank_range_add_finrank_ker (T_mat z).mulVecLin
  have hcard_row : Module.finrank ℝ (TopRow → ℝ) = 2600 := by
    rw [Module.finrank_fintype_fun_eq_card ℝ]; exact card_TopRow
  have hcard_col : Module.finrank ℝ (TopCol → ℝ) = 2457 := by
    rw [Module.finrank_fintype_fun_eq_card ℝ]; exact card_TopCol
  have hrank_eq : Module.finrank ℝ (LinearMap.range (T_mat z)ᵀ.mulVecLin) =
      Module.finrank ℝ (LinearMap.range (T_mat z).mulVecLin) := by
    rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin]
    exact Matrix.rank_transpose (T_mat z)
  omega

end TopTwoLayers

/-! ### 4. Smooth Row-Combination Theorem on Open Jet Neighborhoods -/

section SmoothRowCombination

/-- Injective zero-extension embedding `(TopCol → ℝ) →ₗ[ℝ] (ColIdx → ℝ)`. -/
def embedTopCol : (TopCol → ℝ) →ₗ[ℝ] (ColIdx → ℝ) where
  toFun := fun u col =>
    if h11 : miDeg col.1.val = 11 then u (Sum.inl (⟨col.1.val, h11⟩, col.2))
    else if h12 : miDeg col.1.val = 12 then u (Sum.inr (⟨col.1.val, h12⟩, col.2))
    else 0
  map_add' := fun u v => by
    funext col; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' := fun t u => by
    funext col; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

lemma embedTopCol_apply_topColEmbed (u : TopCol → ℝ) (c : TopCol) :
    embedTopCol u (topColEmbed c) = u c := by
  rcases c with ⟨⟨β, h11⟩, c⟩ | ⟨⟨β, h12⟩, c⟩
  · simp [embedTopCol, topColEmbed, h11]
  · simp [embedTopCol, topColEmbed, h12]

lemma embedTopCol_apply_zeroLeMI (u : TopCol → ℝ) (c : Fin 3) :
    embedTopCol u (zeroLeMI 12, c) = 0 := by
  simp [embedTopCol, zeroLeMI, miDeg_zero]

lemma embedTopCol_injective : Function.Injective embedTopCol := by
  intro u v h
  funext c
  have := congrFun h (topColEmbed c)
  simpa [embedTopCol_apply_topColEmbed] using this

private lemma sum_embed_eq {α β : Type*} [Fintype α] [Fintype β]
    (e : α → β) (he : Function.Injective e) (f : β → ℝ)
    (hzero : ∀ b : β, (∀ a : α, e a ≠ b) → f b = 0) :
    (∑ b : β, f b) = ∑ a : α, f (e a) := by
  classical
  rw [← Finset.sum_subset (s₁ := Finset.univ.image e) (Finset.subset_univ _)]
  · rw [Finset.sum_image (fun a _ b _ h => he h)]
  · intro b _ hnot
    exact hzero b fun a ha => hnot (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)

private lemma sum_mul_ite_eq {β : Type*} [Fintype β] [DecidableEq β]
    (f : β → ℝ) (b₀ : β) (c : ℝ) :
    (∑ b : β, if b = b₀ then f b * c else 0) = f b₀ * c := by
  rw [Finset.sum_eq_single b₀]
  · simp
  · intro b _ hne; simp [hne]
  · intro h; exact (h (Finset.mem_univ b₀)).elim

lemma embedTopCol_mem_ker_M_jet (z : Tower 4 14 (R 11)) {u : TopCol → ℝ}
    (hu : u ∈ LinearMap.ker (T_mat z).mulVecLin) :
    embedTopCol u ∈ LinearMap.ker (M_jet z).mulVecLin := by
  rw [LinearMap.mem_ker] at hu ⊢
  funext ⟨⟨α, hα⟩, m⟩
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply]
  have hsum_top :
      (∑ col : ColIdx, M_jet z (⟨α, hα⟩, m) col * embedTopCol u col) =
      ∑ tc : TopCol, M_jet z (⟨α, hα⟩, m) (topColEmbed tc) * u tc := by
    rw [sum_embed_eq topColEmbed topColEmbed_injective
      (fun col => M_jet z (⟨α, hα⟩, m) col * embedTopCol u col)]
    · refine Finset.sum_congr rfl fun tc _ => ?_
      rw [embedTopCol_apply_topColEmbed]
    · intro col hnot
      have hne11 : miDeg col.1.val ≠ 11 := fun h11 =>
        hnot (Sum.inl (⟨col.1.val, h11⟩, col.2)) rfl
      have hne12 : miDeg col.1.val ≠ 12 := fun h12 =>
        hnot (Sum.inr (⟨col.1.val, h12⟩, col.2)) rfl
      simp [embedTopCol, hne11, hne12]
  rw [hsum_top]
  by_cases h10 : miDeg α = 10
  · have h := congrFun hu (Sum.inl (⟨α, h10⟩, m))
    simpa [T_mat, topRowEmbed, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using h
  · by_cases h11 : miDeg α = 11
    · have h := congrFun hu (Sum.inr (⟨α, h11⟩, m))
      simpa [T_mat, topRowEmbed, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using h
    · refine Finset.sum_eq_zero fun tc _ => ?_
      rw [M_jet_eq_zero_of_deg_gt, zero_mul]
      rcases tc with ⟨⟨β, hβ⟩, c⟩ | ⟨⟨β, hβ⟩, c⟩
      · change miDeg α + 2 ≤ miDeg β; omega
      · change miDeg α + 2 ≤ miDeg β; omega

/-- Helper: if a `k × k` submatrix of `M : Matrix m n ℝ` has nonzero determinant, then
`k ≤ M.rank`. -/
lemma rank_ge_of_submatrix_det_ne_zero {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) {k : ℕ} (I : Fin k → m) (J : Fin k → n)
    (hdet : (M.submatrix I J).det ≠ 0) : k ≤ M.rank := by
  classical
  have hunit : IsUnit (M.submatrix I J).det := isUnit_iff_ne_zero.mpr hdet
  have hrk_sub : (M.submatrix I J).rank = k := by
    have hsurj : Function.Surjective (M.submatrix I J).mulVecLin := by
      intro v
      refine ⟨(M.submatrix I J)⁻¹ *ᵥ v, ?_⟩
      change (M.submatrix I J) *ᵥ ((M.submatrix I J)⁻¹ *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    rw [← Matrix.finrank_range_mulVecLin, LinearMap.range_eq_top.mpr hsurj, finrank_top,
      Module.finrank_fintype_fun_eq_card ℝ, Fintype.card_fin]
  have hle1 : (M.submatrix I J).rank ≤ (M.submatrix I id).rank := by
    rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin]
    refine Submodule.finrank_mono ?_
    rintro y ⟨v, rfl⟩
    refine ⟨fun col => ∑ j : Fin k, if J j = col then v j else 0, ?_⟩
    funext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
    calc (∑ col : n, M (I i) col * ∑ j : Fin k, if J j = col then v j else 0)
        = ∑ col : n, ∑ j : Fin k, if J j = col then M (I i) col * v j else 0 := by
          refine Finset.sum_congr rfl fun col _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      _ = ∑ j : Fin k, ∑ col : n, if J j = col then M (I i) col * v j else 0 := Finset.sum_comm
      _ = ∑ j : Fin k, M (I i) (J j) * v j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single (J j)]
          · simp
          · intro col _ hne; simp [Ne.symm hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
  have hle2 : (M.submatrix I id).rank ≤ M.rank := by
    have hker : LinearMap.ker M.mulVecLin ≤ LinearMap.ker (M.submatrix I id).mulVecLin := by
      intro v hv
      rw [LinearMap.mem_ker] at hv ⊢
      funext i
      exact congrFun hv (I i)
    have hrn1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    have hrn2 := LinearMap.finrank_range_add_finrank_ker (M.submatrix I id).mulVecLin
    have hmono := Submodule.finrank_mono hker
    rw [Matrix.finrank_range_mulVecLin] at hrn1 hrn2
    omega
  omega

/-- Open jet domain `U_good` combining `U_upper` and invertibility of a `5364 × 5364` submatrix
`(I, J)` of `M_jet`. -/
def U_good (m₀ : Fin 4) (γ₀ : MI 4)
    (I8 : Fin 119 → HomMI 8) (J8 : Fin 119 → Fin 4 × HomMI 5)
    (I : Fin 5364 → RowIdx) (J : Fin 5364 → ColIdx) : Set (Tower 4 14 (R 11)) :=
  {z ∈ U_upper m₀ γ₀ I8 J8 | ((M_jet z).submatrix I J).det ≠ 0}

theorem isOpen_U_good (m₀ : Fin 4) (γ₀ : MI 4)
    (I8 : Fin 119 → HomMI 8) (J8 : Fin 119 → Fin 4 × HomMI 5)
    (I : Fin 5364 → RowIdx) (J : Fin 5364 → ColIdx) :
    IsOpen (U_good m₀ γ₀ I8 J8 I J) := by
  have hdet : ContDiffOn ℝ ∞ (fun z => ((M_jet z).submatrix I J).det) (U_upper m₀ γ₀ I8 J8) :=
    (contDiffOn_matrix_det (fun i j => contDiffOn_M_jet (I i) (J j))).mono fun _ hz => hz.1
  exact hdet.continuousOn.isOpen_inter_preimage (isOpen_U_upper m₀ γ₀ I8 J8) isOpen_compl_singleton

/-- Explicit smooth row-combination coefficients `u_c(z) : Fin 5364 → ℝ` isolating the degree-0
column `(zeroLeMI 12, c)` of `M_jet z`. -/
def rowCoefGood (I : Fin 5364 → RowIdx) (J : Fin 5364 → ColIdx)
    (c : Fin 3) (z : Tower 4 14 (R 11)) (i : Fin 5364) : ℝ :=
  ∑ k : Fin 5364, (if J k = (zeroLeMI 12, c) then (1 : ℝ) else 0) *
    (((M_jet z).submatrix I J)⁻¹) k i

theorem contDiffOn_rowCoefGood (m₀ : Fin 4) (γ₀ : MI 4)
    (I8 : Fin 119 → HomMI 8) (J8 : Fin 119 → Fin 4 × HomMI 5)
    (I : Fin 5364 → RowIdx) (J : Fin 5364 → ColIdx)
    (c : Fin 3) (i : Fin 5364) :
    ContDiffOn ℝ ∞ (fun z => rowCoefGood I J c z i) (U_good m₀ γ₀ I8 J8 I J) := by
  unfold rowCoefGood
  refine ContDiffOn.sum fun k _ => contDiffOn_const.mul ?_
  have hinv := contDiffOn_matrix_inv (U := U0_14) (fun a b => contDiffOn_M_jet (I a) (J b)) k i
  exact hinv.mono fun z hz => ⟨hz.1.1, hz.2⟩

/-- **Smooth Row-Combination Theorem**:
For EVERY `z ∈ U_good m₀ γ₀ I8 J8 I J`, EVERY free slot `c : Fin 3`, and EVERY column
`col : ColIdx` (all 5460 columns!), the explicit smooth combination `rowCoefGood I J c z`
isolates the degree-0 column `(zeroLeMI 12, c)`:
  `∑ i : Fin 5364, rowCoefGood I J c z i * M_jet z (I i) col = if col = (zeroLeMI 12, c) then 1 else 0`. -/
theorem rowCoefGood_spec {m₀ : Fin 4} {γ₀ : MI 4}
    {I8 : Fin 119 → HomMI 8} {J8 : Fin 119 → Fin 4 × HomMI 5}
    {I : Fin 5364 → RowIdx} {J : Fin 5364 → ColIdx}
    {z : Tower 4 14 (R 11)} (hz : z ∈ U_good m₀ γ₀ I8 J8 I J)
    (c : Fin 3) (col : ColIdx) :
    (∑ i : Fin 5364, rowCoefGood I J c z i * M_jet z (I i) col) =
      if col = (zeroLeMI 12, c) then 1 else 0 := by
  -- Step 1: `finrank (ker (T_mat z)) ≥ 96` from `z ∈ U_upper`
  have hw_ne : w_vec (P_poly (B0_jet z)) m₀ ≠ 0 := by
    intro h0
    apply hz.1.2.1
    rw [h0, AddMonoidAlgebra.coeff_zero, zero_apply]
  have hI8_rk : 119 ≤ (I8_mat (B0_jet z)).rank :=
    rank_ge_of_submatrix_det_ne_zero (I8_mat (B0_jet z)) I8 J8 hz.1.2.2
  have hkerT : 96 ≤ Module.finrank ℝ (LinearMap.ker (T_mat z).mulVecLin) :=
    finrank_ker_T_mat_ge z hw_ne hI8_rk
  -- Step 2: `embedTopCol (ker (T_mat z)) ≤ ker (M_jet z) ≤ ker ((M_jet z).submatrix I id)`
  let K_top : Submodule ℝ (ColIdx → ℝ) := (LinearMap.ker (T_mat z).mulVecLin).map embedTopCol
  have hK_le_M : K_top ≤ LinearMap.ker (M_jet z).mulVecLin := by
    rintro _ ⟨u, hu, rfl⟩
    exact embedTopCol_mem_ker_M_jet z hu
  have hM_le_I : LinearMap.ker (M_jet z).mulVecLin ≤
      LinearMap.ker ((M_jet z).submatrix I id).mulVecLin := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    funext i
    exact congrFun hv (I i)
  -- Step 3: `finrank K_top ≥ 96` and `finrank (ker ((M_jet z).submatrix I id)) ≤ 96`
  have hK_dim : 96 ≤ Module.finrank ℝ K_top := by
    rw [(Submodule.equivMapOfInjective embedTopCol embedTopCol_injective _).finrank_eq.symm]
    exact hkerT
  have hI_rk : 5364 ≤ ((M_jet z).submatrix I id).rank := by
    have hsub := rank_ge_of_submatrix_det_ne_zero ((M_jet z).submatrix I id) id J (by
      simpa [Matrix.submatrix_submatrix] using hz.2)
    exact hsub
  have hI_ker_le : Module.finrank ℝ (LinearMap.ker ((M_jet z).submatrix I id).mulVecLin) ≤ 96 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ((M_jet z).submatrix I id).mulVecLin
    have hcard : Module.finrank ℝ (ColIdx → ℝ) = 5460 := by
      rw [Module.finrank_fintype_fun_eq_card ℝ]; exact card_ColIdx
    rw [Matrix.finrank_range_mulVecLin] at hrn
    omega
  have hK_eq_I : K_top = LinearMap.ker ((M_jet z).submatrix I id).mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq (le_trans hK_le_M hM_le_I) ?_
    have hmono := Submodule.finrank_mono (le_trans hK_le_M hM_le_I)
    omega
  -- Step 4: Construct `v_col ∈ ker ((M_jet z).submatrix I id)` using `S(z)⁻¹`
  let S := (M_jet z).submatrix I J
  have hS_unit : IsUnit S.det := isUnit_iff_ne_zero.mpr hz.2
  let rhs : Fin 5364 → ℝ := fun i => M_jet z (I i) col
  let a : Fin 5364 → ℝ := S⁻¹ *ᵥ rhs
  let v_col : ColIdx → ℝ :=
    Pi.single col (1 : ℝ) - ∑ k : Fin 5364, a k • Pi.single (J k) (1 : ℝ)
  have hv_mem : v_col ∈ LinearMap.ker ((M_jet z).submatrix I id).mulVecLin := by
    rw [LinearMap.mem_ker]
    funext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
      id_eq, Pi.zero_apply]
    have hv_apply (col' : ColIdx) :
        v_col col' = (if col' = col then (1 : ℝ) else 0) -
          ∑ k : Fin 5364, if col' = J k then a k else 0 := by
      simp only [v_col, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, mul_ite, mul_one, mul_zero]
    simp_rw [hv_apply, mul_sub, Finset.sum_sub_distrib]
    have h1 : (∑ col' : ColIdx, M_jet z (I i) col' * if col' = col then (1 : ℝ) else 0) = rhs i := by
      have hrew : (∑ col' : ColIdx, M_jet z (I i) col' * if col' = col then (1 : ℝ) else 0) =
          ∑ col' : ColIdx, if col' = col then M_jet z (I i) col' * 1 else 0 :=
        Finset.sum_congr rfl fun col' _ => by split_ifs <;> ring
      rw [hrew, sum_mul_ite_eq (fun col' => M_jet z (I i) col') col 1, mul_one]
    have h2 : (∑ col' : ColIdx, M_jet z (I i) col' * ∑ k : Fin 5364, if col' = J k then a k else 0) =
        (S *ᵥ a) i := by
      calc (∑ col' : ColIdx, M_jet z (I i) col' * ∑ k : Fin 5364, if col' = J k then a k else 0)
          = ∑ col' : ColIdx, ∑ k : Fin 5364, if col' = J k then M_jet z (I i) col' * a k else 0 := by
            refine Finset.sum_congr rfl fun col' _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
        _ = ∑ k : Fin 5364, ∑ col' : ColIdx, if col' = J k then M_jet z (I i) col' * a k else 0 :=
            Finset.sum_comm
        _ = ∑ k : Fin 5364, M_jet z (I i) (J k) * a k :=
            Finset.sum_congr rfl fun k _ =>
              sum_mul_ite_eq (fun col' => M_jet z (I i) col') (J k) (a k)
        _ = (S *ᵥ a) i := rfl
    have hSa : (S *ᵥ a) i = rhs i := by
      change (S *ᵥ (S⁻¹ *ᵥ rhs)) i = rhs i
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hS_unit, Matrix.one_mulVec]
    rw [h1, h2, hSa, sub_self]
  -- Step 5: `v_col ∈ K_top`, hence `v_col (zeroLeMI 12, c) = 0`!
  rw [← hK_eq_I] at hv_mem
  rcases hv_mem with ⟨u, _, hu_eq⟩
  have hv0 : v_col (zeroLeMI 12, c) = 0 := by
    rw [← hu_eq]; exact embedTopCol_apply_zeroLeMI u c
  have hv0_exp :
      (if col = (zeroLeMI 12, c) then (1 : ℝ) else 0) =
      ∑ k : Fin 5364, (if J k = (zeroLeMI 12, c) then (1 : ℝ) else 0) * a k := by
    have h := sub_eq_zero.mp hv0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at h
    have h1 : (if (zeroLeMI 12, c) = col then (1 : ℝ) else 0) =
        if col = (zeroLeMI 12, c) then (1 : ℝ) else 0 := by
      by_cases he : col = (zeroLeMI 12, c) <;> simp [he, Ne.symm]
    rw [← h1, h]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : J k = (zeroLeMI 12, c) <;> simp [hk, Ne.symm]
  rw [hv0_exp]
  unfold rowCoefGood
  simp only [a, Matrix.mulVec, dotProduct, S, rhs]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

end SmoothRowCombination

end Gromov.LocalDecomp.SpacetimeGerm
end
