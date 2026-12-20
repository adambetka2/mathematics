module

public import gromov.local_decomp.spacetime_germ.jet_diff
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
Non-flat open-neighborhood reduction of the 11 formal adjoint equations `∂ᵢ(Eⁱʲ ∂ⱼ X) = 0`
to the `5460 × 5460` reduced tangential jet matrix `M_jet`, together with its exact algebraic
specialization over `ℤ[1/6]` at `z₀ = jet 14 mapStep7 0`:

1. Symmetric 4×4 slot indexing `Fin 10 ≃ SymSlot 4`, multiplicities `slotMult`, and
   multi-index index types `HomMI d`, `LeMI d`, `RowIdx` (`|RowIdx| = 5460`), `ColIdx` (`|ColIdx| = 5460`).
2. Smoothness of matrix determinants, adjugates, and inverses on `{det ≠ 0}`.
3. Smooth jet-space reduction `G_jet`, `Γ_jet`, `II_jet`, `A_jet`, `F_jet`, `B_jet`, `C_jet`,
   and the `5460 × 5460` Taylor jet matrix `M_jet` on the open nondegeneracy domain `U0_14`.
4. Exact `SRow` algebraic reduction over any commutative `ℝ`-algebra `S` with commuting
   derivations (`T_tilde`, `N_row`, `N_comb`, `R_row`, `wordDS_R_row_eq`), valid for ALL
   smooth `X` (without flatness).
5. Exact `ℤ[1/6]` (`Z6 = Localization.Away (6 : ℤ)`) specialization at `z₀ = jet 14 mapStep7 0`:
   ring homs `phiReal : Z6 →+* ℝ` (injective) and `phi19 : Z6 →+* ZMod 19`, exact integer
   inverse of `A_0` (`det A_0 = 36864`, scale `144`), recursive coefficients `b_alg`, `c_alg`,
   `M_alg`, and the exact identity `M_jet (jet 14 mapStep7 0) = (M_alg ...).map phiReal`.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix
open Filter Metric Set Topology
open Gromov Gromov.Jets Gromov.Jets.RealChart Gromov.Universal Gromov.Targets Gromov.Nash

namespace Gromov.LocalDecomp.SpacetimeGerm

/-! ### 1. Symmetric Slots `Fin 10`, Multi-Indices, and `5460` Index Types -/

section SlotsAndMI

/-- Canonical ordered pairs `(i, j)` (`i ≤ j`) for the 10 symmetric 4×4 slots:
`0..6` are the 7 pivot slots `(0,0), (0,1), (0,2), (0,3), (1,1), (1,2), (1,3)`,
and `7..9` are the 3 free slots `(2,2), (2,3), (3,3)`. -/
def slotPair : Fin 10 → Fin 4 × Fin 4
  | 0 => (0, 0) | 1 => (0, 1) | 2 => (0, 2) | 3 => (0, 3)
  | 4 => (1, 1) | 5 => (1, 2) | 6 => (1, 3)
  | 7 => (2, 2) | 8 => (2, 3) | 9 => (3, 3)

/-- Symmetric map sending `(i, j) : Fin 4 × Fin 4` to its slot index in `Fin 10`. -/
def symId (i j : Fin 4) : Fin 10 :=
  match i.val, j.val with
  | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 0, 2 => 2 | 2, 0 => 2 | 0, 3 => 3 | 3, 0 => 3
  | 1, 1 => 4 | 1, 2 => 5 | 2, 1 => 5 | 1, 3 => 6 | 3, 1 => 6
  | 2, 2 => 7 | 2, 3 => 8 | 3, 2 => 8
  | _, _ => 9

lemma symId_comm (i j : Fin 4) : symId i j = symId j i := by
  fin_cases i <;> fin_cases j <;> rfl

lemma symId_slotPair (s : Fin 10) : symId (slotPair s).1 (slotPair s).2 = s := by
  fin_cases s <;> rfl

/-- Unordered symmetric slot in `SymSlot 4 = Sym2 (Fin 4)` corresponding to `s : Fin 10`. -/
def slotSym (s : Fin 10) : SymSlot 4 :=
  Sym2.mk (slotPair s).1 (slotPair s).2

lemma slotSym_symId (i j : Fin 4) : slotSym (symId i j) = Sym2.mk i j := by
  fin_cases i <;> fin_cases j <;> simp [slotSym, symId, slotPair, Sym2.eq_swap]

lemma slotSym_injective : Function.Injective slotSym := by
  intro s₁ s₂ h
  have h1 : symId (slotPair s₁).1 (slotPair s₁).2 = symId (slotPair s₂).1 (slotPair s₂).2 := by
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, symId_comm]
  rwa [symId_slotPair, symId_slotPair] at h1

lemma slotSym_surjective : Function.Surjective slotSym := by
  intro t
  refine Sym2.ind (fun i j => ⟨symId i j, slotSym_symId i j⟩) t

/-- Equivalence `Fin 10 ≃ SymSlot 4`. -/
def slotSymEquiv : Fin 10 ≃ SymSlot 4 :=
  Equiv.ofBijective slotSym ⟨slotSym_injective, slotSym_surjective⟩

/-- Natural-number multiplicity of a symmetric 4×4 slot: `1` on the diagonal, `2` off-diagonal. -/
def slotMultNat (s : Fin 10) : ℕ :=
  if (slotPair s).1 = (slotPair s).2 then 1 else 2

/-- Ring-valued multiplicity of a symmetric 4×4 slot. -/
def slotMult {K : Type*} [CommRing K] (s : Fin 10) : K :=
  (slotMultNat s : K)

/-- Summing a symmetric function `f : Fin 4 → Fin 4 → M` over all 16 pairs equals the
multiplicity-weighted sum over the 10 slots `Fin 10`. -/
lemma sum_pair_eq_sum_slot {M : Type*} [AddCommMonoid M] (f : Fin 4 → Fin 4 → M)
    (hf : ∀ i j, f i j = f j i) :
    (∑ i : Fin 4, ∑ j : Fin 4, f i j) =
      ∑ s : Fin 10, slotMultNat s • f (slotPair s).1 (slotPair s).2 := by
  have h4 (g : Fin 4 → M) : (∑ i : Fin 4, g i) = g 0 + g 1 + g 2 + g 3 := by
    rw [Fin.sum_univ_four]
  have h10 (g : Fin 10 → M) :
      (∑ s : Fin 10, g s) =
        g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, add_zero]
    change g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 + (g 7 + (g 8 + g 9)))))))) = _
    abel
  rw [h4]
  simp_rw [h4]
  rw [h10]
  simp only [slotMultNat, slotPair, Fin.isValue, ↓reduceIte, one_smul, two_smul,
    show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide,
    show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 2 by decide,
    show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide]
  rw [hf 1 0, hf 2 0, hf 3 0, hf 2 1, hf 3 1, hf 3 2]
  abel

/-- Total degree of a 4-variable multi-index `α : MI 4`. -/
def miDeg (α : MI 4) : ℕ := ∑ i : Fin 4, α i

lemma miDeg_eq (α : MI 4) : miDeg α = α 0 + α 1 + α 2 + α 3 := by
  unfold miDeg; simp [Fin.sum_univ_four, add_assoc]

lemma miDeg_zero : miDeg (0 : MI 4) = 0 := by simp [miDeg]

lemma miDeg_unitMI (i : Fin 4) : miDeg (unitMI i) = 1 := by
  fin_cases i <;> simp [miDeg_eq, unitMI]

lemma miDeg_add (α β : MI 4) : miDeg (α + β) = miDeg α + miDeg β := by
  simp [miDeg, Finset.sum_add_distrib]

/-- Homogeneous 4-variable multi-indices of exact degree `d`. -/
abbrev HomMI (d : ℕ) := { α : MI 4 // miDeg α = d }

/-- 4-variable multi-indices of total degree `≤ d`. -/
abbrev LeMI (d : ℕ) := { α : MI 4 // miDeg α ≤ d }

instance (d : ℕ) : Fintype (HomMI d) :=
  Fintype.subtype ((miFinset 4 d).filter fun α => miDeg α = d) fun α => by
    rw [Finset.mem_filter, mem_miFinset]
    exact ⟨fun h => h.2, fun h => ⟨le_of_eq h, h⟩⟩

instance (d : ℕ) : Fintype (LeMI d) :=
  Fintype.subtype (miFinset 4 d) fun α => by
    simp [mem_miFinset, miDeg]

/-- Row index of the `5460 × 5460` reduced system: `(α, m)` with `|α| ≤ 11`, `m ∈ Fin 4`. -/
abbrev RowIdx := LeMI 11 × Fin 4

/-- Column index of the `5460 × 5460` reduced system: `(β, c)` with `|β| ≤ 12`, `c ∈ Fin 3`. -/
abbrev ColIdx := LeMI 12 × Fin 3

/-- Canonical zero multi-index in `LeMI d`. -/
def zeroLeMI (d : ℕ) : LeMI d := ⟨0, by simp [miDeg]⟩

/-- Multi-index binomial coefficient `∏ i, (α i).choose (β i)`. -/
def miChoose (α β : MI 4) : ℕ :=
  ∏ i : Fin 4, (α i).choose (β i)

/-- Multi-index falling factorial `∏ i, (α i).descFactorial (γ i)` (`= miChoose α (α - γ) * γ!` when `γ ≤ α`). -/
def miFall (α γ : MI 4) : ℕ :=
  ∏ i : Fin 4, (α i).descFactorial (γ i)

/-- Coordinatewise box `{β | ∀ i, β i ≤ α i}`. -/
def miLeFinset (α : MI 4) : Finset (MI 4) :=
  Fintype.piFinset fun i : Fin 4 => Finset.range (α i + 1)

lemma mem_miLeFinset {α β : MI 4} : β ∈ miLeFinset α ↔ ∀ i : Fin 4, β i ≤ α i := by
  simp only [miLeFinset, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]

lemma sum_miLeFinset {M : Type*} [AddCommMonoid M] (α : MI 4) (F : MI 4 → M) :
    (∑ β ∈ miLeFinset α, F β) =
      ∑ j₃ ∈ Finset.range (α 3 + 1),
        ∑ j₂ ∈ Finset.range (α 2 + 1),
          ∑ j₁ ∈ Finset.range (α 1 + 1),
            ∑ j₀ ∈ Finset.range (α 0 + 1),
              F ![j₀, j₁, j₂, j₃] := by
  have hprod :
      (∑ j₃ ∈ Finset.range (α 3 + 1),
        ∑ j₂ ∈ Finset.range (α 2 + 1),
          ∑ j₁ ∈ Finset.range (α 1 + 1),
            ∑ j₀ ∈ Finset.range (α 0 + 1), F ![j₀, j₁, j₂, j₃]) =
      ∑ p ∈ (Finset.range (α 3 + 1) ×ˢ Finset.range (α 2 + 1)) ×ˢ
            (Finset.range (α 1 + 1) ×ˢ Finset.range (α 0 + 1)),
        F ![p.2.2, p.2.1, p.1.2, p.1.1] := by
    simp only [Finset.sum_product]
  rw [hprod]
  refine Finset.sum_nbij' (fun β => ((β 3, β 2), (β 1, β 0)))
    (fun p => ![p.2.2, p.2.1, p.1.2, p.1.1]) ?_ ?_ ?_ ?_ ?_
  · intro β hβ
    have h := mem_miLeFinset.mp hβ
    simp only [Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨⟨h 3, h 2⟩, ⟨h 1, h 0⟩⟩
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff] at hp
    rw [mem_miLeFinset]
    intro i; fin_cases i <;> simp [hp]
  · intro β _
    funext i; fin_cases i <;> rfl
  · intro p _; rfl
  · intro β _
    congr 1; funext i; fin_cases i <;> rfl

lemma miDeg_le_of_le {α β : MI 4} (h : ∀ i : Fin 4, β i ≤ α i) : miDeg β ≤ miDeg α :=
  Finset.sum_le_sum fun i _ => h i

lemma miDeg_sub_lt {α γ : MI 4} (hle : ∀ i : Fin 4, γ i ≤ α i) (hne : γ ≠ 0) :
    miDeg (α - γ) < miDeg α := by
  have hex : ∃ i : Fin 4, 0 < γ i := by
    by_contra h
    push Not at h
    exact hne (funext fun i => Nat.eq_zero_of_le_zero (h i))
  obtain ⟨i₀, hi₀⟩ := hex
  unfold miDeg
  exact Finset.sum_lt_sum (fun i _ => Nat.sub_le (α i) (γ i))
    ⟨i₀, Finset.mem_univ i₀, Nat.sub_lt (lt_of_lt_of_le hi₀ (hle i₀)) hi₀⟩

lemma miChoose_mul_miFact {α γ : MI 4} (h : ∀ i : Fin 4, γ i ≤ α i) :
    miChoose α (α - γ) * miFact γ = miFall α γ := by
  unfold miChoose miFact miFall
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi := h i
  change (α i).choose (α i - γ i) * (γ i).factorial = (α i).descFactorial (γ i)
  rw [Nat.choose_symm hi, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]

lemma miChoose_symm {α β : MI 4} (h : ∀ i : Fin 4, β i ≤ α i) :
    miChoose α (α - β) = miChoose α β := by
  unfold miChoose
  refine Finset.prod_congr rfl fun i _ => Nat.choose_symm (h i)

lemma miFall_eq_choose_mul_fact {α β : MI 4} (h : ∀ i : Fin 4, β i ≤ α i) :
    miFall α (α - β) = miChoose α β * miFact (α - β) := by
  have hle : ∀ i : Fin 4, (α - β) i ≤ α i := fun i => Nat.sub_le _ _
  have hsub : α - (α - β) = β := funext fun i => Nat.sub_sub_self (h i)
  rw [← miChoose_mul_miFact hle, hsub]

lemma miChoose_self (α : MI 4) : miChoose α α = 1 := by
  simp [miChoose]

lemma miChoose_sub_unitMI {α : MI 4} {b : Fin 4} (hb : 1 ≤ α b) :
    miChoose α (α - unitMI b) = α b := by
  unfold miChoose
  rw [Finset.prod_eq_single b]
  · simp only [Pi.sub_apply, unitMI, ↓reduceIte]
    rw [Nat.choose_symm hb, Nat.choose_one_right]
  · intro i _ hne
    have h0 : unitMI b i = 0 := by simp [unitMI, hne]
    simp only [Pi.sub_apply, h0, Nat.sub_zero, Nat.choose_self]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Conversion from `MI 4 = Fin 4 → ℕ` to `Fin 4 →₀ ℕ` for `MvPolynomial.coeff`. -/
def miToFinsupp (α : MI 4) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm α

@[simp] lemma miToFinsupp_apply (α : MI 4) (i : Fin 4) : miToFinsupp α i = α i := rfl

lemma miToFinsupp_zero : miToFinsupp 0 = 0 := by
  ext i; rfl

lemma miToFinsupp_add (α β : MI 4) : miToFinsupp (α + β) = miToFinsupp α + miToFinsupp β := by
  ext i; rfl

end SlotsAndMI

/-! ### 2. Smoothness of Matrix Determinant, Adjugate, and Inverse -/

section SmoothMatrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma contDiffOn_finset_prod {ι : Type*} (s : Finset ι) {U : Set E}
    (f : ι → E → ℝ) (hf : ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) U) :
    ContDiffOn ℝ ∞ (fun z => ∏ i ∈ s, f i z) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiffOn_const (c := (1 : ℝ))
  | insert a s ha ih =>
    have heq : (fun z => ∏ i ∈ insert a s, f i z) = fun z => f a z * ∏ i ∈ s, f i z := by
      funext z; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma contDiffOn_matrix_det {m : ℕ} {U : Set E} {M : E → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun z => M z i j) U) :
    ContDiffOn ℝ ∞ (fun z => (M z).det) U := by
  have heq : (fun z => (M z).det) =
      fun z => ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin m, M z (σ i) i := by
    funext z
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul ?_
  exact contDiffOn_finset_prod Finset.univ _ fun i _ => hM (σ i) i

lemma contDiffOn_matrix_adjugate {m : ℕ} {U : Set E} {M : E → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun z => M z i j) U) (i j : Fin m) :
    ContDiffOn ℝ ∞ (fun z => (M z).adjugate i j) U := by
  have heq : (fun z => (M z).adjugate i j) =
      fun z => (Matrix.updateRow (M z) j (Pi.single i 1)).det := by
    funext z; exact Matrix.adjugate_apply (M z) i j
  rw [heq]
  refine contDiffOn_matrix_det fun r c => ?_
  by_cases hr : r = j
  · subst hr
    have hrow : (fun z => Matrix.updateRow (M z) r (Pi.single i 1) r c) =
        fun _ => (Pi.single i (1 : ℝ) : Fin m → ℝ) c := by
      funext z; simp [Matrix.updateRow_self]
    rw [hrow]; exact contDiffOn_const
  · have hrow : (fun z => Matrix.updateRow (M z) j (Pi.single i 1) r c) =
        fun z => M z r c := by
      funext z; simp [Matrix.updateRow_ne hr]
    rw [hrow]; exact hM r c

lemma contDiffOn_matrix_inv {m : ℕ} {U : Set E} {M : E → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun z => M z i j) U) (i j : Fin m) :
    ContDiffOn ℝ ∞ (fun z => (M z)⁻¹ i j) (U ∩ {z | (M z).det ≠ 0}) := by
  have heq : (fun z => (M z)⁻¹ i j) = fun z => ((M z).det)⁻¹ * (M z).adjugate i j := by
    funext z
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [heq]
  have hdet : ContDiffOn ℝ ∞ (fun z => (M z).det) (U ∩ {z | (M z).det ≠ 0}) :=
    (contDiffOn_matrix_det hM).mono Set.inter_subset_left
  have hadj : ContDiffOn ℝ ∞ (fun z => (M z).adjugate i j) (U ∩ {z | (M z).det ≠ 0}) :=
    (contDiffOn_matrix_adjugate hM i j).mono Set.inter_subset_left
  exact (hdet.inv fun z hz => hz.2).mul hadj

end SmoothMatrix

/-! ### 3. Smooth Jet-Space Reduction `G_jet`, `Γ_jet`, `B_jet`, `C_jet`, and `M_jet` -/

section JetReduction

/-- First coordinate derivative `∂_i X_r` extracted from a 2-jet `z : Tower 4 2 (R 11)`. -/
def d1Jet (z : Tower 4 2 (R 11)) (i : Fin 4) (r : Fin 11) : ℝ :=
  probe 2 [i] z r

/-- Symmetrized second coordinate derivative `½(∂_i ∂_j X_r + ∂_j ∂_i X_r)` extracted from `z`. -/
def d2Jet (z : Tower 4 2 (R 11)) (i j : Fin 4) (r : Fin 11) : ℝ :=
  (1 / 2 : ℝ) * (probe 2 [i, j] z r + probe 2 [j, i] z r)

lemma d2Jet_symm (z : Tower 4 2 (R 11)) (i j : Fin 4) (r : Fin 11) :
    d2Jet z i j r = d2Jet z j i r := by
  unfold d2Jet; ring

lemma contDiff_d1Jet (i : Fin 4) (r : Fin 11) :
    ContDiff ℝ ∞ (fun z : Tower 4 2 (R 11) => d1Jet z i r) :=
  ((ContinuousLinearMap.proj r : R 11 →L[ℝ] ℝ).comp (probe 2 [i])).contDiff

lemma contDiff_d2Jet (i j : Fin 4) (r : Fin 11) :
    ContDiff ℝ ∞ (fun z : Tower 4 2 (R 11) => d2Jet z i j r) :=
  contDiff_const.mul
    ((((ContinuousLinearMap.proj r : R 11 →L[ℝ] ℝ).comp (probe 2 [i, j])).contDiff).add
     (((ContinuousLinearMap.proj r : R 11 →L[ℝ] ℝ).comp (probe 2 [j, i])).contDiff))

lemma d1Jet_holonomic {X : R 4 → R 11} {x : R 4} (hX : Reg X x) (i : Fin 4) (r : Fin 11) :
    d1Jet (jet 2 X x) i r = wordPD [i] (fun y => X y r) x := by
  unfold d1Jet probe
  have h1 : ([i] : List (Fin 4)).length ≤ 2 := by simp
  rw [dite_eq_left h1]
  change (iteratedFDeriv ℝ 1 X x (axes [i])) r = wordPD [i] (fun y => X y r) x
  have hX' : Reg (fun y => X y r) x :=
    hX.mono fun _ hy => (ContinuousLinearMap.proj r : R 11 →L[ℝ] ℝ).contDiff.contDiffAt.comp _ hy
  rw [wordPD_eq_iteratedFDeriv [i] hX']
  have hproj := (ContinuousLinearMap.proj r : R 11 →L[ℝ] ℝ).iteratedFDeriv_comp_left
    hX.atPt (i := 1) (by simp)
  exact congrArg (fun M => M (axes [i])) hproj.symm

lemma d2Jet_holonomic {X : R 4 → R 11} {x : R 4} (hX : Reg X x) (i j : Fin 4) (r : Fin 11) :
    d2Jet (jet 2 X x) i j r = wordPD [i, j] (fun y => X y r) x := by
  have hpair (a b : Fin 4) : probe 2 [a, b] (jet 2 X x) r = wordPD [a, b] (fun y => X y r) x := by
    unfold probe
    have h2 : ([a, b] : List (Fin 4)).length ≤ 2 := by simp
    rw [dite_eq_left h2]
    change (iteratedFDeriv ℝ 2 X x (axes [a, b])) r = wordPD [a, b] (fun y => X y r) x
    have hX' : Reg (fun y => X y r) x :=
      hX.mono fun _ hy => (ContinuousLinearMap.proj r : R 11 →L[ℝ] ℝ).contDiff.contDiffAt.comp _ hy
    rw [wordPD_eq_iteratedFDeriv [a, b] hX']
    have hproj := (ContinuousLinearMap.proj r : R 11 →L[ℝ] ℝ).iteratedFDeriv_comp_left
      hX.atPt (i := 2) (by simp)
    exact congrArg (fun M => M (axes [a, b])) hproj.symm
  unfold d2Jet
  rw [hpair i j, hpair j i]
  have hX' : Reg (fun y => X y r) x :=
    hX.mono fun _ hy => (ContinuousLinearMap.proj r : R 11 →L[ℝ] ℝ).contDiff.contDiffAt.comp _ hy
  rw [wordPD_perm (List.Perm.swap i j []) hX']
  ring

/-- Pulled-back time-first Minkowski metric `G_{mj}(z) = ∑_r η_r (∂_m X_r)(∂_j X_r)`. -/
def G_jet (z : Tower 4 2 (R 11)) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun m j => ∑ r : Fin 11, timeFirstSign 10 r * d1Jet z m r * d1Jet z j r

/-- Lowered Christoffel tensor `Γ_{ij, m}(z) = ∑_r η_r (∂_i ∂_j X_r)(∂_m X_r)`. -/
def Γ_low_jet (z : Tower 4 2 (R 11)) (i j m : Fin 4) : ℝ :=
  ∑ r : Fin 11, timeFirstSign 10 r * d2Jet z i j r * d1Jet z m r

/-- Raised Christoffel tensor `Γ^k_{ij}(z) = ∑_m (G(z)⁻¹)_{km} Γ_{ij, m}(z)`. -/
def Γ_jet (z : Tower 4 2 (R 11)) (k i j : Fin 4) : ℝ :=
  ∑ m : Fin 4, (G_jet z)⁻¹ k m * Γ_low_jet z i j m

/-- Tangentially projected second fundamental form `II_{a, ij}(z) = ∂_i ∂_j X_{4+a} - ∑_k Γ^k_{ij} ∂_k X_{4+a}`. -/
def II_jet (z : Tower 4 2 (R 11)) (a : Fin 7) (i j : Fin 4) : ℝ :=
  d2Jet z i j ⟨4 + a.val, by omega⟩ -
    ∑ k : Fin 4, Γ_jet z k i j * d1Jet z k ⟨4 + a.val, by omega⟩

lemma II_jet_symm (z : Tower 4 2 (R 11)) (a : Fin 7) (i j : Fin 4) :
    II_jet z a i j = II_jet z a j i := by
  unfold II_jet Γ_jet Γ_low_jet
  simp_rw [d2Jet_symm z i j]

/-- Pivot `7 × 7` normal elimination matrix `A_{a, s}(z) = mult(s) * II_{a, s}(z)` (`s ∈ 0..6`). -/
def A_jet (z : Tower 4 2 (R 11)) : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun a s =>
    let sp : Fin 10 := ⟨s.val, by omega⟩
    slotMult sp * II_jet z a (slotPair sp).1 (slotPair sp).2

/-- Free `7 × 3` normal matrix `F_{a, c}(z) = mult(7+c) * II_{a, 7+c}(z)` (`c ∈ 0..2`). -/
def F_jet (z : Tower 4 2 (R 11)) : Matrix (Fin 7) (Fin 3) ℝ :=
  Matrix.of fun a c =>
    let sf : Fin 10 := ⟨7 + c.val, by omega⟩
    slotMult sf * II_jet z a (slotPair sf).1 (slotPair sf).2

/-- Open nondegeneracy domain at 2-jet level: `det G(z) ≠ 0 ∧ det A(z) ≠ 0`. -/
def U0_2 : Set (Tower 4 2 (R 11)) :=
  { z | (G_jet z).det ≠ 0 ∧ (A_jet z).det ≠ 0 }

/-- Eliminated slot coefficients `B_{s, c}(z)`: `-A⁻¹ F` for `s < 7`, identity `I_3` for `s ≥ 7`. -/
def B_jet (z : Tower 4 2 (R 11)) (s : Fin 10) (c : Fin 3) : ℝ :=
  if h : s.val < 7 then
    -∑ a : Fin 7, (A_jet z)⁻¹ ⟨s.val, h⟩ a * F_jet z a c
  else
    if s.val = 7 + c.val then 1 else 0

lemma A_jet_mul_B_jet_add_F_jet {z : Tower 4 2 (R 11)} (hz : z ∈ U0_2)
    (a : Fin 7) (c : Fin 3) :
    (∑ s : Fin 7, A_jet z a s * B_jet z ⟨s.val, by omega⟩ c) + F_jet z a c = 0 := by
  have hunit : IsUnit (A_jet z).det := isUnit_iff_ne_zero.mpr hz.2
  have hmul : A_jet z * (A_jet z)⁻¹ = 1 := Matrix.mul_nonsing_inv (A_jet z) hunit
  have hsum :
      (∑ s : Fin 7, A_jet z a s * B_jet z ⟨s.val, by omega⟩ c) =
      -∑ b : Fin 7, (∑ s : Fin 7, A_jet z a s * (A_jet z)⁻¹ s b) * F_jet z b c := by
    simp only [B_jet, Fin.is_lt, ↓reduceDIte, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [hsum]
  have hinv (b : Fin 7) : ∑ s : Fin 7, A_jet z a s * (A_jet z)⁻¹ s b = if a = b then 1 else 0 := by
    have h := congrFun (congrFun hmul a) b
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  simp_rw [hinv]
  simp

lemma contDiff_G_jet (m j : Fin 4) :
    ContDiff ℝ ∞ (fun z : Tower 4 2 (R 11) => G_jet z m j) := by
  unfold G_jet
  simp only [Matrix.of_apply]
  refine ContDiff.sum fun r _ => ?_
  exact (contDiff_const.mul (contDiff_d1Jet m r)).mul (contDiff_d1Jet j r)

lemma contDiff_Γ_low_jet (i j m : Fin 4) :
    ContDiff ℝ ∞ (fun z : Tower 4 2 (R 11) => Γ_low_jet z i j m) := by
  unfold Γ_low_jet
  refine ContDiff.sum fun r _ => ?_
  exact (contDiff_const.mul (contDiff_d2Jet i j r)).mul (contDiff_d1Jet m r)

lemma contDiffOn_Γ_jet (k i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => Γ_jet z k i j) {z | (G_jet z).det ≠ 0} := by
  unfold Γ_jet
  refine ContDiffOn.sum fun m _ => ?_
  have hinv := contDiffOn_matrix_inv (U := Set.univ) (fun a b => (contDiff_G_jet a b).contDiffOn) k m
  rw [Set.univ_inter] at hinv
  exact hinv.mul (contDiff_Γ_low_jet i j m).contDiffOn

lemma contDiffOn_II_jet (a : Fin 7) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => II_jet z a i j) {z | (G_jet z).det ≠ 0} := by
  unfold II_jet
  refine (contDiff_d2Jet i j ⟨4 + a.val, by omega⟩).contDiffOn.sub ?_
  refine ContDiffOn.sum fun k _ => ?_
  exact (contDiffOn_Γ_jet k i j).mul (contDiff_d1Jet k ⟨4 + a.val, by omega⟩).contDiffOn

lemma contDiffOn_A_jet (a s : Fin 7) :
    ContDiffOn ℝ ∞ (fun z => A_jet z a s) {z | (G_jet z).det ≠ 0} := by
  unfold A_jet
  simp only [Matrix.of_apply]
  exact contDiffOn_const.mul (contDiffOn_II_jet a _ _)

lemma contDiffOn_F_jet (a : Fin 7) (c : Fin 3) :
    ContDiffOn ℝ ∞ (fun z => F_jet z a c) {z | (G_jet z).det ≠ 0} := by
  unfold F_jet
  simp only [Matrix.of_apply]
  exact contDiffOn_const.mul (contDiffOn_II_jet a _ _)

theorem isOpen_G_det : IsOpen {z : Tower 4 2 (R 11) | (G_jet z).det ≠ 0} :=
  isOpen_ne_fun
    (continuousOn_univ.mp
      (contDiffOn_matrix_det (U := Set.univ) (fun a b => (contDiff_G_jet a b).contDiffOn)).continuousOn)
    continuous_const

theorem isOpen_U0_2 : IsOpen U0_2 := by
  have hAdet : ContDiffOn ℝ ∞ (fun z => (A_jet z).det) {z | (G_jet z).det ≠ 0} :=
    contDiffOn_matrix_det contDiffOn_A_jet
  exact hAdet.continuousOn.isOpen_inter_preimage isOpen_G_det isOpen_compl_singleton

theorem contDiffOn_B_jet (s : Fin 10) (c : Fin 3) :
    ContDiffOn ℝ ∞ (fun z => B_jet z s c) U0_2 := by
  unfold B_jet
  split_ifs with h
  · refine ContDiffOn.neg (ContDiffOn.sum fun a _ => ?_)
    have hinv := contDiffOn_matrix_inv contDiffOn_A_jet ⟨s.val, h⟩ a
    exact hinv.mul ((contDiffOn_F_jet a c).mono fun _ hz => hz.1)
  · exact contDiffOn_const
  · exact contDiffOn_const

/-- Open nondegeneracy domain at 3-jet level: `symmTrim 2 1 ⁻¹' U0_2`. -/
def U0_3 : Set (Tower 4 3 (R 11)) :=
  symmTrim 2 1 ⁻¹' U0_2

theorem isOpen_U0_3 : IsOpen U0_3 :=
  isOpen_U0_2.preimage (contDiff_symmTrim 2 1).continuous

/-- Zeroth-order tangential coefficient `C_{m, c}(z) = ∑_i ∂_i B_{symId i m, c} + ∑_s mult(s) Γ^m_s B_{s, c}`
as a smooth function on `U0_3 ⊆ Tower 4 3 (R 11)`. -/
def C_jet (z : Tower 4 3 (R 11)) (m : Fin 4) (c : Fin 3) : ℝ :=
  (∑ i : Fin 4, jetDeriv 2 1 (fun w => B_jet w (symId i m) c) [i] z) +
  (∑ s : Fin 10, slotMult s * Γ_jet (symmTrim 2 1 z) m (slotPair s).1 (slotPair s).2 *
    B_jet (symmTrim 2 1 z) s c)

theorem contDiffOn_C_jet (m : Fin 4) (c : Fin 3) :
    ContDiffOn ℝ ∞ (fun z => C_jet z m c) U0_3 := by
  unfold C_jet U0_3
  refine (ContDiffOn.sum fun i _ =>
    contDiffOn_jetDeriv (a := 2) (k := 1) isOpen_U0_2 (contDiffOn_B_jet (symId i m) c) [i]).add ?_
  refine ContDiffOn.sum fun s _ => ?_
  have htrim : ContDiffOn ℝ ∞ (symmTrim (n := 4) (F := R 11) 2 1) (symmTrim 2 1 ⁻¹' U0_2) :=
    (contDiff_symmTrim 2 1).contDiffOn
  have hΓ : ContDiffOn ℝ ∞ (fun z => Γ_jet (symmTrim 2 1 z) m (slotPair s).1 (slotPair s).2)
      (symmTrim 2 1 ⁻¹' U0_2) :=
    (contDiffOn_Γ_jet m (slotPair s).1 (slotPair s).2).comp htrim fun _ hz => hz.1
  have hB : ContDiffOn ℝ ∞ (fun z => B_jet (symmTrim 2 1 z) s c) (symmTrim 2 1 ⁻¹' U0_2) :=
    (contDiffOn_B_jet s c).comp htrim fun _ hz => hz
  exact (contDiffOn_const.mul hΓ).mul hB

/-- `symmTrim` composes cleanly from order 14 through order 3 to order 2. -/
lemma symmTrim_2_1_3_11 (z : Tower 4 14 (R 11)) :
    symmTrim 2 1 (symmTrim 3 11 z) = symmTrim 2 12 z := by
  have hcd : ContDiff ℝ ∞ (polyOfJet 14 z) :=
    (contDiff_polyOfJet 14).comp (contDiff_const.prodMk contDiff_id)
  exact symmTrim_jet (a := 2) (k := 1) (Reg.of_global hcd)

/-- Open nondegeneracy domain at 14-jet level: `symmTrim 3 11 ⁻¹' U0_3` (`= symmTrim 2 12 ⁻¹' U0_2`). -/
def U0_14 : Set (Tower 4 14 (R 11)) :=
  symmTrim 3 11 ⁻¹' U0_3

lemma U0_14_eq_preimage_U0_2 : U0_14 = symmTrim 2 12 ⁻¹' U0_2 := by
  ext z
  change symmTrim 2 1 (symmTrim 3 11 z) ∈ U0_2 ↔ symmTrim 2 12 z ∈ U0_2
  rw [symmTrim_2_1_3_11]

theorem isOpen_U0_14 : IsOpen U0_14 :=
  isOpen_U0_3.preimage (contDiff_symmTrim 3 11).continuous

/-- Jet derivative `∂^γ B_{s, c}` of order `≤ 12` on `Tower 4 14 (R 11)`. -/
def B_der (z : Tower 4 14 (R 11)) (s : Fin 10) (c : Fin 3) (γ : MI 4) : ℝ :=
  jetDeriv 2 12 (fun w => B_jet w s c) (miWord γ) z

/-- Jet derivative `∂^γ C_{m, c}` of order `≤ 11` on `Tower 4 14 (R 11)`. -/
def C_der (z : Tower 4 14 (R 11)) (m : Fin 4) (c : Fin 3) (γ : MI 4) : ℝ :=
  jetDeriv 3 11 (fun w => C_jet w m c) (miWord γ) z

theorem contDiffOn_B_der (s : Fin 10) (c : Fin 3) (γ : MI 4) :
    ContDiffOn ℝ ∞ (fun z => B_der z s c γ) U0_14 := by
  rw [U0_14_eq_preimage_U0_2]
  exact contDiffOn_jetDeriv (a := 2) (k := 12) isOpen_U0_2 (contDiffOn_B_jet s c) (miWord γ)

theorem contDiffOn_C_der (m : Fin 4) (c : Fin 3) (γ : MI 4) :
    ContDiffOn ℝ ∞ (fun z => C_der z m c γ) U0_14 :=
  contDiffOn_jetDeriv (a := 3) (k := 11) isOpen_U0_3 (contDiffOn_C_jet m c) (miWord γ)

/-- The `5460 × 5460` reduced tangential Taylor jet matrix `M_jet(z)` on `U0_14`. -/
def M_jet (z : Tower 4 14 (R 11)) : Matrix RowIdx ColIdx ℝ :=
  Matrix.of fun row col =>
    let α := row.1.val
    let m := row.2
    let β := col.1.val
    let c := col.2
    (if ∀ k : Fin 4, β k ≤ α k then
      (miChoose α β : ℝ) * C_der z m c (α - β)
    else 0) +
    ∑ i : Fin 4,
      if 1 ≤ β i ∧ ∀ k : Fin 4, (β - unitMI i) k ≤ α k then
        (miChoose α (β - unitMI i) : ℝ) * B_der z (symId i m) c (α - (β - unitMI i))
      else 0

theorem contDiffOn_M_jet (row : RowIdx) (col : ColIdx) :
    ContDiffOn ℝ ∞ (fun z => M_jet z row col) U0_14 := by
  unfold M_jet
  simp only [Matrix.of_apply]
  refine ContDiffOn.add ?_ (ContDiffOn.sum fun i _ => ?_)
  · split_ifs
    · exact contDiffOn_const.mul (contDiffOn_C_der row.2 col.2 _)
    · exact contDiffOn_const
  · split_ifs
    · exact contDiffOn_const.mul (contDiffOn_B_der (symId i row.2) col.2 _)
    · exact contDiffOn_const

/-- Evaluation of `B_der z s c 0` equals `B_jet (symmTrim 2 12 z) s c`. -/
lemma B_der_zero (z : Tower 4 14 (R 11)) (s : Fin 10) (c : Fin 3) :
    B_der z s c 0 = B_jet (symmTrim 2 12 z) s c := by
  unfold B_der jetDeriv symmTrim
  have hw : miWord (0 : MI 4) = [] := by
    simp [miWord, List.finRange]
  rw [hw]
  exact iteratedFDeriv_zero_apply _

/-- Evaluation of `C_der z m c 0` equals `C_jet (symmTrim 3 11 z) m c`. -/
lemma C_der_zero (z : Tower 4 14 (R 11)) (m : Fin 4) (c : Fin 3) :
    C_der z m c 0 = C_jet (symmTrim 3 11 z) m c := by
  unfold C_der jetDeriv symmTrim
  have hw : miWord (0 : MI 4) = [] := by
    simp [miWord, List.finRange]
  rw [hw]
  exact iteratedFDeriv_zero_apply _

end JetReduction

/-! ### 4. Multivariable Leibniz Rules and General `SRow` Reduction Over Any Commutative `ℝ`-Algebra `S` -/

section SRowReduction

variable {S : Type*} [CommRing S] [Algebra ℝ S]

namespace SRealization

/-- Iterated scalar derivation along a coordinate word `l : List (Fin n)`. -/
def wordD {n q : ℕ} (P : SRealization n q S) : List (Fin n) → S →+ S
  | [] => AddMonoidHom.id _
  | i :: l => (P.D i).toLinearMap.toAddMonoidHom.comp (wordD P l)

@[simp] lemma wordD_nil {n q : ℕ} (P : SRealization n q S) (f : S) : P.wordD [] f = f := rfl
@[simp] lemma wordD_cons {n q : ℕ} (P : SRealization n q S) (i : Fin n) (l : List (Fin n)) (f : S) :
    P.wordD (i :: l) f = P.D i (P.wordD l f) := rfl

lemma wordD_append {n q : ℕ} (P : SRealization n q S) (l₁ l₂ : List (Fin n)) (f : S) :
    P.wordD (l₁ ++ l₂) f = P.wordD l₁ (P.wordD l₂ f) := by
  induction l₁ with
  | nil => rfl
  | cons i l₁ ih => simp [ih]

lemma wordD_perm {n q : ℕ} (P : SRealization n q S) {l₁ l₂ : List (Fin n)}
    (hp : l₁.Perm l₂) (f : S) :
    P.wordD l₁ f = P.wordD l₂ f := by
  induction hp with
  | nil => rfl
  | cons i _ ih => simp [ih]
  | swap i j l => exact P.commute j i _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma nextS_comm {n q : ℕ} (P : SRealization n q S) (i j : Fin n) (w : SRow n S) :
    P.nextS i (P.nextS j w) = P.nextS j (P.nextS i w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | single t f =>
    simp only [nextS_single, map_add, P.commute i j f, add_assoc]
    rw [add_comm (unitMI j) (unitMI i)]
    abel

lemma wordDS_append {n q : ℕ} (P : SRealization n q S) (l₁ l₂ : List (Fin n)) (w : SRow n S) :
    P.wordDS (l₁ ++ l₂) w = P.wordDS l₁ (P.wordDS l₂ w) := by
  induction l₁ with
  | nil => rfl
  | cons i l₁ ih => simp [ih]

lemma wordDS_perm {n q : ℕ} (P : SRealization n q S) {l₁ l₂ : List (Fin n)}
    (hp : l₁.Perm l₂) (w : SRow n S) :
    P.wordDS l₁ w = P.wordDS l₂ w := by
  induction hp with
  | nil => rfl
  | cons i _ ih => simp [ih]
  | swap i j l => exact P.nextS_comm j i _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma wordDS_nextS_miWord {q : ℕ} (P : SRealization 4 q S) (β : MI 4) (i : Fin 4) (w : SRow 4 S) :
    P.wordDS (miWord β) (P.nextS i w) = P.wordDS (miWord (β + unitMI i)) w := by
  have h1 : P.wordDS (miWord β) (P.nextS i w) = P.wordDS (miWord β ++ [i]) w := by
    rw [wordDS_append]; rfl
  rw [h1]
  refine P.wordDS_perm ?_ w
  apply List.perm_iff_count.mpr
  intro j
  rw [List.count_append, miWord_count, miWord_count]
  by_cases hji : j = i
  · subst hji; simp [unitMI]
  · simp [unitMI, hji, Ne.symm hji]

/-- Single-coordinate iterated Leibniz rule for `wordDS (List.replicate k i) (f • w)`. -/
lemma wordDS_replicate_smul {n q : ℕ} (P : SRealization n q S) (i : Fin n) (k : ℕ)
    (f : S) (w : SRow n S) :
    P.wordDS (List.replicate k i) (f • w) =
      ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℕ) : S) • (P.wordD (List.replicate (k - j) i) f •
          P.wordDS (List.replicate j i) w) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, wordDS_cons, ih, map_sum]
    have hstep (j : ℕ) :
        P.nextS i (((k.choose j : ℕ) : S) • (P.wordD (List.replicate (k - j) i) f •
            P.wordDS (List.replicate j i) w)) =
        ((k.choose j : ℕ) : S) •
          (P.wordD (List.replicate (k - j + 1) i) f • P.wordDS (List.replicate j i) w +
           P.wordD (List.replicate (k - j) i) f • P.wordDS (List.replicate (j + 1) i) w) := by
      rw [← smul_assoc, nextS_smul]
      have hDnat : P.D i ((k.choose j : ℕ) : S) = 0 := by
        rw [show ((k.choose j : ℕ) : S) = algebraMap ℝ S (k.choose j : ℝ) by simp,
          Derivation.map_algebraMap]
      rw [smul_eq_mul, Derivation.leibniz, hDnat, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
        List.replicate_succ, List.replicate_succ, wordD_cons, wordDS_cons]
      simp only [smul_add, mul_smul]
    have hsplit :
        (∑ j ∈ Finset.range (k + 1),
          P.nextS i (((k.choose j : ℕ) : S) • (P.wordD (List.replicate (k - j) i) f •
            P.wordDS (List.replicate j i) w))) =
        (∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℕ) : S) • (P.wordD (List.replicate (k - j + 1) i) f •
            P.wordDS (List.replicate j i) w)) +
        (∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℕ) : S) • (P.wordD (List.replicate (k - j) i) f •
            P.wordDS (List.replicate (j + 1) i) w)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hstep j, smul_add]
    rw [hsplit]
    have h1 :
        (∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℕ) : S) • (P.wordD (List.replicate (k - j + 1) i) f •
            P.wordDS (List.replicate j i) w)) =
        ∑ j ∈ Finset.range (k + 2),
          if j ≤ k then ((k.choose j : ℕ) : S) •
            (P.wordD (List.replicate (k + 1 - j) i) f • P.wordDS (List.replicate j i) w)
          else 0 := by
      symm
      rw [Finset.sum_range_succ]
      simp only [show ¬(k + 1 ≤ k) by omega, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [hjk, ↓reduceIte, Nat.sub_add_comm hjk]
    have h2 :
        (∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℕ) : S) • (P.wordD (List.replicate (k - j) i) f •
            P.wordDS (List.replicate (j + 1) i) w)) =
        ∑ j ∈ Finset.range (k + 2),
          if 1 ≤ j then ((k.choose (j - 1) : ℕ) : S) •
            (P.wordD (List.replicate (k + 1 - j) i) f • P.wordDS (List.replicate j i) w)
          else 0 := by
      symm
      rw [Finset.sum_range_succ']
      simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [show 1 ≤ j + 1 by omega, ↓reduceIte, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases j with _ | j
    · simp
    · by_cases hjk : j + 1 ≤ k
      · simp only [hjk, show 1 ≤ j + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
        rw [← add_smul, ← Nat.cast_add, Nat.choose_succ_succ, add_comm]
      · have hjeq : j = k := by omega
        subst hjeq
        simp [Nat.choose_self]

/-- Full 4-variable Leibniz rule for `wordDS (miWord α) (f • w)`. -/
lemma wordDS_miWord_smul {q : ℕ} (P : SRealization 4 q S) (α : MI 4) (f : S) (w : SRow 4 S) :
    P.wordDS (miWord α) (f • w) =
      ∑ β ∈ miLeFinset α,
        ((miChoose α β : ℕ) : S) •
          (P.wordD (miWord (α - β)) f • P.wordDS (miWord β) w) := by
  have hword (γ : MI 4) : miWord γ =
      List.replicate (γ 0) 0 ++ List.replicate (γ 1) 1 ++
      List.replicate (γ 2) 2 ++ List.replicate (γ 3) 3 := by
    simp [miWord, List.finRange, List.append_assoc]
  rw [hword α, wordDS_append, wordDS_append, wordDS_append]
  rw [wordDS_replicate_smul]
  have hlin (l : List (Fin 4)) (c : S) (u : SRow 4 S) (hD : ∀ i, P.D i c = 0) :
      P.wordDS l (c • u) = c • P.wordDS l u := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [wordDS_cons, ih, nextS_smul, hD i]
      simp
  have hDnat (m : ℕ) (i : Fin 4) : P.D i (m : S) = 0 := by
    rw [show (m : S) = algebraMap ℝ S (m : ℝ) by simp, Derivation.map_algebraMap]
  rw [map_sum, map_sum, map_sum, sum_miLeFinset]
  refine Finset.sum_congr rfl fun j₃ _ => ?_
  rw [hlin _ _ _ (hDnat _), hlin _ _ _ (hDnat _), hlin _ _ _ (hDnat _), wordDS_replicate_smul]
  rw [map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j₂ _ => ?_
  rw [hlin _ _ _ (hDnat _), hlin _ _ _ (hDnat _), wordDS_replicate_smul]
  rw [map_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j₁ _ => ?_
  rw [hlin _ _ _ (hDnat _), wordDS_replicate_smul, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j₀ _ => ?_
  have hch :
      miChoose α ![j₀, j₁, j₂, j₃] =
      (α 0).choose j₀ * (α 1).choose j₁ * (α 2).choose j₂ * (α 3).choose j₃ := by
    unfold miChoose
    rw [Fin.prod_univ_four]
    simp [mul_assoc]
  rw [hch, hword (α - ![j₀, j₁, j₂, j₃]), hword ![j₀, j₁, j₂, j₃]]
  simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    wordD_append, wordDS_append, smul_smul, Nat.cast_mul]
  congr 1
  ring

/-! #### Explicit `SRow` Reduction of `F_S r` (`r ∈ Fin 11`) -/

variable (P : SRealization 4 11 S)

/-- Free slot basis elements `eSymFree c = eSym (slotPair (7+c)).1 (slotPair (7+c)).2`. -/
def eSymSlot (s : Fin 10) : SRow 4 S :=
  eSym (slotPair s).1 (slotPair s).2

omit [Algebra ℝ S] in
lemma eSym_eq_eSymSlot (i j : Fin 4) : eSym (S := S) i j = eSymSlot (symId i j) := by
  fin_cases i <;> fin_cases j <;>
    (simp only [eSymSlot, symId, slotPair]; first | rfl | exact eSym_symm _ _)

def eSymFree (c : Fin 3) : SRow 4 S :=
  eSymSlot ⟨7 + c.val, by omega⟩

/-- Pulled-back time-first Minkowski metric `G_S P` in `Matrix (Fin 4) (Fin 4) S`. -/
def G_S : Matrix (Fin 4) (Fin 4) S :=
  Matrix.of fun m j => ∑ r : Fin 11, (timeFirstSign 10 r • P.D m (P.X r)) * P.D j (P.X r)

/-- Lowered Christoffel symbols in `S`. -/
def Γ_low_S (i j m : Fin 4) : S :=
  ∑ r : Fin 11, (timeFirstSign 10 r • P.D i (P.D j (P.X r))) * P.D m (P.X r)

/-- Raised Christoffel symbols in `S` given `Ginv : Matrix (Fin 4) (Fin 4) S`. -/
def Γ_S (Ginv : Matrix (Fin 4) (Fin 4) S) (k i j : Fin 4) : S :=
  ∑ m : Fin 4, Ginv k m * Γ_low_S P i j m

lemma Γ_S_symm (Ginv : Matrix (Fin 4) (Fin 4) S) (k i j : Fin 4) :
    Γ_S P Ginv k i j = Γ_S P Ginv k j i := by
  unfold Γ_S Γ_low_S
  refine Finset.sum_congr rfl fun m _ => congrArg _ (Finset.sum_congr rfl fun r _ => ?_)
  rw [P.commute i j]

/-- Second fundamental form normal components in `S`. -/
def II_S (Ginv : Matrix (Fin 4) (Fin 4) S) (a : Fin 7) (i j : Fin 4) : S :=
  P.D i (P.D j (P.X ⟨4 + a.val, by omega⟩)) -
    ∑ k : Fin 4, Γ_S P Ginv k i j * P.D k (P.X ⟨4 + a.val, by omega⟩)

lemma II_S_symm (Ginv : Matrix (Fin 4) (Fin 4) S) (a : Fin 7) (i j : Fin 4) :
    II_S P Ginv a i j = II_S P Ginv a j i := by
  unfold II_S
  rw [P.commute i j]
  congr 1
  refine Finset.sum_congr rfl fun k _ => by rw [Γ_S_symm]

def A_S (Ginv : Matrix (Fin 4) (Fin 4) S) : Matrix (Fin 7) (Fin 7) S :=
  Matrix.of fun a s =>
    let sp : Fin 10 := ⟨s.val, by omega⟩
    slotMult sp * II_S P Ginv a (slotPair sp).1 (slotPair sp).2

def F_S_mat (Ginv : Matrix (Fin 4) (Fin 4) S) : Matrix (Fin 7) (Fin 3) S :=
  Matrix.of fun a c =>
    let sf : Fin 10 := ⟨7 + c.val, by omega⟩
    slotMult sf * II_S P Ginv a (slotPair sf).1 (slotPair sf).2

def B_S (Ginv : Matrix (Fin 4) (Fin 4) S) (Ainv : Matrix (Fin 7) (Fin 7) S)
    (s : Fin 10) (c : Fin 3) : S :=
  if h : s.val < 7 then
    -∑ a : Fin 7, Ainv ⟨s.val, h⟩ a * F_S_mat P Ginv a c
  else
    if s.val = 7 + c.val then 1 else 0

def C_S (Ginv : Matrix (Fin 4) (Fin 4) S) (Ainv : Matrix (Fin 7) (Fin 7) S)
    (m : Fin 4) (c : Fin 3) : S :=
  (∑ i : Fin 4, P.D i (B_S P Ginv Ainv (symId i m) c)) +
  (∑ s : Fin 10, slotMult s * Γ_S P Ginv m (slotPair s).1 (slotPair s).2 *
    B_S P Ginv Ainv s c)

/-- Coefficients of `F_S r` in the tangential combination `T_tilde k`. -/
def T_coef (Ginv : Matrix (Fin 4) (Fin 4) S) (k : Fin 4) (r : Fin 11) : S :=
  ∑ m : Fin 4, Ginv k m * (timeFirstSign 10 r • P.D m (P.X r))

/-- Tangential combination `T̃_k = ∑_r T_coef k r • F_S r`. -/
def T_tilde (Ginv : Matrix (Fin 4) (Fin 4) S) (k : Fin 4) : SRow 4 S :=
  ∑ r : Fin 11, T_coef P Ginv k r • P.F_S r

/-- Coefficients of `F_S r` in the order-0 normal row `N_row a`. -/
def N_coef (Ginv : Matrix (Fin 4) (Fin 4) S) (a : Fin 7) (r : Fin 11) : S :=
  (if r.val = 4 + a.val then 1 else 0) -
    ∑ k : Fin 4, P.D k (P.X ⟨4 + a.val, by omega⟩) * T_coef P Ginv k r

/-- Order-0 normal row `N_a = F_S (4 + a) - ∑_k (∂_k X_{4+a}) • T̃_k`. -/
def N_row (Ginv : Matrix (Fin 4) (Fin 4) S) (a : Fin 7) : SRow 4 S :=
  P.F_S ⟨4 + a.val, by omega⟩ - ∑ k : Fin 4, P.D k (P.X ⟨4 + a.val, by omega⟩) • T_tilde P Ginv k

lemma N_row_eq_sum_F_S (Ginv : Matrix (Fin 4) (Fin 4) S) (a : Fin 7) :
    N_row P Ginv a = ∑ r : Fin 11, N_coef P Ginv a r • P.F_S r := by
  unfold N_row T_tilde N_coef
  have h1 : P.F_S ⟨4 + a.val, by omega⟩ =
      ∑ r : Fin 11, ((if r.val = 4 + a.val then (1 : S) else 0) • P.F_S r) := by
    rw [Finset.sum_eq_single ⟨4 + a.val, by omega⟩]
    · simp
    · intro r _ hne
      have hnv : r.val ≠ 4 + a.val := fun e => hne (Fin.ext e)
      simp [hnv]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have h2 :
      (∑ k : Fin 4, P.D k (P.X ⟨4 + a.val, by omega⟩) • ∑ r : Fin 11, T_coef P Ginv k r • P.F_S r) =
      ∑ r : Fin 11, (∑ k : Fin 4, P.D k (P.X ⟨4 + a.val, by omega⟩) * T_coef P Ginv k r) • P.F_S r := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_smul.symm
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => (sub_smul _ _ _).symm

/-- Coefficients of `F_S r` in `N_comb s`. -/
def Ncomb_coef (Ginv : Matrix (Fin 4) (Fin 4) S) (Ainv : Matrix (Fin 7) (Fin 7) S)
    (s : Fin 10) (r : Fin 11) : S :=
  if h : s.val < 7 then ∑ a : Fin 7, Ainv ⟨s.val, h⟩ a * N_coef P Ginv a r else 0

/-- Normal-row combination isolating pivot slot `s`: `∑_a A⁻¹_{s, a} • N_a` (`0` for free slots `s ≥ 7`). -/
def N_comb (Ginv : Matrix (Fin 4) (Fin 4) S) (Ainv : Matrix (Fin 7) (Fin 7) S)
    (s : Fin 10) : SRow 4 S :=
  if h : s.val < 7 then ∑ a : Fin 7, Ainv ⟨s.val, h⟩ a • N_row P Ginv a else 0

lemma N_comb_eq_sum_F_S (Ginv : Matrix (Fin 4) (Fin 4) S) (Ainv : Matrix (Fin 7) (Fin 7) S)
    (s : Fin 10) :
    N_comb P Ginv Ainv s = ∑ r : Fin 11, Ncomb_coef P Ginv Ainv s r • P.F_S r := by
  unfold N_comb Ncomb_coef
  split_ifs with h
  · simp_rw [N_row_eq_sum_F_S, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_smul.symm
  · simp

/-- Exact expansion of `T̃_k` for ANY `X` with `Ginv * G_S = 1`. -/
theorem T_tilde_eq {Ginv : Matrix (Fin 4) (Fin 4) S} (hG : Ginv * G_S P = 1) (k : Fin 4) :
    T_tilde P Ginv k =
      (∑ i : Fin 4, P.nextS i (eSym i k)) +
      ∑ s : Fin 10, (slotMult s * Γ_S P Ginv k (slotPair s).1 (slotPair s).2) • eSymSlot s := by
  have hexp :
      T_tilde P Ginv k =
      (∑ r : Fin 11, ∑ i : Fin 4, ∑ j : Fin 4,
        T_coef P Ginv k r • (P.D i (P.D j (P.X r)) • eSym i j)) +
      (∑ r : Fin 11, ∑ i : Fin 4, ∑ j : Fin 4,
        T_coef P Ginv k r • (P.D j (P.X r) • P.nextS i (eSym i j))) := by
    unfold T_tilde
    have hstep (r : Fin 11) :
        T_coef P Ginv k r • P.F_S r =
        (∑ i : Fin 4, ∑ j : Fin 4, T_coef P Ginv k r • (P.D i (P.D j (P.X r)) • eSym i j)) +
        (∑ i : Fin 4, ∑ j : Fin 4, T_coef P Ginv k r • (P.D j (P.X r) • P.nextS i (eSym i j))) := by
      rw [P.F_S_eq_sum_eSym]
      simp_rw [nextS_smul, Finset.sum_add_distrib, smul_add, Finset.smul_sum]
    simp_rw [hstep, Finset.sum_add_distrib]
  rw [hexp]
  -- Term 1: zeroth-order `eSym i j` term
  have hterm1 :
      (∑ r : Fin 11, ∑ i : Fin 4, ∑ j : Fin 4,
        T_coef P Ginv k r • (P.D i (P.D j (P.X r)) • eSym (S := S) i j)) =
      ∑ s : Fin 10, (slotMult s * Γ_S P Ginv k (slotPair s).1 (slotPair s).2) • eSymSlot (S := S) s := by
    have hswap :
        (∑ r : Fin 11, ∑ i : Fin 4, ∑ j : Fin 4,
          T_coef P Ginv k r • (P.D i (P.D j (P.X r)) • eSym (S := S) i j)) =
        ∑ i : Fin 4, ∑ j : Fin 4, Γ_S P Ginv k i j • eSym (S := S) i j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold Γ_S Γ_low_S T_coef
      simp_rw [smul_smul, ← Finset.sum_smul]
      congr 1
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun m _ => ?_
      simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      congr 1; ring
    rw [hswap]
    rw [sum_pair_eq_sum_slot (fun i j => Γ_S P Ginv k i j • eSym i j)
      (fun i j => by rw [Γ_S_symm, eSym_symm])]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold slotMult eSymSlot
    rw [← Nat.cast_smul_eq_nsmul S, smul_smul]
  -- Term 2: first-order `nextS i (eSym i j)` term
  have hterm2 :
      (∑ r : Fin 11, ∑ i : Fin 4, ∑ j : Fin 4,
        T_coef P Ginv k r • (P.D j (P.X r) • P.nextS i (eSym i j))) =
      ∑ i : Fin 4, P.nextS i (eSym i k) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    have hcoeff (j : Fin 4) :
        (∑ r : Fin 11, T_coef P Ginv k r • (P.D j (P.X r) • P.nextS i (eSym i j))) =
        (if k = j then (1 : S) else 0) • P.nextS i (eSym i j) := by
      unfold T_coef
      simp_rw [smul_smul, ← Finset.sum_smul]
      congr 1
      have hmul := congrFun (congrFun hG k) j
      simp only [Matrix.mul_apply, G_S, Matrix.of_apply, Matrix.one_apply] at hmul
      rw [← hmul]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun m _ => by ring
    simp_rw [hcoeff]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Ne.symm hjk]
    · intro hk; exact (hk (Finset.mem_univ _)).elim
  rw [hterm1, hterm2, add_comm]

/-- Exact order-0 expansion of the 7 normal rows `N_row a` for ANY `X` with `Ginv * G_S = 1`. -/
theorem N_row_eq {Ginv : Matrix (Fin 4) (Fin 4) S} (hG : Ginv * G_S P = 1) (a : Fin 7) :
    N_row P Ginv a =
      (∑ s : Fin 7, A_S P Ginv a s • eSymSlot (S := S) ⟨s.val, by omega⟩) +
      (∑ c : Fin 3, F_S_mat P Ginv a c • eSymFree (S := S) c) := by
  unfold N_row
  rw [P.F_S_eq_sum_eSym]
  simp_rw [nextS_smul, Finset.sum_add_distrib, T_tilde_eq P hG, smul_add, Finset.sum_add_distrib]
  have hcancel :
      (∑ i : Fin 4, ∑ j : Fin 4, P.D j (P.X ⟨4 + a.val, by omega⟩) • P.nextS i (eSym i j)) =
      ∑ k : Fin 4, P.D k (P.X ⟨4 + a.val, by omega⟩) • ∑ i : Fin 4, P.nextS i (eSym i k) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.smul_sum]
  rw [hcancel]
  have hsub :
      ((∑ i : Fin 4, ∑ j : Fin 4, P.D i (P.D j (P.X ⟨4 + a.val, by omega⟩)) • eSym i j) +
        ∑ k : Fin 4, P.D k (P.X ⟨4 + a.val, by omega⟩) • ∑ i : Fin 4, P.nextS i (eSym i k)) -
      ((∑ k : Fin 4, P.D k (P.X ⟨4 + a.val, by omega⟩) • ∑ i : Fin 4, P.nextS i (eSym i k)) +
        ∑ k : Fin 4, P.D k (P.X ⟨4 + a.val, by omega⟩) •
          ∑ s : Fin 10, (slotMult s * Γ_S P Ginv k (slotPair s).1 (slotPair s).2) • eSymSlot (S := S) s) =
      (∑ i : Fin 4, ∑ j : Fin 4, P.D i (P.D j (P.X ⟨4 + a.val, by omega⟩)) • eSym i j) -
      ∑ k : Fin 4, P.D k (P.X ⟨4 + a.val, by omega⟩) •
        ∑ s : Fin 10, (slotMult s * Γ_S P Ginv k (slotPair s).1 (slotPair s).2) • eSymSlot (S := S) s := by
    abel
  rw [hsub]
  rw [sum_pair_eq_sum_slot (fun i j => P.D i (P.D j (P.X ⟨4 + a.val, by omega⟩)) • eSym i j)
    (fun i j => by rw [P.commute i j, eSym_symm])]
  have hcomb :
      (∑ s : Fin 10, slotMultNat s • (P.D (slotPair s).1 (P.D (slotPair s).2 (P.X ⟨4 + a.val, by omega⟩)) •
        eSym (slotPair s).1 (slotPair s).2)) -
      (∑ k : Fin 4, P.D k (P.X ⟨4 + a.val, by omega⟩) •
        ∑ s : Fin 10, (slotMult s * Γ_S P Ginv k (slotPair s).1 (slotPair s).2) • eSymSlot (S := S) s) =
      ∑ s : Fin 10, (slotMult s * II_S P Ginv a (slotPair s).1 (slotPair s).2) • eSymSlot (S := S) s := by
    have h2 :
        (∑ k : Fin 4, P.D k (P.X ⟨4 + a.val, by omega⟩) •
          ∑ s : Fin 10, (slotMult s * Γ_S P Ginv k (slotPair s).1 (slotPair s).2) • eSymSlot (S := S) s) =
        ∑ s : Fin 10, (slotMult s * ∑ k : Fin 4, Γ_S P Ginv k (slotPair s).1 (slotPair s).2 *
          P.D k (P.X ⟨4 + a.val, by omega⟩)) • eSymSlot (S := S) s := by
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_smul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold slotMult II_S eSymSlot
    rw [← Nat.cast_smul_eq_nsmul S, smul_smul, ← sub_smul, mul_sub]
  rw [hcomb]
  rw [Fin.sum_univ_add (a := 7) (b := 3)]
  rfl

/-- Exact elimination identity for all 10 slots `s : Fin 10`:
`eSymSlot s = ∑_c B_S s c • eSymFree c + N_comb s`. -/
theorem eSymSlot_eq_free_add_N_comb {Ginv : Matrix (Fin 4) (Fin 4) S}
    {Ainv : Matrix (Fin 7) (Fin 7) S}
    (hG : Ginv * G_S P = 1) (hA : Ainv * A_S P Ginv = 1) (s : Fin 10) :
    eSymSlot (S := S) s =
      (∑ c : Fin 3, B_S P Ginv Ainv s c • eSymFree (S := S) c) + N_comb P Ginv Ainv s := by
  unfold B_S N_comb
  split_ifs with hs
  · simp_rw [N_row_eq P hG, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
    have hAterm :
        (∑ a : Fin 7, ∑ s' : Fin 7, (Ainv ⟨s.val, hs⟩ a * A_S P Ginv a s') • eSymSlot (S := S) ⟨s'.val, by omega⟩) =
        eSymSlot (S := S) s := by
      rw [Finset.sum_comm]
      have hentry (s' : Fin 7) :
          (∑ a : Fin 7, (Ainv ⟨s.val, hs⟩ a * A_S P Ginv a s') • eSymSlot (S := S) ⟨s'.val, by omega⟩) =
          (if (⟨s.val, hs⟩ : Fin 7) = s' then (1 : S) else 0) • eSymSlot (S := S) ⟨s'.val, by omega⟩ := by
        rw [← Finset.sum_smul]
        congr 1
        have h := congrFun (congrFun hA ⟨s.val, hs⟩) s'
        simpa [Matrix.mul_apply, Matrix.one_apply] using h
      simp_rw [hentry]
      rw [Finset.sum_eq_single ⟨s.val, hs⟩]
      · simp
      · intro s' _ hne; simp [Ne.symm hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hFterm :
        (∑ c : Fin 3, (-∑ a : Fin 7, Ainv ⟨s.val, hs⟩ a * F_S_mat P Ginv a c) • eSymFree (S := S) c) +
        (∑ a : Fin 7, ∑ c : Fin 3, (Ainv ⟨s.val, hs⟩ a * F_S_mat P Ginv a c) • eSymFree (S := S) c) = 0 := by
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      simp_rw [neg_smul, Finset.sum_smul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun c _ => neg_add_cancel _
    rw [hAterm]
    calc eSymSlot (S := S) s
        = 0 + eSymSlot (S := S) s := (zero_add _).symm
      _ = ((∑ c : Fin 3, (-∑ a : Fin 7, Ainv ⟨s.val, hs⟩ a * F_S_mat P Ginv a c) • eSymFree (S := S) c) +
            ∑ a : Fin 7, ∑ c : Fin 3, (Ainv ⟨s.val, hs⟩ a * F_S_mat P Ginv a c) • eSymFree (S := S) c) +
            eSymSlot (S := S) s := by rw [hFterm]
      _ = (∑ c : Fin 3, (-∑ a : Fin 7, Ainv ⟨s.val, hs⟩ a * F_S_mat P Ginv a c) • eSymFree (S := S) c) +
            (eSymSlot (S := S) s + ∑ a : Fin 7, ∑ c : Fin 3, (Ainv ⟨s.val, hs⟩ a * F_S_mat P Ginv a c) • eSymFree (S := S) c) := by
          abel
  · rw [add_zero]
    have hs7 : 7 ≤ s.val := Nat.not_lt.mp hs
    let c₀ : Fin 3 := ⟨s.val - 7, by omega⟩
    rw [Finset.sum_eq_single c₀]
    · have heq : s.val = 7 + c₀.val := by simp [c₀]; omega
      simp only [heq, ↓reduceIte, one_smul]
      unfold eSymFree
      congr 1; exact Fin.ext heq
    · intro c _ hne
      have hne' : s.val ≠ 7 + c.val := fun e => hne (Fin.ext (by simp [c₀]; omega))
      simp [hne']
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Reduced tangential row `R_row m`: obtained from `T̃_m` by subtracting normal-row combinations. -/
def R_row (Ginv : Matrix (Fin 4) (Fin 4) S) (Ainv : Matrix (Fin 7) (Fin 7) S)
    (m : Fin 4) : SRow 4 S :=
  T_tilde P Ginv m -
    (∑ i : Fin 4, P.nextS i (N_comb P Ginv Ainv (symId i m))) -
    (∑ s : Fin 10, (slotMult s * Γ_S P Ginv m (slotPair s).1 (slotPair s).2) • N_comb P Ginv Ainv s)

/-- Order-0 coefficients of `F_S r` inside `R_row m`. -/
def R_coef0 (Ginv : Matrix (Fin 4) (Fin 4) S) (Ainv : Matrix (Fin 7) (Fin 7) S)
    (m : Fin 4) (r : Fin 11) : S :=
  T_coef P Ginv m r -
    (∑ i : Fin 4, P.D i (Ncomb_coef P Ginv Ainv (symId i m) r)) -
    (∑ s : Fin 10, slotMult s * Γ_S P Ginv m (slotPair s).1 (slotPair s).2 *
      Ncomb_coef P Ginv Ainv s r)

/-- Order-1 coefficients of `nextS i (F_S r)` inside `R_row m`. -/
def R_coef1 (Ginv : Matrix (Fin 4) (Fin 4) S) (Ainv : Matrix (Fin 7) (Fin 7) S)
    (m i : Fin 4) (r : Fin 11) : S :=
  -Ncomb_coef P Ginv Ainv (symId i m) r

/-- Explicit expansion of `R_row m` in terms of `F_S r` and `nextS i (F_S r)`. -/
lemma R_row_eq_sum_F_S (Ginv : Matrix (Fin 4) (Fin 4) S) (Ainv : Matrix (Fin 7) (Fin 7) S)
    (m : Fin 4) :
    R_row P Ginv Ainv m =
      (∑ r : Fin 11, R_coef0 P Ginv Ainv m r • P.F_S r) +
      (∑ r : Fin 11, ∑ i : Fin 4, R_coef1 P Ginv Ainv m i r • P.nextS i (P.F_S r)) := by
  unfold R_row T_tilde R_coef0 R_coef1
  simp_rw [N_comb_eq_sum_F_S, map_sum, nextS_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
  have h1 :
      (∑ i : Fin 4, ∑ r : Fin 11, P.D i (Ncomb_coef P Ginv Ainv (symId i m) r) • P.F_S r) =
      ∑ r : Fin 11, (∑ i : Fin 4, P.D i (Ncomb_coef P Ginv Ainv (symId i m) r)) • P.F_S r := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_smul.symm
  have h2 :
      (∑ i : Fin 4, ∑ r : Fin 11, Ncomb_coef P Ginv Ainv (symId i m) r • P.nextS i (P.F_S r)) =
      ∑ r : Fin 11, ∑ i : Fin 4, Ncomb_coef P Ginv Ainv (symId i m) r • P.nextS i (P.F_S r) :=
    Finset.sum_comm
  have h3 :
      (∑ s : Fin 10, ∑ r : Fin 11,
        (slotMult s * Γ_S P Ginv m (slotPair s).1 (slotPair s).2 * Ncomb_coef P Ginv Ainv s r) • P.F_S r) =
      ∑ r : Fin 11, (∑ s : Fin 10, slotMult s * Γ_S P Ginv m (slotPair s).1 (slotPair s).2 *
        Ncomb_coef P Ginv Ainv s r) • P.F_S r := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_smul.symm
  rw [h1, h2, h3]
  simp_rw [sub_smul, neg_smul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  abel

/-- Exact free-slot expression of `R_row m`: depends ONLY on the 3 free slots `eSymFree c`! -/
theorem R_row_eq {Ginv : Matrix (Fin 4) (Fin 4) S} {Ainv : Matrix (Fin 7) (Fin 7) S}
    (hG : Ginv * G_S P = 1) (hA : Ainv * A_S P Ginv = 1) (m : Fin 4) :
    R_row P Ginv Ainv m =
      ∑ c : Fin 3,
        ((∑ i : Fin 4, B_S P Ginv Ainv (symId i m) c • P.nextS i (eSymFree c)) +
          C_S P Ginv Ainv m c • eSymFree c) := by
  unfold R_row
  rw [T_tilde_eq P hG m]
  have h1 :
      (∑ i : Fin 4, P.nextS i (eSym i m)) -
      (∑ i : Fin 4, P.nextS i (N_comb P Ginv Ainv (symId i m))) =
      ∑ c : Fin 3,
        ((∑ i : Fin 4, B_S P Ginv Ainv (symId i m) c • P.nextS i (eSymFree (S := S) c)) +
         (∑ i : Fin 4, P.D i (B_S P Ginv Ainv (symId i m) c)) • eSymFree (S := S) c) := by
    rw [← Finset.sum_sub_distrib]
    have hstep (i : Fin 4) :
        P.nextS i (eSym i m) - P.nextS i (N_comb P Ginv Ainv (symId i m)) =
        ∑ c : Fin 3,
          (B_S P Ginv Ainv (symId i m) c • P.nextS i (eSymFree (S := S) c) +
           P.D i (B_S P Ginv Ainv (symId i m) c) • eSymFree (S := S) c) := by
      rw [eSym_eq_eSymSlot, eSymSlot_eq_free_add_N_comb P hG hA (symId i m), map_add,
        add_sub_cancel_right, map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [nextS_smul, add_comm]
    simp_rw [hstep, Finset.sum_add_distrib]
    have ha :
        (∑ i : Fin 4, ∑ c : Fin 3, B_S P Ginv Ainv (symId i m) c • P.nextS i (eSymFree (S := S) c)) =
        ∑ c : Fin 3, ∑ i : Fin 4, B_S P Ginv Ainv (symId i m) c • P.nextS i (eSymFree (S := S) c) :=
      Finset.sum_comm
    have hb :
        (∑ i : Fin 4, ∑ c : Fin 3, P.D i (B_S P Ginv Ainv (symId i m) c) • eSymFree (S := S) c) =
        ∑ c : Fin 3, (∑ i : Fin 4, P.D i (B_S P Ginv Ainv (symId i m) c)) • eSymFree (S := S) c := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_smul.symm
    rw [ha, hb, ← Finset.sum_add_distrib]
  have h2 :
      (∑ s : Fin 10, (slotMult s * Γ_S P Ginv m (slotPair s).1 (slotPair s).2) • eSymSlot (S := S) s) -
      (∑ s : Fin 10, (slotMult s * Γ_S P Ginv m (slotPair s).1 (slotPair s).2) • N_comb P Ginv Ainv s) =
      ∑ c : Fin 3,
        (∑ s : Fin 10, slotMult s * Γ_S P Ginv m (slotPair s).1 (slotPair s).2 *
          B_S P Ginv Ainv s c) • eSymFree (S := S) c := by
    rw [← Finset.sum_sub_distrib]
    have hstep (s : Fin 10) :
        (slotMult s * Γ_S P Ginv m (slotPair s).1 (slotPair s).2) • eSymSlot (S := S) s -
        (slotMult s * Γ_S P Ginv m (slotPair s).1 (slotPair s).2) • N_comb P Ginv Ainv s =
        ∑ c : Fin 3,
          (slotMult s * Γ_S P Ginv m (slotPair s).1 (slotPair s).2 *
            B_S P Ginv Ainv s c) • eSymFree (S := S) c := by
      rw [eSymSlot_eq_free_add_N_comb P hG hA s, smul_add, add_sub_cancel_right, Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ => by rw [smul_smul]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_smul.symm
  have hsplit :
      ((∑ i : Fin 4, P.nextS i (eSym i m)) +
        ∑ s : Fin 10, (slotMult s * Γ_S P Ginv m (slotPair s).1 (slotPair s).2) • eSymSlot (S := S) s) -
      (∑ i : Fin 4, P.nextS i (N_comb P Ginv Ainv (symId i m))) -
      (∑ s : Fin 10, (slotMult s * Γ_S P Ginv m (slotPair s).1 (slotPair s).2) • N_comb P Ginv Ainv s) =
      ((∑ i : Fin 4, P.nextS i (eSym i m)) -
        ∑ i : Fin 4, P.nextS i (N_comb P Ginv Ainv (symId i m))) +
      ((∑ s : Fin 10, (slotMult s * Γ_S P Ginv m (slotPair s).1 (slotPair s).2) • eSymSlot (S := S) s) -
        ∑ s : Fin 10, (slotMult s * Γ_S P Ginv m (slotPair s).1 (slotPair s).2) • N_comb P Ginv Ainv s) := by
    abel
  rw [hsplit, h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold C_S
  rw [add_smul, add_assoc]

/-- The `5460 × 5460` reduced matrix `M_S` over `S` corresponding to `wordDS (miWord α) (R_row m)`. -/
def M_S (Ginv : Matrix (Fin 4) (Fin 4) S) (Ainv : Matrix (Fin 7) (Fin 7) S) :
    Matrix RowIdx ColIdx S :=
  Matrix.of fun row col =>
    let α := row.1.val
    let m := row.2
    let β := col.1.val
    let c := col.2
    (if ∀ k : Fin 4, β k ≤ α k then
      ((miChoose α β : ℕ) : S) * P.wordD (miWord (α - β)) (C_S P Ginv Ainv m c)
    else 0) +
    ∑ i : Fin 4,
      if 1 ≤ β i ∧ ∀ k : Fin 4, (β - unitMI i) k ≤ α k then
        ((miChoose α (β - unitMI i) : ℕ) : S) *
          P.wordD (miWord (α - (β - unitMI i))) (B_S P Ginv Ainv (symId i m) c)
      else 0

/-- **Master `SRow` Matrix Identity**: for every row `(α, m) : RowIdx`,
`wordDS (miWord α) (R_row m) = ∑ col : ColIdx, M_S (α, m) col • wordDS (miWord col.1) (eSymFree col.2)`. -/
theorem wordDS_R_row_eq {Ginv : Matrix (Fin 4) (Fin 4) S} {Ainv : Matrix (Fin 7) (Fin 7) S}
    (hG : Ginv * G_S P = 1) (hA : Ainv * A_S P Ginv = 1) (row : RowIdx) :
    P.wordDS (miWord row.1.val) (R_row P Ginv Ainv row.2) =
      ∑ col : ColIdx, M_S P Ginv Ainv row col • P.wordDS (miWord col.1.val) (eSymFree col.2) := by
  obtain ⟨⟨α, hα⟩, m⟩ := row
  rw [R_row_eq P hG hA m, map_sum]
  have hcol_split :
      (∑ col : ColIdx, M_S P Ginv Ainv (⟨α, hα⟩, m) col • P.wordDS (miWord col.1.val) (eSymFree col.2)) =
      ∑ c : Fin 3, ∑ β : LeMI 12,
        M_S P Ginv Ainv (⟨α, hα⟩, m) (β, c) • P.wordDS (miWord β.val) (eSymFree c) := by
    rw [Fintype.sum_prod_type_right]
  rw [hcol_split]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_add, map_sum, wordDS_miWord_smul]
  simp_rw [wordDS_miWord_smul, wordDS_nextS_miWord]
  have hC :
      (∑ β ∈ miLeFinset α, ((miChoose α β : ℕ) : S) •
        (P.wordD (miWord (α - β)) (C_S P Ginv Ainv m c) • P.wordDS (miWord β) (eSymFree c))) =
      ∑ β : LeMI 12,
        (if ∀ k : Fin 4, β.val k ≤ α k then
          ((miChoose α β.val : ℕ) : S) * P.wordD (miWord (α - β.val)) (C_S P Ginv Ainv m c)
        else 0) • P.wordDS (miWord β.val) (eSymFree c) := by
    simp_rw [ite_smul, zero_smul, ← Finset.sum_filter]
    refine Finset.sum_bij
      (fun β hβ => ⟨β, le_trans (miDeg_le_of_le (mem_miLeFinset.mp hβ)) (by omega)⟩)
      (fun β hβ => by simp [mem_miLeFinset.mp hβ])
      (fun β₁ _ β₂ _ h => congrArg Subtype.val h)
      (fun β hβ => ⟨β.val, mem_miLeFinset.mpr (Finset.mem_filter.mp hβ).2, Subtype.ext rfl⟩)
      (fun β _ => by rw [smul_smul])
  have hB (i : Fin 4) :
      (∑ γ ∈ miLeFinset α, ((miChoose α γ : ℕ) : S) •
        (P.wordD (miWord (α - γ)) (B_S P Ginv Ainv (symId i m) c) •
          P.wordDS (miWord (γ + unitMI i)) (eSymFree c))) =
      ∑ β : LeMI 12,
        (if 1 ≤ β.val i ∧ ∀ k : Fin 4, (β.val - unitMI i) k ≤ α k then
          ((miChoose α (β.val - unitMI i) : ℕ) : S) *
            P.wordD (miWord (α - (β.val - unitMI i))) (B_S P Ginv Ainv (symId i m) c)
        else 0) • P.wordDS (miWord β.val) (eSymFree c) := by
    simp_rw [ite_smul, zero_smul, ← Finset.sum_filter]
    refine Finset.sum_bij
      (fun γ hγ => ⟨γ + unitMI i, by
        rw [miDeg_add, miDeg_unitMI]
        have hle := miDeg_le_of_le (mem_miLeFinset.mp hγ)
        omega⟩)
      (fun γ hγ => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hsub : γ + unitMI i - unitMI i = γ := funext fun k => Nat.add_sub_cancel _ _
        refine ⟨?_, by rw [hsub]; exact mem_miLeFinset.mp hγ⟩
        change 1 ≤ γ i + unitMI i i
        simp [unitMI])
      (fun γ₁ _ γ₂ _ h => by
        have h' : γ₁ + unitMI i = γ₂ + unitMI i := congrArg Subtype.val h
        funext k
        exact Nat.add_right_cancel (congrFun h' k))
      (fun β hβ => by
        obtain ⟨h1, hle⟩ := (Finset.mem_filter.mp hβ).2
        refine ⟨β.val - unitMI i, mem_miLeFinset.mpr hle, Subtype.ext ?_⟩
        funext k
        change (β.val k - unitMI i k) + unitMI i k = β.val k
        by_cases hki : k = i
        · subst hki; simp [unitMI]; omega
        · simp [unitMI, hki])
      (fun γ _ => by
        have hsub : γ + unitMI i - unitMI i = γ := funext fun k => Nat.add_sub_cancel _ _
        dsimp only
        rw [hsub, smul_smul])
  rw [hC]
  simp_rw [hB]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  unfold M_S
  simp only [Matrix.of_apply, add_smul, Finset.sum_smul]

end SRealization

end SRowReduction

/-! ### 5. Exact `ℤ[1/6]` Algebraic Specialization at `z₀ = jet 14 mapStep7 0` -/

section Z6Specialization

/-- The exact coefficient ring `ℤ[1/6] = Localization.Away (6 : ℤ)`. -/
abbrev Z6 := Localization.Away (6 : ℤ)

/-- Multiplicative inverse of `6` in `ℤ[1/6]`. -/
def inv6_Z6 : Z6 := IsLocalization.Away.invSelf (6 : ℤ)

/-- Multiplicative inverse of `2` in `ℤ[1/6]`, defined as `3 * 6⁻¹`. -/
def inv2_Z6 : Z6 := (3 : Z6) * inv6_Z6

lemma six_mul_inv6_Z6 : (6 : Z6) * inv6_Z6 = 1 := by
  have h := IsLocalization.mk'_spec' (S := Z6) (M := Submonoid.powers (6 : ℤ))
    (1 : ℤ) ⟨6, Submonoid.mem_powers 6⟩
  simpa [inv6_Z6, IsLocalization.Away.invSelf, mul_comm] using h

lemma two_mul_inv2_Z6 : (2 : Z6) * inv2_Z6 = 1 := by
  unfold inv2_Z6
  calc (2 : Z6) * ((3 : Z6) * inv6_Z6) = (6 : Z6) * inv6_Z6 := by ring
    _ = 1 := six_mul_inv6_Z6

/-- Canonical injective ring homomorphism `ℤ[1/6] →+* ℝ`. -/
def phiReal : Z6 →+* ℝ :=
  IsLocalization.Away.lift (x := (6 : ℤ)) (g := Int.castRingHom ℝ)
    (isUnit_iff_ne_zero.mpr (by norm_num))

/-- Canonical reduction ring homomorphism `ℤ[1/6] →+* ZMod 19`. -/
def phi19 : Z6 →+* ZMod 19 :=
  IsLocalization.Away.lift (x := (6 : ℤ)) (g := Int.castRingHom (ZMod 19))
    (by decide : IsUnit (Int.castRingHom (ZMod 19) (6 : ℤ)))

lemma phiReal_inv6 : phiReal inv6_Z6 = 1 / 6 := by
  have h : (6 : ℝ) * phiReal inv6_Z6 = 1 := by
    have h6 := congrArg phiReal six_mul_inv6_Z6
    simpa [map_mul, map_ofNat, map_one] using h6
  linarith

lemma phiReal_inv2 : phiReal inv2_Z6 = 1 / 2 := by
  have h : (2 : ℝ) * phiReal inv2_Z6 = 1 := by
    have h2 := congrArg phiReal two_mul_inv2_Z6
    simpa [map_mul, map_ofNat, map_one] using h2
  linarith

lemma phi19_inv6 : phi19 inv6_Z6 = (16 : ZMod 19) := by
  have h6 : (6 : ZMod 19) * phi19 inv6_Z6 = 1 := by
    have h := congrArg phi19 six_mul_inv6_Z6
    simpa [map_mul, map_ofNat, map_one] using h
  calc phi19 inv6_Z6 = ((16 : ZMod 19) * 6) * phi19 inv6_Z6 := by
        have : (16 : ZMod 19) * 6 = 1 := by decide
        rw [this, one_mul]
    _ = 16 * (6 * phi19 inv6_Z6) := by ring
    _ = 16 := by rw [h6, mul_one]

lemma phi19_inv2 : phi19 inv2_Z6 = (10 : ZMod 19) := by
  unfold inv2_Z6
  rw [map_mul, map_ofNat, phi19_inv6]
  decide

theorem phiReal_injective : Function.Injective phiReal := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨a, ⟨s, k, rfl⟩⟩, hmk⟩ := IsLocalization.mk'_surjective (Submonoid.powers (6 : ℤ)) x
  have hmul : x * (6 : Z6) ^ k = algebraMap ℤ Z6 a := by
    rw [← hmk]
    have hspec := IsLocalization.mk'_spec' (S := Z6) (M := Submonoid.powers (6 : ℤ))
      a ⟨(6 : ℤ) ^ k, ⟨k, rfl⟩⟩
    simpa [mul_comm, map_pow] using hspec
  have hreal : (a : ℝ) = 0 := by
    have h := congrArg phiReal hmul
    rw [map_mul, map_pow, hx, zero_mul] at h
    have halg : phiReal (algebraMap ℤ Z6 a) = (a : ℝ) := by
      simp [phiReal]
    rw [halg] at h
    exact h.symm
  have ha : a = 0 := Int.cast_eq_zero.mp hreal
  subst ha
  rw [map_zero] at hmul
  calc x = x * ((6 : Z6) * inv6_Z6) ^ k := by rw [six_mul_inv6_Z6, one_pow, mul_one]
    _ = (x * (6 : Z6) ^ k) * inv6_Z6 ^ k := by rw [mul_pow, mul_assoc]
    _ = 0 := by rw [hmul, zero_mul]

/-- First 4 coordinates of the 7 integer covectors (`cov1Int`–`cov7Int`). -/
def covInitInt : Fin 7 → Fin 4 → ℤ
  | 0 => ![1, 1, 0, 0]
  | 1 => ![2, 1, -1, 1]
  | 2 => ![2, -1, -1, -1]
  | 3 => ![2, 1, -1, -1]
  | 4 => ![2, -1, 1, 0]
  | 5 => ![2, 0, 1, 1]
  | 6 => ![2, -1, -1, 0]

/-- Exact integer `7 × 7` normal pivot matrix `A_0` at `x = 0`. -/
def A0_int : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of fun a s =>
    let sp : Fin 10 := ⟨s.val, by omega⟩
    (slotMultNat sp : ℤ) * covInitInt a (slotPair sp).1 * covInitInt a (slotPair sp).2

/-- Exact integer numerator matrix `144 * A_0⁻¹` (`144 = 6^2 * 2^2`). -/
def A0_inv144_int : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of ![
    ![-16,   0,  12,  12,  -4,  24,  -4],
    ![ 16,   0,   6,   6, -14,  12, -14],
    ![ 16,  -9,   6,  -3,   4,  12, -14],
    ![  0,   9, -18,  -9,   0,   0,  18],
    ![128,   0, -24, -24,  32, -48,  32],
    ![ 32, -18,  12,  -6, -28,  24,   8],
    ![  0,  18,  36, -18,   0,   0, -36]
  ]

lemma A0_int_mul_inv144 : A0_int * A0_inv144_int = (144 : ℤ) • (1 : Matrix (Fin 7) (Fin 7) ℤ) := by
  decide

lemma A0_inv144_mul_int : A0_inv144_int * A0_int = (144 : ℤ) • (1 : Matrix (Fin 7) (Fin 7) ℤ) := by
  decide

/-- Inverse of `144` in `ℤ[1/6]`. -/
def inv144_Z6 : Z6 := inv6_Z6 ^ 2 * inv2_Z6 ^ 2

lemma mul_inv144_Z6 : (144 : Z6) * inv144_Z6 = 1 := by
  unfold inv144_Z6
  calc (144 : Z6) * (inv6_Z6 ^ 2 * inv2_Z6 ^ 2)
      = ((6 : Z6) * inv6_Z6) ^ 2 * ((2 : Z6) * inv2_Z6) ^ 2 := by ring
    _ = 1 := by rw [six_mul_inv6_Z6, two_mul_inv2_Z6]; ring

/-- Exact inverse of `A_0` in `Matrix (Fin 7) (Fin 7) Z6`. -/
def A0inv_Z6 : Matrix (Fin 7) (Fin 7) Z6 :=
  inv144_Z6 • A0_inv144_int.map (Int.cast : ℤ → Z6)

lemma A0_Z6_mul_A0inv_Z6 :
    A0_int.map (Int.cast : ℤ → Z6) * A0inv_Z6 = 1 := by
  ext i j
  have hmul := congrFun (congrFun A0_int_mul_inv144 i) j
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hmul
  have hZ6 := congrArg (Int.cast : ℤ → Z6) hmul
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_ofNat] at hZ6
  simp only [A0inv_Z6, Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    Matrix.one_apply]
  calc (∑ k : Fin 7, (A0_int i k : Z6) * (inv144_Z6 * (A0_inv144_int k j : Z6)))
      = inv144_Z6 * ∑ k : Fin 7, (A0_int i k : Z6) * (A0_inv144_int k j : Z6) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    _ = inv144_Z6 * ((144 : Z6) * ((if i = j then (1 : ℤ) else (0 : ℤ)) : ℤ)) := by rw [hZ6]
    _ = (144 : Z6) * inv144_Z6 * ((if i = j then (1 : ℤ) else (0 : ℤ)) : ℤ) := by ring
    _ = if i = j then 1 else 0 := by rw [mul_inv144_Z6, one_mul]; split_ifs <;> simp

lemma A0inv_Z6_mul_A0_Z6 :
    A0inv_Z6 * A0_int.map (Int.cast : ℤ → Z6) = 1 := by
  ext i j
  have hmul := congrFun (congrFun A0_inv144_mul_int i) j
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hmul
  have hZ6 := congrArg (Int.cast : ℤ → Z6) hmul
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_ofNat] at hZ6
  simp only [A0inv_Z6, Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    Matrix.one_apply]
  calc (∑ k : Fin 7, (inv144_Z6 * (A0_inv144_int i k : Z6)) * (A0_int k j : Z6))
      = inv144_Z6 * ∑ k : Fin 7, (A0_inv144_int i k : Z6) * (A0_int k j : Z6) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    _ = inv144_Z6 * ((144 : Z6) * ((if i = j then (1 : ℤ) else (0 : ℤ)) : ℤ)) := by rw [hZ6]
    _ = (144 : Z6) * inv144_Z6 * ((if i = j then (1 : ℤ) else (0 : ℤ)) : ℤ) := by ring
    _ = if i = j then 1 else 0 := by rw [mul_inv144_Z6, one_mul]; split_ifs <;> simp

/-! #### Vanishing-Order Proof for Constant Terms of `A_poly` -/

section PolyOrder

variable {K : Type*} [CommRing K]

/-- A multivariate polynomial vanishes to order `k` at `0` if every coefficient of total degree `< k` is `0`. -/
def VanishesOrder (k : ℕ) (P : MvPolynomial (Fin 4) K) : Prop :=
  ∀ α : Fin 4 →₀ ℕ, (∑ i : Fin 4, α i) < k → P.coeff α = 0

lemma vanishesOrder_zero (k : ℕ) : VanishesOrder (K := K) k 0 := by
  intro α _; simp

lemma vanishesOrder_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {P : MvPolynomial (Fin 4) K}
    (hP : VanishesOrder k₂ P) : VanishesOrder k₁ P :=
  fun α hα => hP α (lt_of_lt_of_le hα h)

lemma vanishesOrder_add {k : ℕ} {P Q : MvPolynomial (Fin 4) K}
    (hP : VanishesOrder k P) (hQ : VanishesOrder k Q) : VanishesOrder k (P + Q) := by
  intro α hα
  rw [AddMonoidAlgebra.coeff_add, add_apply]
  change P.coeff α + Q.coeff α = 0
  rw [hP α hα, hQ α hα, add_zero]

lemma vanishesOrder_sub {k : ℕ} {P Q : MvPolynomial (Fin 4) K}
    (hP : VanishesOrder k P) (hQ : VanishesOrder k Q) : VanishesOrder k (P - Q) := by
  intro α hα
  rw [AddMonoidAlgebra.coeff_sub, sub_apply]
  change P.coeff α - Q.coeff α = 0
  rw [hP α hα, hQ α hα, sub_zero]

lemma vanishesOrder_C_mul {k : ℕ} (c : K) {P : MvPolynomial (Fin 4) K}
    (hP : VanishesOrder k P) : VanishesOrder k (MvPolynomial.C c * P) := by
  intro α hα; rw [MvPolynomial.coeff_C_mul, hP α hα, mul_zero]

lemma vanishesOrder_sum {ι : Type*} (s : Finset ι) {k : ℕ} (f : ι → MvPolynomial (Fin 4) K)
    (hf : ∀ i ∈ s, VanishesOrder k (f i)) : VanishesOrder k (∑ i ∈ s, f i) := by
  intro α hα
  rw [MvPolynomial.coeff_sum]
  exact Finset.sum_eq_zero fun i hi => hf i hi α hα

lemma vanishesOrder_X (i : Fin 4) : VanishesOrder (K := K) 1 (MvPolynomial.X i) := by
  intro α hα
  have hα0 : α = 0 := by
    ext j
    have hj : α j ≤ ∑ t : Fin 4, α t :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h0 : α j = 0 := by omega
    simpa using h0
  subst hα0
  exact MvPolynomial.coeff_zero_X i

lemma vanishesOrder_mul {k₁ k₂ : ℕ} {P Q : MvPolynomial (Fin 4) K}
    (hP : VanishesOrder k₁ P) (hQ : VanishesOrder k₂ Q) : VanishesOrder (k₁ + k₂) (P * Q) := by
  intro α hα
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hadd : p.1 + p.2 = α := Finset.mem_antidiagonal.mp hp
  have hsum : (∑ i : Fin 4, p.1 i) + (∑ i : Fin 4, p.2 i) = ∑ i : Fin 4, α i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrFun (congrArg DFunLike.coe hadd) i
  by_cases h1 : (∑ i : Fin 4, p.1 i) < k₁
  · rw [hP p.1 h1, zero_mul]
  · have h2 : (∑ i : Fin 4, p.2 i) < k₂ := by omega
    rw [hQ p.2 h2, mul_zero]

lemma vanishesOrder_pow {k : ℕ} (m : ℕ) {P : MvPolynomial (Fin 4) K}
    (hP : VanishesOrder k P) : VanishesOrder (m * k) (P ^ m) := by
  induction m with
  | zero => intro α hα; omega
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact vanishesOrder_mul ih hP

lemma vanishesOrder_pderiv {k : ℕ} (i : Fin 4) {P : MvPolynomial (Fin 4) K}
    (hP : VanishesOrder (k + 1) P) : VanishesOrder k (MvPolynomial.pderiv i P) := by
  intro α hα
  rw [MvPolynomial.coeff_pderiv]
  let β : Fin 4 →₀ ℕ := α + Finsupp.single i 1
  have hdeg : (∑ j : Fin 4, β j) < k + 1 := by
    have hsum : (∑ j : Fin 4, β j) = (∑ j : Fin 4, α j) + 1 := by
      simp [β, Finset.sum_add_distrib, Finsupp.single_apply]
    omega
  change P.coeff β * ((α i : K) + 1) = 0
  rw [hP β hdeg, zero_mul]

/-- Linear form `∑_{i=0}^3 covInitInt a i * X_i`. -/
def linPoly (K : Type*) [CommRing K] (a : Fin 7) : MvPolynomial (Fin 4) K :=
  ∑ i : Fin 4, MvPolynomial.C (covInitInt a i : K) * MvPolynomial.X i

lemma vanishesOrder_linPoly (a : Fin 7) : VanishesOrder (K := K) 1 (linPoly K a) :=
  vanishesOrder_sum Finset.univ _ fun i _ => vanishesOrder_C_mul _ (vanishesOrder_X i)

/-- Single null step preserves the degree-2 expansion of all prior coordinates and sets the
new coordinate's degree-2 expansion to `inv2 * (linPoly)^2`. -/
lemma nullStepPoly_vanishesOrder (inv2 inv6 : K) {m : ℕ} (l : Fin (m + 1) → ℤ)
    (X : Fin (m + 1) → MvPolynomial (Fin 4) K)
    (lin : MvPolynomial (Fin 4) K)
    (hlin1 : VanishesOrder 1 lin)
    (hz_lin : VanishesOrder 2 ((∑ r : Fin (m + 1), MvPolynomial.C (l r : K) * X r) - lin)) :
    (∀ r : Fin (m + 1), VanishesOrder 3 (nullStepPoly inv2 inv6 l X r.castSucc - X r)) ∧
    VanishesOrder 3 (nullStepPoly inv2 inv6 l X (Fin.last (m + 1)) - MvPolynomial.C inv2 * lin ^ 2) := by
  let z := ∑ r : Fin (m + 1), MvPolynomial.C (l r : K) * X r
  have hz1 : VanishesOrder 1 z := by
    have heq : z = (z - lin) + lin := by ring
    rw [heq]
    exact vanishesOrder_add (vanishesOrder_mono (by omega) hz_lin) hlin1
  have hz3 : VanishesOrder 3 (z ^ 3) := vanishesOrder_pow 3 hz1
  constructor
  · intro r
    have heq : nullStepPoly inv2 inv6 l X r.castSucc - X r =
        MvPolynomial.C (-(inv6 * ((timeFirstSignInt m r * l r : ℤ) : K))) * z ^ 3 := by
      simp only [nullStepPoly, Fin.snoc_castSucc, map_neg]
      ring
    rw [heq]
    exact vanishesOrder_C_mul _ hz3
  · have heq : nullStepPoly inv2 inv6 l X (Fin.last (m + 1)) - MvPolynomial.C inv2 * lin ^ 2 =
        MvPolynomial.C inv2 * ((z - lin) * (z + lin)) := by
      simp only [nullStepPoly, Fin.snoc_last]
      ring
    rw [heq]
    exact vanishesOrder_C_mul _ (vanishesOrder_mul hz_lin (vanishesOrder_add hz1 hlin1))

/-- Inductive step lemma advancing the degree-2 Taylor invariant through one `nullStepPoly`. -/
lemma nullStepPoly_step_adv (inv2 inv6 : K) {m : ℕ} (hm : m < 7)
    (l : Fin (3 + m + 1) → ℤ) (X : Fin (3 + m + 1) → MvPolynomial (Fin 4) K)
    (hlin : ∀ i : Fin 4, VanishesOrder 3 (X ⟨i.val, by omega⟩ - MvPolynomial.X i))
    (hquad : ∀ j : Fin m, VanishesOrder 3
      (X ⟨4 + j.val, by omega⟩ - MvPolynomial.C inv2 * (linPoly K ⟨j.val, by omega⟩) ^ 2))
    (hl : ∀ i : Fin 4, l ⟨i.val, by omega⟩ = covInitInt ⟨m, hm⟩ i) :
    (∀ i : Fin 4, VanishesOrder 3
      (nullStepPoly (m := 3 + m) inv2 inv6 l X ⟨i.val, by omega⟩ - MvPolynomial.X i)) ∧
    (∀ j : Fin (m + 1), VanishesOrder 3
      (nullStepPoly (m := 3 + m) inv2 inv6 l X ⟨4 + j.val, by omega⟩ -
        MvPolynomial.C inv2 * (linPoly K ⟨j.val, by omega⟩) ^ 2)) := by
  have hq2 (j : Fin m) : VanishesOrder 2 (X ⟨4 + j.val, by omega⟩) := by
    have heq : X ⟨4 + j.val, by omega⟩ =
        (X ⟨4 + j.val, by omega⟩ - MvPolynomial.C inv2 * (linPoly K ⟨j.val, by omega⟩) ^ 2) +
        MvPolynomial.C inv2 * (linPoly K ⟨j.val, by omega⟩) ^ 2 := by ring
    rw [heq]
    exact vanishesOrder_add (vanishesOrder_mono (by omega) (hquad j))
      (vanishesOrder_C_mul _ (vanishesOrder_pow 2 (vanishesOrder_linPoly _)))
  have hz_lin : VanishesOrder 2
      ((∑ r : Fin (3 + m + 1), MvPolynomial.C (l r : K) * X r) - linPoly K ⟨m, hm⟩) := by
    have hsum_cast : (∑ r : Fin (3 + m + 1), MvPolynomial.C (l r : K) * X r) =
        ∑ r : Fin (4 + m), MvPolynomial.C (l ⟨r.val, by omega⟩ : K) * X ⟨r.val, by omega⟩ :=
      Fintype.sum_equiv (finCongr (by omega)) _ _ fun r => rfl
    rw [hsum_cast, Fin.sum_univ_add (a := 4) (b := m), linPoly]
    have hsplit :
        ((∑ i : Fin 4, MvPolynomial.C (l ⟨(Fin.castAdd m i).val, by omega⟩ : K) *
            X ⟨(Fin.castAdd m i).val, by omega⟩) +
          ∑ j : Fin m, MvPolynomial.C (l ⟨(Fin.natAdd 4 j).val, by omega⟩ : K) *
            X ⟨(Fin.natAdd 4 j).val, by omega⟩) -
          ∑ i : Fin 4, MvPolynomial.C (covInitInt ⟨m, hm⟩ i : K) * MvPolynomial.X i =
        (∑ i : Fin 4, MvPolynomial.C (covInitInt ⟨m, hm⟩ i : K) * (X ⟨i.val, by omega⟩ - MvPolynomial.X i)) +
          ∑ j : Fin m, MvPolynomial.C (l ⟨4 + j.val, by omega⟩ : K) * X ⟨4 + j.val, by omega⟩ := by
      have h1 :
          (∑ i : Fin 4, MvPolynomial.C (l ⟨(Fin.castAdd m i).val, by omega⟩ : K) *
              X ⟨(Fin.castAdd m i).val, by omega⟩) -
            ∑ i : Fin 4, MvPolynomial.C (covInitInt ⟨m, hm⟩ i : K) * MvPolynomial.X i =
          ∑ i : Fin 4, MvPolynomial.C (covInitInt ⟨m, hm⟩ i : K) * (X ⟨i.val, by omega⟩ - MvPolynomial.X i) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hidx : (⟨(Fin.castAdd m i).val, by omega⟩ : Fin (3 + m + 1)) = ⟨i.val, by omega⟩ := rfl
        rw [hidx, hl i, mul_sub]
      have h2 :
          (∑ j : Fin m, MvPolynomial.C (l ⟨(Fin.natAdd 4 j).val, by omega⟩ : K) *
            X ⟨(Fin.natAdd 4 j).val, by omega⟩) =
          ∑ j : Fin m, MvPolynomial.C (l ⟨4 + j.val, by omega⟩ : K) * X ⟨4 + j.val, by omega⟩ :=
        Finset.sum_congr rfl fun j _ => rfl
      rw [h2, ← h1]; abel
    rw [hsplit]
    exact vanishesOrder_add
      (vanishesOrder_sum Finset.univ _ fun i _ =>
        vanishesOrder_C_mul _ (vanishesOrder_mono (by omega) (hlin i)))
      (vanishesOrder_sum Finset.univ _ fun j _ => vanishesOrder_C_mul _ (hq2 j))
  have hs := nullStepPoly_vanishesOrder (m := 3 + m) inv2 inv6 l X (linPoly K ⟨m, hm⟩)
    (vanishesOrder_linPoly _) hz_lin
  constructor
  · intro i
    have hidx : (⟨i.val, by omega⟩ : Fin (3 + m + 2)) = (⟨i.val, by omega⟩ : Fin (3 + m + 1)).castSucc := rfl
    have heq : nullStepPoly (m := 3 + m) inv2 inv6 l X ⟨i.val, by omega⟩ - MvPolynomial.X i =
        (nullStepPoly (m := 3 + m) inv2 inv6 l X (⟨i.val, by omega⟩ : Fin (3 + m + 1)).castSucc -
          X ⟨i.val, by omega⟩) +
        (X ⟨i.val, by omega⟩ - MvPolynomial.X i) := by
      rw [hidx]; ring
    rw [heq]; exact vanishesOrder_add (hs.1 _) (hlin i)
  · intro j
    by_cases hj : j.val < m
    · have hidx : (⟨4 + j.val, by omega⟩ : Fin (3 + m + 2)) =
          (⟨4 + j.val, by omega⟩ : Fin (3 + m + 1)).castSucc := rfl
      have heq : nullStepPoly (m := 3 + m) inv2 inv6 l X ⟨4 + j.val, by omega⟩ -
            MvPolynomial.C inv2 * (linPoly K ⟨j.val, by omega⟩) ^ 2 =
          (nullStepPoly (m := 3 + m) inv2 inv6 l X (⟨4 + j.val, by omega⟩ : Fin (3 + m + 1)).castSucc -
            X ⟨4 + j.val, by omega⟩) +
          (X ⟨4 + j.val, by omega⟩ - MvPolynomial.C inv2 * (linPoly K ⟨j.val, by omega⟩) ^ 2) := by
        rw [hidx]; ring
      rw [heq]; exact vanishesOrder_add (hs.1 _) (hquad ⟨j.val, hj⟩)
    · have hjm : j.val = m := by omega
      have hidx : (⟨4 + j.val, by omega⟩ : Fin (3 + m + 2)) = Fin.last (3 + m + 1) :=
        Fin.ext (by dsimp; omega)
      have hidx7 : (⟨j.val, by omega⟩ : Fin 7) = ⟨m, hm⟩ := Fin.ext hjm
      rw [hidx, hidx7]; exact hs.2

/-- Degree-2 Taylor matching for all 7 appended coordinates of `mapStep7Poly`. -/
theorem mapStep7Poly_vanishesOrder_3 (inv2 inv6 : K) :
    (∀ i : Fin 4, VanishesOrder 3 (mapStep7Poly inv2 inv6 ⟨i.val, by omega⟩ - MvPolynomial.X i)) ∧
    (∀ a : Fin 7, VanishesOrder 3
      (mapStep7Poly inv2 inv6 ⟨4 + a.val, by omega⟩ - MvPolynomial.C inv2 * (linPoly K a) ^ 2)) := by
  have h0_lin : ∀ i : Fin 4, VanishesOrder 3 (mapStep0Poly K i - MvPolynomial.X i) := fun i => by
    simp [mapStep0Poly, vanishesOrder_zero]
  have h1 := nullStepPoly_step_adv (m := 0) inv2 inv6 (by omega) cov1Int (mapStep0Poly K)
    h0_lin (fun j => j.elim0) (by intro i; fin_cases i <;> rfl)
  have h2 := nullStepPoly_step_adv (m := 1) inv2 inv6 (by omega) cov2Int (mapStep1Poly inv2 inv6)
    h1.1 h1.2 (by intro i; fin_cases i <;> rfl)
  have h3 := nullStepPoly_step_adv (m := 2) inv2 inv6 (by omega) cov3Int (mapStep2Poly inv2 inv6)
    h2.1 h2.2 (by intro i; fin_cases i <;> rfl)
  have h4 := nullStepPoly_step_adv (m := 3) inv2 inv6 (by omega) cov4Int (mapStep3Poly inv2 inv6)
    h3.1 h3.2 (by intro i; fin_cases i <;> rfl)
  have h5 := nullStepPoly_step_adv (m := 4) inv2 inv6 (by omega) cov5Int (mapStep4Poly inv2 inv6)
    h4.1 h4.2 (by intro i; fin_cases i <;> rfl)
  have h6 := nullStepPoly_step_adv (m := 5) inv2 inv6 (by omega) cov6Int (mapStep5Poly inv2 inv6)
    h5.1 h5.2 (by intro i; fin_cases i <;> rfl)
  have h7 := nullStepPoly_step_adv (m := 6) inv2 inv6 (by omega) cov7Int (mapStep6Poly inv2 inv6)
    h6.1 h6.2 (by intro i; fin_cases i <;> rfl)
  exact ⟨h7.1, fun a => h7.2 a⟩

/-- Polynomial second derivative `∂_i ∂_j X_{4+a}` over any ring `K`. -/
def d2X_poly (K : Type*) [CommRing K] (inv2 inv6 : K) (a : Fin 7) (i j : Fin 4) :
    MvPolynomial (Fin 4) K :=
  MvPolynomial.pderiv i (MvPolynomial.pderiv j (mapStep7Poly inv2 inv6 ⟨4 + a.val, by omega⟩))

/-- Polynomial `7 × 7` pivot matrix `A_poly` over any ring `K`. -/
def A_poly (K : Type*) [CommRing K] (inv2 inv6 : K) (a s : Fin 7) : MvPolynomial (Fin 4) K :=
  let sp : Fin 10 := ⟨s.val, by omega⟩
  MvPolynomial.C (slotMult sp) * d2X_poly K inv2 inv6 a (slotPair sp).1 (slotPair sp).2

/-- Polynomial `7 × 3` free matrix `F_poly` over any ring `K`. -/
def F_poly (K : Type*) [CommRing K] (inv2 inv6 : K) (a : Fin 7) (c : Fin 3) : MvPolynomial (Fin 4) K :=
  let sf : Fin 10 := ⟨7 + c.val, by omega⟩
  MvPolynomial.C (slotMult sf) * d2X_poly K inv2 inv6 a (slotPair sf).1 (slotPair sf).2

lemma map_pderiv_eq {K₁ K₂ : Type*} [CommRing K₁] [CommRing K₂] (φ : K₁ →+* K₂)
    (i : Fin 4) (P : MvPolynomial (Fin 4) K₁) :
    MvPolynomial.map φ (MvPolynomial.pderiv i P) = MvPolynomial.pderiv i (MvPolynomial.map φ P) := by
  ext α
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_pderiv, map_mul, map_add, map_natCast, map_one]

lemma map_A_poly {K₁ K₂ : Type*} [CommRing K₁] [CommRing K₂] (φ : K₁ →+* K₂)
    (inv2 inv6 : K₁) (a s : Fin 7) :
    MvPolynomial.map φ (A_poly K₁ inv2 inv6 a s) = A_poly K₂ (φ inv2) (φ inv6) a s := by
  unfold A_poly d2X_poly slotMult
  rw [map_mul, MvPolynomial.map_C, map_natCast, map_pderiv_eq, map_pderiv_eq, map_mapStep7Poly]

lemma map_F_poly {K₁ K₂ : Type*} [CommRing K₁] [CommRing K₂] (φ : K₁ →+* K₂)
    (inv2 inv6 : K₁) (a : Fin 7) (c : Fin 3) :
    MvPolynomial.map φ (F_poly K₁ inv2 inv6 a c) = F_poly K₂ (φ inv2) (φ inv6) a c := by
  unfold F_poly d2X_poly slotMult
  rw [map_mul, MvPolynomial.map_C, map_natCast, map_pderiv_eq, map_pderiv_eq, map_mapStep7Poly]

lemma coeff_zero_d2X_poly {inv2 inv6 : K} (h2 : (2 : K) * inv2 = 1) (a : Fin 7) (i j : Fin 4) :
    (d2X_poly K inv2 inv6 a i j).coeff 0 = (covInitInt a i : K) * (covInitInt a j : K) := by
  have hv3 := (mapStep7Poly_vanishesOrder_3 inv2 inv6).2 a
  have hv1 := vanishesOrder_pderiv i (vanishesOrder_pderiv j hv3)
  have h0 : (MvPolynomial.pderiv i (MvPolynomial.pderiv j
      (mapStep7Poly inv2 inv6 ⟨4 + a.val, by omega⟩ - MvPolynomial.C inv2 * (linPoly K a) ^ 2))).coeff 0 = 0 :=
    hv1 0 (by simp)
  rw [map_sub, map_sub] at h0
  have h0' : (MvPolynomial.pderiv i (MvPolynomial.pderiv j
      (mapStep7Poly inv2 inv6 ⟨4 + a.val, by omega⟩))).coeff 0 =
      (MvPolynomial.pderiv i (MvPolynomial.pderiv j (MvPolynomial.C inv2 * (linPoly K a) ^ 2))).coeff 0 := by
    apply sub_eq_zero.mp
    simpa [AddMonoidAlgebra.coeff_sub] using h0
  rw [d2X_poly, h0']
  have hp_lin (k : Fin 4) : MvPolynomial.pderiv k (linPoly K a) = MvPolynomial.C (covInitInt a k : K) := by
    unfold linPoly
    rw [map_sum, Finset.sum_eq_single k]
    · rw [Derivation.leibniz, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_self,
        smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero]
    · intro t _ htk
      rw [Derivation.leibniz, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_of_ne htk,
        smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, add_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hsq : MvPolynomial.pderiv i (MvPolynomial.pderiv j (MvPolynomial.C inv2 * (linPoly K a) ^ 2)) =
      MvPolynomial.C ((2 : K) * inv2 * (covInitInt a i : K) * (covInitInt a j : K)) := by
    rw [sq, ← mul_assoc]
    simp only [Derivation.leibniz, MvPolynomial.pderiv_C, hp_lin, smul_eq_mul,
      mul_zero, zero_add, add_zero, map_add, map_mul, map_ofNat]
    ring
  rw [hsq, MvPolynomial.coeff_C]
  simp [h2]

lemma coeff_zero_A_poly {inv2 inv6 : K} (h2 : (2 : K) * inv2 = 1) (a s : Fin 7) :
    (A_poly K inv2 inv6 a s).coeff 0 = (A0_int a s : K) := by
  unfold A_poly A0_int slotMult
  rw [MvPolynomial.coeff_C_mul, coeff_zero_d2X_poly h2]
  simp [Matrix.of_apply, mul_assoc]

/-! #### Polymorphic Recursive Coefficients `b_alg`, `c_alg`, `M_alg` -/

/-- Recursive power-series coefficients `b_{s, c}(α)` of `B_{s, c}(x)` over any ring `K`
given `inv2, inv6 : K` and `A0inv : Matrix (Fin 7) (Fin 7) K`. -/
def b_alg (inv2 inv6 : K) (A0inv : Matrix (Fin 7) (Fin 7) K)
    (s : Fin 10) (c : Fin 3) (α : MI 4) : K :=
  if hs : s.val < 7 then
    -∑ a : Fin 7, A0inv ⟨s.val, hs⟩ a *
      ((F_poly K inv2 inv6 a c).coeff (miToFinsupp α) +
        ∑ s' : Fin 7, ∑ γ ∈ ((miLeFinset α).erase 0).attach,
          (A_poly K inv2 inv6 a s').coeff (miToFinsupp γ.val) *
            b_alg inv2 inv6 A0inv ⟨s'.val, by omega⟩ c (α - γ.val))
  else
    if s.val = 7 + c.val ∧ α = 0 then 1 else 0
termination_by miDeg α
decreasing_by
  have hmem := Finset.mem_erase.mp γ.property
  exact miDeg_sub_lt (mem_miLeFinset.mp hmem.2) hmem.1

lemma b_alg_free (inv2 inv6 : K) (A0inv : Matrix (Fin 7) (Fin 7) K)
    (c' c : Fin 3) (α : MI 4) :
    b_alg inv2 inv6 A0inv ⟨7 + c'.val, by omega⟩ c α =
      if c' = c ∧ α = 0 then 1 else 0 := by
  rw [b_alg]
  have hnot : ¬(7 + c'.val < 7) := by omega
  simp only [hnot, ↓reduceDIte]
  have hiff : (7 + c'.val = 7 + c.val ∧ α = 0) ↔ (c' = c ∧ α = 0) := by
    constructor <;> rintro ⟨h1, h2⟩
    · exact ⟨Fin.ext (by omega), h2⟩
    · exact ⟨by rw [h1], h2⟩
  by_cases h : c' = c ∧ α = 0
  · simp only [h]
  · simp only [h, mt hiff.mp h, ↓reduceIte]

lemma b_alg_pivot (inv2 inv6 : K) (A0inv : Matrix (Fin 7) (Fin 7) K)
    (s : Fin 7) (c : Fin 3) (α : MI 4) :
    b_alg inv2 inv6 A0inv ⟨s.val, by omega⟩ c α =
      -∑ a : Fin 7, A0inv s a *
        ((F_poly K inv2 inv6 a c).coeff (miToFinsupp α) +
          ∑ s' : Fin 7, ∑ γ ∈ (miLeFinset α).erase 0,
            (A_poly K inv2 inv6 a s').coeff (miToFinsupp γ) *
              b_alg inv2 inv6 A0inv ⟨s'.val, by omega⟩ c (α - γ)) := by
  rw [b_alg]
  simp only [Fin.is_lt, ↓reduceDIte]
  congr 1
  refine Finset.sum_congr rfl fun a _ => congrArg _ (congrArg _ (Finset.sum_congr rfl fun s' _ => ?_))
  exact Finset.sum_attach ((miLeFinset α).erase 0) fun γ =>
    (A_poly K inv2 inv6 a s').coeff (miToFinsupp γ) *
      b_alg inv2 inv6 A0inv ⟨s'.val, by omega⟩ c (α - γ)

/-- Ring-homomorphism naturality of `b_alg`. -/
theorem map_b_alg {K₁ K₂ : Type*} [CommRing K₁] [CommRing K₂] (φ : K₁ →+* K₂)
    (inv2 inv6 : K₁) (A0inv : Matrix (Fin 7) (Fin 7) K₁) (s : Fin 10) (c : Fin 3) (α : MI 4) :
    φ (b_alg inv2 inv6 A0inv s c α) = b_alg (φ inv2) (φ inv6) (A0inv.map φ) s c α := by
  induction hd : miDeg α using Nat.strong_induction_on generalizing α s with
  | ind d ih =>
    by_cases hs : s.val < 7
    · have hs_eq : s = ⟨s.val, by omega⟩ := rfl
      rw [b_alg_pivot (s := ⟨s.val, hs⟩), b_alg_pivot (s := ⟨s.val, hs⟩)]
      simp only [map_neg, map_sum, map_mul, map_add, Matrix.map_apply]
      congr 1
      refine Finset.sum_congr rfl fun a _ => congrArg _ (congrArg₂ (· + ·) ?_ ?_)
      · rw [← MvPolynomial.coeff_map, map_F_poly]
      · refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun γ hγ => ?_
        have hmem := Finset.mem_erase.mp hγ
        have hlt : miDeg (α - γ) < d := hd ▸ miDeg_sub_lt (mem_miLeFinset.mp hmem.2) hmem.1
        rw [← MvPolynomial.coeff_map, map_A_poly, ih (miDeg (α - γ)) hlt _ _ rfl]
    · have hs7 : 7 ≤ s.val := Nat.not_lt.mp hs
      let c' : Fin 3 := ⟨s.val - 7, by omega⟩
      have hseq : s = ⟨7 + c'.val, by omega⟩ := Fin.ext (by simp [c']; omega)
      rw [hseq, b_alg_free, b_alg_free]
      split_ifs <;> simp

/-- Uniqueness of the recursive power-series coefficients `b_alg`. -/
theorem b_alg_unique {inv2 inv6 : K} (h2 : (2 : K) * inv2 = 1)
    {A0inv : Matrix (Fin 7) (Fin 7) K}
    (hinv : A0inv * A0_int.map (Int.cast : ℤ → K) = 1)
    (b' : Fin 10 → Fin 3 → MI 4 → K)
    (hfree : ∀ (c' c : Fin 3) (α : MI 4),
      b' ⟨7 + c'.val, by omega⟩ c α = if c' = c ∧ α = 0 then 1 else 0)
    (heq : ∀ (a : Fin 7) (c : Fin 3) (α : MI 4),
      (∑ s : Fin 7, ∑ γ ∈ miLeFinset α,
        (A_poly K inv2 inv6 a s).coeff (miToFinsupp γ) * b' ⟨s.val, by omega⟩ c (α - γ)) +
        (F_poly K inv2 inv6 a c).coeff (miToFinsupp α) = 0)
    (s : Fin 10) (c : Fin 3) (α : MI 4) :
    b' s c α = b_alg inv2 inv6 A0inv s c α := by
  induction hd : miDeg α using Nat.strong_induction_on generalizing α s with
  | ind d ih =>
    by_cases hs : s.val < 7
    · let s0 : Fin 7 := ⟨s.val, hs⟩
      have hs_eq : s = ⟨s0.val, by omega⟩ := rfl
      rw [hs_eq, b_alg_pivot]
      have hsplit (a : Fin 7) :
          (∑ s' : Fin 7, (A0_int a s' : K) * b' ⟨s'.val, by omega⟩ c α) =
          -((F_poly K inv2 inv6 a c).coeff (miToFinsupp α) +
            ∑ s' : Fin 7, ∑ γ ∈ (miLeFinset α).erase 0,
              (A_poly K inv2 inv6 a s').coeff (miToFinsupp γ) *
                b_alg inv2 inv6 A0inv ⟨s'.val, by omega⟩ c (α - γ)) := by
        have h0 := heq a c α
        have hterm (s' : Fin 7) :
            (∑ γ ∈ miLeFinset α, (A_poly K inv2 inv6 a s').coeff (miToFinsupp γ) *
              b' ⟨s'.val, by omega⟩ c (α - γ)) =
            (A0_int a s' : K) * b' ⟨s'.val, by omega⟩ c α +
            ∑ γ ∈ (miLeFinset α).erase 0, (A_poly K inv2 inv6 a s').coeff (miToFinsupp γ) *
              b_alg inv2 inv6 A0inv ⟨s'.val, by omega⟩ c (α - γ) := by
          have h0mem : (0 : MI 4) ∈ miLeFinset α := mem_miLeFinset.mpr fun _ => Nat.zero_le _
          have hα0 : α - (0 : MI 4) = α := funext fun i => Nat.sub_zero (α i)
          rw [← Finset.add_sum_erase _ _ h0mem, miToFinsupp_zero, coeff_zero_A_poly h2, hα0]
          congr 1
          refine Finset.sum_congr rfl fun γ hγ => ?_
          have hmem := Finset.mem_erase.mp hγ
          have hlt : miDeg (α - γ) < d := hd ▸ miDeg_sub_lt (mem_miLeFinset.mp hmem.2) hmem.1
          rw [ih (miDeg (α - γ)) hlt _ _ rfl]
        simp_rw [hterm, Finset.sum_add_distrib] at h0
        calc (∑ s' : Fin 7, (A0_int a s' : K) * b' ⟨s'.val, by omega⟩ c α)
            = ((∑ s' : Fin 7, (A0_int a s' : K) * b' ⟨s'.val, by omega⟩ c α) +
                (∑ s' : Fin 7, ∑ γ ∈ (miLeFinset α).erase 0,
                  (A_poly K inv2 inv6 a s').coeff (miToFinsupp γ) *
                    b_alg inv2 inv6 A0inv ⟨s'.val, by omega⟩ c (α - γ)) +
                (F_poly K inv2 inv6 a c).coeff (miToFinsupp α)) -
              ((F_poly K inv2 inv6 a c).coeff (miToFinsupp α) +
                ∑ s' : Fin 7, ∑ γ ∈ (miLeFinset α).erase 0,
                  (A_poly K inv2 inv6 a s').coeff (miToFinsupp γ) *
                    b_alg inv2 inv6 A0inv ⟨s'.val, by omega⟩ c (α - γ)) := by ring
          _ = -((F_poly K inv2 inv6 a c).coeff (miToFinsupp α) +
                ∑ s' : Fin 7, ∑ γ ∈ (miLeFinset α).erase 0,
                  (A_poly K inv2 inv6 a s').coeff (miToFinsupp γ) *
                    b_alg inv2 inv6 A0inv ⟨s'.val, by omega⟩ c (α - γ)) := by rw [h0, zero_sub]
      calc b' ⟨s0.val, by omega⟩ c α
          = ∑ s' : Fin 7, (if s0 = s' then (1 : K) else 0) * b' ⟨s'.val, by omega⟩ c α := by
            rw [Finset.sum_eq_single s0]
            · simp
            · intro s' _ hne; simp [Ne.symm hne]
            · intro h; exact (h (Finset.mem_univ _)).elim
        _ = ∑ s' : Fin 7, (∑ a : Fin 7, A0inv s0 a * (A0_int a s' : K)) * b' ⟨s'.val, by omega⟩ c α := by
            refine Finset.sum_congr rfl fun s' _ => ?_
            have hm := congrFun (congrFun hinv s0) s'
            simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.map_apply] at hm
            rw [← hm]
        _ = ∑ a : Fin 7, A0inv s0 a * ∑ s' : Fin 7, (A0_int a s' : K) * b' ⟨s'.val, by omega⟩ c α := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s' _ => by ring
        _ = -∑ a : Fin 7, A0inv s0 a *
              ((F_poly K inv2 inv6 a c).coeff (miToFinsupp α) +
                ∑ s' : Fin 7, ∑ γ ∈ (miLeFinset α).erase 0,
                  (A_poly K inv2 inv6 a s').coeff (miToFinsupp γ) *
                    b_alg inv2 inv6 A0inv ⟨s'.val, by omega⟩ c (α - γ)) := by
            simp_rw [hsplit, mul_neg, Finset.sum_neg_distrib]
    · have hs7 : 7 ≤ s.val := Nat.not_lt.mp hs
      let c' : Fin 3 := ⟨s.val - 7, by omega⟩
      have hseq : s = ⟨7 + c'.val, by omega⟩ := Fin.ext (by simp [c']; omega)
      rw [hseq, hfree, b_alg_free]

/-- Algebraic divergence coefficients `c_{m, c}(α) = ∑_i (α_i + 1) * b_{symId i m, c}(α + e_i)`. -/
def c_alg (inv2 inv6 : K) (A0inv : Matrix (Fin 7) (Fin 7) K)
    (m : Fin 4) (c : Fin 3) (α : MI 4) : K :=
  ∑ i : Fin 4, ((α i + 1 : ℕ) : K) * b_alg inv2 inv6 A0inv (symId i m) c (α + unitMI i)

theorem map_c_alg {K₁ K₂ : Type*} [CommRing K₁] [CommRing K₂] (φ : K₁ →+* K₂)
    (inv2 inv6 : K₁) (A0inv : Matrix (Fin 7) (Fin 7) K₁) (m : Fin 4) (c : Fin 3) (α : MI 4) :
    φ (c_alg inv2 inv6 A0inv m c α) = c_alg (φ inv2) (φ inv6) (A0inv.map φ) m c α := by
  unfold c_alg
  simp only [map_sum, map_mul, map_natCast, map_b_alg]

/-- Algebraic `5460 × 5460` Taylor jet matrix `M_alg` over any ring `K`. -/
def M_alg (inv2 inv6 : K) (A0inv : Matrix (Fin 7) (Fin 7) K) : Matrix RowIdx ColIdx K :=
  Matrix.of fun row col =>
    let α := row.1.val
    let m := row.2
    let β := col.1.val
    let c := col.2
    (if ∀ k : Fin 4, β k ≤ α k then
      ((miFall α (α - β) : ℕ) : K) * c_alg inv2 inv6 A0inv m c (α - β)
    else 0) +
    ∑ i : Fin 4,
      if 1 ≤ β i ∧ ∀ k : Fin 4, (β - unitMI i) k ≤ α k then
        ((miFall α (α - (β - unitMI i)) : ℕ) : K) *
          b_alg inv2 inv6 A0inv (symId i m) c (α - (β - unitMI i))
      else 0

theorem map_M_alg {K₁ K₂ : Type*} [CommRing K₁] [CommRing K₂] (φ : K₁ →+* K₂)
    (inv2 inv6 : K₁) (A0inv : Matrix (Fin 7) (Fin 7) K₁) :
    (M_alg inv2 inv6 A0inv).map φ = M_alg (φ inv2) (φ inv6) (A0inv.map φ) := by
  ext row col
  unfold M_alg
  simp only [Matrix.map_apply, Matrix.of_apply, map_add, map_sum]
  congr 1
  · split_ifs
    · rw [map_mul, map_natCast, map_c_alg]
    · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · rw [map_mul, map_natCast, map_b_alg]
    · simp

end PolyOrder

/-! #### Exact Evaluation of `M_jet (jet 14 mapStep7 0)` -/

lemma reg_mul {n : ℕ} {f g : R n → ℝ} {x : R n} (hf : Reg f x) (hg : Reg g x) :
    Reg (fun y => f y * g y) x :=
  (hf.and hg).mono fun _ h => h.1.mul h.2

lemma wordPD_const_cons {n : ℕ} (i : Fin n) (l : List (Fin n)) (c : ℝ) (x : R n) :
    wordPD (i :: l) (fun _ : R n => c) x = 0 := by
  induction l generalizing i x with
  | nil =>
    change fderiv ℝ (fun _ : R n => c) x (basisVector i) = 0
    rw [fderiv_const_apply]; rfl
  | cons j l ih =>
    have h0 : wordPD (j :: l) (fun _ : R n => c) = fun _ => 0 := funext fun y => ih j y
    change fderiv ℝ (wordPD (j :: l) (fun _ : R n => c)) x (basisVector i) = 0
    rw [h0, fderiv_const_apply]; rfl

lemma wordPD_congr_nhds {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (l : List (Fin n)) {u v : R n → F} {z : R n} (h : u =ᶠ[𝓝 z] v) :
    wordPD l u z = wordPD l v z := by
  induction l generalizing z with
  | nil => exact h.eq_of_nhds
  | cons i l ih =>
    have h' : wordPD l u =ᶠ[𝓝 z] wordPD l v := by
      filter_upwards [eventually_eventually_nhds.mpr h] with w hw
      exact ih hw
    change fderiv ℝ (wordPD l u) z (basisVector i) = fderiv ℝ (wordPD l v) z (basisVector i)
    rw [h'.fderiv_eq]

/-- Coordinate partial derivative of an `MvPolynomial (Fin 4) ℝ` evaluation equals `pderiv` evaluation. -/
lemma wordPD_pderiv (P : MvPolynomial (Fin 4) ℝ) (i : Fin 4) (x : R 4) :
    wordPD [i] (fun w : R 4 => MvPolynomial.eval w P) x = MvPolynomial.eval x (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero]
    exact wordPD_const_cons i [] a x
  | add p q ihp ihq =>
    have hp : ContDiff ℝ ∞ (fun w : R 4 => MvPolynomial.eval w p) := by
      have he : (fun w : R 4 => MvPolynomial.eval w p) =
          fun w => ∑ α ∈ p.support, p.coeff α * ∏ j : Fin 4, (w j) ^ (α j) :=
        funext fun w => MvPolynomial.eval_eq' w p
      rw [he]
      exact ContDiff.sum fun α _ => contDiff_const.mul (contDiff_mono Finset.univ fun j => α j)
    have hq : ContDiff ℝ ∞ (fun w : R 4 => MvPolynomial.eval w q) := by
      have he : (fun w : R 4 => MvPolynomial.eval w q) =
          fun w => ∑ α ∈ q.support, q.coeff α * ∏ j : Fin 4, (w j) ^ (α j) :=
        funext fun w => MvPolynomial.eval_eq' w q
      rw [he]
      exact ContDiff.sum fun α _ => contDiff_const.mul (contDiff_mono Finset.univ fun j => α j)
    have hfun : (fun w : R 4 => MvPolynomial.eval w (p + q)) =
        fun w => MvPolynomial.eval w p + MvPolynomial.eval w q := funext fun w => map_add _ p q
    rw [hfun, wordPD_add [i] (Reg.of_global hp) (Reg.of_global hq), ihp, ihq, map_add, map_add]
  | mul_X p j ihp =>
    have hp : ContDiff ℝ ∞ (fun w : R 4 => MvPolynomial.eval w p) := by
      have he : (fun w : R 4 => MvPolynomial.eval w p) =
          fun w => ∑ α ∈ p.support, p.coeff α * ∏ k : Fin 4, (w k) ^ (α k) :=
        funext fun w => MvPolynomial.eval_eq' w p
      rw [he]
      exact ContDiff.sum fun α _ => contDiff_const.mul (contDiff_mono Finset.univ fun k => α k)
    have hfun : (fun w : R 4 => MvPolynomial.eval w (p * MvPolynomial.X j)) =
        fun w => MvPolynomial.eval w p * w j := funext fun w => by simp
    change fderiv ℝ (fun w : R 4 => MvPolynomial.eval w (p * MvPolynomial.X j)) x (basisVector i) = _
    rw [hfun]
    have hdj : DifferentiableAt ℝ (fun w : R 4 => w j) x :=
      (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) j (n := ∞)).contDiffAt.differentiableAt (by simp)
    rw [fderiv_fun_mul (hp.contDiffAt.differentiableAt (by simp)) hdj]
    have hfdj : fderiv ℝ (fun w : R 4 => w j) x = ContinuousLinearMap.proj j :=
      (ContinuousLinearMap.proj j : R 4 →L[ℝ] ℝ).hasFDerivAt.fderiv
    change MvPolynomial.eval x p * (fderiv ℝ (fun w : R 4 => w j) x (basisVector i)) +
        x j * wordPD [i] (fun w => MvPolynomial.eval w p) x = _
    rw [hfdj, ihp, Derivation.leibniz,
      map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.pderiv_X,
      ContinuousLinearMap.proj_apply]
    by_cases hij : j = i
    · subst hij; simp [basisVector, Pi.single_eq_same]
    · simp [basisVector, Pi.single_eq_of_ne hij]

/-- Single-coordinate Leibniz rule for `wordPD (List.replicate k i)` of a product. -/
lemma wordPD_replicate_mul {f g : R 4 → ℝ} {x : R 4} (hf : Reg f x) (hg : Reg g x)
    (i : Fin 4) (k : ℕ) :
    wordPD (List.replicate k i) (fun y => f y * g y) x =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * wordPD (List.replicate (k - j) i) f x *
          wordPD (List.replicate j i) g x := by
  induction k generalizing x with
  | zero => simp [wordPD]
  | succ k ih =>
    have heq : wordPD (List.replicate k i) (fun y => f y * g y) =ᶠ[𝓝 x]
        fun y => ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * wordPD (List.replicate (k - j) i) f y *
            wordPD (List.replicate j i) g y := by
      filter_upwards [eventually_eventually_nhds.mpr hf, eventually_eventually_nhds.mpr hg]
        with y hyf hyg
      exact ih hyf hyg
    rw [List.replicate_succ]
    change fderiv ℝ (wordPD (List.replicate k i) (fun y => f y * g y)) x (basisVector i) = _
    rw [heq.fderiv_eq]
    have hsum_reg (j : ℕ) :
        Reg (fun y => (k.choose j : ℝ) * wordPD (List.replicate (k - j) i) f y *
          wordPD (List.replicate j i) g y) x :=
      reg_mul (reg_mul (Reg.of_global contDiff_const) (reg_wordPD _ hf)) (reg_wordPD _ hg)
    have hpd_sum := wordPD_sum (Finset.range (k + 1)) [i]
      (fun j y => (k.choose j : ℝ) * wordPD (List.replicate (k - j) i) f y *
        wordPD (List.replicate j i) g y)
      (fun j _ => hsum_reg j)
    change wordPD [i] (fun y => ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * wordPD (List.replicate (k - j) i) f y *
          wordPD (List.replicate j i) g y) x = _
    rw [hpd_sum]
    have hstep (j : ℕ) :
        wordPD [i] (fun y => (k.choose j : ℝ) * wordPD (List.replicate (k - j) i) f y *
          wordPD (List.replicate j i) g y) x =
        (k.choose j : ℝ) * wordPD (List.replicate (k - j + 1) i) f x * wordPD (List.replicate j i) g x +
        (k.choose j : ℝ) * wordPD (List.replicate (k - j) i) f x * wordPD (List.replicate (j + 1) i) g x := by
      have hfun : (fun y => (k.choose j : ℝ) * wordPD (List.replicate (k - j) i) f y *
            wordPD (List.replicate j i) g y) =
          fun y => (k.choose j : ℝ) * (wordPD (List.replicate (k - j) i) f y *
            wordPD (List.replicate j i) g y) := funext fun y => by ring
      rw [hfun, wordPD_const_mul [i] _ (reg_mul (reg_wordPD _ hf) (reg_wordPD _ hg))]
      change (k.choose j : ℝ) * fderiv ℝ (fun y => wordPD (List.replicate (k - j) i) f y *
          wordPD (List.replicate j i) g y) x (basisVector i) = _
      rw [fderiv_fun_mul ((reg_wordPD _ hf).atPt.differentiableAt (by simp))
        ((reg_wordPD _ hg).atPt.differentiableAt (by simp))]
      change (k.choose j : ℝ) *
          (wordPD (List.replicate (k - j) i) f x * wordPD (i :: List.replicate j i) g x +
           wordPD (List.replicate j i) g x * wordPD (i :: List.replicate (k - j) i) f x) = _
      rw [← List.replicate_succ, ← List.replicate_succ]
      ring
    simp_rw [hstep, Finset.sum_add_distrib]
    have h1 :
        (∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * wordPD (List.replicate (k - j + 1) i) f x * wordPD (List.replicate j i) g x) =
        ∑ j ∈ Finset.range (k + 2),
          if j ≤ k then (k.choose j : ℝ) * wordPD (List.replicate (k + 1 - j) i) f x *
            wordPD (List.replicate j i) g x
          else 0 := by
      symm
      rw [Finset.sum_range_succ]
      simp only [show ¬(k + 1 ≤ k) by omega, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [hjk, ↓reduceIte, Nat.sub_add_comm hjk]
    have h2 :
        (∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * wordPD (List.replicate (k - j) i) f x * wordPD (List.replicate (j + 1) i) g x) =
        ∑ j ∈ Finset.range (k + 2),
          if 1 ≤ j then (k.choose (j - 1) : ℝ) * wordPD (List.replicate (k + 1 - j) i) f x *
            wordPD (List.replicate j i) g x
          else 0 := by
      symm
      rw [Finset.sum_range_succ']
      simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [show 1 ≤ j + 1 by omega, ↓reduceIte, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases j with _ | j
    · simp
    · by_cases hjk : j + 1 ≤ k
      · simp only [hjk, show 1 ≤ j + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
        rw [Nat.choose_succ_succ, Nat.cast_add]; ring
      · have hjeq : j = k := by omega
        subst hjeq
        simp [Nat.choose_self]

lemma wordPD_append {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (l₁ l₂ : List (Fin 4)) (f : R 4 → F) (x : R 4) :
    wordPD (l₁ ++ l₂) f x = wordPD l₁ (wordPD l₂ f) x := by
  induction l₁ generalizing x with
  | nil => rfl
  | cons i l₁ ih =>
    have heq : wordPD (l₁ ++ l₂) f = wordPD l₁ (wordPD l₂ f) := funext ih
    change fderiv ℝ (wordPD (l₁ ++ l₂) f) x (basisVector i) = _
    rw [heq]; rfl

/-- Full 4-variable Leibniz rule for `wordPD (miWord α)` of a smooth product. -/
lemma wordPD_miWord_mul {f g : R 4 → ℝ} {x : R 4} (hf : Reg f x) (hg : Reg g x) (α : MI 4) :
    wordPD (miWord α) (fun y => f y * g y) x =
      ∑ γ ∈ miLeFinset α,
        (miChoose α γ : ℝ) * wordPD (miWord γ) f x * wordPD (miWord (α - γ)) g x := by
  have hword (γ : MI 4) : miWord γ =
      List.replicate (γ 0) 0 ++ List.replicate (γ 1) 1 ++
      List.replicate (γ 2) 2 ++ List.replicate (γ 3) 3 := by
    simp [miWord, List.finRange, List.append_assoc]
  have h1 :
      wordPD (miWord α) (fun y => f y * g y) x =
      ∑ β ∈ miLeFinset α,
        (miChoose α β : ℝ) * wordPD (miWord (α - β)) f x * wordPD (miWord β) g x := by
    rw [hword α, wordPD_append, wordPD_append, wordPD_append]
    have h3 : wordPD (List.replicate (α 3) 3) (fun y => f y * g y) =ᶠ[𝓝 x]
        fun y => ∑ j₃ ∈ Finset.range (α 3 + 1),
          ((α 3).choose j₃ : ℝ) * (wordPD (List.replicate (α 3 - j₃) 3) f y *
            wordPD (List.replicate j₃ 3) g y) := by
      filter_upwards [eventually_eventually_nhds.mpr hf, eventually_eventually_nhds.mpr hg] with y hyf hyg
      rw [wordPD_replicate_mul hyf hyg]
      refine Finset.sum_congr rfl fun j₃ _ => by ring
    have h3' : wordPD (List.replicate (α 0) 0)
        (wordPD (List.replicate (α 1) 1)
          (wordPD (List.replicate (α 2) 2)
            (wordPD (List.replicate (α 3) 3) (fun y => f y * g y)))) x =
      wordPD (List.replicate (α 0) 0 ++ List.replicate (α 1) 1 ++ List.replicate (α 2) 2)
        (fun y => ∑ j₃ ∈ Finset.range (α 3 + 1),
          ((α 3).choose j₃ : ℝ) * (wordPD (List.replicate (α 3 - j₃) 3) f y *
            wordPD (List.replicate j₃ 3) g y)) x := by
      rw [← wordPD_append, ← wordPD_append]
      exact wordPD_congr_nhds _ h3
    rw [h3', wordPD_sum _ _ _ (fun j₃ _ =>
      reg_mul (Reg.of_global contDiff_const) (reg_mul (reg_wordPD _ hf) (reg_wordPD _ hg))), sum_miLeFinset]
    refine Finset.sum_congr rfl fun j₃ _ => ?_
    rw [wordPD_const_mul _ _ (reg_mul (reg_wordPD _ hf) (reg_wordPD _ hg)), wordPD_append, wordPD_append]
    have hf3 := reg_wordPD (List.replicate (α 3 - j₃) 3) hf
    have hg3 := reg_wordPD (List.replicate j₃ 3) hg
    have h2 : wordPD (List.replicate (α 2) 2)
        (fun y => wordPD (List.replicate (α 3 - j₃) 3) f y * wordPD (List.replicate j₃ 3) g y) =ᶠ[𝓝 x]
        fun y => ∑ j₂ ∈ Finset.range (α 2 + 1),
          ((α 2).choose j₂ : ℝ) * (wordPD (List.replicate (α 2 - j₂) 2) (wordPD (List.replicate (α 3 - j₃) 3) f) y *
            wordPD (List.replicate j₂ 2) (wordPD (List.replicate j₃ 3) g) y) := by
      filter_upwards [eventually_eventually_nhds.mpr hf3, eventually_eventually_nhds.mpr hg3] with y hyf hyg
      rw [wordPD_replicate_mul hyf hyg]
      refine Finset.sum_congr rfl fun j₂ _ => by ring
    rw [← wordPD_append, wordPD_congr_nhds _ h2, wordPD_sum _ _ _ (fun j₂ _ =>
      reg_mul (Reg.of_global contDiff_const) (reg_mul (reg_wordPD _ hf3) (reg_wordPD _ hg3))), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    rw [wordPD_const_mul _ _ (reg_mul (reg_wordPD _ hf3) (reg_wordPD _ hg3)), wordPD_append]
    have hf2 := reg_wordPD (List.replicate (α 2 - j₂) 2) hf3
    have hg2 := reg_wordPD (List.replicate j₂ 2) hg3
    have h1' : wordPD (List.replicate (α 1) 1)
        (fun y => wordPD (List.replicate (α 2 - j₂) 2) (wordPD (List.replicate (α 3 - j₃) 3) f) y *
          wordPD (List.replicate j₂ 2) (wordPD (List.replicate j₃ 3) g) y) =ᶠ[𝓝 x]
        fun y => ∑ j₁ ∈ Finset.range (α 1 + 1),
          ((α 1).choose j₁ : ℝ) *
            (wordPD (List.replicate (α 1 - j₁) 1) (wordPD (List.replicate (α 2 - j₂) 2) (wordPD (List.replicate (α 3 - j₃) 3) f)) y *
             wordPD (List.replicate j₁ 1) (wordPD (List.replicate j₂ 2) (wordPD (List.replicate j₃ 3) g)) y) := by
      filter_upwards [eventually_eventually_nhds.mpr hf2, eventually_eventually_nhds.mpr hg2] with y hyf hyg
      rw [wordPD_replicate_mul hyf hyg]
      refine Finset.sum_congr rfl fun j₁ _ => by ring
    rw [wordPD_congr_nhds _ h1', wordPD_sum _ _ _ (fun j₁ _ =>
      reg_mul (Reg.of_global contDiff_const) (reg_mul (reg_wordPD _ hf2) (reg_wordPD _ hg2))),
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [wordPD_const_mul _ _ (reg_mul (reg_wordPD _ hf2) (reg_wordPD _ hg2))]
    have hf1 := reg_wordPD (List.replicate (α 1 - j₁) 1) hf2
    have hg1 := reg_wordPD (List.replicate j₁ 1) hg2
    rw [wordPD_replicate_mul hf1 hg1, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₀ _ => ?_
    have hch :
        (miChoose α ![j₀, j₁, j₂, j₃] : ℝ) =
        ((α 0).choose j₀ : ℝ) * ((α 1).choose j₁ : ℝ) * ((α 2).choose j₂ : ℝ) * ((α 3).choose j₃ : ℝ) := by
      unfold miChoose; rw [Fin.prod_univ_four]; push_cast; ring
    rw [hch, hword (α - ![j₀, j₁, j₂, j₃]), hword ![j₀, j₁, j₂, j₃]]
    simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, wordPD_append]
    ring
  rw [h1]
  refine Finset.sum_nbij' (fun β => α - β) (fun γ => α - γ) ?_ ?_ ?_ ?_ ?_
  · intro β _; exact mem_miLeFinset.mpr fun i => Nat.sub_le _ _
  · intro γ _; exact mem_miLeFinset.mpr fun i => Nat.sub_le _ _
  · intro β hβ; funext i; exact Nat.sub_sub_self (mem_miLeFinset.mp hβ i)
  · intro γ hγ; funext i; exact Nat.sub_sub_self (mem_miLeFinset.mp hγ i)
  · intro β hβ
    have hle := mem_miLeFinset.mp hβ
    have hsub : α - (α - β) = β := funext fun i => Nat.sub_sub_self (hle i)
    rw [hsub, miChoose_symm hle]

/-- Along `mapStep7`, `G_jet` is identically the constant Minkowski metric `diag(-1, 1, 1, 1)`. -/
lemma G_jet_mapStep7 (y : R 4) :
    G_jet (jet 2 mapStep7 y) = Matrix.diagonal (timeFirstSign 3) := by
  ext m j
  unfold G_jet
  simp only [Matrix.of_apply, Matrix.diagonal_apply]
  have hreg : Reg mapStep7 y := Reg.of_global contDiff_mapStep7
  simp_rw [d1Jet_holonomic hreg]
  have hfd_coord (i : Fin 4) (r : Fin 11) :
      wordPD [i] (fun w => mapStep7 w r) y = fderiv ℝ mapStep7 y (basisVector i) r := by
    have hdiff (s : Fin 11) : DifferentiableAt ℝ (fun w => mapStep7 w s) y :=
      ((contDiff_apply ℝ (fun _ : Fin 11 => ℝ) s (n := ∞)).comp contDiff_mapStep7).contDiffAt.differentiableAt (by simp)
    have hpi : fderiv ℝ mapStep7 y = ContinuousLinearMap.pi fun s => fderiv ℝ (fun w => mapStep7 w s) y :=
      fderiv_pi hdiff
    rw [hpi]; rfl
  simp_rw [hfd_coord]
  have hiso := mapStep7_timeFirst_isometry y (basisVector m) (basisVector j)
  unfold timeFirstInner at hiso
  rw [hiso]
  rw [Finset.sum_eq_single m]
  · by_cases hmj : m = j
    · subst hmj; simp [basisVector]
    · simp [basisVector, hmj]
  · intro k _ hkm; simp [basisVector, Pi.single_eq_of_ne hkm]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

lemma det_G_jet_mapStep7 (y : R 4) : (G_jet (jet 2 mapStep7 y)).det = -1 := by
  rw [G_jet_mapStep7, Matrix.det_diagonal, Fin.prod_univ_four]
  simp [timeFirstSign]

/-- Along `mapStep7`, all Christoffel symbols vanish identically on `ℝ⁴`. -/
lemma Γ_jet_mapStep7 (y : R 4) (k i j : Fin 4) :
    Γ_jet (jet 2 mapStep7 y) k i j = 0 := by
  unfold Γ_jet Γ_low_jet
  have hreg : Reg mapStep7 y := Reg.of_global contDiff_mapStep7
  refine Finset.sum_eq_zero fun m _ => ?_
  have hzero :
      (∑ r : Fin 11, timeFirstSign 10 r * d2Jet (jet 2 mapStep7 y) i j r *
        d1Jet (jet 2 mapStep7 y) m r) = 0 := by
    simp_rw [d2Jet_holonomic hreg, d1Jet_holonomic hreg]
    exact mapStep7_christoffel_zero y i j m
  rw [hzero, mul_zero]

lemma A_jet_mapStep7_eq_eval (y : R 4) (a s : Fin 7) :
    A_jet (jet 2 mapStep7 y) a s = MvPolynomial.eval y (A_poly ℝ (1 / 2) (1 / 6) a s) := by
  unfold A_jet II_jet A_poly d2X_poly
  simp only [Matrix.of_apply, Γ_jet_mapStep7, zero_mul, Finset.sum_const_zero, sub_zero,
    map_mul, MvPolynomial.eval_C]
  congr 1
  have hreg : Reg mapStep7 y := Reg.of_global contDiff_mapStep7
  rw [d2Jet_holonomic hreg]
  have heq : (fun w => mapStep7 w ⟨4 + a.val, by omega⟩) =
      fun w => MvPolynomial.eval w (mapStep7Poly (1 / 2 : ℝ) (1 / 6 : ℝ) ⟨4 + a.val, by omega⟩) :=
    funext fun w => (eval_mapStep7Poly w _).symm
  rw [heq]
  have h1 : wordPD [(slotPair ⟨s.val, by omega⟩).2]
      (fun w => MvPolynomial.eval w (mapStep7Poly (1 / 2 : ℝ) (1 / 6 : ℝ) ⟨4 + a.val, by omega⟩)) =
      fun w => MvPolynomial.eval w (MvPolynomial.pderiv (slotPair ⟨s.val, by omega⟩).2
        (mapStep7Poly (1 / 2 : ℝ) (1 / 6 : ℝ) ⟨4 + a.val, by omega⟩)) :=
    funext fun w => wordPD_pderiv _ _ w
  change wordPD [(slotPair ⟨s.val, by omega⟩).1]
    (wordPD [(slotPair ⟨s.val, by omega⟩).2]
      (fun w => MvPolynomial.eval w (mapStep7Poly (1 / 2 : ℝ) (1 / 6 : ℝ) ⟨4 + a.val, by omega⟩))) y = _
  rw [h1]
  exact wordPD_pderiv _ _ y

lemma F_jet_mapStep7_eq_eval (y : R 4) (a : Fin 7) (c : Fin 3) :
    F_jet (jet 2 mapStep7 y) a c = MvPolynomial.eval y (F_poly ℝ (1 / 2) (1 / 6) a c) := by
  unfold F_jet II_jet F_poly d2X_poly
  simp only [Matrix.of_apply, Γ_jet_mapStep7, zero_mul, Finset.sum_const_zero, sub_zero,
    map_mul, MvPolynomial.eval_C]
  congr 1
  have hreg : Reg mapStep7 y := Reg.of_global contDiff_mapStep7
  rw [d2Jet_holonomic hreg]
  have heq : (fun w => mapStep7 w ⟨4 + a.val, by omega⟩) =
      fun w => MvPolynomial.eval w (mapStep7Poly (1 / 2 : ℝ) (1 / 6 : ℝ) ⟨4 + a.val, by omega⟩) :=
    funext fun w => (eval_mapStep7Poly w _).symm
  rw [heq]
  have h1 : wordPD [(slotPair ⟨7 + c.val, by omega⟩).2]
      (fun w => MvPolynomial.eval w (mapStep7Poly (1 / 2 : ℝ) (1 / 6 : ℝ) ⟨4 + a.val, by omega⟩)) =
      fun w => MvPolynomial.eval w (MvPolynomial.pderiv (slotPair ⟨7 + c.val, by omega⟩).2
        (mapStep7Poly (1 / 2 : ℝ) (1 / 6 : ℝ) ⟨4 + a.val, by omega⟩)) :=
    funext fun w => wordPD_pderiv _ _ w
  change wordPD [(slotPair ⟨7 + c.val, by omega⟩).1]
    (wordPD [(slotPair ⟨7 + c.val, by omega⟩).2]
      (fun w => MvPolynomial.eval w (mapStep7Poly (1 / 2 : ℝ) (1 / 6 : ℝ) ⟨4 + a.val, by omega⟩))) y = _
  rw [h1]
  exact wordPD_pderiv _ _ y

lemma A_jet_mapStep7_zero : A_jet (jet 2 mapStep7 0) = A0_int.map (Int.cast : ℤ → ℝ) := by
  ext a s
  rw [A_jet_mapStep7_eq_eval, Matrix.map_apply]
  have hev0 (P : MvPolynomial (Fin 4) ℝ) : MvPolynomial.eval (0 : R 4) P = P.coeff 0 := by
    rw [MvPolynomial.eval_eq']
    by_cases h0 : (0 : Fin 4 →₀ ℕ) ∈ P.support
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro α _ hne
        obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
          by_contra hall; push Not at hall; exact hne (Finsupp.ext hall)
        simp only [Pi.zero_apply]
        have hp : (∏ j : Fin 4, (0 : ℝ) ^ (α j)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
        rw [hp, mul_zero]
      · intro h; exact (h h0).elim
    · rw [MvPolynomial.notMem_support_iff.mp h0]
      refine Finset.sum_eq_zero fun α hα => ?_
      have hne : α ≠ 0 := fun h => h0 (h ▸ hα)
      obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (Finsupp.ext hall)
      simp only [Pi.zero_apply]
      have hp : (∏ j : Fin 4, (0 : ℝ) ^ (α j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
      rw [hp, mul_zero]
  rw [hev0, coeff_zero_A_poly (by norm_num)]

theorem jet2_mapStep7_zero_mem_U0_2 : jet 2 mapStep7 0 ∈ U0_2 := by
  refine ⟨?_, ?_⟩
  · rw [det_G_jet_mapStep7]; norm_num
  · rw [A_jet_mapStep7_zero]
    have hmul : A0_int.map (Int.cast : ℤ → ℝ) * A0inv_Z6.map phiReal = 1 := by
      ext i j
      have h := congrArg phiReal (congrFun (congrFun A0_Z6_mul_A0inv_Z6 i) j)
      simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.map_apply, map_sum, map_mul] using h
    intro hdet
    have h1 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, hdet, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1

theorem jet14_mapStep7_zero_mem_U0_14 : jet 14 mapStep7 0 ∈ U0_14 := by
  rw [U0_14_eq_preimage_U0_2]
  change symmTrim 2 12 (jet 14 mapStep7 0) ∈ U0_2
  rw [symmTrim_jet (Reg.of_global contDiff_mapStep7)]
  exact jet2_mapStep7_zero_mem_U0_2

/-- Exact match between `B_der (jet 14 mapStep7 0)` and `b_alg` over `ℤ[1/6]`. -/
theorem B_der_mapStep7_zero_eq (s : Fin 10) (c : Fin 3) {α : MI 4} (hα : miDeg α ≤ 12) :
    B_der (jet 14 mapStep7 0) s c α =
      (miFact α : ℝ) * phiReal (b_alg inv2_Z6 inv6_Z6 A0inv_Z6 s c α) := by
  have hreg7 : Reg mapStep7 0 := Reg.of_global contDiff_mapStep7
  have hmem2 : jet 2 mapStep7 0 ∈ U0_2 := jet2_mapStep7_zero_mem_U0_2
  have hcont2 : ContinuousAt (jet 2 mapStep7) 0 := (hreg7.jet_reg 2).atPt.continuousAt
  have hev_U0 : ∀ᶠ y in 𝓝 (0 : R 4), jet 2 mapStep7 y ∈ U0_2 :=
    hcont2.eventually (isOpen_U0_2.mem_nhds hmem2)
  have hB_reg (s' : Fin 10) (c' : Fin 3) :
      Reg (fun y => B_jet (jet 2 mapStep7 y) s' c') 0 := by
    filter_upwards [hreg7.jet_reg 2, hev_U0] with y hy hmem
    exact ((contDiffOn_B_jet s' c').contDiffAt (isOpen_U0_2.mem_nhds hmem)).comp y hy
  have hA_reg (a s' : Fin 7) : Reg (fun y => A_jet (jet 2 mapStep7 y) a s') 0 := by
    filter_upwards [hreg7.jet_reg 2, hev_U0] with y hy hmem
    exact ((contDiffOn_A_jet a s').contDiffAt (isOpen_G_det.mem_nhds hmem.1)).comp y hy
  let b' : Fin 10 → Fin 3 → MI 4 → ℝ := fun s' c' β =>
    (miFact β : ℝ)⁻¹ * wordPD (miWord β) (fun y => B_jet (jet 2 mapStep7 y) s' c') 0
  have hb'_eq : b' s c α = b_alg (1 / 2 : ℝ) (1 / 6 : ℝ) (A0inv_Z6.map phiReal) s c α := by
    have hinvR : A0inv_Z6.map phiReal * A0_int.map (Int.cast : ℤ → ℝ) = 1 := by
      ext i j
      have h := congrArg phiReal (congrFun (congrFun A0inv_Z6_mul_A0_Z6 i) j)
      simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.map_apply, map_sum, map_mul] using h
    refine b_alg_unique (by norm_num) hinvR b' ?_ ?_ s c α
    · intro c' c'' β
      have hfun : (fun y : R 4 => B_jet (jet 2 mapStep7 y) ⟨7 + c'.val, by omega⟩ c'') =
          fun _ => if c' = c'' then (1 : ℝ) else 0 := by
        funext y
        unfold B_jet
        have hnot : ¬(7 + c'.val < 7) := by omega
        simp only [hnot, ↓reduceDIte]
        by_cases h : c' = c''
        · subst h; simp
        · have hne : c'.val ≠ c''.val := fun e => h (Fin.ext e)
          simp [h, hne]
      dsimp only [b']
      rw [hfun]
      by_cases hβ : β = 0
      · subst hβ
        have hw : miWord (0 : MI 4) = [] := by simp [miWord, List.finRange]
        rw [hw]
        simp [wordPD, miFact]
      · have hlen_pos : 0 < (miWord β).length := by
          rw [miWord_length]
          by_contra h0
          push Not at h0
          have hβ0 : β = 0 := funext fun i => Nat.eq_zero_of_le_zero
            (le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) h0)
          exact hβ hβ0
        cases hwl : miWord β with
        | nil => simp [hwl] at hlen_pos
        | cons i l =>
          rw [wordPD_const_cons, mul_zero]
          simp [hβ]
    · intro a c'' β
      have hzero_fn : (fun y : R 4 =>
          (∑ s' : Fin 7, A_jet (jet 2 mapStep7 y) a s' * B_jet (jet 2 mapStep7 y) ⟨s'.val, by omega⟩ c'') +
          F_jet (jet 2 mapStep7 y) a c'') =ᶠ[𝓝 (0 : R 4)] fun _ => (0 : ℝ) := by
        filter_upwards [hev_U0] with y hy
        exact A_jet_mul_B_jet_add_F_jet hy a c''
      have hpd_zero : wordPD (miWord β)
          (fun y : R 4 =>
            (∑ s' : Fin 7, A_jet (jet 2 mapStep7 y) a s' * B_jet (jet 2 mapStep7 y) ⟨s'.val, by omega⟩ c'') +
            F_jet (jet 2 mapStep7 y) a c'') 0 = 0 := by
        rw [wordPD_congr_nhds (miWord β) hzero_fn, wordPD_zero]
      have hF_reg : Reg (fun y => F_jet (jet 2 mapStep7 y) a c'') 0 := by
        filter_upwards [hreg7.jet_reg 2, hev_U0] with y hy hmem
        exact ((contDiffOn_F_jet a c'').contDiffAt (isOpen_G_det.mem_nhds hmem.1)).comp y hy
      have hsum_reg : Reg (fun y => ∑ s' : Fin 7, A_jet (jet 2 mapStep7 y) a s' *
          B_jet (jet 2 mapStep7 y) ⟨s'.val, by omega⟩ c'') 0 := by
        have hall := (Finset.eventually_all (Finset.univ : Finset (Fin 7))).mpr
          fun s' _ => reg_mul (hA_reg a s') (hB_reg ⟨s'.val, by omega⟩ c'')
        filter_upwards [hall] with y hy
        exact ContDiffAt.sum fun s' _ => hy s' (Finset.mem_univ _)
      rw [wordPD_add _ hsum_reg hF_reg,
        wordPD_sum _ _ _ (fun s' _ => reg_mul (hA_reg a s') (hB_reg _ c''))] at hpd_zero
      have hF_eval : wordPD (miWord β) (fun y => F_jet (jet 2 mapStep7 y) a c'') 0 =
          (miFact β : ℝ) * (F_poly ℝ (1 / 2) (1 / 6) a c'').coeff (miToFinsupp β) := by
        have hfun : (fun y => F_jet (jet 2 mapStep7 y) a c'') =
            fun y => MvPolynomial.eval y (F_poly ℝ (1 / 2) (1 / 6) a c'') :=
          funext fun y => F_jet_mapStep7_eq_eval y a c''
        rw [hfun, wordPD_mvPoly_zero, wordOrder_miWord]; rfl
      have hA_eval (s' : Fin 7) (γ : MI 4) :
          wordPD (miWord γ) (fun y => A_jet (jet 2 mapStep7 y) a s') 0 =
            (miFact γ : ℝ) * (A_poly ℝ (1 / 2) (1 / 6) a s').coeff (miToFinsupp γ) := by
        have hfun : (fun y => A_jet (jet 2 mapStep7 y) a s') =
            fun y => MvPolynomial.eval y (A_poly ℝ (1 / 2) (1 / 6) a s') :=
          funext fun y => A_jet_mapStep7_eq_eval y a s'
        rw [hfun, wordPD_mvPoly_zero, wordOrder_miWord]; rfl
      have hprod_eval (s' : Fin 7) :
          wordPD (miWord β) (fun y => A_jet (jet 2 mapStep7 y) a s' *
            B_jet (jet 2 mapStep7 y) ⟨s'.val, by omega⟩ c'') 0 =
          (miFact β : ℝ) * ∑ γ ∈ miLeFinset β,
            (A_poly ℝ (1 / 2) (1 / 6) a s').coeff (miToFinsupp γ) * b' ⟨s'.val, by omega⟩ c'' (β - γ) := by
        rw [wordPD_miWord_mul (hA_reg a s') (hB_reg ⟨s'.val, by omega⟩ c'') β, Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ hγ => ?_
        have hle := mem_miLeFinset.mp hγ
        rw [hA_eval s' γ]
        dsimp only [b']
        have hfact_id : (miChoose β γ : ℝ) * (miFact γ : ℝ) * (miFact (β - γ) : ℝ) = (miFact β : ℝ) := by
          have hnat : miChoose β γ * miFact γ * miFact (β - γ) = miFact β := by
            unfold miChoose miFact
            rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun k _ => ?_
            have hk := hle k
            have hc := Nat.choose_mul_factorial_mul_factorial hk
            simpa [mul_assoc, mul_comm, mul_left_comm] using hc
          exact_mod_cast hnat
        have hne_sub : (miFact (β - γ) : ℝ) ≠ 0 := miFact_ne_zero (β - γ)
        field_simp [hne_sub]
        linear_combination (A_poly ℝ (1 / 2) (1 / 6) a s').coeff (miToFinsupp γ) *
          wordPD (miWord (β - γ)) (fun y => B_jet (jet 2 mapStep7 y) ⟨s'.val, by omega⟩ c'') 0 * hfact_id
      simp_rw [hprod_eval, hF_eval, ← Finset.mul_sum, ← mul_add] at hpd_zero
      exact (mul_eq_zero.mp hpd_zero).resolve_left (miFact_ne_zero β)
  have hBder : B_der (jet 14 mapStep7 0) s c α =
      wordPD (miWord α) (fun y => B_jet (jet 2 mapStep7 y) s c) 0 := by
    unfold B_der
    exact jetDeriv_eq_wordPD isOpen_U0_2 (contDiffOn_B_jet s c) hreg7 hmem2
      (by rw [miWord_length]; exact hα)
  rw [hBder]
  have hmap := map_b_alg phiReal inv2_Z6 inv6_Z6 A0inv_Z6 s c α
  rw [phiReal_inv2, phiReal_inv6] at hmap
  rw [hmap, ← hb'_eq]
  dsimp only [b']
  rw [← mul_assoc, mul_inv_cancel₀ (miFact_ne_zero α), one_mul]

/-- Exact match between `C_der (jet 14 mapStep7 0)` and `c_alg` over `ℤ[1/6]`. -/
theorem C_der_mapStep7_zero_eq (m : Fin 4) (c : Fin 3) {α : MI 4} (hα : miDeg α ≤ 11) :
    C_der (jet 14 mapStep7 0) m c α =
      (miFact α : ℝ) * phiReal (c_alg inv2_Z6 inv6_Z6 A0inv_Z6 m c α) := by
  have hreg7 : Reg mapStep7 0 := Reg.of_global contDiff_mapStep7
  have hmem2 : jet 2 mapStep7 0 ∈ U0_2 := jet2_mapStep7_zero_mem_U0_2
  have hmem3 : jet 3 mapStep7 0 ∈ U0_3 := by
    change symmTrim 2 1 (jet 3 mapStep7 0) ∈ U0_2
    rw [symmTrim_jet hreg7]; exact hmem2
  have hCder : C_der (jet 14 mapStep7 0) m c α =
      wordPD (miWord α) (fun y => C_jet (jet 3 mapStep7 y) m c) 0 := by
    unfold C_der
    exact jetDeriv_eq_wordPD isOpen_U0_3 (contDiffOn_C_jet m c) hreg7 hmem3
      (by rw [miWord_length]; exact hα)
  have hcont2 : ContinuousAt (jet 2 mapStep7) 0 := (hreg7.jet_reg 2).atPt.continuousAt
  have hev_U0 : ∀ᶠ y in 𝓝 (0 : R 4), jet 2 mapStep7 y ∈ U0_2 :=
    hcont2.eventually (isOpen_U0_2.mem_nhds hmem2)
  have hC_eq : (fun y => C_jet (jet 3 mapStep7 y) m c) =ᶠ[𝓝 (0 : R 4)]
      fun y => ∑ i : Fin 4, wordPD [i] (fun w => B_jet (jet 2 mapStep7 w) (symId i m) c) y := by
    filter_upwards [hev_U0] with y hy
    unfold C_jet
    have hregy : Reg mapStep7 y := Reg.of_global contDiff_mapStep7
    rw [symmTrim_jet hregy]
    simp_rw [Γ_jet_mapStep7, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact jetDeriv_eq_wordPD isOpen_U0_2 (contDiffOn_B_jet (symId i m) c) hregy hy (by simp)
  have hB_reg (s' : Fin 10) : Reg (fun y => B_jet (jet 2 mapStep7 y) s' c) 0 := by
    filter_upwards [hreg7.jet_reg 2, hev_U0] with y hy hmem
    exact ((contDiffOn_B_jet s' c).contDiffAt (isOpen_U0_2.mem_nhds hmem)).comp y hy
  rw [hCder, wordPD_congr_nhds _ hC_eq, wordPD_sum _ _ _ (fun i _ => reg_wordPD [i] (hB_reg (symId i m)))]
  unfold c_alg
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_natCast]
  have hperm : (miWord α ++ [i]).Perm (miWord (α + unitMI i)) := by
    apply List.perm_iff_count.mpr
    intro j
    rw [List.count_append, miWord_count, miWord_count]
    by_cases hji : j = i
    · subst hji; simp [unitMI]
    · simp [unitMI, hji, Ne.symm hji]
  have hstep : wordPD (miWord α) (wordPD [i] (fun w => B_jet (jet 2 mapStep7 w) (symId i m) c)) 0 =
      B_der (jet 14 mapStep7 0) (symId i m) c (α + unitMI i) := by
    rw [← wordPD_append, wordPD_perm hperm (hB_reg (symId i m))]
    unfold B_der
    exact (jetDeriv_eq_wordPD isOpen_U0_2 (contDiffOn_B_jet (symId i m) c) hreg7 hmem2
      (by rw [miWord_length]; change miDeg (α + unitMI i) ≤ 12; rw [miDeg_add, miDeg_unitMI]; omega)).symm
  rw [hstep, B_der_mapStep7_zero_eq _ _ (by rw [miDeg_add, miDeg_unitMI]; omega)]
  have hfact : (miFact (α + unitMI i) : ℝ) = (miFact α : ℝ) * ((α i + 1 : ℕ) : ℝ) := by
    have hnat : miFact (α + unitMI i) = miFact α * (α i + 1) := by
      unfold miFact
      rw [← Finset.mul_prod_erase Finset.univ (fun j => ((α + unitMI i) j).factorial) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun j => (α j).factorial) (Finset.mem_univ i)]
      have hrest : (∏ j ∈ Finset.univ.erase i, ((α + unitMI i) j).factorial) =
          ∏ j ∈ Finset.univ.erase i, (α j).factorial :=
        Finset.prod_congr rfl fun j hj => by
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [unitMI, hji]
      rw [hrest]
      have hi : (α + unitMI i) i = α i + 1 := by simp [unitMI]
      rw [hi, Nat.factorial_succ]
      ring
    exact_mod_cast hnat
  rw [hfact]
  ring

/-- **Exact Algebraic Specialization of `M_jet` at `z₀ = jet 14 mapStep7 0`**:
`M_jet (jet 14 mapStep7 0)` is the exact image under `phiReal : ℤ[1/6] →+* ℝ` of
`M_alg inv2_Z6 inv6_Z6 A0inv_Z6 : Matrix RowIdx ColIdx Z6`! -/
theorem M_jet_mapStep7_zero_eq :
    M_jet (jet 14 mapStep7 0) = (M_alg inv2_Z6 inv6_Z6 A0inv_Z6).map phiReal := by
  ext row col
  obtain ⟨⟨α, hα⟩, m⟩ := row
  obtain ⟨⟨β, hβ⟩, c⟩ := col
  unfold M_jet M_alg
  simp only [Matrix.map_apply, Matrix.of_apply, map_add, map_sum]
  congr 1
  · split_ifs with hle
    · have hdeg : miDeg (α - β) ≤ 11 :=
        le_trans (miDeg_le_of_le (β := α - β) (α := α) fun k => Nat.sub_le _ _) hα
      rw [C_der_mapStep7_zero_eq m c hdeg,
        map_mul, map_natCast, ← mul_assoc, ← Nat.cast_mul, ← miFall_eq_choose_mul_fact hle]
    · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hcond
    · have hdeg : miDeg (α - (β - unitMI i)) ≤ 12 :=
        le_trans (miDeg_le_of_le (β := α - (β - unitMI i)) (α := α) fun k => Nat.sub_le _ _) (by omega)
      rw [B_der_mapStep7_zero_eq (symId i m) c hdeg,
        map_mul, map_natCast, ← mul_assoc, ← Nat.cast_mul, ← miFall_eq_choose_mul_fact hcond.2]
    · simp

end Z6Specialization

end Gromov.LocalDecomp.SpacetimeGerm
end
