module

public import higher_order_pde.higher_isometric.all_dimensions.descent
public import higher_order_pde.higher_isometric.all_dimensions.statement
public import gromov.conormal
public import gromov.exceptional
public import gromov.curved.low_order
public import gromov.curved.avoids
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
Algebraic prime-avoidance and exclusion for the Gromov 73–74 (`l = 2`) multiplier ideal
`idealPsi2 n q` for ALL `n ≥ 1` and ALL `q > qThreshold n = s_{n,2} + s_{n,4}`:

1. Monomial bases and exact dimensions of `Homog L n d` and `PolyJet L n k` (`k ∈ {2, 3, 4}`).
2. Uniform differential defect bound `finrank L (relationsJet p k) ≤ B.card` under `Omit p B`.
3. Unconditional injectivity of the 2-jet map `twoJetMap_injective` (`2n ≤ s_{n,4} + 1`).
4. Polynomial non-vanishing on `{0..d}^n` and real non-roots in `ℝ^n`.
5. Conormal good-direction theorems `good_direction_4` and `good_direction_3`,
   iterated-Leibniz homogeneity transport `det_ne_zero_of_deriv_homog`,
   and low-order rank tests `rank_test_4` / `rank_test_3` via coordinate change along `g`.
6. Exhaustive exclusion across all active orders (`a ≥ 4`, `a = 3`, `a = 2`, `a ≤ 1`)
   via `psi2_descent_impossible`, yielding `idealAvoids_above` and `idealAvoids_two_nine`.
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPolynomial Module Matrix LinearMap
open Gromov Gromov.Jets Gromov.TwoJet Gromov.Universal Gromov.Conormal Gromov.Curved.Poly
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.HigherIsometric
open HigherOrderPDE.Waring (repT symOfTuple_repT slotFinsupp slotFinsupp_apply
  slotFinsupp_injective symDim_mono)

namespace HigherOrderPDE.HigherIsometric.AllDimensions

/-! ### 1. Monomial Bases, `PolyJet L n k`, and Dimension Identities -/

section PolyJetSpace

variable {n q : ℕ} {L : Type} [Field L]

/-- Multi-index degree `∑ i, α i` for `α : Fin n →₀ ℕ`, definitionally equal to `Finsupp.weight 1 α`. -/
abbrev miDeg (α : Fin n →₀ ℕ) : ℕ := Finsupp.weight (1 : Fin n → ℕ) α

lemma miDeg_eq_sum (α : Fin n →₀ ℕ) : miDeg α = ∑ i : Fin n, α i := by
  simp only [miDeg, Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one]
  exact Finsupp.sum_fintype α (fun _ c => c) (fun _ => rfl)

lemma miDeg_eq_degree (α : Fin n →₀ ℕ) : miDeg α = Finsupp.degree α := by
  rw [miDeg_eq_sum, Finsupp.degree]
  exact (Finsupp.sum_fintype α (fun _ c => c) (fun _ => rfl)).symm

lemma isHomog_monomial {d : ℕ} (α : Fin n →₀ ℕ) (c : L) (h : miDeg α = d) :
    (MvPolynomial.monomial α c).IsHomogeneous d := by
  intro β hβ
  rw [MvPolynomial.coeff_monomial] at hβ
  split_ifs at hβ with e
  · exact e ▸ h
  · exact absurd rfl hβ

lemma isHomog_pderiv {d : ℕ} (i : Fin n) {P : MvPolynomial (Fin n) L}
    (hP : P.IsHomogeneous (d + 1)) : (MvPolynomial.pderiv i P).IsHomogeneous d := by
  intro α hα
  rw [MvPolynomial.coeff_pderiv] at hα
  have hne : P.coeff (α + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul hα
  have hdeg : miDeg (α + Finsupp.single i 1) = d + 1 := hP hne
  change miDeg α = d
  rw [miDeg_eq_sum] at hdeg ⊢
  simp only [add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hdeg
  omega

lemma homogComponent_eq_self {d : ℕ} {P : MvPolynomial (Fin n) L}
    (hP : P.IsHomogeneous d) : MvPolynomial.homogeneousComponent d P = P := by
  ext α
  rw [MvPolynomial.coeff_homogeneousComponent, ← miDeg_eq_degree]
  by_cases h : miDeg α = d
  · simp [h]
  · simp only [h, ↓reduceIte]
    symm; by_contra hne; exact h (hP hne)

lemma homogComponent_eq_zero_of_ne {d e : ℕ} (hne : d ≠ e) {P : MvPolynomial (Fin n) L}
    (hP : P.IsHomogeneous e) : MvPolynomial.homogeneousComponent d P = 0 := by
  ext α
  rw [MvPolynomial.coeff_homogeneousComponent, ← miDeg_eq_degree, AddMonoidAlgebra.coeff_zero, zero_apply]
  split_ifs with h
  · by_contra hc; exact hne (h.symm.trans (hP hc))
  · rfl

lemma miDeg_slotFinsupp {d : ℕ} (t : SymSlotP n d) : miDeg (slotFinsupp t) = d := by
  rw [miDeg_eq_sum]
  simp only [slotFinsupp_apply]
  have hcard : (∑ i : Fin n, Multiset.count i t.val) = Multiset.card t.val := by
    rw [← Multiset.toFinset_sum_count_eq t.val]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    exact Multiset.count_eq_zero.mpr (by simpa [Multiset.mem_toFinset] using hi)
  rw [hcard, t.2]

/-- Inverse of `slotFinsupp`: any `α : Fin n →₀ ℕ` of degree `d` arises from a `SymSlotP n d`. -/
def finsuppToSlot {d : ℕ} (α : Fin n →₀ ℕ) (hα : miDeg α = d) : SymSlotP n d :=
  ⟨∑ i : Fin n, Multiset.replicate (α i) i, by
    rw [Multiset.card_sum]
    simp only [Multiset.card_replicate]
    rwa [← miDeg_eq_sum]⟩

lemma slotFinsupp_finsuppToSlot {d : ℕ} (α : Fin n →₀ ℕ) (hα : miDeg α = d) :
    slotFinsupp (finsuppToSlot α hα) = α := by
  ext i
  rw [slotFinsupp_apply]
  change Multiset.count i (∑ j : Fin n, Multiset.replicate (α j) j) = α i
  rw [Multiset.count_sum']
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  · intro j _ hji; simp [Multiset.count_replicate, hji]

lemma card_symSlotP (n d : ℕ) : Fintype.card (SymSlotP n d) = symDim n d := by
  unfold SymSlotP symDim
  rw [Sym.card_sym_eq_choose, Fintype.card_fin]

/-- Linear equivalence `(SymSlotP n d → L) ≃ₗ[L] Homog L n d`. -/
def homogEquiv (L : Type) [Field L] (n d : ℕ) : (SymSlotP n d → L) ≃ₗ[L] Homog L n d where
  toFun c := ⟨∑ t : SymSlotP n d, MvPolynomial.monomial (slotFinsupp t) (c t),
    MvPolynomial.IsHomogeneous.sum _ _ _ fun t _ =>
      isHomog_monomial (slotFinsupp t) (c t) (miDeg_slotFinsupp t)⟩
  map_add' c₁ c₂ := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' a c := by
    apply Subtype.ext
    simp only [SetLike.val_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
      Finset.smul_sum, MvPolynomial.smul_monomial, smul_eq_mul]
  invFun P t := P.1.coeff (slotFinsupp t)
  left_inv c := by
    ext t
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
    · simp
    · intro t' _ ht'; simp [(slotFinsupp_injective.ne ht').symm]
  right_inv P := by
    apply Subtype.ext
    ext α
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hα : miDeg α = d
    · let t := finsuppToSlot α hα
      rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
      · simp [t, slotFinsupp_finsuppToSlot α hα]
      · intro t' _ ht'
        have hne : α ≠ slotFinsupp t' := fun e => ht' (slotFinsupp_injective (e.symm.trans (slotFinsupp_finsuppToSlot α hα).symm))
        simp [hne]
    · have h0 : P.1.coeff α = 0 := by
        by_contra hne
        exact hα (P.2 hne)
      rw [h0]
      refine Finset.sum_eq_zero fun t _ => ?_
      have hne : α ≠ slotFinsupp t := fun e => hα (e.symm ▸ miDeg_slotFinsupp t)
      simp [hne]

instance instFiniteDimensionalHomog (L : Type) [Field L] (n d : ℕ) :
    FiniteDimensional L (Homog L n d) :=
  (homogEquiv L n d).finiteDimensional

lemma finrank_homog (L : Type) [Field L] (n d : ℕ) :
    Module.finrank L (Homog L n d) = symDim n d := by
  rw [← (homogEquiv L n d).finrank_eq, Module.finrank_pi, card_symSlotP]

lemma symDim_one (hn : 0 < n) : symDim n 1 = n := by
  unfold symDim
  rw [show n + 1 - 1 = n by omega, Nat.choose_one_right]

lemma two_mul_le_symDim_four_add_one (hn : 0 < n) : 2 * n ≤ symDim n 4 + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction m with
  | zero => decide
  | succ k ih =>
    have hstep : symDim (k + 2) 4 = symDim (k + 1) 4 + symDim (k + 2) 3 := by
      unfold symDim
      rw [show k + 2 + 4 - 1 = (k + 1 + 4 - 1) + 1 by omega, Nat.choose_succ_succ, add_comm]
    have h3 : 2 ≤ symDim (k + 2) 3 := by
      have h1 : symDim (k + 2) 1 ≤ symDim (k + 2) 3 := symDim_mono (by omega) (by omega)
      rw [symDim_one (by omega)] at h1
      omega
    simp only [Nat.succ_eq_add_one] at ih ⊢
    rw [show k + 1 + 1 = k + 2 by omega]
    omega

/-- Submodule of polynomials supported in homogeneous degrees `1..k`. -/
def PolyJet (L : Type) [Field L] (n k : ℕ) : Submodule L (MvPolynomial (Fin n) L) where
  carrier := {P | ∀ α ∈ P.support, 1 ≤ miDeg α ∧ miDeg α ≤ k}
  zero_mem' := by intro α hα; simp at hα
  add_mem' {P Q} hP hQ α hα := by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hα) with h | h
    · exact hP α h
    · exact hQ α h
  smul_mem' c {P} hP α hα := hP α (MvPolynomial.support_smul hα)

lemma mem_polyJet_of_isHomogeneous {k d : ℕ} (hd1 : 1 ≤ d) (hdk : d ≤ k)
    {P : MvPolynomial (Fin n) L} (hP : P.IsHomogeneous d) : P ∈ PolyJet L n k := by
  intro α hα
  have hdeg : miDeg α = d := hP (MvPolynomial.mem_support_iff.mp hα)
  omega

/-- Homogeneous degree-`d` component of a polynomial. -/
def homogPart (d : ℕ) (P : MvPolynomial (Fin n) L) : Homog L n d :=
  ⟨MvPolynomial.homogeneousComponent d P, MvPolynomial.homogeneousComponent_isHomogeneous d P⟩

lemma coeff_homogPart (d : ℕ) (P : MvPolynomial (Fin n) L) (α : Fin n →₀ ℕ) :
    (homogPart d P).1.coeff α = if miDeg α = d then P.coeff α else 0 := by
  unfold homogPart
  rw [miDeg_eq_degree]
  exact MvPolynomial.coeff_homogeneousComponent d P α

lemma polyJet_eq_sum_homogPart {k : ℕ} (u : PolyJet L n k) :
    u.1 = ∑ d ∈ Finset.Icc 1 k, (homogPart d u.1).1 := by
  ext α
  rw [MvPolynomial.coeff_sum]
  by_cases hα : α ∈ u.1.support
  · have hdeg := u.2 α hα
    rw [Finset.sum_eq_single_of_mem (miDeg α) (Finset.mem_Icc.mpr hdeg)]
    · rw [coeff_homogPart]; simp
    · intro d _ hne; rw [coeff_homogPart]; simp [Ne.symm hne]
  · have h0 : u.1.coeff α = 0 := MvPolynomial.notMem_support_iff.mp hα
    rw [h0]
    symm
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [coeff_homogPart, h0, ite_self]

/-- Finite monomial index type for `PolyJet L n k`: `Σ d : Fin k, SymSlotP n (d.1 + 1)`. -/
abbrev PolyJetIdx (n k : ℕ) := Σ d : Fin k, SymSlotP n (d.1 + 1)

def polyJetEquiv (L : Type) [Field L] (n k : ℕ) :
    (PolyJetIdx n k → L) ≃ₗ[L] PolyJet L n k where
  toFun c := ⟨∑ idx : PolyJetIdx n k, MvPolynomial.monomial (slotFinsupp idx.2) (c idx), by
    refine (PolyJet L n k).sum_mem fun idx _ => ?_
    exact mem_polyJet_of_isHomogeneous (Nat.succ_pos _) idx.1.isLt
      (isHomog_monomial (slotFinsupp idx.2) (c idx) (miDeg_slotFinsupp idx.2))⟩
  map_add' c₁ c₂ := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' a c := by
    apply Subtype.ext
    simp only [SetLike.val_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
      Finset.smul_sum, MvPolynomial.smul_monomial, smul_eq_mul]
  invFun u idx := u.1.coeff (slotFinsupp idx.2)
  left_inv c := by
    ext ⟨d, t⟩
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single_of_mem ⟨d, t⟩ (Finset.mem_univ _)]
    · simp
    · intro ⟨d', t'⟩ _ hne
      have hsf : slotFinsupp t ≠ slotFinsupp t' := by
        intro e
        have hd : d' = d := by
          have := congrArg miDeg e
          rw [miDeg_slotFinsupp, miDeg_slotFinsupp] at this
          exact Fin.ext (by omega)
        subst hd
        exact hne (by rw [slotFinsupp_injective e.symm])
      simp [hsf]
  right_inv u := by
    apply Subtype.ext
    ext α
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hα : α ∈ u.1.support
    · have hdeg := u.2 α hα
      let d : Fin k := ⟨miDeg α - 1, by omega⟩
      have hd1 : miDeg α = d.1 + 1 := by dsimp [d]; omega
      let idx : PolyJetIdx n k := ⟨d, finsuppToSlot α hd1⟩
      rw [Finset.sum_eq_single_of_mem idx (Finset.mem_univ _)]
      · simp [idx, slotFinsupp_finsuppToSlot α hd1]
      · intro ⟨d', t'⟩ _ hne
        have hsf : α ≠ slotFinsupp t' := by
          intro e
          have hd' : d' = d := by
            have := congrArg miDeg e
            rw [miDeg_slotFinsupp] at this
            exact Fin.ext (by omega)
          subst hd'
          exact hne (by
            have ht' : t' = finsuppToSlot α hd1 :=
              slotFinsupp_injective (e.symm.trans (slotFinsupp_finsuppToSlot α hd1).symm)
            rw [ht'])
        simp [hsf]
    · have h0 : u.1.coeff α = 0 := MvPolynomial.notMem_support_iff.mp hα
      rw [h0]
      refine Finset.sum_eq_zero fun idx _ => ?_
      by_cases e : α = slotFinsupp idx.2
      · rw [← e, h0]; simp
      · simp [e]

instance instFiniteDimensionalPolyJet (L : Type) [Field L] (n k : ℕ) :
    FiniteDimensional L (PolyJet L n k) :=
  (polyJetEquiv L n k).finiteDimensional

lemma finrank_polyJet (L : Type) [Field L] (n k : ℕ) :
    Module.finrank L (PolyJet L n k) = ∑ d : Fin k, symDim n (d.1 + 1) := by
  rw [← (polyJetEquiv L n k).finrank_eq, Module.finrank_pi, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun d _ => card_symSlotP n (d.1 + 1)

lemma finrank_polyJet_2 (hn : 0 < n) :
    Module.finrank L (PolyJet L n 2) = n + symDim n 2 := by
  rw [finrank_polyJet, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.zero_add, symDim_one hn]

lemma finrank_polyJet_3 (hn : 0 < n) :
    Module.finrank L (PolyJet L n 3) = n + symDim n 2 + symDim n 3 := by
  rw [finrank_polyJet, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.zero_add, symDim_one hn]

lemma finrank_polyJet_4 (hn : 0 < n) :
    Module.finrank L (PolyJet L n 4) = n + symDim n 2 + symDim n 3 + symDim n 4 := by
  rw [finrank_polyJet, Fin.sum_univ_four]
  have h3 : (3 : Fin 4).1 = 3 := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3, Nat.zero_add, symDim_one hn]

/-- Linear equivalence `PolyJet L n 4 ≃ₗ[L] FourJet L n`. -/
def polyJet4Equiv : PolyJet L n 4 ≃ₗ[L] FourJet L n where
  toFun u := (homogPart 1 u.1, homogPart 2 u.1, homogPart 3 u.1, homogPart 4 u.1)
  map_add' u v := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      exact Subtype.ext (map_add (MvPolynomial.homogeneousComponent _) _ _)
  map_smul' c u := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      exact Subtype.ext (map_smul (MvPolynomial.homogeneousComponent _) _ _)
  invFun v := ⟨v.1.1 + v.2.1.1 + v.2.2.1.1 + v.2.2.2.1,
    (PolyJet L n 4).add_mem ((PolyJet L n 4).add_mem ((PolyJet L n 4).add_mem
      (mem_polyJet_of_isHomogeneous (by omega) (by omega) v.1.2)
      (mem_polyJet_of_isHomogeneous (by omega) (by omega) v.2.1.2))
      (mem_polyJet_of_isHomogeneous (by omega) (by omega) v.2.2.1.2))
      (mem_polyJet_of_isHomogeneous (by omega) (by omega) v.2.2.2.2)⟩
  left_inv u := by
    apply Subtype.ext
    have hsum := polyJet_eq_sum_homogPart u
    have hIcc : (Finset.Icc 1 4 : Finset ℕ) = {1, 2, 3, 4} := by decide
    rw [hIcc] at hsum
    simpa [add_assoc] using hsum.symm
  right_inv v := by
    have hcomp (d e : ℕ) (P : Homog L n e) :
        homogPart d P.1 = if h : d = e then h ▸ P else 0 := by
      apply Subtype.ext
      ext α
      rw [coeff_homogPart]
      by_cases h : d = e
      · subst h; simp only [↓reduceDIte]
        by_cases hm : miDeg α = d
        · simp [hm]
        · simp only [hm, ↓reduceIte]
          symm; by_contra hne; exact hm (P.2 hne)
      · simp only [h, ↓reduceDIte, Submodule.coe_zero, AddMonoidAlgebra.coeff_zero, zero_apply]
        split_ifs with hm
        · by_contra hne; exact h (hm.symm.trans (P.2 hne))
        · rfl
    have hpart (d : ℕ) (hd : d ∈ ({1, 2, 3, 4} : Finset ℕ)) :
        (homogPart d (v.1.1 + v.2.1.1 + v.2.2.1.1 + v.2.2.2.1)).1 =
          (homogPart d v.1.1).1 + (homogPart d v.2.1.1).1 +
          (homogPart d v.2.2.1.1).1 + (homogPart d v.2.2.2.1).1 := by
      simp [homogPart, map_add]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · apply Subtype.ext; rw [hpart 1 (by decide), hcomp 1 1 v.1, hcomp 1 2 v.2.1,
        hcomp 1 3 v.2.2.1, hcomp 1 4 v.2.2.2]; simp
    · apply Subtype.ext; rw [hpart 2 (by decide), hcomp 2 1 v.1, hcomp 2 2 v.2.1,
        hcomp 2 3 v.2.2.1, hcomp 2 4 v.2.2.2]; simp
    · apply Subtype.ext; rw [hpart 3 (by decide), hcomp 3 1 v.1, hcomp 3 2 v.2.1,
        hcomp 3 3 v.2.2.1, hcomp 3 4 v.2.2.2]; simp
    · apply Subtype.ext; rw [hpart 4 (by decide), hcomp 4 1 v.1, hcomp 4 2 v.2.1,
        hcomp 4 3 v.2.2.1, hcomp 4 4 v.2.2.2]; simp

end PolyJetSpace

/-! ### 2. Jet Maps, Coordinatewise Derivations, and Uniform Defect Bound -/

section DefectBound

variable {n q k : ℕ} {L : Type} [Field L] [Algebra ℝ L]

/-- Evaluation map `PolyJet L n k →ₗ[L] Vec L q` at a point `p : Point n q L`. -/
def jetMap (p : Point n q L) (k : ℕ) : PolyJet L n k →ₗ[L] Vec L q where
  toFun u r := evalPoly p r u.1
  map_add' u v := by ext r; simp
  map_smul' c u := by ext r; simp

lemma fourJetMap_eq_jetMap4 (p : Point n q L) (u : FourJet L n) :
    fourJetMap p u = jetMap p 4 (polyJet4Equiv.symm u) := rfl

/-- Coordinatewise application of a field derivation `δ : Derivation ℝ L L` to coefficients. -/
def dPoly (δ : Derivation ℝ L L) : MvPolynomial (Fin n) L →ₗ[ℝ] MvPolynomial (Fin n) L where
  toFun P := ∑ α ∈ P.support, MvPolynomial.monomial α (δ (P.coeff α))
  map_add' P Q := by
    ext α
    have hsum (R : MvPolynomial (Fin n) L) :
        (∑ β ∈ R.support, if α = β then δ (R.coeff β) else 0) = δ (R.coeff α) := by
      by_cases h : α ∈ R.support
      · rw [Finset.sum_eq_single_of_mem α h]
        · simp
        · intro β _ hβα; simp [hβα.symm]
      · rw [MvPolynomial.notMem_support_iff.mp h, map_zero]
        exact Finset.sum_eq_zero fun β hβ => by
          have hne : α ≠ β := fun e => h (e ▸ hβ)
          simp [hne]
    conv_rhs => rw [AddMonoidAlgebra.coeff_add, add_apply]
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [hsum (P + Q), hsum P, hsum Q, AddMonoidAlgebra.coeff_add, add_apply, map_add]
  map_smul' a P := by
    ext α
    have hsum (R : MvPolynomial (Fin n) L) :
        (∑ β ∈ R.support, if α = β then δ (R.coeff β) else 0) = δ (R.coeff α) := by
      by_cases h : α ∈ R.support
      · rw [Finset.sum_eq_single_of_mem α h]
        · simp
        · intro β _ hβα; simp [hβα.symm]
      · rw [MvPolynomial.notMem_support_iff.mp h, map_zero]
        exact Finset.sum_eq_zero fun β hβ => by
          have hne : α ≠ β := fun e => h (e ▸ hβ)
          simp [hne]
    conv_rhs => rw [RingHom.id_apply, AddMonoidAlgebra.coeff_smul, smul_apply]
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    have hsm : δ (a • P.coeff α) = a • δ (P.coeff α) := δ.toLinearMap.map_smul a (P.coeff α)
    rw [hsum (a • P), hsum P, AddMonoidAlgebra.coeff_smul, smul_apply, hsm]

lemma coeff_dPoly (δ : Derivation ℝ L L) (P : MvPolynomial (Fin n) L) (α : Fin n →₀ ℕ) :
    (dPoly δ P).coeff α = δ (P.coeff α) := by
  change (∑ β ∈ P.support, MvPolynomial.monomial β (δ (P.coeff β))).coeff α = δ (P.coeff α)
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases h : α ∈ P.support
  · rw [Finset.sum_eq_single_of_mem α h]
    · simp
    · intro β _ hβα; simp [hβα.symm]
  · rw [MvPolynomial.notMem_support_iff.mp h, map_zero]
    exact Finset.sum_eq_zero fun β hβ => by
      have hne : α ≠ β := fun e => h (e ▸ hβ)
      simp [hne]

lemma support_dPoly_subset (δ : Derivation ℝ L L) (P : MvPolynomial (Fin n) L) :
    (dPoly δ P).support ⊆ P.support := by
  intro α hα
  rw [MvPolynomial.mem_support_iff, coeff_dPoly] at hα
  rw [MvPolynomial.mem_support_iff]
  intro h0; exact hα (by rw [h0, map_zero])

def dPolyJet (δ : Derivation ℝ L L) (u : PolyJet L n k) : PolyJet L n k :=
  ⟨dPoly δ u.1, fun α hα => u.2 α (support_dPoly_subset δ u.1 hα)⟩

lemma dPoly_homogPart (δ : Derivation ℝ L L) (d : ℕ) (P : MvPolynomial (Fin n) L) :
    (homogPart d (dPoly δ P)).1 = dPoly δ (homogPart d P).1 := by
  ext α
  rw [coeff_homogPart, coeff_dPoly, coeff_dPoly, coeff_homogPart]
  split_ifs <;> simp

/-- `dPoly δ` commutes with `dirDeriv ξ` whenever `δ` kills every coordinate of `ξ`. -/
lemma dPoly_dirDeriv (δ : Derivation ℝ L L) (ξ : Fin n → L)
    (hξ : ∀ i : Fin n, δ (ξ i) = 0) (P : MvPolynomial (Fin n) L) :
    dPoly δ (dirDeriv ξ P) = dirDeriv ξ (dPoly δ P) := by
  ext α
  rw [coeff_dPoly, dirDeriv_apply, dirDeriv_apply]
  simp only [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hξ i, mul_zero, add_zero]
  congr 1
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv, coeff_dPoly]
  have hnat (m : ℕ) (x : L) : δ (x * (m : L)) = δ x * (m : L) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hm : δ (m : L) = 0 := by
      have : (m : L) = algebraMap ℝ L (m : ℝ) := by simp
      rw [this, Derivation.map_algebraMap]
    rw [hm, mul_zero, zero_add, mul_comm]
  rw [← Nat.cast_succ]
  exact hnat _ _

lemma dPoly_dirDeriv2 (δ : Derivation ℝ L L) (ξ : Fin n → L)
    (hξ : ∀ i : Fin n, δ (ξ i) = 0) (P : MvPolynomial (Fin n) L) :
    dPoly δ (dirDeriv ξ (dirDeriv ξ P)) = dirDeriv ξ (dirDeriv ξ (dPoly δ P)) := by
  rw [dPoly_dirDeriv δ ξ hξ, dPoly_dirDeriv δ ξ hξ]

/-- Variation of `jetMap p k` along a derivation `δ : Derivation ℝ L L`. -/
def varyJet (p : Point n q L) (k : ℕ) (δ : Derivation ℝ L L) : PolyJet L n k →ₗ[L] Vec L q where
  toFun u r := ∑ α ∈ u.1.support, u.1.coeff α * δ (p (MvPolynomial.X (r, fun i => α i)))
  map_add' u v := by
    ext r
    simp only [Submodule.coe_add, Pi.add_apply]
    have hsub (P : MvPolynomial (Fin n) L) (S : Finset (Fin n →₀ ℕ)) (hS : P.support ⊆ S) :
        (∑ α ∈ P.support, P.coeff α * δ (p (MvPolynomial.X (r, fun i => α i)))) =
        ∑ α ∈ S, P.coeff α * δ (p (MvPolynomial.X (r, fun i => α i))) :=
      Finset.sum_subset hS fun α _ hα => by rw [MvPolynomial.notMem_support_iff.mp hα, zero_mul]
    rw [hsub (u.1 + v.1) (u.1.support ∪ v.1.support) MvPolynomial.support_add,
      hsub u.1 _ Finset.subset_union_left, hsub v.1 _ Finset.subset_union_right,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => by rw [AddMonoidAlgebra.coeff_add, add_apply, add_mul]
  map_smul' c u := by
    ext r
    simp only [SetLike.val_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    have hsub : (∑ α ∈ (c • u.1).support, (c • u.1).coeff α * δ (p (MvPolynomial.X (r, fun i => α i)))) =
        ∑ α ∈ u.1.support, (c • u.1).coeff α * δ (p (MvPolynomial.X (r, fun i => α i))) :=
      Finset.sum_subset MvPolynomial.support_smul fun α _ hα => by
        rw [MvPolynomial.notMem_support_iff.mp hα, zero_mul]
    rw [hsub]
    refine Finset.sum_congr rfl fun α _ => by
      rw [AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul, mul_assoc]

lemma varyJet_eq_sub (p : Point n q L) (k : ℕ) (δ : Derivation ℝ L L)
    (u : PolyJet L n k) (r : Fin q) :
    varyJet p k δ u r = δ (jetMap p k u r) - jetMap p k (dPolyJet δ u) r := by
  change _ = δ (∑ α ∈ u.1.support, u.1.coeff α * p (MvPolynomial.X (r, fun i => α i))) -
    ∑ α ∈ (dPoly δ u.1).support, (dPoly δ u.1).coeff α * p (MvPolynomial.X (r, fun i => α i))
  have hsub :
      (∑ α ∈ (dPoly δ u.1).support, (dPoly δ u.1).coeff α * p (MvPolynomial.X (r, fun i => α i))) =
      ∑ α ∈ u.1.support, δ (u.1.coeff α) * p (MvPolynomial.X (r, fun i => α i)) := by
    rw [Finset.sum_subset (support_dPoly_subset δ u.1) fun α _ hα => by
      rw [MvPolynomial.notMem_support_iff.mp hα, zero_mul]]
    refine Finset.sum_congr rfl fun α _ => by rw [coeff_dPoly]
  rw [hsub, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

/-- Trace pairing between `V : PolyJet L n k →ₗ[L] Vec L q` and `t : Vec L q →ₗ[L] PolyJet L n k`. -/
def traceFormJet (V : PolyJet L n k →ₗ[L] Vec L q) :
    (Vec L q →ₗ[L] PolyJet L n k) →ₗ[L] L where
  toFun t := ∑ r : Fin q, V (t (Pi.single r 1)) r
  map_add' t₁ t₂ := by simp [Finset.sum_add_distrib]
  map_smul' c t := by simp [Finset.mul_sum]

omit [Algebra ℝ L] in
lemma traceFormJet_smulRight (V : PolyJet L n k →ₗ[L] Vec L q)
    (c : Dual L (Vec L q)) (u : PolyJet L n k) :
    traceFormJet V (c.smulRight u) = c (V u) := by
  change (∑ r : Fin q, V (c (Pi.single r 1) • u) r) = c (V u)
  have hdecomp : V u = ∑ r : Fin q, (V u r) • Pi.single r (1 : L) := by
    ext r; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hdecomp, map_sum]
  refine Finset.sum_congr rfl fun r _ => by simp [map_smul, smul_eq_mul, mul_comm]

/-- Space of differential relations of `jetMap p k` annihilated by all field derivations. -/
def relationsJet (p : Point n q L) (k : ℕ) : Submodule L (Vec L q →ₗ[L] PolyJet L n k) :=
  ⨅ δ : Derivation ℝ L L, LinearMap.ker (traceFormJet (varyJet p k δ))

lemma smulRight_mem_relationsJet_of_plain (p : Point n q L) (k : ℕ)
    {u : PolyJet L n k} (hu : jetMap p k u = 0)
    {c : Dual L (Vec L q)} (hc : c.comp (jetMap p k) = 0) :
    c.smulRight u ∈ relationsJet p k := by
  simp only [relationsJet, Submodule.mem_iInf, LinearMap.mem_ker]
  intro δ
  rw [traceFormJet_smulRight]
  have hv : varyJet p k δ u = -jetMap p k (dPolyJet δ u) := by
    ext r
    rw [varyJet_eq_sub, hu, Pi.zero_apply, map_zero, zero_sub, Pi.neg_apply]
  have h0 : c (jetMap p k (dPolyJet δ u)) = 0 := LinearMap.congr_fun hc (dPolyJet δ u)
  rw [hv, map_neg, h0, neg_zero]

/-- Coordinate evaluation functional for `t : Vec L q →ₗ[L] PolyJet L n k` on `z : Index n q → L`. -/
def formJet (t : Vec L q →ₗ[L] PolyJet L n k) : Dual L (Index n q → L) where
  toFun z := ∑ r : Fin q, ∑ α ∈ (t (Pi.single r 1)).1.support,
    (t (Pi.single r 1)).1.coeff α * z (r, fun i => α i)
  map_add' z₁ z₂ := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c z := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun α _ => by ring

lemma trace_varyJet (p : Point n q L) (k : ℕ) (δ : Derivation ℝ L L)
    (t : Vec L q →ₗ[L] PolyJet L n k) :
    traceFormJet (varyJet p k δ) t = formJet t (fun j => δ (p (MvPolynomial.X j))) := rfl

omit [Algebra ℝ L] in
lemma formJet_congr (t : Vec L q →ₗ[L] PolyJet L n k) {z w : Index n q → L}
    (h : ∀ j ∈ indices n q k, z j = w j) : formJet t z = formJet t w := by
  change (∑ r : Fin q, ∑ α ∈ (t (Pi.single r 1)).1.support,
      (t (Pi.single r 1)).1.coeff α * z (r, fun i => α i)) =
    ∑ r : Fin q, ∑ α ∈ (t (Pi.single r 1)).1.support,
      (t (Pi.single r 1)).1.coeff α * w (r, fun i => α i)
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun α hα => ?_
  have hmem : (r, fun i => α i) ∈ indices n q k := by
    rw [included]
    have hdeg := (t (Pi.single r 1)).2 α hα
    rw [miDeg_eq_sum] at hdeg
    exact hdeg.2
  rw [h _ hmem]

omit [Algebra ℝ L] in
lemma formJet_separates (t : Vec L q →ₗ[L] PolyJet L n k) (h : ∀ z, formJet t z = 0) : t = 0 := by
  classical
  have hsingle (r : Fin q) : t (Pi.single r 1) = 0 := by
    apply Subtype.ext
    ext α
    have he := h (Pi.single (M := fun _ : Index n q => L) (r, fun i => α i) (1 : L))
    change (∑ s : Fin q, ∑ β ∈ (t (Pi.single s 1)).1.support,
      (t (Pi.single s 1)).1.coeff β *
        (Pi.single (M := fun _ : Index n q => L) (r, fun i => α i) (1 : L)) (s, fun i => β i)) = 0 at he
    rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _)] at he
    · by_cases hα : α ∈ (t (Pi.single r 1)).1.support
      · rw [Finset.sum_eq_single_of_mem α hα] at he
        · simpa using he
        · intro β _ hβα
          have hne : ((r, fun i => β i) : Index n q) ≠ (r, fun i => α i) := by
            intro e; exact hβα (Finsupp.ext fun i => congrFun (congrArg Prod.snd e) i)
          simp [hne]
      · exact MvPolynomial.notMem_support_iff.mp hα
    · intro s _ hsr
      refine Finset.sum_eq_zero fun β _ => by simp [hsr]
  apply LinearMap.ext
  intro y
  have hy : y = ∑ r : Fin q, y r • (Pi.single r 1 : Vec L q) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [hy, map_sum]
  simp [hsingle]

/-- **Uniform Differential Defect Bound** for `PolyJet L n k`:
under `Omit p B`, `finrank L (relationsJet p k) ≤ B.card` for EVERY `k : ℕ`. -/
theorem defect_jet_le_card [CharZero L] (p : Point n q L) (k : ℕ)
    {B : Finset (Index n q)} (hb : Omit p B) :
    Module.finrank L (relationsJet p k) ≤ B.card := by
  classical
  let S := indices n q k \ B
  have hdisj : Disjoint S B := Finset.sdiff_disjoint
  have hi : Independent p S := hb S hdisj
  let B' := indices n q k ∩ B
  let extZ : (B' → L) →ₗ[L] (Index n q → L) := {
    toFun := fun x j => if h : j ∈ B' then x ⟨j, h⟩ else 0
    map_add' := fun x y => by ext j; by_cases h : j ∈ B' <;> simp [h]
    map_smul' := fun c x => by ext j; by_cases h : j ∈ B' <;> simp [h] }
  let φ : relationsJet p k →ₗ[L] Dual L (B' → L) := {
    toFun := fun t => (formJet t.1).comp extZ
    map_add' := fun t₁ t₂ => by
      apply LinearMap.ext; intro x
      change formJet (t₁.1 + t₂.1) (extZ x) = formJet t₁.1 (extZ x) + formJet t₂.1 (extZ x)
      simp only [formJet, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Submodule.coe_add]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hsub (P : MvPolynomial (Fin n) L) (U : Finset (Fin n →₀ ℕ)) (hU : P.support ⊆ U) :
          (∑ α ∈ P.support, P.coeff α * extZ x (r, fun i => α i)) =
          ∑ α ∈ U, P.coeff α * extZ x (r, fun i => α i) :=
        Finset.sum_subset hU fun α _ hα => by rw [MvPolynomial.notMem_support_iff.mp hα, zero_mul]
      rw [hsub ((t₁.1 (Pi.single r 1)).1 + (t₂.1 (Pi.single r 1)).1)
          ((t₁.1 (Pi.single r 1)).1.support ∪ (t₂.1 (Pi.single r 1)).1.support) MvPolynomial.support_add,
        hsub (t₁.1 (Pi.single r 1)).1 _ Finset.subset_union_left,
        hsub (t₂.1 (Pi.single r 1)).1 _ Finset.subset_union_right,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => by
        rw [AddMonoidAlgebra.coeff_add, add_apply, add_mul]
    map_smul' := fun c t => by
      apply LinearMap.ext; intro x
      change formJet (c • t.1) (extZ x) = c * formJet t.1 (extZ x)
      simp only [formJet, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, SetLike.val_smul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hsub : (∑ α ∈ (c • (t.1 (Pi.single r 1)).1).support,
            (c • (t.1 (Pi.single r 1)).1).coeff α * extZ x (r, fun i => α i)) =
          ∑ α ∈ (t.1 (Pi.single r 1)).1.support,
            (c • (t.1 (Pi.single r 1)).1).coeff α * extZ x (r, fun i => α i) :=
        Finset.sum_subset MvPolynomial.support_smul fun α _ hα => by
          rw [MvPolynomial.notMem_support_iff.mp hα, zero_mul]
      rw [hsub]
      refine Finset.sum_congr rfl fun α _ => by
        rw [AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul, mul_assoc] }
  have hzero : ∀ t : relationsJet p k, φ t = 0 → t.1 = 0 := by
    intro t ht
    apply formJet_separates
    intro z
    obtain ⟨δ, hδ⟩ := prescribe p hi z
    let w : Index n q → L := fun j => δ (p (MvPolynomial.X j))
    have hw : formJet t.1 w = 0 := by
      rw [← trace_varyJet]
      have ht' := t.2
      simp only [relationsJet, Submodule.mem_iInf, LinearMap.mem_ker] at ht'
      exact ht' δ
    let y : B' → L := fun j => z j.1 - w j.1
    have hy : formJet t.1 (extZ y) = 0 := LinearMap.congr_fun ht y
    have hcongr : formJet t.1 z = formJet t.1 (extZ y + w) := by
      apply formJet_congr
      intro j hj
      by_cases hjB : j ∈ B
      · have hmem : j ∈ B' := Finset.mem_inter.mpr ⟨hj, hjB⟩
        simp [extZ, hmem, y]
      · have hnot : j ∉ B' := fun h => hjB (Finset.mem_inter.mp h).2
        have hS : j ∈ S := Finset.mem_sdiff.mpr ⟨hj, hjB⟩
        simp [extZ, hnot, w, hδ j hS]
    rw [hcongr, map_add, hy, hw, add_zero]
  have hinj : Function.Injective φ := by
    intro t₁ t₂ hEq
    have hmem : t₁.1 + (-1 : L) • t₂.1 ∈ relationsJet p k :=
      (relationsJet p k).add_mem t₁.2 ((relationsJet p k).smul_mem (-1 : L) t₂.2)
    have hadd : (⟨t₁.1 + (-1 : L) • t₂.1, hmem⟩ : relationsJet p k) + t₂ = t₁ := by
      apply Subtype.ext
      change t₁.1 + (-1 : L) • t₂.1 + t₂.1 = t₁.1
      apply LinearMap.ext; intro y; apply Subtype.ext
      change (t₁.1 y).1 + (-1 : L) • (t₂.1 y).1 + (t₂.1 y).1 = (t₁.1 y).1
      rw [neg_one_smul, add_assoc, neg_add_cancel, add_zero]
    have hφ0 : φ ⟨t₁.1 + (-1 : L) • t₂.1, hmem⟩ = 0 := by
      have h := congrArg φ hadd
      rw [map_add, hEq] at h
      exact add_right_cancel (h.trans (zero_add _).symm)
    have h0 := hzero ⟨t₁.1 + (-1 : L) • t₂.1, hmem⟩ hφ0
    apply Subtype.ext
    apply LinearMap.ext; intro y; apply Subtype.ext
    have hy : (t₁.1 y).1 + (-1 : L) • (t₂.1 y).1 = 0 := by
      have := congrArg (fun f : Vec L q →ₗ[L] PolyJet L n k => (f y).1) h0
      simpa using this
    rw [neg_one_smul] at hy
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hy)
  have hbd := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Subspace.dual_finrank_eq, Module.finrank_pi, Fintype.card_coe] at hbd
  exact hbd.trans (Finset.card_le_card Finset.inter_subset_right)

end DefectBound

/-! ### 3. Unconditional Injectivity of the 2-Jet Map (`twoJetMap_injective`) -/

section TwoJetInj

variable {n q : ℕ} {L : Type} [Field L] [Algebra ℝ L]

/-- Above `qThreshold n`, at most `n` algebraic dependencies CANNOT produce a 2-jet kernel:
if `u ∈ ker (jetMap p 2)` were nonzero, the cokernel of `jetMap p 2` would inject into
`relationsJet p 2` with dimension `≥ s_{n,4} - n + 2 > n`. -/
theorem twoJetMap_injective [CharZero L] (hn : 0 < n) (hq : qThreshold n < q)
    (p : Point n q L) (hlow : Module.finrank L (relationsJet p 2) ≤ n) :
    Function.Injective (jetMap p 2) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  by_contra hu0
  let Z := jetMap p 2
  let K : Submodule L (Dual L (Vec L q)) := LinearMap.ker Z.dualMap
  have hK_dim : q - Module.finrank L (LinearMap.range Z) ≤ Module.finrank L K := by
    let f : Dual L (Vec L q) →ₗ[L] Dual L (LinearMap.range Z) := (LinearMap.range Z).subtype.dualMap
    have hker_eq : LinearMap.ker f = K := by
      ext c
      simp only [f, K, LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.dualMap_apply,
        LinearMap.zero_apply]
      constructor
      · intro hc v; exact hc ⟨Z v, v, rfl⟩
      · rintro hc ⟨_, v, rfl⟩; exact hc v
    have h1 := f.finrank_range_add_finrank_ker
    rw [hker_eq] at h1
    have h2 : Module.finrank L (LinearMap.range f) ≤ Module.finrank L (LinearMap.range Z) := by
      calc Module.finrank L (LinearMap.range f)
          ≤ Module.finrank L (Dual L (LinearMap.range Z)) := Submodule.finrank_le _
        _ = Module.finrank L (LinearMap.range Z) := Subspace.dual_finrank_eq
    have h3 : Module.finrank L (Dual L (Vec L q)) = q := by
      rw [Subspace.dual_finrank_eq, Module.finrank_pi, Fintype.card_fin]
    omega
  have hker_pos : 1 ≤ Module.finrank L (LinearMap.ker Z) := by
    have hpos : 0 < Module.finrank L (LinearMap.ker Z) :=
      Module.finrank_pos_iff (R := L) (M := LinearMap.ker Z) |>.mpr
        ⟨⟨(⟨u, hu⟩ : LinearMap.ker Z), 0, fun e => hu0 (congrArg Subtype.val e)⟩⟩
    omega
  have hrg_bd : Module.finrank L (LinearMap.range Z) + 1 ≤ n + symDim n 2 := by
    have h4 := Z.finrank_range_add_finrank_ker
    rw [finrank_polyJet_2 hn] at h4
    omega
  -- Inject `K →ₗ[L] relationsJet p 2` via `c ↦ c.smulRight u`
  let φ : K →ₗ[L] relationsJet p 2 := {
    toFun := fun c => ⟨c.1.smulRight u, smulRight_mem_relationsJet_of_plain p 2 hu c.2⟩
    map_add' := fun c₁ c₂ => Subtype.ext (LinearMap.ext fun v => Subtype.ext (by ext α; simp [add_mul]))
    map_smul' := fun a c => Subtype.ext (by ext v; simp [smul_smul]) }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    apply Subtype.ext
    apply LinearMap.ext
    intro w
    have h0 : c.1 w • u = 0 := LinearMap.congr_fun (congrArg Subtype.val hc) w
    exact (smul_eq_zero.mp h0).resolve_right hu0
  have hbd := (LinearMap.finrank_le_finrank_of_injective hinj).trans hlow
  have hs4 := two_mul_le_symDim_four_add_one hn
  unfold qThreshold at hq
  omega

end TwoJetInj

/-! ### 4. Polynomial Non-Vanishing on `{0..d}^n`, Real Non-Roots, and Polarization -/

section PolyDetect

variable {L : Type} [Field L]

/-- Every nonzero multivariate polynomial over a field of per-variable degree `≤ d` is
nonzero at some grid point `v : Fin n → Fin (d + 1)`. -/
lemma exists_eval_ne_zero_of_degreeOf_le [CharZero L] :
    ∀ {n d : ℕ} (P : MvPolynomial (Fin n) L), P ≠ 0 → (∀ i : Fin n, P.degreeOf i ≤ d) →
      ∃ v : Fin n → Fin (d + 1), MvPolynomial.eval (fun i => ((v i).1 : L)) P ≠ 0
  | 0, d, P, hP, _ => by
    refine ⟨Fin.elim0, ?_⟩
    have hC : P = MvPolynomial.C (P.coeff 0) := by
      ext α; rw [MvPolynomial.coeff_C]
      have hα : α = 0 := Finsupp.ext fun i => Fin.elim0 i
      subst hα; simp
    have hc : P.coeff 0 ≠ 0 := fun h => hP (hC.trans (by rw [h, map_zero]))
    rw [hC, MvPolynomial.eval_C]
    exact hc
  | n + 1, d, P, hP, hdeg => by
    classical
    let Q : Polynomial (MvPolynomial (Fin n) L) := MvPolynomial.finSuccEquiv L n P
    have hQne : Q ≠ 0 := fun h => hP ((MvPolynomial.finSuccEquiv L n).injective (by simpa [Q] using h))
    have hQdeg : Q.natDegree ≤ d := by
      have h1 := hdeg 0
      rw [MvPolynomial.degreeOf_eq_sup] at h1
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
      ext α
      rw [MvPolynomial.finSuccEquiv_coeff_coeff, AddMonoidAlgebra.coeff_zero, zero_apply]
      by_contra hne
      have hmem : Finsupp.cons m α ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
      have hle := Finset.le_sup (f := fun s : Fin (n + 1) →₀ ℕ => s 0) hmem
      simp only [Finsupp.cons_zero] at hle
      omega
    let c₀ : MvPolynomial (Fin n) L := Q.leadingCoeff
    have hc₀_ne : c₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQne
    have hc₀_deg : ∀ i : Fin n, c₀.degreeOf i ≤ d := by
      intro i
      rw [MvPolynomial.degreeOf_eq_sup]
      refine Finset.sup_le fun α hα => ?_
      have hne : c₀.coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
      change (Q.coeff Q.natDegree).coeff α ≠ 0 at hne
      rw [MvPolynomial.finSuccEquiv_coeff_coeff] at hne
      have hmem : Finsupp.cons Q.natDegree α ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
      have hle := Finset.le_sup (f := fun s : Fin (n + 1) →₀ ℕ => s i.succ) hmem
      have hi := hdeg i.succ
      rw [MvPolynomial.degreeOf_eq_sup] at hi
      simpa [Finsupp.cons_succ] using hle.trans hi
    obtain ⟨v', hv'⟩ := exists_eval_ne_zero_of_degreeOf_le c₀ hc₀_ne hc₀_deg
    let ev : MvPolynomial (Fin n) L →+* L := MvPolynomial.eval (fun i => ((v' i).1 : L))
    let f : Polynomial L := Q.map ev
    have hf_ne : f ≠ 0 := by
      intro h0
      have hlc := congrArg (fun g : Polynomial L => g.coeff Q.natDegree) h0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hlc
      exact hv' hlc
    have hf_deg : f.natDegree ≤ d := (Polynomial.natDegree_map_le).trans hQdeg
    have hcard : f.roots.card < Fintype.card (Fin (d + 1)) := by
      rw [Fintype.card_fin]
      exact (Polynomial.card_roots' f).trans_lt (Nat.lt_succ_of_le hf_deg)
    have hex0 : ∃ a : Fin (d + 1), f.eval (a.1 : L) ≠ 0 := by
      by_contra hall
      push Not at hall
      have hinj : Function.Injective (fun a : Fin (d + 1) => (a.1 : L)) := fun a b e =>
        Fin.ext (Nat.cast_injective e)
      let S : Finset L := (Finset.univ : Finset (Fin (d + 1))).image (fun a => (a.1 : L))
      have hle : Fintype.card (Fin (d + 1)) ≤ f.roots.card := by
        calc Fintype.card (Fin (d + 1))
            = S.card := by
              rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
          _ ≤ f.roots.card := Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).mpr fun x hx =>
              (Polynomial.mem_roots hf_ne).mpr (by
                have hxS : x ∈ S := Finset.mem_val.mp hx
                obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hxS
                exact hall a))
      omega
    obtain ⟨a, ha⟩ := hex0
    let v : Fin (n + 1) → Fin (d + 1) := Fin.cons (α := fun _ => Fin (d + 1)) a v'
    refine ⟨v, ?_⟩
    have hev : MvPolynomial.eval (fun i => ((v i).1 : L)) P = f.eval (a.1 : L) := by
      have hcons : (fun i : Fin (n + 1) => ((v i).1 : L)) =
          Fin.cons (a.1 : L) (fun i : Fin n => ((v' i).1 : L)) := by
        funext i; refine Fin.cases rfl (fun _ => rfl) i
      rw [hcons, MvPolynomial.eval_eq_eval_mv_eval']
    rwa [hev]

/-- Every nonzero polynomial over a char-0 `ℝ`-algebra `L` has a nonzero REAL non-root `x ∈ ℝ^n`. -/
lemma exists_real_eval_ne_zero [Algebra ℝ L] [CharZero L] {n : ℕ} (hn : 0 < n)
    (P : MvPolynomial (Fin n) L) (hP : P ≠ 0) :
    ∃ x : Vec ℝ n, x ≠ 0 ∧ MvPolynomial.eval (embed L x) P ≠ 0 := by
  let P' : MvPolynomial (Fin n) L := P * MvPolynomial.X ⟨0, hn⟩
  have hP'_ne : P' ≠ 0 := mul_ne_zero hP (MvPolynomial.X_ne_zero _)
  let d := P'.totalDegree
  have hdeg : ∀ i : Fin n, P'.degreeOf i ≤ d := fun i =>
    MvPolynomial.degreeOf_le_totalDegree P' i
  obtain ⟨v, hv⟩ := exists_eval_ne_zero_of_degreeOf_le P' hP'_ne hdeg
  let x : Vec ℝ n := fun i => ((v i).1 : ℝ)
  have hemb : embed L x = fun i => ((v i).1 : L) := by
    ext i; simp [embed, x]
  have hP'x : MvPolynomial.eval (embed L x) P * ((v ⟨0, hn⟩).1 : L) ≠ 0 := by
    simpa [P', hemb, map_mul, MvPolynomial.eval_X] using hv
  refine ⟨x, ?_, left_ne_zero_of_mul hP'x⟩
  intro hx0
  have hx0' : x ⟨0, hn⟩ = 0 := congrFun hx0 ⟨0, hn⟩
  have hcast : ((v ⟨0, hn⟩).1 : L) = 0 := by
    have : ((v ⟨0, hn⟩).1 : ℝ) = 0 := hx0'
    exact_mod_cast this
  exact right_ne_zero_of_mul hP'x hcast

/-- Rank-one linear form `L_v = ∑ j, v j • X j` in `MvPolynomial (Fin n) L`. -/
def linForm {n : ℕ} (v : Fin n → L) : MvPolynomial (Fin n) L :=
  ∑ j : Fin n, v j • MvPolynomial.X j

lemma linForm_isHomog {n : ℕ} (v : Fin n → L) : (linForm v).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ =>
    (MvPolynomial.homogeneousSubmodule (Fin n) L 1).smul_mem _ (MvPolynomial.isHomogeneous_X L j)

lemma dirDeriv_linForm {n : ℕ} (ξ v : Fin n → L) :
    dirDeriv ξ (linForm v) = MvPolynomial.C (∑ j : Fin n, v j * ξ j) := by
  unfold linForm
  rw [map_sum]
  have hterm (j : Fin n) :
      dirDeriv ξ (v j • (MvPolynomial.X j : MvPolynomial (Fin n) L)) =
        MvPolynomial.C (v j * ξ j) := by
    rw [dirDeriv_smul_poly, dirDeriv_X, MvPolynomial.smul_eq_C_mul, ← map_mul]
  simp_rw [hterm, ← map_sum]

lemma dirDeriv_linForm_pow {n : ℕ} (ξ v : Fin n → L) (m : ℕ) :
    dirDeriv ξ (linForm v ^ (m + 1)) =
      (((m + 1 : ℕ) : L) * (∑ j : Fin n, v j * ξ j)) • (linForm v ^ m) := by
  rw [Derivation.leibniz_pow, dirDeriv_linForm, smul_eq_mul, MvPolynomial.smul_eq_C_mul]
  have hnat : ((m + 1 : ℕ) : MvPolynomial (Fin n) L) = MvPolynomial.C ((m + 1 : ℕ) : L) := by simp
  rw [nsmul_eq_mul, hnat, map_mul, show m + 1 - 1 = m by omega]
  ring

lemma dirDeriv2_linForm_cube {n : ℕ} (ξ v : Fin n → L) :
    dirDeriv ξ (dirDeriv ξ (linForm v ^ 3)) =
      (6 * (∑ j : Fin n, v j * ξ j) ^ 2) • linForm v := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, dirDeriv_linForm_pow, dirDeriv_smul_poly,
    show (2 : ℕ) = 1 + 1 by rfl, dirDeriv_linForm_pow, pow_one, smul_smul]
  congr 1; norm_num; ring

lemma dirDeriv_linForm_four {n : ℕ} (ξ v : Fin n → L) :
    dirDeriv ξ (linForm v ^ 4) =
      (4 * (∑ j : Fin n, v j * ξ j)) • (linForm v ^ 3) := by
  rw [show (4 : ℕ) = 3 + 1 by rfl, dirDeriv_linForm_pow]
  norm_num

/-- Nonzero homogeneous polynomial of degree 4 has a coordinate where `x ↦ coeff α (∂_x P)` is nonzero. -/
lemma homog4_dirDeriv_poly_ne_zero [CharZero L] {n : ℕ} (P : Homog L n 4) (hP : P ≠ 0) :
    ∃ (α : Fin n →₀ ℕ),
      (∑ j : Fin n, MvPolynomial.C ((MvPolynomial.pderiv j P.1).coeff α) * MvPolynomial.X j :
        MvPolynomial (Fin n) L) ≠ 0 := by
  have hP1 : P.1 ≠ 0 := fun e => hP (Subtype.ext e)
  obtain ⟨β, hβ⟩ : ∃ β, P.1.coeff β ≠ 0 := by
    by_contra hall; push Not at hall; exact hP1 (MvPolynomial.ext _ _ hall)
  have hdeg : miDeg β = 4 := P.2 hβ
  have hex_i : ∃ i : Fin n, β i ≠ 0 := by
    by_contra hall; push Not at hall
    rw [miDeg_eq_sum] at hdeg
    simp [hall] at hdeg
  obtain ⟨i, hi⟩ := hex_i
  let α : Fin n →₀ ℕ := β - Finsupp.single i 1
  have hα_add : α + Finsupp.single i 1 = β := by
    ext j
    simp only [α, add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with hji
    · subst hji; omega
    · omega
  have hpne : (MvPolynomial.pderiv i P.1).coeff α ≠ 0 := by
    rw [MvPolynomial.coeff_pderiv, hα_add, ← Nat.cast_succ]
    exact mul_ne_zero hβ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  refine ⟨α, fun h0 => hpne ?_⟩
  have hc := congrArg (fun P : MvPolynomial (Fin n) L => P.coeff (Finsupp.single i 1)) h0
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.X,
    MvPolynomial.coeff_monomial, AddMonoidAlgebra.coeff_zero, zero_apply] at hc
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at hc
  · simpa using hc
  · intro j _ hji
    have hne : Finsupp.single i (1 : ℕ) ≠ Finsupp.single j 1 := fun e => by
      have h1 := congrArg (fun f : Fin n →₀ ℕ => f i) e
      simp [Finsupp.single_apply] at h1
      exact hji h1.symm
    simp [hne]

/-- Nonzero homogeneous polynomial of degree 3 has a coordinate where `x ↦ coeff α (∂_x² P)` is nonzero. -/
lemma homog3_dirDeriv2_poly_ne_zero [CharZero L] {n : ℕ} (P : Homog L n 3) (hP : P ≠ 0) :
    ∃ (α : Fin n →₀ ℕ),
      (∑ a : Fin n, ∑ b : Fin n,
        MvPolynomial.C ((MvPolynomial.pderiv a (MvPolynomial.pderiv b P.1)).coeff α) *
          (MvPolynomial.X a * MvPolynomial.X b) : MvPolynomial (Fin n) L) ≠ 0 := by
  have hP1 : P.1 ≠ 0 := fun e => hP (Subtype.ext e)
  obtain ⟨β, hβ⟩ : ∃ β, P.1.coeff β ≠ 0 := by
    by_contra hall; push Not at hall; exact hP1 (MvPolynomial.ext _ _ hall)
  have hdeg : miDeg β = 3 := P.2 hβ
  have hex_i : ∃ i : Fin n, β i ≠ 0 := by
    by_contra hall; push Not at hall
    rw [miDeg_eq_sum] at hdeg; simp [hall] at hdeg
  obtain ⟨i, hi⟩ := hex_i
  let γ : Fin n →₀ ℕ := β - Finsupp.single i 1
  have hγ_add : γ + Finsupp.single i 1 = β := by
    ext t
    simp only [γ, add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with hti
    · subst hti; omega
    · omega
  have hγ_deg : miDeg γ = 2 := by
    have h1 : miDeg (γ + Finsupp.single i 1) = 3 := hγ_add ▸ hdeg
    rw [miDeg_eq_sum] at h1 ⊢
    simp only [add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
    omega
  have hex_j : ∃ j : Fin n, γ j ≠ 0 := by
    by_contra hall; push Not at hall
    rw [miDeg_eq_sum] at hγ_deg; simp [hall] at hγ_deg
  obtain ⟨j, hj⟩ := hex_j
  let α : Fin n →₀ ℕ := γ - Finsupp.single j 1
  have hα_add : α + Finsupp.single j 1 = γ := by
    ext t
    simp only [α, add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with htj
    · subst htj; omega
    · omega
  have hpne : (MvPolynomial.pderiv j (MvPolynomial.pderiv i P.1)).coeff α ≠ 0 := by
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv, hα_add, hγ_add,
      ← Nat.cast_succ, ← Nat.cast_succ]
    have hc1 : ((γ i + 1 : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have hc2 : ((α j + 1 : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    exact mul_ne_zero (mul_ne_zero hβ hc1) hc2
  refine ⟨α, fun h0 => hpne ?_⟩
  let m : Fin n →₀ ℕ := Finsupp.single j 1 + Finsupp.single i 1
  have hc := congrArg (fun Q : MvPolynomial (Fin n) L => Q.coeff m) h0
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.X,
    MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial,
    AddMonoidAlgebra.coeff_zero, zero_apply] at hc
  have hcomm (a b : Fin n) :
      (MvPolynomial.pderiv a (MvPolynomial.pderiv b P.1)).coeff α =
      (MvPolynomial.pderiv b (MvPolynomial.pderiv a P.1)).coeff α := by
    rw [MvPolynomial.pderiv_comm]
  by_cases hji : j = i
  · subst hji
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at hc
    · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at hc
      · simpa [m] using hc
      · intro b _ hbj
        have hne : m ≠ Finsupp.single j (1 : ℕ) + Finsupp.single b 1 := fun e => by
          have := congrArg (fun f : Fin n →₀ ℕ => f b) e.symm
          simp [m, hbj] at this
        simp [hne]
    · intro a _ haj
      refine Finset.sum_eq_zero fun b _ => ?_
      have hne : m ≠ Finsupp.single a (1 : ℕ) + Finsupp.single b 1 := fun e => by
        have := congrArg (fun f : Fin n →₀ ℕ => f a) e.symm
        simp [m, haj] at this
      simp [hne]
  · have hpair (a b : Fin n) :
        m = Finsupp.single a (1 : ℕ) + Finsupp.single b 1 ↔ (a = j ∧ b = i) ∨ (a = i ∧ b = j) := by
      constructor
      · intro e
        have ha := congrArg (fun f : Fin n →₀ ℕ => f a) e.symm
        simp only [m, add_apply, Finsupp.single_apply] at ha
        by_cases haj : a = j
        · left; refine ⟨haj, ?_⟩; subst haj
          by_contra hbi
          have h1 := congrArg (fun f : Fin n →₀ ℕ => f i) e.symm
          simp [m, hji, Ne.symm hbi] at h1
        · have hai : a = i := by
            by_contra hai
            simp [haj, hai] at ha
          right; refine ⟨hai, ?_⟩; subst hai
          by_contra hbj
          have h1 := congrArg (fun f : Fin n →₀ ℕ => f j) e.symm
          simp [m, Ne.symm hji, Ne.symm hbj] at h1
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rfl
        · exact add_comm _ _
    have hev : (∑ a : Fin n, ∑ b : Fin n,
        (MvPolynomial.pderiv a (MvPolynomial.pderiv b P.1)).coeff α *
          if m = Finsupp.single a 1 + Finsupp.single b 1 then 1 else 0) =
        2 * (MvPolynomial.pderiv j (MvPolynomial.pderiv i P.1)).coeff α := by
      have h1 : (∑ a : Fin n, ∑ b : Fin n,
          (MvPolynomial.pderiv a (MvPolynomial.pderiv b P.1)).coeff α *
            if m = Finsupp.single a 1 + Finsupp.single b 1 then 1 else 0) =
          (∑ b : Fin n, (MvPolynomial.pderiv j (MvPolynomial.pderiv b P.1)).coeff α *
            if m = Finsupp.single j 1 + Finsupp.single b 1 then 1 else 0) +
          (∑ b : Fin n, (MvPolynomial.pderiv i (MvPolynomial.pderiv b P.1)).coeff α *
            if m = Finsupp.single i 1 + Finsupp.single b 1 then 1 else 0) := by
        calc (∑ a : Fin n, ∑ b : Fin n,
              (MvPolynomial.pderiv a (MvPolynomial.pderiv b P.1)).coeff α *
                if m = Finsupp.single a 1 + Finsupp.single b 1 then 1 else 0)
            = ∑ a ∈ ({j, i} : Finset (Fin n)), ∑ b : Fin n,
                (MvPolynomial.pderiv a (MvPolynomial.pderiv b P.1)).coeff α *
                  if m = Finsupp.single a 1 + Finsupp.single b 1 then 1 else 0 := by
              symm
              refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
              refine Finset.sum_eq_zero fun b _ => ?_
              have hne : m ≠ Finsupp.single a 1 + Finsupp.single b 1 := by rw [ne_eq, hpair]; tauto
              simp [hne]
          _ = _ := Finset.sum_pair hji
      rw [h1]
      have hA : (∑ b : Fin n, (MvPolynomial.pderiv j (MvPolynomial.pderiv b P.1)).coeff α *
          if m = Finsupp.single j 1 + Finsupp.single b 1 then 1 else 0) =
          (MvPolynomial.pderiv j (MvPolynomial.pderiv i P.1)).coeff α := by
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
        · simp [m]
        · intro b _ hbi
          have hne : m ≠ Finsupp.single j 1 + Finsupp.single b 1 := by rw [ne_eq, hpair]; tauto
          simp [hne]
      have hB : (∑ b : Fin n, (MvPolynomial.pderiv i (MvPolynomial.pderiv b P.1)).coeff α *
          if m = Finsupp.single i 1 + Finsupp.single b 1 then 1 else 0) =
          (MvPolynomial.pderiv i (MvPolynomial.pderiv j P.1)).coeff α := by
        rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
        · have heq : m = Finsupp.single i 1 + Finsupp.single j 1 := add_comm _ _
          simp [heq]
        · intro b _ hbj
          have hne : m ≠ Finsupp.single i 1 + Finsupp.single b 1 := by rw [ne_eq, hpair]; tauto
          simp [hne]
      rw [hA, hB, hcomm i j, two_mul]
    rw [hev] at hc
    exact (mul_eq_zero.mp hc).resolve_left two_ne_zero

/-- Dual functional on `Homog L n 1` yields a nonzero degree-1 polynomial `v ↦ b (linForm v)`. -/
lemma dual_homog1_poly_ne_zero {n : ℕ} (b : Dual L (Homog L n 1)) (hb : b ≠ 0) :
    (∑ j : Fin n, MvPolynomial.C (b ⟨MvPolynomial.X j, MvPolynomial.isHomogeneous_X L j⟩) *
      MvPolynomial.X j : MvPolynomial (Fin n) L) ≠ 0 := by
  have hex : ∃ j : Fin n, b ⟨MvPolynomial.X j, MvPolynomial.isHomogeneous_X L j⟩ ≠ 0 := by
    by_contra hall; push Not at hall
    apply hb; apply LinearMap.ext; intro P
    have hP : P = ∑ j : Fin n, P.1.coeff (Finsupp.single j 1) •
        (⟨MvPolynomial.X j, MvPolynomial.isHomogeneous_X L j⟩ : Homog L n 1) := by
      apply Subtype.ext; ext α
      simp only [Submodule.coe_sum, SetLike.val_smul, MvPolynomial.coeff_sum,
        AddMonoidAlgebra.coeff_smul, smul_apply, MvPolynomial.X, MvPolynomial.coeff_monomial,
        smul_eq_mul]
      by_cases hα : α ∈ P.1.support
      · have hdeg : miDeg α = 1 := P.2 (MvPolynomial.mem_support_iff.mp hα)
        have hex1 : ∃ j : Fin n, α = Finsupp.single j 1 := by
          rw [miDeg_eq_sum] at hdeg
          have hexj : ∃ j : Fin n, α j ≠ 0 := by
            by_contra h0; push Not at h0; simp [h0] at hdeg
          obtain ⟨j, hj⟩ := hexj
          refine ⟨j, Finsupp.ext fun t => ?_⟩
          have hle : α j ≤ ∑ s : Fin n, α s := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          by_cases htj : t = j
          · subst htj; simp only [Finsupp.single_eq_same]; omega
          · rw [Finsupp.single_eq_of_ne htj]
            have hpair : α j + α t ≤ ∑ s : Fin n, α s := by
              rw [← Finset.sum_pair (Ne.symm htj)]
              exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
            omega
        obtain ⟨j, rfl⟩ := hex1
        rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
        · simp
        · intro t _ htj
          have hne : Finsupp.single j (1 : ℕ) ≠ Finsupp.single t 1 := fun e => by
            have h1 := congrArg (fun f : Fin n →₀ ℕ => f j) e
            simp [Finsupp.single_apply] at h1
            exact htj h1.symm
          simp [hne]
      · rw [MvPolynomial.notMem_support_iff.mp hα]
        symm; refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs with e
        · rw [← e, MvPolynomial.notMem_support_iff.mp hα, zero_mul]
        · rw [mul_zero]
    rw [hP, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smul, hall j, smul_zero]
  obtain ⟨j, hj⟩ := hex
  intro h0
  have hc := congrArg (fun Q : MvPolynomial (Fin n) L => Q.coeff (Finsupp.single j 1)) h0
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.X,
    MvPolynomial.coeff_monomial, AddMonoidAlgebra.coeff_zero, zero_apply] at hc
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at hc
  · simp only [↓reduceIte, mul_one] at hc
    exact hj (by simpa [MvPolynomial.X] using hc)
  · intro t _ htj
    have hne : Finsupp.single j (1 : ℕ) ≠ Finsupp.single t 1 := fun e => by
      have h1 := congrArg (fun f : Fin n →₀ ℕ => f j) e
      simp [Finsupp.single_apply] at h1
      exact htj h1.symm
    simp [hne]

/-- Dual functional on `Homog L n 3` yields a nonzero degree-3 polynomial `v ↦ b ((linForm v)^3)`. -/
lemma dual_homog3_poly_ne_zero [CharZero L] {n : ℕ} (b : Dual L (Homog L n 3)) (hb : b ≠ 0) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      MvPolynomial.C (b ⟨MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X k,
        ((MvPolynomial.isHomogeneous_X L i).mul (MvPolynomial.isHomogeneous_X L j)).mul
          (MvPolynomial.isHomogeneous_X L k)⟩) *
        (MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X k) : MvPolynomial (Fin n) L) ≠ 0 := by
  have hex : ∃ s : SymSlotP n 3,
      b ⟨MvPolynomial.monomial (slotFinsupp s) 1,
        isHomog_monomial _ _ (miDeg_slotFinsupp s)⟩ ≠ 0 := by
    by_contra hall; push Not at hall
    apply hb; apply LinearMap.ext; intro P
    have hP : P = ∑ s : SymSlotP n 3, P.1.coeff (slotFinsupp s) •
        (⟨MvPolynomial.monomial (slotFinsupp s) 1,
          isHomog_monomial _ _ (miDeg_slotFinsupp s)⟩ : Homog L n 3) := by
      have h1 : (homogEquiv L n 3) ((homogEquiv L n 3).symm P) = P :=
        (homogEquiv L n 3).apply_symm_apply P
      conv_lhs => rw [← h1]
      apply Subtype.ext
      change (∑ s : SymSlotP n 3, MvPolynomial.monomial (slotFinsupp s) (P.1.coeff (slotFinsupp s))) = _
      simp only [Submodule.coe_sum, SetLike.val_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hP, map_sum]
    exact Finset.sum_eq_zero fun s _ => by rw [map_smul, hall s, smul_zero]
  obtain ⟨s, hs⟩ := hex
  intro h0
  let α := slotFinsupp s
  have hc := congrArg (fun Q : MvPolynomial (Fin n) L => Q.coeff α) h0
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.X,
    MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial,
    AddMonoidAlgebra.coeff_zero, zero_apply] at hc
  let fib := (Finset.univ : Finset (Fin n × Fin n × Fin n)).filter
    fun p => α = Finsupp.single p.1 1 + Finsupp.single p.2.1 1 + Finsupp.single p.2.2 1
  have hfib_eq :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        b ⟨MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1) 1,
          by
            have hX := ((MvPolynomial.isHomogeneous_X L i).mul (MvPolynomial.isHomogeneous_X L j)).mul
              (MvPolynomial.isHomogeneous_X L k)
            simpa [MvPolynomial.X, MvPolynomial.monomial_mul_monomial] using hX⟩ *
          if α = Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1 then 1 else 0) =
      (fib.card : L) * b ⟨MvPolynomial.monomial α 1,
        isHomog_monomial _ _ (miDeg_slotFinsupp s)⟩ := by
    have hprod : (∑ p : Fin n × Fin n × Fin n,
        b ⟨MvPolynomial.monomial (Finsupp.single p.1 1 + Finsupp.single p.2.1 1 + Finsupp.single p.2.2 1) 1,
          by
            have hX := ((MvPolynomial.isHomogeneous_X L p.1).mul (MvPolynomial.isHomogeneous_X L p.2.1)).mul
              (MvPolynomial.isHomogeneous_X L p.2.2)
            simpa [MvPolynomial.X, MvPolynomial.monomial_mul_monomial] using hX⟩ *
          if α = Finsupp.single p.1 1 + Finsupp.single p.2.1 1 + Finsupp.single p.2.2 1 then 1 else 0) =
        ∑ p ∈ fib, b ⟨MvPolynomial.monomial α 1,
          isHomog_monomial _ _ (miDeg_slotFinsupp s)⟩ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs with he
      · rw [mul_one]; congr 1; apply Subtype.ext; dsimp only; rw [← he]
      · rw [mul_zero]
    have hsum1 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        b ⟨MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1) 1,
          by
            have hX := ((MvPolynomial.isHomogeneous_X L i).mul (MvPolynomial.isHomogeneous_X L j)).mul
              (MvPolynomial.isHomogeneous_X L k)
            simpa [MvPolynomial.X, MvPolynomial.monomial_mul_monomial] using hX⟩ *
          if α = Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1 then 1 else 0) =
        ∑ p : Fin n × Fin n × Fin n,
          b ⟨MvPolynomial.monomial (Finsupp.single p.1 1 + Finsupp.single p.2.1 1 + Finsupp.single p.2.2 1) 1,
            by
              have hX := ((MvPolynomial.isHomogeneous_X L p.1).mul (MvPolynomial.isHomogeneous_X L p.2.1)).mul
                (MvPolynomial.isHomogeneous_X L p.2.2)
              simpa [MvPolynomial.X, MvPolynomial.monomial_mul_monomial] using hX⟩ *
            if α = Finsupp.single p.1 1 + Finsupp.single p.2.1 1 + Finsupp.single p.2.2 1 then 1 else 0 := by
      simp only [Fintype.sum_prod_type]
    rw [hsum1, hprod, Finset.sum_const, nsmul_eq_mul]
  have hmem : (repT s 0, repT s 1, repT s 2) ∈ fib := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hprod := HigherOrderPDE.Waring.prod_X_repT s
    have h3 : (∏ k : Fin 3, (MvPolynomial.X (repT s k) : MvPolynomial (Fin n) ℝ)) =
        MvPolynomial.monomial (Finsupp.single (repT s 0) 1 + Finsupp.single (repT s 1) 1 +
          Finsupp.single (repT s 2) 1) 1 := by
      rw [Fin.prod_univ_three, MvPolynomial.X, MvPolynomial.X, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul, one_mul]
    rw [h3] at hprod
    have hc1 := congrArg (fun Q : MvPolynomial (Fin n) ℝ => Q.coeff (slotFinsupp s)) hprod
    rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial] at hc1
    simp only [↓reduceIte] at hc1
    by_contra hne
    change slotFinsupp s ≠ _ at hne
    simp only [hne, ↓reduceIte] at hc1
    exact zero_ne_one hc1
  have hpos : 0 < fib.card := Finset.card_pos.mpr ⟨_, hmem⟩
  rw [hfib_eq] at hc
  exact hs ((mul_eq_zero.mp hc).resolve_left (Nat.cast_ne_zero.mpr hpos.ne'))

/-- Finite grid test detection for `S₄(u, x) = (∂_x² u₃, ∂_x u₄)`:
for EVERY nonzero `x : Vec ℝ n` and EVERY nonzero `b : Dual L (Homog L n 1 × Homog L n 3)`,
there exists `v : Fin n → Fin 5` such that `b (∂_x² (L_v³), ∂_x (L_v⁴)) ≠ 0`. -/
lemma grid_detect_4 [Algebra ℝ L] [CharZero L] {n : ℕ}
    (x : Vec ℝ n) (hx : x ≠ 0) (b : Dual L (Homog L n 1 × Homog L n 3)) (hb : b ≠ 0) :
    ∃ v : Fin n → Fin 5,
      let w : Fin n → L := fun j => ((v j).1 : L)
      b (⟨dirDeriv (embed L x) (dirDeriv (embed L x) (linForm w ^ 3)), by
          rw [dirDeriv2_linForm_cube]; exact (MvPolynomial.homogeneousSubmodule _ _ 1).smul_mem _ (linForm_isHomog w)⟩,
         ⟨dirDeriv (embed L x) (linForm w ^ 4), by
          rw [dirDeriv_linForm_four]
          exact (MvPolynomial.homogeneousSubmodule _ _ 3).smul_mem _
            (by simpa using (linForm_isHomog w).pow 3)⟩) ≠ 0 := by
  let b₁ : Dual L (Homog L n 1) := b.comp (LinearMap.inl L (Homog L n 1) (Homog L n 3))
  let b₃ : Dual L (Homog L n 3) := b.comp (LinearMap.inr L (Homog L n 1) (Homog L n 3))
  let Lx : MvPolynomial (Fin n) L := ∑ j : Fin n, MvPolynomial.C (embed L x j) * MvPolynomial.X j
  have hLx_ne : Lx ≠ 0 := by
    have hex : ∃ j : Fin n, x j ≠ 0 := by
      by_contra h0; push Not at h0; exact hx (funext h0)
    obtain ⟨j, hj⟩ := hex
    intro h0
    have hc := congrArg (fun Q : MvPolynomial (Fin n) L => Q.coeff (Finsupp.single j 1)) h0
    simp only [Lx, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.X,
      MvPolynomial.coeff_monomial, AddMonoidAlgebra.coeff_zero, zero_apply] at hc
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at hc
    · have : embed L x j = 0 := by simpa using hc
      exact hj ((map_eq_zero_iff (algebraMap ℝ L) (algebraMap ℝ L).injective).mp this)
    · intro t _ htj
      have hne : Finsupp.single j (1 : ℕ) ≠ Finsupp.single t 1 := fun e => by
        have h1 := congrArg (fun f : Fin n →₀ ℕ => f j) e
        simp [Finsupp.single_apply] at h1
        exact htj h1.symm
      simp [hne]
  have hLx_hom : Lx.IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ =>
      (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X L j)
  let Q₁ : MvPolynomial (Fin n) L :=
    ∑ j : Fin n, MvPolynomial.C (b₁ ⟨MvPolynomial.X j, MvPolynomial.isHomogeneous_X L j⟩) *
      MvPolynomial.X j
  let Q₃ : MvPolynomial (Fin n) L :=
    ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      MvPolynomial.C (b₃ ⟨MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X k,
        ((MvPolynomial.isHomogeneous_X L i).mul (MvPolynomial.isHomogeneous_X L j)).mul
          (MvPolynomial.isHomogeneous_X L k)⟩) *
        (MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X k)
  have hQ₁_hom : Q₁.IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ =>
      (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X L j)
  have hQ₃_hom : Q₃.IsHomogeneous 3 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ =>
      MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ =>
        MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ =>
          (MvPolynomial.isHomogeneous_C _ _).mul
            (((MvPolynomial.isHomogeneous_X L i).mul (MvPolynomial.isHomogeneous_X L j)).mul
              (MvPolynomial.isHomogeneous_X L k))
  let P₃ : MvPolynomial (Fin n) L := MvPolynomial.C (6 : L) * Lx ^ 2 * Q₁
  let P₄ : MvPolynomial (Fin n) L := MvPolynomial.C (4 : L) * Lx * Q₃
  have hP₃_hom : P₃.IsHomogeneous 3 := by
    have h2 : (Lx ^ 2).IsHomogeneous 2 := by simpa [pow_two] using hLx_hom.mul hLx_hom
    simpa [P₃] using ((MvPolynomial.isHomogeneous_C _ _).mul h2).mul hQ₁_hom
  have hP₄_hom : P₄.IsHomogeneous 4 := by
    simpa [P₄] using ((MvPolynomial.isHomogeneous_C _ _).mul hLx_hom).mul hQ₃_hom
  let P : MvPolynomial (Fin n) L := P₃ + P₄
  have hP_ne : P ≠ 0 := by
    intro h0
    have hcomp3 : P₃ = 0 := by
      have hc := congrArg (MvPolynomial.homogeneousComponent 3) h0
      rw [map_add, map_zero, homogComponent_eq_self hP₃_hom,
        homogComponent_eq_zero_of_ne (by decide) hP₄_hom, add_zero] at hc
      exact hc
    have hcomp4 : P₄ = 0 := by
      have hc := congrArg (MvPolynomial.homogeneousComponent 4) h0
      rw [map_add, map_zero, homogComponent_eq_zero_of_ne (by decide) hP₃_hom,
        homogComponent_eq_self hP₄_hom, zero_add] at hc
      exact hc
    have hb1_0 : b₁ = 0 := by
      by_contra hne
      have hQ1 : Q₁ ≠ 0 := dual_homog1_poly_ne_zero b₁ hne
      have h6 : (MvPolynomial.C (6 : L) : MvPolynomial (Fin n) L) ≠ 0 := by
        intro e; exact (by norm_num : (6 : L) ≠ 0) (MvPolynomial.C_injective _ _ (e.trans (map_zero _).symm))
      exact mul_ne_zero (mul_ne_zero h6 (pow_ne_zero 2 hLx_ne)) hQ1 hcomp3
    have hb3_0 : b₃ = 0 := by
      by_contra hne
      have hQ3 : Q₃ ≠ 0 := dual_homog3_poly_ne_zero b₃ hne
      have h4 : (MvPolynomial.C (4 : L) : MvPolynomial (Fin n) L) ≠ 0 := by
        intro e; exact (by norm_num : (4 : L) ≠ 0) (MvPolynomial.C_injective _ _ (e.trans (map_zero _).symm))
      exact mul_ne_zero (mul_ne_zero h4 hLx_ne) hQ3 hcomp4
    apply hb
    apply LinearMap.ext; rintro ⟨u₁, u₃⟩
    rw [show (u₁, u₃) = (u₁, 0) + (0, u₃) by simp, map_add]
    have h1 : b (u₁, 0) = 0 := LinearMap.congr_fun hb1_0 u₁
    have h3 : b (0, u₃) = 0 := LinearMap.congr_fun hb3_0 u₃
    rw [h1, h3, add_zero, LinearMap.zero_apply]
  have hP_deg : ∀ i : Fin n, P.degreeOf i ≤ 4 := by
    intro i
    refine (MvPolynomial.degreeOf_add_le i P₃ P₄).trans (max_le ?_ ?_)
    · exact (MvPolynomial.degreeOf_le_totalDegree P₃ i).trans (hP₃_hom.totalDegree_le.trans (by decide))
    · exact (MvPolynomial.degreeOf_le_totalDegree P₄ i).trans hP₄_hom.totalDegree_le
  obtain ⟨v, hv⟩ := exists_eval_ne_zero_of_degreeOf_le P hP_ne hP_deg
  refine ⟨v, ?_⟩
  let w : Fin n → L := fun j => ((v j).1 : L)
  have hw3 : (linForm w ^ 3).IsHomogeneous 3 := by simpa using (linForm_isHomog w).pow 3
  have hd2_hom : (dirDeriv (embed L x) (dirDeriv (embed L x) (linForm w ^ 3))).IsHomogeneous 1 := by
    rw [dirDeriv2_linForm_cube]; exact (MvPolynomial.homogeneousSubmodule _ _ 1).smul_mem _ (linForm_isHomog w)
  have hd4_hom : (dirDeriv (embed L x) (linForm w ^ 4)).IsHomogeneous 3 := by
    rw [dirDeriv_linForm_four]; exact (MvPolynomial.homogeneousSubmodule _ _ 3).smul_mem _ hw3
  have hev_Lx : MvPolynomial.eval w Lx = ∑ j : Fin n, w j * embed L x j := by
    simp only [Lx, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hev_Q1 : MvPolynomial.eval w Q₁ = b₁ ⟨linForm w, linForm_isHomog w⟩ := by
    simp only [Q₁, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hlin : (⟨linForm w, linForm_isHomog w⟩ : Homog L n 1) =
        ∑ j : Fin n, w j • (⟨MvPolynomial.X j, MvPolynomial.isHomogeneous_X L j⟩ : Homog L n 1) := by
      apply Subtype.ext; simp [linForm]
    rw [hlin, map_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have hev_Q3 : MvPolynomial.eval w Q₃ = b₃ ⟨linForm w ^ 3, hw3⟩ := by
    simp only [Q₃, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hcub : (⟨linForm w ^ 3, hw3⟩ : Homog L n 3) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (w i * w j * w k) •
          (⟨MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X k,
            ((MvPolynomial.isHomogeneous_X L i).mul (MvPolynomial.isHomogeneous_X L j)).mul
              (MvPolynomial.isHomogeneous_X L k)⟩ : Homog L n 3) := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, SetLike.val_smul]
      change linForm w ^ 3 = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        (w i * w j * w k) • (MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X k)
      rw [pow_three, linForm]
      calc (∑ i, w i • MvPolynomial.X i) * ((∑ j, w j • MvPolynomial.X j) * (∑ k, w k • MvPolynomial.X k))
          = (∑ i, w i • MvPolynomial.X i) * (∑ j, ∑ k, (w j • MvPolynomial.X j) * (w k • MvPolynomial.X k)) := by
            congr 1; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
        _ = ∑ i, ∑ j, ∑ k, (w i • MvPolynomial.X i) * ((w j • MvPolynomial.X j) * (w k • MvPolynomial.X k)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
        _ = _ := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun k _ => ?_
            rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
              Algebra.mul_smul_comm, Algebra.mul_smul_comm, smul_smul, smul_smul,
              mul_assoc (MvPolynomial.X i)]
            congr 1; ring
    rw [hcub, map_sum]
    simp_rw [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  have hval : b (⟨dirDeriv (embed L x) (dirDeriv (embed L x) (linForm w ^ 3)), hd2_hom⟩,
      ⟨dirDeriv (embed L x) (linForm w ^ 4), hd4_hom⟩) = MvPolynomial.eval w P := by
    have hsplit : ∀ (u₁ : Homog L n 1) (u₃ : Homog L n 3), b (u₁, u₃) = b₁ u₁ + b₃ u₃ := fun u₁ u₃ => by
      rw [show (u₁, u₃) = (u₁, 0) + (0, u₃) by simp, map_add]; rfl
    rw [hsplit]
    have h1 : (⟨dirDeriv (embed L x) (dirDeriv (embed L x) (linForm w ^ 3)), hd2_hom⟩ : Homog L n 1) =
        (6 * (∑ j : Fin n, w j * embed L x j) ^ 2) • ⟨linForm w, linForm_isHomog w⟩ := by
      apply Subtype.ext; exact dirDeriv2_linForm_cube (embed L x) w
    have h3 : (⟨dirDeriv (embed L x) (linForm w ^ 4), hd4_hom⟩ : Homog L n 3) =
        (4 * (∑ j : Fin n, w j * embed L x j)) • ⟨linForm w ^ 3, hw3⟩ := by
      apply Subtype.ext; exact dirDeriv_linForm_four (embed L x) w
    rw [h1, h3, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp only [P, P₃, P₄, map_add, map_mul, map_pow, MvPolynomial.eval_C, hev_Lx, hev_Q1, hev_Q3]
  change b (⟨dirDeriv (embed L x) (dirDeriv (embed L x) (linForm w ^ 3)), hd2_hom⟩,
    ⟨dirDeriv (embed L x) (linForm w ^ 4), hd4_hom⟩) ≠ 0
  rw [hval]
  exact hv

/-- Finite grid test detection for `S₃(u, x) = ∂_x² u₃`:
for EVERY nonzero `x : Vec ℝ n` and EVERY nonzero `b : Dual L (Homog L n 1)`,
there exists `v : Fin n → Fin 4` such that `b (∂_x² (L_v³)) ≠ 0`. -/
lemma grid_detect_3 [Algebra ℝ L] [CharZero L] {n : ℕ}
    (x : Vec ℝ n) (hx : x ≠ 0) (b : Dual L (Homog L n 1)) (hb : b ≠ 0) :
    ∃ v : Fin n → Fin 4,
      let w : Fin n → L := fun j => ((v j).1 : L)
      b ⟨dirDeriv (embed L x) (dirDeriv (embed L x) (linForm w ^ 3)), by
          rw [dirDeriv2_linForm_cube]; exact (MvPolynomial.homogeneousSubmodule _ _ 1).smul_mem _ (linForm_isHomog w)⟩ ≠ 0 := by
  let Lx : MvPolynomial (Fin n) L := ∑ j : Fin n, MvPolynomial.C (embed L x j) * MvPolynomial.X j
  have hLx_ne : Lx ≠ 0 := by
    have hex : ∃ j : Fin n, x j ≠ 0 := by
      by_contra h0; push Not at h0; exact hx (funext h0)
    obtain ⟨j, hj⟩ := hex
    intro h0
    have hc := congrArg (fun Q : MvPolynomial (Fin n) L => Q.coeff (Finsupp.single j 1)) h0
    simp only [Lx, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.X,
      MvPolynomial.coeff_monomial, AddMonoidAlgebra.coeff_zero, zero_apply] at hc
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at hc
    · have : embed L x j = 0 := by simpa using hc
      exact hj ((map_eq_zero_iff (algebraMap ℝ L) (algebraMap ℝ L).injective).mp this)
    · intro t _ htj
      have hne : Finsupp.single j (1 : ℕ) ≠ Finsupp.single t 1 := fun e => by
        have h1 := congrArg (fun f : Fin n →₀ ℕ => f j) e
        simp [Finsupp.single_apply] at h1
        exact htj h1.symm
      simp [hne]
  have hLx_hom : Lx.IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ =>
      (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X L j)
  let Q₁ : MvPolynomial (Fin n) L :=
    ∑ j : Fin n, MvPolynomial.C (b ⟨MvPolynomial.X j, MvPolynomial.isHomogeneous_X L j⟩) *
      MvPolynomial.X j
  have hQ₁_hom : Q₁.IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ =>
      (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X L j)
  let P : MvPolynomial (Fin n) L := MvPolynomial.C (6 : L) * Lx ^ 2 * Q₁
  have hP_hom : P.IsHomogeneous 3 := by
    have h2 : (Lx ^ 2).IsHomogeneous 2 := by simpa [pow_two] using hLx_hom.mul hLx_hom
    simpa [P] using ((MvPolynomial.isHomogeneous_C _ _).mul h2).mul hQ₁_hom
  have hP_ne : P ≠ 0 := by
    have h6 : (MvPolynomial.C (6 : L) : MvPolynomial (Fin n) L) ≠ 0 := by
      intro e; exact (by norm_num : (6 : L) ≠ 0) (MvPolynomial.C_injective _ _ (e.trans (map_zero _).symm))
    exact mul_ne_zero (mul_ne_zero h6 (pow_ne_zero 2 hLx_ne)) (dual_homog1_poly_ne_zero b hb)
  have hP_deg : ∀ i : Fin n, P.degreeOf i ≤ 3 := fun i =>
    (MvPolynomial.degreeOf_le_totalDegree P i).trans hP_hom.totalDegree_le
  obtain ⟨v, hv⟩ := exists_eval_ne_zero_of_degreeOf_le P hP_ne hP_deg
  refine ⟨v, ?_⟩
  let w : Fin n → L := fun j => ((v j).1 : L)
  have hd2_hom : (dirDeriv (embed L x) (dirDeriv (embed L x) (linForm w ^ 3))).IsHomogeneous 1 := by
    rw [dirDeriv2_linForm_cube]; exact (MvPolynomial.homogeneousSubmodule _ _ 1).smul_mem _ (linForm_isHomog w)
  have hev_Lx : MvPolynomial.eval w Lx = ∑ j : Fin n, w j * embed L x j := by
    simp only [Lx, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hev_Q1 : MvPolynomial.eval w Q₁ = b ⟨linForm w, linForm_isHomog w⟩ := by
    simp only [Q₁, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hlin : (⟨linForm w, linForm_isHomog w⟩ : Homog L n 1) =
        ∑ j : Fin n, w j • (⟨MvPolynomial.X j, MvPolynomial.isHomogeneous_X L j⟩ : Homog L n 1) := by
      apply Subtype.ext; simp [linForm]
    rw [hlin, map_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have h1 : (⟨dirDeriv (embed L x) (dirDeriv (embed L x) (linForm w ^ 3)), hd2_hom⟩ : Homog L n 1) =
      (6 * (∑ j : Fin n, w j * embed L x j) ^ 2) • ⟨linForm w, linForm_isHomog w⟩ := by
    apply Subtype.ext; exact dirDeriv2_linForm_cube (embed L x) w
  change b ⟨dirDeriv (embed L x) (dirDeriv (embed L x) (linForm w ^ 3)), hd2_hom⟩ ≠ 0
  rw [h1, map_smul, smul_eq_mul]
  change MvPolynomial.eval w P ≠ 0 at hv
  simpa [P, map_mul, map_pow, MvPolynomial.eval_C, hev_Lx, hev_Q1] using hv

end PolyDetect

/-! ### 5. Conormal Good-Direction Theorems (`good_direction_4` and `good_direction_3`) -/

section GoodDirections

variable {n q : ℕ} {L : Type} [Field L] [Algebra ℝ L]

/-- Evaluation symbol `S₄(ξ) : PolyJet L n 4 →ₗ[L] Homog L n 1 × Homog L n 3`,
sending `u ↦ (∂_ξ² u₃, ∂_ξ u₄)`. -/
def sym4At (ξ : Fin n → L) : PolyJet L n 4 →ₗ[L] (Homog L n 1 × Homog L n 3) where
  toFun u :=
    (⟨dirDeriv ξ (dirDeriv ξ (homogPart 3 u.1).1), by
        have h3 := (homogPart 3 u.1).2
        have hd1 (P : MvPolynomial (Fin n) L) (m : ℕ) (hP : P.IsHomogeneous (m + 1)) :
            (dirDeriv ξ P).IsHomogeneous m := by
          rw [dirDeriv_apply]
          exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ =>
            (MvPolynomial.homogeneousSubmodule _ _ m).smul_mem _
              (isHomog_pderiv i hP)
        exact hd1 _ 1 (hd1 _ 2 h3)⟩,
     ⟨dirDeriv ξ (homogPart 4 u.1).1, by
        rw [dirDeriv_apply]
        exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ =>
          (MvPolynomial.homogeneousSubmodule _ _ 3).smul_mem _
            (isHomog_pderiv i (homogPart 4 u.1).2)⟩)
  map_add' u v := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · simp [homogPart, map_add]
    · simp [homogPart, map_add]
  map_smul' c u := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · simp [homogPart, map_smul]
    · simp [homogPart, map_smul]

/-- Evaluation symbol `S₃(ξ) : PolyJet L n 3 →ₗ[L] Homog L n 1`, sending `u ↦ ∂_ξ² u₃`. -/
def sym3At (ξ : Fin n → L) : PolyJet L n 3 →ₗ[L] Homog L n 1 where
  toFun u :=
    ⟨dirDeriv ξ (dirDeriv ξ (homogPart 3 u.1).1), by
      have hd1 (P : MvPolynomial (Fin n) L) (m : ℕ) (hP : P.IsHomogeneous (m + 1)) :
          (dirDeriv ξ P).IsHomogeneous m := by
        rw [dirDeriv_apply]
        exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ =>
          (MvPolynomial.homogeneousSubmodule _ _ m).smul_mem _
            (isHomog_pderiv i hP)
      exact hd1 _ 1 (hd1 _ 2 (homogPart 3 u.1).2)⟩
  map_add' u v := Subtype.ext (by simp [homogPart, map_add])
  map_smul' c u := Subtype.ext (by simp [homogPart, map_smul])

lemma smulRight_mem_relationsJet4_stacked (p : Point n q L)
    (x : Vec ℝ n) {u : PolyJet L n 4} (hu : jetMap p 4 u = 0)
    (hs : sym4At (embed L x) u = 0)
    {b : Dual L (Homog L n 1 × Homog L n 3)} {c : Dual L (Vec L q)}
    (hcb : c.comp (jetMap p 4) = b.comp (sym4At (embed L x))) :
    c.smulRight u ∈ relationsJet p 4 := by
  simp only [relationsJet, Submodule.mem_iInf, LinearMap.mem_ker]
  intro δ
  rw [traceFormJet_smulRight]
  have hv : varyJet p 4 δ u = -jetMap p 4 (dPolyJet δ u) := by
    ext r
    rw [varyJet_eq_sub, hu, Pi.zero_apply, map_zero, zero_sub, Pi.neg_apply]
  rw [hv, map_neg]
  have h1 : c (jetMap p 4 (dPolyJet δ u)) = b (sym4At (embed L x) (dPolyJet δ u)) :=
    LinearMap.congr_fun hcb (dPolyJet δ u)
  rw [h1]
  have hξ : ∀ i : Fin n, δ (embed L x i) = 0 := fun i => Derivation.map_algebraMap δ (x i)
  have hzero : sym4At (embed L x) (dPolyJet δ u) = 0 := by
    have hs1 : dirDeriv (embed L x) (dirDeriv (embed L x) (homogPart 3 u.1).1) = 0 :=
      congrArg (fun z => z.1.1) hs
    have hs4 : dirDeriv (embed L x) (homogPart 4 u.1).1 = 0 :=
      congrArg (fun z => z.2.1) hs
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change dirDeriv (embed L x) (dirDeriv (embed L x) (homogPart 3 (dPoly δ u.1)).1) = 0
      rw [dPoly_homogPart, ← dPoly_dirDeriv2 δ (embed L x) hξ, hs1, map_zero]
    · change dirDeriv (embed L x) (homogPart 4 (dPoly δ u.1)).1 = 0
      rw [dPoly_homogPart, ← dPoly_dirDeriv δ (embed L x) hξ, hs4, map_zero]
  rw [hzero, map_zero, neg_zero]

lemma smulRight_mem_relationsJet3_stacked (p : Point n q L)
    (x : Vec ℝ n) {u : PolyJet L n 3} (hu : jetMap p 3 u = 0)
    (hs : sym3At (embed L x) u = 0)
    {b : Dual L (Homog L n 1)} {c : Dual L (Vec L q)}
    (hcb : c.comp (jetMap p 3) = b.comp (sym3At (embed L x))) :
    c.smulRight u ∈ relationsJet p 3 := by
  simp only [relationsJet, Submodule.mem_iInf, LinearMap.mem_ker]
  intro δ
  rw [traceFormJet_smulRight]
  have hv : varyJet p 3 δ u = -jetMap p 3 (dPolyJet δ u) := by
    ext r
    rw [varyJet_eq_sub, hu, Pi.zero_apply, map_zero, zero_sub, Pi.neg_apply]
  rw [hv, map_neg]
  have h1 : c (jetMap p 3 (dPolyJet δ u)) = b (sym3At (embed L x) (dPolyJet δ u)) :=
    LinearMap.congr_fun hcb (dPolyJet δ u)
  rw [h1]
  have hξ : ∀ i : Fin n, δ (embed L x i) = 0 := fun i => Derivation.map_algebraMap δ (x i)
  have hzero : sym3At (embed L x) (dPolyJet δ u) = 0 := by
    have hs1 : dirDeriv (embed L x) (dirDeriv (embed L x) (homogPart 3 u.1).1) = 0 :=
      congrArg Subtype.val hs
    apply Subtype.ext
    change dirDeriv (embed L x) (dirDeriv (embed L x) (homogPart 3 (dPoly δ u.1)).1) = 0
    rw [dPoly_homogPart, ← dPoly_dirDeriv2 δ (embed L x) hξ, hs1, map_zero]
  rw [hzero, map_zero, neg_zero]

/-- **Good Real Direction for 4-Jets (`good_direction_4`)**:
for ALL `n ≥ 1` and `q > qThreshold n`, if `twoJetMap_injective` and `finrank (relationsJet p 4) ≤ n`,
there exists `x : Vec ℝ n` (`x ≠ 0`) with `FullColRank p (embed L x)`. -/
theorem good_direction_4 [CharZero L] (hn : 0 < n) (hq : qThreshold n < q)
    (p : Point n q L)
    (h2inj : Function.Injective (jetMap p 2))
    (hlow : Module.finrank L (relationsJet p 4) ≤ n) :
    ∃ x : Vec ℝ n, x ≠ 0 ∧
      ∀ u : PolyJet L n 4, jetMap p 4 u = 0 → sym4At (embed L x) u = 0 → u = 0 := by
  classical
  by_contra hbad
  push Not at hbad
  let Z := jetMap p 4
  let T := relationsJet p 4
  let B₄ := Homog L n 1 × Homog L n 3
  have hdimB4 : Module.finrank L B₄ = n + symDim n 3 := by
    rw [Module.finrank_prod, finrank_homog, finrank_homog, symDim_one hn]
  by_cases hk : Module.finrank L (LinearMap.ker Z) ≤ Module.finrank L B₄
  · let ι := Fin n → Fin 5
    let ℓ (v : ι) : Dual ℝ (Vec ℝ n) := {
      toFun := fun x => ∑ j : Fin n, ((v j).1 : ℝ) * x j
      map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring }
    let arg (v : ι) : PolyJet L n 4 :=
      let w : Fin n → L := fun j => ((v j).1 : L)
      ⟨linForm w ^ 3 + linForm w ^ 4,
        (PolyJet L n 4).add_mem
          (mem_polyJet_of_isHomogeneous (d := 3) (by decide) (by decide)
            (by simpa using (linForm_isHomog w).pow 3))
          (mem_polyJet_of_isHomogeneous (d := 4) (by decide) (by decide)
            (by simpa using (linForm_isHomog w).pow 4))⟩
    have harg_sym (v : ι) (x : Vec ℝ n) :
        let w : Fin n → L := fun j => ((v j).1 : L)
        sym4At (embed L x) (arg v) =
          (⟨dirDeriv (embed L x) (dirDeriv (embed L x) (linForm w ^ 3)), by
              rw [dirDeriv2_linForm_cube]; exact (MvPolynomial.homogeneousSubmodule _ _ 1).smul_mem _ (linForm_isHomog w)⟩,
           ⟨dirDeriv (embed L x) (linForm w ^ 4), by
              rw [dirDeriv_linForm_four]
              exact (MvPolynomial.homogeneousSubmodule _ _ 3).smul_mem _
                (by simpa using (linForm_isHomog w).pow 3)⟩) := by
      intro w
      have h3 : (linForm w ^ 3).IsHomogeneous 3 := by simpa using (linForm_isHomog w).pow 3
      have h4 : (linForm w ^ 4).IsHomogeneous 4 := by simpa using (linForm_isHomog w).pow 4
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · change dirDeriv (embed L x) (dirDeriv (embed L x)
            (MvPolynomial.homogeneousComponent 3 (linForm w ^ 3 + linForm w ^ 4))) = _
        rw [map_add, homogComponent_eq_self h3, homogComponent_eq_zero_of_ne (by decide) h4, add_zero]
      · change dirDeriv (embed L x)
            (MvPolynomial.homogeneousComponent 4 (linForm w ^ 3 + linForm w ^ 4)) = _
        rw [map_add, homogComponent_eq_zero_of_ne (by decide) h3, homogComponent_eq_self h4, zero_add]
    let M := Homog L n 3 × Homog L n 4
    let proj34 : PolyJet L n 4 →ₗ[L] M := {
      toFun := fun u => (homogPart 3 u.1, homogPart 4 u.1)
      map_add' := fun u v => Prod.ext
        (Subtype.ext (map_add (MvPolynomial.homogeneousComponent 3) u.1 v.1))
        (Subtype.ext (map_add (MvPolynomial.homogeneousComponent 4) u.1 v.1))
      map_smul' := fun c u => Prod.ext
        (Subtype.ext (map_smul (MvPolynomial.homogeneousComponent 3) c u.1))
        (Subtype.ext (map_smul (MvPolynomial.homogeneousComponent 4) c u.1)) }
    have hproj_ne : ∀ u : PolyJet L n 4, Z u = 0 → u ≠ 0 → proj34 u ≠ 0 := by
      intro u hu hu0 h34
      have h3 : (homogPart 3 u.1).1 = 0 := congrArg (fun z : M => z.1.1) h34
      have h4 : (homogPart 4 u.1).1 = 0 := congrArg (fun z : M => z.2.1) h34
      have hmem2 : u.1 ∈ PolyJet L n 2 := by
        have hsum := polyJet_eq_sum_homogPart u
        have hIcc : (Finset.Icc 1 4 : Finset ℕ) = {1, 2, 3, 4} := by decide
        rw [hIcc] at hsum
        have heq : u.1 = (homogPart 1 u.1).1 + (homogPart 2 u.1).1 := by
          simpa [h3, h4, add_assoc] using hsum
        rw [heq]
        exact (PolyJet L n 2).add_mem
          (mem_polyJet_of_isHomogeneous (d := 1) (by decide) (by decide) (homogPart 1 u.1).2)
          (mem_polyJet_of_isHomogeneous (d := 2) (by decide) (by decide) (homogPart 2 u.1).2)
      have hu2_zero : jetMap p 2 ⟨u.1, hmem2⟩ = 0 := hu
      have h0 : (⟨u.1, hmem2⟩ : PolyJet L n 2) = 0 := h2inj (hu2_zero.trans (map_zero _).symm)
      have hval : u.1 = 0 := congrArg Subtype.val h0
      exact hu0 (Subtype.ext hval)
    let e4 := polyJetEquiv L n 4
    let φT : (Vec L q →ₗ[L] PolyJet L n 4) ≃ₗ[L] (Vec L q →ₗ[L] (PolyJetIdx n 4 → L)) :=
      LinearEquiv.arrowCongr (LinearEquiv.refl L (Vec L q)) e4.symm
    obtain ⟨T', hT'⟩ : ∃ T' : Submodule L (Vec L q →ₗ[L] (PolyJetIdx n 4 → L)),
        T' = (relationsJet p 4).map φT.toLinearMap := ⟨_, rfl⟩
    have hdimT : Module.finrank L T' = Module.finrank L (relationsJet p 4) := by
      rw [hT']; exact (Submodule.equivMapOfInjective φT.toLinearMap φT.injective (relationsJet p 4)).symm.finrank_eq
    let M' := (SymSlotP n 3 → L) × (SymSlotP n 4 → L)
    let B4' := (SymSlotP n 1 → L) × (SymSlotP n 3 → L)
    let eM : M ≃ₗ[L] M' := (homogEquiv L n 3).symm.prodCongr (homogEquiv L n 4).symm
    let eB4 : B₄ ≃ₗ[L] B4' := (homogEquiv L n 1).symm.prodCongr (homogEquiv L n 3).symm
    let A (v : ι) : T' →ₗ[L] M' := {
      toFun := fun t => eM (proj34 (e4 (t.1 (Z (arg v)))))
      map_add' := fun t₁ t₂ => by simp
      map_smul' := fun c t => by simp }
    have hwit : ∀ x : Vec ℝ n, x ≠ 0 →
        ∃ t : T', (∃ v : ι, A v t ≠ 0) ∧
          (∀ v : ι, ℓ v x = 0 → A v t = 0) ∧
          (∀ v : ι, ∀ (w₃ : Homog L n 3) (w₄ : Homog L n 4), eM.symm (A v t) = (w₃, w₄) →
            dirDeriv (embed L x) (dirDeriv (embed L x) w₃.1) = 0 ∧
            dirDeriv (embed L x) w₄.1 = 0) := by
      intro x hx
      obtain ⟨u, huZ, huS, hu0⟩ := hbad x hx
      let Z' : (PolyJetIdx n 4 → L) →ₗ[L] Vec L q := Z.comp e4.toLinearMap
      let S' : (PolyJetIdx n 4 → L) →ₗ[L] B₄ := (sym4At (embed L x)).comp e4.toLinearMap
      let g := S'.comp (LinearMap.ker Z').subtype
      have huZ' : e4.symm u ∈ LinearMap.ker Z' := by
        change Z (e4 (e4.symm u)) = 0; rw [e4.apply_symm_apply]; exact huZ
      have huS' : g ⟨e4.symm u, huZ'⟩ = 0 := by
        change sym4At (embed L x) (e4 (e4.symm u)) = 0; rw [e4.apply_symm_apply]; exact huS
      have hker_pos : 0 < Module.finrank L (LinearMap.ker g) :=
        Module.finrank_pos_iff (R := L) (M := LinearMap.ker g) |>.mpr
          ⟨⟨(⟨⟨e4.symm u, huZ'⟩, huS'⟩ : LinearMap.ker g), 0, fun he =>
            hu0 (e4.symm.injective ((congrArg (fun z : LinearMap.ker g => z.1.1) he).trans (map_zero e4.symm).symm))⟩⟩
      have hrg := g.finrank_range_add_finrank_ker
      have hker_eq : Module.finrank L (LinearMap.ker Z') = Module.finrank L (LinearMap.ker Z) := by
        let ke : LinearMap.ker Z' ≃ₗ[L] LinearMap.ker Z :=
          { toFun := fun w => ⟨e4 w.1, w.2⟩
            invFun := fun w => ⟨e4.symm w.1, by change Z (e4 (e4.symm w.1)) = 0; rw [e4.apply_symm_apply]; exact w.2⟩
            map_add' := fun _ _ => Subtype.ext (map_add e4 _ _)
            map_smul' := fun _ _ => Subtype.ext (map_smul e4 _ _)
            left_inv := fun w => Subtype.ext (e4.symm_apply_apply w.1)
            right_inv := fun w => Subtype.ext (e4.apply_symm_apply w.1) }
        exact ke.finrank_eq
      obtain ⟨b, hb, hbg⟩ := Conormal.left_null g (by omega)
      have hmem_rg : b.comp (sym4At (embed L x)) ∈ LinearMap.range Z.dualMap := by
        rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
        intro w hw
        have hw' : e4.symm w ∈ LinearMap.ker Z' := by
          change Z (e4 (e4.symm w)) = 0; rw [e4.apply_symm_apply]; exact hw
        have h0 := LinearMap.congr_fun hbg ⟨e4.symm w, hw'⟩
        change b (sym4At (embed L x) (e4 (e4.symm w))) = 0 at h0
        rwa [e4.apply_symm_apply] at h0
      obtain ⟨c, hcb⟩ := hmem_rg
      let t : T' := ⟨φT (c.smulRight u), hT'.symm ▸
        Submodule.mem_map_of_mem (smulRight_mem_relationsJet4_stacked p x huZ huS hcb)⟩
      have hAv (v : ι) : A v t = b (sym4At (embed L x) (arg v)) • eM (proj34 u) := by
        change eM (proj34 (e4 (e4.symm (c (Z (arg v)) • u)))) = _
        rw [e4.apply_symm_apply, map_smul, map_smul]
        exact congrArg (· • eM (proj34 u)) (LinearMap.congr_fun hcb (arg v))
      refine ⟨t, ?_, ?_, ?_⟩
      · obtain ⟨v, hv⟩ := grid_detect_4 x hx b hb
        refine ⟨v, ?_⟩
        rw [hAv, harg_sym]
        exact smul_ne_zero hv (fun h0 => hproj_ne u huZ hu0 (eM.injective (h0.trans (map_zero eM).symm)))
      · intro v hℓ
        rw [hAv, harg_sym]
        have hdot : (∑ j : Fin n, ((v j).1 : L) * embed L x j) = 0 := by
          have : (∑ j : Fin n, ((v j).1 : ℝ) * x j) = 0 := hℓ
          have hmap := congrArg (algebraMap ℝ L) this
          simpa [embed, map_sum, map_mul] using hmap
        let w : Fin n → L := fun j => ((v j).1 : L)
        have hd2_hom : (dirDeriv (embed L x) (dirDeriv (embed L x) (linForm w ^ 3))).IsHomogeneous 1 := by
          rw [dirDeriv2_linForm_cube]; exact (MvPolynomial.homogeneousSubmodule _ _ 1).smul_mem _ (linForm_isHomog w)
        have hd4_hom : (dirDeriv (embed L x) (linForm w ^ 4)).IsHomogeneous 3 := by
          rw [dirDeriv_linForm_four]
          exact (MvPolynomial.homogeneousSubmodule _ _ 3).smul_mem _ (by simpa using (linForm_isHomog w).pow 3)
        have hs0 : ((⟨dirDeriv (embed L x) (dirDeriv (embed L x) (linForm w ^ 3)), hd2_hom⟩,
            ⟨dirDeriv (embed L x) (linForm w ^ 4), hd4_hom⟩) : B₄) = 0 := by
          refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
          · dsimp only; rw [dirDeriv2_linForm_cube, hdot]; simp
          · dsimp only; rw [dirDeriv_linForm_four, hdot]; simp
        change b (⟨dirDeriv (embed L x) (dirDeriv (embed L x) (linForm w ^ 3)), hd2_hom⟩,
            ⟨dirDeriv (embed L x) (linForm w ^ 4), hd4_hom⟩) • eM (proj34 u) = 0
        rw [hs0, map_zero, zero_smul]
      · intro v w₃ w₄ hEq
        rw [hAv, map_smul, eM.symm_apply_apply] at hEq
        have h3eq : w₃.1 = b (sym4At (embed L x) (arg v)) • (homogPart 3 u.1).1 :=
          (congrArg (fun z : M => z.1.1) hEq).symm
        have h4eq : w₄.1 = b (sym4At (embed L x) (arg v)) • (homogPart 4 u.1).1 :=
          (congrArg (fun z : M => z.2.1) hEq).symm
        have hu3 : dirDeriv (embed L x) (dirDeriv (embed L x) (homogPart 3 u.1).1) = 0 :=
          congrArg (fun z : B₄ => z.1.1) huS
        have hu4 : dirDeriv (embed L x) (homogPart 4 u.1).1 = 0 :=
          congrArg (fun z : B₄ => z.2.1) huS
        rw [h3eq, h4eq, dirDeriv_smul_poly, dirDeriv_smul_poly, dirDeriv_smul_poly, hu3, hu4, smul_zero]
        exact ⟨rfl, rfl⟩
    let Act := {v : ι // ∃ t : T', A v t ≠ 0}
    let witness (v : Act) : M := eM.symm (A v.1 v.2.choose)
    have hw_ne (v : Act) : witness v ≠ 0 := fun h0 =>
      v.2.choose_spec (eM.symm.injective (h0.trans (map_zero eM.symm).symm))
    have hex_poly (v : Act) : ∃ Q : MvPolynomial (Fin n) L, Q ≠ 0 ∧
        ∀ x : Vec ℝ n, MvPolynomial.eval (embed L x) Q ≠ 0 →
          dirDeriv (embed L x) (dirDeriv (embed L x) (witness v).1.1) ≠ 0 ∨
          dirDeriv (embed L x) (witness v).2.1 ≠ 0 := by
      by_cases h3 : (witness v).1 ≠ 0
      · obtain ⟨α, hQ⟩ := homog3_dirDeriv2_poly_ne_zero (witness v).1 h3
        refine ⟨_, hQ, fun x hx => Or.inl fun hz => hx ?_⟩
        have hev : MvPolynomial.eval (embed L x)
            (∑ a : Fin n, ∑ b : Fin n,
              MvPolynomial.C ((MvPolynomial.pderiv a (MvPolynomial.pderiv b (witness v).1.1)).coeff α) *
                (MvPolynomial.X a * MvPolynomial.X b)) =
            (dirDeriv (embed L x) (dirDeriv (embed L x) (witness v).1.1)).coeff α := by
          simp only [dirDeriv_apply, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
            MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          have hlin : MvPolynomial.pderiv b (embed L x a • MvPolynomial.pderiv a (witness v).1.1) =
              embed L x a • MvPolynomial.pderiv b (MvPolynomial.pderiv a (witness v).1.1) :=
            (MvPolynomial.pderiv b).toLinearMap.map_smul _ _
          rw [hlin, AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul, MvPolynomial.pderiv_comm b a]
          ring
        rw [hev, hz, AddMonoidAlgebra.coeff_zero, zero_apply]
      · have h4 : (witness v).2 ≠ 0 := fun h4 => hw_ne v (Prod.ext (not_not.mp h3) h4)
        obtain ⟨α, hQ⟩ := homog4_dirDeriv_poly_ne_zero (witness v).2 h4
        refine ⟨_, hQ, fun x hx => Or.inr fun hz => hx ?_⟩
        have hev : MvPolynomial.eval (embed L x)
            (∑ j : Fin n, MvPolynomial.C ((MvPolynomial.pderiv j (witness v).2.1).coeff α) *
              MvPolynomial.X j) =
            (dirDeriv (embed L x) (witness v).2.1).coeff α := by
          simp only [dirDeriv_apply, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
            MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun j _ => mul_comm _ _
        rw [hev, hz, AddMonoidAlgebra.coeff_zero, zero_apply]
    choose Q hQ_ne hQ_ev using hex_poly
    let Qprod : MvPolynomial (Fin n) L := ∏ v : Act, Q v
    have hQprod_ne : Qprod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ => hQ_ne v
    obtain ⟨x, hx_ne, hx_ev⟩ := exists_real_eval_ne_zero hn Qprod hQprod_ne
    obtain ⟨t, ⟨v, hv_ne⟩, _, hv_kill⟩ := hwit x hx_ne
    let vAct : Act := ⟨v, t, hv_ne⟩
    have hQv : MvPolynomial.eval (embed L x) (Q vAct) ≠ 0 := by
      intro h0
      apply hx_ev
      simp only [Qprod, map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ vAct) h0
    let ev0 : M →ₗ[L] B₄ := {
      toFun := fun w =>
        (⟨dirDeriv (embed L x) (dirDeriv (embed L x) w.1.1), by
            have hd1 (P : MvPolynomial (Fin n) L) (m : ℕ) (hP : P.IsHomogeneous (m + 1)) :
                (dirDeriv (embed L x) P).IsHomogeneous m := by
              rw [dirDeriv_apply]
              exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ =>
                (MvPolynomial.homogeneousSubmodule _ _ m).smul_mem _
                  (isHomog_pderiv i hP)
            exact hd1 _ 1 (hd1 _ 2 w.1.2)⟩,
         ⟨dirDeriv (embed L x) w.2.1, by
            rw [dirDeriv_apply]
            exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ =>
              (MvPolynomial.homogeneousSubmodule _ _ 3).smul_mem _
                (isHomog_pderiv i w.2.2)⟩)
      map_add' := fun w₁ w₂ => by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change dirDeriv (embed L x) (dirDeriv (embed L x) (w₁.1.1 + w₂.1.1)) =
            dirDeriv (embed L x) (dirDeriv (embed L x) w₁.1.1) +
              dirDeriv (embed L x) (dirDeriv (embed L x) w₂.1.1)
          simp [map_add]
        · change dirDeriv (embed L x) (w₁.2.1 + w₂.2.1) =
            dirDeriv (embed L x) w₁.2.1 + dirDeriv (embed L x) w₂.2.1
          simp [map_add]
      map_smul' := fun c w => by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change dirDeriv (embed L x) (dirDeriv (embed L x) (c • w.1.1)) =
            c • dirDeriv (embed L x) (dirDeriv (embed L x) w.1.1)
          simp
        · change dirDeriv (embed L x) (c • w.2.1) = c • dirDeriv (embed L x) w.2.1
          simp }
    let ev : LinearMap.range (A v) →ₗ[L] B4' :=
      (eB4.toLinearMap.comp (ev0.comp eM.symm.toLinearMap)).comp (LinearMap.range (A v)).subtype
    have hev_wit : ev ⟨A v vAct.2.choose, vAct.2.choose, rfl⟩ ≠ 0 := by
      intro h0
      have h0' : ev0 (witness vAct) = 0 := eB4.injective (h0.trans (map_zero eB4).symm)
      rcases hQ_ev vAct x hQv with h3 | h4
      · exact h3 (congrArg (fun z : B₄ => z.1.1) h0')
      · exact h4 (congrArg (fun z : B₄ => z.2.1) h0')
    have hrg_pos : 0 < Module.finrank L (LinearMap.range ev) :=
      Module.finrank_pos_iff (R := L) (M := LinearMap.range ev) |>.mpr
        ⟨⟨(⟨ev ⟨A v vAct.2.choose, vAct.2.choose, rfl⟩, ⟨_, rfl⟩⟩ : LinearMap.range ev), 0,
          fun e => hev_wit (congrArg Subtype.val e)⟩⟩
    have hker_ev : 0 < Module.finrank L (LinearMap.ker ev) := by
      have hev_t : ev ⟨A v t, t, rfl⟩ = 0 := by
        obtain ⟨h3, h4⟩ := hv_kill v (eM.symm (A v t)).1 (eM.symm (A v t)).2 rfl
        have h0 : ev0 (eM.symm (A v t)) = 0 := Prod.ext (Subtype.ext h3) (Subtype.ext h4)
        change eB4 (ev0 (eM.symm (A v t))) = 0
        rw [h0, map_zero]
      exact Module.finrank_pos_iff (R := L) (M := LinearMap.ker ev) |>.mpr
        ⟨⟨(⟨⟨A v t, t, rfl⟩, hev_t⟩ : LinearMap.ker ev), 0,
          fun e => hv_ne (congrArg (fun z : LinearMap.ker ev => z.1.1) e)⟩⟩
    have hR2 : 2 ≤ Module.finrank L (LinearMap.range (A v)) := by
      have h := ev.finrank_range_add_finrank_ker
      omega
    have hhw : ∀ y : Vec ℝ n, y ≠ 0 →
        ∃ s : T', (∃ w, A w s ≠ 0) ∧ ∀ w, ℓ w y = 0 → A w s = 0 := fun y hy => by
      obtain ⟨s, hs1, hs2, _⟩ := hwit y hy
      exact ⟨s, hs1, hs2⟩
    have hrest := Conormal.restricted (k := ℝ) (K := L) (V := Vec ℝ n) (T := ↥T') (L := M') ℓ A hhw v
    have hV : Module.finrank ℝ (Vec ℝ n) = n := by rw [Module.finrank_pi, Fintype.card_fin]
    rw [hV] at hrest
    change n + Module.finrank L (LinearMap.range (A v)) ≤ Module.finrank L T' + 1 at hrest
    omega
  · have hrg := Z.finrank_range_add_finrank_ker
    rw [finrank_polyJet_4 hn] at hrg
    have hW : Module.finrank L (Vec L q) = q := by rw [Module.finrank_pi, Fintype.card_fin]
    have hgap : Module.finrank L (LinearMap.range Z) < Module.finrank L (Vec L q) := by
      rw [hW]; unfold qThreshold at hq; omega
    have hdef := Conormal.deficient Z T
      (fun u hu c hc => smulRight_mem_relationsJet_of_plain p 4 hu hc) hgap
    change Module.finrank L (LinearMap.ker Z) ≤ Module.finrank L (relationsJet p 4) at hdef
    rw [hdimB4] at hk
    omega

/-- **Good Real Direction for 3-Jets (`good_direction_3`)**:
for ALL `n ≥ 1` and `q > qThreshold n`, if `twoJetMap_injective` and `finrank (relationsJet p 3) ≤ n`,
there exists `x : Vec ℝ n` (`x ≠ 0`) with `ThreeColRank p (embed L x)`. -/
theorem good_direction_3 [CharZero L] (hn : 0 < n) (hq : qThreshold n < q)
    (p : Point n q L)
    (h2inj : Function.Injective (jetMap p 2))
    (hlow : Module.finrank L (relationsJet p 3) ≤ n) :
    ∃ x : Vec ℝ n, x ≠ 0 ∧
      ∀ u : PolyJet L n 3, jetMap p 3 u = 0 → sym3At (embed L x) u = 0 → u = 0 := by
  classical
  by_contra hbad
  push Not at hbad
  let Z := jetMap p 3
  let T := relationsJet p 3
  let B₃ := Homog L n 1
  have hdimB3 : Module.finrank L B₃ = n := by rw [finrank_homog, symDim_one hn]
  by_cases hk : Module.finrank L (LinearMap.ker Z) ≤ Module.finrank L B₃
  · let ι := Fin n → Fin 4
    let ℓ (v : ι) : Dual ℝ (Vec ℝ n) := {
      toFun := fun x => ∑ j : Fin n, ((v j).1 : ℝ) * x j
      map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring }
    let arg (v : ι) : PolyJet L n 3 :=
      let w : Fin n → L := fun j => ((v j).1 : L)
      ⟨linForm w ^ 3,
        mem_polyJet_of_isHomogeneous (d := 3) (by decide) (by decide)
          (by simpa using (linForm_isHomog w).pow 3)⟩
    have harg_sym (v : ι) (x : Vec ℝ n) :
        let w : Fin n → L := fun j => ((v j).1 : L)
        sym3At (embed L x) (arg v) =
          ⟨dirDeriv (embed L x) (dirDeriv (embed L x) (linForm w ^ 3)), by
            rw [dirDeriv2_linForm_cube]; exact (MvPolynomial.homogeneousSubmodule _ _ 1).smul_mem _ (linForm_isHomog w)⟩ := by
      intro w
      have h3 : (linForm w ^ 3).IsHomogeneous 3 := by simpa using (linForm_isHomog w).pow 3
      apply Subtype.ext
      change dirDeriv (embed L x) (dirDeriv (embed L x) (MvPolynomial.homogeneousComponent 3 (linForm w ^ 3))) = _
      rw [homogComponent_eq_self h3]
    let proj3 : PolyJet L n 3 →ₗ[L] Homog L n 3 := {
      toFun := fun u => homogPart 3 u.1
      map_add' := fun u v => Subtype.ext (map_add (MvPolynomial.homogeneousComponent 3) u.1 v.1)
      map_smul' := fun c u => Subtype.ext (map_smul (MvPolynomial.homogeneousComponent 3) c u.1) }
    have hproj_ne : ∀ u : PolyJet L n 3, Z u = 0 → u ≠ 0 → proj3 u ≠ 0 := by
      intro u hu hu0 h3
      have h3' : (homogPart 3 u.1).1 = 0 := congrArg Subtype.val h3
      have hmem2 : u.1 ∈ PolyJet L n 2 := by
        have hsum := polyJet_eq_sum_homogPart u
        have hIcc : (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} := by decide
        rw [hIcc] at hsum
        have heq : u.1 = (homogPart 1 u.1).1 + (homogPart 2 u.1).1 := by
          simpa [h3', add_assoc] using hsum
        rw [heq]
        exact (PolyJet L n 2).add_mem
          (mem_polyJet_of_isHomogeneous (d := 1) (by decide) (by decide) (homogPart 1 u.1).2)
          (mem_polyJet_of_isHomogeneous (d := 2) (by decide) (by decide) (homogPart 2 u.1).2)
      have hu2_zero : jetMap p 2 ⟨u.1, hmem2⟩ = 0 := hu
      have h0 : (⟨u.1, hmem2⟩ : PolyJet L n 2) = 0 := h2inj (hu2_zero.trans (map_zero _).symm)
      have hval : u.1 = 0 := congrArg Subtype.val h0
      exact hu0 (Subtype.ext hval)
    let e3 := polyJetEquiv L n 3
    let φT : (Vec L q →ₗ[L] PolyJet L n 3) ≃ₗ[L] (Vec L q →ₗ[L] (PolyJetIdx n 3 → L)) :=
      LinearEquiv.arrowCongr (LinearEquiv.refl L (Vec L q)) e3.symm
    obtain ⟨T', hT'⟩ : ∃ T' : Submodule L (Vec L q →ₗ[L] (PolyJetIdx n 3 → L)),
        T' = (relationsJet p 3).map φT.toLinearMap := ⟨_, rfl⟩
    have hdimT : Module.finrank L T' = Module.finrank L (relationsJet p 3) := by
      rw [hT']; exact (Submodule.equivMapOfInjective φT.toLinearMap φT.injective (relationsJet p 3)).symm.finrank_eq
    let eM : Homog L n 3 ≃ₗ[L] (SymSlotP n 3 → L) := (homogEquiv L n 3).symm
    let eB3 : B₃ ≃ₗ[L] (SymSlotP n 1 → L) := (homogEquiv L n 1).symm
    let A (v : ι) : T' →ₗ[L] (SymSlotP n 3 → L) := {
      toFun := fun t => eM (proj3 (e3 (t.1 (Z (arg v)))))
      map_add' := fun t₁ t₂ => by simp
      map_smul' := fun c t => by simp }
    have hwit : ∀ x : Vec ℝ n, x ≠ 0 →
        ∃ t : T', (∃ v : ι, A v t ≠ 0) ∧
          (∀ v : ι, ℓ v x = 0 → A v t = 0) ∧
          (∀ v : ι, dirDeriv (embed L x) (dirDeriv (embed L x) (eM.symm (A v t)).1) = 0) := by
      intro x hx
      obtain ⟨u, huZ, huS, hu0⟩ := hbad x hx
      let Z' : (PolyJetIdx n 3 → L) →ₗ[L] Vec L q := Z.comp e3.toLinearMap
      let S' : (PolyJetIdx n 3 → L) →ₗ[L] B₃ := (sym3At (embed L x)).comp e3.toLinearMap
      let g := S'.comp (LinearMap.ker Z').subtype
      have huZ' : e3.symm u ∈ LinearMap.ker Z' := by
        change Z (e3 (e3.symm u)) = 0; rw [e3.apply_symm_apply]; exact huZ
      have huS' : g ⟨e3.symm u, huZ'⟩ = 0 := by
        change sym3At (embed L x) (e3 (e3.symm u)) = 0; rw [e3.apply_symm_apply]; exact huS
      have hker_pos : 0 < Module.finrank L (LinearMap.ker g) :=
        Module.finrank_pos_iff (R := L) (M := LinearMap.ker g) |>.mpr
          ⟨⟨(⟨⟨e3.symm u, huZ'⟩, huS'⟩ : LinearMap.ker g), 0, fun he =>
            hu0 (e3.symm.injective ((congrArg (fun z : LinearMap.ker g => z.1.1) he).trans (map_zero e3.symm).symm))⟩⟩
      have hrg := g.finrank_range_add_finrank_ker
      have hker_eq : Module.finrank L (LinearMap.ker Z') = Module.finrank L (LinearMap.ker Z) := by
        let ke : LinearMap.ker Z' ≃ₗ[L] LinearMap.ker Z :=
          { toFun := fun w => ⟨e3 w.1, w.2⟩
            invFun := fun w => ⟨e3.symm w.1, by change Z (e3 (e3.symm w.1)) = 0; rw [e3.apply_symm_apply]; exact w.2⟩
            map_add' := fun _ _ => Subtype.ext (map_add e3 _ _)
            map_smul' := fun _ _ => Subtype.ext (map_smul e3 _ _)
            left_inv := fun w => Subtype.ext (e3.symm_apply_apply w.1)
            right_inv := fun w => Subtype.ext (e3.apply_symm_apply w.1) }
        exact ke.finrank_eq
      obtain ⟨b, hb, hbg⟩ := Conormal.left_null g (by omega)
      have hmem_rg : b.comp (sym3At (embed L x)) ∈ LinearMap.range Z.dualMap := by
        rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
        intro w hw
        have hw' : e3.symm w ∈ LinearMap.ker Z' := by
          change Z (e3 (e3.symm w)) = 0; rw [e3.apply_symm_apply]; exact hw
        have h0 := LinearMap.congr_fun hbg ⟨e3.symm w, hw'⟩
        change b (sym3At (embed L x) (e3 (e3.symm w))) = 0 at h0
        rwa [e3.apply_symm_apply] at h0
      obtain ⟨c, hcb⟩ := hmem_rg
      let t : T' := ⟨φT (c.smulRight u), hT'.symm ▸
        Submodule.mem_map_of_mem (smulRight_mem_relationsJet3_stacked p x huZ huS hcb)⟩
      have hAv (v : ι) : A v t = b (sym3At (embed L x) (arg v)) • eM (proj3 u) := by
        change eM (proj3 (e3 (e3.symm (c (Z (arg v)) • u)))) = _
        rw [e3.apply_symm_apply, map_smul, map_smul]
        exact congrArg (· • eM (proj3 u)) (LinearMap.congr_fun hcb (arg v))
      refine ⟨t, ?_, ?_, ?_⟩
      · obtain ⟨v, hv⟩ := grid_detect_3 x hx b hb
        refine ⟨v, ?_⟩
        rw [hAv, harg_sym]
        exact smul_ne_zero hv (fun h0 => hproj_ne u huZ hu0 (eM.injective (h0.trans (map_zero eM).symm)))
      · intro v hℓ
        rw [hAv, harg_sym]
        have hdot : (∑ j : Fin n, ((v j).1 : L) * embed L x j) = 0 := by
          have : (∑ j : Fin n, ((v j).1 : ℝ) * x j) = 0 := hℓ
          have hmap := congrArg (algebraMap ℝ L) this
          simpa [embed, map_sum, map_mul] using hmap
        let w : Fin n → L := fun j => ((v j).1 : L)
        have hd2_hom : (dirDeriv (embed L x) (dirDeriv (embed L x) (linForm w ^ 3))).IsHomogeneous 1 := by
          rw [dirDeriv2_linForm_cube]; exact (MvPolynomial.homogeneousSubmodule _ _ 1).smul_mem _ (linForm_isHomog w)
        have hs0 : (⟨dirDeriv (embed L x) (dirDeriv (embed L x) (linForm w ^ 3)), hd2_hom⟩ : B₃) = 0 := by
          apply Subtype.ext; dsimp only; rw [dirDeriv2_linForm_cube, hdot]; simp
        change b ⟨dirDeriv (embed L x) (dirDeriv (embed L x) (linForm w ^ 3)), hd2_hom⟩ • eM (proj3 u) = 0
        rw [hs0, map_zero, zero_smul]
      · intro v
        rw [hAv, map_smul, eM.symm_apply_apply]
        have hu3 : dirDeriv (embed L x) (dirDeriv (embed L x) (homogPart 3 u.1).1) = 0 :=
          congrArg Subtype.val huS
        change dirDeriv (embed L x) (dirDeriv (embed L x)
          (b (sym3At (embed L x) (arg v)) • (homogPart 3 u.1).1)) = 0
        rw [dirDeriv_smul_poly, dirDeriv_smul_poly, hu3, smul_zero]
    let Act := {v : ι // ∃ t : T', A v t ≠ 0}
    let witness (v : Act) : Homog L n 3 := eM.symm (A v.1 v.2.choose)
    have hw_ne (v : Act) : witness v ≠ 0 := fun h0 =>
      v.2.choose_spec (eM.symm.injective (h0.trans (map_zero eM.symm).symm))
    have hex_poly (v : Act) : ∃ Q : MvPolynomial (Fin n) L, Q ≠ 0 ∧
        ∀ x : Vec ℝ n, MvPolynomial.eval (embed L x) Q ≠ 0 →
          dirDeriv (embed L x) (dirDeriv (embed L x) (witness v).1) ≠ 0 := by
      obtain ⟨α, hQ⟩ := homog3_dirDeriv2_poly_ne_zero (witness v) (hw_ne v)
      refine ⟨_, hQ, fun x hx hz => hx ?_⟩
      have hev : MvPolynomial.eval (embed L x)
          (∑ a : Fin n, ∑ b : Fin n,
            MvPolynomial.C ((MvPolynomial.pderiv a (MvPolynomial.pderiv b (witness v).1)).coeff α) *
              (MvPolynomial.X a * MvPolynomial.X b)) =
          (dirDeriv (embed L x) (dirDeriv (embed L x) (witness v).1)).coeff α := by
        simp only [dirDeriv_apply, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
          MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        have hlin : MvPolynomial.pderiv b (embed L x a • MvPolynomial.pderiv a (witness v).1) =
            embed L x a • MvPolynomial.pderiv b (MvPolynomial.pderiv a (witness v).1) :=
          (MvPolynomial.pderiv b).toLinearMap.map_smul _ _
        rw [hlin, AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul, MvPolynomial.pderiv_comm b a]
        ring
      rw [hev, hz, AddMonoidAlgebra.coeff_zero, zero_apply]
    choose Q hQ_ne hQ_ev using hex_poly
    let Qprod : MvPolynomial (Fin n) L := ∏ v : Act, Q v
    have hQprod_ne : Qprod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ => hQ_ne v
    obtain ⟨x, hx_ne, hx_ev⟩ := exists_real_eval_ne_zero hn Qprod hQprod_ne
    obtain ⟨t, ⟨v, hv_ne⟩, _, hv_kill⟩ := hwit x hx_ne
    let vAct : Act := ⟨v, t, hv_ne⟩
    have hQv : MvPolynomial.eval (embed L x) (Q vAct) ≠ 0 := by
      intro h0
      apply hx_ev
      simp only [Qprod, map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ vAct) h0
    let ev0 : Homog L n 3 →ₗ[L] B₃ := {
      toFun := fun w =>
        ⟨dirDeriv (embed L x) (dirDeriv (embed L x) w.1), by
          have hd1 (P : MvPolynomial (Fin n) L) (m : ℕ) (hP : P.IsHomogeneous (m + 1)) :
              (dirDeriv (embed L x) P).IsHomogeneous m := by
            rw [dirDeriv_apply]
            exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ =>
              (MvPolynomial.homogeneousSubmodule _ _ m).smul_mem _
                (isHomog_pderiv i hP)
          exact hd1 _ 1 (hd1 _ 2 w.2)⟩
      map_add' := fun w₁ w₂ => Subtype.ext (by
        change dirDeriv (embed L x) (dirDeriv (embed L x) (w₁.1 + w₂.1)) = _
        simp [map_add])
      map_smul' := fun c w => Subtype.ext (by
        change dirDeriv (embed L x) (dirDeriv (embed L x) (c • w.1)) =
          c • dirDeriv (embed L x) (dirDeriv (embed L x) w.1)
        simp) }
    let ev : LinearMap.range (A v) →ₗ[L] (SymSlotP n 1 → L) :=
      (eB3.toLinearMap.comp (ev0.comp eM.symm.toLinearMap)).comp (LinearMap.range (A v)).subtype
    have hev_wit : ev ⟨A v vAct.2.choose, vAct.2.choose, rfl⟩ ≠ 0 := fun h0 =>
      hQ_ev vAct x hQv (congrArg Subtype.val (eB3.injective (h0.trans (map_zero eB3).symm)))
    have hrg_pos : 0 < Module.finrank L (LinearMap.range ev) :=
      Module.finrank_pos_iff (R := L) (M := LinearMap.range ev) |>.mpr
        ⟨⟨(⟨ev ⟨A v vAct.2.choose, vAct.2.choose, rfl⟩, ⟨_, rfl⟩⟩ : LinearMap.range ev), 0,
          fun e => hev_wit (congrArg Subtype.val e)⟩⟩
    have hker_ev : 0 < Module.finrank L (LinearMap.ker ev) := by
      have hev_t : ev ⟨A v t, t, rfl⟩ = 0 := by
        have h0 : ev0 (eM.symm (A v t)) = 0 := Subtype.ext (hv_kill v)
        change eB3 (ev0 (eM.symm (A v t))) = 0
        rw [h0, map_zero]
      exact Module.finrank_pos_iff (R := L) (M := LinearMap.ker ev) |>.mpr
        ⟨⟨(⟨⟨A v t, t, rfl⟩, hev_t⟩ : LinearMap.ker ev), 0,
          fun e => hv_ne (congrArg (fun z : LinearMap.ker ev => z.1.1) e)⟩⟩
    have hR2 : 2 ≤ Module.finrank L (LinearMap.range (A v)) := by
      have h := ev.finrank_range_add_finrank_ker
      omega
    have hhw : ∀ y : Vec ℝ n, y ≠ 0 →
        ∃ s : T', (∃ w, A w s ≠ 0) ∧ ∀ w, ℓ w y = 0 → A w s = 0 := fun y hy => by
      obtain ⟨s, hs1, hs2, _⟩ := hwit y hy
      exact ⟨s, hs1, hs2⟩
    have hrest := Conormal.restricted (k := ℝ) (K := L) (V := Vec ℝ n) (T := ↥T')
      (L := SymSlotP n 3 → L) ℓ A hhw v
    have hV : Module.finrank ℝ (Vec ℝ n) = n := by rw [Module.finrank_pi, Fintype.card_fin]
    rw [hV] at hrest
    change n + Module.finrank L (LinearMap.range (A v)) ≤ Module.finrank L T' + 1 at hrest
    omega
  · have hrg := Z.finrank_range_add_finrank_ker
    rw [finrank_polyJet_3 hn] at hrg
    have hW : Module.finrank L (Vec L q) = q := by rw [Module.finrank_pi, Fintype.card_fin]
    have h34 : symDim n 3 ≤ symDim n 4 := symDim_mono hn (by omega)
    have hgap : Module.finrank L (LinearMap.range Z) < Module.finrank L (Vec L q) := by
      rw [hW]; unfold qThreshold at hq; omega
    have hdef := Conormal.deficient Z T
      (fun u hu c hc => smulRight_mem_relationsJet_of_plain p 3 hu hc) hgap
    change Module.finrank L (LinearMap.ker Z) ≤ Module.finrank L (relationsJet p 3) at hdef
    rw [hdimB3] at hk
    omega

end GoodDirections

/-! ### 6. Iterated Leibniz Homogeneity Transport Along Derivations -/

section HomogTransport

variable {L : Type} [Field L] [Algebra ℝ L]

lemma deriv_iterate_add (δ : Derivation ℝ L L) (k : ℕ) (a b : L) :
    δ^[k] (a + b) = δ^[k] a + δ^[k] b := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply, map_add, ih]

lemma deriv_iterate_zero (δ : Derivation ℝ L L) (k : ℕ) : δ^[k] (0 : L) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply', ih]

lemma deriv_iterate_sum {ι : Type*} (δ : Derivation ℝ L L) (k : ℕ) (s : Finset ι) (f : ι → L) :
    δ^[k] (∑ i ∈ s, f i) = ∑ i ∈ s, δ^[k] (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, deriv_iterate_add, ih]

lemma deriv_iterate_int_smul (δ : Derivation ℝ L L) (k : ℕ) (z : ℤ) (a : L) :
    δ^[k] (z • a) = z • δ^[k] a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih]
    have hz : z • δ^[k] a = (algebraMap ℝ L (z : ℝ)) * δ^[k] a := by simp [zsmul_eq_mul]
    rw [hz, Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, smul_eq_mul,
      mul_zero, add_zero, zsmul_eq_mul]
    simp

lemma deriv_iterate_mul (δ : Derivation ℝ L L) (k : ℕ) (a b : L) :
    δ^[k] (a * b) = ∑ j ∈ Finset.range (k + 1), (k.choose j) • (δ^[j] a * δ^[k - j] b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    have hstep (j : ℕ) :
        δ ((k.choose j) • (δ^[j] a * δ^[k - j] b)) =
        (k.choose j) • (δ^[j + 1] a * δ^[k - j] b) +
        (k.choose j) • (δ^[j] a * δ^[k - j + 1] b) := by
      have hn (m : ℕ) (x : L) : δ (m • x) = m • δ x := by
        have : m • x = (m : ℤ) • x := by simp
        rw [this, show δ ((m : ℤ) • x) = δ^[1] ((m : ℤ) • x) from rfl,
          deriv_iterate_int_smul]; simp
      rw [hn, Derivation.leibniz, smul_eq_mul, smul_eq_mul, nsmul_add]
      simp only [Function.iterate_succ_apply']
      rw [mul_comm (δ^[k - j] b), add_comm]
    simp_rw [hstep, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (fun j => (k + 1).choose j • (δ^[j] a * δ^[k + 1 - j] b))]
    simp only [Nat.choose_zero_right, one_smul, Nat.sub_zero, Function.iterate_zero_apply]
    rw [Finset.sum_range_succ (fun j => (k.choose j) • (δ^[j + 1] a * δ^[k - j] b))]
    rw [Finset.sum_range_succ' (fun j => (k.choose j) • (δ^[j] a * δ^[k - j + 1] b))]
    simp only [Nat.choose_self, one_smul, Nat.sub_self, Function.iterate_zero_apply,
      Nat.choose_zero_right, Nat.sub_zero]
    rw [← add_assoc, add_comm (∑ j ∈ Finset.range k, _)]
    congr 1
    rw [Finset.sum_range_succ (fun j => ((k + 1).choose (j + 1)) • (δ^[j + 1] a * δ^[k + 1 - (j + 1)] b))]
    simp only [Nat.choose_self, one_smul, Nat.sub_self, Function.iterate_zero_apply]
    rw [add_comm _ (δ^[k + 1] a * b), add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j < k := Finset.mem_range.mp hj
    have hsub : k - (j + 1) + 1 = k - j := by omega
    have hsub2 : k + 1 - (j + 1) = k - j := by omega
    rw [hsub, hsub2, Nat.choose_succ_succ, add_nsmul]

/-- Iterated Leibniz rule on a finite product of `δ`-polynomials of degrees `d i` with leading terms `c i`. -/
lemma deriv_iterate_prod {ι : Type*} (δ : Derivation ℝ L L) (s : Finset ι)
    (d : ι → ℕ) (f c : ι → L)
    (hlead : ∀ i ∈ s, δ^[d i] (f i) = (d i).factorial • c i)
    (hvan : ∀ i ∈ s, ∀ m > d i, δ^[m] (f i) = 0) :
    (δ^[∑ i ∈ s, d i] (∏ i ∈ s, f i) = (∑ i ∈ s, d i).factorial • ∏ i ∈ s, c i) ∧
    (∀ m > ∑ i ∈ s, d i, δ^[m] (∏ i ∈ s, f i) = 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun m hm => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [Finset.prod_empty, Function.iterate_succ_apply]
    have h1 : δ (1 : L) = 0 := Derivation.map_one_eq_zero δ
    rw [h1, deriv_iterate_zero]
  | insert a t ha ih =>
    obtain ⟨ih_lead, ih_van⟩ := ih
      (fun i hi => hlead i (Finset.mem_insert_of_mem hi))
      (fun i hi => hvan i (Finset.mem_insert_of_mem hi))
    have ha_lead := hlead a (Finset.mem_insert_self a t)
    have ha_van := hvan a (Finset.mem_insert_self a t)
    let N := ∑ i ∈ t, d i
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    refine ⟨?_, ?_⟩
    · rw [deriv_iterate_mul]
      rw [Finset.sum_eq_single_of_mem (d a) (Finset.mem_range.mpr (by omega))]
      · rw [Nat.add_sub_cancel_left, ha_lead, ih_lead]
        simp only [nsmul_eq_mul]
        have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (d a) N)
        rw [Nat.add_sub_cancel_left] at hch
        have hchL : (((d a + N).choose (d a) : L) * ((d a).factorial : L) * (N.factorial : L)) =
            (((d a + N).factorial : ℕ) : L) := by
          have h := congrArg (Nat.cast (R := L)) hch
          push_cast at h
          exact h
        calc ((d a + N).choose (d a) : L) * (((d a).factorial : L) * c a * ((N.factorial : L) * ∏ i ∈ t, c i))
            = (((d a + N).choose (d a) : L) * ((d a).factorial : L) * (N.factorial : L)) * (c a * ∏ i ∈ t, c i) := by ring
          _ = (((d a + N).factorial : ℕ) : L) * (c a * ∏ i ∈ t, c i) := by rw [hchL]
      · intro j hj hne
        have hle : j ≤ d a + N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        by_cases hgt : d a < j
        · rw [ha_van j hgt, zero_mul, smul_zero]
        · have hlt : j < d a := lt_of_le_of_ne (not_lt.mp hgt) hne
          rw [ih_van (d a + N - j) (by omega), mul_zero, smul_zero]
    · intro m hm
      rw [deriv_iterate_mul]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_cases hgt : d a < j
      · rw [ha_van j hgt, zero_mul, smul_zero]
      · rw [ih_van (m - j) (by omega), mul_zero, smul_zero]

/-- Determinant transport along a derivation `δ` for matrices with row degrees `d i`. -/
theorem det_ne_zero_of_deriv_homog [CharZero L] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (δ : Derivation ℝ L L) (d : ι → ℕ) (A B : Matrix ι ι L)
    (hlead : ∀ i j, δ^[d i] (A i j) = (d i).factorial • B i j)
    (hvan : ∀ i j, ∀ m > d i, δ^[m] (A i j) = 0)
    (hB : B.det ≠ 0) : A.det ≠ 0 := by
  intro hA0
  let N := ∑ i : ι, d i
  have hdet : δ^[N] A.det = N.factorial • B.det := by
    rw [Matrix.det_apply, Matrix.det_apply, deriv_iterate_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hNσ : (∑ i : ι, d (σ i)) = N := Equiv.sum_comp σ d
    have hprod := (deriv_iterate_prod δ Finset.univ (fun i => d (σ i)) (fun i => A (σ i) i)
      (fun i => B (σ i) i) (fun i _ => hlead (σ i) i) (fun i _ => hvan (σ i) i)).1
    rw [hNσ] at hprod
    rw [Units.smul_def, Units.smul_def, deriv_iterate_int_smul, hprod, smul_comm]
  rw [hA0, deriv_iterate_zero] at hdet
  rw [nsmul_eq_mul] at hdet
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)) hB) hdet.symm

lemma deriv_homog_deg0 (δ : Derivation ℝ L L) {a : L} (ha : δ a = 0) :
    (δ^[0] a = (0).factorial • a) ∧ (∀ m > 0, δ^[m] a = 0) := by
  refine ⟨by simp, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Function.iterate_succ_apply, ha, deriv_iterate_zero]

lemma deriv_homog_deg1 (δ : Derivation ℝ L L) {n : ℕ} {g : Fin n → L} {x : Vec ℝ n}
    (hδ : ∀ i, δ (g i) = embed L x i) (c : Fin n → L) (hc : ∀ i, δ (c i) = 0) :
    (δ^[1] (∑ i, g i * c i) = (1).factorial • (∑ i, embed L x i * c i)) ∧
    (∀ m > 1, δ^[m] (∑ i, g i * c i) = 0) := by
  have hemb0 (i : Fin n) : δ (embed L x i) = 0 := Derivation.map_algebraMap δ (x i)
  have h1 : δ (∑ i, g i * c i) = ∑ i, embed L x i * c i := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hδ i, hc i, mul_zero, zero_add, mul_comm]
  have h2 : δ (∑ i, embed L x i * c i) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hemb0 i, hc i, mul_zero, mul_zero, add_zero]
  refine ⟨by simpa using h1, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ m)
  rw [show 2 + k = k + 1 + 1 by omega, Function.iterate_succ_apply, h1,
    Function.iterate_succ_apply, h2, deriv_iterate_zero]

lemma deriv_homog_deg2 (δ : Derivation ℝ L L) {n : ℕ} {g : Fin n → L} {x : Vec ℝ n}
    (hδ : ∀ i, δ (g i) = embed L x i) (c : Fin n → Fin n → L) (hc : ∀ i j, δ (c i j) = 0) :
    (δ^[2] (∑ i, ∑ j, (g i * g j) * c i j) = (2).factorial • (∑ i, ∑ j, (embed L x i * embed L x j) * c i j)) ∧
    (∀ m > 2, δ^[m] (∑ i, ∑ j, (g i * g j) * c i j) = 0) := by
  have hemb0 (i : Fin n) : δ (embed L x i) = 0 := Derivation.map_algebraMap δ (x i)
  have h1 : δ (∑ i, ∑ j, (g i * g j) * c i j) =
      ∑ i, ∑ j, (embed L x i * g j + g i * embed L x j) * c i j := by
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hc i j, hδ i, hδ j]
    ring
  have h2 : δ (∑ i, ∑ j, (embed L x i * g j + g i * embed L x j) * c i j) =
      (2 : ℕ) • (∑ i, ∑ j, (embed L x i * embed L x j) * c i j) := by
    simp only [map_sum, nsmul_eq_mul, Nat.cast_ofNat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.leibniz, map_add, Derivation.leibniz, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hc i j, hδ i, hδ j, hemb0 i, hemb0 j]
    ring
  have h3 : δ ((2 : ℕ) • (∑ i, ∑ j, (embed L x i * embed L x j) * c i j)) = 0 := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat, Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    have h2' : δ (2 : L) = 0 := by
      have : (2 : L) = algebraMap ℝ L 2 := (map_ofNat (algebraMap ℝ L) 2).symm
      rw [this, Derivation.map_algebraMap]
    rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      h2', hc i j, hemb0 i, hemb0 j]
    ring
  refine ⟨?_, fun m hm => ?_⟩
  · simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [h1, h2]; rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3 ≤ m)
    rw [show 3 + k = k + 1 + 1 + 1 by omega, Function.iterate_succ_apply, h1,
      Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, deriv_iterate_zero]

/-- Transport of 4-jet full column rank from `embed L x` to `g` along a derivation `δ`
fixing `indices n q 4` and sending `δ g = embed L x`. -/
theorem transport_colRank4 [CharZero L] {n q : ℕ} (p : Point n q L)
    (δ : Derivation ℝ L L) (hfix : Fixed p 4 δ) (g : Fin n → L) (x : Vec ℝ n)
    (hδ : ∀ i, δ (g i) = embed L x i)
    (hgood : ∀ u : PolyJet L n 4, jetMap p 4 u = 0 → sym4At (embed L x) u = 0 → u = 0) :
    ∀ u : PolyJet L n 4, jetMap p 4 u = 0 → sym4At g u = 0 → u = 0 := by
  classical
  let RowIdx := Fin q ⊕ SymSlotP n 1 ⊕ SymSlotP n 3
  let ColIdx := PolyJetIdx n 4
  let basis (j : ColIdx) : PolyJet L n 4 := polyJetEquiv L n 4 (Pi.single j 1)
  let mat (v : Fin n → L) : Matrix RowIdx ColIdx L := Matrix.of fun i j =>
    match i with
    | .inl r => jetMap p 4 (basis j) r
    | .inr (.inl s1) => (sym4At v (basis j)).1.1.coeff (slotFinsupp s1)
    | .inr (.inr s3) => (sym4At v (basis j)).2.1.coeff (slotFinsupp s3)
  have hmulVec_zero (v : Fin n → L) (c : ColIdx → L) :
      (mat v).mulVec c = 0 ↔
        jetMap p 4 (polyJetEquiv L n 4 c) = 0 ∧ sym4At v (polyJetEquiv L n 4 c) = 0 := by
    have hc : polyJetEquiv L n 4 c = ∑ j : ColIdx, c j • basis j := by
      have : c = ∑ j : ColIdx, c j • Pi.single j (1 : L) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [this, map_sum]
      exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
    constructor
    · intro h0
      refine ⟨?_, ?_⟩
      · ext r
        have hr := congrFun h0 (.inl r)
        rw [hc, map_sum]; simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
        simpa [Matrix.mulVec, dotProduct, mat, mul_comm] using hr
      · refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · ext α
          by_cases hα : miDeg α = 1
          · let s1 := finsuppToSlot α hα
            have hs := congrFun h0 (.inr (.inl s1))
            rw [hc, map_sum, ← slotFinsupp_finsuppToSlot α hα]
            simp only [Prod.fst_sum, Submodule.coe_sum, MvPolynomial.coeff_sum,
              map_smul, Prod.smul_fst, SetLike.val_smul, AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul]
            simpa [Matrix.mulVec, dotProduct, mat, s1, mul_comm] using hs
          · by_contra hne; exact hα ((sym4At v (polyJetEquiv L n 4 c)).1.2 hne)
        · ext α
          by_cases hα : miDeg α = 3
          · let s3 := finsuppToSlot α hα
            have hs := congrFun h0 (.inr (.inr s3))
            rw [hc, map_sum, ← slotFinsupp_finsuppToSlot α hα]
            simp only [Prod.snd_sum, Submodule.coe_sum, MvPolynomial.coeff_sum,
              map_smul, Prod.smul_snd, SetLike.val_smul, AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul]
            simpa [Matrix.mulVec, dotProduct, mat, s3, mul_comm] using hs
          · by_contra hne; exact hα ((sym4At v (polyJetEquiv L n 4 c)).2.2 hne)
    · rintro ⟨hZ, hS⟩
      ext i
      rcases i with r | (s1 | s3)
      · have hr : jetMap p 4 (polyJetEquiv L n 4 c) r = 0 := congrFun hZ r
        rw [hc, map_sum] at hr
        simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul] at hr
        simpa [Matrix.mulVec, dotProduct, mat, mul_comm] using hr
      · have hs : (sym4At v (polyJetEquiv L n 4 c)).1.1.coeff (slotFinsupp s1) = 0 := by
          rw [hS]; simp
        rw [hc, map_sum] at hs
        simp only [Prod.fst_sum, Submodule.coe_sum, MvPolynomial.coeff_sum,
          map_smul, Prod.smul_fst, SetLike.val_smul, AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul] at hs
        simpa [Matrix.mulVec, dotProduct, mat, mul_comm] using hs
      · have hs : (sym4At v (polyJetEquiv L n 4 c)).2.1.coeff (slotFinsupp s3) = 0 := by
          rw [hS]; simp
        rw [hc, map_sum] at hs
        simp only [Prod.snd_sum, Submodule.coe_sum, MvPolynomial.coeff_sum,
          map_smul, Prod.smul_snd, SetLike.val_smul, AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul] at hs
        simpa [Matrix.mulVec, dotProduct, mat, mul_comm] using hs
  have hinj_x : Function.Injective (mat (embed L x)).mulVec := by
    change Function.Injective (mat (embed L x)).mulVecLin
    rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨hZ, hS⟩ := (hmulVec_zero (embed L x) c).mp hc
    exact (polyJetEquiv L n 4).injective ((hgood _ hZ hS).trans (map_zero _).symm)
  obtain ⟨rows, hdet_x⟩ := Gromov.select_rows (mat (embed L x)) hinj_x
  let degRow (i : ColIdx) : ℕ :=
    match rows i with
    | .inl _ => 0
    | .inr (.inl _) => 2
    | .inr (.inr _) => 1
  let A : Matrix ColIdx ColIdx L := Matrix.of fun i j => mat g (rows i) j
  let B : Matrix ColIdx ColIdx L := Matrix.of fun i j => mat (embed L x) (rows i) j
  have hbasis_fixed (j : ColIdx) (α : Fin n →₀ ℕ) : δ ((basis j).1.coeff α) = 0 := by
    have hcoeff : (basis j).1.coeff α = if α = slotFinsupp j.2 then 1 else 0 := by
      simp only [basis, polyJetEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
      · simp
      · intro j' _ hj'; simp [hj']
    rw [hcoeff]
    split_ifs <;> simp [Derivation.map_one_eq_zero]
  have hcoeff_hom_fixed (d : ℕ) (j : ColIdx) (α : Fin n →₀ ℕ) :
      δ ((homogPart d (basis j).1).1.coeff α) = 0 := by
    rw [coeff_homogPart]
    split_ifs
    · exact hbasis_fixed j α
    · exact map_zero δ
  have hpderiv_fixed (a : Fin n) (d : ℕ) (j : ColIdx) (α : Fin n →₀ ℕ) :
      δ ((MvPolynomial.pderiv a (homogPart d (basis j).1).1).coeff α) = 0 := by
    rw [MvPolynomial.coeff_pderiv, ← Nat.cast_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      hcoeff_hom_fixed, mul_zero, add_zero]
    have hnat : δ ((α a + 1 : ℕ) : L) = 0 := by
      have : ((α a + 1 : ℕ) : L) = algebraMap ℝ L ((α a + 1 : ℕ) : ℝ) := by simp
      rw [this, Derivation.map_algebraMap]
    rw [hnat, mul_zero]
  have hpderiv2_fixed (a b : Fin n) (d : ℕ) (j : ColIdx) (α : Fin n →₀ ℕ) :
      δ ((MvPolynomial.pderiv a (MvPolynomial.pderiv b (homogPart d (basis j).1).1)).coeff α) = 0 := by
    rw [MvPolynomial.coeff_pderiv, ← Nat.cast_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      hpderiv_fixed, mul_zero, add_zero]
    have hnat : δ ((α a + 1 : ℕ) : L) = 0 := by
      have : ((α a + 1 : ℕ) : L) = algebraMap ℝ L ((α a + 1 : ℕ) : ℝ) := by simp
      rw [this, Derivation.map_algebraMap]
    rw [hnat, mul_zero]
  have hentry (i j : ColIdx) :
      (δ^[degRow i] (A i j) = (degRow i).factorial • B i j) ∧
      (∀ m > degRow i, δ^[m] (A i j) = 0) := by
    dsimp only [degRow, A, B, Matrix.of_apply]
    cases hr : rows i with
    | inl r =>
      have hfix_r : δ (mat g (.inl r) j) = 0 := by
        change δ (evalPoly p r (basis j).1) = 0
        have heq := varyJet_eq_sub p 4 δ (basis j) r
        have hd0 : dPolyJet δ (basis j) = 0 := by
          apply Subtype.ext; ext α
          change (dPoly δ (basis j).1).coeff α = (0 : MvPolynomial (Fin n) L).coeff α
          rw [coeff_dPoly, hbasis_fixed, AddMonoidAlgebra.coeff_zero, zero_apply]
        have hv0 : varyJet p 4 δ (basis j) r = 0 := by
          refine Finset.sum_eq_zero fun α hα => ?_
          have hmem : (r, fun t => α t) ∈ indices n q 4 := by
            rw [included]; have hdeg := (basis j).2 α hα; rw [miDeg_eq_sum] at hdeg; exact hdeg.2
          rw [hfix _ hmem, mul_zero]
        rw [hd0, map_zero, Pi.zero_apply, sub_zero] at heq
        exact heq.symm.trans hv0
      exact deriv_homog_deg0 δ hfix_r
    | inr r' =>
      cases r' with
      | inl s1 =>
        have hrew (v : Fin n → L) :
            mat v (.inr (.inl s1)) j =
            ∑ a : Fin n, ∑ b : Fin n, (v a * v b) *
              (MvPolynomial.pderiv a (MvPolynomial.pderiv b (homogPart 3 (basis j).1).1)).coeff
                (slotFinsupp s1) := by
          change (dirDeriv v (dirDeriv v (homogPart 3 (basis j).1).1)).coeff (slotFinsupp s1) = _
          simp only [dirDeriv_apply, map_sum, MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_smul, smul_apply,
            smul_eq_mul]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          have hlin : MvPolynomial.pderiv b (v a • MvPolynomial.pderiv a (homogPart 3 (basis j).1).1) =
              v a • MvPolynomial.pderiv b (MvPolynomial.pderiv a (homogPart 3 (basis j).1).1) :=
            (MvPolynomial.pderiv b).toLinearMap.map_smul _ _
          rw [hlin, AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul, MvPolynomial.pderiv_comm b a]; ring
        rw [hrew g, hrew (embed L x)]
        exact deriv_homog_deg2 δ hδ _ fun a b => hpderiv2_fixed a b 3 j (slotFinsupp s1)
      | inr s3 =>
        have hrew (v : Fin n → L) :
            mat v (.inr (.inr s3)) j =
            ∑ a : Fin n, v a * (MvPolynomial.pderiv a (homogPart 4 (basis j).1).1).coeff
              (slotFinsupp s3) := by
          change (dirDeriv v (homogPart 4 (basis j).1).1).coeff (slotFinsupp s3) = _
          simp only [dirDeriv_apply, MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul]
        rw [hrew g, hrew (embed L x)]
        exact deriv_homog_deg1 δ hδ _ fun a => hpderiv_fixed a 4 j (slotFinsupp s3)
  have hdet_g : A.det ≠ 0 :=
    det_ne_zero_of_deriv_homog δ degRow A B (fun i j => (hentry i j).1) (fun i j => (hentry i j).2) hdet_x
  intro u hZ hS
  let c := (polyJetEquiv L n 4).symm u
  have hc_eq : polyJetEquiv L n 4 c = u := (polyJetEquiv L n 4).apply_symm_apply u
  have hmc : (mat g).mulVec c = 0 := (hmulVec_zero g c).mpr (hc_eq ▸ ⟨hZ, hS⟩)
  have hAc : A.mulVec c = 0 := by
    ext i
    exact congrFun hmc (rows i)
  have hc0 : c = 0 := by
    have hmul := congrArg (A.adjugate.mulVec) hAc
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmul
    exact (smul_eq_zero.mp hmul).resolve_left hdet_g
  rw [← hc_eq, hc0, map_zero]

/-- Transport of 3-jet full column rank from `embed L x` to `g` along a derivation `δ`
fixing `indices n q 3` and sending `δ g = embed L x`. -/
theorem transport_colRank3 [CharZero L] {n q : ℕ} (p : Point n q L)
    (δ : Derivation ℝ L L) (hfix : Fixed p 3 δ) (g : Fin n → L) (x : Vec ℝ n)
    (hδ : ∀ i, δ (g i) = embed L x i)
    (hgood : ∀ u : PolyJet L n 3, jetMap p 3 u = 0 → sym3At (embed L x) u = 0 → u = 0) :
    ∀ u : PolyJet L n 3, jetMap p 3 u = 0 → sym3At g u = 0 → u = 0 := by
  classical
  let RowIdx := Fin q ⊕ SymSlotP n 1
  let ColIdx := PolyJetIdx n 3
  let basis (j : ColIdx) : PolyJet L n 3 := polyJetEquiv L n 3 (Pi.single j 1)
  let mat (v : Fin n → L) : Matrix RowIdx ColIdx L := Matrix.of fun i j =>
    match i with
    | .inl r => jetMap p 3 (basis j) r
    | .inr s1 => (sym3At v (basis j)).1.coeff (slotFinsupp s1)
  have hmulVec_zero (v : Fin n → L) (c : ColIdx → L) :
      (mat v).mulVec c = 0 ↔
        jetMap p 3 (polyJetEquiv L n 3 c) = 0 ∧ sym3At v (polyJetEquiv L n 3 c) = 0 := by
    have hc : polyJetEquiv L n 3 c = ∑ j : ColIdx, c j • basis j := by
      have : c = ∑ j : ColIdx, c j • Pi.single j (1 : L) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [this, map_sum]
      exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
    constructor
    · intro h0
      refine ⟨?_, ?_⟩
      · ext r
        have hr := congrFun h0 (.inl r)
        rw [hc, map_sum]; simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
        simpa [Matrix.mulVec, dotProduct, mat, mul_comm] using hr
      · apply Subtype.ext; ext α
        by_cases hα : miDeg α = 1
        · let s1 := finsuppToSlot α hα
          have hs := congrFun h0 (.inr s1)
          rw [hc, map_sum, ← slotFinsupp_finsuppToSlot α hα]
          simp only [Submodule.coe_sum, MvPolynomial.coeff_sum, map_smul, SetLike.val_smul,
            AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul]
          simpa [Matrix.mulVec, dotProduct, mat, s1, mul_comm] using hs
        · by_contra hne; exact hα ((sym3At v (polyJetEquiv L n 3 c)).2 hne)
    · rintro ⟨hZ, hS⟩
      ext i
      rcases i with r | s1
      · have hr : jetMap p 3 (polyJetEquiv L n 3 c) r = 0 := congrFun hZ r
        rw [hc, map_sum] at hr
        simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul] at hr
        simpa [Matrix.mulVec, dotProduct, mat, mul_comm] using hr
      · have hs : (sym3At v (polyJetEquiv L n 3 c)).1.coeff (slotFinsupp s1) = 0 := by
          rw [hS]; simp
        rw [hc, map_sum] at hs
        simp only [Submodule.coe_sum, MvPolynomial.coeff_sum, map_smul, SetLike.val_smul,
          AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul] at hs
        simpa [Matrix.mulVec, dotProduct, mat, mul_comm] using hs
  have hinj_x : Function.Injective (mat (embed L x)).mulVec := by
    change Function.Injective (mat (embed L x)).mulVecLin
    rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨hZ, hS⟩ := (hmulVec_zero (embed L x) c).mp hc
    exact (polyJetEquiv L n 3).injective ((hgood _ hZ hS).trans (map_zero _).symm)
  obtain ⟨rows, hdet_x⟩ := Gromov.select_rows (mat (embed L x)) hinj_x
  let degRow (i : ColIdx) : ℕ :=
    match rows i with
    | .inl _ => 0
    | .inr _ => 2
  let A : Matrix ColIdx ColIdx L := Matrix.of fun i j => mat g (rows i) j
  let B : Matrix ColIdx ColIdx L := Matrix.of fun i j => mat (embed L x) (rows i) j
  have hbasis_fixed (j : ColIdx) (α : Fin n →₀ ℕ) : δ ((basis j).1.coeff α) = 0 := by
    have hcoeff : (basis j).1.coeff α = if α = slotFinsupp j.2 then 1 else 0 := by
      simp only [basis, polyJetEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
      · simp
      · intro j' _ hj'; simp [hj']
    rw [hcoeff]
    split_ifs <;> simp [Derivation.map_one_eq_zero]
  have hcoeff_hom_fixed (d : ℕ) (j : ColIdx) (α : Fin n →₀ ℕ) :
      δ ((homogPart d (basis j).1).1.coeff α) = 0 := by
    rw [coeff_homogPart]; split_ifs; exact hbasis_fixed j α; exact map_zero δ
  have hpderiv_fixed (a : Fin n) (d : ℕ) (j : ColIdx) (α : Fin n →₀ ℕ) :
      δ ((MvPolynomial.pderiv a (homogPart d (basis j).1).1).coeff α) = 0 := by
    rw [MvPolynomial.coeff_pderiv, ← Nat.cast_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      hcoeff_hom_fixed, mul_zero, add_zero]
    have hnat : δ ((α a + 1 : ℕ) : L) = 0 := by
      have : ((α a + 1 : ℕ) : L) = algebraMap ℝ L ((α a + 1 : ℕ) : ℝ) := by simp
      rw [this, Derivation.map_algebraMap]
    rw [hnat, mul_zero]
  have hpderiv2_fixed (a b : Fin n) (d : ℕ) (j : ColIdx) (α : Fin n →₀ ℕ) :
      δ ((MvPolynomial.pderiv a (MvPolynomial.pderiv b (homogPart d (basis j).1).1)).coeff α) = 0 := by
    rw [MvPolynomial.coeff_pderiv, ← Nat.cast_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      hpderiv_fixed, mul_zero, add_zero]
    have hnat : δ ((α a + 1 : ℕ) : L) = 0 := by
      have : ((α a + 1 : ℕ) : L) = algebraMap ℝ L ((α a + 1 : ℕ) : ℝ) := by simp
      rw [this, Derivation.map_algebraMap]
    rw [hnat, mul_zero]
  have hentry (i j : ColIdx) :
      (δ^[degRow i] (A i j) = (degRow i).factorial • B i j) ∧
      (∀ m > degRow i, δ^[m] (A i j) = 0) := by
    dsimp only [degRow, A, B, Matrix.of_apply]
    cases hr : rows i with
    | inl r =>
      have hfix_r : δ (mat g (.inl r) j) = 0 := by
        change δ (evalPoly p r (basis j).1) = 0
        have heq := varyJet_eq_sub p 3 δ (basis j) r
        have hd0 : dPolyJet δ (basis j) = 0 := by
          apply Subtype.ext; ext α
          change (dPoly δ (basis j).1).coeff α = (0 : MvPolynomial (Fin n) L).coeff α
          rw [coeff_dPoly, hbasis_fixed, AddMonoidAlgebra.coeff_zero, zero_apply]
        have hv0 : varyJet p 3 δ (basis j) r = 0 := by
          refine Finset.sum_eq_zero fun α hα => ?_
          have hmem : (r, fun t => α t) ∈ indices n q 3 := by
            rw [included]; have hdeg := (basis j).2 α hα; rw [miDeg_eq_sum] at hdeg; exact hdeg.2
          rw [hfix _ hmem, mul_zero]
        rw [hd0, map_zero, Pi.zero_apply, sub_zero] at heq
        exact heq.symm.trans hv0
      exact deriv_homog_deg0 δ hfix_r
    | inr s1 =>
      have hrew (v : Fin n → L) :
          mat v (.inr s1) j =
          ∑ a : Fin n, ∑ b : Fin n, (v a * v b) *
            (MvPolynomial.pderiv a (MvPolynomial.pderiv b (homogPart 3 (basis j).1).1)).coeff
              (slotFinsupp s1) := by
        change (dirDeriv v (dirDeriv v (homogPart 3 (basis j).1).1)).coeff (slotFinsupp s1) = _
        simp only [dirDeriv_apply, map_sum, MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_smul, smul_apply,
          smul_eq_mul]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        have hlin : MvPolynomial.pderiv b (v a • MvPolynomial.pderiv a (homogPart 3 (basis j).1).1) =
            v a • MvPolynomial.pderiv b (MvPolynomial.pderiv a (homogPart 3 (basis j).1).1) :=
          (MvPolynomial.pderiv b).toLinearMap.map_smul _ _
        rw [hlin, AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul, MvPolynomial.pderiv_comm b a]; ring
      rw [hrew g, hrew (embed L x)]
      exact deriv_homog_deg2 δ hδ _ fun a b => hpderiv2_fixed a b 3 j (slotFinsupp s1)
  have hdet_g : A.det ≠ 0 :=
    det_ne_zero_of_deriv_homog δ degRow A B (fun i j => (hentry i j).1) (fun i j => (hentry i j).2) hdet_x
  intro u hZ hS
  let c := (polyJetEquiv L n 3).symm u
  have hc_eq : polyJetEquiv L n 3 c = u := (polyJetEquiv L n 3).apply_symm_apply u
  have hmc : (mat g).mulVec c = 0 := (hmulVec_zero g c).mpr (hc_eq ▸ ⟨hZ, hS⟩)
  have hAc : A.mulVec c = 0 := by ext i; exact congrFun hmc (rows i)
  have hc0 : c = 0 := by
    have hmul := congrArg (A.adjugate.mulVec) hAc
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmul
    exact (smul_eq_zero.mp hmul).resolve_left hdet_g
  rw [← hc_eq, hc0, map_zero]

end HomogTransport

/-! ### 7. Low-Order Rank Tests (`rank_test_4`, `rank_test_3`) & Directional Factoring -/

section LowOrderTests

variable {n q : ℕ} {L : Type} [Field L] [Algebra ℝ L]

omit [Algebra ℝ L] in
/-- Straightening `dirDeriv g` into `pderiv i₀` via an invertible linear algebra equivalence `ψ`. -/
private lemma dirDeriv_straighten {g : Fin n → L} {i₀ : Fin n} (hi₀ : g i₀ ≠ 0) :
    ∃ ψ : MvPolynomial (Fin n) L ≃ₐ[L] MvPolynomial (Fin n) L,
      ∀ P : MvPolynomial (Fin n) L, MvPolynomial.pderiv i₀ (ψ P) = ψ (dirDeriv g P) := by
  classical
  let f : Fin n → MvPolynomial (Fin n) L := fun j =>
    if j = i₀ then g i₀ • MvPolynomial.X i₀ else MvPolynomial.X j + g j • MvPolynomial.X i₀
  let fInv : Fin n → MvPolynomial (Fin n) L := fun j =>
    if j = i₀ then (g i₀)⁻¹ • MvPolynomial.X i₀ else MvPolynomial.X j - (g j * (g i₀)⁻¹) • MvPolynomial.X i₀
  let φ : MvPolynomial (Fin n) L →ₐ[L] MvPolynomial (Fin n) L := MvPolynomial.aeval f
  let φInv : MvPolynomial (Fin n) L →ₐ[L] MvPolynomial (Fin n) L := MvPolynomial.aeval fInv
  have hleft : ∀ P, φInv (φ P) = P := by
    intro P
    change (φInv.comp φ) P = AlgHom.id L _ P
    congr 1; apply MvPolynomial.algHom_ext; intro j
    simp only [AlgHom.comp_apply, AlgHom.id_apply, φ, φInv, MvPolynomial.aeval_X, f]
    by_cases hji : j = i₀
    · subst hji; simp [fInv, smul_smul, mul_inv_cancel₀ hi₀]
    · simp only [hji, ↓reduceIte, map_add, map_smul, MvPolynomial.aeval_X, fInv, ↓reduceIte, smul_smul]
      abel
  have hright : ∀ P, φ (φInv P) = P := by
    intro P
    change (φ.comp φInv) P = AlgHom.id L _ P
    congr 1; apply MvPolynomial.algHom_ext; intro j
    simp only [AlgHom.comp_apply, AlgHom.id_apply, φ, φInv, MvPolynomial.aeval_X, fInv]
    by_cases hji : j = i₀
    · subst hji; simp [f, smul_smul, inv_mul_cancel₀ hi₀]
    · simp only [hji, ↓reduceIte, map_sub, map_smul, MvPolynomial.aeval_X, f, ↓reduceIte, smul_smul]
      have hmul : g j * (g i₀)⁻¹ * g i₀ = g j := by rw [mul_assoc, inv_mul_cancel₀ hi₀, mul_one]
      rw [hmul]; abel
  let ψ : MvPolynomial (Fin n) L ≃ₐ[L] MvPolynomial (Fin n) L :=
    AlgEquiv.ofAlgHom φ φInv (AlgHom.ext hright) (AlgHom.ext hleft)
  refine ⟨ψ, fun P => ?_⟩
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hC : ψ (MvPolynomial.C c) = MvPolynomial.C c := ψ.commutes c
    have hD : dirDeriv g (MvPolynomial.C c) = 0 := Derivation.map_algebraMap _ c
    rw [hC, hD, MvPolynomial.pderiv_C, map_zero]
  | add P Q ihP ihQ =>
    simp only [map_add, ihP, ihQ]
  | mul_X P j ih =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, map_add, map_mul, map_mul, ih, dirDeriv_X]
    have hXj : MvPolynomial.pderiv i₀ (ψ (MvPolynomial.X j)) = MvPolynomial.C (g j) := by
      have hψX : ψ (MvPolynomial.X j) = f j := MvPolynomial.aeval_X f j
      rw [hψX]
      dsimp only [f]
      by_cases hji : j = i₀
      · subst hji
        simp only [↓reduceIte]
        have hsm : MvPolynomial.pderiv j (g j • MvPolynomial.X j) = g j • MvPolynomial.pderiv j (MvPolynomial.X j) :=
          (MvPolynomial.pderiv j).toLinearMap.map_smul _ _
        rw [hsm, MvPolynomial.pderiv_X_self, MvPolynomial.smul_eq_C_mul, mul_one]
      · simp only [hji, ↓reduceIte]
        have hsm : MvPolynomial.pderiv i₀ (g j • MvPolynomial.X i₀) = g j • MvPolynomial.pderiv i₀ (MvPolynomial.X i₀) :=
          (MvPolynomial.pderiv i₀).toLinearMap.map_smul _ _
        rw [map_add, MvPolynomial.pderiv_X_of_ne hji, zero_add,
          hsm, MvPolynomial.pderiv_X_self, MvPolynomial.smul_eq_C_mul, mul_one]
    have hCg : ψ (MvPolynomial.C (g j)) = MvPolynomial.C (g j) := ψ.commutes (g j)
    rw [hXj, hCg]

omit [Algebra ℝ L] in
/-- `degreeOf i₀` equals `0` iff `pderiv i₀ F = 0` (in characteristic zero). -/
private lemma pderiv_eq_zero_iff_degreeOf_zero [CharZero L] (i₀ : Fin n) (F : MvPolynomial (Fin n) L) :
    MvPolynomial.pderiv i₀ F = 0 ↔ F.degreeOf i₀ = 0 := by
  constructor
  · intro h0
    rw [MvPolynomial.degreeOf_eq_sup]
    change (F.support.sup fun m => m i₀) = ⊥
    rw [Finset.sup_eq_bot_iff]
    intro α hα
    change α i₀ = 0
    by_contra hne
    have hpos : 0 < α i₀ := Nat.pos_of_ne_zero hne
    let β : Fin n →₀ ℕ := α - Finsupp.single i₀ 1
    have hβ : β + Finsupp.single i₀ 1 = α := by
      ext t
      simp only [β, add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with ht
      · subst ht; omega
      · omega
    have hc := congrArg (fun P : MvPolynomial (Fin n) L => P.coeff β) h0
    rw [MvPolynomial.coeff_pderiv, ← Nat.cast_succ, AddMonoidAlgebra.coeff_zero, zero_apply, hβ] at hc
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hα) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) hc
  · intro hdeg
    ext α
    rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, zero_apply]
    by_cases hmem : α + Finsupp.single i₀ 1 ∈ F.support
    · have hle := Finset.le_sup (f := fun s : Fin n →₀ ℕ => s i₀) hmem
      rw [← MvPolynomial.degreeOf_eq_sup, hdeg] at hle
      simp at hle
    · rw [MvPolynomial.notMem_support_iff.mp hmem, zero_mul]

omit [Algebra ℝ L] in
/-- `pderiv i₀ (pderiv i₀ F) = 0` iff `F.degreeOf i₀ ≤ 1` (in characteristic zero). -/
private lemma pderiv2_eq_zero_iff_degreeOf_le_one [CharZero L] (i₀ : Fin n) (F : MvPolynomial (Fin n) L) :
    MvPolynomial.pderiv i₀ (MvPolynomial.pderiv i₀ F) = 0 ↔ F.degreeOf i₀ ≤ 1 := by
  constructor
  · intro h0
    rw [MvPolynomial.degreeOf_eq_sup]
    refine Finset.sup_le fun α hα => ?_
    by_contra hgt
    have h2 : 2 ≤ α i₀ := by omega
    let β : Fin n →₀ ℕ := α - Finsupp.single i₀ 2
    have hβ : β + Finsupp.single i₀ 1 + Finsupp.single i₀ 1 = α := by
      ext t
      simp only [β, add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with ht
      · subst ht; omega
      · omega
    have hc := congrArg (fun P : MvPolynomial (Fin n) L => P.coeff β) h0
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv, ← Nat.cast_succ, ← Nat.cast_succ,
      AddMonoidAlgebra.coeff_zero, zero_apply, hβ] at hc
    have h1 : (((β + Finsupp.single i₀ 1 : Fin n →₀ ℕ) i₀ + 1 : ℕ) : L) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have h2' : ((β i₀ + 1 : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    exact mul_ne_zero (mul_ne_zero (MvPolynomial.mem_support_iff.mp hα) h1) h2' hc
  · intro hdeg
    ext α
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, zero_apply]
    by_cases hmem : α + Finsupp.single i₀ 1 + Finsupp.single i₀ 1 ∈ F.support
    · have hle := Finset.le_sup (f := fun s : Fin n →₀ ℕ => s i₀) hmem
      rw [← MvPolynomial.degreeOf_eq_sup] at hle
      simp only [add_apply, Finsupp.single_apply, ↓reduceIte] at hle
      omega
    · rw [MvPolynomial.notMem_support_iff.mp hmem, zero_mul, zero_mul]

/-- Leading polynomial in variable `i₀` (terms attaining `P.degreeOf i₀`, divided by `X i₀ ^ d`). -/
private def leadIn (i₀ : Fin n) (P : MvPolynomial (Fin n) L) : MvPolynomial (Fin n) L :=
  ∑ α ∈ P.support.filter (fun α => α i₀ = P.degreeOf i₀),
    MvPolynomial.monomial (α - Finsupp.single i₀ (P.degreeOf i₀)) (P.coeff α)

omit [Algebra ℝ L] in
private lemma coeff_leadIn (i₀ : Fin n) (P : MvPolynomial (Fin n) L) (u : Fin n →₀ ℕ) :
    (leadIn i₀ P).coeff u =
      if u i₀ = 0 then P.coeff (u + Finsupp.single i₀ (P.degreeOf i₀)) else 0 := by
  classical
  unfold leadIn
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hu : u i₀ = 0
  · simp only [hu, ↓reduceIte]
    let α₀ : Fin n →₀ ℕ := u + Finsupp.single i₀ (P.degreeOf i₀)
    have hα₀_sub : α₀ - Finsupp.single i₀ (P.degreeOf i₀) = u := by
      ext t
      simp only [α₀, Finsupp.tsub_apply, add_apply, Finsupp.single_apply]
      split_ifs with ht
      · subst ht; omega
      · omega
    have hα₀_i₀ : α₀ i₀ = P.degreeOf i₀ := by simp [α₀, hu]
    by_cases hmem : α₀ ∈ P.support
    · rw [Finset.sum_eq_single_of_mem α₀ (Finset.mem_filter.mpr ⟨hmem, hα₀_i₀⟩)]
      · simp [hα₀_sub]; rfl
      · intro α hα hne
        have hsub_ne : u ≠ α - Finsupp.single i₀ (P.degreeOf i₀) := fun e => by
          apply hne
          ext t
          have hαi := (Finset.mem_filter.mp hα).2
          have ht := congrArg (fun f : Fin n →₀ ℕ => f t) e
          simp only [Finsupp.tsub_apply, Finsupp.single_apply] at ht
          simp only [α₀, add_apply, Finsupp.single_apply]
          by_cases hti : t = i₀
          · subst hti; simp only [↓reduceIte] at ht ⊢; omega
          · simp only [hti, ↓reduceIte] at ht ⊢; omega
        simp [hsub_ne]
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun α hα => ?_
      have hsub_ne : u ≠ α - Finsupp.single i₀ (P.degreeOf i₀) := fun e => by
        apply hmem
        have heq : α = α₀ := by
          ext t
          have hαi := (Finset.mem_filter.mp hα).2
          have ht := congrArg (fun f : Fin n →₀ ℕ => f t) e
          simp only [Finsupp.tsub_apply, Finsupp.single_apply] at ht
          simp only [α₀, add_apply, Finsupp.single_apply]
          by_cases hti : t = i₀
          · subst hti; simp only [↓reduceIte] at ht ⊢; omega
          · simp only [hti, ↓reduceIte] at ht ⊢; omega
        exact heq ▸ (Finset.mem_filter.mp hα).1
      simp [hsub_ne]
  · simp only [hu, ↓reduceIte]
    refine Finset.sum_eq_zero fun α hα => ?_
    have hne : u ≠ α - Finsupp.single i₀ (P.degreeOf i₀) := fun e => by
      have h0 := congrArg (fun f : Fin n →₀ ℕ => f i₀) e
      have hαi := (Finset.mem_filter.mp hα).2
      simp only [Finsupp.tsub_apply, Finsupp.single_apply, ↓reduceIte, hαi, Nat.sub_self] at h0
      exact hu h0
    simp [hne]

omit [Algebra ℝ L] in
private lemma leadIn_ne_zero (i₀ : Fin n) {P : MvPolynomial (Fin n) L} (hP : P ≠ 0) :
    leadIn i₀ P ≠ 0 := by
  have hne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  obtain ⟨α₀, hα₀, hmax⟩ := P.support.exists_max_image (fun α => α i₀) hne
  have hdeg : α₀ i₀ = P.degreeOf i₀ := by
    apply le_antisymm
    · rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun α : Fin n →₀ ℕ => α i₀) hα₀
    · rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.sup_le fun α hα => hmax α hα
  let u₀ : Fin n →₀ ℕ := α₀ - Finsupp.single i₀ (P.degreeOf i₀)
  have hu₀ : u₀ i₀ = 0 := by simp [u₀, hdeg]
  have hu₀_add : u₀ + Finsupp.single i₀ (P.degreeOf i₀) = α₀ := by
    ext t
    simp only [u₀, add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with ht
    · subst ht; omega
    · omega
  intro h0
  have hc := congrArg (fun Q : MvPolynomial (Fin n) L => Q.coeff u₀) h0
  rw [coeff_leadIn, AddMonoidAlgebra.coeff_zero, zero_apply] at hc
  simp only [hu₀, ↓reduceIte, hu₀_add] at hc
  exact MvPolynomial.mem_support_iff.mp hα₀ hc

omit [Algebra ℝ L] in
/-- `degreeOf i₀` is additive on products of nonzero polynomials over a field. -/
private lemma degreeOf_mul_eq (i₀ : Fin n) {A B : MvPolynomial (Fin n) L}
    (hA : A ≠ 0) (hB : B ≠ 0) :
    (A * B).degreeOf i₀ = A.degreeOf i₀ + B.degreeOf i₀ := by
  classical
  apply le_antisymm (MvPolynomial.degreeOf_mul_le i₀ A B)
  have hprod_ne : leadIn i₀ A * leadIn i₀ B ≠ 0 :=
    mul_ne_zero (leadIn_ne_zero i₀ hA) (leadIn_ne_zero i₀ hB)
  obtain ⟨γ, hγ⟩ : ∃ γ, (leadIn i₀ A * leadIn i₀ B).coeff γ ≠ 0 := by
    by_contra hall; push Not at hall; exact hprod_ne (MvPolynomial.ext _ _ hall)
  have hγ_i₀ : γ i₀ = 0 := by
    rw [MvPolynomial.coeff_mul] at hγ
    by_contra hne
    apply hγ
    refine Finset.sum_eq_zero fun x hx => ?_
    have hsum := congrArg (fun f : Fin n →₀ ℕ => f i₀) (Finset.mem_antidiagonal.mp hx)
    simp only [add_apply] at hsum
    have hor : x.1 i₀ ≠ 0 ∨ x.2 i₀ ≠ 0 := by omega
    rcases hor with h1 | h2
    · rw [coeff_leadIn i₀ A]; simp [h1]
    · rw [coeff_leadIn i₀ B]; simp [h2]
  let dA := A.degreeOf i₀
  let dB := B.degreeOf i₀
  have hcoeff_eq :
      (A * B).coeff (γ + Finsupp.single i₀ (dA + dB)) = (leadIn i₀ A * leadIn i₀ B).coeff γ := by
    rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    let S₁ := (Finset.antidiagonal (γ + Finsupp.single i₀ (dA + dB))).filter
      (fun x => x.1 i₀ = dA ∧ x.2 i₀ = dB)
    have hfilter :
        (∑ x ∈ Finset.antidiagonal (γ + Finsupp.single i₀ (dA + dB)), A.coeff x.1 * B.coeff x.2) =
        ∑ x ∈ S₁, A.coeff x.1 * B.coeff x.2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
      by_cases h1 : x.1 ∈ A.support
      · by_cases h2 : x.2 ∈ B.support
        · exfalso
          have hle1 : x.1 i₀ ≤ dA := by
            rw [show dA = A.degreeOf i₀ from rfl, MvPolynomial.degreeOf_eq_sup]
            exact Finset.le_sup (f := fun α : Fin n →₀ ℕ => α i₀) h1
          have hle2 : x.2 i₀ ≤ dB := by
            rw [show dB = B.degreeOf i₀ from rfl, MvPolynomial.degreeOf_eq_sup]
            exact Finset.le_sup (f := fun α : Fin n →₀ ℕ => α i₀) h2
          have hsum := congrArg (fun f : Fin n →₀ ℕ => f i₀) (Finset.mem_antidiagonal.mp hx)
          simp only [add_apply, Finsupp.single_apply, ↓reduceIte, hγ_i₀, zero_add] at hsum
          exact hnot (Finset.mem_filter.mpr ⟨hx, by omega, by omega⟩)
        · rw [MvPolynomial.notMem_support_iff.mp h2, mul_zero]
      · rw [MvPolynomial.notMem_support_iff.mp h1, zero_mul]
    rw [hfilter]
    symm
    refine Finset.sum_bij
      (fun x _ => (x.1 + Finsupp.single i₀ dA, x.2 + Finsupp.single i₀ dB)) ?_ ?_ ?_ ?_
    · intro x hx
      have hadd := Finset.mem_antidiagonal.mp hx
      have hsum := congrArg (fun f : Fin n →₀ ℕ => f i₀) hadd
      simp only [add_apply, hγ_i₀] at hsum
      have hx1 : x.1 i₀ = 0 := by omega
      have hx2 : x.2 i₀ = 0 := by omega
      rw [Finset.mem_filter, Finset.mem_antidiagonal]
      refine ⟨?_, by simp [hx1], by simp [hx2]⟩
      ext t
      have ht := congrArg (fun f : Fin n →₀ ℕ => f t) hadd
      simp only [add_apply, Finsupp.single_apply] at ht ⊢
      split_ifs <;> omega
    · intro x _ y _ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      exact Prod.ext (add_right_cancel h1) (add_right_cancel h2)
    · intro y hy
      obtain ⟨hy_ad, hy1, hy2⟩ := Finset.mem_filter.mp hy
      let x : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) :=
        (y.1 - Finsupp.single i₀ dA, y.2 - Finsupp.single i₀ dB)
      have hx1 : x.1 + Finsupp.single i₀ dA = y.1 := by
        ext t
        simp only [x, add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with ht
        · subst ht; omega
        · omega
      have hx2 : x.2 + Finsupp.single i₀ dB = y.2 := by
        ext t
        simp only [x, add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with ht
        · subst ht; omega
        · omega
      refine ⟨x, Finset.mem_antidiagonal.mpr ?_, Prod.ext hx1 hx2⟩
      have hsum := Finset.mem_antidiagonal.mp hy_ad
      ext t
      have ht := congrArg (fun f : Fin n →₀ ℕ => f t) hsum
      simp only [x, add_apply, Finsupp.tsub_apply, Finsupp.single_apply] at ht ⊢
      by_cases hti : t = i₀
      · subst hti; simp only [↓reduceIte] at ht ⊢; omega
      · simp only [hti, ↓reduceIte] at ht ⊢; omega
    · intro x hx
      have hsum := congrArg (fun f : Fin n →₀ ℕ => f i₀) (Finset.mem_antidiagonal.mp hx)
      simp only [add_apply, hγ_i₀] at hsum
      have hx1 : x.1 i₀ = 0 := by omega
      have hx2 : x.2 i₀ = 0 := by omega
      rw [coeff_leadIn i₀ A, coeff_leadIn i₀ B]
      simp only [hx1, hx2, ↓reduceIte, dA, dB]
  have hmem : γ + Finsupp.single i₀ (dA + dB) ∈ (A * B).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff_eq]
    exact hγ
  have hle := Finset.le_sup (f := fun α : Fin n →₀ ℕ => α i₀) hmem
  rw [← MvPolynomial.degreeOf_eq_sup] at hle
  simpa [dA, dB, hγ_i₀] using hle

omit [Algebra ℝ L] in
/-- Directional derivative factoring: `∂_g (A * B) = 0` with `g ≠ 0` and `A ≠ 0, B ≠ 0`
implies `∂_g B = 0`. -/
private lemma dirDeriv_mul_eq_zero [CharZero L] {g : Fin n → L} (hg : g ≠ 0)
    {A B : MvPolynomial (Fin n) L} (hA : A ≠ 0) (hB : B ≠ 0)
    (h0 : dirDeriv g (A * B) = 0) : dirDeriv g B = 0 := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, g i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hg (funext hall)
  obtain ⟨ψ, hψ⟩ := dirDeriv_straighten hi₀
  have hψA : ψ A ≠ 0 := fun e => hA (ψ.injective (e.trans (map_zero ψ).symm))
  have hψB : ψ B ≠ 0 := fun e => hB (ψ.injective (e.trans (map_zero ψ).symm))
  have hp0 : MvPolynomial.pderiv i₀ (ψ A * ψ B) = 0 := by
    rw [← map_mul, hψ, h0, map_zero]
  have hdeg := (pderiv_eq_zero_iff_degreeOf_zero i₀ _).mp hp0
  rw [degreeOf_mul_eq i₀ hψA hψB] at hdeg
  have hdegB : (ψ B).degreeOf i₀ = 0 := by omega
  have hpB : MvPolynomial.pderiv i₀ (ψ B) = 0 := (pderiv_eq_zero_iff_degreeOf_zero i₀ _).mpr hdegB
  rw [hψ] at hpB
  exact ψ.injective (hpB.trans (map_zero ψ).symm)

omit [Algebra ℝ L] in
/-- Second directional derivative factoring: `∂_g² (A * B) = 0` with `g ≠ 0` and `A ≠ 0, B ≠ 0`
implies `∂_g² B = 0`. -/
private lemma dirDeriv2_mul_eq_zero [CharZero L] {g : Fin n → L} (hg : g ≠ 0)
    {A B : MvPolynomial (Fin n) L} (hA : A ≠ 0) (hB : B ≠ 0)
    (h0 : dirDeriv g (dirDeriv g (A * B)) = 0) : dirDeriv g (dirDeriv g B) = 0 := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, g i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hg (funext hall)
  obtain ⟨ψ, hψ⟩ := dirDeriv_straighten hi₀
  have hψA : ψ A ≠ 0 := fun e => hA (ψ.injective (e.trans (map_zero ψ).symm))
  have hψB : ψ B ≠ 0 := fun e => hB (ψ.injective (e.trans (map_zero ψ).symm))
  have hp0 : MvPolynomial.pderiv i₀ (MvPolynomial.pderiv i₀ (ψ A * ψ B)) = 0 := by
    rw [← map_mul, hψ, hψ, h0, map_zero]
  have hdeg := (pderiv2_eq_zero_iff_degreeOf_le_one i₀ _).mp hp0
  rw [degreeOf_mul_eq i₀ hψA hψB] at hdeg
  have hdegB : (ψ B).degreeOf i₀ ≤ 1 := by omega
  have hpB : MvPolynomial.pderiv i₀ (MvPolynomial.pderiv i₀ (ψ B)) = 0 :=
    (pderiv2_eq_zero_iff_degreeOf_le_one i₀ _).mpr hdegB
  rw [hψ, hψ] at hpB
  exact ψ.injective (hpB.trans (map_zero ψ).symm)

omit [Algebra ℝ L] in
/-- Homogeneous degree-1 `aeval` preserves homogeneity of every degree `d`. -/
private lemma aeval_homog_deg1 {f : Fin n → MvPolynomial (Fin n) L}
    (hf : ∀ j : Fin n, (f j).IsHomogeneous 1) {d : ℕ} {P : MvPolynomial (Fin n) L}
    (hP : P.IsHomogeneous d) : (MvPolynomial.aeval f P).IsHomogeneous d := by
  have hdecomp : P = ∑ α ∈ P.support, MvPolynomial.monomial α (P.coeff α) :=
    P.as_sum
  rw [hdecomp, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun α hα => ?_
  have hdeg : miDeg α = d := hP (MvPolynomial.mem_support_iff.mp hα)
  rw [MvPolynomial.aeval_monomial]
  have hprod : (α.prod fun i k => f i ^ k).IsHomogeneous d := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have h1 : (∏ i : Fin n, f i ^ α i).IsHomogeneous (∑ i : Fin n, α i) := by
      have := MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset (Fin n))
        (fun i => f i ^ α i) (fun i => α i)
        (fun i _ => by simpa [mul_one] using (hf i).pow (α i))
      exact this
    rwa [← miDeg_eq_sum, hdeg] at h1
  simpa [Algebra.smul_def] using
    (MvPolynomial.homogeneousSubmodule (Fin n) L d).smul_mem (P.coeff α) hprod

omit [Algebra ℝ L] in
/-- Straightening equivalence `ψ` that ALSO preserves homogeneous degrees `Homog L n d`. -/
private lemma dirDeriv_straighten_homog {g : Fin n → L} {i₀ : Fin n} (hi₀ : g i₀ ≠ 0) :
    ∃ ψ : MvPolynomial (Fin n) L ≃ₐ[L] MvPolynomial (Fin n) L,
      (∀ P, MvPolynomial.pderiv i₀ (ψ P) = ψ (dirDeriv g P)) ∧
      (∀ d P, P.IsHomogeneous d → (ψ P).IsHomogeneous d) ∧
      (∀ d P, P.IsHomogeneous d → (ψ.symm P).IsHomogeneous d) := by
  classical
  let f : Fin n → MvPolynomial (Fin n) L := fun j =>
    if j = i₀ then g i₀ • MvPolynomial.X i₀ else MvPolynomial.X j + g j • MvPolynomial.X i₀
  let fInv : Fin n → MvPolynomial (Fin n) L := fun j =>
    if j = i₀ then (g i₀)⁻¹ • MvPolynomial.X i₀ else MvPolynomial.X j - (g j * (g i₀)⁻¹) • MvPolynomial.X i₀
  have hf_hom (j : Fin n) : (f j).IsHomogeneous 1 := by
    dsimp only [f]
    split_ifs
    · exact (MvPolynomial.homogeneousSubmodule _ _ 1).smul_mem _ (MvPolynomial.isHomogeneous_X L i₀)
    · exact (MvPolynomial.isHomogeneous_X L j).add
        ((MvPolynomial.homogeneousSubmodule _ _ 1).smul_mem _ (MvPolynomial.isHomogeneous_X L i₀))
  have hfInv_hom (j : Fin n) : (fInv j).IsHomogeneous 1 := by
    dsimp only [fInv]
    split_ifs
    · exact (MvPolynomial.homogeneousSubmodule _ _ 1).smul_mem _ (MvPolynomial.isHomogeneous_X L i₀)
    · exact (MvPolynomial.isHomogeneous_X L j).sub
        ((MvPolynomial.homogeneousSubmodule _ _ 1).smul_mem _ (MvPolynomial.isHomogeneous_X L i₀))
  let φ : MvPolynomial (Fin n) L →ₐ[L] MvPolynomial (Fin n) L := MvPolynomial.aeval f
  let φInv : MvPolynomial (Fin n) L →ₐ[L] MvPolynomial (Fin n) L := MvPolynomial.aeval fInv
  have hleft : ∀ P, φInv (φ P) = P := by
    intro P; change (φInv.comp φ) P = AlgHom.id L _ P
    congr 1; apply MvPolynomial.algHom_ext; intro j
    simp only [AlgHom.comp_apply, AlgHom.id_apply, φ, φInv, MvPolynomial.aeval_X, f]
    by_cases hji : j = i₀
    · subst hji; simp [fInv, smul_smul, mul_inv_cancel₀ hi₀]
    · simp only [hji, ↓reduceIte, map_add, map_smul, MvPolynomial.aeval_X, fInv, ↓reduceIte, smul_smul]
      abel
  have hright : ∀ P, φ (φInv P) = P := by
    intro P; change (φ.comp φInv) P = AlgHom.id L _ P
    congr 1; apply MvPolynomial.algHom_ext; intro j
    simp only [AlgHom.comp_apply, AlgHom.id_apply, φ, φInv, MvPolynomial.aeval_X, fInv]
    by_cases hji : j = i₀
    · subst hji; simp [f, smul_smul, inv_mul_cancel₀ hi₀]
    · simp only [hji, ↓reduceIte, map_sub, map_smul, MvPolynomial.aeval_X, f, ↓reduceIte, smul_smul]
      have hmul : g j * (g i₀)⁻¹ * g i₀ = g j := by rw [mul_assoc, inv_mul_cancel₀ hi₀, mul_one]
      rw [hmul]; abel
  let ψ : MvPolynomial (Fin n) L ≃ₐ[L] MvPolynomial (Fin n) L :=
    AlgEquiv.ofAlgHom φ φInv (AlgHom.ext hright) (AlgHom.ext hleft)
  refine ⟨ψ, ?_, fun d P hP => aeval_homog_deg1 hf_hom hP, fun d P hP => aeval_homog_deg1 hfInv_hom hP⟩
  intro P
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hC : ψ (MvPolynomial.C c) = MvPolynomial.C c := ψ.commutes c
    have hD : dirDeriv g (MvPolynomial.C c) = 0 := Derivation.map_algebraMap _ c
    rw [hC, hD, MvPolynomial.pderiv_C, map_zero]
  | add P Q ihP ihQ => simp only [map_add, ihP, ihQ]
  | mul_X P j ih =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, map_add, map_mul, map_mul, ih, dirDeriv_X]
    have hXj : MvPolynomial.pderiv i₀ (ψ (MvPolynomial.X j)) = MvPolynomial.C (g j) := by
      have hψX : ψ (MvPolynomial.X j) = f j := MvPolynomial.aeval_X f j
      rw [hψX]
      dsimp only [f]
      by_cases hji : j = i₀
      · subst hji
        simp only [↓reduceIte]
        have hsm : MvPolynomial.pderiv j (g j • MvPolynomial.X j) = g j • MvPolynomial.pderiv j (MvPolynomial.X j) :=
          (MvPolynomial.pderiv j).toLinearMap.map_smul _ _
        rw [hsm, MvPolynomial.pderiv_X_self, MvPolynomial.smul_eq_C_mul, mul_one]
      · simp only [hji, ↓reduceIte]
        have hsm : MvPolynomial.pderiv i₀ (g j • MvPolynomial.X i₀) = g j • MvPolynomial.pderiv i₀ (MvPolynomial.X i₀) :=
          (MvPolynomial.pderiv i₀).toLinearMap.map_smul _ _
        rw [map_add, MvPolynomial.pderiv_X_of_ne hji, zero_add,
          hsm, MvPolynomial.pderiv_X_self, MvPolynomial.smul_eq_C_mul, mul_one]
    have hCg : ψ (MvPolynomial.C (g j)) = MvPolynomial.C (g j) := ψ.commutes (g j)
    rw [hXj, hCg]

omit [Algebra ℝ L] in
/-- `pderiv i₀` is surjective from `Homog L n (d + 1)` onto `Homog L n d` (in char zero). -/
private lemma pderiv_surj_homog [CharZero L] (i₀ : Fin n) (d : ℕ) (Y : Homog L n d) :
    ∃ Q : Homog L n (d + 1), MvPolynomial.pderiv i₀ Q.1 = Y.1 := by
  let Qp : MvPolynomial (Fin n) L :=
    ∑ α ∈ Y.1.support, MvPolynomial.monomial (α + Finsupp.single i₀ 1)
      (Y.1.coeff α / ((α i₀ + 1 : ℕ) : L))
  have hQ_hom : Qp.IsHomogeneous (d + 1) := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun α hα => ?_
    refine isHomog_monomial _ _ ?_
    have hdeg : miDeg α = d := Y.2 (MvPolynomial.mem_support_iff.mp hα)
    rw [miDeg_eq_sum] at hdeg ⊢
    simp only [add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    omega
  refine ⟨⟨Qp, hQ_hom⟩, ?_⟩
  ext β
  rw [MvPolynomial.coeff_pderiv, ← Nat.cast_succ]
  simp only [Qp, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  have hsum : (∑ α ∈ Y.1.support, if β + Finsupp.single i₀ 1 = α + Finsupp.single i₀ 1 then
      Y.1.coeff α / ((α i₀ + 1 : ℕ) : L) else 0) =
      Y.1.coeff β / ((β i₀ + 1 : ℕ) : L) := by
    by_cases hmem : β ∈ Y.1.support
    · rw [Finset.sum_eq_single_of_mem β hmem]
      · simp
      · intro α _ hne
        have hne' : β + Finsupp.single i₀ 1 ≠ α + Finsupp.single i₀ 1 :=
          fun e => hne (add_right_cancel e).symm
        simp [hne']
    · rw [MvPolynomial.notMem_support_iff.mp hmem, zero_div]
      refine Finset.sum_eq_zero fun α hα => ?_
      have hne' : β + Finsupp.single i₀ 1 ≠ α + Finsupp.single i₀ 1 :=
        fun e => hmem ((add_right_cancel e) ▸ hα)
      simp [hne']
  rw [hsum, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))]

omit [Algebra ℝ L] in
/-- `sym4At g : PolyJet L n 4 →ₗ[L] Homog L n 1 × Homog L n 3` is surjective whenever `g ≠ 0`. -/
private lemma sym4At_surjective [CharZero L] {g : Fin n → L} (hg : g ≠ 0) :
    Function.Surjective (sym4At g) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, g i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hg (funext hall)
  obtain ⟨ψ, hψ, hψ_hom, hψ_inv_hom⟩ := dirDeriv_straighten_homog hi₀
  rintro ⟨Y₁, Y₃⟩
  obtain ⟨Q₂, hQ₂⟩ := pderiv_surj_homog i₀ 1 ⟨ψ Y₁.1, hψ_hom 1 _ Y₁.2⟩
  obtain ⟨Q₃, hQ₃⟩ := pderiv_surj_homog i₀ 2 Q₂
  obtain ⟨Q₄, hQ₄⟩ := pderiv_surj_homog i₀ 3 ⟨ψ Y₃.1, hψ_hom 3 _ Y₃.2⟩
  let P₃ : MvPolynomial (Fin n) L := ψ.symm Q₃.1
  let P₄ : MvPolynomial (Fin n) L := ψ.symm Q₄.1
  have hP₃ : P₃.IsHomogeneous 3 := hψ_inv_hom 3 _ Q₃.2
  have hP₄ : P₄.IsHomogeneous 4 := hψ_inv_hom 4 _ Q₄.2
  let u : PolyJet L n 4 := ⟨P₃ + P₄, (PolyJet L n 4).add_mem
    (mem_polyJet_of_isHomogeneous (d := 3) (by decide) (by decide) hP₃)
    (mem_polyJet_of_isHomogeneous (d := 4) (by decide) (by decide) hP₄)⟩
  have hpart3 : (homogPart 3 u.1).1 = P₃ := by
    ext α; rw [coeff_homogPart]; simp only [u, AddMonoidAlgebra.coeff_add, add_apply]
    split_ifs with hm
    · have h0 : P₄.coeff α = 0 := by by_contra hne; have h4 : miDeg α = 4 := hP₄ hne; omega
      rw [h0, add_zero]
    · by_contra hne; exact hm (hP₃ (Ne.symm hne))
  have hpart4 : (homogPart 4 u.1).1 = P₄ := by
    ext α; rw [coeff_homogPart]; simp only [u, AddMonoidAlgebra.coeff_add, add_apply]
    split_ifs with hm
    · have h0 : P₃.coeff α = 0 := by by_contra hne; have h3 : miDeg α = 3 := hP₃ hne; omega
      rw [h0, zero_add]
    · by_contra hne; exact hm (hP₄ (Ne.symm hne))
  refine ⟨u, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · change dirDeriv g (dirDeriv g (homogPart 3 u.1).1) = Y₁.1
    rw [hpart3]
    apply ψ.injective
    rw [← hψ, ← hψ, ψ.apply_symm_apply, hQ₃, hQ₂]
  · change dirDeriv g (homogPart 4 u.1).1 = Y₃.1
    rw [hpart4]
    apply ψ.injective
    rw [← hψ, ψ.apply_symm_apply, hQ₄]

omit [Algebra ℝ L] in
/-- `sym3At g : PolyJet L n 3 →ₗ[L] Homog L n 1` is surjective whenever `g ≠ 0`. -/
private lemma sym3At_surjective [CharZero L] {g : Fin n → L} (hg : g ≠ 0) :
    Function.Surjective (sym3At g) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, g i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hg (funext hall)
  obtain ⟨ψ, hψ, hψ_hom, hψ_inv_hom⟩ := dirDeriv_straighten_homog hi₀
  intro Y₁
  obtain ⟨Q₂, hQ₂⟩ := pderiv_surj_homog i₀ 1 ⟨ψ Y₁.1, hψ_hom 1 _ Y₁.2⟩
  obtain ⟨Q₃, hQ₃⟩ := pderiv_surj_homog i₀ 2 Q₂
  let P₃ : MvPolynomial (Fin n) L := ψ.symm Q₃.1
  have hP₃ : P₃.IsHomogeneous 3 := hψ_inv_hom 3 _ Q₃.2
  let u : PolyJet L n 3 := ⟨P₃, mem_polyJet_of_isHomogeneous (d := 3) (by decide) (by decide) hP₃⟩
  have hpart3 : (homogPart 3 u.1).1 = P₃ := by
    ext α; rw [coeff_homogPart]
    split_ifs with hm
    · rfl
    · by_contra hne; exact hm (hP₃ (Ne.symm hne))
  refine ⟨u, Subtype.ext ?_⟩
  change dirDeriv g (dirDeriv g (homogPart 3 u.1).1) = Y₁.1
  rw [hpart3]
  apply ψ.injective
  rw [← hψ, ← hψ, ψ.apply_symm_apply, hQ₃, hQ₂]

/-- **4-Jet Low-Order Rank Test (`rank_test_4`)**:
if `q > qThreshold n`, `g ≠ 0`, `u ∈ ker(jetMap p 4) ∩ ker(sym4At g)`, and for every `r : Fin q`
there exists a derivation `δ` fixing `g` with `varyJet p 4 δ u = c • Pi.single r 1` (`c ≠ 0`),
then `False`. -/
private theorem rank_test_4 [CharZero L] (hn : 0 < n) (hq : qThreshold n < q)
    (p : Point n q L) (g : Fin n → L) (hg : g ≠ 0)
    (u : PolyJet L n 4) (hz : jetMap p 4 u = 0) (hs : sym4At g u = 0)
    (hmove : ∀ r : Fin q, ∃ δ : Derivation ℝ L L, (∀ i, δ (g i) = 0) ∧
      ∃ c : L, c ≠ 0 ∧ varyJet p 4 δ u = c • Pi.single r 1) : False := by
  let D : PolyJet L n 4 →ₗ[L] Vec L q × (Homog L n 1 × Homog L n 3) :=
    (jetMap p 4).prod (sym4At g)
  have hr : Module.finrank L (LinearMap.range D) <
      Module.finrank L (Vec L q × (Homog L n 1 × Homog L n 3)) := by
    calc Module.finrank L (LinearMap.range D)
        ≤ Module.finrank L (PolyJet L n 4) := LinearMap.finrank_range_le D
      _ = n + symDim n 2 + symDim n 3 + symDim n 4 := finrank_polyJet_4 hn
      _ < q + (n + symDim n 3) := by unfold qThreshold at hq; omega
      _ = Module.finrank L (Vec L q × (Homog L n 1 × Homog L n 3)) := by
          rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin,
            finrank_homog, finrank_homog, symDim_one hn]
  obtain ⟨b, hb, hbD⟩ := Gromov.Conormal.left_null D hr
  have ann (v : PolyJet L n 4) : b (jetMap p 4 v, sym4At g v) = 0 := LinearMap.congr_fun hbD v
  have hkill (r : Fin q) : b (Pi.single r 1, 0) = 0 := by
    obtain ⟨δ, hδg, c, hc, hv⟩ := hmove r
    have hsym0 : sym4At g (dPolyJet δ u) = 0 := by
      have hs1 : dirDeriv g (dirDeriv g (homogPart 3 u.1).1) = 0 := congrArg (fun z => z.1.1) hs
      have hs2 : dirDeriv g (homogPart 4 u.1).1 = 0 := congrArg (fun z => z.2.1) hs
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · change dirDeriv g (dirDeriv g (homogPart 3 (dPoly δ u.1)).1) = 0
        rw [dPoly_homogPart, ← dPoly_dirDeriv2 δ g hδg, hs1, map_zero]
      · change dirDeriv g (homogPart 4 (dPoly δ u.1)).1 = 0
        rw [dPoly_homogPart, ← dPoly_dirDeriv δ g hδg, hs2, map_zero]
    have hjet : -jetMap p 4 (dPolyJet δ u) = c • Pi.single r 1 := by
      rw [← hv]; ext b'
      rw [varyJet_eq_sub, hz, Pi.zero_apply, map_zero, zero_sub, Pi.neg_apply]
    have heq : c • ((Pi.single r 1 : Vec L q), (0 : Homog L n 1 × Homog L n 3)) =
        -(jetMap p 4 (dPolyJet δ u), sym4At g (dPolyJet δ u)) := by
      rw [hsym0]; exact Prod.ext hjet.symm (by simp)
    have h := congrArg b heq
    rw [map_neg, ann, neg_zero, map_smul, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hc
  have hleft0 : ∀ x : Vec L q, b (x, 0) = 0 := by
    intro x
    have hx : x = ∑ r : Fin q, x r • Pi.single r (1 : L) := by
      ext r; simp [Finset.sum_apply, Pi.single_apply]
    have hpair : (x, (0 : Homog L n 1 × Homog L n 3)) =
        ∑ r : Fin q, x r • ((Pi.single r 1 : Vec L q), (0 : Homog L n 1 × Homog L n 3)) := by
      apply Prod.ext
      · change x = (∑ r : Fin q, x r • ((Pi.single r 1 : Vec L q), (0 : Homog L n 1 × Homog L n 3))).1
        rw [Prod.fst_sum]; simpa using hx
      · rw [Prod.snd_sum]; simp
    rw [hpair, map_sum]
    exact Finset.sum_eq_zero fun r _ => by rw [map_smul, hkill r, smul_zero]
  have hsplit (x : Vec L q) (y : Homog L n 1 × Homog L n 3) : b (x, y) = b (0, y) := by
    rw [show (x, y) = (x, 0) + (0, y) by simp, map_add, hleft0 x, zero_add]
  apply hb
  apply LinearMap.ext
  rintro ⟨x, y⟩
  rw [hsplit x y]
  obtain ⟨v, rfl⟩ := sym4At_surjective hg y
  rw [← hsplit (jetMap p 4 v) (sym4At g v)]
  exact ann v

/-- **3-Jet Low-Order Rank Test (`rank_test_3`)**:
if `q > qThreshold n`, `g ≠ 0`, `u ∈ ker(jetMap p 3) ∩ ker(sym3At g)`, and for every `r : Fin q`
there exists a derivation `δ` fixing `g` with `varyJet p 3 δ u = c • Pi.single r 1` (`c ≠ 0`),
then `False`. -/
private theorem rank_test_3 [CharZero L] (hn : 0 < n) (hq : qThreshold n < q)
    (p : Point n q L) (g : Fin n → L) (hg : g ≠ 0)
    (u : PolyJet L n 3) (hz : jetMap p 3 u = 0) (hs : sym3At g u = 0)
    (hmove : ∀ r : Fin q, ∃ δ : Derivation ℝ L L, (∀ i, δ (g i) = 0) ∧
      ∃ c : L, c ≠ 0 ∧ varyJet p 3 δ u = c • Pi.single r 1) : False := by
  let D : PolyJet L n 3 →ₗ[L] Vec L q × Homog L n 1 := (jetMap p 3).prod (sym3At g)
  have h34 : symDim n 3 ≤ symDim n 4 := symDim_mono hn (by omega : 3 ≤ 4)
  have hr : Module.finrank L (LinearMap.range D) <
      Module.finrank L (Vec L q × Homog L n 1) := by
    calc Module.finrank L (LinearMap.range D)
        ≤ Module.finrank L (PolyJet L n 3) := LinearMap.finrank_range_le D
      _ = n + symDim n 2 + symDim n 3 := finrank_polyJet_3 hn
      _ < q + n := by unfold qThreshold at hq; omega
      _ = Module.finrank L (Vec L q × Homog L n 1) := by
          rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin,
            finrank_homog, symDim_one hn]
  obtain ⟨b, hb, hbD⟩ := Gromov.Conormal.left_null D hr
  have ann (v : PolyJet L n 3) : b (jetMap p 3 v, sym3At g v) = 0 := LinearMap.congr_fun hbD v
  have hkill (r : Fin q) : b (Pi.single r 1, 0) = 0 := by
    obtain ⟨δ, hδg, c, hc, hv⟩ := hmove r
    have hsym0 : sym3At g (dPolyJet δ u) = 0 := by
      have hs1 : dirDeriv g (dirDeriv g (homogPart 3 u.1).1) = 0 := congrArg Subtype.val hs
      apply Subtype.ext
      change dirDeriv g (dirDeriv g (homogPart 3 (dPoly δ u.1)).1) = 0
      rw [dPoly_homogPart, ← dPoly_dirDeriv2 δ g hδg, hs1, map_zero]
    have hjet : -jetMap p 3 (dPolyJet δ u) = c • Pi.single r 1 := by
      rw [← hv]; ext b'
      rw [varyJet_eq_sub, hz, Pi.zero_apply, map_zero, zero_sub, Pi.neg_apply]
    have heq : c • ((Pi.single r 1 : Vec L q), (0 : Homog L n 1)) =
        -(jetMap p 3 (dPolyJet δ u), sym3At g (dPolyJet δ u)) := by
      rw [hsym0]; exact Prod.ext hjet.symm (by simp)
    have h := congrArg b heq
    rw [map_neg, ann, neg_zero, map_smul, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hc
  have hleft0 : ∀ x : Vec L q, b (x, 0) = 0 := by
    intro x
    have hx : x = ∑ r : Fin q, x r • Pi.single r (1 : L) := by
      ext r; simp [Finset.sum_apply, Pi.single_apply]
    have hpair : (x, (0 : Homog L n 1)) =
        ∑ r : Fin q, x r • ((Pi.single r 1 : Vec L q), (0 : Homog L n 1)) := by
      apply Prod.ext
      · change x = (∑ r : Fin q, x r • ((Pi.single r 1 : Vec L q), (0 : Homog L n 1))).1
        rw [Prod.fst_sum]; simpa using hx
      · rw [Prod.snd_sum]; simp
    rw [hpair, map_sum]
    exact Finset.sum_eq_zero fun r _ => by rw [map_smul, hkill r, smul_zero]
  have hsplit (x : Vec L q) (y : Homog L n 1) : b (x, y) = b (0, y) := by
    rw [show (x, y) = (x, 0) + (0, y) by simp, map_add, hleft0 x, zero_add]
  apply hb
  apply LinearMap.ext
  rintro ⟨x, y⟩
  rw [hsplit x y]
  obtain ⟨v, rfl⟩ := sym3At_surjective hg y
  rw [← hsplit (jetMap p 3 v) (sym3At g v)]
  exact ann v

omit [Algebra ℝ L] in
/-- Separation functional for any element outside a submodule over a field `L`. -/
private lemma dual_avoid_span {E : Type*} [AddCommGroup E] [Module L E]
    (S : Submodule L E) {u : E} (hu : u ∉ S) :
    ∃ ψ : Dual L E, (∀ x ∈ S, ψ x = 0) ∧ ψ u ≠ 0 := by
  let b := Module.Basis.ofVectorSpace L (E ⧸ S)
  have hv : S.mkQ u ≠ 0 := fun h0 => hu ((Submodule.Quotient.mk_eq_zero S).mp h0)
  have hne : b.repr (S.mkQ u) ≠ 0 := fun h0 => hv (b.repr.injective (h0.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hne
  refine ⟨(b.coord i).comp S.mkQ, fun x hx => ?_, hi⟩
  simp [(Submodule.Quotient.mk_eq_zero S).mpr hx]

/-- Total derivative increases jet order by at most `1`. -/
private lemma total_mem_subring_succ {a : ℕ} {f : RingX n q}
    (hf : f ∈ subringOf (indices n q a)) (i : Fin n) :
    total q i f ∈ subringOf (indices n q (a + 1)) := by
  rw [subringOf, MvPolynomial.supported_eq_adjoin_X] at hf ⊢
  induction hf using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨⟨r, α⟩, hα, rfl⟩ := hz
    rw [total_X]
    refine Algebra.subset_adjoin ⟨(r, α + unitMI i), included.mpr ?_, rfl⟩
    have hdeg := included.mp hα
    dsimp only at hdeg
    simp only [deg_step]; omega
  | algebraMap c =>
    change total q i (MvPolynomial.C c) ∈ _
    simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y hx hy dx dy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hmono : Algebra.adjoin ℝ (MvPolynomial.X (R := ℝ) '' (indices n q a : Set (Index n q))) ≤
        Algebra.adjoin ℝ (MvPolynomial.X (R := ℝ) '' (indices n q (a + 1) : Set (Index n q))) :=
      Algebra.adjoin_mono (Set.image_mono fun t ht =>
        included.mpr ((included.mp ht).trans (Nat.le_succ _)))
    exact add_mem (mul_mem (hmono hx) dy) (mul_mem (hmono hy) dx)

/-- If `a + 1 < d` and `FreeAt p d`, any `u ∈ PolyJet L n d` with nonzero degree-`d` part can be
moved independently in every coordinate `r : Fin q` while fixing `gradient p f`. -/
private lemma move_below_layer {a d : ℕ} (hd : 1 ≤ d) (had : a + 1 < d)
    (p : Point n q L) (free : FreeAt p d)
    {f : RingX n q} (hf : f ∈ subringOf (indices n q a))
    (u : PolyJet L n d) (hu : homogPart d u.1 ≠ 0) (r : Fin q) :
    ∃ δ : Derivation ℝ L L, (∀ i, δ (gradient p f i) = 0) ∧
      ∃ c : L, c ≠ 0 ∧ varyJet p d δ u = c • Pi.single r 1 := by
  have hu1 : (homogPart d u.1).1 ≠ 0 := fun e => hu (Subtype.ext e)
  obtain ⟨β, hβ⟩ : ∃ β, (homogPart d u.1).1.coeff β ≠ 0 := by
    by_contra hall; push Not at hall; exact hu1 (MvPolynomial.ext _ _ hall)
  have hβ_deg : miDeg β = d := (homogPart d u.1).2 hβ
  have hβ_u : u.1.coeff β ≠ 0 := by
    rw [coeff_homogPart] at hβ
    simp only [hβ_deg, ↓reduceIte] at hβ
    exact hβ
  have hd_eq : (d - 1) + 1 = d := by omega
  let w : Index n q → L := fun t => if t = (r, fun j => β j) then 1 else 0
  obtain ⟨δ, hfix, hδ⟩ := prescribed_layer (a := d - 1) p (hd_eq.symm ▸ free) w
  refine ⟨δ, fun i => ?_, u.1.coeff β, hβ_u, ?_⟩
  · have htf : total q i f ∈ subringOf (indices n q (d - 1)) :=
      subring_mono (fun t ht => included.mpr ((included.mp ht).trans (by omega)))
        (total_mem_subring_succ hf i)
    exact fixed p δ hfix htf
  · ext b
    change ∑ α ∈ u.1.support, u.1.coeff α * δ (p (MvPolynomial.X (b, fun j => α j))) =
      u.1.coeff β * Pi.single (M := fun _ => L) r (1 : L) b
    by_cases hbr : b = r
    · subst hbr
      rw [Pi.single_eq_same, mul_one,
        Finset.sum_eq_single_of_mem β (MvPolynomial.mem_support_iff.mpr hβ_u)]
      · have hdegβ : deg (fun j => β j) = (d - 1) + 1 := by
          change ∑ j, β j = _; rw [← miDeg_eq_sum, hβ_deg]; omega
        rw [hδ _ hdegβ]; simp [w]
      · intro α hα hne
        have hle : miDeg α ≤ d := (u.2 α hα).2
        by_cases hlt : miDeg α < d
        · have hmem : (b, fun j => α j) ∈ indices n q (d - 1) := by
            rw [included]; change ∑ j, α j ≤ d - 1; rw [← miDeg_eq_sum]; omega
          rw [hfix _ hmem, mul_zero]
        · have heq : deg (fun j => α j) = (d - 1) + 1 := by
            change ∑ j, α j = _; rw [← miDeg_eq_sum]; omega
          rw [hδ _ heq]
          have htne : ((b, fun j => α j) : Index n q) ≠ (b, fun j => β j) := fun e =>
            hne (Finsupp.ext fun j => congrFun (congrArg Prod.snd e) j)
          simp [w, htne]
    · rw [Pi.single_eq_of_ne hbr, mul_zero]
      refine Finset.sum_eq_zero fun α hα => ?_
      have hle : miDeg α ≤ d := (u.2 α hα).2
      by_cases hlt : miDeg α < d
      · have hmem : (b, fun j => α j) ∈ indices n q (d - 1) := by
          rw [included]; change ∑ j, α j ≤ d - 1; rw [← miDeg_eq_sum]; omega
        rw [hfix _ hmem, mul_zero]
      · have heq : deg (fun j => α j) = (d - 1) + 1 := by
          change ∑ j, α j = _; rw [← miDeg_eq_sum]; omega
        rw [hδ _ heq]
        have htne : ((b, fun j => α j) : Index n q) ≠ (r, fun j => β j) := fun e =>
          hbr (congrArg Prod.fst e)
        simp [w, htne]

/-- Constructive layer-`a + 1` variation from a dual functional `ψ` killing `X_i * Q_r`
when `f ∈ subringOf (indices n q a)` (`1 ≤ a`) and `FreeAt p (a + 1)`. -/
private lemma move_on_top_layer_of_dual {a : ℕ} (ha : 1 ≤ a)
    (p : Point n q L) (free : FreeAt p (a + 1))
    {f : RingX n q} (hf : f ∈ subringOf (indices n q a))
    (u : PolyJet L n (a + 1)) (r : Fin q)
    (ψ : Dual L (Homog L n (a + 1)))
    (hψ_kill : ∀ i : Fin n,
      ψ ⟨MvPolynomial.X i *
          (∑ s : SymSlotP n a, MvPolynomial.monomial (slotFinsupp s)
            (p (MvPolynomial.pderiv (r, fun j => slotFinsupp s j) f))),
        add_comm 1 a ▸ (MvPolynomial.isHomogeneous_X L i).mul
          (MvPolynomial.IsHomogeneous.sum _ _ _ fun s _ =>
            isHomog_monomial _ _ (miDeg_slotFinsupp s))⟩ = 0)
    (hψ_ne : ψ (homogPart (a + 1) u.1) ≠ 0) :
    ∃ δ : Derivation ℝ L L, (∀ i, δ (gradient p f i) = 0) ∧
      ∃ c : L, c ≠ 0 ∧ varyJet p (a + 1) δ u = c • Pi.single r 1 := by
  classical
  let w : Index n q → L := fun t =>
    if h : t.1 = r ∧ deg t.2 = a + 1 then
      ψ ⟨MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm t.2) 1,
        isHomog_monomial _ _ (by
          rw [miDeg_eq_sum]; exact h.2)⟩
    else 0
  obtain ⟨δ, hfix, hδ⟩ := prescribed_layer (a := a) p free w
  refine ⟨δ, fun i => ?_, ψ (homogPart (a + 1) u.1), hψ_ne, ?_⟩
  · rw [shifted ha p δ hfix hf i]
    let S_a := (level n q a).filter (fun t => t.1 = r ∧ deg t.2 = a)
    have hfilt : (∑ t ∈ level n q a, p (MvPolynomial.pderiv t f) * δ (p (MvPolynomial.X (Universal.shift i t)))) =
        ∑ t ∈ S_a, p (MvPolynomial.pderiv t f) * δ (p (MvPolynomial.X (Universal.shift i t))) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun t ht hnot => ?_
      have hle := (mem_level.mp ht).2
      by_cases hlt : deg t.2 < a
      · have hmem : Universal.shift i t ∈ indices n q a := by
          rw [included]; simp [Universal.shift, deg_step]; omega
        rw [hfix _ hmem, mul_zero]
      · have heq : deg t.2 = a := by omega
        have htr : t.1 ≠ r := fun hr => hnot (Finset.mem_filter.mpr ⟨ht, hr, heq⟩)
        have hsh_deg : deg (Universal.shift i t).2 = a + 1 := by
          simp [Universal.shift, deg_step, heq]
        rw [hδ _ hsh_deg]
        simp [w, Universal.shift, htr]
    rw [hfilt]
    have hbij : (∑ t ∈ S_a, p (MvPolynomial.pderiv t f) * δ (p (MvPolynomial.X (Universal.shift i t)))) =
        ∑ s : SymSlotP n a,
          p (MvPolynomial.pderiv (r, fun j => slotFinsupp s j) f) *
            ψ ⟨MvPolynomial.X i * MvPolynomial.monomial (slotFinsupp s) 1,
              add_comm 1 a ▸ (MvPolynomial.isHomogeneous_X L i).mul
                (isHomog_monomial _ _ (miDeg_slotFinsupp s))⟩ := by
      symm
      refine Finset.sum_bij (fun s _ => (r, fun j => slotFinsupp s j)) ?_ ?_ ?_ ?_
      · intro s _
        have hdeg : deg (fun j => slotFinsupp s j) = a := by
          change ∑ j, slotFinsupp s j = a; rw [← miDeg_eq_sum, miDeg_slotFinsupp]
        rw [Finset.mem_filter, mem_level]
        refine ⟨⟨fun h0 => ?_, hdeg.le⟩, rfl, hdeg⟩
        dsimp only at h0
        rw [h0] at hdeg; simp [deg] at hdeg; omega
      · intro s₁ _ s₂ _ heq
        apply slotFinsupp_injective
        exact Finsupp.ext fun j => congrFun (congrArg Prod.snd heq) j
      · intro t ht
        obtain ⟨_, htr, htdeg⟩ := Finset.mem_filter.mp ht
        let α : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm t.2
        have hα_deg : miDeg α = a := by rw [miDeg_eq_sum]; exact htdeg
        refine ⟨finsuppToSlot α hα_deg, Finset.mem_univ _, ?_⟩
        apply Prod.ext htr.symm
        funext j; rw [slotFinsupp_finsuppToSlot]; rfl
      · intro s _
        have hdeg : deg (fun j => slotFinsupp s j) = a := by
          change ∑ j, slotFinsupp s j = a; rw [← miDeg_eq_sum, miDeg_slotFinsupp]
        have hsh_deg : deg (Universal.shift i (r, fun j => slotFinsupp s j)).2 = a + 1 := by
          simp [Universal.shift, deg_step, hdeg]
        rw [hδ _ hsh_deg]
        dsimp only [w]
        split_ifs with h'
        · congr 1; congr 1; apply Subtype.ext; dsimp only
          have hX : (MvPolynomial.X i : MvPolynomial (Fin n) L) =
              MvPolynomial.monomial (Finsupp.single i 1) 1 := rfl
          rw [hX, MvPolynomial.monomial_mul_monomial, one_mul]
          have hexp : Finsupp.single i 1 + slotFinsupp s =
              Finsupp.equivFunOnFinite.symm (Universal.shift i (r, fun j => slotFinsupp s j)).2 := by
            ext j
            by_cases hij : i = j
            · subst hij; simp [Universal.shift, unitMI]; omega
            · simp [Universal.shift, unitMI, Ne.symm hij]
          rw [hexp]
        · exact absurd ⟨rfl, hsh_deg⟩ h'
    rw [hbij, ← hψ_kill i]
    have hlin : (⟨MvPolynomial.X i *
        (∑ s : SymSlotP n a, MvPolynomial.monomial (slotFinsupp s)
          (p (MvPolynomial.pderiv (r, fun j => slotFinsupp s j) f))),
      add_comm 1 a ▸ (MvPolynomial.isHomogeneous_X L i).mul
        (MvPolynomial.IsHomogeneous.sum _ _ _ fun s _ =>
          isHomog_monomial _ _ (miDeg_slotFinsupp s))⟩ : Homog L n (a + 1)) =
      ∑ s : SymSlotP n a, p (MvPolynomial.pderiv (r, fun j => slotFinsupp s j) f) •
        (⟨MvPolynomial.X i * MvPolynomial.monomial (slotFinsupp s) 1,
          add_comm 1 a ▸ (MvPolynomial.isHomogeneous_X L i).mul
            (isHomog_monomial _ _ (miDeg_slotFinsupp s))⟩ : Homog L n (a + 1)) := by
      apply Subtype.ext
      change MvPolynomial.X i *
          (∑ s : SymSlotP n a, MvPolynomial.monomial (slotFinsupp s)
            (p (MvPolynomial.pderiv (r, fun j => slotFinsupp s j) f))) = _
      rw [Finset.mul_sum, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [SetLike.val_smul]
      change MvPolynomial.X i * MvPolynomial.monomial (slotFinsupp s) _ =
        _ • (MvPolynomial.X i * MvPolynomial.monomial (slotFinsupp s) 1)
      rw [← Algebra.mul_smul_comm, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hlin, map_sum]
    refine Finset.sum_congr rfl fun s _ => by rw [map_smul, smul_eq_mul]
  · ext b
    change ∑ α ∈ u.1.support, u.1.coeff α * δ (p (MvPolynomial.X (b, fun j => α j))) =
      ψ (homogPart (a + 1) u.1) * Pi.single (M := fun _ => L) r (1 : L) b
    by_cases hbr : b = r
    · subst hbr
      rw [Pi.single_eq_same, mul_one]
      let S_top := u.1.support.filter (fun α => miDeg α = a + 1)
      have hfilt : (∑ α ∈ u.1.support, u.1.coeff α * δ (p (MvPolynomial.X (b, fun j => α j)))) =
          ∑ α ∈ S_top, u.1.coeff α * δ (p (MvPolynomial.X (b, fun j => α j))) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun α hα hnot => ?_
        have hle := (u.2 α hα).2
        have hlt : miDeg α ≤ a := by
          have : miDeg α ≠ a + 1 := fun e => hnot (Finset.mem_filter.mpr ⟨hα, e⟩)
          omega
        have hmem : (b, fun j => α j) ∈ indices n q a := by
          rw [included]; change ∑ j, α j ≤ a; rwa [← miDeg_eq_sum]
        rw [hfix _ hmem, mul_zero]
      rw [hfilt]
      have hdecomp' : homogPart (a + 1) u.1 =
          ∑ α ∈ S_top.attach, u.1.coeff α.1 •
            (⟨MvPolynomial.monomial α.1 1,
              isHomog_monomial _ _ (Finset.mem_filter.mp α.2).2⟩ :
              Homog L n (a + 1)) := by
        apply Subtype.ext; ext β
        rw [coeff_homogPart, Submodule.coe_sum, MvPolynomial.coeff_sum]
        simp_rw [SetLike.val_smul, AddMonoidAlgebra.coeff_smul, smul_apply,
          MvPolynomial.coeff_monomial, smul_eq_mul]
        by_cases hbm : miDeg β = a + 1
        · simp only [hbm, ↓reduceIte]
          by_cases hbs : β ∈ u.1.support
          · have hmem : β ∈ S_top := Finset.mem_filter.mpr ⟨hbs, hbm⟩
            rw [Finset.sum_eq_single_of_mem ⟨β, hmem⟩ (Finset.mem_attach _ _)]
            · simp
            · intro α _ hne
              have : β ≠ α.1 := fun e => hne (Subtype.ext e.symm)
              simp [this]
          · rw [MvPolynomial.notMem_support_iff.mp hbs]
            symm; refine Finset.sum_eq_zero fun α _ => ?_
            have : β ≠ α.1 := fun e => hbs (e ▸ (Finset.mem_filter.mp α.2).1)
            simp [this]
        · simp only [hbm, ↓reduceIte]
          symm; refine Finset.sum_eq_zero fun α _ => ?_
          have : β ≠ α.1 := fun e => hbm (e ▸ (Finset.mem_filter.mp α.2).2)
          simp [this]
      rw [hdecomp', map_sum, ← Finset.sum_attach S_top]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hdegα : deg (fun j => α.1 j) = a + 1 := by
        change ∑ j, α.1 j = a + 1; rw [← miDeg_eq_sum]; exact (Finset.mem_filter.mp α.2).2
      rw [hδ _ hdegα, map_smul, smul_eq_mul]
      dsimp only [w]
      split_ifs with h'
      · congr 1; congr 1; apply Subtype.ext; dsimp only
        have hexp : (Finsupp.equivFunOnFinite.symm fun j => α.1 j) = α.1 := by ext j; rfl
        rw [hexp]
      · exact absurd ⟨rfl, hdegα⟩ h'
    · rw [Pi.single_eq_of_ne hbr, mul_zero]
      refine Finset.sum_eq_zero fun α hα => ?_
      have hle := (u.2 α hα).2
      by_cases hlt : miDeg α ≤ a
      · have hmem : (b, fun j => α j) ∈ indices n q a := by
          rw [included]; change ∑ j, α j ≤ a; rwa [← miDeg_eq_sum]
        rw [hfix _ hmem, mul_zero]
      · have hdegα : deg (fun j => α j) = a + 1 := by
          change ∑ j, α j = a + 1; rw [← miDeg_eq_sum]; omega
        rw [hδ _ hdegα]
        simp [w, hbr]

omit [Algebra ℝ L] in
/-- If `P ∈ Homog L n d` (`1 ≤ d`) satisfies `pderiv j P = 0` for all `j`, then `P = 0`. -/
private lemma homog_eq_zero_of_pderiv_zero [CharZero L] {d : ℕ} (hd : 1 ≤ d)
    {P : MvPolynomial (Fin n) L} (hP : P.IsHomogeneous d)
    (hall : ∀ j : Fin n, MvPolynomial.pderiv j P = 0) : P = 0 := by
  by_contra hne
  obtain ⟨α, hα⟩ : ∃ α, P.coeff α ≠ 0 := by
    by_contra h0; push Not at h0; exact hne (MvPolynomial.ext _ _ h0)
  have hdeg : miDeg α = d := hP hα
  have hex : ∃ j : Fin n, α j ≠ 0 := by
    by_contra h0; push Not at h0; rw [miDeg_eq_sum] at hdeg; simp [h0] at hdeg; omega
  obtain ⟨j, hj⟩ := hex
  let β : Fin n →₀ ℕ := α - Finsupp.single j 1
  have hβ : β + Finsupp.single j 1 = α := by
    ext t
    simp only [β, add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with ht
    · subst ht; omega
    · omega
  have hc := congrArg (fun Q : MvPolynomial (Fin n) L => Q.coeff β) (hall j)
  rw [MvPolynomial.coeff_pderiv, ← Nat.cast_succ, AddMonoidAlgebra.coeff_zero, zero_apply, hβ] at hc
  exact mul_ne_zero hα (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) hc

/-- If `a = 3` and `u₄ = (homogPart 4 u)` satisfies `∂_g u₄ = 0` and `u₄ ≠ 0`, then
`u₄` cannot lie in `span { X_i * Q_r }`, giving a rank-test variation at every `r : Fin q`. -/
private lemma move_order_3_layer_4 [CharZero L] (p : Point n q L) (free4 : FreeAt p 4)
    {f : RingX n q} (hf : f ∈ subringOf (indices n q 3))
    {t₀ : Index n q} (ht₀_deg : deg t₀.2 = 3) (ht₀_ne : p (MvPolynomial.pderiv t₀ f) ≠ 0)
    (hg : gradient p f ≠ 0)
    (u : PolyJet L n 4) (hu4 : homogPart 4 u.1 ≠ 0) (hs : sym4At (gradient p f) u = 0)
    (r : Fin q) :
    ∃ δ : Derivation ℝ L L, (∀ i, δ (gradient p f i) = 0) ∧
      ∃ c : L, c ≠ 0 ∧ varyJet p 4 δ u = c • Pi.single r 1 := by
  let Qr : Homog L n 3 :=
    ⟨∑ s : SymSlotP n 3, MvPolynomial.monomial (slotFinsupp s)
        (p (MvPolynomial.pderiv (r, fun j => slotFinsupp s j) f)),
      MvPolynomial.IsHomogeneous.sum _ _ _ fun s _ =>
        isHomog_monomial _ _ (miDeg_slotFinsupp s)⟩
  let T : (Fin n → L) →ₗ[L] Homog L n 4 :=
    { toFun := fun c => ⟨linForm c * Qr.1, (linForm_isHomog c).mul Qr.2⟩
      map_add' := fun c₁ c₂ => Subtype.ext (by
        change linForm (c₁ + c₂) * Qr.1 = linForm c₁ * Qr.1 + linForm c₂ * Qr.1
        unfold linForm; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, add_mul])
      map_smul' := fun a c => Subtype.ext (by
        change linForm (a • c) * Qr.1 = a • (linForm c * Qr.1)
        unfold linForm
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, Algebra.smul_mul_assoc]) }
  by_cases hmem : homogPart 4 u.1 ∈ LinearMap.range T
  · exfalso
    obtain ⟨c, hc⟩ := hmem
    have hprod : (homogPart 4 u.1).1 = linForm c * Qr.1 := congrArg Subtype.val hc.symm
    have hne : (homogPart 4 u.1).1 ≠ 0 := fun e => hu4 (Subtype.ext e)
    have hL_ne : linForm c ≠ 0 := fun e => hne (by rw [hprod, e, zero_mul])
    have hQ_ne : Qr.1 ≠ 0 := fun e => hne (by rw [hprod, e, mul_zero])
    have hd4 : dirDeriv (gradient p f) (linForm c * Qr.1) = 0 := by
      rw [← hprod]; exact congrArg (fun z => z.2.1) hs
    have hdQ : dirDeriv (gradient p f) Qr.1 = 0 := dirDeriv_mul_eq_zero hg hL_ne hQ_ne hd4
    have ht₀_lvl : t₀ ∈ level n q 3 := mem_level.mpr ⟨fun h0 => by
      rw [h0] at ht₀_deg; simp [deg] at ht₀_deg, ht₀_deg.le⟩
    have hQr_pderiv_zero (j : Fin n) : MvPolynomial.pderiv j Qr.1 = 0 := by
      obtain ⟨δ, hfix, hδg⟩ := movement (a := 3) (by omega) p free4 hf t₀ ht₀_lvl ht₀_deg ht₀_ne
        (Pi.single j (1 : L))
      have hQr_fixed (α : Fin n →₀ ℕ) : δ (Qr.1.coeff α) = 0 := by
        simp only [Qr, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, map_sum]
        refine Finset.sum_eq_zero fun s _ => ?_
        split_ifs
        · exact fixed p δ hfix (pderiv_supported hf _)
        · exact map_zero δ
      have hpd_fixed (i : Fin n) (α : Fin n →₀ ℕ) : δ ((MvPolynomial.pderiv i Qr.1).coeff α) = 0 := by
        rw [MvPolynomial.coeff_pderiv, ← Nat.cast_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
          hQr_fixed, mul_zero, add_zero]
        have hnat : δ ((α i + 1 : ℕ) : L) = 0 := by
          have : ((α i + 1 : ℕ) : L) = algebraMap ℝ L ((α i + 1 : ℕ) : ℝ) := by simp
          rw [this, Derivation.map_algebraMap]
        rw [hnat, mul_zero]
      ext α
      have h0 : δ ((dirDeriv (gradient p f) Qr.1).coeff α) = 0 := by
        rw [hdQ, AddMonoidAlgebra.coeff_zero, zero_apply, map_zero]
      rw [dirDeriv_apply, MvPolynomial.coeff_sum, map_sum] at h0
      have hterm (i : Fin n) :
          δ ((gradient p f i • MvPolynomial.pderiv i Qr.1).coeff α) =
          Pi.single (M := fun _ => L) j (1 : L) i * (MvPolynomial.pderiv i Qr.1).coeff α := by
        rw [AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul, Derivation.leibniz,
          smul_eq_mul, smul_eq_mul, hpd_fixed, mul_zero, zero_add, hδg i, mul_comm]
      simp_rw [hterm] at h0
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at h0
      · simpa [AddMonoidAlgebra.coeff_zero] using h0
      · intro i _ hij; simp [Pi.single_eq_of_ne hij]
    exact hQ_ne (homog_eq_zero_of_pderiv_zero (by omega) Qr.2 hQr_pderiv_zero)
  · obtain ⟨ψ, hψ_kill, hψ_ne⟩ := dual_avoid_span (LinearMap.range T) hmem
    refine move_on_top_layer_of_dual (a := 3) (by omega) p free4 hf u r ψ (fun i => ?_) hψ_ne
    have hTi : T (Pi.single i 1) = ⟨MvPolynomial.X i * Qr.1, (MvPolynomial.isHomogeneous_X L i).mul Qr.2⟩ := by
      apply Subtype.ext
      change linForm (Pi.single i (1 : L)) * Qr.1 = MvPolynomial.X i * Qr.1
      congr 1; unfold linForm
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    rw [← hTi]
    exact hψ_kill _ ⟨Pi.single i 1, rfl⟩

/-- If `a = 2` and `u₃ = (homogPart 3 u)` satisfies `∂_g² u₃ = 0` and `u₃ ≠ 0`, then
`u₃` cannot lie in `span { X_i * Q_r }`, giving a rank-test variation at every `r : Fin q`. -/
private lemma move_order_2_layer_3 [CharZero L] (p : Point n q L) (free3 : FreeAt p 3)
    {f : RingX n q} (hf : f ∈ subringOf (indices n q 2))
    {t₀ : Index n q} (ht₀_deg : deg t₀.2 = 2) (ht₀_ne : p (MvPolynomial.pderiv t₀ f) ≠ 0)
    (hg : gradient p f ≠ 0)
    (u : PolyJet L n 3) (hu3 : homogPart 3 u.1 ≠ 0) (hs : sym3At (gradient p f) u = 0)
    (r : Fin q) :
    ∃ δ : Derivation ℝ L L, (∀ i, δ (gradient p f i) = 0) ∧
      ∃ c : L, c ≠ 0 ∧ varyJet p 3 δ u = c • Pi.single r 1 := by
  let Qr : Homog L n 2 :=
    ⟨∑ s : SymSlotP n 2, MvPolynomial.monomial (slotFinsupp s)
        (p (MvPolynomial.pderiv (r, fun j => slotFinsupp s j) f)),
      MvPolynomial.IsHomogeneous.sum _ _ _ fun s _ =>
        isHomog_monomial _ _ (miDeg_slotFinsupp s)⟩
  let T : (Fin n → L) →ₗ[L] Homog L n 3 :=
    { toFun := fun c => ⟨linForm c * Qr.1, (linForm_isHomog c).mul Qr.2⟩
      map_add' := fun c₁ c₂ => Subtype.ext (by
        change linForm (c₁ + c₂) * Qr.1 = linForm c₁ * Qr.1 + linForm c₂ * Qr.1
        unfold linForm; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, add_mul])
      map_smul' := fun a c => Subtype.ext (by
        change linForm (a • c) * Qr.1 = a • (linForm c * Qr.1)
        unfold linForm
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, Algebra.smul_mul_assoc]) }
  by_cases hmem : homogPart 3 u.1 ∈ LinearMap.range T
  · exfalso
    obtain ⟨c, hc⟩ := hmem
    have hprod : (homogPart 3 u.1).1 = linForm c * Qr.1 := congrArg Subtype.val hc.symm
    have hne : (homogPart 3 u.1).1 ≠ 0 := fun e => hu3 (Subtype.ext e)
    have hL_ne : linForm c ≠ 0 := fun e => hne (by rw [hprod, e, zero_mul])
    have hQ_ne : Qr.1 ≠ 0 := fun e => hne (by rw [hprod, e, mul_zero])
    have hd3 : dirDeriv (gradient p f) (dirDeriv (gradient p f) (linForm c * Qr.1)) = 0 := by
      rw [← hprod]; exact congrArg Subtype.val hs
    have hdQ : dirDeriv (gradient p f) (dirDeriv (gradient p f) Qr.1) = 0 :=
      dirDeriv2_mul_eq_zero hg hL_ne hQ_ne hd3
    have ht₀_lvl : t₀ ∈ level n q 2 := mem_level.mpr ⟨fun h0 => by
      rw [h0] at ht₀_deg; simp [deg] at ht₀_deg, ht₀_deg.le⟩
    have hquad (x : Vec ℝ n) (α : Fin n →₀ ℕ) :
        (∑ a : Fin n, ∑ b : Fin n, (embed L x a * embed L x b) *
          (MvPolynomial.pderiv a (MvPolynomial.pderiv b Qr.1)).coeff α) = 0 := by
      obtain ⟨δ, hfix, hδg⟩ := movement (a := 2) (by omega) p free3 hf t₀ ht₀_lvl ht₀_deg ht₀_ne
        (embed L x)
      have hQr_fixed (β : Fin n →₀ ℕ) : δ (Qr.1.coeff β) = 0 := by
        simp only [Qr, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, map_sum]
        refine Finset.sum_eq_zero fun s _ => ?_
        split_ifs
        · exact fixed p δ hfix (pderiv_supported hf _)
        · exact map_zero δ
      have hpd1_fixed (b : Fin n) (β : Fin n →₀ ℕ) :
          δ ((MvPolynomial.pderiv b Qr.1).coeff β) = 0 := by
        rw [MvPolynomial.coeff_pderiv, ← Nat.cast_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
          hQr_fixed, mul_zero, add_zero]
        have hnat : δ ((β b + 1 : ℕ) : L) = 0 := by
          have : ((β b + 1 : ℕ) : L) = algebraMap ℝ L ((β b + 1 : ℕ) : ℝ) := by simp
          rw [this, Derivation.map_algebraMap]
        rw [hnat, mul_zero]
      have hpd2_fixed (a b : Fin n) :
          δ ((MvPolynomial.pderiv a (MvPolynomial.pderiv b Qr.1)).coeff α) = 0 := by
        rw [MvPolynomial.coeff_pderiv, ← Nat.cast_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
          hpd1_fixed, mul_zero, add_zero]
        have hnat : δ ((α a + 1 : ℕ) : L) = 0 := by
          have : ((α a + 1 : ℕ) : L) = algebraMap ℝ L ((α a + 1 : ℕ) : ℝ) := by simp
          rw [this, Derivation.map_algebraMap]
        rw [hnat, mul_zero]
      have hsum_g : (∑ a : Fin n, ∑ b : Fin n, (gradient p f a * gradient p f b) *
          (MvPolynomial.pderiv a (MvPolynomial.pderiv b Qr.1)).coeff α) = 0 := by
        have hc0 : (dirDeriv (gradient p f) (dirDeriv (gradient p f) Qr.1)).coeff α = 0 := by
          rw [hdQ, AddMonoidAlgebra.coeff_zero, zero_apply]
        rw [← hc0, dirDeriv_apply, dirDeriv_apply]
        simp only [map_sum, MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_smul, smul_apply,
          smul_eq_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hlin : MvPolynomial.pderiv a (gradient p f b • MvPolynomial.pderiv b Qr.1) =
            gradient p f b • MvPolynomial.pderiv a (MvPolynomial.pderiv b Qr.1) :=
          (MvPolynomial.pderiv a).toLinearMap.map_smul _ _
        rw [hlin, AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul]; ring
      have hstep := (deriv_homog_deg2 δ hδg
        (fun a b => (MvPolynomial.pderiv a (MvPolynomial.pderiv b Qr.1)).coeff α) hpd2_fixed).1
      rw [hsum_g, deriv_iterate_zero] at hstep
      have h2 : (2 : ℕ) • (∑ a : Fin n, ∑ b : Fin n, (embed L x a * embed L x b) *
          (MvPolynomial.pderiv a (MvPolynomial.pderiv b Qr.1)).coeff α) = 0 := hstep.symm
      rw [nsmul_eq_mul] at h2
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hdiag (j : Fin n) (α : Fin n →₀ ℕ) :
        (MvPolynomial.pderiv j (MvPolynomial.pderiv j Qr.1)).coeff α = 0 := by
      have h := hquad (Pi.single j (1 : ℝ)) α
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at h
      · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at h
        · simpa [embed] using h
        · intro b _ hbj; simp [embed, Pi.single_eq_of_ne hbj]
      · intro a _ haj
        exact Finset.sum_eq_zero fun b _ => by simp [embed, Pi.single_eq_of_ne haj]
    have hpd2_all (j k : Fin n) (α : Fin n →₀ ℕ) :
        (MvPolynomial.pderiv j (MvPolynomial.pderiv k Qr.1)).coeff α = 0 := by
      by_cases hjk : j = k
      · subst hjk; exact hdiag j α
      · have h := hquad (Pi.single j (1 : ℝ) + Pi.single k (1 : ℝ)) α
        have heval (t : Fin n) :
            embed L (Pi.single (M := fun _ : Fin n => ℝ) j (1 : ℝ) +
              Pi.single (M := fun _ : Fin n => ℝ) k (1 : ℝ)) t =
              (if t = j then 1 else 0) + (if t = k then 1 else 0) := by
          simp [embed, Pi.single_apply, eq_comm]
        simp_rw [heval] at h
        have hpair :
            (∑ a : Fin n, ∑ b : Fin n,
              (((if a = j then (1 : L) else 0) + (if a = k then 1 else 0)) *
               ((if b = j then (1 : L) else 0) + (if b = k then 1 else 0))) *
              (MvPolynomial.pderiv a (MvPolynomial.pderiv b Qr.1)).coeff α) =
            (MvPolynomial.pderiv j (MvPolynomial.pderiv j Qr.1)).coeff α +
            (MvPolynomial.pderiv j (MvPolynomial.pderiv k Qr.1)).coeff α +
            (MvPolynomial.pderiv k (MvPolynomial.pderiv j Qr.1)).coeff α +
            (MvPolynomial.pderiv k (MvPolynomial.pderiv k Qr.1)).coeff α := by
          have hexp (a b : Fin n) (C : L) :
              (((if a = j then (1 : L) else 0) + (if a = k then 1 else 0)) *
               ((if b = j then (1 : L) else 0) + (if b = k then 1 else 0))) * C =
              (if a = j ∧ b = j then C else 0) + (if a = j ∧ b = k then C else 0) +
              (if a = k ∧ b = j then C else 0) + (if a = k ∧ b = k then C else 0) := by
            by_cases haj : a = j <;> by_cases hak : a = k <;>
            by_cases hbj : b = j <;> by_cases hbk : b = k <;>
            simp [haj, hak, hbj, hbk, hjk, Ne.symm hjk]
          have hcol (u v : Fin n) :
              (∑ a : Fin n, ∑ b : Fin n, if a = u ∧ b = v then
                  (MvPolynomial.pderiv a (MvPolynomial.pderiv b Qr.1)).coeff α else 0) =
                (MvPolynomial.pderiv u (MvPolynomial.pderiv v Qr.1)).coeff α := by
            rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
            · rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ _)]
              · simp
              · intro b _ hbv; simp [hbv]
            · intro a _ hau; exact Finset.sum_eq_zero fun b _ => by simp [hau]
          simp_rw [hexp, Finset.sum_add_distrib, hcol]
        rw [hpair, hdiag j α, hdiag k α, MvPolynomial.pderiv_comm k j, zero_add, add_zero,
          ← two_mul] at h
        exact (mul_eq_zero.mp h).resolve_left two_ne_zero
    have hpd1_all (k : Fin n) : MvPolynomial.pderiv k Qr.1 = 0 := by
      have hhom1 : (MvPolynomial.pderiv k Qr.1).IsHomogeneous 1 := isHomog_pderiv k Qr.2
      exact homog_eq_zero_of_pderiv_zero (by omega) hhom1 fun j => by
        ext α; rw [hpd2_all j k α, AddMonoidAlgebra.coeff_zero, zero_apply]
    exact hQ_ne (homog_eq_zero_of_pderiv_zero (by omega) Qr.2 hpd1_all)
  · obtain ⟨ψ, hψ_kill, hψ_ne⟩ := dual_avoid_span (LinearMap.range T) hmem
    refine move_on_top_layer_of_dual (a := 2) (by omega) p free3 hf u r ψ (fun i => ?_) hψ_ne
    have hTi : T (Pi.single i 1) = ⟨MvPolynomial.X i * Qr.1, (MvPolynomial.isHomogeneous_X L i).mul Qr.2⟩ := by
      apply Subtype.ext
      change linForm (Pi.single i (1 : L)) * Qr.1 = MvPolynomial.X i * Qr.1
      congr 1; unfold linForm
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    rw [← hTi]
    exact hψ_kill _ ⟨Pi.single i 1, rfl⟩

end LowOrderTests

/-! ### 8. Exhaustive Exclusion and Prime Avoidance (`idealAvoids_above`, `idealAvoids_two_nine`) -/

section ExclusionAndAvoids

variable {n q : ℕ} {L : Type} [Field L] [Algebra ℝ L]

/-- **Exhaustive Exclusion Theorem (`psi2_exclusion`)**:
for ALL `n ≥ 1` and `q > qThreshold n`, no minimal prime `P = ker p` of `idealPsi2 n q`
can admit an omitted set `B` of size `≤ n` (`Omit p B`). -/
theorem psi2_exclusion [CharZero L] (hn : 0 < n) (hq : qThreshold n < q)
    (p : Point n q L) (hp : RingHom.ker p.toRingHom ∈ (idealPsi2 n q).minimalPrimes)
    {B : Finset (Index n q)} (hc : B.card ≤ n) (hb : Omit p B) : False := by
  obtain ⟨b₀, hb₀_mem, hb₀_ne⟩ := higher_isometric_universal_seed hn hq
  obtain ⟨a, act, free⟩ := last_active p hb ⟨b₀, hp.1.2 hb₀_mem, hb₀_ne⟩
  obtain ⟨f, hf, hfz, t₀, ht₀_deg, ht₀_ne⟩ := act
  have hg : gradient p f ≠ 0 := by
    intro hg0
    by_cases ha0 : a = 0
    · subst ha0
      have ht0 : t₀.2 = 0 := degree_zero t₀.2 ht₀_deg
      obtain ⟨δ, hδ⟩ := value_deriv p (free 1 (by omega)) t₀.1 hf ⟨0, hn⟩
      rw [hg0, Pi.zero_apply, map_zero] at hδ
      have ht_eq : (t₀.1, (0 : MI n)) = t₀ := Prod.ext rfl ht0.symm
      rw [ht_eq] at hδ
      exact ht₀_ne hδ.symm
    · have ha1 : 1 ≤ a := by omega
      have ht₀_lvl : t₀ ∈ level n q a := mem_level.mpr ⟨fun h0 => by
        rw [h0] at ht₀_deg; simp [deg] at ht₀_deg; omega, ht₀_deg.le⟩
      obtain ⟨δ, _, hδ⟩ := movement ha1 p (free (a + 1) (by omega)) hf t₀ ht₀_lvl ht₀_deg ht₀_ne
        (Pi.single ⟨0, hn⟩ (1 : L))
      have h0 := hδ ⟨0, hn⟩
      rw [hg0, Pi.zero_apply, map_zero, Pi.single_eq_same] at h0
      exact zero_ne_one h0
  have h2inj : Function.Injective (jetMap p 2) :=
    twoJetMap_injective hn hq p ((defect_jet_le_card p 2 hb).trans hc)
  have hfull : FullColRank p (gradient p f) := by
    intro u hu_zero hd3 hd4
    let v : PolyJet L n 4 := polyJet4Equiv.symm u
    have hv_jet : jetMap p 4 v = 0 := by rwa [← fourJetMap_eq_jetMap4]
    have hv_parts : (homogPart 1 v.1, homogPart 2 v.1, homogPart 3 v.1, homogPart 4 v.1) = u :=
      polyJet4Equiv.apply_symm_apply u
    have hv3 : homogPart 3 v.1 = u.2.2.1 := congrArg (fun z : FourJet L n => z.2.2.1) hv_parts
    have hv4 : homogPart 4 v.1 = u.2.2.2 := congrArg (fun z : FourJet L n => z.2.2.2) hv_parts
    have hv_sym4 : sym4At (gradient p f) v = 0 := by
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · change dirDeriv (gradient p f) (dirDeriv (gradient p f) (homogPart 3 v.1).1) = 0
        rw [hv3]; exact hd3
      · change dirDeriv (gradient p f) (homogPart 4 v.1).1 = 0
        rw [hv4]; exact hd4
    have hv_eq_zero : v = 0 := by
      by_cases ha4 : 4 ≤ a
      · obtain ⟨x, _, hx_good⟩ := good_direction_4 hn hq p h2inj
          ((defect_jet_le_card p 4 hb).trans hc)
        have ht₀_lvl : t₀ ∈ level n q a := mem_level.mpr ⟨fun h0 => by
          rw [h0] at ht₀_deg; simp [deg] at ht₀_deg; omega, ht₀_deg.le⟩
        obtain ⟨δ, hfix_a, hδg⟩ := movement (by omega : 1 ≤ a) p (free (a + 1) (by omega))
          hf t₀ ht₀_lvl ht₀_deg ht₀_ne (embed L x)
        have hfix4 : Fixed p 4 δ := fun t ht =>
          hfix_a t (included.mpr ((included.mp ht).trans ha4))
        exact transport_colRank4 p δ hfix4 (gradient p f) x hδg hx_good v hv_jet hv_sym4
      · have hv4_zero : homogPart 4 v.1 = 0 := by
          by_contra hv4_ne
          by_cases ha3 : a = 3
          · subst ha3
            exact rank_test_4 hn hq p (gradient p f) hg v hv_jet hv_sym4
              (move_order_3_layer_4 p (free 4 (by omega)) hf ht₀_deg ht₀_ne hg v hv4_ne hv_sym4)
          · exact rank_test_4 hn hq p (gradient p f) hg v hv_jet hv_sym4
              (move_below_layer (by omega : 1 ≤ 4) (by omega : a + 1 < 4) p (free 4 (by omega))
                hf v hv4_ne)
        let v3 : PolyJet L n 3 := ⟨v.1, fun α hα => by
          refine ⟨(v.2 α hα).1, ?_⟩
          have hle := (v.2 α hα).2
          by_contra hgt
          have h4 : miDeg α = 4 := by omega
          have hc0 : (homogPart 4 v.1).1.coeff α = 0 := by
            rw [hv4_zero]; simp [AddMonoidAlgebra.coeff_zero]
          rw [coeff_homogPart] at hc0
          simp only [h4, ↓reduceIte] at hc0
          exact MvPolynomial.mem_support_iff.mp hα hc0⟩
        have hv3_jet : jetMap p 3 v3 = 0 := hv_jet
        have hv3_sym3 : sym3At (gradient p f) v3 = 0 := congrArg Prod.fst hv_sym4
        have hv3_zero : v3 = 0 := by
          by_cases ha3 : a = 3
          · subst ha3
            obtain ⟨x, _, hx_good⟩ := good_direction_3 hn hq p h2inj
              ((defect_jet_le_card p 3 hb).trans hc)
            have ht₀_lvl : t₀ ∈ level n q 3 := mem_level.mpr ⟨fun h0 => by
              rw [h0] at ht₀_deg; simp [deg] at ht₀_deg, ht₀_deg.le⟩
            obtain ⟨δ, hfix3, hδg⟩ := movement (a := 3) (by omega) p (free 4 (by omega))
              hf t₀ ht₀_lvl ht₀_deg ht₀_ne (embed L x)
            exact transport_colRank3 p δ hfix3 (gradient p f) x hδg hx_good v3 hv3_jet hv3_sym3
          · have hv3_top_zero : homogPart 3 v3.1 = 0 := by
              by_contra hv3_ne
              by_cases ha2 : a = 2
              · subst ha2
                exact rank_test_3 hn hq p (gradient p f) hg v3 hv3_jet hv3_sym3
                  (move_order_2_layer_3 p (free 3 (by omega)) hf ht₀_deg ht₀_ne hg v3 hv3_ne hv3_sym3)
              · exact rank_test_3 hn hq p (gradient p f) hg v3 hv3_jet hv3_sym3
                  (move_below_layer (by omega : 1 ≤ 3) (by omega : a + 1 < 3) p (free 3 (by omega))
                    hf v3 hv3_ne)
            let v2 : PolyJet L n 2 := ⟨v3.1, fun α hα => by
              refine ⟨(v3.2 α hα).1, ?_⟩
              have hle := (v3.2 α hα).2
              by_contra hgt
              have h3 : miDeg α = 3 := by omega
              have hc0 : (homogPart 3 v3.1).1.coeff α = 0 := by
                rw [hv3_top_zero]; simp [AddMonoidAlgebra.coeff_zero]
              rw [coeff_homogPart] at hc0
              simp only [h3, ↓reduceIte] at hc0
              exact MvPolynomial.mem_support_iff.mp hα hc0⟩
            have hv2_zero : v2 = 0 := h2inj (hv3_jet.trans (map_zero _).symm)
            have hval : v3.1 = 0 := congrArg Subtype.val hv2_zero
            exact Subtype.ext hval
        have hval : v.1 = 0 := congrArg Subtype.val hv3_zero
        exact Subtype.ext hval
    rw [← hv_parts, hv_eq_zero]
    exact map_zero polyJet4Equiv
  exact psi2_descent_impossible p hp hfz hg hfull

/-- **Prime Avoidance Theorem above threshold (`idealAvoids_above`)**:
for EVERY `n ≥ 1`, EVERY `q > qThreshold n = s_{n,2} + s_{n,4}`, and EVERY set `B` of at most `n`
jet coordinates, there exists a nonzero polynomial multiplier `f ∈ idealPsi2 n q` avoiding `B`. -/
theorem idealAvoids_above {n q : ℕ} (hn : 0 < n) (hq : qThreshold n < q) :
    IdealAvoids n q := by
  intro B hc
  let A := MvPolynomial.supported ℝ (↑B : Set (Index n q))ᶜ
  let T : Submonoid (RingX n q) :=
    { carrier := {u | u ∈ A ∧ u ≠ 0}
      one_mem' := ⟨one_mem _, one_ne_zero⟩
      mul_mem' := fun {u v} hu hv => ⟨mul_mem hu.1 hv.1, mul_ne_zero hu.2 hv.2⟩ }
  have nd : ¬Disjoint (idealPsi2 n q : Set (RingX n q)) T := by
    intro dis
    obtain ⟨Q, hQ, hcQ, hdis⟩ := Ideal.exists_le_prime_disjoint (idealPsi2 n q) T dis
    obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le hcQ
    have := hP.1.1
    let D := RingX n q ⧸ P
    let F := FractionRing D
    let p : Point n q F := (IsScalarTower.toAlgHom ℝ D F).comp (Ideal.Quotient.mkₐ ℝ P)
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℝ F).injective
    have he : RingHom.ker p.toRingHom = P := by
      ext f
      exact (map_eq_zero_iff _ (IsFractionRing.injective D F)
        (x := Ideal.Quotient.mk P f)).trans Ideal.Quotient.eq_zero_iff_mem
    apply psi2_exclusion hn hq p (he.symm ▸ hP) hc
    intro S hs f hf hz
    by_contra hne
    have hp : f ∈ P := by rw [← he]; exact hz
    have hm : f ∈ A := MvPolynomial.mem_supported.mpr fun _ ht =>
      Finset.disjoint_left.mp hs (MvPolynomial.mem_supported.mp hf ht)
    exact Set.disjoint_left.mp hdis (hPQ hp) ⟨hm, hne⟩
  obtain ⟨f, hf, hm⟩ := Set.not_disjoint_iff.mp nd
  exact ⟨f, hf, hm.2, Finset.disjoint_left.mpr fun _ ht => MvPolynomial.mem_supported.mp hm.1 ht⟩

/-- First above-threshold case `n = 2, q = 9`: `qThreshold 2 = 3 + 5 = 8 < 9`. -/
theorem idealAvoids_two_nine : IdealAvoids 2 9 :=
  idealAvoids_above (by omega : 0 < 2) (by decide : qThreshold 2 < 9)

end ExclusionAndAvoids

end HigherOrderPDE.HigherIsometric.AllDimensions
end
