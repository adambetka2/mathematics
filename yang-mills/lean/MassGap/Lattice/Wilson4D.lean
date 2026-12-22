module

public import MassGap.Defs
public import MassGap.Quantum.OSReconstruction
public import MassGap.Quantum.SU2Harmonic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory Filter Topology Set

namespace YMMassGap

section SU2Haar

lemma continuous_su2_coord (i : Fin 4) : Continuous (fun g : SU2 => g.1 i) :=
  (continuous_apply i).comp continuous_subtypeVal

lemma SU2.continuous_normTrace : Continuous SU2.normTrace :=
  continuous_su2_coord 0

lemma SU2.continuous_inner : Continuous (fun p : SU2 × SU2 => SU2.inner p.1 p.2) := by
  unfold SU2.inner
  have h0 : Continuous (fun p : SU2 × SU2 => p.1.1 0 * p.2.1 0) :=
    ((continuous_su2_coord 0).comp continuous_fst).mul ((continuous_su2_coord 0).comp continuous_snd)
  have h1 : Continuous (fun p : SU2 × SU2 => p.1.1 1 * p.2.1 1) :=
    ((continuous_su2_coord 1).comp continuous_fst).mul ((continuous_su2_coord 1).comp continuous_snd)
  have h2 : Continuous (fun p : SU2 × SU2 => p.1.1 2 * p.2.1 2) :=
    ((continuous_su2_coord 2).comp continuous_fst).mul ((continuous_su2_coord 2).comp continuous_snd)
  have h3 : Continuous (fun p : SU2 × SU2 => p.1.1 3 * p.2.1 3) :=
    ((continuous_su2_coord 3).comp continuous_fst).mul ((continuous_su2_coord 3).comp continuous_snd)
  exact ((h0.add h1).add h2).add h3

lemma SU2.abs_coord_le_one (g : SU2) (i : Fin 4) : |g.1 i| ≤ 1 := by
  have hg := g.2
  have h0 := sq_nonneg (g.1 0)
  have h1 := sq_nonneg (g.1 1)
  have h2 := sq_nonneg (g.1 2)
  have h3 := sq_nonneg (g.1 3)
  have hsq : (g.1 i) ^ 2 ≤ 1 := by
    fin_cases i
    · change (g.1 0) ^ 2 ≤ 1; linarith
    · change (g.1 1) ^ 2 ≤ 1; linarith
    · change (g.1 2) ^ 2 ≤ 1; linarith
    · change (g.1 3) ^ 2 ≤ 1; linarith
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

instance su2CompactSpace : CompactSpace SU2 := by
  have hclosed : IsClosed { q : Fin 4 → ℝ | q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1 } := by
    refine isClosed_eq ?_ continuous_const
    have c0 : Continuous (fun q : Fin 4 → ℝ => q 0 ^ 2) := (continuous_apply 0).pow 2
    have c1 : Continuous (fun q : Fin 4 → ℝ => q 1 ^ 2) := (continuous_apply 1).pow 2
    have c2 : Continuous (fun q : Fin 4 → ℝ => q 2 ^ 2) := (continuous_apply 2).pow 2
    have c3 : Continuous (fun q : Fin 4 → ℝ => q 3 ^ 2) := (continuous_apply 3).pow 2
    exact ((c0.add c1).add c2).add c3
  have hsub : { q : Fin 4 → ℝ | q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1 } ⊆
      Set.univ.pi (fun _ : Fin 4 => Set.Icc (-1 : ℝ) 1) := by
    intro q hq i _
    have h := SU2.abs_coord_le_one ⟨q, hq⟩ i
    exact abs_le.mp h
  have hbox : IsCompact (Set.univ.pi (fun _ : Fin 4 => Set.Icc (-1 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  exact isCompact_iff_compactSpace.mp (hbox.of_isClosed_subset hclosed hsub)

instance su2IsTopologicalGroup : IsTopologicalGroup SU2 where
  continuous_mul := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i => ?_
    have hcoord : ∀ j : Fin 4, Continuous (fun p : SU2 × SU2 => p.1.1 j) :=
      fun j => (continuous_su2_coord j).comp continuous_fst
    have hcoord2 : ∀ j : Fin 4, Continuous (fun p : SU2 × SU2 => p.2.1 j) :=
      fun j => (continuous_su2_coord j).comp continuous_snd
    change Continuous (fun p : SU2 × SU2 => SU2.qmul p.1.1 p.2.1 i)
    fin_cases i <;> simp only [SU2.qmul]
    · exact (((hcoord 0).mul (hcoord2 0)).sub ((hcoord 1).mul (hcoord2 1))).sub
        ((hcoord 2).mul (hcoord2 2)) |>.sub ((hcoord 3).mul (hcoord2 3))
    · exact (((hcoord 0).mul (hcoord2 1)).add ((hcoord 1).mul (hcoord2 0))).add
        ((hcoord 2).mul (hcoord2 3)) |>.sub ((hcoord 3).mul (hcoord2 2))
    · exact (((hcoord 0).mul (hcoord2 2)).sub ((hcoord 1).mul (hcoord2 3))).add
        ((hcoord 2).mul (hcoord2 0)) |>.add ((hcoord 3).mul (hcoord2 1))
    · exact (((hcoord 0).mul (hcoord2 3)).add ((hcoord 1).mul (hcoord2 2))).sub
        ((hcoord 2).mul (hcoord2 1)) |>.add ((hcoord 3).mul (hcoord2 0))
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i => ?_
    change Continuous (fun p : SU2 => SU2.qconj p.1 i)
    fin_cases i <;> simp only [SU2.qconj]
    · exact continuous_su2_coord 0
    · exact (continuous_su2_coord 1).neg
    · exact (continuous_su2_coord 2).neg
    · exact (continuous_su2_coord 3).neg

instance su2BorelSpace : BorelSpace SU2 := inferInstance

def su2UnivPosCompact : TopologicalSpace.PositiveCompacts SU2 :=
  ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

def su2Haar : Measure SU2 :=
  Measure.haarMeasure su2UnivPosCompact

instance su2Haar_isProbabilityMeasure : IsProbabilityMeasure su2Haar :=
  ⟨Measure.haarMeasure_self⟩

instance su2Haar_isHaarMeasure : Measure.IsHaarMeasure su2Haar :=
  Measure.isHaarMeasure_haarMeasure su2UnivPosCompact

instance su2Haar_isMulLeftInvariant : Measure.IsMulLeftInvariant su2Haar :=
  Measure.isMulLeftInvariant_haarMeasure su2UnivPosCompact

instance su2Haar_isMulRightInvariant : Measure.IsMulRightInvariant su2Haar := by
  constructor
  intro a
  let ν : Measure SU2 := Measure.map (· * a) su2Haar
  have hν_univ : ν Set.univ = 1 := by
    dsimp only [ν]
    rw [Measure.map_apply (measurable_mul_const a) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
  have hν_prob : IsProbabilityMeasure ν := ⟨hν_univ⟩
  have hν_left : Measure.IsMulLeftInvariant ν := by
    constructor
    intro g
    dsimp only [ν]
    rw [Measure.map_map (measurable_const_mul g) (measurable_mul_const a)]
    have hcomp : (fun x : SU2 => g * x) ∘ (fun x : SU2 => x * a) =
        (fun x : SU2 => x * a) ∘ (fun x : SU2 => g * x) := by
      funext x
      simp [mul_assoc]
    rw [hcomp, ← Measure.map_map (measurable_mul_const a) (measurable_const_mul g),
      map_mul_left_eq_self su2Haar g]
  have heq : Measure.haarMeasure su2UnivPosCompact = ν :=
    (Measure.haarMeasure_eq_iff su2UnivPosCompact ν).mpr hν_univ
  exact heq.symm

instance su2Haar_isInvInvariant : Measure.IsInvInvariant su2Haar := by
  constructor
  let ν : Measure SU2 := Measure.map Inv.inv su2Haar
  have hν_univ : ν Set.univ = 1 := by
    dsimp only [ν]
    rw [Measure.map_apply continuous_inv.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
  have hν_prob : IsProbabilityMeasure ν := ⟨hν_univ⟩
  have hν_left : Measure.IsMulLeftInvariant ν := by
    constructor
    intro g
    dsimp only [ν]
    rw [Measure.map_map (measurable_const_mul g) continuous_inv.measurable]
    have hcomp : (fun x : SU2 => g * x) ∘ Inv.inv =
        Inv.inv ∘ (fun x : SU2 => x * g⁻¹) := by
      funext x
      simp [mul_inv_rev]
    rw [hcomp, ← Measure.map_map continuous_inv.measurable (measurable_mul_const g⁻¹),
      map_mul_right_eq_self su2Haar g⁻¹]
  have heq : Measure.haarMeasure su2UnivPosCompact = ν :=
    (Measure.haarMeasure_eq_iff su2UnivPosCompact ν).mpr hν_univ
  exact heq.symm

def su2MulLeftEquiv (a : SU2) : SU2 ≃ᵐ SU2 where
  toFun g := a * g
  invFun g := a⁻¹ * g
  left_inv g := by simp
  right_inv g := by simp
  measurable_toFun := (continuous_const.mul continuous_id).measurable
  measurable_invFun := (continuous_const.mul continuous_id).measurable

def su2MulRightEquiv (a : SU2) : SU2 ≃ᵐ SU2 where
  toFun g := g * a
  invFun g := g * a⁻¹
  left_inv g := by simp
  right_inv g := by simp
  measurable_toFun := (continuous_id.mul continuous_const).measurable
  measurable_invFun := (continuous_id.mul continuous_const).measurable

def su2InvEquiv : SU2 ≃ᵐ SU2 where
  toFun g := g⁻¹
  invFun g := g⁻¹
  left_inv g := inv_inv g
  right_inv g := inv_inv g
  measurable_toFun := continuous_inv.measurable
  measurable_invFun := continuous_inv.measurable

lemma measurePreserving_su2Haar_mul_left (a : SU2) :
    MeasurePreserving (su2MulLeftEquiv a) su2Haar su2Haar :=
  ⟨(su2MulLeftEquiv a).measurable, map_mul_left_eq_self su2Haar a⟩

lemma measurePreserving_su2Haar_mul_right (a : SU2) :
    MeasurePreserving (su2MulRightEquiv a) su2Haar su2Haar :=
  ⟨(su2MulRightEquiv a).measurable, map_mul_right_eq_self su2Haar a⟩

lemma measurePreserving_su2Haar_inv :
    MeasurePreserving su2InvEquiv su2Haar su2Haar :=
  ⟨su2InvEquiv.measurable, Measure.inv_eq_self su2Haar⟩

lemma integral_su2Haar_mul_left (a : SU2) (f : SU2 → ℝ) :
    ∫ g, f (a * g) ∂su2Haar = ∫ g, f g ∂su2Haar :=
  (measurePreserving_su2Haar_mul_left a).integral_comp' f

lemma integral_su2Haar_mul_right (a : SU2) (f : SU2 → ℝ) :
    ∫ g, f (g * a) ∂su2Haar = ∫ g, f g ∂su2Haar :=
  (measurePreserving_su2Haar_mul_right a).integral_comp' f

lemma integral_su2Haar_inv (f : SU2 → ℝ) :
    ∫ g, f g⁻¹ ∂su2Haar = ∫ g, f g ∂su2Haar :=
  measurePreserving_su2Haar_inv.integral_comp' f

def SU2.negOne : SU2 :=
  ⟨fun i => if i = 0 then -1 else 0, by norm_num⟩

lemma SU2.negOne_mul_coord (g : SU2) (i : Fin 4) : (SU2.negOne * g).1 i = -g.1 i := by
  change SU2.qmul SU2.negOne.1 g.1 i = -g.1 i
  fin_cases i <;> simp [SU2.qmul, SU2.negOne]

lemma SU2.mul_negOne_coord (g : SU2) (i : Fin 4) : (g * SU2.negOne).1 i = -g.1 i := by
  change SU2.qmul g.1 SU2.negOne.1 i = -g.1 i
  fin_cases i <;> simp [SU2.qmul, SU2.negOne]

lemma SU2.negOne_mul_comm (g : SU2) : SU2.negOne * g = g * SU2.negOne := by
  apply Subtype.ext; funext i
  rw [SU2.negOne_mul_coord, SU2.mul_negOne_coord]

lemma SU2.negOne_inv : SU2.negOne⁻¹ = SU2.negOne := by
  apply Subtype.ext; funext i
  change SU2.qconj SU2.negOne.1 i = SU2.negOne.1 i
  fin_cases i <;> simp [SU2.qconj, SU2.negOne]

lemma SU2.negOne_mul_negOne : SU2.negOne * SU2.negOne = 1 := by
  apply Subtype.ext; funext i
  rw [SU2.negOne_mul_coord]
  change -SU2.negOne.1 i = SU2.qone i
  fin_cases i <;> simp [SU2.negOne, SU2.qone]

lemma SU2.normTrace_negOne_mul (g : SU2) : SU2.normTrace (SU2.negOne * g) = -SU2.normTrace g :=
  SU2.negOne_mul_coord g 0

theorem integral_su2Haar_normTrace : ∫ g : SU2, SU2.normTrace g ∂su2Haar = 0 := by
  have h1 : ∫ g : SU2, SU2.normTrace (SU2.negOne * g) ∂su2Haar =
      ∫ g : SU2, SU2.normTrace g ∂su2Haar :=
    integral_su2Haar_mul_left SU2.negOne SU2.normTrace
  have h2 : ∫ g : SU2, SU2.normTrace (SU2.negOne * g) ∂su2Haar =
      -∫ g : SU2, SU2.normTrace g ∂su2Haar := by
    simp_rw [SU2.normTrace_negOne_mul]
    exact integral_neg _
  linarith

end SU2Haar

section ProductHaar

def piHaar (E : Type*) [Fintype E] : Measure (E → SU2) :=
  Measure.pi (fun _ : E => su2Haar)

instance piHaar_isProbabilityMeasure (E : Type*) [Fintype E] :
    IsProbabilityMeasure (piHaar E) := by
  unfold piHaar
  infer_instance

lemma measurePreserving_piHaar_pointwise {E : Type*} [Fintype E]
    (φ : E → (SU2 ≃ᵐ SU2)) (hφ : ∀ e, MeasurePreserving (φ e) su2Haar su2Haar) :
    MeasurePreserving (fun U : E → SU2 => fun e => φ e (U e)) (piHaar E) (piHaar E) := by
  have hmeas : Measurable (fun U : E → SU2 => fun e => φ e (U e)) :=
    measurable_pi_iff.mpr fun e => (φ e).measurable.comp (measurable_pi_apply e)
  refine ⟨hmeas, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun U : E → SU2 => fun e => φ e (U e)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun e => (φ e) ⁻¹' s e) := by
    ext U
    simp [Set.mem_pi]
  rw [hpre, piHaar, Measure.pi_pi]
  refine Finset.prod_congr rfl fun e _ => ?_
  exact (hφ e).measure_preimage (hs e).nullMeasurableSet

def piMulEquiv {E : Type*} (a b : E → SU2) : (E → SU2) ≃ᵐ (E → SU2) where
  toFun U e := a e * U e * b e
  invFun U e := (a e)⁻¹ * U e * (b e)⁻¹
  left_inv U := by funext e; group
  right_inv U := by funext e; group
  measurable_toFun := measurable_pi_iff.mpr fun e =>
    ((measurable_const.mul (measurable_pi_apply e)).mul measurable_const)
  measurable_invFun := measurable_pi_iff.mpr fun e =>
    ((measurable_const.mul (measurable_pi_apply e)).mul measurable_const)

lemma measurePreserving_piHaar_mul {E : Type*} [Fintype E] (a b : E → SU2) :
    MeasurePreserving (piMulEquiv a b) (piHaar E) (piHaar E) := by
  refine measurePreserving_piHaar_pointwise
    (fun e => (su2MulLeftEquiv (a e)).trans (su2MulRightEquiv (b e))) fun e => ?_
  exact (measurePreserving_su2Haar_mul_right (b e)).comp (measurePreserving_su2Haar_mul_left (a e))

def piInvOnEquiv {E : Type*} (p : E → Prop) [DecidablePred p] : (E → SU2) ≃ᵐ (E → SU2) where
  toFun U e := if p e then (U e)⁻¹ else U e
  invFun U e := if p e then (U e)⁻¹ else U e
  left_inv U := by
    funext e
    by_cases h : p e <;> simp [h]
  right_inv U := by
    funext e
    by_cases h : p e <;> simp [h]
  measurable_toFun := measurable_pi_iff.mpr fun e => by
    change Measurable (fun U : E → SU2 => if p e then (U e)⁻¹ else U e)
    by_cases h : p e
    · simp only [h, ↓reduceIte]
      exact continuous_inv.measurable.comp (measurable_pi_apply e)
    · simp only [h, ↓reduceIte]
      exact measurable_pi_apply e
  measurable_invFun := measurable_pi_iff.mpr fun e => by
    change Measurable (fun U : E → SU2 => if p e then (U e)⁻¹ else U e)
    by_cases h : p e
    · simp only [h, ↓reduceIte]
      exact continuous_inv.measurable.comp (measurable_pi_apply e)
    · simp only [h, ↓reduceIte]
      exact measurable_pi_apply e

lemma measurePreserving_piHaar_invOn {E : Type*} [Fintype E] (p : E → Prop) [DecidablePred p] :
    MeasurePreserving (piInvOnEquiv p) (piHaar E) (piHaar E) := by
  let φ : E → (SU2 ≃ᵐ SU2) := fun e => if p e then su2InvEquiv else MeasurableEquiv.refl SU2
  have hfun : (piInvOnEquiv p : (E → SU2) → (E → SU2)) = fun U e => φ e (U e) := by
    funext U e
    by_cases h : p e <;> simp [piInvOnEquiv, φ, h, su2InvEquiv]
  rw [hfun]
  refine measurePreserving_piHaar_pointwise φ fun e => ?_
  by_cases h : p e
  · simpa [φ, h] using measurePreserving_su2Haar_inv
  · simp only [φ, h, ↓reduceIte]
    exact MeasurePreserving.id su2Haar

def piPermEquiv {E : Type*} (σ : E ≃ E) : (E → SU2) ≃ᵐ (E → SU2) where
  toFun U e := U (σ e)
  invFun U e := U (σ.symm e)
  left_inv U := by funext e; simp
  right_inv U := by funext e; simp
  measurable_toFun := measurable_pi_iff.mpr fun e => measurable_pi_apply (σ e)
  measurable_invFun := measurable_pi_iff.mpr fun e => measurable_pi_apply (σ.symm e)

lemma measurePreserving_piHaar_perm {E : Type*} [Fintype E] (σ : E ≃ E) :
    MeasurePreserving (piPermEquiv σ) (piHaar E) (piHaar E) := by
  refine ⟨(piPermEquiv σ).measurable, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (piPermEquiv σ).measurable (MeasurableSet.univ_pi hs)]
  have hpre : (piPermEquiv σ) ⁻¹' Set.univ.pi s = Set.univ.pi (fun e => s (σ.symm e)) := by
    ext U
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, piPermEquiv,
      MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    constructor
    · intro h e; simpa using h (σ.symm e)
    · intro h e; simpa using h (σ e)
  rw [hpre, piHaar, Measure.pi_pi]
  exact σ.symm.prod_comp (fun e => su2Haar (s e))

end ProductHaar

section Lattice4D

def finSuccMod {n : ℕ} [NeZero n] (a : Fin n) : Fin n :=
  ⟨(a.val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩

def finPredMod {n : ℕ} [NeZero n] (a : Fin n) : Fin n :=
  ⟨(a.val + n - 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩

lemma finSuccMod_finPredMod {n : ℕ} [NeZero n] (a : Fin n) : finSuccMod (finPredMod a) = a := by
  apply Fin.ext
  have hn := NeZero.pos n
  have ha := a.isLt
  simp only [finSuccMod, finPredMod]
  by_cases h0 : a.val = 0
  · simp [h0, Nat.sub_add_cancel hn]
  · have h1 : a.val + n - 1 = (a.val - 1) + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : a.val - 1 < n)]
    have h2 : a.val - 1 + 1 = a.val := by omega
    rw [h2, Nat.mod_eq_of_lt ha]

lemma finPredMod_finSuccMod {n : ℕ} [NeZero n] (a : Fin n) : finPredMod (finSuccMod a) = a := by
  apply Fin.ext
  have hn := NeZero.pos n
  have ha := a.isLt
  simp only [finSuccMod, finPredMod]
  by_cases hlast : a.val + 1 = n
  · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : a.val + 1 < n)]
    have h1 : a.val + 1 + n - 1 = a.val + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

lemma finSuccMod_ne_self {n : ℕ} (hn : 2 ≤ n) [NeZero n] (a : Fin n) : finSuccMod a ≠ a := by
  intro h
  have hv := congrArg Fin.val h
  simp only [finSuccMod] at hv
  have ha := a.isLt
  by_cases hlast : a.val + 1 = n
  · rw [hlast, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega : a.val + 1 < n)] at hv; omega

abbrev Site4 (L T : ℕ) : Type := Fin L × Fin L × Fin L × Fin T

abbrev Link4 (L T : ℕ) : Type := Site4 L T × Fin 4

abbrev Config4 (L T : ℕ) : Type := Link4 L T → SU2

def stepSite4 {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T) (μ : Fin 4) : Site4 L T :=
  match μ with
  | 0 => (finSuccMod x.1, x.2.1, x.2.2.1, x.2.2.2)
  | 1 => (x.1, finSuccMod x.2.1, x.2.2.1, x.2.2.2)
  | 2 => (x.1, x.2.1, finSuccMod x.2.2.1, x.2.2.2)
  | 3 => (x.1, x.2.1, x.2.2.1, finSuccMod x.2.2.2)

def backSite4 {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T) (μ : Fin 4) : Site4 L T :=
  match μ with
  | 0 => (finPredMod x.1, x.2.1, x.2.2.1, x.2.2.2)
  | 1 => (x.1, finPredMod x.2.1, x.2.2.1, x.2.2.2)
  | 2 => (x.1, x.2.1, finPredMod x.2.2.1, x.2.2.2)
  | 3 => (x.1, x.2.1, x.2.2.1, finPredMod x.2.2.2)

lemma stepSite4_comm {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T) (μ ν : Fin 4) :
    stepSite4 (stepSite4 x μ) ν = stepSite4 (stepSite4 x ν) μ := by
  fin_cases μ <;> fin_cases ν <;> rfl

lemma stepSite4_backSite4 {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T) (μ : Fin 4) :
    stepSite4 (backSite4 x μ) μ = x := by
  rcases x with ⟨x0, x1, x2, x3⟩
  fin_cases μ <;> simp [stepSite4, backSite4, finSuccMod_finPredMod]

lemma backSite4_stepSite4 {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T) (μ : Fin 4) :
    backSite4 (stepSite4 x μ) μ = x := by
  rcases x with ⟨x0, x1, x2, x3⟩
  fin_cases μ <;> simp [stepSite4, backSite4, finPredMod_finSuccMod]

lemma stepSite4_ne_self {L T : ℕ} (hL : 2 ≤ L) (hT : 2 ≤ T) [NeZero L] [NeZero T]
    (x : Site4 L T) (μ : Fin 4) : stepSite4 x μ ≠ x := by
  rcases x with ⟨x0, x1, x2, x3⟩
  fin_cases μ <;> simp [stepSite4, finSuccMod_ne_self hL, finSuccMod_ne_self hT]

def gaugeTransform4 {L T : ℕ} [NeZero L] [NeZero T]
    (g : Site4 L T → SU2) (U : Config4 L T) : Config4 L T :=
  fun e => g e.1 * U e * (g (stepSite4 e.1 e.2))⁻¹

def plaquetteHol4 {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) (μ ν : Fin 4) : SU2 :=
  U (x, μ) * U (stepSite4 x μ, ν) * (U (stepSite4 x ν, μ))⁻¹ * (U (x, ν))⁻¹

theorem plaquetteHol4_gaugeTransform {L T : ℕ} [NeZero L] [NeZero T]
    (g : Site4 L T → SU2) (U : Config4 L T) (x : Site4 L T) (μ ν : Fin 4) :
    plaquetteHol4 (gaugeTransform4 g U) x μ ν =
      g x * plaquetteHol4 U x μ ν * (g x)⁻¹ := by
  simp only [plaquetteHol4, gaugeTransform4, stepSite4_comm x ν μ]
  group

def plaqPairs4 : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 < p.2)

def wilsonAction4 {L T : ℕ} [NeZero L] [NeZero T] (β : ℝ) (U : Config4 L T) : ℝ :=
  β * ∑ x : Site4 L T, ∑ p ∈ plaqPairs4, SU2.normTrace (plaquetteHol4 U x p.1 p.2)

theorem wilsonAction4_gauge_invariant {L T : ℕ} [NeZero L] [NeZero T]
    (β : ℝ) (g : Site4 L T → SU2) (U : Config4 L T) :
    wilsonAction4 β (gaugeTransform4 g U) = wilsonAction4 β U := by
  unfold wilsonAction4
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => ?_
  rw [plaquetteHol4_gaugeTransform, SU2.normTrace_conj]

lemma continuous_plaquetteHol4 {L T : ℕ} [NeZero L] [NeZero T]
    (x : Site4 L T) (μ ν : Fin 4) :
    Continuous (fun U : Config4 L T => plaquetteHol4 U x μ ν) := by
  unfold plaquetteHol4
  exact (((continuous_apply (x, μ)).mul (continuous_apply (stepSite4 x μ, ν))).mul
    (continuous_apply (stepSite4 x ν, μ)).inv).mul (continuous_apply (x, ν)).inv

lemma continuous_wilsonAction4 {L T : ℕ} [NeZero L] [NeZero T] (β : ℝ) :
    Continuous (wilsonAction4 (L := L) (T := T) β) := by
  unfold wilsonAction4
  refine continuous_const.mul (continuous_finsetSum _ fun x _ => ?_)
  refine continuous_finsetSum _ fun p _ => ?_
  exact SU2.continuous_normTrace.comp (continuous_plaquetteHol4 x p.1 p.2)

def stepDir4 {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T) (d : Fin 4 × Bool) : Site4 L T :=
  if d.2 then stepSite4 x d.1 else backSite4 x d.1

def stepHol4 {L T : ℕ} [NeZero L] [NeZero T] (U : Config4 L T) (x : Site4 L T)
    (d : Fin 4 × Bool) : SU2 :=
  if d.2 then U (x, d.1) else (U (backSite4 x d.1, d.1))⁻¹

lemma stepHol4_gaugeTransform {L T : ℕ} [NeZero L] [NeZero T]
    (g : Site4 L T → SU2) (U : Config4 L T) (x : Site4 L T) (d : Fin 4 × Bool) :
    stepHol4 (gaugeTransform4 g U) x d = g x * stepHol4 U x d * (g (stepDir4 x d))⁻¹ := by
  rcases d with ⟨μ, b⟩
  cases b
  · simp only [stepHol4, stepDir4, Bool.false_eq_true, ↓reduceIte, gaugeTransform4,
      stepSite4_backSite4]
    group
  · simp only [stepHol4, stepDir4, ↓reduceIte, gaugeTransform4]

def pathEnd4 {L T : ℕ} [NeZero L] [NeZero T] : Site4 L T → List (Fin 4 × Bool) → Site4 L T
  | x, [] => x
  | x, d :: ds => pathEnd4 (stepDir4 x d) ds

def wilsonLoopHol4 {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) : Site4 L T → List (Fin 4 × Bool) → SU2
  | _, [] => 1
  | x, d :: ds => stepHol4 U x d * wilsonLoopHol4 U (stepDir4 x d) ds

lemma wilsonLoopHol4_gaugeTransform {L T : ℕ} [NeZero L] [NeZero T]
    (g : Site4 L T → SU2) (U : Config4 L T) :
    ∀ (x : Site4 L T) (ds : List (Fin 4 × Bool)),
      wilsonLoopHol4 (gaugeTransform4 g U) x ds =
        g x * wilsonLoopHol4 U x ds * (g (pathEnd4 x ds))⁻¹
  | x, [] => by simp [wilsonLoopHol4, pathEnd4]
  | x, d :: ds => by
    simp only [wilsonLoopHol4, pathEnd4, stepHol4_gaugeTransform,
      wilsonLoopHol4_gaugeTransform g U (stepDir4 x d) ds]
    group

def wilsonLoop4 {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) (ds : List (Fin 4 × Bool)) : ℝ :=
  SU2.normTrace (wilsonLoopHol4 U x ds)

theorem wilsonLoop4_gauge_invariant {L T : ℕ} [NeZero L] [NeZero T]
    (g : Site4 L T → SU2) (U : Config4 L T) (x : Site4 L T) (ds : List (Fin 4 × Bool))
    (hclosed : pathEnd4 x ds = x) :
    wilsonLoop4 (gaugeTransform4 g U) x ds = wilsonLoop4 U x ds := by
  unfold wilsonLoop4
  rw [wilsonLoopHol4_gaugeTransform, hclosed, SU2.normTrace_conj]

def configHaar4 (L T : ℕ) : Measure (Config4 L T) :=
  piHaar (Link4 L T)

instance configHaar4_isProbabilityMeasure (L T : ℕ) :
    IsProbabilityMeasure (configHaar4 L T) :=
  piHaar_isProbabilityMeasure (Link4 L T)

def wilsonWeight4 {L T : ℕ} [NeZero L] [NeZero T] (β : ℝ) (U : Config4 L T) : ℝ :=
  Real.exp (wilsonAction4 β U)

def wilsonPartition4 (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ) : ℝ :=
  ∫ U, wilsonWeight4 β U ∂configHaar4 L T

def wilsonExpect4 (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ) (F : Config4 L T → ℝ) : ℝ :=
  (wilsonPartition4 L T β)⁻¹ * ∫ U, F U * wilsonWeight4 β U ∂configHaar4 L T

lemma wilsonAction4_abs_le {L T : ℕ} [NeZero L] [NeZero T] (β : ℝ) (U : Config4 L T) :
    |wilsonAction4 β U| ≤ |β| * ((Fintype.card (Site4 L T) * plaqPairs4.card : ℕ) : ℝ) := by
  unfold wilsonAction4
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
  calc
    |∑ x : Site4 L T, ∑ p ∈ plaqPairs4, SU2.normTrace (plaquetteHol4 U x p.1 p.2)|
        ≤ ∑ x : Site4 L T, |∑ p ∈ plaqPairs4, SU2.normTrace (plaquetteHol4 U x p.1 p.2)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : Site4 L T, ∑ _p ∈ plaqPairs4, (1 : ℝ) := by
          refine Finset.sum_le_sum fun x _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
          exact Finset.sum_le_sum fun p _ => SU2.abs_normTrace_le_one _
    _ = ((Fintype.card (Site4 L T) * plaqPairs4.card : ℕ) : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]

theorem wilsonPartition4_pos (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ) :
    0 < wilsonPartition4 L T β := by
  unfold wilsonPartition4 wilsonWeight4
  set M : ℝ := |β| * ((Fintype.card (Site4 L T) * plaqPairs4.card : ℕ) : ℝ)
  have hlow : ∀ U : Config4 L T, Real.exp (-M) ≤ Real.exp (wilsonAction4 β U) := fun U =>
    Real.exp_le_exp.mpr (neg_le_of_abs_le (wilsonAction4_abs_le β U))
  have hint : Integrable (fun U : Config4 L T => Real.exp (wilsonAction4 β U)) (configHaar4 L T) :=
    (Real.continuous_exp.comp (continuous_wilsonAction4 β)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmono : ∫ _U : Config4 L T, Real.exp (-M) ∂configHaar4 L T ≤
      ∫ U : Config4 L T, Real.exp (wilsonAction4 β U) ∂configHaar4 L T :=
    integral_mono (integrable_const _) hint hlow
  have hconst : ∫ _U : Config4 L T, Real.exp (-M) ∂configHaar4 L T = Real.exp (-M) := by
    simp
  linarith [Real.exp_pos (-M)]

lemma integral_configHaar4_plaquette_zero {L T : ℕ} (hL : 2 ≤ L) (hT : 2 ≤ T)
    [NeZero L] [NeZero T] (x : Site4 L T) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    ∫ U : Config4 L T, SU2.normTrace (plaquetteHol4 U x μ ν) ∂configHaar4 L T = 0 := by
  let a : Link4 L T → SU2 := fun e => if e = (x, μ) then SU2.negOne else 1
  let e_eq : Config4 L T ≃ᵐ Config4 L T := piMulEquiv a (fun _ => 1)
  have hmp : MeasurePreserving e_eq (configHaar4 L T) (configHaar4 L T) :=
    measurePreserving_piHaar_mul a (fun _ => 1)
  have hstep_ne : stepSite4 x ν ≠ x := stepSite4_ne_self hL hT x ν
  have hflip : ∀ U : Config4 L T,
      plaquetteHol4 (e_eq U) x μ ν = SU2.negOne * plaquetteHol4 U x μ ν := by
    intro U
    have h1 : e_eq U (x, μ) = SU2.negOne * U (x, μ) := by simp [e_eq, piMulEquiv, a]
    have h2 : e_eq U (stepSite4 x μ, ν) = U (stepSite4 x μ, ν) := by
      have hne : (stepSite4 x μ, ν) ≠ (x, μ) := fun h => hμν (Prod.mk.inj h).2.symm
      simp [e_eq, piMulEquiv, a, hne]
    have h3 : e_eq U (stepSite4 x ν, μ) = U (stepSite4 x ν, μ) := by
      have hne : (stepSite4 x ν, μ) ≠ (x, μ) := fun h => hstep_ne (Prod.mk.inj h).1
      simp [e_eq, piMulEquiv, a, hne]
    have h4 : e_eq U (x, ν) = U (x, ν) := by
      have hne : (x, ν) ≠ (x, μ) := fun h => hμν (Prod.mk.inj h).2.symm
      simp [e_eq, piMulEquiv, a, hne]
    simp only [plaquetteHol4, h1, h2, h3, h4, mul_assoc]
  have h1 := hmp.integral_comp' (fun U => SU2.normTrace (plaquetteHol4 U x μ ν))
  have h2 : ∫ U : Config4 L T, SU2.normTrace (plaquetteHol4 (e_eq U) x μ ν) ∂configHaar4 L T =
      -∫ U : Config4 L T, SU2.normTrace (plaquetteHol4 U x μ ν) ∂configHaar4 L T := by
    simp_rw [hflip, SU2.normTrace_negOne_mul]
    exact integral_neg _
  linarith

lemma integral_configHaar4_wilsonAction4 {L T : ℕ} (hL : 2 ≤ L) (hT : 2 ≤ T)
    [NeZero L] [NeZero T] (β : ℝ) :
    ∫ U : Config4 L T, wilsonAction4 β U ∂configHaar4 L T = 0 := by
  unfold wilsonAction4
  rw [integral_const_mul]
  have hint : ∀ x : Site4 L T, ∀ p ∈ plaqPairs4,
      Integrable (fun U : Config4 L T => SU2.normTrace (plaquetteHol4 U x p.1 p.2))
        (configHaar4 L T) := fun x p _ =>
    (SU2.continuous_normTrace.comp (continuous_plaquetteHol4 x p.1 p.2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ fun x _ =>
    integrable_finsetSum _ fun p hp => hint x p hp]
  have hzero : ∀ x : Site4 L T,
      ∫ U : Config4 L T, (∑ p ∈ plaqPairs4, SU2.normTrace (plaquetteHol4 U x p.1 p.2))
        ∂configHaar4 L T = 0 := by
    intro x
    rw [integral_finsetSum _ fun p hp => hint x p hp]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    exact integral_configHaar4_plaquette_zero hL hT x (ne_of_lt hlt)
  simp [hzero]

theorem one_le_wilsonPartition4 {L T : ℕ} (hL : 2 ≤ L) (hT : 2 ≤ T)
    [NeZero L] [NeZero T] (β : ℝ) :
    1 ≤ wilsonPartition4 L T β := by
  unfold wilsonPartition4 wilsonWeight4
  have hintS : Integrable (wilsonAction4 (L := L) (T := T) β) (configHaar4 L T) :=
    (continuous_wilsonAction4 β).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hintW : Integrable (fun U : Config4 L T => Real.exp (wilsonAction4 β U)) (configHaar4 L T) :=
    (Real.continuous_exp.comp (continuous_wilsonAction4 β)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmono : ∫ U : Config4 L T, (wilsonAction4 β U + 1) ∂configHaar4 L T ≤
      ∫ U : Config4 L T, Real.exp (wilsonAction4 β U) ∂configHaar4 L T :=
    integral_mono (hintS.add (integrable_const _)) hintW fun U => Real.add_one_le_exp _
  rw [integral_add hintS (integrable_const _), integral_configHaar4_wilsonAction4 hL hT β] at hmono
  simpa using hmono

def gaugeTransform4Equiv {L T : ℕ} [NeZero L] [NeZero T] (g : Site4 L T → SU2) :
    Config4 L T ≃ᵐ Config4 L T :=
  piMulEquiv (fun e => g e.1) (fun e => (g (stepSite4 e.1 e.2))⁻¹)

lemma measurePreserving_gaugeTransform4 {L T : ℕ} [NeZero L] [NeZero T] (g : Site4 L T → SU2) :
    MeasurePreserving (gaugeTransform4Equiv g) (configHaar4 L T) (configHaar4 L T) :=
  measurePreserving_piHaar_mul _ _

theorem wilsonExpect4_gauge_invariant (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ)
    (g : Site4 L T → SU2) (F : Config4 L T → ℝ) :
    wilsonExpect4 L T β (fun U => F (gaugeTransform4 g U)) = wilsonExpect4 L T β F := by
  unfold wilsonExpect4 wilsonWeight4
  congr 1
  have h1 := (measurePreserving_gaugeTransform4 g).integral_comp'
    (fun U => F U * Real.exp (wilsonAction4 β U))
  have hfun : (fun U : Config4 L T =>
        F (gaugeTransform4Equiv g U) * Real.exp (wilsonAction4 β (gaugeTransform4Equiv g U))) =
      fun U => F (gaugeTransform4 g U) * Real.exp (wilsonAction4 β U) := by
    funext U
    have hg : gaugeTransform4Equiv g U = gaugeTransform4 g U := rfl
    rw [hg, wilsonAction4_gauge_invariant]
  rw [← hfun]
  exact h1

def polyakovHol4 {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x₀ : Fin L × Fin L × Fin L) : SU2 :=
  (List.finRange T).foldl (fun acc t => acc * U ((x₀.1, x₀.2.1, x₀.2.2, t), 3)) 1

def polyakovLoop4 {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x₀ : Fin L × Fin L × Fin L) : ℝ :=
  SU2.normTrace (polyakovHol4 U x₀)

private lemma foldl_mul_left_assoc {α : Type*} (f : α → SU2) (a : SU2) (l : List α) :
    l.foldl (fun acc t => acc * f t) a = a * l.foldl (fun acc t => acc * f t) 1 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, one_mul]
    rw [ih (a * f x), ih (f x), mul_assoc]

private lemma finRange_eq_cons_tail (n : ℕ) [NeZero n] :
    List.finRange n = (0 : Fin n) :: (List.finRange n).tail ∧
      ∀ t ∈ (List.finRange n).tail, t ≠ (0 : Fin n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  refine ⟨by simp [List.finRange_succ], ?_⟩
  intro t ht
  rw [List.finRange_succ, List.tail_cons, List.mem_map] at ht
  rcases ht with ⟨s, _, rfl⟩
  exact Fin.succ_ne_zero s

theorem wilson4D_polyakov_zero (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ)
    (x₀ : Fin L × Fin L × Fin L) :
    wilsonExpect4 L T β (fun U => polyakovLoop4 U x₀) = 0 := by
  let a : Link4 L T → SU2 := fun e => if e.2 = 3 ∧ e.1.2.2.2 = 0 then SU2.negOne else 1
  let cflip : Config4 L T ≃ᵐ Config4 L T := piMulEquiv a (fun _ => 1)
  have hmp : MeasurePreserving cflip (configHaar4 L T) (configHaar4 L T) :=
    measurePreserving_piHaar_mul a (fun _ => 1)
  have hplaq : ∀ U x (p : Fin 4 × Fin 4), p ∈ plaqPairs4 →
      plaquetteHol4 (cflip U) x p.1 p.2 = plaquetteHol4 U x p.1 p.2 := by
    intro U x ⟨μ, ν⟩ hp
    have hlt : μ < ν := (Finset.mem_filter.mp hp).2
    have hμ3 : μ ≠ 3 := by intro h; subst h; exact absurd hlt (not_lt_of_ge (Fin.le_last ν))
    have h1 : cflip U (x, μ) = U (x, μ) := by simp [cflip, piMulEquiv, a, hμ3]
    have h3 : cflip U (stepSite4 x ν, μ) = U (stepSite4 x ν, μ) := by
      simp [cflip, piMulEquiv, a, hμ3]
    by_cases hν3 : ν = 3
    · subst hν3
      have htime : (stepSite4 x μ).2.2.2 = x.2.2.2 := by
        fin_cases μ <;> first | rfl | exact absurd rfl hμ3
      by_cases ht0 : x.2.2.2 = 0
      · have h2 : cflip U (stepSite4 x μ, 3) = SU2.negOne * U (stepSite4 x μ, 3) := by
          simp [cflip, piMulEquiv, a, htime, ht0]
        have h4 : cflip U (x, 3) = SU2.negOne * U (x, 3) := by
          simp [cflip, piMulEquiv, a, ht0]
        simp only [plaquetteHol4, h1, h2, h3, h4, mul_inv_rev, SU2.negOne_inv]
        calc
          U (x, μ) * (SU2.negOne * U (stepSite4 x μ, 3)) * (U (stepSite4 x 3, μ))⁻¹ *
              ((U (x, 3))⁻¹ * SU2.negOne)
              = SU2.negOne * (U (x, μ) * U (stepSite4 x μ, 3) * (U (stepSite4 x 3, μ))⁻¹ *
                  (U (x, 3))⁻¹) * SU2.negOne := by
                rw [← mul_assoc (U (x, μ)), ← SU2.negOne_mul_comm (U (x, μ))]
                group
          _ = SU2.negOne * SU2.negOne *
                (U (x, μ) * U (stepSite4 x μ, 3) * (U (stepSite4 x 3, μ))⁻¹ * (U (x, 3))⁻¹) := by
                rw [mul_assoc, ← SU2.negOne_mul_comm, ← mul_assoc]
          _ = U (x, μ) * U (stepSite4 x μ, 3) * (U (stepSite4 x 3, μ))⁻¹ * (U (x, 3))⁻¹ := by
                rw [SU2.negOne_mul_negOne, one_mul]
      · have h2 : cflip U (stepSite4 x μ, 3) = U (stepSite4 x μ, 3) := by
          simp [cflip, piMulEquiv, a, htime, ht0]
        have h4 : cflip U (x, 3) = U (x, 3) := by simp [cflip, piMulEquiv, a, ht0]
        simp [plaquetteHol4, h1, h2, h3, h4]
    · have h2 : cflip U (stepSite4 x μ, ν) = U (stepSite4 x μ, ν) := by
        simp [cflip, piMulEquiv, a, hν3]
      have h4 : cflip U (x, ν) = U (x, ν) := by simp [cflip, piMulEquiv, a, hν3]
      simp [plaquetteHol4, h1, h2, h3, h4]
  have hact : ∀ U, wilsonAction4 β (cflip U) = wilsonAction4 β U := fun U => by
    unfold wilsonAction4
    congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p hp => ?_
    rw [hplaq U x p hp]
  have hpoly : ∀ U, polyakovLoop4 (cflip U) x₀ = -polyakovLoop4 U x₀ := by
    intro U
    unfold polyakovLoop4 polyakovHol4
    obtain ⟨hfin, htail_pos⟩ := finRange_eq_cons_tail T
    rw [hfin, List.foldl_cons, List.foldl_cons, one_mul, one_mul]
    have h0 : cflip U ((x₀.1, x₀.2.1, x₀.2.2, (0 : Fin T)), 3) =
        SU2.negOne * U ((x₀.1, x₀.2.1, x₀.2.2, (0 : Fin T)), 3) := by
      simp [cflip, piMulEquiv, a]
    have htail_eq :
        (List.finRange T).tail.foldl
          (fun acc t => acc * cflip U ((x₀.1, x₀.2.1, x₀.2.2, t), 3)) 1 =
        (List.finRange T).tail.foldl
          (fun acc t => acc * U ((x₀.1, x₀.2.1, x₀.2.2, t), 3)) 1 := by
      suffices ∀ (l : List (Fin T)), (∀ t ∈ l, t ≠ (0 : Fin T)) → ∀ b : SU2,
          l.foldl (fun acc t => acc * cflip U ((x₀.1, x₀.2.1, x₀.2.2, t), 3)) b =
          l.foldl (fun acc t => acc * U ((x₀.1, x₀.2.1, x₀.2.2, t), 3)) b from
        this _ htail_pos 1
      intro l hl
      induction l with
      | nil => intro b; rfl
      | cons t ts ih =>
        intro b
        have ht0 : t ≠ (0 : Fin T) := hl t (List.mem_cons_self ..)
        have hstep : cflip U ((x₀.1, x₀.2.1, x₀.2.2, t), 3) = U ((x₀.1, x₀.2.1, x₀.2.2, t), 3) := by
          simp [cflip, piMulEquiv, a, ht0]
        simp only [List.foldl_cons, hstep]
        exact ih (fun s hs => hl s (List.mem_cons_of_mem t hs)) _
    rw [h0, foldl_mul_left_assoc, htail_eq, mul_assoc, ← foldl_mul_left_assoc,
      SU2.normTrace_negOne_mul]
  have hint_eq := hmp.integral_comp' (fun U => polyakovLoop4 U x₀ * wilsonWeight4 β U)
  have hneg : ∫ U, polyakovLoop4 (cflip U) x₀ * wilsonWeight4 β (cflip U) ∂configHaar4 L T =
      -∫ U, polyakovLoop4 U x₀ * wilsonWeight4 β U ∂configHaar4 L T := by
    have hfun : (fun U => polyakovLoop4 (cflip U) x₀ * wilsonWeight4 β (cflip U)) =
        fun U => -(polyakovLoop4 U x₀ * wilsonWeight4 β U) := by
      funext U
      simp [wilsonWeight4, hact U, hpoly U]
    rw [hfun, integral_neg]
  have hzero : ∫ U, polyakovLoop4 U x₀ * wilsonWeight4 β U ∂configHaar4 L T = 0 := by linarith
  unfold wilsonExpect4
  rw [hzero, mul_zero]

end Lattice4D

section ReflectionPositivity

def piSplitEquiv {E : Type*} (p : E → Prop) [DecidablePred p] :
    (E → SU2) ≃ᵐ ({ e // p e } → SU2) × ({ e // ¬p e } → SU2) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ : E => SU2) p

lemma measurePreserving_piSplitEquiv {E : Type*} [Fintype E] (p : E → Prop) [DecidablePred p] :
    MeasurePreserving (piSplitEquiv p) (piHaar E)
      ((piHaar { e // p e }).prod (piHaar { e // ¬p e })) :=
  measurePreserving_piEquivPiSubtypeProd (fun _ : E => su2Haar) p

def piTriangularEquiv {E : Type*} (p : E → Prop) [DecidablePred p]
    (a b : (E → SU2) → (E → SU2))
    (ha_meas : ∀ e, Measurable (fun U => a U e))
    (hb_meas : ∀ e, Measurable (fun U => b U e))
    (ha_dep : ∀ U V, (∀ e, ¬p e → U e = V e) → a U = a V)
    (hb_dep : ∀ U V, (∀ e, ¬p e → U e = V e) → b U = b V) :
    (E → SU2) ≃ᵐ (E → SU2) where
  toFun U e := if p e then a U e * U e * b U e else U e
  invFun U e := if p e then (a U e)⁻¹ * U e * (b U e)⁻¹ else U e
  left_inv U := by
    have heq : ∀ e, ¬p e → (if p e then a U e * U e * b U e else U e) = U e :=
      fun e h => by simp [h]
    have ha' := ha_dep _ U heq
    have hb' := hb_dep _ U heq
    funext e
    by_cases h : p e
    · simp only [h, ↓reduceIte, ha', hb']
      group
    · simp [h]
  right_inv U := by
    have heq : ∀ e, ¬p e → (if p e then (a U e)⁻¹ * U e * (b U e)⁻¹ else U e) = U e :=
      fun e h => by simp [h]
    have ha' := ha_dep _ U heq
    have hb' := hb_dep _ U heq
    funext e
    by_cases h : p e
    · simp only [h, ↓reduceIte, ha', hb']
      group
    · simp [h]
  measurable_toFun := measurable_pi_iff.mpr fun e => by
    change Measurable (fun U : E → SU2 => if p e then a U e * U e * b U e else U e)
    by_cases h : p e
    · simp only [h, ↓reduceIte]
      exact ((ha_meas e).mul (measurable_pi_apply e)).mul (hb_meas e)
    · simp only [h, ↓reduceIte]
      exact measurable_pi_apply e
  measurable_invFun := measurable_pi_iff.mpr fun e => by
    change Measurable (fun U : E → SU2 => if p e then (a U e)⁻¹ * U e * (b U e)⁻¹ else U e)
    by_cases h : p e
    · simp only [h, ↓reduceIte]
      exact ((continuous_inv.measurable.comp (ha_meas e)).mul (measurable_pi_apply e)).mul
        (continuous_inv.measurable.comp (hb_meas e))
    · simp only [h, ↓reduceIte]
      exact measurable_pi_apply e

lemma measurePreserving_piTriangularEquiv {E : Type*} [Fintype E]
    (p : E → Prop) [DecidablePred p]
    (a b : (E → SU2) → (E → SU2))
    (ha_meas : ∀ e, Measurable (fun U => a U e))
    (hb_meas : ∀ e, Measurable (fun U => b U e))
    (ha_dep : ∀ U V, (∀ e, ¬p e → U e = V e) → a U = a V)
    (hb_dep : ∀ U V, (∀ e, ¬p e → U e = V e) → b U = b V) :
    MeasurePreserving (piTriangularEquiv p a b ha_meas hb_meas ha_dep hb_dep)
      (piHaar E) (piHaar E) := by
  let Φ := piTriangularEquiv p a b ha_meas hb_meas ha_dep hb_dep
  let S := piSplitEquiv p
  let μP : Measure ({ e // p e } → SU2) := piHaar { e // p e }
  let μQ : Measure ({ e // ¬p e } → SU2) := piHaar { e // ¬p e }
  have hS : MeasurePreserving S (piHaar E) (μP.prod μQ) := measurePreserving_piSplitEquiv p
  let Ψ : (({ e // p e } → SU2) × ({ e // ¬p e } → SU2)) →
      (({ e // p e } → SU2) × ({ e // ¬p e } → SU2)) :=
    fun xy => S (Φ (S.symm xy))
  have hΨ_meas : Measurable Ψ := S.measurable.comp (Φ.measurable.comp S.symm.measurable)
  have hΨ_eq : ∀ (x : { e // p e } → SU2) (y : { e // ¬p e } → SU2),
      Ψ (x, y) =
        (piMulEquiv
          (fun e : { e // p e } => a (S.symm (fun _ => 1, y)) e.1)
          (fun e : { e // p e } => b (S.symm (fun _ => 1, y)) e.1) x, y) := by
    intro x y
    have hagree : ∀ e, ¬p e → S.symm (x, y) e = S.symm (fun _ => 1, y) e := by
      intro e he
      simp [S, piSplitEquiv, he]
    have ha' := ha_dep _ _ hagree
    have hb' := hb_dep _ _ hagree
    apply Prod.ext
    · funext e
      change (if p e.1 then a (S.symm (x, y)) e.1 * S.symm (x, y) e.1 * b (S.symm (x, y)) e.1
        else S.symm (x, y) e.1) =
        a (S.symm (fun _ => 1, y)) e.1 * x e * b (S.symm (fun _ => 1, y)) e.1
      have hSx : S.symm (x, y) e.1 = x e := by
        simp [S, piSplitEquiv, e.2]
      simp only [e.2, ↓reduceIte, ha', hb', hSx]
    · funext e
      have hne : ¬p e.1 := e.2
      change (if p e.1 then a (S.symm (x, y)) e.1 * S.symm (x, y) e.1 * b (S.symm (x, y)) e.1
        else S.symm (x, y) e.1) = y e
      simp [hne, S, piSplitEquiv]
  have hΨ_mp : MeasurePreserving Ψ (μP.prod μQ) (μP.prod μQ) := by
    refine ⟨hΨ_meas, ?_⟩
    ext A hA
    rw [Measure.map_apply hΨ_meas hA, Measure.prod_apply_symm (hΨ_meas hA),
      Measure.prod_apply_symm hA]
    refine lintegral_congr fun y => ?_
    let m := piMulEquiv
      (fun e : { e // p e } => a (S.symm (fun _ => 1, y)) e.1)
      (fun e : { e // p e } => b (S.symm (fun _ => 1, y)) e.1)
    have hslice : (fun x => (x, y)) ⁻¹' (Ψ ⁻¹' A) = m ⁻¹' ((fun x => (x, y)) ⁻¹' A) := by
      ext x
      simp only [Set.mem_preimage, hΨ_eq, m]
    rw [hslice]
    have hAy : MeasurableSet ((fun x => (x, y)) ⁻¹' A) := measurable_prodMk_right hA
    exact (measurePreserving_piHaar_mul _ _).measure_preimage hAy.nullMeasurableSet
  have hcomp : (Φ : (E → SU2) → (E → SU2)) = S.symm ∘ Ψ ∘ S := by
    funext U
    simp [Ψ]
  have hmp_comp : MeasurePreserving (S.symm ∘ Ψ ∘ S) (piHaar E) (piHaar E) :=
    (hS.symm.comp hΨ_mp).comp hS
  rwa [← hcomp] at hmp_comp

theorem integral_piHaar_reflection_nonneg {E : Type*} [Fintype E]
    (isPos isNeg : E → Prop) [DecidablePred isPos] [DecidablePred isNeg]
    (hdisj : ∀ e, ¬(isPos e ∧ isNeg e))
    (σ : { e // isPos e } ≃ { e // isNeg e })
    (ψ : { e // isPos e } → (SU2 ≃ᵐ SU2))
    (hψ : ∀ e, MeasurePreserving (ψ e) su2Haar su2Haar)
    (θ : (E → SU2) → (E → SU2))
    (hθ_bdry : ∀ U e, ¬isPos e → ¬isNeg e → θ U e = U e)
    (hθ_pos : ∀ U (e : { e // isPos e }), θ U e.1 = ψ e (U (σ e).1))
    (_hθ_neg : ∀ U (e : { e // isPos e }), θ U (σ e).1 = (ψ e).symm (U e.1))
    {G : (E → SU2) → ℝ} (hG_meas : Measurable G)
    (hG_bd : ∃ M : ℝ, ∀ U, |G U| ≤ M)
    (hG_dep : ∀ U V, (∀ e, ¬isNeg e → U e = V e) → G U = G V) :
    0 ≤ ∫ U, G U * G (θ U) ∂piHaar E := by
  classical
  let isBdry : E → Prop := fun e => ¬isPos e ∧ ¬isNeg e
  let _decBdry : DecidablePred isBdry := fun e => inferInstanceAs (Decidable (¬isPos e ∧ ¬isNeg e))
  let B := { e // isBdry e }
  let P := { e // isPos e }
  let N := { e // isNeg e }
  let tri : (E → SU2) ≃ᵐ (B → SU2) × ((P → SU2) × (P → SU2)) :=
    { toFun := fun U =>
        (fun e => U e.1, (fun e => U e.1, fun e => ψ e (U (σ e).1)))
      invFun := fun t e =>
        if hpos : isPos e then t.2.1 ⟨e, hpos⟩
        else if hneg : isNeg e then (ψ (σ.symm ⟨e, hneg⟩)).symm (t.2.2 (σ.symm ⟨e, hneg⟩))
        else t.1 ⟨e, ⟨hpos, hneg⟩⟩
      left_inv := fun U => by
        funext e
        by_cases hpos : isPos e
        · simp [hpos]
        · by_cases hneg : isNeg e
          · simp [hpos, hneg]
          · simp [hpos, hneg]
      right_inv := fun ⟨u0, u1, u2⟩ => by
        ext e
        · have h1 : ¬isPos e.1 := e.2.1
          have h2 : ¬isNeg e.1 := e.2.2
          simp [h1, h2]
        · simp [e.2]
        · have hneg : isNeg (σ e).1 := (σ e).2
          have hnpos : ¬isPos (σ e).1 := fun hp => hdisj (σ e).1 ⟨hp, hneg⟩
          simp [hnpos, hneg]
      measurable_toFun :=
        (measurable_pi_iff.mpr fun e => measurable_pi_apply e.1).prodMk
          ((measurable_pi_iff.mpr fun e => measurable_pi_apply e.1).prodMk
            (measurable_pi_iff.mpr fun e => (ψ e).measurable.comp (measurable_pi_apply (σ e).1)))
      measurable_invFun := measurable_pi_iff.mpr fun e => by
        change Measurable (fun t : (B → SU2) × ((P → SU2) × (P → SU2)) =>
          if hpos : isPos e then t.2.1 ⟨e, hpos⟩
          else if hneg : isNeg e then (ψ (σ.symm ⟨e, hneg⟩)).symm (t.2.2 (σ.symm ⟨e, hneg⟩))
          else t.1 ⟨e, ⟨hpos, hneg⟩⟩)
        by_cases hpos : isPos e
        · simp only [hpos, ↓reduceDIte]
          exact (measurable_pi_apply (⟨e, hpos⟩ : P)).comp (measurable_fst.comp measurable_snd)
        · by_cases hneg : isNeg e
          · simp only [hpos, hneg, ↓reduceDIte]
            exact (ψ (σ.symm ⟨e, hneg⟩)).symm.measurable.comp
              ((measurable_pi_apply (σ.symm ⟨e, hneg⟩)).comp (measurable_snd.comp measurable_snd))
          · simp only [hpos, hneg, ↓reduceDIte]
            exact (measurable_pi_apply (⟨e, ⟨hpos, hneg⟩⟩ : B)).comp measurable_fst }
  let μT : Measure ((B → SU2) × ((P → SU2) × (P → SU2))) :=
    (piHaar B).prod ((piHaar P).prod (piHaar P))
  have htri_symm_mp : MeasurePreserving tri.symm μT (piHaar E) := by
    refine ⟨tri.symm.measurable, ?_⟩
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply tri.symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : tri.symm ⁻¹' Set.univ.pi s =
        (Set.univ.pi fun e : B => s e.1) ×ˢ
          ((Set.univ.pi fun e : P => s e.1) ×ˢ
            (Set.univ.pi fun e : P => (ψ e).symm ⁻¹' s (σ e).1)) := by
      ext ⟨u0, u1, u2⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
      constructor
      · intro h
        refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
        · have he := h e.1
          have h1 : ¬isPos e.1 := e.2.1
          have h2 : ¬isNeg e.1 := e.2.2
          simpa [tri, h1, h2] using he
        · have he := h e.1
          simpa [tri, e.2] using he
        · have he := h (σ e).1
          have hneg : isNeg (σ e).1 := (σ e).2
          have hnpos : ¬isPos (σ e).1 := fun hp => hdisj (σ e).1 ⟨hp, hneg⟩
          simpa [tri, hnpos, hneg] using he
      · rintro ⟨h0, h1, h2⟩ e
        by_cases hpos : isPos e
        · simpa [tri, hpos] using h1 ⟨e, hpos⟩
        · by_cases hneg : isNeg e
          · have h' := h2 (σ.symm ⟨e, hneg⟩)
            simpa [tri, hpos, hneg] using h'
          · simpa [tri, hpos, hneg] using h0 ⟨e, ⟨hpos, hneg⟩⟩
    rw [hpre]
    dsimp only [μT, piHaar]
    rw [Measure.prod_prod, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi]
    have hψ_pre : ∀ e : P, su2Haar ((ψ e).symm ⁻¹' s (σ e).1) = su2Haar (s (σ e).1) := fun e =>
      (hψ e).symm.measure_preimage (hs (σ e).1).nullMeasurableSet
    simp_rw [hψ_pre]
    have hN : (∏ e : P, su2Haar (s (σ e).1)) = ∏ e : N, su2Haar (s e.1) :=
      σ.prod_comp (fun e : N => su2Haar (s e.1))
    rw [hN]
    have hpart1 : (∏ e : P, su2Haar (s e.1)) * (∏ e : N, su2Haar (s e.1)) =
        ∏ e ∈ Finset.univ.filter (fun e : E => isPos e ∨ isNeg e), su2Haar (s e) := by
      rw [← Finset.prod_subtype (Finset.univ.filter isPos) (fun _ => by simp) (fun e => su2Haar (s e)),
        ← Finset.prod_subtype (Finset.univ.filter isNeg) (fun _ => by simp) (fun e => su2Haar (s e))]
      have hdisjF : Disjoint (Finset.univ.filter isPos) (Finset.univ.filter isNeg) := by
        rw [Finset.disjoint_filter]
        intro e _ hp hn
        exact hdisj e ⟨hp, hn⟩
      rw [← Finset.prod_union hdisjF]
      congr 1
      ext e
      simp
    have hpart2 : (∏ e : B, su2Haar (s e.1)) *
        (∏ e ∈ Finset.univ.filter (fun e : E => isPos e ∨ isNeg e), su2Haar (s e)) =
        ∏ e : E, su2Haar (s e) := by
      rw [← Finset.prod_subtype (Finset.univ.filter isBdry) (fun _ => by simp) (fun e => su2Haar (s e))]
      have hdisjF : Disjoint (Finset.univ.filter isBdry)
          (Finset.univ.filter (fun e : E => isPos e ∨ isNeg e)) := by
        rw [Finset.disjoint_filter]
        intro e _ hb hpn
        rcases hpn with hp | hn
        · exact hb.1 hp
        · exact hb.2 hn
      rw [← Finset.prod_union hdisjF]
      have hunion : Finset.univ.filter isBdry ∪
          Finset.univ.filter (fun e : E => isPos e ∨ isNeg e) = Finset.univ := by
        ext e
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
          isBdry]
        tauto
      rw [hunion]
    rw [hpart1, hpart2]
  let g : (B → SU2) → (P → SU2) → ℝ := fun u0 u1 => G (tri.symm (u0, (u1, fun _ => 1)))
  have hg_eq1 : ∀ (u0 : B → SU2) (u1 u2 : P → SU2),
      G (tri.symm (u0, (u1, u2))) = g u0 u1 := by
    intro u0 u1 u2
    refine hG_dep _ _ fun e hneg => ?_
    by_cases hpos : isPos e
    · simp [tri, hpos]
    · simp [tri, hpos, hneg]
  have hg_eq2 : ∀ (u0 : B → SU2) (u1 u2 : P → SU2),
      G (θ (tri.symm (u0, (u1, u2)))) = g u0 u2 := by
    intro u0 u1 u2
    refine hG_dep _ _ fun e hneg => ?_
    by_cases hpos : isPos e
    · have h1 := hθ_pos (tri.symm (u0, (u1, u2))) ⟨e, hpos⟩
      have hnegσ : isNeg (σ ⟨e, hpos⟩).1 := (σ ⟨e, hpos⟩).2
      have hnposσ : ¬isPos (σ ⟨e, hpos⟩).1 := fun hp => hdisj _ ⟨hp, hnegσ⟩
      rw [h1]
      simp [tri, hpos, hnposσ, hnegσ]
    · rw [hθ_bdry _ e hpos hneg]
      simp [tri, hpos, hneg]
  have hcomp := htri_symm_mp.integral_comp' (fun U => G U * G (θ U))
  rw [← hcomp]
  have hfun : (fun t : (B → SU2) × ((P → SU2) × (P → SU2)) =>
        G (tri.symm t) * G (θ (tri.symm t))) =
      fun t => g t.1 t.2.1 * g t.1 t.2.2 := by
    funext ⟨u0, u1, u2⟩
    rw [hg_eq1, hg_eq2]
  rw [hfun]
  rcases hG_bd with ⟨M, hM⟩
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM (fun _ => 1))
  have hg_meas : Measurable (fun p : (B → SU2) × (P → SU2) => g p.1 p.2) := by
    refine hG_meas.comp (tri.symm.measurable.comp ?_)
    exact measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  have hprod_meas : Measurable (fun t : (B → SU2) × ((P → SU2) × (P → SU2)) =>
      g t.1 t.2.1 * g t.1 t.2.2) :=
    (hg_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hg_meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hprod_int : Integrable (fun t : (B → SU2) × ((P → SU2) × (P → SU2)) =>
      g t.1 t.2.1 * g t.1 t.2.2) μT := by
    refine Integrable.of_bound hprod_meas.aestronglyMeasurable (M * M) (ae_of_all _ fun ⟨u0, u1, u2⟩ => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hM _) (hM _) (abs_nonneg _) hM_nn
  rw [MeasureTheory.integral_prod _ hprod_int]
  refine integral_nonneg fun u0 => ?_
  have hslice_int : Integrable (fun q : (P → SU2) × (P → SU2) => g u0 q.1 * g u0 q.2)
      ((piHaar P).prod (piHaar P)) := by
    have hsm : Measurable (fun q : (P → SU2) × (P → SU2) => g u0 q.1 * g u0 q.2) :=
      (hg_meas.comp (measurable_const.prodMk measurable_fst)).mul
        (hg_meas.comp (measurable_const.prodMk measurable_snd))
    refine Integrable.of_bound hsm.aestronglyMeasurable (M * M) (ae_of_all _ fun ⟨u1, u2⟩ => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hM _) (hM _) (abs_nonneg _) hM_nn
  rw [MeasureTheory.integral_prod _ hslice_int]
  simp_rw [integral_const_mul, integral_mul_const]
  exact mul_self_nonneg _

def siteTimeReflect {L T : ℕ} (θ : Fin T → Fin T) (x : Site4 L T) : Site4 L T :=
  (x.1, x.2.1, x.2.2.1, θ x.2.2.2)

def linkTimeReflect {L T : ℕ} [NeZero L] [NeZero T]
    (θ : Fin T → Fin T) (U : Config4 L T) (e : Link4 L T) : SU2 :=
  if e.2.val < 3 then U (siteTimeReflect θ e.1, e.2)
  else (U (siteTimeReflect θ (stepSite4 e.1 3), 3))⁻¹

lemma siteTimeReflect_involutive {L T : ℕ} {θ : Fin T → Fin T}
    (hinv : ∀ t, θ (θ t) = t) (x : Site4 L T) :
    siteTimeReflect θ (siteTimeReflect θ x) = x := by
  rcases x with ⟨x0, x1, x2, x3⟩
  simp [siteTimeReflect, hinv]

lemma siteTimeReflect_step_spatial {L T : ℕ} [NeZero L] [NeZero T]
    (θ : Fin T → Fin T) (x : Site4 L T) {μ : Fin 4} (hμ : μ.val < 3) :
    siteTimeReflect θ (stepSite4 x μ) = stepSite4 (siteTimeReflect θ x) μ := by
  rcases x with ⟨x0, x1, x2, x3⟩
  fin_cases μ
  · rfl
  · rfl
  · rfl
  · exact absurd hμ (by decide)

lemma stepSite4_siteTimeReflect_step3 {L T : ℕ} [NeZero L] [NeZero T]
    {θ : Fin T → Fin T} (hstep : ∀ t, finSuccMod (θ (finSuccMod t)) = θ t) (x : Site4 L T) :
    stepSite4 (siteTimeReflect θ (stepSite4 x 3)) 3 = siteTimeReflect θ x := by
  rcases x with ⟨x0, x1, x2, x3⟩
  simp [stepSite4, siteTimeReflect, hstep]

lemma linkTimeReflect_involutive {L T : ℕ} [NeZero L] [NeZero T]
    {θ : Fin T → Fin T} (hinv : ∀ t, θ (θ t) = t)
    (hstep : ∀ t, finSuccMod (θ (finSuccMod t)) = θ t) (U : Config4 L T) :
    linkTimeReflect θ (linkTimeReflect θ U) = U := by
  funext ⟨x, μ⟩
  by_cases hμ : μ.val < 3
  · simp [linkTimeReflect, hμ, siteTimeReflect_involutive hinv]
  · have hμ3 : μ = 3 := Fin.ext (by omega)
    subst hμ3
    simp [linkTimeReflect, stepSite4_siteTimeReflect_step3 hstep, siteTimeReflect_involutive hinv]

lemma linkTimeReflect_gaugeTransform {L T : ℕ} [NeZero L] [NeZero T]
    {θ : Fin T → Fin T} (hstep : ∀ t, finSuccMod (θ (finSuccMod t)) = θ t)
    (g : Site4 L T → SU2) (U : Config4 L T) :
    linkTimeReflect θ (gaugeTransform4 g U) =
      gaugeTransform4 (fun x => g (siteTimeReflect θ x)) (linkTimeReflect θ U) := by
  funext ⟨x, μ⟩
  by_cases hμ : μ.val < 3
  · simp [linkTimeReflect, gaugeTransform4, hμ, siteTimeReflect_step_spatial θ x hμ]
  · have hμ3 : μ = 3 := Fin.ext (by omega)
    subst hμ3
    have h3 : ¬((3 : Fin 4).val < 3) := by decide
    simp only [linkTimeReflect, gaugeTransform4, h3, ↓reduceIte,
      stepSite4_siteTimeReflect_step3 hstep]
    group

lemma plaquetteHol4_linkTimeReflect_spatial {L T : ℕ} [NeZero L] [NeZero T]
    (θ : Fin T → Fin T) (U : Config4 L T) (x : Site4 L T) {μ ν : Fin 4}
    (hμ : μ.val < 3) (hν : ν.val < 3) :
    plaquetteHol4 (linkTimeReflect θ U) x μ ν = plaquetteHol4 U (siteTimeReflect θ x) μ ν := by
  simp only [plaquetteHol4, linkTimeReflect, hμ, hν, ↓reduceIte,
    siteTimeReflect_step_spatial θ x hμ, siteTimeReflect_step_spatial θ x hν]

lemma normTrace_plaquetteHol4_linkTimeReflect_temporal {L T : ℕ} [NeZero L] [NeZero T]
    {θ : Fin T → Fin T} (hstep : ∀ t, finSuccMod (θ (finSuccMod t)) = θ t)
    (U : Config4 L T) (x : Site4 L T) {μ : Fin 4} (hμ : μ.val < 3) :
    SU2.normTrace (plaquetteHol4 (linkTimeReflect θ U) x μ 3) =
      SU2.normTrace (plaquetteHol4 U (siteTimeReflect θ (stepSite4 x 3)) μ 3) := by
  let z : Site4 L T := siteTimeReflect θ (stepSite4 x 3)
  have hz3 : stepSite4 z 3 = siteTimeReflect θ x := stepSite4_siteTimeReflect_step3 hstep x
  have hzμ : stepSite4 z μ = siteTimeReflect θ (stepSite4 (stepSite4 x μ) 3) := by
    dsimp only [z]
    rw [← siteTimeReflect_step_spatial θ (stepSite4 x 3) hμ, stepSite4_comm]
  have h3 : ¬((3 : Fin 4).val < 3) := by decide
  have hhol : plaquetteHol4 (linkTimeReflect θ U) x μ 3 =
      U (stepSite4 z 3, μ) * (U (stepSite4 z μ, 3))⁻¹ * (U (z, μ))⁻¹ * U (z, 3) := by
    simp only [plaquetteHol4, linkTimeReflect, hμ, h3, ↓reduceIte, inv_inv, hz3, hzμ, z]
  rw [hhol, SU2.normTrace_mul_comm, ← SU2.normTrace_inv]
  congr 1
  change (U (z, 3) * (U (stepSite4 z 3, μ) * (U (stepSite4 z μ, 3))⁻¹ * (U (z, μ))⁻¹))⁻¹ =
    plaquetteHol4 U z μ 3
  simp only [plaquetteHol4]
  group

def linkTimeReflectEquiv {L T : ℕ} [NeZero L] [NeZero T]
    (θ : Fin T → Fin T) (hinv : ∀ t, θ (θ t) = t)
    (hstep : ∀ t, finSuccMod (θ (finSuccMod t)) = θ t) :
    Config4 L T ≃ᵐ Config4 L T where
  toFun := linkTimeReflect θ
  invFun := linkTimeReflect θ
  left_inv := linkTimeReflect_involutive hinv hstep
  right_inv := linkTimeReflect_involutive hinv hstep
  measurable_toFun := measurable_pi_iff.mpr fun ⟨x, μ⟩ => by
    change Measurable (fun U : Config4 L T => linkTimeReflect θ U (x, μ))
    unfold linkTimeReflect
    by_cases hμ : μ.val < 3
    · simp only [hμ, ↓reduceIte]
      exact measurable_pi_apply _
    · simp only [hμ, ↓reduceIte]
      exact continuous_inv.measurable.comp (measurable_pi_apply _)
  measurable_invFun := measurable_pi_iff.mpr fun ⟨x, μ⟩ => by
    change Measurable (fun U : Config4 L T => linkTimeReflect θ U (x, μ))
    unfold linkTimeReflect
    by_cases hμ : μ.val < 3
    · simp only [hμ, ↓reduceIte]
      exact measurable_pi_apply _
    · simp only [hμ, ↓reduceIte]
      exact continuous_inv.measurable.comp (measurable_pi_apply _)

lemma measurePreserving_linkTimeReflect {L T : ℕ} [NeZero L] [NeZero T]
    (θ : Fin T → Fin T) (hinv : ∀ t, θ (θ t) = t)
    (hstep : ∀ t, finSuccMod (θ (finSuccMod t)) = θ t) :
    MeasurePreserving (linkTimeReflectEquiv θ hinv hstep) (configHaar4 L T) (configHaar4 L T) := by
  let σ : Link4 L T ≃ Link4 L T :=
    { toFun := fun e =>
        if e.2.val < 3 then (siteTimeReflect θ e.1, e.2)
        else (siteTimeReflect θ (stepSite4 e.1 3), 3)
      invFun := fun e =>
        if e.2.val < 3 then (siteTimeReflect θ e.1, e.2)
        else (siteTimeReflect θ (stepSite4 e.1 3), 3)
      left_inv := fun ⟨x, μ⟩ => by
        by_cases hμ : μ.val < 3
        · simp [hμ, siteTimeReflect_involutive hinv]
        · have hμ3 : μ = 3 := Fin.ext (by omega)
          subst hμ3
          simp [stepSite4_siteTimeReflect_step3 hstep, siteTimeReflect_involutive hinv]
      right_inv := fun ⟨x, μ⟩ => by
        by_cases hμ : μ.val < 3
        · simp [hμ, siteTimeReflect_involutive hinv]
        · have hμ3 : μ = 3 := Fin.ext (by omega)
          subst hμ3
          simp [stepSite4_siteTimeReflect_step3 hstep, siteTimeReflect_involutive hinv] }
  have hcomp : (linkTimeReflectEquiv θ hinv hstep : Config4 L T → Config4 L T) =
      (piInvOnEquiv (fun e : Link4 L T => ¬e.2.val < 3)) ∘ (piPermEquiv σ) := by
    funext U ⟨x, μ⟩
    by_cases hμ : μ.val < 3 <;> simp [linkTimeReflectEquiv, linkTimeReflect, piInvOnEquiv,
      piPermEquiv, σ, hμ]
  rw [hcomp]
  exact (measurePreserving_piHaar_invOn _).comp (measurePreserving_piHaar_perm σ)

lemma wilsonAction4_linkTimeReflect {L T : ℕ} [NeZero L] [NeZero T]
    {θ : Fin T → Fin T} (hinv : ∀ t, θ (θ t) = t)
    (hstep : ∀ t, finSuccMod (θ (finSuccMod t)) = θ t) (β : ℝ) (U : Config4 L T) :
    wilsonAction4 β (linkTimeReflect θ U) = wilsonAction4 β U := by
  unfold wilsonAction4
  congr 1
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ⟨μ, ν⟩ hp => ?_
  have hlt : μ < ν := (Finset.mem_filter.mp hp).2
  have hμ : μ.val < 3 := by
    have := ν.isLt
    have : μ.val < ν.val := hlt
    omega
  by_cases hν : ν.val < 3
  · simp_rw [plaquetteHol4_linkTimeReflect_spatial θ U _ hμ hν]
    let eS : Site4 L T ≃ Site4 L T :=
      { toFun := siteTimeReflect θ
        invFun := siteTimeReflect θ
        left_inv := siteTimeReflect_involutive hinv
        right_inv := siteTimeReflect_involutive hinv }
    exact eS.sum_comp (fun x => SU2.normTrace (plaquetteHol4 U x μ ν))
  · have hν3 : ν = 3 := Fin.ext (by have := ν.isLt; omega)
    subst hν3
    simp_rw [normTrace_plaquetteHol4_linkTimeReflect_temporal hstep U _ hμ]
    let eT : Site4 L T ≃ Site4 L T :=
      { toFun := fun x => siteTimeReflect θ (stepSite4 x 3)
        invFun := fun x => siteTimeReflect θ (stepSite4 x 3)
        left_inv := fun x => by
          dsimp only
          rw [stepSite4_siteTimeReflect_step3 hstep, siteTimeReflect_involutive hinv]
        right_inv := fun x => by
          dsimp only
          rw [stepSite4_siteTimeReflect_step3 hstep, siteTimeReflect_involutive hinv] }
    exact eT.sum_comp (fun x => SU2.normTrace (plaquetteHol4 U x μ 3))

def thetaSite {M : ℕ} (hM : 1 ≤ M) (t : Fin (2 * M)) : Fin (2 * M) :=
  ⟨(2 * M - t.val) % (2 * M), Nat.mod_lt _ (by omega)⟩

lemma thetaSite_involutive {M : ℕ} (hM : 1 ≤ M) (t : Fin (2 * M)) :
    thetaSite hM (thetaSite hM t) = t := by
  apply Fin.ext
  have ht := t.isLt
  simp only [thetaSite]
  by_cases h0 : t.val = 0
  · simp [h0]
  · rw [Nat.mod_eq_of_lt (by omega : 2 * M - t.val < 2 * M)]
    have hsub : 2 * M - (2 * M - t.val) = t.val := by omega
    rw [hsub, Nat.mod_eq_of_lt ht]

lemma thetaSite_step {M : ℕ} (hM : 1 ≤ M) [NeZero (2 * M)] (t : Fin (2 * M)) :
    finSuccMod (thetaSite hM (finSuccMod t)) = thetaSite hM t := by
  apply Fin.ext
  have ht := t.isLt
  simp only [finSuccMod, thetaSite]
  by_cases h0 : t.val = 0
  · simp only [h0, zero_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * M), Nat.sub_zero, Nat.mod_self]
    rw [Nat.mod_eq_of_lt (by omega : 2 * M - 1 < 2 * M)]
    have h1 : 2 * M - 1 + 1 = 2 * M := by omega
    rw [h1, Nat.mod_self]
  · by_cases hlast : t.val + 1 = 2 * M
    · rw [hlast, Nat.mod_self, Nat.sub_zero, Nat.mod_self, zero_add,
        Nat.mod_eq_of_lt (by omega : 1 < 2 * M)]
      have h1 : 2 * M - t.val = 1 := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega : 1 < 2 * M)]
    · rw [Nat.mod_eq_of_lt (by omega : t.val + 1 < 2 * M),
        Nat.mod_eq_of_lt (by omega : 2 * M - (t.val + 1) < 2 * M),
        Nat.mod_eq_of_lt (by omega : 2 * M - t.val < 2 * M)]
      have h1 : 2 * M - (t.val + 1) + 1 = 2 * M - t.val := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega : 2 * M - t.val < 2 * M)]

def thetaLinkSite {L M : ℕ} [NeZero L] (hM : 1 ≤ M) [NeZero (2 * M)] :
    Config4 L (2 * M) → Config4 L (2 * M) :=
  linkTimeReflect (thetaSite hM)

def isSitePosLink {L M : ℕ} (e : Link4 L (2 * M)) : Prop :=
  (e.2.val < 3 ∧ 0 < e.1.2.2.2.val ∧ e.1.2.2.2.val < M) ∨
  (¬e.2.val < 3 ∧ e.1.2.2.2.val < M)

def isSiteNegLink {L M : ℕ} (e : Link4 L (2 * M)) : Prop :=
  (e.2.val < 3 ∧ M < e.1.2.2.2.val) ∨
  (¬e.2.val < 3 ∧ M ≤ e.1.2.2.2.val)

instance decidable_isSitePosLink {L M : ℕ} : DecidablePred (isSitePosLink (L := L) (M := M)) :=
  fun _ => by unfold isSitePosLink; infer_instance

instance decidable_isSiteNegLink {L M : ℕ} : DecidablePred (isSiteNegLink (L := L) (M := M)) :=
  fun _ => by unfold isSiteNegLink; infer_instance

def wilsonAction4SitePos {L M : ℕ} [NeZero L] [NeZero (2 * M)]
    (β : ℝ) (U : Config4 L (2 * M)) : ℝ :=
  β * ∑ x : Site4 L (2 * M), ∑ p ∈ plaqPairs4,
    if p.2.val < 3 then
      if x.2.2.2.val = 0 ∨ x.2.2.2.val = M then
        (1 / 2 : ℝ) * SU2.normTrace (plaquetteHol4 U x p.1 p.2)
      else if x.2.2.2.val < M then
        SU2.normTrace (plaquetteHol4 U x p.1 p.2)
      else 0
    else
      if x.2.2.2.val < M then
        SU2.normTrace (plaquetteHol4 U x p.1 p.2)
      else 0

lemma wilsonAction4_eq_sitePos_add_reflect {L M : ℕ} [NeZero L] (hM : 1 ≤ M) [NeZero (2 * M)]
    (β : ℝ) (U : Config4 L (2 * M)) :
    wilsonAction4 β U =
      wilsonAction4SitePos β U + wilsonAction4SitePos β (thetaLinkSite hM U) := by
  unfold wilsonAction4 wilsonAction4SitePos
  rw [← mul_add]
  congr 1
  rw [Finset.sum_comm]
  conv_rhs =>
    arg 1; rw [Finset.sum_comm]
  conv_rhs =>
    arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨μ, ν⟩ hp => ?_
  have hlt : μ < ν := (Finset.mem_filter.mp hp).2
  have hμ : μ.val < 3 := by have := ν.isLt; have : μ.val < ν.val := hlt; omega
  by_cases hν : ν.val < 3
  · simp only [hν, ↓reduceIte]
    let eS : Site4 L (2 * M) ≃ Site4 L (2 * M) :=
      { toFun := siteTimeReflect (thetaSite hM)
        invFun := siteTimeReflect (thetaSite hM)
        left_inv := siteTimeReflect_involutive (thetaSite_involutive hM)
        right_inv := siteTimeReflect_involutive (thetaSite_involutive hM) }
    have hre : (∑ x : Site4 L (2 * M),
        if x.2.2.2.val = 0 ∨ x.2.2.2.val = M then
          (1 / 2 : ℝ) * SU2.normTrace (plaquetteHol4 (thetaLinkSite hM U) x μ ν)
        else if x.2.2.2.val < M then
          SU2.normTrace (plaquetteHol4 (thetaLinkSite hM U) x μ ν)
        else 0) =
      ∑ y : Site4 L (2 * M),
        if y.2.2.2.val = 0 ∨ y.2.2.2.val = M then
          (1 / 2 : ℝ) * SU2.normTrace (plaquetteHol4 U y μ ν)
        else if M < y.2.2.2.val then
          SU2.normTrace (plaquetteHol4 U y μ ν)
        else 0 := by
      simp_rw [thetaLinkSite, plaquetteHol4_linkTimeReflect_spatial (thetaSite hM) U _ hμ hν]
      rw [← eS.symm.sum_comp]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hy : eS (eS.symm y) = y := eS.apply_symm_apply y
      have hyt := y.2.2.2.isLt
      have hval : (eS.symm y).2.2.2.val = (2 * M - y.2.2.2.val) % (2 * M) := rfl
      rw [show siteTimeReflect (thetaSite hM) (eS.symm y) = y from hy, hval]
      by_cases hy0 : y.2.2.2.val = 0
      · simp [hy0]
      · by_cases hyM : y.2.2.2.val = M
        · have hmod : (2 * M - M) % (2 * M) = M := by
            rw [show 2 * M - M = M by omega, Nat.mod_eq_of_lt (by omega)]
          simp [hyM, hmod]
        · rw [Nat.mod_eq_of_lt (by omega : 2 * M - y.2.2.2.val < 2 * M)]
          have hne0 : 2 * M - y.2.2.2.val ≠ 0 := by omega
          have hneM : 2 * M - y.2.2.2.val ≠ M := by omega
          have hiff : 2 * M - y.2.2.2.val < M ↔ M < y.2.2.2.val := by omega
          simp [hy0, hyM, hne0, hneM, hiff]
    rw [hre, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx0 : x.2.2.2.val = 0
    · simp [hx0]; ring
    · by_cases hxM : x.2.2.2.val = M
      · simp [hxM]; ring
      · by_cases hxlt : x.2.2.2.val < M
        · have hngt : ¬M < x.2.2.2.val := by omega
          simp [hx0, hxM, hxlt, hngt]
        · have hgt : M < x.2.2.2.val := by omega
          simp [hx0, hxM, hxlt, hgt]
  · have hν3 : ν = 3 := Fin.ext (by have := ν.isLt; omega)
    subst hν3
    simp only [hν, ↓reduceIte]
    let eT : Site4 L (2 * M) ≃ Site4 L (2 * M) :=
      { toFun := fun x => siteTimeReflect (thetaSite hM) (stepSite4 x 3)
        invFun := fun x => siteTimeReflect (thetaSite hM) (stepSite4 x 3)
        left_inv := fun x => by
          dsimp only
          rw [stepSite4_siteTimeReflect_step3 (thetaSite_step hM),
            siteTimeReflect_involutive (thetaSite_involutive hM)]
        right_inv := fun x => by
          dsimp only
          rw [stepSite4_siteTimeReflect_step3 (thetaSite_step hM),
            siteTimeReflect_involutive (thetaSite_involutive hM)] }
    have hre : (∑ x : Site4 L (2 * M),
        if x.2.2.2.val < M then
          SU2.normTrace (plaquetteHol4 (thetaLinkSite hM U) x μ 3)
        else 0) =
      ∑ y : Site4 L (2 * M),
        if M ≤ y.2.2.2.val then
          SU2.normTrace (plaquetteHol4 U y μ 3)
        else 0 := by
      simp_rw [thetaLinkSite,
        normTrace_plaquetteHol4_linkTimeReflect_temporal (thetaSite_step hM) U _ hμ]
      rw [← eT.symm.sum_comp]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hy : eT (eT.symm y) = y := eT.apply_symm_apply y
      have hyt := y.2.2.2.isLt
      have hval : (eT.symm y).2.2.2.val = (2 * M - (y.2.2.2.val + 1) % (2 * M)) % (2 * M) := rfl
      rw [show siteTimeReflect (thetaSite hM) (stepSite4 (eT.symm y) 3) = y from hy, hval]
      have hiff : (2 * M - (y.2.2.2.val + 1) % (2 * M)) % (2 * M) < M ↔ M ≤ y.2.2.2.val := by
        by_cases hlast : y.2.2.2.val + 1 = 2 * M
        · rw [hlast, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
          omega
        · rw [Nat.mod_eq_of_lt (by omega : y.2.2.2.val + 1 < 2 * M),
            Nat.mod_eq_of_lt (by omega : 2 * M - (y.2.2.2.val + 1) < 2 * M)]
          omega
      simp [hiff]
    rw [hre, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hxlt : x.2.2.2.val < M
    · have hnge : ¬M ≤ x.2.2.2.val := by omega
      simp [hxlt, hnge]
    · have hge : M ≤ x.2.2.2.val := by omega
      simp [hxlt, hge]

lemma wilsonAction4SitePos_dep {L M : ℕ} [NeZero L] (_hM : 1 ≤ M) [NeZero (2 * M)] (β : ℝ)
    (U V : Config4 L (2 * M))
    (hUV : ∀ e, ¬isSiteNegLink e → U e = V e) :
    wilsonAction4SitePos β U = wilsonAction4SitePos β V := by
  unfold wilsonAction4SitePos
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun ⟨μ, ν⟩ hp => ?_
  have hlt : μ < ν := (Finset.mem_filter.mp hp).2
  have hμ : μ.val < 3 := by have := ν.isLt; have : μ.val < ν.val := hlt; omega
  have hst_spatial : ∀ (y : Site4 L (2 * M)) (α : Fin 4), α.val < 3 →
      (stepSite4 y α).2.2.2 = y.2.2.2 := fun y α hα => by
    fin_cases α
    · rfl
    · rfl
    · rfl
    · exact absurd hα (by decide)
  by_cases hν : ν.val < 3
  · simp only [hν, ↓reduceIte]
    have hplaq_eq : x.2.2.2.val ≤ M → plaquetteHol4 U x μ ν = plaquetteHol4 V x μ ν := by
      intro hle
      have hnot : ∀ (y : Site4 L (2 * M)) (α : Fin 4), α.val < 3 → y.2.2.2.val ≤ M →
          ¬isSiteNegLink (y, α) := fun y α hα hy => by
        unfold isSiteNegLink; dsimp only; omega
      simp only [plaquetteHol4,
        hUV (x, μ) (hnot x μ hμ hle),
        hUV (stepSite4 x μ, ν) (hnot _ ν hν (by rw [hst_spatial x μ hμ]; exact hle)),
        hUV (stepSite4 x ν, μ) (hnot _ μ hμ (by rw [hst_spatial x ν hν]; exact hle)),
        hUV (x, ν) (hnot x ν hν hle)]
    by_cases h0M : x.2.2.2.val = 0 ∨ x.2.2.2.val = M
    · simp only [h0M, ↓reduceIte, hplaq_eq (by omega)]
    · by_cases hltM : x.2.2.2.val < M
      · simp only [h0M, hltM, ↓reduceIte, hplaq_eq (by omega)]
      · simp only [h0M, hltM, ↓reduceIte]
  · have hν3 : ν = 3 := Fin.ext (by have := ν.isLt; omega)
    subst hν3
    simp only [hν, ↓reduceIte]
    by_cases hltM : x.2.2.2.val < M
    · simp only [hltM, ↓reduceIte]
      have hx3_le : (stepSite4 x 3).2.2.2.val ≤ M := by
        change (x.2.2.2.val + 1) % (2 * M) ≤ M
        rw [Nat.mod_eq_of_lt (by omega : x.2.2.2.val + 1 < 2 * M)]
        omega
      have h1 : ¬isSiteNegLink (x, μ) := by unfold isSiteNegLink; dsimp only; omega
      have h2 : ¬isSiteNegLink (stepSite4 x μ, 3) := by
        unfold isSiteNegLink; dsimp only; rw [hst_spatial x μ hμ]; omega
      have h3 : ¬isSiteNegLink (stepSite4 x 3, μ) := by unfold isSiteNegLink; dsimp only; omega
      have h4 : ¬isSiteNegLink (x, 3) := by unfold isSiteNegLink; dsimp only; omega
      simp only [plaquetteHol4, hUV _ h1, hUV _ h2, hUV _ h3, hUV _ h4]
    · simp only [hltM, ↓reduceIte]

lemma continuous_wilsonAction4SitePos {L M : ℕ} [NeZero L] [NeZero (2 * M)] (β : ℝ) :
    Continuous (wilsonAction4SitePos (L := L) (M := M) β) := by
  unfold wilsonAction4SitePos
  refine continuous_const.mul (continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun p _ => ?_)
  split_ifs
  · exact continuous_const.mul (SU2.continuous_normTrace.comp (continuous_plaquetteHol4 x p.1 p.2))
  · exact SU2.continuous_normTrace.comp (continuous_plaquetteHol4 x p.1 p.2)
  · exact continuous_const
  · exact SU2.continuous_normTrace.comp (continuous_plaquetteHol4 x p.1 p.2)
  · exact continuous_const

theorem wilson4D_site_reflection_positive (L M : ℕ) [NeZero L] (hM : 1 ≤ M) [NeZero (2 * M)]
    (β : ℝ) {F : Config4 L (2 * M) → ℝ} (hF_meas : Measurable F)
    (hF_bd : ∃ C : ℝ, ∀ U, |F U| ≤ C)
    (hF_dep : ∀ U V, (∀ e, ¬isSiteNegLink e → U e = V e) → F U = F V) :
    0 ≤ wilsonExpect4 L (2 * M) β (fun U => F U * F (thetaLinkSite hM U)) := by
  unfold wilsonExpect4
  refine mul_nonneg (inv_nonneg.mpr (wilsonPartition4_pos L (2 * M) β).le) ?_
  let G : Config4 L (2 * M) → ℝ := fun U => F U * Real.exp (wilsonAction4SitePos β U)
  have hfun : (fun U => F U * F (thetaLinkSite hM U) * wilsonWeight4 β U) =
      fun U => G U * G (thetaLinkSite hM U) := by
    funext U
    simp only [G, wilsonWeight4, wilsonAction4_eq_sitePos_add_reflect hM β U, Real.exp_add]
    ring
  rw [hfun]
  have hdisj : ∀ e : Link4 L (2 * M), ¬(isSitePosLink e ∧ isSiteNegLink e) := by
    intro e ⟨hp, hn⟩
    unfold isSitePosLink at hp
    unfold isSiteNegLink at hn
    omega
  let σ : { e : Link4 L (2 * M) // isSitePosLink e } ≃
      { e : Link4 L (2 * M) // isSiteNegLink e } :=
    { toFun := fun ⟨e, he⟩ =>
        ⟨if e.2.val < 3 then (siteTimeReflect (thetaSite hM) e.1, e.2)
          else (siteTimeReflect (thetaSite hM) (stepSite4 e.1 3), 3), by
          by_cases hμ : e.2.val < 3
          · simp only [hμ, ↓reduceIte]
            left
            refine ⟨hμ, ?_⟩
            unfold isSitePosLink at he
            have ht : 0 < e.1.2.2.2.val ∧ e.1.2.2.2.val < M := by omega
            change M < (2 * M - e.1.2.2.2.val) % (2 * M)
            rw [Nat.mod_eq_of_lt (by omega : 2 * M - e.1.2.2.2.val < 2 * M)]
            omega
          · simp only [hμ, ↓reduceIte]
            right
            refine ⟨by simp, ?_⟩
            unfold isSitePosLink at he
            have ht : e.1.2.2.2.val < M := by omega
            change M ≤ (2 * M - (e.1.2.2.2.val + 1) % (2 * M)) % (2 * M)
            rw [Nat.mod_eq_of_lt (by omega : e.1.2.2.2.val + 1 < 2 * M),
              Nat.mod_eq_of_lt (by omega : 2 * M - (e.1.2.2.2.val + 1) < 2 * M)]
            omega⟩
      invFun := fun ⟨e, he⟩ =>
        ⟨if e.2.val < 3 then (siteTimeReflect (thetaSite hM) e.1, e.2)
          else (siteTimeReflect (thetaSite hM) (stepSite4 e.1 3), 3), by
          by_cases hμ : e.2.val < 3
          · simp only [hμ, ↓reduceIte]
            left
            refine ⟨hμ, ?_⟩
            unfold isSiteNegLink at he
            have ht : M < e.1.2.2.2.val := by omega
            have hlt := e.1.2.2.2.isLt
            change 0 < (2 * M - e.1.2.2.2.val) % (2 * M) ∧
              (2 * M - e.1.2.2.2.val) % (2 * M) < M
            rw [Nat.mod_eq_of_lt (by omega : 2 * M - e.1.2.2.2.val < 2 * M)]
            omega
          · simp only [hμ, ↓reduceIte]
            right
            refine ⟨by simp, ?_⟩
            unfold isSiteNegLink at he
            have ht : M ≤ e.1.2.2.2.val := by omega
            have hlt := e.1.2.2.2.isLt
            change (2 * M - (e.1.2.2.2.val + 1) % (2 * M)) % (2 * M) < M
            by_cases hlast : e.1.2.2.2.val + 1 = 2 * M
            · rw [hlast, Nat.mod_self, Nat.sub_zero, Nat.mod_self]; omega
            · rw [Nat.mod_eq_of_lt (by omega : e.1.2.2.2.val + 1 < 2 * M),
                Nat.mod_eq_of_lt (by omega : 2 * M - (e.1.2.2.2.val + 1) < 2 * M)]
              omega⟩
      left_inv := fun ⟨⟨x, μ⟩, he⟩ => by
        apply Subtype.ext
        by_cases hμ : μ.val < 3
        · simp [hμ, siteTimeReflect_involutive (thetaSite_involutive hM)]
        · have hμ3 : μ = 3 := Fin.ext (by omega)
          subst hμ3
          simp [stepSite4_siteTimeReflect_step3 (thetaSite_step hM),
            siteTimeReflect_involutive (thetaSite_involutive hM)]
      right_inv := fun ⟨⟨x, μ⟩, he⟩ => by
        apply Subtype.ext
        by_cases hμ : μ.val < 3
        · simp [hμ, siteTimeReflect_involutive (thetaSite_involutive hM)]
        · have hμ3 : μ = 3 := Fin.ext (by omega)
          subst hμ3
          simp [stepSite4_siteTimeReflect_step3 (thetaSite_step hM),
            siteTimeReflect_involutive (thetaSite_involutive hM)] }
  let ψ : { e : Link4 L (2 * M) // isSitePosLink e } → (SU2 ≃ᵐ SU2) :=
    fun e => if e.1.2.val < 3 then MeasurableEquiv.refl SU2 else su2InvEquiv
  have hψ : ∀ e, MeasurePreserving (ψ e) su2Haar su2Haar := fun e => by
    dsimp only [ψ]
    split_ifs
    · exact MeasurePreserving.id su2Haar
    · exact measurePreserving_su2Haar_inv
  have hG_meas : Measurable G :=
    hF_meas.mul (Real.continuous_exp.comp (continuous_wilsonAction4SitePos β)).measurable
  have hG_bd : ∃ C : ℝ, ∀ U, |G U| ≤ C := by
    rcases hF_bd with ⟨C, hC⟩
    have hcont : Continuous (fun U : Config4 L (2 * M) => Real.exp (wilsonAction4SitePos β U)) :=
      Real.continuous_exp.comp (continuous_wilsonAction4SitePos β)
    obtain ⟨U₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
    refine ⟨max C 0 * Real.exp (wilsonAction4SitePos β U₀), fun U => ?_⟩
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul ((hC U).trans (le_max_left _ _)) (hmax (Set.mem_univ U))
      (Real.exp_pos _).le (le_max_right _ _)
  have hG_dep : ∀ U V, (∀ e, ¬isSiteNegLink e → U e = V e) → G U = G V := by
    intro U V hUV
    dsimp only [G]
    rw [hF_dep U V hUV, wilsonAction4SitePos_dep hM β U V hUV]
  refine integral_piHaar_reflection_nonneg isSitePosLink isSiteNegLink hdisj σ ψ hψ
    (thetaLinkSite hM) ?_ ?_ ?_ hG_meas hG_bd hG_dep
  · intro U ⟨x, μ⟩ hnp hnn
    unfold isSitePosLink at hnp
    unfold isSiteNegLink at hnn
    dsimp only at hnp hnn
    have hμ : μ.val < 3 := by omega
    have ht0M : x.2.2.2.val = 0 ∨ x.2.2.2.val = M := by omega
    have hfix : thetaSite hM x.2.2.2 = x.2.2.2 := by
      apply Fin.ext
      rcases ht0M with h0 | hMeq
      · simp [thetaSite, h0]
      · simp only [thetaSite, hMeq, show 2 * M - M = M by omega,
          Nat.mod_eq_of_lt (by omega : M < 2 * M)]
    have hxs : siteTimeReflect (thetaSite hM) x = x := by
      rcases x with ⟨x0, x1, x2, x3⟩
      simp [siteTimeReflect, hfix]
    simp [thetaLinkSite, linkTimeReflect, hμ, hxs]
  · intro U ⟨⟨x, μ⟩, he⟩
    by_cases hμ : μ.val < 3
    · simp [thetaLinkSite, linkTimeReflect, ψ, σ, hμ]
    · simp [thetaLinkSite, linkTimeReflect, ψ, σ, hμ, su2InvEquiv]
  · intro U ⟨⟨x, μ⟩, he⟩
    by_cases hμ : μ.val < 3
    · simp [thetaLinkSite, linkTimeReflect, ψ, σ, hμ,
        siteTimeReflect_involutive (thetaSite_involutive hM)]
    · have hμ3 : μ = 3 := Fin.ext (by omega)
      subst hμ3
      simp [thetaLinkSite, linkTimeReflect, ψ, σ, su2InvEquiv,
        stepSite4_siteTimeReflect_step3 (thetaSite_step hM),
        siteTimeReflect_involutive (thetaSite_involutive hM)]

def thetaLinkTime {M : ℕ} (_hM : 1 ≤ M) (t : Fin (2 * M)) : Fin (2 * M) :=
  ⟨2 * M - 1 - t.val, by omega⟩

lemma thetaLinkTime_involutive {M : ℕ} (hM : 1 ≤ M) (t : Fin (2 * M)) :
    thetaLinkTime hM (thetaLinkTime hM t) = t := by
  apply Fin.ext
  have ht := t.isLt
  simp only [thetaLinkTime]
  omega

lemma thetaLinkTime_step {M : ℕ} (hM : 1 ≤ M) [NeZero (2 * M)] (t : Fin (2 * M)) :
    finSuccMod (thetaLinkTime hM (finSuccMod t)) = thetaLinkTime hM t := by
  apply Fin.ext
  have ht := t.isLt
  simp only [finSuccMod, thetaLinkTime]
  by_cases hlast : t.val + 1 = 2 * M
  · rw [hlast, Nat.mod_self, Nat.sub_zero]
    have h1 : 2 * M - 1 + 1 = 2 * M := by omega
    rw [h1, Nat.mod_self]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : t.val + 1 < 2 * M)]
    have h1 : 2 * M - 1 - (t.val + 1) + 1 = 2 * M - 1 - t.val := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega : 2 * M - 1 - t.val < 2 * M)]

def thetaLinkPlane {L M : ℕ} [NeZero L] (hM : 1 ≤ M) [NeZero (2 * M)] :
    Config4 L (2 * M) → Config4 L (2 * M) :=
  linkTimeReflect (thetaLinkTime hM)

def wilsonOpenAction4 {L M : ℕ} [NeZero L] [NeZero (2 * M)]
    (β : ℝ) (U : Config4 L (2 * M)) : ℝ :=
  β * ∑ x : Site4 L (2 * M), ∑ p ∈ plaqPairs4,
    if p.2.val < 3 ∨ x.2.2.2.val < 2 * M - 1 then
      SU2.normTrace (plaquetteHol4 U x p.1 p.2)
    else 0

def wilsonOpenWeight4 {L M : ℕ} [NeZero L] [NeZero (2 * M)]
    (β : ℝ) (U : Config4 L (2 * M)) : ℝ :=
  Real.exp (wilsonOpenAction4 β U)

def wilsonOpenPartition4 (L M : ℕ) [NeZero L] [NeZero (2 * M)] (β : ℝ) : ℝ :=
  ∫ U, wilsonOpenWeight4 β U ∂configHaar4 L (2 * M)

def wilsonOpenExpect4 (L M : ℕ) [NeZero L] [NeZero (2 * M)]
    (β : ℝ) (F : Config4 L (2 * M) → ℝ) : ℝ :=
  (wilsonOpenPartition4 L M β)⁻¹ * ∫ U, F U * wilsonOpenWeight4 β U ∂configHaar4 L (2 * M)

lemma continuous_wilsonOpenAction4 {L M : ℕ} [NeZero L] [NeZero (2 * M)] (β : ℝ) :
    Continuous (wilsonOpenAction4 (L := L) (M := M) β) := by
  unfold wilsonOpenAction4
  refine continuous_const.mul (continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun p _ => ?_)
  split_ifs
  · exact SU2.continuous_normTrace.comp (continuous_plaquetteHol4 x p.1 p.2)
  · exact continuous_const

lemma wilsonOpenPartition4_pos (L M : ℕ) [NeZero L] [NeZero (2 * M)] (β : ℝ) :
    0 < wilsonOpenPartition4 L M β := by
  unfold wilsonOpenPartition4 wilsonOpenWeight4
  have hcont : Continuous (fun U : Config4 L (2 * M) => Real.exp (wilsonOpenAction4 β U)) :=
    Real.continuous_exp.comp (continuous_wilsonOpenAction4 β)
  obtain ⟨U₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  have hint : Integrable (fun U : Config4 L (2 * M) => Real.exp (wilsonOpenAction4 β U))
      (configHaar4 L (2 * M)) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmono : ∫ _U : Config4 L (2 * M), Real.exp (wilsonOpenAction4 β U₀) ∂configHaar4 L (2 * M) ≤
      ∫ U : Config4 L (2 * M), Real.exp (wilsonOpenAction4 β U) ∂configHaar4 L (2 * M) :=
    integral_mono (integrable_const _) hint fun U => hmin (Set.mem_univ U)
  have hconst : ∫ _U : Config4 L (2 * M), Real.exp (wilsonOpenAction4 β U₀)
      ∂configHaar4 L (2 * M) = Real.exp (wilsonOpenAction4 β U₀) := by simp
  linarith [Real.exp_pos (wilsonOpenAction4 β U₀)]

def isOpenUpperLink {L M : ℕ} (e : Link4 L (2 * M)) : Prop :=
  (e.2.val < 3 ∧ M ≤ e.1.2.2.2.val) ∨
  (¬e.2.val < 3 ∧ M ≤ e.1.2.2.2.val ∧ e.1.2.2.2.val < 2 * M - 1)

def isOpenLowerLink {L M : ℕ} (e : Link4 L (2 * M)) : Prop :=
  (e.2.val < 3 ∧ e.1.2.2.2.val < M) ∨
  (¬e.2.val < 3 ∧ e.1.2.2.2.val + 1 < M)

instance decidable_isOpenUpperLink {L M : ℕ} : DecidablePred (isOpenUpperLink (L := L) (M := M)) :=
  fun _ => by unfold isOpenUpperLink; infer_instance

instance decidable_isOpenLowerLink {L M : ℕ} : DecidablePred (isOpenLowerLink (L := L) (M := M)) :=
  fun _ => by unfold isOpenLowerLink; infer_instance

def wilsonOpenAction4Upper {L M : ℕ} [NeZero L] [NeZero (2 * M)]
    (β : ℝ) (U : Config4 L (2 * M)) : ℝ :=
  β * ∑ x : Site4 L (2 * M), ∑ p ∈ plaqPairs4,
    if (p.2.val < 3 ∧ M ≤ x.2.2.2.val) ∨
        (¬p.2.val < 3 ∧ M ≤ x.2.2.2.val ∧ x.2.2.2.val < 2 * M - 1) then
      SU2.normTrace (plaquetteHol4 U x p.1 p.2)
    else 0

def wilsonOpenAction4Cross {L M : ℕ} [NeZero L] (hM : 1 ≤ M) [NeZero (2 * M)]
    (β : ℝ) (U : Config4 L (2 * M)) : ℝ :=
  β * ∑ s : Fin L × Fin L × Fin L, ∑ μ : Fin 3,
    SU2.normTrace (plaquetteHol4 U (s.1, s.2.1, s.2.2, ⟨M - 1, by omega⟩) ⟨μ.val, by omega⟩ 3)

lemma continuous_wilsonOpenAction4Upper {L M : ℕ} [NeZero L] [NeZero (2 * M)] (β : ℝ) :
    Continuous (wilsonOpenAction4Upper (L := L) (M := M) β) := by
  unfold wilsonOpenAction4Upper
  refine continuous_const.mul (continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun p _ => ?_)
  split_ifs
  · exact SU2.continuous_normTrace.comp (continuous_plaquetteHol4 x p.1 p.2)
  · exact continuous_const

lemma wilsonOpenAction4Upper_dep {L M : ℕ} [NeZero L] [NeZero (2 * M)] (β : ℝ)
    (U V : Config4 L (2 * M))
    (hUV : ∀ e, isOpenUpperLink e → U e = V e) :
    wilsonOpenAction4Upper β U = wilsonOpenAction4Upper β V := by
  unfold wilsonOpenAction4Upper
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun ⟨μ, ν⟩ hp => ?_
  have hlt : μ < ν := (Finset.mem_filter.mp hp).2
  have hμ : μ.val < 3 := by have := ν.isLt; have : μ.val < ν.val := hlt; omega
  have hst_spatial : ∀ (y : Site4 L (2 * M)) (α : Fin 4), α.val < 3 →
      (stepSite4 y α).2.2.2 = y.2.2.2 := fun y α hα => by
    fin_cases α
    · rfl
    · rfl
    · rfl
    · exact absurd hα (by decide)
  split_ifs with hc
  · rcases hc with ⟨hν, hge⟩ | ⟨hν, hge, hlt2⟩
    · have h1 : isOpenUpperLink (x, μ) := Or.inl ⟨hμ, hge⟩
      have h2 : isOpenUpperLink (stepSite4 x μ, ν) :=
        Or.inl ⟨hν, by rw [hst_spatial x μ hμ]; exact hge⟩
      have h3 : isOpenUpperLink (stepSite4 x ν, μ) :=
        Or.inl ⟨hμ, by rw [hst_spatial x ν hν]; exact hge⟩
      have h4 : isOpenUpperLink (x, ν) := Or.inl ⟨hν, hge⟩
      simp only [plaquetteHol4, hUV _ h1, hUV _ h2, hUV _ h3, hUV _ h4]
    · dsimp only at hν
      have hν3 : ν = 3 := Fin.ext (by have := ν.isLt; omega)
      subst hν3
      have hxt := x.2.2.2.isLt
      have hx3_ge : M ≤ (stepSite4 x 3).2.2.2.val := by
        change M ≤ (x.2.2.2.val + 1) % (2 * M)
        rw [Nat.mod_eq_of_lt (by omega : x.2.2.2.val + 1 < 2 * M)]
        omega
      have h3 : ¬((3 : Fin 4).val < 3) := by decide
      have h1 : isOpenUpperLink (x, μ) := Or.inl ⟨hμ, hge⟩
      have h2 : isOpenUpperLink (stepSite4 x μ, 3) :=
        Or.inr ⟨h3, by rw [hst_spatial x μ hμ]; exact hge,
          by rw [hst_spatial x μ hμ]; exact hlt2⟩
      have h3' : isOpenUpperLink (stepSite4 x 3, μ) := Or.inl ⟨hμ, hx3_ge⟩
      have h4 : isOpenUpperLink (x, 3) := Or.inr ⟨h3, hge, hlt2⟩
      simp only [plaquetteHol4, hUV _ h1, hUV _ h2, hUV _ h3', hUV _ h4]
  · rfl

lemma wilsonOpenAction4_split {L M : ℕ} [NeZero L] (hM : 1 ≤ M) [NeZero (2 * M)]
    (β : ℝ) (U : Config4 L (2 * M)) :
    wilsonOpenAction4 β U =
      wilsonOpenAction4Upper β U +
      wilsonOpenAction4Upper β (thetaLinkPlane hM U) +
      wilsonOpenAction4Cross hM β U := by
  unfold wilsonOpenAction4 wilsonOpenAction4Upper wilsonOpenAction4Cross
  rw [← mul_add, ← mul_add]
  congr 1
  have hcross_eq :
      (∑ s : Fin L × Fin L × Fin L, ∑ μ : Fin 3,
        SU2.normTrace (plaquetteHol4 U (s.1, s.2.1, s.2.2, ⟨M - 1, by omega⟩)
          ⟨μ.val, by omega⟩ 3)) =
      ∑ p ∈ plaqPairs4, ∑ x : Site4 L (2 * M),
        if ¬p.2.val < 3 ∧ x.2.2.2.val = M - 1 then
          SU2.normTrace (plaquetteHol4 U x p.1 p.2)
        else 0 := by
    have hinner : ∀ (μ : Fin 4),
        (∑ x : Site4 L (2 * M),
          if x.2.2.2.val = M - 1 then SU2.normTrace (plaquetteHol4 U x μ 3) else 0) =
        ∑ s : Fin L × Fin L × Fin L,
          SU2.normTrace (plaquetteHol4 U (s.1, s.2.1, s.2.2, ⟨M - 1, by omega⟩) μ 3) := by
      intro μ
      let tM : Fin (2 * M) := ⟨M - 1, by omega⟩
      have hif : ∀ x : Site4 L (2 * M),
          (if x.2.2.2.val = M - 1 then SU2.normTrace (plaquetteHol4 U x μ 3) else 0) =
          if x.2.2.2 = tM then SU2.normTrace (plaquetteHol4 U x μ 3) else 0 := fun x =>
        if_congr ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩ rfl rfl
      simp_rw [hif]
      rw [Fintype.sum_prod_type]
      conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_prod_type]
      conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp [Finset.sum_ite_eq', tM]
    have hplaq_list : plaqPairs4 =
        {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
    rw [hplaq_list]
    have hm1 : ((0, 1) : Fin 4 × Fin 4) ∉ ({(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} : Finset _) := by decide
    have hm2 : ((0, 2) : Fin 4 × Fin 4) ∉ ({(0, 3), (1, 2), (1, 3), (2, 3)} : Finset _) := by decide
    have hm3 : ((0, 3) : Fin 4 × Fin 4) ∉ ({(1, 2), (1, 3), (2, 3)} : Finset _) := by decide
    have hm4 : ((1, 2) : Fin 4 × Fin 4) ∉ ({(1, 3), (2, 3)} : Finset _) := by decide
    have hm5 : ((1, 3) : Fin 4 × Fin 4) ∉ ({(2, 3)} : Finset _) := by decide
    rw [Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_insert hm3,
      Finset.sum_insert hm4, Finset.sum_insert hm5, Finset.sum_singleton]
    have h01 : ((1 : Fin 4).val < 3) := by decide
    have h02 : ((2 : Fin 4).val < 3) := by decide
    have h03 : ¬((3 : Fin 4).val < 3) := by decide
    simp only [h01, h02, h03, not_true_eq_false, not_false_eq_true, false_and, true_and,
      ↓reduceIte, Finset.sum_const_zero, zero_add, hinner]
    rw [Finset.sum_comm, Fin.sum_univ_three]
    have hfin0 : (⟨(0 : Fin 3).val, by omega⟩ : Fin 4) = 0 := rfl
    have hfin1 : (⟨(1 : Fin 3).val, by omega⟩ : Fin 4) = 1 := rfl
    have hfin2 : (⟨(2 : Fin 3).val, by omega⟩ : Fin 4) = 2 := rfl
    simp only [hfin0, hfin1, hfin2, add_assoc]
  rw [hcross_eq, Finset.sum_comm]
  conv_rhs =>
    arg 1
    arg 1; rw [Finset.sum_comm]
  conv_rhs =>
    arg 1
    arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨μ, ν⟩ hp => ?_
  have hlt : μ < ν := (Finset.mem_filter.mp hp).2
  have hμ : μ.val < 3 := by have := ν.isLt; have : μ.val < ν.val := hlt; omega
  by_cases hν : ν.val < 3
  · simp only [hν, true_or, true_and, not_true_eq_false, false_and, or_false, ↓reduceIte,
      Finset.sum_const_zero, add_zero]
    let eS : Site4 L (2 * M) ≃ Site4 L (2 * M) :=
      { toFun := siteTimeReflect (thetaLinkTime hM)
        invFun := siteTimeReflect (thetaLinkTime hM)
        left_inv := siteTimeReflect_involutive (thetaLinkTime_involutive hM)
        right_inv := siteTimeReflect_involutive (thetaLinkTime_involutive hM) }
    have hre : (∑ x : Site4 L (2 * M),
        if M ≤ x.2.2.2.val then
          SU2.normTrace (plaquetteHol4 (thetaLinkPlane hM U) x μ ν)
        else 0) =
      ∑ y : Site4 L (2 * M),
        if y.2.2.2.val < M then
          SU2.normTrace (plaquetteHol4 U y μ ν)
        else 0 := by
      simp_rw [thetaLinkPlane, plaquetteHol4_linkTimeReflect_spatial (thetaLinkTime hM) U _ hμ hν]
      rw [← eS.symm.sum_comp]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hy : eS (eS.symm y) = y := eS.apply_symm_apply y
      have hyt := y.2.2.2.isLt
      have hval : (eS.symm y).2.2.2.val = 2 * M - 1 - y.2.2.2.val := rfl
      rw [show siteTimeReflect (thetaLinkTime hM) (eS.symm y) = y from hy, hval]
      have hiff : M ≤ 2 * M - 1 - y.2.2.2.val ↔ y.2.2.2.val < M := by omega
      simp [hiff]
    rw [hre, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hge : M ≤ x.2.2.2.val
    · have hnlt : ¬x.2.2.2.val < M := by omega
      simp [hge, hnlt]
    · have hltM : x.2.2.2.val < M := by omega
      simp [hge, hltM]
  · have hν3 : ν = 3 := Fin.ext (by have := ν.isLt; omega)
    subst hν3
    simp only [hν, false_or, false_and, not_false_eq_true, true_and]
    let eT : Site4 L (2 * M) ≃ Site4 L (2 * M) :=
      { toFun := fun x => siteTimeReflect (thetaLinkTime hM) (stepSite4 x 3)
        invFun := fun x => siteTimeReflect (thetaLinkTime hM) (stepSite4 x 3)
        left_inv := fun x => by
          dsimp only
          rw [stepSite4_siteTimeReflect_step3 (thetaLinkTime_step hM),
            siteTimeReflect_involutive (thetaLinkTime_involutive hM)]
        right_inv := fun x => by
          dsimp only
          rw [stepSite4_siteTimeReflect_step3 (thetaLinkTime_step hM),
            siteTimeReflect_involutive (thetaLinkTime_involutive hM)] }
    have hre : (∑ x : Site4 L (2 * M),
        if M ≤ x.2.2.2.val ∧ x.2.2.2.val < 2 * M - 1 then
          SU2.normTrace (plaquetteHol4 (thetaLinkPlane hM U) x μ 3)
        else 0) =
      ∑ y : Site4 L (2 * M),
        if y.2.2.2.val + 1 < M then
          SU2.normTrace (plaquetteHol4 U y μ 3)
        else 0 := by
      simp_rw [thetaLinkPlane,
        normTrace_plaquetteHol4_linkTimeReflect_temporal (thetaLinkTime_step hM) U _ hμ]
      rw [← eT.symm.sum_comp]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hy : eT (eT.symm y) = y := eT.apply_symm_apply y
      have hyt := y.2.2.2.isLt
      have hval : (eT.symm y).2.2.2.val = 2 * M - 1 - (y.2.2.2.val + 1) % (2 * M) := rfl
      rw [show siteTimeReflect (thetaLinkTime hM) (stepSite4 (eT.symm y) 3) = y from hy, hval]
      have hiff : (M ≤ 2 * M - 1 - (y.2.2.2.val + 1) % (2 * M) ∧
          2 * M - 1 - (y.2.2.2.val + 1) % (2 * M) < 2 * M - 1) ↔ y.2.2.2.val + 1 < M := by
        by_cases hlast : y.2.2.2.val + 1 = 2 * M
        · rw [hlast, Nat.mod_self, Nat.sub_zero]; omega
        · rw [Nat.mod_eq_of_lt (by omega : y.2.2.2.val + 1 < 2 * M)]; omega
      exact if_congr hiff rfl rfl
    rw [hre, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hxt := x.2.2.2.isLt
    split_ifs <;> first | ring1 | (exfalso; omega)

theorem wilson4D_link_reflection_positive (L M : ℕ) [NeZero L] (hM : 1 ≤ M) [NeZero (2 * M)]
    {β : ℝ} (hβ : 0 ≤ β) {F : Config4 L (2 * M) → ℝ}
    (hF_meas : Measurable F)
    (hF_bd : ∃ C : ℝ, ∀ U, |F U| ≤ C)
    (hF_dep : ∀ U V, (∀ e, isOpenUpperLink e → U e = V e) → F U = F V)
    (hF_ginv : ∀ (g : Site4 L (2 * M) → SU2) (U : Config4 L (2 * M)),
      F (gaugeTransform4 g U) = F U) :
    0 ≤ wilsonOpenExpect4 L M β (fun U => F U * F (thetaLinkPlane hM U)) := by
  unfold wilsonOpenExpect4
  refine mul_nonneg (inv_nonneg.mpr (wilsonOpenPartition4_pos L M β).le) ?_

  let Vsite : Config4 L (2 * M) → Site4 L (2 * M) → SU2 :=
    fun U x => U ((x.1, x.2.1, x.2.2.1, ⟨M - 1, by omega⟩), 3)
  let aTri : Config4 L (2 * M) → Link4 L (2 * M) → SU2 := fun U e => Vsite U e.1
  let bTri : Config4 L (2 * M) → Link4 L (2 * M) → SU2 := fun U e => (Vsite U (stepSite4 e.1 e.2))⁻¹
  have hcross_not_lower : ∀ s : Fin L × Fin L × Fin L,
      ¬isOpenLowerLink (L := L) (M := M) ((s.1, s.2.1, s.2.2, ⟨M - 1, by omega⟩), 3) := by
    intro s h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact absurd h1 (show ¬((3 : Fin 4).val < 3) by decide)
    · dsimp only at h2; omega
  have ha_meas : ∀ e, Measurable (fun U : Config4 L (2 * M) => aTri U e) :=
    fun e => measurable_pi_apply _
  have hb_meas : ∀ e, Measurable (fun U : Config4 L (2 * M) => bTri U e) :=
    fun e => continuous_inv.measurable.comp (measurable_pi_apply _)
  have ha_dep : ∀ U V, (∀ e, ¬isOpenLowerLink e → U e = V e) → aTri U = aTri V := by
    intro U V hUV; funext e
    exact hUV _ (hcross_not_lower (e.1.1, e.1.2.1, e.1.2.2.1))
  have hb_dep : ∀ U V, (∀ e, ¬isOpenLowerLink e → U e = V e) → bTri U = bTri V := by
    intro U V hUV; funext e; dsimp only [bTri, Vsite]
    rw [hUV _ (hcross_not_lower ((stepSite4 e.1 e.2).1, (stepSite4 e.1 e.2).2.1,
      (stepSite4 e.1 e.2).2.2.1))]
  let Ψ := piTriangularEquiv isOpenLowerLink aTri bTri ha_meas hb_meas ha_dep hb_dep
  have hΨ_mp : MeasurePreserving Ψ (configHaar4 L (2 * M)) (configHaar4 L (2 * M)) :=
    measurePreserving_piTriangularEquiv isOpenLowerLink aTri bTri ha_meas hb_meas ha_dep hb_dep
  have hdisjUL : ∀ e : Link4 L (2 * M), ¬(isOpenUpperLink e ∧ isOpenLowerLink e) := by
    intro e ⟨hu, hl⟩
    unfold isOpenUpperLink at hu
    unfold isOpenLowerLink at hl
    omega
  have hΨ_upper : ∀ U e, isOpenUpperLink e → Ψ U e = U e := by
    intro U e hu
    have hnl : ¬isOpenLowerLink e := fun hl => hdisjUL e ⟨hu, hl⟩
    simp [Ψ, piTriangularEquiv, hnl]
  have hΨ_lower : ∀ U e, isOpenLowerLink e → Ψ U e = gaugeTransform4 (Vsite U) U e := by
    intro U e hl
    simp [Ψ, piTriangularEquiv, gaugeTransform4, aTri, bTri, hl]
  have hΨ_theta_upper : ∀ U e, isOpenUpperLink e →
      thetaLinkPlane hM (Ψ U) e = thetaLinkPlane hM (gaugeTransform4 (Vsite U) U) e := by
    intro U ⟨x, μ⟩ hu
    by_cases hμ : μ.val < 3
    · have hge : M ≤ x.2.2.2.val := by unfold isOpenUpperLink at hu; dsimp only at hu; omega
      have hlt := x.2.2.2.isLt
      have hl : isOpenLowerLink (siteTimeReflect (thetaLinkTime hM) x, μ) := by
        left; refine ⟨hμ, ?_⟩; change 2 * M - 1 - x.2.2.2.val < M; omega
      simp only [thetaLinkPlane, linkTimeReflect, hμ, ↓reduceIte, hΨ_lower U _ hl]
    · have hμ3 : μ = 3 := Fin.ext (by omega)
      subst hμ3
      have h3 : ¬((3 : Fin 4).val < 3) := by decide
      have hbd : M ≤ x.2.2.2.val ∧ x.2.2.2.val < 2 * M - 1 := by
        unfold isOpenUpperLink at hu; dsimp only at hu; omega
      have hl : isOpenLowerLink (siteTimeReflect (thetaLinkTime hM) (stepSite4 x 3), 3) := by
        right; refine ⟨h3, ?_⟩
        change 2 * M - 1 - (x.2.2.2.val + 1) % (2 * M) + 1 < M
        rw [Nat.mod_eq_of_lt (by omega : x.2.2.2.val + 1 < 2 * M)]; omega
      simp only [thetaLinkPlane, linkTimeReflect, h3, ↓reduceIte, hΨ_lower U _ hl]
  have hΨ_F : ∀ U, F (Ψ U) = F U := fun U => hF_dep _ _ (hΨ_upper U)
  have hΨ_Ftheta : ∀ U, F (thetaLinkPlane hM (Ψ U)) = F (thetaLinkPlane hM U) := by
    intro U
    rw [hF_dep _ _ (hΨ_theta_upper U), thetaLinkPlane,
      linkTimeReflect_gaugeTransform (thetaLinkTime_step hM), hF_ginv]
  have hΨ_Spos : ∀ U, wilsonOpenAction4Upper β (Ψ U) = wilsonOpenAction4Upper β U :=
    fun U => wilsonOpenAction4Upper_dep β _ _ (hΨ_upper U)
  have hΨ_Sneg : ∀ U, wilsonOpenAction4Upper β (thetaLinkPlane hM (Ψ U)) =
      wilsonOpenAction4Upper β (thetaLinkPlane hM U) := by
    intro U
    rw [wilsonOpenAction4Upper_dep β _ _ (hΨ_theta_upper U)]
    unfold wilsonOpenAction4Upper
    congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => ?_
    split_ifs
    · rw [thetaLinkPlane, linkTimeReflect_gaugeTransform (thetaLinkTime_step hM),
        plaquetteHol4_gaugeTransform, SU2.normTrace_conj]
    · rfl
  have hΨ_cross : ∀ U, wilsonOpenAction4Cross hM β (Ψ U) =
      β * ∑ s : Fin L × Fin L × Fin L, ∑ μ : Fin 3,
        SU2.inner
          (U ((s.1, s.2.1, s.2.2, ⟨M - 1, by omega⟩), ⟨μ.val, by omega⟩))
          (U ((s.1, s.2.1, s.2.2, ⟨M, by omega⟩), ⟨μ.val, by omega⟩)) := by
    intro U
    unfold wilsonOpenAction4Cross
    congr 1
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun μ _ => ?_
    let x : Site4 L (2 * M) := (s.1, s.2.1, s.2.2, ⟨M - 1, by omega⟩)
    let μ4 : Fin 4 := ⟨μ.val, by omega⟩
    have hμ4 : μ4.val < 3 := μ.isLt
    have hxμ_time : (stepSite4 x μ4).2.2.2 = ⟨M - 1, by omega⟩ := by
      fin_cases μ <;> rfl
    have hx3 : stepSite4 x 3 = (s.1, s.2.1, s.2.2, ⟨M, by omega⟩) := by
      apply Prod.ext; rfl; apply Prod.ext; rfl; apply Prod.ext; rfl
      apply Fin.ext
      change (M - 1 + 1) % (2 * M) = M
      rw [show M - 1 + 1 = M by omega, Nat.mod_eq_of_lt (by omega)]
    have hl1 : isOpenLowerLink (x, μ4) := Or.inl ⟨hμ4, by change M - 1 < M; omega⟩
    have hnl2 : ¬isOpenLowerLink (stepSite4 x μ4, 3) := by
      intro h
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd h1 (show ¬((3 : Fin 4).val < 3) by decide)
      · dsimp only at h2; rw [hxμ_time] at h2; change (M - 1) + 1 < M at h2; omega
    have hu3 : isOpenUpperLink (stepSite4 x 3, μ4) := by
      left; refine ⟨hμ4, ?_⟩; rw [hx3]
    have hnl4 : ¬isOpenLowerLink (x, 3) := hcross_not_lower s
    have he1 : Ψ U (x, μ4) = Vsite U x * U (x, μ4) * (Vsite U (stepSite4 x μ4))⁻¹ := by
      simp [Ψ, piTriangularEquiv, aTri, bTri, hl1]
    have he2 : Ψ U (stepSite4 x μ4, 3) = Vsite U (stepSite4 x μ4) := by
      have hst : (stepSite4 x μ4, (3 : Fin 4)) =
          (((stepSite4 x μ4).1, (stepSite4 x μ4).2.1, (stepSite4 x μ4).2.2.1,
            ⟨M - 1, by omega⟩), 3) := by
        apply Prod.ext
        · rcases h : stepSite4 x μ4 with ⟨a0, a1, a2, a3⟩
          have ha3 : a3 = ⟨M - 1, by omega⟩ := by rw [← hxμ_time, h]
          subst ha3; rfl
        · rfl
      change (if isOpenLowerLink (stepSite4 x μ4, 3) then _ else U (stepSite4 x μ4, 3)) = _
      simp only [hnl2, ↓reduceIte, Vsite]
      exact congrArg U hst
    have he3 : Ψ U (stepSite4 x 3, μ4) = U (stepSite4 x 3, μ4) := hΨ_upper U _ hu3
    have he4 : Ψ U (x, 3) = Vsite U x := by
      change (if isOpenLowerLink (x, 3) then _ else U (x, 3)) = _
      simp only [hnl4, ↓reduceIte, Vsite, x]
    have hhol : plaquetteHol4 (Ψ U) x μ4 3 =
        Vsite U x * (U (x, μ4) * (U (stepSite4 x 3, μ4))⁻¹) * (Vsite U x)⁻¹ := by
      simp only [plaquetteHol4, he1, he2, he3, he4]
      group
    rw [hhol, SU2.normTrace_conj, SU2.normTrace_mul_inv, hx3]

  rw [← hΨ_mp.integral_comp' (fun U => F U * F (thetaLinkPlane hM U) * wilsonOpenWeight4 β U)]

  let J := (Fin L × Fin L × Fin L) × Fin 3 × Fin 4
  let bFeat : J → Config4 L (2 * M) → ℝ :=
    fun j U => (U ((j.1.1, j.1.2.1, j.1.2.2, ⟨M, by omega⟩), ⟨j.2.1.val, by omega⟩)).1 j.2.2
  have hbFeat_theta : ∀ (j : J) (U : Config4 L (2 * M)),
      bFeat j (thetaLinkPlane hM U) =
        (U ((j.1.1, j.1.2.1, j.1.2.2, ⟨M - 1, by omega⟩), ⟨j.2.1.val, by omega⟩)).1 j.2.2 := by
    intro ⟨⟨s0, s1, s2⟩, μ, c⟩ U
    have hμ : (⟨μ.val, by omega⟩ : Fin 4).val < 3 := μ.isLt
    have htime : thetaLinkTime hM ⟨M, by omega⟩ = ⟨M - 1, by omega⟩ := by
      apply Fin.ext; change 2 * M - 1 - M = M - 1; omega
    simp [bFeat, thetaLinkPlane, linkTimeReflect, siteTimeReflect, hμ, htime]
  have hcross_inner : ∀ U : Config4 L (2 * M),
      wilsonOpenAction4Cross hM β (Ψ U) =
        β * ∑ j : J, bFeat j (thetaLinkPlane hM U) * bFeat j U := by
    intro U
    rw [hΨ_cross U]
    congr 1
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp_rw [hbFeat_theta, bFeat]
    unfold SU2.inner
    rw [Fin.sum_univ_four]
  let baseG : Config4 L (2 * M) → ℝ := fun U => F U * Real.exp (wilsonOpenAction4Upper β U)
  have hintegrand :
      (fun U => F (Ψ U) * F (thetaLinkPlane hM (Ψ U)) * wilsonOpenWeight4 β (Ψ U)) =
      fun U => ∑' k : ℕ,
        (β ^ k / (Nat.factorial k : ℝ)) *
          ((baseG U * baseG (thetaLinkPlane hM U)) *
            (∑ j : J, bFeat j (thetaLinkPlane hM U) * bFeat j U) ^ k) := by
    funext U
    simp only [hΨ_F, hΨ_Ftheta, wilsonOpenWeight4, wilsonOpenAction4_split hM β (Ψ U),
      hΨ_Spos, hΨ_Sneg, hcross_inner, Real.exp_add]
    have hexp : Real.exp (β * ∑ j : J, bFeat j (thetaLinkPlane hM U) * bFeat j U) =
        ∑' k : ℕ, (β * ∑ j : J, bFeat j (thetaLinkPlane hM U) * bFeat j U) ^ k /
          (Nat.factorial k : ℝ) := by
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq.symm
    rw [hexp, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    simp only [baseG, mul_pow]
    ring
  rw [hintegrand]

  rcases hF_bd with ⟨C, hC⟩
  have hcontS : Continuous (fun U : Config4 L (2 * M) => Real.exp (wilsonOpenAction4Upper β U)) :=
    Real.continuous_exp.comp (continuous_wilsonOpenAction4Upper β)
  obtain ⟨U₀, _, hmaxS⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcontS.continuousOn
  set M_G : ℝ := max C 0 * Real.exp (wilsonOpenAction4Upper β U₀)
  have hM_G_nn : 0 ≤ M_G := mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
  have hbaseG_bd : ∀ U, |baseG U| ≤ M_G := fun U => by
    dsimp only [baseG]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul ((hC U).trans (le_max_left _ _)) (hmaxS (Set.mem_univ U))
      (Real.exp_pos _).le (le_max_right _ _)
  have hsumJ_bd : ∀ U : Config4 L (2 * M),
      |∑ j : J, bFeat j (thetaLinkPlane hM U) * bFeat j U| ≤ (Fintype.card J : ℝ) := by
    intro U
    calc
      |∑ j : J, bFeat j (thetaLinkPlane hM U) * bFeat j U|
          ≤ ∑ j : J, |bFeat j (thetaLinkPlane hM U) * bFeat j U| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : J, (1 : ℝ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            calc
              |bFeat j (thetaLinkPlane hM U)| * |bFeat j U| ≤ 1 * 1 :=
                mul_le_mul (SU2.abs_coord_le_one _ _) (SU2.abs_coord_le_one _ _)
                  (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
      _ = (Fintype.card J : ℝ) := by simp
  have hθ_meas : Measurable (thetaLinkPlane (L := L) hM) :=
    (linkTimeReflectEquiv (thetaLinkTime hM) (thetaLinkTime_involutive hM)
      (thetaLinkTime_step hM)).measurable
  have hbaseG_meas : Measurable baseG :=
    hF_meas.mul hcontS.measurable
  have hbFeat_meas : ∀ j : J, Measurable (bFeat j) := fun j =>
    (continuous_su2_coord j.2.2).measurable.comp (measurable_pi_apply _)
  let term : ℕ → Config4 L (2 * M) → ℝ := fun k U =>
    (β ^ k / (Nat.factorial k : ℝ)) *
      ((baseG U * baseG (thetaLinkPlane hM U)) *
        (∑ j : J, bFeat j (thetaLinkPlane hM U) * bFeat j U) ^ k)
  have hterm_meas : ∀ k, Measurable (term k) := fun k => by
    refine measurable_const.mul ((hbaseG_meas.mul (hbaseG_meas.comp hθ_meas)).mul ?_)
    refine (Finset.measurable_sum _ fun j _ =>
      ((hbFeat_meas j).comp hθ_meas).mul (hbFeat_meas j)).pow_const k
  have hterm_bd : ∀ k U, ‖term k U‖ ≤
      M_G ^ 2 * ((β * (Fintype.card J : ℝ)) ^ k / (Nat.factorial k : ℝ)) := by
    intro k U
    rw [Real.norm_eq_abs]
    dsimp only [term]
    have hfac : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
    rw [abs_mul, abs_div, abs_of_nonneg (pow_nonneg hβ k), abs_of_pos hfac,
      abs_mul, abs_mul, abs_pow]
    have h1 : |baseG U| * |baseG (thetaLinkPlane hM U)| ≤ M_G ^ 2 := by
      rw [sq]
      exact mul_le_mul (hbaseG_bd U) (hbaseG_bd _) (abs_nonneg _) hM_G_nn
    have h2 : |∑ j : J, bFeat j (thetaLinkPlane hM U) * bFeat j U| ^ k ≤
        (Fintype.card J : ℝ) ^ k :=
      pow_le_pow_left₀ (abs_nonneg _) (hsumJ_bd U) k
    have h3 : (|baseG U| * |baseG (thetaLinkPlane hM U)|) *
        |∑ j : J, bFeat j (thetaLinkPlane hM U) * bFeat j U| ^ k ≤
        M_G ^ 2 * (Fintype.card J : ℝ) ^ k :=
      mul_le_mul h1 h2 (pow_nonneg (abs_nonneg _) k) (sq_nonneg M_G)
    calc
      β ^ k / (Nat.factorial k : ℝ) *
          ((|baseG U| * |baseG (thetaLinkPlane hM U)|) *
            |∑ j : J, bFeat j (thetaLinkPlane hM U) * bFeat j U| ^ k)
          ≤ β ^ k / (Nat.factorial k : ℝ) * (M_G ^ 2 * (Fintype.card J : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left h3 (div_nonneg (pow_nonneg hβ k) hfac.le)
      _ = M_G ^ 2 * ((β * (Fintype.card J : ℝ)) ^ k / (Nat.factorial k : ℝ)) := by
            rw [mul_pow]; ring
  have hterm_int : ∀ k, Integrable (term k) (configHaar4 L (2 * M)) := fun k =>
    Integrable.of_bound (hterm_meas k).aestronglyMeasurable
      (M_G ^ 2 * ((β * (Fintype.card J : ℝ)) ^ k / (Nat.factorial k : ℝ)))
      (ae_of_all _ (hterm_bd k))
  have hterm_sum : Summable (fun k => ∫ U, ‖term k U‖ ∂configHaar4 L (2 * M)) := by
    have hdom : Summable (fun k : ℕ =>
        M_G ^ 2 * ((β * (Fintype.card J : ℝ)) ^ k / (Nat.factorial k : ℝ))) :=
      (NormedSpace.expSeries_div_hasSum_exp (β * (Fintype.card J : ℝ))).summable.mul_left (M_G ^ 2)
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_) hdom
    calc
      ∫ U, ‖term k U‖ ∂configHaar4 L (2 * M)
          ≤ ∫ _U, (M_G ^ 2 * ((β * (Fintype.card J : ℝ)) ^ k / (Nat.factorial k : ℝ)))
              ∂configHaar4 L (2 * M) :=
            integral_mono (hterm_int k).norm (integrable_const _) (hterm_bd k)
      _ = M_G ^ 2 * ((β * (Fintype.card J : ℝ)) ^ k / (Nat.factorial k : ℝ)) := by simp
  change 0 ≤ ∫ U, ∑' k, term k U ∂configHaar4 L (2 * M)
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hterm_int hterm_sum]
  refine tsum_nonneg fun k => ?_

  dsimp only [term]
  rw [integral_const_mul]
  refine mul_nonneg (div_nonneg (pow_nonneg hβ k) (by positivity)) ?_
  have hpow : ∀ U : Config4 L (2 * M),
      (baseG U * baseG (thetaLinkPlane hM U)) *
        (∑ j : J, bFeat j (thetaLinkPlane hM U) * bFeat j U) ^ k =
      ∑ α : Fin k → J,
        (baseG U * ∏ r : Fin k, bFeat (α r) U) *
          (baseG (thetaLinkPlane hM U) * ∏ r : Fin k, bFeat (α r) (thetaLinkPlane hM U)) := by
    intro U
    rw [Fintype.sum_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  simp_rw [hpow]

  let σ : { e : Link4 L (2 * M) // isOpenUpperLink e } ≃
      { e : Link4 L (2 * M) // isOpenLowerLink e } :=
    { toFun := fun ⟨e, he⟩ =>
        ⟨if e.2.val < 3 then (siteTimeReflect (thetaLinkTime hM) e.1, e.2)
          else (siteTimeReflect (thetaLinkTime hM) (stepSite4 e.1 3), 3), by
          by_cases hμ : e.2.val < 3
          · simp only [hμ, ↓reduceIte]; left; refine ⟨hμ, ?_⟩
            unfold isOpenUpperLink at he
            have hge : M ≤ e.1.2.2.2.val := by omega
            change 2 * M - 1 - e.1.2.2.2.val < M; omega
          · simp only [hμ, ↓reduceIte]; right; refine ⟨by simp, ?_⟩
            unfold isOpenUpperLink at he
            have hbd : M ≤ e.1.2.2.2.val ∧ e.1.2.2.2.val < 2 * M - 1 := by omega
            change 2 * M - 1 - (e.1.2.2.2.val + 1) % (2 * M) + 1 < M
            rw [Nat.mod_eq_of_lt (by omega : e.1.2.2.2.val + 1 < 2 * M)]; omega⟩
      invFun := fun ⟨e, he⟩ =>
        ⟨if e.2.val < 3 then (siteTimeReflect (thetaLinkTime hM) e.1, e.2)
          else (siteTimeReflect (thetaLinkTime hM) (stepSite4 e.1 3), 3), by
          by_cases hμ : e.2.val < 3
          · simp only [hμ, ↓reduceIte]; left; refine ⟨hμ, ?_⟩
            unfold isOpenLowerLink at he
            have hlt : e.1.2.2.2.val < M := by omega
            change M ≤ 2 * M - 1 - e.1.2.2.2.val; omega
          · simp only [hμ, ↓reduceIte]; right; refine ⟨by simp, ?_⟩
            unfold isOpenLowerLink at he
            have hlt : e.1.2.2.2.val + 1 < M := by omega
            change M ≤ 2 * M - 1 - (e.1.2.2.2.val + 1) % (2 * M) ∧
              2 * M - 1 - (e.1.2.2.2.val + 1) % (2 * M) < 2 * M - 1
            rw [Nat.mod_eq_of_lt (by omega : e.1.2.2.2.val + 1 < 2 * M)]; omega⟩
      left_inv := fun ⟨⟨x, μ⟩, _⟩ => by
        apply Subtype.ext
        by_cases hμ : μ.val < 3
        · simp [hμ, siteTimeReflect_involutive (thetaLinkTime_involutive hM)]
        · have hμ3 : μ = 3 := Fin.ext (by omega); subst hμ3
          simp [stepSite4_siteTimeReflect_step3 (thetaLinkTime_step hM),
            siteTimeReflect_involutive (thetaLinkTime_involutive hM)]
      right_inv := fun ⟨⟨x, μ⟩, _⟩ => by
        apply Subtype.ext
        by_cases hμ : μ.val < 3
        · simp [hμ, siteTimeReflect_involutive (thetaLinkTime_involutive hM)]
        · have hμ3 : μ = 3 := Fin.ext (by omega); subst hμ3
          simp [stepSite4_siteTimeReflect_step3 (thetaLinkTime_step hM),
            siteTimeReflect_involutive (thetaLinkTime_involutive hM)] }
  let ψ : { e : Link4 L (2 * M) // isOpenUpperLink e } → (SU2 ≃ᵐ SU2) :=
    fun e => if e.1.2.val < 3 then MeasurableEquiv.refl SU2 else su2InvEquiv
  have hψ : ∀ e, MeasurePreserving (ψ e) su2Haar su2Haar := fun e => by
    dsimp only [ψ]
    split_ifs
    · exact MeasurePreserving.id su2Haar
    · exact measurePreserving_su2Haar_inv
  let θCore : Config4 L (2 * M) → Config4 L (2 * M) := fun U e =>
    if isOpenUpperLink e ∨ isOpenLowerLink e then thetaLinkPlane hM U e else U e
  have hprod_le_one : ∀ (s : Finset (Fin k)) (α : Fin k → J) (U : Config4 L (2 * M)),
      ∏ r ∈ s, |bFeat (α r) U| ≤ 1 := by
    intro s α U
    induction s using Finset.induction_on with
    | empty => simp
    | insert r s' hrs ih =>
      rw [Finset.prod_insert hrs]
      calc
        |bFeat (α r) U| * ∏ x ∈ s', |bFeat (α x) U| ≤ 1 * 1 :=
          mul_le_mul (SU2.abs_coord_le_one _ _) ih
            (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  have hα_int : ∀ α : Fin k → J,
      Integrable (fun U : Config4 L (2 * M) =>
        (baseG U * ∏ r : Fin k, bFeat (α r) U) *
          (baseG (thetaLinkPlane hM U) * ∏ r : Fin k, bFeat (α r) (thetaLinkPlane hM U)))
        (configHaar4 L (2 * M)) := by
    intro α
    let Gα : Config4 L (2 * M) → ℝ := fun U => baseG U * ∏ r : Fin k, bFeat (α r) U
    have hGα_meas : Measurable Gα :=
      hbaseG_meas.mul (Finset.measurable_prod _ fun r _ => hbFeat_meas (α r))
    have hGα_bd : ∀ U, |Gα U| ≤ M_G := fun U => by
      dsimp only [Gα]
      rw [abs_mul, Finset.abs_prod]
      calc
        |baseG U| * ∏ r : Fin k, |bFeat (α r) U| ≤ M_G * 1 :=
          mul_le_mul (hbaseG_bd U) (hprod_le_one Finset.univ α U)
            (Finset.prod_nonneg fun _ _ => abs_nonneg _) hM_G_nn
        _ = M_G := mul_one _
    refine Integrable.of_bound (hGα_meas.mul (hGα_meas.comp hθ_meas)).aestronglyMeasurable
      (M_G * M_G) (ae_of_all _ fun U => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hGα_bd U) (hGα_bd _) (abs_nonneg _) hM_G_nn
  rw [integral_finsetSum _ fun α _ => hα_int α]
  refine Finset.sum_nonneg fun α _ => ?_
  let Gα : Config4 L (2 * M) → ℝ := fun U => baseG U * ∏ r : Fin k, bFeat (α r) U
  have hGα_dep_upper : ∀ U V, (∀ e, isOpenUpperLink e → U e = V e) → Gα U = Gα V := by
    intro U V hUV
    dsimp only [Gα, baseG]
    rw [hF_dep U V hUV, wilsonOpenAction4Upper_dep β U V hUV]
    congr 1
    refine Finset.prod_congr rfl fun r _ => ?_
    dsimp only [bFeat]
    have hu : isOpenUpperLink (L := L) (M := M)
        (((α r).1.1, (α r).1.2.1, (α r).1.2.2, ⟨M, by omega⟩),
          ⟨(α r).2.1.val, by omega⟩) := Or.inl ⟨(α r).2.1.isLt, le_rfl⟩
    rw [hUV _ hu]
  have hGα_theta : ∀ U, Gα (thetaLinkPlane hM U) = Gα (θCore U) := fun U =>
    hGα_dep_upper _ _ fun e hu => by simp [θCore, hu]
  have hGα_eq : (fun U => (baseG U * ∏ r : Fin k, bFeat (α r) U) *
      (baseG (thetaLinkPlane hM U) * ∏ r : Fin k, bFeat (α r) (thetaLinkPlane hM U))) =
      fun U => Gα U * Gα (θCore U) := by
    funext U
    change Gα U * Gα (thetaLinkPlane hM U) = Gα U * Gα (θCore U)
    rw [hGα_theta]
  rw [hGα_eq]
  have hGα_meas : Measurable Gα :=
    hbaseG_meas.mul (Finset.measurable_prod _ fun r _ => hbFeat_meas (α r))
  have hGα_bd : ∃ M' : ℝ, ∀ U, |Gα U| ≤ M' := ⟨M_G, fun U => by
    dsimp only [Gα]
    rw [abs_mul, Finset.abs_prod]
    calc
      |baseG U| * ∏ r : Fin k, |bFeat (α r) U| ≤ M_G * 1 :=
        mul_le_mul (hbaseG_bd U) (hprod_le_one Finset.univ α U)
          (Finset.prod_nonneg fun _ _ => abs_nonneg _) hM_G_nn
      _ = M_G := mul_one _⟩
  have hGα_dep : ∀ U V, (∀ e, ¬isOpenLowerLink e → U e = V e) → Gα U = Gα V :=
    fun U V hUV => hGα_dep_upper U V fun e hu => hUV e fun hl => hdisjUL e ⟨hu, hl⟩
  refine integral_piHaar_reflection_nonneg isOpenUpperLink isOpenLowerLink hdisjUL σ ψ hψ
    θCore ?_ ?_ ?_ hGα_meas hGα_bd hGα_dep
  · intro U e hnu hnl; simp [θCore, hnu, hnl]
  · intro U ⟨⟨x, μ⟩, he⟩
    by_cases hμ : μ.val < 3
    · simp [θCore, he, thetaLinkPlane, linkTimeReflect, ψ, σ, hμ]
    · simp [θCore, he, thetaLinkPlane, linkTimeReflect, ψ, σ, hμ, su2InvEquiv]
  · intro U ⟨⟨x, μ⟩, he⟩
    have hlow : isOpenLowerLink (σ ⟨(x, μ), he⟩).1 := (σ ⟨(x, μ), he⟩).2
    have hθ : θCore U (σ ⟨(x, μ), he⟩).1 = thetaLinkPlane hM U (σ ⟨(x, μ), he⟩).1 := by
      simp [θCore, hlow]
    rw [hθ]
    by_cases hμ : μ.val < 3
    · simp [thetaLinkPlane, linkTimeReflect, ψ, σ, hμ,
        siteTimeReflect_involutive (thetaLinkTime_involutive hM)]
    · have hμ3 : μ = 3 := Fin.ext (by omega); subst hμ3
      simp [thetaLinkPlane, linkTimeReflect, ψ, σ, su2InvEquiv,
        stepSite4_siteTimeReflect_step3 (thetaLinkTime_step hM),
        siteTimeReflect_involutive (thetaLinkTime_involutive hM)]

end ReflectionPositivity

section DobrushinContraction

def piUpdateEquiv {E : Type*} [DecidableEq E] (e : E) :
    (E → SU2) ≃ᵐ ({ e' // e' ≠ e } → SU2) × SU2 where
  toFun U := (fun x => U x.1, U e)
  invFun p e' := if h : e' = e then p.2 else p.1 ⟨e', h⟩
  left_inv U := by
    funext e'
    by_cases h : e' = e
    · subst h; simp
    · simp [h]
  right_inv p := by
    apply Prod.ext
    · funext ⟨e', h⟩; simp [h]
    · simp
  measurable_toFun :=
    (measurable_pi_iff.mpr fun x => measurable_pi_apply x.1).prodMk (measurable_pi_apply e)
  measurable_invFun := measurable_pi_iff.mpr fun e' => by
    change Measurable (fun p : ({ e' // e' ≠ e } → SU2) × SU2 =>
      if h : e' = e then p.2 else p.1 ⟨e', h⟩)
    by_cases h : e' = e
    · simp only [h, ↓reduceDIte]
      exact measurable_snd
    · simp only [h, ↓reduceDIte]
      exact (measurable_pi_apply (⟨e', h⟩ : { e' // e' ≠ e })).comp measurable_fst

lemma piUpdateEquiv_symm_update {E : Type*} [DecidableEq E] (e : E)
    (Urest : { e' // e' ≠ e } → SU2) (u v : SU2) :
    Function.update ((piUpdateEquiv e).symm (Urest, u)) e v =
      (piUpdateEquiv e).symm (Urest, v) := by
  funext e'
  by_cases h : e' = e
  · subst h; simp [piUpdateEquiv]
  · simp [Function.update, piUpdateEquiv, h]

lemma measurePreserving_piUpdateEquiv {E : Type*} [Fintype E] [DecidableEq E] (e : E) :
    MeasurePreserving (piUpdateEquiv e) (piHaar E)
      ((piHaar { e' // e' ≠ e }).prod su2Haar) := by
  have hsymm : MeasurePreserving (piUpdateEquiv e).symm
      ((piHaar { e' // e' ≠ e }).prod su2Haar) (piHaar E) := by
    refine ⟨(piUpdateEquiv e).symm.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply (piUpdateEquiv e).symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : (piUpdateEquiv e).symm ⁻¹' (Set.univ.pi s) =
        (Set.univ.pi (fun x : { e' // e' ≠ e } => s x.1)) ×ˢ (s e) := by
      ext ⟨Urest, u⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
        piUpdateEquiv]
      constructor
      · intro h
        refine ⟨fun ⟨e', he'⟩ => ?_, ?_⟩
        · simpa [he'] using h e'
        · simpa using h e
      · rintro ⟨h1, h2⟩ e'
        by_cases he' : e' = e
        · subst he'; simpa using h2
        · simpa [he'] using h1 ⟨e', he'⟩
    rw [hpre, Measure.prod_prod, piHaar, Measure.pi_pi]
    have hprod : (∏ x : { e' // e' ≠ e }, su2Haar (s x.1)) * su2Haar (s e) =
        ∏ e' : E, su2Haar (s e') := by
      rw [mul_comm]
      exact (Fintype.prod_eq_mul_prod_subtype_ne (fun e' => su2Haar (s e')) e).symm
    exact hprod
  exact hsymm.symm

lemma integral_piHaar_update {E : Type*} [Fintype E] [DecidableEq E] (e : E)
    {H : (E → SU2) → ℝ} (hH_meas : Measurable H) (hH_bd : ∃ M : ℝ, ∀ U, |H U| ≤ M) :
    ∫ U, H U ∂piHaar E =
      ∫ Urest, (∫ u, H ((piUpdateEquiv e).symm (Urest, u)) ∂su2Haar)
        ∂piHaar { e' // e' ≠ e } := by
  have hcomp := (measurePreserving_piUpdateEquiv e).symm.integral_comp' (g := H)
  rw [← hcomp]
  rcases hH_bd with ⟨M, hM⟩
  have hint : Integrable (fun p : ({ e' // e' ≠ e } → SU2) × SU2 =>
      H ((piUpdateEquiv e).symm p)) ((piHaar { e' // e' ≠ e }).prod su2Haar) :=
    Integrable.of_bound
      (hH_meas.comp (piUpdateEquiv e).symm.measurable).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hM _)
  exact integral_prod _ hint

def IsLinkLip {E : Type*} (F : (E → SU2) → ℝ) (v : E → ℝ) : Prop :=
  (∀ e, 0 ≤ v e) ∧
  ∀ (U V : E → SU2) (e : E), (∀ e', e' ≠ e → U e' = V e') → |F U - F V| ≤ v e

lemma IsLinkLip.abs_sub_le_finset {E : Type*} [DecidableEq E] {F : (E → SU2) → ℝ} {v : E → ℝ}
    (hF : IsLinkLip F v) (s : Finset E) :
    ∀ U V : E → SU2, (∀ e, e ∉ s → U e = V e) → |F U - F V| ≤ ∑ e ∈ s, v e := by
  induction s using Finset.induction_on with
  | empty =>
    intro U V hUV
    have heq : U = V := funext fun e => hUV e (Finset.notMem_empty e)
    simp [heq]
  | @insert a s ha ih =>
    intro U V hUV
    let W : E → SU2 := Function.update U a (V a)
    have hUW : |F U - F W| ≤ v a :=
      hF.2 U W a fun e' he' => by simp [W, he']
    have hWV : |F W - F V| ≤ ∑ e ∈ s, v e := by
      refine ih W V fun e he => ?_
      by_cases hea : e = a
      · subst hea; simp [W]
      · simp only [W, Function.update_of_ne hea]
        exact hUV e (by simp [hea, he])
    rw [Finset.sum_insert ha]
    calc
      |F U - F V| = |(F U - F W) + (F W - F V)| := by ring_nf
      _ ≤ |F U - F W| + |F W - F V| := abs_add_le _ _
      _ ≤ v a + ∑ e ∈ s, v e := add_le_add hUW hWV

lemma IsLinkLip.abs_sub_le {E : Type*} [Fintype E] [DecidableEq E] {F : (E → SU2) → ℝ} {v : E → ℝ}
    (hF : IsLinkLip F v) (U V : E → SU2) :
    |F U - F V| ≤ ∑ e : E, v e :=
  hF.abs_sub_le_finset Finset.univ U V fun e he => (he (Finset.mem_univ e)).elim

lemma IsLinkLip.of_support_bound {E : Type*} [DecidableEq E] {F : (E → SU2) → ℝ}
    (A : Finset E) {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ U, |F U| ≤ M)
    (hdep : ∀ U V, (∀ e ∈ A, U e = V e) → F U = F V) :
    IsLinkLip F (fun e => if e ∈ A then 2 * M else 0) := by
  refine ⟨fun e => by dsimp only; split_ifs <;> linarith, fun U V e hUV => ?_⟩
  by_cases he : e ∈ A
  · simp only [he, ↓reduceIte]
    calc
      |F U - F V| ≤ |F U| + |F V| := abs_sub _ _
      _ ≤ M + M := add_le_add (hbd U) (hbd V)
      _ = 2 * M := by ring
  · simp only [he, ↓reduceIte]
    have heq : F U = F V := hdep U V fun e' he' => hUV e' (fun h => he (h ▸ he'))
    simp [heq]

def gibbsWeight {E : Type*} (S : (E → SU2) → ℝ) (U : E → SU2) : ℝ :=
  Real.exp (S U)

def gibbsPartition {E : Type*} [Fintype E] (S : (E → SU2) → ℝ) : ℝ :=
  ∫ U, gibbsWeight S U ∂piHaar E

def gibbsExpect {E : Type*} [Fintype E] (S : (E → SU2) → ℝ) (F : (E → SU2) → ℝ) : ℝ :=
  (gibbsPartition S)⁻¹ * ∫ U, F U * gibbsWeight S U ∂piHaar E

def gibbsCov {E : Type*} [Fintype E] (S : (E → SU2) → ℝ) (F G : (E → SU2) → ℝ) : ℝ :=
  gibbsExpect S (fun U => F U * G U) - gibbsExpect S F * gibbsExpect S G

lemma integrable_gibbsWeight {E : Type*} [Fintype E] {S : (E → SU2) → ℝ}
    (hS_meas : Measurable S) (hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B) :
    Integrable (gibbsWeight S) (piHaar E) := by
  rcases hS_bd with ⟨B, hB⟩
  refine Integrable.of_bound (Real.continuous_exp.measurable.comp hS_meas).aestronglyMeasurable
    (Real.exp B) (Filter.Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs, gibbsWeight, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hB U))

lemma integrable_mul_gibbsWeight {E : Type*} [Fintype E] {S F : (E → SU2) → ℝ}
    (hS_meas : Measurable S) (hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B)
    (hF_meas : Measurable F) (hF_bd : ∃ M : ℝ, ∀ U, |F U| ≤ M) :
    Integrable (fun U => F U * gibbsWeight S U) (piHaar E) := by
  rcases hS_bd with ⟨B, hB⟩
  rcases hF_bd with ⟨M, hM⟩
  refine Integrable.of_bound
    (hF_meas.mul (Real.continuous_exp.measurable.comp hS_meas)).aestronglyMeasurable
    (max M 0 * Real.exp B) (Filter.Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs, abs_mul, gibbsWeight, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul ((hM U).trans (le_max_left _ _))
    (Real.exp_le_exp.mpr ((le_abs_self _).trans (hB U)))
    (Real.exp_pos _).le (le_max_right _ _)

lemma gibbsPartition_pos {E : Type*} [Fintype E] {S : (E → SU2) → ℝ}
    (hS_meas : Measurable S) (hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B) :
    0 < gibbsPartition S := by
  rcases hS_bd with ⟨B, hB⟩
  have hlo : ∀ U, Real.exp (-B) ≤ gibbsWeight S U := fun U =>
    Real.exp_le_exp.mpr (neg_le_of_abs_le (hB U))
  have hint := integrable_gibbsWeight hS_meas ⟨B, hB⟩
  have hle : ∫ _ : E → SU2, Real.exp (-B) ∂piHaar E ≤ gibbsPartition S :=
    integral_mono (integrable_const _) hint hlo
  have hc : ∫ _ : E → SU2, Real.exp (-B) ∂piHaar E = Real.exp (-B) := by
    simp [integral_const]
  rw [hc] at hle
  exact lt_of_lt_of_le (Real.exp_pos _) hle

lemma gibbsExpect_const {E : Type*} [Fintype E] {S : (E → SU2) → ℝ}
    (hS_meas : Measurable S) (hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B) (c : ℝ) :
    gibbsExpect S (fun _ => c) = c := by
  unfold gibbsExpect
  rw [integral_const_mul]
  change (gibbsPartition S)⁻¹ * (c * gibbsPartition S) = c
  field_simp [ne_of_gt (gibbsPartition_pos hS_meas hS_bd)]

lemma gibbsExpect_add {E : Type*} [Fintype E] {S F G : (E → SU2) → ℝ}
    (hS_meas : Measurable S) (hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B)
    (hF_meas : Measurable F) (hF_bd : ∃ M : ℝ, ∀ U, |F U| ≤ M)
    (hG_meas : Measurable G) (hG_bd : ∃ M : ℝ, ∀ U, |G U| ≤ M) :
    gibbsExpect S (fun U => F U + G U) = gibbsExpect S F + gibbsExpect S G := by
  unfold gibbsExpect
  have h1 : (fun U => (F U + G U) * gibbsWeight S U) =
      fun U => F U * gibbsWeight S U + G U * gibbsWeight S U := by
    funext U; ring
  rw [h1, integral_add (integrable_mul_gibbsWeight hS_meas hS_bd hF_meas hF_bd)
    (integrable_mul_gibbsWeight hS_meas hS_bd hG_meas hG_bd), mul_add]

lemma gibbsExpect_sub {E : Type*} [Fintype E] {S F G : (E → SU2) → ℝ}
    (hS_meas : Measurable S) (hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B)
    (hF_meas : Measurable F) (hF_bd : ∃ M : ℝ, ∀ U, |F U| ≤ M)
    (hG_meas : Measurable G) (hG_bd : ∃ M : ℝ, ∀ U, |G U| ≤ M) :
    gibbsExpect S (fun U => F U - G U) = gibbsExpect S F - gibbsExpect S G := by
  unfold gibbsExpect
  have h1 : (fun U => (F U - G U) * gibbsWeight S U) =
      fun U => F U * gibbsWeight S U - G U * gibbsWeight S U := by
    funext U; ring
  rw [h1, integral_sub (integrable_mul_gibbsWeight hS_meas hS_bd hF_meas hF_bd)
    (integrable_mul_gibbsWeight hS_meas hS_bd hG_meas hG_bd), mul_sub]

lemma gibbsExpect_const_mul {E : Type*} [Fintype E] {S F : (E → SU2) → ℝ} (c : ℝ) :
    gibbsExpect S (fun U => c * F U) = c * gibbsExpect S F := by
  unfold gibbsExpect
  have h1 : (fun U => c * F U * gibbsWeight S U) = fun U => c * (F U * gibbsWeight S U) := by
    funext U; ring
  rw [h1, integral_const_mul]
  ring

lemma abs_gibbsExpect_le {E : Type*} [Fintype E] {S F : (E → SU2) → ℝ}
    (hS_meas : Measurable S) (hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B)
    (hF_meas : Measurable F) {M : ℝ} (hM : ∀ U, |F U| ≤ M) :
    |gibbsExpect S F| ≤ M := by
  have hZ : 0 < gibbsPartition S := gibbsPartition_pos hS_meas hS_bd
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM (fun _ => 1))
  unfold gibbsExpect
  rw [abs_mul, abs_of_pos (inv_pos.mpr hZ)]
  have hint_abs : Integrable (fun U => |F U * gibbsWeight S U|) (piHaar E) :=
    (integrable_mul_gibbsWeight hS_meas hS_bd hF_meas ⟨M, hM⟩).abs
  have hint_M : Integrable (fun U => M * gibbsWeight S U) (piHaar E) :=
    (integrable_gibbsWeight hS_meas hS_bd).const_mul M
  have hle : |∫ U, F U * gibbsWeight S U ∂piHaar E| ≤ M * gibbsPartition S := by
    calc
      |∫ U, F U * gibbsWeight S U ∂piHaar E|
          ≤ ∫ U, |F U * gibbsWeight S U| ∂piHaar E := abs_integral_le_integral_abs
      _ ≤ ∫ U, M * gibbsWeight S U ∂piHaar E :=
          integral_mono hint_abs hint_M fun U => by
            rw [abs_mul, gibbsWeight, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_right (hM U) (Real.exp_pos _).le
      _ = M * gibbsPartition S := integral_const_mul M _
  calc
    (gibbsPartition S)⁻¹ * |∫ U, F U * gibbsWeight S U ∂piHaar E|
        ≤ (gibbsPartition S)⁻¹ * (M * gibbsPartition S) :=
          mul_le_mul_of_nonneg_left hle (inv_pos.mpr hZ).le
    _ = M := by field_simp [ne_of_gt hZ]

lemma gibbsExpect_sub_le_of_osc {E : Type*} [Fintype E] {S F : (E → SU2) → ℝ}
    (hS_meas : Measurable S) (hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B)
    (hF_meas : Measurable F) (hF_bd : ∃ M : ℝ, ∀ U, |F U| ≤ M)
    {osc : ℝ} (hosc : ∀ U V, |F U - F V| ≤ osc) (U : E → SU2) :
    |F U - gibbsExpect S F| ≤ osc := by
  have heq : F U - gibbsExpect S F = gibbsExpect S (fun V => F U - F V) := by
    rw [gibbsExpect_sub hS_meas hS_bd measurable_const ⟨|F U|, fun _ => le_rfl⟩ hF_meas hF_bd,
      gibbsExpect_const hS_meas hS_bd]
  rw [heq]
  exact abs_gibbsExpect_le hS_meas hS_bd (measurable_const.sub hF_meas) (hosc U)

lemma gibbsCov_eq_expect_centered {E : Type*} [Fintype E] {S F G : (E → SU2) → ℝ}
    (hS_meas : Measurable S) (hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B)
    (hF_meas : Measurable F) (hF_bd : ∃ M : ℝ, ∀ U, |F U| ≤ M)
    (hG_meas : Measurable G) (hG_bd : ∃ M : ℝ, ∀ U, |G U| ≤ M)
    (c : ℝ) :
    gibbsCov S F G =
      gibbsExpect S (fun U => (F U - c) * (G U - gibbsExpect S G)) := by
  rcases hF_bd with ⟨MF, hMF⟩
  rcases hG_bd with ⟨MG, hMG⟩
  let mG := gibbsExpect S G
  have h1 : (fun U => (F U - c) * (G U - mG)) =
      fun U => (F U * G U - mG * F U) - (c * G U - c * mG) := by
    funext U; ring
  have hFG_le : ∀ U, |F U * G U| ≤ max MF 0 * max MG 0 := fun U => by
    rw [abs_mul]
    exact mul_le_mul ((hMF U).trans (le_max_left _ _)) ((hMG U).trans (le_max_left _ _))
      (abs_nonneg _) (le_max_right _ _)
  have hFG_bd : ∃ M : ℝ, ∀ U, |F U * G U| ≤ M := ⟨max MF 0 * max MG 0, hFG_le⟩
  have hmGF_bd : ∃ M : ℝ, ∀ U, |mG * F U| ≤ M :=
    ⟨|mG| * max MF 0, fun U => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((hMF U).trans (le_max_left _ _)) (abs_nonneg _)⟩
  have hcG_bd : ∃ M : ℝ, ∀ U, |c * G U| ≤ M :=
    ⟨|c| * max MG 0, fun U => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((hMG U).trans (le_max_left _ _)) (abs_nonneg _)⟩
  have h1_bd : ∃ M : ℝ, ∀ U, |F U * G U - mG * F U| ≤ M :=
    ⟨max MF 0 * max MG 0 + |mG| * max MF 0, fun U => by
      calc
        |F U * G U - mG * F U| ≤ |F U * G U| + |mG * F U| := abs_sub _ _
        _ ≤ max MF 0 * max MG 0 + |mG| * max MF 0 := by
          refine add_le_add (hFG_le U) ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left ((hMF U).trans (le_max_left _ _)) (abs_nonneg _)⟩
  have h2_bd : ∃ M : ℝ, ∀ U, |c * G U - c * mG| ≤ M :=
    ⟨|c| * max MG 0 + |c * mG|, fun U => by
      calc
        |c * G U - c * mG| ≤ |c * G U| + |c * mG| := abs_sub _ _
        _ ≤ |c| * max MG 0 + |c * mG| := by
          refine add_le_add ?_ le_rfl
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left ((hMG U).trans (le_max_left _ _)) (abs_nonneg _)⟩
  have hm1 : Measurable (fun U => F U * G U) := hF_meas.mul hG_meas
  have hm2 : Measurable (fun U => mG * F U) := measurable_const.mul hF_meas
  have hm3 : Measurable (fun U => c * G U) := measurable_const.mul hG_meas
  have hm12 : Measurable (fun U => F U * G U - mG * F U) := hm1.sub hm2
  have hm34 : Measurable (fun U => c * G U - c * mG) := hm3.sub measurable_const
  rw [h1,
    gibbsExpect_sub hS_meas hS_bd hm12 h1_bd hm34 h2_bd,
    gibbsExpect_sub hS_meas hS_bd hm1 hFG_bd hm2 hmGF_bd,
    gibbsExpect_sub hS_meas hS_bd hm3 hcG_bd measurable_const ⟨|c * mG|, fun _ => le_rfl⟩,
    gibbsExpect_const_mul, gibbsExpect_const_mul, gibbsExpect_const hS_meas hS_bd]
  dsimp only [gibbsCov, mG]
  ring

def singleLinkZ {E : Type*} [DecidableEq E] (S : (E → SU2) → ℝ) (e : E) (U : E → SU2) : ℝ :=
  ∫ u : SU2, Real.exp (S (Function.update U e u)) ∂su2Haar

def singleLinkCond {E : Type*} [DecidableEq E] (S : (E → SU2) → ℝ) (e : E)
    (F : (E → SU2) → ℝ) (U : E → SU2) : ℝ :=
  (singleLinkZ S e U)⁻¹ *
    ∫ u : SU2, F (Function.update U e u) * Real.exp (S (Function.update U e u)) ∂su2Haar

lemma measurable_update_prod {E : Type*} [DecidableEq E] (e : E) :
    Measurable (fun p : (E → SU2) × SU2 => Function.update p.1 e p.2) := by
  refine measurable_pi_iff.mpr fun e' => ?_
  by_cases h : e' = e
  · subst h
    simpa [Function.update] using measurable_snd
  · simpa [Function.update, h] using
      show Measurable (fun p : (E → SU2) × SU2 => p.1 e') from
        (measurable_pi_apply e').comp measurable_fst

lemma singleLinkZ_pos {E : Type*} [DecidableEq E] {S : (E → SU2) → ℝ}
    (hS_meas : Measurable S) (hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B) (e : E) (U : E → SU2) :
    0 < singleLinkZ S e U := by
  rcases hS_bd with ⟨B, hB⟩
  have hupd : Measurable (fun u : SU2 => Function.update U e u) :=
    (measurable_update_prod e).comp (measurable_const.prodMk measurable_id)
  have hint : Integrable (fun u : SU2 => Real.exp (S (Function.update U e u))) su2Haar :=
    Integrable.of_bound (Real.continuous_exp.measurable.comp (hS_meas.comp hupd)).aestronglyMeasurable
      (Real.exp B) (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hB _)))
  have hle : ∫ _ : SU2, Real.exp (-B) ∂su2Haar ≤ singleLinkZ S e U :=
    integral_mono (integrable_const _) hint fun u =>
      Real.exp_le_exp.mpr (neg_le_of_abs_le (hB _))
  have hc : ∫ _ : SU2, Real.exp (-B) ∂su2Haar = Real.exp (-B) := by
    simp [integral_const]
  rw [hc] at hle
  exact lt_of_lt_of_le (Real.exp_pos _) hle

lemma measurable_singleLinkZ {E : Type*} [DecidableEq E] {S : (E → SU2) → ℝ}
    (hS_meas : Measurable S) (e : E) : Measurable (singleLinkZ S e) := by
  have hsm : StronglyMeasurable
      (fun p : (E → SU2) × SU2 => Real.exp (S (Function.update p.1 e p.2))) :=
    (Real.continuous_exp.measurable.comp (hS_meas.comp (measurable_update_prod e))).stronglyMeasurable
  exact (hsm.integral_prod_right' (ν := su2Haar)).measurable

lemma measurable_singleLinkCond {E : Type*} [DecidableEq E] {S F : (E → SU2) → ℝ}
    (hS_meas : Measurable S) (hF_meas : Measurable F) (e : E) :
    Measurable (singleLinkCond S e F) := by
  unfold singleLinkCond
  have hnum : StronglyMeasurable
      (fun p : (E → SU2) × SU2 =>
        F (Function.update p.1 e p.2) * Real.exp (S (Function.update p.1 e p.2))) :=
    ((hF_meas.comp (measurable_update_prod e)).mul
      (Real.continuous_exp.measurable.comp
        (hS_meas.comp (measurable_update_prod e)))).stronglyMeasurable
  exact (measurable_singleLinkZ hS_meas e).inv.mul
    (hnum.integral_prod_right' (ν := su2Haar)).measurable

lemma abs_singleLinkCond_le {E : Type*} [DecidableEq E] {S F : (E → SU2) → ℝ}
    (hS_meas : Measurable S) (hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B)
    (hF_meas : Measurable F) {M : ℝ} (hM : ∀ U, |F U| ≤ M) (e : E) (U : E → SU2) :
    |singleLinkCond S e F U| ≤ M := by
  rcases hS_bd with ⟨B, hB⟩
  have hZ : 0 < singleLinkZ S e U := singleLinkZ_pos hS_meas ⟨B, hB⟩ e U
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM U)
  have hupd : Measurable (fun u : SU2 => Function.update U e u) :=
    (measurable_update_prod e).comp (measurable_const.prodMk measurable_id)
  have hint_w : Integrable (fun u : SU2 => Real.exp (S (Function.update U e u))) su2Haar :=
    Integrable.of_bound (Real.continuous_exp.measurable.comp (hS_meas.comp hupd)).aestronglyMeasurable
      (Real.exp B) (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hB _)))
  have hint_fw : Integrable
      (fun u : SU2 => F (Function.update U e u) * Real.exp (S (Function.update U e u)))
      su2Haar :=
    Integrable.of_bound
      ((hF_meas.comp hupd).mul
        (Real.continuous_exp.measurable.comp (hS_meas.comp hupd))).aestronglyMeasurable
      (M * Real.exp B) (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (hM _) (Real.exp_le_exp.mpr ((le_abs_self _).trans (hB _)))
          (Real.exp_pos _).le hM_nn)
  unfold singleLinkCond
  rw [abs_mul, abs_of_pos (inv_pos.mpr hZ)]
  have hle : |∫ u, F (Function.update U e u) * Real.exp (S (Function.update U e u)) ∂su2Haar| ≤
      M * singleLinkZ S e U := by
    calc
      |∫ u, F (Function.update U e u) * Real.exp (S (Function.update U e u)) ∂su2Haar|
          ≤ ∫ u, |F (Function.update U e u) * Real.exp (S (Function.update U e u))| ∂su2Haar :=
            abs_integral_le_integral_abs
      _ ≤ ∫ u, M * Real.exp (S (Function.update U e u)) ∂su2Haar :=
          integral_mono hint_fw.abs (hint_w.const_mul M) fun u => by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_right (hM _) (Real.exp_pos _).le
      _ = M * singleLinkZ S e U := integral_const_mul M _
  calc
    (singleLinkZ S e U)⁻¹ *
        |∫ u, F (Function.update U e u) * Real.exp (S (Function.update U e u)) ∂su2Haar|
        ≤ (singleLinkZ S e U)⁻¹ * (M * singleLinkZ S e U) :=
          mul_le_mul_of_nonneg_left hle (inv_pos.mpr hZ).le
    _ = M := by field_simp [ne_of_gt hZ]

lemma singleLinkCond_update_indep {E : Type*} [DecidableEq E]
    (S : (E → SU2) → ℝ) (e : E) (F : (E → SU2) → ℝ) (U : E → SU2) (u : SU2) :
    singleLinkCond S e F (Function.update U e u) = singleLinkCond S e F U := by
  unfold singleLinkCond singleLinkZ
  simp only [Function.update_idem]

lemma singleLinkCond_eq_of_diff_eq {E : Type*} [DecidableEq E]
    {S₁ S₂ : (E → SU2) → ℝ} (e : E) (F : (E → SU2) → ℝ)
    (hdiff : ∀ U u v,
      S₁ (Function.update U e u) - S₁ (Function.update U e v) =
        S₂ (Function.update U e u) - S₂ (Function.update U e v)) :
    singleLinkCond S₁ e F = singleLinkCond S₂ e F := by
  funext U
  let d : ℝ := S₁ (Function.update U e 1) - S₂ (Function.update U e 1)
  have hrel : ∀ u : SU2, Real.exp (S₁ (Function.update U e u)) =
      Real.exp d * Real.exp (S₂ (Function.update U e u)) := fun u => by
    rw [← Real.exp_add]
    congr 1
    have h := hdiff U u 1
    dsimp only [d]; linarith
  unfold singleLinkCond singleLinkZ
  simp_rw [hrel]
  have h1 : (fun u => F (Function.update U e u) *
      (Real.exp d * Real.exp (S₂ (Function.update U e u)))) =
      fun u => Real.exp d *
        (F (Function.update U e u) * Real.exp (S₂ (Function.update U e u))) := by
    funext u; ring
  have hexp : Real.exp d ≠ 0 := ne_of_gt (Real.exp_pos d)
  rw [h1, integral_const_mul, integral_const_mul, mul_inv]
  field_simp [hexp]

lemma gibbsExpect_singleLinkCond_mul {E : Type*} [Fintype E] [DecidableEq E]
    {S F G : (E → SU2) → ℝ}
    (hS_meas : Measurable S) (hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B)
    (hF_meas : Measurable F) (hF_bd : ∃ MF : ℝ, ∀ U, |F U| ≤ MF)
    (hG_meas : Measurable G) (hG_bd : ∃ MG : ℝ, ∀ U, |G U| ≤ MG)
    (e : E) (hG_indep : ∀ U u, G (Function.update U e u) = G U) :
    gibbsExpect S (fun U => singleLinkCond S e F U * G U) =
      gibbsExpect S (fun U => F U * G U) := by
  rcases hS_bd with ⟨B, hB⟩
  rcases hF_bd with ⟨MF, hMF⟩
  rcases hG_bd with ⟨MG, hMG⟩
  have hMF_nn : 0 ≤ MF := (abs_nonneg _).trans (hMF (fun _ => 1))
  have hMG_nn : 0 ≤ MG := (abs_nonneg _).trans (hMG (fun _ => 1))
  unfold gibbsExpect
  congr 1
  have hH1_meas : Measurable (fun U => singleLinkCond S e F U * G U * gibbsWeight S U) :=
    ((measurable_singleLinkCond hS_meas hF_meas e).mul hG_meas).mul
      (Real.continuous_exp.measurable.comp hS_meas)
  have hH1_bd : ∃ M : ℝ, ∀ U, |singleLinkCond S e F U * G U * gibbsWeight S U| ≤ M :=
    ⟨MF * MG * Real.exp B, fun U => by
      rw [abs_mul, abs_mul, gibbsWeight, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul ?_ (Real.exp_le_exp.mpr ((le_abs_self _).trans (hB U)))
        (Real.exp_pos _).le (mul_nonneg hMF_nn hMG_nn)
      exact mul_le_mul (abs_singleLinkCond_le hS_meas ⟨B, hB⟩ hF_meas hMF e U)
        (hMG U) (abs_nonneg _) hMF_nn⟩
  have hH2_meas : Measurable (fun U => F U * G U * gibbsWeight S U) :=
    (hF_meas.mul hG_meas).mul (Real.continuous_exp.measurable.comp hS_meas)
  have hH2_bd : ∃ M : ℝ, ∀ U, |F U * G U * gibbsWeight S U| ≤ M :=
    ⟨MF * MG * Real.exp B, fun U => by
      rw [abs_mul, abs_mul, gibbsWeight, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul (mul_le_mul (hMF U) (hMG U) (abs_nonneg _) hMF_nn)
        (Real.exp_le_exp.mpr ((le_abs_self _).trans (hB U)))
        (Real.exp_pos _).le (mul_nonneg hMF_nn hMG_nn)⟩
  rw [integral_piHaar_update e hH1_meas hH1_bd, integral_piHaar_update e hH2_meas hH2_bd]
  refine integral_congr_ae (Filter.Eventually.of_forall fun Urest => ?_)
  let U0 : E → SU2 := (piUpdateEquiv e).symm (Urest, 1)
  have hupd_eq : ∀ u : SU2, (piUpdateEquiv e).symm (Urest, u) = Function.update U0 e u :=
    fun u => (piUpdateEquiv_symm_update e Urest 1 u).symm
  simp_rw [hupd_eq, singleLinkCond_update_indep, hG_indep]
  have hconst : (fun u : SU2 => singleLinkCond S e F U0 * G U0 * gibbsWeight S (Function.update U0 e u)) =
      fun u => (singleLinkCond S e F U0 * G U0) * Real.exp (S (Function.update U0 e u)) := rfl
  rw [hconst, integral_const_mul]
  change (singleLinkCond S e F U0 * G U0) * singleLinkZ S e U0 =
    ∫ u, F (Function.update U0 e u) * G U0 * Real.exp (S (Function.update U0 e u)) ∂su2Haar
  have hZ : singleLinkZ S e U0 ≠ 0 := ne_of_gt (singleLinkZ_pos hS_meas ⟨B, hB⟩ e U0)
  have hmul : (fun u : SU2 => F (Function.update U0 e u) * G U0 * Real.exp (S (Function.update U0 e u))) =
      fun u => G U0 * (F (Function.update U0 e u) * Real.exp (S (Function.update U0 e u))) := by
    funext u; ring
  rw [hmul, integral_const_mul]
  unfold singleLinkCond
  field_simp [hZ]

lemma gibbsExpect_singleLinkCond {E : Type*} [Fintype E] [DecidableEq E]
    {S F : (E → SU2) → ℝ}
    (hS_meas : Measurable S) (hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B)
    (hF_meas : Measurable F) (hF_bd : ∃ MF : ℝ, ∀ U, |F U| ≤ MF)
    (e : E) :
    gibbsExpect S (singleLinkCond S e F) = gibbsExpect S F := by
  have h := gibbsExpect_singleLinkCond_mul (G := fun _ => (1 : ℝ))
    hS_meas hS_bd hF_meas hF_bd measurable_const ⟨1, fun _ => by norm_num⟩ e (fun _ _ => rfl)
  simpa using h

lemma gibbsCov_singleLinkCond {E : Type*} [Fintype E] [DecidableEq E]
    {S F G : (E → SU2) → ℝ}
    (hS_meas : Measurable S) (hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B)
    (hF_meas : Measurable F) (hF_bd : ∃ MF : ℝ, ∀ U, |F U| ≤ MF)
    (hG_meas : Measurable G) (hG_bd : ∃ MG : ℝ, ∀ U, |G U| ≤ MG)
    (e : E) (hG_indep : ∀ U u, G (Function.update U e u) = G U) :
    gibbsCov S (singleLinkCond S e F) G = gibbsCov S F G := by
  unfold gibbsCov
  rw [gibbsExpect_singleLinkCond_mul hS_meas hS_bd hF_meas hF_bd hG_meas hG_bd e hG_indep,
    gibbsExpect_singleLinkCond hS_meas hS_bd hF_meas hF_bd e]

def HasSingleLinkVarBound {E : Type*} [DecidableEq E]
    (S : (E → SU2) → ℝ) (C : E → E → ℝ) (e : E) : Prop :=
  ∀ e' : E, e' ≠ e → ∀ U V : E → SU2,
    (∀ x, x ≠ e' → U x = V x) →
    ∃ c : ℝ, ∀ u : SU2,
      |(S (Function.update U e u) - S (Function.update V e u)) - c| ≤ C e e' / 2

def dobrushinUpdate {E : Type*} [DecidableEq E] (C : E → E → ℝ) (e : E) (v : E → ℝ) : E → ℝ :=
  fun e' => if e' = e then 0 else v e' + C e e' * v e

lemma isLinkLip_singleLinkCond {E : Type*} [DecidableEq E]
    {S F : (E → SU2) → ℝ} {C : E → E → ℝ} {v : E → ℝ} {e : E}
    (hS_meas : Measurable S) (hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B)
    (hF_meas : Measurable F) (hF_bd : ∃ MF : ℝ, ∀ U, |F U| ≤ MF)
    (hF_lip : IsLinkLip F v)
    (hC_nn : ∀ e', 0 ≤ C e e')
    (hvar : HasSingleLinkVarBound S C e) :
    IsLinkLip (singleLinkCond S e F) (dobrushinUpdate C e v) := by
  rcases hS_bd with ⟨B, hB⟩
  rcases hF_bd with ⟨MF, hMF⟩
  have hMF_nn : 0 ≤ MF := (abs_nonneg _).trans (hMF (fun _ => 1))
  refine ⟨fun e' => ?_, fun U V e' hUV => ?_⟩
  · dsimp only [dobrushinUpdate]
    split_ifs
    · exact le_rfl
    · exact add_nonneg (hF_lip.1 e') (mul_nonneg (hC_nn e') (hF_lip.1 e))
  · dsimp only [dobrushinUpdate]
    by_cases he' : e' = e
    · simp only [he', ↓reduceIte]
      have hupd : ∀ u : SU2, Function.update U e u = Function.update V e u := fun u => by
        funext x
        by_cases hx : x = e
        · subst hx; simp
        · simp [Function.update, hx, hUV x (he' ▸ hx)]
      unfold singleLinkCond singleLinkZ
      simp_rw [hupd]
      simp
    · simp only [he', ↓reduceIte]
      obtain ⟨c, hc⟩ := hvar e' he' U V hUV
      let δ : ℝ := C e e' / 2
      have hδ_nn : 0 ≤ δ := div_nonneg (hC_nn e') (by norm_num)
      let w1 : SU2 → ℝ := fun u => Real.exp (S (Function.update U e u) - c)
      let w2 : SU2 → ℝ := fun u => Real.exp (S (Function.update V e u))
      let Z1 : ℝ := ∫ u, w1 u ∂su2Haar
      let Z2 : ℝ := ∫ u, w2 u ∂su2Haar
      have hupdU : Measurable (fun u : SU2 => Function.update U e u) :=
        (measurable_update_prod e).comp (measurable_const.prodMk measurable_id)
      have hupdV : Measurable (fun u : SU2 => Function.update V e u) :=
        (measurable_update_prod e).comp (measurable_const.prodMk measurable_id)
      have hw1_meas : Measurable w1 :=
        Real.continuous_exp.measurable.comp ((hS_meas.comp hupdU).sub measurable_const)
      have hw2_meas : Measurable w2 :=
        Real.continuous_exp.measurable.comp (hS_meas.comp hupdV)
      have hw1_int : Integrable w1 su2Haar :=
        Integrable.of_bound hw1_meas.aestronglyMeasurable (Real.exp (B - c))
          (Filter.Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_exp.mpr (sub_le_sub_right ((le_abs_self _).trans (hB _)) c))
      have hw2_int : Integrable w2 su2Haar :=
        Integrable.of_bound hw2_meas.aestronglyMeasurable (Real.exp B)
          (Filter.Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hB _)))
      have hZ1_eq : Z1 = Real.exp (-c) * singleLinkZ S e U := by
        dsimp only [Z1, w1, singleLinkZ]
        have h : (fun u => Real.exp (S (Function.update U e u) - c)) =
            fun u => Real.exp (-c) * Real.exp (S (Function.update U e u)) := by
          funext u; rw [← Real.exp_add]; congr 1; ring
        rw [h, integral_const_mul]
      have hZ1_pos : 0 < Z1 := by
        rw [hZ1_eq]
        exact mul_pos (Real.exp_pos _) (singleLinkZ_pos hS_meas ⟨B, hB⟩ e U)
      have hZ2_pos : 0 < Z2 := singleLinkZ_pos hS_meas ⟨B, hB⟩ e V
      let p1 : SU2 → ℝ := fun u => Z1⁻¹ * w1 u
      let p2 : SU2 → ℝ := fun u => Z2⁻¹ * w2 u
      have hp1_int : Integrable p1 su2Haar := hw1_int.const_mul Z1⁻¹
      have hp2_int : Integrable p2 su2Haar := hw2_int.const_mul Z2⁻¹
      have hp1_sum : ∫ u, p1 u ∂su2Haar = 1 := by
        dsimp only [p1]
        rw [integral_const_mul, inv_mul_cancel₀ (ne_of_gt hZ1_pos)]
      have hp2_sum : ∫ u, p2 u ∂su2Haar = 1 := by
        dsimp only [p2]
        rw [integral_const_mul, inv_mul_cancel₀ (ne_of_gt hZ2_pos)]
      have hcondU : singleLinkCond S e F U = ∫ u, F (Function.update U e u) * p1 u ∂su2Haar := by
        unfold singleLinkCond
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        dsimp only [p1, w1]
        rw [hZ1_eq, mul_inv, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
        have hpos : Real.exp (-c) ≠ 0 := ne_of_gt (Real.exp_pos _)
        field_simp [hpos]
      have hcondV : singleLinkCond S e F V = ∫ u, F (Function.update V e u) * p2 u ∂su2Haar := by
        unfold singleLinkCond
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        dsimp only [p2, w2, Z2, singleLinkZ]; ring
      have hw_hi : ∀ u, w1 u ≤ Real.exp δ * w2 u := fun u => by
        dsimp only [w1, w2]
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h := (abs_le.mp (hc u)).2
        dsimp only [δ]; linarith
      have hw_lo : ∀ u, Real.exp (-δ) * w2 u ≤ w1 u := fun u => by
        dsimp only [w1, w2]
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h := (abs_le.mp (hc u)).1
        dsimp only [δ]; linarith
      have hZ_hi : Z1 ≤ Real.exp δ * Z2 := by
        dsimp only [Z1, Z2]
        rw [← integral_const_mul]
        exact integral_mono hw1_int (hw2_int.const_mul _) hw_hi
      have hp_ratio : ∀ u, Real.exp (-2 * δ) * p2 u ≤ p1 u := fun u => by
        dsimp only [p1, p2]
        have hinv : (Real.exp δ * Z2)⁻¹ ≤ Z1⁻¹ :=
          inv_anti₀ hZ1_pos hZ_hi
        calc
          Real.exp (-2 * δ) * (Z2⁻¹ * w2 u)
              = (Real.exp (-δ) * Z2⁻¹) * (Real.exp (-δ) * w2 u) := by
                have h2 : Real.exp (-2 * δ) = Real.exp (-δ) * Real.exp (-δ) := by
                  rw [← Real.exp_add]; congr 1; ring
                rw [h2]; ring
          _ = (Real.exp δ * Z2)⁻¹ * (Real.exp (-δ) * w2 u) := by
                rw [mul_inv, Real.exp_neg]
          _ ≤ Z1⁻¹ * w1 u :=
                mul_le_mul hinv (hw_lo u) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
                  (inv_pos.mpr hZ1_pos).le
      let fU : SU2 → ℝ := fun u => F (Function.update U e u)
      let fV : SU2 → ℝ := fun u => F (Function.update V e u)
      have hfU_meas : Measurable fU := hF_meas.comp hupdU
      have hfV_meas : Measurable fV := hF_meas.comp hupdV
      have hint_U1 : Integrable (fun u => fU u * p1 u) su2Haar :=
        Integrable.of_bound (hfU_meas.mul (measurable_const.mul hw1_meas)).aestronglyMeasurable
          (MF * (Z1⁻¹ * Real.exp (B - c))) (Filter.Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (inv_pos.mpr hZ1_pos) (Real.exp_pos _))]
            exact mul_le_mul (hMF _)
              (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (sub_le_sub_right ((le_abs_self _).trans (hB _)) c))
                (inv_pos.mpr hZ1_pos).le)
              (mul_pos (inv_pos.mpr hZ1_pos) (Real.exp_pos _)).le hMF_nn)
      have hint_V1 : Integrable (fun u => fV u * p1 u) su2Haar :=
        Integrable.of_bound (hfV_meas.mul (measurable_const.mul hw1_meas)).aestronglyMeasurable
          (MF * (Z1⁻¹ * Real.exp (B - c))) (Filter.Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (inv_pos.mpr hZ1_pos) (Real.exp_pos _))]
            exact mul_le_mul (hMF _)
              (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (sub_le_sub_right ((le_abs_self _).trans (hB _)) c))
                (inv_pos.mpr hZ1_pos).le)
              (mul_pos (inv_pos.mpr hZ1_pos) (Real.exp_pos _)).le hMF_nn)
      have hint_V2 : Integrable (fun u => fV u * p2 u) su2Haar :=
        Integrable.of_bound (hfV_meas.mul (measurable_const.mul hw2_meas)).aestronglyMeasurable
          (MF * (Z2⁻¹ * Real.exp B)) (Filter.Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (inv_pos.mpr hZ2_pos) (Real.exp_pos _))]
            exact mul_le_mul (hMF _)
              (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr ((le_abs_self _).trans (hB _)))
                (inv_pos.mpr hZ2_pos).le)
              (mul_pos (inv_pos.mpr hZ2_pos) (Real.exp_pos _)).le hMF_nn)
      let m : ℝ := ∫ u, fV u * p2 u ∂su2Haar

      have hterm1 : |∫ u, (fU u - fV u) * p1 u ∂su2Haar| ≤ v e' := by
        have hsub : (fun u => (fU u - fV u) * p1 u) = fun u => fU u * p1 u - fV u * p1 u := by
          funext u; ring
        have hint : Integrable (fun u => (fU u - fV u) * p1 u) su2Haar := by
          rw [hsub]; exact hint_U1.sub hint_V1
        calc
          |∫ u, (fU u - fV u) * p1 u ∂su2Haar|
              ≤ ∫ u, |(fU u - fV u) * p1 u| ∂su2Haar := abs_integral_le_integral_abs
          _ ≤ ∫ u, v e' * p1 u ∂su2Haar :=
              integral_mono hint.abs (hp1_int.const_mul (v e')) fun u => by
                have hp1_nn : 0 ≤ p1 u := mul_nonneg (inv_pos.mpr hZ1_pos).le (Real.exp_pos _).le
                rw [abs_mul, abs_of_nonneg hp1_nn]
                refine mul_le_mul_of_nonneg_right ?_ hp1_nn
                refine hF_lip.2 (Function.update U e u) (Function.update V e u) e' fun x hx => ?_
                by_cases hxe : x = e
                · subst hxe; simp
                · simp [Function.update, hxe, hUV x hx]
          _ = v e' := by rw [integral_const_mul, hp1_sum, mul_one]

      have hoscV : ∀ u : SU2, |fV u - m| ≤ v e := fun u => by
        have heq : fV u - m = ∫ u', (fV u - fV u') * p2 u' ∂su2Haar := by
          have h1 : (fun u' => (fV u - fV u') * p2 u') =
              fun u' => fV u * p2 u' - fV u' * p2 u' := by funext u'; ring
          rw [h1, integral_sub (hp2_int.const_mul (fV u)) hint_V2, integral_const_mul, hp2_sum,
            mul_one]
        rw [heq]
        have hint : Integrable (fun u' => (fV u - fV u') * p2 u') su2Haar := by
          have h1 : (fun u' => (fV u - fV u') * p2 u') =
              fun u' => fV u * p2 u' - fV u' * p2 u' := by funext u'; ring
          rw [h1]; exact (hp2_int.const_mul (fV u)).sub hint_V2
        calc
          |∫ u', (fV u - fV u') * p2 u' ∂su2Haar|
              ≤ ∫ u', |(fV u - fV u') * p2 u'| ∂su2Haar := abs_integral_le_integral_abs
          _ ≤ ∫ u', v e * p2 u' ∂su2Haar :=
              integral_mono hint.abs (hp2_int.const_mul (v e)) fun u' => by
                have hp2_nn : 0 ≤ p2 u' := mul_nonneg (inv_pos.mpr hZ2_pos).le (Real.exp_pos _).le
                rw [abs_mul, abs_of_nonneg hp2_nn]
                refine mul_le_mul_of_nonneg_right ?_ hp2_nn
                refine hF_lip.2 (Function.update V e u) (Function.update V e u') e fun x hx => ?_
                simp [Function.update, hx]
          _ = v e := by rw [integral_const_mul, hp2_sum, mul_one]

      have hterm2 : |∫ u, fV u * p1 u ∂su2Haar - ∫ u, fV u * p2 u ∂su2Haar| ≤
          C e e' * v e := by
        let q : SU2 → ℝ := fun u => p1 u - Real.exp (-2 * δ) * p2 u
        have hq_nn : ∀ u, 0 ≤ q u := fun u => sub_nonneg.mpr (hp_ratio u)
        have hq_int : Integrable q su2Haar := hp1_int.sub (hp2_int.const_mul _)
        have hq_sum : ∫ u, q u ∂su2Haar = 1 - Real.exp (-2 * δ) := by
          dsimp only [q]
          rw [integral_sub hp1_int (hp2_int.const_mul _), hp1_sum, integral_const_mul, hp2_sum,
            mul_one]
        have hiA : Integrable (fun u => fV u * p1 u - m * p1 u) su2Haar :=
          hint_V1.sub (hp1_int.const_mul m)
        have hiB1 : Integrable (fun u => Real.exp (-2 * δ) * (fV u * p2 u)) su2Haar :=
          hint_V2.const_mul _
        have hiB2 : Integrable (fun u => Real.exp (-2 * δ) * (m * p2 u)) su2Haar :=
          (hp2_int.const_mul m).const_mul _
        have hiB : Integrable
            (fun u => Real.exp (-2 * δ) * (fV u * p2 u) - Real.exp (-2 * δ) * (m * p2 u))
            su2Haar := hiB1.sub hiB2
        have hrew : ∫ u, fV u * p1 u ∂su2Haar - ∫ u, fV u * p2 u ∂su2Haar =
            ∫ u, (fV u - m) * q u ∂su2Haar := by
          have h1 : (fun u => (fV u - m) * q u) =
              fun u => (fV u * p1 u - m * p1 u) -
                (Real.exp (-2 * δ) * (fV u * p2 u) - Real.exp (-2 * δ) * (m * p2 u)) := by
            funext u; dsimp only [q]; ring
          rw [h1, integral_sub hiA hiB, integral_sub hint_V1 (hp1_int.const_mul m),
            integral_sub hiB1 hiB2, integral_const_mul, hp1_sum, integral_const_mul,
            integral_const_mul, integral_const_mul, hp2_sum]
          dsimp only [m]
          ring
        have hint_mq : Integrable (fun u => (fV u - m) * q u) su2Haar := by
          have h1 : (fun u => (fV u - m) * q u) =
              fun u => (fV u * p1 u - m * p1 u) -
                (Real.exp (-2 * δ) * (fV u * p2 u) - Real.exp (-2 * δ) * (m * p2 u)) := by
            funext u; dsimp only [q]; ring
          rw [h1]
          exact hiA.sub hiB
        rw [hrew]
        have hexp_le : 1 - Real.exp (-2 * δ) ≤ C e e' := by
          have h := Real.add_one_le_exp (-2 * δ)
          dsimp only [δ] at h
          linarith
        calc
          |∫ u, (fV u - m) * q u ∂su2Haar|
              ≤ ∫ u, |(fV u - m) * q u| ∂su2Haar := abs_integral_le_integral_abs
          _ ≤ ∫ u, v e * q u ∂su2Haar :=
              integral_mono hint_mq.abs (hq_int.const_mul (v e)) fun u => by
                rw [abs_mul, abs_of_nonneg (hq_nn u)]
                exact mul_le_mul_of_nonneg_right (hoscV u) (hq_nn u)
          _ = v e * (1 - Real.exp (-2 * δ)) := by rw [integral_const_mul, hq_sum]
          _ ≤ v e * C e e' := mul_le_mul_of_nonneg_left hexp_le (hF_lip.1 e)
          _ = C e e' * v e := mul_comm _ _

      rw [hcondU, hcondV]
      have hsplit : ∫ u, fU u * p1 u ∂su2Haar - ∫ u, fV u * p2 u ∂su2Haar =
          (∫ u, (fU u - fV u) * p1 u ∂su2Haar) +
            (∫ u, fV u * p1 u ∂su2Haar - ∫ u, fV u * p2 u ∂su2Haar) := by
        have h1 : (fun u => (fU u - fV u) * p1 u) = fun u => fU u * p1 u - fV u * p1 u := by
          funext u; ring
        rw [h1, integral_sub hint_U1 hint_V1]
        ring
      rw [hsplit]
      calc
        |(∫ u, (fU u - fV u) * p1 u ∂su2Haar) +
            (∫ u, fV u * p1 u ∂su2Haar - ∫ u, fV u * p2 u ∂su2Haar)|
            ≤ |∫ u, (fU u - fV u) * p1 u ∂su2Haar| +
              |∫ u, fV u * p1 u ∂su2Haar - ∫ u, fV u * p2 u ∂su2Haar| := abs_add_le _ _
        _ ≤ v e' + C e e' * v e := add_le_add hterm1 hterm2

lemma dobrushin_lyapunov_le {E : Type*} [Fintype E] [DecidableEq E]
    {C : E → E → ℝ} {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1)
    {d : E → ℝ} {v : E → ℝ} {e : E}
    (hv_nn : 0 ≤ v e)
    (hC_nn : ∀ e', 0 ≤ C e e') (hC_diag : C e e = 0)
    (hC_sum : ∑ e' : E, C e e' ≤ α)
    (hd_lip : ∀ e', C e e' ≠ 0 → d e' ≤ d e + 1) :
    ∑ e' : E, Real.exp ((-Real.log α) * d e') * dobrushinUpdate C e v e' ≤
      ∑ e' : E, Real.exp ((-Real.log α) * d e') * v e' := by
  let lam : ℝ := -Real.log α
  have hlam_pos : 0 < lam := neg_pos.mpr (Real.log_neg hα_pos hα_lt)
  have hexp_lam : Real.exp lam = α⁻¹ := by
    dsimp only [lam]
    rw [Real.exp_neg, Real.exp_log hα_pos]
  have hdiff :
      ∑ e' : E, Real.exp (lam * d e') * dobrushinUpdate C e v e' -
        ∑ e' : E, Real.exp (lam * d e') * v e' =
      v e * ((∑ e' : E, Real.exp (lam * d e') * C e e') - Real.exp (lam * d e)) := by
    rw [← Finset.sum_sub_distrib]
    have hsplit : ∀ e' : E,
        Real.exp (lam * d e') * dobrushinUpdate C e v e' - Real.exp (lam * d e') * v e' =
          v e * (Real.exp (lam * d e') * C e e') -
            if e' = e then v e * Real.exp (lam * d e) else 0 := fun e' => by
      dsimp only [dobrushinUpdate]
      by_cases h : e' = e
      · subst h; simp [hC_diag]; ring
      · simp [h]; ring
    simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ← Finset.mul_sum]
    ring
  have hsum_le : ∑ e' : E, Real.exp (lam * d e') * C e e' ≤ Real.exp (lam * d e) := by
    calc
      ∑ e' : E, Real.exp (lam * d e') * C e e'
          ≤ ∑ e' : E, (Real.exp lam * Real.exp (lam * d e)) * C e e' := by
            refine Finset.sum_le_sum fun e' _ => ?_
            by_cases h0 : C e e' = 0
            · simp [h0]
            · refine mul_le_mul_of_nonneg_right ?_ (hC_nn e')
              rw [← Real.exp_add]
              refine Real.exp_le_exp.mpr ?_
              have h := hd_lip e' h0
              nlinarith
      _ = Real.exp lam * Real.exp (lam * d e) * ∑ e' : E, C e e' := by
            rw [← Finset.mul_sum]
      _ ≤ Real.exp lam * Real.exp (lam * d e) * α :=
            mul_le_mul_of_nonneg_left hC_sum
              (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      _ = Real.exp (lam * d e) := by
            rw [hexp_lam]
            field_simp [ne_of_gt hα_pos]
  have hle : v e * ((∑ e' : E, Real.exp (lam * d e') * C e e') - Real.exp (lam * d e)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hv_nn (sub_nonpos.mpr hsum_le)
  dsimp only [lam] at hdiff hle
  linarith

lemma dobrushin_sweep_exists {E : Type*} [Fintype E] [DecidableEq E]
    {S : (E → SU2) → ℝ} (hS_meas : Measurable S) (hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B)
    (Bset : Finset E)
    {C : E → E → ℝ} {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1)
    (hC_nn : ∀ e e', 0 ≤ C e e') (hC_diag : ∀ e, C e e = 0)
    (hC_sum : ∀ e, e ∉ Bset → ∑ e' : E, C e e' ≤ α)
    (hvar : ∀ e, e ∉ Bset → HasSingleLinkVarBound S C e)
    {d : E → ℝ} (hd_lip : ∀ e, e ∉ Bset → ∀ e', C e e' ≠ 0 → d e' ≤ d e + 1)
    {F₀ : (E → SU2) → ℝ} (hF₀_meas : Measurable F₀)
    {MF : ℝ} (hF₀_bd : ∀ U, |F₀ U| ≤ MF)
    {v₀ : E → ℝ} (hF₀_lip : IsLinkLip F₀ v₀) :
    ∀ n : ℕ, ∃ (Fn : (E → SU2) → ℝ) (vn : E → ℝ),
      Measurable Fn ∧
      (∀ U, |Fn U| ≤ MF) ∧
      IsLinkLip Fn vn ∧
      (∑ e : E, Real.exp ((-Real.log α) * d e) * vn e ≤
        ∑ e : E, Real.exp ((-Real.log α) * d e) * v₀ e) ∧
      (∑ e ∈ Finset.univ \ Bset, vn e ≤
        (1 - (1 - α) / (max (Finset.univ \ Bset).card 1 : ℝ)) ^ n *
          ∑ e ∈ Finset.univ \ Bset, v₀ e) ∧
      (∀ (G : (E → SU2) → ℝ), Measurable G → (∃ MG : ℝ, ∀ U, |G U| ≤ MG) →
        (∀ U V, (∀ e ∈ Bset, U e = V e) → G U = G V) →
        gibbsExpect S (fun U => Fn U * G U) = gibbsExpect S (fun U => F₀ U * G U)) ∧
      (∀ (S₂ : (E → SU2) → ℝ), Measurable S₂ → (∃ B₂ : ℝ, ∀ U, |S₂ U| ≤ B₂) →
        (∀ e, e ∉ Bset → ∀ U u v,
          S (Function.update U e u) - S (Function.update U e v) =
            S₂ (Function.update U e u) - S₂ (Function.update U e v)) →
        gibbsExpect S₂ Fn = gibbsExpect S₂ F₀) := by
  let rest : Finset E := Finset.univ \ Bset
  let q : ℝ := 1 - (1 - α) / (max rest.card 1 : ℝ)
  have hq_nn : 0 ≤ q := by
    dsimp only [q]
    have h1 : (1 : ℝ) ≤ (max rest.card 1 : ℝ) := by exact_mod_cast le_max_right rest.card 1
    have hdiv : (1 - α) / (max rest.card 1 : ℝ) ≤ 1 - α :=
      div_le_self (by linarith) h1
    linarith
  intro n
  induction n with
  | zero =>
    exact ⟨F₀, v₀, hF₀_meas, hF₀_bd, hF₀_lip, le_rfl, by simp, fun _ _ _ _ => rfl,
      fun _ _ _ _ => rfl⟩
  | succ n ih =>
    rcases ih with ⟨Fn, vn, hFn_meas, hFn_bd, hFn_lip, hlyap, hrem, hGinv, hS2inv⟩
    by_cases hne : rest.Nonempty
    · obtain ⟨eStar, heStar_mem, heStar_max⟩ := Finset.exists_max_image rest vn hne
      have heStar_notB : eStar ∉ Bset := (Finset.mem_sdiff.mp heStar_mem).2
      let Fn1 := singleLinkCond S eStar Fn
      let vn1 := dobrushinUpdate C eStar vn
      refine ⟨Fn1, vn1, measurable_singleLinkCond hS_meas hFn_meas eStar,
        fun U => abs_singleLinkCond_le hS_meas hS_bd hFn_meas hFn_bd eStar U,
        isLinkLip_singleLinkCond hS_meas hS_bd hFn_meas ⟨MF, hFn_bd⟩ hFn_lip
          (hC_nn eStar) (hvar eStar heStar_notB),
        ?_, ?_, ?_, ?_⟩
      · exact (dobrushin_lyapunov_le hα_pos hα_lt (hFn_lip.1 eStar) (hC_nn eStar)
          (hC_diag eStar) (hC_sum eStar heStar_notB) (hd_lip eStar heStar_notB)).trans hlyap
      ·
        have hstep_sum : ∑ e' ∈ rest, vn1 e' ≤
            (∑ e' ∈ rest, vn e') - (1 - α) * vn eStar := by
          have hsub : ∑ e' ∈ rest, vn1 e' - ∑ e' ∈ rest, vn e' =
              vn eStar * (∑ e' ∈ rest, C eStar e') - vn eStar := by
            rw [← Finset.sum_sub_distrib]
            have hpt : ∀ e' ∈ rest, vn1 e' - vn e' =
                vn eStar * C eStar e' - if e' = eStar then vn eStar else 0 := fun e' _ => by
              dsimp only [vn1, dobrushinUpdate]
              by_cases h : e' = eStar
              · simp [h, hC_diag eStar]
              · simp [h]; ring
            rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib,
              Finset.sum_ite_eq' rest eStar]
            simp only [heStar_mem, ↓reduceIte, ← Finset.mul_sum]
          have hC_rest : ∑ e' ∈ rest, C eStar e' ≤ α :=
            (Finset.sum_le_univ_sum_of_nonneg (hC_nn eStar)).trans (hC_sum eStar heStar_notB)
          have hmul : vn eStar * (∑ e' ∈ rest, C eStar e') ≤ vn eStar * α :=
            mul_le_mul_of_nonneg_left hC_rest (hFn_lip.1 eStar)
          linarith
        have hcard_pos : 0 < (rest.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
        have hmax_eq : (max rest.card 1 : ℝ) = (rest.card : ℝ) := by
          have h1 : 1 ≤ rest.card := hne.card_pos
          exact_mod_cast max_eq_left h1
        have hsum_le_max : ∑ e' ∈ rest, vn e' ≤ (rest.card : ℝ) * vn eStar := by
          calc
            ∑ e' ∈ rest, vn e' ≤ ∑ _ ∈ rest, vn eStar :=
              Finset.sum_le_sum fun e' he' => heStar_max e' he'
            _ = (rest.card : ℝ) * vn eStar := by simp
        have hge : (∑ e' ∈ rest, vn e') / (rest.card : ℝ) ≤ vn eStar :=
          (div_le_iff₀ hcard_pos).mpr (by linarith)
        have hcontr : ∑ e' ∈ rest, vn1 e' ≤ q * ∑ e' ∈ rest, vn e' := by
          dsimp only [q]
          rw [hmax_eq]
          have h1 : (1 - α) * ((∑ e' ∈ rest, vn e') / (rest.card : ℝ)) ≤
              (1 - α) * vn eStar :=
            mul_le_mul_of_nonneg_left hge (by linarith)
          calc
            ∑ e' ∈ rest, vn1 e' ≤ (∑ e' ∈ rest, vn e') - (1 - α) * vn eStar := hstep_sum
            _ ≤ (∑ e' ∈ rest, vn e') - (1 - α) * ((∑ e' ∈ rest, vn e') / (rest.card : ℝ)) := by
                linarith
            _ = (1 - (1 - α) / (rest.card : ℝ)) * ∑ e' ∈ rest, vn e' := by ring
        calc
          ∑ e' ∈ rest, vn1 e' ≤ q * ∑ e' ∈ rest, vn e' := hcontr
          _ ≤ q * (q ^ n * ∑ e' ∈ rest, v₀ e') := mul_le_mul_of_nonneg_left hrem hq_nn
          _ = q ^ (n + 1) * ∑ e' ∈ rest, v₀ e' := by rw [pow_succ']; ring
      · intro G hG_meas hG_bd hG_dep
        have hG_indep : ∀ U u, G (Function.update U eStar u) = G U := fun U u =>
          hG_dep _ _ fun e he => by
            have hne' : e ≠ eStar := fun h => heStar_notB (h ▸ he)
            simp [Function.update, hne']
        rw [gibbsExpect_singleLinkCond_mul hS_meas hS_bd hFn_meas ⟨MF, hFn_bd⟩ hG_meas hG_bd
          eStar hG_indep, hGinv G hG_meas hG_bd hG_dep]
      · intro S₂ hS₂_meas hS₂_bd hdiff
        have hcond_eq : singleLinkCond S eStar Fn = singleLinkCond S₂ eStar Fn :=
          singleLinkCond_eq_of_diff_eq eStar Fn (hdiff eStar heStar_notB)
        dsimp only [Fn1]
        rw [hcond_eq, gibbsExpect_singleLinkCond hS₂_meas hS₂_bd hFn_meas ⟨MF, hFn_bd⟩ eStar,
          hS2inv S₂ hS₂_meas hS₂_bd hdiff]
    ·
      have hempty : rest = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      refine ⟨Fn, vn, hFn_meas, hFn_bd, hFn_lip, hlyap, ?_, hGinv, hS2inv⟩
      change ∑ e ∈ rest, vn e ≤ q ^ (n + 1) * ∑ e ∈ rest, v₀ e
      rw [hempty]
      simp

theorem dobrushin_cov_exp_decay {E : Type*} [Fintype E] [DecidableEq E]
    {S : (E → SU2) → ℝ} (hS_meas : Measurable S) (hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B)
    (Bset : Finset E)
    {C : E → E → ℝ} {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1)
    (hC_nn : ∀ e e', 0 ≤ C e e') (hC_diag : ∀ e, C e e = 0)
    (hC_sum : ∀ e, e ∉ Bset → ∑ e' : E, C e e' ≤ α)
    (hvar : ∀ e, e ∉ Bset → HasSingleLinkVarBound S C e)
    {d : E → ℝ} (hd_lip : ∀ e, e ∉ Bset → ∀ e', C e e' ≠ 0 → d e' ≤ d e + 1)
    {D : ℝ} (hD : ∀ e ∈ Bset, D ≤ d e)
    {F G : (E → SU2) → ℝ}
    (hF_meas : Measurable F) (hF_bd : ∃ MF : ℝ, ∀ U, |F U| ≤ MF)
    {v : E → ℝ} (hF_lip : IsLinkLip F v)
    (hG_meas : Measurable G) (hG_bd : ∃ MG : ℝ, ∀ U, |G U| ≤ MG)
    (hG_dep : ∀ U V, (∀ e ∈ Bset, U e = V e) → G U = G V)
    {oscG : ℝ} (hoscG : ∀ U V, |G U - G V| ≤ oscG) :
    |gibbsCov S F G| ≤
      (∑ e : E, Real.exp ((-Real.log α) * d e) * v e) * oscG *
        Real.exp (-(-Real.log α) * D) := by
  rcases hF_bd with ⟨MF, hMF⟩
  let lam : ℝ := -Real.log α
  have hlam_pos : 0 < lam := neg_pos.mpr (Real.log_neg hα_pos hα_lt)
  have hoscG_nn : 0 ≤ oscG := (abs_nonneg _).trans (hoscG (fun _ => 1) (fun _ => 1))
  let rest : Finset E := Finset.univ \ Bset
  let q : ℝ := 1 - (1 - α) / (max rest.card 1 : ℝ)
  have hq_nn : 0 ≤ q := by
    dsimp only [q]
    have h1 : (1 : ℝ) ≤ (max rest.card 1 : ℝ) := by exact_mod_cast le_max_right rest.card 1
    have hdiv : (1 - α) / (max rest.card 1 : ℝ) ≤ 1 - α := div_le_self (by linarith) h1
    linarith
  have hq_lt : q < 1 := by
    dsimp only [q]
    have hpos : 0 < (max rest.card 1 : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right rest.card 1)
    have hdiv : 0 < (1 - α) / (max rest.card 1 : ℝ) := div_pos (by linarith) hpos
    linarith
  have hstep : ∀ n : ℕ, |gibbsCov S F G| ≤
      ((∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
        q ^ n * ∑ e ∈ rest, v e) * oscG := by
    intro n
    obtain ⟨Fn, vn, hFn_meas, hFn_bd, hFn_lip, hlyap, hrem, hGinv, hS2inv⟩ :=
      dobrushin_sweep_exists hS_meas hS_bd Bset hα_pos hα_lt hC_nn hC_diag hC_sum hvar hd_lip
        hF_meas hMF hF_lip n
    have hFn_exp : gibbsExpect S Fn = gibbsExpect S F :=
      hS2inv S hS_meas hS_bd (fun _ _ _ _ _ => rfl)
    have hcov_eq : gibbsCov S F G = gibbsCov S Fn G := by
      unfold gibbsCov
      rw [hGinv G hG_meas hG_bd hG_dep, hFn_exp]
    let U0 : E → SU2 := fun _ => 1
    rw [hcov_eq, gibbsCov_eq_expect_centered hS_meas hS_bd hFn_meas ⟨MF, hFn_bd⟩ hG_meas hG_bd
      (Fn U0)]
    have hB_le : ∑ e ∈ Bset, vn e ≤
        (∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) := by
      have hmul : Real.exp (lam * D) * ∑ e ∈ Bset, vn e ≤
          ∑ e : E, Real.exp (lam * d e) * v e := by
        rw [Finset.mul_sum]
        calc
          ∑ e ∈ Bset, Real.exp (lam * D) * vn e
              ≤ ∑ e ∈ Bset, Real.exp (lam * d e) * vn e :=
                Finset.sum_le_sum fun e he =>
                  mul_le_mul_of_nonneg_right
                    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hD e he) hlam_pos.le))
                    (hFn_lip.1 e)
          _ ≤ ∑ e : E, Real.exp (lam * d e) * vn e :=
                Finset.sum_le_univ_sum_of_nonneg fun e =>
                  mul_nonneg (Real.exp_pos _).le (hFn_lip.1 e)
          _ ≤ ∑ e : E, Real.exp (lam * d e) * v e := hlyap
      calc
        ∑ e ∈ Bset, vn e = Real.exp (-lam * D) * (Real.exp (lam * D) * ∑ e ∈ Bset, vn e) := by
          rw [← mul_assoc, ← Real.exp_add]
          have h0 : -lam * D + lam * D = 0 := by ring
          rw [h0, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-lam * D) * ∑ e : E, Real.exp (lam * d e) * v e :=
          mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
        _ = (∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) := mul_comm _ _
    have hsum_split : ∑ e : E, vn e = (∑ e ∈ Bset, vn e) + ∑ e ∈ rest, vn e := by
      dsimp only [rest]
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ Bset)]
    have hbd_integrand : ∀ U : E → SU2,
        |(Fn U - Fn U0) * (G U - gibbsExpect S G)| ≤
          ((∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
            q ^ n * ∑ e ∈ rest, v e) * oscG := fun U => by
      rw [abs_mul]
      refine mul_le_mul ?_ (gibbsExpect_sub_le_of_osc hS_meas hS_bd hG_meas hG_bd hoscG U)
        (abs_nonneg _) ?_
      · calc
          |Fn U - Fn U0| ≤ ∑ e : E, vn e := hFn_lip.abs_sub_le U U0
          _ = (∑ e ∈ Bset, vn e) + ∑ e ∈ rest, vn e := hsum_split
          _ ≤ (∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
              q ^ n * ∑ e ∈ rest, v e := add_le_add hB_le hrem
      · refine add_nonneg ?_ (mul_nonneg (pow_nonneg hq_nn n)
          (Finset.sum_nonneg fun e _ => hF_lip.1 e))
        exact mul_nonneg
          (Finset.sum_nonneg fun e _ => mul_nonneg (Real.exp_pos _).le (hF_lip.1 e))
          (Real.exp_pos _).le
    exact abs_gibbsExpect_le hS_meas hS_bd
      ((hFn_meas.sub measurable_const).mul (hG_meas.sub measurable_const)) hbd_integrand
  have hlim : Tendsto
      (fun n : ℕ => ((∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
        q ^ n * ∑ e ∈ rest, v e) * oscG)
      atTop
      (nhds (((∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
        0 * ∑ e ∈ rest, v e) * oscG)) := by
    refine (((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).mul_const _).const_add _).mul_const _
  have hle := ge_of_tendsto' hlim hstep
  simp only [zero_mul, add_zero] at hle
  calc
    |gibbsCov S F G|
        ≤ (∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) * oscG := hle
    _ = (∑ e : E, Real.exp (lam * d e) * v e) * oscG * Real.exp (-lam * D) := by ring

theorem dobrushin_boundary_comparison {E : Type*} [Fintype E] [DecidableEq E]
    {S₁ S₂ : (E → SU2) → ℝ}
    (hS₁_meas : Measurable S₁) (hS₁_bd : ∃ B : ℝ, ∀ U, |S₁ U| ≤ B)
    (hS₂_meas : Measurable S₂) (hS₂_bd : ∃ B : ℝ, ∀ U, |S₂ U| ≤ B)
    (Bset : Finset E)
    (hdiff : ∀ e, e ∉ Bset → ∀ U u v,
      S₁ (Function.update U e u) - S₁ (Function.update U e v) =
        S₂ (Function.update U e u) - S₂ (Function.update U e v))
    {C : E → E → ℝ} {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1)
    (hC_nn : ∀ e e', 0 ≤ C e e') (hC_diag : ∀ e, C e e = 0)
    (hC_sum : ∀ e, e ∉ Bset → ∑ e' : E, C e e' ≤ α)
    (hvar : ∀ e, e ∉ Bset → HasSingleLinkVarBound S₁ C e)
    {d : E → ℝ} (hd_lip : ∀ e, e ∉ Bset → ∀ e', C e e' ≠ 0 → d e' ≤ d e + 1)
    {D : ℝ} (hD : ∀ e ∈ Bset, D ≤ d e)
    {F : (E → SU2) → ℝ}
    (hF_meas : Measurable F) (hF_bd : ∃ MF : ℝ, ∀ U, |F U| ≤ MF)
    {v : E → ℝ} (hF_lip : IsLinkLip F v) :
    |gibbsExpect S₁ F - gibbsExpect S₂ F| ≤
      (∑ e : E, Real.exp ((-Real.log α) * d e) * v e) *
        Real.exp (-(-Real.log α) * D) := by
  rcases hF_bd with ⟨MF, hMF⟩
  let lam : ℝ := -Real.log α
  have hlam_pos : 0 < lam := neg_pos.mpr (Real.log_neg hα_pos hα_lt)
  let rest : Finset E := Finset.univ \ Bset
  let q : ℝ := 1 - (1 - α) / (max rest.card 1 : ℝ)
  have hq_nn : 0 ≤ q := by
    dsimp only [q]
    have h1 : (1 : ℝ) ≤ (max rest.card 1 : ℝ) := by exact_mod_cast le_max_right rest.card 1
    have hdiv : (1 - α) / (max rest.card 1 : ℝ) ≤ 1 - α := div_le_self (by linarith) h1
    linarith
  have hq_lt : q < 1 := by
    dsimp only [q]
    have hpos : 0 < (max rest.card 1 : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right rest.card 1)
    have hdiv : 0 < (1 - α) / (max rest.card 1 : ℝ) := div_pos (by linarith) hpos
    linarith
  have hstep : ∀ n : ℕ, |gibbsExpect S₁ F - gibbsExpect S₂ F| ≤
      (∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
        q ^ n * ∑ e ∈ rest, v e := by
    intro n
    obtain ⟨Fn, vn, hFn_meas, hFn_bd, hFn_lip, hlyap, hrem, _, hS2inv⟩ :=
      dobrushin_sweep_exists hS₁_meas hS₁_bd Bset hα_pos hα_lt hC_nn hC_diag hC_sum hvar hd_lip
        hF_meas hMF hF_lip n
    have h1 : gibbsExpect S₁ Fn = gibbsExpect S₁ F :=
      hS2inv S₁ hS₁_meas hS₁_bd (fun _ _ _ _ _ => rfl)
    have h2 : gibbsExpect S₂ Fn = gibbsExpect S₂ F :=
      hS2inv S₂ hS₂_meas hS₂_bd hdiff
    rw [← h1, ← h2]
    have heq : gibbsExpect S₁ Fn - gibbsExpect S₂ Fn =
        gibbsExpect S₁ (fun U => Fn U - gibbsExpect S₂ Fn) := by
      rw [gibbsExpect_sub hS₁_meas hS₁_bd hFn_meas ⟨MF, hFn_bd⟩
        measurable_const ⟨|gibbsExpect S₂ Fn|, fun _ => le_rfl⟩,
        gibbsExpect_const hS₁_meas hS₁_bd]
    rw [heq]
    have hB_le : ∑ e ∈ Bset, vn e ≤
        (∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) := by
      have hmul : Real.exp (lam * D) * ∑ e ∈ Bset, vn e ≤
          ∑ e : E, Real.exp (lam * d e) * v e := by
        rw [Finset.mul_sum]
        calc
          ∑ e ∈ Bset, Real.exp (lam * D) * vn e
              ≤ ∑ e ∈ Bset, Real.exp (lam * d e) * vn e :=
                Finset.sum_le_sum fun e he =>
                  mul_le_mul_of_nonneg_right
                    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hD e he) hlam_pos.le))
                    (hFn_lip.1 e)
          _ ≤ ∑ e : E, Real.exp (lam * d e) * vn e :=
                Finset.sum_le_univ_sum_of_nonneg fun e =>
                  mul_nonneg (Real.exp_pos _).le (hFn_lip.1 e)
          _ ≤ ∑ e : E, Real.exp (lam * d e) * v e := hlyap
      calc
        ∑ e ∈ Bset, vn e = Real.exp (-lam * D) * (Real.exp (lam * D) * ∑ e ∈ Bset, vn e) := by
          rw [← mul_assoc, ← Real.exp_add]
          have h0 : -lam * D + lam * D = 0 := by ring
          rw [h0, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-lam * D) * ∑ e : E, Real.exp (lam * d e) * v e :=
          mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
        _ = (∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) := mul_comm _ _
    have hsum_split : ∑ e : E, vn e = (∑ e ∈ Bset, vn e) + ∑ e ∈ rest, vn e := by
      dsimp only [rest]
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ Bset)]
    refine abs_gibbsExpect_le hS₁_meas hS₁_bd (hFn_meas.sub measurable_const) fun U => ?_
    calc
      |Fn U - gibbsExpect S₂ Fn| ≤ ∑ e : E, vn e :=
        gibbsExpect_sub_le_of_osc hS₂_meas hS₂_bd hFn_meas ⟨MF, hFn_bd⟩
          (fun U' V' => hFn_lip.abs_sub_le U' V') U
      _ = (∑ e ∈ Bset, vn e) + ∑ e ∈ rest, vn e := hsum_split
      _ ≤ (∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
          q ^ n * ∑ e ∈ rest, v e := add_le_add hB_le hrem
  have hlim : Tendsto
      (fun n : ℕ => (∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
        q ^ n * ∑ e ∈ rest, v e)
      atTop
      (nhds ((∑ e : E, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
        0 * ∑ e ∈ rest, v e)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).mul_const _).const_add _
  have hle := ge_of_tendsto' hlim hstep
  simpa only [zero_mul, add_zero] using hle

end DobrushinContraction

section StrongCoupling4D

def torusDist {n : ℕ} (a b : Fin n) : ℕ :=
  if a.val ≤ b.val then min (b.val - a.val) (n - (b.val - a.val))
  else min (a.val - b.val) (n - (a.val - b.val))

lemma torusDist_self {n : ℕ} (a : Fin n) : torusDist a a = 0 := by
  simp [torusDist]

lemma torusDist_comm {n : ℕ} (a b : Fin n) : torusDist a b = torusDist b a := by
  unfold torusDist
  have ha := a.isLt; have hb := b.isLt
  split_ifs <;> omega

lemma torusDist_triangle {n : ℕ} (a b c : Fin n) :
    torusDist a c ≤ torusDist a b + torusDist b c := by
  unfold torusDist
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  split_ifs <;> omega

lemma torusDist_finSuccMod_le {n : ℕ} [NeZero n] (a : Fin n) :
    torusDist a (finSuccMod a) ≤ 1 := by
  unfold torusDist finSuccMod
  have ha := a.isLt
  by_cases hlast : a.val + 1 = n
  · simp only [hlast, Nat.mod_self]
    split_ifs <;> omega
  · have hlt : a.val + 1 < n := by omega
    simp only [Nat.mod_eq_of_lt hlt]
    split_ifs <;> omega

lemma torusDist_finPredMod_le {n : ℕ} [NeZero n] (a : Fin n) :
    torusDist a (finPredMod a) ≤ 1 := by
  have h : torusDist a (finPredMod a) = torusDist (finPredMod a) (finSuccMod (finPredMod a)) := by
    rw [torusDist_comm, finSuccMod_finPredMod]
  rw [h]
  exact torusDist_finSuccMod_le (finPredMod a)

def spatialDist3 {L : ℕ} (x y : Fin L × Fin L × Fin L) : ℕ :=
  max (torusDist x.1 y.1) (max (torusDist x.2.1 y.2.1) (torusDist x.2.2 y.2.2))

def siteDist4 {L T : ℕ} (x y : Site4 L T) : ℕ :=
  max (max (torusDist x.1 y.1) (torusDist x.2.1 y.2.1))
    (max (torusDist x.2.2.1 y.2.2.1) (torusDist x.2.2.2 y.2.2.2))

def linkDist4 {L T : ℕ} (e₁ e₂ : Link4 L T) : ℕ := siteDist4 e₁.1 e₂.1

lemma siteDist4_self {L T : ℕ} (x : Site4 L T) : siteDist4 x x = 0 := by
  simp [siteDist4, torusDist_self]

lemma siteDist4_comm {L T : ℕ} (x y : Site4 L T) : siteDist4 x y = siteDist4 y x := by
  simp only [siteDist4, torusDist_comm]

lemma siteDist4_triangle {L T : ℕ} (x y z : Site4 L T) :
    siteDist4 x z ≤ siteDist4 x y + siteDist4 y z := by
  unfold siteDist4
  have h0 := torusDist_triangle x.1 y.1 z.1
  have h1 := torusDist_triangle x.2.1 y.2.1 z.2.1
  have h2 := torusDist_triangle x.2.2.1 y.2.2.1 z.2.2.1
  have h3 := torusDist_triangle x.2.2.2 y.2.2.2 z.2.2.2
  omega

lemma spatialDist3_le_siteDist4 {L T : ℕ} (x y : Site4 L T) :
    spatialDist3 (x.1, x.2.1, x.2.2.1) (y.1, y.2.1, y.2.2.1) ≤ siteDist4 x y := by
  dsimp only [spatialDist3, siteDist4]; omega

lemma torusDist_time_le_siteDist4 {L T : ℕ} (x y : Site4 L T) :
    torusDist x.2.2.2 y.2.2.2 ≤ siteDist4 x y := by
  dsimp only [siteDist4]; omega

lemma siteDist4_stepSite4_le {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T) (μ : Fin 4) :
    siteDist4 x (stepSite4 x μ) ≤ 1 := by
  fin_cases μ <;>
    simp [siteDist4, stepSite4, torusDist_self, torusDist_finSuccMod_le]

lemma siteDist4_stepSite4_stepSite4_le {L T : ℕ} [NeZero L] [NeZero T]
    (x : Site4 L T) {μ ν : Fin 4} (hne : μ ≠ ν) :
    siteDist4 (stepSite4 x μ) (stepSite4 x ν) ≤ 1 := by
  fin_cases μ <;> fin_cases ν <;>
    first
    | exact absurd rfl hne
    | simp [siteDist4, stepSite4, torusDist_self, torusDist_finSuccMod_le,
        torusDist_comm (finSuccMod _)]

def linkSetDist4 {L T : ℕ} (A : Finset (Link4 L T)) (hA : A.Nonempty) (e : Link4 L T) : ℕ :=
  A.inf' hA fun a => linkDist4 a e

def linkFinsetDist4 {L T : ℕ} (A B : Finset (Link4 L T)) (hA : A.Nonempty) (hB : B.Nonempty) : ℕ :=
  B.inf' hB fun b => linkSetDist4 A hA b

lemma linkSetDist4_eq_zero_of_mem {L T : ℕ} {A : Finset (Link4 L T)} (hA : A.Nonempty)
    {e : Link4 L T} (he : e ∈ A) :
    linkSetDist4 A hA e = 0 := by
  have hle : linkSetDist4 A hA e ≤ linkDist4 e e := Finset.inf'_le _ he
  rw [linkDist4, siteDist4_self] at hle
  omega

lemma linkSetDist4_lip {L T : ℕ} (A : Finset (Link4 L T)) (hA : A.Nonempty)
    {e e' : Link4 L T} (hstep : linkDist4 e e' ≤ 1) :
    linkSetDist4 A hA e' ≤ linkSetDist4 A hA e + 1 := by
  obtain ⟨a, ha, ha_eq⟩ := Finset.exists_mem_eq_inf' hA (fun a => linkDist4 a e)
  have h1 : linkSetDist4 A hA e' ≤ linkDist4 a e' := Finset.inf'_le _ ha
  have h2 : linkDist4 a e' ≤ linkDist4 a e + linkDist4 e e' := siteDist4_triangle a.1 e.1 e'.1
  have h3 : linkSetDist4 A hA e = linkDist4 a e := ha_eq
  omega

def plaqLinks4 {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T) (μ ν : Fin 4) :
    Finset (Link4 L T) :=
  {(x, μ), (stepSite4 x μ, ν), (stepSite4 x ν, μ), (x, ν)}

lemma card_plaqLinks4_le {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T) (μ ν : Fin 4) :
    (plaqLinks4 x μ ν).card ≤ 4 := by
  unfold plaqLinks4
  calc
    ({(x, μ), (stepSite4 x μ, ν), (stepSite4 x ν, μ), (x, ν)} : Finset (Link4 L T)).card
        ≤ ({(stepSite4 x μ, ν), (stepSite4 x ν, μ), (x, ν)} : Finset (Link4 L T)).card + 1 :=
          Finset.card_insert_le _ _
    _ ≤ ({(stepSite4 x ν, μ), (x, ν)} : Finset (Link4 L T)).card + 1 + 1 := by
          gcongr; exact Finset.card_insert_le _ _
    _ ≤ ({(x, ν)} : Finset (Link4 L T)).card + 1 + 1 + 1 := by
          gcongr; exact Finset.card_insert_le _ _
    _ = 4 := by simp

lemma plaquetteHol4_congr_plaqLinks4 {L T : ℕ} [NeZero L] [NeZero T]
    {U V : Config4 L T} {x : Site4 L T} {μ ν : Fin 4}
    (h : ∀ e ∈ plaqLinks4 x μ ν, U e = V e) :
    plaquetteHol4 U x μ ν = plaquetteHol4 V x μ ν := by
  unfold plaquetteHol4
  have h1 : U (x, μ) = V (x, μ) := h _ (by simp [plaqLinks4])
  have h2 : U (stepSite4 x μ, ν) = V (stepSite4 x μ, ν) := h _ (by simp [plaqLinks4])
  have h3 : U (stepSite4 x ν, μ) = V (stepSite4 x ν, μ) := h _ (by simp [plaqLinks4])
  have h4 : U (x, ν) = V (x, ν) := h _ (by simp [plaqLinks4])
  rw [h1, h2, h3, h4]

def incidentPlaqs4 {L T : ℕ} [NeZero L] [NeZero T] (e : Link4 L T) :
    Finset (Site4 L T × (Fin 4 × Fin 4)) :=
  (Finset.univ.filter fun γ : Fin 4 => γ ≠ e.2).biUnion fun γ =>
    let p : Fin 4 × Fin 4 := if e.2 < γ then (e.2, γ) else (γ, e.2)
    {(e.1, p), (backSite4 e.1 γ, p)}

lemma card_incidentPlaqs4_le {L T : ℕ} [NeZero L] [NeZero T] (e : Link4 L T) :
    (incidentPlaqs4 e).card ≤ 6 := by
  unfold incidentPlaqs4
  calc
    ((Finset.univ.filter fun γ : Fin 4 => γ ≠ e.2).biUnion fun γ =>
        let p : Fin 4 × Fin 4 := if e.2 < γ then (e.2, γ) else (γ, e.2)
        {(e.1, p), (backSite4 e.1 γ, p)}).card
        ≤ ∑ γ ∈ Finset.univ.filter (fun γ : Fin 4 => γ ≠ e.2),
            ({(e.1, if e.2 < γ then (e.2, γ) else (γ, e.2)),
              (backSite4 e.1 γ, if e.2 < γ then (e.2, γ) else (γ, e.2))} :
              Finset (Site4 L T × (Fin 4 × Fin 4))).card := Finset.card_biUnion_le
    _ ≤ ∑ _γ ∈ Finset.univ.filter (fun γ : Fin 4 => γ ≠ e.2), 2 :=
          Finset.sum_le_sum fun _ _ => Finset.card_le_two
    _ = (Finset.univ.filter fun γ : Fin 4 => γ ≠ e.2).card * 2 := by simp
    _ = 6 := by
          have h3 : ∀ α : Fin 4, (Finset.univ.filter fun γ : Fin 4 => γ ≠ α).card = 3 := by
            intro α; fin_cases α <;> decide
          rw [h3 e.2]

lemma mem_incidentPlaqs4_of_mem_plaqLinks4 {L T : ℕ} [NeZero L] [NeZero T]
    {x : Site4 L T} {p : Fin 4 × Fin 4} (hp : p ∈ plaqPairs4)
    {e : Link4 L T} (he : e ∈ plaqLinks4 x p.1 p.2) :
    (x, p) ∈ incidentPlaqs4 e := by
  rcases p with ⟨μ, ν⟩
  have hlt : μ < ν := (Finset.mem_filter.mp hp).2
  have hne : μ ≠ ν := ne_of_lt hlt
  simp only [plaqLinks4, Finset.mem_insert, Finset.mem_singleton] at he
  simp only [incidentPlaqs4, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  rcases he with rfl | rfl | rfl | rfl
  · refine ⟨ν, hne.symm, ?_⟩
    simp [hlt]
  · refine ⟨μ, hne, ?_⟩
    have hnlt : ¬ν < μ := not_lt_of_gt hlt
    simp [hnlt, backSite4_stepSite4]
  · refine ⟨ν, hne.symm, ?_⟩
    simp [hlt, backSite4_stepSite4]
  · refine ⟨μ, hne, ?_⟩
    have hnlt : ¬ν < μ := not_lt_of_gt hlt
    simp [hnlt]

lemma mem_plaqLinks4_of_mem_incidentPlaqs4 {L T : ℕ} [NeZero L] [NeZero T]
    {e : Link4 L T} {qp : Site4 L T × (Fin 4 × Fin 4)} (hqp : qp ∈ incidentPlaqs4 e) :
    e ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2 ∧ qp.2 ∈ plaqPairs4 := by
  simp only [incidentPlaqs4, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton] at hqp
  rcases hqp with ⟨γ, hγ, rfl | rfl⟩
  · by_cases hlt : e.2 < γ
    · simp [hlt, plaqLinks4, plaqPairs4]
    · have hgt : γ < e.2 := lt_of_le_of_ne (not_lt.mp hlt) hγ
      simp [hlt, plaqLinks4, plaqPairs4, hgt]
  · by_cases hlt : e.2 < γ
    · simp [hlt, plaqLinks4, plaqPairs4, stepSite4_backSite4]
    · have hgt : γ < e.2 := lt_of_le_of_ne (not_lt.mp hlt) hγ
      simp [hlt, plaqLinks4, plaqPairs4, stepSite4_backSite4, hgt]

lemma siteDist4_le_one_of_mem_plaqLinks4 {L T : ℕ} [NeZero L] [NeZero T]
    {x : Site4 L T} {μ ν : Fin 4} (hne : μ ≠ ν)
    {e₁ e₂ : Link4 L T} (h1 : e₁ ∈ plaqLinks4 x μ ν) (h2 : e₂ ∈ plaqLinks4 x μ ν) :
    siteDist4 e₁.1 e₂.1 ≤ 1 := by
  have hbase : ∀ e : Link4 L T, e ∈ plaqLinks4 x μ ν →
      e.1 = x ∨ e.1 = stepSite4 x μ ∨ e.1 = stepSite4 x ν := fun e he => by
    simp only [plaqLinks4, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
  rcases hbase e₁ h1 with h1' | h1' | h1' <;> rcases hbase e₂ h2 with h2' | h2' | h2' <;>
    rw [h1', h2']
  · rw [siteDist4_self]; omega
  · exact siteDist4_stepSite4_le x μ
  · exact siteDist4_stepSite4_le x ν
  · rw [siteDist4_comm]; exact siteDist4_stepSite4_le x μ
  · rw [siteDist4_self]; omega
  · exact siteDist4_stepSite4_stepSite4_le x hne
  · rw [siteDist4_comm]; exact siteDist4_stepSite4_le x ν
  · exact siteDist4_stepSite4_stepSite4_le x hne.symm
  · rw [siteDist4_self]; omega

def wilsonWeightedAction4 {L T : ℕ} [NeZero L] [NeZero T]
    (w : Site4 L T → Fin 4 × Fin 4 → ℝ) (U : Config4 L T) : ℝ :=
  ∑ x : Site4 L T, ∑ p ∈ plaqPairs4, w x p * SU2.normTrace (plaquetteHol4 U x p.1 p.2)

lemma continuous_wilsonWeightedAction4 {L T : ℕ} [NeZero L] [NeZero T]
    (w : Site4 L T → Fin 4 × Fin 4 → ℝ) :
    Continuous (wilsonWeightedAction4 w) :=
  continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun p _ =>
    continuous_const.mul (SU2.continuous_normTrace.comp (continuous_plaquetteHol4 x p.1 p.2))

lemma bounded_wilsonWeightedAction4 {L T : ℕ} [NeZero L] [NeZero T]
    (w : Site4 L T → Fin 4 × Fin 4 → ℝ) :
    ∃ B : ℝ, ∀ U : Config4 L T, |wilsonWeightedAction4 w U| ≤ B := by
  refine ⟨∑ x : Site4 L T, ∑ p ∈ plaqPairs4, |w x p|, fun U => ?_⟩
  unfold wilsonWeightedAction4
  calc
    |∑ x : Site4 L T, ∑ p ∈ plaqPairs4, w x p * SU2.normTrace (plaquetteHol4 U x p.1 p.2)|
        ≤ ∑ x : Site4 L T, |∑ p ∈ plaqPairs4, w x p * SU2.normTrace (plaquetteHol4 U x p.1 p.2)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : Site4 L T, ∑ p ∈ plaqPairs4, |w x p * SU2.normTrace (plaquetteHol4 U x p.1 p.2)| :=
          Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : Site4 L T, ∑ p ∈ plaqPairs4, |w x p| := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun p _ => ?_
          rw [abs_mul]
          calc
            |w x p| * |SU2.normTrace (plaquetteHol4 U x p.1 p.2)| ≤ |w x p| * 1 :=
              mul_le_mul_of_nonneg_left (SU2.abs_normTrace_le_one _) (abs_nonneg _)
            _ = |w x p| := mul_one _

lemma wilsonAction4_eq_weighted {L T : ℕ} [NeZero L] [NeZero T] (β : ℝ) :
    wilsonAction4 (L := L) (T := T) β = wilsonWeightedAction4 (fun _ _ => β) := by
  funext U
  unfold wilsonAction4 wilsonWeightedAction4
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]

lemma wilsonOpenAction4_eq_weighted {L M : ℕ} [NeZero L] [NeZero (2 * M)] (β : ℝ) :
    wilsonOpenAction4 (L := L) (M := M) β =
      wilsonWeightedAction4 (fun x p => if p.2.val < 3 ∨ x.2.2.2.val < 2 * M - 1 then β else 0) := by
  funext U
  unfold wilsonOpenAction4 wilsonWeightedAction4
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : p.2.val < 3 ∨ x.2.2.2.val < 2 * M - 1 <;> simp [h]

def wilson4DMatrix {L T : ℕ} [NeZero L] [NeZero T] (β : ℝ) (e e' : Link4 L T) : ℝ :=
  if e' = e then 0
  else ∑ qp ∈ incidentPlaqs4 e, if e' ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2 then 4 * β else 0

lemma wilson4DMatrix_nonneg {L T : ℕ} [NeZero L] [NeZero T] {β : ℝ} (hβ : 0 ≤ β)
    (e e' : Link4 L T) :
    0 ≤ wilson4DMatrix β e e' := by
  unfold wilson4DMatrix
  split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg fun qp _ => by split_ifs <;> linarith

lemma wilson4DMatrix_diag {L T : ℕ} [NeZero L] [NeZero T] (β : ℝ) (e : Link4 L T) :
    wilson4DMatrix β e e = 0 := by
  simp [wilson4DMatrix]

lemma wilson4DMatrix_row_sum_le {L T : ℕ} [NeZero L] [NeZero T] {β : ℝ} (hβ : 0 ≤ β)
    (e : Link4 L T) :
    ∑ e' : Link4 L T, wilson4DMatrix β e e' ≤ 72 * β := by
  have hrew : ∀ e' : Link4 L T, wilson4DMatrix β e e' =
      ∑ qp ∈ incidentPlaqs4 e,
        if e' ∈ (plaqLinks4 qp.1 qp.2.1 qp.2.2).erase e then 4 * β else 0 := fun e' => by
    unfold wilson4DMatrix
    by_cases he' : e' = e
    · subst he'
      simp
    · simp only [he', ↓reduceIte]
      refine Finset.sum_congr rfl fun qp _ => ?_
      simp [Finset.mem_erase, he']
  simp_rw [hrew]
  rw [Finset.sum_comm]
  calc
    (∑ qp ∈ incidentPlaqs4 e,
        ∑ e' : Link4 L T, if e' ∈ (plaqLinks4 qp.1 qp.2.1 qp.2.2).erase e then 4 * β else 0)
        = ∑ qp ∈ incidentPlaqs4 e,
            (((plaqLinks4 qp.1 qp.2.1 qp.2.2).erase e).card : ℝ) * (4 * β) := by
          refine Finset.sum_congr rfl fun qp _ => ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ _qp ∈ incidentPlaqs4 e, (3 : ℝ) * (4 * β) := by
          refine Finset.sum_le_sum fun qp hqp => ?_
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          have hmem := (mem_plaqLinks4_of_mem_incidentPlaqs4 hqp).1
          have hcard4 := card_plaqLinks4_le qp.1 qp.2.1 qp.2.2
          have hcard3 : ((plaqLinks4 qp.1 qp.2.1 qp.2.2).erase e).card ≤ 3 := by
            rw [Finset.card_erase_of_mem hmem]
            omega
          exact_mod_cast hcard3
    _ = ((incidentPlaqs4 e).card : ℝ) * (12 * β) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 6 * (12 * β) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          exact_mod_cast card_incidentPlaqs4_le e
    _ = 72 * β := by ring

lemma siteDist4_of_wilson4DMatrix_ne_zero {L T : ℕ} [NeZero L] [NeZero T]
    {β : ℝ} {e e' : Link4 L T} (hne : wilson4DMatrix β e e' ≠ 0) :
    siteDist4 e.1 e'.1 ≤ 1 := by
  unfold wilson4DMatrix at hne
  by_cases heq : e' = e
  · simp [heq] at hne
  · simp only [heq, ↓reduceIte] at hne
    obtain ⟨qp, hqp, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have he'_mem : e' ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2 := by
      by_contra hnot
      simp [hnot] at hterm
    obtain ⟨he_mem, hpair⟩ := mem_plaqLinks4_of_mem_incidentPlaqs4 hqp
    have hpne : qp.2.1 ≠ qp.2.2 := ne_of_lt (Finset.mem_filter.mp hpair).2
    exact siteDist4_le_one_of_mem_plaqLinks4 hpne he_mem he'_mem

lemma hasSingleLinkVarBound_wilsonWeightedAction4 {L T : ℕ} [NeZero L] [NeZero T]
    {w : Site4 L T → Fin 4 × Fin 4 → ℝ} {β : ℝ} (hw : ∀ x p, |w x p| ≤ β) (e : Link4 L T) :
    HasSingleLinkVarBound (wilsonWeightedAction4 w) (wilson4DMatrix β) e := by
  intro e' he' U V hUV
  refine ⟨∑ x : Site4 L T, ∑ p ∈ plaqPairs4,
    if (x, p) ∈ incidentPlaqs4 e then 0
    else w x p * (SU2.normTrace (plaquetteHol4 U x p.1 p.2) -
      SU2.normTrace (plaquetteHol4 V x p.1 p.2)), fun u => ?_⟩
  have hdiff : (wilsonWeightedAction4 w (Function.update U e u) -
        wilsonWeightedAction4 w (Function.update V e u)) -
      (∑ x : Site4 L T, ∑ p ∈ plaqPairs4,
        if (x, p) ∈ incidentPlaqs4 e then 0
        else w x p * (SU2.normTrace (plaquetteHol4 U x p.1 p.2) -
          SU2.normTrace (plaquetteHol4 V x p.1 p.2))) =
      ∑ qp ∈ incidentPlaqs4 e,
        w qp.1 qp.2 * (SU2.normTrace (plaquetteHol4 (Function.update U e u) qp.1 qp.2.1 qp.2.2) -
          SU2.normTrace (plaquetteHol4 (Function.update V e u) qp.1 qp.2.1 qp.2.2)) := by
    unfold wilsonWeightedAction4
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    have hinner : ∀ x : Site4 L T,
        (∑ p ∈ plaqPairs4, w x p * SU2.normTrace (plaquetteHol4 (Function.update U e u) x p.1 p.2) -
          ∑ p ∈ plaqPairs4, w x p * SU2.normTrace (plaquetteHol4 (Function.update V e u) x p.1 p.2)) -
        (∑ p ∈ plaqPairs4, if (x, p) ∈ incidentPlaqs4 e then 0
          else w x p * (SU2.normTrace (plaquetteHol4 U x p.1 p.2) -
            SU2.normTrace (plaquetteHol4 V x p.1 p.2))) =
        ∑ p ∈ plaqPairs4, if (x, p) ∈ incidentPlaqs4 e then
          w x p * (SU2.normTrace (plaquetteHol4 (Function.update U e u) x p.1 p.2) -
            SU2.normTrace (plaquetteHol4 (Function.update V e u) x p.1 p.2))
        else 0 := fun x => by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      by_cases hinc : (x, p) ∈ incidentPlaqs4 e
      · simp only [hinc, ↓reduceIte]; ring
      · simp only [hinc, ↓reduceIte]
        have he_not : e ∉ plaqLinks4 x p.1 p.2 := fun hmem =>
          hinc (mem_incidentPlaqs4_of_mem_plaqLinks4 hp hmem)
        have hUeq : plaquetteHol4 (Function.update U e u) x p.1 p.2 = plaquetteHol4 U x p.1 p.2 :=
          plaquetteHol4_congr_plaqLinks4 fun l hl => by
            have hle : l ≠ e := fun h => he_not (h ▸ hl)
            simp [Function.update, hle]
        have hVeq : plaquetteHol4 (Function.update V e u) x p.1 p.2 = plaquetteHol4 V x p.1 p.2 :=
          plaquetteHol4_congr_plaqLinks4 fun l hl => by
            have hle : l ≠ e := fun h => he_not (h ▸ hl)
            simp [Function.update, hle]
        rw [hUeq, hVeq]; ring
    simp_rw [hinner]
    rw [← Finset.sum_product']
    have hsub : incidentPlaqs4 e ⊆ Finset.univ ×ˢ plaqPairs4 := fun qp hqp =>
      Finset.mem_product.mpr ⟨Finset.mem_univ _, (mem_plaqLinks4_of_mem_incidentPlaqs4 hqp).2⟩
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
  rw [hdiff]
  have hmat : wilson4DMatrix β e e' / 2 =
      ∑ qp ∈ incidentPlaqs4 e, if e' ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2 then 2 * β else 0 := by
    unfold wilson4DMatrix
    simp only [he', ↓reduceIte, Finset.sum_div]
    refine Finset.sum_congr rfl fun qp _ => ?_
    split_ifs <;> ring
  rw [hmat]
  calc
    |∑ qp ∈ incidentPlaqs4 e,
        w qp.1 qp.2 * (SU2.normTrace (plaquetteHol4 (Function.update U e u) qp.1 qp.2.1 qp.2.2) -
          SU2.normTrace (plaquetteHol4 (Function.update V e u) qp.1 qp.2.1 qp.2.2))|
        ≤ ∑ qp ∈ incidentPlaqs4 e,
          |w qp.1 qp.2 * (SU2.normTrace (plaquetteHol4 (Function.update U e u) qp.1 qp.2.1 qp.2.2) -
            SU2.normTrace (plaquetteHol4 (Function.update V e u) qp.1 qp.2.1 qp.2.2))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ qp ∈ incidentPlaqs4 e, if e' ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2 then 2 * β else 0 := by
          refine Finset.sum_le_sum fun qp _ => ?_
          by_cases hmem : e' ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2
          · simp only [hmem, ↓reduceIte, abs_mul]
            have htr : |SU2.normTrace (plaquetteHol4 (Function.update U e u) qp.1 qp.2.1 qp.2.2) -
                SU2.normTrace (plaquetteHol4 (Function.update V e u) qp.1 qp.2.1 qp.2.2)| ≤ 2 := by
              calc
                _ ≤ |SU2.normTrace (plaquetteHol4 (Function.update U e u) qp.1 qp.2.1 qp.2.2)| +
                    |SU2.normTrace (plaquetteHol4 (Function.update V e u) qp.1 qp.2.1 qp.2.2)| :=
                  abs_sub _ _
                _ ≤ 1 + 1 := add_le_add (SU2.abs_normTrace_le_one _) (SU2.abs_normTrace_le_one _)
                _ = 2 := by norm_num
            calc
              |w qp.1 qp.2| * |SU2.normTrace (plaquetteHol4 (Function.update U e u) qp.1 qp.2.1 qp.2.2) -
                  SU2.normTrace (plaquetteHol4 (Function.update V e u) qp.1 qp.2.1 qp.2.2)|
                  ≤ β * 2 := mul_le_mul (hw qp.1 qp.2) htr (abs_nonneg _)
                    ((abs_nonneg _).trans (hw qp.1 qp.2))
              _ = 2 * β := mul_comm _ _
          · simp only [hmem, ↓reduceIte]
            have hhol : plaquetteHol4 (Function.update U e u) qp.1 qp.2.1 qp.2.2 =
                plaquetteHol4 (Function.update V e u) qp.1 qp.2.1 qp.2.2 :=
              plaquetteHol4_congr_plaqLinks4 fun l hl => by
                by_cases hle : l = e
                · subst hle; simp
                · have hle' : l ≠ e' := fun h => hmem (h ▸ hl)
                  simp [Function.update, hle, hUV l hle']
            simp [hhol]

def wilsonCov4 (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ)
    (F G : Config4 L T → ℝ) : ℝ :=
  wilsonExpect4 L T β (fun U => F U * G U) - wilsonExpect4 L T β F * wilsonExpect4 L T β G

lemma wilsonExpect4_eq_gibbsExpect (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ)
    (F : Config4 L T → ℝ) :
    wilsonExpect4 L T β F = gibbsExpect (wilsonAction4 (L := L) (T := T) β) F := rfl

lemma wilsonOpenExpect4_eq_gibbsExpect (L M : ℕ) [NeZero L] [NeZero (2 * M)] (β : ℝ)
    (F : Config4 L (2 * M) → ℝ) :
    wilsonOpenExpect4 L M β F = gibbsExpect (wilsonOpenAction4 (L := L) (M := M) β) F := rfl

lemma wilsonCov4_eq_gibbsCov (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ)
    (F G : Config4 L T → ℝ) :
    wilsonCov4 L T β F G = gibbsCov (wilsonAction4 (L := L) (T := T) β) F G := rfl

theorem wilson4D_strong_coupling_decay (L T : ℕ) [NeZero L] [NeZero T]
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 72)
    (A B : Finset (Link4 L T)) (hA : A.Nonempty) (hB : B.Nonempty)
    {F G : Config4 L T → ℝ}
    (hF_meas : Measurable F) (hF_bd : ∃ MF : ℝ, ∀ U, |F U| ≤ MF)
    {v : Link4 L T → ℝ} (hF_lip : IsLinkLip F v) (hv_supp : ∀ e, e ∉ A → v e = 0)
    (hG_meas : Measurable G) (hG_bd : ∃ MG : ℝ, ∀ U, |G U| ≤ MG)
    (hG_dep : ∀ U V, (∀ e ∈ B, U e = V e) → G U = G V)
    {oscG : ℝ} (hoscG : ∀ U V, |G U - G V| ≤ oscG) :
    |wilsonCov4 L T β F G| ≤
      (∑ e ∈ A, v e) * oscG *
        Real.exp (-(-Real.log (72 * β)) * (linkFinsetDist4 A B hA hB : ℝ)) := by
  rw [wilsonCov4_eq_gibbsCov]
  have hS_eq := wilsonAction4_eq_weighted (L := L) (T := T) β
  have hS_meas : Measurable (wilsonAction4 (L := L) (T := T) β) :=
    (continuous_wilsonAction4 β).measurable
  have hS_bd : ∃ B0 : ℝ, ∀ U : Config4 L T, |wilsonAction4 β U| ≤ B0 := by
    rw [hS_eq]; exact bounded_wilsonWeightedAction4 _
  have hα_pos : 0 < 72 * β := by linarith
  have hα_lt : 72 * β < 1 := by linarith
  have hvar : ∀ e : Link4 L T, HasSingleLinkVarBound (wilsonAction4 β) (wilson4DMatrix β) e := by
    intro e
    rw [hS_eq]
    exact hasSingleLinkVarBound_wilsonWeightedAction4 (fun _ _ => by rw [abs_of_pos hβ_pos]) e
  let d : Link4 L T → ℝ := fun e => (linkSetDist4 A hA e : ℝ)
  have hd_lip : ∀ e, e ∉ B → ∀ e', wilson4DMatrix β e e' ≠ 0 → d e' ≤ d e + 1 := by
    intro e _ e' hne
    have hstep : linkDist4 e e' ≤ 1 := siteDist4_of_wilson4DMatrix_ne_zero hne
    have hnat := linkSetDist4_lip A hA hstep
    dsimp only [d]
    exact_mod_cast hnat
  have hD : ∀ e ∈ B, (linkFinsetDist4 A B hA hB : ℝ) ≤ d e := fun e he => by
    dsimp only [d]
    exact_mod_cast Finset.inf'_le (fun b => linkSetDist4 A hA b) he
  have hdec := dobrushin_cov_exp_decay hS_meas hS_bd B hα_pos hα_lt
    (wilson4DMatrix_nonneg hβ_pos.le) (wilson4DMatrix_diag β)
    (fun e _ => wilson4DMatrix_row_sum_le hβ_pos.le e)
    (fun e _ => hvar e) hd_lip hD hF_meas hF_bd hF_lip hG_meas hG_bd hG_dep hoscG
  have hpref : ∑ e : Link4 L T, Real.exp ((-Real.log (72 * β)) * d e) * v e = ∑ e ∈ A, v e := by
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    · refine Finset.sum_congr rfl fun e he => ?_
      have hd0 : d e = 0 := by
        dsimp only [d]
        exact_mod_cast linkSetDist4_eq_zero_of_mem hA he
      simp [hd0]
    · intro e _ heA
      simp [hv_supp e heA]
  rwa [hpref] at hdec

lemma measurable_polyakovLoop4 {L T : ℕ} [NeZero L] [NeZero T]
    (x : Fin L × Fin L × Fin L) :
    Measurable (fun U : Config4 L T => polyakovLoop4 U x) := by
  have hfold : ∀ (l : List (Fin T)),
      Continuous (fun U : Config4 L T =>
        l.foldl (fun acc t => acc * U ((x.1, x.2.1, x.2.2, t), 3)) 1) := by
    intro l
    suffices ∀ (acc : Config4 L T → SU2), Continuous acc →
        Continuous (fun U : Config4 L T =>
          l.foldl (fun a t => a * U ((x.1, x.2.1, x.2.2, t), 3)) (acc U)) from
      this (fun _ => 1) continuous_const
    induction l with
    | nil => intro acc hacc; exact hacc
    | cons t ts ih =>
      intro acc hacc
      exact ih (fun U => acc U * U ((x.1, x.2.1, x.2.2, t), 3))
        (hacc.mul (continuous_apply _))
  exact (SU2.continuous_normTrace.comp (hfold (List.finRange T))).measurable

lemma polyakovLoop4_dep {L T : ℕ} [NeZero L] [NeZero T]
    (x : Fin L × Fin L × Fin L) {U V : Config4 L T}
    (h : ∀ t : Fin T, U ((x.1, x.2.1, x.2.2, t), 3) = V ((x.1, x.2.1, x.2.2, t), 3)) :
    polyakovLoop4 U x = polyakovLoop4 V x := by
  unfold polyakovLoop4 polyakovHol4
  congr 1
  suffices ∀ (l : List (Fin T)) (a : SU2),
      l.foldl (fun acc t => acc * U ((x.1, x.2.1, x.2.2, t), 3)) a =
      l.foldl (fun acc t => acc * V ((x.1, x.2.1, x.2.2, t), 3)) a from
    this (List.finRange T) 1
  intro l
  induction l with
  | nil => intro a; rfl
  | cons t ts ih =>
    intro a
    simp only [List.foldl_cons, h t]
    exact ih _

theorem wilson4D_polyakov_decay (L T : ℕ) [NeZero L] [NeZero T]
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 72)
    (x y : Fin L × Fin L × Fin L) :
    |wilsonExpect4 L T β (fun U => polyakovLoop4 U x * polyakovLoop4 U y)| ≤
      (2 * (T : ℝ)) * 2 * Real.exp (-(-Real.log (72 * β)) * (spatialDist3 x y : ℝ)) := by
  let A : Finset (Link4 L T) :=
    Finset.univ.image fun t : Fin T => ((x.1, x.2.1, x.2.2, t), (3 : Fin 4))
  let B : Finset (Link4 L T) :=
    Finset.univ.image fun t : Fin T => ((y.1, y.2.1, y.2.2, t), (3 : Fin 4))
  have hA : A.Nonempty := ⟨((x.1, x.2.1, x.2.2, 0), 3),
    Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  have hB : B.Nonempty := ⟨((y.1, y.2.1, y.2.2, 0), 3),
    Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  have hF_dep : ∀ U V : Config4 L T, (∀ e ∈ A, U e = V e) →
      polyakovLoop4 U x = polyakovLoop4 V x := fun U V h =>
    polyakovLoop4_dep x fun t => h _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)
  have hG_dep : ∀ U V : Config4 L T, (∀ e ∈ B, U e = V e) →
      polyakovLoop4 U y = polyakovLoop4 V y := fun U V h =>
    polyakovLoop4_dep y fun t => h _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)
  have hF_bd : ∀ U : Config4 L T, |polyakovLoop4 U x| ≤ 1 := fun U =>
    SU2.abs_normTrace_le_one _
  have hG_bd : ∀ U : Config4 L T, |polyakovLoop4 U y| ≤ 1 := fun U =>
    SU2.abs_normTrace_le_one _
  have hF_lip := IsLinkLip.of_support_bound A zero_le_one hF_bd hF_dep
  have hoscG : ∀ U V : Config4 L T, |polyakovLoop4 U y - polyakovLoop4 V y| ≤ 2 := fun U V => by
    calc
      |polyakovLoop4 U y - polyakovLoop4 V y|
          ≤ |polyakovLoop4 U y| + |polyakovLoop4 V y| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (hG_bd U) (hG_bd V)
      _ = 2 := by norm_num
  have hcov : wilsonCov4 L T β (fun U => polyakovLoop4 U x) (fun U => polyakovLoop4 U y) =
      wilsonExpect4 L T β (fun U => polyakovLoop4 U x * polyakovLoop4 U y) := by
    unfold wilsonCov4
    rw [wilson4D_polyakov_zero L T β x, zero_mul, sub_zero]
  rw [← hcov]
  have hdec := wilson4D_strong_coupling_decay L T hβ_pos hβ_lt A B hA hB
    (measurable_polyakovLoop4 x) ⟨1, hF_bd⟩ hF_lip (fun e he => by simp [he])
    (measurable_polyakovLoop4 y) ⟨1, hG_bd⟩ hG_dep hoscG
  have hsumA : ∑ e ∈ A, (if e ∈ A then (2 : ℝ) * 1 else 0) ≤ 2 * (T : ℝ) := by
    have hcard : A.card ≤ T := by
      calc
        A.card ≤ (Finset.univ : Finset (Fin T)).card := Finset.card_image_le
        _ = T := by simp
    calc
      ∑ e ∈ A, (if e ∈ A then (2 : ℝ) * 1 else 0) = (A.card : ℝ) * 2 := by
        rw [Finset.sum_congr rfl (g := fun _ => (2 : ℝ)) fun e he => by simp [he],
          Finset.sum_const, nsmul_eq_mul]
      _ ≤ (T : ℝ) * 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)
      _ = 2 * (T : ℝ) := mul_comm _ _
  have hdist : spatialDist3 x y ≤ linkFinsetDist4 A B hA hB := by
    refine Finset.le_inf' hB _ fun b hb => ?_
    refine Finset.le_inf' hA _ fun a ha => ?_
    rcases Finset.mem_image.mp ha with ⟨t₁, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨t₂, _, rfl⟩
    simpa [linkDist4] using
      spatialDist3_le_siteDist4 (L := L) (T := T) (x.1, x.2.1, x.2.2, t₁) (y.1, y.2.1, y.2.2, t₂)
  have hlam_pos : 0 < -Real.log (72 * β) := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  have hexp_le : Real.exp (-(-Real.log (72 * β)) * (linkFinsetDist4 A B hA hB : ℝ)) ≤
      Real.exp (-(-Real.log (72 * β)) * (spatialDist3 x y : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hd : (spatialDist3 x y : ℝ) ≤ (linkFinsetDist4 A B hA hB : ℝ) := by exact_mod_cast hdist
    nlinarith
  calc
    |wilsonCov4 L T β (fun U => polyakovLoop4 U x) (fun U => polyakovLoop4 U y)|
        ≤ (∑ e ∈ A, if e ∈ A then (2 : ℝ) * 1 else 0) * 2 *
            Real.exp (-(-Real.log (72 * β)) * (linkFinsetDist4 A B hA hB : ℝ)) := hdec
    _ ≤ (2 * (T : ℝ)) * 2 *
          Real.exp (-(-Real.log (72 * β)) * (spatialDist3 x y : ℝ)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hsumA (by norm_num)) hexp_le
            (Real.exp_pos _).le (by positivity)

end StrongCoupling4D

section InfiniteVolumeLimit4D

abbrev SiteZ4 : Type := ℤ × ℤ × ℤ × ℤ

abbrev LinkZ4 : Type := SiteZ4 × Fin 4

abbrev ConfigZ4 : Type := LinkZ4 → SU2

def stepSiteZ4 (z : SiteZ4) (μ : Fin 4) : SiteZ4 :=
  match μ with
  | ⟨0, _⟩ => (z.1 + 1, z.2.1, z.2.2.1, z.2.2.2)
  | ⟨1, _⟩ => (z.1, z.2.1 + 1, z.2.2.1, z.2.2.2)
  | ⟨2, _⟩ => (z.1, z.2.1, z.2.2.1 + 1, z.2.2.2)
  | ⟨3, _⟩ => (z.1, z.2.1, z.2.2.1, z.2.2.2 + 1)

def backSiteZ4 (z : SiteZ4) (μ : Fin 4) : SiteZ4 :=
  match μ with
  | ⟨0, _⟩ => (z.1 - 1, z.2.1, z.2.2.1, z.2.2.2)
  | ⟨1, _⟩ => (z.1, z.2.1 - 1, z.2.2.1, z.2.2.2)
  | ⟨2, _⟩ => (z.1, z.2.1, z.2.2.1 - 1, z.2.2.2)
  | ⟨3, _⟩ => (z.1, z.2.1, z.2.2.1, z.2.2.2 - 1)

lemma stepSiteZ4_backSiteZ4 (z : SiteZ4) (μ : Fin 4) :
    stepSiteZ4 (backSiteZ4 z μ) μ = z := by
  fin_cases μ <;> simp [stepSiteZ4, backSiteZ4]

lemma backSiteZ4_stepSiteZ4 (z : SiteZ4) (μ : Fin 4) :
    backSiteZ4 (stepSiteZ4 z μ) μ = z := by
  fin_cases μ <;> simp [stepSiteZ4, backSiteZ4]

def siteZ4Norm (z : SiteZ4) : ℕ :=
  max (max z.1.natAbs z.2.1.natAbs) (max z.2.2.1.natAbs z.2.2.2.natAbs)

lemma natAbs_add_one_le (a : ℤ) : (a + 1).natAbs ≤ a.natAbs + 1 := by omega

lemma natAbs_sub_one_le (a : ℤ) : (a - 1).natAbs ≤ a.natAbs + 1 := by omega

lemma siteZ4Norm_le_iff (z : SiteZ4) (K : ℕ) :
    siteZ4Norm z ≤ K ↔ z.1.natAbs ≤ K ∧ z.2.1.natAbs ≤ K ∧ z.2.2.1.natAbs ≤ K ∧ z.2.2.2.natAbs ≤ K := by
  simp only [siteZ4Norm, max_le_iff, and_assoc]

lemma siteZ4Norm_stepSiteZ4_le (z : SiteZ4) (μ : Fin 4) :
    siteZ4Norm (stepSiteZ4 z μ) ≤ siteZ4Norm z + 1 := by
  rw [siteZ4Norm_le_iff]
  have ⟨h0, h1, h2, h3⟩ := (siteZ4Norm_le_iff z (siteZ4Norm z)).mp le_rfl
  have ha0 := (natAbs_add_one_le z.1).trans (Nat.add_le_add_right h0 1)
  have ha1 := (natAbs_add_one_le z.2.1).trans (Nat.add_le_add_right h1 1)
  have ha2 := (natAbs_add_one_le z.2.2.1).trans (Nat.add_le_add_right h2 1)
  have ha3 := (natAbs_add_one_le z.2.2.2).trans (Nat.add_le_add_right h3 1)
  have hl0 : z.1.natAbs ≤ siteZ4Norm z + 1 := h0.trans (Nat.le_succ _)
  have hl1 : z.2.1.natAbs ≤ siteZ4Norm z + 1 := h1.trans (Nat.le_succ _)
  have hl2 : z.2.2.1.natAbs ≤ siteZ4Norm z + 1 := h2.trans (Nat.le_succ _)
  have hl3 : z.2.2.2.natAbs ≤ siteZ4Norm z + 1 := h3.trans (Nat.le_succ _)
  fin_cases μ
  · exact ⟨ha0, hl1, hl2, hl3⟩
  · exact ⟨hl0, ha1, hl2, hl3⟩
  · exact ⟨hl0, hl1, ha2, hl3⟩
  · exact ⟨hl0, hl1, hl2, ha3⟩

lemma siteZ4Norm_backSiteZ4_le (z : SiteZ4) (μ : Fin 4) :
    siteZ4Norm (backSiteZ4 z μ) ≤ siteZ4Norm z + 1 := by
  rw [siteZ4Norm_le_iff]
  have ⟨h0, h1, h2, h3⟩ := (siteZ4Norm_le_iff z (siteZ4Norm z)).mp le_rfl
  have hs0 := (natAbs_sub_one_le z.1).trans (Nat.add_le_add_right h0 1)
  have hs1 := (natAbs_sub_one_le z.2.1).trans (Nat.add_le_add_right h1 1)
  have hs2 := (natAbs_sub_one_le z.2.2.1).trans (Nat.add_le_add_right h2 1)
  have hs3 := (natAbs_sub_one_le z.2.2.2).trans (Nat.add_le_add_right h3 1)
  have hl0 : z.1.natAbs ≤ siteZ4Norm z + 1 := h0.trans (Nat.le_succ _)
  have hl1 : z.2.1.natAbs ≤ siteZ4Norm z + 1 := h1.trans (Nat.le_succ _)
  have hl2 : z.2.2.1.natAbs ≤ siteZ4Norm z + 1 := h2.trans (Nat.le_succ _)
  have hl3 : z.2.2.2.natAbs ≤ siteZ4Norm z + 1 := h3.trans (Nat.le_succ _)
  fin_cases μ
  · exact ⟨hs0, hl1, hl2, hl3⟩
  · exact ⟨hl0, hs1, hl2, hl3⟩
  · exact ⟨hl0, hl1, hs2, hl3⟩
  · exact ⟨hl0, hl1, hl2, hs3⟩

lemma siteZ4Norm_step_back_le (z : SiteZ4) {μ ν : Fin 4} (hne : μ ≠ ν) :
    siteZ4Norm (stepSiteZ4 (backSiteZ4 z ν) μ) ≤ siteZ4Norm z + 1 := by
  rw [siteZ4Norm_le_iff]
  have ⟨h0, h1, h2, h3⟩ := (siteZ4Norm_le_iff z (siteZ4Norm z)).mp le_rfl
  have ha0 := (natAbs_add_one_le z.1).trans (Nat.add_le_add_right h0 1)
  have ha1 := (natAbs_add_one_le z.2.1).trans (Nat.add_le_add_right h1 1)
  have ha2 := (natAbs_add_one_le z.2.2.1).trans (Nat.add_le_add_right h2 1)
  have ha3 := (natAbs_add_one_le z.2.2.2).trans (Nat.add_le_add_right h3 1)
  have hs0 := (natAbs_sub_one_le z.1).trans (Nat.add_le_add_right h0 1)
  have hs1 := (natAbs_sub_one_le z.2.1).trans (Nat.add_le_add_right h1 1)
  have hs2 := (natAbs_sub_one_le z.2.2.1).trans (Nat.add_le_add_right h2 1)
  have hs3 := (natAbs_sub_one_le z.2.2.2).trans (Nat.add_le_add_right h3 1)
  have hl0 : z.1.natAbs ≤ siteZ4Norm z + 1 := h0.trans (Nat.le_succ _)
  have hl1 : z.2.1.natAbs ≤ siteZ4Norm z + 1 := h1.trans (Nat.le_succ _)
  have hl2 : z.2.2.1.natAbs ≤ siteZ4Norm z + 1 := h2.trans (Nat.le_succ _)
  have hl3 : z.2.2.2.natAbs ≤ siteZ4Norm z + 1 := h3.trans (Nat.le_succ _)
  fin_cases μ <;> fin_cases ν <;>
    first
    | exact absurd rfl hne
    | exact ⟨ha0, hs1, hl2, hl3⟩
    | exact ⟨ha0, hl1, hs2, hl3⟩
    | exact ⟨ha0, hl1, hl2, hs3⟩
    | exact ⟨hs0, ha1, hl2, hl3⟩
    | exact ⟨hl0, ha1, hs2, hl3⟩
    | exact ⟨hl0, ha1, hl2, hs3⟩
    | exact ⟨hs0, hl1, ha2, hl3⟩
    | exact ⟨hl0, hs1, ha2, hl3⟩
    | exact ⟨hl0, hl1, ha2, hs3⟩
    | exact ⟨hs0, hl1, hl2, ha3⟩
    | exact ⟨hl0, hs1, hl2, ha3⟩
    | exact ⟨hl0, hl1, hs2, ha3⟩

def gaugeTransformZ4 (g : SiteZ4 → SU2) (U : ConfigZ4) : ConfigZ4 :=
  fun e => g e.1 * U e * (g (stepSiteZ4 e.1 e.2))⁻¹

def timeShiftZ4 (k : ℤ) (U : ConfigZ4) : ConfigZ4 :=
  fun e => U ((e.1.1, e.1.2.1, e.1.2.2.1, e.1.2.2.2 + k), e.2)

def thetaSiteZ4 (U : ConfigZ4) : ConfigZ4 :=
  fun e =>
    if e.2.val < 3 then U ((e.1.1, e.1.2.1, e.1.2.2.1, -e.1.2.2.2), e.2)
    else (U ((e.1.1, e.1.2.1, e.1.2.2.1, -(e.1.2.2.2 + 1)), 3))⁻¹

def thetaLinkZ4 (U : ConfigZ4) : ConfigZ4 :=
  fun e =>
    if e.2.val < 3 then U ((e.1.1, e.1.2.1, e.1.2.2.1, -1 - e.1.2.2.2), e.2)
    else (U ((e.1.1, e.1.2.1, e.1.2.2.1, -1 - (e.1.2.2.2 + 1)), 3))⁻¹

lemma timeShiftZ4_zero (U : ConfigZ4) : timeShiftZ4 0 U = U := by
  funext ⟨⟨x0, x1, x2, t⟩, μ⟩; simp [timeShiftZ4]

lemma timeShiftZ4_add (a b : ℤ) (U : ConfigZ4) :
    timeShiftZ4 a (timeShiftZ4 b U) = timeShiftZ4 (a + b) U := by
  funext ⟨⟨x0, x1, x2, t⟩, μ⟩
  simp only [timeShiftZ4]
  congr 1; congr 1; congr 1; congr 1; congr 1; ring

lemma thetaSiteZ4_involutive (U : ConfigZ4) : thetaSiteZ4 (thetaSiteZ4 U) = U := by
  funext ⟨⟨x0, x1, x2, t⟩, μ⟩
  by_cases hμ : μ.val < 3
  · simp [thetaSiteZ4, hμ]
  · have hμ3 : μ = 3 := Fin.ext (by omega)
    subst hμ3
    have h3 : ¬((3 : Fin 4).val < 3) := by decide
    simp only [thetaSiteZ4, h3, ↓reduceIte, inv_inv]
    have ht : -(-(t + 1) + 1) = t := by ring
    rw [ht]

lemma timeShiftZ4_thetaSiteZ4 (k : ℤ) (U : ConfigZ4) :
    timeShiftZ4 k (thetaSiteZ4 U) = thetaSiteZ4 (timeShiftZ4 (-k) U) := by
  funext ⟨⟨x0, x1, x2, t⟩, μ⟩
  by_cases hμ : μ.val < 3
  · simp only [timeShiftZ4, thetaSiteZ4, hμ, ↓reduceIte]
    have ht : -(t + k) = -t + -k := by ring
    rw [ht]
  · have hμ3 : μ = 3 := Fin.ext (by omega)
    subst hμ3
    have h3 : ¬((3 : Fin 4).val < 3) := by decide
    simp only [timeShiftZ4, thetaSiteZ4, h3, ↓reduceIte]
    have ht : -(t + k + 1) = -(t + 1) + -k := by ring
    rw [ht]

lemma thetaSiteZ4_timeShiftZ4_neg_one (U : ConfigZ4) :
    thetaSiteZ4 (timeShiftZ4 (-1) U) = thetaLinkZ4 U := by
  funext ⟨⟨x0, x1, x2, t⟩, μ⟩
  by_cases hμ : μ.val < 3
  · simp only [thetaSiteZ4, timeShiftZ4, thetaLinkZ4, hμ, ↓reduceIte]
    have ht : -t + -1 = -1 - t := by ring
    rw [ht]
  · have hμ3 : μ = 3 := Fin.ext (by omega)
    subst hμ3
    have h3 : ¬((3 : Fin 4).val < 3) := by decide
    simp only [thetaSiteZ4, timeShiftZ4, thetaLinkZ4, h3, ↓reduceIte]
    have ht : -(t + 1) + -1 = -1 - (t + 1) := by ring
    rw [ht]

lemma timeShiftZ4_gaugeTransformZ4 (k : ℤ) (g : SiteZ4 → SU2) (U : ConfigZ4) :
    timeShiftZ4 k (gaugeTransformZ4 g U) =
      gaugeTransformZ4 (fun z => g (z.1, z.2.1, z.2.2.1, z.2.2.2 + k)) (timeShiftZ4 k U) := by
  funext ⟨⟨x0, x1, x2, t⟩, μ⟩
  fin_cases μ
  · simp [timeShiftZ4, gaugeTransformZ4, stepSiteZ4]
  · simp [timeShiftZ4, gaugeTransformZ4, stepSiteZ4]
  · simp [timeShiftZ4, gaugeTransformZ4, stepSiteZ4]
  · have ht : t + k + 1 = t + 1 + k := by ring
    simp [timeShiftZ4, gaugeTransformZ4, stepSiteZ4, ht]

lemma thetaSiteZ4_gaugeTransformZ4 (g : SiteZ4 → SU2) (U : ConfigZ4) :
    thetaSiteZ4 (gaugeTransformZ4 g U) =
      gaugeTransformZ4 (fun z => g (z.1, z.2.1, z.2.2.1, -z.2.2.2)) (thetaSiteZ4 U) := by
  funext ⟨⟨x0, x1, x2, t⟩, μ⟩
  by_cases hμ : μ.val < 3
  · fin_cases μ
    · simp [thetaSiteZ4, gaugeTransformZ4, stepSiteZ4]
    · simp [thetaSiteZ4, gaugeTransformZ4, stepSiteZ4]
    · simp [thetaSiteZ4, gaugeTransformZ4, stepSiteZ4]
    · simp at hμ
  · have hμ3 : μ = 3 := Fin.ext (by omega)
    subst hμ3
    have h3 : ¬((3 : Fin 4).val < 3) := by decide
    have ht : -(t + 1) + 1 = -t := by ring
    simp only [thetaSiteZ4, gaugeTransformZ4, stepSiteZ4, h3, ↓reduceIte, ht]
    group

lemma measurable_timeShiftZ4 (k : ℤ) : Measurable (timeShiftZ4 k) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

lemma measurable_thetaSiteZ4 : Measurable thetaSiteZ4 :=
  measurable_pi_iff.mpr fun e => by
    change Measurable (fun U : ConfigZ4 => thetaSiteZ4 U e)
    unfold thetaSiteZ4
    by_cases hμ : e.2.val < 3
    · simp only [hμ, ↓reduceIte]; exact measurable_pi_apply _
    · simp only [hμ, ↓reduceIte]; exact continuous_inv.measurable.comp (measurable_pi_apply _)

lemma measurable_thetaLinkZ4 : Measurable thetaLinkZ4 :=
  measurable_pi_iff.mpr fun e => by
    change Measurable (fun U : ConfigZ4 => thetaLinkZ4 U e)
    unfold thetaLinkZ4
    by_cases hμ : e.2.val < 3
    · simp only [hμ, ↓reduceIte]; exact measurable_pi_apply _
    · simp only [hμ, ↓reduceIte]; exact continuous_inv.measurable.comp (measurable_pi_apply _)

def IsLocalObs4 (F : ConfigZ4 → ℝ) : Prop :=
  ∃ (R : ℕ) (M : ℝ),
    Measurable F ∧
    (∀ U, |F U| ≤ M) ∧
    (∀ U V, (∀ e : LinkZ4, siteZ4Norm e.1 ≤ R → U e = V e) → F U = F V)

lemma isLocalObs4_const (c : ℝ) : IsLocalObs4 (fun _ => c) :=
  ⟨0, |c|, measurable_const, fun _ => le_rfl, fun _ _ _ => rfl⟩

lemma isLocalObs4_add {F G : ConfigZ4 → ℝ} (hF : IsLocalObs4 F) (hG : IsLocalObs4 G) :
    IsLocalObs4 (fun U => F U + G U) := by
  rcases hF with ⟨RF, MF, hFm, hFb, hFd⟩
  rcases hG with ⟨RG, MG, hGm, hGb, hGd⟩
  refine ⟨max RF RG, MF + MG, hFm.add hGm, fun U => ?_, fun U V hUV => ?_⟩
  · exact (abs_add_le _ _).trans (add_le_add (hFb U) (hGb U))
  · dsimp only
    rw [hFd U V (fun e he => hUV e (he.trans (le_max_left _ _))),
      hGd U V (fun e he => hUV e (he.trans (le_max_right _ _)))]

lemma isLocalObs4_sub {F G : ConfigZ4 → ℝ} (hF : IsLocalObs4 F) (hG : IsLocalObs4 G) :
    IsLocalObs4 (fun U => F U - G U) := by
  rcases hF with ⟨RF, MF, hFm, hFb, hFd⟩
  rcases hG with ⟨RG, MG, hGm, hGb, hGd⟩
  refine ⟨max RF RG, MF + MG, hFm.sub hGm, fun U => ?_, fun U V hUV => ?_⟩
  · exact (abs_sub _ _).trans (add_le_add (hFb U) (hGb U))
  · dsimp only
    rw [hFd U V (fun e he => hUV e (he.trans (le_max_left _ _))),
      hGd U V (fun e he => hUV e (he.trans (le_max_right _ _)))]

lemma isLocalObs4_const_mul (c : ℝ) {F : ConfigZ4 → ℝ} (hF : IsLocalObs4 F) :
    IsLocalObs4 (fun U => c * F U) := by
  rcases hF with ⟨R, M, hFm, hFb, hFd⟩
  refine ⟨R, |c| * max M 0, measurable_const.mul hFm, fun U => ?_, fun U V hUV => ?_⟩
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((hFb U).trans (le_max_left _ _)) (abs_nonneg _)
  · dsimp only
    rw [hFd U V hUV]

lemma isLocalObs4_mul {F G : ConfigZ4 → ℝ} (hF : IsLocalObs4 F) (hG : IsLocalObs4 G) :
    IsLocalObs4 (fun U => F U * G U) := by
  rcases hF with ⟨RF, MF, hFm, hFb, hFd⟩
  rcases hG with ⟨RG, MG, hGm, hGb, hGd⟩
  refine ⟨max RF RG, max MF 0 * max MG 0, hFm.mul hGm, fun U => ?_, fun U V hUV => ?_⟩
  · rw [abs_mul]
    exact mul_le_mul ((hFb U).trans (le_max_left _ _)) ((hGb U).trans (le_max_left _ _))
      (abs_nonneg _) (le_max_right _ _)
  · dsimp only
    rw [hFd U V (fun e he => hUV e (he.trans (le_max_left _ _))),
      hGd U V (fun e he => hUV e (he.trans (le_max_right _ _)))]

lemma isLocalObs4_timeShiftZ4 (k : ℤ) {F : ConfigZ4 → ℝ} (hF : IsLocalObs4 F) :
    IsLocalObs4 (fun U => F (timeShiftZ4 k U)) := by
  rcases hF with ⟨R, M, hFm, hFb, hFd⟩
  refine ⟨R + k.natAbs, M, hFm.comp (measurable_timeShiftZ4 k), fun U => hFb _, fun U V hUV => ?_⟩
  refine hFd _ _ fun ⟨⟨x0, x1, x2, t⟩, μ⟩ he => ?_
  refine hUV ((x0, x1, x2, t + k), μ) ?_
  rw [siteZ4Norm_le_iff] at he ⊢
  dsimp only at he ⊢
  exact ⟨by omega, by omega, by omega, by omega⟩

lemma isLocalObs4_thetaSiteZ4 {F : ConfigZ4 → ℝ} (hF : IsLocalObs4 F) :
    IsLocalObs4 (fun U => F (thetaSiteZ4 U)) := by
  rcases hF with ⟨R, M, hFm, hFb, hFd⟩
  refine ⟨R + 1, M, hFm.comp measurable_thetaSiteZ4, fun U => hFb _, fun U V hUV => ?_⟩
  refine hFd _ _ fun ⟨⟨x0, x1, x2, t⟩, μ⟩ he => ?_
  rw [siteZ4Norm_le_iff] at he
  dsimp only at he
  unfold thetaSiteZ4
  by_cases hμ : μ.val < 3
  · simp only [hμ, ↓reduceIte]
    refine hUV ((x0, x1, x2, -t), μ) ?_
    rw [siteZ4Norm_le_iff]
    dsimp only
    exact ⟨by omega, by omega, by omega, by omega⟩
  · simp only [hμ, ↓reduceIte]
    congr 1
    refine hUV ((x0, x1, x2, -(t + 1)), 3) ?_
    rw [siteZ4Norm_le_iff]
    dsimp only
    exact ⟨by omega, by omega, by omega, by omega⟩

lemma isLocalObs4_thetaLinkZ4 {F : ConfigZ4 → ℝ} (hF : IsLocalObs4 F) :
    IsLocalObs4 (fun U => F (thetaLinkZ4 U)) := by
  have h : (fun U => F (thetaLinkZ4 U)) = fun U => F (thetaSiteZ4 (timeShiftZ4 (-1) U)) := by
    funext U; rw [thetaSiteZ4_timeShiftZ4_neg_one]
  rw [h]
  exact isLocalObs4_timeShiftZ4 (-1) (isLocalObs4_thetaSiteZ4 hF)

def intModFin (n : ℕ) [NeZero n] (k : ℤ) : Fin n :=
  ⟨(k % (n : ℤ)).toNat, by
    have hn : (0 : ℤ) < n := Int.natCast_pos.mpr (NeZero.pos n)
    have hnn : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (ne_of_gt hn)
    have hlt : k % (n : ℤ) < n := Int.emod_lt_of_pos k hn
    omega⟩

lemma intModFin_add_one {n : ℕ} [NeZero n] (k : ℤ) :
    intModFin n (k + 1) = finSuccMod (intModFin n k) := by
  apply Fin.ext
  have hn : (0 : ℤ) < n := Int.natCast_pos.mpr (NeZero.pos n)
  have hnn : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (ne_of_gt hn)
  have hlt : k % (n : ℤ) < n := Int.emod_lt_of_pos k hn
  have hmod : (k + 1) % (n : ℤ) = (k % (n : ℤ) + 1) % (n : ℤ) := by
    rw [Int.add_emod (k % (n : ℤ)), Int.emod_emod, ← Int.add_emod]
  simp only [intModFin, finSuccMod, hmod]
  by_cases hlast : k % (n : ℤ) + 1 = n
  · rw [hlast, Int.emod_self]
    have hnat : (k % (n : ℤ)).toNat + 1 = n := by omega
    rw [hnat, Nat.mod_self]; rfl
  · have hlt2 : k % (n : ℤ) + 1 < n := by omega
    rw [Int.emod_eq_of_lt (by omega) hlt2]
    have hnat : (k % (n : ℤ)).toNat + 1 < n := by omega
    rw [Nat.mod_eq_of_lt hnat]
    omega

lemma intModFin_add_intModFin {n : ℕ} [NeZero n] (a b : ℤ) :
    intModFin n (((intModFin n a).val : ℤ) + b) = intModFin n (a + b) := by
  apply Fin.ext
  have hn : (0 : ℤ) < n := Int.natCast_pos.mpr (NeZero.pos n)
  have hnn : 0 ≤ a % (n : ℤ) := Int.emod_nonneg a (ne_of_gt hn)
  simp only [intModFin]
  have hcast : (((a % (n : ℤ)).toNat : ℕ) : ℤ) = a % (n : ℤ) := Int.toNat_of_nonneg hnn
  rw [hcast, Int.add_emod, Int.emod_emod, ← Int.add_emod]

lemma intModFin_natCast_of_lt {n : ℕ} [NeZero n] {a : ℕ} (ha : a < n) :
    intModFin n (a : ℤ) = ⟨a, ha⟩ := by
  apply Fin.ext
  simp only [intModFin]
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg a) (by exact_mod_cast ha)]
  exact Int.toNat_natCast a

lemma intModFin_neg_eq_thetaSite {M : ℕ} (hM : 1 ≤ M) [NeZero (2 * M)] (k : ℤ) :
    intModFin (2 * M) (-k) = thetaSite hM (intModFin (2 * M) k) := by
  apply Fin.ext
  have hn : (0 : ℤ) < ((2 * M : ℕ) : ℤ) := Int.natCast_pos.mpr (by omega)
  have hnn : 0 ≤ k % ((2 * M : ℕ) : ℤ) := Int.emod_nonneg k (ne_of_gt hn)
  have hlt : k % ((2 * M : ℕ) : ℤ) < ((2 * M : ℕ) : ℤ) := Int.emod_lt_of_pos k hn
  simp only [intModFin, thetaSite]
  by_cases h0 : k % ((2 * M : ℕ) : ℤ) = 0
  · have hdiv : ((2 * M : ℕ) : ℤ) ∣ k := Int.dvd_of_emod_eq_zero h0
    have hneg0 : (-k) % ((2 * M : ℕ) : ℤ) = 0 := Int.emod_eq_zero_of_dvd (dvd_neg.mpr hdiv)
    rw [hneg0, h0]
    simp
  · have hpos : 0 < k % ((2 * M : ℕ) : ℤ) := lt_of_le_of_ne hnn (Ne.symm h0)
    have hneg : (-k) % ((2 * M : ℕ) : ℤ) = ((2 * M : ℕ) : ℤ) - k % ((2 * M : ℕ) : ℤ) := by
      have hq : k = ((2 * M : ℕ) : ℤ) * (k / ((2 * M : ℕ) : ℤ)) + k % ((2 * M : ℕ) : ℤ) :=
        (Int.mul_ediv_add_emod k ((2 * M : ℕ) : ℤ)).symm
      have hrew : -k = ((2 * M : ℕ) : ℤ) * (-(k / ((2 * M : ℕ) : ℤ)) - 1) +
          (((2 * M : ℕ) : ℤ) - k % ((2 * M : ℕ) : ℤ)) := by linarith
      rw [hrew, Int.mul_add_emod_self_left,
        Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hneg]
    have hlt2 : 2 * M - (k % ((2 * M : ℕ) : ℤ)).toNat < 2 * M := by omega
    rw [Nat.mod_eq_of_lt hlt2]
    omega

lemma intModFin_link_reflect {M : ℕ} (hM : 1 ≤ M) [NeZero (2 * M)] (k : ℤ) :
    intModFin (2 * M) ((-1 - k) + (M : ℤ)) = thetaLinkTime hM (intModFin (2 * M) (k + (M : ℤ))) := by
  apply Fin.ext
  have hn : (0 : ℤ) < ((2 * M : ℕ) : ℤ) := Int.natCast_pos.mpr (by omega)
  have hnn : 0 ≤ (k + (M : ℤ)) % ((2 * M : ℕ) : ℤ) := Int.emod_nonneg _ (ne_of_gt hn)
  have hlt : (k + (M : ℤ)) % ((2 * M : ℕ) : ℤ) < ((2 * M : ℕ) : ℤ) := Int.emod_lt_of_pos _ hn
  simp only [intModFin, thetaLinkTime]
  have hq : k + (M : ℤ) = ((2 * M : ℕ) : ℤ) * ((k + (M : ℤ)) / ((2 * M : ℕ) : ℤ)) +
      (k + (M : ℤ)) % ((2 * M : ℕ) : ℤ) :=
    (Int.mul_ediv_add_emod (k + (M : ℤ)) ((2 * M : ℕ) : ℤ)).symm
  have hrew : (-1 - k) + (M : ℤ) =
      ((2 * M : ℕ) : ℤ) * (-((k + (M : ℤ)) / ((2 * M : ℕ) : ℤ))) +
        (((2 * M : ℕ) : ℤ) - 1 - (k + (M : ℤ)) % ((2 * M : ℕ) : ℤ)) := by
    push_cast at hq ⊢; linarith
  rw [hrew, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

lemma intModFin_inj_on_ball {n K : ℕ} [NeZero n] (hn : 2 * K + 1 ≤ n)
    {a b : ℤ} (ha : a.natAbs ≤ K) (hb : b.natAbs ≤ K)
    (heq : intModFin n a = intModFin n b) : a = b := by
  have hval : (a % (n : ℤ)).toNat = (b % (n : ℤ)).toNat := congrArg Fin.val heq
  have hn0 : (0 : ℤ) < n := Int.natCast_pos.mpr (NeZero.pos n)
  have ha0 : 0 ≤ a % (n : ℤ) := Int.emod_nonneg a (ne_of_gt hn0)
  have hb0 : 0 ≤ b % (n : ℤ) := Int.emod_nonneg b (ne_of_gt hn0)
  have hmod : a % (n : ℤ) = b % (n : ℤ) := by omega
  have hdvd : (n : ℤ) ∣ a - b := Int.dvd_of_emod_eq_zero (by
    rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
  rcases hdvd with ⟨q, hq⟩
  have hq0 : q = 0 := by
    by_contra hne
    have hq1 : 1 ≤ q.natAbs := Int.natAbs_pos.mpr hne
    have hab : (a - b).natAbs ≤ 2 * K := by omega
    have hmul : n ≤ (a - b).natAbs := by
      rw [hq, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_right n hq1
    omega
  subst hq0
  omega

lemma intModFin_shift_inj_on_ball {M K : ℕ} [NeZero (2 * M)] (hKM : K + 1 ≤ M)
    {a b : ℤ} (ha : a.natAbs ≤ K) (hb : b.natAbs ≤ K)
    (heq : intModFin (2 * M) (a + (M : ℤ)) = intModFin (2 * M) (b + (M : ℤ))) : a = b := by
  have hval : ((a + (M : ℤ)) % ((2 * M : ℕ) : ℤ)).toNat =
      ((b + (M : ℤ)) % ((2 * M : ℕ) : ℤ)).toNat := congrArg Fin.val heq
  have hn0 : (0 : ℤ) < ((2 * M : ℕ) : ℤ) := Int.natCast_pos.mpr (NeZero.pos (2 * M))
  have ha0 : 0 ≤ (a + (M : ℤ)) % ((2 * M : ℕ) : ℤ) := Int.emod_nonneg _ (ne_of_gt hn0)
  have hb0 : 0 ≤ (b + (M : ℤ)) % ((2 * M : ℕ) : ℤ) := Int.emod_nonneg _ (ne_of_gt hn0)
  have hmod : (a + (M : ℤ)) % ((2 * M : ℕ) : ℤ) = (b + (M : ℤ)) % ((2 * M : ℕ) : ℤ) := by omega
  have hdvd : ((2 * M : ℕ) : ℤ) ∣ a - b := Int.dvd_of_emod_eq_zero (by
    have hsub : a - b = (a + (M : ℤ)) - (b + (M : ℤ)) := by ring
    rw [hsub, Int.sub_emod, hmod, sub_self, Int.zero_emod])
  rcases hdvd with ⟨q, hq⟩
  have hq0 : q = 0 := by
    by_contra hne
    have hq1 : 1 ≤ q.natAbs := Int.natAbs_pos.mpr hne
    have hab : (a - b).natAbs ≤ 2 * K := by omega
    have hmul : 2 * M ≤ (a - b).natAbs := by
      rw [hq, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_right (2 * M) hq1
    omega
  subst hq0
  omega

def projPeriodic (L T : ℕ) [NeZero L] [NeZero T] (z : SiteZ4) : Site4 L T :=
  (intModFin L z.1, intModFin L z.2.1, intModFin L z.2.2.1, intModFin T z.2.2.2)

def projShifted (L M : ℕ) [NeZero L] [NeZero (2 * M)] (z : SiteZ4) : Site4 L (2 * M) :=
  (intModFin L z.1, intModFin L z.2.1, intModFin L z.2.2.1,
    intModFin (2 * M) (z.2.2.2 + (M : ℤ)))

def pullbackConfig {L T : ℕ} (π : SiteZ4 → Site4 L T) (U : Config4 L T) : ConfigZ4 :=
  fun e => U (π e.1, e.2)

lemma measurable_pullbackConfig {L T : ℕ} (π : SiteZ4 → Site4 L T) :
    Measurable (pullbackConfig π) :=
  measurable_pi_iff.mpr fun e => measurable_pi_apply (π e.1, e.2)

lemma stepSite4_projPeriodic (L T : ℕ) [NeZero L] [NeZero T] (z : SiteZ4) (μ : Fin 4) :
    projPeriodic L T (stepSiteZ4 z μ) = stepSite4 (projPeriodic L T z) μ := by
  fin_cases μ <;> simp [projPeriodic, stepSiteZ4, stepSite4, intModFin_add_one]

lemma stepSite4_projShifted (L M : ℕ) [NeZero L] [NeZero (2 * M)] (z : SiteZ4) (μ : Fin 4) :
    projShifted L M (stepSiteZ4 z μ) = stepSite4 (projShifted L M z) μ := by
  fin_cases μ
  · simp [projShifted, stepSiteZ4, stepSite4, intModFin_add_one]
  · simp [projShifted, stepSiteZ4, stepSite4, intModFin_add_one]
  · simp [projShifted, stepSiteZ4, stepSite4, intModFin_add_one]
  · simp only [projShifted, stepSiteZ4, stepSite4]
    congr 1; congr 1; congr 1
    have ht : z.2.2.2 + 1 + (M : ℤ) = (z.2.2.2 + (M : ℤ)) + 1 := by ring
    rw [ht, intModFin_add_one]

lemma backSite4_proj_of_step {L T : ℕ} [NeZero L] [NeZero T]
    {π : SiteZ4 → Site4 L T} (hstep : ∀ z μ, π (stepSiteZ4 z μ) = stepSite4 (π z) μ)
    (z : SiteZ4) (μ : Fin 4) :
    π (backSiteZ4 z μ) = backSite4 (π z) μ := by
  have h1 := hstep (backSiteZ4 z μ) μ
  rw [stepSiteZ4_backSiteZ4] at h1
  rw [h1, backSite4_stepSite4]

lemma pullbackConfig_gaugeTransform4 {L T : ℕ} [NeZero L] [NeZero T]
    {π : SiteZ4 → Site4 L T} (hstep : ∀ z μ, π (stepSiteZ4 z μ) = stepSite4 (π z) μ)
    (g : Site4 L T → SU2) (U : Config4 L T) :
    pullbackConfig π (gaugeTransform4 g U) =
      gaugeTransformZ4 (fun z => g (π z)) (pullbackConfig π U) := by
  funext ⟨z, μ⟩
  simp [pullbackConfig, gaugeTransform4, gaugeTransformZ4, hstep]

lemma pullbackConfig_thetaLinkSite {L M : ℕ} [NeZero L] (hM : 1 ≤ M) [NeZero (2 * M)]
    (U : Config4 L (2 * M)) :
    pullbackConfig (projPeriodic L (2 * M)) (thetaLinkSite hM U) =
      thetaSiteZ4 (pullbackConfig (projPeriodic L (2 * M)) U) := by
  funext ⟨⟨x0, x1, x2, t⟩, μ⟩
  by_cases hμ : μ.val < 3
  · simp [pullbackConfig, thetaLinkSite, linkTimeReflect, siteTimeReflect, thetaSiteZ4,
      projPeriodic, hμ, intModFin_neg_eq_thetaSite hM]
  · have hμ3 : μ = 3 := Fin.ext (by omega)
    subst hμ3
    have h3 : ¬((3 : Fin 4).val < 3) := by decide
    simp only [pullbackConfig, thetaLinkSite, linkTimeReflect, siteTimeReflect, thetaSiteZ4,
      projPeriodic, stepSite4, h3, ↓reduceIte]
    rw [← intModFin_add_one, ← intModFin_neg_eq_thetaSite hM]

lemma pullbackConfig_thetaLinkPlane {L M : ℕ} [NeZero L] (hM : 1 ≤ M) [NeZero (2 * M)]
    (U : Config4 L (2 * M)) :
    pullbackConfig (projShifted L M) (thetaLinkPlane hM U) =
      thetaLinkZ4 (pullbackConfig (projShifted L M) U) := by
  funext ⟨⟨x0, x1, x2, t⟩, μ⟩
  by_cases hμ : μ.val < 3
  · simp [pullbackConfig, thetaLinkPlane, linkTimeReflect, siteTimeReflect, thetaLinkZ4,
      projShifted, hμ, intModFin_link_reflect hM]
  · have hμ3 : μ = 3 := Fin.ext (by omega)
    subst hμ3
    have h3 : ¬((3 : Fin 4).val < 3) := by decide
    simp only [pullbackConfig, thetaLinkPlane, linkTimeReflect, siteTimeReflect, thetaLinkZ4,
      projShifted, stepSite4, h3, ↓reduceIte]
    have h1 : finSuccMod (intModFin (2 * M) (t + (M : ℤ))) =
        intModFin (2 * M) ((t + 1) + (M : ℤ)) := by
      rw [← intModFin_add_one]; congr 1; ring
    rw [h1, ← intModFin_link_reflect hM]

def timeShift4 {L T : ℕ} [NeZero L] [NeZero T] (k : ℤ) (U : Config4 L T) : Config4 L T :=
  fun e => U ((e.1.1, e.1.2.1, e.1.2.2.1, intModFin T ((e.1.2.2.2.val : ℤ) + k)), e.2)

lemma pullbackConfig_timeShift4 {L T : ℕ} [NeZero L] [NeZero T] (k : ℤ) (U : Config4 L T) :
    pullbackConfig (projPeriodic L T) (timeShift4 k U) =
      timeShiftZ4 k (pullbackConfig (projPeriodic L T) U) := by
  funext ⟨⟨x0, x1, x2, t⟩, μ⟩
  simp [pullbackConfig, timeShift4, timeShiftZ4, projPeriodic, intModFin_add_intModFin]

theorem wilsonExpect4_timeShift4 (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ) (k : ℤ)
    (F : Config4 L T → ℝ) :
    wilsonExpect4 L T β (fun U => F (timeShift4 k U)) = wilsonExpect4 L T β F := by
  let shiftSite : Site4 L T ≃ Site4 L T :=
    { toFun := fun x => (x.1, x.2.1, x.2.2.1, intModFin T ((x.2.2.2.val : ℤ) + k))
      invFun := fun x => (x.1, x.2.1, x.2.2.1, intModFin T ((x.2.2.2.val : ℤ) + (-k)))
      left_inv := fun ⟨x0, x1, x2, t⟩ => by
        dsimp only
        rw [intModFin_add_intModFin]
        have h : (t.val : ℤ) + k + -k = (t.val : ℤ) := by ring
        rw [h, intModFin_natCast_of_lt t.isLt]
      right_inv := fun ⟨x0, x1, x2, t⟩ => by
        dsimp only
        rw [intModFin_add_intModFin]
        have h : (t.val : ℤ) + -k + k = (t.val : ℤ) := by ring
        rw [h, intModFin_natCast_of_lt t.isLt] }
  have hshiftSite : ∀ x : Site4 L T,
      shiftSite x = (x.1, x.2.1, x.2.2.1, intModFin T ((x.2.2.2.val : ℤ) + k)) := fun _ => rfl
  let shiftLink : Link4 L T ≃ Link4 L T :=
    { toFun := fun e => (shiftSite e.1, e.2)
      invFun := fun e => (shiftSite.symm e.1, e.2)
      left_inv := fun ⟨x, μ⟩ => Prod.ext (shiftSite.left_inv x) rfl
      right_inv := fun ⟨x, μ⟩ => Prod.ext (shiftSite.right_inv x) rfl }
  have hstep : ∀ x μ, shiftSite (stepSite4 x μ) = stepSite4 (shiftSite x) μ := by
    intro ⟨x0, x1, x2, t⟩ μ
    fin_cases μ
    · rfl
    · rfl
    · rfl
    · rw [hshiftSite, hshiftSite]
      dsimp only [stepSite4]
      congr 1; congr 1; congr 1
      have h1 : ((finSuccMod t).val : ℤ) = ((intModFin T ((t.val : ℤ) + 1)).val : ℤ) := by
        rw [intModFin_add_one, intModFin_natCast_of_lt t.isLt]
      rw [h1, intModFin_add_intModFin, ← intModFin_add_one]
      congr 1; ring
  have hact : ∀ U : Config4 L T, wilsonAction4 β (piPermEquiv shiftLink U) = wilsonAction4 β U := by
    intro U
    unfold wilsonAction4
    congr 1
    have hplaq : ∀ x μ ν,
        plaquetteHol4 (piPermEquiv shiftLink U) x μ ν = plaquetteHol4 U (shiftSite x) μ ν := by
      intro x μ ν
      simp [plaquetteHol4, piPermEquiv, shiftLink, hstep]
    simp_rw [hplaq]
    exact shiftSite.sum_comp (fun y => ∑ p ∈ plaqPairs4, SU2.normTrace (plaquetteHol4 U y p.1 p.2))
  have hmp : MeasurePreserving (piPermEquiv shiftLink) (configHaar4 L T) (configHaar4 L T) :=
    measurePreserving_piHaar_perm shiftLink
  have heq_fn : timeShift4 (L := L) (T := T) k = piPermEquiv shiftLink := rfl
  unfold wilsonExpect4
  congr 1
  rw [heq_fn]
  have hcomp := hmp.integral_comp' (g := fun U => F U * wilsonWeight4 β U)
  rw [← hcomp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp [wilsonWeight4, hact U]

def piEmbEquiv {E₁ E₂ : Type*} [DecidableEq E₂] (ι : E₁ ↪ E₂) :
    (E₂ → SU2) ≃ᵐ (E₁ → SU2) × ({ e : E₂ // e ∉ Set.range ι } → SU2) := by
  classical
  exact
    { toFun := fun U => (fun c => U (ι c), fun y => U y.1)
      invFun := fun p e =>
        if h : ∃ c : E₁, ι c = e then p.1 (Classical.choose h) else p.2 ⟨e, h⟩
      left_inv := fun U => by
        funext e
        by_cases h : ∃ c : E₁, ι c = e
        · simp only [h, ↓reduceDIte, Classical.choose_spec h]
        · simp only [h, ↓reduceDIte]
      right_inv := fun ⟨W, V⟩ => by
        apply Prod.ext
        · funext c
          have h : ∃ c' : E₁, ι c' = ι c := ⟨c, rfl⟩
          simp only [h, ↓reduceDIte]
          congr 1
          exact ι.injective (Classical.choose_spec h)
        · funext ⟨e, he⟩
          have h : ¬∃ c : E₁, ι c = e := he
          simp only [h, ↓reduceDIte]
      measurable_toFun :=
        (measurable_pi_iff.mpr fun c => measurable_pi_apply (ι c)).prodMk
          (measurable_pi_iff.mpr fun y => measurable_pi_apply y.1)
      measurable_invFun := measurable_pi_iff.mpr fun e => by
        change Measurable (fun p : (E₁ → SU2) × ({ e : E₂ // e ∉ Set.range ι } → SU2) =>
          if h : ∃ c : E₁, ι c = e then p.1 (Classical.choose h) else p.2 ⟨e, h⟩)
        by_cases h : ∃ c : E₁, ι c = e
        · simp only [h, ↓reduceDIte]
          exact (measurable_pi_apply (Classical.choose h)).comp measurable_fst
        · simp only [h, ↓reduceDIte]
          exact (measurable_pi_apply (⟨e, h⟩ : { e : E₂ // e ∉ Set.range ι })).comp measurable_snd }

lemma measurePreserving_piEmbEquiv {E₁ E₂ : Type*} [Fintype E₁] [Fintype E₂] [DecidableEq E₂]
    (ι : E₁ ↪ E₂) :
    MeasurePreserving (piEmbEquiv ι) (piHaar E₂)
      ((piHaar E₁).prod (piHaar { e : E₂ // e ∉ Set.range ι })) := by
  classical
  have hsymm : MeasurePreserving (piEmbEquiv ι).symm
      ((piHaar E₁).prod (piHaar { e : E₂ // e ∉ Set.range ι })) (piHaar E₂) := by
    refine ⟨(piEmbEquiv ι).symm.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply (piEmbEquiv ι).symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : (piEmbEquiv ι).symm ⁻¹' (Set.univ.pi s) =
        (Set.univ.pi (fun c : E₁ => s (ι c))) ×ˢ
          (Set.univ.pi (fun y : { e : E₂ // e ∉ Set.range ι } => s y.1)) := by
      ext ⟨W, V⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
      constructor
      · intro h
        refine ⟨fun c => ?_, fun ⟨e, he⟩ => ?_⟩
        · have h1 := h (ι c)
          have hex : ∃ c' : E₁, ι c' = ι c := ⟨c, rfl⟩
          have hch : Classical.choose hex = c := ι.injective (Classical.choose_spec hex)
          simpa [piEmbEquiv, hex, hch] using h1
        · have h1 := h e
          have hnex : ¬∃ c : E₁, ι c = e := he
          simpa [piEmbEquiv, hnex] using h1
      · rintro ⟨h1, h2⟩ e
        by_cases hex : ∃ c : E₁, ι c = e
        · have hch : ι (Classical.choose hex) = e := Classical.choose_spec hex
          have hval : (piEmbEquiv ι).symm (W, V) e = W (Classical.choose hex) := by
            simp [piEmbEquiv, hex]
          rw [hval]
          have hmem := h1 (Classical.choose hex)
          rw [hch] at hmem
          exact hmem
        · simpa [piEmbEquiv, hex] using h2 ⟨e, hex⟩
    rw [hpre, Measure.prod_prod, piHaar, piHaar, Measure.pi_pi, Measure.pi_pi]
    let im : Finset E₂ := Finset.univ.image ι
    have h1 : ∏ c : E₁, su2Haar (s (ι c)) = ∏ e ∈ im, su2Haar (s e) :=
      (Finset.prod_image (f := fun e => su2Haar (s e)) (s := Finset.univ)
        fun a _ b _ h => ι.injective h).symm
    have h2 : ∏ y : { e : E₂ // e ∉ Set.range ι }, su2Haar (s y.1) =
        ∏ e ∈ Finset.univ \ im, su2Haar (s e) := by
      refine (Finset.prod_subtype (Finset.univ \ im) (fun e => ?_)
        (fun e => su2Haar (s e))).symm
      simp [im, Set.mem_range]
    rw [h1, h2, ← Finset.prod_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ im)]
  exact hsymm.symm

lemma integral_piHaar_comp_emb {E₁ E₂ : Type*} [Fintype E₁] [Fintype E₂] [DecidableEq E₂]
    (ι : E₁ ↪ E₂) {H : (E₁ → SU2) → ℝ}
    (hH_meas : Measurable H) (hH_bd : ∃ M : ℝ, ∀ W, |H W| ≤ M) :
    ∫ U : E₂ → SU2, H (fun c => U (ι c)) ∂piHaar E₂ = ∫ W : E₁ → SU2, H W ∂piHaar E₁ := by
  have hcomp := (measurePreserving_piEmbEquiv ι).symm.integral_comp'
    (g := fun U : E₂ → SU2 => H (fun c => U (ι c)))
  rw [← hcomp]
  have hfst : ∀ p : (E₁ → SU2) × ({ e : E₂ // e ∉ Set.range ι } → SU2),
      H (fun c => (piEmbEquiv ι).symm p (ι c)) = H p.1 := fun p => by
    congr 1
    have h := (piEmbEquiv ι).apply_symm_apply p
    exact congrArg Prod.fst h
  simp_rw [hfst]
  rcases hH_bd with ⟨M, hM⟩
  have hint : Integrable (fun p : (E₁ → SU2) × ({ e : E₂ // e ∉ Set.range ι } → SU2) => H p.1)
      ((piHaar E₁).prod (piHaar { e : E₂ // e ∉ Set.range ι })) :=
    Integrable.of_bound (hH_meas.comp measurable_fst).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hM p.1)
  rw [integral_prod _ hint]
  simp [integral_const]

lemma gibbsExpect_comp_emb {E₁ E₂ : Type*} [Fintype E₁] [Fintype E₂] [DecidableEq E₂]
    (ι : E₁ ↪ E₂) {S F : (E₁ → SU2) → ℝ}
    (hS_meas : Measurable S) (hS_bd : ∃ B : ℝ, ∀ W, |S W| ≤ B)
    (hF_meas : Measurable F) (hF_bd : ∃ M : ℝ, ∀ W, |F W| ≤ M) :
    gibbsExpect (fun U : E₂ → SU2 => S (fun c => U (ι c)))
      (fun U : E₂ → SU2 => F (fun c => U (ι c))) =
      gibbsExpect S F := by
  rcases hS_bd with ⟨B, hB⟩
  rcases hF_bd with ⟨M, hM⟩
  unfold gibbsExpect gibbsPartition gibbsWeight
  dsimp only
  have hnum_bd : ∃ M' : ℝ, ∀ W, |F W * Real.exp (S W)| ≤ M' :=
    ⟨max M 0 * Real.exp B, fun W => by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul ((hM W).trans (le_max_left _ _))
        (Real.exp_le_exp.mpr ((le_abs_self _).trans (hB W)))
        (Real.exp_pos _).le (le_max_right _ _)⟩
  have hden_bd : ∃ M' : ℝ, ∀ W, |Real.exp (S W)| ≤ M' :=
    ⟨Real.exp B, fun W => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hB W))⟩
  have hden : ∫ U : E₂ → SU2, Real.exp (S (fun c => U (ι c))) ∂piHaar E₂ =
      ∫ W : E₁ → SU2, Real.exp (S W) ∂piHaar E₁ :=
    integral_piHaar_comp_emb ι (H := fun W => Real.exp (S W))
      (Real.continuous_exp.measurable.comp hS_meas) hden_bd
  have hnum : ∫ U : E₂ → SU2, F (fun c => U (ι c)) * Real.exp (S (fun c => U (ι c))) ∂piHaar E₂ =
      ∫ W : E₁ → SU2, F W * Real.exp (S W) ∂piHaar E₁ :=
    integral_piHaar_comp_emb ι (H := fun W => F W * Real.exp (S W))
      (hF_meas.mul (Real.continuous_exp.measurable.comp hS_meas)) hnum_bd
  rw [hden, hnum]

abbrev CubeSite (K : ℕ) : Type :=
  Fin (2 * K + 1) × Fin (2 * K + 1) × Fin (2 * K + 1) × Fin (2 * K + 1)

abbrev CubeLink (K : ℕ) : Type := CubeSite K × Fin 4

def cubeCoordToZ (K : ℕ) (i : Fin (2 * K + 1)) : ℤ := (i.val : ℤ) - (K : ℤ)

def cubeToZ4 (K : ℕ) (c : CubeSite K) : SiteZ4 :=
  (cubeCoordToZ K c.1, cubeCoordToZ K c.2.1, cubeCoordToZ K c.2.2.1, cubeCoordToZ K c.2.2.2)

def zCoordToCube (K : ℕ) (a : ℤ) (ha : a.natAbs ≤ K) : Fin (2 * K + 1) :=
  ⟨(a + (K : ℤ)).toNat, by omega⟩

def z4ToCube (K : ℕ) (z : SiteZ4) (hz : siteZ4Norm z ≤ K) : CubeSite K :=
  (zCoordToCube K z.1 ((siteZ4Norm_le_iff z K).mp hz).1,
   zCoordToCube K z.2.1 ((siteZ4Norm_le_iff z K).mp hz).2.1,
   zCoordToCube K z.2.2.1 ((siteZ4Norm_le_iff z K).mp hz).2.2.1,
   zCoordToCube K z.2.2.2 ((siteZ4Norm_le_iff z K).mp hz).2.2.2)

lemma siteZ4Norm_cubeToZ4_le (K : ℕ) (c : CubeSite K) : siteZ4Norm (cubeToZ4 K c) ≤ K := by
  rw [siteZ4Norm_le_iff]
  have h1 := c.1.isLt; have h2 := c.2.1.isLt; have h3 := c.2.2.1.isLt; have h4 := c.2.2.2.isLt
  dsimp only [cubeToZ4, cubeCoordToZ]
  exact ⟨by omega, by omega, by omega, by omega⟩

lemma cubeToZ4_z4ToCube (K : ℕ) (z : SiteZ4) (hz : siteZ4Norm z ≤ K) :
    cubeToZ4 K (z4ToCube K z hz) = z := by
  rcases z with ⟨z0, z1, z2, z3⟩
  have ⟨h0, h1, h2, h3⟩ := (siteZ4Norm_le_iff (z0, z1, z2, z3) K).mp hz
  dsimp only at h0 h1 h2 h3
  apply Prod.ext
  · dsimp only [cubeToZ4, z4ToCube, cubeCoordToZ, zCoordToCube]; omega
  apply Prod.ext
  · dsimp only [cubeToZ4, z4ToCube, cubeCoordToZ, zCoordToCube]; omega
  apply Prod.ext
  · dsimp only [cubeToZ4, z4ToCube, cubeCoordToZ, zCoordToCube]; omega
  · dsimp only [cubeToZ4, z4ToCube, cubeCoordToZ, zCoordToCube]; omega

lemma z4ToCube_cubeToZ4 (K : ℕ) (c : CubeSite K) (hc : siteZ4Norm (cubeToZ4 K c) ≤ K) :
    z4ToCube K (cubeToZ4 K c) hc = c := by
  rcases c with ⟨c0, c1, c2, c3⟩
  apply Prod.ext
  · apply Fin.ext; dsimp only [z4ToCube, cubeToZ4, zCoordToCube, cubeCoordToZ]; omega
  apply Prod.ext
  · apply Fin.ext; dsimp only [z4ToCube, cubeToZ4, zCoordToCube, cubeCoordToZ]; omega
  apply Prod.ext
  · apply Fin.ext; dsimp only [z4ToCube, cubeToZ4, zCoordToCube, cubeCoordToZ]; omega
  · apply Fin.ext; dsimp only [z4ToCube, cubeToZ4, zCoordToCube, cubeCoordToZ]; omega

lemma cubeToZ4_injective (K : ℕ) : Function.Injective (cubeToZ4 K) := by
  intro c₁ c₂ h
  have h1 := z4ToCube_cubeToZ4 K c₁ (siteZ4Norm_cubeToZ4_le K c₁)
  have h2 := z4ToCube_cubeToZ4 K c₂ (siteZ4Norm_cubeToZ4_le K c₂)
  rw [← h1, ← h2]
  congr 1

def extendCubeConfig (K : ℕ) (W : CubeLink K → SU2) : ConfigZ4 :=
  fun e => if h : siteZ4Norm e.1 ≤ K then W (z4ToCube K e.1 h, e.2) else 1

lemma measurable_extendCubeConfig (K : ℕ) : Measurable (extendCubeConfig K) :=
  measurable_pi_iff.mpr fun e => by
    change Measurable (fun W : CubeLink K → SU2 =>
      if h : siteZ4Norm e.1 ≤ K then W (z4ToCube K e.1 h, e.2) else 1)
    by_cases h : siteZ4Norm e.1 ≤ K
    · simp only [h, ↓reduceDIte]; exact measurable_pi_apply _
    · simp only [h, ↓reduceDIte]; exact measurable_const

def plaquetteHolZ4 (U : ConfigZ4) (z : SiteZ4) (μ ν : Fin 4) : SU2 :=
  U (z, μ) * U (stepSiteZ4 z μ, ν) * (U (stepSiteZ4 z ν, μ))⁻¹ * (U (z, ν))⁻¹

def isCubePlaq (K : ℕ) (z : SiteZ4) (p : Fin 4 × Fin 4) : Prop :=
  siteZ4Norm z ≤ K ∧ siteZ4Norm (stepSiteZ4 z p.1) ≤ K ∧ siteZ4Norm (stepSiteZ4 z p.2) ≤ K

instance (K : ℕ) (z : SiteZ4) (p : Fin 4 × Fin 4) : Decidable (isCubePlaq K z p) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def wilsonCubeAction (K : ℕ) (β : ℝ) (W : CubeLink K → SU2) : ℝ :=
  ∑ c : CubeSite K, ∑ p ∈ plaqPairs4,
    if isCubePlaq K (cubeToZ4 K c) p then
      β * SU2.normTrace (plaquetteHolZ4 (extendCubeConfig K W) (cubeToZ4 K c) p.1 p.2)
    else 0

lemma measurable_wilsonCubeAction (K : ℕ) (β : ℝ) : Measurable (wilsonCubeAction K β) := by
  unfold wilsonCubeAction
  refine Finset.measurable_sum _ fun c _ => Finset.measurable_sum _ fun p _ => ?_
  by_cases h : isCubePlaq K (cubeToZ4 K c) p
  · simp only [h, ↓reduceIte]
    refine measurable_const.mul (SU2.continuous_normTrace.measurable.comp ?_)
    unfold plaquetteHolZ4
    have hm : ∀ e : LinkZ4, Measurable (fun W : CubeLink K → SU2 => extendCubeConfig K W e) :=
      fun e => (measurable_pi_apply e).comp (measurable_extendCubeConfig K)
    exact (((hm _).mul (hm _)).mul (continuous_inv.measurable.comp (hm _))).mul
      (continuous_inv.measurable.comp (hm _))
  · simp only [h, ↓reduceIte]; exact measurable_const

lemma bounded_wilsonCubeAction (K : ℕ) (β : ℝ) :
    ∃ B : ℝ, ∀ W : CubeLink K → SU2, |wilsonCubeAction K β W| ≤ B := by
  refine ⟨∑ _c : CubeSite K, ∑ _p ∈ plaqPairs4, |β|, fun W => ?_⟩
  let term : CubeSite K → Fin 4 × Fin 4 → ℝ := fun c p =>
    if isCubePlaq K (cubeToZ4 K c) p then
      β * SU2.normTrace (plaquetteHolZ4 (extendCubeConfig K W) (cubeToZ4 K c) p.1 p.2)
    else 0
  change |∑ c : CubeSite K, ∑ p ∈ plaqPairs4, term c p| ≤ _
  calc
    |∑ c : CubeSite K, ∑ p ∈ plaqPairs4, term c p|
        ≤ ∑ c : CubeSite K, |∑ p ∈ plaqPairs4, term c p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c : CubeSite K, ∑ p ∈ plaqPairs4, |term c p| :=
          Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c : CubeSite K, ∑ _p ∈ plaqPairs4, |β| := by
          refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun p _ => ?_
          dsimp only [term]
          by_cases h : isCubePlaq K (cubeToZ4 K c) p
          · simp only [h, ↓reduceIte, abs_mul]
            calc
              |β| * |SU2.normTrace (plaquetteHolZ4 (extendCubeConfig K W) (cubeToZ4 K c) p.1 p.2)|
                  ≤ |β| * 1 :=
                mul_le_mul_of_nonneg_left (SU2.abs_normTrace_le_one _) (abs_nonneg _)
              _ = |β| := mul_one _
          · simp only [h, ↓reduceIte, abs_zero]; exact abs_nonneg _

def wilsonCubeExpect (K : ℕ) (β : ℝ) (F : ConfigZ4 → ℝ) : ℝ :=
  gibbsExpect (wilsonCubeAction K β) (fun W => F (extendCubeConfig K W))

theorem wilsonWeighted_cube_comparison {L T : ℕ} [NeZero L] [NeZero T]
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 72)
    {K R : ℕ} (hRK : R < K)
    {π : SiteZ4 → Site4 L T}
    (hπ_step : ∀ z μ, π (stepSiteZ4 z μ) = stepSite4 (π z) μ)
    (hπ_inj : ∀ z₁ z₂, siteZ4Norm z₁ ≤ K → siteZ4Norm z₂ ≤ K → π z₁ = π z₂ → z₁ = z₂)
    {w : Site4 L T → Fin 4 × Fin 4 → ℝ}
    (hw_le : ∀ x p, |w x p| ≤ β)
    (hw_cube : ∀ c : CubeSite K, ∀ p ∈ plaqPairs4,
      isCubePlaq K (cubeToZ4 K c) p → w (π (cubeToZ4 K c)) p = β)
    {F : ConfigZ4 → ℝ} (hF_meas : Measurable F) {M : ℝ} (hF_bd : ∀ U, |F U| ≤ M)
    (hF_dep : ∀ U V, (∀ e : LinkZ4, siteZ4Norm e.1 ≤ R → U e = V e) → F U = F V) :
    |gibbsExpect (wilsonWeightedAction4 w) (fun U => F (pullbackConfig π U)) -
        wilsonCubeExpect K β F| ≤
      (2 * max M 0 * (Fintype.card (CubeLink R) : ℝ)) *
        Real.exp (-(-Real.log (72 * β)) * ((K : ℝ) - (R : ℝ))) := by
  classical
  have hM_le : ∀ U, |F U| ≤ max M 0 := fun U => (hF_bd U).trans (le_max_left _ _)
  let ιSite : CubeSite K ↪ Site4 L T :=
    ⟨fun c => π (cubeToZ4 K c), fun c₁ c₂ h =>
      cubeToZ4_injective K (hπ_inj _ _ (siteZ4Norm_cubeToZ4_le K c₁)
        (siteZ4Norm_cubeToZ4_le K c₂) h)⟩
  have hιSite : ∀ c : CubeSite K, ιSite c = π (cubeToZ4 K c) := fun _ => rfl
  let ι : CubeLink K ↪ Link4 L T :=
    ⟨fun c => (ιSite c.1, c.2), fun ⟨c₁, μ₁⟩ ⟨c₂, μ₂⟩ h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (ιSite.injective h.1) h.2⟩
  have hι : ∀ c : CubeLink K, ι c = (π (cubeToZ4 K c.1), c.2) := fun _ => rfl
  let wCube : Site4 L T → Fin 4 × Fin 4 → ℝ := fun x p =>
    if ∃ c : CubeSite K, ιSite c = x ∧ isCubePlaq K (cubeToZ4 K c) p then β else 0

  have hS2_eq : ∀ U : Config4 L T,
      wilsonWeightedAction4 wCube U = wilsonCubeAction K β (fun c => U (ι c)) := by
    intro U
    unfold wilsonWeightedAction4 wilsonCubeAction
    let imS : Finset (Site4 L T) := Finset.univ.image ιSite
    rw [← Finset.sum_subset (Finset.subset_univ imS)]
    · rw [Finset.sum_image (fun a _ b _ h => ιSite.injective h)]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun p _ => ?_
      have hex_iff : (∃ c' : CubeSite K, ιSite c' = ιSite c ∧ isCubePlaq K (cubeToZ4 K c') p) ↔
          isCubePlaq K (cubeToZ4 K c) p :=
        ⟨fun ⟨c', h1, h2⟩ => (ιSite.injective h1) ▸ h2, fun h => ⟨c, rfl, h⟩⟩
      by_cases hcp : isCubePlaq K (cubeToZ4 K c) p
      · have hex : ∃ c' : CubeSite K, ιSite c' = ιSite c ∧ isCubePlaq K (cubeToZ4 K c') p :=
          hex_iff.mpr hcp
        simp only [wCube, hex, hcp, ↓reduceIte]
        congr 2
        unfold plaquetteHol4 plaquetteHolZ4
        have hlink : ∀ (z : SiteZ4) (α : Fin 4), siteZ4Norm z ≤ K →
            U (π z, α) = extendCubeConfig K (fun l => U (ι l)) (z, α) := fun z α hz => by
          simp only [extendCubeConfig, hz, ↓reduceDIte, hι, cubeToZ4_z4ToCube K z hz]
        rcases hcp with ⟨hz0, hz1, hz2⟩
        rw [hιSite c, ← hπ_step, ← hπ_step, hlink _ _ hz0, hlink _ _ hz1, hlink _ _ hz2,
          hlink _ _ hz0]
      · have hnex : ¬∃ c' : CubeSite K, ιSite c' = ιSite c ∧ isCubePlaq K (cubeToZ4 K c') p :=
          fun h => hcp (hex_iff.mp h)
        simp only [wCube, hnex, hcp, ↓reduceIte, zero_mul]
    · intro x _ hx
      refine Finset.sum_eq_zero fun p _ => ?_
      have hnex : ¬∃ c : CubeSite K, ιSite c = x ∧ isCubePlaq K (cubeToZ4 K c) p := by
        rintro ⟨c, hc, _⟩
        exact hx (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hc⟩)
      simp only [wCube, hnex, ↓reduceIte, zero_mul]

  have hF_eq : ∀ U : Config4 L T,
      F (pullbackConfig π U) = F (extendCubeConfig K (fun c => U (ι c))) := fun U =>
    hF_dep _ _ fun ⟨z, α⟩ hz => by
      dsimp only at hz
      have hzK : siteZ4Norm z ≤ K := by omega
      simp only [pullbackConfig, extendCubeConfig, hzK, ↓reduceDIte, hι, cubeToZ4_z4ToCube K z hzK]

  have hcube_eq : gibbsExpect (wilsonWeightedAction4 wCube) (fun U => F (pullbackConfig π U)) =
      wilsonCubeExpect K β F := by
    have hSfun : wilsonWeightedAction4 wCube = fun U => wilsonCubeAction K β (fun c => U (ι c)) :=
      funext hS2_eq
    have hFfun : (fun U => F (pullbackConfig π U)) =
        fun U => F (extendCubeConfig K (fun c => U (ι c))) := funext hF_eq
    rw [hSfun, hFfun]
    exact gibbsExpect_comp_emb ι (measurable_wilsonCubeAction K β) (bounded_wilsonCubeAction K β)
      (hF_meas.comp (measurable_extendCubeConfig K)) ⟨M, fun W => hF_bd _⟩
  rw [← hcube_eq]

  let Bset : Finset (Link4 L T) :=
    Finset.univ.filter fun e => ¬∃ z : SiteZ4, siteZ4Norm z < K ∧ π z = e.1

  have hinc_cube : ∀ e : Link4 L T, e ∉ Bset →
      ∃ z : SiteZ4, siteZ4Norm z < K ∧ π z = e.1 ∧
        ∀ qp ∈ incidentPlaqs4 e,
          ∃ z₀ : SiteZ4, π z₀ = qp.1 ∧ isCubePlaq K z₀ qp.2 ∧
            ∀ e' ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2,
              ∃ z' : SiteZ4, π z' = e'.1 ∧ siteZ4Norm z' ≤ siteZ4Norm z + 1 := by
    intro e he
    have hex : ∃ z : SiteZ4, siteZ4Norm z < K ∧ π z = e.1 := by
      by_contra hnot
      exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hnot⟩)
    rcases hex with ⟨z, hzK, hze⟩
    refine ⟨z, hzK, hze, fun qp hqp => ?_⟩
    simp only [incidentPlaqs4, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hqp
    rcases hqp with ⟨γ, hγ, rfl | rfl⟩
    · let p : Fin 4 × Fin 4 := if e.2 < γ then (e.2, γ) else (γ, e.2)
      refine ⟨z, hze, ?_, fun e' he' => ?_⟩
      · refine ⟨by omega, ?_, ?_⟩
        · exact (siteZ4Norm_stepSiteZ4_le z p.1).trans (by omega)
        · exact (siteZ4Norm_stepSiteZ4_le z p.2).trans (by omega)
      · simp only [plaqLinks4, Finset.mem_insert, Finset.mem_singleton] at he'
        rcases he' with rfl | rfl | rfl | rfl
        · exact ⟨z, hze, by omega⟩
        · exact ⟨stepSiteZ4 z p.1, by rw [hπ_step, hze], siteZ4Norm_stepSiteZ4_le z p.1⟩
        · exact ⟨stepSiteZ4 z p.2, by rw [hπ_step, hze], siteZ4Norm_stepSiteZ4_le z p.2⟩
        · exact ⟨z, hze, by omega⟩
    · let p : Fin 4 × Fin 4 := if e.2 < γ then (e.2, γ) else (γ, e.2)
      have hback : π (backSiteZ4 z γ) = backSite4 e.1 γ := by
        rw [backSite4_proj_of_step hπ_step, hze]
      have hnorm_p1 : siteZ4Norm (stepSiteZ4 (backSiteZ4 z γ) p.1) ≤ siteZ4Norm z + 1 := by
        dsimp only [p]
        split_ifs
        · exact siteZ4Norm_step_back_le z hγ.symm
        · rw [stepSiteZ4_backSiteZ4]; omega
      have hnorm_p2 : siteZ4Norm (stepSiteZ4 (backSiteZ4 z γ) p.2) ≤ siteZ4Norm z + 1 := by
        dsimp only [p]
        split_ifs
        · rw [stepSiteZ4_backSiteZ4]; omega
        · exact siteZ4Norm_step_back_le z hγ.symm
      refine ⟨backSiteZ4 z γ, hback, ?_, fun e' he' => ?_⟩
      · refine ⟨(siteZ4Norm_backSiteZ4_le z γ).trans (by omega),
          hnorm_p1.trans (by omega), hnorm_p2.trans (by omega)⟩
      · simp only [plaqLinks4, Finset.mem_insert, Finset.mem_singleton] at he'
        rcases he' with rfl | rfl | rfl | rfl
        · exact ⟨backSiteZ4 z γ, hback, siteZ4Norm_backSiteZ4_le z γ⟩
        · exact ⟨stepSiteZ4 (backSiteZ4 z γ) p.1, by rw [hπ_step, hback], hnorm_p1⟩
        · exact ⟨stepSiteZ4 (backSiteZ4 z γ) p.2, by rw [hπ_step, hback], hnorm_p2⟩
        · exact ⟨backSiteZ4 z γ, hback, siteZ4Norm_backSiteZ4_le z γ⟩
  have hdiff : ∀ e, e ∉ Bset → ∀ U u v,
      wilsonWeightedAction4 w (Function.update U e u) -
          wilsonWeightedAction4 w (Function.update U e v) =
        wilsonWeightedAction4 wCube (Function.update U e u) -
          wilsonWeightedAction4 wCube (Function.update U e v) := by
    intro e he U u v
    obtain ⟨z, hzK, hze, hinc⟩ := hinc_cube e he
    unfold wilsonWeightedAction4
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    by_cases hmem : (x, p) ∈ incidentPlaqs4 e
    · obtain ⟨z₀, hz₀_eq, hz₀_cp, _⟩ := hinc (x, p) hmem
      let c₀ : CubeSite K := z4ToCube K z₀ hz₀_cp.1
      have hc₀_eq : cubeToZ4 K c₀ = z₀ := cubeToZ4_z4ToCube K z₀ hz₀_cp.1
      have hιc₀ : ιSite c₀ = x := by rw [hιSite, hc₀_eq]; exact hz₀_eq
      have hw1 : w x p = β := by
        rw [← hιc₀, hιSite]
        exact hw_cube c₀ p hp (by rwa [hc₀_eq])
      have hw2 : wCube x p = β := by
        have hex : ∃ c : CubeSite K, ιSite c = x ∧ isCubePlaq K (cubeToZ4 K c) p :=
          ⟨c₀, hιc₀, by rwa [hc₀_eq]⟩
        simp only [wCube, hex, ↓reduceIte]
      rw [hw1, hw2]
    · have he_not : e ∉ plaqLinks4 x p.1 p.2 := fun h =>
        hmem (mem_incidentPlaqs4_of_mem_plaqLinks4 hp h)
      have hhol : plaquetteHol4 (Function.update U e u) x p.1 p.2 =
          plaquetteHol4 (Function.update U e v) x p.1 p.2 :=
        plaquetteHol4_congr_plaqLinks4 fun l hl => by
          have hne : l ≠ e := fun h => he_not (h ▸ hl)
          simp [Function.update, hne]
      rw [hhol, sub_self, sub_self]

  let d : Link4 L T → ℝ := fun e =>
    if h : ∃ c : CubeSite K, ιSite c = e.1 then
      (siteZ4Norm (cubeToZ4 K (Classical.choose h)) : ℝ)
    else (K : ℝ)
  have hd_val : ∀ (z : SiteZ4) (hz : siteZ4Norm z ≤ K) (α : Fin 4),
      d (π z, α) = (siteZ4Norm z : ℝ) := fun z hz α => by
    let c : CubeSite K := z4ToCube K z hz
    have hc : ιSite c = π z := by rw [hιSite]; simp [c, cubeToZ4_z4ToCube K z hz]
    have hex : ∃ c' : CubeSite K, ιSite c' = π z := ⟨c, hc⟩
    have hch : Classical.choose hex = c := ιSite.injective ((Classical.choose_spec hex).trans hc.symm)
    dsimp only [d]
    simp only [hex, ↓reduceDIte, hch, c, cubeToZ4_z4ToCube K z hz]
  have hd_lip : ∀ e, e ∉ Bset → ∀ e', wilson4DMatrix β e e' ≠ 0 → d e' ≤ d e + 1 := by
    intro e he e' hne
    obtain ⟨z, hzK, hze, hinc⟩ := hinc_cube e he
    have hde : d e = (siteZ4Norm z : ℝ) := by
      rcases e with ⟨x, α⟩
      dsimp only at hze
      rw [← hze, hd_val z (by omega) α]
    unfold wilson4DMatrix at hne
    by_cases heq : e' = e
    · simp [heq] at hne
    · simp only [heq, ↓reduceIte] at hne
      obtain ⟨qp, hqp, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have he'_mem : e' ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2 := by
        by_contra hnot; simp [hnot] at hterm
      obtain ⟨_, _, _, hlinks⟩ := hinc qp hqp
      obtain ⟨z', hz'_eq, hz'_le⟩ := hlinks e' he'_mem
      have hde' : d e' = (siteZ4Norm z' : ℝ) := by
        rcases e' with ⟨x', α'⟩
        dsimp only at hz'_eq
        rw [← hz'_eq, hd_val z' (by omega) α']
      rw [hde, hde']
      exact_mod_cast hz'_le
  have hD : ∀ e ∈ Bset, (K : ℝ) ≤ d e := by
    intro e he
    have hnot : ¬∃ z : SiteZ4, siteZ4Norm z < K ∧ π z = e.1 := (Finset.mem_filter.mp he).2
    dsimp only [d]
    split_ifs with hex
    · have hnorm_le : siteZ4Norm (cubeToZ4 K (Classical.choose hex)) ≤ K :=
        siteZ4Norm_cubeToZ4_le K _
      have hnotlt : ¬siteZ4Norm (cubeToZ4 K (Classical.choose hex)) < K := fun hlt =>
        hnot ⟨cubeToZ4 K (Classical.choose hex), hlt, Classical.choose_spec hex⟩
      have heqK : siteZ4Norm (cubeToZ4 K (Classical.choose hex)) = K := by omega
      exact_mod_cast heqK.ge
    · exact le_rfl

  let AR : Finset (Link4 L T) :=
    Finset.univ.image fun c : CubeLink R => (π (cubeToZ4 R c.1), c.2)
  have hF_pull_dep : ∀ U V : Config4 L T, (∀ e ∈ AR, U e = V e) →
      F (pullbackConfig π U) = F (pullbackConfig π V) := fun U V hUV =>
    hF_dep _ _ fun ⟨z, α⟩ hz => by
      dsimp only at hz
      let c : CubeLink R := (z4ToCube R z hz, α)
      have hc_mem : (π z, α) ∈ AR := Finset.mem_image.mpr
        ⟨c, Finset.mem_univ c, by simp [c, cubeToZ4_z4ToCube R z hz]⟩
      exact hUV (π z, α) hc_mem
  have hF_lip := IsLinkLip.of_support_bound AR (le_max_right M 0) (fun U => hM_le _) hF_pull_dep
  have hα_pos : 0 < 72 * β := by linarith
  have hα_lt : 72 * β < 1 := by linarith
  have hlam_pos : 0 < -Real.log (72 * β) := neg_pos.mpr (Real.log_neg hα_pos hα_lt)
  have hcomp := dobrushin_boundary_comparison
    (continuous_wilsonWeightedAction4 w).measurable (bounded_wilsonWeightedAction4 w)
    (continuous_wilsonWeightedAction4 wCube).measurable (bounded_wilsonWeightedAction4 wCube)
    Bset hdiff hα_pos hα_lt
    (wilson4DMatrix_nonneg hβ_pos.le) (wilson4DMatrix_diag β)
    (fun e _ => wilson4DMatrix_row_sum_le hβ_pos.le e)
    (fun e _ => hasSingleLinkVarBound_wilsonWeightedAction4 hw_le e)
    hd_lip hD (hF_meas.comp (measurable_pullbackConfig π)) ⟨max M 0, fun U => hM_le _⟩ hF_lip
  have hpref : ∑ e : Link4 L T,
      Real.exp ((-Real.log (72 * β)) * d e) * (if e ∈ AR then 2 * max M 0 else 0) ≤
      (2 * max M 0 * (Fintype.card (CubeLink R) : ℝ)) *
        Real.exp ((-Real.log (72 * β)) * (R : ℝ)) := by
    rw [← Finset.sum_subset (Finset.subset_univ AR)]
    · calc
        ∑ e ∈ AR, Real.exp ((-Real.log (72 * β)) * d e) * (if e ∈ AR then 2 * max M 0 else 0)
            ≤ ∑ _e ∈ AR, Real.exp ((-Real.log (72 * β)) * (R : ℝ)) * (2 * max M 0) := by
              refine Finset.sum_le_sum fun e he => ?_
              simp only [he, ↓reduceIte]
              rcases Finset.mem_image.mp he with ⟨⟨c, α⟩, _, rfl⟩
              have hcR : siteZ4Norm (cubeToZ4 R c) ≤ R := siteZ4Norm_cubeToZ4_le R c
              have hde : d (π (cubeToZ4 R c), α) = (siteZ4Norm (cubeToZ4 R c) : ℝ) :=
                hd_val (cubeToZ4 R c) (by omega) α
              rw [hde]
              refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
              have hle : (siteZ4Norm (cubeToZ4 R c) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hcR
              nlinarith
        _ = (AR.card : ℝ) * (Real.exp ((-Real.log (72 * β)) * (R : ℝ)) * (2 * max M 0)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card (CubeLink R) : ℝ) *
              (Real.exp ((-Real.log (72 * β)) * (R : ℝ)) * (2 * max M 0)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hcard : AR.card ≤ Fintype.card (CubeLink R) := by
                calc
                  AR.card ≤ (Finset.univ : Finset (CubeLink R)).card := Finset.card_image_le
                  _ = Fintype.card (CubeLink R) := Finset.card_univ
              exact_mod_cast hcard
        _ = (2 * max M 0 * (Fintype.card (CubeLink R) : ℝ)) *
              Real.exp ((-Real.log (72 * β)) * (R : ℝ)) := by ring
    · intro e _ he; simp [he]
  calc
    |gibbsExpect (wilsonWeightedAction4 w) (fun U => F (pullbackConfig π U)) -
        gibbsExpect (wilsonWeightedAction4 wCube) (fun U => F (pullbackConfig π U))|
        ≤ (∑ e : Link4 L T,
            Real.exp ((-Real.log (72 * β)) * d e) * (if e ∈ AR then 2 * max M 0 else 0)) *
          Real.exp (-(-Real.log (72 * β)) * (K : ℝ)) := hcomp
    _ ≤ ((2 * max M 0 * (Fintype.card (CubeLink R) : ℝ)) *
            Real.exp ((-Real.log (72 * β)) * (R : ℝ))) *
          Real.exp (-(-Real.log (72 * β)) * (K : ℝ)) :=
          mul_le_mul_of_nonneg_right hpref (Real.exp_pos _).le
    _ = (2 * max M 0 * (Fintype.card (CubeLink R) : ℝ)) *
          Real.exp (-(-Real.log (72 * β)) * ((K : ℝ) - (R : ℝ))) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2; ring

theorem wilsonPeriodic_cube_comparison (L T : ℕ) [NeZero L] [NeZero T]
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 72)
    {K R : ℕ} (hRK : R < K) (hKL : 2 * K + 1 ≤ L) (hKT : 2 * K + 1 ≤ T)
    {F : ConfigZ4 → ℝ} (hF_meas : Measurable F) {M : ℝ} (hF_bd : ∀ U, |F U| ≤ M)
    (hF_dep : ∀ U V, (∀ e : LinkZ4, siteZ4Norm e.1 ≤ R → U e = V e) → F U = F V) :
    |wilsonExpect4 L T β (fun U => F (pullbackConfig (projPeriodic L T) U)) -
        wilsonCubeExpect K β F| ≤
      (2 * max M 0 * (Fintype.card (CubeLink R) : ℝ)) *
        Real.exp (-(-Real.log (72 * β)) * ((K : ℝ) - (R : ℝ))) := by
  rw [wilsonExpect4_eq_gibbsExpect, wilsonAction4_eq_weighted]
  refine wilsonWeighted_cube_comparison hβ_pos hβ_lt hRK (stepSite4_projPeriodic L T) ?_
    (fun _ _ => by rw [abs_of_pos hβ_pos]) (fun _ _ _ _ => rfl) hF_meas hF_bd hF_dep
  intro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ ha hb heq
  have ⟨ha0, ha1, ha2, ha3⟩ := (siteZ4Norm_le_iff (a0, a1, a2, a3) K).mp ha
  have ⟨hb0, hb1, hb2, hb3⟩ := (siteZ4Norm_le_iff (b0, b1, b2, b3) K).mp hb
  simp only [projPeriodic, Prod.mk.injEq] at heq
  exact Prod.ext (intModFin_inj_on_ball hKL ha0 hb0 heq.1)
    (Prod.ext (intModFin_inj_on_ball hKL ha1 hb1 heq.2.1)
      (Prod.ext (intModFin_inj_on_ball hKL ha2 hb2 heq.2.2.1)
        (intModFin_inj_on_ball hKT ha3 hb3 heq.2.2.2)))

theorem wilsonOpen_cube_comparison (L M : ℕ) [NeZero L] [NeZero (2 * M)]
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 72)
    {K R : ℕ} (hRK : R < K) (hKL : 2 * K + 1 ≤ L) (hKM : K + 2 ≤ M)
    {F : ConfigZ4 → ℝ} (hF_meas : Measurable F) {MF : ℝ} (hF_bd : ∀ U, |F U| ≤ MF)
    (hF_dep : ∀ U V, (∀ e : LinkZ4, siteZ4Norm e.1 ≤ R → U e = V e) → F U = F V) :
    |wilsonOpenExpect4 L M β (fun U => F (pullbackConfig (projShifted L M) U)) -
        wilsonCubeExpect K β F| ≤
      (2 * max MF 0 * (Fintype.card (CubeLink R) : ℝ)) *
        Real.exp (-(-Real.log (72 * β)) * ((K : ℝ) - (R : ℝ))) := by
  rw [wilsonOpenExpect4_eq_gibbsExpect, wilsonOpenAction4_eq_weighted]
  refine wilsonWeighted_cube_comparison hβ_pos hβ_lt hRK (stepSite4_projShifted L M) ?_ ?_ ?_
    hF_meas hF_bd hF_dep
  · intro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ ha hb heq
    have ⟨ha0, ha1, ha2, ha3⟩ := (siteZ4Norm_le_iff (a0, a1, a2, a3) K).mp ha
    have ⟨hb0, hb1, hb2, hb3⟩ := (siteZ4Norm_le_iff (b0, b1, b2, b3) K).mp hb
    simp only [projShifted, Prod.mk.injEq] at heq
    exact Prod.ext (intModFin_inj_on_ball hKL ha0 hb0 heq.1)
      (Prod.ext (intModFin_inj_on_ball hKL ha1 hb1 heq.2.1)
        (Prod.ext (intModFin_inj_on_ball hKL ha2 hb2 heq.2.2.1)
          (intModFin_shift_inj_on_ball (by omega) ha3 hb3 heq.2.2.2)))
  · intro x p
    split_ifs
    · rw [abs_of_pos hβ_pos]
    · rw [abs_zero]; exact hβ_pos.le
  · intro c p _ _
    have ht_norm : (cubeToZ4 K c).2.2.2.natAbs ≤ K :=
      ((siteZ4Norm_le_iff _ K).mp (siteZ4Norm_cubeToZ4_le K c)).2.2.2
    have hlt_open : (projShifted L M (cubeToZ4 K c)).2.2.2.val < 2 * M - 1 := by
      dsimp only [projShifted, intModFin]
      have hnn : 0 ≤ (cubeToZ4 K c).2.2.2 + (M : ℤ) := by omega
      have hlt : (cubeToZ4 K c).2.2.2 + (M : ℤ) < ((2 * M : ℕ) : ℤ) := by omega
      rw [Int.emod_eq_of_lt hnn hlt]
      omega
    simp [hlt_open]

lemma cauchySeq_wilsonCubeExpect {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72)
    {F : ConfigZ4 → ℝ} (hF : IsLocalObs4 F) :
    CauchySeq (fun K => wilsonCubeExpect K β F) := by
  rcases hF with ⟨R, MF, hFm, hFb, hFd⟩
  let lam : ℝ := -Real.log (72 * β)
  have hlam_pos : 0 < lam := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  let C0 : ℝ := 2 * max MF 0 * (Fintype.card (CubeLink R) : ℝ)
  have hC0_nn : 0 ≤ C0 := by positivity
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have htend : Tendsto (fun K : ℕ => 2 * C0 * Real.exp (-lam * ((K : ℝ) - (R : ℝ))))
      atTop (nhds 0) := by
    have h1 : (fun K : ℕ => 2 * C0 * Real.exp (-lam * ((K : ℝ) - (R : ℝ)))) =
        fun K : ℕ => (2 * C0 * Real.exp (lam * (R : ℝ))) * (Real.exp (-lam)) ^ K := by
      funext K
      rw [← Real.exp_natCast_mul, mul_assoc (2 * C0), ← Real.exp_add]
      congr 2; ring
    rw [h1]
    have hlt1 : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hlt1).const_mul
      (2 * C0 * Real.exp (lam * (R : ℝ)))
    simpa only [mul_zero] using h0
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N₀, hN₀⟩ := htend ε hε
  refine ⟨max N₀ (R + 1), fun m hm n hn => ?_⟩
  have hmR : R < m := by omega
  have hnR : R < n := by omega
  let Lbig : ℕ := 2 * max m n + 1
  have : NeZero Lbig := ⟨by dsimp only [Lbig]; omega⟩
  have hbm := wilsonPeriodic_cube_comparison Lbig Lbig hβ.1 hβ.2 hmR
    (by dsimp only [Lbig]; omega) (by dsimp only [Lbig]; omega) hFm hFb hFd
  have hbn := wilsonPeriodic_cube_comparison Lbig Lbig hβ.1 hβ.2 hnR
    (by dsimp only [Lbig]; omega) (by dsimp only [Lbig]; omega) hFm hFb hFd
  have hmin_ge : N₀ ≤ min m n := by omega
  have hexp_m : Real.exp (-lam * ((m : ℝ) - (R : ℝ))) ≤
      Real.exp (-lam * (((min m n : ℕ) : ℝ) - (R : ℝ))) := by
    refine Real.exp_le_exp.mpr ?_
    have hle : ((min m n : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast min_le_left m n
    nlinarith
  have hexp_n : Real.exp (-lam * ((n : ℝ) - (R : ℝ))) ≤
      Real.exp (-lam * (((min m n : ℕ) : ℝ) - (R : ℝ))) := by
    refine Real.exp_le_exp.mpr ?_
    have hle : ((min m n : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast min_le_right m n
    nlinarith
  have hbound_eps : 2 * C0 * Real.exp (-lam * (((min m n : ℕ) : ℝ) - (R : ℝ))) < ε := by
    have h := hN₀ (min m n) hmin_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  rw [Real.dist_eq]
  let eBig : ℝ :=
    wilsonExpect4 Lbig Lbig β (fun U => F (pullbackConfig (projPeriodic Lbig Lbig) U))
  calc
    |wilsonCubeExpect m β F - wilsonCubeExpect n β F|
        ≤ |wilsonCubeExpect m β F - eBig| + |eBig - wilsonCubeExpect n β F| :=
          abs_sub_le _ _ _
    _ = |eBig - wilsonCubeExpect m β F| + |eBig - wilsonCubeExpect n β F| := by
          rw [abs_sub_comm (wilsonCubeExpect m β F)]
    _ ≤ C0 * Real.exp (-lam * ((m : ℝ) - (R : ℝ))) +
        C0 * Real.exp (-lam * ((n : ℝ) - (R : ℝ))) := add_le_add hbm hbn
    _ ≤ C0 * Real.exp (-lam * (((min m n : ℕ) : ℝ) - (R : ℝ))) +
        C0 * Real.exp (-lam * (((min m n : ℕ) : ℝ) - (R : ℝ))) :=
          add_le_add (mul_le_mul_of_nonneg_left hexp_m hC0_nn)
            (mul_le_mul_of_nonneg_left hexp_n hC0_nn)
    _ = 2 * C0 * Real.exp (-lam * (((min m n : ℕ) : ℝ) - (R : ℝ))) := by ring
    _ < ε := hbound_eps

def wilson4DInfExpect (β : ℝ) (hβ : 0 < β ∧ β < 1 / 72) (F : ConfigZ4 → ℝ) : ℝ := by
  classical
  exact if hF : IsLocalObs4 F then
    Classical.choose (cauchySeq_tendsto_of_complete (cauchySeq_wilsonCubeExpect hβ hF))
  else 0

lemma wilson4DInfExpect_tendsto_cube {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72)
    {F : ConfigZ4 → ℝ} (hF : IsLocalObs4 F) :
    Tendsto (fun K => wilsonCubeExpect K β F) atTop (nhds (wilson4DInfExpect β hβ F)) := by
  classical
  unfold wilson4DInfExpect
  simp only [hF, ↓reduceDIte]
  exact Classical.choose_spec (cauchySeq_tendsto_of_complete (cauchySeq_wilsonCubeExpect hβ hF))

def wilsonPeriodicBoxExpect (N : ℕ) (β : ℝ) (F : ConfigZ4 → ℝ) : ℝ :=
  letI : NeZero (2 * N + 3) := ⟨by omega⟩
  letI : NeZero (2 * (N + 2)) := ⟨by omega⟩
  wilsonExpect4 (2 * N + 3) (2 * (N + 2)) β
    (fun U => F (pullbackConfig (projPeriodic (2 * N + 3) (2 * (N + 2))) U))

def wilsonOpenBoxExpect (N : ℕ) (β : ℝ) (F : ConfigZ4 → ℝ) : ℝ :=
  letI : NeZero (2 * N + 3) := ⟨by omega⟩
  letI : NeZero (2 * (N + 2)) := ⟨by omega⟩
  wilsonOpenExpect4 (2 * N + 3) (N + 2) β
    (fun U => F (pullbackConfig (projShifted (2 * N + 3) (N + 2)) U))

theorem wilson4D_infinite_volume_exists {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72)
    {F : ConfigZ4 → ℝ} (hF : IsLocalObs4 F) :
    Tendsto (fun N : ℕ => wilsonPeriodicBoxExpect N β F)
      atTop (nhds (wilson4DInfExpect β hβ F)) ∧
    Tendsto (fun N : ℕ => wilsonOpenBoxExpect N β F)
      atTop (nhds (wilson4DInfExpect β hβ F)) := by
  rcases hF with ⟨R, MF, hFm, hFb, hFd⟩
  have hFloc : IsLocalObs4 F := ⟨R, MF, hFm, hFb, hFd⟩
  have hcube := wilson4DInfExpect_tendsto_cube hβ hFloc
  let lam : ℝ := -Real.log (72 * β)
  have hlam_pos : 0 < lam := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  let C0 : ℝ := 2 * max MF 0 * (Fintype.card (CubeLink R) : ℝ)
  have hdiff_zero : Tendsto (fun N : ℕ => C0 * Real.exp (-lam * ((N : ℝ) - (R : ℝ))))
      atTop (nhds 0) := by
    have h1 : (fun N : ℕ => C0 * Real.exp (-lam * ((N : ℝ) - (R : ℝ)))) =
        fun N : ℕ => (C0 * Real.exp (lam * (R : ℝ))) * (Real.exp (-lam)) ^ N := by
      funext N
      rw [← Real.exp_natCast_mul, mul_assoc C0, ← Real.exp_add]
      congr 2; ring
    rw [h1]
    have hlt1 : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hlt1).const_mul
        (C0 * Real.exp (lam * (R : ℝ)))
  constructor
  · rw [Metric.tendsto_atTop] at hcube hdiff_zero ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hcube (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := hdiff_zero (ε / 2) (half_pos hε)
    refine ⟨max (max N₁ N₂) (R + 1), fun N hN => ?_⟩
    have hNR : R < N := by omega
    have : NeZero (2 * N + 3) := ⟨by omega⟩
    have : NeZero (2 * (N + 2)) := ⟨by omega⟩
    have hcomp : |wilsonPeriodicBoxExpect N β F - wilsonCubeExpect N β F| ≤
        C0 * Real.exp (-lam * ((N : ℝ) - (R : ℝ))) :=
      wilsonPeriodic_cube_comparison (2 * N + 3) (2 * (N + 2)) hβ.1 hβ.2 hNR
        (by omega) (by omega) hFm hFb hFd
    have hc1 := hN₁ N (by omega)
    have hc2 := hN₂ N (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hc2
    rw [Real.dist_eq] at hc1 ⊢
    calc
      |wilsonPeriodicBoxExpect N β F - wilson4DInfExpect β hβ F|
          ≤ |wilsonPeriodicBoxExpect N β F - wilsonCubeExpect N β F| +
            |wilsonCubeExpect N β F - wilson4DInfExpect β hβ F| := abs_sub_le _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt hcomp hc2) hc1
      _ = ε := add_halves ε
  · rw [Metric.tendsto_atTop] at hcube hdiff_zero ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hcube (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := hdiff_zero (ε / 2) (half_pos hε)
    refine ⟨max (max N₁ N₂) (R + 1), fun N hN => ?_⟩
    have hNR : R < N := by omega
    have : NeZero (2 * N + 3) := ⟨by omega⟩
    have : NeZero (2 * (N + 2)) := ⟨by omega⟩
    have hcomp : |wilsonOpenBoxExpect N β F - wilsonCubeExpect N β F| ≤
        C0 * Real.exp (-lam * ((N : ℝ) - (R : ℝ))) :=
      wilsonOpen_cube_comparison (2 * N + 3) (N + 2) hβ.1 hβ.2 hNR
        (by omega) (by omega) hFm hFb hFd
    have hc1 := hN₁ N (by omega)
    have hc2 := hN₂ N (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hc2
    rw [Real.dist_eq] at hc1 ⊢
    calc
      |wilsonOpenBoxExpect N β F - wilson4DInfExpect β hβ F|
          ≤ |wilsonOpenBoxExpect N β F - wilsonCubeExpect N β F| +
            |wilsonCubeExpect N β F - wilson4DInfExpect β hβ F| := abs_sub_le _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt hcomp hc2) hc1
      _ = ε := add_halves ε

end InfiniteVolumeLimit4D

section InfiniteVolumeMassGap4D

lemma wilson4DInfExpect_const {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72) (c : ℝ) :
    wilson4DInfExpect β hβ (fun _ => c) = c := by
  have h1 := (wilson4D_infinite_volume_exists hβ (isLocalObs4_const c)).1
  have hconst : (fun N : ℕ => wilsonPeriodicBoxExpect N β (fun _ => c)) = fun _ => c := by
    funext N
    unfold wilsonPeriodicBoxExpect
    have : NeZero (2 * N + 3) := ⟨by omega⟩
    have : NeZero (2 * (N + 2)) := ⟨by omega⟩
    rw [wilsonExpect4_eq_gibbsExpect]
    exact gibbsExpect_const (continuous_wilsonAction4 β).measurable
      (by rw [wilsonAction4_eq_weighted]; exact bounded_wilsonWeightedAction4 _) c
  rw [hconst] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

lemma wilson4DInfExpect_add {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72)
    {F G : ConfigZ4 → ℝ} (hF : IsLocalObs4 F) (hG : IsLocalObs4 G) :
    wilson4DInfExpect β hβ (fun U => F U + G U) =
      wilson4DInfExpect β hβ F + wilson4DInfExpect β hβ G := by
  have hlimFG := (wilson4D_infinite_volume_exists hβ (isLocalObs4_add hF hG)).1
  have hlimF := (wilson4D_infinite_volume_exists hβ hF).1
  have hlimG := (wilson4D_infinite_volume_exists hβ hG).1
  rcases hF with ⟨_, MF, hFm, hFb, _⟩
  rcases hG with ⟨_, MG, hGm, hGb, _⟩
  have heq : (fun N : ℕ => wilsonPeriodicBoxExpect N β (fun U => F U + G U)) =
      fun N : ℕ => wilsonPeriodicBoxExpect N β F + wilsonPeriodicBoxExpect N β G := by
    funext N
    unfold wilsonPeriodicBoxExpect
    have : NeZero (2 * N + 3) := ⟨by omega⟩
    have : NeZero (2 * (N + 2)) := ⟨by omega⟩
    rw [wilsonExpect4_eq_gibbsExpect, wilsonExpect4_eq_gibbsExpect, wilsonExpect4_eq_gibbsExpect]
    exact gibbsExpect_add (continuous_wilsonAction4 β).measurable
      (by rw [wilsonAction4_eq_weighted]; exact bounded_wilsonWeightedAction4 _)
      (hFm.comp (measurable_pullbackConfig _)) ⟨MF, fun _ => hFb _⟩
      (hGm.comp (measurable_pullbackConfig _)) ⟨MG, fun _ => hGb _⟩
  rw [heq] at hlimFG
  exact tendsto_nhds_unique hlimFG (hlimF.add hlimG)

lemma wilson4DInfExpect_const_mul {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72) (c : ℝ)
    {F : ConfigZ4 → ℝ} (hF : IsLocalObs4 F) :
    wilson4DInfExpect β hβ (fun U => c * F U) = c * wilson4DInfExpect β hβ F := by
  have hlimcF := (wilson4D_infinite_volume_exists hβ (isLocalObs4_const_mul c hF)).1
  have hlimF := (wilson4D_infinite_volume_exists hβ hF).1
  have heq : (fun N : ℕ => wilsonPeriodicBoxExpect N β (fun U => c * F U)) =
      fun N : ℕ => c * wilsonPeriodicBoxExpect N β F := by
    funext N
    unfold wilsonPeriodicBoxExpect
    have : NeZero (2 * N + 3) := ⟨by omega⟩
    have : NeZero (2 * (N + 2)) := ⟨by omega⟩
    rw [wilsonExpect4_eq_gibbsExpect, wilsonExpect4_eq_gibbsExpect]
    exact gibbsExpect_const_mul c
  rw [heq] at hlimcF
  exact tendsto_nhds_unique hlimcF (hlimF.const_mul c)

lemma abs_wilson4DInfExpect_le {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72)
    {F : ConfigZ4 → ℝ} (hF : IsLocalObs4 F) {M : ℝ} (hM : ∀ U, |F U| ≤ M) :
    |wilson4DInfExpect β hβ F| ≤ M := by
  have hlim := (wilson4D_infinite_volume_exists hβ hF).1
  rcases hF with ⟨_, _, hFm, _, _⟩
  refine le_of_tendsto hlim.abs (Filter.Eventually.of_forall fun N => ?_)
  unfold wilsonPeriodicBoxExpect
  have : NeZero (2 * N + 3) := ⟨by omega⟩
  have : NeZero (2 * (N + 2)) := ⟨by omega⟩
  rw [wilsonExpect4_eq_gibbsExpect]
  exact abs_gibbsExpect_le (continuous_wilsonAction4 β).measurable
    (by rw [wilsonAction4_eq_weighted]; exact bounded_wilsonWeightedAction4 _)
    (hFm.comp (measurable_pullbackConfig _)) (fun U => hM _)

lemma wilson4DInfExpect_timeShift {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72) (k : ℤ)
    {F : ConfigZ4 → ℝ} (hF : IsLocalObs4 F) :
    wilson4DInfExpect β hβ (fun U => F (timeShiftZ4 k U)) = wilson4DInfExpect β hβ F := by
  have hlim1 := (wilson4D_infinite_volume_exists hβ (isLocalObs4_timeShiftZ4 k hF)).1
  have hlim2 := (wilson4D_infinite_volume_exists hβ hF).1
  have heq : (fun N : ℕ => wilsonPeriodicBoxExpect N β (fun U => F (timeShiftZ4 k U))) =
      fun N : ℕ => wilsonPeriodicBoxExpect N β F := by
    funext N
    unfold wilsonPeriodicBoxExpect
    dsimp only
    have : NeZero (2 * N + 3) := ⟨by omega⟩
    have : NeZero (2 * (N + 2)) := ⟨by omega⟩
    have hpull : (fun U : Config4 (2 * N + 3) (2 * (N + 2)) =>
        F (timeShiftZ4 k (pullbackConfig (projPeriodic (2 * N + 3) (2 * (N + 2))) U))) =
        fun U => F (pullbackConfig (projPeriodic (2 * N + 3) (2 * (N + 2))) (timeShift4 k U)) := by
      funext U; rw [pullbackConfig_timeShift4]
    rw [hpull]
    exact wilsonExpect4_timeShift4 (2 * N + 3) (2 * (N + 2)) β k
      (fun U => F (pullbackConfig (projPeriodic (2 * N + 3) (2 * (N + 2))) U))
  rw [heq] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

lemma wilson4DInfExpect_thetaSite {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72)
    {F : ConfigZ4 → ℝ} (hF : IsLocalObs4 F) :
    wilson4DInfExpect β hβ (fun U => F (thetaSiteZ4 U)) = wilson4DInfExpect β hβ F := by
  have hlim1 := (wilson4D_infinite_volume_exists hβ (isLocalObs4_thetaSiteZ4 hF)).1
  have hlim2 := (wilson4D_infinite_volume_exists hβ hF).1
  have heq : (fun N : ℕ => wilsonPeriodicBoxExpect N β (fun U => F (thetaSiteZ4 U))) =
      fun N : ℕ => wilsonPeriodicBoxExpect N β F := by
    funext N
    unfold wilsonPeriodicBoxExpect
    have : NeZero (2 * N + 3) := ⟨by omega⟩
    have : NeZero (2 * (N + 2)) := ⟨by omega⟩
    have hM : 1 ≤ N + 2 := by omega
    have hpull : (fun U : Config4 (2 * N + 3) (2 * (N + 2)) =>
        F (thetaSiteZ4 (pullbackConfig (projPeriodic (2 * N + 3) (2 * (N + 2))) U))) =
        fun U => F (pullbackConfig (projPeriodic (2 * N + 3) (2 * (N + 2)))
          (thetaLinkSite hM U)) := by
      funext U; rw [pullbackConfig_thetaLinkSite hM]
    rw [hpull]
    let eqv := linkTimeReflectEquiv (L := 2 * N + 3) (T := 2 * (N + 2))
      (thetaSite hM) (thetaSite_involutive hM) (thetaSite_step hM)
    have hmp := measurePreserving_linkTimeReflect (L := 2 * N + 3) (T := 2 * (N + 2))
      (thetaSite hM) (thetaSite_involutive hM) (thetaSite_step hM)
    unfold wilsonExpect4
    congr 1
    have hcomp := hmp.integral_comp'
      (g := fun U => F (pullbackConfig (projPeriodic (2 * N + 3) (2 * (N + 2))) U) *
        wilsonWeight4 β U)
    rw [← hcomp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    have hact : wilsonAction4 β (thetaLinkSite hM U) = wilsonAction4 β U :=
      wilsonAction4_linkTimeReflect (thetaSite_involutive hM) (thetaSite_step hM) β U
    change F (pullbackConfig (projPeriodic (2 * N + 3) (2 * (N + 2))) (thetaLinkSite hM U)) *
        Real.exp (wilsonAction4 β U) =
      F (pullbackConfig (projPeriodic (2 * N + 3) (2 * (N + 2))) (thetaLinkSite hM U)) *
        Real.exp (wilsonAction4 β (thetaLinkSite hM U))
    rw [hact]
  rw [heq] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

lemma wilson4DInfExpect_site_rp {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72)
    {F : ConfigZ4 → ℝ} (hF : IsLocalObs4 F)
    (hF_pos : ∀ U V, (∀ e : LinkZ4, 0 ≤ e.1.2.2.2 → U e = V e) → F U = F V) :
    0 ≤ wilson4DInfExpect β hβ (fun U => F (thetaSiteZ4 U) * F U) := by
  have hprod : IsLocalObs4 (fun U => F (thetaSiteZ4 U) * F U) :=
    isLocalObs4_mul (isLocalObs4_thetaSiteZ4 hF) hF
  have hlim := (wilson4D_infinite_volume_exists hβ hprod).1
  rcases hF with ⟨R, MF, hFm, hFb, hFd⟩
  refine ge_of_tendsto hlim ?_
  rw [Filter.eventually_atTop]
  refine ⟨R, fun N hN => ?_⟩
  unfold wilsonPeriodicBoxExpect
  have : NeZero (2 * N + 3) := ⟨by omega⟩
  have : NeZero (2 * (N + 2)) := ⟨by omega⟩
  have hM : 1 ≤ N + 2 := by omega
  let π := projPeriodic (2 * N + 3) (2 * (N + 2))
  let Fbox : Config4 (2 * N + 3) (2 * (N + 2)) → ℝ := fun U => F (pullbackConfig π U)
  have hfun : (fun U => F (thetaSiteZ4 (pullbackConfig π U)) * F (pullbackConfig π U)) =
      fun U => Fbox U * Fbox (thetaLinkSite hM U) := by
    funext U
    dsimp only [Fbox]
    rw [pullbackConfig_thetaLinkSite hM, mul_comm]
  rw [hfun]
  refine wilson4D_site_reflection_positive (2 * N + 3) (N + 2) hM β
    (hFm.comp (measurable_pullbackConfig π)) ⟨MF, fun U => hFb _⟩ ?_
  intro U V hUV
  dsimp only [Fbox]
  let W : ConfigZ4 := fun e => if 0 ≤ e.1.2.2.2 then pullbackConfig π U e else pullbackConfig π V e
  have h1 : F (pullbackConfig π U) = F W :=
    hF_pos _ _ fun e he => by simp [W, he]
  have h2 : F W = F (pullbackConfig π V) := by
    refine hFd _ _ fun ⟨z, α⟩ hz => ?_
    dsimp only at hz
    by_cases ht : 0 ≤ z.2.2.2
    · simp only [W, ht, ↓reduceIte, pullbackConfig]
      refine hUV (π z, α) ?_
      have ht_le : z.2.2.2.natAbs ≤ R := ((siteZ4Norm_le_iff z R).mp hz).2.2.2
      have ht_val : (π z).2.2.2.val < N + 2 := by
        dsimp only [π, projPeriodic, intModFin]
        have hlt : z.2.2.2 < ((2 * (N + 2) : ℕ) : ℤ) := by omega
        rw [Int.emod_eq_of_lt ht hlt]
        omega
      dsimp only [isSiteNegLink]
      omega
    · simp only [W, ht, ↓reduceIte]
  exact h1.trans h2

lemma wilson4DInfExpect_link_rp {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72)
    {F : ConfigZ4 → ℝ} (hF : IsLocalObs4 F)
    (hF_pos : ∀ U V, (∀ e : LinkZ4, 0 ≤ e.1.2.2.2 → U e = V e) → F U = F V)
    (hF_ginv : ∀ g U, F (gaugeTransformZ4 g U) = F U) :
    0 ≤ wilson4DInfExpect β hβ (fun U => F (thetaLinkZ4 U) * F U) := by
  have hprod : IsLocalObs4 (fun U => F (thetaLinkZ4 U) * F U) :=
    isLocalObs4_mul (isLocalObs4_thetaLinkZ4 hF) hF
  have hlim := (wilson4D_infinite_volume_exists hβ hprod).2
  rcases hF with ⟨R, MF, hFm, hFb, hFd⟩
  refine ge_of_tendsto hlim ?_
  rw [Filter.eventually_atTop]
  refine ⟨R, fun N hN => ?_⟩
  unfold wilsonOpenBoxExpect
  have : NeZero (2 * N + 3) := ⟨by omega⟩
  have : NeZero (2 * (N + 2)) := ⟨by omega⟩
  have hM : 1 ≤ N + 2 := by omega
  let π := projShifted (2 * N + 3) (N + 2)
  let Fbox : Config4 (2 * N + 3) (2 * (N + 2)) → ℝ := fun U => F (pullbackConfig π U)
  have hfun : (fun U => F (thetaLinkZ4 (pullbackConfig π U)) * F (pullbackConfig π U)) =
      fun U => Fbox U * Fbox (thetaLinkPlane hM U) := by
    funext U
    dsimp only [Fbox]
    rw [pullbackConfig_thetaLinkPlane hM, mul_comm]
  rw [hfun]
  refine wilson4D_link_reflection_positive (2 * N + 3) (N + 2) hM hβ.1.le
    (hFm.comp (measurable_pullbackConfig π)) ⟨MF, fun U => hFb _⟩ ?_ ?_
  · intro U V hUV
    dsimp only [Fbox]
    let W : ConfigZ4 := fun e => if 0 ≤ e.1.2.2.2 then pullbackConfig π U e else pullbackConfig π V e
    have h1 : F (pullbackConfig π U) = F W :=
      hF_pos _ _ fun e he => by simp [W, he]
    have h2 : F W = F (pullbackConfig π V) := by
      refine hFd _ _ fun ⟨z, α⟩ hz => ?_
      dsimp only at hz
      by_cases ht : 0 ≤ z.2.2.2
      · simp only [W, ht, ↓reduceIte, pullbackConfig]
        refine hUV (π z, α) ?_
        have ht_le : z.2.2.2.natAbs ≤ R := ((siteZ4Norm_le_iff z R).mp hz).2.2.2
        have ht_val : N + 2 ≤ (π z).2.2.2.val ∧ (π z).2.2.2.val < 2 * (N + 2) - 1 := by
          dsimp only [π, projShifted, intModFin]
          have hnn : 0 ≤ z.2.2.2 + ((N + 2 : ℕ) : ℤ) := by omega
          have hlt : z.2.2.2 + ((N + 2 : ℕ) : ℤ) < ((2 * (N + 2) : ℕ) : ℤ) := by omega
          rw [Int.emod_eq_of_lt hnn hlt]
          omega
        by_cases hα : α.val < 3
        · exact Or.inl ⟨hα, ht_val.1⟩
        · exact Or.inr ⟨hα, ht_val.1, ht_val.2⟩
      · simp only [W, ht, ↓reduceIte]
    exact h1.trans h2
  · intro g U
    dsimp only [Fbox]
    rw [pullbackConfig_gaugeTransform4 (stepSite4_projShifted (2 * N + 3) (N + 2)), hF_ginv]

lemma wilson4DInfExpect_time_cov_decay {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72)
    {F G : ConfigZ4 → ℝ} (hF : IsLocalObs4 F) (hG : IsLocalObs4 G)
    (hF_pos : ∀ U V, (∀ e : LinkZ4, 0 ≤ e.1.2.2.2 → U e = V e) → F U = F V)
    (hG_pos : ∀ U V, (∀ e : LinkZ4, 0 ≤ e.1.2.2.2 → U e = V e) → G U = G V) :
    ∃ C : ℝ, ∀ k : ℕ,
      |wilson4DInfExpect β hβ (fun U => F (thetaSiteZ4 U) * G (timeShiftZ4 (k : ℤ) U)) -
          wilson4DInfExpect β hβ F * wilson4DInfExpect β hβ G| ≤
        C * Real.exp (-(-Real.log (72 * β)) * (k : ℝ)) := by
  rcases hF with ⟨RF, MF, hFm, hFb, hFd⟩
  rcases hG with ⟨RG, MG, hGm, hGb, hGd⟩
  have hFloc : IsLocalObs4 F := ⟨RF, MF, hFm, hFb, hFd⟩
  have hGloc : IsLocalObs4 G := ⟨RG, MG, hGm, hGb, hGd⟩
  let lam : ℝ := -Real.log (72 * β)
  have hlam_pos : 0 < lam := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  refine ⟨(2 * max MF 0 * (Fintype.card (CubeLink (RF + 1)) : ℝ)) * (2 * max MG 0), fun k => ?_⟩
  let Fth : ConfigZ4 → ℝ := fun U => F (thetaSiteZ4 U)
  let Gsh : ConfigZ4 → ℝ := fun U => G (timeShiftZ4 (k : ℤ) U)
  have hFth_loc : IsLocalObs4 Fth := isLocalObs4_thetaSiteZ4 hFloc
  have hGsh_loc : IsLocalObs4 Gsh := isLocalObs4_timeShiftZ4 (k : ℤ) hGloc
  have hlim_prod := (wilson4D_infinite_volume_exists hβ (isLocalObs4_mul hFth_loc hGsh_loc)).1
  have hlim_Fth := (wilson4D_infinite_volume_exists hβ hFth_loc).1
  have hlim_Gsh := (wilson4D_infinite_volume_exists hβ hGsh_loc).1
  rw [wilson4DInfExpect_thetaSite hβ hFloc] at hlim_Fth
  rw [wilson4DInfExpect_timeShift hβ (k : ℤ) hGloc] at hlim_Gsh
  have hlim_cov :
      Tendsto (fun N : ℕ =>
          |wilsonPeriodicBoxExpect N β (fun U => Fth U * Gsh U) -
            wilsonPeriodicBoxExpect N β Fth * wilsonPeriodicBoxExpect N β Gsh|)
        atTop
        (nhds |wilson4DInfExpect β hβ (fun U => Fth U * Gsh U) -
          wilson4DInfExpect β hβ F * wilson4DInfExpect β hβ G|) :=
    (hlim_prod.sub (hlim_Fth.mul hlim_Gsh)).abs
  refine le_of_tendsto hlim_cov ?_
  rw [Filter.eventually_atTop]
  refine ⟨RF + RG + k + 2, fun N hN => ?_⟩
  have : NeZero (2 * N + 3) := ⟨by omega⟩
  have : NeZero (2 * (N + 2)) := ⟨by omega⟩
  let L := 2 * N + 3
  let T := 2 * (N + 2)
  let π := projPeriodic L T
  let Fbox : Config4 L T → ℝ := fun U => Fth (pullbackConfig π U)
  let Gbox : Config4 L T → ℝ := fun U => Gsh (pullbackConfig π U)
  change |wilsonCov4 L T β Fbox Gbox| ≤ _
  let A : Finset (Link4 L T) :=
    (Finset.univ.filter fun c : CubeLink (RF + 1) => (cubeToZ4 (RF + 1) c.1).2.2.2 ≤ 0).image
      fun c => (π (cubeToZ4 (RF + 1) c.1), c.2)
  let B : Finset (Link4 L T) :=
    (Finset.univ.filter fun c : CubeLink RG => 0 ≤ (cubeToZ4 RG c.1).2.2.2).image
      fun c =>
        let z := cubeToZ4 RG c.1
        (π (z.1, z.2.1, z.2.2.1, z.2.2.2 + (k : ℤ)), c.2)
  have hA : A.Nonempty := by
    let z0 : SiteZ4 := (0, 0, 0, 0)
    have hz0 : siteZ4Norm z0 ≤ RF + 1 := by simp [siteZ4Norm, z0]
    let c0 : CubeLink (RF + 1) := (z4ToCube (RF + 1) z0 hz0, 0)
    refine ⟨(π (cubeToZ4 (RF + 1) c0.1), c0.2), Finset.mem_image.mpr ⟨c0, ?_, rfl⟩⟩
    simp [c0, cubeToZ4_z4ToCube (RF + 1) z0 hz0, z0]
  have hB : B.Nonempty := by
    let z0 : SiteZ4 := (0, 0, 0, 0)
    have hz0 : siteZ4Norm z0 ≤ RG := by simp [siteZ4Norm, z0]
    let c0 : CubeLink RG := (z4ToCube RG z0 hz0, 0)
    refine ⟨(π (0, 0, 0, (0 : ℤ) + (k : ℤ)), (0 : Fin 4)), Finset.mem_image.mpr ⟨c0, ?_, ?_⟩⟩
    · simp [c0, cubeToZ4_z4ToCube RG z0 hz0, z0]
    · simp [c0, cubeToZ4_z4ToCube RG z0 hz0, z0]
  have hFbox_dep : ∀ U V : Config4 L T, (∀ e ∈ A, U e = V e) → Fbox U = Fbox V := by
    intro U V hUV
    dsimp only [Fbox, Fth]
    let W : ConfigZ4 := fun e =>
      if 0 ≤ e.1.2.2.2 then thetaSiteZ4 (pullbackConfig π U) e
      else thetaSiteZ4 (pullbackConfig π V) e
    have h1 : F (thetaSiteZ4 (pullbackConfig π U)) = F W :=
      hF_pos _ _ fun e he => by simp [W, he]
    have h2 : F W = F (thetaSiteZ4 (pullbackConfig π V)) := by
      refine hFd _ _ fun ⟨⟨x0, x1, x2, t⟩, μ⟩ hz => ?_
      have ⟨h0, h1', h2', h3⟩ := (siteZ4Norm_le_iff (x0, x1, x2, t) RF).mp hz
      dsimp only at h0 h1' h2' h3
      by_cases ht : 0 ≤ t
      · simp only [W, ht, ↓reduceIte, thetaSiteZ4, pullbackConfig]
        by_cases hμ : μ.val < 3
        · simp only [hμ, ↓reduceIte]
          let z' : SiteZ4 := (x0, x1, x2, -t)
          have hz' : siteZ4Norm z' ≤ RF + 1 := by
            rw [siteZ4Norm_le_iff]; dsimp only [z']; exact ⟨by omega, by omega, by omega, by omega⟩
          let c' : CubeLink (RF + 1) := (z4ToCube (RF + 1) z' hz', μ)
          have hc'_mem : (π z', μ) ∈ A := by
            refine Finset.mem_image.mpr ⟨c', ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, c',
                cubeToZ4_z4ToCube (RF + 1) z' hz', z']
              omega
            · simp [c', cubeToZ4_z4ToCube (RF + 1) z' hz']
          exact hUV (π z', μ) hc'_mem
        · simp only [hμ, ↓reduceIte]
          congr 1
          let z' : SiteZ4 := (x0, x1, x2, -(t + 1))
          have hz' : siteZ4Norm z' ≤ RF + 1 := by
            rw [siteZ4Norm_le_iff]; dsimp only [z']; exact ⟨by omega, by omega, by omega, by omega⟩
          let c' : CubeLink (RF + 1) := (z4ToCube (RF + 1) z' hz', 3)
          have hc'_mem : (π z', 3) ∈ A := by
            refine Finset.mem_image.mpr ⟨c', ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, c',
                cubeToZ4_z4ToCube (RF + 1) z' hz', z']
              omega
            · simp [c', cubeToZ4_z4ToCube (RF + 1) z' hz']
          exact hUV (π z', 3) hc'_mem
      · simp only [W, ht, ↓reduceIte]
    exact h1.trans h2
  have hGbox_dep : ∀ U V : Config4 L T, (∀ e ∈ B, U e = V e) → Gbox U = Gbox V := by
    intro U V hUV
    dsimp only [Gbox, Gsh]
    let W : ConfigZ4 := fun e =>
      if 0 ≤ e.1.2.2.2 then timeShiftZ4 (k : ℤ) (pullbackConfig π U) e
      else timeShiftZ4 (k : ℤ) (pullbackConfig π V) e
    have h1 : G (timeShiftZ4 (k : ℤ) (pullbackConfig π U)) = G W :=
      hG_pos _ _ fun e he => by simp [W, he]
    have h2 : G W = G (timeShiftZ4 (k : ℤ) (pullbackConfig π V)) := by
      refine hGd _ _ fun ⟨⟨x0, x1, x2, t⟩, μ⟩ hz => ?_
      dsimp only at hz
      by_cases ht : 0 ≤ t
      · simp only [W, ht, ↓reduceIte, timeShiftZ4, pullbackConfig]
        let c' : CubeLink RG := (z4ToCube RG (x0, x1, x2, t) hz, μ)
        have hc'_mem : (π (x0, x1, x2, t + (k : ℤ)), μ) ∈ B := by
          refine Finset.mem_image.mpr ⟨c', ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, c',
              cubeToZ4_z4ToCube RG (x0, x1, x2, t) hz]
            exact ht
          · simp [c', cubeToZ4_z4ToCube RG (x0, x1, x2, t) hz]
        exact hUV _ hc'_mem
      · simp only [W, ht, ↓reduceIte]
    exact h1.trans h2
  have hFbox_bd : ∀ U : Config4 L T, |Fbox U| ≤ max MF 0 := fun U =>
    (hFb _).trans (le_max_left _ _)
  have hGbox_bd : ∀ U : Config4 L T, |Gbox U| ≤ max MG 0 := fun U =>
    (hGb _).trans (le_max_left _ _)
  have hFbox_lip := IsLinkLip.of_support_bound A (le_max_right MF 0) hFbox_bd hFbox_dep
  have hoscG : ∀ U V : Config4 L T, |Gbox U - Gbox V| ≤ 2 * max MG 0 := fun U V => by
    calc
      |Gbox U - Gbox V| ≤ |Gbox U| + |Gbox V| := abs_sub _ _
      _ ≤ max MG 0 + max MG 0 := add_le_add (hGbox_bd U) (hGbox_bd V)
      _ = 2 * max MG 0 := by ring
  have hdec := wilson4D_strong_coupling_decay L T hβ.1 hβ.2 A B hA hB
    (hFm.comp (measurable_thetaSiteZ4.comp (measurable_pullbackConfig π))) ⟨max MF 0, hFbox_bd⟩
    hFbox_lip (fun e he => by simp [he])
    (hGm.comp ((measurable_timeShiftZ4 (k : ℤ)).comp (measurable_pullbackConfig π)))
    ⟨max MG 0, hGbox_bd⟩ hGbox_dep hoscG
  have hdist : k ≤ linkFinsetDist4 A B hA hB := by
    refine Finset.le_inf' hB _ fun b hb => ?_
    refine Finset.le_inf' hA _ fun a ha => ?_
    rcases Finset.mem_image.mp ha with ⟨ca, hca, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨cb, hcb, rfl⟩
    have hta_le : (cubeToZ4 (RF + 1) ca.1).2.2.2 ≤ 0 := (Finset.mem_filter.mp hca).2
    have hta_abs : (cubeToZ4 (RF + 1) ca.1).2.2.2.natAbs ≤ RF + 1 :=
      ((siteZ4Norm_le_iff _ _).mp (siteZ4Norm_cubeToZ4_le (RF + 1) ca.1)).2.2.2
    have htb_ge : 0 ≤ (cubeToZ4 RG cb.1).2.2.2 := (Finset.mem_filter.mp hcb).2
    have htb_abs : (cubeToZ4 RG cb.1).2.2.2.natAbs ≤ RG :=
      ((siteZ4Norm_le_iff _ _).mp (siteZ4Norm_cubeToZ4_le RG cb.1)).2.2.2
    have htd : k ≤ torusDist (intModFin T (cubeToZ4 (RF + 1) ca.1).2.2.2)
        (intModFin T ((cubeToZ4 RG cb.1).2.2.2 + (k : ℤ))) := by
      let t1 : ℤ := (cubeToZ4 (RF + 1) ca.1).2.2.2
      let t2 : ℤ := (cubeToZ4 RG cb.1).2.2.2 + (k : ℤ)
      have ht2_val : (intModFin T t2).val = t2.toNat := by
        dsimp only [intModFin, T, t2]
        rw [Int.emod_eq_of_lt (by omega) (by omega)]
      by_cases ht1_zero : t1 = 0
      · have ht1_val : (intModFin T t1).val = 0 := by simp [intModFin, ht1_zero]
        unfold torusDist
        rw [ht1_val, ht2_val]
        dsimp only [T, t2]
        split_ifs <;> omega
      · have ht1_neg : t1 < 0 := lt_of_le_of_ne hta_le ht1_zero
        have ht1_val : (intModFin T t1).val = (t1 + (T : ℤ)).toNat := by
          dsimp only [intModFin]
          have hmod : t1 % (T : ℤ) = t1 + (T : ℤ) := by
            have h1 : t1 = (T : ℤ) * (-1) + (t1 + (T : ℤ)) := by ring
            conv_lhs => rw [h1]
            rw [Int.mul_add_emod_self_left,
              Int.emod_eq_of_lt (by dsimp only [T, t1]; omega) (by dsimp only [T, t1]; omega)]
          rw [hmod]
        unfold torusDist
        rw [ht1_val, ht2_val]
        dsimp only [T, t1, t2]
        split_ifs <;> omega
    exact htd.trans (by
      simpa [linkDist4, π, projPeriodic] using
        torusDist_time_le_siteDist4 (L := L) (T := T)
          (π (cubeToZ4 (RF + 1) ca.1))
          (π ((cubeToZ4 RG cb.1).1, (cubeToZ4 RG cb.1).2.1, (cubeToZ4 RG cb.1).2.2.1,
            (cubeToZ4 RG cb.1).2.2.2 + (k : ℤ))))
  have hsumA : ∑ e ∈ A, (if e ∈ A then 2 * max MF 0 else 0) ≤
      2 * max MF 0 * (Fintype.card (CubeLink (RF + 1)) : ℝ) := by
    have hcard : A.card ≤ Fintype.card (CubeLink (RF + 1)) := by
      calc
        A.card ≤ (Finset.univ.filter fun c : CubeLink (RF + 1) =>
            (cubeToZ4 (RF + 1) c.1).2.2.2 ≤ 0).card := Finset.card_image_le
        _ ≤ (Finset.univ : Finset (CubeLink (RF + 1))).card := Finset.card_filter_le _ _
        _ = Fintype.card (CubeLink (RF + 1)) := Finset.card_univ
    calc
      ∑ e ∈ A, (if e ∈ A then 2 * max MF 0 else 0) = (A.card : ℝ) * (2 * max MF 0) := by
        rw [Finset.sum_congr rfl (g := fun _ => 2 * max MF 0) fun e he => by simp [he],
          Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card (CubeLink (RF + 1)) : ℝ) * (2 * max MF 0) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 2 * max MF 0 * (Fintype.card (CubeLink (RF + 1)) : ℝ) := mul_comm _ _
  have hexp_le : Real.exp (-lam * (linkFinsetDist4 A B hA hB : ℝ)) ≤
      Real.exp (-lam * (k : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hk : (k : ℝ) ≤ (linkFinsetDist4 A B hA hB : ℝ) := by exact_mod_cast hdist
    nlinarith
  calc
    |wilsonCov4 L T β Fbox Gbox|
        ≤ (∑ e ∈ A, if e ∈ A then 2 * max MF 0 else 0) * (2 * max MG 0) *
            Real.exp (-lam * (linkFinsetDist4 A B hA hB : ℝ)) := hdec
    _ ≤ (2 * max MF 0 * (Fintype.card (CubeLink (RF + 1)) : ℝ)) * (2 * max MG 0) *
          Real.exp (-lam * (k : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hsumA (by positivity)) hexp_le
          (Real.exp_pos _).le (by positivity)

lemma psd_iter_pow2_bound {a : ℕ → ℝ} (ha_nn : ∀ k, 0 ≤ a k)
    (hcs : ∀ m, (a m) ^ 2 ≤ a 0 * a (2 * m)) (n : ℕ) :
    (a 1) ^ (2 ^ n) ≤ (a 0) ^ (2 ^ n - 1) * a (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow_ge : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hsq : ((a 1) ^ (2 ^ n)) ^ 2 ≤ ((a 0) ^ (2 ^ n - 1) * a (2 ^ n)) ^ 2 :=
      pow_le_pow_left₀ (pow_nonneg (ha_nn 1) _) ih 2
    have h2 : (a (2 ^ n)) ^ 2 ≤ a 0 * a (2 * 2 ^ n) := hcs (2 ^ n)
    have hexp1 : 2 ^ (n + 1) = 2 ^ n * 2 := by ring
    have hexp2 : 2 * (2 ^ n - 1) + 1 = 2 ^ (n + 1) - 1 := by omega
    have h2n1 : 2 * 2 ^ n = 2 ^ (n + 1) := by ring
    calc
      (a 1) ^ (2 ^ (n + 1)) = ((a 1) ^ (2 ^ n)) ^ 2 := by rw [hexp1, pow_mul]
      _ ≤ ((a 0) ^ (2 ^ n - 1) * a (2 ^ n)) ^ 2 := hsq
      _ = (a 0) ^ (2 * (2 ^ n - 1)) * (a (2 ^ n)) ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm (2 ^ n - 1) 2]
      _ ≤ (a 0) ^ (2 * (2 ^ n - 1)) * (a 0 * a (2 * 2 ^ n)) :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg (ha_nn 0) _)
      _ = (a 0) ^ (2 * (2 ^ n - 1) + 1) * a (2 ^ (n + 1)) := by
            rw [h2n1, pow_succ]; ring
      _ = (a 0) ^ (2 ^ (n + 1) - 1) * a (2 ^ (n + 1)) := by rw [hexp2]

lemma psd_one_le_exp_of_exp_decay {a : ℕ → ℝ} {C Δ : ℝ}
    (ha_nn : ∀ k, 0 ≤ a k)
    (hcs : ∀ m, (a m) ^ 2 ≤ a 0 * a (2 * m))
    (hdec : ∀ k, a k ≤ C * Real.exp (-Δ * (k : ℝ))) :
    a 1 ≤ Real.exp (-Δ) * a 0 := by
  by_cases ha0 : a 0 = 0
  · have h1 := hcs 1
    rw [ha0, zero_mul] at h1
    have hsq0 : (a 1) ^ 2 = 0 := le_antisymm h1 (sq_nonneg _)
    have ha1 : a 1 = 0 := sq_eq_zero_iff.mp hsq0
    rw [ha1, ha0, mul_zero]
  · have ha0_pos : 0 < a 0 := lt_of_le_of_ne (ha_nn 0) (Ne.symm ha0)
    by_contra hlt
    push Not at hlt
    let denom : ℝ := Real.exp (-Δ) * a 0
    have hdenom_pos : 0 < denom := mul_pos (Real.exp_pos _) ha0_pos
    let r : ℝ := a 1 / denom
    have hr1 : 1 < r := (one_lt_div hdenom_pos).mpr hlt
    let δ : ℝ := r - 1
    have hδ_pos : 0 < δ := sub_pos.mpr hr1
    have hr_bound : ∀ n : ℕ, r ^ (2 ^ n) ≤ C / a 0 := by
      intro n
      have hpow := psd_iter_pow2_bound ha_nn hcs n
      have hdec_n := hdec (2 ^ n)
      have hexp_pow : Real.exp (-Δ * ((2 ^ n : ℕ) : ℝ)) = (Real.exp (-Δ)) ^ (2 ^ n) := by
        rw [mul_comm, Real.exp_natCast_mul]
      rw [hexp_pow] at hdec_n
      have ha0_pow : (a 0) ^ (2 ^ n) = (a 0) ^ (2 ^ n - 1) * a 0 := by
        rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow]
      have hdenom_pow : denom ^ (2 ^ n) = (Real.exp (-Δ)) ^ (2 ^ n) * (a 0) ^ (2 ^ n) :=
        mul_pow _ _ _
      have hnum_le : (a 1) ^ (2 ^ n) ≤
          (a 0) ^ (2 ^ n - 1) * (C * (Real.exp (-Δ)) ^ (2 ^ n)) :=
        hpow.trans (mul_le_mul_of_nonneg_left hdec_n (pow_nonneg ha0_pos.le _))
      dsimp only [r]
      rw [div_pow, hdenom_pow]
      have hpos1 : 0 < (Real.exp (-Δ)) ^ (2 ^ n) := pow_pos (Real.exp_pos _) _
      have hpos2 : 0 < (a 0) ^ (2 ^ n - 1) := pow_pos ha0_pos _
      calc
        (a 1) ^ (2 ^ n) / ((Real.exp (-Δ)) ^ (2 ^ n) * (a 0) ^ (2 ^ n))
            ≤ ((a 0) ^ (2 ^ n - 1) * (C * (Real.exp (-Δ)) ^ (2 ^ n))) /
                ((Real.exp (-Δ)) ^ (2 ^ n) * (a 0) ^ (2 ^ n)) :=
              div_le_div_of_nonneg_right hnum_le (mul_pos hpos1 (pow_pos ha0_pos _)).le
        _ = C / a 0 := by
              rw [ha0_pow]
              field_simp [ne_of_gt hpos1, ne_of_gt hpos2, ne_of_gt ha0_pos]
    obtain ⟨n, hn⟩ := exists_nat_gt ((C / a 0) / δ)
    have hbern : 1 + (n : ℝ) * δ ≤ r ^ n := by
      have h := one_add_mul_le_pow (a := δ) (by linarith) n
      have h1δ : 1 + δ = r := by dsimp only [δ]; ring
      rwa [h1δ] at h
    have hmono : r ^ n ≤ r ^ (2 ^ n) :=
      pow_le_pow_right₀ hr1.le (Nat.le_of_lt Nat.lt_two_pow_self)
    have hgt : C / a 0 < (n : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hn
    have hle := (hbern.trans hmono).trans (hr_bound n)
    linarith

theorem hasTransferGap_of_connected_exp_decay_const (S : DiscreteOSSystem) {Δ : ℝ} (hΔ : 0 < Δ)
    (hdec : ∀ F : S.Obs, ∃ C : ℝ, ∀ k : ℕ,
      |OSConnectedTwoPoint S F F k| ≤ C * Real.exp (-Δ * (k : ℝ))) :
    HasTransferGap (osTransfer S) (osVac S) Δ := by
  have hshift_symm_iter : ∀ (m n : ℕ) (F G : S.Obs),
      S.osForm (S.shift^[m] F) (S.shift^[n] G) = S.osForm F (S.shift^[m + n] G) := by
    intro m
    induction m with
    | zero => intro n F G; simp
    | succ m ih =>
      intro n F G
      rw [Function.iterate_succ_apply', S.shift_symm]
      have h1 : S.shift (S.shift^[n] G) = S.shift^[n + 1] G := (Function.iterate_succ_apply' _ _ _).symm
      rw [h1, ih (n + 1) F G]
      have h2 : m + (n + 1) = m + 1 + n := by omega
      rw [h2]
  have hshift_vac_iter : ∀ k : ℕ, S.shift^[k] S.vac = S.vac := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, S.shift_vac]
  have hshift_sub_iter : ∀ (k : ℕ) (F G : S.Obs),
      S.shift^[k] (F - G) = S.shift^[k] F - S.shift^[k] G := by
    intro k
    induction k with
    | zero => intro F G; rfl
    | succ k ih =>
      intro F G
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih, map_sub]
  have hshift_smul_iter : ∀ (k : ℕ) (c : ℝ) (F : S.Obs),
      S.shift^[k] (c • F) = c • S.shift^[k] F := by
    intro k
    induction k with
    | zero => intro c F; rfl
    | succ k ih =>
      intro c F
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]
  refine ⟨hΔ, osVac_norm S, osTransfer_vac S, osTransfer_symm S,
    osTransfer_nonneg S, osTransfer_le_one S, ?_⟩
  let P : OSHilbert S → OSHilbert S := fun x => x - inner ℝ x (osVac S) • osVac S
  have hP_cont : Continuous P := by fun_prop
  have hall : ∀ x : OSHilbert S,
      inner ℝ (P x) (osTransfer S (P x)) ≤ Real.exp (-Δ) * ‖P x‖ ^ 2 := by
    intro x
    refine UniformSpace.Completion.induction_on x
      (isClosed_le
        (Continuous.inner hP_cont ((osTransfer S).continuous.comp hP_cont))
        (continuous_const.mul ((continuous_norm.comp hP_cont).pow 2)))
      fun u => ?_
    obtain ⟨F, rfl⟩ := osQuot_surjective S u
    change inner ℝ (P (osEmbed S F)) (osTransfer S (P (osEmbed S F))) ≤
      Real.exp (-Δ) * ‖P (osEmbed S F)‖ ^ 2
    let F₀ : S.Obs := osCenter S F
    have hPF : P (osEmbed S F) = osEmbed S F₀ := by
      dsimp only [P, F₀]
      rw [osVac, osEmbed_inner, osCenter, map_sub, map_smul]
    rw [hPF, osTransfer_embed, osEmbed_inner, osEmbed_norm_sq]
    let a : ℕ → ℝ := fun k => S.osForm F₀ (S.shift^[k] F₀)
    have ha_eq : ∀ k : ℕ, a k = OSConnectedTwoPoint S F F k := by
      intro k
      dsimp only [a, F₀, osCenter, OSConnectedTwoPoint]
      rw [hshift_sub_iter, hshift_smul_iter, hshift_vac_iter,
        psdBilin_sub_left S.osForm S.osForm_add_left S.osForm_smul_left,
        psdBilin_sub_right S.osForm S.osForm_add_left S.osForm_smul_left S.osForm_symm,
        psdBilin_sub_right S.osForm S.osForm_add_left S.osForm_smul_left S.osForm_symm,
        S.osForm_smul_left, S.osForm_smul_left,
        psdBilin_smul_right S.osForm S.osForm_smul_left S.osForm_symm,
        psdBilin_smul_right S.osForm S.osForm_smul_left S.osForm_symm,
        S.osForm_vac]
      have hv2 : S.osForm S.vac F = S.osForm F S.vac := S.osForm_symm S.vac F
      have hv3 : S.osForm S.vac (S.shift^[k] F) = S.osForm F S.vac := by
        have h0 : S.osForm (S.shift^[k] F) S.vac = S.osForm F (S.shift^[k] S.vac) := by
          simpa using hshift_symm_iter k 0 F S.vac
        rw [S.osForm_symm, h0, hshift_vac_iter k]
      rw [hv3, hv2]
      ring
    have ha_nn : ∀ k : ℕ, 0 ≤ a k := by
      intro k
      rcases Nat.even_or_odd k with ⟨q, hq⟩ | ⟨q, hq⟩
      · subst hq
        change 0 ≤ S.osForm F₀ (S.shift^[q + q] F₀)
        rw [← hshift_symm_iter q q F₀ F₀]
        exact S.osForm_nonneg _
      · subst hq
        change 0 ≤ S.osForm F₀ (S.shift^[2 * q + 1] F₀)
        have h2q : 2 * q + 1 = q + (q + 1) := by omega
        rw [h2q, ← hshift_symm_iter q (q + 1) F₀ F₀, Function.iterate_succ_apply']
        exact S.shift_nonneg _
    have hcs : ∀ m : ℕ, (a m) ^ 2 ≤ a 0 * a (2 * m) := by
      intro m
      dsimp only [a]
      rw [Function.iterate_zero_apply]
      have h := psdBilin_cauchy_schwarz S.osForm S.osForm_add_left S.osForm_smul_left
        S.osForm_symm S.osForm_nonneg F₀ (S.shift^[m] F₀)
      rw [hshift_symm_iter m m F₀ F₀, ← two_mul] at h
      exact h
    obtain ⟨C, hC⟩ := hdec F
    have hle := psd_one_le_exp_of_exp_decay ha_nn hcs fun k => by
      rw [ha_eq k]
      exact (le_abs_self _).trans (hC k)
    simpa only [a, Function.iterate_one, Function.iterate_zero_apply] using hle
  intro ψ hψ
  have hPψ : P ψ = ψ := by dsimp only [P]; rw [hψ, zero_smul, sub_zero]
  simpa only [hPψ] using hall ψ

def posLocalGaugeSubmodule4 : Submodule ℝ (ConfigZ4 → ℝ) where
  carrier := { F : ConfigZ4 → ℝ |
    IsLocalObs4 F ∧
    (∀ U V, (∀ e : LinkZ4, 0 ≤ e.1.2.2.2 → U e = V e) → F U = F V) ∧
    (∀ g U, F (gaugeTransformZ4 g U) = F U) }
  zero_mem' := ⟨isLocalObs4_const 0, fun _ _ _ => rfl, fun _ _ => rfl⟩
  add_mem' := by
    rintro F G ⟨hFl, hFp, hFg⟩ ⟨hGl, hGp, hGg⟩
    refine ⟨isLocalObs4_add hFl hGl, fun U V hUV => ?_, fun g U => ?_⟩
    · change F U + G U = F V + G V
      rw [hFp U V hUV, hGp U V hUV]
    · change F (gaugeTransformZ4 g U) + G (gaugeTransformZ4 g U) = F U + G U
      rw [hFg g U, hGg g U]
  smul_mem' := by
    rintro c F ⟨hFl, hFp, hFg⟩
    refine ⟨isLocalObs4_const_mul c hFl, fun U V hUV => ?_, fun g U => ?_⟩
    · change c * F U = c * F V
      rw [hFp U V hUV]
    · change c * F (gaugeTransformZ4 g U) = c * F U
      rw [hFg g U]

abbrev PosLocalGaugeObs4 : Type := posLocalGaugeSubmodule4

def posLocalGaugeVac4 : PosLocalGaugeObs4 :=
  ⟨fun _ => 1, isLocalObs4_const 1, fun _ _ _ => rfl, fun _ _ => rfl⟩

def posLocalGaugeShift4 : PosLocalGaugeObs4 →ₗ[ℝ] PosLocalGaugeObs4 where
  toFun F :=
    ⟨fun U => F.1 (timeShiftZ4 1 U),
      isLocalObs4_timeShiftZ4 1 F.2.1,
      fun U V hUV => F.2.2.1 _ _ fun ⟨⟨x0, x1, x2, t⟩, μ⟩ ht => by
        dsimp only at ht
        exact hUV ((x0, x1, x2, t + 1), μ) (by dsimp only; omega),
      fun g U => by
        dsimp only
        rw [timeShiftZ4_gaugeTransformZ4, F.2.2.2]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma posLocalGaugeShift4_iterate (k : ℕ) (F : PosLocalGaugeObs4) :
    (posLocalGaugeShift4^[k] F).1 = fun U => F.1 (timeShiftZ4 (k : ℤ) U) := by
  induction k generalizing F with
  | zero =>
    funext U
    simp [timeShiftZ4_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    funext U
    dsimp only [posLocalGaugeShift4, LinearMap.coe_mk, AddHom.coe_mk]
    have h1 : (1 : ℤ) + (k : ℤ) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [timeShiftZ4_add, h1]

def wilson4DInfiniteOS (β : ℝ) (hβ : 0 < β ∧ β < 1 / 72) : DiscreteOSSystem where
  Obs := PosLocalGaugeObs4
  vac := posLocalGaugeVac4
  osForm F G := wilson4DInfExpect β hβ (fun U => F.1 (thetaSiteZ4 U) * G.1 U)
  osForm_add_left F G H := by
    have hfun : (fun U => (F + G).1 (thetaSiteZ4 U) * H.1 U) =
        fun U => F.1 (thetaSiteZ4 U) * H.1 U + G.1 (thetaSiteZ4 U) * H.1 U := by
      funext U; change (F.1 (thetaSiteZ4 U) + G.1 (thetaSiteZ4 U)) * H.1 U = _; ring
    rw [hfun]
    exact wilson4DInfExpect_add hβ
      (isLocalObs4_mul (isLocalObs4_thetaSiteZ4 F.2.1) H.2.1)
      (isLocalObs4_mul (isLocalObs4_thetaSiteZ4 G.2.1) H.2.1)
  osForm_smul_left c F G := by
    have hfun : (fun U => (c • F).1 (thetaSiteZ4 U) * G.1 U) =
        fun U => c * (F.1 (thetaSiteZ4 U) * G.1 U) := by
      funext U; change (c * F.1 (thetaSiteZ4 U)) * G.1 U = _; ring
    rw [hfun]
    exact wilson4DInfExpect_const_mul hβ c
      (isLocalObs4_mul (isLocalObs4_thetaSiteZ4 F.2.1) G.2.1)
  osForm_symm F G := by
    have h1 := wilson4DInfExpect_thetaSite hβ
      (isLocalObs4_mul (isLocalObs4_thetaSiteZ4 F.2.1) G.2.1)
    have hfun : (fun U => F.1 (thetaSiteZ4 (thetaSiteZ4 U)) * G.1 (thetaSiteZ4 U)) =
        fun U => G.1 (thetaSiteZ4 U) * F.1 U := by
      funext U; rw [thetaSiteZ4_involutive, mul_comm]
    rw [hfun] at h1
    exact h1.symm
  osForm_nonneg F := wilson4DInfExpect_site_rp hβ F.2.1 F.2.2.1
  osForm_vac := by
    have hfun : (fun U => posLocalGaugeVac4.1 (thetaSiteZ4 U) * posLocalGaugeVac4.1 U) =
        fun _ => (1 : ℝ) := by funext U; simp [posLocalGaugeVac4]
    rw [hfun]
    exact wilson4DInfExpect_const hβ 1
  shift := posLocalGaugeShift4
  shift_vac := by
    apply Subtype.ext; funext U; rfl
  shift_symm F G := by
    have hloc : IsLocalObs4 (fun U => (posLocalGaugeShift4 F).1 (thetaSiteZ4 U) * G.1 U) :=
      isLocalObs4_mul (isLocalObs4_thetaSiteZ4 (posLocalGaugeShift4 F).2.1) G.2.1
    have h1 := wilson4DInfExpect_timeShift hβ 1 hloc
    have hfun : (fun U => (posLocalGaugeShift4 F).1 (thetaSiteZ4 (timeShiftZ4 1 U)) *
          G.1 (timeShiftZ4 1 U)) =
        fun U => F.1 (thetaSiteZ4 U) * (posLocalGaugeShift4 G).1 U := by
      funext U
      dsimp only [posLocalGaugeShift4, LinearMap.coe_mk, AddHom.coe_mk]
      rw [timeShiftZ4_thetaSiteZ4, timeShiftZ4_add]
      have h0 : (-1 : ℤ) + 1 = 0 := by omega
      rw [h0, timeShiftZ4_zero]
    rw [hfun] at h1
    exact h1.symm
  shift_nonneg F := by
    have hloc : IsLocalObs4 (fun U => F.1 (thetaSiteZ4 U) * (posLocalGaugeShift4 F).1 U) :=
      isLocalObs4_mul (isLocalObs4_thetaSiteZ4 F.2.1) (posLocalGaugeShift4 F).2.1
    have h1 := wilson4DInfExpect_timeShift hβ (-1) hloc
    have hfun : (fun U => F.1 (thetaSiteZ4 (timeShiftZ4 (-1) U)) *
          (posLocalGaugeShift4 F).1 (timeShiftZ4 (-1) U)) =
        fun U => F.1 (thetaLinkZ4 U) * F.1 U := by
      funext U
      dsimp only [posLocalGaugeShift4, LinearMap.coe_mk, AddHom.coe_mk]
      rw [thetaSiteZ4_timeShiftZ4_neg_one, timeShiftZ4_add]
      have h0 : (1 : ℤ) + (-1) = 0 := by omega
      rw [h0, timeShiftZ4_zero]
    rw [hfun] at h1
    rw [← h1]
    exact wilson4DInfExpect_link_rp hβ F.2.1 F.2.2.1 F.2.2.2
  shift_le F := by

    let B : PosLocalGaugeObs4 → PosLocalGaugeObs4 → ℝ :=
      fun X Y => wilson4DInfExpect β hβ (fun U => X.1 (thetaSiteZ4 U) * Y.1 U)
    have hB_add : ∀ X Y Z, B (X + Y) Z = B X Z + B Y Z := fun X Y Z => by
      dsimp only [B]
      have hfun : (fun U => (X + Y).1 (thetaSiteZ4 U) * Z.1 U) =
          fun U => X.1 (thetaSiteZ4 U) * Z.1 U + Y.1 (thetaSiteZ4 U) * Z.1 U := by
        funext U; change (X.1 (thetaSiteZ4 U) + Y.1 (thetaSiteZ4 U)) * Z.1 U = _; ring
      rw [hfun]
      exact wilson4DInfExpect_add hβ
        (isLocalObs4_mul (isLocalObs4_thetaSiteZ4 X.2.1) Z.2.1)
        (isLocalObs4_mul (isLocalObs4_thetaSiteZ4 Y.2.1) Z.2.1)
    have hB_smul : ∀ (c : ℝ) X Y, B (c • X) Y = c * B X Y := fun c X Y => by
      dsimp only [B]
      have hfun : (fun U => (c • X).1 (thetaSiteZ4 U) * Y.1 U) =
          fun U => c * (X.1 (thetaSiteZ4 U) * Y.1 U) := by
        funext U; change (c * X.1 (thetaSiteZ4 U)) * Y.1 U = _; ring
      rw [hfun]
      exact wilson4DInfExpect_const_mul hβ c
        (isLocalObs4_mul (isLocalObs4_thetaSiteZ4 X.2.1) Y.2.1)
    have hB_symm : ∀ X Y, B X Y = B Y X := fun X Y => by
      dsimp only [B]
      have h1 := wilson4DInfExpect_thetaSite hβ
        (isLocalObs4_mul (isLocalObs4_thetaSiteZ4 X.2.1) Y.2.1)
      have hfun : (fun U => X.1 (thetaSiteZ4 (thetaSiteZ4 U)) * Y.1 (thetaSiteZ4 U)) =
          fun U => Y.1 (thetaSiteZ4 U) * X.1 U := by
        funext U; rw [thetaSiteZ4_involutive, mul_comm]
      rw [hfun] at h1
      exact h1.symm
    have hB_nn : ∀ X, 0 ≤ B X X := fun X => wilson4DInfExpect_site_rp hβ X.2.1 X.2.2.1
    have hB_shift_symm : ∀ X Y, B (posLocalGaugeShift4 X) Y = B X (posLocalGaugeShift4 Y) := by
      intro X Y
      dsimp only [B]
      have hloc : IsLocalObs4 (fun U => (posLocalGaugeShift4 X).1 (thetaSiteZ4 U) * Y.1 U) :=
        isLocalObs4_mul (isLocalObs4_thetaSiteZ4 (posLocalGaugeShift4 X).2.1) Y.2.1
      have h1 := wilson4DInfExpect_timeShift hβ 1 hloc
      have hfun : (fun U => (posLocalGaugeShift4 X).1 (thetaSiteZ4 (timeShiftZ4 1 U)) *
            Y.1 (timeShiftZ4 1 U)) =
          fun U => X.1 (thetaSiteZ4 U) * (posLocalGaugeShift4 Y).1 U := by
        funext U
        dsimp only [posLocalGaugeShift4, LinearMap.coe_mk, AddHom.coe_mk]
        rw [timeShiftZ4_thetaSiteZ4, timeShiftZ4_add]
        have h0 : (-1 : ℤ) + 1 = 0 := by omega
        rw [h0, timeShiftZ4_zero]
      rw [hfun] at h1
      exact h1.symm
    have hB_shift_nn : ∀ X, 0 ≤ B X (posLocalGaugeShift4 X) := by
      intro X
      dsimp only [B]
      have hloc : IsLocalObs4 (fun U => X.1 (thetaSiteZ4 U) * (posLocalGaugeShift4 X).1 U) :=
        isLocalObs4_mul (isLocalObs4_thetaSiteZ4 X.2.1) (posLocalGaugeShift4 X).2.1
      have h1 := wilson4DInfExpect_timeShift hβ (-1) hloc
      have hfun : (fun U => X.1 (thetaSiteZ4 (timeShiftZ4 (-1) U)) *
            (posLocalGaugeShift4 X).1 (timeShiftZ4 (-1) U)) =
          fun U => X.1 (thetaLinkZ4 U) * X.1 U := by
        funext U
        dsimp only [posLocalGaugeShift4, LinearMap.coe_mk, AddHom.coe_mk]
        rw [thetaSiteZ4_timeShiftZ4_neg_one, timeShiftZ4_add]
        have h0 : (1 : ℤ) + (-1) = 0 := by omega
        rw [h0, timeShiftZ4_zero]
      rw [hfun] at h1
      rw [← h1]
      exact wilson4DInfExpect_link_rp hβ X.2.1 X.2.2.1 X.2.2.2
    have hiter_symm : ∀ (m n : ℕ) (X Y : PosLocalGaugeObs4),
        B (posLocalGaugeShift4^[m] X) (posLocalGaugeShift4^[n] Y) =
          B X (posLocalGaugeShift4^[m + n] Y) := by
      intro m
      induction m with
      | zero => intro n X Y; simp
      | succ m ih =>
        intro n X Y
        rw [Function.iterate_succ_apply', hB_shift_symm]
        have h1 : posLocalGaugeShift4 (posLocalGaugeShift4^[n] Y) =
            posLocalGaugeShift4^[n + 1] Y := (Function.iterate_succ_apply' _ _ _).symm
        rw [h1, ih (n + 1) X Y]
        have h2 : m + (n + 1) = m + 1 + n := by omega
        rw [h2]
    let a : ℕ → ℝ := fun k => B F (posLocalGaugeShift4^[k] F)
    have ha_nn : ∀ k : ℕ, 0 ≤ a k := by
      intro k
      rcases Nat.even_or_odd k with ⟨q, hq⟩ | ⟨q, hq⟩
      · subst hq
        change 0 ≤ B F (posLocalGaugeShift4^[q + q] F)
        rw [← hiter_symm q q F F]
        exact hB_nn _
      · subst hq
        change 0 ≤ B F (posLocalGaugeShift4^[2 * q + 1] F)
        have h2q : 2 * q + 1 = q + (q + 1) := by omega
        rw [h2q, ← hiter_symm q (q + 1) F F, Function.iterate_succ_apply']
        exact hB_shift_nn _
    have hcs : ∀ m : ℕ, (a m) ^ 2 ≤ a 0 * a (2 * m) := by
      intro m
      dsimp only [a]
      rw [Function.iterate_zero_apply]
      have h := psdBilin_cauchy_schwarz B hB_add hB_smul hB_symm hB_nn F (posLocalGaugeShift4^[m] F)
      rw [hiter_symm m m F F, ← two_mul] at h
      exact h
    rcases F.2.1 with ⟨_, MF, _, hFb, _⟩
    have hbd : ∀ k : ℕ, a k ≤ (max MF 0) ^ 2 * Real.exp (-0 * (k : ℝ)) := by
      intro k
      simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
      dsimp only [a, B]
      rw [posLocalGaugeShift4_iterate]
      refine (le_abs_self _).trans ?_
      refine abs_wilson4DInfExpect_le hβ
        (isLocalObs4_mul (isLocalObs4_thetaSiteZ4 F.2.1) (isLocalObs4_timeShiftZ4 (k : ℤ) F.2.1))
        fun U => ?_
      rw [abs_mul, sq]
      exact mul_le_mul ((hFb _).trans (le_max_left _ _)) ((hFb _).trans (le_max_left _ _))
        (abs_nonneg _) (le_max_right _ _)
    have hle := psd_one_le_exp_of_exp_decay ha_nn hcs hbd
    simpa only [a, Function.iterate_one, Function.iterate_zero_apply, neg_zero, Real.exp_zero,
      one_mul] using hle

theorem wilson4D_transfer_gap_below_one_seventy_second {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72) :
    HasTransferGap (osTransfer (wilson4DInfiniteOS β hβ))
      (osVac (wilson4DInfiniteOS β hβ)) (-Real.log (72 * β)) ∧
    0 < -Real.log (72 * β) := by
  have hΔ : 0 < -Real.log (72 * β) := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  refine ⟨hasTransferGap_of_connected_exp_decay_const (wilson4DInfiniteOS β hβ) hΔ
    fun (F : PosLocalGaugeObs4) => ?_, hΔ⟩
  obtain ⟨C, hC⟩ := wilson4DInfExpect_time_cov_decay hβ F.2.1 F.2.1 F.2.2.1 F.2.2.1
  refine ⟨C, fun k => ?_⟩
  have hconn : OSConnectedTwoPoint (wilson4DInfiniteOS β hβ) F F k =
      wilson4DInfExpect β hβ (fun U => F.1 (thetaSiteZ4 U) * F.1 (timeShiftZ4 (k : ℤ) U)) -
        wilson4DInfExpect β hβ F.1 * wilson4DInfExpect β hβ F.1 := by
    unfold OSConnectedTwoPoint wilson4DInfiniteOS
    dsimp only
    rw [posLocalGaugeShift4_iterate k F]
    have hvacL : wilson4DInfExpect β hβ (fun U => F.1 (thetaSiteZ4 U) * posLocalGaugeVac4.1 U) =
        wilson4DInfExpect β hβ F.1 := by
      have h1 : (fun U => F.1 (thetaSiteZ4 U) * posLocalGaugeVac4.1 U) =
          fun U => F.1 (thetaSiteZ4 U) := by funext U; simp [posLocalGaugeVac4]
      rw [h1]
      exact wilson4DInfExpect_thetaSite hβ F.2.1
    have hvacR : wilson4DInfExpect β hβ (fun U => posLocalGaugeVac4.1 (thetaSiteZ4 U) * F.1 U) =
        wilson4DInfExpect β hβ F.1 := by
      have h1 : (fun U => posLocalGaugeVac4.1 (thetaSiteZ4 U) * F.1 U) = F.1 := by
        funext U; simp [posLocalGaugeVac4]
      rw [h1]
    rw [hvacL, hvacR]
  rw [hconn]
  exact hC k

end InfiniteVolumeMassGap4D

end YMMassGap
end
