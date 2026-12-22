module

public import MassGap.WeakCoupling.ScaleStep

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open scoped BigOperators
open Set Filter Topology Real Finset MeasureTheory
open YMMassGap YMMassGap.ScaleAnomaly YMMassGap.ScaleAnomaly.CoarseFlux

namespace YMMassGap.WeakCoupling

section Component

variable {L T : ℕ} [NeZero L] [NeZero T]

def component (x : Site4 L T) (p : Fin 4 × Fin 4) (a : Fin 3) (U : Config4 L T) : ℝ :=
  SU2.normTrace (plaquetteHol4 U x p.1 p.2 * unit a)

lemma component_eq (x : Site4 L T) (p : Fin 4 × Fin 4) (a : Fin 3) (U : Config4 L T) :
    component x p a U = -(plaquetteHol4 U x p.1 p.2).1 a.succ := by
  change SU2.qmul (plaquetteHol4 U x p.1 p.2).1 (su2ExpAxis a (π / 2)).1 0 = _
  fin_cases a <;> simp [SU2.qmul, su2ExpAxis, Real.cos_pi_div_two, Real.sin_pi_div_two]

lemma continuous_component (x : Site4 L T) (p : Fin 4 × Fin 4) (a : Fin 3) :
    Continuous (component x p a) :=
  SU2.continuous_normTrace.comp
    (((((continuous_apply (x, p.1)).mul (continuous_apply (stepSite4 x p.1, p.2))).mul
      (continuous_apply (stepSite4 x p.2, p.1)).inv).mul (continuous_apply (x, p.2)).inv).mul
      continuous_const)

lemma abs_component_le (x : Site4 L T) (p : Fin 4 × Fin 4) (a : Fin 3) (U : Config4 L T) :
    |component x p a U| ≤ 1 := SU2.abs_normTrace_le_one _

lemma component_free {x : Site4 L T} {p : Fin 4 × Fin 4} (a : Fin 3) {e : Link4 L T}
    (h : e ∉ links x p) : FreeOf e (component x p a) := by
  simp only [links, Finset.mem_insert, Finset.mem_singleton, not_or] at h
  intro U g
  simp only [component, plaquetteHol4, Function.update_of_ne (Ne.symm h.1),
    Function.update_of_ne (Ne.symm h.2.1), Function.update_of_ne (Ne.symm h.2.2.1),
    Function.update_of_ne (Ne.symm h.2.2.2)]

lemma component_linearIn (hL : 2 ≤ L) (hT : 2 ≤ T) {x : Site4 L T} {p : Fin 4 × Fin 4}
    (hp : p.1 ≠ p.2) (a : Fin 3) {e : Link4 L T} (h : e ∈ links x p) :
    LinearIn e (component x p a) := by
  have s1 : stepSite4 x p.1 ≠ x := stepSite4_ne_self hL hT x p.1
  have s2 : stepSite4 x p.2 ≠ x := stepSite4_ne_self hL hT x p.2
  have n12 : ((x, p.1) : Link4 L T) ≠ (stepSite4 x p.1, p.2) := fun h => hp (Prod.ext_iff.mp h).2
  have n13 : ((x, p.1) : Link4 L T) ≠ (stepSite4 x p.2, p.1) := fun h => s2 (Prod.ext_iff.mp h).1.symm
  have n14 : ((x, p.1) : Link4 L T) ≠ (x, p.2) := fun h => hp (Prod.ext_iff.mp h).2
  have n23 : ((stepSite4 x p.1, p.2) : Link4 L T) ≠ (stepSite4 x p.2, p.1) := fun h =>
    hp (Prod.ext_iff.mp h).2.symm
  have n24 : ((stepSite4 x p.1, p.2) : Link4 L T) ≠ (x, p.2) := fun h => s1 (Prod.ext_iff.mp h).1
  have n34 : ((stepSite4 x p.2, p.1) : Link4 L T) ≠ (x, p.2) := fun h => hp (Prod.ext_iff.mp h).2
  intro U
  simp only [links, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl
  · obtain ⟨c, hc⟩ := trace_linear 1
      (U (stepSite4 x p.1, p.2) * (U (stepSite4 x p.2, p.1))⁻¹ * (U (x, p.2))⁻¹ * unit a)
    refine ⟨c, fun g => ?_⟩
    rw [← hc g]
    simp only [component, plaquetteHol4, Function.update_self, Function.update_of_ne n12.symm,
      Function.update_of_ne n13.symm, Function.update_of_ne n14.symm, one_mul, mul_assoc]
  · obtain ⟨c, hc⟩ := trace_linear (U (x, p.1))
      ((U (stepSite4 x p.2, p.1))⁻¹ * (U (x, p.2))⁻¹ * unit a)
    refine ⟨c, fun g => ?_⟩
    rw [← hc g]
    simp only [component, plaquetteHol4, Function.update_self, Function.update_of_ne n12,
      Function.update_of_ne n23.symm, Function.update_of_ne n24.symm, mul_assoc]
  · obtain ⟨c, hc⟩ := trace_inv_linear (U (x, p.1) * U (stepSite4 x p.1, p.2))
      ((U (x, p.2))⁻¹ * unit a)
    refine ⟨c, fun g => ?_⟩
    rw [← hc g]
    simp only [component, plaquetteHol4, Function.update_self, Function.update_of_ne n13,
      Function.update_of_ne n23, Function.update_of_ne n34.symm, mul_assoc]
  · obtain ⟨c, hc⟩ := trace_inv_linear
      (U (x, p.1) * U (stepSite4 x p.1, p.2) * (U (stepSite4 x p.2, p.1))⁻¹) (unit a)
    refine ⟨c, fun g => ?_⟩
    rw [← hc g]
    simp only [component, plaquetteHol4, Function.update_self, Function.update_of_ne n14,
      Function.update_of_ne n24, Function.update_of_ne n34]

def componentDeriv (x : Site4 L T) (p : Fin 4 × Fin 4) (a : Fin 3) (e : Link4 L T) (b : Fin 3)
    (U : Config4 L T) : ℝ :=
  if e ∈ links x p then shift e b (component x p a) U else 0

lemma component_hasDeriv (hL : 2 ≤ L) (hT : 2 ≤ T) (x : Site4 L T) {p : Fin 4 × Fin 4}
    (hp : p.1 ≠ p.2) (a : Fin 3) (e : Link4 L T) (b : Fin 3) :
    HasLinkLeftDeriv e b (component x p a) (componentDeriv x p a e b) := by
  by_cases h : e ∈ links x p
  · have e1 : componentDeriv x p a e b = shift e b (component x p a) := funext fun U => ite_eq_left h
    rw [e1]; exact (component_linearIn hL hT hp a h).hasDeriv (continuous_component x p a) b
  · have e1 : componentDeriv x p a e b = fun _ => 0 := funext fun U => ite_eq_right h
    rw [e1]; exact (component_free a h).hasDeriv (continuous_component x p a) b

lemma component_gradient_le (x : Site4 L T) (p : Fin 4 × Fin 4) (a : Fin 3) (U : Config4 L T) :
    ∑ e, ∑ b, componentDeriv x p a e b U ^ 2 ≤ 12 := by
  have h1 : ∀ e b, componentDeriv x p a e b U ^ 2 ≤ if e ∈ links x p then 1 else 0 := by
    intro e b
    unfold componentDeriv
    split_ifs
    · exact (sq_le_one_iff_abs_le_one _).mpr (abs_component_le _ _ _ _)
    · norm_num
  calc _ ≤ ∑ e : Link4 L T, ∑ _b : Fin 3, (if e ∈ links x p then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun b _ => h1 e b
    _ = 3 * ((links x p).card : ℝ) := by
        simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        push_cast; ring
    _ ≤ 12 := by
        have : ((links x p).card : ℝ) ≤ 4 := by exact_mod_cast Finset.card_le_four
        linarith

end Component

variable {L T : ℕ} [NeZero L] [NeZero T]

def Central (V : Config4 L T) : Prop := ∀ (e : Link4 L T) (g : SU2), g * V e * g⁻¹ = V e

lemma block_rotate (g : SU2) (U : Fine L T) :
    coarseStraightMap4 (gaugeTransform4 (fun _ => g) U) =
      gaugeTransform4 (fun _ => g) (coarseStraightMap4 U) := by
  funext e; unfold coarseStraightMap4 gaugeTransform4; group

lemma condExpect_rotate (β lam : ℝ) {V : Config4 L T} (hV : Central V) (g : SU2) (F : Fine L T → ℝ) :
    condWilsonExpect4 β lam coarseStraightMap4 V (fun U => F (gaugeTransform4 (fun _ => g) U)) =
      condWilsonExpect4 β lam coarseStraightMap4 V F := by
  have h1 : ∀ U, CoarseFlux.dens β lam coarseStraightMap4 V (gaugeTransform4 (fun _ => g) U) =
      CoarseFlux.dens β lam coarseStraightMap4 V U := fun U => by
    unfold CoarseFlux.dens pin wilsonWeight4
    rw [wilsonAction4_gauge_invariant, block_rotate]
    congr 3
    refine Finset.sum_congr rfl fun e _ => ?_
    have e1 : (V e)⁻¹ * gaugeTransform4 (fun _ => g) (coarseStraightMap4 U) e =
        g * ((V e)⁻¹ * coarseStraightMap4 U e) * g⁻¹ := by
      conv_lhs => rw [← hV e g]
      unfold gaugeTransform4; group
    rw [e1, SU2.normTrace_conj]
  simp only [← cond_E β lam continuous_block]
  refine congrArg (fun r => (∫ U, CoarseFlux.dens β lam coarseStraightMap4 V U
    ∂configHaar4 (2 * L) (2 * T))⁻¹ * r) ?_
  refine Eq.trans ?_ ((measurePreserving_gaugeTransform4 (fun _ => g)).integral_comp
    (gaugeTransform4Equiv (fun _ => g)).measurableEmbedding
    (fun U => F U * CoarseFlux.dens β lam coarseStraightMap4 V U))
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  change F (gaugeTransform4 (fun _ => g) U) * _ = F (gaugeTransform4 (fun _ => g) U) *
    CoarseFlux.dens β lam coarseStraightMap4 V (gaugeTransform4 (fun _ => g) U)
  rw [h1]

lemma component_mean_zero (β lam : ℝ) {V : Config4 L T} (hV : Central V)
    (x : Site4 (2 * L) (2 * T)) (p : Fin 4 × Fin 4) (a : Fin 3) :
    condWilsonExpect4 β lam coarseStraightMap4 V (component x p a) = 0 := by
  have flip : ∀ (b : Fin 3), b ≠ a → ∀ U : Fine L T,
      component x p a (gaugeTransform4 (fun _ => unit b) U) = -component x p a U := by
    intro b hb U
    rw [component_eq, component_eq, plaquetteHol4_gaugeTransform]
    set P := plaquetteHol4 U x p.1 p.2
    change -(SU2.qmul (SU2.qmul (su2ExpAxis b (π / 2)).1 P.1)
      (SU2.qconj (su2ExpAxis b (π / 2)).1) a.succ) = - -(P.1 a.succ)
    fin_cases a <;> fin_cases b <;>
      first
      | exact absurd rfl hb
      | simp [SU2.qmul, SU2.qconj, su2ExpAxis, Real.cos_pi_div_two, Real.sin_pi_div_two]
  obtain ⟨b, hb⟩ : ∃ b : Fin 3, b ≠ a := ⟨a + 1, by fin_cases a <;> decide⟩
  have h := condExpect_rotate β lam hV (unit b) (component x p a)
  simp_rw [flip b hb] at h
  have h2 : condWilsonExpect4 β lam coarseStraightMap4 V (fun U => -component x p a U) =
      -condWilsonExpect4 β lam coarseStraightMap4 V (component x p a) := by
    simp only [← cond_E β lam continuous_block]
    have := (cond β lam continuous_block V).smul (-1) (component x p a)
    simpa using this
  rw [h2] at h; linarith

lemma component_invariant (y : Site4 L T) (p : Fin 4 × Fin 4) (a : Fin 3) :
    Invariant (component (liftCorner4 y) p a) := by
  intro g hg U
  unfold component
  rw [plaquetteHol4_gaugeTransform, hg y]; simp

theorem colour_rigidity {β lam γ : ℝ} (hγ : 0 < γ) {V : Config4 L T} (hV : Central V)
    (gap : ConditionalGap β lam V γ) (y : Site4 L T) {p : Fin 4 × Fin 4} (hp : p.1 ≠ p.2)
    (a : Fin 3) :
    condWilsonExpect4 β lam coarseStraightMap4 V
      (fun U => (plaquetteHol4 U (liftCorner4 y) p.1 p.2).1 a.succ ^ 2) ≤ 12 / γ := by
  have d := component_hasDeriv (two_le L) (two_le T) (liftCorner4 y) hp a
  have h := gap _ _ d (component_invariant y p a)
  unfold condWilsonVar4 at h
  rw [component_mean_zero β lam hV] at h
  have e1 : (fun U : Fine L T => (component (liftCorner4 y) p a U - 0) ^ 2) =
      fun U => (plaquetteHol4 U (liftCorner4 y) p.1 p.2).1 a.succ ^ 2 := funext fun U => by
    rw [component_eq]; ring
  rw [e1] at h
  refine h.trans ?_
  have c1 : Continuous fun U : Fine L T =>
      ∑ e, ∑ b, componentDeriv (liftCorner4 y) p a e b U ^ 2 :=
    continuous_finsetSum _ fun e _ => continuous_finsetSum _ fun b _ => ((d e b).2.1).pow 2
  have h2 : condWilsonExpect4 β lam coarseStraightMap4 V
      (fun U => ∑ e, ∑ b, componentDeriv (liftCorner4 y) p a e b U ^ 2) ≤ 12 := by
    rw [← cond_E β lam continuous_block]
    exact (PosExp_mono _ c1 continuous_const fun U => component_gradient_le _ _ _ U).trans_eq
      (cond_one β lam continuous_block V _)
  calc _ ≤ (1 / γ) * 12 := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

end YMMassGap.WeakCoupling
