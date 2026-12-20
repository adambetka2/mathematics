module

public import ym_mass_gap.quantum_rigidity.wilson_detector

/-!
# Sign experiments on the finite Wilson tape, shift-bits.md §2

A spatial difference has zero mean. Each sign is drawn independently
given its own half, using the same positive scale. The full tape law
of two outcomes, tested against an arbitrary continuous pin observable,
is the pin average of the product of their posterior probabilities.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option linter.unusedSectionVars false
open MeasureTheory Real
open Gromov.Quantum.ThermalScale YMMassGap.Torus YMMassGap.RigidityStep
open YMMassGap.Shift YMMassGap.Shift.Cycle YMMassGap.WilsonPins
namespace YMMassGap.WilsonCoins

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
    (A : Action G) {t : ℕ} [NeZero t]

theorem centered (h : ℕ) (F : Observable G t) : mean ν A (subtract h F) = 0 := by
  let k := fun U => weight A t (2*t) U * F U
  have c : Continuous k := (weight A t (2*t)).continuous.mul F.continuous
  have e := Cycle.subst (act_pres (L:=2*t) (move_preserving (ν:=ν) (roll (2*t) (2*t) (2*t) h))
    (sideMove_pres ν t h)) c
  have a : Continuous (translate (G:=G) (t:=t) h) := act_cont (move_cont _) (sideMove t h).continuous
  have b (U : Loop G t) : weight A t (2*t) U * subtract h F U = k (translate h U) - k U := by
    change weight A t (2*t) U * (F (translate h U) - F U) = _
    unfold k
    rw [weight_move,mul_sub]
  unfold mean
  simp_rw [b]
  have i : Integrable (fun U => k (translate h U)) (law ν t) := ci (c.comp a)
  rw [integral_sub i (ci c)]
  exact div_eq_zero_iff.mpr (Or.inl (sub_eq_zero.mpr e))

theorem common_scale (F : Bool → Observable G t) :
    ∃ M : ℝ, 0 < M ∧ ∀ b U, |F b U| ≤ M := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    ((F true).continuous.abs.add (F false).continuous.abs).continuousOn
  refine ⟨|F true x| + |F false x| + 1,by positivity,?_⟩
  intro b U
  have l : |F true U| + |F false U| ≤ |F true x| + |F false x| := hx (Set.mem_univ U)
  cases b <;> linarith [abs_nonneg (F true U),abs_nonneg (F false U)]

def prob (b : Bool) (M z : ℝ) := (1 + (if b then 1 else -1)*z/M)/2

def toss (b : Bool) (M : ℝ) (F : Observable G t) : Observable G t :=
  ⟨fun U => prob b M (F U),by unfold prob; fun_prop⟩

theorem valid {M z : ℝ} (hm : 0 < M) (hz : |z| ≤ M) :
    0 ≤ prob true M z ∧ 0 ≤ prob false M z ∧ prob true M z + prob false M z = 1 ∧
      prob true M z - prob false M z = z/M := by
  obtain ⟨a,b⟩ := abs_le.mp hz
  simp only [prob,ite_true,Bool.false_eq_true,ite_false,one_mul,neg_mul]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> linarith

theorem local_toss (b : Bool) (M : ℝ) {F : Observable G t} (f : Local t F) :
    Local t (toss b M F) := fun U V a c => congrArg (prob b M) (f U V a c)

theorem conditional (b : Bool) (M : ℝ) (F : Observable G t) (p : Pins G t) :
    predict ν A (toss b M F) p = prob b M (predict ν A F p) := by
  let w := fun U => weight A t t (pin t p.1 p.2 U)
  let g := fun U => w U * F (pin t p.1 p.2 U)
  have c : Continuous w := (weight A t t).continuous.comp
    (pin_cont t continuous_const continuous_const continuous_id)
  have cg : Continuous g := c.mul (F.continuous.comp
    (pin_cont t continuous_const continuous_const continuous_id))
  have k : K ν A p = ∫ U, w U ∂law ν t := by unfold K marked; rw [mul_one]; rfl
  have e (U : Loop G t) : w U * prob b M (F (pin t p.1 p.2 U)) =
      (w U + (if b then 1 else -1)*g U/M)/2 := by unfold g prob; ring
  change (∫ U, w U * prob b M (F (pin t p.1 p.2 U)) ∂law ν t) / K ν A p =
    prob b M ((∫ U, g U ∂law ν t) / K ν A p)
  simp_rw [e]
  rw [integral_div,integral_add (ci c) (((ci cg).const_mul _).div_const _),
    integral_div,integral_const_mul,← k]
  have hp := K_pos ν A p
  unfold prob
  by_cases hm : M = 0
  · simp [hm]
    field_simp
  field_simp

theorem bounded {M : ℝ} (F : Observable G t) (h : ∀ U, |F U| ≤ M) (p : Pins G t) :
    |predict ν A F p| ≤ M := by
  let w := fun U => weight A t t (pin t p.1 p.2 U)
  have c : Continuous w := (weight A t t).continuous.comp
    (pin_cont t continuous_const continuous_const continuous_id)
  have k : K ν A p = ∫ U, w U ∂law ν t := by unfold K marked; rw [mul_one]; rfl
  have hp := K_pos ν A p
  change |(∫ U, w U * F (pin t p.1 p.2 U) ∂law ν t) / K ν A p| ≤ M
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,← Real.norm_eq_abs,k,← integral_const_mul]
  apply norm_integral_le_of_norm_le ((ci c).const_mul M)
  filter_upwards with U
  have a : 0 < w U := strictly_positive A _ _
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos a,mul_comm M]
  exact mul_le_mul_of_nonneg_left (h _) a.le

theorem fair (b : Bool) (M : ℝ) (h : ℕ) (F : Observable G t) :
    mean ν A (toss b M (subtract h F)) = 1/2 := by
  let w := weight A t (2*t)
  let g := fun U => w U * subtract h F U
  have cg : Continuous g := w.continuous.mul (subtract h F).continuous
  have z : (∫ U, g U ∂law ν t) = 0 := by
    exact (div_eq_zero_iff.mp (centered ν A h F)).resolve_right (normalizer ν A t).ne'
  have e (U : Loop G t) : w U * toss b M (subtract h F) U =
      (w U + (if b then 1 else -1)*g U/M)/2 := by
    simp only [toss,ContinuousMap.coe_mk,prob,g]
    ring
  change (∫ U, w U * toss b M (subtract h F) U ∂law ν t) / total ν A t = _
  simp_rw [e]
  rw [integral_div,integral_add (ci w.continuous) (((ci cg).const_mul _).div_const _),
    integral_div,integral_const_mul,z,mul_zero,zero_div,add_zero]
  change total ν A t / 2 / total ν A t = _
  have hp := normalizer ν A t
  field_simp

theorem outcomes (W : C(Pins G t,ℝ)) (b c : Bool) (M : ℝ)
    {F H : Observable G t} (f : Local t F) (h : Local t H) :
    mean ν A (fun U => W (pins U) * toss b M F U * toss c M H (back 0 U)) =
      pinAverage ν A (fun p => W p * prob b M (predict ν A F p) *
        prob c M (predict ν A H p)) := by
  rw [disintegrate ν A W (local_toss b M f) (local_toss c M h)]
  simp_rw [conditional]

def joint (M : ℝ) (F : Observable G t) (b c : Bool) :=
  mean ν A (fun U => toss b M F U * toss c M F (back 0 U))

def signCorr (M : ℝ) (F : Observable G t) :=
  joint ν A M F true true - joint ν A M F true false -
  joint ν A M F false true + joint ν A M F false false

theorem correlation (M : ℝ) {F : Observable G t} (f : Local t F) :
    signCorr ν A M F =
      pinAverage ν A (fun p => (predict ν A F p/M)^2) := by
  let μ := (slices ν t).prod (slices ν t)
  let q := fun b p => prob b M (predict ν A F p)
  let g := fun b c p => density ν A p * (q b p * q c p)
  have cq (b : Bool) : Continuous (q b) := by
    have cp := WilsonDetector.pred_cont ν A F
    unfold q prob
    fun_prop
  have i (b c : Bool) : Integrable (g b c) μ :=
    ci ((WilsonDetector.density_cont ν A t).mul ((cq b).mul (cq c)))
  have j (b c : Bool) : joint ν A M F b c = ∫ p, g b c p ∂μ := by
    unfold joint
    change _ = pinAverage ν A (fun p => prob b M (predict ν A F p) * prob c M (predict ν A F p))
    simpa only [one_apply,one_mul] using outcomes ν A 1 b c M f f
  have a : Integrable (fun p => g true true p - g true false p) μ :=
    (i _ _).sub (i _ _)
  have b : Integrable (fun p => g true true p - g true false p - g false true p) μ :=
    a.sub (i _ _)
  unfold signCorr
  simp_rw [j]
  rw [← integral_sub (i _ _) (i _ _),← integral_sub a (i _ _),← integral_add b (i _ _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [g,q,prob,ite_true,Bool.false_eq_true,ite_false]
  ring

theorem public_component (M : ℝ) (F : WilsonDetector.MarkPair G t)
    (f : ∀ b, Local t (F b)) :
    (signCorr ν A M (F true) + signCorr ν A M (F false))/2 =
      WilsonDetector.information ν A M F := by
  have i (b : Bool) : Integrable (fun p => density ν A p * (predict ν A (F b) p/M)^2)
      ((slices ν t).prod (slices ν t)) :=
    ci ((WilsonDetector.density_cont ν A t).mul
      (((WilsonDetector.pred_cont ν A (F b)).div_const M).pow 2))
  rw [correlation ν A M (f true),correlation ν A M (f false)]
  unfold WilsonDetector.information pinAverage
  rw [← integral_add (i true) (i false),← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  ring

end YMMassGap.WilsonCoins
