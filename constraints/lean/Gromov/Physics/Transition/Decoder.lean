module

public import Gromov.Physics.Transition.Rows

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Transition
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology

def label : Readout → Fin 4
  | Sum.inl () => 0
  | Sum.inr i => i.succ

def decoder (t : ℝ) : SharpCost.State →ₗ[ℝ] (Readout → ℝ) where
  toFun w a := SharpCost.decode t w (label a)
  map_add' w v := by
    funext a
    change SharpCost.decode t (w+v) (label a) =
      SharpCost.decode t w (label a) + SharpCost.decode t v (label a)
    generalize label a = z
    fin_cases z <;> simp [SharpCost.decode, SharpCost.recoverN] <;> ring
  map_smul' c w := by
    funext a
    change SharpCost.decode t (c • w) (label a) = c * SharpCost.decode t w (label a)
    generalize label a = z
    fin_cases z <;> simp [SharpCost.decode, SharpCost.recoverN] <;> ring

def D (t : ℝ) : Output := LinearMap.toMatrix' (decoder t)

lemma D_smooth (u : Readout) (c : Fin 10) : ContDiff ℝ ∞ (fun t => D t u c) := by
  change ContDiff ℝ ∞
    (fun t => SharpCost.decode t (Pi.single c 1) (label u))
  generalize label u = a
  fin_cases a <;> simp [SharpCost.decode, SharpCost.recoverN] <;> fun_prop (disch := intro; positivity)

def read (l : ℝ) (v : Vec 3) : Readout → ℝ
  | Sum.inl () => l
  | Sum.inr i => v i

theorem centre (t : ℝ) (N : Vec 3 → ℝ) (V : Vec 3 → Vec 3) (y : Vec 3) :
    D t *ᵥ (A t 0 *ᵥ kidState3 vacMetric3 N V y) = t • read (N y) (V y) := by
  rw [read_centre, D, LinearMap.toMatrix'_mulVec]
  funext a
  change SharpCost.decode t (SharpCost.sample t (kidState3 vacMetric3 N V y)) (label a) = _
  rw [SharpCost.decode_exact]
  rcases a with ⟨⟩|i
  · rfl
  · fin_cases i <;> rfl

def delta (t : ℝ) (y : Vec 3) : Output := D t * (A t 0 - A t y)

theorem delta_zero (t : ℝ) : delta t 0 = 0 := by simp [delta]

abbrev Operator := DiffOp3 3 Entry Readout
abbrev Observations := DiffOp3 3 Entry (Fin 10)

def raw (t : ℝ) : Observations := augMinorOp vacMetric3 (vacK3 t) sensors
def recover (t : ℝ) : Observations := augStateRecoverOp vacMetric3 (vacK3 t) vacRows

def combined (t : ℝ) : Operator :=
  (DiffOp3.leftMul (fun _ => D t) (raw t)).add (DiffOp3.leftMul (delta t) (recover t))

def adjField (K : Vec 3 → SMat 3) (N : Vec 3 → ℝ) (V : Vec 3 → Vec 3) : Vec 3 → Entry → ℝ :=
  einsteinFlat (adjEinsteinH flatMetric K N V) (adjEinsteinK flatMetric K N V)

theorem combined_apply (t : ℝ) (N : Vec 3 → ℝ) (V : Vec 3 → Vec 3)
    (hn : ContDiff ℝ ∞ N) (hv : ContDiff ℝ ∞ V)
    {y : Vec 3} (hy : y ∈ vacPatch3) (ha : AugNoKIDJet vacMetric3 (vacK3 t) vacRows y) :
    (combined t).apply (adjField (vacK3 t) N V) y = t • read (N y) (V y) := by
  have hg (x : Vec 3) (_ : x ∈ vacPatch3) := vacMetric3_isMetric.atPt x
  have hk (x : Vec 3) (hx : x ∈ vacPatch3) :=
    And.intro (vacK3_contDiffAt_patch t hx) (vacK3_symm t x)
  have he : (raw t).apply (adjField (vacK3 t) N V) y = A t y *ᵥ kidState3 vacMetric3 N V y :=
    augMinorOp_apply vacPatch3_isOpen sensors hg hk hy (Reg.of_global hn) (Reg.of_global hv)
  have hf : (recover t).apply (adjField (vacK3 t) N V) y = kidState3 vacMetric3 N V y :=
    augStateRecoverOp_apply vacPatch3_isOpen vacRows hg hk hy ha (Reg.of_global hn) (Reg.of_global hv)
  rw [combined,DiffOp3.apply_add,DiffOp3.apply_leftMul,DiffOp3.apply_leftMul,he,hf,delta,
    ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.mulVec_sub, add_sub_cancel,centre]

lemma raw_top (t : ℝ) (i j k : Fin 3) (y : Vec 3) : (raw t).c3 i j k y = 0 := by
  ext c a
  change (augStackOp vacMetric3 (vacK3 t)).c3 i j k y (sensors c) a = 0
  simp only [augStackOp,sensors_original,↓reduceDIte]

lemma raw_metric (t : ℝ) (i j : Fin 3) (y : Vec 3) (c : Fin 10) (p : Fin 3 × Fin 3) :
    (raw t).c2 i j y c (Sum.inl p) = 0 := by
  change (augStackOp vacMetric3 (vacK3 t)).c2 i j y (sensors c) (Sum.inl p) = 0
  simp only [augStackOp,sensors_original,↓reduceDIte,augCurvOp,DiffOp2.neg,
    Matrix.neg_apply,kidCurvOp_c2_inl_zero,neg_zero]

lemma recover_metric (t : ℝ) (i j k : Fin 3) (y : Vec 3) (c : Fin 10) (p : Fin 3 × Fin 3) :
    (recover t).c3 i j k y c (Sum.inl p) = 0 := by
  let M := augMinor3 vacMetric3 (vacK3 t) vacRows y
  let T := (augMinorOp vacMetric3 (vacK3 t) vacRows).c3 i j k y
  have he (N : CMat) : (N * T) c (Sum.inl p) = 0 := by
    rw [Matrix.mul_apply]
    exact sum_eq_zero fun b _ => by rw [show T b (Sum.inl p) = 0 from
      augMinorOp_c3_inl_zero _ _ _ _ _ _ _ _ _, mul_zero]
  exact he (M.det⁻¹ • M.adjugate)

theorem top_zero (t : ℝ) (i j k : Fin 3) (y : Vec 3) (a : Readout) (p : Fin 3 × Fin 3) :
    (combined t).c3 i j k y a (Sum.inl p) = 0 := by
  change (D t * (raw t).c3 i j k y + delta t y * (recover t).c3 i j k y) a (Sum.inl p) = _
  rw [raw_top, Matrix.mul_zero,zero_add,Matrix.mul_apply]
  exact sum_eq_zero fun c _ => by rw [recover_metric,mul_zero]

theorem top_at_zero (t : ℝ) (i j k : Fin 3) : (combined t).c3 i j k 0 = 0 := by
  change D t * (raw t).c3 i j k 0 + delta t 0 * (recover t).c3 i j k 0 = _
  rw [raw_top,delta_zero,Matrix.mul_zero,Matrix.zero_mul,zero_add]

theorem second_at_zero (t : ℝ) (i j : Fin 3) (a : Readout) (p : Fin 3 × Fin 3) :
    (combined t).c2 i j 0 a (Sum.inl p) = 0 := by
  change (D t * (raw t).c2 i j 0 + delta t 0 * (recover t).c2 i j 0) a (Sum.inl p) = _
  rw [delta_zero,Matrix.zero_mul,add_zero,Matrix.mul_apply]
  exact sum_eq_zero fun c _ => by rw [raw_metric,mul_zero]

end Gromov.Physics.Transition
