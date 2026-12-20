module
public import wave3.center_symmetry.haar_tower
@[expose] public section
noncomputable section
namespace Wave3.Center
open YMMassGap MeasureTheory Filter Topology Set

namespace Box

variable {N R : ℕ} [Fintype (Inside N R)] {w f : Obs}

def rho (w : Obs) (U : ConfigZ4) (X : Sample N R) := w (fill U X) / avg N R w U

lemma rho_cont (hw : Continuous w) (U : ConfigZ4) :
    Continuous (rho (N := N) (R := R) w U) := (hw.comp (fill_right U)).div_const _

lemma rho_pos (hw : Continuous w) (hp : ∀ U, 0 < w U) (U : ConfigZ4) (X : Sample N R) :
    0 < rho w U X := div_pos (hp _) (avg_pos hw hp U)

def tilted (N R : ℕ) [Fintype (Inside N R)] (w : Obs) (hw : Continuous w)
    (hp : ∀ U, 0 < w U) (U : ConfigZ4) : ProbabilityMeasure (Sample N R) :=
  ⟨(piHaar (Inside N R)).withDensity (fun X => ENNReal.ofReal (rho w U X)),⟨by
    have hi : Integrable (rho w U) (piHaar (Inside N R)) :=
      (rho_cont hw U).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hn : 0 ≤ᵐ[piHaar (Inside N R)] (rho w U) :=
      Eventually.of_forall fun X => (rho_pos hw hp U X).le
    rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi hn]
    unfold rho
    rw [integral_div]
    change ENNReal.ofReal (avg N R w U / avg N R w U) = 1
    rw [div_self (avg_pos hw hp U).ne',ENNReal.ofReal_one]⟩⟩

def resample (N R : ℕ) [Fintype (Inside N R)] (w : Obs) (hw : Continuous w)
    (hp : ∀ U, 0 < w U) (U : ConfigZ4) : Law :=
  (tilted N R w hw hp U).map (fill U)

def eval (N R : ℕ) [Fintype (Inside N R)] (w f : Obs) (U : ConfigZ4) :=
  avg N R (fun x => f x * w x) U / avg N R w U

lemma eval_cont (hw : Continuous w) (hp : ∀ U, 0 < w U) (hf : Continuous f) :
    Continuous (eval N R w f) :=
  (avg_cont (hf.mul hw)).div (avg_cont hw) fun U => (avg_pos hw hp U).ne'

lemma mean_eq (hw : Continuous w) (hp : ∀ U, 0 < w U) (hf : Continuous f) (U : ConfigZ4) :
    mean (resample N R w hw hp U) f = eval N R w f U := by
  unfold mean resample
  rw [ProbabilityMeasure.toMeasure_map,integral_map
    (fill_right U).measurable.aemeasurable hf.aestronglyMeasurable]
  have hm : Measurable (fun X : Sample N R => ENNReal.ofReal (rho w U X)) :=
    (rho_cont hw U).measurable.ennreal_ofReal
  change (∫ X, f (fill U X) ∂(piHaar (Inside N R)).withDensity
    (fun X => ENNReal.ofReal (rho w U X))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  unfold eval
  rw [avg,← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (rho_pos hw hp U X).le,smul_eq_mul,rho]
  ring

lemma resample_cont (hw : Continuous w) (hp : ∀ U, 0 < w U) :
    Continuous (resample N R w hw hp) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr
  intro g
  change Continuous (fun x => mean (resample N R w hw hp x) g)
  simp_rw [mean_eq hw hp g.continuous]
  exact eval_cont hw hp g.continuous

lemma eval_fixed (hw : Continuous w) (hp : ∀ U, 0 < w U)
    (he : Exterior 0 N R f) (U : ConfigZ4) : eval N R w f U = f U := by
  unfold eval
  rw [avg_factor he,mul_div_cancel_right₀ _ (avg_pos hw hp _).ne']

lemma eval_local (hw : Local 0 N w) (hf : Local 0 N f) :
    Local 0 N (eval N R w f) := by
  intro U V he
  have hc : Local 0 N (fun x => f x * w x) := fun A B h => by simp only [hf A B h,hw A B h]
  unfold eval
  rw [avg_local hc U V he,avg_local hw U V he]

lemma eval_out : Exterior 0 N R (eval N R w f) := by
  intro U V he
  unfold eval
  rw [avg_eq he,avg_eq he]

end Box
end Wave3.Center
