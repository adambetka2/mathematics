module

public import MassGap.Vacuum.Sector

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Real Filter Topology Gromov.Quantum.Transfer
open YMMassGap.ContinuumTarget YMMassGap.Bending YMMassGap.Response
open scoped RealInnerProductSpace
namespace YMMassGap.Vacuum

structure Prediction (S : Spectrum) (t : ℝ) where
  H : Type
  [normed : NormedAddCommGroup H]
  [hilbert : InnerProductSpace ℝ H]
  [complete : CompleteSpace H]
  Ω : H
  x : H
  unit : ‖x‖ = 1
  U : ℝ → H →L[ℝ] H
  block : ∀ h > 0, Block (U h) Ω
  single : ∀ h > 0, Feedback.tilted S t h = ⟪x,U h x⟫
  twice : ∀ h > 0, Feedback.tilted S t (2*h) = ⟪x,U h (U h x)⟫

attribute [instance] Prediction.normed Prediction.hilbert Prediction.complete

namespace Prediction
variable {S : Spectrum} {t h : ℝ} (P : Prediction S t)

def fit (h : ℝ) : P.H :=
  if hh : 0 < h then (realization (P.block h hh)).choose_spec.choose P.x else 0

def rate (h : ℝ) := loss (P.U h) P.x (P.fit h) / h

theorem optimal (hh : 0 < h) : normal (P.U h) P.x (P.fit h) := by
  rw [fit,dite_eq_left hh]
  exact ((realization (P.block h hh)).choose_spec.choose_spec P.x).1

theorem minimum (hh : 0 < h) (y : P.H) :
    P.rate h ≤ loss (P.U h) P.x y / h := by
  rw [rate,remainder (P.block h hh) (P.optimal hh) y]
  refine div_le_div_of_nonneg_right ?_ hh.le
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem slope (ht : S.cut < t) : Tendsto P.rate (𝓝[>] (0:ℝ)) (𝓝 (S.M t)) := by
  refine flexibility_slope (U:=P.U) (Ω:=P.Ω) P.x P.fit S ht P.unit ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact ⟨P.block h hh,P.optimal hh,P.single h hh,P.twice h hh⟩

theorem rate_le (ht : S.cut < t) (hh : 0 < h) : P.rate h ≤ S.M t := by
  have he := upper (P.block h hh) (P.optimal hh)
  rw [P.unit,one_pow,mul_one,← P.single h hh,← P.twice h hh] at he
  rw [rate,div_le_iff₀ hh,mul_comm (S.M t)]
  exact he.trans (Feedback.trial_upper S ht hh)

end Prediction

namespace Family
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {S : Sector H} (F : Family S)

abbrev Predictions :=
  ∀ x, ∀ hx : x ∈ F.probes, ∀ h : S.center x ≠ 0, ∀ n : ℕ, ∀ t : ℝ, 0 < t →
    Prediction ((F.read x hx h).cutoff n) t

def PredictionTest (p : F.Predictions) (spacing : ℕ → ℝ) (δ : ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < spacing n ∧ δ ≤ F.κ n / 2) ∧
  ∀ x hx h, ∃ᶠ t : ℝ in atTop, ∃ ht : 0 < t, ∃ᶠ n in atTop,
    let E := F.read x hx h
    0 ≤ E.split.bend n t + E.split.vacuum n t +
      (F.κ n / 2 - δ) * (p x hx h n t ht).rate (spacing n)

theorem of_prediction (p : F.Predictions) {spacing : ℕ → ℝ} {δ : ℝ}
    (test : F.PredictionTest p spacing δ) : F.Survives δ := by
  intro x hx h r hr
  apply (test.2 x hx h).mono
  rintro t ⟨ht,hn⟩
  apply (hn.and_eventually test.1).mono
  rintro n ⟨hs,hp,hκ⟩
  let E := F.read x hx h
  have hc : (E.cutoff n).cut < t := (E.refinement.cut n).trans_lt ht
  have hm := (E.cutoff n).nonneg.trans ((E.cutoff n).le_mean hc)
  have he := mul_le_mul_of_nonneg_left ((p x hx h n t ht).rate_le hc hp)
    (sub_nonneg.mpr hκ)
  dsimp only at hs
  rw [Experiment.net,congrFun (F.common x hx h) n]
  dsimp only [E] at hm
  linarith only [hs,he,mul_le_mul_of_nonneg_right hr.le hm]

end Family
end YMMassGap.Vacuum
