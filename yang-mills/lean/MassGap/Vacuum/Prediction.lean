module

public import MassGap.Vacuum.Detector
public import MassGap.Vacuum.Gauss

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

end YMMassGap.Vacuum
