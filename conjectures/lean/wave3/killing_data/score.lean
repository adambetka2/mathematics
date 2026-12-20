module
public import wave3.killing_data.linear
@[expose] public section
noncomputable section
namespace Wave3.KID
open Filter Topology Set
open scoped ContDiff
set_option maxHeartbeats 2000000

def score (Λ : ℝ) (z : Data) := (stack Λ z).det

lemma score_iff (Λ : ℝ) (z : Data) :
    score Λ z ≠ 0 ↔ ∀ w, test Λ z w = 0 → w = 0 := by
  rw [score,←isUnit_iff_ne_zero,←Matrix.isUnit_iff_isUnit_det,←Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective (stack Λ z).mulVecLin ↔ _
  rw [injective_iff_map_eq_zero]
  simp only [Matrix.mulVecLin_apply,action]

lemma seed_score (Λ : ℝ) : score Λ (seed Λ) ≠ 0 := (score_iff Λ _).mpr (seed_inj Λ)

lemma excludes {Λ : ℝ} {z : Data} (h : score Λ z ≠ 0) : Excludes Λ z :=
  fun w hw => (score_iff Λ z).mp h w (test_zero hw)

lemma smooth_lie (Λ : ℝ) (w : State) (i j : I) :
    ContDiff ℝ ω (fun z => lie Λ z w i j) := by
  unfold lie DDNK Hess G A tr R V B K H
  fun_prop

lemma smooth_curl (Λ : ℝ) (w : State) (a i j : I) :
    ContDiff ℝ ω (fun z => curl Λ z w a i j) := by
  unfold curl DG G curv A C NK curlK tr R V B K H
  fun_prop

lemma smooth_entry (Λ : ℝ) (i j : Fin 10) :
    ContDiff ℝ ω (fun z => stack Λ z i j) := by
  fin_cases i <;> first | exact smooth_lie Λ (Pi.single j 1) _ _ |
    exact smooth_curl Λ (Pi.single j 1) _ _ _

lemma smooth_score (Λ : ℝ) : ContDiff ℝ ω (score Λ) := by
  have he := smooth_entry Λ
  unfold score
  simp only [Matrix.det_apply']
  fun_prop
end Wave3.KID
