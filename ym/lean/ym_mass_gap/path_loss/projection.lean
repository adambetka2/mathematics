module

public import ym_mass_gap.path_loss.averaging

/-! Nested predictions in the original Wilson path norm. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Real MeasureTheory Finset
namespace YMMassGap.PathLoss
open MasterAssembly.SU2SchwingerDyson Holonomy Angular
variable {L T : ℕ} [NeZero L] [NeZero T]
variable {F G H : Config4 L T → ℝ} {e j : Link4 L T} {b : ℝ}
variable {s r : Finset (Link4 L T)}

lemma pred_cancel (b : ℝ) (s : Finset (Link4 L T)) (F : Config4 L T → ℝ)
    (U : Config4 L T) :
    predict b s F U * average s (wilsonWeight4 b) U =
      average s (fun V => F V * wilsonWeight4 b V) U := by
  obtain ⟨_,p,c⟩ := weight_floor b s
  exact div_mul_cancel₀ _ (p.trans_le (c U)).ne'

/-- The measured covariance with every exterior observable is preserved. -/
theorem project (b : ℝ) (hf : Observable F) (hg : Observable G)
    (ext : ∀ e ∈ s, Blind e G) :
    pair b (predict b s F) G = pair b F G := by
  have P := pred_obs b s hf
  have W := weight_observable (L:=L) (T:=T) b
  rw [pair_symm b _ G,pair_symm b F G]
  unfold pair wilsonExpect4
  rw [← integral_mean s ((hg.mul P).mul W),← integral_mean s ((hg.mul hf).mul W)]
  congr 1
  apply integral_congr_ae
  filter_upwards with U
  simp only [mul_assoc]
  rw [pull ext,pull ext,pull (fun _ he => predict_blind b F he),pred_cancel]

lemma pred_cancel_pair (b : ℝ) (hr : s ⊆ r) (hf : Observable F) :
    pair b (predict b s F) (predict b r F) = pair b (predict b r F) (predict b r F) := by
  have G := pred_obs b r hf
  exact (project b hf G (s:=s) (fun _ he => predict_blind b F (hr he))).trans
    (project b hf G (s:=r) (fun _ he => predict_blind b F he)).symm

lemma pythagoras (b : ℝ) (hf : Observable F) (hg : Observable G)
    (orth : pair b F G = pair b G G) :
    error b F G = pair b F F - pair b G G := by
  have c := hf.sub hg
  have eq : error b F G = pair b (fun U => F U - G U) (fun U => F U - G U) := by
    simp [pair,error,sq]
  rw [eq,pair_sub b hf hg c,pair_symm b F _,pair_symm b G (fun U => _ - _),
    pair_sub b hf hg hf,pair_sub b hf hg hg,pair_symm b G F]
  linarith only [orth]

def power (b : ℝ) (s : Finset (Link4 L T)) (F : Config4 L T → ℝ) :=
  pair b (predict b s F) (predict b s F)

theorem loss (b : ℝ) (hr : s ⊆ r) (hf : Observable F) :
    error b (predict b s F) (predict b r F) = power b s F - power b r F :=
  pythagoras b (pred_obs b s hf) (pred_obs b r hf) (pred_cancel_pair b hr hf)

theorem decreasing (b : ℝ) (hr : s ⊆ r) (hf : Observable F) :
    power b r F ≤ power b s F :=
  sub_nonneg.mp ((error_nonneg b _ _).trans_eq (loss b hr hf))

theorem outside (b : ℝ) (hf : Observable F) (hg : Observable G)
    (ext : ∀ e ∈ s, Blind e G) :
    pair b F G ^ 2 ≤ power b s F * pair b G G := by
  rw [← project b hf hg ext]
  exact cauchy b (pred_obs b s hf) hg

theorem initial (b : ℝ) (s : Finset (Link4 L T)) (hf : Observable F) :
    power b s F ≤ pair b F F := by
  have h := (project b hf (pred_obs b s hf) (s:=s) (fun _ he => predict_blind b F he)).symm
  exact sub_nonneg.mp ((error_nonneg b _ _).trans_eq (pythagoras b hf (pred_obs b s hf) h))

end YMMassGap.PathLoss
