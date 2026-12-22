import Decay
import MassGap.Bending.Boxes

noncomputable section
set_option autoImplicit false
open Filter Real YMMassGap.Bending
namespace YMMassGap.Joint

variable {S : Spectrum} {C : ℕ → ℕ → ℝ} {N : ℕ → ℕ} {t₀ Δ : ℝ}

theorem time_blocks (H : Boxes.Match S C N t₀ Δ) {K : ℕ → ℝ} (hk : Boxes.Subexp K N)
    {α : ℝ} (hα : α < 1)
    (link : ∀ᶠ i in atTop, ∃ (k b : ℝ) (W : QRF.Decay.Window (N i) k b (K i)),
      1 ≤ k ∧ 0 ≤ b ∧ k*b ≤ 1/256 ∧ C i (N i) ≤ W.cov + α*C i (N i)) :
    log 2/Δ ≤ S.edge := by
  have he : exp (-Δ*S.edge) ≤ 1/2 := by
    refine Boxes.absorb H (K:=fun i => 8*K i) ?_ hα (by norm_num) ?_
    · intro r hr
      obtain ⟨A,hA,h⟩ := hk r hr
      refine ⟨8*A,by positivity,?_⟩
      filter_upwards [h] with i hi
      linarith
    · filter_upwards [link] with i hi
      obtain ⟨k,b,W,hk',hb,hs,hc⟩ := hi
      exact hc.trans (add_le_add_left (QRF.Decay.distant W hk' hb hs) _)
  have hl := log_le_log (exp_pos _) he
  rw [log_exp,one_div,log_inv] at hl
  rw [div_le_iff₀ H.step]
  linarith

theorem time_blocks_mass (H : Boxes.Match S C N t₀ Δ) {K : ℕ → ℝ} (hk : Boxes.Subexp K N)
    {α m : ℝ} (hα : α < 1) (hm : 0 ≤ m) (hw : Ward.Packets m S.edge)
    (link : ∀ᶠ i in atTop, ∃ (k b : ℝ) (W : QRF.Decay.Window (N i) k b (K i)),
      1 ≤ k ∧ 0 ≤ b ∧ k*b ≤ 1/256 ∧ C i (N i) ≤ W.cov + α*C i (N i)) :
    log 2/(2*Δ) ≤ m := by
  have h := time_blocks H hk hα link
  have hd := H.step
  rw [div_le_iff₀ hd] at h
  rw [div_le_iff₀ (by positivity)]
  linarith only [h,mul_le_mul_of_nonneg_left (Ward.threshold hm hw) hd.le]

theorem obstruction {b k : ℝ} (hb : 1/256 < b) (hk : 1 ≤ k) : ¬ k*b ≤ 1/256 := by
  nlinarith

end YMMassGap.Joint

#print axioms YMMassGap.Joint.time_blocks
#print axioms YMMassGap.Joint.time_blocks_mass
#print axioms YMMassGap.Joint.obstruction
