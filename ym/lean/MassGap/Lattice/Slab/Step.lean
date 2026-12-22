module

public import MassGap.Lattice.Slab.Plaquette

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace
namespace YMMassGap.Slab

open Excitation

variable {b c : ℝ} {n : ℕ}

lemma small_window (hp : 0 < b) (hs : b < betaStar) : Window b := ⟨hp,hs.trans_le betaStar_le⟩

lemma quarter (hb : Window b) : 18*b < 1 / 4 := by linarith [hb.2]

theorem uniform_signal (hb : Window b) (n : ℕ) :
    signal b n ≤ (1/4:ℝ)^n :=
  (signal_upper hb n).trans (pow_le_pow_left₀ (mul_pos (by norm_num) hb.1).le (quarter hb).le n)

lemma strict_loss (hb : Window b) (hn : 0 < n) (hp : 0 < signal b n) :
    signal b (2*n) < signal b n := by
  have ht := pow_lt_one₀ (mul_pos (by norm_num : (0:ℝ) < 18) hb.1).le
    (show 18*b < 1 by linarith [quarter hb]) (Nat.ne_of_gt hn)
  exact (doubling hb n).2.trans_lt (mul_lt_of_lt_one_left hp ht)

theorem tune (hb : Window b) (hc : Window c) (hbc : b ≤ c) (hn : 0 < n)
    (hp : 0 < signal b n) (ht : signal b n ≤ signal c (2*n)) :
    ∃ d ∈ Ioc b c, signal d (2*n) = signal b n := by
  have loss := strict_loss hb hn hp
  obtain ⟨d,hd,he⟩ := intermediate_value_Icc hbc (continuous_signal hb.1 hc.2 hbc (2*n))
    (show signal b n ∈ Icc (signal b (2*n)) (signal c (2*n)) from ⟨loss.le,ht⟩)
  have hne : b ≠ d := by
    intro h
    subst d
    exact loss.ne he
  exact ⟨d,⟨lt_of_le_of_ne hd.1 hne,hd.2⟩,he⟩

def start (c : ℝ) : ℝ := min (c/2) ((c^4/4096)^2 / 18)

theorem start_pos (hc : 0 < c) : 0 < start c := by
  unfold start; positivity

theorem one_step (hc : 0 < c) (hs : c < betaStar) (hb : 0 < b)
    (hbc : b ≤ start c) (hn : 0 < n) :
    ∃ d, ∃ hd : Window d, b < d ∧ d ≤ c ∧
      0 < signal b n ∧ signal d (2*n) = signal b n ∧
      ∀ v : OSHilbert (wilson4DInfiniteOS d hd),
        ⟪v,osVac (wilson4DInfiniteOS d hd)⟫ = 0 →
          ‖(osTransfer (wilson4DInfiniteOS d hd))^[2*n] v‖ ≤ (18*c)^(2*n) * ‖v‖ := by
  obtain ⟨hl,hr⟩ := le_min_iff.mp hbc
  have hbc' : b ≤ c := by linarith
  have hw := small_window hb (hbc'.trans_lt hs)
  have hwc := small_window hc hs
  have hp := signal_pos hw (hbc'.trans_lt hs) n
  have ht : signal b n ≤ signal c (2*n) := by
    refine (signal_upper hw n).trans (le_trans ?_ (signal_lower hwc hs _))
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  obtain ⟨d,hd,he⟩ := tune hw hwc hbc' hn hp ht
  have hdw := small_window (hb.trans hd.1) (hd.2.trans_lt hs)
  refine ⟨d,hdw,hd.1,hd.2,hp,he,fun v hv => (wilson_norm hdw (2*n) hv).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_pos (by norm_num) hdw.1).le
    (by linarith [hd.2]) _) (norm_nonneg v)

end YMMassGap.Slab
end
