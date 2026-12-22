module

public import MassGap.Lattice.Slab.Step

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace
namespace YMMassGap.Slab

open Excitation

def Chain (N : ℕ) (c r : ℝ) (β : ℕ → ℝ) : Prop :=
  (∀ j ≤ N, 0 < β j ∧ β j ≤ c ∧ signal (β j) (2^j) = r) ∧
  ∀ j < N, β j < β (j+1)

theorem extend_chain {N : ℕ} {c r : ℝ} {β : ℕ → ℝ}
    (hc : 0 < c) (hs : c < betaStar) (hr : 0 < r)
    (h : Chain N c r β) (ht : r ≤ signal c (2^(N+1))) :
    ∃ γ, Chain (N+1) c r γ ∧ ∀ j ≤ N, γ j = β j := by
  obtain ⟨hb,hbc,hv⟩ := h.1 N le_rfl
  have hw := small_window hb (hbc.trans_lt hs)
  rw [pow_succ'] at ht
  obtain ⟨d,hd,he⟩ := tune hw (small_window hc hs) hbc
    (show 0 < 2^N by positivity) (hv.symm ▸ hr) (hv.symm ▸ ht)
  let γ := fun j => if j ≤ N then β j else d
  have agree (j) (hj : j ≤ N) : γ j = β j := ite_eq_left hj
  have last : γ (N+1) = d := ite_eq_right (by omega)
  refine ⟨γ, ⟨?_,?_⟩,agree⟩
  · intro j hj
    by_cases hle : j ≤ N
    · rw [agree _ hle]; exact h.1 j hle
    · rw [show j = N+1 by omega, last, pow_succ', he, hv]
      exact ⟨hb.trans hd.1,hd.2,rfl⟩
  · intro j hj
    by_cases hle : j < N
    · rw [agree j hle.le, agree (j+1) hle]
      exact h.2 j hle
    · rw [show j = N by omega, last, agree N le_rfl]
      exact hd.1

theorem finite_matching {b c : ℝ} (hb : 0 < b) (hbc : b ≤ c) (hs : c < betaStar)
    (N : ℕ) (ht : signal b 1 ≤ signal c (2^N)) :
    ∃ β, β 0 = b ∧ Chain N c (signal b 1) β := by
  have hc := hb.trans_le hbc
  have hp := signal_pos (small_window hb (hbc.trans_lt hs)) (hbc.trans_lt hs) 1
  induction N with
  | zero =>
    exact ⟨fun _ => b,rfl,fun j hj => by
      rw [show j = 0 by omega, pow_zero]; exact ⟨hb,hbc,rfl⟩,fun j hj => by omega⟩
  | succ k ih =>
    have loss := strict_loss (small_window hc hs) (n := 2^k) (by positivity)
      (signal_pos (small_window hc hs) hs _)
    have htk : signal b 1 ≤ signal c (2^k) :=
      ht.trans (by rw [pow_succ']; exact loss.le)
    obtain ⟨β,h0,chain⟩ := ih htk
    obtain ⟨γ,hg,he⟩ := extend_chain hc hs hp chain ht
    exact ⟨γ,(he 0 (Nat.zero_le _)).trans h0,hg⟩

theorem arbitrary_depth {c : ℝ} (hc : 0 < c) (hs : c < betaStar) (N : ℕ) :
    ∃ b, 0 < b ∧ 0 < signal b 1 ∧ ∃ β, β 0 = b ∧ Chain N c (signal b 1) β := by
  let b := min (c/2) (signal c (2^N)/18)
  have hcpos := signal_pos (small_window hc hs) hs (2^N)
  have hb : 0 < b := by unfold b; positivity
  have hbc : b ≤ c := (min_le_left _ _).trans (by linarith)
  have hw := small_window hb (hbc.trans_lt hs)
  refine ⟨b,hb,signal_pos hw (hbc.trans_lt hs) 1,finite_matching hb hbc hs N ?_⟩
  have hh : b ≤ signal c (2^N)/18 := min_le_right _ _
  exact (signal_upper hw 1).trans (by rw [pow_one]; linarith)

theorem depth_bound {N : ℕ} {β : ℕ → ℝ} {c r : ℝ} (hc : c < 1 / 72)
    (h : Chain N c r β) : r ≤ (1/4:ℝ)^(2^N) := by
  obtain ⟨hp,hu,he⟩ := h.1 N le_rfl
  exact he ▸ uniform_signal ⟨hp,hu.trans_lt hc⟩ (2^N)

theorem accumulated_error (N : ℕ) (β : ℕ → ℝ) (h : Window (β N)) :
    signal (β 0) 1 ≤ (1/4:ℝ)^(2^N) + ∑ j ∈ Finset.range N,
      |signal (β j) (2^j) - signal (β (j+1)) (2^(j+1))| := by
  let u := fun j => signal (β j) (2^j)
  have s : u 0 - u N = ∑ j ∈ Finset.range N, (u j - u (j+1)) := by
    exact (Finset.sum_range_sub' u N).symm
  have hl := s.le.trans (Finset.sum_le_sum (fun j _ => le_abs_self _))
  have hu : u N ≤ (1/4:ℝ)^(2^N) := uniform_signal h _
  change u 0 ≤ _ + ∑ j ∈ Finset.range N, |u j - u (j+1)|
  linarith only [hu,hl]

theorem no_infinite_match (β : ℕ → ℝ) (hw : ∀ j, Window (β j))
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ j in atTop, signal (β j) (2^j) < r := by
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/4 by norm_num) (by norm_num)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide))
  filter_upwards [hl.eventually (gt_mem_nhds hr)] with j hj
  exact (uniform_signal (hw j) _).trans_lt hj

end YMMassGap.Slab
end
