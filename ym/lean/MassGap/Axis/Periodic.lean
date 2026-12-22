module

public import MassGap.Axis.Rows
public import Mathlib.Order.Filter.Curry

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Finset
namespace YMMassGap.Axis

def refinement : Filter (ℕ × ℕ) := (atTop : Filter ℕ).curry atTop

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Periodic (V : E →L[ℝ] E) (t : ℕ × ℕ → ℝ) where
  Label : Type*
  v : Label → E
  dense : DenseRange v
  symm : ∀ a b, inner ℝ (V a) b = inner ℝ a (V b)
  nonneg : ∀ᶠ q in refinement, 0 ≤ t q
  spectator : ∀ i, ∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ, 0 < n →
    ∃ a : ℕ × ℕ → ℝ, Tendsto a refinement (𝓝 (‖V^[n] (v i)‖^2)) ∧
      ∀ᶠ q in refinement, a q ≤ c * t q^(2*n)

variable {V : E →L[ℝ] E} {t : ℕ × ℕ → ℝ} (D : Periodic V t)
include D

theorem Periodic.bound {d : ℝ} (hd : ∃ᶠ q in refinement, t q ≤ d) : ‖V‖ ≤ d := by
  have he := hd.and_eventually D.nonneg
  obtain ⟨_,h₁,h₂⟩ := he.exists
  have hpos := h₂.trans h₁
  apply V.opNorm_le_bound hpos
  intro x
  apply D.dense.induction_on x (p := fun y => ‖V y‖ ≤ d * ‖y‖)
    (isClosed_le V.continuous.norm (continuous_const.mul continuous_norm))
  intro i
  obtain ⟨c,hc,hs⟩ := D.spectator i
  apply of_moments D.symm hpos (c := c^2)
  apply Filter.Eventually.frequently
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨a,ha,hu⟩ := hs n hn
  have hl : ‖V^[n] (D.v i)‖^2 ≤ c * d^(2*n) :=
    le_of_tendsto_of_frequently ha ((he.and_eventually hu).mono fun q hq =>
      hq.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.1.2 hq.1.1 _) hc))
  have hh := pow_le_pow_left₀ (sq_nonneg _) hl 2
  rw [mul_pow,← pow_mul,← pow_mul,show 2*n*2 = 4*n by omega] at hh
  exact hh

theorem Periodic.lower (ε : ℝ) (hε : 0 < ε) : ∀ᶠ q in refinement, ‖V‖ - ε < t q := by
  by_contra hn
  have h := D.bound ((not_eventually.mp hn).mono (fun _ he => le_of_not_gt he))
  linarith

omit D in
theorem prefix_bound {W : ℕ → E →L[ℝ] E} {f : ℕ → ℕ × ℕ → ℝ}
    (P : ∀ j, Periodic (W j) (f j)) {n : ℕ} {c : ℝ}
    (hc : ∃ᶠ q in refinement, ∑ j ∈ range n, f j q ≤ c) :
    ∑ j ∈ range n, ‖W j‖ ≤ c := by
  by_contra! h
  let ε := ((∑ j ∈ range n, ‖W j‖) - c) / (n+1:ℝ)
  have he : 0 < ε := div_pos (sub_pos.mpr h) (by positivity)
  have ha : ∀ᶠ q in refinement, ∀ j ∈ range n, ‖W j‖ - ε < f j q :=
    (eventually_all_finset _).mpr fun j _ => (P j).lower ε he
  obtain ⟨q,hq,hl⟩ := (hc.and_eventually ha).exists
  have hh := (sum_le_sum (s := range n) fun j hj => (hl j hj).le).trans hq
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hh
  have heq : ε * (n+1:ℝ) = (∑ j ∈ range n, ‖W j‖) - c :=
    div_mul_cancel₀ _ (by positivity)
  linarith only [hh,he,heq]

def CutoffMean (f : ℕ → ℕ × ℕ → ℝ) : Prop :=
  ∃ᶠ n : ℕ in atTop, ∃ᶠ r : ℕ in atTop, ∃ᶠ m : ℕ in atTop,
    ∑ j ∈ range n, f j (r,m) ≤ (n:ℝ) / 10^25

omit D in
theorem cutoff_mean {W : ℕ → E →L[ℝ] E} {f : ℕ → ℕ × ℕ → ℝ} {u : ℕ → ℝ}
    (P : ∀ j, Periodic (W j) (f j)) (dom : ∀ j, u j ≤ ‖W j‖) (hm : CutoffMean f) :
    SmallMean u := by
  unfold SmallMean
  unfold CutoffMean at hm
  refine hm.mono fun n hn => (sum_le_sum (fun j _ => dom j)).trans (prefix_bound P ?_)
  exact (frequently_curry_iff _).mpr hn

end YMMassGap.Axis
