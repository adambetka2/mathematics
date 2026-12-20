module

public import gromov.update

@[expose] public section

/-! A single invariant for all derivative orders of the accumulated displacement. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Gromov.Targets Filter Metric Set Topology

namespace Gromov.Nash

variable {n q k j : ℕ} {F G H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {f : R n → F} {g : R n → G} {x : R n} {B C t : ℝ}

variable {m i d : ℕ} {S : Machine n q k} {c : Clock m}
  {X u : R n → R q} {g₀ : R n → Mat n}

def History (c : Clock m) (D : ℝ) (i : ℕ) (u : R n → R q) :=
  ∀ a j : ℕ, j ≤ a →
    Bound j u ((Ksmooth n q a).cost * D * (elapsed i / c.t 0) * c.prev i ^ (j-m))

variable {D : ℝ}

lemma history_zero (c : Clock m) (D : ℝ) :
    History c D 0 (0 : R n → R q) := by
  intro a j hj x
  simp

lemma History.next {V : R n → R q} (hu : History c D i u) (hs : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ V) (hc : HasCompactSupport V)
    (hD : 0 ≤ D) (h : Bound 0 V (D / c.t i ^ power m)) :
    History c D (i+1) (u + c.update i V) := by
  intro a j hj
  have he := c.update_high hv hc hD h (by unfold power; omega) hj
  refine ((hu a j hj).add he hs (smooth_reg hv _ _)).mono ?_
  rw [elapsed_next,add_div,mul_add,add_mul,c.prev_next]
  have hK := zero_le_one.trans (Ksmooth n q a).pos
  have hi := elapsed_nonneg i
  have hp := c.pos 0
  have hr := zero_le_one.trans (c.prev_one i)
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hr (c.prev_le i) _) (by positivity)) _

lemma History.low (hu : History c D i u) (hD : 0 ≤ D) {δ : ℝ}
    (hd : 0 < δ) (h0 : (Ksmooth n q m).cost * D * 2 / δ ≤ c.t 0) :
    Small m u δ := by
  refine small_iff.mpr fun j hj => (hu m j hj).mono ?_
  rw [Nat.sub_eq_zero_of_le hj,pow_zero,mul_one,← mul_div_assoc,div_le_iff₀ (c.pos _),mul_comm δ]
  exact (mul_le_mul_of_nonneg_left (elapsed_lt i).le
    (mul_nonneg (zero_le_one.trans (Ksmooth n q m).pos) hD)).trans ((div_le_iff₀ hd).mp h0)

def ceiling (n q a : ℕ) (D : ℝ) := (Ksmooth n q a).cost * D * 2

lemma ceiling_nn (n q a : ℕ) (hD : 0 ≤ D) : 0 ≤ ceiling n q a D :=
  mul_nonneg (mul_nonneg (zero_le_one.trans (Ksmooth n q a).pos) hD) (by norm_num)

lemma History.high (hu : History c D i u) (hD : 0 ≤ D) (hm : k+1 ≤ m)
    (x : R n) (j : ℕ) : Growth (k+1) j u x (ceiling n q (k+1+j) D) (c.prev i) := by
  intro l hl
  have hp := elapsed_nonneg i
  have hC := zero_le_one.trans (Ksmooth n q (k+1+j)).pos
  have hD' := c.pos 0
  have hr := c.prev_one i
  refine (hu _ l hl x).trans ?_
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left ((div_le_self hp (c.one 0)).trans (elapsed_lt i).le)
      (mul_nonneg hC hD))
    (pow_le_pow_right₀ hr (by omega)) (pow_nonneg (zero_le_one.trans hr) _)
    (ceiling_nn n q _ hD)

def zone (K : Set (R n)) (δ : ℝ) (i : ℕ) := cthickening (δ * elapsed i) K

def Off (K : Set (R n)) (f : R n → F) := ∀ x ∉ K, f x = 0

omit [NormedSpace ℝ F] in
lemma Off.near {K : Set (R n)} (hf : Off K f) (hK : IsClosed K) (hx : x ∉ K) :
    f =ᶠ[𝓝 x] 0 := by
  filter_upwards [hK.isOpen_compl.eventually_mem hx] with y hy
  exact hf y hy

omit [NormedSpace ℝ F] in
lemma Off.compact {K : Set (R n)} (hf : Off K f) (hK : IsCompact K) : HasCompactSupport f :=
  exists_compact_iff_hasCompactSupport.mp ⟨K,hK,hf⟩

lemma Off.next {K : Set (R n)} {δ : ℝ} {V : R n → R q} (hu : Off (zone K δ i) u)
    (hv : Off (zone K δ i) V) (hd : 0 < δ) (ht : 2^start m / δ ≤ c.t 0) :
    Off (zone K δ (i+1)) (u + c.update i V) := by
  intro x hx
  have hz : ∀ y, dist y x ≤ (passes m i : ℝ) / c.t i → y ∉ zone K δ i := by
    intro y hy he
    apply hx
    have hh := closedBall_subset_cthickening he (δ * decay i)
      (mem_closedBall.mpr (by rw [dist_comm]; exact hy.trans (c.travel hd ht i)) :
        x ∈ closedBall y (δ * decay i))
    unfold zone at *
    rw [elapsed_next,add_comm (elapsed i),mul_add]
    exact cthickening_cthickening_subset (mul_nonneg hd.le (decay_pos i).le)
      (mul_nonneg hd.le (elapsed_nonneg i)) K hh
  have h0 := c.pos i
  rw [Pi.add_apply,hu x (hz x (by rw [dist_self]; positivity)),zero_add]
  exact smooth_local h0 _ x (fun y hy => hv y (hz y hy))

end Gromov.Nash
end
