module

public import ym_mass_gap.angular.sum

/-! The interaction order counts *distinct* links in a term. It is
independent of how many terms are superposed and of their angular bandwidth. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Real MeasureTheory Finset
namespace YMMassGap.Angular
open MasterAssembly.SU2SchwingerDyson Holonomy
variable {L T : ℕ} [NeZero L] [NeZero T]
variable {F G : Config4 L T → ℝ} {e : Link4 L T} {b : ℝ}

variable {s r : Finset (Link4 L T)} {g : Link4 L T → SU2} {d : ℕ}

/-- Vanishing of all mixed differences in d+1 distinct selected links.
No restriction is imposed in the remaining links. -/
def OrderAtMost : ℕ → Finset (Link4 L T) → (Config4 L T → ℝ) → Prop
  | 0, s, F => ∀ e ∈ s, Blind e F
  | d+1, s, F => ∀ e ∈ s, ∀ h, OrderAtMost d (s.erase e) (diff e h F)

omit [NeZero L] [NeZero T] in
lemma OrderAtMost.subset (hf : OrderAtMost d s F) (hr : r ⊆ s) :
    OrderAtMost d r F := by
  induction d generalizing F r s with
  | zero =>
    rw [OrderAtMost] at hf ⊢
    exact fun e he => hf e (hr he)
  | succ d ih =>
    rw [OrderAtMost] at hf ⊢
    exact fun e he h => ih (hf e (hr he) h) (erase_subset_erase e hr)

omit [NeZero L] [NeZero T] in
lemma OrderAtMost.add (hf : OrderAtMost d s F) (hg : OrderAtMost d s G) :
    OrderAtMost d s (fun U => F U + G U) := by
  induction d generalizing F G s with
  | zero =>
    rw [OrderAtMost] at hf hg ⊢
    exact fun e he h U => by simp only [hf e he h U,hg e he h U]
  | succ d ih =>
    rw [OrderAtMost] at hf hg ⊢
    intro e he h
    rw [show diff e h (fun U => F U + G U) = (fun U => diff e h F U + diff e h G U)
      from funext fun U => by unfold diff; ring]
    exact ih (hf e he h) (hg e he h)

omit [NeZero L] [NeZero T] in
lemma order_zero (d : ℕ) (s : Finset (Link4 L T)) : OrderAtMost d s (fun _ => 0) := by
  induction d generalizing s with
  | zero => rw [OrderAtMost]; exact fun _ _ _ _ => rfl
  | succ d ih =>
    rw [OrderAtMost]
    intro e _ h
    rw [show diff e h (fun _ => 0) = (fun _ => 0) from funext fun _ => sub_self _]
    exact ih (s.erase e)

omit [NeZero L] [NeZero T] in
lemma order_support (hr : r.card ≤ d) (hf : ∀ e ∈ s, e ∉ r → Blind e F) :
    OrderAtMost d s F := by
  induction d generalizing s F r with
  | zero =>
    have er := card_eq_zero.mp (Nat.eq_zero_of_le_zero hr)
    rw [OrderAtMost]
    exact fun e he => hf e he (by simp [er])
  | succ d ih =>
    rw [OrderAtMost]
    intro e he h
    by_cases er : e ∈ r
    · apply ih (r:=r.erase e) (by rw [card_erase_of_mem er]; omega)
      intro j hj nj u U
      obtain ⟨ne,js⟩ := mem_erase.mp hj
      have bj := hf j js (fun jr => nj (mem_erase.mpr ⟨ne,jr⟩))
      simp only [diff,commute (Ne.symm ne) h u U,bj _ _]
    · have eq : diff e h F = fun _ => 0 := by
        funext U
        rw [diff,hf e he er h U,sub_self]
      rw [eq]
      exact order_zero _ _

omit [NeZero L] [NeZero T] in
theorem order_sum {ι : Type*} (I : Finset ι) (H : ι → Config4 L T → ℝ)
    (hH : ∀ j ∈ I, ∃ r : Finset (Link4 L T), r.card ≤ d ∧ ∀ e ∈ s, e ∉ r → Blind e (H j)) :
    OrderAtMost d s (fun U => ∑ j ∈ I, H j U) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [sum_empty]; exact order_zero d s
  | @insert j I hj ih =>
    obtain ⟨r,hr,hf⟩ := hH j (mem_insert_self _ _)
    simp only [sum_insert hj]
    exact (order_support hr hf).add (ih fun l hl => hH l (mem_insert_of_mem hl))

/-- Uniform in the number of selected links, their separation in lattice
units, and the number of terms contributing to F. -/
theorem Separate.aggregate (hs : Separate s) (hL : 2 ≤ L) (hT : 2 ≤ T) (hb : 0 ≤ b)
    {a : ℝ} (ha : 0 ≤ a) (hc : ∀ e ∈ s, 2 * (1 - SU2.normTrace (g e)) ≤ a^2)
    (hf : Observable F) (hg : Observable G) (out : ∀ e ∈ s, Blind e G)
    (h : OrderAtMost d s F) :
    total b s g F ≤ (4 * exp (6*a*b)) * d * error b F G := by
  induction d generalizing F G s with
  | zero =>
    rw [OrderAtMost] at h
    have eq (e : Link4 L T) (he : e ∈ s) : response b e (g e) F = 0 := by
      unfold response error
      simp only [h e he _ _,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),Holonomy.expect_const]
    rw [total,sum_eq_zero eq,Nat.cast_zero,mul_zero,zero_mul]
  | succ d ih =>
    let c := 4 * exp (6*a*b)
    have mix : mixed b s g F ≤ c * d * total b s g F := by
      rw [OrderAtMost] at h
      unfold mixed total
      rw [mul_sum]
      apply sum_le_sum
      intro e he
      have sub := erase_subset e s
      have w := ih (G:=fun _ => 0) (hs.subset sub) (fun j hj => hc j (sub hj))
        (diff_obs e (g e) hf) (.const 0) (fun _ _ _ _ => rfl) (h e he (g e))
      have eq : error b (diff e (g e) F) (fun _ => 0) = response b e (g e) F :=
        by simp [error,diff,response]
      rw [eq] at w
      exact w
    have bound := hs.mixed_bound hL hT hb ha hc hf hg out
    have all : total b s g F ^ 2 ≤ (c * (d+1) * error b F G) * total b s g F := by
      refine bound.trans ?_
      calc
        _ ≤ error b F G * (c * total b s g F + c * d * total b s g F) :=
          mul_le_mul_of_nonneg_left (add_le_add_right mix _) (error_nonneg b F G)
        _ = _ := by ring
    rw [Nat.cast_succ]
    by_cases pos : 0 < total b s g F
    · rw [sq] at all
      exact le_of_mul_le_mul_right all pos
    · exact (le_of_not_gt pos).trans (mul_nonneg (by positivity) (error_nonneg b F G))

end YMMassGap.Angular
