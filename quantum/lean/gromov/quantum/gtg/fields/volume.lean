module

public import gromov.quantum.gtg.evolution.transfer
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Real
namespace Gromov.Quantum.GTG.Fields.Volume

open Evolution.Slab

variable {Λ S : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype S]

/-- Independent sites, all updated by the same one-site kernel. -/
def product (k : S → S → ℝ) (x y : Λ → S) : ℝ := ∏ i, k (x i) (y i)

/-- Bhattacharyya overlap of two probability vectors. -/
def overlap (p q : S → ℝ) : ℝ := ∑ s, √(p s * q s)

theorem overlap_nonneg (p q : S → ℝ) : 0 ≤ overlap p q := sum_nonneg fun _ _ => sqrt_nonneg _

theorem overlap_lt {p q : S → ℝ} (hp : ∀ s, 0 ≤ p s) (hq : ∀ s, 0 ≤ q s)
    (sp : ∑ s, p s = 1) (sq : ∑ s, q s = 1) (ne : p ≠ q) : overlap p q < 1 := by
  obtain ⟨s,hs⟩ := Function.ne_iff.mp ne
  have pos : 0 < ∑ s, (√(p s)-√(q s))^2 := by
    refine sum_pos' (fun _ _ => sq_nonneg _) ⟨s,mem_univ _,sq_pos_of_ne_zero ?_⟩
    intro h
    exact hs ((sqrt_inj (hp s) (hq s)).mp (sub_eq_zero.mp h))
  have e : ∑ s, (√(p s)-√(q s))^2 = 2-2*overlap p q := by
    have h (s : S) : (√(p s)-√(q s))^2 = p s+q s-2*√(p s*q s) := by
      rw [sub_sq, sq_sqrt (hp s), sq_sqrt (hq s), sqrt_mul (hp s)]
      ring
    simp_rw [h]
    rw [sum_sub_distrib, sum_add_distrib, sp, sq, ← mul_sum]
    unfold overlap
    ring
  linarith

theorem sum_product (f : Λ → S → ℝ) : ∑ y : Λ → S, ∏ i, f i (y i) = ∏ i, ∑ s, f i s := by
  rw [prod_univ_sum, Fintype.piFinset_univ]

/-- No contraction constant for bounded global readings survives large volume,
even though the sites never interact. -/
theorem nogo {k : S → S → ℝ} (pos : ∀ s t, 0 ≤ k s t) (one : ∀ s, ∑ t, k s t = 1) (a b : S)
    {c : ℝ} (h : ∀ f : (Λ → S) → ℝ, (∀ y, 0 ≤ f y ∧ f y ≤ 1) →
      ∀ x z, |push (product k) f x - push (product k) f z| ≤ c) :
    1 - overlap (k a) (k b)^Fintype.card Λ ≤ c := by
  classical
  let P := fun y : Λ → S => ∏ i, k a (y i)
  let Q := fun y : Λ → S => ∏ i, k b (y i)
  have hP (y : Λ → S) : 0 ≤ P y := prod_nonneg fun _ _ => pos _ _
  have hQ (y : Λ → S) : 0 ≤ Q y := prod_nonneg fun _ _ => pos _ _
  let f := fun y : Λ → S => if Q y ≤ P y then (1:ℝ) else 0
  have hf := h f (fun y => by unfold f; split_ifs <;> norm_num) (fun _ => a) (fun _ => b)
  have diff : push (product k) f (fun _ => a) - push (product k) f (fun _ => b) =
      ∑ y, (P y-Q y)*f y := by
    unfold push
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun y _ => (sub_mul _ _ _).symm
  have point (y : Λ → S) : P y-√(P y*Q y) ≤ (P y-Q y)*f y := by
    unfold f
    split_ifs with hy
    · have : Q y ≤ √(P y*Q y) := le_sqrt_of_sq_le (by nlinarith only [hQ y,hy])
      linarith
    · have : P y ≤ √(P y*Q y) := le_sqrt_of_sq_le (by nlinarith only [hP y,not_le.mp hy])
      linarith
  have total : ∑ y, P y = 1 := by
    unfold P
    rw [sum_product (fun _ s => k a s)]
    simp [one]
  have root : ∑ y, √(P y*Q y) = overlap (k a) (k b)^Fintype.card Λ := by
    have e (y : Λ → S) : √(P y*Q y) = ∏ i, √(k a (y i)*k b (y i)) := by
      unfold P Q
      rw [← prod_mul_distrib, sqrt_prod _ fun i _ => mul_nonneg (pos _ _) (pos _ _)]
    simp_rw [e]
    rw [sum_product (fun _ s => √(k a s*k b s)), prod_const, card_univ]
    rfl
  calc
    _ = ∑ y, (P y-√(P y*Q y)) := by rw [sum_sub_distrib, total, root]
    _ ≤ ∑ y, (P y-Q y)*f y := sum_le_sum fun y _ => point y
    _ ≤ |push (product k) f (fun _ => a) - push (product k) f (fun _ => b)| := by
      rw [diff]
      exact le_abs_self _
    _ ≤ c := hf

/-- A reading at one site evolves by the one-site kernel in every volume. -/
theorem site {k : S → S → ℝ} (one : ∀ s, ∑ t, k s t = 1) (i : Λ) (g : S → ℝ) (x : Λ → S) :
    push (product k) (fun y => g (y i)) x = push k g (x i) := by
  have e (y : Λ → S) : product k x y * g (y i) =
      ∏ j, k (x j) (y j) * (if j = i then g (y j) else 1) := by
    rw [prod_mul_distrib, prod_ite_eq' univ i, ite_eq_left (mem_univ i)]
    rfl
  unfold push
  simp_rw [e]
  rw [sum_product (fun j s => k (x j) s * (if j = i then g s else 1)),
    ← mul_prod_erase univ _ (mem_univ i)]
  rw [prod_eq_one, mul_one]
  · simp
  · intro j hj
    simp [ne_of_mem_erase hj, one]

theorem site_iterate {k : S → S → ℝ} (one : ∀ s, ∑ t, k s t = 1) (i : Λ) (g : S → ℝ) (n : ℕ) :
    (push (product k))^[n] (fun y : Λ → S => g (y i)) = fun x => (push k)^[n] g (x i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x
    rw [site one i, Function.iterate_succ_apply']

theorem push_one {k : S → S → ℝ} (one : ∀ s, ∑ t, k s t = 1) (n : ℕ) :
    (push k)^[n] (fun _ => 1) = fun _ => 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x
    simp [push, one]

/-- Local readings lose their boundary memory at a rate that is the same in every volume. -/
theorem uniform [Nonempty S] {k : S → S → ℝ} {α : ℝ} (hα : 0 < α) (lo : ∀ s t, α ≤ k s t)
    (one : ∀ s, ∑ t, k s t = 1) (i : Λ) {g : S → ℝ} {a b : ℝ} (hg : ∀ s, a ≤ g s ∧ g s ≤ b)
    (n : ℕ) (x z : Λ → S) :
    |(push (product k))^[n] (fun y => g (y i)) x - (push (product k))^[n] (fun y => g (y i)) z| ≤
      (1-α)^n*(b-a) := by
  have hi (s t : S) : k s t ≤ 1 := (single_le_sum (f := k s)
    (fun t _ => hα.le.trans (lo s t)) (mem_univ t)).trans_eq (one s)
  obtain ⟨_,l,r,he,hr⟩ := squeeze lo hi hα (fun _ => 1) g (fun _ => one_pos)
    (a := a) (b := b) (fun y => by simpa using hg y) n
  simp only [push_one one, mul_one] at hr
  rw [site_iterate one i]
  rw [← he]
  exact abs_le.mpr ⟨by linarith [(hr (x i)).1,(hr (z i)).2],by linarith [(hr (x i)).2,(hr (z i)).1]⟩

/-- For any proposed global constant below one some volume already violates it. -/
theorem eventually {k : S → S → ℝ} (pos : ∀ s t, 0 ≤ k s t) (one : ∀ s, ∑ t, k s t = 1)
    {a b : S} (ne : k a ≠ k b) {c : ℝ} (hc : c < 1) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∃ f : (Fin n → S) → ℝ, (∀ y, 0 ≤ f y ∧ f y ≤ 1) ∧
      ∃ x z, c < |push (product k) f x - push (product k) f z| := by
  have hl := overlap_lt (pos a) (pos b) (one a) (one b) ne
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hc) hl
  refine ⟨N,fun n hn => ?_⟩
  by_contra! h
  have := nogo (Λ := Fin n) pos one a b h
  rw [Fintype.card_fin] at this
  have mono := pow_le_pow_of_le_one (overlap_nonneg (k a) (k b)) hl.le hn
  linarith

end Gromov.Quantum.GTG.Fields.Volume
