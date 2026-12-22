module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace YMMassGap.VolumeGap.LocalGap

structure HeatBath (E V : Type*) [AddCommGroup V] [Module ℝ V] where
  form : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  symm : ∀ x y, form x y = form y x
  nonneg : ∀ x, 0 ≤ form x x
  one : V
  form_one : form one one = 1
  avg : E → V →ₗ[ℝ] V
  avg_symm : ∀ e x y, form (avg e x) y = form x (avg e y)
  avg_idem : ∀ e x, avg e (avg e x) = avg e x
  avg_one : ∀ e, avg e one = one

namespace HeatBath

variable {E V C : Type*} [AddCommGroup V] [Module ℝ V] (B : HeatBath E V)

def rest (e : E) : V →ₗ[ℝ] V := LinearMap.id - B.avg e

def energy (e : E) (x : V) : ℝ := B.form (B.rest e x) (B.rest e x)

lemma rest_apply (e : E) (x : V) : B.rest e x = x - B.avg e x := rfl

lemma energy_nonneg (e : E) (x : V) : 0 ≤ B.energy e x := B.nonneg _

lemma rest_symm (e : E) (x y : V) : B.form (B.rest e x) y = B.form x (B.rest e y) := by
  simp only [rest_apply, map_sub, LinearMap.sub_apply, B.avg_symm]

lemma rest_idem (e : E) (x : V) : B.rest e (B.rest e x) = B.rest e x := by
  simp only [rest_apply, map_sub, B.avg_idem, sub_self, sub_zero]

lemma rest_one (e : E) : B.rest e B.one = 0 := by rw [rest_apply, B.avg_one, sub_self]

lemma form_rest (e : E) (x y : V) : B.form (B.rest e x) y = B.form (B.rest e x) (B.rest e y) := by
  rw [← B.rest_symm, B.rest_idem]

lemma two_mul_le (x y : V) : 2 * |B.form x y| ≤ B.form x x + B.form y y := by
  have h1 := B.nonneg (x - y)
  have h2 := B.nonneg (x + y)
  simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, B.symm y x] at h1 h2
  rcases abs_cases (B.form x y) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

lemma sq_le (x y : V) : B.form x y ^ 2 ≤ B.form x x * B.form y y := by
  have key : ∀ t : ℝ, 0 ≤ B.form y y * (t * t) + 2 * B.form x y * t + B.form x x := fun t => by
    have h := B.nonneg (x + t • y)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      B.symm y x] at h
    linarith
  have h := discrim_le_zero key
  unfold discrim at h
  nlinarith

lemma abs_le (x y : V) : |B.form x y| ≤ √(B.form x x) * √(B.form y y) := by
  rw [← Real.sqrt_mul (B.nonneg x)]
  exact Real.abs_le_sqrt (B.sq_le x y)

lemma energy_le (e : E) (x : V) : B.energy e x ≤ B.form x x := by
  have h : B.form x x = B.energy e x + B.form (B.avg e x) (B.avg e x) := by
    have h1 : B.form (B.avg e x) (B.avg e x) = B.form (B.avg e x) x := by
      rw [← B.avg_symm, B.avg_idem]
    have h2 : B.energy e x = B.form (B.rest e x) x := (B.form_rest e x x).symm
    rw [h1, h2, rest_apply, map_sub, LinearMap.sub_apply]
    ring
  linarith [B.nonneg (B.avg e x)]

lemma avg_contracts (e : E) (x : V) : B.form (B.avg e x) (B.avg e x) ≤ B.form x x := by
  have h1 : B.form (B.avg e x) (B.avg e x) = B.form (B.avg e x) x := by
    rw [← B.avg_symm, B.avg_idem]
  have h2 : B.energy e x = B.form (B.rest e x) x := (B.form_rest e x x).symm
  have h3 := B.energy_nonneg e x
  rw [h2, rest_apply, map_sub, LinearMap.sub_apply] at h3
  linarith

lemma rest_pair_nonneg {e f : E} (comm : ∀ x, B.avg e (B.avg f x) = B.avg f (B.avg e x)) (x : V) :
    0 ≤ B.form (B.rest e x) (B.rest f x) := by
  have swap : B.rest e (B.rest f x) = B.rest f (B.rest e x) := by
    simp only [rest_apply, map_sub, comm]
    abel
  have h : B.form (B.rest e (B.rest f x)) (B.rest e (B.rest f x)) =
      B.form (B.rest e x) (B.rest f x) := by
    rw [← B.form_rest e, swap, ← B.form_rest f, B.rest_symm f]
  rw [← h]
  exact B.nonneg _

variable [Fintype E]

def gen : V →ₗ[ℝ] V := ∑ e, B.rest e

lemma gen_apply (x : V) : B.gen x = ∑ e, B.rest e x := by simp [gen]

lemma form_gen (x y : V) : B.form (B.gen x) y = ∑ e, B.form (B.rest e x) (B.rest e y) := by
  rw [gen_apply, map_sum, LinearMap.sum_apply]
  exact sum_congr rfl fun e _ => B.form_rest e x y

lemma form_sum_le (z : E → V) :
    B.form (∑ e, z e) (∑ e, z e) ≤ Fintype.card E * ∑ e, B.form (z e) (z e) := by
  have h : B.form (∑ e, z e) (∑ e, z e) = ∑ e, ∑ f, B.form (z e) (z f) := by
    rw [map_sum B.form, LinearMap.sum_apply]
    exact sum_congr rfl fun e _ => map_sum _ _ _
  rw [h]
  calc ∑ e, ∑ f, B.form (z e) (z f)
      ≤ ∑ e, ∑ f, (B.form (z e) (z e) + B.form (z f) (z f)) / 2 :=
        sum_le_sum fun e _ => sum_le_sum fun f _ => by
          linarith [B.two_mul_le (z e) (z f), le_abs_self (B.form (z e) (z f))]
    _ = Fintype.card E * ∑ e, B.form (z e) (z e) := by
        simp only [add_div, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum,
          ← sum_div]
        ring

lemma form_gen_one (x : V) : B.form (B.gen x) B.one = 0 := by
  rw [B.form_gen]
  exact sum_eq_zero fun e _ => by rw [B.rest_one, map_zero]

theorem energy_le_of_gap {γ : ℝ} (hγ : 0 < γ)
    (gap : ∀ x, γ * (B.form x x - B.form x B.one ^ 2) ≤ ∑ e, B.energy e x) (x : V) :
    γ * ∑ e, B.energy e x ≤ B.form (B.gen x) (B.gen x) := by
  set D := ∑ e, B.energy e x
  have hD : 0 ≤ D := sum_nonneg fun e _ => B.energy_nonneg e x
  set m := B.form x B.one
  have e1 : D = B.form (B.gen x) (x - m • B.one) := by
    rw [map_sub, map_smul, B.form_gen_one, smul_zero, sub_zero, B.form_gen]
    rfl
  have e2 : B.form (x - m • B.one) (x - m • B.one) = B.form x x - m ^ 2 := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, B.form_one,
      B.symm B.one x]
    ring
  have h1 := B.sq_le (B.gen x) (x - m • B.one)
  rw [← e1, e2] at h1
  have h2 := gap x
  rcases hD.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact B.nonneg _
  · have h3 : γ * D ^ 2 ≤ B.form (B.gen x) (B.gen x) * D := by
      calc γ * D ^ 2 ≤ γ * (B.form (B.gen x) (B.gen x) * (B.form x x - m ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 hγ.le
        _ = B.form (B.gen x) (B.gen x) * (γ * (B.form x x - m ^ 2)) := by ring
        _ ≤ B.form (B.gen x) (B.gen x) * D := mul_le_mul_of_nonneg_left h2 (B.nonneg _)
    refine le_of_mul_le_mul_right ?_ h0
    calc γ * D * D = γ * D ^ 2 := by ring
      _ ≤ _ := h3

lemma form_gen_gen [DecidableEq E] (x : V) : B.form (B.gen x) (B.gen x) =
    ∑ e, B.energy e x + ∑ e, ∑ f ∈ univ.erase e, B.form (B.rest e x) (B.rest f x) := by
  rw [B.form_gen, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [← B.form_rest, gen_apply, map_sum, ← add_sum_erase _ _ (mem_univ e)]
  rfl

section Cells

variable [DecidableEq E] [Fintype C]

structure Shares (cell : C → Finset E) (share : C → E → E → ℝ) (loss : C → E → ℝ) (κ A : ℝ) (k : ℕ) :
    Prop where
  share_nonneg : ∀ c e f, 0 ≤ share c e f
  loss_nonneg : ∀ c e, 0 ≤ loss c e
  inside : ∀ c e f, share c e f ≠ 0 → e ∈ cell c ∧ f ∈ cell c
  loss_inside : ∀ c e, loss c e ≠ 0 → e ∈ cell c
  row : ∀ c e, ∑ f ∈ univ.erase e, share c e f ≤ A
  col : ∀ c f, ∑ e ∈ univ.erase f, share c e f ≤ A
  total : ∀ e, ∑ c, loss c e ≤ κ
  degree : ∀ e, (univ.filter fun c => e ∈ cell c).card ≤ k
  pairs : ∀ e f, e ≠ f → ∑ c, share c e f = 1 ∨
    (∑ c, share c e f ≤ 1 ∧ ∀ x, 0 ≤ B.form (B.rest e x) (B.rest f x))
  local_gap : ∀ c x, -∑ e, loss c e * B.energy e x ≤
    ∑ e, ∑ f ∈ univ.erase e, share c e f * B.form (B.rest e x) (B.rest f x)

variable {B}

omit [Fintype C] in
lemma erase_swap (g : E → E → ℝ) :
    ∑ e, ∑ f ∈ univ.erase e, g e f = ∑ f, ∑ e ∈ univ.erase f, g e f :=
  sum_comm' fun e f => by simp only [mem_univ, mem_erase, ne_eq, and_true, true_and]; tauto

theorem shared_gap {cell : C → Finset E} {share : C → E → E → ℝ} {loss : C → E → ℝ} {κ A : ℝ} {k : ℕ}
    (h : B.Shares cell share loss κ A k) {w : E → ℝ} {v : C → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hA : 0 ≤ A) (hw : ∀ e, 0 ≤ w e) (hv : ∀ c, 0 ≤ v c)
    (lo : ∀ c, ∀ e ∈ cell c, v c ≤ w e) (hi : ∀ c, ∀ e ∈ cell c, w e ≤ (1 + s) * v c) (x : V) :
    (1 - κ - k * A * s) * ∑ e, w e * B.energy e x ≤ ∑ e, w e * B.form (B.rest e x) (B.gen x) := by
  set a : E → E → ℝ := fun e f => B.form (B.rest e x) (B.rest f x)
  set q : E → ℝ := fun e => B.energy e x
  have hq : ∀ e, 0 ≤ q e := fun e => B.energy_nonneg e x
  have expand : ∑ e, w e * B.form (B.rest e x) (B.gen x) =
      ∑ e, w e * q e + ∑ e, ∑ f ∈ univ.erase e, w e * a e f := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    rw [gen_apply, map_sum, ← add_sum_erase _ _ (mem_univ e), mul_add, mul_sum]
    rfl
  have pair : ∑ c, ∑ e, ∑ f ∈ univ.erase e, w e * (share c e f * a e f) ≤
      ∑ e, ∑ f ∈ univ.erase e, w e * a e f := by
    rw [sum_comm]
    refine sum_le_sum fun e _ => ?_
    rw [sum_comm]
    refine sum_le_sum fun f hf => ?_
    have e1 : ∑ c, w e * (share c e f * a e f) = (∑ c, share c e f) * (w e * a e f) := by
      rw [sum_mul]
      exact sum_congr rfl fun c _ => by ring
    rw [e1]
    rcases h.pairs e f (ne_of_mem_erase hf).symm with eq | ⟨le, pos⟩
    · rw [eq, one_mul]
    · exact mul_le_of_le_one_left (mul_nonneg (hw e) (pos x)) le
  have cellwise : ∀ c, -(∑ e, w e * (loss c e * q e) + s * A * ∑ e ∈ cell c, w e * q e) ≤
      ∑ e, ∑ f ∈ univ.erase e, w e * (share c e f * a e f) := by
    intro c
    have split : ∑ e, ∑ f ∈ univ.erase e, w e * (share c e f * a e f) =
        v c * ∑ e, ∑ f ∈ univ.erase e, share c e f * a e f +
          ∑ e, ∑ f ∈ univ.erase e, (w e - v c) * (share c e f * a e f) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun e _ => ?_
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun f _ => by ring
    have main := mul_le_mul_of_nonneg_left (h.local_gap c x) (hv c)
    have grow : v c * ∑ e, loss c e * q e ≤ ∑ e, w e * (loss c e * q e) := by
      rw [mul_sum]
      refine sum_le_sum fun e _ => ?_
      by_cases he : e ∈ cell c
      · exact mul_le_mul_of_nonneg_right (lo c e he) (mul_nonneg (h.loss_nonneg c e) (hq e))
      · rw [not_not.mp fun hne => he (h.loss_inside c e hne)]
        simp
    have half1 : ∑ e, ∑ f ∈ univ.erase e, share c e f * q e ≤ A * ∑ e ∈ cell c, q e := by
      calc ∑ e, ∑ f ∈ univ.erase e, share c e f * q e
          = ∑ e ∈ cell c, ∑ f ∈ univ.erase e, share c e f * q e := by
            refine (sum_subset (subset_univ _) fun e _ he => ?_).symm
            exact sum_eq_zero fun f _ => by
              rw [not_not.mp fun hne => he (h.inside c e f hne).1, zero_mul]
        _ ≤ ∑ e ∈ cell c, A * q e := sum_le_sum fun e _ => by
            rw [← sum_mul]
            exact mul_le_mul_of_nonneg_right (h.row c e) (hq e)
        _ = _ := (mul_sum _ _ _).symm
    have half2 : ∑ e, ∑ f ∈ univ.erase e, share c e f * q f ≤ A * ∑ e ∈ cell c, q e := by
      rw [erase_swap fun e f => share c e f * q f]
      calc ∑ f, ∑ e ∈ univ.erase f, share c e f * q f
          = ∑ f ∈ cell c, ∑ e ∈ univ.erase f, share c e f * q f := by
            refine (sum_subset (subset_univ _) fun f _ hf => ?_).symm
            exact sum_eq_zero fun e _ => by
              rw [not_not.mp fun hne => hf (h.inside c e f hne).2, zero_mul]
        _ ≤ ∑ f ∈ cell c, A * q f := sum_le_sum fun f _ => by
            rw [← sum_mul]
            exact mul_le_mul_of_nonneg_right (h.col c f) (hq f)
        _ = _ := (mul_sum _ _ _).symm
    have rough : -(s * v c * (A * ∑ e ∈ cell c, q e)) ≤
        ∑ e, ∑ f ∈ univ.erase e, (w e - v c) * (share c e f * a e f) := by
      have total : ∑ e, ∑ f ∈ univ.erase e, share c e f * ((q e + q f) / 2) ≤ A * ∑ e ∈ cell c, q e := by
        have : ∑ e, ∑ f ∈ univ.erase e, share c e f * ((q e + q f) / 2) =
            (∑ e, ∑ f ∈ univ.erase e, share c e f * q e +
              ∑ e, ∑ f ∈ univ.erase e, share c e f * q f) / 2 := by
          rw [← sum_add_distrib, sum_div]
          refine sum_congr rfl fun e _ => ?_
          rw [← sum_add_distrib, sum_div]
          exact sum_congr rfl fun f _ => by ring
        rw [this]
        linarith
      refine le_trans (neg_le_neg (mul_le_mul_of_nonneg_left total (mul_nonneg hs (hv c)))) ?_
      rw [mul_sum, ← sum_neg_distrib]
      refine sum_le_sum fun e _ => ?_
      rw [mul_sum, ← sum_neg_distrib]
      refine sum_le_sum fun f _ => ?_
      by_cases zero : share c e f = 0
      · simp [zero]
      · have he := (h.inside c e f zero).1
        have d0 : 0 ≤ w e - v c := sub_nonneg.mpr (lo c e he)
        have d1 : w e - v c ≤ s * v c := by linarith [hi c e he]
        have hab : |a e f| ≤ (q e + q f) / 2 := by
          have := B.two_mul_le (B.rest e x) (B.rest f x)
          simp only [a, q, energy]
          linarith
        have h1 : (w e - v c) * (share c e f * |a e f|) ≤ s * v c * (share c e f * ((q e + q f) / 2)) :=
          mul_le_mul d1 (mul_le_mul_of_nonneg_left hab (h.share_nonneg c e f))
            (mul_nonneg (h.share_nonneg c e f) (abs_nonneg _)) (mul_nonneg hs (hv c))
        have h2 : -((w e - v c) * (share c e f * |a e f|)) ≤ (w e - v c) * (share c e f * a e f) := by
          have := mul_le_mul_of_nonneg_left (neg_abs_le (a e f)) (mul_nonneg d0 (h.share_nonneg c e f))
          linarith [this, mul_assoc (w e - v c) (share c e f) (-|a e f|),
            mul_assoc (w e - v c) (share c e f) (a e f)]
        linarith
    have grow2 : v c * ∑ e ∈ cell c, q e ≤ ∑ e ∈ cell c, w e * q e := by
      rw [mul_sum]
      exact sum_le_sum fun e he => mul_le_mul_of_nonneg_right (lo c e he) (hq e)
    have grow3 := mul_le_mul_of_nonneg_left grow2 (mul_nonneg hs hA)
    rw [split]
    have e2 : s * v c * (A * ∑ e ∈ cell c, q e) = s * A * (v c * ∑ e ∈ cell c, q e) := by ring
    linarith
  have losses : ∑ c, ∑ e, w e * (loss c e * q e) ≤ κ * ∑ e, w e * q e := by
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun e _ => ?_
    have : ∑ c, w e * (loss c e * q e) = (∑ c, loss c e) * (w e * q e) := by
      rw [sum_mul]
      exact sum_congr rfl fun c _ => by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (h.total e) (mul_nonneg (hw e) (hq e))
  have counts : ∑ c, ∑ e ∈ cell c, w e * q e ≤ k * ∑ e, w e * q e := by
    have : ∑ c, ∑ e ∈ cell c, w e * q e =
        ∑ e, ((univ.filter fun c => e ∈ cell c).card : ℝ) * (w e * q e) := by
      have h1 : ∀ c, ∑ e ∈ cell c, w e * q e = ∑ e, if e ∈ cell c then w e * q e else 0 :=
        fun c => by rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      simp_rw [h1]
      rw [sum_comm]
      exact sum_congr rfl fun e _ => by rw [← sum_filter, sum_const, nsmul_eq_mul]
    rw [this, mul_sum]
    exact sum_le_sum fun e _ =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast h.degree e) (mul_nonneg (hw e) (hq e))
  have below : -(κ * ∑ e, w e * q e + s * A * (k * ∑ e, w e * q e)) ≤
      ∑ c, ∑ e, ∑ f ∈ univ.erase e, w e * (share c e f * a e f) := by
    refine le_trans ?_ (sum_le_sum fun c _ => cellwise c)
    rw [sum_neg_distrib, sum_add_distrib, ← mul_sum]
    have := mul_le_mul_of_nonneg_left counts (mul_nonneg hs hA)
    linarith
  rw [expand]
  have fin := below.trans pair
  have e3 : (1 - κ - k * A * s) * ∑ e, w e * q e =
      ∑ e, w e * q e - (κ * ∑ e, w e * q e + s * A * (k * ∑ e, w e * q e)) := by ring
  rw [e3]
  linarith

structure Cells (B : HeatBath E V) (cell : C → Finset E) (κ : ℝ) (k m n : ℕ) : Prop where
  pos : 0 < m
  loss : 0 ≤ κ
  size : ∀ c, (cell c).card ≤ n
  degree : ∀ e, (univ.filter fun c => e ∈ cell c).card ≤ k
  pairs : ∀ e f, e ≠ f → (univ.filter fun c => e ∈ cell c ∧ f ∈ cell c).card = m ∨
    ((univ.filter fun c => e ∈ cell c ∧ f ∈ cell c).card ≤ m ∧
      ∀ x, 0 ≤ B.form (B.rest e x) (B.rest f x))
  local_gap : ∀ c x, -(κ * ∑ e ∈ cell c, B.energy e x) ≤
    ∑ e ∈ cell c, ∑ f ∈ (cell c).erase e, B.form (B.rest e x) (B.rest f x)

theorem Cells.shares {cell : C → Finset E} {κ : ℝ} {k m n : ℕ} (h : B.Cells cell κ k m n) :
    B.Shares cell (fun c e f => if e ∈ cell c ∧ f ∈ cell c then (m : ℝ)⁻¹ else 0)
      (fun c e => if e ∈ cell c then κ / m else 0) (k / m * κ) ((n - 1 : ℕ) / m) k := by
  have hm : (0 : ℝ) < m := by exact_mod_cast h.pos
  have bound : ∀ c e, ∑ f ∈ univ.erase e, (if e ∈ cell c ∧ f ∈ cell c then (m : ℝ)⁻¹ else 0) ≤
      (n - 1 : ℕ) / m := fun c e => by
    by_cases he : e ∈ cell c
    · have : ∑ f ∈ univ.erase e, (if e ∈ cell c ∧ f ∈ cell c then (m : ℝ)⁻¹ else 0) =
          ((cell c).erase e).card * (m : ℝ)⁻¹ := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        congr 3
        ext f
        simp only [mem_filter, mem_erase, mem_univ, and_true, he, true_and]
      rw [this, card_erase_of_mem he, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le_sub_right (h.size c) 1)
        (inv_pos.mpr hm).le
    · simp only [he, false_and, ↓reduceIte, sum_const_zero]
      positivity
  refine ⟨fun c e f => by split_ifs <;> positivity,
    fun c e => by split_ifs; exacts [div_nonneg h.loss hm.le, le_rfl],
    fun c e f hne => by by_contra hh; exact hne (ite_eq_right hh),
    fun c e hne => by by_contra hh; exact hne (ite_eq_right hh), bound, fun c f => ?_, fun e => ?_,
    h.degree, fun e f hef => ?_, fun c x => ?_⟩
  · simpa only [and_comm] using bound c f
  · rw [← sum_filter, sum_const, nsmul_eq_mul]
    have : ((univ.filter fun c => e ∈ cell c).card : ℝ) ≤ k := by exact_mod_cast h.degree e
    calc _ ≤ (k : ℝ) * (κ / m) := mul_le_mul_of_nonneg_right this (div_nonneg h.loss hm.le)
      _ = _ := by ring
  · have sum : ∑ c, (if e ∈ cell c ∧ f ∈ cell c then (m : ℝ)⁻¹ else 0) =
        ((univ.filter fun c => e ∈ cell c ∧ f ∈ cell c).card : ℝ) / m := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv]
    rw [sum]
    rcases h.pairs e f hef with eq | ⟨le, pos⟩
    · left; rw [eq, div_self hm.ne']
    · right; exact ⟨(div_le_one hm).mpr (by exact_mod_cast le), pos⟩
  · have e1 : ∑ e, (if e ∈ cell c then κ / m else 0) * B.energy e x =
        (κ * ∑ e ∈ cell c, B.energy e x) / m := by
      simp only [ite_mul, zero_mul]
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum]
      ring
    have e2 : ∑ e, ∑ f ∈ univ.erase e, (if e ∈ cell c ∧ f ∈ cell c then (m : ℝ)⁻¹ else 0) *
        B.form (B.rest e x) (B.rest f x) =
        (∑ e ∈ cell c, ∑ f ∈ (cell c).erase e, B.form (B.rest e x) (B.rest f x)) / m := by
      rw [sum_div, ← sum_subset (subset_univ (cell c)) fun e _ he => sum_eq_zero fun f _ => by
        rw [ite_eq_right fun hh => he hh.1, zero_mul]]
      refine sum_congr rfl fun e he => ?_
      rw [sum_div]
      simp only [ite_mul, zero_mul]
      rw [← sum_filter]
      refine sum_congr ?_ fun f _ => by ring
      ext f
      simp only [mem_filter, mem_erase, mem_univ, and_true, he, true_and]
    rw [e1, e2, ← neg_div]
    exact div_le_div_of_nonneg_right (h.local_gap c x) hm.le

theorem weighted_gap {cell : C → Finset E} {κ : ℝ} {k m n : ℕ} (h : B.Cells cell κ k m n)
    {w : E → ℝ} {v : C → ℝ} {s : ℝ} (hs : 0 ≤ s) (hw : ∀ e, 0 ≤ w e) (hv : ∀ c, 0 ≤ v c)
    (lo : ∀ c, ∀ e ∈ cell c, v c ≤ w e) (hi : ∀ c, ∀ e ∈ cell c, w e ≤ (1 + s) * v c) (x : V) :
    (1 - k / m * (κ + (n - 1 : ℕ) * s)) * ∑ e, w e * B.energy e x ≤
      ∑ e, w e * B.form (B.rest e x) (B.gen x) := by
  have := shared_gap h.shares hs (by positivity) hw hv lo hi x
  have e1 : (1 : ℝ) - k / m * κ - k * ((n - 1 : ℕ) / m) * s = 1 - k / m * (κ + (n - 1 : ℕ) * s) := by
    ring
  rwa [e1] at this

end Cells

section Decay

variable {B}

def step (B : HeatBath E V) (η : ℝ) (x : V) : V := x - η • B.gen x

lemma form_step_one (η : ℝ) (x : V) : B.form (B.step η x) B.one = B.form x B.one := by
  simp [step, B.form_gen_one x]

lemma weight_step {w : E → ℝ} (hw : ∀ e, 0 < w e) {δ η K : ℝ} (hη : 0 ≤ η)
    (gap : ∀ x, δ * ∑ e, w e * B.energy e x ≤ ∑ e, w e * B.form (B.rest e x) (B.gen x))
    (rough : ∀ x, ∑ e, w e * B.energy e (B.gen x) ≤ K * ∑ e, w e * B.energy e x)
    (small : η * K ≤ δ) (x : V) :
    ∑ e, w e * B.energy e (B.step η x) ≤ (1 - η * δ) * ∑ e, w e * B.energy e x := by
  have one : ∀ e, B.energy e (B.step η x) =
      B.energy e x - 2 * η * B.form (B.rest e x) (B.gen x) + η ^ 2 * B.energy e (B.gen x) := by
    intro e
    have h1 : B.rest e (B.step η x) = B.rest e x - η • B.rest e (B.gen x) := by
      simp [step]
    have h2 : B.form (B.rest e x) (B.gen x) = B.form (B.rest e x) (B.rest e (B.gen x)) :=
      B.form_rest e x _
    unfold energy
    rw [h1, h2]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      B.symm (B.rest e (B.gen x)) (B.rest e x)]
    ring
  have sum : ∑ e, w e * B.energy e (B.step η x) = ∑ e, w e * B.energy e x -
      2 * η * ∑ e, w e * B.form (B.rest e x) (B.gen x) +
        η ^ 2 * ∑ e, w e * B.energy e (B.gen x) := by
    simp_rw [one, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun e _ => by ring
  have hW : 0 ≤ ∑ e, w e * B.energy e x :=
    sum_nonneg fun e _ => mul_nonneg (hw e).le (B.energy_nonneg e x)
  rw [sum]
  have h1 := mul_le_mul_of_nonneg_left (gap x) (mul_nonneg two_pos.le hη)
  have h2 := mul_le_mul_of_nonneg_left (rough x) (sq_nonneg η)
  have h3 : η ^ 2 * (K * ∑ e, w e * B.energy e x) ≤ η * δ * ∑ e, w e * B.energy e x := by
    calc η ^ 2 * (K * ∑ e, w e * B.energy e x) = η * (η * K) * ∑ e, w e * B.energy e x := by ring
      _ ≤ η * δ * ∑ e, w e * B.energy e x :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left small hη) hW
  linarith

lemma rough_bound {w : E → ℝ} (hw : ∀ e, 0 < w e) (x : V) :
    ∑ e, w e * B.energy e (B.gen x) ≤
      ((∑ e, w e) * (Fintype.card E * ∑ e, (w e)⁻¹)) * ∑ e, w e * B.energy e x := by
  have hW : ∀ e, 0 ≤ w e * B.energy e x := fun e => mul_nonneg (hw e).le (B.energy_nonneg e x)
  have h1 : ∑ e, B.energy e x ≤ (∑ e, (w e)⁻¹) * ∑ e, w e * B.energy e x := by
    rw [sum_mul]
    refine sum_le_sum fun e _ => ?_
    have := single_le_sum (fun e _ => hW e) (mem_univ e)
    calc B.energy e x = (w e)⁻¹ * (w e * B.energy e x) := by
          rw [← mul_assoc, inv_mul_cancel₀ (hw e).ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left this (inv_nonneg.mpr (hw e).le)
  have h2 : B.form (B.gen x) (B.gen x) ≤ Fintype.card E * ∑ e, B.energy e x := by
    rw [gen_apply]
    exact B.form_sum_le fun e => B.rest e x
  calc ∑ e, w e * B.energy e (B.gen x) ≤ ∑ e, w e * B.form (B.gen x) (B.gen x) :=
        sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (B.energy_le e _) (hw e).le
    _ = (∑ e, w e) * B.form (B.gen x) (B.gen x) := (sum_mul _ _ _).symm
    _ ≤ (∑ e, w e) * (Fintype.card E * ((∑ e, (w e)⁻¹) * ∑ e, w e * B.energy e x)) := by
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) (sum_nonneg fun e _ => (hw e).le)
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = _ := by ring

theorem covariance_le {w : E → ℝ} (hw : ∀ e, 0 < w e) {δ : ℝ} (hδ : 0 < δ)
    (gap : ∀ x, δ * ∑ e, w e * B.energy e x ≤ ∑ e, w e * B.form (B.rest e x) (B.gen x))
    (ergodic : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, B.form x B.one = 0 → B.form x x ≤ M * ∑ e, B.energy e x)
    (x y : V) :
    |B.form x y - B.form x B.one * B.form B.one y| ≤
      2 / δ * √(∑ e, w e * B.energy e x) * √(∑ e, B.energy e y / w e) := by
  obtain ⟨M, hM, erg⟩ := ergodic
  set K := (∑ e, w e) * (Fintype.card E * ∑ e, (w e)⁻¹)
  have hK : 0 ≤ K := mul_nonneg (sum_nonneg fun e _ => (hw e).le)
    (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun e _ => inv_nonneg.mpr (hw e).le))
  set η := 1 / ((K + 1) / δ + δ)
  have hden : 0 < (K + 1) / δ + δ := by positivity
  have hη : 0 < η := one_div_pos.mpr hden
  have small : η * K ≤ δ := by
    rw [show η * K = K / ((K + 1) / δ + δ) by simp only [η]; ring, div_le_iff₀ hden]
    have : δ * ((K + 1) / δ + δ) = K + 1 + δ * δ := by field_simp
    nlinarith
  have hηδ : η * δ ≤ 1 := by
    rw [show η * δ = δ / ((K + 1) / δ + δ) by simp only [η]; ring, div_le_iff₀ hden]
    have : 0 < (K + 1) / δ := by positivity
    linarith
  set r := 1 - η * δ
  have hr0 : 0 ≤ r := by simp only [r]; linarith
  have hr1 : r < 1 := by simp only [r]; nlinarith
  set W : V → ℝ := fun x => ∑ e, w e * B.energy e x
  have hW : ∀ x, 0 ≤ W x := fun x =>
    sum_nonneg fun e _ => mul_nonneg (hw e).le (B.energy_nonneg e x)
  set A := √(∑ e, B.energy e y / w e)
  set X : ℕ → V := fun n => (B.step η)^[n] x
  have X_succ : ∀ n, X (n + 1) = B.step η (X n) := fun n => Function.iterate_succ_apply' _ _ _
  have decay : ∀ n, W (X n) ≤ r ^ n * W x := by
    intro n
    induction n with
    | zero => simp [X]
    | succ n ih =>
      rw [X_succ]
      calc W (B.step η (X n)) ≤ r * W (X n) := weight_step hw hη.le gap (rough_bound hw) small _
        _ ≤ r * (r ^ n * W x) := mul_le_mul_of_nonneg_left ih hr0
        _ = r ^ (n + 1) * W x := by ring
  have mean : ∀ n, B.form (X n) B.one = B.form x B.one := by
    intro n
    induction n with
    | zero => simp [X]
    | succ n ih => rw [X_succ, form_step_one, ih]
  have root : ∀ n : ℕ, √r ^ n = √(r ^ n) := fun n => by
    rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg r) n), ← pow_mul, mul_comm n 2, pow_mul,
      Real.sq_sqrt hr0]
  have once : ∀ n, |B.form (B.gen (X n)) y| ≤ √r ^ n * (√(W x) * A) := by
    intro n
    rw [B.form_gen]
    have h1 : ∀ e, |B.form (B.rest e (X n)) (B.rest e y)| ≤
        √(w e * B.energy e (X n)) * √(B.energy e y / w e) := fun e => by
      refine (B.abs_le _ _).trans (le_of_eq ?_)
      rw [Real.sqrt_mul (hw e).le, Real.sqrt_div (B.energy_nonneg e y)]
      have : √(w e) ≠ 0 := (Real.sqrt_pos.mpr (hw e)).ne'
      unfold energy
      field_simp
    calc |∑ e, B.form (B.rest e (X n)) (B.rest e y)|
        ≤ ∑ e, √(w e * B.energy e (X n)) * √(B.energy e y / w e) :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => h1 e)
      _ ≤ √(W (X n)) * A := by
          refine (Real.sum_sqrt_mul_sqrt_le univ
            (fun e => mul_nonneg (hw e).le (B.energy_nonneg e _))
            (fun e => div_nonneg (B.energy_nonneg e y) (hw e).le))
      _ ≤ √(r ^ n * W x) * A :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (decay n)) (Real.sqrt_nonneg _)
      _ = √r ^ n * (√(W x) * A) := by
          rw [Real.sqrt_mul (pow_nonneg hr0 n), ← root n]
          ring
  have tele : ∀ n, B.form x y - B.form (X n) y = ∑ j ∈ range n, η * B.form (B.gen (X j)) y := by
    intro n
    induction n with
    | zero => simp [X]
    | succ n ih =>
      rw [sum_range_succ, ← ih, X_succ]
      simp only [step, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
  have geom : ∀ n, ∑ j ∈ range n, √r ^ j ≤ 2 / (η * δ) := by
    intro n
    have s0 : 0 ≤ √r := Real.sqrt_nonneg r
    have s1 : √r < 1 := by
      rw [show (1 : ℝ) = √1 by simp]
      exact Real.sqrt_lt_sqrt hr0 hr1
    have half : η * δ / 2 ≤ 1 - √r := by
      have := Real.sq_sqrt hr0
      have : r = 1 - η * δ := rfl
      nlinarith [sq_nonneg (1 - √r)]
    calc ∑ j ∈ range n, √r ^ j ≤ ∑' j, √r ^ j :=
          (summable_geometric_of_lt_one s0 s1).sum_le_tsum _ fun j _ => pow_nonneg s0 j
      _ = (1 - √r)⁻¹ := tsum_geometric_of_lt_one s0 s1
      _ ≤ (η * δ / 2)⁻¹ := inv_anti₀ (by positivity) half
      _ = 2 / (η * δ) := by rw [inv_div]
  have near : ∀ n, |B.form x y - B.form (X n) y| ≤ 2 / δ * √(W x) * A := by
    intro n
    have pos : 0 ≤ √(W x) * A := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [tele]
    calc |∑ j ∈ range n, η * B.form (B.gen (X j)) y|
        ≤ ∑ j ∈ range n, η * (√r ^ j * (√(W x) * A)) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
          rw [abs_mul, abs_of_pos hη]
          exact mul_le_mul_of_nonneg_left (once j) hη.le
      _ = η * (∑ j ∈ range n, √r ^ j) * (√(W x) * A) := by
          rw [mul_sum, sum_mul]
          exact sum_congr rfl fun j _ => by ring
      _ ≤ η * (2 / (η * δ)) * (√(W x) * A) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (geom n) hη.le) pos
      _ = 2 / δ * √(W x) * A := by field_simp
  set c := B.form x B.one
  set S := ∑ e, (w e)⁻¹
  have hS : 0 ≤ S := sum_nonneg fun e _ => inv_nonneg.mpr (hw e).le
  have far : ∀ n, |B.form (X n) y - c * B.form B.one y| ≤
      √(M * (S * (r ^ n * W x))) * √(B.form y y) := by
    intro n
    have e1 : B.form (X n) y - c * B.form B.one y = B.form (X n - c • B.one) y := by simp
    have centred : B.form (X n - c • B.one) B.one = 0 := by
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, mean,
        B.form_one]
      simp [c]
    have same : ∀ e, B.energy e (X n - c • B.one) = B.energy e (X n) := fun e => by
      simp [energy, B.rest_one]
    have total : ∑ e, B.energy e (X n) ≤ S * W (X n) := by
      simp only [S]
      rw [sum_mul]
      refine sum_le_sum fun e _ => ?_
      have := single_le_sum (f := fun e => w e * B.energy e (X n))
        (fun e _ => mul_nonneg (hw e).le (B.energy_nonneg e _)) (mem_univ e)
      calc B.energy e (X n) = (w e)⁻¹ * (w e * B.energy e (X n)) := by
            rw [← mul_assoc, inv_mul_cancel₀ (hw e).ne', one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left this (inv_nonneg.mpr (hw e).le)
    have bound := erg _ centred
    simp_rw [same] at bound
    rw [e1]
    refine (B.abs_le _ _).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
    exact bound.trans (mul_le_mul_of_nonneg_left
      (total.trans (mul_le_mul_of_nonneg_left (decay n) hS)) hM)
  have lim : Tendsto (fun n : ℕ => 2 / δ * √(W x) * A +
      √(M * (S * (r ^ n * W x))) * √(B.form y y)) atTop (𝓝 (2 / δ * √(W x) * A)) := by
    have h0 : Tendsto (fun n : ℕ => r ^ n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
    have h1 : Tendsto (fun n : ℕ => √(M * (S * (r ^ n * W x)))) atTop (𝓝 0) := by
      have := (((h0.mul_const (W x)).const_mul S).const_mul M).sqrt
      simpa using this
    simpa using (h1.mul_const (√(B.form y y))).const_add (2 / δ * √(W x) * A)
  refine ge_of_tendsto' lim fun n => ?_
  calc |B.form x y - c * B.form B.one y|
      = |(B.form x y - B.form (X n) y) + (B.form (X n) y - c * B.form B.one y)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (near n) (far n))

end Decay

end HeatBath

end YMMassGap.VolumeGap.LocalGap
