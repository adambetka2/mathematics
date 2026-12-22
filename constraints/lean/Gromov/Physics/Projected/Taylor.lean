module

public import Gromov.Physics.Projected.Duality
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Projected
open Finset

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k : ℕ}

abbrev Jet (k : ℕ) (X : Type*) := Fin (k+1) → X

def slot (m : Fin (k+1)) : X →L[ℝ] Jet k X :=
  ContinuousLinearMap.single ℝ (fun _ => X) m

theorem slot_apply (m i : Fin (k+1)) (x : X) :
    slot m x i = if i = m then x else 0 := Pi.single_apply _ _ _

def block (k : ℕ) (A : ℕ → X →L[ℝ] Y) : Jet k X →L[ℝ] Jet k Y where
  toFun u i := ∑ j : Fin (k+1), if j ≤ i then A (i.val-j.val) (u j) else 0
  map_add' u v := by
    funext i
    simp only [Pi.add_apply, map_add, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    split <;> simp
  map_smul' a u := by
    funext i
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_sum]
    refine sum_congr rfl fun j _ => ?_
    split <;> simp
  cont := by
    apply continuous_pi
    intro i
    refine continuous_finsetSum _ fun j _ => ?_
    split
    · exact (A _).continuous.comp (continuous_apply j)
    · exact continuous_const

theorem block_apply (A : ℕ → X →L[ℝ] Y) (u : Jet k X) (i : Fin (k+1)) :
    block k A u i = ∑ j : Fin (k+1), if j ≤ i then A (i.val-j.val) (u j) else 0 := rfl

theorem block_slot (A : ℕ → X →L[ℝ] Y) (m i : Fin (k+1)) (x : X) :
    block k A (slot m x) i = if m ≤ i then A (i.val-m.val) x else 0 := by
  rw [block_apply, sum_eq_single m]
  · simp [slot_apply]
  · intro j _ hj
    simp [slot_apply, hj]
  · simp

def evaluate (r : ℝ) (u : Jet k X) : X := ∑ i : Fin (k+1), r^i.val • u i

theorem evaluate_slot (m : Fin (k+1)) (r : ℝ) (x : X) :
    evaluate r (slot m x) = r^m.val • x := by
  unfold evaluate
  rw [sum_eq_single m]
  · simp [slot_apply]
  · intro j _ hj
    simp [slot_apply, hj]
  · simp

theorem evaluate_bound {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (u : Jet k X) :
    ‖evaluate r u‖ ≤ ((k : ℝ)+1) * ‖u‖ := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin (k+1), ‖u‖ := by
      refine sum_le_sum fun i _ => ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hr _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr.le hr')).trans
        (norm_le_pi_norm u i)
    _ = _ := by simp

def partialSum (A : ℕ → X →L[ℝ] Y) (n : ℕ) (r : ℝ) (x : X) : Y :=
  ∑ l ∈ range (n+1), r^l • A l x

def Expansion (k : ℕ) (L : ℝ → X →L[ℝ] Y) (A : ℕ → X →L[ℝ] Y) (C : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ n : ℕ, n ≤ k → ∀ x : X,
    ‖L r x - partialSum A n r x‖ ≤ C * r^(n+1) * ‖x‖

theorem evaluate_block (A : ℕ → X →L[ℝ] Y) (r : ℝ) (u : Jet k X) :
    evaluate r (block k A u) =
      ∑ j : Fin (k+1), r^j.val • partialSum A (k-j.val) r (u j) := by
  unfold evaluate
  simp_rw [block_apply, smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  unfold partialSum
  rw [smul_sum]
  simp_rw [smul_ite, smul_zero, ← sum_filter]
  refine sum_bij (fun i _ => i.val - j.val) ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_range]
    omega
  · intro i hi i' hi' h
    simp only [mem_filter, mem_univ, true_and] at hi hi'
    omega
  · intro n hn
    rw [mem_range] at hn
    refine ⟨⟨j.val+n, by omega⟩, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and, Fin.le_def]
      omega
    · simp
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    rw [smul_smul, ← pow_add, show j.val + (i.val-j.val) = i.val by omega]

def reversePowers (k : ℕ) (r : ℝ) (x : X) : Jet k X := fun i => r^(k-i.val) • x

theorem block_reverse (A : ℕ → X →L[ℝ] Y) (r : ℝ) (x : X) (i : Fin (k+1)) :
    block k A (reversePowers k r x) i = r^(k-i.val) • partialSum A i.val r x := by
  rw [block_apply, ← sum_filter, partialSum, smul_sum]
  refine sum_bij (fun j _ => i.val - j.val) ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_range]
    omega
  · intro j hj j' hj' h
    simp only [mem_filter, mem_univ, true_and] at hj hj'
    omega
  · intro n hn
    rw [mem_range] at hn
    refine ⟨⟨i.val-n, by omega⟩, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and, Fin.le_def]
      omega
    · simp only
      omega
  · intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    unfold reversePowers
    rw [map_smul, smul_smul, ← pow_add, show k-i.val + (i.val-j.val) = k-j.val by omega]

variable {A : ℕ → X →L[ℝ] Y} {L : ℝ → X →L[ℝ] Y} {C r : ℝ}

theorem Expansion.forward (h : Expansion k L A C) (hc : 0 ≤ C)
    (hr : 0 < r) (hr' : r ≤ 1) (u : Jet k X) :
    ‖L r (evaluate r u) - evaluate r (block k A u)‖ ≤
      ((k : ℝ)+1) * C * r^(k+1) * ‖u‖ := by
  rw [evaluate_block, evaluate, map_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin (k+1), C * r^(k+1) * ‖u‖ := by
      refine sum_le_sum fun i _ => ?_
      rw [map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hr _)]
      refine (mul_le_mul_of_nonneg_left (h r hr hr' _ (Nat.sub_le k i.val) (u i))
        (pow_pos hr _).le).trans ?_
      calc
        _ = C * r^(i.val+(k-i.val+1)) * ‖u i‖ := by rw [pow_add]; ring
        _ ≤ _ := by
          rw [show i.val + (k-i.val+1) = k+1 by omega]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (by positivity)
    _ = _ := by simp; ring

theorem Expansion.backward (h : Expansion k L A C) (hc : 0 ≤ C)
    (hr : 0 < r) (hr' : r ≤ 1) (x : X) :
    ‖reversePowers k r (L r x) - block k A (reversePowers k r x)‖ ≤
      C * r^(k+1) * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Pi.sub_apply, block_reverse]
  change ‖r^(k-i.val) • L r x - r^(k-i.val) • partialSum A i.val r x‖ ≤ _
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hr _)]
  refine (mul_le_mul_of_nonneg_left (h r hr hr' i.val (by omega) x)
    (pow_pos hr _).le).trans ?_
  have he : r^(k+1) = r^(k-i.val) * r^(i.val+1) := by
    rw [← pow_add, show k-i.val + (i.val+1) = k+1 by omega]
  rw [he]
  exact le_of_eq (by ring)

end Gromov.Physics.Projected
