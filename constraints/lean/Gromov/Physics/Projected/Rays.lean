module

public import Gromov.Physics.Projected.Crossover

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Projected.Weight

open Finset Filter Topology
variable {n m : ℕ}

def front (a : Fin n → Fin m → ℝ) (u v k : ℕ) (j : Fin m) :=
  ∑ i : Fin n, if u*i.val + v*j.val = k then a i j else 0

def divided (a : Fin n → Fin m → ℝ) (u v k : ℕ) (w z : ℝ) :=
  ∑ j : Fin m, (∑ i : Fin n, a i j * z^(u*i.val+v*j.val-k)) * w^j.val

theorem divided_continuous (a : Fin n → Fin m → ℝ) (u v k : ℕ) (w : ℝ) :
    Continuous (divided a u v k w) := by
  unfold divided
  fun_prop

theorem divided_at_zero {a : Fin n → Fin m → ℝ} {u v k : ℕ}
    (hmin : ∀ i j, a i j ≠ 0 → k ≤ u*i.val+v*j.val) (w : ℝ) :
    divided a u v k w 0 = ∑ j : Fin m, front a u v k j * w^j.val := by
  unfold divided front
  apply sum_congr rfl
  intro j _
  apply congrArg (· * w^j.val)
  apply sum_congr rfl
  intro i _
  by_cases ha : a i j = 0
  · simp [ha]
  by_cases he : u*i.val+v*j.val = k
  · simp [he]
  have h := hmin i j ha
  have hh : u*i.val+v*j.val-k ≠ 0 := by omega
  simp [zero_pow hh, he]

theorem along {a : Fin n → Fin m → ℝ} {u v k : ℕ}
    (hmin : ∀ i j, a i j ≠ 0 → k ≤ u*i.val+v*j.val) (w z : ℝ) :
    evaluate a (z^u) (z^v*w) = z^k * divided a u v k w z := by
  unfold evaluate divided
  simp_rw [sum_mul]
  rw [sum_comm]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  by_cases ha : a i j = 0
  · simp [ha]
  have he := hmin i j ha
  rw [mul_pow, ← pow_mul, ← pow_mul]
  calc
    _ = a i j * z^(u*i.val+v*j.val) * w^j.val := by rw [pow_add]; ring
    _ = _ := by
      conv_lhs => rw [← Nat.add_sub_of_le he, pow_add]
      ring

theorem front_node {a : Fin n → Fin m → ℝ} {u v k : ℕ} (hu : 0 < u)
    (hi : ∃ i j, a i j ≠ 0 ∧ u*i.val+v*j.val = k) :
    ∃ l : Fin m, (∑ j : Fin m, front a u v k j * node l ^ j.val) ≠ 0 := by
  by_contra! h
  have hh : front a u v k = 0 :=
    Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero node_injective h
  obtain ⟨i,j,hij,he⟩ := hi
  have ht := congrFun hh j
  unfold front at ht
  rw [sum_eq_single i] at ht
  · rw [ite_eq_left he] at ht
    exact hij ht
  · intro l _ hl
    apply ite_eq_right
    intro he'
    have hmul := Nat.add_right_cancel (he'.trans he.symm)
    exact hl (Fin.ext (Nat.eq_of_mul_eq_mul_left hu hmul))
  · simp

theorem ray_lower {a : Fin n → Fin m → ℝ} {u v k : ℕ}
    (hmin : ∀ i j, a i j ≠ 0 → k ≤ u*i.val+v*j.val)
    (w : ℝ) (hf : (∑ j : Fin m, front a u v k j * w ^ j.val) ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ z : ℝ, 0 < z → z ≤ δ → c * z^k ≤ |evaluate a (z^u) (z^v*w)| := by
  let F := divided a u v k w
  have hf0 : 0 < |F 0| := by
    unfold F
    rw [divided_at_zero hmin]
    exact abs_pos.mpr hf
  let c := |F 0| / 2
  have hc : c < |F 0| := by unfold c; linarith
  have he : ∀ᶠ z in 𝓝 (0 : ℝ), c < |F z| :=
    (isOpen_lt continuous_const (divided_continuous a u v k w).abs).mem_nhds hc
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨c,by unfold c; positivity,δ/2,by positivity,?_⟩
  intro z hz hz'
  have hz0 : dist z 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hz]; linarith
  rw [along hmin, abs_mul, abs_of_pos (pow_pos hz k),mul_comm c]
  exact mul_le_mul_of_nonneg_left (hh hz0).le (by positivity)

theorem witness {a : Fin n → Fin m → ℝ} {u v b : ℕ} (hu : 0 < u)
    (hh : ∃ i j, a i j ≠ 0 ∧ u*i.val+v*j.val < b) :
    ∃ k < b, ∃ l : Fin m, ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ z : ℝ, 0 < z → z ≤ δ → c * z^k ≤ |evaluate a (z^u) (z^v*node l)| := by
  classical
  obtain ⟨i,j,hi,hij⟩ := hh
  let P : ℕ → Prop := fun k => ∃ a₁ a₂, a a₁ a₂ ≠ 0 ∧ u*a₁.val+v*a₂.val = k
  have hp : ∃ k, P k := ⟨_,i,j,hi,rfl⟩
  let k := Nat.find hp
  have hm (l o) (ha : a l o ≠ 0) : k ≤ u*l.val+v*o.val :=
    Nat.find_min' hp ⟨l,o,ha,rfl⟩
  obtain ⟨l,hl⟩ := front_node (a := a) (v := v) (k := k) hu (Nat.find_spec hp)
  exact ⟨k,lt_of_le_of_lt (hm _ _ hi) hij,l,ray_lower hm _ hl⟩

end Gromov.Physics.Projected.Weight
