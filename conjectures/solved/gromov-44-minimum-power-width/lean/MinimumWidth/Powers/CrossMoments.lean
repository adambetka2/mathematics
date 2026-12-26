module

public import MinimumWidth.Powers.PositiveMoments

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Width.Powers

open PowerSeries Wave3.Width.CK

namespace Motion

variable {p : ℕ} {m : Seed p} (s : Motion m)

lemma pair_a (j k : ℕ) (hj : 0 < j) :
    pair s.a s.b (j-1) k (fun i => drag s.μ (s.a i) * Ds (s.b i)) =
    pair s.a s.b (j-1) k (fun i => Ds (s.b i) * s.x i) +
      (s.α + s.μ * growth p) * cross s.a s.b j k := by
  simp only [cross, pair, Function.comp_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [s.flowA i, show s.a i ^ j = s.a i ^ (j-1) * s.a i by
    rw [← pow_succ, Nat.sub_add_cancel hj]]
  ring

lemma pair_b (j k : ℕ) :
    k * pair s.a s.b j (k-1) (fun i => drag s.μ (s.b i) * Ds (s.b i)) =
    k * (speed * pair s.a s.b j (k-1) (fun i => Ds (s.b i) * Ds (s.a i)) +
      growth p * cross s.a s.b (j+1) (k-1) + s.μ * growth p * cross s.a s.b j k) := by
  by_cases hk : k = 0
  · rw [hk, Nat.cast_zero, zero_mul, zero_mul]
  congr 1
  simp only [cross, pair, Function.comp_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [s.flowB i, liftField, push, pow_succ, show s.b i ^ k = s.b i ^ (k-1) * s.b i by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
  ring

lemma pair_ds (j k : ℕ) :
    pair s.a s.b j k (drag s.μ ∘ (Ds ∘ s.b)) =
      speed * pair s.a s.b j k (Ds ∘ (Ds ∘ s.a)) +
      (Ds speed + growth p) * pair s.a s.b j k (Ds ∘ s.a) +
      Ds (growth p) * moment s.a s.b (j+1) k +
      s.μ * ((Ds speed + growth p) * cross s.a s.b j k +
        Ds (growth p) * moment s.a s.b j (k+1)) := by
  simp only [pair, cross, moment, Function.comp_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [s.drag_ds_b, pow_succ, pow_succ]
  ring

lemma drag_cross (j k : ℕ) (h : j+k+1=p) (hj : 0 < j)
    (hw : 0 < k → s.w (j+1) = cross s.a s.b (j+1) (k-1)) :
    drag s.μ (cross s.a s.b j k) =
      source s.a s.b (Ds ∘ s.a) (Ds ∘ s.b) s.x j k (Ds (s.w (j+1))) +
        coefficient p j s.α s.μ * cross s.a s.b j k := by
  have he := diff_pair Ds s.a s.b (Ds ∘ s.a) j k
  rw [s.grad_reduce j k h hw] at he
  simp only [Function.comp_apply] at he
  rw [cross, diff_pair, s.pair_ds]
  simp only [Function.comp_apply]
  rw [s.pair_a j k hj, s.pair_b, s.mixed j (k+1) (by omega) hj (by omega)]
  have hp : (p : Sheet) = j + (k : Sheet) + 1 := by exact_mod_cast h.symm
  unfold source sourceTail coefficient
  rw [hp]
  change _ = _ + _ * (cross s.a s.b j k)
  simp only [Function.comp_apply, cross]
  linear_combination -speed * he

lemma auxiliary (j k : ℕ) (h : j+k+1=p) (hj : 0 < j) :
    s.w j = cross s.a s.b j k := by
  induction k generalizing j with
  | zero =>
    exact transport_unique (s.flowW j 0 h hj)
      (s.drag_cross j 0 h hj (by omega)) (s.startW j 0 h hj)
  | succ k ih =>
    exact transport_unique (s.flowW j (k+1) h hj)
      (s.drag_cross j (k+1) h hj (fun _ => ih _ (by omega) (by omega))) (s.startW j (k+1) h hj)

lemma pure (hp : 3 ≤ p) : moment s.a s.b 0 p = 0 := by
  have hz : pair s.a s.b 1 (p-2) (Ds ∘ s.b) = 0 :=
    (s.auxiliary 1 (p-2) (by omega) one_pos).symm.trans (s.first_zero hp)
  have he := congrArg Ds (s.mixed 1 (p-1) (by omega) one_pos (by omega))
  rw [diff_moment, Nat.cast_one, one_mul, Nat.sub_self, show p-1-1=p-2 by omega, hz,
    mul_zero, add_zero, map_zero] at he
  have hb : pair s.a s.b 0 (p-1) (liftField s.a) = 0 := by
    change pair s.a s.b 0 (p-1) (fun i => speed * (Ds ∘ s.a) i + growth p * s.a i) = _
    rw [pair_add, pair_mul, pair_mul _ _ s.a, pair_fst, he,
      s.mixed 1 (p-1) (by omega) one_pos (by omega), mul_zero, mul_zero, add_zero]
  apply homogeneous (μ := s.μ) (w := (p : Sheet) * (s.μ * growth p))
  · rw [diff_moment, Nat.cast_zero, zero_mul, zero_add, s.drag_b, pair_add, hb,
      zero_add, pair_mul, pair_snd, Nat.sub_add_cancel (by omega)]
    ring
  rw [s.moment_start 0 p (by omega), ite_eq_right (by omega)]

theorem powers (hp : 3 ≤ p) (j k : ℕ) (h : j+k=p) :
    moment s.a s.b j k = if j=p then real m.scale * z else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl|hj
  · rw [show k = p by omega, s.pure hp, ite_eq_right (by omega)]
  exact s.higher _ _ h hj

end Motion

end Wave3.Width.Powers
end
