module

public import MinimumWidth.Powers.Transport

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Width.Powers

open PowerSeries Wave3.Width.CK

namespace Motion

variable {p : ℕ} {m : Seed p} (s : Motion m)

lemma mixed (j k : ℕ) (h : j+k=p) (hj : 0 < j) (hk : 0 < k) :
    moment s.a s.b j k = 0 := by
  apply homogeneous (μ := s.μ) (w := (j : Sheet)*(s.α+s.μ*growth p) + k*(s.μ*growth p))
  · rw [diff_moment, s.drag_a, s.drag_b, pair_add, pair_add _ _ (liftField s.a), pair_mul,
      pair_mul _ _ s.b, pair_fst, pair_snd, Nat.sub_add_cancel hj, Nat.sub_add_cancel hk]
    linear_combination s.lower j k h hj hk
  rw [s.moment_start j k h, ite_eq_right (by omega)]

lemma leading (hp : 0 < p) : moment s.a s.b p 0 = real m.scale * z := by
  let t := (p : Sheet)*pair s.a s.b (p-1) 0 s.x
  let w := (p : Sheet)*(s.α + s.μ * growth p)
  apply transport_unique (t := t) (w := w) (μ := s.μ)
  · rw [diff_moment, Nat.cast_zero, zero_mul, add_zero, s.drag_a, pair_add, pair_mul, pair_fst,
      Nat.sub_add_cancel hp]
    unfold t w
    ring
  · rw [drag_eq, Derivation.leibniz, Dx_real, Dx_z, Derivation.leibniz, Ds_z, Ds_real]
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_sub]
    unfold t w speed
    linear_combination -s.top - s.μ * real m.scale * z * growth_spec hp
  rw [s.moment_start p 0 (by omega), ite_eq_left rfl, map_mul, initial_real]
  simp [z, initial]

lemma higher (j k : ℕ) (h : j+k=p) (hj : 0 < j) :
    moment s.a s.b j k = if j=p then real m.scale*z else 0 := by
  by_cases hk : k = 0
  · subst k
    simp only [Nat.add_zero] at h
    subst j
    rw [s.leading hj, ite_eq_left rfl]
  rw [s.mixed j k h hj (by omega), ite_eq_right (by omega)]

lemma higher_second (j k : ℕ) (h : j+k=p) (hj : 0 < j) :
    Ds (Ds (moment s.a s.b j k)) = 0 := by
  rw [s.higher j k h hj]
  split <;> simp [Derivation.leibniz]

lemma gradient (j k : ℕ) (h : j+k+1=p) :
    ((j+1 : ℕ) : Sheet) * Ds (pair s.a s.b j k (Ds ∘ s.a)) +
      (k : Sheet) * Ds (cross s.a s.b (j+1) (k-1)) = 0 := by
  have hh := s.higher_second (j+1) k (by omega) (by omega)
  rw [diff_moment, Nat.succ_sub_one, map_add, Derivation.leibniz, Derivation.leibniz Ds (k : Sheet),
    Derivation.map_natCast, Derivation.map_natCast, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, add_zero, add_zero] at hh
  exact hh

lemma grad_reduce (j k : ℕ) (h : j+k+1=p)
    (hw : 0 < k → s.w (j+1) = cross s.a s.b (j+1) (k-1)) :
    Ds (pair s.a s.b j k (Ds ∘ s.a)) = -(invNat (j+1) * k * Ds (s.w (j+1))) := by
  have he : (k : Sheet) * Ds (cross s.a s.b (j+1) (k-1)) = (k : Sheet)* Ds (s.w (j+1)) := by
    by_cases hk : 0 < k
    · rw [hw hk]
    rw [show k = 0 by omega, Nat.cast_zero, zero_mul, zero_mul]
  have hg := s.gradient j k h
  rw [he] at hg
  have hi : invNat (j+1) * ((j+1 : ℕ) : Sheet) = 1 :=
    (mul_comm _ _).trans (real_nat_inv _ (by omega))
  have hh := congrArg (invNat (j+1) * ·) hg
  rw [mul_add, ← mul_assoc, hi, one_mul, ← mul_assoc, mul_zero] at hh
  exact eq_neg_of_add_eq_zero_left hh

end Motion

end Wave3.Width.Powers
end
