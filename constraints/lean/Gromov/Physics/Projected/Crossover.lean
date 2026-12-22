module

public import Gromov.Physics.Projected.Weight

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Projected.Weight
open Finset

variable {n m b p q : ℕ} {a : Fin n → Fin m → ℝ}

def Uniform (a : Fin n → Fin m → ℝ) (b p q : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧
  ∀ s : ℝ, 0 < s → s ≤ δ → ∀ t : ℝ, |t| ≤ 1 →
    |evaluate a s t| ≤ C * s^b * (|t|^p + s^q)

def Sampled (a : Fin n → Fin m → ℝ) (b p q : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧
  ∀ z : ℝ, 0 < z → z ≤ δ → ∀ (i : Fin n) (j : Fin m),
    |evaluate a (z * node i) (node j)| ≤ C * z^b ∧
    (0 < p → |evaluate a (z^p * node i) (z^q * node j)| ≤ C * z^(p*b+p*q))

def Allowed (a : Fin n → Fin m → ℝ) (b p q : ℕ) : Prop :=
  ∀ i j, a i j ≠ 0 → b ≤ i.val ∧ p*b+p*q ≤ p*i.val+q*j.val

theorem Uniform.sampled (h : Uniform a b p q) : Sampled a b p q := by
  obtain ⟨C,hC,δ,hδ,hh⟩ := h
  refine ⟨2*C,by positivity,min δ 1,by positivity,?_⟩
  intro z hz hz' i j
  have hd := hz'.trans (min_le_left _ _)
  have ho := hz'.trans (min_le_right _ _)
  have hi := node_pos i
  have hj := node_pos j
  have hzi : z * node i ≤ z := mul_le_of_le_one_right hz.le (node_le i)
  have hm := hh (z * node i) (by positivity) (hzi.trans hd) (node j)
    (by rw [abs_of_pos hj]; exact node_le j)
  rw [abs_of_pos hj] at hm
  constructor
  · have hb := pow_le_one₀ hj.le (node_le j) (n := p)
    have hq := pow_le_one₀ (mul_nonneg hz.le hi.le) (hzi.trans ho) (n := q)
    refine hm.trans ?_
    calc
      _ ≤ C * z^b * (1+1) := by gcongr
      _ = _ := by ring
  · intro hp
    have hu : z^p * node i ≤ z^p :=
      mul_le_of_le_one_right (by positivity) (node_le i)
    have hv : z^q * node j ≤ z^q :=
      mul_le_of_le_one_right (by positivity) (node_le j)
    have hpz : z^p ≤ z := by
      simpa only [pow_one] using pow_le_pow_of_le_one hz.le ho hp
    have hi' := hh (z^p * node i) (by positivity) (hu.trans (hpz.trans hd))
      (z^q * node j) (by rw [abs_of_pos (by positivity)]; exact hv.trans (pow_le_one₀ hz.le ho))
    rw [abs_of_pos (by positivity : 0 < z^q * node j)] at hi'
    refine hi'.trans ?_
    calc
      _ ≤ C * (z^p)^b * ((z^q)^p + (z^p)^q) := by gcongr
      _ = _ := by rw [pow_add, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm q p]; ring

theorem Sampled.allowed (h : Sampled a b p q) : Allowed a b p q := by
  obtain ⟨C,hC,δ,hδ,h⟩ := h
  obtain ⟨D,hD,g⟩ := interpolate_box n m
  intro i j hne
  constructor
  · apply exponent_le (abs_pos.mpr hne) (mul_pos hD hC) hδ
    intro z hz hz'
    have hfixed (l : Fin n) (k : Fin m) :
        |evaluate a (z * node l) (1 * node k)| ≤ C * z^b := by
      rw [one_mul]
      exact (h z hz hz' l k).1
    have he := g a z 1 (C*z^b) hz.le (by norm_num) (by positivity) hfixed i j
    rw [one_pow, mul_one, ← mul_assoc D] at he
    exact he
  · by_cases hp : p = 0
    · simp [hp]
    apply exponent_le (abs_pos.mpr hne) (mul_pos hD hC) hδ
    intro z hz hz'
    have hc := g a (z^p) (z^q) (C*z^(p*b+p*q)) (by positivity) (by positivity)
      (by positivity) (fun l k => (h z hz hz' l k).2 (Nat.pos_of_ne_zero hp)) i j
    rw [pow_add, pow_mul, pow_mul, ← mul_assoc]
    rw [mul_assoc D]
    exact hc

theorem monomial {i j : ℕ} (h1 : b ≤ i) (h2 : p*b+p*q ≤ p*i+q*j)
    {s t : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : |t| ≤ 1) :
    s^i * |t|^j ≤ s^b * (|t|^p+s^q) := by
  by_cases hj : p ≤ j
  · exact mul_le_mul (pow_le_pow_of_le_one hs hs' h1)
      ((pow_le_pow_of_le_one (abs_nonneg _) ht hj).trans
        (le_add_of_nonneg_right (pow_nonneg hs q))) (by positivity) (by positivity)
  have hge : j ≤ p := le_of_not_ge hj
  have hp : p ≠ 0 := by omega
  have hq : q*(p-j) ≤ (i-b)*p := by
    rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_comm i p, Nat.mul_comm b p, Nat.mul_comm q p]
    omega
  have hh : s^(i-b) * |t|^j ≤ |t|^p + s^q := by
    apply le_of_pow_le_pow_left₀ hp (by positivity)
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm j p, pow_mul |t| p j]
    calc
      _ ≤ s^(q*(p-j)) * (|t|^p)^j :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hs hs' hq) (by positivity)
      _ = (s^q)^(p-j) * (|t|^p)^j := by rw [pow_mul]
      _ ≤ (|t|^p+s^q)^(p-j) * (|t|^p+s^q)^j := by
        gcongr
        · exact le_add_of_nonneg_left (by positivity)
        · exact le_add_of_nonneg_right (by positivity)
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel hge]
  have he := mul_le_mul_of_nonneg_left hh (pow_nonneg hs b)
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le h1] at he
  exact he

theorem Allowed.uniform (h : Allowed a b p q) : Uniform a b p q := by
  let C := ∑ i, ∑ j, |a i j|
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨C+1,by positivity,1,by norm_num,?_⟩
  intro s hs hs' t ht
  have hterm (i : Fin n) (j : Fin m) :
      |a i j * t^j.val * s^i.val| ≤ |a i j| * s^b * (|t|^p+s^q) := by
    by_cases hz : a i j = 0
    · simp [hz]
    obtain ⟨hi,hj⟩ := h i j hz
    rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos hs]
    calc
      _ = |a i j| * (s^i.val * |t|^j.val) := by ring
      _ ≤ |a i j| * (s^b * (|t|^p+s^q)) :=
        mul_le_mul_of_nonneg_left (monomial hi hj hs.le hs' ht) (abs_nonneg _)
      _ = _ := by ring
  apply le_trans _ (show C * s^b * (|t|^p+s^q) ≤ _ by gcongr; linarith)
  unfold evaluate C
  rw [sum_mul, sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [sum_mul, sum_mul, sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j _ => hterm i j))

theorem uniform_iff : Uniform a b p q ↔ Allowed a b p q :=
  ⟨fun h => h.sampled.allowed, Allowed.uniform⟩

theorem finite_paths_iff : Uniform a b p q ↔ Sampled a b p q :=
  ⟨Uniform.sampled, fun h => h.allowed.uniform⟩

end Gromov.Physics.Projected.Weight
