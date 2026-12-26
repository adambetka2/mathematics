module

public import MinimumWidth.Powers.InitialFlow

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Width.Powers

open PowerSeries Wave3.Width.CK

open Matrix

variable {p : ℕ}

namespace Nodes

variable (m : Nodes p) {y : Arg p → Sheet}

lemma lower_velocity (h : Same (firstBase m.firstData) y)
    (j k : ℕ) (hj : j+k+1=p) (hle : j ≤ 1) :
    pair (u y) (v y) j k (m.velocity y) = 0 := by
  let i : Slots p := ⟨j,by omega⟩
  have hi : i.val < p := by dsimp [i]; omega
  have he : matrix y *ᵥ m.velocity y = real ∘ m.right :=
    linear_spec _ (unit_linear (m.at_inv h)) _
  have hh := congrFun he i
  rw [matrix, basic_pair _ _ _ _ hi, Function.comp_apply, right, basic_pair _ _ _ _ hi,
    show i.val = j from rfl, show p-1-j=k by omega, m.tangent _ _ hj hle, map_zero] at hh
  exact hh

lemma initial_moments (hp : 3 ≤ p) (h : Same (firstBase m.firstData) y)
    (hu : Dx ∘ u y = linear (matrix y) (m.force y)) (hv : Dx ∘ v y = m.velocity y)
    (j k : ℕ) (hj : j+k=p) :
    moment (u y) (v y) j k = if j=p then X else 0 := by
  apply eq_of_derivatives
  · rw [diff_moment, hu, hv]
    cases j with
    | zero =>
      have hk : 1 ≤ k := by omega
      rw [Nat.cast_zero, zero_mul, zero_add, m.lower_velocity h 0 (k-1) (by omega) (by omega),
        mul_zero, ite_eq_right (by omega), map_zero]
    | succ j =>
      let i : Slots p := ⟨j,by omega⟩
      have hi : i.val < p := by dsimp [i]; omega
      have hh := congrFun (linear_spec (matrix y) (unit_linear (m.at_inv h)) (m.force y)) i
      rw [matrix, basic_pair _ _ _ _ hi, force, show i.val = j from rfl,
        show p-1-j=k by omega, show p-2-j=k-1 by omega] at hh
      rw [Nat.succ_sub_one, matrix, hh, ← mul_assoc, real_nat_inv _ (by omega), one_mul, sub_add_cancel]
      split
      · exact derivative_X.symm
      exact (map_zero Dx).symm
  rw [map_moment, m.at_u h, m.at_v h, ← map_moment, m.vanish _ _ hj, map_zero]
  split <;> simp [initial]

def observation (y : Arg p → Sheet) : Option (Inputs (Slots p)) → Sheet
  | none => m.auxiliary y
  | some (false,i) => u y i
  | some (true,i) => v y i

lemma regular_observation (j : Option (Inputs (Slots p))) :
    Regular (firstBase m.firstData) (fun y => m.observation y j) := by
  rcases j with _|⟨b,i⟩
  · exact m.regular_auxiliary
  cases b
  · exact m.regular_u i
  exact m.regular_v i

end Nodes

structure Seed (p : ℕ) where
  a : Vec p Curve
  b : Vec p Curve
  scale : ℝ
  pos : 0 < scale
  prep_a : ∀ i, Prepared (a i)
  prep_b : ∀ i, Prepared (b i)
  powers : ∀ j k, j+k=p → moment a b j k = if j=p then C scale * X else 0
  tangent : pair a b 1 (p-2) (derivative ∘ b) = 0
  g : Curve
  good : Good g
  unit : (board a b (side b (derivative ∘ b) (C scale⁻¹))).det * g = 1

def restrictAxis (δ : ℝ) : Sheet →+* Curve := (rescale δ).comp axis

lemma restrict_Dx (δ : ℝ) (f : Sheet) :
    derivative (restrictAxis δ f) = C δ * restrictAxis δ (Dx f) := by
  rw [restrictAxis, RingHom.comp_apply, RingHom.comp_apply, rescale_derivative, axis_Dx]

lemma restrict_side {δ : ℝ} (hd : 0 < δ) (b : Vec p Sheet) :
    side (restrictAxis δ ∘ b) (derivative ∘ (restrictAxis δ ∘ b)) (C δ⁻¹) =
      restrictAxis δ ∘ side b (Dx ∘ b) 1 := by
  rw [map_side, map_one]
  funext i
  simp only [side, Function.comp_apply, restrict_Dx, one_mul]
  have he : C δ⁻¹ * C δ = (1 : Curve) := by
    rw [← map_mul, inv_mul_cancel₀ hd.ne', map_one]
  rw [mul_left_comm _ (C δ), ← mul_assoc, he, one_mul]

open Nodes

theorem construct_seed (hp : 3 ≤ p) (m : Nodes p) : Nonempty (Seed p) := by
  obtain ⟨x,hx,hf⟩ := formal_solution (F := m.rate) m.regular_rate
  let y := first x
  have hy : Same (firstBase m.firstData) y := same_first hx
  have hu : Dx ∘ u y = linear (matrix y) (m.force y) := funext fun i => hf (false,i)
  have hv : Dx ∘ v y = m.velocity y := funext fun i => hf (true,i)
  obtain ⟨ε,hε,he⟩ := converge_family m.regular_rate hx hf (G := m.observation) m.regular_observation
  obtain ⟨δ,hd,hh⟩ := common_scaling (f := m.observation y) hε he
  let r := restrictAxis δ
  refine ⟨⟨r ∘ u y, r ∘ v y, δ, hd, fun i => hh (some (false,i)),
    fun i => hh (some (true,i)), ?_, ?_, r (m.auxiliary y), (hh none).1, ?_⟩⟩
  · intro j k hj
    rw [← map_moment, m.initial_moments hp hy hu hv j k hj]
    split
    · have hax : axis X = X := by simp [axis]
      rw [show r X = rescale δ (axis X) from rfl, hax, rescale_X]
    exact map_zero r
  · have e := m.lower_velocity hy 1 (p-2) (by omega) le_rfl
    have eq : derivative ∘ (r ∘ v y) = fun i => C δ * (r ∘ m.velocity y) i := by
      rw [← hv]
      exact funext fun i => restrict_Dx _ _
    rw [eq, pair_mul, ← map_pair, e, map_zero, mul_zero]
  · change (board (restrictAxis δ ∘ u y) (restrictAxis δ ∘ v y)
      (side (restrictAxis δ ∘ v y) (derivative ∘ (restrictAxis δ ∘ v y)) (C δ⁻¹))).det * _ = _
    rw [restrict_side hd, hv, ← map_board, ← RingHom.map_det]
    change r _ * r _ = _
    rw [← map_mul, auxiliary, Ring.mul_inverse_cancel _ (unit_linear (m.at_side hy)), map_one]

end Wave3.Width.Powers
end
