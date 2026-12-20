module

public import ym_mass_gap.quantum_rigidity.stress_box

/-!
Derive all Gram and tiling identities of stress-innovation.md §1 from
reflection on a finite periodic path space. The projection identity on
the positive half is the interface to conditional independence. No
translation of a conditioned field or convergence of trial vectors is used.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped ComplexInnerProductSpace Fin.NatCast
namespace YMMassGap.StressOrbit
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : ℕ} [NeZero J]

structure Circle (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (J : ℕ) where
  shift : ℕ → H → H
  reflect : H → H
  pin : H → H
  positive : H → Prop
  start : ∀ x, shift 0 x = x
  add : ∀ i j x, shift (i+j) x = shift i (shift j x)
  period : ∀ x, shift (2*J) x = x
  invariant : ∀ i x y, ⟪shift i x,shift i y⟫ = ⟪x,y⟫
  neg : ∀ i x, shift i (-x) = -shift i x
  invol : ∀ x, reflect (reflect x) = x
  reverse : ∀ i x, shift i (reflect (shift i x)) = reflect x
  project : ∀ x y, positive x → positive y → ⟪pin x,pin y⟫ = ⟪reflect x,y⟫

namespace Circle
variable (D : Circle H J)

def tile (W : H) (i : Fin J) := D.shift (2*i.val) W
def seq (x : H) (i : ℕ) := D.pin (D.shift i x)

theorem tile_zero (W : H) : D.tile W 0 = W := by
  simp [tile, D.start]

theorem stationary (W : H) (i j : Fin J) :
    (⟪D.tile W i,D.tile W (i+j)⟫).re = (⟪D.tile W 0,D.tile W j⟫).re := by
  have e : D.tile W (i+j) = D.shift (2*i.val) (D.tile W j) := by
    unfold tile
    rw [← D.add, ← Nat.mul_add, Fin.val_add]
    by_cases h : i.val+j.val < J
    · rw [Nat.mod_eq_of_lt h]
    · have h' : (i.val+j.val)%J+J = i.val+j.val := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      conv_rhs => rw [← h', Nat.mul_add, D.add, D.period]
  rw [e, tile_zero]
  exact congrArg Complex.re (D.invariant _ _ _)

omit [NeZero J] in
theorem pair (x y : H) (i j : ℕ) (hx : D.positive (D.shift i x))
    (hy : D.positive (D.shift j y)) :
    ⟪D.seq x i,D.seq y j⟫ = ⟪D.reflect x,D.shift (i+j) y⟫ := by
  unfold seq
  rw [D.project _ _ hx hy, ← D.invariant i, D.reverse, ← D.add]

omit [NeZero J] in
theorem rect {x y : H} {n m : ℕ} (hx : ∀ i ≤ n, D.positive (D.shift i x))
    (hy : ∀ i ≤ m, D.positive (D.shift i y)) :
    StressSum.Rect n m (D.seq x) (D.seq y) := by
  intro i j a b hi hj ha hb e
  rw [D.pair _ _ _ _ (hx _ hi) (hy _ hj), D.pair _ _ _ _ (hx _ ha) (hy _ hb), e]

theorem diagonal {W : H} (odd : D.reflect W = -D.shift 2 W) (i : ℕ) (hi : i+1 < J)
    (support : D.positive (D.shift i (D.reflect W))) :
    ‖D.seq (D.reflect W) i‖^2 = StressTiling.cost (D.tile W) ((i+1 : ℕ) : Fin J) := by
  have e := D.pair _ _ _ _ support support
  rw [D.invol] at e
  conv_rhs at e => rw [odd]
  unfold StressTiling.cost
  rw [tile_zero]
  have z : D.tile W ((i+1 : ℕ) : Fin J) = D.shift (i+i+2) W := by
    rw [tile, Fin.val_natCast, Nat.mod_eq_of_lt hi, show 2*(i+1) = i+i+2 by omega]
  rw [z]
  rw [D.neg, ← D.add, inner_neg_right] at e
  simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, Complex.ofReal_re, Complex.neg_re] using congrArg Complex.re e

theorem off {W : H} (odd : D.reflect W = -D.shift 2 W)
    (support : ∀ i, i+2 ≤ J → D.positive (D.shift i (D.reflect W))) :
    ∀ j ≠ (0 : Fin J), (⟪D.tile W 0,D.tile W j⟫).re ≤ 0 := by
  intro j hj
  have hp : 0 < j.val := Nat.pos_of_ne_zero (fun e => hj (Fin.ext (by simpa using e)))
  have e : ((j.val-1+1 : ℕ) : Fin J) = j := by
    rw [Nat.sub_add_cancel hp]
    exact Fin.cast_val_eq_self j
  have t := D.diagonal odd (j.val-1) (by omega) (support _ (by omega))
  rw [e, StressTiling.cost] at t
  exact neg_nonneg.mp ((sq_nonneg _).trans_eq t)

theorem witness {K q : ℕ} {W M : H} (norm : ‖W‖ = 1)
    (odd : D.reflect W = -D.shift 2 W) (size : 2*(q+2*K+1) < J)
    (trial : ∀ i, i+2 ≤ J → D.positive (D.shift i (D.reflect W)))
    (mark : ∀ i ≤ q, D.positive (D.shift i M)) :
    StressBox.Witness K q (‖D.seq M 0‖^2) (‖D.seq M 1‖^2) (‖D.seq M q‖^2)
      (2*‖⟪W,M⟫‖^2) := by
  have tv (i : ℕ) (hi : i ≤ q+2*K) := trial i (by omega)
  refine ⟨H, inferInstance, inferInstance, J, inferInstance, D.tile W, D.seq M,
    D.seq (D.reflect W), by rw [tile_zero, norm], D.stationary W, D.off odd trial,
    size, fun i hi => D.diagonal odd i (by omega) (tv i (by omega)),
    ?_, D.rect tv tv, D.rect tv mark, rfl, rfl, rfl, ?_⟩
  · intro i hi
    apply D.rect mark mark <;> omega
  · rw [D.pair _ _ _ _ (tv 0 (by omega)) (mark 0 (by omega)), D.invol, zero_add, D.start]

theorem normalize (W M : H) :
    2 * ‖⟪W,M⟫‖^2 / ‖W‖^2 = 2 * ‖⟪((‖W‖:ℂ)⁻¹) • W,M⟫‖^2 := by
  rw [inner_smul_left, norm_mul, RCLike.norm_conj, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), mul_pow, inv_pow, div_eq_mul_inv]
  ring

theorem trial_score {K q : ℕ} (W M : H)
    (linear : ∀ (c : ℂ) x, D.reflect (c • x) = c • D.reflect x)
    (move : ∀ i (c : ℂ) x, D.shift i (c • x) = c • D.shift i x)
    (closed : ∀ (c : ℂ) x, D.positive x → D.positive (c • x))
    (odd : D.reflect W = -D.shift 2 W) (size : 2*(q+2*K+1) < J)
    (trial : ∀ i, i+2 ≤ J → D.positive (D.shift i (D.reflect W)))
    (mark : ∀ i ≤ q, D.positive (D.shift i M)) :
    let s := 2 * ‖⟪W,M⟫‖^2 / ‖W‖^2
    s = 0 ∨ StressBox.Witness K q (‖D.seq M 0‖^2) (‖D.seq M 1‖^2) (‖D.seq M q‖^2) s := by
  dsimp only
  by_cases hw : W = 0
  · left
    simp [hw]
  right
  rw [normalize]
  apply D.witness _ _ size _ mark
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  · rw [linear, move, odd, smul_neg]
  · intro i hi
    rw [linear, move]
    exact closed _ _ (trial i hi)

end Circle
end YMMassGap.StressOrbit
