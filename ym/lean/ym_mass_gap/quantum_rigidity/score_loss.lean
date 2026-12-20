module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Local and collective lower bounds for the loss of score

Finite Hilbert-space arguments of ym/notes/wightman/stress-score-loss.md.
The score space can be a conditional real L² space. The Wilson moment
bounds, the good-tile event and the geometric rank estimates are inputs.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Module
open scoped InnerProductSpace
namespace YMMassGap.ScoreLoss

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : Type*} [Fintype ι]

/-- Distinct outgoing edges may have the same starting vertex. Even
invariance under every simultaneous isometry does not diagonalize a
positive form on two copies of the same representation. -/
theorem shared_vertex (u : E) (hu : u ≠ 0) :
    let Q := fun x y : E => ‖x+y‖^2
    (∀ g : E ≃ₗᵢ[ℝ] E, ∀ x y, Q (g x) (g y) = Q x y) ∧
    (∀ x y, 0 ≤ Q x y) ∧ Q u 0 > 0 ∧ Q 0 (-u) > 0 ∧ Q u (-u) = 0 := by
  dsimp only
  refine ⟨fun g x y => by rw [← map_add, g.norm_map], fun x y => sq_nonneg _, ?_⟩
  simp [pow_pos (norm_pos_iff.mpr hu) 2]

/-- For distinct sources, independent symmetry with one sign reversal suffices. -/
theorem separate (x y : E) (h : ‖x+y‖^2 = ‖-x+y‖^2) : ⟪x,y⟫_ℝ = 0 := by
  rw [norm_add_sq_real, norm_add_sq_real, norm_neg, inner_neg_left] at h
  linarith

theorem adapted (H S R J : F) {m h r : ℝ} (hh : ‖H‖ ≤ h) (hr : ‖R‖ ≤ r)
    (pair : ⟪H,S⟫_ℝ = m - ⟪R,J⟫_ℝ) :
    |m| ≤ h*‖S‖ + r*‖J‖ := by
  rw [show m = ⟪H,S⟫_ℝ + ⟪R,J⟫_ℝ by linarith]
  apply (abs_add_le _ _).trans
  exact add_le_add ((abs_real_inner_le_norm H S).trans
    (mul_le_mul_of_nonneg_right hh (norm_nonneg _)))
    ((abs_real_inner_le_norm R J).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _)))

theorem local_bound (H : ι → F) (S : F) :
    ∑ i, ⟪H i,S⟫_ℝ^2 ≤ (∑ i, ‖H i‖^2) * ‖S‖^2 := by
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _)
    (abs_real_inner_le_norm (H i) S) 2

/-- A joint bound on the derivative list and its errors is sufficient
at a fixed pin, even for directions chosen after observing the pin. -/
theorem patch (H : ι → F) (S : F) {c C β b : ℝ}
    (hC : 0 < C) (hβ : 0 < β)
    (test : c/β * b^2 ≤ ∑ i, ⟪H i,S⟫_ℝ^2)
    (cost : ∑ i, ‖H i‖^2 ≤ C/β^2) : c/C * β * b^2 ≤ ‖S‖^2 := by
  have h := test.trans ((local_bound H S).trans (mul_le_mul_of_nonneg_right cost (sq_nonneg _)))
  field_simp at h ⊢
  linarith

theorem extension (S : E →ₗ[ℝ] F) (b₀ b₁ : E) {c : ℝ}
    (localBound : c * ‖b₀‖ ≤ ‖S b₀‖) : c * ‖b₀‖ ≤ ‖S (b₀+b₁)‖ + ‖S b₁‖ :=
  localBound.trans (by simpa only [map_add, add_sub_cancel_right] using norm_sub_le (S (b₀+b₁)) (S b₁))

/-- The trace inequality for a score operator restricted to a low subspace.
The auxiliary vector is the adjoint applied to one test. -/
theorem trace_bound (S : E →ₗ[ℝ] F) {κ : Type*} [Fintype κ] {b : κ → E}
    (hb : Orthonormal ℝ b) (H : F) {a : ℝ} (ha : 0 ≤ a)
    (small : ∀ x, ‖S x‖^2 ≤ a*‖x‖^2) :
    ∑ j, ⟪H,S (b j)⟫_ℝ^2 ≤ a*‖H‖^2 := by
  let c := fun j => ⟪H,S (b j)⟫_ℝ
  let v := ∑ j, c j • b j
  have e : ‖v‖^2 = ∑ j, c j^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simpa [sq, v] using hb.inner_sum c c univ
  have p : ⟪H,S v⟫_ℝ = ‖v‖^2 := by
    rw [e]
    simp [v, map_sum, inner_sum, real_inner_smul_right, c, sq]
  change ∑ j, c j^2 ≤ _
  rw [← e]
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm H (S v)) 2
  rw [sq_abs, p, mul_pow] at h
  by_cases hv : v = 0
  · rw [hv, norm_zero, zero_pow (by decide)]
    exact mul_nonneg ha (sq_nonneg _)
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr hv) 2)
  linarith only [h, mul_le_mul_of_nonneg_left (small v) (sq_nonneg ‖H‖)]

/-- Joint lower bound by a family of approximately isolating tests at one
source. In particular no vanishing of the within-source cross terms is assumed. -/
theorem vertex (H S : ι → F) (v : ι → ℝ) {d ε L : ℝ} (hd : 0 < d)
    (hε : 0 ≤ ε) (hsmall : ε*Fintype.card ι ≤ d/2) (hL : 0 < L)
    (hdiag : ∀ i, d ≤ ⟪H i, S i⟫_ℝ)
    (hoff : ∀ i j, i ≠ j → |⟪H i,S j⟫_ℝ| ≤ ε)
    (cost : ∑ i, ‖H i‖^2 ≤ L) :
    d^2/(4*L) * ∑ i, v i^2 ≤ ‖∑ j, v j • S j‖^2 := by
  classical
  let W := ∑ j, v j • S j
  let t := ∑ i, v i^2
  have ht : 0 ≤ t := sum_nonneg fun _ _ => sq_nonneg _
  have row (i : ι) :
      d*v i^2 - ε*|v i| *(∑ j, |v j|) ≤ v i * ⟪H i,W⟫_ℝ := by
    have e : d*v i^2 = ∑ j, if j=i then d*v i^2 else 0 := by simp
    rw [e, mul_sum, ← sum_sub_distrib]
    simp only [W, inner_sum, real_inner_smul_right, mul_sum]
    apply sum_le_sum
    intro j _
    split
    · next he =>
        subst j
        linarith [mul_nonneg (mul_nonneg hε (abs_nonneg (v i))) (abs_nonneg (v i)),
          mul_le_mul_of_nonneg_left (hdiag i) (sq_nonneg (v i))]
    · next he =>
        have h := mul_le_mul_of_nonneg_left (hoff i j (Ne.symm he))
          (mul_nonneg (abs_nonneg (v i)) (abs_nonneg (v j)))
        have g := neg_abs_le (v i * (v j * ⟪H i,S j⟫_ℝ))
        rw [abs_mul, abs_mul] at g
        linarith
  have h := sum_le_sum (s := univ) (fun i _ => row i)
  rw [sum_sub_distrib, ← mul_sum, ← sum_mul, ← mul_sum] at h
  have ht' := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun i => |v i|)
  simp only [card_univ, sq_abs] at ht'
  have lo : d/2*t ≤ ∑ i, v i * ⟪H i,W⟫_ℝ := by
    dsimp [t] at *
    linarith only [h, mul_le_mul_of_nonneg_left ht' hε,
      mul_le_mul_of_nonneg_right hsmall ht]
  have hi := sum_mul_sq_le_sq_mul_sq univ v (fun i => ⟪H i,W⟫_ℝ)
  have f := (pow_le_pow_left₀ (mul_nonneg (by positivity) ht) lo 2).trans hi
  rcases ht.eq_or_lt with hz | hp
  · change _ * t ≤ _
    rw [← hz, mul_zero]
    exact sq_nonneg _
  field_simp
  have g := (local_bound H W).trans (mul_le_mul_of_nonneg_right cost (sq_nonneg _))
  apply le_of_mul_le_mul_left _ hp
  dsimp [t,W] at *
  linarith only [f, mul_le_mul_of_nonneg_left g ht]

theorem sources (w : ι → F) (independent : ∀ i j, i ≠ j → ⟪w i,w j⟫_ℝ = 0) :
    ‖∑ i, w i‖^2 = ∑ i, ‖w i‖^2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  apply sum_congr rfl
  intro i _
  rw [inner_sum, sum_eq_single i, real_inner_self_eq_norm_sq]
  · exact fun j _ h => independent i j (Ne.symm h)
  · simp

theorem discarded (σ : ι → ℝ) (hσ : ∀ i, 0 ≤ σ i) {s r C V : ℝ} (hs : 0 < s)
    (hr : 0 < r) (cost : ∑ i, σ i ≤ C*V/r^2) :
    ((univ.filter fun i => s/(2*r) < σ i).card : ℝ) ≤ 2*C*V/(s*r) := by
  let J := univ.filter fun i => s/(2*r) < σ i
  have h : ∑ _i ∈ J, s/(2*r) ≤ C*V/r^2 :=
    (sum_le_sum fun i hi => (mem_filter.mp hi).2.le).trans
      ((sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun i _ _ => hσ i)).trans cost)
  rw [sum_const, nsmul_eq_mul] at h
  change (J.card : ℝ) ≤ _
  field_simp at h ⊢
  linarith

variable [FiniteDimensional ℝ E]

theorem intersection (S : E →ₗ[ℝ] F) (H : ι → F) (U L : Submodule ℝ E)
    {a b : ℝ} (ha : 0 ≤ a)
    (small : ∀ x ∈ L, ‖S x‖^2 ≤ a*‖x‖^2)
    (large : ∀ x ∈ U, b*‖x‖^2 ≤ ∑ i, ⟪H i,S x⟫_ℝ^2) :
    (finrank ℝ ↥(U ⊓ L : Submodule ℝ E) : ℝ)*b ≤ a*∑ i, ‖H i‖^2 := by
  let R := U ⊓ L
  let B := stdOrthonormalBasis ℝ R
  let T := S.comp R.subtype
  have h (i : ι) := trace_bound T B.orthonormal (H i) ha
    (fun x => small x x.property.2)
  have g (j : Fin (finrank ℝ R)) : b ≤ ∑ i, ⟪H i,T (B j)⟫_ℝ^2 := by
    have e := large (B j) (B j).property.1
    rw [Submodule.norm_coe, B.orthonormal.norm_eq_one j, one_pow, mul_one] at e
    exact e
  have f := sum_le_sum (s:=univ) (fun j _ => g j)
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, sum_comm] at f
  rw [mul_sum]
  exact f.trans (sum_le_sum fun i _ => h i)

/-- Count a low horizontal subspace after taking out vertical directions.
Inputs concern one pin with the post-truncation derivative bound and test cost. -/
theorem horizontal (S : E →ₗ[ℝ] F) (H : ι → F) (U Z W : Submodule ℝ E)
    {d V β a s C η : ℝ} (hβ : 0 < β) (ha : 0 < a) (hs : 0 < s) (hV : 0 ≤ V)
    (tiny : a*C ≤ η*s^2/16) (volume : d ≤ η*V/4)
    (ambient : (finrank ℝ E : ℝ) = 3*d*V)
    (vertical : d*(V-1) ≤ (finrank ℝ Z : ℝ)) (ind : Disjoint Z W)
    (kept : (2*d-η/2)*V ≤ (finrank ℝ U : ℝ))
    (small : ∀ x ∈ Z ⊔ W, ‖S x‖^2 ≤ a*β*‖x‖^2)
    (large : ∀ x ∈ U, s^2/(4*β)*‖x‖^2 ≤ ∑ i, ⟪H i,S x⟫_ℝ^2)
    (cost : ∑ i, ‖H i‖^2 ≤ C*V/β^2) :
    (finrank ℝ W : ℝ) ≤ η*V := by
  let L := Z ⊔ W
  have bound := (intersection S H U L (mul_pos ha hβ).le small large).trans
    (mul_le_mul_of_nonneg_left cost (mul_pos ha hβ).le)
  have size : (finrank ℝ ↥(U ⊓ L : Submodule ℝ E) : ℝ) ≤ η*V/4 := by
    field_simp at bound
    apply le_of_mul_le_mul_left _ (pow_pos hs 2)
    linarith only [bound, mul_le_mul_of_nonneg_right tiny hV]
  have add : finrank ℝ L = finrank ℝ Z + finrank ℝ W := by
    have e := Submodule.finrank_sup_add_finrank_inf_eq Z W
    rw [ind.eq_bot, finrank_bot, add_zero] at e
    exact e
  have dim : finrank ℝ U + (finrank ℝ Z + finrank ℝ W) ≤
      finrank ℝ E + finrank ℝ ↥(U ⊓ L : Submodule ℝ E) := by
    rw [← add, ← Submodule.finrank_sup_add_finrank_inf_eq]
    exact Nat.add_le_add_right (Submodule.finrank_le _) _
  have dim' : (finrank ℝ U : ℝ) + (finrank ℝ Z + (finrank ℝ W : ℝ)) ≤
      finrank ℝ E + (finrank ℝ ↥(U ⊓ L : Submodule ℝ E) : ℝ) := by exact_mod_cast dim
  linarith only [dim', volume, ambient, vertical, kept, size]


/-- Equation (2) at the level of test functions. The functional includes
the multiplier J. The two weighted integration by parts identities are
inputs, with the second already expanded by the exponential chain rule. -/
theorem transfer {G : Type*} [AddCommGroup G] [Module ℝ G] (M : G →ₗ[ℝ] ℝ)
    (diff div lap div₂ grad vv hess : G) {β : ℝ} (hβ : 0 < β)
    (first : M div = -β*M grad)
    (second : M div₂ = β^2*M vv + β*M hess) :
    M (diff - β⁻¹ • div + (1/(2*β)) • lap + (1/(2*β^2)) • div₂) =
      M (diff + grad + (1/2 : ℝ) • vv + (1/(2*β)) • (lap + hess)) := by
  simp only [map_add, map_sub, map_smul, smul_eq_mul, first, second]
  field_simp
  ring

/-- Derive (4) from conditional factorization, integration by parts at X,
and the transfer for the combined multiplier. -/
theorem pairing (H R aU₁ aU₂ aU Da : F) (m : ℝ)
    (factor : ⟪H,aU₁⟫_ℝ = ⟪H,aU⟫_ℝ)
    (ibp : ⟪H,Da⟫_ℝ - m + ⟪H,aU⟫_ℝ = 0)
    (replace : ⟪H,Da+aU₂⟫_ℝ = ⟪R,Da+aU₂⟫_ℝ) :
    ⟪H,aU₁-aU₂⟫_ℝ = m - ⟪R,Da+aU₂⟫_ℝ := by
  rw [← replace, inner_add_right, inner_sub_right, factor]
  linarith

/-- Conditional equation (6) tested against one multiplier. -/
theorem conditional_pairing (H R aU₁ aU₂ aU Da : F) (m derivative : ℝ)
    (factor : ⟪H,aU₁⟫_ℝ = ⟪H,aU⟫_ℝ)
    (ibp : ⟪H,Da⟫_ℝ - m + ⟪H,aU⟫_ℝ = 0)
    (replace : ⟪H,Da+aU₂⟫_ℝ = ⟪R,Da+aU₂⟫_ℝ)
    (residual : ⟪R,Da⟫_ℝ + derivative + ⟪R,aU⟫_ℝ = 0) :
    ⟪H,aU₁-aU₂⟫_ℝ = m + (derivative + ⟪R,aU-aU₂⟫_ℝ) := by
  rw [pairing H R aU₁ aU₂ aU Da m factor ibp replace, inner_add_right, inner_sub_right]
  linarith

omit [InnerProductSpace ℝ F] in
/-- Uniform error absorption for the norm of the derivative list.
Here r is the square root of the coupling. -/
theorem absorb (A E' : F) {s r b : ℝ} (hr : 0 < r)
    (main : s/r*b ≤ ‖A‖) (err : ‖E'‖ ≤ s/(2*r)*b) :
    s/(2*r)*b ≤ ‖A + E'‖ := by
  have h := norm_sub_le (A+E') E'
  rw [add_sub_cancel_right] at h
  field_simp at main err ⊢
  linarith only [main, err, mul_le_mul_of_nonneg_right h hr.le]

/-- A common test yields the order-β lower bound for the summed
gradient pairing. r denotes √β. -/
theorem gradient (H : F) (A : ι → F) {r c C : ℝ} (hr : 0 < r)
    (hc : 0 < c) (hC : 0 < C) (cost : ‖H‖ ≤ C/r^2)
    (signal : c/r ≤ ∑ i, ⟪H,A i⟫_ℝ) :
    (c/C)^2 * r^2 ≤ ‖∑ i, A i‖^2 := by
  rw [← inner_sum] at signal
  have h := signal.trans ((le_abs_self _).trans ((abs_real_inner_le_norm H _).trans
    (mul_le_mul_of_nonneg_right cost (norm_nonneg _))))
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity) _ 2
  field_simp at h ⊢
  linarith

end YMMassGap.ScoreLoss
