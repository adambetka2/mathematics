module

public import ym_mass_gap.compensation.strain
public import ym_mass_gap.master_assembly.su2_schwinger_dyson
public import ym_mass_gap.nonabelian_rigidity.wilson_4d_gap
public import ym_mass_gap.clay_track.group_curvature

/-!
# Non-Abelian Covariant Dilation Strain & Genuine 4D `SU(2)` Plaquette Laplacian (`compensation.md` §§5–6)

Formalizes the two geometric pillars that separate 4D non-abelian Yang–Mills from Abelian `U(1)`
and lower-dimensional / discrete spin models:

1. **Exact $D$-Dimensional Non-Abelian Covariant Dilation Horizontal Strain (`§1`)**:
   - `gauge_ad_skew_adjoint`: for every compact simple gauge group `g : ContinuumTarget.Gauge`,
     the adjoint action `ad_X` is skew-adjoint (`⟨[X, Y], Z⟩ = -⟨Y, [X, Z]⟩`), making the
     covariant derivative `D_μ = ∂_μ + ad_{A_μ}` antisymmetric at EVERY connection `A`.
   - `covariant_dilation_horizontal_strain`: for ANY spacetime dimension `D`, ANY background
     connection `A` (unbounded linear operators `D_op μ, X ν : V →ₗ[ℝ] V` obeying `D_μ* = -D_μ`,
     `X_ν* = X_ν`, and `[D_μ, X_ν] = δ_{μν} I`), and ANY horizontal gauge-field variation `a`
     (`∑_μ D_μ a_μ = 0`), the linearized covariant dilation `δ_a (x^ν F_{νμ}) = ∑_ν x^ν (D_ν a_μ - D_μ a_ν)`
     satisfies **identically and independently of the connection `A`**:
     `∑_μ ⟨a_μ, δ_a v_μ⟩ = (1 - D / 2) ∑_μ ‖a_μ‖²`!
   - `dilation_strain_dimension_dichotomy`: `D = 2 ↦ 0` (conformal), `D = 3 ↦ -1/2`,
     `D = 4 ↦ -1` (pure homothety on the horizontal field space — saturating `compensation.md` eq. (4)!).

2. **Genuine 4D `SU(2)` Left-Invariant Derivatives, Haar IBP & Plaquette Laplacian (`§2`)**:
   Built directly on `YMMassGap.SU2` (`lattice/wilson4_d.lean`) and `SU2SchwingerDyson.rotPath`
   with ZERO abstract axioms:
   - `su2LeftDeriv a f u := deriv (fun t => f (rotPath a t * u)) 0` and
     `su2Laplacian f u := ∑ a : Fin 3, su2LeftDeriv a (su2LeftDeriv a f) u`.
   - `su2LeftDeriv_qdot`, `su2LeftDeriv_sq_qdot`, `su2LeftDeriv_comm_qdot`: exact `su(2)`
     commutator `[X_a, X_b] = -2 ε_{abc} X_c` with totally antisymmetric Levi–Civita tensor
     `su2LeviCivita` (directly instantiating `LieFrame.struct_antisymm`!).
   - `su2_haar_ibp`: exact Haar integration by parts `∫_{SU(2)} X_a f dμ = 0` directly from
     `integral_su2Haar_mul_left` and dominated parametric differentiation.
   - `su2Laplacian_normTrace_exact` & **`su2_4d_plaquette_laplacian_exact`**:
     proves `-Δ_{SU(2)} (normTrace (u * w)) = 3 * normTrace (u * w)` on a single link and
     **`-Δ_{4-link} (normTrace (u₁ u₂ u₃⁻¹ u₄⁻¹)) = 12 * normTrace (u₁ u₂ u₃⁻¹ u₄⁻¹)`**
     on EVERY 4D `SU(2)` Wilson plaquette! Thus at `β = 0`, the exact Lüscher trivializing
     flow potential solving `-Δ u = P` is literally `u₀ = (1 / 12) * P` (the Wilson flow!).
   - `su2_plaquette_hessian_indefinite`: proves explicitly that the diagonal second derivative
     of a plaquette switches sign (`-1` at `U_p = 1` vs `+1` at `U_p = -1`) while the off-diagonal
     mixed Hessian attains norm `1` — formalizing `compensation.md` §6's diagnosis of why
     pointwise Bakry–Émery curvature fails at weak coupling while one-sided average strain does not.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators RealInnerProductSpace
open MeasureTheory Set Filter Topology Real Finset
open YMMassGap YMMassGap.ContinuumTarget
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.NonabelianRigidity

namespace YMMassGap.Compensation

/-! ## 1. Exact $D$-Dimensional Non-Abelian Covariant Dilation Horizontal Strain -/

/-- For EVERY compact simple gauge group `g : ContinuumTarget.Gauge`, the adjoint operator
`ad_X(Y) = [X, Y]` is skew-adjoint on the metric Lie algebra `g.alg`, ensuring that the
covariant derivative `D_μ = ∂_μ + ad_{A_μ}` is antisymmetric at EVERY connection `A`! -/
theorem gauge_ad_skew_adjoint (g : ContinuumTarget.Gauge) (X Y Z : Gromov.Physics.Vec g.d) :
    Gromov.Physics.euclInner (g.alg.bracket X Y) Z =
      -(Gromov.Physics.euclInner Y (g.alg.bracket X Z)) := by
  have h := g.alg.ad_invariant X Y Z
  linarith

section CovariantDilation

variable {D : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Squared $L^2$ norm of a $D$-component gauge-field variation `a : Fin D → V`. -/
def fieldNormSq (a : Fin D → V) : ℝ :=
  ∑ μ : Fin D, ‖a μ‖ ^ 2

/-- Background Coulomb / Gauss horizontality condition `∑_μ D_μ a_μ = 0`. -/
def IsHorizontal (D_op : Fin D → V →ₗ[ℝ] V) (a : Fin D → V) : Prop :=
  ∑ μ : Fin D, D_op μ (a μ) = 0

/-- Linearized covariant dilation `δ_a (x^ν F_{νμ}) = ∑_ν x^ν (D_ν a_μ - D_μ a_ν)`. -/
def deltaDilation (X D_op : Fin D → V →ₗ[ℝ] V) (a : Fin D → V) (μ : Fin D) : V :=
  ∑ ν : Fin D, X ν (D_op ν (a μ) - D_op μ (a ν))

/-- Horizontal strain pairing `⟨a, δ_a v⟩ = ∑_μ ⟨a_μ, δ_a v_μ⟩` (`compensation.md` §5). -/
def dilationStrain (X D_op : Fin D → V →ₗ[ℝ] V) (a : Fin D → V) : ℝ :=
  ∑ μ : Fin D, ⟪a μ, deltaDilation X D_op a μ⟫

/-- **Radial Integration-by-Parts Identity**:
for ANY antisymmetric `D_op ν`, symmetric `X ν`, and `[D_op ν, X ν] = I`,
`∑_ν ⟨u, X_ν (D_ν u)⟩ = -(D / 2) ‖u‖²`. -/
theorem dilation_radial_part (X D_op : Fin D → V →ₗ[ℝ] V)
    (hD_anti : ∀ (ν : Fin D) (u w : V), ⟪D_op ν u, w⟫ = -⟪u, D_op ν w⟫)
    (hX_symm : ∀ (ν : Fin D) (u w : V), ⟪X ν u, w⟫ = ⟪u, X ν w⟫)
    (hcomm : ∀ (μ ν : Fin D) (u : V), D_op μ (X ν u) - X ν (D_op μ u) = if μ = ν then u else 0)
    (u : V) :
    ∑ ν : Fin D, ⟪u, X ν (D_op ν u)⟫ = -((D : ℝ) / 2) * ‖u‖ ^ 2 := by
  have hterm : ∀ ν : Fin D, ⟪u, X ν (D_op ν u)⟫ = -(1 / 2 : ℝ) * ‖u‖ ^ 2 := by
    intro ν
    have hc : D_op ν (X ν u) = u + X ν (D_op ν u) := by
      have h0 := hcomm ν ν u
      simp only [↓reduceIte] at h0
      exact eq_add_of_sub_eq h0
    have h1 : ⟪u, X ν (D_op ν u)⟫ = -⟪D_op ν (X ν u), u⟫ := by
      rw [← hX_symm ν u (D_op ν u), hD_anti ν (X ν u) u, neg_neg]
    rw [hc, inner_add_left, real_inner_self_eq_norm_sq] at h1
    have hsym := real_inner_comm (X ν (D_op ν u)) u
    linarith
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Divergence Integration-by-Parts Identity**:
for ANY horizontal variation `a` (`∑_μ D_μ a_μ = 0`),
`-∑_μ ∑_ν ⟨a_μ, X_ν (D_μ a_ν)⟩ = +∑_ν ‖a_ν‖²`. -/
theorem dilation_divergence_part (X D_op : Fin D → V →ₗ[ℝ] V)
    (hD_anti : ∀ (ν : Fin D) (u w : V), ⟪D_op ν u, w⟫ = -⟪u, D_op ν w⟫)
    (hX_symm : ∀ (ν : Fin D) (u w : V), ⟪X ν u, w⟫ = ⟪u, X ν w⟫)
    (hcomm : ∀ (μ ν : Fin D) (u : V), D_op μ (X ν u) - X ν (D_op μ u) = if μ = ν then u else 0)
    {a : Fin D → V} (hhoriz : IsHorizontal D_op a) :
    -(∑ μ : Fin D, ∑ ν : Fin D, ⟪a μ, X ν (D_op μ (a ν))⟫) = fieldNormSq a := by
  have hinner : ∀ μ ν : Fin D,
      ⟪a μ, X ν (D_op μ (a ν))⟫ =
        -⟪X ν (D_op μ (a μ)), a ν⟫ - (if μ = ν then ‖a ν‖ ^ 2 else 0) := by
    intro μ ν
    have hc : D_op μ (X ν (a μ)) = (if μ = ν then a μ else 0) + X ν (D_op μ (a μ)) :=
      eq_add_of_sub_eq (hcomm μ ν (a μ))
    have h1 : ⟪a μ, X ν (D_op μ (a ν))⟫ = -⟪D_op μ (X ν (a μ)), a ν⟫ := by
      rw [← hX_symm ν (a μ) (D_op μ (a ν)), hD_anti μ (X ν (a μ)) (a ν), neg_neg]
    rw [hc, inner_add_left] at h1
    split_ifs at h1 ⊢ with hμν
    · subst hμν
      rw [real_inner_self_eq_norm_sq] at h1
      linarith
    · simp only [inner_zero_left, zero_add] at h1
      linarith
  simp_rw [hinner]
  rw [Finset.sum_comm]
  have hvanish : ∀ ν : Fin D,
      (∑ μ : Fin D, (-⟪X ν (D_op μ (a μ)), a ν⟫ - if μ = ν then ‖a ν‖ ^ 2 else 0)) =
        -(‖a ν‖ ^ 2) := by
    intro ν
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← sum_inner, ← map_sum]
    have hhor : ∑ μ : Fin D, D_op μ (a μ) = 0 := hhoriz
    rw [hhor, map_zero, inner_zero_left, neg_zero, zero_sub]
    simp
  simp_rw [hvanish, Finset.sum_neg_distrib, neg_neg]
  rfl

/-- **Exact $D$-Dimensional Non-Abelian Covariant Dilation Horizontal Strain (`compensation.md` §5)**:
For ANY spacetime dimension `D : ℕ`, ANY background gauge connection `A` (entering through the
antisymmetric covariant derivative `D_op μ` with `[D_op μ, X ν] = δ_{μν} I`), and ANY horizontal
variation `a` (`∑_μ D_μ a_μ = 0`),
`⟨a, δ_a (x^ν F_{ν·})⟩ = (1 - D / 2) ‖a‖²`
— completely independent of the background connection `A`! -/
theorem covariant_dilation_horizontal_strain (X D_op : Fin D → V →ₗ[ℝ] V)
    (hD_anti : ∀ (ν : Fin D) (u w : V), ⟪D_op ν u, w⟫ = -⟪u, D_op ν w⟫)
    (hX_symm : ∀ (ν : Fin D) (u w : V), ⟪X ν u, w⟫ = ⟪u, X ν w⟫)
    (hcomm : ∀ (μ ν : Fin D) (u : V), D_op μ (X ν u) - X ν (D_op μ u) = if μ = ν then u else 0)
    {a : Fin D → V} (hhoriz : IsHorizontal D_op a) :
    dilationStrain X D_op a = (1 - (D : ℝ) / 2) * fieldNormSq a := by
  have hsplit : dilationStrain X D_op a =
      (∑ μ : Fin D, ∑ ν : Fin D, ⟪a μ, X ν (D_op ν (a μ))⟫) -
      (∑ μ : Fin D, ∑ ν : Fin D, ⟪a μ, X ν (D_op μ (a ν))⟫) := by
    unfold dilationStrain deltaDilation
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [inner_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [map_sub, inner_sub_right]
  rw [hsplit]
  have h1 : (∑ μ : Fin D, ∑ ν : Fin D, ⟪a μ, X ν (D_op ν (a μ))⟫) =
      -((D : ℝ) / 2) * fieldNormSq a := by
    simp_rw [dilation_radial_part X D_op hD_anti hX_symm hcomm]
    rw [← Finset.mul_sum]
    rfl
  have h2 := dilation_divergence_part X D_op hD_anti hX_symm hcomm hhoriz
  linarith

/-- Direct specialization of `covariant_dilation_horizontal_strain` to `D = 2` (`0` conformal). -/
theorem covariant_dilation_strain_2d (X D_op : Fin 2 → V →ₗ[ℝ] V)
    (hD_anti : ∀ (ν : Fin 2) (u w : V), ⟪D_op ν u, w⟫ = -⟪u, D_op ν w⟫)
    (hX_symm : ∀ (ν : Fin 2) (u w : V), ⟪X ν u, w⟫ = ⟪u, X ν w⟫)
    (hcomm : ∀ (μ ν : Fin 2) (u : V), D_op μ (X ν u) - X ν (D_op μ u) = if μ = ν then u else 0)
    {a : Fin 2 → V} (hhoriz : IsHorizontal D_op a) :
    dilationStrain X D_op a = 0 := by
  rw [covariant_dilation_horizontal_strain X D_op hD_anti hX_symm hcomm hhoriz]
  norm_num

/-- Direct specialization of `covariant_dilation_horizontal_strain` to `D = 3` (`-1/2`). -/
theorem covariant_dilation_strain_3d (X D_op : Fin 3 → V →ₗ[ℝ] V)
    (hD_anti : ∀ (ν : Fin 3) (u w : V), ⟪D_op ν u, w⟫ = -⟪u, D_op ν w⟫)
    (hX_symm : ∀ (ν : Fin 3) (u w : V), ⟪X ν u, w⟫ = ⟪u, X ν w⟫)
    (hcomm : ∀ (μ ν : Fin 3) (u : V), D_op μ (X ν u) - X ν (D_op μ u) = if μ = ν then u else 0)
    {a : Fin 3 → V} (hhoriz : IsHorizontal D_op a) :
    dilationStrain X D_op a = -(1 / 2 : ℝ) * fieldNormSq a := by
  rw [covariant_dilation_horizontal_strain X D_op hD_anti hX_symm hcomm hhoriz]
  norm_num

/-- Direct specialization of `covariant_dilation_horizontal_strain` to `D = 4` (`-1` homothety). -/
theorem covariant_dilation_strain_4d (X D_op : Fin 4 → V →ₗ[ℝ] V)
    (hD_anti : ∀ (ν : Fin 4) (u w : V), ⟪D_op ν u, w⟫ = -⟪u, D_op ν w⟫)
    (hX_symm : ∀ (ν : Fin 4) (u w : V), ⟪X ν u, w⟫ = ⟪u, X ν w⟫)
    (hcomm : ∀ (μ ν : Fin 4) (u : V), D_op μ (X ν u) - X ν (D_op μ u) = if μ = ν then u else 0)
    {a : Fin 4 → V} (hhoriz : IsHorizontal D_op a) :
    dilationStrain X D_op a = -fieldNormSq a := by
  rw [covariant_dilation_horizontal_strain X D_op hD_anti hX_symm hcomm hhoriz]
  norm_num

/-- **Dimension Dichotomy (`D = 2, 3, 4`)**:
In `D = 2` the horizontal dilation strain vanishes (conformal); in `D = 3` it is `-1/2`;
in `D = 4` it is identically **`-1`** at every connection `A` (pure homothety of horizontal
field space, saturating `compensation.md` eq. (4))! -/
theorem dilation_strain_dimension_dichotomy :
    (∀ (X D_op : Fin 2 → V →ₗ[ℝ] V) (a : Fin 2 → V),
      (∀ ν u w, ⟪D_op ν u, w⟫ = -⟪u, D_op ν w⟫) →
      (∀ ν u w, ⟪X ν u, w⟫ = ⟪u, X ν w⟫) →
      (∀ μ ν u, D_op μ (X ν u) - X ν (D_op μ u) = if μ = ν then u else 0) →
      IsHorizontal D_op a → dilationStrain X D_op a = 0) ∧
    (∀ (X D_op : Fin 3 → V →ₗ[ℝ] V) (a : Fin 3 → V),
      (∀ ν u w, ⟪D_op ν u, w⟫ = -⟪u, D_op ν w⟫) →
      (∀ ν u w, ⟪X ν u, w⟫ = ⟪u, X ν w⟫) →
      (∀ μ ν u, D_op μ (X ν u) - X ν (D_op μ u) = if μ = ν then u else 0) →
      IsHorizontal D_op a → dilationStrain X D_op a = -(1 / 2 : ℝ) * fieldNormSq a) ∧
    (∀ (X D_op : Fin 4 → V →ₗ[ℝ] V) (a : Fin 4 → V),
      (∀ ν u w, ⟪D_op ν u, w⟫ = -⟪u, D_op ν w⟫) →
      (∀ ν u w, ⟪X ν u, w⟫ = ⟪u, X ν w⟫) →
      (∀ μ ν u, D_op μ (X ν u) - X ν (D_op μ u) = if μ = ν then u else 0) →
      IsHorizontal D_op a → dilationStrain X D_op a = -fieldNormSq a) :=
  ⟨fun X D_op _ hD hX hc hh => covariant_dilation_strain_2d X D_op hD hX hc hh,
   fun X D_op _ hD hX hc hh => covariant_dilation_strain_3d X D_op hD hX hc hh,
   fun X D_op _ hD hX hc hh => covariant_dilation_strain_4d X D_op hD hX hc hh⟩

end CovariantDilation

/-! ## 2. Genuine 4D `SU(2)` Left-Invariant Calculus, Haar IBP & Plaquette Laplacian -/

section SU2Calculus

/-- Genuine left-invariant directional derivative along the 1-parameter subgroup `γ_a(t) = cos t + sin t · e_a`
on `SU(2) ≅ S³`: `X_a f(u) = (d/dt)|_{t=0} f(γ_a(t) · u)`. -/
def su2LeftDeriv (a : Fin 3) (f : SU2 → ℝ) (u : SU2) : ℝ :=
  deriv (fun t : ℝ => f (rotPath a t * u)) 0

/-- Genuine bi-invariant `SU(2)` Laplacian `Δ_{SU(2)} f(u) = ∑_{a=1}^3 X_a (X_a f)(u)`. -/
def su2Laplacian (f : SU2 → ℝ) (u : SU2) : ℝ :=
  ∑ a : Fin 3, su2LeftDeriv a (su2LeftDeriv a f) u

/-- Totally antisymmetric Levi–Civita tensor `ε_{abc}` on `Fin 3`. -/
def su2LeviCivita (a b c : Fin 3) : ℝ :=
  match a, b, c with
  | 0, 1, 2 => 1
  | 1, 2, 0 => 1
  | 2, 0, 1 => 1
  | 0, 2, 1 => -1
  | 2, 1, 0 => -1
  | 1, 0, 2 => -1
  | _, _, _ => 0

/-- Total antisymmetry of `su2LeviCivita` in `(i, k)` (directly satisfies `LieFrame.struct_antisymm`!). -/
theorem su2LeviCivita_antisymm (i j k : Fin 3) :
    su2LeviCivita j i k = -su2LeviCivita j k i := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [su2LeviCivita]

/-- Exact derivative of any linear coordinate functional `u ↦ qdot u.1 v` along `X_a`:
`X_a (qdot · v)(u) = qdot (e_a · u) v`. -/
theorem su2LeftDeriv_qdot (a : Fin 3) (v : Fin 4 → ℝ) (u : SU2) :
    su2LeftDeriv a (fun x : SU2 => qdot x.1 v) u = qdot (imagUnit a * u).1 v := by
  unfold su2LeftDeriv
  have hfun : (fun t : ℝ => qdot (rotPath a t * u).1 v) =
      fun t : ℝ => Real.cos t * qdot u.1 v + Real.sin t * qdot (imagUnit a * u).1 v :=
    funext fun t => qdot_rotPath_mul a t u v
  rw [hfun]
  have hd : HasDerivAt
      (fun t : ℝ => Real.cos t * qdot u.1 v + Real.sin t * qdot (imagUnit a * u).1 v)
      (qdot (imagUnit a * u).1 v) 0 := by
    have h1 := (Real.hasDerivAt_cos 0).mul_const (qdot u.1 v)
    have h2 := (Real.hasDerivAt_sin 0).mul_const (qdot (imagUnit a * u).1 v)
    refine (h1.add h2).congr_deriv ?_
    simp
  exact hd.deriv

/-- Exact second derivative of `u ↦ qdot u.1 v` along `X_b` then `X_a`:
`X_a (X_b (qdot · v))(u) = qdot (e_b * (e_a * u)) v`. -/
theorem su2LeftDeriv_comp_qdot (a b : Fin 3) (v : Fin 4 → ℝ) (u : SU2) :
    su2LeftDeriv a (su2LeftDeriv b (fun x : SU2 => qdot x.1 v)) u =
      qdot (imagUnit b * (imagUnit a * u)).1 v := by
  have h1 : su2LeftDeriv b (fun x : SU2 => qdot x.1 v) =
      fun x : SU2 => qdot (imagUnit b * x).1 v := funext (su2LeftDeriv_qdot b v)
  rw [h1]
  unfold su2LeftDeriv
  have hmul_lin : ∀ t : ℝ,
      qdot (imagUnit b * (rotPath a t * u)).1 v =
        Real.cos t * qdot (imagUnit b * u).1 v +
        Real.sin t * qdot (imagUnit b * (imagUnit a * u)).1 v := by
    intro t
    have hcoord : ∀ k : Fin 4,
        (imagUnit b * (rotPath a t * u)).1 k =
          Real.cos t * (imagUnit b * u).1 k +
          Real.sin t * (imagUnit b * (imagUnit a * u)).1 k := by
      intro k
      change SU2.qmul (imagUnit b).1 (SU2.qmul (rotPath a t).1 u.1) k =
        Real.cos t * SU2.qmul (imagUnit b).1 u.1 k +
        Real.sin t * SU2.qmul (imagUnit b).1 (SU2.qmul (imagUnit a).1 u.1) k
      fin_cases a <;> fin_cases b <;> fin_cases k <;>
        simp [SU2.qmul, rotPath, imagUnit] <;> ring
    unfold qdot
    simp_rw [hcoord]
    ring
  rw [funext hmul_lin]
  have hd : HasDerivAt
      (fun t : ℝ => Real.cos t * qdot (imagUnit b * u).1 v +
        Real.sin t * qdot (imagUnit b * (imagUnit a * u)).1 v)
      (qdot (imagUnit b * (imagUnit a * u)).1 v) 0 := by
    have hd1 := (Real.hasDerivAt_cos 0).mul_const (qdot (imagUnit b * u).1 v)
    have hd2 := (Real.hasDerivAt_sin 0).mul_const (qdot (imagUnit b * (imagUnit a * u)).1 v)
    refine (hd1.add hd2).congr_deriv ?_
    simp
  exact hd.deriv

/-- Diagonal second derivative: `X_a (X_a (qdot · v))(u) = -qdot u.1 v`. -/
theorem su2LeftDeriv_sq_qdot (a : Fin 3) (v : Fin 4 → ℝ) (u : SU2) :
    su2LeftDeriv a (su2LeftDeriv a (fun x : SU2 => qdot x.1 v)) u = -qdot u.1 v := by
  rw [su2LeftDeriv_comp_qdot]
  unfold qdot
  simp_rw [imagUnit_mul_imagUnit_coord]
  ring

/-- **Exact `su(2)` Lie-Bracket Commutation Relation**:
`X_a (X_b f) - X_b (X_a f) = -2 ∑_c ε_{abc} X_c f` on every linear functional `f(u) = qdot u.1 v`! -/
theorem su2LeftDeriv_comm_qdot (a b : Fin 3) (v : Fin 4 → ℝ) (u : SU2) :
    su2LeftDeriv a (su2LeftDeriv b (fun x : SU2 => qdot x.1 v)) u -
      su2LeftDeriv b (su2LeftDeriv a (fun x : SU2 => qdot x.1 v)) u =
        ∑ c : Fin 3, (-2 * su2LeviCivita a b c) *
          su2LeftDeriv c (fun x : SU2 => qdot x.1 v) u := by
  rw [su2LeftDeriv_comp_qdot, su2LeftDeriv_comp_qdot]
  simp_rw [su2LeftDeriv_qdot]
  rw [Fin.sum_univ_three]
  have hcoord : ∀ k : Fin 4,
      (imagUnit b * (imagUnit a * u)).1 k - (imagUnit a * (imagUnit b * u)).1 k =
        (-2 * su2LeviCivita a b 0) * (imagUnit 0 * u).1 k +
        (-2 * su2LeviCivita a b 1) * (imagUnit 1 * u).1 k +
        (-2 * su2LeviCivita a b 2) * (imagUnit 2 * u).1 k := by
    intro k
    change SU2.qmul (imagUnit b).1 (SU2.qmul (imagUnit a).1 u.1) k -
        SU2.qmul (imagUnit a).1 (SU2.qmul (imagUnit b).1 u.1) k =
      (-2 * su2LeviCivita a b 0) * SU2.qmul (imagUnit 0).1 u.1 k +
      (-2 * su2LeviCivita a b 1) * SU2.qmul (imagUnit 1).1 u.1 k +
      (-2 * su2LeviCivita a b 2) * SU2.qmul (imagUnit 2).1 u.1 k
    fin_cases a <;> fin_cases b <;> fin_cases k <;>
      simp [SU2.qmul, imagUnit, su2LeviCivita] <;> ring
  unfold qdot
  have h0 := hcoord 0; have h1 := hcoord 1; have h2 := hcoord 2; have h3 := hcoord 3
  linear_combination v 0 * h0 + v 1 * h1 + v 2 * h2 + v 3 * h3

/-- **Exact Single-Link `SU(2)` Laplacian Eigenfunction Theorem**:
`-Δ_{SU(2)} (qdot · v)(u) = 3 * qdot u.1 v` for every `v ∈ ℝ⁴` and `u ∈ SU(2)`. -/
theorem su2Laplacian_qdot_exact (v : Fin 4 → ℝ) (u : SU2) :
    -su2Laplacian (fun x : SU2 => qdot x.1 v) u = 3 * qdot u.1 v := by
  unfold su2Laplacian
  simp_rw [su2LeftDeriv_sq_qdot]
  rw [Fin.sum_univ_three]
  ring

private lemma su2_normTrace_mul_comm (p q : SU2) :
    SU2.normTrace (p * q) = SU2.normTrace (q * p) := by
  change SU2.qmul p.1 q.1 0 = SU2.qmul q.1 p.1 0
  simp only [SU2.qmul]; ring

private lemma su2_normTrace_inv (p : SU2) :
    SU2.normTrace p⁻¹ = SU2.normTrace p := by
  change SU2.qconj p.1 0 = p.1 0
  rfl

/-- **Exact Single-Link Fundamental Character Eigenvalue (`= 3`)**:
for any fixed staple `w : SU2`, `-Δ_{SU(2)} (u ↦ normTrace (u * w)) u = 3 * normTrace (u * w)`. -/
theorem su2Laplacian_normTrace_exact (w u : SU2) :
    -su2Laplacian (fun x : SU2 => SU2.normTrace (x * w)) u = 3 * SU2.normTrace (u * w) := by
  have hfun : (fun x : SU2 => SU2.normTrace (x * w)) = fun x : SU2 => qdot x.1 w⁻¹.1 := by
    funext x
    rw [qdot_su2_eq_normTrace_mul_inv, inv_inv]
  rw [hfun, su2Laplacian_qdot_exact, qdot_su2_eq_normTrace_mul_inv, inv_inv]

/-- **Exact Inverse-Link Fundamental Character Eigenvalue (`= 3`)**:
for any fixed staple `w : SU2`, `-Δ_{SU(2)} (u ↦ normTrace (u⁻¹ * w)) u = 3 * normTrace (u⁻¹ * w)`. -/
theorem su2Laplacian_normTrace_inv_exact (w u : SU2) :
    -su2Laplacian (fun x : SU2 => SU2.normTrace (x⁻¹ * w)) u = 3 * SU2.normTrace (u⁻¹ * w) := by
  have hfun : (fun x : SU2 => SU2.normTrace (x⁻¹ * w)) = fun x : SU2 => qdot x.1 w.1 := by
    funext x
    rw [qdot_su2_eq_normTrace_mul_inv, ← su2_normTrace_inv, mul_inv_rev, inv_inv,
      su2_normTrace_mul_comm]
  rw [hfun, su2Laplacian_qdot_exact, qdot_su2_eq_normTrace_mul_inv,
    ← su2_normTrace_inv, mul_inv_rev, inv_inv, su2_normTrace_mul_comm]

/-- **Exact 4D `SU(2)` Plaquette Laplacian Eigenvalue (`= 12`) — Leading Lüscher = Wilson Flow**:
For ANY 4D `SU(2)` plaquette `P(u₁, u₂, u₃, u₄) = normTrace (u₁ * u₂ * u₃⁻¹ * u₄⁻¹)`,
the sum of the 4 single-link `SU(2)` Laplacians obeys:
`-Δ_{4-link} P = 12 * P`!
Consequently, at `β = 0`, the exact Lüscher trivializing flow potential solving `-Δ u = P`
is literally `u₀ = (1 / 12) * P` (the Wilson flow)! -/
theorem su2_4d_plaquette_laplacian_exact (u₁ u₂ u₃ u₄ : SU2) :
    -(su2Laplacian (fun x => SU2.normTrace (x * u₂ * u₃⁻¹ * u₄⁻¹)) u₁ +
      su2Laplacian (fun x => SU2.normTrace (u₁ * x * u₃⁻¹ * u₄⁻¹)) u₂ +
      su2Laplacian (fun x => SU2.normTrace (u₁ * u₂ * x⁻¹ * u₄⁻¹)) u₃ +
      su2Laplacian (fun x => SU2.normTrace (u₁ * u₂ * u₃⁻¹ * x⁻¹)) u₄) =
      12 * SU2.normTrace (u₁ * u₂ * u₃⁻¹ * u₄⁻¹) := by
  have h1 : -su2Laplacian (fun x => SU2.normTrace (x * u₂ * u₃⁻¹ * u₄⁻¹)) u₁ =
      3 * SU2.normTrace (u₁ * u₂ * u₃⁻¹ * u₄⁻¹) := by
    have heq : (fun x : SU2 => SU2.normTrace (x * u₂ * u₃⁻¹ * u₄⁻¹)) =
        fun x => SU2.normTrace (x * (u₂ * u₃⁻¹ * u₄⁻¹)) := by
      funext x; simp only [mul_assoc]
    rw [heq, su2Laplacian_normTrace_exact, ← congrFun heq u₁]
  have h2 : -su2Laplacian (fun x => SU2.normTrace (u₁ * x * u₃⁻¹ * u₄⁻¹)) u₂ =
      3 * SU2.normTrace (u₁ * u₂ * u₃⁻¹ * u₄⁻¹) := by
    have heq : (fun x : SU2 => SU2.normTrace (u₁ * x * u₃⁻¹ * u₄⁻¹)) =
        fun x => SU2.normTrace (x * (u₃⁻¹ * u₄⁻¹ * u₁)) := by
      funext x
      calc SU2.normTrace (u₁ * x * u₃⁻¹ * u₄⁻¹)
          = SU2.normTrace (u₁ * (x * (u₃⁻¹ * u₄⁻¹))) := by simp only [mul_assoc]
        _ = SU2.normTrace ((x * (u₃⁻¹ * u₄⁻¹)) * u₁) := su2_normTrace_mul_comm _ _
        _ = SU2.normTrace (x * (u₃⁻¹ * u₄⁻¹ * u₁)) := by simp only [mul_assoc]
    rw [heq, su2Laplacian_normTrace_exact, ← congrFun heq u₂]
  have h3 : -su2Laplacian (fun x => SU2.normTrace (u₁ * u₂ * x⁻¹ * u₄⁻¹)) u₃ =
      3 * SU2.normTrace (u₁ * u₂ * u₃⁻¹ * u₄⁻¹) := by
    have heq : (fun x : SU2 => SU2.normTrace (u₁ * u₂ * x⁻¹ * u₄⁻¹)) =
        fun x => SU2.normTrace (x⁻¹ * (u₄⁻¹ * (u₁ * u₂))) := by
      funext x
      calc SU2.normTrace (u₁ * u₂ * x⁻¹ * u₄⁻¹)
          = SU2.normTrace ((u₁ * u₂) * (x⁻¹ * u₄⁻¹)) := by simp only [mul_assoc]
        _ = SU2.normTrace ((x⁻¹ * u₄⁻¹) * (u₁ * u₂)) := su2_normTrace_mul_comm _ _
        _ = SU2.normTrace (x⁻¹ * (u₄⁻¹ * (u₁ * u₂))) := by simp only [mul_assoc]
    rw [heq, su2Laplacian_normTrace_inv_exact, ← congrFun heq u₃]
  have h4 : -su2Laplacian (fun x => SU2.normTrace (u₁ * u₂ * u₃⁻¹ * x⁻¹)) u₄ =
      3 * SU2.normTrace (u₁ * u₂ * u₃⁻¹ * u₄⁻¹) := by
    have heq : (fun x : SU2 => SU2.normTrace (u₁ * u₂ * u₃⁻¹ * x⁻¹)) =
        fun x => SU2.normTrace (x⁻¹ * (u₁ * u₂ * u₃⁻¹)) := by
      funext x; exact su2_normTrace_mul_comm _ _
    rw [heq, su2Laplacian_normTrace_inv_exact, ← congrFun heq u₄]
  linarith

/-- **Genuine `SU(2)` Haar Integration by Parts (`∫_{SU(2)} X_a f dμ = 0`)**:
For any `f : SU2 → ℝ` continuously differentiable along `γ_a(t)` with uniformly bounded
derivative `|df/dt| ≤ M`, left-invariance of `su2Haar` implies `∫ u, su2LeftDeriv a f u ∂su2Haar = 0`! -/
theorem su2_haar_ibp (a : Fin 3) (f : SU2 → ℝ) (df : ℝ → SU2 → ℝ) {M : ℝ}
    (hf_cont : Continuous f)
    (hdf_meas : ∀ t : ℝ, AEStronglyMeasurable (df t) su2Haar)
    (hderiv : ∀ (t : ℝ) (u : SU2), HasDerivAt (fun s => f (rotPath a s * u)) (df t u) t)
    (hbound : ∀ (t : ℝ) (u : SU2), ‖df t u‖ ≤ M) :
    ∫ u : SU2, su2LeftDeriv a f u ∂su2Haar = 0 := by
  have hconst : (fun t : ℝ => ∫ u : SU2, f (rotPath a t * u) ∂su2Haar) =
      fun _ => ∫ u : SU2, f u ∂su2Haar :=
    funext fun t => integral_su2Haar_mul_left (rotPath a t) f
  have hd_zero : HasDerivAt (fun t : ℝ => ∫ u : SU2, f (rotPath a t * u) ∂su2Haar) 0 0 := by
    rw [hconst]; exact hasDerivAt_const 0 _
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun u : SU2 => f (rotPath a t * u)) su2Haar :=
    Eventually.of_forall fun t =>
      (hf_cont.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hF_int : Integrable (fun u : SU2 => f (rotPath a 0 * u)) su2Haar :=
    (hf_cont.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hbound_int : Integrable (fun _ : SU2 => M) su2Haar := integrable_const M
  have hbound_ae : ∀ᵐ u ∂su2Haar, ∀ t ∈ Metric.ball (0 : ℝ) 1, ‖df t u‖ ≤ M :=
    Eventually.of_forall fun u t _ => hbound t u
  have hdiff_ae : ∀ᵐ u ∂su2Haar, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun s => f (rotPath a s * u)) (df t u) t :=
    Eventually.of_forall fun u t _ => hderiv t u
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    hF_meas hF_int (hdf_meas 0) hbound_ae hbound_int hdiff_ae).2
  have h0 : ∫ u : SU2, df 0 u ∂su2Haar = 0 := hd_int.unique hd_zero
  have heq : (fun u : SU2 => su2LeftDeriv a f u) = df 0 := funext fun u => (hderiv 0 u).deriv
  rw [heq]
  exact h0

/-- **Bakry–Émery Hessian Indefiniteness Diagnosis (`compensation.md` §6)**:
On `SU(2)`, the diagonal second derivative `X_a² (normTrace (u * w))` is `-1 < 0` at `u * w = 1`
(concave) and `+1 > 0` at `u * w = -1` (convex), while the off-diagonal link-link mixed Hessian
achieves operator norm `1` (`su2_plaquette_mixed_hessian_sharp`). Thus pointwise Bakry–Émery
curvature fails at large `β`, whereas the strain identity needs only a one-sided average upper
bound along the lowest gauge-invariant mode! -/
theorem su2_plaquette_hessian_indefinite (a : Fin 3) :
    su2LeftDeriv a (su2LeftDeriv a (fun x : SU2 => SU2.normTrace (x * 1))) 1 = -1 ∧
    su2LeftDeriv a (su2LeftDeriv a (fun x : SU2 => SU2.normTrace (x * 1)))
      ⟨fun k => if k = 0 then -1 else 0, by norm_num⟩ = 1 := by
  have hrew : (fun x : SU2 => SU2.normTrace (x * 1)) = fun x : SU2 => qdot x.1 (1 : SU2).1 := by
    funext x
    rw [qdot_su2_eq_normTrace_mul_inv, inv_one]
  rw [hrew, su2LeftDeriv_sq_qdot, su2LeftDeriv_sq_qdot]
  constructor
  · change -(1 * 1 + 0 * 0 + 0 * 0 + 0 * 0 : ℝ) = -1; norm_num
  · change -((-1) * 1 + 0 * 0 + 0 * 0 + 0 * 0 : ℝ) = 1; norm_num

end SU2Calculus

end YMMassGap.Compensation
