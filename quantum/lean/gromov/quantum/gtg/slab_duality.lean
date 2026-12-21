module

public import gromov.quantum.gtg.scales

/-!
# Two-Slice Markov-Slab Dirichlet Duality & Entangled-Odd Blindness

Constructs the canonical two-slice additive difference map `diff E f = E.right f - E.left f`
on any reversible Markov slab (`Transfer.Edge (T.comp T) K`) and proves five structural
theorems for Dynamical Gauge Tensor Geometry (`dGTG`):

1. **Exact Dirichlet Isometry (`diff_inner`, `diff_norm_sq`, `diff_tests`)**:
   `⟪diff E u, diff E v⟫ = 2 * dirichlet T u v` where `dirichlet T u v = ⟪u, v⟫ - ⟪T u, T v⟫`,
   realizing `Gromov.Quantum.GTG.from_endpoints` directly on arbitrary slice dictionaries
   with generator response `j i = f i - T (T (f i))`.
2. **Exact Entangled-Odd Blindness Obstruction (`entangled_odd_blind`)**:
   Under any slice-swapping time-reflection involution `θ`, every `θ`-odd trial `W` satisfies
   `2 * ⟪W, E.right g⟫ = ⟪W, diff E g⟫`. Consequently, every purely entangled odd trial
   orthogonal to `ran(diff E)` has **identically zero** overlap with every future-slice target
   `E.right g`: nonlinear two-slice entanglement cannot beat additive differences `f(X_{+h}) - f(X_{-h})`.
3. **Global Odd-Slab Drop Ceiling & Exact Additive Saturation (`odd_score_le_drop`,
   `diff_saturates_drop`, `span_diff_score_le_drop`)**:
   Every `θ`-odd trial `W` obeys `2 * ⟪W, E.right g⟫^2 / ‖W‖^2 ≤ ‖g‖^2 - ‖T g‖^2`, with
   exact 100% saturation at the additive trial `W = diff E g`.
4. **Full Boundary Conditioning Dominance (`cond_contraction_monotone`,
   `boundary_dominates_midslice`)**:
   For any nested pair of conditional-expectation projections `P_bdy ∘ P_mid = P_bdy`
   (boundary `(X_{-h}, X_{+h})` inside mid-slice `(X_{-h}, X_0, X_{+h})`), the Gram forms
   satisfy the exact PSD chain `G^{(∂)} ⪯ G^{(mid)} ⪯ G^{(0)}` and the optimal odd-slab
   innovation scores satisfy `2 ‖v₀‖^2 ≤ 2 ‖v_mid‖^2 ≤ 2 ‖v_bdy‖^2`.
5. **Multiscale Dirichlet-Orthogonal Layer Telescoping (`dirichlet_layers`,
   `dirichlet_multiscale`)**:
   Nested slice subspaces orthogonalized in the Dirichlet form `dirichlet T` yield
   depth-independent `Overlap` budgets depending only on single-scale Dirichlet row sums,
   wiring directly into `Gromov.Quantum.GTG.multiscale`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
namespace Gromov.Quantum.GTG

open Transfer

section TwoSliceDirichlet

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
variable {T : H →L[ℝ] H}

/-- The two-slice Markov Dirichlet bilinear form `E_{2h}(u, v) = ⟪u, v⟫ - ⟪T u, T v⟫`
associated with a half-slab transfer operator `T = T_h`. -/
def dirichlet (T : H →L[ℝ] H) (u v : H) : ℝ :=
  ⟪u, v⟫ - ⟪T u, T v⟫

/-- The two-slice additive difference map `Δ_h(f) = ι_+(f) - ι_-(f)` on a reversible
Markov slab `E : Transfer.Edge (T.comp T) K` whose boundary slices are separated by `T²`. -/
def diff (E : Transfer.Edge (T.comp T) K) (f : H) : K :=
  E.right f - E.left f

/-- `diff E` packaged as a continuous linear map `H →L[ℝ] K`. -/
def diffCLM (E : Transfer.Edge (T.comp T) K) : H →L[ℝ] K :=
  E.right.toContinuousLinearMap - E.left.toContinuousLinearMap

@[simp] lemma diffCLM_apply (E : Transfer.Edge (T.comp T) K) (f : H) :
    diffCLM E f = diff E f := rfl

lemma diff_add (E : Transfer.Edge (T.comp T) K) (u v : H) :
    diff E (u + v) = diff E u + diff E v := by
  simp only [diff, map_add]; abel

lemma diff_sub (E : Transfer.Edge (T.comp T) K) (u v : H) :
    diff E (u - v) = diff E u - diff E v := by
  simp only [diff, map_sub]; abel

lemma diff_smul (E : Transfer.Edge (T.comp T) K) (c : ℝ) (u : H) :
    diff E (c • u) = c • diff E u := by
  simp only [diff, map_smul, smul_sub]

/-- **Exact Two-Slice Dirichlet Isometry**: for any symmetric half-slab transfer `T`,
the `L²` inner product of two additive odd trials equals twice their Dirichlet form:
`⟪Δ_h u, Δ_h v⟫_K = 2 (⟪u, v⟫_H - ⟪T u, T v⟫_H)`. -/
theorem diff_inner (E : Transfer.Edge (T.comp T) K)
    (symm : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫) (u v : H) :
    ⟪diff E u, diff E v⟫ = 2 * dirichlet T u v := by
  have h1 : ⟪E.left u, E.right v⟫ = ⟪T u, T v⟫ := by
    rw [E.cross, ContinuousLinearMap.comp_apply, symm]
  have h2 : ⟪E.right u, E.left v⟫ = ⟪T u, T v⟫ := by
    rw [real_inner_comm, E.cross, ContinuousLinearMap.comp_apply, symm, real_inner_comm]
  unfold diff dirichlet
  rw [inner_sub_left, inner_sub_right, inner_sub_right,
    E.right.inner_map_map, E.left.inner_map_map, h1, h2]
  ring

/-- **Exact Dirichlet Norm Identity**: `‖Δ_h u‖² = 2 (‖u‖² - ‖T u‖²)`. -/
theorem diff_norm_sq (E : Transfer.Edge (T.comp T) K)
    (symm : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫) (u : H) :
    ‖diff E u‖ ^ 2 = 2 * (‖u‖ ^ 2 - ‖T u‖ ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, diff_inner E symm u u, dirichlet,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- **Exact Additive–Future Pairing**: `⟪Δ_h f, ι_+(g)⟫_K = ⟪f, g⟫_H - ⟪T f, T g⟫_H = E_{2h}(f, g)`. -/
theorem diff_pair_right (E : Transfer.Edge (T.comp T) K)
    (symm : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫) (f g : H) :
    ⟪diff E f, E.right g⟫ = dirichlet T f g := by
  unfold diff dirichlet
  rw [inner_sub_left, E.right.inner_map_map, E.cross, ContinuousLinearMap.comp_apply, symm]

/-- **Dirichlet Generator Form**: `dirichlet T f g = ⟪f - T (T f), g⟫`. -/
lemma dirichlet_eq_inner_gen (symm : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫) (f g : H) :
    dirichlet T f g = ⟪f - T (T f), g⟫ := by
  unfold dirichlet
  rw [inner_sub_left, symm (T f) g]

/-- **Canonical Two-Slice Realization of `Gromov.Quantum.GTG.Tests`**:
for any finite family of slice observables `f : ι → H`, the additive trials `w i = Δ_h (f i)`
and Dirichlet-generator currents `j i = f i - T² (f i)` automatically satisfy `Tests T w j`
via `from_endpoints`. -/
theorem diff_tests {ι : Type*} [Fintype ι] (E : Transfer.Edge (T.comp T) K)
    (symm : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫) (f : ι → H) :
    Tests T (fun i => diff E (f i)) (fun i => f i - T (T (f i))) := by
  apply from_endpoints (diff E) (diff_norm_sq E symm)
  intro i x
  rw [diff_inner E symm, dirichlet_eq_inner_gen symm]

/-! ## Slice-Swapping Reflection, Entangled-Odd Blindness, and Drop Saturation -/

/-- A time-reflection involution `θ` on the two-slice slab `K` swapping the boundary slices
`E.right` (`X_{+h}`) and `E.left` (`X_{-h}`). -/
structure SlabReflect (E : Transfer.Edge (T.comp T) K) where
  θ : K →ₗᵢ[ℝ] K
  invol : ∀ W, θ (θ W) = W
  swap_right : ∀ x, θ (E.right x) = E.left x

namespace SlabReflect

variable {E : Transfer.Edge (T.comp T) K} (R : SlabReflect E)

lemma swap_left (x : H) : R.θ (E.left x) = E.right x := by
  rw [← R.swap_right x, R.invol]

lemma symm (u v : K) : ⟪R.θ u, v⟫ = ⟪u, R.θ v⟫ := by
  have h := R.θ.inner_map_map (R.θ u) v
  rw [R.invol] at h
  exact h.symm

lemma diff_odd (f : H) : R.θ (diff E f) = -diff E f := by
  unfold diff
  rw [map_sub, R.swap_right, R.swap_left, neg_sub]

/-- Every `θ`-odd two-slice trial `W` pairs with a future-slice observable `E.right g`
exclusively through the additive difference `diff E g`: `2 ⟪W, E.right g⟫ = ⟪W, diff E g⟫`. -/
theorem odd_pair_eq_half_diff {W : K} (hodd : R.θ W = -W) (g : H) :
    2 * ⟪W, E.right g⟫ = ⟪W, diff E g⟫ := by
  have hleft : ⟪W, E.left g⟫ = -⟪W, E.right g⟫ := by
    rw [← R.swap_right g, ← R.symm, hodd, inner_neg_left]
  unfold diff
  rw [inner_sub_right, hleft]
  ring

/-- **Sharp Entangled-Odd Blindness Obstruction**:
if `W : K` is `θ`-odd and orthogonal to the additive subspace `ran(diff E)`, then `W` has
identically zero overlap with EVERY future-slice conditional target `E.right g`.
In particular, nonlinear/entangled two-slice odd functions cannot improve the global odd-slab
innovation beyond additive differences `f(X_{+h}) - f(X_{-h})`. -/
theorem entangled_odd_blind {W : K} (hodd : R.θ W = -W)
    (hperp : ∀ f : H, ⟪W, diff E f⟫ = 0) (g : H) :
    ⟪W, E.right g⟫ = 0 := by
  have h := R.odd_pair_eq_half_diff hodd g
  rw [hperp g] at h
  linarith

/-- **Global Odd-Slab Drop Upper Bound (Multiplicative Form)**:
for EVERY `θ`-odd trial `W : K` and EVERY `g : H`,
`2 ⟪W, E.right g⟫² ≤ ‖W‖² (‖g‖² - ‖T g‖²)`. -/
theorem odd_score_mul_le_drop
    (symm : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫) {W : K} (hodd : R.θ W = -W) (g : H) :
    2 * ⟪W, E.right g⟫ ^ 2 ≤ ‖W‖ ^ 2 * (‖g‖ ^ 2 - ‖T g‖ ^ 2) := by
  have hcs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm W (diff E g)) 2
  rw [sq_abs, mul_pow, diff_norm_sq E symm g, ← R.odd_pair_eq_half_diff hodd g] at hcs
  linarith only [hcs]

/-- **Global Odd-Slab Drop Upper Bound (Rayleigh Quotient Form)**:
for EVERY `θ`-odd trial `W : K` (including `W = 0` via `0 / 0 = 0`, assuming `‖T g‖ ≤ ‖g‖`),
`2 ⟪W, E.right g⟫² / ‖W‖² ≤ ‖g‖² - ‖T g‖²`. -/
theorem odd_score_le_drop
    (symm : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫) {W : K} (hodd : R.θ W = -W)
    {g : H} (hcontr : ‖T g‖ ≤ ‖g‖) :
    2 * ⟪W, E.right g⟫ ^ 2 / ‖W‖ ^ 2 ≤ ‖g‖ ^ 2 - ‖T g‖ ^ 2 := by
  by_cases hW : W = 0
  · subst hW
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero]
    exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hcontr 2)
  · have hpos : 0 < ‖W‖ ^ 2 := pow_pos (norm_pos_iff.mpr hW) 2
    rw [div_le_iff₀ hpos, mul_comm (‖g‖ ^ 2 - ‖T g‖ ^ 2)]
    exact R.odd_score_mul_le_drop symm hodd g

/-- **Exact Additive Saturation of the Global Odd-Slab Drop**:
whenever `diff E g ≠ 0`, the single additive trial `W = diff E g` achieves exact equality
`2 ⟪diff E g, E.right g⟫² / ‖diff E g‖² = ‖g‖² - ‖T g‖²`. -/
theorem diff_saturates_drop
    (symm : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫) {g : H} (hne : diff E g ≠ 0) :
    2 * ⟪diff E g, E.right g⟫ ^ 2 / ‖diff E g‖ ^ 2 = ‖g‖ ^ 2 - ‖T g‖ ^ 2 := by
  have hpos : 0 < ‖diff E g‖ ^ 2 := pow_pos (norm_pos_iff.mpr hne) 2
  have hpair : ⟪diff E g, E.right g⟫ = ‖g‖ ^ 2 - ‖T g‖ ^ 2 := by
    rw [diff_pair_right E symm, dirichlet, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  rw [hpair, diff_norm_sq E symm g]
  have hdne : ‖g‖ ^ 2 - ‖T g‖ ^ 2 ≠ 0 := by
    intro h0
    rw [diff_norm_sq E symm g, h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  field_simp [hdne]

/-- Every vector in the linear span of additive trials `{diff E (f i)}` is `θ`-odd and satisfies
the exact odd-slab drop upper bound `2 ⟪W, E.right g⟫² / ‖W‖² ≤ ‖g‖² - ‖T g‖²`.
This directly discharges the span upper-bound field of `GTGDynamics.Packed`. -/
theorem span_diff_score_le_drop {ι : Type*}
    (symm : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫) (f : ι → H) {g : H} (hcontr : ‖T g‖ ≤ ‖g‖)
    {W : K} (hW : W ∈ Submodule.span ℝ (Set.range (fun i => diff E (f i)))) :
    R.θ W = -W ∧ 2 * ⟪W, E.right g⟫ ^ 2 / ‖W‖ ^ 2 ≤ ‖g‖ ^ 2 - ‖T g‖ ^ 2 := by
  have hodd : R.θ W = -W := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hW
    · rintro _ ⟨i, rfl⟩
      exact R.diff_odd (f i)
    · simp
    · intro x y _ _ hx hy
      rw [map_add, hx, hy, neg_add]
    · intro c x _ hx
      rw [map_smul, hx, smul_neg]
  exact ⟨hodd, R.odd_score_le_drop symm hodd hcontr⟩

end SlabReflect

/-! ## Multiscale Dirichlet-Orthogonal Layer Telescoping -/

section MultiscaleDirichlet

variable {ι : Type*} [Fintype ι] {L : ℝ} {Ω : H}

/-- Dirichlet-orthogonality in `H` lifts directly to a `Best` certificate in the two-slice
slab space `K` under `diff E`. -/
theorem dirichlet_best_of_orth (E : Transfer.Edge (T.comp T) K)
    (symm : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫) {V : Submodule ℝ H} {z u : H}
    (hu : u ∈ V) (horth : ∀ v ∈ V, dirichlet T (z - u) v = 0) :
    Best (V.map (diffCLM E).toLinearMap) (diff E z) (diff E u) := by
  refine ⟨⟨u, hu, rfl⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  change ⟪diff E z - diff E u, diff E v⟫ = 0
  rw [← diff_sub, diff_inner E symm, horth v hv, mul_zero]

/-- Conversely, `Best` in `K` implies `dirichlet T`-orthogonality on `V`. -/
theorem dirichlet_orth_of_best (E : Transfer.Edge (T.comp T) K)
    (symm : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫) {V : Submodule ℝ H} {z u : H}
    (h : Best (V.map (diffCLM E).toLinearMap) (diff E z) (diff E u)) :
    ∀ v ∈ V, dirichlet T (z - u) v = 0 := by
  intro v hv
  have hn := h.normal (diff E v) ⟨v, hv, rfl⟩
  rw [← diff_sub, diff_inner E symm] at hn
  linarith

omit [Fintype ι] in
/-- **Cross-Scale Dirichlet Orthogonality**: if `V` is a nested tower of slice subspaces
(`Monotone V`), `z n i ∈ V (n + 1)`, and `u n i ∈ V n` is the Dirichlet-best coarse fit,
then the scale details `z a i - u a i` and `z b k - u b k` are orthogonal in `dirichlet T`
for every `a ≠ b`. -/
theorem dirichlet_separate (E : Transfer.Edge (T.comp T) K)
    (symm : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫)
    {V : ℕ → Submodule ℝ H} (nested : Monotone V)
    {z u : ℕ → ι → H}
    (loc : ∀ n i, z n i ∈ V (n + 1))
    (mem : ∀ n i, u n i ∈ V n)
    (orth : ∀ n i, ∀ v ∈ V n, dirichlet T (z n i - u n i) v = 0)
    {a b : ℕ} (hab : a ≠ b) (i k : ι) :
    dirichlet T (z a i - u a i) (z b k - u b k) = 0 ∧
      ⟪diff E (z a i - u a i), diff E (z b k - u b k)⟫ = 0 := by
  let U : ℕ → Submodule ℝ K := fun n => (V n).map (diffCLM E).toLinearMap
  have hU_mono : Monotone U := fun m n hmn => Submodule.map_mono (nested hmn)
  have hloc : ∀ n i, diff E (z n i) ∈ U (n + 1) := fun n i => ⟨z n i, loc n i, rfl⟩
  have hfit : ∀ n i, Best (U n) (diff E (z n i)) (diff E (u n i)) :=
    fun n i => dirichlet_best_of_orth E symm (mem n i) (orth n i)
  have hsep := separate hU_mono hloc hfit hab i k
  simp only [detail, ← diff_sub] at hsep
  refine ⟨?_, hsep⟩
  rw [diff_inner E symm] at hsep
  linarith

/-- **Depth-Independent Multiscale Dirichlet Overlap**:
the combined multi-scale additive odd-slab dictionary `{diff E (z n i - u n i)}_{n < N, i}`
has `Overlap` budget `L` independent of the depth `N`, determined solely by the within-scale
Dirichlet Gram row sums `∑ k, 2 |dirichlet T (z n i - u n i) (z n k - u n k)| ≤ L`. -/
theorem dirichlet_layers (E : Transfer.Edge (T.comp T) K)
    (symm : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫)
    {V : ℕ → Submodule ℝ H} (nested : Monotone V)
    {z u : ℕ → ι → H}
    (loc : ∀ n i, z n i ∈ V (n + 1))
    (mem : ∀ n i, u n i ∈ V n)
    (orth : ∀ n i, ∀ v ∈ V n, dirichlet T (z n i - u n i) v = 0)
    (N : ℕ)
    (rows : ∀ n < N, ∀ i, ∑ k, 2 * |dirichlet T (z n i - u n i) (z n k - u n k)| ≤ L) :
    Overlap (fun p : Fin N × ι => diff E (z p.1 p.2 - u p.1 p.2)) L := by
  let U : ℕ → Submodule ℝ K := fun n => (V n).map (diffCLM E).toLinearMap
  have hU_mono : Monotone U := fun m n hmn => Submodule.map_mono (nested hmn)
  have hloc : ∀ n i, diff E (z n i) ∈ U (n + 1) := fun n i => ⟨z n i, loc n i, rfl⟩
  have hfit : ∀ n i, Best (U n) (diff E (z n i)) (diff E (u n i)) :=
    fun n i => dirichlet_best_of_orth E symm (mem n i) (orth n i)
  have hrows : ∀ n < N, ∀ i,
      ∑ k, |⟪detail (fun m j => diff E (z m j)) (fun m j => diff E (u m j)) n i,
              detail (fun m j => diff E (z m j)) (fun m j => diff E (u m j)) n k⟫| ≤ L := by
    intro n hn i
    have hrew : ∀ k,
        |⟪detail (fun m j => diff E (z m j)) (fun m j => diff E (u m j)) n i,
          detail (fun m j => diff E (z m j)) (fun m j => diff E (u m j)) n k⟫| =
          2 * |dirichlet T (z n i - u n i) (z n k - u n k)| := fun k => by
      simp only [detail, ← diff_sub, diff_inner E symm, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    simp_rw [hrew]
    exact rows n hn i
  have hl := layers hU_mono hloc hfit N hrows
  convert hl using 1
  funext p
  simp only [detail, diff_sub]

/-- **Multiscale Dirichlet Coercivity Theorem**:
wires a Dirichlet-orthogonal multi-scale slice tower directly through `diff_tests` and
`dirichlet_layers` into `Coercive T Ω (a / L)` with depth-independent overlap `L`. -/
theorem dirichlet_multiscale (E : Transfer.Edge (T.comp T) K)
    (B : Block T Ω)
    {V : ℕ → Submodule ℝ H} (nested : Monotone V)
    {z u : ℕ → ι → H}
    (loc : ∀ n i, z n i ∈ V (n + 1))
    (mem : ∀ n i, u n i ∈ V n)
    (orth : ∀ n i, ∀ v ∈ V n, dirichlet T (z n i - u n i) v = 0)
    {N : ℕ}
    (rows : ∀ n < N, ∀ i, ∑ k, 2 * |dirichlet T (z n i - u n i) (z n k - u n k)| ≤ L)
    (hL : 0 < L) {a : ℝ}
    (cover : ∀ x, ⟪x, Ω⟫ = 0 →
      a * ‖x‖ ^ 2 ≤ ∑ n : Fin N, ∑ i, (dirichlet T (z n i - u n i) x) ^ 2) :
    Coercive T Ω (a / L) := by
  let d : Fin N × ι → H := fun p => z p.1 p.2 - u p.1 p.2
  have htests : Tests T (fun p => diff E (d p)) (fun p => d p - T (T (d p))) :=
    diff_tests E B.symm d
  have hov : Overlap (fun p => diff E (d p)) L :=
    dirichlet_layers E B.symm nested loc mem orth N rows
  apply htests.coercive B hov hL
  intro x hx
  rw [power, Fintype.sum_prod_type]
  have hresp : ∀ (n : Fin N) (i : ι),
      response (fun p => d p - T (T (d p))) x (n, i) = dirichlet T (d (n, i)) x := fun n i => by
    unfold response
    exact (dirichlet_eq_inner_gen B.symm (d (n, i)) x).symm
  simp_rw [hresp]
  exact cover x hx

end MultiscaleDirichlet

end TwoSliceDirichlet

/-! ## Full Boundary Conditioning Dominance (`G^{(∂)} ⪯ G^{(mid)} ⪯ G^{(0)}`) -/

section BoundaryDominance

variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
variable {ι : Type*} [Fintype ι]

/-- **Contractive Conditional-Expectation Monotonicity (Real Hilbert Form)**:
if `P : M →L[ℝ] M` is any contraction (`∀ x, ‖P x‖ ≤ ‖x‖`) preserving the responses of a
finite trial family `W₀ : ι → M` against a target `A : M` (`∀ i, ⟪P (W₀ i), A⟫ = ⟪W₀ i, A⟫`),
then:
1. **PSD Gram Shrinkage**: `‖mix (P ∘ W₀) c‖² ≤ ‖mix W₀ c‖²` for every `c : ι → ℝ`;
2. **Optimal Score Dominance**: for any `Best`-certified projections `v₀` of `A` onto `span(W₀)`
   and `v₁` of `A` onto `span(P ∘ W₀)`, `2 ‖v₀‖² ≤ 2 ‖v₁‖²`. -/
theorem cond_contraction_monotone
    (P : M →L[ℝ] M) (hcontr : ∀ x, ‖P x‖ ≤ ‖x‖)
    (A : M) (W₀ : ι → M)
    (hresp : ∀ i, ⟪P (W₀ i), A⟫ = ⟪W₀ i, A⟫) :
    (∀ c : ι → ℝ, ‖mix (fun i => P (W₀ i)) c‖ ^ 2 ≤ ‖mix W₀ c‖ ^ 2) ∧
    (∀ v₀ v₁ : M,
      Best (Submodule.span ℝ (Set.range W₀)) A v₀ →
      Best (Submodule.span ℝ (Set.range (fun i => P (W₀ i)))) A v₁ →
      2 * ‖v₀‖ ^ 2 ≤ 2 * ‖v₁‖ ^ 2) := by
  have hmix : ∀ c : ι → ℝ, mix (fun i => P (W₀ i)) c = P (mix W₀ c) := fun c => by
    unfold mix
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
  refine ⟨fun c => ?_, fun v₀ v₁ hv₀ hv₁ => ?_⟩
  · rw [hmix c]
    exact pow_le_pow_left₀ (norm_nonneg _) (hcontr _) 2
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv₀.mem
    have hPv₀_eq : P v₀ = mix (fun i => P (W₀ i)) c := by
      rw [← hc]
      exact (hmix c).symm
    have hPv₀_mem : P v₀ ∈ Submodule.span ℝ (Set.range (fun i => P (W₀ i))) :=
      (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨c, hPv₀_eq.symm⟩
    have hinner_eq : ⟪P v₀, A⟫ = ⟪v₀, A⟫ := by
      rw [hPv₀_eq, ← hc]
      unfold mix
      rw [sum_inner, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_left, real_inner_smul_left, hresp i]
    have hv₀_self : ⟪v₀, A⟫ = ‖v₀‖ ^ 2 := by
      have h0 := hv₀.normal v₀ hv₀.mem
      rw [inner_sub_left, sub_eq_zero, real_inner_self_eq_norm_sq, real_inner_comm] at h0
      exact h0
    have hPv₀_proj : ⟪P v₀, A⟫ = ⟪P v₀, v₁⟫ := by
      have h1 := hv₁.normal (P v₀) hPv₀_mem
      rw [inner_sub_left, sub_eq_zero] at h1
      rw [real_inner_comm A (P v₀), real_inner_comm v₁ (P v₀)]
      exact h1
    have hcs : ‖v₀‖ ^ 2 ≤ ‖v₀‖ * ‖v₁‖ := by
      calc ‖v₀‖ ^ 2 = ⟪v₀, A⟫ := hv₀_self.symm
        _ = ⟪P v₀, A⟫ := hinner_eq.symm
        _ = ⟪P v₀, v₁⟫ := hPv₀_proj
        _ ≤ |⟪P v₀, v₁⟫| := le_abs_self _
        _ ≤ ‖P v₀‖ * ‖v₁‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖v₀‖ * ‖v₁‖ := mul_le_mul_of_nonneg_right (hcontr v₀) (norm_nonneg _)
    have hnorm : ‖v₀‖ ≤ ‖v₁‖ := by
      by_cases h0 : ‖v₀‖ = 0
      · rw [h0]; exact norm_nonneg _
      · have hp : 0 < ‖v₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        nlinarith
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    linarith

/-- An orthogonal projection `P` (symmetric & idempotent) is contractive: `‖P x‖ ≤ ‖x‖`. -/
lemma orth_proj_contractive (P : M →L[ℝ] M)
    (hsymm : ∀ x y, ⟪P x, y⟫ = ⟪x, P y⟫) (hidem : ∀ x, P (P x) = P x) (x : M) :
    ‖P x‖ ≤ ‖x‖ := by
  have hsq : ‖P x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hpyth : ‖x - P x‖ ^ 2 = ‖x‖ ^ 2 - ‖P x‖ ^ 2 := by
      rw [norm_sub_sq_real]
      have hcross : ⟪x, P x⟫ = ‖P x‖ ^ 2 := by
        calc ⟪x, P x⟫ = ⟪x, P (P x)⟫ := by rw [hidem]
          _ = ⟪P x, P x⟫ := (hsymm x (P x)).symm
          _ = ‖P x‖ ^ 2 := real_inner_self_eq_norm_sq _
      rw [hcross]
      ring
    linarith [sq_nonneg ‖x - P x‖]
  exact le_of_sq_le_sq hsq (norm_nonneg x)

/-- **Full Boundary Conditioning Dominance Over Mid-Slice Conditioning**:
for nested conditional-expectation projections `P_bdy` (`L²(X_{-h}, X_{+h})`) inside `P_mid`
(`L²(X_{-h}, X_0, X_{+h})`) obeying the tower law `P_bdy ∘ P_mid = P_bdy`, whenever a future
observable `A` satisfies the Markov response invariance `⟪P_bdy (W₀ i), A⟫ = ⟪W₀ i, A⟫` and
`⟪P_mid (W₀ i), A⟫ = ⟪W₀ i, A⟫`:
1. Exact PSD Gram chain: `‖mix (P_bdy ∘ W₀) c‖² ≤ ‖mix (P_mid ∘ W₀) c‖² ≤ ‖mix W₀ c‖²`;
2. Exact optimal innovation score chain: `2 ‖v₀‖² ≤ 2 ‖v_mid‖² ≤ 2 ‖v_bdy‖²`. -/
theorem boundary_dominates_midslice
    (P_bdy P_mid : M →L[ℝ] M)
    (hbdy_symm : ∀ x y, ⟪P_bdy x, y⟫ = ⟪x, P_bdy y⟫)
    (hbdy_idem : ∀ x, P_bdy (P_bdy x) = P_bdy x)
    (hmid_symm : ∀ x y, ⟪P_mid x, y⟫ = ⟪x, P_mid y⟫)
    (hmid_idem : ∀ x, P_mid (P_mid x) = P_mid x)
    (htower : ∀ x, P_bdy (P_mid x) = P_bdy x)
    (A : M) (W₀ : ι → M)
    (hresp_mid : ∀ i, ⟪P_mid (W₀ i), A⟫ = ⟪W₀ i, A⟫)
    (hresp_bdy : ∀ i, ⟪P_bdy (W₀ i), A⟫ = ⟪W₀ i, A⟫) :
    (∀ c : ι → ℝ,
      ‖mix (fun i => P_bdy (W₀ i)) c‖ ^ 2 ≤ ‖mix (fun i => P_mid (W₀ i)) c‖ ^ 2 ∧
      ‖mix (fun i => P_mid (W₀ i)) c‖ ^ 2 ≤ ‖mix W₀ c‖ ^ 2) ∧
    (∀ v₀ v_mid v_bdy : M,
      Best (Submodule.span ℝ (Set.range W₀)) A v₀ →
      Best (Submodule.span ℝ (Set.range (fun i => P_mid (W₀ i)))) A v_mid →
      Best (Submodule.span ℝ (Set.range (fun i => P_bdy (W₀ i)))) A v_bdy →
      2 * ‖v₀‖ ^ 2 ≤ 2 * ‖v_mid‖ ^ 2 ∧ 2 * ‖v_mid‖ ^ 2 ≤ 2 * ‖v_bdy‖ ^ 2) := by
  have hc_mid : ∀ x, ‖P_mid x‖ ≤ ‖x‖ := orth_proj_contractive P_mid hmid_symm hmid_idem
  have hc_bdy : ∀ x, ‖P_bdy x‖ ≤ ‖x‖ := orth_proj_contractive P_bdy hbdy_symm hbdy_idem
  have h1 := cond_contraction_monotone P_mid hc_mid A W₀ hresp_mid
  have hresp2 : ∀ i, ⟪P_bdy (P_mid (W₀ i)), A⟫ = ⟪P_mid (W₀ i), A⟫ := fun i => by
    rw [htower, hresp_bdy, hresp_mid]
  have h2 := cond_contraction_monotone P_bdy hc_bdy A (fun i => P_mid (W₀ i)) hresp2
  have hcomp : (fun i => P_bdy (P_mid (W₀ i))) = (fun i => P_bdy (W₀ i)) := by
    funext i; exact htower (W₀ i)
  rw [hcomp] at h2
  exact ⟨fun c => ⟨h2.1 c, h1.1 c⟩, fun v₀ v_mid v_bdy hv₀ hvm hvb =>
    ⟨h1.2 v₀ v_mid hv₀ hvm, h2.2 v_mid v_bdy hvm hvb⟩⟩

end BoundaryDominance

end Gromov.Quantum.GTG
