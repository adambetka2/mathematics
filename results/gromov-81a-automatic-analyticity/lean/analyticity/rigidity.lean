module

public import analyticity.proof
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Analytic.OfScalars

@[expose] public section

/-!
# Sharp Positive Rigidity & Automatic Analyticity Thresholds for Gromov 81A

Complements the negative range `counterexample` (`¬ Automatic m k` for `q ≥ n + 2`) with
sharp positive automatic-analyticity and rigidity theorems right below the boundary:

1. **Ambient Euclidean Rigidity (`euclidean_isometry_is_affine`, `automatic_codim_zero`):**
   Every `C²` map `F : E → E` on a connected open set `U ⊆ EuclideanSpace ℝ (Fin d)` preserving
   Euclidean lengths (`∀ x ∈ U, ∀ v, ‖fderiv ℝ F x v‖ = ‖v‖`) is an affine orthogonal isometry
   `F x = A x + b` (`A : E ≃ₗᵢ[ℝ] E`), hence automatically real-analytic at every point of `U`.
   In particular, for `Source m → Source m` (one dimension below `Target m 0`), automatic
   analyticity holds unconditionally!

2. **Intrinsic Codimension-1 Sphere Rigidity & Automatic Analyticity (`sphere_codim1_rigidity_and_analyticity`):**
   For EVERY `n ≥ 3` (`3 ≤ n`), EVERY `C³` map `f : ℝ^{n+1} → ℝ^{n+1}` whose restriction to the
   unit sphere `S^n = {p | ‖p‖ = 1}` is an intrinsic isometric immersion
   (`∀ p ∈ S^n, ∀ v ⊥ p, ‖fderiv ℝ f p v‖ = ‖v‖`) is the restriction of a global Euclidean rigid
   motion `f p = A p + c₀` (`A ∈ O(n+1)`), and is therefore **automatically real-analytic** along
   every real-analytic arc `c` on `S^n`!
   Together with `counterexample` (`q ≥ n + 2`), this pins down the **exact sharp dimension
   threshold** for automatic analyticity on round spheres `S^n` (`n ≥ 3`):
   - `q = n + 1`: **rigid & automatically real-analytic** (`sphere_codim1_rigidity_and_analyticity`),
   - `q ≥ n + 2`: **flexible & non-analytic** (`counterexample`).

3. **1D Unit-Speed Curve Automatic Analyticity (`curve_analytic_of_analytic_curvature`):**
   Any smooth unit-speed plane curve `(f, g) : ℝ → ℝ²` whose signed curvature `κ = f' g'' - g' f''`
   is real-analytic at `0` is automatically real-analytic at `0` (contrasting directly with `bend`,
   where non-analytic curvature breaks analyticity).
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators RealInnerProductSpace
open Filter Topology Set Metric Matrix

namespace Wave3.Analyticity

/-! ## Section 1: Ambient Euclidean Rigidity (`C²` local isometry on connected open set is affine) -/

section AmbientRigidity

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private lemma inner_eq_of_norm_eq {L : E →L[ℝ] E} (hL : ∀ v : E, ‖L v‖ = ‖v‖) (u v : E) :
    ⟪L u, L v⟫ = ⟪u, v⟫ := by
  have h1 := hL (u + v)
  have h2 := hL u
  have h3 := hL v
  have hsq : ‖L (u + v)‖ ^ 2 = ‖u + v‖ ^ 2 := by rw [h1]
  rw [map_add, norm_add_sq_real, norm_add_sq_real, h2, h3] at hsq
  linarith

private lemma hasDerivAt_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {x w : E} (hg : DifferentiableAt ℝ g x) :
    HasDerivAt (fun t : ℝ => g (x + t • w)) (fderiv ℝ g x w) 0 := by
  have hline : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
    have h1 := (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const w)
    simpa using h1
  have h0 : x + (0 : ℝ) • w = x := by simp
  have hg0 : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • w) := by rw [h0]; exact hg.hasFDerivAt
  exact hg0.comp_hasDerivAt (0 : ℝ) hline

private lemma hasDerivAt_line_at {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {x w : E} {t : ℝ} (hg : DifferentiableAt ℝ g (x + t • w)) :
    HasDerivAt (fun s : ℝ => g (x + s • w)) (fderiv ℝ g (x + t • w) w) t := by
  have hline : HasDerivAt (fun s : ℝ => x + s • w) w t := by
    have h1 := (hasDerivAt_const t x).fun_add ((hasDerivAt_id t).smul_const w)
    simpa using h1
  exact hg.hasFDerivAt.comp_hasDerivAt t hline

private lemma fderiv_apply_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {x u v : E} (hg : DifferentiableAt ℝ (fderiv ℝ g) x) :
    fderiv ℝ (fun y => fderiv ℝ g y u) x v = fderiv ℝ (fderiv ℝ g) x v u := by
  have hfd := ((ContinuousLinearMap.apply ℝ F u).hasFDerivAt.comp x hg.hasFDerivAt).fderiv
  exact congrArg (fun L => L v) hfd

private lemma isometry_snd_fderiv_zero {U : Set E} (hU : IsOpen U) {F : E → E}
    (hF : ContDiffOn ℝ 2 F U)
    (hiso : ∀ x ∈ U, ∀ v : E, ‖fderiv ℝ F x v‖ = ‖v‖)
    {x : E} (hx : x ∈ U) :
    fderiv ℝ (fderiv ℝ F) x = 0 := by
  have hF_at : ContDiffAt ℝ 2 F x := hF.contDiffAt (hU.mem_nhds hx)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF_at.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsymm : ∀ u v : E, fderiv ℝ (fderiv ℝ F) x u v = fderiv ℝ (fderiv ℝ F) x v u :=
    fun u v => hF_at.isSymmSndFDerivAt (by norm_num) u v
  have hderiv_inner : ∀ u v w : E,
      ⟪fderiv ℝ (fderiv ℝ F) x w u, fderiv ℝ F x v⟫ +
        ⟪fderiv ℝ F x u, fderiv ℝ (fderiv ℝ F) x w v⟫ = 0 := by
    intro u v w
    have hgu : DifferentiableAt ℝ (fun y => fderiv ℝ F y u) x :=
      ((ContinuousLinearMap.apply ℝ E u).differentiableAt.comp x hfd_diff)
    have hgv : DifferentiableAt ℝ (fun y => fderiv ℝ F y v) x :=
      ((ContinuousLinearMap.apply ℝ E v).differentiableAt.comp x hfd_diff)
    have h1 := (hasDerivAt_line (w := w) hgu).inner ℝ (hasDerivAt_line (w := w) hgv)
    rw [fderiv_apply_eq hfd_diff, fderiv_apply_eq hfd_diff, zero_smul, add_zero] at h1
    have hev : (fun t : ℝ => ⟪fderiv ℝ F (x + t • w) u, fderiv ℝ F (x + t • w) v⟫) =ᶠ[𝓝 (0 : ℝ)]
        fun _ => ⟪u, v⟫ := by
      have hcont : Continuous (fun t : ℝ => x + t • w) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hnb : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • w ∈ U :=
        hcont.continuousAt.eventually (by simpa using hU.mem_nhds hx)
      filter_upwards [hnb] with t ht
      exact inner_eq_of_norm_eq (hiso (x + t • w) ht) u v
    have hconst : HasDerivAt (fun t : ℝ => ⟪fderiv ℝ F (x + t • w) u, fderiv ℝ F (x + t • w) v⟫) 0 0 :=
      (hasDerivAt_const (0 : ℝ) ⟪u, v⟫).congr_of_eventuallyEq hev
    have heq := h1.unique hconst
    linarith [real_inner_comm (fderiv ℝ F x u) (fderiv ℝ (fderiv ℝ F) x w v)]
  have horth : ∀ u v w : E, ⟪fderiv ℝ (fderiv ℝ F) x u v, fderiv ℝ F x w⟫ = 0 := by
    intro u v w
    have h1 := hderiv_inner v w u
    have h2 := hderiv_inner w u v
    have h3 := hderiv_inner u v w
    rw [hsymm v u] at h2
    rw [hsymm w u, hsymm w v] at h3
    linarith [real_inner_comm (fderiv ℝ F x v) (fderiv ℝ (fderiv ℝ F) x u w),
      real_inner_comm (fderiv ℝ F x w) (fderiv ℝ (fderiv ℝ F) x u v),
      real_inner_comm (fderiv ℝ F x u) (fderiv ℝ (fderiv ℝ F) x v w)]
  have hsurj : Function.Surjective (fderiv ℝ F x) := by
    have hinj : Function.Injective (fderiv ℝ F x).toLinearMap := by
      intro a b hab
      change fderiv ℝ F x a = fderiv ℝ F x b at hab
      have h0 : ‖fderiv ℝ F x (a - b)‖ = 0 := by rw [map_sub, hab, sub_self, norm_zero]
      rw [hiso x hx (a - b), norm_eq_zero, sub_eq_zero] at h0
      exact h0
    exact LinearMap.injective_iff_surjective.mp hinj
  ext u v
  have hself : ⟪fderiv ℝ (fderiv ℝ F) x u v, fderiv ℝ (fderiv ℝ F) x u v⟫ = 0 := by
    obtain ⟨w, hw⟩ := hsurj (fderiv ℝ (fderiv ℝ F) x u v)
    have h := horth u v w
    rwa [hw] at h
  have hzero : fderiv ℝ (fderiv ℝ F) x u v = 0 := inner_self_eq_zero.mp hself
  simp [hzero]

private lemma const_on_open_preconnected {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E} (hU : IsOpen U) (hconn : IsPreconnected U) {g : E → G}
    (hdiff : ∀ x ∈ U, DifferentiableAt ℝ g x)
    (hzero : ∀ x ∈ U, fderiv ℝ g x = 0)
    {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∀ x ∈ U, g x = g x₀ := by
  let S : Set E := {x ∈ U | g x = g x₀}
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro x ⟨hxU, hgx⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU x hxU
    refine ⟨r, hr_pos, fun y hy => ?_⟩
    have hyU : y ∈ U := hr_sub hy
    refine ⟨hyU, ?_⟩
    have hconv : Convex ℝ (Metric.ball x r) := convex_ball x r
    have heq := hconv.is_const_of_fderivWithin_eq_zero
      (fun z hz => (hdiff z (hr_sub hz)).differentiableWithinAt)
      (fun z hz => by
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hz]
        exact hzero z (hr_sub hz))
      hy (Metric.mem_ball_self hr_pos)
    exact heq.trans hgx
  have hSc_open : IsOpen (U \ S) := by
    rw [Metric.isOpen_iff]
    intro x ⟨hxU, hnx⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU x hxU
    refine ⟨r, hr_pos, fun y hy => ?_⟩
    have hyU : y ∈ U := hr_sub hy
    refine ⟨hyU, fun hyS => hnx ⟨hxU, ?_⟩⟩
    have hconv : Convex ℝ (Metric.ball x r) := convex_ball x r
    have heq := hconv.is_const_of_fderivWithin_eq_zero
      (fun z hz => (hdiff z (hr_sub hz)).differentiableWithinAt)
      (fun z hz => by
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hz]
        exact hzero z (hr_sub hz))
      (Metric.mem_ball_self hr_pos) hy
    exact heq.trans hyS.2
  have hsub : U ⊆ S ∪ (U \ S) := fun x hx => by
    by_cases h : x ∈ S
    · exact Or.inl h
    · exact Or.inr ⟨hx, h⟩
  have hdisj : (U ∩ (S ∩ (U \ S))).Nonempty → False := by
    rintro ⟨x, _, hxS, _, hnx⟩; exact hnx hxS
  intro x hxU
  by_contra hne
  have h1 : (U ∩ S).Nonempty := ⟨x₀, hx₀, hx₀, rfl⟩
  have h2 : (U ∩ (U \ S)).Nonempty := ⟨x, hxU, hxU, fun hxS => hne hxS.2⟩
  exact hdisj (hconn S (U \ S) hS_open hSc_open hsub h1 h2)

/-- **Ambient Euclidean Rigidity (`C²` local isometries are affine & real-analytic):**
Every `C²` map `F : E → E` on a connected open set `U ⊆ EuclideanSpace ℝ (Fin d)` preserving
lengths of tangent vectors (`∀ x ∈ U, ∀ v, ‖fderiv ℝ F x v‖ = ‖v‖`) is an affine orthogonal
isometry `F x = A x + b` on `U`, and is therefore real-analytic at every point of `U`! -/
theorem euclidean_isometry_is_affine {U : Set E} (hU : IsOpen U) (hconn : IsPreconnected U)
    (hne : U.Nonempty) {F : E → E} (hF : ContDiffOn ℝ 2 F U)
    (hiso : ∀ x ∈ U, ∀ v : E, ‖fderiv ℝ F x v‖ = ‖v‖) :
    ∃ (A : E ≃ₗᵢ[ℝ] E) (b : E), (∀ x ∈ U, F x = A x + b) ∧ ∀ x ∈ U, AnalyticAt ℝ F x := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hfd_const : ∀ x ∈ U, fderiv ℝ F x = fderiv ℝ F x₀ :=
    const_on_open_preconnected hU hconn
      (fun x hx => ((hF.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
      (fun x hx => isometry_snd_fderiv_zero hU hF hiso hx)
      hx₀
  let L0 : E →L[ℝ] E := fderiv ℝ F x₀
  let g : E → E := fun x => F x - L0 x
  have hg_const : ∀ x ∈ U, g x = g x₀ :=
    const_on_open_preconnected hU hconn
      (fun x hx => ((hF.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)).sub L0.differentiableAt)
      (fun x hx => by
        have hd := ((hF.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt.sub L0.hasFDerivAt
        rw [hd.fderiv, hfd_const x hx, sub_self])
      hx₀
  let A_li : E →ₗᵢ[ℝ] E := ⟨L0.toLinearMap, hiso x₀ hx₀⟩
  have hsurj : Function.Surjective A_li :=
    LinearMap.injective_iff_surjective.mp A_li.injective
  let A : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.ofSurjective A_li hsurj
  let b : E := g x₀
  have haff : ∀ x ∈ U, F x = A x + b := by
    intro x hx
    have hgx := hg_const x hx
    change F x - L0 x = b at hgx
    have hAx : A x = L0 x := rfl
    rw [hAx, eq_add_of_sub_eq hgx, add_comm]
  refine ⟨A, b, haff, fun x hx => ?_⟩
  have han_aff : AnalyticAt ℝ (fun y : E => A y + b) x :=
    (A.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt x).add analyticAt_const
  have hev : (fun y : E => A y + b) =ᶠ[𝓝 x] F := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (haff y hy).symm
  exact han_aff.congr hev

/-- **Sharp Codimension-0 Automatic Analyticity (`Source m → Source m`, one dim below `bend`):**
While `counterexample` proves `¬ Automatic m k` for `Source m → Target m k` (`q ≥ n + 2`),
at `q = n + 1` for ambient Euclidean maps `Source m → Source m`, EVERY `C²` isometric map is
automatically an affine orthogonal isometry and hence real-analytic along EVERY analytic arc! -/
theorem automatic_codim_zero (m : ℕ) (F : Source m → Source m) (hF : ContDiff ℝ 2 F)
    (hmet : ∀ x v, sq (fderiv ℝ F x v) = sq v)
    (c : ℝ → Source m) (hc : AnalyticAt ℝ c 0) :
    AnalyticAt ℝ (F ∘ c) 0 := by
  let toE : Source m →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 2)) :=
    { toFun := fun x => WithLp.toLp 2 (fun i : Fin (m + 2) =>
        if h0 : i.val = 0 then x.1
        else if h1 : i.val = 1 then x.2.1
        else x.2.2 ⟨i.val - 2, by omega⟩)
      map_add' := fun x y => by
        ext i; dsimp only [WithLp.toLp_add, PiLp.add_apply]
        split_ifs <;> rfl
      map_smul' := fun r x => by
        ext i; dsimp only [WithLp.toLp_smul, PiLp.smul_apply, RingHom.id_apply]
        split_ifs <;> rfl }
  let fromE : EuclideanSpace ℝ (Fin (m + 2)) →ₗ[ℝ] Source m :=
    { toFun := fun v => (v ⟨0, by omega⟩, v ⟨1, by omega⟩, fun j : Fin m => v ⟨j.val + 2, by omega⟩)
      map_add' := fun u v => rfl
      map_smul' := fun r u => rfl }
  have hleft : ∀ x, fromE (toE x) = x := by
    intro ⟨a, b, f⟩
    refine Prod.ext (by simp [toE, fromE]) (Prod.ext (by simp [toE, fromE]) ?_)
    funext j; simp [toE, fromE]
  have hright : ∀ v, toE (fromE v) = v := by
    intro v; ext i
    change (if h0 : i.val = 0 then v ⟨0, by omega⟩
      else if h1 : i.val = 1 then v ⟨1, by omega⟩
      else v ⟨(i.val - 2) + 2, by omega⟩) = v i
    split_ifs with h0 h1
    · exact congrArg v (Fin.ext (by dsimp only; omega))
    · exact congrArg v (Fin.ext (by dsimp only; omega))
    · exact congrArg v (Fin.ext (by dsimp only; omega))
  let eL : Source m ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 2)) :=
    LinearEquiv.toContinuousLinearEquiv (LinearEquiv.ofLinearMap toE fromE (LinearMap.ext hright) (LinearMap.ext hleft))
  have hnorm_sq : ∀ x : Source m, ‖eL x‖ ^ 2 = sq x := by
    intro x
    rw [EuclideanSpace.norm_sq_eq]
    have hsplit : (∑ i : Fin (m + 2), ‖eL x i‖ ^ 2) =
        ‖eL x ⟨0, by omega⟩‖ ^ 2 + ‖eL x ⟨1, by omega⟩‖ ^ 2 +
          ∑ j : Fin m, ‖eL x ⟨j.val + 2, by omega⟩‖ ^ 2 := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
      congr 1
    rw [hsplit]
    simp only [eL, toE, Real.norm_eq_abs, sq_abs, sq]
    simp
  let G : EuclideanSpace ℝ (Fin (m + 2)) → EuclideanSpace ℝ (Fin (m + 2)) :=
    fun u => eL (F (eL.symm u))
  have hG_cd : ContDiffOn ℝ 2 G Set.univ :=
    (eL.contDiff.comp (hF.comp eL.symm.contDiff)).contDiffOn
  have hG_iso : ∀ u ∈ (Set.univ : Set _), ∀ w, ‖fderiv ℝ G u w‖ = ‖w‖ := by
    intro u _ w
    have hfd : fderiv ℝ G u =
        eL.toContinuousLinearMap.comp ((fderiv ℝ F (eL.symm u)).comp eL.symm.toContinuousLinearMap) := by
      have h1 := (hF.differentiable (by norm_num) (eL.symm u)).hasFDerivAt.comp u eL.symm.hasFDerivAt
      exact (eL.hasFDerivAt.comp u h1).fderiv
    have hsq : ‖fderiv ℝ G u w‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [hfd]
      change ‖eL (fderiv ℝ F (eL.symm u) (eL.symm w))‖ ^ 2 = ‖w‖ ^ 2
      rw [hnorm_sq, hmet (eL.symm u) (eL.symm w), ← hnorm_sq (eL.symm w), eL.apply_symm_apply]
    nlinarith [norm_nonneg (fderiv ℝ G u w), norm_nonneg w]
  obtain ⟨A, b, haff, _⟩ := euclidean_isometry_is_affine isOpen_univ isPreconnected_univ
    ⟨0, Set.mem_univ 0⟩ hG_cd hG_iso
  have hF_eq : F = fun x => eL.symm (A (eL x) + b) := by
    funext x
    have h1 := haff (eL x) (Set.mem_univ _)
    have h2 : eL (F x) = A (eL x) + b := by simpa [G] using h1
    simpa using congrArg eL.symm h2
  rw [hF_eq]
  have hF_an : AnalyticAt ℝ (fun x => eL.symm (A (eL x) + b)) (c 0) :=
    eL.symm.toContinuousLinearMap.analyticAt _ |>.comp
      ((A.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _ |>.comp
        (eL.toContinuousLinearMap.analyticAt (c 0))).add analyticAt_const)
  exact hF_an.comp hc

end AmbientRigidity

/-! ## Section 2: Intrinsic Codimension-1 Sphere Rigidity & Automatic Analyticity (`S^n → ℝ^{n+1}`, `n ≥ 3`) -/

section SphereCodimOne

variable {n : ℕ}
local notation "En" => EuclideanSpace ℝ (Fin (n + 1))

private def projUnit (x : En) : En := (‖x‖⁻¹) • x

private lemma norm_projUnit {x : En} (hx : x ≠ 0) : ‖projUnit x‖ = 1 := by
  unfold projUnit
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma contDiffAt_projUnit {x : En} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (projUnit (n := n)) x :=
  ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id

private lemma hasDerivAt_projUnit_line {x w : En} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => projUnit (x + t • w))
      ((‖x‖⁻¹) • w - (⟪x, w⟫ / ‖x‖ ^ 3) • x) 0 := by
  have hline : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const w)
  have hnsq : HasDerivAt (fun t : ℝ => ‖x + t • w‖ ^ 2) (2 * ⟪x, w⟫) 0 := by
    have h1 := hline.inner ℝ hline
    have hfun : (fun t : ℝ => ‖x + t • w‖ ^ 2) = fun t => ⟪x + t • w, x + t • w⟫ := by
      funext t; exact (real_inner_self_eq_norm_sq _).symm
    rw [hfun]
    simpa [real_inner_comm, two_mul] using h1
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnsq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have h0x : x + (0 : ℝ) • w = x := by simp
  have hn : HasDerivAt (fun t : ℝ => ‖x + t • w‖) (⟪x, w⟫ / ‖x‖) 0 := by
    have hsqrt0 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖x‖ ^ 2))) (‖x + (0 : ℝ) • w‖ ^ 2) := by
      rw [h0x]; exact Real.hasDerivAt_sqrt (ne_of_gt hnsq_pos)
    have hsqrt := hsqrt0.comp (0 : ℝ) hnsq
    have hfun : (Real.sqrt ∘ fun t : ℝ => ‖x + t • w‖ ^ 2) = fun t => ‖x + t • w‖ := by
      funext t; exact Real.sqrt_sq (norm_nonneg _)
    rw [hfun] at hsqrt
    have hval : 1 / (2 * Real.sqrt (‖x‖ ^ 2)) * (2 * ⟪x, w⟫) = ⟪x, w⟫ / ‖x‖ := by
      rw [Real.sqrt_sq (norm_nonneg x)]
      field_simp [ne_of_gt hnorm_pos]
    rwa [hval] at hsqrt
  have hinv : HasDerivAt (fun t : ℝ => ‖x + t • w‖⁻¹) (-(⟪x, w⟫ / ‖x‖ ^ 3)) 0 := by
    have hne0 : ‖x + (0 : ℝ) • w‖ ≠ 0 := by rw [h0x]; exact ne_of_gt hnorm_pos
    have h1 := hn.fun_inv hne0
    have hval : -(⟪x, w⟫ / ‖x‖) / ‖x + (0 : ℝ) • w‖ ^ 2 = -(⟪x, w⟫ / ‖x‖ ^ 3) := by
      rw [h0x]; field_simp [ne_of_gt hnorm_pos]
    rwa [hval] at h1
  have hprod := hinv.fun_smul hline
  have hval : ‖x + (0 : ℝ) • w‖⁻¹ • w + -(⟪x, w⟫ / ‖x‖ ^ 3) • (x + (0 : ℝ) • w) =
      ‖x‖⁻¹ • w - (⟪x, w⟫ / ‖x‖ ^ 3) • x := by
    rw [h0x, neg_smul, sub_eq_add_neg]
  rwa [hval] at hprod

private lemma fderiv_projUnit {x w : En} (hx : x ≠ 0) :
    fderiv ℝ (projUnit (n := n)) x w = (‖x‖⁻¹) • w - (⟪x, w⟫ / ‖x‖ ^ 3) • x := by
  have h1 := hasDerivAt_line (w := w) ((contDiffAt_projUnit hx).differentiableAt (by simp))
  exact h1.unique (hasDerivAt_projUnit_line hx)

private lemma inner_projUnit_deriv_self {x w : En} (hx : x ≠ 0) :
    ⟪projUnit x, fderiv ℝ (projUnit (n := n)) x w⟫ = 0 := by
  rw [fderiv_projUnit hx]
  unfold projUnit
  rw [inner_sub_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq]
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  simp only [conj_trivial]
  field_simp [hn]; ring

private lemma isPreconnected_compl_zero (hn : 1 ≤ n) :
    IsPreconnected ({(0 : En)}ᶜ : Set En) := by
  have hpath : ∀ x y : En, x ≠ 0 → y ≠ 0 →
      ∃ γ : ℝ → En, Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ≠ 0 := by
    intro x y hx hy
    by_cases hneg : ∃ c : ℝ, 0 < c ∧ y = (-c) • x
    · have hex_z : ∃ z : En, z ≠ 0 ∧ ⟪x, z⟫ = 0 := by
        let e0 : En := EuclideanSpace.single (0 : Fin (n + 1)) 1
        let e1 : En := EuclideanSpace.single ⟨1, by omega⟩ 1
        let z0 : En := ⟪x, e1⟫ • e0 - ⟪x, e0⟫ • e1
        by_cases hz0 : z0 = 0
        · have h0 : ⟪x, e0⟫ = 0 := by
            have := congrArg (fun v : En => v ⟨1, by omega⟩) hz0
            simp [z0, e0, e1, EuclideanSpace.single] at this
            exact this
          exact ⟨e0, by intro h; have := congrArg (fun v : En => v 0) h; simp [e0] at this, h0⟩
        · refine ⟨z0, hz0, ?_⟩
          simp only [z0, inner_sub_right, inner_smul_right]; ring
      obtain ⟨z, hz, hxz⟩ := hex_z
      obtain ⟨c, hc, rfl⟩ := hneg
      let γ : ℝ → En := fun t =>
        if t ≤ 1 / 2 then (1 - 2 * t) • x + (2 * t) • z
        else (2 - 2 * t) • z + (2 * t - 1) • ((-c) • x)
      have hcont : Continuous γ := by
        refine Continuous.if_le ?_ ?_ continuous_id continuous_const fun t ht => ?_
        · exact ((continuous_const.sub (continuous_const.mul continuous_id)).smul continuous_const).add
            ((continuous_const.mul continuous_id).smul continuous_const)
        · exact ((continuous_const.sub (continuous_const.mul continuous_id)).smul continuous_const).add
            (((continuous_const.mul continuous_id).sub continuous_const).smul continuous_const)
        · subst ht; norm_num
      refine ⟨γ, hcont, by simp [γ], by norm_num [γ], fun t ⟨ht0, ht1⟩ => ?_⟩
      have hzx : ⟪z, x⟫ = 0 := by rw [real_inner_comm]; exact hxz
      dsimp only [γ]; split_ifs with hle
      · intro h0
        have hix := congrArg (fun v => ⟪x, v⟫) h0
        have hiz := congrArg (fun v => ⟪z, v⟫) h0
        simp only [inner_add_right, inner_smul_right, hxz, hzx, mul_zero, add_zero, zero_add,
          inner_zero_right, real_inner_self_eq_norm_sq] at hix hiz
        have hx2 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
        have hz2 : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
        nlinarith
      · intro h0
        have hix := congrArg (fun v => ⟪x, v⟫) h0
        have hiz := congrArg (fun v => ⟪z, v⟫) h0
        simp only [inner_add_right, inner_smul_right, hxz, hzx, mul_zero, add_zero, zero_add,
          inner_zero_right, real_inner_self_eq_norm_sq] at hix hiz
        have hx2 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
        have hz2 : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
        have h1 : 2 - 2 * t = 0 := by nlinarith
        have h2 : (2 * t - 1) * (-c) = 0 := by nlinarith
        nlinarith
    · refine ⟨fun t => (1 - t) • x + t • y,
        ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const),
        by simp, by simp, fun t ⟨ht0, ht1⟩ h0 => ?_⟩
      by_cases ht_eq0 : t = 0
      · subst ht_eq0; simp [hx] at h0
      · by_cases ht_eq1 : t = 1
        · subst ht_eq1; simp [hy] at h0
        · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq0)
          have h1t_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht1 ht_eq1)
          apply hneg
          refine ⟨(1 - t) / t, div_pos h1t_pos ht_pos, ?_⟩
          have hty : t • y = (-(1 - t)) • x :=
            (eq_neg_of_add_eq_zero_right h0).trans (neg_smul (1 - t) x).symm
          have := congrArg (fun v : En => t⁻¹ • v) hty
          simp only [smul_smul, inv_mul_cancel₀ (ne_of_gt ht_pos), one_smul] at this
          rw [this]; congr 1; ring
  intro U V hUo hVo hsub ⟨x, hx0, hxU⟩ ⟨y, hy0, hyV⟩
  obtain ⟨γ, hγc, hγ0, hγ1, hγne⟩ := hpath x y hx0 hy0
  have hconnI : IsPreconnected (Set.Icc (0 : ℝ) 1) := isPreconnected_Icc
  have hsubI : Set.Icc (0 : ℝ) 1 ⊆ γ ⁻¹' U ∪ γ ⁻¹' V := fun t ht => hsub (hγne t ht)
  obtain ⟨t, htI, htU, htV⟩ := hconnI (γ ⁻¹' U) (γ ⁻¹' V) (hUo.preimage hγc) (hVo.preimage hγc)
    hsubI ⟨0, Set.left_mem_Icc.mpr zero_le_one, by rwa [Set.mem_preimage, hγ0]⟩
    ⟨1, Set.right_mem_Icc.mpr zero_le_one, by rwa [Set.mem_preimage, hγ1]⟩
  exact ⟨γ t, hγne t htI, htU, htV⟩

/-- **Beez–Killing Algebraic Lemma (`n ≥ 3`):**
If a real symmetric `n × n` matrix `M` (`3 ≤ n`) satisfies `M_{uu} M_{vv} - M_{uv}² = 1` for
all orthonormal pairs `u, v ∈ ℝ^n`, then `M = ε • I` for a uniform sign `ε ∈ {+1, -1}`! -/
private lemma beez_killing_matrix {n : ℕ} (hn : 3 ≤ n) (M : Matrix (Fin n) (Fin n) ℝ)
    (hMs : M.IsHermitian)
    (hgauss : ∀ u v : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 → ‖v‖ = 1 → ⟪u, v⟫ = 0 →
      (u ⬝ᵥ (M *ᵥ u)) * (v ⬝ᵥ (M *ᵥ v)) - (u ⬝ᵥ (M *ᵥ v)) ^ 2 = 1) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ u v : EuclideanSpace ℝ (Fin n), u ⬝ᵥ (M *ᵥ v) = ε * ⟪u, v⟫ := by
  let b := hMs.eigenvectorBasis
  let lam := hMs.eigenvalues
  have hlam_prod : ∀ i j : Fin n, i ≠ j → lam i * lam j = 1 := by
    intro i j hij
    have hg := hgauss (b i) (b j) (b.orthonormal.1 i) (b.orthonormal.1 j) (b.orthonormal.2 hij)
    have hdot : ∀ a c : Fin n, (⇑(b a) : Fin n → ℝ) ⬝ᵥ (M *ᵥ ⇑(b c)) = if a = c then lam c else 0 := by
      intro a c
      have hmul : M *ᵥ ⇑(b c) = lam c • ⇑(b c) := hMs.mulVec_eigenvectorBasis c
      rw [hmul, dotProduct_smul, smul_eq_mul]
      have hinner : (⇑(b a) : Fin n → ℝ) ⬝ᵥ ⇑(b c) = ⟪b a, b c⟫ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct_comm]
      rw [hinner]
      by_cases hac : a = c
      · subst hac; rw [real_inner_self_eq_norm_sq, b.orthonormal.1 a]; simp
      · rw [b.orthonormal.2 hac]; simp [hac]
    rw [hdot i i, hdot j j, hdot i j] at hg
    simpa [hij] using hg
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp only [i0, i1] at this; omega
  have h02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp only [i0, i2] at this; omega
  have h12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp only [i1, i2] at this; omega
  have hp01 := hlam_prod i0 i1 h01
  have hp02 := hlam_prod i0 i2 h02
  have hp12 := hlam_prod i1 i2 h12
  have hlam0_sq : lam i0 ^ 2 = 1 := by
    have h012 : lam i0 ^ 2 * (lam i1 * lam i2) = (lam i0 * lam i1) * (lam i0 * lam i2) := by ring
    rw [hp12, hp01, hp02] at h012; linarith
  have hε : lam i0 = 1 ∨ lam i0 = -1 := sq_eq_one_iff.mp hlam0_sq
  have hlam_all : ∀ k : Fin n, lam k = lam i0 := by
    intro k
    by_cases hk0 : k = i0
    · rw [hk0]
    · have hpk0 := hlam_prod k i0 hk0
      rcases hε with h1 | h1 <;> rw [h1] at hpk0 ⊢ <;> linarith
  refine ⟨lam i0, hε, fun u v => ?_⟩
  have hv : v = ∑ k : Fin n, ⟪b k, v⟫ • b k := (b.sum_repr' v).symm
  have hMv : M *ᵥ (v : Fin n → ℝ) = lam i0 • (v : Fin n → ℝ) := by
    conv_lhs => rw [hv]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum, Matrix.mulVec_smul]
    have hterm : ∀ k : Fin n, ⟪b k, v⟫ • (M *ᵥ ⇑(b k)) = lam i0 • (⟪b k, v⟫ • (⇑(b k) : Fin n → ℝ)) := by
      intro k
      have hk_ev : M *ᵥ ⇑(b k) = lam k • (⇑(b k) : Fin n → ℝ) := hMs.mulVec_eigenvectorBasis k
      rw [hk_ev, hlam_all k, smul_comm]
    simp_rw [hterm, ← Finset.smul_sum]
    congr 1
    have hv' := congrArg WithLp.ofLp hv.symm
    simpa only [WithLp.ofLp_sum, WithLp.ofLp_smul] using hv'
  rw [hMv, dotProduct_smul, smul_eq_mul]
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct_comm]

/-! ### Modular Steps for Codimension-1 Sphere Rigidity -/

private lemma sphere_F_inner {f : En → En} (hf : ContDiff ℝ 3 f)
    (hiso : ∀ p : En, ‖p‖ = 1 → ∀ v : En, ⟪p, v⟫ = 0 → ‖fderiv ℝ f p v‖ = ‖v‖)
    {x : En} (hx : x ≠ 0) (u v : En) :
    ⟪fderiv ℝ (fun y => f (projUnit y)) x u, fderiv ℝ (fun y => f (projUnit y)) x v⟫ =
      (1 / ‖x‖ ^ 2) * (⟪u, v⟫ - ⟪x, u⟫ * ⟪x, v⟫ / ‖x‖ ^ 2) := by
  have hchain : ∀ w : En, fderiv ℝ (fun y => f (projUnit y)) x w =
      fderiv ℝ f (projUnit x) (fderiv ℝ projUnit x w) := by
    intro w
    have hfd := ((hf.differentiable (by norm_num) (projUnit x)).hasFDerivAt.comp x
      ((contDiffAt_projUnit hx).differentiableAt (by simp)).hasFDerivAt).fderiv
    exact congrArg (fun L => L w) hfd
  rw [hchain u, hchain v]
  have hpu_norm : ‖projUnit x‖ = 1 := norm_projUnit hx
  have hpu_orth : ∀ w : En, ⟪projUnit x, fderiv ℝ projUnit x w⟫ = 0 :=
    fun w => inner_projUnit_deriv_self hx
  have hpol : ∀ a b : En, ⟪projUnit x, a⟫ = 0 → ⟪projUnit x, b⟫ = 0 →
      ⟪fderiv ℝ f (projUnit x) a, fderiv ℝ f (projUnit x) b⟫ = ⟪a, b⟫ := by
    intro a b ha hb
    have hab : ⟪projUnit x, a + b⟫ = 0 := by rw [inner_add_right, ha, hb, add_zero]
    have h1 := hiso (projUnit x) hpu_norm (a + b) hab
    have h2 := hiso (projUnit x) hpu_norm a ha
    have h3 := hiso (projUnit x) hpu_norm b hb
    have hsq : ‖fderiv ℝ f (projUnit x) (a + b)‖ ^ 2 = ‖a + b‖ ^ 2 := by rw [h1]
    rw [map_add, norm_add_sq_real, norm_add_sq_real, h2, h3] at hsq
    linarith
  rw [hpol _ _ (hpu_orth u) (hpu_orth v), fderiv_projUnit hx, fderiv_projUnit hx]
  rw [inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm u x]
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  simp only [conj_trivial]
  field_simp [hxn]; ring

private lemma sphere_F_cd {f : En → En} (hf : ContDiff ℝ 3 f) {x : En} (hx : x ≠ 0) :
    ContDiffAt ℝ 3 (fun y : En => f (projUnit y)) x :=
  hf.contDiffAt.comp x ((contDiffAt_projUnit hx).of_le (by norm_num))

private lemma sphere_F_cd2 {f : En → En} (hf : ContDiff ℝ 3 f) {x : En} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (fun y : En => f (projUnit y)) x :=
  (sphere_F_cd hf hx).of_le (by norm_num)

private lemma sphere_D2_apply_cd1 {f : En → En} (hf : ContDiff ℝ 3 f) (a b : En) {x : En} (hx : x ≠ 0) :
    ContDiffAt ℝ 1 (fun y : En => fderiv ℝ (fderiv ℝ (fun z => f (projUnit z))) y a b) x := by
  have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fun z : En => f (projUnit z)))) x :=
    ((sphere_F_cd hf hx).fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  have h1 : ContDiffAt ℝ 1 (⇑(ContinuousLinearMap.apply ℝ (En →L[ℝ] En) a) ∘
      fderiv ℝ (fderiv ℝ (fun z : En => f (projUnit z)))) x :=
    (ContinuousLinearMap.apply ℝ (En →L[ℝ] En) a).contDiff.contDiffAt.comp x hcd1
  exact (ContinuousLinearMap.apply ℝ En b).contDiff.contDiffAt.comp x h1

private lemma sphere_dF_rad {f : En → En} (hf : ContDiff ℝ 3 f)
    (hiso : ∀ p : En, ‖p‖ = 1 → ∀ v : En, ⟪p, v⟫ = 0 → ‖fderiv ℝ f p v‖ = ‖v‖)
    {x : En} (hx : x ≠ 0) :
    fderiv ℝ (fun y => f (projUnit y)) x x = 0 := by
  have h0 := sphere_F_inner hf hiso hx x x
  conv_rhs at h0 => rw [real_inner_self_eq_norm_sq]
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hzero : ⟪fderiv ℝ (fun y => f (projUnit y)) x x, fderiv ℝ (fun y => f (projUnit y)) x x⟫ = 0 := by
    rw [h0]; field_simp [hxn]; ring
  exact inner_self_eq_zero.mp hzero

private lemma sphere_dF_scale {f : En → En} (hf : ContDiff ℝ 3 f)
    {x : En} (hx : x ≠ 0) {t : ℝ} (ht : 0 < t) (w : En) :
    fderiv ℝ (fun y => f (projUnit y)) (t • x) w = t⁻¹ • fderiv ℝ (fun y => f (projUnit y)) x w := by
  let F : En → En := fun y => f (projUnit y)
  have hF_hom : ∀ s : ℝ, 0 < s → ∀ y : En, y ≠ 0 → F (s • y) = F y := by
    intro s hs y _
    dsimp only [F, projUnit]
    rw [norm_smul, Real.norm_of_nonneg (le_of_lt hs), mul_inv, smul_smul]
    congr 2; field_simp [ne_of_gt hs]
  have hev : (fun y : En => F (t • y)) =ᶠ[𝓝 x] F := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    exact hF_hom t ht y hy
  have hcomp : HasFDerivAt (fun y : En => F (t • y))
      ((fderiv ℝ F (t • x)).comp (t • ContinuousLinearMap.id ℝ En)) x := by
    have htx : t • x ≠ 0 := smul_ne_zero (ne_of_gt ht) hx
    exact ((sphere_F_cd hf htx).differentiableAt (by norm_num)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul t)
  have h1 := (hcomp.congr_of_eventuallyEq hev.symm).fderiv
  have h2 := congrArg (fun L => L w) h1
  change fderiv ℝ F x w = fderiv ℝ F (t • x) (t • w) at h2
  rw [map_smul] at h2
  have h3 := congrArg (fun v : En => t⁻¹ • v) h2
  simp only [smul_smul, inv_mul_cancel₀ (ne_of_gt ht), one_smul] at h3
  exact h3.symm

private lemma sphere_D2_rad {f : En → En} (hf : ContDiff ℝ 3 f)
    {p : En} (hp : ‖p‖ = 1) (w : En) :
    fderiv ℝ (fderiv ℝ (fun y => f (projUnit y))) p p w = -fderiv ℝ (fun y => f (projUnit y)) p w := by
  let F : En → En := fun y => f (projUnit y)
  have hp0 : p ≠ 0 := by intro h; rw [h, norm_zero] at hp; norm_num at hp
  have hD2_diff : DifferentiableAt ℝ (fderiv ℝ F) p :=
    ((sphere_F_cd2 hf hp0).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hline : HasDerivAt (fun t : ℝ => fderiv ℝ F (p + t • p) w) (fderiv ℝ (fderiv ℝ F) p p w) 0 := by
    have hgu : DifferentiableAt ℝ (fun y => fderiv ℝ F y w) p :=
      (ContinuousLinearMap.apply ℝ En w).differentiableAt.comp p hD2_diff
    have h1 := hasDerivAt_line (w := p) hgu
    rwa [fderiv_apply_eq hD2_diff] at h1
  have hev : (fun t : ℝ => fderiv ℝ F (p + t • p) w) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ => (1 + t)⁻¹ • fderiv ℝ F p w := by
    have hnb : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), 0 < 1 + t :=
      (continuous_const.add continuous_id).continuousAt.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [hnb] with t ht
    have hpt : p + t • p = (1 + t) • p := by rw [add_smul, one_smul]
    rw [hpt, sphere_dF_scale hf hp0 ht w]
  have hinv : HasDerivAt (fun t : ℝ => (1 + t)⁻¹) (-1) 0 := by
    have hadd : HasDerivAt (fun t : ℝ => (1 : ℝ) + t) 1 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_id (0 : ℝ))
    have h1 := hadd.fun_inv (by norm_num)
    norm_num at h1; exact h1
  have h2 : HasDerivAt (fun t : ℝ => (1 + t)⁻¹ • fderiv ℝ F p w) (-fderiv ℝ F p w) 0 := by
    simpa using hinv.smul_const (fderiv ℝ F p w)
  exact hline.unique (h2.congr_of_eventuallyEq hev)

private lemma sphere_D2_normal {f : En → En} (hf : ContDiff ℝ 3 f)
    (hiso : ∀ p : En, ‖p‖ = 1 → ∀ v : En, ⟪p, v⟫ = 0 → ‖fderiv ℝ f p v‖ = ‖v‖)
    {p : En} (hp : ‖p‖ = 1) {u v w : En}
    (hu : ⟪p, u⟫ = 0) (hv : ⟪p, v⟫ = 0) (hw : ⟪p, w⟫ = 0) :
    ⟪fderiv ℝ (fderiv ℝ (fun y => f (projUnit y))) p u v,
      fderiv ℝ (fun y => f (projUnit y)) p w⟫ = 0 := by
  let F : En → En := fun y => f (projUnit y)
  have hp0 : p ≠ 0 := by intro h; rw [h, norm_zero] at hp; norm_num at hp
  have hD2_diff : DifferentiableAt ℝ (fderiv ℝ F) p :=
    ((sphere_F_cd2 hf hp0).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsymm : ∀ a b : En, fderiv ℝ (fderiv ℝ F) p a b = fderiv ℝ (fderiv ℝ F) p b a :=
    fun a b => (sphere_F_cd2 hf hp0).isSymmSndFDerivAt (by norm_num) a b
  have hderiv_tan : ∀ a b c : En, ⟪p, a⟫ = 0 → ⟪p, b⟫ = 0 → ⟪p, c⟫ = 0 →
      ⟪fderiv ℝ (fderiv ℝ F) p c a, fderiv ℝ F p b⟫ +
        ⟪fderiv ℝ F p a, fderiv ℝ (fderiv ℝ F) p c b⟫ = 0 := by
    intro a b c ha hb hc
    have hga : DifferentiableAt ℝ (fun y => fderiv ℝ F y a) p :=
      (ContinuousLinearMap.apply ℝ En a).differentiableAt.comp p hD2_diff
    have hgb : DifferentiableAt ℝ (fun y => fderiv ℝ F y b) p :=
      (ContinuousLinearMap.apply ℝ En b).differentiableAt.comp p hD2_diff
    have h1 := (hasDerivAt_line (w := c) hga).inner ℝ (hasDerivAt_line (w := c) hgb)
    rw [fderiv_apply_eq hD2_diff, fderiv_apply_eq hD2_diff, zero_smul, add_zero] at h1
    have hev : (fun t : ℝ => ⟪fderiv ℝ F (p + t • c) a, fderiv ℝ F (p + t • c) b⟫) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => (1 / (1 + t ^ 2 * ‖c‖ ^ 2)) *
          (⟪a, b⟫ - (t * ⟪c, a⟫) * (t * ⟪c, b⟫) / (1 + t ^ 2 * ‖c‖ ^ 2)) := by
      have hcont : Continuous (fun t : ℝ => p + t • c) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hnb : ∀ᶠ t in 𝓝 (0 : ℝ), p + t • c ≠ 0 := by
        have hmem : {(0 : En)}ᶜ ∈ 𝓝 (p + (0 : ℝ) • c) := by
          rw [zero_smul, add_zero]; exact isOpen_compl_singleton.mem_nhds hp0
        exact hcont.continuousAt.eventually hmem
      filter_upwards [hnb] with t ht
      rw [sphere_F_inner hf hiso ht a b]
      have hnsq : ‖p + t • c‖ ^ 2 = 1 + t ^ 2 * ‖c‖ ^ 2 := by
        rw [norm_add_sq_real, hp, inner_smul_right, hc, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      have hia : ⟪p + t • c, a⟫ = t * ⟪c, a⟫ := by
        rw [inner_add_left, ha, inner_smul_left, zero_add]; simp
      have hib : ⟪p + t • c, b⟫ = t * ⟪c, b⟫ := by
        rw [inner_add_left, hb, inner_smul_left, zero_add]; simp
      rw [hnsq, hia, hib]
    have hd0 : HasDerivAt (fun t : ℝ => (1 / (1 + t ^ 2 * ‖c‖ ^ 2)) *
        (⟪a, b⟫ - (t * ⟪c, a⟫) * (t * ⟪c, b⟫) / (1 + t ^ 2 * ‖c‖ ^ 2))) 0 0 := by
      have hden : HasDerivAt (fun t : ℝ => 1 + t ^ 2 * ‖c‖ ^ 2) 0 0 := by
        have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add
          (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (‖c‖ ^ 2))
        exact h.congr_deriv (by simp)
      have hnum : HasDerivAt (fun t : ℝ => (t * ⟪c, a⟫) * (t * ⟪c, b⟫)) 0 0 := by
        have h := ((hasDerivAt_id (0 : ℝ)).mul_const ⟪c, a⟫).fun_mul
          ((hasDerivAt_id (0 : ℝ)).mul_const ⟪c, b⟫)
        exact h.congr_deriv (by simp)
      have hq1 : HasDerivAt (fun t : ℝ => 1 / (1 + t ^ 2 * ‖c‖ ^ 2)) 0 0 := by
        have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_div hden (by norm_num)
        have hv : ((0 : ℝ) * (1 + (0 : ℝ) ^ 2 * ‖c‖ ^ 2) - 1 * 0) / (1 + (0 : ℝ) ^ 2 * ‖c‖ ^ 2) ^ 2 = 0 := by ring
        rwa [hv] at h
      have hq2 : HasDerivAt (fun t : ℝ => ⟪a, b⟫ - (t * ⟪c, a⟫) * (t * ⟪c, b⟫) / (1 + t ^ 2 * ‖c‖ ^ 2)) 0 0 := by
        have hdiv := hnum.fun_div hden (by norm_num)
        have h := (hasDerivAt_const (0 : ℝ) ⟪a, b⟫).fun_sub hdiv
        have hv : (0 : ℝ) - (0 * (1 + (0 : ℝ) ^ 2 * ‖c‖ ^ 2) - 0 * ⟪c, a⟫ * (0 * ⟪c, b⟫) * 0) /
            (1 + (0 : ℝ) ^ 2 * ‖c‖ ^ 2) ^ 2 = 0 := by ring
        rwa [hv] at h
      have hmul := hq1.fun_mul hq2
      have hv : (0 : ℝ) * (⟪a, b⟫ - 0 * ⟪c, a⟫ * (0 * ⟪c, b⟫) / (1 + (0 : ℝ) ^ 2 * ‖c‖ ^ 2)) +
          1 / (1 + (0 : ℝ) ^ 2 * ‖c‖ ^ 2) * 0 = 0 := by ring
      rwa [hv] at hmul
    have heq := h1.unique (hd0.congr_of_eventuallyEq hev)
    linarith [real_inner_comm (fderiv ℝ F p a) (fderiv ℝ (fderiv ℝ F) p c b)]
  have h1 := hderiv_tan v w u hv hw hu
  have h2 := hderiv_tan w u v hw hu hv
  have h3 := hderiv_tan u v w hu hv hw
  rw [hsymm v u] at h2
  rw [hsymm w u, hsymm w v] at h3
  linarith [real_inner_comm (fderiv ℝ F p v) (fderiv ℝ (fderiv ℝ F) p u w),
    real_inner_comm (fderiv ℝ F p w) (fderiv ℝ (fderiv ℝ F) p u v),
    real_inner_comm (fderiv ℝ F p u) (fderiv ℝ (fderiv ℝ F) p v w)]

private lemma sphere_gauss_eq {f : En → En} (hf : ContDiff ℝ 3 f)
    (hiso : ∀ p : En, ‖p‖ = 1 → ∀ v : En, ⟪p, v⟫ = 0 → ‖fderiv ℝ f p v‖ = ‖v‖)
    {p : En} (hp : ‖p‖ = 1) {u v : En}
    (hu1 : ‖u‖ = 1) (hv1 : ‖v‖ = 1) (hpu : ⟪p, u⟫ = 0) (hpv : ⟪p, v⟫ = 0) (huv : ⟪u, v⟫ = 0) :
    ⟪fderiv ℝ (fderiv ℝ (fun y => f (projUnit y))) p u u,
      fderiv ℝ (fderiv ℝ (fun y => f (projUnit y))) p v v⟫ -
      ‖fderiv ℝ (fderiv ℝ (fun y => f (projUnit y))) p u v‖ ^ 2 = 1 := by
  let F : En → En := fun y => f (projUnit y)
  let D2 : En → En → En → En := fun x a b => fderiv ℝ (fderiv ℝ F) x a b
  have hp0 : p ≠ 0 := by intro h; rw [h, norm_zero] at hp; norm_num at hp
  have hD2_diff : ∀ x : En, x ≠ 0 → DifferentiableAt ℝ (fderiv ℝ F) x := fun x hx =>
    ((sphere_F_cd2 hf hx).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hD2_symm : ∀ x : En, x ≠ 0 → ∀ a b : En, D2 x a b = D2 x b a := fun x hx a b =>
    (sphere_F_cd2 hf hx).isSymmSndFDerivAt (by norm_num) a b
  -- Equation 1 along `p + t • b`:
  have hEq1 : ∀ a b : En, ‖a‖ = 1 → ‖b‖ = 1 → ⟪p, a⟫ = 0 → ⟪p, b⟫ = 0 → ⟪a, b⟫ = 0 →
      ⟪fderiv ℝ (fun y => D2 y b a) p b, fderiv ℝ F p a⟫ + ‖D2 p b a‖ ^ 2 = -1 := by
    intro a b ha1 hb1 hpa hpb hab
    have hnb : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), p + t • b ≠ 0 := by
      have hcont : Continuous (fun t : ℝ => p + t • b) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hmem : {(0 : En)}ᶜ ∈ 𝓝 (p + (0 : ℝ) • b) := by
        rw [zero_smul, add_zero]; exact isOpen_compl_singleton.mem_nhds hp0
      exact hcont.continuousAt.eventually hmem
    have h1st : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
        2 * ⟪D2 (p + t • b) b a, fderiv ℝ F (p + t • b) a⟫ = -2 * t / (1 + t ^ 2) ^ 2 := by
      filter_upwards [hnb.eventually_nhds] with t ht_nhds
      have ht : p + t • b ≠ 0 := ht_nhds.self_of_nhds
      have hga : DifferentiableAt ℝ (fun y => fderiv ℝ F y a) (p + t • b) :=
        (ContinuousLinearMap.apply ℝ En a).differentiableAt.comp _ (hD2_diff _ ht)
      have hL : HasDerivAt (fun s : ℝ => ⟪fderiv ℝ F (p + s • b) a, fderiv ℝ F (p + s • b) a⟫)
          (2 * ⟪D2 (p + t • b) b a, fderiv ℝ F (p + t • b) a⟫) t := by
        have h := (hasDerivAt_line_at (w := b) hga).inner ℝ (hasDerivAt_line_at (w := b) hga)
        rw [fderiv_apply_eq (hD2_diff _ ht)] at h
        have hval : ⟪fderiv ℝ F (p + t • b) a, D2 (p + t • b) b a⟫ +
            ⟪D2 (p + t • b) b a, fderiv ℝ F (p + t • b) a⟫ =
            2 * ⟪D2 (p + t • b) b a, fderiv ℝ F (p + t • b) a⟫ := by
          rw [real_inner_comm (D2 (p + t • b) b a) (fderiv ℝ F (p + t • b) a)]; ring
        rwa [hval] at h
      have hev_t : (fun s : ℝ => ⟪fderiv ℝ F (p + s • b) a, fderiv ℝ F (p + s • b) a⟫) =ᶠ[𝓝 t]
          fun s : ℝ => 1 / (1 + s ^ 2) := by
        filter_upwards [ht_nhds] with s hs
        rw [sphere_F_inner hf hiso hs a a]
        have hnsq : ‖p + s • b‖ ^ 2 = 1 + s ^ 2 := by
          rw [norm_add_sq_real, hp, inner_smul_right, hpb, norm_smul, hb1, Real.norm_eq_abs, mul_one, sq_abs]
          ring
        have hia : ⟪p + s • b, a⟫ = 0 := by
          rw [inner_add_left, hpa, inner_smul_left, real_inner_comm a b, hab]; simp
        have haa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha1]; norm_num
        rw [hnsq, hia, haa]; ring
      have hR : HasDerivAt (fun s : ℝ => 1 / (1 + s ^ 2)) (-2 * t / (1 + t ^ 2) ^ 2) t := by
        have hden : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * t) t := by
          have h := (hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id t).pow 2)
          simpa using h
        have h := (hasDerivAt_const t (1 : ℝ)).fun_div hden (by positivity)
        have hval : (0 * (1 + t ^ 2) - 1 * (2 * t)) / (1 + t ^ 2) ^ 2 = -2 * t / (1 + t ^ 2) ^ 2 := by ring
        rwa [hval] at h
      exact hL.unique (hR.congr_of_eventuallyEq hev_t)
    have hcd_ba : ContDiffAt ℝ 1 (fun y => D2 y b a) p := sphere_D2_apply_cd1 hf b a hp0
    have hga0 : DifferentiableAt ℝ (fun y => fderiv ℝ F y a) p :=
      (ContinuousLinearMap.apply ℝ En a).differentiableAt.comp p (hD2_diff p hp0)
    have hL2 := ((hasDerivAt_line (w := b) (hcd_ba.differentiableAt (by norm_num))).inner ℝ
      (hasDerivAt_line (w := b) hga0)).const_mul (2 : ℝ)
    rw [fderiv_apply_eq (hD2_diff p hp0), zero_smul, add_zero, real_inner_self_eq_norm_sq] at hL2
    have hR2 : HasDerivAt (fun t : ℝ => -2 * t / (1 + t ^ 2) ^ 2) (-2) 0 := by
      have hnum : HasDerivAt (fun t : ℝ => -2 * t) (-2) 0 := by
        have h := (hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)
        have hv : (-2 : ℝ) * 1 = -2 := by norm_num
        rwa [hv] at h
      have hden : HasDerivAt (fun t : ℝ => (1 + t ^ 2) ^ 2) 0 0 := by
        have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) 0 0 := by
          have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add ((hasDerivAt_id (0 : ℝ)).pow 2)
          exact h.congr_deriv (by simp)
        have h2 := h1.pow 2
        have hv : ((2 : ℕ) : ℝ) * (1 + (0 : ℝ) ^ 2) ^ (2 - 1) * 0 = 0 := by norm_num
        rwa [hv] at h2
      have hdiv := hnum.fun_div hden (by norm_num)
      have hv : (-2 * (1 + (0 : ℝ) ^ 2) ^ 2 - (-2 * 0) * 0) / ((1 + (0 : ℝ) ^ 2) ^ 2) ^ 2 = -2 := by norm_num
      rwa [hv] at hdiv
    have heq := hL2.unique (hR2.congr_of_eventuallyEq h1st)
    linarith
  -- Mixed equation along `p + s • u + t • v`:
  have hnb_s : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), p + s • u ≠ 0 := by
    have hcont : Continuous (fun s : ℝ => p + s • u) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hmem : {(0 : En)}ᶜ ∈ 𝓝 (p + (0 : ℝ) • u) := by
      rw [zero_smul, add_zero]; exact isOpen_compl_singleton.mem_nhds hp0
    exact hcont.continuousAt.eventually hmem
  have hmix_s : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ),
      ⟪fderiv ℝ F (p + s • u) u, D2 (p + s • u) v v⟫ +
        ⟪D2 (p + s • u) v u, fderiv ℝ F (p + s • u) v⟫ = -s / (1 + s ^ 2) ^ 2 := by
    filter_upwards [hnb_s] with s hs
    have hgu : DifferentiableAt ℝ (fun y => fderiv ℝ F y u) (p + s • u) :=
      (ContinuousLinearMap.apply ℝ En u).differentiableAt.comp _ (hD2_diff _ hs)
    have hgv : DifferentiableAt ℝ (fun y => fderiv ℝ F y v) (p + s • u) :=
      (ContinuousLinearMap.apply ℝ En v).differentiableAt.comp _ (hD2_diff _ hs)
    have hL := (hasDerivAt_line (w := v) hgu).inner ℝ (hasDerivAt_line (w := v) hgv)
    rw [fderiv_apply_eq (hD2_diff _ hs), fderiv_apply_eq (hD2_diff _ hs), zero_smul, add_zero] at hL
    have hev_t : (fun t : ℝ => ⟪fderiv ℝ F ((p + s • u) + t • v) u, fderiv ℝ F ((p + s • u) + t • v) v⟫) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => -(s * t) / (1 + s ^ 2 + t ^ 2) ^ 2 := by
      have hcont : Continuous (fun t : ℝ => (p + s • u) + t • v) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hnb_t : ∀ᶠ t in 𝓝 (0 : ℝ), (p + s • u) + t • v ≠ 0 := by
        have hmem : {(0 : En)}ᶜ ∈ 𝓝 ((p + s • u) + (0 : ℝ) • v) := by
          rw [zero_smul, add_zero]; exact isOpen_compl_singleton.mem_nhds hs
        exact hcont.continuousAt.eventually hmem
      filter_upwards [hnb_t] with t ht
      rw [sphere_F_inner hf hiso ht u v]
      have hnsq_su : ‖p + s • u‖ ^ 2 = 1 + s ^ 2 := by
        rw [norm_add_sq_real, hp, inner_smul_right, hpu, norm_smul, hu1, Real.norm_eq_abs, mul_one, sq_abs]
        ring
      have hnsq : ‖(p + s • u) + t • v‖ ^ 2 = 1 + s ^ 2 + t ^ 2 := by
        rw [norm_add_sq_real, hnsq_su, inner_smul_right, inner_add_left, hpv, inner_smul_left, huv,
          norm_smul, hv1, Real.norm_eq_abs, mul_one, sq_abs]
        simp
      have hiu : ⟪(p + s • u) + t • v, u⟫ = s := by
        rw [inner_add_left, inner_add_left, hpu, inner_smul_left, real_inner_self_eq_norm_sq, hu1,
          inner_smul_left, real_inner_comm u v, huv]
        simp
      have hiv : ⟪(p + s • u) + t • v, v⟫ = t := by
        rw [inner_add_left, inner_add_left, hpv, inner_smul_left, huv,
          inner_smul_left, real_inner_self_eq_norm_sq, hv1]
        simp
      rw [hnsq, hiu, hiv, huv]
      have hpos : (1 + s ^ 2 + t ^ 2) ≠ 0 := by positivity
      field_simp [hpos]; ring
    have hR : HasDerivAt (fun t : ℝ => -(s * t) / (1 + s ^ 2 + t ^ 2) ^ 2) (-s / (1 + s ^ 2) ^ 2) 0 := by
      have hnum : HasDerivAt (fun t : ℝ => -(s * t)) (-s) 0 := by
        have h := ((hasDerivAt_id (0 : ℝ)).const_mul s).fun_neg
        have hv : -(s * 1) = -s := by ring
        rwa [hv] at h
      have hden : HasDerivAt (fun t : ℝ => (1 + s ^ 2 + t ^ 2) ^ 2) 0 0 := by
        have h1 : HasDerivAt (fun t : ℝ => (1 + s ^ 2) + t ^ 2) 0 0 := by
          have h := (hasDerivAt_const (0 : ℝ) (1 + s ^ 2)).fun_add ((hasDerivAt_id (0 : ℝ)).pow 2)
          exact h.congr_deriv (by simp)
        have h2 := h1.pow 2
        have hv : ((2 : ℕ) : ℝ) * (1 + s ^ 2 + (0 : ℝ) ^ 2) ^ (2 - 1) * 0 = 0 := by ring
        rwa [hv] at h2
      have hpos : (1 + s ^ 2 + (0 : ℝ) ^ 2) ^ 2 ≠ 0 := by positivity
      have h := hnum.fun_div hden hpos
      have hval : (-s * (1 + s ^ 2 + (0 : ℝ) ^ 2) ^ 2 - -(s * 0) * 0) /
          ((1 + s ^ 2 + (0 : ℝ) ^ 2) ^ 2) ^ 2 = -s / (1 + s ^ 2) ^ 2 := by
        have hne : (1 + s ^ 2) ≠ 0 := by positivity
        field_simp [hne]; ring
      rwa [hval] at h
    exact hL.unique (hR.congr_of_eventuallyEq hev_t)
  have hcd_vu : ContDiffAt ℝ 1 (fun y => D2 y v u) p := sphere_D2_apply_cd1 hf v u hp0
  have hcd_vv : ContDiffAt ℝ 1 (fun y => D2 y v v) p := sphere_D2_apply_cd1 hf v v hp0
  have hgu0 : DifferentiableAt ℝ (fun y => fderiv ℝ F y u) p :=
    (ContinuousLinearMap.apply ℝ En u).differentiableAt.comp p (hD2_diff p hp0)
  have hgv0 : DifferentiableAt ℝ (fun y => fderiv ℝ F y v) p :=
    (ContinuousLinearMap.apply ℝ En v).differentiableAt.comp p (hD2_diff p hp0)
  have hLmix := ((hasDerivAt_line (w := u) hgu0).inner ℝ
      (hasDerivAt_line (w := u) (hcd_vv.differentiableAt (by norm_num)))).fun_add
    ((hasDerivAt_line (w := u) (hcd_vu.differentiableAt (by norm_num))).inner ℝ
      (hasDerivAt_line (w := u) hgv0))
  rw [fderiv_apply_eq (hD2_diff p hp0), fderiv_apply_eq (hD2_diff p hp0), zero_smul, add_zero] at hLmix
  have hRmix : HasDerivAt (fun s : ℝ => -s / (1 + s ^ 2) ^ 2) (-1) 0 := by
    have hnum : HasDerivAt (fun s : ℝ => -s) (-1) 0 := (hasDerivAt_id (0 : ℝ)).fun_neg
    have hden : HasDerivAt (fun s : ℝ => (1 + s ^ 2) ^ 2) 0 0 := by
      have h1 : HasDerivAt (fun s : ℝ => 1 + s ^ 2) 0 0 := by
        have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add ((hasDerivAt_id (0 : ℝ)).pow 2)
        exact h.congr_deriv (by simp)
      have h2 := h1.pow 2
      have hv : ((2 : ℕ) : ℝ) * (1 + (0 : ℝ) ^ 2) ^ (2 - 1) * 0 = 0 := by norm_num
      rwa [hv] at h2
    have hdiv := hnum.fun_div hden (by norm_num)
    have hv : (-1 * (1 + (0 : ℝ) ^ 2) ^ 2 - (-0) * 0) / ((1 + (0 : ℝ) ^ 2) ^ 2) ^ 2 = -1 := by norm_num
    rwa [hv] at hdiv
  have hmix_eq := hLmix.unique (hRmix.congr_of_eventuallyEq hmix_s)
  have hsym3_1 : fderiv ℝ (fun y => D2 y v u) p u = fderiv ℝ (fun y => D2 y u v) p u := by
    have heq : (fun y => D2 y v u) =ᶠ[𝓝 p] fun y => D2 y u v := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hp0] with y hy
      exact hD2_symm y hy v u
    exact congrArg (fun L : En →L[ℝ] En => L u) (heq.fderiv_eq (𝕜 := ℝ))
  have hsym3_2 : fderiv ℝ (fun y => D2 y v v) p u = fderiv ℝ (fun y => D2 y v u) p v := by
    have hcd_gv : ContDiffAt ℝ 2 (fun y => fderiv ℝ F y v) p :=
      (ContinuousLinearMap.apply ℝ En v).contDiff.contDiffAt.comp p
        ((sphere_F_cd hf hp0).fderiv_right (m := 2) (by norm_num))
    have hs := hcd_gv.isSymmSndFDerivAt (by norm_num) u v
    have hlhs : fderiv ℝ (fun y => D2 y v v) p u =
        fderiv ℝ (fderiv ℝ (fun y => fderiv ℝ F y v)) p u v := by
      have heq : (fun y => D2 y v v) =ᶠ[𝓝 p] fun y => fderiv ℝ (fun z => fderiv ℝ F z v) y v := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hp0] with y hy
        exact (fderiv_apply_eq (hD2_diff y hy)).symm
      exact (congrArg (fun L : En →L[ℝ] En => L u) (heq.fderiv_eq (𝕜 := ℝ))).trans
        (fderiv_apply_eq ((hcd_gv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)))
    have hrhs : fderiv ℝ (fun y => D2 y v u) p v =
        fderiv ℝ (fderiv ℝ (fun y => fderiv ℝ F y v)) p v u := by
      have heq : (fun y => D2 y v u) =ᶠ[𝓝 p] fun y => fderiv ℝ (fun z => fderiv ℝ F z v) y u := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hp0] with y hy
        rw [hD2_symm y hy v u]
        exact (fderiv_apply_eq (hD2_diff y hy)).symm
      exact (congrArg (fun L : En →L[ℝ] En => L v) (heq.fderiv_eq (𝕜 := ℝ))).trans
        (fderiv_apply_eq ((hcd_gv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)))
    rw [hlhs, hrhs, hs]
  have h1 := hEq1 u v hu1 hv1 hpu hpv huv
  have h2 := hEq1 v u hv1 hu1 hpv hpu (by rw [real_inner_comm]; exact huv)
  rw [hsym3_1, hsym3_2, hD2_symm p hp0 v u] at hmix_eq
  rw [hD2_symm p hp0 v u] at h1
  have hsq : ⟪D2 p u v, D2 p u v⟫ = ‖D2 p u v‖ ^ 2 := real_inner_self_eq_norm_sq _
  linarith [real_inner_comm (fderiv ℝ F p u) (fderiv ℝ (fun y => D2 y v u) p v),
    real_inner_comm (D2 p u v) (fderiv ℝ F p v), hsq]

private def laplaceNormal (f : En → En) (x : En) : En :=
  ((n : ℝ)⁻¹) • ∑ i : Fin (n + 1),
    fderiv ℝ (fderiv ℝ (fun y => f (projUnit y))) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)

private lemma sphere_laplace_normal_cd1 {f : En → En} (hf : ContDiff ℝ 3 f) {x : En} (hx : x ≠ 0) :
    ContDiffAt ℝ 1 (laplaceNormal (n := n) f) x :=
  (ContDiffAt.sum fun i _ => sphere_D2_apply_cd1 hf
    (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) hx).const_smul ((n : ℝ)⁻¹)

private lemma sphere_laplace_normal_prop (hn : 3 ≤ n) {f : En → En} (hf : ContDiff ℝ 3 f)
    (hiso : ∀ p : En, ‖p‖ = 1 → ∀ v : En, ⟪p, v⟫ = 0 → ‖fderiv ℝ f p v‖ = ‖v‖)
    {p : En} (hp : ‖p‖ = 1) :
    ‖laplaceNormal f p‖ = 1 ∧
    (∀ w : En, ⟪p, w⟫ = 0 → ⟪laplaceNormal f p, fderiv ℝ (fun y => f (projUnit y)) p w⟫ = 0) ∧
    ∀ u v : En, ⟪p, u⟫ = 0 → ⟪p, v⟫ = 0 →
      fderiv ℝ (fderiv ℝ (fun y => f (projUnit y))) p u v = ⟪u, v⟫ • laplaceNormal f p := by
  let F : En → En := fun y => f (projUnit y)
  let D2 : En → En → En → En := fun x a b => fderiv ℝ (fderiv ℝ F) x a b
  have hp0 : p ≠ 0 := by intro h; rw [h, norm_zero] at hp; norm_num at hp
  have hD2_symm : ∀ a b : En, D2 p a b = D2 p b a :=
    fun a b => (sphere_F_cd2 hf hp0).isSymmSndFDerivAt (by norm_num) a b
  let Tp : Submodule ℝ En := (Submodule.span ℝ {p})ᗮ
  have hdim_Tp : Module.finrank ℝ Tp = n := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {p})
    rw [finrank_span_singleton hp0, finrank_euclideanSpace_fin] at hadd
    change 1 + Module.finrank ℝ Tp = n + 1 at hadd
    omega
  let bTp : OrthonormalBasis (Fin n) ℝ Tp :=
    (stdOrthonormalBasis ℝ Tp).reindex (Fintype.equivFinOfCardEq (by simp [hdim_Tp]))
  let Im : Submodule ℝ En := Submodule.map (fderiv ℝ F p).toLinearMap Tp
  have hinj_Tp : ∀ x ∈ Tp, fderiv ℝ F p x = 0 → x = 0 := by
    intro x hx h0
    have hpx : ⟪p, x⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx
    have hnorm := sphere_F_inner hf hiso hp0 x x
    rw [h0, inner_zero_left, hp, hpx] at hnorm
    have hxx : ⟪x, x⟫ = 0 := by
      have h1 : (1 / (1 : ℝ) ^ 2) * (⟪x, x⟫ - 0 * 0 / (1 : ℝ) ^ 2) = ⟪x, x⟫ := by ring
      linarith
    exact inner_self_eq_zero.mp hxx
  have hdim_Im : Module.finrank ℝ Im = n := by
    have hker : LinearMap.ker ((fderiv ℝ F p).toLinearMap.domRestrict Tp) = ⊥ := by
      ext ⟨x, hx⟩
      simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mem_bot, Submodule.mk_eq_zero]
      exact ⟨fun h => hinj_Tp x hx h, fun h => by rw [h, map_zero]⟩
    have hrange : LinearMap.range ((fderiv ℝ F p).toLinearMap.domRestrict Tp) = Im := by
      ext y; simp [Im]
    have hrank := LinearMap.finrank_range_add_finrank_ker ((fderiv ℝ F p).toLinearMap.domRestrict Tp)
    rw [hrange, hker, finrank_bot, add_zero, hdim_Tp] at hrank
    exact hrank
  have hdim_Im_orth : Module.finrank ℝ Imᗮ = 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal Im
    rw [hdim_Im, finrank_euclideanSpace_fin] at hadd
    omega
  obtain ⟨ν_sub, hν_ne⟩ : ∃ v : Imᗮ, v ≠ 0 := by
    have hpos : 0 < Module.finrank ℝ Imᗮ := by omega
    have hnt : Nontrivial Imᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) hpos
    exact exists_ne 0
  let ν₀ : En := (‖(ν_sub : En)‖⁻¹) • (ν_sub : En)
  have hν0_norm : ‖ν₀‖ = 1 := by
    have hne : (ν_sub : En) ≠ 0 := fun h => hν_ne (Subtype.ext h)
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  have hν0_mem : ν₀ ∈ Imᗮ := Submodule.smul_mem _ _ ν_sub.property
  have hν0_orth : ∀ w : En, ⟪p, w⟫ = 0 → ⟪ν₀, fderiv ℝ F p w⟫ = 0 := by
    intro w hw
    have hwTp : w ∈ Tp := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hw
    rw [real_inner_comm]
    exact hν0_mem (fderiv ℝ F p w) ⟨w, hwTp, rfl⟩
  have hD2_colin : ∀ u v : En, ⟪p, u⟫ = 0 → ⟪p, v⟫ = 0 → D2 p u v = ⟪D2 p u v, ν₀⟫ • ν₀ := by
    intro u v hu hv
    have hmem : D2 p u v ∈ Imᗮ := by
      intro y hy
      obtain ⟨w, hwTp, rfl⟩ := hy
      have hw : ⟪p, w⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hwTp
      rw [real_inner_comm]
      exact sphere_D2_normal hf hiso hp hu hv hw
    have hspan : Submodule.span ℝ {⟨ν₀, hν0_mem⟩} = (⊤ : Submodule ℝ Imᗮ) := by
      apply Submodule.eq_top_of_finrank_eq
      have hne : (⟨ν₀, hν0_mem⟩ : Imᗮ) ≠ 0 := by
        intro h; have hval0 : ν₀ = 0 := by simpa [Submodule.coe_zero] using congrArg Subtype.val h
        rw [hval0, norm_zero] at hν0_norm; norm_num at hν0_norm
      rw [finrank_span_singleton hne, hdim_Im_orth]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (show (⟨D2 p u v, hmem⟩ : Imᗮ) ∈ Submodule.span ℝ {⟨ν₀, hν0_mem⟩} by rw [hspan]; trivial)
    have hval : c • ν₀ = D2 p u v := congrArg Subtype.val hc
    have hc_eq : c = ⟪D2 p u v, ν₀⟫ := by
      rw [← hval, inner_smul_left, real_inner_self_eq_norm_sq, hν0_norm]; simp
    rw [← hc_eq, hval]
  let M : Matrix (Fin n) (Fin n) ℝ := fun i j => ⟪D2 p (bTp i : En) (bTp j : En), ν₀⟫
  have hMs : M.IsHermitian := by
    ext i j
    change M j i = M i j
    dsimp only [M]
    rw [hD2_symm]
  have hclm_sum : ∀ (S : Finset (Fin n)) (L : Fin n → En →L[ℝ] En) (w : En),
      (∑ i ∈ S, L i) w = ∑ i ∈ S, L i w := by
    intro S L w
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg (L a w + ·) ih
  have hM_quad : ∀ x y : EuclideanSpace ℝ (Fin n),
      (x : Fin n → ℝ) ⬝ᵥ (M *ᵥ (y : Fin n → ℝ)) =
        ⟪D2 p (∑ i : Fin n, x i • (bTp i : En)) (∑ j : Fin n, y j • (bTp j : En)), ν₀⟫ := by
    intro x y
    have hD2_bil : D2 p (∑ i : Fin n, x i • (bTp i : En)) (∑ j : Fin n, y j • (bTp j : En)) =
        ∑ i : Fin n, ∑ j : Fin n, (x i * y j) • D2 p (bTp i : En) (bTp j : En) := by
      have h1 : fderiv ℝ (fderiv ℝ F) p (∑ i : Fin n, x i • (bTp i : En)) =
          ∑ i : Fin n, x i • fderiv ℝ (fderiv ℝ F) p (bTp i : En) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
      dsimp only [D2]
      rw [h1, hclm_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change x i • fderiv ℝ (fderiv ℝ F) p (bTp i : En) (∑ j : Fin n, y j • (bTp j : En)) = _
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_smul]
    rw [hD2_bil, sum_inner]
    simp only [dotProduct, Matrix.mulVec, M, Finset.mul_sum, sum_inner, inner_smul_left, conj_trivial]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hinner_b : ∀ a c : EuclideanSpace ℝ (Fin n),
      ⟪∑ i : Fin n, a i • (bTp i : En), ∑ j : Fin n, c j • (bTp j : En)⟫ = ⟪a, c⟫ := by
    intro a c
    have h1 : (∑ i : Fin n, a i • (bTp i : En)) = ((∑ i : Fin n, a i • bTp i : Tp) : En) := by simp
    have h2 : (∑ j : Fin n, c j • (bTp j : En)) = ((∑ j : Fin n, c j • bTp j : Tp) : En) := by simp
    rw [h1, h2]
    change ⟪∑ i : Fin n, a i • bTp i, ∑ j : Fin n, c j • bTp j⟫ = ⟪a, c⟫
    have hiso_b : ⟪bTp.repr (∑ i : Fin n, a i • bTp i), bTp.repr (∑ j : Fin n, c j • bTp j)⟫ =
        ⟪∑ i : Fin n, a i • bTp i, ∑ j : Fin n, c j • bTp j⟫ := bTp.repr.inner_map_map _ _
    rw [← hiso_b]
    have hrepr : ∀ z : EuclideanSpace ℝ (Fin n), bTp.repr (∑ i : Fin n, z i • bTp i) = z := by
      intro z
      ext j
      rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
      have htj : ∀ i : Fin n, (bTp.repr (z i • bTp i)).ofLp j = if i = j then z j else 0 := by
        intro i
        rw [map_smul, bTp.repr_self, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        have hs : (EuclideanSpace.single i (1 : ℝ)).ofLp j = if j = i then 1 else 0 := by
          simp [EuclideanSpace.single]
        rw [hs]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      simp_rw [htj]; simp
    rw [hrepr a, hrepr c]
  have hM_gauss : ∀ x y : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 → ‖y‖ = 1 → ⟪x, y⟫ = 0 →
      ((x : Fin n → ℝ) ⬝ᵥ (M *ᵥ (x : Fin n → ℝ))) *
        ((y : Fin n → ℝ) ⬝ᵥ (M *ᵥ (y : Fin n → ℝ))) -
        ((x : Fin n → ℝ) ⬝ᵥ (M *ᵥ (y : Fin n → ℝ))) ^ 2 = 1 := by
    intro x y hx1 hy1 hxy
    let u : En := ∑ i : Fin n, x i • (bTp i : En)
    let v : En := ∑ j : Fin n, y j • (bTp j : En)
    have hu1 : ‖u‖ = 1 := by
      have hsq : ‖u‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hinner_b, real_inner_self_eq_norm_sq, hx1]; norm_num
      nlinarith [norm_nonneg u]
    have hv1 : ‖v‖ = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hinner_b, real_inner_self_eq_norm_sq, hy1]; norm_num
      nlinarith [norm_nonneg v]
    have huv : ⟪u, v⟫ = 0 := by rw [hinner_b, hxy]
    have hpu : ⟪p, u⟫ = 0 := by
      simp only [u, inner_sum, inner_smul_right]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : ⟪p, (bTp i : En)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (bTp i).property
      rw [hi, mul_zero]
    have hpv : ⟪p, v⟫ = 0 := by
      simp only [v, inner_sum, inner_smul_right]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj : ⟪p, (bTp j : En)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (bTp j).property
      rw [hj, mul_zero]
    rw [hM_quad x x, hM_quad y y, hM_quad x y]
    have hg := sphere_gauss_eq hf hiso hp hu1 hv1 hpu hpv huv
    change ⟪D2 p u u, D2 p v v⟫ - ‖D2 p u v‖ ^ 2 = 1 at hg
    have hsmul_in : ∀ (a b : ℝ), ⟪a • ν₀, b • ν₀⟫ = a * b := fun a b => by
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hν0_norm]; ring
    have h1 : ⟪D2 p u u, D2 p v v⟫ = ⟪D2 p u u, ν₀⟫ * ⟪D2 p v v, ν₀⟫ := by
      conv_lhs => rw [hD2_colin u u hpu hpu, hD2_colin v v hpv hpv]
      exact hsmul_in _ _
    have h2 : ‖D2 p u v‖ ^ 2 = ⟪D2 p u v, ν₀⟫ ^ 2 := by
      conv_lhs => rw [hD2_colin u v hpu hpv]
      rw [norm_smul, hν0_norm, Real.norm_eq_abs, mul_one, sq_abs]
    rw [h1, h2] at hg
    exact hg
  obtain ⟨ε, hε, hM_eq⟩ := beez_killing_matrix hn M hMs hM_gauss
  let Np : En := ε • ν₀
  have hNp_norm : ‖Np‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, hν0_norm, mul_one]
    rcases hε with rfl | rfl <;> norm_num
  have hD2_Np : ∀ u v : En, ⟪p, u⟫ = 0 → ⟪p, v⟫ = 0 → D2 p u v = ⟪u, v⟫ • Np := by
    intro u v hu hv
    have huTp : u ∈ Tp := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hu
    have hvTp : v ∈ Tp := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hv
    let x := bTp.repr ⟨u, huTp⟩
    let y := bTp.repr ⟨v, hvTp⟩
    have hu_eq : u = ∑ i : Fin n, x i • (bTp i : En) := by
      have h := congrArg Subtype.val (bTp.sum_repr ⟨u, huTp⟩).symm
      simpa [x] using h
    have hv_eq : v = ∑ j : Fin n, y j • (bTp j : En) := by
      have h := congrArg Subtype.val (bTp.sum_repr ⟨v, hvTp⟩).symm
      simpa [y] using h
    have hscal : ⟪D2 p u v, ν₀⟫ = ε * ⟪u, v⟫ := by
      rw [hu_eq, hv_eq, ← hM_quad x y, hM_eq x y, hinner_b x y]
    rw [hD2_colin u v hu hv, hscal, mul_comm, mul_smul]
  -- Trace identity: `laplaceNormal f p = Np`!
  let eb : Fin (n + 1) → En := fun i => EuclideanSpace.single i 1
  have hN_eq_Np : laplaceNormal f p = Np := by
    have hterm : ∀ i : Fin (n + 1),
        D2 p (eb i) (eb i) = (1 - ⟪p, eb i⟫ ^ 2) • Np - (2 * ⟪p, eb i⟫) • fderiv ℝ F p (eb i) := by
      intro i
      let ti : En := eb i - ⟪p, eb i⟫ • p
      have hpti : ⟪p, ti⟫ = 0 := by
        simp only [ti, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hp]; ring
      have hti_sq : ⟪ti, ti⟫ = 1 - ⟪p, eb i⟫ ^ 2 := by
        have heb1 : ‖eb i‖ = 1 := by simp [eb]
        simp only [ti, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          real_inner_self_eq_norm_sq, hp, heb1, real_inner_comm (eb i) p, conj_trivial]; ring
      have h1 := hD2_Np ti ti hpti hpti
      rw [hti_sq] at h1
      have heb_eq : eb i = ti + ⟪p, eb i⟫ • p := by simp [ti]
      have hD2_pp : D2 p p p = 0 := by
        dsimp only [D2]; rw [sphere_D2_rad hf hp p, sphere_dF_rad hf hiso hp0, neg_zero]
      have hD2_exp : D2 p (eb i) (eb i) = D2 p ti ti + (2 * ⟪p, eb i⟫) • D2 p p ti := by
        conv_lhs => rw [heb_eq]
        have hstep1 : D2 p (ti + ⟪p, eb i⟫ • p) (ti + ⟪p, eb i⟫ • p) =
            D2 p ti (ti + ⟪p, eb i⟫ • p) + ⟪p, eb i⟫ • D2 p p (ti + ⟪p, eb i⟫ • p) := by
          have hl : fderiv ℝ (fderiv ℝ F) p (ti + ⟪p, eb i⟫ • p) =
              fderiv ℝ (fderiv ℝ F) p ti + ⟪p, eb i⟫ • fderiv ℝ (fderiv ℝ F) p p := by
            rw [map_add, map_smul]
          dsimp only [D2]; rw [hl]; rfl
        have hstep2 : D2 p ti (ti + ⟪p, eb i⟫ • p) = D2 p ti ti + ⟪p, eb i⟫ • D2 p ti p := by
          dsimp only [D2]; rw [map_add, map_smul]
        have hstep3 : D2 p p (ti + ⟪p, eb i⟫ • p) = D2 p p ti + ⟪p, eb i⟫ • D2 p p p := by
          dsimp only [D2]; rw [map_add, map_smul]
        rw [hstep1, hstep2, hstep3, hD2_symm ti p, hD2_pp, smul_zero, add_zero, two_mul, add_smul, add_assoc]
      have hD2_pti : D2 p p ti = -fderiv ℝ F p (eb i) := by
        dsimp only [D2]; rw [sphere_D2_rad hf hp ti]
        simp only [ti, map_sub, map_smul, sphere_dF_rad hf hiso hp0, smul_zero, sub_zero]
        rfl
      rw [hD2_exp, h1, hD2_pti, smul_neg, ← sub_eq_add_neg]
    have hsum_coef : ∑ i : Fin (n + 1), (1 - ⟪p, eb i⟫ ^ 2) = (n : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
      have hpsq : ∑ i : Fin (n + 1), ⟪p, eb i⟫ ^ 2 = 1 := by
        have h1 : ∀ i : Fin (n + 1), ⟪p, eb i⟫ = p i := fun i => by
          rw [EuclideanSpace.inner_single_right]; simp
        simp_rw [h1]
        have h2 := EuclideanSpace.norm_sq_eq p
        simp only [Real.norm_eq_abs, sq_abs] at h2
        rw [← h2, hp]; norm_num
      rw [hpsq]; push_cast; ring
    have hsum_tan : ∑ i : Fin (n + 1), (2 * ⟪p, eb i⟫) • fderiv ℝ F p (eb i) = 0 := by
      have hlin : ∑ i : Fin (n + 1), (2 * ⟪p, eb i⟫) • fderiv ℝ F p (eb i) =
          (2 : ℝ) • fderiv ℝ F p (∑ i : Fin (n + 1), ⟪p, eb i⟫ • eb i) := by
        rw [map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_smul]
      have hp_exp : ∑ i : Fin (n + 1), ⟪p, eb i⟫ • eb i = p := by
        ext j
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        have hterm_j : ∀ i : Fin (n + 1), (⟪p, eb i⟫ • eb i).ofLp j = if i = j then p j else 0 := by
          intro i
          rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, EuclideanSpace.inner_single_right]
          have hs : (eb i).ofLp j = if j = i then 1 else 0 := by
            simp [eb, EuclideanSpace.single]
          rw [hs]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij, Ne.symm hij]
        simp_rw [hterm_j]
        simp
      rw [hlin, hp_exp, sphere_dF_rad hf hiso hp0, smul_zero]
    unfold laplaceNormal
    change ((n : ℝ)⁻¹) • ∑ i : Fin (n + 1), D2 p (eb i) (eb i) = Np
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, hsum_tan, sub_zero, ← Finset.sum_smul, hsum_coef,
      smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  rw [hN_eq_Np]
  refine ⟨hNp_norm, fun w hw => ?_, hD2_Np⟩
  dsimp only [Np]
  rw [inner_smul_left, hν0_orth w hw, mul_zero]

private lemma sphere_weingarten (hn : 3 ≤ n) {f : En → En} (hf : ContDiff ℝ 3 f)
    (hiso : ∀ p : En, ‖p‖ = 1 → ∀ v : En, ⟪p, v⟫ = 0 → ‖fderiv ℝ f p v‖ = ‖v‖)
    {p : En} (hp : ‖p‖ = 1) {v : En} (hv : ⟪p, v⟫ = 0) :
    fderiv ℝ (fun y => f (projUnit y)) p v + fderiv ℝ (laplaceNormal f) p v = 0 := by
  let F : En → En := fun y => f (projUnit y)
  let N : En → En := laplaceNormal f
  have hp0 : p ≠ 0 := by intro h; rw [h, norm_zero] at hp; norm_num at hp
  have hD2_diff : DifferentiableAt ℝ (fderiv ℝ F) p :=
    ((sphere_F_cd2 hf hp0).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  obtain ⟨hNp1, hNp_orth, hD2_Np⟩ := sphere_laplace_normal_prop hn hf hiso hp
  by_cases hv0 : v = 0
  · simp [hv0]
  · let u : En := (‖v‖⁻¹) • v
    have hu1 : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
    have hpu : ⟪p, u⟫ = 0 := by rw [inner_smul_right, hv, mul_zero]
    let γ : ℝ → En := fun t => Real.cos t • p + Real.sin t • u
    have hγ_norm : ∀ t : ℝ, ‖γ t‖ = 1 := by
      intro t
      have hsq : ‖γ t‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, hp, hu1, Real.norm_eq_abs, Real.norm_eq_abs,
          mul_one, mul_one, inner_smul_left, inner_smul_right, hpu, sq_abs, sq_abs]
        nlinarith [Real.cos_sq_add_sin_sq t]
      nlinarith [norm_nonneg (γ t)]
    have hγ0 : γ 0 = p := by simp [γ]
    have hγ' : HasDerivAt γ u 0 := by
      have h1 := ((Real.hasDerivAt_cos 0).smul_const p).fun_add ((Real.hasDerivAt_sin 0).smul_const u)
      simpa using h1
    have h_N : ⟪fderiv ℝ N p u, N p⟫ = 0 := by
      have hdN0 : HasFDerivAt N (fderiv ℝ N p) (γ 0) := by
        rw [hγ0]; exact ((sphere_laplace_normal_cd1 hf hp0).differentiableAt (by norm_num)).hasFDerivAt
      have hdN : HasDerivAt (fun t => N (γ t)) (fderiv ℝ N p u) 0 := hdN0.comp_hasDerivAt 0 hγ'
      have h1 := hdN.inner ℝ hdN
      have hconst : HasDerivAt (fun t => ⟪N (γ t), N (γ t)⟫) 0 0 := by
        have hfun : (fun t => ⟪N (γ t), N (γ t)⟫) = fun _ => (1 : ℝ) := by
          funext t; rw [real_inner_self_eq_norm_sq, (sphere_laplace_normal_prop hn hf hiso (hγ_norm t)).1]; norm_num
        rw [hfun]; exact hasDerivAt_const 0 1
      have heq := h1.unique hconst
      rw [hγ0] at heq
      linarith [real_inner_comm (N p) (fderiv ℝ N p u)]
    have h_tan : ∀ w : En, ⟪p, w⟫ = 0 → ⟪fderiv ℝ F p u + fderiv ℝ N p u, fderiv ℝ F p w⟫ = 0 := by
      intro w hw
      let W : ℝ → En := fun t => w - ⟪γ t, w⟫ • γ t
      have hW_orth : ∀ t : ℝ, ⟪γ t, W t⟫ = 0 := by
        intro t
        simp only [W, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hγ_norm t]; ring
      have hW0 : W 0 = w := by simp [W, hγ0, hw]
      have hW' : HasDerivAt W (-⟪u, w⟫ • p) 0 := by
        have h1 := (hγ'.inner ℝ (hasDerivAt_const (0 : ℝ) w)).fun_smul hγ'
        have h2 := (hasDerivAt_const (0 : ℝ) w).fun_sub h1
        have hval : (0 : En) - (⟪γ 0, w⟫ • u + (⟪γ 0, (0 : En)⟫ + ⟪u, w⟫) • γ 0) = -⟪u, w⟫ • p := by
          rw [hγ0, hw, inner_zero_right, zero_smul, zero_add, zero_add, zero_sub, neg_smul]
        rwa [hval] at h2
      have hpair : HasDerivAt (fun t => fderiv ℝ F (γ t) (W t))
          (fderiv ℝ (fderiv ℝ F) p u w + fderiv ℝ F p (-⟪u, w⟫ • p)) 0 := by
        have hfd0 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) p) (γ 0) := by
          rw [hγ0]; exact hD2_diff.hasFDerivAt
        have hfd_γ : HasDerivAt (fun t => fderiv ℝ F (γ t)) (fderiv ℝ (fderiv ℝ F) p u) 0 :=
          hfd0.comp_hasDerivAt 0 hγ'
        have h := hfd_γ.clm_apply hW'
        simpa [hγ0, hW0] using h
      have hdN0 : HasFDerivAt N (fderiv ℝ N p) (γ 0) := by
        rw [hγ0]; exact ((sphere_laplace_normal_cd1 hf hp0).differentiableAt (by norm_num)).hasFDerivAt
      have hdN : HasDerivAt (fun t => N (γ t)) (fderiv ℝ N p u) 0 := hdN0.comp_hasDerivAt 0 hγ'
      have hprod := hdN.inner ℝ hpair
      have hzero : HasDerivAt (fun t => ⟪N (γ t), fderiv ℝ F (γ t) (W t)⟫) 0 0 := by
        have hfun : (fun t => ⟪N (γ t), fderiv ℝ F (γ t) (W t)⟫) = fun _ => (0 : ℝ) :=
          funext fun t => (sphere_laplace_normal_prop hn hf hiso (hγ_norm t)).2.1 (W t) (hW_orth t)
        rw [hfun]; exact hasDerivAt_const 0 0
      have heq := hprod.unique hzero
      have hrad0 : fderiv ℝ F p (-⟪u, w⟫ • p) = 0 := by
        rw [map_smul, sphere_dF_rad hf hiso hp0, smul_zero]
      rw [hγ0, hW0, hrad0, add_zero, hD2_Np u w hpu hw,
        inner_smul_right, real_inner_self_eq_norm_sq, hNp1] at heq
      have hFuFw : ⟪fderiv ℝ F p u, fderiv ℝ F p w⟫ = ⟪u, w⟫ := by
        rw [sphere_F_inner hf hiso hp0 u w, hp, hpu, hw]; ring
      rw [inner_add_left, hFuFw]; linarith
    let z : En := fderiv ℝ F p u + fderiv ℝ N p u
    have hz_N : ⟪z, N p⟫ = 0 := by
      rw [inner_add_left, real_inner_comm (N p) (fderiv ℝ F p u), hNp_orth u hpu, zero_add, h_N]
    let Tp : Submodule ℝ En := (Submodule.span ℝ {p})ᗮ
    let Im : Submodule ℝ En := Submodule.map (fderiv ℝ F p).toLinearMap Tp
    have hz_Im : z ∈ Imᗮ := by
      intro y hy; obtain ⟨w, hwTp, rfl⟩ := hy
      have hw : ⟪p, w⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hwTp
      rw [real_inner_comm]; exact h_tan w hw
    have hNp_Im : N p ∈ Imᗮ := by
      intro y hy; obtain ⟨w, hwTp, rfl⟩ := hy
      have hw : ⟪p, w⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hwTp
      rw [real_inner_comm]; exact hNp_orth w hw
    have hdim_Tp : Module.finrank ℝ Tp = n := by
      have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {p})
      rw [finrank_span_singleton hp0, finrank_euclideanSpace_fin] at hadd
      change 1 + Module.finrank ℝ Tp = n + 1 at hadd; omega
    have hdim_Im : Module.finrank ℝ Im = n := by
      have hker : LinearMap.ker ((fderiv ℝ F p).toLinearMap.domRestrict Tp) = ⊥ := by
        ext ⟨x, hx⟩
        simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mem_bot, Submodule.mk_eq_zero]
        refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
        have hpx : ⟪p, x⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx
        change fderiv ℝ (fun y => f (projUnit y)) p x = 0 at h
        have h0 := sphere_F_inner hf hiso hp0 x x; rw [h, inner_zero_left, hp, hpx] at h0
        have hxx : ⟪x, x⟫ = 0 := by
          have h1 : (1 / (1 : ℝ) ^ 2) * (⟪x, x⟫ - 0 * 0 / (1 : ℝ) ^ 2) = ⟪x, x⟫ := by ring
          linarith
        exact inner_self_eq_zero.mp hxx
      have hrange : LinearMap.range ((fderiv ℝ F p).toLinearMap.domRestrict Tp) = Im := by ext y; simp [Im]
      have hrank := LinearMap.finrank_range_add_finrank_ker ((fderiv ℝ F p).toLinearMap.domRestrict Tp)
      rw [hrange, hker, finrank_bot, add_zero, hdim_Tp] at hrank; exact hrank
    have hdim_orth : Module.finrank ℝ Imᗮ = 1 := by
      have hadd := Submodule.finrank_add_finrank_orthogonal Im
      rw [hdim_Im, finrank_euclideanSpace_fin] at hadd; omega
    have hspan : Submodule.span ℝ {⟨N p, hNp_Im⟩} = (⊤ : Submodule ℝ Imᗮ) := by
      apply Submodule.eq_top_of_finrank_eq
      have hne : (⟨N p, hNp_Im⟩ : Imᗮ) ≠ 0 := by
        intro h; have hval0 : laplaceNormal f p = 0 := by simpa [Submodule.coe_zero, N] using congrArg Subtype.val h
        rw [hval0, norm_zero] at hNp1; norm_num at hNp1
      rw [finrank_span_singleton hne, hdim_orth]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (show (⟨z, hz_Im⟩ : Imᗮ) ∈ _ by rw [hspan]; trivial)
    have hz_eq : c • N p = z := congrArg Subtype.val hc
    have hc0 : c = 0 := by
      have := congrArg (fun x => ⟪x, N p⟫) hz_eq
      rw [inner_smul_left, real_inner_self_eq_norm_sq, hNp1, hz_N] at this
      simpa using this
    have hz0 : z = 0 := by rw [← hz_eq, hc0, zero_smul]
    have hv_eq : v = ‖v‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv0)]
    have hFvu : fderiv ℝ F p v = ‖v‖ • fderiv ℝ F p u := by conv_lhs => rw [hv_eq]; exact map_smul _ _ _
    have hNvu : fderiv ℝ N p v = ‖v‖ • fderiv ℝ N p u := by conv_lhs => rw [hv_eq]; exact map_smul _ _ _
    change fderiv ℝ F p v + fderiv ℝ N p v = 0
    rw [hFvu, hNvu, ← smul_add]
    change ‖v‖ • z = 0
    rw [hz0, smul_zero]

/-- **Intrinsic Codimension-1 Sphere Rigidity & Automatic Analyticity (`S^n → ℝ^{n+1}`, `n ≥ 3`):**
For EVERY `n ≥ 3` and EVERY `C³` map `f : ℝ^{n+1} → ℝ^{n+1}` whose restriction to the unit
sphere `S^n = {p | ‖p‖ = 1}` is an intrinsic isometric immersion (`∀ p ∈ S^n, ∀ v ⊥ p,
‖fderiv ℝ f p v‖ = ‖v‖`):
1. `f` is the restriction of a **global Euclidean rigid motion** `f p = A p + c₀` (`A ∈ O(n+1)`),
2. `f ∘ c` is **automatically real-analytic at `0`** along EVERY real-analytic arc `c : ℝ → S^n`! -/
theorem sphere_codim1_rigidity_and_analyticity (hn : 3 ≤ n) {f : En → En}
    (hf : ContDiff ℝ 3 f)
    (hiso : ∀ p : En, ‖p‖ = 1 → ∀ v : En, ⟪p, v⟫ = 0 → ‖fderiv ℝ f p v‖ = ‖v‖) :
    (∃ (A : En ≃ₗᵢ[ℝ] En) (c₀ : En), ∀ p : En, ‖p‖ = 1 → f p = A p + c₀) ∧
    (∀ c : ℝ → En, AnalyticAt ℝ c 0 → (∀ᶠ t in 𝓝 (0 : ℝ), ‖c t‖ = 1) →
      AnalyticAt ℝ (f ∘ c) 0) := by
  let U : Set En := {(0 : En)}ᶜ
  have hU_open : IsOpen U := isOpen_compl_singleton
  let F : En → En := fun x => f (projUnit x)
  let N : En → En := laplaceNormal f
  let p0 : En := EuclideanSpace.single (0 : Fin (n + 1)) 1
  have hp0_norm : ‖p0‖ = 1 := by simp [p0]
  let c₀ : En := F p0 + N p0
  -- Integrate `d(F + N) = 0` along great circles: `F p + N p = c₀` is CONSTANT on `S^n`!
  have hconst_circle : ∀ (a b : En), ‖a‖ = 1 → ‖b‖ = 1 → ⟪a, b⟫ = 0 →
      ∀ t : ℝ, F (Real.cos t • a + Real.sin t • b) + N (Real.cos t • a + Real.sin t • b) = F a + N a := by
    intro a b ha hb hab t
    let γ : ℝ → En := fun s => Real.cos s • a + Real.sin s • b
    let H : ℝ → En := fun s => F (γ s) + N (γ s)
    have hγ_norm : ∀ s : ℝ, ‖γ s‖ = 1 := by
      intro s
      have hsq : ‖γ s‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, ha, hb, Real.norm_eq_abs, Real.norm_eq_abs,
          mul_one, mul_one, inner_smul_left, inner_smul_right, hab, sq_abs, sq_abs]
        nlinarith [Real.cos_sq_add_sin_sq s]
      nlinarith [norm_nonneg (γ s)]
    have hH_deriv : ∀ s : ℝ, HasDerivAt H 0 s := by
      intro s
      have hγs0 : γ s ≠ 0 := by intro h; have := hγ_norm s; rw [h, norm_zero] at this; norm_num at this
      have hγ' : HasDerivAt γ ((-Real.sin s) • a + Real.cos s • b) s :=
        ((Real.hasDerivAt_cos s).smul_const a).fun_add ((Real.hasDerivAt_sin s).smul_const b)
      have horth : ⟪γ s, (-Real.sin s) • a + Real.cos s • b⟫ = 0 := by
        simp only [γ, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          real_inner_self_eq_norm_sq, ha, hb, hab, real_inner_comm a b, conj_trivial]; ring
      have h1 := ((sphere_F_cd hf hγs0).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s hγ'
      have h2 := ((sphere_laplace_normal_cd1 hf hγs0).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s hγ'
      have hsum := h1.fun_add h2
      rwa [sphere_weingarten hn hf hiso (hγ_norm s) horth] at hsum
    have hconst := is_const_of_deriv_eq_zero (fun s => (hH_deriv s).differentiableAt)
      (fun s => (hH_deriv s).deriv) t 0
    simpa [H, γ] using hconst
  have hFN_const : ∀ p : En, ‖p‖ = 1 → F p + N p = c₀ := by
    intro p hp
    by_cases hcol : p = p0 ∨ p = -p0
    · rcases hcol with rfl | rfl
      · rfl
      · let e1 : En := EuclideanSpace.single ⟨1, by omega⟩ 1
        have he1 : ‖e1‖ = 1 := by simp [e1]
        have h01 : ⟪p0, e1⟫ = 0 := by
          rw [EuclideanSpace.inner_single_right]; simp [p0, EuclideanSpace.single]
        have hpi := hconst_circle p0 e1 hp0_norm he1 h01 Real.pi
        simpa [Real.cos_pi, Real.sin_pi, c₀] using hpi
    · push Not at hcol
      let w : En := p - ⟪p0, p⟫ • p0
      have hw0 : w ≠ 0 := by
        intro hw
        have hp_eq : p = ⟪p0, p⟫ • p0 := sub_eq_zero.mp hw
        have hsq : ⟪p0, p⟫ ^ 2 = 1 := by
          have := congrArg (fun x => ‖x‖ ^ 2) hp_eq
          rw [hp, norm_smul, hp0_norm, Real.norm_eq_abs, mul_one, sq_abs] at this
          linarith
        rcases sq_eq_one_iff.mp hsq with h1 | hm1
        · exact hcol.1 (by simpa [h1] using hp_eq)
        · exact hcol.2 (by simpa [hm1] using hp_eq)
      let b : En := (‖w‖⁻¹) • w
      have hb1 : ‖b‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
      have h0b : ⟪p0, b⟫ = 0 := by
        simp only [b, w, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, hp0_norm]; ring
      let α : ℝ := Real.arccos ⟪p0, p⟫
      have hcs : |⟪p0, p⟫| ≤ 1 := by
        have := abs_real_inner_le_norm p0 p
        rwa [hp0_norm, hp, mul_one] at this
      have hcos_α : Real.cos α = ⟪p0, p⟫ := Real.cos_arccos (abs_le.mp hcs).1 (abs_le.mp hcs).2
      have hsin_α : Real.sin α = ‖w‖ := by
        rw [Real.sin_arccos]
        have hw_sq : ‖w‖ ^ 2 = 1 - ⟪p0, p⟫ ^ 2 := by
          simp only [w, norm_sub_sq_real, hp, norm_smul, hp0_norm, Real.norm_eq_abs, mul_one,
            inner_smul_right, real_inner_comm p0 p, sq_abs]; ring
        rw [← hw_sq, Real.sqrt_sq (norm_nonneg w)]
      have hp_rep : Real.cos α • p0 + Real.sin α • b = p := by
        rw [hcos_α, hsin_α]
        simp only [b, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw0), one_smul, w]
        abel
      have hc := hconst_circle p0 b hp0_norm hb1 h0b α
      rwa [hp_rep] at hc
  -- Radial Euclidean extension `G(x) := ‖x‖ • (F x - c₀)` is a `C²` Euclidean isometry on `U = {x ≠ 0}`!
  let G : En → En := fun x => ‖x‖ • (F x - c₀)
  have hG_cd2 : ContDiffOn ℝ 2 G U := fun x hx =>
    (((contDiffAt_norm ℝ hx).of_le (n := 2) (by norm_num)).smul
      ((sphere_F_cd2 hf hx).sub contDiffAt_const)).contDiffWithinAt
  have hG_iso : ∀ x ∈ U, ∀ w : En, ‖fderiv ℝ G x w‖ = ‖w‖ := by
    intro x hx w
    have hxn_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let p : En := projUnit x
    have hp1 : ‖p‖ = 1 := norm_projUnit hx
    have hFp_sub : F x - c₀ = -N p := by
      have hFx : F x = F p := by
        simp only [F, p, projUnit, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (ne_of_gt hxn_pos), inv_one, one_smul]
      rw [hFx]
      have := hFN_const p hp1
      exact eq_neg_of_add_eq_zero_left (by rw [sub_add_eq_add_sub, this, sub_self])
    have hdG : fderiv ℝ G x w = (⟪x, w⟫ / ‖x‖) • (-N p) + ‖x‖ • fderiv ℝ F x w := by
      have hG_line := hasDerivAt_line (w := w) ((hG_cd2.contDiffAt (hU_open.mem_nhds hx)).differentiableAt (by norm_num))
      have hline : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const w)
      have h0x : x + (0 : ℝ) • w = x := by simp
      have hn : HasDerivAt (fun t : ℝ => ‖x + t • w‖) (⟪x, w⟫ / ‖x‖) 0 := by
        have hnsq : HasDerivAt (fun t : ℝ => ‖x + t • w‖ ^ 2) (2 * ⟪x, w⟫) 0 := by
          have h1 := hline.inner ℝ hline
          have hfun : (fun t : ℝ => ‖x + t • w‖ ^ 2) = fun t => ⟪x + t • w, x + t • w⟫ :=
            funext fun t => (real_inner_self_eq_norm_sq _).symm
          rw [hfun]; simpa [real_inner_comm, two_mul] using h1
        have hsqrt0 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖x‖ ^ 2))) (‖x + (0 : ℝ) • w‖ ^ 2) := by
          rw [h0x]; exact Real.hasDerivAt_sqrt (ne_of_gt (sq_pos_of_pos hxn_pos))
        have hsqrt := hsqrt0.comp (0 : ℝ) hnsq
        have hfun : (Real.sqrt ∘ fun t : ℝ => ‖x + t • w‖ ^ 2) = fun t => ‖x + t • w‖ :=
          funext fun t => Real.sqrt_sq (norm_nonneg _)
        rw [hfun] at hsqrt
        have hval : 1 / (2 * Real.sqrt (‖x‖ ^ 2)) * (2 * ⟪x, w⟫) = ⟪x, w⟫ / ‖x‖ := by
          rw [Real.sqrt_sq (norm_nonneg x)]; field_simp [ne_of_gt hxn_pos]
        rwa [hval] at hsqrt
      have hFc : HasDerivAt (fun t : ℝ => F (x + t • w) - c₀) (fderiv ℝ F x w) 0 :=
        (hasDerivAt_line (w := w) ((sphere_F_cd hf hx).differentiableAt (by norm_num))).sub_const c₀
      have hprod := hn.fun_smul hFc
      have hval : ‖x + (0 : ℝ) • w‖ • fderiv ℝ F x w + (⟪x, w⟫ / ‖x‖) • (F (x + (0 : ℝ) • w) - c₀) =
          (⟪x, w⟫ / ‖x‖) • (-N p) + ‖x‖ • fderiv ℝ F x w := by
        rw [h0x, hFp_sub]
        exact add_comm _ _
      rw [hval] at hprod
      exact hG_line.unique hprod
    have horth_NF : ⟪N p, fderiv ℝ F x w⟫ = 0 := by
      have hp0' : p ≠ 0 := by intro h; rw [h, norm_zero] at hp1; norm_num at hp1
      have hscale : fderiv ℝ F x w = ‖x‖⁻¹ • fderiv ℝ F p w := by
        have hx_eq : x = ‖x‖ • p := by
          simp [p, projUnit, smul_smul, mul_inv_cancel₀ (ne_of_gt hxn_pos)]
        conv_lhs => rw [hx_eq]
        exact sphere_dF_scale hf hp0' hxn_pos w
      rw [hscale, inner_smul_right]
      let wt : En := w - ⟪p, w⟫ • p
      have hwt : ⟪p, wt⟫ = 0 := by
        simp only [wt, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hp1]; ring
      have hrad : fderiv ℝ F p p = 0 := sphere_dF_rad hf hiso hp0'
      have hFw : fderiv ℝ F p w = fderiv ℝ F p wt := by
        simp only [wt, map_sub, map_smul, hrad, smul_zero, sub_zero]
      rw [hFw, (sphere_laplace_normal_prop hn hf hiso hp1).2.1 wt hwt, mul_zero]
    have hsq : ‖fderiv ℝ G x w‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [hdG, norm_add_sq_real, norm_smul, norm_smul, norm_neg,
        (sphere_laplace_normal_prop hn hf hiso hp1).1, mul_one,
        inner_smul_left, inner_smul_right, inner_neg_left, horth_NF, neg_zero, mul_zero, mul_zero,
        Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg x), sq_abs, mul_pow,
        ← real_inner_self_eq_norm_sq (fderiv ℝ F x w), sphere_F_inner hf hiso hx w w,
        real_inner_self_eq_norm_sq w]
      have hxn : ‖x‖ ≠ 0 := ne_of_gt hxn_pos
      field_simp [hxn]; ring
    nlinarith [norm_nonneg (fderiv ℝ G x w), norm_nonneg w]
  obtain ⟨A, b, hG_aff, _⟩ := euclidean_isometry_is_affine hU_open
    (isPreconnected_compl_zero (by omega))
    ⟨p0, by intro h; rw [h, norm_zero] at hp0_norm; norm_num at hp0_norm⟩
    hG_cd2 hG_iso
  have hb0 : b = 0 := by
    have hp0_ne : p0 ≠ 0 := by intro h; rw [h, norm_zero] at hp0_norm; norm_num at hp0_norm
    have h2p0_ne : (2 : ℝ) • p0 ≠ 0 := smul_ne_zero (by norm_num) hp0_ne
    have h1 := hG_aff p0 hp0_ne
    have h2 := hG_aff ((2 : ℝ) • p0) h2p0_ne
    have hG2 : G ((2 : ℝ) • p0) = (2 : ℝ) • G p0 := by
      dsimp only [G, F, projUnit]
      rw [norm_smul, Real.norm_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num), mul_inv, smul_smul,
        smul_smul]
      have h12 : (2 : ℝ)⁻¹ * ‖p0‖⁻¹ * 2 = ‖p0‖⁻¹ := by ring
      rw [h12, ← smul_smul]
    rw [hG2, h1, smul_add, map_smul] at h2
    have hsub := sub_eq_zero.mpr h2
    have hsimp : (2 : ℝ) • A p0 + (2 : ℝ) • b - ((2 : ℝ) • A p0 + b) = b := by
      have h2b : (2 : ℝ) • b = b + b := by rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]
      rw [h2b]; abel
    rwa [hsimp] at hsub
  have hrig : ∀ p : En, ‖p‖ = 1 → f p = A p + c₀ := by
    intro p hp
    have hp_ne : p ≠ 0 := by intro h; rw [h, norm_zero] at hp; norm_num at hp
    have h1 := hG_aff p hp_ne
    rw [hb0, add_zero] at h1
    have hGp : G p = f p - c₀ := by simp [G, F, projUnit, hp]
    rw [hGp] at h1
    exact sub_eq_iff_eq_add.mp h1
  refine ⟨⟨A, c₀, hrig⟩, fun c hc hon => ?_⟩
  have haff_an : AnalyticAt ℝ (fun t : ℝ => A (c t) + c₀) 0 :=
    (A.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt (c 0) |>.comp hc).add analyticAt_const
  have hev : (fun t : ℝ => A (c t) + c₀) =ᶠ[𝓝 (0 : ℝ)] (f ∘ c) := by
    filter_upwards [hon] with t ht
    exact (hrig (c t) ht).symm
  exact haff_an.congr hev

end SphereCodimOne

/-! ## Section 3: 1D Unit-Speed Plane Curves with Real-Analytic Curvature -/

section AnalyticCurvature

/-- **1D Automatic Analyticity from Analytic Curvature:**
Let `(f, g) : ℝ → ℝ²` be a smooth unit-speed plane curve (`(f')² + (g')² = 1`).
If its signed curvature `κ(t) = f'(t) g''(t) - g'(t) f''(t)` is real-analytic at `0`,
then BOTH `f` and `g` are automatically real-analytic at `0`! -/
theorem curve_analytic_of_analytic_curvature {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hunit : ∀ t : ℝ, deriv f t ^ 2 + deriv g t ^ 2 = 1)
    (hκ : AnalyticAt ℝ (fun t => deriv f t * deriv (deriv g) t - deriv g t * deriv (deriv f) t) 0) :
    AnalyticAt ℝ f 0 ∧ AnalyticAt ℝ g 0 := by
  let κ : ℝ → ℝ := fun t => deriv f t * deriv (deriv g) t - deriv g t * deriv (deriv f) t
  have hκ_cd : ContDiff ℝ ∞ κ := by
    have hf1 := (contDiff_infty_iff_deriv.mp hf).2
    have hg1 := (contDiff_infty_iff_deriv.mp hg).2
    have hf2 := (contDiff_infty_iff_deriv.mp hf1).2
    have hg2 := (contDiff_infty_iff_deriv.mp hg1).2
    exact (hf1.mul hg2).sub (hg1.mul hf2)
  let θ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, κ s
  have hθ_deriv : ∀ t, HasDerivAt θ (κ t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hκ_cd.continuous.intervalIntegrable 0 t)
      (hκ_cd.continuous.stronglyMeasurableAtFilter _ _) hκ_cd.continuous.continuousAt
  let u : ℝ → ℝ := fun t => deriv f t * Real.cos (θ t) + deriv g t * Real.sin (θ t)
  let v : ℝ → ℝ := fun t => -deriv f t * Real.sin (θ t) + deriv g t * Real.cos (θ t)
  have hf1_d : ∀ t, HasDerivAt (deriv f) (deriv (deriv f) t) t := fun t =>
    ((contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp) t).hasDerivAt
  have hg1_d : ∀ t, HasDerivAt (deriv g) (deriv (deriv g) t) t := fun t =>
    ((contDiff_infty_iff_deriv.mp hg).2.differentiable (by simp) t).hasDerivAt
  have horth : ∀ t, deriv f t * deriv (deriv f) t + deriv g t * deriv (deriv g) t = 0 := by
    intro t
    have h1 := ((hf1_d t).pow 2).fun_add ((hg1_d t).pow 2)
    have h0 : HasDerivAt (fun s => deriv f s ^ 2 + deriv g s ^ 2) 0 t := by
      have hfun : (fun s => deriv f s ^ 2 + deriv g s ^ 2) = fun _ => (1 : ℝ) := funext hunit
      rw [hfun]; exact hasDerivAt_const t 1
    have heq := h1.unique h0
    norm_num at heq; linarith
  have hu_deriv : ∀ t, HasDerivAt u 0 t := by
    intro t
    have hcos : HasDerivAt (fun s => Real.cos (θ s)) (-Real.sin (θ t) * κ t) t :=
      (Real.hasDerivAt_cos (θ t)).comp t (hθ_deriv t)
    have hsin : HasDerivAt (fun s => Real.sin (θ s)) (Real.cos (θ t) * κ t) t :=
      (Real.hasDerivAt_sin (θ t)).comp t (hθ_deriv t)
    have h := ((hf1_d t).fun_mul hcos).fun_add ((hg1_d t).fun_mul hsin)
    have hval : (deriv (deriv f) t * Real.cos (θ t) + deriv f t * (-Real.sin (θ t) * κ t)) +
        (deriv (deriv g) t * Real.sin (θ t) + deriv g t * (Real.cos (θ t) * κ t)) = 0 := by
      have h1 := hunit t
      have h2 := horth t
      have hfg1 : deriv (deriv f) t = -deriv g t * κ t := by
        dsimp only [κ]
        have hcalc : deriv (deriv f) t * (deriv f t ^ 2 + deriv g t ^ 2) =
            deriv f t * (deriv f t * deriv (deriv f) t + deriv g t * deriv (deriv g) t) -
            deriv g t * (deriv f t * deriv (deriv g) t - deriv g t * deriv (deriv f) t) := by ring
        rw [h1, h2] at hcalc; linarith
      have hfg2 : deriv (deriv g) t = deriv f t * κ t := by
        dsimp only [κ]
        have hcalc : deriv (deriv g) t * (deriv f t ^ 2 + deriv g t ^ 2) =
            deriv g t * (deriv f t * deriv (deriv f) t + deriv g t * deriv (deriv g) t) +
            deriv f t * (deriv f t * deriv (deriv g) t - deriv g t * deriv (deriv f) t) := by ring
        rw [h1, h2] at hcalc; linarith
      rw [hfg1, hfg2]; ring
    rwa [hval] at h
  have hv_deriv : ∀ t, HasDerivAt v 0 t := by
    intro t
    have hcos : HasDerivAt (fun s => Real.cos (θ s)) (-Real.sin (θ t) * κ t) t :=
      (Real.hasDerivAt_cos (θ t)).comp t (hθ_deriv t)
    have hsin : HasDerivAt (fun s => Real.sin (θ s)) (Real.cos (θ t) * κ t) t :=
      (Real.hasDerivAt_sin (θ t)).comp t (hθ_deriv t)
    have h := (((hf1_d t).fun_neg).fun_mul hsin).fun_add ((hg1_d t).fun_mul hcos)
    have hval : (-deriv (deriv f) t * Real.sin (θ t) + -deriv f t * (Real.cos (θ t) * κ t)) +
        (deriv (deriv g) t * Real.cos (θ t) + deriv g t * (-Real.sin (θ t) * κ t)) = 0 := by
      have h1 := hunit t
      have h2 := horth t
      have hfg1 : deriv (deriv f) t = -deriv g t * κ t := by
        dsimp only [κ]
        have hcalc : deriv (deriv f) t * (deriv f t ^ 2 + deriv g t ^ 2) =
            deriv f t * (deriv f t * deriv (deriv f) t + deriv g t * deriv (deriv g) t) -
            deriv g t * (deriv f t * deriv (deriv g) t - deriv g t * deriv (deriv f) t) := by ring
        rw [h1, h2] at hcalc; linarith
      have hfg2 : deriv (deriv g) t = deriv f t * κ t := by
        dsimp only [κ]
        have hcalc : deriv (deriv g) t * (deriv f t ^ 2 + deriv g t ^ 2) =
            deriv g t * (deriv f t * deriv (deriv f) t + deriv g t * deriv (deriv g) t) +
            deriv f t * (deriv f t * deriv (deriv g) t - deriv g t * deriv (deriv f) t) := by ring
        rw [h1, h2] at hcalc; linarith
      rw [hfg1, hfg2]; ring
    rwa [hval] at h
  have hu_const : ∀ t, u t = u 0 := fun t =>
    is_const_of_deriv_eq_zero (fun s => (hu_deriv s).differentiableAt) (fun s => (hu_deriv s).deriv) t 0
  have hv_const : ∀ t, v t = v 0 := fun t =>
    is_const_of_deriv_eq_zero (fun s => (hv_deriv s).differentiableAt) (fun s => (hv_deriv s).deriv) t 0
  have hf'_eq : deriv f = fun t => u 0 * Real.cos (θ t) - v 0 * Real.sin (θ t) := by
    funext t
    have h1 : deriv f t * Real.cos (θ t) + deriv g t * Real.sin (θ t) = u 0 := hu_const t
    have h2 : -deriv f t * Real.sin (θ t) + deriv g t * Real.cos (θ t) = v 0 := hv_const t
    have htrig := Real.cos_sq_add_sin_sq (θ t)
    calc deriv f t = deriv f t * (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) := by rw [htrig, mul_one]
      _ = (deriv f t * Real.cos (θ t) + deriv g t * Real.sin (θ t)) * Real.cos (θ t) -
          (-deriv f t * Real.sin (θ t) + deriv g t * Real.cos (θ t)) * Real.sin (θ t) := by ring
      _ = u 0 * Real.cos (θ t) - v 0 * Real.sin (θ t) := by rw [h1, h2]
  have hg'_eq : deriv g = fun t => u 0 * Real.sin (θ t) + v 0 * Real.cos (θ t) := by
    funext t
    have h1 : deriv f t * Real.cos (θ t) + deriv g t * Real.sin (θ t) = u 0 := hu_const t
    have h2 : -deriv f t * Real.sin (θ t) + deriv g t * Real.cos (θ t) = v 0 := hv_const t
    have htrig := Real.cos_sq_add_sin_sq (θ t)
    calc deriv g t = deriv g t * (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) := by rw [htrig, mul_one]
      _ = (deriv f t * Real.cos (θ t) + deriv g t * Real.sin (θ t)) * Real.sin (θ t) +
          (-deriv f t * Real.sin (θ t) + deriv g t * Real.cos (θ t)) * Real.cos (θ t) := by ring
      _ = u 0 * Real.sin (θ t) + v 0 * Real.cos (θ t) := by rw [h1, h2]
  have han_antideriv : ∀ {h H : ℝ → ℝ}, AnalyticAt ℝ h 0 →
      (∀ t, HasDerivAt H (h t) t) → AnalyticAt ℝ H 0 := by
    intro h H hh hH
    obtain ⟨p, r, hp⟩ := hh
    let antiP : FormalMultilinearSeries ℝ ℝ ℝ :=
      FormalMultilinearSeries.ofScalars ℝ (fun k => p.coeff (k - 1) / k)
    have hrad_anti : p.radius ≤ antiP.radius := by
      rw [← FormalMultilinearSeries.radius_shift antiP]
      apply FormalMultilinearSeries.radius_le_of_le
      intro k
      simp only [FormalMultilinearSeries.shift, ContinuousMultilinearMap.curryRight_norm, antiP,
        FormalMultilinearSeries.coeff_ofScalars, norm_div,
        FormalMultilinearSeries.norm_apply_eq_norm_coef]
      exact div_le_self (norm_nonneg _)
        (by simp [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ k + 1 by positivity)])
    have hanti_coeff : ∀ k : ℕ, (k + 1) • antiP.coeff (k + 1) = p.coeff k := by
      intro k
      simp only [antiP, FormalMultilinearSeries.coeff_ofScalars, Nat.add_sub_cancel, nsmul_eq_mul]
      exact mul_div_cancel₀ _ (by positivity)
    let F : ℝ → ℝ := fun y => antiP.sum y + (H 0 - antiP.sum 0)
    have hrad := hp.r_le.trans hrad_anti
    have hder : ∀ y ∈ Metric.eball (0 : ℝ) r, HasDerivAt F (h y) y := by
      intro y hy
      have hh_rad : ‖y‖ₑ < antiP.radius := by
        have h1 := Metric.mem_eball.mp hy
        rw [edist_zero_right] at h1
        exact lt_of_lt_of_le h1 hrad
      have ha := antiP.hasDerivAt_sum hh_rad
      simp only [hanti_coeff] at ha
      have hs := (hp.hasSum_sub hy).tsum_eq
      simp only [sub_zero, FormalMultilinearSeries.apply_eq_pow_smul_coeff] at hs
      rw [hs] at ha
      simpa [F] using ha.add_const (H 0 - antiP.sum 0)
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (Metric.eball_mem_nhds (0 : ℝ) hp.r_pos)
    have he := Metric.isOpen_ball.eqOn_of_deriv_eq (convex_ball (0 : ℝ) ε).isPreconnected
      (f := F) (g := H) (fun y hy => (hder y (hsub hy)).differentiableAt.differentiableWithinAt)
      (fun y _ => (hH y).differentiableAt.differentiableWithinAt)
      (fun y hy => (hder y (hsub hy)).deriv.trans (hH y).deriv.symm)
      (Metric.mem_ball_self hε) (by simp [F])
    have ha : AnalyticAt ℝ antiP.sum 0 :=
      (antiP.hasFPowerSeriesOnBall (hp.r_pos.trans_le hrad)).analyticAt
    have hf_an : AnalyticAt ℝ F 0 := ha.add analyticAt_const
    exact hf_an.congr (he.eventuallyEq_of_mem (Metric.ball_mem_nhds 0 hε))
  have hθ_an : AnalyticAt ℝ θ 0 := han_antideriv hκ hθ_deriv
  have hf'_an : AnalyticAt ℝ (deriv f) 0 := by
    rw [hf'_eq]
    exact (analyticAt_const.mul (Real.analyticAt_cos.comp hθ_an)).sub
      (analyticAt_const.mul (Real.analyticAt_sin.comp hθ_an))
  have hg'_an : AnalyticAt ℝ (deriv g) 0 := by
    rw [hg'_eq]
    exact (analyticAt_const.mul (Real.analyticAt_sin.comp hθ_an)).add
      (analyticAt_const.mul (Real.analyticAt_cos.comp hθ_an))
  exact ⟨han_antideriv hf'_an (fun t => (hf.differentiable (by simp) t).hasDerivAt),
    han_antideriv hg'_an (fun t => (hg.differentiable (by simp) t).hasDerivAt)⟩

end AnalyticCurvature

end Wave3.Analyticity
