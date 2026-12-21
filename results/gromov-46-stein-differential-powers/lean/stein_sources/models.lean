module
public import stein_sources.proof
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
@[expose] public section
noncomputable section

/-!
# Unconditional Stein Models for Gromov Question 46

In `stein_sources/proof.lean`, `gromov46` reduces inducing any holomorphic symmetric
`p`-form (`p ≥ 2`) on a complex manifold `M` to the neighborhood-retract hypothesis
`Retract I M` (classically supplied for all finite-dimensional Stein manifolds by the
Docquier–Grauert theorem).

This file discharges `Retract I M` **unconditionally** — without invoking Docquier–Grauert
or any external axiom — for broad geometric classes of Stein manifolds:

1. **General functoriality**: transitivity of holomorphic neighborhood retracts
   (`retract_trans`), arbitrary nonempty open subsets of retracts (`retract_open_subset`),
   and arbitrary finite products (`retract_prod`).
2. **All open domains in `ℂ^n`** (`induced_openDomain`, including polydisks, domains of
   holomorphy, punctured spaces `(ℂ^*)^n`, and hyperplane complements).
3. **Every smooth homogeneous complex affine hypersurface / Milnor fiber**
   `LevelSet P = {z ∈ ℂ^{n+1} | P(z) = 1}` for ANY holomorphic `d`-homogeneous function
   `P : ℂ^{n+1} → ℂ` (`d ≥ 1`, `P(c • z) = c^d P(z)`):
   - Euler's homogeneous function theorem guarantees automatic smoothness at every point;
   - the holomorphic inverse function theorem produces an explicit complex-analytic
     `n`-manifold atlas (`homogChartedSpace`, `homogIsManifold`);
   - the global holomorphic tubular retraction `r(w) = exp(-(1/d) log P(w)) • w` on
     `{w | Re(P(w)) > 0}` establishes `Retract` and `Induced` unconditionally
     (`retract_homogLevelSet`, `induced_homogLevelSet`).
4. **Concrete Stein classics as immediate corollaries**:
   - Every smooth affine Fermat Stein hypersurface `∑_{i=0}^n z_i^d = 1` (`d ≥ 1`),
     including the complex `n`-sphere `S^n_ℂ` at `d = 2` (`induced_fermatHypersurface`,
     `induced_complexSphere`).
   - Every complex special linear group `SL(m, ℂ)` (`m ≥ 1`) (`induced_SL`).
-/

namespace Wave3.Stein
open scoped ContDiff Manifold Topology
open TopologicalSpace Set

/-! ### 1. Functoriality: transitivity, open subsets, domains, and products -/

section Functorial

variable {E₁ H₁ M₁ E₂ H₂ M₂ : Type}
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℂ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℂ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]

/-- Transitivity of holomorphic neighborhood retracts: any holomorphic neighborhood
retract of a `Retract` manifold is itself a `Retract` manifold. -/
theorem retract_trans (hM₂ : Retract I₂ M₂)
    (e₁ : M₁ → M₂) (r₁ : M₂ → M₁)
    (he₁ : ContMDiff I₁ I₂ ω e₁) (hr₁ : ∀ x, ContMDiffAt I₂ I₁ ω r₁ (e₁ x))
    (hre₁ : r₁ ∘ e₁ = id) : Retract I₁ M₁ := by
  obtain ⟨n, e₂, r₂, he₂, hr₂, hre₂⟩ := hM₂
  refine ⟨n, e₂ ∘ e₁, r₁ ∘ r₂, he₂.comp he₁, fun x => ?_, ?_⟩
  · have hr₂x : ContMDiffAt 𝓘(ℂ, Space n) I₂ ω r₂ (e₂ (e₁ x)) := hr₂ (e₁ x)
    have hval : r₂ (e₂ (e₁ x)) = e₁ x := congrFun hre₂ (e₁ x)
    have hr₁x : ContMDiffAt I₂ I₁ ω r₁ (r₂ (e₂ (e₁ x))) := by rw [hval]; exact hr₁ x
    exact hr₁x.comp (e₂ (e₁ x)) hr₂x
  · ext x
    have h2 : r₂ (e₂ (e₁ x)) = e₁ x := congrFun hre₂ (e₁ x)
    change r₁ (r₂ (e₂ (e₁ x))) = x
    rw [h2]
    exact congrFun hre₁ x

/-- Every nonempty open subset of a holomorphic neighborhood retract is a holomorphic
neighborhood retract. -/
theorem retract_open_subset (hM : Retract I₁ M₁) (U : Opens M₁) (hne : Nonempty U) :
    Retract I₁ U := by
  obtain ⟨u₀⟩ := hne
  obtain ⟨n, e, r, he, hr, hre⟩ := hM
  classical
  let eU : U → Space n := fun x => e x.1
  let rU : Space n → U := fun z => if h : r z ∈ U then ⟨r z, h⟩ else u₀
  have heU : ContMDiff I₁ 𝓘(ℂ, Space n) ω eU := he.comp contMDiff_subtypeVal
  have hreU : rU ∘ eU = id := by
    ext x
    have hx : r (e x.1) = x.1 := congrFun hre x.1
    simp only [Function.comp_apply, id_eq, rU, eU, hx, x.2, dite_true]
  refine ⟨n, eU, rU, heU, fun x => ?_, hreU⟩
  have hx : r (e x.1) = x.1 := congrFun hre x.1
  have hcont : ContinuousAt r (e x.1) := (hr x.1).continuousAt
  have hmem : ∀ᶠ z in 𝓝 (e x.1), r z ∈ (U : Set M₁) := by
    have hnhds : (U : Set M₁) ∈ 𝓝 (r (e x.1)) := by rw [hx]; exact U.isOpen.mem_nhds x.2
    exact hcont.eventually hnhds
  have heq : (Subtype.val ∘ rU) =ᶠ[𝓝 (e x.1)] r := by
    filter_upwards [hmem] with z hz
    have hz' : r z ∈ U := hz
    simp only [Function.comp_apply, rU, hz', dite_true]
  exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..).mp
    ((hr x.1).congr_of_eventuallyEq heq)

/-- Every open subset `U ⊆ ℂ^n` (empty or nonempty) unconditionally satisfies Gromov 46:
every holomorphic symmetric `p`-form (`p ≥ 2`) on `U` is induced by a finite family of
holomorphic functions on `U`. -/
theorem induced_openDomain {n p : ℕ} (U : Opens (Space n)) (hp : 2 ≤ p)
    {g : Field 𝓘(ℂ, Space n) U p} (hg : Holomorphic 𝓘(ℂ, Space n) g) :
    Induced 𝓘(ℂ, Space n) g := by
  by_cases hne : Nonempty U
  · exact gromov46 (retract_open_subset
      ⟨n, id, id, contMDiff_id, fun _ => contMDiffAt_id, rfl⟩ U hne) hp hg
  · refine ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun x => (hne ⟨x⟩).elim⟩

/-- Punctured complex affine space `(ℂ^*)^n` as an open subset of `ℂ^n`. -/
def puncturedOpens (n : ℕ) : Opens (Space n) :=
  ⟨{z : Space n | ∀ i, z i ≠ 0}, isOpen_pi_iff.mpr fun _ hz =>
    ⟨Finset.univ, fun _ => {w : ℂ | w ≠ 0},
      fun i _ => ⟨isOpen_compl_singleton, hz i⟩,
      fun _ hw i => hw i (Finset.mem_univ i)⟩⟩

/-- Complex tori `(ℂ^*)^n` satisfy Gromov 46 unconditionally. -/
theorem induced_complexTorus {n p : ℕ} (hp : 2 ≤ p)
    {g : Field 𝓘(ℂ, Space n) (puncturedOpens n) p}
    (hg : Holomorphic 𝓘(ℂ, Space n) g) :
    Induced 𝓘(ℂ, Space n) g :=
  induced_openDomain (puncturedOpens n) hp hg

private def prodSpaceEquiv (n₁ n₂ : ℕ) : (Space n₁ × Space n₂) ≃L[ℂ] Space (n₁ + n₂) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (ContinuousLinearMap.pi fun i =>
      Fin.addCases
        (fun j => (ContinuousLinearMap.proj (R := ℂ) j).comp
          (ContinuousLinearMap.fst ℂ (Space n₁) (Space n₂)))
        (fun j => (ContinuousLinearMap.proj (R := ℂ) j).comp
          (ContinuousLinearMap.snd ℂ (Space n₁) (Space n₂)))
        i)
    (ContinuousLinearMap.prod
      (ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (R := ℂ) (Fin.castAdd n₂ j))
      (ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (R := ℂ) (Fin.natAdd n₁ j)))
    (by
      ext z i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp [Fin.addCases_left, Fin.addCases_right])
    (by
      refine ContinuousLinearMap.ext fun ⟨x, y⟩ => Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
        simp [Fin.addCases_left, Fin.addCases_right])

/-- Finite products of holomorphic neighborhood retracts are holomorphic neighborhood
retracts. -/
theorem retract_prod (hM₁ : Retract I₁ M₁) (hM₂ : Retract I₂ M₂) :
    Retract (I₁.prod I₂) (M₁ × M₂) := by
  obtain ⟨n₁, e₁, r₁, he₁, hr₁, hre₁⟩ := hM₁
  obtain ⟨n₂, e₂, r₂, he₂, hr₂, hre₂⟩ := hM₂
  let Φ := prodSpaceEquiv n₁ n₂
  let e : M₁ × M₂ → Space (n₁ + n₂) := fun x => Φ (e₁ x.1, e₂ x.2)
  let r : Space (n₁ + n₂) → M₁ × M₂ := fun z => (r₁ (Φ.symm z).1, r₂ (Φ.symm z).2)
  have hΦ : ContMDiff (𝓘(ℂ, Space n₁).prod 𝓘(ℂ, Space n₂)) 𝓘(ℂ, Space (n₁ + n₂)) ω Φ := by
    rw [contMDiff_iff]
    refine ⟨Φ.continuous, fun _ _ => ?_⟩
    exact Φ.contDiff.contDiffOn
  have hΦs : ContMDiff 𝓘(ℂ, Space (n₁ + n₂)) (𝓘(ℂ, Space n₁).prod 𝓘(ℂ, Space n₂)) ω Φ.symm := by
    rw [contMDiff_iff]
    refine ⟨Φ.symm.continuous, fun _ _ => ?_⟩
    exact Φ.symm.contDiff.contDiffOn
  have he : ContMDiff (I₁.prod I₂) 𝓘(ℂ, Space (n₁ + n₂)) ω e :=
    hΦ.comp ((he₁.comp contMDiff_fst).prodMk (he₂.comp contMDiff_snd))
  have hr : ∀ x : M₁ × M₂, ContMDiffAt 𝓘(ℂ, Space (n₁ + n₂)) (I₁.prod I₂) ω r (e x) := by
    intro ⟨x₁, x₂⟩
    have h1 : ContMDiffAt 𝓘(ℂ, Space (n₁ + n₂)) I₁ ω (fun z => r₁ (Φ.symm z).1) (e (x₁, x₂)) := by
      have hfst : ContMDiffAt 𝓘(ℂ, Space (n₁ + n₂)) 𝓘(ℂ, Space n₁) ω (fun z => (Φ.symm z).1) (e (x₁, x₂)) :=
        contMDiff_fst.contMDiffAt.comp (e (x₁, x₂)) hΦs.contMDiffAt
      have hev : (Φ.symm (e (x₁, x₂))).1 = e₁ x₁ := by simp [e]
      have hr1' : ContMDiffAt 𝓘(ℂ, Space n₁) I₁ ω r₁ (Φ.symm (e (x₁, x₂))).1 := by rw [hev]; exact hr₁ x₁
      exact hr1'.comp (e (x₁, x₂)) hfst
    have h2 : ContMDiffAt 𝓘(ℂ, Space (n₁ + n₂)) I₂ ω (fun z => r₂ (Φ.symm z).2) (e (x₁, x₂)) := by
      have hsnd : ContMDiffAt 𝓘(ℂ, Space (n₁ + n₂)) 𝓘(ℂ, Space n₂) ω (fun z => (Φ.symm z).2) (e (x₁, x₂)) :=
        contMDiff_snd.contMDiffAt.comp (e (x₁, x₂)) hΦs.contMDiffAt
      have hev : (Φ.symm (e (x₁, x₂))).2 = e₂ x₂ := by simp [e]
      have hr2' : ContMDiffAt 𝓘(ℂ, Space n₂) I₂ ω r₂ (Φ.symm (e (x₁, x₂))).2 := by rw [hev]; exact hr₂ x₂
      exact hr2'.comp (e (x₁, x₂)) hsnd
    exact h1.prodMk h2
  have hre : r ∘ e = id := by
    ext ⟨x₁, x₂⟩
    · simp only [Function.comp_apply, id_eq, r, e, ContinuousLinearEquiv.symm_apply_apply]
      exact congrFun hre₁ x₁
    · simp only [Function.comp_apply, id_eq, r, e, ContinuousLinearEquiv.symm_apply_apply]
      exact congrFun hre₂ x₂
  exact ⟨n₁ + n₂, e, r, he, hr, hre⟩

/-- Products of `Retract` manifolds satisfy Gromov 46 unconditionally. -/
theorem induced_prod (hM₁ : Retract I₁ M₁) (hM₂ : Retract I₂ M₂) {p : ℕ} (hp : 2 ≤ p)
    {g : Field (I₁.prod I₂) (M₁ × M₂) p} (hg : Holomorphic (I₁.prod I₂) g) :
    Induced (I₁.prod I₂) g :=
  gromov46 (retract_prod hM₁ hM₂) hp hg

end Functorial

/-! ### 2. Smooth homogeneous complex affine hypersurfaces & Milnor fibers `{P(z) = 1}` -/

/-- The affine complex level set `{z ∈ ℂ^{n+1} | P(z) = 1}`. -/
@[ext]
structure LevelSet {n : ℕ} (P : Space (n + 1) → ℂ) : Type where
  val : Space (n + 1)
  eq_one : P val = 1

instance {n : ℕ} {P : Space (n + 1) → ℂ} : TopologicalSpace (LevelSet P) :=
  TopologicalSpace.induced LevelSet.val inferInstance

lemma continuous_levelSet_val {n : ℕ} {P : Space (n + 1) → ℂ} :
    Continuous (LevelSet.val : LevelSet P → Space (n + 1)) :=
  continuous_induced_dom

lemma isInducing_levelSet_val {n : ℕ} {P : Space (n + 1) → ℂ} :
    Topology.IsInducing (LevelSet.val : LevelSet P → Space (n + 1)) :=
  ⟨rfl⟩

section HomogLevelSet

variable {n d : ℕ} {P : Space (n + 1) → ℂ}

/-- Euler's homogeneous function theorem at a point `z` with `P z = 1`:
`fderiv ℂ P z z = d`, hence some partial derivative `∂_k P(z)` is nonzero. -/
lemma euler_exists_coord (hd : 1 ≤ d) (hP : ContDiff ℂ ω P)
    (hhom : ∀ (c : ℂ) (z : Space (n + 1)), P (c • z) = c ^ d * P z)
    (z : LevelSet P) :
    ∃ k : Fin (n + 1), fderiv ℂ P z.val (Pi.single k 1) ≠ 0 := by
  have hline : HasDerivAt (fun c : ℂ => c • z.val) z.val 1 := by
    have h := (hasDerivAt_id (1 : ℂ)).smul_const z.val
    simpa using h
  have hPdiff : HasFDerivAt P (fderiv ℂ P z.val) ((1 : ℂ) • z.val) := by
    rw [one_smul]
    exact (hP.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hcomp : HasDerivAt (fun c : ℂ => P (c • z.val)) (fderiv ℂ P z.val z.val) 1 :=
    hPdiff.comp_hasDerivAt 1 hline
  have hpow : HasDerivAt (fun c : ℂ => P (c • z.val)) (d : ℂ) 1 := by
    have hfun : (fun c : ℂ => P (c • z.val)) = fun c : ℂ => c ^ d := by
      funext c; rw [hhom c z.val, z.eq_one, mul_one]
    rw [hfun]
    exact (hasDerivAt_pow d (1 : ℂ)).congr_deriv (by simp)
  have heuler : fderiv ℂ P z.val z.val = (d : ℂ) := hcomp.unique hpow
  have hdecomp : z.val = ∑ k : Fin (n + 1),
      z.val k • Pi.single (M := fun _ : Fin (n + 1) => ℂ) k (1 : ℂ) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    simp
  have hsum : ∑ k : Fin (n + 1), z.val k * fderiv ℂ P z.val (Pi.single k 1) = (d : ℂ) := by
    have hmap : fderiv ℂ P z.val z.val =
        fderiv ℂ P z.val (∑ k : Fin (n + 1), z.val k • Pi.single k 1) :=
      congrArg (fderiv ℂ P z.val) hdecomp
    rw [← heuler, hmap, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul]
  by_contra h
  push Not at h
  have h0 : ∑ k : Fin (n + 1), z.val k * fderiv ℂ P z.val (Pi.single k 1) = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [h k, mul_zero]
  rw [h0] at hsum
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact hd0 hsum.symm

/-- Ambient coordinate replacement map `w ↦ Function.update w k (P w)`. -/
def phiMap (P : Space (n + 1) → ℂ) (k : Fin (n + 1)) (w : Space (n + 1)) : Space (n + 1) :=
  Function.update w k (P w)

lemma contDiff_phiMap (hP : ContDiff ℂ ω P) (k : Fin (n + 1)) :
    ContDiff ℂ ω (phiMap P k) := by
  rw [contDiff_pi]
  intro i
  by_cases hi : i = k
  · subst hi
    simpa [phiMap] using hP
  · have hfun : (fun w : Space (n + 1) => phiMap P k w i) =
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) i := by
      funext w; simp [phiMap, Function.update_of_ne hi]
    rw [hfun]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) i).contDiff

/-- Linearization of `phiMap P k` at a point with derivative `L`. -/
def phiDeriv (L : Space (n + 1) →L[ℂ] ℂ) (k : Fin (n + 1)) :
    Space (n + 1) →L[ℂ] Space (n + 1) :=
  ContinuousLinearMap.pi fun i => if i = k then L else ContinuousLinearMap.proj (R := ℂ) i

lemma hasFDerivAt_phiMap (hP : ContDiff ℂ ω P) (k : Fin (n + 1)) (w : Space (n + 1)) :
    HasFDerivAt (phiMap P k) (phiDeriv (fderiv ℂ P w) k) w := by
  unfold phiDeriv
  rw [hasFDerivAt_pi]
  intro i
  change HasFDerivAt (fun x => phiMap P k x i)
    (if i = k then fderiv ℂ P w else ContinuousLinearMap.proj (R := ℂ) i) w
  by_cases hi : i = k
  · subst hi
    simp only [phiMap, Function.update_self, ↓reduceIte]
    exact (hP.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  · simp only [hi, ↓reduceIte]
    have hfun : (fun x : Space (n + 1) => phiMap P k x i) =
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) i := by
      funext x; simp [phiMap, Function.update_of_ne hi]
    rw [hfun]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) i).hasFDerivAt

/-- Explicit inverse of `phiDeriv L k` whenever `L (Pi.single k 1) ≠ 0`. -/
def phiDerivEquiv (L : Space (n + 1) →L[ℂ] ℂ) (k : Fin (n + 1))
    (hα : L (Pi.single k 1) ≠ 0) : Space (n + 1) ≃L[ℂ] Space (n + 1) :=
  let zeroK : Space (n + 1) →L[ℂ] Space (n + 1) :=
    ContinuousLinearMap.pi fun i => if i = k then 0 else ContinuousLinearMap.proj (R := ℂ) i
  let inv : Space (n + 1) →L[ℂ] Space (n + 1) :=
    ContinuousLinearMap.pi fun i =>
      if i = k then (L (Pi.single k 1))⁻¹ • (ContinuousLinearMap.proj (R := ℂ) k - L.comp zeroK)
      else ContinuousLinearMap.proj (R := ℂ) i
  ContinuousLinearEquiv.ofContinuousLinearMap (phiDeriv L k) inv
    (by
      ext u j
      have hzero : zeroK (inv u) = zeroK u := by
        ext i
        by_cases hi : i = k <;> simp [zeroK, inv, hi]
      have hinv_decomp : inv u =
          zeroK u + (inv u k) • Pi.single (M := fun _ : Fin (n + 1) => ℂ) k (1 : ℂ) := by
        ext i
        by_cases hi : i = k
        · subst hi; simp [zeroK]
        · simp [zeroK, inv, hi]
      change phiDeriv L k (inv u) j = u j
      by_cases hj : j = k
      · subst hj
        have hphi_j : phiDeriv L j (inv u) j = L (inv u) := by simp [phiDeriv]
        rw [hphi_j]
        conv_lhs => rw [hinv_decomp]
        rw [map_add, map_smul, smul_eq_mul]
        have hval : inv u j = (L (Pi.single j 1))⁻¹ * (u j - L (zeroK u)) := by
          simp [inv]
        rw [hval]
        field_simp [hα]
        ring
      · simp [phiDeriv, inv, hj])
    (by
      ext v j
      have hv_decomp : v =
          zeroK v + v k • Pi.single (M := fun _ : Fin (n + 1) => ℂ) k (1 : ℂ) := by
        ext i
        by_cases hi : i = k
        · subst hi; simp [zeroK]
        · simp [zeroK, hi]
      have hzero : zeroK (phiDeriv L k v) = zeroK v := by
        ext i
        by_cases hi : i = k <;> simp [zeroK, phiDeriv, hi]
      change inv (phiDeriv L k v) j = v j
      by_cases hj : j = k
      · subst hj
        have hinv_j : inv (phiDeriv L j v) j =
            (L (Pi.single j 1))⁻¹ * (phiDeriv L j v j - L (zeroK (phiDeriv L j v))) := by
          simp [inv]
        rw [hinv_j, hzero]
        have hphi_j : phiDeriv L j v j = L v := by simp [phiDeriv]
        rw [hphi_j]
        have hLv : L v = L (zeroK v) + v j * L (Pi.single j 1) := by
          conv_lhs => rw [hv_decomp]
          rw [map_add, map_smul, smul_eq_mul]
        rw [hLv]
        field_simp [hα]
        ring
      · simp [inv, phiDeriv, hj])

lemma isOpen_goodDeriv (hP : ContDiff ℂ ω P) (k : Fin (n + 1)) :
    IsOpen {w : Space (n + 1) | fderiv ℂ P w (Pi.single k 1) ≠ 0} := by
  have hcd : ContDiff ℂ 1 (fderiv ℂ P) :=
    hP.fderiv_right (m := (1 : ℕ∞)) (by simp)
  have hcont : Continuous (fun w : Space (n + 1) => fderiv ℂ P w (Pi.single k 1)) :=
    (ContinuousLinearMap.apply ℂ ℂ (Pi.single k 1)).continuous.comp hcd.continuous
  exact isOpen_compl_singleton.preimage hcont

def insertOneCLM (k : Fin (n + 1)) : Space n → Space (n + 1) :=
  fun u => Fin.insertNth k (1 : ℂ) u

lemma contDiff_insertOne (k : Fin (n + 1)) :
    ContDiff ℂ ω (insertOneCLM k) := by
  rw [contDiff_pi]
  intro i
  by_cases hi : i = k
  · subst hi
    have hfun : (fun u : Space n => insertOneCLM i u i) = fun _ => (1 : ℂ) := by
      funext u; simp [insertOneCLM]
    rw [hfun]; exact contDiff_const
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    have hfun : (fun u : Space n => insertOneCLM k u (k.succAbove j)) =
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j := by
      funext u; simp [insertOneCLM]
    rw [hfun]; exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).contDiff

def removeNthCLM (k : Fin (n + 1)) : Space (n + 1) →L[ℂ] Space n :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (R := ℂ) (k.succAbove j)

lemma removeNth_phiMap (k : Fin (n + 1)) (w : Space (n + 1)) :
    Fin.removeNth k (phiMap P k w) = Fin.removeNth k w := by
  ext j
  simp [Fin.removeNth, phiMap]

lemma insertOne_removeNth_eq_phiMap (k : Fin (n + 1)) {w : Space (n + 1)} (hw : P w = 1) :
    insertOneCLM k (Fin.removeNth k w) = phiMap P k w := by
  ext i
  by_cases hi : i = k
  · subst hi; simp [insertOneCLM, phiMap, hw]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    simp [insertOneCLM, phiMap, Fin.removeNth]

/-- Ambient holomorphic chart around `z₀ ∈ LevelSet P` obtained from the holomorphic
inverse function theorem, shrunk to the locus where `∂_k P ≠ 0`. -/
def ambientChart (hd : 1 ≤ d) (hP : ContDiff ℂ ω P)
    (hhom : ∀ (c : ℂ) (z : Space (n + 1)), P (c • z) = c ^ d * P z)
    (z₀ : LevelSet P) : OpenPartialHomeomorph (Space (n + 1)) (Space (n + 1)) :=
  let k := Classical.choose (euler_exists_coord hd hP hhom z₀)
  let hk := Classical.choose_spec (euler_exists_coord hd hP hhom z₀)
  let e₀ := ((contDiff_phiMap hP k).contDiffAt (x := z₀.val)).toOpenPartialHomeomorph
    (phiMap P k) (f' := phiDerivEquiv (fderiv ℂ P z₀.val) k hk)
    (hasFDerivAt_phiMap hP k z₀.val) (by simp)
  e₀.restrOpen (e₀.source ∩ {w | fderiv ℂ P w (Pi.single k 1) ≠ 0})
    (e₀.open_source.inter (isOpen_goodDeriv hP k))

lemma ambientChart_coe (hd : 1 ≤ d) (hP : ContDiff ℂ ω P)
    (hhom : ∀ (c : ℂ) (z : Space (n + 1)), P (c • z) = c ^ d * P z)
    (z₀ : LevelSet P) :
    (ambientChart hd hP hhom z₀ : Space (n + 1) → Space (n + 1)) =
      phiMap P (Classical.choose (euler_exists_coord hd hP hhom z₀)) := by
  ext w
  rfl

lemma mem_ambientChart_source (hd : 1 ≤ d) (hP : ContDiff ℂ ω P)
    (hhom : ∀ (c : ℂ) (z : Space (n + 1)), P (c • z) = c ^ d * P z)
    (z₀ : LevelSet P) :
    z₀.val ∈ (ambientChart hd hP hhom z₀).source := by
  unfold ambientChart
  simp only [OpenPartialHomeomorph.restrOpen_source, Set.mem_inter_iff]
  refine ⟨?_, ?_, Classical.choose_spec (euler_exists_coord hd hP hhom z₀)⟩
  · exact ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _
  · exact ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _

lemma ambientChart_symm_contDiffAt (hd : 1 ≤ d) (hP : ContDiff ℂ ω P)
    (hhom : ∀ (c : ℂ) (z : Space (n + 1)), P (c • z) = c ^ d * P z)
    (z₀ : LevelSet P) {y : Space (n + 1)} (hy : y ∈ (ambientChart hd hP hhom z₀).target) :
    ContDiffAt ℂ ω (ambientChart hd hP hhom z₀).symm y := by
  let k := Classical.choose (euler_exists_coord hd hP hhom z₀)
  have hmem : (ambientChart hd hP hhom z₀).symm y ∈ (ambientChart hd hP hhom z₀).source :=
    (ambientChart hd hP hhom z₀).map_target hy
  have hgood : fderiv ℂ P ((ambientChart hd hP hhom z₀).symm y) (Pi.single k 1) ≠ 0 := by
    unfold ambientChart at hmem
    simp only [OpenPartialHomeomorph.restrOpen_source, Set.mem_inter_iff] at hmem
    exact hmem.2.2
  have hfd : HasFDerivAt (ambientChart hd hP hhom z₀)
      (phiDerivEquiv (fderiv ℂ P ((ambientChart hd hP hhom z₀).symm y)) k hgood :
        Space (n + 1) →L[ℂ] Space (n + 1))
      ((ambientChart hd hP hhom z₀).symm y) := by
    rw [ambientChart_coe]
    exact hasFDerivAt_phiMap hP k _
  have hcd : ContDiffAt ℂ ω (ambientChart hd hP hhom z₀) ((ambientChart hd hP hhom z₀).symm y) := by
    rw [ambientChart_coe]
    exact (contDiff_phiMap hP k).contDiffAt
  exact (ambientChart hd hP hhom z₀).contDiffAt_symm hy hfd hcd

open Classical in
/-- Local holomorphic chart on `LevelSet P` centered at `z₀`. -/
def homogChart (hd : 1 ≤ d) (hP : ContDiff ℂ ω P)
    (hhom : ∀ (c : ℂ) (z : Space (n + 1)), P (c • z) = c ^ d * P z)
    (z₀ : LevelSet P) : OpenPartialHomeomorph (LevelSet P) (Space n) :=
  let k := Classical.choose (euler_exists_coord hd hP hhom z₀)
  let e := ambientChart hd hP hhom z₀
  { toFun := fun x => Fin.removeNth k x.val
    invFun := fun u =>
      if h : insertOneCLM k u ∈ e.target then
        ⟨e.symm (insertOneCLM k u), by
          have he_coe : (e : Space (n + 1) → Space (n + 1)) = phiMap P k :=
            ambientChart_coe hd hP hhom z₀
          have hright := e.right_inv h
          have hphi : phiMap P k (e.symm (insertOneCLM k u)) = insertOneCLM k u := by
            simpa [he_coe] using hright
          have hk := congrFun hphi k
          simpa [phiMap, insertOneCLM] using hk⟩
      else z₀
    source := LevelSet.val ⁻¹' e.source
    target := insertOneCLM k ⁻¹' e.target
    map_source' := fun x hx => by
      have he_coe : (e : Space (n + 1) → Space (n + 1)) = phiMap P k :=
        ambientChart_coe hd hP hhom z₀
      change insertOneCLM k (Fin.removeNth k x.val) ∈ e.target
      rw [insertOne_removeNth_eq_phiMap k x.eq_one, ← he_coe]
      exact e.map_source hx
    map_target' := fun u hu => by
      have hu' : insertOneCLM k u ∈ e.target := hu
      change (if h : insertOneCLM k u ∈ e.target then _ else z₀).val ∈ e.source
      simp only [hu', ↓reduceDIte]
      exact e.map_target hu'
    left_inv' := fun x hx => by
      have he_coe : (e : Space (n + 1) → Space (n + 1)) = phiMap P k :=
        ambientChart_coe hd hP hhom z₀
      have hu : insertOneCLM k (Fin.removeNth k x.val) ∈ e.target := by
        rw [insertOne_removeNth_eq_phiMap k x.eq_one, ← he_coe]
        exact e.map_source hx
      ext1
      simp only [hu, ↓reduceDIte]
      rw [insertOne_removeNth_eq_phiMap k x.eq_one, ← he_coe]
      exact e.left_inv hx
    right_inv' := fun u hu => by
      have he_coe : (e : Space (n + 1) → Space (n + 1)) = phiMap P k :=
        ambientChart_coe hd hP hhom z₀
      have hu' : insertOneCLM k u ∈ e.target := hu
      change Fin.removeNth k (if h : insertOneCLM k u ∈ e.target then _ else z₀).val = u
      simp only [hu', ↓reduceDIte]
      rw [← removeNth_phiMap (P := P) k, ← he_coe, e.right_inv hu']
      ext j
      simp [Fin.removeNth, insertOneCLM]
    open_source := e.open_source.preimage continuous_levelSet_val
    open_target := e.open_target.preimage (contDiff_insertOne k).continuous
    continuousOn_toFun :=
      ((removeNthCLM k).continuous.comp continuous_levelSet_val).continuousOn
    continuousOn_invFun := by
      have hcont : ContinuousOn (fun u : Space n => e.symm (insertOneCLM k u))
          (insertOneCLM k ⁻¹' e.target) :=
        e.continuousOn_symm.comp (contDiff_insertOne k).continuous.continuousOn
          (fun _ hu => hu)
      rw [isInducing_levelSet_val.continuousOn_iff]
      refine hcont.congr fun u hu => ?_
      have hu' : insertOneCLM k u ∈ e.target := hu
      change (if h : insertOneCLM k u ∈ e.target then _ else z₀).val = _
      simp only [hu', ↓reduceDIte] }

/-- Explicit complex `n`-manifold `ChartedSpace` structure on any smooth homogeneous
affine level set `LevelSet P = {z ∈ ℂ^{n+1} | P(z) = 1}`. -/
@[instance_reducible]
def homogChartedSpace (hd : 1 ≤ d) (hP : ContDiff ℂ ω P)
    (hhom : ∀ (c : ℂ) (z : Space (n + 1)), P (c • z) = c ^ d * P z) :
    ChartedSpace (Space n) (LevelSet P) where
  atlas := Set.range (homogChart hd hP hhom)
  chartAt := homogChart hd hP hhom
  mem_chart_source z₀ := mem_ambientChart_source hd hP hhom z₀
  chart_mem_atlas z₀ := ⟨z₀, rfl⟩

lemma homogChart_symm_val_contDiffAt (hd : 1 ≤ d) (hP : ContDiff ℂ ω P)
    (hhom : ∀ (c : ℂ) (z : Space (n + 1)), P (c • z) = c ^ d * P z)
    (z₀ : LevelSet P) {u : Space n} (hu : u ∈ (homogChart hd hP hhom z₀).target) :
    ContDiffAt ℂ ω (fun v => ((homogChart hd hP hhom z₀).symm v).val) u := by
  let k := Classical.choose (euler_exists_coord hd hP hhom z₀)
  let e := ambientChart hd hP hhom z₀
  have hu' : insertOneCLM k u ∈ e.target := hu
  have hbase : ContDiffAt ℂ ω (fun v => e.symm (insertOneCLM k v)) u :=
    (ambientChart_symm_contDiffAt hd hP hhom z₀ hu').comp u (contDiff_insertOne k).contDiffAt
  have hev : (fun v => ((homogChart hd hP hhom z₀).symm v).val) =ᶠ[𝓝 u]
      fun v => e.symm (insertOneCLM k v) := by
    classical
    filter_upwards [(homogChart hd hP hhom z₀).open_target.mem_nhds hu] with v hv
    have hv' : insertOneCLM k v ∈ e.target := hv
    change (if h : insertOneCLM k v ∈ e.target then _ else z₀).val = e.symm (insertOneCLM k v)
    simp only [hv', ↓reduceDIte]
    rfl
  exact hbase.congr_of_eventuallyEq hev

/-- `LevelSet P` with `homogChartedSpace` is a genuine complex-analytic `n`-manifold. -/
theorem homogIsManifold (hd : 1 ≤ d) (hP : ContDiff ℂ ω P)
    (hhom : ∀ (c : ℂ) (z : Space (n + 1)), P (c • z) = c ^ d * P z) :
    @IsManifold ℂ _ (Space n) _ _ (Space n) _ 𝓘(ℂ, Space n) ω (LevelSet P) _
      (homogChartedSpace hd hP hhom) := by
  let _ : ChartedSpace (Space n) (LevelSet P) := homogChartedSpace hd hP hhom
  have : HasGroupoid (LevelSet P) (contDiffGroupoid ω 𝓘(ℂ, Space n)) := by
    refine ⟨fun {e₁ e₂} he₁ he₂ => ?_⟩
    rcases he₁ with ⟨z₁, rfl⟩
    rcases he₂ with ⟨z₂, rfl⟩
    simp only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]
    constructor
    · intro u hu
      have hu_t : u ∈ (homogChart hd hP hhom z₁).target := hu.1.1
      have hcomp : ContDiffAt ℂ ω
          (fun v => removeNthCLM (Classical.choose (euler_exists_coord hd hP hhom z₂))
            (((homogChart hd hP hhom z₁).symm v).val)) u :=
        (removeNthCLM _).contDiff.contDiffAt.comp u
          (homogChart_symm_val_contDiffAt hd hP hhom z₁ hu_t)
      exact hcomp.contDiffWithinAt
    · intro u hu
      have hu_t : u ∈ (homogChart hd hP hhom z₂).target := hu.1.1
      have hcomp : ContDiffAt ℂ ω
          (fun v => removeNthCLM (Classical.choose (euler_exists_coord hd hP hhom z₁))
            (((homogChart hd hP hhom z₂).symm v).val)) u :=
        (removeNthCLM _).contDiff.contDiffAt.comp u
          (homogChart_symm_val_contDiffAt hd hP hhom z₂ hu_t)
      exact hcomp.contDiffWithinAt
  exact ⟨⟩

/-- Every nonempty smooth homogeneous affine hypersurface `LevelSet P = {P(z) = 1}`
admits a global holomorphic neighborhood retraction into `ℂ^{n+1}` via
`r(w) = exp(-(1/d) log P(w)) • w` on `{w | Re(P(w)) > 0}` — with ZERO Docquier–Grauert
assumption! -/
theorem retract_homogLevelSet (hd : 1 ≤ d) (hP : ContDiff ℂ ω P)
    (hhom : ∀ (c : ℂ) (z : Space (n + 1)), P (c • z) = c ^ d * P z)
    (hne : Nonempty (LevelSet P)) :
    @Retract (Space n) (Space n) _ _ _ 𝓘(ℂ, Space n) (LevelSet P) _
      (homogChartedSpace hd hP hhom) := by
  let _ : ChartedSpace (Space n) (LevelSet P) := homogChartedSpace hd hP hhom
  obtain ⟨z_def⟩ := hne
  let scale (w : Space (n + 1)) : ℂ :=
    Complex.exp (-(1 / (d : ℂ)) * Complex.log (P w))
  have hP_scale : ∀ w : Space (n + 1), 0 < (P w).re → P (scale w • w) = 1 := by
    intro w hw
    have hPw0 : P w ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hw; exact lt_irrefl _ hw
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hhom, show (scale w) ^ d = Complex.exp (-Complex.log (P w)) by
      dsimp only [scale]
      rw [← Complex.exp_natCast_mul]
      congr 1
      field_simp [hd0],
      Complex.exp_neg, Complex.exp_log hPw0, inv_mul_cancel₀ hPw0]
  let r : Space (n + 1) → LevelSet P := fun w =>
    if h : 0 < (P w).re then ⟨scale w • w, hP_scale w h⟩ else z_def
  have he : ContMDiff 𝓘(ℂ, Space n) 𝓘(ℂ, Space (n + 1)) ω (LevelSet.val : LevelSet P → Space (n + 1)) := by
    intro x
    rw [contMDiffAt_iff]
    refine ⟨continuous_levelSet_val.continuousAt, ?_⟩
    have hx : (homogChart hd hP hhom x) x ∈ (homogChart hd hP hhom x).target :=
      (homogChart hd hP hhom x).map_source (mem_ambientChart_source hd hP hhom x)
    have hfun : (extChartAt 𝓘(ℂ, Space (n + 1)) x.val ∘ LevelSet.val ∘
        (extChartAt 𝓘(ℂ, Space n) x).symm) =
        fun v => ((homogChart hd hP hhom x).symm v).val := by
      funext v
      simp only [Function.comp_apply, id_eq, extChartAt,
        OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe_symm]
      rfl
    have hpt : (extChartAt 𝓘(ℂ, Space n) x) x = (homogChart hd hP hhom x) x := by
      simp only [extChartAt_coe, modelWithCornersSelf_coe]
      rfl
    rw [hfun, hpt]
    exact (homogChart_symm_val_contDiffAt hd hP hhom x hx).contDiffWithinAt
  have hre : r ∘ LevelSet.val = id := by
    ext1 x
    have h1 : 0 < (P x.val).re := by rw [x.eq_one, Complex.one_re]; norm_num
    ext1
    change (if h : 0 < (P x.val).re then (⟨scale x.val • x.val, hP_scale x.val h⟩ : LevelSet P) else z_def).val = x.val
    rw [dite_eq_left_of_eq_true (eq_true h1)]
    simp only [scale, x.eq_one, Complex.log_one, mul_zero, Complex.exp_zero, one_smul]
  have hr : ∀ x : LevelSet P, ContMDiffAt 𝓘(ℂ, Space (n + 1)) 𝓘(ℂ, Space n) ω r x.val := by
    intro x
    have hopenU : IsOpen {w : Space (n + 1) | 0 < (P w).re} :=
      isOpen_lt continuous_const (Complex.continuous_re.comp hP.continuous)
    have hxU : 0 < (P x.val).re := by rw [x.eq_one, Complex.one_re]; norm_num
    have hx_slit : P x.val ∈ Complex.slitPlane := Or.inl hxU
    have hlog : ContDiffAt ℂ ω (fun w => Complex.log (P w)) x.val :=
      (Complex.contDiffAt_log hx_slit).comp x.val hP.contDiffAt
    have hscale_cd : ContDiffAt ℂ ω scale x.val :=
      Complex.contDiff_exp.contDiffAt.comp _ (contDiffAt_const.mul hlog)
    have hraw_cd : ContDiffAt ℂ ω (fun w : Space (n + 1) => scale w • w) x.val :=
      hscale_cd.smul contDiffAt_id
    have hev_val : (fun w => (r w).val) =ᶠ[𝓝 x.val] fun w => scale w • w := by
      filter_upwards [hopenU.mem_nhds hxU] with w hw
      simp [r, hw]
    have hcont_r : ContinuousAt r x.val := by
      rw [isInducing_levelSet_val.continuousAt_iff]
      exact hraw_cd.continuousAt.congr hev_val.symm
    rw [contMDiffAt_iff]
    refine ⟨hcont_r, ?_⟩
    have hcomp_cd : ContDiffAt ℂ ω
        (fun w => removeNthCLM (Classical.choose (euler_exists_coord hd hP hhom (r x.val)))
          (scale w • w)) x.val :=
      (removeNthCLM _).contDiff.contDiffAt.comp x.val hraw_cd
    have hev_chart :
        (extChartAt 𝓘(ℂ, Space n) (r x.val) ∘ r ∘ (extChartAt 𝓘(ℂ, Space (n + 1)) x.val).symm) =ᶠ[𝓝 x.val]
        fun w => removeNthCLM (Classical.choose (euler_exists_coord hd hP hhom (r x.val))) (scale w • w) := by
      filter_upwards [hev_val] with w hw
      simp only [Function.comp_apply, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
        PartialEquiv.refl_coe, id_eq, extChartAt_coe, modelWithCornersSelf_coe]
      change Fin.removeNth (Classical.choose (euler_exists_coord hd hP hhom (r x.val))) (r w).val =
        Fin.removeNth (Classical.choose (euler_exists_coord hd hP hhom (r x.val))) (scale w • w)
      rw [hw]
    exact (hcomp_cd.congr_of_eventuallyEq hev_chart).contDiffWithinAt
  exact ⟨n + 1, LevelSet.val, r, he, hr, hre⟩

/-- **Unconditional Gromov 46 on every smooth homogeneous complex affine hypersurface
/ Milnor fiber `{P(z) = 1}`**: every holomorphic symmetric `p`-form (`p ≥ 2`) on
`LevelSet P` is induced by finitely many global holomorphic functions on `LevelSet P`. -/
theorem induced_homogLevelSet (hd : 1 ≤ d) (hP : ContDiff ℂ ω P)
    (hhom : ∀ (c : ℂ) (z : Space (n + 1)), P (c • z) = c ^ d * P z)
    {p : ℕ} (hp : 2 ≤ p)
    {g : @Field (Space n) (Space n) _ _ _ 𝓘(ℂ, Space n) (LevelSet P) _
      (homogChartedSpace hd hP hhom) p}
    (hg : @Holomorphic (Space n) (Space n) _ _ _ 𝓘(ℂ, Space n) (LevelSet P) _
      (homogChartedSpace hd hP hhom) p g) :
    @Induced (Space n) (Space n) _ _ _ 𝓘(ℂ, Space n) (LevelSet P) _
      (homogChartedSpace hd hP hhom) p g := by
  let _ : ChartedSpace (Space n) (LevelSet P) := homogChartedSpace hd hP hhom
  by_cases hne : Nonempty (LevelSet P)
  · exact gromov46 (retract_homogLevelSet hd hP hhom hne) hp hg
  · refine ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun x => (hne ⟨x⟩).elim⟩

end HomogLevelSet

/-! ### 3. Concrete Stein Classics: Fermat Hypersurfaces, Complex Spheres, and `SL(m, ℂ)` -/

/-- The Fermat degree-`d` homogeneous polynomial `∑_{i=0}^n z_i^d`. -/
def fermatPoly (n d : ℕ) (z : Space (n + 1)) : ℂ := ∑ i : Fin (n + 1), z i ^ d

lemma contDiff_fermatPoly (n d : ℕ) : ContDiff ℂ ω (fermatPoly n d) :=
  ContDiff.sum fun i _ =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) i).contDiff).pow d

lemma homog_fermatPoly (n d : ℕ) (c : ℂ) (z : Space (n + 1)) :
    fermatPoly n d (c • z) = c ^ d * fermatPoly n d z := by
  simp only [fermatPoly, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

/-- Smooth complex affine Fermat Stein hypersurface `{z ∈ ℂ^{n+1} | ∑ z_i^d = 1}`.
At `d = 2`, this is the complex `n`-sphere `S^n_ℂ`. -/
abbrev FermatHypersurface (n d : ℕ) := LevelSet (fermatPoly n d)

/-- The complex `n`-sphere `S^n_ℂ = {z ∈ ℂ^{n+1} | ∑ z_i^2 = 1}`. -/
abbrev ComplexSphere (n : ℕ) := FermatHypersurface n 2

theorem nonempty_fermatHypersurface (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    Nonempty (FermatHypersurface n d) :=
  ⟨⟨Pi.single 0 1, by
    have hd0 : d ≠ 0 := by omega
    simp only [fermatPoly]
    rw [Finset.sum_eq_single (0 : Fin (n + 1))]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi, zero_pow hd0]
    · intro h; exact (h (Finset.mem_univ _)).elim⟩⟩

/-- Every smooth affine Fermat Stein hypersurface `∑ z_i^d = 1` (`d ≥ 1`) satisfies
Gromov 46 unconditionally. -/
theorem induced_fermatHypersurface {n d p : ℕ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    {g : @Field (Space n) (Space n) _ _ _ 𝓘(ℂ, Space n) (FermatHypersurface n d) _
      (homogChartedSpace hd (contDiff_fermatPoly n d) (homog_fermatPoly n d)) p}
    (hg : @Holomorphic (Space n) (Space n) _ _ _ 𝓘(ℂ, Space n) (FermatHypersurface n d) _
      (homogChartedSpace hd (contDiff_fermatPoly n d) (homog_fermatPoly n d)) p g) :
    @Induced (Space n) (Space n) _ _ _ 𝓘(ℂ, Space n) (FermatHypersurface n d) _
      (homogChartedSpace hd (contDiff_fermatPoly n d) (homog_fermatPoly n d)) p g :=
  induced_homogLevelSet hd (contDiff_fermatPoly n d) (homog_fermatPoly n d) hp hg

/-- Every complex `n`-sphere `S^n_ℂ` satisfies Gromov 46 unconditionally. -/
theorem induced_complexSphere {n p : ℕ} (hp : 2 ≤ p)
    {g : @Field (Space n) (Space n) _ _ _ 𝓘(ℂ, Space n) (ComplexSphere n) _
      (homogChartedSpace (by omega) (contDiff_fermatPoly n 2) (homog_fermatPoly n 2)) p}
    (hg : @Holomorphic (Space n) (Space n) _ _ _ 𝓘(ℂ, Space n) (ComplexSphere n) _
      (homogChartedSpace (by omega) (contDiff_fermatPoly n 2) (homog_fermatPoly n 2)) p g) :
    @Induced (Space n) (Space n) _ _ _ 𝓘(ℂ, Space n) (ComplexSphere n) _
      (homogChartedSpace (by omega) (contDiff_fermatPoly n 2) (homog_fermatPoly n 2)) p g :=
  induced_fermatHypersurface (by omega) hp hg

/-- Unflatten a coordinate vector in `ℂ^{m^2}` into an `m × m` complex matrix. -/
def unflattenMatrix (m : ℕ) (hm : 1 ≤ m) (z : Space (m * m - 1 + 1)) :
    Matrix (Fin m) (Fin m) ℂ :=
  fun i j => z ⟨i.1 * m + j.1, by
    have hlt : i.1 * m + j.1 < m * m := by
      have hi : i.1 + 1 ≤ m := i.isLt
      have hj : j.1 < m := j.isLt
      calc i.1 * m + j.1 < i.1 * m + m := Nat.add_lt_add_left hj _
        _ = (i.1 + 1) * m := by ring
        _ ≤ m * m := Nat.mul_le_mul_right m hi
    have hpos : 1 ≤ m * m := Nat.mul_le_mul hm hm
    omega⟩

/-- Determinant polynomial on `ℂ^{m^2}` (homogeneous of degree `m`). -/
def detPoly (m : ℕ) (hm : 1 ≤ m) (z : Space (m * m - 1 + 1)) : ℂ :=
  (unflattenMatrix m hm z).det

private lemma contDiff_finset_prod {α ι : Type*} [NormedAddCommGroup α] [NormedSpace ℂ α]
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, ContDiff ℂ ω (f i)) :
    ContDiff ℂ ω (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [contDiff_const]
  | insert a s ha ih =>
    have hfun : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      funext x; exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma contDiff_detPoly (m : ℕ) (hm : 1 ≤ m) : ContDiff ℂ ω (detPoly m hm) := by
  unfold detPoly
  simp_rw [Matrix.det_apply]
  refine ContDiff.sum fun σ _ => ?_
  have hprod : ContDiff ℂ ω (fun z : Space (m * m - 1 + 1) =>
      ∏ i : Fin m, unflattenMatrix m hm z (σ i) i) :=
    contDiff_finset_prod Finset.univ _ fun i _ =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (m * m - 1 + 1) => ℂ) _).contDiff
  have hsmul : (fun z : Space (m * m - 1 + 1) =>
      Equiv.Perm.sign σ • ∏ i : Fin m, unflattenMatrix m hm z (σ i) i) =
      fun z => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin m, unflattenMatrix m hm z (σ i) i := by
    funext z
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hsmul]
  exact contDiff_const.mul hprod

lemma homog_detPoly (m : ℕ) (hm : 1 ≤ m) (c : ℂ) (z : Space (m * m - 1 + 1)) :
    detPoly m hm (c • z) = c ^ m * detPoly m hm z := by
  have hmat : unflattenMatrix m hm (c • z) = c • unflattenMatrix m hm z := by
    ext i j; rfl
  simp only [detPoly, hmat, Matrix.det_smul, Fintype.card_fin]

/-- The complex special linear group `SL(m, ℂ) = {A ∈ M_m(ℂ) | det A = 1}` as a complex
`(m^2 - 1)`-dimensional Stein manifold. -/
abbrev SLComplex (m : ℕ) (hm : 1 ≤ m) := LevelSet (detPoly m hm)

theorem nonempty_SLComplex (m : ℕ) (hm : 1 ≤ m) : Nonempty (SLComplex m hm) := by
  let idVec : Space (m * m - 1 + 1) := fun idx =>
    if idx.1 / m = idx.1 % m then 1 else 0
  refine ⟨⟨idVec, ?_⟩⟩
  have hmat : unflattenMatrix m hm idVec = (1 : Matrix (Fin m) (Fin m) ℂ) := by
    ext i j
    simp only [unflattenMatrix, idVec, Matrix.one_apply]
    have hdiv : (i.1 * m + j.1) / m = i.1 := by
      rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt, add_zero]
    have hmod : (i.1 * m + j.1) % m = j.1 := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    rw [hdiv, hmod]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      simp [hij, hne]
  simp [detPoly, hmat]

/-- Every complex special linear group `SL(m, ℂ)` (`m ≥ 1`) satisfies Gromov 46
unconditionally: every holomorphic symmetric `p`-form (`p ≥ 2`) on `SL(m, ℂ)` is
induced by finitely many global holomorphic functions on `SL(m, ℂ)`. -/
theorem induced_SL {m p : ℕ} (hm : 1 ≤ m) (hp : 2 ≤ p)
    {g : @Field (Space (m * m - 1)) (Space (m * m - 1)) _ _ _
      𝓘(ℂ, Space (m * m - 1)) (SLComplex m hm) _
      (homogChartedSpace hm (contDiff_detPoly m hm) (homog_detPoly m hm)) p}
    (hg : @Holomorphic (Space (m * m - 1)) (Space (m * m - 1)) _ _ _
      𝓘(ℂ, Space (m * m - 1)) (SLComplex m hm) _
      (homogChartedSpace hm (contDiff_detPoly m hm) (homog_detPoly m hm)) p g) :
    @Induced (Space (m * m - 1)) (Space (m * m - 1)) _ _ _
      𝓘(ℂ, Space (m * m - 1)) (SLComplex m hm) _
      (homogChartedSpace hm (contDiff_detPoly m hm) (homog_detPoly m hm)) p g :=
  induced_homogLevelSet hm (contDiff_detPoly m hm) (homog_detPoly m hm) hp hg

end Wave3.Stein
