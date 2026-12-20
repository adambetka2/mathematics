module

public import gromov.equal_metrics.diff_invariant
public import Mathlib.Analysis.Calculus.BumpFunction.Basic

@[expose] public section

/-!
Objective 3B: Holonomic R-Approximation and Gromov's Open-Manifold / Submersion h-Principle
for `Ω_inv`-regular solutions of isotropic and submersion metrics (Gromov pp. 52–53,
Eliashberg–Mishachev Theorems 13.4.1 & 13.5.1 / 13.5.3).

We prove:
1. `holonomic_r_approximation : HolonomicRApproximation`
   by induction on the cube dimension `l = 0, ..., k` (`k < n`), using `liftsInvParam`
   from `diff_invariant.lean` and vertical shear diffeomorphisms `h_l(x) = (x', x_{n-1} + φ(x))`.
2. `open_manifold_submersion_h_principle : OpenManifoldSubmersionHPrinciple`
   for both isotropic metrics (`g = 0` on all of `ℝ^n`) and submersion metrics
   (`IsSubmersionMetricRn` on the open slab `(0, 1)^{n-1} × ℝ`).
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Metric Gromov.Targets Gromov.Nash Gromov.Lifting
  Gromov.Patching Gromov.Universal Gromov.Lorentz

namespace Gromov.EqualMetrics

section Helpers

variable {n q k : ℕ}

/-! ### 1. Single-chart simplifications on `R n` -/

/-- Coordinate projection `R n →L[ℝ] ℝ` with explicit `NormedSpace` domain type. -/
def coordProj (i : Fin n) : R n →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i

/-- The unique atlas chart on `R n`. -/
def reflChart (n : ℕ) : Chart n (R n) :=
  ⟨OpenPartialHomeomorph.refl (R n), Set.mem_singleton _⟩

lemma chart_rn_eq_refl (c : Chart n (R n)) : c = reflChart n :=
  Subtype.ext (Set.mem_singleton_iff.mp c.property)

lemma smoothMap_rn_iff {f : R n → R q} : SmoothMap n f ↔ ContDiff ℝ ∞ f := by
  constructor
  · intro hf
    have h := hf (reflChart n)
    simpa [reflChart, localMap, contDiffOn_univ] using h
  · intro hf c
    rw [chart_rn_eq_refl c]
    simpa [reflChart, localMap] using hf.contDiffOn

lemma maps_rn_iff {P : Type} [TopologicalSpace P] {U : Set (R n)} {X : P → R n → R q} :
    Maps n U X ↔ ∀ p, ∀ x ∈ U, Family X p x := by
  constructor
  · intro h p x hx
    have h' := h (reflChart n) x trivial hx p
    simpa [reflChart, localMap] using h'
  · intro h c x _ hx p
    rw [chart_rn_eq_refl c] at hx ⊢
    simpa [reflChart, localMap] using h p x hx

lemma solvesSig_rn_iff {η : Sig q} {U : Set (R n)} {g : Tensors n (R n)} {f : R n → R q} :
    SolvesSig η U g f ↔ ∀ x ∈ U, phiSig η f x = g (reflChart n) x := by
  constructor
  · intro h x hx
    have h' := h (reflChart n) x trivial hx
    exact h'
  · intro h c x _ hx
    rw [chart_rn_eq_refl c] at hx ⊢
    exact h x hx

lemma regularInv_rn_iff {η : Sig q} {S : MachineSig (n := n) η k} {U : Set (R n)} {f : R n → R q} :
    RegularInv S U f ↔ ∀ x ∈ U, jet k f x ∈ OmegaInvLoc S := by
  constructor
  · intro h x hx
    have h' := h (reflChart n) x trivial hx
    simpa [reflChart, localMap] using h'
  · intro h c x _ hx
    rw [chart_rn_eq_refl c] at hx ⊢
    simpa [reflChart, localMap] using h x hx

/-! ### 2. Extra `Family` combinators -/

lemma family_congr_nhds {P : Type} [TopologicalSpace P] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f h : P → R n → F} {p : P} {x : R n}
    (hf : Family f p x) (he : ∀ᶠ z : P × R n in 𝓝 (p, x), f z.1 z.2 = h z.1 z.2) :
    Family h p x := by
  have hloc : ∀ᶠ z : P × R n in 𝓝 (p, x), f z.1 =ᶠ[𝓝 z.2] h z.1 := by
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at he
    rcases he with ⟨p1, hp1, p2, hp2, h12⟩
    obtain ⟨U1, hU1sub, hU1open, hpU1⟩ := _root_.mem_nhds_iff.mp hp1
    obtain ⟨U2, hU2sub, hU2open, hxU2⟩ := _root_.mem_nhds_iff.mp hp2
    have hmem : U1 ×ˢ U2 ∈ 𝓝 (p, x) := (hU1open.prod hU2open).mem_nhds ⟨hpU1, hxU2⟩
    filter_upwards [hmem] with z hz
    filter_upwards [hU2open.mem_nhds hz.2] with y hy
    exact h12 (hU1sub hz.1) (hU2sub hy)
  exact ⟨(hf.reg.and hloc).mono fun _ hz => hz.1.congr_of_eventuallyEq hz.2.symm,
    fun j => (hf.joint j).congr hloc⟩

lemma family_translate {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : P → R n → F} {u : Q → P} {v : Q → R n} {b : Q} {x : R n}
    (hu : ContinuousAt u b) (hv : ContinuousAt v b)
    (hf : Family f (u b) (x + v b)) :
    Family (fun a w => f (u a) (w + v a)) b x := by
  have hc : ContinuousAt (fun z : Q × R n => (u z.1, z.2 + v z.1)) (b, x) :=
    (hu.comp continuousAt_fst).prodMk_nhds (continuousAt_snd.add (hv.comp continuousAt_fst))
  constructor
  · filter_upwards [hc.eventually hf.reg] with z hz
    exact hz.comp z.2 (contDiffAt_id.add contDiffAt_const)
  · intro j
    have hj : ContinuousAt (fun z : Q × R n => iteratedFDeriv ℝ j (f (u z.1)) (z.2 + v z.1)) (b, x) :=
      (hf.joint j).tendsto.comp hc.tendsto
    refine hj.congr (Filter.Eventually.of_forall fun z => ?_)
    exact (iteratedFDeriv_comp_add_right (f := f (u z.1)) j (v z.1) z.2).symm

/-! ### 3. Local diffeomorphism invariance of `OmegaInvLoc` and `phiSig` -/

/-- `jet k (f ∘ ψ) x ∈ OmegaInvLoc S` whenever `ψ` is a local diffeomorphism around `x`
and `f` is smooth near `ψ x` with `jet k f (ψ x) ∈ OmegaInvLoc S`. -/
lemma jet_comp_mem_omegaInvLoc {η : Sig q} {S : MachineSig (n := n) η k}
    {f : R n → R q} {ψ : OpenPartialHomeomorph (R n) (R n)} {x : R n}
    (hx : x ∈ ψ.source)
    (hψ : ContDiffOn ℝ ∞ ψ ψ.source) (hψi : ContDiffOn ℝ ∞ ψ.symm ψ.target)
    (hf : ContDiffAt ℝ ∞ f (ψ x))
    (hreg : jet k f (ψ x) ∈ OmegaInvLoc S) :
    jet k (f ∘ ψ) x ∈ OmegaInvLoc S := by
  rcases hreg with ⟨φ, hφ0src, hφ0val, hφ, hφi, hdom⟩
  -- Build explicit translation `OpenPartialHomeomorph`s with definitional inverses `u ↦ u - a`!
  let mkShift : R n → OpenPartialHomeomorph (R n) (R n) := fun a =>
    (Homeomorph.mk ⟨fun u => u + a, fun u => u - a, fun u => add_sub_cancel_right u a,
      fun u => sub_add_cancel u a⟩ (continuous_id.add continuous_const)
      (continuous_id.sub continuous_const)).toOpenPartialHomeomorph
  let τx : OpenPartialHomeomorph (R n) (R n) := mkShift x
  let τy : OpenPartialHomeomorph (R n) (R n) := mkShift (ψ x)
  let θ : OpenPartialHomeomorph (R n) (R n) := (τx.trans (ψ.trans τy.symm)).trans φ
  have hθ0src : (0 : R n) ∈ θ.source := by
    simp [θ, τx, τy, mkShift, hx, hφ0src]
  have hθ0val : θ 0 = 0 := by
    simp [θ, τx, τy, mkShift, hφ0val]
  have hθ_sm : ContDiffOn ℝ ∞ θ θ.source := by
    intro w hw
    have h1 : ContDiffAt ℝ ∞ τx w := (contDiff_id.add contDiff_const).contDiffAt
    have h2 : ContDiffAt ℝ ∞ ψ (τx w) :=
      (hψ (τx w) hw.1.2.1).contDiffAt (ψ.open_source.mem_nhds hw.1.2.1)
    have h3 : ContDiffAt ℝ ∞ τy.symm (ψ (τx w)) := (contDiff_id.sub contDiff_const).contDiffAt
    have h4 : ContDiffAt ℝ ∞ φ (τy.symm (ψ (τx w))) :=
      (hφ _ hw.2).contDiffAt (φ.open_source.mem_nhds hw.2)
    exact (h4.comp w (h3.comp w (h2.comp w h1))).contDiffWithinAt
  have hθi_sm : ContDiffOn ℝ ∞ θ.symm θ.target := by
    intro w hw
    have hθi_eq : (θ.symm : R n → R n) = fun u => τx.symm (ψ.symm (τy (φ.symm u))) := rfl
    rw [hθi_eq]
    have hwφ : w ∈ φ.target := hw.1
    have hψw : τy (φ.symm w) ∈ ψ.target := hw.2.1.2
    have h1 : ContDiffAt ℝ ∞ φ.symm w := (hφi w hwφ).contDiffAt (φ.open_target.mem_nhds hwφ)
    have h2 : ContDiffAt ℝ ∞ τy (φ.symm w) := (contDiff_id.add contDiff_const).contDiffAt
    have h3 : ContDiffAt ℝ ∞ ψ.symm (τy (φ.symm w)) :=
      (hψi _ hψw).contDiffAt (ψ.open_target.mem_nhds hψw)
    have h4 : ContDiffAt ℝ ∞ τx.symm (ψ.symm (τy (φ.symm w))) := (contDiff_id.sub contDiff_const).contDiffAt
    exact (h4.comp w (h3.comp w (h2.comp w h1))).contDiffWithinAt
  refine ⟨θ, hθ0src, hθ0val, hθ_sm, hθi_sm, ?_⟩
  -- Compute `jetComp (jet k (f ∘ ψ) x) (jet k θ.symm 0) = jetComp (jet k f (ψ x)) (jet k φ.symm 0)`!
  have hθi_0 : θ.symm 0 = 0 := by
    simpa [hθ0val] using θ.left_inv hθ0src
  have h0_θt : (0 : R n) ∈ θ.target := by
    simpa [hθ0val] using θ.map_source hθ0src
  have hθi_at0 : ContDiffAt ℝ ∞ θ.symm 0 :=
    (hθi_sm 0 h0_θt).contDiffAt (θ.open_target.mem_nhds h0_θt)
  have hφi_0 : φ.symm 0 = 0 := by
    simpa [hφ0val] using φ.left_inv hφ0src
  have h0_φt : (0 : R n) ∈ φ.target := by
    simpa [hφ0val] using φ.map_source hφ0src
  have hφi_at0 : ContDiffAt ℝ ∞ φ.symm 0 :=
    (hφi 0 h0_φt).contDiffAt (φ.open_target.mem_nhds h0_φt)
  have hψ_atx : ContDiffAt ℝ ∞ ψ x := (hψ x hx).contDiffAt (ψ.open_source.mem_nhds hx)
  have hfψ_atx : ContDiffAt ℝ ∞ (f ∘ ψ) x := hf.comp x hψ_atx
  -- Express both sides via `jetComp_eq_jet_comp` with translations!
  let g1 : R n → R q := fun w => (f ∘ ψ) (w + x)
  let g2 : R n → R q := fun w => f (w + ψ x)
  have hg1_at0 : ContDiffAt ℝ ∞ g1 (θ.symm 0) := by
    rw [hθi_0]
    have hfx0 : ContDiffAt ℝ ∞ (f ∘ ψ) (0 + x) := by simpa using hfψ_atx
    exact hfx0.comp (f := fun w : R n => w + x) (0 : R n) (contDiffAt_id.add contDiffAt_const)
  have hg2_at0 : ContDiffAt ℝ ∞ g2 (φ.symm 0) := by
    rw [hφi_0]
    have hfy0 : ContDiffAt ℝ ∞ f (0 + ψ x) := by simpa using hf
    exact hfy0.comp (f := fun w : R n => w + ψ x) (0 : R n) (contDiffAt_id.add contDiffAt_const)
  have hjet_g1 : jet k g1 (θ.symm 0) = jet k (f ∘ ψ) x := by
    rw [hθi_0]
    funext i
    simpa [g1, jet] using iteratedFDeriv_comp_add_right (f := f ∘ ψ) i.val x 0
  have hjet_g2 : jet k g2 (φ.symm 0) = jet k f (ψ x) := by
    rw [hφi_0]
    funext i
    simpa [g2, jet] using iteratedFDeriv_comp_add_right (f := f) i.val (ψ x) 0
  have hcomp_eq : (g1 ∘ θ.symm) =ᶠ[𝓝 (0 : R n)] (g2 ∘ φ.symm) := by
    filter_upwards [θ.open_target.mem_nhds h0_θt] with u hu
    have hψu : τy (φ.symm u) ∈ ψ.target := hu.2.1.2
    simp only [Function.comp_apply, g1, g2, θ, τx, τy, mkShift]
    change f (ψ ((ψ.symm (φ.symm u + ψ x) - x) + x)) = f (φ.symm u + ψ x)
    rw [sub_add_cancel]
    have hmem : φ.symm u + ψ x ∈ ψ.target := hψu
    rw [ψ.right_inv hmem]
  have hjet_eq : jet k (g1 ∘ θ.symm) 0 = jet k (g2 ∘ φ.symm) 0 := by
    funext i
    exact (hcomp_eq.iteratedFDeriv ℝ i.val).eq_of_nhds
  rw [← hjet_g1, jetComp_eq_jet_comp hg1_at0 hθi_at0, hjet_eq,
      ← jetComp_eq_jet_comp hg2_at0 hφi_at0, hjet_g2]
  exact hdom

/-- Chain rule for `phiSig` under smooth precomposition `f ∘ ψ`. -/
lemma phiSig_comp {η : Sig q} {f : R n → R q} {ψ : R n → R n} {x : R n}
    (hf : DifferentiableAt ℝ f (ψ x)) (hψ : DifferentiableAt ℝ ψ x) (i j : Fin n) :
    phiSig η (f ∘ ψ) x i j =
      ∑ a : Fin n, ∑ b : Fin n,
        fderiv ℝ ψ x (basisVector i) a * fderiv ℝ ψ x (basisVector j) b *
          phiSig η f (ψ x) a b := by
  have hcomp := fderiv_comp x hf hψ
  have hexp (u : Fin n) :
      fderiv ℝ (f ∘ ψ) x (basisVector u) =
        ∑ a : Fin n, fderiv ℝ ψ x (basisVector u) a • fderiv ℝ f (ψ x) (basisVector a) := by
    rw [hcomp, ContinuousLinearMap.comp_apply]
    have hv : fderiv ℝ ψ x (basisVector u) =
        ∑ a : Fin n, fderiv ℝ ψ x (basisVector u) a • basisVector a := by
      funext k
      simp [basisVector, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => map_smul _ _ _
  have hcoord (u : Fin n) (r : Fin q) :
      fderiv ℝ (f ∘ ψ) x (basisVector u) r =
        ∑ a : Fin n, fderiv ℝ ψ x (basisVector u) a * fderiv ℝ f (ψ x) (basisVector a) r := by
    rw [hexp u]
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  unfold phiSig
  simp_rw [hcoord, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => by ring

/-- Explicit coordinate formula for a submersion metric `IsSubmersionMetricRn hn g`. -/
lemma submersionMetricRn_coord {hn : 0 < n} {g : Tensors n (R n)}
    (hg : IsSubmersionMetricRn hn g) :
    ∃ g₀ : Tensors (n - 1) (R (n - 1)),
      ∀ x (i j : Fin n),
        g (reflChart n) x i j =
          if hi : i.val + 1 < n then
            if hj : j.val + 1 < n then
              g₀ (reflChart (n - 1)) (fun a : Fin (n - 1) => x ⟨a.val, by omega⟩)
                ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
            else 0
          else 0 := by
  rcases hg with ⟨g₀, _, hsame⟩
  refine ⟨g₀, fun x i j => ?_⟩
  have h1 := hsame (reflChart n) (x := x) trivial
  have h2 := congrFun (congrFun h1 i) j
  rw [h2]
  let πL : R n →L[ℝ] R (n - 1) :=
    ContinuousLinearMap.pi fun a : Fin (n - 1) => coordProj ⟨a.val, by omega⟩
  have hfd : fderiv ℝ ((reflChart (n - 1)).val ∘ (fun y : R n => fun a : Fin (n - 1) => y ⟨a.val, by omega⟩) ∘
      (reflChart n).val.symm) x = πL := by
    change fderiv ℝ (πL : R n → R (n - 1)) x = πL
    exact πL.fderiv
  have hD (u : Fin n) (a : Fin (n - 1)) :
      πL (basisVector u) a = if u.val = a.val then 1 else 0 := by
    simp only [πL, coordProj, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, basisVector, Pi.single_apply]
    by_cases h : a.val = u.val
    · have hf : (⟨a.val, by omega⟩ : Fin n) = u := Fin.ext h
      simp [hf, h.symm]
    · have hf : (⟨a.val, by omega⟩ : Fin n) ≠ u := fun heq => h (congrArg Fin.val heq)
      simp [hf, Ne.symm h]
  simp only [pullbackTensor]
  change ∑ a : Fin (n - 1), ∑ b : Fin (n - 1),
    fderiv ℝ ((reflChart (n - 1)).val ∘ (fun y : R n => fun a : Fin (n - 1) => y ⟨a.val, by omega⟩) ∘
      (reflChart n).val.symm) x (basisVector i) a *
    fderiv ℝ ((reflChart (n - 1)).val ∘ (fun y : R n => fun a : Fin (n - 1) => y ⟨a.val, by omega⟩) ∘
      (reflChart n).val.symm) x (basisVector j) b *
    g₀ (reflChart (n - 1)) (fun a : Fin (n - 1) => x ⟨a.val, by omega⟩) a b = _
  rw [hfd]
  simp_rw [hD]
  split_ifs with hi hj
  · rw [Finset.sum_eq_single (⟨i.val, by omega⟩ : Fin (n - 1))]
    · rw [Finset.sum_eq_single (⟨j.val, by omega⟩ : Fin (n - 1))]
      · simp
      · intro b _ hb
        have hne : j.val ≠ b.val := fun h => hb (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha
      have hne : i.val ≠ a.val := fun h => ha (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    have hne : j.val ≠ b.val := by omega
    simp [hne]
  · refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    have hne : i.val ≠ a.val := by omega
    simp [hne]

/-- Any smooth map `ψ : R n → R n` preserving all coordinates `i` with `i.val + 1 < n`
preserves solutions of BOTH isotropic (`g = 0`) and submersion (`IsSubmersionMetricRn hn g`) metrics! -/
lemma phiSig_comp_fiberwise {hn : 0 < n} {η : Sig q} {g : Tensors n (R n)}
    (hg : same g (zeroTensor n (R n)) ∨ IsSubmersionMetricRn hn g)
    {f : R n → R q} {ψ : R n → R n} {x : R n}
    (hψ_fib : ∀ y (i : Fin n), i.val + 1 < n → ψ y i = y i)
    (hf : DifferentiableAt ℝ f (ψ x)) (hψ : DifferentiableAt ℝ ψ x)
    (hsol : phiSig η f (ψ x) = g (reflChart n) (ψ x)) :
    phiSig η (f ∘ ψ) x = g (reflChart n) x := by
  funext i j
  rw [phiSig_comp hf hψ i j, hsol]
  rcases hg with hzero | hsub
  · have hz (y : R n) (a b : Fin n) : g (reflChart n) y a b = 0 := by
      have h1 := hzero (reflChart n) (x := y) trivial
      simpa [zeroTensor] using congrFun (congrFun h1 a) b
    simp [hz]
  · rcases submersionMetricRn_coord hsub with ⟨g₀, hg₀⟩
    -- Compute `fderiv ℝ ψ x (basisVector u) a` for `a.val + 1 < n`!
    have hDfib (u a : Fin n) (ha : a.val + 1 < n) :
        fderiv ℝ ψ x (basisVector u) a = if a = u then 1 else 0 := by
      have hcoord : (fun y => ψ y a) = (coordProj a : R n → ℝ) := funext fun y => hψ_fib y a ha
      have h1 : fderiv ℝ (fun y => ψ y a) x = coordProj a := by
        rw [hcoord]; exact (coordProj a).fderiv
      have h2 : fderiv ℝ (fun y => ψ y a) x = (coordProj a).comp (fderiv ℝ ψ x) := by
        have hcomp := fderiv_comp (g := (coordProj a : R n → ℝ)) x (coordProj a).differentiableAt hψ
        change fderiv ℝ (fun y => ψ y a) x = (fderiv ℝ (coordProj a : R n → ℝ) (ψ x)).comp (fderiv ℝ ψ x) at hcomp
        rw [hcomp, (coordProj a).fderiv]
      have h3 := congrArg (fun L => L (basisVector u)) (h2.symm.trans h1)
      simpa [coordProj, basisVector, Pi.single_apply] using h3
    have hπeq : (fun a : Fin (n - 1) => ψ x ⟨a.val, by omega⟩) =
        (fun a : Fin (n - 1) => x ⟨a.val, by omega⟩) := by
      funext a
      exact hψ_fib x ⟨a.val, by omega⟩ (by change a.val + 1 < n; have := a.isLt; omega)
    simp_rw [hg₀]
    simp_rw [hπeq]
    split_ifs with hi hj
    · rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp [hi, hj, hDfib i i hi, hDfib j j hj]
        · intro b _ hb
          by_cases hbn : b.val + 1 < n
          · simp [hDfib j b hbn, hb]
          · simp [hbn]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => ?_
        by_cases han : a.val + 1 < n
        · simp [hDfib i a han, ha]
        · simp [han]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases hbn : b.val + 1 < n
      · have hne : b ≠ j := fun h => hj (h ▸ hbn)
        simp [hDfib j b hbn, hne]
      · simp [hbn]
    · refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases han : a.val + 1 < n
      · have hne : a ≠ i := fun h => hi (h ▸ han)
        simp [hDfib i a han, hne]
      · simp [han]

/-! ### 4. Coordinate projections, slice cubes, and box neighborhoods -/

/-- Project onto the first `m` coordinates (setting coordinates `≥ m` to `0`). -/
def projCoord (m : ℕ) (x : R n) : R n :=
  fun i => if i.val < m then x i else 0

/-- Continuous retraction of `R n` onto the compact cube `stdCube n m`. -/
def clampCube (n m : ℕ) (x : R n) : R n :=
  fun i => if i.val < m then max 0 (min 1 (x i)) else 0

lemma clampCube_mem (m : ℕ) (x : R n) : clampCube n m x ∈ stdCube n m := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · simp only [clampCube, hi, ↓reduceIte, Set.mem_Icc]
    exact ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
  · simp only [clampCube, show ¬ i.val < m by omega, ↓reduceIte]

lemma clampCube_eq_of_mem {m : ℕ} {x : R n} (hx : x ∈ stdCube n m) : clampCube n m x = x := by
  funext i
  by_cases hi : i.val < m
  · have hcc := hx.1 i hi
    simp [clampCube, hi, min_eq_right hcc.2, max_eq_right hcc.1]
  · simp [clampCube, hi, hx.2 i (by omega)]

lemma clampCube_continuous (n m : ℕ) : Continuous (clampCube n m) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i.val < m
  · simp only [clampCube, hi, ↓reduceIte]
    exact continuous_const.max (continuous_const.min (continuous_apply i))
  · simp only [clampCube, hi, ↓reduceIte]
    exact continuous_const

lemma stdCube_isCompact (n m : ℕ) : IsCompact (stdCube n m) := by
  have heq : stdCube n m = Set.pi Set.univ (fun i : Fin n => if i.val < m then Icc (0 : ℝ) 1 else {0}) := by
    ext x
    simp only [stdCube, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro ⟨h1, h2⟩ i
      split_ifs with hi
      · exact h1 i hi
      · exact h2 i (by omega)
    · intro h
      refine ⟨fun i hi => by simpa [hi] using h i, fun i hi => by simpa [show ¬ i.val < m by omega] using h i⟩
  rw [heq]
  refine isCompact_univ_pi fun i => ?_
  split_ifs
  · exact isCompact_Icc
  · exact isCompact_singleton

/-- The `l`-dimensional slice `{y_0, ..., y_{k-l-1}} × [0, 1]^l × {0}^{n-k}`. -/
def sliceCube (n k l : ℕ) (y : R n) : Set (R n) :=
  {x : R n | (∀ i : Fin n, i.val < k - l → x i = y i) ∧
             (∀ i : Fin n, k - l ≤ i.val → i.val < k → x i ∈ Icc (0 : ℝ) 1) ∧
             (∀ i : Fin n, k ≤ i.val → x i = 0)}

/-- Open `r`-neighborhood of `sliceCube n k l y` in the sup-norm on `R n`. -/
def boxNbhd (n k l : ℕ) (r : ℝ) (y : R n) : Set (R n) :=
  {x : R n | (∀ i : Fin n, i.val < k - l → |x i - y i| < r) ∧
             (∀ i : Fin n, k - l ≤ i.val → i.val < k → x i ∈ Ioo (-r) (1 + r)) ∧
             (∀ i : Fin n, k ≤ i.val → |x i| < r)}

/-- Closed `r`-neighborhood of `sliceCube n k l y` in the sup-norm on `R n`. -/
def closedBoxNbhd (n k l : ℕ) (r : ℝ) (y : R n) : Set (R n) :=
  {x : R n | (∀ i : Fin n, i.val < k - l → |x i - y i| ≤ r) ∧
             (∀ i : Fin n, k - l ≤ i.val → i.val < k → x i ∈ Icc (-r) (1 + r)) ∧
             (∀ i : Fin n, k ≤ i.val → |x i| ≤ r)}

lemma sliceCube_isCompact (n k l : ℕ) (y : R n) : IsCompact (sliceCube n k l y) := by
  have heq : sliceCube n k l y = Set.pi Set.univ
      (fun i : Fin n => if i.val < k - l then {y i} else if i.val < k then Icc (0 : ℝ) 1 else {0}) := by
    ext x
    simp only [sliceCube, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro ⟨h1, h2, h3⟩ i
      split_ifs with hi1 hi2
      · exact h1 i hi1
      · exact h2 i (by omega) hi2
      · exact h3 i (by omega)
    · intro h
      refine ⟨fun i hi => by simpa [hi] using h i,
              fun i h1 h2 => by simpa [show ¬ i.val < k - l by omega, h2] using h i,
              fun i hi => by simpa [show ¬ i.val < k - l by omega, show ¬ i.val < k by omega] using h i⟩
  rw [heq]
  refine isCompact_univ_pi fun i => ?_
  split_ifs
  · exact isCompact_singleton
  · exact isCompact_Icc
  · exact isCompact_singleton

lemma closedBoxNbhd_isCompact (n k l : ℕ) (r : ℝ) (y : R n) :
    IsCompact (closedBoxNbhd n k l r y) := by
  have heq : closedBoxNbhd n k l r y = Set.pi Set.univ
      (fun i : Fin n => if i.val < k - l then Icc (y i - r) (y i + r)
        else if i.val < k then Icc (-r) (1 + r) else Icc (-r) r) := by
    ext x
    simp only [closedBoxNbhd, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro ⟨h1, h2, h3⟩ i
      split_ifs with hi1 hi2
      · have := abs_le.mp (h1 i hi1); constructor <;> linarith
      · exact h2 i (by omega) hi2
      · exact abs_le.mp (h3 i (by omega))
    · intro h
      refine ⟨fun i hi => ?_, fun i h1 h2 => ?_, fun i hi => ?_⟩
      · have h' := h i; simp only [hi, ↓reduceIte, mem_Icc] at h'
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have h' := h i; simp only [show ¬ i.val < k - l by omega, h2, ↓reduceIte] at h'; exact h'
      · have h' := h i; simp only [show ¬ i.val < k - l by omega, show ¬ i.val < k by omega, ↓reduceIte] at h'
        exact abs_le.mpr h'
  rw [heq]
  refine isCompact_univ_pi fun i => ?_
  split_ifs <;> exact isCompact_Icc

lemma boxNbhd_isOpen (n k l : ℕ) (r : ℝ) (y : R n) : IsOpen (boxNbhd n k l r y) := by
  have heq : boxNbhd n k l r y = Set.pi Set.univ
      (fun i : Fin n => if i.val < k - l then Ioo (y i - r) (y i + r)
        else if i.val < k then Ioo (-r) (1 + r) else Ioo (-r) r) := by
    ext x
    simp only [boxNbhd, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro ⟨h1, h2, h3⟩ i
      split_ifs with hi1 hi2
      · have := abs_lt.mp (h1 i hi1); constructor <;> linarith
      · exact h2 i (by omega) hi2
      · exact abs_lt.mp (h3 i (by omega))
    · intro h
      refine ⟨fun i hi => ?_, fun i h1 h2 => ?_, fun i hi => ?_⟩
      · have h' := h i; simp only [hi, ↓reduceIte, mem_Ioo] at h'
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      · have h' := h i; simp only [show ¬ i.val < k - l by omega, h2, ↓reduceIte] at h'; exact h'
      · have h' := h i; simp only [show ¬ i.val < k - l by omega, show ¬ i.val < k by omega, ↓reduceIte] at h'
        exact abs_lt.mpr h'
  rw [heq]
  refine isOpen_set_pi finite_univ fun i _ => ?_
  split_ifs <;> exact isOpen_Ioo

lemma sliceCube_subset_boxNbhd {l : ℕ} {r : ℝ} (hr : 0 < r) (y : R n) :
    sliceCube n k l y ⊆ boxNbhd n k l r y := by
  intro x ⟨h1, h2, h3⟩
  refine ⟨fun i hi => by rw [h1 i hi, sub_self, abs_zero]; exact hr,
          fun i hlo hhi => ⟨by linarith [(h2 i hlo hhi).1], by linarith [(h2 i hlo hhi).2]⟩,
          fun i hi => by rw [h3 i hi, abs_zero]; exact hr⟩

lemma boxNbhd_mono {l : ℕ} {r₁ r₂ : ℝ} (hle : r₁ ≤ r₂) (y : R n) :
    boxNbhd n k l r₁ y ⊆ boxNbhd n k l r₂ y := fun _ ⟨h1, h2, h3⟩ =>
  ⟨fun i hi => lt_of_lt_of_le (h1 i hi) hle,
   fun i hlo hhi => ⟨by linarith [(h2 i hlo hhi).1], by linarith [(h2 i hlo hhi).2]⟩,
   fun i hi => lt_of_lt_of_le (h3 i hi) hle⟩

lemma closedBoxNbhd_subset_boxNbhd {l : ℕ} {r₁ r₂ : ℝ} (hlt : r₁ < r₂) (y : R n) :
    closedBoxNbhd n k l r₁ y ⊆ boxNbhd n k l r₂ y := fun _ ⟨h1, h2, h3⟩ =>
  ⟨fun i hi => lt_of_le_of_lt (h1 i hi) hlt,
   fun i hlo hhi => ⟨by linarith [(h2 i hlo hhi).1], by linarith [(h2 i hlo hhi).2]⟩,
   fun i hi => lt_of_le_of_lt (h3 i hi) hlt⟩

lemma boxNbhd_subset_closedBoxNbhd {l : ℕ} {r : ℝ} (y : R n) :
    boxNbhd n k l r y ⊆ closedBoxNbhd n k l r y := fun _ ⟨h1, h2, h3⟩ =>
  ⟨fun i hi => le_of_lt (h1 i hi),
   fun i hlo hhi => ⟨le_of_lt (h2 i hlo hhi).1, le_of_lt (h2 i hlo hhi).2⟩,
   fun i hi => le_of_lt (h3 i hi)⟩

lemma boxNbhd_add_eq {l : ℕ} {r : ℝ} {p w : R n}
    (hp : p ∈ stdCube n (k - l)) :
    w + p ∈ boxNbhd n k l r p ↔ w ∈ boxNbhd n k l r 0 := by
  simp only [boxNbhd, mem_ofPred_eq, Pi.add_apply, Pi.zero_apply, sub_zero]
  constructor
  · intro ⟨h1, h2, h3⟩
    refine ⟨fun i hi => by simpa using h1 i hi,
            fun i hlo hhi => by simpa [hp.2 i hlo] using h2 i hlo hhi,
            fun i hi => by simpa [hp.2 i (by omega)] using h3 i hi⟩
  · intro ⟨h1, h2, h3⟩
    refine ⟨fun i hi => by simpa using h1 i hi,
            fun i hlo hhi => by simpa [hp.2 i hlo] using h2 i hlo hhi,
            fun i hi => by simpa [hp.2 i (by omega)] using h3 i hi⟩

lemma exists_boxNbhd_subset_open {l : ℕ} {W : Set (R n)}
    (hW : IsOpen W) (hKW : sliceCube n k l 0 ⊆ W) :
    ∃ ρ > 0, boxNbhd n k l ρ 0 ⊆ W := by
  have hKc : IsCompact (sliceCube n k l 0) := sliceCube_isCompact n k l 0
  have hne : (sliceCube n k l 0).Nonempty := ⟨0, ⟨fun _ _ => rfl, fun _ _ _ => ⟨le_rfl, zero_le_one⟩, fun _ _ => rfl⟩⟩
  obtain ⟨ρ, hρ, hthick⟩ := hKc.exists_thickening_subset_open hW hKW
  refine ⟨ρ, hρ, fun x hx => hthick ?_⟩
  rw [Metric.mem_thickening_iff]
  let u : R n := fun i => if i.val < k - l then 0 else if i.val < k then max 0 (min 1 (x i)) else 0
  refine ⟨u, ⟨fun i hi => by simp [u, hi], fun i hlo hhi => ?_, fun i hi => by simp [u, show ¬ i.val < k - l by omega, show ¬ i.val < k by omega]⟩, ?_⟩
  · simp only [u, show ¬ i.val < k - l by omega, hhi, ↓reduceIte, mem_Icc]
    exact ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
  · rw [dist_pi_lt_iff hρ]
    intro i
    rw [Real.dist_eq]
    by_cases h1 : i.val < k - l
    · simpa [u, h1] using hx.1 i h1
    · by_cases h2 : i.val < k
      · simp only [u, h1, h2, ↓reduceIte]
        have hxi := hx.2.1 i (by omega) h2
        rw [abs_lt]
        by_cases hx0 : x i ≤ 0
        · rw [min_eq_right (by linarith), max_eq_left hx0]
          exact ⟨by linarith [hxi.1], by linarith⟩
        · push Not at hx0
          by_cases hx1 : x i ≤ 1
          · rw [min_eq_right hx1, max_eq_right (le_of_lt hx0), sub_self]
            exact ⟨by linarith, hρ⟩
          · push Not at hx1
            rw [min_eq_left (le_of_lt hx1), max_eq_right zero_le_one]
            exact ⟨by linarith, by linarith [hxi.2]⟩
      · simpa [u, h1, h2] using hx.2.2 i (by omega)

lemma boxNbhd_zero_eq_ball {r : ℝ} (hr : 0 < r) {y : R n} (hy : y ∈ stdCube n k) :
    boxNbhd n k 0 r y = Metric.ball y r := by
  ext x
  simp only [boxNbhd, Nat.sub_zero, mem_ofPred_eq, Metric.mem_ball, dist_pi_lt_iff hr, Real.dist_eq]
  constructor
  · intro ⟨h1, _, h3⟩ i
    by_cases hi : i.val < k
    · exact h1 i hi
    · rw [hy.2 i (by omega), sub_zero]
      exact h3 i (by omega)
  · intro h
    refine ⟨fun i _ => h i, fun _ h1 h2 => by omega, fun i hi => ?_⟩
    have := h i
    rwa [hy.2 i hi, sub_zero] at this

/-! ### 5. Smooth cutoff on `stdCube n k` -/

lemma exists_smooth_cutoff_on_cube (n k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ χ : R n → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ x ∈ boxNbhd n k k (r / 2) 0, χ x = 1) ∧
      (∀ x, x ∉ boxNbhd n k k (3 * r / 4) 0 → χ x = 0) := by
  let b0 : ContDiffBump (0 : ℝ) := ⟨r / 2, 3 * r / 4, by linarith, by linarith⟩
  let b1 : ContDiffBump ((1 : ℝ) / 2) := ⟨1 / 2 + r / 2, 1 / 2 + 3 * r / 4, by linarith, by linarith⟩
  let χ : R n → ℝ := fun x => ∏ i : Fin n, if i.val < k then b1 (x i) else b0 (x i)
  refine ⟨χ, ?_, ?_, ?_⟩
  · have hprod : ∀ s : Finset (Fin n), ContDiff ℝ ∞ (fun x : R n => ∏ i ∈ s, if i.val < k then b1 (x i) else b0 (x i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : R n => (1 : ℝ)))
      | insert a t ha ih =>
        have hstep : (fun x : R n => ∏ i ∈ insert a t, if i.val < k then b1 (x i) else b0 (x i)) =
            fun x => (if a.val < k then b1 (x a) else b0 (x a)) *
              ∏ i ∈ t, if i.val < k then b1 (x i) else b0 (x i) :=
          funext fun x => Finset.prod_insert ha
        rw [hstep]
        refine ContDiff.mul ?_ ih
        by_cases hi : a.val < k
        · simp only [hi, ↓reduceIte]
          exact b1.contDiff.comp (coordProj a).contDiff
        · simp only [hi, ↓reduceIte]
          exact b0.contDiff.comp (coordProj a).contDiff
    exact hprod Finset.univ
  · intro x hx
    refine Finset.prod_eq_one fun i _ => ?_
    by_cases hi : i.val < k
    · simp only [hi, ↓reduceIte]
      apply b1.one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      have hxi := hx.2.1 i (by omega) hi
      dsimp only [b1]
      exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
    · simp only [hi, ↓reduceIte]
      apply b0.one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact le_of_lt (hx.2.2 i (by omega))
  · intro x hnx
    have hex : ∃ i : Fin n, (if i.val < k then b1 (x i) else b0 (x i)) = 0 := by
      by_contra hall
      push Not at hall
      apply hnx
      refine ⟨fun i hi => by omega, fun i _ hi => ?_, fun i hi => ?_⟩
      · have hne : b1 (x i) ≠ 0 := by simpa [hi] using hall i
        have hmem : x i ∈ Function.support b1 := hne
        rw [b1.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at hmem
        dsimp only [b1] at hmem
        exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      · have hne : b0 (x i) ≠ 0 := by simpa [show ¬ i.val < k by omega] using hall i
        have hmem : x i ∈ Function.support b0 := hne
        rw [b0.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
        exact hmem
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi

end Helpers

/-! ### 6. Main Theorem 3C-1: `HolonomicRApproximation` -/

section HolonomicApprox

/-- Inductive invariant: fiberwise holonomic solution family over `stdCube n (k - l)`
defined on `boxNbhd n k l r y` and within `ε_acc` of `F.sec x x` on `stdCube n k`. -/
def FiberHolonomic {n q r_jet : ℕ} {η : Sig q} (S : MachineSig (n := n) η r_jet)
    (g : Tensors n (R n)) (k : ℕ) (F : LocalSolutionFamily S g (stdCube n k))
    (l : ℕ) (ε_acc : ℝ) : Prop :=
  ∃ (r : ℝ) (sec : R n → R n → R q),
    0 < r ∧
    (∀ y ∈ stdCube n (k - l), ∀ x ∈ boxNbhd n k l r y, Family sec y x) ∧
    (∀ y ∈ stdCube n (k - l), SolvesSig η (boxNbhd n k l r y) g (sec y)) ∧
    (∀ y ∈ stdCube n (k - l), RegularInv S (boxNbhd n k l r y) (sec y)) ∧
    (∀ x ∈ stdCube n k, ‖sec (projCoord (k - l) x) x - F.sec x x‖ < ε_acc)

/-- Base case `l = 0`: `F` itself satisfies `FiberHolonomic`. -/
lemma fiberHolonomic_zero {n q r_jet : ℕ} {η : Sig q} {S : MachineSig (n := n) η r_jet}
    {g : Tensors n (R n)} {k : ℕ} (F : LocalSolutionFamily S g (stdCube n k))
    {ε_acc : ℝ} (hε : 0 < ε_acc) :
    FiberHolonomic S g k F 0 ε_acc := by
  refine ⟨F.radius, F.sec, F.radius_pos, ?_, ?_, ?_, ?_⟩
  · intro y hy x hx
    rw [Nat.sub_zero] at hy
    rw [boxNbhd_zero_eq_ball F.radius_pos hy] at hx
    exact F.smooth_family y hy x hx
  · intro y hy
    rw [Nat.sub_zero] at hy
    rw [boxNbhd_zero_eq_ball F.radius_pos hy]
    exact F.solves y hy
  · intro y hy
    rw [Nat.sub_zero] at hy
    rw [boxNbhd_zero_eq_ball F.radius_pos hy]
    exact F.regular y hy
  · intro x hx
    have hp : projCoord (k - 0) x = x := by
      funext i
      by_cases hi : i.val < k
      · simp [projCoord, hi]
      · simp [projCoord, hi, hx.2 i (by omega)]
    rw [hp, sub_self, norm_zero]
    exact hε

/-- Small-time uniform proximity of `Y (τ, p)` to `X p` on `R n` when `Y (0, p) = X p`
and `Y (τ, p) = X p` outside compact `D_fix ⊆ U_fix`. -/
lemma exists_small_time_uniform {n q : ℕ} {P : Type} [TopologicalSpace P] [CompactSpace P]
    {U_fix D_fix : Set (R n)} {X : P → R n → R q} {Y : Time × P → R n → R q}
    {ε_T : Time} {δ : ℝ}
    (hD_comp : IsCompact D_fix) (hDU : D_fix ⊆ U_fix) (hε_T_pos : 0 < ε_T) (hδ : 0 < δ)
    (hXmaps : Maps n U_fix X) (hYmaps : Maps n U_fix Y)
    (hY0 : ∀ p, Y (0, p) = X p) (hYoff : ∀ a, EqOn (Y a) (X a.2) D_fixᶜ) :
    ∃ τ_uc : ℝ, 0 < τ_uc ∧ τ_uc ≤ ε_T.val ∧
      ∀ (τ : Time), τ.val ≤ τ_uc → ∀ (p : P) (w : R n), ‖Y (τ, p) w - X p w‖ < δ := by
  let errFn : Time × (P × R n) → ℝ := fun a => ‖Y (a.1, a.2.1) a.2.2 - X a.2.1 a.2.2‖
  have hpt : ∀ q ∈ (Set.univ : Set P) ×ˢ D_fix,
      ∃ (δ_q : ℝ) (O_q : Set (P × R n)), 0 < δ_q ∧ IsOpen O_q ∧ q ∈ O_q ∧
        ∀ (τ : Time), τ.val < δ_q → ∀ q' ∈ O_q, errFn (τ, q') < δ := by
    rintro ⟨p, w⟩ ⟨_, hwD⟩
    have hwU : w ∈ U_fix := hDU hwD
    have hYc : ContinuousAt (fun z : (Time × P) × R n => Y z.1 z.2) ((0, p), w) :=
      (maps_rn_iff.mp hYmaps (0, p) w hwU).value
    have hXc : ContinuousAt (fun z : P × R n => X z.1 z.2) (p, w) :=
      (maps_rn_iff.mp hXmaps p w hwU).value
    have herr_at : ContinuousAt errFn (0, (p, w)) := by
      have hm1 : ContinuousAt (fun a : Time × (P × R n) => ((a.1, a.2.1), a.2.2)) (0, (p, w)) :=
        (continuousAt_fst.prodMk (continuousAt_fst.comp continuousAt_snd)).prodMk
          (continuousAt_snd.comp continuousAt_snd)
      have hm2 : ContinuousAt (fun a : Time × (P × R n) => (a.2.1, a.2.2)) (0, (p, w)) :=
        continuousAt_snd
      have h1 : ContinuousAt (fun a : Time × (P × R n) => Y (a.1, a.2.1) a.2.2) (0, (p, w)) :=
        hYc.tendsto.comp hm1.tendsto
      have h2 : ContinuousAt (fun a : Time × (P × R n) => X a.2.1 a.2.2) (0, (p, w)) :=
        hXc.tendsto.comp hm2.tendsto
      exact (h1.sub h2).norm
    have herr0 : errFn (0, (p, w)) < δ := by
      simp [errFn, hY0 p, hδ]
    have hev : ∀ᶠ a : Time × (P × R n) in 𝓝 (0, (p, w)), errFn a < δ :=
      herr_at.eventually (isOpen_Iio.mem_nhds herr0)
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev
    rcases hev with ⟨pT, hpT, pPW, hpPW, hbound⟩
    obtain ⟨U_T, hUTsub, hUTopen, h0UT⟩ := _root_.mem_nhds_iff.mp hpT
    obtain ⟨O_q, hOqsub, hOqopen, hqOq⟩ := _root_.mem_nhds_iff.mp hpPW
    rw [isOpen_induced_iff] at hUTopen
    rcases hUTopen with ⟨V_R, hVRopen, hVReq⟩
    have h0VR : (0 : ℝ) ∈ V_R := by
      have : (0 : Time) ∈ Subtype.val ⁻¹' V_R := by rwa [hVReq]
      exact this
    obtain ⟨δ_q, hδ_q, hball⟩ := Metric.isOpen_iff.mp hVRopen 0 h0VR
    refine ⟨δ_q, O_q, hδ_q, hOqopen, hqOq, fun τ hτ q' hq' => hbound ?_ (hOqsub hq')⟩
    apply hUTsub
    rw [← hVReq]
    change τ.val ∈ V_R
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg τ.property.1]
    exact hτ
  choose δ_q O_q hδ_q hOq_open hqOq hOq_bound using hpt
  have hcomp_PD : IsCompact ((Set.univ : Set P) ×ˢ D_fix) := isCompact_univ.prod hD_comp
  have hcover : (Set.univ : Set P) ×ˢ D_fix ⊆ ⋃ q : {q // q ∈ (Set.univ : Set P) ×ˢ D_fix}, O_q q.1 q.2 :=
    fun q hq => Set.mem_iUnion.mpr ⟨⟨q, hq⟩, hqOq q hq⟩
  obtain ⟨s, hs⟩ := hcomp_PD.elim_finite_subcover
    (fun q : {q // q ∈ (Set.univ : Set P) ×ˢ D_fix} => O_q q.1 q.2)
    (fun q => hOq_open q.1 q.2) hcover
  have hfold_props : ∀ t : Finset {q // q ∈ (Set.univ : Set P) ×ˢ D_fix},
      let v := t.fold min ε_T.val (fun q => δ_q q.1 q.2 / 2)
      0 < v ∧ v ≤ ε_T.val ∧ ∀ q ∈ t, v ≤ δ_q q.1 q.2 / 2 := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨hε_T_pos, le_rfl, fun q hq => by simp at hq⟩
    | insert a t ha ih =>
      rcases ih with ⟨hpos, hle, hmem⟩
      simp only [Finset.fold_insert ha]
      refine ⟨lt_min (by linarith [hδ_q a.1 a.2]) hpos, le_trans (min_le_right _ _) hle, fun q hq => ?_⟩
      rcases Finset.mem_insert.mp hq with rfl | hqt
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (hmem q hqt)
  rcases hfold_props s with ⟨hδ_all_pos, hδ_all_le_eps, hδ_all_le_mem⟩
  refine ⟨s.fold min ε_T.val (fun q => δ_q q.1 q.2 / 2), hδ_all_pos, hδ_all_le_eps, fun τ hτ p w => ?_⟩
  by_cases hwD : w ∈ D_fix
  · have hmem := hs (show (p, w) ∈ (Set.univ : Set P) ×ˢ D_fix from ⟨trivial, hwD⟩)
    simp only [Set.mem_iUnion] at hmem
    rcases hmem with ⟨q, hqs, hpw_Oq⟩
    have hlt : τ.val < δ_q q.1 q.2 :=
      lt_of_le_of_lt (hτ.trans (hδ_all_le_mem q hqs)) (by linarith [hδ_q q.1 q.2])
    exact hOq_bound q.1 q.2 τ hlt (p, w) hpw_Oq
  · rw [hYoff (τ, p) hwD, sub_self, norm_zero]
    exact hδ

/-- Periodic comb bump function `φ : R n → ℝ` along coordinate `idx` with amplitude `r₁ / 3`
and spacing `σ > 0`, equal to `r₁ / 3` on `((i + 3/8) σ, (i + 5/8) σ)` and `0` on `((i + 3/4) σ, (i + 5/4) σ)`. -/
lemma exists_periodic_comb_bump {n : ℕ} (N : ℕ) (idx : Fin n) {r₁ σ : ℝ} (hr₁ : 0 < r₁) (hσ : 0 < σ) :
    ∃ φ : R n → ℝ,
      ContDiff ℝ ∞ φ ∧
      (∀ x y : R n, x idx = y idx → φ x = φ y) ∧
      (∀ x, 0 ≤ φ x) ∧
      (∀ x, φ x ≤ r₁ / 3) ∧
      (∀ (x : R n) (i : Fin N), ((i.val : ℝ) + 3 / 8) * σ < x idx → x idx < ((i.val : ℝ) + 5 / 8) * σ →
        φ x = r₁ / 3) ∧
      (∀ (x : R n) (i : Fin N), ((i.val : ℝ) + 3 / 4) * σ < x idx → x idx < ((i.val : ℝ) + 5 / 4) * σ →
        φ x = 0) := by
  let ψ : ContDiffBump (0 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let φ : R n → ℝ := fun x =>
    (r₁ / 3) * ∑ i : Fin N, ψ ((x idx - ((i.val : ℝ) + 1 / 2) * σ) / σ)
  refine ⟨φ, ?_, fun x y hxy => by simp [φ, hxy], ?_, ?_, ?_, ?_⟩
  · refine contDiff_const.mul (ContDiff.sum fun i _ => ?_)
    have haff : ContDiff ℝ ∞ (fun x : R n => (x idx - ((i.val : ℝ) + 1 / 2) * σ) / σ) :=
      (((coordProj idx).contDiff).sub contDiff_const).div_const σ
    exact ψ.contDiff.comp haff
  · intro x
    exact mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ => ψ.nonneg)
  · intro x
    have hsum_le : ∑ i : Fin N, ψ ((x idx - ((i.val : ℝ) + 1 / 2) * σ) / σ) ≤ 1 := by
      by_cases hex : ∃ i₀ : Fin N, ψ ((x idx - ((i₀.val : ℝ) + 1 / 2) * σ) / σ) ≠ 0
      · rcases hex with ⟨i₀, hi₀⟩
        have hlt0 : |(x idx - ((i₀.val : ℝ) + 1 / 2) * σ) / σ| < 1 / 4 := by
          have hmem : (x idx - ((i₀.val : ℝ) + 1 / 2) * σ) / σ ∈ Function.support ψ := hi₀
          rw [ψ.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
          exact hmem
        have hzero : ∀ j : Fin N, j ≠ i₀ → ψ ((x idx - ((j.val : ℝ) + 1 / 2) * σ) / σ) = 0 := by
          intro j hj
          apply ψ.zero_of_le_dist
          rw [Real.dist_eq, sub_zero]
          have hdiff : 1 ≤ |(i₀.val : ℝ) - (j.val : ℝ)| := by
            rcases Nat.lt_or_gt.mp (Fin.val_ne_of_ne hj) with hlt | hgt
            · have hle : (j.val : ℝ) + 1 ≤ (i₀.val : ℝ) := by exact_mod_cast hlt
              rw [abs_of_nonneg (by linarith)]; linarith
            · have hle : (i₀.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hgt
              rw [abs_of_nonpos (by linarith)]; linarith
          have hsub : (x idx - ((j.val : ℝ) + 1 / 2) * σ) / σ -
              (x idx - ((i₀.val : ℝ) + 1 / 2) * σ) / σ = (i₀.val : ℝ) - (j.val : ℝ) := by
            field_simp [ne_of_gt hσ]; ring
          have hle1 : |(i₀.val : ℝ) - (j.val : ℝ)| ≤
              |(x idx - ((j.val : ℝ) + 1 / 2) * σ) / σ| + |(x idx - ((i₀.val : ℝ) + 1 / 2) * σ) / σ| := by
            have h0 := abs_add_le ((x idx - ((j.val : ℝ) + 1 / 2) * σ) / σ)
              (-((x idx - ((i₀.val : ℝ) + 1 / 2) * σ) / σ))
            rw [abs_neg, ← sub_eq_add_neg, hsub] at h0
            exact h0
          change 1 / 4 ≤ _
          linarith
        rw [Finset.sum_eq_single i₀ (fun j _ hj => hzero j hj) (fun h => absurd (Finset.mem_univ _) h)]
        exact ψ.le_one
      · push Not at hex
        rw [Finset.sum_eq_zero (fun i _ => hex i)]
        exact zero_le_one
    dsimp only [φ]
    nlinarith
  · intro x i hlo hhi
    have h1 : ψ ((x idx - ((i.val : ℝ) + 1 / 2) * σ) / σ) = 1 := by
      apply ψ.one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos hσ, div_le_iff₀ hσ]
      change |x idx - ((i.val : ℝ) + 1 / 2) * σ| ≤ (1 / 8) * σ
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hzero : ∀ j : Fin N, j ≠ i → ψ ((x idx - ((j.val : ℝ) + 1 / 2) * σ) / σ) = 0 := by
      intro j hj
      apply ψ.zero_of_le_dist
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hσ, le_div_iff₀ hσ]
      change (1 / 4) * σ ≤ |x idx - ((j.val : ℝ) + 1 / 2) * σ|
      rcases Nat.lt_or_gt.mp (Fin.val_ne_of_ne hj) with hlt | hgt
      · have hle : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hlt
        rw [abs_of_nonneg (by nlinarith)]; nlinarith
      · have hle : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hgt
        rw [abs_of_nonpos (by nlinarith)]; nlinarith
    simp only [φ]
    rw [Finset.sum_eq_single i (fun j _ hj => hzero j hj) (fun h => absurd (Finset.mem_univ _) h), h1, mul_one]
  · intro x i hlo hhi
    simp only [φ]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => ?_)
    apply ψ.zero_of_le_dist
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hσ, le_div_iff₀ hσ]
    change (1 / 4) * σ ≤ |x idx - ((j.val : ℝ) + 1 / 2) * σ|
    by_cases hle : j.val ≤ i.val
    · have hleR : (j.val : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hle
      rw [abs_of_nonneg (by nlinarith)]; nlinarith
    · have hgeR : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast (show i.val + 1 ≤ j.val by omega)
      rw [abs_of_nonpos (by nlinarith)]; nlinarith

/-- Inductive step `l → l + 1` (for `l < k < n`) via `liftsInvParam` and vertical shear gluing! -/
lemma fiberHolonomic_step {n q r_jet : ℕ} (hn : 0 < n) {η : Sig q}
    (S : MachineSig (n := n) η r_jet)
    {g : Tensors n (R n)} (hg : same g (zeroTensor n (R n)) ∨ IsSubmersionMetricRn hn g)
    {k l : ℕ} (hk : k < n) (hl : l < k)
    (F : LocalSolutionFamily S g (stdCube n k))
    {ε_acc ε_step : ℝ} (hε_step : 0 < ε_step)
    (hIH : FiberHolonomic S g k F l ε_acc) :
    FiberHolonomic S g k F (l + 1) (ε_acc + ε_step) := by
  classical
  rcases hIH with ⟨r, sec, hr, hfam, hsol, hreg, hdist⟩
  let m : ℕ := k - (l + 1)
  have hm_succ : k - l = m + 1 := by omega
  let idx : Fin n := ⟨m, by omega⟩
  let lastIdx : Fin n := ⟨n - 1, by omega⟩
  have hidx_ne_last : idx ≠ lastIdx := by
    intro h; have := congrArg Fin.val h; dsimp [idx, lastIdx] at this; omega
  -- Helper: insert coordinate `t` at `idx` into `z ∈ stdCube n m`
  let insCoord : R n → ℝ → R n := fun z t => Function.update z idx t
  have hins_mem : ∀ {z : R n} {t : ℝ}, z ∈ stdCube n m → t ∈ Icc (0 : ℝ) 1 →
      insCoord z t ∈ stdCube n (k - l) := by
    intro z t hz ht
    rw [hm_succ]
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · by_cases him : i = idx
      · subst him; simpa [insCoord] using ht
      · have hlt : i.val < m := by
          have hne : i.val ≠ m := fun h => him (Fin.ext h)
          omega
        simpa [insCoord, Function.update_of_ne him] using hz.1 i hlt
    · have him : i ≠ idx := fun h => by have := congrArg Fin.val h; dsimp [idx] at this; omega
      simpa [insCoord, Function.update_of_ne him] using hz.2 i (by omega)
  -- Step 1: Uniform continuity of `Function.uncurry sec` on compact `C_diag`!
  let C_diag : Set (R n × R n) :=
    {pu | pu.1 ∈ stdCube n (k - l) ∧ pu.2 - pu.1 ∈ closedBoxNbhd n k l (r / 2) 0}
  have hC_compact : IsCompact C_diag := by
    let Φ : R n × R n ≃ₜ R n × R n :=
      { toFun := fun pq => (pq.1, pq.2 + pq.1)
        invFun := fun pu => (pu.1, pu.2 - pu.1)
        left_inv := fun ⟨p, w⟩ => by simp
        right_inv := fun ⟨p, u⟩ => by simp
        continuous_toFun := continuous_fst.prodMk (continuous_snd.add continuous_fst)
        continuous_invFun := continuous_fst.prodMk (continuous_snd.sub continuous_fst) }
    have heq : C_diag = Φ '' (stdCube n (k - l) ×ˢ closedBoxNbhd n k l (r / 2) 0) := by
      ext ⟨p, u⟩
      simp only [C_diag, mem_ofPred_eq, mem_image, mem_prod, Prod.exists]
      constructor
      · intro ⟨hp, hu⟩; exact ⟨p, u - p, ⟨hp, hu⟩, by simp [Φ]⟩
      · rintro ⟨p', w', ⟨hp', hw'⟩, h⟩
        simp only [Φ] at h
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact ⟨hp', by simpa using hw'⟩
    rw [heq]
    exact ((stdCube_isCompact n (k - l)).prod (closedBoxNbhd_isCompact n k l (r / 2) 0)).image Φ.continuous
  have hC_cont : ContinuousOn (Function.uncurry sec) C_diag := by
    intro ⟨p, u⟩ ⟨hp, hu⟩
    have hu_in : u ∈ boxNbhd n k l r p := by
      have h1 : u - p ∈ boxNbhd n k l r 0 :=
        closedBoxNbhd_subset_boxNbhd (by linarith only [hr]) 0 hu
      have h2 := (boxNbhd_add_eq (k := k) (l := l) (r := r) hp).mpr h1
      simpa using h2
    exact (hfam p hp u hu_in).value.continuousWithinAt
  have huc := hC_compact.uniformContinuousOn_of_continuous hC_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨r_uc_raw, hr_uc_raw, huc_bound⟩ := huc (ε_step / 2) (by linarith only [hε_step])
  let r_uc : ℝ := min (r / 2) r_uc_raw
  have hr_uc_pos : 0 < r_uc := lt_min (by linarith only [hr]) hr_uc_raw
  have hr_uc_le : r_uc ≤ r / 2 := min_le_left _ _
  have huc_apply : ∀ {p p' u u' : R n}, (p, u) ∈ C_diag → (p', u') ∈ C_diag →
      dist p p' < r_uc → dist u u' < r_uc → ‖sec p' u' - sec p u‖ < ε_step / 2 := by
    intro p p' u u' h1 h2 hdp hdu
    have hd : dist (p', u') (p, u) < r_uc_raw := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨lt_of_lt_of_le (by rwa [dist_comm]) (min_le_right _ _),
             lt_of_lt_of_le (by rwa [dist_comm]) (min_le_right _ _)⟩
    simpa [dist_eq_norm] using huc_bound (p', u') h2 (p, u) h1 hd
  -- Step 2: Set up fixed domain `U_fix ⊇ V_fix ⊇ K_fix` and compact parameter `P = stdCube n (k - l)`!
  let r₁ : ℝ := r_uc / 2
  have hr₁ : 0 < r₁ := by dsimp only [r₁]; linarith only [hr_uc_pos]
  have hr₁_le : r₁ ≤ r / 4 := by dsimp only [r₁]; linarith only [hr_uc_le]
  let U_fix : Set (R n) := boxNbhd n k l (r₁ / 2) 0
  let V_fix : Set (R n) := boxNbhd n k l (r₁ / 4) 0
  let K_fix : Set (R n) := sliceCube n k l 0
  have hU_open : IsOpen U_fix := boxNbhd_isOpen n k l (r₁ / 2) 0
  have hV_open : IsOpen V_fix := boxNbhd_isOpen n k l (r₁ / 4) 0
  have hK_comp : IsCompact K_fix := sliceCube_isCompact n k l 0
  have hKV : K_fix ⊆ V_fix := sliceCube_subset_boxNbhd (by linarith only [hr₁]) 0
  have hVU : V_fix ⊆ U_fix := boxNbhd_mono (by linarith only [hr₁]) 0
  let P := {p : R n // p ∈ stdCube n (k - l)}
  have : CompactSpace P := isCompact_iff_compactSpace.mp (stdCube_isCompact n (k - l))
  let step_size : ℝ := r₁ / 8
  have hstep_pos : 0 < step_size := by dsimp only [step_size]; linarith only [hr₁]
  let g_param : P → Tensors n (R n) := fun p c w => g c (w + p.val)
  let X : P → R n → R q := fun p w => sec p.val (w + p.val)
  let shiftP : Time → P → R n := fun τ p =>
    Function.update p.val idx (min 1 (p.val idx + τ.val * step_size))
  have hshiftP_mem (τ : Time) (p : P) : shiftP τ p ∈ stdCube n (k - l) := by
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · by_cases him : i = idx
      · subst him
        have hpi := p.property.1 idx (by dsimp [idx]; omega)
        have hτ0 : 0 ≤ τ.val := τ.property.1
        simp only [shiftP, Function.update_self, mem_Icc]
        exact ⟨le_min zero_le_one (by nlinarith only [hpi.1, hτ0, hstep_pos]), min_le_left 1 _⟩
      · simpa [shiftP, Function.update_of_ne him] using p.property.1 i hi
    · have him : i ≠ idx := fun h => by have := congrArg Fin.val h; dsimp [idx] at this; omega
      simpa [shiftP, Function.update_of_ne him] using p.property.2 i hi
  have hshiftP_cont : Continuous (fun a : Time × P => shiftP a.1 a.2) := by
    refine continuous_pi fun i => ?_
    by_cases him : i = idx
    · subst him
      simp only [shiftP, Function.update_self]
      exact continuous_const.min (((continuous_apply idx).comp (continuous_subtypeVal.comp continuous_snd)).add
        ((continuous_subtypeVal.comp continuous_fst).mul continuous_const))
    · simp only [shiftP, Function.update_of_ne him]
      exact (continuous_apply i).comp (continuous_subtypeVal.comp continuous_snd)
  have hshiftP_zero (p : P) : shiftP 0 p = p.val := by
    funext i
    by_cases him : i = idx
    · subst him
      have hpi := p.property.1 idx (by dsimp [idx]; omega)
      simp [shiftP, min_eq_right hpi.2]
    · simp [shiftP, Function.update_of_ne him]
  let H : Time × P → R n → R q := fun a w => sec (shiftP a.1 a.2) (w + a.2.val)
  have hXmaps : Maps n U_fix X := by
    rw [maps_rn_iff]
    intro p w hw
    have hwp : w + p.val ∈ boxNbhd n k l r p.val :=
      boxNbhd_mono (by linarith only [hr₁_le, hr₁]) p.val ((boxNbhd_add_eq p.property).mpr hw)
    exact family_translate continuous_subtypeVal.continuousAt continuous_subtypeVal.continuousAt
      (hfam p.val p.property (w + p.val) hwp)
  have hXsol : ∀ p : P, SolvesSig η U_fix (g_param p) (X p) := by
    intro p
    rw [solvesSig_rn_iff]
    intro w hw
    have hwp : w + p.val ∈ boxNbhd n k l r p.val :=
      boxNbhd_mono (by linarith only [hr₁_le, hr₁]) p.val ((boxNbhd_add_eq p.property).mpr hw)
    have hfp := solvesSig_rn_iff.mp (hsol p.val p.property) (w + p.val) hwp
    have hfd : fderiv ℝ (X p) w = fderiv ℝ (sec p.val) (w + p.val) :=
      fderiv_comp_add_right (f := sec p.val) p.val
    have hphi : phiSig η (X p) w = phiSig η (sec p.val) (w + p.val) := by
      funext i j; simp [phiSig, hfd]
    rw [hphi, hfp]
  have hXreg : ∀ p : P, RegularInv S U_fix (X p) := by
    intro p
    rw [regularInv_rn_iff]
    intro w hw
    have hwp : w + p.val ∈ boxNbhd n k l r p.val :=
      boxNbhd_mono (by linarith only [hr₁_le, hr₁]) p.val ((boxNbhd_add_eq p.property).mpr hw)
    have hrp := regularInv_rn_iff.mp (hreg p.val p.property) (w + p.val) hwp
    have hjet : jet r_jet (X p) w = jet r_jet (sec p.val) (w + p.val) := by
      funext i; exact iteratedFDeriv_comp_add_right (f := sec p.val) i.val p.val w
    rwa [hjet]
  have hwp_in_shift (a : Time × P) {w : R n} (hw : w ∈ V_fix) :
      w + a.2.val ∈ boxNbhd n k l r (shiftP a.1 a.2) := by
    have hw' := (boxNbhd_add_eq a.2.property).mpr hw
    have hw_r := boxNbhd_mono (by linarith only [hr₁_le, hr₁] : r₁ / 4 ≤ r) a.2.val hw'
    have hτ : 0 ≤ a.1.val ∧ a.1.val ≤ 1 := a.1.property
    refine ⟨fun i hi => ?_, hw_r.2.1, hw_r.2.2⟩
    by_cases him : i = idx
    · subst him
      have h1 := hw'.1 idx hi
      have hdiff : |shiftP a.1 a.2 idx - a.2.val idx| ≤ step_size := by
        have hpi := a.2.property.1 idx (by dsimp [idx]; omega)
        simp only [shiftP, Function.update_self]
        rw [abs_le]
        constructor
        · have hle : a.2.val idx ≤ min 1 (a.2.val idx + a.1.val * step_size) :=
            le_min hpi.2 (by nlinarith only [hτ.1, hstep_pos])
          linarith only [hle, hstep_pos]
        · have hle : min 1 (a.2.val idx + a.1.val * step_size) ≤ a.2.val idx + a.1.val * step_size :=
            min_le_right _ _
          nlinarith only [hle, hτ.2, hstep_pos]
      have htri : |(w + a.2.val) idx - shiftP a.1 a.2 idx| ≤
          |(w + a.2.val) idx - a.2.val idx| + |shiftP a.1 a.2 idx - a.2.val idx| := by
        have := abs_sub_le ((w + a.2.val) idx) (a.2.val idx) (shiftP a.1 a.2 idx)
        rwa [abs_sub_comm (a.2.val idx) (shiftP a.1 a.2 idx)] at this
      dsimp only [step_size] at hdiff
      linarith only [htri, h1, hdiff, hr₁_le, hr₁]
    · simpa [shiftP, Function.update_of_ne him] using lt_of_lt_of_le (hw'.1 i hi) (by linarith only [hr₁_le, hr₁])
  have hHmaps : Maps n V_fix H := by
    rw [maps_rn_iff]
    intro a w hw
    exact family_translate hshiftP_cont.continuousAt (continuous_subtypeVal.comp continuous_snd).continuousAt
      (hfam (shiftP a.1 a.2) (hshiftP_mem a.1 a.2) (w + a.2.val) (hwp_in_shift a hw))
  have hHsol : ∀ a : Time × P, SolvesSig η V_fix (g_param a.2) (H a) := by
    intro a
    rw [solvesSig_rn_iff]
    intro w hw
    have hfp := solvesSig_rn_iff.mp (hsol (shiftP a.1 a.2) (hshiftP_mem a.1 a.2))
      (w + a.2.val) (hwp_in_shift a hw)
    have hfd : fderiv ℝ (H a) w = fderiv ℝ (sec (shiftP a.1 a.2)) (w + a.2.val) :=
      fderiv_comp_add_right (f := sec (shiftP a.1 a.2)) a.2.val
    have hphi : phiSig η (H a) w = phiSig η (sec (shiftP a.1 a.2)) (w + a.2.val) := by
      funext i j; simp [phiSig, hfd]
    rw [hphi, hfp]
  have hH0 : ∀ p : P, EqOn (H (0, p)) (X p) V_fix := by
    intro p w _
    simp [H, X, hshiftP_zero p]
  -- Step 3: Invoke `liftsInvParam`!
  obtain ⟨Y, W_fix, D_fix, ε_T, hW_open, hKW, hWV, hD_comp, hDV, hε_T_pos,
    hYmaps, hYsolreg, hY0, hYoff, hYhold, _⟩ :=
    liftsInvParam S U_fix V_fix K_fix hU_open hV_open hK_comp hKV hVU g_param X H
      hXmaps hXsol hXreg hHmaps hHsol hH0
  -- Step 4: Extract `ρ_W > 0` and `τ_uc > 0`!
  obtain ⟨ρ_W, hρ_W_pos, hρ_W_sub⟩ := exists_boxNbhd_subset_open hW_open hKW
  obtain ⟨τ_uc, hτ_uc_pos, hτ_uc_le, hY_close⟩ :=
    exists_small_time_uniform hD_comp (hDV.trans hVU) hε_T_pos (by linarith only [hε_step] : 0 < ε_step / 2)
      hXmaps hYmaps hY0 hYoff
  -- Step 5: Choose `N ≥ 1`, `σ = 1 / N`, `τ_σ : Time`, `r_next > 0`, and vertical shear `h`!
  let thresh : ℝ := min (τ_uc * step_size) (min (ρ_W / 4) (r₁ / 8))
  have hthresh_pos : 0 < thresh := lt_min (mul_pos hτ_uc_pos hstep_pos) (lt_min (by linarith only [hρ_W_pos]) (by linarith only [hr₁]))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / thresh)
  let N : ℕ := max 1 N₀
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hN_pos_R : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN_gt : 1 / thresh < (N : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_max_right _ _))
  let σ : ℝ := 1 / (N : ℝ)
  have hσ_pos : 0 < σ := one_div_pos.mpr hN_pos_R
  have hσ_lt_thresh : σ < thresh := by
    rw [show σ = 1 / (N : ℝ) from rfl, div_lt_iff₀ hN_pos_R]
    have h1 := (div_lt_iff₀ hthresh_pos).mp hN_gt
    linarith only [h1]
  have hσ_le_τ : σ ≤ τ_uc * step_size := le_of_lt (lt_of_lt_of_le hσ_lt_thresh (min_le_left _ _))
  have hσ_lt_ρW : σ < ρ_W / 4 := lt_of_lt_of_le hσ_lt_thresh (le_trans (min_le_right _ _) (min_le_left _ _))
  have hσ_lt_r1 : σ < r₁ / 8 := lt_of_lt_of_le hσ_lt_thresh (le_trans (min_le_right _ _) (min_le_right _ _))
  have hτσ_le1 : σ / step_size ≤ 1 := by
    have h1 : σ / step_size ≤ τ_uc := (div_le_iff₀ hstep_pos).mpr hσ_le_τ
    exact h1.trans (hτ_uc_le.trans ε_T.property.2)
  let τ_σ : Time := ⟨σ / step_size, div_nonneg (le_of_lt hσ_pos) (le_of_lt hstep_pos), hτσ_le1⟩
  have hτσ_le_εT : τ_σ ≤ ε_T :=
    Subtype.mk_le_mk.mpr (((div_le_iff₀ hstep_pos).mpr hσ_le_τ).trans hτ_uc_le)
  have hτσ_le_τuc : τ_σ.val ≤ τ_uc := (div_le_iff₀ hstep_pos).mpr hσ_le_τ
  let r_next : ℝ := min (ρ_W / 4) (min (r₁ / 12) (σ / 8))
  have hr_next_pos : 0 < r_next := lt_min (by linarith only [hρ_W_pos]) (lt_min (by linarith only [hr₁]) (by linarith only [hσ_pos]))
  have hr_next_ρW : r_next ≤ ρ_W / 4 := min_le_left _ _
  have hr_next_r1 : r_next ≤ r₁ / 12 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hr_next_σ : r_next ≤ σ / 8 := le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨φ, hφ_cd, hφ_dep, hφ_nonneg, hφ_le, hφ_top, hφ_zero⟩ :=
    exists_periodic_comb_bump N idx hr₁ hσ_pos
  -- Build global vertical shear diffeomorphism `h` (with explicit inverse `h_inv`)!
  let h : R n → R n := fun x i => if i = lastIdx then x i + φ x else x i
  let h_inv : R n → R n := fun y i => if i = lastIdx then y i - φ y else y i
  have hh_fib (x : R n) (i : Fin n) (hi : i.val + 1 < n) : h x i = x i := by
    have hne : i ≠ lastIdx := fun heq => by have := congrArg Fin.val heq; dsimp [lastIdx] at this; omega
    simp [h, hne]
  have hφ_comp_h (x : R n) : φ (h x) = φ x := hφ_dep (h x) x (by simp [h, hidx_ne_last])
  have hφ_comp_hinv (y : R n) : φ (h_inv y) = φ y := hφ_dep (h_inv y) y (by simp [h_inv, hidx_ne_last])
  have hh_left (x : R n) : h_inv (h x) = x := by
    funext i
    by_cases hi : i = lastIdx
    · subst hi; simp [h, h_inv, hφ_comp_h]
    · simp [h, h_inv, hi]
  have hh_right (y : R n) : h (h_inv y) = y := by
    funext i
    by_cases hi : i = lastIdx
    · subst hi; simp [h, h_inv, hφ_comp_hinv]
    · simp [h, h_inv, hi]
  have hh_cd : ContDiff ℝ ∞ h := by
    refine contDiff_pi.mpr fun i => ?_
    by_cases hi : i = lastIdx
    · simp only [h, hi, ↓reduceIte]
      exact (coordProj lastIdx).contDiff.add hφ_cd
    · simp only [h, hi, ↓reduceIte]
      exact (coordProj i).contDiff
  have hh_inv_cd : ContDiff ℝ ∞ h_inv := by
    refine contDiff_pi.mpr fun i => ?_
    by_cases hi : i = lastIdx
    · simp only [h_inv, hi, ↓reduceIte]
      exact (coordProj lastIdx).contDiff.sub hφ_cd
    · simp only [h_inv, hi, ↓reduceIte]
      exact (coordProj i).contDiff
  let h_oph : OpenPartialHomeomorph (R n) (R n) :=
    (Homeomorph.mk ⟨h, h_inv, hh_left, hh_right⟩ hh_cd.continuous hh_inv_cd.continuous).toOpenPartialHomeomorph
  -- Step 6: Define `F_old`, `F_new`, and piecewise glued `sec_next`!
  let p_i_val : R n → Fin (N + 1) → R n := fun z i => insCoord (clampCube n m z) ((i.val : ℝ) * σ)
  have hp_i_mem (z : R n) (i : Fin (N + 1)) : p_i_val z i ∈ stdCube n (k - l) :=
    hins_mem (clampCube_mem m z) ⟨by positivity, by
      have hle : (i.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.lt_succ_iff.mp i.isLt)
      rw [show σ = 1 / (N : ℝ) from rfl, mul_one_div]
      exact (div_le_one hN_pos_R).mpr hle⟩
  let p_i : R n → Fin (N + 1) → P := fun z i => ⟨p_i_val z i, hp_i_mem z i⟩
  have hp_i_cont (i : Fin (N + 1)) : Continuous (fun z : R n => (p_i z i).val) := by
    change Continuous (fun z : R n => p_i_val z i)
    refine continuous_pi fun j => ?_
    by_cases hj : j = idx
    · subst hj
      have : (fun z : R n => p_i_val z i idx) = fun _ => (i.val : ℝ) * σ := funext fun z => by
        simp [p_i_val, insCoord]
      rw [this]; exact continuous_const
    · have : (fun z : R n => p_i_val z i j) = fun z => clampCube n m z j := funext fun z => by
        simp [p_i_val, insCoord, Function.update_of_ne hj]
      rw [this]; exact (continuous_apply j).comp (clampCube_continuous n m)
  let F_old : R n → Fin (N + 1) → R n → R q := fun z i x => sec (p_i z i).val (h x)
  let F_new : R n → Fin N → R n → R q := fun z i x =>
    Y (τ_σ, p_i z i.castSucc) (h x - (p_i z i.castSucc).val)
  -- Strip predicates `inA i s` (`(i - 1/4) σ < s < (i + 5/8) σ`) and `inB i s` (`(i + 3/8) σ < s < (i + 9/8) σ`):
  let inA : Fin (N + 1) → ℝ → Prop := fun i s =>
    ((i.val : ℝ) - 1 / 4) * σ < s ∧ s < ((i.val : ℝ) + 5 / 8) * σ
  let inB : Fin N → ℝ → Prop := fun i s =>
    ((i.val : ℝ) + 3 / 8) * σ < s ∧ s < ((i.val : ℝ) + 9 / 8) * σ
  have hinA_disj : ∀ {i j : Fin (N + 1)} {s : ℝ}, inA i s → inA j s → i = j := by
    intro i j s hi hj
    by_contra hne
    rcases Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hlt
      nlinarith only [hi.2, hj.1, hle, hσ_pos]
    · have hle : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hgt
      nlinarith only [hj.2, hi.1, hle, hσ_pos]
  have hinB_disj : ∀ {i j : Fin N} {s : ℝ}, inB i s → inB j s → i = j := by
    intro i j s hi hj
    by_contra hne
    rcases Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hlt
      nlinarith only [hi.2, hj.1, hle, hσ_pos]
    · have hle : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hgt
      nlinarith only [hj.2, hi.1, hle, hσ_pos]
  -- Helper: `h x ∈ boxNbhd n k l (r₁ / 2) (p_i z i).val` on `A_i` and `h x - (p_i z i).val ∈ U_fix` on `B_i`!
  have hh_in_old {z x : R n} {i : Fin (N + 1)}
      (hx : x ∈ boxNbhd n k (l + 1) r_next (clampCube n m z)) (hA : inA i (x idx)) :
      h x ∈ boxNbhd n k l (r₁ / 2) (p_i z i).val := by
    refine ⟨fun j hj => ?_, fun j hlo hhi => ?_, fun j hj => ?_⟩
    · by_cases hjm : j = idx
      · subst hjm
        have h1 : h x idx = x idx := by simp [h, hidx_ne_last]
        have h2 : (p_i z i).val idx = (i.val : ℝ) * σ := by simp [p_i, p_i_val, insCoord]
        rw [h1, h2, abs_lt]
        exact ⟨by linarith only [hA.1, hσ_lt_r1, hσ_pos], by linarith only [hA.2, hσ_lt_r1, hσ_pos]⟩
      · have hlt : j.val < m := by
          have hne : j.val ≠ m := fun heq => hjm (Fin.ext heq)
          omega
        have h1 : h x j = x j := hh_fib x j (by omega)
        have h2 : (p_i z i).val j = clampCube n m z j := by simp [p_i, p_i_val, insCoord, Function.update_of_ne hjm]
        rw [h1, h2]
        exact lt_of_lt_of_le (hx.1 j hlt) (by linarith only [hr_next_r1, hr₁])
    · have h1 : h x j = x j := hh_fib x j (by omega)
      rw [h1]
      have hxj := hx.2.1 j (by omega) hhi
      exact ⟨by linarith only [hxj.1, hr_next_r1, hr₁], by linarith only [hxj.2, hr_next_r1, hr₁]⟩
    · by_cases hjl : j = lastIdx
      · subst hjl
        have h1 : h x lastIdx = x lastIdx + φ x := by simp [h]
        rw [h1]
        have hxlast := hx.2.2 lastIdx (by dsimp [lastIdx]; omega)
        have hφ0 := hφ_nonneg x
        have hφ1 := hφ_le x
        rw [abs_lt] at hxlast ⊢
        exact ⟨by linarith only [hxlast.1, hφ0, hr_next_r1, hr₁], by linarith only [hxlast.2, hφ1, hr_next_r1, hr₁]⟩
      · have h1 : h x j = x j := by simp [h, hjl]
        rw [h1]
        exact lt_of_lt_of_le (hx.2.2 j hj) (by linarith only [hr_next_r1, hr₁])
  have hh_in_new {z x : R n} {i : Fin N}
      (hx : x ∈ boxNbhd n k (l + 1) r_next (clampCube n m z)) (hB : inB i (x idx)) :
      h x - (p_i z i.castSucc).val ∈ U_fix := by
    have hmem : h x ∈ boxNbhd n k l (r₁ / 2) (p_i z i.castSucc).val := by
      refine ⟨fun j hj => ?_, fun j hlo hhi => ?_, fun j hj => ?_⟩
      · by_cases hjm : j = idx
        · subst hjm
          have h1 : h x idx = x idx := by simp [h, hidx_ne_last]
          have h2 : (p_i z i.castSucc).val idx = (i.val : ℝ) * σ := by simp [p_i, p_i_val, insCoord]
          rw [h1, h2, abs_lt]
          exact ⟨by linarith only [hB.1, hσ_lt_r1, hσ_pos], by linarith only [hB.2, hσ_lt_r1, hσ_pos]⟩
        · have hlt : j.val < m := by
            have hne : j.val ≠ m := fun heq => hjm (Fin.ext heq)
            omega
          have h1 : h x j = x j := hh_fib x j (by omega)
          have h2 : (p_i z i.castSucc).val j = clampCube n m z j := by
            simp [p_i, p_i_val, insCoord, Function.update_of_ne hjm]
          rw [h1, h2]
          exact lt_of_lt_of_le (hx.1 j hlt) (by linarith only [hr_next_r1, hr₁])
      · have h1 : h x j = x j := hh_fib x j (by omega)
        rw [h1]
        have hxj := hx.2.1 j (by omega) hhi
        exact ⟨by linarith only [hxj.1, hr_next_r1, hr₁], by linarith only [hxj.2, hr_next_r1, hr₁]⟩
      · by_cases hjl : j = lastIdx
        · subst hjl
          have h1 : h x lastIdx = x lastIdx + φ x := by simp [h]
          rw [h1]
          have hxlast := hx.2.2 lastIdx (by dsimp [lastIdx]; omega)
          have hφ0 := hφ_nonneg x
          have hφ1 := hφ_le x
          rw [abs_lt] at hxlast ⊢
          exact ⟨by linarith only [hxlast.1, hφ0, hr_next_r1, hr₁], by linarith only [hxlast.2, hφ1, hr_next_r1, hr₁]⟩
        · have h1 : h x j = x j := by simp [h, hjl]
          rw [h1]
          exact lt_of_lt_of_le (hx.2.2 j hj) (by linarith only [hr_next_r1, hr₁])
    have hsub := (boxNbhd_add_eq (p_i z i.castSucc).property (w := h x - (p_i z i.castSucc).val)).mp
      (by rwa [sub_add_cancel])
    exact hsub
  -- Overlap matching #1: on `A_i ∩ B_i`, `F_new z i x = F_old z i.castSucc x`!
  have hoverlap_left {z x : R n} {i : Fin N}
      (hx : x ∈ boxNbhd n k (l + 1) r_next (clampCube n m z))
      (hA : inA i.castSucc (x idx)) (hB : inB i (x idx)) :
      F_new z i x = F_old z i.castSucc x := by
    have hφeq : φ x = r₁ / 3 := hφ_top x i hB.1 hA.2
    have hnotD : h x - (p_i z i.castSucc).val ∉ D_fix := by
      intro hmemD
      have hmemV : h x - (p_i z i.castSucc).val ∈ V_fix := hDV hmemD
      have hlastV := hmemV.2.2 lastIdx (by dsimp [lastIdx]; omega)
      have hp0 : (p_i z i.castSucc).val lastIdx = 0 :=
        (p_i z i.castSucc).property.2 lastIdx (by dsimp [lastIdx]; omega)
      have hxlast := hx.2.2 lastIdx (by dsimp [lastIdx]; omega)
      rw [abs_lt] at hxlast hlastV
      have hval : (h x - (p_i z i.castSucc).val) lastIdx = x lastIdx + r₁ / 3 := by
        simp [h, hp0, hφeq]
      rw [hval] at hlastV
      linarith only [hxlast.1, hlastV.2, hr_next_r1]
    have heq := hYoff (τ_σ, p_i z i.castSucc) hnotD
    simpa [F_new, F_old, X] using heq
  -- Overlap matching #2: on `B_i ∩ A_{i+1}`, `F_new z i x = F_old z i.succ x`!
  have hoverlap_right {z x : R n} {i : Fin N}
      (hx : x ∈ boxNbhd n k (l + 1) r_next (clampCube n m z))
      (hB : inB i (x idx)) (hA : inA i.succ (x idx)) :
      F_new z i x = F_old z i.succ x := by
    have hφ0 : φ x = 0 := hφ_zero x i (by
      have h1 := hA.1
      have hcast : ((i.succ.val : ℝ) - 1 / 4) * σ = ((i.val : ℝ) + 3 / 4) * σ := by
        simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
      linarith only [h1, hcast]) (by linarith only [hB.2, hσ_pos])
    have hhx : h x = x := by
      funext j; by_cases hj : j = lastIdx <;> simp [h, hj, hφ0]
    have hinW : h x - (p_i z i.castSucc).val ∈ W_fix := by
      rw [hhx]
      apply hρ_W_sub
      refine ⟨fun j hj => ?_, fun j hlo hhi => ?_, fun j hj => ?_⟩
      · by_cases hjm : j = idx
        · subst hjm
          have h2 : (p_i z i.castSucc).val idx = (i.val : ℝ) * σ := by simp [p_i, p_i_val, insCoord]
          simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, h2, abs_lt]
          exact ⟨by linarith only [hB.1, hσ_lt_ρW, hσ_pos], by linarith only [hB.2, hσ_lt_ρW, hσ_pos]⟩
        · have hlt : j.val < m := by
            have hne : j.val ≠ m := fun heq => hjm (Fin.ext heq)
            omega
          have h2 : (p_i z i.castSucc).val j = clampCube n m z j := by
            simp [p_i, p_i_val, insCoord, Function.update_of_ne hjm]
          simpa [h2] using lt_of_le_of_lt (le_of_lt (hx.1 j hlt)) (by linarith only [hr_next_ρW, hρ_W_pos])
      · have hp0 : (p_i z i.castSucc).val j = 0 := (p_i z i.castSucc).property.2 j hlo
        have hxj := hx.2.1 j (by omega) hhi
        simp only [Pi.sub_apply, hp0, sub_zero, mem_Ioo]
        exact ⟨by linarith only [hxj.1, hr_next_ρW, hρ_W_pos], by linarith only [hxj.2, hr_next_ρW, hρ_W_pos]⟩
      · have hp0 : (p_i z i.castSucc).val j = 0 := (p_i z i.castSucc).property.2 j (by omega)
        simp only [Pi.sub_apply, hp0, sub_zero]
        exact lt_of_lt_of_le (hx.2.2 j hj) (by linarith only [hr_next_ρW, hρ_W_pos])
    have hhold := hYhold τ_σ hτσ_le_εT (p_i z i.castSucc) hinW
    have hshift_eq : shiftP τ_σ (p_i z i.castSucc) = (p_i z i.succ).val := by
      funext j
      by_cases hjm : j = idx
      · subst hjm
        have hval : (p_i z i.castSucc).val idx + τ_σ.val * step_size = (i.succ.val : ℝ) * σ := by
          simp only [p_i, p_i_val, insCoord, Function.update_self, Fin.val_castSucc, Fin.val_succ,
            Nat.cast_add, Nat.cast_one, τ_σ]
          field_simp [ne_of_gt hstep_pos]
        have hle1 : (i.succ.val : ℝ) * σ ≤ 1 := by
          have hleN : (i.succ.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt i.isLt)
          rw [show σ = 1 / (N : ℝ) from rfl, mul_one_div]
          exact (div_le_one hN_pos_R).mpr hleN
        simp only [shiftP, Function.update_self]
        rw [hval, min_eq_right hle1]
        simp [p_i, p_i_val, insCoord]
      · simp [shiftP, p_i, p_i_val, insCoord, Function.update_of_ne hjm]
    simp only [F_new, F_old]
    rw [hhold]
    simp only [H, hshift_eq, sub_add_cancel]
  -- Define glued section `sec_next`!
  let sec_next : R n → R n → R q := fun z x =>
    if hA : ∃ i : Fin (N + 1), inA i (x idx) then F_old z hA.choose x
    else if hB : ∃ i : Fin N, inB i (x idx) then F_new z hB.choose x
    else 0
  -- Local agreement of `sec_next` with `F_old` on `A_i` and with `F_new` on `B_i`!
  have hsec_on_A {z x : R n} {i : Fin (N + 1)} (hAi : inA i (x idx)) :
      sec_next z x = F_old z i x := by
    have hex : ∃ j : Fin (N + 1), inA j (x idx) := ⟨i, hAi⟩
    have hch : hex.choose = i := hinA_disj hex.choose_spec hAi
    simp only [sec_next, hex, ↓reduceDIte, hch]
  have hsec_on_B {z x : R n} {i : Fin N}
      (hx : x ∈ boxNbhd n k (l + 1) r_next (clampCube n m z)) (hBi : inB i (x idx)) :
      sec_next z x = F_new z i x := by
    by_cases hA : ∃ j : Fin (N + 1), inA j (x idx)
    · rcases hA with ⟨j, hAj⟩
      rw [hsec_on_A hAj]
      -- `j` must be either `i.castSucc` or `i.succ`!
      have hj_cases : j = i.castSucc ∨ j = i.succ := by
        by_cases h1 : j.val = i.val
        · left; exact Fin.ext h1
        · by_cases h2 : j.val = i.val + 1
          · right; exact Fin.ext h2
          · exfalso
            by_cases hlt : j.val < i.val
            · have hle : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hlt
              nlinarith only [hAj.2, hBi.1, hle, hσ_pos]
            · have hge : (i.val : ℝ) + 2 ≤ (j.val : ℝ) := by exact_mod_cast (show i.val + 2 ≤ j.val by omega)
              nlinarith only [hAj.1, hBi.2, hge, hσ_pos]
      rcases hj_cases with rfl | rfl
      · exact (hoverlap_left hx hAj hBi).symm
      · exact (hoverlap_right hx hBi hAj).symm
    · have hex : ∃ j : Fin N, inB j (x idx) := ⟨i, hBi⟩
      have hch : hex.choose = i := hinB_disj hex.choose_spec hBi
      simp only [sec_next, hA, ↓reduceDIte, hex, hch]
  -- Covering lemma: every `s ∈ (-r_next, 1 + r_next)` lies in some `A_i` or `B_i`!
  have hcover_strip {s : ℝ} (hs : s ∈ Ioo (-r_next) (1 + r_next)) :
      (∃ i : Fin (N + 1), inA i s) ∨ (∃ i : Fin N, inB i s) := by
    by_cases hneg : s < 0
    · left
      refine ⟨0, ?_, ?_⟩
      · simp only [Fin.val_zero, Nat.cast_zero, zero_sub]
        linarith only [hs.1, hr_next_σ, hσ_pos]
      · simp only [Fin.val_zero, Nat.cast_zero, zero_add]
        linarith only [hneg, hσ_pos]
    · push Not at hneg
      by_cases hge1 : 1 ≤ s
      · left
        refine ⟨Fin.last N, ?_, ?_⟩
        · simp only [Fin.val_last]
          have hNσ : (N : ℝ) * σ = 1 := by simp [σ, ne_of_gt hN_pos_R]
          linarith only [hge1, hNσ, hσ_pos]
        · simp only [Fin.val_last]
          have hNσ : (N : ℝ) * σ = 1 := by simp [σ, ne_of_gt hN_pos_R]
          linarith only [hs.2, hr_next_σ, hNσ, hσ_pos]
      · push Not at hge1
        -- `0 ≤ s < 1`: let `i := ⌊s / σ⌋₊ < N`!
        let i_nat : ℕ := Nat.floor (s / σ)
        have hi_lt : i_nat < N := by
          have hltN : s / σ < (N : ℝ) := by
            rw [div_lt_iff₀ hσ_pos]
            have hNσ : (N : ℝ) * σ = 1 := by simp [σ, ne_of_gt hN_pos_R]
            linarith only [hge1, hNσ]
          exact (Nat.floor_lt (div_nonneg hneg (le_of_lt hσ_pos))).mpr hltN
        let i : Fin N := ⟨i_nat, hi_lt⟩
        have hlo : (i.val : ℝ) * σ ≤ s := by
          have := Nat.floor_le (div_nonneg hneg (le_of_lt hσ_pos))
          exact (le_div_iff₀ hσ_pos).mp this
        have hhi : s < ((i.val : ℝ) + 1) * σ := by
          have := Nat.lt_floor_add_one (s / σ)
          exact (div_lt_iff₀ hσ_pos).mp this
        by_cases hmid : s < ((i.val : ℝ) + 5 / 8) * σ
        · left; exact ⟨i.castSucc, by simp only [Fin.val_castSucc]; linarith only [hlo, hσ_pos], by simpa using hmid⟩
        · push Not at hmid
          right; exact ⟨i, by linarith only [hmid, hσ_pos], by linarith only [hhi, hσ_pos]⟩
  -- Check `Family` smoothness of `F_old` and `F_new`!
  have hFold_fam (i : Fin (N + 1)) (z x : R n)
      (hx : x ∈ boxNbhd n k (l + 1) r_next (clampCube n m z)) (hAi : inA i (x idx)) :
      Family (fun a => F_old a i) z x := by
    have hhx_in : h x ∈ boxNbhd n k l r (p_i z i).val :=
      boxNbhd_mono (by linarith only [hr₁_le, hr]) _ (hh_in_old hx hAi)
    have hbase : Family (fun a => sec (p_i a i).val) z (h x) :=
      (hfam (p_i z i).val (p_i z i).property (h x) hhx_in).reparam (hp_i_cont i).continuousAt rfl
    exact hbase.pull (Filter.Eventually.of_forall fun _ => hh_cd.contDiffAt) rfl
  have hFnew_fam (i : Fin N) (z x : R n)
      (hx : x ∈ boxNbhd n k (l + 1) r_next (clampCube n m z)) (hBi : inB i (x idx)) :
      Family (fun a => F_new a i) z x := by
    have hhx_in : h x - (p_i z i.castSucc).val ∈ U_fix := hh_in_new hx hBi
    have hYfam : Family Y (τ_σ, p_i z i.castSucc) (h x + (-(p_i z i.castSucc).val)) := by
      simpa [sub_eq_add_neg] using maps_rn_iff.mp hYmaps (τ_σ, p_i z i.castSucc) _ hhx_in
    have hcont_p : Continuous (fun a : R n => (τ_σ, p_i a i.castSucc)) :=
      continuous_const.prodMk (Continuous.subtype_mk (hp_i_cont i.castSucc) _)
    have hbase : Family (fun a w => Y (τ_σ, p_i a i.castSucc) (w + (-(p_i a i.castSucc).val))) z (h x) :=
      family_translate hcont_p.continuousAt (hp_i_cont i.castSucc).neg.continuousAt hYfam
    have hbase' : Family (fun a w => Y (τ_σ, p_i a i.castSucc) (w - (p_i a i.castSucc).val)) z (h x) := by
      simpa [sub_eq_add_neg] using hbase
    exact hbase'.pull (Filter.Eventually.of_forall fun _ => hh_cd.contDiffAt) rfl
  -- Step 7: Assemble the 4 conditions of `FiberHolonomic S g k F (l + 1) (ε_acc + ε_step)`!
  refine ⟨r_next, sec_next, hr_next_pos, ?_, ?_, ?_, ?_⟩
  · -- Condition 1: `Family sec_next z x` for `z ∈ stdCube n m`, `x ∈ boxNbhd n k (l + 1) r_next z`
    intro z hz x hx
    have hzc : clampCube n m z = z := clampCube_eq_of_mem hz
    have hxc : x ∈ boxNbhd n k (l + 1) r_next (clampCube n m z) := by rwa [hzc]
    have hxidx : x idx ∈ Ioo (-r_next) (1 + r_next) := hx.2.1 idx (by dsimp [idx, m]; omega) (by dsimp [idx]; omega)
    rcases hcover_strip hxidx with ⟨i, hAi⟩ | ⟨i, hBi⟩
    · refine family_congr_nhds (hFold_fam i z x hxc hAi) ?_
      have hopenA : IsOpen {zx : R n × R n | inA i (zx.2 idx)} :=
        (isOpen_Ioo.preimage ((continuous_apply idx).comp continuous_snd))
      filter_upwards [hopenA.mem_nhds hAi] with zx hzx
      exact (hsec_on_A hzx).symm
    · refine family_congr_nhds (hFnew_fam i z x hxc hBi) ?_
      have hopenB : IsOpen {zx : R n × R n | inB i (zx.2 idx)} :=
        (isOpen_Ioo.preimage ((continuous_apply idx).comp continuous_snd))
      have hopenBox : IsOpen {zx : R n × R n | zx.2 ∈ boxNbhd n k (l + 1) r_next (clampCube n m zx.1)} := by
        have heq : {zx : R n × R n | zx.2 ∈ boxNbhd n k (l + 1) r_next (clampCube n m zx.1)} =
            {zx : R n × R n | zx.2 - clampCube n m zx.1 ∈ boxNbhd n k (l + 1) r_next 0} := by
          ext ⟨z', x'⟩
          simpa using (boxNbhd_add_eq (k := k) (l := l + 1) (r := r_next) (clampCube_mem m z') (w := x' - clampCube n m z'))
        rw [heq]
        exact (boxNbhd_isOpen n k (l + 1) r_next 0).preimage
          (continuous_snd.sub ((clampCube_continuous n m).comp continuous_fst))
      filter_upwards [(hopenB.inter hopenBox).mem_nhds ⟨hBi, hxc⟩] with zx ⟨hzxB, hzxBox⟩
      exact (hsec_on_B hzxBox hzxB).symm
  · -- Condition 2: `SolvesSig η (boxNbhd n k (l + 1) r_next z) g (sec_next z)`
    intro z hz
    rw [solvesSig_rn_iff]
    intro x hx
    have hzc : clampCube n m z = z := clampCube_eq_of_mem hz
    have hxc : x ∈ boxNbhd n k (l + 1) r_next (clampCube n m z) := by rwa [hzc]
    have hxidx : x idx ∈ Ioo (-r_next) (1 + r_next) := hx.2.1 idx (by dsimp [idx, m]; omega) (by dsimp [idx]; omega)
    rcases hcover_strip hxidx with ⟨i, hAi⟩ | ⟨i, hBi⟩
    · have hev : sec_next z =ᶠ[𝓝 x] F_old z i := by
        have hopenA : IsOpen {u : R n | inA i (u idx)} := isOpen_Ioo.preimage (continuous_apply idx)
        filter_upwards [hopenA.mem_nhds hAi] with u hu
        exact hsec_on_A hu
      have hphi_eq : phiSig η (sec_next z) x = phiSig η (F_old z i) x := by
        funext a b; simp [phiSig, hev.fderiv_eq]
      rw [hphi_eq]
      have hhx_in : h x ∈ boxNbhd n k l r (p_i z i).val :=
        boxNbhd_mono (by linarith only [hr₁_le, hr₁]) _ (hh_in_old hxc hAi)
      change phiSig η (sec (p_i z i).val ∘ h) x = g (reflChart n) x
      exact phiSig_comp_fiberwise hg hh_fib
        ((hfam (p_i z i).val (p_i z i).property (h x) hhx_in).atPt.differentiableAt (by simp))
        (hh_cd.differentiable (by simp) x)
        (solvesSig_rn_iff.mp (hsol (p_i z i).val (p_i z i).property) (h x) hhx_in)
    · have hev : sec_next z =ᶠ[𝓝 x] F_new z i := by
        have hopenB : IsOpen {u : R n | inB i (u idx)} := isOpen_Ioo.preimage (continuous_apply idx)
        filter_upwards [(hopenB.inter (boxNbhd_isOpen n k (l + 1) r_next (clampCube n m z))).mem_nhds ⟨hBi, hxc⟩] with u ⟨huB, huBox⟩
        exact hsec_on_B huBox huB
      have hphi_eq : phiSig η (sec_next z) x = phiSig η (F_new z i) x := by
        funext a b; simp [phiSig, hev.fderiv_eq]
      rw [hphi_eq]
      have hhx_in : h x - (p_i z i.castSucc).val ∈ U_fix := hh_in_new hxc hBi
      let fY : R n → R q := fun y => Y (τ_σ, p_i z i.castSucc) (y - (p_i z i.castSucc).val)
      have hfY_cd : ContDiffAt ℝ ∞ fY (h x) :=
        ((maps_rn_iff.mp hYmaps (τ_σ, p_i z i.castSucc) _ hhx_in).atPt).comp (h x)
          (contDiffAt_id.sub contDiffAt_const)
      have hfY_sol : phiSig η fY (h x) = g (reflChart n) (h x) := by
        have hYs := solvesSig_rn_iff.mp (hYsolreg (τ_σ, p_i z i.castSucc)).1 _ hhx_in
        have hfd : fderiv ℝ fY (h x) = fderiv ℝ (Y (τ_σ, p_i z i.castSucc)) (h x - (p_i z i.castSucc).val) := by
          have : fY = fun y => Y (τ_σ, p_i z i.castSucc) (y + (-(p_i z i.castSucc).val)) := by
            funext y; simp [fY, sub_eq_add_neg]
          rw [this]
          simpa [sub_eq_add_neg] using
            fderiv_comp_add_right (f := Y (τ_σ, p_i z i.castSucc)) (x := h x) (-(p_i z i.castSucc).val)
        have hphi : phiSig η fY (h x) = phiSig η (Y (τ_σ, p_i z i.castSucc)) (h x - (p_i z i.castSucc).val) := by
          funext a b; simp [phiSig, hfd]
        rw [hphi, hYs]
        simp [g_param]
      change phiSig η (fY ∘ h) x = g (reflChart n) x
      exact phiSig_comp_fiberwise hg hh_fib (hfY_cd.differentiableAt (by simp))
        (hh_cd.differentiable (by simp) x) hfY_sol
  · -- Condition 3: `RegularInv S (boxNbhd n k (l + 1) r_next z) (sec_next z)`
    intro z hz
    rw [regularInv_rn_iff]
    intro x hx
    have hzc : clampCube n m z = z := clampCube_eq_of_mem hz
    have hxc : x ∈ boxNbhd n k (l + 1) r_next (clampCube n m z) := by rwa [hzc]
    have hxidx : x idx ∈ Ioo (-r_next) (1 + r_next) := hx.2.1 idx (by dsimp [idx, m]; omega) (by dsimp [idx]; omega)
    rcases hcover_strip hxidx with ⟨i, hAi⟩ | ⟨i, hBi⟩
    · have hev : sec_next z =ᶠ[𝓝 x] F_old z i := by
        have hopenA : IsOpen {u : R n | inA i (u idx)} := isOpen_Ioo.preimage (continuous_apply idx)
        filter_upwards [hopenA.mem_nhds hAi] with u hu
        exact hsec_on_A hu
      have hjet_eq : jet r_jet (sec_next z) x = jet r_jet (F_old z i) x := by
        funext j; exact (hev.iteratedFDeriv ℝ j.val).eq_of_nhds
      rw [hjet_eq]
      have hhx_in : h x ∈ boxNbhd n k l r (p_i z i).val :=
        boxNbhd_mono (by linarith only [hr₁_le, hr₁]) _ (hh_in_old hxc hAi)
      change jet r_jet (sec (p_i z i).val ∘ h_oph) x ∈ OmegaInvLoc S
      exact jet_comp_mem_omegaInvLoc (ψ := h_oph) (f := sec (p_i z i).val) trivial hh_cd.contDiffOn hh_inv_cd.contDiffOn
        (hfam (p_i z i).val (p_i z i).property (h x) hhx_in).atPt
        (regularInv_rn_iff.mp (hreg (p_i z i).val (p_i z i).property) (h x) hhx_in)
    · have hev : sec_next z =ᶠ[𝓝 x] F_new z i := by
        have hopenB : IsOpen {u : R n | inB i (u idx)} := isOpen_Ioo.preimage (continuous_apply idx)
        filter_upwards [(hopenB.inter (boxNbhd_isOpen n k (l + 1) r_next (clampCube n m z))).mem_nhds ⟨hBi, hxc⟩] with u ⟨huB, huBox⟩
        exact hsec_on_B huBox huB
      have hjet_eq : jet r_jet (sec_next z) x = jet r_jet (F_new z i) x := by
        funext j; exact (hev.iteratedFDeriv ℝ j.val).eq_of_nhds
      rw [hjet_eq]
      have hhx_in : h x - (p_i z i.castSucc).val ∈ U_fix := hh_in_new hxc hBi
      let fY : R n → R q := fun y => Y (τ_σ, p_i z i.castSucc) (y - (p_i z i.castSucc).val)
      have hfY_cd : ContDiffAt ℝ ∞ fY (h x) :=
        ((maps_rn_iff.mp hYmaps (τ_σ, p_i z i.castSucc) _ hhx_in).atPt).comp (h x)
          (contDiffAt_id.sub contDiffAt_const)
      have hfY_reg : jet r_jet fY (h x) ∈ OmegaInvLoc S := by
        have hYreg := regularInv_rn_iff.mp (hYsolreg (τ_σ, p_i z i.castSucc)).2 _ hhx_in
        have hjet : jet r_jet fY (h x) = jet r_jet (Y (τ_σ, p_i z i.castSucc)) (h x - (p_i z i.castSucc).val) := by
          have hfY_eq : fY = fun y => Y (τ_σ, p_i z i.castSucc) (y + (-(p_i z i.castSucc).val)) := by
            funext y; simp [fY, sub_eq_add_neg]
          rw [hfY_eq]
          funext j
          change iteratedFDeriv ℝ j.val (fun y => Y (τ_σ, p_i z i.castSucc) (y + (-(p_i z i.castSucc).val))) (h x) =
            iteratedFDeriv ℝ j.val (Y (τ_σ, p_i z i.castSucc)) (h x - (p_i z i.castSucc).val)
          simpa [sub_eq_add_neg] using
            iteratedFDeriv_comp_add_right (f := Y (τ_σ, p_i z i.castSucc)) j.val (-(p_i z i.castSucc).val) (h x)
        rwa [hjet]
      change jet r_jet (fY ∘ h_oph) x ∈ OmegaInvLoc S
      exact jet_comp_mem_omegaInvLoc (ψ := h_oph) (f := fY) trivial hh_cd.contDiffOn hh_inv_cd.contDiffOn hfY_cd hfY_reg
  · -- Condition 4: `‖sec_next (projCoord m x) x - F.sec x x‖ < ε_acc + ε_step` on `stdCube n k`!
    intro x hx
    let z : R n := projCoord m x
    have hz_mem : z ∈ stdCube n m := by
      refine ⟨fun i hi => by simpa [z, projCoord, hi] using hx.1 i (by omega),
              fun i hi => by simp [z, projCoord, show ¬ i.val < m by omega]⟩
    have hzc : clampCube n m z = z := clampCube_eq_of_mem hz_mem
    have hxm : x ∈ boxNbhd n k (l + 1) r_next (clampCube n m z) := by
      rw [hzc]
      refine ⟨fun i hi => by simp [z, projCoord, m, hi, hr_next_pos],
              fun i hlo hhi => ⟨by linarith only [(hx.1 i hhi).1, hr_next_pos], by linarith only [(hx.1 i hhi).2, hr_next_pos]⟩,
              fun i hi => by rw [hx.2 i hi, abs_zero]; exact hr_next_pos⟩
    have hproj_next : projCoord (k - l) x = insCoord z (x idx) := by
      funext i
      by_cases him : i = idx
      · subst him; simp [projCoord, insCoord, idx, hm_succ]
      · by_cases hlt : i.val < m
        · simp [projCoord, insCoord, Function.update_of_ne him, z, hlt, show i.val < k - l by omega]
        · have hge : ¬ i.val < k - l := by
            have hne : i.val ≠ m := fun heq => him (Fin.ext heq)
            omega
          simp [projCoord, insCoord, Function.update_of_ne him, z, hlt, hge]
    have hpx_mem : projCoord (k - l) x ∈ stdCube n (k - l) := by
      rw [hproj_next]
      exact hins_mem hz_mem (hx.1 idx (by dsimp [idx]; omega))
    have hpx_C : (projCoord (k - l) x, x) ∈ C_diag := by
      refine ⟨hpx_mem, ?_⟩
      refine ⟨fun i hi => by simp [projCoord, hi]; linarith only [hr],
              fun i hlo hhi => ?_,
              fun i hi => by simp [projCoord, show ¬ i.val < k - l by omega, hx.2 i hi]; linarith only [hr]⟩
      simp only [Pi.sub_apply, projCoord, show ¬ i.val < k - l by omega, ↓reduceIte, sub_zero, mem_Icc]
      exact ⟨by linarith only [(hx.1 i hhi).1, hr], by linarith only [(hx.1 i hhi).2, hr]⟩
    have hdist_hx : dist (h x) x < r_uc := by
      rw [dist_pi_lt_iff hr_uc_pos]
      intro i
      rw [Real.dist_eq]
      by_cases hi : i = lastIdx
      · subst hi; simp only [h, ↓reduceIte, add_sub_cancel_left, abs_of_nonneg (hφ_nonneg x)]
        have hφx := hφ_le x
        dsimp only [r₁] at hφx
        linarith only [hφx, hr_uc_pos]
      · simp [h, hi, hr_uc_pos]
    have hstep_bound : ‖sec_next z x - sec (projCoord (k - l) x) x‖ < ε_step := by
      have hxidx : x idx ∈ Ioo (-r_next) (1 + r_next) :=
        ⟨by linarith only [(hx.1 idx (by dsimp [idx]; omega)).1, hr_next_pos],
         by linarith only [(hx.1 idx (by dsimp [idx]; omega)).2, hr_next_pos]⟩
      rcases hcover_strip hxidx with ⟨i, hAi⟩ | ⟨i, hBi⟩
      · rw [hsec_on_A hAi]
        have hpi_C : ((p_i z i).val, h x) ∈ C_diag := by
          refine ⟨(p_i z i).property, boxNbhd_subset_closedBoxNbhd 0 ?_⟩
          have hmem : h x ∈ boxNbhd n k l (r / 2) (p_i z i).val :=
            boxNbhd_mono (by linarith only [hr₁_le, hr₁]) _ (hh_in_old hxm hAi)
          exact (boxNbhd_add_eq (p_i z i).property (w := h x - (p_i z i).val)).mp (by rwa [sub_add_cancel])
        have hdp : dist (projCoord (k - l) x) (p_i z i).val < r_uc := by
          rw [dist_pi_lt_iff hr_uc_pos]
          intro j
          rw [Real.dist_eq]
          by_cases hjm : j = idx
          · subst hjm
            rw [hproj_next]
            simp only [insCoord, p_i, p_i_val, Function.update_self, abs_lt]
            exact ⟨by nlinarith only [hAi.1, hσ_lt_r1, hσ_pos, show r₁ = r_uc / 2 from rfl],
                   by nlinarith only [hAi.2, hσ_lt_r1, hσ_pos, show r₁ = r_uc / 2 from rfl]⟩
          · rw [hproj_next]
            simp [insCoord, p_i, p_i_val, Function.update_of_ne hjm, hzc, hr_uc_pos]
        have hclose := huc_apply hpx_C hpi_C hdp (by rwa [dist_comm])
        linarith only [hclose, hε_step]
      · rw [hsec_on_B hxm hBi]
        have hpi_C : ((p_i z i.castSucc).val, h x) ∈ C_diag := by
          refine ⟨(p_i z i.castSucc).property, boxNbhd_subset_closedBoxNbhd 0 ?_⟩
          exact boxNbhd_mono (by linarith only [hr₁_le, hr₁]) 0 (hh_in_new hxm hBi)
        have hdp : dist (projCoord (k - l) x) (p_i z i.castSucc).val < r_uc := by
          rw [dist_pi_lt_iff hr_uc_pos]
          intro j
          rw [Real.dist_eq]
          by_cases hjm : j = idx
          · subst hjm
            rw [hproj_next]
            simp only [insCoord, p_i, p_i_val, Function.update_self, Fin.val_castSucc, abs_lt]
            exact ⟨by nlinarith only [hBi.1, hσ_lt_r1, hσ_pos, show r₁ = r_uc / 2 from rfl],
                   by nlinarith only [hBi.2, hσ_lt_r1, hσ_pos, show r₁ = r_uc / 2 from rfl]⟩
          · rw [hproj_next]
            simp [insCoord, p_i, p_i_val, Function.update_of_ne hjm, hzc, hr_uc_pos]
        have hclose1 := hY_close τ_σ hτσ_le_τuc (p_i z i.castSucc) (h x - (p_i z i.castSucc).val)
        have hclose2 := huc_apply hpx_C hpi_C hdp (by rwa [dist_comm])
        have htri : ‖F_new z i x - sec (projCoord (k - l) x) x‖ ≤
            ‖Y (τ_σ, p_i z i.castSucc) (h x - (p_i z i.castSucc).val) -
              X (p_i z i.castSucc) (h x - (p_i z i.castSucc).val)‖ +
            ‖sec (p_i z i.castSucc).val (h x) - sec (projCoord (k - l) x) x‖ := by
          have heq : F_new z i x - sec (projCoord (k - l) x) x =
              (Y (τ_σ, p_i z i.castSucc) (h x - (p_i z i.castSucc).val) -
                X (p_i z i.castSucc) (h x - (p_i z i.castSucc).val)) +
              (sec (p_i z i.castSucc).val (h x) - sec (projCoord (k - l) x) x) := by
            simp [F_new, X]
          rw [heq]
          exact norm_add_le _ _
        linarith only [htri, hclose1, hclose2]
    have htri_all : ‖sec_next z x - F.sec x x‖ ≤
        ‖sec_next z x - sec (projCoord (k - l) x) x‖ +
        ‖sec (projCoord (k - l) x) x - F.sec x x‖ := by
      have heq : sec_next z x - F.sec x x =
          (sec_next z x - sec (projCoord (k - l) x) x) +
          (sec (projCoord (k - l) x) x - F.sec x x) := by abel
      rw [heq]
      exact norm_add_le _ _
    linarith only [htri_all, hstep_bound, hdist x hx]

/-- Main Theorem 3C-1: Holonomic R-Approximation for isotropic & submersion metrics near `I^k ⊂ ℝ^n` (`k < n`). -/
theorem holonomic_r_approximation : HolonomicRApproximation := by
  intro n k qp qm hn hk hq
  obtain ⟨b, _, A, hA, _⟩ := Plan.uniform hn hq
  let η := stdSig qp qm
  have hη : IsUnitSig η := stdSig_isUnit qp qm
  let r_jet := Expr.budget A b
  let S := fromPlanSig η hη hA
  refine ⟨r_jet, S, ?_⟩
  intro g hg F ε δ hε hδ
  let ε_unit : ℝ := ε / ((k : ℝ) + 1)
  have hε_unit : 0 < ε_unit := div_pos hε (by positivity)
  have hInd : ∀ l ≤ k, FiberHolonomic S g k F l (((l : ℝ) + 1) * ε_unit) := by
    intro l
    induction l with
    | zero =>
      intro _
      simpa using fiberHolonomic_zero F hε_unit
    | succ l ih =>
      intro hle
      have hprev := ih (Nat.le_of_succ_le hle)
      have hstep := fiberHolonomic_step hn S hg hk (Nat.lt_of_succ_le hle) F hε_unit hprev
      have heq : (((l : ℝ) + 1) * ε_unit) + ε_unit = ((((l + 1 : ℕ) : ℝ) + 1) * ε_unit) := by
        push_cast; ring
      rwa [heq] at hstep
  have hFinal := hInd k le_rfl
  have hbudget : (((k : ℝ) + 1) * ε_unit) = ε := by
    dsimp only [ε_unit]
    field_simp [show ((k : ℝ) + 1) ≠ 0 by positivity]
  rw [hbudget] at hFinal
  rcases hFinal with ⟨r, sec, hr, hfam, hsol, hreg, hdist⟩
  have h0_mem : (0 : R n) ∈ stdCube n (k - k) := by
    rw [Nat.sub_self]
    exact ⟨fun _ hi => by omega, fun _ _ => rfl⟩
  -- Smooth cutoff `χ` equal to `1` on `U := boxNbhd n k k (r / 2) 0` and `0` outside `boxNbhd n k k (3 * r / 4) 0`!
  obtain ⟨χ, hχ_cd, hχ_one, hχ_zero⟩ := exists_smooth_cutoff_on_cube n k hr
  let U : Set (R n) := boxNbhd n k k (r / 2) 0
  let G : R n → R (qp + qm) := fun x => χ x • sec 0 x
  have hG_sm : SmoothMap n G := by
    rw [smoothMap_rn_iff, contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ boxNbhd n k k r 0
    · exact hχ_cd.contDiffAt.smul (hfam 0 h0_mem x hx).atPt
    · have hopen_out : IsOpen (closedBoxNbhd n k k (3 * r / 4) 0)ᶜ :=
        (closedBoxNbhd_isCompact n k k (3 * r / 4) 0).isClosed.isOpen_compl
      have hx_out : x ∈ (closedBoxNbhd n k k (3 * r / 4) 0)ᶜ := fun hmem =>
        hx (closedBoxNbhd_subset_boxNbhd (by linarith) 0 hmem)
      have hev : G =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hopen_out.mem_nhds hx_out] with y hy
        have hny : y ∉ boxNbhd n k k (3 * r / 4) 0 := fun h => hy (boxNbhd_subset_closedBoxNbhd 0 h)
        simp [G, hχ_zero y hny]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hG_eq_U : ∀ x ∈ U, G =ᶠ[𝓝 x] sec 0 := by
    intro x hx
    filter_upwards [(boxNbhd_isOpen n k k (r / 2) 0).mem_nhds hx] with y hy
    simp [G, hχ_one y hy]
  refine ⟨id, U, G, ?_, ?_, boxNbhd_isOpen n k k (r / 2) 0, ?_, hG_sm, ?_, ?_, ?_⟩
  · -- `IsVerticalShift hn id`
    refine ⟨fun _ => 0, contDiff_const, fun x => ?_, Function.bijective_id, ?_⟩
    · funext i; split_ifs <;> simp
    · have hinv : Function.invFun (id : R n → R n) = id :=
        funext fun x => Function.leftInverse_invFun Function.injective_id x
      rw [hinv]; exact contDiff_id
  · intro x; simp [hδ]
  · rw [Set.image_id]
    intro x hx
    exact sliceCube_subset_boxNbhd (k := k) (l := k) (by linarith) 0
      ⟨fun _ hi => by omega, fun i _ hi => hx.1 i hi, fun i hi => hx.2 i hi⟩
  · rw [solvesSig_rn_iff]
    intro x hx
    have hphi_eq : phiSig η G x = phiSig η (sec 0) x := by
      funext a b; simp [phiSig, (hG_eq_U x hx).fderiv_eq]
    rw [hphi_eq]
    exact solvesSig_rn_iff.mp (hsol 0 h0_mem) x (boxNbhd_mono (by linarith) 0 hx)
  · rw [regularInv_rn_iff]
    intro x hx
    have hjet_eq : jet r_jet G x = jet r_jet (sec 0) x := by
      funext i; exact ((hG_eq_U x hx).iteratedFDeriv ℝ i.val).eq_of_nhds
    rw [hjet_eq]
    exact regularInv_rn_iff.mp (hreg 0 h0_mem) x (boxNbhd_mono (by linarith) 0 hx)
  · intro x hx
    have hxU : x ∈ U := sliceCube_subset_boxNbhd (k := k) (l := k) (by linarith) 0
      ⟨fun _ hi => by omega, fun i _ hi => hx.1 i hi, fun i hi => hx.2 i hi⟩
    have hGx : G x = sec 0 x := by simp [G, hχ_one x hxU]
    have hp0 : projCoord (k - k) x = 0 := by
      funext i; simp [projCoord]
    have hd := hdist x hx
    rw [hp0] at hd
    rw [id_eq, hGx]
    exact ⟨hd, hd⟩

end HolonomicApprox

/-! ### 7. Main Theorem 3C-2: `OpenManifoldSubmersionHPrinciple` -/

section OpenSubmersion

/-- Smooth diffeomorphism `ℝ → (-ρ/2, ρ/2)`: `t ↦ (ρ / 2) * (t / √(1 + t²))`. -/
def squash (ρ t : ℝ) : ℝ := (ρ / 2) * (t / Real.sqrt (1 + t ^ 2))

/-- Smooth inverse `(-ρ/2, ρ/2) → ℝ`: `s ↦ (2s/ρ) / √(1 - (2s/ρ)²)`. -/
def unsquash (ρ s : ℝ) : ℝ := (2 * s / ρ) / Real.sqrt (1 - (2 * s / ρ) ^ 2)

lemma squash_contDiff (ρ : ℝ) : ContDiff ℝ ∞ (squash ρ) := by
  refine contDiff_const.mul (contDiff_id.div ?_ fun t => ?_)
  · exact (contDiff_const.add (contDiff_id.pow 2)).sqrt fun t => by positivity
  · exact ne_of_gt (Real.sqrt_pos.mpr (by positivity))

lemma squash_abs_lt {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) : |squash ρ t| < ρ / 2 := by
  have hsq_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hlt : |t| < Real.sqrt (1 + t ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith)
  simp only [squash, abs_mul, abs_div, abs_of_pos (by linarith : 0 < ρ / 2), abs_of_pos hsq_pos]
  have hdiv : |t| / Real.sqrt (1 + t ^ 2) < 1 := (div_lt_one hsq_pos).mpr hlt
  nlinarith

lemma unsquash_contDiffOn {ρ : ℝ} (hρ : 0 < ρ) :
    ContDiffOn ℝ ∞ (unsquash ρ) (Ioo (-ρ / 2) (ρ / 2)) := by
  intro s hs
  have hu_lt : |2 * s / ρ| < 1 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hρ, div_lt_one hρ]
    have habs : |s| < ρ / 2 := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    linarith
  have hpos : 0 < 1 - (2 * s / ρ) ^ 2 := by
    have hsq : (2 * s / ρ) ^ 2 < 1 := by nlinarith [abs_lt.mp hu_lt]
    linarith
  have hu_cd : ContDiffAt ℝ ∞ (fun x : ℝ => 2 * x / ρ) s :=
    (contDiffAt_const.mul contDiffAt_id).div_const ρ
  have hden_cd : ContDiffAt ℝ ∞ (fun x : ℝ => Real.sqrt (1 - (2 * x / ρ) ^ 2)) s :=
    (contDiffAt_const.sub (hu_cd.pow 2)).sqrt (ne_of_gt hpos)
  exact (hu_cd.div hden_cd (ne_of_gt (Real.sqrt_pos.mpr hpos))).contDiffWithinAt

lemma unsquash_squash {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) : unsquash ρ (squash ρ t) = t := by
  have hsq_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h1_pos : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hu : 2 * squash ρ t / ρ = t / Real.sqrt (1 + t ^ 2) := by
    simp only [squash]; field_simp [ne_of_gt hρ]
  have h1mu : 1 - (t / Real.sqrt (1 + t ^ 2)) ^ 2 = 1 / (1 + t ^ 2) := by
    rw [div_pow, Real.sq_sqrt (le_of_lt h1_pos)]
    field_simp [ne_of_gt h1_pos]; ring
  simp only [unsquash, hu, h1mu, Real.sqrt_div zero_le_one, Real.sqrt_one]
  field_simp [ne_of_gt hsq_pos]

lemma squash_unsquash {ρ : ℝ} (hρ : 0 < ρ) {s : ℝ} (hs : s ∈ Ioo (-ρ / 2) (ρ / 2)) :
    squash ρ (unsquash ρ s) = s := by
  set u := 2 * s / ρ
  have hu_lt : |u| < 1 := by
    simp only [u, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hρ, div_lt_one hρ]
    have habs : |s| < ρ / 2 := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    linarith
  have hpos : 0 < 1 - u ^ 2 := by nlinarith [abs_lt.mp hu_lt]
  have hsq_pos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr hpos
  have h1pu : 1 + (u / Real.sqrt (1 - u ^ 2)) ^ 2 = 1 / (1 - u ^ 2) := by
    rw [div_pow, Real.sq_sqrt (le_of_lt hpos)]
    field_simp [ne_of_gt hpos]; ring
  have hquot : (u / Real.sqrt (1 - u ^ 2)) / Real.sqrt (1 + (u / Real.sqrt (1 - u ^ 2)) ^ 2) = u := by
    rw [h1pu, Real.sqrt_div zero_le_one, Real.sqrt_one]
    field_simp [ne_of_gt hsq_pos]
  simp only [squash, unsquash]
  change (ρ / 2) * ((u / Real.sqrt (1 - u ^ 2)) / Real.sqrt (1 + (u / Real.sqrt (1 - u ^ 2)) ^ 2)) = s
  rw [hquot]
  simp only [u]
  field_simp [ne_of_gt hρ]

/-- Main Theorem 3C-2: Open-Manifold and Submersion h-Principle for isotropic and submersion metrics. -/
theorem open_manifold_submersion_h_principle : OpenManifoldSubmersionHPrinciple := by
  intro n qp qm hn hq
  obtain ⟨r_jet, S, hHol⟩ := holonomic_r_approximation n (n - 1) qp qm hn (by omega) hq
  let η := stdSig qp qm
  refine ⟨r_jet, S, ?_, ?_⟩
  · -- Part 1: Isotropic metrics (`g = 0`) on all of `ℝ^n`!
    intro g hg F
    obtain ⟨h, U, G₁, _, _, hU_open, hU_sub, hG₁_sm, hG₁_sol, hG₁_reg, _⟩ :=
      hHol g (Or.inl hg) F 1 1 zero_lt_one zero_lt_one
    have h0_cube : (0 : R n) ∈ stdCube n (n - 1) :=
      ⟨fun _ _ => ⟨le_rfl, zero_le_one⟩, fun _ _ => rfl⟩
    let y₀ : R n := h 0
    have hy₀U : y₀ ∈ U := hU_sub ⟨0, h0_cube, rfl⟩
    obtain ⟨ρ, hρ_pos, hball_sub⟩ := Metric.isOpen_iff.mp hU_open y₀ hy₀U
    -- Coordinatewise diffeomorphism `ψ : R n → Metric.ball y₀ (ρ / 2) ⊆ U`!
    let ψ : R n → R n := fun x i => y₀ i + squash ρ (x i)
    let ψ_inv : R n → R n := fun y i => unsquash ρ (y i - y₀ i)
    have hψ_cd : ContDiff ℝ ∞ ψ :=
      contDiff_pi.mpr fun i => contDiff_const.add ((squash_contDiff ρ).comp (coordProj i).contDiff)
    have hψ_maps : ∀ x, ψ x ∈ Metric.ball y₀ (ρ / 2) := by
      intro x
      rw [Metric.mem_ball, dist_pi_lt_iff (by linarith)]
      intro i
      simpa [ψ, Real.dist_eq] using squash_abs_lt hρ_pos (x i)
    have hψ_inv_cd : ContDiffOn ℝ ∞ ψ_inv (Metric.ball y₀ (ρ / 2)) := by
      rw [contDiffOn_pi]
      intro i y hy
      have hyi : y i - y₀ i ∈ Ioo (-ρ / 2) (ρ / 2) := by
        rw [Metric.mem_ball, dist_pi_lt_iff (by linarith)] at hy
        have hi := hy i; rw [Real.dist_eq, abs_lt] at hi
        exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
      have h1 : ContDiffAt ℝ ∞ (unsquash ρ) (y i - y₀ i) :=
        (unsquash_contDiffOn hρ_pos _ hyi).contDiffAt (isOpen_Ioo.mem_nhds hyi)
      have h2 : ContDiffAt ℝ ∞ (fun u : R n => u i - y₀ i) y :=
        ((coordProj i).contDiff.sub contDiff_const).contDiffAt
      exact (h1.comp y h2).contDiffWithinAt
    let ψ_oph : OpenPartialHomeomorph (R n) (R n) :=
      { toFun := ψ
        invFun := ψ_inv
        source := Set.univ
        target := Metric.ball y₀ (ρ / 2)
        map_source' := fun x _ => hψ_maps x
        map_target' := fun _ _ => trivial
        left_inv' := fun x _ => by
          funext i; simp [ψ, ψ_inv, unsquash_squash hρ_pos]
        right_inv' := fun y hy => by
          funext i
          have hyi : y i - y₀ i ∈ Ioo (-ρ / 2) (ρ / 2) := by
            rw [Metric.mem_ball, dist_pi_lt_iff (by linarith)] at hy
            have hi := hy i; rw [Real.dist_eq, abs_lt] at hi
            exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
          simp [ψ, ψ_inv, squash_unsquash hρ_pos hyi]
        open_source := isOpen_univ
        open_target := Metric.isOpen_ball
        continuousOn_toFun := hψ_cd.continuous.continuousOn
        continuousOn_invFun := hψ_inv_cd.continuousOn }
    let G : R n → R (qp + qm) := G₁ ∘ ψ
    refine ⟨G, smoothMap_rn_iff.mpr ((smoothMap_rn_iff.mp hG₁_sm).comp hψ_cd), ?_, ?_⟩
    · rw [solvesSig_rn_iff]
      intro x _
      have hψxU : ψ x ∈ U := hball_sub (Metric.ball_subset_ball (by linarith) (hψ_maps x))
      have hG₁x : phiSig η G₁ (ψ x) = 0 := by
        have h1 := solvesSig_rn_iff.mp hG₁_sol (ψ x) hψxU
        have h2 := hg (reflChart n) (x := ψ x) trivial
        simpa [zeroTensor] using h1.trans h2
      have hgx : g (reflChart n) x = 0 := by
        simpa [zeroTensor] using hg (reflChart n) (x := x) trivial
      funext i j
      rw [hgx, phiSig_comp ((smoothMap_rn_iff.mp hG₁_sm).differentiable (by simp) (ψ x))
        (hψ_cd.differentiable (by simp) x) i j, hG₁x]
      simp
    · rw [regularInv_rn_iff]
      intro x _
      have hψxU : ψ x ∈ U := hball_sub (Metric.ball_subset_ball (by linarith) (hψ_maps x))
      exact jet_comp_mem_omegaInvLoc (ψ := ψ_oph) trivial hψ_cd.contDiffOn hψ_inv_cd
        (smoothMap_rn_iff.mp hG₁_sm).contDiffAt
        (regularInv_rn_iff.mp hG₁_reg (ψ x) hψxU)
  · -- Part 2: Submersion metrics (`IsSubmersionMetricRn hn g`) on `openSlab n = (0, 1)^{n-1} × ℝ`!
    intro g hg F
    obtain ⟨h, U, G₁, hh_vert, _, hU_open, hU_sub, hG₁_sm, hG₁_sol, hG₁_reg, _⟩ :=
      hHol g (Or.inr hg) F 1 1 zero_lt_one zero_lt_one
    rcases hh_vert with ⟨φ, hφ_cd, hh_eq, _, _⟩
    let lastIdx : Fin n := ⟨n - 1, by omega⟩
    -- Compact image `h '' stdCube n (n - 1) ⊆ U` has a uniform vertical radius `ρ > 0` inside `U`!
    have hK_comp : IsCompact (h '' stdCube n (n - 1)) := by
      have hh_cont : Continuous h := by
        refine continuous_pi fun i => ?_
        have hcoord : (fun x => h x i) = fun x => if i.val + 1 = n then x i + φ x else x i :=
          funext fun x => congrFun (hh_eq x) i
        rw [hcoord]
        by_cases hi : i.val + 1 = n
        · simp only [hi, ↓reduceIte]; exact (continuous_apply i).add hφ_cd.continuous
        · simp only [hi, ↓reduceIte]; exact continuous_apply i
      exact (stdCube_isCompact n (n - 1)).image hh_cont
    obtain ⟨ρ, hρ_pos, hthick⟩ := hK_comp.exists_thickening_subset_open hU_open hU_sub
    -- Fiberwise diffeomorphism `ψ(x', t) = (x', φ(x', 0) + squash ρ t)`!
    let projBase : R n → R n := fun x i => if i.val + 1 = n then 0 else x i
    have hprojBase_cd : ContDiff ℝ ∞ projBase := by
      refine contDiff_pi.mpr fun i => ?_
      by_cases hi : i.val + 1 = n
      · simp only [projBase, hi, ↓reduceIte]; exact contDiff_const
      · simp only [projBase, hi, ↓reduceIte]; exact (coordProj i).contDiff
    let ψ : R n → R n := fun x i =>
      if i.val + 1 = n then φ (projBase x) + squash ρ (x i) else x i
    let ψ_inv : R n → R n := fun y i =>
      if i.val + 1 = n then unsquash ρ (y i - φ (projBase y)) else y i
    let V_target : Set (R n) := {y : R n | y lastIdx - φ (projBase y) ∈ Ioo (-ρ / 2) (ρ / 2)}
    have hV_open : IsOpen V_target :=
      isOpen_Ioo.preimage ((continuous_apply lastIdx).sub (hφ_cd.continuous.comp hprojBase_cd.continuous))
    have hψ_fib (x : R n) (i : Fin n) (hi : i.val + 1 < n) : ψ x i = x i := by
      simp [ψ, show i.val + 1 ≠ n by omega]
    have hproj_ψ (x : R n) : projBase (ψ x) = projBase x := by
      funext i
      by_cases hi : i.val + 1 = n
      · simp [projBase, hi]
      · simp [projBase, ψ, hi]
    have hproj_ψinv (y : R n) : projBase (ψ_inv y) = projBase y := by
      funext i
      by_cases hi : i.val + 1 = n
      · simp [projBase, hi]
      · simp [projBase, ψ_inv, hi]
    have hψ_cd : ContDiff ℝ ∞ ψ := by
      refine contDiff_pi.mpr fun i => ?_
      by_cases hi : i.val + 1 = n
      · simp only [ψ, hi, ↓reduceIte]
        exact (hφ_cd.comp hprojBase_cd).add ((squash_contDiff ρ).comp (coordProj i).contDiff)
      · simp only [ψ, hi, ↓reduceIte]
        exact (coordProj i).contDiff
    have hψ_inv_cd : ContDiffOn ℝ ∞ ψ_inv V_target := by
      rw [contDiffOn_pi]
      intro i y hy
      by_cases hi : i.val + 1 = n
      · simp only [ψ_inv, hi, ↓reduceIte]
        have hi_eq : i = lastIdx := Fin.ext (by dsimp [lastIdx]; omega)
        subst hi_eq
        have h1 : ContDiffAt ℝ ∞ (unsquash ρ) (y lastIdx - φ (projBase y)) :=
          (unsquash_contDiffOn hρ_pos _ hy).contDiffAt (isOpen_Ioo.mem_nhds hy)
        have h2 : ContDiffAt ℝ ∞ (fun u : R n => u lastIdx - φ (projBase u)) y :=
          ((coordProj lastIdx).contDiff.sub (hφ_cd.comp hprojBase_cd)).contDiffAt
        exact (h1.comp y h2).contDiffWithinAt
      · simp only [ψ_inv, hi, ↓reduceIte]
        exact (coordProj i).contDiff.contDiffWithinAt
    let ψ_oph : OpenPartialHomeomorph (R n) (R n) :=
      { toFun := ψ
        invFun := ψ_inv
        source := Set.univ
        target := V_target
        map_source' := fun x _ => by
          have hlast : lastIdx.val + 1 = n := by dsimp [lastIdx]; omega
          have hlt := abs_lt.mp (squash_abs_lt hρ_pos (x lastIdx))
          simp only [V_target, mem_ofPred_eq, ψ, hlast, ↓reduceIte, hproj_ψ, add_sub_cancel_left, mem_Ioo]
          exact ⟨by linarith [hlt.1], hlt.2⟩
        map_target' := fun _ _ => trivial
        left_inv' := fun x _ => by
          funext i
          by_cases hi : i.val + 1 = n
          · simp [ψ, ψ_inv, hi, hproj_ψ, unsquash_squash hρ_pos]
          · simp [ψ, ψ_inv, hi]
        right_inv' := fun y hy => by
          funext i
          by_cases hi : i.val + 1 = n
          · have hi_eq : i = lastIdx := Fin.ext (by dsimp [lastIdx]; omega)
            subst hi_eq
            simp [ψ, ψ_inv, hi, hproj_ψinv, squash_unsquash hρ_pos hy]
          · simp [ψ, ψ_inv, hi]
        open_source := isOpen_univ
        open_target := hV_open
        continuousOn_toFun := hψ_cd.continuous.continuousOn
        continuousOn_invFun := hψ_inv_cd.continuousOn }
    -- Every `x ∈ openSlab n` maps into `U` via `ψ`!
    have hψ_slab : ∀ x ∈ openSlab n, ψ x ∈ U := by
      intro x hx
      apply hthick
      rw [Metric.mem_thickening_iff]
      have hpb_mem : projBase x ∈ stdCube n (n - 1) := by
        refine ⟨fun i hi => ?_, fun i hi => by simp [projBase, show i.val + 1 = n by omega]⟩
        have hlt : i.val + 1 < n := by omega
        have hne : i.val + 1 ≠ n := by omega
        have hxi := hx i hlt
        simp only [projBase, hne, ↓reduceIte, mem_Icc]
        exact ⟨le_of_lt hxi.1, le_of_lt hxi.2⟩
      refine ⟨h (projBase x), ⟨projBase x, hpb_mem, rfl⟩, ?_⟩
      rw [dist_pi_lt_iff hρ_pos]
      intro i
      rw [Real.dist_eq, congrFun (hh_eq (projBase x)) i]
      by_cases hi : i.val + 1 = n
      · simp only [ψ, projBase, hi, ↓reduceIte, zero_add]
        have hlt := squash_abs_lt hρ_pos (x i)
        simpa [add_sub_cancel_left] using lt_trans hlt (by linarith)
      · simp [ψ, projBase, hi, hρ_pos]
    let G : R n → R (qp + qm) := G₁ ∘ ψ
    refine ⟨G, smoothMap_rn_iff.mpr ((smoothMap_rn_iff.mp hG₁_sm).comp hψ_cd), ?_, ?_⟩
    · rw [solvesSig_rn_iff]
      intro x hx
      have hψxU : ψ x ∈ U := hψ_slab x hx
      exact phiSig_comp_fiberwise (Or.inr hg) hψ_fib
        ((smoothMap_rn_iff.mp hG₁_sm).differentiable (by simp) (ψ x))
        (hψ_cd.differentiable (by simp) x)
        (solvesSig_rn_iff.mp hG₁_sol (ψ x) hψxU)
    · rw [regularInv_rn_iff]
      intro x hx
      have hψxU : ψ x ∈ U := hψ_slab x hx
      exact jet_comp_mem_omegaInvLoc (ψ := ψ_oph) trivial hψ_cd.contDiffOn hψ_inv_cd
        (smoothMap_rn_iff.mp hG₁_sm).contDiffAt
        (regularInv_rn_iff.mp hG₁_reg (ψ x) hψxU)

end OpenSubmersion

end Gromov.EqualMetrics
end
