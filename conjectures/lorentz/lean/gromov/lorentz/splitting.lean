module

public import gromov.lorentz.lorentzian_lifting
public import Mathlib.LinearAlgebra.Projection

@[expose] public section

/-!
Objective 2, Part 2: Clean tangent variation splitting (`V = R_X (L_X V) + (V - R_X (L_X V))`)
into metric-evolving lifts and metric-preserving isometric bendings, with support preservation
and two-sided short-time nonlinear integration (`HasDerivAt`) of both summands.

Architecture:
1. Linearity, `same`-invariance, and locality of `flipSig η ∘ glue C ρ A b X` on smooth tensors,
   extended to a globally linear `same`-invariant operator `inv : Tensors n M → (M → R q)` via
   quotienting by `same · 0` and taking a linear complement of the smooth tensor subspace.
2. Exact direct-sum splitting `V = V_evol + V_bend` with idempotence and support preservation.
3. Unified two-sided nonlinear integration theorem `integrate_variationSig` using `local_estimateSig`
   with the exact quadratic-remainder invariant `gcur a = G_target (s.re a) + (s.time a.1)^2 • rem`,
   yielding the `O(|t|^{3/2})` bound and `HasDerivAt` at `t = 0`.
4. Final theorem `lorentzian_splitting_and_integration : LorentzianSplittingAndIntegration`.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets Gromov.Nash Gromov.Lifting Gromov.Patching
  Gromov.Universal

namespace Gromov.Lorentz

/-! ### 1. Linearity, `same`-invariance, and locality of `glue` on smooth tensors -/

section LinearRightInverse

variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]

private lemma partialMap_flipSig_smooth (η : Sig q) {V : M → R q} (hV : SmoothMap n V)
    (c : Chart n M) {x : R n} (hx : x ∈ c.val.target) (u : Fin n) (r : Fin q) :
    partialMap (fun p => flipSig η (V p)) c x u r = η r * partialMap V c x u r := by
  have hd : DifferentiableAt ℝ (localMap V c) x :=
    ((hV c).contDiffAt (c.val.open_target.mem_nhds hx)).differentiableAt (by simp)
  have hcomp : localMap (fun p => flipSig η (V p)) c = (flipSigCLM η) ∘ localMap V c := rfl
  have hfd : fderiv ℝ (localMap (fun p => flipSig η (V p)) c) x =
      (flipSigCLM η).comp (fderiv ℝ (localMap V c) x) := by
    rw [hcomp]
    exact ((flipSigCLM η).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  simp only [partialMap, hfd, ContinuousLinearMap.comp_apply]
  rfl

private lemma weighted_smooth [IsManifold 𝓘(ℝ, R n) ∞ M] (ρ : Partition n M) (i : ℕ)
    {h : Tensors n M} (hh : SmoothTensor h) (c : Chart n M) {x : R n} (hx : x ∈ c.val.target) :
    ContDiffAt ℝ ∞ (Targets.weighted ρ i h c) x := by
  have hρc : ContDiffAt ℝ ∞ (fun y => ρ i (c.val.symm y)) x :=
    scalar_of_smooth (ρ i).contMDiff c ⟨x, hx⟩
  exact hρc.smul ((hh.1 c).contDiffAt (c.val.open_target.mem_nhds hx))

private lemma jet_add_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : R n → F} {x : R n} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (k : ℕ) :
    jet k (f + g) x = jet k f x + jet k g x := by
  funext j
  exact iteratedFDeriv_add_apply (hf.of_le (by simp)) (hg.of_le (by simp))

private lemma jet_smul_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : ℝ) {f : R n → F} {x : R n} (hf : ContDiffAt ℝ ∞ f x) (k : ℕ) :
    jet k (a • f) x = a • jet k f x := by
  funext j
  exact iteratedFDeriv_const_smul_apply (hf.of_le (by simp))

private lemma glue_add [IsManifold 𝓘(ℝ, R n) ∞ M]
    (C : Cover n M) (ρ : Partition n M) (A : Plan.System n q) (b : RingX n q)
    (X : M → R q) {h₁ h₂ : Tensors n M} (hh₁ : SmoothTensor h₁) (hh₂ : SmoothTensor h₂) :
    glue C ρ A b X (h₁ + h₂) = glue C ρ A b X h₁ + glue C ρ A b X h₂ := by
  funext p
  simp only [glue, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold piece
  dsimp only
  split_ifs with hp
  · have hsum : Targets.weighted ρ i (h₁ + h₂) (C.chart i) =
        Targets.weighted ρ i h₁ (C.chart i) + Targets.weighted ρ i h₂ (C.chart i) := by
      funext y
      simp only [Targets.weighted, Pi.add_apply, smul_add]
    have hx : (C.chart i).val p ∈ (C.chart i).val.target := (C.chart i).val.map_source hp
    rw [hsum, displacement, displacement, displacement,
      jet_add_smooth (weighted_smooth ρ i hh₁ (C.chart i) hx)
        (weighted_smooth ρ i hh₂ (C.chart i) hx), map_add]
  · simp

private lemma glue_smul [IsManifold 𝓘(ℝ, R n) ∞ M]
    (C : Cover n M) (ρ : Partition n M) (A : Plan.System n q) (b : RingX n q)
    (X : M → R q) (a : ℝ) {h : Tensors n M} (hh : SmoothTensor h) :
    glue C ρ A b X (a • h) = a • glue C ρ A b X h := by
  funext p
  simp only [glue, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold piece
  dsimp only
  split_ifs with hp
  · have hsc : Targets.weighted ρ i (a • h) (C.chart i) = a • Targets.weighted ρ i h (C.chart i) := by
      funext y r s
      simp only [Targets.weighted, Pi.smul_apply, smul_eq_mul]
      ring
    have hx : (C.chart i).val p ∈ (C.chart i).val.target := (C.chart i).val.map_source hp
    rw [hsc, displacement, displacement,
      jet_smul_smooth a (weighted_smooth ρ i hh (C.chart i) hx), map_smul]
  · simp

private lemma glue_same (C : Cover n M) (ρ : Partition n M) (A : Plan.System n q) (b : RingX n q)
    (X : M → R q) {h₁ h₂ : Tensors n M} (hs : same h₁ h₂) :
    glue C ρ A b X h₁ = glue C ρ A b X h₂ := by
  funext p
  simp only [glue]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold piece
  dsimp only
  split_ifs with hp
  · have hx : (C.chart i).val p ∈ (C.chart i).val.target := (C.chart i).val.map_source hp
    have heq : Targets.weighted ρ i h₁ (C.chart i) =ᶠ[𝓝 ((C.chart i).val p)]
        Targets.weighted ρ i h₂ (C.chart i) := by
      filter_upwards [(C.chart i).val.open_target.eventually_mem hx] with y hy
      simp only [Targets.weighted, hs (C.chart i) hy]
    have hjet : jet (Expr.budget A b) (Targets.weighted ρ i h₁ (C.chart i)) ((C.chart i).val p) =
        jet (Expr.budget A b) (Targets.weighted ρ i h₂ (C.chart i)) ((C.chart i).val p) :=
      funext fun j => (heq.iteratedFDeriv ℝ j.val).eq_of_nhds
    simp only [displacement, hjet]
  · rfl

private lemma glue_local (C : Cover n M) (ρ : Partition n M) (A : Plan.System n q) (b : RingX n q)
    (X : M → R q) {h : Tensors n M} {O : Set M} (hO : IsOpen O)
    (hz : ∀ c : Chart n M, ∀ x ∈ c.val.target, c.val.symm x ∈ O → h c x = 0) :
    EqOn (glue C ρ A b X h) 0 O := by
  intro p hpO
  simp only [glue, Pi.zero_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold piece
  dsimp only
  split_ifs with hp
  · have hx : (C.chart i).val p ∈ (C.chart i).val.target := (C.chart i).val.map_source hp
    have heq : Targets.weighted ρ i h (C.chart i) =ᶠ[𝓝 ((C.chart i).val p)] 0 := by
      have hopen : IsOpen ((C.chart i).val.target ∩ (C.chart i).val.symm ⁻¹' O) :=
        (C.chart i).val.symm.isOpen_inter_preimage hO
      have hmem : (C.chart i).val p ∈ (C.chart i).val.target ∩ (C.chart i).val.symm ⁻¹' O :=
        ⟨hx, by change (C.chart i).val.symm ((C.chart i).val p) ∈ O; rwa [(C.chart i).val.left_inv hp]⟩
      filter_upwards [hopen.eventually_mem hmem] with y ⟨hyt, hyO⟩
      simp only [Targets.weighted, hz (C.chart i) y hyt hyO, smul_zero, Pi.zero_apply]
    have hjet : jet (Expr.budget A b) (Targets.weighted ρ i h (C.chart i)) ((C.chart i).val p) = 0 :=
      jet_zero heq
    simp only [displacement, hjet, map_zero]
  · rfl

lemma flipSig_add {η : Sig q} (u v : R q) : flipSig η (u + v) = flipSig η u + flipSig η v := by
  funext r; simp [flipSig, mul_add]

lemma flipSig_smul {η : Sig q} (a : ℝ) (u : R q) : flipSig η (a • u) = a • flipSig η u := by
  funext r; simp [flipSig]; ring

lemma flipSig_zero {η : Sig q} : flipSig η (0 : R q) = 0 := by
  funext r; simp [flipSig]

lemma linearizedSig_tensor [IsManifold 𝓘(ℝ, R n) ∞ M] {η : Sig q} {X V : M → R q}
    (hX : SmoothMap n X) (hV : SmoothMap n V) :
    SmoothTensor (linearizedSig (n := n) η X V) := by
  have hflip : SmoothMap n (fun p => flipSig η (V p)) := fun c =>
    (flipSigCLM η).contDiff.comp_contDiffOn (hV c)
  have hXplusV := metric_tensor (hX.add hflip)
  have hXmet := metric_tensor hX
  have hVmet := metric_tensor hflip
  have hpol : same (linearizedSig (n := n) η X V)
      (metric (X + fun p => flipSig η (V p)) - metric X - metric (fun p => flipSig η (V p))) := by
    intro c x hx
    funext i j
    have hdx : DifferentiableAt ℝ (localMap X c) x :=
      ((hX c).contDiffAt (c.val.open_target.mem_nhds hx)).differentiableAt (by simp)
    have hdv : DifferentiableAt ℝ (localMap (fun p => flipSig η (V p)) c) x :=
      ((hflip c).contDiffAt (c.val.open_target.mem_nhds hx)).differentiableAt (by simp)
    have hsum_part (u : Fin n) (r : Fin q) :
        partialMap (X + fun p => flipSig η (V p)) c x u r =
          partialMap X c x u r + partialMap (fun p => flipSig η (V p)) c x u r := by
      simp only [partialMap]
      have hl : localMap (X + fun p => flipSig η (V p)) c =
          localMap X c + localMap (fun p => flipSig η (V p)) c := rfl
      rw [hl, fderiv_add hdx hdv]
      rfl
    simp only [linearizedSig, Pi.sub_apply, metric, hsum_part,
      partialMap_flipSig_smooth η hV c hx, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  have hsub : SmoothTensor (metric (n := n) (X + fun p => flipSig η (V p)) - metric X -
      metric (fun p => flipSig η (V p))) := (hXplusV.sub hXmet).sub hVmet
  refine ⟨fun c => (hsub.1 c).congr (fun x hx => hpol c hx),
    fun c x hx i j => by rw [hpol c hx]; exact hsub.2.1 c x hx i j,
    fun c d x hx hd i j => ?_⟩
  rw [hpol c hx, hsub.2.2 c d x hx hd i j]
  have hd_tgt : d.val (c.val.symm x) ∈ d.val.target := d.val.map_source hd
  simp only [hpol d hd_tgt]

lemma linearizedSig_add {η : Sig q} {X V₁ V₂ : M → R q} (hV₁ : SmoothMap n V₁) (hV₂ : SmoothMap n V₂) :
    same (linearizedSig (n := n) η X (V₁ + V₂))
      (linearizedSig (n := n) η X V₁ + linearizedSig (n := n) η X V₂) := by
  intro c x hx
  funext i j
  have hd1 : DifferentiableAt ℝ (localMap V₁ c) x :=
    ((hV₁ c).contDiffAt (c.val.open_target.mem_nhds hx)).differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (localMap V₂ c) x :=
    ((hV₂ c).contDiffAt (c.val.open_target.mem_nhds hx)).differentiableAt (by simp)
  have hpart (u : Fin n) (r : Fin q) :
      partialMap (V₁ + V₂) c x u r = partialMap V₁ c x u r + partialMap V₂ c x u r := by
    simp only [partialMap]
    have hl : localMap (V₁ + V₂) c = localMap V₁ c + localMap V₂ c := rfl
    rw [hl, fderiv_add hd1 hd2]; rfl
  simp only [linearizedSig, Pi.add_apply, hpart, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => by ring

lemma linearizedSig_sub {η : Sig q} {X V₁ V₂ : M → R q} (hV₁ : SmoothMap n V₁) (hV₂ : SmoothMap n V₂) :
    same (linearizedSig (n := n) η X (V₁ - V₂))
      (linearizedSig (n := n) η X V₁ - linearizedSig (n := n) η X V₂) := by
  intro c x hx
  funext i j
  have hd1 : DifferentiableAt ℝ (localMap V₁ c) x :=
    ((hV₁ c).contDiffAt (c.val.open_target.mem_nhds hx)).differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (localMap V₂ c) x :=
    ((hV₂ c).contDiffAt (c.val.open_target.mem_nhds hx)).differentiableAt (by simp)
  have hpart (u : Fin n) (r : Fin q) :
      partialMap (V₁ - V₂) c x u r = partialMap V₁ c x u r - partialMap V₂ c x u r := by
    simp only [partialMap]
    have hl : localMap (V₁ - V₂) c = localMap V₁ c - localMap V₂ c := rfl
    rw [hl, fderiv_sub hd1 hd2]; rfl
  simp only [linearizedSig, Pi.sub_apply, hpart, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => by ring

/-- Build a globally linear, `same`-invariant right inverse `inv : Tensors n M → (M → R q)`
that coincides with `fun p => flipSig η (glue C ρ A b X h p)` on all smooth tensors. -/
theorem exists_linear_same_inv [T2Space M] [IsManifold 𝓘(ℝ, R n) ∞ M]
    {η : Sig q} (hη : IsUnitSig η)
    {C : Cover n M} {ρ : Partition n M} {A : Plan.System n q} {b : RingX n q}
    (hρ : Inside ρ C) (hA : Plan.Inverts A b)
    {X : M → R q} (hX : X ∈ C.admissible b (Expr.budget A b)) :
    ∃ inv : Tensors n M → (M → R q),
      (∀ h₁ h₂, inv (h₁ + h₂) = inv h₁ + inv h₂) ∧
      (∀ a : ℝ, ∀ h, inv (a • h) = a • inv h) ∧
      (∀ h₁ h₂, same h₁ h₂ → inv h₁ = inv h₂) ∧
      (∀ h, SmoothTensor h → inv h = fun p => flipSig η (glue C ρ A b X h p)) ∧
      (∀ h, SmoothTensor h → SmoothMap n (inv h)) ∧
      (∀ h, SmoothTensor h → same (linearizedSig (n := n) η X (inv h)) h) ∧
      (∀ h, SmoothTensor h → ∀ O : Set M, IsOpen O →
        (∀ c, ∀ x ∈ c.val.target, c.val.symm x ∈ O → h c x = 0) → EqOn (inv h) 0 O) := by
  let N : Submodule ℝ (Tensors n M) :=
    { carrier := {h | same h 0}
      add_mem' := fun h₁ h₂ c x hx => by
        simp only [Pi.add_apply, Pi.zero_apply, h₁ c hx, h₂ c hx, add_zero]
      zero_mem' := fun _ _ _ => rfl
      smul_mem' := fun a _ h c x hx => by
        simp only [Pi.smul_apply, Pi.zero_apply, h c hx, smul_zero] }
  let Q := Tensors n M ⧸ N
  let π : Tensors n M →ₗ[ℝ] Q := Submodule.mkQ N
  let Ssub : Submodule ℝ (Tensors n M) := SmoothTensorSubmodule n M
  let W : Submodule ℝ Q := Submodule.map π Ssub
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
  let L₀ : Ssub →ₗ[ℝ] (M → R q) :=
    { toFun := fun h p => flipSig η (glue C ρ A b X h.val p)
      map_add' := fun h₁ h₂ => by
        funext p
        simp only [Submodule.coe_add, glue_add C ρ A b X h₁.property h₂.property,
          Pi.add_apply, flipSig_add]
      map_smul' := fun a h => by
        funext p
        simp only [SetLike.val_smul, glue_smul C ρ A b X a h.property,
          RingHom.id_apply, Pi.smul_apply, flipSig_smul] }
  have hwell : ∀ (h₁ h₂ : Ssub), π h₁.val = π h₂.val → L₀ h₁ = L₀ h₂ := by
    intro h₁ h₂ heq
    have hdiff : h₁.val - h₂.val ∈ N := (Submodule.Quotient.eq N).mp heq
    have hs : same h₁.val h₂.val := fun c x hx => sub_eq_zero.mp (hdiff c hx)
    funext p
    dsimp [L₀]
    rw [glue_same C ρ A b X hs]
  have hlift : ∀ w : W, ∃ h : Ssub, π h.val = w.val := fun w => by
    obtain ⟨h, hh, heq⟩ := Submodule.mem_map.mp w.property
    exact ⟨⟨h, hh⟩, heq⟩
  let pick : W → Ssub := fun w => Classical.choose (hlift w)
  have hpick : ∀ w : W, π (pick w).val = w.val := fun w => Classical.choose_spec (hlift w)
  let LW : W →ₗ[ℝ] (M → R q) :=
    { toFun := fun w => L₀ (pick w)
      map_add' := fun w₁ w₂ => by
        have h1 : π (pick (w₁ + w₂)).val = π (pick w₁ + pick w₂).val := by
          rw [hpick, Submodule.coe_add, Submodule.coe_add, map_add, hpick, hpick]
        rw [hwell _ _ h1, map_add]
      map_smul' := fun a w => by
        have h1 : π (pick (a • w)).val = π (a • pick w).val := by
          rw [hpick, SetLike.val_smul, SetLike.val_smul, map_smul, hpick]
        rw [hwell _ _ h1, map_smul]
        rfl }
  let projW : Q →ₗ[ℝ] W :=
    (LinearMap.fst ℝ W W').comp (Submodule.prodEquivOfIsCompl W W' hcompl).symm.toLinearMap
  let invLin : Tensors n M →ₗ[ℝ] (M → R q) := LW.comp (projW.comp π)
  have hagree : ∀ h : Tensors n M, SmoothTensor h →
      invLin h = fun p => flipSig η (glue C ρ A b X h p) := by
    intro h hh
    let hs : Ssub := ⟨h, hh⟩
    let w : W := ⟨π h, Submodule.mem_map_of_mem hh⟩
    have hpw : projW (π h) = w := by
      change ((Submodule.prodEquivOfIsCompl W W' hcompl).symm (w : Q)).1 = w
      rw [Submodule.prodEquivOfIsCompl_symm_apply_left W W' hcompl w]
    change LW (projW (π h)) = L₀ hs
    rw [hpw]
    exact hwell (pick w) hs (hpick w)
  refine ⟨invLin, fun h₁ h₂ => invLin.map_add h₁ h₂, fun a h => invLin.map_smul a h, ?_,
    hagree, ?_, ?_, ?_⟩
  · intro h₁ h₂ hs
    have hdiff : h₁ - h₂ ∈ N := fun c x hx => sub_eq_zero.mpr (hs c hx)
    have hπ : π h₁ = π h₂ := (Submodule.Quotient.eq N).mpr hdiff
    change LW (projW (π h₁)) = LW (projW (π h₂))
    rw [hπ]
  · intro h hh
    rw [hagree h hh]
    intro c
    exact (flipSigCLM η).contDiff.comp_contDiffOn (glue_smooth hρ hX hh c)
  · intro h hh
    rw [hagree h hh]
    have hgl_sm : SmoothMap n (glue C ρ A b X h) := glue_smooth hρ hX hh
    have hlin := glue_inverse hρ hA hX hh
    intro c x hx
    have heq : linearizedSig (n := n) η X (fun p => flipSig η (glue C ρ A b X h p)) c x =
        linearized (n := n) X (glue C ρ A b X h) c x := by
      funext i j
      simp only [linearizedSig, linearized, partialMap_flipSig_smooth η hgl_sm c hx]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hr : η r * η r = 1 := by simpa [sq] using hη r
      calc η r * (partialMap X c x i r * (η r * partialMap (glue C ρ A b X h) c x j r) +
              partialMap X c x j r * (η r * partialMap (glue C ρ A b X h) c x i r))
          = (η r * η r) * (partialMap X c x i r * partialMap (glue C ρ A b X h) c x j r +
              partialMap X c x j r * partialMap (glue C ρ A b X h) c x i r) := by ring
        _ = _ := by rw [hr, one_mul]
    rw [heq]
    exact hlin c hx
  · intro h hh O hO hz p hpO
    rw [hagree h hh]
    simp only [Pi.zero_apply]
    have h0 : glue C ρ A b X h p = 0 := glue_local C ρ A b X hO hz hpO
    rw [h0, flipSig_zero]

end LinearRightInverse

/-! ### 2. Unified two-sided short-time nonlinear integration (`O(|t|^{3/2})` bound) -/

section NonlinearIntegration

variable {n q k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]

/-- Two-sided signed time `Time × Bool → ℝ`: `(t, true) ↦ t`, `(t, false) ↦ -t`. -/
def signedTime (a : Time × Bool) : ℝ :=
  if a.2 then a.1.val else -a.1.val

lemma continuous_signedTime : Continuous signedTime := by
  refine continuous_prod_of_discrete_right.mpr fun b => ?_
  cases b
  · exact continuous_subtypeVal.neg
  · exact continuous_subtypeVal

lemma signedTime_sq (a : Time × Bool) : signedTime a ^ 2 = a.1.val ^ 2 := by
  cases a with
  | mk t b => cases b <;> simp [signedTime]

lemma signedTime_zero (b : Bool) : signedTime (0, b) = 0 := by
  cases b <;> simp [signedTime]

lemma clip_time_zero (s : Clip) : s.time 0 = 0 :=
  congrArg Prod.fst (s.start (a := ()))

lemma metricSig_add_smul {η : Sig q} {X V : M → R q} (hX : SmoothMap n X) (hV : SmoothMap n V)
    (s : ℝ) :
    same (metricSig (n := n) η (X + s • V))
      (metricSig (n := n) η X + s • linearizedSig (n := n) η X V + s ^ 2 • metricSig (n := n) η V) := by
  intro c x hx
  funext i j
  have hdx : DifferentiableAt ℝ (localMap X c) x :=
    ((hX c).contDiffAt (c.val.open_target.mem_nhds hx)).differentiableAt (by simp)
  have hdv : DifferentiableAt ℝ (localMap V c) x :=
    ((hV c).contDiffAt (c.val.open_target.mem_nhds hx)).differentiableAt (by simp)
  have hpart (u : Fin n) (r : Fin q) :
      partialMap (X + s • V) c x u r = partialMap X c x u r + s * partialMap V c x u r := by
    simp only [partialMap]
    have hl : localMap (X + s • V) c = localMap X c + s • localMap V c := rfl
    rw [hl, fderiv_add hdx (hdv.const_smul s), fderiv_const_smul hdv]
    rfl
  simp only [metricSig, linearizedSig, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hpart,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => by ring

variable [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, R n) ∞ M]

/-- Inductive state for `O(|t|^{3/2})` tangent integration over compact `A ⊆ K`. -/
def CarriedTangent {η : Sig q} (X V : M → R q) (h : Tensors n M) (K : Set M)
    (A : Set M) : Prop :=
  ∃ (Y : Time × Bool → M → R q) (rem : Tensors n M) (W D : Set M) (s : Clip) (C_est : ℝ),
    0 ≤ C_est ∧ IsOpen W ∧ A ⊆ W ∧ IsCompact D ∧
    Maps n univ Y ∧ SmoothTensor rem ∧
    (∀ c : Chart n M, ∀ x ∈ c.val.target, c.val.symm x ∈ W → rem c x = 0) ∧
    (∀ c : Chart n M, ∀ x ∈ c.val.target, c.val.symm x ∉ K → rem c x = 0) ∧
    (∀ a, SolvesSig η univ
      (metricSig (n := n) η X + signedTime (s.re a) • h + (s.time a.1).val ^ 2 • rem) (Y a)) ∧
    (∀ b, Y (0, b) = X) ∧
    (∀ a, EqOn (Y a) X Dᶜ) ∧
    (∀ a p, ‖Y a p - (X p + signedTime (s.re a) • V p)‖ ≤
      C_est * ((s.time a.1).val * Real.sqrt (s.time a.1).val))

/-- Single-chart step for `CarriedTangent` using `local_estimateSig`. -/
private theorem carriedTangent_step {η : Sig q} {C : Cover n M} {S : MachineSig (n := n) η k}
    {X V : M → R q} {h : Tensors n M} {K A B : Set M}
    (hX_mem : X ∈ ClassOfSig C S) (hh : SmoothTensor h)
    (prev : CarriedTangent (η := η) X V h K A) (hB : IsCompact B) {i : ℕ}
    (hi : B ⊆ interior (C.K i)) :
    CarriedTangent (η := η) X V h K (A ∪ B) := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  obtain ⟨Y, rem, W, D, s, C_est, hC0, hW, hAW, hD, hY, hrem, hremW, hremK, hsol, hY0, hYoff,
    hest⟩ := prev
  have hv : IsOpen (interior (C.K i)) := isOpen_interior
  obtain ⟨F, hF, hBF, hFv⟩ := exists_compact_between hB hv hi
  obtain ⟨L, hL, hFL, hLv⟩ := exists_compact_between hF hv hFv
  obtain ⟨χ, hχ, hχ0, _⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ, R n) (n := ⊤) hB.isClosed hBF
  let O : Set M := interior {y | χ y = 1}
  have hO : IsOpen O := isOpen_interior
  have hBO : B ⊆ O := subset_interior_iff_mem_nhdsSet.mpr hχ
  let rem_next : Tensors n M := fun c x => (1 - χ (c.val.symm x)) • rem c x
  have hrem_next_smooth : SmoothTensor rem_next := by
    refine ⟨fun c => ?_, fun c x hx a b => ?_, fun c d x hx hd a b => ?_⟩
    · have h1χ : ContDiffOn ℝ ∞ (fun x => (1 : ℝ) - χ (c.val.symm x)) c.val.target :=
        contDiffOn_const.sub fun x hx => (scalar_of_smooth χ.contMDiff c ⟨x, hx⟩).contDiffWithinAt
      exact h1χ.smul (hrem.1 c)
    · simp only [rem_next, Pi.smul_apply, smul_eq_mul, hrem.2.1 c x hx a b]
    · have hχ_eq : χ (d.val.symm (d.val (c.val.symm x))) = χ (c.val.symm x) := by
        rw [d.val.left_inv hd]
      simp only [rem_next, Pi.smul_apply, smul_eq_mul, hχ_eq, hrem.2.2 c d x hx hd a b,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  let d : Chart n M := C.chart i
  have hLC : L ⊆ C.K i := fun y hy => interior_subset (hLv hy)
  have hdL : L ⊆ d.val.source := hLC.trans (C.small_inside i)
  have hdF : F ⊆ d.val.source := (hFL.trans interior_subset).trans hdL
  let KF : Set (R n) := d.val '' F
  let KL : Set (R n) := d.val '' L
  have hKF : IsCompact KF := hF.image_of_continuousOn (d.val.continuousOn.mono hdF)
  have hKL : IsCompact KL := hL.image_of_continuousOn (d.val.continuousOn.mono hdL)
  have hKFL : KF ⊆ interior KL :=
    (image_mono hFL).trans (interior_maximal (image_mono interior_subset)
      (d.val.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hdL)))
  have hKL_tgt : KL ⊆ d.val.target := by
    rintro _ ⟨y, hy, rfl⟩; exact d.val.map_source (hdL hy)
  let Xt : Time × Bool → R n → R q := fun a => localMap (Y a) d
  let g_next : Time × Bool → Tensors n M := fun a =>
    metricSig (n := n) η X + signedTime (s.re a) • h + (s.time a.1).val ^ 2 • rem_next
  let gt : Time × Bool → R n → Mat n := fun a y =>
    if y ∈ d.val.target then g_next a d y else phiSig η (Xt a) y
  have hXt : On KL Xt := fun a y hy => hY d y (hKL_tgt hy) trivial a
  have hgt_fam : On KL gt := by
    intro a y hy
    have hyt : y ∈ d.val.target := hKL_tgt hy
    have hXmet : Family (fun _ : Time × Bool => metricSig (n := n) η X d) a y :=
      Family.const ((d.val.open_target.eventually_mem hyt).mono fun z hz =>
        ((metricSig_tensor (η := η) hX_mem.1).1 d).contDiffAt (d.val.open_target.mem_nhds hz))
    have hh_fam : Family (fun _ : Time × Bool => h d) a y :=
      Family.const ((d.val.open_target.eventually_mem hyt).mono fun z hz =>
        (hh.1 d).contDiffAt (d.val.open_target.mem_nhds hz))
    have hrem_fam : Family (fun _ : Time × Bool => rem_next d) a y :=
      Family.const ((d.val.open_target.eventually_mem hyt).mono fun z hz =>
        (hrem_next_smooth.1 d).contDiffAt (d.val.open_target.mem_nhds hz))
    have hcont1 : Continuous (fun z : Time × Bool => signedTime (s.re z)) :=
      continuous_signedTime.comp s.continuous
    have hcont2 : Continuous (fun z : Time × Bool => (s.time z.1).val ^ 2) :=
      ((continuous_subtypeVal.comp s.cont).comp continuous_fst).pow 2
    have hsum := (hXmet.add (hh_fam.scale hcont1)).add (hrem_fam.scale hcont2)
    refine hsum.congr ?_
    filter_upwards [d.val.open_target.eventually_mem hyt] with z hz w
    simp [gt, g_next, hz]
  have hfit : ∀ b : Bool, ∀ y ∈ KL, jet k (Xt (0, b)) y ∈ S.domain := by
    rintro b _ ⟨y, hy, rfl⟩
    simp only [Xt, hY0 b]
    exact hX_mem.2 i y (hLC hy) trivial
  have hsym : ∀ a, ∀ y ∈ KL, ∀ᶠ z in 𝓝 y, ∀ u v, gt a z u v = gt a z v u := by
    intro a y hy
    filter_upwards [d.val.open_target.eventually_mem (hKL_tgt hy)] with z hz u v
    simp only [gt, g_next, hz, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      metricSig_symm η X d z u v, hh.2.1 d z hz u v, hrem_next_smooth.2.1 d z hz u v]
  have hoff : ∀ a, ∀ y ∉ KF, gt a y = phiSig η (Xt a) y := by
    intro a y hy
    unfold gt
    split_ifs with hyt
    · have hnotF : d.val.symm y ∉ F := fun hF' => hy ⟨_, hF', d.val.right_inv hyt⟩
      have h0 : χ (d.val.symm y) = 0 := hχ0 _ hnotF
      have hsol_y := hsol a d y hyt trivial
      change g_next a d y = metricSig (n := n) η (Y a) d y
      rw [hsol_y]
      simp [g_next, rem_next, h0]
    · rfl
  have hgt0 : ∀ b : Bool, gt (0, b) = phiSig η (Xt (0, b)) := by
    intro b
    funext y
    unfold gt
    split_ifs with hyt
    · have h0t : (s.time 0).val = 0 := congrArg Subtype.val (clip_time_zero s)
      have h0s : signedTime (s.re (0, b)) = 0 := by rw [s.start]; exact signedTime_zero b
      simp [g_next, Xt, hY0 b, h0t, h0s]
      rfl
    · rfl
  obtain ⟨r, u, hu_fam, hu_off, hu_eq, _, hu_est⟩ := local_estimateSig S hKF hKL hKFL
    hXt hgt_fam hfit hsym hoff hgt0
  let T_step : R n → Mat n := fun y =>
    if y ∈ d.val.target then χ (d.val.symm y) • rem d y else 0
  have hT_cont : ContinuousOn (fun y => ‖jet k T_step y‖) KF := by
    have hT_sm : ∀ y ∈ KF, ContDiffAt ℝ ∞ T_step y := by
      intro y hy
      have hyt : y ∈ d.val.target := hKL_tgt (hKFL.trans interior_subset hy)
      have hsm_at : ContDiffAt ℝ ∞ (fun z => χ (d.val.symm z) • rem d z) y :=
        (scalar_of_smooth χ.contMDiff d ⟨y, hyt⟩).smul
          ((hrem.1 d).contDiffAt (d.val.open_target.mem_nhds hyt))
      refine hsm_at.congr_of_eventuallyEq ?_
      filter_upwards [d.val.open_target.eventually_mem hyt] with z hz
      simp [T_step, hz]
    intro y hy
    exact (jet_smooth (hT_sm y hy) k).continuousAt.norm.continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := hKF.exists_bound_of_continuousOn hT_cont
  let K₀ : ℝ := max 1 (|M₀| + 1)
  have hK₀_pos : 1 ≤ K₀ := le_max_left _ _
  have hM₀_le : ∀ y ∈ KF, ‖jet k T_step y‖ ≤ K₀ ^ 4 := by
    intro y hy
    have h1 : ‖jet k T_step y‖ ≤ M₀ := by
      have := hM₀ y hy
      rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
    have h2 : M₀ ≤ K₀ := (le_abs_self M₀).trans ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _))
    have h3 : K₀ ≤ K₀ ^ 4 := by
      calc K₀ = K₀ * 1 ^ 3 := by ring
        _ ≤ K₀ * K₀ ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hK₀_pos 3) (by linarith)
        _ = K₀ ^ 4 := by ring
    exact h1.trans (h2.trans h3)
  have hdiff_eq : ∀ a : Time × Bool,
      gt a - phiSig η (Xt a) = (-(s.time a.1).val ^ 2) • T_step := by
    intro a
    funext y
    by_cases hyt : y ∈ d.val.target
    · have hsol_y := hsol a d y hyt trivial
      change gt a y - metricSig (n := n) η (Y a) d y = _
      rw [hsol_y]
      funext u v
      simp only [gt, g_next, rem_next, T_step, hyt, ↓reduceIte, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    · simp [gt, T_step, hyt]
  obtain ⟨C_u, hC_u0, hC_u⟩ := hu_est 0
  let s' : Clip := s.thenDo r
  let Z : Time × Bool → M → R q := fun a => Y (r.re a) + place d (u a)
  have hZ_maps : Maps n univ Z :=
    (hY.reparam r.continuous).add (maps_place hL.isClosed hdL hu_fam hu_off)
  have hZ_offL (a) : EqOn (Z a) (Y (r.re a)) Lᶜ := fun y hy =>
    add_eq_left.mpr (support_place hdL (hu_off a) hy)
  have hZ_sol : ∀ a, SolvesSig η univ
      (metricSig (n := n) η X + signedTime (s'.re a) • h + (s'.time a.1).val ^ 2 • rem_next) (Z a) := by
    intro a c x hx _
    change metricSig (n := n) η (Z a) c x = g_next (r.re a) c x
    by_cases hyL : c.val.symm x ∈ L
    · have ho : x ∈ overlap c d := ⟨hx, hdL hyL⟩
      have htrans : ∀ u v, g_next (r.re a) c x u v =
          ∑ p₁, ∑ p₂, J c d x u p₁ * J c d x v p₂ * g_next (r.re a) d (changeCoord c d x) p₁ p₂ := by
        intro u v
        have hXsm := metricSig_tensor (η := η) hX_mem.1
        simp only [g_next, Pi.add_apply, Pi.smul_apply, smul_eq_mul, changeCoord, Function.comp_apply,
          hXsm.2.2 c d x hx (hdL hyL) u v, hh.2.2 c d x hx (hdL hyL) u v,
          hrem_next_smooth.2.2 c d x hx (hdL hyL) u v]
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        · congr 1
          refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => by ring
        · refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => by ring
      refine eq_chartSig hZ_maps ho trivial a htrans ?_
      let y := changeCoord c d x
      have hy_tgt : y ∈ d.val.target := (switched ho).1
      have h1 : localMap (Z a) d =ᶠ[𝓝 y] Xt (r.re a) + u a :=
        (EventuallyEq.refl _ (Xt (r.re a))).add (place_germ hy_tgt (u a))
      have h3 : phiSig η (localMap (Z a) d) y = phiSig η (Xt (r.re a) + u a) y := by
        simp only [phiSig_eq_pairSig, pairSig, h1.fderiv_eq]
      change phiSig η (localMap (Z a) d) y = g_next (r.re a) d y
      rw [h3, hu_eq a]
      simp [gt, hy_tgt]
    · have h1 : Z a =ᶠ[𝓝 (c.val.symm x)] Y (r.re a) :=
        (hL.isClosed.isOpen_compl.eventually_mem hyL).mono fun _ h => hZ_offL a h
      have hnotF : c.val.symm x ∉ F := fun hF' => hyL (interior_subset (hFL hF'))
      have h0 : χ (c.val.symm x) = 0 := hχ0 _ hnotF
      rw [metricSig_congr hx h1, hsol (r.re a) c x hx trivial]
      simp [g_next, rem_next, h0]
  have hu_bound : ∀ a p, ‖place d (u a) p‖ ≤
      C_u * K₀ ^ 3 * ((s'.time a.1).val * Real.sqrt (s'.time a.1).val) := by
    intro a p
    let t_val : ℝ := (s'.time a.1).val
    have ht0 : 0 ≤ t_val := (s'.time a.1).property.1
    let z : ℝ := K₀ * Real.sqrt t_val
    have hz0 : 0 ≤ z := by positivity
    have hsmall : Small k (gt (r.re a) - phiSig η (Xt (r.re a))) (z ^ 4) := by
      intro y
      apply control_iff.mpr
      by_cases hyF : y ∈ KF
      · rw [hdiff_eq (r.re a)]
        have hsm_T : ContDiffAt ℝ ∞ T_step y := by
          have hyt : y ∈ d.val.target := hKL_tgt (hKFL.trans interior_subset hyF)
          have hsm_at : ContDiffAt ℝ ∞ (fun w => χ (d.val.symm w) • rem d w) y :=
            (scalar_of_smooth χ.contMDiff d ⟨y, hyt⟩).smul
              ((hrem.1 d).contDiffAt (d.val.open_target.mem_nhds hyt))
          refine hsm_at.congr_of_eventuallyEq ?_
          filter_upwards [d.val.open_target.eventually_mem hyt] with w hw
          simp [T_step, hw]
        rw [jet_smul_smooth _ hsm_T, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (sq_nonneg _)]
        have hz4 : z ^ 4 = K₀ ^ 4 * t_val ^ 2 := by
          dsimp [z]
          rw [mul_pow, show (Real.sqrt t_val) ^ 4 = ((Real.sqrt t_val) ^ 2) ^ 2 by ring,
            Real.sq_sqrt ht0]
        rw [hz4]
        have hle := hM₀_le y hyF
        change t_val ^ 2 * ‖jet k T_step y‖ ≤ K₀ ^ 4 * t_val ^ 2
        calc t_val ^ 2 * ‖jet k T_step y‖
            ≤ t_val ^ 2 * K₀ ^ 4 := mul_le_mul_of_nonneg_left hle (sq_nonneg _)
          _ = K₀ ^ 4 * t_val ^ 2 := mul_comm _ _
      · have h0 : Off KF (gt (r.re a) - phiSig η (Xt (r.re a))) := fun w hw =>
          sub_eq_zero.mpr (hoff (r.re a) w hw)
        rw [jet_zero (h0.near hKF.isClosed hyF), norm_zero]
        positivity
    have hbd := hC_u a z hz0 hsmall
    have hpt : ‖place d (u a) p‖ ≤ C_u * z ^ 3 := by
      unfold place
      split_ifs with hps
      · have h0 := hbd (d.val p)
        simpa [norm_iteratedFDeriv_zero] using h0
      · rw [norm_zero]; positivity
    have hz3 : z ^ 3 = K₀ ^ 3 * (t_val * Real.sqrt t_val) := by
      dsimp [z]
      rw [mul_pow, show (Real.sqrt t_val) ^ 3 = (Real.sqrt t_val) ^ 2 * Real.sqrt t_val by ring,
        Real.sq_sqrt ht0]
    rw [hz3] at hpt
    simpa [mul_assoc] using hpt
  have hZ0 : ∀ b, Z (0, b) = X := by
    intro b
    funext p
    have h0t : (s'.time 0).val = 0 := congrArg Subtype.val (clip_time_zero s')
    have hbd0 := hu_bound (0, b) p
    rw [h0t, zero_mul, mul_zero] at hbd0
    have hplace0 : place d (u (0, b)) p = 0 := norm_le_zero_iff.mp hbd0
    simp only [Z, Pi.add_apply, hplace0, add_zero, r.start, hY0 b]
  refine ⟨Z, rem_next, W ∪ O, D ∪ L, s', C_est + C_u * K₀ ^ 3, by positivity,
    hW.union hO, union_subset_union hAW hBO, hD.union hL, hZ_maps, hrem_next_smooth, ?_, ?_,
    hZ_sol, hZ0, ?_, ?_⟩
  · intro c x hx hWO
    rcases hWO with hmemW | hmemO
    · simp [rem_next, hremW c x hx hmemW]
    · have h1 : χ (c.val.symm x) = 1 := interior_subset hmemO
      simp [rem_next, h1]
  · intro c x hx hnotK
    simp [rem_next, hremK c x hx hnotK]
  · intro a p hp
    have hnotD : p ∉ D := fun h => hp (Or.inl h)
    have hnotL : p ∉ L := fun h => hp (Or.inr h)
    exact (hZ_offL a hnotL).trans (hYoff (r.re a) hnotD)
  · intro a p
    have htri : Z a p - (X p + signedTime (s'.re a) • V p) =
        (Y (r.re a) p - (X p + signedTime (s.re (r.re a)) • V p)) + place d (u a) p := by
      simp [Z, s', Clip.thenDo, Clip.re]; abel
    rw [htri]
    calc ‖(Y (r.re a) p - (X p + signedTime (s.re (r.re a)) • V p)) + place d (u a) p‖
        ≤ ‖Y (r.re a) p - (X p + signedTime (s.re (r.re a)) • V p)‖ + ‖place d (u a) p‖ :=
          norm_add_le _ _
      _ ≤ C_est * ((s'.time a.1).val * Real.sqrt (s'.time a.1).val) +
          C_u * K₀ ^ 3 * ((s'.time a.1).val * Real.sqrt (s'.time a.1).val) :=
          add_le_add (hest (r.re a) p) (hu_bound a p)
      _ = (C_est + C_u * K₀ ^ 3) * ((s'.time a.1).val * Real.sqrt (s'.time a.1).val) := by ring

/-- Unified two-sided short-time nonlinear integration of any compactly supported tangent
variation `V` with `L_X V = h`, yielding an exact nonlinear path in `ClassOfSig C S` with
`HasDerivAt (fun t => Y t p) (V p) 0`. -/
theorem integrate_variationSig {η : Sig q} {C : Cover n M} {S : MachineSig (n := n) η k}
    {X V : M → R q} {h : Tensors n M} {K : Set M}
    (hX_mem : X ∈ ClassOfSig C S) (hV : SmoothMap n V) (hh : SmoothTensor h)
    (hlin : same (linearizedSig (n := n) η X V) h)
    (hK : IsCompact K) (hVoff : EqOn V 0 Kᶜ) :
    ∃ (Y : ℝ → M → R q) (D : Set M) (ε : ℝ),
      IsCompact D ∧ 0 < ε ∧ Y 0 = X ∧
      (∀ t ∈ Set.Icc (-ε) ε, EqOn (Y t) X Dᶜ ∧ Y t ∈ ClassOfSig C S ∧
        same (metricSig (n := n) η (Y t)) (metricSig (n := n) η X + t • h)) ∧
      (∀ p : M, HasDerivAt (fun t : ℝ => Y t p) (V p) 0) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  let CT := CarriedTangent (η := η) X V h K
  have hA_maps : Maps n univ (fun a : Time × Bool => X + signedTime a • V) := by
    intro c x hx _ a
    have hXf : Family (fun _ : Time × Bool => localMap X c) a x :=
      Family.const ((c.val.open_target.eventually_mem hx).mono fun y hy =>
        (hX_mem.1 c).contDiffAt (c.val.open_target.mem_nhds hy))
    have hVf : Family (fun _ : Time × Bool => localMap V c) a x :=
      Family.const ((c.val.open_target.eventually_mem hx).mono fun y hy =>
        (hV c).contDiffAt (c.val.open_target.mem_nhds hy))
    exact hXf.add (hVf.scale continuous_signedTime)
  have hVmet_offK : ∀ c : Chart n M, ∀ x ∈ c.val.target, c.val.symm x ∉ K →
      metricSig (n := n) η V c x = 0 := by
    intro c x hx hnotK
    have hev : V =ᶠ[𝓝 (c.val.symm x)] 0 :=
      (hK.isClosed.isOpen_compl.eventually_mem hnotK).mono fun _ hy => hVoff hy
    rw [metricSig_congr hx hev]
    funext i j
    simp [metricSig, partialMap, localMap]
  have empty : CT ∅ := by
    refine ⟨fun a => X + signedTime a • V, metricSig (n := n) η V, ∅, K,
      ⟨id, continuous_id, Eventually.of_forall fun _ => rfl⟩, 0, le_refl 0,
      isOpen_empty, Subset.rfl, hK, hA_maps, metricSig_tensor hV,
      fun _ _ _ h => False.elim h, hVmet_offK, ?_, ?_, ?_, ?_⟩
    · intro a c x hx _
      have h1 := metricSig_add_smul (η := η) hX_mem.1 hV (signedTime a) c hx
      rw [h1]
      simp only [Pi.add_apply, Pi.smul_apply, hlin c hx, signedTime_sq a]
      rfl
    · intro b; simp [signedTime_zero b]
    · intro a p hp; simp [hVoff hp]
    · intro a p; simp [Clip.re]
  let extend := fun B : Set M => ∀ A, IsCompact A → CT A →
    ∃ D, IsCompact D ∧ A ∪ B ⊆ D ∧ CT D
  have e : extend K := by
    refine hK.induction_on (p := extend) ?_ ?_ ?_ ?_
    · exact fun A hA h' => ⟨A, hA, union_subset Subset.rfl (empty_subset _), h'⟩
    · exact fun _ _ h' e A hA ha => by
        obtain ⟨D, hD, hs, hr⟩ := e A hA ha
        exact ⟨D, hD, (union_subset_union Subset.rfl h').trans hs, hr⟩
    · intro B E eb ee A hA ha
      obtain ⟨D, hD, h1, hd⟩ := eb A hA ha
      obtain ⟨F, hF, h2, hf⟩ := ee D hD hd
      exact ⟨F, hF, by rw [← union_assoc]; exact (union_subset_union h1 Subset.rfl).trans h2, hf⟩
    · intro y _
      obtain ⟨i, hi⟩ := C.covers y
      obtain ⟨B, hB, hb, hv⟩ := exists_compact_subset isOpen_interior hi
      exact ⟨B, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hb),
        fun A hA ha => ⟨A ∪ B, hA.union hB, Subset.rfl,
          carriedTangent_step hX_mem hh ha hB hv⟩⟩
  obtain ⟨DK, _, hKDK, Y, rem, W, D, s, C_est, hC0, _, hDKW, hD, hY, _, hremW, hremK,
    hsol, hY0, hYoff, hest⟩ := e ∅ isCompact_empty empty
  have hrem0 : ∀ c : Chart n M, ∀ x ∈ c.val.target, rem c x = 0 := by
    intro c x hx
    by_cases hyK : c.val.symm x ∈ K
    · exact hremW c x hx (hDKW (hKDK (Or.inr hyK)))
    · exact hremK c x hx hyK
  have hsol_clean : ∀ a, same (metricSig (n := n) η (Y a))
      (metricSig (n := n) η X + signedTime (s.re a) • h) := by
    intro a c x hx
    rw [hsol a c x hx trivial]
    simp [hrem0 c x hx]
  have hstab := stableSig (C := C) (S := S) (U := univ) (X := fun _ : Bool => X)
    (fun _ => hX_mem.2) hY hY0 hD (subset_univ D) hYoff
  obtain ⟨rc, hrc⟩ := clip hstab
  obtain ⟨εT, hεT, hfixed⟩ := interval (rc.fixed.and s.fixed)
  let ε : ℝ := εT.val
  have hε : 0 < ε := hεT
  have hε_le1 : ε ≤ 1 := εT.property.2
  let clampT : ℝ → Time := fun r =>
    ⟨min (max r 0) 1, ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩⟩
  let Y_full : ℝ → M → R q := fun t =>
    if 0 ≤ t then Y (rc.re (clampT t, true))
    else Y (rc.re (clampT (-t), false))
  have hclamp0 : clampT 0 = 0 := Subtype.ext (by simp [clampT])
  have hY_full_0 : Y_full 0 = X := by
    simp only [Y_full, le_refl, ↓reduceIte, hclamp0, rc.start, hY0 true]
  have hY_full_props : ∀ t ∈ Set.Icc (-ε) ε,
      EqOn (Y_full t) X Dᶜ ∧ Y_full t ∈ ClassOfSig C S ∧
      same (metricSig (n := n) η (Y_full t)) (metricSig (n := n) η X + t • h) ∧
      ∀ p, ‖Y_full t p - (X p + t • V p)‖ ≤ C_est * (|t| * Real.sqrt |t|) := by
    intro t ⟨htlo, hthi⟩
    by_cases h0 : 0 ≤ t
    · let tT : Time := clampT t
      have htT_val : tT.val = t := by
        dsimp [tT, clampT]
        rw [max_eq_left h0, min_eq_left (hthi.trans hε_le1)]
      have htle : tT ≤ εT := by change tT.val ≤ ε; linarith
      have hrc_eq : rc.time tT = tT := (hfixed tT htle).1
      have hs_eq : s.time tT = tT := (hfixed tT htle).2
      have hrc_re : rc.re (tT, true) = (tT, true) := by simp [Clip.re, hrc_eq]
      have hs_re : s.re (tT, true) = (tT, true) := by simp [Clip.re, hs_eq]
      have hval : Y_full t = Y (tT, true) := by simp [Y_full, h0, tT, hrc_re]
      have hsm : SmoothMap n (Y (tT, true)) := fun c =>
        (onPatch_iff c.val.open_target _).mp fun x => (hY c x.val x.property trivial (tT, true)).atPt
      have hreg : RegularSig C S univ (Y (tT, true)) := by
        have := hrc tT true
        rwa [hrc_eq] at this
      rw [hval]
      refine ⟨hYoff (tT, true), ⟨hsm, hreg⟩, ?_, fun p => ?_⟩
      · have hs' := hsol_clean (tT, true)
        rwa [hs_re, show signedTime (tT, true) = t from htT_val] at hs'
      · have he := hest (tT, true) p
        rw [hs_re, hs_eq] at he
        simpa [signedTime, htT_val, abs_of_nonneg h0] using he
    · let tT : Time := clampT (-t)
      have hnt0 : 0 ≤ -t := by linarith
      have htT_val : tT.val = -t := by
        dsimp [tT, clampT]
        rw [max_eq_left hnt0, min_eq_left (by linarith)]
      have htle : tT ≤ εT := by change tT.val ≤ ε; linarith
      have hrc_eq : rc.time tT = tT := (hfixed tT htle).1
      have hs_eq : s.time tT = tT := (hfixed tT htle).2
      have hrc_re : rc.re (tT, false) = (tT, false) := by simp [Clip.re, hrc_eq]
      have hs_re : s.re (tT, false) = (tT, false) := by simp [Clip.re, hs_eq]
      have hval : Y_full t = Y (tT, false) := by simp [Y_full, h0, tT, hrc_re]
      have hsm : SmoothMap n (Y (tT, false)) := fun c =>
        (onPatch_iff c.val.open_target _).mp fun x => (hY c x.val x.property trivial (tT, false)).atPt
      have hreg : RegularSig C S univ (Y (tT, false)) := by
        have := hrc tT false
        rwa [hrc_eq] at this
      rw [hval]
      refine ⟨hYoff (tT, false), ⟨hsm, hreg⟩, ?_, fun p => ?_⟩
      · have hs' := hsol_clean (tT, false)
        have hst : signedTime (tT, false) = t := by simp [signedTime, htT_val]
        rwa [hs_re, hst] at hs'
      · have he := hest (tT, false) p
        have hst : signedTime (tT, false) = t := by simp [signedTime, htT_val]
        rw [hs_re, hs_eq, hst, htT_val] at he
        simpa [abs_of_neg (lt_of_not_ge h0)] using he
  refine ⟨Y_full, D, ε, hD, hε, hY_full_0,
    fun t ht => ⟨(hY_full_props t ht).1, (hY_full_props t ht).2.1, (hY_full_props t ht).2.2.1⟩,
    fun p => ?_⟩
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hsqrt_tend : Tendsto (fun t : ℝ => C_est * Real.sqrt |t|) (𝓝 0) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => C_est * Real.sqrt |t|) (𝓝 0) (𝓝 (C_est * Real.sqrt |(0 : ℝ)|)) :=
      (continuous_const.mul (Real.continuous_sqrt.comp continuous_abs)).continuousAt
    simpa using h0
  have hsmall_c : ∀ᶠ t : ℝ in 𝓝 0, C_est * Real.sqrt |t| ≤ c :=
    hsqrt_tend.eventually (Iic_mem_nhds hc)
  have hIcc : ∀ᶠ t : ℝ in 𝓝 0, t ∈ Set.Icc (-ε) ε :=
    Icc_mem_nhds (by linarith) hε
  filter_upwards [hsmall_c, hIcc] with t htc htIcc
  have hbd := (hY_full_props t htIcc).2.2.2 p
  have heq_vec : Y_full (0 + t) p - Y_full 0 p - t • V p = Y_full t p - (X p + t • V p) := by
    rw [zero_add, hY_full_0]; abel
  rw [heq_vec]
  calc ‖Y_full t p - (X p + t • V p)‖
      ≤ C_est * (|t| * Real.sqrt |t|) := hbd
    _ = (C_est * Real.sqrt |t|) * |t| := by ring
    _ ≤ c * |t| := mul_le_mul_of_nonneg_right htc (abs_nonneg t)
    _ = c * ‖t‖ := by rw [Real.norm_eq_abs]

end NonlinearIntegration

/-! ### 3. Main Objective 2 Splitting & Integration Theorem -/

theorem lorentzian_splitting_and_integration : LorentzianSplittingAndIntegration := by
  intro n qp qm hn hq M _ _ _ _ _ _
  obtain ⟨C, ρ, A, b, hρ, hA, hU, _⟩ := global_linear hn hq M
  let η := stdSig qp qm
  have hη : IsUnitSig η := stdSig_isUnit qp qm
  let S := fromPlanSig η hη hA
  refine ⟨_, C, S, by rw [classOfSig_fromPlanSig]; exact hU, ?_⟩
  intro X hX_mem
  have hX_adm : X ∈ C.admissible b (Expr.budget A b) := by
    rwa [classOfSig_fromPlanSig] at hX_mem
  obtain ⟨inv, hadd, hsmul, hsame, _, hsm, hrinv, hloc⟩ :=
    exists_linear_same_inv hη hρ hA hX_adm
  refine ⟨inv, hadd, hsmul, hsame, hsm, hrinv, hloc, ?_, ?_, ?_⟩
  · intro V hV
    let LXV := linearizedSig (n := n) η X V
    have hLXV : SmoothTensor LXV := linearizedSig_tensor hX_mem.1 hV
    let V_evol := inv LXV
    let V_bend := V - V_evol
    have hV_evol : SmoothMap n V_evol := hsm LXV hLXV
    have hV_bend : SmoothMap n V_bend := fun c => (hV c).sub (hV_evol c)
    have hL_evol : same (linearizedSig (n := n) η X V_evol) LXV := hrinv LXV hLXV
    have hL_bend_zero : same (linearizedSig (n := n) η X V_bend) 0 := by
      intro c x hx
      rw [linearizedSig_sub hV hV_evol c hx]
      simp only [Pi.sub_apply]
      rw [hL_evol c hx, sub_self]
      rfl
    have hinv_zero : inv 0 = 0 := by
      have h := hsmul 0 0
      simpa using h
    refine ⟨by abel, hV_evol, hV_bend, hL_evol, ?_, ?_, ?_, ?_⟩
    · intro c x hx _
      exact ⟨(hV_bend c).contDiffAt (c.val.open_target.mem_nhds hx), hL_bend_zero c hx⟩
    · exact hsame _ _ hL_evol
    · exact (hsame _ _ hL_bend_zero).trans hinv_zero
    · intro K hK hVoff
      have hLXV_zero : ∀ c : Chart n M, ∀ x ∈ c.val.target, c.val.symm x ∈ Kᶜ → LXV c x = 0 := by
        intro c x hx hnotK
        have hev : V =ᶠ[𝓝 (c.val.symm x)] 0 :=
          (hK.isOpen_compl.eventually_mem hnotK).mono fun _ hy => hVoff hy
        have hloc_eq : localMap V c =ᶠ[𝓝 x] 0 := local_congr hx hev
        funext i j
        simp only [LXV, linearizedSig, partialMap, hloc_eq.fderiv_eq]
        simp
      have hevol_off : EqOn V_evol 0 Kᶜ := hloc LXV hLXV Kᶜ hK.isOpen_compl hLXV_zero
      refine ⟨hevol_off, fun p hp => ?_⟩
      change (V - V_evol) p = 0
      simp only [Pi.sub_apply, show V p = 0 from hVoff hp, show V_evol p = 0 from hevol_off hp,
        sub_self]
  · intro h K hh hK hhoff
    have hV : SmoothMap n (inv h) := hsm h hh
    have hlin : same (linearizedSig (n := n) η X (inv h)) h := hrinv h hh
    have hVoff : EqOn (inv h) 0 Kᶜ := hloc h hh Kᶜ hK.isClosed.isOpen_compl hhoff
    exact integrate_variationSig hX_mem hV hh hlin hK hVoff
  · intro W K hW hbend hK hWoff
    have hzero_sm : SmoothTensor (0 : Tensors n M) := (SmoothTensorSubmodule n M).zero_mem'
    have hlin : same (linearizedSig (n := n) η X W) 0 := fun c x hx => (hbend c x hx trivial).2
    obtain ⟨Z, D, ε, hD, hε, hZ0, hZprop, hZderiv⟩ :=
      integrate_variationSig hX_mem hW hzero_sm hlin hK hWoff
    refine ⟨Z, D, ε, hD, hε, hZ0, fun t ht => ?_, hZderiv⟩
    refine ⟨(hZprop t ht).1, (hZprop t ht).2.1, ?_⟩
    have hs := (hZprop t ht).2.2
    simpa only [smul_zero, add_zero] using hs

end Gromov.Lorentz
end
