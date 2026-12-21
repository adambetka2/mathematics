module

public import ym_mass_gap.volume_gap.transfer_kernel

/-!
# Step 0: Exact 1-Axis Odd-Slice Factorization of Literal 4D Wilson SU(2) Theory

Proves **unconditionally** on the literal 4D rectangular $SU(2)$ Wilson transfer kernel
`YMMassGap.VolumeGap.wilsonKernel` and partition function `wilsonPartitionRect`:

1. **Exact 2-Step Odd-Slice Slab Factorization (`wilsonKernel_two_step_eq_slab`)**:
   Integrating out the odd spatial slice `y` and applying the exact Haar gauge change of variables
   `ỹ = g₁ · y`, `V = g₁ * g₂` yields, for ALL `a, b, c ≥ 1`, ALL `β : ℝ`, and ALL
   `x, z : SpaceRect a b c`:
   `∫ y, wilsonKernel a b c β x y * wilsonKernel a b c β y z ∂spaceHaar a b c`
   `= Real.exp (β * ((1/2) * spAction x + (1/2) * spAction z)) * twoStepSlabKernel a b c β x z`.
2. **Exact Local Gauge Invariance, Symmetry & Strict Positivity**:
   `oddSliceZ_gauge_diag`, `twoStepSlabKernel_gauge_left`, `twoStepSlabKernel_gauge_right`,
   `twoStepSlabKernel_symm`, `twoStepSlabKernel_pos`.
3. **Exact Even-Time 2-Step Recurrence & `t = 2` Periodic Trace Identity**:
   `wilsonKernelPow_two_step_eq_slab`, `wilsonPartitionRect_two_eq_slab_trace`.
4. **Exact External-Field Norm Bound on Literal `SU2` (`su2_ext_field_norm_le_two`)**:
   Every odd-slice link `ỹ_e` sees external magnetic field `A_e + B_e` of Euclidean norm
   `h_e = √(2 + 2 ⟨A_e, B_e⟩) ∈ [0, 2]` unconditionally.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Real MeasureTheory Set Filter Topology
open scoped BigOperators Classical
open Gromov.Quantum.ThermalScale
open YMMassGap YMMassGap.VolumeGap

namespace YM3DDecimation

/-! ## 1. Exact 3D Odd-Slice Partition Function and 2-Step Slab Kernel -/

/-- Exact 3D odd-slice action for spatial links `y` in external fields `(A, B)`:
`S_odd(A, B; y) = spAction y + ∑_e (⟨A_e, y_e⟩ + ⟨y_e, B_e⟩)`. -/
def oddSliceAction {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (A B y : SpaceRect a b c) : ℝ :=
  spAction y + ∑ e : EdgeRect a b c, (SU2.inner (A e) (y e) + SU2.inner (y e) (B e))

/-- Exact 3D odd-slice partition function `Z_3D(A, B)` obtained by integrating out the odd
3D spatial slice `y` against normalized product Haar measure `spaceHaar a b c`. -/
def oddSliceZ (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ)
    (A B : SpaceRect a b c) : ℝ :=
  ∫ y, Real.exp (β * oddSliceAction A B y) ∂spaceHaar a b c

/-- Exact gauge-projected 2-step slab kernel coupling consecutive even slices `x, z`:
`T_slab(x, z) = ∫ V, Z_3D(x, V · z) dV`. -/
def twoStepSlabKernel (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ)
    (x z : SpaceRect a b c) : ℝ :=
  ∫ V, oddSliceZ a b c β x (gaugeAct V z) ∂gaugeHaar a b c

/-- Measurable equivalence implementing `gaugeAct g : SpaceRect a b c ≃ᵐ SpaceRect a b c`. -/
def gaugeActEquiv {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c] (g : GaugeRect a b c) :
    SpaceRect a b c ≃ᵐ SpaceRect a b c :=
  piMulEquiv (fun e : EdgeRect a b c => g e.1)
    (fun e : EdgeRect a b c => (g (stepVertexRect e.1 e.2))⁻¹)

@[simp] lemma gaugeActEquiv_apply {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (g : GaugeRect a b c) (y : SpaceRect a b c) :
    gaugeActEquiv g y = gaugeAct g y := rfl

/-- `gaugeActEquiv g` preserves product Haar measure `spaceHaar a b c`. -/
lemma measurePreserving_spaceHaar_gaugeActEquiv {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (g : GaugeRect a b c) :
    MeasurePreserving (gaugeActEquiv g) (spaceHaar a b c) (spaceHaar a b c) :=
  measurePreserving_piHaar_mul _ _

private lemma continuous_spAction_of {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    {X : Type*} [TopologicalSpace X] {f : X → SpaceRect a b c} (hf : Continuous f) :
    Continuous (fun q => spAction (f q)) :=
  continuous_spAction.comp hf

private lemma continuous_oddSliceAction_of {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    {X : Type*} [TopologicalSpace X]
    {fA fB fy : X → SpaceRect a b c}
    (hA : Continuous fA) (hB : Continuous fB) (hy : Continuous fy) :
    Continuous (fun q => oddSliceAction (fA q) (fB q) (fy q)) := by
  unfold oddSliceAction
  refine (continuous_spAction_of hy).add ?_
  refine continuous_finsetSum _ fun e _ => ?_
  have cA : Continuous (fun q => fA q e) := (continuous_apply e).comp hA
  have cB : Continuous (fun q => fB q e) := (continuous_apply e).comp hB
  have cy : Continuous (fun q => fy q e) := (continuous_apply e).comp hy
  exact (SU2.continuous_inner.comp (cA.prodMk cy)).add (SU2.continuous_inner.comp (cy.prodMk cB))

private lemma continuous_unprojKernel_of {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    {X : Type*} [TopologicalSpace X] (β : ℝ)
    {f₁ f₂ : X → SpaceRect a b c} (h₁ : Continuous f₁) (h₂ : Continuous f₂) :
    Continuous (fun q => unprojKernel a b c β (f₁ q) (f₂ q)) := by
  unfold unprojKernel
  refine (continuous_const.mul (((continuous_const.mul (continuous_spAction_of h₁)).add
    (continuous_const.mul (continuous_spAction_of h₂))).add ?_)).rexp
  refine continuous_finsetSum _ fun e _ => ?_
  exact SU2.continuous_inner.comp (((continuous_apply e).comp h₁).prodMk ((continuous_apply e).comp h₂))

private lemma continuous_wilsonKernel_comp {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    {X : Type*} [TopologicalSpace X] (β : ℝ)
    {f₁ f₂ : X → SpaceRect a b c} (h₁ : Continuous f₁) (h₂ : Continuous f₂) :
    Continuous (fun q => wilsonKernel a b c β (f₁ q) (f₂ q)) :=
  Continuous.comp (g := fun p : SpaceRect a b c × SpaceRect a b c => wilsonKernel a b c β p.1 p.2)
    (f := fun q => (f₁ q, f₂ q)) (continuous_wilsonKernel a b c β) (h₁.prodMk h₂)

private lemma continuous_wilsonKernelPow_comp {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    {X : Type*} [TopologicalSpace X] (β : ℝ) (m : ℕ)
    {f₁ f₂ : X → SpaceRect a b c} (h₁ : Continuous f₁) (h₂ : Continuous f₂) :
    Continuous (fun q => wilsonKernelPow a b c β m (f₁ q) (f₂ q)) :=
  Continuous.comp (g := fun p : SpaceRect a b c × SpaceRect a b c => wilsonKernelPow a b c β m p.1 p.2)
    (f := fun q => (f₁ q, f₂ q)) (continuous_wilsonKernelPow a b c β m) (h₁.prodMk h₂)

/-- Exact diagonal gauge invariance of the 3D odd-slice partition function:
`Z_3D(h · A, h · B) = Z_3D(A, B)`. -/
theorem oddSliceZ_gauge_diag (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ)
    (h : GaugeRect a b c) (A B : SpaceRect a b c) :
    oddSliceZ a b c β (gaugeAct h A) (gaugeAct h B) = oddSliceZ a b c β A B := by
  unfold oddSliceZ
  have hmp := measurePreserving_spaceHaar_gaugeActEquiv h
  rw [← hmp.integral_comp' (fun y => Real.exp (β * oddSliceAction (gaugeAct h A) (gaugeAct h B) y))]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only [gaugeActEquiv_apply]
  congr 2
  unfold oddSliceAction
  rw [spAction_gaugeAct]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [gaugeAct]
  rw [inner_mul_left_right, inner_mul_left_right]

/-- Exact symmetry of the 3D odd-slice partition function `Z_3D(A, B) = Z_3D(B, A)`. -/
theorem oddSliceZ_symm (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ)
    (A B : SpaceRect a b c) :
    oddSliceZ a b c β A B = oddSliceZ a b c β B A := by
  unfold oddSliceZ
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  have hact : oddSliceAction A B y = oddSliceAction B A y := by
    unfold oddSliceAction
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    have hcomm : ∀ u v : SU2, SU2.inner u v = SU2.inner v u := fun u v => by
      simp only [SU2.inner]; ring
    rw [hcomm (A e) (y e), hcomm (y e) (B e), add_comm]
  rw [hact]

lemma continuous_oddSliceZ (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ) :
    Continuous (fun p : SpaceRect a b c × SpaceRect a b c => oddSliceZ a b c β p.1 p.2) := by
  unfold oddSliceZ
  exact cp (f := fun (p : SpaceRect a b c × SpaceRect a b c) (y : SpaceRect a b c) =>
      Real.exp (β * oddSliceAction p.1 p.2 y))
    (continuous_const.mul (continuous_oddSliceAction_of
      (continuous_fst.comp continuous_fst)
      (continuous_snd.comp continuous_fst)
      continuous_snd)).rexp

/-- **Step 0 Main Theorem (`wilsonKernel_two_step_eq_slab`)**:
For ALL spatial torus dimensions `a, b, c ≥ 1`, ALL couplings `β : ℝ`, and ALL even-slice
configurations `x, z : SpaceRect a b c`, the exact 2-step literal 4D Wilson transfer kernel
factors identically as:
`∫ y, K(x, y) * K(y, z) dy = exp((β/2)(spAction x + spAction z)) * twoStepSlabKernel(x, z)`. -/
theorem wilsonKernel_two_step_eq_slab (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ)
    (x z : SpaceRect a b c) :
    (∫ y, wilsonKernel a b c β x y * wilsonKernel a b c β y z ∂spaceHaar a b c) =
      Real.exp (β * ((1 / 2 : ℝ) * spAction x + (1 / 2 : ℝ) * spAction z)) *
        twoStepSlabKernel a b c β x z := by
  -- Step 1: Drop the first gauge integral `g₁` by Fubini + Haar shift `y ↦ g₁⁻¹ · y` + `wilsonKernel_gauge_left`!
  have hdrop_g1 :
      (∫ y, wilsonKernel a b c β x y * wilsonKernel a b c β y z ∂spaceHaar a b c) =
      ∫ y, unprojKernel a b c β x y * wilsonKernel a b c β y z ∂spaceHaar a b c := by
    have h1 : ∀ y : SpaceRect a b c,
        wilsonKernel a b c β x y * wilsonKernel a b c β y z =
        ∫ g₁, unprojKernel a b c β x (gaugeAct g₁ y) * wilsonKernel a b c β y z ∂gaugeHaar a b c := fun y => by
      rw [wilsonKernel_eq_gaugeAvg, ← integral_mul_const]
    rw [integral_congr_ae (Eventually.of_forall h1)]
    have hc1a : Continuous (fun p : SpaceRect a b c × GaugeRect a b c =>
        unprojKernel a b c β x (gaugeAct p.2 p.1)) :=
      continuous_unprojKernel_of β (continuous_const (y := x)) (continuous_gaugeAct_swap a b c)
    have hc1b : Continuous (fun p : SpaceRect a b c × GaugeRect a b c =>
        wilsonKernel a b c β p.1 z) :=
      continuous_wilsonKernel_comp β continuous_fst (continuous_const (y := z))
    have hc1 : Continuous (fun p : SpaceRect a b c × GaugeRect a b c =>
        unprojKernel a b c β x (gaugeAct p.2 p.1) * wilsonKernel a b c β p.1 z) :=
      hc1a.mul hc1b
    rw [integral_integral_swap (ci hc1)]
    have hconst_g1 : ∀ g₁ : GaugeRect a b c,
        (∫ y, unprojKernel a b c β x (gaugeAct g₁ y) * wilsonKernel a b c β y z ∂spaceHaar a b c) =
        ∫ y, unprojKernel a b c β x y * wilsonKernel a b c β y z ∂spaceHaar a b c := fun g₁ => by
      let g₁inv : GaugeRect a b c := fun v => (g₁ v)⁻¹
      have hmp := measurePreserving_spaceHaar_gaugeActEquiv g₁inv
      rw [← hmp.integral_comp' (fun y => unprojKernel a b c β x (gaugeAct g₁ y) * wilsonKernel a b c β y z)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only [gaugeActEquiv_apply]
      have hact : gaugeAct g₁ (gaugeAct g₁inv y) = y := by
        rw [← gaugeAct_mul]
        have h1' : (fun v => g₁ v * g₁inv v) = fun _ => 1 := by funext v; simp [g₁inv]
        rw [h1', gaugeAct_one]
      rw [hact, wilsonKernel_gauge_left]
    rw [integral_congr_ae (Eventually.of_forall hconst_g1), integral_const, probReal_univ, one_smul]
  rw [hdrop_g1]
  -- Step 2: Expand the second `wilsonKernel`, swap `y` and `V` by 2-variable Fubini, and factor out `exp((β/2)(sp x + sp z))`!
  have h2 : ∀ y : SpaceRect a b c,
      unprojKernel a b c β x y * wilsonKernel a b c β y z =
      ∫ V, unprojKernel a b c β x y * unprojKernel a b c β y (gaugeAct V z) ∂gaugeHaar a b c := fun y => by
    rw [wilsonKernel_eq_gaugeAvg, ← integral_const_mul]
  rw [integral_congr_ae (Eventually.of_forall h2)]
  have hc2a : Continuous (fun p : SpaceRect a b c × GaugeRect a b c =>
      unprojKernel a b c β x p.1) :=
    continuous_unprojKernel_of β (continuous_const (y := x)) continuous_fst
  have hc2b : Continuous (fun p : SpaceRect a b c × GaugeRect a b c =>
      unprojKernel a b c β p.1 (gaugeAct p.2 z)) :=
    continuous_unprojKernel_of β continuous_fst
      ((continuous_gaugeAct_right a b c z).comp continuous_snd)
  have hc2 : Continuous (fun p : SpaceRect a b c × GaugeRect a b c =>
      unprojKernel a b c β x p.1 * unprojKernel a b c β p.1 (gaugeAct p.2 z)) :=
    hc2a.mul hc2b
  rw [integral_integral_swap (ci hc2)]
  unfold twoStepSlabKernel
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  dsimp only
  unfold oddSliceZ
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  unfold unprojKernel oddSliceAction
  rw [← Real.exp_add, ← Real.exp_add, ← mul_add, ← mul_add]
  congr 2
  rw [spAction_gaugeAct, Finset.sum_add_distrib]
  ring

/-! ## 2. Local Gauge Invariance, Symmetry & Positivity of `twoStepSlabKernel` -/

/-- Exact local gauge invariance of `twoStepSlabKernel` in the right argument. -/
theorem twoStepSlabKernel_gauge_right (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ)
    (h : GaugeRect a b c) (x z : SpaceRect a b c) :
    twoStepSlabKernel a b c β x (gaugeAct h z) = twoStepSlabKernel a b c β x z := by
  unfold twoStepSlabKernel
  have hmp : MeasurePreserving (piMulEquiv (fun _ => (1 : SU2)) h)
      (gaugeHaar a b c) (gaugeHaar a b c) :=
    measurePreserving_piHaar_mul _ _
  rw [← hmp.integral_comp' (fun V => oddSliceZ a b c β x (gaugeAct V z))]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  dsimp only
  rw [← gaugeAct_mul]
  congr 2; funext v; simp [piMulEquiv]

/-- Exact symmetry of `twoStepSlabKernel`: `T_slab(x, z) = T_slab(z, x)`. -/
theorem twoStepSlabKernel_symm (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ)
    (x z : SpaceRect a b c) :
    twoStepSlabKernel a b c β x z = twoStepSlabKernel a b c β z x := by
  unfold twoStepSlabKernel
  have hmp : MeasurePreserving (piInvOnEquiv (E := VertexRect a b c) (fun _ => True))
      (gaugeHaar a b c) (gaugeHaar a b c) :=
    measurePreserving_piHaar_invOn _
  rw [← hmp.integral_comp' (fun V => oddSliceZ a b c β z (gaugeAct V x))]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  dsimp only
  have hinv : piInvOnEquiv (fun _ => True) V = fun v => (V v)⁻¹ := by
    funext v; simp [piInvOnEquiv]
  rw [hinv, oddSliceZ_symm a b c β z (gaugeAct (fun v => (V v)⁻¹) x)]
  have hdiag := oddSliceZ_gauge_diag a b c β V (gaugeAct (fun v => (V v)⁻¹) x) z
  rw [← hdiag, ← gaugeAct_mul]
  have h1 : (fun v => V v * (V v)⁻¹) = fun _ => 1 := by funext v; simp
  rw [h1, gaugeAct_one]

/-- Exact local gauge invariance of `twoStepSlabKernel` in the left argument. -/
theorem twoStepSlabKernel_gauge_left (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ)
    (h : GaugeRect a b c) (x z : SpaceRect a b c) :
    twoStepSlabKernel a b c β (gaugeAct h x) z = twoStepSlabKernel a b c β x z := by
  rw [twoStepSlabKernel_symm, twoStepSlabKernel_gauge_right, twoStepSlabKernel_symm]

/-- Exact strict positivity of `oddSliceZ`. -/
theorem oddSliceZ_pos (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ)
    (A B : SpaceRect a b c) : 0 < oddSliceZ a b c β A B := by
  unfold oddSliceZ
  have hc : Continuous (fun y : SpaceRect a b c => Real.exp (β * oddSliceAction A B y)) :=
    (continuous_const.mul
      (continuous_oddSliceAction_of continuous_const continuous_const continuous_id)).rexp
  exact cp_pos (a := fun _ => 1) hc (fun _ => (Real.exp_pos _).le) (Real.exp_pos _)

/-- Exact strict positivity of `twoStepSlabKernel`. -/
theorem twoStepSlabKernel_pos (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ)
    (x z : SpaceRect a b c) : 0 < twoStepSlabKernel a b c β x z := by
  unfold twoStepSlabKernel
  have hc : Continuous (fun V : GaugeRect a b c => oddSliceZ a b c β x (gaugeAct V z)) :=
    (continuous_oddSliceZ a b c β).comp
      (continuous_const.prodMk (continuous_gaugeAct_right a b c z))
  exact cp_pos (a := fun _ => 1) hc (fun V => (oddSliceZ_pos a b c β x (gaugeAct V z)).le)
    (oddSliceZ_pos a b c β x (gaugeAct (fun _ => 1) z))

/-! ## 3. Exact 2-Step Kernel-Power Recurrence & `t = 2` Periodic Trace Identity -/

/-- Exact 2-step recurrence for `wilsonKernelPow`:
`K^{m+3}(x, z) = ∫ y, K^{m+1}(x, y) * (exp((β/2)(sp y + sp z)) * T_slab(y, z)) dy`. -/
theorem wilsonKernelPow_two_step_eq_slab (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c]
    (β : ℝ) (m : ℕ) (x z : SpaceRect a b c) :
    wilsonKernelPow a b c β (m + 2) x z =
      ∫ y, wilsonKernelPow a b c β m x y *
        (Real.exp (β * ((1 / 2 : ℝ) * spAction y + (1 / 2 : ℝ) * spAction z)) *
          twoStepSlabKernel a b c β y z) ∂spaceHaar a b c := by
  change (∫ w, (∫ y, wilsonKernelPow a b c β m x y * wilsonKernel a b c β y w ∂spaceHaar a b c) *
      wilsonKernel a b c β w z ∂spaceHaar a b c) = _
  have hpull : ∀ w : SpaceRect a b c,
      (∫ y, wilsonKernelPow a b c β m x y * wilsonKernel a b c β y w ∂spaceHaar a b c) *
        wilsonKernel a b c β w z =
      ∫ y, (wilsonKernelPow a b c β m x y * wilsonKernel a b c β y w) *
        wilsonKernel a b c β w z ∂spaceHaar a b c := fun w =>
    (integral_mul_const _ _).symm
  simp_rw [hpull]
  have hcont1 : Continuous (fun p : SpaceRect a b c × SpaceRect a b c =>
      wilsonKernelPow a b c β m x p.2) :=
    continuous_wilsonKernelPow_comp β m (continuous_const (y := x)) continuous_snd
  have hcont2 : Continuous (fun p : SpaceRect a b c × SpaceRect a b c =>
      wilsonKernel a b c β p.2 p.1) :=
    continuous_wilsonKernel_comp β continuous_snd continuous_fst
  have hcont3 : Continuous (fun p : SpaceRect a b c × SpaceRect a b c =>
      wilsonKernel a b c β p.1 z) :=
    continuous_wilsonKernel_comp β continuous_fst (continuous_const (y := z))
  have hcont : Continuous (fun p : SpaceRect a b c × SpaceRect a b c =>
      (wilsonKernelPow a b c β m x p.2 * wilsonKernel a b c β p.2 p.1) *
        wilsonKernel a b c β p.1 z) :=
    (hcont1.mul hcont2).mul hcont3
  rw [integral_integral_swap (ci hcont)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  have hassoc : (fun w : SpaceRect a b c =>
      (wilsonKernelPow a b c β m x y * wilsonKernel a b c β y w) * wilsonKernel a b c β w z) =
      fun w => wilsonKernelPow a b c β m x y *
        (wilsonKernel a b c β y w * wilsonKernel a b c β w z) := by
    funext w; ring
  rw [hassoc, integral_const_mul, wilsonKernel_two_step_eq_slab]

/-- Exact `t = 2` periodic trace identity on literal `wilsonPartitionRect a b c 2 β`:
`Z(a, b, c, 2; β) = ∫ x, exp(β * spAction x) * twoStepSlabKernel(x, x) dx`. -/
theorem wilsonPartitionRect_two_eq_slab_trace (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c]
    (β : ℝ) :
    wilsonPartitionRect a b c 2 β =
      ∫ x, Real.exp (β * spAction x) * twoStepSlabKernel a b c β x x ∂spaceHaar a b c := by
  rw [wilsonPartitionRect_eq_kernel_trace a b c 2 β]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change (∫ y, wilsonKernel a b c β x y * wilsonKernel a b c β y x ∂spaceHaar a b c) = _
  rw [wilsonKernel_two_step_eq_slab]
  congr 2; ring

/-! ## 4. Exact External Magnetic Field Bound `h_e = ‖A_e + B_e‖ ∈ [0, 2]` on Literal `SU2` -/

/-- For ANY two unit quaternions `A, B : SU2`, `|SU2.inner A B| ≤ 1`, hence the external-field
norm squared `‖A + B‖² = 2 + 2 * SU2.inner A B` lies in `[0, 4]` and `h = √(2 + 2 ⟨A, B⟩) ∈ [0, 2]`. -/
theorem su2_ext_field_norm_le_two (A B : SU2) :
    let h := Real.sqrt (2 + 2 * SU2.inner A B)
    0 ≤ h ∧ h ≤ 2 ∧ h ^ 2 = 2 + 2 * SU2.inner A B := by
  intro h
  have h1 : SU2.inner A B = SU2.normTrace (A * B⁻¹) := (normTrace_mul_inv_eq_inner A B).symm
  have hsq := (A * B⁻¹).2
  have h0sq : (A * B⁻¹).1 0 ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg ((A * B⁻¹).1 1), sq_nonneg ((A * B⁻¹).1 2), sq_nonneg ((A * B⁻¹).1 3)]
  have hlo : -1 ≤ SU2.inner A B := by rw [h1]; change -1 ≤ (A * B⁻¹).1 0; nlinarith
  have hhi : SU2.inner A B ≤ 1 := by rw [h1]; change (A * B⁻¹).1 0 ≤ 1; nlinarith
  have hnn : 0 ≤ 2 + 2 * SU2.inner A B := by linarith
  have hle4 : 2 + 2 * SU2.inner A B ≤ 4 := by linarith
  refine ⟨Real.sqrt_nonneg _, ?_, Real.sq_sqrt hnn⟩
  calc Real.sqrt (2 + 2 * SU2.inner A B)
      ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = 2 := Real.sqrt_sq (by norm_num)

end YM3DDecimation
