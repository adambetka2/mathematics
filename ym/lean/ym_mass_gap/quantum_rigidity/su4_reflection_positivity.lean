module

public import ym_mass_gap.quantum_rigidity.su4_local_rigidity
public import ym_mass_gap.quantum_rigidity.minimal_continuum_bridge
public import ym_mass_gap.volume_gap.transfer_operator

/-!
# Concrete 4D `SU(4)` All-`β` Transfer Kernel, Lüscher Positivity, `ℤ₄³` Center Twists & Bare `DiscreteLatticeLaw`

Constructs the genuine one-step gauge-projected Lüscher transfer kernel `su4WilsonKernel a b c β`
and compact self-adjoint positive transfer operator `su4TransferCLM a b c β` on the 3D spatial
torus configuration space `SpaceRectSU4 a b c = (EdgeRect a b c → SU4)` with product Haar
probability measure `spaceHaarSU4 a b c`, and proves unconditionally for ALL `a, b, c ≥ 1` and
ALL `β ≥ 0`:

1. **Exact 32-Term Real Frobenius Pairing (`SU4.inner_eq_sum32`)**:
   `SU4.inner u v := (1/4) Re Tr(u vᴴ) = ∑_{i,j,b} su4Coord (i, j, b) u * su4Coord (i, j, b) v`,
   giving bi-invariance `SU4.inner (a * u * b) (a * v * b) = SU4.inner u v`.
2. **Exact `ℤ₄` Center Group `su4Center (q : Fin 4) : SU4` & All 64 `ℤ₄³` Spatial Center Twists**:
   `i^q · I₄ ∈ Z(SU(4))` (`det(i^q I₄) = i^{4q} = 1`), giving exact invariance of `su4WilsonKernel`
   under all 64 `ℤ₄³` spatial twists (`su4WilsonKernel_centerTwist`).
3. **All-`β` 4D `SU(4)` Lüscher Positivity & Compact Self-Adjoint Transfer Operator**:
   - `su4WilsonKernel_symm`, `su4WilsonKernel_pos`, `su4WilsonKernel_gauge_left`, `_right`;
   - Uniform 32-coordinate Frobenius Taylor approximation `su4WilsonKernelApprox_tendsto_uniform`;
   - `su4WilsonKernel_psd`: `0 ≤ ∫∫ f(x) K_β^(4)(x, y) f(y) dx dy` for all `β ≥ 0`;
   - `su4TransferCLM_symm`, `isCompactOperator_su4Transfer`, `su4TransferCLM_nonneg` on all of `L²`,
     projection into `physSpaceSU4`, and commutation with every `ℤ₄³` center-twist unitary.
4. **Bare 4D `SU(4)` Log-Convexity & Concrete `DiscreteLatticeLaw` Instantiation**:
   - `su4_bare_correlator_log_convex`: `⟨f, T^{k+1} f⟩² ≤ ⟨f, T^k f⟩ ⟨f, T^{k+2} f⟩` for ALL
     `k : ℕ`, ALL `β ≥ 0`, and EVERY `f ∈ L²(SpaceRectSU4 a b c)`;
   - `su4_correlator_pos_of_apply_ne_zero`: `T f ≠ 0 → ∀ k, 0 < ⟨f, T^k f⟩`;
   - `su4BareDiscreteLatticeLaw`: directly instantiates `MinimalBridge.DiscreteLatticeLaw` from
     the literal bare 4D `SU(4)` Wilson transfer operator at ALL `β ≥ 0`;
   - `su4_bare_discrete_reciprocal_decay`: renormalization-invariant ratio decay on bare 4D `SU(4)`.
5. **Exact `T`-Step Periodic Trace Identity & All-`β` `ℤ₄³` Center-Twist Bound**:
   - `wilsonPartition4SU4_eq_kernel_trace`:
     `wilsonPartition4SU4 L T β = ∫ x, su4WilsonKernelPow L L L β (T - 1) x x ∂spaceHaarSU4 L L L`;
   - `su4_center_twist_trace_le_partition`: for ALL `L, T ≥ 1`, ALL `β ≥ 0`, and ALL 64 `ℤ₄³`
     twists `α : Fin 3 → Fin 4`,
     `|∫ x, su4WilsonKernelPow L L L β (T - 1) x (su4CenterTwist α x) ∂spaceHaarSU4 L L L| ≤ wilsonPartition4SU4 L T β`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped BigOperators Matrix RealInnerProductSpace Classical
open MeasureTheory Real Set Filter Topology
open YMMassGap YMMassGap.VolumeGap

namespace YMMassGap.QuantumRigidity.SU4RP

/-! ### 0. Compact-Space Measure & Integral Helpers for `SU4` -/

instance haarSU4_isHaar : Measure.IsHaarMeasure haarSU4 :=
  YMMassGap.Torus.haar_haar SU4

instance haarSU4_inv : Measure.IsInvInvariant haarSU4 :=
  YMMassGap.Torus.haar_inv SU4

/-- Product Haar probability measure on `E → SU4` for any finite index type `E`. -/
def piHaarSU4 (E : Type*) [Fintype E] : Measure (E → SU4) :=
  Measure.pi fun _ : E => haarSU4

instance piHaarSU4_prob (E : Type*) [Fintype E] : IsProbabilityMeasure (piHaarSU4 E) := by
  unfold piHaarSU4; infer_instance

instance piHaarSU4_openPos (E : Type*) [Fintype E] : (piHaarSU4 E).IsOpenPosMeasure := by
  unfold piHaarSU4; infer_instance

private lemma ci_su4 {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma cp_su4 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
    {f : X → Y → ℝ} (hf : Continuous (fun p : X × Y => f p.1 p.2)) :
    Continuous (fun x => ∫ y, f x y ∂μ) := by
  refine continuous_iff_continuousAt.mpr fun x₀ => ?_
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have huc : ∀ y : Y, ∃ U ∈ 𝓝 x₀, ∃ V ∈ 𝓝 y, ∀ x ∈ U, ∀ z ∈ V, |f x z - f x₀ z| < ε / 2 := by
    intro y
    have hc : ContinuousAt (fun p : X × Y => |f p.1 p.2 - f x₀ p.2|) (x₀, y) :=
      (hf.sub (hf.comp (continuous_const.prodMk continuous_snd))).abs.continuousAt
    have hopen : {r : ℝ | r < ε / 2} ∈ 𝓝 |f x₀ y - f x₀ y| := by
      rw [sub_self, abs_zero]
      exact (isOpen_lt continuous_id continuous_const).mem_nhds (half_pos hε)
    have hmem : {p : X × Y | |f p.1 p.2 - f x₀ p.2| < ε / 2} ∈ 𝓝 (x₀, y) :=
      hc.preimage_mem_nhds hopen
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
    rcases hmem with ⟨U, hU, V, hV, hUV⟩
    exact ⟨U, hU, V, hV, fun x hx z hz => hUV (Set.mk_mem_prod hx hz)⟩
  choose U hU V hV hUV using huc
  have hcov : (Set.univ : Set Y) ⊆ ⋃ y : Y, interior (V y) := fun y _ =>
    Set.mem_iUnion.mpr ⟨y, mem_interior_iff_mem_nhds.mpr (hV y)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun y => interior (V y))
    (fun _ => isOpen_interior) hcov
  have hU_inter : (⋂ y ∈ s, U y) ∈ 𝓝 x₀ :=
    (Filter.biInter_mem s.finite_toSet).mpr fun y _ => hU y
  refine Filter.mem_of_superset hU_inter fun x hx => ?_
  have hpt : ∀ z : Y, |f x z - f x₀ z| ≤ ε / 2 := by
    intro z
    have hz := hs (Set.mem_univ z)
    simp only [Set.mem_iUnion] at hz
    rcases hz with ⟨y, hy, hzV⟩
    exact (hUV y x ((Set.mem_iInter₂.mp hx) y hy) z (interior_subset hzV)).le
  change dist (∫ y, f x y ∂μ) (∫ y, f x₀ y ∂μ) < ε
  rw [Real.dist_eq]
  have hfx : Continuous (fun y => f x y) := hf.comp (continuous_const.prodMk continuous_id)
  have hfx0 : Continuous (fun y => f x₀ y) := hf.comp (continuous_const.prodMk continuous_id)
  rw [← integral_sub (ci_su4 hfx) (ci_su4 hfx0)]
  calc
    |∫ y, (f x y - f x₀ y) ∂μ| ≤ ∫ y, |f x y - f x₀ y| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _y, (ε / 2) ∂μ := integral_mono (ci_su4 (hfx.sub hfx0).abs) (integrable_const _) hpt
    _ = ε / 2 := by simp
    _ < ε := half_lt_self hε

private lemma piHaarSU4_mul_measurePreserving {E : Type*} [Fintype E] (l r : E → SU4) :
    MeasurePreserving (fun x : E → SU4 => fun e => l e * x e * r e)
      (piHaarSU4 E) (piHaarSU4 E) := by
  unfold piHaarSU4
  refine MeasureTheory.measurePreserving_pi (fun _ : E => haarSU4) (fun _ : E => haarSU4)
    (f := fun e u => l e * u * r e) fun e => ?_
  have hL : MeasurePreserving (fun u : SU4 => l e * u) haarSU4 haarSU4 :=
    MeasureTheory.measurePreserving_mul_left haarSU4 (l e)
  have hR : MeasurePreserving (fun u : SU4 => u * r e) haarSU4 haarSU4 :=
    MeasureTheory.measurePreserving_mul_right haarSU4 (r e)
  exact hR.comp hL

private def piMulEquivSU4 {E : Type*} [Fintype E] (l r : E → SU4) : (E → SU4) ≃ᵐ (E → SU4) where
  toFun x e := l e * x e * r e
  invFun x e := (l e)⁻¹ * x e * (r e)⁻¹
  left_inv x := by funext e; group
  right_inv x := by funext e; group
  measurable_toFun :=
    (continuous_pi fun e => (continuous_const.mul (continuous_apply e)).mul continuous_const).measurable
  measurable_invFun :=
    (continuous_pi fun e => (continuous_const.mul (continuous_apply e)).mul continuous_const).measurable

private lemma measurePreserving_piMulEquivSU4 {E : Type*} [Fintype E] (l r : E → SU4) :
    MeasurePreserving (piMulEquivSU4 l r) (piHaarSU4 E) (piHaarSU4 E) :=
  piHaarSU4_mul_measurePreserving l r

private def piInvEquivSU4 (E : Type*) [Fintype E] : (E → SU4) ≃ᵐ (E → SU4) where
  toFun x e := (x e)⁻¹
  invFun x e := (x e)⁻¹
  left_inv x := by funext e; simp
  right_inv x := by funext e; simp
  measurable_toFun := (continuous_pi fun e => (continuous_apply e).inv).measurable
  measurable_invFun := (continuous_pi fun e => (continuous_apply e).inv).measurable

private lemma measurePreserving_piInvEquivSU4 (E : Type*) [Fintype E] :
    MeasurePreserving (piInvEquivSU4 E) (piHaarSU4 E) (piHaarSU4 E) := by
  unfold piHaarSU4
  exact MeasureTheory.measurePreserving_pi (fun _ : E => haarSU4) (fun _ : E => haarSU4) fun _ =>
    ⟨continuous_inv.measurable, Measure.inv_eq_self haarSU4⟩

private lemma measurePreserving_piHaarSU4_equiv {E₁ E₂ : Type*} [Fintype E₁] [Fintype E₂]
    (e : E₁ ≃ E₂) :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : E₂ => SU4) e)
      (piHaarSU4 E₁) (piHaarSU4 E₂) := by
  let φ : (E₁ → SU4) ≃ᵐ (E₂ → SU4) := MeasurableEquiv.piCongrLeft (fun _ : E₂ => SU4) e
  refine MeasurePreserving.symm φ.symm ⟨φ.symm.measurable, ?_⟩
  refine (Measure.pi_eq fun s _ => ?_).symm
  rw [φ.symm.map_apply]
  have hpre : φ.symm ⁻¹' Set.univ.pi s = Set.univ.pi (fun j : E₂ => s (e.symm j)) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, φ,
      MeasurableEquiv.piCongrLeft, MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk,
      Equiv.piCongrLeft_symm_apply]
    constructor
    · intro h j; simpa using h (e.symm j)
    · intro h i; simpa using h (e i)
  rw [hpre]
  unfold piHaarSU4
  rw [Measure.pi_pi]
  exact e.symm.prod_comp (fun i => haarSU4 (s i))

private lemma measurePreserving_piHaarSU4_sum {E₁ E₂ : Type*} [Fintype E₁] [Fintype E₂] :
    MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ : E₁ ⊕ E₂ => SU4))
      (piHaarSU4 (E₁ ⊕ E₂)) ((piHaarSU4 E₁).prod (piHaarSU4 E₂)) :=
  measurePreserving_sumPiEquivProdPi (fun _ : E₁ ⊕ E₂ => haarSU4)

private lemma measurePreserving_piHaarSU4_curry {ι E : Type*} [Fintype ι] [Fintype E] :
    MeasurePreserving (MeasurableEquiv.curry ι E SU4)
      (piHaarSU4 (ι × E)) (Measure.pi fun _ : ι => piHaarSU4 E) := by
  let e := MeasurableEquiv.curry ι E SU4
  refine MeasurePreserving.symm e.symm ⟨e.symm.measurable, ?_⟩
  refine (Measure.pi_eq fun s _ => ?_).symm
  rw [e.symm.map_apply]
  have hpre : e.symm ⁻¹' Set.univ.pi s = Set.univ.pi (fun i => Set.univ.pi (fun j => s (i, j))) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, e,
      MeasurableEquiv.curry, Equiv.curry, Prod.forall]
    rfl
  rw [hpre, Measure.pi_pi]
  simp_rw [piHaarSU4, Measure.pi_pi]
  exact (Fintype.prod_prod_type (fun p : ι × E => haarSU4 (s p))).symm

/-! ### 1. Exact 32-Term Real Frobenius Pairing & `ℤ₄` Center Group of `SU(4)` -/

/-- The 32 real Frobenius coordinates of `U ∈ SU(4)` scaled by `1/2`:
`su4Coord (i, j, false) U = (1/2) Re(U_{ij})`, `su4Coord (i, j, true) U = (1/2) Im(U_{ij})`. -/
def su4Coord (c : Fin 4 × Fin 4 × Bool) (U : SU4) : ℝ :=
  if c.2.2 then (1 / 2 : ℝ) * (U.1 c.1 c.2.1).im else (1 / 2 : ℝ) * (U.1 c.1 c.2.1).re

lemma continuous_su4Coord (c : Fin 4 × Fin 4 × Bool) : Continuous (su4Coord c) := by
  unfold su4Coord
  split_ifs
  · exact continuous_const.mul (Complex.continuous_im.comp (SU4.continuous_entry c.1 c.2.1))
  · exact continuous_const.mul (Complex.continuous_re.comp (SU4.continuous_entry c.1 c.2.1))

/-- Normalized real Hilbert–Schmidt inner product `⟨u, v⟩ = (1/4) Re Tr(u v⁻¹)` on `SU(4)`. -/
def su4Inner (u v : SU4) : ℝ := SU4.normTrace (u * v⁻¹)

/-- **Exact 32-Term Real Frobenius Factorization on `SU(4)`**:
`(1/4) Re Tr(u vᴴ) = ∑_{i,j,b} su4Coord (i, j, b) u * su4Coord (i, j, b) v`. -/
theorem su4Inner_eq_sum32 (u v : SU4) :
    su4Inner u v = ∑ c : Fin 4 × Fin 4 × Bool, su4Coord c u * su4Coord c v := by
  unfold su4Inner SU4.normTrace su4NormTraceMat
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, su4Coord, ↓reduceIte, Bool.false_eq_true]
  simp only [SU4.mul_val, SU4.inv_val, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma su4Inner_symm (u v : SU4) : su4Inner u v = su4Inner v u := by
  unfold su4Inner
  rw [← SU4.normTrace_inv]
  congr 1; group

lemma su4Inner_abs_le_one (u v : SU4) : |su4Inner u v| ≤ 1 :=
  SU4.abs_normTrace_le_one (u * v⁻¹)

lemma continuous_su4Inner : Continuous (fun p : SU4 × SU4 => su4Inner p.1 p.2) := by
  unfold su4Inner
  exact SU4.continuous_normTrace.comp (continuous_fst.mul continuous_snd.inv)

lemma su4NormTrace_conj (a u : SU4) : SU4.normTrace (a * u * a⁻¹) = SU4.normTrace u := by
  rw [SU4.normTrace_mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]

/-- Exact bi-invariance of `su4Inner` under left and right `SU(4)` multiplication. -/
lemma su4Inner_mul_left_right (a b u v : SU4) :
    su4Inner (a * u * b) (a * v * b) = su4Inner u v := by
  unfold su4Inner
  have h : (a * u * b) * (a * v * b)⁻¹ = a * (u * v⁻¹) * a⁻¹ := by group
  rw [h, su4NormTrace_conj]

/-- Matrix representation `i^q · I₄` of the `ℤ₄` center element `q : Fin 4` in `SU(4)`. -/
def su4CenterMat (q : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  (Complex.I ^ q.val) • (1 : Matrix (Fin 4) (Fin 4) ℂ)

lemma su4CenterMat_unitary (q : Fin 4) :
    (su4CenterMat q)ᴴ * su4CenterMat q = 1 := by
  unfold su4CenterMat
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, smul_smul]
  have h1 : star (Complex.I ^ q.val) * Complex.I ^ q.val = 1 := by
    have hstar : star (Complex.I ^ q.val) = (-Complex.I) ^ q.val := by
      simp
    rw [hstar, ← mul_pow]
    have hI : (-Complex.I) * Complex.I = 1 := by
      calc (-Complex.I) * Complex.I = -(Complex.I * Complex.I) := by ring
        _ = -(-1) := by rw [Complex.I_mul_I]
        _ = 1 := by ring
    rw [hI, one_pow]
  rw [h1, one_smul]

lemma su4CenterMat_det (q : Fin 4) : Matrix.det (su4CenterMat q) = 1 := by
  unfold su4CenterMat
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  rw [← pow_mul, mul_comm, pow_mul]
  have hI4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I * Complex.I) * (Complex.I * Complex.I) := by ring
      _ = (-1) * (-1) := by rw [Complex.I_mul_I]
      _ = 1 := by ring
  rw [hI4, one_pow]

/-- Exact `ℤ₄` center element `i^q · I₄ ∈ Z(SU(4))` for `q : Fin 4`. -/
def su4Center (q : Fin 4) : SU4 :=
  ⟨su4CenterMat q, su4CenterMat_unitary q, su4CenterMat_det q⟩

lemma su4Center_zero : su4Center 0 = 1 := by
  apply Subtype.ext
  simp [su4Center, su4CenterMat]

lemma su4Center_comm (q : Fin 4) (u : SU4) : su4Center q * u = u * su4Center q := by
  apply Subtype.ext
  simp [su4Center, su4CenterMat]

/-! ### 2. 3D Spatial `SU(4)` Slice Geometry, Gauge Action & `ℤ₄³` Center Twists -/

/-- A spatial `SU(4)` gauge field configuration on the 3D torus `EdgeRect a b c`. -/
abbrev SpaceRectSU4 (a b c : ℕ) : Type := EdgeRect a b c → SU4

/-- A 3D local `SU(4)` gauge transformation on `VertexRect a b c`. -/
abbrev GaugeRectSU4 (a b c : ℕ) : Type := VertexRect a b c → SU4

/-- Product Haar probability measure on spatial `SU(4)` configurations `SpaceRectSU4 a b c`. -/
def spaceHaarSU4 (a b c : ℕ) : Measure (SpaceRectSU4 a b c) := piHaarSU4 (EdgeRect a b c)

/-- Product Haar probability measure on 3D `SU(4)` gauge transformations `GaugeRectSU4 a b c`. -/
def gaugeHaarSU4 (a b c : ℕ) : Measure (GaugeRectSU4 a b c) := piHaarSU4 (VertexRect a b c)

instance spaceHaarSU4_prob (a b c : ℕ) : IsProbabilityMeasure (spaceHaarSU4 a b c) :=
  piHaarSU4_prob (EdgeRect a b c)

instance gaugeHaarSU4_prob (a b c : ℕ) : IsProbabilityMeasure (gaugeHaarSU4 a b c) :=
  piHaarSU4_prob (VertexRect a b c)

instance spaceHaarSU4_openPos (a b c : ℕ) : (spaceHaarSU4 a b c).IsOpenPosMeasure :=
  piHaarSU4_openPos (EdgeRect a b c)

instance gaugeHaarSU4_openPos (a b c : ℕ) : (gaugeHaarSU4 a b c).IsOpenPosMeasure :=
  piHaarSU4_openPos (VertexRect a b c)

/-- Spatial `SU(4)` plaquette holonomy on a 3D slice `x : SpaceRectSU4 a b c`. -/
def spPlaqHolSU4 {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (x : SpaceRectSU4 a b c) (v : VertexRect a b c) (μ ν : Fin 3) : SU4 :=
  x (v, μ) * x (stepVertexRect v μ, ν) * (x (stepVertexRect v ν, μ))⁻¹ * (x (v, ν))⁻¹

/-- Spatial plaquette action sum `∑_v ∑_{μ < ν < 3} (1/4) Re Tr(U_p)` on a 3D `SU(4)` slice. -/
def spActionSU4 {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c] (x : SpaceRectSU4 a b c) : ℝ :=
  ∑ v : VertexRect a b c, ∑ p ∈ spPlaqPairs, SU4.normTrace (spPlaqHolSU4 x v p.1 p.2)

/-- Local 3D `SU(4)` gauge action `(g · x)(v, μ) = g(v) x(v, μ) g(v + e_μ)⁻¹`. -/
def gaugeActSU4 {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (g : GaugeRectSU4 a b c) (x : SpaceRectSU4 a b c) : SpaceRectSU4 a b c :=
  fun e => g e.1 * x e * (g (stepVertexRect e.1 e.2))⁻¹

lemma gaugeActSU4_mul {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (g h : GaugeRectSU4 a b c) (x : SpaceRectSU4 a b c) :
    gaugeActSU4 (fun v => g v * h v) x = gaugeActSU4 g (gaugeActSU4 h x) := by
  funext e; simp only [gaugeActSU4]; group

lemma spPlaqHolSU4_gaugeAct {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (g : GaugeRectSU4 a b c) (x : SpaceRectSU4 a b c) (v : VertexRect a b c) (μ ν : Fin 3) :
    spPlaqHolSU4 (gaugeActSU4 g x) v μ ν = g v * spPlaqHolSU4 x v μ ν * (g v)⁻¹ := by
  simp only [spPlaqHolSU4, gaugeActSU4, stepVertexRect_comm v ν μ]
  group

theorem spActionSU4_gaugeAct {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (g : GaugeRectSU4 a b c) (x : SpaceRectSU4 a b c) :
    spActionSU4 (gaugeActSU4 g x) = spActionSU4 x := by
  unfold spActionSU4
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun p _ => ?_
  rw [spPlaqHolSU4_gaugeAct, su4NormTrace_conj]

/-- Temporal `SU(4)` plaquette sum between consecutive slices `x, y` coupled by temporal links `g`. -/
def tempActionSU4 {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (x y : SpaceRectSU4 a b c) (g : GaugeRectSU4 a b c) : ℝ :=
  ∑ v : VertexRect a b c, ∑ μ : Fin 3,
    SU4.normTrace (x (v, μ) * g (stepVertexRect v μ) * (y (v, μ))⁻¹ * (g v)⁻¹)

lemma tempActionSU4_eq_sum_inner {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (x y : SpaceRectSU4 a b c) (g : GaugeRectSU4 a b c) :
    tempActionSU4 x y g = ∑ e : EdgeRect a b c, su4Inner (x e) (gaugeActSU4 g y e) := by
  unfold tempActionSU4 su4Inner
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun ⟨v, μ⟩ _ => ?_
  congr 1
  simp only [gaugeActSU4]
  group

/-- One-step 4D `SU(4)` Wilson slab action `(1/2) S_sp(x) + (1/2) S_sp(y) + S_temp(x, y, g)`. -/
def stepActionSU4 {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (x y : SpaceRectSU4 a b c) (g : GaugeRectSU4 a b c) : ℝ :=
  (1 / 2 : ℝ) * spActionSU4 x + (1 / 2 : ℝ) * spActionSU4 y + tempActionSU4 x y g

lemma continuous_spPlaqHolSU4 {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (v : VertexRect a b c) (μ ν : Fin 3) :
    Continuous (fun x : SpaceRectSU4 a b c => spPlaqHolSU4 x v μ ν) := by
  unfold spPlaqHolSU4
  exact (((continuous_apply (v, μ)).mul (continuous_apply (stepVertexRect v μ, ν))).mul
    (continuous_apply (stepVertexRect v ν, μ)).inv).mul (continuous_apply (v, ν)).inv

lemma continuous_spActionSU4 {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c] :
    Continuous (spActionSU4 (a := a) (b := b) (c := c)) := by
  unfold spActionSU4
  refine continuous_finsetSum _ fun v _ => continuous_finsetSum _ fun p _ => ?_
  exact SU4.continuous_normTrace.comp (continuous_spPlaqHolSU4 v p.1 p.2)

lemma continuous_gaugeActSU4_swap (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] :
    Continuous (fun p : SpaceRectSU4 a b c × GaugeRectSU4 a b c => gaugeActSU4 p.2 p.1) := by
  refine continuous_pi fun e => ?_
  have h1 : Continuous (fun p : SpaceRectSU4 a b c × GaugeRectSU4 a b c => p.2 e.1) :=
    (continuous_apply e.1).comp continuous_snd
  have h2 : Continuous (fun p : SpaceRectSU4 a b c × GaugeRectSU4 a b c => p.1 e) :=
    (continuous_apply e).comp continuous_fst
  have h3 : Continuous (fun p : SpaceRectSU4 a b c × GaugeRectSU4 a b c =>
      (p.2 (stepVertexRect e.1 e.2))⁻¹) :=
    ((continuous_apply (stepVertexRect e.1 e.2)).comp continuous_snd).inv
  exact (h1.mul h2).mul h3

lemma continuous_gaugeActSU4_right (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c]
    (y : SpaceRectSU4 a b c) :
    Continuous (fun g : GaugeRectSU4 a b c => gaugeActSU4 g y) := by
  refine continuous_pi fun e => ?_
  have h1 : Continuous (fun g : GaugeRectSU4 a b c => g e.1) := continuous_apply e.1
  have h3 : Continuous (fun g : GaugeRectSU4 a b c => (g (stepVertexRect e.1 e.2))⁻¹) :=
    (continuous_apply (stepVertexRect e.1 e.2)).inv
  exact (h1.mul continuous_const).mul h3

lemma continuous_tempActionSU4 {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c] :
    Continuous (fun p : SpaceRectSU4 a b c × SpaceRectSU4 a b c × GaugeRectSU4 a b c =>
      tempActionSU4 p.1 p.2.1 p.2.2) := by
  unfold tempActionSU4
  refine continuous_finsetSum _ fun v _ => continuous_finsetSum _ fun μ _ => ?_
  have h1 : Continuous (fun p : SpaceRectSU4 a b c × SpaceRectSU4 a b c × GaugeRectSU4 a b c =>
      p.1 (v, μ)) := (continuous_apply (v, μ)).comp continuous_fst
  have h2 : Continuous (fun p : SpaceRectSU4 a b c × SpaceRectSU4 a b c × GaugeRectSU4 a b c =>
      p.2.2 (stepVertexRect v μ)) :=
    (continuous_apply (stepVertexRect v μ)).comp (continuous_snd.comp continuous_snd)
  have h3 : Continuous (fun p : SpaceRectSU4 a b c × SpaceRectSU4 a b c × GaugeRectSU4 a b c =>
      (p.2.1 (v, μ))⁻¹) :=
    ((continuous_apply (v, μ)).comp (continuous_fst.comp continuous_snd)).inv
  have h4 : Continuous (fun p : SpaceRectSU4 a b c × SpaceRectSU4 a b c × GaugeRectSU4 a b c =>
      (p.2.2 v)⁻¹) :=
    ((continuous_apply v).comp (continuous_snd.comp continuous_snd)).inv
  exact SU4.continuous_normTrace.comp (((h1.mul h2).mul h3).mul h4)

lemma continuous_stepActionSU4 {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c] :
    Continuous (fun p : SpaceRectSU4 a b c × SpaceRectSU4 a b c × GaugeRectSU4 a b c =>
      stepActionSU4 p.1 p.2.1 p.2.2) := by
  unfold stepActionSU4
  have h1 : Continuous (fun p : SpaceRectSU4 a b c × SpaceRectSU4 a b c × GaugeRectSU4 a b c =>
      spActionSU4 p.1) := continuous_spActionSU4.comp continuous_fst
  have h2 : Continuous (fun p : SpaceRectSU4 a b c × SpaceRectSU4 a b c × GaugeRectSU4 a b c =>
      spActionSU4 p.2.1) := continuous_spActionSU4.comp (continuous_fst.comp continuous_snd)
  exact ((continuous_const.mul h1).add (continuous_const.mul h2)).add continuous_tempActionSU4

/-! ### 3. One-Step 4D `SU(4)` Gauge-Projected Wilson Transfer Kernel & `ℤ₄³` Center Twists -/

/-- The genuine gauge-projected one-step 4D `SU(4)` Wilson transfer kernel:
`K_{a,b,c,β}^{(4)}(x, y) = ∫_g exp(β * stepActionSU4 x y g) dg`. -/
def su4WilsonKernel (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ)
    (x y : SpaceRectSU4 a b c) : ℝ :=
  ∫ g, Real.exp (β * stepActionSU4 x y g) ∂gaugeHaarSU4 a b c

/-- Unprojected temporal-gauge 4D `SU(4)` kernel. -/
def su4UnprojKernel (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ)
    (x y : SpaceRectSU4 a b c) : ℝ :=
  Real.exp (β * ((1 / 2 : ℝ) * spActionSU4 x + (1 / 2 : ℝ) * spActionSU4 y +
    ∑ e : EdgeRect a b c, su4Inner (x e) (y e)))

lemma su4WilsonKernel_eq_gaugeAvg {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (β : ℝ) (x y : SpaceRectSU4 a b c) :
    su4WilsonKernel a b c β x y =
      ∫ g, su4UnprojKernel a b c β x (gaugeActSU4 g y) ∂gaugeHaarSU4 a b c := by
  unfold su4WilsonKernel su4UnprojKernel stepActionSU4
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  dsimp only
  rw [spActionSU4_gaugeAct, tempActionSU4_eq_sum_inner]

lemma continuous_su4WilsonKernel (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ) :
    Continuous (fun p : SpaceRectSU4 a b c × SpaceRectSU4 a b c => su4WilsonKernel a b c β p.1 p.2) := by
  unfold su4WilsonKernel
  have hmap : Continuous (fun q : (SpaceRectSU4 a b c × SpaceRectSU4 a b c) × GaugeRectSU4 a b c =>
      (q.1.1, q.1.2, q.2)) :=
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  exact cp_su4 (f := fun (p : SpaceRectSU4 a b c × SpaceRectSU4 a b c) (g : GaugeRectSU4 a b c) =>
      Real.exp (β * stepActionSU4 p.1 p.2 g))
    ((continuous_const.mul (continuous_stepActionSU4.comp hmap)).rexp)

theorem su4WilsonKernel_pos (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ)
    (x y : SpaceRectSU4 a b c) : 0 < su4WilsonKernel a b c β x y := by
  unfold su4WilsonKernel
  have hmap : Continuous (fun g : GaugeRectSU4 a b c => (x, y, g)) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hc : Continuous (fun g : GaugeRectSU4 a b c => Real.exp (β * stepActionSU4 x y g)) :=
    (continuous_const.mul (continuous_stepActionSU4.comp hmap)).rexp
  obtain ⟨g₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  have hle : Real.exp (β * stepActionSU4 x y g₀) ≤
      ∫ g, Real.exp (β * stepActionSU4 x y g) ∂gaugeHaarSU4 a b c := by
    calc Real.exp (β * stepActionSU4 x y g₀)
        = ∫ _g, Real.exp (β * stepActionSU4 x y g₀) ∂gaugeHaarSU4 a b c := by simp
      _ ≤ ∫ g, Real.exp (β * stepActionSU4 x y g) ∂gaugeHaarSU4 a b c :=
          integral_mono (integrable_const _) (ci_su4 hc) fun g => hmin (Set.mem_univ g)
  exact lt_of_lt_of_le (Real.exp_pos _) hle

theorem su4WilsonKernel_symm (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ)
    (x y : SpaceRectSU4 a b c) : su4WilsonKernel a b c β x y = su4WilsonKernel a b c β y x := by
  unfold su4WilsonKernel
  have hmp : MeasurePreserving (piInvEquivSU4 (VertexRect a b c))
      (gaugeHaarSU4 a b c) (gaugeHaarSU4 a b c) :=
    measurePreserving_piInvEquivSU4 _
  rw [← hmp.integral_comp' (fun g => Real.exp (β * stepActionSU4 y x g))]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  dsimp only
  congr 2
  unfold stepActionSU4 tempActionSU4
  have hsum : ∑ v : VertexRect a b c, ∑ μ : Fin 3,
      SU4.normTrace (x (v, μ) * g (stepVertexRect v μ) * (y (v, μ))⁻¹ * (g v)⁻¹) =
      ∑ v : VertexRect a b c, ∑ μ : Fin 3,
      SU4.normTrace (y (v, μ) * (piInvEquivSU4 (VertexRect a b c) g (stepVertexRect v μ)) *
        (x (v, μ))⁻¹ * (piInvEquivSU4 (VertexRect a b c) g v)⁻¹) := by
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun μ _ => ?_
    simp only [piInvEquivSU4, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, inv_inv]
    rw [← SU4.normTrace_inv (x (v, μ) * g (stepVertexRect v μ) * (y (v, μ))⁻¹ * (g v)⁻¹)]
    have hconj : (x (v, μ) * g (stepVertexRect v μ) * (y (v, μ))⁻¹ * (g v)⁻¹)⁻¹ =
        g v * (y (v, μ) * (g (stepVertexRect v μ))⁻¹ * (x (v, μ))⁻¹ * g v) * (g v)⁻¹ := by
      group
    rw [hconj, su4NormTrace_conj]
  linarith

theorem su4WilsonKernel_gauge_right (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ)
    (h : GaugeRectSU4 a b c) (x y : SpaceRectSU4 a b c) :
    su4WilsonKernel a b c β x (gaugeActSU4 h y) = su4WilsonKernel a b c β x y := by
  rw [su4WilsonKernel_eq_gaugeAvg, su4WilsonKernel_eq_gaugeAvg]
  have hmp : MeasurePreserving (piMulEquivSU4 (fun _ => (1 : SU4)) h)
      (gaugeHaarSU4 a b c) (gaugeHaarSU4 a b c) :=
    measurePreserving_piMulEquivSU4 _ _
  rw [← hmp.integral_comp' (fun g => su4UnprojKernel a b c β x (gaugeActSU4 g y))]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  dsimp only
  have heq : gaugeActSU4 (piMulEquivSU4 (fun _ => (1 : SU4)) h g) y =
      gaugeActSU4 g (gaugeActSU4 h y) := by
    rw [← gaugeActSU4_mul]
    congr 1; funext v; simp [piMulEquivSU4]
  rw [heq]

theorem su4WilsonKernel_gauge_left (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ)
    (h : GaugeRectSU4 a b c) (x y : SpaceRectSU4 a b c) :
    su4WilsonKernel a b c β (gaugeActSU4 h x) y = su4WilsonKernel a b c β x y := by
  rw [su4WilsonKernel_symm, su4WilsonKernel_gauge_right, su4WilsonKernel_symm]

@[simp]
theorem su4WilsonKernel_zero (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c]
    (x y : SpaceRectSU4 a b c) : su4WilsonKernel a b c 0 x y = 1 := by
  simp [su4WilsonKernel]

/-- Seam multiplier in `Z(SU(4)) ≅ ℤ₄` for a 3D spatial center twist `α : Fin 3 → Fin 4`. -/
def su4CenterSign {a b c : ℕ} (α : Fin 3 → Fin 4) (e : EdgeRect a b c) : SU4 :=
  if (match e.2 with
    | 0 => e.1.1.val == 0
    | 1 => e.1.2.1.val == 0
    | 2 => e.1.2.2.val == 0) then su4Center (α e.2) else 1

/-- Spatial `ℤ₄³` center twist multiplying seam links by `i^{α_μ} I₄ ∈ Z(SU(4))`. -/
def su4CenterTwist {a b c : ℕ} (α : Fin 3 → Fin 4) (x : SpaceRectSU4 a b c) : SpaceRectSU4 a b c :=
  fun e => su4CenterSign α e * x e

lemma su4CenterSign_comm {a b c : ℕ} (α : Fin 3 → Fin 4) (e : EdgeRect a b c) (u : SU4) :
    su4CenterSign α e * u = u * su4CenterSign α e := by
  unfold su4CenterSign
  split_ifs
  · exact su4Center_comm _ u
  · simp

lemma su4CenterSign_step_ne {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (α : Fin 3 → Fin 4) (v : VertexRect a b c) {μ ν : Fin 3} (hμν : μ ≠ ν) :
    su4CenterSign α (stepVertexRect v ν, μ) = su4CenterSign α (v, μ) := by
  fin_cases μ <;> fin_cases ν <;> first | exact absurd rfl hμν | rfl

lemma su4CenterTwist_gaugeAct {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (α : Fin 3 → Fin 4) (g : GaugeRectSU4 a b c) (x : SpaceRectSU4 a b c) :
    su4CenterTwist α (gaugeActSU4 g x) = gaugeActSU4 g (su4CenterTwist α x) := by
  funext e
  simp only [su4CenterTwist, gaugeActSU4, mul_assoc]
  rw [← mul_assoc (su4CenterSign α e) (g e.1), su4CenterSign_comm α e (g e.1), mul_assoc]

lemma continuous_su4CenterTwist {a b c : ℕ} (α : Fin 3 → Fin 4) :
    Continuous (su4CenterTwist (a := a) (b := b) (c := c) α) :=
  continuous_pi fun e => continuous_const.mul (continuous_apply e)

lemma measurePreserving_su4CenterTwist (a b c : ℕ) (α : Fin 3 → Fin 4) :
    MeasurePreserving (su4CenterTwist (a := a) (b := b) (c := c) α)
      (spaceHaarSU4 a b c) (spaceHaarSU4 a b c) := by
  have h : su4CenterTwist (a := a) (b := b) (c := c) α =
      ⇑(piMulEquivSU4 (su4CenterSign (a := a) (b := b) (c := c) α) (fun _ => 1)) := by
    funext x e; simp [su4CenterTwist, piMulEquivSU4]
  rw [h]
  exact measurePreserving_piMulEquivSU4 _ _

private lemma spPlaqHolSU4_centerTwist {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (α : Fin 3 → Fin 4) (x : SpaceRectSU4 a b c) (v : VertexRect a b c)
    {μ ν : Fin 3} (hne : μ ≠ ν) :
    spPlaqHolSU4 (su4CenterTwist α x) v μ ν = spPlaqHolSU4 x v μ ν := by
  unfold spPlaqHolSU4 su4CenterTwist
  rw [su4CenterSign_step_ne α v hne, su4CenterSign_step_ne α v hne.symm]
  set z₁ := su4CenterSign α (v, μ)
  set z₂ := su4CenterSign α (v, ν)
  have hz1 : ∀ u : SU4, z₁ * u = u * z₁ := su4CenterSign_comm α (v, μ)
  have hz2 : ∀ u : SU4, z₂ * u = u * z₂ := su4CenterSign_comm α (v, ν)
  have hz1i : ∀ u : SU4, z₁⁻¹ * u = u * z₁⁻¹ := fun u => by
    have h := congrArg (fun w => z₁⁻¹ * w * z₁⁻¹) (hz1 u).symm
    simpa [mul_assoc] using h
  have hz2i : ∀ u : SU4, z₂⁻¹ * u = u * z₂⁻¹ := fun u => by
    have h := congrArg (fun w => z₂⁻¹ * w * z₂⁻¹) (hz2 u).symm
    simpa [mul_assoc] using h
  set a := x (v, μ)
  set b := x (stepVertexRect v μ, ν)
  set c := (x (stepVertexRect v ν, μ))⁻¹
  set d := (x (v, ν))⁻¹
  have hcentral : ∀ (z : SU4), (∀ u : SU4, z * u = u * z) →
      ∀ (u w : SU4), u * (z * w) = z * (u * w) := fun z hz u w => by
    rw [← mul_assoc, ← hz u, mul_assoc]
  simp only [mul_inv_rev, mul_assoc]
  rw [hcentral z₁⁻¹ hz1i c (d * z₂⁻¹), hcentral z₁⁻¹ hz1i b (c * (d * z₂⁻¹)),
    hcentral z₂ hz2 a (z₁⁻¹ * (b * (c * (d * z₂⁻¹)))),
    hcentral z₁⁻¹ hz1i a (b * (c * (d * z₂⁻¹)))]
  have hdz : d * z₂⁻¹ = z₂⁻¹ * d := (hz2i d).symm
  calc
    z₁ * (z₂ * (z₁⁻¹ * (a * (b * (c * (d * z₂⁻¹))))))
        = z₁ * (z₂ * (z₁⁻¹ * (a * (b * (c * (z₂⁻¹ * d)))))) := by rw [hdz]
    _ = z₁ * (z₂ * (z₁⁻¹ * (z₂⁻¹ * (a * (b * (c * d)))))) := by
          rw [hcentral z₂⁻¹ hz2i c d, hcentral z₂⁻¹ hz2i b (c * d),
            hcentral z₂⁻¹ hz2i a (b * (c * d))]
    _ = (z₁ * (z₂ * (z₁⁻¹ * z₂⁻¹))) * (a * (b * (c * d))) := by simp only [mul_assoc]
    _ = a * (b * (c * d)) := by
          have hcancel : z₁ * (z₂ * (z₁⁻¹ * z₂⁻¹)) = 1 := by
            rw [← mul_assoc z₂ z₁⁻¹ z₂⁻¹, hz2 z₁⁻¹, mul_assoc, mul_inv_cancel, mul_one,
              mul_inv_cancel]
          rw [hcancel, one_mul]

lemma spActionSU4_centerTwist {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (α : Fin 3 → Fin 4) (x : SpaceRectSU4 a b c) :
    spActionSU4 (su4CenterTwist α x) = spActionSU4 x := by
  unfold spActionSU4
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun p hp => ?_
  have hne : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.mp hp).2
  rw [spPlaqHolSU4_centerTwist α x v hne]

/-- **Exact `ℤ₄³` Center-Symmetry Invariance of the 4D `SU(4)` Wilson Transfer Kernel**:
holds for all 64 spatial center twists `α : Fin 3 → Fin 4` and ALL `β : ℝ`. -/
theorem su4WilsonKernel_centerTwist (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ)
    (α : Fin 3 → Fin 4) (x y : SpaceRectSU4 a b c) :
    su4WilsonKernel a b c β (su4CenterTwist α x) (su4CenterTwist α y) =
      su4WilsonKernel a b c β x y := by
  rw [su4WilsonKernel_eq_gaugeAvg, su4WilsonKernel_eq_gaugeAvg]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  dsimp only
  unfold su4UnprojKernel
  rw [spActionSU4_centerTwist, spActionSU4_gaugeAct, spActionSU4_centerTwist, spActionSU4_gaugeAct]
  congr 2; congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← su4CenterTwist_gaugeAct]
  unfold su4CenterTwist
  have h := su4Inner_mul_left_right (su4CenterSign α e) 1 (x e) (gaugeActSU4 g y e)
  simpa using h

/-! ### 4. 32-Coordinate Frobenius Finite-Rank Approximation & All-`β` Lüscher Positivity -/

/-- Index set `EdgeRect × (Fin 4 × Fin 4 × Bool)` for the 32 real Frobenius coordinates per link. -/
abbrev CoordIdxSU4 (a b c : ℕ) : Type := EdgeRect a b c × (Fin 4 × Fin 4 × Bool)

/-- Coordinate function `x ↦ su4Coord i.2 (x i.1)` on `SpaceRectSU4 a b c`. -/
def coordFnSU4 {a b c : ℕ} (i : CoordIdxSU4 a b c) (x : SpaceRectSU4 a b c) : ℝ :=
  su4Coord i.2 (x i.1)

/-- Weighted degree-`k` Frobenius monomial `exp((β/2) S_sp(x)) ∏_j coordFnSU4 (s j) x`. -/
def monomFnSU4 (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ)
    (k : ℕ) (s : Fin k → CoordIdxSU4 a b c) (x : SpaceRectSU4 a b c) : ℝ :=
  Real.exp ((β / 2) * spActionSU4 x) * ∏ j : Fin k, coordFnSU4 (s j) x

/-- Gauge-averaged degree-`k` basis function `Φ_{k,s}(x) = ∫_h monomFnSU4 k s (h · x) dh`. -/
def gaugeAvgMonomSU4 (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ)
    (k : ℕ) (s : Fin k → CoordIdxSU4 a b c) (x : SpaceRectSU4 a b c) : ℝ :=
  ∫ h, monomFnSU4 a b c β k s (gaugeActSU4 h x) ∂gaugeHaarSU4 a b c

lemma continuous_monomFnSU4 (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ)
    (k : ℕ) (s : Fin k → CoordIdxSU4 a b c) : Continuous (monomFnSU4 a b c β k s) := by
  unfold monomFnSU4 coordFnSU4
  refine (continuous_const.mul continuous_spActionSU4).rexp.mul ?_
  refine continuous_finsetProd _ fun j _ => ?_
  exact (continuous_su4Coord (s j).2).comp (continuous_apply (s j).1)

lemma continuous_gaugeAvgMonomSU4 (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ)
    (k : ℕ) (s : Fin k → CoordIdxSU4 a b c) : Continuous (gaugeAvgMonomSU4 a b c β k s) := by
  unfold gaugeAvgMonomSU4
  have hc : Continuous (fun p : SpaceRectSU4 a b c × GaugeRectSU4 a b c =>
      monomFnSU4 a b c β k s (gaugeActSU4 p.2 p.1)) :=
    (continuous_monomFnSU4 a b c β k s).comp (continuous_gaugeActSU4_swap a b c)
  exact cp_su4 (f := fun (x : SpaceRectSU4 a b c) (h : GaugeRectSU4 a b c) =>
      monomFnSU4 a b c β k s (gaugeActSU4 h x)) hc

/-- Degree-`M` finite-rank symmetric positive approximation to `su4WilsonKernel a b c β`. -/
def su4WilsonKernelApprox (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ) (M : ℕ)
    (x y : SpaceRectSU4 a b c) : ℝ :=
  ∑ k ∈ Finset.range M, (β ^ k / (k.factorial : ℝ)) *
    ∑ s : Fin k → CoordIdxSU4 a b c,
      gaugeAvgMonomSU4 a b c β k s x * gaugeAvgMonomSU4 a b c β k s y

private lemma sum_su4Inner_eq_sum_coord {a b c : ℕ} (x y : SpaceRectSU4 a b c) :
    ∑ e : EdgeRect a b c, su4Inner (x e) (y e) =
      ∑ i : CoordIdxSU4 a b c, coordFnSU4 i x * coordFnSU4 i y := by
  rw [Fintype.sum_prod_type (f := fun i : CoordIdxSU4 a b c => coordFnSU4 i x * coordFnSU4 i y)]
  refine Finset.sum_congr rfl fun e _ => ?_
  exact su4Inner_eq_sum32 (x e) (y e)

private lemma sum_prod_pow_eq_su4 {ι : Type*} [Fintype ι] (f g : ι → ℝ) (k : ℕ) :
    (∑ i : ι, f i * g i) ^ k =
      ∑ s : Fin k → ι, (∏ j : Fin k, f (s j)) * (∏ j : Fin k, g (s j)) := by
  rw [Fintype.sum_pow]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_mul_distrib]

private lemma su4WilsonKernelApprox_eq_gaugeAvg (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c]
    (β : ℝ) (M : ℕ) (x y : SpaceRectSU4 a b c) :
    su4WilsonKernelApprox a b c β M x y =
      ∫ g, Real.exp ((β / 2) * spActionSU4 x) * Real.exp ((β / 2) * spActionSU4 (gaugeActSU4 g y)) *
        (∑ k ∈ Finset.range M,
          (β * ∑ e : EdgeRect a b c, su4Inner (x e) (gaugeActSU4 g y e)) ^ k / (k.factorial : ℝ))
        ∂gaugeHaarSU4 a b c := by
  let F : SpaceRectSU4 a b c → SpaceRectSU4 a b c → ℝ := fun u v =>
    Real.exp ((β / 2) * spActionSU4 u) * Real.exp ((β / 2) * spActionSU4 v) *
      (∑ k ∈ Finset.range M, (β * ∑ e : EdgeRect a b c, su4Inner (u e) (v e)) ^ k /
        (k.factorial : ℝ))
  have hF_inv : ∀ (h : GaugeRectSU4 a b c) (u v : SpaceRectSU4 a b c),
      F (gaugeActSU4 h u) (gaugeActSU4 h v) = F u v := fun h u v => by
    dsimp only [F]
    rw [spActionSU4_gaugeAct, spActionSU4_gaugeAct]
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    congr 2; congr 1
    refine Finset.sum_congr rfl fun e _ => su4Inner_mul_left_right _ _ _ _
  have hF_eq : ∀ u v : SpaceRectSU4 a b c,
      F u v = ∑ k ∈ Finset.range M, (β ^ k / (k.factorial : ℝ)) *
        ∑ s : Fin k → CoordIdxSU4 a b c,
          monomFnSU4 a b c β k s u * monomFnSU4 a b c β k s v := by
    intro u v
    dsimp only [F]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, sum_su4Inner_eq_sum_coord, sum_prod_pow_eq_su4]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold monomFnSU4; ring
  have hdouble : (∫ g, F x (gaugeActSU4 g y) ∂gaugeHaarSU4 a b c) =
      ∫ h, (∫ g, F (gaugeActSU4 h x) (gaugeActSU4 g y) ∂gaugeHaarSU4 a b c)
        ∂gaugeHaarSU4 a b c := by
    have hconst : ∀ h : GaugeRectSU4 a b c,
        (∫ g, F (gaugeActSU4 h x) (gaugeActSU4 g y) ∂gaugeHaarSU4 a b c) =
          ∫ g, F x (gaugeActSU4 g y) ∂gaugeHaarSU4 a b c := by
      intro h
      have hmp : MeasurePreserving (piMulEquivSU4 h (fun _ => (1 : SU4)))
          (gaugeHaarSU4 a b c) (gaugeHaarSU4 a b c) :=
        measurePreserving_piMulEquivSU4 _ _
      rw [← hmp.integral_comp' (fun g => F (gaugeActSU4 h x) (gaugeActSU4 g y))]
      refine integral_congr_ae (Eventually.of_forall fun g => ?_)
      dsimp only
      have hact : gaugeActSU4 (piMulEquivSU4 h (fun _ => (1 : SU4)) g) y =
          gaugeActSU4 h (gaugeActSU4 g y) := by
        rw [← gaugeActSU4_mul]; congr 1; funext v; simp [piMulEquivSU4]
      rw [hact, hF_inv]
    simp_rw [hconst]
    simp
  change su4WilsonKernelApprox a b c β M x y = ∫ g, F x (gaugeActSU4 g y) ∂gaugeHaarSU4 a b c
  rw [hdouble]
  simp_rw [hF_eq]
  have hint_m : ∀ (k : ℕ) (s : Fin k → CoordIdxSU4 a b c) (z : SpaceRectSU4 a b c),
      Integrable (fun h => monomFnSU4 a b c β k s (gaugeActSU4 h z)) (gaugeHaarSU4 a b c) :=
    fun k s z => ci_su4 ((continuous_monomFnSU4 a b c β k s).comp (continuous_gaugeActSU4_right a b c z))
  have hinner : ∀ h : GaugeRectSU4 a b c,
      (∫ g, (∑ k ∈ Finset.range M, (β ^ k / (k.factorial : ℝ)) *
        ∑ s : Fin k → CoordIdxSU4 a b c, monomFnSU4 a b c β k s (gaugeActSU4 h x) *
          monomFnSU4 a b c β k s (gaugeActSU4 g y)) ∂gaugeHaarSU4 a b c) =
      ∑ k ∈ Finset.range M, (β ^ k / (k.factorial : ℝ)) *
        ∑ s : Fin k → CoordIdxSU4 a b c, monomFnSU4 a b c β k s (gaugeActSU4 h x) *
          gaugeAvgMonomSU4 a b c β k s y := by
    intro h
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul, integral_finsetSum]
      · congr 1; refine Finset.sum_congr rfl fun s _ => ?_
        rw [integral_const_mul]; rfl
      · intro s _; exact (hint_m k s y).const_mul _
    · intro k _
      exact (integrable_finsetSum _ fun s _ => (hint_m k s y).const_mul _).const_mul _
  simp_rw [hinner]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, integral_finsetSum]
    · congr 1; refine Finset.sum_congr rfl fun s _ => ?_
      rw [integral_mul_const]; rfl
    · intro s _; exact (hint_m k s x).mul_const _
  · intro k _
    exact (integrable_finsetSum _ fun s _ => (hint_m k s x).mul_const _).const_mul _

/-- Uniform convergence of the 32-coordinate Frobenius finite-rank positive approximations
`su4WilsonKernelApprox M` to `su4WilsonKernel a b c β` on `SpaceRectSU4 × SpaceRectSU4`. -/
theorem su4WilsonKernelApprox_tendsto_uniform (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ) :
    Tendsto (fun M => sSup {r : ℝ | ∃ x y : SpaceRectSU4 a b c,
        r = |su4WilsonKernel a b c β x y - su4WilsonKernelApprox a b c β M x y|})
      atTop (nhds 0) := by
  let E := Fintype.card (EdgeRect a b c)
  let V := Fintype.card (VertexRect a b c)
  let R : ℝ := |β| * (E : ℝ)
  let C : ℝ := Real.exp (|β| * (3 * (V : ℝ)))
  have hsp : ∀ x : SpaceRectSU4 a b c, |spActionSU4 x| ≤ 3 * (V : ℝ) := by
    intro x
    unfold spActionSU4
    have hcard : spPlaqPairs.card = 3 := by decide
    calc |∑ v : VertexRect a b c, ∑ p ∈ spPlaqPairs, SU4.normTrace (spPlaqHolSU4 x v p.1 p.2)|
        ≤ ∑ v : VertexRect a b c, |∑ p ∈ spPlaqPairs, SU4.normTrace (spPlaqHolSU4 x v p.1 p.2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : VertexRect a b c, ∑ _p ∈ spPlaqPairs, (1 : ℝ) := by
          refine Finset.sum_le_sum fun v _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
          exact Finset.sum_le_sum fun p _ => SU4.abs_normTrace_le_one _
      _ = 3 * (V : ℝ) := by simp [hcard, V]; ring
  have hinner_bd : ∀ u v : SpaceRectSU4 a b c,
      |β * ∑ e : EdgeRect a b c, su4Inner (u e) (v e)| ≤ R := by
    intro u v
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
    calc |∑ e : EdgeRect a b c, su4Inner (u e) (v e)|
        ≤ ∑ e : EdgeRect a b c, |su4Inner (u e) (v e)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e : EdgeRect a b c, (1 : ℝ) :=
          Finset.sum_le_sum fun e _ => su4Inner_abs_le_one _ _
      _ = (E : ℝ) := by simp [E]
  have htail_lim : Tendsto (fun M => C * (Real.exp R - ∑ k ∈ Finset.range M, R ^ k / (k.factorial : ℝ)))
      atTop (nhds 0) := by
    have hsum : HasSum (fun k : ℕ => R ^ k / (k.factorial : ℝ)) (Real.exp R) := by
      simpa [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp R)
    have hsub : Tendsto (fun M => Real.exp R - ∑ k ∈ Finset.range M, R ^ k / (k.factorial : ℝ))
        atTop (nhds (Real.exp R - Real.exp R)) :=
      tendsto_const_nhds.sub hsum.tendsto_sum_nat
    simpa [sub_self, mul_zero] using hsub.const_mul C
  have hpt : ∀ M x y, |su4WilsonKernel a b c β x y - su4WilsonKernelApprox a b c β M x y| ≤
      C * (Real.exp R - ∑ k ∈ Finset.range M, R ^ k / (k.factorial : ℝ)) := by
    intro M x y
    rw [su4WilsonKernel_eq_gaugeAvg, su4WilsonKernelApprox_eq_gaugeAvg]
    have hgy : Continuous (fun g : GaugeRectSU4 a b c => gaugeActSU4 g y) :=
      continuous_gaugeActSU4_right a b c y
    have hsum_cont : Continuous (fun g : GaugeRectSU4 a b c =>
        ∑ e : EdgeRect a b c, su4Inner (x e) (gaugeActSU4 g y e)) := by
      refine continuous_finsetSum _ fun e _ => ?_
      have he : Continuous (fun g : GaugeRectSU4 a b c => (x e, gaugeActSU4 g y e)) :=
        continuous_const.prodMk ((continuous_apply e).comp hgy)
      exact continuous_su4Inner.comp he
    have hc1 : Continuous (fun g : GaugeRectSU4 a b c => su4UnprojKernel a b c β x (gaugeActSU4 g y)) := by
      unfold su4UnprojKernel
      exact (continuous_const.mul ((continuous_const.add
        (continuous_const.mul (continuous_spActionSU4.comp hgy))).add hsum_cont)).rexp
    have hc2 : Continuous (fun g : GaugeRectSU4 a b c =>
        Real.exp ((β / 2) * spActionSU4 x) * Real.exp ((β / 2) * spActionSU4 (gaugeActSU4 g y)) *
        (∑ k ∈ Finset.range M, (β * ∑ e : EdgeRect a b c, su4Inner (x e) (gaugeActSU4 g y e)) ^ k /
          (k.factorial : ℝ))) := by
      refine (continuous_const.mul ((continuous_const.mul (continuous_spActionSU4.comp hgy)).rexp)).mul ?_
      refine continuous_finsetSum _ fun k _ => ((continuous_const.mul hsum_cont).pow k).div_const _
    rw [← integral_sub (ci_su4 hc1) (ci_su4 hc2)]
    have habs : |∫ g, (su4UnprojKernel a b c β x (gaugeActSU4 g y) -
        Real.exp ((β / 2) * spActionSU4 x) * Real.exp ((β / 2) * spActionSU4 (gaugeActSU4 g y)) *
        (∑ k ∈ Finset.range M, (β * ∑ e : EdgeRect a b c, su4Inner (x e) (gaugeActSU4 g y e)) ^ k /
          (k.factorial : ℝ))) ∂gaugeHaarSU4 a b c| ≤
        ∫ g, |su4UnprojKernel a b c β x (gaugeActSU4 g y) -
        Real.exp ((β / 2) * spActionSU4 x) * Real.exp ((β / 2) * spActionSU4 (gaugeActSU4 g y)) *
        (∑ k ∈ Finset.range M, (β * ∑ e : EdgeRect a b c, su4Inner (x e) (gaugeActSU4 g y e)) ^ k /
          (k.factorial : ℝ))| ∂gaugeHaarSU4 a b c :=
      abs_integral_le_integral_abs
    refine habs.trans ?_
    refine (integral_mono (ci_su4 (hc1.sub hc2).abs)
      (integrable_const (C * (Real.exp R - ∑ k ∈ Finset.range M, R ^ k / (k.factorial : ℝ))))
      fun g => ?_).trans (by simp)
    dsimp only [Pi.sub_apply]
    set z : ℝ := β * ∑ e : EdgeRect a b c, su4Inner (x e) (gaugeActSU4 g y e)
    have hunp : su4UnprojKernel a b c β x (gaugeActSU4 g y) =
        Real.exp ((β / 2) * spActionSU4 x) * Real.exp ((β / 2) * spActionSU4 (gaugeActSU4 g y)) *
          Real.exp z := by
      unfold su4UnprojKernel
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; dsimp only [z]; ring
    rw [hunp, ← mul_sub, abs_mul,
      abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
    have hpre : Real.exp ((β / 2) * spActionSU4 x) *
        Real.exp ((β / 2) * spActionSU4 (gaugeActSU4 g y)) ≤ C := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : (β / 2) * spActionSU4 x ≤ |β| / 2 * (3 * (V : ℝ)) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_mul_of_nonneg_left (hsp x) (by positivity)
      have h2 : (β / 2) * spActionSU4 (gaugeActSU4 g y) ≤ |β| / 2 * (3 * (V : ℝ)) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_mul_of_nonneg_left (hsp _) (by positivity)
      linarith
    have hrem : |Real.exp z - ∑ k ∈ Finset.range M, z ^ k / (k.factorial : ℝ)| ≤
        Real.exp R - ∑ k ∈ Finset.range M, R ^ k / (k.factorial : ℝ) := by
      have hz_sum : HasSum (fun k : ℕ => z ^ k / (k.factorial : ℝ)) (Real.exp z) := by
        simpa [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp z)
      have hR_sum : HasSum (fun k : ℕ => R ^ k / (k.factorial : ℝ)) (Real.exp R) := by
        simpa [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp R)
      have htail_z : HasSum (fun k : ℕ => z ^ (k + M) / ((k + M).factorial : ℝ))
          (Real.exp z - ∑ k ∈ Finset.range M, z ^ k / (k.factorial : ℝ)) :=
        (hasSum_nat_add_iff (f := fun k : ℕ => z ^ k / (k.factorial : ℝ)) M).mpr
          (by simpa [sub_add_cancel] using hz_sum)
      have htail_R : HasSum (fun k : ℕ => R ^ (k + M) / ((k + M).factorial : ℝ))
          (Real.exp R - ∑ k ∈ Finset.range M, R ^ k / (k.factorial : ℝ)) :=
        (hasSum_nat_add_iff (f := fun k : ℕ => R ^ k / (k.factorial : ℝ)) M).mpr
          (by simpa [sub_add_cancel] using hR_sum)
      have hterm : ∀ k : ℕ, ‖z ^ (k + M) / ((k + M).factorial : ℝ)‖ ≤
          R ^ (k + M) / ((k + M).factorial : ℝ) := fun k => by
        have hfac : (0 : ℝ) < ((k + M).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hfac]
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg z) (hinner_bd x (gaugeActSU4 g y)) _) hfac.le
      calc |Real.exp z - ∑ k ∈ Finset.range M, z ^ k / (k.factorial : ℝ)|
          = ‖∑' k : ℕ, z ^ (k + M) / ((k + M).factorial : ℝ)‖ := by
            rw [htail_z.tsum_eq, Real.norm_eq_abs]
        _ ≤ ∑' k : ℕ, ‖z ^ (k + M) / ((k + M).factorial : ℝ)‖ :=
            norm_tsum_le_tsum_norm htail_z.summable.norm
        _ ≤ ∑' k : ℕ, R ^ (k + M) / ((k + M).factorial : ℝ) :=
            htail_z.summable.norm.tsum_le_tsum hterm htail_R.summable
        _ = Real.exp R - ∑ k ∈ Finset.range M, R ^ k / (k.factorial : ℝ) :=
            htail_R.tsum_eq
    exact mul_le_mul hpre hrem (abs_nonneg _) (Real.exp_pos _).le
  refine squeeze_zero (fun M => ?_) (fun M => ?_) htail_lim
  · refine Real.sSup_nonneg ?_
    rintro r ⟨x, y, rfl⟩
    exact abs_nonneg _
  · refine csSup_le ⟨|su4WilsonKernel a b c β (fun _ => 1) (fun _ => 1) -
        su4WilsonKernelApprox a b c β M (fun _ => 1) (fun _ => 1)|, fun _ => 1, fun _ => 1, rfl⟩ ?_
    rintro r ⟨x, y, rfl⟩
    exact hpt M x y

lemma continuous_su4WilsonKernelApprox (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ) (M : ℕ) :
    Continuous (fun p : SpaceRectSU4 a b c × SpaceRectSU4 a b c =>
      su4WilsonKernelApprox a b c β M p.1 p.2) := by
  unfold su4WilsonKernelApprox
  refine continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_finsetSum _ fun s _ => ?_)
  exact ((continuous_gaugeAvgMonomSU4 a b c β k s).comp continuous_fst).mul
    ((continuous_gaugeAvgMonomSU4 a b c β k s).comp continuous_snd)

/-! ### 5. Genuine 4D `SU(4)` Hilbert-Space Transfer Operator `su4TransferCLM` & Lüscher Positivity -/

/-- The genuine 4D `SU(4)` lattice Hilbert space `L²(SpaceRectSU4 a b c, spaceHaarSU4 a b c)`. -/
abbrev LatticeL2SU4 (a b c : ℕ) : Type := Lp ℝ 2 (spaceHaarSU4 a b c)

lemma measurePreserving_gaugeActSU4 (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c]
    (g : GaugeRectSU4 a b c) :
    MeasurePreserving (gaugeActSU4 (a := a) (b := b) (c := c) g)
      (spaceHaarSU4 a b c) (spaceHaarSU4 a b c) := by
  have h : gaugeActSU4 (a := a) (b := b) (c := c) g =
      ⇑(piMulEquivSU4 (fun e : EdgeRect a b c => g e.1)
        (fun e : EdgeRect a b c => (g (stepVertexRect e.1 e.2))⁻¹)) := by
    funext x e; rfl
  rw [h]
  exact measurePreserving_piMulEquivSU4 _ _

/-- Unitary local 3D `SU(4)` gauge transformation operator on `LatticeL2SU4 a b c`. -/
def gaugeUnitarySU4 (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c]
    (g : GaugeRectSU4 a b c) : LatticeL2SU4 a b c →ₗᵢ[ℝ] LatticeL2SU4 a b c :=
  Lp.compMeasurePreservingₗᵢ ℝ (gaugeActSU4 g) (measurePreserving_gaugeActSU4 a b c g)

/-- Unitary `ℤ₄³` center-twist operator on `LatticeL2SU4 a b c`. -/
def su4CenterUnitary (a b c : ℕ) (α : Fin 3 → Fin 4) :
    LatticeL2SU4 a b c →ₗᵢ[ℝ] LatticeL2SU4 a b c :=
  Lp.compMeasurePreservingₗᵢ ℝ (su4CenterTwist α) (measurePreserving_su4CenterTwist a b c α)

/-- The physical gauge-invariant 4D `SU(4)` Hilbert space `ℋ_phys^(4)(a, b, c)`. -/
def physSpaceSU4 (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] : Submodule ℝ (LatticeL2SU4 a b c) where
  carrier := {f | ∀ g : GaugeRectSU4 a b c, gaugeUnitarySU4 a b c g f = f}
  add_mem' hf hg g := by rw [map_add, hf g, hg g]
  zero_mem' g := map_zero _
  smul_mem' r f hf g := by rw [map_smul, hf g]

/-- The genuine 4D `SU(4)` Lüscher transfer operator on `L²(SpaceRectSU4 a b c)`. -/
def su4TransferCLM (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ) :
    LatticeL2SU4 a b c →L[ℝ] LatticeL2SU4 a b c :=
  kernelCLM (μ := spaceHaarSU4 a b c) (su4WilsonKernel a b c β)
    (continuous_su4WilsonKernel a b c β)

private def su4ApproxCLM (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ) (M : ℕ) :
    LatticeL2SU4 a b c →L[ℝ] LatticeL2SU4 a b c :=
  kernelCLM (μ := spaceHaarSU4 a b c) (su4WilsonKernelApprox a b c β M)
    (continuous_su4WilsonKernelApprox a b c β M)

/-- Exact self-adjointness of `su4TransferCLM a b c β` on `LatticeL2SU4 a b c`. -/
theorem su4TransferCLM_symm (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ)
    (f g : LatticeL2SU4 a b c) :
    inner ℝ (su4TransferCLM a b c β f) g = inner ℝ f (su4TransferCLM a b c β g) :=
  kernelCLM_symm (μ := spaceHaarSU4 a b c) (continuous_su4WilsonKernel a b c β)
    (su4WilsonKernel_symm a b c β) f g

lemma continuous_gaugeActSU4_fixed {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (g : GaugeRectSU4 a b c) : Continuous (gaugeActSU4 g) :=
  continuous_pi fun e => (continuous_const.mul (continuous_apply e)).mul continuous_const

/-- `su4TransferCLM` projects every `L²` state into the local-gauge-invariant physical subspace. -/
theorem su4TransferCLM_mem_physSpace (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ)
    (f : LatticeL2SU4 a b c) :
    su4TransferCLM a b c β f ∈ physSpaceSU4 a b c := by
  intro g
  rw [su4TransferCLM, kernelCLM_apply, gaugeUnitarySU4,
    compMeasurePreserving_toLpCont (continuous_gaugeActSU4_fixed g)]
  refine toLpCont_congr _ _ fun x => ?_
  rw [kernelApply_eq_integral, kernelApply_eq_integral]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [su4WilsonKernel_gauge_left]

/-- Exact commutation of `su4TransferCLM` with all 64 `ℤ₄³` spatial center-twist unitaries. -/
theorem su4TransferCLM_comm_centerUnitary (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ)
    (α : Fin 3 → Fin 4) (f : LatticeL2SU4 a b c) :
    su4CenterUnitary a b c α (su4TransferCLM a b c β f) =
      su4TransferCLM a b c β (su4CenterUnitary a b c α f) := by
  rw [su4TransferCLM, kernelCLM_apply, kernelCLM_apply, su4CenterUnitary,
    compMeasurePreserving_toLpCont (continuous_su4CenterTwist α)]
  refine toLpCont_congr _ _ fun x => ?_
  rw [kernelApply_eq_integral, kernelApply_eq_integral]
  let e : SpaceRectSU4 a b c ≃ᵐ SpaceRectSU4 a b c :=
    piMulEquivSU4 (su4CenterSign (a := a) (b := b) (c := c) α) (fun _ => 1)
  have he_eq : ∀ y : SpaceRectSU4 a b c, e y = su4CenterTwist α y := fun y => by
    funext ed; simp [e, piMulEquivSU4, su4CenterTwist]
  have hmp_e : MeasurePreserving e (spaceHaarSU4 a b c) (spaceHaarSU4 a b c) :=
    measurePreserving_piMulEquivSU4 _ _
  have hmp := measurePreserving_su4CenterTwist a b c α
  rw [← hmp_e.integral_comp' (fun y => su4WilsonKernel a b c β (su4CenterTwist α x) y * f y)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving f hmp] with y hy
  rw [he_eq y, su4WilsonKernel_centerTwist]
  change su4WilsonKernel a b c β x y * f (su4CenterTwist α y) =
    su4WilsonKernel a b c β x y *
      (Lp.compMeasurePreserving (su4CenterTwist α) hmp f : SpaceRectSU4 a b c → ℝ) y
  rw [hy]; rfl

private lemma su4ApproxCLM_eq_sum_rankOne (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c]
    (β : ℝ) (M : ℕ) :
    su4ApproxCLM a b c β M =
      ∑ k ∈ Finset.range M, ∑ s : Fin k → CoordIdxSU4 a b c,
        rankOneCLM (μ := spaceHaarSU4 a b c) (gaugeAvgMonomSU4 a b c β k s)
          (continuous_gaugeAvgMonomSU4 a b c β k s) (β ^ k / (k.factorial : ℝ)) := by
  ext f : 1
  rw [su4ApproxCLM, kernelCLM_apply]
  have hsum_apply : (∑ k ∈ Finset.range M, ∑ s : Fin k → CoordIdxSU4 a b c,
      rankOneCLM (μ := spaceHaarSU4 a b c) (gaugeAvgMonomSU4 a b c β k s)
        (continuous_gaugeAvgMonomSU4 a b c β k s) (β ^ k / (k.factorial : ℝ))) f =
      ∑ k ∈ Finset.range M, ∑ s : Fin k → CoordIdxSU4 a b c,
        ((β ^ k / (k.factorial : ℝ)) * inner ℝ (toLpCont (gaugeAvgMonomSU4 a b c β k s)
          (continuous_gaugeAvgMonomSU4 a b c β k s)) f) •
          toLpCont (gaugeAvgMonomSU4 a b c β k s) (continuous_gaugeAvgMonomSU4 a b c β k s) := by
    rw [clm_sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [clm_sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [rankOneCLM, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      smul_smul, mul_comm]
  rw [hsum_apply]
  have htoLp_sum : ∀ {ι : Type} (s : Finset ι) (g : ι → SpaceRectSU4 a b c → ℝ)
      (hg : ∀ i, Continuous (g i)),
      toLpCont (μ := spaceHaarSU4 a b c) (fun x => ∑ i ∈ s, g i x)
          (continuous_finsetSum s fun i _ => hg i) =
        ∑ i ∈ s, toLpCont (g i) (hg i) := by
    intro ι s
    induction s using Finset.induction with
    | empty =>
      intro g hg
      simpa using (toLpCont_zero (μ := spaceHaarSU4 a b c))
    | insert i s hi ih =>
      intro g hg
      have hcs : Continuous (fun x => ∑ j ∈ s, g j x) := continuous_finsetSum s fun j _ => hg j
      have hcongr : toLpCont (μ := spaceHaarSU4 a b c) (fun x => ∑ j ∈ insert i s, g j x)
          (continuous_finsetSum (insert i s) fun j _ => hg j) =
          toLpCont (μ := spaceHaarSU4 a b c) (fun x => g i x + ∑ j ∈ s, g j x) ((hg i).add hcs) :=
        toLpCont_congr _ _ fun x => Finset.sum_insert hi
      rw [hcongr, toLpCont_add (g i) (fun x => ∑ j ∈ s, g j x) (hg i) hcs, ih g hg,
        Finset.sum_insert hi]
  have hf1 : Integrable (fun y => f y) (spaceHaarSU4 a b c) := (Lp.memLp f).integrable one_le_two
  have hint_prod : ∀ k (s : Fin k → CoordIdxSU4 a b c),
      Integrable (fun y => gaugeAvgMonomSU4 a b c β k s y * f y) (spaceHaarSU4 a b c) := by
    intro k s
    obtain ⟨M₀, _, hM₀⟩ := exists_abs_bound (continuous_gaugeAvgMonomSU4 a b c β k s)
    refine (hf1.norm.const_mul M₀).mono'
      ((continuous_gaugeAvgMonomSU4 a b c β k s).aestronglyMeasurable.mul
        (Lp.memLp f).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM₀ y) (abs_nonneg _)
  have hker_eq : ∀ x : SpaceRectSU4 a b c,
      kernelApply (μ := spaceHaarSU4 a b c) (su4WilsonKernelApprox a b c β M)
        (continuous_su4WilsonKernelApprox a b c β M) f x =
      ∑ k ∈ Finset.range M, ∑ s : Fin k → CoordIdxSU4 a b c,
        ((β ^ k / (k.factorial : ℝ)) * inner ℝ (toLpCont (gaugeAvgMonomSU4 a b c β k s)
          (continuous_gaugeAvgMonomSU4 a b c β k s)) f) * gaugeAvgMonomSU4 a b c β k s x := by
    intro x
    rw [kernelApply_eq_integral]
    have hre : (fun y => su4WilsonKernelApprox a b c β M x y * f y) =
        fun y => ∑ k ∈ Finset.range M, ∑ s : Fin k → CoordIdxSU4 a b c,
          ((β ^ k / (k.factorial : ℝ)) * gaugeAvgMonomSU4 a b c β k s x) *
            (gaugeAvgMonomSU4 a b c β k s y * f y) := by
      funext y
      unfold su4WilsonKernelApprox
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hre, integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun s _ => ?_
        rw [integral_const_mul, inner_toLpCont_left]
        ring
      · intro s _; exact (hint_prod k s).const_mul _
    · intro k _
      exact integrable_finsetSum _ fun s _ => (hint_prod k s).const_mul _
  have hcont_inner : ∀ k : ℕ, Continuous (fun x => ∑ s : Fin k → CoordIdxSU4 a b c,
      ((β ^ k / (k.factorial : ℝ)) * inner ℝ (toLpCont (gaugeAvgMonomSU4 a b c β k s)
        (continuous_gaugeAvgMonomSU4 a b c β k s)) f) * gaugeAvgMonomSU4 a b c β k s x) :=
    fun k => continuous_finsetSum _ fun s _ =>
      continuous_const.mul (continuous_gaugeAvgMonomSU4 a b c β k s)
  rw [toLpCont_congr _ (continuous_finsetSum (Finset.range M) fun k _ => hcont_inner k) hker_eq]
  rw [htoLp_sum (Finset.range M) _ hcont_inner]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [htoLp_sum Finset.univ (fun s x =>
      ((β ^ k / (k.factorial : ℝ)) * inner ℝ (toLpCont (gaugeAvgMonomSU4 a b c β k s)
        (continuous_gaugeAvgMonomSU4 a b c β k s)) f) * gaugeAvgMonomSU4 a b c β k s x)
      (fun s => continuous_const.mul (continuous_gaugeAvgMonomSU4 a b c β k s))]
  refine Finset.sum_congr rfl fun s _ => toLpCont_smul _ _ _

private lemma su4ApproxCLM_tendsto_norm (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ) :
    Tendsto (fun M => su4ApproxCLM a b c β M) atTop (nhds (su4TransferCLM a b c β)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (su4WilsonKernelApprox_tendsto_uniform a b c β)) ε hε
  refine ⟨N, fun M hM => ?_⟩
  set S_M := sSup {r : ℝ | ∃ x y : SpaceRectSU4 a b c,
      r = |su4WilsonKernel a b c β x y - su4WilsonKernelApprox a b c β M x y|}
  have hS_nn : 0 ≤ S_M := Real.sSup_nonneg (by rintro r ⟨x, y, rfl⟩; exact abs_nonneg _)
  have hN' := hN M hM
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hS_nn] at hN'
  have hbdd : BddAbove {r : ℝ | ∃ x y : SpaceRectSU4 a b c,
      r = |su4WilsonKernel a b c β x y - su4WilsonKernelApprox a b c β M x y|} :=
    bddAbove_range_of_cont
      (((continuous_su4WilsonKernel a b c β).sub (continuous_su4WilsonKernelApprox a b c β M)).abs)
  rw [dist_eq_norm, norm_sub_rev]
  have hsub : su4TransferCLM a b c β - su4ApproxCLM a b c β M =
      kernelCLM (μ := spaceHaarSU4 a b c)
        (fun x y => su4WilsonKernel a b c β x y - su4WilsonKernelApprox a b c β M x y)
        ((continuous_su4WilsonKernel a b c β).sub (continuous_su4WilsonKernelApprox a b c β M)) :=
    kernelCLM_sub _ _
  rw [hsub]
  have hle : ‖kernelCLM (μ := spaceHaarSU4 a b c)
      (fun x y => su4WilsonKernel a b c β x y - su4WilsonKernelApprox a b c β M x y)
      ((continuous_su4WilsonKernel a b c β).sub (continuous_su4WilsonKernelApprox a b c β M))‖ ≤ S_M :=
    kernelCLM_opNorm_le _ hS_nn fun x y => le_csSup hbdd ⟨x, y, rfl⟩
  exact lt_of_le_of_lt hle hN'

/-- **Compactness of the Genuine 4D `SU(4)` Wilson Transfer Operator** for all `a, b, c ≥ 1` and all `β : ℝ`. -/
theorem isCompactOperator_su4Transfer (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ) :
    IsCompactOperator (su4TransferCLM a b c β) := by
  have hcomp : ∀ M : ℕ, IsCompactOperator (su4ApproxCLM a b c β M) := fun M => by
    rw [su4ApproxCLM_eq_sum_rankOne]
    refine isCompactOperator_finset_sum _ _ fun k _ => isCompactOperator_finset_sum _ _ fun s _ => ?_
    exact isCompactOperator_rankOneCLM _ _ _
  exact isCompactOperator_of_tendsto (su4ApproxCLM_tendsto_norm a b c β) (Eventually.of_forall hcomp)

/-- **Unconditional All-`β` Lüscher Positivity of `su4TransferCLM` on ALL of `L²(SpaceRectSU4 a b c)`**:
for EVERY `β ≥ 0` and EVERY `f ∈ L²(SpaceRectSU4 a b c)`, `0 ≤ ⟨f, T_β^(4) f⟩`. -/
theorem su4TransferCLM_nonneg (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] {β : ℝ} (hβ : 0 ≤ β)
    (f : LatticeL2SU4 a b c) :
    0 ≤ inner ℝ f (su4TransferCLM a b c β f) := by
  have happrox_nn : ∀ M : ℕ, 0 ≤ inner ℝ f (su4ApproxCLM a b c β M f) := fun M => by
    rw [su4ApproxCLM_eq_sum_rankOne, clm_sum_apply, inner_sum]
    refine Finset.sum_nonneg fun k _ => ?_
    rw [clm_sum_apply, inner_sum]
    refine Finset.sum_nonneg fun s _ => ?_
    simp only [rankOneCLM, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      real_inner_smul_right, real_inner_comm f]
    have hcoeff : 0 ≤ β ^ k / (k.factorial : ℝ) := by positivity
    have hsq : 0 ≤ inner ℝ f (toLpCont (gaugeAvgMonomSU4 a b c β k s)
        (continuous_gaugeAvgMonomSU4 a b c β k s)) *
        inner ℝ f (toLpCont (gaugeAvgMonomSU4 a b c β k s)
          (continuous_gaugeAvgMonomSU4 a b c β k s)) := mul_self_nonneg _
    nlinarith
  have hlim_op : Tendsto (fun M => su4ApproxCLM a b c β M f) atTop
      (nhds (su4TransferCLM a b c β f)) :=
    ((ContinuousLinearMap.apply ℝ (LatticeL2SU4 a b c) f).continuous.tendsto _).comp
      (su4ApproxCLM_tendsto_norm a b c β)
  have hlim : Tendsto (fun M => inner ℝ f (su4ApproxCLM a b c β M f)) atTop
      (nhds (inner ℝ f (su4TransferCLM a b c β f))) :=
    tendsto_const_nhds.inner hlim_op
  exact ge_of_tendsto' hlim happrox_nn

/-- Integral form of Lüscher positivity for continuous test functions on 4D `SU(4)`. -/
theorem su4WilsonKernel_psd (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] {β : ℝ} (hβ : 0 ≤ β)
    {f : SpaceRectSU4 a b c → ℝ} (hf : Continuous f) :
    0 ≤ ∫ x, ∫ y, f x * su4WilsonKernel a b c β x y * f y
      ∂spaceHaarSU4 a b c ∂spaceHaarSU4 a b c := by
  have h0 := su4TransferCLM_nonneg a b c hβ (toLpCont f hf)
  rw [su4TransferCLM, kernelCLM_apply, inner_toLpCont_toLpCont] at h0
  have heq : (∫ x, f x * kernelApply (μ := spaceHaarSU4 a b c) (su4WilsonKernel a b c β)
      (continuous_su4WilsonKernel a b c β) (toLpCont f hf) x ∂spaceHaarSU4 a b c) =
      ∫ x, ∫ y, f x * su4WilsonKernel a b c β x y * f y
        ∂spaceHaarSU4 a b c ∂spaceHaarSU4 a b c := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [kernelApply_toLpCont, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => by ring)
  linarith

/-! ### 6. All-`β` Bare 4D `SU(4)` Reflection Positivity, Log-Convexity & `DiscreteLatticeLaw` -/

/-- General bilinear Cauchy–Schwarz for any symmetric positive semidefinite operator `T` on a real
Hilbert space: `⟨u, T v⟩² ≤ ⟨u, T u⟩ ⟨v, T v⟩`. -/
lemma inner_psd_cauchy_schwarz {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (hT_symm : ∀ x y, inner ℝ (T x) y = inner ℝ x (T y))
    (hT_nn : ∀ x, 0 ≤ inner ℝ x (T x)) (u v : H) :
    (inner ℝ u (T v)) ^ 2 ≤ inner ℝ u (T u) * inner ℝ v (T v) := by
  set a : ℝ := inner ℝ u (T u)
  set b : ℝ := inner ℝ u (T v)
  set c : ℝ := inner ℝ v (T v)
  have hquad : ∀ t : ℝ, 0 ≤ a + 2 * b * t + c * t ^ 2 := fun t => by
    have h0 := hT_nn (u + t • v)
    have hvu : inner ℝ v (T u) = b := by rw [← hT_symm, real_inner_comm]
    have hexp : inner ℝ (u + t • v) (T (u + t • v)) = a + 2 * b * t + c * t ^ 2 := by
      simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, hvu]
      dsimp only [a, b, c]; ring
    linarith
  have hc_nn : 0 ≤ c := hT_nn v
  rcases eq_or_lt_of_le hc_nn with hc0 | hcpos
  · have hb0 : b = 0 := by
      by_contra hb
      have h1 := hquad (-(a + 1) / (2 * b))
      rw [← hc0] at h1
      have h2 : a + 2 * b * (-(a + 1) / (2 * b)) + 0 * (-(a + 1) / (2 * b)) ^ 2 = -1 := by
        field_simp [hb]; ring
      linarith
    rw [hb0, ← hc0]; norm_num
  · have hmin := hquad (-b / c)
    have hval : a + 2 * b * (-b / c) + c * (-b / c) ^ 2 = (a * c - b ^ 2) / c := by
      field_simp [hcpos.ne']; ring
    rw [hval] at hmin
    have hnum : 0 ≤ a * c - b ^ 2 := by
      have := mul_nonneg hmin hcpos.le
      rwa [div_mul_cancel₀ _ hcpos.ne'] at this
    linarith

private lemma clm_mul_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A B : H →L[ℝ] H) (x : H) : (A * B) x = A (B x) := rfl

private lemma clm_one_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (x : H) : (1 : H →L[ℝ] H) x = x := rfl

/-- Self-adjointness of any integer power `T^k` of a self-adjoint operator `T`. -/
lemma clm_pow_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (hT_symm : ∀ x y, inner ℝ (T x) y = inner ℝ x (T y)) :
    ∀ (k : ℕ) (x y : H), inner ℝ ((T ^ k) x) y = inner ℝ x ((T ^ k) y) := by
  intro k
  induction k with
  | zero => intro x y; simp [pow_zero]
  | succ k ih =>
    intro x y
    conv_lhs => rw [pow_succ', clm_mul_apply]
    rw [hT_symm, ih]
    conv_rhs => rw [pow_succ, clm_mul_apply]

/-- Nonnegativity of `⟨f, T^k f⟩` for ALL `k : ℕ` for any self-adjoint PSD operator `T`. -/
lemma clm_pow_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (hT_symm : ∀ x y, inner ℝ (T x) y = inner ℝ x (T y))
    (hT_nn : ∀ x, 0 ≤ inner ℝ x (T x)) (k : ℕ) (f : H) :
    0 ≤ inner ℝ f ((T ^ k) f) := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hsplit : inner ℝ f ((T ^ (m + m)) f) = ‖(T ^ m) f‖ ^ 2 := by
      rw [pow_add, clm_mul_apply, ← clm_pow_symm T hT_symm m,
        real_inner_self_eq_norm_sq]
    rw [hsplit]; exact sq_nonneg _
  · have hsplit : inner ℝ f ((T ^ (2 * m + 1)) f) = inner ℝ ((T ^ m) f) (T ((T ^ m) f)) := by
      have heq : 2 * m + 1 = m + (1 + m) := by omega
      rw [heq, pow_add, pow_add, pow_one, clm_mul_apply, clm_mul_apply,
        ← clm_pow_symm T hT_symm m]
    rw [hsplit]; exact hT_nn _

/-- General log-convexity `⟨f, T^{k+1} f⟩² ≤ ⟨f, T^k f⟩ ⟨f, T^{k+2} f⟩` for EVERY `k : ℕ` and
EVERY self-adjoint PSD operator `T` (no spectral theorem or square root required). -/
lemma clm_pow_log_convex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (hT_symm : ∀ x y, inner ℝ (T x) y = inner ℝ x (T y))
    (hT_nn : ∀ x, 0 ≤ inner ℝ x (T x)) (k : ℕ) (f : H) :
    (inner ℝ f ((T ^ (k + 1)) f)) ^ 2 ≤
      inner ℝ f ((T ^ k) f) * inner ℝ f ((T ^ (k + 2)) f) := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hmid : inner ℝ f ((T ^ (m + m + 1)) f) = inner ℝ ((T ^ m) f) ((T ^ (m + 1)) f) := by
      have heq : m + m + 1 = m + (m + 1) := by omega
      rw [heq, pow_add, clm_mul_apply, ← clm_pow_symm T hT_symm m]
    have hl : inner ℝ f ((T ^ (m + m)) f) = ‖(T ^ m) f‖ ^ 2 := by
      rw [pow_add, clm_mul_apply, ← clm_pow_symm T hT_symm m,
        real_inner_self_eq_norm_sq]
    have hr : inner ℝ f ((T ^ (m + m + 2)) f) = ‖(T ^ (m + 1)) f‖ ^ 2 := by
      have heq : m + m + 2 = (m + 1) + (m + 1) := by omega
      rw [heq, pow_add, clm_mul_apply, ← clm_pow_symm T hT_symm (m + 1),
        real_inner_self_eq_norm_sq]
    rw [hmid, hl, hr]
    have hcs := abs_real_inner_le_norm ((T ^ m) f) ((T ^ (m + 1)) f)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rw [sq_abs, mul_pow] at hsq
    exact hsq
  · have hcs := inner_psd_cauchy_schwarz T hT_symm hT_nn ((T ^ m) f) ((T ^ (m + 1)) f)
    have hmid : inner ℝ ((T ^ m) f) (T ((T ^ (m + 1)) f)) =
        inner ℝ f ((T ^ (2 * m + 1 + 1)) f) := by
      rw [clm_pow_symm T hT_symm m]
      congr 1
      have heq : 2 * m + 1 + 1 = m + (1 + (m + 1)) := by omega
      conv_rhs => rw [heq, pow_add, pow_add, pow_one, clm_mul_apply, clm_mul_apply]
    have hl : inner ℝ ((T ^ m) f) (T ((T ^ m) f)) = inner ℝ f ((T ^ (2 * m + 1)) f) := by
      rw [clm_pow_symm T hT_symm m]
      congr 1
      have heq : 2 * m + 1 = m + (1 + m) := by omega
      conv_rhs => rw [heq, pow_add, pow_add, pow_one, clm_mul_apply, clm_mul_apply]
    have hr : inner ℝ ((T ^ (m + 1)) f) (T ((T ^ (m + 1)) f)) =
        inner ℝ f ((T ^ (2 * m + 1 + 2)) f) := by
      rw [clm_pow_symm T hT_symm (m + 1)]
      congr 1
      have heq : 2 * m + 1 + 2 = (m + 1) + (1 + (m + 1)) := by omega
      conv_rhs => rw [heq, pow_add T (m + 1) (1 + (m + 1)), clm_mul_apply,
        pow_add T 1 (m + 1), pow_one, clm_mul_apply]
    rw [hmid, hl, hr] at hcs
    exact hcs

/-- **All-`β` 4D `SU(4)` Transfer-Power Nonnegativity**:
for ALL `a, b, c ≥ 1`, ALL `β ≥ 0`, ALL `k : ℕ`, and EVERY `f ∈ L²(SpaceRectSU4 a b c)`,
`0 ≤ ⟨f, (T_β^(4))^k f⟩`. -/
theorem su4TransferCLM_pow_nonneg (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c]
    {β : ℝ} (hβ : 0 ≤ β) (k : ℕ) (f : LatticeL2SU4 a b c) :
    0 ≤ inner ℝ f (((su4TransferCLM a b c β) ^ k) f) :=
  clm_pow_nonneg (su4TransferCLM a b c β) (su4TransferCLM_symm a b c β)
    (su4TransferCLM_nonneg a b c hβ) k f

/-- **All-`β` Bare 4D `SU(4)` Correlator Log-Convexity**:
for ALL `a, b, c ≥ 1`, ALL `β ≥ 0`, ALL `k : ℕ`, and EVERY `f ∈ L²(SpaceRectSU4 a b c)`,
`⟨f, T^{k+1} f⟩² ≤ ⟨f, T^k f⟩ ⟨f, T^{k+2} f⟩`. -/
theorem su4_bare_correlator_log_convex (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c]
    {β : ℝ} (hβ : 0 ≤ β) (k : ℕ) (f : LatticeL2SU4 a b c) :
    (inner ℝ f (((su4TransferCLM a b c β) ^ (k + 1)) f)) ^ 2 ≤
      inner ℝ f (((su4TransferCLM a b c β) ^ k) f) *
        inner ℝ f (((su4TransferCLM a b c β) ^ (k + 2)) f) :=
  clm_pow_log_convex (su4TransferCLM a b c β) (su4TransferCLM_symm a b c β)
    (su4TransferCLM_nonneg a b c hβ) k f

/-- **Strict Positivity of ALL Bare 4D `SU(4)` Correlators from `T f ≠ 0`**:
for any `β ≥ 0` and any state `f ∈ L²(SpaceRectSU4 a b c)` with `T_β^(4) f ≠ 0` (including any
nonzero vacuum-subtracted gauge-invariant observable not in `ker T`), `0 < ⟨f, T^k f⟩` for ALL `k : ℕ`. -/
theorem su4_correlator_pos_of_apply_ne_zero (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c]
    {β : ℝ} (hβ : 0 ≤ β) {f : LatticeL2SU4 a b c} (hf : su4TransferCLM a b c β f ≠ 0) :
    ∀ k : ℕ, 0 < inner ℝ f (((su4TransferCLM a b c β) ^ k) f) := by
  set T := su4TransferCLM a b c β
  have hT_symm := su4TransferCLM_symm a b c β
  have hT_nn := su4TransferCLM_nonneg a b c hβ
  have h0 : 0 < inner ℝ f ((T ^ 0) f) := by
    have hf0 : f ≠ 0 := fun h => hf (by rw [h, map_zero])
    rw [pow_zero, clm_one_apply, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hf0)
  have h1 : 0 < inner ℝ f ((T ^ 1) f) := by
    have hcs := inner_psd_cauchy_schwarz T hT_symm hT_nn f (T f)
    have hmid : inner ℝ f (T (T f)) = ‖T f‖ ^ 2 := by
      rw [← hT_symm, real_inner_self_eq_norm_sq]
    have hnorm_pos : 0 < (‖T f‖ ^ 2) ^ 2 := sq_pos_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hf))
    rw [hmid] at hcs
    have hnn1 : 0 ≤ inner ℝ f (T f) := hT_nn f
    have hnn2 : 0 ≤ inner ℝ (T f) (T (T f)) := hT_nn (T f)
    have hpos_mul : 0 < inner ℝ f (T f) * inner ℝ (T f) (T (T f)) := lt_of_lt_of_le hnorm_pos hcs
    have hne : inner ℝ f (T f) ≠ 0 := fun hz => by rw [hz, zero_mul] at hpos_mul; exact lt_irrefl 0 hpos_mul
    simpa [pow_one] using lt_of_le_of_ne hnn1 (Ne.symm hne)
  have hall : ∀ k : ℕ, 0 < inner ℝ f ((T ^ k) f) ∧ 0 < inner ℝ f ((T ^ (k + 1)) f) := by
    intro k
    induction k with
    | zero => exact ⟨h0, h1⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hlc := su4_bare_correlator_log_convex a b c hβ k f
      have hsq_pos : 0 < (inner ℝ f ((T ^ (k + 1)) f)) ^ 2 := sq_pos_of_pos ih.2
      have hprod_pos : 0 < inner ℝ f ((T ^ k) f) * inner ℝ f ((T ^ (k + 2)) f) :=
        lt_of_lt_of_le hsq_pos hlc
      have hnn := su4TransferCLM_pow_nonneg a b c hβ (k + 2) f
      rcases eq_or_lt_of_le hnn with hz | hpos
      · rw [← hz, mul_zero] at hprod_pos
        exact absurd hprod_pos (lt_irrefl 0)
      · exact hpos
  exact fun k => (hall k).1

/-- **Concrete Bare 4D `SU(4)` Instantiation of `MinimalBridge.DiscreteLatticeLaw` at ALL `β ≥ 0`**:
for ANY finite 3D spatial torus `(a, b, c)`, ANY coupling `β ≥ 0`, ANY lattice spacing `a_lat > 0`,
and ANY observable `f ∈ L²(SpaceRectSU4 a b c)` with `su4TransferCLM a b c β f ≠ 0`, the literal
bare 4D `SU(4)` Wilson autocorrelation sequence `D(k) = ⟨f, (T_β^(4))^k f⟩` satisfies every axiom
of `MinimalBridge.DiscreteLatticeLaw` (strict positivity + log-convexity), without renormalization
constants or derivatives. -/
def su4BareDiscreteLatticeLaw (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c]
    {β a_lat : ℝ} (hβ : 0 ≤ β) (ha : 0 < a_lat)
    (f : LatticeL2SU4 a b c) (hf : su4TransferCLM a b c β f ≠ 0) :
    MinimalBridge.DiscreteLatticeLaw where
  a := a_lat
  a_pos := ha
  D := fun k => inner ℝ f (((su4TransferCLM a b c β) ^ k) f)
  D_pos := su4_correlator_pos_of_apply_ne_zero a b c hβ hf
  log_convex := fun k => su4_bare_correlator_log_convex a b c hβ k f

/-- **Bare 4D `SU(4)` Renormalization-Invariant Discrete Reciprocal Ratio Decay**:
any bound on the bare 4D `SU(4)` discrete reciprocal flexibility sum `∑_{k=K₀}^{K-1} φ_β^(4)(k) ≤ I`
directly certifies exponential decay of bare 4D `SU(4)` correlator ratios at all `β ≥ 0`. -/
theorem su4_bare_discrete_reciprocal_decay (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c]
    {β a_lat m₀ I : ℝ} (hβ : 0 ≤ β) (ha : 0 < a_lat)
    (f : LatticeL2SU4 a b c) (hf : su4TransferCLM a b c β f ≠ 0)
    {K₀ K : ℕ} (hle : K₀ ≤ K) (hm₀ : 0 < m₀) (hI : 0 ≤ I)
    (hinit : m₀ ≤ (su4BareDiscreteLatticeLaw a b c hβ ha f hf).stepFlex K₀)
    (hpos : ∀ k, K₀ ≤ k → k ≤ K → 0 < (su4BareDiscreteLatticeLaw a b c hβ ha f hf).stepFlex k)
    (hbud : ∑ k ∈ Finset.Ico K₀ K,
      (su4BareDiscreteLatticeLaw a b c hβ ha f hf).stepRecipLoss k ≤ I) :
    inner ℝ f (((su4TransferCLM a b c β) ^ K) f) /
        inner ℝ f (((su4TransferCLM a b c β) ^ K₀) f) ≤
      Real.exp (-(((K - K₀ : ℕ) : ℝ) * a_lat) / (1 / m₀ + I)) :=
  (su4BareDiscreteLatticeLaw a b c hβ ha f hf).discrete_reciprocal_ratio_decay
    hle hm₀ hI hinit hpos hbud

/-! ### 7. Exact `T`-Step 4D `SU(4)` Periodic Trace Identity & All-`β` `ℤ₄³` Center-Twist Bound -/

/-- `(m + 1)`-step iterated 4D `SU(4)` Wilson transfer kernel. -/
def su4WilsonKernelPow (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ) :
    ℕ → SpaceRectSU4 a b c → SpaceRectSU4 a b c → ℝ
  | 0, x, y => su4WilsonKernel a b c β x y
  | m + 1, x, y =>
      ∫ z, su4WilsonKernelPow a b c β m x z * su4WilsonKernel a b c β z y ∂spaceHaarSU4 a b c

private lemma continuous_kern_conv_su4 {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {K₁ K₂ : X → X → ℝ}
    (h₁ : Continuous (fun p : X × X => K₁ p.1 p.2))
    (h₂ : Continuous (fun p : X × X => K₂ p.1 p.2)) :
    Continuous (fun p : X × X => ∫ z, K₁ p.1 z * K₂ z p.2 ∂μ) :=
  cp_su4 (f := fun (p : X × X) (z : X) => K₁ p.1 z * K₂ z p.2)
    ((h₁.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
      (h₂.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))

lemma continuous_su4WilsonKernelPow (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ) :
    ∀ m : ℕ, Continuous (fun p : SpaceRectSU4 a b c × SpaceRectSU4 a b c =>
      su4WilsonKernelPow a b c β m p.1 p.2) := by
  intro m
  induction m with
  | zero => exact continuous_su4WilsonKernel a b c β
  | succ m ih => exact continuous_kern_conv_su4 ih (continuous_su4WilsonKernel a b c β)

private def chainSliceSU4 {a b c m : ℕ} (x y : SpaceRectSU4 a b c)
    (w : Fin m → SpaceRectSU4 a b c) (i : Fin (m + 2)) : SpaceRectSU4 a b c :=
  if _ : i.val = 0 then x
  else if _ : i.val = m + 1 then y
  else w ⟨i.val - 1, by omega⟩

private lemma chainSliceSU4_zero {a b c m : ℕ} (x y : SpaceRectSU4 a b c)
    (w : Fin m → SpaceRectSU4 a b c) {i : Fin (m + 2)} (h : i.val = 0) :
    chainSliceSU4 x y w i = x := by simp [chainSliceSU4, h]

private lemma chainSliceSU4_last {a b c m : ℕ} (x y : SpaceRectSU4 a b c)
    (w : Fin m → SpaceRectSU4 a b c) {i : Fin (m + 2)} (h : i.val = m + 1) :
    chainSliceSU4 x y w i = y := by simp [chainSliceSU4, h]

private lemma chainSliceSU4_mid {a b c m : ℕ} (x y : SpaceRectSU4 a b c)
    (w : Fin m → SpaceRectSU4 a b c) {i : Fin (m + 2)} (h0 : i.val ≠ 0) (hl : i.val ≠ m + 1) :
    chainSliceSU4 x y w i = w ⟨i.val - 1, by omega⟩ := by simp [chainSliceSU4, h0, hl]

private def slabActionSU4 {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c] (m : ℕ)
    (x y : SpaceRectSU4 a b c) (w : Fin m → SpaceRectSU4 a b c)
    (g : Fin (m + 1) → GaugeRectSU4 a b c) : ℝ :=
  ∑ k : Fin (m + 1),
    stepActionSU4 (chainSliceSU4 x y w k.castSucc) (chainSliceSU4 x y w k.succ) (g k)

private def slabHaarSU4 (a b c m : ℕ) :
    Measure ((Fin m → SpaceRectSU4 a b c) × (Fin (m + 1) → GaugeRectSU4 a b c)) :=
  (Measure.pi fun _ : Fin m => spaceHaarSU4 a b c).prod
    (Measure.pi fun _ : Fin (m + 1) => gaugeHaarSU4 a b c)

private instance slabHaarSU4_prob (a b c m : ℕ) : IsProbabilityMeasure (slabHaarSU4 a b c m) := by
  unfold slabHaarSU4; infer_instance

private lemma continuous_spActionSU4_comp {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    {X : Type*} [TopologicalSpace X] {f : X → SpaceRectSU4 a b c} (hf : Continuous f) :
    Continuous (fun x => spActionSU4 (f x)) := by
  unfold spActionSU4 spPlaqHolSU4
  refine continuous_finsetSum _ fun v _ => continuous_finsetSum _ fun p _ => ?_
  refine SU4.continuous_normTrace.comp ?_
  exact ((((continuous_apply (v, p.1)).comp hf).mul
    ((continuous_apply (stepVertexRect v p.1, p.2)).comp hf)).mul
    ((continuous_apply (stepVertexRect v p.2, p.1)).comp hf).inv).mul
    ((continuous_apply (v, p.2)).comp hf).inv

private lemma continuous_stepActionSU4_of {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    {X : Type*} [TopologicalSpace X]
    {f₁ f₂ : X → SpaceRectSU4 a b c} {g : X → GaugeRectSU4 a b c}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hg : Continuous g) :
    Continuous (fun x => stepActionSU4 (f₁ x) (f₂ x) (g x)) := by
  unfold stepActionSU4 tempActionSU4
  refine ((continuous_const.mul (continuous_spActionSU4_comp hf₁)).add
    (continuous_const.mul (continuous_spActionSU4_comp hf₂))).add ?_
  refine continuous_finsetSum _ fun v _ => continuous_finsetSum _ fun μ _ => ?_
  refine SU4.continuous_normTrace.comp ?_
  exact ((((continuous_apply (v, μ)).comp hf₁).mul
    ((continuous_apply (stepVertexRect v μ)).comp hg)).mul
    ((continuous_apply (v, μ)).comp hf₂).inv).mul
    ((continuous_apply v).comp hg).inv

private lemma continuous_chainSliceSU4_fst {a b c m : ℕ} (x y : SpaceRectSU4 a b c)
    (i : Fin (m + 2)) :
    Continuous (fun w : Fin m → SpaceRectSU4 a b c => chainSliceSU4 x y w i) := by
  unfold chainSliceSU4
  split_ifs
  · exact continuous_const
  · exact continuous_const
  · exact continuous_apply _

private lemma continuous_chainSliceSU4_pair {a b c m : ℕ} (x : SpaceRectSU4 a b c)
    (i : Fin (m + 2)) :
    Continuous (fun u : SpaceRectSU4 a b c × (Fin m → SpaceRectSU4 a b c) =>
      chainSliceSU4 x u.1 u.2 i) := by
  unfold chainSliceSU4
  split_ifs
  · exact continuous_const
  · exact continuous_fst
  · exact (continuous_apply _).comp continuous_snd

private lemma continuous_chainSliceSU4_diag {a b c m : ℕ} (i : Fin (m + 2)) :
    Continuous (fun u : SpaceRectSU4 a b c × (Fin m → SpaceRectSU4 a b c) =>
      chainSliceSU4 u.1 u.1 u.2 i) := by
  unfold chainSliceSU4
  split_ifs
  · exact continuous_fst
  · exact continuous_fst
  · exact (continuous_apply _).comp continuous_snd

private lemma continuous_slabActionSU4 {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c] (m : ℕ)
    (x y : SpaceRectSU4 a b c) :
    Continuous (fun p : (Fin m → SpaceRectSU4 a b c) × (Fin (m + 1) → GaugeRectSU4 a b c) =>
      slabActionSU4 m x y p.1 p.2) := by
  unfold slabActionSU4
  refine continuous_finsetSum _ fun k _ => ?_
  exact continuous_stepActionSU4_of
    ((continuous_chainSliceSU4_fst x y k.castSucc).comp continuous_fst)
    ((continuous_chainSliceSU4_fst x y k.succ).comp continuous_fst)
    ((continuous_apply k).comp continuous_snd)

private lemma integral_prod2_su4 {X Y : Type}
    [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {F : X × Y → ℝ} (hF : Continuous F) :
    ∫ p, F p ∂(μ.prod ν) = ∫ x, ∫ y, F (x, y) ∂ν ∂μ :=
  integral_prod F (ci_su4 hF)

private lemma integral_prod_prod_su4 {X₁ X₂ Y₁ Y₂ : Type}
    [TopologicalSpace X₁] [CompactSpace X₁] [SecondCountableTopology X₁]
    [MeasurableSpace X₁] [BorelSpace X₁] {μ₁ : Measure X₁} [IsProbabilityMeasure μ₁]
    [TopologicalSpace X₂] [CompactSpace X₂] [SecondCountableTopology X₂]
    [MeasurableSpace X₂] [BorelSpace X₂] {μ₂ : Measure X₂} [IsProbabilityMeasure μ₂]
    [TopologicalSpace Y₁] [CompactSpace Y₁] [SecondCountableTopology Y₁]
    [MeasurableSpace Y₁] [BorelSpace Y₁] {ν₁ : Measure Y₁} [IsProbabilityMeasure ν₁]
    [TopologicalSpace Y₂] [CompactSpace Y₂] [SecondCountableTopology Y₂]
    [MeasurableSpace Y₂] [BorelSpace Y₂] {ν₂ : Measure Y₂} [IsProbabilityMeasure ν₂]
    {F : (X₁ × X₂) × (Y₁ × Y₂) → ℝ} (hF : Continuous F) :
    ∫ q, F q ∂((μ₁.prod μ₂).prod (ν₁.prod ν₂)) =
      ∫ x₁, ∫ x₂, ∫ y₁, ∫ y₂, F ((x₁, x₂), (y₁, y₂)) ∂ν₂ ∂ν₁ ∂μ₂ ∂μ₁ := by
  rw [integral_prod F (ci_su4 hF),
    integral_prod (fun p₁ => ∫ p₂, F (p₁, p₂) ∂(ν₁.prod ν₂))
      (ci_su4 (cp_su4 (f := fun p₁ p₂ => F (p₁, p₂)) hF))]
  refine integral_congr_ae (Eventually.of_forall fun x₁ =>
    integral_congr_ae (Eventually.of_forall fun x₂ => ?_))
  exact integral_prod (fun p₂ => F ((x₁, x₂), p₂))
    (ci_su4 (hF.comp (continuous_const.prodMk continuous_id)))

private lemma integral_prod3_su4 {X₁ X₂ Y : Type}
    [TopologicalSpace X₁] [CompactSpace X₁] [SecondCountableTopology X₁]
    [MeasurableSpace X₁] [BorelSpace X₁] {μ₁ : Measure X₁} [IsProbabilityMeasure μ₁]
    [TopologicalSpace X₂] [CompactSpace X₂] [SecondCountableTopology X₂]
    [MeasurableSpace X₂] [BorelSpace X₂] {μ₂ : Measure X₂} [IsProbabilityMeasure μ₂]
    [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {F : (X₁ × X₂) × Y → ℝ} (hF : Continuous F) :
    ∫ q, F q ∂((μ₁.prod μ₂).prod ν) =
      ∫ x₁, ∫ x₂, ∫ y, F ((x₁, x₂), y) ∂ν ∂μ₂ ∂μ₁ := by
  rw [integral_prod F (ci_su4 hF),
    integral_prod (fun u => ∫ y, F (u, y) ∂ν) (ci_su4 (cp_su4 (f := fun u y => F (u, y)) hF))]

private lemma su4WilsonKernelPow_eq_slabIntegral (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ) :
    ∀ (m : ℕ) (x y : SpaceRectSU4 a b c),
      su4WilsonKernelPow a b c β m x y =
        ∫ p, Real.exp (β * slabActionSU4 m x y p.1 p.2) ∂slabHaarSU4 a b c m := by
  intro m
  induction m with
  | zero =>
    intro x y
    symm
    unfold su4WilsonKernelPow su4WilsonKernel slabHaarSU4
    have hc0 : Continuous (fun p : (Fin 0 → SpaceRectSU4 a b c) × (Fin 1 → GaugeRectSU4 a b c) =>
        Real.exp (β * slabActionSU4 0 x y p.1 p.2)) :=
      (continuous_const.mul (continuous_slabActionSU4 0 x y)).rexp
    rw [integral_prod2_su4 hc0]
    have hconst : ∀ w : Fin 0 → SpaceRectSU4 a b c,
        (∫ g : Fin 1 → GaugeRectSU4 a b c, Real.exp (β * slabActionSU4 0 x y w g)
            ∂Measure.pi fun _ => gaugeHaarSU4 a b c) =
          ∫ g₀ : GaugeRectSU4 a b c, Real.exp (β * stepActionSU4 x y g₀) ∂gaugeHaarSU4 a b c := by
      intro w
      let e : (Fin 1 → GaugeRectSU4 a b c) ≃ᵐ GaugeRectSU4 a b c :=
        MeasurableEquiv.funUnique (Fin 1) (GaugeRectSU4 a b c)
      have hmp : MeasurePreserving e (Measure.pi fun _ : Fin 1 => gaugeHaarSU4 a b c)
          (gaugeHaarSU4 a b c) :=
        MeasureTheory.measurePreserving_funUnique (gaugeHaarSU4 a b c) (Fin 1)
      rw [← hmp.integral_comp' (fun g₀ => Real.exp (β * stepActionSU4 x y g₀))]
      refine integral_congr_ae (Eventually.of_forall fun g => ?_)
      simp [slabActionSU4, chainSliceSU4, e]
    simp_rw [hconst]
    simp
  | succ m ih =>
    intro x y
    change (∫ z, su4WilsonKernelPow a b c β m x z * su4WilsonKernel a b c β z y ∂spaceHaarSU4 a b c) = _
    simp_rw [ih]
    unfold su4WilsonKernel
    let eW : (Fin (m + 1) → SpaceRectSU4 a b c) ≃ᵐ
        SpaceRectSU4 a b c × (Fin m → SpaceRectSU4 a b c) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => SpaceRectSU4 a b c) (Fin.last m)
    let eG : (Fin (m + 2) → GaugeRectSU4 a b c) ≃ᵐ
        GaugeRectSU4 a b c × (Fin (m + 1) → GaugeRectSU4 a b c) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => GaugeRectSU4 a b c) (Fin.last (m + 1))
    have hmpW : MeasurePreserving eW (Measure.pi fun _ : Fin (m + 1) => spaceHaarSU4 a b c)
        ((spaceHaarSU4 a b c).prod (Measure.pi fun _ : Fin m => spaceHaarSU4 a b c)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => spaceHaarSU4 a b c) (Fin.last m)
    have hmpG : MeasurePreserving eG (Measure.pi fun _ : Fin (m + 2) => gaugeHaarSU4 a b c)
        ((gaugeHaarSU4 a b c).prod (Measure.pi fun _ : Fin (m + 1) => gaugeHaarSU4 a b c)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) => gaugeHaarSU4 a b c) (Fin.last (m + 1))
    let eAll := eW.prodCongr eG
    have hmpAll : MeasurePreserving eAll (slabHaarSU4 a b c (m + 1))
        (((spaceHaarSU4 a b c).prod (Measure.pi fun _ : Fin m => spaceHaarSU4 a b c)).prod
          ((gaugeHaarSU4 a b c).prod (Measure.pi fun _ : Fin (m + 1) => gaugeHaarSU4 a b c))) :=
      hmpW.prod hmpG
    let F : (SpaceRectSU4 a b c × (Fin m → SpaceRectSU4 a b c)) ×
        (GaugeRectSU4 a b c × (Fin (m + 1) → GaugeRectSU4 a b c)) → ℝ :=
      fun q => Real.exp (β * slabActionSU4 m x q.1.1 q.1.2 q.2.2) *
        Real.exp (β * stepActionSU4 q.1.1 y q.2.1)
    have hF_eq : ∀ p : (Fin (m + 1) → SpaceRectSU4 a b c) × (Fin (m + 2) → GaugeRectSU4 a b c),
        Real.exp (β * slabActionSU4 (m + 1) x y p.1 p.2) = F (eAll p) := by
      intro ⟨w, g⟩
      have heAll_eval : eAll (w, g) = ((w (Fin.last m), fun i => w i.castSucc),
          (g (Fin.last (m + 1)), fun k => g k.castSucc)) := by
        refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (Prod.ext rfl (funext fun k => ?_))
        · change w ((Fin.last m).succAbove i) = w i.castSucc
          rw [Fin.succAbove_last]
        · change g ((Fin.last (m + 1)).succAbove k) = g k.castSucc
          rw [Fin.succAbove_last]
      rw [heAll_eval]
      dsimp only [F]
      rw [← Real.exp_add, ← mul_add]
      congr 2
      unfold slabActionSU4
      rw [Fin.sum_univ_castSucc]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun k _ => ?_
        have hk : k.val < m + 1 := k.isLt
        have h1 : chainSliceSU4 x y w k.castSucc.castSucc =
            chainSliceSU4 x (w (Fin.last m)) (fun i => w i.castSucc) k.castSucc := by
          by_cases h0 : k.val = 0
          · rw [chainSliceSU4_zero x y w (by simp [h0]),
              chainSliceSU4_zero x (w (Fin.last m)) _ (by simp [h0])]
          · rw [chainSliceSU4_mid x y w (by simp [h0]) (by simp; omega),
              chainSliceSU4_mid x (w (Fin.last m)) _ (by simp [h0]) (by simp; omega)]
            rfl
        have h2 : chainSliceSU4 x y w k.castSucc.succ =
            chainSliceSU4 x (w (Fin.last m)) (fun i => w i.castSucc) k.succ := by
          by_cases hlast : k.val + 1 = m + 1
          · rw [chainSliceSU4_mid x y w (by simp) (by simp; omega),
              chainSliceSU4_last x (w (Fin.last m)) _ (by simp [hlast])]
            congr 1; ext; simp; omega
          · rw [chainSliceSU4_mid x y w (by simp) (by simp; omega),
              chainSliceSU4_mid x (w (Fin.last m)) _ (by simp) (by simp; omega)]
            rfl
        rw [h1, h2]
      · have h1 : chainSliceSU4 x y w (Fin.last (m + 1)).castSucc = w (Fin.last m) := by
          rw [chainSliceSU4_mid x y w (by simp) (by simp)]
          rfl
        have h2 : chainSliceSU4 x y w (Fin.last (m + 1)).succ = y :=
          chainSliceSU4_last x y w (by simp)
        rw [h1, h2]
    have hF_cont : Continuous F := by
      have h1 : Continuous (fun q : (SpaceRectSU4 a b c × (Fin m → SpaceRectSU4 a b c)) ×
          (GaugeRectSU4 a b c × (Fin (m + 1) → GaugeRectSU4 a b c)) =>
          slabActionSU4 m x q.1.1 q.1.2 q.2.2) := by
        unfold slabActionSU4
        refine continuous_finsetSum _ fun k _ => ?_
        exact continuous_stepActionSU4_of
          ((continuous_chainSliceSU4_pair x k.castSucc).comp continuous_fst)
          ((continuous_chainSliceSU4_pair x k.succ).comp continuous_fst)
          ((continuous_apply k).comp (continuous_snd.comp continuous_snd))
      have h2 : Continuous (fun q : (SpaceRectSU4 a b c × (Fin m → SpaceRectSU4 a b c)) ×
          (GaugeRectSU4 a b c × (Fin (m + 1) → GaugeRectSU4 a b c)) =>
          stepActionSU4 q.1.1 y q.2.1) :=
        continuous_stepActionSU4_of (continuous_fst.comp continuous_fst) continuous_const
          (continuous_fst.comp continuous_snd)
      exact (continuous_const.mul h1).rexp.mul (continuous_const.mul h2).rexp
    symm
    calc
      ∫ p, Real.exp (β * slabActionSU4 (m + 1) x y p.1 p.2) ∂slabHaarSU4 a b c (m + 1)
          = ∫ p, F (eAll p) ∂slabHaarSU4 a b c (m + 1) :=
              integral_congr_ae (Eventually.of_forall hF_eq)
      _ = ∫ q, F q ∂(((spaceHaarSU4 a b c).prod (Measure.pi fun _ : Fin m => spaceHaarSU4 a b c)).prod
            ((gaugeHaarSU4 a b c).prod (Measure.pi fun _ : Fin (m + 1) => gaugeHaarSU4 a b c))) :=
            hmpAll.integral_comp' F
      _ = ∫ z, ∫ w, ∫ g₁, ∫ g₂, F ((z, w), (g₁, g₂))
            ∂(Measure.pi fun _ : Fin (m + 1) => gaugeHaarSU4 a b c)
            ∂gaugeHaarSU4 a b c
            ∂(Measure.pi fun _ : Fin m => spaceHaarSU4 a b c)
            ∂spaceHaarSU4 a b c :=
            integral_prod_prod_su4 hF_cont
      _ = ∫ z, (∫ p, Real.exp (β * slabActionSU4 m x z p.1 p.2) ∂slabHaarSU4 a b c m) *
            (∫ g₁, Real.exp (β * stepActionSU4 z y g₁) ∂gaugeHaarSU4 a b c) ∂spaceHaarSU4 a b c := by
            refine integral_congr_ae (Eventually.of_forall fun z => ?_)
            have hstep1 : ∀ w, (∫ g₁, ∫ g₂, F ((z, w), (g₁, g₂))
                ∂(Measure.pi fun _ : Fin (m + 1) => gaugeHaarSU4 a b c) ∂gaugeHaarSU4 a b c) =
                (∫ g₂, Real.exp (β * slabActionSU4 m x z w g₂)
                  ∂(Measure.pi fun _ : Fin (m + 1) => gaugeHaarSU4 a b c)) *
                (∫ g₁, Real.exp (β * stepActionSU4 z y g₁) ∂gaugeHaarSU4 a b c) := by
              intro w
              have hinner : ∀ g₁, (∫ g₂, F ((z, w), (g₁, g₂))
                  ∂(Measure.pi fun _ : Fin (m + 1) => gaugeHaarSU4 a b c)) =
                  (∫ g₂, Real.exp (β * slabActionSU4 m x z w g₂)
                    ∂(Measure.pi fun _ : Fin (m + 1) => gaugeHaarSU4 a b c)) *
                  Real.exp (β * stepActionSU4 z y g₁) := fun g₁ => by
                dsimp only [F]
                exact integral_mul_const _ _
              simp_rw [hinner]
              exact integral_const_mul _ _
            simp_rw [hstep1]
            rw [integral_mul_const]
            congr 1
            unfold slabHaarSU4
            have hcz : Continuous (fun p : (Fin m → SpaceRectSU4 a b c) ×
                (Fin (m + 1) → GaugeRectSU4 a b c) =>
                Real.exp (β * slabActionSU4 m x z p.1 p.2)) :=
              (continuous_const.mul (continuous_slabActionSU4 m x z)).rexp
            exact (integral_prod2_su4 hcz).symm

/-- Bijection splitting `Link4 L T` into spatial slice links `(Fin T × EdgeRect L L L)` and
temporal links `(Fin T × VertexRect L L L)`. -/
private def link4SplitEquiv (L T : ℕ) :
    Link4 L T ≃ (Fin T × EdgeRect L L L) ⊕ (Fin T × VertexRect L L L) where
  toFun l :=
    match l.2 with
    | 0 => Sum.inl (l.1.2.2.2, ((l.1.1, l.1.2.1, l.1.2.2.1), 0))
    | 1 => Sum.inl (l.1.2.2.2, ((l.1.1, l.1.2.1, l.1.2.2.1), 1))
    | 2 => Sum.inl (l.1.2.2.2, ((l.1.1, l.1.2.1, l.1.2.2.1), 2))
    | 3 => Sum.inr (l.1.2.2.2, (l.1.1, l.1.2.1, l.1.2.2.1))
  invFun
    | Sum.inl (τ, ((x0, x1, x2), 0)) => ((x0, x1, x2, τ), 0)
    | Sum.inl (τ, ((x0, x1, x2), 1)) => ((x0, x1, x2, τ), 1)
    | Sum.inl (τ, ((x0, x1, x2), 2)) => ((x0, x1, x2, τ), 2)
    | Sum.inr (τ, (x0, x1, x2)) => ((x0, x1, x2, τ), 3)
  left_inv l := by
    rcases l with ⟨⟨x0, x1, x2, τ⟩, μ⟩
    fin_cases μ <;> rfl
  right_inv s := by
    rcases s with ⟨τ, ⟨⟨x0, x1, x2⟩, μ⟩⟩ | ⟨τ, ⟨x0, x1, x2⟩⟩
    · fin_cases μ <;> rfl
    · rfl

/-- **Exact `T`-Step Periodic Trace Identity for Genuine 4D `SU(4)` Wilson Theory**:
for ALL `L, T ≥ 1` and ALL `β : ℝ`,
`wilsonPartition4SU4 L T β = ∫ x, su4WilsonKernelPow L L L β (T - 1) x x ∂spaceHaarSU4 L L L`. -/
theorem wilsonPartition4SU4_eq_kernel_trace (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ) :
    wilsonPartition4SU4 L T β =
      ∫ x, su4WilsonKernelPow L L L β (T - 1) x x ∂spaceHaarSU4 L L L := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne T)
  subst hm
  change wilsonPartition4SU4 L (m + 1) β =
    ∫ x, su4WilsonKernelPow L L L β m x x ∂spaceHaarSU4 L L L
  simp_rw [su4WilsonKernelPow_eq_slabIntegral L L L β m]
  let eZ : (Fin (m + 1) → SpaceRectSU4 L L L) ≃ᵐ
      SpaceRectSU4 L L L × (Fin m → SpaceRectSU4 L L L) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => SpaceRectSU4 L L L) 0
  have hmpZ : MeasurePreserving eZ (Measure.pi fun _ : Fin (m + 1) => spaceHaarSU4 L L L)
      ((spaceHaarSU4 L L L).prod (Measure.pi fun _ : Fin m => spaceHaarSU4 L L L)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => spaceHaarSU4 L L L) 0
  let eSplit : Config4SU4 L (m + 1) ≃ᵐ
      (Fin (m + 1) → SpaceRectSU4 L L L) × (Fin (m + 1) → GaugeRectSU4 L L L) :=
    ((MeasurableEquiv.piCongrLeft (fun _ => SU4) (link4SplitEquiv L (m + 1))).trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ => SU4))).trans
      ((MeasurableEquiv.curry (Fin (m + 1)) (EdgeRect L L L) SU4).prodCongr
        (MeasurableEquiv.curry (Fin (m + 1)) (VertexRect L L L) SU4))
  have hmpSplit : MeasurePreserving eSplit (configHaar4SU4 L (m + 1))
      ((Measure.pi fun _ : Fin (m + 1) => spaceHaarSU4 L L L).prod
        (Measure.pi fun _ : Fin (m + 1) => gaugeHaarSU4 L L L)) :=
    (measurePreserving_piHaarSU4_curry.prod measurePreserving_piHaarSU4_curry).comp
      (measurePreserving_piHaarSU4_sum.comp (measurePreserving_piHaarSU4_equiv _))
  let A : (Fin (m + 1) → SpaceRectSU4 L L L) × (Fin (m + 1) → GaugeRectSU4 L L L) → ℝ :=
    fun p => ∑ τ : Fin (m + 1), stepActionSU4 (p.1 τ) (p.1 (finSuccMod τ)) (p.2 τ)
  have hA_eq_slab : ∀ (z : Fin (m + 1) → SpaceRectSU4 L L L)
      (g : Fin (m + 1) → GaugeRectSU4 L L L),
      A (z, g) = slabActionSU4 m (eZ z).1 (eZ z).1 (eZ z).2 g := by
    intro z g
    dsimp only [A, slabActionSU4]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have heZ_val : (eZ z).1 = z 0 ∧ ∀ i : Fin m, (eZ z).2 i = z i.succ := ⟨rfl, fun _ => rfl⟩
    have h1 : z τ = chainSliceSU4 (eZ z).1 (eZ z).1 (eZ z).2 τ.castSucc := by
      have hτ := τ.isLt
      by_cases h0 : τ.val = 0
      · rw [chainSliceSU4_zero _ _ _ (by simp [h0]), heZ_val.1]
        congr 1; ext; exact h0
      · rw [chainSliceSU4_mid _ _ _ (by simp [h0]) (by simp; omega), heZ_val.2]
        congr 1; ext; simp; omega
    have h2 : z (finSuccMod τ) = chainSliceSU4 (eZ z).1 (eZ z).1 (eZ z).2 τ.succ := by
      have hτ := τ.isLt
      by_cases hlast : τ.val + 1 = m + 1
      · rw [chainSliceSU4_last _ _ _ (by simp [hlast]), heZ_val.1]
        congr 1; ext; simp [finSuccMod, hlast]
      · rw [chainSliceSU4_mid _ _ _ (by simp) (by simp; omega), heZ_val.2]
        congr 1; ext
        have hlt : τ.val + 1 < m + 1 := by omega
        simp [finSuccMod, Nat.mod_eq_of_lt hlt]
    rw [h1, h2]
  have hA_eq_4 : ∀ U : Config4SU4 L (m + 1), wilsonAction4SU4 1 U = A (eSplit U) := by
    intro U
    unfold wilsonAction4SU4
    rw [one_mul]
    set z := (eSplit U).1
    set g := (eSplit U).2
    have hz : ∀ τ v μ, z τ (v, μ) = U ((v.1, v.2.1, v.2.2, τ), μ.castSucc) := by
      intro τ ⟨v0, v1, v2⟩ μ
      fin_cases μ <;> rfl
    have hg : ∀ τ v, g τ v = U ((v.1, v.2.1, v.2.2, τ), 3) := by
      intro τ ⟨v0, v1, v2⟩; rfl
    have hsp_shift : ∑ τ : Fin (m + 1), spActionSU4 (z (finSuccMod τ)) =
        ∑ τ : Fin (m + 1), spActionSU4 (z τ) := by
      let σ : Fin (m + 1) ≃ Fin (m + 1) :=
        ⟨finSuccMod, finPredMod, finPredMod_finSuccMod, finSuccMod_finPredMod⟩
      exact σ.sum_comp (fun τ => spActionSU4 (z τ))
    have hA_expand : A (eSplit U) =
        ∑ τ : Fin (m + 1), (spActionSU4 (z τ) + tempActionSU4 (z τ) (z (finSuccMod τ)) (g τ)) := by
      dsimp only [A, stepActionSU4]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsp_shift]
      ring
    rw [hA_expand]
    have hplaq_split : ∀ x : Site4 L (m + 1),
        (∑ p ∈ plaqPairs4, SU4.normTrace (plaquetteHol4SU4 U x p.1 p.2)) =
        (∑ p ∈ spPlaqPairs, SU4.normTrace (plaquetteHol4SU4 U x p.1.castSucc p.2.castSucc)) +
        (∑ μ : Fin 3, SU4.normTrace (plaquetteHol4SU4 U x μ.castSucc 3)) := by
      intro x
      have hcard6 : plaqPairs4 = {(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3)} := by decide
      have hcard3 : spPlaqPairs = {(0, 1), (0, 2), (1, 2)} := by decide
      have hc0 : (0 : Fin 3).castSucc = (0 : Fin 4) := rfl
      have hc1 : (1 : Fin 3).castSucc = (1 : Fin 4) := rfl
      have hc2 : (2 : Fin 3).castSucc = (2 : Fin 4) := rfl
      rw [hcard6, hcard3,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton, Fin.sum_univ_three, hc0, hc1, hc2]
      ring
    simp_rw [hplaq_split]
    let eSite : Site4 L (m + 1) ≃ Fin (m + 1) × VertexRect L L L :=
      ⟨fun x => (x.2.2.2, (x.1, x.2.1, x.2.2.1)),
       fun p => (p.2.1, p.2.2.1, p.2.2.2, p.1),
       fun ⟨_, _, _, _⟩ => rfl, fun ⟨_, ⟨_, _, _⟩⟩ => rfl⟩
    rw [← eSite.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · unfold spActionSU4
      refine Finset.sum_congr rfl fun ⟨v0, v1, v2⟩ _ => Finset.sum_congr rfl fun ⟨μ, ν⟩ _ => ?_
      congr 1
      unfold plaquetteHol4SU4 spPlaqHolSU4
      fin_cases μ <;> fin_cases ν <;> simp [eSite, stepSite4, stepVertexRect, hz]
    · unfold tempActionSU4
      refine Finset.sum_congr rfl fun ⟨v0, v1, v2⟩ _ => Finset.sum_congr rfl fun μ _ => ?_
      congr 1
      unfold plaquetteHol4SU4
      fin_cases μ <;> simp [eSite, stepSite4, stepVertexRect, hz, hg]
  have hwt : ∀ U : Config4SU4 L (m + 1),
      wilsonWeight4SU4 β U = Real.exp (β * A (eSplit U)) := fun U => by
    unfold wilsonWeight4SU4
    have hact : wilsonAction4SU4 β U = β * wilsonAction4SU4 1 U := by
      unfold wilsonAction4SU4; rw [one_mul]
    rw [hact, hA_eq_4]
  have hlhs : wilsonPartition4SU4 L (m + 1) β =
      ∫ p, Real.exp (β * A p) ∂((Measure.pi fun _ : Fin (m + 1) => spaceHaarSU4 L L L).prod
        (Measure.pi fun _ : Fin (m + 1) => gaugeHaarSU4 L L L)) := by
    unfold wilsonPartition4SU4
    simp_rw [hwt]
    exact hmpSplit.integral_comp' (fun p => Real.exp (β * A p))
  rw [hlhs]
  have hRHS_eq :
      (∫ x, ∫ p, Real.exp (β * slabActionSU4 m x x p.1 p.2) ∂slabHaarSU4 L L L m
          ∂spaceHaarSU4 L L L) =
      ∫ q, Real.exp (β * slabActionSU4 m q.1.1 q.1.1 q.1.2 q.2)
        ∂(((spaceHaarSU4 L L L).prod (Measure.pi fun _ : Fin m => spaceHaarSU4 L L L)).prod
          (Measure.pi fun _ : Fin (m + 1) => gaugeHaarSU4 L L L)) := by
    have hcontS : Continuous (fun q : (SpaceRectSU4 L L L × (Fin m → SpaceRectSU4 L L L)) ×
        (Fin (m + 1) → GaugeRectSU4 L L L) =>
        Real.exp (β * slabActionSU4 m q.1.1 q.1.1 q.1.2 q.2)) := by
      refine (continuous_const.mul ?_).rexp
      unfold slabActionSU4
      refine continuous_finsetSum _ fun k _ => ?_
      exact continuous_stepActionSU4_of
        ((continuous_chainSliceSU4_diag k.castSucc).comp continuous_fst)
        ((continuous_chainSliceSU4_diag k.succ).comp continuous_fst)
        ((continuous_apply k).comp continuous_snd)
    rw [integral_prod3_su4 hcontS]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    unfold slabHaarSU4
    have hcx : Continuous (fun p : (Fin m → SpaceRectSU4 L L L) × (Fin (m + 1) → GaugeRectSU4 L L L) =>
        Real.exp (β * slabActionSU4 m x x p.1 p.2)) :=
      (continuous_const.mul (continuous_slabActionSU4 m x x)).rexp
    exact integral_prod2_su4 hcx
  rw [hRHS_eq]
  have hmpFinal : MeasurePreserving (eZ.prodCongr (MeasurableEquiv.refl _))
      ((Measure.pi fun _ : Fin (m + 1) => spaceHaarSU4 L L L).prod
        (Measure.pi fun _ : Fin (m + 1) => gaugeHaarSU4 L L L))
      (((spaceHaarSU4 L L L).prod (Measure.pi fun _ : Fin m => spaceHaarSU4 L L L)).prod
        (Measure.pi fun _ : Fin (m + 1) => gaugeHaarSU4 L L L)) :=
    hmpZ.prod (MeasurePreserving.id _)
  rw [← hmpFinal.integral_comp' (fun q => Real.exp (β * slabActionSU4 m q.1.1 q.1.1 q.1.2 q.2))]
  refine integral_congr_ae (Eventually.of_forall fun ⟨z, g⟩ => ?_)
  change Real.exp (β * A (z, g)) = Real.exp (β * slabActionSU4 m (eZ z).1 (eZ z).1 (eZ z).2 g)
  rw [hA_eq_slab]

/-- Commuting unitary bound `|⟨U u, T^k u⟩| ≤ ⟨u, T^k u⟩` for ALL `k : ℕ`, any self-adjoint PSD `T`,
and any linear isometry `U` commuting with `T`. -/
lemma abs_inner_isometry_pow_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (hT_symm : ∀ x y, inner ℝ (T x) y = inner ℝ x (T y))
    (hT_nn : ∀ x, 0 ≤ inner ℝ x (T x))
    (U : H →ₗᵢ[ℝ] H) (hcomm : ∀ x, U (T x) = T (U x)) (k : ℕ) (u : H) :
    |inner ℝ (U u) ((T ^ k) u)| ≤ inner ℝ u ((T ^ k) u) := by
  have hcomm_pow : ∀ (m : ℕ) (x : H), U ((T ^ m) x) = (T ^ m) (U x) := by
    intro m
    induction m with
    | zero => intro x; simp [pow_zero]
    | succ m ih =>
      intro x
      conv_lhs => rw [pow_succ', clm_mul_apply]
      rw [hcomm, ih]
      conv_rhs => rw [pow_succ', clm_mul_apply]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hlhs : inner ℝ (U u) ((T ^ (m + m)) u) = inner ℝ (U ((T ^ m) u)) ((T ^ m) u) := by
      rw [pow_add, clm_mul_apply, ← clm_pow_symm T hT_symm m, hcomm_pow]
    have hrhs : inner ℝ u ((T ^ (m + m)) u) = ‖(T ^ m) u‖ ^ 2 := by
      rw [pow_add, clm_mul_apply, ← clm_pow_symm T hT_symm m,
        real_inner_self_eq_norm_sq]
    rw [hlhs, hrhs]
    calc |inner ℝ (U ((T ^ m) u)) ((T ^ m) u)|
        ≤ ‖U ((T ^ m) u)‖ * ‖(T ^ m) u‖ := abs_real_inner_le_norm _ _
      _ = ‖(T ^ m) u‖ ^ 2 := by rw [U.norm_map, sq]
  · set v := (T ^ m) u
    have hlhs : inner ℝ (U u) ((T ^ (2 * m + 1)) u) = inner ℝ (U v) (T v) := by
      have heq : 2 * m + 1 = m + (1 + m) := by omega
      rw [heq, pow_add, pow_add, pow_one, clm_mul_apply,
        clm_mul_apply, ← clm_pow_symm T hT_symm m, hcomm_pow]
    have hrhs : inner ℝ u ((T ^ (2 * m + 1)) u) = inner ℝ v (T v) := by
      have heq : 2 * m + 1 = m + (1 + m) := by omega
      rw [heq, pow_add, pow_add, pow_one, clm_mul_apply,
        clm_mul_apply, ← clm_pow_symm T hT_symm m]
    rw [hlhs, hrhs]
    have hcs := inner_psd_cauchy_schwarz T hT_symm hT_nn (U v) v
    have hUv : inner ℝ (U v) (T (U v)) = inner ℝ v (T v) := by
      rw [← hcomm, U.inner_map_map]
    rw [hUv, ← sq] at hcs
    have hnn := hT_nn v
    nlinarith [sq_abs (inner ℝ (U v) (T v)), sq_nonneg (|inner ℝ (U v) (T v)| - inner ℝ v (T v))]

private lemma kernelCLM_pow_apply_toLpCont (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c]
    (β : ℝ) :
    ∀ (m : ℕ) (f : SpaceRectSU4 a b c → ℝ) (hf : Continuous f),
      ((su4TransferCLM a b c β) ^ (m + 1)) (toLpCont f hf) =
        toLpCont (fun x => ∫ y, su4WilsonKernelPow a b c β m x y * f y ∂spaceHaarSU4 a b c)
          (cp_su4 ((continuous_su4WilsonKernelPow a b c β m).mul (hf.comp continuous_snd))) := by
  intro m
  induction m with
  | zero =>
    intro f hf
    rw [pow_one, su4TransferCLM, kernelCLM_apply]
    refine toLpCont_congr _ _ fun x => ?_
    exact kernelApply_toLpCont _ _ f hf x
  | succ m ih =>
    intro f hf
    rw [pow_succ, clm_mul_apply]
    have hTf_cont : Continuous (fun z => ∫ y, su4WilsonKernel a b c β z y * f y ∂spaceHaarSU4 a b c) :=
      cp_su4 ((continuous_su4WilsonKernel a b c β).mul (hf.comp continuous_snd))
    have hTf : su4TransferCLM a b c β (toLpCont f hf) =
        toLpCont (fun z => ∫ y, su4WilsonKernel a b c β z y * f y ∂spaceHaarSU4 a b c) hTf_cont := by
      rw [su4TransferCLM, kernelCLM_apply]
      exact toLpCont_congr _ _ fun z => kernelApply_toLpCont _ _ f hf z
    rw [hTf, ih _ hTf_cont]
    refine toLpCont_congr _ _ fun x => ?_
    have hprod_cont : Continuous (fun p : SpaceRectSU4 a b c × SpaceRectSU4 a b c =>
        su4WilsonKernelPow a b c β m x p.1 * su4WilsonKernel a b c β p.1 p.2 * f p.2) :=
      (((continuous_su4WilsonKernelPow a b c β m).comp (continuous_const.prodMk continuous_fst)).mul
        (continuous_su4WilsonKernel a b c β)).mul (hf.comp continuous_snd)
    have hl : (∫ z, su4WilsonKernelPow a b c β m x z *
          (∫ y, su4WilsonKernel a b c β z y * f y ∂spaceHaarSU4 a b c) ∂spaceHaarSU4 a b c) =
        ∫ z, ∫ y, su4WilsonKernelPow a b c β m x z * su4WilsonKernel a b c β z y * f y
          ∂spaceHaarSU4 a b c ∂spaceHaarSU4 a b c := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => by ring)
    have hr : (∫ y, su4WilsonKernelPow a b c β (m + 1) x y * f y ∂spaceHaarSU4 a b c) =
        ∫ y, ∫ z, su4WilsonKernelPow a b c β m x z * su4WilsonKernel a b c β z y * f y
          ∂spaceHaarSU4 a b c ∂spaceHaarSU4 a b c := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      change (∫ z, su4WilsonKernelPow a b c β m x z * su4WilsonKernel a b c β z y
        ∂spaceHaarSU4 a b c) * f y = _
      rw [← integral_mul_const]
    rw [hl, hr]
    exact integral_integral_swap (ci_su4 hprod_cont)

private lemma continuous_diag_comp {X : Type*} [TopologicalSpace X] {K : X → X → ℝ}
    (hK : Continuous (fun p : X × X => K p.1 p.2)) {f : X → X} (hf : Continuous f) :
    Continuous (fun x => K x (f x)) :=
  hK.comp (continuous_id.prodMk hf)

private lemma continuous_conv_diag {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {K₁ K₂ : X → X → ℝ}
    (hK₁ : Continuous (fun p : X × X => K₁ p.1 p.2))
    (hK₂ : Continuous (fun p : X × X => K₂ p.1 p.2))
    {f : X → X} (hf : Continuous f) :
    Continuous (fun x => ∫ z, K₁ x z * K₂ z (f x) ∂μ) :=
  cp_su4 (f := fun x z => K₁ x z * K₂ z (f x))
    (hK₁.mul (hK₂.comp (continuous_snd.prodMk (hf.comp continuous_fst))))

private lemma continuous_slice_prod_left {X : Type*} [TopologicalSpace X] {K₁ K₂ : X → X → ℝ}
    (hK₁ : Continuous (fun p : X × X => K₁ p.1 p.2))
    (hK₂ : Continuous (fun p : X × X => K₂ p.1 p.2)) (x y : X) :
    Continuous (fun z => K₁ x z * K₂ z y) :=
  (hK₁.comp (continuous_const.prodMk continuous_id)).mul
    (hK₂.comp (continuous_id.prodMk continuous_const))

private lemma su4_center_twist_trace_le_zero (L : ℕ) [NeZero L]
    {β : ℝ} (hβ : 0 ≤ β) (α : Fin 3 → Fin 4) :
    |∫ x, su4WilsonKernel L L L β x (su4CenterTwist α x) ∂spaceHaarSU4 L L L| ≤
      ∫ x, su4WilsonKernel L L L β x x ∂spaceHaarSU4 L L L := by
  set T_op := su4TransferCLM L L L β
  set U_op := su4CenterUnitary L L L α
  have hT_symm := su4TransferCLM_symm L L L β
  have hT_nn := su4TransferCLM_nonneg L L L hβ
  have hcomm := su4TransferCLM_comm_centerUnitary L L L β α
  have happrox_bd : ∀ M : ℕ,
      |∫ x, su4WilsonKernelApprox L L L β M x (su4CenterTwist α x) ∂spaceHaarSU4 L L L| ≤
        ∫ x, su4WilsonKernelApprox L L L β M x x ∂spaceHaarSU4 L L L := by
    intro M
    have hint_term : ∀ (f : SpaceRectSU4 L L L → SpaceRectSU4 L L L), Continuous f →
        (∫ x, su4WilsonKernelApprox L L L β M x (f x) ∂spaceHaarSU4 L L L) =
        ∑ k ∈ Finset.range M, (β ^ k / (k.factorial : ℝ)) *
          ∑ s : Fin k → CoordIdxSU4 L L L,
            ∫ x, gaugeAvgMonomSU4 L L L β k s x * gaugeAvgMonomSU4 L L L β k s (f x)
              ∂spaceHaarSU4 L L L := by
      intro f hf
      unfold su4WilsonKernelApprox
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_const_mul, integral_finsetSum]
        · intro s _; exact ci_su4 ((continuous_gaugeAvgMonomSU4 L L L β k s).mul
            ((continuous_gaugeAvgMonomSU4 L L L β k s).comp hf))
      · intro k _
        exact (integrable_finsetSum _ fun s _ =>
          ci_su4 ((continuous_gaugeAvgMonomSU4 L L L β k s).mul
            ((continuous_gaugeAvgMonomSU4 L L L β k s).comp hf))).const_mul _
    rw [hint_term (su4CenterTwist α) (continuous_su4CenterTwist α),
      hint_term (fun x => x) continuous_id]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ β ^ k / (k.factorial : ℝ))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    set φ := toLpCont (μ := spaceHaarSU4 L L L) (gaugeAvgMonomSU4 L L L β k s)
      (continuous_gaugeAvgMonomSU4 L L L β k s)
    have h1 : (∫ x, gaugeAvgMonomSU4 L L L β k s x *
          gaugeAvgMonomSU4 L L L β k s (su4CenterTwist α x) ∂spaceHaarSU4 L L L) =
        inner ℝ (U_op φ) ((T_op ^ 0) φ) := by
      rw [pow_zero, clm_one_apply, real_inner_comm]
      change _ = inner ℝ φ (su4CenterUnitary L L L α φ)
      rw [su4CenterUnitary, compMeasurePreserving_toLpCont (continuous_su4CenterTwist α),
        inner_toLpCont_toLpCont]
    have h2 : (∫ x, gaugeAvgMonomSU4 L L L β k s x *
          gaugeAvgMonomSU4 L L L β k s x ∂spaceHaarSU4 L L L) =
        inner ℝ φ ((T_op ^ 0) φ) := by
      rw [pow_zero, clm_one_apply, inner_toLpCont_toLpCont]
    rw [h1, h2]
    exact abs_inner_isometry_pow_le T_op hT_symm hT_nn U_op hcomm 0 φ
  have hlim_of : ∀ (f : SpaceRectSU4 L L L → SpaceRectSU4 L L L), Continuous f →
      Tendsto (fun M => ∫ x, su4WilsonKernelApprox L L L β M x (f x) ∂spaceHaarSU4 L L L) atTop
        (nhds (∫ x, su4WilsonKernel L L L β x (f x) ∂spaceHaarSU4 L L L)) := by
    intro f hf
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (su4WilsonKernelApprox_tendsto_uniform L L L β)) ε hε
    refine ⟨N, fun M hM => ?_⟩
    set S_M := sSup {r : ℝ | ∃ x y : SpaceRectSU4 L L L,
        r = |su4WilsonKernel L L L β x y - su4WilsonKernelApprox L L L β M x y|}
    have hS_nn : 0 ≤ S_M := Real.sSup_nonneg (by rintro r ⟨x, y, rfl⟩; exact abs_nonneg _)
    have hbdd : BddAbove {r : ℝ | ∃ x y : SpaceRectSU4 L L L,
        r = |su4WilsonKernel L L L β x y - su4WilsonKernelApprox L L L β M x y|} :=
      bddAbove_range_of_cont
        (((continuous_su4WilsonKernel L L L β).sub
          (continuous_su4WilsonKernelApprox L L L β M)).abs)
    have hN' := hN M hM
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hS_nn] at hN'
    rw [Real.dist_eq]
    have hc1 : Continuous (fun x => su4WilsonKernelApprox L L L β M x (f x)) :=
      continuous_diag_comp (continuous_su4WilsonKernelApprox L L L β M) hf
    have hc2 : Continuous (fun x => su4WilsonKernel L L L β x (f x)) :=
      continuous_diag_comp (continuous_su4WilsonKernel L L L β) hf
    rw [← integral_sub (ci_su4 hc1) (ci_su4 hc2)]
    calc
      |∫ x, (su4WilsonKernelApprox L L L β M x (f x) - su4WilsonKernel L L L β x (f x))
          ∂spaceHaarSU4 L L L|
          ≤ ∫ x, |su4WilsonKernelApprox L L L β M x (f x) - su4WilsonKernel L L L β x (f x)|
              ∂spaceHaarSU4 L L L := abs_integral_le_integral_abs
      _ ≤ ∫ _x, S_M ∂spaceHaarSU4 L L L :=
            integral_mono (ci_su4 (hc1.sub hc2).abs) (integrable_const _) fun x => by
              rw [abs_sub_comm]; exact le_csSup hbdd ⟨x, f x, rfl⟩
      _ = S_M := by simp
      _ < ε := hN'
  exact le_of_tendsto_of_tendsto
    (hlim_of (su4CenterTwist α) (continuous_su4CenterTwist α)).abs
    (hlim_of (fun x => x) continuous_id)
    (Eventually.of_forall happrox_bd)

private lemma su4_center_twist_trace_le_succ (L r : ℕ) [NeZero L]
    {β : ℝ} (hβ : 0 ≤ β) (α : Fin 3 → Fin 4) :
    |∫ x, su4WilsonKernelPow L L L β (r + 1) x (su4CenterTwist α x) ∂spaceHaarSU4 L L L| ≤
      ∫ x, su4WilsonKernelPow L L L β (r + 1) x x ∂spaceHaarSU4 L L L := by
  set T_op := su4TransferCLM L L L β
  set U_op := su4CenterUnitary L L L α
  have hT_symm := su4TransferCLM_symm L L L β
  have hT_nn := su4TransferCLM_nonneg L L L hβ
  have hcomm := su4TransferCLM_comm_centerUnitary L L L β α
  let approx (M : ℕ) (f : SpaceRectSU4 L L L → SpaceRectSU4 L L L) : ℝ :=
    ∫ x, ∫ z, su4WilsonKernelPow L L L β r x z *
      su4WilsonKernelApprox L L L β M z (f x) ∂spaceHaarSU4 L L L ∂spaceHaarSU4 L L L
  have hterm_eq : ∀ (M : ℕ) (f : SpaceRectSU4 L L L → SpaceRectSU4 L L L), Continuous f →
      approx M f =
      ∑ k ∈ Finset.range M, (β ^ k / (k.factorial : ℝ)) *
        ∑ s : Fin k → CoordIdxSU4 L L L,
          ∫ x, (∫ z, su4WilsonKernelPow L L L β r x z *
              gaugeAvgMonomSU4 L L L β k s z ∂spaceHaarSU4 L L L) *
            gaugeAvgMonomSU4 L L L β k s (f x) ∂spaceHaarSU4 L L L := by
    intro M f hf
    dsimp only [approx]
    have hinner : ∀ x : SpaceRectSU4 L L L,
        (∫ z, su4WilsonKernelPow L L L β r x z *
            su4WilsonKernelApprox L L L β M z (f x) ∂spaceHaarSU4 L L L) =
        ∑ k ∈ Finset.range M, (β ^ k / (k.factorial : ℝ)) *
          ∑ s : Fin k → CoordIdxSU4 L L L,
            (∫ z, su4WilsonKernelPow L L L β r x z *
                gaugeAvgMonomSU4 L L L β k s z ∂spaceHaarSU4 L L L) *
              gaugeAvgMonomSU4 L L L β k s (f x) := by
      intro x
      have hre : (fun z => su4WilsonKernelPow L L L β r x z *
            su4WilsonKernelApprox L L L β M z (f x)) =
          fun z => ∑ k ∈ Finset.range M, (β ^ k / (k.factorial : ℝ)) *
            ∑ s : Fin k → CoordIdxSU4 L L L,
              (su4WilsonKernelPow L L L β r x z * gaugeAvgMonomSU4 L L L β k s z) *
                gaugeAvgMonomSU4 L L L β k s (f x) := by
        funext z
        unfold su4WilsonKernelApprox
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← mul_assoc, mul_comm (su4WilsonKernelPow L L L β r x z), mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [hre, integral_finsetSum]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_const_mul, integral_finsetSum]
        · congr 1; refine Finset.sum_congr rfl fun s _ => integral_mul_const _ _
        · intro s _
          exact ci_su4 ((((continuous_su4WilsonKernelPow L L L β r).comp
            (continuous_const.prodMk continuous_id)).mul
            (continuous_gaugeAvgMonomSU4 L L L β k s)).mul continuous_const)
      · intro k _
        exact (integrable_finsetSum _ fun s _ =>
          ci_su4 ((((continuous_su4WilsonKernelPow L L L β r).comp
            (continuous_const.prodMk continuous_id)).mul
            (continuous_gaugeAvgMonomSU4 L L L β k s)).mul continuous_const)).const_mul _
    simp_rw [hinner]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul, integral_finsetSum]
      · intro s _
        exact ci_su4 ((cp_su4 ((continuous_su4WilsonKernelPow L L L β r).mul
          ((continuous_gaugeAvgMonomSU4 L L L β k s).comp continuous_snd))).mul
          ((continuous_gaugeAvgMonomSU4 L L L β k s).comp hf))
    · intro k _
      exact (integrable_finsetSum _ fun s _ =>
        ci_su4 ((cp_su4 ((continuous_su4WilsonKernelPow L L L β r).mul
          ((continuous_gaugeAvgMonomSU4 L L L β k s).comp continuous_snd))).mul
          ((continuous_gaugeAvgMonomSU4 L L L β k s).comp hf))).const_mul _
  have happrox_bd : ∀ M : ℕ, |approx M (su4CenterTwist α)| ≤ approx M (fun x => x) := by
    intro M
    rw [hterm_eq M (su4CenterTwist α) (continuous_su4CenterTwist α),
      hterm_eq M (fun x => x) continuous_id]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ β ^ k / (k.factorial : ℝ))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    set φ := toLpCont (μ := spaceHaarSU4 L L L) (gaugeAvgMonomSU4 L L L β k s)
      (continuous_gaugeAvgMonomSU4 L L L β k s)
    have hpow := kernelCLM_pow_apply_toLpCont L L L β r (gaugeAvgMonomSU4 L L L β k s)
      (continuous_gaugeAvgMonomSU4 L L L β k s)
    have h1 : (∫ x, (∫ z, su4WilsonKernelPow L L L β r x z *
          gaugeAvgMonomSU4 L L L β k s z ∂spaceHaarSU4 L L L) *
        gaugeAvgMonomSU4 L L L β k s (su4CenterTwist α x) ∂spaceHaarSU4 L L L) =
        inner ℝ (U_op φ) ((T_op ^ (r + 1)) φ) := by
      rw [real_inner_comm]
      change _ = inner ℝ ((T_op ^ (r + 1)) φ) (su4CenterUnitary L L L α φ)
      rw [hpow, su4CenterUnitary, compMeasurePreserving_toLpCont (continuous_su4CenterTwist α),
        inner_toLpCont_toLpCont]
    have h2 : (∫ x, (∫ z, su4WilsonKernelPow L L L β r x z *
          gaugeAvgMonomSU4 L L L β k s z ∂spaceHaarSU4 L L L) *
        gaugeAvgMonomSU4 L L L β k s x ∂spaceHaarSU4 L L L) =
        inner ℝ φ ((T_op ^ (r + 1)) φ) := by
      rw [real_inner_comm, hpow, inner_toLpCont_toLpCont]
    rw [h1, h2]
    exact abs_inner_isometry_pow_le T_op hT_symm hT_nn U_op hcomm (r + 1) φ
  have hlim_of : ∀ (f : SpaceRectSU4 L L L → SpaceRectSU4 L L L), Continuous f →
      Tendsto (fun M => approx M f) atTop
        (nhds (∫ x, su4WilsonKernelPow L L L β (r + 1) x (f x) ∂spaceHaarSU4 L L L)) := by
    intro f hf
    obtain ⟨B, hB0, hB⟩ := exists_abs_bound_prod (continuous_su4WilsonKernelPow L L L β r)
    have herr := (su4WilsonKernelApprox_tendsto_uniform L L L β).const_mul (B + 1)
    rw [mul_zero] at herr
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp herr) ε hε
    refine ⟨N, fun M hM => ?_⟩
    set S_M := sSup {s : ℝ | ∃ x y : SpaceRectSU4 L L L,
        s = |su4WilsonKernel L L L β x y - su4WilsonKernelApprox L L L β M x y|}
    have hS_nn : 0 ≤ S_M := Real.sSup_nonneg (by rintro s ⟨x, y, rfl⟩; exact abs_nonneg _)
    have hbdd : BddAbove {s : ℝ | ∃ x y : SpaceRectSU4 L L L,
        s = |su4WilsonKernel L L L β x y - su4WilsonKernelApprox L L L β M x y|} :=
      bddAbove_range_of_cont
        (((continuous_su4WilsonKernel L L L β).sub
          (continuous_su4WilsonKernelApprox L L L β M)).abs)
    have hN' := hN M hM
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by linarith) hS_nn)] at hN'
    rw [Real.dist_eq]
    dsimp only [approx, su4WilsonKernelPow]
    have hc1 : Continuous (fun x => ∫ z, su4WilsonKernelPow L L L β r x z *
        su4WilsonKernelApprox L L L β M z (f x) ∂spaceHaarSU4 L L L) :=
      continuous_conv_diag (continuous_su4WilsonKernelPow L L L β r)
        (continuous_su4WilsonKernelApprox L L L β M) hf
    have hc2 : Continuous (fun x => ∫ z, su4WilsonKernelPow L L L β r x z *
        su4WilsonKernel L L L β z (f x) ∂spaceHaarSU4 L L L) :=
      continuous_conv_diag (continuous_su4WilsonKernelPow L L L β r)
        (continuous_su4WilsonKernel L L L β) hf
    rw [← integral_sub (ci_su4 hc1) (ci_su4 hc2)]
    calc
      |∫ x, ((∫ z, su4WilsonKernelPow L L L β r x z *
            su4WilsonKernelApprox L L L β M z (f x) ∂spaceHaarSU4 L L L) -
          (∫ z, su4WilsonKernelPow L L L β r x z *
            su4WilsonKernel L L L β z (f x) ∂spaceHaarSU4 L L L)) ∂spaceHaarSU4 L L L|
          ≤ ∫ x, |(∫ z, su4WilsonKernelPow L L L β r x z *
            su4WilsonKernelApprox L L L β M z (f x) ∂spaceHaarSU4 L L L) -
          (∫ z, su4WilsonKernelPow L L L β r x z *
            su4WilsonKernel L L L β z (f x) ∂spaceHaarSU4 L L L)| ∂spaceHaarSU4 L L L :=
            abs_integral_le_integral_abs
      _ ≤ ∫ _x, (B + 1) * S_M ∂spaceHaarSU4 L L L := by
            refine integral_mono (ci_su4 (hc1.sub hc2).abs) (integrable_const _) fun x => ?_
            have hcx1 : Continuous (fun z => su4WilsonKernelPow L L L β r x z *
                su4WilsonKernelApprox L L L β M z (f x)) :=
              continuous_slice_prod_left (continuous_su4WilsonKernelPow L L L β r)
                (continuous_su4WilsonKernelApprox L L L β M) x (f x)
            have hcx2 : Continuous (fun z => su4WilsonKernelPow L L L β r x z *
                su4WilsonKernel L L L β z (f x)) :=
              continuous_slice_prod_left (continuous_su4WilsonKernelPow L L L β r)
                (continuous_su4WilsonKernel L L L β) x (f x)
            rw [← integral_sub (ci_su4 hcx1) (ci_su4 hcx2)]
            refine abs_integral_le_integral_abs.trans ?_
            refine (integral_mono (ci_su4 (hcx1.sub hcx2).abs) (integrable_const ((B + 1) * S_M))
              fun z => ?_).trans (by simp)
            dsimp only [Pi.sub_apply]
            rw [← mul_sub, abs_mul, abs_sub_comm]
            have h1 := hB x z
            have h2 : |su4WilsonKernel L L L β z (f x) - su4WilsonKernelApprox L L L β M z (f x)| ≤ S_M :=
              le_csSup hbdd ⟨z, f x, rfl⟩
            have h3 : |su4WilsonKernelPow L L L β r x z| *
                |su4WilsonKernel L L L β z (f x) - su4WilsonKernelApprox L L L β M z (f x)| ≤
                B * S_M := mul_le_mul h1 h2 (abs_nonneg _) hB0
            nlinarith
      _ = (B + 1) * S_M := by simp
      _ < ε := hN'
  exact le_of_tendsto_of_tendsto
    (hlim_of (su4CenterTwist α) (continuous_su4CenterTwist α)).abs
    (hlim_of (fun x => x) continuous_id)
    (Eventually.of_forall happrox_bd)

/-- **All-`β` `ℤ₄³` Center-Twist Trace Inequality on Genuine 4D `SU(4)` Wilson Theory**:
for ALL `L, T ≥ 1`, ALL `β ≥ 0`, and ALL 64 spatial `ℤ₄³` center twists `α : Fin 3 → Fin 4`,
the twisted periodic trace never exceeds the untwisted 4D `SU(4)` Wilson partition function:
`|∫ x, K_β^(4, T-1)(x, τ_α(x)) dx| ≤ wilsonPartition4SU4 L T β`. -/
theorem su4_center_twist_trace_le_partition (L T : ℕ) [NeZero L] [NeZero T]
    {β : ℝ} (hβ : 0 ≤ β) (α : Fin 3 → Fin 4) :
    |∫ x, su4WilsonKernelPow L L L β (T - 1) x (su4CenterTwist α x) ∂spaceHaarSU4 L L L| ≤
      wilsonPartition4SU4 L T β := by
  rw [wilsonPartition4SU4_eq_kernel_trace L T β]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne T)
  subst hm
  cases m with
  | zero => exact su4_center_twist_trace_le_zero L hβ α
  | succ r => exact su4_center_twist_trace_le_succ L r hβ α

end YMMassGap.QuantumRigidity.SU4RP
end
