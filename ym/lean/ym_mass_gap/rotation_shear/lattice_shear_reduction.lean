module

public import ym_mass_gap.rotation_shear.contraction
public import ym_mass_gap.torus.cubes
public import ym_mass_gap.master_assembly.wilson_slab
public import ym_mass_gap.axis.periodic
public import ym_mass_gap.final

/-!
# General Compact-Group 4D Lattice Shear Reduction (`shear.md` §§4 & 8)

Promotes the finite-dimensional/scalar structural bounds in `shear_engine.lean` to
**infinite-dimensional, arbitrary compact gauge group `G` lattice gauge theory** on
`YMMassGap.Torus.Action G`, `Torus.table A ν`, `Torus.slab`, `Torus.circle`, and
`Torus.Resolution`:

1. **Infinite-Dimensional Signed Kernel Submultiplicativity & Circle Power Bound (`§1`)**:
   - `hs_compose_le`: for ANY compact second-countable probability space `(X, μ)` and ANY
     continuous (possibly **signed**!) kernels `A, B : X → X → ℝ`,
     `hs μ (compose μ A B) ≤ hs μ A * hs μ B`.
   - `hs_chain_pow_le`: `hs μ (chain μ K m) ≤ (hs μ K) ^ m` for every `m ≥ 1`.
   - `circle_even_nonneg_and_pow_le`: for ANY continuous **symmetric** (possibly signed!)
     kernel `K` (such as a decorated lattice shear transfer kernel carrying `T_{12}`),
     `0 ≤ circle μ K (2 * m) ≤ (circle μ K 2) ^ m` — with zero spectral theorem and zero
     positivity required on `K`!
   - `decorated_four_axis_reduction`: iterating across all 4 Euclidean axes gives
     `Z_F(2mL, 2mL, 2mL, 2mL) ≤ Z_F(2L, 2L, 2L, 2L)^(m^4)` and
     `Z_F((2mL)^4)^(1 / (16 m^4)) ≤ Z_F((2L)^4)^(1/16)`.

2. **Exact 4-Axis `15/16` Empty-Torus Extension Theorem (`§2`, `shear.md` §4 eq. (16))**:
   - `tori_four_axis_fifteen_sixteenths`: on ANY `H : Gromov.Quantum.Thermal.Tori Z`, for
     every `L ≥ 3` and `m ≥ 1`, iterating `Thermal.Slice.grow` (`1 + 2 + 4 + 8 = 15`) gives
     `Z(2L,2L,2L,2L) / 16 - Z(2mL,2mL,2mL,2mL) / (16 m^4) ≤ (15/16) X(2L,2L,2L,L) ≤ (15/16) Ψ(L)`
     where `Ψ(L) = 2 Z(2L,2L,2L,L) - Z(2L,2L,2L,2L)`.
   - `torus_empty_extension_fifteen_sixteenths`: specialized to EVERY compact gauge group `G`,
     EVERY `A : Torus.Action G`, and EVERY coupling (no small-coupling assumption!).

3. **Exact 4D 16-Cell Normalized Lattice Shear Bound & Birkhoff Projective Discharge (`§3`)**:
   - `lattice_shear_16cell_bound`: combines `§1` and `§2` on `Torus.torus A ν` to prove
     `(Z_F((4mL)^4) / torus A ν (4mL)^4)^(1/(16 m^4)) ≤ (C_16(L) * exp(15 X_0))^(1/16) ≤ (C_16(L) * exp(15 Ψ_A(L)))^(1/16)`.
   - `lattice_shear_16cell_of_projDiam`: combines with `MasterAssembly.torus_two_box_defect_le_projDiam`
     to bound `Ψ_A(L) ≤ D` from any slab Hilbert projective diameter `HasProjDiam`, and
     `lattice_shear_16cell_of_plaquette_osc`: explicit all-compact-group bound from plaquette
     oscillation `ΔE`.

4. **Infinite-Dimensional Opposite-Slab Cut-Action Ratio Bound (`§4`, `shear.md` §8 eq. (22))**:
   - `resolution_op_chain_opNorm_le`: `‖op μ (iter_cont hc (t-1))‖ ≤ R.top^t` on any
     `R : Torus.Resolution μ K hc`.
   - `resolution_opposite_slab_cut_ratio`: `hs μ (chain μ K t) / (R.top^2)^t ≤ hs μ (chain μ K t) * ‖w‖^4 / ⟪w, T^t w⟫^2`
     for every boundary state `w : Lp ℝ 2 μ` with `0 < ⟪w, T^t w⟫`.
   - `lattice_shear_16cell_opposite_slab_bound`: `(Z_F((4mL)^4) / torus A ν (4mL)^4)^(1/(16 m^4)) ≤ (C_16 * R_cut^15)^(1/16)`
     for EVERY compact gauge group `G` and EVERY variational cut state `w`.

5. **Direct Lattice 16-Cell → `Axis.Periodic` → `Axis.SmallMean` → `Final.from_shear` Pipeline (`§5`)**:
   - `mass_gap_of_lattice_16cell_shear`: converts a cofinal mesh small-prefix average of the
     volume-independent single-box 16-cell upper bound `(C_16 * exp(15 Ψ))^(1/16)` directly into
     `Axis.CutoffMean`, `Axis.SmallMean`, and a unique positive continuum mass gap `∃! m, Final.AtMass Q m`.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Real Topology Filter Finset
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep YMMassGap.Torus
open YMMassGap.ContinuumTarget YMMassGap.MasterAssembly
open scoped YMMassGap.AxisContinuum RealInnerProductSpace

namespace YMMassGap.RotationShear

/-! ## 1. Infinite-dimensional signed kernel submultiplicativity & circle power bound -/

section SignedKernelPowers

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ]

omit [SecondCountableTopology X] in
/-- Elementary Cauchy–Schwarz inequality for continuous functions on a compact probability space. -/
theorem cont_cauchy_schwarz {u v : X → ℝ} (hu : Continuous u) (hv : Continuous v) :
    (∫ z, u z * v z ∂μ) ^ 2 ≤ (∫ z, u z ^ 2 ∂μ) * (∫ z, v z ^ 2 ∂μ) := by
  have hquad : ∀ t : ℝ,
      0 ≤ t ^ 2 * (∫ z, u z ^ 2 ∂μ) + 2 * t * (∫ z, u z * v z ∂μ) + (∫ z, v z ^ 2 ∂μ) := by
    intro t
    have hnn : 0 ≤ ∫ z, (t * u z + v z) ^ 2 ∂μ := integral_nonneg fun z => sq_nonneg _
    have h1 : Integrable (fun z => t ^ 2 * u z ^ 2) μ := ci (continuous_const.mul (hu.pow 2))
    have h2 : Integrable (fun z => 2 * t * (u z * v z)) μ :=
      ci (continuous_const.mul (hu.mul hv))
    have h12 : Integrable (fun z => t ^ 2 * u z ^ 2 + 2 * t * (u z * v z)) μ := h1.add h2
    have h3 : Integrable (fun z => v z ^ 2) μ := ci (hv.pow 2)
    have hexp : (fun z => (t * u z + v z) ^ 2) =
        fun z => (t ^ 2 * u z ^ 2 + 2 * t * (u z * v z)) + v z ^ 2 := by
      funext z; ring
    rw [hexp, integral_add h12 h3, integral_add h1 h2,
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  set a : ℝ := ∫ z, u z ^ 2 ∂μ
  set b : ℝ := ∫ z, u z * v z ∂μ
  set c : ℝ := ∫ z, v z ^ 2 ∂μ
  have ha : 0 ≤ a := integral_nonneg fun z => sq_nonneg _
  rcases ha.eq_or_lt with ha0 | ha_pos
  · have hb0 : b = 0 := by
      by_contra hne
      have hq := hquad (-(c + 1) / (2 * b))
      rw [← ha0] at hq
      have hmul : 2 * (-(c + 1) / (2 * b)) * b = -(c + 1) := by
        field_simp [hne]
      linarith
    rw [hb0, zero_pow (by decide : 2 ≠ 0), ← ha0, zero_mul]
  · have hq := hquad (-b / a)
    have hmul := mul_nonneg ha_pos.le hq
    have hid : a * ((-b / a) ^ 2 * a + 2 * (-b / a) * b + c) = a * c - b ^ 2 := by
      field_simp [ha_pos.ne']
      ring
    linarith

omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [IsProbabilityMeasure μ] in
/-- Hilbert–Schmidt square `hs μ K` is nonnegative for any continuous (possibly signed) kernel. -/
theorem hs_nonneg (K : X → X → ℝ) : 0 ≤ hs μ K := by
  unfold hs dot
  exact integral_nonneg fun x => integral_nonneg fun y => mul_self_nonneg (K x y)

/-- **Infinite-Dimensional Hilbert–Schmidt Submultiplicativity (Signed Kernels)**:
for ANY compact second-countable probability space `(X, μ)` and ANY continuous (possibly signed!)
kernels `A, B : X → X → ℝ`, `hs μ (compose μ A B) ≤ hs μ A * hs μ B`. -/
theorem hs_compose_le {A B : X → X → ℝ}
    (ha : Regular₂ A) (hb : Regular₂ B) :
    hs μ (compose μ A B) ≤ hs μ A * hs μ B := by
  have hrowA : ∀ x : X, Continuous (fun z => A x z) :=
    fun x => ha.comp (continuous_const.prodMk continuous_id)
  have hcolB : ∀ y : X, Continuous (fun z => B z y) :=
    fun y => hb.comp (continuous_id.prodMk continuous_const)
  have hpt : ∀ x y : X,
      compose μ A B x y * compose μ A B x y ≤
        (∫ z, A x z * A x z ∂μ) * (∫ z, B z y * B z y ∂μ) := by
    intro x y
    have hcs := cont_cauchy_schwarz (μ := μ) (hrowA x) (hcolB y)
    have h1 : (∫ z, A x z ^ 2 ∂μ) = ∫ z, A x z * A x z ∂μ := by
      simp_rw [sq]
    have h2 : (∫ z, B z y ^ 2 ∂μ) = ∫ z, B z y * B z y ∂μ := by
      simp_rw [sq]
    rw [h1, h2] at hcs
    simpa only [sq, compose] using hcs
  have hcomp_cont : Regular₂ (compose μ A B) := compose_cont (μ := μ) ha hb
  have hA_row_sq : Continuous (fun x : X => ∫ z, A x z * A x z ∂μ) :=
    cp (ha.mul ha)
  have hB_col_sq : Continuous (fun y : X => ∫ z, B z y * B z y ∂μ) :=
    cp ((hb.comp (continuous_snd.prodMk continuous_fst)).mul
      (hb.comp (continuous_snd.prodMk continuous_fst)))
  have hinner : ∀ x : X,
      dot μ (compose μ A B x) (compose μ A B x) ≤
        (∫ z, A x z * A x z ∂μ) * (∫ y, ∫ z, B z y * B z y ∂μ ∂μ) := by
    intro x
    unfold dot
    have hcL : Continuous (fun y => compose μ A B x y * compose μ A B x y) :=
      (hcomp_cont.comp (continuous_const.prodMk continuous_id)).mul
        (hcomp_cont.comp (continuous_const.prodMk continuous_id))
    have hcR : Continuous (fun y => (∫ z, A x z * A x z ∂μ) * (∫ z, B z y * B z y ∂μ)) :=
      continuous_const.mul hB_col_sq
    calc
      ∫ y, compose μ A B x y * compose μ A B x y ∂μ
          ≤ ∫ y, (∫ z, A x z * A x z ∂μ) * (∫ z, B z y * B z y ∂μ) ∂μ :=
            integral_mono (ci hcL) (ci hcR) (hpt x)
      _ = (∫ z, A x z * A x z ∂μ) * (∫ y, ∫ z, B z y * B z y ∂μ ∂μ) :=
            integral_const_mul _ _
  have hB_swap : (∫ y, ∫ z, B z y * B z y ∂μ ∂μ) = hs μ B := by
    unfold hs dot
    exact integral_integral_swap (f := fun y z => B z y * B z y)
      (ci ((hb.comp (continuous_snd.prodMk continuous_fst)).mul
        (hb.comp (continuous_snd.prodMk continuous_fst))))
  have hc_outerL : Continuous (fun x => dot μ (compose μ A B x) (compose μ A B x)) :=
    cp (hcomp_cont.mul hcomp_cont)
  have hc_outerR : Continuous (fun x => (∫ z, A x z * A x z ∂μ) * hs μ B) :=
    hA_row_sq.mul continuous_const
  unfold hs
  calc
    ∫ x, dot μ (compose μ A B x) (compose μ A B x) ∂μ
        ≤ ∫ x, (∫ z, A x z * A x z ∂μ) * hs μ B ∂μ := by
          refine integral_mono (ci hc_outerL) (ci hc_outerR) fun x => ?_
          simpa only [hB_swap] using hinner x
    _ = (∫ x, ∫ z, A x z * A x z ∂μ ∂μ) * hs μ B := integral_mul_const _ _
    _ = hs μ A * hs μ B := rfl

/-- **Iterated Hilbert–Schmidt Power Bound (Signed Kernels)**:
for ANY continuous (possibly signed!) kernel `K` on `(X, μ)` and ANY `m ≥ 1`,
`hs μ (chain μ K m) ≤ (hs μ K) ^ m`. -/
theorem hs_chain_pow_le {K : X → X → ℝ} (hc : Regular₂ K) {m : ℕ} (hm : 1 ≤ m) :
    hs μ (chain μ K m) ≤ (hs μ K) ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction k with
  | zero =>
    simp [chain, iter]
  | succ k ih =>
    have hchain_eq : chain μ K (k + 1 + 1) = compose μ K (chain μ K (k + 1)) := by
      funext x y
      rfl
    rw [hchain_eq, pow_succ']
    have hcont : Regular₂ (chain μ K (k + 1)) := iter_cont (μ := μ) hc k
    exact (hs_compose_le (μ := μ) hc hcont).trans
      (mul_le_mul_of_nonneg_left ih (hs_nonneg (μ := μ) K))

/-- **Infinite-Dimensional Signed Circle Power Bound (`shear.md` §4)**:
for ANY compact second-countable probability space `(X, μ)`, ANY continuous **symmetric**
(possibly **signed**!) kernel `K : X → X → ℝ` (such as a decorated shear transfer kernel),
and ANY `m ≥ 1`:
`0 ≤ circle μ K (2 * m)` and `circle μ K (2 * m) ≤ (circle μ K 2) ^ m`.
Requires ZERO spectral decomposition and ZERO positivity of `K`. -/
theorem circle_even_nonneg_and_pow_le {K : X → X → ℝ}
    (hc : Regular₂ K) (sym : ∀ x y, K x y = K y x) {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ circle μ K (2 * m) ∧ circle μ K (2 * m) ≤ (circle μ K 2) ^ m := by
  have hm0 : 0 < m := by omega
  rw [circle_hs hc sym hm0]
  have h2 : circle μ K 2 = hs μ K := by
    have h := circle_hs (μ := μ) hc sym (t := 1) (by decide)
    simpa [chain, iter] using h
  rw [h2]
  exact ⟨hs_nonneg (μ := μ) _, hs_chain_pow_le (μ := μ) hc hm⟩

end SignedKernelPowers

/-- A 1-axis periodic transfer-circle realization of a (possibly signed!) decorated
observable `f : ℕ → ℝ` at block width `L` via a continuous symmetric kernel `K` on a
compact second-countable probability space `(X, μ)`. -/
structure AxisCircleDecomp (f : ℕ → ℝ) (L : ℕ) where
  X : Type
  [top : TopologicalSpace X]
  [compact : CompactSpace X]
  [second : SecondCountableTopology X]
  [meas : MeasurableSpace X]
  [borel : BorelSpace X]
  μ : Measure X
  [prob : IsProbabilityMeasure μ]
  K : X → X → ℝ
  cont : Regular₂ K
  sym : ∀ x y, K x y = K y x
  eq_circle : ∀ m : ℕ, 1 ≤ m → f (2 * m * L) = circle μ K (2 * m)

attribute [instance] AxisCircleDecomp.top AxisCircleDecomp.compact AxisCircleDecomp.second
  AxisCircleDecomp.meas AxisCircleDecomp.borel AxisCircleDecomp.prob

/-- One-axis decorated period reduction from `2 * m * L` down to `2 * L`. -/
theorem AxisCircleDecomp.reduce {f : ℕ → ℝ} {L m : ℕ}
    (D : AxisCircleDecomp f L) (hm : 1 ≤ m) :
    0 ≤ f (2 * m * L) ∧ 0 ≤ f (2 * L) ∧ f (2 * m * L) ≤ (f (2 * L)) ^ m := by
  have h1 := D.eq_circle m hm
  have h2 : f (2 * L) = circle D.μ D.K 2 := by
    simpa using D.eq_circle 1 le_rfl
  have hpow := circle_even_nonneg_and_pow_le (μ := D.μ) D.cont D.sym hm
  have h2nn : 0 ≤ circle D.μ D.K 2 := by
    simpa using (circle_even_nonneg_and_pow_le (μ := D.μ) D.cont D.sym le_rfl).1
  rw [h1, h2]
  exact ⟨hpow.1, h2nn, hpow.2⟩

/-- Four-axis sequential decorated period decomposition of a 4D lattice observable
`Z_F(a, b, c, t)` from `(2mL)^4` down to `(2L)^4` via continuous symmetric (possibly
signed!) slice-transfer kernels along each Euclidean axis. -/
structure DecoratedFourAxisStep (Z_F : ℕ → ℕ → ℕ → ℕ → ℝ) (L m : ℕ) where
  axis0 : AxisCircleDecomp (fun s => Z_F s (2 * m * L) (2 * m * L) (2 * m * L)) L
  axis1 : AxisCircleDecomp (fun s => Z_F (2 * L) s (2 * m * L) (2 * m * L)) L
  axis2 : AxisCircleDecomp (fun s => Z_F (2 * L) (2 * L) s (2 * m * L)) L
  axis3 : AxisCircleDecomp (fun s => Z_F (2 * L) (2 * L) (2 * L) s) L

/-- **Exact 4-Axis Decorated Lattice Reduction (`shear.md` §4)**:
for ANY (possibly signed!) 4D decorated lattice observable `Z_F` admitting continuous
symmetric slice-transfer kernels along the four axes at block size `L`, and any `m ≥ 1`:
`Z_F((2mL)^4) ≤ (Z_F((2L)^4))^(m^4)` and
`(Z_F((2mL)^4))^(1 / (16 m^4)) ≤ (Z_F((2L)^4))^(1 / 16)`. -/
theorem decorated_four_axis_reduction {Z_F : ℕ → ℕ → ℕ → ℕ → ℝ} {L m : ℕ}
    (hm : 1 ≤ m) (D : DecoratedFourAxisStep Z_F L m) :
    0 ≤ Z_F (2 * m * L) (2 * m * L) (2 * m * L) (2 * m * L) ∧
    0 ≤ Z_F (2 * L) (2 * L) (2 * L) (2 * L) ∧
    Z_F (2 * m * L) (2 * m * L) (2 * m * L) (2 * m * L) ≤
      (Z_F (2 * L) (2 * L) (2 * L) (2 * L)) ^ (m ^ 4) ∧
    (Z_F (2 * m * L) (2 * m * L) (2 * m * L) (2 * m * L)) ^ (1 / (16 * (m : ℝ) ^ 4)) ≤
      (Z_F (2 * L) (2 * L) (2 * L) (2 * L)) ^ (1 / 16 : ℝ) := by
  obtain ⟨h0_nn, h1_nn, h0⟩ := D.axis0.reduce hm
  obtain ⟨_, h2_nn, h1⟩ := D.axis1.reduce hm
  obtain ⟨_, h3_nn, h2⟩ := D.axis2.reduce hm
  obtain ⟨_, h4_nn, h3⟩ := D.axis3.reduce hm
  have hpow : Z_F (2 * m * L) (2 * m * L) (2 * m * L) (2 * m * L) ≤
      (Z_F (2 * L) (2 * L) (2 * L) (2 * L)) ^ (m ^ 4) := by
    calc
      Z_F (2 * m * L) (2 * m * L) (2 * m * L) (2 * m * L)
          ≤ (Z_F (2 * L) (2 * m * L) (2 * m * L) (2 * m * L)) ^ m := h0
      _ ≤ ((Z_F (2 * L) (2 * L) (2 * m * L) (2 * m * L)) ^ m) ^ m :=
            pow_le_pow_left₀ h1_nn h1 m
      _ ≤ (((Z_F (2 * L) (2 * L) (2 * L) (2 * m * L)) ^ m) ^ m) ^ m :=
            pow_le_pow_left₀ (pow_nonneg h2_nn _) (pow_le_pow_left₀ h2_nn h2 m) m
      _ ≤ ((((Z_F (2 * L) (2 * L) (2 * L) (2 * L)) ^ m) ^ m) ^ m) ^ m :=
            pow_le_pow_left₀ (pow_nonneg (pow_nonneg h3_nn _) _)
              (pow_le_pow_left₀ (pow_nonneg h3_nn _) (pow_le_pow_left₀ h3_nn h3 m) m) m
      _ = (Z_F (2 * L) (2 * L) (2 * L) (2 * L)) ^ (m ^ 4) := by
            rw [← pow_mul, ← pow_mul, ← pow_mul]
            congr 1; ring
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hroot : (Z_F (2 * m * L) (2 * m * L) (2 * m * L) (2 * m * L)) ^ (1 / (16 * (m : ℝ) ^ 4)) ≤
      (Z_F (2 * L) (2 * L) (2 * L) (2 * L)) ^ (1 / 16 : ℝ) := by
    have h1r := Real.rpow_le_rpow h0_nn hpow (by positivity : (0 : ℝ) ≤ 1 / (16 * (m : ℝ) ^ 4))
    have hcast : ((Z_F (2 * L) (2 * L) (2 * L) (2 * L)) ^ (m ^ 4)) ^ (1 / (16 * (m : ℝ) ^ 4)) =
        (Z_F (2 * L) (2 * L) (2 * L) (2 * L)) ^ (1 / 16 : ℝ) := by
      rw [← Real.rpow_natCast (Z_F (2 * L) (2 * L) (2 * L) (2 * L)) (m ^ 4),
        ← Real.rpow_mul h4_nn]
      congr 1
      push_cast
      have hm4 : (m : ℝ) ^ 4 ≠ 0 := (pow_pos hm_pos 4).ne'
      field_simp [hm4]
    rwa [hcast] at h1r
  exact ⟨h0_nn, h4_nn, hpow, hroot⟩

/-! ## 2. Exact 4-axis `15/16` empty-torus extension theorem (`shear.md` §4 eq. (16)) -/

/-- The aspect-2 observable thermal defect at block side `L`:
`Ψ(L) = 2 * Z(2L, 2L, 2L, L) - Z(2L, 2L, 2L, 2L)` (in units of `table`, i.e. 2-link units). -/
def latticeThermalDefect (Z : ℕ → ℕ → ℕ → ℕ → ℝ) (L : ℕ) : ℝ :=
  2 * Z (2 * L) (2 * L) (2 * L) L - Z (2 * L) (2 * L) (2 * L) (2 * L)

/-- The aspect-2 thermal defect brackets `X(2L, 2L, 2L, L)` within a factor of `2`:
`0 ≤ X(2L,2L,2L,L) ≤ Ψ(L) ≤ 2 X(2L,2L,2L,L)`. -/
theorem tori_aspect_two_defect {Z : ℕ → ℕ → ℕ → ℕ → ℝ}
    (H : Gromov.Quantum.Thermal.Tori Z) {L : ℕ} (hL : 3 ≤ L) :
    0 ≤ H.thermal (2 * L) (2 * L) (2 * L) L ∧
    H.thermal (2 * L) (2 * L) (2 * L) L ≤ latticeThermalDefect Z L ∧
    latticeThermalDefect Z L ≤ 2 * H.thermal (2 * L) (2 * L) (2 * L) L := by
  have h2L : 3 ≤ 2 * L := by omega
  have hslice := H.box.first (2 * L) (2 * L) h2L h2L
  have hpL := hslice.pos (2 * L) L h2L hL
  have hp2L := hslice.pos (2 * L) (2 * L) h2L h2L
  have hanti := hslice.anti (2 * L) L (2 * L) h2L hL (by omega)
  have hdef : latticeThermalDefect Z L =
      2 * H.thermal (2 * L) (2 * L) (2 * L) L - H.thermal (2 * L) (2 * L) (2 * L) (2 * L) := by
    unfold latticeThermalDefect Gromov.Quantum.Thermal.Tori.thermal
    push_cast
    ring
  rw [hdef]
  exact ⟨hpL, by linarith, by linarith⟩

/-- One-axis log-partition comparison on any `Thermal.Tori`:
for `a, b, d ≥ 3`, `L ≥ 3`, `m ≥ 1`,
`Z a b d (2*L) - Z a b d (2*m*L) / m ≤ H.thermal a b d L`. -/
private lemma tori_one_axis_drop {Z : ℕ → ℕ → ℕ → ℕ → ℝ}
    (H : Gromov.Quantum.Thermal.Tori Z) {a b d L m : ℕ}
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hd : 3 ≤ d) (hL : 3 ≤ L) (hm : 1 ≤ m) :
    Z a b d (2 * L) - Z a b d (2 * m * L) / (m : ℝ) ≤ H.thermal a b d L := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h2L : 3 ≤ 2 * L := by omega
  have h2mL : 3 ≤ 2 * m * L := by
    have : 2 * L ≤ 2 * m * L := by
      calc 2 * L = 2 * 1 * L := by ring
        _ ≤ 2 * m * L := Nat.mul_le_mul_right L (Nat.mul_le_mul_left 2 hm)
    omega
  have hslice := H.box.first b d hb hd
  have hpos_m : 0 ≤ H.thermal a b d (2 * m * L) := hslice.pos a (2 * m * L) ha h2mL
  have hanti : H.thermal a b d (2 * L) ≤ H.thermal a b d L :=
    hslice.anti a L (2 * L) ha hL (by omega)
  have hZ1 : Z a b d (2 * L) = H.thermal a b d (2 * L) + ((2 * L : ℕ) : ℝ) * H.c a b d := by
    unfold Gromov.Quantum.Thermal.Tori.thermal; ring
  have hZ2 : Z a b d (2 * m * L) = H.thermal a b d (2 * m * L) + ((2 * m * L : ℕ) : ℝ) * H.c a b d := by
    unfold Gromov.Quantum.Thermal.Tori.thermal; ring
  rw [hZ1, hZ2]
  have hcancel : (H.thermal a b d (2 * L) + ((2 * L : ℕ) : ℝ) * H.c a b d) -
      (H.thermal a b d (2 * m * L) + ((2 * m * L : ℕ) : ℝ) * H.c a b d) / (m : ℝ) =
      H.thermal a b d (2 * L) - H.thermal a b d (2 * m * L) / (m : ℝ) := by
    push_cast
    field_simp [hm_pos.ne']
    ring
  rw [hcancel]
  have hdiv_nn : 0 ≤ H.thermal a b d (2 * m * L) / (m : ℝ) := div_nonneg hpos_m hm_pos.le
  linarith

/-- One spatial side extension at aspect `2`: using `Thermal.Slice.grow` with `p = 2 * L`,
`t = L`, and `a = 2 * m * L`, extending one spatial side from `2 * L` to `2 * m * L`
multiplies `H.thermal` at time `L` by at most `2 * m`. -/
private lemma slice_grow_double_factor {X : ℕ → ℕ → ℝ}
    (h : Gromov.Quantum.Thermal.Slice X) {L m : ℕ} (hL : 3 ≤ L) (hm : 1 ≤ m) :
    X (2 * m * L) L ≤ (2 * (m : ℝ)) * X (2 * L) L := by
  have h2mL : 2 * L ≤ 2 * m * L := by
    calc 2 * L = 2 * 1 * L := by ring
      _ ≤ 2 * m * L := Nat.mul_le_mul_right L (Nat.mul_le_mul_left 2 hm)
  have hg := h.grow (t := L) (p := 2 * L) (a := 2 * m * L) hL (by omega) h2mL
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  push_cast at hg
  have hrew : ((2 : ℝ) * L - L) = L := by ring
  rw [hrew] at hg
  nlinarith

/-- **Exact 4-Axis `15/16` Empty-Torus Extension Theorem (`shear.md` §4 eq. (16))**:
for EVERY `H : Gromov.Quantum.Thermal.Tori Z`, EVERY block size `L ≥ 3`, and EVERY
replication multiplicity `m ≥ 1`, extending all 4 axes from `2*L` to `2*m*L` via
`Slice.grow` (`1 + 2 + 4 + 8 = 15`) obeys:
`Z(2L,2L,2L,2L) / 16 - Z(2mL,2mL,2mL,2mL) / (16 m^4) ≤ (15/16) X(2L,2L,2L,L) ≤ (15/16) Ψ(L)`. -/
theorem tori_four_axis_fifteen_sixteenths {Z : ℕ → ℕ → ℕ → ℕ → ℝ}
    (H : Gromov.Quantum.Thermal.Tori Z) {L m : ℕ} (hL : 3 ≤ L) (hm : 1 ≤ m) :
    Z (2 * L) (2 * L) (2 * L) (2 * L) / 16 -
        Z (2 * m * L) (2 * m * L) (2 * m * L) (2 * m * L) / (16 * (m : ℝ) ^ 4) ≤
      (15 / 16 : ℝ) * H.thermal (2 * L) (2 * L) (2 * L) L ∧
    Z (2 * L) (2 * L) (2 * L) (2 * L) / 16 -
        Z (2 * m * L) (2 * m * L) (2 * m * L) (2 * m * L) / (16 * (m : ℝ) ^ 4) ≤
      (15 / 16 : ℝ) * latticeThermalDefect Z L := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h2L : 3 ≤ 2 * L := by omega
  have h2mL : 3 ≤ 2 * m * L := by
    have : 2 * L ≤ 2 * m * L := by
      calc 2 * L = 2 * 1 * L := by ring
        _ ≤ 2 * m * L := Nat.mul_le_mul_right L (Nat.mul_le_mul_left 2 hm)
    omega
  set X0 : ℝ := H.thermal (2 * L) (2 * L) (2 * L) L
  -- Step 1 (axis 3): `(2L, 2L, 2L, 2L) → (2L, 2L, 2L, 2mL)` costs `≤ X0`.
  have s1 : Z (2 * L) (2 * L) (2 * L) (2 * L) -
      Z (2 * L) (2 * L) (2 * L) (2 * m * L) / (m : ℝ) ≤ X0 :=
    tori_one_axis_drop H h2L h2L h2L hL hm
  -- Spatial growth bounds for `H.thermal` at time `L`:
  have hg1 : H.thermal (2 * L) (2 * L) (2 * m * L) L ≤ (2 * (m : ℝ)) * X0 :=
    slice_grow_double_factor (H.box.third (2 * L) (2 * L) h2L h2L) hL hm
  have hg2 : H.thermal (2 * L) (2 * m * L) (2 * m * L) L ≤ (4 * (m : ℝ) ^ 2) * X0 := by
    have hstep := slice_grow_double_factor (H.box.second (2 * L) (2 * m * L) h2L h2mL) hL hm
    calc
      H.thermal (2 * L) (2 * m * L) (2 * m * L) L
          ≤ (2 * (m : ℝ)) * H.thermal (2 * L) (2 * L) (2 * m * L) L := hstep
      _ ≤ (2 * (m : ℝ)) * ((2 * (m : ℝ)) * X0) :=
            mul_le_mul_of_nonneg_left hg1 (by positivity)
      _ = (4 * (m : ℝ) ^ 2) * X0 := by ring
  have hg3 : H.thermal (2 * m * L) (2 * m * L) (2 * m * L) L ≤ (8 * (m : ℝ) ^ 3) * X0 := by
    have hstep := slice_grow_double_factor (H.box.first (2 * m * L) (2 * m * L) h2mL h2mL) hL hm
    calc
      H.thermal (2 * m * L) (2 * m * L) (2 * m * L) L
          ≤ (2 * (m : ℝ)) * H.thermal (2 * L) (2 * m * L) (2 * m * L) L := hstep
      _ ≤ (2 * (m : ℝ)) * ((4 * (m : ℝ) ^ 2) * X0) :=
            mul_le_mul_of_nonneg_left hg2 (by positivity)
      _ = (8 * (m : ℝ) ^ 3) * X0 := by ring
  -- Step 2 (axis 2): `(2L, 2L, 2L, 2mL) → (2L, 2L, 2mL, 2mL)` divided by `m` costs `≤ 2 X0`.
  have s2_raw : Z (2 * L) (2 * L) (2 * L) (2 * m * L) -
      Z (2 * L) (2 * L) (2 * m * L) (2 * m * L) / (m : ℝ) ≤ (2 * (m : ℝ)) * X0 := by
    have hax := (H.axes (2 * L) (2 * L) (2 * L) (2 * m * L) h2L h2L h2L h2mL).2.2
    rw [hax]
    exact (tori_one_axis_drop H h2L h2L h2mL hL hm).trans hg1
  have s2 : Z (2 * L) (2 * L) (2 * L) (2 * m * L) / (m : ℝ) -
      Z (2 * L) (2 * L) (2 * m * L) (2 * m * L) / (m : ℝ) ^ 2 ≤ 2 * X0 := by
    have hd := div_le_div_of_nonneg_right s2_raw hm_pos.le
    have hLhs : (Z (2 * L) (2 * L) (2 * L) (2 * m * L) -
        Z (2 * L) (2 * L) (2 * m * L) (2 * m * L) / (m : ℝ)) / (m : ℝ) =
        Z (2 * L) (2 * L) (2 * L) (2 * m * L) / (m : ℝ) -
        Z (2 * L) (2 * L) (2 * m * L) (2 * m * L) / (m : ℝ) ^ 2 := by
      field_simp [hm_pos.ne']
    have hRhs : (2 * (m : ℝ)) * X0 / (m : ℝ) = 2 * X0 := by field_simp [hm_pos.ne']
    rwa [hLhs, hRhs] at hd
  -- Step 3 (axis 1): `(2L, 2L, 2mL, 2mL) → (2L, 2mL, 2mL, 2mL)` divided by `m^2` costs `≤ 4 X0`.
  have s3_raw : Z (2 * L) (2 * L) (2 * m * L) (2 * m * L) -
      Z (2 * L) (2 * m * L) (2 * m * L) (2 * m * L) / (m : ℝ) ≤ (4 * (m : ℝ) ^ 2) * X0 := by
    have hax := (H.axes (2 * L) (2 * L) (2 * m * L) (2 * m * L) h2L h2L h2mL h2mL).2.1
    rw [hax]
    exact (tori_one_axis_drop H h2L h2mL h2mL hL hm).trans hg2
  have s3 : Z (2 * L) (2 * L) (2 * m * L) (2 * m * L) / (m : ℝ) ^ 2 -
      Z (2 * L) (2 * m * L) (2 * m * L) (2 * m * L) / (m : ℝ) ^ 3 ≤ 4 * X0 := by
    have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := pow_pos hm_pos 2
    have hd := div_le_div_of_nonneg_right s3_raw hm2.le
    have hLhs : (Z (2 * L) (2 * L) (2 * m * L) (2 * m * L) -
        Z (2 * L) (2 * m * L) (2 * m * L) (2 * m * L) / (m : ℝ)) / (m : ℝ) ^ 2 =
        Z (2 * L) (2 * L) (2 * m * L) (2 * m * L) / (m : ℝ) ^ 2 -
        Z (2 * L) (2 * m * L) (2 * m * L) (2 * m * L) / (m : ℝ) ^ 3 := by
      field_simp [hm_pos.ne']
    have hRhs : (4 * (m : ℝ) ^ 2) * X0 / (m : ℝ) ^ 2 = 4 * X0 := by field_simp [hm_pos.ne']
    rwa [hLhs, hRhs] at hd
  -- Step 4 (axis 0): `(2L, 2mL, 2mL, 2mL) → (2mL, 2mL, 2mL, 2mL)` divided by `m^3` costs `≤ 8 X0`.
  have s4_raw : Z (2 * L) (2 * m * L) (2 * m * L) (2 * m * L) -
      Z (2 * m * L) (2 * m * L) (2 * m * L) (2 * m * L) / (m : ℝ) ≤ (8 * (m : ℝ) ^ 3) * X0 := by
    have hax := (H.axes (2 * L) (2 * m * L) (2 * m * L) (2 * m * L) h2L h2mL h2mL h2mL).1
    rw [hax]
    exact (tori_one_axis_drop H h2mL h2mL h2mL hL hm).trans hg3
  have s4 : Z (2 * L) (2 * m * L) (2 * m * L) (2 * m * L) / (m : ℝ) ^ 3 -
      Z (2 * m * L) (2 * m * L) (2 * m * L) (2 * m * L) / (m : ℝ) ^ 4 ≤ 8 * X0 := by
    have hm3 : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos hm_pos 3
    have hd := div_le_div_of_nonneg_right s4_raw hm3.le
    have hLhs : (Z (2 * L) (2 * m * L) (2 * m * L) (2 * m * L) -
        Z (2 * m * L) (2 * m * L) (2 * m * L) (2 * m * L) / (m : ℝ)) / (m : ℝ) ^ 3 =
        Z (2 * L) (2 * m * L) (2 * m * L) (2 * m * L) / (m : ℝ) ^ 3 -
        Z (2 * m * L) (2 * m * L) (2 * m * L) (2 * m * L) / (m : ℝ) ^ 4 := by
      field_simp [hm_pos.ne']
    have hRhs : (8 * (m : ℝ) ^ 3) * X0 / (m : ℝ) ^ 3 = 8 * X0 := by field_simp [hm_pos.ne']
    rwa [hLhs, hRhs] at hd
  -- Sum all 4 telescoping steps (`1 + 2 + 4 + 8 = 15`) and divide by 16:
  have hsum : Z (2 * L) (2 * L) (2 * L) (2 * L) -
      Z (2 * m * L) (2 * m * L) (2 * m * L) (2 * m * L) / (m : ℝ) ^ 4 ≤ 15 * X0 := by
    linarith [s1, s2, s3, s4]
  have hmain : Z (2 * L) (2 * L) (2 * L) (2 * L) / 16 -
      Z (2 * m * L) (2 * m * L) (2 * m * L) (2 * m * L) / (16 * (m : ℝ) ^ 4) ≤
      (15 / 16 : ℝ) * X0 := by
    have h16 := div_le_div_of_nonneg_right hsum (by norm_num : (0 : ℝ) ≤ 16)
    have hrew : (Z (2 * L) (2 * L) (2 * L) (2 * L) -
        Z (2 * m * L) (2 * m * L) (2 * m * L) (2 * m * L) / (m : ℝ) ^ 4) / 16 =
        Z (2 * L) (2 * L) (2 * L) (2 * L) / 16 -
        Z (2 * m * L) (2 * m * L) (2 * m * L) (2 * m * L) / (16 * (m : ℝ) ^ 4) := by ring
    rw [hrew] at h16
    linarith
  have hdef := (tori_aspect_two_defect H hL).2.1
  exact ⟨hmain, hmain.trans (mul_le_mul_of_nonneg_left hdef (by positivity))⟩

/-! ## 3. Exact 4D 16-cell normalized lattice shear bound & Birkhoff projective discharge -/

section CompactGaugeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]

/-- **Empty-Torus `15/16` Partition-Function Ratio Bound for Every Compact Gauge Group `G`**:
for EVERY `A : Torus.Action G`, EVERY coupling, EVERY `L ≥ 3`, and EVERY `m ≥ 1`,
`(torus(4L)^4)^(1/16) / (torus(4mL)^4)^(1/(16 m^4)) ≤ exp((15/16) X_0(L)) ≤ exp((15/16) Ψ_A(L))`. -/
theorem torus_empty_extension_fifteen_sixteenths (A : Torus.Action G)
    {L m : ℕ} (hL : 3 ≤ L) (hm : 1 ≤ m) :
    (torus A ν (4 * L) (4 * L) (4 * L) (4 * L)) ^ (1 / 16 : ℝ) /
        (torus A ν (4 * m * L) (4 * m * L) (4 * m * L) (4 * m * L)) ^ (1 / (16 * (m : ℝ) ^ 4)) ≤
      Real.exp ((15 / 16 : ℝ) * (Torus.tori A ν).thermal (2 * L) (2 * L) (2 * L) L) ∧
    Real.exp ((15 / 16 : ℝ) * (Torus.tori A ν).thermal (2 * L) (2 * L) (2 * L) L) ≤
      Real.exp ((15 / 16 : ℝ) * latticeThermalDefect (Torus.table A ν) L) := by
  have h15 := (tori_four_axis_fifteen_sixteenths (Torus.tori A ν) hL hm).1
  have hdef := (tori_aspect_two_defect (Torus.tori A ν) hL).2.1
  have hZ1_pos : 0 < torus A ν (4 * L) (4 * L) (4 * L) (4 * L) :=
    torus_pos (ν := ν) A _ _ _ _
  have hZ2_pos : 0 < torus A ν (4 * m * L) (4 * m * L) (4 * m * L) (4 * m * L) :=
    torus_pos (ν := ν) A _ _ _ _
  have heq1 : table A ν (2 * L) (2 * L) (2 * L) (2 * L) =
      Real.log (torus A ν (4 * L) (4 * L) (4 * L) (4 * L)) := by
    unfold table
    have h4 : 2 * (2 * L) = 4 * L := by ring
    rw [h4]
  have heq2 : table A ν (2 * m * L) (2 * m * L) (2 * m * L) (2 * m * L) =
      Real.log (torus A ν (4 * m * L) (4 * m * L) (4 * m * L) (4 * m * L)) := by
    unfold table
    have h4 : 2 * (2 * m * L) = 4 * m * L := by ring
    rw [h4]
  rw [heq1, heq2] at h15
  have hexp := Real.exp_le_exp.mpr h15
  rw [Real.exp_sub] at hexp
  have hr1 : Real.exp (Real.log (torus A ν (4 * L) (4 * L) (4 * L) (4 * L)) / 16) =
      (torus A ν (4 * L) (4 * L) (4 * L) (4 * L)) ^ (1 / 16 : ℝ) := by
    rw [Real.rpow_def_of_pos hZ1_pos]
    congr 1; ring
  have hr2 : Real.exp (Real.log (torus A ν (4 * m * L) (4 * m * L) (4 * m * L) (4 * m * L)) /
        (16 * (m : ℝ) ^ 4)) =
      (torus A ν (4 * m * L) (4 * m * L) (4 * m * L) (4 * m * L)) ^ (1 / (16 * (m : ℝ) ^ 4)) := by
    rw [Real.rpow_def_of_pos hZ2_pos]
    congr 1; ring
  rw [hr1, hr2] at hexp
  exact ⟨hexp, Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdef (by positivity))⟩

/-- **Exact 4D 16-Cell Normalized Lattice Shear Bound (`shear.md` §4 eq. (16))**:
for EVERY compact gauge group `G`, EVERY `A : Torus.Action G`, EVERY coupling,
EVERY `L ≥ 3`, EVERY `m ≥ 1`, and ANY signed 4D observable `Z_F` admitting a 4-axis
symmetric slice-transfer decomposition at block size `2 * L`:
$$\left(\frac{Z_F((4mL)^4)}{\operatorname{torus}\ A\ \nu\ (4mL)^4}\right)^{\frac{1}{16 m^4}}
  \le \Bigl(C_{16}(L) \, e^{15 X_0(L)}\Bigr)^{1/16}
  \le \Bigl(C_{16}(L) \, e^{15 \Psi_A(L)}\Bigr)^{1/16},$$
where `C_16(L) = Z_F((4L)^4) / torus A ν (4L)^4` is a SINGLE-BOX 16-cell expectation
and `Ψ_A(L) = 2 table(2L,2L,2L,L) - table(2L,2L,2L,2L)` is the single-box thermal defect
— completely independent of the outer replication volume `m`! -/
theorem lattice_shear_16cell_bound (A : Torus.Action G)
    {Z_F : ℕ → ℕ → ℕ → ℕ → ℝ} {L m : ℕ} (hL : 3 ≤ L) (hm : 1 ≤ m)
    (D : DecoratedFourAxisStep Z_F (2 * L) m) :
    let C16 := Z_F (4 * L) (4 * L) (4 * L) (4 * L) / torus A ν (4 * L) (4 * L) (4 * L) (4 * L)
    let X0 := (Torus.tori A ν).thermal (2 * L) (2 * L) (2 * L) L
    let Ψ := latticeThermalDefect (Torus.table A ν) L
    0 ≤ C16 ∧
    (Z_F (4 * m * L) (4 * m * L) (4 * m * L) (4 * m * L) /
      torus A ν (4 * m * L) (4 * m * L) (4 * m * L) (4 * m * L)) ^ (1 / (16 * (m : ℝ) ^ 4)) ≤
      (C16 * Real.exp (15 * X0)) ^ (1 / 16 : ℝ) ∧
    (C16 * Real.exp (15 * X0)) ^ (1 / 16 : ℝ) ≤
      (C16 * Real.exp (15 * Ψ)) ^ (1 / 16 : ℝ) := by
  dsimp only
  have hred := decorated_four_axis_reduction hm D
  have h4m : 2 * m * (2 * L) = 4 * m * L := by ring
  have h4 : 2 * (2 * L) = 4 * L := by ring
  rw [h4m, h4] at hred
  obtain ⟨hZFm_nn, hZF1_nn, _, hZF_root⟩ := hred
  have hZ1_pos : 0 < torus A ν (4 * L) (4 * L) (4 * L) (4 * L) := torus_pos (ν := ν) A _ _ _ _
  have hZ2_pos : 0 < torus A ν (4 * m * L) (4 * m * L) (4 * m * L) (4 * m * L) :=
    torus_pos (ν := ν) A _ _ _ _
  have hC16_nn : 0 ≤ Z_F (4 * L) (4 * L) (4 * L) (4 * L) / torus A ν (4 * L) (4 * L) (4 * L) (4 * L) :=
    div_nonneg hZF1_nn hZ1_pos.le
  obtain ⟨hext, hext_def⟩ := torus_empty_extension_fifteen_sixteenths (ν := ν) A hL hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hLHS_split :
      (Z_F (4 * m * L) (4 * m * L) (4 * m * L) (4 * m * L) /
        torus A ν (4 * m * L) (4 * m * L) (4 * m * L) (4 * m * L)) ^ (1 / (16 * (m : ℝ) ^ 4)) =
      (Z_F (4 * m * L) (4 * m * L) (4 * m * L) (4 * m * L)) ^ (1 / (16 * (m : ℝ) ^ 4)) /
      (torus A ν (4 * m * L) (4 * m * L) (4 * m * L) (4 * m * L)) ^ (1 / (16 * (m : ℝ) ^ 4)) :=
    Real.div_rpow hZFm_nn hZ2_pos.le _
  have hRHS_split :
      (Z_F (4 * L) (4 * L) (4 * L) (4 * L) / torus A ν (4 * L) (4 * L) (4 * L) (4 * L) *
        Real.exp (15 * (Torus.tori A ν).thermal (2 * L) (2 * L) (2 * L) L)) ^ (1 / 16 : ℝ) =
      ((Z_F (4 * L) (4 * L) (4 * L) (4 * L)) ^ (1 / 16 : ℝ) /
        (torus A ν (4 * L) (4 * L) (4 * L) (4 * L)) ^ (1 / 16 : ℝ)) *
        Real.exp ((15 / 16 : ℝ) * (Torus.tori A ν).thermal (2 * L) (2 * L) (2 * L) L) := by
    rw [Real.mul_rpow hC16_nn (Real.exp_pos _).le, Real.div_rpow hZF1_nn hZ1_pos.le,
      ← Real.exp_mul]
    congr 2; ring
  have hbound1 :
      (Z_F (4 * m * L) (4 * m * L) (4 * m * L) (4 * m * L) /
        torus A ν (4 * m * L) (4 * m * L) (4 * m * L) (4 * m * L)) ^ (1 / (16 * (m : ℝ) ^ 4)) ≤
      (Z_F (4 * L) (4 * L) (4 * L) (4 * L) / torus A ν (4 * L) (4 * L) (4 * L) (4 * L) *
        Real.exp (15 * (Torus.tori A ν).thermal (2 * L) (2 * L) (2 * L) L)) ^ (1 / 16 : ℝ) := by
    rw [hLHS_split, hRHS_split]
    have hZ1_rpos : 0 < (torus A ν (4 * L) (4 * L) (4 * L) (4 * L)) ^ (1 / 16 : ℝ) :=
      Real.rpow_pos_of_pos hZ1_pos _
    have hZ2_rpos : 0 < (torus A ν (4 * m * L) (4 * m * L) (4 * m * L) (4 * m * L)) ^
        (1 / (16 * (m : ℝ) ^ 4)) := Real.rpow_pos_of_pos hZ2_pos _
    calc
      (Z_F (4 * m * L) (4 * m * L) (4 * m * L) (4 * m * L)) ^ (1 / (16 * (m : ℝ) ^ 4)) /
          (torus A ν (4 * m * L) (4 * m * L) (4 * m * L) (4 * m * L)) ^ (1 / (16 * (m : ℝ) ^ 4))
          ≤ (Z_F (4 * L) (4 * L) (4 * L) (4 * L)) ^ (1 / 16 : ℝ) /
            (torus A ν (4 * m * L) (4 * m * L) (4 * m * L) (4 * m * L)) ^ (1 / (16 * (m : ℝ) ^ 4)) :=
            div_le_div_of_nonneg_right hZF_root hZ2_rpos.le
      _ = ((Z_F (4 * L) (4 * L) (4 * L) (4 * L)) ^ (1 / 16 : ℝ) /
            (torus A ν (4 * L) (4 * L) (4 * L) (4 * L)) ^ (1 / 16 : ℝ)) *
          ((torus A ν (4 * L) (4 * L) (4 * L) (4 * L)) ^ (1 / 16 : ℝ) /
            (torus A ν (4 * m * L) (4 * m * L) (4 * m * L) (4 * m * L)) ^ (1 / (16 * (m : ℝ) ^ 4))) := by
            field_simp [hZ1_rpos.ne', hZ2_rpos.ne']
      _ ≤ ((Z_F (4 * L) (4 * L) (4 * L) (4 * L)) ^ (1 / 16 : ℝ) /
            (torus A ν (4 * L) (4 * L) (4 * L) (4 * L)) ^ (1 / 16 : ℝ)) *
          Real.exp ((15 / 16 : ℝ) * (Torus.tori A ν).thermal (2 * L) (2 * L) (2 * L) L) :=
            mul_le_mul_of_nonneg_left hext (div_nonneg (Real.rpow_nonneg hZF1_nn _) hZ1_rpos.le)
  have hdef := (tori_aspect_two_defect (Torus.tori A ν) hL).2.1
  have hbound2 :
      (Z_F (4 * L) (4 * L) (4 * L) (4 * L) / torus A ν (4 * L) (4 * L) (4 * L) (4 * L) *
        Real.exp (15 * (Torus.tori A ν).thermal (2 * L) (2 * L) (2 * L) L)) ^ (1 / 16 : ℝ) ≤
      (Z_F (4 * L) (4 * L) (4 * L) (4 * L) / torus A ν (4 * L) (4 * L) (4 * L) (4 * L) *
        Real.exp (15 * latticeThermalDefect (Torus.table A ν) L)) ^ (1 / 16 : ℝ) := by
    refine Real.rpow_le_rpow (mul_nonneg hC16_nn (Real.exp_pos _).le) ?_ (by positivity)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC16_nn
  exact ⟨hC16_nn, hbound1, hbound2⟩

/-- **Birkhoff Projective Discharge of the 16-Cell Thermal Defect (Any Compact Gauge Group `G`)**:
whenever the `L`-step Wilson slab on the spatial cube `(4*L)^3` has Hilbert projective diameter
`≤ D` (`MasterAssembly.HasProjDiam`), the aspect-2 thermal defect obeys `Ψ_A(L) ≤ D` and hence
the 16-cell normalized lattice shear bound is controlled explicitly by `(C_16 * exp(15 D))^(1/16)`! -/
theorem lattice_shear_16cell_of_projDiam (A : Torus.Action G)
    {Z_F : ℕ → ℕ → ℕ → ℕ → ℝ} {L m : ℕ} (hL : 3 ≤ L) (hm : 1 ≤ m)
    (D_step : DecoratedFourAxisStep Z_F (2 * L) m)
    {D : ℝ} (hD : HasProjDiam (Torus.slab A ν (shift₃ (4 * L) (4 * L) (4 * L)) L) D) :
    latticeThermalDefect (Torus.table A ν) L ≤ D ∧
    (Z_F (4 * m * L) (4 * m * L) (4 * m * L) (4 * m * L) /
      torus A ν (4 * m * L) (4 * m * L) (4 * m * L) (4 * m * L)) ^ (1 / (16 * (m : ℝ) ^ 4)) ≤
      ((Z_F (4 * L) (4 * L) (4 * L) (4 * L) / torus A ν (4 * L) (4 * L) (4 * L) (4 * L)) *
        Real.exp (15 * D)) ^ (1 / 16 : ℝ) := by
  have h4 : 2 * (2 * L) = 4 * L := by ring
  have hD' : HasProjDiam (Torus.slab A ν (shift₃ (2 * (2 * L)) (2 * (2 * L)) (2 * (2 * L))) L) D := by
    rwa [h4]
  have hΨ : latticeThermalDefect (Torus.table A ν) L ≤ D :=
    torus_two_box_defect_le_projDiam (ν := ν) A (2 * L) (2 * L) (2 * L) (by omega) hD'
  obtain ⟨hC16_nn, h1, h2⟩ := lattice_shear_16cell_bound (ν := ν) A hL hm D_step
  refine ⟨hΨ, (h1.trans h2).trans ?_⟩
  refine Real.rpow_le_rpow (mul_nonneg hC16_nn (Real.exp_pos _).le) ?_ (by positivity)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC16_nn

/-- **Explicit All-Compact-Group Plaquette-Oscillation 16-Cell Bound**:
for ANY compact gauge group `G` and ANY `A : Torus.Action G` with plaquette oscillation
`|A.E a - A.E b| ≤ ΔE`, the `L`-step slab diameter `D_L = D_1 * tanh(D_1/4)^(L-1)`
(`D_1 = 6 * (4L)^3 * ΔE`) bounds the 16-cell lattice shear ratio directly. -/
theorem lattice_shear_16cell_of_plaquette_osc (A : Torus.Action G)
    {Z_F : ℕ → ℕ → ℕ → ℕ → ℝ} {L m : ℕ} (hL : 3 ≤ L) (hm : 1 ≤ m)
    (D_step : DecoratedFourAxisStep Z_F (2 * L) m)
    {ΔE : ℝ} (hΔE_nn : 0 ≤ ΔE) (hΔE : ∀ a b : G, |A.E a - A.E b| ≤ ΔE) :
    let D₁ := 6 * ((4 * L) ^ 3 : ℕ) * ΔE
    let D_L := D₁ * (Real.tanh (D₁ / 4)) ^ (L - 1)
    latticeThermalDefect (Torus.table A ν) L ≤ D_L ∧
    (Z_F (4 * m * L) (4 * m * L) (4 * m * L) (4 * m * L) /
      torus A ν (4 * m * L) (4 * m * L) (4 * m * L) (4 * m * L)) ^ (1 / (16 * (m : ℝ) ^ 4)) ≤
      ((Z_F (4 * L) (4 * L) (4 * L) (4 * L) / torus A ν (4 * L) (4 * L) (4 * L) (4 * L)) *
        Real.exp (15 * D_L)) ^ (1 / 16 : ℝ) := by
  dsimp only
  have hcard : (Fintype.card (Cube (4 * L) (4 * L) (4 * L)) : ℝ) = ((4 * L) ^ 3 : ℕ) := by
    simp only [Cube, Fintype.card_prod, Fintype.card_fin]
    push_cast; ring
  have hslab := torus_slab_projDiam (ν := ν) A (shift₃ (4 * L) (4 * L) (4 * L)) hΔE_nn hΔE L
  rw [hcard] at hslab
  exact lattice_shear_16cell_of_projDiam (ν := ν) A hL hm D_step hslab

end CompactGaugeGroup

/-! ## 4. Infinite-dimensional opposite-slab cut-action ratio bound (`shear.md` §8 eq. (22)) -/

section OppositeSlabCut

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {K : X → X → ℝ}

/-- Operator norm bound for the `t`-step transfer operator on `Lp ℝ 2 μ` in terms of
its top eigenvalue `R.top` from `Torus.Resolution`. -/
theorem resolution_op_chain_opNorm_le {hc : Regular₂ K} (R : Resolution μ K hc)
    (sym : ∀ x y, K x y = K y x) {t : ℕ} (ht : 1 ≤ t) :
    ‖op μ (iter_cont (μ := μ) hc (t - 1))‖ ≤ R.top ^ t := by
  have ht_pos : 0 < t := by omega
  have htop_nn : 0 ≤ R.top ^ t := pow_nonneg R.pos.le t
  refine ContinuousLinearMap.opNorm_le_bound _ htop_nn fun f => ?_
  have hsq : ‖op μ (iter_cont (μ := μ) hc (t - 1)) f‖ ^ 2 ≤ (R.top ^ t * ‖f‖) ^ 2 := by
    have hparse_Tf := R.b.hasSum_norm_inner_sq (op μ (iter_cont (μ := μ) hc (t - 1)) f)
    have hparse_f := (R.b.hasSum_norm_inner_sq f).mul_left ((R.top ^ 2) ^ t)
    have hle : ‖op μ (iter_cont (μ := μ) hc (t - 1)) f‖ ^ 2 ≤ (R.top ^ 2) ^ t * ‖f‖ ^ 2 := by
      refine hasSum_le (fun i => ?_) hparse_Tf hparse_f
      have hsym_t : ⟪op μ (iter_cont (μ := μ) hc (t - 1)) (R.b i), f⟫ =
          ⟪R.b i, op μ (iter_cont (μ := μ) hc (t - 1)) f⟫ :=
        op_symm (iter_cont (μ := μ) hc (t - 1)) (iter_sym (μ := μ) hc sym (t - 1)) (R.b i) f
      have hpow_i : op μ (iter_cont (μ := μ) hc (t - 1)) (R.b i) = R.l i ^ t • R.b i := by
        simpa [Nat.sub_add_cancel ht] using op_power (μ := μ) hc R.eig (t - 1) i
      change ‖⟪R.b i, op μ (iter_cont (μ := μ) hc (t - 1)) f⟫‖ ^ 2 ≤
        (R.top ^ 2) ^ t * ‖⟪R.b i, f⟫‖ ^ 2
      rw [← hsym_t, hpow_i, real_inner_smul_left, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_mul, mul_pow, sq_abs, sq_abs, ← pow_mul, mul_comm t 2, pow_mul]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (sq_nonneg _) (R.bound i) t) (sq_nonneg _)
    have hrw : (R.top ^ 2) ^ t * ‖f‖ ^ 2 = (R.top ^ t * ‖f‖) ^ 2 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 t]
    rwa [hrw] at hle
  exact le_of_sq_le_sq hsq (mul_nonneg htop_nn (norm_nonneg f))

/-- **Infinite-Dimensional Opposite-Slab Cut-Action Ratio Inequality (`shear.md` §8 eq. (22))**:
for ANY `R : Resolution μ K hc` of a continuous symmetric kernel `K`, ANY `t ≥ 1`, and ANY
variational boundary cut state `w : Lp ℝ 2 μ` with `0 < ⟪w, T^t w⟫`,
`hs μ (chain μ K t) / (R.top^2)^t ≤ hs μ (chain μ K t) * ‖w‖^4 / ⟪w, T^t w⟫^2`. -/
theorem resolution_opposite_slab_cut_ratio {hc : Regular₂ K} (R : Resolution μ K hc)
    (sym : ∀ x y, K x y = K y x) {t : ℕ} (ht : 1 ≤ t)
    (w : Lp ℝ 2 μ) (hw : 0 < ⟪w, op μ (iter_cont (μ := μ) hc (t - 1)) w⟫) :
    hs μ (chain μ K t) / (R.top ^ 2) ^ t ≤
      hs μ (chain μ K t) * ‖w‖ ^ 4 / ⟪w, op μ (iter_cont (μ := μ) hc (t - 1)) w⟫ ^ 2 := by
  let B := op μ (iter_cont (μ := μ) hc (t - 1))
  have hB_le : ‖B‖ ≤ R.top ^ t := resolution_op_chain_opNorm_le R sym ht
  have hB_pos : 0 < ‖B‖ := by
    by_contra! hle
    have h0 : ‖B‖ = 0 := le_antisymm hle (norm_nonneg B)
    have h1 : ⟪w, B w⟫ ≤ ‖B‖ * ‖w‖ ^ 2 := by
      calc
        ⟪w, B w⟫ ≤ |⟪w, B w⟫| := le_abs_self _
        _ ≤ ‖w‖ * ‖B w‖ := abs_real_inner_le_norm w (B w)
        _ ≤ ‖w‖ * (‖B‖ * ‖w‖) := mul_le_mul_of_nonneg_left (B.le_opNorm w) (norm_nonneg w)
        _ = ‖B‖ * ‖w‖ ^ 2 := by ring
    rw [h0, zero_mul] at h1
    linarith
  have hsq_le : ‖B‖ ^ 2 ≤ (R.top ^ 2) ^ t := by
    have h1 := pow_le_pow_left₀ (norm_nonneg B) hB_le 2
    rw [← pow_mul, mul_comm t 2, pow_mul] at h1
    exact h1
  have hstep1 : hs μ (chain μ K t) / (R.top ^ 2) ^ t ≤ hs μ (chain μ K t) / ‖B‖ ^ 2 :=
    div_le_div_of_nonneg_left (hs_nonneg (μ := μ) _) (sq_pos_of_pos hB_pos) hsq_le
  exact hstep1.trans (rank_one_cut_ratio_ge B w (hs_nonneg (μ := μ) _) hw)

end OppositeSlabCut

section GaugeOppositeSlab

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]

/-- **Full Compact-Group Opposite-Slab 16-Cell Bound (`shear.md` §8 eq. (22))**:
for EVERY compact gauge group `G`, EVERY `A : Torus.Action G`, EVERY `L ≥ 3`, `m ≥ 1`,
ANY signed 4D observable `Z_F` with `DecoratedFourAxisStep Z_F (2 * L) m`, and ANY
variational boundary cut state `w : Lp ℝ 2 (spaceLaw ν (2*L) (2*L) (2*L))` with
`0 < ⟪w, T_{4L}^L w⟫`:
$$\left(\frac{Z_F((4mL)^4)}{\operatorname{torus}\ A\ \nu\ (4mL)^4}\right)^{\frac{1}{16 m^4}}
  \le \Bigl(C_{16}(L) \cdot R_{\mathrm{cut}}(w)^{15}\Bigr)^{1/16},$$
where `R_cut(w) = torus(4L,4L,4L,2L) * ‖w‖^4 / ⟪w, T_{4L}^L w⟫^2`.
Note that `R_cut(w)` is an explicit ratio of positive gauge integrals requiring ZERO
knowledge of the vacuum state or top eigenvalue! -/
theorem lattice_shear_16cell_opposite_slab_bound (A : Torus.Action G)
    {Z_F : ℕ → ℕ → ℕ → ℕ → ℝ} {L m : ℕ} (hL : 3 ≤ L) (hm : 1 ≤ m)
    (D_step : DecoratedFourAxisStep Z_F (2 * L) m)
    (w : Lp ℝ 2 (spaceLaw ν (2 * L) (2 * L) (2 * L)))
    (hw : 0 < ⟪w, op (spaceLaw ν (2 * L) (2 * L) (2 * L))
      (iter_cont (μ := spaceLaw ν (2 * L) (2 * L) (2 * L))
        (kern_cont (ν := ν) A (shift₃ (2 * (2 * L)) (2 * (2 * L)) (2 * (2 * L)))) (L - 1)) w⟫) :
    let C16 := Z_F (4 * L) (4 * L) (4 * L) (4 * L) / torus A ν (4 * L) (4 * L) (4 * L) (4 * L)
    let R_cut := torus A ν (4 * L) (4 * L) (4 * L) (2 * L) * ‖w‖ ^ 4 /
      ⟪w, op (spaceLaw ν (2 * L) (2 * L) (2 * L))
        (iter_cont (μ := spaceLaw ν (2 * L) (2 * L) (2 * L))
          (kern_cont (ν := ν) A (shift₃ (2 * (2 * L)) (2 * (2 * L)) (2 * (2 * L)))) (L - 1)) w⟫ ^ 2
    Real.exp ((Torus.tori A ν).thermal (2 * L) (2 * L) (2 * L) L) ≤ R_cut ∧
    (Z_F (4 * m * L) (4 * m * L) (4 * m * L) (4 * m * L) /
      torus A ν (4 * m * L) (4 * m * L) (4 * m * L) (4 * m * L)) ^ (1 / (16 * (m : ℝ) ^ 4)) ≤
      (C16 * R_cut ^ 15) ^ (1 / 16 : ℝ) := by
  dsimp only
  have hL_pos : 0 < L := by omega
  have h4 : 2 * (2 * L) = 4 * L := by ring
  have hhs_eq : hs (spaceLaw ν (2 * L) (2 * L) (2 * L))
      (chain (spaceLaw ν (2 * L) (2 * L) (2 * L)) (boxStep A ν (2 * L) (2 * L) (2 * L)) L) =
      torus A ν (4 * L) (4 * L) (4 * L) (2 * L) := by
    have h := part_hs (ν := ν) A (shift₃ (2 * (2 * L)) (2 * (2 * L)) (2 * (2 * L))) hL_pos
    rw [← torus_cyl A (2 * (2 * L)) (2 * (2 * L)) (2 * (2 * L)) (2 * L)] at h
    conv at h => lhs; rw [h4]
    exact h.symm
  have hexp_eq : Real.exp ((Torus.tori A ν).thermal (2 * L) (2 * L) (2 * L) L) =
      hs (spaceLaw ν (2 * L) (2 * L) (2 * L))
        (chain (spaceLaw ν (2 * L) (2 * L) (2 * L)) (boxStep A ν (2 * L) (2 * L) (2 * L)) L) /
        ((Torus.resolution A ν (2 * L) (2 * L) (2 * L)).top ^ 2) ^ L :=
    table_exp (ν := ν) A (2 * L) (2 * L) (2 * L) hL_pos
  have hcut := resolution_opposite_slab_cut_ratio
    (R := Torus.resolution A ν (2 * L) (2 * L) (2 * L))
    (kern_sym (ν := ν) A _) (by omega : 1 ≤ L) w hw
  rw [← hexp_eq, hhs_eq] at hcut
  obtain ⟨hC16_nn, hbound, _⟩ := lattice_shear_16cell_bound (ν := ν) A hL hm D_step
  refine ⟨hcut, hbound.trans ?_⟩
  refine Real.rpow_le_rpow (mul_nonneg hC16_nn (Real.exp_pos _).le) ?_ (by positivity)
  have hexp15 : Real.exp (15 * (Torus.tori A ν).thermal (2 * L) (2 * L) (2 * L) L) =
      (Real.exp ((Torus.tori A ν).thermal (2 * L) (2 * L) (2 * L) L)) ^ 15 := by
    rw [← Real.exp_natCast_mul]; norm_num
  rw [hexp15]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.exp_pos _).le hcut 15) hC16_nn

end GaugeOppositeSlab

/-! ## 5. Direct lattice 16-cell → `Axis.Periodic` → `Axis.SmallMean` → `Final.from_shear` -/

/-- **Volume-Independent 16-Cell Prefix Mean Discharges `Axis.CutoffMean` & `Axis.SmallMean`**:
if for each scale `j`, `P j : Axis.Periodic (W j) (f j)` links the continuum shear operator
`W j` to the lattice cutoff quantity `f j (r, m_cut)` (`r` = outer volume replication,
`m_cut` = mesh index), and `f j (r, m_cut) ≤ D_lat j m_cut` uniformly in large `r` for a
volume-independent single-box upper bound `D_lat j m_cut` (such as `(C_16 * exp(15 Ψ))^(1/16)`),
then a cofinal small prefix average of `D_lat` forces `Axis.CutoffMean f` and
`Axis.SmallMean (fun j => ‖W j‖)`. -/
theorem lattice_16cell_cutoffMean_to_smallMean
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : ℕ → E →L[ℝ] E} {f : ℕ → ℕ × ℕ → ℝ} {D_lat : ℕ → ℕ → ℝ}
    (P : ∀ j, Axis.Periodic (W j) (f j))
    (hdom : ∀ j, ∀ᶠ r in atTop, ∀ᶠ m_cut in atTop, f j (r, m_cut) ≤ D_lat j m_cut)
    (hmean : ∃ᶠ n : ℕ in atTop, ∃ᶠ m_cut : ℕ in atTop,
      ∑ j ∈ Finset.range n, D_lat j m_cut ≤ (n : ℝ) / 10 ^ 25) :
    Axis.CutoffMean f ∧ Axis.SmallMean (fun j => ‖W j‖) := by
  have hcm : Axis.CutoffMean f := by
    unfold Axis.CutoffMean
    refine hmean.mono fun n hn => ?_
    have hall : ∀ᶠ r in atTop, ∀ j ∈ Finset.range n, ∀ᶠ m_cut in atTop,
        f j (r, m_cut) ≤ D_lat j m_cut :=
      (Filter.eventually_all_finset (Finset.range n)).mpr fun j _ => hdom j
    refine hall.frequently.mono fun r hr => ?_
    have hall_m : ∀ᶠ m_cut in atTop, ∀ j ∈ Finset.range n, f j (r, m_cut) ≤ D_lat j m_cut :=
      (Filter.eventually_all_finset (Finset.range n)).mpr hr
    refine (hn.and_eventually hall_m).mono fun m_cut hm => ?_
    exact (Finset.sum_le_sum fun j hj => hm.2 j hj).trans hm.1
  exact ⟨hcm, Axis.cutoff_mean P (fun _ => le_rfl) hcm⟩

/-- **End-to-End Compact-Group Lattice 16-Cell → Continuum Mass Gap (`Final.from_shear`)**:
combines `lattice_shear_16cell_bound` (for arbitrary compact gauge group `G`, with arbitrary
running lattice actions `A m_cut : Torus.Action G`) with `Axis.Periodic` and `Final.from_shear`:
if at each mesh `m_cut` and scale `j`, the decorated 4D lattice shear `Z_F j m_cut` admits
4-axis symmetric transfer kernels at block size `2 * L j m_cut` (`L ≥ 3`), matches `F.K j`
via `Axis.Periodic`, and the volume-independent single-box 16-cell upper bound
`D_lat j m_cut = (C_16(j, m_cut) * exp(15 * Ψ(j, m_cut)))^(1/16)` has cofinal prefix average
`≤ 1 / 10^25`, then `Final.from_shear` produces a unique positive continuum mass gap
`∃! m, Final.AtMass Q m`! -/
theorem mass_gap_of_lattice_16cell_shear
    {g : Gauge} {R : Reference g} (Q : Theory R)
    (F : AxisContinuum.Family Q)
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
    (A : ℕ → Torus.Action G)
    (L : ℕ → ℕ → ℕ)
    (hL : ∀ j m_cut, 3 ≤ L j m_cut)
    (Z_F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ)
    (hD : ∀ j r m_cut, 1 ≤ r → DecoratedFourAxisStep (Z_F j m_cut) (2 * L j m_cut) r)
    (hP : ∀ j, Axis.Periodic (F.K j) (fun q : ℕ × ℕ =>
      (Z_F j q.2 (4 * q.1 * L j q.2) (4 * q.1 * L j q.2) (4 * q.1 * L j q.2) (4 * q.1 * L j q.2) /
        torus (A q.2) ν (4 * q.1 * L j q.2) (4 * q.1 * L j q.2) (4 * q.1 * L j q.2)
          (4 * q.1 * L j q.2)) ^ (1 / (16 * (q.1 : ℝ) ^ 4))))
    (hmean : ∃ᶠ n : ℕ in atTop, ∃ᶠ m_cut : ℕ in atTop,
      ∑ j ∈ Finset.range n,
        ((Z_F j m_cut (4 * L j m_cut) (4 * L j m_cut) (4 * L j m_cut) (4 * L j m_cut) /
          torus (A m_cut) ν (4 * L j m_cut) (4 * L j m_cut) (4 * L j m_cut) (4 * L j m_cut)) *
          Real.exp (15 * latticeThermalDefect (Torus.table (A m_cut) ν) (L j m_cut))) ^ (1 / 16 : ℝ)
        ≤ (n : ℝ) / 10 ^ 25) :
    (∃ᶠ j : ℕ in atTop, ∃ m : ℝ, Final.AtMass Q m ∧ F.s₀ / 2 ^ j / 2 ≤ m) ∧
    (∃! m : ℝ, Final.AtMass Q m) := by
  let f : ℕ → ℕ × ℕ → ℝ := fun j q =>
    (Z_F j q.2 (4 * q.1 * L j q.2) (4 * q.1 * L j q.2) (4 * q.1 * L j q.2) (4 * q.1 * L j q.2) /
      torus (A q.2) ν (4 * q.1 * L j q.2) (4 * q.1 * L j q.2) (4 * q.1 * L j q.2)
        (4 * q.1 * L j q.2)) ^ (1 / (16 * (q.1 : ℝ) ^ 4))
  let D_lat : ℕ → ℕ → ℝ := fun j m_cut =>
    ((Z_F j m_cut (4 * L j m_cut) (4 * L j m_cut) (4 * L j m_cut) (4 * L j m_cut) /
      torus (A m_cut) ν (4 * L j m_cut) (4 * L j m_cut) (4 * L j m_cut) (4 * L j m_cut)) *
      Real.exp (15 * latticeThermalDefect (Torus.table (A m_cut) ν) (L j m_cut))) ^ (1 / 16 : ℝ)
  have hdom : ∀ j, ∀ᶠ r in atTop, ∀ᶠ m_cut in atTop, f j (r, m_cut) ≤ D_lat j m_cut := by
    intro j
    filter_upwards [eventually_ge_atTop 1] with r hr
    filter_upwards with m_cut
    obtain ⟨_, h1, h2⟩ := lattice_shear_16cell_bound (ν := ν) (A m_cut)
      (hL j m_cut) hr (hD j r m_cut hr)
    exact h1.trans h2
  have hsm := (lattice_16cell_cutoffMean_to_smallMean hP hdom hmean).2
  have hseen : ∀ j, ∀ x y : Q.H, ‖x‖ = 1 → ‖y‖ = 1 →
      ∃ a : ℕ → ℝ, SelfRotor.Seen a ⟪y, F.K j x⟫ ∧ ∃ᶠ n in atTop, |a n| ≤ ‖F.K j‖ :=
    fun j => seen_of_opNorm_le (le_refl ‖F.K j‖)
  have hfreq := Final.from_shear Q F (fun j => norm_nonneg (F.K j)) hseen hsm
  refine ⟨hfreq, ?_⟩
  obtain ⟨_, m, hm, _⟩ := hfreq.exists
  exact (Final.unique_mass Q).mp (Q.massive_iff.mpr
    ⟨m, Q.sector.gap_iff_open.mpr ⟨hm.1, hm.2.1⟩⟩)

end YMMassGap.RotationShear
