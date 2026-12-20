module

public import ym_mass_gap.continuum_bridge.energy_projection
public import ym_mass_gap.continuum_bridge.os_input
public import ym_mass_gap.opposite.transfer

/-! Use one and the same energy measure in the Euclidean, opposite-slice
and sharp mass statements. The finite-box calibration and convergence to
the specified theory remain physical inputs. -/
@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology
open YMMassGap.ContinuumTarget
open YMMassGap.QuantumRigidity.StrippedContinuumCore

namespace YMMassGap.ContinuumBridge.Energy

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (S : Sector H)

theorem laplace (x : H) {t : ℝ} (ht : 0 ≤ t) :
    (inner ℂ x (S.T t x)).re = ∫ E, Real.exp (-t * E) ∂law S x := by
  rw [S.laplace x ht, law, integral_map (measurable_pi_apply 0).aemeasurable (by fun_prop)]
  simp only [neg_mul, mul_comm t]

/-- Every candidate projection with the same Euclidean diagonal agrees
on all Borel sets, including atoms. -/
theorem unique (P : PreHamiltonianPVM H)
    (matchT : ∀ x t, 0 ≤ t → (inner ℂ x (S.T t x)).re =
      ∫ E, Real.exp (-t * E) ∂P.law x) {A : Set ℝ} (ha : MeasurableSet A) :
    proj S A = P.proj A := by
  refine ContinuousLinearMap.coe_injective ((ext_inner_map _ _).mp fun x => ?_)
  have he : law S x = P.law x := energy_law_eq_of_euclidean S P (matchT x)
  change inner ℂ (proj S A x) x = inner ℂ (P.proj A x) x
  rw [← inner_conj_symm, ← inner_conj_symm (P.proj A x) x, ← diag S ha,
    ← P.diag_identity ha, he]

/-- Retain the supplied Euclidean rotation action. All time, spectral
and clustering fields are determined by the sector. -/
def euclidean (R : SO4 → H ≃ₗᵢ[ℂ] H)
    (rid : ∀ x, R SO4.id x = x) (mul : ∀ a b x, R (a.mul b) x = R a (R b x))
    (cont : ∀ x, Continuous (fun a => R a x)) (vac : ∀ a, R a S.Ω = S.Ω) :
    OSEuclideanData where
  ℋ := H
  Ω := S.Ω
  unit := S.unit
  T_E := S.T
  t_zero := S.t_zero
  t_add := S.t_add
  t_cont := S.t_cont
  t_vac := S.t_vac
  t_symm := S.t_symm
  t_pos := S.nonneg
  clustering x := by
    have h := tendsto_laplace_atTop_atom_zero (μ := law S x) (energy_marginal_nonneg S x)
    rw [show (law S x).real {0} = _ from (hamiltonian S).vac_kernel x] at h
    exact h.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht => (laplace S x ht).symm)
  R_E := R
  r_id := rid
  r_mul := mul
  r_cont := cont
  r_vac := vac
  ham := (hamiltonian S).toPreHamiltonianPVM
  ham_laplace := laplace S
  U := S.U
  u_zero := S.u_zero
  u_add := S.u_add
  u_cont := S.u_cont
  u_vac := S.u_vac
  jointLaw := S.law
  joint_finite := S.finite
  joint_cone := S.cone
  joint_fourier := S.fourier
  wick_laplace := S.laplace

variable {g : Gauge} {R : Reference g} (Q : Theory R)

/-- The cyclic family consists just of compactly smeared words. -/
def core : StrippedSpectralCore where
  H := Q.H
  Ω := Q.sector.Ω
  unitVac := Q.sector.unit
  cyclicSet := AxisContinuum.compactStates Q.fields
  cyclicDense := AxisContinuum.total Q.fields
  proj := proj Q.sector
  proj_empty := ((hamiltonian Q.sector).proj_eq_zero_iff_forall MeasurableSet.empty).mpr
    (fun _ => measure_empty)
  proj_selfAdjoint := (hamiltonian Q.sector).proj_selfAdjoint
  proj_idem := fun {_} h => by
    simpa only [inter_self, hamiltonian] using (hamiltonian Q.sector).proj_inter h h
  proj_mono := fun {_ _} hs ht h x => by
    rw [← diag Q.sector hs, ← diag Q.sector ht, Complex.ofReal_re, Complex.ofReal_re]
    exact measureReal_mono h
  diagMeasure := law Q.sector
  diag_finite := finite Q.sector
  diag_nonneg := energy_marginal_nonneg Q.sector
  diag_identity := diag Q.sector

/-- No additional nontriviality witness is needed for the sharp edge. -/
theorem core_mass {δ : ℝ} (hd : 0 < δ) :
    (core Q).proj (Ioo 0 δ) = 0 ↔ ∃ m : ℝ, Final.AtMass Q m ∧ δ ≤ m := by
  change proj Q.sector (Ioo 0 δ) = 0 ↔ _
  rw [← gap_iff Q.sector hd]
  refine ⟨Final.lower_bound Q, ?_⟩
  rintro ⟨m,hm,h⟩
  refine ⟨hd, fun x => measure_mono_null ?_ (hm.2.1 x)⟩
  exact fun _ hp => ⟨hp.1, hp.2.trans_le h⟩

open YMMassGap.Opposite in
/-- On a theory matched to the SU(2) opposite-slice measurements, the
angular calibration yields a bound on the actual sharp mass. -/
theorem opposite_mass {A : ℕ} {D : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (a : 0 < A)
    (cal : Recurrent (fun p k => 2000 ≤ A*D k ∧ PassAngles (b p k) (A*D k)))
    (link : Moments.Matches (core Q) A D (Moments.wilson b)) :
    ∃ m : ℝ, Final.AtMass Q m ∧ Real.log 5 / (2*(A:ℝ)) ≤ m := by
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 5)
  exact (core_mass Q (by positivity)).mp (Moments.transfer a (Moments.ready_recurrent cal) link)

end YMMassGap.ContinuumBridge.Energy
