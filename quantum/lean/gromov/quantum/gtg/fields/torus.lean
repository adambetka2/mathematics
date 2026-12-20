module

public import gromov.quantum.gtg.fields.spectral
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Topology NNReal ENNReal
open Set Real MeasureTheory Filter
namespace Gromov.Quantum.GTG.Fields.Torus

-- The circle has total length one, as in the Fourier basis below.
attribute [local instance] instMeasureSpaceUnitAddCircle

variable {d : Type*} [Fintype d]

/-- Square-integrable complex fields on a flat unit torus of any finite dimension. -/
abbrev State (d : Type*) [Fintype d] := Lp ℂ 2 (volume : Measure (UnitAddTorus d))

/-- Symbol of mass squared minus the Laplacian. -/
def symbol (m : ℝ) (n : d → ℤ) : ℝ := m^2 + ∑ i, (2*π*n i)^2

theorem symbol_ge (m : ℝ) (n : d → ℤ) : m^2 ≤ symbol m n :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The symbol is not bounded above, so the generator is an unbounded operator. -/
theorem symbol_large [Nonempty d] [DecidableEq d] (m C : ℝ) : ∃ n : d → ℤ, C < symbol m n := by
  obtain ⟨i⟩ := ‹Nonempty d›
  obtain ⟨k,hk⟩ := exists_nat_gt |C|
  refine ⟨Pi.single i (k:ℤ),?_⟩
  have h1 : (2*π*((Pi.single i (k:ℤ) : d → ℤ) i : ℝ))^2 ≤ ∑ j, (2*π*((Pi.single i (k:ℤ) : d → ℤ) j : ℝ))^2 :=
    Finset.single_le_sum (f := fun j => (2*π*((Pi.single i (k:ℤ) : d → ℤ) j : ℝ))^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [Pi.single_eq_same] at h1
  have h2 : (k:ℝ) ≤ (2*π*((k:ℤ):ℝ))^2 := by
    push_cast
    have hk1 : (k:ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast Nat.le_self_pow two_ne_zero k
    have hp : 1 ≤ (2*π)^2 := by nlinarith only [pi_gt_three]
    rw [mul_pow]
    nlinarith only [hk1,hp,sq_nonneg (k:ℝ)]
  unfold symbol
  linarith [le_abs_self C, sq_nonneg m]

def chart : State d ≃ₗᵢ[ℝ] Modes (d → ℤ) where
  toLinearEquiv := (UnitAddTorus.mFourierBasis (d := d)).repr.toLinearEquiv.restrictScalars ℝ
  norm_map' x := (UnitAddTorus.mFourierBasis (d := d)).repr.norm_map x

theorem chart_apply (x : State d) (n : d → ℤ) : chart x n = UnitAddTorus.mFourierCoeff x n :=
  UnitAddTorus.mFourierBasis_repr x n

/-- Massive heat evolution on square-integrable fields. -/
def heat (m : ℝ) : Linear (State d) := (diagonal (symbol m) (symbol_ge m)).transport chart

def coefficient (n : d → ℤ) : State d →L[ℝ] ℂ :=
  (lp.evalCLM ℝ (fun _ : d → ℤ => ℂ) 2 n).comp ((chart (d := d)).toContinuousLinearEquiv : State d →L[ℝ] Modes (d → ℤ))

theorem coefficient_apply (n : d → ℤ) (x : State d) :
    coefficient n x = UnitAddTorus.mFourierCoeff x n := chart_apply x n

theorem heat_coefficient (m : ℝ) (n : d → ℤ) (t : ℝ) (ht : 0 ≤ t) (x : State d) :
    coefficient n ((heat m).map t x) = exp (-symbol m n*t) • coefficient n x := by
  have h : chart ((heat m).map t x) = dampMap (symbol m) (symbol_ge m) t (chart x) := by
    change chart (chart.symm (dampMap (symbol m) (symbol_ge m) t (chart x))) = _
    rw [chart.apply_symm_apply]
  change chart ((heat m).map t x) n = _
  rw [h, dampMap_apply, damp, max_eq_left ht, Complex.real_smul]
  rfl

/-- One coordinate derivative multiplies a plane wave by 2πi n_i. Applying it twice
in each coordinate gives the eigenvalue of minus the Laplacian used in the symbol. -/
theorem plane_wave [DecidableEq d] (n : d → ℤ) (x : d → ℝ) (i : d) (s : ℝ) :
    HasDerivAt (fun r : ℝ => UnitAddTorus.mFourier n (fun j => (Function.update x i r j : UnitAddCircle)))
      (2*π*Complex.I*n i *
        UnitAddTorus.mFourier n (fun j => (Function.update x i s j : UnitAddCircle))) s := by
  have split (r : ℝ) : UnitAddTorus.mFourier n (fun j => (Function.update x i r j : UnitAddCircle)) =
      AddCircle.fourier (n i) (r : UnitAddCircle) *
        ∏ j ∈ Finset.univ.erase i, AddCircle.fourier (n j) (x j : UnitAddCircle) := by
    change ∏ j, AddCircle.fourier (n j) (Function.update x i r j : UnitAddCircle) = _
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [split s]
  refine HasDerivAt.congr_of_eventuallyEq ?_ (Eventually.of_forall split)
  have h := (AddCircle.hasDerivAt_fourier 1 (n i) s).mul_const
    (∏ j ∈ Finset.univ.erase i, AddCircle.fourier (n j) (x j : UnitAddCircle))
  refine h.congr_deriv ?_
  rw [Complex.ofReal_one, div_one]
  ring

/-- Global weak evolution for every square-integrable datum and every globally
Lipschitz reaction, in any dimension. The equation in each Fourier mode is the
weak form of u_t = Δu - m²u + f(u). Cubic reactions are outside this class. -/
theorem evolve (m : ℝ) {f : ℂ → ℂ} {K : ℝ≥0} (hf : LipschitzWith K f) (h0 : f 0 = 0)
    (a : State d) : ∃ u : ℝ → State d, Mild (heat m) (hf.compLp h0) a u ∧
      (∀ v, Mild (heat m) (hf.compLp h0) a v → ∀ t, 0 ≤ t → v t = u t) ∧
      (∀ t, 0 ≤ t → ‖u t‖ ≤ exp ((K-m^2)*t) * ‖a‖) ∧
      ∀ (n : d → ℤ) (t : ℝ), 0 < t →
        HasDerivAt (fun s => UnitAddTorus.mFourierCoeff (u s) n)
          (-symbol m n • UnitAddTorus.mFourierCoeff (u t) n +
            UnitAddTorus.mFourierCoeff (fun x => f (u t x)) n) t := by
  have lip : LipschitzWith K (hf.compLp h0 : State d → State d) := hf.lipschitzWith_compLp h0
  obtain ⟨u,hu⟩ := exists_mild (heat m) lip a
  refine ⟨u,hu,fun v hv t ht => unique lip hv hu ht,
    fun t ht => decay lip (hf.compLp_zero h0) hu ht,?_⟩
  intro n t ht
  have h := weak lip.continuous hu (coefficient n) (r := symbol m n)
    (fun s hs x => heat_coefficient m n s hs x) ht
  simp only [coefficient_apply] at h
  refine h.congr_deriv ?_
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_compLp h0 (u t)] with x hx
  rw [hx]
  rfl

end Gromov.Quantum.GTG.Fields.Torus
