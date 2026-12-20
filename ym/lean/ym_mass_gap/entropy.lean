module

public import ym_mass_gap.torus.entropy
public import ym_mass_gap.master_assembly.su2_faithful_calibration
public import ym_mass_gap.entropy.adjoint
public import ym_mass_gap.entropy.singlet
public import ym_mass_gap.entropy.point

/-! The fundamental Wilson action and the transverse link force on symmetric tori. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real
open YMMassGap.StripResponse YMMassGap.ThermalBridge.Wilson
open YMMassGap.MasterAssembly.SU2Faithful YMMassGap.MasterAssembly.SU2SchwingerDyson
namespace YMMassGap.Torus

theorem su2_mean_energy {n : ℕ} (hn : 3 ≤ n) (b : ℝ) :
    meanEnergy (su2 1) su2Haar n b = 6 * sites4 n n n n * (1 - mean (2*n) b) := by
  have nz : NeZero (2*n) := ⟨by omega⟩
  have e (x : ℝ) : (su2 1).at x = su2 x := by
    simp [Action.at, Action.along, Action.none, su2]
  have eq : (fun x => log (torus ((su2 1).at x) su2Haar (2*n) (2*n) (2*n) (2*n))) =
      fun x => free (2*n) x - 6*x*((2*n:ℕ):ℝ)^4 := by
    funext x
    rw [e,torus_wilson,free,dite_eq_left nz]
  have d := log_torus_deriv (ν := su2Haar) (su2 1) n b
  rw [eq] at d
  have g := d.unique ((free_deriv (2*n) b).sub
    (((hasDerivAt_id' b).const_mul 6).mul_const (((2*n:ℕ):ℝ)^4)))
  unfold sites4
  push_cast at g ⊢
  linarith only [g]

/-- At sufficiently weak coupling the mean plaquette deficit is of order
1/b, uniformly over even sides 2n with log b ≤ n. -/
theorem wilson_energy_window :
    ∃ B > 0, ∃ c > 0, ∃ C > 0, ∀ n : ℕ, 3 ≤ n → ∀ b : ℝ, B ≤ b → log b ≤ n →
      c ≤ b*(1 - mean (2*n) b) ∧ b*(1 - mean (2*n) b) ≤ C := by
  obtain ⟨H⟩ := su2_sized
  obtain ⟨B,hB,c,hc,C,hC,h⟩ := H.energy_window
  refine ⟨B,hB,c/6,by positivity,C/6,by positivity,fun n hn b hb size => ?_⟩
  have v : 0 < sites4 n n n n := by
    have np : 0 < n := by omega
    unfold sites4
    positivity
  have g := h n hn b hb size
  rw [su2_mean_energy hn] at g
  constructor <;> apply le_of_mul_le_mul_left _ v <;> linarith only [g.1,g.2]

/-- The leading transverse force cancels between any two allowed volumes.
The next order still needs a finite-size estimate. -/
theorem wilson_force_window :
    ∃ B > 0, ∃ c > 0, ∃ C > 0, ∀ n : ℕ, 3 ≤ n → ∀ b : ℝ, B ≤ b → log b ≤ n →
      let residual := b*(18 - b*meanTransverseFluct4 (2*n) b)
      c ≤ residual ∧ residual ≤ C := by
  obtain ⟨B,hB,c,hc,C,hC,h⟩ := wilson_energy_window
  refine ⟨B,hB,18*c,by positivity,18*C,by positivity,fun n hn b hb size => ?_⟩
  obtain ⟨lo,hi⟩ := h n hn b hb size
  have eq := su2_4d_mean_eq_transverse (show 2 ≤ 2*n by omega) b
  dsimp only
  rw [← eq]
  constructor <;> linarith only [lo,hi]

end YMMassGap.Torus
