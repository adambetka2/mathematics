module
public import wave3.center_symmetry.lattice
public import Mathlib.MeasureTheory.Measure.Prokhorov
@[expose] public section
noncomputable section
namespace Wave3.Center
open YMMassGap YMMassGap.Strings MeasureTheory Filter Topology
abbrev Law := ProbabilityMeasure ConfigZ4
abbrev Obs := ConfigZ4 → ℝ
def mean (μ : Law) (f : Obs) : ℝ := ∫ U, f U ∂μ

def shift (t : ℕ) (U : ConfigZ4) : ConfigZ4 := fun l =>
  U ((l.1.1,l.1.2.1,l.1.2.2.1,time l+t),l.2)

def minus : SU2 := ⟨![-1,0,0,0],by norm_num⟩
def flip (U : ConfigZ4) : ConfigZ4 := fun l =>
  if l.2 = 3 ∧ time l = 0 then minus * U l else U l

/-- Feller finite-volume resampling kernels on a slab. The kernels
fix the exterior, are consistent on nested boxes and use no data
outside the slab to resample a slab observable. -/
structure Spec (N : ℕ) where
  K : ℕ → ConfigZ4 → Law
  cont : ∀ R, Continuous (K R)
  fixed : ∀ R U (f : Obs), Continuous f → Exterior 0 N R f → mean (K R U) f = f U
  tower : ∀ r R, r ≤ R → ∀ U (f : Obs), Continuous f →
    mean (K R U) (fun W => mean (K r W) f) = mean (K R U) f
  localize : ∀ R (f : Obs), Continuous f → Local 0 N f →
    Local 0 N (fun W => mean (K R W) f)

variable {N : ℕ}
def SlabGibbs (S : Spec N) (δ : ConfigZ4) (μ : Law) : Prop :=
  (∀ f : Obs, Continuous f → (∀ R, Exterior 0 N R f) → mean μ f = f δ) ∧
  ∀ R (f : Obs), Continuous f → mean μ (fun W => mean (S.K R W) f) = mean μ f

def Unbroken (S : Spec N) : Prop :=
  ∀ δ μ, SlabGibbs S δ μ → ∀ f : Obs, Continuous f → mean μ (f ∘ flip) = mean μ f

/-- The box conditional-expectation identities needed of bulk Gibbs states.
The exterior factor can see the full lattice. -/
def Bulk (S : Spec N) (μ : Law) : Prop :=
  ∀ (t R : ℕ) (f g : Obs), Continuous f → Local 0 N f → Continuous g → Exterior t N R g →
    mean μ (fun U => f (shift t U) * g U) =
      mean μ (fun U => mean (S.K R (shift t U)) f * g U)

def Confinement (S : Spec N) : Prop :=
  ∃ V : ℕ → ℝ, Tendsto V atTop atTop ∧ ∀ μ, Bulk S μ → ∀ R T : ℕ, 1 ≤ R → R ≤ T →
    |mean μ (fun U => 2 * rectWilsonLoopZ4 R T U)| ≤ Real.exp (-(V R) * T)

def Chatterjee : Prop := ∀ N : ℕ, 1 ≤ N → ∀ S : Spec N, Unbroken S → Confinement S
end Wave3.Center
