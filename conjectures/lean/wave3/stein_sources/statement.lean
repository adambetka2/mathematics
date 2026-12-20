module
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import wave3.differential_powers.polarization
@[expose] public section
noncomputable section
namespace Wave3.Stein
open scoped ContDiff Manifold
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
  (I : ModelWithCorners ℂ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]

abbrev Space (n : ℕ) := Fin n → ℂ
abbrev TM := Σ x : M, TangentSpace I x
variable {M}
def d (f : M → ℂ) (w : TM I M) : ℂ := mvfderiv I f w.1 w.2

/-- Holomorphic neighborhood retract. Only germs along the image are needed. -/
def Retract (M : Type) [TopologicalSpace M] [ChartedSpace H M] : Prop :=
  ∃ (n : ℕ) (e : M → Space n) (r : Space n → M),
    ContMDiff I 𝓘(ℂ, Space n) ω e ∧
    (∀ x, ContMDiffAt 𝓘(ℂ, Space n) I ω r (e x)) ∧ r ∘ e = id

abbrev Field (M : Type) [TopologicalSpace M] [ChartedSpace H M] (p : ℕ) :=
  ∀ x : M, MultilinearMap (RingHom.id ℂ) (fun _ : Fin p => TangentSpace I x) ℂ

/-- Pullbacks by holomorphic parametrizations have holomorphic coefficients.
Taking inverse charts gives the ordinary local coordinate test. -/
def Holomorphic {p : ℕ} (g : Field I M p) : Prop :=
  ∀ (n : ℕ) (r : Space n → M) (y : Space n), ContMDiffAt 𝓘(ℂ, Space n) I ω r y →
    ∀ b : Fin p → Space n, ContMDiffAt 𝓘(ℂ, Space n) 𝓘(ℂ) ω
      (fun z => g (r z) (fun j => mfderiv 𝓘(ℂ, Space n) I r z (b j))) y

def Induced {p : ℕ} (g : Field I M p) :=
  ∃ (q : ℕ) (f : Fin q → M → ℂ), (∀ i, ContMDiff I 𝓘(ℂ) ω (f i)) ∧
    ∀ x (v : TangentSpace I x), ∑ i, (mvfderiv I (f i) x v)^p = g x (fun _ => v)
end Wave3.Stein
