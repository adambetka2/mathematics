module
public import wave3.differential_powers.polarization
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
@[expose] public section
noncomputable section
namespace Wave3.Weighted
variable (K : Type) [NontriviallyNormedField K] (n : ℕ)
abbrev Space := Fin n → K

def covectors : Submodule K (Space K n → K) where
  carrier := {u | ∃ l : Space K n →L[K] K, ⇑l = u}
  zero_mem' := ⟨0,rfl⟩
  add_mem' := by rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩; exact ⟨f+g,rfl⟩
  smul_mem' := by rintro c _ ⟨f,rfl⟩; exact ⟨c • f,rfl⟩

def polynomials := Algebra.adjoin K (covectors K n : Set (Space K n → K))

def entire : Subalgebra ℂ (Space ℂ n → ℂ) where
  carrier := {f | ∀ x, AnalyticAt ℂ f x}
  algebraMap_mem' _ _ := analyticAt_const
  add_mem' hf hg x := (hf x).add (hg x)
  mul_mem' hf hg x := (hf x).mul (hg x)

variable {K n}
abbrev Form (K : Type) (n : ℕ) := Space K n × Space K n → K
def term (a b : Space K n → K) : Form K n := fun w => a w.1 * b w.2

def tensors (A : Subalgebra K (Space K n → K)) (p : ℕ) : Submodule K (Form K n) :=
  Submodule.span K {t | ∃ a ∈ A, ∃ b ∈ powers (covectors K n) p, term a b = t}

def WeightedSum (A : Subalgebra K (Space K n → K)) (p : ℕ) (T : Form K n) :=
  ∃ (m : ℕ) (ψ φ : Fin m → Space K n → K),
    (∀ i, ψ i ∈ A) ∧ (∀ i, φ i ∈ A) ∧
    ∀ x v, ∑ i, ψ i x ^ p * (fderiv K (φ i) x v) ^ p = T (x,v)

def Classifies (A : Subalgebra K (Space K n → K)) (p : ℕ) :=
  ∀ T : Form K n, WeightedSum A p T ↔ T ∈ tensors A p
end Wave3.Weighted
