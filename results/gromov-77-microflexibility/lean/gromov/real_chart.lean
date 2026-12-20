module

public import gromov.tests
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section

/-! Euclidean coordinate domains, with actual real Fréchet derivatives.
The extension off the open chart is for typing only. At every chart point
it agrees with the given function throughout a neighborhood. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Filter Topology

namespace Gromov.Jets.RealChart

abbrev Space (n : ℕ) := Fin n → ℝ
variable {n q : ℕ} {O : Set (Space n)}

open Classical in
def retract (p : O) (x : Space n) : O :=
  if h : x ∈ O then ⟨x,h⟩ else p

@[simp] theorem retract_val (p x : O) : retract p x = x := by
  simp [retract, x.property]

def Smooth (p : O) (f : O → ℝ) : Prop :=
  ∀ x : O, ContDiffAt ℝ ∞ (fun y => f (retract p y)) (x : Space n)

def partialD (p : O) (i : Fin n) (f : O → ℝ) (x : O) : ℝ :=
  fderiv ℝ (fun y => f (retract p y)) (x : Space n) (Pi.single i 1)

lemma Smooth.diff {p : O} {f : O → ℝ} (hf : Smooth p f) (x : O) :
    DifferentiableAt ℝ (fun y => f (retract p y)) (x : Space n) :=
  (hf x).differentiableAt (by simp)

def calculus (p : O) : Calculus n O ℝ where
  good := Smooth p
  d := partialD p
  const_good _ _ := contDiffAt_const
  sub_good _ _ hf hg x := (hf x).sub (hg x)
  d_const := by
    intro i c
    funext x
    change fderiv ℝ (Function.const (Space n) c) (x : Space n) (Pi.single i 1) = 0
    rw [fderiv_const]
    rfl
  d_sub := by
    intro i f g hf hg
    funext x
    have e := fderiv_sub (hf.diff x) (hg.diff x)
    exact congrArg (fun L : Space n →L[ℝ] ℝ => L (Pi.single i 1)) e

theorem near_center (hO : IsOpen O) (p x c : O) (i : Fin n) :
    (fun y => (retract p y : Space n) i - (c : Space n) i) =ᶠ[𝓝 (x : Space n)]
      fun y => y i - (c : Space n) i := by
  filter_upwards [hO.eventually_mem x.property] with y hy
  simp [retract, hy]

def frame (hO : IsOpen O) (p : O) : Coordinates (calculus p) where
  center c i y := (y : Space n) i - (c : Space n) i
  vanish _ _ := sub_self _
  centered_good := by
    intro c i x
    have h : ContDiffAt ℝ ∞ (fun y : Space n => y i) (x : Space n) :=
      (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).contDiffAt
    exact (h.sub contDiffAt_const).congr_of_eventuallyEq (near_center hO p x c i)
  centered_deriv := by
    intro c i j x
    change partialD p j (fun y => (y : Space n) i - (c : Space n) i) x = _
    unfold partialD
    rw [(near_center hO p x c i).fderiv_eq, fderiv_sub_const,
      (hasFDerivAt_apply i (x : Space n)).fderiv]
    simp [Pi.single_apply]
  good_add _ _ hf hg x := (hf x).add (hg x)
  good_mul _ _ hf hg x := (hf x).mul (hg x)
  sum := by
    intro i f g hf hg x
    have e := fderiv_add (Smooth.diff hf x) (Smooth.diff hg x)
    exact congrArg (fun L : Space n →L[ℝ] ℝ => L (Pi.single i 1)) e
  product := by
    intro i f g hf hg x
    change partialD p i (fun y => f y * g y) x =
      partialD p i f x * g x + f x * partialD p i g x
    unfold partialD
    rw [fderiv_fun_mul (Smooth.diff hf x) (Smooth.diff hg x)]
    simp only [retract_val]
    change f x * partialD p i g x + g x * partialD p i f x =
      partialD p i f x * g x + f x * partialD p i g x
    ring

/-- Nonexistence for the Euclidean metric on a nonempty open coordinate domain,
using Spencer-compatible bundle maps as the definition of prolonged operators.
The test equation uses only values on genuine holonomic fields. -/
theorem obstruction (hO : IsOpen O) (p : O) (hn : 0 < n) (hq : q ≤ slots n)
    (X : O → Jet n (Fin q) ℝ) :
    ¬∃ (D : Op n O (Fin q) (SymSlot n) ℝ) (R : Op n O (SymSlot n) (Fin q) ℝ),
      Linearizes X D ∧ Prolonged (calculus p) D ∧ Prolonged (calculus p) R ∧
      ∀ z, Holonomic (calculus p) z → ∀ x i j,
        variation (X x) (R x (z x)) i j = z x (Sym2.mk i j) 0 := by
  rintro ⟨D, R, lin, hD, hR, right⟩
  have : Nonempty O := ⟨p⟩
  exact (not_lt_of_ge hq) (metric_threshold_on_fields (frame hO p) hn X lin hD hR right)

end Gromov.Jets.RealChart
end
