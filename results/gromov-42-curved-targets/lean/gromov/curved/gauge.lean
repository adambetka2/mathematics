module

public import gromov.curved.variation

@[expose] public section

/-! A projective connection in a single chart reduces to the Euclidean operator by two pointwise weights. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved

variable {n q : ℕ}

def dot (u v : R q) := ∑ a, u a * v a

/-- Conditions solely on the ambient metric and the two smooth weights.
The last equality is the pure-trace connection condition in the chosen coordinates. -/
structure Gauge (h : R q → Mat q) where
  ρ : R q → ℝ
  T : R q → R q →L[ℝ] R q
  scale : ContDiff ℝ ∞ ρ
  nonzero : ∀ y, ρ y ≠ 0
  regular : ContDiff ℝ ∞ T
  dual : ∀ y w, lower (h y) (T y w) = ρ y • w
  trace : ∀ y u v w, koszul h y u v (T y w) =
    fderiv ℝ ρ y u * dot v w + fderiv ℝ ρ y v * dot u w

variable {h : R q → Mat q} {X W : R n → R q} {x : R n}

namespace Gauge

variable (A : Gauge h)

def apply (X W : R n → R q) (y : R n) := A.T (X y) (W y)

theorem identity (hh : DifferentiableAt ℝ h (X x))
    (hf : DifferentiableAt ℝ X x) (hw : DifferentiableAt ℝ W x)
    (hs : ∀ a b, h (X x) a b = h (X x) b a) (i j : Fin n) :
    change h X (A.apply X W) x i j = A.ρ (X x) * variation X W x i j := by
  have hv : DifferentiableAt ℝ (A.apply X W) x :=
    ((A.regular.differentiable (by simp) _).comp x hf).clm_apply hw
  have hl : lowered h X (A.apply X W) = fun y => (A.ρ ∘ X) y • W y :=
    funext fun _ => A.dual _ _
  rw [normal_form hh hf hv hs,hl,show A.apply X W x = A.T (X x) (W x) from rfl,A.trace]
  have hr := A.scale.differentiable (by simp) (X x)
  have de (a : R n) (r : Fin q) : fderiv ℝ (fun y => (A.ρ ∘ X) y • W y) x a r =
      A.ρ (X x) * fderiv ℝ W x a r + fderiv ℝ A.ρ (X x) (fderiv ℝ X x a) * W x r := by
    rw [fderiv_fun_smul (hr.comp x hf) hw, fderiv_comp _ hr hf]
    rfl
  simp only [variation,de,dot,
    Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Gauge

end Gromov.Curved
end
