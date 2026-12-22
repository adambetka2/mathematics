module

public import Gromov.Physics.Moments.Raw
public import Gromov.Physics.Sensors.Tests

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Moments
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Shrinking Projected.Measurements Sensors

open Obstruction

def Computes (f : Scalar) (c : ℝ) : Prop :=
  Integrable f μB ∧ ∫ x in unitBall, f x = c

variable {f g : Scalar} {c d : ℝ}

theorem Computes.add (h : Computes f c) (k : Computes g d) :
    Computes (fun x => f x + g x) (c+d) :=
  ⟨h.1.add k.1, by rw [integral_add h.1 k.1,h.2,k.2]⟩

theorem Computes.sub (h : Computes f c) (k : Computes g d) :
    Computes (fun x => f x - g x) (c-d) :=
  ⟨h.1.sub k.1, by rw [integral_sub h.1 k.1,h.2,k.2]⟩

theorem Computes.neg (h : Computes f c) :
    Computes (fun x => -f x) (-c) :=
  ⟨h.1.neg, by rw [integral_neg,h.2]⟩

theorem Computes.left (a : ℝ) (h : Computes f c) :
    Computes (fun x => a * f x) (a*c) :=
  ⟨h.1.const_mul a, by rw [integral_const_mul,h.2]⟩

theorem Computes.right (h : Computes f c) (a : ℝ) :
    Computes (fun x => f x * a) (c*a) :=
  ⟨h.1.mul_const a, by rw [integral_mul_const,h.2]⟩

theorem Computes.div (h : Computes f c) (a : ℝ) :
    Computes (fun x => f x / a) (c/a) := by
  simpa only [div_eq_mul_inv] using h.right a⁻¹

theorem Computes.zero : Computes (fun _ => 0) 0 :=
  ⟨integrable_zero _ _ _,integral_zero _ _⟩

theorem Computes.sum {ι : Type} [Fintype ι] {F : ι → Scalar} {v : ι → ℝ}
    (h : ∀ i, Computes (F i) (v i)) :
    Computes (fun x => ∑ i, F i x) (∑ i, v i) :=
  ⟨integrable_finsetSum _ (fun i _ => (h i).1), by
    rw [integral_finsetSum _ (fun i _ => (h i).1)]
    exact sum_congr rfl fun i _ => (h i).2⟩

def grid (z : Y) (x : Vec 3) : Source :=
  atPoint x (z.1 x) (ofE3 (z.2 x))

theorem grid_coord (z : Y) (k : Fin 4) (m : Basis) :
    Computes (fun x => grid z x k m) (table z k m) := by
  have ha := scalar_cont k m
  have hb := vector_cont k m
  have hc : ContinuousOn (fun x => toE3 (vectorField k m x)) ball :=
    (toE3.continuous.comp hb).continuousOn
  have hg (x) : z.2 x = toE3 (ofE3 (z.2 x)) := (toE3.apply_symm_apply _).symm
  constructor
  · have hi := (L2.integrable_inner (𝕜 := ℝ) z.1 (onB (scalarField k m))).add
      (L2.integrable_inner (𝕜 := ℝ) z.2 (onB (fun x => toE3 (vectorField k m x))))
    apply hi.congr
    filter_upwards [onB_ae ha.continuousOn,onB_ae hc] with x h₁ h₂
    dsimp only [Pi.add_apply,grid,atPoint]
    rw [h₁,h₂,hg x,real_pair,RCLike.inner_apply,conj_trivial,mul_comm (scalarField k m x),
      ← hg x]
  · exact (table_integral k m (a := z.1) (b := fun x => ofE3 (z.2 x))
      Filter.EventuallyEq.rfl (Filter.Eventually.of_forall hg)).symm

end Gromov.Physics.Moments
