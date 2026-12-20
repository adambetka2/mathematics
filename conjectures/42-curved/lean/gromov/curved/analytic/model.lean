module

public import gromov.curved.analytic.program

@[expose] public section

/-! Realize the extended polynomial ring by actual functions along a
smooth map. The model differentiates the coefficient functions by the
chain rule, including the coefficients introduced by analytic division. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Conormal.Analytic
open Gromov.Jets Gromov.Jets.RealChart Gromov.Curved.FreeMap

variable {n q k : ℕ} {x : R q} {m : R q → Mat q} {O : Set (R n)} {F : R n → R q}

open Gromov.Curved.Conormal.Extension MvPolynomial
open Ambient (Stream Same stream same_jet)
open Ambient (Pol Model valueRow instanceModel symbolAt symbol_u)
variable (hm : Metric m) (ha : AnalyticAt ℝ m x) (hO : IsOpen O) (o : O) (hf : OnPatch O F)

def along (x : R q) (hO : IsOpen O) (o : O) (hf : OnPatch O F) :
    Smooth x →+* Fn o where
  toFun u := ⟨fun y => u.val (F y.val),restrict_smooth hO o
    (f := u.val ∘ F) fun y => (smooth u).contDiffAt.comp _ (hf y)⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def interpret (x : R q) (hm : Metric m) (hO : IsOpen O) (o : O) (hf : OnPatch O F) :
    Poly n x →+* Fn o :=
  eval₂Hom (along x hO o hf) (fun t => symbolAt hm hO o hf (.inl t))

theorem interpret_C (u : Smooth x) : interpret x hm hO o hf (C u) = along x hO o hf u := by
  simp [interpret]

theorem interpret_X (x : R q) (t : Universal.Index n q) :
    interpret x hm hO o hf (X t) = symbolAt hm hO o hf (.inl t) := by
  simp [interpret]

theorem compatible (f : Pol n q) :
    interpret x hm hO o hf (Extension.read (ambient hm ha) n f) = (instanceModel hm hO o hf).read f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [Extension.read,interpret_C,instanceModel]; rfl
  | add f g h g' => simp only [map_add,h,g']
  | mul_X f t ih =>
    rw [map_mul,map_mul,ih,map_mul]
    rcases t with t|⟨g,b⟩
    · simp [Extension.read,instanceModel,interpret_X]
    · simp [Extension.read,instanceModel,interpret_C]; rfl

lemma point_read (y : O) (f : Poly n x) :
    (interpret x hm hO o hf f).val y = point x (stream hO (fields hO o hf) y) f := by
  have he : (fun r => stream hO (fields hO o hf) y (r,0)) = F y.val := by
    funext r
    rw [stream,sample_apply,lift_zero (fields hO o hf r).property hO]
    rfl
  induction f using MvPolynomial.induction_on with
  | C a => rw [interpret_C,point_C,he]; rfl
  | add f g hf hg => rw [map_add,map_add]; exact congrArg₂ (· + ·) hf hg
  | mul_X f t ih =>
    rw [map_mul,map_mul,point_X,interpret_X]
    refine congrArg₂ (fun x y : ℝ => x * y) ih ?_
    rw [stream,sample_apply]; rfl

lemma interpret_zero {L : Set (R q)} (hl : MapsTo F O L) (f : Poly n x) (hv : vanish L f) :
    interpret x hm hO o hf f = 0 := by
  apply Subtype.ext
  funext y
  rw [point_read]
  exact vanish_eval (hv _ (by
    rw [show (fun r => stream hO (fields hO o hf) y (r,0)) = F y.val by
      funext r
      rw [stream,sample_apply,lift_zero (fields hO o hf r).property hO]
      rfl]
    exact hl y.property))

lemma along_deriv (i : Fin n) (u : Smooth x) :
    (instanceModel hm hO o hf).base.D i (along x hO o hf u) =
      interpret x hm hO o hf (source (ambient hm ha) i (C u)) := by
  apply Subtype.ext
  funext y
  rw [source_C,map_sum]
  change partialD o i (fun z => (u.val ∘ F) z.val) y = (smoothRing o).val _ y
  rw [map_sum,Finset.sum_apply,partialD,(restrict_germ hO o y (u.val ∘ F)).fderiv_eq,
    fderiv_comp _ ((smooth u).differentiable (by simp) _)
      ((hf y).differentiableAt (by simp)),ContinuousLinearMap.comp_apply]
  conv_lhs => rw [← basis_sum (fderiv ℝ F y.val (Pi.single i 1))]
  simp only [map_sum,map_smul,smul_eq_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul,interpret_C,interpret_X,mul_comm]
  exact congrArg (Background.partialF r u.val (F y.val) * ·) (symbol_u hm hO o hf r i y).symm

theorem interpret_source (i : Fin n) (f : Poly n x) :
    (instanceModel hm hO o hf).base.D i (interpret x hm hO o hf f) =
      interpret x hm hO o hf (source (ambient hm ha) i f) := by
  induction f using MvPolynomial.induction_on with
  | C u => rw [interpret_C,along_deriv hm ha]
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f t ih =>
    rcases t with ⟨r,a⟩
    have H : (instanceModel hm hO o hf).base.D i (interpret x hm hO o hf (X (r,a))) =
        interpret x hm hO o hf (source (ambient hm ha) i (X (r,a))) := by
      rw [source_X,interpret_X,interpret_X]
      exact Subtype.ext (funext fun y => (lift_regular (fields hO o hf r).property hO).deriv i a y)
    simp only [map_mul,Derivation.leibniz,smul_eq_mul,ih,H,map_add]

end Gromov.Curved.Conormal.Analytic
