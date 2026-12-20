module

public import gromov.curved.uniform_model

@[expose] public section

/-! Evaluation of differential polynomials only requires a finite order of map jet. All target derivatives are evaluated at its value. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Conormal.Ambient
open Gromov.Jets
variable {n q k : ℕ}

open Gromov.Jets.RealChart Gromov.Curved.FreeMap
variable {O : Set (R n)} {F W : R n → R q} {m : R q → Mat q} {g : R n → Mat n} {o : O}


open MvPolynomial
abbrev Stream (n q : ℕ) := Universal.Index n q → ℝ
def stream (hO : IsOpen O) (X : Fields o q) (x : O) : Stream n q :=
  fun t => sample hO o x t X

def letter (m : R q → Mat q) (z : Stream n q) : Address n q → ℝ
  | .inl t => z t
  | .inr (g,a) => atTarget m g a (fun r => z (r,0))

def point (m : R q → Mat q) (z : Stream n q) : Pol n q →+* ℝ := eval (letter m z)

lemma point_read (hm : Metric m) (hO : IsOpen O) (o x : O) (hf : OnPatch O F)
    (f : Pol n q) : ((instanceModel hm hO o hf).read f).val x =
      point m (stream hO (fields hO o hf) x) f := by
  let Z := fields hO o hf
  have he : (fun r => stream hO Z x (r,0)) = F x.val := by
    funext r
    rw [stream,sample_apply,lift_zero (Z r).property hO]
    rfl
  induction f using MvPolynomial.induction_on with
  | C a => simp [instanceModel,point]
  | add f g hf hg => rw [map_add,map_add]; exact congrArg₂ (· + ·) hf hg
  | mul_X f t ih =>
    rw [map_mul,map_mul]
    refine congrArg₂ (fun x y : ℝ => x * y) ih ?_
    simp only [instanceModel,aeval_X,point,eval_X]
    rcases t with t|⟨g,a⟩
    · rw [letter,stream,sample_apply]; rfl
    · rw [letter,he]; rfl

lemma point_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E → Stream n q}
    {x : E} (hm : Metric m) (hz : ∀ t, ContDiffAt ℝ ∞ (fun w => z w t) x) (f : Pol n q) :
    ContDiffAt ℝ ∞ (fun w => point m (z w) f) x := by
  unfold point
  induction f using MvPolynomial.induction_on with
  | C a => simp; exact contDiffAt_const
  | add f g hf hg => simp only [map_add]; exact hf.add hg
  | mul_X f t hf =>
    simp only [map_mul,eval_X]
    apply hf.mul
    rcases t with t|⟨g,a⟩
    · exact hz t
    · exact (target_smooth hm g a).contDiffAt.comp (f := fun w r => z w (r,0)) x
        (contDiffAt_pi.mpr fun r => hz (r,0))

def depth (f : Pol n q) := f.vars.sup height
def Same (k : ℕ) (z w : Stream n q) := ∀ t, deg t.2 ≤ k → z t = w t

lemma Same.agree {z w : Stream n q} (he : Same k z w) (m : R q → Mat q)
    (f : Pol n q) (hf : depth f ≤ k) : point m z f = point m w f := by
  apply MvPolynomial.eval₂Hom_congr' rfl _ rfl
  intro t ht _
  rcases t with t|⟨g,a⟩
  · exact he t ((Finset.le_sup (f := height) ht).trans hf)
  · exact congrArg (atTarget m g a) (funext fun r => he (r,0) (by simp [deg]))

lemma word_deg (α : MI n) : (word_exists α).choose.length = deg α := by
  have hh (l : List (Fin n)) : l.length = deg (order l) := by
    induction l with
    | nil => simp [order,deg]
    | cons i l hi => rw [List.length_cons,order_cons,deg_step,hi]
  rw [hh,show order (word_exists α).choose = α from funext (word_exists α).choose_spec]

lemma same_jet (hO : IsOpen O) (o x : O) (hf : OnPatch O F) (k : ℕ) :
    Same k (Targets.gather k (jet k F x.val)) (stream hO (fields hO o hf) x) := by
  intro t ht
  rw [stream,sample_apply]
  exact gather_reads hO o x hf k t (by rwa [word_deg])

end Gromov.Curved.Conormal.Ambient
end
