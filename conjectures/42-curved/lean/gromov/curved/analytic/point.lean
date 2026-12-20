module

public import gromov.curved.analytic.connection

@[expose] public section

/-! Uniform vanishing. If a polynomial maps to zero over the germ
ring, every specialization on one neighborhood vanishes for all jet values,
including arbitrarily large ones. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Conormal.Analytic
open Gromov.Jets Gromov.Jets.RealChart Gromov.Curved.FreeMap

variable {n q k : ℕ} {x : R q} {m : R q → Mat q} {O : Set (R n)} {F : R n → R q}

open Gromov.Curved.Conormal.Extension MvPolynomial
open Ambient (Stream Same stream same_jet)

abbrev Poly (n : ℕ) {q : ℕ} (x : R q) := Maps n q (Smooth x)
abbrev LocalPoly (n : ℕ) {q : ℕ} (x : R q) := Maps n q (Stalk x)

def atPoint (x y : R q) : Smooth x →+* ℝ :=
  (Pi.evalRingHom (fun _ : R q => ℝ) y).comp (functions x).val.toRingHom

def point (x : R q) (z : Stream n q) : Poly n x →+* ℝ :=
  eval₂Hom (atPoint x (fun r => z (r,0))) z

theorem point_C (z : Stream n q) (a : Smooth x) :
    point x z (C a) = a.val (fun r => z (r,0)) := eval₂Hom_C _ _ _

theorem point_X (x : R q) (z : Stream n q) (t : Universal.Index n q) :
    point x z (X t) = z t := by simp [point]

def vanish (U : Set (R q)) (f : Poly n x) : Prop :=
  ∀ y ∈ U, MvPolynomial.map (atPoint x y) f = 0

theorem vanish_near {f : Poly n x} (hf : MvPolynomial.map (project x) f = 0) :
    ∀ᶠ y in 𝓝 x, MvPolynomial.map (atPoint x y) f = 0 := by
  have hh (t) : ∀ᶠ y in 𝓝 x, (f.coeff t).val y = 0 := by
    apply project_zero.mp
    rw [← coeff_map,hf]; rfl
  filter_upwards [(eventually_all_finite f.support.finite_toSet).mpr (fun t _ => hh t)] with y hy
  ext t
  rw [coeff_map]
  change atPoint x y (f.coeff t) = 0
  by_cases ht : t ∈ f.support
  · exact hy t ht
  · rw [notMem_support_iff.mp ht,map_zero]

theorem vanish_eval {z : Stream n q} {f : Poly n x}
    (h : MvPolynomial.map (atPoint x (fun r => z (r,0))) f = 0) : point x z f = 0 := by
  have he : point x z = (eval z).comp (MvPolynomial.map (atPoint x (fun r => z (r,0)))) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [point_C,RingHom.comp_apply,map_C,eval_C]; rfl
    · intro i
      rw [point_X,RingHom.comp_apply,map_X,eval_X]
  rw [he,RingHom.comp_apply,h,map_zero]

lemma point_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E → Stream n q}
    {y : E} (hz : ∀ t, ContDiffAt ℝ ∞ (fun w => z w t) y) (f : Poly n x) :
    ContDiffAt ℝ ∞ (fun w => point x (z w) f) y := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [point_C]
    exact (smooth a).contDiffAt.comp (f := fun w r => z w (r,0)) y
      (contDiffAt_pi.mpr fun r => hz (r,0))
  | add f g hf hg => simp only [map_add]; exact hf.add hg
  | mul_X f t hf => simp only [map_mul,point_X]; exact hf.mul (hz t)

def depth (f : Poly n x) := f.vars.sup fun i => deg i.2

lemma agree {z w : Stream n q} (he : Same k z w)
    (f : Poly n x) (hf : depth f ≤ k) : point x z f = point x w f := by
  have hh : (fun r => z (r,0)) = (fun r => w (r,0)) := funext fun r => he (r,0) (by simp [deg])
  unfold point
  rw [hh]
  apply MvPolynomial.eval₂Hom_congr' rfl _ rfl
  exact fun t ht _ => he t ((Finset.le_sup (f := fun i => deg i.2) ht).trans hf)

end Gromov.Curved.Conormal.Analytic
