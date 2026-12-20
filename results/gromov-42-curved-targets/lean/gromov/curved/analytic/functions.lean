module

public import gromov.curved.convergence
public import gromov.curved.background.christoffel
public import gromov.curved.atlas_family
public import gromov.curved.extension
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section

/-! Work with globally smooth representatives. The germ map onto the
Noetherian ring of real analytic germs is surjective. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Conormal.Analytic
open Gromov.Jets Gromov.Jets.RealChart Gromov.Curved.FreeMap

variable {n q k : ℕ} {x : R q} {m : R q → Mat q} {O : Set (R n)} {F : R n → R q}

open Gromov.Curved.Convergence Background

def functions (x : R q) : Subalgebra ℝ (R q → ℝ) where
  carrier := {u | ContDiff ℝ ∞ u ∧ AnalyticAt ℝ u x}
  add_mem' ha hb := ⟨ha.1.add hb.1,ha.2.add hb.2⟩
  mul_mem' ha hb := ⟨ha.1.mul hb.1,ha.2.mul hb.2⟩
  zero_mem' := ⟨contDiff_const,analyticAt_const⟩
  one_mem' := ⟨contDiff_const,analyticAt_const⟩
  algebraMap_mem' _ := ⟨contDiff_const,analyticAt_const⟩

abbrev Smooth (x : R q) := ↥(functions x)
abbrev Stalk (x : R q) := ↥(analyticRing x)

lemma smooth (u : Smooth x) : ContDiff ℝ ∞ u.val := u.property.1
lemma analytic (u : Smooth x) : AnalyticAt ℝ u.val x := u.property.2

def project (x : R q) : Smooth x →+* Stalk x where
  toFun u := ⟨↑u.val,mem_of_analytic (analytic u)⟩
  map_zero' := Subtype.ext rfl
  map_one' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

instance stalkCoeff (x : R q) : Algebra ℝ (Stalk x) :=
  ((project x).comp (algebraMap ℝ (Smooth x))).toAlgebra

def projection (x : R q) : Smooth x →ₐ[ℝ] Stalk x :=
  { project x with commutes' := fun _ => rfl }

lemma project_eq {u v : Smooth x} :
    project x u = project x v ↔ u.val =ᶠ[𝓝 x] v.val :=
  Subtype.ext_iff.trans Filter.Germ.coe_eq

lemma project_zero {u : Smooth x} : project x u = 0 ↔ u.val =ᶠ[𝓝 x] 0 := by
  rw [← map_zero (project x),project_eq]
  rfl

theorem project_onto (x : R q) : Function.Surjective (project x) := by
  intro u
  obtain ⟨f,hf,he⟩ := mem_analyticRing.mp u.property
  obtain ⟨U,hu,hO,hx⟩ := mem_nhds_iff.mp hf.eventually_analyticAt
  have hh (y : U) : AnalyticAt ℝ f y.val := hu y.property
  obtain ⟨g,hg,h⟩ := Atlas.extension hO (F := f) (fun y => (hh y).contDiffAt) hx
  exact ⟨⟨g,hg,hf.congr h.symm⟩,Subtype.ext ((Filter.Germ.coe_eq.mpr h).trans he)⟩

lemma partial_analytic {u : R q → ℝ} (h : AnalyticAt ℝ u x) (i : Fin q) :
    AnalyticAt ℝ (partialF i u) x :=
  ContDiffAt.analyticAt (h.fderiv.contDiffAt.clm_apply contDiffAt_const)

def derivative (i : Fin q) (u : Smooth x) : Smooth x :=
  ⟨partialF i u.val,((smooth u).fderiv_right (by simp)).clm_apply contDiff_const,
    partial_analytic (analytic u) i⟩

lemma derivative_add (i : Fin q) (u v : Smooth x) :
    derivative i (u+v) = derivative i u + derivative i v :=
  Subtype.ext (deriv_add (smooth u) (smooth v) i)

lemma derivative_mul (i : Fin q) (u v : Smooth x) :
    derivative i (u*v) = derivative i u * v + u * derivative i v :=
  Subtype.ext (deriv_mul (smooth u) (smooth v) i)

lemma derivative_const (i : Fin q) (a : ℝ) :
    derivative i (algebraMap ℝ (Smooth x) a) = 0 := by
  ext y
  change fderiv ℝ (fun _ : R q => a) y _ = 0
  simp

def D (i : Fin q) : Derivation ℝ (Smooth x) (Smooth x) :=
  Derivation.mk' {
    toFun := derivative i
    map_add' := derivative_add i
    map_smul' := by
      intro c u
      rw [Algebra.smul_def,derivative_mul,derivative_const,zero_mul,zero_add]
      exact (Algebra.smul_def _ _).symm
  } (fun u v => by
    change derivative i (u*v) = _ • derivative i v + _ • derivative i u
    rw [derivative_mul,smul_eq_mul,smul_eq_mul,mul_comm v,add_comm])

theorem D_project (i : Fin q) {u v : Smooth x} (h : project x u = project x v) :
    project x (D i u) = project x (D i v) :=
  project_eq.mpr (((project_eq.mp h).fderiv (𝕜 := ℝ)).mono fun _ e =>
    congrArg (fun L : R q →L[ℝ] ℝ => L (basisVector i)) e)

end Gromov.Curved.Conormal.Analytic
