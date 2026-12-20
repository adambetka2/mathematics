module

public import gromov.curved.analytic.functions

@[expose] public section

/-! Descend coordinate derivatives to germs and read all the derivatives
of the Levi-Civita connection at a single analytic center. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Conormal.Analytic
open Gromov.Jets Gromov.Jets.RealChart Gromov.Curved.FreeMap

variable {n q k : ℕ} {x : R q} {m : R q → Mat q} {O : Set (R n)} {F : R n → R q}

open Ambient Background Gromov.Curved.Conormal.Extension

def germRate (i : Fin q) (u : Stalk x) : Stalk x :=
  project x (D i ((project_onto x u).choose))

lemma germRate_project (i : Fin q) (u : Smooth x) :
    germRate i (project x u) = project x (D i u) :=
  D_project i (project_onto x _).choose_spec

lemma germRate_add (i : Fin q) (u v : Stalk x) :
    germRate i (u+v) = germRate i u + germRate i v := by
  obtain ⟨u,rfl⟩ := project_onto x u
  obtain ⟨v,rfl⟩ := project_onto x v
  rw [← map_add,germRate_project,map_add,map_add,germRate_project,germRate_project]

lemma germRate_mul (i : Fin q) (u v : Stalk x) :
    germRate i (u*v) = u * germRate i v + v * germRate i u := by
  obtain ⟨u,rfl⟩ := project_onto x u
  obtain ⟨v,rfl⟩ := project_onto x v
  rw [← map_mul,germRate_project,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
    map_add,map_mul,map_mul,germRate_project,germRate_project]

def germD (i : Fin q) : Derivation ℝ (Stalk x) (Stalk x) :=
  Derivation.mk' {
    toFun := germRate i
    map_add' := germRate_add i
    map_smul' := by
      intro c u
      have hh : germRate i (algebraMap ℝ (Stalk x) c) = 0 := by
        change germRate i (project x (algebraMap ℝ (Smooth x) c)) = 0
        rw [germRate_project,Derivation.map_algebraMap,map_zero]
      rw [Algebra.smul_def,germRate_mul,hh,mul_zero,add_zero]
      exact (Algebra.smul_def _ _).symm
  } (fun u v => germRate_mul i u v)

lemma analytic_sharp (hm : Metric m) (ha : AnalyticAt ℝ m x) :
    AnalyticAt ℝ (sharp m) x := by
  obtain ⟨e,he⟩ := hm.equiv x
  have hh : ContDiffAt ℝ ω ContinuousLinearMap.inverse (flatL q (m x)) :=
    he ▸ contDiffAt_map_inverse e
  exact (hh.comp x ((flatL q).contDiff.contDiffAt.comp x ha.contDiffAt)).analyticAt

lemma analytic_symbol (hm : Metric m) (ha : AnalyticAt ℝ m x) (g : Component q) :
    AnalyticAt ℝ (Ambient.symbol m g) x := by
  obtain ⟨r,i,j⟩ := g
  have hu (a b : Fin q) : AnalyticAt ℝ (entry m a b) x :=
    (contDiffAt_pi.mp (contDiffAt_pi.mp (ha.contDiffAt (n := ω)) a) b).analyticAt
  have hv (a : Fin q) : AnalyticAt ℝ (inverseEntry m (a,r)) x :=
    (contDiffAt_pi.mp (((analytic_sharp hm ha).contDiffAt (n := ω)).clm_apply
      (contDiffAt_const (c := basisVector r))) a).analyticAt
  rw [christoffel hm]
  apply AnalyticAt.mul analyticAt_const
  apply ContDiffAt.analyticAt
  have hsum {f : Fin q → R q → ℝ} (h : ∀ a, ContDiffAt ℝ ω (f a) x) :
      ContDiffAt ℝ ω (∑ a, f a) x := by
    rw [show (∑ a, f a) = fun z => ∑ a, f a z by ext; simp]
    exact ContDiffAt.sum fun a _ => h a
  refine hsum ?_
  intro a
  exact (((partial_analytic (hu j a) i).add (partial_analytic (hu i a) j)).sub
    (partial_analytic (hu i j) a) |>.mul (hv a)).contDiffAt

theorem analytic_target (hm : Metric m) (ha : AnalyticAt ℝ m x) (g : Component q)
    (b : MI q) : AnalyticAt ℝ (atTarget m g b) x := by
  induction b using mi_induction with
  | base =>
    rw [show atTarget m g 0 = Ambient.symbol m g from funext (target_zero hm g)]
    exact analytic_symbol hm ha g
  | step a i ih => rw [next_target hm]; exact partial_analytic ih i

def ambient (hm : Metric m) (ha : AnalyticAt ℝ m x) : Coefficients q (Smooth x) where
  D := D
  Γ g b := ⟨atTarget m g b,target_smooth hm g b,analytic_target hm ha g b⟩
  step i g b := Subtype.ext (next_target hm g b i).symm

def localData (hm : Metric m) (ha : AnalyticAt ℝ m x) : Coefficients q (Stalk x) where
  D := germD
  Γ g b := project x ((ambient hm ha).Γ g b)
  step i g b := (germRate_project i _).trans (congrArg (project x) ((ambient hm ha).step i g b))

theorem maps_onto (n : ℕ) (x : R q) :
    Function.Surjective (MvPolynomial.map (project x) :
      Maps n q (Smooth x) →+* Maps n q (Stalk x)) :=
  MvPolynomial.map_surjective _ (project_onto x)

theorem read_project (hm : Metric m) (ha : AnalyticAt ℝ m x) :
    (MvPolynomial.map (project x)).comp (Extension.read (ambient hm ha) n) =
      Extension.read (localData hm ha) n := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [Extension.read]
    rfl
  · rintro (t|⟨g,b⟩) <;> simp [Extension.read,localData]

end Gromov.Curved.Conormal.Analytic
