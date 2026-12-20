module

public import gromov.curved.real_jets
public import gromov.curved.degenerate
public import gromov.curved.jet

@[expose] public section

/-! Polynomial connection coefficients and genuine variation of the induced metric on a coordinate patch. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Poly
open Gromov.Universal Gromov.Jets Gromov.Curved.Adjoint MvPolynomial

variable {n q k : ℕ}

open scoped ContDiff
open Gromov.Targets Gromov.Jets.RealChart Filter

abbrev Coeff (q : ℕ) := Fin q → Fin q → Fin q → MvPolynomial (Fin q) ℝ

def coord (n : ℕ) (f : MvPolynomial (Fin q) ℝ) : RingX n q :=
  aeval (fun r => X (r,0)) f

def term (Γ : Coeff q) (y u v : R q) (r : Fin q) :=
  ∑ a, ∑ b, aeval y (Γ r a b) * u a * v b

def correction (n : ℕ) (Γ : Coeff q) : Perturbation n q :=
  fun r i j => ∑ a, ∑ b, coord n (Γ r a b) * U a i * U b j

lemma coord_mem (f : MvPolynomial (Fin q) ℝ) : coord n f ∈ layer n q 1 := by
  unfold coord
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C]
    exact (Algebra.adjoin ℝ (generating n q 1)).algebraMap_mem _
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | mul_X a i ha => rw [map_mul,aeval_X]; exact mul_mem ha (variable_mem i (by simp [deg]))

lemma first_order (Γ : Coeff q) (r : Fin q) (i j : Fin n) :
    correction n Γ r i j ∈ layer n q 1 := by
  have he (a : Fin q) (t : Fin n) : U a t ∈ layer n q 1 :=
    variable_mem a (by simp [deg,unitMI])
  exact Subring.sum_mem _ fun _ _ => Subring.sum_mem _ fun _ _ =>
    mul_mem (mul_mem (coord_mem _) (he _ _)) (he _ _)

theorem singular (hn : 0 < n) (Γ : Coeff q) (z : Index n q → ℝ)
    (hz : ∀ r i, z (r,unitMI i) = 0)
    {b : RingX n q} (hb : b ∈ I (correction n Γ)) : freeze z b = 0 := by
  apply degeneracy hn z hz _ hb
  have he (a : Fin q) (t : Fin n) : freeze z (U a t) = 0 := by
    unfold U freeze
    rw [aeval_X,ite_eq_left (show deg (unitMI t) ≤ 1 by simp [deg,unitMI]),hz,map_zero]
  intro r i j
  simp [correction,map_sum,he]

variable {O : Set (R n)} {X : R n → R q}

lemma read_coord (hO : IsOpen O) (p : O) (hX : OnPatch O X)
    (f : MvPolynomial (Fin q) ℝ) :
    raw (fields hO p hX) p (coord n f) = aeval (X p.val) f := by
  unfold coord
  induction f using MvPolynomial.induction_on with
  | C a => rw [aeval_C,aeval_C,AlgHom.commutes]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add]
  | mul_X a i ha =>
    rw [map_mul,map_mul,ha,map_mul,aeval_X,aeval_X,raw_X hO,sample_apply]
    rw [lift_zero (fields hO p hX i).property hO]
    rfl

lemma read_correction (hO : IsOpen O) (p : O) (hX : OnPatch O X)
    (Γ : Coeff q) (r : Fin q) (i j : Fin n) :
    raw (fields hO p hX) p (correction n Γ r i j) =
      term Γ (X p.val) (fderiv ℝ X p.val (basisVector i)) (fderiv ℝ X p.val (basisVector j)) r := by
  have he (a : Fin q) (t : Fin n) :
      raw (fields hO p hX) p (U a t) = fderiv ℝ X p.val (basisVector t) a := by
    rw [U,raw_X hO,sample_apply]
    refine (lift_first hO (fields hO p hX a).property t p).trans ?_
    exact partial_eq hO p p hX t a
  simp only [correction,map_sum,map_mul,read_coord,he,term]

/-- Metric with smooth inverse and polynomial Christoffel symbols in this chart.
The last identity uses twice the lowered connection, symmetrizing the two inputs. -/
structure Connection (h : R q → Mat q) where
  Γ : Coeff q
  T : R q → R q →L[ℝ] R q
  smooth : ContDiff ℝ ∞ h
  symmetric : ∀ y i j, h y i j = h y j i
  regular : ContDiff ℝ ∞ T
  dual : ∀ y w, lower (h y) (T y w) = w
  law : ∀ y u v w, koszul h y u v (T y w) =
    ∑ r, (term Γ y u v r + term Γ y v u r) * w r

variable {h : R q → Mat q} (D : Connection h)

def rule (A : Plan.System n q) (b : RingX n q) (k : ℕ) : Rule n q k k := fun z =>
  (D.T (value n k (R q) z.2)).comp (recipe A b k z)

theorem rule_smooth (A : Plan.System n q) (b : RingX n q) (k : ℕ) :
    ContDiffOn ℝ ∞ (rule D A b k) (Targets.domain b k) :=
  (D.regular.comp ((value n k (R q)).contDiff.comp contDiff_snd)).contDiffOn.clm_comp
    (recipe_smooth A b k)

def applyRule (r : Rule n q k k) (X : R n → R q) (g : R n → Mat n) (x : R n) :=
  r (x,jet k X x) (jet k g x)

theorem on_patch {A : Plan.System n q} {b : RingX n q} (ha : Inverse (correction n D.Γ) A b)
    (hO : IsOpen O) (hX : OnPatch O X) (hf : Fits O X b (Expr.budget A b))
    {g : R n → Mat n} (hg : OnPatch O g) (hs : SymmetricOn O g) :
    let V := applyRule (rule D A b (Expr.budget A b)) X g
    OnPatch O V ∧ ∀ x ∈ O, change h X V x = g x := by
  let k := Expr.budget A b
  let W := displacement A b k X g
  let V := applyRule (rule D A b k) X g
  have he (y) : V y = D.T (X y) (W y) := by
    simp only [V,applyRule,rule,ContinuousLinearMap.comp_apply,value_jet]
    rfl
  have hw : OnPatch O W := displacement_smooth A b k hX hf hg
  have hv : OnPatch O V := by
    rw [show V = fun y => D.T (X y) (W y) from funext he]
    exact fun p => (D.regular.contDiffAt.comp _ (hX p)).clm_apply (hw p)
  have hl : lowered h X V = W := funext fun y => by rw [lowered,he,D.dual]
  refine ⟨hv,fun x hx => ?_⟩
  let p : O := ⟨x,hx⟩
  funext i j
  change change h X V p.val i j = g p.val i j
  rw [normal_form (D.smooth.differentiable (by simp) _)
    ((hX p).differentiableAt (by simp)) ((hv p).differentiableAt (by simp))
    (D.symmetric _) i j,hl,he,D.law]
  have e := patch ha hO hX hf hg hs p i j
  simp only [map_add,read_correction] at e
  exact e

/-- One operator for all maps on all open patches meeting a single open relation.
The line statement is pointwise. It allows a different direction at each point. -/
theorem local_inverse (n : ℕ) (hq : slots n < q) (D : Connection h) :
    ∃ (k : ℕ) (b : RingX n q) (r : Rule n q k k),
      b ≠ 0 ∧ IsOpen (Targets.domain b k) ∧ ContDiffOn ℝ ∞ r (Targets.domain b k) ∧
      (∀ (X : R n → R q) (x : R n), ContDiffAt ℝ ∞ X x →
        ∃ V : R n → R q, ContDiffAt ℝ ∞ V x ∧
          ∀ᶠ t : ℝ in cofinite, denom b k (jet k (X + t • V) x) ≠ 0) ∧
      ∀ (O : Set (R n)), IsOpen O → ∀ X, OnPatch O X → Fits O X b k →
        ∀ g, OnPatch O g → SymmetricOn O g →
          OnPatch O (applyRule r X g) ∧ ∀ x ∈ O, change h X (applyRule r X g) x = g x := by
  obtain ⟨b,A,hb,ha⟩ := instructions hq (first_order D.Γ)
  refine ⟨_,b,rule D A b (Expr.budget A b),hb,domain_open _ _,rule_smooth D A b _,?_,?_⟩
  · exact fun _ _ hx => move_at hb (le_max_left _ _) hx
  · exact fun _ hO _ hX hf _ hg hs => on_patch D ha hO hX hf hg hs

end Gromov.Curved.Poly
end
