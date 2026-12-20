module

public import gromov.curved.statement
public import gromov.gram

@[expose] public section

/-! Differentiate the actual induced metric, including the derivative of the ambient tensor. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved

variable {n q : ℕ}

lemma apply_component {ι A : Type} [Fintype ι] [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : ℝ → ι → A} {v : ι → A} {t : ℝ} (hf : HasDerivAt f v t) (i : ι) :
    HasDerivAt (fun s => f s i) (v i) t :=
  (hasFDerivAt_apply i (f t)).comp_hasDerivAt t hf

lemma contract_deriv {h : ℝ → Mat q} {u v : ℝ → R q} {dh : Mat q} {du dv : R q}
    {t : ℝ} (hh : HasDerivAt h dh t) (hu : HasDerivAt u du t) (hv : HasDerivAt v dv t) :
    HasDerivAt (fun s => contract (h s) (u s) (v s))
      (contract dh (u t) (v t) + contract (h t) du (v t) + contract (h t) (u t) dv) t := by
  simp only [contract,← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => ?_
  have hd := ((apply_component (apply_component hh a) b).mul
    (apply_component hu a)).mul (apply_component hv b)
  rw [add_mul] at hd
  exact hd

lemma line {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (u v : F) :
    HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
  rw [one_smul] at h
  exact h

variable {h : R q → Mat q} {X V : R n → R q} {x : R n}

theorem first_variation (hh : DifferentiableAt ℝ h (X x))
    (hf : DifferentiableAt ℝ X x) (hv : DifferentiableAt ℝ V x) (i j : Fin n) :
    HasDerivAt (fun t : ℝ => induced h (X + t • V) x i j) (change h X V x i j) 0 := by
  have hd := hh.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line (X x) (V x)) (by simp)
  have he (t : ℝ) (r : Fin n) : fderiv ℝ (X + t • V) x (basisVector r) =
      fderiv ℝ X x (basisVector r) + t • fderiv ℝ V x (basisVector r) := by
    rw [fderiv_add hf (hv.const_smul t),fderiv_const_smul hv]
    rfl
  have H := contract_deriv hd (line (fderiv ℝ X x (basisVector i)) (fderiv ℝ V x (basisVector i)))
    (line (fderiv ℝ X x (basisVector j)) (fderiv ℝ V x (basisVector j)))
  simp only [Function.comp_apply,zero_smul,add_zero] at H
  simp only [induced,he]
  exact H

theorem contract_comm {m : Mat q} (hs : ∀ i j, m i j = m j i) (u v : R q) :
    contract m u v = contract m v u := by
  unfold contract
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hs]; ring

/-- Twice the lowered Levi-Civita connection on constant coordinate-vector fields. -/
def koszul (h : R q → Mat q) (y u v w : R q) :=
  contract (fderiv ℝ h y u) v w + contract (fderiv ℝ h y v) u w - contract (fderiv ℝ h y w) u v

def lower (m : Mat q) (w : R q) : R q := fun a => ∑ b, m a b * w b

def lowered (h : R q → Mat q) (X V : R n → R q) (x : R n) := lower (h (X x)) (V x)

lemma contraction (m : Mat q) (u v : R q) :
    (∑ a, u a * lower m v a) = contract m u v := by
  simp only [lower,contract,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma lower_diff (hh : DifferentiableAt ℝ h (X x))
    (hf : DifferentiableAt ℝ X x) (hv : DifferentiableAt ℝ V x) :
    DifferentiableAt ℝ (lowered h X V) x := by
  apply differentiableAt_pi.mpr
  intro i
  change DifferentiableAt ℝ (fun y => ∑ j, h (X y) i j * V y j) x
  refine DifferentiableAt.fun_sum fun j _ => ?_
  exact (differentiableAt_pi.mp (differentiableAt_pi.mp (hh.comp x hf) i) j).mul
      (differentiableAt_pi.mp hv j)

lemma lower_rule (hh : DifferentiableAt ℝ h (X x))
    (hf : DifferentiableAt ℝ X x) (hv : DifferentiableAt ℝ V x) (u : R q) (w : R n) :
    (∑ a, u a * fderiv ℝ (lowered h X V) x w a) =
      contract (fderiv ℝ h (X x) (fderiv ℝ X x w)) u (V x) +
        contract (h (X x)) u (fderiv ℝ V x w) := by
  have hx := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line x w) (by simp)
  have hw := hv.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line x w) (by simp)
  have hd := hh.hasFDerivAt.comp_hasDerivAt_of_eq 0 hx (by simp)
  have hv' := (lower_diff hh hf hv).hasFDerivAt.comp_hasDerivAt_of_eq 0 (line x w) (by simp)
  have h1 := contract_deriv hd (hasDerivAt_const (0:ℝ) u) hw
  have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    (apply_component hv' a).const_mul (u a)
  simp only [Function.comp_apply,zero_smul,add_zero] at h1
  have hz : contract (h (X x)) 0 (V x) = 0 := by simp [contract]
  rw [hz,add_zero] at h1
  simp only [Function.comp_apply,lowered,contraction] at h2
  exact h2.unique h1

theorem normal_form (hh : DifferentiableAt ℝ h (X x))
    (hf : DifferentiableAt ℝ X x) (hv : DifferentiableAt ℝ V x)
    (hs : ∀ a b, h (X x) a b = h (X x) b a) (i j : Fin n) :
    change h X V x i j =
      variation X (lowered h X V) x i j -
        koszul h (X x) (fderiv ℝ X x (basisVector i)) (fderiv ℝ X x (basisVector j)) (V x) := by
  simp only [change,variation,Finset.sum_add_distrib,lower_rule hh hf hv,koszul]
  rw [contract_comm hs (fderiv ℝ V x (basisVector i))]
  ring

end Gromov.Curved
end
