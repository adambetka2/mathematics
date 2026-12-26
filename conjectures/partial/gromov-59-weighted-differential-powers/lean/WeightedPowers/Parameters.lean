module

public import WeightedPowers.FiniteSums
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Weighted.EvenPowers

open MvPolynomial

variable {n p d : ℕ}

abbrev Cut (n k : ℕ) := restrictTotalDegree (Fin n) ℝ k

abbrev Coord (n k : ℕ) := Fin (Module.finrank ℝ (Cut n k)) → ℝ

variable {k l : ℕ}

def toPoly (n k : ℕ) : Coord n k →ₗ[ℝ] Poly n :=
  (Cut n k).subtype.comp (Module.finBasis ℝ (Cut n k)).equivFun.symm.toLinearMap

lemma toPoly_degree (u : Coord n k) : (toPoly n k u).totalDegree ≤ k :=
  (mem_restrictTotalDegree _ _ _).mp ((Module.finBasis ℝ (Cut n k)).equivFun.symm u).property

lemma toPoly_injective : Function.Injective (toPoly n k) :=
  (Cut n k).subtype_injective.comp (Module.finBasis ℝ (Cut n k)).equivFun.symm.injective

lemma toPoly_surjective (P : Poly n) (h : P.totalDegree ≤ k) :
    ∃ u, toPoly n k u = P := by
  let v : Cut n k := ⟨P,(mem_restrictTotalDegree _ _ _).mpr h⟩
  refine ⟨(Module.finBasis ℝ (Cut n k)).equivFun v,?_⟩
  simp [toPoly,v]

lemma continuous_eval (x : Point n) :
    Continuous (fun u : Coord n k => eval x (toPoly n k u)) := by
  simpa only [LinearMap.coe_comp,AlgHom.toLinearMap_apply,aeval_eq_eval,Function.comp_def,
    AlgHom.coe_toLinearMap] using
    (((aeval (R := ℝ) x).toLinearMap).comp (toPoly n k)).continuous_of_finiteDimensional

lemma continuous_partial (x : Point n) (i : Fin n) :
    Continuous (fun u : Coord n k => eval x (pderiv i (toPoly n k u))) := by
  convert ((aeval (R := ℝ) x).toLinearMap.comp ((pderiv i).toLinearMap.comp
      (toPoly n k))).continuous_of_finiteDimensional using 1
  funext u
  rw [← aeval_eq_eval]
  rfl

lemma continuous_differential (x v : Point n) :
    Continuous (fun u : Coord n k => fderiv ℝ (applyPoly (toPoly n k u)) x v) := by
  simp only [direction,directional,map_sum,map_mul,eval_C]
  exact continuous_finsetSum _ fun i _ => (continuous_partial x i).mul continuous_const

def parameterMap (p d : ℕ) (u : Coord n k × Coord n l) : GridValues n p d :=
  col p d (toPoly n k u.1) (toPoly n l u.2)

lemma continuous_parameterMap : Continuous (parameterMap (n := n) (k := k) (l := l) p d) := by
  apply continuous_pi
  intro i
  exact (((continuous_eval (lattice i.1)).comp continuous_fst).mul
    ((continuous_differential (lattice i.1) (lattice i.2)).comp continuous_snd)).pow p

def parameters (n k l : ℕ) : Set (Coord n k × Coord n l) :=
  Metric.sphere 0 1 ×ˢ (Metric.sphere 0 1 ∩ {v | eval 0 (toPoly n l v) = 0})

lemma compact_parameters (n k l : ℕ) : IsCompact (parameters n k l) :=
  (isCompact_sphere _ _).prod ((isCompact_sphere _ _).inter_right
    (isClosed_eq (continuous_eval _) continuous_const))

lemma parameter_small (u : Coord n k × Coord n l) (h : k+l ≤ d/p+1) :
    small p d (toPoly n k u.1) (toPoly n l u.2) :=
  (Nat.add_le_add (toPoly_degree _) (toPoly_degree _)).trans h

lemma sphere_live {u : Coord n k} (h : u ∈ Metric.sphere (0:Coord n k) 1) :
    toPoly n k u ≠ 0 := by
  intro e
  have hh : u = 0 := toPoly_injective (e.trans (map_zero _).symm)
  simp [hh] at h

lemma parameter_live (hp : 0 < p) (h : k+l ≤ d/p+1)
    {u : Coord n k × Coord n l} (hu : u ∈ parameters n k l) :
    parameterMap p d u ≠ 0 := by
  apply col_nonzero hp (parameter_small u h) (sphere_live hu.1)
  have he : eval 0 (toPoly n l u.2) = 0 := hu.2.2
  apply Nat.pos_of_ne_zero
  intro hc
  have hh := totalDegree_eq_zero_iff_eq_C.mp hc
  rw [hh,eval_C] at he
  exact sphere_live hu.2.1 (hh.trans (by rw [he,map_zero]))

end Wave3.Weighted.EvenPowers
end
