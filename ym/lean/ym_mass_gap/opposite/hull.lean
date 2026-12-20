module

public import ym_mass_gap.opposite.sphere
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Analysis.LocallyConvex.Separation

/-! Exact finite angular mixtures for every finite observation.
Compactness is proved using the finite-dimensional Carathéodory bound. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Opposite.Field
variable {I : Type} [Fintype I]

def weights (n : ℕ) := {w : Fin n → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

instance (n : ℕ) : CompactSpace (weights n) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_Icc (a := (0:Fin n → ℝ)) (b := 1)).of_isClosed_subset
  · unfold weights
    rw [Set.ofPred_and,Set.ofPred_forall]
    exact (isClosed_iInter (fun i : Fin n => isClosed_le continuous_const
      (continuous_apply i))).inter (isClosed_eq (continuous_finsetSum _ fun i _ =>
        continuous_apply i) continuous_const)
  intro w h
  exact ⟨h.1,fun i => (Finset.single_le_sum (f:=w) (fun j _ => h.1 j)
    (Finset.mem_univ i)).trans_eq h.2⟩

section
variable {Ω E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
def imageAt (f : Ω → E) (n : ℕ) :=
  Set.range (fun p : weights n × (Fin n → Ω) =>
    ∑ i, p.1.val i • f (p.2 i))

lemma hull_image (f : Ω → E) :
    convexHull ℝ (Set.range f) = ⋃ n ∈ Set.Iic (Module.finrank ℝ E+1), imageAt f n := by
  ext x
  constructor
  · intro hx
    obtain ⟨ι,fi,z,w,sub,ind,pos,one,repr⟩ := eq_pos_convex_span_of_mem_convexHull hx
    have size : Fintype.card ι ≤ Module.finrank ℝ E+1 := by
      have e := ind.card_le_finrank_succ.trans (Nat.add_le_add_right
        (Submodule.finrank_le _) 1)
      exact e
    choose g hg using fun i => sub (Set.mem_range_self i)
    let e := (Fintype.equivFin ι).symm
    have s : (fun i => w (e i)) ∈ weights (Fintype.card ι) :=
      ⟨fun i => (pos _).le,(e.sum_comp w).trans one⟩
    refine Set.mem_iUnion.mpr ⟨Fintype.card ι,Set.mem_iUnion.mpr ⟨size,
      ⟨(⟨_,s⟩,fun i => g (e i)),?_⟩⟩⟩
    simpa only [hg] using (e.sum_comp (fun j => w j • z j)).trans repr
  · intro h
    obtain ⟨n,h⟩ := Set.mem_iUnion.mp h
    obtain ⟨_,⟨⟨w,a⟩,rfl⟩⟩ := Set.mem_iUnion.mp h
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => w.property.1 i)
      w.property.2 (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self (a i)))

lemma hull_compact [TopologicalSpace Ω] [CompactSpace Ω] {f : Ω → E} (c : Continuous f) :
    IsCompact (convexHull ℝ (Set.range f)) := by
  rw [hull_image]
  apply (Set.finite_Iic _).isCompact_biUnion
  intro n _
  unfold imageAt
  apply isCompact_range
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).comp (continuous_subtypeVal.comp continuous_fst)).smul
    (c.comp ((continuous_apply i).comp continuous_snd))

end

lemma linear_test (M : Observation SU2 I) (l : StrongDual ℝ (I → ℝ)) :
    ∃ f : SU2 → ℝ, Continuous f ∧ ∀ v, l (reading M v) = raw f v / z v := by
  classical
  let a := fun i : I => l (Pi.single i (1:ℝ))
  have e (w : I → ℝ) : l w = ∑ i, a i * w i := by
    conv => lhs;rw [← Finset.univ_sum_single w,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have s : (Pi.single i (w i) : I → ℝ) = w i • Pi.single i (1:ℝ) := by
      ext k
      by_cases h : k = i <;> simp [h]
    rw [s,map_smul,smul_eq_mul,mul_comm]
  refine ⟨testFn M a,test_cont M a,fun v => ?_⟩
  have int (i) : Integrable (fun u => a i * (M.mask i u*exp (x v u))) su2Haar :=
    ci (((M.cont i).mul (ce v)).const_mul _)
  rw [e]
  unfold reading Observation.mix raw testFn
  simp_rw [amp_sq,← mul_div_assoc,integral_div,← mul_div_assoc,← Finset.sum_div,Finset.sum_mul,
    mul_assoc,integral_finsetSum _ (fun i _ => int i),integral_const_mul]

theorem shell (M : Observation SU2 I) {v : Vec} {R : ℝ} (hv : len v ≤ R) :
    reading M v ∈ convexHull ℝ (Set.range (fun a => reading M (axis R a))) := by
  have c : Continuous (fun a => reading M (axis R a)) :=
    continuous_pi fun i => (cont_reading M i).comp
      (cont_axis.comp (continuous_const.prodMk continuous_id'))
  by_contra disjoint
  obtain ⟨l,u,bound,gt⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) (hull_compact c).isClosed disjoint
  obtain ⟨f,cf,eq⟩ := linear_test M l
  apply gt.not_ge
  rw [eq]
  apply normalized_max cf hv
  intro a
  rw [← eq]
  exact (bound _ (subset_convexHull ℝ _ (Set.mem_range_self a))).le

end YMMassGap.Opposite.Field
