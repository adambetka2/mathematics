module

public import Gromov.EqualMetrics.LocalRank
public import Gromov.EqualMetrics.SignedWeights

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}
open Set Gromov.Targets
open scoped ContDiff
variable {T J : Type} [Fintype T] {B : Set (Set (A T))} {hT : q < Fintype.card T}


namespace Fine
namespace Weights

variable (s : Weights hT B J) {w : Shift T} {S : Finset J} {N : ℕ}
variable {d : ℕ} {X : Type} {h : X → Shift T} {τ : X → R d} {p : Options T J d}
    {f : A T → A (Fin q)} {x : X}

def fraction (i : J) (w : Shift T) := s.r i w / ∑ᶠ j, s.r j w

def blend (h : X → Shift T) (τ : X → R d) (p : Options T J d)
    (f : A T → A (Fin q)) (x : X) (i : J) : R q :=
  let c := s.fraction i (h x+p.1)
  let a := c * (p.2 i).val (1,τ x)
  (c-a) • (f (warp (s.u i))).ofLp + a • (f (warp (s.v i))).ofLp

def result (h : X → Shift T) (τ : X → R d) (p : Options T J d)
    (f : A T → A (Fin q)) (x : X) : R q := ∑ᶠ i, s.blend h τ p f x i

lemma fraction_eq (hw : w ∈ s.window S N) (i : S) :
    s.fraction i w = s.coeff S N i w := by
  have he : Function.support (fun j => s.r j w) ⊆ S := fun j hj => hw.1 j hj
  rw [fraction,coeff,s.denom_eq hw,mass,finsum_eq_sum_of_support_subset _ he]
  exact congrArg (s.r i w / ·) (Finset.sum_coe_sort S (fun j => s.r j w)).symm

lemma result_eq (hw : h x+p.1 ∈ s.window S N) (f : A T → A (Fin q)) (τ : X → R d) :
    s.result h τ p f x = realizeMap (f ∘ warp ∘ (s.scheme S N).nodes)
      ((s.scheme S N).weight h τ (restrict S p) 1) x := by
  have he : Function.support (s.blend h τ p f x) ⊆ S := by
    intro i hi
    refine hw.1 i fun hz => hi ?_
    simp [blend,fraction,hz]
  rw [result,finsum_eq_sum_of_support_subset _ he,← Finset.sum_coe_sort,realizeMap,
    Fintype.sum_sum_type,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold blend
  rw [s.fraction_eq hw i]
  simp only [Scheme.weight,Sum.elim_inl,Sum.elim_inr,one_smul]
  rfl

lemma weight_nonneg (h : X → Shift T) (p : Options T J d) (ht : ‖τ x‖ ≤ 1) (i : S ⊕ S) :
    0 ≤ (s.scheme S N).weight h τ (restrict S p) 1 i x := by
  cases i with
  | inl i =>
    have ha := choice_bound (p.2 i) ht
    simp only [Scheme.weight,Sum.elim_inl,one_smul]
    exact sub_nonneg.mpr (mul_le_of_le_one_right (s.coeff_pos S N i _) ha.2)
  | inr i =>
    simp only [Scheme.weight,Sum.elim_inr,one_smul]
    exact mul_nonneg (s.coeff_pos S N i _) (choice_bound (p.2 i) ht).1

lemma weight_live {i : S ⊕ S} (hi : (s.scheme S N).weight h τ (restrict S p) 1 i x ≠ 0) :
    Compatible B (travel hT (h x+p.1)) ((s.scheme S N).nodes i) := by
  cases i with
  | inl i =>
    have hg : s.coeff S N i (h x+p.1) ≠ 0 := by
      intro he
      apply hi
      simp [Scheme.weight,Scheme.theta,scheme,restrict,he]
    exact (s.coeff_live i hg).1
  | inr i =>
    have hg : s.coeff S N i (h x+p.1) ≠ 0 := by
      intro he
      apply hi
      simp [Scheme.weight,Scheme.theta,scheme,restrict,he]
    exact (s.coeff_live i hg).2.1

end Weights

end Fine

end Gromov.EqualMetrics.Folding
end
