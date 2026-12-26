module

public import Gromov.EqualMetrics.WeightedMaps

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}
open Set Gromov.Targets
open scoped Manifold ContDiff
variable {T J : Type} [Fintype T] [Fintype J] {d : ℕ}
variable {B : Set (Set (A T))} {Z : Shift T → A T} {W : Set (Shift T)}
  (s : Scheme T J B Z W)
variable {h : R n → Shift T} {τ : R n → R d} {x l : R n} {I : Set J}
  {p : Params T J d}


def Scheme.nodes (j : J ⊕ J) : A T := Sum.elim s.u s.v j

def Scheme.theta {X : Type} (h : X → Shift T) (τ : X → R d) (p : Params T J d)
    (i : J) (x : X) : ℝ := s.β i (h x + p.1) * p.2 i (1,τ x)

def Scheme.weight {X : Type} (h : X → Shift T) (τ : X → R d) (p : Params T J d)
    (μ : ℝ) (i : J ⊕ J) (x : X) : ℝ :=
  μ • Sum.elim (fun j => s.r j (h x+p.1) - s.theta h τ p j x) (fun j => s.theta h τ p j x) i

variable {μ : ℝ}

lemma Scheme.weight_sum {X : Type} {h : X → Shift T} (τ : X → R d) {p : Params T J d}
    {x : X} (hw : h x+p.1 ∈ W) (μ : ℝ) :
    ∑ i, s.weight h τ p μ i x = μ := by
  simp only [weight,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,← Finset.mul_sum,
    Finset.sum_sub_distrib,s.total _ hw,sub_add_cancel,smul_eq_mul,mul_one]

lemma Scheme.weight_smooth (hh : ContDiffAt ℝ ∞ h x) (ht : ContDiffAt ℝ ∞ τ x)
    (p : Params T J d) (μ : ℝ) (i : J ⊕ J) : ContDiffAt ℝ ∞ (s.weight h τ p μ i) x := by
  have hc : ContDiffAt ℝ ∞ (fun w => h w + p.1) x := hh.add contDiffAt_const
  have ha (j : J) : ContDiffAt ℝ ∞ (s.theta h τ p j) x :=
    ((s.smooth_β j).contDiffAt.comp x hc).mul
      ((p.2 j).contDiff.contDiffAt.comp x (contDiffAt_const.prodMk ht))
  cases i with
  | inl i => exact (contDiffAt_const (c := μ)).smul (((s.smooth_r i).contDiffAt.comp x hc).sub (ha i))
  | inr i => exact (contDiffAt_const (c := μ)).smul (ha i)

lemma Scheme.slope_live (hh : ContDiffAt ℝ ∞ h x) (ht : ContDiffAt ℝ ∞ τ x) {i : J ⊕ J}
    (hi : slope (s.weight h τ p μ) x l i ≠ 0) : Compatible B (Z (h x+p.1)) (s.nodes i) := by
  have hc : ContDiffAt ℝ ∞ (fun w => h w + p.1) x := hh.add contDiffAt_const
  have hβ (j : J) : DifferentiableAt ℝ (fun y => s.β j (h y+p.1)) x :=
    ((s.smooth_β j).contDiffAt.comp x hc).differentiableAt (by simp)
  have hr (j : J) : DifferentiableAt ℝ (fun y => s.r j (h y+p.1)) x :=
    ((s.smooth_r j).contDiffAt.comp x hc).differentiableAt (by simp)
  have hp (j : J) : DifferentiableAt ℝ (fun y => p.2 j (1,τ y)) x :=
    (p.2 j).differentiableAt.comp x ((differentiableAt_const (1:ℝ)).prodMk
      (ht.differentiableAt (by simp)))
  have ht' (j : J) : DifferentiableAt ℝ (s.theta h τ p j) x := (hβ j).mul (hp j)
  have hz (j : J) (he : s.β j (h x+p.1) = 0) : fderiv ℝ (s.theta h τ p j) x = 0 := by
    have hm : IsLocalMin (fun y => s.β j (h y+p.1)) x :=
      Eventually.of_forall fun _ => he.trans_le (s.pos_β _ _)
    unfold theta
    rw [fderiv_fun_mul (hβ j) (hp j),hm.fderiv_eq_zero,he,zero_smul,smul_zero,add_zero]
  cases i with
  | inr i =>
    by_cases hb : s.β i (h x+p.1) = 0
    · exfalso
      apply hi
      change fderiv ℝ (fun y => μ • s.theta h τ p i y) x l = 0
      rw [fderiv_fun_const_smul (ht' i),hz i hb,smul_zero]
      rfl
    · exact (s.live i _ hb).2
  | inl i =>
    by_cases hb : s.β i (h x+p.1) = 0
    · by_cases hr' : s.r i (h x+p.1) = 0
      · have hm : IsLocalMin (fun y => s.r i (h y+p.1)) x :=
          Eventually.of_forall fun _ => hr'.trans_le (s.pos_r _ _)
        exfalso
        apply hi
        change fderiv ℝ (fun y => μ • (s.r i (h y+p.1) - s.theta h τ p i y)) x l = 0
        rw [fderiv_fun_const_smul ((hr i).fun_sub (ht' i)),fderiv_fun_sub (hr i) (ht' i),
          hz i hb,hm.fderiv_eq_zero,sub_zero,smul_zero]
        rfl
      · exact (s.near i _ hr').1
    · exact (s.live i _ hb).1

lemma Scheme.weight_profile (h : R n → Shift T) (τ : R n → R d) (p : Params T J d) (μ : ℝ) :
    average s.nodes (s.weight h τ p μ) = fun x => μ • s.profile h τ p x := by
  funext x
  have he (i : J) : p.2 i (s.column h τ p.1 i x) = s.theta h τ p i x := by
    rw [column,map_smul]
    rfl
  simp only [average,weight,nodes,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,smul_eq_mul,
    mul_smul,sub_smul,profile,base,he,dir,smul_sub,Finset.sum_sub_distrib,← Finset.smul_sum]
  module

lemma Scheme.source_injective (hh : ContDiffAt ℝ ∞ h x) (ht : ContDiffAt ℝ ∞ τ x)
    (hμ : 0 < μ) (hi : Function.Injective (fderiv ℝ (s.profile h τ p) x)) :
    Function.Injective (fderiv ℝ (average s.nodes (s.weight h τ p μ)) x) := by
  have hd : DifferentiableAt ℝ (s.profile h τ p) x := by
    have hh' := (s.profile_smooth hh ht p).comp x
      (contDiffAt_const.prodMk contDiffAt_id : ContDiffAt ℝ ∞ (fun y => (p,y)) x)
    exact hh'.differentiableAt (by simp)
  rw [s.weight_profile,fderiv_fun_const_smul hd]
  intro a b hab
  exact hi (smul_right_injective (A T) hμ.ne' hab)

end Gromov.EqualMetrics.Folding
end
