module

public import WeightedPullbacks.WeightedMotion

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Pullbacks.Frame

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Module LinearMap
open scoped ContDiff
variable {n a d k : ℕ}

abbrev Source (n a d : ℕ) := Vec n × Vec a × Vec d
abbrev Target (n : ℕ) := Vec n × Form n

def principal (l : Fin n) (c : Assignment a d) (w : Maps n a) (z : Maps n d) :
    Source n a d →ₗ[ℝ] Target n where
  toFun x := (project (top (flux c w z)) x.2.2, leading l x.1 +
    changeForm c w z x.2.1 - shapeForm (flux c w z) x.2.2)
  map_add' x y := by
    refine Prod.ext (map_add _ _ _) ?_
    have he (r : Fin d) : coeff (x.2.1+y.2.1) (c r) =
        coeff x.2.1 (c r) + coeff y.2.1 (c r) := by cases c r <;> simp [coeff]
    funext t
    simp only [Prod.fst_add,Prod.snd_add, map_add, Pi.add_apply, Pi.sub_apply,changeForm,
      shapeForm,he,mul_add,add_mul,Finset.sum_add_distrib]
    ring
  map_smul' s x := by
    refine Prod.ext (map_smul _ _ _) ?_
    have he (r : Fin d) : coeff (s • x.2.1) (c r) =
        s * coeff x.2.1 (c r) := by cases c r <;> simp [coeff]
    funext t
    simp only [Prod.smul_fst,Prod.smul_snd, map_smul, Pi.add_apply, Pi.sub_apply,changeForm,
      shapeForm,he,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sub,mul_add,Finset.mul_sum]
    apply congrArg₂ (· - ·)
    · apply congrArg₂ (· + ·) rfl
      exact Finset.sum_congr rfl fun _ _ => by ring
    · exact Finset.sum_congr rfl fun _ _ => by ring

def Ready (l : Fin n) (c : Assignment a d) (w : Maps n a) (z : Maps n d) : Prop :=
  Function.Surjective (principal l c w z) ∧ ∀ i, 0 < w i 0

lemma flux_initial (c : Assignment a d) (z : Maps n d) :
    flux c (initial n a) z = directions z := by
  have he (r : Fin d) : root (initial n a) (c r) = oneJet := by cases c r <;> rfl
  have h : times (oneJet : Scalar n ℝ) oneJet = oneJet := funext (mul_oneJet _)
  funext r i b
  simp only [flux,he,h,mul_oneJet]
  rfl

lemma shape_directions (z : Maps n d) (v : Vec d) (t : SymSlotP n 2) :
    shapeForm (directions z) v t = 2 * ∑ r, v r * second z r t := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [drift,directions,delta,Pi.add_apply,zero_add,second,orderTwo,
    add_comm (unitMI (repT t 1)) (unitMI (repT t 0))]
  ring

lemma principal_initial (c : Assignment a d) (l : Fin n) (z : Maps n d)
    (p : Vec n) (w : Vec a) (v : Vec d) :
    principal l c (initial n a) z (p, (2 : ℝ)⁻¹ • w, v) =
      (project (gradient z) v, planes c l (gradient z) (p,w) -
        (2 : ℝ) • ∑ r, v r • second z r) := by
  have he (r : Fin d) : root (initial n a) (c r) 0 = 1 := by cases c r <;> simp [root,initial,oneJet]
  have hw (r : Fin d) : coeff ((2 : ℝ)⁻¹ • w) (c r) = (2 : ℝ)⁻¹ * coeff w (c r) := by
    cases c r <;> simp [coeff]
  simp only [principal,LinearMap.coe_mk,AddHom.coe_mk,flux_initial,top_directions,planes_apply,
    Prod.mk.injEq,true_and]
  funext t
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,Finset.sum_apply,shape_directions,
    changeForm,hw,he,gram,times_zero,square,gradient,delta,zero_add]
  congr 2
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma ready_initial {c : Assignment a d} {l : Fin n} {z : Maps n d}
    (h : Rich c l z) : Ready l c (initial n a) z := by
  refine ⟨?_,fun i => by simp [initial,oneJet]⟩
  rintro ⟨v,g⟩
  obtain ⟨u,hu⟩ := h.onto v
  obtain ⟨p,w,r,hr,he⟩ := h.fill (g + (2 : ℝ) • ∑ j, u j • second z j)
  refine ⟨(p,(2 : ℝ)⁻¹ • w,u+r),?_⟩
  rw [principal_initial,map_add,hu,hr,he]
  simp only [add_zero,Pi.add_apply,add_smul,Finset.sum_add_distrib,smul_add,add_assoc,
    add_sub_cancel_right]

lemma Ready.onto {l : Fin n} {c : Assignment a d} {w : Maps n a} {z : Maps n d}
    (h : Ready l c w z) : Function.Surjective (project (top (flux c w z))) := by
  intro u
  obtain ⟨x,hx⟩ := h.1 (u,0)
  exact ⟨x.2.2,congrArg Prod.fst hx⟩

end Wave3.Pullbacks.Frame
end
