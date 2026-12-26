module

public import WeightedPullbacks.PrincipalMap

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Pullbacks.Frame

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Module LinearMap
open scoped ContDiff
variable {n a d k : ℕ}

variable {c : Assignment a d} {l : Fin n} {w W : Maps n a} {z V : Maps n d}

def Matches (v u : Maps n d) (m : ℕ) := ∀ r b, deg b < m → v r b = u r b

lemma Matches.mono {u v : Maps n d} {r s : ℕ} (h : Matches u v r) (hs : s ≤ r) :
    Matches u v s := fun i b hb => h i b (hb.trans_le hs)

lemma Matches.plus {u v : Maps n d} {m : ℕ} (h : Low v m) : Matches (u+v) u m :=
  fun i b hb => by simp [h i b hb]

lemma matches_input (hw : Matches W w 3) (hz : Matches V z 3) (o : Option (Fin a))
    (r : Fin d) (i j : Fin n) :
    root W o 0 = root w o 0 ∧ root W o (unitMI i) = root w o (unitMI i) ∧
    delta j (V r) 0 = delta j (z r) 0 ∧
    delta j (V r) (unitMI i) = delta j (z r) (unitMI i) := by
  have he : deg (unitMI i) = 1 := by simp [unitMI,deg]
  have hr (b : MI n) (hb : deg b < 3) : root W o b = root w o b := by
    cases o with
    | none => rfl
    | some k => exact hw k b hb
  exact ⟨hr _ (by simp [deg]),hr _ (by omega),hz r _ (by simp [unitMI,deg]),
    hz r _ (by rw [deg_step,he]; decide)⟩

lemma Ready.matches (h : Ready l c w z) (hw : Matches W w 3) (hz : Matches V z 3) :
    Ready l c W V := by
  have ha (r : Fin d) (i j : Fin n) :
      flux c W V r j 0 = flux c w z r j 0 ∧
      flux c W V r j (unitMI i) = flux c w z r j (unitMI i) := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := matches_input hw hz (c r) r i j
    simp only [flux,order_one,times_zero,h₁,h₂,h₃,h₄,and_self]
  have ht : top (flux c W V) = top (flux c w z) := funext fun r => funext fun i => (ha r i i).1
  have hs : shapeForm (flux c W V) = shapeForm (flux c w z) := by
    funext v t
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [drift,Pi.add_apply,delta,zero_add,(ha r _ _).2]
  have hc : changeForm c W V = changeForm c w z := by
    funext u t
    refine Finset.sum_congr rfl fun r _ => ?_
    have he (j : Fin n) := matches_input hw hz (c r) r l j
    simp only [gram,times_zero,(he l).1,(he _).2.2.1]
  have he : principal l c W V = principal l c w z := by
    apply LinearMap.ext
    intro x
    simp only [principal,LinearMap.coe_mk,AddHom.coe_mk,ht,hs,hc]
  exact ⟨he.symm ▸ h.1,fun i => (hw i 0 (by simp [deg])).symm ▸ h.2 i⟩

lemma nonlinear_pulse (h : Ready l c w z) (α : MI n) (hm : 3 ≤ deg α)
    (g : Form n) :
    ∃ (W : Maps n a) (V : Maps n d), Low W (deg α) ∧ Low V (deg α) ∧
      ∀ b : MI n, priority l b ≤ priority l α → ∀ t,
        rows c (squaredJet (w+W)) (z+V) t b =
          rows c (squaredJet w) z t b + if b = α then g t else 0 := by
  obtain ⟨⟨p,x,v⟩,he⟩ := h.1 (0,g)
  have hv : project (top (flux c w z)) v = 0 := congrArg Prod.fst he
  have hg : leading l p + changeForm c w z x - shapeForm (flux c w z) v = g :=
    congrArg Prod.snd he
  let f : MI n → Vec n := fun b => if b = α + unitMI l then p else 0
  have hf (b : MI n) (hb : deg b ≤ deg α) : f b = 0 := by
    have hne : b ≠ α + unitMI l := by
      intro hba
      rw [hba,deg_step] at hb
      omega
    simp [f,hne]
  obtain ⟨V,hV,hM⟩ := move_prescribe _ h.onto α v hv f hf
  have hl : Low V (deg α) := by
    intro r b hb
    rw [hV r _ hb.le]
    exact low_impulse α v r b hb
  refine ⟨impulse α x,V,low_impulse α x,hl,fun b hb t => ?_⟩
  have hdeg : deg b ≤ deg α := by have := prior hb; omega
  have hle (j : Fin n) : deg (b + unitMI j) ≤ deg α + 1 := by rw [deg_step]; omega
  rw [expansion c w z (low_impulse α x) hl hm t b hdeg, hM _ _ (hle _),hM _ _ (hle _)]
  have he' := congrFun hg t
  rw [Pi.sub_apply,Pi.add_apply] at he'
  have hf' (i j : Fin n) : f (b + unitMI j) i =
      if b = α ∧ j = l then p i else 0 := by simp [f,distinguish hb,ite_apply]
  have hvt : vectors V b = if b = α then v else 0 := by
    funext r
    simp [vectors,hV r b hdeg,impulse,ite_apply]
  have hxt : vectors (impulse α x) b = if b = α then x else 0 := by
    funext r
    simp [vectors,impulse,ite_apply]
  rw [hf',hf',hvt,hxt]
  by_cases hba : b = α
  · simp only [hba, ↓reduceIte,true_and]
    change _ + leading l p t - _ = _
    linarith
  · have hc (r : Fin d) : coeff (0 : Vec a) (c r) = 0 := by cases c r <;> rfl
    simp [hba,changeForm,shapeForm,hc]

end Wave3.Pullbacks.Frame
end
