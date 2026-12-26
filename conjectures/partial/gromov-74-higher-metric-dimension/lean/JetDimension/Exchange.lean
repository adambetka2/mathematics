module

public import JetDimension.MixedProducts

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.JetDimension.Graded

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.HigherIsometric Module LinearMap
open scoped ContDiff
variable {n q m d k : ℕ}


variable {P : MI n → MI n → ℝ} {a b d₁ d₂ : MI n}

def Transfers (P : MI n → MI n → ℝ) (s : ℕ) : Prop :=
  ∀ (a b : MI n) (i : Fin n), 0 < deg a → 0 < deg b → deg a+deg b+1 = s →
    P (a + unitMI i) b = P a (b + unitMI i)

lemma Transfers.single (h : Transfers P d) (ha : 0 < deg a) (hb : 0 < deg b)
    (hs : deg a+deg b = d) : ∃ (i : Fin n) (w : MI n),
      0 < deg w ∧ a+b = unitMI i + w ∧ P a b = P (unitMI i) w := by
  induction a using mi_induction generalizing b with
  | base => simp at ha
  | step a i ih =>
    rw [deg_add,unit_degree] at hs
    by_cases hz : deg a = 0
    · rw [deg_null hz,zero_add]
      exact ⟨i,b,hb,rfl,rfl⟩
    obtain ⟨j,w,hw,he,hp⟩ := ih (b := b + unitMI i) (by omega)
      (by simp [deg_add]) (by rw [deg_add,unit_degree]; omega)
    rw [h a b i (by omega) hb (by omega),hp]
    exact ⟨j,w,hw,by rwa [add_right_comm,add_assoc],rfl⟩

lemma Transfers.units (h : Transfers P d) (sym : ∀ i j : Fin n,
    P (unitMI i) (unitMI j) = P (unitMI j) (unitMI i))
    {i j : Fin n} (hs : 1 + deg a = d) (he : unitMI i + a = unitMI j + b) :
    P (unitMI i) a = P (unitMI j) b := by
  by_cases hij : i = j
  · subst j
    rw [add_left_cancel he]
  have hia : unitMI j ≤ a := by
    intro l
    by_cases hl : l = j
    · subst l
      have hh := congrFun he j
      simp [unitMI,Ne.symm hij] at hh
      simp [unitMI,hh]
    · simp [unitMI,hl]
  let w := a - unitMI j
  have hw : w + unitMI j = a := funext fun l => Nat.sub_add_cancel (hia l)
  have hw' : w + unitMI i = b := by
    apply add_left_cancel (a := unitMI j)
    rw [← he,add_comm w,← hw]
    ac_rfl
  rw [← hw,← hw']
  by_cases hz : deg w = 0
  · rw [deg_null hz,zero_add,zero_add,sym]
  rw [← hw,deg_add,unit_degree] at hs
  rw [← h _ _ j (by simp) (by omega) (by simp only [unit_degree]; omega),
      ← h _ _ i (by simp) (by omega) (by simp only [unit_degree]; omega),add_comm]

lemma Transfers.equal (h : Transfers P d) (sym : ∀ i j : Fin n,
    P (unitMI i) (unitMI j) = P (unitMI j) (unitMI i))
    (ha : 0 < deg a) (hb : 0 < deg b) (h₁ : 0 < deg d₁) (h₂ : 0 < deg d₂)
    (hs : deg a+deg b = d) (he : a + b = d₁ + d₂) : P a b = P d₁ d₂ := by
  obtain ⟨i,u,_,hu,hp⟩ := h.single ha hb hs
  obtain ⟨j,v,_,hv,hq⟩ := h.single h₁ h₂ (by rw [← deg_add,← he,deg_add,hs])
  rw [hp,hq]
  exact h.units sym (by rw [← unit_degree i,← deg_add,← hu,deg_add,hs])
    (hu.symm.trans (he.trans hv))

end Wave3.JetDimension.Graded
end
