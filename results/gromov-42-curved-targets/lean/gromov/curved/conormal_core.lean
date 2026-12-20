module

public import gromov.curved.conormal_transport

@[expose] public section

/-! The horizontal core of a bounded prime inherits every vertical derivative, including derivatives at the map value. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

namespace Ambient
open Gromov.Jets
variable {n q : ℕ}

variable {P : Ideal (Pol n q)} {i : Fin n} {f : Pol n q}

def Persists (i : Fin n) (P : Ideal (Pol n q)) (f : Pol n q) :=
  ∀ m : ℕ, (horizontal q i)^[m] f ∈ P

lemma Persists.next (h : Persists i P f) : Persists i P (horizontal q i f) :=
  fun m => by rw [← Function.iterate_succ_apply]; exact h _

lemma Invariant.persists (h : Invariant P) (i : Fin n) (hf : f ∈ I n q) :
    Persists i P f := by
  obtain ⟨Q,hq,hl,hs⟩ := h
  intro m
  apply hl
  induction m with
  | zero => exact hq.1.2 hf
  | succ m ih => rw [Function.iterate_succ_apply']; exact hs i _ ih

def along (i : Fin n) (a : MI n) (m : ℕ) := a + m • unitMI i

lemma advance (a : MI n) (i : Fin n) (m : ℕ) :
    along i a (m+1) = along i a m + unitMI i := by
  unfold along
  rw [add_nsmul,one_nsmul,add_assoc]

lemma longer (a : MI n) (i : Fin n) (m : ℕ) : deg (along i a m) = deg a + m := by
  induction m with
  | zero => simp [along]
  | succ m ih => rw [advance,deg_step,ih,Nat.add_assoc]

lemma below (hb : Bounded P) (h : Persists i P f) (l : Fin q) (a : MI n) :
    hit l a f ∈ P := by
  let V := fun j => hit l (along i a j)
  have hc : ∀ j g, V (j+1) (horizontal q i g) =
      horizontal q i (V (j+1) g) + V j g := by
    intro j g
    simp only [V,advance,shift]
  obtain ⟨b,hb⟩ := hb
  have he (j : ℕ) (hj : 0 < j) : along i a j ≠ 0 := by
    intro hh
    have := longer a i j
    rw [hh,show deg (0 : MI n) = 0 by simp [deg]] at this
    omega
  suffices V 0 f ∈ P by simpa [V,along] using this
  refine Surface.descend (C := Persists i P) hc (fun _ hx => hx.next)
    (k := b+1) ?_ h (m := f.vars.sup height + 1) ?_ 0
  · intro j hj g hg
    unfold V hit
    rw [side_pos l (he j (by omega))]
    exact hb (l,along i a j) (by change b ≤ deg (along i a j); rw [longer]; omega) _ (hg 0)
  · intro j hj
    unfold V hit
    rw [side_pos l (he j (by omega)),Derivation.restrictScalars_apply]
    apply pderiv_eq_zero_of_notMem_vars
    intro ht
    have hx : deg (along i a j) ≤ f.vars.sup height := Finset.le_sup (f := height) ht
    rw [longer] at hx
    omega

lemma Persists.vertical (h : Persists i P f) (hb : Bounded P) (l : Fin q) (a : MI n) :
    Persists i P (hit l a f) := by
  intro m
  induction m generalizing a f with
  | zero => exact below hb h l a
  | succ m ih =>
    by_cases hz : a i = 0
    · rw [Function.iterate_succ_apply,← commute_low i l a hz]
      exact ih h.next a
    have hle : unitMI i ≤ a := by
      intro j
      by_cases hj : j = i
      · subst j; simp [unitMI]; omega
      simp [unitMI,hj]
    let r := a - unitMI i
    have ha : a = r + unitMI i := funext fun j => (Nat.sub_add_cancel (hle j)).symm
    rw [ha,Function.iterate_succ_apply]
    have he := shift i l r f
    rw [show horizontal q i (hit l (r + unitMI i) f) =
      hit l (r + unitMI i) (horizontal q i f) - hit l r f from eq_sub_of_add_eq he.symm]
    have hs (m : ℕ) (u v : Pol n q) :
        (horizontal q i)^[m] (u-v) = (horizontal q i)^[m] u - (horizontal q i)^[m] v := by
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply',ih,map_sub,
          Function.iterate_succ_apply',Function.iterate_succ_apply']
    rw [hs]
    exact P.sub_mem (ih h.next _) (ih h _)

end Ambient

end Gromov.Curved.Conormal
end
