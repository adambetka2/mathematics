module

public import MassGap.Shift.Run

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open YMMassGap.Torus

namespace YMMassGap.Shift.Forest

variable {E V G : Type} [Group G] {L R : E → V}

theorem leaf (simple : ∀ i j, L i = L j → R i = R j → i = j)
    (s : Finset E) (few : s.card ≤ 3) (ne : s.Nonempty) :
    ∃ i ∈ s, (∀ j ∈ s, j ≠ i → L j ≠ L i) ∨ (∀ j ∈ s, j ≠ i → R j ≠ R i) := by
  classical
  by_contra! h
  obtain ⟨i,hi⟩ := ne
  obtain ⟨j,hj,hji,lj⟩ := (h i hi).1
  obtain ⟨k,hk,hki,rk⟩ := (h i hi).2
  obtain ⟨a,ha,haj,ra⟩ := (h j hj).2
  have nr : R j ≠ R i := fun e => hji (simple j i lj e)
  have hai : a ≠ i := fun e => nr (ra.symm.trans (congrArg R e))
  have hak : a ≠ k := fun e => nr (ra.symm.trans ((congrArg R e).trans rk))
  have hjk : j ≠ k := fun e => nr ((congrArg R e).trans rk)
  have sub : ({a,j,k,i} : Finset E) ⊆ s := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  have lt := (Finset.card_le_card sub).trans few
  simp [hai,haj,hak,hjk,hji,hki] at lt

theorem fix (simple : ∀ i j, L i = L j → R i = R j → i = j)
    (disjoint : ∀ i j, L i ≠ R j)
    (s : Finset E) (few : s.card ≤ 3) (x : E → G) :
    ∃ u : V → G, ∀ i ∈ s, x i = u (L i) * (u (R i))⁻¹ := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ne
    · exact ⟨fun _ => 1,by simp⟩
    obtain ⟨i,hi,h⟩ := leaf simple s few ne
    have sub := Finset.erase_ssubset hi
    obtain ⟨u,hu⟩ := ih _ sub ((Finset.card_le_card sub.1).trans few)
    rcases h with l | r
    · refine ⟨Function.update u (L i) (x i * u (R i)),fun j hj => ?_⟩
      rw [Function.update_of_ne (disjoint i j).symm]
      by_cases e : j = i
      · subst j
        simp
      · rw [Function.update_of_ne (l j hj e)]
        exact hu j (Finset.mem_erase.mpr ⟨e,hj⟩)
    · refine ⟨Function.update u (R i) ((x i)⁻¹ * u (L i)),fun j hj => ?_⟩
      rw [Function.update_of_ne (disjoint j i)]
      by_cases e : j = i
      · subst j
        simp
      · rw [Function.update_of_ne (r j hj e)]
        exact hu j (Finset.mem_erase.mpr ⟨e,hj⟩)

theorem orient {P Q : E → V} (color : V → ℕ)
    (black : ∀ i, color (P i) = 0 ↔ color (Q i) ≠ 0)
    (simple : ∀ i j, P i = P j → Q i = Q j → i = j)
    (forward : ∀ i j, P i = Q j → Q i ≠ P j)
    (s : Finset E) (few : s.card ≤ 3) (x : E → G) :
    ∃ u : V → G, ∀ i ∈ s, x i = u (P i) * (u (Q i))⁻¹ := by
  let l i := if color (P i) = 0 then P i else Q i
  let r i := if color (P i) = 0 then Q i else P i
  have sep (i j) : l i ≠ r j := by
    have bi : color (l i) = 0 := by
      unfold l
      split
      · assumption
      · exact not_ne_iff.mp (mt (black i).mpr (by assumption))
    have bj : color (r j) ≠ 0 := by
      unfold r
      split
      · exact (black j).mp (by assumption)
      · assumption
    intro e
    exact bj ((congrArg color e.symm).trans bi)
  have same (i j) (hl : l i = l j) (hr : r i = r j) : i = j := by
    by_cases pi : color (P i) = 0 <;> by_cases pj : color (P j) = 0 <;>
      simp only [l,r,pi,pj,ite_true,ite_false] at hl hr
    · exact simple i j hl hr
    · exact (forward i j hl hr).elim
    · exact (forward i j hr hl).elim
    · exact simple i j hr hl
  obtain ⟨u,hu⟩ := fix same sep s few (fun i => if color (P i) = 0 then x i else (x i)⁻¹)
  refine ⟨u,fun i hi => ?_⟩
  by_cases e : color (P i) = 0
  · simpa [e,l,r] using hu i hi
  · simpa [e,l,r] using congrArg Inv.inv (hu i hi)

theorem turn {n : ℕ} (p : Fin n) :
    (finRotate n p).val + n = p.val + 1 ∨ (finRotate n p).val = p.val + 1 := by
  cases n with
  | zero => exact Fin.elim0 p
  | succ n =>
    rw [coe_finRotate]
    split
    · subst p
      simp
    · exact Or.inr rfl

variable {t : ℕ}

def parity (p : Grid t) := (p.1.val + p.2.1.val + p.2.2.val) % 2

theorem flip (i : Fin 3) (p : Grid t) :
    parity p = 0 ↔ parity (spatial t i p) ≠ 0 := by
  have a := turn p.1
  have b := turn p.2.1
  have c := turn p.2.2
  fin_cases i <;> simp [parity,spatial,shift₃,-finRotate_apply] <;> omega

theorem distinct (i j : Fin 3) (p : Grid t) (h : spatial t i p = spatial t j p) :
    i = j := by
  have a := turn p.1
  have b := turn p.2.1
  have c := turn p.2.2
  fin_cases i <;> fin_cases j <;> first | rfl | (simp [spatial,shift₃,-finRotate_apply] at h; omega)

theorem twice_ne (ht : 2 ≤ t) (i j : Fin 3) (p : Grid t) :
    spatial t i (spatial t j p) ≠ p := by
  have fixed (k : Fin (2*t)) : finRotate (2*t) k ≠ k := by
    have := turn k
    omega
  have two (k : Fin (2*t)) : finRotate (2*t) (finRotate (2*t) k) ≠ k := by
    have := turn k
    have := turn (finRotate (2*t) k)
    omega
  obtain ⟨x,y,z⟩ := p
  fin_cases i <;> fin_cases j <;> simp [spatial,shift₃,-finRotate_apply,fixed,two]

theorem grid (ht : 2 ≤ t) (s : Finset (Grid t × Fin 3)) (few : s.card ≤ 3)
    (x : Torus.Slice G (Grid t)) :
    ∃ u : Grid t → G, ∀ e ∈ s, x e = u e.1 * (u (spatial t e.2 e.1))⁻¹ := by
  apply orient (P:=Prod.fst) (Q:=fun e => spatial t e.2 e.1) parity
    (fun e => flip _ _) _ _ s few x
  · rintro ⟨p,i⟩ ⟨q,j⟩ (rfl : p = q) h
    exact Prod.ext rfl (distinct i j p h)
  · rintro ⟨p,i⟩ ⟨q,j⟩ (ep : p = spatial t j q)
    exact ep.symm ▸ twice_ne ht i j q

end YMMassGap.Shift.Forest
