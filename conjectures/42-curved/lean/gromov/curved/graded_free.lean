module

public import gromov.curved.graded_core

@[expose] public section

/-! Horizontal stability can be passed to a prime with completely free positive map derivatives. Minimality over the original ideal is not asserted. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

namespace Ambient
open Gromov.Jets
variable {n q : ℕ}


variable {P : Ideal (Pol n q)}

def mobile (P : Ideal (Pol n q)) :=
  ∀ l a, a ≠ 0 → ∀ f ∈ P, diff (l,a) f ∈ P

lemma core_persists {f : Pol n q} (hf : f ∈ core (horizontal q) P) (i : Fin n) : Persists i P f := by
  intro m
  apply core_le (D := horizontal q)
  induction m with
  | zero => exact hf
  | succ m ih => rw [Function.iterate_succ_apply']; exact core_stable i _ ih

lemma core_hit (hn : 0 < n) (hb : Bounded P) (l : Fin q) (a : MI n) {f : Pol n q}
    (hf : f ∈ core (horizontal q) P) : hit l a f ∈ core (horizontal q) P := by
  intro w
  induction w generalizing a f with
  | nil => exact below hb (core_persists hf ⟨0,hn⟩) l a
  | cons i w ih =>
    rw [repeatD]
    by_cases hz : a i = 0
    · rw [← commute_low i l a hz]
      exact ih a (core_stable i _ hf)
    have hle : unitMI i ≤ a := by
      intro j
      by_cases hj : j = i
      · subst j; simp [unitMI]; omega
      simp [unitMI,hj]
    let r := a - unitMI i
    have ha : a = r + unitMI i := funext fun j => (Nat.sub_add_cancel (hle j)).symm
    rw [ha]
    have he := shift i l r f
    have hh := ih (r+unitMI i) (core_stable i _ hf)
    rw [he,repeat_add] at hh
    exact (P.add_mem_iff_left (ih r hf)).mp hh

theorem free_prime (hn : 0 < n) (hp : P.IsPrime) (hb : Bounded P) (h : Invariant P) :
    ∃ Q : Ideal (Pol n q), Q.IsPrime ∧ I n q ≤ Q ∧ Q ≤ P ∧
      Stable (horizontal q) Q ∧ mobile Q := by
  obtain ⟨J,hj,hjp,hs⟩ := h
  obtain ⟨Q,hq,hl⟩ := Ideal.exists_minimalPrimes_le
    (core_le (P := P) (D := horizontal q))
  refine ⟨Q,hq.1.1,hj.1.2.trans ((into_core hjp hs).trans hq.1.2),hl,
    fun i => minimal_stable hq _ (core_stable i),fun l a ha f hf => ?_⟩
  have he := minimal_stable hq (hit l a) (fun _ hx => core_hit hn hb l a hx) f hf
  rwa [hit,side_pos l ha,Derivation.restrictScalars_apply] at he

end Ambient

end Gromov.Curved.Conormal
end
