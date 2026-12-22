module

public import Gromov.TheoryResult.Generic

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Theory
open Gromov.Jets

variable {n q : ℕ} {S K : Type} [Field K] [CharZero K]

variable [Fintype S] {F : Frame n K} {x : Theory.Stream n q K}

theorem independent_constants (hx : Chain F x) (hm : Mobile x)
    (i : Fin n) (c : S → K) (hc : ∀ s, F.D i (c s) = 0)
    (v : Fin q → K) (w : S → K)
    (h : (∑ r, v r • d (x r (unitMI i))) + (∑ s, w s • d (c s)) = 0) : ∀ r, v r = 0 := by
  classical
  let A := F.system (Sum.elim (d ∘ c) (fun r => d (x r 0))) 0
  let p : Option S → ((S ⊕ Fin q) → K) → K := fun j u =>
    j.elim (∑ r, v r * u (.inr r)) (fun s => u (.inl s))
  have hf : A.Free Sum.inr := hm.free hx _ _ _ (fun _ => rfl)
  let ξ : Fin n → K := fun _ => 1
  have hh (j) : A.Gives ξ 0 (p j) := by
    cases j with
    | some s =>
      have he := A.first (ξ := ξ) i (.inl s) rfl
      simpa only [A,Frame.system,Frame.jet_unit,Sum.elim_inl,Function.comp_apply,act_d,
        hc,map_zero,ξ,one_mul,p,Option.elim_some] using he
    | none =>
      have he (r) : A.Gives ξ (v r • d (x r (unitMI i))) (fun u => v r * u (.inr r)) := by
        have ha := (A.first (ξ := ξ) i (.inr r) rfl).smul (v r)
        unfold Chain at hx
        simpa only [A,Frame.system,Frame.jet_unit,Sum.elim_inr,act_d,hx,zero_add,ξ,one_mul] using ha
      have ha (s) : A.Gives ξ (w s • d (c s)) (fun _ => (0 : K)) := by
        simpa only [A,Frame.system,Frame.jet_zero,Sum.elim_inl,Function.comp_apply,
          Pi.zero_apply,mul_zero] using (A.light (ξ := ξ) (.inl s) rfl).smul (w s)
      have hr := (System.Gives.sum he).add (System.Gives.sum ha)
      rw [h] at hr
      simp only [Finset.sum_const_zero,add_zero] at hr
      exact hr
  intro r
  obtain ⟨z,hz⟩ := System.compare hh hf (fun z hz => funext fun s => hz (some s)) (.inr r)
  simpa [p,Pi.single_apply,mul_ite] using (hz none).symm

end Gromov.Theory
end
