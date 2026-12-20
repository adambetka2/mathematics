module

public import gromov.curved.degeneration.truncate

@[expose] public section

/-! Every prescribed finite set of coordinates can be kept fixed while moving a further target coefficient on the smaller component. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Degeneration

open Gromov.Jets Ambient Ambient.Graded MvPolynomial Coisotropic
variable {n q : ℕ} {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {P Q : Ideal (Pol n q)} {J : Ideal (Symb n q)}

variable (E : Finset (Address n q))

variable (S : Set (Address n q))
open Classical

def Background (S : Set (Address n q)) : Prop :=
  ∀ a ∈ S, ∃ j, a = Sum.inr j

def Holds (p : Pol n q →+* K) (δ : Derivation ℚ K K) :=
  ∀ f : Pol n q, (∀ a ∈ f.vars, a ∈ S) → δ (p f) = 0

lemma retained {f : Pol n q} (h : (∀ a ∈ f.vars, a ∈ S)) : truncate S f = f := by
  have hh : (eval₂Hom C X : Pol n q →+* Pol n q) = RingHom.id _ := by
    ext <;> simp
  change truncate S f = RingHom.id _ f
  rw [← hh]
  apply eval₂Hom_congr' rfl _ rfl
  rintro (t|j) hi _
  · rfl
  exact ite_eq_left (h _ hi)

theorem free_target (hs : Independent P S) (hbg : Background S)
    (hP : P.IsPrime) (hb : Bounded P) (hl : RingHom.ker p ≤ P)
    (hu : ¬Bounded (RingHom.ker p)) :
    ∃ δ : Derivation ℚ K K, Holds (retain E S) p δ ∧
      ∃ j : Component q × MI q, Sum.inr j ∉ retain E S ∧ δ (p (X (.inr j))) ≠ 0 := by
  have hh : Bounded (RingHom.ker (p.comp (truncate (retain E S)))) :=
    over_independent E S hP (RingHom.ker_isPrime p) hb hl hs
  let T := retain E S
  obtain ⟨b,hb⟩ := hh
  unfold Bounded at hu
  push Not at hu
  obtain ⟨t,ht,f,hf,hn⟩ := hu (b + E.sup Ambient.height + 1)
  obtain ⟨δ,hδ⟩ := extend (p := p.comp (truncate T)) (Slice.partialAt t.1 t.2)
    (hb t (by omega))
  have hr (g) : δ (p (truncate T g)) = p (truncate T (Ambient.diff t g)) := hδ g
  have hfix : Holds (retain E S) p δ := by
    intro g hg
    have hz : Ambient.diff t g = 0 := by
      apply pderiv_eq_zero_of_notMem_vars
      intro hi
      have hte : Sum.inl t ∈ E := by
        rcases hg _ hi with hi|hi
        · exact hi
        obtain ⟨j,hj⟩ := hbg _ hi
        contradiction
      have hh : deg t.2 ≤ E.sup Ambient.height := Finset.le_sup (f := Ambient.height) hte
      omega
    have he := hr g
    rwa [retained T hg,hz,map_zero,map_zero] at he
  refine ⟨δ,hfix,?_⟩
  by_contra! h
  have hv (a : Address n q) : δ (p (X a)) = p (Ambient.diff t (X a)) := by
    have hx := hr (X a)
    rw [← trim_diff] at hx
    rcases a with t|j
    · simpa only [truncate,eval₂Hom_X',trim] using hx
    by_cases hj : Sum.inr j ∈ T
    · simpa only [truncate,eval₂Hom_X',trim,ite_eq_left hj] using hx
    simp [h j hj,Ambient.diff,pderiv_X]
  have he (g) : δ (p g) = p (Ambient.diff t g) := by
    induction g using MvPolynomial.induction_on with
    | C a => rw [hfix _ (by simp)]; simp [Ambient.diff]
    | add a b ha hb => rw [map_add,map_add,ha,hb]; simp only [Ambient.diff,map_add]
    | mul_X a i ha =>
      rw [map_mul,Derivation.leibniz,ha,hv,smul_eq_mul,smul_eq_mul]
      simp only [Ambient.diff,pderiv_mul,map_add,map_mul]
      ring
  exact hn (show p (Ambient.diff t f) = 0 by rw [← he,show p f = 0 from hf,map_zero])

end Gromov.Curved.Conormal.Degeneration
end
