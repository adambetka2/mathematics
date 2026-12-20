module

public import gromov.rigidity.constant
public import gromov.rigidity.quadratic

@[expose] public section

/-! Formal rigidity below the strict threshold. Only the original realization needs free derivatives. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Rigidity
open Gromov.Jets

open Gromov.Theory Matrix
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
    {F : Frame n K} {x y : Theory.Stream n q K}
    {ξ : Fin n → K}

theorem rigid_field (hn : 2 ≤ n) (hq : q < slots n)
    (hx : Theory.Chain F x) (hy : Theory.Chain F y)
    (hm : Mobile x) (h : Equal x y) :
    ∃ B : Matrix (Fin q) (Fin q) K, Bᵀ * B = 1 ∧ (∀ i t r, F.D i (B t r) = 0) ∧
      ∀ a : MI n, a ≠ 0 → (fun r => y r a) = B *ᵥ (fun r => x r a) := by
  obtain ⟨B,hB,hb⟩ := affine hn hq hx hy hm h
  let i : Fin n := ⟨0,by omega⟩
  have hi : unitMI i ≠ 0 := by intro he; simpa [he,deg] using units i
  exact ⟨B,orthogonal hx hm h i B (hB i) (hb _ hi),hB,fun a ha => funext (hb a ha)⟩

def gram {L : Type} [CommRing L] (x : Theory.Stream n q L) (a b : MI n) :=
  ∑ r, x r a * x r b

theorem same_gram (hn : 2 ≤ n) (hq : q < slots n)
    (hx : Theory.Chain F x) (hy : Theory.Chain F y)
    (hm : Mobile x) (h : Equal x y) {a b : MI n} (ha : a ≠ 0) (hb : b ≠ 0) :
    gram y a b = gram x a b := by
  obtain ⟨B,hB,_,he⟩ := rigid_field hn hq hx hy hm h
  change (fun r => y r a) ⬝ᵥ (fun r => y r b) = (fun r => x r a) ⬝ᵥ (fun r => x r b)
  rw [he a ha,he b hb,dotProduct_mulVec,vecMul_mulVec,hB,vecMul_one]

end Gromov.Rigidity
end
