module

public import gromov.theory_result.repeat_result

@[expose] public section

/-! First and second derivatives in one matrix. The auxiliary columns record a symmetric product with the chosen covector. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Rigidity
open Gromov.Jets

open Gromov.Theory Matrix
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
    {F : Frame n K} {x y : Theory.Stream n q K}
    {ξ : Fin n → K}

abbrev Index (n : ℕ) := Fin n ⊕ SymSlot n
abbrev Space (n : ℕ) (K : Type) := Fin n → K

def order : Index n → MI n := Sum.elim unitMI pairIndex

lemma units (i : Fin n) : deg (unitMI i) = 1 := by simp [deg,unitMI]

lemma order_inj (n : ℕ) : Function.Injective (order (n := n)) := by
  rintro (i|s) (j|t) h
  · exact congrArg Sum.inl (unit_inj h)
  · have := congrArg deg h; simp [order,units,pair_degree] at this
  · have := congrArg deg h; simp [order,units,pair_degree] at this
  · exact congrArg Sum.inr (pair_injective h)

lemma pair_mk (i j : Fin n) : pairIndex (Sym2.mk i j) = unitMI i + unitMI j := by
  unfold pairIndex
  rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out (Sym2.mk i j)) with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  · rw [a,b,add_comm]

def U (x : Theory.Stream n q K) (i : Fin n) (r : Fin q) := x r (unitMI i)
def H (x : Theory.Stream n q K) (i j : Fin n) (r : Fin q) := x r (unitMI i + unitMI j)
def block (x : Theory.Stream n q K) := Matrix.of fun s r => x r (order s)

def G (x : Theory.Stream n q K) (i j : Fin n) : K := ∑ r, U x i r * U x j r
def Equal (x y : Theory.Stream n q K) := ∀ i j, G x i j = G y i j

omit [Field K] [CharZero K] in
lemma symm (x : Theory.Stream n q K) (i j : Fin n) : H x i j = H x j i := by
  funext r
  rw [H,H,add_comm]

lemma du (h : Theory.Chain F x) (i j : Fin n) (r : Fin q) :
    F.D i (U x j r) = H x i j r := by rw [U,h,H,add_comm]

lemma dx (h : Theory.Chain F x) (i : Fin n) (r : Fin q) :
    F.D i (x r 0) = U x i r := by rw [h,zero_add]; rfl

def sym (ξ : Space n K) : Space n K →ₗ[K] (Index n → K) where
  toFun w := Sum.elim 0 fun s => ξ s.out.1 * w s.out.2 + ξ s.out.2 * w s.out.1
  map_add' := by
    intro w z
    ext (i|s) <;> simp; ring
  map_smul' := by
    intro a w
    ext (i|s) <;> simp; ring

omit [CharZero K] in
lemma sym_pair (w : Space n K) (i j : Fin n) :
    sym ξ w (.inr (Sym2.mk i j)) = ξ i * w j + ξ j * w i := by
  simp only [sym,LinearMap.coe_mk,AddHom.coe_mk,Sum.elim_inr]
  rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out (Sym2.mk i j)) with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  · rw [a,b,add_comm]

lemma sym_constant (h : Fixed ξ) : Constant (sym ξ) := by
  intro δ w
  ext (i|s) <;> simp [sym,Derivation.leibniz,h δ]

omit [CharZero K] in
lemma gap (hq : q < slots n) : Fintype.card (Fin q) + Fintype.card (Fin n) <
    Fintype.card (Index n) := by
  rw [Fintype.card_sum,symSlot_card,Fintype.card_fin,Fintype.card_fin]
  omega

lemma transversality (hq : q < slots n) (hm : Mobile x) (ht : Fixed ξ)
    {z : Space q K} {w : Space n K}
    (hu : ∀ i, ∑ r, U x i r * z r = 0)
    (hh : ∀ i j, 2 * (∑ r, H x i j r * z r) = ξ i * w j + ξ j * w i) :
    z = 0 := by
  have he : 0 = block x *ᵥ z + sym ξ ((-(2:K)⁻¹) • w) := by
    rw [map_smul]
    funext a
    cases a with
    | inl i => change 0 = (∑ r, U x i r * z r) + -(2:K)⁻¹ * 0; rw [hu]; ring
    | inr s =>
      change 0 = (∑ r, H x s.out.1 s.out.2 r * z r) +
        -(2:K)⁻¹ * (ξ s.out.1 * w s.out.2 + ξ s.out.2 * w s.out.1)
      rw [← hh]
      ring
  exact unique_zero (gap hq) (hm.movable (order_inj _)) (sym_constant ht) he

lemma sym_zero (h : ξ ≠ 0) (w : Space n K)
    (he : ∀ i j, ξ i * w j + ξ j * w i = 0) : w = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, ξ i ≠ 0 := by by_contra! h'; exact h (funext h')
  have hw : w i = 0 := (mul_eq_zero.mp
    (show (2 * ξ i) * w i = 0 by rw [mul_assoc,two_mul]; exact he i i)).resolve_left
      (mul_ne_zero two_ne_zero hi)
  ext j
  exact (mul_eq_zero.mp (by simpa [hw] using he i j : ξ i * w j = 0)).resolve_left hi

end Gromov.Rigidity
end
