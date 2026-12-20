module

public import higher_order_pde.higher_isometric.axis.symbol
public import higher_order_pde.higher_isometric.all_points.general_n

@[expose] public section

/-! From a good coordinate direction to a nonzero polynomial minor
of the constrained matrix at an actual conormal. -/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPolynomial Gromov Gromov.Jets Gromov.Universal Gromov.TwoJet
open Gromov.Curved.Poly Gromov.Curved.Descent
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.Waring
open HigherOrderPDE.HigherIsometric

namespace HigherOrderPDE.HigherIsometric.Axis

variable {n q d : ℕ} {L : Type} [Field L] [Algebra ℝ L] [CharZero L]

def degree {R : Type} : R ⊕ Eqn n → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 2
  | .inr (.inr _) => 1

omit [CharZero L] in
lemma lead_single {δ : Derivation ℝ L L} {j : Col n} {x y : L} {m : ℕ}
    (h : Leading δ m x y) (k : Col n) :
    Leading δ m ((Pi.single j x : Col n → L) k) ((Pi.single j y : Col n → L) k) := by
  simp only [Pi.single_apply]
  split
  · exact h
  · exact lead_zero _ _

omit [CharZero L] in
lemma lead_stack {R : Type} {δ : Derivation ℝ L L} {Z : Matrix R (Col n) L}
    {ξ : Fin n → L} {i : Fin n}
    (hz : ∀ r j, δ (Z r j) = 0) (he : ∀ a, δ (ξ a) = axis L i a) :
    ∀ r j, Leading δ (degree r) (stack Z ξ r j) (stack Z (axis L i) r j) := by
  have hh (a) : Leading δ 1 (ξ a) (axis L i a) := by
    refine ⟨by simpa using he a,?_⟩
    simp only [axis,Pi.single_apply]
    split
    · exact δ.map_one_eq_zero
    · exact map_zero δ
  rintro (r|(t|t)) k
  · exact lead_const (hz r k)
  · change Leading δ 2 (cubic ξ t k) (cubic (axis L i) t k)
    simp only [cubic,Finset.sum_apply]
    apply lead_sum
    intro a _
    apply lead_sum
    intro b _
    exact lead_single ((lead_const (δ.map_natCast _)).mul ((hh a).mul (hh b))) _
  · change Leading δ 1 (quartic ξ t k) (quartic (axis L i) t k)
    simp only [quartic,Finset.sum_apply]
    apply lead_sum
    intro a _
    exact lead_single ((lead_const (δ.map_natCast _)).mul (hh a)) _

def jetRows (n : ℕ) (r : Fin q) : Matrix (Others r) (Col n) (RingX n q) :=
  Matrix.of fun u j => X (letters r (u,j))

def constrain (r : Fin q) (f : RingX n q) :=
  stack (jetRows n r) (fun i => rationalTotal q i f)

theorem moving_minor (hn : 0 < n) (hq : qThreshold n < q)
    (p : Point n q L) (hp : RingHom.ker p.toRingHom ∈ (idealPsi2 n q).minimalPrimes)
    {B : Finset (Index n q)} (hb : B.card ≤ n) (ho : Omit p B) :
    ∃ (r : Fin q) (f : RingX n q), p f = 0 ∧
      ∃ s : Col n → Others r ⊕ Eqn n, (((constrain r f).map p.toRingHom).submatrix s id).det ≠ 0 := by
  obtain ⟨r,i,hi⟩ := frozen_axis hn hq hb ho
  obtain ⟨_,f,_,_,hf,hm⟩ := AllPoints.retarget_and_move_fixing_others hn hq p hp hb ho r
  obtain ⟨δ,_,hz,he⟩ := hm (axis L i)
  have ht : ∀ u j, δ (flat p r u j) = 0 :=
    fun u j => hz (letters r (u,j)) (included.mpr (letter_deg j)) u.property
  refine ⟨r,f,hf,?_⟩
  rw [constrain,map_stack]
  exact leading_minor (lead_stack ht he) (stack_axis hi)

end HigherOrderPDE.HigherIsometric.Axis
