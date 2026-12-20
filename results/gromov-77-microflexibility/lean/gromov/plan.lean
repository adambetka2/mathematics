module

public import gromov.transpose

@[expose] public section

/-! A finite syntax for an inverse, selected once for all maps. The
reciprocal is applied before the transposed operator differentiates it.
The same syntax gives a solution over every commuting differential algebra
realizing the equations in which the denominator is invertible. -/

set_option autoImplicit false
noncomputable section

open Gromov.Jets

namespace Gromov.Universal

inductive Plan (n q : ℕ) where
  | zero
  | add (a b : Plan n q)
  | scale (f : RingX n q) (a : Plan n q)
  | word (r : Fin q) (l : List (Fin n))

namespace Plan

variable {n q : ℕ}

def formal : Plan n q → Row n q
  | .zero => 0
  | .add a b => a.formal + b.formal
  | .scale f a => f • a.formal
  | .word r l => wordD q l (F n q r)

theorem represents (w : Row n q) (hw : w ∈ equations (F n q)) : ∃ a : Plan n q, a.formal = w := by
  unfold equations at hw
  induction hw using Submodule.span_induction with
  | mem w hw => obtain ⟨r,l,rfl⟩ := hw; exact ⟨.word r l,rfl⟩
  | zero => exact ⟨.zero,rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨.add a b,rfl⟩
  | smul f x _ hx =>
    obtain ⟨a,rfl⟩ := hx
    exact ⟨.scale f a,rfl⟩

abbrev System (n q : ℕ) := SymSlot n → Plan n q

def Inverts (A : System n q) (b : RingX n q) :=
  ∀ s, (A s).formal = b • valueRow q s

theorem of_multiplier {b : RingX n q} (hb : b ∈ ideal n q) :
    ∃ A : System n q, Inverts A b := by
  choose A hA using fun s => represents (b • valueRow q s) (hb s)
  exact ⟨A,hA⟩

variable {S : Type*} [CommRing S] [Algebra ℝ S]

def run (P : Realization n q S) : Plan n q → S → Fin q → S
  | .zero, _ => 0
  | .add a b, h => run P a h + run P b h
  | .scale f a, h => run P a (P.ev f * h)
  | .word r l, h => Pi.single r (-P.minus l h)

theorem apply_metric (P : Realization n q S) (a : Plan n q) (s : SymSlot n) (h : S) :
    P.metric s (run P a h) = P.adj s h a.formal := by
  induction a generalizing h with
  | zero => simp [run,formal]
  | add a b ha hb => rw [run,formal,map_add,map_add,ha,hb]
  | scale f a ha => rw [run,formal,ha,P.adj_scale]
  | word r l => rw [run,formal,P.adj_word,P.adj_F]

def solve (P : Realization n q S) (A : System n q) (c : S)
    (h : SymSlot n → S) : Fin q → S :=
  ∑ t, run P (A t) (c * h t)

theorem right_inverse (P : Realization n q S) (A : System n q) (b : RingX n q)
    (hA : Inverts A b) (c : S) (hc : P.ev b * c = 1)
    (h : SymSlot n → S) (s : SymSlot n) :
    P.metric s (solve P A c h) = h s := by
  simp only [solve, map_sum,apply_metric,hA _,P.adj_value,← mul_assoc,hc,one_mul]
  simp

/-- Uniform finite expression, real denominator, and finite cover of all
exceptions by systems of n+1 regular equations from a common pool. -/
theorem uniform (hn : 0 < n) (hq : slots n < q) :
    ∃ b ∈ coeffs n q (limit n), ∃ A : System n q, Inverts A b ∧
    ∃ G : Finset (RingX n q), ∀ p : Point n q ℝ, p b = 0 →
      ∃ (g : Fin (n+1) → RingX n q) (u : Fin (n+1) → Index n q),
      (∀ i, g i ∈ G ∧ g i ∈ coeffs n q (limit n) ∧ p (g i) = 0 ∧
        u i ∈ level n q (limit n)) ∧ (jac p g u).det ≠ 0 := by
  obtain ⟨b,hb,hi,H⟩ := algebraic_certificate hn hq
  obtain ⟨A,hA⟩ := of_multiplier hi
  exact ⟨b,hb,A,hA,H⟩

end Plan
end Gromov.Universal
end
