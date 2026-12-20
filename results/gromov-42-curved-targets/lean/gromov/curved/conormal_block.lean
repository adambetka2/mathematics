module

public import gromov.curved.conormal_trace

@[expose] public section

/-! Package the density and its divergence in one column. The differentiated relations use this same matrix at every order. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

namespace Ambient
open Gromov.Jets
variable {n q : ℕ}

abbrev Tag (n : ℕ) := Fin n ⊕ SymSlot n
abbrev Vector (n : ℕ) (K : Type) := Tag n → K
abbrev Level (n : ℕ) := Unit ⊕ Fin n ⊕ Fin n × Fin n
abbrev Space (n : ℕ) := Level n × Tag n

def pair (i j : Fin n) : Tag n := .inr (Sym2.mk i j)

def column (q : ℕ) : Tag n → Row n q
  | .inl j => ∑ i, next q i (valueRow q (Sym2.mk i j))
  | .inr t => valueRow q t

def unknown (q : ℕ) : Space n → Row n q
  | (.inl _,t) => column q t
  | (.inr (.inl i),t) => next q i (column q t)
  | (.inr (.inr (i,j)),t) => next q i (next q j (column q t))

variable {K : Type}

def head (x : Space n → K) : Vector n K := fun t => x (.inl (),t)
def first (x : Space n → K) (i : Fin n) : Vector n K := fun t => x (.inr (.inl i),t)
def second (x : Space n → K) (i j : Fin n) : Vector n K := fun t => x (.inr (.inr (i,j)),t)

def Z (r : Fin q) : Vector n (Pol n q) :=
  (∑ i, ∑ j, H r i j • unitRows (Pol n q) (pair i j)) +
    ∑ j, U r j • unitRows (Pol n q) (.inl j : Tag n)

lemma packed (r : Fin q) : (∑ t, Z r t • column q t) = row (n := n) r := by
  change Fintype.linearCombination (Pol n q) (column q) (Z r) = _
  rw [Z,map_add]
  simp only [map_sum,map_smul,eval_unit,pair,column,row,Stack.zeroth,Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm]

lemma next_commutes (i j : Fin n) (w : Row n q) :
    next q i (next q j w) = next q j (next q i w) := by
  have he (f : Pol n q) : total q i (total q j f) = total q j (total q i f) := commute i j f
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add p r hp hr => simp only [map_add,hp,hr]
  | single t x =>
    simp only [next_single,map_add,Universal.inc,he]
    rw [add_right_comm t.2 (unitMI j)]
    abel

variable [Field K] {p : Pol n q →+* K}

def read (p : Pol n q →+* K) (c : Vector n (Pol n q)) (z : Vector n K) :=
  ∑ t, p (c t) * z t

def Z1 (r : Fin q) (i : Fin n) := fun t => horizontal q i (Z r t)
def Z2 (r : Fin q) (i j : Fin n) := fun t => horizontal q i (Z1 r j t)

structure Solution (p : Pol n q →+* K) (x : Space n → K) : Prop where
  live : x ≠ 0
  sym : ∀ i j, second x i j = second x j i
  div : ∀ j, (∑ i, first x i (pair i j)) = head x (.inl j)
  grad_div : ∀ k j, (∑ i, second x k i (pair i j)) = first x k (.inl j)
  base : ∀ r, read p (Z r) (head x) = 0
  one : ∀ r i, read p (Z1 r i) (head x) + read p (Z r) (first x i) = 0
  two : ∀ r i j, (read p (Z2 r i j) (head x) + read p (Z1 r j) (first x i)) +
    (read p (Z1 r i) (first x j) + read p (Z r) (second x i j)) = 0

def collect (q : ℕ) (c : Vector n (Pol n q)) (v : Tag n → Row n q) :=
  ∑ t, c t • v t

lemma step (i : Fin n) (c : Vector n (Pol n q)) (v : Tag n → Row n q) :
    next q i (collect q c v) = collect q (fun t => horizontal q i (c t)) v +
      collect q c (fun t => next q i (v t)) := by
  simp only [collect,map_sum,next_product,Finset.sum_add_distrib]

lemma gather {x : Space n → K} {v : Tag n → Row n q} {z : Vector n K}
    (c : Vector n (Pol n q)) (h : ∀ t, Rep p (unknown q) x (v t) (z t)) :
    Rep p (unknown q) x (collect q c v) (read p c z) :=
  Rep.sum fun t => (h t).smul _

theorem solution (h : I n q ≤ RingHom.ker p) : ∃ x, Solution p x := by
  have hh : multipliers (equations row) (unknown (n := n) q) ≤ RingHom.ker p := by
    intro a ha
    exact h (show Clears (equations row) (valueRow (n := n) q) a from
      fun t => ha (.inl (),.inr t))
  obtain ⟨x,hx,hw⟩ := witness hh
  have h0 (t : Tag n) : Rep p (unknown q) x (column q t) (head x t) := Rep.base (J := Space n) (.inl (),t)
  have h1 (i : Fin n) (t : Tag n) : Rep p (unknown q) x (next q i (column q t)) (first x i t) :=
    Rep.base (J := Space n) (.inr (.inl i),t)
  have h2 (i j : Fin n) (t : Tag n) : Rep p (unknown q) x (next q i (next q j (column q t))) (second x i j t) :=
    Rep.base (J := Space n) (.inr (.inr (i,j)),t)
  have hr (r : Fin q) : collect q (Z (n := n) r) (column q) ∈ equations row := by
    rw [collect,packed]; exact word_mem row _ []
  refine ⟨x,hx,?_,?_,?_,?_,?_,?_⟩
  · intro i j
    funext t
    exact (h2 i j t).eq (by rw [next_commutes]; exact h2 j i t) hw
  · intro j
    exact (Rep.sum fun i => h1 i (pair i j)).eq (h0 (.inl j)) hw
  · intro k j
    refine (Rep.sum fun i => h2 k i (pair i j)).eq ?_ hw
    rw [← map_sum]
    exact h1 k (.inl j)
  · intro r
    exact (gather _ h0).zero hw (hr r)
  · intro r i
    have hu := equations_closed _ i _ (hr r)
    rw [step] at hu
    exact ((gather _ h0).add (gather _ (h1 i))).zero hw hu
  · intro r i j
    have hu := equations_closed _ i _ (equations_closed _ j _ (hr r))
    rw [step,map_add,step,step] at hu
    exact (((gather _ h0).add (gather _ (h1 i))).add
      ((gather _ (h1 j)).add (gather _ (h2 i j)))).zero hw hu

end Ambient

end Gromov.Curved.Conormal
end
