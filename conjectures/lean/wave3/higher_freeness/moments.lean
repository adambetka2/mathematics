module
public import wave3.higher_freeness.basis
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
namespace Wave3.HigherFreeness.Seven
open Certifier
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

def isum : (n : ℕ) → (Fin n → ℤ) → ℤ
  | 0,_ => 0
  | n+1,f => f 0 + isum n (fun i => f i.succ)
theorem isum_eq (n : ℕ) (f : Fin n → ℤ) : isum n f = ∑ i, f i := by
  induction n with
  | zero => simp [isum]
  | succ n ih => rw [isum,ih,Fin.sum_univ_succ]

theorem even_witness : ∀ i j : Fin 15,
    isum 15 (fun l => leftE i l * even l j) = if i = j then 41762649600 else 0 := by
  decide +kernel

theorem odd_witness : ∀ i j : Fin 20,
    isum 15 (fun l => leftO i l * odd l j) + isum 5 (fun l => N i l * select l j) =
      if i = j then 43835555635200 else 0 := by
  decide +kernel

def freq (b : Fin 3) : ℤ := if b.val = 0 then 7 else if b.val = 1 then 8 else 0

def term (b : Fin 3) (j : Fin 20) (l : Fin 7) : G :=
  prod (amp b l) (mon (oddP j) (freq b,(l.val:ℤ)-3),0)

def block (i : Fin 5) : Fin 3 := ⟨i.val / 2,by omega⟩

/-- Twice the real or imaginary part after clearing the Laurent phase. -/
def raw (i : Fin 5) (j : Fin 20) : P :=
  List.ofFn fun l : Fin 7 =>
    let a := term (block i) j l
    let b := term (block i) j (Fin.rev l)
    if i.val % 2 = 0 then (a.1+b.1,a.2-b.2) else (a.2+b.2,b.1-a.1)

theorem projection : ∀ i j : Fin 5,
    total 20 (fun l => (raw i l).map (prod (N l j,0))) = seven i j := by
  decide +kernel
end Wave3.HigherFreeness.Seven
