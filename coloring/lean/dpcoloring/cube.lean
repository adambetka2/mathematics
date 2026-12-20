import dpcoloring.minimum
import Mathlib.Data.List.Sublists

namespace DP.Cube
open Polynomial
noncomputable section

/-- A positive label i+1 traverses non-tree edge i forwards, negative backwards.
Tree edges have been gauged to the identity (zero). -/
def letter (n : ℤ) : Word :=
  let i : Fin 65 := ⟨(n.natAbs-1)%65, Nat.mod_lt _ (by decide)⟩
  if h : i ∈ active then
    if n < 0 then .rev (.edge i h) else .edge i h
  else .one

def path (ns : List ℤ) : Word := (ns.map letter).foldr Word.mul .one

abbrev Vertex := Fin 20
abbrev Edge := Vertex × Vertex × ℤ
abbrev Forest := Vertex → Vertex × Word

/-- Interpret f(v)=(a,u) as x_v=u(x_a). -/
def close (f : Forest) (e : Edge) : Word :=
  .mul (.rev (f e.2.1).2) (.mul (letter e.2.2) (f e.1).2)

def join (f : Forest) (e : Edge) : Forest :=
  let a := (f e.1).1
  let b := (f e.2.1).1
  if a = b then f else fun v =>
     if (f v).1 = b then (a, .mul (f v).2 (close f e)) else f v

def components (es : List Edge) : List Block :=
  let f := es.foldl join (fun v => (v, .one))
  let roots := (List.finRange 20).filter (fun v => (f v).1 == v)
  roots.map fun a => (es.filter (fun e => (f e.1).1 == a)).map (close f)

def high (es : List Edge) : Option Term :=
  if h : (components es).length ≤ 16 then
    some ⟨components es, if es.length % 2 = 0 then 1 else -1, by split <;> simp, Or.inl h⟩
  else none

def tailTerms (edges : List Edge) : List Term := edges.sublists.filterMap high

def single (b : Block) (s : ℝ) (hu : |s| ≤ 1) (hb : balanced b) : Term :=
  ⟨b :: List.replicate 16 [],s,hu,Or.inr ⟨by simp, by
    intro w hw
    simp at hw
    rcases hw with rfl|rfl
    · exact hb
    · simp [balanced]⟩⟩

abbrev OddBlock := { b : Block // ¬ balanced b }

def essential (w : List ℤ) (h : (path w).bit = true) : OddBlock :=
  ⟨[path w],by simp [balanced,h]⟩

def neutral (w : List ℤ) (h : (path w).bit = false) : Term :=
  single [path w] 1 (by simp) (by simp [balanced,h])

def diamond (u v : List ℤ) (hu : (path u).bit = false) (hv : (path v).bit = false) : Term :=
  single [path u,path v] (-1) (by simp) (by simp [balanced,hu,hv])

/-- Rank zero through three forest terms and the canonical part of the triangles. -/
def low : Polynomial ℝ := X^20 - 64*X^19 + 1968*X^18 - 41616*X^17

def assemble (edges : List Edge) (tri sq dia : List Term) (head : OddBlock)
    (tail : List OddBlock) : Expansion where
  forest := low
  squares := (head::tail).map Subtype.val
  odd := by
    intro b hb
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hb
    exact t.property
  someSquare := by simp
  rest := (List.replicate 61 tri).flatten ++ sq ++ dia ++ tailTerms edges

end
end DP.Cube
