module

public import gromov.curved.orbit.center

@[expose] public section

/-! Replace the first moment by its three products with the constant term of the shifted quadratic. The resulting limit detects transverse perturbations of the root. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Orbit

open Quadratic SymbolPair
open Mixed (H Data Block nxt prv axial quadLine skewOf pairing)
variable {K : Type} [Field K] {Ω : Form K} {v : Value K} {U : Data K}

abbrev Place := (H ⊕ Bool) × H
abbrev State (R : Type) := Place → R

abbrev X (w : State K) (i j : H) := w (.inl i,j)
abbrev Y (w : State K) (j : H) := w (.inr false,j)
abbrev Z (w : State K) (j : H) := w (.inr true,j)

def data (U : Data K) (r : K) (v : Value K) : State K
  | (.inl i,j) => (center U r).1 i * g v j
  | (.inr false,j) => mid r v j
  | (.inr true,j) => top r v j

def advance (D : Data K) (r : K) (l : H) (w : State K) : State K
  | (.inl i,j) => Mixed.transport D.2.1 l j (X w i) +
      D.1 i * (diag l j (pairing D.2.2 (Y w)) - 2*D.2.2 l*Y w j) - r*D.2.2 l*X w i j
  | (.inr false,j) => X w l j + axial D.2.1 l * Y w j + Mixed.transport D.2.1 l j (Y w) +
      diag l j (pairing D.2.2 (Z w)) - D.2.2 l * Z w j - r*D.2.2 l*Y w j
  | (.inr true,j) => flowU D l (Y w) (Z w) j - r*D.2.2 l*Z w j

def balance (D : Data K) (w : State K) :=
  X w 0 0 + X w 1 1 + X w 2 2 +
    pairing (axial D.2.1) (Y w) + pairing D.2.2 (Z w)

def Cycle (D : Data K) (r : K) (w : State K) :=
  ∃ P : State K → Prop, P w ∧
    (∀ a, P a → balance D a = 0) ∧ (∀ a, P a → ∀ j, X a 0 j * D.2.2 1 - X a 1 j * D.2.2 0 = 0) ∧
    (∀ a, P a → ∀ l, P (advance D r l a))

def aligned (D : Data K) := D.1 0 * D.2.2 1 = D.1 1 * D.2.2 0

variable {r : K}

lemma match_data (h : Hidden (Mixed.pack false U) v) (r : K) (l : H) :
    data U r (act (Mixed.pack false U) l v) = advance (center U r) r l (data U r v) := by
  funext a
  rcases a with ⟨i|(_|_),j⟩
  · simp only [data,advance,X,Y,centered_g r h,flowG,Mixed.transport,center,pairing]
    ring
  · exact centered_m r h l j
  exact centered_u r h l j

theorem cycle_of (h : Hidden (Mixed.pack false U) v) (ha : aligned (center U r)) :
    Cycle (center U r) r (data U r v) := by
  refine ⟨fun a => ∃ v, Hidden (Mixed.pack false U) v ∧ a = data U r v, ⟨v,h,rfl⟩,?_,?_,?_⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact centered_trace r hv
  · rintro _ ⟨v,hv,rfl⟩ j
    simp only [X,data]
    unfold aligned at ha
    linear_combination g v j * ha
  rintro _ ⟨v,hv,rfl⟩ l
  exact ⟨_,stable hv l,(match_data hv r l).symm⟩

theorem root_of (h : Hidden (Mixed.pack false U) v) (hn : v ≠ 0) (hd : data U r v = 0) :
    ∀ i, quadLine U r i = 0 := by
  intro i
  by_contra ht
  have hg (j) : g v j = 0 := (mul_eq_zero.mp (show quadLine U r i * g v j = 0 from
    congrFun hd (.inl i,j))).resolve_left ht
  have hm (j) : m v j = 0 := by
    have hh : mid r v j = 0 := congrFun hd (.inr false,j)
    simpa [mid,hg] using hh
  have hu (j) : u v j = 0 := by
    have hh : top r v j = 0 := congrFun hd (.inr true,j)
    simpa [top,hg,hm] using hh
  exact hn (project_zero h (by
    funext j
    cases j
    · exact hg 0
    · exact hg 1
    · exact hg 2
    · exact hm 0
    · exact hm 1
    · exact hm 2
    · exact hu 0
    · exact hu 1
    · exact hu 2))

end Gromov.Curved.Conormal.Orbit
end
