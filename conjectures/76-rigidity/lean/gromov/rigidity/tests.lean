module

public import gromov.rigidity.paired
public import gromov.theory_result.certificates

@[expose] public section

/-! Choose finitely many positive orders forming a frame, its first derivatives, and the original tangent directions. All these tests may avoid any finite list of jet coordinates. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Rigidity
open Gromov.Jets

open MvPolynomial Gromov.Theory Gromov.Curved.Conormal
namespace Paired
variable {n q : ℕ}

open Matrix
abbrev Entry (n q : ℕ) := Fin q ⊕ Fin n ⊕ (Fin q × Fin n)

structure Orders (n q : ℕ) where
  a : Fin q → MI n
  positive : ∀ s, a s ≠ 0
  inj : Function.Injective a

namespace Orders
variable (a : Orders n q)

def tag : Entry n q → MI n
  | .inl r => a.a r
  | .inr (.inl i) => unitMI i
  | .inr (.inr (r,i)) => a.a r + unitMI i

lemma pos (j : Entry n q) : a.tag j ≠ 0 := by
  rcases j with r|i|⟨r,i⟩
  · exact a.positive r
  · intro h
    have := congrFun h i
    simp [tag,unitMI] at this
  · intro h
    have := congrFun h i
    simp [tag,unitMI] at this

def matrix {L : Type} (x : Theory.Stream n q L) := Matrix.of fun r s => x r (a.a s)

def det : Universal.RingX n q := (a.matrix (fun r b => X (r,b))).det

lemma det_value (p : Universal.Point n q ℝ) :
    p a.det = (a.matrix (fun r b => p (X (r,b)))).det := by
  change p.toRingHom (Matrix.det _) = _
  rw [RingHom.map_det]
  rfl

lemma det_ne : a.det ≠ 0 := by
  let v : Universal.Index n q → ℝ :=
    fun t => Function.extend a.a (fun s => (1 : Matrix (Fin q) (Fin q) ℝ) t.1 s) 0 t.2
  let p : Universal.Point n q ℝ := aeval v
  have he : a.matrix (fun r b => p (X (r,b))) = (1 : Matrix (Fin q) (Fin q) ℝ) := by
    ext r s
    simp only [matrix,of_apply,p,aeval_X,v,a.inj.extend_apply]
  intro hz
  have hh := a.det_value p
  rw [he,hz,map_zero,det_one] at hh
  exact zero_ne_one hh

def Away (B : Finset (Universal.Index n q)) := ∀ r s, (r,a.a s) ∉ B

lemma det_supported {B : Finset (Universal.Index n q)} (h : a.Away B) :
    a.det ∈ supported ℝ (↑B : Set (Universal.Index n q))ᶜ := by
  let A := supported ℝ (↑B : Set (Universal.Index n q))ᶜ
  have he (r s) : (X (r,a.a s) : Universal.RingX n q) ∈ A :=
    mem_supported.mpr (by simp [h r s])
  let M := Matrix.of fun r s => (⟨X (r,a.a s),he r s⟩ : A)
  have ht := A.val.toRingHom.map_det M
  exact (show A.val.toRingHom M.det = a.det from ht) ▸ M.det.property

theorem choose (i : Fin n) (B : Finset (Universal.Index n q)) :
    ∃ a : Orders n q, a.Away B := by
  let k := B.sup fun t => t.2 i
  let f := fun s : Fin q => fun _ : Fin n => k + s.val + 1
  have hp (s) : f s ≠ 0 := by intro h; simpa [f] using congrFun h i
  have hi : Function.Injective f := by
    intro s t h
    have hh := congrFun h i
    simp [f] at hh
    exact Fin.ext hh
  refine ⟨⟨f,hp,hi⟩,fun r s hs => ?_⟩
  have hh : k + s.val + 1 ≤ k := Finset.le_sup (f := fun t => t.2 i) hs
  omega

end Orders
end Paired

end Gromov.Rigidity
end
