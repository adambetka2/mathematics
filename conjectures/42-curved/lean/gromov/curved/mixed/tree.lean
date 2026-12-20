module

public import gromov.curved.mixed.sparse

@[expose] public section

/-! Introducing all intermediate unknowns makes the equations linear in the two coefficient matrices. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Mixed

open Quadratic (Parent Node root top child parent one two shift)
variable {K : Type} [Field K]

abbrev Tree (K : Type) := Node → State K
abbrev Key := H × H ⊕ Node ⊕ H × Parent × At

def tree (B T : Block K) (z : State K) : Tree K
  | .inl _ => z
  | .inr (i,.inl _) => step B T i z
  | .inr (i,.inr (.inl j)) => step B T i (step B T j z)
  | .inr (i,.inr (.inr (j,k))) => step B T i (step B T j (step B T k z))

def lhs (B T : Block K) (x : Tree K) : Key → K
  | .inl (i,j) => x root (true,i,j) - x root (true,j,i)
  | .inr (.inl v) => see (x v)
  | .inr (.inr (i,p,u)) => x (child i p) u - step B T i (x (parent p)) u

def pencil (B T : Block K) : Tree K →ₗ[K] (Key → K) where
  toFun := lhs B T
  map_add' := by
    intro x y
    funext j
    rcases j with ⟨i,j⟩|v|⟨i,p,m,a,b⟩ <;> (try cases m) <;>
      simp only [lhs,see,step,transport,change,Pi.add_apply] <;> ring
  map_smul' := by
    intro a x
    funext j
    rcases j with ⟨i,j⟩|v|⟨i,p,m,a,b⟩ <;> (try cases m) <;>
      simp only [lhs,see,step,transport,change,Pi.smul_apply,smul_eq_mul,RingHom.id_apply] <;> ring

lemma lift_tree {B T : Block K} {z : State K} (h : Hidden B T z) :
    pencil B T (tree B T z) = 0 := by
  obtain ⟨hs,h₀,h₁,h₂,h₃⟩ := h
  funext j
  rcases j with ⟨i,j⟩|v|⟨i,p,u⟩
  · exact sub_eq_zero.mpr (hs i j)
  · rcases v with _|⟨a,_|b|⟨b,c⟩⟩
    · exact h₀
    · exact h₁ a
    · exact h₂ a b
    · exact h₃ a b c
  · rcases p with _|i|⟨a,b⟩ <;> exact sub_eq_zero.mpr rfl

lemma descend_tree {B T : Block K} {x : Tree K} (h : pencil B T x = 0) :
    x = tree B T (x root) ∧ Hidden B T (x root) := by
  have he (i p) : x (child i p) = step B T i (x (parent p)) :=
    funext fun u => sub_eq_zero.mp (congrFun h (.inr (.inr (i,p,u))))
  have h₁ (i) : x (child i top) = step B T i (x root) := he _ _
  have h₂ (i j) : x (child i (one j)) = step B T i (step B T j (x root)) :=
    (he _ _).trans (congrArg (step B T i) (h₁ j))
  have hh : x = tree B T (x root) := by
    funext u
    rcases u with _|⟨a,_|b|⟨b,c⟩⟩
    · rfl
    · exact h₁ a
    · exact h₂ a b
    · exact (he a (two b c)).trans (congrArg (step B T a) (h₂ b c))
  have hg (v : Node) : see (tree B T (x root) v) = 0 := by
    rw [← hh]
    exact congrFun h (.inr (.inl v))
  exact ⟨hh,fun i j => sub_eq_zero.mp (congrFun h (.inl (i,j))),hg root,
    fun a => hg (child a top),fun a b => hg (child a (one b)),
    fun a b c => hg (child a (two b c))⟩

lemma example_injective [CharZero K] (x : Tree K) (h : pencil (sampleB K) (sampleT K) x = 0) : x = 0 := by
  obtain ⟨he,hz⟩ := descend_tree h
  have ht := Mixed.sparse hz
  conv_lhs => rw [he,ht]
  funext u i
  rcases i with ⟨m,j,k⟩
  rcases u with _|⟨a,_|b|⟨b,c⟩⟩ <;> cases m <;> simp [tree,step,transport,change]


end Gromov.Curved.Conormal.Mixed
end
