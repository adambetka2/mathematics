module

public import gromov.curved.quadratic.sparse
public import gromov.curved.quadratic.shift

@[expose] public section

/-! Introduce the intermediate states as unknowns. Then the test is a linear pencil in the entries of the skew form. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Quadratic


variable {K : Type} [Field K]

abbrev Parent := Unit ⊕ Cut ⊕ Cut × Cut
abbrev Node := Unit ⊕ Cut × Parent
abbrev Tree (K : Type) := Node → State K
abbrev Key := Pair ⊕ Node × Cut ⊕ Cut × Parent × Pair

def root : Node := .inl ()
def child (i : Cut) (p : Parent) : Node := .inr (i,p)
def top : Parent := .inl ()
def one (i : Cut) : Parent := .inr (.inl i)
def two (i j : Cut) : Parent := .inr (.inr (i,j))

def parent : Parent → Node
  | .inl _ => root
  | .inr (.inl i) => child i top
  | .inr (.inr (i,j)) => child i (one j)

def tree (Ω : Form K) (z : State K) : Tree K
  | .inl _ => z
  | .inr (i,.inl _) => step Ω i z
  | .inr (i,.inr (.inl j)) => step Ω i (step Ω j z)
  | .inr (i,.inr (.inr (j,k))) => step Ω i (step Ω j (step Ω k z))

def lhs (Ω : Form K) (x : Tree K) : Key → K
  | .inl (i,j) => x root (i,j) - x root (j,i)
  | .inr (.inl (v,j)) => eval (x v) j
  | .inr (.inr (i,p,u)) => x (child i p) u - step Ω i (x (parent p)) u

def pencil (Ω : Form K) : Tree K →ₗ[K] (Key → K) where
  toFun := lhs Ω
  map_add' := by
    intro x y
    funext j
    rcases j with ⟨i,j⟩|⟨v,j⟩|⟨i,p,u⟩ <;>
      simp only [lhs,eval,step,part,Pi.add_apply] <;> ring
  map_smul' := by
    intro a x
    funext j
    rcases j with ⟨i,j⟩|⟨v,j⟩|⟨i,p,u⟩ <;>
      simp only [lhs,eval,step,part,Pi.smul_apply,smul_eq_mul,RingHom.id_apply] <;> ring

lemma lift_tree {Ω : Form K} {z : State K} (h : invisible Ω z) :
    pencil Ω (tree Ω z) = 0 := by
  obtain ⟨hs,h₀,h₁,h₂,h₃⟩ := h
  funext j
  rcases j with ⟨i,j⟩|⟨v,j⟩|⟨i,p,u⟩
  · exact sub_eq_zero.mpr (hs i j)
  · rcases v with _|⟨a,_|b|⟨b,c⟩⟩
    · exact h₀ j
    · exact h₁ a j
    · exact h₂ a b j
    · exact h₃ a b c j
  · rcases p with _|i|⟨a,b⟩ <;> exact sub_eq_zero.mpr rfl

lemma descend_tree {Ω : Form K} {x : Tree K} (h : pencil Ω x = 0) :
    x = tree Ω (x root) ∧ invisible Ω (x root) := by
  have he (i p) : x (child i p) = step Ω i (x (parent p)) :=
    funext fun u => sub_eq_zero.mp (congrFun h (.inr (.inr (i,p,u))))
  have h₁ (i) : x (child i top) = step Ω i (x root) := he _ _
  have h₂ (i j) : x (child i (one j)) = step Ω i (step Ω j (x root)) :=
    (he _ _).trans (congrArg (step Ω i) (h₁ j))
  have hh : x = tree Ω (x root) := by
    funext u
    rcases u with _|⟨a,_|b|⟨b,c⟩⟩
    · rfl
    · exact h₁ a
    · exact h₂ a b
    · exact (he a (two b c)).trans (congrArg (step Ω a) (h₂ b c))
  have hg (v : Node) (i) : eval (tree Ω (x root) v) i = 0 := by
    rw [← hh]
    exact congrFun h (.inr (.inl (v,i)))
  exact ⟨hh,fun i j => sub_eq_zero.mp (congrFun h (.inl (i,j))),hg root,
    fun a => hg (child a top),fun a b => hg (child a (one b)),
    fun a b c => hg (child a (two b c))⟩

lemma example_injective [CharZero K] (x : Tree K) (h : pencil (sparse K) x = 0) : x = 0 := by
  obtain ⟨he,hz⟩ := descend_tree h
  have ht := sparse_test hz
  conv_lhs => rw [he,ht]
  ext u i
  rcases u with _|⟨a,_|b|⟨b,c⟩⟩ <;> simp [tree,step,part]

end Gromov.Curved.Conormal.Quadratic
end
