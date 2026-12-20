module

public import gromov.curved.symbol_pair.sparse

@[expose] public section

/-! Record the states in a single pencil and use the shift lemma for a varying Poisson matrix. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.SymbolPair

open Quadratic
variable {K : Type} [Field K]
abbrev Record (K : Type) := Node → Value K
abbrev Index := Node × Cut ⊕ Cut × Parent × Coord
def recorded (Ω : Form K) (z : Value K) : Record K
  | .inl _ => z
  | .inr (i,.inl _) => action Ω i z
  | .inr (i,.inr (.inl j)) => action Ω i (action Ω j z)
  | .inr (i,.inr (.inr (j,k))) => action Ω i (action Ω j (action Ω k z))

def entries (Ω : Form K) (x : Record K) : Index → K
  | .inl (v,j) => observe (x v) j
  | .inr (i,p,u) => x (child i p) u - action Ω i (x (parent p)) u

def matrixTest (Ω : Form K) : Record K →ₗ[K] (Index → K) where
  toFun := entries Ω
  map_add' := by
    intro x y
    funext j
    rcases j with ⟨v,j⟩|⟨i,p,b,m⟩ <;>
      simp only [entries,observe,action,term,twist,Pi.add_apply] <;> (try split_ifs) <;> ring
  map_smul' := by
    intro a x
    funext j
    rcases j with ⟨v,j⟩|⟨i,p,b,m⟩ <;>
      simp only [entries,observe,action,term,twist,Pi.smul_apply,smul_eq_mul,RingHom.id_apply] <;> (try split_ifs) <;> ring

lemma lift_recorded {Ω : Form K} {z : Value K} (h : unseen Ω z) :
    matrixTest Ω (recorded Ω z) = 0 := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h
  funext j
  rcases j with ⟨v,j⟩|⟨i,p,u⟩
  · rcases v with _|⟨a,_|b|⟨b,c⟩⟩
    · exact h₀ j
    · exact h₁ a j
    · exact h₂ a b j
    · exact h₃ a b c j
  · rcases p with _|i|⟨a,b⟩ <;> exact sub_eq_zero.mpr rfl

lemma descend_recorded {Ω : Form K} {x : Record K} (h : matrixTest Ω x = 0) :
    x = recorded Ω (x root) ∧ unseen Ω (x root) := by
  have he (i p) : x (child i p) = action Ω i (x (parent p)) :=
    funext fun u => sub_eq_zero.mp (congrFun h (.inr (i,p,u)))
  have h₁ (i) : x (child i top) = action Ω i (x root) := he _ _
  have h₂ (i j) : x (child i (one j)) = action Ω i (action Ω j (x root)) :=
    (he _ _).trans (congrArg (action Ω i) (h₁ j))
  have hh : x = recorded Ω (x root) := by
    funext u
    rcases u with _|⟨a,_|b|⟨b,c⟩⟩
    · rfl
    · exact h₁ a
    · exact h₂ a b
    · exact (he a (two b c)).trans (congrArg (action Ω a) (h₂ b c))
  have hg (v : Node) (i) : observe (recorded Ω (x root) v) i = 0 := by
    rw [← hh]
    exact congrFun h (.inl (v,i))
  exact ⟨hh,hg root,
    fun a => hg (child a top),fun a b => hg (child a (one b)),
    fun a b c => hg (child a (two b c))⟩

lemma exact_test [CharZero K] (x : Record K) (h : matrixTest (sparse K) x = 0) : x = 0 := by
  obtain ⟨he,hz⟩ := descend_recorded h
  have ht := SymbolPair.sparse_test hz
  conv_lhs => rw [he,ht]
  funext u i
  rcases u with _|⟨a,_|b|⟨b,c⟩⟩ <;> simp [recorded,action,term,twist]

variable [CharZero K] {Ω : Form K}

def velocity (δ : Derivation ℚ K K) (x : Record K) : Record K := fun i j => δ (x i j)

lemma derivative (δ : Derivation ℚ K K) (h : ∀ i j, δ (Ω i j) = sparse K i j - Ω i j)
    (x : Record K) :
    δ ∘ (matrixTest Ω x) = matrixTest Ω (velocity δ x) + (matrixTest (sparse K) x - matrixTest Ω x) := by
  funext k
  rcases k with ⟨v,j⟩|⟨i,p,b,m⟩
  · simp [matrixTest,entries,velocity,observe]
  cases m <;>
    simp only [Function.comp_apply,Pi.add_apply,Pi.sub_apply,matrixTest,LinearMap.coe_mk,
      AddHom.coe_mk,entries,action,term,twist,velocity,map_sub,map_add,Derivation.leibniz,
      smul_eq_mul,h,ite_false,Bool.false_eq_true,ite_true] <;> ring

theorem separate (δ : Derivation ℚ K K) (h : ∀ i j, δ (Ω i j) = sparse K i j - Ω i j)
    {z : Value K} (hz : unseen Ω z) : z = 0 := by
  have he (k : ℕ) (g : Index → K) :
      δ ∘ (-((k:K)+1) • g) = -((k:K)+1) • (δ ∘ g) := by
    funext j
    simp [Derivation.leibniz]
  have hm (x : Record K) : δ ∘ (matrixTest (sparse K) x) = matrixTest (sparse K) (velocity δ x) := by
    rw [derivative δ (sparse_constant δ),sub_self,add_zero]
  have hh := shift (matrixTest Ω) (matrixTest (sparse K)) (velocity δ) (fun u => δ ∘ u)
    (by ext; simp) he (derivative δ h) hm exact_test _ (lift_recorded hz)
  exact congrFun hh root


end Gromov.Curved.Conormal.SymbolPair
end
