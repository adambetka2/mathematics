module

public import gromov.curved.quadratic.action

@[expose] public section

/-! A linear pencil observed along a field derivation. The shift by the integer j converts a derivative toward M into the chain criterion. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Quadratic


variable {K E B : Type} [Field K] [CharZero K]
    [AddCommGroup E] [AddCommGroup B] [Module K E] [Module K B]
    [FiniteDimensional K E]

def evolve (d : E → E) (x : E) : ℕ → E
  | 0 => x
  | n+1 => d (evolve d x n) - n • evolve d x n

theorem shift (A M : E →ₗ[K] B) (d : E → E) (e : B → B)
    (he : e 0 = 0) (hn : ∀ (k : ℕ) (b : B), e (-((k:K)+1) • b) = -((k:K)+1) • e b)
    (ha : ∀ x, e (A x) = A (d x) + (M x - A x)) (hm : ∀ x, e (M x) = M (d x))
    (hi : ∀ y, M y = 0 → y = 0) (x : E) (hx : A x = 0) : x = 0 := by
  let v := evolve d x
  have hv (r) : v (r+1) = d (v r) - (r:K) • v r := by
    simp only [v,evolve,Nat.cast_smul_eq_nsmul]
  apply Gromov.chain_zero ⊤ A M (fun y _ => hi y) v (fun _ => trivial) hx
  intro r
  induction r with
  | zero =>
    have h := ha x
    rw [hx,he,sub_zero] at h
    rw [hv,Nat.cast_zero,zero_smul,sub_zero,zero_add,neg_smul,one_smul]
    exact eq_neg_of_add_eq_zero_left h.symm
  | succ r ih =>
    have h := ha (v (r+1))
    rw [ih,hn,hm] at h
    rw [hv (r+1),map_sub,map_smul,ih,eq_sub_iff_add_eq.mpr h.symm,Nat.cast_succ]
    rw [hv r,map_sub,map_smul]
    match_scalars <;> ring

end Gromov.Curved.Conormal.Quadratic
end
