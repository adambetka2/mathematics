module

public import gromov.curved.dilation.grid

@[expose] public section

/-! A bounded stable obstruction forces every universal multiplier to become the zero polynomial at the zero connection. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Dilation

open Gromov.Jets Ambient Ambient.Graded MvPolynomial
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
    {p : Pol n q →+* K} {P : Ideal (Pol n q)}
    {c : ℝ} (z : Fin q → ℝ)

def project : Pol n q →+* Universal.RingX n q :=
  eval₂Hom C (fun a => Sum.elim X (fun _ => 0) a)

def path (p : Pol n q →+* K) (w : Universal.Index n q → K) : Pol n q →+* Polynomial K :=
  eval₂Hom (Polynomial.C.comp (coeffs p))
    (Sum.elim (fun t => Polynomial.C (w t)) (fun gb => Polynomial.X ^ (deg gb.2 + 1) *
      Polynomial.C (p (Ambient.gamma n gb.1 gb.2))))

omit [CharZero K] in
lemma path_eval (p : Pol n q →+* K) (w : Universal.Index n q → K) (u : K) (f : Pol n q) :
    Polynomial.eval u (path p w f) = eval w (deform p u f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [path,deform]
  | add a b ha hb => rw [map_add,Polynomial.eval_add,ha,hb,map_add,map_add]
  | mul_X a i ha =>
    rw [map_mul,Polynomial.eval_mul,ha,map_mul,map_mul]
    rcases i with t|⟨g,b⟩ <;> simp [path,deform,warped]
    exact .inl (mul_comm _ _)

omit [CharZero K] in
lemma zero_eval (p : Pol n q →+* K) (f : Pol n q) :
    deform p 0 f = MvPolynomial.map (coeffs p) (project f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [deform,project]
  | add a b ha hb => rw [map_add,ha,hb,map_add,map_add]
  | mul_X a i ha =>
    rw [map_mul,ha,map_mul,map_mul]
    rcases i with t|⟨g,b⟩ <;> simp [deform,warped,project]

theorem obstruction (hn : 0 < n) (hs : Stable (horizontal q) (RingHom.ker p))
    (hb : Bounded (RingHom.ker p)) (hi : I n q ≤ RingHom.ker p) :
    I n q ≤ RingHom.ker project := by
  intro f hf
  have : Infinite K := Infinite.of_injective _ (coeffs p).injective
  have he : deform p 0 f = 0 := by
    apply MvPolynomial.funext
    intro w
    have hr : path p w f = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine ((Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℝ))).image
        (coeffs p).injective.injOn).mono ?_
      rintro x ⟨c,hc,rfl⟩
      change Polynomial.eval (coeffs p c) (path p w f) = 0
      rw [path_eval,grid hn hs hb hi hf hc.2,map_zero]
    rw [← path_eval,hr,Polynomial.eval_zero,map_zero]
  rw [zero_eval] at he
  exact (MvPolynomial.map_injective (coeffs p) (coeffs p).injective) (by rwa [map_zero])

end Gromov.Curved.Conormal.Dilation
end
