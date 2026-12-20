module

public import gromov.curved.hessian_freedom

@[expose] public section

/-! Eliminating the remaining constraints of orders zero and one. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Poly
open Gromov.Universal Gromov.Jets Gromov.Curved.Adjoint MvPolynomial

variable {n q k : ℕ}

open Gromov.TwoJet
variable {L : Type} [Field L] [Algebra ℝ L] {a : ℕ} {J : Perturbation n q}

lemma detects (p : Point n q L) (free : FreeAt p 2) {f : RingX n q}
    (hf : f ∈ subringOf (indices n q 1)) (r : Fin q)
    (hz : line (column p f r) (gradient p f) = 0) : column p f r = 0 := by
  ext j
  let u : Vec L n := Pi.single j 1
  obtain ⟨δ,hd,hδ⟩ := hessian_freedom p free r u
  have fixedC (i : Fin n) : δ (column p f r i) = 0 :=
    fixed p δ hd (pderiv_supported hf _)
  have he := congrArg δ hz
  change δ (∑ i, gradient p f i * column p f r i) = δ 0 at he
  simp only [map_zero,map_sum,Derivation.leibniz,smul_eq_mul,fixedC,mul_zero,zero_add,
    hessian_gradient p hf δ hd r u hδ] at he
  have hn : column p f r j * column p f r j = 0 := by
    simpa [u,line,Pi.single_apply] using he
  exact mul_self_eq_zero.mp hn

lemma value_deriv (p : Point n q L) (free : FreeAt p 1) (r : Fin q)
    {f : RingX n q} (hf : f ∈ subringOf (indices n q 0)) (i : Fin n) :
    ∃ δ : Derivation ℝ L L, δ (gradient p f i) = p (pderiv (r,0) f) := by
  obtain ⟨δ,hd,hδ⟩ := prescribed_layer (a := 0) p free (fun t => if t.1 = r then 1 else 0)
  refine ⟨δ,?_⟩
  unfold gradient
  rw [subringOf,supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨⟨b,t⟩,ht,rfl⟩ := hz
    have hu := degree_zero t (Nat.eq_zero_of_le_zero (included.mp ht))
    subst t
    rw [total_X,zero_add,hδ _ (single_deg i),pderiv_X,Pi.single_apply]
    by_cases h : b = r <;> simp [h]
  | algebraMap a => simp
  | add x y _ _ hx hy => simp only [map_add,hx,hy]
  | mul x y hx hy dx dy =>
    have ex := fixed p δ hd hx
    have ey := fixed p δ hd hy
    simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul,ex,ey,dx,dy,mul_zero,add_zero]

lemma low_order [CharZero L] (hn : 0 < n) (hq : slots n < q) (h : Lower J)
    (p : Point n q L) (hp : RingHom.ker p.toRingHom ∈ (I J).minimalPrimes)
    (full : Function.Injective (first (twoJet (tilt J p))))
    (ha : a ≤ 1) (act : ActiveAt p a) (free : ∀ j > a, FreeAt p j) : False := by
  obtain ⟨f,hf,hz,⟨r,t⟩,he,hu⟩ := act
  change deg t = a at he
  have hf' : f ∈ subringOf (indices n q 1) :=
    subring_mono (fun _ hx => included.mpr ((included.mp hx).trans ha)) hf
  have free₂ := free 2 (by omega)
  have hg : gradient p f ≠ 0 := by
    intro hg
    apply hu
    by_cases ht : t = 0
    · subst t
      have ha₀ : a = 0 := he.symm.trans (by simp [deg])
      clear he
      subst a
      obtain ⟨δ,hδ⟩ := value_deriv p (free 1 (by decide)) r hf ⟨0,hn⟩
      rw [hg] at hδ
      exact hδ.symm.trans (map_zero δ)
    · obtain ⟨j,rfl⟩ := first_index t ⟨ht,by omega⟩
      exact congrFun (detects p free₂ hf' r (by rw [hg,map_zero])) j
  apply impossible h p hp full hz
  apply rank_test hq _ full _ hg
  intro v hv hs b
  obtain ⟨u,hc,hne⟩ := polarized v hv _ _ hs (detects p free₂ hf' b)
  obtain ⟨δ,hd,hδ⟩ := hessian_freedom p free₂ b u
  refine ⟨δ,fun i => ?_,_,hne,hessian_rank h p δ hd b u hδ v⟩
  rw [hessian_gradient p hf' δ hd b u hδ,hc,mul_zero]

/-- Every component of the true multiplier ideal forces more than n
algebraic dependencies, even when position is among the variables. -/
theorem exclusion [CharZero L] (hn : 0 < n) (hq : slots n < q) (h : Lower J)
    (p : Point n q L) (hp : RingHom.ker p.toRingHom ∈ (I J).minimalPrimes)
    {B : Finset (Index n q)} (hc : B.card ≤ n) (hb : Omit p B) : False := by
  obtain ⟨f,hf,hne⟩ := seed hq h.mem
  obtain ⟨a,act,free⟩ := last_active p hb ⟨f,hp.1.2 hf,hne⟩
  have low := (corrected_defect h p hb).trans hc
  by_cases ha : 2 ≤ a
  · exact high hn hq h p hp low ha act (free _ (Nat.lt_succ_self a))
  · exact low_order hn hq h p hp (good_direction hn hq _ low).1 (by omega : a ≤ 1) act free

end Gromov.Curved.Poly
end
