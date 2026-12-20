module

public import gromov.active
public import gromov.extension

@[expose] public section

/-! No assumption that the specialization is a smooth point is needed.
In characteristic zero the absence of an active equation makes the whole
top layer free. Propagate activity up to and including the last layer. -/

set_option autoImplicit false
noncomputable section

open Gromov.Jets Gromov.TwoJet MvPolynomial

namespace Gromov.Universal

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K] {n q k a : ℕ}

theorem free_of_inactive (p : Point n q K) (h : ¬ Active p (a+1)) :
    freeLayer p a := by
  intro t ht hd
  let A := coeffs n q (a+1)
  let e : A →ₐ[ℝ] K := p.comp A.val
  let d : A → K := fun f => p (pderiv t f.val)
  have add (f g : A) : d (f+g) = d f + d g := by
    change p (pderiv t (f.val + g.val)) = _
    rw [map_add,map_add]
  have prod (f g : A) : d (f*g) = e f * d g + e g * d f := by
    change p (pderiv t (f.val * g.val)) = _
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul]
    rfl
  have base (r : ℝ) : d (algebraMap ℝ A r) = 0 := by
    change p (pderiv t (C r)) = _
    rw [pderiv_C,map_zero]
  have zero (f : A) (hf : e f = 0) : d f = 0 := by
    by_contra hn
    exact h ⟨f.val,f.property,hf,t,ht,hd,hn⟩
  obtain ⟨δ,hδ⟩ := Extension.extend e d add prod base zero
  refine ⟨δ,?_⟩
  intro j hj
  have hx : X j ∈ A := coeff_X j.1 (a := j.2) (mem_level.mp hj)
  have he : δ (p (X j)) = p (pderiv t (X j)) := hδ ⟨X j,hx⟩
  rw [he,pderiv_X,Pi.single_apply]
  split <;> simp

/-- A bad extension imposes a fresh equation of the highest order whenever
the low-defect and minimal-component conditions hold at the previous level. -/
theorem top_constraint (hn : 0 < n) (hq : slots n < q)
    (p : Point n q K) (hk : start n ≤ k)
    (generic : component k p.toRingHom ∈ (contracted n q k).minimalPrimes)
    (bad : contracted n q (k+1) ≤ component (k+1) p.toRingHom)
    (low : Module.finrank K (relations ℝ (twoJet p)) ≤ n) :
    ¬ freeLayer p k := by
  obtain ⟨⟨a,ha,hak,hA⟩,step⟩ := component_layers hn hq p hk generic bad low
  suffices ∀ b, a ≤ b → b ≤ k → Active p b from
    step k (by omega) le_rfl (this k hak le_rfl)
  intro b hb
  induction b, hb using Nat.le_induction with
  | base => exact fun _ => hA
  | succ b hb ih =>
    intro hbk
    by_contra he
    exact step b (by omega) (by omega) (ih (by omega)) (free_of_inactive p he)

theorem propagate (hn : 0 < n) (hq : slots n < q)
    (p : Point n q K) (hk : start n ≤ k)
    (generic : component k p.toRingHom ∈ (contracted n q k).minimalPrimes)
    (bad : contracted n q (k+1) ≤ component (k+1) p.toRingHom)
    (low : Module.finrank K (relations ℝ (twoJet p)) ≤ n) :
    Active p (k+1) := by
  by_contra he
  exact top_constraint hn hq p hk generic bad low (free_of_inactive p he)

end Gromov.Universal
end
