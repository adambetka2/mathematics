module

public import gromov.frame

@[expose] public section

/-! A single real polynomial denominator works for all good jets.
It is the sum of squares of generators of the contracted ideal. -/

set_option autoImplicit false
noncomputable section

open Gromov.Jets MvPolynomial

namespace Gromov.Universal

variable {n q k : ℕ}

theorem denominator (n q k : ℕ) :
    ∃ b ∈ coeffs n q k, b ∈ ideal n q ∧ ∀ p : Point n q ℝ,
      0 ≤ p b ∧ (p b = 0 ↔ Bad p k) := by
  obtain ⟨S,hS⟩ := (isNoetherianRing_iff_ideal_fg _).mp (noetherian n q k) (contracted n q k)
  have gen : Ideal.span (S : Set (coeffs n q k)) = contracted n q k := hS
  have mem (f : coeffs n q k) (hf : f ∈ S) : f.val ∈ ideal n q := by
    have h : f ∈ contracted n q k := gen ▸ Ideal.subset_span (show f ∈ (S : Set _) from hf)
    exact h
  let b := ∑ f ∈ S, f.val ^ 2
  have hb : b ∈ coeffs n q k := (coeffs n q k).sum_mem fun f _ => pow_mem f.property _
  have hi : b ∈ ideal n q := by
    exact (ideal n q).sum_mem fun f hf => by
      rw [pow_two]
      exact Ideal.mul_mem_left _ _ (mem f hf)
  refine ⟨b,hb,hi,?_⟩
  intro p
  have he : p b = ∑ f ∈ S, p f.val ^ 2 := by simp [b]
  refine ⟨by rw [he]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _,?_,?_⟩
  · intro hz
    rw [he,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at hz
    unfold Bad
    rw [← gen,Ideal.span_le]
    intro f hf
    exact sq_eq_zero_iff.mp (hz f hf)
  · exact fun h => (bad_iff p).mp h _ hb hi

/-- Only one denominator. Its entire real zero locus is covered by finitely
many systems of n+1 polynomial equations at points of full Jacobian rank. -/
theorem algebraic_certificate (hn : 0 < n) (hq : slots n < q) :
    ∃ b ∈ coeffs n q (limit n), b ∈ ideal n q ∧
    ∃ G : Finset (RingX n q), ∀ p : Point n q ℝ, p b = 0 →
      ∃ (g : Fin (n+1) → RingX n q) (u : Fin (n+1) → Index n q),
      (∀ i, g i ∈ G ∧ g i ∈ coeffs n q (limit n) ∧ p (g i) = 0 ∧
        u i ∈ level n q (limit n)) ∧ (jac p g u).det ≠ 0 := by
  obtain ⟨b,hb,hi,he⟩ := denominator n q (limit n)
  obtain ⟨G,hG⟩ := finite_cover hn hq
  exact ⟨b,hb,hi,G,fun p hp => hG ℝ p ((he p).2.mp hp)⟩

end Gromov.Universal
end
