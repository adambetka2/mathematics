import ym_mass_gap.quantum_rigidity.gtg_unified_geometry
import Mathlib.Algebra.Polynomial.Roots

open YMMassGap.QuantumRigidity.GTGUnifiedGeometry
namespace DPComparison

/-- All loops at the same root share one transport of the fixed color. -/
theorem jointFixed {V E α ι : Type} (Γ : DiscreteGaugeGraph V E)
    (g : V → Equiv.Perm α) (A : E → Equiv.Perm α) (u : V)
    (w : ι → List (E × Bool)) (hw : ∀ i, IsWalk Γ u u (w i)) (x : α) :
    (∀ i, pathHol (gaugeAct Γ g A) (w i) (g u x) = g u x) ↔
      ∀ i, pathHol A (w i) x = x := by
  apply forall_congr'
  intro i
  rw [discrete_path_holonomy_gauge_covariant Γ g A (hw i)]
  simp

/-- Uniform comparison after dividing (2) by q^(n-4).
    b is the common baseline after the maximal square improvement. -/
theorem flatWins (q D C b candidate competitor : ℝ)
    (hc : 0 ≤ C) (hd : 1 ≤ D) (hq : 3*C < q)
    (upper : candidate ≤ b+C)
    (lower : b+D*q-C*(D+1) ≤ competitor) : candidate < competitor := by
  have h := mul_lt_mul_of_pos_left hq (by linarith : 0 < D)
  nlinarith [mul_nonneg hc (sub_nonneg.mpr hd)]

/-- One essential square at most. With a nonzero triangle defect the canonical
    cover already wins. Quantities are divided by q^(n-4). -/
theorem canonicalWins (q D C b competitor : ℝ)
    (hc : 0 ≤ C) (hd : 2 ≤ D) (hq : 3*C < q)
    (lower : b+(D-1)*q-C*(D+1) ≤ competitor) : b < competitor := by
  have h := mul_lt_mul_of_pos_left hq (by linarith : 0 < D-1)
  nlinarith [mul_nonneg hc (sub_nonneg.mpr hd)]

/-- Uniform residue comparison after division by q^(n-5). -/
theorem residueWins (q f u C b candidate competitor : ℝ)
    (hc : 0 ≤ C) (hu : u ≤ 7) (hf : u+8 ≤ f) (hq : 3*C < q)
    (upper : candidate ≤ b+u*q+C*(u+1))
    (lower : b+f*q-C*(f+1) ≤ competitor) : candidate < competitor := by
  have h := mul_lt_mul_of_pos_left hq (by linarith : 0 < f-u)
  nlinarith [mul_nonneg hc (show 0 ≤ f-2*u-1 by linarith)]

theorem distinctConstituents (p even odd : Polynomial ℝ)
    (he : Set.Infinite {x | p.eval x = even.eval x})
    (ho : Set.Infinite {x | p.eval x = odd.eval x})
    (gap : odd.coeff 16 - even.coeff 16 = 84) : False := by
  have h₁ := p.eq_of_infinite_eval_eq even he
  have h₂ := p.eq_of_infinite_eval_eq odd ho
  rw [← h₁, ← h₂] at gap
  linarith

#print axioms jointFixed
#print axioms flatWins
#print axioms canonicalWins
#print axioms residueWins
#print axioms distinctConstituents
end DPComparison
