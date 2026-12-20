import ym_mass_gap.quantum_rigidity.gauge_tensor_geometry

open YMMassGap.QuantumRigidity.GaugeTensorGeometry
open scoped Matrix
namespace SpectralTest

/-- Two grouped legs of a cyclic network. -/
theorem grouped {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) :
    ‖(X * Y).trace‖ ≤ matFrob X * matFrob Y := by
  simpa [cycProd, Fin.prod_univ_succ] using
    trace_cycProd_le_prod_frob (k := 2) (by decide) ![X,Y]

/-- Contract after inserting a support projector, with a bound on the compressed leg. -/
theorem supported {n : ℕ} (P X Y : Matrix (Fin n) (Fin n) ℂ)
    (h : P * X = X) {b : ℝ} (hb : matFrob (Y * P) ≤ b) :
    ‖(X * Y).trace‖ ≤ matFrob X * b := by
  calc
    _ = (‖(X * (Y * P)).trace‖) := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (X * Y) P, ← Matrix.mul_assoc, h]
    _ ≤ _ := (grouped X (Y * P)).trans (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _))

#print axioms supported
end SpectralTest

namespace SpectralTest

/-- Exact per-channel square completion. w is the geometric mean of the endpoint degrees. -/
theorem channel (s w : ℝ) (hs : 0 < s) (hw : 0 < w) :
    1 / w + w / (s * (1+s))^2 - 2 / (s * (1+s)) + (s^2+2*s)*w / (s*(1+s))^2 =
    2 / (1+s) + ((w-s)/s)^2 / w := by
  have hp : 0 < 1+s := by positivity
  field_simp
  ring

/-- The selected channels may spend only the total mismatch budget.
    W is the directed sum of geometric means and T the directed edge count. -/
theorem budget (s R T W k U E : ℝ) (hs : 0 < s) (he : 0 ≤ E)
    (hu : U ≤ T) (hw : W ≤ s^2*T)
    (h : 2*k/(1+s) + E - (s^2+2*s)*U/(s*(1+s))^2 ≤
        2*R + W/(s*(1+s))^2 - 2*T/(s*(1+s))) :
    k ≤ R*(1+s) := by
  have hp : 0 < 1+s := by positivity
  have hc : 0 < s*(1+s) := by positivity
  have bound : 2*k/(1+s) ≤ 2*R := by
    calc
      _ ≤ 2*R + W/(s*(1+s))^2 - 2*T/(s*(1+s)) + (s^2+2*s)*T/(s*(1+s))^2 := by
          have h' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu (show 0 ≤ s^2+2*s by positivity)) (sq_nonneg (s*(1+s)))
          linarith
      _ ≤ 2*R + (s^2*T)/(s*(1+s))^2 - 2*T/(s*(1+s)) + (s^2+2*s)*T/(s*(1+s))^2 := by
          have h' := div_le_div_of_nonneg_right hw (sq_nonneg (s*(1+s)))
          linarith
      _ = 2*R := by field_simp; ring
  linarith [(div_le_iff₀ hp).mp bound]

#print axioms channel
#print axioms budget
end SpectralTest

namespace SpectralTest

/-- A fixed loop amplitude lower-bounds the product of leg norms in every frame. -/
theorem loopCost {d k : ℕ} (hk : 2 ≤ k)
    (g inv A : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (hl : ∀ i, inv i * g i = 1) (hr : ∀ i, g i * inv i = 1)
    (t : ℝ) (ht : ‖(cycProd k A).trace‖ = t^k) :
    let wrap := fun i : Fin (k+1) => (⟨i.val % k, Nat.mod_lt _ (by omega)⟩ : Fin k)
    t^k ≤ ∏ i : Fin k, matFrob (g (wrap i.castSucc) * A i * inv (wrap i.succ)) := by
  intro wrap
  rw [← ht, ← cycProd_gauge_invariant (by omega : 1 ≤ k) g inv hl hr A]
  exact trace_cycProd_le_prod_frob hk _

#print axioms loopCost
end SpectralTest
