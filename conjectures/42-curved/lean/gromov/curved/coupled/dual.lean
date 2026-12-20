module

public import gromov.curved.coupled.rates

@[expose] public section

/-! An arbitrary infinitesimal motion forces the coefficient matrix to be invertible. A nonzero relation would put every vector in its image. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Coupled

open Mixed
variable {K : Type} [Field K] [CharZero K] {U : Data K} {T : Block K} {r : K}

def compute (U : Data K) : (H → K) →ₗ[K] (H → K) where
  toFun := fun v => ![pairing v U.1, pairing v (axial U.2.1), pairing v U.2.2]
  map_add' := by
    intro x y
    funext j
    fin_cases j <;> simp [pairing] <;> ring
  map_smul' := by
    intro x y
    funext j
    fin_cases j <;> simp [pairing] <;> ring

lemma pair_rate (δ : Derivation ℚ K K) (v a b : H → K)
    (hd : ∀ i, δ (a i) = b i) (hz : pairing v a = 0) :
    pairing (-(δ ∘ v)) a = pairing v b := by
  have he := congrArg δ hz
  simp only [pairing,map_zero,map_add,Derivation.leibniz,hd,smul_eq_mul] at he
  simp only [pairing,Pi.neg_apply,Function.comp_apply]
  linear_combination -he

lemma Rates.onto (h : Rates U) : Function.Surjective (compute U) := by
  by_contra ht
  have hi := mt LinearMap.injective_iff_surjective.mp ht
  rw [injective_iff_map_eq_zero] at hi
  push Not at hi
  obtain ⟨v,hv,hn⟩ := hi
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  change v i ≠ 0 at hi
  let f := fun x : K => ((v i)⁻¹ * x) • unit (K := K) i
  have he (x) : pairing v (f x) = x := by
    have hh : pairing v (f x) = ((v i)⁻¹ * x) * pairing (unit i) v := by
      simp only [pairing,f,Pi.smul_apply,smul_eq_mul]
      ring
    rw [hh,pairing_unit,mul_comm, mul_inv_cancel_left₀ hi]
  apply ht
  intro z
  obtain ⟨δ,ha,hb,hc⟩ := h (f (z 0)) (f (z 1)) (f (z 2))
  refine ⟨-(δ ∘ v),?_⟩
  funext j
  fin_cases j
  · exact (pair_rate δ v _ _ ha (congrFun hv 0)).trans (he _)
  · exact (pair_rate δ v _ _ hb (congrFun hv 1)).trans (he _)
  exact (pair_rate δ v _ _ hc (congrFun hv 2)).trans (he _)

lemma Rates.probes (h : Rates U) :
    ∃ a b c, ∀ t : K, pairing a (quadLine U t) = 1 ∧ pairing b (quadLine U t) = t ∧
      pairing c (quadLine U t) = t^2 := by
  obtain ⟨a,ha⟩ := h.onto ![1,0,0]
  obtain ⟨b,hb⟩ := h.onto ![0,1,0]
  obtain ⟨c,hc⟩ := h.onto ![0,0,1]
  refine ⟨a,b,c,fun t => ?_⟩
  have he (v : H → K) : pairing v (quadLine U t) =
      compute U v 0 + t * compute U v 1 + t^2 * compute U v 2 := by
    simp [compute,pairing,quadLine]
    ring
  rw [he,he,he,ha,hb,hc]
  simp

end Gromov.Curved.Conormal.Coupled
end
