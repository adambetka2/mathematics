module

public import gromov.curved.slice.taylor

@[expose] public section

/-! A tangent field in the coefficient ring gives a formal derivative preserving the extended ideal. Use one of its nonzero components as parameter. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Slice
open MvPowerSeries

variable {σ R K : Type} [CommRing R] [Algebra ℚ R] [Field K] [CharZero K]
    [Fintype σ] [DecidableEq σ] {D : σ → Derivation ℚ R R}

abbrev Series (σ K : Type) := MvPowerSeries σ K
abbrev Vector (σ K : Type) [Field K] := Derivation K (Series σ K) (Series σ K)

def evalAt (F : Series σ K) : Vector σ K →ₗ[Series σ K] Series σ K where
  toFun := fun V => V F
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def flow (b : σ → Series σ K) : Vector σ K := ∑ i, b i • pderiv i

omit [CharZero K] [DecidableEq σ] in
lemma flow_apply (b : σ → Series σ K) (F : Series σ K) :
    flow b F = ∑ i, b i * (pderiv i F) := by
  change evalAt F (∑ i, b i • pderiv i) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => rfl

omit [CharZero K] in
lemma flow_X (b : σ → Series σ K) (j : σ) : flow b (X j) = b j := by
  simp [flow_apply,pderiv_X,Pi.single_apply,mul_ite]

def Tangential (D : σ → Derivation ℚ R R) (J : Ideal R) :=
  ∃ (a : σ → R) (w : σ), a w ∉ J ∧ ∀ f ∈ J, (∑ i, a i * D i f) ∈ J

theorem formal_flow (hc : Commutes D) (p : R →+* K) (ht : Tangential D (RingHom.ker p)) :
    ∃ (b : σ → Series σ K) (w : σ), flow b (X w) = 1 ∧
      ∀ F ∈ (RingHom.ker p).map (taylor hc p), flow b F ∈ (RingHom.ker p).map (taylor hc p) := by
  obtain ⟨a,w,hw,h⟩ := ht
  let T := taylor hc p
  let I := (RingHom.ker p).map T
  let b := fun i => (T (a w))⁻¹ * T (a i)
  refine ⟨b,w,?_,?_⟩
  · rw [flow_X]
    exact MvPowerSeries.inv_mul_cancel _ (by rw [show T = _ from rfl,taylor_const]; exact hw)
  intro F hF
  change F ∈ Ideal.span (T '' (RingHom.ker p : Set R)) at hF
  change flow b F ∈ I
  induction hF using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨f,hf,rfl⟩ := hz
    have hu : flow b (T f) = (T (a w))⁻¹ * T (∑ i, a i * D i f) := by
      simp only [flow_apply,b,T,taylor_shift,map_sum,map_mul,mul_assoc,Finset.mul_sum]
    rw [hu]
    exact I.mul_mem_left _ (Ideal.mem_map_of_mem T (h _ hf))
  | zero => rw [map_zero]; exact I.zero_mem
  | add y z _ _ h₁ h₂ => rw [map_add]; exact I.add_mem h₁ h₂
  | smul x z hz ih =>
    rw [smul_eq_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact I.add_mem (I.mul_mem_left _ ih) (I.mul_mem_right _ hz)

end Gromov.Curved.Conormal.Slice
end
