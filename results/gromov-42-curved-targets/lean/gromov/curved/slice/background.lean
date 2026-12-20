module

public import gromov.curved.slice.vary
public import gromov.curved.slice.high

@[expose] public section

/-! Moving the map while keeping the target fixed. The variation of every target coefficient is exactly its chain rule term. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Slice
open MvPowerSeries

open Gromov.Jets Ambient
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
    {p : Pol n q →+* K} {ξ : Fin n → K}

variable {η : Fin n → ℚ} {l : Fin q} {a : MI n} {δ : Derivation ℚ K K}

abbrev pull (p : Pol n q →+* K) (ξ : Fin n → K) (η : Fin n → ℚ) :=
  base commute p ξ η

lemma horizontal_coord (r : Fin q) (b : MI n) (i : Fin n) :
    horizontal q i (Ambient.coord r b) = Ambient.coord r (b + unitMI i) := map_coord _ _ _

lemma horizontal_gamma (g : Component q) (b : MI q) (i : Fin n) :
    horizontal q i (Ambient.gamma n g b) = ∑ r, Ambient.gamma n g (b + unitMI r) * U r i := map_gamma _ _ _

lemma impulse (hd : ∀ f, δ (p f) = p (Ambient.diff (l,a) f)) (r : Fin q) (b : MI n) :
    vary δ (pull p ξ η (Ambient.coord r b)) = if r = l then pulse K a b else 0 := by
  ext d
  induction d using power_induction generalizing b with
  | base =>
    rw [coeff_zero_eq_constantCoeff_apply,vary_const,pull,base_const,hd,coeff_zero_eq_constantCoeff_apply]
    have hc : Ambient.diff (l,a) (Ambient.coord r b) = if (r,b) = (l,a) then 1 else 0 := by
      simp [Ambient.diff,Ambient.coord,MvPolynomial.pderiv_X,Pi.single_apply,eq_comm]
    rw [hc]
    by_cases h : r = l <;> simp [h,apply_ite p,pulse_const]
  | step d j ih =>
    apply next_coeff j
    rw [vary_deriv,pull]
    cases j with
    | none =>
      rw [base_none,map_zero]
      split <;> simp [pulse_none]
    | some i =>
      rw [base_some,horizontal_coord,ih]
      split <;> simp [pulse_some]

lemma unique {ι : Type} (f : ι → Plane n K)
    (hc : ∀ i, constantCoeff (f i) = 0)
    (hd : ∀ i j, pderiv j (f i) ∈ Ideal.span (Set.range f)) : ∀ i, f i = 0 := by
  let I := Ideal.span (Set.range f)
  have he : I ≤ RingHom.ker constantCoeff := Ideal.span_le.mpr (by
    rintro _ ⟨i,rfl⟩
    exact hc i)
  have hs (j : Option (Fin n)) (x : Plane n K) (hx : x ∈ I) : pderiv j x ∈ I := by
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨i,rfl⟩ := hx; exact hd i j
    | zero => rw [map_zero]; exact I.zero_mem
    | add a b _ _ ha hb => rw [map_add]; exact I.add_mem ha hb
    | smul a b hb _ih =>
      rw [smul_eq_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      exact I.add_mem (I.mul_mem_left _ _ih) (I.mul_mem_right _ hb)
  intro i
  ext d
  suffices ∀ x ∈ I, coeff d x = coeff d 0 from this _ (Ideal.subset_span (Set.mem_range_self _))
  induction d using power_induction with
  | base =>
    intro x hx
    rw [coeff_zero_eq_constantCoeff_apply,map_zero]
    exact he hx
  | step a j ih =>
    intro x hx
    apply next_coeff j
    rw [map_zero]
    exact ih _ (hs _ _ hx)

lemma background (hd : ∀ f, δ (p f) = p (Ambient.diff (l,a) f))
    (ha : a ≠ 0) (g : Component q) (b : MI q) :
    vary δ (pull p ξ η (Ambient.gamma n g b)) =
      pull p ξ η (Ambient.gamma n g (b + unitMI l)) * pulse K a 0 := by
  let B := pull p ξ η
  let f (k : MI q) := vary δ (B (Ambient.gamma n g k)) - B (Ambient.gamma n g (k + unitMI l)) * pulse K a 0
  apply sub_eq_zero.mp
  apply unique f _ _ b
  · intro k
    simp only [f,B,pull,map_sub,vary_const,base_const,hd,map_mul,pulse_const,
      ite_eq_right (Ne.symm ha),mul_zero,sub_zero]
    simp [Ambient.diff,Ambient.gamma]
  · intro k j
    cases j with
    | none =>
      simp only [f,B,pull,map_sub,vary_deriv,base_none,map_zero,Derivation.leibniz,pulse_none,
        smul_zero,add_zero,sub_zero]
      exact Ideal.zero_mem _
    | some i =>
      have he : pderiv (some i) (f k) = ∑ r, B (U r i) * f (k+unitMI r) := by
        have hv (r : Fin q) :
            vary δ (B (U r i)) = if r = l then pulse K a (unitMI i) else 0 := impulse hd r _
        have hh (t) : pderiv (some i) (B (Ambient.gamma n g t)) =
            ∑ r, B (Ambient.gamma n g (t + unitMI r)) * B (U r i) := by
          rw [show B = base commute p ξ η from rfl,base_some,horizontal_gamma,map_sum]
          simp only [map_mul]
        simp only [f,map_sub,vary_deriv,hh,Derivation.leibniz,smul_eq_mul,map_sum,hv,
          pulse_some,zero_add,Finset.sum_add_distrib,mul_ite,mul_zero,
          Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.mul_sum,mul_sub,
          Finset.sum_sub_distrib]
        rw [add_sub_add_left_eq_sub]
        congr 1
        exact Finset.sum_congr rfl fun r _ => by rw [add_right_comm k (unitMI l)]; ring
      rw [he]
      exact Ideal.sum_mem _ (fun r _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self _)))

end Gromov.Curved.Conormal.Slice
end
