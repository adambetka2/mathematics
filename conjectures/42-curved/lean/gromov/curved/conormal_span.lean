module

public import gromov.curved.conormal_coeffs

@[expose] public section

/-! Only finitely many independent constraints can be absorbed by varying an auxiliary covector. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

variable {ι : Type} {R : Type} [CommRing R] [Algebra ℚ R] {P Q : Ideal R}
    {D : ι → Derivation ℚ R R} {F G : MvPolynomial ι R}

variable [Fintype ι] {K : Type} [Field K]

lemma finite_span (z : ℕ → ι → K) :
    ∃ b : ℕ, ∀ (v : ι → K), (∀ j < b, ∑ i, z j i * v i = 0) →
      ∀ j, ∑ i, z j i * v i = 0 := by
  classical
  obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := K)
    (Set.range z)).mp (IsNoetherian.noetherian _)
  have he' : ∀ a : ↥s, ∃ i : ℕ, z i = a.val := fun a => hs a.property
  choose t ht using he'
  let b := (Finset.univ : Finset ↥s).sup t + 1
  refine ⟨b,fun v hv j => ?_⟩
  have hh : z j ∈ Submodule.span K (s : Set (ι → K)) := by
    rw [← he]
    exact Submodule.subset_span (Set.mem_range_self j)
  generalize z j = y at hh ⊢
  induction hh using Submodule.span_induction with
  | mem y hy =>
    let a : ↥s := ⟨y,hy⟩
    change ∑ i, a.val i * v i = 0
    rw [← ht a]
    exact hv _ (Nat.lt_succ_of_le (Finset.le_sup (f := t) (Finset.mem_univ _)))
  | zero => simp
  | add y w _ _ hy hw => simp [add_mul,Finset.sum_add_distrib,hy,hw]
  | smul a y _ hy => simp [mul_assoc,← Finset.mul_sum,hy]

lemma extend {p : R →+* K} [CharZero K] (d : Derivation ℚ R R)
    (h : ∀ x, p x = 0 → p (d x) = 0) :
    ∃ δ : Derivation ℚ K K, ∀ x, δ (p x) = p (d x) := by
  let a : R →ₐ[ℚ] K := { p with
    commutes' := fun c => DFunLike.congr_fun
      (RingHom.ext_rat (p.comp (algebraMap ℚ R)) (algebraMap ℚ K)) c }
  exact Extension.extend a (fun x => p (d x)) (by simp)
    (by intro x y; simp [Derivation.leibniz,smul_eq_mul,a]) (by simp) h

theorem triangular {p : R →+* K} {ξ : ι → K}
    (A : ℕ → MvPolynomial ι R) (V : ℕ → Derivation ℚ R R)
    (h : ∀ j, eval₂Hom p ξ (A j) = 0)
    (hv : ∀ i j, j < i → dx (V i) (A j) = 0)
    (hs : ∃ b, ∀ i ≥ b, ∀ x, p x = 0 → p (V i x) = 0) :
    ∃ b, ∀ i ≥ b, eval₂Hom p ξ (dx (V i) (A i)) = 0 := by
  let _ : CharZero K := (RingHom.charZero_iff
    (p.comp (algebraMap ℚ R)).injective).mp inferInstance
  let z := fun j k => eval₂Hom p ξ (pderiv k (A j))
  obtain ⟨a,ha⟩ := finite_span z
  obtain ⟨b,hb⟩ := hs
  refine ⟨max a b,fun i hi => ?_⟩
  obtain ⟨δ,hδ⟩ := extend (V i) (hb i (by omega))
  have hz (j) : eval₂Hom p ξ (dx (V i) (A j)) + ∑ k, z j k * δ (ξ k) = 0 := by
    rw [← show δ (eval₂Hom p ξ (A j)) = eval₂Hom p ξ (dx (V i) (A j)) +
      ∑ k, z j k * δ (ξ k) from at_field hδ ξ (A j),h,map_zero]
  have hall := ha (fun k => δ (ξ k)) (by
    intro j hj
    simpa only [hv i j (by omega),map_zero,zero_add] using hz j) i
  exact (add_eq_zero_iff_eq_neg.mp (hz i)).trans (by rw [hall,neg_zero])

end Gromov.Curved.Conormal
end
