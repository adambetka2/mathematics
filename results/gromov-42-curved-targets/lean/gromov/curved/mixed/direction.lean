module

public import gromov.curved.mixed.ratio

@[expose] public section

/-! Lift a projective ratio over the generic rank-one matrix and orient the columns so the ratio specializes. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Mixed

open Polynomial
variable {R K L : Type} [CommRing R] [Field K] [Field L]
    {p : R →+* K} {φ : R →+* L} {t : K} {u : L}
    {f g : H → R}

structure Direction (p : R →+* K) (φ : R →+* L) (f g : H → R) (u : L) (t : K) : Prop where
  live : ∃ i, φ (g i) ≠ 0
  proportional : ∀ i, φ (f i) = u * φ (g i)
  passes : RingHom.ker (eval₂RingHom φ u) ≤ RingHom.ker (eval₂RingHom p t)

open IsLocalRing
variable [IsAlgClosed K]

lemma reduce {V : ValuationSubring L} {a : R →+* V}
    (ha : V.toSubring.subtype.comp a = φ) (hr : RingHom.ker ((residue V).comp a) = RingHom.ker p)
    (hu : u ∈ V) :
    ∃ t : K, RingHom.ker (eval₂RingHom φ u) ≤ RingHom.ker (eval₂RingHom p t) := by
  let v : V := ⟨u,hu⟩
  obtain ⟨t,ht⟩ := specialize hr.symm (residue V v)
  refine ⟨t,fun F hF => ht ?_⟩
  have he : eval₂ a v F = 0 := by
    apply V.toSubring.subtype_injective
    rw [hom_eval₂,ha,map_zero]
    exact hF
  change eval₂ ((residue V).comp a) _ F = 0
  rw [← hom_eval₂,he,map_zero]

theorem orient (hl : RingHom.ker φ ≤ RingHom.ker p)
    (hm : ∀ i j, φ (f i) * φ (g j) = φ (f j) * φ (g i))
    (hn : ∃ i, φ (f i) ≠ 0 ∨ φ (g i) ≠ 0) :
    (∃ u t, Direction p φ f g u t) ∨ ∃ u t, Direction p φ g f u t := by
  obtain ⟨V,a,ha,hr⟩ := dominate (RingHom.ker_isPrime p) hl φ rfl
  have H (f g : H → R) (i : Mixed.H) (hg : φ (g i) ≠ 0)
      (hm : ∀ j, φ (f j) * φ (g i) = φ (f i) * φ (g j))
      (hv : φ (f i) / φ (g i) ∈ V) : ∃ u t, Direction p φ f g u t := by
    obtain ⟨t,ht⟩ := reduce ha hr hv
    refine ⟨_,t,⟨i,hg⟩,fun j => ?_,ht⟩
    rw [div_mul_eq_mul_div,eq_div_iff hg,hm]
  obtain ⟨i,hi⟩ := hn
  have he (j) : φ (g j) * φ (f i) = φ (g i) * φ (f j) := by
    rw [mul_comm,hm,mul_comm]
  by_cases hg : φ (g i) = 0
  · exact .inr (H g f i (hi.resolve_right (not_not.mpr hg)) he (by simp [hg]))
  rcases V.mem_or_inv_mem (φ (f i) / φ (g i)) with h|h
  · exact .inl (H f g i hg (fun j => hm j i) h)
  by_cases hf : φ (f i) = 0
  · exact .inl (H f g i hg (fun j => hm j i) (by simp [hf]))
  rw [inv_div] at h
  exact .inr (H g f i hf he h)

end Gromov.Curved.Conormal.Mixed
end
