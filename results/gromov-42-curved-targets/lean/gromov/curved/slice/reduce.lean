module

public import gromov.curved.slice.finite

@[expose] public section

/-! Normalize an annihilating functional in a dominating valuation and reduce it. Its highest surviving coefficient may change. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Slice
open MvPowerSeries

variable {σ R K : Type} [CommRing R] [Algebra ℚ R] [Field K] [CharZero K]
    [Fintype σ] [DecidableEq σ] {D : σ → Derivation ℚ R R}

open IsLocalRing
variable {V : ValuationSubring K} {p : R →+* K} {a : R →+* V}
    [CharZero (ResidueField V)]


omit [Fintype σ] [DecidableEq σ] [CharZero K] [CharZero (ResidueField V)] in
lemma descend_sum {E : Finset (Power σ)}
    {c : E → K} {z : E → V} {s : K} (hz : ∀ i, (z i : K) = s * c i)
    {f : E → V} {g : E → K} (he : ∀ i, (f i : K) = g i)
    (h : ∑ i, c i * g i = 0) : ∑ i, residue V (z i) * residue V (f i) = 0 := by
  have hh : ∑ i, z i * f i = 0 := by
    apply V.toSubring.subtype_injective
    rw [map_sum,map_zero]
    simp only [show ∀ x y : V, V.toSubring.subtype (x*y) = (x : K)*(y : K) from fun _ _ => rfl,hz,
      he,mul_assoc,← Finset.mul_sum,h,mul_zero]
  simpa only [map_sum,map_mul,map_zero] using congrArg (residue V) hh

lemma reduce_shift (hc : Commutes D) (ha : V.toSubring.subtype.comp a = p)
    {E : Finset (Power σ)} {c : E → K} {z : E → V} {s : K}
    (hz : ∀ i, (z i : K) = s * c i) (f : R) (b : Power σ)
    (h : read c (taylor hc p f * monomial b 1) = 0) :
    read (fun i => residue V (z i)) (taylor hc ((residue V).comp a) f * monomial b 1) = 0 := by
  let u := fun i : E => if b ≤ i.val then (a (iter D (i.val-b) f) *
    a (algebraMap ℚ R (fact (i.val-b) : ℚ)⁻¹)) else 0
  have hx {L : Type} [Field L] [CharZero L] (φ : V →+* L) (i : E) :
      φ (u i) = coeff i.val (taylor hc (φ.comp a) f * monomial b 1) := by
    have H (r : ℚ) : φ (a (algebraMap ℚ R r)) = (r : L) :=
      DFunLike.congr_fun (RingHom.ext_rat ((φ.comp a).comp (algebraMap ℚ R)) (algebraMap ℚ L)) r
    simp only [u,apply_ite φ,map_mul,H,coeff_mul_monomial,coeff_taylor,RingHom.comp_apply,
      Rat.cast_inv,Rat.cast_natCast,div_eq_mul_inv,mul_one,map_zero]
  rw [read_apply] at h ⊢
  simp only [← hx (residue V)]
  exact descend_sum hz (fun i => by rw [← ha]; exact hx V.toSubring.subtype i) h

theorem monomial_outside (hc : Commutes D) (ha : V.toSubring.subtype.comp a = p)
    (ht : Tangential D (RingHom.ker p)) (L : Finset (Power σ)) :
    ∃ d ∉ L, monomial d 1 ∉ (RingHom.ker p).map (taylor hc ((residue V).comp a)) := by
  obtain ⟨B,hB,hL,hI,F,hF⟩ := avoid hc p ht L
  obtain ⟨E,c,rfl⟩ := hB.write
  have hn : ∃ i, c i ≠ 0 := by
    by_contra! h
    exact hF (by simp [read_apply,h])
  obtain ⟨z,s,j,hj,hz⟩ := normalize V c hn
  refine ⟨j.val,?_,?_⟩
  · intro hm
    have hu := hz j
    rw [← read_one c j,hL _ hm,mul_zero,hj] at hu
    exact one_ne_zero hu
  · intro hm
    let T := taylor hc ((residue V).comp a)
    let S := T '' (↑(RingHom.ker p) : Set R)
    have h (G) (hg : G ∈ S) (b : Power σ) :
        read (fun i => residue V (z i)) (G * monomial b 1) = 0 := by
      obtain ⟨f,hf,rfl⟩ := hg
      exact reduce_shift hc ha hz f b (hI _ (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hf)))
    have hh := read_ideal h _ hm
    rw [read_one,hj,map_one] at hh
    exact one_ne_zero hh

omit [CharZero K] in
lemma positive (I : Ideal (Series σ K))
    (h : ∀ L : Finset (Power σ), ∃ d ∉ L, monomial d 1 ∉ I) :
    ∃ Y : Ideal (Series σ K), Y.IsPrime ∧ I ≤ Y ∧ ∃ i, X i ∉ Y := by
  classical
  by_contra! hh
  have he (i : σ) : (X i : Series σ K) ∈ I.radical := by
    rw [Ideal.radical_eq_sInf]
    exact Submodule.mem_sInf.mpr fun p hp => hh p hp.2 hp.1 i
  choose m hm using fun i => Ideal.mem_radical_iff.mp (he i)
  let v : (∀ i, Fin (m i + 1)) → Power σ := fun w =>
    Finsupp.equivFunOnFinite.symm (fun i => (w i).val)
  let L := Finset.univ.image v
  obtain ⟨d,hd,hn⟩ := h L
  have hnot : ¬ ∀ i, d i ≤ m i := by
    intro ht
    exact hd (Finset.mem_image.mpr ⟨fun i => ⟨d i,Nat.lt_succ_of_le (ht i)⟩,Finset.mem_univ _,
      Equiv.symm_apply_apply _ d⟩)
  push Not at hnot
  obtain ⟨i,hi⟩ := hnot
  let b := Finsupp.single i (m i)
  have hb : b ≤ d := Finsupp.single_le_iff.mpr hi.le
  have hy : monomial b 1 ∈ I := by simpa only [X_pow_eq] using hm i
  have hu := I.mul_mem_right (monomial (d-b) 1) hy
  rw [monomial_mul_monomial,one_mul,add_tsub_cancel_of_le hb] at hu
  exact hn hu

theorem point (hc : Commutes D) (ha : V.toSubring.subtype.comp a = p)
    (ht : Tangential D (RingHom.ker p)) :
    ∃ Y : Ideal (Series σ (ResidueField V)), Y.IsPrime ∧
      (RingHom.ker p).map (taylor hc ((residue V).comp a)) ≤ Y ∧ ∃ i, X i ∉ Y :=
  positive _ (monomial_outside hc ha ht)

end Gromov.Curved.Conormal.Slice
end
