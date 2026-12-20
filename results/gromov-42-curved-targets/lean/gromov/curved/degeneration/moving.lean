module

public import gromov.curved.degeneration.projection
public import gromov.curved.degeneration.stable

@[expose] public section

/-! A prime under a point with too few tests inherits at least one nonzero coefficient of a symbol minor. A moving conormal must then have unbounded map constraints. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Degeneration

open Gromov.Jets Ambient Ambient.Graded MvPolynomial Coisotropic
variable {n q : ℕ} {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {P Q : Ideal (Pol n q)} {J : Ideal (Symb n q)}

omit [CharZero K] in
lemma silent {F : Symb n q} (h : ∀ d, F.coeff d ∈ RingHom.ker p)
    (v : Fin n → K) : eval₂Hom p v F = 0 := by
  have he : MvPolynomial.map p F = 0 := by
    ext d
    rw [coeff_map]
    exact h d
  change MvPolynomial.eval₂ p v F = 0
  rw [← eval_map,he,map_zero]

theorem minor_survives (hn : 0 < n) (hq : slots n < q) (hu : 2*n ≤ q)
    (hp : P.IsPrime) (ht : ¬Ambient.Tests P) :
    ∃ (c d : Weight n q) (a : Fin n →₀ ℕ), Normal c ∧
      (minor U H Sym2.mk c d).coeff a ∉ P := by
  obtain ⟨K,hK,p,rfl,_⟩ := fraction_at P hp
  have : CharZero K := (RingHom.charZero_iff
    (p.comp (algebraMap ℚ (Pol n q))).injective).mp inferInstance
  obtain ⟨ν,hν,⟨A⟩⟩ := adapt p (Adapter.rank ht hu)
  obtain ⟨η,hη⟩ := Adapter.good hn (hq.trans_le A.count) (A.affordable ht)
  let ξ := TwoJet.embed K η
  by_contra! h
  have hh : SingularTests A.bundle (eval₂Hom p ξ) := by
    intro s
    rw [A.sub]
    exact silent (F := minor U H Sym2.mk (A.c ∘ s) (A.d ∘ s)) (fun d => h _ _ d (A.normal_c s)) ξ
  obtain ⟨b,hb,hb'⟩ := hh.kernel
  obtain ⟨hm,hk⟩ := A.separate _ hb
  exact hb' (hη _ hm hk)

theorem restricts_of (hn : 0 < n) (hq : slots n < q) (hu : 2*n ≤ q)
    (hp : P.IsPrime) (ht : ¬Ambient.Tests P) (hm : Contains J) (hl : baseIdeal J ≤ P) :
    restricts J := by
  obtain ⟨c,d,a,hc,ha⟩ := minor_survives hn hq hu hp ht
  exact ⟨_,hm c d hc,a,fun h => ha (hl h)⟩

lemma projection_cone (Q : Ideal (Pol n q)) : baseIdeal (Slice.cone (horizontal q) Q) = Q := by
  ext a
  change Vanishes (horizontal q) Q (MvPolynomial.C a) ↔ _
  constructor
  · intro h
    simpa using h 0 Q.zero_mem
  intro h f _
  simpa using h

theorem moving_unbounded (hn : 0 < n) (hq : slots n < q) (hu : 2*n ≤ q)
    (hp : P.IsPrime) (ht : ¬Ambient.Tests P) (hQ : Q ∈ (I n q).minimalPrimes)
    (hl : Q ≤ P) (hs : ¬Stable (horizontal q) Q) : ¬Bounded Q := by
  let J := Slice.cone (horizontal q) Q
  have hi : Involutive J := fun _ h _ g => Vanishes.bracket h g hQ.1.1 commute
  have hm : Contains J := fun _ _ h => minor_vanishes system hQ _ _ h
  have hz : nonzero J := by
    unfold Stable at hs
    push Not at hs
    obtain ⟨i,f,hf,hi⟩ := hs
    refine ⟨i,fun h => hi ?_⟩
    have hh : Vanishes (horizontal q) Q (MvPolynomial.X i) := h
    simpa [grad] using hh f hf
  have he : baseIdeal J = Q := projection_cone Q
  rw [← he]
  exact unbounded hq hu (Slice.prime _ hQ.1.1) hi hm hz
    (restricts_of hn hq hu hp ht hm (he.le.trans hl))

end Gromov.Curved.Conormal.Degeneration
end
