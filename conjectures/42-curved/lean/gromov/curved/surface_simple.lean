module

public import gromov.curved.surface_highest

@[expose] public section

/-! At a simple degenerate normal kernel the discriminant and two successive transports give independent conditions. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Surface

variable {R W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup W] [Module R W]

variable {D : Fin 2 → Der R} {A : Data R} {P Q : Ideal R} {V : Variation R}

variable {f g : R} {i : Fin 2} {m j k : ℕ}

lemma Order.transport0 (F : Frame V A) (J : Jet D V) (hf : Order V m f) (hm : 2 ≤ m) :
    Order V (m+1) (T D A.b f) := by
  have hh (i : Fin 3) : Order V (m+1) (A.b i) :=
    fun r s t h => F.b i _ _ _ (by omega)
  exact ((hh 0).mul (hf.d J 0)).add ((hh 1).mul (hf.d J 1))

lemma Order.dT (F : Frame V A) (J : Jet D V) (hf : Order V m f) (hm : 2 ≤ m) (i : Fin 2) :
    V.v i (m+1) 0 (T D A.b f) = A.b 0 * V.v i m 0 f := by
  simp only [Surface.T,map_add,Derivation.leibniz,smul_eq_mul]
  rw [F.b 0 i (m+1) 0 (by omega),F.b 1 i (m+1) 0 (by omega),hf.x J,hf.xy J]
  ring

lemma Frame.regX (F : Frame V A) (hp : P.IsPrime) (hb : A.b 0 ∉ P) :
    ∃ i, V.v i 2 0 A.Δ ∉ P := by
  by_contra! h
  have hh : A.b 0 ^ 2 = -(A.u 2 * V.v 0 2 0 A.Δ + A.v 2 * V.v 1 2 0 A.Δ) := by
    simp [Data.Δ,disc,Data.b,cross,Derivation.leibniz,F.v00,F.u00,
      F.uV 2 0 rfl,F.vU 2 0 rfl,basic]
    ring
  apply hb
  apply hp.mem_of_pow_mem 2
  rw [hh]
  exact P.neg_mem (P.add_mem (P.mul_mem_left _ (h 0)) (P.mul_mem_left _ (h 1)))

lemma Frame.detectX (F : Frame V A) (J : Jet D V) (hp : P.IsPrime) (hb : A.b 0 ∉ P)
    (hd : A.Δ ∈ P) (h1 : T D A.b A.Δ ∈ P) (h2 : T D A.b (T D A.b A.Δ) ∈ P) :
    Detect V P := by
  obtain ⟨i,hi⟩ := F.regX hp hb
  have ht := F.det.transport0 F J (by decide)
  have he : V.v i 3 0 (T D A.b A.Δ) ∉ P := by
    rw [F.det.dT F J (by decide)]
    exact hp.mul_notMem hb hi
  refine ⟨_,_,_,(i,2,0),(i,3,0),(i,4,0),hd,h1,h2,hi,he,?_,?_,?_,?_⟩
  · change V.v i (3+1) 0 (T D A.b (T D A.b A.Δ)) ∉ P
    rw [ht.dT F J (by decide)]
    exact hp.mul_notMem hb he
  · rw [Variation.atI,F.det i 3 0 (by decide)]; exact P.zero_mem
  · rw [Variation.atI,F.det i 4 0 (by decide)]; exact P.zero_mem
  · rw [Variation.atI,ht i 4 0 (by decide)]; exact P.zero_mem

lemma Order.transport1 (F : Frame V A) (J : Jet D V) (hf : Order V m f) (hm : 2 ≤ m) :
    Order V (m+1) (U D A.b f) := by
  have hh (i : Fin 3) : Order V (m+1) (A.b i) :=
    fun r s t h => F.b i _ _ _ (by omega)
  exact ((hh 1).mul (hf.d J 0)).add ((hh 2).mul (hf.d J 1))

lemma Order.dU (F : Frame V A) (J : Jet D V) (hf : Order V m f) (hm : 2 ≤ m) (i : Fin 2) :
    V.v i 0 (m+1) (U D A.b f) = A.b 2 * V.v i 0 m f := by
  simp only [Surface.U,map_add,Derivation.leibniz,smul_eq_mul]
  rw [F.b 1 i 0 (m+1) (by omega),F.b 2 i 0 (m+1) (by omega),hf.y J,hf.yx J]
  ring

lemma Frame.regY (F : Frame V A) (hp : P.IsPrime) (hb : A.b 2 ∉ P) :
    ∃ i, V.v i 0 2 A.Δ ∉ P := by
  by_contra! h
  have hh : A.b 2 ^ 2 = -(A.u 0 * V.v 0 0 2 A.Δ + A.v 0 * V.v 1 0 2 A.Δ) := by
    simp [Data.Δ,disc,Data.b,cross,Derivation.leibniz,F.v11,F.u11,
      F.uV 0 2 rfl,F.vU 0 2 rfl,basic]
    ring
  apply hb
  apply hp.mem_of_pow_mem 2
  rw [hh]
  exact P.neg_mem (P.add_mem (P.mul_mem_left _ (h 0)) (P.mul_mem_left _ (h 1)))

lemma Frame.detectY (F : Frame V A) (J : Jet D V) (hp : P.IsPrime) (hb : A.b 2 ∉ P)
    (hd : A.Δ ∈ P) (h1 : U D A.b A.Δ ∈ P) (h2 : U D A.b (U D A.b A.Δ) ∈ P) :
    Detect V P := by
  obtain ⟨i,hi⟩ := F.regY hp hb
  have ht := F.det.transport1 F J (by decide)
  have he : V.v i 0 3 (U D A.b A.Δ) ∉ P := by
    rw [F.det.dU F J (by decide)]
    exact hp.mul_notMem hb hi
  refine ⟨_,_,_,(i,0,2),(i,0,3),(i,0,4),hd,h1,h2,hi,he,?_,?_,?_,?_⟩
  · change V.v i 0 (3+1) (U D A.b (U D A.b A.Δ)) ∉ P
    rw [ht.dU F J (by decide)]
    exact hp.mul_notMem hb he
  · rw [Variation.atI,F.det i 0 3 (by decide)]; exact P.zero_mem
  · rw [Variation.atI,F.det i 0 4 (by decide)]; exact P.zero_mem
  · rw [Variation.atI,ht i 0 4 (by decide)]; exact P.zero_mem

end Gromov.Curved.Surface
end
