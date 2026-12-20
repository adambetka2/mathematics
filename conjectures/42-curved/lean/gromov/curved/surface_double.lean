module

public import gromov.curved.surface_simple

@[expose] public section

/-! Rank loss of both normal equations. A second derivative in one cubic variation suffices to add the third independent condition. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Surface

variable {R W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup W] [Module R W]

variable {D : Fin 2 → Der R} {A : Data R} {P Q : Ideal R} {V : Variation R}

variable {f g : R} {i : Fin 2} {m j k : ℕ}

def discr (u : Triple R) := u 1 * u 1 - 4 * u 0 * u 2

lemma two_not_mem (hp : P.IsPrime) : (2:R) ∉ P := by simpa using unit_not_mem hp 2 (by decide)
lemma four_not_mem (hp : P.IsPrime) : (4:R) ∉ P := by simpa using unit_not_mem hp 4 (by decide)

omit [Algebra ℚ R] in
lemma neg_avoids (h : f ∉ P) : -f ∉ P := fun e => h (by simpa using P.neg_mem e)

lemma Frame.special (F : Frame V A) (hp : P.IsPrime)
    (hb : ∀ i, A.b i ∈ P) (hu : A.u 2 ∈ P) : Detect V P := by
  by_cases h : A.u 1 ∈ P
  · by_cases h0 : A.u 0 ∈ P
    · refine ⟨_,_,_,(0,2,0),(0,1,1),(0,0,2),h0,h,hu,?_,?_,?_,?_,?_,?_⟩
      all_goals simp [Variation.atI,F.u00,F.u01,F.u11,basic,hp.one_notMem,two_not_mem hp]
    · refine ⟨_,_,_,(0,1,1),(0,0,2),(1,0,2),h,hu,hb 1,?_,?_,?_,?_,?_,?_⟩
      all_goals simp [Variation.atI,F.u01,F.u11,F.uV 0 2 rfl,basic,hp.one_notMem,
        two_not_mem hp,F.by'.2.1,h0]
  · refine ⟨_,_,_,(0,0,2),(1,0,2),(1,2,0),hu,hb 0,hb 2,?_,?_,?_,?_,?_,?_⟩
    all_goals simp [Variation.atI,F.u11,F.uV 0 2 rfl,F.uV 2 0 rfl,basic,hp.one_notMem,
      F.by'.1,F.bx.1,F.bx.2.2,h]

lemma Frame.collision (F : Frame V A) (hp : P.IsPrime)
    (hb : ∀ i, A.b i ∈ P) (hu : A.u 2 ∉ P) (hd : discr A.u ∈ P) : Detect V P := by
  refine ⟨_,_,_,(0,2,0),(1,2,0),(1,1,1),hd,hb 1,hb 0,?_,?_,?_,?_,?_,?_⟩
  · have hh : V.v 0 2 0 (discr A.u) = -(4*A.u 2) := by
      simp [discr,Derivation.leibniz,F.u00,basic,d_four,mul_comm]
    exact (hh.symm ▸ neg_avoids (hp.mul_notMem (four_not_mem hp) hu) :
      V.v 0 2 0 (discr A.u) ∉ P)
  · exact F.bx.2.1 ▸ hu
  · change V.v 1 1 1 (A.b 0) ∉ P
    rw [F.bxy.1]
    exact neg_avoids (hp.mul_notMem (two_not_mem hp) hu)
  · simp [Variation.atI,discr,Derivation.leibniz,F.uV 2 0 rfl,d_four]
  · simp [Variation.atI,discr,Derivation.leibniz,F.uV 1 1 rfl,d_four]
  · simp [Variation.atI,F.bxy.2.1]

lemma Frame.cubic_detect (F : Frame V A) (hp : P.IsPrime)
    (hb : ∀ i, A.b i ∈ P) (hu : A.u 2 ∉ P) (hf : f ∈ P)
    (h2 : V.v 1 3 0 (V.v 1 3 0 f) ∉ P) : Detect V P := by
  obtain ⟨g,hg,hg'⟩ : ∃ g ∈ P, V.v 1 3 0 g ∉ P := by
    by_cases h : V.v 1 3 0 f ∈ P
    · exact ⟨_,h,h2⟩
    · exact ⟨_,hf,h⟩
  refine ⟨_,_,_,(1,2,0),(1,1,1),(1,3,0),hb 1,hb 0,hg,?_,?_,hg',?_,?_,?_⟩
  · change V.v 1 2 0 (A.b 1) ∉ P
    rwa [F.bx.2.1]
  · change V.v 1 1 1 (A.b 0) ∉ P
    rw [F.bxy.1]
    exact neg_avoids (hp.mul_notMem (two_not_mem hp) hu)
  · simp [Variation.atI,F.bxy.2.1]
  · simp [Variation.atI,F.b 1 1 3 0 (by decide)]
  · simp [Variation.atI,F.b 0 1 3 0 (by decide)]

end Gromov.Curved.Surface
end
