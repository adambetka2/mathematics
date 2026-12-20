module

public import gromov.curved.surface_double

@[expose] public section

/-! Cubic variations of the characteristic equation and of the eliminant at two dependent normal rows. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Surface

variable {R W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup W] [Module R W]

variable {D : Fin 2 → Der R} {A : Data R} {P Q : Ideal R} {V : Variation R}

lemma Frame.dcubic (F : Frame V A) (J : Jet D V) :
    let d := V.v 1 3 0
    let c := cubic D A.b
    d (c 0) = -A.u 1 ∧ d (c 1) = -(2*A.u 2) ∧ d (c 2) = 0 ∧ d (c 3) = 0 := by
  let d := V.v 1 3 0
  change d (D 0 (A.b 2)) = -A.u 1 ∧ d (D 1 (A.b 2) - 2*D 0 (A.b 1)) = -(2*A.u 2) ∧
    d (D 0 (A.b 0) - 2*D 1 (A.b 1)) = 0 ∧ d (D 1 (A.b 0)) = 0
  simp only [d,map_sub,Derivation.leibniz,smul_eq_mul,d_two]
  rw [(F.b 2).x J,(F.b 2).xy J,(F.b 1).x J,(F.b 0).x J,(F.b 1).xy J,(F.b 0).xy J,
    F.bx.1,F.bx.2.1,F.bx.2.2]
  simp

lemma Frame.remainders (F : Frame V A) (J : Jet D V) :
    let d := V.v 1 3 0
    let c := cubic D A.b
    d (r0 A.u c) = -(A.u 2^2*A.u 1) ∧ d (r1 A.u c) = -(2*A.u 2^3) := by
  obtain ⟨h0,h1,h2,h3⟩ := F.dcubic J
  have he (i) := F.u i 1 3 0 (by decide)
  simp only [r0,r1,sq,map_sub,Derivation.leibniz,smul_eq_mul,h0,h1,h2,h3,he]
  constructor <;> ring

lemma Frame.dresultant (F : Frame V A) (J : Jet D V) :
    let d := V.v 1 3 0
    d (d (resultant A.u (cubic D A.b))) = -(2 * A.u 2^5 * discr A.u) := by
  obtain ⟨h0,h1⟩ := F.remainders J
  have he (i) := F.u i 1 3 0 (by decide)
  simp only [resultant,two,sq,map_add,map_neg,Derivation.leibniz,smul_eq_mul,h0,h1,he,map_zero,
    d_two,Derivation.leibniz_pow]
  unfold discr
  ring

lemma Frame.dchar (F : Frame V A) (J : Jet D V) :
    let d := V.v 1 3 0
    d (d (char D A.u (A.b 1))) = 2 * A.u 2^3 := by
  have he (i) := F.u i 1 3 0 (by decide)
  simp only [char,sq,map_add,map_sub,Derivation.leibniz,smul_eq_mul,he,map_zero,
    (F.b 1).x J,(F.b 1).xy J,F.bx.2.1]
  ring

lemma Frame.resultant_case (F : Frame V A) (J : Jet D V) (hp : P.IsPrime)
    (hb : ∀ i, A.b i ∈ P) (hu : A.u 2 ∉ P) (hd : discr A.u ∉ P)
    (hr : resultant A.u (cubic D A.b) ∈ P) : Detect V P := by
  apply F.cubic_detect hp hb hu hr
  rw [F.dresultant J]
  exact neg_avoids (hp.mul_notMem (hp.mul_notMem (two_not_mem hp)
    (mt (hp.mem_of_pow_mem _) hu)) hd)

lemma Frame.char_case (F : Frame V A) (J : Jet D V) (hp : P.IsPrime)
    (hb : ∀ i, A.b i ∈ P) (hu : A.u 2 ∉ P)
    (hr : char D A.u (A.b 1) ∈ P) : Detect V P := by
  apply F.cubic_detect hp hb hu hr
  rw [F.dchar J]
  exact hp.mul_notMem (two_not_mem hp) (mt (hp.mem_of_pow_mem _) hu)

end Gromov.Curved.Surface
end
