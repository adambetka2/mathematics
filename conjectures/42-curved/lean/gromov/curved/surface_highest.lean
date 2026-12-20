module

public import gromov.curved.surface_order

@[expose] public section

/-! An explicit nonzero vertical derivative of the compatibility obstruction, valid for arbitrary lower order coefficients. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Surface

variable {R W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup W] [Module R W]

variable {D : Fin 2 → Der R} {A : Data R} {P Q : Ideal R} {V : Variation R}

lemma Frame.bx (F : Frame V A) :
    V.v 1 2 0 (A.b 0) = 0 ∧ V.v 1 2 0 (A.b 1) = A.u 2 ∧ V.v 1 2 0 (A.b 2) = -A.u 1 := by
  simp [Data.b,cross,Derivation.leibniz,F.v00,F.uV 2 0 rfl,basic]

lemma Frame.by' (F : Frame V A) :
    V.v 1 0 2 (A.b 0) = A.u 1 ∧ V.v 1 0 2 (A.b 1) = -A.u 0 ∧ V.v 1 0 2 (A.b 2) = 0 := by
  simp [Data.b,cross,Derivation.leibniz,F.v11,F.uV 0 2 rfl,basic]

lemma Frame.bxy (F : Frame V A) :
    V.v 1 1 1 (A.b 0) = - (2 * A.u 2) ∧ V.v 1 1 1 (A.b 1) = 0 ∧
    V.v 1 1 1 (A.b 2) = 2 * A.u 0 := by
  simp [Data.b,cross,Derivation.leibniz,F.v01,F.uV 1 1 rfl,basic,mul_comm]

lemma Frame.ddiv (F : Frame V A) (J : Jet D V) :
    V.v 1 3 0 (divergence D A 0) = 0 ∧ V.v 1 3 0 (divergence D A 1) = A.u 2 := by
  have hh (u : Triple R) (h : ∀ j, Order V 2 (u j)) : Order V 2 (eval u A.b) :=
    (((h 0).mul (F.b 0)).add ((h 1).mul (F.b 1))).add ((h 2).mul (F.b 2))
  simp only [divergence,Matrix.cons_val_zero,Matrix.cons_val_one,map_add]
  rw [(F.b 0).x J,(F.b 1).xy J,(F.b 1).x J,(F.b 2).xy J,
    hh _ F.a 1 3 0 (by decide),hh _ F.t 1 3 0 (by decide),F.bx.1,F.bx.2.1]
  simp

lemma Frame.drate (F : Frame V A) (J : Jet D V) :
    V.v 1 3 0 (rate D A 1) = A.b 0 * A.u 2 := by
  simp only [rate,rot,Matrix.cons_val_zero,Matrix.cons_val_one,map_sub,Derivation.leibniz,smul_eq_mul]
  rw [F.b 0 1 3 0 (by decide),F.b 1 1 3 0 (by decide),(F.ddiv J).1,(F.ddiv J).2]
  ring

lemma Frame.leading (F : Frame V A) (J : Jet D V) :
    V.v 1 4 0 (obstacle D A) = A.Δ * (A.b 0 * A.u 2) := by
  simp only [obstacle,map_add,map_sub,Derivation.leibniz,smul_eq_mul]
  rw [F.det 1 4 0 (by decide),(F.rates J 1).x J,(F.rates J 0).xy J,
    F.rates J 0 1 4 0 (by decide),F.rates J 1 1 4 0 (by decide),
    F.det.d J 0 1 4 0 (by decide),F.det.d J 1 1 4 0 (by decide),F.drate J]
  ring


lemma Frame.twice (F : Frame V A) :
    V.v 1 2 0 (V.v 1 2 0 (A.Δ * (A.b 0 * A.u 2))) =
      -2 * A.b 0 * A.u 2^3 := by
  simp only [Data.Δ,disc,map_add,map_sub,Derivation.leibniz,smul_eq_mul,F.bx.1,F.bx.2.1,F.bx.2.2,
    F.uV 2 0 rfl,map_zero,map_neg]
  ring

lemma d_two (d : Der R) : d 2 = 0 := by
  rw [show (2 : R) = 1+1 by norm_num,map_add,show d 1 = 0 by simp,add_zero]
lemma d_three (d : Der R) : d 3 = 0 := by
  rw [show (3 : R) = 2+1 by norm_num,map_add,show d 1 = 0 by simp,d_two,add_zero]
lemma d_four (d : Der R) : d 4 = 0 := by
  rw [show (4 : R) = 2+2 by norm_num,map_add,d_two,add_zero]

lemma Frame.probe (F : Frame V A) :
    V.v 1 1 1 (-2 * A.b 0 * A.u 2^3) = 4 * A.u 2^4 := by
  simp [d_two,Derivation.leibniz,Derivation.leibniz_pow,F.bxy.1,F.uV 1 1 rfl]
  ring

lemma Frame.last (F : Frame V A) :
    V.v 0 0 2 (V.v 0 0 2 (V.v 0 0 2 (V.v 0 0 2 (4 * A.u 2^4)))) = 96 := by
  simp [d_two,d_three,d_four,Derivation.leibniz,Derivation.leibniz_pow,F.u11,basic]
  ring

lemma unit_not_mem (hp : P.IsPrime) (n : ℕ) (hn : n ≠ 0) : (n : R) ∉ P := by
  have h : IsUnit (n : R) := by
    have h' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
    simpa using (isUnit_iff_ne_zero.mpr h').map (algebraMap ℚ R)
  exact fun H => hp.1 (Ideal.eq_top_of_isUnit_mem _ H h)

theorem invariant_detect (hp : P.IsPrime) (F : Frame V A) (J : Jet D V)
    (hc : Core (D 0) P (obstacle D A)) : Detect V P := by
  by_contra hn
  have h := J.inherit_core hn hc 1 4 0
  rw [F.leading J] at h
  have h1 := J.inherit_core hn (J.inherit_core hn h 1 2 0) 1 2 0
  rw [F.twice] at h1
  have h2 := J.inherit_core hn h1 1 1 1
  rw [F.probe] at h2
  have h3 := J.inherit_core hn (J.inherit_core hn (J.inherit_core hn
    (J.inherit_core hn h2 0 0 2) 0 0 2) 0 0 2) 0 0 2
  rw [F.last] at h3
  exact unit_not_mem hp 96 (by decide) (by simpa using h3.base)

end Gromov.Curved.Surface
end
