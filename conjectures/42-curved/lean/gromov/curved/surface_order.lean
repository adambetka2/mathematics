module

public import gromov.curved.surface_vertical

@[expose] public section

/-! Vertical order bookkeeping for normalized tangent and normal coefficients. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Surface

variable {R W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup W] [Module R W]

variable {D : Fin 2 → Der R} {A : Data R} {P Q : Ideal R} {V : Variation R}

variable {f g : R} {i : Fin 2} {m j k : ℕ}

def Order (V : Variation R) (m : ℕ) (f : R) :=
  ∀ i j k, m < j+k → V.v i j k f = 0

def basic (i : Fin 3) : Triple R := Pi.single i 1

structure Frame (V : Variation R) (A : Data R) : Prop where
  a : ∀ i, Order V 2 (A.a i)
  t : ∀ i, Order V 2 (A.t i)
  u : ∀ i, Order V 2 (A.u i)
  v : ∀ i, Order V 2 (A.v i)
  u00 : ∀ i, V.v 0 2 0 (A.u i) = basic 0 i
  u01 : ∀ i, V.v 0 1 1 (A.u i) = 2 * basic 1 i
  u11 : ∀ i, V.v 0 0 2 (A.u i) = basic 2 i
  uV : ∀ j k, j+k = 2 → ∀ i, V.v 1 j k (A.u i) = 0
  v00 : ∀ i, V.v 1 2 0 (A.v i) = basic 0 i
  v01 : ∀ i, V.v 1 1 1 (A.v i) = 2 * basic 1 i
  v11 : ∀ i, V.v 1 0 2 (A.v i) = basic 2 i
  vU : ∀ j k, j+k = 2 → ∀ i, V.v 0 j k (A.v i) = 0

lemma Order.up (hf : Order V m f) : Order V (m+1) f :=
  fun i j k h => hf i j k (by omega)

lemma Order.mul (hf : Order V m f) (hg : Order V m g) : Order V m (f*g) := by
  intro i j k h
  rw [Derivation.leibniz,hf _ _ _ h,hg _ _ _ h,smul_zero,smul_zero,add_zero]

lemma Order.sub (hf : Order V m f) (hg : Order V m g) : Order V m (f-g) := by
  intro i j k h
  rw [map_sub,hf _ _ _ h,hg _ _ _ h,sub_zero]

lemma Order.add (hf : Order V m f) (hg : Order V m g) : Order V m (f+g) := by
  intro i j k h
  rw [map_add,hf _ _ _ h,hg _ _ _ h,add_zero]

lemma Order.d (hf : Order V m f) (J : Jet D V) (l : Fin 2) : Order V (m+1) (D l f) := by
  intro i j k h
  have he : l = 0 ∨ l = 1 := by omega
  rcases he with rfl|rfl
  · cases j with
    | zero => rw [J.left0,hf _ _ _ (by omega),map_zero]
    | succ j => rw [J.left,hf _ _ _ (by omega),hf _ _ _ (by omega),map_zero,add_zero]
  · cases k with
    | zero => rw [J.right0,hf _ _ _ (by omega),map_zero]
    | succ k => rw [J.right,hf _ _ _ (by omega),hf _ _ _ (by omega),map_zero,add_zero]

lemma Order.x (hf : Order V m f) (J : Jet D V) (i : Fin 2) :
    V.v i (m+1) 0 (D 0 f) = V.v i m 0 f := by
  rw [J.left,hf _ _ _ (by omega),map_zero,zero_add]

lemma Order.y (hf : Order V m f) (J : Jet D V) (i : Fin 2) :
    V.v i 0 (m+1) (D 1 f) = V.v i 0 m f := by
  rw [J.right,hf _ _ _ (by omega),map_zero,zero_add]

lemma Order.xy (hf : Order V m f) (J : Jet D V) (i : Fin 2) :
    V.v i (m+1) 0 (D 1 f) = 0 := by
  rw [J.right0,hf _ _ _ (by omega),map_zero]

lemma Order.yx (hf : Order V m f) (J : Jet D V) (i : Fin 2) :
    V.v i 0 (m+1) (D 0 f) = 0 := by
  rw [J.left0,hf _ _ _ (by omega),map_zero]

lemma Frame.b (F : Frame V A) (i : Fin 3) : Order V 2 (A.b i) := by
  have h (a b c d : Fin 3) := ((F.u a).mul (F.v b)).sub ((F.u c).mul (F.v d))
  fin_cases i
  · exact h 1 2 2 1
  · exact h 2 0 0 2
  · exact h 0 1 1 0

lemma Frame.det (F : Frame V A) : Order V 2 A.Δ :=
  ((F.b 0).mul (F.b 2)).sub ((F.b 1).mul (F.b 1))

lemma Frame.div (F : Frame V A) (J : Jet D V) (i : Fin 2) : Order V 3 (divergence D A i) := by
  have hh (u : Triple R) (h : ∀ j, Order V 2 (u j)) : Order V 2 (eval u A.b) :=
    (((h 0).mul (F.b 0)).add ((h 1).mul (F.b 1))).add ((h 2).mul (F.b 2))
  fin_cases i
  · exact (((F.b 0).d J 0).add ((F.b 1).d J 1)).add (hh A.a F.a).up
  · exact (((F.b 1).d J 0).add ((F.b 2).d J 1)).add (hh A.t F.t).up

lemma Frame.rates (F : Frame V A) (J : Jet D V) (i : Fin 2) : Order V 3 (rate D A i) := by
  fin_cases i
  · exact ((F.b 2).up.mul (F.div J 0)).sub ((F.b 1).up.mul (F.div J 1))
  · exact ((F.b 0).up.mul (F.div J 1)).sub ((F.b 1).up.mul (F.div J 0))

end Gromov.Curved.Surface
end
