module

public import gromov.curved.layer.laws

@[expose] public section

/-! A linear reading of the centered generators. Two factors containing a shifted column vanish under the reading, and a third vanishing coefficient kills all ordinary products. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Layer

open Mixed (H Block nxt prv axial)
variable {R M K : Type} [CommRing R] [AddCommGroup M] [Module R M] [Field K]

namespace Frame
variable {F : Frame R M K} {l : H} (D : F.Motion l)

abbrev J := Orbit.Place ⊕ (H × H)
abbrev Reading (K : Type) := J → K
abbrev valA (w : Reading K) (i j : H) := w (.inl (.inl i,j))
abbrev valV (w : Reading K) (j : H) := w (.inl (.inr false,j))
abbrev valU (w : Reading K) (j : H) := w (.inl (.inr true,j))
abbrev valQ (w : Reading K) (i j : H) := w (.inr (i,j))

variable (F) in
def gen : J → M
  | .inl (.inl i,j) => F.A i j
  | .inl (.inr false,j) => F.V j
  | .inl (.inr true,j) => F.U j
  | .inr (i,j) => F.Q i j

abbrev Has (F : Frame R M K) (w : Reading K) := Rep F.p F.gen w
abbrev Test (F : Frame R M K) (w : Reading K) := Witness F.p ⊥ F.gen w

variable {w : Reading K} {x y : M} {a b : K}

lemma repA (i j) : F.Has w (F.A i j) (valA w i j) := Rep.base (p := F.p) (v := F.gen) (x := w) (.inl (.inl i,j))
lemma repV (j) : F.Has w (F.V j) (valV w j) := Rep.base (p := F.p) (v := F.gen) (x := w) (.inl (.inr false,j))
lemma repU (j) : F.Has w (F.U j) (valU w j) := Rep.base (p := F.p) (v := F.gen) (x := w) (.inl (.inr true,j))
lemma repQ (i j) : F.Has w (F.Q i j) (valQ w i j) := Rep.base (p := F.p) (v := F.gen) (x := w) (.inr (i,j))

lemma neg (h : F.Has w x a) : F.Has w (-x) (-a) := by
  simpa only [neg_one_smul,map_neg,map_one,neg_one_mul] using h.smul (-1)

lemma sub (h : F.Has w x a) (k : F.Has w y b) : F.Has w (x-y) (a-b) := by
  simpa only [sub_eq_add_neg] using h.add (neg k)

lemma zero : F.Has w 0 0 := by
  simpa using (repV (F := F) (w := w) 0).smul (0 : R)

lemma double (h : F.Has w x a) : F.Has w ((2 : ℕ) • x) (2 * a) := by
  simpa only [two_nsmul,two_mul] using h.add h

lemma at_site (l j) (h : F.Has w x a) : F.Has w (pin l j x) (pin l j a) := by
  unfold pin
  split
  · exact h
  exact zero

lemma rep_dot {v : H → M} {z : H → K} (c : H → R) (h : ∀ i, F.Has w (v i) (z i)) :
    F.Has w (dot c v) (Mixed.pairing (F.p ∘ c) z) :=
  (((h 0).smul (c 0)).add ((h 1).smul (c 1))).add ((h 2).smul (c 2))

def image (p : R →+* K) (b : Block R) : Block K := fun i j => p (b i j)

lemma rep_turn {v : H → M} {z : H → K} (c : Block R) (l j) (h : ∀ i, F.Has w (v i) (z i)) :
    F.Has w (turn c l j v) (Mixed.transport (image F.p c) l j z) :=
  sub ((h _).smul _) ((h _).smul _)

lemma killed (h : F.Has w x a) {r : R} (hr : F.p r = 0) : F.Has w (r • x) 0 := by
  simpa only [hr,zero_mul] using h.smul r

lemma ff (i j : H) (z : M) : F.Has w (F.f i • F.f j • z) 0 := by
  obtain ⟨s,t,rfl⟩ := F.spans z
  have hx := (killed (repV (F := F) (w := w) j) (F.vf i)).smul s
  have hy := (killed (neg (repU (F := F) (w := w) j)) (F.vf i)).smul t
  rw [smul_add,smul_add,smul_comm (F.f j) s,smul_comm (F.f j) t,F.middle,
    smul_comm (F.f i) s,smul_comm (F.f i) t]
  simpa only [U,neg_neg,mul_zero,add_zero] using hx.add hy

lemma fg (i j : H) (z : M) : F.Has w (F.f i • F.g j • z) 0 := by
  obtain ⟨s,t,rfl⟩ := F.spans z
  have hx := (killed (repV (F := F) (w := w) i) (F.vg j)).smul s
  have hy := (killed (neg (repV (F := F) (w := w) j)) (F.vf i)).smul t
  rw [smul_add,smul_add,smul_comm (F.g j) s,smul_comm (F.g j) t,smul_comm (F.f i) s,
    smul_comm (F.f i) t,smul_comm (F.f i) (F.g j) F.x,F.middle]
  simpa only [V,neg_neg,mul_zero,add_zero] using hx.add hy

lemma agg (i j k : H) (z : M) : F.Has w (F.a i • F.g j • F.g k • z) 0 := by
  obtain ⟨s,t,rfl⟩ := F.spans z
  have hx := (killed (repQ (F := F) (w := w) j k) (F.va i)).smul s
  have hy := (killed (killed (neg (repV (F := F) (w := w) k)) (F.vg j)) (F.va i)).smul t
  simp only [smul_add,smul_comm (F.g k) s,smul_comm (F.g k) t,smul_comm (F.g j) s,
    smul_comm (F.g j) t,smul_comm (F.a i) s,smul_comm (F.a i) t]
  simpa only [Q,G,V,neg_neg,mul_zero,add_zero] using hx.add hy

end Frame

end Gromov.Curved.Conormal.Layer
end
