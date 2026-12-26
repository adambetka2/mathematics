module

public import MinimumWidth.Powers.Reciprocal
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Width.Powers

open PowerSeries Wave3.Width.CK

open Matrix

variable {ι J : Type} [Fintype J] [DecidableEq J] {a : ι → Curve}

def regularRing (a : ι → Curve) : Subring ((ι → Sheet) → Sheet) where
  carrier := {f | Regular a f}
  mul_mem' hf hg := Regular.mul hf hg
  add_mem' hf hg := Regular.add hf hg
  neg_mem' hf := Regular.neg hf
  one_mem' := Regular.one
  zero_mem' := Regular.zero

lemma Regular.det {M : (ι → Sheet) → Matrix J J Sheet}
    (h : ∀ i j, Regular a (fun u => M u i j)) :
    Regular a (fun u => (M u).det) := by
  let m : Matrix J J (regularRing a) := Matrix.of fun i j => ⟨fun u => M u i j, h i j⟩
  let ev (u : ι → Sheet) : regularRing a →+* Sheet :=
    (Pi.evalRingHom _ u).comp (regularRing a).subtype
  have he (u) : m.det.val u = (M u).det := by
    change ev u m.det = _
    rw [RingHom.map_det]
    rfl
  rw [← funext he]
  exact m.det.property

def linear {R : Type} [CommRing R] (M : Matrix J J R) (b : J → R) : J → R :=
  Ring.inverse M.det • M.cramer b

lemma linear_spec {R : Type} [CommRing R] (M : Matrix J J R) (h : IsUnit M.det) (b : J → R) :
    M *ᵥ linear M b = b := by
  rw [linear, mulVec_smul, mulVec_cramer, smul_smul, Ring.inverse_mul_cancel _ h, one_smul]

lemma Regular.linear {M : (ι → Sheet) → Matrix J J Sheet} {b : (ι → Sheet) → J → Sheet}
    (hm : ∀ i j, Regular a (fun u => M u i j)) (hb : ∀ i, Regular a (fun u => b u i))
    {g : Curve} (hg : Good g) (hi : ∀ u, Same a u → initial (M u).det * g = 1) (k : J) :
    Regular a (fun u => linear (M u) (b u) k) := by
  have hh : Regular a (fun u => ((M u).updateCol k (b u)).det) := by
    apply Regular.det
    intro i j
    by_cases hj : j = k
    · subst j
      simpa only [updateCol_self] using hb i
    simpa only [updateCol_ne hj] using hm i j
  simp only [Powers.linear, Pi.smul_apply, smul_eq_mul, cramer_apply]
  exact ((Regular.det hm).inverse hg hi).mul hh

lemma det_initial {M : Matrix J J Sheet} {K : Matrix J J Curve}
    (h : ∀ i j, initial (M i j) = K i j) : initial M.det = K.det := by
  rw [RingHom.map_det]
  congr 1
  exact Matrix.ext h

lemma unit_linear {M : Matrix J J Sheet} {g : Curve} (h : initial M.det * g = 1) :
    IsUnit M.det := unit_sheet.mpr (unit_of_product h)

lemma linear_initial {R S : Type} [CommRing R] [CommRing S] (r : R →+* S)
    {M : Matrix J J R} (h : IsUnit M.det) (b : J → R) (i : J) :
    r (linear M b i) = linear (M.map r) (r ∘ b) i := by
  simp only [linear, Pi.smul_apply, smul_eq_mul, cramer_apply, map_mul, constant_inverse r h,
    RingHom.map_det]
  congr 2
  ext k j
  by_cases hj : j = i
  · subst j; simp
  simp [updateCol_ne hj]

def goodRing : Subring Curve where
  carrier := {f | Good f}
  mul_mem' := by
    intro f g hf hg
    change Good (f*g)
    rw [Good, series_mul]
    exact wmem_mul Rpos.le hf hg
  add_mem' := by
    intro f g hf hg
    change Good (f+g)
    rw [Good, series_add]
    exact wmem_add Rpos.le hf hg
  neg_mem' := by
    intro f hf
    change Good (-f)
    rw [Good, series_neg]
    exact wmem_neg hf
  zero_mem' := by change Good 0; rw [Good, series_zero]; exact wmem_zero _
  one_mem' := by change Good 1; rw [Good, series_one]; exact wmem_sconst _ _

lemma Good.const (r : ℝ) : Good (C r) := by rw [Good, series_C]; exact wmem_sconst _ _
lemma Good.zero : Good 0 := goodRing.zero_mem
lemma Good.one : Good 1 := goodRing.one_mem
lemma Good.add {f g : Curve} (hf : Good f) (hg : Good g) : Good (f+g) := goodRing.add_mem hf hg
lemma Good.mul {f g : Curve} (hf : Good f) (hg : Good g) : Good (f*g) := goodRing.mul_mem hf hg
lemma Good.sub {f g : Curve} (hf : Good f) (hg : Good g) : Good (f-g) := goodRing.sub_mem hf hg
lemma Good.pow {f : Curve} (hf : Good f) (n : ℕ) : Good (f^n) := goodRing.pow_mem hf n
omit [DecidableEq J] in
lemma Good.sum {f : J → Curve} (h : ∀ i, Good (f i)) : Good (∑ i, f i) :=
  goodRing.sum_mem fun i _ => h i

end Wave3.Width.Powers
end
