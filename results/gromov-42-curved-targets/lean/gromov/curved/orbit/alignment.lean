module

public import gromov.curved.orbit.sample
public import gromov.curved.orbit.reduction

@[expose] public section

/-! Recover a center by a fixed two-by-two determinant. Its denominator is a unit at the special form. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Orbit

open Quadratic SymbolPair
open Mixed (H Data Block nxt prv axial quadLine skewOf pairing)
variable {K : Type} [Field K] {Ω : Form K} {v : Value K} {U : Data K}

open IsLocalRing
open Gromov.Curved.Conormal.Pencil (Red)
variable {V : ValuationSubring K} {D : Data (ResidueField V)}
    {r : K} {s : ResidueField V} {w : State K} {w' : State (ResidueField V)}

def den {R : Type} [CommRing R] (U : Data R) :=
  axial U.2.1 0 * U.2.2 1 - axial U.2.1 1 * U.2.2 0

def num {R : Type} [CommRing R] (U : Data R) :=
  U.1 1 * U.2.2 0 - U.1 0 * U.2.2 1

lemma alignment (he : r * den U = num U) : aligned (center U r) := by
  simp only [den,num] at he
  simp only [aligned,center,quadLine]
  linear_combination he

lemma Near.basic (h : Near V U (special (ResidueField V))) :
    Red V (den U) (-1) ∧ Red V (num U) 0 := by
  have hd := ((h.ax 0).mul (h.c 1)).sub ((h.ax 1).mul (h.c 0))
  have hn := ((h.a 1).mul (h.c 0)).sub ((h.a 0).mul (h.c 1))
  simpa [special,den,num,axial,nxt,prv] using And.intro hd hn

lemma Near.disjoint (h : Near V U (special (ResidueField V))) : den U ≠ 0 :=
  fun he => neg_ne_zero.mpr one_ne_zero (h.basic.1.zero he)

lemma Near.ratio (h : Near V U (special (ResidueField V))) (he : r * den U = num U) :
    Red V r 0 := by
  have hd := h.disjoint
  obtain ⟨d,hde,hdv⟩ := h.basic.1
  obtain ⟨b,hb⟩ := ((residue_ne_zero_iff_isUnit d).mp
    (by rw [hdv]; exact neg_ne_zero.mpr one_ne_zero)).exists_right_inv
  have hu : (b:K) * den U = 1 := by
    rw [← hde,mul_comm]
    exact congrArg Subtype.val hb
  have ht := h.basic.2.mul (show Red V (b:K) (residue V b) from ⟨b,rfl,rfl⟩)
  rwa [← he,mul_assoc,mul_comm _ (b:K),hu,mul_one,zero_mul] at ht

lemma Near.recenter (h : Near V U (special (ResidueField V))) (hr : Red V r 0) :
    Near V (center U r) (special (ResidueField V)) := by
  refine ⟨fun i => ?_,fun i j => ?_,h.c⟩
  · have hh := ((h.a i).add (hr.mul (h.ax i))).add ((hr.mul hr).mul (h.c i))
    simpa only [center,quadLine,pow_two,zero_mul,add_zero] using hh
  have hs : Red V (skewOf U.2.2 i j) (skewOf (special (ResidueField V)).2.2 i j) := by
    fin_cases i <;> fin_cases j <;> first | exact red0 _ | exact h.c 0 | exact h.c 1 | exact h.c 2 | exact red_neg (h.c 0) | exact red_neg (h.c 1) | exact red_neg (h.c 2)
  simpa only [center,zero_mul,sub_zero] using (h.b i j).sub (hr.mul hs)

lemma scale_data (t : K) :
    data U r (t • v) = t • data U r v := by
  funext i
  rcases i with ⟨k|(_|_),j⟩ <;> simp only [data,mid,top,g,m,u,Pi.smul_apply,smul_eq_mul] <;> ring

theorem Near.root [CharZero (ResidueField V)] (h : Near V U (special (ResidueField V)))
    (hv : Hidden (Mixed.pack false U) v) (hn : v ≠ 0) (he : r * den U = num U) :
    ∀ i, quadLine U r i = 0 := by
  apply root_of hv hn
  by_contra ht
  obtain ⟨z,t,j,hj,hz⟩ := normalize V (data U r v) (Function.ne_iff.mp ht)
  have hc : Hidden (Mixed.pack false U) (t • v) := by simpa only [one_smul] using hv.scale 1 t
  have hd := cycle_of hc (alignment he)
  rw [scale_data] at hd
  have hr := h.ratio he
  have hs := sample (hd.reduce (h.recenter hr) hr (w' := residue V ∘ z)
    (fun i => ⟨_,hz i,rfl⟩))
  have hh := congrFun hs j
  simp [hj] at hh

end Gromov.Curved.Conormal.Orbit
end
