module

public import gromov.curved.layer.changes

@[expose] public section

/-! The mixed and quadratic blocks are stable together. Terms with three ordinary factors and all lower-layer choices disappear. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Layer

open Mixed (H Block nxt prv axial)
variable {R M K : Type} [CommRing R] [AddCommGroup M] [Module R M] [Field K]

namespace Frame
variable {F : Frame R M K} {l : H} (D : F.Motion l)

variable {w : Reading K}
namespace Motion

lemma ggg (i j k : H) (z : M) : F.Has w (F.g i • F.g j • F.g k • z) 0 := by
  obtain ⟨s,t,rfl⟩ := F.spans z
  have hx := (killed (repQ (F := F) (w := w) j k) (F.vg i)).smul s
  have hy := (killed (killed (neg (repV (F := F) (w := w) k)) (F.vg j)) (F.vg i)).smul t
  simp only [smul_add,smul_comm (F.g k) s,smul_comm (F.g k) t,smul_comm (F.g j) s,
    smul_comm (F.g j) t,smul_comm (F.g i) s,smul_comm (F.g i) t]
  simpa only [Q,G,V,neg_neg,mul_zero,add_zero] using hx.add hy

lemma rep_actionG {c : R} {z : H → K} (hc : F.p c = 0)
    (ht : ∀ i j x, F.Has w (c • F.g i • F.g j • x) 0)
    (hv : ∀ k, F.Has w (c • F.G k) (z k)) (j : H) :
    F.Has w (c • D.L.map (F.G j)) (Mixed.transport (image F.p F.b) l j z) := by
  have hh : F.Has w (c • F.g j • D.lo) 0 := by
    rw [lo,smul_sub,smul_sub]
    simpa only [sub_zero] using sub (ht j (prv l) D.h) (ht j (nxt l) D.k)
  have he := rep_turn F.b l j hv
  have hu := killed (at_site l j (rep_dot (F := F) (w := w) F.c repV)) hc
  have hr := killed (double ((repV (F := F) (w := w) j).smul (F.c l))) hc
  have hq : c • turn F.b l j F.G = turn F.b l j (fun k => c • F.G k) := by
    rw [turn,smul_sub,smul_comm c,smul_comm c]; rfl
  rw [D.G_law,smul_sub,smul_sub,smul_add,hq]
  simpa only [add_zero,sub_zero] using sub (sub (he.add hu) hr) hh

lemma rep_actionA (i j) : F.Has w (D.L.map (F.A i j)) (D.rateA w i j) := by
  rw [A,D.L.prod,add_comm]
  have hh := D.rep_actionG (w := w) (F.va i) (agg i) (z := valA w i) (repA i) j
  simpa only [rateA,add_assoc] using hh.add (D.rep_da i j)

lemma rep_dg (i j) : F.Has w (D.L.rate (F.g i) • F.G j)
    (Mixed.transport (image F.p F.b) l i (fun k => valQ w k j)) := by
  have hu : F.Has w (dot F.c F.f • F.G j) 0 := by
    have hh (k) := (fg (F := F) (w := w) k j F.x).smul (F.c k)
    simp only [dot,smul_eq_mul,add_smul,mul_smul]
    simpa only [G,mul_zero,add_zero] using ((hh 0).add (hh 1)).add (hh 2)
  have ht := at_site l i hu
  have hv : F.Has w ((F.c l * F.f i) • F.G j) 0 := by
    rw [mul_smul]; simpa only [G,mul_zero] using (fg (F := F) (w := w) i j F.x).smul (F.c l)
  have hh := rep_turn F.b l i (v := fun k => F.Q k j) (z := fun k => valQ w k j)
    (w := w) (fun k => repQ k j)
  have hd : pin l i (dot F.c F.f) • F.G j = pin l i (dot F.c F.f • F.G j) := by
    simp [pin,ite_smul]
  rw [D.dg,sub_smul,add_smul,hd]
  have hz : pin l i (0 : K) = 0 := by simp [pin]
  rw [hz] at ht
  simp only [turn,smul_eq_mul,sub_smul,mul_smul]
  simpa only [add_zero,sub_zero,turn,Q,mul_smul] using sub (hh.add ht) hv

lemma rep_actionQ (i j) : F.Has w (D.L.map (F.Q i j)) (rateQ F l w i j) := by
  rw [Q,D.L.prod]
  exact (D.rep_dg i j).add (D.rep_actionG (F.vg i) (ggg i) (z := valQ w i) (repQ i) j)

lemma read_all (j : J) : F.Has w (D.L.map (F.gen j)) (D.next w j) := by
  rcases j with ⟨i|(_|_),j⟩|⟨i,j⟩
  · exact D.rep_actionA i j
  · exact D.rep_actionV j
  · exact D.rep_actionU j
  exact D.rep_actionQ i j

theorem propagate (h : F.Test w) : F.Test (D.next w) := by
  intro c hc
  have ha (j) : F.Has w (D.L.map (c j • F.gen j)) (F.p (c j) * D.next w j) := by
    rw [D.L.prod]
    simpa only [zero_add] using (killed (Rep.base (p := F.p) (v := F.gen) (x := w) j)
      (D.fixed (c j))).add ((D.read_all j).smul (c j))
  have hz : ∑ j, D.L.map (c j • F.gen j) = 0 := by
    change ∑ j, c j • F.gen j = 0 at hc
    rw [← map_sum,hc,map_zero]
  exact (Rep.sum ha).zero h hz

end Motion

end Frame

end Gromov.Curved.Conormal.Layer
end
