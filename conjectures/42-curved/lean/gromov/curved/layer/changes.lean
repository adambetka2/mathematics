module

public import gromov.curved.layer.read

@[expose] public section

/-! The variation of the center contributes with opposite signs in the first two blocks. Quadratic products measure the fourth derivatives. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Layer

open Mixed (H Block nxt prv axial)
variable {R M K : Type} [CommRing R] [AddCommGroup M] [Module R M] [Field K]

namespace Frame
variable {F : Frame R M K} {l : H} (D : F.Motion l)

variable {w : Reading K}
namespace Motion

def drift (w : Reading K) (j : H) :=
  F.p (D.dr (nxt l)) * valQ w (prv l) j - F.p (D.dr (prv l)) * valQ w (nxt l) j

def slope (F : Frame R M K) := F.p ∘ F.d
def side (F : Frame R M K) := F.p ∘ F.c

def rateA (w : Reading K) (i j : H) :=
  Mixed.transport (image F.p F.b) l j (valA w i) +
  Mixed.change (image F.p F.t) l i (fun k => valQ w k j) + slope F i * D.drift w j

def rateV (w : Reading K) (j : H) :=
  valA w l j + slope F l * valV w j + Mixed.transport (image F.p F.b) l j (valV w) +
    pin l j (Mixed.pairing (side F) (valU w)) - side F l * valU w j - D.drift w j

def rateU (F : Frame R M K) (l : H) (w : Reading K) (j : H) :=
  2 * (slope F l * valU w j) - pin l j (Mixed.pairing (slope F) (valU w)) +
    Mixed.transport (image F.p F.b) l j (valU w)

def rateQ (F : Frame R M K) (l : H) (w : Reading K) (i j : H) :=
  Mixed.transport (image F.p F.b) l i (fun k => valQ w k j) +
    Mixed.transport (image F.p F.b) l j (valQ w i)

def next (w : Reading K) : Reading K
  | .inl (.inl i,j) => D.rateA w i j
  | .inl (.inr false,j) => D.rateV w j
  | .inl (.inr true,j) => rateU F l w j
  | .inr (i,j) => rateQ F l w i j

lemma rep_r (j) : F.Has w (D.r • F.G j) (D.drift w j) := by
  rw [D.ratio,add_smul,sub_smul,sub_smul,mul_smul,mul_smul,mul_smul,mul_smul]
  have h (i) := fg (F := F) (w := w) i j F.x
  have he := sub ((h (prv l)).smul (D.er (nxt l))) ((h (nxt l)).smul (D.er (prv l)))
  have ht := sub ((repQ (F := F) (w := w) (prv l) j).smul (D.dr (nxt l)))
    ((repQ (nxt l) j).smul (D.dr (prv l)))
  simpa only [Q,G,mul_zero,sub_zero,add_zero] using! ht.add he

lemma rep_da (i j) : F.Has w (D.L.rate (F.a i) • F.G j)
    (Mixed.change (image F.p F.t) l i (fun k => valQ w k j) + slope F i * D.drift w j) := by
  simp only [D.da,across,smul_eq_mul,add_smul,sub_smul,mul_smul]
  have h (k) := fg (F := F) (w := w) k j F.x
  have he := sub ((h (prv l)).smul (D.s i (nxt l))) ((h (nxt l)).smul (D.s i (prv l)))
  have ht := sub ((repQ (F := F) (w := w) (prv l) j).smul (F.t i (nxt l)))
    ((repQ (nxt l) j).smul (F.t i (prv l)))
  simpa only [Q,G,mul_zero,sub_zero,add_zero] using!
    (ht.add he).add ((D.rep_r j).smul (F.d i))

lemma rep_actionV (j) : F.Has w (D.L.map (F.V j)) (D.rateV w j) := by
  have hh : F.Has w (F.g j • D.hi) 0 := by
    rw [hi,smul_sub,smul_comm (F.g j),smul_comm (F.g j)]
    simpa only [sub_zero] using sub (fg (F := F) (w := w) (nxt l) j D.k) (fg (prv l) j D.h)
  rw [D.V_law]
  have h1 := (repA (F := F) (w := w) l j).add ((repV j).smul (F.d l))
  have h2 := (h1.add (rep_turn F.b l j repV)).add (at_site l j (rep_dot F.c repU))
  simpa only [add_zero] using! (sub (sub h2 ((repU j).smul (F.c l))) (D.rep_r j)).add hh

lemma rep_actionU (j) : F.Has w (D.L.map (F.U j)) (rateU F l w j) := by
  have hh : F.Has w (F.f j • D.hi) 0 := by
    rw [hi,smul_sub]
    simpa only [sub_zero] using sub (ff (F := F) (w := w) j (nxt l) D.k) (ff j (prv l) D.h)
  have hr : F.p D.r = 0 := by simp [D.ratio,F.vf,F.vg]
  have hz : F.Has w (pin l j (dot F.a F.V)) 0 := by
    simpa [pin,Mixed.pairing,F.va] using at_site l j (rep_dot (F := F) (w := w) F.a repV)
  rw [D.U_law]
  have h1 := sub (double (killed (repV (F := F) (w := w) j) (F.va l))) hz
  have h2 := sub (h1.add (double ((repU j).smul (F.d l)))) (at_site l j (rep_dot F.d repU))
  simpa only [add_zero,mul_zero,sub_zero,zero_add] using!
    (sub (h2.add (rep_turn F.b l j repU)) (double (killed (repV j) hr))).add hh

end Motion

end Frame

end Gromov.Curved.Conormal.Layer
end
