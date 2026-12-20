module

public import gromov.curved.layer.motion

@[expose] public section

/-! Lift each cyclic minor through two symbol levels. The second layer includes both unknown corrections. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Layer


open Gromov.Jets Ambient Ambient.Graded MvPolynomial Quadratic SymbolPair
open Mixed (H nxt prv axial)
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
    {D : Symb n q} {e : Bool → Vec n q} {f g : H → Symb n q}


def det (f g : H → Symb n q) (l : H) := f (nxt l)*g (prv l) - f (prv l)*g (nxt l)

def extra (f g : H → Symb n q) (e : Bool → Vec n q) (l : H) (u v : Vec n q) : Bool → Vec n q
  | false => -((blocks (poisson (horizontal q)) f g).2.2 l • e true) +
    (g (prv l) • u - g (nxt l) • v)
  | true => (blocks (poisson (horizontal q)) f g).1 l • e false -
    axial (blocks (poisson (horizontal q)) f g).2.1 l • e true +
    (f (nxt l) • v - f (prv l) • u)

theorem cyclic (l : H) (he : still e) (hr : ∀ i, Lead (f i • e false + g i • e true)) :
    ∃ (s : Symb n q) (u v : Vec n q), ∀ m : Bool,
      Graded.Pair (det f g l • e m) (s • e m + extra f g e l u v m) := by
  obtain ⟨u,hu⟩ := hr (nxt l)
  obtain ⟨v,hv⟩ := hr (prv l)
  refine ⟨mixed (g (prv l)) (f (nxt l)) - mixed (g (nxt l)) (f (prv l)),u,v,fun m => ?_⟩
  cases m
  · have hh := (hu.apply (g (prv l))).sub (hv.apply (g (nxt l)))
    rw [SymbolPair.expand he,SymbolPair.expand he] at hh
    convert hh using 1 <;> funext i <;>
      simp only [det,extra,blocks,SymbolPair.comm,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,
        Pi.smul_apply,smul_eq_mul] <;> ring
  have hh := (hv.apply (f (nxt l))).sub (hu.apply (f (prv l)))
  rw [SymbolPair.expand he,SymbolPair.expand he] at hh
  convert hh using 1 <;> funext i <;>
    simp only [det,extra,blocks,axial,SymbolPair.comm,Pi.sub_apply,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul] <;> ring

def ham (z : Symb n q) : Rate (Symb n q) where
  toAddMonoidHom := (Mixed.hamiltonian (horizontal q) z).toLinearMap.toAddMonoidHom
  prod := by
    intro x y
    exact (Mixed.hamiltonian (horizontal q) z).leibniz x y

lemma ham_eq (z t : Symb n q) : ham z t = poisson (horizontal q) z t :=
  Mixed.hamiltonian_apply _ _

theorem on_relation (h : generates D e) (hf : still e)
    {z s : Symb n q} {T : Bool → Vec n q} (ht : ∀ l, Graded.Pair (z • e l) (s • e l + T l))
    (a b : Symb n q) (hab : a • proj (e false) + b • proj (e true) = 0) :
    D • (onTerm (ham z) (proj (e false)) (-proj (T false)) a +
      onTerm (ham z) (proj (e true)) (-proj (T true)) b) = 0 := by
  let α (i : Bool) := if i then b else a
  have he : (∑ i, α i • proj (e i)) = 0 := by rw [Fintype.sum_bool,add_comm]; exact hab
  have hh := SymbolPair.transport α id h hf ht he
  rw [Fintype.sum_bool,add_comm,← smul_add] at hh
  simpa only [onTerm,ham_eq,smul_neg,← sub_eq_add_neg,α,id_eq,ite_true,Bool.false_eq_true,
    ite_false] using hh

end Gromov.Curved.Conormal.Layer
end
