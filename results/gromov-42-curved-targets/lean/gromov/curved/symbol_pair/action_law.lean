module

public import gromov.curved.symbol_pair.readout
public import gromov.curved.symbol_pair.tree

@[expose] public section

/-! Transport of a linear functional through the Hamiltonian of a minor. The lower rows make zero contribution at the point. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.SymbolPair

open Gromov.Jets Ambient Ambient.Graded MvPolynomial Quadratic
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
variable {D : Symb n q} {e : Bool → Vec n q} {f : Quadratic.I → Symb n q}
    {ψ : Symb n q →+* K} {z : Value K}

omit [CharZero K]

lemma rep_term (i : Quadratic.Pair) (j : Coord) :
    Has ψ f e z (poisson (horizontal q) (Quadratic.product f i) (f j.1) • proj (e j.2))
      (term (form (horizontal q) ψ f) i z j) := by
  rw [Quadratic.product,p_left,add_smul,mul_smul,mul_smul]
  exact (Rep.smul _ (Rep.base (i.2,j.2))).add (Rep.smul _ (Rep.base (i.1,j.2)))

lemma rep_move (hf : ∀ i, ψ (f i) = 0) (a : Cut) (j : Coord) (x : Symb n q) :
    Has ψ f e z (poisson (horizontal q) (Quadratic.minor f a) (x * f j.1) • proj (e j.2))
      (ψ x * (term (form (horizontal q) ψ f) (left a) z j -
        term (form (horizontal q) ψ f) (right a) z j)) := by
  rw [p_right,add_smul,mul_smul,mul_comm _ x,mul_smul]
  have hz : Has ψ f e z (poisson (horizontal q) (Quadratic.minor f a) x • f j.1 •
      proj (e j.2)) 0 := by
    have hh := (Rep.base (p := ψ) (x := z) (v := traceV f e) j).smul
      (poisson (horizontal q) (Quadratic.minor f a) x)
    rwa [p_fixed hf,zero_mul] at hh
  rw [← zero_add (ψ x * _)]
  apply hz.add
  rw [Quadratic.minor,p_sub,sub_smul]
  exact (read_sub (rep_term _ _) (rep_term _ _)).smul x

lemma rep_action (h : generates D e) (hf : ∀ i, ψ (f i) = 0)
    (a : Cut) (j : Coord) (u v : Vec n q) (x : Symb n q) :
    Has ψ f e z (D • (poisson (horizontal q) (Quadratic.minor f a) (x * f j.1) • proj (e j.2) -
      (x * f j.1) • proj (correction e f a j.2 + lower f a u v j.2)))
      (ψ D * (ψ x * action (form (horizontal q) ψ f) a z j)) := by
  rw [map_add,smul_add,mul_smul,mul_smul,smul_sub,smul_add,smul_comm D x
    (f j.1 • proj (lower f a u v j.2))]
  have hh := ((rep_move (z := z) (e := e) hf a j x).smul D)
  have hc := ((rep_twist (f := f) (z := z) (ψ := ψ) (e := e) a j).smul x).smul D
  have hd := (rep_lower (z := z) h hf a u v j).smul x
  simpa only [action,mul_zero,add_zero,mul_sub] using read_sub hh (hc.add hd)

theorem propagate (h : generates D e) (hD : ψ D ≠ 0) (hs : still e)
    (hr : ∀ j, Lead (rowRel f e j)) (hf : ∀ i, ψ (f i) = 0) (hx : Readout ψ f e z)
    (a : Cut) : Readout ψ f e (action (form (horizontal q) ψ f) a z) := by
  intro c hc
  obtain ⟨u,v,ht⟩ := layers_of a hs hr
  have hz : ∑ j : Coord, (c j * f j.1) • proj (e j.2) = 0 := by
    simp only [mul_smul]; exact hc
  have hh := transport (fun j : Coord => c j * f j.1) Prod.snd
    (T := fun l => correction e f a l + lower f a u v l) h hs ht hz
  have hy := (Rep.sum (fun j => rep_action (z := z) h hf a j u v (c j))).zero hx hh
  rw [← Finset.mul_sum] at hy
  exact (mul_eq_zero.mp hy).resolve_left hD

theorem obstruction (h : generates D e) (hD : ψ D ≠ 0) (hs : still e)
    (hr : ∀ j, Lead (rowRel f e j)) (hf : ∀ i, ψ (f i) = 0)
    (hj : ∀ g ∈ ann n q, ψ g = 0) (hn : ∃ i j, form (horizontal q) ψ f i j ≠ 0) :
    ∃ z, z ≠ 0 ∧ unseen (form (horizontal q) ψ f) z := by
  obtain ⟨z,hz,hx⟩ := read_exists h hD hf hj hn
  have H := fun {y : Value K} (hy : Readout ψ f e y) => propagate h hD hs hr hf hy
  exact ⟨z,hz,detect hr hx,fun a => detect hr (H hx a),fun a b => detect hr (H (H hx b) a),
    fun a b c => detect hr (H (H (H hx c) b) a)⟩

end Gromov.Curved.Conormal.SymbolPair
end
