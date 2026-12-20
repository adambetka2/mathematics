module

public import gromov.curved.symbol_pair.transport

@[expose] public section

/-! A nonzero Poisson entry forces a nonzero functional on the twelve elements, even when the annihilator is nonradical. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.SymbolPair

open Gromov.Jets Ambient Ambient.Graded MvPolynomial Quadratic
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
variable {D : Symb n q} {e : Bool → Vec n q} {f : Quadratic.I → Symb n q}
    {ψ : Symb n q →+* K} {z : Value K}

omit [CharZero K]
abbrev traceV (f : Quadratic.I → Symb n q) (e : Bool → Vec n q) (u : Coord) :=
  f u.1 • proj (e u.2)

abbrev Has (ψ : Symb n q →+* K) (f : Quadratic.I → Symb n q) (e : Bool → Vec n q) (z : Value K) :=
  Rep ψ (traceV f e) z

abbrev Readout (ψ : Symb n q →+* K) (f : Quadratic.I → Symb n q) (e : Bool → Vec n q) (z : Value K) :=
  Witness ψ ⊥ (traceV f e) z

lemma read_sub {u v : Residual n q} {a b : K} (h : Has ψ f e z u a) (k : Has ψ f e z v b) :
    Has ψ f e z (u-v) (a-b) := by
  simpa only [map_neg,map_one,neg_one_smul,neg_one_mul,sub_eq_add_neg] using h.add (k.smul (-1))

lemma detect (hr : ∀ i, Lead (rowRel f e i)) (hx : Readout ψ f e z) (i : Cut) :
    observe z i = 0 := by
  have he := proj_zero.mpr (hr i)
  rw [rowRel,map_add,map_smul,map_smul] at he
  exact ((Rep.base (fstCol i,false)).add (Rep.base (sndCol i,true))).zero hx
    he

theorem read_exists (h : generates D e) (hD : ψ D ≠ 0) (hf : ∀ i, ψ (f i) = 0)
    (hj : ∀ g ∈ ann n q, ψ g = 0)
    (hn : ∃ i j, form (horizontal q) ψ f i j ≠ 0) :
    ∃ z, z ≠ 0 ∧ Readout ψ f e z := by
  apply witness
  intro a ha
  change ψ a = 0
  by_contra ht
  have hh (i : Quadratic.I) : D*a*f i ∈ ann n q := by
    rw [mul_assoc]
    apply clears h
    intro m
    rw [← proj_zero,map_smul,mul_smul]
    exact ha (i,m)
  obtain ⟨i,j,hij⟩ := hn
  have h0 := hj _ (involutive (hh i) (hh j))
  simp only [p_left,p_right,map_add,map_mul,hf,mul_zero,zero_add] at h0
  exact mul_ne_zero (mul_ne_zero hij (mul_ne_zero hD ht)) (mul_ne_zero hD ht) h0

lemma rep_arb (h : generates D e) (i : Quadratic.I) (w : Vec n q) :
    ∃ a : K, Has ψ f e z (D • f i • proj w) a := by
  obtain ⟨u,v,he⟩ := h w
  rw [smul_comm D,he,smul_add,smul_comm (f i) u,smul_comm (f i) v]
  exact ⟨_,(Rep.smul u (Rep.base (i,false))).add (Rep.smul v (Rep.base (i,true)))⟩

lemma rep_drop (h : generates D e) (hf : ∀ i, ψ (f i) = 0)
    (i j : Quadratic.I) (w : Vec n q) :
    Has ψ f e z (D • f i • f j • proj w) 0 := by
  obtain ⟨a,ha⟩ := rep_arb (f := f) (z := z) (ψ := ψ) h j w
  rw [smul_comm D]
  simpa only [hf,zero_mul] using ha.smul (f i)

lemma rep_lower (h : generates D e) (hf : ∀ i, ψ (f i) = 0)
    (a : Cut) (u v : Vec n q) (j : Coord) :
    Has ψ f e z (D • f j.1 • proj (lower f a u v j.2)) 0 := by
  unfold lower
  split <;> rw [map_sub,map_smul,map_smul,smul_sub,smul_sub,← sub_zero (0 : K)] <;>
    exact read_sub (rep_drop h hf _ _ _) (rep_drop h hf _ _ _)

lemma rep_twist (a : Cut) (j : Coord) :
    Has ψ f e z (f j.1 • proj (correction e f a j.2))
      (twist (form (horizontal q) ψ f) a z j) := by
  unfold correction twist form
  split
  · rw [map_add,map_smul,map_smul,smul_add,smul_comm (f j.1),smul_comm (f j.1),← map_sub]
    exact (Rep.smul _ (Rep.base (j.1,false))).add (Rep.smul _ (Rep.base (j.1,true)))
  rw [map_smul,smul_comm]
  exact Rep.smul _ (Rep.base (j.1,true))

end Gromov.Curved.Conormal.SymbolPair
end
