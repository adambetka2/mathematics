module

public import gromov.curved.symbol_pair.action

@[expose] public section

/-! The two surviving generators span the symbol module after clearing one determinant. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.SymbolPair

open Gromov.Jets Ambient Ambient.Graded MvPolynomial Quadratic
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]

abbrev Residual (n q : ℕ) := (Vec n q) ⧸ (Graded.leading n q)

abbrev proj {n q : ℕ} : Vec n q →ₗ[Symb n q] Residual n q := (Graded.leading n q).mkQ

lemma proj_zero {u : Vec n q} : proj u = 0 ↔ Lead u :=
  Submodule.Quotient.mk_eq_zero _

def generates (D : Symb n q) (e : Bool → Vec n q) : Prop :=
  ∀ u : Vec n q, ∃ a b : Symb n q, D • proj u = a • proj (e false) + b • proj (e true)

def rowRel (f : Quadratic.I → Symb n q) (e : Bool → Vec n q) (j : Cut) :=
  f (fstCol j) • e false + f (sndCol j) • e true

open Matrix
variable {ν : Type} [Fintype ν] {d : ℕ}
    {p : Pol n q →+* K} {ξ : Fin n → K} {A : Adapter p ν} (B : Board A ξ d)

lemma bundle_zero (A : Adapter p ν) (k : SymSlot n) (j : Fin n ⊕ ν) : proj (A.bundle j) = 0 := by
  let s : SymSlot n → Fin n ⊕ ν := fun _ => j
  have hn := A.normal_c s
  apply proj_zero.mpr
  rw [show A.bundle j = (symbolMatrix U H Sym2.mk (A.c ∘ s) (A.d ∘ s)) k by
    rw [← A.sub]; rfl]
  exact (Graded.leading n q).add_mem (normal_lead _ hn k) (first_lead (A.d ∘ s) k)

def gen (k : Bool) : Vec n q := basic q (B.tag k)

lemma split (u : Vec n q) :
    B.Z.det • proj u = (u ⬝ᵥ B.col false) • proj (gen B false) +
      (u ⬝ᵥ B.col true) • proj (gen B true) := by
  have he : (u ᵥ* B.Z.adjugate) ᵥ* B.Z = B.Z.det • u := by
    rw [vecMul_vecMul,adjugate_mul,vecMul_smul,vecMul_one]
  rw [← map_smul,← he,vecMul_eq_sum,← B.e.sum_comp,Fintype.sum_sum_type,
    Fintype.sum_sum_type,Fintype.sum_bool]
  have hr (i : addr n d) : B.Z (B.e i) = B.pick i := funext (B.entry i)
  simp only [map_add,map_sum,map_smul,hr,Board.pick,bundle_zero A (B.tag false),smul_zero,
    Finset.sum_const_zero,zero_add]
  rw [add_comm]
  rfl

theorem span : generates B.Z.det (gen B) := fun u => ⟨_,_,split B u⟩

theorem relations (a : Cut) : Lead (rowRel B.six (gen B) a) := by
  have hh := split B (A.bundle (.inr (B.P.axis a)))
  rw [bundle_zero A (B.tag false),smul_zero] at hh
  rw [rowRel,Board.six,join_fst,join_snd,← proj_zero,map_add,map_smul,map_smul]
  exact hh.symm

end Gromov.Curved.Conormal.SymbolPair
end
