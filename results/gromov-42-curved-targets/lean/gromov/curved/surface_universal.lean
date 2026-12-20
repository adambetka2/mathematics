module

public import gromov.curved.surface_detect

@[expose] public section

/-! A free polynomial realization of the normalized surface system and its quotient by all differentiated equations. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Surface

variable {R W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup W] [Module R W]

open Gromov.Universal Gromov.Jets

abbrev Pol := RingX 2 12
abbrev Form := Row 2 12
abbrev Ops := Plan 2 12

def coord (i : Fin 4) (j : Fin 3) : Fin 12 := ⟨3*i.val+j.val,by omega⟩

def row (i : Fin 4) : Triple Pol := fun j => MvPolynomial.X (coord i j,0)

def model : Data Pol := ⟨row 0,row 1,row 2,row 3⟩

def slot : Fin 3 → SymSlot 2 :=
  ![Sym2.mk 0 0,Sym2.mk 0 1,Sym2.mk 1 1]

lemma slot_inj : Function.Injective slot := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

lemma slot_bij : Function.Bijective slot :=
  (Fintype.bijective_iff_injective_and_card slot).mpr
    ⟨slot_inj,by rw [Fintype.card_fin,symSlot_card]; rfl⟩

def raw : Triple Form := fun i => valueRow 12 (slot i)

def adjoint (r : Fin 12) : Form :=
  if r = 0 then next 12 0 (raw 0) + next 12 1 (raw 1) + eval model.a raw
  else if r = 1 then next 12 0 (raw 1) + next 12 1 (raw 2) + eval model.t raw
  else if r = 2 then eval model.u raw
  else if r = 3 then eval model.v raw
  else 0

def relations := equations adjoint
abbrev Mod := Form ⧸ relations
def π : Form →ₗ[Pol] Mod := Submodule.mkQ relations

def δ (i : Fin 2) : Mod →+ Mod :=
  QuotientAddGroup.lift relations.toAddSubgroup (π.toAddMonoidHom.comp (next 12 i)) (by
    intro w hw
    exact (Submodule.Quotient.mk_eq_zero relations).mpr (equations_closed adjoint i w hw))

lemma delta_eq (i : Fin 2) (w : Form) : δ i (π w) = π (next 12 i w) := rfl

lemma differential_commutes (i j : Fin 2) (r : Pol) :
    total 12 i (total 12 j r) = total 12 j (total 12 i r) := by
  induction r using MvPolynomial.induction_on with
  | C a => simp [total]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p s hp =>
    rcases s with ⟨a,b⟩
    simp only [Derivation.leibniz,smul_eq_mul,total_X,map_add,hp]
    rw [add_right_comm b (unitMI j)]
    ring

lemma next_commutes (i j : Fin 2) (w : Form) :
    next 12 i (next 12 j w) = next 12 j (next 12 i w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | single t x =>
    simp only [next_single,map_add,inc,differential_commutes i j]
    rw [add_right_comm t.2 (unitMI j)]
    abel

def entries : Triple Mod := fun i => π (raw i)

def I : Ideal Pol := kill Pol entries

lemma adjoint_zero (i : Fin 12) : π (adjoint i) = 0 :=
  (Submodule.Quotient.mk_eq_zero relations).mpr (word_mem adjoint i [])

theorem system : System (rationalTotal 12) δ model entries := by
  have hh (i : Fin 12) : π (adjoint i) = 0 := adjoint_zero i
  constructor
  · intro i r w
    obtain ⟨v,rfl⟩ := Submodule.mkQ_surjective relations w
    change δ i (r • π v) = rationalTotal 12 i r • π v + r • δ i (π v)
    rw [← map_smul,delta_eq,delta_eq,next_product,map_add,map_smul,map_smul]
  · intro w
    obtain ⟨v,rfl⟩ := Submodule.mkQ_surjective relations w
    exact congrArg π (next_commutes 0 1 v)
  · exact differential_commutes 0 1
  · simpa [adjoint,eval,entries,delta_eq] using hh 0
  · simpa [adjoint,eval,entries,delta_eq] using hh 1
  · simpa [adjoint,eval,entries] using hh 2
  · simpa [adjoint,eval,entries] using hh 3

end Gromov.Curved.Surface
end
