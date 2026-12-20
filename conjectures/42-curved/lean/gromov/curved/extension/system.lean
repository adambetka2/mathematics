module

public import gromov.curved.background.tests

@[expose] public section

/-! The universal adjoint may acquire new relations when coefficients are
extended. Its value multipliers must be taken after extending the rows. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Extension
open Gromov.Jets Ambient MvPolynomial

variable {n q : ℕ} {S : Type} [CommRing S]

open Descent

abbrev Rows (n : ℕ) (S : Type) [CommRing S] := Universal.Slot n →₀ S

variable (ρ : Pol n q →+* S)

def readRow : Row n q →+ Rows n S := Finsupp.mapRange.addMonoidHom ρ.toAddMonoidHom

theorem read_apply (w : Row n q) (j : Universal.Slot n) : readRow ρ w j = ρ (w j) := rfl

theorem read_single (j : Universal.Slot n) (a : Pol n q) :
    readRow ρ (Finsupp.single j a) = Finsupp.single j (ρ a) :=
  Finsupp.mapRange_single (f := ρ) (hf := map_zero ρ)

theorem read_smul (a : Pol n q) (w : Row n q) :
    readRow ρ (a • w) = ρ a • readRow ρ w := by
  ext i
  simp [read_apply]

/-- Every equation uses just a finite sum of prolonged rows. -/
def systemRows : Submodule S (Rows n S) :=
  Submodule.span S (readRow ρ '' words n q row)

def ideal : Ideal S := multipliers (systemRows ρ) (readRow ρ ∘ valueRow q)

theorem read_mem (w : Row n q) (hw : w ∈ equations row) :
    readRow ρ w ∈ systemRows ρ := by
  induction hw using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span ⟨z,hz,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [read_smul]; exact Submodule.smul_mem _ _ hx

variable [Algebra ℚ S]

/-- Source derivations extending the given total differentiation. -/
structure Horizontal where
  D : Fin n → Derivation ℚ S S
  read : ∀ i f, D i (ρ f) = ρ (horizontal q i f)

variable {ρ} (L : Horizontal ρ)

def prolong (i : Fin n) : Rows n S →+ Rows n S :=
  Finsupp.mapRange.addMonoidHom (L.D i).toLinearMap.toAddMonoidHom +
    Finsupp.mapDomain.addMonoidHom (Universal.inc i)

theorem prolong_apply (i : Fin n) (w : Rows n S) :
    prolong L i w = Finsupp.mapRange (L.D i) (map_zero _) w +
      Finsupp.mapDomain (Universal.inc i) w := rfl

theorem prolong_single (i : Fin n) (j : Universal.Slot n) (a : S) :
    prolong L i (Finsupp.single j a) = Finsupp.single j (L.D i a) +
      Finsupp.single (Universal.inc i j) a := by
  rw [prolong_apply,Finsupp.mapRange_single,Finsupp.mapDomain_single]

theorem prolong_product (i : Fin n) (a : S) (w : Rows n S) :
    prolong L i (a • w) = L.D i a • w + a • prolong L i w := by
  rw [prolong_apply,prolong_apply,Finsupp.mapDomain_smul,smul_add,← add_assoc]
  congr 1
  apply Finsupp.ext
  intro j
  simp [Finsupp.mapRange_apply, Derivation.leibniz,add_comm,mul_comm]

theorem prolong_read (i : Fin n) (w : Row n q) :
    prolong L i (readRow ρ w) = readRow ρ (next q i w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single t a =>
    rw [read_single,prolong_single,next_single,map_add,read_single,read_single,L.read]
    rfl

theorem system : System L.D (prolong L) (systemRows ρ) := by
  refine ⟨prolong_product L,?_⟩
  intro i w hw
  induction hw using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨v,hv,rfl⟩ := hz
    rw [prolong_read]
    exact read_mem ρ _ (equations_closed _ _ _ (Submodule.subset_span hv))
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x hx ih =>
    rw [prolong_product]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ ih)

end Gromov.Curved.Conormal.Extension
