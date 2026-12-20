module

public import higher_order_pde.higher_isometric.axis.contraction

@[expose] public section

/-! Divergence and the transpose of removing a symmetric index.
The normalization is dual to polynomial coefficients of monomials. -/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPolynomial Gromov Gromov.Jets Gromov.Universal Gromov.TwoJet
open Gromov.Curved.Poly Gromov.Curved.Descent
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.Waring
open HigherOrderPDE.HigherIsometric

namespace HigherOrderPDE.HigherIsometric.Axis

variable {n q d : ℕ}

abbrev W (n q : ℕ) := RowT n q (Slot2 n)
abbrev Block (n q d : ℕ) := SymSlotP n d → W n q

def div (u : Block n q (d+1)) : Block n q d :=
  fun t => ∑ i, times t i • nextT q i (u (i ::ₛ t))

def pair (r : Fin q) (u : Block n q d) : W n q :=
  ∑ t, (X (r,miOfSlot t) : RingX n q) • u t

lemma div_add (u v : Block n q (d+1)) : div (u+v) = div u + div v := by
  ext1 t
  simp [div,smul_add,Finset.sum_add_distrib]

lemma div_sub (u v : Block n q (d+1)) : div (u-v) = div u - div v := by
  ext1 t
  simp [div,smul_sub,Finset.sum_sub_distrib]

lemma div_nsmul (c : ℕ) (u : Block n q (d+1)) : div (c • u) = c • div u := by
  ext1 t
  simp only [div,Pi.smul_apply,map_nsmul,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

lemma div_neg (u : Block n q (d+1)) : div (-u) = -div u := by
  ext1 t
  simp [div,Finset.sum_neg_distrib]

lemma pair_sub (r : Fin q) (u v : Block n q d) : pair r (u-v) = pair r u - pair r v := by
  simp [pair,smul_sub,Finset.sum_sub_distrib]

lemma pair_nsmul (r : Fin q) (c : ℕ) (u : Block n q d) : pair r (c • u) = c • pair r u := by
  simp only [pair,Pi.smul_apply,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

lemma pair_neg (r : Fin q) (u : Block n q d) : pair r (-u) = -pair r u := by
  simp [pair,Finset.sum_neg_distrib]

def first (r : Fin q) (a : MI n) (w : W n q) : W n q :=
  dropSum a (fun b i => (X (r,b) : RingX n q) • nextT q i w)

def second (r : Fin q) (a : MI n) (w : W n q) : W n q :=
  dropSum a (fun b i => first r b (nextT q i w))

theorem pair_div (r : Fin q) (u : Block n q (d+1)) :
    pair r (div u) = ∑ t, first r (miOfSlot t) (u t) := by
  unfold pair div
  simp only [Finset.smul_sum]
  refine Eq.trans ?_ (reindex (d := d)
    (fun b i t => (X (r,b) : RingX n q) • nextT q i (u t)))
  apply Finset.sum_congr rfl
  intro t _
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

def firstHom (r : Fin q) (a : MI n) : W n q →+ W n q where
  toFun := first r a
  map_zero' := by simp [first,dropSum]
  map_add' _ _ := by simp [first,dropSum,smul_add,Finset.sum_add_distrib]

theorem pair_div_div (r : Fin q) (u : Block n q (d+2)) :
    pair r (div (div u)) = ∑ t, second r (miOfSlot t) (u t) := by
  rw [pair_div]
  refine Eq.trans ?_ (reindex (d := d+1) (fun b i t => first r b (nextT q i (u t))))
  apply Finset.sum_congr rfl
  intro t _
  change firstHom r (miOfSlot t) (div u t) = _
  rw [div,map_sum]
  simp only [map_nsmul]
  rfl

def metricSlots (n q : ℕ) : Block n q 2 := fun t => valueRowT q (.inl t)

def highSlots (n q : ℕ) : Block n q 4 := fun t => valueRowT q (.inr t)

/-- Weighted variables absorb all signs and denominators in six times the adjoint. -/
def A1 (n q : ℕ) : Block n q 1 := (6 : ℕ) • div (metricSlots n q)

def A2 (n q : ℕ) : Block n q 2 := (12 : ℕ) • metricSlots n q - div (div (highSlots n q))

def A3 (n q : ℕ) : Block n q 3 := - ((6 : ℕ) • div (highSlots n q))

def A4 (n q : ℕ) : Block n q 4 := - ((12 : ℕ) • highSlots n q)

def unknown (n q : ℕ) : Col n → W n q :=
  Sum.elim (Sum.elim (A1 n q) (A2 n q)) (Sum.elim (A3 n q) (A4 n q))

theorem div4 (n q : ℕ) : div (A4 n q) = (2 : ℕ) • A3 n q := by
  rw [A4,A3,div_neg,div_nsmul,smul_neg,smul_smul]
  rfl

theorem div3 (n q : ℕ) :
    div (div (A3 n q)) = (6 : ℕ) • div (A2 n q) - (12 : ℕ) • A1 n q := by
  rw [A3,A2,A1,div_neg,div_neg,div_nsmul,div_nsmul,div_sub,div_nsmul]
  abel

end HigherOrderPDE.HigherIsometric.Axis
