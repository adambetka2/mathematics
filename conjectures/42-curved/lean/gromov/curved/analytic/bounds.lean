module

public import gromov.curved.analytic.compile

@[expose] public section

/-! Choose one finite order for the formula, its denominator and
all tests. Only derivatives of the map count towards this order. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Conormal.Analytic
open Gromov.Jets Gromov.Jets.RealChart Gromov.Curved.FreeMap

variable {n q k : ℕ} {a : R q} {m : R q → Mat q} {O : Set (R n)} {F : R n → R q}
    {o : O} {g : R n → Mat n}

open Ambient (Stream Same stream same_jet)

variable (A : Plan n a)

def Plan.bound := max (depth A.den) (max (Finset.univ.sup fun r => (A.Y r).cost)
  (A.G.sup fun z => Finset.univ.sup fun i => depth (z.f i)))

lemma Plan.den_le : depth A.den ≤ A.bound := le_max_left _ _

lemma Plan.cost_le (r : Fin q) : (A.Y r).cost ≤ A.bound :=
  (Finset.le_sup (f := fun i => (A.Y i).cost) (Finset.mem_univ _)).trans
    ((le_max_left _ _).trans (le_max_right _ _))

lemma Plan.test_le (z : ↥A.G) (i : Fin (n+1)) : depth (z.val.f i) ≤ A.bound := by
  have hh : max (depth A.den) (max (Finset.univ.sup fun r => (A.Y r).cost)
      (A.G.sup fun z => Finset.univ.sup fun i => depth (z.f i))) ≤ A.bound := le_rfl
  simp only [max_le_iff,Finset.sup_le_iff] at hh
  exact hh.2.2 z.val z.property i (Finset.mem_univ _)

def Plan.valid : Set (Tower n A.bound (R q)) :=
  {z | point a (Targets.gather A.bound z) A.den ≠ 0}

theorem Plan.opened : IsOpen (A.valid) :=
  isOpen_ne_fun (continuous_iff_continuousAt.mpr fun _ =>
    (point_smooth (z := Targets.gather A.bound) (fun t =>
      (gather_smooth A.bound t).contDiffAt) A.den).continuousAt) continuous_const

end Gromov.Curved.Conormal.Analytic
