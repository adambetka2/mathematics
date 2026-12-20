module

public import gromov.curved.uniform_scan

@[expose] public section

/-! One finite order for the formula, its denominator and every test in the certificate. It is independent of the metric. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Conormal.Ambient
open Gromov.Jets
variable {n q k : ℕ}

open Gromov.Jets.RealChart Gromov.Curved.FreeMap
variable {O : Set (R n)} {F W : R n → R q} {m : R q → Mat q} {g : R n → Mat n} {o : O}


def Recipe.cost : Recipe n q → ℕ
  | .zero => 0
  | .plus x y => max x.cost y.cost
  | .scale f x => max (depth f) x.cost
  | .divide x => x.cost
  | .datum _ l => l.length

/-- The order and avoidance proofs use only these data. Correctness of
the recipe is checked separately for the metrics to which it is applied. -/
structure Plan (n q : ℕ) where
  den : Pol n q
  Y : Program n q
  G : Finset (Piece n q)

structure Blueprint (n q : ℕ) extends Plan n q where
  cover : ∀ p : Pol n q →+* ℝ, p den = 0 → ∃ z ∈ G, z.holds (RingHom.ker p)

def Certificate.blueprint (A : Certificate n q) : Blueprint n q := ⟨⟨A.den,A.Y,A.G⟩,A.cover⟩

namespace Plan
variable (A : Plan n q)

def bound := max (depth A.den) (max (Finset.univ.sup fun r => (A.Y r).cost)
  (A.G.sup fun z => Finset.univ.sup fun i => depth (z.f i)))

lemma den_le : depth A.den ≤ A.bound := le_max_left _ _

lemma cost_le (r : Fin q) : (A.Y r).cost ≤ A.bound :=
  (Finset.le_sup (f := fun i => (A.Y i).cost) (Finset.mem_univ _)).trans
    ((le_max_left _ _).trans (le_max_right _ _))

lemma test_le (z : ↥A.G) (i : Fin (n+1)) : depth (z.val.f i) ≤ A.bound := by
  have hh : max (depth A.den) (max (Finset.univ.sup fun r => (A.Y r).cost)
      (A.G.sup fun z => Finset.univ.sup fun i => depth (z.f i))) ≤ A.bound := le_rfl
  simp only [max_le_iff,Finset.sup_le_iff] at hh
  exact hh.2.2 z.val z.property i (Finset.mem_univ _)

def valid (m : R q → Mat q) : Set (Tower n A.bound (R q)) :=
  {z | point m (Targets.gather A.bound z) A.den ≠ 0}

theorem opened (hm : Metric m) : IsOpen (A.valid m) :=
  isOpen_ne_fun (continuous_iff_continuousAt.mpr fun _ =>
    (point_smooth (z := Targets.gather A.bound) hm (fun t =>
      (gather_smooth A.bound t).contDiffAt) A.den).continuousAt) continuous_const

end Plan

end Gromov.Curved.Conormal.Ambient
end
