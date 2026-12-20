module

public import gromov.curved.analytic.solver
public import gromov.rate

@[expose] public section

/-! Orders may be increased by ignoring the extra entries of the
derivative tower. This preserves the chart domain and localized density. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Conormal.Analytic
open Gromov.Jets Gromov.Jets.RealChart Gromov.Curved.FreeMap

variable {n q k : ℕ} {a : R q} {m : R q → Mat q} {O : Set (R n)} {F : R n → R q}
    {o : O} {g : R n → Mat n}

open Ambient (Stream Same stream same_jet)

variable {l : ℕ} {L : Set (R q)}

lemma value_truncate (h : k ≤ l) (v : Tower n l (R q)) :
    value n k (R q) (truncateTower h v) = value n l (R q) v := by
  simp only [value,probe,dite_eq_left (show ([] : List (Fin n)).length ≤ k from Nat.zero_le _),
    dite_eq_left (show ([] : List (Fin n)).length ≤ l from Nat.zero_le _)]
  rfl

theorem dense_truncate (h : k ≤ l) {T : Set (Tower n k (R q))}
    (ht : Atlas.DenseOnPatches T) : Atlas.DenseOnPatches (truncateTower h ⁻¹' T) := by
  intro U ho o X hx
  obtain ⟨ι,hi,Z,hz,hd⟩ := ht U ho o X hx
  exact ⟨ι,hi,Z,hz,hd⟩

def raiseOrder (h : k ≤ l) (A : Atlas.ChartSolver n k m L) :
    Atlas.ChartSolver n l m L where
  test := truncateTower h ⁻¹' A.test
  op v := (A.op (truncateTower h v)).comp (truncateTower h)
  opened := A.opened.preimage (truncateTower h).continuous
  dense := by
    obtain ⟨T,ho,hd,he⟩ := A.dense
    exact ⟨_,ho.preimage (truncateTower h).continuous,dense_truncate h hd,fun z hz e =>
      he _ hz ((value_truncate h z).symm ▸ e)⟩
  smooth v hv := ((A.smooth _ hv).comp (f := truncateTower h) v
    (truncateTower (n := n) (F := R q) h).contDiff.contDiffAt).clm_comp contDiffAt_const
  solves := fun ho hx ht hg hs => A.solves ho hx ht hg hs

end Gromov.Curved.Conormal.Analytic
