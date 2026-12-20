module

public import gromov.curved.graded_rows

@[expose] public section

/-! Every square determinant of mixed normal and divergence rows annihilates the graded module, including inhomogeneous determinants. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

namespace Ambient
open Gromov.Jets
variable {n q : ℕ}

namespace Graded


lemma normal_lead (c : Weight n q) (hc : Normal c) (r : SymSlot n) :
    liftVec (Stack.matrix H Sym2.mk c r) ∈ leading n q := by
  let v := Stack.matrix H Sym2.mk c r
  let T := Fintype.linearCombination (Pol n q) (valueRow (n := n) q)
  have he : T v = ∑ k, c r k • Stack.zeroth H Sym2.mk (valueRow q) k := by
    change T (∑ k, c r k • Stack.zeroth H Sym2.mk (unitRows (Pol n q)) k) = _
    simp only [T,Stack.zeroth,map_sum,map_smul,eval_unit]
  have hw : T v ∈ equations row := by rw [he]; exact Stack.normal system _ (hc r)
  apply first_of (v := 0) 0 hw (lift_deg _) (by simp)
  rw [add_zero]
  exact lift_match _

lemma first_lead (d : Weight n q) (r : SymSlot n) :
    linear (fun i => gradientMatrix U Sym2.mk d i r) ∈ leading n q := by
  let v := Stack.matrix H Sym2.mk d r
  let T := Fintype.linearCombination (Pol n q) (valueRow (n := n) q)
  let a := fun i => gradientMatrix U Sym2.mk d i r
  have he : T v = ∑ k, d r k • Stack.zeroth H Sym2.mk (valueRow q) k := by
    change T (∑ k, d r k • Stack.zeroth H Sym2.mk (unitRows (Pol n q)) k) = _
    simp only [T,Stack.zeroth,map_sum,map_smul,eval_unit]
  have hd : directs a = ∑ k, d r k • ∑ i, ∑ j, U k j • next q i (valueRow q (Sym2.mk i j)) := by
    have ha (i : Fin n) : a i = ∑ k, d r k • flux U Sym2.mk (unitRows (Pol n q)) k i := rfl
    simp only [directs,ha,map_sum,map_smul,flux,eval_unit,Finset.smul_sum]
    rw [Finset.sum_comm]
  have hw : directs a + T v ∈ equations row := by
    rw [hd,he,add_comm,← Finset.sum_add_distrib]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [← smul_add]
    exact Submodule.smul_mem _ _ (system.row k)
  exact first_of 1 hw (linear_deg _) (fun s a ha => lift_deg v s a (by omega))
    (add_match (linear_match a) (lift_match v))

theorem minor_mem (c d : Weight n q) (hc : Normal c) : minor U H Sym2.mk c d ∈ ann n q := by
  let M := symbolMatrix U H Sym2.mk c d
  have hh : Clears (leading n q) (rows M (basic q)) 1 := by
    intro r
    rw [one_smul]
    have he : rows M (basic q) r = liftVec (Stack.matrix H Sym2.mk c r) +
        linear (fun i => gradientMatrix U Sym2.mk d i r) := basis_sum (M r)
    rw [he]
    exact (leading n q).add_mem (normal_lead c hc r) (first_lead d r)
  have hz := clear_adjugate M (basic q) _ _ hh
  rw [mul_one] at hz
  exact ann_of hz

lemma iterates {f g : Symb n q} (hf : f ∈ ann n q) (hg : g ∈ ann n q) (j : ℕ) :
    (poisson (horizontal q) f)^[j] g ∈ ann n q := by
  induction j with
  | zero => exact hg
  | succ j ih => rw [Function.iterate_succ_apply']; exact involutive hf ih

end Graded

end Ambient

end Gromov.Curved.Conormal
end
