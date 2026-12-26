module

public import WeightedPullbacks.JetInterior
public import WeightedPullbacks.Sufficiency
public import Gromov.Symbol
public import HigherOrderPDE.Waring.Openness

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Pullbacks.Frame

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Module LinearMap
open scoped ContDiff
variable {n a d k : ℕ}

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Form (n : ℕ) := SymSlotP n 2 → ℝ

lemma dim_form (n : ℕ) : finrank ℝ (Form n) = symDim n 2 := by
  rw [finrank_pi]
  simp only [SymSlotP, symDim, Sym.card_sym_eq_choose, Fintype.card_fin]

lemma slot (t : SymSlotP n 2) : slotOf (repT t 0) (repT t 1) = t := by
  exact (congrArg symOfTuple (show (![repT t 0, repT t 1] : Fin 2 → Fin n) = repT t
    by funext l; fin_cases l <;> rfl)).trans (symOfTuple_repT t)

lemma indices (i j : Fin n) :
    let t := slotOf i j
    (repT t 0 = i ∧ repT t 1 = j) ∨ (repT t 0 = j ∧ repT t 1 = i) := by
  intro t
  obtain ⟨σ, hσ⟩ := exists_perm_of_symOfTuple_eq
    (I := repT t) (J := ![i, j]) (symOfTuple_repT t)
  have he : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h := congrFun hσ 0
  have g := congrFun hσ 1
  simp only [Function.comp_apply] at h g
  have two (x : Fin 2) : x = 0 ∨ x = 1 := by omega
  rcases two (σ 0) with h0|h0 <;>
    rcases two (σ 1) with h1|h1 <;> simp [h0,h1] at he h g <;> aesop

def square (u : Vec n) : Form n := fun t => u (repT t 0) * u (repT t 1)

lemma square_outside (V : Submodule ℝ (Form n)) (h : finrank ℝ V < symDim n 2) :
    ∃ u : Vec n, square u ∉ V := by
  by_contra! hmem
  have hv : V = ⊤ := by
    refine eq_top_iff.mpr fun w _ => ?_
    have he : w = ∑ t : SymSlotP n 2, invBasis w t • square (coeffLinear t) := by
      funext s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, square]
      rw [invBasis_reconstruct, slot]
    rw [he]
    exact V.sum_mem fun t _ => V.smul_mem _ (hmem _)
  rw [hv, finrank_top, dim_form] at h
  exact lt_irrefl _ h

def leading (l : Fin n) : Vec n →ₗ[ℝ] Form n where
  toFun p t := (if repT t 0 = l then p (repT t 1) else 0) +
    if repT t 1 = l then p (repT t 0) else 0
  map_add' x y := by
    funext t
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c x := by
    funext t
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring

lemma leading_inj (l : Fin n) : Function.Injective (leading l) := by
  intro v w h
  funext i
  have he := congrFun h (slotOf i l)
  simp only [leading, LinearMap.coe_mk, AddHom.coe_mk] at he
  rcases indices i l with ⟨h0,h1⟩ | ⟨h0,h1⟩ <;>
    rw [h0,h1] at he <;> by_cases hi : i = l <;> simp [hi] at he ⊢ <;> linarith

def coeff (w : Vec a) (o : Option (Fin a)) : ℝ := o.elim 0 w

def planes (c : Assignment a d) (l : Fin n) (U : Fin d → Vec n) :
    Vec n × Vec a →ₗ[ℝ] Form n where
  toFun x := leading l x.1 + ∑ r, coeff x.2 (c r) • square (U r)
  map_add' x y := by
    have hc (r : Fin d) : coeff (x.2+y.2) (c r) = coeff x.2 (c r) + coeff y.2 (c r) := by
      cases c r <;> simp [coeff]
    simp only [Prod.fst_add, Prod.snd_add, map_add, hc, add_smul, sum_add_distrib]
    abel
  map_smul' s x := by
    have hc (r : Fin d) : coeff (s • x.2) (c r) = s * coeff x.2 (c r) := by
      cases c r <;> simp [coeff]
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, hc, mul_smul, smul_add,
      Finset.smul_sum, RingHom.id_apply]

lemma planes_apply (c : Assignment a d) (l : Fin n) (U : Fin d → Vec n)
    (x : Vec n × Vec a) :
    planes c l U x = leading l x.1 + ∑ r, coeff x.2 (c r) • square (U r) := rfl

end Wave3.Pullbacks.Frame
end
