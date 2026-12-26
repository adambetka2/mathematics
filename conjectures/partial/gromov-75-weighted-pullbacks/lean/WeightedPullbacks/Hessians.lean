module

public import WeightedPullbacks.Projection

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Pullbacks.Frame

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Module LinearMap
open scoped ContDiff
variable {n a d k : ℕ}

def gradient (z : Jet n (Fin d) ℝ) : Columns n d := fun r i => z r (unitMI i)

def orderTwo (t : SymSlotP n 2) : MI n :=
  unitMI (repT t 0) + unitMI (repT t 1)

lemma orderTwo_deg (t : SymSlotP n 2) : deg (orderTwo t) = 2 := by
  rw [orderTwo, deg_step]
  simp [unitMI,deg]

lemma orderTwo_inj : Function.Injective (@orderTwo n) := by
  have hh (t : SymSlotP n 2) : ⇑(slotFinsupp t) = orderTwo t := by
    conv_lhs => rw [← slot t]
    funext j
    change Multiset.count j (repT t 0 ::ₘ repT t 1 ::ₘ 0) = _
    simp only [Multiset.count_cons, Multiset.count_zero, orderTwo, Pi.add_apply, unitMI]
    split_ifs <;> omega
  intro s t h
  exact slotFinsupp_injective (DFunLike.coe_injective ((hh s).trans (h.trans (hh t).symm)))

def second (z : Jet n (Fin d) ℝ) (r : Fin d) : Form n := fun t => z r (orderTwo t)

lemma prescribe (U : Columns n d) (H : Fin d → Form n) :
    ∃ z : Jet n (Fin d) ℝ, gradient z = U ∧ second z = H := by
  let z : Jet n (Fin d) ℝ := fun r b =>
    if deg b = 2 then Function.extend orderTwo (H r) 0 b else
      Function.extend unitMI (U r) 0 b
  have hi : Function.Injective (@unitMI n) := fun _ _ he => unit_inj he
  refine ⟨z,?_,?_⟩
  · funext r i
    have hu : deg (unitMI i) = 1 := by simp [deg,unitMI]
    simp [z,gradient,hu,hi.extend_apply]
  · funext r t
    simp [z,second,orderTwo_deg,orderTwo_inj.extend_apply]

lemma supplement (P : Submodule ℝ (Form n)) (Q : Submodule ℝ (Vec d))
    (h : finrank ℝ (Form n ⧸ P) ≤ finrank ℝ Q) :
    ∃ H : Fin d → Form n, ∀ g : Form n, ∃ v : Vec d, v ∈ Q ∧
      g + (2 : ℝ) • ∑ r, v r • H r ∈ P := by
  obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.mp h
  let F := Q.subtype.comp f
  obtain ⟨R,hR⟩ := F.exists_leftInverse_of_injective
    (ker_eq_bot.mpr (Q.injective_subtype.comp hf))
  obtain ⟨S,hS⟩ := P.mkQ.exists_rightInverse_of_surjective (range_eq_top.mpr P.mkQ_surjective)
  let A := S.comp R
  let H : Fin d → Form n := fun r => (-1 / 2 : ℝ) • A (Pi.single r 1)
  refine ⟨H,fun g => ⟨F (P.mkQ g), (f (P.mkQ g)).property,?_⟩⟩
  have e (v : Vec d) : (2 : ℝ) • ∑ r, v r • H r = -A v := by
    have hh := congrArg A (pi_eq_sum_univ' v)
    simp only [map_sum,map_smul] at hh
    rw [hh]
    simp only [H,Finset.smul_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rw [smul_smul,smul_smul,← neg_one_smul ℝ (v r • _),smul_smul]
    congr 1
    ring
  rw [e, ← sub_eq_add_neg, ← Submodule.Quotient.eq]
  change P.mkQ g = (P.mkQ.comp S) ((R.comp F) (P.mkQ g))
  rw [hR,hS]
  rfl

structure Rich (c : Assignment a d) (l : Fin n) (z : Jet n (Fin d) ℝ) : Prop where
  onto : Function.Surjective (project (gradient z))
  fill : ∀ g : Form n, ∃ (p : Vec n) (w : Vec a) (v : Vec d),
    project (gradient z) v = 0 ∧
    planes c l (gradient z) (p,w) = g + (2 : ℝ) • ∑ r, v r • second z r

lemma rich (c : Assignment a d) (l : Fin n) (hc : Used c) (h : symDim n 2 ≤ a+d) :
    ∃ z : Jet n (Fin d) ℝ, Rich c l z := by
  obtain ⟨V,_,hv⟩ := weight_rank l hc a le_rfl
  have hd := enough c hc h
  obtain ⟨U,hu,hv'⟩ := perturb c l V hd
  let P := (planes c l U).range
  let Q := (project U).ker
  have hdim : finrank ℝ (Form n ⧸ P) ≤ finrank ℝ Q := by
    have h₁ := (project U).finrank_range_add_finrank_ker
    rw [range_eq_top.mpr hu,finrank_top,finrank_pi,finrank_pi,Fintype.card_fin,Fintype.card_fin] at h₁
    have h₂ := P.finrank_quotient_add_finrank
    rw [dim_form] at h₂
    change min _ _ ≤ finrank ℝ (planes c l V).range at hv
    change finrank ℝ _ ≤ finrank ℝ P at hv'
    change _ ≤ finrank ℝ (project U).ker
    omega
  obtain ⟨H,hH⟩ := supplement P Q hdim
  obtain ⟨z,hz,hz'⟩ := prescribe U H
  refine ⟨z, ⟨hz.symm ▸ hu, fun g => ?_⟩⟩
  obtain ⟨v,hv,⟨⟨p,w⟩,hw⟩⟩ := hH g
  exact ⟨p,w,v, by rw [hz]; exact hv,by rw [hz,hz']; exact hw⟩

end Wave3.Pullbacks.Frame
end
