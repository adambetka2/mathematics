module

public import JetDimension.FreeSeed

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.JetDimension.Graded

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.HigherIsometric Module LinearMap
open scoped ContDiff
variable {n q m d k : ℕ}


lemma open_shift {V W : Type} [TopologicalSpace V] [NormedAddCommGroup W]
    {F : V → W} {x : V} (h : ∀ S ∈ 𝓝 x, F '' S ∈ 𝓝 (F x))
    (C : V → W) (hc : ContinuousAt C x)
    (he : ∀ u v z, F u = z + C x → F v = z + C u → C u = C v) :
    ∀ S ∈ 𝓝 x, (F-C) '' S ∈ 𝓝 ((F-C) x) := by
  intro S hs
  let y := F x - C x
  have ha : ContinuousAt (fun t : W × V => t.1 + C t.2) (y,x) :=
    continuousAt_fst.add (hc.comp continuousAt_snd)
  have hy : y + C x = F x := sub_add_cancel _ _
  have hn : (fun t : W × V => t.1 + C t.2) ⁻¹' (F '' S) ∈ 𝓝 (y,x) :=
    ha.preimage_mem_nhds (show F '' S ∈ 𝓝 (y+C x) by rw [hy]; exact h S hs)
  obtain ⟨U,hu,T,ht,hh⟩ := mem_nhds_prod_iff.mp hn
  have hb : (fun z => z + C x) ⁻¹' (F '' T) ∈ 𝓝 y :=
    (continuousAt_id.add continuousAt_const).preimage_mem_nhds
      (show F '' T ∈ 𝓝 (y+C x) by rw [hy]; exact h T ht)
  refine Filter.mem_of_superset (inter_mem hu hb) ?_
  rintro z ⟨hz,u,hut,huz⟩
  obtain ⟨v,hv,hvz⟩ := hh (show (z,u) ∈ U ×ˢ T from ⟨hz,hut⟩)
  change F v = z + C u at hvz
  exact ⟨v,hv,show F v - C v = z by rw [hvz,he u v z huz hvz,add_sub_cancel_right]⟩

abbrev Rows (n k m : ℕ) := Output n k (Labels n m)

def block (j : ℕ) (u : Domain n q k m) : Rows n k m := fun i =>
  if i.1.1.val = j ∧ 2*(i.1.1.val+1)+deg (coord i.2) < k then
    changeTerm (unpack u) i.1 (coord i.2) else 0

def stage (j : ℕ) (u : Domain n q k m) : Rows n k m := fun i =>
  if j ≤ i.1.1.val ∧ 2*(i.1.1.val+1)+deg (coord i.2) < k then
    corrected (unpack u) i.1 (coord i.2) else output components k m u i

lemma stage_base : stage m (n := n) (q := q) (m := m) (k := k) =
    output (components (m := m)) k m := by
  funext u i
  exact ite_eq_right (by omega)

lemma stage_step (j : ℕ) : stage j (n := n) (q := q) (m := m) (k := k) =
    stage (j+1) - block j := by
  funext u i
  simp only [Pi.sub_apply,stage,block,corrected,output,formal]
  split_ifs <;> first | rfl | exact (sub_zero _).symm | omega

lemma cont_block (j : ℕ) {y : Domain n q k m} (h : independent m (unpack y)) :
    ContinuousAt (block j) y := by
  apply continuousAt_pi.mpr
  intro i
  unfold block
  split_ifs
  · exact (change_smooth (h.mono (Nat.le_of_lt i.1.1.isLt)) _).continuousAt
  · exact continuousAt_const

lemma box_slot {c : MI n} (hc : deg c < k) : ∃ b : Box n k, coord b = c :=
  ⟨fun i => ⟨c i,lt_of_le_of_lt (entry_le c i) hc⟩,rfl⟩

lemma block_rigid (j : ℕ) (x u v : Domain n q k m) (z : Rows n k m)
    (hu : stage (j+1) u = z + block j x) (hv : stage (j+1) v = z + block j u) :
    block j u = block j v := by
  funext i
  unfold block
  split_ifs with hc
  · apply change_eq (N := k) _ _ hc.2.le
    intro t c ht hN
    obtain ⟨b,rfl⟩ := box_slot (k := k) (c := c) (by omega)
    have h₁ := congrFun hu (t,b)
    have h₂ := congrFun hv (t,b)
    simp only [stage,block,Pi.add_apply,show ¬ j+1 ≤ t.1.val by omega,
      show t.1.val ≠ j by omega,false_and,ite_false,add_zero] at h₁ h₂
    exact h₁.trans h₂.symm
  · rfl

end Wave3.JetDimension.Graded
end
