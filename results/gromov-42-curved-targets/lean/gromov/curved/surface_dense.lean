module

public import gromov.curved.surface_submersion

@[expose] public section

/-! Simultaneously avoid nonimmersions and all the exceptional sets in every enabled frame chart. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Surface.ChartRing

open Gromov.Jets Gromov.Universal Gromov.Curved.FreeMap

variable {Ω : Region} {ι κ : Type} [Fintype ι] [Fintype κ] {z : Seq}
    {K : Param} {a : ι → Key} {g : Param → (ι → ℝ) → ℝ}

open Gromov.Jets.RealChart

variable {O : Set (R 2)} {o : O} {p : Pair} {X : Fields o 4} {hO : IsOpen O} {k : ℕ}

variable {Y : ι → Fields o 4} {u : Params ι} {x : O} {v : Params ι}

open Module

def Success (hO : IsOpen O) (X : Fields o 4) (K : Param) :=
  ∀ x : O, ∃ p : Pair, ∃ hz : stream hO X x ∈ (region p).dom,
    point K hz (η p (scheme p).b) ≠ 0

lemma dense (hy : Free hO Y) (hp : 0 < finrank ℝ (Params ι)) (X : Fields o 4) (K : Param) :
    Dense {u | Success hO (X+vary Y u) K} := by
  let U := fun z i => family hO K.val X Y z (.inl i)
  have hu : ∀ u x, x ∈ O → ContDiffAt ℝ ∞ U (u,x) := fun u x hx =>
    contDiffAt_pi.mpr fun j => contDiffAt_pi.mp (family_smooth hO K.property X Y u x hx) (.inl j)
  have hr : Minor.Rich hO Y := by
    intro x f
    obtain ⟨v,hv⟩ := hy x (fun t => f t.2 t.1)
    exact ⟨v,fun a ha r => hv (r,a) (ha.trans three)⟩
  have hm : Directions O U := Minor.first_dirs hr X K.val
  let A := ⋃ i, Avoid.regular (incidence U i)
  let B := ⋃ t, Avoid.regular (evaluateTest hO X Y K t)
  have he : Dense ((Prod.fst '' A) ∪ (Prod.fst '' B))ᶜ := by
    apply dense_compl_of_dimH_lt_finrank
    rw [dimH_union,max_lt_iff]
    constructor
    · have ha : dimH (Prod.fst '' A) ≤ dimH A :=
        (differentiable_fst (𝕜 := ℝ)).differentiableOn.dimH_image_le
      apply ha.trans_lt
      unfold A
      rw [dimH_iUnion]
      refine lt_of_le_of_lt (b := ↑(finrank ℝ (Params ι) - 1)) (iSup_le (fun i => ?_))
        (Nat.cast_lt.mpr (by omega))
      refine (Avoid.regular_dim (incidence U i)).trans ?_
      simp only [finrank_prod,Coords,R,finrank_pi,Fintype.card_fin,finrank_self]
      exact Nat.cast_le.mpr (by omega)
    · have ha : dimH (Prod.fst '' B) ≤ dimH B :=
        (differentiable_fst (𝕜 := ℝ)).differentiableOn.dimH_image_le
      apply ha.trans_lt
      unfold B
      rw [dimH_iUnion]
      refine lt_of_le_of_lt (b := ↑(finrank ℝ (Params ι) - 1)) (iSup_le (fun i => ?_))
        (Nat.cast_lt.mpr (by omega))
      refine (Avoid.regular_dim (evaluateTest hO X Y K i)).trans ?_
      simp only [finrank_prod,R,finrank_pi,Fintype.card_fin]
      exact Nat.cast_le.mpr (by omega)
  apply he.mono
  intro u h x
  have hi : independent (U (u,x.val)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro b hb
    by_contra hn
    obtain ⟨i,hi⟩ : ∃ i, b i ≠ 0 := by
      by_contra! h
      exact hn (funext h)
    let c := (b i)⁻¹ • b
    have hc : c i = 1 := inv_mul_cancel₀ hi
    have hz : columns _ _ (U (u,x.val)) c = 0 := by
      rw [show c = _ from rfl,map_smul,show columns _ _ (U (u,x.val)) b = 0 from hb,smul_zero]
    exact h (.inl ⟨(u,x.val,c),mem_iUnion.mpr
      ⟨i,regular_incidence hu hm u x.val x.property c i hc hz⟩,rfl⟩)
  have hi' : independent (fun i => twoJet (stream hO (X+vary Y u) x) (some (.inl i))) := by
    simp only [U,family,retract_val] at hi
    exact hi
  obtain ⟨p,hz⟩ := complete hi'
  refine ⟨p,hz,fun hd => ?_⟩
  obtain ⟨t,ht,hh⟩ := (scheme p).bad K _ hz hd
  exact h (.inr ⟨(u,x.val),mem_iUnion.mpr ⟨⟨p,t,ht⟩,regular_test hy hz ⟨t,ht⟩ hh⟩,rfl⟩)

theorem dense_patch (K : Param) : Atlas.DenseOnPatches (valid K) := by
  intro O ho o F hF
  let I := Poly.indices 2 4 bound
  obtain ⟨B,hB⟩ := Poly.prescribe_family ho o I
  have hr : Free ho B := by
    intro x w
    obtain ⟨v,hv⟩ := hB x w
    exact ⟨v,fun t ht => hv t (Poly.included.mpr ht)⟩
  have hp : 0 < Module.finrank ℝ (Params ↥I) := by
    rw [Module.finrank_pi]
    exact Fintype.card_pos_iff.mpr ⟨⟨(0,0),Poly.included.mpr (by simp [deg])⟩⟩
  let V := fun i y r => (B i r).val (retract o y)
  have hv : ∀ i, OnPatch O (V i) :=
    fun i x => contDiffAt_pi.mpr fun r => (show RealChart.Smooth o _ from (B i r).property) x
  let X := fields ho o hF
  refine ⟨↥I,inferInstance,V,hv,?_⟩
  apply (dense hr hp X K).mono
  intro u hu y hy
  have ha := addFamily_onPatch hF hv u
  have eq : fields ho o ha = X + vary B u := by
    funext r
    apply Subtype.ext
    funext x
    change (F x.val + ∑ i, u i • V i x.val) r =
      F x.val r + (smoothRing o).val (vary B u r) x
    simp [V,vary,Fintype.linearCombination_apply,Finset.sum_apply,map_sum]
  have hs := same_jet ho o ⟨y,hy⟩ ha bound
  rw [eq] at hs
  obtain ⟨p,hz,hd⟩ := hu ⟨y,hy⟩
  refine mem_iUnion.mpr ⟨p,?_,(test_eq K hz hs).trans_ne hd⟩
  change twoJet _ ∈ active p
  unfold source
  rw [hs.block_eq (by have := three; omega)]
  exact hz

end Gromov.Curved.Surface.ChartRing
end
