module

public import gromov.freedom.threshold

@[expose] public section

/-! Independent local translations on disjoint patches lift simultaneously in one uniform time. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Freedom

open scoped ContDiff Manifold
open Filter Topology Set Targets Jets Jets.RealChart
open Rigidity Unification Bendings Curved Compare
variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {X V : M → R q} {U : Set (M → R q)} {D : Set M} {c : Chart n M}
open Lifting Nash Matrix
variable {k : ℕ} {C : Cover n M} {S : Machine n q k} {ι : Type} [Finite ι]

theorem moves [T2Space M] (hl : Lifts C S) (hx : X ∈ ClassOf C S)
    (hD : IsOpen D) (p : ι → M) (hin : Function.Injective p) (hp : ∀ i, p i ∈ D)
    (v : ι → R q) :
    ∃ (Y : (ι → Time) → M → R q) (W : ι → Set M) (E : Set M) (ε : Time),
      (∀ i, IsOpen (W i) ∧ p i ∈ W i ∧ W i ⊆ D) ∧ IsCompact E ∧ E ⊆ D ∧ 0 < ε ∧
      Maps n univ Y ∧ Y 0 = X ∧ (∀ u, Y u ∈ ClassOf C S) ∧
      (∀ u, Realizes n X (Y u) univ) ∧ (∀ u, EqOn (Y u) X Eᶜ) ∧
      (∀ u i, ∀ z ∈ W i, Y u z = X z + (ε.val * (u i).val) • v i) := by
  classical
  obtain ⟨O,ho,hs⟩ := (Set.finite_range p).t2_separation
  let G := fun i => O (p i) ∩ D
  have hg (i) : IsOpen (G i) := (ho (p i)).2.inter hD
  have hpi (i) : p i ∈ G i := ⟨(ho _).1,hp i⟩
  let A := fun _ : ι → Time => X
  let H := fun (a : Time × (ι → Time)) (z : M) =>
    if h : ∃ i, z ∈ G i then X z + (a.1.val * (a.2 h.choose).val) • v h.choose else X z
  have eq (a : Time × (ι → Time)) (i) (z) (hz : z ∈ G i) :
      H a z = X z + (a.1.val * (a.2 i).val) • v i := by
    have h : ∃ i, z ∈ G i := ⟨i,hz⟩
    have hi : h.choose = i := by
      apply hin
      by_contra hn
      exact Set.disjoint_left.mp (hs (mem_range_self h.choose) (mem_range_self i) hn)
        h.choose_spec.1 hz.1
    simp only [H,dite_eq_left h,hi]
  have ha : Sections C S (metric (n := n) X) univ A :=
    ⟨fun _ _ h _ _ => Family.const (Patching.reg_map hx.1 h),
      fun _ => ⟨fun _ _ _ _ => rfl,hx.2⟩⟩
  have hh : Maps n (⋃ i, G i) H := by
    intro c x h hz a
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    have hu : Family (fun _ : Time × (ι → Time) => fun _ : R n => v i) a x :=
      Family.const (Reg.of_global contDiff_const)
    have hv := hu.scale (r := fun b : Time × (ι → Time) => b.1.val * (b.2 i).val)
      ((continuous_subtypeVal.comp continuous_fst).mul
        (continuous_subtypeVal.comp ((continuous_apply i).comp continuous_snd)))
    apply ((Family.const (Patching.reg_map hx.1 h)).add hv).congr
    filter_upwards [(c.val.symm.continuousAt h).eventually ((hg i).eventually_mem hi)] with y hy b
    exact (eq b i _ hy).symm
  have he (a) : Solves (⋃ i, G i) (metric (n := n) X) (H a) := by
    intro c x h hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    have hlc : localMap (H a) c =ᶠ[𝓝 x]
        fun y => localMap X c y + (a.1.val * (a.2 i).val) • v i := by
      filter_upwards [(c.val.symm.continuousAt h).eventually ((hg i).eventually_mem hi)] with y hy
      exact eq a i _ hy
    funext j l
    simp only [metric,partialMap,hlc.fderiv_eq,fderiv_add_const]
  have hinit (u) : EqOn (H (0,u)) (A u) (⋃ i, G i) := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    simp [eq _ i z hi,A]
  have hfix (t) : EqOn (H (t,0)) (A 0) (⋃ i, G i) := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    simp [eq _ i z hi,A]
  obtain ⟨Y,W,E,ε,hw,hpw,_,hc,he',hε,hy,_,hf,ht,hr⟩ :=
    hl (ι → Time) univ (⋃ i, G i) (Set.range p) isOpen_univ (isOpen_iUnion hg)
      (Set.finite_range p).isCompact (range_subset_iff.mpr fun i => mem_iUnion.mpr ⟨i,hpi i⟩)
      (subset_univ _) _ A H ha hh he hinit
  let Z := fun u => Y (ε,u)
  have hZ : Maps n univ Z := hy.1.reparam (continuous_const.prodMk continuous_id)
  refine ⟨Z,fun i => W ∩ G i,E,ε,fun i =>
    ⟨hw.inter (hg i),⟨hpw (mem_range_self i),hpi i⟩,fun _ hz => hz.2.2⟩,hc,
    he'.trans (iUnion_subset fun _ => inter_subset_right),hε,hZ,hr 0 hfix ε,
    fun u => ⟨fun c x h => (hZ c x h trivial u).atPt.contDiffWithinAt,(hy.2 (ε,u)).2⟩,
    fun u c x h h' => ⟨(hZ c x h h' u).atPt,(hy.2 (ε,u)).1 c x h h'⟩,
    fun u => hf (ε,u),fun u i z hz => ?_⟩
  exact (ht ε le_rfl u hz.1).trans (eq _ i z hz.2)

end Gromov.Freedom
end
