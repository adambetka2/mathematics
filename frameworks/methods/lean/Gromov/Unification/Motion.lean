module

public import Gromov.Lifting
public import Gromov.Unification.Continuation

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Unification
open Gromov.Jets
open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets Matrix

variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]

open Rigidity Lifting Nash
variable {k : ℕ} {C : Cover n M} {S : Machine n q k} {X : M → R q}

def Slides (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (X : M → R q) :=
  ∀ (V : Set M), IsOpen V → ∀ p ∈ V, ∀ v : R q,
    ∃ (Y : Time → M → R q) (W D : Set M) (ε : Time),
      IsOpen W ∧ p ∈ W ∧ W ⊆ V ∧ IsCompact D ∧ D ⊆ V ∧ 0 < ε ∧
      Maps n univ Y ∧ Y 0 = X ∧ (∀ t, Realizes n X (Y t) univ) ∧
      (∀ t, EqOn (Y t) X Dᶜ) ∧ (∀ t ≤ ε, ∀ z ∈ W, Y t z = X z + t.val • v)

theorem translate (hl : Lifts C S) (hx : X ∈ ClassOf C S) : Slides n X := by
  intro V hV p hp v
  let A := fun _ : Unit => X
  let H := fun (a : Time × Unit) (z : M) => X z + a.1.val • v
  have ha : Sections C S (metric (n := n) X) univ A :=
    ⟨fun _ _ h _ _ => Family.const (Patching.reg_map hx.1 h),
      fun _ => ⟨fun _ _ _ _ => rfl,hx.2⟩⟩
  have hh : Maps n V H := by
    intro c x h _ a
    have hu : Family (fun _ : Time × Unit => fun _ : R n => v) a x :=
      Family.const (Reg.of_global contDiff_const)
    have hv := hu.scale (r := fun b : Time × Unit => b.1.val)
      (continuous_subtypeVal.comp continuous_fst)
    exact (Family.const (Patching.reg_map hx.1 h)).add hv
  have he (a) : Solves V (metric (n := n) X) (H a) := by
    intro c x _ _
    have hv : fderiv ℝ (localMap (H a) c) x = fderiv ℝ (localMap X c) x := by
      change fderiv ℝ (fun y => localMap X c y + a.1.val • v) x = _
      rw [fderiv_add_const]
    funext i j
    simp only [metric,partialMap,hv]
  obtain ⟨Y,W,D,ε,ho,hw,hi,hd,hs,hε,hy,h0,hy',ht,_⟩ :=
    hl Unit univ V {p} isOpen_univ hV isCompact_singleton (singleton_subset_iff.mpr hp)
      (subset_univ V) _ A H ha hh he (by intro a z _; simp [H,A])
  let Y' := fun t => Y (t,())
  have hY : Maps n univ Y' := hy.1.reparam (continuous_id.prodMk continuous_const)
  exact ⟨Y',W,D,ε,ho,hw (mem_singleton _),hi,hd,hs,hε,hY,h0 (),fun t c x h h' =>
    ⟨(hY c x h h' t).atPt,(hy.2 (t,())).1 c x h h'⟩,fun t => hy' (t,()),
    fun t ht' _ hz => ht t ht' () hz⟩

theorem above (hn : 0 < n) (hq : slots n < q) [Nonempty M] [T2Space M]
    [SecondCountableTopology M] [IsManifold 𝓘(ℝ, R n) ∞ M] :
    ∃ U : Set (M → R q), RelativeGeneric n U ∧ Infinitesimal n U ∧ LocallyOpen n U ∧
      ∀ X ∈ U, Slides n X := by
  obtain ⟨k,C,S,hg,hi,ho,hl⟩ := parametric n q hn hq M
  refine ⟨_,⟨hg.1,?_,fun X h => hg.2.2 X h.1⟩,hi,ho,fun X => translate hl⟩
  intro X hx
  obtain ⟨w,hw⟩ := hg.2.1 X hx
  exact ⟨w,fun Y h => hw Y h.1⟩

end Gromov.Unification
end
