module

public import Gromov.EqualMetrics.LocalOutputs
public import Gromov.EqualMetrics.BoundedImmersion

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}
open Set Gromov.Targets
open scoped Manifold ContDiff
variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M]
variable {T : Type} [Fintype T]


namespace Fine

variable {d : ℕ} {J : Type} {B : Set (Set (A T))} {hT : q < Fintype.card T}

omit [T2Space M] in
lemma Weights.select [Countable J] (s : Weights hT B J) {h : M → Shift T}
    (hh : ContMDiff 𝓘(ℝ,R n) 𝓘(ℝ,Shift T) ∞ h) (τ : M → R d) (C : Cover n M) :
    ∃ p : Options T J d, ‖p.1‖ < 1 ∧ GoodShift n h p.1 ∧
      (2*n ≤ q → ∀ i, s.Regular (h ∘ (C.chart i).val.symm) (localMap τ (C.chart i)) p) := by
  refine generic_choice ((good_shifts continuous_fst isOpenMap_fst hh).and ?_)
  by_cases hn : 2*n ≤ q
  · exact (eventually_countable_forall.mpr fun i => s.regular_generic hn
      (h ∘ (C.chart i).val.symm) (localMap τ (C.chart i))).mono fun _ he _ => he
  · exact Eventually.of_forall fun _ h => (hn h).elim

lemma simultaneous [Nonempty M] (hn : 0 < n) (hk : 0 < k) (hq : n ≤ q)
    {F : Fin k → M → R q} {ε : M → ℝ} (D : Data n k q M F ε) :
    ∃ G : Fin k → M → R q, (∀ a, SmoothMap n (G a)) ∧ (2*n ≤ q → ∀ a, Immersion n (G a)) ∧
      (∀ a b, EqualMetric (n := n) (G a) (G b)) ∧ ∀ a x, ‖G a x - F a x‖ < ε x := by
  have hT := room (q := q) hk
  choose f hf using fun a : Fin k => folded_exists hT none (pick a)
  obtain ⟨B,hB,hc,hfit⟩ := sparse_pieces (f := f) fun a C hC => (hf a C hC).1
  obtain ⟨J,c,⟨s⟩⟩ := smooth_samples hT hB hc
  obtain ⟨d,τ,ht,hb⟩ := bounded_background (M := M) hn
  obtain ⟨C⟩ := Cover.exists_cover n M
  obtain ⟨p,hp,hg,hr⟩ := s.select D.smooth τ C
  have hw := depth_good hg hq hT
  have ho := D.offset p.1 hp
  let G (a : Fin k) := s.result D.h τ p (f a)
  have hs (a : Fin k) : SmoothMap n (G a) := by
    intro c x hx
    have hh := local_smooth le_rfl D.smooth c hx
    have ht' := (ht.1 c).contDiffAt (c.val.open_target.mem_nhds hx)
    exact (s.result_smooth hh ht' p (hw _) (f a)).contDiffWithinAt
  refine ⟨G,hs,?_,?_,?_⟩
  · intro hn' a
    refine ⟨hs a,?_⟩
    intro c x hx
    obtain ⟨i,hi⟩ := C.covers (c.val.symm x)
    let c' := C.chart i
    have hv : x ∈ overlap c c' := ⟨hx,C.small_inside i (interior_subset hi)⟩
    have hy := (switched hv).1
    rw [deriv_change hv (hs a)]
    have hi' := s.result_rank (local_smooth le_rfl D.smooth c' hy)
      ((ht.1 c').contDiffAt (c'.val.open_target.mem_nhds hy)) (ht.2 c' _ hy)
      (hr hn' i) (hw _) (ho _) (hfit a)
    exact fun _ _ he => change_injective hv (hi' he)
  · intro a b c x hx
    funext i j
    exact s.result_gram (local_smooth le_rfl D.smooth c hx)
      ((ht.1 c).contDiffAt (c.val.open_target.mem_nhds hx)) p (hw _) (ho _)
      (hfit a) (hfit b) (basisVector i) (basisVector j)
  · intro a x
    rw [← dist_eq_norm,D.represents]
    exact (s.estimate (h := D.h) (p := p) (τ := τ) (x := x)
      (hw x) (ho x) (hfit a) (hb x) (hf a)).trans_lt (D.precision x)

end Fine

end Gromov.EqualMetrics.Folding
end
