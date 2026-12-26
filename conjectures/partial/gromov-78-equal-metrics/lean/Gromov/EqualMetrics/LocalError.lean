module

public import Gromov.EqualMetrics.LocalMeans

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}
open Set Gromov.Targets
open scoped ContDiff
variable {T J : Type} [Fintype T] {B : Set (Set (A T))} {hT : q < Fintype.card T}


namespace Fine
namespace Weights

variable (s : Weights hT B J) {w : Shift T} {S : Finset J} {N : ℕ}
variable {d : ℕ} {X : Type} {h : X → Shift T} {τ : X → R d} {p : Options T J d}
    {f : A T → A (Fin q)} {x : X}

variable [DecidableEq T] {H : ℝ} {a : Shift T}

lemma mean_bound (hw : h x+p.1 ∈ s.window S N) (ho : Offset H a (h x+p.1))
    (hf : Matches B q f) (ht : ‖τ x‖ ≤ 1) :
    dist (s.result h τ p f x) (f (warp (travel hT (h x+p.1)))).ofLp ≤ 1/H * diameter T := by
  let c := fun i => (s.scheme S N).weight h τ (restrict S p) 1 i x
  let v := f ∘ warp ∘ (s.scheme S N).nodes
  have hc : ∑ i, c i = 1 := (s.scheme S N).weight_sum (h := h) τ (p := restrict S p) hw 1
  have hpos : ∀ i, 0 ≤ c i := s.weight_nonneg h p ht
  rw [s.result_eq hw,realizeMap,transfer c v,dist_eq_norm]
  refine view_dist (close_mean hc hpos (v := v) ?_)
  intro i hi
  have hm := s.weight_live (h := h) (p := p) (τ := τ) (N := N) (x := x) (i := i) hi
  obtain ⟨hl,he⟩ := hf (ho.usable hw.2.1) (on_face _) _ (travel hT (h x+p.1))
    hm (fun _ _ h => h)
  exact he.trans_le (box_bound (ho.cell hT) (mem_image_of_mem _ hl)
    (mem_image_of_mem _ (on_face _)))

lemma estimate (hw : 0 < depth hT (h x+p.1)) (ho : Offset H a (h x+p.1))
    (hf : Matches B q f) (ht : ‖τ x‖ ≤ 1) {o : T} {e : Fin q → T}
    (hu : Folded o e f) :
    dist (s.result h τ p f x) (fun i => factor T q * (a (e i) - a o)) ≤ radius T q / H := by
  obtain ⟨S,N,hw'⟩ := s.windows_cover hw
  exact ho.error hw hu (s.mean_bound (h := h) (p := p) (mem_of_mem_nhds hw') ho hf ht)

end Weights

end Fine

end Gromov.EqualMetrics.Folding
end
