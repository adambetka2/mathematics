module

public import Gromov.EqualMetrics.FineOutputs
public import Gromov.EqualMetrics.FineMaps
public import Gromov.EqualMetrics.MapThreshold

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}


open Gromov.Targets
open scoped Manifold ContDiff

theorem fine_threshold : FineThreshold := by
  intro n k q hn hk hq r hr hs
  constructor
  · intro h
    apply (map_threshold n k q hn hk hq r hr hs).mp
    intro M _ _ _ _ _ _ F hF K _ ε hε
    obtain ⟨G,hG,he,ha⟩ := h M F hF (fun _ => ε) continuous_const (fun _ => hε)
    exact ⟨G,hG,he,fun a x _ => ha a x⟩
  · intro hd M _ _ _ _ _ _ F hF ε hc hε
    obtain ⟨D⟩ := Fine.data_exists (n := n) hF hc hε
    obtain ⟨G,hG,_,he,ha⟩ := Fine.simultaneous hn (by omega) hd D
    exact ⟨G,fun a => (smoothMap_iff_contMDiff.mp (hG a)).of_le hs,he,ha⟩

theorem fine_immersions : FineImmersions := by
  intro n k q hn hk hq M _ _ _ _ _ _ F hF ε hc hε
  obtain ⟨D⟩ := Fine.data_exists (n := n) hF hc hε
  obtain ⟨G,_,hi,he,ha⟩ := Fine.simultaneous hn hk (by omega) D
  exact ⟨G,hi hq,he,ha⟩

end Gromov.EqualMetrics.Folding
end
