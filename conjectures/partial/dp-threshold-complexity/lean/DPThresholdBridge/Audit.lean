import DPThresholdBridge
import DPThresholdBridge.Decision

#print axioms DPThresholdBridge.eqThreshold_lt_top_iff_not_seeing_gen
#print axioms DPThresholdBridge.polyThreshold_lt_top_iff_not_seeing_gen
#print axioms DPThresholdBridge.ltThreshold_lt_top_iff_seeing_gen
#print axioms DPThresholdBridge.dpMin_eq_chrom_of_branch2Bound
#print axioms DPThresholdBridge.eqThreshold_branch2_le
#print axioms DPThresholdBridge.ltThreshold_bound_decides_finAction
#print axioms DPThresholdBridge.firstDrop_bound_decides_finAction

open DPUndecidability DPThresholdBridge

example (B : ℕ → ℕ) (hB : Computable B)
    (h : ∀ c : Code, EventuallyLtChrom (presGraph (extendPres c.pres c.mark)) →
      ltThreshold (presGraph (extendPres c.pres c.mark)) ≤
        (B (Fintype.card (PresV (extendPres c.pres c.mark))) : ℕ∞)) :
    ComputablePred fun p : ℕ × List (List (ℕ × Bool)) =>
      ∃ N : Subgroup (PresentedGroup {x : FreeGroup (Fin (p.1 + 1)) |
          ∃ w ∈ p.2, x = FreeGroup.mk (w.map fun l => (Fin.ofNat (p.1 + 1) l.1, l.2))}),
        N.Normal ∧ N.FiniteIndex ∧ N ≠ ⊤ :=
  threshold_bound_decides_quotients hB fun c hc => h c ((ltThreshold_lt_top_iff _).mp hc)

#print axioms DPThresholdBridge.coded
#print axioms DPThresholdBridge.found_primrec
#print axioms DPThresholdBridge.visible_re
#print axioms DPThresholdBridge.quotient_iff
#print axioms DPThresholdBridge.threshold_bound_decides_quotients
#print axioms DPThresholdBridge.drop_bound_decides_quotients
#print axioms DPThresholdBridge.finiteness_decides_quotients
