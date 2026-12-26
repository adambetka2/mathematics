import WeightedPullbacks.MetricThreshold

open Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring
open Wave3.Pullbacks Wave3.Pullbacks.Frame

example (n a d : ℕ) (hn : 0 < n) (c : Assignment a d) (hc : ∀ i, ∃ r, c r = some i) :
    (∀ g : SymSlotP n 2 → MI n → ℝ,
      (Matrix.of fun i j => g (slotOf i j) 0).PosDef →
      ∃ (w : Jet n (Fin a) ℝ) (z : Jet n (Fin d) ℝ),
        (∀ i, 0 < w i 0) ∧ rows c (fun i => times (w i) (w i)) z = g) ↔
      (n+2-1).choose 2 ≤ a+d :=
  (all_orders n a d hn c hc).1

example (n a d : ℕ) (hn : 0 < n) (c : Assignment a d) (hc : ∀ i, ∃ r, c r = some i)
    (h : (n+2-1).choose 2 ≤ a+d) (g : MetricJet n) (hg : (atOrigin g).PosDef)
    (O : Set (Space n)) (hO : IsOpen O) (p x : O) (k : ℕ) :
    ∃ (w : Wave3.Pullbacks.Fields p a) (z : Wave3.Pullbacks.Fields p d), ∀ (t : SymSlotP n 2) (b : Box n k),
      lift p (fun y => metric c p (fun i s => w.val i s ^ 2) z.val y t) x (coord b) =
        g t (coord b) := by
  obtain ⟨⟨w,z⟩,he⟩ := (all_orders n a d hn c hc).2 h g hg O hO p x k
  exact ⟨w,z,fun t b => congrFun he (t,b)⟩

#print axioms Wave3.Pullbacks.Frame.jet_interior
#print axioms Wave3.Pullbacks.Frame.all_orders
#print axioms Wave3.Pullbacks.Frame.universal
#print axioms Wave3.Pullbacks.Frame.necessary
#print axioms Wave3.Pullbacks.Frame.flat_rich
#print axioms Wave3.Pullbacks.Frame.formal_limit
