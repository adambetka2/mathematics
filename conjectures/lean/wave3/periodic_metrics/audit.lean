import wave3.periodic_metrics.proof
open Wave3.PeriodicMetrics Gromov.Targets Gromov.Nash HigherOrderPDE HigherOrderPDE.HigherIsometric
open scoped ContDiff
example {n q : ℕ} (hn : 0 < n) (hq : (n+1).choose 2 + (n+3).choose 4 < q) :
    ∃ U : Set (R n → R q), Generic U ∧
    ∀ Y ∈ U, ∀ m : ℕ, ∀ r : ℝ, 0 < r → ∃ s : ℕ, ∃ ε : ℝ, 0 < ε ∧
      ∀ X : R n → R q, ContDiff ℝ ∞ X →
      (∀ x, ∀ z : Fin n → ℤ, X (x + fun i => (z i : ℝ)) = X x) → Small s (X-Y) ε →
      ∀ e : R n → Target2 n, ContDiff ℝ ∞ e →
      (∀ x, ∀ z : Fin n → ℤ, e (x + fun i => (z i : ℝ)) = e x) →
      (∀ x, ValidTarget2 (e x)) → Small s e ε →
      ∃ u : R n → R q, ContDiff ℝ ∞ u ∧
        (∀ x, ∀ z : Fin n → ℤ, u (x + fun i => (z i : ℝ)) = u x) ∧ Small m u r ∧
        metric2 (X+u) = metric2 X + (fun x => (e x).1) ∧
        extrinsic4 (X+u) = extrinsic4 X + (fun x => (e x).2) := by
  obtain ⟨_,_,U,hU,H⟩ := gromov73 (q := q) hn hq
  refine ⟨U,hU,fun Y hy m r hr => ?_⟩
  obtain ⟨s,ε,hε,h⟩ := (H Y hy).2 m r hr
  refine ⟨s,ε,hε,fun X hx px hX e he pe hv se => ?_⟩
  obtain ⟨u,⟨hu,pu⟩,su,eq⟩ := h X ⟨hx,px⟩ hX e ⟨he,pe⟩ hv se
  exact ⟨u,hu,pu,su,funext fun x => congrArg Prod.fst (congrFun eq x),
    funext fun x => congrArg Prod.snd (congrFun eq x)⟩
#print axioms Wave3.PeriodicMetrics.gromov73
