module

public import gromov.round

@[expose] public section

/-! Finite induction, passing the required neighborhood for the intermediate map backwards. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Patching

variable {n q k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
  {C : Cover n M} {ρ : Partition n M} {p : M}

open Gromov.Nash

variable {a b : ℕ} {D : Cover n M} {X Y U : M → R q} {g h : Tensors n M}
  {c d : Chart n M} {x : R n} {i j : ℕ}

variable [T2Space M] [IsManifold 𝓘(ℝ,R n) ∞ M]
    {r : Gauge} {S : Machine n q k} {m : ℕ}

lemma batch_small (H : Refinement C D) (r : Gauge) (m q : ℕ) :
    ∃ t : Gauge, ∀ {Y : M → R q} {g : Tensors n M} {U₀ : ℕ → M → R q},
      (∀ i, Change D ρ Y g i m (t i) (U₀ i)) → ∀ a : ℕ,
      Box D m (half r) (localMap (batch D a U₀)) := by
  obtain ⟨t,ht⟩ := transfer D (tests D m r) q
  refine ⟨t,?_⟩
  intro Y g U₀ hu a j p hp
  have hc := D.inside j hp
  by_cases hh : ∃ i, Active D a p i
  · obtain ⟨i,hi⟩ := hh
    have he := batch_germ H hi (fun l => (hu l).off)
    exact (ht i j p hi.2 hp _ (hu i).smooth ((hu i).small p hi.2)).congr
      (he.symm.comp_tendsto ((D.chart j).val.tendsto_symm hc))
  · have he := (batch_empty D U₀ hh).comp_tendsto ((D.chart j).val.tendsto_symm hc)
    rw [control_iff,localMap,jet_zero he,norm_zero]
    exact ((half r j).property).le

omit [T2Space M] [IsManifold 𝓘(ℝ,R n) ∞ M] in
lemma add_small (hX : SmoothMap n X) (hY : SmoothMap n Y) (hU : SmoothMap n U)
    (hy : Box D m (half r) (localMap (Y-X))) (hu : Box D m (half r) (localMap U)) :
    Box D m r (localMap (Y+U-X)) := by
  rw [add_sub_right_comm]
  intro i p hp
  have hx := (D.chart i).val.map_source (D.inside i hp)
  exact ((hy i p hp).add (hu i p hp) (reg_map (hY.sub hX) hx).atPt (reg_map hU hx).atPt).mono
    le_rfl (by change (r i).val / 2 + (r i).val / 2 ≤ _; linarith)

theorem rounds (H : Refinement C D) (hρ : Inside ρ D) (P : Prepared D S X) (b : ℕ)
    (hm : k+1 ≤ m) (r : Gauge) :
    ∃ (l : ℕ) (s : Gauge), ∀ g : Tensors n M, SmoothTensor g → Box D l s g →
      ∃ Y : M → R q, SmoothMap n Y ∧ Box D m r (localMap (Y-X)) ∧
        ∀ c : Chart n M, ∀ x ∈ c.val.target,
          metric Y c x = metric X c x + partialWeight ρ b (c.val.symm x) • g c x := by
  induction b generalizing m r with
  | zero =>
    refine ⟨m,r,fun g _ _ => ⟨X,P.smooth,?_,?_⟩⟩
    · intro i p _ l _
      rw [sub_self]
      change ‖iteratedFDeriv ℝ l (0 : R n → R q) _‖ ≤ _
      simpa using (r i).property.le
    · intro c x _
      simp [partialWeight]
  | succ a ih =>
    obtain ⟨t,ht⟩ := batch_small (ρ := ρ) H r m q
    choose ε he using fun i => one_patch hρ P hm i (t i)
    obtain ⟨l,s,hs⟩ := ih (m := max m (loss m)) (hm.trans (le_max_left _ _)) (meet (half r) ε)
    refine ⟨max l (loss m),meet s ε,?_⟩
    intro g hg hb
    obtain ⟨Y,hY,hy,hstep⟩ := hs g hg hb.left
    choose U₀ hu using fun i => he i hY hg (hy.right i) (hb.right i)
    have hU := batch_smooth H (fun i => (hu i).smooth) (fun i => (hu i).off) a
    refine ⟨Y + batch D a U₀,hY.add hU,add_small P.smooth hY hU hy.left (ht hu a),?_⟩
    intro c x hx
    rw [batch_delta H hρ hu a hx,hstep c x hx,partialWeight,partialWeight,
      Finset.sum_range_succ,add_smul,add_assoc]

theorem nonlinear (H : Refinement C D) (hρ : Inside ρ D) (P : Prepared D S X)
    (v w : Window n M) :
    ∃ u : Window n M, ∀ h : Tensors n M, SmoothTensor h → Close u (metric X) h →
      ∃ Y : M → R q, SmoothMap n Y ∧ Close v (localMap X) (localMap Y) ∧
        Close w (localMap X) (localMap Y) ∧ same (metric Y) h := by
  obtain ⟨r,hr⟩ := to_window D v q
  obtain ⟨s,hs⟩ := to_window D w q
  obtain ⟨l,t,Ht⟩ := rounds H hρ P (n+2) (le_max_left (k+1) (max v.order w.order)) (meet r s)
  refine ⟨tests D l t,fun h hh hc => ?_⟩
  have hX := metric_tensor P.smooth
  obtain ⟨Y,hY,hy,hg⟩ := Ht _ (hh.sub hX) (from_close hX hh hc)
  have he := hy.mono (le_max_right _ (max v.order w.order)) (s := meet r s) (fun _ => le_rfl)
  refine ⟨Y,hY,hr X Y P.smooth hY he.left,hs X Y P.smooth hY he.right,?_⟩
  intro c x hx
  rw [hg c x hx,full H hρ,one_smul,Pi.sub_apply,Pi.sub_apply,add_sub_cancel]

end Gromov.Patching
end
