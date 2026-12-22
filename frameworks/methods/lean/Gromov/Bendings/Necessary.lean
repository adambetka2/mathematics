module

public import Gromov.Bendings.Manifold

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Bendings.Paths
open scoped ContDiff Manifold
open Filter Topology Set Targets Nash Patching Lifting

variable {n q : ℕ} {P M : Type} [TopologicalSpace P] [TopologicalSpace M]
    [ChartedSpace (R n) M] {K D : Set M} {U : Set (M → R q)}
    {X V : P → M → R q} {Y : Time × P → M → R q} {ε : Time}

def quotient (X : P → M → R q) (Y : Time × P → M → R q) (p : P) (t : Time) :=
  t.val⁻¹ • (Y (t,p) - X p)

lemma smooth_quotient (p : P) (hx : SmoothMap n (X p)) (hy : Maps n univ Y) (t : Time) :
    SmoothMap n (quotient X Y p t) :=
  fun c => (((maps_smooth hy (t,p)).sub hx) c).const_smul t.val⁻¹

lemma Tangent.slope (ht : Tangent n X V Y) (p : P) (hx : SmoothMap n (X p))
    (hv : SmoothMap n (V p)) (hy : Maps n univ Y) {c : Chart n M} {x : R n}
    (hc : x ∈ c.val.target) :
    Tendsto (fun t => fderiv ℝ (localMap (quotient X Y p t) c) x) (𝓝[≠] (0 : Time))
      (𝓝 (fderiv ℝ (localMap (V p) c) x)) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  have hi := singleton_subset_iff.mpr (c.val.map_target hc)
  filter_upwards [ht c _ isCompact_singleton hi 1 (δ/2) (by positivity)] with t h
  have he := h p (c.val.symm x) rfl 1 le_rfl
  rw [c.val.right_inv hc] at he
  rw [dist_eq_norm,← fderiv_sub
    ((reg_map (smooth_quotient p hx hy t) hc).atPt.differentiableAt (by simp))
    ((reg_map hv hc).atPt.differentiableAt (by simp)),← norm_iteratedFDeriv_one]
  exact lt_of_le_of_lt he (half_lt_self hδ)

theorem necessary (ht : Tangent n X V Y) (hy : Maps n univ Y) (p : P)
    (hx : SmoothMap n (X p)) (hv : SmoothMap n (V p))
    (hε : 0 < ε) (he : ∀ t ≤ ε, same (metric (n := n) (Y (t,p))) (metric (X p))) :
    BendsOn n (X p) (V p) univ := by
  intro c x hc _
  refine ⟨(reg_map hv hc).atPt,?_⟩
  let L := 𝓝[≠] (0 : Time)
  let Q := quotient X Y p
  let A := fderiv ℝ (localMap (X p) c) x
  have hq := ht.slope p hx hv hy hc
  have hb : Continuous (fun B : Slope n q => gram n q A B + gram n q B A) :=
    (gram n q A).continuous.add ((gram n q).continuous.clm_apply continuous_const)
  have hl : Tendsto (fun t => linearized (X p) (Q t) c x) L
      (𝓝 (linearized (X p) (V p) c x)) := by
    change Tendsto (fun t => variation (localMap (X p) c) (localMap (Q t) c) x) L
      (𝓝 (variation (localMap (X p) c) (localMap (V p) c) x))
    simp only [Nash.variation_eq]
    exact hb.continuousAt.tendsto.comp hq
  have hg : Continuous (fun B : Slope n q => gram n q B B) :=
    (gram n q).continuous.clm_apply continuous_id
  have hm : Tendsto (fun t => metric (Q t) c x) L (𝓝 (metric (V p) c x)) :=
    hg.continuousAt.tendsto.comp hq
  have h₀ : Tendsto (fun t : Time => t.val) L (𝓝 (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds continuous_subtypeVal.continuousAt
  have H := hl.add (h₀.smul hm)
  rw [zero_smul,add_zero] at H
  refine tendsto_nhds_unique H (tendsto_const_nhds.congr' ?_)
  have hn : ∀ᶠ t in L, t ≠ 0 := self_mem_nhdsWithin
  have hs : ∀ᶠ t in L, t < ε := (gt_mem_nhds hε : ∀ᶠ t in 𝓝 (0 : Time), t < ε).filter_mono
    nhdsWithin_le_nhds
  filter_upwards [hn,hs] with t hn' hs'
  have hne : t.val ≠ 0 := fun h => hn' (Subtype.ext h)
  have htrial : X p + t.val • Q t = Y (t,p) := by
    simp [Q,quotient,smul_inv_smul₀ hne]
  have h := expansion hx (smooth_quotient p hx hy t) t.val hc
  rw [htrial,he t hs'.le c hc,add_assoc,sq,mul_smul,← smul_add] at h
  exact ((smul_eq_zero.mp (add_eq_left.mp h.symm)).resolve_left hne).symm

theorem Path.velocity_off (h : Path n U X V D Y ε) (p : P) : EqOn (V p) 0 Dᶜ := by
  intro z hz
  change V p z = 0
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  let c := Curved.Atlas.centerChart n z
  have hc : z ∈ c.val.source := mem_chart_source (R n) _
  obtain ⟨t,ht⟩ := (h.velocity c {z} isCompact_singleton
    (singleton_subset_iff.mpr hc) 0 _ (half_pos hp)).exists
  have hi := (ht p z rfl).val
  simp only [localMap,Function.comp_apply,c.val.left_inv hc,Pi.sub_apply,Pi.smul_apply,
    h.fixed (t,p) hz,sub_self,smul_zero,zero_sub,norm_neg] at hi
  exact (half_lt_self hp).not_ge hi

theorem iff_path [CompactSpace P] (hg : GoodSet n U) (ha : Integrates n U)
    (hk : IsCompact K) (hd : IsCompact D) (hi : K ⊆ interior D) (hx : ∀ p, X p ∈ U)
    (hm : Maps n univ X) (hv : Maps n univ V) (ho : ∀ p, EqOn (V p) 0 Kᶜ) :
    (∀ p, BendsOn n (X p) (V p) univ) ↔
      ∃ (Y : Time × P → M → R q) (ε : Time), Path n U X V D Y ε ∧
        ∀ t ≤ ε, ∀ p, same (metric (n := n) (Y (t,p))) (metric (X p)) := by
  refine ⟨ha P K D hk hd hi X V hx hm hv ho,?_⟩
  rintro ⟨Y,ε,hy,h⟩ p
  exact necessary hy.velocity hy.maps p (hg.1 _ (hx p)).1 (maps_smooth hv p) hy.positive
    (fun t ht => h t ht p)

end Gromov.Bendings.Paths
end
