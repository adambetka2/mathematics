module

public import Gromov.Lifting

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Bendings.Paths
open scoped ContDiff Manifold
open Filter Topology Set Targets Nash Patching Lifting

variable {n q : ℕ} {P M : Type} [TopologicalSpace P] [TopologicalSpace M]
    [ChartedSpace (R n) M] {U V : Time × P → M → R q}

structure Remainder (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (U : Time × P → M → R q) : Prop where
  maps : Maps n univ U
  bound : ∀ (c : Chart n M) (K : Set M), IsCompact K → K ⊆ c.val.source → ∀ j : ℕ,
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in 𝓝 (0 : Time), ∀ p, ∀ z ∈ K,
      Control j (localMap (U (t,p)) c) (c.val z) (B * (Real.sqrt t.val)^3)

lemma zero : Remainder n (0 : Time × P → M → R q) := by
  refine ⟨fun _ _ _ _ _ => Family.const (Reg.of_global contDiff_const),?_⟩
  intro c K _ _ j
  refine ⟨0,le_rfl,Eventually.of_forall fun t p z _ => control_iff.mpr ?_⟩
  have he : localMap ((0 : Time × P → M → R q) (t,p)) c = 0 := rfl
  rw [he,jet_zero (EventuallyEq.refl _ _),norm_zero,zero_mul]

lemma Remainder.add (hu : Remainder n U) (hv : Remainder n V) : Remainder n (U + V) := by
  refine ⟨hu.maps.add hv.maps,?_⟩
  intro c K hk hi j
  obtain ⟨A,ha,hA⟩ := hu.bound c K hk hi j
  obtain ⟨B,hb,hB⟩ := hv.bound c K hk hi j
  refine ⟨A+B,add_nonneg ha hb,?_⟩
  filter_upwards [hA,hB] with t ht ht'
  intro p z hz
  have hc := c.val.map_source (hi hz)
  rw [add_mul]
  exact (ht p z hz).add (ht' p z hz)
    (hu.maps c _ hc trivial (t,p)).atPt (hv.maps c _ hc trivial (t,p)).atPt

omit [TopologicalSpace P] in

lemma through {u : Time × P → R n → R q}
    (h : ∀ j, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in 𝓝 (0 : Time), ∀ p,
      Bound j (u (t,p)) (B * (Real.sqrt t.val)^3)) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in 𝓝 (0 : Time), ∀ p,
      Small j (u (t,p)) (B * (Real.sqrt t.val)^3) := by
  induction j with
  | zero =>
    obtain ⟨B,hb,H⟩ := h 0
    refine ⟨B,hb,H.mono fun t ht p x i hi => ?_⟩
    rw [show i = 0 by omega]
    exact ht p x
  | succ j ih =>
    obtain ⟨A,ha,hA⟩ := ih
    obtain ⟨B,hb,hB⟩ := h (j+1)
    refine ⟨max A B,ha.trans (le_max_left _ _),?_⟩
    filter_upwards [hA,hB] with t ht ht'
    intro p x i hi
    rcases Nat.eq_or_lt_of_le hi with rfl | hi'
    · exact (ht' p x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    exact (ht p x i (by omega)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

variable [T2Space M] [IsManifold 𝓘(ℝ,R n) ∞ M]

theorem place_bound {d : Chart n M} {L : Set M} {u : Time × P → R n → R q}
    (hl : IsCompact L) (hd : L ⊆ d.val.source) (hu : ∀ a x, Family u a x)
    (ho : ∀ a, Off (d.val '' L) (u a))
    (h : ∀ j, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in 𝓝 (0 : Time), ∀ p,
      Bound j (u (t,p)) (B * (Real.sqrt t.val)^3)) :
    Remainder n (fun a => place d (u a)) := by
  refine ⟨maps_place hl.isClosed hd hu ho,?_⟩
  intro c K hk hc j
  have hov {z : M} (hz : z ∈ K ∩ L) : c.val z ∈ overlap c d :=
    ⟨c.val.map_source (hc hz.1),by rw [mem_preimage,c.val.left_inv (hc hz.1)]; exact hd hz.2⟩
  have hkl := (hk.inter hl).image_of_continuousOn
    (c.val.continuousOn.mono (inter_subset_left.trans hc))
  obtain ⟨A,ha,hA⟩ := Nash.compact_control hkl (u := changeCoord c d)
    (by rintro _ ⟨z,hz,rfl⟩; exact change_smooth (hov hz)) j
  obtain ⟨B,hb,hB⟩ := through h j
  have ha' : 0 ≤ A := zero_le_one.trans ha
  refine ⟨j.factorial * B * A^j,by positivity,?_⟩
  filter_upwards [hB] with t ht
  intro p z hz
  by_cases hm : z ∈ L
  · have hx := hov (show z ∈ K ∩ L from ⟨hz,hm⟩)
    have htrans := hA _ (mem_image_of_mem c.val (show z ∈ K ∩ L from ⟨hz,hm⟩))
    have h₀ : Growth 0 j (changeCoord c d) (c.val z) A 1 :=
      Control.growth (k := 0) (j := j) (by rw [Nat.zero_add]; exact htrans) le_rfl
    have hg := h₀.comp le_rfl ha (reg_change hx) (hu (t,p) _).spatial (ht p _)
    have he : localMap (place d (u (t,p))) c =ᶠ[𝓝 (c.val z)] u (t,p) ∘ changeCoord c d := by
      filter_upwards [(overlap_open _ _).eventually_mem hx] with y hy
      simp only [localMap,place,changeCoord,Function.comp_apply,
        ite_eq_left (show c.val.symm y ∈ d.val.source from hy.2)]
    apply Control.congr _ he.symm
    intro i hi
    have hi' := hg i (by omega)
    rw [one_pow,mul_one] at hi'
    exact hi'.trans_eq (by ring)
  have he : place d (u (t,p)) =ᶠ[𝓝 z] 0 :=
    (hl.isClosed.isOpen_compl.eventually_mem hm).mono fun _ hy => support_place hd (ho _) hy
  have hz' : localMap (place d (u (t,p))) c =ᶠ[𝓝 (c.val z)] 0 :=
    he.comp_tendsto (c.val.tendsto_symm (hc hz))
  rw [control_iff,jet_zero hz',norm_zero]
  positivity

end Gromov.Bendings.Paths
end
