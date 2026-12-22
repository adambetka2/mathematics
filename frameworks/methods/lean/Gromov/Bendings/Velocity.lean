module

public import Gromov.Bendings.Assembly

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Bendings.Paths
open scoped ContDiff Manifold
open Filter Topology Set Targets Nash Patching Lifting

variable {n q k : ℕ} {P M : Type} [TopologicalSpace P] [TopologicalSpace M]
    [ChartedSpace (R n) M] {K D : Set M} {C : Cover n M} {S : Machine n q k}
    {X V : P → M → R q} {g h : P → Tensors n M} {Y : Time × P → M → R q}

def trial (X V : P → M → R q) (a : Time × P) := X a.2 + a.1.val • V a.2

lemma trial_maps (hx : Maps n univ X) (hv : Maps n univ V) : Maps n univ (trial X V) := by
  intro c x h _ a
  exact ((hx c x h trivial a.2).reparam continuous_snd.continuousAt rfl).add
    (((hv c x h trivial a.2).reparam continuous_snd.continuousAt rfl).scale
      (r := fun z : Time × P => z.1.val) (continuous_subtypeVal.comp continuous_fst))

lemma expansion {f v : M → R q} (hf : SmoothMap n f) (hv : SmoothMap n v)
    (t : ℝ) {c : Chart n M} {x : R n} (hx : x ∈ c.val.target) :
    metric (f + t • v) c x =
      metric f c x + t • linearized f v c x + (t^2) • metric v c x := by
  have ht : SmoothMap n (t • v) := fun d => (hv d).const_smul t
  have hd (i : Fin n) : partialMap (t • v) c x i = t • partialMap v c x i := by
    change fderiv ℝ (t • localMap v c) x _ = _
    rw [fderiv_const_smul ((patch_of_map hv c ⟨x,hx⟩).differentiableAt (by simp))]
    rfl
  funext i j
  rw [metric_sum hf ht hx]
  simp only [linearized,metric,hd,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

def Tangent (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (X V : P → M → R q) (Y : Time × P → M → R q) : Prop :=
  ∀ (c : Chart n M) (K : Set M), IsCompact K → K ⊆ c.val.source →
    ∀ j : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[≠] (0 : Time), ∀ p, ∀ z ∈ K,
      Control j (localMap (t.val⁻¹ • (Y (t,p) - X p) - V p) c) (c.val z) ε

theorem tangent (h : Remainder n (Y - trial X V)) : Tangent n X V Y := by
  intro c K hk hi j ε hε
  obtain ⟨B,hb,H⟩ := h.bound c K hk hi j
  have hc : Continuous (fun t : Time => B * Real.sqrt t.val) :=
    continuous_const.mul (Real.continuous_sqrt.comp continuous_subtypeVal)
  have he : ∀ᶠ t in 𝓝 (0 : Time), B * Real.sqrt t.val < ε :=
    hc.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  have hn : ∀ᶠ t in 𝓝[≠] (0 : Time), t ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hn,(H.and he).filter_mono nhdsWithin_le_nhds] with t ht ht'
  intro p z hz i hji
  have hne : t.val ≠ 0 := fun h => ht (Subtype.ext h)
  have hp : 0 < t.val := lt_of_le_of_ne t.property.1 (Ne.symm hne)
  have eq : t.val⁻¹ • (Y (t,p) - X p) - V p =
      t.val⁻¹ • (Y - trial X V) (t,p) := by
    simp only [Pi.sub_apply,trial,← sub_sub,smul_sub,inv_smul_smul₀ hne]
  have hs := (h.maps c _ (c.val.map_source (hi hz)) trivial (t,p)).atPt
  rw [eq]
  change ‖iteratedFDeriv ℝ i (t.val⁻¹ • localMap ((Y - trial X V) (t,p)) c) (c.val z)‖ ≤ ε
  rw [iteratedFDeriv_const_smul_apply (hs.of_le (by simp)),norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
  refine (mul_le_mul_of_nonneg_left (ht'.1 p z hz i hji) (by positivity : 0 ≤ t.val⁻¹)).trans ?_
  rw [show (Real.sqrt t.val)^3 = t.val * Real.sqrt t.val by
    rw [pow_succ,Real.sq_sqrt t.property.1]]
  calc
    _ = B * Real.sqrt t.val := by field_simp
    _ ≤ ε := ht'.2.le

lemma Data.sub (hg : Data K g) (hh : Data K h) : Data K (g - h) := by
  refine ⟨fun p => (hg.smooth p).sub (hh.smooth p),
    fun c x hx p => (hg.joint c x hx p).sub (hh.joint c x hx p),?_⟩
  intro p c x hx hz
  simp [hg.off p c x hx hz,hh.off p c x hx hz]

variable [T2Space M] [IsManifold 𝓘(ℝ,R n) ∞ M]

theorem metric_data (hk : IsCompact K) (hv : Maps n univ V) (ho : ∀ p, EqOn (V p) 0 Kᶜ) :
    Data K (fun p => metric (n := n) (V p)) := by
  refine ⟨fun p => metric_tensor (maps_smooth hv p),
    fun c x hx p => (hv c x hx trivial p).metric,?_⟩
  intro p c x hx hz
  have e : V p =ᶠ[𝓝 (c.val.symm x)] 0 :=
    (ho p).eventuallyEq_of_mem (hk.isClosed.isOpen_compl.mem_nhds hz)
  rw [metric_congr hx e]
  have he : localMap (0 : M → R q) c = 0 := rfl
  funext i j
  simp [metric,partialMap,he]

end Gromov.Bendings.Paths
end
