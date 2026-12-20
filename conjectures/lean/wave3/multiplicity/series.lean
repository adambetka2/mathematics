module
public import wave3.multiplicity.statement
@[expose] public section
noncomputable section
namespace Wave3.Multiplicity
open scoped ContDiff Manifold
open Set Filter Topology Gromov Gromov.Targets Gromov.Lifting
variable {n q : ℕ}

def weight (i : ℕ) := (1/2 : ℝ)^i
theorem weights : Summable weight := summable_geometric_of_lt_one (by norm_num) (by norm_num)

theorem shrink (f : Time → R n → R q) (hf : ∀ t x, Family f t x) (h0 : f 0 = 0)
    {K : Set (R n)} (hK : IsCompact K) (hoff : ∀ t, EqOn (f t) 0 Kᶜ) (i : ℕ) :
    ∃ (δ : Time) (b : ℕ → ℝ), 0 < δ ∧ (∀ j ≤ i, b j = weight i) ∧
      ∀ j (t : Time) x, ‖iteratedFDeriv ℝ j (f (δ*t)) x‖ ≤ b j := by
  have hc (j : ℕ) : Continuous (fun z : Time × R n => iteratedFDeriv ℝ j (f z.1) z.2) :=
    continuous_iff_continuousAt.mpr fun z => (hf z.1 z.2).joint j
  have ho (t : Time) (x : R n) (hx : x ∉ K) (j : ℕ) :
      iteratedFDeriv ℝ j (f t) x = 0 := by
    have e : f t =ᶠ[𝓝 x] 0 := (hK.isClosed.isOpen_compl.eventually_mem hx).mono
      fun _ h => hoff t h
    simpa using (e.iteratedFDeriv ℝ j).eq_of_nhds
  let U := ⋂ j : Fin (i+1), {z : Time × R n | ‖iteratedFDeriv ℝ j.val (f z.1) z.2‖ < weight i}
  have hw : 0 < weight i := by unfold weight; positivity
  have hu : IsOpen U := isOpen_iInter_of_finite fun j => isOpen_lt (hc j.val).norm continuous_const
  have hsub : ({0} : Set Time) ×ˢ K ⊆ U := by
    rintro ⟨t,x⟩ ⟨ht,_⟩
    change t = 0 at ht
    subst t
    exact mem_iInter.mpr fun j => by simp [h0,hw]
  obtain ⟨u,v,hu',_,hu0,hv,hsub'⟩ := generalized_tube_lemma isCompact_singleton hK hu hsub
  obtain ⟨r,hr,hru⟩ := Metric.mem_nhds_iff.mp (hu'.mem_nhds (hu0 (mem_singleton (0 : Time))))
  let δ : Time := ⟨min (r/2) 1,by constructor <;> simp; linarith⟩
  have hδ : 0 < δ := unitInterval.coe_pos.mp (lt_min (by linarith) one_pos)
  have he (t : Time) : δ*t ∈ u := by
    apply hru
    change dist ((δ*t : Time) : ℝ) (0 : ℝ) < r
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (δ*t).property.1]
    exact lt_of_le_of_lt (show ((δ*t : Time) : ℝ) ≤ δ.val from unitInterval.mul_le_left)
      ((min_le_left _ _).trans_lt (by linarith))
  choose C hC using fun j => (isCompact_univ.prod hK).exists_bound_of_continuousOn
    (hc j).continuousOn
  refine ⟨δ,fun j => if j ≤ i then weight i else max 0 (C j),hδ,
    fun j hj => ite_eq_left hj,?_⟩
  intro j t x
  dsimp only
  by_cases hx : x ∈ K
  · split
    · rename_i h
      exact (mem_iInter.mp (hsub' (show (δ*t,x) ∈ u ×ˢ v from ⟨he t,hv hx⟩))
        (⟨j,Nat.lt_succ_of_le h⟩ : Fin (i+1))).le
    · exact (hC j (δ*t,x) ⟨trivial,hx⟩).trans (le_max_right _ _)
  · rw [ho _ _ hx,norm_zero]
    split
    · exact hw.le
    · exact le_max_left _ _

def total (f : ℕ → Time → R n → R q) (u : Box) (x : R n) := ∑' i, f i (u i) x

theorem series (f : ℕ → Time → R n → R q) (hf : ∀ i t x, Family (f i) t x)
    (b : ℕ → ℕ → ℝ) (hb : ∀ j, Summable (b j))
    (h : ∀ j i t x, ‖iteratedFDeriv ℝ j (f i t) x‖ ≤ b j i) :
    (∀ u x, Family (total f) u x) ∧
    ∀ u x, iteratedFDeriv ℝ 1 (total f u) x = ∑' i, iteratedFDeriv ℝ 1 (f i (u i)) x := by
  have hd (u : Box) (i : ℕ) : ContDiff ℝ ∞ (f i (u i)) :=
    contDiff_iff_contDiffAt.mpr fun x => (hf i _ x).atPt
  have he (u : Box) (j : ℕ) (x : R n) :
      iteratedFDeriv ℝ j (total f u) x = ∑' i, iteratedFDeriv ℝ j (f i (u i)) x :=
    iteratedFDeriv_tsum_apply (v := b) (hd u) (fun k _ => hb k)
      (fun k i y _ => h k i _ y) (by simp) x
  refine ⟨fun u x => ⟨Eventually.of_forall fun z => ?_,fun j => ?_⟩,fun u => he u 1⟩
  · exact (contDiff_tsum (v := b) (hd z.1) (fun k _ => hb k)
      (fun k i y _ => h k i _ y)).contDiffAt
  · unfold JointAt
    simp_rw [he]
    apply Continuous.continuousAt
    refine continuous_tsum (fun i => continuous_iff_continuousAt.mpr fun z => ?_) (hb j)
      (fun i z => h j i _ _)
    exact ((hf i (z.1 i) z.2).reparam (u := fun v : Box => v i) (b := z.1) (continuous_apply i).continuousAt rfl).joint j
end Wave3.Multiplicity
