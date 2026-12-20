module
public import wave3.killing_data.score
public import wave3.killing_data.vacuum
@[expose] public section
noncomputable section
namespace Wave3.KID
open Filter Topology Set
open scoped ContDiff
set_option maxHeartbeats 2000000

lemma smooth_path (Λ : ℝ) (z : Data) : ContDiff ℝ ω (path Λ z) := by
  unfold path
  fun_prop

lemma seed_vacuum (Λ : ℝ) : Vacuum Λ (seed Λ) := by
  constructor
  · intro i j
    change iso Λ i j = iso Λ j i
    unfold iso
    rw [δsym i j]
  · intros; rfl
  · exact seed_vsym
  · exact seed_bsym
  · exact seed_hsym
  · intro a b i j
    change seedH a b i j - seedH b a i j = comm (iso Λ) 0 a b i j
    rw [seed_hcomm a b i j]
    simp [comm]
  · intro a
    change 2 * (∑ j, seedV j a j) = tr (seedV a)
    rw [seed_div,seed_trace,mul_zero]
  · change tr (iso Λ) + tr 0 ^ 2 - dot 0 0 = 2*Λ
    rw [tric]
    simp [dot,tr]
  · exact seed_vector
  · intro a
    change tr (seedV a) + 2 * tr 0 * tr (seedB a) - 2 * dot 0 (seedB a) = 0
    rw [seed_trace]
    simp [dot,tr]
  · exact seed_dvector

theorem generic : GenericExclusion := by
  intro Λ
  let D := {z | score Λ z ≠ 0}
  refine ⟨D,isOpen_ne_fun (smooth_score Λ).continuous continuous_const,
    fun _ h => excludes h,?_⟩
  intro z hz
  let f := score Λ ∘ path Λ z
  have hf : AnalyticOnNhd ℝ f univ := ((smooth_score Λ).comp (smooth_path Λ z)).analyticOnNhd
  by_contra hn
  have ha : ∀ᶠ y in 𝓝 z, y ∉ D ∩ {y | Vacuum Λ y} := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with y hy
    exact fun h => hy (subset_closure h)
  have he : f =ᶠ[𝓝 (1:ℝ)] 0 := by
    have hc : Tendsto (path Λ z) (𝓝 1) (𝓝 z) := by
      simpa using ((smooth_path Λ z).continuous.tendsto 1)
    filter_upwards [hc.eventually ha] with t ht
    by_contra h
    exact ht ⟨h,vacuum_path hz t⟩
  have eq := hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    isPreconnected_univ (Set.mem_univ 1) he
  apply seed_score Λ
  rw [←path_zero Λ z]
  exact eq (Set.mem_univ 0)
end Wave3.KID
