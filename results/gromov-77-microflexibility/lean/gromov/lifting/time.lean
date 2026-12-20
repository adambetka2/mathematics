module

public import gromov.lifting.smoothing

@[expose] public section

/-! A uniform initial interval and continuous truncations. No differentiability in time is required. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets Gromov.Nash

namespace Gromov.Lifting

variable {n q k j : ℕ} {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]

abbrev Time := ↥unitInterval

lemma interval {B : Time → Prop} (h : ∀ᶠ t in 𝓝 (0 : Time), B t) :
    ∃ ε : Time, 0 < ε ∧ ∀ t ≤ ε, B t := by
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp h
  let ε : Time := ⟨min 1 (r/2),by exact ⟨by positivity,min_le_left _ _⟩⟩
  refine ⟨ε,show (0:ℝ) < min 1 (r/2) by positivity,fun t ht => hu (Metric.mem_ball.mpr ?_)⟩
  rw [Subtype.dist_eq,Real.dist_eq,Icc.coe_zero,sub_zero,abs_of_nonneg t.property.1]
  exact lt_of_le_of_lt (show t.val ≤ min 1 (r/2) from ht)
    (lt_of_le_of_lt (min_le_right _ _) (by linarith))

structure Clip where
  time : Time → Time
  cont : Continuous time
  fixed : ∀ᶠ t in 𝓝 (0 : Time), time t = t

lemma clip {B : Time → Prop} (h : ∀ᶠ t in 𝓝 (0 : Time), B t) :
    ∃ r : Clip, ∀ t, B (r.time t) := by
  obtain ⟨ε,he,H⟩ := interval h
  exact ⟨⟨fun t => min t ε,continuous_id.min continuous_const,
    (gt_mem_nhds he : ∀ᶠ t in 𝓝 (0 : Time), t < ε).mono fun _ ht => min_eq_left ht.le⟩,
    fun _ => H _ (min_le_right _ _)⟩

namespace Clip
variable (r : Clip)
lemma zero : r.time 0 = 0 := r.fixed.self_of_nhds
def re (z : Time × P) : Time × P := (r.time z.1,z.2)
lemma continuous : Continuous (r.re (P := P)) :=
  (r.cont.comp continuous_fst).prodMk continuous_snd
omit [TopologicalSpace P] in
lemma start (a : P) : r.re (0,a) = (0,a) := by simp [re,r.zero]
omit [TopologicalSpace P] in
lemma same : ∀ᶠ t in 𝓝 (0 : Time), ∀ p : P, r.re (t,p) = (t,p) :=
  r.fixed.mono fun _ h _ => Prod.ext h rfl

def thenDo (s : Clip) : Clip :=
  ⟨r.time ∘ s.time,r.cont.comp s.cont,(r.fixed.and s.fixed).mono fun _ h => by
    rw [Function.comp_apply,h.2,h.1]⟩
end Clip

lemma over [CompactSpace P] {B : Time × P → Prop}
    (h : ∀ p, ∀ᶠ z in 𝓝 ((0 : Time),p), B z) :
    ∀ᶠ t in 𝓝 (0 : Time), ∀ p, B (t,p) :=
  (tube (U := B) isCompact_univ fun p _ => h p).mono fun _ ht p => ht p trivial

lemma over_set [CompactSpace P] {K : Set Q} (hK : IsCompact K)
    {B : (Time × P) × Q → Prop}
    (h : ∀ p, ∀ x ∈ K, ∀ᶠ z in 𝓝 (((0 : Time),p),x), B z) :
    ∀ᶠ t in 𝓝 (0 : Time), ∀ p, ∀ x ∈ K, B ((t,p),x) :=
  over (B := fun z => ∀ x ∈ K, B (z,x)) fun p => tube hK (h p)

end Gromov.Lifting
end
