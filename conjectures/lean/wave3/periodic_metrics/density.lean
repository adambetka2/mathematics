module
public import wave3.periodic_metrics.region
@[expose] public section
noncomputable section
namespace Wave3.PeriodicMetrics
open Gromov.Targets Gromov.Nash HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.HigherIsometric
open Set Filter Topology Metric
open scoped ContDiff
variable {n q d : ℕ}

/-- A single compact window suffices before cutting off the perturbation. -/
lemma on_window (D : Set (Tower n d (R q)))
    (hg : StrongGeneric n q {X | ContDiff ℝ ∞ X ∧ ∀ x, jet d X x ∈ D})
    (X : R n → R q) (hX : ContDiff ℝ ∞ X) (a : R n) (m : ℕ) (r : ℝ) (hr : 0 < r) :
    ∃ Y : R n → R q, ContDiff ℝ ∞ Y ∧ (∀ x, jet d Y x ∈ D) ∧
      ∀ x ∈ outer a, Control m (Y-X) x r := by
  let c : Chart n (R n) := ⟨OpenPartialHomeomorph.refl (R n), by simp [atlas]⟩
  let K : ℕ → Set (R n) := fun i => if i = 0 then outer a else ∅
  have hc : ∀ i, IsCompact (K i) := by
    intro i
    unfold K
    split
    · exact isCompact_closedBall _ _
    · exact isCompact_empty
  have hi : ∀ i, K i ⊆ c.val.source := fun _ _ _ => Set.mem_univ _
  have hf : LocallyFinite K := fun _ =>
    ⟨Set.univ,Filter.univ_mem,(Set.finite_singleton 0).subset fun i h => by
      obtain ⟨z,hz,_⟩ := h
      by_cases h0 : i = 0
      · exact h0
      · simp [K,h0] at hz⟩
  let w : Window n (R n) := ⟨m,fun _ => c,K,hc,hi,hf,fun _ => r,fun _ => hr⟩
  obtain ⟨Y,⟨hY,hy⟩,h⟩ := hg.2.2 X hX w
  refine ⟨Y,hY,hy,fun x hx => ?_⟩
  rw [control_iff,jet_sub hY.contDiffAt hX.contDiffAt,norm_sub_rev]
  exact (h 0 x (by simpa [w,K] using hx)).le

/-- Wrap the perturbation, preserving the whole germ on the inner ball. -/
lemma on_patch (D : Set (Tower n d (R q)))
    (hg : StrongGeneric n q {X | ContDiff ℝ ∞ X ∧ ∀ x, jet d X x ∈ D})
    (X : R n → R q) (hX : Torus X) (a : R n) (m : ℕ) (r : ℝ) (hr : 0 < r) :
    ∃ Y : R n → R q, Torus Y ∧ (∀ x ∈ core a, jet d Y x ∈ D) ∧ Small m (Y-X) r := by
  obtain ⟨φ,hφ⟩ := cutoff a
  obtain ⟨ε,hε,hc⟩ := hφ.control (R q) m hr
  obtain ⟨Z,hZ,hz,he⟩ := on_window D hg X hX.1 a m ε hε
  let f := piece φ (Z-X)
  have hf : ContDiff ℝ ∞ f := hφ.smooth.smul (hZ.sub hX.1)
  have ho : Off (outer a) f := hφ.off_outer _
  refine ⟨X + tile f,hX.add (tiled hf ho),fun x hx => ?_,?_⟩
  · have eq : X + tile f =ᶠ[𝓝 x] Z := by
      filter_upwards [hφ.on_core (Z-X) hx] with y hy
      simp only [Pi.add_apply,show tile f y = _ from hy,Pi.sub_apply,add_sub_cancel]
    have ej : jet d (X + tile f) x = jet d Z x :=
      funext fun j => (eq.iteratedFDeriv ℝ j.val).eq_of_nhds
    rw [ej]
    exact hz x
  · rw [add_sub_cancel_left]
    exact small_tile ho (fun x _ => hc (Z-X) (hZ.sub hX.1) he x) hr

/-- Freeze each previously covered compact region by decreasing the next tolerance. -/
lemma on_finite (D : Set (Tower n d (R q))) (hd : IsOpen D)
    (hg : StrongGeneric n q {X | ContDiff ℝ ∞ X ∧ ∀ x, jet d X x ∈ D})
    (X : R n → R q) (hX : Torus X) (s : Finset (R n)) (m : ℕ) (r : ℝ) (hr : 0 < r) :
    ∃ Y : R n → R q, Torus Y ∧ (∀ a ∈ s, ∀ x ∈ core a, jet d Y x ∈ D) ∧
      Small m (Y-X) r := by
  classical
  induction s using Finset.induction_on generalizing r with
  | empty =>
    refine ⟨X,hX,by simp,fun x => ?_⟩
    rw [sub_self,control_iff,jet_zero (EventuallyEq.refl _ _),norm_zero]
    exact hr.le
  | @insert a s _ ih =>
    obtain ⟨Y,hY,hy,hy'⟩ := ih (r/2) (half_pos hr)
    let K := ⋃ b ∈ s, core b
    have hk : IsCompact K := s.isCompact_biUnion (fun _ _ => isCompact_closedBall _ _)
    have h : ∀ x ∈ K, jet d Y x ∈ D := by
      intro x hx
      obtain ⟨b,hb,hx'⟩ := mem_iUnion₂.mp hx
      exact hy b hb x hx'
    obtain ⟨ε,hε,hc⟩ := stable hd hk hY.1 h
    obtain ⟨Z,hZ,hz,hz'⟩ := on_patch D hg Y hY a (max d m) (min ε (r/2))
      (lt_min hε (half_pos hr))
    refine ⟨Z,hZ,fun b hb x hx => ?_,?_⟩
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hz x hx
      exact hc Z hZ.1 (hz'.mono (le_max_left _ _) (min_le_left _ _)) x
        (mem_iUnion₂.mpr ⟨b,hb,hx⟩)
    · have hsmall := hz'.mono (le_max_right _ _) (min_le_right _ _)
      rw [←sub_add_sub_cancel Z Y X]
      intro x
      exact ((hsmall x).add (hy' x) (hZ.1.sub hY.1).contDiffAt
        (hY.1.sub hX.1).contDiffAt).mono le_rfl (add_halves r).le

theorem periodic_dense (D : Set (Tower n d (R q))) (hd : IsOpen D)
    (hg : StrongGeneric n q {X | ContDiff ℝ ∞ X ∧ ∀ x, jet d X x ∈ D})
    (X : R n → R q) (hX : Torus X) (m : ℕ) (r : ℝ) (hr : 0 < r) :
    ∃ Y : R n → R q, Torus Y ∧ (∀ x, jet d Y x ∈ D) ∧ Small m (Y-X) r := by
  obtain ⟨s,hs⟩ := cover n
  obtain ⟨Y,hY,hy,hy'⟩ := on_finite D hd hg X hX s m r hr
  refine ⟨Y,hY,fun x => ?_,hy'⟩
  obtain ⟨z,a,ha,hx⟩ := hs x
  rw [←hY.jets d x z]
  exact hy a ha _ hx
end Wave3.PeriodicMetrics
