module
public import wave3.global_embedding.margin
@[expose] public section
noncomputable section
namespace Wave3.GlobalEmbedding
open Gromov Gromov.Targets Set Filter Topology
open scoped ContDiff Manifold
variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
variable {X Y : M → R q}

/-- Both radii are single positive real numbers. The input order and compact
chart pieces can depend on the center and on the requested output accuracy. -/
structure Budget (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M] where
  input : Test n M
  output : Test n M
  order : ℕ
  tolerance : ℝ
  cap : ℝ
  pos : 0 < tolerance
  safe : 0 < cap
  covers : ∀ x, ∃ i, x ∈ output.K i

def Controls (B : Budget n M) (X : M → R q) (a b : ℝ) : Prop :=
  B.cap ≤ a ∧
  (∀ Y, SmoothMap n Y → Bound B.output 1 B.cap (localMap X) (localMap Y) →
    Margin X Y b ∧ ∀ x, ‖Y x - X x‖ ≤ a) ∧
  ∀ g : Tensors n M, SmoothTensor g → Bound B.input B.order B.tolerance (metric X) g →
    ∃ Y : M → R q, Immersion n Y ∧ Bound B.output 1 B.cap (localMap X) (localMap Y) ∧
      same (metric Y) g

variable [IsManifold 𝓘(ℝ,R n) ∞ M]
-- The chart-to-tangent argument from 77-micro/lean/statement_audit.lean.
theorem smooth_iff : SmoothMap n X ↔ ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, R q) ∞ X := by
  constructor
  · intro h p
    let d : Chart n M := ⟨chartAt (R n) p,chart_mem_atlas _ _⟩
    have hp : p ∈ d.val.source := mem_chart_source _ _
    have hd : ContMDiffAt 𝓘(ℝ,R n) 𝓘(ℝ,R n) ∞ d.val p :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas d.property) hp
    have hf := contMDiffAt_iff_contDiffAt.mpr
      (show ContDiffAt ℝ ∞ (localMap X d) (d.val p) from
        patch_of_map h d ⟨_,d.val.map_source hp⟩)
    apply (hf.comp p hd).congr_of_eventuallyEq
    filter_upwards [d.val.open_source.mem_nhds hp] with u hu
    exact congrArg X (d.val.left_inv hu).symm
  · intro h d u hu
    exact (contMDiffAt_iff_contDiffAt.mp
      ((h (d.val.symm u)).comp u (inv_chart (c := d) hu))).contDiffWithinAt

/-- Injectivity also holds for the actual tangent-space map. -/
theorem tangent_injective (h : Immersion n X) (p : M) :
    Function.Injective (mfderiv 𝓘(ℝ,R n) 𝓘(ℝ,R q) X p) := by
  have hd := (smooth_iff.mp h.1 p).mdifferentiableAt (by simp)
  let d : Chart n M := ⟨chartAt (R n) p,chart_mem_atlas _ _⟩
  have hp : p ∈ d.val.source := mem_chart_source _ _
  rw [mfderiv, ite_eq_left hd, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  have hj : Function.Injective (fderiv ℝ (writtenInExtChartAt 𝓘(ℝ,R n) 𝓘(ℝ,R q) p X)
      (extChartAt 𝓘(ℝ,R n) p p)) := by
    simpa [writtenInExtChartAt, localMap, d, extChartAt] using h.2 d _ (d.val.map_source hp)
  exact (tangentSpaceCastModel 𝓘(ℝ,R q) (X p)).symm.injective.comp
    (hj.comp (tangentSpaceCastModel 𝓘(ℝ,R n) p).injective)

variable [CompactSpace M] {a b : ℝ} {g : Tensors n M}

lemma corrected {B : Budget n M} (h : Controls B X a b) (he : Topology.IsEmbedding X)
    (hb : b < 1) (hg : SmoothTensor g) (ht : Bound B.input B.order B.tolerance (metric X) g) :
    ∃ Y : M → R q, Realizes g Y ∧ Bound B.output 1 B.cap (localMap X) (localMap Y) ∧
      (∀ x, ‖Y x - X x‖ ≤ a) ∧ ∀ x y, (1-b) * ‖X x - X y‖ ≤ ‖Y x - Y y‖ := by
  obtain ⟨Y,hy,hy',hm⟩ := h.2.2 g hg ht
  obtain ⟨hd,hc⟩ := h.2.1 Y hy.1 hy'
  have hs := smooth_iff.mp hy.1
  have hi := hd.injective hb he.injective
  exact ⟨Y,⟨hs,tangent_injective hy,(hs.continuous.isClosedEmbedding hi).isEmbedding,hm⟩,
    hy',hc,hd.lower⟩

/-- Global correction at every embedded regular center, for all positive
requested accuracies and relative chord margins. -/
theorem budgets [T2Space M] [Nonempty M] (hn : 0 < n) (hq : slots n < q) :
    ∃ U : Set (M → R q), GoodSet n U ∧ Infinitesimal n U ∧
      ∀ X ∈ U, Topology.IsEmbedding X → ∀ a b : ℝ, 0 < a → 0 < b →
        ∃ B : Budget n M, Controls B X a b := by
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact (R n) M
  obtain ⟨U,hu,hlin,ho⟩ := joint n q hn hq M
  refine ⟨U,hu,hlin,fun X hX he a b ha hb => ?_⟩
  obtain ⟨T,r,hr,hr',hc,hm⟩ := margin (hu.1 X hX) he hb ha
  obtain ⟨v,hv⟩ := realize_test (q := q) T hr
  obtain ⟨w,hw⟩ := ho X hX v
  obtain ⟨S,ε,hε,hs⟩ := finite_test w
  refine ⟨⟨S,T,w.order,ε,r,hε,hr,hc⟩,hr',hm,fun g hg h => ?_⟩
  obtain ⟨Y,hy,hd,hm'⟩ := hw g hg (hs _ _ h)
  exact ⟨Y,hu.1 Y hy,hv X Y hd,hm'⟩

/-- Every embedding can first be moved to a regular one, with a prescribed
chord margin and displacement. The second displacement is the exact correction. -/
theorem two_steps [T2Space M] [Nonempty M] (hn : 0 < n) (hq : slots n < q)
    (hx : Immersion n X) (he : Topology.IsEmbedding X)
    (ha : 0 < a) (hb : 0 < b) (hb' : b < 1) :
    ∃ (Z : M → R q) (B : Budget n M), Immersion n Z ∧ Topology.IsEmbedding Z ∧
      Margin X Z b ∧ (∀ x, ‖Z x - X x‖ ≤ a) ∧ Controls B Z a b ∧
      ∀ g : Tensors n M, SmoothTensor g → Bound B.input B.order B.tolerance (metric Z) g →
        ∃ Y : M → R q, Realizes g Y ∧ (∀ x, ‖Y x - X x‖ ≤ 2*a) ∧
          ∀ x y, (1-b)^2 * ‖X x - X y‖ ≤ ‖Y x - Y y‖ := by
  obtain ⟨U,hu,_,hbgt⟩ := budgets (M := M) hn hq
  obtain ⟨T,r,hr,_,_,hm⟩ := margin hx he hb ha
  obtain ⟨v,hv⟩ := realize_test (q := q) T hr
  obtain ⟨Z,hz,hd⟩ := hu.2.2 X hx.1 v
  have hzi := hu.1 _ hz
  obtain ⟨hmz,hcz⟩ := hm Z hzi.1 (hv X Z hd)
  have hze := ((smooth_iff.mp hzi.1).continuous.isClosedEmbedding
    (hmz.injective hb' he.injective)).isEmbedding
  obtain ⟨B,hB⟩ := hbgt Z hz hze a b ha hb
  refine ⟨Z,B,hzi,hze,hmz,hcz,hB,fun g hg ht => ?_⟩
  obtain ⟨Y,hy,_,hcy,hmy⟩ := corrected hB hze hb' hg ht
  refine ⟨Y,hy,fun x => ?_,fun x y => ?_⟩
  · rw [two_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (Z x) _).trans (add_le_add (hcy x) (hcz x))
  · rw [pow_two,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hmz.lower x y) (sub_nonneg.mpr hb'.le)).trans (hmy x y)

end Wave3.GlobalEmbedding
