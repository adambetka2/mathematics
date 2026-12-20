module
public import wave3.periodic_metrics.cut
@[expose] public section
noncomputable section
namespace Wave3.PeriodicMetrics
open Gromov.Targets Gromov.Nash HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.HigherIsometric
open Set Filter Topology Metric
open scoped ContDiff
variable {n q m d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma cover (n : ℕ) :
    ∃ s : Finset (R n), ∀ x : R n, ∃ z : Lattice n, ∃ a ∈ s, x+shift z ∈ core a := by
  let K := Set.Icc (0 : R n) (fun _ => 1)
  have hc : IsCompact K := isCompact_Icc
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover (fun a => ball a (1/8)) (fun _ => isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (by norm_num)⟩)
  refine ⟨s,fun x => ?_⟩
  let z : Lattice n := fun i => -⌊x i⌋
  have hx : x+shift z ∈ K := by
    constructor
    · intro i
      simpa [shift,z,sub_eq_add_neg] using sub_nonneg.mpr (Int.floor_le (x i))
    · intro i
      change x i + ((-⌊x i⌋ : ℤ) : ℝ) ≤ 1
      rw [Int.cast_neg]
      linarith [Int.lt_floor_add_one (x i)]
  obtain ⟨a,ha,h⟩ := mem_iUnion₂.mp (hs hx)
  exact ⟨z,a,ha,ball_subset_closedBall h⟩

lemma stable {D : Set (Tower n d (R q))} (hd : IsOpen D) {K : Set (R n)} (hk : IsCompact K)
    {X : R n → R q} (hx : ContDiff ℝ ∞ X) (h : ∀ x ∈ K, jet d X x ∈ D) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Y : R n → R q, ContDiff ℝ ∞ Y → Small d (Y-X) ε →
      ∀ x ∈ K, jet d Y x ∈ D := by
  let : ProperSpace (Tower n d (R q)) := FiniteDimensional.proper ℝ _
  have hl := hk.image_of_continuousOn (f := jet d X)
    (fun x _ => (jet_smooth (hx.contDiffAt (x := x)) d).continuousAt.continuousWithinAt)
  obtain ⟨ε,hε,he⟩ := hl.exists_cthickening_subset_open hd (image_subset_iff.mpr h)
  refine ⟨ε,hε,fun Y hy hs x hkx => he
    (closedBall_subset_cthickening (mem_image_of_mem _ hkx) ε (mem_closedBall.mpr ?_))⟩
  rw [dist_eq_norm,← jet_sub hy.contDiffAt hx.contDiffAt]
  exact control_iff.mp (hs x)
end Wave3.PeriodicMetrics
