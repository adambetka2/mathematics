module
public import wave3.analytic_targets.enlarge
@[expose] public section
noncomputable section
namespace Wave3.AnalyticTargets
open Gromov Gromov.Targets Gromov.Curved Gromov.Curved.Conormal.Analytic
open scoped Manifold ContDiff
open Topology Set Filter
variable {q : ℕ} {N : Type} [TopologicalSpace N]

def Aligned [ChartedSpace (R q) N] (h : Tensors q N)
    (e : OpenPartialHomeomorph N (R q)) (m : R q → Mat q) :=
  ∀ c : Chart q N, ∀ y ∈ c.val.source, y ∈ e.source → ∀ u v,
    contract (h c (c.val y)) u v = contract (m (e y))
      (fderiv ℝ (e ∘ c.val.symm) (c.val y) u) (fderiv ℝ (e ∘ c.val.symm) (c.val y) v)

lemma align [ChartedSpace (R q) N] {h : Tensors q N} {e : OpenPartialHomeomorph N (R q)}
    {d : Chart q N} (ht : Translation h e d) : Aligned h e (h d) := by
  obtain ⟨f,hf,rfl⟩ := ht
  intro c y hy he u v
  have hx : c.val y ∈ Curved.domain f c d :=
    ⟨c.val.map_source hy,show f (c.val.symm (c.val y)) ∈ d.val.source by rw [c.val.left_inv hy];exact he⟩
  have hz : inCharts f c d (c.val y) = d.val (f y) := by
    simp [inCharts,c.val.left_inv hy]
  change contract _ _ _ = contract (h d (d.val (f y)))
    (fderiv ℝ (inCharts f c d) (c.val y) u) (fderiv ℝ (inCharts f c d) (c.val y) v)
  rw [← hf c d _ hx,← hz,Atlas.expand]
  unfold induced contract
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {A : ChartedSpace (R q) N} [B : ChartedSpace (R q) N]
    (hs : A.atlas ⊆ B.atlas) {h : @Tensors q N _ A}

def up (c : @Chart q N _ A) : Chart q N := ⟨c.val,hs c.property⟩

variable [IsManifold 𝓘(ℝ,R q) ∞ N]
    {d e : Chart q N} {m l : R q → Mat q}
include hs in
lemma compare (hd : @Aligned q N _ A h d.val m) (he : @Aligned q N _ A h e.val l)
    (y : N) (hy : y ∈ d.val.source) (hy' : y ∈ e.val.source) (u v : R q) :
    contract (m (d.val y)) u v = contract (l (e.val y))
      (fderiv ℝ (changeCoord d e) (d.val y) u) (fderiv ℝ (changeCoord d e) (d.val y) v) := by
  let c : @Chart q N _ A := @Atlas.centerChart q N _ A y
  let a := up hs c
  have ha : y ∈ a.val.source := @mem_chart_source (R q) N _ _ A y
  have hO : a.val y ∈ overlap a d :=
    ⟨a.val.map_source ha,show a.val.symm (a.val y) ∈ _ by rw [a.val.left_inv ha];exact hy⟩
  have hs' : Function.Surjective (fderiv ℝ (changeCoord a d) (a.val y)) :=
    LinearMap.injective_iff_surjective.mp (change_injective hO)
  obtain ⟨u,rfl⟩ := hs' u
  obtain ⟨v,rfl⟩ := hs' v
  rw [← Atlas.cocycle ha hy hy',← Atlas.cocycle ha hy hy']
  exact (hd c y ha hy u v).symm.trans (he c y ha hy' u v)

include hs in
lemma unique (hd : @Aligned q N _ A h d.val m) (he : @Aligned q N _ A h d.val l)
    (x : R q) (hx : x ∈ d.val.target) : m x = l x := by
  let y := d.val.symm x
  have hy : y ∈ d.val.source := d.val.map_target hx
  have eq : changeCoord d d =ᶠ[𝓝 x] id :=
    (d.val.open_target.eventually_mem hx).mono fun _ hz => d.val.right_inv hz
  funext i j
  have hh := compare hs hd he y hy hy (basisVector i) (basisVector j)
  rw [show d.val y = x from d.val.right_inv hx,eq.fderiv_eq] at hh
  simpa [contract,basisVector,Pi.single_apply,mul_ite] using hh
end Wave3.AnalyticTargets
