module

public import gromov.rigidity.statement
public import gromov.rigidity.patch
public import gromov.rigidity.windows

@[expose] public section

/-! A single open dense class works at every point, simultaneously against all smooth local competitors. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Rigidity
open Gromov.Jets
open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets Matrix

variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]

open Universal Jets.RealChart
variable {b : RingX n q}

def Forces (b : RingX n q) :=
  ∀ x : Point n q ℝ, x b ≠ 0 → ∃ f, Paired.Qualified f ∧ x f ≠ 0

lemma near {O : Set (R n)} (hO : IsOpen O) (p : O) {X Y : R n → R q}
    (hX : OnPatch O X) (hY : OnPatch O Y) (h : Paired.IsometricOn O X Y)
    (ht : Forces b) (hb : denom b (Expr.weight b) (jet (Expr.weight b) X p.val) ≠ 0) :
    Congruent X Y p.val := by
  have hr (f : RingX n q) : denom f (Expr.weight f) (jet (Expr.weight f) X p.val) =
      raw (fields hO p hX) p f :=
    Expr.read_weight (gather_reads hO p p hX _) le_rfl
  obtain ⟨f,hf,hn⟩ := ht _ ((hr b).symm.trans_ne hb)
  let k := Expr.weight f
  have hv : ∀ᶠ z in 𝓝 p.val, denom f k (jet k X z) ≠ 0 :=
    ((denom_smooth f k).continuous.continuousAt.comp (jet_smooth (hX p) k).continuousAt).eventually
      (isOpen_ne.mem_nhds ((hr f).trans_ne hn))
  obtain ⟨r,hp,hs⟩ := Metric.mem_nhds_iff.mp ((hO.eventually_mem p.property).and hv)
  have he (z : ↥(Metric.ball p.val r)) : z.val ∈ O := (hs z.property).1
  obtain ⟨B,c,hB,he⟩ := Paired.patch Metric.isOpen_ball ⟨p.val,Metric.mem_ball_self hp⟩
    (X := X) (Y := Y) (fun z => hX ⟨_,he z⟩) (fun z => hY ⟨_,he z⟩) (convex_ball _ _)
      (fun z hz => h z (hs hz).1) hf (fun z hz => (hs hz).2)
  exact ⟨B,c,hB,Filter.eventually_of_mem (Metric.ball_mem_nhds _ hp) fun z hz => he z hz⟩

theorem rigid (C : Cover n M) (ht : Forces b)
    {X : M → R q} (hX : X ∈ C.admissible b (Expr.weight b)) : Rigid n X := by
  intro V hV Y hY p hp
  obtain ⟨i,hi⟩ := C.covers p
  let c := C.chart i
  have hs : p ∈ c.val.source := C.small_inside i (interior_subset hi)
  let O := c.val.target ∩ c.val.symm ⁻¹' V
  have ho : IsOpen O := c.val.symm.isOpen_inter_preimage hV
  let x : O := ⟨c.val p,c.val.map_source hs,show c.val.symm (c.val p) ∈ V by rwa [c.val.left_inv hs]⟩
  have hx : OnPatch O (localMap X c) := fun z =>
    (hX.1 c).contDiffAt (c.val.open_target.mem_nhds z.property.1)
  have hy : OnPatch O (localMap Y c) := fun z => (hY c _ z.property.1 z.property.2).1
  have he : Paired.IsometricOn O (localMap X c) (localMap Y c) :=
    fun z hz j k => congrFun (congrFun (hY c z hz.1 hz.2).2 j) k
  obtain ⟨B,v,hB,e⟩ := near ho x hx hy he ht (hX.2 i _ ⟨p,interior_subset hi,rfl⟩)
  refine ⟨B,v,hB,?_⟩
  filter_upwards [e.filter_mono ((c.val.continuousAt hs).tendsto),c.val.open_source.eventually_mem hs] with z hz hz'
  change Y (c.val.symm (c.val z)) = B *ᵥ X (c.val.symm (c.val z)) + v at hz
  rwa [c.val.left_inv hz'] at hz

variable [Nonempty M] [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, R n) ∞ M]

theorem generic (hn : 2 ≤ n) (hq : q < slots n) (hp : 0 < q) :
    ∃ U : Set (M → R q), RelativeGeneric n U ∧ ∀ X ∈ U, Rigid n X := by
  obtain ⟨b,S,G,hs,hb,ht⟩ := Paired.certificate hn hq hp
  obtain ⟨C⟩ := Cover.exists_cover n M
  let U := C.admissible b (Expr.weight b) ∩ {X : M → R q | Immersion n X}
  refine ⟨U,⟨fun _ h => h.2,?_,?_⟩,fun _ h => rigid C ht h.1⟩
  · intro X hX
    obtain ⟨w,hw⟩ := C.strong_open _ _ X hX.1
    exact ⟨w,fun Y hY H => ⟨hw Y hY.1 H,hY⟩⟩
  intro X hX w
  obtain ⟨v,hv⟩ := immersion_open C hX
  obtain ⟨u,hu⟩ := refine_windows w v X
  obtain ⟨Y,hY,he⟩ := Curved.Poly.strong_dense C hs hb le_rfl X hX.1 u
  exact ⟨Y,⟨hY,hv _ hY.1 (hu _ he).2⟩,(hu _ he).1⟩

theorem cartan : Cartan76 := by
  intro n q hn hq M _ _ _ _ _ _
  by_cases hp : 0 < q
  · have hn' : 2 ≤ n := by
      by_contra ht
      have : n = 1 := by omega
      simp [this,slots] at hq
      omega
    exact generic hn' hq hp
  obtain rfl : q = 0 := by omega
  refine ⟨{X : M → R 0 | Immersion n X},⟨fun _ h => h,?_,?_⟩,?_⟩
  · intro X hX
    obtain ⟨C⟩ := Cover.exists_cover n M
    exact ⟨C.window 0 (fun _ => 1) (fun _ => one_pos),fun _ h _ => h⟩
  · intro X hX w
    exact ⟨X,hX,fun j _ _ => by simpa using w.pos j⟩
  · intro X _ V _ Y _ p _
    exact ⟨1,0,by simp,Eventually.of_forall fun _ => Subsingleton.elim _ _⟩

end Gromov.Rigidity
end
