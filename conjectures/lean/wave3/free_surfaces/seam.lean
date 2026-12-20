module
public import wave3.free_surfaces.det
public import wave3.free_surfaces.locality
public import wave3.free_surfaces.embedding
public import Mathlib.Analysis.Calculus.Deriv.Pow
@[expose] public section
noncomputable section
namespace Wave3.FreeSurfaces
open scoped ContDiff Manifold
open Filter Topology Set Module
variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
local notation "I" => 𝓘(ℝ,Plane)


def weights (r : ℝ) : V := ![r,r,r^2,r^2,r^2]
def signs : V := ![1,1,-1,-1,1]
def cylinder (r : ℝ) :=
  scale (weights r) ∘ polar (fun _ => 1) id (fun u => -(u^2)/2)

lemma reflected (r u θ : ℝ) :
    scale signs (cylinder r (u,θ)) = cylinder r (-u,θ) := by
  ext i
  fin_cases i <;> simp [scale,signs,cylinder,weights,polar,orbit]

lemma cylinder_free {r : ℝ} (hr : 0 < r) (x : Plane) : Regular (cylinder r) x := by
  apply Regular.rescale
  · have hc : ContDiff ℝ ∞ (fun u : ℝ => -(u^2)/2) := by fun_prop
    refine ⟨(polar_smooth contDiff_const contDiff_id hc).contDiffAt,?_⟩
    rw [polar_det contDiff_const contDiff_id hc]
    have he : deriv (fun u : ℝ => -(u^2)/2) = fun u => -u := by
      funext u
      erw [(((hasDerivAt_id' u).pow 2).neg.div_const 2).deriv]
      ring
    have hg : deriv (fun u : ℝ => -u) = fun _ => -1 := funext fun u =>
      (hasDerivAt_id' u).neg.deriv
    norm_num [score,scalar,he,hg,deriv_id]
  · intro i
    fin_cases i <;> simp [weights,hr.ne']

/-- In a chart away from the seam the chamber map is locally one of
the original free maps in coordinates. At the seam the two inward
parameters are respectively u and -u. -/
def Joined {L R : Type} (side : M → L ⊕ R) (f : L → V) (g : R → V) (r : ℝ) : Prop :=
  ∀ x : M, ∃ c : Chart M, c ∈ IsManifold.maximalAtlas 𝓘(ℝ,Plane) ∞ M ∧ x ∈ c.source ∧
    ((∃ a : Plane → L, Regular (f ∘ a) (c x) ∧ side ∘ c.symm =ᶠ[𝓝 (c x)] Sum.inl ∘ a) ∨
     (∃ b : Plane → R, Regular (g ∘ b) (c x) ∧ side ∘ c.symm =ᶠ[𝓝 (c x)] Sum.inr ∘ b) ∨
     (∀ᶠ z in 𝓝 (c x), Sum.elim (fun p => f p = cylinder r z)
        (fun p => g p = cylinder r (-z.1,z.2)) (side (c.symm z))))

def join {L R : Type} (side : M → L ⊕ R) (f : L → V) (g : R → V) :=
  Sum.elim f (scale signs ∘ g) ∘ side

theorem glued {L R : Type} {side : M → L ⊕ R} {f : L → V} {g : R → V} {r : ℝ}
    (hr : 0 < r) (h : Joined side f g r) : Free (join side f g) := by
  apply free_of_charts
  intro x
  obtain ⟨c,hc,hx,hlocal⟩ := h x
  refine ⟨c,hc,hx,?_⟩
  rcases hlocal with ⟨a,ha,he⟩ | ⟨b,hb,he⟩ | hs
  · apply ha.congr
    filter_upwards [he] with z hz
    simp only [Function.comp_apply] at hz
    simp [join,hz]
  · apply (hb.rescale signs (by intro i; fin_cases i <;> norm_num [signs])).congr
    filter_upwards [he] with z hz
    simp only [Function.comp_apply] at hz
    simp [join,hz]
  · apply (cylinder_free hr _).congr
    filter_upwards [hs] with z hz
    cases he : side (c.symm z) with
    | inl a => simp [he] at hz; simp [join,he,hz]
    | inr b => simp [he] at hz; simp [join,he,hz,reflected]

theorem joined_embedding [CompactSpace M] [T2Space M] [IsManifold 𝓘(ℝ,Plane) ∞ M]
    {L R : Type} {side : M → L ⊕ R} {f : L → V} {g : R → V} {r : ℝ}
    (hr : 0 < r) (h : Joined side f g r) : ∃ F : M → V, FreeEmbedding F :=
  embed (glued hr h)
end Wave3.FreeSurfaces
