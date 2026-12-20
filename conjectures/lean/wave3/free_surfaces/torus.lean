module
public import wave3.free_surfaces.connected
public import wave3.higher_freeness.low

@[expose] public section
noncomputable section
namespace Wave3.FreeSurfaces
open scoped ContDiff Manifold
open Filter Topology Set Module
variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
local notation "I" => 𝓘(ℝ,Plane)

open Real

abbrev Torus := Quot (fun z w : Plane => w = (z.1+2*π,z.2) ∨ w = (z.1,z.2+2*π))
def tor (z : Plane) : Torus := Quot.mk _ z

/-- Local coordinates lifting a map to the standard flat torus. -/
def Toric (M : Type) [TopologicalSpace M] [ChartedSpace Plane M] : Prop :=
  ∃ q : M → Torus, ∀ x : M, ∃ c : Chart M,
    c ∈ IsManifold.maximalAtlas 𝓘(ℝ,Plane) ∞ M ∧ x ∈ c.source ∧
    q ∘ c.symm =ᶠ[𝓝 (c x)] tor

namespace Flat
open HigherFreeness HigherFreeness.Low

def family (z : Plane) : V := fun i => row data2 i z

lemma sm : ContDiff ℝ ∞ family := contDiff_pi.mpr fun i => (row_ok data2 i).smooth

lemma smoothD {F : Plane → V} (hf : ContDiff ℝ ∞ F) (u : Plane) :
    ContDiff ℝ ∞ (D u F) := contDiff_iff_contDiffAt.mpr fun _ => D_smooth hf.contDiffAt u

lemma dx {F : Plane → V} (hf : ContDiff ℝ ∞ F) (z : Plane) (i : Fin 5) :
    D (1,0) F z i = deriv (fun u => F (u,z.2) i) z.1 := by
  have he := ((hf.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.1
    ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2)))
  exact (hasDerivAt_pi.mp he i).deriv.symm

lemma dy {F : Plane → V} (hf : ContDiff ℝ ∞ F) (z : Plane) (i : Fin 5) :
    D (0,1) F z i = deriv (fun u => F (z.1,u) i) z.2 := by
  have he := ((hf.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.2
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2)))
  exact (hasDerivAt_pi.mp he i).deriv.symm

lemma regular (z : Plane) : Regular family z := by
  refine ⟨sm.contDiffAt,?_⟩
  have he : frame family z = (A data2 z.1 z.2).transpose := by
    ext i j
    fin_cases i
    · change D (1,0) family z j = jet (row data2 j) 1 0 z.1 z.2
      simp only [dx sm,jet,iteratedDeriv_zero,iteratedDeriv_one]; rfl
    · change D (0,1) family z j = jet (row data2 j) 0 1 z.1 z.2
      simp only [dy sm,jet,iteratedDeriv_zero,iteratedDeriv_one]; rfl
    · change D (1,0) (D (1,0) family) z j = jet (row data2 j) 2 0 z.1 z.2
      simp only [dx (smoothD sm _),dx sm,jet,iteratedDeriv_succ,iteratedDeriv_zero]; rfl
    · change D (1,0) (D (0,1) family) z j = jet (row data2 j) 1 1 z.1 z.2
      simp only [dx (smoothD sm _),dy sm,jet,iteratedDeriv_one]; rfl
    · change D (0,1) (D (0,1) family) z j = jet (row data2 j) 0 2 z.1 z.2
      simp only [dy (smoothD sm _),dy sm,jet,iteratedDeriv_succ,iteratedDeriv_zero]; rfl
  rw [he,Matrix.det_transpose]
  exact nonsingular data2 pairs2 det2 _ _

def lift : Torus → V := Quot.lift family (by
  intro z w hw
  ext i
  rcases hw with rfl|rfl
  · exact ((row_ok data2 i).periodX _ _).symm
  · exact ((row_ok data2 i).periodY _ _).symm)

end Flat

theorem torus_free (h : Toric M) : ∃ f : M → V, Free f := by
  obtain ⟨q,hq⟩ := h
  refine ⟨Flat.lift ∘ q,free_of_charts fun x => ?_⟩
  obtain ⟨c,hc,hx,he⟩ := hq x
  refine ⟨c,hc,hx,(Flat.regular _).congr ?_⟩
  exact he.fun_comp Flat.lift
end Wave3.FreeSurfaces
