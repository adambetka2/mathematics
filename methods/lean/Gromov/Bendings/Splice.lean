module

public import Gromov.Bendings.Repair
public import Gromov.Curved.GradedThree

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Bendings.Ambient
open scoped ContDiff Manifold
open Filter Topology Set Targets Curved Curved.Atlas

variable {n q : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    {f : M → N} {U : Set (M → N)} {h : Tensors q N} {g : Tensors n M}
    {V Y Z : Chart q N → M → R q} {O D : Set M}

def blend (χ : M → ℝ) (V Y : Chart q N → M → R q) (d : Chart q N) (z : M) : R q :=
  Y d z + χ z • (V d z - Y d z)

omit [TopologicalSpace M] in
lemma blend_off {χ : M → ℝ} (hz : ∀ z ∉ D, χ z = 0) :
    Agree f (blend χ V Y) Y Dᶜ := fun d p hp _ => by simp [blend,hz p hp]

lemma blend_along (hf : Curved.Smooth n q f) (hv : Solves h f g V O) (hy : Along f Y n)
    {χ : M → ℝ} (hχ : SmoothScalar n χ) (hd : IsClosed D) (hi : D ⊆ O)
    (hz : ∀ z ∉ D, χ z = 0) : Along f (blend χ V Y) n := by
  constructor
  · intro c d x hx
    have hs := regular hf hy hx
    by_cases hz' : c.val.symm x ∈ D
    · have h₁ := (hv.1 c d _ hx (hi hz')).1
      exact (hs.add ((hχ c ⟨x,hx.1⟩).fun_smul (h₁.sub hs))).contDiffWithinAt
    apply ContDiffAt.contDiffWithinAt
    apply hs.congr_of_eventuallyEq
    filter_upwards [(c.val.symm.continuousAt hx.1).eventually
      (hd.isOpen_compl.eventually_mem hz')] with y hy'
    simp [blend,hz _ hy']
  intro d e p hd' he
  by_cases hp : p ∈ D
  · simp only [blend,hv.2 d e p (hi hp) hd' he,hy.2 d e p hd' he,changeCoord,
      map_add,map_smul,map_sub]
  simp [blend,hz p hp,hy.2 d e p hd' he]

variable [T2Space M] [SecondCountableTopology M]
    [IsManifold 𝓘(ℝ,R n) ∞ M] [IsManifold 𝓘(ℝ,R q) ∞ N]

theorem splice (inv : Inverts n h U) (hh : SmoothTensor h) (hf : Curved.Smooth n q f)
    (hu : f ∈ U) : Splice n h f := by
  intro O ho K hk hi
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  obtain ⟨D,hd,hkd,hdo⟩ := exists_compact_between hk ho hi
  obtain ⟨χ,hχ,h₀,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ,R n) (n := ⊤) hk.isClosed hkd
  let W := interior D ∩ interior {z | χ z = 1}
  have hw : IsOpen W := isOpen_interior.inter isOpen_interior
  have hwk : K ⊆ W := subset_inter hkd (subset_interior_iff_mem_nhdsSet.mpr hχ)
  have hwd : W ⊆ D := inter_subset_left.trans interior_subset
  refine ⟨W,D,hw,hwk,hwd,hd,hdo,?_⟩
  intro g hg V Y hv hy
  let B := blend χ V Y
  have hb : Along f B n := blend_along hf hv hy.along
    (scalar_of_smooth χ.contMDiff) hd.isClosed hdo h₀
  have inside : Agree f B V W := by
    intro d p hp _
    have he : χ p = 1 := interior_subset hp.2
    simp [B,blend,he]
  have outside : Agree f B Y Dᶜ := blend_off h₀
  obtain ⟨Z,hz,he⟩ := repair inv hh hf hu hg hb
  have i := he W hw (hv.replace hf hw (hwd.trans hdo) inside)
  have o := he Dᶜ hd.isClosed.isOpen_compl
    (hy.replace hf hd.isClosed.isOpen_compl (subset_univ _) outside)
  exact ⟨Z,hz,fun d p hp ht => (i d p hp ht).trans (inside d p hp ht),
    fun d p hp ht => (o d p hp ht).trans (outside d p hp ht)⟩

variable [Nonempty M] [Nonempty N] [T2Space N] [SecondCountableTopology N]

theorem of_case42 (hc : Case42 n q) (hh : PseudoMetric h) :
    ∃ U : Set (M → N), Generic n q U ∧ Inverts n h U ∧ ∀ f ∈ U, Splice n h f := by
  obtain ⟨U,hu,hi⟩ := hc M N h hh
  exact ⟨U,hu,hi,fun f hf => splice hi hh.1 (hu.1 f hf) hf⟩

theorem known_range (hn : 0 < n) (hq : slots n < q)
    (hr : n ≤ 3 ∨ n + slots n ≤ q + 2) (hh : PseudoMetric h) :
    ∃ U : Set (M → N), Generic n q U ∧ Inverts n h U ∧ ∀ f ∈ U, Splice n h f :=
  of_case42 (Conormal.range42 hn hq hr) hh

end Gromov.Bendings.Ambient
end
