module

public import gromov.freedom.germ

@[expose] public section

/-! Localize arbitrary holonomic data and transport the vector by the target transition law. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Freedom

open scoped ContDiff Manifold
open Filter Topology Set Targets Jets Jets.RealChart
open Curved Curved.Atlas Bendings.Ambient
variable {n q : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    {f : M → N} {U : Set (M → N)} {h : Tensors q N} {g : Tensors n M}
    {V Y : Chart q N → M → R q} {D : Set M}
    {c : Chart n M} {d : Chart q N}

def supported (f : M → N) (c : Chart n M) (d : Chart q N) (χ : M → ℝ)
    (A : R n → R q) (e : Chart q N) (y : M) : R q :=
  χ y • fderiv ℝ (changeCoord d e) (d.val (f y)) (A (c.val y))

lemma identity_coord {y : N} (hy : y ∈ d.val.source) (v : R q) :
    fderiv ℝ (changeCoord d d) (d.val y) v = v := by
  have he : changeCoord d d =ᶠ[𝓝 (d.val y)] id := by
    filter_upwards [d.val.open_target.eventually_mem (d.val.map_source hy)] with x hx
    exact d.val.right_inv hx
  rw [he.fderiv_eq,fderiv_id]
  rfl

variable [IsManifold 𝓘(ℝ,R n) ∞ M] [IsManifold 𝓘(ℝ,R q) ∞ N]

lemma support_along (hf : Curved.Smooth n q f) {χ : M → ℝ} (hχ : SmoothScalar n χ)
    (hd : IsClosed D) (hi : D ⊆ c.val.source ∩ f ⁻¹' d.val.source)
    (hz : ∀ y ∉ D, χ y = 0) {A : R n → R q} (ha : OnPatch (Curved.domain f c d) A) :
    Along f (supported f c d χ A) n := by
  constructor
  · intro a e x hx
    by_cases h : a.val.symm x ∈ D
    · obtain ⟨hc,ht⟩ := hi h
      have hd' : x ∈ Curved.domain f a d := ⟨hx.1,ht⟩
      have hφ := (change_smooth (to_target hd' hx.2)).fderiv_right (m := ∞) (by simp)
      have hτ : x ∈ overlap a c := ⟨hx.1,hc⟩
      have hv := (ha ⟨_,at_dom hc ht⟩).comp (f := changeCoord a c) x (change_smooth hτ)
      have hw := (hφ.comp (f := inCharts f a d) x (reg hf hd').atPt).clm_apply hv
      exact ((hχ a ⟨x,hx.1⟩).fun_smul hw).contDiffWithinAt
    apply ContDiffAt.contDiffWithinAt
    apply (contDiffAt_const (c := (0 : R q))).congr_of_eventuallyEq
    filter_upwards [(a.val.symm.continuousAt hx.1).eventually
        (hd.isOpen_compl.eventually_mem h)] with y hy
    simp [supported,hz _ hy]
  intro a e y ha' he
  by_cases h : y ∈ D
  · simp only [supported,map_smul,changeCoord]
    exact congrArg (χ y • ·) (cocycle (hi h).2 ha' he _)
  simp [supported,hz y h]

variable [T2Space M] [SecondCountableTopology M]

theorem localize (hf : Curved.Smooth n q f) (p : Curved.domain f c d)
    (hi : c.val.symm p.val ∈ interior D)
    {z : Curved.domain f c d → Jet n (Fin q) ℝ} (hz : Holonomic (calculus p) z) :
    ∃ V, Along f V n ∧ Agree f V 0 Dᶜ ∧ readField p (V d ∘ c.val.symm) p = z p := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  let O := interior D ∩ (c.val.source ∩ f ⁻¹' d.val.source)
  have ho : IsOpen O := isOpen_interior.inter
    (c.val.open_source.inter (d.val.open_source.preimage hf.1))
  have hp : c.val.symm p.val ∈ O := ⟨hi,c.val.map_target p.property.1,p.property.2⟩
  obtain ⟨L,hL,hpl,hlo⟩ := exists_compact_between isCompact_singleton ho (singleton_subset_iff.mpr hp)
  obtain ⟨χ,hχ,h₀,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ,R n) (n := ⊤) isClosed_singleton hpl
  let A : R n → R q := fun x r => z (retract p x) r 0
  have ha : OnPatch (Curved.domain f c d) A := fun x =>
    contDiffAt_pi.mpr fun r => hz.regular r 0 x
  let V := supported f c d χ A
  have hv : Along f V n := support_along hf (scalar_of_smooth χ.contMDiff) hL.isClosed
    (fun _ h => (hlo h).2) h₀ ha
  have hd := dom_open hf c d
  have hw : OnPatch (Curved.domain f c d) (V d ∘ c.val.symm) := fun x => regular hf hv x.property
  refine ⟨V,hv,?_,local_eq hd (read_hol hd p hw) hz ?_⟩
  · intro e y hy _
    have hl : y ∉ L := fun hl => hy (interior_subset (hlo hl).1)
    simp [V,supported,h₀ y hl]
  intro r
  have h1 := singleton_subset_iff.mp (subset_interior_iff_mem_nhdsSet.mpr hχ)
  filter_upwards [hd.eventually_mem p.property,(c.val.symm.continuousAt p.property.1).eventually
    (isOpen_interior.eventually_mem h1)] with x hx hx'
  rw [read_val hd p hw,show (retract p x).val = x by simp [retract,hx]]
  have h2 : χ (c.val.symm x) = 1 := interior_subset hx'
  simp only [Function.comp_apply,V,supported,h2,one_smul,c.val.right_inv hx.1,identity_coord hx.2]
  rfl

end Gromov.Freedom
end
