module

public import gromov.freedom.splitting

@[expose] public section

/-! The local rate of compactly supported infinitesimal freedom from any simultaneous differential inverse. -/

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
variable [IsManifold 𝓘(ℝ,R n) ∞ M] [IsManifold 𝓘(ℝ,R q) ∞ N]
variable [T2Space M] [SecondCountableTopology M]

lemma remainder (hh : SmoothTensor h) (hf : Curved.Smooth n q f)
    (p : Curved.domain f c d) (hd : IsClosed D) (hi : c.val.symm p.val ∈ interior D)
    {A} (ha : Realizer h f p A) {z} (hz : Holonomic (calculus p) z) (k : ℕ) :
    ∃ y, cut k (z p) - cut k (A p y) ∈ space h D p k := by
  obtain ⟨V,hv,hv0,he⟩ := localize hf p hi hz
  let g := strain (n := n) h f V
  obtain ⟨Y,hy,hy',ho⟩ := ha g (strain_tensor hh hf hv)
  have hy0 := ho D hd (strain_off hf hd hv0)
  have hs := split hh hf hv hy
  have hvy : Agree f (V - Y) 0 Dᶜ := by
    intro e y ho he
    simp [Pi.sub_apply,hv0 e y ho he,hy0 e y ho he,sub_self]
  refine ⟨readTensor p (g c) p,Submodule.subset_span
    (show ∃ Z, Solves h f (0 : Tensors n M) Z univ ∧ Agree f Z 0 Dᶜ ∧
      cut k (z p) - cut k (A p (readTensor p (g c) p)) =
        cut k (readField p (Z d ∘ c.val.symm) p) from ⟨V-Y,hs,hvy,?_⟩)⟩
  have hO := dom_open hf c d
  have hv' : OnPatch (Curved.domain f c d) (V d ∘ c.val.symm) := fun x => regular hf hv x.property
  have hw : OnPatch (Curved.domain f c d) (Y d ∘ c.val.symm) := fun x => regular hf hy.along x.property
  have ht : OnPatch (Curved.domain f c d) ((V-Y) d ∘ c.val.symm) :=
    fun x => regular hf hs.along x.property
  rw [← he,← hy',← map_sub]
  apply congrArg (cut k)
  apply local_eq hO (difference (read_hol hO p hv') (read_hol hO p hw)) (read_hol hO p ht)
  intro r
  apply Eventually.of_forall
  intro x
  change readField p (V d ∘ c.val.symm) _ r 0 - readField p (Y d ∘ c.val.symm) _ r 0 =
    readField p ((V-Y) d ∘ c.val.symm) _ r 0
  rw [read_val hO p hv',read_val hO p hw,read_val hO p ht]
  rfl

theorem lower (inv : Inverts n h U) (hh : SmoothTensor h) (hf : Curved.Smooth n q f)
    (hu : f ∈ U) (p : Curved.domain f c d) :
    ∃ b : ℕ, ∀ D : Set M, IsClosed D → c.val.symm p.val ∈ interior D →
      ∀ k : ℕ, q * k^n ≤ modes h D p k + slots n * (k+b)^n := by
  obtain ⟨A,hA,ha⟩ := realize inv hf hu p
  obtain ⟨b,hb⟩ := hA.finite
  refine ⟨b,fun D hd hi k => ?_⟩
  suffices hh : Fintype.card (Fin q) * k^n ≤ Module.finrank ℝ (space h D p k) +
      Fintype.card (SymSlot n) * (k+b)^n by
    simpa only [modes,Fintype.card_fin,symSlot_card] using hh
  apply count hb p
  intro r a
  obtain ⟨z,hz,u,hu',he⟩ := spike_test (frame (dom_open hf c d) p) p r (coord a)
  obtain ⟨y,hy⟩ := remainder hh hf p hd hi ha hz k
  refine ⟨u⁻¹ • y,?_⟩
  rw [he,map_smul] at hy
  apply ((space h D p k).smul_mem_iff hu').mp
  rw [map_smul,map_smul,smul_sub,smul_inv_smul₀ hu']
  exact hy

end Gromov.Freedom
end
