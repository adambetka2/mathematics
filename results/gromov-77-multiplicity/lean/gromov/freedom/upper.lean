module

public import gromov.freedom.operator
public import gromov.freedom.lower

@[expose] public section

/-! Every independent tensor derivative imposes a constraint one layer above it. This direction needs solvability alone. -/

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
open Module

def Onto (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (h : Tensors q N) (f : M → N) : Prop :=
  ∀ g : Tensors n M, SmoothTensor g → ∃ V, Solves h f g V univ

lemma onto (inv : Inverts n h U) (hf : Curved.Smooth n q f) (hu : f ∈ U) : Onto n h f := by
  obtain ⟨_,_,_,_,_,_,hr⟩ := inv
  intro g hg
  obtain ⟨V,hv,h⟩ := hr f hu g hg
  exact ⟨V,fun c d x hx _ => ⟨regular hf hv hx,(h c d x hx).1⟩,fun a e y _ => hv.2 a e y⟩

abbrev eqs (p : Curved.domain f c d) (L : Op n (Curved.domain f c d) (Fin q) (SymSlot n) ℝ)
    (k : ℕ) : ArrayAt n (k+1) (Fin q) →ₗ[ℝ] ArrayAt n k (SymSlot n) :=
  (cut k).comp ((L p).comp extend)

variable {p : Curved.domain f c d} {L : Op n (Curved.domain f c d) (Fin q) (SymSlot n) ℝ}

lemma test (hf : Curved.Smooth n q f) (hl : Differentiates p (h d) (inCharts f c d) L)
    (hv : Solves h f g V univ) (hg : SmoothTensor g) (k : ℕ) :
    eqs p L k (cut (k+1) (readField p (V d ∘ c.val.symm) p)) = cut k (readTensor p (g c) p) := by
  have he : OnPatch (Curved.domain f c d) (V d ∘ c.val.symm) := fun x => regular hf hv.along x.property
  exact (reads hl.first p _ k).trans (congrArg (cut k)
    (hl.act (dom_open hf c d) he (g c) (fun x => (reg_tensor hg x.property.1).atPt)
      (fun x hx => (hv.1 c d x hx trivial).2)))

lemma inside (hf : Curved.Smooth n q f) (hl : Differentiates p (h d) (inCharts f c d) L)
    (D : Set M) (k : ℕ) : space h D p (k+1) ≤ LinearMap.ker (eqs p L k) := by
  refine Submodule.span_le.mpr ?_
  rintro w ⟨V,hv,_,rfl⟩
  have ht := hl.regular.holonomic (read_hol (dom_open hf c d) p
    (V := V d ∘ c.val.symm) fun x => regular hf hv.along x.property)
  have he : ∀ x s, L x (readField p (V d ∘ c.val.symm) x) s 0 = 0 := by
    intro x s
    have hO := dom_open hf c d
    have hy : OnPatch (Curved.domain f c d) (V d ∘ c.val.symm) := fun y => regular hf hv.along y.property
    have h0 := funext (read_val hO p hy x)
    rw [hl.value,applyJet,h0,read_deriv hO p x hy,read_deriv hO p x hy]
    exact congrFun (congrFun (hv.1 c d x.val x.property trivial).2 s.out.1) s.out.2
  apply LinearMap.mem_ker.mpr
  exact (reads hl.first p _ k).trans ((congrArg (cut k) (ht.zero he p)).trans (map_zero _))

variable [IsManifold 𝓘(ℝ,R n) ∞ M] [T2Space M] [SecondCountableTopology M]

lemma full (hf : Curved.Smooth n q f) (hl : Differentiates p (h d) (inCharts f c d) L)
    (hs : Onto n h f) (k : ℕ) : LinearMap.range (eqs p L k) = ⊤ := by
  have hO := dom_open hf c d
  apply basis
  intro s a
  obtain ⟨z,hz,u,hu,he⟩ := spike_test (frame hO p) p s (coord a)
  obtain ⟨g,hg,hg'⟩ := prescribe (c := c) hO (fun _ hx => hx.1) p hz
  obtain ⟨V,hv⟩ := hs g hg
  apply ((LinearMap.range (eqs p L k)).smul_mem_iff hu).mp
  refine ⟨_,(test hf hl hv hg k).trans ?_⟩
  rw [hg',he,map_smul]

theorem upper (hs : Onto n h f) (hh : SmoothTensor h) (hf : Curved.Smooth n q f)
    (p : Curved.domain f c d) (D : Set M) (k : ℕ) :
    slots n * k^n + modes h D p (k+1) ≤ q * (k+1)^n := by
  obtain ⟨L,hl⟩ := differential (dom_open hf c d) p (X := inCharts f c d) (m := h d)
    (fun x => (reg hf x.property).atPt) (fun x => (reg_tensor hh (d.val.map_source x.property.2)).atPt)
  have he := (eqs p L k).finrank_range_add_finrank_ker
  have hb := (Nat.add_le_add_left (Submodule.finrank_mono (inside hf hl D k))
    (finrank ℝ (LinearMap.range (eqs p L k)))).trans_eq he
  rw [full hf hl hs,finrank_top] at hb
  simpa only [modes,ArrayAt,finrank_fintype_fun_eq_card,Fintype.card_prod,Jets.Box,Fintype.card_fun,
    Fintype.card_fin,symSlot_card] using hb

end Gromov.Freedom
end
