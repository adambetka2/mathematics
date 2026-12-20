module
public import wave3.differential_waring.coefficients
public import wave3.differential_waring.cost
@[expose] public section
noncomputable section
namespace Wave3.Waring
open HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.Waring.Exact Wave3.Global Wave3.Formal Gromov.Targets Matrix
open scoped Manifold ContDiff
open Set Filter Topology
variable {n p m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
variable [IsManifold 𝓘(ℝ,R n) ∞ M]
local notation "I" => 𝓘(ℝ,R n)

variable [T2Space M] [SecondCountableTopology M]

omit [IsManifold 𝓘(ℝ,R n) ∞ M] [T2Space M] [SecondCountableTopology M] in
lemma assemble {q : ℕ} {a : Fin m → TM I M → ℝ}
    (h : ∀ i, Decomposes p q (a i)) {g : TM I M → ℝ}
    (he : ∀ w, (∑ i, a i w) = g w) : Decomposes p (q*m) g := by
  choose F hF e using h
  let r : Fin q × Fin m ≃ Fin (q*m) := finProdFinEquiv
  refine ⟨fun i => F (r.symm i).2 (r.symm i).1,fun i => hF _ _,fun w => ?_⟩
  rw [← Equiv.sum_comp r]
  simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type_right,e,he]

theorem compact_of_spans [CompactSpace M] (hn : 0 < n) (hp : 2 ≤ p) (ho : Odd p)
    {z : Fin (symDim n p + n) → M → ℝ} (hz : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (z i))
    (hs : Spans (n := n) p z) : CompactBound (n := n) p M := by
  intro g hg
  obtain ⟨c,hc,he⟩ := coefficients hn hp hz hs hg
  exact assemble (a := fun i w => c i w.1 * d I (z i) w ^ p)
    (fun i => compact_cost hp ho (hz i) (hc i)) he

theorem general_of_spans (hn : 0 < n) (hp : 2 ≤ p) (ho : Odd p)
    {z : Fin (symDim n p + n) → M → ℝ} (hz : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (z i))
    (hs : Spans (n := n) p z) :
    ∀ g : TM I M → ℝ, Tensor I p g → Decomposes p (2*p*(symDim n p+n)) g := by
  intro g hg
  obtain ⟨c,hc,he⟩ := coefficients hn hp hz hs hg
  exact assemble (a := fun i w => c i w.1 * d I (z i) w ^ p)
    (fun i => general_cost hp ho (hz i) (hc i)) he
end Wave3.Waring
