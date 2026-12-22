module

public import Gromov.Curved.Reorder.Range
public import Gromov.Unification.Threshold

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Unification
open Gromov.Jets
open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets Matrix

variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]

open Curved Compare Jets.RealChart

def identityMetric (q : ℕ) : Tensors q (R q) := fun _ _ i j => if i = j then 1 else 0

lemma identity_contract (z u v : R q) :
    contract (identityMetric q (std q) z) u v = ∑ r, u r * v r := by
  simp [contract,identityMetric,ite_mul]

lemma identity_ok : PseudoMetric (identityMetric q) := by
  refine ⟨⟨fun _ => contDiffOn_const,?_,?_⟩,?_⟩
  · intro _ _ _ a b
    simp [identityMetric,eq_comm]
  · intro c d y _ _ a b
    rw [only c,only d]
    simp only [jac_id]
    simp [identityMetric,mul_ite]
  · intro d y _ u hu
    funext a
    have hz : contract (identityMetric q (std q) y) u (basisVector a) = 0 := hu _
    rw [identity_contract] at hz
    simpa [basisVector,Pi.single_apply] using hz

lemma identity_change (X V : R n → R q) (x : R n) (i j : Fin n) :
    Curved.change (identityMetric q (std q)) X V x i j = variation X V x i j := by
  have hd : fderiv ℝ (identityMetric q (std q)) (X x) = 0 := by
    change fderiv ℝ (Function.const (R q) (identityMetric q (std q) 0)) (X x) = 0
    rw [fderiv_const]; rfl
  unfold Curved.change
  dsimp only
  rw [hd,show (0 : R q →L[ℝ] Mat q) (V x) = 0 from rfl,identity_contract,identity_contract]
  have hz (u v : R q) : contract 0 u v = 0 := by simp [contract]
  rw [hz,zero_add,Targets.variation,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem identity_necessary (hn : 0 < n)
    (h : ∃ U : Set (R n → R q), Curved.Generic n q U ∧ Curved.Inverts n (identityMetric q) U) :
    slots n < q := by
  obtain ⟨U,hU,a,b,Ω,r,hr,hΩ,H⟩ := h
  obtain ⟨C⟩ := Cover.exists_cover n (R n)
  obtain ⟨X,hX,_⟩ := hU.2.2 (fun _ => 0) (smooth_std.mpr (fun _ => contDiffOn_const))
    (Curved.expand (C.window 0 (fun _ => 1) (fun _ => one_pos)) _)
  have hs : OnPatch univ X := patch_of_map (smooth_std.mp (hU.1 X hX)) (std n)
  let L : R n → Nash.Coef n q b := fun x => r (std n) (std q) (x,jet a X x)
  have hL : OnPatch univ L := by
    intro x
    have hu := (hr (std n) (std q)).2.contDiffAt
      ((hr (std n) (std q)).1.mem_nhds (hΩ X hX (std n) (std q) x.val ⟨trivial,trivial⟩))
    exact hu.comp (f := fun z => (z,jet a X z)) x.val
      (contDiffAt_id.prodMk (jet_smooth (hs x) a))
  refine threshold_of_rule isOpen_univ (center n) hn hs hL ?_
  intro g hg x hx
  obtain ⟨Y,_,he⟩ := H X hX (flat g) (flat_smooth hg)
  have ey : Y (std q) = (fun y => L y (jet b (Compare.matrix (center n) g) y)) :=
    funext fun y => (he (std n) (std q) y ⟨trivial,trivial⟩).2
  rw [← ey]
  funext i j
  rw [← identity_change]
  exact congrFun (congrFun (he (std n) (std q) x ⟨trivial,trivial⟩).1 i) j

theorem necessary42 (hn : 0 < n) (h : Case42 n q) : slots n < q :=
  identity_necessary hn (h (R n) (R q) (identityMetric q) identity_ok)

theorem sharp42 (hn : 0 < n) (h : n ≤ 3 ∨ n + slots n ≤ q+2 ∨ q ≤ slots n) :
    Case42 n q ↔ slots n < q := by
  refine ⟨necessary42 hn,fun hq => ?_⟩
  exact Conormal.range42 hn hq (by omega)

theorem sharp42_slice (hn : 0 < n) (h : n + 2 * slots n < 2 * (q+2) ∨ q ≤ slots n) :
    Case42 n q ↔ slots n < q :=
  ⟨necessary42 hn,fun hq => Conormal.Slice.range42 hn hq (by omega)⟩

theorem sharp42_quadratic (hn : 0 < n) (h : n + 2 * slots n ≤ 2 * (q+2) ∨ q ≤ slots n) :
    Case42 n q ↔ slots n < q :=
  ⟨necessary42 hn,fun hq => Conormal.Quadratic.range42 hn hq (by omega)⟩

theorem sharp42_pencil (hn : 0 < n) (h : n + 2 * slots n ≤ 2 * (q+2) + 1 ∨ q ≤ slots n) :
    Case42 n q ↔ slots n < q :=
  ⟨necessary42 hn,fun hq => Conormal.Pencil.range42 hn hq (by omega)⟩

theorem sharp42_mixed (hn : 0 < n) (h : n + 2 * slots n ≤ 2 * (q+2) + 2 ∨ q ≤ slots n) :
    Case42 n q ↔ slots n < q :=
  ⟨necessary42 hn,fun hq => Conormal.Mixed.range42 hn hq (by omega)⟩

theorem sharp42_many (hn : 0 < n) (h : n ≤ 8 ∨ n ≤ 3 * (q - slots n) + 4 ∨ q ≤ slots n) :
    Case42 n q ↔ slots n < q :=
  ⟨necessary42 hn,fun hq => Conormal.Many.range42 hn hq (by omega)⟩

theorem sharp42_overlap (hn : 0 < n) (h : n ≤ 3 * (q - slots n) + 5 ∨ q ≤ slots n) :
    Case42 n q ↔ slots n < q :=
  ⟨necessary42 hn,fun hq => Conormal.Overlap.range42 hn hq (by omega)⟩

theorem sharp42_layer (hn : 0 < n) (h : n ≤ 9 ∨ n ≤ 3 * (q - slots n) + 5 ∨ q ≤ slots n) :
    Case42 n q ↔ slots n < q :=
  ⟨necessary42 hn,fun hq => Conormal.Layer.range42 hn hq (by omega)⟩

theorem sharp42_reorder (hn : 0 < n) (h : n ≤ 9 ∨ n ≤ 3 * (q - slots n) + 5 ∨
    n ≤ 4 * (q - slots n) + 3 ∧ n < 3 * (q - slots n + 3) ∨ q ≤ slots n) :
    Case42 n q ↔ slots n < q :=
  ⟨necessary42 hn,fun hq => Conormal.Reorder.range42 hn hq (by omega)⟩

theorem exact_remainder : Conjecture42 ↔
    ∀ n q, 0 < n → (Case42 n q ↔ slots n < q) :=
  ⟨fun h n q hn => ⟨necessary42 hn,h n q hn⟩,fun h n q hn => (h n q hn).mpr⟩

end Gromov.Unification
end
