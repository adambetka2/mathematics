module

public import gromov.curved.surface_dense

@[expose] public section

/-! Evaluate the adjoint program on the normalized coefficients. The output is a list of four prescribed moments. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Surface.ChartRing

open Gromov.Jets Gromov.Universal Gromov.Curved.FreeMap

variable {Ω : Region} {ι κ : Type} [Fintype ι] [Fintype κ] {z : Seq}
    {K : Param} {a : ι → Key} {g : Param → (ι → ℝ) → ℝ}

open Gromov.Jets.RealChart

variable {O : Set (R 2)} {o : O} {p : Pair} {X : Fields o 4} {hO : IsOpen O} {k : ℕ}

variable {F : R 2 → R 4} {g : R 2 → Mat 2} {m : R 4 → Mat 4} {y : Source}

def factor (s : SymSlot 2) : ℝ := if s = Sym2.mk 0 1 then 1 else 1/2

def rhs (hO : IsOpen O) (o : O) (hg : OnPatch O g) : Input o :=
  fun s => factor s • inputs hO o hg s

def tensors : Expr.Data 2 Datum := fun s l => factor s • tensorData bound s l

lemma tensor_spec (hO : IsOpen O) (o x : O) (hg : OnPatch O g) :
    Expr.ReadsData bound (rhs hO o hg) x tensors (jet bound g x.val) := by
  intro t l hl
  have hh := tensor_reads hO o x hg bound t l hl
  rw [← sequenceL_apply hO,rhs,map_smul]
  rw [← sequenceL_apply hO] at hh
  exact congrArg (factor t * ·) hh

lemma rhs_eq (hO : IsOpen O) (o x : O) (hg : OnPatch O g) (hs : SymmetricOn O g) (i j : Fin 2) :
    (rhs hO o hg (Sym2.mk i j)).val x = factor (Sym2.mk i j) * g x.val i j := by
  let s := Sym2.mk i j
  change factor s * g x.val s.out.1 s.out.2 = _
  rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s) with ⟨e,d⟩ | ⟨e,d⟩
  · rw [e,d]
  · rw [e,d,hs _ x.property j i]

def take4 (i : Fin 4) : Fin 12 := ⟨i.val,by omega⟩

def prescribed (p : Pair) (K : Param) (y : Source) : Datum →L[ℝ] R 4 :=
  ContinuousLinearMap.pi fun i => Expr.component (scheme p).Y (scheme p).b
    (take4 i) (readAt p K y) tensors

lemma smooth_prescribed (hy : y ∈ good p K) :
    ContDiffAt ℝ ∞ (prescribed p K) y := by
  let L : (Fin 4 → Datum →L[ℝ] ℝ) ≃L[ℝ] (Datum →L[ℝ] R 4) := ContinuousLinearMap.piEquivL ℝ Datum (fun _ : Fin 4 => ℝ)
  let c := fun w i => Expr.component (scheme p).Y (scheme p).b
    (take4 i) (readAt p K w) tensors
  have hc : ContDiffAt ℝ ∞ c y := contDiffAt_pi.mpr fun i =>
    Expr.component_smooth (z := readAt p K) (H := fun _ => tensors) (read_smooth hy.1 K)
      (fun _ _ => contDiffAt_const) _ _ hy.2 _
  have hl : ContDiff ℝ ∞ (fun w : Fin 4 → Datum →L[ℝ] ℝ => L w) :=
    ContinuousLinearEquiv.contDiff (𝕜 := ℝ) (E := Fin 4 → Datum →L[ℝ] ℝ) (F := Datum →L[ℝ] R 4) L
  exact hl.contDiffAt.comp (f := c) y hc

def lower (p : Pair) (K : Param) (y : Source) : Datum →L[ℝ] R 4 :=
  (FreeMap.solve (base p (packet y))).comp (prescribed p K y)

lemma smooth_lower (hy : y ∈ good p K) : ContDiffAt ℝ ∞ (lower p K) y :=
  ((solve_smooth hy.1).comp (f := base p ∘ packet) y
    ((smooth_base p).comp packet_smooth).contDiffAt).clm_comp (smooth_prescribed hy)

def solution (p : Pair) (K : Param) (F : R 2 → R 4) (g : R 2 → Mat 2) (x : R 2) :=
  lower p K (jet bound F x) (jet bound g x)

lemma smooth_solution (hf : OnPatch O F) (ht : Whitney.Meets (good p K) F O) (hg : OnPatch O g) :
    OnPatch O (solution p K F g) :=
  fun x => ((smooth_lower (ht _ x.property)).comp (f := jet bound F) x.val
    (jet_smooth (hf x) bound)).clm_apply (jet_smooth (hg x) bound)

lemma on_patch (hO : IsOpen O) (o : O) (hf : OnPatch O F) (ht : Whitney.Meets (good p K) F O) :
    Inside (region p) hO (fields hO o hf) := by
  intro x
  change twoJet _ ∈ active p
  rw [← (same_jet hO o x hf bound).block_eq (by have := three; omega)]
  exact (ht x.val x.property).1

lemma clear (hO : IsOpen O) (o : O) (hf : OnPatch O F) (ht : Whitney.Meets (good p K) F O) :
    Clear (scheme p).b (coefficients (on_patch hO o hf ht) K) := by
  intro x
  rw [← trace_poly,← test_eq (y := jet bound F x.val) _ _ (same_jet hO o x hf bound)]
  exact (ht x.val x.property).2

theorem solve_system (hO : IsOpen O) (o : O) (hf : OnPatch O F) (ht : Whitney.Meets (good p K) F O)
    (hg : OnPatch O g) :
    ∃ V : Fields o 12, (∀ j, operation
      (Expr.fieldModel hO (coefficients (on_patch hO o hf ht) K)) j V = rhs hO o hg (Surface.slot j)) ∧
      ∀ x : O, prescribed p K (jet bound F x.val) (jet bound g x.val) =
        fun i => (V (take4 i)).val x := by
  let h := on_patch hO o hf ht
  let Z := coefficients h K
  let M := Expr.fieldModel hO Z
  obtain ⟨c,hc⟩ := RealChart.reciprocal hO (underlying Z) (fun r => (Z r).property)
    (scheme p).b (clear hO o hf ht)
  refine ⟨Plan.solve M (scheme p).Y c (rhs hO o hg),Surface.solve M (scheme p).correct c hc _,?_⟩
  intro x
  funext i
  have hr := letters_read h K x ((enabled_iff p _).mp (ht _ x.property).1) (same_jet hO o x hf bound)
  have he : Expr.Reads (budget p) Z x (readAt p K (jet bound F x.val)) := hr
  have hh : Expr.ReadsData (budget p) (rhs hO o hg) x tensors (jet bound g x.val) :=
    fun t l hl => tensor_spec hO o x hg t l (hl.trans (budget_le p))
  exact Expr.apply_component hO he hh _ _ le_rfl c hc _

end Gromov.Curved.Surface.ChartRing
end
