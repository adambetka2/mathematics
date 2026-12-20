module

public import gromov.curved.surface_rule

@[expose] public section

/-! Express the two differentiated moments and all three Hessian pairings using the same four outputs. -/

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

variable {V : Fields o 12}

def first (i : Fin 2) : Fin 4 := ⟨i.val,by omega⟩

def Fits (p : Pair) (K : Param) (F : R 2 → R 4) (g : R 2 → Mat 2) (V : Fields o 12) :=
  ∀ x : O, prescribed p K (jet bound F x.val) (jet bound g x.val) =
    fun i => (V (take4 i)).val x

lemma first_pair (ho : IsOpen O) (hf : OnPatch O F) (ht : Whitney.Meets (good p K) F O)
    (hv : Fits p K F g V) (x : O) (i : Fin 2) :
    Minor.moment F (solution p K F g) i x.val = (V (take4 (first i))).val x := by
  let y := jet bound F x.val
  have he : base p (packet y) (first i) = D i F x.val := by
    unfold y
    rw [packet_on ho o x hf,← first_read ho hf x]
    fin_cases i <;> rfl
  rw [Minor.moment,← he]
  exact (solve_spec (Z := base p (packet y)) (ht _ x.property).1
    (prescribed p K y (jet bound g x.val)) (first i)).trans (congrFun (hv x) _)

lemma first_rate (ho : IsOpen O) (hf : OnPatch O F) (ht : Whitney.Meets (good p K) F O)
    (hv : Fits p K F g V) (x : O) (i j : Fin 2) :
    fderiv ℝ (Minor.moment F (solution p K F g) i) x.val (basisVector j) =
    partialD o j (V (take4 (first i))).val x := by
  have he : (fun y => (V (take4 (first i))).val (retract o y)) =ᶠ[𝓝 x.val]
      Minor.moment F (solution p K F g) i := by
    filter_upwards [ho.eventually_mem x.property] with y hy
    simpa only [retract,dite_eq_left hy] using (first_pair ho hf ht hv ⟨y,hy⟩ i).symm
  rw [partialD,he.fderiv_eq]
  rfl

lemma entries_eq (ho : IsOpen O) (hf : OnPatch O F) (ht : Whitney.Meets (good p K) F O)
    (o x : O) (i : Fin 4) (j : Fin 3) :
    ((Expr.fieldModel ho (coefficients (on_patch ho o hf ht) K)).ev (row i j)).val x =
      entry p K i j (packet (jet bound F x.val)) := by
  rw [Expr.field_eval,← trace_poly,row]
  simp only [η,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,MvPolynomial.aeval_X,
    letter_zero,profile_coord]
  rw [packet_on ho o x hf,present ho o x hf]
  rfl

lemma expansion (p : Pair) (K : Param) (Z : Box) (j : Fin 3) (v : R 4) :
    weight j * dot (FreeMap.frame K.val Z (.inr (Surface.slot j)))
      (FreeMap.solve (base p Z) v) = ∑ i, entry p K i j Z * v i := by
  conv_lhs => arg 2; arg 2; arg 2; rw [← expand_basis v]
  rw [map_sum,Minor.dot_finite,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,Curve.dot_smul,entry]; ring

lemma second_pair (ho : IsOpen O) (hf : OnPatch O F) (ht : Whitney.Meets (good p K) F O)
    (hv : Fits p K F g V) (x : O) (j : Fin 3) :
    let M := Expr.fieldModel ho (coefficients (on_patch ho o hf ht) K)
    weight j * dot (Minor.along K.val F x.val (.inr (Surface.slot j))) (solution p K F g x.val) =
      (M.ev (model.a j)).val x * (V 0).val x + (M.ev (model.t j)).val x * (V 1).val x +
      (M.ev (model.u j)).val x * (V 2).val x + (M.ev (model.v j)).val x * (V 3).val x := by
  have he : Minor.along K.val F x.val = FreeMap.frame K.val (packet (jet bound F x.val)) := by
    rw [packet_on ho o x hf]
    rfl
  simp only [model,entries_eq ho hf ht o x,he,solution,lower,ContinuousLinearMap.comp_apply,expansion,hv x,
    Fin.sum_univ_four]
  rfl

end Gromov.Curved.Surface.ChartRing
end
