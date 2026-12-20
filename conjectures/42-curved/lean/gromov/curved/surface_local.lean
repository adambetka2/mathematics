module

public import gromov.curved.surface_moments

@[expose] public section

/-! The normalized inverse gives the exact linearized metric equation on a patch with a fixed complement. -/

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

def projected (F W : R 2 → R 4) (x : R 2) (i j : Fin 2) :=
  fderiv ℝ (Minor.moment F W i) x (basisVector j)

lemma equation (ho : IsOpen O) (hf : OnPatch O F) (ht : Whitney.Meets (good p K) F O)
    (hg : OnPatch O g) (hs : SymmetricOn O g) (x : O) (i j : Fin 2) :
    let W := solution p K F g
    projected F W x.val i j + projected F W x.val j i -
      2 * dot (Minor.along K.val F x.val (.inr (Sym2.mk i j))) (W x.val) = g x.val i j := by
  obtain ⟨V,hv,he⟩ := solve_system ho x hf ht hg
  have H : Fits p K F g V := he
  let W := solution p K F g
  let L := projected F W x.val
  let B := fun s => dot (Minor.along K.val F x.val (.inr s)) (W x.val)
  have heq (r : Fin 3) : ![L 0 0,L 0 1 + L 1 0,L 1 1] r - weight r * B (Surface.slot r) =
      (rhs ho x hg (Surface.slot r)).val x := by
    have hu := congrArg (fun z : Fn x => z.val x) (hv r)
    rw [operation_apply] at hu
    have hb := second_pair ho hf ht H x r
    dsimp only at hb
    unfold B L W projected
    rw [hb]
    simp only [first_rate ho hf ht H]
    fin_cases r <;> exact hu
  have h0 := heq 0
  have h1 := heq 1
  have h2 := heq 2
  change L 0 0 - 1 * B (Sym2.mk 0 0) = (rhs ho x hg (Sym2.mk 0 0)).val x at h0
  change L 0 1 + L 1 0 - 2 * B (Sym2.mk 0 1) = (rhs ho x hg (Sym2.mk 0 1)).val x at h1
  change L 1 1 - 1 * B (Sym2.mk 1 1) = (rhs ho x hg (Sym2.mk 1 1)).val x at h2
  simp only [rhs_eq ho x x hg hs] at h0 h1 h2
  have hd : (Sym2.mk 0 0 : SymSlot 2) ≠ Sym2.mk 0 1 := by decide
  have hd' : (Sym2.mk 1 1 : SymSlot 2) ≠ Sym2.mk 0 1 := by decide
  simp only [factor,ite_eq_right hd,ite_eq_right hd',ite_true] at h0 h1 h2
  change L i j + L j i - 2 * B (Sym2.mk i j) = _
  fin_cases i <;> fin_cases j
  · change L 0 0 + L 0 0 - 2 * B (Sym2.mk 0 0) = g x.val 0 0
    linarith only [h0]
  · change L 0 1 + L 1 0 - 2 * B (Sym2.mk 0 1) = g x.val 0 1
    linarith only [h1]
  · change L 1 0 + L 0 1 - 2 * B (Sym2.mk 1 0) = g x.val 1 0
    rw [Sym2.eq_swap,hs _ x.property 1 0]
    linarith only [h1]
  · change L 1 1 + L 1 1 - 2 * B (Sym2.mk 1 1) = g x.val 1 1
    linarith only [h2]

def ambient (hm : Metric m) : Param := ⟨kappa m,kappa_smooth hm⟩

def localRule (p : Pair) (hm : Metric m) (y : Source) : Datum →L[ℝ] R 4 :=
  (sharp m (value 2 bound (R 4) y)).comp (lower p (ambient hm) y)

lemma local_smooth (hm : Metric m) (hy : y ∈ good p (ambient hm)) :
    ContDiffAt ℝ ∞ (localRule p hm) y :=
  (hm.raise.comp (value 2 bound (R 4)).contDiff).contDiffAt.clm_comp (smooth_lower hy)

theorem local_correct (hm : Metric m) (ho : IsOpen O) (hf : OnPatch O F)
    (ht : Whitney.Meets (good p (ambient hm)) F O) (hg : OnPatch O g)
    (hs : SymmetricOn O g) (x : O) :
    change m F (fun y => localRule p hm (jet bound F y) (jet bound g y)) x.val = g x.val := by
  have he (y) : localRule p hm (jet bound F y) (jet bound g y) =
      raised m F (solution p (ambient hm) F g) y := by
    simp only [localRule,ContinuousLinearMap.comp_apply,value_jet]
    rfl
  simp only [he]
  funext i j
  rw [Minor.via_moments hm ho hf (smooth_solution hf ht hg)]
  exact equation ho hf ht hg hs x i j

end Gromov.Curved.Surface.ChartRing
end
