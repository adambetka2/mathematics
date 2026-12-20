module

public import gromov.curved.surface_test

@[expose] public section

/-! Interpolation in a single finite parameter family realizes the vertical differentials of all tests. -/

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

variable {Y : ι → Fields o 4} {u : Params ι} {x : O} {v : Params ι}

def Free (hO : IsOpen O) (Y : ι → Fields o 4) :=
  ∀ (x : O) (w : Seq), ∃ v, Same bound (stream hO (vary Y v) x) w

def run (hO : IsOpen O) (X : Fields o 4) (Y : ι → Fields o 4) (K : Param) (f : Obs Ω)
    (u : Params ι × R 2) :=
  (reader f).run K (draw (reader f).addr (stream hO (X+vary Y u.1) (retract o u.2)))

lemma run_eq (hz : stream hO (X+vary Y u) x ∈ Ω.dom) (K : Param) (f : Obs Ω) :
    run hO X Y K f (u,x.val) = point K hz f := by
  simp only [run,retract_val]
  exact ((reader f).spec K _ hz).1.symm

lemma run_smooth (hz : stream hO (X+vary Y u) x ∈ Ω.dom) (K : Param) (f : Obs Ω) :
    ContDiffAt ℝ ∞ (run hO X Y K f) (u,x.val) := by
  unfold run
  let L := fun w : Params ι × R 2 => draw (reader f).addr
    (stream hO (X+vary Y w.1) (retract o w.2))
  refine ContDiffAt.comp (f := L) _ ?_ (contDiffAt_pi.mpr fun i => ?_)
  · simp only [L,retract_val]
    exact ((reader f).spec K _ hz).2
  let t := (reader f).addr i
  have he : (fun w => L w i) = scan X Y (MvPolynomial.X t) := by
    funext w
    rw [scan,raw_X hO]
    rfl
  rw [he]
  exact scan_smooth hO X Y _ u x

def motion (p : Pair) (a : Surface.Index) := dir p a.1 a.2.1 a.2.2

lemma run_d (hz : stream hO (X+vary Y u) x ∈ (region p).dom)
    (K : Param) (f : Obs (region p)) (hf : depth f ≤ bound) (a : Surface.Index)
    (hv : Same bound (stream hO (vary Y v) x) (motion p a)) :
    fderiv ℝ (run hO X Y K f) (u,x.val) (v,0) =
      point K hz ((vertical (region p) p).atI a f) := by
  let d := motion p a
  let M := (reader f).addr
  let z := stream hO (X+vary Y u) x
  have hh := ((run_smooth hz K f).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line (u,x.val) (v,(0:R 2))) (by simp)
  have he (t : ℝ) : run hO X Y K f ((u,x.val) + t • (v,0)) =
      (reader f).run K (draw M z + t • draw M d) := by
    simp only [run,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_zero,
      add_zero,retract_val]
    rw [← show draw M (stream hO (vary Y v) x) = draw M d from hv.draw_eq _ hf]
    congr 1
    funext i
    simp only [draw,z,M,stream,map_add,map_smul,Pi.add_apply,Pi.smul_apply,add_assoc]
  simp only [Function.comp_def,he] at hh
  change _ = slope f K z d
  rw [slope_eq (reader f).spec K hz]
  exact hh.unique ((((reader f).spec K z hz).2.differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 (line (draw M z) (draw M d)) (by simp [M]))

end Gromov.Curved.Surface.ChartRing
end
