module

public import gromov.curved.surface_scan

@[expose] public section

/-! Every denominator failure on an enabled chart lies in a regular zero set of codimension three. -/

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

abbrev Tests := Σ p : Pair, Check p
def fs (t : Check p) : Fin 3 → Obs (region p) := ![t.val.f,t.val.g,t.val.h]
def vs (t : Check p) : Fin 3 → Surface.Index := ![t.val.u,t.val.v,t.val.w]

def evaluateTest (hO : IsOpen O) (X : Fields o 4) (Y : ι → Fields o 4) (K : Param)
    (t : Tests) (w : Params ι × R 2) (i : Fin 3) :=
  run hO X Y K (fs t.2 i) w

lemma depth_fs (t : Check p) (i : Fin 3) : depth (fs t i) ≤ bound := by
  obtain ⟨hf,hg,hh⟩ := show depth t.val.f ≤ bound ∧ depth t.val.g ≤ bound ∧ depth t.val.h ≤ bound by
    simpa only [cost,max_le_iff] using cost_le p t
  fin_cases i
  · exact hf
  · exact hg
  · exact hh

def jac (K : Param) (hz : z ∈ (region p).dom) (t : Check p) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => point K hz ((vertical (region p) p).atI (vs t j) (fs t i))

lemma regular_matrix (hz : z ∈ (region p).dom) (t : Check p)
    (ht : t.val.holds (vertical (region p) p) (RingHom.ker (point K hz))) :
    (jac K hz t).det ≠ 0 := by
  simp only [Test.holds,RingHom.mem_ker] at ht
  obtain ⟨_,_,_,ha,hb,hc,hd,he,hf⟩ := ht
  simp [Matrix.det_fin_three,jac,vs,fs,hd,he,hf,ha,hb,hc]

lemma regular_test (hy : Free hO Y) (hz : stream hO (X+vary Y u) x ∈ (region p).dom)
    (t : Check p)
    (ht : t.val.holds (vertical (region p) p) (RingHom.ker (point K hz))) :
    (u,x.val) ∈ Avoid.regular (evaluateTest hO X Y K ⟨p,t⟩) := by
  let L := fun i => fderiv ℝ (run hO X Y K (fs t i)) (u,x.val)
  refine ⟨funext (fun i => ?_),ContinuousLinearMap.pi L,?_,?_⟩
  · change run _ _ _ _ (fs t i) _ = 0
    rw [run_eq hz]
    fin_cases i
    · exact ht.1
    · exact ht.2.1
    · exact ht.2.2.1
  · apply hasStrictFDerivAt_pi.mpr
    intro i
    have hh := run_smooth hz K (fs t i)
    exact hh.hasStrictFDerivAt (hh.differentiableAt (by simp)).hasFDerivAt (by simp)
  · choose v hv using fun j => hy x (motion p (vs t j))
    let A := jac K hz t
    have hs : Function.Surjective A.mulVec :=
      Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr
        (isUnit_iff_ne_zero.mpr (regular_matrix hz t ht)))
    apply LinearMap.range_eq_top.mpr
    intro y
    obtain ⟨c,rfl⟩ := hs y
    refine ⟨∑ j, c j • (v j,(0:R 2)),funext fun i => ?_⟩
    change L i (∑ j, c j • (v j,(0:R 2))) = ∑ j, A i j * c j
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul,smul_eq_mul,mul_comm]
    exact congrArg (· * c j) (run_d hz K (fs t i) (depth_fs t i) _ (hv j))

end Gromov.Curved.Surface.ChartRing
end
