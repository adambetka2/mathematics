module

public import gromov.curved.surface_shifts

@[expose] public section

/-! Use two complementary coordinate axes to normalize a surface two-jet. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Surface.ChartRing

open Gromov.Jets Gromov.Universal Gromov.Curved.FreeMap

variable {Ω : Region} {ι κ : Type} [Fintype ι] [Fintype κ] {z : Seq}
    {K : Param} {a : ι → Key} {g : Param → (ι → ℝ) → ℝ}

abbrev Box := Packet 2 4
abbrev Idx := Option (Tag 2) × Fin 4

def keys (i : Idx) : Key := (i.2,code i.1)
def block (u : Idx → ℝ) : Box := fun i r => u (i,r)
def twoJet (z : Seq) : Box := block (draw keys z)
def base (p : Pair) (Z : Box) : Fin 4 → R 4 :=
  ![Z (some (.inl 0)), Z (some (.inl 1)), basisVector (p 0), basisVector (p 1)]

def active (p : Pair) : Set Box := {Z | independent (base p Z)}

lemma smooth_block : ContDiff ℝ ∞ block :=
  contDiff_pi.mpr fun _ => contDiff_pi.mpr fun _ => contDiff_apply _ _ _

lemma smooth_base (p : Pair) : ContDiff ℝ ∞ (base p) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [base] <;> fun_prop

lemma open_active (p : Pair) : IsOpen (active p) :=
  open_independent.preimage (smooth_base p).continuous

def region (p : Pair) : Region where
  dom := twoJet ⁻¹' active p
  lines := by
    intro z hz w
    have hc : Continuous (fun t : ℝ => twoJet z + t • twoJet w) := by fun_prop
    exact (hc.continuousAt.eventually ((open_active p).eventually_mem
      (show twoJet z + (0:ℝ) • twoJet w ∈ active p by simpa using hz)))

def weight : Fin 3 → ℝ := ![1,2,1]

def entry (p : Pair) (K : Param) (i : Fin 4) (j : Fin 3) (Z : Box) :=
  weight j * dot (frame K.val Z (.inr (Surface.slot j)))
    (FreeMap.solve (base p Z) (basisVector i))

lemma smooth_entry {p : Pair} {Z : Box} (hz : Z ∈ active p)
    (K : Param) (i : Fin 4) (j : Fin 3) : ContDiffAt ℝ ∞ (entry p K i j) Z := by
  have hh : ContDiffAt ℝ ∞ (fun w => FreeMap.solve (base p w) (basisVector i)) Z :=
    ((solve_smooth hz).comp (f := base p) Z (smooth_base p).contDiffAt).clm_apply contDiffAt_const
  have ht := contDiffAt_pi.mp ((smooth_frame (n := 2) K.property).contDiffAt (x := Z))
    (.inr (Surface.slot j))
  exact contDiffAt_const.mul (ContDiffAt.sum (s := Finset.univ) fun a _ =>
    (contDiffAt_pi.mp ht a).mul (contDiffAt_pi.mp hh a))

def normalized (p : Pair) (i : Fin 4) (j : Fin 3) : Obs (region p) :=
  ⟨fun x => entry p x.1 i j (twoJet x.2.val),show FiniteJet _ _ from
    ⟨Idx,inferInstance,keys,fun K => entry p K i j ∘ block,
      fun K _ hz => ⟨rfl,(smooth_entry hz K i j).comp (f := block) _ smooth_block.contDiffAt⟩⟩⟩

def data (p : Pair) : Data (Obs (region p)) :=
  ⟨normalized p 0,normalized p 1,normalized p 2,normalized p 3⟩

def extra : Fin 2 → Fin 4 := ![2,3]

lemma extra_spec (p : Pair) (Z : Box) (i : Fin 2) :
    base p Z (extra i) = basisVector (p i) := by
  fin_cases i <;> rfl

lemma twoDir (p : Pair) (i : Fin 2) (j k : ℕ) (a : Option (Tag 2)) :
    twoJet (dir p i j k) a =
      if code a = multi j k then basisVector (p i) else 0 := by
  funext r
  by_cases h : code a = multi j k <;>
    simp [twoJet,dir,draw,block,keys,key,Pi.single_apply,Prod.ext_iff,h,basisVector]

lemma deg_multi (j k : ℕ) : deg (multi j k) = j+k := by simp [deg,multi,Fin.sum_univ_two]

end Gromov.Curved.Surface.ChartRing
end
