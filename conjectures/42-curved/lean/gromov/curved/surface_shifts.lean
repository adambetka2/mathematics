module

public import gromov.curved.surface_derivation

@[expose] public section

/-! The actual horizontal and vertical derivatives satisfy the commutation and finite order rules. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Surface.ChartRing

open Gromov.Jets Gromov.Universal Gromov.Curved.FreeMap

variable {Ω : Region} {ι κ : Type} [Fintype ι] [Fintype κ] {z : Seq}
    {K : Param} {a : ι → Key} {g : Param → (ι → ℝ) → ℝ}

abbrev Pair := Fin 2 → Fin 4

def multi (j k : ℕ) : MI 2 := ![j,k]
def key (p : Pair) (i : Fin 2) (j k : ℕ) : Key := (p i,multi j k)
def dir (p : Pair) (i : Fin 2) (j k : ℕ) : Seq := Pi.single (key p i j k) 1

def spatial (Ω : Region) (i : Fin 2) : Der (Obs Ω) :=
  (diff Ω (.rise i)).restrictScalars ℚ

def vertical (Ω : Region) (p : Pair) : Variation (Obs Ω) :=
  ⟨fun i j k => (diff Ω (.move (dir p i j k))).restrictScalars ℚ⟩

lemma commute (i j : Fin 2) (f : Obs Ω) :
    diff Ω (.rise i) (diff Ω (.rise j) f) = diff Ω (.rise j) (diff Ω (.rise i) f) := by
  apply equal
  intro K z hz
  have he : (Axis.rise i).delta ((Axis.rise j).rate z) =
      (Axis.rise j).delta ((Axis.rise i).rate z) := by
    funext t
    simp [Axis.delta,Axis.rate,shift,add_right_comm t.2]
  have h := bracket (.rise i) (.rise j) f K hz
  rw [he] at h
  exact add_right_cancel h

lemma shift_comm (w : Seq) (i : Fin 2) (f : Obs Ω) :
    diff Ω (.move w) (diff Ω (.rise i) f) =
      diff Ω (.rise i) (diff Ω (.move w) f) + diff Ω (.move ((Axis.rise i).delta w)) f := by
  apply equal
  intro K z hz
  have h := bracket (.move w) (.rise i) f K hz
  rw [show (Axis.move w).delta _ = 0 from rfl,slope_zero _ _ hz,add_zero] at h
  rw [map_add]
  exact h

lemma empty_motion (f : Obs Ω) : diff Ω (.move 0) f = 0 := by
  apply equal
  intro K z hz
  rw [map_zero]
  exact slope_zero f K hz

lemma multi_x (j k : ℕ) : multi (j+1) k = multi j k + unitMI 0 := by
  funext i
  fin_cases i <;> simp [multi,unitMI]

lemma multi_y (j k : ℕ) : multi j (k+1) = multi j k + unitMI 1 := by
  funext i
  fin_cases i <;> simp [multi,unitMI]

lemma lower_x (p : Pair) (i : Fin 2) (j k : ℕ) :
    (Axis.rise 0).delta (dir p i (j+1) k) = dir p i j k := by
  funext t
  simp [Axis.delta,dir,key,shift,multi_x,Pi.single_apply,Prod.ext_iff]

lemma lower_y (p : Pair) (i : Fin 2) (j k : ℕ) :
    (Axis.rise 1).delta (dir p i j (k+1)) = dir p i j k := by
  funext t
  simp [Axis.delta,dir,key,shift,multi_y,Pi.single_apply,Prod.ext_iff]

lemma xzero (p : Pair) (i : Fin 2) (k : ℕ) :
    (Axis.rise 0).delta (dir p i 0 k) = 0 := by
  funext t
  have ht : shift 0 t ≠ key p i 0 k := by
    intro h
    have hh := congrFun (congrArg Prod.snd h) 0
    simp [shift,key,multi,unitMI] at hh
  exact Pi.single_eq_of_ne ht _

lemma yzero (p : Pair) (i : Fin 2) (j : ℕ) :
    (Axis.rise 1).delta (dir p i j 0) = 0 := by
  funext t
  have ht : shift 1 t ≠ key p i j 0 := by
    intro h
    have hh := congrFun (congrArg Prod.snd h) 1
    simp [shift,key,multi,unitMI] at hh
  exact Pi.single_eq_of_ne ht _

theorem jets (Ω : Region) (p : Pair) : Surface.Jet (spatial Ω) (vertical Ω p) := by
  constructor
  · intro i j k f
    simpa only [vertical,spatial,Derivation.restrictScalars_apply,lower_x] using shift_comm (dir p i (j+1) k) 0 f
  · intro i k f
    simpa only [vertical,spatial,Derivation.restrictScalars_apply,xzero,empty_motion,add_zero] using shift_comm (dir p i 0 k) 0 f
  · intro i j k f
    simpa only [vertical,spatial,Derivation.restrictScalars_apply,lower_y] using shift_comm (dir p i j (k+1)) 1 f
  · intro i j f
    simpa only [vertical,spatial,Derivation.restrictScalars_apply,yzero,empty_motion,add_zero] using shift_comm (dir p i j 0) 1 f
  intro f
  obtain ⟨ι,hi,a,g,h⟩ := has_reader f
  let m := Finset.univ.sup fun i => (a i).2 0 + (a i).2 1
  refine ⟨m+1,fun i j k hk => ?_⟩
  apply equal
  intro K z hz
  have he : draw a (dir p i j k) = 0 := by
    funext t
    have ht : (a t).2 0 + (a t).2 1 ≤ m :=
      Finset.le_sup (f := fun i => (a i).2 0 + (a i).2 1) (Finset.mem_univ _)
    have hn : a t ≠ key p i j k := by
      intro h
      rw [h] at ht
      simp [key,multi] at ht
      omega
    exact Pi.single_eq_of_ne hn _
  rw [map_zero]
  change slope f K z (dir p i j k) = 0
  rw [slope_eq h K hz,he,map_zero]

end Gromov.Curved.Surface.ChartRing
end
