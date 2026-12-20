module

public import Mathlib.GroupTheory.IndexNSmul
public import Mathlib.GroupTheory.NoncommPiCoprod
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Flat links on a periodic four-dimensional lattice

A period lattice can include a spatial shift on crossing the time boundary.
A flat abelian connection integrates on the universal cover. The four periods
survive every change of vertex gauge. The count below includes the constant
gauge stabilizer, which matters in a ratio of partition functions.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace YMMassGap.Holonomy

abbrev Axis := Fin 4
abbrev Cover := Axis → ℤ
def e (i : Axis) : Cover := Pi.single i 1

variable {W A : Type} [AddCommGroup W] [AddCommGroup A]

abbrev Links (W A : Type) := W → Axis → A

/-- Zero plaquette curl. -/
def Flat (p : Cover →+ W) (u : Links W A) : Prop :=
  ∀ x i j, u x i + u (x + p (e i)) j = u x j + u (x + p (e j)) i

omit [AddCommGroup A] in
theorem steps {f : Cover → A} (h : ∀ z i, f (z + e i) = f z) (z : Cover) :
    f z = f 0 := by
  let H : AddSubgroup Cover :=
    { carrier := {d | ∀ w, f (w+d) = f w}
      zero_mem' := by intro w; simp
      add_mem' := by
        intro a b ha hb w
        rw [← add_assoc, hb, ha]
      neg_mem' := by
        intro a ha w
        simpa using (ha (w + -a)).symm }
  have hz : z ∈ H := by
    rw [← Finset.univ_sum_single z]
    apply H.sum_mem
    intro i _
    have hi : e i ∈ H := fun w => h w i
    have ht := H.zsmul_mem hi (z i)
    unfold e at ht
    rw [← Pi.single_zsmul, zsmul_eq_mul, Int.cast_id, mul_one] at ht
    exact ht
  simpa using hz 0

def step (p : Cover →+ W) (u : Links W A) (i : Axis) : Equiv.Perm (W × A) where
  toFun x := (x.1 + p (e i), x.2 + u x.1 i)
  invFun x := (x.1 - p (e i), x.2 - u (x.1 - p (e i)) i)
  left_inv := by intro x; simp
  right_inv := by intro x; simp

variable {p : Cover →+ W} {u : Links W A}

theorem Flat.commute (hu : Flat p u) (i j : Axis) :
    Commute (step p u i) (step p u j) := by
  apply Equiv.ext
  rintro ⟨x,a⟩
  change (x + p (e j) + p (e i), a + u x j + u (x + p (e j)) i) =
    (x + p (e i) + p (e j), a + u x i + u (x + p (e i)) j)
  rw [add_right_comm x, add_assoc a, add_assoc a, hu x i j]

/-- Path independence holds upstairs, including for negative steps. -/
theorem Flat.develop (hu : Flat p u) (a : A) :
    ∃ F : Cover → A, F 0 = a ∧ ∀ z i, F (z + e i) = F z + u (p z) i := by
  let φ := fun i => zpowersHom _ (step p u i)
  have hc : Pairwise fun i j => ∀ x y, Commute (φ i x) (φ j y) :=
    fun i j _ x y => (hu.commute i j).zpow_zpow x.toAdd y.toAdd
  let ρ := MonoidHom.noncommPiCoprod φ hc
  let v : Cover → W × A := fun z => ρ (fun i => Multiplicative.ofAdd (z i)) (0,a)
  have v0 : v 0 = (0,a) := by
    change ρ 1 (0,a) = _
    rw [map_one]; rfl
  have next (z : Cover) (i : Axis) : v (z + e i) = step p u i (v z) := by
    have eq : (fun j => Multiplicative.ofAdd ((z + e i) j)) =
        Pi.mulSingle i (Multiplicative.ofAdd (1:ℤ)) *
          (fun j => Multiplicative.ofAdd (z j)) := by
      funext j
      by_cases h : j = i
      · subst j; simp [e, mul_comm]
      · simp [e, Pi.single_eq_of_ne h, Pi.mulSingle_eq_of_ne h]
    unfold v
    rw [eq, map_mul, MonoidHom.noncommPiCoprod_mulSingle, Equiv.Perm.mul_apply]
    simp [φ]
  have proj (z : Cover) : (v z).1 = p z := by
    have h := steps (f := fun x => (v x).1 - p x) (by
      intro x i
      rw [next, map_add]
      change (v x).1 + p (e i) - (p x + p (e i)) = _
      abel) z
    simpa [v0, sub_eq_zero] using h
  refine ⟨fun z => (v z).2, by simp [v0], fun z i => ?_⟩
  dsimp only
  rw [next]
  change (v z).2 + u (v z).1 i = _
  rw [proj]

abbrev Period (p : Cover →+ W) (A : Type) [AddCommGroup A] := p.ker →ₗ[ℤ] A

theorem fourPeriods [Finite W] (p : Cover →+ W) :
    Nonempty ((Axis → A) ≃ Period p A) := by
  let _ : Module.Free ℤ p.ker := inferInstanceAs (Module.Free ℤ p.ker.toIntSubmodule)
  let _ : Module.Finite ℤ p.ker := inferInstanceAs (Module.Finite ℤ p.ker.toIntSubmodule)
  have h : Module.finrank ℤ p.ker = 4 := by
    rw [AddSubgroup.finrank_eq_of_finiteIndex]; simp [Cover, Axis]
  let b := Module.finBasisOfFinrankEq ℤ p.ker h
  exact ⟨(b.constr ℤ (M' := A)).toEquiv⟩

end YMMassGap.Holonomy
