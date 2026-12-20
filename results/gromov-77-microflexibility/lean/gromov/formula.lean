module

public import gromov.product
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

/-! Classical finite sums of smooth coefficients times partial derivatives.
Their jet action, including the Spencer identity, is a theorem. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Jets

variable {n : ℕ} {S T U K : Type} [Field K] {C : Calculus n U K}

/-- A scalar row of an ordinary finite-order linear differential operator. -/
inductive Formula (C : Calculus n U K) (S : Type) where
  | zero
  | add (p q : Formula C S)
  | term (s : S) (b : MI n) (f : U → Scalar n K) (hf : ScalarField C f)

namespace Formula

/-- Value of the expression on the input derivatives at one point. -/
def value : Formula C S → U → Jet n S K → K
  | zero, _, _ => 0
  | add p q, x, z => p.value x z + q.value x z
  | term s b f _, x, z => f x 0 * z s b

def act : Formula C S → U → Jet n S K →ₗ[K] Scalar n K
  | zero, _ => 0
  | add p q, x => p.act x + q.act x
  | term s b f _, x =>
    { toFun := fun z => times (f x) (fun a => z s (a + b))
      map_add' := by
        intro u v
        funext a
        exact times_add (f x) (fun a => u s (a+b)) (fun a => v s (a+b)) a
      map_smul' := by
        intro r u
        funext a
        exact times_scale (f x) (fun a => u s (a+b)) r a }

theorem act_value (p : Formula C S) (x : U) (z : Jet n S K) :
    p.act x z 0 = p.value x z := by
  induction p with
  | zero => rfl
  | add p q hp hq => exact congrArg₂ (· + ·) hp hq
  | term s b f hf =>
    change times (f x) (fun a => z s (a+b)) 0 = _
    rw [times_zero, zero_add]
    rfl

def bound : Formula C S → ℕ
  | zero => 0
  | add p q => max p.bound q.bound
  | term _ b _ _ => ∑ i, b i

theorem finite (p : Formula C S) (x : U) (z : Jet n S K) (a : MI n)
    (hz : ∀ s c, (∀ i, c i ≤ a i + p.bound) → z s c = 0) : p.act x z a = 0 := by
  induction p with
  | zero => rfl
  | add p q hp hq =>
    change p.act x z a + q.act x z a = 0
    rw [hp, hq, zero_add]
    · exact fun s c hc => hz s c fun i =>
        (hc i).trans (Nat.add_le_add_left (Nat.le_max_right _ _) _)
    · exact fun s c hc => hz s c fun i =>
        (hc i).trans (Nat.add_le_add_left (Nat.le_max_left _ _) _)
  | term s b f hf =>
    change times (f x) (fun d => z s (d+b)) a = 0
    apply times_local
    intro d hd
    exact hz s (d+b) (fun i => Nat.add_le_add (hd i)
      (Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))

theorem regular (p : Formula C S) (E : Coordinates C)
    (z : U → Jet n S K) (hz : Regular C z) (a : MI n) :
    C.good (fun y => p.act y (z y) a) := by
  induction p with
  | zero => exact C.const_good _
  | add p q hp hq => exact E.good_add _ _ hp hq
  | term s b f hf =>
    exact regular_product E hf (z := fun y d => z y s (d+b)) (fun d => hz s _) a

theorem commute (p : Formula C S) (E : Coordinates C) (i : Fin n)
    (z : U → Jet n S K) (hz : Regular C z) (x : U) (a : MI n) :
    C.d i (fun y => p.act y (z y) a) x - p.act x (z x) (a + unitMI i) =
      p.act x (spencer C i z x) a := by
  induction p with
  | zero =>
    change C.d i (fun _ => 0) x - 0 = 0
    rw [C.d_const, Pi.zero_apply, sub_zero]
  | add p q hp hq =>
    change C.d i (fun y => p.act y (z y) a + q.act y (z y) a) x -
      (p.act x (z x) (a + unitMI i) + q.act x (z x) (a + unitMI i)) =
      p.act x (spencer C i z x) a + q.act x (spencer C i z x) a
    rw [E.sum _ _ _ (p.regular E z hz a) (q.regular E z hz a), ← hp, ← hq]
    ring
  | term s b f hf =>
    let w : U → Scalar n K := fun y d => z y s (d+b)
    have h := defect_product E hf (z := w) (fun _ => hz s _) i x a
    have e : defect C i w x = fun d => spencer C i z x s (d+b) := by
      funext d
      unfold defect w spencer
      rw [add_right_comm d]
    rw [e] at h
    exact h

def system (p : T → Formula C S) : Op n U S T K :=
  fun x => LinearMap.pi (fun t => (p t).act x)

theorem system_prolonged [Fintype T] (E : Coordinates C) (p : T → Formula C S) :
    Prolonged C (system p) := by
  refine ⟨⟨Finset.univ.sup (fun t => (p t).bound), ?_⟩,
    fun z hz t a => (p t).regular E z hz a, ?_⟩
  · intro x z t a h
    apply (p t).finite
    intro s c hc
    exact h s c fun i => (hc i).trans (Nat.add_le_add_left
      (Finset.le_sup (f := fun t => (p t).bound) (Finset.mem_univ t)) _)
  · intro i z hz
    funext x t a
    exact (p t).commute E i z hz x a

theorem system_value (p : T → Formula C S) (x : U) (z : Jet n S K) (t : T) :
    system p x z t 0 = (p t).value x z := (p t).act_value x z

end Formula

end Gromov.Jets
end
