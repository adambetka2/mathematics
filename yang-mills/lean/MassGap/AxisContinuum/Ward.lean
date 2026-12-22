module

public import MassGap.AxisContinuum.Causal

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open YMMassGap.ContinuumTarget

namespace YMMassGap.AxisContinuum

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {g : Gauge} {S : Sector H} {F : Fields g S}

abbrev End (F : Fields g S) := Module.End ℂ F.D

def current (T : Stress F) (P : Profiles) (j : ℕ) : End F := F.Φ (T.B 0 1) (P.q j)

def comm (A B : End F) : End F := A.comp B - B.comp A

theorem comm_apply (A B : End F) (v : F.D) : comm A B v = A (B v) - B (A v) := rfl

theorem comm_local (A B : g.Label) {a b f : Test} (hab : Spacelike (a-b) f) :
    comm (F.Φ A a) (F.Φ B f) = comm (F.Φ A b) (F.Φ B f) := by
  apply LinearMap.ext
  intro v
  have he := F.locality A B _ _ hab v
  rw [map_sub, LinearMap.sub_apply, LinearMap.sub_apply, map_sub] at he
  rw [comm_apply, comm_apply, ← sub_eq_zero, sub_sub_sub_comm, he, sub_self]

theorem letter_ward (T : Stress F) (P : Profiles) (A : g.Label) {f : Test}
    (hf : HasCompactSupport f) :
    ∀ᶠ j in atTop, Complex.I • comm (current T P j) (F.Φ A f) =
      -F.Φ A (partialTest 1 f) := by
  filter_upwards [P.causal hf] with j hj
  apply LinearMap.ext
  intro w
  let d := Complex.I • comm (current T P j) (F.Φ A f) w + F.Φ A (partialTest 1 f) w
  have he (v : F.D) : Complex.I * inner ℂ (v : H)
      (comm (current T P j) (F.Φ A f) w : H) =
      -inner ℂ (v : H) (F.Φ A (partialTest 1 f) w : H) := by
    refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds
      (T.ward (P.χ j) 1 A f hf v w) ?_
    filter_upwards [hj] with R hR
    dsimp only [current]
    rw [comm_local _ _ hR]
    rfl
  have hz : inner ℂ (d : H) (d : H) = 0 := by
    have e := he d
    convert eq_neg_iff_add_eq_zero.mp e using 1
    change inner ℂ (d : H) (Complex.I • (comm (current T P j) (F.Φ A f) w : H)
      + (F.Φ A (partialTest 1 f) w : H)) = _
    rw [inner_add_right, inner_smul_right]
  have z : d = 0 := Subtype.ext (inner_self_eq_zero.mp hz)
  exact eq_neg_of_add_eq_zero_left z

inductive Product (F : Fields g S) : End F → End F → Prop
  | unit : Product F LinearMap.id 0
  | field (A : g.Label) (f : Test) (hf : HasCompactSupport f) :
      Product F (F.Φ A f) (-F.Φ A (partialTest 1 f))
  | comp {A B a b : End F} (hA : Product F A a) (hB : Product F B b) :
      Product F (A.comp B) (a.comp B + A.comp b)

variable {A a B b : End F}

theorem comm_comp (Q A B : End F) :
    Complex.I • comm Q (A.comp B) =
      (Complex.I • comm Q A).comp B + A.comp (Complex.I • comm Q B) := by
  apply LinearMap.ext
  intro v
  simp only [LinearMap.smul_apply, comm_apply, LinearMap.comp_apply, LinearMap.add_apply,
    map_smul, map_sub, smul_sub]
  abel

theorem Product.ward (h : Product F A a) (T : Stress F) (P : Profiles) :
    ∀ᶠ j in atTop, Complex.I • comm (current T P j) A = a := by
  induction h with
  | unit => exact Eventually.of_forall fun j => by simp [comm]
  | field B f hf => exact letter_ward T P B hf
  | comp _ _ ha hb =>
    filter_upwards [ha,hb] with j hj hk
    rw [comm_comp,hj,hk]

theorem Product.adjoint (h : Product F A a) :
    ∃ B b, Product F B b ∧ ∀ v w : F.D,
      inner ℂ (v : H) (A w : H) = inner ℂ (B v : H) (w : H) := by
  induction h with
  | unit => exact ⟨_,_,.unit,fun _ _ => rfl⟩
  | field A f hf =>
    obtain ⟨k,hk,ha⟩ := F.adjoint A f
    have hc : HasCompactSupport k := by
      have he : Function.support k = Function.support f := by
        ext x
        simp [Function.mem_support, hk]
      unfold HasCompactSupport tsupport
      rw [he]
      exact hf
    exact ⟨_,_,.field A k hc,ha⟩
  | comp _ _ ha hb =>
    obtain ⟨A,a,hA,eA⟩ := ha
    obtain ⟨B,b,hB,eB⟩ := hb
    refine ⟨_,_,hB.comp hA,fun v w => ?_⟩
    rw [LinearMap.comp_apply, eA, eB]
    rfl

end YMMassGap.AxisContinuum
