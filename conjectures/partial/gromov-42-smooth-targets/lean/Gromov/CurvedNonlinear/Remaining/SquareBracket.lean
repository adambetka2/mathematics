module

public import Gromov.CurvedNonlinear.Remaining.NoetherianGabber
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Frontier

open Polynomial

variable {n : ℕ} {A : Type} [CommRing A] [Algebra ℚ A]
  {M : Type} [AddCommGroup M] [Module A M]
  {K : Type} [Field K] [CharZero K]

def SquareBracket (S : StarData n A) (M : Type) [AddCommGroup M] [Module A M] : Prop :=
  ∀ (I : Ideal A), I.FG → I ^ 2 ≤ Module.annihilator A M →
    ∀ {K : Type} [Field K] [CharZero K] (ψ : A →+* K), Module.annihilator A M ≤ RingHom.ker ψ →
      ∀ a ∈ I, ∀ b ∈ I, ψ (S.bracket a b) = 0

section Scalar

omit [Algebra ℚ A] in
lemma commute_aeval {B : Type} [Ring B] [Algebra A B] {X Y : B} {c : A}
    (h : X * Y - Y * X = algebraMap A B c) (p : A[X]) :
    X * aeval Y p - aeval Y p * X = algebraMap A B c * aeval Y (derivative p) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, derivative_C, map_zero, mul_zero, sub_eq_zero]
    exact (Algebra.commutes a X).symm
  | add p q hp hq =>
    rw [map_add, derivative_add, map_add, mul_add, add_mul, mul_add, ← hp, ← hq]
    abel
  | monomial m a ih =>
    rw [pow_succ, ← mul_assoc, derivative_mul, derivative_X, mul_one, map_mul, aeval_X, map_add,
      map_mul _ (derivative _) _, aeval_X, mul_add, ← mul_assoc (algebraMap A B c), ← ih]
    have hc := (Algebra.commutes c (aeval Y (C a * Polynomial.X ^ m)))
    rw [hc, ← h]
    noncomm_ring

omit [Algebra ℚ A] in
theorem finite_commutator [Module.Finite A M] {ψ : A →+* K}
    (hs : Module.annihilator A M ≤ RingHom.ker ψ)
    (X Y : Module.End A M) (c : A)
    (h : ∀ v, X (Y v) - Y (X v) = c • v) : ψ c = 0 := by
  let j := algebraMap A (Module.End A M)
  have hc : X * Y - Y * X = j c := by
    ext v
    exact h v
  obtain ⟨p, hp, hz⟩ := Algebra.IsIntegral.isIntegral (R := A) Y
  change aeval Y p = 0 at hz
  have vanish (k : ℕ) : j (c ^ k) * aeval Y (derivative^[k] p) = 0 := by
    induction k with
    | zero => simp [hz]
    | succ k ih =>
      rw [pow_succ, map_mul, mul_assoc, Function.iterate_succ_apply', ← commute_aeval hc,
        mul_sub, ← mul_assoc, (Algebra.commutes (c ^ k) X), mul_assoc, ih, mul_zero,
        ← mul_assoc, ih, zero_mul, sub_zero]
  let d := p.natDegree
  have hdeg : (derivative^[d] p).natDegree = 0 :=
    Nat.eq_zero_of_le_zero ((natDegree_iterate_derivative p d).trans (by simp [d]))
  have h0 := vanish d
  rw [eq_C_of_natDegree_eq_zero hdeg, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
    hp.coeff_natDegree, nsmul_eq_mul, mul_one, aeval_C] at h0
  have kill : c ^ d * (d.factorial : A) ∈ Module.annihilator A M := by
    rw [Module.mem_annihilator]
    intro x
    have e : j (c ^ d * (d.factorial : A)) = 0 := by rw [map_mul]; exact h0
    exact DFunLike.congr_fun e x
  have he : ψ (c ^ d * (d.factorial : A)) = 0 := hs kill
  rw [map_mul, map_pow, map_natCast] at he
  exact eq_zero_of_pow_eq_zero
    ((mul_eq_zero.mp he).resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))

end Scalar

namespace FirstOrderDeform

variable {S : StarData n A} (D : FirstOrderDeform S M) (W : Submodule A M)
  {a b : A}

def act (a : A) (v : D.Mtilde) : D.Mtilde :=
  (⟨a, 0⟩ : StarData.DualDeform S) • v

lemma act_add (a : A) (u v : D.Mtilde) : D.act a (u + v) = D.act a u + D.act a v :=
  smul_add _ _ _

lemma act_sub (a : A) (u v : D.Mtilde) : D.act a (u - v) = D.act a u - D.act a v :=
  smul_sub _ _ _

lemma project_act (a : A) (v : D.Mtilde) : D.π (D.act a v) = a • D.π v :=
  D.π_smul _ v

lemma act_include (a : A) (v : M) : D.act a (D.ι v) = D.ι (a • v) :=
  D.smul_ι _ v

lemma act_comm (a b : A) (v : D.Mtilde) :
    D.act a (D.act b v) - D.act b (D.act a v) = D.ι (S.bracket a b • D.π v) := by
  unfold act
  rw [← mul_smul, ← mul_smul, ← sub_smul, S.comm_mk, ← S.T_mul _ 0,
    mul_smul, D.T_smul, D.π_smul]

structure Exchange (W : Submodule A M) (a : A) : Prop where
  range : ∀ v, a • v ∈ W
  kill : ∀ v ∈ W, a • v = 0

def up (ha : Exchange W a) : (M ⧸ W) →ₗ[A] W :=
  W.liftQ ((LinearMap.lsmul A M a).codRestrict W ha.range) fun v hv =>
    Subtype.ext (ha.kill v hv)

lemma lifting (ha : Exchange W a) (w : W) :
    ∃ z : M ⧸ W, ∀ (v : D.Mtilde) (x : M), D.π v = w → D.act a v = D.ι x →
      Submodule.Quotient.mk x = z := by
  obtain ⟨u, hu⟩ := D.π_surj w.val
  obtain ⟨y, hy⟩ := (D.exact (D.act a u)).mp (by rw [D.project_act, hu, ha.kill _ w.property])
  refine ⟨Submodule.Quotient.mk y, fun v x hv hx => ?_⟩
  obtain ⟨r, hr⟩ := (D.exact (v - u)).mp (by rw [map_sub, hv, hu, sub_self])
  have he : x - y = a • r := D.ι_inj (by
    rw [map_sub, hx.symm, hy, ← D.act_sub, ← hr, D.act_include])
  apply sub_eq_zero.mp
  rw [← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero, he]
  exact ha.range r

def dropValue (ha : Exchange W a) (w : W) : M ⧸ W := (D.lifting W ha w).choose

lemma dropValue_eq (ha : Exchange W a) {w : W} {v : D.Mtilde} {x : M}
    (hv : D.π v = w) (hx : D.act a v = D.ι x) :
    D.dropValue W ha w = Submodule.Quotient.mk x :=
  ((D.lifting W ha w).choose_spec v x hv hx).symm

lemma preimage (ha : Exchange W a) (w : W) :
    ∃ u v, D.π u = w ∧ D.act a u = D.ι v := by
  obtain ⟨u, hu⟩ := D.π_surj w.val
  obtain ⟨y, hy⟩ := (D.exact (D.act a u)).mp (by rw [D.project_act, hu, ha.kill _ w.property])
  exact ⟨u, y, hu, hy.symm⟩

def down (ha : Exchange W a) : W →ₗ[A] (M ⧸ W) where
  toFun := D.dropValue W ha
  map_add' w z := by
    obtain ⟨u, x, hu, hx⟩ := D.preimage W ha w
    obtain ⟨v, y, hv, hy⟩ := D.preimage W ha z
    rw [D.dropValue_eq W ha hu hx, D.dropValue_eq W ha hv hy, ← Submodule.Quotient.mk_add]
    exact D.dropValue_eq W ha (v := u + v) (by rw [map_add, hu, hv]; rfl)
      (by rw [D.act_add, hx, hy, map_add])
  map_smul' b w := by
    obtain ⟨u, x, hu, hx⟩ := D.preimage W ha w
    have hbu : D.π (D.act b u) = (b • w).val := by rw [D.project_act, hu]; rfl
    have hbx : D.act a (D.act b u) = D.ι (S.bracket a b • w.val + b • x) := by
      have hh := D.act_comm a b u
      rw [hu, hx, D.act_include] at hh
      rw [map_add]
      exact sub_eq_iff_eq_add.mp hh
    rw [D.dropValue_eq W ha hu hx, D.dropValue_eq W ha hbu hbx, Submodule.Quotient.mk_add,
      (Submodule.Quotient.mk_eq_zero W).mpr (W.smul_mem _ w.property), zero_add]
    rfl

def swap (ha : Exchange W a) : Module.End A ((M ⧸ W) × W) :=
  ((D.down W ha).comp (.snd _ _ _)).prod ((up W ha).comp (.fst _ _ _))

lemma down_up (ha : Exchange W a) (hb : Exchange W b) (v : M ⧸ W) :
    D.down W ha (up W hb v) - D.down W hb (up W ha v) = S.bracket a b • v := by
  induction v using Submodule.Quotient.induction_on with
  | _ y =>
    obtain ⟨u, hu⟩ := D.π_surj y
    have hu' (r : A) (hr : Exchange W r) :
        D.π (D.act r u) = (up W hr (Submodule.Quotient.mk y)).val := by
      rw [D.project_act, hu]
      rfl
    obtain ⟨x, hx⟩ := (D.exact (D.act a (D.act b u))).mp
      (by rw [D.project_act, D.project_act, hu, ha.kill _ (hb.range _)])
    obtain ⟨z, hz⟩ := (D.exact (D.act b (D.act a u))).mp
      (by rw [D.project_act, D.project_act, hu, hb.kill _ (ha.range _)])
    have he : x - z = S.bracket a b • y := D.ι_inj (by
      rw [map_sub, hx, hz, D.act_comm, hu])
    change D.dropValue W ha _ - D.dropValue W hb _ = _
    rw [D.dropValue_eq W ha (hu' b hb) hx.symm, D.dropValue_eq W hb (hu' a ha) hz.symm,
      ← Submodule.Quotient.mk_sub, he]
    rfl

lemma up_down (ha : Exchange W a) (hb : Exchange W b) (w : W) :
    up W ha (D.down W hb w) - up W hb (D.down W ha w) = S.bracket a b • w := by
  obtain ⟨u, hu⟩ := D.π_surj w.val
  obtain ⟨x, hx⟩ := (D.exact (D.act a u)).mp (by rw [D.project_act, hu, ha.kill _ w.property])
  obtain ⟨y, hy⟩ := (D.exact (D.act b u)).mp (by rw [D.project_act, hu, hb.kill _ w.property])
  change up W ha (D.dropValue W hb w) - up W hb (D.dropValue W ha w) = _
  rw [D.dropValue_eq W hb hu hy.symm, D.dropValue_eq W ha hu hx.symm]
  apply Subtype.ext
  change a • y - b • x = S.bracket a b • w.val
  apply D.ι_inj
  rw [map_sub, ← D.act_include, ← D.act_include, hx, hy, D.act_comm, hu]

lemma swap_comm (ha : Exchange W a) (hb : Exchange W b) (v : (M ⧸ W) × W) :
    D.swap W ha (D.swap W hb v) - D.swap W hb (D.swap W ha v) = S.bracket a b • v :=
  Prod.ext (D.down_up W ha hb v.1) (D.up_down W ha hb v.2)

omit [Algebra ℚ A] [CharZero K] in
lemma split_support {ψ : A →+* K} (hs : Module.annihilator A M ≤ RingHom.ker ψ) :
    Module.annihilator A ((M ⧸ W) × W) ≤ RingHom.ker ψ := by
  intro r hr
  have hh := Module.mem_annihilator.mp hr
  have hw (v : M) : r • v ∈ W := by
    apply (Submodule.Quotient.mk_eq_zero W).mp
    exact congrArg Prod.fst (hh (Submodule.Quotient.mk v, 0))
  apply (RingHom.ker_isPrime ψ).mem_of_pow_mem 2
  apply hs
  rw [Module.mem_annihilator]
  intro v
  rw [pow_two, mul_smul]
  exact congrArg (fun z : (M ⧸ W) × W => z.2.val) (hh (0, ⟨_, hw v⟩))

include D in
theorem square_bracket [Module.Finite A M] : SquareBracket S M := by
  intro I hfin hsq L _ _ ψ hs x hx y hy
  let U := I • (⊤ : Submodule A M)
  have he (r : A) (hr : r ∈ I) : Exchange U r := by
    refine ⟨fun v => Submodule.smul_mem_smul hr Submodule.mem_top, ?_⟩
    intro w hw
    refine Submodule.smul_induction_on (p := fun v : M => r • v = 0) hw ?_ ?_
    · intro a ha v _
      rw [← mul_smul]
      exact Module.mem_annihilator.mp (hsq (by rw [pow_two]; exact Ideal.mul_mem_mul hr ha)) v
    · intro x y h1 h2
      rw [smul_add, h1, h2, add_zero]
  let : Module.Finite A U := Module.Finite.of_fg (Submodule.FG.smul hfin Module.Finite.fg_top)
  let : Module.Finite A (M ⧸ U) := Module.Finite.quotient A U
  exact finite_commutator (split_support U hs) _ _ _ (D.swap_comm U (he x hx) (he y hy))

end FirstOrderDeform

end Gromov.CurvedNonlinear.Frontier
end
