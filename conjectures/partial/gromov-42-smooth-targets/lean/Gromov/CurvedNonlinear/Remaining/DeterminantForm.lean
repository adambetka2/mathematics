module

public import Gromov.CurvedNonlinear.Remaining.SquareBracket
public import Gromov.CurvedNonlinear.Remaining.ExtremeWeights

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Frontier

open Module Weights

variable {n : ℕ} {A : Type} [CommRing A] [Algebra ℚ A] {K : Type} [Field K]

namespace StarData

variable (S : StarData n A)

lemma anti (a b : A) : S.bracket a b = -S.bracket b a := by
  simp [bracket]

lemma self (a : A) : S.bracket a a = 0 := sub_self _

lemma add_left (a b x : A) : S.bracket (a + b) x = S.bracket a x + S.bracket b x := by
  rw [bracket, star1_add_left, star1_add_right, add_sub_add_comm]; rfl

lemma sub_left (a b x : A) : S.bracket (a - b) x = S.bracket a x - S.bracket b x := by
  simp only [bracket, sub_eq_add_neg, star1_add_left, star1_add_right, star1_neg_left, star1_neg_right]
  abel

lemma mul_left (a b x : A) : S.bracket (a*b) x = a * S.bracket b x + b * S.bracket a x := by
  simp only [bracket, star1_mul_left, star1_mul_right]
  ring

lemma mul_right (a b x : A) : S.bracket a (b*x) = b * S.bracket a x + x * S.bracket a b := by
  rw [anti, mul_left, S.anti x a, S.anti b a]
  ring

def flow (a : A) : End ℚ A :=
  AddMonoidHom.toRatLinearMap {
    toFun := S.bracket a
    map_zero' := S.bracket_zero_right a
    map_add' := by
      intro x y
      rw [anti, add_left, S.anti x a, S.anti y a]
      abel }

lemma flow_apply (a x : A) : S.flow a x = S.bracket a x := rfl

lemma flow_product (a : A) : Connection (S.flow a) (S.flow a) := by
  intro r v
  simp only [smul_eq_mul, flow_apply, mul_right]
  ring

end StarData

structure Minor (A : Type) where
  a : A
  b : A
  c : A
  d : A

namespace Minor

variable (F : Minor A) (S : StarData n A)

def det := F.a * F.d - F.c * F.b

def entries : Ideal A := Ideal.span {F.a, F.b, F.c, F.d}

def errors : Ideal A := Ideal.span {S.bracket F.a F.d - 1, S.bracket F.b F.c - 1,
  S.bracket F.c F.d, S.bracket F.a F.c, S.bracket F.b F.d}

def tangent := F.entries ⊔ F.errors S

def operator := S.flow F.det

def correction := S.star1 F.a F.d - S.star1 F.c F.b

structure Normal (p : A →+* K) : Prop where
  vanishes : F.entries ≤ RingHom.ker p
  ad : p (S.bracket F.a F.d) = 1
  bc : p (S.bracket F.b F.c) = 1
  cd : p (S.bracket F.c F.d) = 0
  ac : p (S.bracket F.a F.c) = 0
  bd : p (S.bracket F.b F.d) = 0

def Rows {M : Type} [AddCommGroup M] [Module A M] (x y : M) : Prop :=
  F.a • x + F.b • y = 0 ∧ F.c • x + F.d • y = 0

def transpose : Minor A := ⟨F.a, F.c, F.b, F.d⟩

def Supported {M : Type} [AddCommGroup M] [Module A M] (x y : M) : Prop :=
  (∀ v : M, ∃ r s : A, v = r • x + s • y) ∧ (F.Rows x y ∨ F.transpose.Rows x y)

def Exclusion (M : Type) [AddCommGroup M] [Module A M] [Nontrivial M] : Prop :=
  ∀ (_ : FirstOrderDeform.{0,0,0} S M) {K : Type} [Field K] [CharZero K] (p : A →+* K),
    (∀ a, p a ≠ 0 → IsUnit a) → RingHom.ker p ≤ (Module.annihilator A M).radical →
      F.Normal S p → ∀ x y : M, ¬F.Supported x y

omit [Algebra ℚ A] in
lemma mem_a : F.a ∈ F.entries := Ideal.subset_span (by simp)
omit [Algebra ℚ A] in
lemma mem_b : F.b ∈ F.entries := Ideal.subset_span (by simp)
omit [Algebra ℚ A] in
lemma mem_c : F.c ∈ F.entries := Ideal.subset_span (by simp)
omit [Algebra ℚ A] in
lemma mem_d : F.d ∈ F.entries := Ideal.subset_span (by simp)

lemma entries_le : F.entries ≤ F.tangent S := le_sup_left
lemma errors_le : F.errors S ≤ F.tangent S := le_sup_right

lemma tangent_fg : (F.tangent S).FG :=
  (Submodule.fg_span (by simp)).sup (Submodule.fg_span (by simp))

lemma Normal.tangent_le {F : Minor A} {S : StarData n A} {p : A →+* K} (h : F.Normal S p) :
    F.tangent S ≤ RingHom.ker p := by
  apply sup_le h.vanishes
  rw [errors, Ideal.span_le]
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    simp [RingHom.mem_ker, h.ad, h.bc, h.cd, h.ac, h.bd]

lemma operator_apply (z : A) : F.operator S z =
    F.a * S.bracket F.d z + F.d * S.bracket F.a z -
    (F.c * S.bracket F.b z + F.b * S.bracket F.c z) := by
  rw [operator, StarData.flow_apply, det, S.sub_left, S.mul_left, S.mul_left]

lemma product : Connection (F.operator S) (F.operator S) := S.flow_product _

lemma range (z : A) : F.operator S z ∈ F.entries := by
  rw [operator_apply]
  exact F.entries.sub_mem
    (F.entries.add_mem (F.entries.mul_mem_right _ F.mem_a) (F.entries.mul_mem_right _ F.mem_d))
    (F.entries.add_mem (F.entries.mul_mem_right _ F.mem_c) (F.entries.mul_mem_right _ F.mem_b))

lemma stable_entries : Stable (F.operator S) (sub F.entries) := fun x _ => F.range S x

lemma stable_tangent : Stable (F.operator S) (sub (F.tangent S)) :=
  fun x _ => F.entries_le S (F.range S x)

lemma stable_error : Stable (F.operator S) (sub (F.entries * F.tangent S)) :=
  stable_product (F.product S) (F.stable_entries S) (F.stable_tangent S)

lemma err_ad : S.bracket F.a F.d - 1 ∈ F.tangent S :=
  F.errors_le S (Ideal.subset_span (by simp))

lemma err_bc : S.bracket F.b F.c - 1 ∈ F.tangent S :=
  F.errors_le S (Ideal.subset_span (by simp))

lemma err_cd : S.bracket F.c F.d ∈ F.tangent S :=
  F.errors_le S (Ideal.subset_span (by simp))

lemma err_ac : S.bracket F.a F.c ∈ F.tangent S :=
  F.errors_le S (Ideal.subset_span (by simp))

lemma err_bd : S.bracket F.b F.d ∈ F.tangent S :=
  F.errors_le S (Ideal.subset_span (by simp))

lemma rate_a :
    shift (F.operator S) (-1) F.a - S.bracket F.a F.b * F.c ∈ F.entries * F.tangent S := by
  let L := F.entries * F.tangent S
  have he : shift (F.operator S) (-1) F.a - S.bracket F.a F.b * F.c =
      F.b * S.bracket F.a F.c - F.a * (S.bracket F.a F.d - 1) := by
    rw [shift_apply, operator_apply, S.self, S.anti F.d F.a, S.anti F.b F.a, S.anti F.c F.a,
      neg_smul, one_smul]
    ring
  rw [he]
  exact L.sub_mem (Ideal.mul_mem_mul F.mem_b (F.err_ac S))
    (Ideal.mul_mem_mul F.mem_a (F.err_ad S))

lemma rate_b :
    shift (F.operator S) 1 F.b - S.bracket F.a F.b * F.d ∈ F.entries * F.tangent S := by
  let L := F.entries * F.tangent S
  have he : shift (F.operator S) 1 F.b - S.bracket F.a F.b * F.d =
      F.b * (S.bracket F.b F.c - 1) - F.a * S.bracket F.b F.d := by
    rw [shift_apply, operator_apply, S.self, S.anti F.d F.b, S.anti F.c F.b, one_smul]
    ring
  rw [he]
  exact L.sub_mem (Ideal.mul_mem_mul F.mem_b (F.err_bc S))
    (Ideal.mul_mem_mul F.mem_a (F.err_bd S))

lemma rate_c : shift (F.operator S) (-1) F.c ∈ F.entries * F.tangent S := by
  let L := F.entries * F.tangent S
  have he : shift (F.operator S) (-1) F.c =
      F.d * S.bracket F.a F.c - F.a * S.bracket F.c F.d -
      F.c * (S.bracket F.b F.c - 1) := by
    rw [shift_apply, operator_apply, S.self, S.anti F.d F.c, neg_smul, one_smul]
    ring
  rw [he]
  exact L.sub_mem (L.sub_mem (Ideal.mul_mem_mul F.mem_d (F.err_ac S))
    (Ideal.mul_mem_mul F.mem_a (F.err_cd S))) (Ideal.mul_mem_mul F.mem_c (F.err_bc S))

lemma rate_d : shift (F.operator S) 1 F.d ∈ F.entries * F.tangent S := by
  let L := F.entries * F.tangent S
  have he : shift (F.operator S) 1 F.d =
      F.d * (S.bracket F.a F.d - 1) - (F.c * S.bracket F.b F.d + F.b * S.bracket F.c F.d) := by
    rw [shift_apply, operator_apply, S.self, one_smul]
    ring
  rw [he]
  exact L.sub_mem (Ideal.mul_mem_mul F.mem_d (F.err_ad S))
    (L.add_mem (Ideal.mul_mem_mul F.mem_c (F.err_bd S)) (Ideal.mul_mem_mul F.mem_b (F.err_cd S)))


lemma constant (r : A) : Pure (F.operator S) (sub F.entries) 0 r := by
  apply Pure.up
  rw [shift_apply, zero_smul, sub_zero]
  exact pure_of_mem (F.range S r)

lemma pure_mul {x : A} {k : ℤ} (hx : x ∈ F.entries)
    (h : Pure (F.operator S) (sub (F.entries * F.tangent S)) k x) (r : A) :
    Pure (F.operator S) (sub (F.entries * F.tangent S)) k (r*x) := by
  have t := (F.constant S r).product h (F.product S) (stable_top _) (F.stable_tangent S)
    (F.stable_error S) (fun _ ha _ hb => Ideal.mul_mem_mul ha hb)
    (fun z _ _ hb => (F.entries * F.tangent S).mul_mem_left z hb)
    Submodule.mem_top (F.entries_le S hx)
  rwa [zero_add, smul_eq_mul] at t

lemma pure_c : Pure (F.operator S) (sub (F.entries * F.tangent S)) (-1) F.c :=
  Pure.up (pure_of_mem (F.rate_c S))

lemma pure_d : Pure (F.operator S) (sub (F.entries * F.tangent S)) 1 F.d :=
  Pure.up (pure_of_mem (F.rate_d S))

lemma pure_a : Pure (F.operator S) (sub (F.entries * F.tangent S)) (-1) F.a := by
  apply Pure.up
  have t := (pure_of_mem (L := sub (F.entries * F.tangent S)) (F.rate_a S)).add
    (F.pure_mul S F.mem_c (F.pure_c S) (S.bracket F.a F.b)) (F.stable_error S)
  rwa [sub_add_cancel] at t

lemma pure_b : Pure (F.operator S) (sub (F.entries * F.tangent S)) 1 F.b := by
  apply Pure.up
  have t := (pure_of_mem (L := sub (F.entries * F.tangent S)) (F.rate_b S)).add
    (F.pure_mul S F.mem_d (F.pure_d S) (S.bracket F.a F.b)) (F.stable_error S)
  rwa [sub_add_cancel] at t

lemma filtration : Filtration (F.operator S) (F.tangent S) := by
  refine ⟨F.product S, fun x => F.entries_le S (F.range S x), ?_⟩
  have he : F.entries * F.tangent S ≤ (F.tangent S)^2 := by
    rw [sq]
    exact mul_le_mul_left (F.entries_le S) _
  have factor : ∀ {x : A} {k : ℤ}, x ∈ F.entries →
      Pure (F.operator S) (sub (F.entries * F.tangent S)) k x → Band 1 k →
      ∀ r, Sum (F.operator S) (sub (F.tangent S ^ 2)) (sub (F.tangent S)) (Band 1) (x*r) := by
    intro x k hx h hk r
    rw [mul_comm]
    exact .one (F.entries_le S (F.entries.mul_mem_left r hx)) hk
      ((F.pure_mul S hx h r).enlarge he)
  intro x hx
  refine Sum.solve (k := 0) ?_ (stable_power (F.product S) (F.stable_tangent S) _)
    (F.stable_tangent S) (Band.zero _) hx
  rw [shift_apply, zero_smul, sub_zero, F.operator_apply]
  have hn : Band 1 (-1) := by norm_num [Band]
  have hp : Band 1 1 := by norm_num [Band]
  exact ((factor F.mem_a (F.pure_a S) hn _).add (factor F.mem_d (F.pure_d S) hp _)).sub
    ((factor F.mem_c (F.pure_c S) hn _).add (factor F.mem_b (F.pure_b S) hp _))

lemma pure_det {L : Ideal A} : Pure (F.operator S) (sub L) 0 F.det := by
  apply Pure.up
  rw [shift_apply, operator, StarData.flow_apply, S.self, zero_smul, sub_zero]
  exact pure_of_mem L.zero_mem

end Minor

end Gromov.CurvedNonlinear.Frontier
end
