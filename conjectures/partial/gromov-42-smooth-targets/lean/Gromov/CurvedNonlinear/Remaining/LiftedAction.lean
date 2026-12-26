module

public import Gromov.CurvedNonlinear.Remaining.OrderedDeterminant

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Frontier

open Module Weights

variable {n : ℕ} {A : Type} [CommRing A] [Algebra ℚ A] {K : Type} [Field K]

variable {M : Type} [AddCommGroup M] [Module A M] {S : StarData n A}

namespace FirstOrderDeform

variable (D : FirstOrderDeform.{0,0,0} S M) {a b : A}

lemma sum_act (a b : A) (v : D.Mtilde) : D.act (a+b) v = D.act a v + D.act b v := by
  unfold act
  rw [← add_smul]
  congr 1
  ext <;> simp

lemma neg_act (a : A) (v : D.Mtilde) : D.act (-a) v = - D.act a v := by
  unfold act
  rw [← neg_smul]
  congr 1
  ext <;> simp

lemma sub_act (a b : A) (v : D.Mtilde) : D.act (a-b) v = D.act a v - D.act b v := by
  rw [sub_eq_add_neg, D.sum_act, D.neg_act, sub_eq_add_neg]

lemma compose_act (a b : A) (v : D.Mtilde) :
    D.act a (D.act b v) = D.act (a*b) v + D.ι (S.star1 a b • D.π v) := by
  have he : (⟨a,0⟩ : StarData.DualDeform S) * ⟨b,0⟩ =
      ⟨a*b,0⟩ + S.T * ⟨S.star1 a b,0⟩ := by
    rw [S.T_mul]
    ext <;> simp
  unfold act
  rw [← mul_smul, he, add_smul, mul_smul, D.T_smul, D.π_smul]

lemma high_act {J : Ideal A} (hJ : J ≤ Module.annihilator A M)
    (ha : a ∈ J*J*J) (v : D.Mtilde) : D.act a v = 0 := by
  refine Submodule.mul_induction_on (C := fun a => D.act a v = 0) ha ?_ ?_
  · intro x hx y hy
    have hs : S.star1 x y ∈ J := by
      refine Submodule.mul_induction_on (C := fun x => S.star1 x y ∈ J) hx ?_ ?_
      · intro r hr s ht
        rw [S.star1_mul_left]
        exact J.add_mem (J.mul_mem_right _ hr) (J.mul_mem_right _ ht)
      · intro r s hr ht
        rw [S.star1_add_left]
        exact J.add_mem hr ht
    obtain ⟨w, hw⟩ := (D.exact (D.act y v)).mp (by
      rw [D.project_act, Module.mem_annihilator.mp (hJ hy)])
    have he := D.compose_act x y v
    rw [← hw, D.act_include, Module.mem_annihilator.mp (hJ (Ideal.mul_le_left hx)),
      Module.mem_annihilator.mp (hJ hs), map_zero, add_zero] at he
    exact he.symm
  · intro r s hr ht
    rw [D.sum_act, hr, ht, add_zero]

lemma descends (ha : a ∈ Module.annihilator A M) (x : M) :
    ∃ y : M, ∀ v : D.Mtilde, D.π v = x → D.ι y = D.act a v := by
  obtain ⟨u, hu⟩ := D.π_surj x
  obtain ⟨y, hy⟩ := (D.exact (D.act a u)).mp (by
    rw [D.project_act, Module.mem_annihilator.mp ha])
  refine ⟨y, fun v hv => ?_⟩
  obtain ⟨w, hw⟩ := (D.exact (u-v)).mp (by rw [map_sub, hu, hv, sub_self])
  rw [hy, ← sub_eq_zero, ← D.act_sub, ← hw, D.act_include, Module.mem_annihilator.mp ha, map_zero]

def coefficient (ha : a ∈ Module.annihilator A M) (x : M) : M := (D.descends ha x).choose

lemma coefficient_eq (ha : a ∈ Module.annihilator A M) (v : D.Mtilde) :
    D.ι (D.coefficient ha (D.π v)) = D.act a v :=
  (D.descends ha _).choose_spec v rfl

def extract [Module ℚ M] (ha : a ∈ Module.annihilator A M) (b : A) : End ℚ M :=
  AddMonoidHom.toRatLinearMap {
    toFun := fun x => D.coefficient ha x + b • x
    map_zero' := by
      have hz := D.coefficient_eq ha 0
      rw [map_zero, act, smul_zero, ← map_zero D.ι] at hz
      rw [D.ι_inj hz, smul_zero, add_zero]
    map_add' := by
      intro x y
      obtain ⟨v, rfl⟩ := D.π_surj x
      obtain ⟨w, rfl⟩ := D.π_surj y
      have h := D.coefficient_eq ha (v+w)
      rw [D.act_add, ← D.coefficient_eq ha v, ← D.coefficient_eq ha w, ← map_add, map_add D.π] at h
      rw [D.ι_inj h, smul_add, add_add_add_comm] }

lemma extract_eq [Module ℚ M] (ha : a ∈ Module.annihilator A M) (b : A) (v : D.Mtilde) :
    D.ι (D.extract ha b (D.π v)) = D.act a v + D.ι (b • D.π v) := by
  change D.ι (D.coefficient ha _ + b • D.π v) = _
  rw [map_add, D.coefficient_eq]

lemma extract_product [Module ℚ M] (ha : a ∈ Module.annihilator A M) (b : A) :
    Connection (S.flow a) (D.extract ha b) := by
  intro r x
  obtain ⟨v, rfl⟩ := D.π_surj x
  apply D.ι_inj
  rw [map_add, ← D.act_include r, D.extract_eq, ← D.project_act, D.extract_eq,
    D.act_add, D.act_include, sub_eq_iff_eq_add.mp (D.act_comm a r v),
    D.project_act, smul_comm b r, add_assoc, StarData.flow_apply]

end FirstOrderDeform


namespace Minor

variable {F : Minor A} {p : A →+* K} {m : ℕ} [Module ℚ M] {H : End ℚ M}
    {s : Bool} {k : ℤ} {x : M}

lemma lower_pair (D : FirstOrderDeform.{0,0,0} S M)
    (act : Action (F.operator S) H (F.tangent S ^ m)) (he : Edge H s k x)
    {v : D.Mtilde} (hv : D.π v = x)
    {a b : A} {i j : ℤ} (hi : Before s i 0) (hj : Before s 0 j)
    (ha : F.weight S m i a) (hb : F.weight S m j b) :
    ∃ y, Lower H s k y ∧ D.act (a*b) v + D.ι (S.star1 a b • x) = D.ι y := by
  obtain ⟨w, hw⟩ := (D.exact (D.act b v)).mp (by
    rw [D.project_act, hv, he.positive act hj hb])
  refine ⟨a • w, he.negative act hi ha w, ?_⟩
  rw [← hv, ← D.compose_act, ← hw, D.act_include]

lemma Ordered.lower (D : FirstOrderDeform.{0,0,0} S M)
    (act : Action (F.operator S) H (F.tangent S ^ m)) (he : Edge H s k x)
    (hkill : ∀ a ∈ F.tangent S ^ m, ∀ v, D.act a v = 0)
    {v : D.Mtilde} (hv : D.π v = x)
    {r : A} {u w : K} (h : F.Ordered S p m r u w) :
    ∃ b y, p b = (if s then u else w) ∧ Lower H s k y ∧
      D.act r v + D.ι (b • x) = D.ι y := by
  induction h with
  | @small r hr =>
    exact ⟨0, 0, by simp, .zero, by rw [hkill r hr, zero_smul, zero_add]⟩
  | @pair a b i j hi hj ha hb =>
    cases s
    · refine ⟨S.star1 b a, ?_⟩
      obtain ⟨y, hy, eq⟩ := lower_pair D act he hv (show Before false j 0 from hj)
        (show Before false 0 i from hi) hb ha
      exact ⟨y, rfl, hy, by rw [mul_comm a b, eq]⟩
    · obtain ⟨y, hy, eq⟩ := lower_pair D act he hv (show Before true i 0 from hi)
        (show Before true 0 j from hj) ha hb
      exact ⟨_, y, rfl, hy, eq⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨b, y, hb, hy, e₁⟩ := h₁
    obtain ⟨c, z, hc, hz, e₂⟩ := h₂
    exact ⟨b+c, y+z, by rw [map_add, hb, hc]; cases s <;> rfl, hy.add hz,
      by rw [D.sum_act, add_smul, map_add, add_add_add_comm, e₁, e₂, map_add]⟩
  | neg _ ih =>
    obtain ⟨b, y, hb, hy, e⟩ := ih
    exact ⟨-b, -y, by rw [map_neg, hb]; cases s <;> rfl, hy.neg,
      by rw [D.neg_act, neg_smul, map_neg, ← neg_add, e, map_neg]⟩

lemma edge_value [CharZero K] (D : FirstOrderDeform.{0,0,0} S M)
    (hn : F.Normal S p) (hu : ∀ a, p a ≠ 0 → IsUnit a) (hm : 2 ≤ m)
    (hq : F.det ∈ Module.annihilator A M)
    (act : Action (F.operator S) (D.extract hq (F.correction S)) (F.tangent S ^ m))
    (hkill : ∀ a ∈ F.tangent S ^ m, ∀ v, D.act a v = 0)
    (he : Edge (D.extract hq (F.correction S)) s k x) : k = if s then 0 else 2 := by
  obtain ⟨v, hv⟩ := D.π_surj x
  obtain ⟨b, y, hb, hy, eq⟩ := (ordered_det hn hu hm).lower D act he hkill hv
  have hc := D.extract_eq hq (F.correction S) v
  rw [hv, he.eigen] at hc
  have hz : ((k : A) + b - F.correction S) • x = y := by
    apply D.ι_inj
    rw [sub_smul, add_smul, Int.cast_smul_eq_zsmul, map_sub, map_add, hc, ← eq]
    abel
  have hp : ∀ a, p (F.operator S a) = 0 := fun a => hn.vanishes (F.range S a)
  have hi : F.tangent S ^ m ≤ RingHom.ker p := by
    apply le_trans _ hn.tangent_le
    exact Ideal.pow_le_self (by omega)
  rw [← hz] at hy
  have ht := he.scalar act ((F.filtration S).power m) hp hi hu ((F.filtration S).split m _) hy
  rw [map_sub, map_add, map_intCast, hb] at ht
  cases s
  · have eq2 : (k : K) = 2 := by simp only [Bool.false_eq_true, ite_false] at ht; linear_combination ht
    exact_mod_cast eq2
  · have eq0 : (k : K) = 0 := by simp only [ite_true] at ht; linear_combination ht
    exact_mod_cast eq0

end Minor

end Gromov.CurvedNonlinear.Frontier
end
