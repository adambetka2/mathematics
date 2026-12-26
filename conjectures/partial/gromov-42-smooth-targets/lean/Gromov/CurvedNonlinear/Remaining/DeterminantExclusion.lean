module

public import Gromov.CurvedNonlinear.Remaining.LiftedAction
public import Mathlib.Tactic.Module

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Frontier

open Module Weights

variable {n : ℕ} {A : Type} [CommRing A] [Algebra ℚ A] {K : Type} [Field K]

variable {M : Type} [AddCommGroup M] [Module A M] {S : StarData n A}

namespace Minor

open Weights.Filtration

variable {F : Minor A} {x y : M}

omit [Algebra ℚ A] in
lemma Rows.det_zero (h : F.Rows x y) : F.det • x = 0 ∧ F.det • y = 0 := by
  constructor
  · rw [show F.det • x = F.d • (F.a • x + F.b • y) - F.b • (F.c • x + F.d • y) by
      unfold det; module, h.1, h.2, smul_zero, smul_zero, sub_zero]
  · rw [show F.det • y = F.a • (F.c • x + F.d • y) - F.c • (F.a • x + F.b • y) by
      unfold det; module, h.1, h.2, smul_zero, smul_zero, sub_zero]

omit [Algebra ℚ A] in
lemma Supported.annihilator (h : F.Supported x y) : F.det ∈ Module.annihilator A M := by
  have he : F.det • x = 0 ∧ F.det • y = 0 := by
    rcases h.2 with g | g
    · exact g.det_zero
    · simpa only [det, transpose, mul_comm F.b F.c] using g.det_zero
  apply Module.mem_annihilator.mpr
  intro v
  obtain ⟨r,s,rfl⟩ := h.1 v
  rw [smul_add, smul_comm F.det r, smul_comm F.det s, he.1, he.2, smul_zero, smul_zero, zero_add]

variable (D : FirstOrderDeform.{0,0,0} S M)

lemma Rows.lift (h : F.Rows x y) {u v : D.Mtilde} (hu : D.π u = x) (hv : D.π v = y) :
    ∃ z w, D.ι z = D.act F.a u + D.act F.b v ∧ D.ι w = D.act F.c u + D.act F.d v := by
  obtain ⟨z, hz⟩ := (D.exact (D.act F.a u + D.act F.b v)).mp (by
    rw [map_add, D.project_act, D.project_act, hu, hv, h.1])
  obtain ⟨w, hw⟩ := (D.exact (D.act F.c u + D.act F.d v)).mp (by
    rw [map_add, D.project_act, D.project_act, hu, hv, h.2])
  exact ⟨z, w, hz, hw⟩

variable [Module ℚ M] (hq : F.det ∈ Module.annihilator A M)

lemma extract_formula (v : D.Mtilde) :
    D.ι (D.extract hq (F.correction S) (D.π v)) =
      D.act F.a (D.act F.d v) - D.act F.c (D.act F.b v) := by
  rw [D.extract_eq, D.compose_act, D.compose_act, det, correction, D.sub_act, sub_smul, map_sub]
  abel

lemma rows_action (h : F.Rows x y) :
    ∃ z w, D.extract hq (F.correction S) x = F.d • z - F.b • w +
        (S.bracket F.a F.d • x + S.bracket F.b F.c • x + S.bracket F.b F.d • y) ∧
      D.extract hq (F.correction S) y = F.a • w - F.c • z - S.bracket F.a F.c • x := by
  obtain ⟨u, rfl⟩ := D.π_surj x
  obtain ⟨v, rfl⟩ := D.π_surj y
  obtain ⟨z, w, hz, hw⟩ := h.lift D (u := u) (v := v) rfl rfl
  refine ⟨z, w, D.ι_inj ?_, D.ι_inj ?_⟩
  · rw [extract_formula, map_add, map_sub, ← D.act_include, ← D.act_include, hz, hw,
      D.act_add, D.act_add, map_add, map_add, ← D.act_comm, ← D.act_comm, ← D.act_comm]
    abel
  · rw [extract_formula, map_sub, map_sub, ← D.act_include, ← D.act_include, hw, hz,
      D.act_add, D.act_add, ← D.act_comm]
    abel

lemma columns_action (h : F.transpose.Rows x y) :
    ∃ z w, D.extract hq (F.correction S) x = F.d • z - F.c • w +
        (S.bracket F.a F.d • x + S.bracket F.c F.d • y) ∧
      D.extract hq (F.correction S) y = F.a • w - F.b • z - S.bracket F.a F.b • x +
        S.bracket F.b F.c • y := by
  obtain ⟨u, rfl⟩ := D.π_surj x
  obtain ⟨v, rfl⟩ := D.π_surj y
  obtain ⟨z, w, hz, hw⟩ := h.lift D (u := u) (v := v) rfl rfl
  simp only [transpose] at hz hw
  refine ⟨z, w, D.ι_inj ?_, D.ι_inj ?_⟩
  · rw [extract_formula, map_add, map_sub, ← D.act_include, ← D.act_include, hz, hw,
      D.act_add, D.act_add, map_add, ← D.act_comm, ← D.act_comm]
    abel
  · rw [extract_formula, map_add, map_sub, map_sub, ← D.act_include, ← D.act_include, hw, hz,
      D.act_add, D.act_add, ← D.act_comm, ← D.act_comm]
    abel


variable [IsScalarTower ℚ A M]

lemma level_one {I : Ideal A} {a : A} (h : a ∈ I) (v : M) : a • v ∈ level I M 1 :=
  level_mem (by rwa [pow_one] : a ∈ I^1) v

lemma constant_product {k : ℤ} {H : End ℚ M} (h : Connection (F.operator S) H)
    (hx : Pure H (level (F.tangent S) M 1) k x) (r : A) :
    Pure H (level (F.tangent S) M 1) k (r • x) := by
  have t := (F.constant S r).product hx h (stable_top _) (stable_top _)
    ((F.filtration S).stable_level h 1) (fun _ ha v _ => level_one (F.entries_le S ha) v)
    (fun z _ _ hb => ((F.tangent S ^ 1) • (⊤ : Submodule A M)).smul_mem z hb)
    Submodule.mem_top Submodule.mem_top
  rwa [zero_add] at t

lemma first_module (h : F.Supported x y) (v : M) :
    Sum (D.extract hq (F.correction S)) (level (F.tangent S) M 1) ⊤ (Band 2) v := by
  let H := D.extract hq (F.correction S)
  let L := level (F.tangent S) M 1
  have hp : Connection (F.operator S) H := D.extract_product hq _
  have hs : Stable H L := (F.filtration S).stable_level hp 1
  have ha (u : M) : F.a • u ∈ L := level_one (F.entries_le S F.mem_a) u
  have hb (u : M) : F.b • u ∈ L := level_one (F.entries_le S F.mem_b) u
  have hc (u : M) : F.c • u ∈ L := level_one (F.entries_le S F.mem_c) u
  have hd (u : M) : F.d • u ∈ L := level_one (F.entries_le S F.mem_d) u
  obtain ⟨r, s, rfl⟩ := h.1 v
  rcases h.2 with g | g
  · obtain ⟨z, w, hz, hw⟩ := rows_action D hq g
    have hx : Pure H L 2 x := by
      apply Pure.up
      apply pure_of_mem
      rw [shift_apply, show H x = _ from hz, two_smul]
      have ht := L.add_mem (L.sub_mem (hd z) (hb w)) (L.add_mem (L.add_mem
        (level_one (F.err_ad S) x) (level_one (F.err_bc S) x)) (level_one (F.err_bd S) y))
      rw [sub_smul, one_smul, sub_smul, one_smul] at ht
      convert ht using 1
      abel
    have hy : Pure H L 0 y := by
      apply Pure.up
      apply pure_of_mem
      rw [shift_apply, show H y = _ from hw, zero_smul, sub_zero]
      exact L.sub_mem (L.sub_mem (ha w) (hc z)) (level_one (F.err_ac S) x)
    exact .add (.one Submodule.mem_top (by norm_num [Band] : Band 2 2) (constant_product hp hx r))
      (.one Submodule.mem_top (Band.zero _) (constant_product hp hy s))
  · obtain ⟨z, w, hz, hw⟩ := columns_action D hq g
    have hx : Pure H L 1 x := by
      apply Pure.up
      apply pure_of_mem
      rw [shift_apply, show H x = _ from hz, one_smul]
      have ht := L.add_mem (L.sub_mem (hd z) (hc w))
        (L.add_mem (level_one (F.err_ad S) x) (level_one (F.err_cd S) y))
      rw [sub_smul, one_smul] at ht
      convert ht using 1
      abel
    have hy : Pure H L 1 y := by
      apply Pure.up
      have ht : shift H 1 y + S.bracket F.a F.b • x ∈ L := by
        rw [shift_apply, show H y = _ from hw, one_smul]
        have ht := L.add_mem (L.sub_mem (ha w) (hb z)) (level_one (F.err_bc S) y)
        rw [sub_smul, one_smul] at ht
        convert ht using 1
        abel
      have hu := (pure_of_mem ht).sub (constant_product hp hx (S.bracket F.a F.b)) hs
      rwa [add_sub_cancel_right] at hu
    have h₁ : Band 2 1 := by norm_num [Band]
    exact .add (.one Submodule.mem_top h₁ (constant_product hp hx r))
      (.one Submodule.mem_top h₁ (constant_product hp hy s))


lemma inconsistent [Nontrivial M] [CharZero K] {p : A →+* K} (hn : F.Normal S p)
    (hu : ∀ a, p a ≠ 0 → IsUnit a) (hr : RingHom.ker p ≤ (Module.annihilator A M).radical)
    (h : F.Supported x y) (D : FirstOrderDeform.{0,0,0} S M) : False := by
  obtain ⟨j, hj⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (hn.tangent_le.trans hr)
    (F.tangent_fg S)
  let m := (j+1)+(j+1)+(j+1)
  have he : F.tangent S ^ (j+1) ≤ Module.annihilator A M :=
    (Ideal.pow_le_pow_right (by omega : j ≤ j+1)).trans hj
  have hm : F.tangent S ^ m ≤ Module.annihilator A M :=
    (Ideal.pow_le_pow_right (by unfold m; omega : j ≤ m)).trans hj
  have hk : ∀ a ∈ F.tangent S ^ m, ∀ v, D.act a v = 0 := by
    intro a ha v
    unfold m at ha
    rw [pow_add, pow_add] at ha
    exact D.high_act he ha v
  let H := D.extract h.annihilator (F.correction S)
  have prod : Connection (F.operator S) H := D.extract_product _ _
  have act : Action (F.operator S) H (F.tangent S ^ m) :=
    ⟨prod, fun _ ha => Module.mem_annihilator.mp (hm ha), m+2,
      (F.filtration S).module_split prod (first_module D h.annihilator h) m
        (fun _ ha => Module.mem_annihilator.mp (hm ha))⟩
  obtain ⟨b, hb⟩ := act.bounded
  obtain ⟨i, k, u, v, hi, hq', le⟩ := exists_edges hb
  have h₂ : 2 ≤ m := by unfold m; omega
  have ei : i = 2 := edge_value D hn hu h₂ h.annihilator act hk hi
  have ek : k = 0 := edge_value D hn hu h₂ h.annihilator act hk hq'
  omega

omit [Module ℚ M] [IsScalarTower ℚ A M] in
theorem exclusion (F : Minor A) (S : StarData n A) (M : Type) [AddCommGroup M] [Module A M]
    [Nontrivial M] : F.Exclusion S M := by
  intro D K _ _ p hu hr hn x y h
  let : Module ℚ M := Module.compHom M (algebraMap ℚ A)
  exact inconsistent hn hu hr h D

end Minor

end Gromov.CurvedNonlinear.Frontier
end
