module

public import conway99.statement
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.ZMod.Basic

/-!
# Unconditional Non-Existence of Cayley Graph Realizations of Conway's 99-Graph

This module proves the showstopper unconditional theorem that **NO Cayley graph on ANY group of
order 99 is a Conway 99-graph**:

1. **Part A — Classification of Groups of Order 99 (`order_99_is_abelian`,
   `order_99_sylow_prod_equiv`):**
   Using Sylow's theorems (`n₁₁ ∣ 9, n₁₁ ≡ 1 (mod 11) ⇒ n₁₁ = 1`;
   `n₃ ∣ 11, n₃ ≡ 1 (mod 3) ⇒ n₃ = 1`) and the commutativity of groups of order `p²`,
   EVERY group `G` of order `99` is commutative and canonically isomorphic to `P9 × P11`,
   where `P9` has order `9` (either cyclic `ℤ/9ℤ` or elementary abelian `ℤ/3ℤ × ℤ/3ℤ`) and
   `P11` is cyclic of order `11`.

2. **Part B — Unconditional Non-Existence (`no_cayley_conway99`):**
   For any finite group `G` of order `99` and any symmetric, identity-free connection set
   `S : Finset G` (`1 ∉ S`, `∀ s ∈ S, s⁻¹ ∈ S`), `¬ IsConway99 (cayleyGraph S)`:
   - Via an exact fiber-convolution identity for any quotient homomorphism `π : G → Q`,
     every index-3 subgroup `H ≤ G` satisfies `|S ∩ H| = 2` (from `(14 - 2d)² + 2d² = 78 - (14 - 2d)`,
     whose unique integer solution is `d = 6`, `d₀ = 2`).
   - **Elementary abelian case (`P9 ≅ ℤ/3ℤ × ℤ/3ℤ`):** `G` is covered by four index-3 subgroups
     `H₁, H₂, H₃, H₄`, forcing `14 = |S| ≤ ∑_{r=1}^4 |S ∩ H_r| = 8`, contradiction.
   - **Cyclic case (`P9 ≅ ℤ/9ℤ`):** the 9-coset counts `f : ZMod 9 → ℕ` satisfy `f(-r) = f(r)`,
     `f 0 + 2 * f 3 = 2`, `f 1 + f 4 + f 7 = 6`, and the `k = 0` and `k = 1` convolution
     equations have zero natural-number solutions.
-/

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

section Order99Groups

/-- A Sylow 3-subgroup of a group of order 99 has order 9 and index 11. -/
private lemma sylow3_card_and_index {G : Type*} [Group G] [Fintype G]
    (hcard : Fintype.card G = 99) (P : Sylow 3 G) :
    Nat.card P = 9 ∧ P.index = 11 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hG : Nat.card G = 99 := by rw [Nat.card_eq_fintype_card, hcard]
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp P.isPGroup
  have hmul : Nat.card P * P.index = 99 := by
    rw [← hG]
    exact Subgroup.card_mul_index P.toSubgroup
  have hnotdvd : ¬ (3 ∣ P.index) := P.not_dvd_index
  have ha_le : a ≤ 2 := by
    by_contra h
    have h27 : 27 ∣ Nat.card P := by
      rw [ha]
      exact pow_dvd_pow 3 (by omega : 3 ≤ a)
    have h27G : 27 ∣ 99 := dvd_trans h27 ⟨P.index, hmul.symm⟩
    omega
  have ha_ge : 2 ≤ a := by
    by_contra h
    have hcases : a = 0 ∨ a = 1 := by omega
    rcases hcases with rfl | rfl
    · rw [ha] at hmul
      have : P.index = 99 := by omega
      exact hnotdvd ⟨33, by omega⟩
    · rw [ha] at hmul
      have : P.index = 33 := by omega
      exact hnotdvd ⟨11, by omega⟩
  have ha2 : a = 2 := by omega
  subst ha2
  have hP9 : Nat.card P = 9 := by simpa using ha
  rw [hP9] at hmul
  exact ⟨hP9, by omega⟩

/-- A Sylow 11-subgroup of a group of order 99 has order 11 and index 9. -/
private lemma sylow11_card_and_index {G : Type*} [Group G] [Fintype G]
    (hcard : Fintype.card G = 99) (P : Sylow 11 G) :
    Nat.card P = 11 ∧ P.index = 9 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hG : Nat.card G = 99 := by rw [Nat.card_eq_fintype_card, hcard]
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp P.isPGroup
  have hmul : Nat.card P * P.index = 99 := by
    rw [← hG]
    exact Subgroup.card_mul_index P.toSubgroup
  have hnotdvd : ¬ (11 ∣ P.index) := P.not_dvd_index
  have ha_le : a ≤ 1 := by
    by_contra h
    have h121 : 121 ∣ Nat.card P := by
      rw [ha]
      exact pow_dvd_pow 11 (by omega : 2 ≤ a)
    have h121G : 121 ∣ 99 := dvd_trans h121 ⟨P.index, hmul.symm⟩
    omega
  have ha_ge : 1 ≤ a := by
    by_contra h
    have ha0 : a = 0 := by omega
    subst ha0
    rw [ha] at hmul
    have : P.index = 99 := by omega
    exact hnotdvd ⟨9, by omega⟩
  have ha1 : a = 1 := by omega
  subst ha1
  have hP11 : Nat.card P = 11 := by simpa using ha
  rw [hP11] at hmul
  exact ⟨hP11, by omega⟩

/-- Every group of order 99 has a unique (hence normal) Sylow 3-subgroup. -/
private lemma subsingleton_sylow3_of_card_99 {G : Type*} [Group G] [Fintype G]
    (hcard : Fintype.card G = 99) : Subsingleton (Sylow 3 G) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨P⟩ := Sylow.nonempty (p := 3) (G := G)
  have hidx : P.index = 11 := (sylow3_card_and_index hcard P).2
  have hdvd : Nat.card (Sylow 3 G) ∣ 11 := hidx ▸ P.card_dvd_index
  have hmod : Nat.card (Sylow 3 G) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 G
  have hpos : 0 < Nat.card (Sylow 3 G) := Nat.card_pos
  have hle : Nat.card (Sylow 3 G) ≤ 11 := Nat.le_of_dvd (by decide) hdvd
  have h1 : Nat.card (Sylow 3 G) = 1 := by
    rw [Nat.ModEq] at hmod
    have hcases : Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 11 := by
      obtain ⟨k, hk⟩ := hdvd
      have hk_pos : 0 < k := by
        by_contra hk0
        have : k = 0 := by omega
        subst this; omega
      have hk_le : k ≤ 11 := by nlinarith
      interval_cases k <;> omega
    rcases hcases with h | h
    · exact h
    · rw [h] at hmod; norm_num at hmod
  exact Finite.card_le_one_iff_subsingleton.mp (by omega)

/-- Every group of order 99 has a unique (hence normal) Sylow 11-subgroup. -/
private lemma subsingleton_sylow11_of_card_99 {G : Type*} [Group G] [Fintype G]
    (hcard : Fintype.card G = 99) : Subsingleton (Sylow 11 G) := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨P⟩ := Sylow.nonempty (p := 11) (G := G)
  have hidx : P.index = 9 := (sylow11_card_and_index hcard P).2
  have hdvd : Nat.card (Sylow 11 G) ∣ 9 := hidx ▸ P.card_dvd_index
  have hmod : Nat.card (Sylow 11 G) ≡ 1 [MOD 11] := card_sylow_modEq_one 11 G
  have hpos : 0 < Nat.card (Sylow 11 G) := Nat.card_pos
  have hle : Nat.card (Sylow 11 G) ≤ 9 := Nat.le_of_dvd (by decide) hdvd
  have h1 : Nat.card (Sylow 11 G) = 1 := by
    rw [Nat.ModEq] at hmod
    omega
  exact Finite.card_le_one_iff_subsingleton.mp (by omega)

/-- **Sylow Direct-Product Decomposition of Groups of Order 99:**
Every group `G` of order `99` has normal Sylow subgroups `P9` (order `9`) and `P11` (order `11`)
such that `G ≃* P9 × P11`. -/
theorem order_99_sylow_prod_equiv {G : Type*} [Group G] [Fintype G]
    (hcard : Fintype.card G = 99) :
    ∃ (P9 P11 : Subgroup G),
      P9.Normal ∧ P11.Normal ∧
      Nat.card P9 = 9 ∧ Nat.card P11 = 11 ∧
      Nonempty (G ≃* P9 × P11) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have : Subsingleton (Sylow 3 G) := subsingleton_sylow3_of_card_99 hcard
  have : Subsingleton (Sylow 11 G) := subsingleton_sylow11_of_card_99 hcard
  obtain ⟨S9⟩ := Sylow.nonempty (p := 3) (G := G)
  obtain ⟨S11⟩ := Sylow.nonempty (p := 11) (G := G)
  have hN9 : S9.toSubgroup.Normal := S9.normal_of_subsingleton
  have hN11 : S11.toSubgroup.Normal := S11.normal_of_subsingleton
  have hcard9 : Nat.card S9 = 9 := (sylow3_card_and_index hcard S9).1
  have hcard11 : Nat.card S11 = 11 := (sylow11_card_and_index hcard S11).1
  have hdisj : ∀ x : G, x ∈ S9.toSubgroup → x ∈ S11.toSubgroup → x = 1 := by
    intro x hx9 hx11
    have hd9 : orderOf (⟨x, hx9⟩ : S9.toSubgroup) ∣ Nat.card S9.toSubgroup := orderOf_dvd_natCard _
    have hd11 : orderOf (⟨x, hx11⟩ : S11.toSubgroup) ∣ Nat.card S11.toSubgroup :=
      orderOf_dvd_natCard _
    change orderOf (⟨x, hx9⟩ : S9.toSubgroup) ∣ Nat.card S9 at hd9
    change orderOf (⟨x, hx11⟩ : S11.toSubgroup) ∣ Nat.card S11 at hd11
    rw [hcard9, Subgroup.orderOf_mk] at hd9
    rw [hcard11, Subgroup.orderOf_mk] at hd11
    have hcop : Nat.Coprime 9 11 := by decide
    have h1 : orderOf x = 1 := Nat.eq_one_of_dvd_one (by
      have := Nat.dvd_gcd hd9 hd11
      rwa [hcop.gcd_eq_one] at this)
    exact orderOf_eq_one_iff.mp h1
  have hcomm : ∀ (a : S9.toSubgroup) (b : S11.toSubgroup), (a : G) * (b : G) = (b : G) * (a : G) := by
    intro a b
    let c : G := (a : G) * (b : G) * (a : G)⁻¹ * (b : G)⁻¹
    have hc9 : c ∈ S9.toSubgroup := by
      have hconj : (b : G) * (a : G)⁻¹ * (b : G)⁻¹ ∈ S9.toSubgroup :=
        hN9.conj_mem _ (S9.toSubgroup.inv_mem a.2) (b : G)
      have hmul : (a : G) * ((b : G) * (a : G)⁻¹ * (b : G)⁻¹) ∈ S9.toSubgroup :=
        S9.toSubgroup.mul_mem a.2 hconj
      simpa [c, mul_assoc] using hmul
    have hc11 : c ∈ S11.toSubgroup := by
      have hconj : (a : G) * (b : G) * (a : G)⁻¹ ∈ S11.toSubgroup :=
        hN11.conj_mem _ b.2 (a : G)
      exact S11.toSubgroup.mul_mem hconj (S11.toSubgroup.inv_mem b.2)
    have hc1 : c = 1 := hdisj c hc9 hc11
    have hstep : (a : G) * (b : G) * (a : G)⁻¹ = (b : G) := by
      calc (a : G) * (b : G) * (a : G)⁻¹ = c * (b : G) := by simp [c]
        _ = 1 * (b : G) := by rw [hc1]
        _ = (b : G) := one_mul _
    calc (a : G) * (b : G) = ((a : G) * (b : G) * (a : G)⁻¹) * (a : G) := by group
      _ = (b : G) * (a : G) := by rw [hstep]
  let f : S9.toSubgroup × S11.toSubgroup →* G :=
    { toFun := fun p => (p.1 : G) * (p.2 : G)
      map_one' := by simp
      map_mul' := fun p q => by
        change ((p.1 : G) * (q.1 : G)) * ((p.2 : G) * (q.2 : G)) =
          ((p.1 : G) * (p.2 : G)) * ((q.1 : G) * (q.2 : G))
        calc ((p.1 : G) * (q.1 : G)) * ((p.2 : G) * (q.2 : G))
            = (p.1 : G) * ((q.1 : G) * (p.2 : G)) * (q.2 : G) := by group
          _ = (p.1 : G) * ((p.2 : G) * (q.1 : G)) * (q.2 : G) := by rw [hcomm q.1 p.2]
          _ = ((p.1 : G) * (p.2 : G)) * ((q.1 : G) * (q.2 : G)) := by group }
  have hinj : Function.Injective f := by
    intro p q hpq
    change (p.1 : G) * (p.2 : G) = (q.1 : G) * (q.2 : G) at hpq
    have hmem : (q.1 : G)⁻¹ * (p.1 : G) = (q.2 : G) * (p.2 : G)⁻¹ := by
      calc (q.1 : G)⁻¹ * (p.1 : G)
          = (q.1 : G)⁻¹ * ((p.1 : G) * (p.2 : G)) * (p.2 : G)⁻¹ := by group
        _ = (q.1 : G)⁻¹ * ((q.1 : G) * (q.2 : G)) * (p.2 : G)⁻¹ := by rw [hpq]
        _ = (q.2 : G) * (p.2 : G)⁻¹ := by group
    have h1 : (q.1 : G)⁻¹ * (p.1 : G) = 1 :=
      hdisj _ (S9.toSubgroup.mul_mem (S9.toSubgroup.inv_mem q.1.2) p.1.2)
        (hmem ▸ S11.toSubgroup.mul_mem q.2.2 (S11.toSubgroup.inv_mem p.2.2))
    have h1_eq : (p.1 : G) = (q.1 : G) := by
      calc (p.1 : G) = (q.1 : G) * ((q.1 : G)⁻¹ * (p.1 : G)) := by group
        _ = (q.1 : G) * 1 := by rw [h1]
        _ = (q.1 : G) := mul_one _
    have h2_eq : (p.2 : G) = (q.2 : G) := by
      rw [h1_eq] at hpq
      exact mul_left_cancel hpq
    exact Prod.ext (Subtype.ext h1_eq) (Subtype.ext h2_eq)
  let : Fintype S9.toSubgroup := Fintype.ofFinite S9.toSubgroup
  let : Fintype S11.toSubgroup := Fintype.ofFinite S11.toSubgroup
  have hcard_prod : Fintype.card (S9.toSubgroup × S11.toSubgroup) = Fintype.card G := by
    rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      hcard9, hcard11, hcard]
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard_prod⟩
  exact ⟨S9.toSubgroup, S11.toSubgroup, hN9, hN11, hcard9, hcard11,
    ⟨(MulEquiv.ofBijective f hbij).symm⟩⟩

/-- **Every group of order 99 is abelian:** `∀ a b : G, a * b = b * a`. -/
theorem order_99_is_abelian {G : Type*} [Group G] [Fintype G]
    (hcard : Fintype.card G = 99) : ∀ a b : G, a * b = b * a := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨P9, P11, _, _, hcard9, hcard11, ⟨e⟩⟩ := order_99_sylow_prod_equiv hcard
  have hcomm9 : ∀ x y : P9, x * y = y * x := by
    have hmc : IsMulCommutative P9 :=
      IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) (by simpa using hcard9)
    exact hmc.is_comm.comm
  have hcomm11 : ∀ x y : P11, x * y = y * x := by
    have : IsCyclic P11 := isCyclic_of_prime_card (p := 11) hcard11
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := P11)
    intro x y
    obtain ⟨m, rfl⟩ := hg x
    obtain ⟨n, rfl⟩ := hg y
    rw [← zpow_add, add_comm, zpow_add]
  intro a b
  apply e.injective
  rw [map_mul, map_mul]
  exact Prod.ext (hcomm9 (e a).1 (e b).1) (hcomm11 (e a).2 (e b).2)

/-- Every group of order 9 is isomorphic to either `ZMod 9` (cyclic) or `ZMod 3 × ZMod 3`
(elementary abelian), phrased via an additive-target bijection `π` with `π(x * y⁻¹) = π x - π y`. -/
private lemma order_9_dichotomy {P : Type*} [Group P] [Fintype P] [DecidableEq P]
    (hcard : Nat.card P = 9) :
    (∃ (π : P ≃ ZMod 9), ∀ x y : P, π (x * y⁻¹) = π x - π y) ∨
    (∃ (π : P ≃ ZMod 3 × ZMod 3), ∀ x y : P, π (x * y⁻¹) = π x - π y) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hcomm : ∀ x y : P, x * y = y * x := by
    have hmc : IsMulCommutative P :=
      IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) (by simpa using hcard)
    exact hmc.is_comm.comm
  have hfc : Fintype.card P = 9 := by rwa [Nat.card_eq_fintype_card] at hcard
  by_cases hcyc : ∃ g : P, orderOf g = 9
  · left
    obtain ⟨g, hg⟩ := hcyc
    have hg9 : g ^ 9 = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
    let φ : ZMod 9 → P := fun r => g ^ r.val
    have hφ_add : ∀ r s : ZMod 9, φ (r + s) = φ r * φ s := by
      intro r s
      dsimp only [φ]
      rw [ZMod.val_add, ← pow_add]
      have hdiv : r.val + s.val = 9 * ((r.val + s.val) / 9) + (r.val + s.val) % 9 :=
        (Nat.div_add_mod (r.val + s.val) 9).symm
      conv_rhs => rw [hdiv, pow_add, pow_mul, hg9, one_pow, one_mul]
    have hφ_inj : Function.Injective φ := by
      intro r s hrs
      dsimp only [φ] at hrs
      have hpow : g ^ (r.val) = g ^ (s.val) := hrs
      have hr : r.val < orderOf g := by rw [hg]; exact r.val_lt
      have hs : s.val < orderOf g := by rw [hg]; exact s.val_lt
      have hval : r.val = s.val := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : g ^ (s.val - r.val) = 1 := by
            have : g ^ r.val * g ^ (s.val - r.val) = g ^ r.val * 1 := by
              rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, hpow]
            exact mul_left_cancel this
          have hdvd : orderOf g ∣ s.val - r.val := orderOf_dvd_of_pow_eq_one h1
          have hpos : 0 < s.val - r.val := by omega
          have hle := Nat.le_of_dvd hpos hdvd
          omega
        · have h1 : g ^ (r.val - s.val) = 1 := by
            have : g ^ s.val * g ^ (r.val - s.val) = g ^ s.val * 1 := by
              rw [← pow_add, Nat.add_sub_of_le hgt.le, mul_one, hpow]
            exact mul_left_cancel this
          have hdvd : orderOf g ∣ r.val - s.val := orderOf_dvd_of_pow_eq_one h1
          have hpos : 0 < r.val - s.val := by omega
          have hle := Nat.le_of_dvd hpos hdvd
          omega
      exact (ZMod.val_injective 9) hval
    have hφ_bij : Function.Bijective φ := by
      have hceq : Fintype.card (ZMod 9) = Fintype.card P := by rw [ZMod.card, hfc]
      exact (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hceq⟩
    let π : P ≃ ZMod 9 := (Equiv.ofBijective φ hφ_bij).symm
    refine ⟨π, fun x y => ?_⟩
    apply hφ_inj
    have hπ : ∀ z : P, φ (π z) = z := fun z => (Equiv.ofBijective φ hφ_bij).apply_symm_apply z
    have hmul : φ (π (x * y⁻¹)) * φ (π y) = φ (π x - π y) * φ (π y) := by
      calc φ (π (x * y⁻¹)) * φ (π y) = (x * y⁻¹) * y := by rw [hπ, hπ]
        _ = x := inv_mul_cancel_right x y
        _ = φ (π x) := (hπ x).symm
        _ = φ ((π x - π y) + π y) := by rw [sub_add_cancel]
        _ = φ (π x - π y) * φ (π y) := hφ_add _ _
    exact mul_right_cancel hmul
  · right
    push Not at hcyc
    have hexp3 : ∀ x : P, x ^ 3 = 1 := by
      intro x
      have hdvd : orderOf x ∣ 9 := hcard ▸ orderOf_dvd_natCard x
      have hne9 : orderOf x ≠ 9 := hcyc x
      have hpos : 0 < orderOf x := orderOf_pos x
      have hcases : orderOf x = 1 ∨ orderOf x = 3 := by
        obtain ⟨k, hk⟩ := hdvd
        have hk_le : k ≤ 9 := by nlinarith
        interval_cases k <;> omega
      have hdvd3 : orderOf x ∣ 3 := by
        rcases hcases with h | h
        · rw [h]; decide
        · rw [h]
      exact orderOf_dvd_iff_pow_eq_one.mp hdvd3
    -- Pick a ≠ 1, then b ∉ {1, a, a^2}.
    have hne_one : ∃ a : P, a ≠ 1 := by
      by_contra h
      push Not at h
      have : Subsingleton P := ⟨fun x y => by rw [h x, h y]⟩
      have : Fintype.card P ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
      omega
    obtain ⟨a, ha_ne⟩ := hne_one
    have ha3 : a ^ 3 = 1 := hexp3 a
    have ha_ord : orderOf a = 3 := by
      have hdvd : orderOf a ∣ 3 := orderOf_dvd_of_pow_eq_one ha3
      have hne1 : orderOf a ≠ 1 := fun h => ha_ne (orderOf_eq_one_iff.mp h)
      have hpos : 0 < orderOf a := orderOf_pos a
      obtain ⟨k, hk⟩ := hdvd
      have hk_le : k ≤ 3 := by nlinarith
      interval_cases k <;> omega
    let subA : Finset P := {1, a, a ^ 2}
    have hsubA_card : subA.card ≤ 3 := by
      calc subA.card ≤ ({a, a ^ 2} : Finset P).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({a ^ 2} : Finset P).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 3 := by simp
    have hexists_b : ∃ b : P, b ∉ subA := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset P) ⊆ subA := fun x _ => hall x
      have := Finset.card_le_card hsub
      rw [Finset.card_univ, hfc] at this
      omega
    obtain ⟨b, hb_not⟩ := hexists_b
    have hb3 : b ^ 3 = 1 := hexp3 b
    let φ : ZMod 3 × ZMod 3 → P := fun p => a ^ p.1.val * b ^ p.2.val
    have hφ_add : ∀ p q : ZMod 3 × ZMod 3, φ (p + q) = φ p * φ q := by
      intro p q
      dsimp only [φ]
      change a ^ (p.1 + q.1).val * b ^ (p.2 + q.2).val =
        (a ^ p.1.val * b ^ p.2.val) * (a ^ q.1.val * b ^ q.2.val)
      have ha_pow : a ^ (p.1 + q.1).val = a ^ p.1.val * a ^ q.1.val := by
        rw [ZMod.val_add, ← pow_add]
        have hdiv : p.1.val + q.1.val = 3 * ((p.1.val + q.1.val) / 3) + (p.1.val + q.1.val) % 3 :=
          (Nat.div_add_mod _ 3).symm
        conv_rhs => rw [hdiv, pow_add, pow_mul, ha3, one_pow, one_mul]
      have hb_pow : b ^ (p.2 + q.2).val = b ^ p.2.val * b ^ q.2.val := by
        rw [ZMod.val_add, ← pow_add]
        have hdiv : p.2.val + q.2.val = 3 * ((p.2.val + q.2.val) / 3) + (p.2.val + q.2.val) % 3 :=
          (Nat.div_add_mod _ 3).symm
        conv_rhs => rw [hdiv, pow_add, pow_mul, hb3, one_pow, one_mul]
      rw [ha_pow, hb_pow]
      calc (a ^ p.1.val * a ^ q.1.val) * (b ^ p.2.val * b ^ q.2.val)
          = a ^ p.1.val * (a ^ q.1.val * b ^ p.2.val) * b ^ q.2.val := by
            simp only [mul_assoc]
        _ = a ^ p.1.val * (b ^ p.2.val * a ^ q.1.val) * b ^ q.2.val := by
            rw [hcomm (a ^ q.1.val) (b ^ p.2.val)]
        _ = (a ^ p.1.val * b ^ p.2.val) * (a ^ q.1.val * b ^ q.2.val) := by
            simp only [mul_assoc]
    have hφ_zero : ∀ p : ZMod 3 × ZMod 3, φ p = 1 → p = 0 := by
      intro p hp
      dsimp only [φ] at hp
      have hp1 : p.1.val < 3 := p.1.val_lt
      have hp2 : p.2.val < 3 := p.2.val_lt
      have hb_eq : b ^ p.2.val = a ^ ((3 - p.1.val) % 3) := by
        have h1 : a ^ p.1.val * a ^ ((3 - p.1.val) % 3) = 1 := by
          rw [← pow_add]
          have hcase : p.1.val = 0 ∨ p.1.val = 1 ∨ p.1.val = 2 := by omega
          rcases hcase with h | h | h <;> simp [h, ha3]
        calc b ^ p.2.val = 1 * b ^ p.2.val := (one_mul _).symm
          _ = (a ^ ((3 - p.1.val) % 3) * a ^ p.1.val) * b ^ p.2.val := by
              rw [hcomm (a ^ ((3 - p.1.val) % 3)) (a ^ p.1.val), h1]
          _ = a ^ ((3 - p.1.val) % 3) * (a ^ p.1.val * b ^ p.2.val) := by simp only [mul_assoc]
          _ = a ^ ((3 - p.1.val) % 3) := by rw [hp, mul_one]
      have hpow_in : ∀ m : ℕ, m < 3 → a ^ m ∈ subA := by
        intro m hm
        interval_cases m <;> simp [subA]
      have hp2_zero : p.2.val = 0 := by
        by_contra hne0
        have hcases : p.2.val = 1 ∨ p.2.val = 2 := by omega
        rcases hcases with h1 | h2
        · rw [h1, pow_one] at hb_eq
          exact hb_not (hb_eq ▸ hpow_in _ (Nat.mod_lt _ (by decide)))
        · rw [h2] at hb_eq
          have hb_sq : b = (b ^ 2) ^ 2 := by
            calc b = b * 1 := (mul_one b).symm
              _ = b * b ^ 3 := by rw [hb3]
              _ = (b ^ 2) ^ 2 := by group
          have hdiv : ((3 - p.1.val) % 3) * 2 =
              3 * ((((3 - p.1.val) % 3) * 2) / 3) + (((3 - p.1.val) % 3) * 2) % 3 :=
            (Nat.div_add_mod _ 3).symm
          have hb_mem : b ∈ subA := by
            rw [hb_sq, hb_eq, ← pow_mul, hdiv, pow_add, pow_mul, ha3, one_pow, one_mul]
            exact hpow_in _ (Nat.mod_lt _ (by decide))
          exact hb_not hb_mem
      rw [hp2_zero, pow_zero, mul_one] at hp
      have hp1_zero : p.1.val = 0 := by
        have hdvd : orderOf a ∣ p.1.val := orderOf_dvd_of_pow_eq_one hp
        rw [ha_ord] at hdvd
        obtain ⟨k, hk⟩ := hdvd
        omega
      exact Prod.ext (ZMod.val_injective 3 (by simpa using hp1_zero))
        (ZMod.val_injective 3 (by simpa using hp2_zero))
    have hφ_inj : Function.Injective φ := by
      intro p q hpq
      have h0 : φ (p - q) = 1 := by
        have hmul : φ (p - q) * φ q = 1 * φ q := by
          rw [← hφ_add, sub_add_cancel, one_mul, hpq]
        exact mul_right_cancel hmul
      exact sub_eq_zero.mp (hφ_zero (p - q) h0)
    have hφ_bij : Function.Bijective φ := by
      have hceq : Fintype.card (ZMod 3 × ZMod 3) = Fintype.card P := by
        rw [Fintype.card_prod, ZMod.card, hfc]
      exact (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hceq⟩
    let π : P ≃ ZMod 3 × ZMod 3 := (Equiv.ofBijective φ hφ_bij).symm
    refine ⟨π, fun x y => ?_⟩
    apply hφ_inj
    have hπ : ∀ z : P, φ (π z) = z := fun z => (Equiv.ofBijective φ hφ_bij).apply_symm_apply z
    have hmul : φ (π (x * y⁻¹)) * φ (π y) = φ (π x - π y) * φ (π y) := by
      calc φ (π (x * y⁻¹)) * φ (π y) = (x * y⁻¹) * y := by rw [hπ, hπ]
        _ = x := inv_mul_cancel_right x y
        _ = φ (π x) := (hπ x).symm
        _ = φ ((π x - π y) + π y) := by rw [sub_add_cancel]
        _ = φ (π x - π y) * φ (π y) := hφ_add _ _
    exact mul_right_cancel hmul

end Order99Groups

section CayleyGraphAndObstruction

/-- The undirected Cayley graph on a group `G` generated by a finite subset `S : Finset G`.
When `1 ∉ S` and `∀ s ∈ S, s⁻¹ ∈ S`, `x` and `y` are adjacent iff `x * y⁻¹ ∈ S`. -/
def cayleyGraph {G : Type*} [Group G] [DecidableEq G] (S : Finset G) : SimpleGraph G where
  Adj x y := x ≠ y ∧ (x * y⁻¹ ∈ S ∨ y * x⁻¹ ∈ S)
  symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless _ h := h.1 rfl

instance cayleyGraphDecidableRel {G : Type*} [Group G] [DecidableEq G] (S : Finset G) :
    DecidableRel (cayleyGraph S).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

lemma cayleyGraph_adj_iff {G : Type*} [Group G] [DecidableEq G] {S : Finset G}
    (h1 : (1 : G) ∉ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) {x y : G} :
    (cayleyGraph S).Adj x y ↔ x * y⁻¹ ∈ S := by
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · have hinv := hsym _ h
      simpa using hinv
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl
    rw [mul_inv_cancel] at h
    exact h1 h

/-- Number of ordered pairs `(s₁, s₂) ∈ S × S` with `s₁ * s₂⁻¹ = d`. -/
private def diffCount {G : Type*} [Group G] [DecidableEq G] (S : Finset G) (d : G) : ℕ :=
  ((S ×ˢ S).filter (fun p => p.1 * p.2⁻¹ = d)).card

private lemma cayley_card_S_eq_14 {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S : Finset G} (h1 : (1 : G) ∉ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hC : IsConway99 (cayleyGraph S)) : S.card = 14 := by
  have hdeg := hC.degree_eq 1
  unfold SimpleGraph.degree at hdeg
  have hN : (cayleyGraph S).neighborFinset 1 = S := by
    ext x
    rw [SimpleGraph.mem_neighborFinset, cayleyGraph_adj_iff h1 hsym, one_mul]
    exact ⟨fun hx => by simpa using hsym _ hx, fun hx => hsym _ hx⟩
  rw [hN] at hdeg
  exact hdeg

private lemma cayley_diffCount_eq {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S : Finset G} (h1 : (1 : G) ∉ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hC : IsConway99 (cayleyGraph S)) (d : G) :
    diffCount S d = if d = 1 then 14 else if d ∈ S then 1 else 2 := by
  have hS14 : S.card = 14 := cayley_card_S_eq_14 h1 hsym hC
  by_cases hd1 : d = 1
  · subst hd1
    simp only [ite_true]
    have hbij : diffCount S 1 = S.card := by
      unfold diffCount
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      · intro p hp q hq heq
        have hp' := (Finset.mem_filter.mp hp).2
        have hq' := (Finset.mem_filter.mp hq).2
        have hp_eq : p.1 = p.2 := mul_inv_eq_one.mp hp'
        have hq_eq : q.1 = q.2 := mul_inv_eq_one.mp hq'
        exact Prod.ext heq (hp_eq.symm.trans (heq.trans hq_eq))
      · intro s hs
        exact ⟨(s, s), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs, hs⟩, mul_inv_cancel s⟩, rfl⟩
    rw [hbij, hS14]
  · simp only [hd1, ite_false]
    -- Bijection between `{(s₁, s₂) ∈ S × S | s₁ * s₂⁻¹ = d}` and `commonNeighborFinset d 1`.
    have hbij : diffCount S d = ((cayleyGraph S).commonNeighborFinset d 1).card := by
      unfold diffCount
      refine Finset.card_bij (fun p _ => p.2⁻¹) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_product] at hp
        rcases hp with ⟨⟨hp1, hp2⟩, hdiff⟩
        rw [SimpleGraph.mem_commonNeighborFinset, cayleyGraph_adj_iff h1 hsym,
          cayleyGraph_adj_iff h1 hsym]
        refine ⟨?_, ?_⟩
        · have : d * (p.2⁻¹)⁻¹ = p.1 := by rw [inv_inv, ← hdiff, inv_mul_cancel_right]
          rw [this]; exact hp1
        · simpa using hp2
      · intro p hp q hq heq
        have hp2 : p.2 = q.2 := inv_injective heq
        have hp' := (Finset.mem_filter.mp hp).2
        have hq' := (Finset.mem_filter.mp hq).2
        have hp1 : p.1 = q.1 := by
          calc p.1 = p.1 * p.2⁻¹ * p.2 := by group
            _ = d * p.2 := by rw [hp']
            _ = d * q.2 := by rw [hp2]
            _ = q.1 * q.2⁻¹ * q.2 := by rw [← hq']
            _ = q.1 := by group
        exact Prod.ext hp1 hp2
      · intro z hz
        rw [SimpleGraph.mem_commonNeighborFinset, cayleyGraph_adj_iff h1 hsym,
          cayleyGraph_adj_iff h1 hsym, one_mul] at hz
        refine ⟨(d * z⁻¹, z⁻¹), ?_, by simp⟩
        rw [Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨hz.1, hz.2⟩, by group⟩
    rw [hbij]
    by_cases hdS : d ∈ S
    · simp only [hdS, ite_true]
      have hadj : (cayleyGraph S).Adj d 1 := by
        rw [cayleyGraph_adj_iff h1 hsym, inv_one, mul_one]; exact hdS
      exact hC.card_commonNeighborFinset_adj hadj
    · simp only [hdS, ite_false]
      have hnot : ¬ (cayleyGraph S).Adj d 1 := by
        rw [cayleyGraph_adj_iff h1 hsym, inv_one, mul_one]; exact hdS
      exact hC.card_commonNeighborFinset_not_adj hd1 hnot

/-- **Universal Fiber-Convolution Identity for Cayley Conway-99 Graphs:**
Given ANY map `π : G → Q` into a finite additive abelian group `Q` satisfying
`π (x * y⁻¹) = π x - π y`, let `f r = |{s ∈ S | π s = r}|` and `C k = {d ∈ G | π d = k}`. Then:
1. `f (-r) = f r` for every `r : Q`,
2. `∑ r : Q, f r = 14`,
3. For `k = 0`: `∑ r : Q, f r * f r = 14 + f 0 + 2 * ((C 0).card - 1 - f 0)` (with `f 0 + 1 ≤ (C 0).card`),
4. For `k ≠ 0`: `∑ r : Q, f r * f (r - k) = f k + 2 * ((C k).card - f k)` (with `f k ≤ (C k).card`). -/
private lemma cayley_fiber_convolution {G Q : Type*} [Group G] [Fintype G] [DecidableEq G]
    [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
    {S : Finset G} (h1 : (1 : G) ∉ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hC : IsConway99 (cayleyGraph S))
    (π : G → Q) (hπ : ∀ x y : G, π (x * y⁻¹) = π x - π y) :
    let f : Q → ℕ := fun r => (S.filter (fun s => π s = r)).card
    let C : Q → Finset G := fun k => Finset.univ.filter (fun d => π d = k)
    (∀ r : Q, f (-r) = f r) ∧
    (∑ r : Q, f r = 14) ∧
    (f 0 + 1 ≤ (C 0).card ∧
      ∑ r : Q, f r * f r = 14 + f 0 + 2 * ((C 0).card - 1 - f 0)) ∧
    (∀ k : Q, k ≠ 0 → f k ≤ (C k).card ∧
      ∑ r : Q, f r * f (r - k) = f k + 2 * ((C k).card - f k)) := by
  intro f C
  have hπ1 : π 1 = 0 := by
    have := hπ 1 1
    simpa using this
  have hπinv : ∀ x : G, π (x⁻¹) = -π x := by
    intro x
    have := hπ 1 x
    simpa [hπ1] using this
  -- 1. Symmetry f(-r) = f(r)
  have hf_sym : ∀ r : Q, f (-r) = f r := by
    intro r
    dsimp only [f]
    refine Finset.card_bij (fun s _ => s⁻¹) ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_filter] at hs ⊢
      exact ⟨hsym s hs.1, by rw [hπinv, hs.2, neg_neg]⟩
    · intro s₁ _ s₂ _ h
      exact inv_injective h
    · intro s hs
      rw [Finset.mem_filter] at hs
      refine ⟨s⁻¹, Finset.mem_filter.mpr ⟨hsym s hs.1, by rw [hπinv, hs.2]⟩, inv_inv s⟩
  -- 2. Sum of f equals |S| = 14
  have hf_sum : ∑ r : Q, f r = 14 := by
    have hpart : ∑ r : Q, (S.filter (fun s => π s = r)).card = S.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext s; simp
      · intro r₁ _ r₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro s h1s h2s
        rw [Finset.mem_filter] at h1s h2s
        exact hne (h1s.2.symm.trans h2s.2)
    rw [← cayley_card_S_eq_14 h1 hsym hC]
    exact hpart
  -- Master double-counting identity for arbitrary k : Q:
  have hconv_master : ∀ k : Q, ∑ r : Q, f r * f (r - k) = ∑ d ∈ C k, diffCount S d := by
    intro k
    let P := (S ×ˢ S).filter (fun p => π (p.1 * p.2⁻¹) = k)
    have hlhs : P.card = ∑ r : Q, f r * f (r - k) := by
      have hpart : P = Finset.univ.biUnion
          (fun r : Q => (S.filter (fun s => π s = r)) ×ˢ (S.filter (fun s => π s = r - k))) := by
        ext ⟨s₁, s₂⟩
        simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_univ,
          true_and, hπ]
        constructor
        · rintro ⟨⟨hs₁, hs₂⟩, hdiff⟩
          refine ⟨π s₁, ⟨hs₁, rfl⟩, ⟨hs₂, ?_⟩⟩
          exact eq_sub_of_add_eq (by rw [← hdiff]; abel)
        · rintro ⟨r, ⟨hs₁, hr₁⟩, ⟨hs₂, hr₂⟩⟩
          exact ⟨⟨hs₁, hs₂⟩, by rw [hr₁, hr₂]; abel⟩
      rw [hpart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun r _ => Finset.card_product _ _
      · intro r₁ _ r₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        rintro ⟨s₁, s₂⟩ h1p h2p
        simp only [Finset.mem_product, Finset.mem_filter] at h1p h2p
        exact hne (h1p.1.2.symm.trans h2p.1.2)
    have hrhs : P.card = ∑ d ∈ C k, diffCount S d := by
      have hpart : P = (C k).biUnion (fun d => (S ×ˢ S).filter (fun p => p.1 * p.2⁻¹ = d)) := by
        ext p
        simp only [P, C, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hpS, hπp⟩
          exact ⟨p.1 * p.2⁻¹, hπp, hpS, rfl⟩
        · rintro ⟨d, hd, hpS, rfl⟩
          exact ⟨hpS, hd⟩
      rw [hpart, Finset.card_biUnion]
      · rfl
      · intro d₁ _ d₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p h1p h2p
        rw [Finset.mem_filter] at h1p h2p
        exact hne (h1p.2.symm.trans h2p.2)
    rw [← hlhs, hrhs]
  -- 3. Evaluate k = 0
  have hk0 : f 0 + 1 ≤ (C 0).card ∧
      ∑ r : Q, f r * f r = 14 + f 0 + 2 * ((C 0).card - 1 - f 0) := by
    have h1_mem : (1 : G) ∈ C 0 := by simp [C, hπ1]
    have hS0_sub : S.filter (fun s => π s = 0) ⊆ (C 0).erase 1 := by
      intro s hs
      rw [Finset.mem_filter] at hs
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs.2⟩⟩
      rintro rfl
      exact h1 hs.1
    have hbound : f 0 + 1 ≤ (C 0).card := by
      have h1le := Finset.card_le_card hS0_sub
      rw [Finset.card_erase_of_mem h1_mem] at h1le
      have hpos : 1 ≤ (C 0).card := Finset.card_pos.mpr ⟨1, h1_mem⟩
      dsimp only [f]
      omega
    have hconv0 := hconv_master 0
    simp only [sub_zero] at hconv0
    rw [hconv0]
    have hsum_eval : ∑ d ∈ C 0, diffCount S d = 14 + f 0 + 2 * ((C 0).card - 1 - f 0) := by
      rw [← Finset.add_sum_erase _ _ h1_mem, cayley_diffCount_eq h1 hsym hC 1]
      simp only [ite_true]
      let S0 := S.filter (fun s => π s = 0)
      let R0 := ((C 0).erase 1) \ S0
      have hpart : (C 0).erase 1 = S0 ∪ R0 := (Finset.union_sdiff_of_subset hS0_sub).symm
      have hdisj : Disjoint S0 R0 := Finset.disjoint_sdiff
      rw [hpart, Finset.sum_union hdisj]
      have hsumS0 : ∑ d ∈ S0, diffCount S d = f 0 := by
        have hconst : ∀ d ∈ S0, diffCount S d = 1 := by
          intro d hd
          rw [Finset.mem_filter] at hd
          have hd1 : d ≠ 1 := fun h => h1 (h ▸ hd.1)
          rw [cayley_diffCount_eq h1 hsym hC d]
          simp [hd1, hd.1]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_one]
      have hsumR0 : ∑ d ∈ R0, diffCount S d = 2 * ((C 0).card - 1 - f 0) := by
        have hconst : ∀ d ∈ R0, diffCount S d = 2 := by
          intro d hd
          rw [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter] at hd
          have hd_notS : d ∉ S := fun hS => hd.2 (Finset.mem_filter.mpr ⟨hS, hd.1.2.2⟩)
          rw [cayley_diffCount_eq h1 hsym hC d]
          simp [hd.1.1, hd_notS]
        have hcardR0 : R0.card = (C 0).card - 1 - f 0 := by
          rw [Finset.card_sdiff_of_subset hS0_sub, Finset.card_erase_of_mem h1_mem]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hcardR0, mul_comm]
      rw [hsumS0, hsumR0]
      omega
    exact ⟨hbound, hsum_eval⟩
  -- 4. Evaluate k ≠ 0
  have hkne : ∀ k : Q, k ≠ 0 → f k ≤ (C k).card ∧
      ∑ r : Q, f r * f (r - k) = f k + 2 * ((C k).card - f k) := by
    intro k hk
    let Sk := S.filter (fun s => π s = k)
    have hSk_sub : Sk ⊆ C k := by
      intro s hs
      rw [Finset.mem_filter] at hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs.2⟩
    have hbound : f k ≤ (C k).card := Finset.card_le_card hSk_sub
    have hconvk := hconv_master k
    rw [hconvk]
    let Rk := C k \ Sk
    have hpart : C k = Sk ∪ Rk := (Finset.union_sdiff_of_subset hSk_sub).symm
    have hdisj : Disjoint Sk Rk := Finset.disjoint_sdiff
    have hsum_eval : ∑ d ∈ C k, diffCount S d = f k + 2 * ((C k).card - f k) := by
      have hsumSk : ∑ d ∈ Sk, diffCount S d = f k := by
        have hconst : ∀ d ∈ Sk, diffCount S d = 1 := by
          intro d hd
          rw [Finset.mem_filter] at hd
          have hd1 : d ≠ 1 := fun h => h1 (h ▸ hd.1)
          rw [cayley_diffCount_eq h1 hsym hC d]
          simp [hd1, hd.1]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_one]
      have hsumRk : ∑ d ∈ Rk, diffCount S d = 2 * ((C k).card - f k) := by
        have hconst : ∀ d ∈ Rk, diffCount S d = 2 := by
          intro d hd
          rw [Finset.mem_sdiff, Finset.mem_filter] at hd
          have hd1 : d ≠ 1 := by
            rintro rfl
            exact hk (hd.1.2.symm.trans hπ1)
          have hd_notS : d ∉ S := fun hS => hd.2 (Finset.mem_filter.mpr ⟨hS, hd.1.2⟩)
          rw [cayley_diffCount_eq h1 hsym hC d]
          simp [hd1, hd_notS]
        have hcardRk : Rk.card = (C k).card - f k := Finset.card_sdiff_of_subset hSk_sub
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hcardRk, mul_comm]
      calc ∑ d ∈ C k, diffCount S d = ∑ d ∈ Sk ∪ Rk, diffCount S d := by rw [hpart]
        _ = (∑ d ∈ Sk, diffCount S d) + ∑ d ∈ Rk, diffCount S d := Finset.sum_union hdisj
        _ = f k + 2 * ((C k).card - f k) := by rw [hsumSk, hsumRk]
    exact ⟨hbound, hsum_eval⟩
  exact ⟨hf_sym, hf_sum, hk0, hkne⟩

/-- **Index-3 Kernel Cardinality Theorem:**
For ANY map `π : G → ZMod 3` with `π (x * y⁻¹) = π x - π y` whose kernel has size `33`,
if `cayleyGraph S` is a Conway 99-graph then `|{s ∈ S | π s = 0}| = 2` (and the other two cosets
each contain `6` elements of `S`). -/
private lemma cayley_zmod3_kernel_eq_two {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S : Finset G} (h1 : (1 : G) ∉ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hC : IsConway99 (cayleyGraph S))
    (π : G → ZMod 3) (hπ : ∀ x y : G, π (x * y⁻¹) = π x - π y)
    (hker : (Finset.univ.filter (fun d : G => π d = 0)).card = 33) :
    (S.filter (fun s => π s = 0)).card = 2 := by
  obtain ⟨hf_sym, hf_sum, ⟨_, hsq0⟩, _⟩ := cayley_fiber_convolution h1 hsym hC π hπ
  set f : ZMod 3 → ℕ := fun r => (S.filter (fun s => π s = r)).card
  have hf2 : f 2 = f 1 := by
    have h := hf_sym 1
    simpa [show -(1 : ZMod 3) = 2 by decide] using h
  have hz3 : ∀ g : ZMod 3 → ℕ, ∑ r : ZMod 3, g r = g 0 + g 1 + g 2 := by
    intro g
    have hu3 : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
    rw [hu3]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide,
      show (1 : ZMod 3) ≠ 2 by decide, or_self, not_false_eq_true]
    omega
  have hsum3 : f 0 + f 1 + f 2 = 14 := by
    rw [← hz3 f]
    exact hf_sum
  have hsq3 : f 0 * f 0 + f 1 * f 1 + f 2 * f 2 = 14 + f 0 + 2 * (33 - 1 - f 0) := by
    dsimp only at hsq0
    rw [hker] at hsq0
    rw [← hz3 (fun r => f r * f r)]
    exact hsq0
  rw [hf2] at hsum3 hsq3
  have hf1_le : f 1 ≤ 7 := by omega
  set d := f 1
  set a0 := f 0
  have ha0_eq : a0 = 14 - 2 * d := by omega
  change a0 = 2
  rw [ha0_eq] at hsq3 ⊢
  interval_cases d <;> omega

/-- **SHOWSTOPPER UNCONDITIONAL THEOREM:**
No Cayley graph on ANY finite group of order 99 (with any symmetric, identity-free connection
set `S`) is a Conway 99-graph `srg(99, 14, 1, 2)`. -/
theorem no_cayley_conway99 {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hcard : Fintype.card G = 99) (S : Finset G)
    (h1 : (1 : G) ∉ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) :
    ¬ IsConway99 (cayleyGraph S) := by
  intro hC
  obtain ⟨P9, P11, _, _, hcard9, hcard11, ⟨e⟩⟩ := order_99_sylow_prod_equiv hcard
  let : Fintype P9 := Fintype.ofFinite P9
  let : Fintype P11 := Fintype.ofFinite P11
  have hfc11 : Fintype.card P11 = 11 := by rwa [Nat.card_eq_fintype_card] at hcard11
  rcases order_9_dichotomy hcard9 with ⟨π9, hπ9⟩ | ⟨π33, hπ33⟩
  · -- Case 1 (Cyclic Sylow-3 subgroup `P9 ≅ ℤ/9ℤ`): 9-coset convolution contradiction.
    let π : G → ZMod 9 := fun g => π9 (e g).1
    have hπ : ∀ x y : G, π (x * y⁻¹) = π x - π y := by
      intro x y
      dsimp only [π]
      rw [map_mul, map_inv, Prod.fst_mul, Prod.fst_inv]
      exact hπ9 (e x).1 (e y).1
    have hfiber_card : ∀ k : ZMod 9, (Finset.univ.filter (fun g : G => π g = k)).card = 11 := by
      intro k
      rw [← hfc11, ← Finset.card_univ]
      refine Finset.card_bij (fun g _ => (e g).2) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro g₁ hg₁ g₂ hg₂ h2
        rw [Finset.mem_filter] at hg₁ hg₂
        have h1_eq : (e g₁).1 = (e g₂).1 := π9.injective (hg₁.2.trans hg₂.2.symm)
        exact e.injective (Prod.ext h1_eq h2)
      · intro b _
        refine ⟨e.symm (π9.symm k, b), ?_, by simp⟩
        simp [π]
    -- Project `ZMod 9 → ZMod 3` to obtain the index-3 kernel constraint `f 0 + 2 * f 3 = 2`.
    let cast3 : ZMod 9 →+ ZMod 3 := ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)
    let π3 : G → ZMod 3 := fun g => cast3 (π g)
    have hπ3 : ∀ x y : G, π3 (x * y⁻¹) = π3 x - π3 y := by
      intro x y
      dsimp only [π3]
      rw [hπ, map_sub]
    have hker3_set : Finset.univ.filter (fun g : G => π3 g = 0) =
        (Finset.univ.filter (fun g : G => π g = 0)) ∪
        ((Finset.univ.filter (fun g : G => π g = 3)) ∪
         (Finset.univ.filter (fun g : G => π g = 6))) := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, π3]
      have hcast : ∀ r : ZMod 9, cast3 r = 0 ↔ r = 0 ∨ r = 3 ∨ r = 6 := by decide
      exact hcast (π g)
    have hker3_card : (Finset.univ.filter (fun g : G => π3 g = 0)).card = 33 := by
      rw [hker3_set, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
        hfiber_card 0, hfiber_card 3, hfiber_card 6]
      · rw [Finset.disjoint_left]; intro g h1g h2g
        simp only [Finset.mem_filter] at h1g h2g
        have : (3 : ZMod 9) = 6 := h1g.2.symm.trans h2g.2
        revert this; decide
      · rw [Finset.disjoint_union_right]
        refine ⟨?_, ?_⟩
        · rw [Finset.disjoint_left]; intro g h1g h2g
          simp only [Finset.mem_filter] at h1g h2g
          have : (0 : ZMod 9) = 3 := h1g.2.symm.trans h2g.2
          revert this; decide
        · rw [Finset.disjoint_left]; intro g h1g h2g
          simp only [Finset.mem_filter] at h1g h2g
          have : (0 : ZMod 9) = 6 := h1g.2.symm.trans h2g.2
          revert this; decide
    have hSker3 : (S.filter (fun s => π3 s = 0)).card = 2 :=
      cayley_zmod3_kernel_eq_two h1 hsym hC π3 hπ3 hker3_card
    obtain ⟨hf_sym, hf_sum, ⟨_, hsq0⟩, hkne⟩ := cayley_fiber_convolution h1 hsym hC π hπ
    set f : ZMod 9 → ℕ := fun r => (S.filter (fun s => π s = r)).card
    have hSker3_eq : f 0 + f 3 + f 6 = 2 := by
      have hset : S.filter (fun s => π3 s = 0) =
          (S.filter (fun s => π s = 0)) ∪
          ((S.filter (fun s => π s = 3)) ∪ (S.filter (fun s => π s = 6))) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_union, π3]
        have hcast : ∀ r : ZMod 9, cast3 r = 0 ↔ r = 0 ∨ r = 3 ∨ r = 6 := by decide
        rw [hcast (π s)]; tauto
      have hcardS := hSker3
      rw [hset, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint] at hcardS
      · dsimp only [f]; omega
      · rw [Finset.disjoint_left]; intro s h1s h2s
        simp only [Finset.mem_filter] at h1s h2s
        have : (3 : ZMod 9) = 6 := h1s.2.symm.trans h2s.2
        revert this; decide
      · rw [Finset.disjoint_union_right]
        refine ⟨?_, ?_⟩
        · rw [Finset.disjoint_left]; intro s h1s h2s
          simp only [Finset.mem_filter] at h1s h2s
          have : (0 : ZMod 9) = 3 := h1s.2.symm.trans h2s.2
          revert this; decide
        · rw [Finset.disjoint_left]; intro s h1s h2s
          simp only [Finset.mem_filter] at h1s h2s
          have : (0 : ZMod 9) = 6 := h1s.2.symm.trans h2s.2
          revert this; decide
    have hf8 : f 8 = f 1 := by simpa [show -(1 : ZMod 9) = 8 by decide] using hf_sym 1
    have hf7 : f 7 = f 2 := by simpa [show -(2 : ZMod 9) = 7 by decide] using hf_sym 2
    have hf6 : f 6 = f 3 := by simpa [show -(3 : ZMod 9) = 6 by decide] using hf_sym 3
    have hf5 : f 5 = f 4 := by simpa [show -(4 : ZMod 9) = 5 by decide] using hf_sym 4
    have hzmod9_sum : ∀ g : ZMod 9 → ℕ,
        ∑ r : ZMod 9, g r = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 := by
      intro g
      have hu9 : (Finset.univ : Finset (ZMod 9)) = {0, 1, 2, 3, 4, 5, 6, 7, 8} := by decide
      rw [hu9]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        Finset.sum_singleton, or_self, not_false_eq_true,
        show (0 : ZMod 9) ≠ 1 by decide, show (0 : ZMod 9) ≠ 2 by decide,
        show (0 : ZMod 9) ≠ 3 by decide, show (0 : ZMod 9) ≠ 4 by decide,
        show (0 : ZMod 9) ≠ 5 by decide, show (0 : ZMod 9) ≠ 6 by decide,
        show (0 : ZMod 9) ≠ 7 by decide, show (0 : ZMod 9) ≠ 8 by decide,
        show (1 : ZMod 9) ≠ 2 by decide, show (1 : ZMod 9) ≠ 3 by decide,
        show (1 : ZMod 9) ≠ 4 by decide, show (1 : ZMod 9) ≠ 5 by decide,
        show (1 : ZMod 9) ≠ 6 by decide, show (1 : ZMod 9) ≠ 7 by decide,
        show (1 : ZMod 9) ≠ 8 by decide, show (2 : ZMod 9) ≠ 3 by decide,
        show (2 : ZMod 9) ≠ 4 by decide, show (2 : ZMod 9) ≠ 5 by decide,
        show (2 : ZMod 9) ≠ 6 by decide, show (2 : ZMod 9) ≠ 7 by decide,
        show (2 : ZMod 9) ≠ 8 by decide, show (3 : ZMod 9) ≠ 4 by decide,
        show (3 : ZMod 9) ≠ 5 by decide, show (3 : ZMod 9) ≠ 6 by decide,
        show (3 : ZMod 9) ≠ 7 by decide, show (3 : ZMod 9) ≠ 8 by decide,
        show (4 : ZMod 9) ≠ 5 by decide, show (4 : ZMod 9) ≠ 6 by decide,
        show (4 : ZMod 9) ≠ 7 by decide, show (4 : ZMod 9) ≠ 8 by decide,
        show (5 : ZMod 9) ≠ 6 by decide, show (5 : ZMod 9) ≠ 7 by decide,
        show (5 : ZMod 9) ≠ 8 by decide, show (6 : ZMod 9) ≠ 7 by decide,
        show (6 : ZMod 9) ≠ 8 by decide, show (7 : ZMod 9) ≠ 8 by decide]
      omega
    have hsum9 : f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 = 14 := by
      rw [← hzmod9_sum f]
      exact hf_sum
    have hsq0_exp : f 0 * f 0 + f 1 * f 1 + f 2 * f 2 + f 3 * f 3 + f 4 * f 4 +
        f 5 * f 5 + f 6 * f 6 + f 7 * f 7 + f 8 * f 8 = 14 + f 0 + 2 * (11 - 1 - f 0) := by
      dsimp only at hsq0
      rw [hfiber_card 0] at hsq0
      rw [← hzmod9_sum (fun r => f r * f r)]
      exact hsq0
    have hconv1 := (hkne 1 (by decide)).2
    dsimp only at hconv1
    rw [hfiber_card 1] at hconv1
    have hconv1_exp :
        f 0 * f 8 + f 1 * f 0 + f 2 * f 1 + f 3 * f 2 + f 4 * f 3 +
        f 5 * f 4 + f 6 * f 5 + f 7 * f 6 + f 8 * f 7 = f 1 + 2 * (11 - f 1) := by
      rw [hzmod9_sum (fun r => f r * f (r - 1))] at hconv1
      simpa [show (0 : ZMod 9) - 1 = 8 by decide, show (1 : ZMod 9) - 1 = 0 by decide,
        show (2 : ZMod 9) - 1 = 1 by decide, show (3 : ZMod 9) - 1 = 2 by decide,
        show (4 : ZMod 9) - 1 = 3 by decide, show (5 : ZMod 9) - 1 = 4 by decide,
        show (6 : ZMod 9) - 1 = 5 by decide, show (7 : ZMod 9) - 1 = 6 by decide,
        show (8 : ZMod 9) - 1 = 7 by decide] using hconv1
    rw [hf6] at hSker3_eq
    rw [hf5, hf6, hf7, hf8] at hsum9 hsq0_exp hconv1_exp
    set a0 := f 0
    set a3 := f 3
    set a1 := f 1
    set a2 := f 2
    set a4 := f 4
    have ha3_le : a3 ≤ 1 := by omega
    have ha1_le : a1 ≤ 6 := by omega
    have ha2_le : a2 ≤ 6 := by omega
    have ha0_eq : a0 = 2 - 2 * a3 := by omega
    have ha4_eq : a4 = 6 - a1 - a2 := by omega
    rw [ha0_eq, ha4_eq] at hsq0_exp hconv1_exp
    interval_cases a3 <;> interval_cases a1 <;> interval_cases a2 <;> omega
  · -- Case 2 (Elementary abelian Sylow-3 subgroup `P9 ≅ ℤ/3ℤ × ℤ/3ℤ`):
    -- Four index-3 subgroups cover `G`, forcing `14 = |S| ≤ 2 + 2 + 2 + 2 = 8`.
    let ψ : G → ZMod 3 × ZMod 3 := fun g => π33 (e g).1
    have hψ : ∀ x y : G, ψ (x * y⁻¹) = ψ x - ψ y := by
      intro x y
      dsimp only [ψ]
      rw [map_mul, map_inv, Prod.fst_mul, Prod.fst_inv]
      exact hπ33 (e x).1 (e y).1
    have hψ_fiber : ∀ p : ZMod 3 × ZMod 3,
        (Finset.univ.filter (fun g : G => ψ g = p)).card = 11 := by
      intro p
      rw [← hfc11, ← Finset.card_univ]
      refine Finset.card_bij (fun g _ => (e g).2) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro g₁ hg₁ g₂ hg₂ h2
        rw [Finset.mem_filter] at hg₁ hg₂
        have h1_eq : (e g₁).1 = (e g₂).1 := π33.injective (hg₁.2.trans hg₂.2.symm)
        exact e.injective (Prod.ext h1_eq h2)
      · intro b _
        refine ⟨e.symm (π33.symm p, b), ?_, by simp⟩
        simp [ψ]
    -- Helper: for any nonzero linear functional `L : ZMod 3 × ZMod 3 →+ ZMod 3`,
    -- `ker (L ∘ ψ)` has size 33, hence `|S ∩ ker (L ∘ ψ)| = 2`.
    have hker_two : ∀ (L : ZMod 3 × ZMod 3 → ZMod 3),
        (∀ p q, L (p - q) = L p - L q) →
        ((Finset.univ : Finset (ZMod 3 × ZMod 3)).filter (fun p => L p = 0)).card = 3 →
        (S.filter (fun s => L (ψ s) = 0)).card = 2 := by
      intro L hL hL3
      have hker_card : (Finset.univ.filter (fun g : G => L (ψ g) = 0)).card = 33 := by
        have hpart : Finset.univ.filter (fun g : G => L (ψ g) = 0) =
            ((Finset.univ : Finset (ZMod 3 × ZMod 3)).filter (fun p => L p = 0)).biUnion
              (fun p => Finset.univ.filter (fun g : G => ψ g = p)) := by
          ext g
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
          exact ⟨fun hg => ⟨ψ g, hg, rfl⟩, fun ⟨p, hp, hgp⟩ => hgp ▸ hp⟩
        rw [hpart, Finset.card_biUnion]
        · rw [Finset.sum_congr rfl fun p _ => hψ_fiber p, Finset.sum_const, smul_eq_mul, hL3]
        · intro p₁ _ p₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro g h1g h2g
          simp only [Finset.mem_filter] at h1g h2g
          exact hne (h1g.2.symm.trans h2g.2)
      exact cayley_zmod3_kernel_eq_two h1 hsym hC (fun g => L (ψ g))
        (fun x y => by rw [hψ, hL]) hker_card
    have hS1 : (S.filter (fun s => (ψ s).1 = 0)).card = 2 :=
      hker_two (fun p => p.1) (fun _ _ => rfl) (by decide)
    have hS2 : (S.filter (fun s => (ψ s).2 = 0)).card = 2 :=
      hker_two (fun p => p.2) (fun _ _ => rfl) (by decide)
    have hS3 : (S.filter (fun s => (ψ s).1 + (ψ s).2 = 0)).card = 2 :=
      hker_two (fun p => p.1 + p.2) (fun p q => by change (p.1 - q.1) + (p.2 - q.2) = _; ring)
        (by decide)
    have hS4 : (S.filter (fun s => (ψ s).1 - (ψ s).2 = 0)).card = 2 :=
      hker_two (fun p => p.1 - p.2) (fun p q => by change (p.1 - q.1) - (p.2 - q.2) = _; ring)
        (by decide)
    have hcover : ∀ p : ZMod 3 × ZMod 3,
        p.1 = 0 ∨ p.2 = 0 ∨ p.1 + p.2 = 0 ∨ p.1 - p.2 = 0 := by decide
    have hSsub : S ⊆
        (S.filter (fun s => (ψ s).1 = 0)) ∪
        ((S.filter (fun s => (ψ s).2 = 0)) ∪
         ((S.filter (fun s => (ψ s).1 + (ψ s).2 = 0)) ∪
          (S.filter (fun s => (ψ s).1 - (ψ s).2 = 0)))) := by
      intro s hs
      simp only [Finset.mem_union, Finset.mem_filter]
      rcases hcover (ψ s) with h | h | h | h
      · exact Or.inl ⟨hs, h⟩
      · exact Or.inr (Or.inl ⟨hs, h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hs, h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hs, h⟩))
    have hle8 : S.card ≤ 8 := by
      calc S.card
          ≤ ((S.filter (fun s => (ψ s).1 = 0)) ∪
             ((S.filter (fun s => (ψ s).2 = 0)) ∪
              ((S.filter (fun s => (ψ s).1 + (ψ s).2 = 0)) ∪
               (S.filter (fun s => (ψ s).1 - (ψ s).2 = 0))))).card := Finset.card_le_card hSsub
        _ ≤ (S.filter (fun s => (ψ s).1 = 0)).card +
            ((S.filter (fun s => (ψ s).2 = 0)) ∪
             ((S.filter (fun s => (ψ s).1 + (ψ s).2 = 0)) ∪
              (S.filter (fun s => (ψ s).1 - (ψ s).2 = 0)))).card := Finset.card_union_le _ _
        _ ≤ (S.filter (fun s => (ψ s).1 = 0)).card +
            ((S.filter (fun s => (ψ s).2 = 0)).card +
             ((S.filter (fun s => (ψ s).1 + (ψ s).2 = 0)) ∪
              (S.filter (fun s => (ψ s).1 - (ψ s).2 = 0))).card) := by
              gcongr; exact Finset.card_union_le _ _
        _ ≤ (S.filter (fun s => (ψ s).1 = 0)).card +
            ((S.filter (fun s => (ψ s).2 = 0)).card +
             ((S.filter (fun s => (ψ s).1 + (ψ s).2 = 0)).card +
              (S.filter (fun s => (ψ s).1 - (ψ s).2 = 0)).card)) := by
              gcongr; exact Finset.card_union_le _ _
        _ = 8 := by rw [hS1, hS2, hS3, hS4]
    have hS14 : S.card = 14 := cayley_card_S_eq_14 h1 hsym hC
    omega

end CayleyGraphAndObstruction

end Conway99
