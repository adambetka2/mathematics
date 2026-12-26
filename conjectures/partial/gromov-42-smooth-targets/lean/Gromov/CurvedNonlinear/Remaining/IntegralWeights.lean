module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Algebra.Module.LinearMap.Rat
public import Mathlib.RingTheory.Ideal.Operations

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Frontier.Weights

open Module

variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {D : End ℚ V} {L U : Submodule ℚ V} {k l : ℤ} {x y : V}

def Stable (D : End ℚ V) (L : Submodule ℚ V) : Prop :=
  ∀ x ∈ L, D x ∈ L

def shift (D : End ℚ V) (k : ℤ) := D - (k : ℚ) • (1 : End ℚ V)

lemma shift_apply (D : End ℚ V) (k : ℤ) (x : V) :
    shift D k x = D x - k • x := by
  simp [shift, Int.cast_smul_eq_zsmul]

lemma Stable.shift_mem (h : Stable D L) (hx : x ∈ L) (k : ℤ) :
    shift D k x ∈ L := by
  rw [shift_apply]
  exact L.sub_mem (h x hx) (by rw [← Int.cast_smul_eq_zsmul ℚ]; exact L.smul_mem _ hx)

lemma stable_top (D : End ℚ V) : Stable D ⊤ := fun _ _ => Submodule.mem_top
lemma stable_bot (D : End ℚ V) : Stable D ⊥ := by
  intro x hx
  rw [Submodule.mem_bot] at hx ⊢
  rw [hx, map_zero]

def Pure (D : End ℚ V) (L : Submodule ℚ V) (k : ℤ) (x : V) : Prop :=
  ∃ n : ℕ, (shift D k ^ n) x ∈ L

lemma pure_of_mem (hx : x ∈ L) : Pure D L k x :=
  ⟨0, by rwa [pow_zero, one_apply_eq_self]⟩

lemma Pure.up (h : Pure D L k (shift D k x)) : Pure D L k x := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n+1, by rwa [pow_succ, mul_apply_eq_comp]⟩

lemma Pure.down (hL : Stable D L) (h : Pure D L k x) : Pure D L k (shift D k x) := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp]
  exact hL.shift_mem hn k

lemma Pure.bound (hL : Stable D L) {i j : ℕ} (hij : i ≤ j) (hi : (shift D k ^ i) x ∈ L) :
    (shift D k ^ j) x ∈ L := by
  induction j, hij using Nat.le_induction with
  | base => exact hi
  | succ j _ ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact hL.shift_mem ih _

lemma Pure.add (h : Pure D L k x) (g : Pure D L k y) (hL : Stable D L) :
    Pure D L k (x+y) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := g
  refine ⟨max i j, ?_⟩
  rw [map_add]
  exact L.add_mem (Pure.bound hL (le_max_left _ _) hi) (Pure.bound hL (le_max_right _ _) hj)

lemma Pure.smul (h : Pure D L k x) (a : ℚ) : Pure D L k (a • x) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by rw [map_smul]; exact L.smul_mem a hn⟩

lemma Pure.neg (h : Pure D L k x) : Pure D L k (-x) := by
  simpa only [neg_one_smul] using h.smul (-1)

lemma Pure.sub (h : Pure D L k x) (g : Pure D L k y) (hL : Stable D L) :
    Pure D L k (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg hL

lemma Pure.apply (h : Pure D L k x) (hL : Stable D L) : Pure D L k (D x) := by
  have he := (h.down hL).add (h.smul (k : ℚ)) hL
  rwa [shift_apply, Int.cast_smul_eq_zsmul, sub_add_cancel] at he

inductive Sum (D : End ℚ V) (L U : Submodule ℚ V) (P : ℤ → Prop) : V → Prop
  | zero : Sum D L U P 0
  | one {x : V} {k : ℤ} : x ∈ U → P k → Pure D L k x → Sum D L U P x
  | add {x y : V} : Sum D L U P x → Sum D L U P y → Sum D L U P (x+y)

variable {P F : ℤ → Prop}

lemma Sum.mem (h : Sum D L U P x) : x ∈ U := by
  induction h with
  | zero => exact U.zero_mem
  | one h _ _ => exact h
  | add _ _ h g => exact U.add_mem h g

lemma Sum.mono (h : Sum D L U P x) {U' : Submodule ℚ V}
    (hu : U ≤ U') (hp : ∀ i, P i → F i) : Sum D L U' F x := by
  induction h with
  | zero => exact .zero
  | one h h' g => exact .one (hu h) (hp _ h') g
  | add _ _ h g => exact h.add g

lemma Sum.smul (h : Sum D L U P x) (a : ℚ) : Sum D L U P (a • x) := by
  induction h with
  | zero => rw [smul_zero]; exact .zero
  | one hx hk g => exact .one (U.smul_mem a hx) hk (g.smul a)
  | add _ _ h g => rw [smul_add]; exact h.add g

lemma Sum.neg (h : Sum D L U P x) : Sum D L U P (-x) := by
  simpa only [neg_one_smul] using h.smul (-1)

lemma Sum.sub (h : Sum D L U P x) (g : Sum D L U P y) : Sum D L U P (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

lemma Sum.apply (h : Sum D L U P x) (hL : Stable D L) (hU : Stable D U) :
    Sum D L U P (D x) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | one hx hk g => exact .one (hU _ hx) hk (g.apply hL)
  | add _ _ h g => rw [map_add]; exact h.add g

lemma Sum.split (h : Sum D L U P x) (hL : Stable D L) (k : ℤ) :
    ∃ a b, x = a+b ∧ a ∈ U ∧ Pure D L k a ∧ Sum D L U (fun i => P i ∧ i ≠ k) b := by
  induction h with
  | zero => exact ⟨0, 0, (zero_add _).symm, U.zero_mem, pure_of_mem L.zero_mem, .zero⟩
  | @one x i hx hi h =>
    by_cases he : i = k
    · subst i
      exact ⟨x, 0, (add_zero _).symm, hx, h, .zero⟩
    exact ⟨0, x, (zero_add _).symm, U.zero_mem, pure_of_mem L.zero_mem, .one hx ⟨hi, he⟩ h⟩
  | add _ _ h g =>
    obtain ⟨a, b, rfl, ha, hp, hb⟩ := h
    obtain ⟨u, v, rfl, hu, hq, hv⟩ := g
    exact ⟨a+u, b+v, by abel, U.add_mem ha hu, hp.add hq hL, hb.add hv⟩

lemma shift_change (D : End ℚ V) (k l : ℤ) (x : V) :
    shift D k x = shift D l x + ((l : ℚ) - k) • x := by
  simp only [shift_apply, sub_smul, Int.cast_smul_eq_zsmul]
  abel

lemma pure_inverse (hL : Stable D L) (hU : Stable D U) (hne : l ≠ k)
    (hx : x ∈ U) (h : Pure D L l x) :
    ∃ y ∈ U, Pure D L l y ∧ x - shift D k y ∈ L := by
  obtain ⟨i, hi⟩ := h
  have hc : (l : ℚ) - k ≠ 0 := sub_ne_zero.mpr (Int.cast_injective.ne hne)
  induction i generalizing x with
  | zero =>
    rw [pow_zero, one_apply_eq_self] at hi
    exact ⟨0, U.zero_mem, pure_of_mem L.zero_mem, by rwa [map_zero, sub_zero]⟩
  | succ i ih =>
    have hp : Pure D L l x := ⟨_, hi⟩
    rw [pow_succ, mul_apply_eq_comp] at hi
    obtain ⟨z, hz, hq, he⟩ := ih (hU.shift_mem hx _) hi
    refine ⟨((l : ℚ)-k)⁻¹ • (x-z), U.smul_mem _ (U.sub_mem hx hz), (hp.sub hq hL).smul _, ?_⟩
    have hh : x - shift D k (((l : ℚ)-k)⁻¹ • (x-z)) =
        -((l : ℚ)-k)⁻¹ • (shift D l x - shift D k z) := by
      rw [map_smul, map_sub, shift_change D k l x, neg_smul, smul_sub, smul_add,
        inv_smul_smul₀ hc, smul_sub]
      abel
    rw [hh]
    exact L.smul_mem _ he

lemma Sum.inverse (h : Sum D L U P x) (hL : Stable D L) (hU : Stable D U)
    (hn : ∀ i, P i → i ≠ k) : ∃ y, Sum D L U P y ∧ x - shift D k y ∈ L := by
  induction h with
  | zero => exact ⟨0, .zero, by simp⟩
  | one hx hi h =>
    obtain ⟨z, hz, hq, he⟩ := pure_inverse hL hU (hn _ hi) hx h
    exact ⟨z, .one hz hi hq, he⟩
  | @add x y _ _ h g =>
    obtain ⟨u, hu, h1⟩ := h
    obtain ⟨v, hv, h2⟩ := g
    refine ⟨u+v, hu.add hv, ?_⟩
    rw [map_add, add_sub_add_comm]
    exact L.add_mem h1 h2

lemma Sum.solve (h : Sum D L U P (shift D k x)) (hL : Stable D L) (hU : Stable D U)
    (hk : P k) (hx : x ∈ U) : Sum D L U P x := by
  obtain ⟨a,b,he,_,ha,hb⟩ := h.split hL k
  obtain ⟨v,hv,hr⟩ := hb.inverse hL hU (fun _ i => i.2)
  have h0 : Pure D L k (x-v) := by
    apply Pure.up
    rw [map_sub, he, add_sub_assoc]
    exact ha.add (pure_of_mem hr) hL
  rw [← sub_add_cancel x v]
  exact Sum.add (.one (U.sub_mem hx hv.mem) hk h0) (hv.mono le_rfl (fun _ i => i.1))

lemma Pure.enlarge (h : Pure D L k x) {S : Submodule ℚ V} (hs : L ≤ S) : Pure D S k x := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, hs hn⟩

lemma Pure.part (h : Pure D L k x) (hL : Stable D L) :
    Submodule.Quotient.mk x ∈ End.genEigenspace (L.mapQ L D (fun _ h0 => hL _ h0)) (k : ℚ) ⊤ := by
  rw [End.mem_genEigenspace_top]
  obtain ⟨n, hn⟩ := h
  have he (m : ℕ) :
      (shift (L.mapQ L D (fun _ h0 => hL _ h0)) k ^ m) (Submodule.Quotient.mk x) =
        Submodule.Quotient.mk ((shift D k ^ m) x) := by
    induction m with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp, shift_apply,
        Submodule.mapQ_apply, shift_apply]
      rfl
  refine ⟨n, LinearMap.mem_ker.mpr ?_⟩
  exact (he n).trans ((Submodule.Quotient.mk_eq_zero L).mpr hn)

lemma Pure.disjoint (h : Pure D L k x) (g : Sum D L U P x) (hL : Stable D L)
    (hn : ∀ i, P i → i ≠ k) : x ∈ L := by
  let D' : End ℚ (V ⧸ L) := L.mapQ L D (fun _ h0 => hL _ h0)
  let T (i : ℤ) := D'.genEigenspace (i : ℚ) ⊤
  have hi : iSupIndep T :=
    (D'.independent_genEigenspace ⊤).comp (Int.cast_injective (α := ℚ))
  have hs : Submodule.Quotient.mk x ∈ ⨆ j : ℤ, ⨆ _ : j ≠ k, T j := by
    clear h
    induction g with
    | zero => exact Submodule.zero_mem _
    | one _ hp h' =>
      exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem (hn _ hp) (h'.part hL))
    | add _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
  exact (Submodule.Quotient.mk_eq_zero L).mp
    (Submodule.disjoint_def.mp (iSupIndep_def.mp hi k) _ (h.part hL) hs)

lemma Sum.enlarge (h : Sum D L U P x) {S : Submodule ℚ V} (hs : L ≤ S) :
    Sum D S U P x := by
  induction h with
  | zero => exact .zero
  | one hx hk p => exact .one hx hk (p.enlarge hs)
  | add _ _ a b => exact a.add b

lemma Sum.lift (h : Sum D L U P x) (hL : Stable D L)
    {S : Submodule ℚ V} (hs : L ≤ S) (hS : Stable D S) (hx : Pure D S k x) :
    ∃ a ∈ U, Pure D L k a ∧ x - a ∈ S := by
  obtain ⟨a,b,rfl,ha,hk,hb⟩ := h.split hL k
  refine ⟨a, ha, hk, ?_⟩
  rw [add_sub_cancel_left]
  have hp := hx.sub (hk.enlarge hs) hS
  rw [add_sub_cancel_left] at hp
  exact hp.disjoint (hb.enlarge hs) hS fun _ i => i.2

lemma Sum.of_pure {S : Submodule ℚ V} (hL : Stable D L) (hU : Stable D U)
    (h : ∀ y ∈ S, Sum D L U P y) (hk : P k) (hx : x ∈ U) (hp : Pure D S k x) :
    Sum D L U P x := by
  obtain ⟨n,hn⟩ := hp
  induction n generalizing x with
  | zero => rw [pow_zero, one_apply_eq_self] at hn; exact h x hn
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp] at hn
    exact (ih (hU.shift_mem hx _) hn).solve hL hU hk hx

lemma Sum.translate {S : Submodule ℚ V} (hL : Stable D L) (hU : Stable D U)
    (h : ∀ y ∈ S, Sum D L U P y) (hs : Sum D S U P x) : Sum D L U P x := by
  induction hs with
  | zero => exact .zero
  | one hx hk hp => exact Sum.of_pure hL hU h hk hx hp
  | add _ _ a b => exact a.add b

def Band (s : ℕ) (k : ℤ) : Prop := -(s : ℤ) ≤ k ∧ k ≤ s

lemma Band.zero (s : ℕ) : Band s 0 := by unfold Band; omega

lemma Band.add {m n : ℕ} (a : Band m k) (b : Band n l) : Band (m+n) (k+l) := by
  unfold Band at *
  omega

lemma Band.mono {m n : ℕ} (a : Band m k) (b : m ≤ n) : Band n k := by
  unfold Band at *
  omega

section Product

variable {A : Type} [CommRing A] [Algebra ℚ A] [Module A V]
  {d : End ℚ A} {I W : Submodule ℚ A} {S : Submodule ℚ V} {a : A}

def Connection (d : End ℚ A) (D : End ℚ V) : Prop :=
  ∀ r v, D (r • v) = d r • v + r • D v

lemma Connection.shifted (h : Connection d D) (a : A) (x : V) (k l : ℤ) :
    shift D (k+l) (a • x) = shift d k a • x + a • shift D l x := by
  rw [shift_apply, shift_apply, shift_apply, h, add_smul, sub_smul, smul_sub,
    smul_assoc, smul_comm a l]
  abel

lemma Pure.product (ha : Pure d I k a) (hx : Pure D L l x) (h : Connection d D)
    (hw : Stable d W) (hu : Stable D U) (hs : Stable D S)
    (h1 : ∀ r ∈ I, ∀ v ∈ U, r • v ∈ S) (h2 : ∀ r ∈ W, ∀ v ∈ L, r • v ∈ S)
    (ar : a ∈ W) (xv : x ∈ U) : Pure D S (k+l) (a • x) := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hx
  induction i generalizing a x j with
  | zero =>
    rw [pow_zero, one_apply_eq_self] at hi
    exact pure_of_mem (h1 _ hi _ xv)
  | succ i ih =>
    rw [pow_succ, mul_apply_eq_comp] at hi
    induction j generalizing x with
    | zero =>
      rw [pow_zero, one_apply_eq_self] at hj
      exact pure_of_mem (h2 _ ar _ hj)
    | succ j gh =>
      apply Pure.up
      rw [h.shifted]
      refine Pure.add (ih (hw.shift_mem ar k) xv hi _ hj) ?_ hs
      rw [pow_succ, mul_apply_eq_comp] at hj
      exact gh (hu.shift_mem xv l) hj

lemma Sum.product {m n : ℕ} (ha : Sum d I W (Band m) a) (hx : Sum D L U (Band n) x)
    {B : Submodule ℚ V} (h : Connection d D)
    (hw : Stable d W) (hu : Stable D U) (hs : Stable D S)
    (h1 : ∀ r ∈ I, ∀ v ∈ U, r • v ∈ S) (h2 : ∀ r ∈ W, ∀ v ∈ L, r • v ∈ S)
    (h3 : ∀ r ∈ W, ∀ v ∈ U, r • v ∈ B) :
    Sum D S B (Band (m+n)) (a • x) := by
  induction ha with
  | zero => rw [zero_smul]; exact .zero
  | add _ _ p q => rw [add_smul]; exact p.add q
  | one hr hi hpr =>
    induction hx with
    | zero => rw [smul_zero]; exact .zero
    | add _ _ p q => rw [smul_add]; exact p.add q
    | one hv hj hpv =>
      exact .one (h3 _ hr _ hv) (hi.add hj) (hpr.product hpv h hw hu hs h1 h2 hr hv)

lemma Pure.times {I : Ideal A} {a b : A} (ha : Pure d (I.restrictScalars ℚ) k a)
    (hb : Pure d (I.restrictScalars ℚ) l b)
    (h : Connection d d) (hi : Stable d (I.restrictScalars ℚ)) :
    Pure d (I.restrictScalars ℚ) (k+l) (a*b) :=
  ha.product hb h (stable_top d) (stable_top d) hi
    (fun _ hr z _ => I.mul_mem_right z hr) (fun z _ _ hb => I.mul_mem_left z hb)
    Submodule.mem_top Submodule.mem_top

lemma Pure.act {I : Ideal A} (ha : Pure d (I.restrictScalars ℚ) k a) (hx : Pure D ⊥ l x)
    (h : Connection d D) (hi : ∀ r ∈ I, ∀ v : V, r • v = 0) : Pure D ⊥ (k+l) (a • x) :=
  ha.product hx h (stable_top d) (stable_top D) (stable_bot D)
    (fun _ hr v _ => hi _ hr v) (fun z _ v hv => by rw [Submodule.mem_bot] at hv; simp [hv])
    Submodule.mem_top Submodule.mem_top

end Product

end Gromov.CurvedNonlinear.Frontier.Weights
end
