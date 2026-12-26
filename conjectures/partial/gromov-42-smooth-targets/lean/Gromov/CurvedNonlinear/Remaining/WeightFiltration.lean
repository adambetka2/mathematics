module

public import Gromov.CurvedNonlinear.Remaining.IntegralWeights
public import Mathlib.RingTheory.Finiteness.Ideal

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Frontier.Weights

open Module

variable {V : Type} [AddCommGroup V] [Module ℚ V] {D : End ℚ V}

theorem filtered (L : ℕ → Submodule ℚ V) (h0 : L 0 = ⊤) (hs : ∀ i, Stable D (L i))
    (b : ℕ) (h : ∀ n x, x ∈ L n → Sum D (L (n+1)) ⊤ (Band (n+b)) x) (m : ℕ) (x : V) :
    Sum D (L m) ⊤ (Band (m+b)) x := by
  induction m with
  | zero =>
    rw [h0]
    exact .one Submodule.mem_top (Band.zero _) (pure_of_mem Submodule.mem_top)
  | succ m ih =>
    apply Sum.translate (hs _) (stable_top D) (S := L m)
    · exact fun y hy => (h m y hy).mono le_rfl (fun _ hp => hp.mono (by omega))
    exact ih.mono le_rfl (fun _ hp => hp.mono (by omega))

variable {A : Type} [CommRing A] [Algebra ℚ A] {d : End ℚ A} {I : Ideal A}

abbrev sub (I : Ideal A) := I.restrictScalars ℚ

structure Filtration (d : End ℚ A) (I : Ideal A) : Prop where
  product : Connection d d
  range : ∀ x, d x ∈ I
  first : ∀ x ∈ I, Sum d (sub (I ^ 2)) (sub I) (Band 1) x

lemma stable_product {I J : Ideal A} (hd : Connection d d)
    (hi : Stable d (sub I)) (hj : Stable d (sub J)) : Stable d (sub (I * J)) := by
  intro x hx
  change x ∈ I * J at hx
  change d x ∈ I * J
  refine Submodule.mul_induction_on (C := fun x => d x ∈ I * J) hx ?_ ?_
  · intro a ha b hb
    change d (a • b) ∈ _
    rw [hd]
    exact (I * J).add_mem (Ideal.mul_mem_mul (hi _ ha) hb) (Ideal.mul_mem_mul ha (hj _ hb))
  · intro a b ha hb
    rw [map_add]
    exact (I * J).add_mem ha hb

lemma stable_power (hd : Connection d d) (hi : Stable d (sub I)) (j : ℕ) :
    Stable d (sub (I ^ j)) := by
  induction j with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact stable_top _
  | succ j ih =>
    rw [pow_succ]
    exact stable_product hd ih hi

namespace Filtration

variable (F : Filtration d I)
include F

lemma stable : Stable d (sub I) := fun x _ => F.range x

lemma power (j : ℕ) : Stable d (sub (I^j)) := stable_power F.product F.stable j

lemma layer (j : ℕ) (x : A) (hx : x ∈ I^j) :
    Sum d (sub (I^(j+1))) (sub (I^j)) (Band j) x := by
  induction j generalizing x with
  | zero =>
    refine .one hx (Band.zero 0) ⟨1, ?_⟩
    rw [pow_one (shift d 0), shift_apply, zero_smul, sub_zero, show (0:ℕ)+1 = 1 from rfl, pow_one]
    exact F.range x
  | succ j ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on (C := fun x =>
      Sum d (sub (I^(j+1+1))) (sub (I^(j+1))) (Band (j+1)) x) hx ?_ (fun _ _ => Sum.add)
    intro a ha b hb
    refine (ih a ha).product (F.first b hb) F.product (F.power j) F.stable (F.power _) ?_ ?_ ?_
    · intro r hr s hs
      change r * s ∈ I^(j+1+1)
      rw [pow_succ]
      exact Ideal.mul_mem_mul hr hs
    · intro r hr s hs
      change r * s ∈ I^(j+2)
      rw [pow_add]
      exact Ideal.mul_mem_mul hr hs
    · intro r hr s hs
      change r * s ∈ I^(j+1)
      rw [pow_succ]
      exact Ideal.mul_mem_mul hr hs

theorem split (m : ℕ) (x : A) : Sum d (sub (I^m)) ⊤ (Band m) x := by
  apply filtered (D := d) (fun j => sub (I^j)) _ F.power 0 _ m x
  · rw [pow_zero, Ideal.one_eq_top]; rfl
  · intro j y hy
    exact (F.layer j y hy).mono le_top (fun _ h => h)

lemma lift {L : Ideal A} (hL : Stable d (sub L)) {k : ℤ} {x : A}
    (h : Pure d (sub L) k x) (m : ℕ) :
    ∃ a : A, Pure d (sub (I^m)) k a ∧ x - a ∈ L := by
  let S := sub (L ⊔ I^m)
  have hS : Stable d S := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (show z ∈ L ⊔ I^m from hz)
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_, hL _ ha, _, F.power _ _ hb, rfl⟩
  have hs : sub (I^m) ≤ S := fun _ hz => show _ ∈ L ⊔ I^m from (le_sup_right : I^m ≤ L ⊔ I^m) hz
  have h' : Pure d S k x :=
    h.enlarge (fun _ hz => show _ ∈ L ⊔ I^m from (le_sup_left : L ≤ L ⊔ I^m) hz)
  obtain ⟨a, _, hp, ha⟩ := (F.split m x).lift (F.power _) hs hS h'
  obtain ⟨u, hu, v, hv, he⟩ := Submodule.mem_sup.mp (show x - a ∈ L ⊔ I^m from ha)
  refine ⟨a+v, hp.add (pure_of_mem hv) (F.power _), ?_⟩
  rwa [← sub_sub, ← he, add_sub_cancel_right]

variable [Module A V] [IsScalarTower ℚ A V]

abbrev level (I : Ideal A) (V : Type) [AddCommGroup V] [Module ℚ V] [Module A V]
    [IsScalarTower ℚ A V] (j : ℕ) :=
  ((I^j) • (⊤ : Submodule A V)).restrictScalars ℚ

omit F in
lemma level_mem {j : ℕ} {a : A} (ha : a ∈ I^j) (v : V) : a • v ∈ level I V j :=
  Submodule.smul_mem_smul (I := I^j) (N := (⊤ : Submodule A V)) ha Submodule.mem_top

lemma stable_level (h : Connection d D) (j : ℕ) : Stable D (level I V j) := by
  intro x hx
  refine Submodule.smul_induction_on (I := I^j) (N := ⊤) (p := fun v => D v ∈ level I V j)
    hx ?_ ?_
  · intro r hr v hv
    rw [h]
    have h' : d r ∈ I^j := F.power j r hr
    exact (level I V j).add_mem (level_mem h' v) (level_mem hr (D v))
  · intro x y hx hy
    rw [map_add]
    exact (level I V j).add_mem hx hy

theorem module_split (h : Connection d D) {b : ℕ}
    (hw : ∀ x, Sum D (level I V 1) ⊤ (Band b) x)
    (m : ℕ) (hm : ∀ r ∈ I^m, ∀ v : V, r • v = 0) (x : V) :
    Sum D ⊥ ⊤ (Band (m+b)) x := by
  have he : level I V m = ⊥ := by
    have hz : I^m • (⊤ : Submodule A V) ≤ ⊥ :=
      Submodule.smul_le.mpr (fun r hr v _ => hm r hr v)
    rw [level, le_bot_iff.mp hz]
    rfl
  rw [← he]
  apply filtered (level I V) _ (F.stable_level h) b _ m x
  · rw [level, pow_zero, Submodule.one_smul]
    rfl
  intro j u hu
  refine Submodule.smul_induction_on (I := I^j) (N := ⊤) (p := fun v =>
    Sum D (level I V (j+1)) ⊤ (Band (j+b)) v) hu ?_ (fun _ _ => Sum.add)
  intro a ha v _
  refine (F.layer j a ha).product (hw v) h (F.power j) (stable_top D) (F.stable_level h _) ?_ ?_
    (fun _ _ _ _ => Submodule.mem_top)
  · intro r hr w _
    exact level_mem (show r ∈ I^(j+1) from hr) w
  · intro r hr w hw'
    change r • w ∈ (I ^ (j+1)) • (⊤ : Submodule A V)
    rw [pow_add, Submodule.mul_smul]
    exact Submodule.smul_mem_smul (I := I^j) (N := I^1 • (⊤ : Submodule A V)) hr hw'

end Filtration

end Gromov.CurvedNonlinear.Frontier.Weights
end
