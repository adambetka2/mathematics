module

public import gromov.metric

@[expose] public section

/-! Testing on actual holonomic fields rather than arbitrary formal fibers.
We build Taylor monomials by multiplying by one centered coordinate at a time.
Only a first-order product rule is needed. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Jets

variable {n q : ℕ} {S T U K : Type} [Field K]

structure Coordinates (C : Calculus n U K) where
  center : U → Fin n → U → K
  vanish : ∀ p i, center p i p = 0
  centered_good : ∀ p i, C.good (center p i)
  centered_deriv : ∀ p i j x, C.d j (center p i) x = if i = j then 1 else 0
  good_add : ∀ f g, C.good f → C.good g → C.good (fun y => f y + g y)
  good_mul : ∀ f g, C.good f → C.good g → C.good (fun y => f y * g y)
  sum : ∀ i f g, C.good f → C.good g → ∀ x,
    C.d i (fun y => f y + g y) x = C.d i f x + C.d i g x
  product : ∀ i f g, C.good f → C.good g → ∀ x,
    C.d i (fun y => f y * g y) x = C.d i f x * g x + f x * C.d i g x

variable {C : Calculus n U K}

/-- The entries are smooth functions that really are successive derivatives
of the value field. Arbitrary sections of the jet bundle need not satisfy this. -/
structure Holonomic (C : Calculus n U K) (z : U → Jet n S K) : Prop where
  regular : Regular C z
  deriv : ∀ i s a x, C.d i (fun y => z y s a) x = z x s (a + unitMI i)

theorem holonomic_iff {z : U → Jet n S K} :
    Holonomic C z ↔ Regular C z ∧ ∀ i, spencer C i z = 0 := by
  constructor
  · intro h
    refine ⟨h.regular, fun i => ?_⟩
    funext x s a
    exact sub_eq_zero.mpr (h.deriv i s a x)
  · rintro ⟨h, he⟩
    refine ⟨h, fun i s a x => ?_⟩
    exact sub_eq_zero.mp (congrFun (congrFun (congrFun (he i) x) s) a)

theorem Prolonged.holonomic {A : Op n U S T K} (ha : Prolonged C A)
    {z : U → Jet n S K} (hz : Holonomic C z) : Holonomic C (fun x => A x (z x)) := by
  refine holonomic_iff.mpr ⟨ha.regular z hz.regular, fun i => ?_⟩
  rw [ha.commute i z hz.regular, (holonomic_iff.mp hz).2 i]
  funext x
  exact map_zero (A x)

theorem Holonomic.zero {z : U → Jet n S K} (hz : Holonomic C z)
    (val : ∀ x s, z x s 0 = 0) : ∀ x, z x = 0 := by
  intro x
  funext s a
  change z x s a = 0
  revert x
  induction a using mi_induction with
  | base => exact fun x => val x s
  | step a i ih =>
    intro x
    rw [← hz.deriv i s a x, show (fun y => z y s a) = fun _ => 0 from funext ih,
      C.d_const, Pi.zero_apply]

/-- Leibniz expansion for multiplication by the i-th centered coordinate. -/
def raiseTest (E : Coordinates C) (p : U) (i : Fin n) (z : U → Jet n S K) :
    U → Jet n S K := fun x s a =>
  E.center p i x * z x s a + (a i : K) * z x s (a - unitMI i)

lemma mi_sub_cancel {a b : MI n} (h : b ≤ a) : a - b + b = a :=
  funext fun i => Nat.sub_add_cancel (h i)

lemma pred_other (a : MI n) {i j : Fin n} (h : i ≠ j) :
    a + unitMI j - unitMI i = a - unitMI i + unitMI j := by
  funext k
  by_cases hk : k = i
  · subst k
    simp [unitMI, h]
  · simp [unitMI, hk]

lemma raised_holonomic (E : Coordinates C) (p : U) (i : Fin n)
    {z : U → Jet n S K} (hz : Holonomic C z) : Holonomic C (raiseTest E p i z) := by
  have g (s : S) (a : MI n) := E.good_mul _ _ (E.centered_good p i) (hz.regular s a)
  have f (s : S) (a : MI n) := E.good_mul _ _ (C.const_good (a i : K))
    (hz.regular s (a - unitMI i))
  refine ⟨fun s a => E.good_add _ _ (g s a) (f s a), ?_⟩
  intro j s a x
  unfold raiseTest
  rw [E.sum j _ _ (g s a) (f s a),
    E.product j _ _ (E.centered_good p i) (hz.regular s a),
    E.product j _ _ (C.const_good (a i : K)) (hz.regular s (a - unitMI i)),
    E.centered_deriv, C.d_const, Pi.zero_apply, hz.deriv, hz.deriv]
  by_cases h : i = j
  · subst j
    have e : a + unitMI i - unitMI i = a := by
      funext k
      simp
    rw [e]
    have aux : (a i : K) * z x s (a - unitMI i + unitMI i) = (a i : K) * z x s a := by
      by_cases hi : a i = 0
      · simp [hi]
      have hle : unitMI i ≤ a := by
        intro k
        by_cases hk : k = i
        · subst k
          simpa [unitMI] using Nat.one_le_iff_ne_zero.mpr hi
        · simp [unitMI, hk]
      rw [mi_sub_cancel hle]
    rw [aux]
    simp only [↓reduceIte, Pi.add_apply, unitMI, Nat.cast_add, Nat.cast_one]
    ring
  · rw [pred_other a h]
    simp [h, unitMI]

variable [CharZero K]

/-- The unrestricted equality of jets at a point can be tested using genuine
polynomial fields. No extension theorem for infinite Taylor series is needed. -/
theorem spike_test (E : Coordinates C) (p : U) (s : S) (b : MI n) :
    ∃ z : U → Jet n S K, Holonomic C z ∧ ∃ u : K, u ≠ 0 ∧ z p = u • spike s b := by
  classical
  induction b using mi_induction with
  | base =>
    refine ⟨fun _ => spike s 0, ⟨fun _ _ => C.const_good _, ?_⟩, 1, one_ne_zero,
      (one_smul _ _).symm⟩
    intro i r a x
    have he : a + unitMI i ≠ 0 := by
      intro h
      have := congrFun h i
      simp [unitMI] at this
    simp [C.d_const, spike, he]
  | step b i ih =>
    obtain ⟨z, hz, u, hu, he⟩ := ih
    refine ⟨raiseTest E p i z, raised_holonomic E p i hz, ((b i + 1 : ℕ) : K)*u,
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) hu, ?_⟩
    funext r a
    simp only [raiseTest, E.vanish, zero_mul, zero_add, he, Pi.smul_apply, smul_eq_mul]
    by_cases h : a = b + unitMI i
    · subst a
      have e : b + unitMI i - unitMI i = b := by funext k; simp
      simp [e, spike, unitMI]
    · have h' : (spike s (b + unitMI i) : Jet n S K) r a = 0 := by simp [spike, h]
      rw [h', mul_zero]
      by_cases hai : a i = 0
      · simp [hai]
      have ne : a - unitMI i ≠ b := by
        intro eq
        apply h
        rw [← eq, mi_sub_cancel]
        intro j
        by_cases hj : j = i
        · subst j
          simpa [unitMI] using Nat.one_le_iff_ne_zero.mpr hai
        · simp [unitMI, hj]
      simp [spike, ne]

/-- A finite-order prolonged operator can be tested on genuine smooth fields.
A test need only check the value equation, at every point. -/
theorem zero_on_tests [Fintype S] (E : Coordinates C)
    {A : Op n U S T K} (ha : Prolonged C A)
    (test : ∀ z, Holonomic C z → ∀ x t, A x (z x) t 0 = 0) :
    ∀ x y, A x y = 0 := by
  classical
  have kills (x : U) (s : S) (a : MI n) : A x (spike s a) = 0 := by
    obtain ⟨z, hz, u, hu, he⟩ := spike_test E x s a
    have h : A x (z x) = 0 := (ha.holonomic hz).zero (test z hz) x
    rw [he, map_smul] at h
    exact (smul_eq_zero.mp h).resolve_left hu
  obtain ⟨m, hm⟩ := ha.finite
  intro x y
  funext t a
  let k := (∑ i, a i) + m + 1
  let v : Jet n S K := ∑ r : S, ∑ b : Box n k, y r (coord b) • spike r (coord b)
  have he (r : S) (b : Box n k) : v r (coord b) = y r (coord b) := by
    simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _)]
    · rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
      · simp [spike]
      · intro c _ hc
        have hne : coord b ≠ coord c := fun h => hc (coord_injective h.symm)
        simp [spike, hne]
    · intro s _ hs
      simp [spike, Ne.symm hs]
  have hv : A x v = 0 := by simp [v, map_sum, kills]
  have hy : A x (y-v) t a = 0 := by
    refine hm _ _ _ _ fun r b hb => ?_
    have bd (i : Fin n) : b i < k := by
      have l : a i ≤ ∑ j, a j :=
        Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have := hb i
      unfold k
      omega
    exact sub_eq_zero.mpr (he r (fun i => ⟨b i, bd i⟩)).symm
  rw [map_sub, hv, sub_zero] at hy
  exact hy

/-- Version of the lower bound using pointwise metric equations on holonomic
symmetric tensor fields. No identity on arbitrary jets is assumed. -/
theorem metric_threshold_on_fields [Nonempty U] (E : Coordinates C) (hn : 0 < n)
    (X : U → Jet n (Fin q) K)
    {D : Op n U (Fin q) (SymSlot n) K} {R : Op n U (SymSlot n) (Fin q) K}
    (lin : Linearizes X D) (hD : Prolonged C D) (hR : Prolonged C R)
    (right : ∀ z, Holonomic C z → ∀ x i j,
      variation (X x) (R x (z x)) i j = z x (Sym2.mk i j) 0) :
    slots n < q := by
  have hP := (hD.comp hR).complement
  have eq := zero_on_tests E hP (by
    intro z hz x t
    refine Quot.inductionOn t ?_
    rintro ⟨i, j⟩
    change z x (Sym2.mk i j) 0 - D x (R x (z x)) (Sym2.mk i j) 0 = 0
    rw [lin, right z hz, sub_self])
  exact metric_threshold hn X lin hD hR (fun x y => (sub_eq_zero.mp (eq x y)).symm)

end Gromov.Jets
end
