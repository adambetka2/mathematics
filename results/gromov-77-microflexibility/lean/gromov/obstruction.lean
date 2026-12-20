module

public import gromov.dimensions
public import gromov.spencer
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
Sharp obstruction on formal jets. A splitting of a first-order operator
that kills a translation would give a copy of every target jet together
with one more scalar jet in the source. Rectangular truncations suffice.
-/

set_option autoImplicit false
noncomputable section

namespace Gromov.Jets

variable {n k : ℕ} {S T U K : Type} [Field K]

/-- Restrict to a rectangular set of derivative indices. -/
def cut (k : ℕ) : Jet n S K →ₗ[K] ((S × Box n k) → K) where
  toFun z p := z p.1 (coord p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Fill the equation slots by an arbitrary array of target jets. -/
def fill : ((Option T × Box n k) → K) →ₗ[K] Jet n T K where
  toFun c t a := if h : ∀ i, a i < k then c (some t, fun i => ⟨a i, h i⟩) else 0
  map_add' := by
    intro x y
    funext t a
    simp only [Pi.add_apply]
    split <;> simp
  map_smul' := by
    intro r y
    funext t a
    simp only [Pi.smul_apply, RingHom.id_apply]
    split <;> simp

lemma fill_entry (c : (Option T × Box n k) → K) (t : T) (a : Box n k) :
    fill c t (coord a) = c (some t, a) := by
  have ha : ∀ i, coord a i < k := fun i => (a i).isLt
  simp only [fill, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left ha]
  rfl

lemma fill_zero {c : (Option T × Box n k) → K} (h : ∀ t a, c (some t,a) = 0) :
    fill c = 0 := by
  funext t a
  simp [fill, h]

/-- The extra scalar jets enter in a single column translated by the leading index. -/
def extra (s : S) (b : MI n) :
    ((Option T × Box n k) → K) →ₗ[K] Jet n S K where
  toFun c := ∑ a : Box n k, c (none, a) • spike s (b + coord a)
  map_add' := by
    intro u v
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro r u
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

lemma cut_zero {z : Jet n S K} (h : cut k z = 0) {a : MI n}
    (ha : ∀ i, a i < k) (s : S) : z s a = 0 :=
  congrFun h (s, fun i => ⟨a i, ha i⟩)

lemma Loss.first {A : Op n U S T K} (hl : Loss A 1) (x : U) {z : Jet n S K}
    (h : cut (k+1) z = 0) (t : T) (a : Box n k) : A x z t (coord a) = 0 := by
  refine hl x z t _ fun s d hd => cut_zero h (fun i => ?_) s
  exact lt_of_le_of_lt (hd i) (Nat.succ_lt_succ (a i).isLt)

lemma extra_injective {C : Calculus n U K} {P : Op n U S S K}
    (hP : Prolonged C P) (s : S) (b : MI n) (x : U)
    (lead : P x (spike s b) s 0 ≠ 0)
    (top : ∀ c, toLex b < toLex c → ∀ y, P y (spike s c) s 0 = 0)
    {c : (Option T × Box n k) → K}
    (h : ∀ a : Box n k, P x (extra s b c) s (coord a) = 0) :
    ∀ a, c (none,a) = 0 := by
  classical
  by_contra! hne
  let F := Finset.univ.filter (fun a : Box n k => c (none,a) ≠ 0)
  have nonempty : F.Nonempty := by
    obtain ⟨a, ha⟩ := hne
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  obtain ⟨a, ha, hmin⟩ := F.exists_min_image (fun a => toLex (coord a)) nonempty
  have ea := h a
  have ht := triangular hP s s b top (coord a)
  change P x (∑ j : Box n k, c (none,j) • spike s (b + coord j)) s (coord a) = 0 at ea
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at ea
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)] at ea
  · rw [ht.1 x] at ea
    exact (mul_ne_zero (Finset.mem_filter.mp ha).2 lead) ea
  · intro j _ hj
    by_cases hz : c (none,j) = 0
    · rw [hz, zero_mul]
    have hjm := hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
    have hlt : toLex (coord a) < toLex (coord j) := by
      exact lt_of_le_of_ne hjm (fun e => hj (coord_injective (toLex.injective e.symm)))
    have hh : toLex (b + coord a) < toLex (b + coord j) := by
      rw [add_comm b, add_comm b]
      exact (lex_shift b).mpr hlt
    rw [ht.2 _ hh x, mul_zero]

variable {C : Calculus n U K} {D : Op n U S T K} {R : Op n U T S K}

/-- The injection is (y,z) ↦ R y + (1 - R D) z, followed by truncation. -/
theorem extra_copy (hD : Prolonged C D) (hR : Prolonged C R)
    (hd : Loss D 1) (inv : ∀ x y, D x (R x y) = y)
    (s : S) (trans : ∀ x, D x (spike s 0) = 0) [Nonempty U] (k : ℕ) :
    ∃ f : ((Option T × Box n k) → K) →ₗ[K] ((S × Box n (k+1)) → K),
      Function.Injective f := by
  let P : Op n U S S K := fun x => LinearMap.id - (R x).comp (D x)
  have hP : Prolonged C P := (hR.comp hD).complement
  have hzero (x : U) (v) : D x (P x v) = 0 := by
    change D x (v - R x (D x v)) = 0
    rw [map_sub, inv, sub_self]
  have h : ∃ x, P x (spike s 0) s 0 ≠ 0 := by
    obtain ⟨x⟩ := ‹Nonempty U›
    use x
    change ((spike s 0 : Jet n S K) - R x (D x (spike s 0))) s 0 ≠ 0
    rw [trans, map_zero, sub_zero]
    simp [spike]
  obtain ⟨b, ⟨x, lead⟩, top⟩ := leading_column hP s s h
  let A : ((Option T × Box n k) → K) →ₗ[K] Jet n S K :=
    (R x).comp fill + (P x).comp (extra s b)
  refine ⟨(cut (k+1)).comp A, ?_⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  change cut (k+1) (A c) = 0 at hc
  have de : D x (A c) = fill c := by
    change D x (R x (fill c) + P x (extra s b c)) = _
    rw [map_add, inv, hzero, add_zero]
  have he (t : T) (a : Box n k) : c (some t,a) = 0 := by
    rw [← fill_entry c t a, ← de]
    exact hd.first x hc t a
  have hz : A c = P x (extra s b c) := by
    change R x (fill c) + P x (extra s b c) = _
    rw [fill_zero he, map_zero, zero_add]
  rw [hz] at hc
  have hn := extra_injective hP s b x lead top (c := c) (fun a =>
    cut_zero hc (fun i => Nat.lt_succ_of_lt (a i).isLt) s)
  funext ⟨o, a⟩
  cases o with
  | none => exact hn a
  | some t => exact he t a

/-- A first-order system annihilating the constant columns has strictly
more unknowns than equations whenever it splits by a differential operator.
This includes the square case and uses no symbol rank assumption on D. -/
theorem strict_threshold [Fintype S] [Fintype T] [Nonempty T] [Nonempty U]
    (hD : Prolonged C D) (hR : Prolonged C R) (hd : Loss D 1)
    (inv : ∀ x y, D x (R x y) = y)
    (trans : ∀ x s, D x (spike s 0) = 0) :
    Fintype.card T < Fintype.card S := by
  classical
  have hs : Nonempty S := by
    by_contra h
    obtain ⟨x⟩ := ‹Nonempty U›
    obtain ⟨t⟩ := ‹Nonempty T›
    have hz : R x (spike t 0) = 0 := funext fun s => (h ⟨s⟩).elim
    have he := inv x (spike t 0)
    rw [hz, map_zero] at he
    have he' := congrFun (congrFun he t) 0
    simp [spike] at he'
  obtain ⟨s⟩ := hs
  let k := (Fintype.card T + 1) * n * 1 + 1
  obtain ⟨f, hf⟩ := extra_copy hD hR hd inv s (fun x => trans x s) k
  have bd := LinearMap.finrank_le_finrank_of_injective hf
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Box,
    Fintype.card_option, Fintype.card_fun, Fintype.card_fin] at bd
  by_contra! h
  have eq := bd.trans (Nat.mul_le_mul_right ((k+1)^n) h)
  exact (not_le_of_gt (Gromov.box_gap (Fintype.card T) 1 n k (Nat.lt_succ_self _))) eq

/-- Slot-count version. The first-order bound and translation condition
will come directly from the coordinate metric operator. -/
theorem no_inverse [Nonempty U] {q : ℕ} (hn : 0 < n) (hq : q ≤ slots n)
    (D : Op n U (Fin q) (Fin (slots n)) K) (hD : Prolonged C D) (hd : Loss D 1)
    (trans : ∀ x s, D x (spike s 0) = 0) :
    ¬∃ R : Op n U (Fin (slots n)) (Fin q) K,
       Prolonged C R ∧ ∀ x y, D x (R x y) = y := by
  have : NeZero (slots n) := ⟨(slots_pos hn).ne'⟩
  rintro ⟨R, hR, inv⟩
  have hl := strict_threshold hD hR hd inv trans
  simp only [Fintype.card_fin] at hl
  exact (not_lt_of_ge hq) hl

end Gromov.Jets
end
