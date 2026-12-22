module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.PiLex
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Max

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Jets

abbrev MI (n : ℕ) := Fin n → ℕ
abbrev Box (n k : ℕ) := Fin n → Fin k
abbrev Jet (n : ℕ) (S K : Type) := S → MI n → K

variable {n k : ℕ} {U S T V K : Type} [Field K]

def coord (a : Box n k) : MI n := fun i => (a i).val
def unitMI (i : Fin n) : MI n := fun j => if j = i then 1 else 0

lemma coord_injective : Function.Injective (coord (n := n) (k := k)) := by
  intro a b h
  exact funext fun i => Fin.ext (congrFun h i)

lemma unitMI_pos (i : Fin n) : toLex (0 : MI n) < toLex (unitMI i) := by
  apply Pi.toLex_strictMono
  refine lt_of_le_of_ne (fun j => Nat.zero_le _) ?_
  intro h
  have := congrFun h i
  simp [unitMI] at this

lemma mi_induction {P : MI n → Prop} (base : P 0)
    (step : ∀ a i, P a → P (a + unitMI i)) (a : MI n) : P a := by
  suffices ∀ d : ℕ, ∀ b : MI n, (∑ i, b i) ≤ d → P b from this _ a le_rfl
  intro d
  induction d with
  | zero =>
    intro b hb
    have e : b = 0 := by
      funext i
      exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := b)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hb)
    exact e.symm ▸ base
  | succ d ih =>
    intro b hb
    by_cases h : ∀ i, b i = 0
    · exact (show b = 0 from funext h).symm ▸ base
    obtain ⟨i, hi⟩ := not_forall.mp h
    let a : MI n := fun j => b j - unitMI i j
    have e : b = a + unitMI i := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [a, unitMI, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi)]
      · simp [a, unitMI, hj]
    rw [e] at hb ⊢
    simp only [Pi.add_apply, Finset.sum_add_distrib] at hb
    have hs : (∑ j, unitMI i j) = 1 := by
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · simp [unitMI]
      · intro j _ hj
        simp [unitMI, hj]
    rw [hs] at hb
    exact step a i (ih _ (by omega))

structure Calculus (n : ℕ) (U K : Type) [Field K] where
  good : (U → K) → Prop
  d : Fin n → (U → K) → U → K
  const_good : ∀ c, good (fun _ => c)
  sub_good : ∀ f g, good f → good g → good (f - g)
  d_const : ∀ i c, d i (fun _ => c) = 0
  d_sub : ∀ i f g, good f → good g → d i (f - g) = d i f - d i g

def Regular (C : Calculus n U K) (z : U → Jet n S K) : Prop :=
  ∀ s a, C.good (fun x => z x s a)

def spencer (C : Calculus n U K) (i : Fin n) (z : U → Jet n S K) :
    U → Jet n S K :=
  fun x s a => C.d i (fun y => z y s a) x - z x s (a + unitMI i)

abbrev Op (n : ℕ) (U S T K : Type) [Field K] :=
  U → Jet n S K →ₗ[K] Jet n T K

def Loss (A : Op n U S T K) (b : ℕ) : Prop :=
  ∀ x z t a, (∀ s c, (∀ i, c i ≤ a i + b) → z s c = 0) → A x z t a = 0

structure Prolonged (C : Calculus n U K) (A : Op n U S T K) : Prop where
  finite : ∃ b, Loss A b
  regular : ∀ z, Regular C z → Regular C (fun x => A x (z x))
  commute : ∀ i z, Regular C z →
    spencer C i (fun x => A x (z x)) = fun x => A x (spencer C i z x)

variable {C : Calculus n U K} {A : Op n U S T K} {B : Op n U T V K}

theorem Prolonged.comp (hB : Prolonged C B) (hA : Prolonged C A) :
    Prolonged C (fun x => (B x).comp (A x)) := by
  obtain ⟨a, ha⟩ := hA.finite
  obtain ⟨b, hb⟩ := hB.finite
  refine ⟨⟨b+a, ?_⟩, fun z hz => hB.regular _ (hA.regular z hz), ?_⟩
  · intro x z v d h
    refine hb x _ v d fun t e he => ha x _ t e fun s f hf => h s f fun i => ?_
    have := he i
    have := hf i
    omega
  · intro i z hz
    simp only [LinearMap.comp_apply, hB.commute i _ (hA.regular z hz), hA.commute i z hz]

theorem Prolonged.complement {P : Op n U S S K} (hP : Prolonged C P) :
    Prolonged C (fun x => LinearMap.id - P x) := by
  obtain ⟨b, hb⟩ := hP.finite
  refine ⟨⟨b, ?_⟩, ?_, ?_⟩
  · intro x z s a h
    change z s a - P x z s a = 0
    rw [hb x z s a h, h s a (fun i => Nat.le_add_right _ _), sub_zero]
  · intro z hz s a
    exact C.sub_good _ _ (hz s a) (hP.regular z hz s a)
  · intro i z hz
    have e := hP.commute i z hz
    funext x s a
    have h := congrFun (congrFun (congrFun e x) s) a
    change C.d i (fun y => P y (z y) s a) x - P x (z x) s (a + unitMI i) =
      P x (spencer C i z x) s a at h
    change C.d i ((fun y => z y s a) - (fun y => P y (z y) s a)) x -
        (z x s (a + unitMI i) - P x (z x) s (a + unitMI i)) =
      spencer C i z x s a - P x (spencer C i z x) s a
    rw [C.d_sub _ _ _ (hz s a) (hP.regular z hz s a), Pi.sub_apply, ← h]
    exact sub_sub_sub_comm _ _ _ _

open Classical in
def spike (s : S) (a : MI n) : Jet n S K :=
  fun t b => if t = s ∧ b = a then 1 else 0

def shift (i : Fin n) (z : Jet n S K) : Jet n S K :=
  fun t b => z t (b + unitMI i)

lemma shift_spike (s : S) (a : MI n) (i : Fin n) :
    shift i (spike s (a + unitMI i)) = (spike s a : Jet n S K) := by
  funext t b
  have h : b + unitMI i = a + unitMI i ↔ b = a := ⟨fun h => add_right_cancel h, by rintro rfl; rfl⟩
  unfold shift spike
  split
  · next ht => exact (ite_eq_left ⟨ht.1, h.mp ht.2⟩).symm
  · next ht => exact (ite_eq_right (fun e => ht ⟨e.1, h.mpr e.2⟩)).symm

lemma shift_spike_miss (s : S) (a : MI n) (i : Fin n)
    (h : ¬∃ b, a = b + unitMI i) :
    shift i (spike s a) = (0 : Jet n S K) := by
  funext t b
  have e : b + unitMI i ≠ a := fun e => h ⟨b, e.symm⟩
  simp [shift, spike, e]

lemma Prolonged.shift_of_zero (hA : Prolonged C A) (z : Jet n S K)
    (t : T) (a : MI n) (i : Fin n) (hz : ∀ x, A x z t a = 0) (x : U) :
    A x z t (a + unitMI i) = A x (shift i z) t a := by
  have reg : Regular C (fun _ => z) := fun _ _ => C.const_good _
  have e := congrFun (congrFun (congrFun (hA.commute i _ reg) x) t) a
  have ez : spencer C i (fun _ => z) x = -shift i z := by
    funext s b
    simp [spencer, shift, C.d_const]
  rw [ez, map_neg] at e
  change C.d i (fun y => A y z t a) x - A x z t (a + unitMI i) =
    -(A x (shift i z) t a) at e
  rw [show (fun y => A y z t a) = fun _ => 0 from funext hz, C.d_const,
    Pi.zero_apply, zero_sub, neg_inj] at e
  exact e

theorem leading_column (hA : Prolonged C A) (s : S) (t : T)
    (h : ∃ x, A x (spike s 0) t 0 ≠ 0) :
    ∃ b : MI n, (∃ x, A x (spike s b) t 0 ≠ 0) ∧
      ∀ c, toLex b < toLex c → ∀ x, A x (spike s c) t 0 = 0 := by
  classical
  obtain ⟨m, hm⟩ := hA.finite
  let F : Finset (MI n) := (Finset.univ.image (@coord n (m+1))).filter
    (fun c => ∃ x, A x (spike s c) t 0 ≠ 0)
  have mem (c : MI n) (hc : ∃ x, A x (spike s c) t 0 ≠ 0) : c ∈ F := by
    refine Finset.mem_filter.mpr ⟨?_, hc⟩
    obtain ⟨x, hx⟩ := hc
    have bd : ∀ i, c i ≤ m := by
      intro i
      by_contra hi
      apply hx
      refine hm x _ t 0 fun r d hd => ?_
      have e : d ≠ c := by
        intro e
        subst d
        exact hi (by simpa using hd i)
      simp [spike, e]
    exact Finset.mem_image.mpr ⟨fun i => ⟨c i, Nat.lt_succ_of_le (bd i)⟩,
      Finset.mem_univ _, rfl⟩
  obtain ⟨b, hb, hbmax⟩ := F.exists_max_image toLex ⟨0, mem 0 h⟩
  refine ⟨b, (Finset.mem_filter.mp hb).2, ?_⟩
  intro c hc x
  by_contra hne
  exact (not_le_of_gt hc) (hbmax c (mem c ⟨x, hne⟩))

lemma lex_shift {a b : MI n} (c : MI n) :
    toLex (a+c) < toLex (b+c) ↔ toLex a < toLex b := by
  change toLex a + toLex c < toLex b + toLex c ↔ _
  exact add_lt_add_iff_right _

theorem triangular (hA : Prolonged C A) (s : S) (t : T) (b : MI n)
    (top : ∀ c, toLex b < toLex c → ∀ x, A x (spike s c) t 0 = 0)
    (a : MI n) :
    (∀ x, A x (spike s (b+a)) t a = A x (spike s b) t 0) ∧
    (∀ c, toLex (b+a) < toLex c → ∀ x, A x (spike s c) t a = 0) := by
  induction a using mi_induction with
  | base => simpa only [add_zero] using
      And.intro (show ∀ x, A x (spike s b) t 0 = A x (spike s b) t 0 from fun _ => rfl) top
  | step a i ih =>
    rw [← add_assoc]
    have grow : toLex (b+a) < toLex (b+a+unitMI i) := by
      simpa only [zero_add, add_comm (unitMI i)] using
        (lex_shift (b+a)).mpr (unitMI_pos i)
    constructor
    · intro x
      rw [hA.shift_of_zero _ t a i (ih.2 _ grow) x, shift_spike]
      exact ih.1 x
    · intro c hc x
      rw [hA.shift_of_zero _ t a i (ih.2 _ (grow.trans hc)) x]
      by_cases h : ∃ d, c = d + unitMI i
      · obtain ⟨d, rfl⟩ := h
        rw [shift_spike]
        exact ih.2 d ((lex_shift _).mp hc) x
      · rw [shift_spike_miss s c i h, map_zero]
        rfl

end Gromov.Jets
end
