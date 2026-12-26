module

public import Gromov.CurvedNonlinear.Remaining.WeightFiltration
public import Mathlib.Data.Int.Interval

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Frontier.Weights

open Module

variable {V : Type} [AddCommGroup V] [Module ℚ V] {D : End ℚ V} {k l : ℤ} {x : V}

def Before (s : Bool) (k l : ℤ) := if s then k < l else l < k

def Present (D : End ℚ V) (k : ℤ) : Prop := ∃ x, x ≠ 0 ∧ Pure D ⊥ k x

structure Edge (D : End ℚ V) (s : Bool) (k : ℤ) (x : V) : Prop where
  ne : x ≠ 0
  eigen : D x = k • x
  last : ∀ i, Before s k i → ¬Present D i

variable {s : Bool}

lemma Present.eigen (h : Present D k) : ∃ v, v ≠ 0 ∧ D v = k • v := by
  classical
  obtain ⟨v, hv, hh⟩ := h
  have hh' : ∃ m : ℕ, (shift D k ^ m) v = 0 := by
    obtain ⟨m, hm⟩ := hh
    exact ⟨m, hm⟩
  have hm := Nat.find_spec hh'
  have hn := fun {j : ℕ} (hj : j < Nat.find hh') => Nat.find_min hh' hj
  generalize he : Nat.find hh' = m at hm hn
  cases m with
  | zero => rw [pow_zero, one_apply_eq_self] at hm; exact (hv hm).elim
  | succ m =>
    refine ⟨(shift D k ^ m) v, hn (Nat.lt_succ_self _), ?_⟩
    rwa [pow_succ', mul_apply_eq_comp, shift_apply, sub_eq_zero] at hm

lemma Edge.pure (h : Edge D s k x) : Pure D ⊥ k x :=
  .up (by rw [shift_apply, h.eigen, sub_self]; exact pure_of_mem (Submodule.zero_mem _))

lemma Edge.outside (h : Edge D s k x) {v : V} (hi : Before s k l) (hv : Pure D ⊥ l v) :
    v = 0 := by
  by_contra he
  exact h.last l hi ⟨v, he, hv⟩

lemma exists_edges [Nontrivial V] {b : ℕ} (hs : ∀ x, Sum D ⊥ ⊤ (Band b) x) :
    ∃ (i j : ℤ) (u v : V), Edge D false i u ∧ Edge D true j v ∧ i ≤ j := by
  classical
  let F := (Finset.Icc (-(b : ℤ)) b).filter (Present D)
  have he (k : ℤ) : k ∈ F ↔ Present D k := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    by_contra hn
    obtain ⟨v, hv, hp⟩ := h
    exact hv (hp.disjoint (hs v) (stable_bot _) (by
      intro i hi h
      subst i
      exact hn hi))
  have hf : F.Nonempty := by
    by_contra h
    have hz (v : V) : v = 0 := by
      have hh := hs v
      induction hh with
      | zero => rfl
      | @one x k _ _ hp =>
        by_contra hx
        exact h ⟨k, (he k).mpr ⟨x, hx, hp⟩⟩
      | add _ _ h1 h2 => rw [h1, h2, add_zero]
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact hv (hz v)
  obtain ⟨u, hu, eu⟩ := ((he _).mp (F.min'_mem hf)).eigen
  obtain ⟨v, hv, ev⟩ := ((he _).mp (F.max'_mem hf)).eigen
  exact ⟨_, _, u, v, ⟨hu, eu, fun i h hi => (not_lt.mpr (F.min'_le i ((he i).mpr hi))) h⟩,
    ⟨hv, ev, fun j h hj => (not_lt.mpr (F.le_max' j ((he j).mpr hj))) h⟩,
    F.min'_le _ (F.max'_mem hf)⟩

abbrev Lower (D : End ℚ V) (s : Bool) (k : ℤ) (v : V) :=
  Sum D ⊥ ⊤ (fun i => Before s i k) v

lemma lower_zero (D : End ℚ V) (s : Bool) (k : ℤ) : Lower D s k 0 := .zero

lemma Pure.not_lower (h : Pure D ⊥ k x) (g : Lower D s k x) : x = 0 :=
  h.disjoint g (stable_bot D) (by intro i hi h; subst i; cases s <;> simp [Before] at hi)

variable {A : Type} [CommRing A] [Algebra ℚ A] [Module A V] {d : End ℚ A}
    {I : Ideal A} {a : A}

structure Action (d : End ℚ A) (D : End ℚ V) (I : Ideal A) : Prop where
  product : Connection d D
  kill : ∀ r ∈ I, ∀ v : V, r • v = 0
  bounded : ∃ b, ∀ v, Sum D ⊥ ⊤ (Band b) v

lemma Edge.positive (h : Edge D s k x) (act : Action d D I)
    (ht : Before s 0 l) (ha : Pure d (sub I) l a) : a • x = 0 := by
  apply h.outside (l := l+k) _ (ha.act h.pure act.product act.kill)
  cases s <;> simp only [Before, Bool.false_eq_true, ite_true, ite_false] at * <;> omega

lemma Edge.negative (h : Edge D s k x) (act : Action d D I)
    (ht : Before s l 0) (ha : Pure d (sub I) l a) (v : V) : Lower D s k (a • v) := by
  obtain ⟨b, hb⟩ := act.bounded
  have hv := hb v
  induction hv with
  | zero => rw [smul_zero]; exact .zero
  | @one y i _ _ hp =>
    by_cases hi : Before s k i
    · rw [h.outside hi hp, smul_zero]; exact .zero
    refine .one Submodule.mem_top ?_ (ha.act hp act.product act.kill)
    cases s <;> simp only [Before, Bool.false_eq_true, ite_true, ite_false] at * <;> omega
  | add _ _ h1 h2 => rw [smul_add]; exact h1.add h2

variable {K : Type} [Field K] [CharZero K] {p : A →+* K}

lemma residue_zero (hp : ∀ a, p (d a) = 0) (hi : I ≤ RingHom.ker p)
    (ha : Pure d (sub I) l a) (hl : l ≠ 0) : p a = 0 := by
  obtain ⟨n, hn⟩ := ha
  have hz : p ((shift d l ^ n) a) = 0 := hi hn
  clear hn
  induction n generalizing a with
  | zero => rwa [pow_zero, one_apply_eq_self] at hz
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp] at hz
    have he := ih hz
    rw [shift_apply, map_sub, hp, map_zsmul, zsmul_eq_mul, zero_sub, neg_eq_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (Int.cast_ne_zero.mpr hl)

lemma Edge.scalar (h : Edge D s k x) (act : Action d D I)
    (hs : Stable d (sub I)) (hp : ∀ a, p (d a) = 0) (hi : I ≤ RingHom.ker p)
    (hu : ∀ a, p a ≠ 0 → IsUnit a) {P : ℤ → Prop} (ha : Sum d (sub I) ⊤ P a)
    (hlo : Lower D s k (a • x)) : p a = 0 := by
  obtain ⟨u, v, rfl, _, h0, hv⟩ := ha.split hs 0
  clear ha
  have h1 : p v = 0 ∧ Lower D s k (v • x) := by
    clear hlo
    induction hv with
    | zero => rw [zero_smul, map_zero]; exact ⟨rfl, .zero⟩
    | @one w j _ hj hw =>
      refine ⟨residue_zero hp hi hw hj.2, ?_⟩
      by_cases hj' : Before s 0 j
      · rw [h.positive act hj' hw]; exact .zero
      refine h.negative act ?_ hw x
      have := hj.2
      cases s <;> simp only [Before, Bool.false_eq_true, ite_true, ite_false] at * <;> omega
    | add _ _ h1 h2 => rw [map_add, add_smul, h1.1, h2.1, zero_add]; exact ⟨rfl, h1.2.add h2.2⟩
  have h2 := hlo.sub h1.2
  rw [add_smul, add_sub_cancel_right] at h2
  have he := h0.act h.pure act.product act.kill
  rw [zero_add] at he
  have hz := he.not_lower h2
  rw [map_add, h1.1, add_zero]
  by_contra hn
  exact h.ne ((hu u hn).smul_eq_zero.mp hz)

end Gromov.CurvedNonlinear.Frontier.Weights
end
