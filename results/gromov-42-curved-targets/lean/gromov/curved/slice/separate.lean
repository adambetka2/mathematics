module

public import gromov.curved.slice.impulse

@[expose] public section

/-! High-order impulses distinguish any finite set of jets away from the origin. Coordinatewise Euler identities eliminate one coefficient at a time. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Slice
open MvPowerSeries

open Gromov.Jets
variable {n : ℕ} {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    {π : Plane n K →+* L}

omit [CharZero L] in
lemma rising (π : Plane n K →+* L) (a b : MI n) (i : Fin n) :
    ((a i : L) + 1 - (b i : L)) * π (pulse K (a+unitMI i) b) =
      π (X (some i)) * π (pulse K a b) := by
  simpa only [smul_eq_mul,Algebra.smul_def,map_mul,map_sub,map_add,map_natCast,map_one] using
    congrArg π (pulse_up (K := K) a b i)

omit [CharZero L] in
lemma live (h : ∃ i, π (X (some i)) ≠ 0) (b : MI n) (m : ℕ) :
    ∃ a : MI n, m ≤ deg a ∧ π (pulse K a b) ≠ 0 := by
  obtain ⟨i,hi⟩ := h
  induction m with
  | zero => exact ⟨b,Nat.zero_le _,by rw [pulse_self,map_one]; exact one_ne_zero⟩
  | succ m ih =>
    obtain ⟨a,ha,hh⟩ := ih
    refine ⟨a+unitMI i,by rw [deg_step]; omega,?_⟩
    exact right_ne_zero_of_mul (by rw [rising]; exact mul_ne_zero hi hh :
      ((a i : L)+1-(b i : L)) * π (pulse K (a+unitMI i) b) ≠ 0)

def Silent (π : Plane n K →+* L) (s : Finset (MI n)) (c : MI n → L) :=
  ∃ m, ∀ a, m ≤ deg a → ∑ b ∈ s, c b * π (pulse K a b) = 0

omit [CharZero L] in
lemma euler {s : Finset (MI n)} {c : MI n → L} (h : Silent π s c) (i : Fin n) (w : L) :
    Silent π s (fun b => c b * (↑(b i) - w)) := by
  obtain ⟨m,hm⟩ := h
  refine ⟨m+1,fun a ha => ?_⟩
  have he (b : MI n) :
      (((a i : L) - (b i : L)) * π (pulse K a b)) =
        if a i = 0 then 0 else π (X (some i)) * π (pulse K (a - unitMI i) b) := by
    by_cases hz : a i = 0
    · have h₀ := congrArg π (pulse_low (K := K) b i hz)
      simpa only [hz,Nat.cast_zero,zero_sub,neg_mul,neg_eq_zero,ite_true,smul_eq_mul,Algebra.smul_def,
        map_mul,map_natCast,map_zero] using h₀
    have hu : unitMI i ≤ a := by
      intro j
      by_cases hj : j = i
      · subst j; simp [unitMI]; omega
      simp [unitMI,hj]
    have h₁ := rising π (a-unitMI i) b i
    rw [show a - unitMI i + unitMI i = a from funext fun j => Nat.sub_add_cancel (hu j),← Nat.cast_one (R := L),← Nat.cast_add,
      show (a - unitMI i) i + 1 = a i from by simp [unitMI]; omega] at h₁
    rw [ite_eq_right hz]; exact h₁
  have hz : ∑ b ∈ s, c b * (((a i : L) - (b i : L)) * π (pulse K a b)) = 0 := by
    simp only [he]
    split
    · simp
    · rename_i hne
      have hh : m ≤ deg (a - unitMI i) := by
        have hle : a ≤ (a - unitMI i) + unitMI i := fun j => by change a j ≤ a j - unitMI i j + unitMI i j; omega
        have := deg_mono hle
        rw [deg_step] at this
        omega
      rw [show (∑ b ∈ s, c b * (π (X (some i)) * π (pulse K (a - unitMI i) b))) =
          π (X (some i)) * ∑ b ∈ s, c b * π (pulse K (a - unitMI i) b)
        from by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _,
        hm _ hh,mul_zero]
  calc
    _ = ((a i : L) - w) * ∑ b ∈ s, c b * π (pulse K a b) -
        ∑ b ∈ s, c b * (((a i : L) - (b i : L)) * π (pulse K a b)) := by
      rw [Finset.mul_sum,←Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [hz,hm _ (by omega),mul_zero,sub_zero]

lemma separate (hx : ∃ i, π (X (some i)) ≠ 0) {s : Finset (MI n)} {c : MI n → L}
    (h : Silent π s c) : ∀ b ∈ s, c b = 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | @insert b s hb ih =>
    have hv (r : MI n) (hr : r ∈ s) : c r = 0 := by
      have hn : r ≠ b := by rintro rfl; exact hb hr
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
      have h' := euler h i (b i)
      have hh : Silent π s (fun a => c a * (↑(a i) - (b i : L))) := by
        simpa [Silent,Finset.sum_insert hb] using h'
      exact (mul_eq_zero.mp (ih hh r hr)).resolve_right
        (sub_ne_zero.mpr (by exact_mod_cast hi))
    obtain ⟨m,hm⟩ := h
    obtain ⟨a,ha,hn⟩ := live hx b m
    have he := hm _ ha
    rw [Finset.sum_insert hb,Finset.sum_eq_zero (fun r hr => by rw [hv r hr,zero_mul]),add_zero] at he
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl|hr
    · exact (mul_eq_zero.mp he).resolve_right hn
    · exact hv r hr

abbrev High (n m : ℕ) := {a : MI n // m ≤ deg a}

theorem interpolate (hx : ∃ i, π (X (some i)) ≠ 0) (m : ℕ) (s : Finset (MI n))
    (y : MI n → L) :
    ∃ (A : Finset (High n m)) (c : A → L), ∀ b ∈ s,
      ∑ a : A, c a * π (pulse K a.val.val b) = y b := by
  classical
  let v (a : High n m) (b : s) := π (pulse K a.val b.val)
  let Y (b : s) := y b.val
  have hh : Y ∈ Submodule.span L (Set.range v) := by
    by_contra hn
    obtain ⟨f,hf,hs⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
    let e (b : MI n) (i : s) : L := if i.val = b then 1 else 0
    have he (z : s → L) : ∑ b : s, f (e b.val) * z b = f z := by
      have h : ∑ b : s, z b • e b.val = z := by
        ext t
        simp [e,Finset.sum_apply,mul_ite]
      conv_rhs => rw [← h,map_sum]
      simp only [map_smul,smul_eq_mul,mul_comm]
    have hk : Silent π s (fun b => f (e b)) := by
      refine ⟨m,fun a ha => ?_⟩
      let z : High n m := ⟨a,ha⟩
      have hm : f (v z) ∈ (Submodule.span L (Set.range v)).map f :=
        ⟨_,Submodule.subset_span (Set.mem_range_self _),rfl⟩
      rw [hs,Submodule.mem_bot] at hm
      rw [Finset.sum_subtype s (fun _ => Iff.rfl)]
      exact (he (v z)).trans hm
    exact hf ((he Y).symm.trans (Finset.sum_eq_zero fun b _ => by
      rw [separate hx hk _ b.property,zero_mul]))
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hh
  refine ⟨c.support,fun a => c a.val,fun b hb => ?_⟩
  have hi := congrFun hc (⟨b,hb⟩ : s)
  simp only [Finsupp.sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hi
  rw [← Finset.sum_attach] at hi
  exact hi

end Gromov.Curved.Conormal.Slice
end
