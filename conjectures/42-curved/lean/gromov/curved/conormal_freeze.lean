module

public import gromov.curved.conormal_core
public import gromov.active

@[expose] public section

/-! A persistent multiplier vanishes identically in all positive map derivatives after freezing the target jets. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

namespace Ambient
open Gromov.Jets
variable {n q : ℕ}

abbrev Fiber (n q : ℕ) (K : Type) [Field K] := MvPolynomial (Universal.Index n q) K
variable {K : Type} [Field K] (p : Pol n q →+* K)

def letters : Address n q → Fiber n q K
  | .inl (r,a) => if a = 0 then C (p (coord r a)) else X (r,a)
  | .inr (g,a) => C (p (gamma n g a))

def freeze : Pol n q →+* Fiber n q K :=
  eval₂Hom (C.comp (p.comp C)) (letters p)

lemma back (f : Pol n q) :
    eval (fun t => p (coord t.1 t.2)) (freeze p f) = p f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [freeze]
  | add a b ha hb => simp only [map_add,ha,hb]
  | mul_X a t ha =>
    simp only [map_mul,ha]
    rcases t with ⟨r,b⟩|⟨g,b⟩
    · by_cases hb : b = 0 <;> simp [freeze,letters,hb,coord]
    · simp [freeze,letters,gamma]

lemma derivative (f : Pol n q) (t : Universal.Index n q) :
    pderiv t (freeze p f) = if t.2 = 0 then 0 else freeze p (diff t f) := by
  classical
  by_cases ht : t.2 = 0
  · rw [ite_eq_left ht]
    induction f using MvPolynomial.induction_on with
    | C a => simp [freeze]
    | add a b ha hb => simp only [map_add,ha,hb,add_zero]
    | mul_X a s ha =>
      rw [map_mul,pderiv_mul,ha,zero_mul,zero_add]
      rcases s with ⟨r,b⟩|⟨g,b⟩
      · have hh (h : b ≠ 0) : (r,b) ≠ t := fun he => h (by rw [← ht,← he])
        by_cases h : b = 0
        · simp [freeze,letters,h]
        simp [freeze,letters,h,pderiv_X,Pi.single_eq_of_ne (hh h)]
      simp [freeze,letters]
  rw [ite_eq_right ht]
  unfold diff
  induction f using MvPolynomial.induction_on with
  | C a => simp [freeze]
  | add a b ha hb => simp only [map_add,ha,hb]
  | mul_X a s ha =>
    rw [map_mul,pderiv_mul,ha,pderiv_mul,map_add,map_mul,map_mul]
    suffices pderiv t (freeze p (X s)) = freeze p (pderiv (.inl t) (X s)) by rw [this]
    rcases s with ⟨r,b⟩|⟨g,b⟩
    · by_cases h : b = 0
      · have hh : (r,b) ≠ t := fun he => ht (by rw [← he]; exact h)
        subst b
        simp [freeze,letters,pderiv_X,hh]
      simp [freeze,letters,h,pderiv_X,Pi.single_apply,apply_ite]
    simp [freeze,letters,pderiv_X]

variable [CharZero K]

lemma lower_degree {f : Fiber n q K} {t : Universal.Index n q} (ht : t ∈ f.vars) :
    pderiv t f ≠ 0 ∧ (pderiv t f).totalDegree < f.totalDegree := by
  obtain ⟨m,hm,hm'⟩ := (mem_vars_iff_mem_support t).mp ht
  have hs : Finsupp.single t 1 ≤ m :=
    Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hm'))
  have hn : (pderiv t f).support.Nonempty := by
    refine ⟨m - Finsupp.single t 1, mem_support_iff.mpr ?_⟩
    rw [coeff_pderiv,tsub_add_cancel_of_le hs]
    exact mul_ne_zero (mem_support_iff.mp hm) (by
      rw [← Nat.cast_one (R := K), ← Nat.cast_add]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  refine ⟨support_nonempty.mp hn,?_⟩
  obtain ⟨b,hb,he⟩ := (pderiv t f).support.exists_mem_eq_sup hn (fun m => m.sum fun _ e => e)
  have he' : b + Finsupp.single t 1 ∈ f.support := by
    rw [mem_support_iff,coeff_pderiv] at hb
    exact mem_support_iff.mpr (left_ne_zero_of_mul hb)
  have hd := le_totalDegree he'
  rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index (by simp)] at hd
  rw [totalDegree,he]
  exact hd

lemma Persists.freeze_eq {i : Fin n} {f : Pol n q}
    (h : Persists i (RingHom.ker p) f) (hb : Bounded (RingHom.ker p)) : freeze p f = 0 := by
  classical
  suffices hh : ∀ k g, Persists i (RingHom.ker p) g →
      (freeze p g).totalDegree < k → freeze p g = 0 from hh _ _ h (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro g hg hk; omega
  | succ k ih =>
    intro g hg hk
    by_cases hz : (freeze p g).vars.Nonempty
    · obtain ⟨t,ht⟩ := hz
      obtain ⟨hn,hd⟩ := lower_degree ht
      rw [derivative] at hn hd
      split at hn
      · exact (hn rfl).elim
      rename_i ne
      rw [ite_eq_right ne] at hd
      have hh := hg.vertical hb t.1 t.2
      rw [hit,side_pos t.1 ne,Derivation.restrictScalars_apply] at hh
      exact (hn (ih (diff t g) hh (by omega))).elim
    have hc := vars_eq_empty_iff_eq_C.mp (Finset.not_nonempty_iff_eq_empty.mp hz)
    have he := back p g
    rw [hc,eval_C,show p g = 0 from hg 0] at he
    rw [hc,he,map_zero]

end Ambient

end Gromov.Curved.Conormal
end
