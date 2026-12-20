module

public import gromov.curved.slice.height
public import gromov.curved.slice.reduce
public import gromov.curved.graded_core

@[expose] public section

/-! At a prime of finite height, a bounded list of equations controls any finite combination of derivations. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Slice
open MvPowerSeries

variable {R K : Type} [CommRing R] [Algebra ℚ R] [Field K]
    {Y : Ideal R} {p : R →+* K}

lemma stable_span (d : Derivation ℚ R R) {S : Set R} (hd : ∀ s ∈ S, d s = 0)
    (x : R) (hx : x ∈ Ideal.span S) : d x ∈ Ideal.span S := by
  induction hx using Submodule.span_induction with
  | mem z hz => rw [hd _ hz]; exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
  | smul a x hx h =>
    rw [smul_eq_mul,Derivation.leibniz]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h) (Ideal.mul_mem_right _ _ hx)

def Floor (Y : Ideal R) (S : Set R) (a : ℕ) :=
  ∀ Z : Ideal R, Z.IsPrime → Ideal.span S ≤ Z → Z ≤ Y → (a : ℕ∞) ≤ Z.height

lemma higher {S : Set R} {a : ℕ} (h : Floor Y S a)
    (d : Derivation ℚ R R) (hd : ∀ s ∈ S, d s = 0)
    (f : R) (hf : d f ∉ Y) : Floor Y (insert f S) (a+1) := by
  intro Z hZ hs hl
  obtain ⟨J,hj,hle⟩ := Ideal.exists_minimalPrimes_le
    ((Ideal.span_mono (Set.subset_insert f S)).trans hs)
  have hJ := hj.1.1
  have hh : J < Z := by
    refine lt_of_le_not_ge hle (fun hz => hf (hl (hle ?_)))
    exact minimal_stable hj d (stable_span d hd) f (hz (hs (Ideal.subset_span (by simp))))
  rw [Nat.cast_add,Nat.cast_one]
  exact (add_le_add_left (h J hJ hj.1.2 (hle.trans hl)) 1).trans
    (Ideal.height_add_one_le_of_lt_of_isPrime hh)

def Restricts (p : R →+* K) (S : Set R) (m : ℕ) :=
  ∃ f : Fin m → R, ∀ {ι : Type} [Fintype ι] (d : ι → Derivation ℚ R R) (c : ι → K),
    (∀ i s, s ∈ S → d i s = 0) →
    (∀ j, ∑ i, c i * p (d i (f j)) = 0) →
    ∀ g, p g = 0 → ∑ i, c i * p (d i g) = 0

theorem restricts (p : R →+* K) (m a : ℕ) (S : Set R)
    (hs : S ⊆ RingHom.ker p) (h : Floor (RingHom.ker p) S a)
    (hh : (RingHom.ker p).height ≤ ((a+m : ℕ) : ℕ∞)) : Restricts p S m := by
  classical
  by_cases he : ∃ d : Derivation ℚ R R, (∀ s ∈ S, d s = 0) ∧ ∃ f, p f = 0 ∧ p (d f) ≠ 0
  case neg =>
    push Not at he
    refine ⟨0,fun d c hd _ g hg => ?_⟩
    exact Finset.sum_eq_zero fun i _ => by rw [he _ (hd i) _ hg,mul_zero]
  obtain ⟨d₀,hd₀,f,hf,hn⟩ := he
  have hs' : insert f S ⊆ RingHom.ker p := Set.insert_subset hf hs
  have h' := higher h d₀ hd₀ f hn
  cases m with
  | zero =>
    have hv := (h' _ (RingHom.ker_isPrime _) (Ideal.span_le.mpr hs') le_rfl).trans hh
    have : a+1 ≤ a+0 := by exact_mod_cast hv
    omega
  | succ m =>
    obtain ⟨g,hg⟩ := restricts p m (a+1) (insert f S) hs' h' (by rwa [show a+1+m = a+(m+1) by omega])
    refine ⟨Fin.snoc g f,?_⟩
    intro ι _ d c hd hz x hx
    let d' (i : ι) := d₀ f • d i - d i f • d₀
    have hd' (i : ι) (s : R) (h : s ∈ insert f S) : d' i s = 0 := by
      rcases h with rfl|hs
      · simp [d',mul_comm]
      · simp [d',hd i _ hs,hd₀ _ hs]
    have hz' : ∑ i, c i * p (d i f) = 0 := by simpa using hz (Fin.last m)
    have calc' (y : R) : ∑ i, c i * p (d' i y) = p (d₀ f) * ∑ i, c i * p (d i y) := by
      calc
        _ = p (d₀ f) * ∑ i, c i * p (d i y) - p (d₀ y) * ∑ i, c i * p (d i f) := by
          rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          simp only [d',sub_apply,smul_apply,smul_eq_mul,map_sub,map_mul]
          ring
        _ = _ := by rw [hz',mul_zero,sub_zero]
    have h₀ (j : Fin m) : ∑ i, c i * p (d' i (g j)) = 0 := by
      rw [calc',show ∑ i, c i * p (d i (g j)) = 0 from by simpa using hz j.castSucc,mul_zero]
    have H := hg d' c hd' h₀ x hx
    rw [calc'] at H
    exact (mul_eq_zero.mp H).resolve_left hn
termination_by m

theorem control {σ L : Type} [Fintype σ] [DecidableEq σ] [Field L] [CharZero L]
    (p : Series σ L →+* K) {n : ℕ} (hσ : Fintype.card σ = n+1)
    (h : ∃ i, p (X i) ≠ 0) : Restricts p ∅ n := by
  have hh := height (RingHom.ker_isPrime p) h
  rw [hσ,Nat.cast_add,Nat.cast_one] at hh
  apply restricts p n 0 ∅ (Set.empty_subset _)
  · intro Z _ _ _
    simp
  rw [zero_add]
  exact (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp hh

end Gromov.Curved.Conormal.Slice
end
