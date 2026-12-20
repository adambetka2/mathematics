module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Interpolation of the three spectral traces

The last step of (5) in ym/notes/wightman/stress-innovation.md. Weighted
AM–GM on normalized spectral contributions applies even at zero eigenvalues
and at both endpoints of the interpolation interval.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real
namespace YMMassGap.StressTrace

/-- The spectrum may have any index type. The three spectral expansions
and the positivity of their sums are inputs. -/
theorem log_bound {ι : Type*} {lam : ι → ℝ} {T s : ℕ} {Zshort Z ZT : ℝ}
    (hl : ∀ i, 0 ≤ lam i) (hT : 0 < T) (hs : 2*s ≤ T)
    (hshort : 0 < Zshort) (hz : 0 < Z) (ht : 0 < ZT)
    (sumshort : HasSum (fun i => lam i ^ (2*T-2*s)) Zshort)
    (sumz : HasSum (fun i => lam i ^ (2*T)) Z)
    (sumt : HasSum (fun i => lam i ^ T) ZT) :
    log (Zshort/Z) ≤ 2*((s:ℝ)/T)*log (ZT/Z) := by
  let a := 2*((s:ℝ)/T)
  have ht' : 0 < (T:ℝ) := by exact_mod_cast hT
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ 1-a := by
    unfold a
    rw [sub_nonneg, ← mul_div_assoc, div_le_iff₀ ht', one_mul]
    exact_mod_cast hs
  have powers (i : ι) :
      lam i ^ (2*T-2*s) = (lam i ^ T)^a * (lam i ^ (2*T))^(1-a) := by
    rw [← rpow_natCast, ← rpow_natCast (lam i) T, ← rpow_natCast (lam i) (2*T),
      ← rpow_mul (hl i), ← rpow_mul (hl i),
      ← rpow_add_of_nonneg (hl i) (by positivity) (by positivity)]
    congr 1
    rw [Nat.cast_sub (by omega : 2*s ≤ 2*T)]
    push_cast
    unfold a
    field_simp
    ring
  have major (i : ι) :
      lam i ^ (2*T-2*s) / (ZT^a * Z^(1-a)) ≤
        a * (lam i ^ T / ZT) + (1-a) * (lam i ^ (2*T) / Z) := by
    have hi := hl i
    rw [powers, ← div_mul_div_comm, ← div_rpow (by positivity) ht.le,
      ← div_rpow (by positivity) hz.le]
    exact geom_mean_le_arith_mean2_weighted ha hb (by positivity) (by positivity) (by ring)
  have h := hasSum_le major (sumshort.div_const (ZT^a * Z^(1-a)))
    (((sumt.div_const ZT).mul_left a).add ((sumz.div_const Z).mul_left (1-a)))
  rw [div_self ht.ne', div_self hz.ne', mul_one, mul_one, add_sub_cancel] at h
  have l := log_le_log hshort ((div_le_iff₀ (by positivity)).mp h |>.trans_eq (one_mul _))
  rw [log_mul (by positivity) (by positivity), log_rpow ht, log_rpow hz] at l
  rw [log_div hshort.ne' hz.ne', log_div ht.ne' hz.ne']
  unfold a at l
  linarith

end YMMassGap.StressTrace
