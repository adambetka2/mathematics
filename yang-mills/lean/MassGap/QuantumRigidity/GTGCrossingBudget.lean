module

public import MassGap.QuantumRigidity.GTGConvexityBridge

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Real Filter Topology
open YMMassGap.Bending YMMassGap.Response YMMassGap.Vacuum
open YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.GTGConvexityBridge
open YMMassGap.QuantumRigidity.VacuumConvexityCeiling
namespace YMMassGap.QuantumRigidity.GTGCrossing

section

def radius (c β : ℝ) (k : ℕ) := (2:ℝ)^k * exp (-c*β)

def stepSize (c α : ℝ) := α*log 2/c

def excess (c α B β : ℝ) (C : ℕ → ℝ) (j : ℕ) :=
  α*β+B-j*stepSize c α - 1/√(C j)

theorem radius_pos (c β : ℝ) (k : ℕ) : 0 < radius c β k := by
  unfold radius
  positivity

theorem step_pos {c α : ℝ} (hc : 0 < c) (ha : 0 < α) : 0 < stepSize c α :=
  div_pos (mul_pos ha (log_pos (by norm_num))) hc

theorem inverse_eq {c α : ℝ} (hc : 0 < c) (B β : ℝ) (C : ℕ → ℝ) (k : ℕ) :
    1/√(C k) + excess c α B β C k + α/c * log (radius c β k) = B := by
  unfold excess stepSize radius
  rw [log_mul (by positivity) (exp_pos _).ne',log_pow,log_exp]
  field_simp
  ring

theorem next_excess {c α B β : ℝ} {C : ℕ → ℝ} (j : ℕ) :
    excess c α B β C (j+1) - excess c α B β C j =
      1/√(C j) - 1/√(C (j+1)) - stepSize c α := by
  unfold excess
  push_cast
  ring

theorem first_crossing {c α B β z : ℝ} {C : ℕ → ℝ}
    (hc : 0 < c) (ha : 0 < α) (hz : 0 < z)
    (hp : ∀ k, 0 < C k) (h0 : 1/√(C 0) ≤ α*β + B)
    (hd : ∀ k, C k < z → 1/√(C (k+1)) ≤ 1/√(C k) - stepSize c α) :
    ∃ k, z ≤ C k ∧ (∀ j < k, C j < z) ∧
      (∀ i j, i ≤ j → j ≤ k → 0 ≤ excess c α B β C i ∧
        excess c α B β C i ≤ excess c α B β C j) := by
  classical
  have hex : ∃ k, z ≤ C k := by
    obtain ⟨k,hk,_⟩ := inverse_sqrt_descent hp hz (step_pos hc ha) hd
    exact ⟨k,hk⟩
  let k := Nat.find hex
  have hpre : ∀ j < k, C j < z := fun j hj => lt_of_not_ge (Nat.find_min hex hj)
  have he (i j : ℕ) (hij : i ≤ j) (hjk : j ≤ k) :
      excess c α B β C i ≤ excess c α B β C j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      have hj : j < k := hjk
      refine le_trans (ih hj.le) ?_
      apply sub_nonneg.mp
      rw [next_excess]
      linarith only [hd j (hpre j hj)]
  have he0 : 0 ≤ excess c α B β C 0 := by
    simpa [excess] using (sub_nonneg.mpr h0)
  exact ⟨k,Nat.find_spec hex,hpre,fun i j hij hjk =>
    ⟨he0.trans (he 0 i (Nat.zero_le i) (hij.trans hjk)),he i j hij hjk⟩⟩

theorem radius_strict {c α B β : ℝ} {C : ℕ → ℝ}
    (hc : 0 < c) (ha : 0 < α) {j : ℕ} (hp : 0 < C j)
    (h : 0 ≤ excess c α B β C j) :
    radius c β j < exp (c*B/α) := by
  apply (log_lt_iff_lt_exp (radius_pos ..)).mp
  have hi := inverse_eq (α:=α) hc B β C j
  have hl : α/c * log (radius c β j) < B := by
    linarith only [hi,h,show 0 < 1 / √(C j) by positivity]
  rw [div_mul_eq_mul_div,div_lt_iff₀ hc] at hl
  rw [lt_div_iff₀ ha]
  linarith

end

section


theorem bound_excess {c α μ r B β : ℝ} {C : ℕ → ℝ} {k : ℕ}
    (hc : 0 < c) (ha : 0 < α) (hμ : 0 < μ) (hr : 0 < r)
    (hp : 0 < C k) (h : μ/r < radius c β k) :
    excess c α B β C k < B+α/c*log (r/μ) := by
  have he := inverse_eq (α:=α) hc B β C k
  have hl := log_lt_log (div_pos hμ hr) h
  rw [log_div hμ.ne' hr.ne'] at hl
  rw [log_div hr.ne' hμ.ne']
  linarith only [he,mul_lt_mul_of_pos_left hl (div_pos ha hc),show 0 < 1 / √(C k) by positivity]

end

section


end

section

theorem inverse_loss {δ x y : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (hx : 0 < x) (h : (1+δ)*x ≤ y) :
    δ/4 * (1/√x) ≤ 1/√x - 1/√y := by
  have hp : 0 < y := lt_of_lt_of_le (by positivity) h
  have he : 1 ≤ (1-δ/4)^2 * (1+δ) := by
    nlinarith only [mul_nonneg hd.le (sub_nonneg.mpr hd'),hd,pow_pos hd 3]
  have hw : x ≤ (1-δ/4)^2 * y := by
    calc x = 1*x := (one_mul _).symm
         _ ≤ (1-δ/4)^2 * (1+δ) * x := mul_le_mul_of_nonneg_right he hx.le
         _ ≤ _ := by
           rw [mul_assoc]
           exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  have ho : √x ≤ (1-δ/4)*√y := by
    have := sqrt_le_sqrt hw
    rwa [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by linarith)] at this
  have a := sqrt_pos_of_pos hx
  have b := sqrt_pos_of_pos hp
  field_simp
  linarith only [ho]

theorem scaled_inverse_loss {s b A x y : ℝ} (hs : 1 ≤ s) (hb : 0 < b) (ha : 0 < A)
    (hx : 0 < x) (ha' : √x ≤ A/b) (hy : (1+1/(32*s))*x ≤ y) :
    b/(128*A*s) ≤ 1/√x - 1/√y := by
  have hsp : 0 < s := by linarith
  have hv := inverse_loss (show 0 < 1/(32*s) by positivity)
    (by rw [div_le_iff₀ (by positivity)]; linarith) hx hy
  have hw := one_div_le_one_div_of_le (sqrt_pos_of_pos hx) ha'
  calc b/(128*A*s) = 1/(32*s)/4*(1/(A/b)) := by field_simp; norm_num
       _ ≤ _ := (mul_le_mul_of_nonneg_left hw (by positivity)).trans hv


end

section

def peak (c α B z : ℝ) :=
  min (exp (c*B/α)) (max 1 (2 * exp (c*(B-1/√z)/α)))

theorem peak_pos (c α B z : ℝ) : 0 < peak c α B z :=
  lt_min (exp_pos _) (lt_max_of_lt_left zero_lt_one)

theorem inv_gt {x z : ℝ} (hx : 0 < x) (h : x < z) :
    1/√z < 1/√x :=
  one_div_lt_one_div_of_lt (by positivity) (Real.sqrt_lt_sqrt hx.le h)

theorem radius_before {c α B β z : ℝ} {C : ℕ → ℝ}
    (hc : 0 < c) (ha : 0 < α) {j : ℕ} (hp : 0 < C j) (hlt : C j < z)
    (h : 0 ≤ excess c α B β C j) :
    radius c β j < exp (c*(B-1/√z)/α) := by
  apply (log_lt_iff_lt_exp (radius_pos ..)).mp
  have hi := inverse_eq (α:=α) hc B β C j
  have hl : α/c * log (radius c β j) < B-1/√z := by
    linarith only [hi,h,inv_gt hp hlt]
  rw [div_mul_eq_mul_div,div_lt_iff₀ hc] at hl
  rw [lt_div_iff₀ ha]
  linarith

theorem radius_le_peak {c α B β z : ℝ} {C : ℕ → ℝ}
    (hc : 0 < c) (ha : 0 < α) (hβ : 0 ≤ β) {k : ℕ}
    (hp : ∀ j, 0 < C j) (hlt : ∀ j < k, C j < z)
    (he : ∀ j ≤ k, 0 ≤ excess c α B β C j) :
    radius c β k ≤ peak c α B z := by
  refine le_min (radius_strict hc ha (hp k) (he _ le_rfl)).le ?_
  cases k with
  | zero =>
    apply le_max_of_le_left
    simpa [radius] using exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hc.le) hβ)
  | succ k =>
    have h := radius_before hc ha (hp k) (hlt _ (Nat.lt_succ_self _))
      (he k (Nat.le_succ k))
    apply le_max_of_le_right
    calc radius c β (k+1) = 2 * radius c β k := by unfold radius; rw [pow_succ]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left h.le (by norm_num)

end

section

end

section

def profile (γ u : ℝ) (k j : ℕ) := u+((k-j:ℕ):ℝ)*γ

def reading (γ u : ℝ) (k j : ℕ) := (1/profile γ u k j)^2

theorem profile_pos {γ u : ℝ} (hg : 0 < γ) (hu : 0 < u) (k j : ℕ) :
    0 < profile γ u k j := by unfold profile; positivity

theorem reading_pos {γ u : ℝ} (hg : 0 < γ) (hu : 0 < u) (k j : ℕ) :
    0 < reading γ u k j :=
  sq_pos_of_pos (one_div_pos.mpr (profile_pos hg hu ..))

theorem inv_reading {γ u : ℝ} (hg : 0 < γ) (hu : 0 < u) (k j : ℕ) :
    1/√(reading γ u k j) = profile γ u k j := by
  unfold reading
  rw [Real.sqrt_sq (one_div_pos.mpr (profile_pos hg hu ..)).le, one_div_one_div]

theorem fit_crossing {γ u z : ℝ} {k : ℕ}
    (hg : 0 < γ) (hu : 0 < u) (hz : 0 < z)
    (hu' : u ≤ 1/√z) (hw : k ≠ 0 → 1/√z < u+γ) (j : ℕ) :
    z ≤ reading γ u k j ↔ k ≤ j := by
  constructor
  · intro h
    by_contra! hlt
    have hh := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hz) (Real.sqrt_le_sqrt h)
    rw [inv_reading hg hu] at hh
    have hnat : (1:ℝ) ≤ ((k-j:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hlt
    unfold profile at hh
    linarith only [hh,hw (Nat.ne_zero_of_lt hlt),mul_le_mul_of_nonneg_right hnat hg.le]
  · intro h
    by_contra! hlt
    have hi := inv_gt (reading_pos hg hu ..) hlt
    rw [inv_reading hg hu,profile,Nat.sub_eq_zero_of_le h] at hi
    simp only [Nat.cast_zero,zero_mul,add_zero] at hi
    exact hi.not_ge hu'

theorem fit_descent {γ u z : ℝ} {k : ℕ}
    (hg : 0 < γ) (hu : 0 < u) (hz : 0 < z)
    (hu' : u ≤ 1/√z) (hw : k ≠ 0 → 1/√z < u+γ)
    (j : ℕ) (h : reading γ u k j < z) :
    1/√(reading γ u k (j+1)) = 1/√(reading γ u k j) - γ := by
  have hj : j < k := lt_of_not_ge (fun hh => h.not_ge ((fit_crossing hg hu hz hu' hw j).mpr hh))
  rw [inv_reading hg hu,inv_reading hg hu]
  unfold profile
  rw [Nat.cast_sub hj,Nat.cast_sub hj.le]
  push_cast
  ring

end

section

theorem price_pos {c α R B : ℝ} (hc : 0 < c) (ha : 0 < α) (hr : 0 < R)
    (h : R < exp (c*B/α)) : 0 < B-α/c*log R := by
  have hh := (log_lt_iff_lt_exp hr).mpr h
  rw [lt_div_iff₀ ha] at hh
  rw [sub_pos,div_mul_eq_mul_div,div_lt_iff₀ hc]
  linarith

theorem radius_pick {c R : ℝ} {k : ℕ} (hc : 0 < c) (hr : 0 < R)
    (hle : R ≤ (2:ℝ)^k) :
    ∃ β : ℝ, 0 ≤ β ∧ radius c β k = R := by
  let β := (k*log 2 - log R)/c
  have hh := log_le_log hr hle
  rw [log_pow] at hh
  refine ⟨β,div_nonneg (sub_nonneg.mpr hh) hc.le,?_⟩
  suffices hh' : log (radius c β k) = log R from log_injOn_pos (radius_pos c β k) hr hh'
  unfold radius
  rw [log_mul (by positivity) (exp_pos _).ne',log_pow,log_exp]
  dsimp [β]
  field_simp
  ring

theorem radius_place {c α R B z : ℝ} (hc : 0 < c) (ha : 0 < α)
    (hr : 0 < R) (h : R < peak c α B z) :
    ∃ k : ℕ, ∃ β : ℝ, 0 ≤ β ∧ radius c β k = R ∧
      (k ≠ 0 → 1/√z < (B-α/c*log R) + stepSize c α) := by
  by_cases hh : R ≤ 1
  · obtain ⟨b,hb,hb'⟩ := radius_pick (k:=0) hc hr (by simpa)
    exact ⟨0,b,hb,hb',(fun f => False.elim (f rfl))⟩
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt R (by norm_num : (1:ℝ) < 2)
  obtain ⟨b,hb,hb'⟩ := radius_pick hc hr hk.le
  refine ⟨k,b,hb,hb',fun _ => ?_⟩
  have hl := (lt_max_iff.mp (lt_min_iff.mp h).2).resolve_left (not_lt.mpr (lt_of_not_ge hh).le)
  have he := price_pos hc ha (show 0 < R/2 by positivity)
    (B:=B-1/√z) (by linarith)
  rw [log_div hr.ne' (by norm_num)] at he
  unfold stepSize
  rw [← div_mul_eq_mul_div]
  linarith

end

section

theorem insert_radius {c α R B z : ℝ} (hc : 0 < c) (ha : 0 < α) (hz : 0 < z)
    (hr : 0 < R) (h : R < peak c α B z) :
    ∃ (β : ℝ) (C : ℕ → ℝ) (k : ℕ), 0 ≤ β ∧ (∀ j, 0 < C j) ∧
      1/√(C 0) ≤ α*β+B ∧
      (∀ j, C j < z → 1/√(C (j+1)) = 1/√(C j) - stepSize c α) ∧
      (∀ j, z ≤ C j ↔ k ≤ j) ∧ radius c β k = R := by
  obtain ⟨k,β,hβ,hR,hbefore⟩ := radius_place hc ha hr h
  let u := min (1/√z) (B-α/c*log R)
  have hg := step_pos hc ha
  have hu : 0 < u := lt_min (by positivity) (price_pos hc ha hr (lt_min_iff.mp h).1)
  have hu' : u ≤ 1/√z := min_le_left ..
  have hw (hne : k ≠ 0) : 1/√z < u+stepSize c α := by
    unfold u
    rw [← min_add_add_right]
    exact lt_min (by linarith only [hg]) (hbefore hne)
  refine ⟨β,reading (stepSize c α) u k,k,hβ,reading_pos hg hu k,?_,
    fit_descent hg hu hz hu' hw,fit_crossing hg hu hz hu' hw,hR⟩
  rw [inv_reading hg hu,profile,Nat.sub_zero]
  have hi := inverse_eq (α:=α) hc B β (reading (stepSize c α) u k) k
  rw [hR] at hi
  unfold excess at hi
  linarith only [hi,show u ≤ B-α/c*log R from min_le_right ..]

theorem later_radius {c β : ℝ} {k j : ℕ} (hj : k ≤ j) : radius c β k ≤ radius c β j :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (exp_pos _).le


end

end YMMassGap.QuantumRigidity.GTGCrossing
