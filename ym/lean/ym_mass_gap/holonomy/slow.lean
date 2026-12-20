module

public import ym_mass_gap.holonomy.correlation

/-! A constraint even on signals that do not vanish on typical slices. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Real YMMassGap.SU2 Finset MeasureTheory Filter Topology
namespace YMMassGap.Holonomy

variable {L T : ℕ} [NeZero L] [NeZero T]
variable {F G : Config4 L T → ℝ} {β : ℝ} {y : SU2} {s : Finset (Site4 L T)} {δ k p : ℝ}

theorem Menu.slow {B : Finset Frame} (m : Menu δ B)
    (hL : 3 ≤ L) (hT : 2 ≤ T) (hb : 0 ≤ β)
    (bound : exp (k - (s.card:ℝ) * exp (-(8*β))/(42*B.card)) ≤ p)
    (hf : Observable F) (hg : Observable G) (out : Exterior s G)
    (nf : wilsonExpect4 L T β (fun U => F U * F U) = 1)
    (ng : wilsonExpect4 L T β (fun U => G U * G U) = 1) :
    wilsonExpect4 L T β (fun U => if hits y δ s U ≤ k then F U * F U else 0) ≤
      4 * (1 - wilsonExpect4 L T β (fun U => F U * G U)) + 2*p := by
  let A := {U | hits y δ s U ≤ k}
  have hm : MeasurableSet A := measurableSet_le (hits_meas y δ s) (measurable_const (a:=k))
  let I := fun H : Config4 L T → ℝ => fun U => if hits y δ s U ≤ k then H U * H U else 0
  have good (H : Config4 L T → ℝ) (h : Observable H) : Observable (I H) := by
    obtain ⟨meas,a,ha⟩ := h.mul h
    refine ⟨Measurable.ite hm meas measurable_const,max 0 a,fun U => ?_⟩
    unfold I
    split
    · exact (ha U).trans (le_max_right _ _)
    · rw [abs_zero]; exact le_max_left _ _
  have small : wilsonExpect4 L T β (I G) ≤ p := by
    have ht : Test β (fun U => G U * G U) :=
      ⟨fun _ => mul_self_nonneg _, (hg.mul hg).int β⟩
    have he : Exterior s (fun U => G U * G U) := fun x hx r U => by simp only [out x hx r U]
    have h := m.exterior y s hL hT hb k ht he
    rw [ng,mul_one] at h
    exact h.trans bound
  let E := wilsonExpect4 L T β
  let D := fun U => F U - G U
  have d2 : E (fun U => D U * D U) = 2 * (1 - E (fun U => F U * G U)) := by
    have e : (fun U => D U*D U) = (fun U => F U * F U - (2*(F U * G U) - G U * G U)) := by
      funext U; unfold D; ring
    unfold E
    rw [e,expect_sub β (hf.mul hf) (((Observable.const 2).mul (hf.mul hg)).sub (hg.mul hg)),
        expect_sub β ((Observable.const 2).mul (hf.mul hg)) (hg.mul hg),expect_mul,nf,ng]
    ring
  have d := (hf.sub hg).mul (hf.sub hg)
  have f := (good F hf).sub ((Observable.const 2).mul (good G hg))
  have g : E (fun U => I F U - 2*I G U) ≤ E (fun U => 2 * (D U * D U)) := by
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (wilsonPartition4_pos L T β).le)
    refine integral_mono (f.int β) (((Observable.const 2).mul d).int β) (fun U => ?_)
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    dsimp only [I,D]
    split <;> nlinarith [sq_nonneg (F U - 2*G U),sq_nonneg (F U - G U)]
  change E (I F) ≤ 4*(1 - E (fun U => F U*G U)) + 2*p
  have g' : E (I F) - 2*E (I G) ≤ 2*E (fun U => D U * D U) := by
    unfold E at g
    rw [expect_sub β (good F hf) ((Observable.const 2).mul (good G hg)),
      expect_mul,expect_mul] at g
    exact g
  change E (I G) ≤ p at small
  linarith only [g',d2,small]

/-- Every mean-square normalized signal which changes little in one step
    must keep its squared norm on slices containing many large twists. -/
theorem slow_exclusion {D : ℕ → ℕ} (mono : StrictMono D) {b : ℕ → ℝ}
    (run : Tendsto (fun n => b n / log (D n:ℝ)) atTop (𝓝 slope))
    {c : ℝ} (hd : 0 < δ) (gap : 8*slope+c < 3) :
    ∀ᶠ n in atTop, ∀ {L T : ℕ} [NeZero L] [NeZero T], D n ≤ L → 2 ≤ T →
      ∀ (t : Fin T) (y : SU2) (F G : Config4 L T → ℝ), Observable F → Observable G →
      OffTime t G →
      wilsonExpect4 L T (b n) (fun U => F U * F U) = 1 →
      wilsonExpect4 L T (b n) (fun U => G U * G U) = 1 →
      wilsonExpect4 L T (b n) (fun U => if hits y δ (slice L t) U ≤ exp (c*log (D n:ℝ))
        then F U*F U else 0) ≤
        4*(1 - wilsonExpect4 L T (b n) (fun U => F U*G U)) + 2*exp (-exp (c*log (D n:ℝ))) := by
  obtain ⟨B,m⟩ := menu hd
  filter_upwards [mono.tendsto_atTop.eventually (eventually_ge_atTop 3),
    m.enough mono run gap] with n hn h
  intro L T _ _ hL hT t y F G hf hg out nf ng
  have pd : 0 < (D n:ℝ) := by exact_mod_cast (show 0 < D n by omega)
  have size : exp (3*log (D n:ℝ)) ≤ ((slice L t).card:ℝ) := by
    rw [slice_card,← Nat.cast_ofNat (n:=3),exp_natCast_mul,exp_log pd]
    exact_mod_cast Nat.pow_le_pow_left hL 3
  exact m.slow (y:=y) (k:=exp (c*log (D n:ℝ))) (hn.trans hL) hT h.1 (h.2 _ size)
    hf hg out.exterior nf ng

end YMMassGap.Holonomy
