module

public import MassGap.Response.Vacuum
public import MassGap.Response.Refinement
public import MassGap.Response.TraceResult

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Real Filter Topology YMMassGap.Bending
namespace YMMassGap.Response

variable {S : Spectrum} {X : ℝ → ℝ} (W : Stress S X) {t : ℝ}

def Stress.total (t : ℝ) := (5/3*X t+W.shear t)/(t^2*S.D t)

theorem stress_identity (ht : S.cut < t) :
    W.total t = second S t / S.D t - 11*S.M t/t + 24/t^2 := by
  have hp := S.cut_nonneg.trans_lt ht
  have hd := S.pos ht
  have ha := ((hasDerivAt_id' t).neg.mul (second_deriv S ht).2).add ((S.deriv ht).const_mul 6)
  have he : HasDerivAt W.radial (-1*S.N t+ -t* -second S t+6* -S.N t) t := by
    refine ha.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with r hr
    exact (W.first r hr).symm
  have hf := he.unique (W.second t ht)
  rw [eq_div_iff hp.ne',← W.first t ht] at hf
  unfold Stress.total Spectrum.M
  field_simp
  linarith only [hf]

theorem stress_limit : Tendsto W.total atTop (𝓝 (S.edge^2)) := by
  have ht : Tendsto (fun t : ℝ => t^2) atTop atTop := tendsto_pow_atTop (by decide : 2 ≠ 0)
  have h := ((second_limit S).sub ((S.mean_limit.const_mul 11).div_atTop tendsto_id)).add
    ((tendsto_const_nhds (x:=(24:ℝ))).div_atTop ht)
  rw [sub_zero,add_zero] at h
  exact h.congr' ((eventually_gt_atTop S.cut).mono fun _ ht => (stress_identity W ht).symm)

structure Split (A : ℕ → Spectrum) (κ : ℕ → ℝ) where
  bend : ℕ → ℝ → ℝ
  vacuum : ℕ → ℝ → ℝ
  bend_nonneg : ∀ n t, (A n).cut < t → 0 ≤ bend n t
  balance : ∀ n t, (A n).cut < t →
    second (A n) t / (A n).D t = bend n t + κ n/2*(A n).M t + vacuum n t

variable {A : ℕ → Spectrum} {κ : ℕ → ℝ} (R : Refinement A S) (B : Split A κ)

def Split.corrected (n : ℕ) (t : ℝ) :=
  B.bend n t + B.vacuum n t + (κ n/2-11/t)*(A n).M t + 24/t^2

include R B

theorem continuum_balance (ht : S.cut < t) :
    Tendsto (fun n => B.corrected n t) atTop (𝓝 (W.total t)) := by
  rw [stress_identity W ht]
  have h := ((square_convergence R ht).sub (((mean_convergence R ht).const_mul 11).div_const t)).add_const (24/t^2)
  apply h.congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [B.balance n t ((R.cut n).trans_lt ht),Split.corrected]
  ring

theorem compensation (ht : S.cut < t) (hk : Tendsto κ atTop atTop) :
    Tendsto (fun n => (B.bend n t+B.vacuum n t)/κ n) atTop (𝓝 (-S.M t/2)) := by
  have h := ((square_convergence R ht).div_atTop hk).sub ((mean_convergence R ht).div_const 2)
  rw [show (0:ℝ)-S.M t/2 = -S.M t/2 by ring] at h
  apply h.congr'
  filter_upwards [hk.eventually (eventually_gt_atTop (0:ℝ))] with n hn
  rw [B.balance n t ((R.cut n).trans_lt ht)]
  field_simp
  ring

theorem vacuum_negative (ht : S.cut < t) (hm : 0 < S.M t) (hk : Tendsto κ atTop atTop) :
    ∀ᶠ n in atTop, B.vacuum n t < -(κ n*S.M t)/4 := by
  have hl := (compensation R B ht hk).eventually_lt_const
    (show -S.M t/2 < -S.M t/4 by linarith)
  filter_upwards [hl,hk.eventually (eventually_gt_atTop (0:ℝ))] with n he hn
  rw [div_lt_iff₀ hn] at he
  linarith only [he,B.bend_nonneg n t ((R.cut n).trans_lt ht)]

theorem iterated_limit :
    (∀ t, S.cut < t → Tendsto (fun n => B.corrected n t) atTop (𝓝 (W.total t))) ∧
    Tendsto W.total atTop (𝓝 (S.edge^2)) :=
  ⟨fun _ ht => continuum_balance W R B ht,stress_limit W⟩

end YMMassGap.Response
