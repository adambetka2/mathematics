module

public import MassGap.Lattice.Slab.SplitResult
public import MassGap.Lattice.Slab.Plaquette

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace
namespace YMMassGap.Slab

variable {C : ContinuousOSSystem} {D : ℕ → DiscreteOSSystem} {a : ℕ → ℝ}
  {n : ℕ → ℕ} {L q Q : ℝ} {e ρ η s : ℕ → ℝ}

theorem budget_gap (h : Survival.Scaling C D a)
    (hL : 0 < L) (hn : ∀ j, 0 < n j) (align : ∀ j, (n j : ℝ) * a j = L)
    (seed : Contracts (D 0) (n 0) q)
    (test : ∀ i, Comparison (D i) (D (i+1)) (n i) (n (i+1)) (e i) (ρ i) (η i))
    (he : ∀ i, 0 ≤ e i) (hs : ∀ i, 0 < s i) (hρ : ∀ i, ρ i + s i ≤ q)
    (hQ : 0 < Q) (hQ' : Q < 1)
    (budget : ∀ j, q + ∑ i ∈ Finset.range j, (e i + (η i)^2 / s i) ≤ Q) :
    HasContinuousGap (osContSemigroup C) (osContVac C) (-Real.log Q / L) := by
  let Δ := -Real.log Q / L
  have hd : 0 < Δ := div_pos (neg_pos.mpr (Real.log_neg hQ hQ')) hL
  refine os_scaling_limit_transfer_gap_preserves_mass_gap C D h.embed h.vacuum a h.pos h.zero
    (fun j => Δ * a j) Δ hd (fun _ => le_rfl) ?_ h.corr
  intro j
  refine ⟨mul_pos hd (h.pos j),osVac_norm _,osTransfer_vac _,osTransfer_symm _,
    osTransfer_nonneg _,osTransfer_le_one _,?_⟩
  change Contracts (D j) 1 (Real.exp (-(Δ*a j)))
  apply block_root (hn j) (Real.exp_pos _)
  have heq : (n j : ℝ) * -(Δ * a j) = Real.log Q := by
    calc
      _ = -(Δ*L) := by rw [← align j]; ring
      _ = _ := by unfold Δ; rw [div_mul_cancel₀ _ hL.ne',neg_neg]
  rw [← Real.exp_natCast_mul, heq, Real.exp_log hQ]
  intro x hx
  exact (iterate_bound seed test he hs hρ j x hx).trans
    (mul_le_mul_of_nonneg_right (budget j) (sq_nonneg _))

def reading (h : Survival.Scaling C D a) (n : ℕ → ℕ) (F : C.Obs) (j : ℕ) : ℝ :=
  moment (D j) (osEmbed _ (osCenter _ (h.embed j F))) (n j)

theorem reading_limit (h : Survival.Scaling C D a) (F : C.Obs)
    (hL : 0 < L) (align : ∀ j, (n j : ℝ) * a j = L) :
    Tendsto (reading h n F) atTop (𝓝 (C.osForm F (C.shift L F) - (C.osForm F C.vac)^2)) := by
  have hz := h.corr F C.vac (le_refl (0:ℝ))
  simp only [zero_div,Nat.floor_zero,Function.iterate_zero_apply,h.vacuum,C.shift_zero,
    LinearMap.id_apply] at hz
  have fl (j : ℕ) : ⌊L / a j⌋₊ = n j := by
    rw [← align j, mul_div_cancel_right₀ _ (h.pos j).ne', Nat.floor_natCast]
  have hc := h.corr F F hL.le
  simp only [fl] at hc
  unfold reading
  simp only [centered_moment]
  exact hc.sub (hz.pow 2)

theorem positive_reading (F : C.Obs) (hL : 0 < L)
    (hp : 0 < C.osForm F (C.shift L F) - (C.osForm F C.vac)^2) :
    Survival.Survives C := by
  let c := C.osForm F C.vac
  have h0 : ⟪osContVac C, osContVac C⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq,osContVac_norm,one_pow]
  have h1 : ⟪osContEmbed C F, osContVac C⟫ = c := osContEmbed_inner C F C.vac
  have hv : ⟪osContVac C,osContSemigroup C L (osContEmbed C F)⟫ = c := by
    rw [← osContSemigroup_symm C hL.le,osContSemigroup_vac C hL.le, real_inner_comm, h1]
  refine ⟨osContEmbed C F - c • osContVac C, L,?_,hL,?_⟩
  · rw [inner_sub_left,real_inner_smul_left,h1,h0,mul_one,sub_self]
  · rw [map_sub,map_smul,osContSemigroup_vac C hL.le,inner_sub_left,inner_sub_right,
      real_inner_smul_left,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
      h0,h1,hv,osContSemigroup_embed C hL.le,osContEmbed_inner]
    unfold c
    linarith

theorem budget_survival (h : Survival.Scaling C D a) (F : C.Obs)
    (hL : 0 < L) (align : ∀ j, (n j : ℝ) * a j = L)
    {loss : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (step : ∀ j, reading h n F j ≤ reading h n F (j+1) + loss j)
    (reserve : ∀ j, r + ∑ i ∈ Finset.range j, loss i ≤ reading h n F 0) :
    Survival.Survives C := by
  have held (j : ℕ) : reading h n F 0 ≤ reading h n F j + ∑ i ∈ Finset.range j, loss i := by
    induction j with
    | zero => simp
    | succ j ih => rw [Finset.sum_range_succ]; linarith only [ih,step j]
  refine positive_reading F hL (hr.trans_le (ge_of_tendsto
    (reading_limit h F hL align) (Eventually.of_forall fun j => ?_)))
  linarith only [held j,reserve j]

theorem physical_limit (h : Survival.Scaling C D a)
    (hL : 0 < L) (hn : ∀ j, 0 < n j) (align : ∀ j, (n j : ℝ) * a j = L)
    (seed : Contracts (D 0) (n 0) q)
    (test : ∀ i, Comparison (D i) (D (i+1)) (n i) (n (i+1)) (e i) (ρ i) (η i))
    (he : ∀ i, 0 ≤ e i) (hs : ∀ i, 0 < s i) (hρ : ∀ i, ρ i + s i ≤ q)
    (hQ : 0 < Q) (hQ' : Q < 1)
    (budget : ∀ j, q + ∑ i ∈ Finset.range j, (e i + (η i)^2 / s i) ≤ Q)
    (F : C.Obs) {loss : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (step : ∀ j, reading h n F j ≤ reading h n F (j+1) + loss j)
    (reserve : ∀ j, r + ∑ i ∈ Finset.range j, loss i ≤ reading h n F 0) :
    HasContinuousGap (osContSemigroup C) (osContVac C) (-Real.log Q / L) ∧
      Survival.Survives C :=
  ⟨budget_gap h hL hn align seed test he hs hρ hQ hQ' budget,
    budget_survival h F hL align hr step reserve⟩

end YMMassGap.Slab
end
