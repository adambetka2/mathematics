module

public import MassGap.Bending.Spectrum
public import MassGap.Bending.Ward
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Filter Topology
open scoped RealInnerProductSpace
namespace YMMassGap.Bending.Boxes

structure Window (D : ℕ → ℝ) (N : ℕ) : Prop where
  pos : ∀ i, i ≤ N → 0 ≤ D i
  cs : ∀ i, i+2 ≤ N → (D (i+1))^2 ≤ D i * D (i+2)

theorem gram {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {D : ℕ → ℝ} {N : ℕ} (X : ℕ → H)
    (diag : ∀ i, i ≤ N → D i = ‖X i‖^2)
    (off : ∀ i, i+2 ≤ N → D (i+1) = ⟪X i,X (i+2)⟫) : Window D N := by
  refine ⟨fun i hi => by rw [diag i hi];positivity,?_⟩
  intro i hi
  rw [off i hi,diag i (by omega),diag (i+2) hi,← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) _

variable {D : ℕ → ℝ} {N i j : ℕ} {q : ℝ}

theorem back (h : Window D N) (hq : 0 ≤ q) (hi : i ≤ j) (hj : j+1 ≤ N)
    (hc : D (j+1) ≤ q * D j) : D (i+1) ≤ q * D i := by
  induction j, hi using Nat.le_induction with
  | base => exact hc
  | succ k hk ih =>
    refine ih (by omega) ?_
    have h₀ := h.pos k (by omega)
    have h₁ := h.pos (k+1) (by omega)
    rcases h₁.eq_or_lt with he|hl
    · rw [← he];positivity
    refine le_of_mul_le_mul_right ?_ hl
    linarith only [h.cs k hj,mul_le_mul_of_nonneg_left hc h₀]

theorem forward (h : Window D N) (hq : 0 < q) (hi : i+1 ≤ N)
    (hbad : q*D i < D (i+1)) :
    q^(N-(i+1))*D (i+1) ≤ D N := by
  suffices hh : ∀ k : ℕ, i+1+k ≤ N → q^k*D (i+1) ≤ D (i+1+k) by
    simpa only [Nat.add_sub_of_le hi] using hh (N-(i+1)) (by omega)
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    have hl : q*D (i+1+k) < D (i+1+k+1) := by
      by_contra! hle
      exact hbad.not_ge (back h hq.le (j:=i+1+k) (by omega) hk hle)
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) hq.le).trans hl.le

theorem finite_test (h : Window D N) (hq : 0 < q) (hi : i+1 ≤ N) :
    D (i+1) ≤ q*D i ∨ D (i+1) ≤ q^(i+1)*(D N/q^N) := by
  by_cases he : D (i+1) ≤ q*D i
  · exact Or.inl he
  right
  have hh := forward h hq hi (not_le.mp he)
  rw [← mul_div_assoc,le_div_iff₀ (pow_pos hq N)]
  have heq : q^N = q^(i+1)*q^(N-(i+1)) := by rw [← pow_add,Nat.add_sub_of_le hi]
  rw [heq]
  linarith only [mul_le_mul_of_nonneg_left hh (pow_pos hq (i+1)).le]

structure Match (S : Spectrum) (C : ℕ → ℕ → ℝ) (N : ℕ → ℕ) (t₀ Δ : ℝ) : Prop where
  sep : S.cut < t₀
  step : 0 < Δ
  grow : Tendsto N atTop atTop
  windows : ∀ᶠ i in atTop, Window (C i) (N i)
  fixed : ∀ j : ℕ, Tendsto (fun i => C i j) atTop (𝓝 (S.D (t₀+(j:ℝ)*Δ)))

variable {S : Spectrum} {C : ℕ → ℕ → ℝ} {N' : ℕ → ℕ} {t₀ Δ : ℝ}

theorem time_ratio (hΔ : 0 < Δ) (S : Spectrum) (t₀ : ℝ) :
    Tendsto (fun j : ℕ => S.D (t₀+((j+1:ℕ):ℝ)*Δ)/S.D (t₀+(j:ℝ)*Δ))
      atTop (𝓝 (exp (-Δ*S.edge))) := by
  have h := S.moving_ratio (r:=fun t => t+Δ) (a:=Δ)
    (Eventually.of_forall fun _ => le_add_of_nonneg_right hΔ.le) (by simp)
  have ht := tendsto_atTop_add_const_left _ t₀ (tendsto_natCast_atTop_atTop.atTop_mul_const hΔ)
  refine (h.comp ht).congr' (Eventually.of_forall fun j => ?_)
  simp only [Function.comp_apply,Nat.cast_succ,add_mul,one_mul,add_assoc]

theorem rate (H : Match S C N' t₀ Δ)
    (h : ∀ j : ℕ, S.D (t₀+((j+1:ℕ):ℝ)*Δ) ≤ q*S.D (t₀+(j:ℝ)*Δ)) :
    exp (-Δ*S.edge) ≤ q := by
  apply le_of_tendsto (time_ratio H.step S t₀)
  exact Eventually.of_forall fun j => (div_le_iff₀ (S.pos (H.sep.trans_le
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) H.step.le))))).mpr (h j)

theorem one_step (H : Match S C N' t₀ Δ) (hq : 0 ≤ q)
    (hh : ∀ᶠ i in atTop, C i (N' i) ≤ q*C i (N' i-1)) :
    exp (-Δ*S.edge) ≤ q := by
  apply rate H
  intro j
  refine le_of_tendsto_of_tendsto (H.fixed (j+1)) ((H.fixed j).const_mul q) ?_
  filter_upwards [hh,H.windows,H.grow.eventually (eventually_ge_atTop (j+1))] with i hi hw hn
  exact back hw hq (j:=N' i-1) (by omega) (by omega) (by rwa [Nat.sub_add_cancel (by omega)])

theorem far (H : Match S C N' t₀ Δ) (hq : 0 < q)
    (hh : Tendsto (fun i => C i (N' i)/q^(N' i)) atTop (𝓝 0)) :
    exp (-Δ*S.edge) ≤ q := by
  apply rate H
  intro j
  have h₀ := H.fixed (j+1)
  have he := S.pos (H.sep.trans_le (le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg (j+1)) H.step.le)))
  have ht := hh.const_mul (q^(j+1))
  rw [mul_zero] at ht
  have hl := (tendsto_order.1 (h₀.sub ht)).1 0 (by rwa [sub_zero])
  refine le_of_tendsto_of_tendsto h₀ ((H.fixed j).const_mul q) ?_
  filter_upwards [hl,H.windows,H.grow.eventually (eventually_ge_atTop (j+1))] with i hi hw hn
  exact (finite_test hw hq hn).resolve_right (not_le.mpr (sub_pos.mp hi))

theorem mass {m : ℝ} (hm : 0 ≤ m) (hw : Ward.Packets m S.edge)
    (hΔ : 0 < Δ) (hr : exp (-Δ*S.edge) ≤ q) :
    -log q/(2*Δ) ≤ m := by
  have hl := log_le_log (exp_pos _) hr
  rw [log_exp] at hl
  rw [div_le_iff₀ (by positivity)]
  linarith only [hl,mul_le_mul_of_nonneg_left (Ward.threshold hm hw) hΔ.le]

def Subexp (K : ℕ → ℝ) (N : ℕ → ℕ) : Prop :=
  ∀ r : ℝ, 1 < r → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ i in atTop, K i ≤ A*r^(N i)

theorem budget (H : Match S C N' t₀ Δ) {K : ℕ → ℝ} (hk : Subexp K N')
    (hq : 0 < q) (hh : ∀ᶠ i in atTop, C i (N' i) ≤ K i*q^(N' i)) :
    exp (-Δ*S.edge) ≤ q := by
  by_contra! h
  obtain ⟨p,hp,hpe⟩ := exists_between h
  obtain ⟨v,hv,hvp⟩ := exists_between hp
  have hp₀ := hq.trans hp
  have hv₀ := hq.trans hv
  obtain ⟨A,_,ha⟩ := hk (v/q) ((one_lt_div hq).mpr hv)
  have hl := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ v/p by positivity) ((div_lt_one hp₀).mpr hvp)).comp H.grow).const_mul A
  rw [mul_zero] at hl
  refine hpe.not_ge (far H hp₀ (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hl ?_ ?_))
  · filter_upwards [H.windows] with i hi
    exact div_nonneg (hi.pos _ le_rfl) (pow_pos hp₀ _).le
  · filter_upwards [hh,ha] with i hi hA
    have hu := hi.trans (mul_le_mul_of_nonneg_right hA (pow_pos hq _).le)
    rw [mul_assoc,← mul_pow,div_mul_cancel₀ _ hq.ne'] at hu
    simp only [Function.comp_apply,div_pow,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hu (pow_pos hp₀ _).le

theorem absorb (H : Match S C N' t₀ Δ) {K : ℕ → ℝ} (hk : Subexp K N')
    {α : ℝ} (hα : α < 1) (hq : 0 < q)
    (hh : ∀ᶠ i in atTop, C i (N' i) ≤ K i*q^(N' i) + α*C i (N' i)) :
    exp (-Δ*S.edge) ≤ q := by
  have hp := sub_pos.mpr hα
  refine budget H (K:=fun i => K i/(1-α)) ?_ hq ?_
  · intro r hr
    obtain ⟨A,hA,h⟩ := hk r hr
    refine ⟨A/(1-α),by positivity,?_⟩
    filter_upwards [h] with i hi
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hi hp.le
  · filter_upwards [hh] with i hi
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    linarith

end YMMassGap.Bending.Boxes
