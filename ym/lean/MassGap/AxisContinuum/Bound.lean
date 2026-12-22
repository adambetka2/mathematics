module

public import MassGap.AxisContinuum.Ward
public import MassGap.AxisContinuum.Gap

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open YMMassGap.ContinuumTarget

namespace YMMassGap.AxisContinuum

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {g : Gauge} {S : Sector H} {F : Fields g S} {T : Stress F} {P : Profiles}
  {A a : End F} {N : ℕ} {U : Descent.Channel (H →L[ℝ] H) N} {s B M : ℝ}

structure Match (T : Stress F) (P : Profiles) (U : Descent.Channel (H →L[ℝ] H) N)
    (s : ℝ) : Prop where
  positive : 0 < s
  cuts : EnergyCuts S U s
  real_test : ∀ j x, star (P.q j x) = P.q j x
  charge : ∀ j x, Axis.Low U x → ∀ v : F.D,
    inner ℂ x (current T P j v : H) = inner ℂ (s • U.charge j x) (v : H)

def Volume (T : Stress F) (P : Profiles) : Prop :=
  ∀ A a, Product F A a → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop,
    ‖(current T P j (A F.vacuum) : H)‖ ≤ C * 32^j

theorem Match.symmetric (m : Match T P U s) (j : ℕ) (v w : F.D) :
    inner ℂ (v : H) (current T P j w : H) = inner ℂ (current T P j v : H) (w : H) := by
  obtain ⟨k,hk,h⟩ := F.adjoint (T.B 0 1) (P.q j)
  have he : k = P.q j := by
    ext x
    exact (hk x).trans (m.real_test j x)
  subst k
  exact h v w

theorem Match.vacuum (m : Match T P U s) (j : ℕ) :
    (current T P j F.vacuum : H) = s • U.charge j S.Ω := by
  let d := (current T P j F.vacuum : H) - s • U.charge j S.Ω
  have hz : (F.D : Set H) ⊆ {v | inner ℂ d v = 0} := by
    intro v hv
    let w : F.D := ⟨v,hv⟩
    change inner ℂ d (w : H) = 0
    rw [show d = _ from rfl, inner_sub_left, ← m.symmetric j F.vacuum w]
    exact sub_eq_zero.mpr (m.charge j _ (m.cuts.vacuum m.positive) w)
  have hc : IsClosed {v | inner ℂ d v = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have h : inner ℂ d d = 0 := closure_minimal hz hc (F.dense d)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h)

theorem Match.vacuum_bound (m : Match T P U s) (test : U.BandTest B M) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j : ℕ,
      ‖(current T P j F.vacuum : H)‖ ≤ D * (1/32)^j := by
  have hb := test.budget.low
  have hm := test.budget.high
  have hp := m.positive
  have hc := Descent.cost_pos N
  refine ⟨s * (Descent.cost N * (4*B + 4*M)),by positivity,fun j => ?_⟩
  rw [m.vacuum, norm_smul, Real.norm_of_nonneg hp.le, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hp.le
  simpa only [S.unit,mul_one] using (U.charge j).le_of_opNorm_le (test.charge_bound j) S.Ω

theorem Match.vacuum_zero (m : Match T P U s) (test : U.BandTest B M) :
    Tendsto (fun j => (current T P j F.vacuum : H)) atTop (𝓝 0) := by
  have he : Continuous (fun q : H →L[ℝ] H => s • q S.Ω) := by fun_prop
  simpa [m.vacuum,Function.comp_def] using
    (he.tendsto 0).comp test.charge_zero

theorem Product.reverse_bound (h : Product F A a) (vol : Volume T P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, ‖(A (current T P j F.vacuum) : H)‖ ≤ C * 32^j := by
  obtain ⟨C,hC,hb⟩ := vol A a h
  refine ⟨C + ‖(a F.vacuum : H)‖,by positivity,?_⟩
  filter_upwards [h.ward T P,hb] with j hj hv
  have he := congrArg (fun L : End F => ‖(L F.vacuum : H)‖) hj
  change ‖Complex.I • ((current T P j (A F.vacuum) : H) -
    (A (current T P j F.vacuum) : H))‖ = ‖(a F.vacuum : H)‖ at he
  rw [norm_smul, Complex.norm_I, one_mul, norm_sub_rev] at he
  refine (norm_le_norm_sub_add _ (current T P j (A F.vacuum) : H)).trans ?_
  rw [he, add_mul, add_comm]
  exact add_le_add hv (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by norm_num)))

theorem Product.uniform (h : Product F A a) (m : Match T P U s)
    (test : U.BandTest B M) (vol : Volume T P) :
    ∃ C : ℝ, ∀ᶠ j in atTop, ‖(A (current T P j F.vacuum) : H)‖ ≤ C := by
  obtain ⟨L,l,hL,adj⟩ := h.adjoint
  obtain ⟨C,hC,hc⟩ := (hL.comp h).reverse_bound vol
  obtain ⟨D,hD,hd⟩ := m.vacuum_bound test
  refine ⟨Real.sqrt (C * D),?_⟩
  filter_upwards [hc] with j hj
  let v := current T P j F.vacuum
  apply Real.le_sqrt_of_sq_le
  calc
    ‖(A v : H)‖^2 = ‖inner ℂ (A v : H) (A v : H)‖ := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg _)]
    _ = ‖inner ℂ (L (A v) : H) (v : H)‖ := by rw [adj]
    _ ≤ ‖(L (A v) : H)‖ * ‖(v : H)‖ := norm_inner_le_norm _ _
    _ ≤ (C * 32^j) * (D * (1/32)^j) :=
      mul_le_mul hj (hd j) (norm_nonneg _) (by positivity)
    _ = C * D := by rw [mul_mul_mul_comm, ← mul_pow]; norm_num

end YMMassGap.AxisContinuum
