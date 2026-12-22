module

public import MassGap.Crossing.Rotor

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Real Filter Topology MeasureTheory YMMassGap.Bending YMMassGap.Response
namespace YMMassGap.Crossing

theorem trial_budget {L b E₀ M : ℝ} (hl : 0 < L) (hb : 16 ≤ b)
    (trial : E₀ ≤ L*(3/20 + b*(1-(2/5)^4)))
    (vac : b*L-E₀ ≤ M^2) :
    L*b/64 ≤ M^2 := by
  linarith only [trial,vac,hl,mul_le_mul_of_nonneg_left hb hl.le]

theorem second_floor {b v p q t : ℝ} (hb : 0 ≤ b) (force : -4 ≤ v)
    (direction : t^2 ≤ p) (minimum : q ≤ 0) (pde : q = b*v+2*p) :
    -√(2*b) ≤ t := by
  have hh : t^2 ≤ 2*b := by linarith only [minimum,pde,direction,
    mul_le_mul_of_nonneg_left force hb]
  exact (abs_le.mp (by simpa only [Real.sqrt_sq_eq_abs] using sqrt_le_sqrt hh : |t| ≤ √(2*b))).1

theorem tensor_floor {L b u tail : ℝ} (hl : 1 ≤ L) (hb : 16 ≤ b)
    (semiconvex : -(3*L-1)*√(2*b) ≤ tail) (trace : u+tail ≤ 2*b*L) :
    -(7*b*L) ≤ -2*u := by
  have hs : √(2*b) ≤ b/2 := by
    rw [sqrt_le_iff]
    constructor <;> nlinarith
  linarith only [trace,semiconvex,mul_le_mul_of_nonneg_left hs (show 0 ≤ 3*L-1 by linarith),
    show 0 ≤ b by linarith]

theorem width {L b w M s : ℝ} (hl : 0 < L) (hb : 16 ≤ b) (hm : 0 ≤ M)
    (budget : L*b/64 ≤ M^2) (diam : w ≤ 2*π*√L*M)
    (hs : |s| < √b/(16*π)) :
    |s| * w < M^2 := by
  have hp : 0 < b := by linarith
  have hi : √b*√L/8 ≤ M := by
    have hh := Real.sqrt_le_sqrt budget
    rw [Real.sqrt_sq hm,Real.sqrt_div (by positivity),Real.sqrt_mul hl.le,
      show √(64:ℝ) = 8 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num,mul_comm (√L)] at hh
    exact hh
  have hj : 0 < M := lt_of_lt_of_le (by positivity) hi
  calc
    _ ≤ |s| * (2*π*√L*M) := mul_le_mul_of_nonneg_left diam (abs_nonneg _)
    _ < √b/(16*π) * (2*π*√L*M) := mul_lt_mul_of_pos_right hs (by positivity)
    _ = √b*√L/8*M := by field_simp; norm_num
    _ ≤ M^2 := by simpa [sq] using mul_le_mul_of_nonneg_right hi hm

theorem wilson_peak {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {l : X → ℝ} {d : X → E} {T : X → E →L[ℝ] E}
    (J : Jet l d T) (y : X) {L b E₀ s : ℝ} (hl : 0 < L) (hb : 16 ≤ b)
    (trial : E₀ ≤ L*(3/20 + b*(1-(2/5)^4)))
    (vac : b*L-E₀ ≤ ‖d y‖^2)
    (diam : ∀ x, |l x-l y| ≤ 2*π*√L*‖d y‖)
    (hs : |s| < √b/(16*π)) :
    ∃ x, 0 < ‖d x‖^2 ∧ T x (d x) = s • d x := by
  have hw := width hl hb (norm_nonneg _) (trial_budget hl hb trial vac)
    (le_refl (2*π*√L*‖d y‖)) hs
  obtain ⟨x,hx,he,_⟩ := peak J y diam hw
  exact ⟨x,hx,he⟩

theorem wilson_repair {E : Type*} [AddCommGroup E] [Module ℝ E]
    {N J V : LinearMap.BilinForm ℝ E}
    (hn : N.IsSymm) (hj : J.IsSymm) (hv : V.IsSymm)
    (pos : ∀ z, 0 ≤ N z z) (cost : ∀ z, 0 ≤ J z z)
    {b L : ℝ} (hb : 16 ≤ b)
    (blocks : Blocks (V-(√b/(32*π)) • J) 4)
    {x : E} (unit : N x x = 1) (hx : V x x < 0)
    (bound : -(7*b*L)*J x x ≤ V x x) :
    ∃ z, V z z = 0 ∧ 1 ≤ N z z ∧ J z z ≤ (1+224*π*L*√b)*J x x := by
  have hp : 0 < b := by linarith
  have hr : 0 < √b/(32*π) := by positivity
  obtain ⟨z,hz,hz₁,hz₂⟩ := repair hn hj hv pos cost hr blocks hx
  refine ⟨z,hz,unit.symm.trans_le hz₁,hz₂.trans ?_⟩
  have he : 7*b*L*J x x/(√b/(32*π)) = 224*π*L*√b*J x x := by
    field_simp
    rw [sq_sqrt hp.le]
    ring
  linarith only [he,div_le_div_of_nonneg_right bound hr.le,
    show -(7*b*L)*J x x/(√b/(32*π)) = -(7*b*L*J x x/(√b/(32*π))) by ring]

theorem refinement_deficit {A : ℕ → Spectrum} {S : Spectrum} {κ : ℕ → ℝ}
    {V : ℕ → ℝ → ℝ} (R : Refinement A S)
    (h : ∀ n, Balance (A n) (8*κ n/9) (V n))
    {t : ℝ} (ht : S.cut < t) (hm : 0 < S.M t) (hk : Tendsto κ atTop atTop)
    {c : ℝ} (hc : c < 8/9) :
    ∀ᶠ n in atTop, V n t < -c*κ n*(A n).N t := by
  have hr := (square_convergence R ht).div (mean_convergence R ht) hm.ne'
  have hu := hr.div_atTop hk
  filter_upwards [hu.eventually_lt_const (show 0 < 8/9-c by linarith),
    hk.eventually (eventually_gt_atTop 0)] with n he hn
  have ha := (R.cut n).trans_lt ht
  have hd := (A n).pos ha
  have hx := (A n).moment_pos (h n).live ha
  have he' : second (A n) t < (8/9-c)*κ n*(A n).N t := by
    change second (A n) t / (A n).D t / (A n).M t / κ n < 8/9-c at he
    rw [Spectrum.M, div_div_div_cancel_right₀ hd.ne',div_lt_iff₀ hn,div_lt_iff₀ hx] at he
    exact he
  linarith only [he',(h n).split t ha]

end YMMassGap.Crossing
