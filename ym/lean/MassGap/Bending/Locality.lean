module

public import MassGap.Bending.Charge

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Metric Set Filter Topology
namespace YMMassGap.Bending.Slit

variable {R A γ : ℝ} {N : ℕ} {f g : ℂ → ℂ} {u : ℂ}

theorem imag (R : ℝ) (u : ℂ) :
    (Z R u).im = 2*R*(1-‖u‖^2)*u.re/‖den u‖^2 := by
  rw [Z,Complex.I_mul_im,Complex.div_re,Complex.sq_norm,Complex.sq_norm]
  simp only [den,sub_re,sub_im,one_re,one_im,pow_two,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofNat,Complex.im_ofNat,normSq_apply]
  ring

theorem signs (hR : 0 < R) (hu : ‖u‖ ≤ 1) :
    (u.re ≤ 0 → Z R u ∈ Glue.lower) ∧ (0 ≤ u.re → Z R u ∈ Glue.upper) := by
  have hh := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg u) hu (n:=2))
  have hz : 0 ≤ 2*R*(1-‖u‖^2) := by positivity
  simp only [Glue.lower,Glue.upper,mem_ofPred_eq,imag]
  exact ⟨fun h => div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hz h)
    (sq_nonneg _),fun h => div_nonneg (mul_nonneg hz h) (sq_nonneg _)⟩

theorem mid (hR : 0 < R) (hr : u.re = 0) : ‖Z R u‖ ≤ R := by
  have he : den u = ((1+‖u‖^2:ℝ):ℂ) := by
    rw [Complex.sq_norm]
    apply Complex.ext <;> simp [den,pow_two,hr,Complex.normSq_apply]
  rw [Z,he,norm_mul,norm_I,one_mul,norm_div,norm_mul,norm_mul,Complex.norm_ofNat,
    norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hR,abs_of_pos (by positivity),
    div_le_iff₀ (by positivity)]
  linarith only [mul_nonneg hR.le (sq_nonneg (1-‖u‖))]

structure Pair (f g : ℂ → ℂ) (R γ A : ℝ) (N : ℕ) : Prop where
  size : 0 ≤ A
  lo : DifferentiableOn ℂ f Glue.lower
  hi : DifferentiableOn ℂ g Glue.upper
  commute : ∀ z : ℂ, z.im = 0 → ‖z‖ < R+1 → f z = g z
  below : ∀ z ∈ Glue.lower, ‖f z‖ ≤ A*(1+‖z‖)^N*Real.exp (-γ*|z.im|)
  above : ∀ z ∈ Glue.upper, ‖g z‖ ≤ A*(1+‖z‖)^N*Real.exp (-γ*|z.im|)

def seam (R : ℝ) (f g : ℂ → ℂ) (u : ℂ) :=
  if u.re ≤ 0 then f (Z R u) else g (Z R u)

theorem dz (R : ℝ) (hd : den u ≠ 0) : DifferentiableAt ℂ (Z R) u := by
  unfold Z den
  unfold den at hd
  fun_prop (disch:=assumption)

theorem on_disk (hR : 0 < R) (hu : ‖u‖ < 1) :
    seam R f g u = Glue.join f g (Z R u) := by
  have hh := signs hR hu.le
  unfold seam Glue.join
  by_cases h : u.re ≤ 0
  · rw [ite_eq_left h,ite_eq_left (show (Z R u).im ≤ 0 from hh.1 h)]
  have he : 0 < (Z R u).im := by
    rw [imag]
    have hn := norm_pos_iff.mpr (den_in hu)
    have hv : 0 < u.re := lt_of_not_ge h
    have hg : 0 < 1-‖u‖^2 := by nlinarith [norm_nonneg u]
    positivity
  rw [ite_eq_right h,ite_eq_right he.not_ge]

theorem inside (h : Pair f g R γ A N) (hR : 0 < R) (hu : ‖u‖ < 1) :
    DifferentiableAt ℂ (seam R f g) u := by
  have he : (seam R f g) =ᶠ[𝓝 u] Glue.join f g ∘ Z R := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hu)] with x hx using
      on_disk hR hx
  refine DifferentiableAt.congr_of_eventuallyEq
    ((Glue.across h.lo h.hi ?_).comp u (dz R (den_in hu))) he
  by_cases hx : (Z R u).im = 0
  · have hh : u.re = 0 := by
      rw [imag,div_eq_zero_iff] at hx
      have hn := norm_pos_iff.mpr (den_in hu)
      have hg : 0 < 1-‖u‖^2 := by nlinarith [norm_nonneg u]
      exact (mul_eq_zero.mp (hx.resolve_right (by positivity))).resolve_left (by positivity)
    have hp : ‖Z R u‖ < R+1 := by linarith only [mid hR hh]
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hp)] with x hv
      using fun hy => h.commute _ hy hv
  · filter_upwards [continuous_im.continuousAt.eventually_ne hx] with x hv
      using fun hy => (hv hy).elim

theorem cuts (h : Pair f g R γ A N) (hR : 0 < R) (hu : ‖u‖ ≤ 1) (hd : den u ≠ 0) :
    ContinuousWithinAt (seam R f g) (closedBall 0 1) u := by
  let L : Set ℂ := closedBall 0 1 ∩ {v | v.re ≤ 0}
  let U : Set ℂ := closedBall 0 1 ∩ {v | 0 ≤ v.re}
  have hc := (dz R hd).continuousAt
  have ha : ∀ v, v ∈ U → seam R f g v = g (Z R v) := by
    intro v hv
    have hh := hv.2
    unfold seam
    split
    next hx =>
      have he := le_antisymm hx hh
      refine h.commute _ (by rw [imag,he];ring) ?_
      linarith only [mid hR he]
    next => rfl
  have hl (hx : u.re ≤ 0) : ContinuousWithinAt (seam R f g) L u :=
    ((h.lo _ ((signs hR hu).1 hx)).continuousWithinAt.comp hc.continuousWithinAt
      (show MapsTo (Z R) L Glue.lower from fun v hv =>
        (signs hR (mem_closedBall_zero_iff.mp hv.1)).1 hv.2)).congr
        (fun v hv => ite_eq_left (show v.re ≤ 0 from hv.2)) (ite_eq_left hx)
  have hg (hx : 0 ≤ u.re) : ContinuousWithinAt (seam R f g) U u :=
    ((h.hi _ ((signs hR hu).2 hx)).continuousWithinAt.comp hc.continuousWithinAt
      (show MapsTo (Z R) U Glue.upper from fun v hv =>
        (signs hR (mem_closedBall_zero_iff.mp hv.1)).2 hv.2)).congr ha
        (ha u ⟨mem_closedBall_zero_iff.mpr hu,hx⟩)
  rcases lt_trichotomy u.re 0 with hx|hx|hx
  · apply (hl hx.le).mono_of_mem_nhdsWithin
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (continuous_re.continuousAt.eventually (ge_mem_nhds hx)))
  · refine ((hl hx.le).union (hg hx.ge)).mono ?_
    intro v hv
    exact (le_total v.re 0).imp (fun h => ⟨hv,h⟩) (fun h => ⟨hv,h⟩)
  · apply (hg hx.le).mono_of_mem_nhdsWithin
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (continuous_re.continuousAt.eventually (le_mem_nhds hx)))

theorem penalty (hR : 0 < R) (hu : ‖u‖ ≤ 1) (hd : den u ≠ 0) :
    (1+‖Z R u‖)*‖den u‖ ≤ 2+2*R := by
  rw [add_mul,one_mul,Z,norm_mul,norm_I,one_mul,norm_div,
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hd),norm_mul,norm_mul,Complex.norm_ofNat,
    norm_real,Real.norm_eq_abs,abs_of_pos hR]
  linarith only [den_bound hu,mul_le_mul_of_nonneg_left hu hR.le]

theorem glue (h : Pair f g R γ A N) (hR : 0 < R) :
    Glued (seam R f g) R γ (A*(2+2*R)^N) N := by
  have ha := h.size
  refine ⟨by positivity,fun _ hu => inside h hR hu,fun _ hu hd => cuts h hR hu hd,?_⟩
  intro u hu hd
  have hb : ‖seam R f g u‖ ≤ A*(1+‖Z R u‖)^N*Real.exp (-γ*|(Z R u).im|) := by
    unfold seam
    split
    next hx => exact h.below _ ((signs hR hu).1 hx)
    next hx => exact h.above _ ((signs hR hu).2 (le_of_not_ge hx))
  refine (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ ‖den u‖^N)).trans ?_
  have hw := pow_le_pow_left₀ (by positivity) (penalty hR hu hd) N
  rw [mul_pow] at hw
  linarith only [mul_le_mul_of_nonneg_right hw (show 0 ≤ A*Real.exp (-γ*|(Z R u).im|) by positivity)]

theorem spacelike (h : Pair f g R γ A N) (hR : 1 ≤ R) {s : ℝ} (hs : 0 ≤ s)
    (hg : 0 ≤ γ) :
    ‖f (-I*s)‖ ≤ (2*(A*(2+2*R)^N)*(1+s)^(N+1))*Real.exp (-γ*radius R s) := by
  have hp : 0 < R := by linarith
  have he := ray_bound hR hs hg (glue h hp)
  have hu : (ray R s : ℂ).re ≤ 0 := by
    rw [ofReal_re]
    unfold ray radius
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  rwa [seam,ite_eq_left hu,(point hp hs).2.2.1] at he

end YMMassGap.Bending.Slit
