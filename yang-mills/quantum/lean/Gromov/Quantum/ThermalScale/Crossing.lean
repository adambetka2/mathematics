module

public import Gromov.Quantum.ThermalScale.Integral

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open YMMassGap MeasureTheory Filter Topology Set
namespace Gromov.Quantum.ThermalScale

open Real

variable {X U : Type} [TopologicalSpace X] [TopologicalSpace U]
  [CompactSpace X] [CompactSpace U] [Nonempty X] [Nonempty U]
  {E : X → X → U → ℝ} {F G : X → X}

def Joined (E : X → X → U → ℝ) (x y : X) :=
  ∃ z u v, E x z u = 0 ∧ E y z v = 0

def Separated (E : X → X → U → ℝ) (δ : ℝ) (x y : X) :=
  ∀ z u v, δ ≤ E x z u + E y z v

theorem separation (h : Regular E) (hn : ∀ x y u, 0 ≤ E x y u)
    (hf : Continuous F) (hg : Continuous G)
    (no : ∀ x y, Joined E x y → Joined E (F x) y → Joined E (G x) y → False) :
    ∃ δ > 0, ∀ x y, Separated E δ x y ∨ Separated E δ (F x) y ∨ Separated E δ (G x) y := by
  let R (x y : X) (p : X × U × U) := E x p.1 p.2.1 + E y p.1 p.2.2
  let L (w : X × X × (X × U × U) × (X × U × U) × (X × U × U)) :=
    R w.1 w.2.1 w.2.2.1 + R (F w.1) w.2.1 w.2.2.2.1 + R (G w.1) w.2.1 w.2.2.2.2
  have hc : Continuous L := by
    unfold L R
    repeat' first | apply Continuous.add | apply h.cost
    all_goals fun_prop
  have hr (x y p) : 0 ≤ R x y p := add_nonneg (hn _ _ _) (hn _ _ _)
  have he (x y p) (e : R x y p ≤ 0) : Joined E x y := by
    unfold R at e
    have ha := hn x p.1 p.2.1
    have hb := hn y p.1 p.2.2
    exact ⟨p.1,p.2.1,p.2.2,by linarith,by linarith⟩
  have pos (w) : 0 < L w := by
    obtain ⟨x,y,a,b,c⟩ := w
    change 0 < R x y a + R (F x) y b + R (G x) y c
    have h₀ := hr x y a
    have h₁ := hr (F x) y b
    have h₂ := hr (G x) y c
    by_contra! hle
    exact no x y (he _ _ a (by linarith)) (he _ _ b (by linarith)) (he _ _ c (by linarith))
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  refine ⟨L p/3, by linarith [pos p], fun x y => ?_⟩
  unfold Separated
  by_contra! bad
  obtain ⟨⟨a,u,v,h₀⟩,⟨b,i,j,h₁⟩,⟨c,l,r,h₂⟩⟩ := bad
  have low : L p ≤ L (x,y,(a,u,v),(b,i,j),(c,l,r)) := hp (mem_univ _)
  dsimp only [L,R] at *
  linarith

variable [MeasurableSpace X] [MeasurableSpace U]
  [OpensMeasurableSpace X] [OpensMeasurableSpace U]
  {μ : Measure X} {ν : Measure U} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [μ.IsOpenPosMeasure] [ν.IsOpenPosMeasure]

omit [Nonempty X] [Nonempty U] in

theorem short_lower (h : Regular E) (hn : ∀ x y u, 0 ≤ E x y u)
    {x₀ z₀ : X} {u₀ : U} (base : E x₀ z₀ u₀ = 0) {a : ℝ} (ha : 0 < a) :
    ∃ C > 0, ∀ b : ℝ, 0 ≤ b → C * exp (-b*a)^2 ≤ short μ ν E b := by
  let f x z := ∫ u, max (1 - E x z u / a) 0 ∂ν
  have fc {Y : Type} [TopologicalSpace Y] {x z : Y → X}
      (hx : Continuous x) (hz : Continuous z) : Continuous (fun p => f (x p) (z p)) := by
    apply cp
    exact (continuous_const.sub ((h.cost (hx.comp continuous_fst) (hz.comp continuous_fst)
      continuous_snd).div_const _)).max continuous_const
  have fp : 0 < f x₀ z₀ := by
    apply cp_pos (a := u₀)
    · exact (continuous_const.sub
        ((h.cost continuous_const continuous_const continuous_id).div_const _)).max continuous_const
    · exact fun _ => le_max_right _ _
    · simp [base]
  let q (x : X) := ∫ z, (f x z)^2 ∂μ
  have qc : Continuous q := cp ((fc continuous_fst continuous_snd).pow 2)
  have qp : 0 < q x₀ :=
    cp_pos (a := z₀) ((fc continuous_const continuous_id).pow 2)
      (fun z => sq_nonneg (f x₀ z)) (pow_pos fp 2)
  refine ⟨∫ x, q x ∂μ, cp_pos qc (fun _ => integral_nonneg fun _ => sq_nonneg _) qp,
    fun b hb => ?_⟩
  let e := exp (-b*a)
  have he := exp_pos (-b*a)
  have row (x z : X) : f x z * e ≤ half ν E b x z := by
    unfold f half
    rw [← integral_mul_const]
    have cc : Continuous (fun u => E x z u) := h.cost continuous_const continuous_const continuous_id
    refine integral_mono (ci (by fun_prop)) (ci (by fun_prop)) ?_
    intro u
    dsimp only
    by_cases low : E x z u ≤ a
    · have h₁ : max (1 - E x z u / a) 0 ≤ 1 :=
        max_le (sub_le_self _ (div_nonneg (hn _ _ _) ha.le)) zero_le_one
      exact (mul_le_of_le_one_left he.le h₁).trans
        (exp_le_exp.mpr (mul_le_mul_of_nonpos_left low (by linarith)))
    · have h₁ : 1 - E x z u / a ≤ 0 := sub_nonpos.mpr ((one_le_div ha).mpr (le_of_not_ge low))
      rw [max_eq_right h₁, zero_mul]
      exact (exp_pos _).le
  rw [← integral_mul_const]
  refine integral_mono (ci (qc.mul continuous_const)) (ci (h.gram_cont continuous_const
    continuous_id continuous_id)) ?_
  intro x
  change q x * e^2 ≤ gram μ ν E b x x
  unfold q gram
  rw [← integral_mul_const]
  have cf : Continuous (fun z => f x z) := fc continuous_const continuous_id
  have ch : Continuous (fun z => half ν E b x z) := h.half_cont continuous_const continuous_const continuous_id
  refine integral_mono (ci (by fun_prop)) (ci (ch.mul ch)) ?_
  intro z
  change (f x z)^2*e^2 ≤ half ν E b x z * half ν E b x z
  rw [← mul_pow, ← sq]
  exact pow_le_pow_left₀ (mul_nonneg (integral_nonneg fun _ => le_max_right _ _) he.le) (row x z) 2

omit [Nonempty X] [μ.IsOpenPosMeasure] in
theorem integrate_three {K : X → X → ℝ} {e : ℝ} (hf : Continuous F) (hg : Continuous G)
    (mf : MeasurePreserving F μ μ) (mg : MeasurePreserving G μ μ)
    (hk : Continuous (fun p : X × X => K p.1 p.2))
    (ineq : ∀ x y, K x y ^ 2 + K (F x) y ^ 2 + K (G x) y ^ 2 ≤ 2*K x x*K y y + e) :
    3 * (∫ x, ∫ y, K x y ^ 2 ∂μ ∂μ) ≤ 2 * (∫ x, K x x ∂μ)^2 + e := by
  let f x := ∫ y, K x y ^ 2 ∂μ
  let d x := K x x
  have cf : Continuous f := cp (hk.pow 2)
  have cd : Continuous d := hk.comp (continuous_id.prodMk continuous_id)
  have row x : f x + f (F x) + f (G x) ≤ 2*d x*(∫ y, d y ∂μ) + e := by
    have hc (z : X) : Continuous (fun y => K z y ^ 2) :=
      (hk.comp (continuous_const.prodMk continuous_id)).pow 2
    have h := integral_mono (μ := μ) (ci (((hc x).add (hc (F x))).add (hc (G x))))
      (ci ((continuous_const.mul cd).add continuous_const)) (ineq x)
    simp only [Pi.add_apply,Pi.mul_apply] at h
    erw [integral_add (ci ((hc x).add (hc (F x)))) (ci (hc (G x))),
      integral_add (ci (hc x)) (ci (hc (F x))),
      integral_add (ci (continuous_const.mul cd)) (integrable_const _),
      integral_const_mul,integral_const,probReal_univ,one_smul] at h
    exact h
  have c₁ : Continuous (fun x => f (F x)) := cf.comp hf
  have c₂ : Continuous (fun x => f (G x)) := cf.comp hg
  have c₃ : Continuous (fun x => 2 * d x * (∫ y, d y ∂μ)) := by fun_prop
  have h := integral_mono (μ := μ) (ci ((cf.add c₁).add c₂)) (ci (c₃.add continuous_const)) row
  simp only [Pi.add_apply] at h
  erw [integral_add (ci (cf.add c₁)) (ci c₂), integral_add (ci cf) (ci c₁),
    integral_add (ci c₃) (integrable_const _), integral_const,probReal_univ,one_smul,
    subst_integral mf cf, subst_integral mg cf, integral_mul_const, integral_const_mul] at h
  change 3 * (∫ x, f x ∂μ) ≤ 2 * (∫ y, d y ∂μ)^2 + e
  linarith only [h]

omit [Nonempty X] in
theorem purity_bound (h : Regular E) (hf : Continuous F) (hg : Continuous G)
    (mf : MeasurePreserving F μ μ) (mg : MeasurePreserving G μ μ)
    {b δ : ℝ} (hb : 0 ≤ b)
    (df : ∀ x, gram μ ν E b (F x) (F x) = gram μ ν E b x x)
    (dg : ∀ x, gram μ ν E b (G x) (G x) = gram μ ν E b x x)
    (sep : ∀ x y, Separated E δ x y ∨ Separated E δ (F x) y ∨ Separated E δ (G x) y) :
    3 * long μ ν E b ≤ 2 * short μ ν E b ^ 2 + exp (-b*δ)^2 := by
  apply integrate_three hf hg mf mg (h.gram_cont continuous_const continuous_fst continuous_snd)
  intro x y
  have c₀ := h.cs (μ := μ) (ν := ν) b x y
  have c₁ := h.cs (μ := μ) (ν := ν) b (F x) y
  have c₂ := h.cs (μ := μ) (ν := ν) b (G x) y
  rw [df] at c₁
  rw [dg] at c₂
  have sm (a) (ha : Separated E δ a y) :
      gram μ ν E b a y ^ 2 ≤ exp (-b*δ)^2 :=
    pow_le_pow_left₀ (h.gram_pos _ _ _).le (h.decay hb _ _ ha) 2
  rcases sep x y with h₀|h₁|h₂
  · linarith only [sm _ h₀,c₁,c₂]
  · linarith only [c₀,sm _ h₁,c₂]
  · linarith only [c₀,c₁,sm _ h₂]

theorem crossing (h : Regular E) (hn : ∀ x y u, 0 ≤ E x y u)
    {x₀ z₀ : X} {u₀ : U} (base : E x₀ z₀ u₀ = 0)
    (hf : Continuous F) (hg : Continuous G)
    (mf : MeasurePreserving F μ μ) (mg : MeasurePreserving G μ μ)
    (df : ∀ b x, gram μ ν E b (F x) (F x) = gram μ ν E b x x)
    (dg : ∀ b x, gram μ ν E b (G x) (G x) = gram μ ν E b x x)
    (no : ∀ x y, Joined E x y → Joined E (F x) y → Joined E (G x) y → False)
    {q : ℝ} (low : 2/3 < q) (high : q < 1) :
    ∃ b > 0, long μ ν E b = q * short μ ν E b ^ 2 := by
  obtain ⟨δ,hd,sep⟩ := separation h hn hf hg no
  obtain ⟨C,hC,lower⟩ := short_lower (μ := μ) (ν := ν) h hn base (a := δ/4) (by positivity)
  have cq : 0 < (3*q-2)*C^2 := mul_pos (by linarith) (by positivity)
  have small : Tendsto (fun b : ℝ => exp (-b*δ)) atTop (𝓝 0) := by
    simp only [mul_comm _ δ, mul_neg]
    exact tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hd)
  obtain ⟨b,hb,hb'⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (small.eventually (gt_mem_nhds cq))).exists
  have sq : exp (-b*δ)^2 < (3*q-2) * short μ ν E b^2 := by
    have e : exp (-b*(δ/4))^2 ^ (2:ℕ) = exp (-b*δ) := by
      rw [show (2:ℕ)^2 = 4 by decide, ← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    have he := mul_lt_mul_of_pos_right hb' (exp_pos (-b*δ))
    have hc := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (lower b hb) 2)
      (show 0 ≤ 3*q-2 by linarith)
    rw [mul_pow, ← pow_mul, show (2:ℕ)*2 = 2^2 by decide, e] at hc
    linarith only [he,hc]
  let f b := long μ ν E b - q*short μ ν E b^2
  have cont : Continuous f := h.long_cont.sub (continuous_const.mul (h.short_cont.pow 2))
  have start : 0 < f 0 := by
    simp [f,long,short,gram,half]
    linarith
  have finish : f b < 0 := by
    unfold f
    linarith only [purity_bound h hf hg mf mg hb (df b) (dg b) sep,sq]
  obtain ⟨a,ha,eq⟩ := intermediate_value_Icc' hb cont.continuousOn
    (show (0:ℝ) ∈ Icc (f b) (f 0) from ⟨finish.le,start.le⟩)
  have pos : 0 < a := ha.1.lt_of_ne (by intro eq'; rw [← eq'] at eq; exact start.ne' eq)
  exact ⟨a,pos,sub_eq_zero.mp eq⟩

end Gromov.Quantum.ThermalScale
