module

public import MassGap.Infrared.Conventions
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Topology.Order.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Real Filter Topology
open scoped BigOperators
open Gromov.Physics Gromov.Physics.YangMills

namespace YMMassGap.Infrared

def freeMaxwellKernel (g k : ℝ) : ℝ := k / g ^ 2

theorem greensite_refuted_free_abelian {g : ℝ} (hg : 0 < g) :
    (∀ μ : ℝ, ¬ Tendsto (fun k : ℝ => (freeMaxwellKernel g k - μ * k ^ 2) / k ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
    (∀ c0 μ IB : ℝ, 0 < c0 →
      ¬ Tendsto (fun lam : ℝ => (c0 - μ * lam * IB) / lam) (𝓝[>] (0 : ℝ)) (𝓝 0)) := by
  have hg2 : 0 < g ^ 2 := sq_pos_of_pos hg
  constructor
  · intro μ hlim
    have heq : ∀ᶠ k in 𝓝[>] (0 : ℝ),
        (freeMaxwellKernel g k - μ * k ^ 2) / k ^ 2 = (g ^ 2)⁻¹ * k⁻¹ - μ := by
      filter_upwards [self_mem_nhdsWithin] with k hk
      have hk' : k ≠ 0 := hk.ne'
      unfold freeMaxwellKernel
      field_simp [hk', hg2.ne']
    have hlim' : Tendsto (fun k : ℝ => (g ^ 2)⁻¹ * k⁻¹ - μ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      hlim.congr' heq
    have hinv : Tendsto (fun k : ℝ => (g ^ 2)⁻¹ * k⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
      Tendsto.const_mul_atTop (inv_pos.mpr hg2) tendsto_inv_nhdsGT_zero
    have htop : Tendsto (fun k : ℝ => (g ^ 2)⁻¹ * k⁻¹ - μ) (𝓝[>] (0 : ℝ)) atTop :=
      hinv.atTop_add tendsto_const_nhds
    have hlt : ∀ᶠ k in 𝓝[>] (0 : ℝ), (g ^ 2)⁻¹ * k⁻¹ - μ < 1 :=
      hlim'.eventually (gt_mem_nhds one_pos)
    have hgt : ∀ᶠ k in 𝓝[>] (0 : ℝ), 1 < (g ^ 2)⁻¹ * k⁻¹ - μ :=
      htop.eventually (eventually_gt_atTop 1)
    obtain ⟨k, h1, h2⟩ := (hlt.and hgt).exists
    linarith
  · intro c0 μ IB hc0 hlim
    have heq : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
        (c0 - μ * lam * IB) / lam = c0 * lam⁻¹ - μ * IB := by
      filter_upwards [self_mem_nhdsWithin] with lam hlam
      field_simp [hlam.ne']
    have hlim' : Tendsto (fun lam : ℝ => c0 * lam⁻¹ - μ * IB) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      hlim.congr' heq
    have htop : Tendsto (fun lam : ℝ => c0 * lam⁻¹ - μ * IB) (𝓝[>] (0 : ℝ)) atTop :=
      (Tendsto.const_mul_atTop hc0 tendsto_inv_nhdsGT_zero).atTop_add tendsto_const_nhds
    obtain ⟨lam, h1, h2⟩ := ((hlim'.eventually (gt_mem_nhds one_pos)).and
      (htop.eventually (eventually_gt_atTop 1))).exists
    linarith

def transProj (k : Vec 3) (i j : Fin 3) : ℝ :=
  (if i = j then 1 else 0) - k i * k j / (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2)

def isoTransKernel (ω : ℝ → ℝ) (k : Vec 3) (i j : Fin 3) : ℝ :=
  transProj k i j * ω (Real.sqrt (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2))

theorem short_range_transverse_vanishes_at_zero {K : Vec 3 → Fin 3 → Fin 3 → ℝ} {ω : ℝ → ℝ}
    (hform : ∀ k : Vec 3, k ≠ 0 → ∀ i j, K k i j = isoTransKernel ω k i j)
    (hcont : ContinuousAt (fun k => K k 0 0) 0) :
    Tendsto ω (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let rayX : ℝ → Vec 3 := fun r => ![r, 0, 0]
  let rayY : ℝ → Vec 3 := fun r => ![0, r, 0]
  have hX0 : Tendsto rayX (𝓝[>] (0 : ℝ)) (𝓝 (0 : Vec 3)) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · change Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0)
      exact tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    · simp [rayX]
    · simp [rayX]
  have hY0 : Tendsto rayY (𝓝[>] (0 : ℝ)) (𝓝 (0 : Vec 3)) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simp [rayY]
    · change Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0)
      exact tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    · simp [rayY]
  have hlimX : Tendsto (fun r => K (rayX r) 0 0) (𝓝[>] (0 : ℝ)) (𝓝 (K 0 0 0)) :=
    hcont.tendsto.comp hX0
  have hlimY : Tendsto (fun r => K (rayY r) 0 0) (𝓝[>] (0 : ℝ)) (𝓝 (K 0 0 0)) :=
    hcont.tendsto.comp hY0
  have hXzero : ∀ᶠ r in 𝓝[>] (0 : ℝ), K (rayX r) 0 0 = 0 := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hne : rayX r ≠ 0 := fun h => hr.ne' (by simpa [rayX] using congrFun h 0)
    rw [hform (rayX r) hne 0 0]
    simp [isoTransKernel, transProj, rayX, ← sq, div_self (sq_pos_of_pos hr).ne']
  have hYeq : ∀ᶠ r in 𝓝[>] (0 : ℝ), K (rayY r) 0 0 = ω r := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hne : rayY r ≠ 0 := fun h => hr.ne' (by simpa [rayY] using congrFun h 1)
    rw [hform (rayY r) hne 0 0]
    simp [isoTransKernel, transProj, rayY, Real.sqrt_sq hr.le]
  have hK0 : K 0 0 0 = 0 :=
    tendsto_nhds_unique hlimX (tendsto_const_nhds.congr' (hXzero.mono fun _ h => h.symm))
  rw [hK0] at hlimY
  exact hlimY.congr' hYeq

theorem short_range_c2_forces_magnetic_kernel
    {K R : Vec 3 → Fin 3 → Fin 3 → ℝ} {a b c : ℝ}
    (hexp : ∀ k i j, K k i j =
      a * (if i = j then 1 else 0) +
      b * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) * (if i = j then 1 else 0) +
      c * (k i * k j) + R k i j)
    (htrans : ∀ k i, ∑ j : Fin 3, K k i j * k j = 0)
    (hrem : ∀ i j, Tendsto (fun r : ℝ => R ![r, 0, 0] i j / r ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    a = 0 ∧ c = -b := by
  have hline : ∀ r : ℝ, 0 < r → a + (b + c) * r ^ 2 + R ![r, 0, 0] 0 0 = 0 := by
    intro r hr
    have h0 := htrans ![r, 0, 0] 0
    simp only [Fin.sum_univ_three, hexp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, ↓reduceIte, zero_ne_one, Fin.reduceEq, mul_zero,
      add_zero, sq] at h0
    have hfac : (a + (b + c) * r ^ 2 + R ![r, 0, 0] 0 0) * r = 0 := by linarith
    exact mul_right_cancel₀ hr.ne' (by simpa [zero_mul] using hfac)
  have hR0 : Tendsto (fun r : ℝ => R ![r, 0, 0] 0 0) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hsq : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using h0.pow 2
    have hm := (hrem 0 0).mul hsq
    rw [mul_zero] at hm
    refine hm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_mul_cancel₀ _ (sq_pos_of_pos hr).ne'
  have ha : a = 0 := by
    have hlim : Tendsto (fun r : ℝ => a + (b + c) * r ^ 2 + R ![r, 0, 0] 0 0)
        (𝓝[>] (0 : ℝ)) (𝓝 a) := by
      have hsq : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).pow 2
      have h1 := ((tendsto_const_nhds (x := a)).add (hsq.const_mul (b + c))).add hR0
      simpa using h1
    have hzero : Tendsto (fun r : ℝ => a + (b + c) * r ^ 2 + R ![r, 0, 0] 0 0)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (hline r hr).symm
    exact tendsto_nhds_unique hlim hzero
  have hbc : b + c = 0 := by
    have hdiv : ∀ᶠ r in 𝓝[>] (0 : ℝ), (b + c) + R ![r, 0, 0] 0 0 / r ^ 2 = 0 := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hl := hline r hr
      rw [ha, zero_add] at hl
      have hne : r ^ 2 ≠ 0 := (sq_pos_of_pos hr).ne'
      calc (b + c) + R ![r, 0, 0] 0 0 / r ^ 2
          = ((b + c) * r ^ 2 + R ![r, 0, 0] 0 0) / r ^ 2 := by
            rw [add_div, mul_div_cancel_right₀ _ hne]
        _ = 0 / r ^ 2 := by rw [hl]
        _ = 0 := zero_div _
    have hlim : Tendsto (fun r : ℝ => (b + c) + R ![r, 0, 0] 0 0 / r ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (b + c)) := by
      simpa using (tendsto_const_nhds (x := b + c)).add (hrem 0 0)
    have hzero : Tendsto (fun r : ℝ => (b + c) + R ![r, 0, 0] 0 0 / r ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_const_nhds.congr' (hdiv.mono fun _ h => h.symm)
    exact tendsto_nhds_unique hlim hzero
  exact ⟨ha, by linarith⟩

def localDim4Density (μ2 μ3 μ4 : ℝ) (A : Fin 3 → Vec 3) (dA : Fin 3 → Fin 3 → Vec 3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    let abel : Vec 3 := fun a => dA i j a - dA j i a
    let comm : Vec 3 := su2Bracket (A i) (A j)
    (1 / 2 : ℝ) * μ2 * (abel ⬝ᵥ abel) +
    μ3 * (abel ⬝ᵥ comm) +
    (1 / 2 : ℝ) * μ4 * (comm ⬝ᵥ comm)

def localDim4GaugeVar (μ2 μ3 μ4 : ℝ) (A : Fin 3 → Vec 3) (dA : Fin 3 → Fin 3 → Vec 3)
    (dω : Fin 3 → Vec 3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    let abel : Vec 3 := fun a => dA i j a - dA j i a
    let comm : Vec 3 := su2Bracket (A i) (A j)
    let δabel : Vec 3 := fun a => su2Bracket (A j) (dω i) a - su2Bracket (A i) (dω j) a
    let δcomm : Vec 3 := fun a => su2Bracket (dω i) (A j) a + su2Bracket (A i) (dω j) a
    μ2 * (abel ⬝ᵥ δabel) + μ3 * (δabel ⬝ᵥ comm + abel ⬝ᵥ δcomm) + μ4 * (comm ⬝ᵥ δcomm)

theorem nonabelian_ward_single_mu {μ2 μ3 μ4 : ℝ}
    (hinv : ∀ A dA dω, localDim4GaugeVar μ2 μ3 μ4 A dA dω = 0) :
    μ3 = μ2 ∧ μ4 = μ2 ∧
    ∀ A dA, localDim4Density μ2 μ3 μ4 A dA =
      (1 / 2 : ℝ) * μ2 * ∑ i : Fin 3, ∑ j : Fin 3,
        (fieldStrengthVec (dA i j) (dA j i) (A i) (A j)) ⬝ᵥ
          (fieldStrengthVec (dA i j) (dA j i) (A i) (A j)) := by
  have hvar_eq : ∀ A dA dω, localDim4GaugeVar μ2 μ3 μ4 A dA dω =
      ∑ i : Fin 3, ∑ j : Fin 3,
        let abel : Vec 3 := fun a => dA i j a - dA j i a
        let comm : Vec 3 := su2Bracket (A i) (A j)
        let δabel : Vec 3 := fun a => su2Bracket (A j) (dω i) a - su2Bracket (A i) (dω j) a
        (μ2 - μ3) * (abel ⬝ᵥ δabel) + (μ3 - μ4) * (comm ⬝ᵥ δabel) := by
    intro A dA dω
    unfold localDim4GaugeVar
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [dotProduct, Fin.sum_univ_three, su2Bracket]
    ring

  have hμ3 : μ3 = μ2 := by
    let A : Fin 3 → Vec 3 := fun i => if i = 0 then eVec 0 else 0
    let dA : Fin 3 → Fin 3 → Vec 3 := fun i j => if i = 0 ∧ j = 1 then eVec 2 else 0
    let dω : Fin 3 → Vec 3 := fun i => if i = 1 then eVec 1 else 0
    have h0 := hinv A dA dω
    rw [hvar_eq] at h0
    simp only [A, dA, dω, eVec, dotProduct, su2Bracket, Fin.sum_univ_three, Fin.isValue] at h0
    norm_num at h0
    linarith

  have hμ4 : μ4 = μ2 := by
    let A : Fin 3 → Vec 3 := fun i => if i = 0 then eVec 0 else if i = 1 then eVec 1 else 0
    let dA : Fin 3 → Fin 3 → Vec 3 := fun _ _ => 0
    let dω : Fin 3 → Vec 3 := fun i => if i = 1 then eVec 1 else 0
    have h0 := hinv A dA dω
    rw [hvar_eq, hμ3] at h0
    simp only [A, dA, dω, eVec, dotProduct, su2Bracket, Fin.sum_univ_three, Fin.isValue] at h0
    norm_num at h0
    linarith
  refine ⟨hμ3, hμ4, fun A dA => ?_⟩
  rw [hμ3, hμ4]
  unfold localDim4Density fieldStrengthVec
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [dotProduct, Fin.sum_univ_three]
  ring

lemma su2_mul_val (a b : SU2) : (a * b).1 = SU2.qmul a.1 b.1 := rfl
lemma su2_inv_val (a : SU2) : (a⁻¹).1 = SU2.qconj a.1 := rfl
lemma su2_one_val : (1 : SU2).1 = SU2.qone := rfl

def su2PlaqDeriv (a : Fin 3) (Ue V : SU2) : ℝ :=
  let dir : Fin 4 → ℝ := fun k =>
    if k.val = a.val + 1 then (1 / 2 : ℝ) else 0
  (SU2.qmul (SU2.qmul Ue.1 dir) V.1) 0

theorem su2_plaq_grad_inner (Ue Vp Vq : SU2) :
    (∑ a : Fin 3, su2PlaqDeriv a Ue Vp * su2PlaqDeriv a Ue Vq) =
      (1 / 4 : ℝ) * (SU2.normTrace (Vp * Vq⁻¹) -
        SU2.normTrace (Ue * Vp) * SU2.normTrace (Ue * Vq)) := by
  have hnorm : Ue.1 0 ^ 2 + Ue.1 1 ^ 2 + Ue.1 2 ^ 2 + Ue.1 3 ^ 2 - 1 = 0 := by linarith [Ue.2]
  simp only [Fin.sum_univ_three, su2PlaqDeriv, SU2.normTrace, su2_mul_val, su2_inv_val,
    SU2.qmul, SU2.qconj, Fin.isValue]
  norm_num
  have hid :
      ((-(Ue.1 1 * (1 / 2))) * Vp.1 0 - Ue.1 0 * (1 / 2) * Vp.1 1 -
        Ue.1 3 * (1 / 2) * Vp.1 2 - -(Ue.1 2 * (1 / 2)) * Vp.1 3) *
      ((-(Ue.1 1 * (1 / 2))) * Vq.1 0 - Ue.1 0 * (1 / 2) * Vq.1 1 -
        Ue.1 3 * (1 / 2) * Vq.1 2 - -(Ue.1 2 * (1 / 2)) * Vq.1 3) +
      ((-(Ue.1 2 * (1 / 2))) * Vp.1 0 - -(Ue.1 3 * (1 / 2)) * Vp.1 1 -
        Ue.1 0 * (1 / 2) * Vp.1 2 - Ue.1 1 * (1 / 2) * Vp.1 3) *
      ((-(Ue.1 2 * (1 / 2))) * Vq.1 0 - -(Ue.1 3 * (1 / 2)) * Vq.1 1 -
        Ue.1 0 * (1 / 2) * Vq.1 2 - Ue.1 1 * (1 / 2) * Vq.1 3) +
      ((-(Ue.1 3 * (1 / 2))) * Vp.1 0 - Ue.1 2 * (1 / 2) * Vp.1 1 -
        -(Ue.1 1 * (1 / 2)) * Vp.1 2 - Ue.1 0 * (1 / 2) * Vp.1 3) *
      ((-(Ue.1 3 * (1 / 2))) * Vq.1 0 - Ue.1 2 * (1 / 2) * Vq.1 1 -
        -(Ue.1 1 * (1 / 2)) * Vq.1 2 - Ue.1 0 * (1 / 2) * Vq.1 3) -
      (1 / 4 : ℝ) * ((Vp.1 0 * Vq.1 0 - Vp.1 1 * -Vq.1 1 - Vp.1 2 * -Vq.1 2 - Vp.1 3 * -Vq.1 3) -
        (Ue.1 0 * Vp.1 0 - Ue.1 1 * Vp.1 1 - Ue.1 2 * Vp.1 2 - Ue.1 3 * Vp.1 3) *
        (Ue.1 0 * Vq.1 0 - Ue.1 1 * Vq.1 1 - Ue.1 2 * Vq.1 2 - Ue.1 3 * Vq.1 3)) =
      (1 / 4 : ℝ) * (Vp.1 0 * Vq.1 0 + Vp.1 1 * Vq.1 1 + Vp.1 2 * Vq.1 2 + Vp.1 3 * Vq.1 3) *
        (Ue.1 0 ^ 2 + Ue.1 1 ^ 2 + Ue.1 2 ^ 2 + Ue.1 3 ^ 2 - 1) := by ring
  rw [hnorm, mul_zero] at hid
  linarith

theorem su2_plaq_grad_sq (Ue Vp : SU2) :
    (∑ a : Fin 3, (su2PlaqDeriv a Ue Vp) ^ 2) =
      (1 / 4 : ℝ) * (1 - (SU2.normTrace (Ue * Vp)) ^ 2) := by
  have h := su2_plaq_grad_inner Ue Vp Vp
  simp only [mul_inv_cancel, SU2.normTrace_one, ← sq] at h
  exact h

theorem su2_strong_coupling_b2_coeff (Pjk Pj Pk : ℝ) :
    let R1 := Pj * Pk - (1 / 4 : ℝ) * Pjk
    ((1 / 4 : ℝ) * (Pjk - Pj * Pk) = (3 / 16 : ℝ) * Pjk - (1 / 4 : ℝ) * R1) ∧
    ((9 / 2 : ℝ) * ((1 / 24 : ℝ) * Pjk) - (13 / 2 : ℝ) * ((1 / 26 : ℝ) * R1) =
      (1 / 4 : ℝ) * (Pjk - Pj * Pk)) ∧
    ((1 / 24 : ℝ) * Pjk - (1 / 26 : ℝ) * R1 = (2 / 39 : ℝ) * Pjk - (1 / 26 : ℝ) * (Pj * Pk)) ∧
    (-(2 / 9 : ℝ) * ((1 / 4 : ℝ) - 4 * (5 / 39 : ℝ) - 16 * (1 / 78 : ℝ)) = 73 / 702) := by
  dsimp only
  refine ⟨by ring, by ring, by ring, by norm_num⟩

theorem su2_strong_coupling_b2_dispersion (k : ℝ) :
    let coplanarPar := (2 / 39 : ℝ) * (-(2 + 2 * Real.cos k)) - (1 / 26 : ℝ) * (-2);
    let coplanarPerp := (2 / 39 : ℝ) * (-4) - (1 / 26 : ℝ) * (-2);
    let perpPair := (2 / 39 : ℝ) * (-1) - (1 / 26 : ℝ) * (-1);
    (-2 / 9 : ℝ) * ((1 / 4 : ℝ) + 2 * coplanarPar + 2 * coplanarPerp + 16 * perpPair) =
      (73 / 702 : ℝ) - (16 / 351 : ℝ) * (1 - Real.cos k) := by
  dsimp only
  ring

def su2Link1 (α : ℝ) : SU2 :=
  ⟨![Real.cos (α / 2), Real.sin (α / 2), 0, 0], by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact Real.cos_sq_add_sin_sq (α / 2)⟩

def su2Link2 (α : ℝ) : SU2 :=
  ⟨![Real.cos (α / 2), 0, Real.sin (α / 2), 0], by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact Real.cos_sq_add_sin_sq (α / 2)⟩

theorem greensite_fixed_amplitude_fails (α : ℝ) :
    1 - SU2.normTrace (su2Link1 α * su2Link2 α * (su2Link1 α)⁻¹ * (su2Link2 α)⁻¹) =
      2 * (Real.sin (α / 2)) ^ 4 ∧
    (0 < α →
      1 - SU2.normTrace (su2Link1 α * su2Link2 α * (su2Link1 α)⁻¹ * (su2Link2 α)⁻¹) <
        α ^ 4 / 8) := by
  have hcs : Real.cos (α / 2) ^ 2 + Real.sin (α / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (α / 2)
  have hexact :
      1 - SU2.normTrace (su2Link1 α * su2Link2 α * (su2Link1 α)⁻¹ * (su2Link2 α)⁻¹) =
        2 * (Real.sin (α / 2)) ^ 4 := by
    simp only [SU2.normTrace, su2_mul_val, su2_inv_val, SU2.qmul, SU2.qconj,
      su2Link1, su2Link2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h4 : (Real.cos (α / 2) ^ 2 + Real.sin (α / 2) ^ 2) ^ 2 = 1 := by rw [hcs, one_pow]
    nlinarith [h4]
  refine ⟨hexact, fun hα => ?_⟩
  rw [hexact]
  have hpos : 0 < α / 2 := half_pos hα
  have hneg_lt : -(α / 2) < Real.sin (α / 2) := by
    rcases le_or_gt (α / 2) Real.pi with hpi | hpi
    · have hnn := Real.sin_nonneg_of_nonneg_of_le_pi hpos.le hpi
      linarith
    · have hge := Real.neg_one_le_sin (α / 2)
      linarith [Real.two_le_pi]
  have hsin : |Real.sin (α / 2)| < α / 2 := abs_lt.mpr ⟨hneg_lt, Real.sin_lt hpos⟩
  have hsq : Real.sin (α / 2) ^ 2 < (α / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (α / 2))]
    exact sq_lt_sq' (by linarith [abs_nonneg (Real.sin (α / 2))]) hsin
  have h4 : Real.sin (α / 2) ^ 4 < (α / 2) ^ 4 := by
    have hnn : 0 ≤ Real.sin (α / 2) ^ 2 := sq_nonneg _
    nlinarith
  linarith

end YMMassGap.Infrared
