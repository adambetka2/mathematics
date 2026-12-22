module

public import MassGap.PlaquetteDecay.AnisotropyComb
public import MassGap.PlaquetteDecay.SpectralMeasure

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped BigOperators RealInnerProductSpace Classical
open Filter MeasureTheory Topology YMMassGap.Excitation

namespace YMMassGap.PlaquetteDecay

private lemma finset_abs_prod_le_pow {ι : Type*} (s : Finset ι) (f : ι → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ i ∈ s, |f i| ≤ B) : |∏ i ∈ s, f i| ≤ B ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, abs_mul, Finset.card_insert_of_notMem ha, pow_succ']
    exact mul_le_mul (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)) (abs_nonneg _) hB

def c0 (β : ℝ) : ℝ :=
  ∫ g : SU2, Real.exp (β * SU2.normTrace g) ∂su2Haar

private lemma integral_su2Haar_normTrace_zero :
    ∫ g : SU2, SU2.normTrace g ∂su2Haar = 0 := by
  have h := integral_su2Haar_mul_left SU2.negOne (fun g => SU2.normTrace g)
  have hfun : (fun g : SU2 => SU2.normTrace (SU2.negOne * g)) = fun g => -SU2.normTrace g := by
    funext g; exact SU2.normTrace_negOne_mul g
  rw [hfun, integral_neg] at h
  linarith

private lemma integrable_exp_mul_normTrace (β : ℝ) :
    Integrable (fun g : SU2 => Real.exp (β * SU2.normTrace g)) su2Haar :=
  (Real.continuous_exp.comp (continuous_const.mul SU2.continuous_normTrace)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma integrable_normTrace : Integrable SU2.normTrace su2Haar :=
  SU2.continuous_normTrace.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma one_le_c0 (β : ℝ) : 1 ≤ c0 β := by
  unfold c0
  have hint1 : Integrable (fun g : SU2 => 1 + β * SU2.normTrace g) su2Haar :=
    (integrable_const 1).add (integrable_normTrace.const_mul β)
  have hle : ∫ g : SU2, (1 + β * SU2.normTrace g) ∂su2Haar ≤
      ∫ g : SU2, Real.exp (β * SU2.normTrace g) ∂su2Haar :=
    integral_mono hint1 (integrable_exp_mul_normTrace β) fun g => by
      linarith [Real.add_one_le_exp (β * SU2.normTrace g)]
  have hval : ∫ g : SU2, (1 + β * SU2.normTrace g) ∂su2Haar = 1 := by
    rw [integral_add (integrable_const 1) (integrable_normTrace.const_mul β),
      integral_const_mul, integral_su2Haar_normTrace_zero]
    simp [integral_const]
  linarith

lemma c0_pos (β : ℝ) : 0 < c0 β := lt_of_lt_of_le zero_lt_one (one_le_c0 β)

lemma c0_le_exp {β : ℝ} (hβ : 0 ≤ β) : c0 β ≤ Real.exp β := by
  unfold c0
  have hle : ∫ g : SU2, Real.exp (β * SU2.normTrace g) ∂su2Haar ≤
      ∫ _g : SU2, Real.exp β ∂su2Haar :=
    integral_mono (integrable_exp_mul_normTrace β) (integrable_const _) fun g => by
      refine Real.exp_le_exp.mpr ?_
      have h1 : SU2.normTrace g ≤ 1 := (abs_le.mp (SU2.abs_normTrace_le_one g)).2
      nlinarith
  simpa [integral_const] using hle

private lemma abs_exp_sub_one_add_le_sq {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x)| ≤ x ^ 2 := by
  have h := Real.exp_bound hx (n := 2) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 2, x ^ m / (m.factorial : ℝ) = 1 + x := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at h
  have hcoeff : ((Nat.succ 2 : ℕ) : ℝ) / ((Nat.factorial 2 : ℕ) * (2 : ℕ) : ℝ) ≤ 1 := by
    norm_num [Nat.factorial]
  calc
    |Real.exp x - (1 + x)|
        ≤ |x| ^ 2 * (((Nat.succ 2 : ℕ) : ℝ) / ((Nat.factorial 2 : ℕ) * (2 : ℕ) : ℝ)) := h
    _ ≤ |x| ^ 2 * 1 := mul_le_mul_of_nonneg_left hcoeff (by positivity)
    _ = x ^ 2 := by rw [mul_one, sq_abs]

lemma c0_sub_one_le_sq {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) : c0 β - 1 ≤ β ^ 2 := by
  unfold c0
  have hint_lin : Integrable (fun g : SU2 => 1 + β * SU2.normTrace g) su2Haar :=
    (integrable_const 1).add (integrable_normTrace.const_mul β)
  have hle : ∫ g : SU2, Real.exp (β * SU2.normTrace g) ∂su2Haar ≤
      ∫ g : SU2, (1 + β * SU2.normTrace g + β ^ 2) ∂su2Haar := by
    refine integral_mono (integrable_exp_mul_normTrace β) (hint_lin.add (integrable_const _)) fun g => ?_
    have hxb : |β * SU2.normTrace g| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hβ0]
      calc β * |SU2.normTrace g| ≤ 1 * 1 :=
            mul_le_mul hβ1 (SU2.abs_normTrace_le_one g) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have h1 := (abs_le.mp (abs_exp_sub_one_add_le_sq hxb)).2
    have hsq : (β * SU2.normTrace g) ^ 2 ≤ β ^ 2 := by
      rw [mul_pow]
      have hnt : (SU2.normTrace g) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [SU2.abs_normTrace_le_one g, abs_nonneg (SU2.normTrace g)]
      nlinarith [sq_nonneg β]
    linarith
  have hval : ∫ g : SU2, (1 + β * SU2.normTrace g + β ^ 2) ∂su2Haar = 1 + β ^ 2 := by
    rw [integral_add hint_lin (integrable_const _),
      integral_add (integrable_const 1) (integrable_normTrace.const_mul β),
      integral_const_mul, integral_su2Haar_normTrace_zero]
    simp [integral_const]
  linarith

def phiPlaq (K : ℕ) (β : ℝ) (q : CubePlaq K) (W : CubeLink K → SU2) : ℝ :=
  (c0 β)⁻¹ * Real.exp (β * cubePlaqVal K q W) - 1

lemma measurable_phiPlaq (K : ℕ) (β : ℝ) (q : CubePlaq K) : Measurable (phiPlaq K β q) :=
  (measurable_const.mul (Real.continuous_exp.measurable.comp
    (measurable_const.mul (measurable_cubePlaqVal K q)))).sub measurable_const

lemma one_add_phiPlaq (K : ℕ) (β : ℝ) (q : CubePlaq K) (W : CubeLink K → SU2) :
    1 + phiPlaq K β q W = (c0 β)⁻¹ * Real.exp (β * cubePlaqVal K q W) := by
  unfold phiPlaq; ring

lemma abs_phiPlaq_le {K : ℕ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 2)
    (q : CubePlaq K) (W : CubeLink K → SU2) :
    |phiPlaq K β q W| ≤ 2 * β := by
  have hc1 : 1 ≤ c0 β := one_le_c0 β
  have hcpos : 0 < c0 β := c0_pos β
  have hfac : phiPlaq K β q W = (c0 β)⁻¹ * (Real.exp (β * cubePlaqVal K q W) - c0 β) := by
    unfold phiPlaq; field_simp [hcpos.ne']
  rw [hfac, abs_mul, abs_of_pos (inv_pos.mpr hcpos)]
  have hinv_le : (c0 β)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
  have hdiff : |Real.exp (β * cubePlaqVal K q W) - c0 β| ≤ 2 * β := by
    have hP := abs_le.mp (abs_cubePlaqVal_le_one K q W)
    have hexp_hi : Real.exp (β * cubePlaqVal K q W) ≤ Real.exp β :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hexp_lo : Real.exp (-β) ≤ Real.exp (β * cubePlaqVal K q W) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hβ_le1 : |β| ≤ 1 := by rw [abs_of_nonneg hβ0]; linarith
    have hexp_b : Real.exp β ≤ 1 + β + β ^ 2 := by
      have h := (abs_le.mp (abs_exp_sub_one_add_le_sq hβ_le1)).2; linarith
    have hexp_nb : 1 - β ≤ Real.exp (-β) := by linarith [Real.add_one_le_exp (-β)]
    have hc_sq : c0 β - 1 ≤ β ^ 2 := c0_sub_one_le_sq hβ0 (by linarith)
    rw [abs_le]
    constructor <;> nlinarith
  calc (c0 β)⁻¹ * |Real.exp (β * cubePlaqVal K q W) - c0 β|
      ≤ 1 * (2 * β) := mul_le_mul hinv_le hdiff (abs_nonneg _) zero_le_one
    _ = 2 * β := one_mul _

lemma cubePlaqVal_update_classify {K : ℕ} {q : CubePlaq K} (hq : q ∈ cubePlaqSet K)
    (e : CubeLink K) (W : CubeLink K → SU2) :
    ((cubeToZ4 K e.1, e.2) ∉ cubePlaqLinks K q →
      ∀ u : SU2, cubePlaqVal K q (Function.update W e u) = cubePlaqVal K q W) ∧
    ((cubeToZ4 K e.1, e.2) ∈ cubePlaqLinks K q →
      ∃ (s : Bool) (A : SU2), ∀ u : SU2,
        cubePlaqVal K q (Function.update W e u) = SU2.normTrace ((if s then u else u⁻¹) * A)) := by
  have hp : q.2.1 < q.2.2 := (mem_plaqPairs4_iff q.2).mp (Finset.mem_filter.mp hq).2.1
  have hne_dir : q.2.1 ≠ q.2.2 := ne_of_lt hp
  let ez : LinkZ4 := (cubeToZ4 K e.1, e.2)
  have hupd_ext : ∀ (u : SU2) (l : LinkZ4),
      extendCubeConfig K (Function.update W e u) l =
        if l = ez then u else extendCubeConfig K W l := fun u l => by
    by_cases hl : l = ez
    · subst hl
      have hnorm := siteZ4Norm_cubeToZ4_le K e.1
      simp only [extendCubeConfig, ez, hnorm, ↓reduceDIte, z4ToCube_cubeToZ4, Function.update_self,
        ↓reduceIte]
    · simp only [hl, ↓reduceIte]
      by_cases hn : siteZ4Norm l.1 ≤ K
      · simp only [extendCubeConfig, hn, ↓reduceDIte]
        have hne_c : (z4ToCube K l.1 hn, l.2) ≠ e := by
          intro heq; apply hl
          have h1 : z4ToCube K l.1 hn = e.1 := congrArg Prod.fst heq
          have h2 : l.2 = e.2 := by simpa using congrArg Prod.snd heq
          exact Prod.ext (by rw [← cubeToZ4_z4ToCube K l.1 hn, h1]) h2
        simp [Function.update, hne_c]
      · simp only [extendCubeConfig, hn, ↓reduceDIte]
  let z := cubeToZ4 K q.1
  let μ := q.2.1
  let ν := q.2.2
  let l1 : LinkZ4 := (z, μ)
  let l2 : LinkZ4 := (stepSiteZ4 z μ, ν)
  let l3 : LinkZ4 := (stepSiteZ4 z ν, μ)
  let l4 : LinkZ4 := (z, ν)
  have h12 : l1 ≠ l2 := fun h => hne_dir (by simpa [l1, l2] using congrArg Prod.snd h)
  have h13 : l1 ≠ l3 := fun h =>
    (stepSiteZ4_ne_self z ν).symm (by simpa [l1, l3] using congrArg Prod.fst h)
  have h14 : l1 ≠ l4 := fun h => hne_dir (by simpa [l1, l4] using congrArg Prod.snd h)
  have h23 : l2 ≠ l3 := fun h => hne_dir.symm (by simpa [l2, l3] using congrArg Prod.snd h)
  have h24 : l2 ≠ l4 := fun h =>
    stepSiteZ4_ne_self z μ (by simpa [l2, l4] using congrArg Prod.fst h)
  have h34 : l3 ≠ l4 := fun h => hne_dir (by simpa [l3, l4] using congrArg Prod.snd h)
  let hU := extendCubeConfig K W
  have hval : ∀ u : SU2, cubePlaqVal K q (Function.update W e u) =
      SU2.normTrace
        ((if l1 = ez then u else hU l1) * (if l2 = ez then u else hU l2) *
         (if l3 = ez then u else hU l3)⁻¹ * (if l4 = ez then u else hU l4)⁻¹) := fun u => by
    unfold cubePlaqVal plaquetteHolZ4
    simp only [hupd_ext u, l1, l2, l3, l4, z, μ, ν, hU]
  constructor
  · intro hnot u
    change ez ∉ cubePlaqLinks K q at hnot
    have h1 : l1 ≠ ez := fun h => hnot (by rw [← h]; unfold cubePlaqLinks plaqLinksZ4; simp [l1, z, μ])
    have h2 : l2 ≠ ez := fun h => hnot (by rw [← h]; unfold cubePlaqLinks plaqLinksZ4; simp [l2, z, μ, ν])
    have h3 : l3 ≠ ez := fun h => hnot (by rw [← h]; unfold cubePlaqLinks plaqLinksZ4; simp [l3, z, μ, ν])
    have h4 : l4 ≠ ez := fun h => hnot (by rw [← h]; unfold cubePlaqLinks plaqLinksZ4; simp [l4, z, ν])
    rw [hval u]
    simp only [h1, h2, h3, h4, ↓reduceIte]
    rfl
  · intro hmem
    change ez ∈ ({l1, l2, l3, l4} : Finset LinkZ4) at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2 | h3 | h4
    · refine ⟨true, hU l2 * (hU l3)⁻¹ * (hU l4)⁻¹, fun u => ?_⟩
      rw [hval u]
      have ha : l1 = ez := h1.symm
      have hb : l2 ≠ ez := ha ▸ h12.symm
      have hc : l3 ≠ ez := ha ▸ h13.symm
      have hd : l4 ≠ ez := ha ▸ h14.symm
      simp only [ha, hb, hc, hd, ↓reduceIte]
      congr 1; group
    · refine ⟨true, (hU l3)⁻¹ * (hU l4)⁻¹ * hU l1, fun u => ?_⟩
      rw [hval u]
      have hb : l2 = ez := h2.symm
      have ha : l1 ≠ ez := hb ▸ h12
      have hc : l3 ≠ ez := hb ▸ h23.symm
      have hd : l4 ≠ ez := hb ▸ h24.symm
      simp only [ha, hb, hc, hd, ↓reduceIte]
      have heq : hU l1 * u * (hU l3)⁻¹ * (hU l4)⁻¹ = hU l1 * (u * ((hU l3)⁻¹ * (hU l4)⁻¹)) := by group
      rw [heq, SU2.normTrace_mul_comm]
      congr 1; group
    · refine ⟨false, (hU l4)⁻¹ * hU l1 * hU l2, fun u => ?_⟩
      rw [hval u]
      have hc : l3 = ez := h3.symm
      have ha : l1 ≠ ez := hc ▸ h13
      have hb : l2 ≠ ez := hc ▸ h23
      have hd : l4 ≠ ez := hc ▸ h34.symm
      simp only [ha, hb, hc, hd, ↓reduceIte, Bool.false_eq_true]
      have heq : hU l1 * hU l2 * u⁻¹ * (hU l4)⁻¹ = (hU l1 * hU l2) * (u⁻¹ * (hU l4)⁻¹) := by group
      rw [heq, SU2.normTrace_mul_comm]
      congr 1; group
    · refine ⟨false, hU l1 * hU l2 * (hU l3)⁻¹, fun u => ?_⟩
      rw [hval u]
      have hd : l4 = ez := h4.symm
      have ha : l1 ≠ ez := hd ▸ h14
      have hb : l2 ≠ ez := hd ▸ h24
      have hc : l3 ≠ ez := hd ▸ h34
      simp only [ha, hb, hc, hd, ↓reduceIte, Bool.false_eq_true]
      rw [SU2.normTrace_mul_comm]

theorem integral_su2Haar_phiPlaq_single_link {K : ℕ} (β : ℝ) {q : CubePlaq K}
    (hq : q ∈ cubePlaqSet K) (e : CubeLink K)
    (he : (cubeToZ4 K e.1, e.2) ∈ cubePlaqLinks K q) (W : CubeLink K → SU2) :
    ∫ u : SU2, phiPlaq K β q (Function.update W e u) ∂su2Haar = 0 := by
  obtain ⟨s, A, hsA⟩ := (cubePlaqVal_update_classify hq e W).2 he
  have hfun : (fun u : SU2 => phiPlaq K β q (Function.update W e u)) =
      fun u => (c0 β)⁻¹ * Real.exp (β * SU2.normTrace ((if s then u else u⁻¹) * A)) - 1 := by
    funext u; simp only [phiPlaq, hsA u]
  have hcont_mul : Continuous (fun u : SU2 => (if s then u else u⁻¹) * A) := by
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact continuous_inv.mul continuous_const
    · simp only [↓reduceIte]
      exact continuous_id.mul continuous_const
  have hint1 : Integrable (fun u : SU2 => (c0 β)⁻¹ * Real.exp (β * SU2.normTrace ((if s then u else u⁻¹) * A)))
      su2Haar :=
    ((Real.continuous_exp.comp (continuous_const.mul
      (SU2.continuous_normTrace.comp hcont_mul))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _
  rw [hfun, integral_sub hint1 (integrable_const 1), integral_const_mul]
  have hint_eq : ∫ u : SU2, Real.exp (β * SU2.normTrace ((if s then u else u⁻¹) * A)) ∂su2Haar =
      c0 β := by
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hinv := measurePreserving_su2Haar_inv.integral_comp'
        (g := fun u : SU2 => Real.exp (β * SU2.normTrace (u * A)))
      change (∫ u : SU2, Real.exp (β * SU2.normTrace (u⁻¹ * A)) ∂su2Haar) = c0 β
      rw [show (fun u : SU2 => Real.exp (β * SU2.normTrace (u⁻¹ * A))) =
          fun u => (fun v : SU2 => Real.exp (β * SU2.normTrace (v * A))) (su2InvEquiv u) from rfl,
        hinv, integral_su2Haar_mul_right A (fun u => Real.exp (β * SU2.normTrace u))]
      rfl
    · simp only [↓reduceIte]
      rw [integral_su2Haar_mul_right A (fun u => Real.exp (β * SU2.normTrace u))]
      rfl
  rw [hint_eq, inv_mul_cancel₀ (c0_pos β).ne']
  simp [integral_const]

theorem integral_phiPlaq_prod_eq_zero_of_unique_link {K : ℕ} (β : ℝ)
    {A : Finset (CubePlaq K)} (hA : A ⊆ cubePlaqSet K)
    {q : CubePlaq K} (hq : q ∈ A) {ez : LinkZ4}
    (hez_q : ez ∈ cubePlaqLinks K q)
    (hez_only : ∀ r ∈ A, r ≠ q → ez ∉ cubePlaqLinks K r)
    {G : (CubeLink K → SU2) → ℝ} (hGm : Measurable G) {MG : ℝ} (hGb : ∀ W, |G W| ≤ MG)
    (hG_indep : ∀ (W : CubeLink K → SU2) (u : SU2) (hnorm : siteZ4Norm ez.1 ≤ K),
      G (Function.update W (z4ToCube K ez.1 hnorm, ez.2) u) = G W) :
    ∫ W : CubeLink K → SU2, G W * (∏ r ∈ A, phiPlaq K β r W) ∂piHaar (CubeLink K) = 0 := by
  have hnorm : siteZ4Norm ez.1 ≤ K := siteZ4Norm_le_of_mem_plaqLinksZ4 (hA hq) hez_q
  let e : CubeLink K := (z4ToCube K ez.1 hnorm, ez.2)
  have he_eq : (cubeToZ4 K e.1, e.2) = ez := by
    rcases ez with ⟨z, μ⟩; exact Prod.ext (cubeToZ4_z4ToCube K z hnorm) rfl
  have hprod_m : Measurable (fun W : CubeLink K → SU2 => G W * ∏ r ∈ A, phiPlaq K β r W) :=
    hGm.mul (Finset.measurable_prod _ fun r _ => measurable_phiPlaq K β r)
  let Bphi : ℝ := (c0 β)⁻¹ * Real.exp |β| + 1
  have hphi_bd : ∀ r W, |phiPlaq K β r W| ≤ Bphi := fun r W => by
    unfold phiPlaq
    have h1 : |(c0 β)⁻¹ * Real.exp (β * cubePlaqVal K r W)| ≤ (c0 β)⁻¹ * Real.exp |β| := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr (c0_pos β)), abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (inv_nonneg.mpr (c0_pos β).le)
      have hnt := abs_cubePlaqVal_le_one K r W
      calc β * cubePlaqVal K r W ≤ |β * cubePlaqVal K r W| := le_abs_self _
        _ = |β| * |cubePlaqVal K r W| := abs_mul _ _
        _ ≤ |β| * 1 := mul_le_mul_of_nonneg_left hnt (abs_nonneg _)
        _ = |β| := mul_one _
    have htri := abs_sub ((c0 β)⁻¹ * Real.exp (β * cubePlaqVal K r W)) 1
    simp only [abs_one] at htri
    linarith
  have hBphi_nn : 0 ≤ Bphi := by
    dsimp only [Bphi]; have := (c0_pos β).le; positivity
  have hMG_nn : 0 ≤ max MG 0 := le_max_right _ _
  have htot_bd : ∀ W, |G W * ∏ r ∈ A, phiPlaq K β r W| ≤ max MG 0 * Bphi ^ A.card := fun W => by
    rw [abs_mul]
    exact mul_le_mul ((hGb W).trans (le_max_left _ _))
      (finset_abs_prod_le_pow A (fun r => phiPlaq K β r W) hBphi_nn (fun r _ => hphi_bd r W))
      (abs_nonneg _) hMG_nn
  rw [integral_piHaar_single_link e _ hprod_m htot_bd]
  have hzero : ∀ W : CubeLink K → SU2,
      ∫ u : SU2, (G (Function.update W e u) * ∏ r ∈ A, phiPlaq K β r (Function.update W e u)) ∂su2Haar = 0 := by
    intro W
    have hrew : (fun u : SU2 => G (Function.update W e u) * ∏ r ∈ A, phiPlaq K β r (Function.update W e u)) =
        fun u => (G W * ∏ r ∈ A.erase q, phiPlaq K β r W) * phiPlaq K β q (Function.update W e u) := by
      funext u
      rw [hG_indep W u hnorm, ← Finset.mul_prod_erase A _ hq]
      have hrest : ∏ r ∈ A.erase q, phiPlaq K β r (Function.update W e u) =
          ∏ r ∈ A.erase q, phiPlaq K β r W := by
        refine Finset.prod_congr rfl fun r hr => ?_
        rw [Finset.mem_erase] at hr
        have hnot : (cubeToZ4 K e.1, e.2) ∉ cubePlaqLinks K r := he_eq.symm ▸ hez_only r hr.2 hr.1
        unfold phiPlaq
        rw [(cubePlaqVal_update_classify (hA hr.2) e W).1 hnot u]
      rw [hrest]; ring
    rw [hrew, integral_const_mul, integral_su2Haar_phiPlaq_single_link β (hA hq) e (he_eq.symm ▸ hez_q) W,
      mul_zero]
  simp [hzero]

theorem integral_piHaar_split_mul {E : Type*} [Fintype E] [DecidableEq E]
    (p : E → Prop) [DecidablePred p] {f g : (E → SU2) → ℝ}
    (_hfm : Measurable f) (_hgm : Measurable g)
    (hf_dep : ∀ W₁ W₂, (∀ e, p e → W₁ e = W₂ e) → f W₁ = f W₂)
    (hg_dep : ∀ W₁ W₂, (∀ e, ¬ p e → W₁ e = W₂ e) → g W₁ = g W₂) :
    ∫ W : E → SU2, f W * g W ∂piHaar E =
      (∫ W : E → SU2, f W ∂piHaar E) * (∫ W : E → SU2, g W ∂piHaar E) := by
  let eSplit := piSplitEquiv p
  have hmp := measurePreserving_piSplitEquiv p
  let f₀ : ({ e : E // p e } → SU2) → ℝ := fun u => f (eSplit.symm (u, fun _ => 1))
  let g₀ : ({ e : E // ¬ p e } → SU2) → ℝ := fun v => g (eSplit.symm (fun _ => 1, v))
  have hf_eq : ∀ u v, f (eSplit.symm (u, v)) = f₀ u := fun u v =>
    hf_dep _ _ fun e he => by simp [eSplit, piSplitEquiv, he]
  have hg_eq : ∀ u v, g (eSplit.symm (u, v)) = g₀ v := fun u v =>
    hg_dep _ _ fun e he => by simp [eSplit, piSplitEquiv, he]
  have hL := hmp.symm.integral_comp' (g := fun W => f W * g W)
  have hF := hmp.symm.integral_comp' (g := f)
  have hG := hmp.symm.integral_comp' (g := g)
  rw [← hL, ← hF, ← hG]
  have hrewL : (fun x : ({ e // p e } → SU2) × ({ e // ¬ p e } → SU2) =>
        f (eSplit.symm x) * g (eSplit.symm x)) = fun x => f₀ x.1 * g₀ x.2 := by
    funext ⟨u, v⟩; exact congrArg₂ (· * ·) (hf_eq u v) (hg_eq u v)
  have hrewF : (fun x : ({ e // p e } → SU2) × ({ e // ¬ p e } → SU2) =>
        f (eSplit.symm x)) = fun x => f₀ x.1 * (fun _ => (1 : ℝ)) x.2 := by
    funext ⟨u, v⟩; rw [hf_eq u v, mul_one]
  have hrewG : (fun x : ({ e // p e } → SU2) × ({ e // ¬ p e } → SU2) =>
        g (eSplit.symm x)) = fun x => (fun _ => (1 : ℝ)) x.1 * g₀ x.2 := by
    funext ⟨u, v⟩; rw [hg_eq u v, one_mul]
  rw [hrewL, hrewF, hrewG,
    MeasureTheory.integral_prod_mul (μ := piHaar { e // p e }) (ν := piHaar { e // ¬ p e }) f₀ g₀,
    MeasureTheory.integral_prod_mul (μ := piHaar { e // p e }) (ν := piHaar { e // ¬ p e }) f₀ (fun _ => 1),
    MeasureTheory.integral_prod_mul (μ := piHaar { e // p e }) (ν := piHaar { e // ¬ p e }) (fun _ => 1) g₀]
  simp [integral_const]

lemma cubePlaqVal_dep_links {K : ℕ} {q : CubePlaq K} (hq : q ∈ cubePlaqSet K)
    {W₁ W₂ : CubeLink K → SU2}
    (hW : ∀ e : CubeLink K, (cubeToZ4 K e.1, e.2) ∈ cubePlaqLinks K q → W₁ e = W₂ e) :
    cubePlaqVal K q W₁ = cubePlaqVal K q W₂ := by
  have hext : ∀ ez ∈ cubePlaqLinks K q, extendCubeConfig K W₁ ez = extendCubeConfig K W₂ ez := by
    intro ez hez
    have hnorm : siteZ4Norm ez.1 ≤ K := siteZ4Norm_le_of_mem_plaqLinksZ4 hq hez
    simp only [extendCubeConfig, hnorm, ↓reduceDIte]
    refine hW (z4ToCube K ez.1 hnorm, ez.2) ?_
    rcases ez with ⟨z, μ⟩
    simpa only [cubeToZ4_z4ToCube] using hez
  unfold cubePlaqVal plaquetteHolZ4
  have h1 : (cubeToZ4 K q.1, q.2.1) ∈ cubePlaqLinks K q := by
    unfold cubePlaqLinks plaqLinksZ4; simp
  have h2 : (stepSiteZ4 (cubeToZ4 K q.1) q.2.1, q.2.2) ∈ cubePlaqLinks K q := by
    unfold cubePlaqLinks plaqLinksZ4; simp
  have h3 : (stepSiteZ4 (cubeToZ4 K q.1) q.2.2, q.2.1) ∈ cubePlaqLinks K q := by
    unfold cubePlaqLinks plaqLinksZ4; simp
  have h4 : (cubeToZ4 K q.1, q.2.2) ∈ cubePlaqLinks K q := by
    unfold cubePlaqLinks plaqLinksZ4; simp
  rw [hext _ h1, hext _ h2, hext _ h3, hext _ h4]

lemma phiPlaq_dep_links {K : ℕ} (β : ℝ) {q : CubePlaq K} (hq : q ∈ cubePlaqSet K)
    {W₁ W₂ : CubeLink K → SU2}
    (hW : ∀ e : CubeLink K, (cubeToZ4 K e.1, e.2) ∈ cubePlaqLinks K q → W₁ e = W₂ e) :
    phiPlaq K β q W₁ = phiPlaq K β q W₂ := by
  unfold phiPlaq; rw [cubePlaqVal_dep_links hq hW]

def wilsonCubeCov (K : ℕ) (β : ℝ) (p q : PlaqZ4) : ℝ :=
  wilsonCubeExpect K β (fun U => plaqNormTraceZ4 p U * plaqNormTraceZ4 q U) -
    wilsonCubeExpect K β (plaqNormTraceZ4 p) * wilsonCubeExpect K β (plaqNormTraceZ4 q)

def twoRepInt (K : ℕ) (β : ℝ) (q₀ qk : CubePlaq K) (S₁ S₂ : Finset (CubePlaq K)) : ℝ :=
  (∫ W₁, cubePlaqVal K q₀ W₁ * cubePlaqVal K qk W₁ * ∏ r ∈ S₁, phiPlaq K β r W₁ ∂piHaar (CubeLink K)) *
    (∫ W₂, ∏ r ∈ S₂, phiPlaq K β r W₂ ∂piHaar (CubeLink K)) -
  (∫ W₁, cubePlaqVal K q₀ W₁ * ∏ r ∈ S₁, phiPlaq K β r W₁ ∂piHaar (CubeLink K)) *
    (∫ W₂, cubePlaqVal K qk W₂ * ∏ r ∈ S₂, phiPlaq K β r W₂ ∂piHaar (CubeLink K))

def connComp (K : ℕ) (U : Finset (CubePlaq K)) (root : CubePlaq K) : Finset (CubePlaq K) :=
  U.filter fun r => ReachIn (plaqAdj K) U root r

def extPlaqs (K : ℕ) (C : Finset (CubePlaq K)) : Finset (CubePlaq K) :=
  (cubePlaqSet K).filter fun r => ∀ q ∈ C, Disjoint (cubePlaqLinks K r) (cubePlaqLinks K q)

private lemma connComp_subset {K : ℕ} {U : Finset (CubePlaq K)} {root : CubePlaq K} :
    connComp K U root ⊆ U := Finset.filter_subset _ _

private lemma mem_connComp_self {K : ℕ} {U : Finset (CubePlaq K)} {root : CubePlaq K}
    (hr : root ∈ U) : root ∈ connComp K U root :=
  Finset.mem_filter.mpr ⟨hr, Relation.ReflTransGen.refl⟩

private lemma connComp_isConn {K : ℕ} {U : Finset (CubePlaq K)} {root : CubePlaq K} :
    IsConn (plaqAdj K) (connComp K U root) := by
  intro a ha b hb
  have ha' := Finset.mem_filter.mp ha
  have hb' := Finset.mem_filter.mp hb
  have hsym : ∀ {x y : CubePlaq K}, plaqAdj K x y → plaqAdj K y x := fun h => plaqAdj_symm h
  have hrev : ∀ {x y : CubePlaq K}, ReachIn (plaqAdj K) U x y → ReachIn (plaqAdj K) U y x := by
    intro x y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail p q _ hpq ih => exact Relation.ReflTransGen.head ⟨hpq.2.1, hpq.1, hsym hpq.2.2⟩ ih
  have hlift : ∀ {x y : CubePlaq K}, x ∈ connComp K U root → ReachIn (plaqAdj K) U x y →
      ReachIn (plaqAdj K) (connComp K U root) x y := by
    intro x y hx hpath
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | @tail p q hxp hpq ih =>
      have hpC : p ∈ connComp K U root :=
        Finset.mem_filter.mpr ⟨hpq.1, (Finset.mem_filter.mp hx).2.trans hxp⟩
      have hqC : q ∈ connComp K U root :=
        Finset.mem_filter.mpr ⟨hpq.2.1, (Finset.mem_filter.mp hpC).2.trans (Relation.ReflTransGen.single hpq)⟩
      exact ih.tail ⟨hpC, hqC, hpq.2.2⟩
  exact hlift ha ((hrev ha'.2).trans hb'.2)

private lemma connComp_disjoint_outside {K : ℕ} {U : Finset (CubePlaq K)} {root q r : CubePlaq K}
    (hq : q ∈ connComp K U root) (hr : r ∈ U \ connComp K U root) :
    Disjoint (cubePlaqLinks K q) (cubePlaqLinks K r) := by
  rw [Finset.mem_sdiff] at hr
  by_contra hnd
  have hne : q ≠ r := fun h => hr.2 (h ▸ hq)
  have hreach : ReachIn (plaqAdj K) U root r :=
    (Finset.mem_filter.mp hq).2.tail ⟨(Finset.mem_filter.mp hq).1, hr.1, ⟨hne, hnd⟩⟩
  exact hr.2 (Finset.mem_filter.mpr ⟨hr.1, hreach⟩)

private lemma connComp_eq_of_isConn_disjoint {K : ℕ} {C R : Finset (CubePlaq K)} {root : CubePlaq K}
    (hr : root ∈ C) (hC : IsConn (plaqAdj K) C)
    (hCR : ∀ r ∈ R, ∀ q ∈ C, Disjoint (cubePlaqLinks K r) (cubePlaqLinks K q)) :
    connComp K (C ∪ R) root = C := by
  ext x
  simp only [connComp, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hxU, hreach⟩
    clear hxU
    induction hreach with
    | refl => exact hr
    | @tail p q _ hpq ih =>
      have hpC : p ∈ C := ih
      rcases Finset.mem_union.mp hpq.2.1 with hqC | hqR
      · exact hqC
      · exact absurd (hCR q hqR p hpC).symm hpq.2.2.2
  · intro hxC
    refine ⟨Or.inl hxC, ?_⟩
    have hpath := hC root hr x hxC
    clear hxC
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | @tail p q _ hpq ih =>
      exact ih.tail ⟨Finset.mem_union_left R hpq.1, Finset.mem_union_left R hpq.2.1, hpq.2.2⟩

private lemma twoRepInt_swap_neg {K : ℕ} (β : ℝ) {q₀ qk : CubePlaq K}
    (hq₀ : q₀ ∈ cubePlaqSet K) (hqk : qk ∈ cubePlaqSet K)
    {S₁ S₂ B : Finset (CubePlaq K)}
    (hS₁ : S₁ ⊆ cubePlaqSet K) (hS₂ : S₂ ⊆ cubePlaqSet K)
    (hqk_B : qk ∈ B) (hq₀_notB : q₀ ∉ B)
    (hdisj : ∀ b ∈ B, ∀ r ∈ (S₁ ∪ S₂ ∪ {q₀, qk}) \ B,
      Disjoint (cubePlaqLinks K b) (cubePlaqLinks K r)) :
    twoRepInt K β q₀ qk ((S₁ \ B) ∪ (S₂ ∩ B)) ((S₂ \ B) ∪ (S₁ ∩ B)) =
      -twoRepInt K β q₀ qk S₁ S₂ := by
  have hdisj_TB : ∀ T : Finset (CubePlaq K), Disjoint (T ∩ B) (T \ B) := fun T =>
    Finset.disjoint_left.mpr fun r h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hunion_TB : ∀ T : Finset (CubePlaq K), T ∩ B ∪ T \ B = T := fun T => by
    ext r; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hprod_TB : ∀ (T : Finset (CubePlaq K)) (W : CubeLink K → SU2),
      ∏ r ∈ T, phiPlaq K β r W =
        (∏ r ∈ T ∩ B, phiPlaq K β r W) * (∏ r ∈ T \ B, phiPlaq K β r W) := fun T W => by
    rw [← Finset.prod_union (hdisj_TB T), hunion_TB T]
  let pB : CubeLink K → Prop := fun e => (cubeToZ4 K e.1, e.2) ∈ B.biUnion (cubePlaqLinks K)
  have hmemB_dep : ∀ {r : CubePlaq K}, r ∈ B → r ∈ cubePlaqSet K →
      ∀ W₁ W₂, (∀ e, pB e → W₁ e = W₂ e) →
        cubePlaqVal K r W₁ = cubePlaqVal K r W₂ ∧ phiPlaq K β r W₁ = phiPlaq K β r W₂ := by
    intro r hrB hrQ W₁ W₂ hW
    have hlinks : ∀ e : CubeLink K, (cubeToZ4 K e.1, e.2) ∈ cubePlaqLinks K r → W₁ e = W₂ e :=
      fun e he => hW e (Finset.mem_biUnion.mpr ⟨r, hrB, he⟩)
    exact ⟨cubePlaqVal_dep_links hrQ hlinks, phiPlaq_dep_links β hrQ hlinks⟩
  have hnotB_dep : ∀ {r : CubePlaq K}, r ∈ (S₁ ∪ S₂ ∪ {q₀, qk}) \ B → r ∈ cubePlaqSet K →
      ∀ W₁ W₂, (∀ e, ¬ pB e → W₁ e = W₂ e) →
        cubePlaqVal K r W₁ = cubePlaqVal K r W₂ ∧ phiPlaq K β r W₁ = phiPlaq K β r W₂ := by
    intro r hrOut hrQ W₁ W₂ hW
    have hlinks : ∀ e : CubeLink K, (cubeToZ4 K e.1, e.2) ∈ cubePlaqLinks K r → W₁ e = W₂ e := by
      intro e he
      refine hW e fun hp => ?_
      obtain ⟨b, hbB, heb⟩ := Finset.mem_biUnion.mp hp
      exact Finset.disjoint_left.mp (hdisj b hbB r hrOut) heb he
    exact ⟨cubePlaqVal_dep_links hrQ hlinks, phiPlaq_dep_links β hrQ hlinks⟩
  have hsplit_one : ∀ (T : Finset (CubePlaq K)), T ⊆ S₁ ∪ S₂ → T ⊆ cubePlaqSet K →
      (∫ W, cubePlaqVal K q₀ W * cubePlaqVal K qk W * ∏ r ∈ T, phiPlaq K β r W ∂piHaar (CubeLink K)) =
        (∫ W, cubePlaqVal K qk W * ∏ r ∈ T ∩ B, phiPlaq K β r W ∂piHaar (CubeLink K)) *
        (∫ W, cubePlaqVal K q₀ W * ∏ r ∈ T \ B, phiPlaq K β r W ∂piHaar (CubeLink K)) := by
    intro T hT_sub hT_Q
    have hrew' : (fun W : CubeLink K → SU2 =>
          cubePlaqVal K q₀ W * cubePlaqVal K qk W * ∏ r ∈ T, phiPlaq K β r W) =
        fun W => (cubePlaqVal K qk W * ∏ r ∈ T ∩ B, phiPlaq K β r W) *
          (cubePlaqVal K q₀ W * ∏ r ∈ T \ B, phiPlaq K β r W) := by
      funext W; rw [hprod_TB T W]; ring
    rw [hrew']
    refine integral_piHaar_split_mul pB
      ((measurable_cubePlaqVal K qk).mul (Finset.measurable_prod _ fun r _ => measurable_phiPlaq K β r))
      ((measurable_cubePlaqVal K q₀).mul (Finset.measurable_prod _ fun r _ => measurable_phiPlaq K β r))
      (fun W₁ W₂ hW => ?_) (fun W₁ W₂ hW => ?_)
    · rw [(hmemB_dep hqk_B hqk W₁ W₂ hW).1]
      congr 1
      refine Finset.prod_congr rfl fun r hr => ?_
      rw [Finset.mem_inter] at hr
      exact (hmemB_dep hr.2 (hT_Q hr.1) W₁ W₂ hW).2
    · have hq0_out : q₀ ∈ (S₁ ∪ S₂ ∪ {q₀, qk}) \ B :=
        Finset.mem_sdiff.mpr ⟨by simp, hq₀_notB⟩
      rw [(hnotB_dep hq0_out hq₀ W₁ W₂ hW).1]
      congr 1
      refine Finset.prod_congr rfl fun r hr => ?_
      rw [Finset.mem_sdiff] at hr
      have hr_out : r ∈ (S₁ ∪ S₂ ∪ {q₀, qk}) \ B :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (hT_sub hr.1), hr.2⟩
      exact (hnotB_dep hr_out (hT_Q hr.1) W₁ W₂ hW).2
  have hsplit_none : ∀ (T : Finset (CubePlaq K)), T ⊆ S₁ ∪ S₂ → T ⊆ cubePlaqSet K →
      (∫ W, ∏ r ∈ T, phiPlaq K β r W ∂piHaar (CubeLink K)) =
        (∫ W, ∏ r ∈ T ∩ B, phiPlaq K β r W ∂piHaar (CubeLink K)) *
        (∫ W, ∏ r ∈ T \ B, phiPlaq K β r W ∂piHaar (CubeLink K)) := by
    intro T hT_sub hT_Q
    have hrew' : (fun W : CubeLink K → SU2 => ∏ r ∈ T, phiPlaq K β r W) =
        fun W => (∏ r ∈ T ∩ B, phiPlaq K β r W) * (∏ r ∈ T \ B, phiPlaq K β r W) := by
      funext W; exact hprod_TB T W
    rw [hrew']
    refine integral_piHaar_split_mul pB
      (Finset.measurable_prod _ fun r _ => measurable_phiPlaq K β r)
      (Finset.measurable_prod _ fun r _ => measurable_phiPlaq K β r)
      (fun W₁ W₂ hW => Finset.prod_congr rfl fun r hr =>
        (hmemB_dep (Finset.mem_inter.mp hr).2 (hT_Q (Finset.mem_inter.mp hr).1) W₁ W₂ hW).2)
      (fun W₁ W₂ hW => Finset.prod_congr rfl fun r hr => by
        rw [Finset.mem_sdiff] at hr
        exact (hnotB_dep (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (hT_sub hr.1), hr.2⟩)
          (hT_Q hr.1) W₁ W₂ hW).2)
  have hsplit_q0 : ∀ (T : Finset (CubePlaq K)), T ⊆ S₁ ∪ S₂ → T ⊆ cubePlaqSet K →
      (∫ W, cubePlaqVal K q₀ W * ∏ r ∈ T, phiPlaq K β r W ∂piHaar (CubeLink K)) =
        (∫ W, ∏ r ∈ T ∩ B, phiPlaq K β r W ∂piHaar (CubeLink K)) *
        (∫ W, cubePlaqVal K q₀ W * ∏ r ∈ T \ B, phiPlaq K β r W ∂piHaar (CubeLink K)) := by
    intro T hT_sub hT_Q
    have hrew' : (fun W : CubeLink K → SU2 => cubePlaqVal K q₀ W * ∏ r ∈ T, phiPlaq K β r W) =
        fun W => (∏ r ∈ T ∩ B, phiPlaq K β r W) *
          (cubePlaqVal K q₀ W * ∏ r ∈ T \ B, phiPlaq K β r W) := by
      funext W; rw [hprod_TB T W]; ring
    rw [hrew']
    refine integral_piHaar_split_mul pB
      (Finset.measurable_prod _ fun r _ => measurable_phiPlaq K β r)
      ((measurable_cubePlaqVal K q₀).mul (Finset.measurable_prod _ fun r _ => measurable_phiPlaq K β r))
      (fun W₁ W₂ hW => Finset.prod_congr rfl fun r hr =>
        (hmemB_dep (Finset.mem_inter.mp hr).2 (hT_Q (Finset.mem_inter.mp hr).1) W₁ W₂ hW).2)
      (fun W₁ W₂ hW => by
        rw [(hnotB_dep (Finset.mem_sdiff.mpr ⟨by simp, hq₀_notB⟩) hq₀ W₁ W₂ hW).1]
        congr 1
        refine Finset.prod_congr rfl fun r hr => ?_
        rw [Finset.mem_sdiff] at hr
        exact (hnotB_dep (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (hT_sub hr.1), hr.2⟩)
          (hT_Q hr.1) W₁ W₂ hW).2)
  have hsplit_qk : ∀ (T : Finset (CubePlaq K)), T ⊆ S₁ ∪ S₂ → T ⊆ cubePlaqSet K →
      (∫ W, cubePlaqVal K qk W * ∏ r ∈ T, phiPlaq K β r W ∂piHaar (CubeLink K)) =
        (∫ W, cubePlaqVal K qk W * ∏ r ∈ T ∩ B, phiPlaq K β r W ∂piHaar (CubeLink K)) *
        (∫ W, ∏ r ∈ T \ B, phiPlaq K β r W ∂piHaar (CubeLink K)) := by
    intro T hT_sub hT_Q
    have hrew' : (fun W : CubeLink K → SU2 => cubePlaqVal K qk W * ∏ r ∈ T, phiPlaq K β r W) =
        fun W => (cubePlaqVal K qk W * ∏ r ∈ T ∩ B, phiPlaq K β r W) *
          (∏ r ∈ T \ B, phiPlaq K β r W) := by
      funext W; rw [hprod_TB T W]; ring
    rw [hrew']
    refine integral_piHaar_split_mul pB
      ((measurable_cubePlaqVal K qk).mul (Finset.measurable_prod _ fun r _ => measurable_phiPlaq K β r))
      (Finset.measurable_prod _ fun r _ => measurable_phiPlaq K β r)
      (fun W₁ W₂ hW => by
        rw [(hmemB_dep hqk_B hqk W₁ W₂ hW).1]
        congr 1
        refine Finset.prod_congr rfl fun r hr =>
          (hmemB_dep (Finset.mem_inter.mp hr).2 (hT_Q (Finset.mem_inter.mp hr).1) W₁ W₂ hW).2)
      (fun W₁ W₂ hW => Finset.prod_congr rfl fun r hr => by
        rw [Finset.mem_sdiff] at hr
        exact (hnotB_dep (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (hT_sub hr.1), hr.2⟩)
          (hT_Q hr.1) W₁ W₂ hW).2)
  let S₁' := (S₁ \ B) ∪ (S₂ ∩ B)
  let S₂' := (S₂ \ B) ∪ (S₁ ∩ B)
  have hS₁'_sub : S₁' ⊆ S₁ ∪ S₂ := by
    intro r hr; simp only [S₁', Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at hr ⊢; tauto
  have hS₂'_sub : S₂' ⊆ S₁ ∪ S₂ := by
    intro r hr; simp only [S₂', Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at hr ⊢; tauto
  have hS₁'_Q : S₁' ⊆ cubePlaqSet K := hS₁'_sub.trans (Finset.union_subset hS₁ hS₂)
  have hS₂'_Q : S₂' ⊆ cubePlaqSet K := hS₂'_sub.trans (Finset.union_subset hS₁ hS₂)
  have hS₁'_inter : S₁' ∩ B = S₂ ∩ B := by ext r; simp only [S₁', Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
  have hS₁'_sdiff : S₁' \ B = S₁ \ B := by ext r; simp only [S₁', Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
  have hS₂'_inter : S₂' ∩ B = S₁ ∩ B := by ext r; simp only [S₂', Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
  have hS₂'_sdiff : S₂' \ B = S₂ \ B := by ext r; simp only [S₂', Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
  unfold twoRepInt
  rw [hsplit_one S₁' hS₁'_sub hS₁'_Q, hsplit_none S₂' hS₂'_sub hS₂'_Q,
    hsplit_q0 S₁' hS₁'_sub hS₁'_Q, hsplit_qk S₂' hS₂'_sub hS₂'_Q,
    hsplit_one S₁ Finset.subset_union_left hS₁, hsplit_none S₂ Finset.subset_union_right hS₂,
    hsplit_q0 S₁ Finset.subset_union_left hS₁, hsplit_qk S₂ Finset.subset_union_right hS₂,
    hS₁'_inter, hS₁'_sdiff, hS₂'_inter, hS₂'_sdiff]
  ring

private lemma twoRepInt_union_ext {K : ℕ} (β : ℝ) {q₀ qk : CubePlaq K}
    {C A₁ A₂ R₁ R₂ : Finset (CubePlaq K)}
    (hC : C ⊆ cubePlaqSet K) (hq₀ : q₀ ∈ C) (hqk : qk ∈ C)
    (hA₁ : A₁ ⊆ C) (hA₂ : A₂ ⊆ C)
    (hR₁ : R₁ ⊆ extPlaqs K C) (hR₂ : R₂ ⊆ extPlaqs K C) :
    twoRepInt K β q₀ qk (A₁ ∪ R₁) (A₂ ∪ R₂) =
      twoRepInt K β q₀ qk A₁ A₂ *
        (∫ W, ∏ r ∈ R₁, phiPlaq K β r W ∂piHaar (CubeLink K)) *
        (∫ W, ∏ r ∈ R₂, phiPlaq K β r W ∂piHaar (CubeLink K)) := by
  let pC : CubeLink K → Prop := fun e => (cubeToZ4 K e.1, e.2) ∈ C.biUnion (cubePlaqLinks K)
  have hC_dep : ∀ {r : CubePlaq K}, r ∈ C → ∀ W₁ W₂, (∀ e, pC e → W₁ e = W₂ e) →
      cubePlaqVal K r W₁ = cubePlaqVal K r W₂ ∧ phiPlaq K β r W₁ = phiPlaq K β r W₂ := by
    intro r hrC W₁ W₂ hW
    have hlinks : ∀ e : CubeLink K, (cubeToZ4 K e.1, e.2) ∈ cubePlaqLinks K r → W₁ e = W₂ e :=
      fun e he => hW e (Finset.mem_biUnion.mpr ⟨r, hrC, he⟩)
    exact ⟨cubePlaqVal_dep_links (hC hrC) hlinks, phiPlaq_dep_links β (hC hrC) hlinks⟩
  have hExt_dep : ∀ {r : CubePlaq K}, r ∈ extPlaqs K C → ∀ W₁ W₂, (∀ e, ¬ pC e → W₁ e = W₂ e) →
      phiPlaq K β r W₁ = phiPlaq K β r W₂ := by
    intro r hrE W₁ W₂ hW
    rw [extPlaqs, Finset.mem_filter] at hrE
    refine phiPlaq_dep_links β hrE.1 fun e he => hW e fun hp => ?_
    obtain ⟨q, hqC, heq⟩ := Finset.mem_biUnion.mp hp
    exact Finset.disjoint_left.mp (hrE.2 q hqC) he heq
  have hdisj_AR : ∀ {A R : Finset (CubePlaq K)}, A ⊆ C → R ⊆ extPlaqs K C → Disjoint A R := by
    intro A R hA hR
    rw [Finset.disjoint_left]
    intro r hrA hrR
    have hrE := Finset.mem_filter.mp (hR hrR)
    have hne : (cubePlaqLinks K r).Nonempty := by
      rw [← Finset.card_pos, cubePlaqLinks_card (hC (hA hrA))]; omega
    obtain ⟨ez, hez⟩ := hne
    exact Finset.disjoint_left.mp (hrE.2 r (hA hrA)) hez hez
  have hfac : ∀ {A R : Finset (CubePlaq K)} (hA : A ⊆ C) (hR : R ⊆ extPlaqs K C)
      {F : (CubeLink K → SU2) → ℝ} (hFm : Measurable F)
      (hFdep : ∀ W₁ W₂, (∀ e, pC e → W₁ e = W₂ e) → F W₁ = F W₂),
      (∫ W, F W * ∏ r ∈ A ∪ R, phiPlaq K β r W ∂piHaar (CubeLink K)) =
        (∫ W, F W * ∏ r ∈ A, phiPlaq K β r W ∂piHaar (CubeLink K)) *
        (∫ W, ∏ r ∈ R, phiPlaq K β r W ∂piHaar (CubeLink K)) := by
    intro A R hA hR F hFm hFdep
    have hrew : (fun W : CubeLink K → SU2 => F W * ∏ r ∈ A ∪ R, phiPlaq K β r W) =
        fun W => (F W * ∏ r ∈ A, phiPlaq K β r W) * ∏ r ∈ R, phiPlaq K β r W := by
      funext W; rw [Finset.prod_union (hdisj_AR hA hR)]; ring
    rw [hrew]
    exact integral_piHaar_split_mul pC
      (hFm.mul (Finset.measurable_prod _ fun r _ => measurable_phiPlaq K β r))
      (Finset.measurable_prod _ fun r _ => measurable_phiPlaq K β r)
      (fun W₁ W₂ hW => by
        rw [hFdep W₁ W₂ hW]
        congr 1; exact Finset.prod_congr rfl fun r hr => (hC_dep (hA hr) W₁ W₂ hW).2)
      (fun W₁ W₂ hW => Finset.prod_congr rfl fun r hr => hExt_dep (hR hr) W₁ W₂ hW)
  unfold twoRepInt
  have h1 := hfac hA₁ hR₁ (F := fun W => cubePlaqVal K q₀ W * cubePlaqVal K qk W)
    ((measurable_cubePlaqVal K q₀).mul (measurable_cubePlaqVal K qk))
    (fun W₁ W₂ hW => by rw [(hC_dep hq₀ W₁ W₂ hW).1, (hC_dep hqk W₁ W₂ hW).1])
  have h2 := hfac hA₂ hR₂ (F := fun _ => (1 : ℝ)) measurable_const (fun _ _ _ => rfl)
  simp only [one_mul] at h2
  have h3 := hfac hA₁ hR₁ (measurable_cubePlaqVal K q₀) (fun W₁ W₂ hW => (hC_dep hq₀ W₁ W₂ hW).1)
  have h4 := hfac hA₂ hR₂ (measurable_cubePlaqVal K qk) (fun W₁ W₂ hW => (hC_dep hqk W₁ W₂ hW).1)
  rw [h1, h2, h3, h4]
  ring

private lemma twoRepInt_eq_zero_of_unique_link {K : ℕ} (β : ℝ) {q₀ qk : CubePlaq K}
    (hq₀ : q₀ ∈ cubePlaqSet K) (hqk : qk ∈ cubePlaqSet K)
    {A₁ A₂ : Finset (CubePlaq K)} (hA₁ : A₁ ⊆ cubePlaqSet K) (hA₂ : A₂ ⊆ cubePlaqSet K)
    {ez : LinkZ4} (hnot0 : ez ∉ cubePlaqLinks K q₀) (hnotk : ez ∉ cubePlaqLinks K qk)
    (h1 : ((A₁ ∪ A₂).filter fun r => ez ∈ cubePlaqLinks K r).card = 1) :
    twoRepInt K β q₀ qk A₁ A₂ = 0 := by
  obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp h1
  have hq_mem : q ∈ (A₁ ∪ A₂).filter fun r => ez ∈ cubePlaqLinks K r := by rw [hq_eq]; simp
  rw [Finset.mem_filter, Finset.mem_union] at hq_mem
  have hq_only : ∀ r ∈ A₁ ∪ A₂, r ≠ q → ez ∉ cubePlaqLinks K r := by
    intro r hr hne hrez
    have hr_in : r ∈ (A₁ ∪ A₂).filter fun s => ez ∈ cubePlaqLinks K s :=
      Finset.mem_filter.mpr ⟨hr, hrez⟩
    rw [hq_eq, Finset.mem_singleton] at hr_in
    exact hne hr_in
  have hindep : ∀ {p : CubePlaq K}, p ∈ cubePlaqSet K → ez ∉ cubePlaqLinks K p →
      ∀ (W : CubeLink K → SU2) (u : SU2) (hn : siteZ4Norm ez.1 ≤ K),
        cubePlaqVal K p (Function.update W (z4ToCube K ez.1 hn, ez.2) u) = cubePlaqVal K p W := by
    intro p hp hnotp W u hn
    have hez_eq : (cubeToZ4 K (z4ToCube K ez.1 hn), ez.2) = ez := by
      rcases ez with ⟨z, μ⟩; exact Prod.ext (cubeToZ4_z4ToCube K z hn) rfl
    exact (cubePlaqVal_update_classify hp (z4ToCube K ez.1 hn, ez.2) W).1 (hez_eq.symm ▸ hnotp) u
  unfold twoRepInt
  rcases hq_mem.1 with hq₁ | hq₂
  · have honly₁ : ∀ r ∈ A₁, r ≠ q → ez ∉ cubePlaqLinks K r := fun r hr hne =>
      hq_only r (Finset.mem_union_left _ hr) hne
    have hz1 : ∫ W, (cubePlaqVal K q₀ W * cubePlaqVal K qk W) * ∏ r ∈ A₁, phiPlaq K β r W
        ∂piHaar (CubeLink K) = 0 :=
      integral_phiPlaq_prod_eq_zero_of_unique_link β hA₁ hq₁ hq_mem.2 honly₁
        (G := fun W => cubePlaqVal K q₀ W * cubePlaqVal K qk W)
        ((measurable_cubePlaqVal K q₀).mul (measurable_cubePlaqVal K qk)) (MG := 1)
        (fun W => by
          rw [abs_mul]
          calc |cubePlaqVal K q₀ W| * |cubePlaqVal K qk W| ≤ 1 * 1 :=
                mul_le_mul (abs_cubePlaqVal_le_one _ _ _) (abs_cubePlaqVal_le_one _ _ _) (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1)
        (fun W u hn => by rw [hindep hq₀ hnot0 W u hn, hindep hqk hnotk W u hn])
    have hz2 : ∫ W, cubePlaqVal K q₀ W * ∏ r ∈ A₁, phiPlaq K β r W ∂piHaar (CubeLink K) = 0 :=
      integral_phiPlaq_prod_eq_zero_of_unique_link β hA₁ hq₁ hq_mem.2 honly₁
        (measurable_cubePlaqVal K q₀) (MG := 1) (abs_cubePlaqVal_le_one K q₀)
        (hindep hq₀ hnot0)
    rw [hz1, hz2]; ring
  · have honly₂ : ∀ r ∈ A₂, r ≠ q → ez ∉ cubePlaqLinks K r := fun r hr hne =>
      hq_only r (Finset.mem_union_right _ hr) hne
    have hz1 : ∫ W, ∏ r ∈ A₂, phiPlaq K β r W ∂piHaar (CubeLink K) = 0 := by
      simpa only [one_mul] using
        integral_phiPlaq_prod_eq_zero_of_unique_link β hA₂ hq₂ hq_mem.2 honly₂
          (G := fun _ => (1 : ℝ)) measurable_const (MG := 1) (fun _ => by simp) (fun _ _ _ => rfl)
    have hz2 : ∫ W, cubePlaqVal K qk W * ∏ r ∈ A₂, phiPlaq K β r W ∂piHaar (CubeLink K) = 0 :=
      integral_phiPlaq_prod_eq_zero_of_unique_link β hA₂ hq₂ hq_mem.2 honly₂
        (measurable_cubePlaqVal K qk) (MG := 1) (abs_cubePlaqVal_le_one K qk)
        (hindep hqk hnotk)
    rw [hz1, hz2]; ring

private lemma abs_twoRepInt_le {K : ℕ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 2)
    (q₀ qk : CubePlaq K) (A₁ A₂ : Finset (CubePlaq K)) :
    |twoRepInt K β q₀ qk A₁ A₂| ≤ 2 * (2 * β) ^ (A₁.card + A₂.card) := by
  have hphi_prod : ∀ (A : Finset (CubePlaq K)) (W : CubeLink K → SU2),
      |∏ r ∈ A, phiPlaq K β r W| ≤ (2 * β) ^ A.card := fun A W =>
    finset_abs_prod_le_pow A (fun r => phiPlaq K β r W) (by positivity)
      (fun r _ => abs_phiPlaq_le hβ0 hβ1 r W)
  have hint_bd : ∀ {F : (CubeLink K → SU2) → ℝ} (hFm : Measurable F) {M : ℝ} (hM : 0 ≤ M)
      (hFb : ∀ W, |F W| ≤ M), |∫ W, F W ∂piHaar (CubeLink K)| ≤ M := by
    intro F hFm M hM hFb
    have hint : Integrable (fun W => |F W|) (piHaar (CubeLink K)) :=
      Integrable.of_bound (continuous_abs.measurable.comp hFm).aestronglyMeasurable M
        (ae_of_all _ fun W => by rw [Real.norm_eq_abs, abs_abs]; exact hFb W)
    calc |∫ W, F W ∂piHaar (CubeLink K)|
        ≤ ∫ W, |F W| ∂piHaar (CubeLink K) := abs_integral_le_integral_abs
      _ ≤ ∫ _W, M ∂piHaar (CubeLink K) := integral_mono hint (integrable_const M) hFb
      _ = M := by simp [integral_const]
  have h1 : |∫ W, cubePlaqVal K q₀ W * cubePlaqVal K qk W * ∏ r ∈ A₁, phiPlaq K β r W
      ∂piHaar (CubeLink K)| ≤ (2 * β) ^ A₁.card :=
    hint_bd (F := fun W => cubePlaqVal K q₀ W * cubePlaqVal K qk W * ∏ r ∈ A₁, phiPlaq K β r W)
      (((measurable_cubePlaqVal K q₀).mul (measurable_cubePlaqVal K qk)).mul
        (Finset.measurable_prod _ fun r _ => measurable_phiPlaq K β r)) (by positivity) fun W => by
      rw [abs_mul, abs_mul]
      calc |cubePlaqVal K q₀ W| * |cubePlaqVal K qk W| * |∏ r ∈ A₁, phiPlaq K β r W|
          ≤ 1 * 1 * (2 * β) ^ A₁.card :=
            mul_le_mul (mul_le_mul (abs_cubePlaqVal_le_one _ _ _) (abs_cubePlaqVal_le_one _ _ _)
              (abs_nonneg _) zero_le_one) (hphi_prod A₁ W) (abs_nonneg _) (by norm_num)
        _ = (2 * β) ^ A₁.card := by ring
  have h2 : |∫ W, ∏ r ∈ A₂, phiPlaq K β r W ∂piHaar (CubeLink K)| ≤ (2 * β) ^ A₂.card :=
    hint_bd (Finset.measurable_prod _ fun r _ => measurable_phiPlaq K β r) (by positivity)
      (hphi_prod A₂)
  have h3 : |∫ W, cubePlaqVal K q₀ W * ∏ r ∈ A₁, phiPlaq K β r W ∂piHaar (CubeLink K)| ≤
      (2 * β) ^ A₁.card :=
    hint_bd (F := fun W => cubePlaqVal K q₀ W * ∏ r ∈ A₁, phiPlaq K β r W)
      ((measurable_cubePlaqVal K q₀).mul
        (Finset.measurable_prod _ fun r _ => measurable_phiPlaq K β r)) (by positivity) fun W => by
      rw [abs_mul]
      calc |cubePlaqVal K q₀ W| * |∏ r ∈ A₁, phiPlaq K β r W|
          ≤ 1 * (2 * β) ^ A₁.card :=
            mul_le_mul (abs_cubePlaqVal_le_one _ _ _) (hphi_prod A₁ W) (abs_nonneg _) zero_le_one
        _ = (2 * β) ^ A₁.card := one_mul _
  have h4 : |∫ W, cubePlaqVal K qk W * ∏ r ∈ A₂, phiPlaq K β r W ∂piHaar (CubeLink K)| ≤
      (2 * β) ^ A₂.card :=
    hint_bd (F := fun W => cubePlaqVal K qk W * ∏ r ∈ A₂, phiPlaq K β r W)
      ((measurable_cubePlaqVal K qk).mul
        (Finset.measurable_prod _ fun r _ => measurable_phiPlaq K β r)) (by positivity) fun W => by
      rw [abs_mul]
      calc |cubePlaqVal K qk W| * |∏ r ∈ A₂, phiPlaq K β r W|
          ≤ 1 * (2 * β) ^ A₂.card :=
            mul_le_mul (abs_cubePlaqVal_le_one _ _ _) (hphi_prod A₂ W) (abs_nonneg _) zero_le_one
        _ = (2 * β) ^ A₂.card := one_mul _
  unfold twoRepInt
  have htri := abs_sub
    ((∫ W₁, cubePlaqVal K q₀ W₁ * cubePlaqVal K qk W₁ * ∏ r ∈ A₁, phiPlaq K β r W₁ ∂piHaar (CubeLink K)) *
      (∫ W₂, ∏ r ∈ A₂, phiPlaq K β r W₂ ∂piHaar (CubeLink K)))
    ((∫ W₁, cubePlaqVal K q₀ W₁ * ∏ r ∈ A₁, phiPlaq K β r W₁ ∂piHaar (CubeLink K)) *
      (∫ W₂, cubePlaqVal K qk W₂ * ∏ r ∈ A₂, phiPlaq K β r W₂ ∂piHaar (CubeLink K)))
  rw [abs_mul, abs_mul] at htri
  have hm1 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have hm2 := mul_le_mul h3 h4 (abs_nonneg _) (by positivity)
  rw [pow_add]
  linarith

private lemma extPlaqs_sdiff_card_le {K : ℕ} {C : Finset (CubePlaq K)} (hC : C ⊆ cubePlaqSet K) :
    (cubePlaqSet K \ extPlaqs K C).card ≤ 24 * C.card := by
  have hsub : cubePlaqSet K \ extPlaqs K C ⊆
      C.biUnion fun q => (cubePlaqSet K).filter fun r => ¬ Disjoint (cubePlaqLinks K q) (cubePlaqLinks K r) := by
    intro r hr
    rw [Finset.mem_sdiff, extPlaqs, Finset.mem_filter] at hr
    push Not at hr
    obtain ⟨q, hqC, hnd⟩ := hr.2 hr.1
    exact Finset.mem_biUnion.mpr ⟨q, hqC, Finset.mem_filter.mpr ⟨hr.1, fun hd => hnd hd.symm⟩⟩
  calc
    (cubePlaqSet K \ extPlaqs K C).card
        ≤ (C.biUnion fun q => (cubePlaqSet K).filter fun r =>
            ¬ Disjoint (cubePlaqLinks K q) (cubePlaqLinks K r)).card := Finset.card_le_card hsub
    _ ≤ ∑ q ∈ C, ((cubePlaqSet K).filter fun r =>
            ¬ Disjoint (cubePlaqLinks K q) (cubePlaqLinks K r)).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ C, 24 := Finset.sum_le_sum fun q hq => plaqs_touching_card_le_24 K (hC hq)
    _ = 24 * C.card := by simp [mul_comm]

private lemma prod_one_add_phiPlaq_eq_exp {K : ℕ} (β : ℝ) (S : Finset (CubePlaq K))
    (W : CubeLink K → SU2) :
    (∏ q ∈ S, (1 + phiPlaq K β q W)) =
      (c0 β)⁻¹ ^ S.card * Real.exp (β * ∑ q ∈ S, cubePlaqVal K q W) := by
  simp_rw [one_add_phiPlaq]
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum, ← Finset.mul_sum]

private lemma sum_powerset_phiPlaq_integral {K : ℕ} (β : ℝ) (S : Finset (CubePlaq K))
    {F : (CubeLink K → SU2) → ℝ} (hFm : Measurable F) {MF : ℝ} (hFb : ∀ W, |F W| ≤ MF) :
    (∑ R ∈ S.powerset, ∫ W, F W * ∏ q ∈ R, phiPlaq K β q W ∂piHaar (CubeLink K)) =
      (c0 β)⁻¹ ^ S.card * ∫ W, F W * Real.exp (β * ∑ q ∈ S, cubePlaqVal K q W) ∂piHaar (CubeLink K) := by
  have hint : ∀ R ∈ S.powerset,
      Integrable (fun W : CubeLink K → SU2 => F W * ∏ q ∈ R, phiPlaq K β q W) (piHaar (CubeLink K)) := by
    intro R _
    let Bphi : ℝ := (c0 β)⁻¹ * Real.exp |β| + 1
    have hphi_bd : ∀ q W, |phiPlaq K β q W| ≤ Bphi := fun q W => by
      unfold phiPlaq
      have h1 : |(c0 β)⁻¹ * Real.exp (β * cubePlaqVal K q W)| ≤ (c0 β)⁻¹ * Real.exp |β| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr (c0_pos β)), abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (inv_nonneg.mpr (c0_pos β).le)
        have hnt := abs_cubePlaqVal_le_one K q W
        calc β * cubePlaqVal K q W ≤ |β * cubePlaqVal K q W| := le_abs_self _
          _ = |β| * |cubePlaqVal K q W| := abs_mul _ _
          _ ≤ |β| * 1 := mul_le_mul_of_nonneg_left hnt (abs_nonneg _)
          _ = |β| := mul_one _
      have htri := abs_sub ((c0 β)⁻¹ * Real.exp (β * cubePlaqVal K q W)) 1
      simp only [abs_one] at htri; linarith
    refine Integrable.of_bound
      (hFm.mul (Finset.measurable_prod _ fun q _ => measurable_phiPlaq K β q)).aestronglyMeasurable
      (max MF 0 * Bphi ^ R.card) (ae_of_all _ fun W => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hFb W).trans (le_max_left _ _))
      (finset_abs_prod_le_pow R (fun q => phiPlaq K β q W) (by dsimp only [Bphi]; have := (c0_pos β).le; positivity)
        (fun q _ => hphi_bd q W))
      (abs_nonneg _) (le_max_right _ _)
  rw [← integral_finsetSum S.powerset hint]
  have hsum_eq : (fun W : CubeLink K → SU2 => ∑ R ∈ S.powerset, F W * ∏ q ∈ R, phiPlaq K β q W) =
      fun W => (c0 β)⁻¹ ^ S.card * (F W * Real.exp (β * ∑ q ∈ S, cubePlaqVal K q W)) := by
    funext W
    rw [← Finset.mul_sum, ← Finset.prod_one_add, prod_one_add_phiPlaq_eq_exp]
    ring
  rw [hsum_eq, integral_const_mul]

private lemma twoRep_disc_sum_zero {K : ℕ} (β : ℝ) {q0 qk : CubePlaq K}
    (hq0_mem : q0 ∈ cubePlaqSet K) (hqk_mem : qk ∈ cubePlaqSet K) :
    ∑ p ∈ ((cubePlaqSet K).powerset ×ˢ (cubePlaqSet K).powerset).filter
        (fun p => qk ∉ connComp K (p.1 ∪ p.2 ∪ {q0, qk}) q0),
      twoRepInt K β q0 qk p.1 p.2 = 0 := by
  let Q := cubePlaqSet K
  let D := (Q.powerset ×ˢ Q.powerset).filter fun p => qk ∉ connComp K (p.1 ∪ p.2 ∪ {q0, qk}) q0
  let BOf : Finset (CubePlaq K) × Finset (CubePlaq K) → Finset (CubePlaq K) :=
    fun p => connComp K (p.1 ∪ p.2 ∪ {q0, qk}) qk
  let ι : Finset (CubePlaq K) × Finset (CubePlaq K) → Finset (CubePlaq K) × Finset (CubePlaq K) :=
    fun p => ((p.1 \ BOf p) ∪ (p.2 ∩ BOf p), (p.2 \ BOf p) ∪ (p.1 ∩ BOf p))
  have hunion_ι : ∀ p, (ι p).1 ∪ (ι p).2 = p.1 ∪ p.2 := fun p => by
    ext r; simp only [ι, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hBOf_ι : ∀ p, BOf (ι p) = BOf p := fun p => by
    simp only [BOf, hunion_ι]
  have hι_mem : ∀ p ∈ D, ι p ∈ D := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp ⊢
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro r hr; simp only [ι, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at hr
      rcases hr with ⟨h, _⟩ | ⟨h, _⟩
      · exact hp.1.1 h
      · exact hp.1.2 h
    · intro r hr; simp only [ι, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at hr
      rcases hr with ⟨h, _⟩ | ⟨h, _⟩
      · exact hp.1.2 h
      · exact hp.1.1 h
    · simpa only [hunion_ι] using hp.2
  have hι_invol : ∀ p ∈ D, ι (ι p) = p := fun p _ => by
    apply Prod.ext <;>
      (ext r; simp only [ι, hBOf_ι, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto)
  have hι_neg : ∀ p ∈ D, twoRepInt K β q0 qk (ι p).1 (ι p).2 = -twoRepInt K β q0 qk p.1 p.2 := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
    have hqk_mem_U : qk ∈ p.1 ∪ p.2 ∪ {q0, qk} :=
      Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self qk))
    have hqk_B : qk ∈ BOf p := mem_connComp_self hqk_mem_U
    have hq0_notB : q0 ∉ BOf p := by
      intro hq0B
      dsimp only [BOf, connComp] at hq0B
      have hreach : ReachIn (plaqAdj K) (p.1 ∪ p.2 ∪ {q0, qk}) qk q0 :=
        (Finset.mem_filter.mp hq0B).2
      have hrev_gen : ∀ {x y : CubePlaq K},
          ReachIn (plaqAdj K) (p.1 ∪ p.2 ∪ {q0, qk}) x y →
          ReachIn (plaqAdj K) (p.1 ∪ p.2 ∪ {q0, qk}) y x := by
        intro x y h
        induction h with
        | refl => exact Relation.ReflTransGen.refl
        | @tail a b _ hab ih =>
          exact Relation.ReflTransGen.head ⟨hab.2.1, hab.1, plaqAdj_symm hab.2.2⟩ ih
      exact hp.2 (Finset.mem_filter.mpr ⟨hqk_mem_U, hrev_gen hreach⟩)
    exact twoRepInt_swap_neg β hq0_mem hqk_mem hp.1.1 hp.1.2 hqk_B hq0_notB
      (fun b hb r hr => connComp_disjoint_outside hb hr)
  have hsum_eq : ∑ p ∈ D, twoRepInt K β q0 qk p.1 p.2 =
      ∑ p ∈ D, twoRepInt K β q0 qk (ι p).1 (ι p).2 := by
    refine Finset.sum_bij (fun p _ => ι p) hι_mem
      (fun p₁ hp₁ p₂ hp₂ heq => by
        have := congrArg ι heq; rwa [hι_invol p₁ hp₁, hι_invol p₂ hp₂] at this)
      (fun q hq => ⟨ι q, hι_mem q hq, hι_invol q hq⟩)
      (fun p hp => by rw [hι_invol p hp])
  have hsum_neg : ∑ p ∈ D, twoRepInt K β q0 qk (ι p).1 (ι p).2 =
      -(∑ p ∈ D, twoRepInt K β q0 qk p.1 p.2) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p hp => hι_neg p hp
  linarith

private lemma twoRep_conn_resum {K : ℕ} (β : ℝ) {q0 qk : CubePlaq K}
    (hq0_mem : q0 ∈ cubePlaqSet K) (hqk_mem : qk ∈ cubePlaqSet K) (ZK : ℝ) :
    (c0 β ^ (cubePlaqSet K).card / ZK) ^ 2 *
      ∑ p ∈ ((cubePlaqSet K).powerset ×ˢ (cubePlaqSet K).powerset).filter
          (fun p => qk ∈ connComp K (p.1 ∪ p.2 ∪ {q0, qk}) q0),
        twoRepInt K β q0 qk p.1 p.2 =
      ∑ C ∈ (cubePlaqSet K).powerset.filter (fun C => q0 ∈ C ∧ qk ∈ C ∧ IsConn (plaqAdj K) C),
        (c0 β ^ ((cubePlaqSet K) \ extPlaqs K C).card *
          ((∫ W, Real.exp (β * ∑ r ∈ extPlaqs K C, cubePlaqVal K r W) ∂piHaar (CubeLink K)) / ZK)) ^ 2 *
          ∑ a ∈ (C.powerset ×ˢ C.powerset).filter (fun a => a.1 ∪ a.2 ∪ {q0, qk} = C),
            twoRepInt K β q0 qk a.1 a.2 := by
  set Q := cubePlaqSet K
  set ConnPairs := (Q.powerset ×ˢ Q.powerset).filter fun p => qk ∈ connComp K (p.1 ∪ p.2 ∪ {q0, qk}) q0
  set ConnClusters := Q.powerset.filter fun C => q0 ∈ C ∧ qk ∈ C ∧ IsConn (plaqAdj K) C
  let InnerPairs (C : Finset (CubePlaq K)) :=
    (C.powerset ×ˢ C.powerset).filter fun a => a.1 ∪ a.2 ∪ {q0, qk} = C
  have hmap : ∀ p ∈ ConnPairs, connComp K (p.1 ∪ p.2 ∪ {q0, qk}) q0 ∈ ConnClusters := by
    intro p hp
    simp only [ConnPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp
    simp only [ConnClusters, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_,
      mem_connComp_self (Finset.mem_union_right _ (Finset.mem_insert_self q0 _)), hp.2,
      connComp_isConn⟩
    refine connComp_subset.trans ?_
    intro r hr
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with (h | h) | rfl | rfl
    · exact hp.1.1 h
    · exact hp.1.2 h
    · exact hq0_mem
    · exact hqk_mem
  rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun C hC => ?_
  simp only [ConnClusters, Finset.mem_filter, Finset.mem_powerset] at hC
  let Fib := ConnPairs.filter fun p => connComp K (p.1 ∪ p.2 ∪ {q0, qk}) q0 = C
  let ExtP := (extPlaqs K C).powerset ×ˢ (extPlaqs K C).powerset
  have hfib_sum : ∑ p ∈ Fib, twoRepInt K β q0 qk p.1 p.2 =
      ∑ a ∈ InnerPairs C, ∑ R ∈ ExtP, twoRepInt K β q0 qk (a.1 ∪ R.1) (a.2 ∪ R.2) := by
    rw [← Finset.sum_product']
    refine (Finset.sum_bij
      (fun x _ => (x.1.1 ∪ x.2.1, x.1.2 ∪ x.2.2))
      (fun x hx => ?_)
      (fun x₁ hx₁ x₂ hx₂ heq => ?_)
      (fun p hp => ?_)
      (fun _ _ => rfl)).symm
    · rcases x with ⟨⟨A₁, A₂⟩, ⟨R₁, R₂⟩⟩
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
        Finset.mem_powerset, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hx
      have hExt_sub : extPlaqs K C ⊆ Q := Finset.filter_subset _ _
      have hun : (A₁ ∪ R₁) ∪ (A₂ ∪ R₂) ∪ {q0, qk} = C ∪ (R₁ ∪ R₂) := by
        rw [← hx.1.2]; ext r; simp only [Finset.mem_union]; tauto
      have hcomp : connComp K ((A₁ ∪ R₁) ∪ (A₂ ∪ R₂) ∪ {q0, qk}) q0 = C := by
        rw [hun]
        exact connComp_eq_of_isConn_disjoint hC.2.1 hC.2.2.2 fun r hr q hq => by
          rcases Finset.mem_union.mp hr with hr1 | hr2
          · exact (Finset.mem_filter.mp (hx.2.1 hr1)).2 q hq
          · exact (Finset.mem_filter.mp (hx.2.2 hr2)).2 q hq
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr (Finset.union_subset (hx.1.1.1.trans hC.1) (hx.2.1.trans hExt_sub)),
         Finset.mem_powerset.mpr (Finset.union_subset (hx.1.1.2.trans hC.1) (hx.2.2.trans hExt_sub))⟩,
        by simp only [hcomp]; exact hC.2.2.1⟩, hcomp⟩
    · rcases x₁ with ⟨⟨A₁, A₂⟩, ⟨R₁, R₂⟩⟩
      rcases x₂ with ⟨⟨B₁, B₂⟩, ⟨T₁, T₂⟩⟩
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
        Finset.mem_powerset, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hx₁ hx₂
      have hdisjCE : Disjoint C (extPlaqs K C) := by
        rw [Finset.disjoint_left]
        intro r hrC hrE
        have hne : (cubePlaqLinks K r).Nonempty := by
          rw [← Finset.card_pos, cubePlaqLinks_card (hC.1 hrC)]; omega
        obtain ⟨ez, hez⟩ := hne
        exact Finset.disjoint_left.mp ((Finset.mem_filter.mp hrE).2 r hrC) hez hez
      have h1 : A₁ ∪ R₁ = B₁ ∪ T₁ := congrArg Prod.fst heq
      have h2 : A₂ ∪ R₂ = B₂ ∪ T₂ := congrArg Prod.snd heq
      have hAB1 : A₁ = B₁ := by
        have := congrArg (· ∩ C) h1
        simp only [Finset.union_inter_distrib_right,
          Finset.inter_eq_left.mpr hx₁.1.1.1, Finset.inter_eq_left.mpr hx₂.1.1.1,
          Finset.disjoint_iff_inter_eq_empty.mp ((hdisjCE.mono_right hx₁.2.1).symm),
          Finset.disjoint_iff_inter_eq_empty.mp ((hdisjCE.mono_right hx₂.2.1).symm),
          Finset.union_empty] at this
        exact this
      have hRT1 : R₁ = T₁ := by
        have := congrArg (· \ C) h1
        simp only [Finset.union_sdiff_distrib,
          Finset.sdiff_eq_empty_iff_subset.mpr hx₁.1.1.1,
          Finset.sdiff_eq_empty_iff_subset.mpr hx₂.1.1.1, Finset.empty_union,
          Finset.sdiff_eq_self_of_disjoint (hdisjCE.mono_right hx₁.2.1).symm,
          Finset.sdiff_eq_self_of_disjoint (hdisjCE.mono_right hx₂.2.1).symm] at this
        exact this
      have hAB2 : A₂ = B₂ := by
        have := congrArg (· ∩ C) h2
        simp only [Finset.union_inter_distrib_right,
          Finset.inter_eq_left.mpr hx₁.1.1.2, Finset.inter_eq_left.mpr hx₂.1.1.2,
          Finset.disjoint_iff_inter_eq_empty.mp ((hdisjCE.mono_right hx₁.2.2).symm),
          Finset.disjoint_iff_inter_eq_empty.mp ((hdisjCE.mono_right hx₂.2.2).symm),
          Finset.union_empty] at this
        exact this
      have hRT2 : R₂ = T₂ := by
        have := congrArg (· \ C) h2
        simp only [Finset.union_sdiff_distrib,
          Finset.sdiff_eq_empty_iff_subset.mpr hx₁.1.1.2,
          Finset.sdiff_eq_empty_iff_subset.mpr hx₂.1.1.2, Finset.empty_union,
          Finset.sdiff_eq_self_of_disjoint (hdisjCE.mono_right hx₁.2.2).symm,
          Finset.sdiff_eq_self_of_disjoint (hdisjCE.mono_right hx₂.2.2).symm] at this
        exact this
      simp only [hAB1, hAB2, hRT1, hRT2]
    · rcases p with ⟨S₁, S₂⟩
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
        Finset.mem_powerset] at hp
      refine ⟨((S₁ ∩ C, S₂ ∩ C), (S₁ \ C, S₂ \ C)), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
          Finset.mem_powerset, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
        refine ⟨⟨⟨Finset.inter_subset_right, Finset.inter_subset_right⟩, ?_⟩, ?_, ?_⟩
        · ext r
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ((⟨_, h⟩ | ⟨_, h⟩) | rfl | rfl)
            · exact h
            · exact h
            · exact hC.2.1
            · exact hC.2.2.1
          · intro hrC
            have hrU : r ∈ S₁ ∪ S₂ ∪ {q0, qk} := by
              rw [← hp.2] at hrC; exact connComp_subset hrC
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hrU
            rcases hrU with (h | h) | rfl | rfl
            · exact Or.inl (Or.inl ⟨h, hrC⟩)
            · exact Or.inl (Or.inr ⟨h, hrC⟩)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
        · intro r hr
          rw [Finset.mem_sdiff] at hr
          refine Finset.mem_filter.mpr ⟨hp.1.1.1 hr.1, fun q hq => ?_⟩
          have hq' : q ∈ connComp K (S₁ ∪ S₂ ∪ {q0, qk}) q0 := hp.2.symm ▸ hq
          have hr' : r ∈ (S₁ ∪ S₂ ∪ {q0, qk}) \ connComp K (S₁ ∪ S₂ ∪ {q0, qk}) q0 :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hr.1),
              by rw [hp.2]; exact hr.2⟩
          exact (connComp_disjoint_outside hq' hr').symm
        · intro r hr
          rw [Finset.mem_sdiff] at hr
          refine Finset.mem_filter.mpr ⟨hp.1.1.2 hr.1, fun q hq => ?_⟩
          have hq' : q ∈ connComp K (S₁ ∪ S₂ ∪ {q0, qk}) q0 := hp.2.symm ▸ hq
          have hr' : r ∈ (S₁ ∪ S₂ ∪ {q0, qk}) \ connComp K (S₁ ∪ S₂ ∪ {q0, qk}) q0 :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hr.1),
              by rw [hp.2]; exact hr.2⟩
          exact (connComp_disjoint_outside hq' hr').symm
      · exact Prod.ext
          (by ext r; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto)
          (by ext r; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto)
  rw [hfib_sum]
  have hinner_eq : ∀ a ∈ InnerPairs C,
      ∑ R ∈ ExtP, twoRepInt K β q0 qk (a.1 ∪ R.1) (a.2 ∪ R.2) =
        twoRepInt K β q0 qk a.1 a.2 *
          ((c0 β)⁻¹ ^ (extPlaqs K C).card *
            ∫ W, Real.exp (β * ∑ r ∈ extPlaqs K C, cubePlaqVal K r W) ∂piHaar (CubeLink K)) ^ 2 := by
    intro a ha
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at ha
    have hterm : ∀ R ∈ ExtP, twoRepInt K β q0 qk (a.1 ∪ R.1) (a.2 ∪ R.2) =
        twoRepInt K β q0 qk a.1 a.2 *
          (∫ W, ∏ r ∈ R.1, phiPlaq K β r W ∂piHaar (CubeLink K)) *
          (∫ W, ∏ r ∈ R.2, phiPlaq K β r W ∂piHaar (CubeLink K)) := by
      intro R hR
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hR
      exact twoRepInt_union_ext β hC.1 hC.2.1 hC.2.2.1 ha.1.1 ha.1.2 hR.1 hR.2
    rw [Finset.sum_congr rfl hterm, Finset.sum_product]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    have hExtSum := sum_powerset_phiPlaq_integral β (extPlaqs K C)
      (F := fun _ => (1 : ℝ)) measurable_const (MF := 1) (fun _ => by simp)
    simp only [one_mul] at hExtSum
    rw [hExtSum]; ring
  rw [Finset.sum_congr rfl hinner_eq, ← Finset.sum_mul]
  have hcard_add : (Q \ extPlaqs K C).card + (extPlaqs K C).card = Q.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hc_pow : c0 β ^ Q.card * (c0 β)⁻¹ ^ (extPlaqs K C).card =
      c0 β ^ (Q \ extPlaqs K C).card := by
    rw [← hcard_add, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ (c0_pos β).ne', one_pow, mul_one]
  have hsq_eq : (c0 β ^ Q.card / ZK) ^ 2 *
      ((c0 β)⁻¹ ^ (extPlaqs K C).card *
        ∫ W, Real.exp (β * ∑ r ∈ extPlaqs K C, cubePlaqVal K r W) ∂piHaar (CubeLink K)) ^ 2 =
      (c0 β ^ (Q \ extPlaqs K C).card *
        ((∫ W, Real.exp (β * ∑ r ∈ extPlaqs K C, cubePlaqVal K r W) ∂piHaar (CubeLink K)) / ZK)) ^ 2 := by
    rw [← mul_pow]
    congr 1
    calc (c0 β ^ Q.card / ZK) * ((c0 β)⁻¹ ^ (extPlaqs K C).card *
            ∫ W, Real.exp (β * ∑ r ∈ extPlaqs K C, cubePlaqVal K r W) ∂piHaar (CubeLink K))
        = (c0 β ^ Q.card * (c0 β)⁻¹ ^ (extPlaqs K C).card) *
            ((∫ W, Real.exp (β * ∑ r ∈ extPlaqs K C, cubePlaqVal K r W) ∂piHaar (CubeLink K)) / ZK) := by
            ring
      _ = _ := by rw [hc_pow]
  calc (c0 β ^ Q.card / ZK) ^ 2 *
          ((∑ a ∈ InnerPairs C, twoRepInt K β q0 qk a.1 a.2) *
            ((c0 β)⁻¹ ^ (extPlaqs K C).card *
              ∫ W, Real.exp (β * ∑ r ∈ extPlaqs K C, cubePlaqVal K r W) ∂piHaar (CubeLink K)) ^ 2)
      = ((c0 β ^ Q.card / ZK) ^ 2 *
          ((c0 β)⁻¹ ^ (extPlaqs K C).card *
            ∫ W, Real.exp (β * ∑ r ∈ extPlaqs K C, cubePlaqVal K r W) ∂piHaar (CubeLink K)) ^ 2) *
          ∑ a ∈ InnerPairs C, twoRepInt K β q0 qk a.1 a.2 := by ring
    _ = _ := by rw [hsq_eq]

theorem wilsonCubeCov_diag_upper {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k + 1 ≤ K)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 27648) :
    |wilsonCubeCov K β originSpatialPlaq (diagSpatialPlaq k)| ≤
      8 * (6912 : ℝ) ^ 2 * (13824 * β) ^ (6 * k) := by
  have hK1 : 1 ≤ K := by omega
  let q0 := q0Cube K hK1
  let qk := qkCube K k hkK
  have hq0_mem : q0 ∈ cubePlaqSet K := q0Cube_mem K hK1
  have hqk_mem : qk ∈ cubePlaqSet K := qkCube_mem K k hkK
  have hq0_val : ∀ W, plaqNormTraceZ4 originSpatialPlaq (extendCubeConfig K W) = cubePlaqVal K q0 W := by
    intro W; unfold plaqNormTraceZ4 originSpatialPlaq cubePlaqVal q0 q0Cube unitPlaq0 mkCubePlaq
    simp [cubeToZ4_z4ToCube]
  have hqk_val : ∀ W, plaqNormTraceZ4 (diagSpatialPlaq k) (extendCubeConfig K W) = cubePlaqVal K qk W := by
    intro W; unfold plaqNormTraceZ4 diagSpatialPlaq cubePlaqVal qk qkCube mkCubePlaq
    simp [cubeToZ4_z4ToCube]

  let Q := cubePlaqSet K
  let ZK := gibbsPartition (wilsonCubeAction K β)
  have hZK_pos : 0 < ZK := gibbsPartition_pos (measurable_wilsonCubeAction K β) (bounded_wilsonCubeAction K β)
  have hcov_eq : wilsonCubeCov K β originSpatialPlaq (diagSpatialPlaq k) =
      (c0 β ^ Q.card / ZK) ^ 2 *
        ∑ p ∈ Q.powerset ×ˢ Q.powerset, twoRepInt K β q0 qk p.1 p.2 := by
    have hE_expand : ∀ {F : (CubeLink K → SU2) → ℝ} (hFm : Measurable F) {MF : ℝ} (hFb : ∀ W, |F W| ≤ MF),
        (∫ W, F W * Real.exp (wilsonCubeAction K β W) ∂piHaar (CubeLink K)) =
          c0 β ^ Q.card * ∑ S ∈ Q.powerset, ∫ W, F W * ∏ r ∈ S, phiPlaq K β r W ∂piHaar (CubeLink K) := by
      intro F hFm MF hFb
      simp_rw [wilsonCubeAction_eq_mul_sum]
      have h := sum_powerset_phiPlaq_integral β Q hFm hFb
      rw [h, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (c0_pos β).ne', one_pow, one_mul]
    have hZ_eq : ZK = ∫ W, (1 : ℝ) * Real.exp (wilsonCubeAction K β W) ∂piHaar (CubeLink K) := by
      simp [ZK, gibbsPartition, gibbsWeight]
    have h1 := hE_expand (F := fun W => cubePlaqVal K q0 W * cubePlaqVal K qk W)
      ((measurable_cubePlaqVal K q0).mul (measurable_cubePlaqVal K qk)) (MF := 1)
      (fun W => by
        rw [abs_mul]
        calc |cubePlaqVal K q0 W| * |cubePlaqVal K qk W| ≤ 1 * 1 :=
              mul_le_mul (abs_cubePlaqVal_le_one _ _ _) (abs_cubePlaqVal_le_one _ _ _) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1)
    have h2 := hE_expand measurable_const (F := fun _ => (1 : ℝ)) (MF := 1) (fun _ => by simp)
    simp only [one_mul] at h2
    have h3 := hE_expand (measurable_cubePlaqVal K q0) (MF := 1) (abs_cubePlaqVal_le_one K q0)
    have h4 := hE_expand (measurable_cubePlaqVal K qk) (MF := 1) (abs_cubePlaqVal_le_one K qk)
    unfold wilsonCubeCov wilsonCubeExpect gibbsExpect gibbsWeight
    simp_rw [hq0_val, hqk_val]
    change ZK⁻¹ * (∫ W, cubePlaqVal K q0 W * cubePlaqVal K qk W * Real.exp (wilsonCubeAction K β W)
        ∂piHaar (CubeLink K)) -
      (ZK⁻¹ * (∫ W, cubePlaqVal K q0 W * Real.exp (wilsonCubeAction K β W) ∂piHaar (CubeLink K))) *
      (ZK⁻¹ * (∫ W, cubePlaqVal K qk W * Real.exp (wilsonCubeAction K β W) ∂piHaar (CubeLink K))) = _
    have hprod_sum : ∑ p ∈ Q.powerset ×ˢ Q.powerset, twoRepInt K β q0 qk p.1 p.2 =
        (∑ S₁ ∈ Q.powerset, ∫ W, cubePlaqVal K q0 W * cubePlaqVal K qk W * ∏ r ∈ S₁, phiPlaq K β r W
          ∂piHaar (CubeLink K)) *
        (∑ S₂ ∈ Q.powerset, ∫ W, ∏ r ∈ S₂, phiPlaq K β r W ∂piHaar (CubeLink K)) -
        (∑ S₁ ∈ Q.powerset, ∫ W, cubePlaqVal K q0 W * ∏ r ∈ S₁, phiPlaq K β r W ∂piHaar (CubeLink K)) *
        (∑ S₂ ∈ Q.powerset, ∫ W, cubePlaqVal K qk W * ∏ r ∈ S₂, phiPlaq K β r W ∂piHaar (CubeLink K)) := by
      rw [Finset.sum_product]
      simp_rw [twoRepInt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hprod_sum, h1, h3, h4]
    have hZ_sum : ZK = c0 β ^ Q.card * ∑ S₂ ∈ Q.powerset, ∫ W, ∏ r ∈ S₂, phiPlaq K β r W ∂piHaar (CubeLink K) := by
      rw [hZ_eq]; simpa only [one_mul] using h2
    have hsum2 : (∑ S₂ ∈ Q.powerset, ∫ W, ∏ r ∈ S₂, phiPlaq K β r W ∂piHaar (CubeLink K)) =
        (c0 β ^ Q.card)⁻¹ * ZK := by
      rw [hZ_sum, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (c0_pos β).ne'), one_mul]
    rw [hsum2]
    have hc_ne : c0 β ^ Q.card ≠ 0 := pow_ne_zero _ (c0_pos β).ne'
    field_simp [hZK_pos.ne', hc_ne]

  let isConnPair : Finset (CubePlaq K) × Finset (CubePlaq K) → Prop :=
    fun p => qk ∈ connComp K (p.1 ∪ p.2 ∪ {q0, qk}) q0
  let ConnClusters : Finset (Finset (CubePlaq K)) :=
    Q.powerset.filter fun C => q0 ∈ C ∧ qk ∈ C ∧ IsConn (plaqAdj K) C
  let InnerPairs (C : Finset (CubePlaq K)) : Finset (Finset (CubePlaq K) × Finset (CubePlaq K)) :=
    (C.powerset ×ˢ C.powerset).filter fun a => a.1 ∪ a.2 ∪ {q0, qk} = C
  let ConnPairs := (Q.powerset ×ˢ Q.powerset).filter isConnPair
  have hdisc_zero :
      ∑ p ∈ (Q.powerset ×ˢ Q.powerset).filter (fun p => ¬ isConnPair p),
        twoRepInt K β q0 qk p.1 p.2 = 0 :=
    twoRep_disc_sum_zero β hq0_mem hqk_mem
  have hsum_split : ∑ p ∈ Q.powerset ×ˢ Q.powerset, twoRepInt K β q0 qk p.1 p.2 =
      ∑ p ∈ ConnPairs, twoRepInt K β q0 qk p.1 p.2 := by
    have hpart := Finset.sum_filter_add_sum_filter_not (Q.powerset ×ˢ Q.powerset) isConnPair
      (fun p => twoRepInt K β q0 qk p.1 p.2)
    rw [hdisc_zero, add_zero] at hpart
    exact hpart.symm
  have hresum : (c0 β ^ Q.card / ZK) ^ 2 * ∑ p ∈ ConnPairs, twoRepInt K β q0 qk p.1 p.2 =
      ∑ C ∈ ConnClusters,
        (c0 β ^ (Q \ extPlaqs K C).card *
          ((∫ W, Real.exp (β * ∑ r ∈ extPlaqs K C, cubePlaqVal K r W) ∂piHaar (CubeLink K)) / ZK)) ^ 2 *
          ∑ a ∈ InnerPairs C, twoRepInt K β q0 qk a.1 a.2 := by
    convert twoRep_conn_resum β hq0_mem hqk_mem ZK

  have hβ_le_half : β ≤ 1 / 2 := by linarith
  have hβ_le_96 : β ≤ 1 / 96 := by linarith
  have hratio_bd : ∀ C ∈ ConnClusters,
      (c0 β ^ (Q \ extPlaqs K C).card *
        ((∫ W, Real.exp (β * ∑ r ∈ extPlaqs K C, cubePlaqVal K r W) ∂piHaar (CubeLink K)) / ZK)) ^ 2 ≤
        (3 : ℝ) ^ C.card := by
    intro C hC
    simp only [ConnClusters, Finset.mem_filter, Finset.mem_powerset] at hC
    let Scomp := Q \ extPlaqs K C
    have hZ_ext_le : (∫ W, Real.exp (β * ∑ r ∈ extPlaqs K C, cubePlaqVal K r W) ∂piHaar (CubeLink K)) ≤
        Real.exp (β * (Scomp.card : ℝ)) * ZK := by
      have hle_pt : ∀ W : CubeLink K → SU2,
          Real.exp (β * ∑ r ∈ extPlaqs K C, cubePlaqVal K r W) ≤
            Real.exp (β * (Scomp.card : ℝ)) * Real.exp (wilsonCubeAction K β W) := by
        intro W
        rw [← Real.exp_add, wilsonCubeAction_eq_mul_sum]
        refine Real.exp_le_exp.mpr ?_
        have hsplit : ∑ r ∈ Q, cubePlaqVal K r W =
            (∑ r ∈ extPlaqs K C, cubePlaqVal K r W) + (∑ r ∈ Scomp, cubePlaqVal K r W) := by
          have hsub : extPlaqs K C ⊆ Q := Finset.filter_subset _ _
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
        have hcomp_lo : -(Scomp.card : ℝ) ≤ ∑ r ∈ Scomp, cubePlaqVal K r W := by
          calc -(Scomp.card : ℝ) = ∑ _r ∈ Scomp, (-1 : ℝ) := by simp
            _ ≤ ∑ r ∈ Scomp, cubePlaqVal K r W :=
                  Finset.sum_le_sum fun r _ => (abs_le.mp (abs_cubePlaqVal_le_one K r W)).1
        rw [hsplit]
        nlinarith
      have hint1 : Integrable (fun W => Real.exp (β * ∑ r ∈ extPlaqs K C, cubePlaqVal K r W))
          (piHaar (CubeLink K)) :=
        Integrable.of_bound
          (Real.continuous_exp.measurable.comp (measurable_const.mul
            (Finset.measurable_sum _ fun r _ => measurable_cubePlaqVal K r))).aestronglyMeasurable
          (Real.exp (β * ((extPlaqs K C).card : ℝ)))
          (ae_of_all _ fun W => by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            refine Real.exp_le_exp.mpr ?_
            have hle : ∑ r ∈ extPlaqs K C, cubePlaqVal K r W ≤ ((extPlaqs K C).card : ℝ) := by
              calc ∑ r ∈ extPlaqs K C, cubePlaqVal K r W ≤ ∑ _r ∈ extPlaqs K C, (1 : ℝ) :=
                    Finset.sum_le_sum fun r _ => (abs_le.mp (abs_cubePlaqVal_le_one K r W)).2
                _ = ((extPlaqs K C).card : ℝ) := by simp
            nlinarith)
      have hint2 : Integrable (fun W => Real.exp (β * (Scomp.card : ℝ)) * Real.exp (wilsonCubeAction K β W))
          (piHaar (CubeLink K)) := by
        obtain ⟨M, hM⟩ := bounded_wilsonCubeAction K β
        exact (Integrable.of_bound
          (Real.continuous_exp.measurable.comp (measurable_wilsonCubeAction K β)).aestronglyMeasurable
          (Real.exp M) (ae_of_all _ fun W => by
            dsimp only [Function.comp_apply]
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (hM W)))).const_mul _
      have hmono := integral_mono hint1 hint2 hle_pt
      rw [integral_const_mul] at hmono
      exact hmono
    have hZ_div : (∫ W, Real.exp (β * ∑ r ∈ extPlaqs K C, cubePlaqVal K r W) ∂piHaar (CubeLink K)) / ZK ≤
        Real.exp (β * (Scomp.card : ℝ)) :=
      (div_le_iff₀ hZK_pos).mpr hZ_ext_le
    have hc_le : c0 β ^ Scomp.card ≤ Real.exp (β * (Scomp.card : ℝ)) := by
      calc c0 β ^ Scomp.card ≤ Real.exp β ^ Scomp.card :=
            pow_le_pow_left₀ (c0_pos β).le (c0_le_exp hβ0.le) _
        _ = Real.exp (β * (Scomp.card : ℝ)) := by rw [← Real.exp_natCast_mul, mul_comm]
    have hcard_le : (Scomp.card : ℝ) ≤ 24 * (C.card : ℝ) := by exact_mod_cast extPlaqs_sdiff_card_le hC.1
    have hbase_nn : 0 ≤ c0 β ^ Scomp.card *
        ((∫ W, Real.exp (β * ∑ r ∈ extPlaqs K C, cubePlaqVal K r W) ∂piHaar (CubeLink K)) / ZK) := by
      refine mul_nonneg (pow_nonneg (c0_pos β).le _) (div_nonneg ?_ hZK_pos.le)
      exact integral_nonneg fun _ => (Real.exp_pos _).le
    have hbase_le : c0 β ^ Scomp.card *
        ((∫ W, Real.exp (β * ∑ r ∈ extPlaqs K C, cubePlaqVal K r W) ∂piHaar (CubeLink K)) / ZK) ≤
        Real.exp (2 * β * (Scomp.card : ℝ)) := by
      calc _ ≤ Real.exp (β * (Scomp.card : ℝ)) * Real.exp (β * (Scomp.card : ℝ)) :=
            mul_le_mul hc_le hZ_div (div_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le) hZK_pos.le)
              (Real.exp_pos _).le
        _ = Real.exp (2 * β * (Scomp.card : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    have hexp_half_le3 : Real.exp (1 / 2 : ℝ) ≤ 3 := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      rw [Real.exp_neg] at h1
      have hpos := Real.exp_pos (1 / 2 : ℝ)
      have hmul := mul_le_mul_of_nonneg_left h1 hpos.le
      rw [mul_inv_cancel₀ hpos.ne'] at hmul
      linarith
    have hC_nn : (0 : ℝ) ≤ (C.card : ℝ) := Nat.cast_nonneg _
    calc (c0 β ^ Scomp.card *
            ((∫ W, Real.exp (β * ∑ r ∈ extPlaqs K C, cubePlaqVal K r W) ∂piHaar (CubeLink K)) / ZK)) ^ 2
        ≤ (Real.exp (2 * β * (Scomp.card : ℝ))) ^ 2 :=
          pow_le_pow_left₀ hbase_nn hbase_le 2
      _ = Real.exp (4 * β * (Scomp.card : ℝ)) := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      _ ≤ Real.exp ((C.card : ℝ) * (1 / 2 : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
      _ = (Real.exp (1 / 2 : ℝ)) ^ C.card := by rw [Real.exp_natCast_mul]
      _ ≤ (3 : ℝ) ^ C.card := pow_le_pow_left₀ (Real.exp_pos _).le hexp_half_le3 _

  have hcluster_bd : ∀ C ∈ ConnClusters,
      |(c0 β ^ (Q \ extPlaqs K C).card *
        ((∫ W, Real.exp (β * ∑ r ∈ extPlaqs K C, cubePlaqVal K r W) ∂piHaar (CubeLink K)) / ZK)) ^ 2 *
          ∑ a ∈ InnerPairs C, twoRepInt K β q0 qk a.1 a.2| ≤
        if 6 * k ≤ C.card then
          (3 : ℝ) ^ C.card * (4 : ℝ) ^ C.card * (2 * (2 * β) ^ (max (6 * k) (C.card - 2)))
        else 0 := by
    intro C hC
    rw [Finset.mem_filter, Finset.mem_powerset] at hC
    have hpair_bd : ∀ a ∈ InnerPairs C,
        |twoRepInt K β q0 qk a.1 a.2| ≤
          if 6 * k ≤ C.card then 2 * (2 * β) ^ (max (6 * k) (C.card - 2)) else 0 := by
      intro a ha
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at ha
      by_cases h0 : twoRepInt K β q0 qk a.1 a.2 = 0
      · rw [h0, abs_zero]; split_ifs <;> positivity
      · have hS_sub : a.1 ∪ a.2 ⊆ Q := (Finset.union_subset ha.1.1 ha.1.2).trans hC.1
        have hconn_a : ReachIn (plaqAdj K) (a.1 ∪ a.2 ∪ {q0, qk}) q0 qk := by
          rw [ha.2]; exact hC.2.2.2 q0 hC.2.1 qk hC.2.2.1
        have hdeg_a : ∀ ez : LinkZ4, ez ∉ cubePlaqLinks K q0 → ez ∉ cubePlaqLinks K qk →
            (∃ q ∈ a.1 ∪ a.2, ez ∈ cubePlaqLinks K q) →
            2 ≤ ((a.1 ∪ a.2).filter fun q => ez ∈ cubePlaqLinks K q).card := by
          intro ez hnot0 hnotk ⟨q, hq, hqez⟩
          have hpos : 0 < ((a.1 ∪ a.2).filter fun r => ez ∈ cubePlaqLinks K r).card :=
            Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hqez⟩⟩
          by_contra hlt2
          have heq1 : ((a.1 ∪ a.2).filter fun r => ez ∈ cubePlaqLinks K r).card = 1 := by omega
          exact h0 (twoRepInt_eq_zero_of_unique_link β hq0_mem hqk_mem
            (ha.1.1.trans hC.1) (ha.1.2.trans hC.1) hnot0 hnotk heq1)
        have h6k_union : 6 * k ≤ (a.1 ∪ a.2).card :=
          diag_slab_plaq_card_lower hk1 hkK hS_sub hconn_a hdeg_a
        have h6k_C : 6 * k ≤ C.card := h6k_union.trans (Finset.card_le_card (Finset.union_subset ha.1.1 ha.1.2))
        have h6k_sum : 6 * k ≤ a.1.card + a.2.card := h6k_union.trans (Finset.card_union_le a.1 a.2)
        have hC_sum : C.card - 2 ≤ a.1.card + a.2.card := by
          have hle : C.card ≤ (a.1 ∪ a.2).card + ({q0, qk} : Finset _).card := by
            rw [← ha.2]; exact Finset.card_union_le _ _
          have h2 : ({q0, qk} : Finset _).card ≤ 2 := Finset.card_le_two
          have hu : (a.1 ∪ a.2).card ≤ a.1.card + a.2.card := Finset.card_union_le _ _
          omega
        have hmax_le : max (6 * k) (C.card - 2) ≤ a.1.card + a.2.card := max_le h6k_sum hC_sum
        simp only [h6k_C, ↓reduceIte]
        have h2β_le1 : 2 * β ≤ 1 := by linarith
        calc |twoRepInt K β q0 qk a.1 a.2|
            ≤ 2 * (2 * β) ^ (a.1.card + a.2.card) := abs_twoRepInt_le hβ0.le hβ_le_half q0 qk a.1 a.2
          _ ≤ 2 * (2 * β) ^ (max (6 * k) (C.card - 2)) :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_of_le_one (by positivity) h2β_le1 hmax_le) (by norm_num)
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    by_cases h6k : 6 * k ≤ C.card
    · simp only [h6k, ↓reduceIte] at hpair_bd ⊢
      have hcard_inner : ((InnerPairs C).card : ℝ) ≤ (4 : ℝ) ^ C.card := by
        have hle : (InnerPairs C).card ≤ (C.powerset ×ˢ C.powerset).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        have hpow : ((C.powerset ×ˢ C.powerset).card : ℝ) = (4 : ℝ) ^ C.card := by
          rw [Finset.card_product, Finset.card_powerset]
          push_cast
          rw [← mul_pow]; norm_num
        exact_mod_cast (show ((InnerPairs C).card : ℝ) ≤ ((C.powerset ×ˢ C.powerset).card : ℝ) by
          exact_mod_cast hle).trans_eq hpow
      have hsum_le : |∑ a ∈ InnerPairs C, twoRepInt K β q0 qk a.1 a.2| ≤
          (4 : ℝ) ^ C.card * (2 * (2 * β) ^ max (6 * k) (C.card - 2)) := by
        calc |∑ a ∈ InnerPairs C, twoRepInt K β q0 qk a.1 a.2|
            ≤ ∑ a ∈ InnerPairs C, |twoRepInt K β q0 qk a.1 a.2| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _a ∈ InnerPairs C, (2 * (2 * β) ^ max (6 * k) (C.card - 2)) :=
                Finset.sum_le_sum hpair_bd
          _ = ((InnerPairs C).card : ℝ) * (2 * (2 * β) ^ max (6 * k) (C.card - 2)) := by
                simp
          _ ≤ (4 : ℝ) ^ C.card * (2 * (2 * β) ^ max (6 * k) (C.card - 2)) :=
                mul_le_mul_of_nonneg_right hcard_inner (by positivity)
      calc _ ≤ (3 : ℝ) ^ C.card * ((4 : ℝ) ^ C.card * (2 * (2 * β) ^ max (6 * k) (C.card - 2))) :=
            mul_le_mul (hratio_bd C (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hC.1, hC.2⟩))
              hsum_le (abs_nonneg _) (by positivity)
        _ = (3 : ℝ) ^ C.card * (4 : ℝ) ^ C.card * (2 * (2 * β) ^ max (6 * k) (C.card - 2)) := by ring
    · simp only [h6k, ↓reduceIte] at hpair_bd ⊢
      have hzero_sum : ∑ a ∈ InnerPairs C, twoRepInt K β q0 qk a.1 a.2 = 0 :=
        Finset.sum_eq_zero fun a ha => abs_nonpos_iff.mp (hpair_bd a ha)
      simp [hzero_sum]

  rw [hcov_eq, hsum_split, hresum]
  have habs_tot :
      |∑ C ∈ ConnClusters,
          (c0 β ^ (Q \ extPlaqs K C).card *
            ((∫ W, Real.exp (β * ∑ r ∈ extPlaqs K C, cubePlaqVal K r W) ∂piHaar (CubeLink K)) / ZK)) ^ 2 *
            ∑ a ∈ InnerPairs C, twoRepInt K β q0 qk a.1 a.2| ≤
      ∑ m ∈ Finset.range (Q.card + 1),
        if 6 * k ≤ m then
          (2 : ℝ) * (6912 : ℝ) ^ m * (2 * β) ^ (max (6 * k) (m - 2))
        else 0 := by
    have hmap_sz : ∀ C ∈ ConnClusters, C.card ∈ Finset.range (Q.card + 1) := by
      intro C hC
      rw [Finset.mem_filter, Finset.mem_powerset] at hC
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card hC.1))
    calc |∑ C ∈ ConnClusters,
            (c0 β ^ (Q \ extPlaqs K C).card *
              ((∫ W, Real.exp (β * ∑ r ∈ extPlaqs K C, cubePlaqVal K r W) ∂piHaar (CubeLink K)) / ZK)) ^ 2 *
              ∑ a ∈ InnerPairs C, twoRepInt K β q0 qk a.1 a.2|
        ≤ ∑ C ∈ ConnClusters,
            |(c0 β ^ (Q \ extPlaqs K C).card *
              ((∫ W, Real.exp (β * ∑ r ∈ extPlaqs K C, cubePlaqVal K r W) ∂piHaar (CubeLink K)) / ZK)) ^ 2 *
              ∑ a ∈ InnerPairs C, twoRepInt K β q0 qk a.1 a.2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ C ∈ ConnClusters, (if 6 * k ≤ C.card then
            (3 : ℝ) ^ C.card * (4 : ℝ) ^ C.card * (2 * (2 * β) ^ max (6 * k) (C.card - 2))
            else 0) := Finset.sum_le_sum hcluster_bd
      _ = ∑ m ∈ Finset.range (Q.card + 1),
            ∑ C ∈ ConnClusters.filter (fun C => C.card = m),
              (if 6 * k ≤ C.card then
                (3 : ℝ) ^ C.card * (4 : ℝ) ^ C.card * (2 * (2 * β) ^ max (6 * k) (C.card - 2))
               else 0) := (Finset.sum_fiberwise_of_maps_to hmap_sz _).symm
      _ ≤ ∑ m ∈ Finset.range (Q.card + 1),
            if 6 * k ≤ m then (2 : ℝ) * (6912 : ℝ) ^ m * (2 * β) ^ max (6 * k) (m - 2) else 0 := by
          refine Finset.sum_le_sum fun m _ => ?_
          by_cases hm6 : 6 * k ≤ m
          · simp only [hm6, ↓reduceIte]
            have hconst : ∀ C ∈ ConnClusters.filter (fun C => C.card = m),
                (if 6 * k ≤ C.card then
                  (3 : ℝ) ^ C.card * (4 : ℝ) ^ C.card * (2 * (2 * β) ^ max (6 * k) (C.card - 2))
                else 0) =
                (3 : ℝ) ^ m * (4 : ℝ) ^ m * (2 * (2 * β) ^ max (6 * k) (m - 2)) := by
              intro C hC
              have hCm : C.card = m := (Finset.mem_filter.mp hC).2
              simp [hCm, hm6]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
            have hm1 : 1 ≤ m := by omega
            have hsub_cl : ConnClusters.filter (fun C => C.card = m) ⊆
                Q.powerset.filter fun C => q0 ∈ C ∧ C.card = m ∧ IsConn (plaqAdj K) C := by
              intro C hC
              simp only [ConnClusters, Finset.mem_filter] at hC ⊢
              exact ⟨hC.1.1, hC.1.2.1, hC.2, hC.1.2.2.2⟩
            have hcnt : ((ConnClusters.filter (fun C => C.card = m)).card : ℝ) ≤ (576 : ℝ) ^ m := by
              have h1 : (ConnClusters.filter (fun C => C.card = m)).card ≤ 24 ^ (2 * (m - 1)) :=
                (Finset.card_le_card hsub_cl).trans (cube_connected_clusters_card_le K hq0_mem hm1)
              have h2 : 24 ^ (2 * (m - 1)) ≤ 24 ^ (2 * m) :=
                Nat.pow_le_pow_right (by omega) (by omega)
              have h3 : (24 ^ (2 * m) : ℕ) = 576 ^ m := by rw [pow_mul]; norm_num
              exact_mod_cast (h1.trans h2).trans_eq h3
            calc ((ConnClusters.filter (fun C => C.card = m)).card : ℝ) *
                  ((3 : ℝ) ^ m * (4 : ℝ) ^ m * (2 * (2 * β) ^ max (6 * k) (m - 2)))
                ≤ (576 : ℝ) ^ m * ((3 : ℝ) ^ m * (4 : ℝ) ^ m * (2 * (2 * β) ^ max (6 * k) (m - 2))) :=
                  mul_le_mul_of_nonneg_right hcnt (by positivity)
              _ = (2 : ℝ) * (6912 : ℝ) ^ m * (2 * β) ^ max (6 * k) (m - 2) := by
                  have h6912 : (576 : ℝ) ^ m * ((3 : ℝ) ^ m * (4 : ℝ) ^ m) = (6912 : ℝ) ^ m := by
                    rw [← mul_pow, ← mul_pow]; norm_num
                  calc (576 : ℝ) ^ m * ((3 : ℝ) ^ m * (4 : ℝ) ^ m *
                          (2 * (2 * β) ^ max (6 * k) (m - 2)))
                      = ((576 : ℝ) ^ m * ((3 : ℝ) ^ m * (4 : ℝ) ^ m)) *
                          (2 * (2 * β) ^ max (6 * k) (m - 2)) := by ring
                    _ = (6912 : ℝ) ^ m * (2 * (2 * β) ^ max (6 * k) (m - 2)) := by rw [h6912]
                    _ = (2 : ℝ) * (6912 : ℝ) ^ m * (2 * β) ^ max (6 * k) (m - 2) := by ring
          · simp only [hm6, ↓reduceIte]
            have hz : ∑ C ∈ ConnClusters.filter (fun C => C.card = m),
                (if 6 * k ≤ C.card then
                  (3 : ℝ) ^ C.card * (4 : ℝ) ^ C.card * (2 * (2 * β) ^ max (6 * k) (C.card - 2))
                else 0) = 0 :=
              Finset.sum_eq_zero fun C hC => by simp [(Finset.mem_filter.mp hC).2, hm6]
            linarith

  have hgeom : (∑ m ∈ Finset.range (Q.card + 1),
      if 6 * k ≤ m then (2 : ℝ) * (6912 : ℝ) ^ m * (2 * β) ^ max (6 * k) (m - 2) else 0) ≤
      8 * (6912 : ℝ) ^ 2 * (13824 * β) ^ (6 * k) := by
    let term (m : ℕ) : ℝ :=
      if 6 * k ≤ m then (2 : ℝ) * (6912 : ℝ) ^ m * (2 * β) ^ max (6 * k) (m - 2) else 0
    have hterm_nn : ∀ m, 0 ≤ term m := fun m => by dsimp only [term]; split_ifs <;> positivity

    have hsplit_sum : ∑ m ∈ Finset.range (Q.card + 1), term m =
        (∑ m ∈ (Finset.range (Q.card + 1)).filter (· ≤ 6 * k + 2), term m) +
        (∑ m ∈ (Finset.range (Q.card + 1)).filter (fun m => ¬ m ≤ 6 * k + 2), term m) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit_sum]
    have hhead : (∑ m ∈ (Finset.range (Q.card + 1)).filter (· ≤ 6 * k + 2), term m) ≤
        6 * (6912 : ℝ) ^ 2 * (13824 * β) ^ (6 * k) := by
      have hsub3 : (Finset.range (Q.card + 1)).filter (fun m => 6 * k ≤ m ∧ m ≤ 6 * k + 2) ⊆
          ({6 * k, 6 * k + 1, 6 * k + 2} : Finset ℕ) := by
        intro m hm
        rw [Finset.mem_filter] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hfilt_eq : ∑ m ∈ (Finset.range (Q.card + 1)).filter (· ≤ 6 * k + 2), term m =
          ∑ m ∈ (Finset.range (Q.card + 1)).filter (fun m => 6 * k ≤ m ∧ m ≤ 6 * k + 2), term m := by
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases h1 : m ≤ 6 * k + 2 <;> by_cases h2 : 6 * k ≤ m <;> simp [term, h1, h2]
      rw [hfilt_eq]
      have hle_each : ∀ m ∈ ({6 * k, 6 * k + 1, 6 * k + 2} : Finset ℕ),
          term m ≤ 2 * (6912 : ℝ) ^ 2 * (13824 * β) ^ (6 * k) := by
        intro m hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        have hm_lo : 6 * k ≤ m := by rcases hm with rfl | rfl | rfl <;> omega
        have hm_hi : m ≤ 6 * k + 2 := by rcases hm with rfl | rfl | rfl <;> omega
        have hmax : max (6 * k) (m - 2) = 6 * k := max_eq_left (by omega)
        simp only [term, hm_lo, ↓reduceIte, hmax]
        have hpow_le : (6912 : ℝ) ^ m ≤ (6912 : ℝ) ^ (6 * k + 2) :=
          pow_le_pow_right₀ (by norm_num) hm_hi
        have hrew : 2 * (6912 : ℝ) ^ (6 * k + 2) * (2 * β) ^ (6 * k) =
            2 * (6912 : ℝ) ^ 2 * (13824 * β) ^ (6 * k) := by
          rw [pow_add, mul_pow, mul_pow]
          have h13 : (13824 : ℝ) ^ (6 * k) = (6912 : ℝ) ^ (6 * k) * (2 : ℝ) ^ (6 * k) := by
            rw [← mul_pow]; norm_num
          rw [h13]; ring
        calc (2 : ℝ) * (6912 : ℝ) ^ m * (2 * β) ^ (6 * k)
            ≤ 2 * (6912 : ℝ) ^ (6 * k + 2) * (2 * β) ^ (6 * k) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) (by positivity)
          _ = 2 * (6912 : ℝ) ^ 2 * (13824 * β) ^ (6 * k) := hrew
      calc ∑ m ∈ (Finset.range (Q.card + 1)).filter (fun m => 6 * k ≤ m ∧ m ≤ 6 * k + 2), term m
          ≤ ∑ m ∈ ({6 * k, 6 * k + 1, 6 * k + 2} : Finset ℕ), term m :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub3 fun m _ _ => hterm_nn m
        _ ≤ ∑ _m ∈ ({6 * k, 6 * k + 1, 6 * k + 2} : Finset ℕ),
              (2 * (6912 : ℝ) ^ 2 * (13824 * β) ^ (6 * k)) := Finset.sum_le_sum hle_each
        _ = (({6 * k, 6 * k + 1, 6 * k + 2} : Finset ℕ).card : ℝ) *
              (2 * (6912 : ℝ) ^ 2 * (13824 * β) ^ (6 * k)) := by simp
        _ ≤ 3 * (2 * (6912 : ℝ) ^ 2 * (13824 * β) ^ (6 * k)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hc : ({6 * k, 6 * k + 1, 6 * k + 2} : Finset ℕ).card ≤ 3 :=
                (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
              exact_mod_cast hc
        _ = 6 * (6912 : ℝ) ^ 2 * (13824 * β) ^ (6 * k) := by ring
    have htail : (∑ m ∈ (Finset.range (Q.card + 1)).filter (fun m => ¬ m ≤ 6 * k + 2), term m) ≤
        2 * (6912 : ℝ) ^ 2 * (13824 * β) ^ (6 * k) := by
      have hr_le : 13824 * β ≤ 1 / 2 := by linarith
      have hr_nn : 0 ≤ 13824 * β := by positivity
      have hsub_img : (Finset.range (Q.card + 1)).filter (fun m => ¬ m ≤ 6 * k + 2) ⊆
          (Finset.range (Q.card + 1)).image (fun j => 6 * k + 3 + j) := by
        intro m hm
        rw [Finset.mem_filter, Finset.mem_range] at hm
        refine Finset.mem_image.mpr ⟨m - (6 * k + 3), Finset.mem_range.mpr (by omega), by omega⟩
      have hterm_j : ∀ j : ℕ, term (6 * k + 3 + j) ≤
          2 * (6912 : ℝ) ^ 2 * (13824 * β) ^ (6 * k) * ((1 / 2 : ℝ) ^ (j + 1)) := by
        intro j
        have hge : 6 * k ≤ 6 * k + 3 + j := by omega
        have hmax : max (6 * k) (6 * k + 3 + j - 2) = 6 * k + 1 + j := by omega
        simp only [term, hge, ↓reduceIte, hmax]
        have hrew : (2 : ℝ) * (6912 : ℝ) ^ (6 * k + 3 + j) * (2 * β) ^ (6 * k + 1 + j) =
            2 * (6912 : ℝ) ^ 2 * (13824 * β) ^ (6 * k) * (13824 * β) ^ (j + 1) := by
          have hexp : 6 * k + 3 + j = 2 + (6 * k + (j + 1)) := by omega
          have hexp2 : 6 * k + 1 + j = 6 * k + (j + 1) := by omega
          rw [hexp, hexp2, pow_add, pow_add, pow_add, pow_add]
          have h13a : (13824 * β) ^ (6 * k) = (6912 : ℝ) ^ (6 * k) * (2 * β) ^ (6 * k) := by
            rw [← mul_pow]; congr 1; ring
          have h13b : (13824 * β) ^ (j + 1) = (6912 : ℝ) ^ (j + 1) * (2 * β) ^ (j + 1) := by
            rw [← mul_pow]; congr 1; ring
          rw [h13a, h13b]; ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_nn hr_le (j + 1)) (by positivity)
      have hgeom_half : ∀ N : ℕ, (∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ (j + 1)) ≤ 1 := by
        have hclosed : ∀ M : ℕ, ∑ j ∈ Finset.range M, (1 / 2 : ℝ) ^ (j + 1) = 1 - (1 / 2 : ℝ) ^ M := by
          intro M; induction M with
          | zero => simp
          | succ r ihr => rw [Finset.sum_range_succ, ihr, pow_succ]; ring
        intro N
        rw [hclosed N]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]
      calc ∑ m ∈ (Finset.range (Q.card + 1)).filter (fun m => ¬ m ≤ 6 * k + 2), term m
          ≤ ∑ m ∈ (Finset.range (Q.card + 1)).image (fun j => 6 * k + 3 + j), term m :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun m _ _ => hterm_nn m
        _ = ∑ j ∈ Finset.range (Q.card + 1), term (6 * k + 3 + j) :=
            Finset.sum_image (fun a _ b _ h => by omega)
        _ ≤ ∑ j ∈ Finset.range (Q.card + 1),
              (2 * (6912 : ℝ) ^ 2 * (13824 * β) ^ (6 * k) * (1 / 2 : ℝ) ^ (j + 1)) :=
            Finset.sum_le_sum fun j _ => hterm_j j
        _ = 2 * (6912 : ℝ) ^ 2 * (13824 * β) ^ (6 * k) *
              ∑ j ∈ Finset.range (Q.card + 1), (1 / 2 : ℝ) ^ (j + 1) := by rw [← Finset.mul_sum]
        _ ≤ 2 * (6912 : ℝ) ^ 2 * (13824 * β) ^ (6 * k) * 1 :=
            mul_le_mul_of_nonneg_left (hgeom_half _) (by positivity)
        _ = 2 * (6912 : ℝ) ^ 2 * (13824 * β) ^ (6 * k) := mul_one _
    linarith
  exact habs_tot.trans hgeom

theorem wilson4DInfCov_diag_upper {k : ℕ} (hk1 : 1 ≤ k) {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72)
    (hβ_small : β ≤ 1 / 27648) :
    |wilson4DInfCov β hβ originSpatialPlaq (diagSpatialPlaq k)| ≤
      8 * (6912 : ℝ) ^ 2 * (13824 * β) ^ (6 * k) := by
  have h1 := wilson4DInfExpect_tendsto_cube hβ
    (isLocalObs4_mul (plaqNormTraceZ4_isLocalObs4 originSpatialPlaq)
      (plaqNormTraceZ4_isLocalObs4 (diagSpatialPlaq k)))
  have h2 := wilson4DInfExpect_tendsto_cube hβ (plaqNormTraceZ4_isLocalObs4 originSpatialPlaq)
  have h3 := wilson4DInfExpect_tendsto_cube hβ (plaqNormTraceZ4_isLocalObs4 (diagSpatialPlaq k))
  have hcov : Tendsto (fun K => |wilsonCubeCov K β originSpatialPlaq (diagSpatialPlaq k)|) atTop
      (𝓝 |wilson4DInfCov β hβ originSpatialPlaq (diagSpatialPlaq k)|) :=
    (h1.sub (h2.mul h3)).abs
  refine le_of_tendsto hcov ?_
  rw [Filter.eventually_atTop]
  exact ⟨k + 1, fun K hK => wilsonCubeCov_diag_upper hk1 hK hβ.1 hβ_small⟩

def betaAniso : ℝ :=
  min (betaStar / 2) (1 / (2 * (13824 : ℝ) ^ 21 * (4096 : ℝ) ^ 5))

theorem betaAniso_pos : 0 < betaAniso := by
  unfold betaAniso
  refine lt_min (by linarith [betaStar_pos]) (by positivity)

lemma two_mul_beta_lt_of_lt_betaAniso {β_Ch : ℝ} (h0 : 0 < β_Ch) (h : β_Ch < betaAniso) :
    (0 < 2 * β_Ch ∧ 2 * β_Ch < 1 / 72) ∧
    2 * β_Ch < betaStar ∧
    2 * β_Ch ≤ 1 / 27648 ∧
    2 * β_Ch * (13824 : ℝ) ^ 21 * (4096 : ℝ) ^ 5 < 1 := by
  have h1 : β_Ch < betaStar / 2 := lt_of_lt_of_le h (min_le_left _ _)
  have h2 : β_Ch < 1 / (2 * (13824 : ℝ) ^ 21 * (4096 : ℝ) ^ 5) := lt_of_lt_of_le h (min_le_right _ _)
  have hbs : 2 * β_Ch < betaStar := by linarith
  have h72 : 2 * β_Ch < 1 / 72 := lt_of_lt_of_le hbs betaStar_le
  have hprod : 2 * β_Ch * (13824 : ℝ) ^ 21 * (4096 : ℝ) ^ 5 < 1 := by
    have hpos : (0 : ℝ) < 2 * (13824 : ℝ) ^ 21 * (4096 : ℝ) ^ 5 := by positivity
    have hmul := (lt_div_iff₀ hpos).mp h2
    linarith
  have h27 : 2 * β_Ch ≤ 1 / 27648 := by
    have hbig : (27648 : ℝ) ≤ (13824 : ℝ) ^ 21 * (4096 : ℝ) ^ 5 := by norm_num
    nlinarith
  exact ⟨⟨by linarith, h72⟩, hbs, h27, hprod⟩

lemma rate_separation_strict {β : ℝ} (hβ0 : 0 < β)
    (hprod : β * (13824 : ℝ) ^ 21 * (4096 : ℝ) ^ 5 < 1) :
    3 * Real.sqrt 2 * Real.log (13824 * β) < 4 * Real.log β - Real.log 4096 := by
  have h13824 : 13824 * β < 1 := by
    have hbig : (13824 : ℝ) ≤ (13824 : ℝ) ^ 21 * (4096 : ℝ) ^ 5 := by norm_num
    nlinarith
  have hlog_neg : Real.log (13824 * β) < 0 := Real.log_neg (by positivity) h13824
  have hsqrt_gt : (21 / 5 : ℝ) < 3 * Real.sqrt 2 := by
    have hsq : (21 / 5 : ℝ) ^ 2 < (3 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hstep1 : 3 * Real.sqrt 2 * Real.log (13824 * β) < (21 / 5 : ℝ) * Real.log (13824 * β) :=
    mul_lt_mul_of_neg_right hsqrt_gt hlog_neg
  have hlog_prod : Real.log (β * (13824 : ℝ) ^ 21 * (4096 : ℝ) ^ 5) < 0 :=
    Real.log_neg (by positivity) hprod
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hβ0.ne' (by positivity),
    Real.log_pow, Real.log_pow] at hlog_prod
  rw [Real.log_mul (by norm_num) hβ0.ne'] at hstep1 ⊢
  push_cast at hlog_prod
  linarith

private lemma euclNorm4_axis_div_tendsto (p₀ : PlaqZ4) (α : Fin 4) :
    Tendsto (fun L : ℕ => euclNorm4 (plaqCenter (shiftPlaq p₀ α (L : ℤ))) / (L : ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun L : ℕ => euclNorm4 (plaqCenter (shiftPlaq p₀ α (L : ℤ)))) atTop atTop := by
  let c := plaqCenter p₀
  have hsq : ∀ L : ℕ, ∑ i : Fin 4, (plaqCenter (shiftPlaq p₀ α (L : ℤ)) i) ^ 2 =
      (L : ℝ) ^ 2 + 2 * c α * (L : ℝ) + ∑ i : Fin 4, (c i) ^ 2 := by
    intro L
    have hcoord : ∀ i : Fin 4, plaqCenter (shiftPlaq p₀ α (L : ℤ)) i =
        c i + if i = α then (L : ℝ) else 0 := by
      intro i
      unfold c plaqCenter shiftPlaq
      rw [siteToR4_apply, siteToR4_apply, axisShiftSiteZ4, siteCoordZ4_siteZ4OfCoords]
      split_ifs <;> push_cast <;> ring
    simp_rw [hcoord]
    have hexp : ∀ i : Fin 4, (c i + if i = α then (L : ℝ) else 0) ^ 2 =
        (c i) ^ 2 + (if i = α then 2 * c α * (L : ℝ) + (L : ℝ) ^ 2 else 0) := by
      intro i; by_cases h : i = α
      · subst h; simp; ring
      · simp [h]
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hdiv_sq : Tendsto (fun L : ℕ =>
      (∑ i : Fin 4, (plaqCenter (shiftPlaq p₀ α (L : ℤ)) i) ^ 2) / (L : ℝ) ^ 2) atTop (𝓝 1) := by
    have h1 : Tendsto (fun L : ℕ => 1 + (2 * c α) / (L : ℝ) + (∑ i : Fin 4, (c i) ^ 2) / (L : ℝ) ^ 2)
        atTop (𝓝 (1 + 0 + 0)) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).add
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop |>.congr
            fun L => (sq (L : ℝ)).symm))
    simp only [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
    rw [hsq L]
    field_simp [hLpos.ne']
  have hdiv : Tendsto (fun L : ℕ => euclNorm4 (plaqCenter (shiftPlaq p₀ α (L : ℤ))) / (L : ℝ))
      atTop (𝓝 1) := by
    have hrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hdiv_sq)
    rw [Real.sqrt_one] at hrt
    refine hrt.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
    dsimp only [Function.comp_apply]
    unfold euclNorm4
    rw [Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _), Real.sqrt_sq hLpos.le]
  have htop : Tendsto (fun L : ℕ => euclNorm4 (plaqCenter (shiftPlaq p₀ α (L : ℤ)))) atTop atTop := by
    have hmul : Tendsto (fun L : ℕ =>
        (euclNorm4 (plaqCenter (shiftPlaq p₀ α (L : ℤ))) / (L : ℝ)) * (L : ℝ)) atTop atTop :=
      Filter.Tendsto.pos_mul_atTop zero_lt_one hdiv tendsto_natCast_atTop_atTop
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
    exact div_mul_cancel₀ _ hLpos.ne'
  exact ⟨hdiv, htop⟩

private lemma euclNorm4_diag_div_tendsto (p₀ : PlaqZ4) {α γ : Fin 4} (hαγ : α ≠ γ) :
    Tendsto (fun k : ℕ =>
      euclNorm4 (plaqCenter (shiftPlaq (shiftPlaq p₀ α (k : ℤ)) γ (k : ℤ))) /
        ((k : ℝ) * Real.sqrt 2)) atTop (𝓝 1) ∧
    Tendsto (fun k : ℕ =>
      euclNorm4 (plaqCenter (shiftPlaq (shiftPlaq p₀ α (k : ℤ)) γ (k : ℤ)))) atTop atTop := by
  let c := plaqCenter p₀
  have hsq : ∀ k : ℕ,
      ∑ i : Fin 4, (plaqCenter (shiftPlaq (shiftPlaq p₀ α (k : ℤ)) γ (k : ℤ)) i) ^ 2 =
        2 * (k : ℝ) ^ 2 + 2 * (c α + c γ) * (k : ℝ) + ∑ i : Fin 4, (c i) ^ 2 := by
    intro k
    have hcoord : ∀ i : Fin 4,
        plaqCenter (shiftPlaq (shiftPlaq p₀ α (k : ℤ)) γ (k : ℤ)) i =
          c i + (if i = α then (k : ℝ) else 0) + (if i = γ then (k : ℝ) else 0) := by
      intro i
      unfold c plaqCenter shiftPlaq
      rw [siteToR4_apply, siteToR4_apply, axisShiftSiteZ4, siteCoordZ4_siteZ4OfCoords,
        axisShiftSiteZ4, siteCoordZ4_siteZ4OfCoords]
      split_ifs <;> push_cast <;> ring
    simp_rw [hcoord]
    have hexp : ∀ i : Fin 4,
        (c i + (if i = α then (k : ℝ) else 0) + (if i = γ then (k : ℝ) else 0)) ^ 2 =
          (c i) ^ 2 + (if i = α then 2 * c α * (k : ℝ) + (k : ℝ) ^ 2 else 0) +
            (if i = γ then 2 * c γ * (k : ℝ) + (k : ℝ) ^ 2 else 0) := by
      intro i
      by_cases h1 : i = α
      · subst h1; simp [hαγ]; ring
      · by_cases h2 : i = γ
        · subst h2; simp [h1]; ring
        · simp [h1, h2]
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hdiv_sq : Tendsto (fun k : ℕ =>
      (∑ i : Fin 4, (plaqCenter (shiftPlaq (shiftPlaq p₀ α (k : ℤ)) γ (k : ℤ)) i) ^ 2) /
        ((k : ℝ) * Real.sqrt 2) ^ 2) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ =>
        1 + (c α + c γ) / (k : ℝ) + ((∑ i : Fin 4, (c i) ^ 2) / 2) / (k : ℝ) ^ 2)
        atTop (𝓝 (1 + 0 + 0)) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).add
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop |>.congr
            fun k => (sq (k : ℝ)).symm))
    simp only [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
    rw [hsq k, mul_pow, Real.sq_sqrt (by norm_num)]
    field_simp [hkpos.ne']
  have hdiv : Tendsto (fun k : ℕ =>
      euclNorm4 (plaqCenter (shiftPlaq (shiftPlaq p₀ α (k : ℤ)) γ (k : ℤ))) /
        ((k : ℝ) * Real.sqrt 2)) atTop (𝓝 1) := by
    have hrt := Real.continuous_sqrt.continuousAt.tendsto.comp hdiv_sq
    rw [Real.sqrt_one] at hrt
    refine hrt.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hkpos : (0 : ℝ) < (k : ℝ) * Real.sqrt 2 := by positivity
    dsimp only [Function.comp_apply]
    unfold euclNorm4
    rw [Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _), Real.sqrt_sq hkpos.le]
  have htop : Tendsto (fun k : ℕ =>
      euclNorm4 (plaqCenter (shiftPlaq (shiftPlaq p₀ α (k : ℤ)) γ (k : ℤ)))) atTop atTop := by
    have hmul : Tendsto (fun k : ℕ =>
        (euclNorm4 (plaqCenter (shiftPlaq (shiftPlaq p₀ α (k : ℤ)) γ (k : ℤ))) /
          ((k : ℝ) * Real.sqrt 2)) * ((k : ℝ) * Real.sqrt 2)) atTop atTop :=
      Filter.Tendsto.pos_mul_atTop zero_lt_one hdiv
        (tendsto_natCast_atTop_atTop.atTop_mul_const (Real.sqrt_pos.mpr (by norm_num)))
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hkpos : (0 : ℝ) < (k : ℝ) * Real.sqrt 2 := by positivity
    exact div_mul_cancel₀ _ hkpos.ne'
  exact ⟨hdiv, htop⟩

theorem chatterjee_problem_5_1_radial_limit_false
    {β_Ch : ℝ} (hβ0 : 0 < β_Ch) (hβ_aniso : β_Ch < betaAniso)
    {pick : (Fin 4 → ℝ) → PlaqZ4} (hpick : IsValidNearestRule pick) :
    let hβ : 0 < 2 * β_Ch ∧ 2 * β_Ch < 1 / 72 := (two_mul_beta_lt_of_lt_betaAniso hβ0 hβ_aniso).1
    let f : (Fin 4 → ℝ) → ℝ := fun x => chatterjeeInfCov β_Ch hβ (pick 0) (pick x)
    ∀ ξ : ℝ, ¬ HasTotalLogRadialDecay f ξ ∧ ¬ HasHonestRadialDecay f ξ := by
  have hparams := two_mul_beta_lt_of_lt_betaAniso hβ0 hβ_aniso
  let hβ : 0 < 2 * β_Ch ∧ 2 * β_Ch < 1 / 72 := hparams.1
  let β : ℝ := 2 * β_Ch
  have hβ_star : β < betaStar := hparams.2.1
  have hβ_27 : β ≤ 1 / 27648 := hparams.2.2.1
  have hβ_prod : β * (13824 : ℝ) ^ 21 * (4096 : ℝ) ^ 5 < 1 := hparams.2.2.2
  let f : (Fin 4 → ℝ) → ℝ := fun x => chatterjeeInfCov β_Ch hβ (pick 0) (pick x)

  let p₀ : PlaqZ4 := pick 0
  obtain ⟨α, γ, hαμ, hαν, hγμ, hγν, hαγ⟩ := exists_ortho_axes p₀

  obtain ⟨ν, hν_fin, _, hν_mom⟩ :=
    exists_spectralMeasure (discreteOS_block (wilson4DInfiniteOS β hβ)) (plaqExcitedVec β hβ)
  have hmom0_le1 : moment ν 0 ≤ 1 := by
    rw [hν_mom 0, wilson4DInfOS_spatial_offset_zero hβ 0]
    unfold wilson4DInfCov
    have h0eq : timeShiftPlaq (0 : ℤ) originSpatialPlaq = originSpatialPlaq := by
      rcases originSpatialPlaq with ⟨⟨a, b, c, d⟩, μ, ν, hlt⟩
      simp [timeShiftPlaq]
    rw [Nat.cast_zero, h0eq]
    have hEsq : wilson4DInfExpect β hβ (fun U => plaqNormTraceZ4 originSpatialPlaq U *
        plaqNormTraceZ4 originSpatialPlaq U) ≤ 1 := by
      have habs := abs_wilson4DInfExpect_le hβ
        (isLocalObs4_mul (plaqNormTraceZ4_isLocalObs4 originSpatialPlaq)
          (plaqNormTraceZ4_isLocalObs4 originSpatialPlaq))
        (fun U => by
          rw [abs_mul]
          calc |plaqNormTraceZ4 originSpatialPlaq U| * |plaqNormTraceZ4 originSpatialPlaq U|
              ≤ 1 * 1 := mul_le_mul (SU2.abs_normTrace_le_one _) (SU2.abs_normTrace_le_one _)
                (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1)
      exact (abs_le.mp habs).2
    nlinarith [sq_nonneg (wilson4DInfExpect β hβ (plaqNormTraceZ4 originSpatialPlaq))]
  have hmom1_lo : (1 / 4096 : ℝ) * β ^ 4 ≤ moment ν 1 := by
    rw [hν_mom 1, Function.iterate_one]
    exact wilson4D_plaq_one_step_lower hβ hβ_star
  have hrEdge_lo : (1 / 4096 : ℝ) * β ^ 4 ≤ rEdge ν := by
    have h1 : moment ν 1 ≤ rEdge ν ^ 1 * moment ν 0 := moment_le_rEdge_pow 1
    rw [pow_one] at h1
    have hr_nn : 0 ≤ rEdge ν := rEdge_nonneg ν
    nlinarith
  have hrEdge_pos : 0 < rEdge ν := lt_of_lt_of_le (by have := hβ.1; positivity) hrEdge_lo
  have hrEdge_hi : rEdge ν ≤ 72 * β := by
    have h72_pos : 0 < 72 * β := by linarith [hβ.1]
    refine rEdge_le_of_frequent_drop h72_pos (h := 1) one_pos ?_
    rw [Filter.frequently_atTop]
    intro N
    refine ⟨2 * N, by omega, ?_⟩
    rw [pow_one, hν_mom (2 * N + 1), hν_mom (2 * N)]
    have hgap := (wilson4D_transfer_gap_below_one_seventy_second hβ).1
    let T := osTransfer (wilson4DInfiniteOS β hβ)
    let ψN := T^[N] (plaqExcitedVec β hβ)
    have hψN_orth : inner ℝ ψN (osVac (wilson4DInfiniteOS β hβ)) = 0 := by
      have horth := plaqExcitedVec_orth_vac hβ
      dsimp only [ψN, T]
      induction N with
      | zero => exact horth
      | succ n ihn =>
        rw [Function.iterate_succ_apply', (discreteOS_block _).symm, (discreteOS_block _).fixed]
        exact ihn
    have hspec := hgap.2.2.2.2.2.2 ψN hψN_orth
    rw [neg_neg, Real.exp_log h72_pos] at hspec
    rw [Gromov.Quantum.Susceptibility.odd (discreteOS_block _),
      Gromov.Quantum.Susceptibility.even (discreteOS_block _)]
    exact hspec
  have hrEdge_lt1 : rEdge ν < 1 := lt_of_le_of_lt hrEdge_hi (by linarith [hβ.2])

  have hnot_total : ∀ ξ : ℝ, ¬ HasTotalLogRadialDecay f ξ := by
    intro ξ htot

    let xSeq : ℕ → (Fin 4 → ℝ) := fun L => plaqCenter (shiftPlaq p₀ α (L : ℤ))
    have haxis_lim : Tendsto (fun L : ℕ => Real.log (f (xSeq L)) / euclNorm4 (xSeq L))
        atTop (𝓝 (Real.log (rEdge ν))) := by
      have hval : ∀ L : ℕ, f (xSeq L) = 4 * moment ν L := fun L => by
        dsimp only [f, xSeq]
        rw [validNearestRule_at_center hpick, chatterjeeInfCov_eq_four_mul,
          wilson4DInfCov_axis_ray_eq_osTransfer hβ p₀ hαμ hαν L, hν_mom L]
      have hlogL : Tendsto (fun L : ℕ => Real.log (f (xSeq L)) / (L : ℝ))
          atTop (𝓝 (Real.log (rEdge ν))) := by
        have hbase := tendsto_log_moment_div_eq_log_rEdge (ν := ν) hrEdge_pos
        have h4 : Tendsto (fun L : ℕ => Real.log 4 / (L : ℝ) + Real.log (moment ν L) / (L : ℝ))
            atTop (𝓝 (0 + Real.log (rEdge ν))) :=
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add hbase
        rw [zero_add] at h4
        refine h4.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with L hL
        rw [hval L, Real.log_mul (by norm_num) (moment_pos_of_rEdge_pos hrEdge_pos L).ne', add_div]
      have hnorm_div := (euclNorm4_axis_div_tendsto p₀ α).1
      have hquot := hlogL.div hnorm_div one_ne_zero
      rw [div_one] at hquot
      refine hquot.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with L hL
      have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
      dsimp only [Pi.div_apply, xSeq]
      field_simp [hLpos.ne']
    have haxis_tot : Tendsto (fun L : ℕ => Real.log (f (xSeq L)) / euclNorm4 (xSeq L))
        atTop (𝓝 (-(1 / ξ))) :=
      htot.2.comp (tendsto_comap_iff.mpr (euclNorm4_axis_div_tendsto p₀ α).2)
    have hxi_eq : -(1 / ξ) = Real.log (rEdge ν) := tendsto_nhds_unique haxis_tot haxis_lim

    let ySeq : ℕ → (Fin 4 → ℝ) :=
      fun k => plaqCenter (shiftPlaq (shiftPlaq p₀ α (k : ℤ)) γ (k : ℤ))
    have hdiag_tot : Tendsto (fun k : ℕ => Real.log (f (ySeq k)) / euclNorm4 (ySeq k))
        atTop (𝓝 (-(1 / ξ))) :=
      htot.2.comp (tendsto_comap_iff.mpr (euclNorm4_diag_div_tendsto p₀ hαγ).2)
    have hxi_neg : -(1 / ξ) < 0 := by
      rw [hxi_eq]; exact Real.log_neg hrEdge_pos hrEdge_lt1

    by_cases hzero_freq : ∃ᶠ k in atTop, f (ySeq k) = 0
    · choose φ hφ hφ0 using frequently_atTop.mp hzero_freq
      have hφ_top : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
      have hsub := hdiag_tot.comp hφ_top
      have h0lim : Tendsto (fun j => Real.log (f (ySeq (φ j))) / euclNorm4 (ySeq (φ j)))
          atTop (𝓝 0) := by
        refine tendsto_const_nhds.congr fun j => ?_
        simp [hφ0 j]
      have h0eq : -(1 / ξ) = 0 := tendsto_nhds_unique hsub h0lim
      linarith
    · have hne_ev : ∀ᶠ k in atTop, f (ySeq k) ≠ 0 :=
        not_frequently.mp hzero_freq
      have hdiag_upper_lim :
          Tendsto (fun k : ℕ =>
            (Real.log (32 * (6912 : ℝ) ^ 2) + (6 * (k : ℝ)) * Real.log (13824 * β)) /
              euclNorm4 (ySeq k))
            atTop (𝓝 (3 * Real.sqrt 2 * Real.log (13824 * β))) := by
        have hnum : Tendsto (fun k : ℕ =>
            (Real.log (32 * (6912 : ℝ) ^ 2) + (6 * (k : ℝ)) * Real.log (13824 * β)) /
              ((k : ℝ) * Real.sqrt 2))
            atTop (𝓝 (3 * Real.sqrt 2 * Real.log (13824 * β))) := by
          have h1 : Tendsto (fun k : ℕ =>
              Real.log (32 * (6912 : ℝ) ^ 2) / ((k : ℝ) * Real.sqrt 2) +
                3 * Real.sqrt 2 * Real.log (13824 * β))
              atTop (𝓝 (0 + 3 * Real.sqrt 2 * Real.log (13824 * β))) :=
            (tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_mul_const (Real.sqrt_pos.mpr (by norm_num)))).add
              tendsto_const_nhds
          rw [zero_add] at h1
          refine h1.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop 1] with k hk
          have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
          have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have hs2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          field_simp [hkpos.ne', hs2ne]
          rw [hsq2]; ring
        have hquot := hnum.div (euclNorm4_diag_div_tendsto p₀ hαγ).1 one_ne_zero
        rw [div_one] at hquot
        refine hquot.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with k hk
        have hpos : (0 : ℝ) < (k : ℝ) * Real.sqrt 2 := by positivity
        dsimp only [Pi.div_apply, ySeq]
        field_simp [hpos.ne']
      have hdiag_le_ev : ∀ᶠ k in atTop,
          Real.log (f (ySeq k)) / euclNorm4 (ySeq k) ≤
            (Real.log (32 * (6912 : ℝ) ^ 2) + (6 * (k : ℝ)) * Real.log (13824 * β)) /
              euclNorm4 (ySeq k) := by
        filter_upwards [hne_ev, Filter.eventually_ge_atTop 1,
          (euclNorm4_diag_div_tendsto p₀ hαγ).2.eventually_gt_atTop 0] with k hne hk1 hnorm_pos
        have hf_abs : |f (ySeq k)| ≤ 32 * (6912 : ℝ) ^ 2 * (13824 * β) ^ (6 * k) := by
          dsimp only [f, ySeq]
          rw [validNearestRule_at_center hpick, chatterjeeInfCov_eq_four_mul,
            wilson4DInfCov_diag_ray_eq_canonical hβ p₀ hαμ hαν hγμ hγν hαγ k,
            abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          have hub := wilson4DInfCov_diag_upper hk1 hβ hβ_27
          linarith
        have hlog_le : Real.log (f (ySeq k)) ≤
            Real.log (32 * (6912 : ℝ) ^ 2) + (6 * (k : ℝ)) * Real.log (13824 * β) := by
          rw [← Real.log_abs]
          have h1 := Real.log_le_log (abs_pos.mpr hne) hf_abs
          rw [Real.log_mul (by positivity) (by have := hβ.1; positivity), Real.log_pow] at h1
          push_cast at h1
          exact h1
        exact div_le_div_of_nonneg_right hlog_le hnorm_pos.le
      have hlim_le : -(1 / ξ) ≤ 3 * Real.sqrt 2 * Real.log (13824 * β) :=
        le_of_tendsto_of_tendsto hdiag_tot hdiag_upper_lim hdiag_le_ev
      have hlog_lo : 4 * Real.log β - Real.log 4096 ≤ Real.log (rEdge ν) := by
        have h1 := Real.log_le_log (by have := hβ.1; positivity) hrEdge_lo
        rw [Real.log_mul (by norm_num) (by have := hβ.1; positivity),
          one_div, Real.log_inv, Real.log_pow] at h1
        push_cast at h1
        linarith
      have hsep := rate_separation_strict hβ.1 hβ_prod
      linarith
  exact fun ξ => ⟨hnot_total ξ, fun hh => hnot_total ξ hh.toTotalLog⟩

end YMMassGap.PlaquetteDecay
end
