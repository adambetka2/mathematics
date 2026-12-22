module
public import NullDust.Flat
@[expose] public section
noncomputable section

namespace Wave3.Dust

open Wave3.FreeTori
open Wave3.MixedHessian (add_d sum_d)
open Gromov.Physics.Einstein.FlatCorrection
open scoped ContDiff

def flatCoeff : Coeff
  | .inl _ => 0
  | .inr (i, j) => if i = j then 1 else 0

lemma flatCoeff_smooth (s : Slot) : Smooth (flatCoeff s) := by
  rcases s with i | ⟨i, j⟩
  · exact contDiff_const
  · by_cases h : i = j
    · simp only [flatCoeff, h, ↓reduceIte]; exact contDiff_const
    · simp only [flatCoeff, h, ↓reduceIte]; exact contDiff_const

lemma energy_flatCoeff (v : Field) (x : X) :
    energy flatCoeff v x = ∑ i : I, (D v i x) ^ 2 := by
  simp only [energy, Fintype.sum_sum_type, Fintype.sum_prod_type, flatCoeff, principal,
    Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [sq]
  · intro j _ hji; simp [hji.symm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

def gradNorm (u : Field) (x : X) : ℝ := Real.sqrt (energy flatCoeff u x)

lemma gradNorm_sq (u : Field) (x : X) : (gradNorm u x) ^ 2 = energy flatCoeff u x := by
  unfold gradNorm
  rw [Real.sq_sqrt]
  rw [energy_flatCoeff]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

lemma gradNorm_smooth {u : Field} (hu : Smooth u) (hpos : ∀ x, 0 < energy flatCoeff u x) :
    Smooth (gradNorm u) := by
  unfold gradNorm
  have he : Smooth (energy flatCoeff u) := smoothEnergy flatCoeff_smooth hu
  exact he.sqrt fun x => (hpos x).ne'

structure NullDustBeam where
  phase : Field
  density : Field
  amp : Field
  pol : I → I → Field

structure IsTTBeam (b : NullDustBeam) : Prop where
  smooth_phase : Smooth b.phase
  smooth_density : Smooth b.density
  smooth_amp : Smooth b.amp
  smooth_pol : ∀ i j, Smooth (b.pol i j)
  density_nonneg : ∀ x, 0 ≤ b.density x
  amp_sq : ∀ x, (b.amp x) ^ 2 = 8 * b.density x
  pol_symm : ∀ i j x, b.pol i j x = b.pol j i x
  pol_traceFree : ∀ x, ∑ i : I, b.pol i i x = 0
  pol_transverse : ∀ i x, ∑ j : I, b.pol i j x * D b.phase j x = 0
  pol_unit : ∀ x, ∑ i : I, ∑ j : I, (b.pol i j x) ^ 2 = 1
  phase_grad_pos : ∀ x, 0 < energy flatCoeff b.phase x

def extAmp (b : NullDustBeam) (x : X) : ℝ :=
  (1 / 2 : ℝ) * b.amp x * gradNorm b.phase x

lemma extAmp_smooth {b : NullDustBeam} (hb : IsTTBeam b) : Smooth (extAmp b) :=
  (contDiff_const.mul hb.smooth_amp).mul (gradNorm_smooth hb.smooth_phase hb.phase_grad_pos)

def dustEnergy {J : Type} [Fintype J] (B : J → NullDustBeam) (x : X) : ℝ :=
  ∑ a : J, (B a).density x * energy flatCoeff (B a).phase x

def dustMomentum {J : Type} [Fintype J] (B : J → NullDustBeam) (j : I) (x : X) : ℝ :=
  ∑ a : J, (B a).density x * gradNorm (B a).phase x * D (B a).phase j x

def waveMetricPert {J : Type} [Fintype J] (B : J → NullDustBeam) (l : ℝ) (i j : I) (x : X) : ℝ :=
  l * ∑ a : J, (B a).amp x * (B a).pol i j x * Real.cos ((B a).phase x / l)

def waveExtrinsic {J : Type} [Fintype J] (B : J → NullDustBeam) (l : ℝ) (i j : I) (x : X) : ℝ :=
  ∑ a : J, extAmp (B a) x * (B a).pol i j x * Real.sin ((B a).phase x / l)

def baseMode (v : Field) : Mode := ⟨v, 0, fun _ => 1⟩

lemma baseMode_C (v : Field) (l : ℝ) (x : X) : C (baseMode v) l x = Real.cos (v x / l) := by
  simp [C, angle, baseMode]

lemma baseMode_S (v : Field) (l : ℝ) (x : X) : S (baseMode v) l x = Real.sin (v x / l) := by
  simp [S, angle, baseMode]

def coordLinH (h : I → I → Field) (x : X) : ℝ :=
  (∑ i : I, ∑ j : I, H (h i j) i j x) - ∑ k : I, ∑ i : I, H (h i i) k k x

def coordLinM (K : I → I → Field) (j : I) (x : X) : ℝ :=
  2 * ((∑ i : I, D (K j i) i x) - D (fun y => ∑ i : I, K i i y) j x)

def fundH (b : NullDustBeam) (x : X) : ℝ :=
  -∑ i : I, ∑ j : I, crossTerm b.phase (fun y => b.amp y * b.pol i j y) (.inr (i, j)) x

def remLinH {J : Type} [Fintype J] (B : J → NullDustBeam) (l : ℝ) (x : X) : ℝ :=
  l * ∑ a : J, (∑ i : I, ∑ j : I, H (fun y => (B a).amp y * (B a).pol i j y) i j x) *
    Real.cos ((B a).phase x / l)

def fundP (b : NullDustBeam) (j : I) (x : X) : ℝ :=
  2 * ∑ i : I, D (fun y => extAmp b y * b.pol j i y) i x

theorem linHam_wave_expansion {J : Type} [Fintype J] (B : J → NullDustBeam)
    (hB : ∀ a, IsTTBeam (B a)) {l : ℝ} (hl : l ≠ 0) (x : X) :
    coordLinH (waveMetricPert B l) x =
      (∑ a : J, fundH (B a) x * Real.sin ((B a).phase x / l)) + remLinH B l x := by
  have htr_zero : ∀ y : X, ∑ i : I, waveMetricPert B l i i y = 0 := fun y => by
    unfold waveMetricPert
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h0 : ∀ a : J, ∑ i : I, (B a).amp y * (B a).pol i i y * Real.cos ((B a).phase y / l) = 0 := by
      intro a
      have hfac : ∑ i : I, (B a).amp y * (B a).pol i i y * Real.cos ((B a).phase y / l) =
          (B a).amp y * Real.cos ((B a).phase y / l) * ∑ i : I, (B a).pol i i y := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hfac, (hB a).pol_traceFree y, mul_zero]
    simp [h0]
  have htr_H_zero : ∀ k : I, ∑ i : I, H (waveMetricPert B l i i) k k x = 0 := fun k => by
    have hsm : ∀ i : I, Smooth (waveMetricPert B l i i) := fun i =>
      contDiff_const.mul (ContDiff.sum fun a _ =>
        ((hB a).smooth_amp.mul ((hB a).smooth_pol i i)).mul (((hB a).smooth_phase.div_const l).cos))
    have hsumH : ∑ i : I, H (waveMetricPert B l i i) k k x =
        H (fun y => ∑ i : I, waveMetricPert B l i i y) k k x := by
      simpa [jet] using (jet_sum hsm (.inr (k, k)) x).symm
    rw [hsumH]
    have hfn : (fun y => ∑ i : I, waveMetricPert B l i i y) = fun _ => (0 : ℝ) := funext htr_zero
    have hD0 : D (fun _ : X => (0 : ℝ)) k = fun _ => 0 := funext fun y => by simp [D]
    rw [hfn, H, hD0]
    simp [D]
  unfold coordLinH
  simp_rw [htr_H_zero, Finset.sum_const_zero, sub_zero]
  have hij_H : ∀ i j : I, H (waveMetricPert B l i j) i j x =
      l * ∑ a : J, (H (fun y => (B a).amp y * (B a).pol i j y) i j x * Real.cos ((B a).phase x / l) -
        l⁻¹ * crossTerm (B a).phase (fun y => (B a).amp y * (B a).pol i j y) (.inr (i, j)) x *
          Real.sin ((B a).phase x / l) -
        (l⁻¹) ^ 2 * (D (B a).phase i x * D (B a).phase j x) * ((B a).amp x * (B a).pol i j x) *
          Real.cos ((B a).phase x / l)) := fun i j => by
    let F : J → Field := fun a => (fun y => (B a).amp y * (B a).pol i j y) * C (baseMode (B a).phase) l
    have hF : ∀ a : J, Smooth (F a) := fun a =>
      ((hB a).smooth_amp.mul ((hB a).smooth_pol i j)).mul (smoothC (hB a).smooth_phase l)
    have hEq : waveMetricPert B l i j = l • (fun y => ∑ a : J, F a y) := by
      funext y; simp [waveMetricPert, F, baseMode_C]
    change jet (waveMetricPert B l i j) (.inr (i, j)) x = _
    rw [hEq, jet_scale (ContDiff.sum fun a _ => hF a), jet_sum hF]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    have hj := cosJet (m := baseMode (B a).phase) (f := fun y => (B a).amp y * (B a).pol i j y)
      (hB a).smooth_phase ((hB a).smooth_amp.mul ((hB a).smooth_pol i j)) l (.inr (i, j)) x
    have hbm : (baseMode (B a).phase).phase = (B a).phase := rfl
    simpa [F, jet, principal, baseMode_C, baseMode_S, hbm] using hj
  simp_rw [hij_H]

  have hswap : ∑ i : I, ∑ j : I, l * ∑ a : J,
      (H (fun y => (B a).amp y * (B a).pol i j y) i j x * Real.cos ((B a).phase x / l) -
        l⁻¹ * crossTerm (B a).phase (fun y => (B a).amp y * (B a).pol i j y) (.inr (i, j)) x *
          Real.sin ((B a).phase x / l) -
        (l⁻¹) ^ 2 * (D (B a).phase i x * D (B a).phase j x) * ((B a).amp x * (B a).pol i j x) *
          Real.cos ((B a).phase x / l)) =
      ∑ a : J,
        (l * (∑ i : I, ∑ j : I, H (fun y => (B a).amp y * (B a).pol i j y) i j x) *
            Real.cos ((B a).phase x / l) +
         fundH (B a) x * Real.sin ((B a).phase x / l) -
         l⁻¹ * (B a).amp x * Real.cos ((B a).phase x / l) *
           ∑ i : I, D (B a).phase i x * (∑ j : I, (B a).pol i j x * D (B a).phase j x)) := by
    have hpull : ∀ i j : I, l * ∑ a : J,
        (H (fun y => (B a).amp y * (B a).pol i j y) i j x * Real.cos ((B a).phase x / l) -
          l⁻¹ * crossTerm (B a).phase (fun y => (B a).amp y * (B a).pol i j y) (.inr (i, j)) x *
            Real.sin ((B a).phase x / l) -
          (l⁻¹) ^ 2 * (D (B a).phase i x * D (B a).phase j x) * ((B a).amp x * (B a).pol i j x) *
            Real.cos ((B a).phase x / l)) =
        ∑ a : J,
          (l * H (fun y => (B a).amp y * (B a).pol i j y) i j x * Real.cos ((B a).phase x / l) -
           crossTerm (B a).phase (fun y => (B a).amp y * (B a).pol i j y) (.inr (i, j)) x *
             Real.sin ((B a).phase x / l) -
           l⁻¹ * (B a).amp x * Real.cos ((B a).phase x / l) *
             (D (B a).phase i x * ((B a).pol i j x * D (B a).phase j x))) := fun i j => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      field_simp [hl]
    simp_rw [hpull]
    calc
      ∑ i : I, ∑ j : I, ∑ a : J,
          (l * H (fun y => (B a).amp y * (B a).pol i j y) i j x * Real.cos ((B a).phase x / l) -
           crossTerm (B a).phase (fun y => (B a).amp y * (B a).pol i j y) (.inr (i, j)) x *
             Real.sin ((B a).phase x / l) -
           l⁻¹ * (B a).amp x * Real.cos ((B a).phase x / l) *
             (D (B a).phase i x * ((B a).pol i j x * D (B a).phase j x)))
        = ∑ i : I, ∑ a : J, ∑ j : I,
          (l * H (fun y => (B a).amp y * (B a).pol i j y) i j x * Real.cos ((B a).phase x / l) -
           crossTerm (B a).phase (fun y => (B a).amp y * (B a).pol i j y) (.inr (i, j)) x *
             Real.sin ((B a).phase x / l) -
           l⁻¹ * (B a).amp x * Real.cos ((B a).phase x / l) *
             (D (B a).phase i x * ((B a).pol i j x * D (B a).phase j x))) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ a : J, ∑ i : I, ∑ j : I,
          (l * H (fun y => (B a).amp y * (B a).pol i j y) i j x * Real.cos ((B a).phase x / l) -
           crossTerm (B a).phase (fun y => (B a).amp y * (B a).pol i j y) (.inr (i, j)) x *
             Real.sin ((B a).phase x / l) -
           l⁻¹ * (B a).amp x * Real.cos ((B a).phase x / l) *
             (D (B a).phase i x * ((B a).pol i j x * D (B a).phase j x))) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [Finset.sum_sub_distrib, fundH, neg_mul]
          have h1 : ∑ i : I, ∑ j : I,
              l * H (fun y => (B a).amp y * (B a).pol i j y) i j x * Real.cos ((B a).phase x / l) =
              l * (∑ i : I, ∑ j : I, H (fun y => (B a).amp y * (B a).pol i j y) i j x) *
                Real.cos ((B a).phase x / l) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
          have h2 : ∑ i : I, ∑ j : I,
              crossTerm (B a).phase (fun y => (B a).amp y * (B a).pol i j y) (.inr (i, j)) x *
                Real.sin ((B a).phase x / l) =
              (∑ i : I, ∑ j : I,
                crossTerm (B a).phase (fun y => (B a).amp y * (B a).pol i j y) (.inr (i, j)) x) *
                Real.sin ((B a).phase x / l) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
          have h3 : ∑ i : I, ∑ j : I,
              l⁻¹ * (B a).amp x * Real.cos ((B a).phase x / l) *
                (D (B a).phase i x * ((B a).pol i j x * D (B a).phase j x)) =
              l⁻¹ * (B a).amp x * Real.cos ((B a).phase x / l) *
                ∑ i : I, D (B a).phase i x * ∑ j : I, (B a).pol i j x * D (B a).phase j x := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
          rw [h1, h2, h3]
          ring
  rw [hswap]
  unfold remLinH
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have htrans : ∑ i : I, D (B a).phase i x * ∑ j : I, (B a).pol i j x * D (B a).phase j x = 0 := by
    simp_rw [(hB a).pol_transverse _ x, mul_zero, Finset.sum_const_zero]
  rw [htrans, mul_zero, sub_zero]
  ring

theorem linMom_wave_expansion {J : Type} [Fintype J] (B : J → NullDustBeam)
    (hB : ∀ a, IsTTBeam (B a)) (l : ℝ) (j : I) (x : X) :
    coordLinM (waveExtrinsic B l) j x =
      ∑ a : J, fundP (B a) j x * Real.sin ((B a).phase x / l) := by
  have htr_zero : (fun y => ∑ i : I, waveExtrinsic B l i i y) = fun _ => (0 : ℝ) := by
    funext y
    unfold waveExtrinsic
    rw [Finset.sum_comm]
    have h0 : ∀ a : J, ∑ i : I, extAmp (B a) y * (B a).pol i i y * Real.sin ((B a).phase y / l) = 0 := by
      intro a
      have hfac : ∑ i : I, extAmp (B a) y * (B a).pol i i y * Real.sin ((B a).phase y / l) =
          extAmp (B a) y * Real.sin ((B a).phase y / l) * ∑ i : I, (B a).pol i i y := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hfac, (hB a).pol_traceFree y, mul_zero]
    simp [h0]
  unfold coordLinM
  rw [htr_zero, show D (fun _ : X => (0 : ℝ)) j x = 0 by simp [D], sub_zero]
  have hdi : ∀ i : I, D (waveExtrinsic B l j i) i x =
      ∑ a : J, (D (fun y => extAmp (B a) y * (B a).pol j i y) i x * Real.sin ((B a).phase x / l) +
        l⁻¹ * (extAmp (B a) x * (B a).pol j i x * D (B a).phase i x) * Real.cos ((B a).phase x / l)) := fun i => by
    let F : J → Field := fun a => (fun y => extAmp (B a) y * (B a).pol j i y) * S (baseMode (B a).phase) l
    have hF : ∀ a : J, Smooth (F a) := fun a =>
      ((extAmp_smooth (hB a)).mul ((hB a).smooth_pol j i)).mul (smoothS (hB a).smooth_phase l)
    have hEq : waveExtrinsic B l j i = fun y => ∑ a : J, F a y := by
      funext y; simp [waveExtrinsic, F, baseMode_S]
    change jet (waveExtrinsic B l j i) (.inl i) x = _
    rw [hEq, jet_sum hF]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hj := sinJet (m := baseMode (B a).phase) (f := fun y => extAmp (B a) y * (B a).pol j i y)
      (hB a).smooth_phase ((extAmp_smooth (hB a)).mul ((hB a).smooth_pol j i)) l (.inl i) x
    have hbm : (baseMode (B a).phase).phase = (B a).phase := rfl
    simpa [F, jet, crossTerm, principal, baseMode_C, baseMode_S, hbm] using hj
  simp_rw [hdi]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_add_distrib]
  have htrans : ∑ i : I, l⁻¹ * (extAmp (B a) x * (B a).pol j i x * D (B a).phase i x) *
      Real.cos ((B a).phase x / l) = 0 := by
    have hfac : ∑ i : I, l⁻¹ * (extAmp (B a) x * (B a).pol j i x * D (B a).phase i x) *
        Real.cos ((B a).phase x / l) =
        l⁻¹ * extAmp (B a) x * Real.cos ((B a).phase x / l) *
          ∑ i : I, (B a).pol j i x * D (B a).phase i x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hfac, (hB a).pol_transverse j x, mul_zero]
  rw [htrans, add_zero, fundP, ← Finset.sum_mul, mul_assoc]

def leadDH {J : Type} [Fintype J] (B : J → NullDustBeam) (l : ℝ) (k i j : I) (x : X) : ℝ :=
  -∑ a : J, (B a).amp x * (B a).pol i j x * D (B a).phase k x * Real.sin ((B a).phase x / l)

def leadLapH {J : Type} [Fintype J] (B : J → NullDustBeam) (l : ℝ) (i j : I) (x : X) : ℝ :=
  -l⁻¹ * ∑ a : J, (B a).amp x * (B a).pol i j x * energy flatCoeff (B a).phase x *
    Real.cos ((B a).phase x / l)

def leadDK {J : Type} [Fintype J] (B : J → NullDustBeam) (l : ℝ) (k i j : I) (x : X) : ℝ :=
  l⁻¹ * ∑ a : J, extAmp (B a) x * (B a).pol i j x * D (B a).phase k x *
    Real.cos ((B a).phase x / l)

def quadScalarTT {J : Type} [Fintype J] (B : J → NullDustBeam) (l : ℝ) (x : X) : ℝ :=
  (∑ i : I, ∑ j : I, waveMetricPert B l i j x * leadLapH B l i j x) +
  (3 / 4 : ℝ) * (∑ k : I, ∑ i : I, ∑ j : I, (leadDH B l k i j x) ^ 2) -
  (1 / 2 : ℝ) * (∑ i : I, ∑ j : I, ∑ k : I, leadDH B l i j k x * leadDH B l j i k x)

def quadExtrinsicTT {J : Type} [Fintype J] (B : J → NullDustBeam) (l : ℝ) (x : X) : ℝ :=
  -∑ i : I, ∑ j : I, (waveExtrinsic B l i j x) ^ 2

def quadMomentumTT {J : Type} [Fintype J] (B : J → NullDustBeam) (l : ℝ) (j : I) (x : X) : ℝ :=
  -2 * (∑ i : I, ∑ k : I, waveMetricPert B l i k x * leadDK B l k i j x) +
  (∑ i : I, ∑ m : I, leadDH B l j i m x * waveExtrinsic B l i m x) +
  2 * (∑ i : I, ∑ m : I, waveMetricPert B l i m x * leadDK B l j i m x)

def polInner (b₁ b₂ : NullDustBeam) (x : X) : ℝ :=
  ∑ i : I, ∑ j : I, b₁.pol i j x * b₂.pol i j x

def gradInner (b₁ b₂ : NullDustBeam) (x : X) : ℝ :=
  ∑ k : I, D b₁.phase k x * D b₂.phase k x

def shearCross (b₁ b₂ : NullDustBeam) (x : X) : ℝ :=
  ∑ i : I, ∑ j : I, ∑ k : I,
    (D b₁.phase i x * b₁.pol j k x) * (D b₂.phase j x * b₂.pol i k x)

def momCross (b₁ b₂ : NullDustBeam) (j : I) (x : X) : ℝ :=
  ∑ i : I, ∑ k : I, b₁.pol i k x * b₂.pol i j x * D b₂.phase k x

def pairHCos (b₁ b₂ : NullDustBeam) (x : X) : ℝ :=
  -(b₁.amp x * b₂.amp x * polInner b₁ b₂ x * energy flatCoeff b₂.phase x)

def pairHSin (b₁ b₂ : NullDustBeam) (x : X) : ℝ :=
  b₁.amp x * b₂.amp x *
    ((3 / 4 : ℝ) * polInner b₁ b₂ x * gradInner b₁ b₂ x -
     (1 / 2 : ℝ) * shearCross b₁ b₂ x -
     (1 / 4 : ℝ) * gradNorm b₁.phase x * gradNorm b₂.phase x * polInner b₁ b₂ x)

def pairMCos (b₁ b₂ : NullDustBeam) (j : I) (x : X) : ℝ :=
  2 * b₁.amp x * extAmp b₂ x * (polInner b₁ b₂ x * D b₂.phase j x - momCross b₁ b₂ j x)

def pairMSin (b₁ b₂ : NullDustBeam) (j : I) (x : X) : ℝ :=
  -(b₁.amp x * extAmp b₂ x * polInner b₁ b₂ x * D b₁.phase j x)

def derivedH {J : Type} (B : J → NullDustBeam) : Harmonic J → Field
  | .inl a => fundH (B a)
  | .inr (.inl a) => fun x => -6 * (B a).density x * energy flatCoeff (B a).phase x
  | .inr (.inr (p, true)) => fun x => (1 / 2 : ℝ) * (pairHCos (B p.1.1) (B p.1.2) x - pairHSin (B p.1.1) (B p.1.2) x)
  | .inr (.inr (p, false)) => fun x => (1 / 2 : ℝ) * (pairHCos (B p.1.1) (B p.1.2) x + pairHSin (B p.1.1) (B p.1.2) x)

def derivedP {J : Type} (B : J → NullDustBeam) (j : I) : Harmonic J → Field
  | .inl a => fundP (B a) j
  | .inr (.inl a) => fun x => 6 * (B a).density x * gradNorm (B a).phase x * D (B a).phase j x
  | .inr (.inr (p, true)) => fun x => (1 / 2 : ℝ) * (pairMCos (B p.1.1) (B p.1.2) j x - pairMSin (B p.1.1) (B p.1.2) j x)
  | .inr (.inr (p, false)) => fun x => (1 / 2 : ℝ) * (pairMCos (B p.1.1) (B p.1.2) j x + pairMSin (B p.1.1) (B p.1.2) j x)

lemma derivedH_smooth {J : Type} (B : J → NullDustBeam) (hB : ∀ a, IsTTBeam (B a))
    (k : Harmonic J) : Smooth (derivedH B k) := by
  have hpol : ∀ a b, Smooth (polInner (B a) (B b)) := fun a b =>
    ContDiff.sum fun i _ => ContDiff.sum fun j _ => ((hB a).smooth_pol i j).mul ((hB b).smooth_pol i j)
  have hgrad : ∀ a b, Smooth (gradInner (B a) (B b)) := fun a b =>
    ContDiff.sum fun i _ => (smoothD (hB a).smooth_phase i).mul (smoothD (hB b).smooth_phase i)
  have hshear : ∀ a b, Smooth (shearCross (B a) (B b)) := fun a b =>
    ContDiff.sum fun i _ => ContDiff.sum fun j _ => ContDiff.sum fun k _ =>
      ((smoothD (hB a).smooth_phase i).mul ((hB a).smooth_pol j k)).mul
        ((smoothD (hB b).smooth_phase j).mul ((hB b).smooth_pol i k))
  have hpCos : ∀ a b, Smooth (pairHCos (B a) (B b)) := fun a b =>
    ((((hB a).smooth_amp.mul (hB b).smooth_amp).mul (hpol a b)).mul
      (smoothEnergy flatCoeff_smooth (hB b).smooth_phase)).neg
  have hpSin : ∀ a b, Smooth (pairHSin (B a) (B b)) := fun a b =>
    ((hB a).smooth_amp.mul (hB b).smooth_amp).mul
      ((((contDiff_const.mul (hpol a b)).mul (hgrad a b)).sub (contDiff_const.mul (hshear a b))).sub
        (((contDiff_const.mul (gradNorm_smooth (hB a).smooth_phase (hB a).phase_grad_pos)).mul
          (gradNorm_smooth (hB b).smooth_phase (hB b).phase_grad_pos)).mul (hpol a b)))
  rcases k with a | a | ⟨p, _ | _⟩
  · unfold derivedH fundH
    refine (ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_).neg
    have haf : Smooth (fun y => (B a).amp y * (B a).pol i j y) :=
      (hB a).smooth_amp.mul ((hB a).smooth_pol i j)
    exact (((smoothD haf j).mul (smoothD (hB a).smooth_phase i)).add
      ((smoothD haf i).mul (smoothD (hB a).smooth_phase j))).add
      (haf.mul (smoothD (smoothD (hB a).smooth_phase j) i))
  · exact (contDiff_const.mul (hB a).smooth_density).mul (smoothEnergy flatCoeff_smooth (hB a).smooth_phase)
  · exact contDiff_const.mul ((hpCos p.1.1 p.1.2).add (hpSin p.1.1 p.1.2))
  · exact contDiff_const.mul ((hpCos p.1.1 p.1.2).sub (hpSin p.1.1 p.1.2))

lemma derivedP_smooth {J : Type} (B : J → NullDustBeam) (hB : ∀ a, IsTTBeam (B a))
    (j : I) (k : Harmonic J) : Smooth (derivedP B j k) := by
  have hpol : ∀ a b, Smooth (polInner (B a) (B b)) := fun a b =>
    ContDiff.sum fun i _ => ContDiff.sum fun m _ => ((hB a).smooth_pol i m).mul ((hB b).smooth_pol i m)
  have hmom : ∀ a b, Smooth (momCross (B a) (B b) j) := fun a b =>
    ContDiff.sum fun i _ => ContDiff.sum fun m _ =>
      (((hB a).smooth_pol i m).mul ((hB b).smooth_pol i j)).mul (smoothD (hB b).smooth_phase m)
  have hpCos : ∀ a b, Smooth (pairMCos (B a) (B b) j) := fun a b =>
    ((contDiff_const.mul (hB a).smooth_amp).mul (extAmp_smooth (hB b))).mul
      (((hpol a b).mul (smoothD (hB b).smooth_phase j)).sub (hmom a b))
  have hpSin : ∀ a b, Smooth (pairMSin (B a) (B b) j) := fun a b =>
    ((((hB a).smooth_amp.mul (extAmp_smooth (hB b))).mul (hpol a b)).mul
      (smoothD (hB a).smooth_phase j)).neg
  rcases k with a | a | ⟨p, _ | _⟩
  · exact contDiff_const.mul (ContDiff.sum fun i _ =>
      smoothD ((extAmp_smooth (hB a)).mul ((hB a).smooth_pol j i)) i)
  · exact ((contDiff_const.mul (hB a).smooth_density).mul
      (gradNorm_smooth (hB a).smooth_phase (hB a).phase_grad_pos)).mul (smoothD (hB a).smooth_phase j)
  · exact contDiff_const.mul ((hpCos p.1.1 p.1.2).add (hpSin p.1.1 p.1.2))
  · exact contDiff_const.mul ((hpCos p.1.1 p.1.2).sub (hpSin p.1.1 p.1.2))

private lemma sum_offDiag_eq_pair {J : Type} [Fintype J] [DecidableEq J] (F : J → J → ℝ) :
    ∑ a : J, ∑ b ∈ Finset.univ.erase a, F a b = ∑ p : Pair J, F p.1.1 p.1.2 := by
  have h1 : ∑ a : J, ∑ b ∈ Finset.univ.erase a, F a b =
      ∑ p ∈ (Finset.univ : Finset (J × J)).filter (fun p => p.1 ≠ p.2), F p.1 p.2 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext b
    simp [Finset.mem_erase, ne_comm]
  rw [h1]
  exact Finset.sum_subtype (Finset.univ.filter (fun p : J × J => p.1 ≠ p.2))
    (fun p => by simp) (fun p => F p.1 p.2)

private lemma forcing_harmonic_sum {J : Type} [Fintype J] [DecidableEq J]
    (u : J → Field) (q : Harmonic J → Field) (l : ℝ) (x : X) :
    ∑ k : Harmonic J, forcing (load u q k) l x =
      (∑ a : J, q (.inl a) x * Real.sin (u a x / l)) +
      (∑ a : J, q (.inr (.inl a)) x * Real.cos (2 * (u a x / l))) +
      ∑ p : Pair J,
        (q (.inr (.inr (p, true))) x * Real.cos (u p.1.1 x / l + u p.1.2 x / l) +
         q (.inr (.inr (p, false))) x * Real.cos (u p.1.1 x / l - u p.1.2 x / l)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, ← add_assoc]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun a _ => single_forcing u q a l x
    · refine Finset.sum_congr rfl fun a _ => ?_
      simp only [forcing, angle, load, phase, offset, add_zero, Pi.add_apply]
      congr 2; ring
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fintype.sum_bool]
    simp only [forcing, angle, load, phase, offset, add_zero, Pi.add_apply, Pi.sub_apply,
      add_div, sub_div]

private lemma shearCross_self_zero {b : NullDustBeam} (hb : IsTTBeam b) (x : X) :
    shearCross b b x = 0 := by
  unfold shearCross
  calc
    ∑ i : I, ∑ j : I, ∑ k : I,
        (D b.phase i x * b.pol j k x) * (D b.phase j x * b.pol i k x)
      = ∑ k : I, (∑ i : I, b.pol k i x * D b.phase i x) * (∑ j : I, b.pol k j x * D b.phase j x) := by
        calc
          ∑ i : I, ∑ j : I, ∑ k : I,
              (D b.phase i x * b.pol j k x) * (D b.phase j x * b.pol i k x)
            = ∑ i : I, ∑ k : I, ∑ j : I,
              (D b.phase i x * b.pol j k x) * (D b.phase j x * b.pol i k x) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ k : I, ∑ i : I, ∑ j : I,
              (D b.phase i x * b.pol j k x) * (D b.phase j x * b.pol i k x) := Finset.sum_comm
          _ = ∑ k : I, (∑ i : I, b.pol k i x * D b.phase i x) * (∑ j : I, b.pol k j x * D b.phase j x) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hb.pol_symm k i x, hb.pol_symm k j x]; ring
    _ = 0 := by simp_rw [hb.pol_transverse _ x, mul_zero, Finset.sum_const_zero]

private lemma momCross_self_zero {b : NullDustBeam} (hb : IsTTBeam b) (j : I) (x : X) :
    momCross b b j x = 0 := by
  unfold momCross
  have h1 : ∑ i : I, ∑ k : I, b.pol i k x * b.pol i j x * D b.phase k x =
      ∑ i : I, b.pol i j x * ∑ k : I, b.pol i k x * D b.phase k x := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h1]
  simp_rw [hb.pol_transverse _ x, mul_zero, Finset.sum_const_zero]

theorem hamiltonian_null_dust_cancellation {J : Type} [Fintype J] [DecidableEq J]
    (B : J → NullDustBeam) (hB : ∀ a, IsTTBeam (B a)) {l : ℝ} (hl : l ≠ 0) (x : X) :
    2 * dustEnergy B x + coordLinH (waveMetricPert B l) x +
      quadScalarTT B l x + quadExtrinsicTT B l x =
      (∑ k : Harmonic J, forcing (load (fun a => (B a).phase) (derivedH B) k) l x) +
        remLinH B l x := by
  rw [linHam_wave_expansion B hB hl x]

  have hquad_eq : quadScalarTT B l x + quadExtrinsicTT B l x =
      ∑ a : J, ∑ b : J,
        (pairHCos (B a) (B b) x * (Real.cos ((B a).phase x / l) * Real.cos ((B b).phase x / l)) +
         pairHSin (B a) (B b) x * (Real.sin ((B a).phase x / l) * Real.sin ((B b).phase x / l))) := by

    have ht1 : ∑ i : I, ∑ j : I, waveMetricPert B l i j x * leadLapH B l i j x =
        ∑ a : J, ∑ b : J, pairHCos (B a) (B b) x *
          (Real.cos ((B a).phase x / l) * Real.cos ((B b).phase x / l)) := by
      unfold waveMetricPert leadLapH
      have hstep : ∀ i j : I,
          (l * ∑ a : J, (B a).amp x * (B a).pol i j x * Real.cos ((B a).phase x / l)) *
          (-l⁻¹ * ∑ b : J, (B b).amp x * (B b).pol i j x * energy flatCoeff (B b).phase x *
            Real.cos ((B b).phase x / l)) =
          ∑ a : J, ∑ b : J,
            -((B a).amp x * (B b).amp x * ((B a).pol i j x * (B b).pol i j x) *
              energy flatCoeff (B b).phase x *
              (Real.cos ((B a).phase x / l) * Real.cos ((B b).phase x / l))) := fun i j => by
        have hcan : l * (-l⁻¹) = -1 := by field_simp [hl]
        have hrew : (l * ∑ a : J, (B a).amp x * (B a).pol i j x * Real.cos ((B a).phase x / l)) *
            (-l⁻¹ * ∑ b : J, (B b).amp x * (B b).pol i j x * energy flatCoeff (B b).phase x *
              Real.cos ((B b).phase x / l)) =
            (l * (-l⁻¹)) * ((∑ a : J, (B a).amp x * (B a).pol i j x * Real.cos ((B a).phase x / l)) *
              (∑ b : J, (B b).amp x * (B b).pol i j x * energy flatCoeff (B b).phase x *
                Real.cos ((B b).phase x / l))) := by ring
        rw [hrew, hcan, neg_one_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun b _ => by ring
      simp_rw [hstep]
      let T : I → I → J → J → ℝ := fun i j a b =>
        -((B a).amp x * (B b).amp x * ((B a).pol i j x * (B b).pol i j x) *
          energy flatCoeff (B b).phase x *
          (Real.cos ((B a).phase x / l) * Real.cos ((B b).phase x / l)))
      have hsw : ∑ i : I, ∑ j : I, ∑ a : J, ∑ b : J, T i j a b =
          ∑ a : J, ∑ b : J, ∑ i : I, ∑ j : I, T i j a b := by
        calc
          ∑ i : I, ∑ j : I, ∑ a : J, ∑ b : J, T i j a b
            = ∑ i : I, ∑ a : J, ∑ j : I, ∑ b : J, T i j a b :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ a : J, ∑ i : I, ∑ j : I, ∑ b : J, T i j a b := Finset.sum_comm
          _ = ∑ a : J, ∑ i : I, ∑ b : J, ∑ j : I, T i j a b :=
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ a : J, ∑ b : J, ∑ i : I, ∑ j : I, T i j a b :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
      change ∑ i : I, ∑ j : I, ∑ a : J, ∑ b : J, T i j a b = _
      rw [hsw]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      unfold T pairHCos polInner
      have hfac : -((B a).amp x * (B b).amp x *
          (∑ i : I, ∑ j : I, (B a).pol i j x * (B b).pol i j x) *
          energy flatCoeff (B b).phase x) *
          (Real.cos ((B a).phase x / l) * Real.cos ((B b).phase x / l)) =
          (-(B a).amp x * (B b).amp x * energy flatCoeff (B b).phase x *
            (Real.cos ((B a).phase x / l) * Real.cos ((B b).phase x / l))) *
          (∑ i : I, ∑ j : I, (B a).pol i j x * (B b).pol i j x) := by ring
      rw [hfac, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring

    have ht2 : ∑ k : I, ∑ i : I, ∑ j : I, (leadDH B l k i j x) ^ 2 =
        ∑ a : J, ∑ b : J, (B a).amp x * (B b).amp x * polInner (B a) (B b) x *
          gradInner (B a) (B b) x * (Real.sin ((B a).phase x / l) * Real.sin ((B b).phase x / l)) := by
      have hsq : ∀ k i j : I, (leadDH B l k i j x) ^ 2 =
          ∑ a : J, ∑ b : J,
            (B a).amp x * (B b).amp x * ((B a).pol i j x * (B b).pol i j x) *
            (D (B a).phase k x * D (B b).phase k x) *
            (Real.sin ((B a).phase x / l) * Real.sin ((B b).phase x / l)) := fun k i j => by
        unfold leadDH
        rw [neg_sq, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      simp_rw [hsq]
      let T : I → I → I → J → J → ℝ := fun k i j a b =>
        (B a).amp x * (B b).amp x * ((B a).pol i j x * (B b).pol i j x) *
        (D (B a).phase k x * D (B b).phase k x) *
        (Real.sin ((B a).phase x / l) * Real.sin ((B b).phase x / l))
      have hsw : ∑ k : I, ∑ i : I, ∑ j : I, ∑ a : J, ∑ b : J, T k i j a b =
          ∑ a : J, ∑ b : J, ∑ k : I, ∑ i : I, ∑ j : I, T k i j a b := by
        have h2 : ∀ k : I, ∑ i : I, ∑ j : I, ∑ a : J, ∑ b : J, T k i j a b =
            ∑ a : J, ∑ b : J, ∑ i : I, ∑ j : I, T k i j a b := fun k => by
          calc
            ∑ i : I, ∑ j : I, ∑ a : J, ∑ b : J, T k i j a b
              = ∑ i : I, ∑ a : J, ∑ j : I, ∑ b : J, T k i j a b :=
                Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ a : J, ∑ i : I, ∑ j : I, ∑ b : J, T k i j a b := Finset.sum_comm
            _ = ∑ a : J, ∑ i : I, ∑ b : J, ∑ j : I, T k i j a b :=
                Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ a : J, ∑ b : J, ∑ i : I, ∑ j : I, T k i j a b :=
                Finset.sum_congr rfl fun a _ => Finset.sum_comm
        simp_rw [h2]
        calc
          ∑ k : I, ∑ a : J, ∑ b : J, ∑ i : I, ∑ j : I, T k i j a b
            = ∑ a : J, ∑ k : I, ∑ b : J, ∑ i : I, ∑ j : I, T k i j a b := Finset.sum_comm
          _ = ∑ a : J, ∑ b : J, ∑ k : I, ∑ i : I, ∑ j : I, T k i j a b :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
      change ∑ k : I, ∑ i : I, ∑ j : I, ∑ a : J, ∑ b : J, T k i j a b = _
      rw [hsw]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      unfold T polInner gradInner
      have hfac : (B a).amp x * (B b).amp x *
          (∑ i : I, ∑ j : I, (B a).pol i j x * (B b).pol i j x) *
          (∑ k : I, D (B a).phase k x * D (B b).phase k x) *
          (Real.sin ((B a).phase x / l) * Real.sin ((B b).phase x / l)) =
          ((B a).amp x * (B b).amp x * (Real.sin ((B a).phase x / l) * Real.sin ((B b).phase x / l))) *
          (∑ k : I, (D (B a).phase k x * D (B b).phase k x) *
            (∑ i : I, ∑ j : I, (B a).pol i j x * (B b).pol i j x)) := by
        rw [← Finset.sum_mul]; ring
      rw [hfac, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring

    have ht3 : ∑ i : I, ∑ j : I, ∑ k : I, leadDH B l i j k x * leadDH B l j i k x =
        ∑ a : J, ∑ b : J, (B a).amp x * (B b).amp x * shearCross (B a) (B b) x *
          (Real.sin ((B a).phase x / l) * Real.sin ((B b).phase x / l)) := by
      have hmul : ∀ i j k : I, leadDH B l i j k x * leadDH B l j i k x =
          ∑ a : J, ∑ b : J,
            (B a).amp x * (B b).amp x *
            ((D (B a).phase i x * (B a).pol j k x) * (D (B b).phase j x * (B b).pol i k x)) *
            (Real.sin ((B a).phase x / l) * Real.sin ((B b).phase x / l)) := fun i j k => by
        unfold leadDH
        rw [neg_mul_neg, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      simp_rw [hmul]
      let T : I → I → I → J → J → ℝ := fun i j k a b =>
        (B a).amp x * (B b).amp x *
        ((D (B a).phase i x * (B a).pol j k x) * (D (B b).phase j x * (B b).pol i k x)) *
        (Real.sin ((B a).phase x / l) * Real.sin ((B b).phase x / l))
      have hsw : ∑ i : I, ∑ j : I, ∑ k : I, ∑ a : J, ∑ b : J, T i j k a b =
          ∑ a : J, ∑ b : J, ∑ i : I, ∑ j : I, ∑ k : I, T i j k a b := by
        have h2 : ∀ i : I, ∑ j : I, ∑ k : I, ∑ a : J, ∑ b : J, T i j k a b =
            ∑ a : J, ∑ b : J, ∑ j : I, ∑ k : I, T i j k a b := fun i => by
          calc
            ∑ j : I, ∑ k : I, ∑ a : J, ∑ b : J, T i j k a b
              = ∑ j : I, ∑ a : J, ∑ k : I, ∑ b : J, T i j k a b :=
                Finset.sum_congr rfl fun j _ => Finset.sum_comm
            _ = ∑ a : J, ∑ j : I, ∑ k : I, ∑ b : J, T i j k a b := Finset.sum_comm
            _ = ∑ a : J, ∑ j : I, ∑ b : J, ∑ k : I, T i j k a b :=
                Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
            _ = ∑ a : J, ∑ b : J, ∑ j : I, ∑ k : I, T i j k a b :=
                Finset.sum_congr rfl fun a _ => Finset.sum_comm
        simp_rw [h2]
        calc
          ∑ i : I, ∑ a : J, ∑ b : J, ∑ j : I, ∑ k : I, T i j k a b
            = ∑ a : J, ∑ i : I, ∑ b : J, ∑ j : I, ∑ k : I, T i j k a b := Finset.sum_comm
          _ = ∑ a : J, ∑ b : J, ∑ i : I, ∑ j : I, ∑ k : I, T i j k a b :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
      change ∑ i : I, ∑ j : I, ∑ k : I, ∑ a : J, ∑ b : J, T i j k a b = _
      rw [hsw]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      unfold T shearCross
      have hfac : (B a).amp x * (B b).amp x *
          (∑ i : I, ∑ j : I, ∑ k : I, (D (B a).phase i x * (B a).pol j k x) *
            (D (B b).phase j x * (B b).pol i k x)) *
          (Real.sin ((B a).phase x / l) * Real.sin ((B b).phase x / l)) =
          ((B a).amp x * (B b).amp x * (Real.sin ((B a).phase x / l) * Real.sin ((B b).phase x / l))) *
          (∑ i : I, ∑ j : I, ∑ k : I, (D (B a).phase i x * (B a).pol j k x) *
            (D (B b).phase j x * (B b).pol i k x)) := by ring
      rw [hfac, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring

    have ht4 : ∑ i : I, ∑ j : I, (waveExtrinsic B l i j x) ^ 2 =
        ∑ a : J, ∑ b : J, (1 / 4 : ℝ) * (B a).amp x * (B b).amp x *
          gradNorm (B a).phase x * gradNorm (B b).phase x * polInner (B a) (B b) x *
          (Real.sin ((B a).phase x / l) * Real.sin ((B b).phase x / l)) := by
      have hsq : ∀ i j : I, (waveExtrinsic B l i j x) ^ 2 =
          ∑ a : J, ∑ b : J, (1 / 4 : ℝ) * (B a).amp x * (B b).amp x *
            gradNorm (B a).phase x * gradNorm (B b).phase x * ((B a).pol i j x * (B b).pol i j x) *
            (Real.sin ((B a).phase x / l) * Real.sin ((B b).phase x / l)) := fun i j => by
        unfold waveExtrinsic extAmp
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      simp_rw [hsq]
      let T : I → I → J → J → ℝ := fun i j a b =>
        (1 / 4 : ℝ) * (B a).amp x * (B b).amp x *
        gradNorm (B a).phase x * gradNorm (B b).phase x * ((B a).pol i j x * (B b).pol i j x) *
        (Real.sin ((B a).phase x / l) * Real.sin ((B b).phase x / l))
      have hsw : ∑ i : I, ∑ j : I, ∑ a : J, ∑ b : J, T i j a b =
          ∑ a : J, ∑ b : J, ∑ i : I, ∑ j : I, T i j a b := by
        calc
          ∑ i : I, ∑ j : I, ∑ a : J, ∑ b : J, T i j a b
            = ∑ i : I, ∑ a : J, ∑ j : I, ∑ b : J, T i j a b :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ a : J, ∑ i : I, ∑ j : I, ∑ b : J, T i j a b := Finset.sum_comm
          _ = ∑ a : J, ∑ i : I, ∑ b : J, ∑ j : I, T i j a b :=
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ a : J, ∑ b : J, ∑ i : I, ∑ j : I, T i j a b :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
      change ∑ i : I, ∑ j : I, ∑ a : J, ∑ b : J, T i j a b = _
      rw [hsw]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      unfold T polInner
      have hfac : (1 / 4 : ℝ) * (B a).amp x * (B b).amp x *
          gradNorm (B a).phase x * gradNorm (B b).phase x *
          (∑ i : I, ∑ j : I, (B a).pol i j x * (B b).pol i j x) *
          (Real.sin ((B a).phase x / l) * Real.sin ((B b).phase x / l)) =
          ((1 / 4 : ℝ) * (B a).amp x * (B b).amp x * gradNorm (B a).phase x * gradNorm (B b).phase x *
            (Real.sin ((B a).phase x / l) * Real.sin ((B b).phase x / l))) *
          (∑ i : I, ∑ j : I, (B a).pol i j x * (B b).pol i j x) := by ring
      rw [hfac, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    unfold quadScalarTT quadExtrinsicTT
    rw [ht1, ht2, ht3, ht4]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    unfold pairHSin
    ring
  have hgroup : 2 * dustEnergy B x + ((∑ a : J, fundH (B a) x * Real.sin ((B a).phase x / l)) + remLinH B l x) +
      quadScalarTT B l x + quadExtrinsicTT B l x =
      (2 * dustEnergy B x + (quadScalarTT B l x + quadExtrinsicTT B l x)) +
      (∑ a : J, fundH (B a) x * Real.sin ((B a).phase x / l)) + remLinH B l x := by ring
  rw [hgroup, hquad_eq, forcing_harmonic_sum]

  have hsplit : ∑ a : J, ∑ b : J,
        (pairHCos (B a) (B b) x * (Real.cos ((B a).phase x / l) * Real.cos ((B b).phase x / l)) +
         pairHSin (B a) (B b) x * (Real.sin ((B a).phase x / l) * Real.sin ((B b).phase x / l))) =
      (∑ a : J,
        (pairHCos (B a) (B a) x * (Real.cos ((B a).phase x / l) * Real.cos ((B a).phase x / l)) +
         pairHSin (B a) (B a) x * (Real.sin ((B a).phase x / l) * Real.sin ((B a).phase x / l)))) +
      ∑ a : J, ∑ b ∈ Finset.univ.erase a,
        (pairHCos (B a) (B b) x * (Real.cos ((B a).phase x / l) * Real.cos ((B b).phase x / l)) +
         pairHSin (B a) (B b) x * (Real.sin ((B a).phase x / l) * Real.sin ((B b).phase x / l))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
  rw [hsplit]

  have hdiag : 2 * dustEnergy B x + ∑ a : J,
      (pairHCos (B a) (B a) x * (Real.cos ((B a).phase x / l) * Real.cos ((B a).phase x / l)) +
       pairHSin (B a) (B a) x * (Real.sin ((B a).phase x / l) * Real.sin ((B a).phase x / l))) =
      ∑ a : J, derivedH B (.inr (.inl a)) x * Real.cos (2 * ((B a).phase x / l)) := by
    unfold dustEnergy
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hunit : polInner (B a) (B a) x = 1 := by
      simpa [polInner, sq] using (hB a).pol_unit x
    have hgrad : gradInner (B a) (B a) x = energy flatCoeff (B a).phase x := by
      rw [energy_flatCoeff]; unfold gradInner; exact Finset.sum_congr rfl fun i _ => by ring
    have hgn : gradNorm (B a).phase x * gradNorm (B a).phase x = energy flatCoeff (B a).phase x := by
      simpa [sq] using gradNorm_sq (B a).phase x
    have hsh : shearCross (B a) (B a) x = 0 := shearCross_self_zero (hB a) x
    have hamp : (B a).amp x * (B a).amp x = 8 * (B a).density x := by
      simpa [sq] using (hB a).amp_sq x
    have hcos2 := Real.cos_two_mul ((B a).phase x / l)
    have hcs := Real.cos_sq_add_sin_sq ((B a).phase x / l)
    have hgn' : (1 / 4 : ℝ) * gradNorm (B a).phase x * gradNorm (B a).phase x * 1 =
        (1 / 4 : ℝ) * energy flatCoeff (B a).phase x := by
      rw [mul_one, mul_assoc, hgn]
    have hcc : Real.cos ((B a).phase x / l) * Real.cos ((B a).phase x / l) =
        (1 + Real.cos (2 * ((B a).phase x / l))) / 2 := by nlinarith
    have hss : Real.sin ((B a).phase x / l) * Real.sin ((B a).phase x / l) =
        (1 - Real.cos (2 * ((B a).phase x / l))) / 2 := by nlinarith
    simp only [derivedH, pairHCos, pairHSin]
    rw [hunit, hgrad, hsh, hgn', hcc, hss]
    have hfac : 2 * ((B a).density x * energy flatCoeff (B a).phase x) +
        (-((B a).amp x * (B a).amp x * 1 * energy flatCoeff (B a).phase x) *
            ((1 + Real.cos (2 * ((B a).phase x / l))) / 2) +
          (B a).amp x * (B a).amp x *
              (3 / 4 * 1 * energy flatCoeff (B a).phase x - 1 / 2 * 0 -
                1 / 4 * energy flatCoeff (B a).phase x) *
            ((1 - Real.cos (2 * ((B a).phase x / l))) / 2)) =
        2 * ((B a).density x * energy flatCoeff (B a).phase x) +
        ((B a).amp x * (B a).amp x) * energy flatCoeff (B a).phase x *
          (-(1 / 4 : ℝ) - (3 / 4 : ℝ) * Real.cos (2 * ((B a).phase x / l))) := by ring
    rw [hfac, hamp]
    ring

  have hoff : ∑ a : J, ∑ b ∈ Finset.univ.erase a,
      (pairHCos (B a) (B b) x * (Real.cos ((B a).phase x / l) * Real.cos ((B b).phase x / l)) +
       pairHSin (B a) (B b) x * (Real.sin ((B a).phase x / l) * Real.sin ((B b).phase x / l))) =
      ∑ p : Pair J,
        (derivedH B (.inr (.inr (p, true))) x * Real.cos ((B p.1.1).phase x / l + (B p.1.2).phase x / l) +
         derivedH B (.inr (.inr (p, false))) x * Real.cos ((B p.1.1).phase x / l - (B p.1.2).phase x / l)) := by
    rw [sum_offDiag_eq_pair]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [derivedH, Real.cos_add, Real.cos_sub]
    ring
  rw [hoff]
  have hfund : ∀ a : J, derivedH B (.inl a) x = fundH (B a) x := fun _ => rfl
  simp_rw [hfund]
  linarith

theorem momentum_null_dust_cancellation {J : Type} [Fintype J] [DecidableEq J]
    (B : J → NullDustBeam) (hB : ∀ a, IsTTBeam (B a)) {l : ℝ} (hl : l ≠ 0) (j : I) (x : X) :
    -2 * dustMomentum B j x + coordLinM (waveExtrinsic B l) j x + quadMomentumTT B l j x =
      ∑ k : Harmonic J, forcing (load (fun a => (B a).phase) (derivedP B j) k) l x := by
  rw [linMom_wave_expansion B hB l j x]
  have hquad_eq : quadMomentumTT B l j x =
      ∑ a : J, ∑ b : J,
        (pairMCos (B a) (B b) j x * (Real.cos ((B a).phase x / l) * Real.cos ((B b).phase x / l)) +
         pairMSin (B a) (B b) j x * (Real.sin ((B a).phase x / l) * Real.sin ((B b).phase x / l))) := by
    have hcan : l * l⁻¹ = 1 := mul_inv_cancel₀ hl

    have ht1 : ∑ i : I, ∑ k : I, waveMetricPert B l i k x * leadDK B l k i j x =
        ∑ a : J, ∑ b : J, (B a).amp x * extAmp (B b) x * momCross (B a) (B b) j x *
          (Real.cos ((B a).phase x / l) * Real.cos ((B b).phase x / l)) := by
      unfold waveMetricPert leadDK
      have hstep : ∀ i k : I,
          (l * ∑ a : J, (B a).amp x * (B a).pol i k x * Real.cos ((B a).phase x / l)) *
          (l⁻¹ * ∑ b : J, extAmp (B b) x * (B b).pol i j x * D (B b).phase k x *
            Real.cos ((B b).phase x / l)) =
          ∑ a : J, ∑ b : J,
            (B a).amp x * extAmp (B b) x * ((B a).pol i k x * (B b).pol i j x * D (B b).phase k x) *
            (Real.cos ((B a).phase x / l) * Real.cos ((B b).phase x / l)) := fun i k => by
        have hrew : (l * ∑ a : J, (B a).amp x * (B a).pol i k x * Real.cos ((B a).phase x / l)) *
            (l⁻¹ * ∑ b : J, extAmp (B b) x * (B b).pol i j x * D (B b).phase k x *
              Real.cos ((B b).phase x / l)) =
            (l * l⁻¹) * ((∑ a : J, (B a).amp x * (B a).pol i k x * Real.cos ((B a).phase x / l)) *
              (∑ b : J, extAmp (B b) x * (B b).pol i j x * D (B b).phase k x *
                Real.cos ((B b).phase x / l))) := by ring
        rw [hrew, hcan, one_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      simp_rw [hstep]
      let T : I → I → J → J → ℝ := fun i k a b =>
        (B a).amp x * extAmp (B b) x * ((B a).pol i k x * (B b).pol i j x * D (B b).phase k x) *
        (Real.cos ((B a).phase x / l) * Real.cos ((B b).phase x / l))
      have hsw : ∑ i : I, ∑ k : I, ∑ a : J, ∑ b : J, T i k a b =
          ∑ a : J, ∑ b : J, ∑ i : I, ∑ k : I, T i k a b := by
        calc
          ∑ i : I, ∑ k : I, ∑ a : J, ∑ b : J, T i k a b
            = ∑ i : I, ∑ a : J, ∑ k : I, ∑ b : J, T i k a b :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ a : J, ∑ i : I, ∑ k : I, ∑ b : J, T i k a b := Finset.sum_comm
          _ = ∑ a : J, ∑ i : I, ∑ b : J, ∑ k : I, T i k a b :=
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ a : J, ∑ b : J, ∑ i : I, ∑ k : I, T i k a b :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
      change ∑ i : I, ∑ k : I, ∑ a : J, ∑ b : J, T i k a b = _
      rw [hsw]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      unfold T momCross
      have hfac : (B a).amp x * extAmp (B b) x *
          (∑ i : I, ∑ k : I, (B a).pol i k x * (B b).pol i j x * D (B b).phase k x) *
          (Real.cos ((B a).phase x / l) * Real.cos ((B b).phase x / l)) =
          ((B a).amp x * extAmp (B b) x * (Real.cos ((B a).phase x / l) * Real.cos ((B b).phase x / l))) *
          (∑ i : I, ∑ k : I, (B a).pol i k x * (B b).pol i j x * D (B b).phase k x) := by ring
      rw [hfac, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring

    have ht2 : ∑ i : I, ∑ m : I, leadDH B l j i m x * waveExtrinsic B l i m x =
        ∑ a : J, ∑ b : J, pairMSin (B a) (B b) j x *
          (Real.sin ((B a).phase x / l) * Real.sin ((B b).phase x / l)) := by
      unfold leadDH waveExtrinsic
      have hstep : ∀ i m : I,
          (-∑ a : J, (B a).amp x * (B a).pol i m x * D (B a).phase j x * Real.sin ((B a).phase x / l)) *
          (∑ b : J, extAmp (B b) x * (B b).pol i m x * Real.sin ((B b).phase x / l)) =
          ∑ a : J, ∑ b : J,
            -((B a).amp x * extAmp (B b) x * ((B a).pol i m x * (B b).pol i m x) *
              D (B a).phase j x * (Real.sin ((B a).phase x / l) * Real.sin ((B b).phase x / l))) := fun i m => by
        rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun b _ => by ring
      simp_rw [hstep]
      let T : I → I → J → J → ℝ := fun i m a b =>
        -((B a).amp x * extAmp (B b) x * ((B a).pol i m x * (B b).pol i m x) *
          D (B a).phase j x * (Real.sin ((B a).phase x / l) * Real.sin ((B b).phase x / l)))
      have hsw : ∑ i : I, ∑ m : I, ∑ a : J, ∑ b : J, T i m a b =
          ∑ a : J, ∑ b : J, ∑ i : I, ∑ m : I, T i m a b := by
        calc
          ∑ i : I, ∑ m : I, ∑ a : J, ∑ b : J, T i m a b
            = ∑ i : I, ∑ a : J, ∑ m : I, ∑ b : J, T i m a b :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ a : J, ∑ i : I, ∑ m : I, ∑ b : J, T i m a b := Finset.sum_comm
          _ = ∑ a : J, ∑ i : I, ∑ b : J, ∑ m : I, T i m a b :=
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ a : J, ∑ b : J, ∑ i : I, ∑ m : I, T i m a b :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
      change ∑ i : I, ∑ m : I, ∑ a : J, ∑ b : J, T i m a b = _
      rw [hsw]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      unfold T pairMSin polInner
      have hfac : -((B a).amp x * extAmp (B b) x *
          (∑ i : I, ∑ m : I, (B a).pol i m x * (B b).pol i m x) * D (B a).phase j x) *
          (Real.sin ((B a).phase x / l) * Real.sin ((B b).phase x / l)) =
          (-((B a).amp x * extAmp (B b) x * D (B a).phase j x *
            (Real.sin ((B a).phase x / l) * Real.sin ((B b).phase x / l)))) *
          (∑ i : I, ∑ m : I, (B a).pol i m x * (B b).pol i m x) := by ring
      rw [hfac, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring

    have ht3 : ∑ i : I, ∑ m : I, waveMetricPert B l i m x * leadDK B l j i m x =
        ∑ a : J, ∑ b : J, (B a).amp x * extAmp (B b) x * polInner (B a) (B b) x *
          D (B b).phase j x * (Real.cos ((B a).phase x / l) * Real.cos ((B b).phase x / l)) := by
      unfold waveMetricPert leadDK
      have hstep : ∀ i m : I,
          (l * ∑ a : J, (B a).amp x * (B a).pol i m x * Real.cos ((B a).phase x / l)) *
          (l⁻¹ * ∑ b : J, extAmp (B b) x * (B b).pol i m x * D (B b).phase j x *
            Real.cos ((B b).phase x / l)) =
          ∑ a : J, ∑ b : J,
            (B a).amp x * extAmp (B b) x * ((B a).pol i m x * (B b).pol i m x) *
            D (B b).phase j x * (Real.cos ((B a).phase x / l) * Real.cos ((B b).phase x / l)) := fun i m => by
        have hrew : (l * ∑ a : J, (B a).amp x * (B a).pol i m x * Real.cos ((B a).phase x / l)) *
            (l⁻¹ * ∑ b : J, extAmp (B b) x * (B b).pol i m x * D (B b).phase j x *
              Real.cos ((B b).phase x / l)) =
            (l * l⁻¹) * ((∑ a : J, (B a).amp x * (B a).pol i m x * Real.cos ((B a).phase x / l)) *
              (∑ b : J, extAmp (B b) x * (B b).pol i m x * D (B b).phase j x *
                Real.cos ((B b).phase x / l))) := by ring
        rw [hrew, hcan, one_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      simp_rw [hstep]
      let T : I → I → J → J → ℝ := fun i m a b =>
        (B a).amp x * extAmp (B b) x * ((B a).pol i m x * (B b).pol i m x) *
        D (B b).phase j x * (Real.cos ((B a).phase x / l) * Real.cos ((B b).phase x / l))
      have hsw : ∑ i : I, ∑ m : I, ∑ a : J, ∑ b : J, T i m a b =
          ∑ a : J, ∑ b : J, ∑ i : I, ∑ m : I, T i m a b := by
        calc
          ∑ i : I, ∑ m : I, ∑ a : J, ∑ b : J, T i m a b
            = ∑ i : I, ∑ a : J, ∑ m : I, ∑ b : J, T i m a b :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ a : J, ∑ i : I, ∑ m : I, ∑ b : J, T i m a b := Finset.sum_comm
          _ = ∑ a : J, ∑ i : I, ∑ b : J, ∑ m : I, T i m a b :=
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ a : J, ∑ b : J, ∑ i : I, ∑ m : I, T i m a b :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
      change ∑ i : I, ∑ m : I, ∑ a : J, ∑ b : J, T i m a b = _
      rw [hsw]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      unfold T polInner
      have hfac : (B a).amp x * extAmp (B b) x *
          (∑ i : I, ∑ m : I, (B a).pol i m x * (B b).pol i m x) *
          D (B b).phase j x * (Real.cos ((B a).phase x / l) * Real.cos ((B b).phase x / l)) =
          ((B a).amp x * extAmp (B b) x * D (B b).phase j x *
            (Real.cos ((B a).phase x / l) * Real.cos ((B b).phase x / l))) *
          (∑ i : I, ∑ m : I, (B a).pol i m x * (B b).pol i m x) := by ring
      rw [hfac, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    unfold quadMomentumTT
    rw [ht1, ht2, ht3]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    unfold pairMCos
    ring
  rw [hquad_eq, forcing_harmonic_sum]
  have hsplit : ∑ a : J, ∑ b : J,
        (pairMCos (B a) (B b) j x * (Real.cos ((B a).phase x / l) * Real.cos ((B b).phase x / l)) +
         pairMSin (B a) (B b) j x * (Real.sin ((B a).phase x / l) * Real.sin ((B b).phase x / l))) =
      (∑ a : J,
        (pairMCos (B a) (B a) j x * (Real.cos ((B a).phase x / l) * Real.cos ((B a).phase x / l)) +
         pairMSin (B a) (B a) j x * (Real.sin ((B a).phase x / l) * Real.sin ((B a).phase x / l)))) +
      ∑ a : J, ∑ b ∈ Finset.univ.erase a,
        (pairMCos (B a) (B b) j x * (Real.cos ((B a).phase x / l) * Real.cos ((B b).phase x / l)) +
         pairMSin (B a) (B b) j x * (Real.sin ((B a).phase x / l) * Real.sin ((B b).phase x / l))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
  rw [hsplit]
  have hdiag : -2 * dustMomentum B j x + ∑ a : J,
      (pairMCos (B a) (B a) j x * (Real.cos ((B a).phase x / l) * Real.cos ((B a).phase x / l)) +
       pairMSin (B a) (B a) j x * (Real.sin ((B a).phase x / l) * Real.sin ((B a).phase x / l))) =
      ∑ a : J, derivedP B j (.inr (.inl a)) x * Real.cos (2 * ((B a).phase x / l)) := by
    unfold dustMomentum
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hunit : polInner (B a) (B a) x = 1 := by
      simpa [polInner, sq] using (hB a).pol_unit x
    have hmom0 : momCross (B a) (B a) j x = 0 := momCross_self_zero (hB a) j x
    have hamp : (B a).amp x * (B a).amp x = 8 * (B a).density x := by
      simpa [sq] using (hB a).amp_sq x
    have hcos2 := Real.cos_two_mul ((B a).phase x / l)
    have hcs := Real.cos_sq_add_sin_sq ((B a).phase x / l)
    have hcc : Real.cos ((B a).phase x / l) * Real.cos ((B a).phase x / l) =
        (1 + Real.cos (2 * ((B a).phase x / l))) / 2 := by nlinarith
    have hss : Real.sin ((B a).phase x / l) * Real.sin ((B a).phase x / l) =
        (1 - Real.cos (2 * ((B a).phase x / l))) / 2 := by nlinarith
    simp only [derivedP, pairMCos, pairMSin, extAmp]
    rw [hunit, hmom0, hcc, hss]
    have hfac : -2 * ((B a).density x * gradNorm (B a).phase x * D (B a).phase j x) +
        (2 * (B a).amp x * (1 / 2 * (B a).amp x * gradNorm (B a).phase x) *
            (1 * D (B a).phase j x - 0) * ((1 + Real.cos (2 * ((B a).phase x / l))) / 2) +
          -((B a).amp x * (1 / 2 * (B a).amp x * gradNorm (B a).phase x) * 1 *
            D (B a).phase j x) * ((1 - Real.cos (2 * ((B a).phase x / l))) / 2)) =
        -2 * ((B a).density x * gradNorm (B a).phase x * D (B a).phase j x) +
        ((B a).amp x * (B a).amp x) * gradNorm (B a).phase x * D (B a).phase j x *
          ((1 / 4 : ℝ) + (3 / 4 : ℝ) * Real.cos (2 * ((B a).phase x / l))) := by ring
    rw [hfac, hamp]
    ring
  have hoff : ∑ a : J, ∑ b ∈ Finset.univ.erase a,
      (pairMCos (B a) (B b) j x * (Real.cos ((B a).phase x / l) * Real.cos ((B b).phase x / l)) +
       pairMSin (B a) (B b) j x * (Real.sin ((B a).phase x / l) * Real.sin ((B b).phase x / l))) =
      ∑ p : Pair J,
        (derivedP B j (.inr (.inr (p, true))) x * Real.cos ((B p.1.1).phase x / l + (B p.1.2).phase x / l) +
         derivedP B j (.inr (.inr (p, false))) x * Real.cos ((B p.1.1).phase x / l - (B p.1.2).phase x / l)) := by
    rw [sum_offDiag_eq_pair]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [derivedP, Real.cos_add, Real.cos_sub]
    ring
  rw [hoff]
  have hfund : ∀ a : J, derivedP B j (.inl a) x = fundP (B a) j x := fun _ => rfl
  simp_rw [hfund]
  linarith

theorem null_dust_parametrix_and_patch {J : Type} [Fintype J] [DecidableEq J]
    (B : J → NullDustBeam) (hB : ∀ a, IsTTBeam (B a))
    (hsep : Separated flatCoeff (fun a => (B a).phase)) :
    (∀ c, Parametrix flatCoeff (load (fun a => (B a).phase)
      (normalized (derivedH B) (derivedP B) c))) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 0 < l → l ≤ 1 →
      ∃ d : Data, Represents flatCoeff
        (fun c => load (fun a => (B a).phase) (normalized (derivedH B) (derivedP B) c)) l d ∧
        ‖d‖ ≤ l ^ 2 * C ∧ ‖S0 d‖ ≤ l ^ 2 * (‖S0‖ * C) ∧ OnShell (S0 d) d ∧
          (proj0 d = 0 → weakLin0 (S0 d) = (zeroExt d.1, zeroExt d.2)) :=
  ⟨finite_beams flatCoeff_smooth hsep (derivedH_smooth B hB) (derivedP_smooth B hB),
   patch_beams flatCoeff_smooth hsep (derivedH_smooth B hB) (derivedP_smooth B hB)⟩

end Wave3.Dust
