module

public import MassGap.Vacuum.Prediction
public import MassGap.Defs

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Real Filter Topology MeasureTheory
open Gromov.Physics Gromov.Physics.YangMills
open YMMassGap.ContinuumTarget YMMassGap.Bending YMMassGap.Response
open scoped BigOperators Matrix RealInnerProductSpace

namespace YMMassGap.Vacuum.Assembly

theorem adjoint_commutator_norm_sq {d : ℕ} (L : MetricLieAlg d) {cA : ℝ}
    (hcA : HasAdjointCasimir L cA) (v : Vec d) :
    (∑ i : Fin d, ∑ j : Fin d, (euclInner (L.bracket (eVec i) (eVec j)) v) ^ 2) =
      cA * euclInner v v := by
  have hterm : ∀ i j : Fin d,
      (euclInner (L.bracket (eVec i) (eVec j)) v) ^ 2 = ((L.adMat (eVec i) *ᵥ v) j) ^ 2 := by
    intro i j
    have had := L.ad_invariant (eVec i) (eVec j) v
    have hej : euclInner (eVec j) (L.bracket (eVec i) v) = L.bracket (eVec i) v j := by
      simp [euclInner, eVec, Pi.single_apply]
    have hneg : euclInner (L.bracket (eVec i) (eVec j)) v = -L.bracket (eVec i) v j := by
      linarith
    rw [hneg, neg_sq, L.adMat_mulVec]
  simp_rw [hterm]
  have hdot : ∀ i : Fin d,
      (∑ j : Fin d, ((L.adMat (eVec i) *ᵥ v) j) ^ 2) =
        dotProduct v (((L.adMat (eVec i))ᵀ * L.adMat (eVec i)) *ᵥ v) := by
    intro i
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, sq,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c _ => by ring
  simp_rw [hdot]
  have hsum : (∑ i : Fin d, dotProduct v (((L.adMat (eVec i))ᵀ * L.adMat (eVec i)) *ᵥ v)) =
      dotProduct v ((∑ i : Fin d, (L.adMat (eVec i))ᵀ * L.adMat (eVec i)) *ᵥ v) := by
    rw [Matrix.sum_mulVec, dotProduct_sum]
  rw [hsum, hcA, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  rfl

theorem adjoint_commutator_norm_sq_quarter {d : ℕ} (L : MetricLieAlg d) {cA : ℝ}
    (hcA : HasAdjointCasimir L cA) (v : Vec d) :
    (∑ i : Fin d, ∑ j : Fin d, (euclInner (L.bracket (eVec i) (eVec j)) v) ^ 2) / 4 =
      cA / 4 * euclInner v v := by
  rw [adjoint_commutator_norm_sq L hcA v]
  ring

theorem su2_commutator_norm_sq_quarter (v : Vec 3) :
    (∑ i : Fin 3, ∑ j : Fin 3, (euclInner (su2.bracket (eVec i) (eVec j)) v) ^ 2) / 4 =
      (1 / 2 : ℝ) * euclInner v v := by
  have h := adjoint_commutator_norm_sq_quarter su2 su2_hasAdjointCasimir v
  linarith

theorem su3_commutator_norm_sq_quarter (v : Vec 8) :
    (∑ i : Fin 8, ∑ j : Fin 8, (euclInner (su3.bracket (eVec i) (eVec j)) v) ^ 2) / 4 =
      (3 / 4 : ℝ) * euclInner v v := by
  have h := adjoint_commutator_norm_sq_quarter su3 su3_hasAdjointCasimir v
  linarith

theorem three_layer_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v u : Fin 5 → E) (m₂ m₃ : Fin 5 → ℝ) {M₃ : ℝ}
    (hM₃ : 0 < M₃)
    (hgauss : v 0 = -(∑ r : Fin 5, u r))
    (hm₂ : ∀ i, 0 < m₂ i) (hm₂0 : m₂ 0 = 1)
    (hbudget₂ : ∑ i : Fin 4, m₂ i.succ ≤ 5)
    (hm₃ : ∀ r, 0 < m₃ r) (hbudget₃ : ∑ r : Fin 5, m₃ r ≤ M₃) :
    ‖∑ i : Fin 5, v i‖ ^ 2 ≤
      ((6 * M₃ + 5) / (M₃ + 1)) *
        ((∑ i : Fin 5, ‖v i‖ ^ 2 / m₂ i) + ∑ r : Fin 5, ‖u r‖ ^ 2 / m₃ r) := by
  let m' : Fin 5 → ℝ := Fin.cons (M₃ / (M₃ + 1)) (fun j : Fin 4 => m₂ j.succ)
  have hm' : ∀ i : Fin 5, 0 < m' i := by
    intro i
    refine Fin.cases ?_ ?_ i
    · change 0 < M₃ / (M₃ + 1); positivity
    · intro j; exact hm₂ j.succ
  have hsum_m' : ∑ i : Fin 5, m' i ≤ (6 * M₃ + 5) / (M₃ + 1) := by
    rw [Fin.sum_univ_succ]
    change M₃ / (M₃ + 1) + ∑ j : Fin 4, m₂ j.succ ≤ (6 * M₃ + 5) / (M₃ + 1)
    have hrew : M₃ / (M₃ + 1) + 5 = (6 * M₃ + 5) / (M₃ + 1) := by
      have h1 : M₃ + 1 ≠ 0 := by linarith
      field_simp [h1]; ring
    linarith
  have hc_pos : 0 < (6 * M₃ + 5) / (M₃ + 1) := by positivity
  have hw := GaussCost.weighted v m' hm' hc_pos hsum_m'
  have hu_bound : ‖v 0‖ ^ 2 ≤ M₃ * ∑ r : Fin 5, ‖u r‖ ^ 2 / m₃ r := by
    rw [hgauss, norm_neg]
    exact GaussCost.weighted u m₃ hm₃ hM₃ hbudget₃
  have hsplit : (∑ i : Fin 5, ‖v i‖ ^ 2 / m' i) ≤
      (∑ i : Fin 5, ‖v i‖ ^ 2 / m₂ i) + ∑ r : Fin 5, ‖u r‖ ^ 2 / m₃ r := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    change ‖v 0‖ ^ 2 / (M₃ / (M₃ + 1)) + ∑ j : Fin 4, ‖v j.succ‖ ^ 2 / m₂ j.succ ≤
      (‖v 0‖ ^ 2 / m₂ 0 + ∑ j : Fin 4, ‖v j.succ‖ ^ 2 / m₂ j.succ) +
        ∑ r : Fin 5, ‖u r‖ ^ 2 / m₃ r
    rw [hm₂0, div_one]
    have h0 : ‖v 0‖ ^ 2 / (M₃ / (M₃ + 1)) = ‖v 0‖ ^ 2 + ‖v 0‖ ^ 2 / M₃ := by
      field_simp [hM₃.ne']
    have hdiv : ‖v 0‖ ^ 2 / M₃ ≤ ∑ r : Fin 5, ‖u r‖ ^ 2 / m₃ r := by
      rw [div_le_iff₀ hM₃]; linarith
    linarith
  exact hw.trans (mul_le_mul_of_nonneg_left hsplit hc_pos.le)

theorem three_layer_step_seven {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v u : Fin 5 → E) (m₂ m₃ : Fin 5 → ℝ)
    (hgauss : v 0 = -(∑ r : Fin 5, u r))
    (hm₂ : ∀ i, 0 < m₂ i) (hm₂0 : m₂ 0 = 1) (hbudget₂ : ∑ i : Fin 4, m₂ i.succ ≤ 5)
    (hm₃ : ∀ r, 0 < m₃ r) (hbudget₃ : ∑ r : Fin 5, m₃ r ≤ 7) :
    ‖∑ i : Fin 5, v i‖ ^ 2 ≤
      (47 / 8 : ℝ) * ((∑ i : Fin 5, ‖v i‖ ^ 2 / m₂ i) + ∑ r : Fin 5, ‖u r‖ ^ 2 / m₃ r) := by
  have h := three_layer_step v u m₂ m₃ (M₃ := 7) (by norm_num) hgauss hm₂ hm₂0 hbudget₂ hm₃ hbudget₃
  norm_num at h ⊢
  exact h

theorem three_layer_step_six {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v u : Fin 5 → E) (m₂ m₃ : Fin 5 → ℝ)
    (hgauss : v 0 = -(∑ r : Fin 5, u r))
    (hm₂ : ∀ i, 0 < m₂ i) (hm₂0 : m₂ 0 = 1) (hbudget₂ : ∑ i : Fin 4, m₂ i.succ ≤ 5)
    (hm₃ : ∀ r, 0 < m₃ r) (hbudget₃ : ∑ r : Fin 5, m₃ r ≤ 6) :
    ‖∑ i : Fin 5, v i‖ ^ 2 ≤
      (41 / 7 : ℝ) * ((∑ i : Fin 5, ‖v i‖ ^ 2 / m₂ i) + ∑ r : Fin 5, ‖u r‖ ^ 2 / m₃ r) := by
  have h := three_layer_step v u m₂ m₃ (M₃ := 6) (by norm_num) hgauss hm₂ hm₂0 hbudget₂ hm₃ hbudget₃
  norm_num at h ⊢
  exact h

theorem three_layer_mixed_general {A F Q D cA γ : ℝ} (hγ : 0 < γ)
    (stars : cA * Q / 6 + 2 * D / 5 ≤ A) (outer : A ≤ γ * F) :
    ((γ + 1) / (6 * γ)) * cA * Q + (2 * (γ + 1) / (5 * γ)) * D ≤ A + F := by
  have hF : A / γ ≤ F := (div_le_iff₀ hγ).mpr (by linarith)
  have hAF : ((γ + 1) / γ) * A ≤ A + F := by
    have : ((γ + 1) / γ) * A = A + A / γ := by field_simp [hγ.ne']
    linarith
  have hmul := mul_le_mul_of_nonneg_left stars (show 0 ≤ (γ + 1) / γ by positivity)
  have heq : (γ + 1) / γ * (cA * Q / 6 + 2 * D / 5) =
      ((γ + 1) / (6 * γ)) * cA * Q + (2 * (γ + 1) / (5 * γ)) * D := by
    field_simp [hγ.ne']
  linarith

theorem three_layer_mixed_su2_seven {A F Q D : ℝ}
    (stars : Q / 3 + 2 * D / 5 ≤ A) (outer : A ≤ (47 / 8 : ℝ) * F) :
    (55 / 141 : ℝ) * Q + (22 / 47 : ℝ) * D ≤ A + F := by
  linarith

theorem three_layer_mixed_su2_six {A F Q D : ℝ}
    (stars : Q / 3 + 2 * D / 5 ≤ A) (outer : A ≤ (41 / 7 : ℝ) * F) :
    (16 / 41 : ℝ) * Q + (96 / 205 : ℝ) * D ≤ A + F := by
  linarith

theorem Geometry.discarded_lower_of_outer {S : Spectrum} {E : Experiment S}
    (G : Geometry E) {γ : ℝ} (hγ0 : 0 < γ) (hγ6 : γ < 6)
    (htight : ∀ n t, S.cut < t → G.incident n t ≤ γ * G.disjoint n t)
    (n : ℕ) {t : ℝ} (ht : S.cut < t) :
    ((6 - γ) / (18 * γ)) * E.κ n * (E.cutoff n).M t +
      ((6 - γ) / (15 * γ)) * E.κ n ^ 2 * G.diagonal n t ≤
      G.discarded n t := by
  have hstar := G.star n t ht
  have hout := htight n t ht
  have hκ := G.positive n
  have hE := G.energy n t ht
  have hdisj : G.incident n t / γ ≤ G.disjoint n t :=
    (div_le_iff₀ hγ0).mpr (by linarith)
  have hgap : ((6 - γ) / (6 * γ)) * G.incident n t ≤ G.disjoint n t - G.incident n t / 6 := by
    have : ((6 - γ) / (6 * γ)) * G.incident n t = G.incident n t / γ - G.incident n t / 6 := by
      field_simp [hγ0.ne']
    linarith
  have hinc_lo : ((6 - γ) / (6 * γ)) * (G.gradient n t / 3 + 2 * G.diagonal n t / 5) ≤
      G.disjoint n t - G.incident n t / 6 :=
    (mul_le_mul_of_nonneg_left hstar (by positivity)).trans hgap
  have hpart1 : 0 ≤ (7 / 6 : ℝ) * (G.incident n t - G.gradient n t / 3 - 2 * G.diagonal n t / 5) :=
    mul_nonneg (by norm_num) (by linarith)
  have hcomb : ((6 - γ) / (6 * γ)) * (G.gradient n t / 3 + 2 * G.diagonal n t / 5) ≤
      (7 / 6 : ℝ) * (G.incident n t - G.gradient n t / 3 - 2 * G.diagonal n t / 5) +
        (G.disjoint n t - G.incident n t / 6) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (sq_nonneg (E.κ n))
  unfold Geometry.discarded
  rw [hE]
  refine le_trans (le_of_eq ?_) hmul
  field_simp [hγ0.ne']
  ring

theorem Geometry.obstructed_of_tighter_outer {S : Spectrum} {E : Experiment S}
    (G : Geometry E) (live : S.Excited) {γ : ℝ} (hγ0 : 0 < γ) (hγ6 : γ < 6)
    (hk : Tendsto E.κ atTop atTop)
    (htight : ∀ n t, S.cut < t → G.incident n t ≤ γ * G.disjoint n t)
    (δ : ℝ) :
    ¬ G.Test δ := by
  intro htest
  obtain ⟨t, hn, ht⟩ := (htest.and_eventually (eventually_gt_atTop S.cut)).exists
  have hM_pos : 0 < S.M t := div_pos (S.moment_pos live ht) (S.pos ht)
  have hc_pos : 0 < (6 - γ) / (18 * γ) := by
    have : 0 < 6 - γ := sub_pos.mpr hγ6
    positivity
  have hprod_div : Tendsto (fun n => ((6 - γ) / (18 * γ)) * E.κ n * (E.cutoff n).M t)
      atTop atTop := by
    have h1 : Tendsto (fun n => E.κ n * (((6 - γ) / (18 * γ)) * (E.cutoff n).M t))
        atTop atTop :=
      Filter.Tendsto.atTop_mul_pos (mul_pos hc_pos hM_pos) hk
        ((mean_convergence E.refinement ht).const_mul ((6 - γ) / (18 * γ)))
    exact h1.congr fun n => by ring
  have hdisc_div : Tendsto (fun n => G.discarded n t) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) hprod_div
    have hlo := Geometry.discarded_lower_of_outer G hγ0 hγ6 htight n ht
    have hdiag : 0 ≤ ((6 - γ) / (15 * γ)) * E.κ n ^ 2 * G.diagonal n t := by
      have h6g : 0 ≤ 6 - γ := sub_nonneg.mpr hγ6.le
      have hd := G.diagonal_nonneg n t ht
      positivity
    linarith
  have hobs : ∀ᶠ n in atTop, G.reduced n t < δ * (E.cutoff n).M t :=
    G.obstruction ht hdisc_div
  obtain ⟨n, hge, hlt⟩ := (hn.and_eventually hobs).exists
  linarith

theorem exists_probe_center_ne_zero {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S : Sector H} {P : Set H}
    (htotal : Dense (Submodule.span ℂ P : Set H))
    (hex : ∃ v : H, S.center v ≠ 0) :
    ∃ x ∈ P, S.center x ≠ 0 := by
  by_contra! hall
  obtain ⟨v, hv⟩ := hex
  let C : H →L[ℂ] H := ContinuousLinearMap.id ℂ H - (innerSL ℂ S.Ω).smulRight S.Ω
  have hC : ∀ x, C x = S.center x := fun _ => rfl
  have hker : Submodule.span ℂ P ≤ LinearMap.ker C.toLinearMap := by
    rw [Submodule.span_le]
    intro x hx
    exact hall x hx
  have hclosed : IsClosed (LinearMap.ker C.toLinearMap : Set H) :=
    isClosed_singleton.preimage C.continuous
  have huniv : (LinearMap.ker C.toLinearMap : Set H) = Set.univ := by
    have hcl := closure_minimal hker hclosed
    rw [htotal.closure_eq] at hcl
    exact Set.eq_univ_of_univ_subset hcl
  have hv_mem : v ∈ (LinearMap.ker C.toLinearMap : Set H) := by
    rw [huniv]; trivial
  exact hv hv_mem

theorem Family.gauss_obstructed {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S : Sector H} (F : Family S) (G : F.Blocks)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ6 : γ < 6)
    (hk : Tendsto F.κ atTop atTop)
    (htight : ∀ x hx h n t, 0 < t → (G x hx h).incident n t ≤ γ * (G x hx h).disjoint n t)
    (hex : ∃ v : H, S.center v ≠ 0)
    (δ : ℝ) :
    ¬ F.GaussTest G δ := by
  intro htest
  obtain ⟨x, hx, h⟩ := exists_probe_center_ne_zero F.total hex
  have hcom : (F.read x hx h).κ = F.κ := F.common x hx h
  have hκE : Tendsto (F.read x hx h).κ atTop atTop := hcom.symm ▸ hk
  exact Geometry.obstructed_of_tighter_outer (G x hx h) (excited S h) hγ0 hγ6 hκE
    (fun n t ht => htight x hx h n t ht) δ (htest x hx h)

structure SplitG (A : ℕ → Spectrum) (κ : ℕ → ℝ) (cA : ℝ) where
  bend : ℕ → ℝ → ℝ
  vacuum : ℕ → ℝ → ℝ
  bend_nonneg : ∀ n t, (A n).cut < t → 0 ≤ bend n t
  balance : ∀ n t, (A n).cut < t →
    second (A n) t / (A n).D t = bend n t + (cA / 4) * κ n * (A n).M t + vacuum n t

theorem SplitG.compensation {A : ℕ → Spectrum} {S : Spectrum} {κ : ℕ → ℝ} {cA t : ℝ}
    (R : Refinement A S) (B : SplitG A κ cA) (ht : S.cut < t) (hk : Tendsto κ atTop atTop) :
    Tendsto (fun n => (B.bend n t + B.vacuum n t) / κ n) atTop (𝓝 (-(cA / 4) * S.M t)) := by
  have h := ((square_convergence R ht).div_atTop hk).sub
    ((mean_convergence R ht).const_mul (cA / 4))
  rw [show (0 : ℝ) - (cA / 4) * S.M t = -(cA / 4) * S.M t by ring] at h
  apply h.congr'
  filter_upwards [hk.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
  rw [B.balance n t ((R.cut n).trans_lt ht)]
  field_simp [hn.ne']
  ring

theorem SplitG.bakry_emery_obstructed {A : ℕ → Spectrum} {S : Spectrum}
    {κ : ℕ → ℝ} {cA γ t : ℝ}
    (R : Refinement A S) (B : SplitG A κ cA)
    (live : S.Excited) (ht : S.cut < t)
    (hk : Tendsto κ atTop atTop)
    (hgauss : ∀ n, ((γ + 1) / (6 * γ)) * cA * κ n * (A n).M t ≤ B.bend n t)
    {r : ℝ} (hr : -(((γ + 1) / (6 * γ)) * cA) < r) :
    ∀ᶠ n in atTop,
      ((cA / 4) * κ n * (A n).M t + B.vacuum n t) / (κ n * (A n).M t) < r := by
  have hM_pos : 0 < S.M t := div_pos (S.moment_pos live ht) (S.pos ht)
  have hden_div : Tendsto (fun n => κ n * (A n).M t) atTop atTop :=
    Filter.Tendsto.atTop_mul_pos hM_pos hk (mean_convergence R ht)
  have hratio_zero : Tendsto (fun n => (second (A n) t / (A n).D t) / (κ n * (A n).M t))
      atTop (𝓝 0) :=
    (square_convergence R ht).div_atTop hden_div
  have hshift : Tendsto (fun n => (second (A n) t / (A n).D t) / (κ n * (A n).M t) -
      ((γ + 1) / (6 * γ)) * cA) atTop (𝓝 (-(((γ + 1) / (6 * γ)) * cA))) := by
    simpa using hratio_zero.sub_const (((γ + 1) / (6 * γ)) * cA)
  filter_upwards [hshift.eventually_lt_const hr,
    hden_div.eventually (eventually_gt_atTop (0 : ℝ))] with n hlt hden
  have hbal := B.balance n t ((R.cut n).trans_lt ht)
  have hnum : (cA / 4) * κ n * (A n).M t + B.vacuum n t =
      second (A n) t / (A n).D t - B.bend n t := by linarith
  rw [hnum, sub_div]
  have hbend_div : ((γ + 1) / (6 * γ)) * cA ≤ B.bend n t / (κ n * (A n).M t) := by
    rw [le_div_iff₀ hden]
    have hgn := hgauss n
    linarith
  linarith

theorem SplitG.bakry_emery_negative_seven {A : ℕ → Spectrum} {S : Spectrum}
    {κ : ℕ → ℝ} {cA t : ℝ}
    (R : Refinement A S) (B : SplitG A κ cA)
    (live : S.Excited) (ht : S.cut < t)
    (hcA : 0 < cA) (hk : Tendsto κ atTop atTop)
    (hgauss : ∀ n, (55 / 282 : ℝ) * cA * κ n * (A n).M t ≤ B.bend n t) :
    ∀ᶠ n in atTop,
      ((cA / 4) * κ n * (A n).M t + B.vacuum n t) / (κ n * (A n).M t) < -(55 / 564 : ℝ) * cA := by
  have h := SplitG.bakry_emery_obstructed R B live ht (γ := 47 / 8) hk
    (fun n => by
      have hgn := hgauss n
      have hcoef : ((47 / 8 : ℝ) + 1) / (6 * (47 / 8)) = 55 / 282 := by norm_num
      rw [hcoef]; exact hgn)
    (r := -(55 / 564 : ℝ) * cA) (by norm_num; linarith)
  exact h

def shiftSplit {A : ℕ → Spectrum} {κ : ℕ → ℝ} (B : Split A κ) (χ : ℕ → ℝ → ℝ)
    (hχ : ∀ n t, (A n).cut < t → 0 ≤ B.bend n t + χ n t) : Split A κ where
  bend := fun n t => B.bend n t + χ n t
  vacuum := fun n t => B.vacuum n t - χ n t
  bend_nonneg := hχ
  balance := fun n t ht => by
    rw [B.balance n t ht]; ring

theorem shiftSplit_net_eq {S : Spectrum} (E : Experiment S) (χ : ℕ → ℝ → ℝ)
    (hχ : ∀ n t, (E.cutoff n).cut < t → 0 ≤ E.split.bend n t + χ n t) (n : ℕ) (t : ℝ) :
    (Experiment.mk E.cutoff E.κ E.refinement (shiftSplit E.split χ hχ)).net n t = E.net n t := by
  simp [Experiment.net, shiftSplit]
  ring

theorem shiftSplit_survives_iff {S : Spectrum} (E : Experiment S) (χ : ℕ → ℝ → ℝ)
    (hχ : ∀ n t, (E.cutoff n).cut < t → 0 ≤ E.split.bend n t + χ n t) (δ : ℝ) :
    (Experiment.mk E.cutoff E.κ E.refinement (shiftSplit E.split χ hχ)).Survives δ ↔
      E.Survives δ := by
  simp [Experiment.Survives, shiftSplit_net_eq]

theorem orbit_submersion_balance {A : ℕ → Spectrum} {κ : ℕ → ℝ} {cA : ℝ}
    (B : SplitG A κ cA) (χ : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) (ht : (A n).cut < t) :
    second (A n) t / (A n).D t =
      (B.bend n t - χ n t) + ((cA / 4) * κ n * (A n).M t + χ n t) + B.vacuum n t := by
  rw [B.balance n t ht]; ring

theorem orbit_vacuum_negative {A : ℕ → Spectrum} {S : Spectrum} {κ : ℕ → ℝ} {cA t : ℝ}
    (R : Refinement A S) (B : SplitG A κ cA)
    (ht : S.cut < t) (hcA : 0 < cA) (hM : 0 < S.M t) (hk : Tendsto κ atTop atTop) :
    ∀ᶠ n in atTop, B.vacuum n t < -((cA / 8) * κ n * S.M t) := by
  have hl := (SplitG.compensation R B ht hk).eventually_lt_const
    (show -(cA / 4) * S.M t < -(cA / 8) * S.M t by nlinarith)
  filter_upwards [hl, hk.eventually (eventually_gt_atTop (0 : ℝ))] with n he hn
  rw [div_lt_iff₀ hn] at he
  have hbn : 0 ≤ B.bend n t := B.bend_nonneg n t ((R.cut n).trans_lt ht)
  linarith

theorem submersion_uv_coeff_zero_iff (d_sp : ℕ) (hd : 0 < d_sp) :
    (-1 : ℝ) + 2 / (d_sp : ℝ) = 0 ↔ d_sp = 2 := by
  have hdp : (0 : ℝ) < (d_sp : ℝ) := Nat.cast_pos.mpr hd
  constructor
  · intro h
    have h2 : (2 : ℝ) / (d_sp : ℝ) = 1 := by linarith
    have hcast : (d_sp : ℝ) = 2 := by
      rw [div_eq_iff hdp.ne'] at h2; linarith
    exact_mod_cast hcast
  · intro h
    subst h
    norm_num

end YMMassGap.Vacuum.Assembly
