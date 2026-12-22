module

public import Gromov.Quantum.Transfer
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open MeasureTheory
open scoped RealInnerProductSpace
namespace Gromov.Quantum.VacuumBalance

section Tilt
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {J G : X → ℝ} {M V K ε : ℝ}

def tilt (ε : ℝ) (J : X → ℝ) (x : X) := Real.sqrt (1 + ε * J x)

omit [MeasurableSpace X] in
theorem density (hε : 0 ≤ ε) (small : 0 < 1-ε*M) (bound : ∀ x, -M ≤ J x) (x : X) :
    0 < tilt ε J x ∧ tilt ε J x ^ 2 = 1 + ε * J x := by
  have hp : 0 < 1 + ε * J x := by
    linarith only [small, mul_le_mul_of_nonneg_left (bound x) hε]
  exact ⟨Real.sqrt_pos.mpr hp, Real.sq_sqrt hp.le⟩

theorem expectation (hε : 0 ≤ ε) (small : 0 < 1-ε*M) (bound : ∀ x, -M ≤ J x)
    (F : X → ℝ) (hf : Integrable F μ) (hj : Integrable (fun x => F x * J x) μ) :
    (∫ x, F x * tilt ε J x ^ 2 ∂μ) =
      (∫ x, F x ∂μ) + ε * ∫ x, F x * J x ∂μ := by
  have he (x : X) : F x * tilt ε J x ^ 2 = F x + ε * (F x * J x) := by
    rw [(density hε small bound x).2]
    ring
  simp_rw [he]
  rw [integral_add hf (hj.const_mul _), integral_const_mul]

theorem fixed_reading (hε : 0 ≤ ε) (small : 0 < 1-ε*M) (bound : ∀ x, -M ≤ J x)
    (F : X → ℝ) (hf : Integrable F μ) (hj : Integrable (fun x => F x * J x) μ)
    (zero : (∫ x, F x * J x ∂μ) = 0) :
    (∫ x, F x * tilt ε J x ^ 2 ∂μ) = ∫ x, F x ∂μ := by
  rw [expectation hε small bound F hf hj, zero, mul_zero, add_zero]

def price (ε : ℝ) (J G : X → ℝ) (x : X) := ε^2 * G x / (4 * (1+ε*J x))

theorem trial (hε : 0 ≤ ε) (small : 0 < 1-ε*M) (bound : ∀ x, -M ≤ J x)
    (hj : Integrable J μ) (hj₂ : Integrable (fun x => J x * J x) μ)
    (zero : (∫ x, J x ∂μ) = 0) (var : (∫ x, J x * J x ∂μ) = V)
    (hg : Integrable G μ) (pos : ∀ x, 0 ≤ G x) (grad : (∫ x, G x ∂μ) = K)
    (hc : Integrable (price ε J G) μ) :
    ε*V - ε^2*K/(4*(1-ε*M)) ≤
      (∫ x, J x * tilt ε J x ^ 2 ∂μ) - ∫ x, price ε J G x ∂μ := by
  rw [expectation hε small bound J hj hj₂, zero, var, zero_add]
  apply sub_le_sub_left
  have h : price ε J G ≤ fun x => (ε^2/(4*(1-ε*M))) * G x := by
    intro x
    change price ε J G x ≤ ε^2/(4*(1-ε*M)) * G x
    unfold price
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (pos x)) (by positivity)
      (by linarith only [mul_le_mul_of_nonneg_left (bound x) hε])
  have hi := integral_mono hc (hg.const_mul _) h
  rw [integral_const_mul, grad, div_mul_eq_mul_div] at hi
  exact hi

theorem step (hv : 0 < V) (hk : 0 < K) (hm : 0 ≤ M) :
    let t := 2*V/(K+2*M*V)
    0 < t ∧ 0 < 1-t*M ∧
    t*V - t^2*K/(4*(1-t*M)) = V^2/(K+2*M*V) := by
  let d := K+2*M*V
  have hd : 0 < d := by unfold d; positivity
  have h : 1-2*V/d*M = K/d := by field_simp; unfold d; ring
  change 0 < 2*V/d ∧ 0 < 1-2*V/d*M ∧ _
  refine ⟨by positivity, h.symm ▸ div_pos hk hd, ?_⟩
  change 2*V/d*V - (2*V/d)^2*K/(4*(1-2*V/d*M)) = V^2/d
  rw [h]
  field_simp
  ring

theorem step_exact (hv : 0 < V) (hk : 0 < K) (hm : 0 ≤ M) :
    let S := Real.sqrt K
    let R := Real.sqrt (K + 4 * M * V)
    let t := 4 * V / (R * (S + R))
    0 < t ∧ 0 < 1 - t * M ∧
    t * V - t ^ 2 * K / (4 * (1 - t * M)) = 4 * V ^ 2 / (S + R) ^ 2 := by
  dsimp only
  let S := Real.sqrt K
  let R := Real.sqrt (K + 4 * M * V)
  let t := 4 * V / (R * (S + R))
  have hS : 0 < S := Real.sqrt_pos.mpr hk
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hS2 : S ^ 2 = K := Real.sq_sqrt hk.le
  have hR2 : R ^ 2 = K + 4 * M * V := Real.sq_sqrt (by positivity)
  have h4MV : 4 * M * V = R ^ 2 - S ^ 2 := by linarith
  have ht_pos : 0 < t := by unfold t; positivity
  have h1mt : 1 - t * M = S / R := by
    unfold t
    have hSR : S + R ≠ 0 := (add_pos hS hR).ne'
    have hRne : R ≠ 0 := hR.ne'
    field_simp [hSR, hRne]
    nlinarith [h4MV]
  refine ⟨ht_pos, h1mt.symm ▸ div_pos hS hR, ?_⟩
  change t * V - t ^ 2 * K / (4 * (1 - t * M)) = 4 * V ^ 2 / (S + R) ^ 2
  rw [h1mt]
  unfold t
  have hSR : S + R ≠ 0 := (add_pos hS hR).ne'
  have hRne : R ≠ 0 := hR.ne'
  have hSne : S ≠ 0 := hS.ne'
  field_simp [hSR, hRne, hSne]
  nlinarith [hS2]

theorem step_optimal (hv : 0 < V) (hk : 0 < K) (hm : 0 ≤ M) {t : ℝ} (hs : 0 < 1 - t * M) :
    let S := Real.sqrt K
    let R := Real.sqrt (K + 4 * M * V)
    4 * V ^ 2 / (S + R) ^ 2 - (t * V - t ^ 2 * K / (4 * (1 - t * M))) =
      (4 * V - t * R * (S + R)) ^ 2 / (4 * (1 - t * M) * (S + R) ^ 2) ∧
    t * V - t ^ 2 * K / (4 * (1 - t * M)) ≤ 4 * V ^ 2 / (S + R) ^ 2 := by
  dsimp only
  let S := Real.sqrt K
  let R := Real.sqrt (K + 4 * M * V)
  have hS : 0 < S := Real.sqrt_pos.mpr hk
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hS2 : S ^ 2 = K := Real.sq_sqrt hk.le
  have hR2 : R ^ 2 = K + 4 * M * V := Real.sq_sqrt (by positivity)
  have hSR : S + R ≠ 0 := (add_pos hS hR).ne'
  have hid : 4 * V ^ 2 / (S + R) ^ 2 - (t * V - t ^ 2 * K / (4 * (1 - t * M))) =
      (4 * V - t * R * (S + R)) ^ 2 / (4 * (1 - t * M) * (S + R) ^ 2) := by
    have hhs : 1 - t * M ≠ 0 := hs.ne'
    have h4MV : 4 * M * V = R ^ 2 - S ^ 2 := by linarith
    field_simp [hSR, hhs]
    calc
      _ = 16 * V ^ 2 - 4 * t * V * (4 * M * V) -
          4 * t * V * (S + R) ^ 2 + t ^ 2 * (4 * M * V + K) * (S + R) ^ 2 := by ring
      _ = 16 * V ^ 2 - 4 * t * V * (R ^ 2 - S ^ 2) -
          4 * t * V * (S + R) ^ 2 + t ^ 2 * R ^ 2 * (S + R) ^ 2 := by rw [h4MV, ← hS2]; ring
      _ = _ := by ring
  refine ⟨hid, ?_⟩
  have hnn : 0 ≤ (4 * V - t * R * (S + R)) ^ 2 / (4 * (1 - t * M) * (S + R) ^ 2) := by
    positivity
  linarith

theorem step_exact_strict_gt (hv : 0 < V) (hk : 0 < K) (hm : 0 < M) :
    V ^ 2 / (K + 2 * M * V) < 4 * V ^ 2 / (Real.sqrt K + Real.sqrt (K + 4 * M * V)) ^ 2 := by
  let S := Real.sqrt K
  let R := Real.sqrt (K + 4 * M * V)
  have hS : 0 < S := Real.sqrt_pos.mpr hk
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hS2 : S ^ 2 = K := Real.sq_sqrt hk.le
  have hR2 : R ^ 2 = K + 4 * M * V := Real.sq_sqrt (by positivity)
  have hlt : S < R := by
    apply Real.sqrt_lt_sqrt hk.le
    nlinarith
  have hden : (S + R) ^ 2 < 4 * (K + 2 * M * V) := by
    nlinarith [sq_pos_of_pos (sub_pos.mpr hlt), hS2, hR2]
  have hpos1 : 0 < K + 2 * M * V := by positivity
  have hpos2 : 0 < (S + R) ^ 2 := by positivity
  rw [div_lt_div_iff₀ hpos1 hpos2]
  nlinarith [sq_pos_of_pos hv]

theorem lowering_iff {ι : Type*} (F : ι → X → ℝ)
    (admissible : (X → ℝ) → Prop) (cost : (X → ℝ) → ℝ)
    (nonneg : ∀ u, admissible u → 0 ≤ cost u)
    (hf : ∀ i, Integrable (F i) μ)
    (hfj : ∀ i, Integrable (fun x => F i x * J x) μ)
    (orth : ∀ i, (∫ x, F i x * J x ∂μ) = 0)
    (hm : 0 ≤ M) (bound : ∀ x, -M ≤ J x)
    (hj : Integrable J μ) (hj₂ : Integrable (fun x => J x * J x) μ)
    (zero : (∫ x, J x ∂μ) = 0) (var : (∫ x, J x * J x ∂μ) = V)
    (hg : Integrable G μ) (pos : ∀ x, 0 ≤ G x) (grad : (∫ x, G x ∂μ) = K)
    (hk : 0 < V → 0 < K)
    (ht : ∀ t : ℝ, 0 < t → 0 < 1-t*M → admissible (tilt t J) ∧
      Integrable (price t J G) μ ∧ cost (tilt t J) = ∫ x, price t J G x ∂μ) :
    (∃ u, admissible u ∧ (∀ i, (∫ x, F i x * u x ^ 2 ∂μ) = ∫ x, F i x ∂μ) ∧
      cost u < ∫ x, J x * u x ^ 2 ∂μ) ↔ 0 < V := by
  constructor
  · rintro ⟨u, hu, _, h⟩
    by_contra! hV
    have hpos : 0 ≤ fun x => J x * J x := fun x => mul_self_nonneg (J x)
    have he := (integral_eq_zero_iff_of_nonneg hpos hj₂).mp
      (le_antisymm (var.le.trans hV) (integral_nonneg hpos))
    have hz : (∫ x, J x * u x ^ 2 ∂μ) = 0 := by
      have heq : (fun x => J x * u x ^ 2) =ᵐ[μ] 0 := by
        filter_upwards [he] with x hx
        change J x * J x = 0 at hx
        change J x * u x ^ 2 = 0
        rw [(mul_self_eq_zero.mp hx), zero_mul]
      rw [integral_congr_ae heq]
      exact integral_zero X ℝ
    exact (not_lt_of_ge (nonneg u hu)) (hz ▸ h)
  · intro hv
    let t := 2*V/(K+2*M*V)
    obtain ⟨ht₀, small, eq⟩ := step hv (hk hv) hm
    obtain ⟨ha, hi, hc⟩ := ht t ht₀ small
    refine ⟨tilt t J, ha, fun i =>
      fixed_reading ht₀.le small bound (F i) (hf i) (hfj i) (orth i), ?_⟩
    rw [hc, ← sub_pos]
    apply lt_of_lt_of_le _ (trial ht₀.le small bound hj hj₂ zero var hg pos grad hi)
    rw [eq]
    have := hk hv
    positivity

end Tilt

section Optimum
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {T : H →ₗ[ℝ] H}

theorem optimum (hs : ∀ a b, ⟪T a,b⟫ = ⟪a,T b⟫) (hp : ∀ a, 0 ≤ ⟪a,T a⟫)
    (f v u : H) (stationary : ⟪f-T v,u-v⟫ = 0) :
    2*⟪f,v⟫ - ⟪v,T v⟫ - (2*⟪f,u⟫ - ⟪u,T u⟫) = ⟪u-v,T (u-v)⟫ ∧
    2*⟪f,u⟫ - ⟪u,T u⟫ ≤ 2*⟪f,v⟫ - ⟪v,T v⟫ := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, hs v u, hs v v] at stationary
  have he : 2*⟪f,v⟫ - ⟪v,T v⟫ - (2*⟪f,u⟫ - ⟪u,T u⟫) = ⟪u-v,T (u-v)⟫ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm (T v) u,
      hs v u]
    linarith only [stationary]
  exact ⟨he, by linarith only [he, hp (u-v)]⟩

theorem fixed_joint {z p : H}
    (hs : ∀ a b, ⟪T a,b⟫ = ⟪a,T b⟫) (hp : ∀ a, 0 ≤ ⟪a,T a⟫)
    (tz : T z = (5:ℝ) • z - (3/2:ℝ) • p)
    (zz : ⟪z,z⟫ = 3/16) (pz : ⟪p,z⟫ = 0) (u : H) (fixed : ⟪p,u⟫ = 0) :
    2*⟪(1/18:ℝ) • z,u⟫ - ⟪u,T u⟫ ≤ 1/8640 ∧
    2*⟪(1/18:ℝ) • z,(1/90:ℝ) • z⟫ -
      ⟪(1/90:ℝ) • z,T ((1/90:ℝ) • z)⟫ = 1/8640 := by
  have hz : ⟪z,p⟫ = 0 := (real_inner_comm _ _).trans pz
  have he := optimum hs hp ((1/18:ℝ) • z) ((1/90:ℝ) • z) u (by
    simp only [map_smul, tz, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, fixed, pz, zz]
    ring)
  have hc : 2*⟪(1/18:ℝ) • z,(1/90:ℝ) • z⟫ -
      ⟪(1/90:ℝ) • z,T ((1/90:ℝ) • z)⟫ = 1/8640 := by
    simp only [map_smul, tz, inner_sub_right, real_inner_smul_left, real_inner_smul_right, zz, hz]
    norm_num
  exact ⟨he.2.trans hc.le, hc⟩

theorem free {z p : H}
    (hs : ∀ a b, ⟪T a,b⟫ = ⟪a,T b⟫) (hp : ∀ a, 0 ≤ ⟪a,T a⟫)
    (tz : T z = (5:ℝ) • z - (3/2:ℝ) • p)
    (tp : T p = (6:ℝ) • p - (1/2:ℝ) • z)
    (zz : ⟪z,z⟫ = 3/16) (pz : ⟪p,z⟫ = 0) (u : H) :
    let v := (4/351:ℝ) • z + (1/351:ℝ) • p
    2*⟪(1/18:ℝ) • z,u⟫ - ⟪u,T u⟫ ≤ 1/8424 ∧
    2*⟪(1/18:ℝ) • z,v⟫ - ⟪v,T v⟫ = 1/8424 := by
  dsimp only
  let v := (4/351:ℝ) • z + (1/351:ℝ) • p
  have hv : T v = (1/18:ℝ) • z := by
    unfold v
    rw [map_add, map_smul, map_smul, tz, tp]
    module
  have he := optimum hs hp ((1/18:ℝ) • z) v u (by rw [hv, sub_self, inner_zero_left])
  have hc : 2*⟪(1/18:ℝ) • z,v⟫ - ⟪v,T v⟫ = 1/8424 := by
    rw [hv, real_inner_comm ((1/18:ℝ) • z) v]
    unfold v
    simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right, zz,
      show ⟪z,p⟫ = 0 from (real_inner_comm _ _).trans pz]
    norm_num
  exact ⟨he.2.trans hc.le, hc⟩

theorem fraction : (1/8640:ℝ) / (1/8424) = 39/40 := by norm_num

end Optimum
end Gromov.Quantum.VacuumBalance
