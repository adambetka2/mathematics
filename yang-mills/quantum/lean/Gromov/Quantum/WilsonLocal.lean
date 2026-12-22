module

public import Gromov.Quantum.Transfer
public import MassGap.Lattice.Slab.Moments
public import MassGap.Lattice.Excitation.Variance

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open YMMassGap YMMassGap.Excitation
namespace Gromov.Quantum.WilsonLocal

def shift (b : ℕ) : PosLocalGaugeObs4 →ₗ[ℝ] PosLocalGaugeObs4 := posLocalGaugeShift4 ^ b

theorem shift_apply (b : ℕ) (F : PosLocalGaugeObs4) :
    shift b F = posLocalGaugeShift4^[b] F := by
  rw [shift, pow_apply_eq_iterate]

theorem shift_add (b c : ℕ) (F : PosLocalGaugeObs4) :
    shift (b+c) F = shift b (shift c F) := by
  simp only [shift_apply, Function.iterate_add_apply]

def series (b N : ℕ) (F : PosLocalGaugeObs4) : PosLocalGaugeObs4 :=
  ∑ j ∈ Finset.range N, shift (b*j) F

theorem series_one (b : ℕ) (F : PosLocalGaugeObs4) : series b 1 F = F := by
  simp [series, shift_apply]

theorem telescope (b N : ℕ) (F : PosLocalGaugeObs4) :
    F - (series b N F - shift b (series b N F)) = shift (b*N) F := by
  induction N with
  | zero => simp [series, shift_apply]
  | succ N ih =>
    have hs : series b (N+1) F = series b N F + shift (b*N) F :=
      Finset.sum_range_succ _ _
    rw [hs, map_add, Nat.mul_succ, Nat.add_comm, shift_add]
    linear_combination (norm := abel) ih

def Uses (F : PosLocalGaugeObs4) (E : Set LinkZ4) : Prop :=
  ∀ U V : ConfigZ4, (∀ e ∈ E, U e = V e) → F.val U = F.val V

def later (k : ℕ) (e : LinkZ4) : LinkZ4 :=
  ((e.1.1, e.1.2.1, e.1.2.2.1, e.1.2.2.2 + k), e.2)

theorem Uses.translates {F : PosLocalGaugeObs4} {E : Set LinkZ4} (hf : Uses F E) (b N : ℕ) :
    Uses (series b N F) {e | ∃ j < N, ∃ l ∈ E, later (b*j) l = e} := by
  intro U V huv
  rw [series, Submodule.coe_sum, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [shift_apply, posLocalGaugeShift4_iterate]
  exact hf _ _ fun l hl => huv _ ⟨j, Finset.mem_range.mp hj, l, hl, rfl⟩

def strip (P : ℤ → ℤ → ℤ → Fin 4 → Prop) (lo hi : ℤ) : Set LinkZ4 :=
  {e | P e.1.1 e.1.2.1 e.1.2.2.1 e.2 ∧ lo ≤ e.1.2.2.2 ∧ e.1.2.2.2 ≤ hi}

theorem Uses.strip_series {F : PosLocalGaugeObs4} {P : ℤ → ℤ → ℤ → Fin 4 → Prop}
    {lo hi : ℤ} (hf : Uses F (strip P lo hi)) (b N : ℕ) :
    Uses (series b N F) (strip P lo (hi + ↑(b*(N-1)))) := by
  intro U V huv
  refine hf.translates b N U V ?_
  rintro _ ⟨j,hj,e,⟨he,hlo,hhi⟩,rfl⟩
  have hj' := Nat.mul_le_mul_left b (show j ≤ N - 1 by omega)
  refine huv _ ⟨he,?_,?_⟩ <;> dsimp only [later] <;> omega

variable {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72)

abbrev centered (F : PosLocalGaugeObs4) : PosLocalGaugeObs4 :=
  osCenter (wilson4DInfiniteOS β hβ) F

theorem Uses.center {F : PosLocalGaugeObs4} {E : Set LinkZ4} (hf : Uses F E) :
    Uses (centered hβ F) E := by
  intro U V huv
  change F.val U - _ * (1:ℝ) = F.val V - _ * (1:ℝ)
  rw [hf U V huv]

abbrev embed : PosLocalGaugeObs4 →ₗ[ℝ] OSHilbert (wilson4DInfiniteOS β hβ) :=
  osEmbed (wilson4DInfiniteOS β hβ)

theorem shift_embed (b : ℕ) (F : PosLocalGaugeObs4) :
    embed hβ (shift b F) = (osTransfer (wilson4DInfiniteOS β hβ))^[b] (embed hβ F) := by
  rw [shift_apply]
  exact (osTransfer_iterate_embed (wilson4DInfiniteOS β hβ) b F).symm

def repair (F : PosLocalGaugeObs4) (b N : ℕ) : PosLocalGaugeObs4 :=
  series b N (centered hβ F)

theorem repair_local {F : PosLocalGaugeObs4} {P : ℤ → ℤ → ℤ → Fin 4 → Prop}
    {lo hi : ℤ} (hf : Uses F (strip P lo hi)) (b N : ℕ) :
    Uses (repair hβ F b N) (strip P lo (hi + ↑(b*(N-1)))) :=
  (hf.center hβ).strip_series b N

theorem repair_orth (F : PosLocalGaugeObs4) (b N : ℕ) :
    ⟪embed hβ (repair hβ F b N), osVac (wilson4DInfiniteOS β hβ)⟫ = 0 := by
  rw [repair, series, map_sum, sum_inner]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [shift_embed]
  exact Slab.iter_vacuum_orth (wilson4DInfiniteOS β hβ)
    (osEmbed_center_orth_vac (wilson4DInfiniteOS β hβ) F) _

theorem error (F : PosLocalGaugeObs4) (b N : ℕ) :
    let T := osTransfer (wilson4DInfiniteOS β hβ)
    let x := embed hβ (centered hβ F)
    let y := embed hβ (repair hβ F b N)
    x - (y - T^[b] y) = T^[b*N] x := by
  dsimp only
  rw [← shift_embed, ← shift_embed, ← map_sub, ← map_sub, repair, telescope]

theorem contraction (F : PosLocalGaugeObs4) (n : ℕ) :
    let x := embed hβ (centered hβ F)
    ‖(osTransfer (wilson4DInfiniteOS β hβ))^[n] x‖ ≤ (1/4:ℝ)^n * ‖x‖ := by
  refine (Slab.wilson_norm hβ n (x := embed hβ (centered hβ F))
    (osEmbed_center_orth_vac (wilson4DInfiniteOS β hβ) F)).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) _)
    (norm_nonneg _)

theorem estimate (F : PosLocalGaugeObs4) (b N : ℕ) :
    let T := osTransfer (wilson4DInfiniteOS β hβ)
    let x := embed hβ (centered hβ F)
    let y := embed hβ (repair hβ F b N)
    (1-(1/4:ℝ)^b) * ‖y‖ ≤ (1-(1/4:ℝ)^(b*N)) * ‖x‖ ∧
      ‖x - (y - T^[b] y)‖ ≤ (1/4:ℝ)^(b*N) * ‖x‖ := by
  constructor
  · have hc : ‖embed hβ (repair hβ F b N)‖ ≤
        (∑ j ∈ Finset.range N, ((1/4:ℝ)^b)^j) * ‖embed hβ (centered hβ F)‖ := by
      rw [repair, series, map_sum, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [shift_embed, ← pow_mul]
      exact contraction hβ F (b*j)
    have hd := mul_le_mul_of_nonneg_left hc
      (sub_nonneg.mpr (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) (n := b)))
    rw [← mul_assoc, mul_neg_geom_sum, ← pow_mul] at hd
    exact hd
  · rw [error hβ F b N]
    exact contraction hβ F _

theorem uniform (F : PosLocalGaugeObs4) {b : ℕ} (hb : 0 < b) (N : ℕ) :
    let T := osTransfer (wilson4DInfiniteOS β hβ)
    let x := embed hβ (centered hβ F)
    let y := embed hβ (repair hβ F b N)
    ‖y‖ ≤ (4/3:ℝ) * ‖x‖ ∧ ‖x - (y - T^[b] y)‖ ≤ (1/4:ℝ)^N * ‖x‖ := by
  obtain ⟨hc,hr⟩ := estimate hβ F b N
  have hp : (1/4:ℝ)^b ≤ 1/4 := by
    simpa using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
      (show 1 ≤ b from hb)
  constructor
  · have hl := mul_le_mul_of_nonneg_right hp (norm_nonneg (embed hβ (repair hβ F b N)))
    have hh := mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/4) (b*N))
      (norm_nonneg (embed hβ (centered hβ F)))
    linarith only [hc,hl,hh]
  · exact hr.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_of_pos_left N hb))
      (norm_nonneg _))

open Filter Topology

theorem slab {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72) {τ a : ℝ},
      0 < a → a ≤ τ →
      ∀ {P : ℤ → ℤ → ℤ → Fin 4 → Prop} {lo hi : ℤ} {F : PosLocalGaugeObs4},
      Uses F (strip P lo hi) →
      let b := ⌊τ/a⌋₊
      let x := embed hβ (centered hβ F)
      let y := embed hβ (repair hβ F b N)
      Uses (repair hβ F b N) (strip P lo (hi + ↑(b*(N-1)))) ∧
        ↑(b*(N-1)) * a ≤ (↑(N-1):ℝ) * τ ∧
        ‖y‖ ≤ (4/3:ℝ) * ‖x‖ ∧
        ‖x - (y - (osTransfer (wilson4DInfiniteOS β hβ))^[b] y)‖ ≤ ε * ‖x‖ := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  obtain ⟨N,hN,hc⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually (gt_mem_nhds hε))).exists
  refine ⟨N,hN,?_⟩
  intro β hβ τ a ha hτ P lo hi F hf
  let b := ⌊τ/a⌋₊
  have hb : 0 < b := Nat.floor_pos.mpr ((one_le_div ha).mpr hτ)
  obtain ⟨hy,hr⟩ := uniform hβ F hb N
  refine ⟨repair_local hβ hf b N, ?_, hy, hr.trans (mul_le_mul_of_nonneg_right hc.le
    (norm_nonneg _))⟩
  have hl : (b:ℝ) * a ≤ τ :=
    (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg (ha.le.trans hτ) ha.le))
  rw [Nat.cast_mul, mul_comm (b:ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)

theorem block_price {τ a : ℝ} (hτ : 0 < τ) (ha : 0 < a) :
    (1/4:ℝ)^⌊τ/a⌋₊ ≤ a / τ := by
  let b := ⌊τ/a⌋₊
  have h₁ : τ/a ≤ 4^(b:ℕ) := by
    have hh := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 3) b
    norm_num at hh
    have hl : τ/a < (b:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hh,hl,Nat.cast_nonneg (α := ℝ) b]
  rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) hτ, one_mul, mul_comm a]
  exact (div_le_iff₀ ha).mp h₁

theorem same_support {τ a ε : ℝ} (hτ : 0 < τ) (ha : 0 < a) (hc : a/τ ≤ ε) :
    Transfer.Repairs ((osTransfer (wilson4DInfiniteOS β hβ)) ^ ⌊τ/a⌋₊)
      (osVac (wilson4DInfiniteOS β hβ)) (1-ε) ε := by
  intro x hx
  refine ⟨x,le_rfl,?_⟩
  rw [sub_sub_cancel, pow_apply_eq_iterate]
  exact (Slab.wilson_norm hβ _ hx).trans (mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (by linarith) (by linarith) _).trans ((block_price hτ ha).trans hc))
    (norm_nonneg _))

theorem signal_cost {x : OSHilbert (wilson4DInfiniteOS β hβ)}
    (hx : ⟪x,osVac (wilson4DInfiniteOS β hβ)⟫ = 0)
    {b : ℕ} {L : ℝ} (hs : L ≤ Slab.moment (wilson4DInfiniteOS β hβ) x b) :
    4^b * L ≤ ‖x‖^2 := by
  have h := (hs.trans (Slab.upper_of_norm _ b (Slab.wilson_norm hβ b hx))).trans
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by linarith : 0 ≤ 18*β) (by linarith : 18*β ≤ 1/4) b)
      (sq_nonneg _))
  rwa [one_div, inv_pow, le_inv_mul_iff₀ (by positivity)] at h

theorem vanishing {β a : ℕ → ℝ} (hb : ∀ k, 0 < β k ∧ β k < 1 / 72)
    (ha : ∀ k, 0 < a k) (hz : Tendsto a atTop (𝓝 0)) {τ : ℝ} (hτ : 0 < τ)
    (x : ∀ k, OSHilbert (wilson4DInfiniteOS (β k) (hb k)))
    (hx : ∀ k, ⟪x k,osVac (wilson4DInfiniteOS (β k) (hb k))⟫ = 0)
    {M : ℝ} (hm : ∀ᶠ k in atTop, ‖x k‖^2 ≤ M) :
    Tendsto (fun k => Slab.moment (wilson4DInfiniteOS (β k) (hb k))
      (x k) ⌊τ / a k⌋₊) atTop (𝓝 0) := by
  have ht : Tendsto (fun k => a k / τ * M) atTop (𝓝 0) := by
    simpa using (hz.div_const τ).mul_const M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun k => Slab.moment_nonneg _ _ _) ?_
  filter_upwards [hm] with k hk
  let b := ⌊τ / a k⌋₊
  have hh := signal_cost (hb k) (hx k) (b := b) le_rfl
  have hl := (le_inv_mul_iff₀ (by positivity : 0 < (4:ℝ)^b)).mpr hh
  rw [← inv_pow, ← one_div] at hl
  exact hl.trans (mul_le_mul (block_price hτ (ha k)) hk (sq_nonneg _) (div_nonneg (ha k).le hτ.le))

section Relative

open Slab
variable {x : OSHilbert (wilson4DInfiniteOS β hβ)}
    (hx : ⟪x,osVac (wilson4DInfiniteOS β hβ)⟫ = 0)

include hx

private theorem next_even (n : ℕ) :
    moment _ x (2*n+1) ≤ (1/4:ℝ) * moment _ x (2*n) := by
  let S := wilson4DInfiniteOS β hβ
  rw [show 2*n+1 = n+(1+n) by omega, diagonal, moment_double]
  have h := upper_of_norm S 1 (wilson_norm hβ 1 (iter_vacuum_orth S hx n))
  rw [pow_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

theorem next (k : ℕ) :
    moment _ x (k+1) ≤ (1/4:ℝ) * moment _ x k := by
  let S := wilson4DInfiniteOS β hβ
  rcases Nat.even_or_odd k with ⟨n,hn⟩ | ⟨n,hn⟩
  · rw [show k = 2*n by omega]
    exact next_even hβ hx n
  by_cases hp : 0 < moment S x (k+1)
  · have hc := moment_cs S x k 1
    have hu := next_even hβ hx (n+1)
    rw [show 2*(n+1) = k+1 by omega] at hu
    rw [show 1+(k+1) = k+1+1 by omega] at hc
    apply le_of_mul_le_mul_right _ hp
    linarith only [hc,mul_le_mul_of_nonneg_left hu (moment_nonneg S x k)]
  · exact (le_of_not_gt hp).trans (mul_nonneg (by norm_num) (moment_nonneg S x k))

theorem two_times (k b : ℕ) :
    (4:ℝ)^b * moment _ x (k+b) ≤ moment _ x k := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, mul_assoc, ← Nat.add_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left (by
      linarith only [next hβ hx (k+b)]) (by positivity)) ih

theorem physical_ratio {t u a : ℝ} (ht : 0 ≤ t) (hu : t < u) (ha : 0 < a) :
    moment _ x ⌊u/a⌋₊ ≤ (a/(u-t)) * moment _ x ⌊t/a⌋₊ := by
  let k := ⌊t/a⌋₊
  let n := ⌊u/a⌋₊
  have hd : 0 < u-t := sub_pos.mpr hu
  have hf : k + ⌊(u-t)/a⌋₊ ≤ n := by
    apply Nat.le_floor
    rw [Nat.cast_add]
    refine (add_le_add (Nat.floor_le (div_nonneg ht ha.le))
      (Nat.floor_le (div_nonneg hd.le ha.le))).trans ?_
    rw [← add_div, add_sub_cancel]
  have he := (le_inv_mul_iff₀ (by positivity : 0 < (4:ℝ)^(n-k))).mpr
    (two_times hβ hx k (n-k))
  rw [Nat.add_sub_of_le (by omega : k ≤ n), ← inv_pow, ← one_div] at he
  have hp := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
    (show ⌊(u-t)/a⌋₊ ≤ n-k by omega)
  exact he.trans (mul_le_mul_of_nonneg_right (hp.trans (block_price hd ha))
    (moment_nonneg _ _ _))

end Relative

theorem late_vanishing {β a : ℕ → ℝ} (hb : ∀ i, 0 < β i ∧ β i < 1 / 72)
    (ha : ∀ i, 0 < a i) (hz : Tendsto a atTop (𝓝 0)) {t u : ℝ} (ht : 0 < t) (hu : t < u)
    (x : ∀ i, OSHilbert (wilson4DInfiniteOS (β i) (hb i)))
    (hx : ∀ i, ⟪x i,osVac (wilson4DInfiniteOS (β i) (hb i))⟫ = 0)
    {M : ℝ} (hm : ∀ᶠ i in atTop,
      Slab.moment (wilson4DInfiniteOS (β i) (hb i)) (x i) ⌊t / a i⌋₊ ≤ M) :
    Tendsto (fun i => Slab.moment (wilson4DInfiniteOS (β i) (hb i))
      (x i) ⌊u / a i⌋₊) atTop (𝓝 0) := by
  have hh : Tendsto (fun i => a i / (u-t) * M) atTop (𝓝 0) := by
    simpa using (hz.div_const (u-t)).mul_const M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (.of_forall fun i => Slab.moment_nonneg _ _ _) ?_
  filter_upwards [hm] with i hi
  exact (physical_ratio (hb i) (hx i) ht.le hu (ha i)).trans
    (mul_le_mul_of_nonneg_left hi (div_nonneg (ha i).le (sub_nonneg.mpr hu.le)))

theorem norm_lower (F : PosLocalGaugeObs4) (b : ℕ) {N : ℕ} (hN : 0 < N) :
    ‖embed hβ (centered hβ F)‖ ≤ ‖embed hβ (repair hβ F b N)‖ := by
  let S := wilson4DInfiniteOS β hβ
  let x := embed hβ (centered hβ F)
  let y := embed hβ (repair hβ F b N)
  have he : ⟪x,y⟫ = ∑ j ∈ Finset.range N, Slab.moment S x (b*j) := by
    unfold y
    rw [repair, series, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [shift_embed]
    rfl
  have hh : ‖x‖^2 ≤ ⟪x,y⟫ := by
    rw [he]
    have hl := Finset.single_le_sum (f := fun j => Slab.moment S x (b*j))
      (fun j _ => Slab.moment_nonneg S x _) (Finset.mem_range.mpr hN)
    simpa [Slab.moment] using hl
  have hb := hh.trans ((le_abs_self _).trans (abs_real_inner_le_norm x y))
  rw [sq] at hb
  by_cases hx : 0 < ‖x‖
  · exact le_of_mul_le_mul_left hb hx
  · exact (le_of_not_gt hx).trans (norm_nonneg y)

def square : Set LinkZ4 :=
  {(originZ4,0), (stepSiteZ4 originZ4 0,1), (stepSiteZ4 originZ4 1,0), (originZ4,1)}

theorem square_uses : Uses spatialPlaqPosObs square := by
  intro U V h
  change spatialPlaqObs U = spatialPlaqObs V
  unfold spatialPlaqObs plaquetteHolZ4
  rw [h (originZ4,0) (by simp [square]), h (stepSiteZ4 originZ4 0,1) (by simp [square]),
    h (stepSiteZ4 originZ4 1,0) (by simp [square]), h (originZ4,1) (by simp [square])]

theorem plaquette {b N : ℕ} (hb : 0 < b) (hN : 0 < N) :
    let S := wilson4DInfiniteOS β hβ
    let x := plaqExcitedVec β hβ
    let Y := repair hβ spatialPlaqPosObs b N
    let y := embed hβ Y
    Uses Y {e | ∃ j < N, ∃ l ∈ square, later (b*j) l = e} ∧
      ⟪y,osVac S⟫ = 0 ∧ (1/4:ℝ) * Real.exp (-12*β) ≤ ‖y‖^2 ∧
      ‖y‖ ≤ (4/3:ℝ) * ‖x‖ ∧
      ‖x - (y - (osTransfer S)^[b] y)‖ ≤ (1/4:ℝ)^(b*N) * ‖x‖ := by
  exact ⟨(square_uses.center hβ).translates b N,
    repair_orth hβ spatialPlaqPosObs b N, (wilson4D_plaq_os_norm_sq_ge hβ).trans
      (pow_le_pow_left₀ (norm_nonneg _) (norm_lower hβ spatialPlaqPosObs b hN) 2),
    (uniform hβ spatialPlaqPosObs hb N).1, (estimate hβ spatialPlaqPosObs b N).2⟩

theorem time_block (S : DiscreteOSSystem) (b : ℕ) :
    Transfer.Block ((osTransfer S)^b) (osVac S) := by
  refine ⟨osVac_norm S, ?_, ?_, ?_, ?_⟩
  · rw [pow_apply_eq_iterate, Function.iterate_fixed (osTransfer_vac S)]
  · intro x y
    rw [pow_apply_eq_iterate, pow_apply_eq_iterate, Slab.move]
  · intro x
    rw [pow_apply_eq_iterate]
    exact Slab.moment_nonneg S x b
  · intro x
    have h : ‖(osTransfer S)^[b] x‖ ≤ ‖x‖ := by
      induction b with
      | zero => exact le_rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact (osTransfer_norm_le _ _).trans ih
    rw [pow_apply_eq_iterate]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (by rw [sq]; exact mul_le_mul_of_nonneg_left h (norm_nonneg _)))

theorem inverse_approx {b : ℕ} (hb : 0 < b) :
    let S := wilson4DInfiniteOS β hβ
    ∃ R : OSHilbert S →L[ℝ] OSHilbert S,
      Transfer.ReducedInverse ((osTransfer S)^b) (osVac S) R ∧ ‖R‖ ≤ 4/3 ∧
      ∀ (F : PosLocalGaugeObs4) (N : ℕ),
      let x := embed hβ (centered hβ F)
      ‖R x - embed hβ (repair hβ F b N)‖ ≤ (4/3:ℝ) * (1/4:ℝ)^(b*N) * ‖x‖ := by
  let S := wilson4DInfiniteOS β hβ
  have B := time_block S b
  have hc : Transfer.Coercive ((osTransfer S)^b) (osVac S) (3/4) := by
    refine (Transfer.coercive_iff_repairs B (by norm_num) (by norm_num)
      (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mpr ?_
    intro x hx
    refine ⟨x,by norm_num,?_⟩
    rw [sub_sub_cancel, pow_apply_eq_iterate]
    have hq : (18*β)^b ≤ 1/4 := by
      have hh := pow_le_pow_of_le_one (by linarith : 0 ≤ 18*β) (by linarith)
        (show 1 ≤ b from hb)
      rw [pow_one] at hh
      linarith
    exact (Slab.wilson_norm hβ b hx).trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _))
  obtain ⟨R,hR,hn⟩ := hc.inverse B (by norm_num) (by norm_num)
  norm_num at hn
  refine ⟨R,hR,hn,?_⟩
  intro F N
  let y := embed hβ (repair hβ F b N)
  let x := embed hβ (centered hβ F)
  have he : R (y - (osTransfer S)^[b] y) = y := by
    rw [← pow_apply_eq_iterate, hR.left]
    exact Transfer.center_eq (repair_orth hβ F b N)
  have hh := R.le_of_opNorm_le hn (x - (y - (osTransfer S)^[b] y))
  rw [map_sub, he] at hh
  dsimp only
  rw [mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_left (estimate hβ F b N).2 (by norm_num))

end Gromov.Quantum.WilsonLocal
