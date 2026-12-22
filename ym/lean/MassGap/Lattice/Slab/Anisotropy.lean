module

public import MassGap.Lattice.Slab.Trial
public import MassGap.Lattice.Slab.BlockedOS

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace
namespace YMMassGap.Slab

open Excitation

variable {b c : ℝ}

theorem square_response (hb : Window b) :
    |mean spatialPlaqObs b - b*(1/4)| ≤ 256*b^2 ∧
    |mean temporal b - b*(1/4)| ≤ 256*b^2 ∧
    |blocked temporal b| ≤ 256*b^2 := by
  rw [blocked,mean_eq _ hb, mean_eq _ hb, mean_eq _ hb]
  refine ⟨le_of_tendsto
    ((wilson4DInfExpect_tendsto_cube hb spatialPlaqObs_isLocalObs4).sub tendsto_const_nhds).abs
    (eventually_atTop.2 ⟨1,fun _ => Patch.spatial_cube hb⟩),
    le_of_tendsto ((wilson4DInfExpect_tendsto_cube hb temporal_local).sub tendsto_const_nhds).abs
      (eventually_atTop.2 ⟨1,fun _ => Patch.temporal_cube hb⟩),
    le_of_tendsto (wilson4DInfExpect_tendsto_cube hb (local_block temporal_local)).abs
      (eventually_atTop.2 ⟨2,fun _ => Patch.rect_cube hb⟩)⟩

lemma blocked_spatial (b : ℝ) : blocked spatialPlaqObs b = mean spatialPlaqObs b := by
  rw [blocked, show spatialPlaqObs ∘ decimate = spatialPlaqObs from funext spatial_block]

theorem directional_error (hb : Window b) (hc : Window c) :
    |((blocked spatialPlaqObs c - blocked temporal c) -
      (mean spatialPlaqObs b - mean temporal b)) - c/4| ≤ 512*(c^2+b^2) := by
  rw [blocked_spatial]
  obtain ⟨ub,vb,_⟩ := square_response hb
  obtain ⟨uc,_,wc⟩ := square_response hc
  rw [abs_le] at ub vb uc wc ⊢
  constructor <;> linarith

theorem obstruction (hb : Window b) (hc : Window c) (hle : b ≤ c) (hs : c ≤ 1/8192) :
    c/16 ≤ max |blocked spatialPlaqObs c - mean spatialPlaqObs b|
                 |blocked temporal c - mean temporal b| := by
  have hh := (abs_le.mp (directional_error hb hc)).1
  have h1 := le_trans (le_abs_self (blocked spatialPlaqObs c - mean spatialPlaqObs b))
    (le_max_left _ |blocked temporal c - mean temporal b|)
  have h2 := le_trans (neg_le_abs (blocked temporal c - mean temporal b))
    (le_max_right |blocked spatialPlaqObs c - mean spatialPlaqObs b| _)
  have he := pow_le_pow_left₀ hb.1.le hle 2
  have hf := mul_le_mul_of_nonneg_left hs hc.1.le
  linarith

lemma tiny : betaStar ≤ 1/8192 := by
  unfold betaStar
  exact (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (by norm_num)))

def retained (b : ℝ) (hb : Window b) (n : ℕ) :=
  let v := osEmbed (blockedOS b hb) (osCenter (blockedOS b hb) spatialPlaqPosObs)
  moment (blockedOS b hb) v n / ‖v‖^2

theorem retained_eq (hb : Window b) (n : ℕ) : retained b hb n = signal b (2*n) := by
  have h0 := blocked_moment hb 0
  rw [moment, Function.iterate_zero_apply,real_inner_self_eq_norm_sq,Nat.mul_zero] at h0
  dsimp only [retained]
  rw [blocked_moment hb n,h0]
  rfl

theorem controlled_step (hc : 0 < c) (hs : c < betaStar) (hb : 0 < b)
    (hbc : b ≤ start c) {n : ℕ} (hn : 0 < n) :
    ∃ d, ∃ hd : Window d, b < d ∧ d ≤ c ∧
      0 < signal b n ∧ retained d hd n = signal b n ∧
      (∀ v : OSHilbert (blockedOS d hd), ⟪v,osVac (blockedOS d hd)⟫ = 0 →
        ‖(osTransfer (blockedOS d hd))^[n] v‖ ≤ (18*c)^(2*n) * ‖v‖) ∧
      d/16 ≤ max |blocked spatialPlaqObs d - mean spatialPlaqObs b|
                   |blocked temporal d - mean temporal b| := by
  obtain ⟨d,hd,hbd,hdc,hp,he,_⟩ := one_step hc hs hb hbc hn
  have hw : Window b := ⟨hb,hbd.trans hd.2⟩
  refine ⟨d,hd,hbd,hdc,hp,(retained_eq hd n).trans he,?_,
    obstruction hw hd hbd.le (hdc.trans (hs.le.trans tiny))⟩
  intro v hv
  exact (blocked_norm hd n v hv).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_pos (by norm_num) hd.1).le (by linarith) _) (norm_nonneg _))

end YMMassGap.Slab
end
