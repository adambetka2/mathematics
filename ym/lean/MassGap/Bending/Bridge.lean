module

public import MassGap.Bending.Boost
public import MassGap.Bending.Sharp
public import MassGap.Bending.Price
public import MassGap.Bending.Mixture
public import MassGap.Bending.Current

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Filter Real Set Topology MeasureTheory
namespace YMMassGap.Bending

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

structure Probe (X : Type*) [MeasurableSpace X] (S : Spectrum) (m : ℝ)
    (J : Jet V) (L : ℝ → Submodule ℝ V) : Prop where
  nonneg : 0 ≤ m
  spectrum : m ≤ S.edge
  excited : S.Excited
  bands : BandLaw J L
  normal : Quiet L (J.response 0) S.edge
  orderings : ∀ M, m < M → Quiet L J.T00 M → Orders.Germ X m M

variable {X : Type*} [MeasurableSpace X] {S : Spectrum} {m h t b p : ℝ}
    {J : Jet V} {L : ℝ → Submodule ℝ V}

namespace Probe

theorem packets (P : Probe X S m J L) : Ward.Packets m S.edge := by
  rcases P.spectrum.eq_or_lt with he|hl
  · exact Ward.converse (by linarith only [he,P.nonneg])
  exact Orders.germ (P.orderings S.edge hl ((normal_iff_energy P.bands _).mp P.normal))

theorem interval (P : Probe X S m J L) : S.edge/2 ≤ m ∧ m ≤ S.edge :=
  ⟨by linarith only [Ward.threshold P.nonneg P.packets],P.spectrum⟩

theorem detection (P : Probe X S m J L) (hh : 0 < h) (ht : S.cut < t) :
    0 < m ↔ 0 < liminf (fun i => Relative.score S h 2 (Return.time t i)) atTop := by
  rw [Relative.exact_edge P.excited hh ht (by decide : 2 ≠ (0:ℕ))]
  constructor
  · intro hm
    exact pow_pos (Difference.ht_mask hh (hm.trans_le P.spectrum)) _
  · intro hp
    have hg : 0 < S.edge := S.nonneg.lt_of_ne (by
      intro he
      simp [← he,Difference.mask] at hp)
    linarith only [hg,P.interval.1]

theorem returns (P : Probe X S m J L) {k : ℕ} (hh : 0 < h) (hk : k ≠ 0)
    (ht : S.cut < t) (hp : 0 < p) (hr : Return.Survives (Difference.D S h k) k p t) :
    0 < m ∧ log (p/((2*t)^k * Difference.D S h k t))/(2*t) ≤ m :=
  ⟨Return.mass P.nonneg P.packets P.excited hh hk ht hp hr,
    Return.quantitative P.nonneg P.packets P.excited hh hk ht hp hr⟩

theorem current (P : Probe X S m J L) {ρ K : ℝ} (hr : 0 ≤ ρ) (hK : 0 < K)
    (hB : ∃ᶠ l in 𝓝[>] (0:ℝ), ∃ᶠ s in atTop, Current.Block (S.D s) (S.D (s+l)) l ρ K) :
    ρ^2/(2*K) ≤ m := Current.sharp P.nonneg P.packets hr hK hB

theorem affine (P : Probe X S m J L)
    (ν : Measure Radius.Factor) [IsProbabilityMeasure ν]
    {U : ℝ → ℝ} (hb : 0 < b) (h : Radius.mix ν Radius.phi b = p)
    (hU : ∀ᶠ s in atTop, 0 < U s ∧ Radius.mix ν (Radius.profile S s) (U s) = p)
    {K : ℝ} (hK : 0 < K) (hr : ∃ᶠ s in atTop, U s ≤ K*s) :
    b/(2*K) ≤ m := by
  have he := Radius.inverse ν S P.excited hb h hU
  have h₀ : 1/K ≤ S.edge/b := by
    refine ge_of_tendsto_of_frequently he ((hr.and_eventually hU).mono ?_)
    rintro s ⟨hs,hp,_⟩
    rw [div_le_div_iff₀ hK hp]
    linarith
  rw [div_le_div_iff₀ hK hb] at h₀
  rw [div_le_iff₀ (by positivity)]
  linarith only [h₀,mul_le_mul_of_nonneg_right P.interval.1 hK.le]

end Probe

theorem consistency (hx : S.Excited) (hh : 0 < h) (ht : S.cut < t) :
    Tendsto (fun u => Square.contrast S u (2*h*u)) atTop
      (𝓝 (liminf (fun i => Relative.score S h 2 (Return.time t i)) atTop)) := by
  rw [Relative.exact_edge hx hh ht (by decide : 2 ≠ (0:ℕ)),
    show Difference.mask h S.edge ^ 2 = Square.response (2*h*S.edge) by
      unfold Difference.mask Square.response;ring_nf]
  exact Square.calibration S (by positivity)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem momentum_trial (P : Probe X S m J L) {c : ℝ} (hc : 0 < c)
    (hp : 0 < p) (hu : p < 1)
    (h : ∃ᶠ s in atTop, ∃ A B Y : H, Y ≠ 0 ∧
      ⟪A,Y⟫ = ⟪B,Y⟫ ∧ ‖B‖^2 ≤ Momentum.fraction S c s*S.D s ∧
      p*S.D s*‖Y‖^2 ≤ ⟪A,Y⟫^2) :
    c^2/(4*log (1/p)) ≤ m := by
  refine Momentum.certificate P.nonneg P.packets hc hp hu ?_
  refine (h.and_eventually (eventually_gt_atTop S.cut)).mono ?_
  rintro s ⟨⟨A,B,Y,hy,he,hb,hl⟩,hs⟩
  rw [he,← sq_abs ⟪B,Y⟫] at hl
  have hh := hl.trans (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm B Y) 2)
  rw [mul_pow] at hh
  exact le_of_mul_le_mul_right ((le_of_mul_le_mul_right hh
    (sq_pos_of_pos (norm_pos_iff.mpr hy))).trans hb) (S.pos hs)

end YMMassGap.Bending
