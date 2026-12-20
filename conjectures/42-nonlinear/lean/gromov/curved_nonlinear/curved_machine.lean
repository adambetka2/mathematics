module

public import gromov.curved_nonlinear.sharp_clock
public import gromov.curved.jet
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

/-! Position-dependent curved-target linear solver (`CurvedMachine`), sharpened `κ = 4/3`
curved Nash-Moser iteration with explicit quantitative seed `c.t 0`, and localized curved
nonlinear inversion with derivative loss `sharpLoss k m`. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Gromov.Targets Gromov.Nash Filter Metric Set Topology
open Gromov.Curved (value value_jet)

namespace Gromov.CurvedNonlinear

variable {n q k m d j i : ℕ} {h : R q → Mat q} {x : R n} {B C D t : ℝ}

/-! ### 1. `CurvedMachine`: position-dependent curved-target right inverse -/

/-- A position-dependent smooth linear right-inverse for the curved first variation
`Curved.change h X` on an open subset of `Inputs n q k = R n × Tower n k (R q)`. -/
structure CurvedMachine (n : ℕ) (h : R q → Mat q) (k : ℕ) where
  target : Set (R q)
  targetOpen : IsOpen target
  metricSmooth : ContDiffOn ℝ ∞ h target
  metricSymm : ∀ y ∈ target, ∀ a b, h y a b = h y b a
  domain : Set (Inputs n q k)
  isOpen : IsOpen domain
  inTarget : ∀ z ∈ domain, value n k (R q) z.2 ∈ target
  coeff : Inputs n q k → Coef n q k
  regular : ContDiffOn ℝ ∞ coeff domain
  solves : ∀ {X : R n → R q} {t : R n → Mat n} {x : R n},
    Reg X x → (x, jet k X x) ∈ domain → Reg t x →
    (∀ᶠ y in 𝓝 x, ∀ i l, t y i l = t y l i) →
    Curved.change h X (fun y => coeff (y, jet k X y) (jet k t y)) x = t x

namespace CurvedMachine

variable (S : CurvedMachine n h k) {X : R n → R q} {g₀ : R n → Mat n}

/-- One linearized Newton correction for `Curved.induced h X = g₀`. -/
def correction (X : R n → R q) (g₀ : R n → Mat n) (x : R n) : R q :=
  S.coeff (x, jet k X x) (jet k (g₀ - Curved.induced h X) x)

lemma metric_reg {y : R q} (hy : y ∈ S.target) : Reg h y := by
  filter_upwards [S.targetOpen.eventually_mem hy] with z hz
  exact S.metricSmooth.contDiffAt (S.targetOpen.mem_nhds hz)

lemma coeff_reg {z : Inputs n q k} (hz : z ∈ S.domain) : Reg S.coeff z := by
  filter_upwards [S.isOpen.eventually_mem hz] with w hw
  exact S.regular.contDiffAt (S.isOpen.mem_nhds hw)

lemma val_in_target (hd : (x, jet k X x) ∈ S.domain) : X x ∈ S.target := by
  have hv := S.inTarget _ hd
  simpa [value_jet] using hv

lemma reg (hX : Reg X x) (hd : (x, jet k X x) ∈ S.domain) (hg : Reg g₀ x) :
    Reg (S.correction X g₀) x := by
  have hh : Reg h (X x) := S.metric_reg (S.val_in_target hd)
  have hz : Reg (fun y => (y, jet k X y)) x :=
    ((Reg.of_global contDiff_id).and (hX.jet_reg k)).mono fun _ hy => hy.1.prodMk hy.2
  exact ((S.coeff_reg hd).comp (f := fun y => (y, jet k X y)) hz).bilin
    ((hg.sub (reg_induced hh hX)).jet_reg k)
    (ContinuousLinearMap.id ℝ (Coef n q k))

lemma exact_step (hX : Reg X x) (hd : (x, jet k X x) ∈ S.domain) (hg : Reg g₀ x)
    (hs : ∀ᶠ y in 𝓝 x, ∀ i l, g₀ y i l = g₀ y l i) :
    Curved.change h X (S.correction X g₀) =ᶠ[𝓝 x] g₀ - Curved.induced h X := by
  have hcont : ContinuousAt (fun y => (y, jet k X y)) x :=
    continuousAt_id.prodMk (jet_smooth hX.atPt k).continuousAt
  have hu := hcont (S.isOpen.mem_nhds hd)
  filter_upwards [eventually_eventually_nhds.mpr hX, hu,
    eventually_eventually_nhds.mpr hg, eventually_eventually_nhds.mpr hs,
    eventually_eventually_nhds.mpr hu] with z hz ht hr he ht'
  have hh : Reg h (X z) := S.metric_reg (S.val_in_target ht)
  refine S.solves hz ht ((show Reg g₀ z from hr).sub (reg_induced hh hz)) ?_
  filter_upwards [he, ht'] with y hy hyt
  intro i l
  simp only [Pi.sub_apply, hy i l, induced_symm (S.metricSymm _ (S.val_in_target hyt)) i l]

lemma correction_zero (he : g₀ =ᶠ[𝓝 x] Curved.induced h X) : S.correction X g₀ x = 0 := by
  have hu : g₀ - Curved.induced h X =ᶠ[𝓝 x] 0 := he.mono fun _ hy => sub_eq_zero.mpr hy
  rw [correction, jet_zero hu, map_zero]

lemma low (hC : ‖S.coeff (x, jet k X x)‖ ≤ C) (hB : Control k (g₀ - Curved.induced h X) x B) :
    ‖S.correction X g₀ x‖ ≤ C * B :=
  ((S.coeff _).le_opNorm _).trans (mul_le_mul hC (control_iff.mp hB)
    (norm_nonneg _) ((norm_nonneg _).trans hC))

/-- Compact region inside `S.domain`, together with its compact image in `S.target`. -/
structure Region where
  carrier : Set (Inputs n q k)
  compact : IsCompact carrier
  inside : carrier ⊆ S.domain

def Region.targetSet {S : CurvedMachine n h k} (P : S.Region) : Set (R q) :=
  (fun z : Inputs n q k => value n k (R q) z.2) '' P.carrier

lemma Region.targetCompact {S : CurvedMachine n h k} (P : S.Region) : IsCompact P.targetSet :=
  P.compact.image ((value n k (R q)).continuous.comp continuous_snd)

lemma Region.targetInside {S : CurvedMachine n h k} (P : S.Region) : P.targetSet ⊆ S.target := by
  rintro _ ⟨z, hz, rfl⟩
  exact S.inTarget z (P.inside hz)

/-- Universal structural constants for `ShiftGrowth (m - k - 1) r (S.correction X g₀)`
expressed purely as a function of `(n, q, k, r)` (independent of `S, h, X, g₀, m`). -/
structure HighConsts (n q k r : ℕ) where
  K_comp : ℝ
  K_comp_pos : 1 ≤ K_comp
  K_comp_spec : ∀ (m : ℕ) {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : R n → F} {u : F → G} {x : R n} {B C t : ℝ},
    Reg f x → Reg u (f x) → 1 ≤ t → 1 ≤ B →
    Control r u (f x) C → ShiftGrowth m r f x B t →
    ShiftGrowth m r (u ∘ f) x (K_comp * C * B ^ r) t
  K_tx : ℝ
  K_tx_pos : 1 ≤ K_tx
  K_tx_spec : ∀ {m : ℕ}, k ≤ m → ∀ {f : R n → R q} {x : R n} {B t : ℝ},
    Reg f x → 1 ≤ t → ShiftGrowth m (k + r) f x B t →
    ShiftGrowth (m - k) r (jet k f) x (K_tx * B) t
  K_tg : ℝ
  K_tg_pos : 1 ≤ K_tg
  K_tg_spec : ∀ {m : ℕ}, k ≤ m → ∀ {f : R n → Mat n} {x : R n} {B t : ℝ},
    Reg f x → 1 ≤ t → ShiftGrowth m (k + r) f x B t →
    ShiftGrowth (m - k) r (jet k f) x (K_tg * B) t
  K_ind : ℝ
  K_ind_pos : 1 ≤ K_ind
  K_ind_spec : ∀ {m : ℕ}, 1 ≤ m →
    ∀ {h : R q → Mat q} {X : R n → R q} {x : R n} {M B t : ℝ},
      Reg h (X x) → Reg X x → 1 ≤ t → 1 ≤ B →
      Control (k + r) h (X x) M → ShiftGrowth m (k + r + 1) X x B t →
      ShiftGrowth (m - 1) (k + r) (Curved.induced h X) x (K_ind * M * B ^ (k + r + 2)) t

lemma highConsts_exists (n q k r : ℕ) : Nonempty (HighConsts n q k r) := by
  obtain ⟨K1, h1, H1⟩ := ShiftGrowth.comp_exists n r
  obtain ⟨K2, h2, H2⟩ := ShiftGrowth.tower_estimate n (R q) k r
  obtain ⟨K3, h3, H3⟩ := ShiftGrowth.tower_estimate n (Mat n) k r
  obtain ⟨K4, h4, H4⟩ := ShiftGrowth.induced_estimate n q (k + r)
  exact ⟨⟨K1, h1, H1, K2, h2, H2, K3, h3, H3, K4, h4, H4⟩⟩

def Khigh (n q k r : ℕ) : HighConsts n q k r := (highConsts_exists n q k r).some

/-- Explicit closed-form `ShiftGrowth (m - k - 1) r` multiplier for `S.correction X g₀`,
linear in `C_coeff` (the `C^r` bound on `S.coeff`) and `M_h` (the `C^{k+r}` bound on `h`). -/
def highFactor (n q k r : ℕ) (C_coeff M_h B_data R_x : ℝ) : ℝ :=
  let H := Khigh n q k r
  2 ^ r * (H.K_comp * C_coeff * (max R_x (H.K_tx * B_data)) ^ r) *
    (H.K_tg * (B_data + H.K_ind * M_h * B_data ^ (k + r + 2)))

lemma highFactor_nonneg (n q k r : ℕ) {C_coeff M_h B_data R_x : ℝ}
    (hC : 0 ≤ C_coeff) (hM : 0 ≤ M_h) (hB : 0 ≤ B_data) (hR : 0 ≤ R_x) :
    0 ≤ highFactor n q k r C_coeff M_h B_data R_x := by
  unfold highFactor
  have h1 := zero_le_one.trans (Khigh n q k r).K_comp_pos
  have h2 := zero_le_one.trans (Khigh n q k r).K_tx_pos
  have h3 := zero_le_one.trans (Khigh n q k r).K_tg_pos
  have h4 := zero_le_one.trans (Khigh n q k r).K_ind_pos
  have hmax : 0 ≤ max R_x ((Khigh n q k r).K_tx * B_data) := le_max_of_le_left hR
  positivity

/-- Explicit `ShiftGrowth (m - k - 1) r` estimate for `S.correction X g₀`, requiring
`k + 1 ≤ m`, `Control r S.coeff`, `Control (k + r) h`, and `ShiftGrowth m (k + r + 1) X`. -/
theorem high_explicit {r : ℕ} (hm : k + 1 ≤ m) {C_coeff M_h B_data R_x : ℝ}
    (hB : 1 ≤ B_data) (hR : 1 ≤ R_x)
    (hX : Reg X x) (hd : (x, jet k X x) ∈ S.domain) (hg : Reg g₀ x) (ht : 1 ≤ t)
    (hx_norm : ‖x‖ ≤ R_x)
    (hCc : Control r S.coeff (x, jet k X x) C_coeff)
    (hMh : Control (k + r) h (X x) M_h)
    (hXg : ShiftGrowth m (k + r + 1) X x B_data t)
    (hgg : ShiftGrowth (m - 1) (k + r) g₀ x B_data t) :
    ShiftGrowth (m - k - 1) r (S.correction X g₀) x
      (highFactor n q k r C_coeff M_h B_data R_x) t := by
  let H := Khigh n q k r
  have hC0 : 0 ≤ C_coeff := hCc.nonneg
  have hM0 : 0 ≤ M_h := hMh.nonneg
  have hB0 : 0 ≤ B_data := zero_le_one.trans hB
  have hR0 : 0 ≤ R_x := zero_le_one.trans hR
  have h1 : 1 ≤ H.K_comp := H.K_comp_pos
  have h2 : 1 ≤ H.K_tx := H.K_tx_pos
  have h3 : 1 ≤ H.K_tg := H.K_tg_pos
  have h4 : 1 ≤ H.K_ind := H.K_ind_pos
  have hh : Reg h (X x) := S.metric_reg (S.val_in_target hd)
  have hjX : ShiftGrowth (m - k) r (jet k X) x (H.K_tx * B_data) t :=
    H.K_tx_spec (by omega) hX ht (hXg.mono ht le_rfl (Nat.le_succ _) le_rfl)
  have hid : ShiftGrowth (m - k - 1) r (id : R n → R n) x R_x t :=
    (ShiftGrowth.id_bound (m - k - 1) r x ht).mono ht le_rfl le_rfl (max_le hR hx_norm)
  let Bz : ℝ := max R_x (H.K_tx * B_data)
  have hBz1 : 1 ≤ Bz := hR.trans (le_max_left _ _)
  have hZ : ShiftGrowth (m - k - 1) r (fun y => (y, jet k X y)) x Bz t :=
    (hid.mono ht le_rfl le_rfl (le_max_left _ _)).prodMk
      (hjX.mono ht (by omega) le_rfl (le_max_right _ _))
      contDiff_id.contDiffAt (hX.jet_reg k).atPt
  have hZr : Reg (fun y => (y, jet k X y)) x :=
    ((Reg.of_global contDiff_id).and (hX.jet_reg k)).mono fun _ hy => hy.1.prodMk hy.2
  have hcoeff : ShiftGrowth (m - k - 1) r (S.coeff ∘ fun y => (y, jet k X y)) x
      (H.K_comp * C_coeff * Bz ^ r) t :=
    H.K_comp_spec (m - k - 1) hZr (S.coeff_reg hd) ht hBz1 hCc hZ
  have hind : ShiftGrowth (m - 1) (k + r) (Curved.induced h X) x
      (H.K_ind * M_h * B_data ^ (k + r + 2)) t :=
    H.K_ind_spec (by omega) hh hX ht hB hMh hXg
  have hdiff : ShiftGrowth (m - 1) (k + r) (g₀ - Curved.induced h X) x
      (B_data + H.K_ind * M_h * B_data ^ (k + r + 2)) t :=
    hgg.sub hind hg.atPt (reg_induced hh hX).atPt
  have hjdiff : ShiftGrowth ((m - 1) - k) r (jet k (g₀ - Curved.induced h X)) x
      (H.K_tg * (B_data + H.K_ind * M_h * B_data ^ (k + r + 2))) t :=
    H.K_tg_spec (by omega) (hg.sub (reg_induced hh hX)) ht hdiff
  have hsub_eq : (m - 1) - k = m - k - 1 := by omega
  rw [hsub_eq] at hjdiff
  have hbil := hcoeff.bilin hjdiff ht ((S.coeff_reg hd).comp (f := fun y => (y, jet k X y)) hZr)
    ((hg.sub (reg_induced hh hX)).jet_reg k) (ContinuousLinearMap.id ℝ (Coef n q k))
  refine hbil.mono ht le_rfl le_rfl ?_
  have hid_norm : ‖ContinuousLinearMap.id ℝ (Coef n q k)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  unfold highFactor
  dsimp only [H, Bz]
  have hBz0 : 0 ≤ max R_x ((Khigh n q k r).K_tx * B_data) := zero_le_one.trans hBz1
  calc
    ‖ContinuousLinearMap.id ℝ (Coef n q k)‖ * 2 ^ r *
        ((Khigh n q k r).K_comp * C_coeff * max R_x ((Khigh n q k r).K_tx * B_data) ^ r) *
        ((Khigh n q k r).K_tg * (B_data + (Khigh n q k r).K_ind * M_h * B_data ^ (k + r + 2)))
      ≤ 1 * 2 ^ r *
        ((Khigh n q k r).K_comp * C_coeff * max R_x ((Khigh n q k r).K_tx * B_data) ^ r) *
        ((Khigh n q k r).K_tg * (B_data + (Khigh n q k r).K_ind * M_h * B_data ^ (k + r + 2))) := by
        gcongr
    _ = _ := by ring

end CurvedMachine

/-! ### 2. `CurvedSetup`, `CurvedInput`, `CurvedStage`, and explicit quantitative `CurvedRun` -/

/-- Uniform analytic setup for curved-target Nash-Moser inversion on a compact set `K`,
carrying explicit base-order constants `(D, C_coeff, M_h, B, R_x)` so that the initial
frequency `c.t 0` and neighborhood radius `ε = 1 / c.t 0 ^ sharpPower k m` are explicit. -/
structure CurvedSetup (S : CurvedMachine n h k) (m : ℕ) where
  hm : k + 1 ≤ m
  K : Set (R n)
  compact : IsCompact K
  δ : ℝ
  pos : 0 < δ
  P : S.Region
  D : ℝ
  nonneg : 0 ≤ D
  coeff : ∀ z ∈ P.carrier, ‖S.coeff z‖ ≤ D
  C_coeff : ℝ
  C_coeff_pos : 1 ≤ C_coeff
  coeff_high : ∀ z ∈ P.carrier, Control (k + 1 + sharpStart k m) S.coeff z C_coeff
  M_h : ℝ
  M_h_pos : 1 ≤ M_h
  metric_bound : ∀ y ∈ P.targetSet,
    Control (max (k + 2) (2 * k + 1 + sharpStart k m)) h y M_h
  B : ℝ
  large : 1 ≤ B
  R_x : ℝ
  R_x_large : 1 ≤ R_x
  outer_bound : ∀ x ∈ cthickening (δ * 2) K, ‖x‖ ≤ R_x

variable {S : CurvedMachine n h k} {c : SharpClock k m}
  {X u : R n → R q} {g₀ : R n → Mat n} {Z : CurvedSetup S m}

def CurvedSetup.outer (Z : CurvedSetup S m) : Set (R n) := cthickening (Z.δ * 2) Z.K

lemma CurvedSetup.closed (Z : CurvedSetup S m) (i : ℕ) : IsClosed (zone Z.K Z.δ i) :=
  Z.compact.cthickening.isClosed

lemma CurvedSetup.sub (Z : CurvedSetup S m) (i : ℕ) : zone Z.K Z.δ i ⊆ Z.outer :=
  cthickening_mono (mul_le_mul_of_nonneg_left (elapsed_lt i).le Z.pos.le) _

structure CurvedInput (Z : CurvedSetup S m) (X : R n → R q) (g₀ : R n → Mat n) : Prop where
  map : ∀ x ∈ Z.outer, Reg X x
  target : ∀ x ∈ Z.outer, Reg g₀ x
  sym : ∀ x ∈ Z.outer, ∀ᶠ y in 𝓝 x, ∀ i l, g₀ y i l = g₀ y l i
  off : ∀ x ∉ Z.K, g₀ x = Curved.induced h X x
  bound : DataBound Z.outer X g₀ (sharpOrder k m) Z.B
  guard : ∀ x ∈ Z.outer, ∀ v : R n → R q, ContDiffAt ℝ ∞ v x → Control m v x Z.δ →
    (x, jet k (X + v) x) ∈ Z.P.carrier

structure CurvedStage (Z : CurvedSetup S m) (c : SharpClock k m) (i : ℕ) (u : R n → R q) : Prop where
  smooth : ContDiff ℝ ∞ u
  off : Off (zone Z.K Z.δ i) u
  bounds : SharpHistory c Z.D i u
  small : Small m u Z.δ

def CurvedError (h : R q → Mat q) (c : SharpClock k m) (X : R n → R q) (g₀ : R n → Mat n)
    (u : R n → R q) (k i d : ℕ) : Prop :=
  Small k (g₀ - Curved.induced h (X + u)) (1 / c.t i ^ d)

def curvedStep (S : CurvedMachine n h k) (c : SharpClock k m) (X : R n → R q) (g₀ : R n → Mat n)
    (i : ℕ) (u : R n → R q) : R n → R q :=
  u + c.update i (S.correction (X + u) g₀)

namespace CurvedInput

lemma unchanged (I : CurvedInput Z X g₀) (hs : CurvedStage Z c i u)
    (hx : x ∉ zone Z.K Z.δ i) :
    g₀ =ᶠ[𝓝 x] Curved.induced h (X + u) := by
  filter_upwards [(Z.closed i).isOpen_compl.eventually_mem hx] with y hy
  have he : X + u =ᶠ[𝓝 y] X := by
    filter_upwards [hs.off.near (Z.closed i) hy] with z hz
    simp [hz]
  rw [I.off y (fun hK => hy (self_subset_cthickening Z.K hK))]
  have he' : (X + u) y = X y := he.eq_of_nhds
  funext a b
  simp only [Curved.induced, he', he.fderiv_eq]

lemma vanish (I : CurvedInput Z X g₀) (hs : CurvedStage Z c i u) :
    Off (zone Z.K Z.δ i) (S.correction (X + u) g₀) :=
  fun _ hx => S.correction_zero (I.unchanged hs hx)

lemma compact (I : CurvedInput Z X g₀) (hs : CurvedStage Z c i u) :
    HasCompactSupport (S.correction (X + u) g₀) :=
  (I.vanish hs).compact Z.compact.cthickening

lemma smooth (I : CurvedInput Z X g₀) (hs : CurvedStage Z c i u) :
    ContDiff ℝ ∞ (S.correction (X + u) g₀) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ zone Z.K Z.δ i
  · have hx' := Z.sub i hx
    exact (S.reg ((I.map x hx').add (Reg.of_global hs.smooth))
      (Z.P.inside (I.guard x hx' u hs.smooth.contDiffAt (hs.small x)))
      (I.target x hx')).atPt
  · exact contDiffAt_const.congr_of_eventuallyEq ((I.vanish hs).near (Z.closed i) hx)

lemma low (I : CurvedInput Z X g₀) (hs : CurvedStage Z c i u)
    (e : CurvedError h c X g₀ u k i d) :
    Bound 0 (S.correction (X + u) g₀) (Z.D / c.t i ^ d) := by
  refine bound_zero.mpr fun x => ?_
  by_cases hx : x ∈ zone Z.K Z.δ i
  · have hC := Z.coeff _ (I.guard x (Z.sub i hx) u hs.smooth.contDiffAt (hs.small x))
    simpa only [← mul_div_assoc, mul_one] using S.low (X := X + u) hC (e x)
  · rw [I.vanish hs x hx, norm_zero]
    exact div_nonneg Z.nonneg (pow_nonneg (c.pos _).le _)

lemma next (I : CurvedInput Z X g₀) (hs : CurvedStage Z c i u)
    (e : CurvedError h c X g₀ u k i (sharpPower k m))
    (ht : (2 : ℝ) ^ sharpStart k m / Z.δ ≤ c.t 0)
    (hl : ceiling n q m Z.D / Z.δ ≤ c.t 0) :
    CurvedStage Z c (i + 1) (curvedStep S c X g₀ i u) := by
  have hv := I.smooth hs
  have hb := hs.bounds.next hs.smooth hv (I.compact hs) Z.nonneg (I.low hs e)
  exact ⟨hs.smooth.add (smooth_reg hv _ _),
    sharp_off_next hs.off (I.vanish hs) Z.pos ht, hb, hb.low Z.nonneg Z.pos hl⟩

lemma all_orders (I : CurvedInput Z X g₀) (r : ℕ) :
    ∃ B, 1 ≤ B ∧ DataBound Z.outer X g₀ r B := by
  have hc : IsCompact Z.outer := Z.compact.cthickening
  obtain ⟨B, hB, H⟩ := compact_control hc (fun x hx => (I.map x hx).atPt) r
  obtain ⟨C, hC, J⟩ := compact_control hc (fun x hx => (I.target x hx).atPt) r
  exact ⟨max B C, hB.trans (le_max_left _ _), fun x hx =>
    ⟨(H x hx).mono le_rfl (le_max_left _ _), (J x hx).mono le_rfl (le_max_right _ _)⟩⟩

/-- Segment containment: for `u` and `u + Y` both `Z.δ`-small at order `m`, the straight line
`(X + u) x + s • Y x` (`s ∈ [0, 1]`) stays inside `Z.P.targetSet ⊆ S.target`. -/
lemma seg_in_target (I : CurvedInput Z X g₀) (hs : CurvedStage Z c i u)
    (hn : CurvedStage Z c (i + 1) (curvedStep S c X g₀ i u))
    {x : R n} (hx : x ∈ Z.outer) {s : ℝ} (hsI : s ∈ Set.Icc (0 : ℝ) 1) :
    (X + u) x + s • c.update i (S.correction (X + u) g₀) x ∈ Z.P.targetSet := by
  let Y := c.update i (S.correction (X + u) g₀)
  let w : R n → R q := (1 - s) • u + s • (u + Y)
  have hsu : ContDiff ℝ ∞ (u + Y) := hn.smooth
  have hw1 : ContDiff ℝ ∞ ((1 - s) • u) := contDiff_const.smul hs.smooth
  have hw2 : ContDiff ℝ ∞ (s • (u + Y)) := contDiff_const.smul hsu
  have hw_smooth : ContDiff ℝ ∞ w := hw1.add hw2
  have hw_ctrl : Control m w x Z.δ := by
    intro l hl
    have h1 := hs.small x l hl
    have h2 : ‖iteratedFDeriv ℝ l (u + Y) x‖ ≤ Z.δ := hn.small x l hl
    have hs0 : 0 ≤ s := hsI.1
    have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hsI.2
    change ‖iteratedFDeriv ℝ l ((1 - s) • u + s • (u + Y)) x‖ ≤ Z.δ
    rw [iteratedFDeriv_add_apply (hw1.contDiffAt.of_le (by simp)) (hw2.contDiffAt.of_le (by simp)),
      iteratedFDeriv_const_smul_apply (hs.smooth.contDiffAt.of_le (by simp)),
      iteratedFDeriv_const_smul_apply (hsu.contDiffAt.of_le (by simp))]
    calc
      ‖(1 - s) • iteratedFDeriv ℝ l u x + s • iteratedFDeriv ℝ l (u + Y) x‖
        ≤ ‖(1 - s) • iteratedFDeriv ℝ l u x‖ + ‖s • iteratedFDeriv ℝ l (u + Y) x‖ :=
          norm_add_le _ _
      _ = (1 - s) * ‖iteratedFDeriv ℝ l u x‖ + s * ‖iteratedFDeriv ℝ l (u + Y) x‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hs1, Real.norm_of_nonneg hs0]
      _ ≤ (1 - s) * Z.δ + s * Z.δ := by gcongr
      _ = Z.δ := by ring
  have hmem := I.guard x hx w hw_smooth.contDiffAt hw_ctrl
  have hval : value n k (R q) (jet k (X + w) x) = (X + u) x + s • Y x := by
    rw [value_jet]
    funext a
    simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [← hval]
  exact ⟨_, hmem, rfl⟩

/-- Curved step bound at order `k`, using only `Small (k + 1)` on the update and error. -/
lemma step_bound (I : CurvedInput Z X g₀) (hs : CurvedStage Z c i u)
    (hn : CurvedStage Z c (i + 1) (curvedStep S c X g₀ i u))
    (hy : Small (k + 1) (c.update i (S.correction (X + u) g₀)) B)
    (hv : Small (k + 1) (S.correction (X + u) g₀ - c.update i (S.correction (X + u) g₀)) C) :
    Small k (g₀ - Curved.induced h (X + curvedStep S c X g₀ i u))
      (‖curvedTri n q‖ * 4 ^ k * (2 ^ k + 2) *
          (k.factorial * Z.M_h * (Z.B + Z.δ) ^ k) * (Z.B + Z.δ) ^ 2 * C +
        curvedRemConst n q k Z.M_h (Z.B + Z.δ) (2 * Z.δ) * B ^ 2) := by
  intro x
  let Y := c.update i (S.correction (X + u) g₀)
  let V := S.correction (X + u) g₀
  have hBX1 : 1 ≤ Z.B + Z.δ := by linarith [Z.large, Z.pos]
  by_cases hx : x ∈ Z.outer
  · have hXu : Reg (X + u) x := (I.map x hx).add (Reg.of_global hs.smooth)
    have hVs : ContDiff ℝ ∞ V := I.smooth hs
    have hYs : ContDiff ℝ ∞ Y := smooth_reg hVs _ _
    have he := S.exact_step hXu
      (Z.P.inside (I.guard x hx u hs.smooth.contDiffAt (hs.small x)))
      (I.target x hx) (I.sym x hx)
    have hseg : ((X + u) x, Y x) ∈ segOpen S.target := fun s hsI =>
      Z.P.targetInside (I.seg_in_target hs hn hx hsI)
    have hM : ∀ s ∈ Set.Icc (0 : ℝ) 1, Control (k + 2) h ((X + u) x + s • Y x) Z.M_h :=
      fun s hsI => (Z.metric_bound _ (I.seg_in_target hs hn hx hsI)).mono (le_max_left _ _) le_rfl
    have hXu_ctrl : Control (k + 1) (X + u) x (Z.B + Z.δ) :=
      ((I.bound x hx).1.mono (by
        have := Z.hm; unfold sharpOrder; omega) le_rfl).add
        ((hs.small x).mono Z.hm le_rfl) (I.map x hx).atPt hs.smooth.contDiffAt
    have hY_cap : Control (k + 1) Y x (2 * Z.δ) := by
      have hsub : Y = (u + Y) - u := by funext y; simp
      rw [hsub]
      refine (((hn.small x).mono Z.hm le_rfl).sub ((hs.small x).mono Z.hm le_rfl)
        hn.smooth.contDiffAt hs.smooth.contDiffAt).mono le_rfl (le_of_eq (by ring))
    rw [curvedStep, ← add_assoc]
    exact curved_step_bound S.targetOpen S.metricSmooth hXu (Reg.of_global hYs) (Reg.of_global hVs)
      he hseg hM hBX1 hXu_ctrl hY_cap (hy x) (hv x)
  · have he := I.unchanged hn (fun hz => hx (Z.sub _ hz))
    have hz : g₀ - Curved.induced h (X + curvedStep S c X g₀ i u) =ᶠ[𝓝 x] 0 :=
      he.mono fun _ hy' => sub_eq_zero.mpr hy'
    rw [control_iff, jet_zero hz, norm_zero]
    have hC0 : 0 ≤ C := (hv x).nonneg
    have hM0 : 0 ≤ Z.M_h := zero_le_one.trans Z.M_h_pos
    have hBX0 : 0 ≤ Z.B + Z.δ := zero_le_one.trans hBX1
    have hR0 : 0 ≤ 2 * Z.δ := by linarith [Z.pos]
    have hrem0 := curvedRemConst_nonneg n q k hM0 hBX0 hR0
    positivity

end CurvedInput

/-! ### 3. Explicit base-order improvement and general high-order improvement -/

/-- Explicit base-order constant `C_base` entering the seed `c.t 0` of `SharpClock k m`. -/
def CurvedSetup.baseConst (Z : CurvedSetup S m) : ℝ :=
  let r₀ := k + 1 + sharpStart k m
  let B_data := Z.B + ceiling n q (k + r₀ + 1) Z.D
  let A := CurvedMachine.highFactor n q k r₀ Z.C_coeff Z.M_h B_data Z.R_x
  let L := (Ksmooth n q (k + 1)).cost * Z.D
  ‖curvedTri n q‖ * 4 ^ k * (2 ^ k + 2) *
      (k.factorial * Z.M_h * (Z.B + Z.δ) ^ k) * (Z.B + Z.δ) ^ 2 * A +
    curvedRemConst n q k Z.M_h (Z.B + Z.δ) (2 * Z.δ) * L ^ 2

/-- Explicit initial frequency `t₀(Z)` of the sharpened `κ = 4/3` clock. -/
def CurvedSetup.seedFreq (Z : CurvedSetup S m) : ℝ :=
  max Z.baseConst
    (max ((2 : ℝ) ^ sharpStart k m / Z.δ)
      (max (ceiling n q m Z.D / Z.δ)
        (max 64 ((2 : ℝ) ^ sharpStart k m))))

lemma CurvedSetup.high_explicit (Z : CurvedSetup S m) (r : ℕ)
    {C_c M_h B_x : ℝ} (hC0_in : 0 ≤ C_c) (hM0_in : 0 ≤ M_h) (hB : 1 ≤ B_x)
    (hCc : ∀ z ∈ Z.P.carrier, Control r S.coeff z C_c)
    (hMh : ∀ y ∈ Z.P.targetSet, Control (k + r) h y M_h)
    (I : CurvedInput Z X g₀) (hs : CurvedStage Z c i u)
    (hdata : DataBound Z.outer X g₀ (k + r + 1) B_x) :
    Small r (S.correction (X + u) g₀)
      (CurvedMachine.highFactor n q k r C_c M_h (B_x + ceiling n q (k + r + 1) Z.D) Z.R_x *
        c.prev i ^ ((r + (k + 1)) - m)) := by
  have hp := ceiling_nn n q (k + r + 1) Z.nonneg
  let B_tot := B_x + ceiling n q (k + r + 1) Z.D
  have hBtot : 1 ≤ B_tot := hB.trans (le_add_of_nonneg_right hp)
  have hC0 : 0 ≤ CurvedMachine.highFactor n q k r C_c M_h B_tot Z.R_x :=
    CurvedMachine.highFactor_nonneg n q k r hC0_in hM0_in
      (zero_le_one.trans hBtot) (zero_le_one.trans Z.R_x_large)
  intro x
  have ht := c.prev_one i
  by_cases hx : x ∈ zone Z.K Z.δ i
  · have hx' := Z.sub i hx
    obtain ⟨hx_b, hg_b⟩ := hdata x hx'
    have hmem := I.guard x hx' u hs.smooth.contDiffAt (hs.small x)
    have hX_sg : ShiftGrowth m (k + r + 1) X x B_x (c.prev i) :=
      ShiftGrowth.of_control hx_b ht m
    have hu_sg : ShiftGrowth m (k + r + 1) u x (ceiling n q (k + r + 1) Z.D) (c.prev i) :=
      hs.bounds.high Z.nonneg x (k + r + 1)
    have hXu_sg : ShiftGrowth m (k + r + 1) (X + u) x B_tot (c.prev i) :=
      hX_sg.add hu_sg (I.map x hx').atPt hs.smooth.contDiffAt
    have hg_sg : ShiftGrowth (m - 1) (k + r) g₀ x B_tot (c.prev i) :=
      ShiftGrowth.of_control (hg_b.mono (Nat.le_succ _) (le_add_of_nonneg_right hp)) ht (m - 1)
    have hres := S.high_explicit Z.hm hBtot Z.R_x_large
      ((I.map x hx').add (Reg.of_global hs.smooth)) (Z.P.inside hmem)
      (I.target x hx') ht (Z.outer_bound x hx')
      (hCc _ hmem) (hMh _ ⟨_, hmem, by dsimp only; exact value_jet (X + u) x k⟩) hXu_sg hg_sg
    have hres0 := hres.nonneg
    intro l hl
    refine (hres l hl).trans ?_
    have hexp : l - (m - k - 1) ≤ (r + (k + 1)) - m := by have := Z.hm; omega
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht hexp) hres0
  · rw [control_iff, jet_zero ((I.vanish hs).near (Z.closed i) hx), norm_zero]
    exact mul_nonneg hC0 (pow_nonneg (zero_le_one.trans ht) _)

/-- Required data regularity for exponent `d` under the sharpened `κ = 4/3` clock. -/
def sharpNeeded (k m d : ℕ) : ℕ := 2 * k + 2 + sharpDepth k m d

/-- Explicit base-exponent improvement step (using `Z.baseConst`, with ZERO hidden constants). -/
lemma CurvedSetup.improvement_base (Z : CurvedSetup S m)
    (I : CurvedInput Z X g₀) (hs : CurvedStage Z c i u)
    (hn : CurvedStage Z c (i + 1) (curvedStep S c X g₀ i u))
    (e : CurvedError h c X g₀ u k i (sharpPower k m)) :
    Small k (g₀ - Curved.induced h (X + curvedStep S c X g₀ i u))
      (Z.baseConst / c.t (i + 1) ^ (sharpPower k m + 2)) := by
  let r₀ := k + 1 + sharpStart k m
  have hdata : DataBound Z.outer X g₀ (k + r₀ + 1) Z.B := fun x hx =>
    let ⟨h1, h2⟩ := I.bound x hx
    ⟨h1.mono (by unfold sharpOrder; omega) le_rfl,
      h2.mono (by unfold sharpOrder; omega) le_rfl⟩
  have hhigh := Z.high_explicit r₀ (zero_le_one.trans Z.C_coeff_pos)
    (zero_le_one.trans Z.M_h_pos) Z.large Z.coeff_high
    (fun y hy => (Z.metric_bound y hy).mono (by omega) le_rfl) I hs hdata
  have hhigh_eq : (r₀ + (k + 1)) - m = (2 * k + 2 + sharpStart k m) - m := by omega
  rw [hhigh_eq] at hhigh
  have hA0 := CurvedMachine.highFactor_nonneg n q k r₀ (zero_le_one.trans Z.C_coeff_pos)
    (zero_le_one.trans Z.M_h_pos)
    (zero_le_one.trans (Z.large.trans (le_add_of_nonneg_right (ceiling_nn n q (k + r₀ + 1) Z.nonneg))))
    (zero_le_one.trans Z.R_x_large)
  have hsm := I.smooth hs
  have hcp := I.compact hs
  have hy := c.update_low hsm hcp Z.nonneg (I.low hs e)
  have hv := c.update_error (d := sharpPower k m) hsm hcp hA0 hhigh (Nat.le_add_right _ _)
  refine (I.step_bound hs hn hy hv).mono le_rfl ?_
  have hsq := c.squared (d := sharpPower k m) le_rfl i ((Ksmooth n q (k + 1)).cost * Z.D)
  have hrem0 : 0 ≤ curvedRemConst n q k Z.M_h (Z.B + Z.δ) (2 * Z.δ) :=
    curvedRemConst_nonneg n q k (zero_le_one.trans Z.M_h_pos)
      (by linarith [Z.large, Z.pos]) (by linarith [Z.pos])
  unfold CurvedSetup.baseConst
  dsimp only
  rw [add_div, mul_div_assoc (curvedRemConst _ _ _ _ _ _)]
  exact add_le_add (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hsq hrem0)

/-- General high-exponent improvement step (for `Run.rapid` bootstrapping to `C^∞`). -/
theorem CurvedSetup.improvement (Z : CurvedSetup S m) (hd : sharpPower k m ≤ d) (hB : 1 ≤ B) :
    ∃ C : ℝ, ∀ {X : R n → R q} {g₀ : R n → Mat n} {c : SharpClock k m} {i : ℕ} {u : R n → R q},
      CurvedInput Z X g₀ → DataBound Z.outer X g₀ (sharpNeeded k m d) B →
      CurvedStage Z c i u → CurvedStage Z c (i + 1) (curvedStep S c X g₀ i u) →
      sharpDepth k m d ≤ sharpPasses k m i → CurvedError h c X g₀ u k i d →
      Small k (g₀ - Curved.induced h (X + curvedStep S c X g₀ i u))
        (C / c.t (i + 1) ^ (d + 2)) := by
  let r := k + 1 + sharpDepth k m d
  obtain ⟨C_c, hCc1, HCc⟩ := Nash.compact_control Z.P.compact
    (fun z hz => (S.coeff_reg (Z.P.inside hz)).atPt) r
  obtain ⟨M_h', hMh1, HMh⟩ := Nash.compact_control Z.P.targetCompact
    (fun y hy => (S.metric_reg (Z.P.targetInside hy)).atPt) (k + r)
  let B_tot := B + ceiling n q (k + r + 1) Z.D
  let A := CurvedMachine.highFactor n q k r C_c M_h' B_tot Z.R_x
  let L := (Ksmooth n q (k + 1)).cost * Z.D
  refine ⟨‖curvedTri n q‖ * 4 ^ k * (2 ^ k + 2) *
      (k.factorial * Z.M_h * (Z.B + Z.δ) ^ k) * (Z.B + Z.δ) ^ 2 * A +
    curvedRemConst n q k Z.M_h (Z.B + Z.δ) (2 * Z.δ) * L ^ 2, ?_⟩
  intro X g₀ c i u I hdata hs hn hp e
  have hdata' : DataBound Z.outer X g₀ (k + r + 1) B := by
    have hr : k + r + 1 = sharpNeeded k m d := by unfold r sharpNeeded; omega
    rwa [hr]
  have hhigh := Z.high_explicit r (zero_le_one.trans hCc1) (zero_le_one.trans hMh1)
    hB HCc HMh I hs hdata'
  have hhigh_eq : (r + (k + 1)) - m = (2 * k + 2 + sharpDepth k m d) - m := by unfold r; omega
  rw [hhigh_eq] at hhigh
  have hA0 := CurvedMachine.highFactor_nonneg n q k r (zero_le_one.trans hCc1)
    (zero_le_one.trans hMh1)
    (zero_le_one.trans (hB.trans (le_add_of_nonneg_right (ceiling_nn n q (k + r + 1) Z.nonneg))))
    (zero_le_one.trans Z.R_x_large)
  have hsm := I.smooth hs
  have hcp := I.compact hs
  have hy := c.update_low hsm hcp Z.nonneg (I.low hs e)
  have hv := c.update_error (d := d) hsm hcp hA0 hhigh hp
  refine (I.step_bound hs hn hy hv).mono le_rfl ?_
  have hsq := c.squared hd i L
  have hrem0 : 0 ≤ curvedRemConst n q k Z.M_h (Z.B + Z.δ) (2 * Z.δ) :=
    curvedRemConst_nonneg n q k (zero_le_one.trans Z.M_h_pos)
      (by linarith [Z.large, Z.pos]) (by linarith [Z.pos])
  rw [add_div, mul_div_assoc (curvedRemConst _ _ _ _ _ _)]
  exact add_le_add (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hsq hrem0)

/-! ### 4. Iteration path, rapid decay, `C^∞` convergence, and exact curved inversion -/

def curvedPath (S : CurvedMachine n h k) (c : SharpClock k m) (X : R n → R q) (g₀ : R n → Mat n) :
    ℕ → R n → R q :=
  Nat.rec 0 (curvedStep S c X g₀)

def curvedIncrement (S : CurvedMachine n h k) (c : SharpClock k m) (X : R n → R q)
    (g₀ : R n → Mat n) (i : ℕ) : R n → R q :=
  c.update i (S.correction (X + curvedPath S c X g₀ i) g₀)

lemma curvedPath_next (S : CurvedMachine n h k) (c : SharpClock k m) (X : R n → R q)
    (g₀ : R n → Mat n) (i : ℕ) :
    curvedPath S c X g₀ (i + 1) = curvedPath S c X g₀ i + curvedIncrement S c X g₀ i := rfl

def curvedSolution (S : CurvedMachine n h k) (c : SharpClock k m) (X : R n → R q)
    (g₀ : R n → Mat n) (x : R n) : R q :=
  ∑' i, curvedIncrement S c X g₀ i x

structure CurvedRun (Z : CurvedSetup S m) (c : SharpClock k m) (X : R n → R q)
    (g₀ : R n → Mat n) : Prop extends CurvedInput Z X g₀ where
  valid : ∀ i, CurvedStage Z c i (curvedPath S c X g₀ i)
  error : ∀ i, CurvedError h c X g₀ (curvedPath S c X g₀ i) k i (sharpPower k m)

/-- Quantitative run theorem: produces a `SharpClock k m` whose initial frequency equals
`Z.seedFreq` *exactly*, so `1 / c.t 0 ^ sharpPower k m = 1 / Z.seedFreq ^ sharpPower k m`. -/
theorem CurvedSetup.run_quantitative (Z : CurvedSetup S m) :
    ∃ c : SharpClock k m, c.t 0 = Z.seedFreq ∧
      ∀ {X : R n → R q} {g₀ : R n → Mat n}, CurvedInput Z X g₀ →
        Small k (g₀ - Curved.induced h X) (1 / c.t 0 ^ sharpPower k m) →
        CurvedRun Z c X g₀ := by
  let Q : ℝ := max Z.baseConst (max ((2 : ℝ) ^ sharpStart k m / Z.δ) (ceiling n q m Z.D / Z.δ))
  obtain ⟨c, hc_eq⟩ := SharpClock.exists_exact_seed k m Q
  have hseed : c.t 0 = Z.seedFreq := by
    rw [hc_eq]
    unfold Q CurvedSetup.seedFreq
    simp only [max_assoc]
  have hC : Z.baseConst ≤ c.t 0 := by
    rw [hseed]; exact le_max_left _ _
  have ht : (2 : ℝ) ^ sharpStart k m / Z.δ ≤ c.t 0 := by
    rw [hseed]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hl : ceiling n q m Z.D / Z.δ ≤ c.t 0 := by
    rw [hseed]; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨c, hseed, ?_⟩
  intro X g₀ I h0
  have good (i : ℕ) : CurvedStage Z c i (curvedPath S c X g₀ i) ∧
      CurvedError h c X g₀ (curvedPath S c X g₀ i) k i (sharpPower k m) := by
    induction i with
    | zero =>
      have hh := sharpHistory_zero (n := n) (q := q) c Z.D
      change CurvedStage Z c 0 0 ∧ CurvedError h c X g₀ 0 k 0 (sharpPower k m)
      refine ⟨⟨contDiff_const, fun _ _ => rfl, hh, hh.low Z.nonneg Z.pos hl⟩, ?_⟩
      rwa [CurvedError, add_zero]
    | succ i ih =>
      have hn := I.next ih.1 ih.2 ht hl
      have e := Z.improvement_base I ih.1 hn ih.2
      exact ⟨hn, e.mono le_rfl (c.reset hC i _)⟩
  exact ⟨I, fun i => (good i).1, fun i => (good i).2⟩

namespace CurvedRun

theorem rapid (R₀ : CurvedRun Z c X g₀) (hd : sharpPower k m ≤ d) :
    ∀ᶠ i in atTop, CurvedError h c X g₀ (curvedPath S c X g₀ i) k i d := by
  induction d, hd using Nat.le_induction with
  | base => exact Eventually.of_forall R₀.error
  | succ d hd ih =>
    obtain ⟨B, hB, hdata⟩ := R₀.toCurvedInput.all_orders (sharpNeeded k m d)
    obtain ⟨C, H⟩ := Z.improvement hd hB
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((ih.and (eventually_ge_atTop (sharpDepth k m d))).and (c.improve C d))
    filter_upwards [eventually_ge_atTop (N + 1)] with i hi'
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    obtain ⟨⟨hi, hp⟩, hc⟩ := hN i (by omega)
    exact (H R₀.toCurvedInput hdata (R₀.valid i) (R₀.valid (i + 1))
      (hp.trans (Nat.le_add_left _ _)) hi).mono le_rfl hc

lemma smooth (R₀ : CurvedRun Z c X g₀) (i : ℕ) :
    ContDiff ℝ ∞ (curvedIncrement S c X g₀ i) :=
  smooth_reg (R₀.toCurvedInput.smooth (R₀.valid i)) _ _

lemma term (R₀ : CurvedRun Z c X g₀) (j : ℕ) (i : ℕ)
    (he : CurvedError h c X g₀ (curvedPath S c X g₀ i) k i d) :
    Bound j (curvedIncrement S c X g₀ i)
      ((Ksmooth n q j).cost * c.t i ^ j * (2 : ℝ) ^ sharpPasses k m i * (Z.D / c.t i ^ d)) :=
  (Ksmooth n q j).bound (R₀.toCurvedInput.smooth (R₀.valid i))
    (R₀.toCurvedInput.compact (R₀.valid i))
    (R₀.toCurvedInput.low (R₀.valid i) he) (c.pos i) _ j le_rfl

theorem majorant (R₀ : CurvedRun Z c X g₀) (j : ℕ) :
    ∃ v : ℕ → ℝ, Summable v ∧ ∀ i, Bound j (curvedIncrement S c X g₀ i) (v i) := by
  let d := sharpPower k m + (j + 2)
  let A := (Ksmooth n q j).cost
  let b := fun i => A * c.t i ^ j * (2 : ℝ) ^ sharpPasses k m i * (Z.D / c.t i ^ sharpPower k m)
  let w := fun i => A * Z.D * (decay i / c.t 0)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (R₀.rapid (d := d) (Nat.le_add_right _ _))
  refine ⟨fun i => if N ≤ i then w i else b i, ?_, ?_⟩
  · have hs : Summable w := (summable_decay.div_const _).mul_left _
    refine hs.congr_atTop ?_
    filter_upwards [eventually_ge_atTop N] with i hi
    simp [hi]
  · intro i
    dsimp only
    split
    · rename_i hi
      have hA := zero_le_one.trans (Ksmooth n q j).pos
      have hp := c.pos i
      have hD := Z.nonneg
      refine (R₀.term j i (hN i hi)).mono ?_
      apply le_trans _ (show A * Z.D * (1 / c.t i) ≤ w i from
        mul_le_mul_of_nonneg_left (c.tail i) (mul_nonneg hA hD))
      rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hp]
      calc
        _ ≤ A * c.t i ^ j * c.t i * Z.D * c.t i := by
          unfold A
          gcongr
          exact c.cost i
        _ = A * Z.D * 1 * c.t i ^ (j + 2) := by rw [pow_add]; ring
        _ ≤ _ := by
          have ht := c.one i
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by unfold d; omega))
            (by unfold A; positivity)
    · exact R₀.term j i (R₀.error i)

theorem limit_smooth (R₀ : CurvedRun Z c X g₀) :
    ContDiff ℝ ∞ (curvedSolution S c X g₀) := by
  choose v hv hv_b using R₀.majorant
  exact contDiff_tsum (N := ⊤) R₀.smooth (fun j _ => hv j) (fun j i x _ => hv_b j i x)

lemma sums (R₀ : CurvedRun Z c X g₀) (x : R n) :
    Summable (fun i => curvedIncrement S c X g₀ i x) := by
  obtain ⟨v, hv, hv_b⟩ := R₀.majorant 0
  exact hv.of_norm_bounded fun i => bound_zero.mp (hv_b i) x

lemma limit_value (R₀ : CurvedRun Z c X g₀) (x : R n) :
    Tendsto (fun i => curvedPath S c X g₀ i x) atTop (𝓝 (curvedSolution S c X g₀ x)) := by
  have he (i : ℕ) : curvedPath S c X g₀ i x =
      ∑ l ∈ Finset.range i, curvedIncrement S c X g₀ l x := by
    induction i with
    | zero => rw [Finset.sum_range_zero]; rfl
    | succ i ih => rw [curvedPath_next, Pi.add_apply, ih, Finset.sum_range_succ]
  simp_rw [he]
  exact (R₀.sums x).hasSum.tendsto_sum_nat

lemma limit_order (R₀ : CurvedRun Z c X g₀) (x : R n) (j : ℕ) :
    Tendsto (fun i => iteratedFDeriv ℝ j (curvedPath S c X g₀ i) x)
      atTop (𝓝 (iteratedFDeriv ℝ j (curvedSolution S c X g₀) x)) := by
  choose v hv hv_b using R₀.majorant
  have he (i : ℕ) : iteratedFDeriv ℝ j (curvedPath S c X g₀ i) x =
      ∑ l ∈ Finset.range i, iteratedFDeriv ℝ j (curvedIncrement S c X g₀ l) x := by
    induction i with
    | zero =>
      change iteratedFDeriv ℝ j (0 : R n → R q) x = _
      simp
    | succ i ih =>
      rw [curvedPath_next, iteratedFDeriv_add_apply ((R₀.valid i).smooth.contDiffAt.of_le (by simp))
        ((R₀.smooth i).contDiffAt.of_le (by simp)), ih, Finset.sum_range_succ]
  have hb : Summable (fun i => iteratedFDeriv ℝ j (curvedIncrement S c X g₀ i) x) :=
    (hv j).of_norm_bounded fun i => hv_b j i x
  unfold curvedSolution
  rw [iteratedFDeriv_tsum_apply (N := ⊤) R₀.smooth (fun a _ => hv a)
    (fun a i y _ => hv_b a i y) (by simp)]
  simp_rw [he]
  exact hb.hasSum.tendsto_sum_nat

lemma limit_deriv (R₀ : CurvedRun Z c X g₀) (x : R n) :
    Tendsto (fun i => fderiv ℝ (curvedPath S c X g₀ i) x)
      atTop (𝓝 (fderiv ℝ (curvedSolution S c X g₀) x)) := by
  obtain ⟨v, hv, hv_b⟩ := R₀.majorant 1
  have hd (i : ℕ) (x : R n) : ‖fderiv ℝ (curvedIncrement S c X g₀ i) x‖ ≤ v i := by
    rw [← norm_iteratedFDeriv_one]
    exact hv_b i x
  have he (i : ℕ) : fderiv ℝ (curvedPath S c X g₀ i) x =
      ∑ l ∈ Finset.range i, fderiv ℝ (curvedIncrement S c X g₀ l) x := by
    induction i with
    | zero =>
      change fderiv ℝ (0 : R n → R q) x = _
      simp
    | succ i ih =>
      rw [curvedPath_next, fderiv_add ((R₀.valid i).smooth.differentiable (by simp) x)
        ((R₀.smooth i).differentiable (by simp) x), ih, Finset.sum_range_succ]
  have hb : Summable (fun i => fderiv ℝ (curvedIncrement S c X g₀ i) x) :=
    hv.of_norm_bounded fun i => hd i x
  unfold curvedSolution
  rw [fderiv_tsum_apply hv (fun i => (R₀.smooth i).differentiable (by simp)) hd (R₀.sums x)]
  simp_rw [he]
  exact hb.hasSum.tendsto_sum_nat

lemma small (R₀ : CurvedRun Z c X g₀) : Small m (curvedSolution S c X g₀) Z.δ :=
  fun x j hj => le_of_tendsto (R₀.limit_order x j).norm
    (Eventually.of_forall fun i => (R₀.valid i).small x j hj)

lemma off_outer (R₀ : CurvedRun Z c X g₀) : Off Z.outer (curvedSolution S c X g₀) := by
  intro x hx
  refine tendsto_nhds_unique (R₀.limit_value x) (tendsto_const_nhds.congr' ?_)
  exact Eventually.of_forall fun i => ((R₀.valid i).off x (fun h' => hx (Z.sub i h'))).symm

lemma metric_limit (R₀ : CurvedRun Z c X g₀) (hx : x ∈ Z.outer) :
    Tendsto (fun i => Curved.induced h (X + curvedPath S c X g₀ i) x) atTop
      (𝓝 (Curved.induced h (X + curvedSolution S c X g₀) x)) := by
  have hval_lim : Tendsto (fun i => (X + curvedPath S c X g₀ i) x) atTop
      (𝓝 ((X + curvedSolution S c X g₀) x)) :=
    tendsto_const_nhds.add (R₀.limit_value x)
  have hmem : (x, jet k (X + curvedSolution S c X g₀) x) ∈ Z.P.carrier :=
    R₀.toCurvedInput.guard x hx (curvedSolution S c X g₀) R₀.limit_smooth.contDiffAt (R₀.small x)
  have hh_cont : ContinuousAt h ((X + curvedSolution S c X g₀) x) :=
    (S.metric_reg (S.val_in_target (Z.P.inside hmem))).atPt.continuousAt
  have hh_lim : Tendsto (fun i => h ((X + curvedPath S c X g₀ i) x)) atTop
      (𝓝 (h ((X + curvedSolution S c X g₀) x))) :=
    hh_cont.tendsto.comp hval_lim
  have ha := (R₀.map x hx).atPt.differentiableAt (by simp)
  have hd_lim : Tendsto (fun i => fderiv ℝ (X + curvedPath S c X g₀ i) x) atTop
      (𝓝 (fderiv ℝ (X + curvedSolution S c X g₀) x)) := by
    rw [fderiv_add ha (R₀.limit_smooth.differentiable (by simp) x)]
    exact (tendsto_const_nhds.add (R₀.limit_deriv x)).congr'
      (Eventually.of_forall fun i =>
        (fderiv_add ha ((R₀.valid i).smooth.differentiable (by simp) x)).symm)
  have H : Continuous (fun z : Mat q × Slope n q => curvedTri n q z.1 z.2 z.2) :=
    (((curvedTri n q).continuous.comp continuous_fst).clm_apply continuous_snd).clm_apply
      continuous_snd
  exact H.continuousAt.tendsto.comp (hh_lim.prodMk_nhds hd_lim)

theorem exact (R₀ : CurvedRun Z c X g₀) :
    Curved.induced h (X + curvedSolution S c X g₀) = g₀ := by
  funext x
  by_cases hx : x ∈ Z.outer
  · have hh : Tendsto (fun i => g₀ x - Curved.induced h (X + curvedPath S c X g₀ i) x)
        atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_inv_atTop_zero.comp c.tends) (fun _ => norm_nonneg _) ?_
      intro i
      refine ((R₀.error i x).val).trans ?_
      rw [Function.comp_apply, ← one_div]
      exact one_div_le_one_div_of_le (c.pos _)
        (le_self_pow₀ (c.one _) (by unfold sharpPower; omega))
    exact (sub_eq_zero.mp (tendsto_nhds_unique
      (tendsto_const_nhds.sub (R₀.metric_limit hx)) hh)).symm
  · have hc : IsClosed Z.outer := Z.compact.cthickening.isClosed
    have he : X + curvedSolution S c X g₀ =ᶠ[𝓝 x] X := by
      filter_upwards [R₀.off_outer.near hc hx] with y hy
      simp [hy]
    rw [R₀.toCurvedInput.off x (fun hh => hx (self_subset_cthickening Z.K hh))]
    have he' : (X + curvedSolution S c X g₀) x = X x := he.eq_of_nhds
    funext a b
    simp only [Curved.induced, he', he.fderiv_eq]

end CurvedRun

/-- Exact curved nonlinear inversion on a compact setup `Z`, with EXPLICIT quantitative
neighborhood radius `ε = 1 / Z.seedFreq ^ sharpPower k m`. -/
theorem sharp_compact_inversion (Z : CurvedSetup S m) :
    0 < 1 / Z.seedFreq ^ sharpPower k m ∧
    ∀ {X : R n → R q} {g₀ : R n → Mat n}, CurvedInput Z X g₀ →
      Small k (g₀ - Curved.induced h X) (1 / Z.seedFreq ^ sharpPower k m) →
      ∃ u : R n → R q, ContDiff ℝ ∞ u ∧ Off Z.outer u ∧ Small m u Z.δ ∧
        Curved.induced h (X + u) = g₀ := by
  obtain ⟨c, hc_eq, H⟩ := Z.run_quantitative
  have hpos : 0 < 1 / Z.seedFreq ^ sharpPower k m := by
    rw [← hc_eq]
    exact one_div_pos.mpr (pow_pos (c.pos 0) _)
  refine ⟨hpos, fun {X g₀} I h0 => ?_⟩
  rw [← hc_eq] at h0
  have R₀ := H I h0
  exact ⟨curvedSolution S c X g₀, R₀.limit_smooth, R₀.off_outer, R₀.small, R₀.exact⟩

lemma curved_stationary (S : CurvedMachine n h k) (c : SharpClock k m) (Y : R n → R q) :
    curvedSolution S c Y (Curved.induced h Y) = 0 := by
  have hu (i : ℕ) : curvedPath S c Y (Curved.induced h Y) i = 0 ∧
      curvedIncrement S c Y (Curved.induced h Y) i = 0 := by
    have e (i : ℕ) (hp : curvedPath S c Y (Curved.induced h Y) i = 0) :
        curvedIncrement S c Y (Curved.induced h Y) i = 0 := by
      funext x
      rw [curvedIncrement, hp, add_zero]
      exact smooth_local (c.pos i) _ _ (fun y _ => S.correction_zero (EventuallyEq.refl _ _))
    induction i with
    | zero => exact ⟨rfl, e 0 rfl⟩
    | succ i ih =>
      have hp : curvedPath S c Y (Curved.induced h Y) (i + 1) = 0 := by
        rw [curvedPath_next, ih.1, ih.2, add_zero]
      exact ⟨hp, e _ hp⟩
  funext x
  unfold curvedSolution
  have hi (i : ℕ) : curvedIncrement S c Y (Curved.induced h Y) i x = 0 := congrFun (hu i).2 x
  simp only [hi, tsum_zero, Pi.zero_apply]

/-! ### 5. Localized curved nonlinear inversion with sharpened loss `sharpLoss k m` -/

lemma curved_compact_region (S : CurvedMachine n h k) {L : Set (R n)} {Y : R n → R q}
    (hL : IsCompact L) (hY : ∀ x ∈ L, Reg Y x) (hf : ∀ x ∈ L, (x, jet k Y x) ∈ S.domain) :
    ∃ (P : S.Region) (η : ℝ), 0 < η ∧
      ∀ x ∈ L, ∀ z : Tower n k (R q), dist z (jet k Y x) ≤ η → (x, z) ∈ P.carrier := by
  let : ProperSpace (Inputs n q k) := FiniteDimensional.proper ℝ _
  have hcont : ContinuousOn (fun x => (x, jet k Y x)) L :=
    fun x hx => (continuousAt_id.prodMk (jet_smooth (hY x hx).atPt k).continuousAt).continuousWithinAt
  have hl := hL.image_of_continuousOn hcont
  obtain ⟨η, hη, hh⟩ := hl.exists_cthickening_subset_open S.isOpen (image_subset_iff.mpr hf)
  refine ⟨⟨_, hl.cthickening, hh⟩, η, hη, fun x hx z hz => ?_⟩
  refine closedBall_subset_cthickening (mem_image_of_mem _ hx) η (mem_closedBall.mpr ?_)
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  exact hz

/-- Curved localized nonlinear inversion with sharpened derivative loss `sharpLoss k m`
(replacing `Nash.loss m = 29 * m + 89` with asymptotic slope `7/3`). -/
theorem curved_localized (S : CurvedMachine n h k) (hm : k + 1 ≤ m)
    {K L : Set (R n)} {Y : R n → R q}
    (hK : IsCompact K) (hL : IsCompact L) (hKL : K ⊆ interior L)
    (hY : ∀ x ∈ L, Reg Y x) (hf : ∀ x ∈ L, (x, jet k Y x) ∈ S.domain)
    {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {X : R n → R q} {e : R n → Mat n},
      (∀ x ∈ L, Reg X x) → (∀ x ∈ L, Control (sharpLoss k m) (X - Y) x ε) →
      ContDiff ℝ ∞ e → (∀ x i l, e x i l = e x l i) → Off K e →
      Small (sharpLoss k m) e ε →
      ∃ u : R n → R q, ContDiff ℝ ∞ u ∧ Off L u ∧ Small m u r ∧
        Curved.induced h (X + u) = Curved.induced h X + e := by
  obtain ⟨P, η, hη, hP⟩ := curved_compact_region S hL hY hf
  obtain ⟨d, hd, hL'⟩ := hK.exists_cthickening_subset_open isOpen_interior hKL
  obtain ⟨D, hD⟩ := P.compact.exists_bound_of_continuousOn
    (S.regular.continuousOn.mono P.inside)
  obtain ⟨C_coeff, hCc1, hCc⟩ := Nash.compact_control P.compact
    (fun z hz => (S.coeff_reg (P.inside hz)).atPt) (k + 1 + sharpStart k m)
  obtain ⟨M_h, hMh1, hMh⟩ := Nash.compact_control P.targetCompact
    (fun y hy => (S.metric_reg (P.targetInside hy)).atPt)
    (max (k + 2) (max (sharpOrder k m) (2 * k + 1 + sharpStart k m)))
  obtain ⟨B, hB, hY_ctrl⟩ := Nash.compact_control hL (fun x hx => (hY x hx).atPt) (sharpLoss k m)
  obtain ⟨R_L, hRL⟩ := hL.exists_bound_of_continuousOn continuousOn_id
  let R_x : ℝ := max 1 R_L
  let δ : ℝ := min r (min (d / 2) (η / 2))
  have hp : 0 < δ := by unfold δ; positivity
  have hδr : δ ≤ r := min_le_left _ _
  have hδd : δ ≤ d / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδη : δ ≤ η / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hw : cthickening (δ * 2) K ⊆ L :=
    (cthickening_mono (show δ * 2 ≤ d by linarith) K).trans (hL'.trans interior_subset)
  let b : ℝ := max (B + 1)
    (‖curvedTri n q‖ * 4 ^ sharpOrder k m *
      ((sharpOrder k m).factorial * M_h * (B + 1) ^ sharpOrder k m) * (B + 1) * (B + 1) + 1)
  have hb : 1 ≤ b := (show 1 ≤ B + 1 by linarith).trans (le_max_left _ _)
  let W : CurvedSetup S m :=
    { hm := hm
      K := K
      compact := hK
      δ := δ
      pos := hp
      P := P
      D := max 0 D
      nonneg := le_max_left _ _
      coeff := fun z hz => (hD z hz).trans (le_max_right _ _)
      C_coeff := C_coeff
      C_coeff_pos := hCc1
      coeff_high := hCc
      M_h := M_h
      M_h_pos := hMh1
      metric_bound := fun y hy => (hMh y hy).mono (by omega) le_rfl
      B := b
      large := hb
      R_x := R_x
      R_x_large := le_max_left _ _
      outer_bound := fun x hx => (hRL x (hw hx)).trans (le_max_right _ _) }
  obtain ⟨ha, H⟩ := sharp_compact_inversion W
  let a : ℝ := 1 / W.seedFreq ^ sharpPower k m
  let ε : ℝ := min 1 (min δ a)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεδ : ε ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hεa : ε ≤ a := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, by unfold ε; positivity, ?_⟩
  intro X e hX hx he hs ho hm'
  have hg (x : R n) : Reg e x := Reg.of_global he
  have hX_mem (x : R n) (hxL : x ∈ L) : (x, jet k X x) ∈ P.carrier := by
    apply hP x hxL
    rw [dist_eq_norm_sub, ← jet_sub (hX x hxL).atPt (hY x hxL).atPt]
    exact (control_iff.mp ((hx x hxL).mono
      (by unfold sharpLoss sharpOrder; omega) hεδ)).trans (by linarith)
  have hi : CurvedInput W X (Curved.induced h X + e) := by
    refine ⟨fun x hz => hX x (hw hz),
      fun x hz => (reg_induced (S.metric_reg (S.val_in_target (P.inside (hX_mem x (hw hz)))))
        (hX x (hw hz))).add (hg x),
      ?_, fun x hz => by rw [Pi.add_apply, ho x hz, add_zero], ?_, ?_⟩
    · intro x hz
      have hcont : ContinuousAt (fun y => (y, jet k X y)) x :=
        continuousAt_id.prodMk (jet_smooth (hX x (hw hz)).atPt k).continuousAt
      filter_upwards [hcont (S.isOpen.mem_nhds (P.inside (hX_mem x (hw hz))))] with y hy
      intro i l
      simp only [Pi.add_apply, induced_symm (S.metricSymm _ (S.val_in_target hy)) i l, hs y i l]
    · intro x hz
      have hy := hw hz
      have hX_ctrl : Control (sharpLoss k m) X x (B + 1) := by
        have hadd := (hY_ctrl x hy).add ((hx x hy).mono le_rfl hε1)
          (hY x hy).atPt ((hX x hy).sub (hY x hy)).atPt
        simpa [add_sub_cancel] using hadd
      have hX_ord : Control (sharpOrder k m) X x b :=
        hX_ctrl.mono (Nat.le_succ _) (le_max_left _ _)
      have hX_tmem : X x ∈ P.targetSet := ⟨_, hX_mem x hy, by dsimp only; exact value_jet X x k⟩
      have hind_ctrl := control_induced (k := sharpOrder k m)
        (S.metric_reg (P.targetInside hX_tmem)) (hX x hy)
        (by linarith) ((hMh _ hX_tmem).mono (by omega) le_rfl) hX_ctrl
      have hg_ctrl : Control (sharpOrder k m) (Curved.induced h X + e) x b :=
        (hind_ctrl.add ((hm' x).mono (Nat.le_succ _) hε1)
          (reg_induced (S.metric_reg (P.targetInside hX_tmem)) (hX x hy)).atPt (hg x).atPt).mono
          le_rfl (le_max_right _ _)
      exact ⟨hX_ord, hg_ctrl⟩
    · intro x hz v hv hc
      have hy := hw hz
      apply hP x hy
      rw [dist_eq_norm_sub, jet_add (hX x hy).atPt hv, add_sub_right_comm,
        ← jet_sub (hX x hy).atPt (hY x hy).atPt]
      refine (norm_add_le _ _).trans ?_
      have a1 : ‖jet k (X - Y) x‖ ≤ δ :=
        control_iff.mp ((hx x hy).mono (l := k) (by unfold sharpLoss sharpOrder; omega) hεδ)
      have a2 : ‖jet k v x‖ ≤ δ :=
        control_iff.mp (hc.mono (l := k) (by omega) le_rfl)
      exact (add_le_add a1 a2).trans (by linarith [hδη])
  have he' : Small k (Curved.induced h X + e - Curved.induced h X) a := by
    rw [add_sub_cancel_left]
    exact hm'.mono (by unfold sharpLoss sharpOrder; omega) hεa
  obtain ⟨u, hu, ho', h₀, h₁⟩ := H hi he'
  exact ⟨u, hu, fun x hx => ho' x (fun ht => hx (hw ht)), h₀.mono le_rfl hδr, h₁⟩

/-! ### 6. Embedding Euclidean `Nash.Machine` into `CurvedMachine (euclMetric q)` -/

/-- Lift any flat Euclidean `Nash.Machine n q k` to a `CurvedMachine n (euclMetric q) k`. -/
def ofFlatMachine (S : Nash.Machine n q k) : CurvedMachine n (euclMetric q) k where
  target := Set.univ
  targetOpen := isOpen_univ
  metricSmooth := contDiffOn_const
  metricSymm := fun _ _ a b => by simp [euclMetric, eq_comm]
  domain := Set.univ ×ˢ S.domain
  isOpen := isOpen_univ.prod S.isOpen
  inTarget := fun _ _ => trivial
  coeff := fun z => S.coeff z.2
  regular := S.regular.comp contDiffOn_snd (fun _ hz => hz.2)
  solves := by
    intro X t x hX hd ht hs
    have hV : DifferentiableAt ℝ (fun y => S.coeff (jet k X y) (jet k t y)) x := by
      have hreg : Reg (fun y => S.coeff (jet k X y) (jet k t y)) x :=
        ((S.coeff_reg hd.2).comp (hX.jet_reg k)).bilin (ht.jet_reg k)
          (ContinuousLinearMap.id ℝ (Coef n q k))
      exact hreg.atPt.differentiableAt (by simp)
    have hch : Curved.change (euclMetric q) X (fun y => S.coeff (jet k X y) (jet k t y)) x =
        Targets.variation X (fun y => S.coeff (jet k X y) (jet k t y)) x := by
      funext i j
      have hd0 : fderiv ℝ (euclMetric q) (X x) (S.coeff (jet k X x) (jet k t x)) = 0 := by
        have hd : fderiv ℝ (euclMetric q) (X x) = 0 :=
          congrFun (fderiv_const (𝕜 := ℝ) (E := R q) (euclMetric q 0)) (X x)
        rw [hd]; rfl
      simp only [Curved.change, hd0, Pi.zero_apply, Targets.variation, Curved.contract,
        euclMetric, zero_mul, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Finset.sum_const_zero, zero_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [hch]
    exact S.solves hX hd.2 ht hs

/-- Sharpened Euclidean `Nash.localized` using `sharpLoss k m` (strictly smaller than
`Nash.loss m = 29 * m + 89` for all `k + 1 ≤ m`, with asymptotic slope `7/3`). -/
theorem flat_localized_sharp (S : Nash.Machine n q k) (hm : k + 1 ≤ m)
    {K L : Set (R n)} {Y : R n → R q}
    (hK : IsCompact K) (hL : IsCompact L) (hKL : K ⊆ interior L)
    (hY : ∀ x ∈ L, Reg Y x) (hf : ∀ x ∈ L, jet k Y x ∈ S.domain)
    {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {X : R n → R q} {e : R n → Mat n},
      (∀ x ∈ L, Reg X x) → (∀ x ∈ L, Control (sharpLoss k m) (X - Y) x ε) →
      ContDiff ℝ ∞ e → (∀ x i l, e x i l = e x l i) → Off K e →
      Small (sharpLoss k m) e ε →
      ∃ u : R n → R q, ContDiff ℝ ∞ u ∧ Off L u ∧ Small m u r ∧
        phi (X + u) = phi X + e := by
  obtain ⟨ε, hε, H⟩ := curved_localized (ofFlatMachine S) hm hK hL hKL hY
    (fun x hx => ⟨trivial, hf x hx⟩) hr
  refine ⟨ε, hε, fun {X e} hX hx he hs ho hm' => ?_⟩
  obtain ⟨u, hu, ho', hsmall, heq⟩ := H hX hx he hs ho hm'
  have hind_eq (Z : R n → R q) : Curved.induced (euclMetric q) Z = phi Z := by
    funext x i j
    simp [Curved.induced, Curved.contract, euclMetric, phi, pair, gram, gramLinear]
  rw [hind_eq, hind_eq] at heq
  exact ⟨u, hu, ho', hsmall, heq⟩

end Gromov.CurvedNonlinear
end
