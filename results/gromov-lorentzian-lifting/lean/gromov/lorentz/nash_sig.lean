module

public import gromov.lorentz.statement
public import gromov.localized
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

/-!
Signature-generic Nash-Moser iteration for constant diagonal indefinite metrics Φ_η.

Mirrors the local Nash-Moser core (`Gram`, `Machine`, `Stage`, `Advance`, `Rapid`, `Limit`,
`Exact`, `Localized`) from `de-leo-openness` with the Euclidean bilinear form `gram n q`
replaced by `gramSig η`, reusing all sign-independent analytic infrastructure (`Control`,
`Growth`, `Smoothing`, `OrbitBounds`, `Clock`, `History`, `Ksmooth`, `tower_finite`, `loss`).
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Gromov.Targets Gromov.Nash Filter Metric Set Topology

namespace Gromov.Lorentz

/-! ### 1. Indefinite Gram bilinear operator and one-step defect identity -/

section GramSig

variable {n q k j : ℕ} {η : Sig q} {X Y V : R n → R q} {h : R n → Mat n}
  {x : R n} {B C t : ℝ}

def gramLinearSig (n : ℕ) (η : Sig q) : Slope n q →ₗ[ℝ] Slope n q →ₗ[ℝ] Mat n := by
  refine LinearMap.mk₂ ℝ (fun d e i l => ∑ r, η r * d (basisVector i) r * e (basisVector l) r)
    ?_ ?_ ?_ ?_
  · intro d e h'
    ext i l
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    change η r * (d (basisVector i) r + e (basisVector i) r) * h' (basisVector l) r = _
    ring
  · intro c d h'
    ext i l
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    change η r * (c * d (basisVector i) r) * h' (basisVector l) r = _
    ring
  · intro d e h'
    ext i l
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    change η r * d (basisVector i) r * (e (basisVector l) r + h' (basisVector l) r) = _
    ring
  · intro c d h'
    ext i l
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    change η r * d (basisVector i) r * (c * h' (basisVector l) r) = _
    ring

def gramSig (n : ℕ) (η : Sig q) : Lin (Slope n q) (Lin (Slope n q) (Mat n)) :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (gramLinearSig n η))

def pairSig (η : Sig q) (X Y : R n → R q) (x : R n) : Mat n :=
  gramSig n η (fderiv ℝ X x) (fderiv ℝ Y x)

lemma pairSig_eq (η : Sig q) (X Y : R n → R q) (x : R n) (i l : Fin n) :
    pairSig η X Y x i l = ∑ r, η r * fderiv ℝ X x (basisVector i) r *
      fderiv ℝ Y x (basisVector l) r := rfl

lemma phiSig_eq_pairSig (η : Sig q) (X : R n → R q) : phiSig η X = pairSig η X X := rfl

lemma phiSig_symm (η : Sig q) (X : R n → R q) (x : R n) (i l : Fin n) :
    phiSig η X x i l = phiSig η X x l i := by
  simp only [phiSig]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma variationSig_eq (η : Sig q) (X V : R n → R q) :
    variationSig η X V = pairSig η X V + pairSig η V X := by
  funext x i l
  simp only [variationSig, Pi.add_apply, pairSig_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma reg_pairSig (hX : Reg X x) (hY : Reg Y x) : Reg (pairSig η X Y) x :=
  hX.deriv.bilin hY.deriv (gramSig n η)

lemma reg_phiSig (hX : Reg X x) : Reg (phiSig η X) x := reg_pairSig hX hX

lemma growth_pairSig (hX : Reg X x) (hY : Reg Y x)
    (hx : Growth (k+1) j X x B t) (hy : Growth (k+1) j Y x C t) (ht : 1 ≤ t) :
    Growth k j (pairSig η X Y) x (‖gramSig n η‖ * 2^(k+j) * B * C) t :=
  hx.deriv.bilin hy.deriv ht hX.deriv hY.deriv (gramSig n η)

lemma bound_pairSig (hX : Reg X x) (hY : Reg Y x)
    (hx : Control (k+1) X x B) (hy : Control (k+1) Y x C) :
    Control k (pairSig η X Y) x (‖gramSig n η‖ * 2^k * B * C) := by
  have h0 : Growth (k+1) 0 X x B 1 := hx.growth (j := 0) le_rfl
  exact (growth_pairSig hX hY h0 (hy.growth (j := 0) le_rfl) le_rfl).low

lemma stepSig_eq (hX : Reg X x) (hY : Reg Y x) (hV : Reg V x)
    (he : variationSig η X V =ᶠ[𝓝 x] h - phiSig η X) :
    h - phiSig η (X + Y) =ᶠ[𝓝 x] pairSig η X (V - Y) + pairSig η (V - Y) X - phiSig η Y := by
  rw [variationSig_eq] at he
  filter_upwards [hX, hY, hV, he] with y hx hy hv hxy
  change pairSig η X V y + pairSig η V X y = h y - pairSig η X X y at hxy
  have ha := hx.differentiableAt (by simp)
  have hb := hy.differentiableAt (by simp)
  have hc := hv.differentiableAt (by simp)
  have addA (a b : Lin (Slope n q) (Mat n)) (z : Slope n q) : (a + b) z = a z + b z := rfl
  have subA (a b : Lin (Slope n q) (Mat n)) (z : Slope n q) : (a - b) z = a z - b z := rfl
  simp only [Pi.sub_apply, Pi.add_apply, phiSig_eq_pairSig, pairSig, fderiv_add ha hb,
    fderiv_sub hc hb, map_add, map_sub, addA, subA] at hxy ⊢
  rw [← sub_add_cancel (h y) (gramSig n η (fderiv ℝ X y) (fderiv ℝ X y)), ← hxy]
  abel

lemma stepSig_bound {D : ℝ} (hX : Reg X x) (hY : Reg Y x) (hV : Reg V x)
    (he : variationSig η X V =ᶠ[𝓝 x] h - phiSig η X) (hx : Control (k+1) X x B)
    (hy : Control (k+1) Y x C) (hv : Control (k+1) (V - Y) x D) :
    Control k (h - phiSig η (X + Y)) x (‖gramSig n η‖ * 2^k * (2*B*D + C^2)) := by
  have hu := hV.sub hY
  have hr := (reg_pairSig (η := η) hX hu).add (reg_pairSig (η := η) hu hX)
  have hp := (bound_pairSig (η := η) hX hu hx hv).add (bound_pairSig (η := η) hu hX hv hx)
    (reg_pairSig (η := η) hX hu).atPt (reg_pairSig (η := η) hu hX).atPt
  exact ((hp.sub (bound_pairSig (η := η) hY hY hy hy) hr.atPt (reg_phiSig (η := η) hY).atPt).congr
    (stepSig_eq hX hY hV he).symm).mono le_rfl (le_of_eq (by ring))

end GramSig

/-! ### 2. MachineSig corrections and estimates -/

namespace MachineSig

variable {n q k j : ℕ} {η : Sig q} (S : MachineSig (n := n) η k)
  {X : R n → R q} {h : R n → Mat n} {x : R n} {B C : ℝ}

def correction (X : R n → R q) (h : R n → Mat n) (x : R n) : R q :=
  S.coeff (jet k X x) (jet k (h - phiSig η X) x)

lemma coeff_reg {z : Tower n k (R q)} (hz : z ∈ S.domain) : Reg S.coeff z := by
  filter_upwards [S.isOpen.eventually_mem hz] with y hy
  exact S.regular.contDiffAt (S.isOpen.mem_nhds hy)

lemma reg (hX : Reg X x) (hd : jet k X x ∈ S.domain) (hh : Reg h x) :
    Reg (S.correction X h) x :=
  ((S.coeff_reg hd).comp (hX.jet_reg k)).bilin ((hh.sub (reg_phiSig hX)).jet_reg k)
    (ContinuousLinearMap.id ℝ (Coef n q k))

lemma exact_step (hX : Reg X x) (hd : jet k X x ∈ S.domain) (hh : Reg h x)
    (hs : ∀ᶠ y in 𝓝 x, ∀ i l, h y i l = h y l i) :
    variationSig η X (S.correction X h) =ᶠ[𝓝 x] h - phiSig η X := by
  have hu := (jet_smooth hX.atPt k).continuousAt (S.isOpen.mem_nhds hd)
  filter_upwards [eventually_eventually_nhds.mpr hX, hu,
    eventually_eventually_nhds.mpr hh, eventually_eventually_nhds.mpr hs] with z hz ht hr he
  refine S.solves hz ht ((show Reg h z from hr).sub (reg_phiSig hz)) ?_
  filter_upwards [he] with y hy i l
  simp only [Pi.sub_apply, hy i l, phiSig_symm η X y i l]

lemma correction_zero (he : h =ᶠ[𝓝 x] phiSig η X) : S.correction X h x = 0 := by
  have hu : h - phiSig η X =ᶠ[𝓝 x] 0 := he.mono fun _ hy => sub_eq_zero.mpr hy
  rw [correction, jet_zero hu, map_zero]

lemma low (hC : ‖S.coeff (jet k X x)‖ ≤ C) (hB : Control k (h - phiSig η X) x B) :
    ‖S.correction X h x‖ ≤ C * B :=
  ((S.coeff _).le_opNorm _).trans (mul_le_mul hC (control_iff.mp hB)
    (norm_nonneg _) ((norm_nonneg _).trans hC))

structure Region where
  carrier : Set (Tower n k (R q))
  compact : IsCompact carrier
  inside : carrier ⊆ S.domain

theorem high (P : S.Region) (j : ℕ) (B : ℝ) (hb : 1 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X : R n → R q} {h : R n → Mat n} {x : R n} {t : ℝ},
      Reg X x → jet k X x ∈ P.carrier → Reg h x → 1 ≤ t →
      Growth (k+1) j X x B t → Growth k j h x B t →
      Growth 0 j (S.correction X h) x C t := by
  obtain ⟨C, hC, H⟩ := compact_control P.compact
    (fun z hz => (S.coeff_reg (P.inside hz)).atPt) j
  obtain ⟨D, hD, U⟩ := tower_estimate n (R q) k j
  obtain ⟨E, hE, W⟩ := tower_estimate n (Mat n) k j
  let L : Lin (Coef n q k) (Coef n q k) := ContinuousLinearMap.id ℝ _
  let M := B + ‖gramSig n η‖ * 2^(k+j) * B * B
  have hB := zero_le_one.trans hb
  have hC' := zero_le_one.trans hC
  have hD' := zero_le_one.trans hD
  have hE' := zero_le_one.trans hE
  refine ⟨‖L‖ * 2^(0+j) * (j.factorial * C * (D*B)^j) * (E*M),
    by unfold M; positivity, ?_⟩
  intro X h x t hX hp hh ht hx hr
  have ha := S.coeff_reg (P.inside hp)
  have hd := U hX ht (hx.mono ht (by omega) (by omega) le_rfl)
  have hf := hd.comp ht (one_le_mul_of_one_le_of_one_le hD hb) (hX.jet_reg k) ha (H _ hp)
  have hs := hr.sub (growth_pairSig (η := η) hX hX hx hx ht) hh.atPt (reg_phiSig (η := η) hX).atPt
  have hv := (hh.sub (reg_phiSig (η := η) hX)).jet_reg k
  exact hf.bilin (W (hh.sub (reg_phiSig (η := η) hX)) ht hs) ht (ha.comp (hX.jet_reg k)) hv L

end MachineSig

/-! ### 3. Setup, Stage, Iteration, Convergence, Exact Inversion, and Localized Openness -/

section NashIterSig

variable {n q k j m i d : ℕ} {η : Sig q} {S : MachineSig (n := n) η k} {c : Clock m}
  {X Y u : R n → R q} {g₀ : R n → Mat n} {x : R n} {B C t : ℝ}

structure SetupSig (S : MachineSig (n := n) η k) (m : ℕ) where
  hm : k + 1 ≤ m
  K : Set (R n)
  compact : IsCompact K
  δ : ℝ
  pos : 0 < δ
  P : S.Region
  D : ℝ
  nonneg : 0 ≤ D
  coeff : ∀ z ∈ P.carrier, ‖S.coeff z‖ ≤ D
  B : ℝ
  large : 1 ≤ B

variable {Z : SetupSig S m}

def SetupSig.outer (Z : SetupSig S m) := cthickening (Z.δ * 2) Z.K

lemma SetupSig.closed (Z : SetupSig S m) (i : ℕ) : IsClosed (zone Z.K Z.δ i) :=
  Z.compact.cthickening.isClosed

lemma SetupSig.sub (Z : SetupSig S m) (i : ℕ) : zone Z.K Z.δ i ⊆ Z.outer :=
  cthickening_mono (mul_le_mul_of_nonneg_left (elapsed_lt i).le Z.pos.le) _

structure InputSig (Z : SetupSig S m) (X : R n → R q) (g₀ : R n → Mat n) : Prop where
  map : ∀ x ∈ Z.outer, Reg X x
  target : ∀ x ∈ Z.outer, Reg g₀ x
  sym : ∀ x ∈ Z.outer, ∀ᶠ y in 𝓝 x, ∀ i l, g₀ y i l = g₀ y l i
  off : ∀ x ∉ Z.K, g₀ x = phiSig η X x
  bound : DataBound Z.outer X g₀ (order m) Z.B
  guard : ∀ x ∈ Z.outer, ∀ v : R n → R q, ContDiffAt ℝ ∞ v x → Control m v x Z.δ →
    jet k (X + v) x ∈ Z.P.carrier

structure StageSig (Z : SetupSig S m) (c : Clock m) (i : ℕ) (u : R n → R q) : Prop where
  smooth : ContDiff ℝ ∞ u
  off : Off (zone Z.K Z.δ i) u
  bounds : History c Z.D i u
  small : Small m u Z.δ

def ErrorSig (η : Sig q) (c : Clock m) (X : R n → R q) (g₀ : R n → Mat n)
    (u : R n → R q) (k i d : ℕ) :=
  Small k (g₀ - phiSig η (X + u)) (1 / c.t i ^ d)

lemma InputSig.unchanged (I : InputSig Z X g₀) (h : StageSig Z c i u) (hx : x ∉ zone Z.K Z.δ i) :
    g₀ =ᶠ[𝓝 x] phiSig η (X + u) := by
  filter_upwards [(Z.closed i).isOpen_compl.eventually_mem hx] with y hy
  have he : X + u =ᶠ[𝓝 y] X := by
    filter_upwards [h.off.near (Z.closed i) hy] with z hz
    simp [hz]
  rw [I.off y (fun h' => hy (self_subset_cthickening Z.K h'))]
  simp only [phiSig_eq_pairSig, pairSig, he.fderiv_eq]

lemma InputSig.vanish (I : InputSig Z X g₀) (h : StageSig Z c i u) :
    Off (zone Z.K Z.δ i) (S.correction (X + u) g₀) :=
  fun _ hx => S.correction_zero (I.unchanged h hx)

lemma InputSig.compact (I : InputSig Z X g₀) (h : StageSig Z c i u) :
    HasCompactSupport (S.correction (X + u) g₀) :=
  (I.vanish h).compact Z.compact.cthickening

lemma InputSig.smooth (I : InputSig Z X g₀) (h : StageSig Z c i u) :
    ContDiff ℝ ∞ (S.correction (X + u) g₀) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ zone Z.K Z.δ i
  · have hx' := Z.sub i hx
    exact (S.reg ((I.map x hx').add (Reg.of_global h.smooth))
      (Z.P.inside (I.guard x hx' u h.smooth.contDiffAt (h.small x))) (I.target x hx')).atPt
  · exact contDiffAt_const.congr_of_eventuallyEq ((I.vanish h).near (Z.closed i) hx)

lemma InputSig.low (I : InputSig Z X g₀) (h : StageSig Z c i u) (e : ErrorSig η c X g₀ u k i d) :
    Bound 0 (S.correction (X + u) g₀) (Z.D / c.t i ^ d) := by
  refine bound_zero.mpr fun x => ?_
  by_cases hx : x ∈ zone Z.K Z.δ i
  · have hC := Z.coeff _ (I.guard x (Z.sub i hx) u h.smooth.contDiffAt (h.small x))
    simpa only [← mul_div_assoc, mul_one] using S.low (X := X + u) hC (e x)
  · rw [I.vanish h x hx, norm_zero]
    exact div_nonneg Z.nonneg (pow_nonneg (c.pos _).le _)

lemma InputSig.all_orders (I : InputSig Z X g₀) (r : ℕ) :
    ∃ B, 1 ≤ B ∧ DataBound Z.outer X g₀ r B := by
  have hc : IsCompact Z.outer := Z.compact.cthickening
  obtain ⟨B, hB, H⟩ := compact_control hc (fun x hx => (I.map x hx).atPt) r
  obtain ⟨C, hC, J⟩ := compact_control hc (fun x hx => (I.target x hx).atPt) r
  exact ⟨max B C, hB.trans (le_max_left _ _), fun x hx =>
    ⟨(H x hx).mono le_rfl (le_max_left _ _), (J x hx).mono le_rfl (le_max_right _ _)⟩⟩

def stepSig (S : MachineSig (n := n) η k) (c : Clock m) (X : R n → R q) (g₀ : R n → Mat n)
    (i : ℕ) (u : R n → R q) := u + c.update i (S.correction (X + u) g₀)

lemma InputSig.next (I : InputSig Z X g₀) (h : StageSig Z c i u)
    (e : ErrorSig η c X g₀ u k i (power m))
    (ht : 2^start m / Z.δ ≤ c.t 0) (hl : ceiling n q m Z.D / Z.δ ≤ c.t 0) :
    StageSig Z c (i + 1) (stepSig S c X g₀ i u) := by
  have hv := I.smooth h
  have hb := h.bounds.next h.smooth hv (I.compact h) Z.nonneg (I.low h e)
  exact ⟨h.smooth.add (smooth_reg hv _ _), h.off.next (I.vanish h) Z.pos ht, hb,
    hb.low Z.nonneg Z.pos hl⟩

lemma SetupSig.high (Z : SetupSig S m) (j : ℕ) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X : R n → R q} {g₀ : R n → Mat n}
      {c : Clock m} {i : ℕ} {u : R n → R q},
      InputSig Z X g₀ → StageSig Z c i u → DataBound Z.outer X g₀ (m + 1 + j) B →
      Small j (S.correction (X + u) g₀) (C * c.prev i ^ j) := by
  have hp := ceiling_nn n q (k + 1 + j) Z.nonneg
  have ha := Z.hm
  obtain ⟨C, hC, H⟩ := S.high Z.P j (B + ceiling n q (k + 1 + j) Z.D)
    (hB.trans (le_add_of_nonneg_right hp))
  refine ⟨C, hC, ?_⟩
  intro X g₀ c i u I h hdata x
  have ht := c.prev_one i
  by_cases hx : x ∈ zone Z.K Z.δ i
  · have hs := Z.sub i hx
    obtain ⟨hx', hg'⟩ := hdata x hs
    have hu : Growth (k + 1) j X x B (c.prev i) := (hx'.mono (by omega) le_rfl).growth ht
    have hv := hu.add (h.bounds.high Z.nonneg ha x j) (I.map x hs).atPt h.smooth.contDiffAt
    have hg : Growth k j g₀ x (B + ceiling n q (k + 1 + j) Z.D) (c.prev i) :=
      (hg'.mono (by omega) (le_add_of_nonneg_right hp)).growth ht
    have he := H ((I.map x hs).add (Reg.of_global h.smooth))
      (I.guard x hs u h.smooth.contDiffAt (h.small x)) (I.target x hs) ht hv hg
    exact fun l hl => (he l (by omega)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht hl) hC)
  · rw [control_iff, jet_zero ((I.vanish h).near (Z.closed i) hx), norm_zero]
    exact mul_nonneg hC (pow_nonneg (zero_le_one.trans ht) _)

lemma InputSig.step_bound (I : InputSig Z X g₀) (h : StageSig Z c i u)
    (hn : StageSig Z c (i + 1) (stepSig S c X g₀ i u))
    (hy : Small m (c.update i (S.correction (X + u) g₀)) B)
    (hv : Small m (S.correction (X + u) g₀ - c.update i (S.correction (X + u) g₀)) C) :
    Small k (g₀ - phiSig η (X + stepSig S c X g₀ i u))
      (‖gramSig n η‖ * 2^k * (2 * (Z.B + Z.δ) * C + B^2)) := by
  intro x
  by_cases hx : x ∈ Z.outer
  · have hX := (I.map x hx).add (Reg.of_global h.smooth)
    have hV := I.smooth h
    have he := S.exact_step hX (Z.P.inside (I.guard x hx u h.smooth.contDiffAt (h.small x)))
      (I.target x hx) (I.sym x hx)
    have ha := ((I.bound x hx).1.mono (show k + 1 ≤ order m by
      have := Z.hm; unfold order; omega) le_rfl).add ((h.small x).mono Z.hm le_rfl)
      (I.map x hx).atPt h.smooth.contDiffAt
    rw [stepSig, ← add_assoc]
    exact stepSig_bound hX (Reg.of_global (smooth_reg hV _ _)) (Reg.of_global hV)
      he ha ((hy x).mono Z.hm le_rfl) ((hv x).mono Z.hm le_rfl)
  · have he := I.unchanged hn (fun hz => hx (Z.sub _ hz))
    have hz : g₀ - phiSig η (X + stepSig S c X g₀ i u) =ᶠ[𝓝 x] 0 :=
      he.mono fun _ hy' => sub_eq_zero.mpr hy'
    rw [control_iff, jet_zero hz, norm_zero]
    have hC := (hv x).nonneg
    have hB := zero_le_one.trans Z.large
    have hδ := Z.pos
    positivity

theorem SetupSig.improvement (Z : SetupSig S m) (hd : power m ≤ d) (hb : 1 ≤ B) :
    ∃ C : ℝ, ∀ {X : R n → R q} {g₀ : R n → Mat n}
      {c : Clock m} {i : ℕ} {u : R n → R q},
      InputSig Z X g₀ → DataBound Z.outer X g₀ (needed m d) B →
      StageSig Z c i u → StageSig Z c (i + 1) (stepSig S c X g₀ i u) →
      depth m d ≤ passes m i → ErrorSig η c X g₀ u k i d →
      Small k (g₀ - phiSig η (X + stepSig S c X g₀ i u)) (C / c.t (i + 1) ^ (d + 2)) := by
  obtain ⟨A, hA, H⟩ := Z.high (m + depth m d) hb
  let L := (Ksmooth n q m).cost * Z.D
  refine ⟨‖gramSig n η‖ * 2^k * (2 * (Z.B + Z.δ) * A + L^2), ?_⟩
  intro X g₀ c i u I Hdata h hn hp e
  have hs := I.smooth h
  have hc := I.compact h
  have hy := c.update_low hs hc Z.nonneg (I.low h e)
  have hv := c.update_error hs hc hA (H I h Hdata) hp
  refine (I.step_bound h hn hy hv).mono le_rfl ?_
  have hsq := c.squared hd i L
  conv_rhs => rw [mul_div_assoc, add_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hsq) (by positivity)

def pathSig (S : MachineSig (n := n) η k) (c : Clock m) (X : R n → R q) (g₀ : R n → Mat n) :
    ℕ → R n → R q := Nat.rec 0 (stepSig S c X g₀)

def incrementSig (S : MachineSig (n := n) η k) (c : Clock m) (X : R n → R q) (g₀ : R n → Mat n)
    (i : ℕ) := c.update i (S.correction (X + pathSig S c X g₀ i) g₀)

lemma pathSig_next (S : MachineSig (n := n) η k) (c : Clock m) (X : R n → R q) (g₀ : R n → Mat n)
    (i : ℕ) : pathSig S c X g₀ (i + 1) = pathSig S c X g₀ i + incrementSig S c X g₀ i := rfl

structure RunSig (Z : SetupSig S m) (c : Clock m) (X : R n → R q) (g₀ : R n → Mat n) : Prop
    extends InputSig Z X g₀ where
  valid : ∀ i, StageSig Z c i (pathSig S c X g₀ i)
  error : ∀ i, ErrorSig η c X g₀ (pathSig S c X g₀ i) k i (power m)

theorem SetupSig.run (Z : SetupSig S m) :
    ∃ c : Clock m, ∀ {X : R n → R q} {g₀ : R n → Mat n}, InputSig Z X g₀ →
      Small k (g₀ - phiSig η X) (1 / c.t 0 ^ power m) → RunSig Z c X g₀ := by
  obtain ⟨C, H⟩ := Z.improvement le_rfl Z.large
  obtain ⟨c, hc⟩ := Clock.exists_large m
    (max C (max (2^start m / Z.δ) (ceiling n q m Z.D / Z.δ)))
  obtain ⟨hC, hC'⟩ := max_le_iff.mp hc
  obtain ⟨ht, hl⟩ := max_le_iff.mp hC'
  refine ⟨c, ?_⟩
  intro X g₀ I h0
  have good (i : ℕ) : StageSig Z c i (pathSig S c X g₀ i) ∧
      ErrorSig η c X g₀ (pathSig S c X g₀ i) k i (power m) := by
    induction i with
    | zero =>
      have h := history_zero (n := n) (q := q) c Z.D
      change StageSig Z c 0 0 ∧ ErrorSig η c X g₀ 0 k 0 (power m)
      refine ⟨⟨contDiff_const, fun _ _ => rfl, h, h.low Z.nonneg Z.pos hl⟩, ?_⟩
      rwa [ErrorSig, add_zero]
    | succ i ih =>
      have hn := I.next ih.1 ih.2 ht hl
      have e := H I I.bound ih.1 hn (Nat.le_add_right _ _) ih.2
      exact ⟨hn, e.mono le_rfl (c.reset hC i _)⟩
  exact ⟨I, fun i => (good i).1, fun i => (good i).2⟩

def solutionSig (S : MachineSig (n := n) η k) (c : Clock m) (X : R n → R q) (g₀ : R n → Mat n)
    (x : R n) : R q := ∑' i, incrementSig S c X g₀ i x

namespace RunSig

theorem rapid (R₀ : RunSig Z c X g₀) (hd : power m ≤ d) :
    ∀ᶠ i in atTop, ErrorSig η c X g₀ (pathSig S c X g₀ i) k i d := by
  induction d, hd using Nat.le_induction with
  | base => exact Eventually.of_forall R₀.error
  | succ d hd ih =>
    obtain ⟨B, hB, h⟩ := R₀.toInputSig.all_orders (needed m d)
    obtain ⟨C, H⟩ := Z.improvement hd hB
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((ih.and (eventually_ge_atTop (depth m d))).and (c.improve C d))
    filter_upwards [eventually_ge_atTop (N + 1)] with i hi'
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    obtain ⟨⟨hi, hp⟩, hc⟩ := hN i (by omega)
    exact (H R₀.toInputSig h (R₀.valid i) (R₀.valid (i + 1))
      (hp.trans (Nat.le_add_left _ _)) hi).mono le_rfl hc

lemma smooth (R₀ : RunSig Z c X g₀) (i : ℕ) :
    ContDiff ℝ ∞ (incrementSig S c X g₀ i) :=
  smooth_reg (R₀.toInputSig.smooth (R₀.valid i)) _ _

lemma term (R₀ : RunSig Z c X g₀) (j : ℕ) (i : ℕ)
    (he : ErrorSig η c X g₀ (pathSig S c X g₀ i) k i d) :
    Bound j (incrementSig S c X g₀ i)
      ((Ksmooth n q j).cost * c.t i^j * 2^passes m i * (Z.D / c.t i^d)) :=
  (Ksmooth n q j).bound (R₀.toInputSig.smooth (R₀.valid i)) (R₀.toInputSig.compact (R₀.valid i))
    (R₀.toInputSig.low (R₀.valid i) he) (c.pos i) _ j le_rfl

theorem majorant (R₀ : RunSig Z c X g₀) (j : ℕ) :
    ∃ v : ℕ → ℝ, Summable v ∧ ∀ i, Bound j (incrementSig S c X g₀ i) (v i) := by
  let d := power m + (j + 2)
  let A := (Ksmooth n q j).cost
  let b := fun i => A * c.t i^j * 2^passes m i * (Z.D / c.t i^power m)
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
        _ ≤ A * c.t i^j * c.t i * Z.D * c.t i := by
          unfold A; gcongr; exact c.cost i
        _ = A * Z.D * 1 * c.t i^(j + 2) := by rw [pow_add]; ring
        _ ≤ _ := by
          have ht := c.one i
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by unfold d; omega))
            (by unfold A; positivity)
    · exact R₀.term j i (R₀.error i)

theorem limit_smooth (R₀ : RunSig Z c X g₀) :
    ContDiff ℝ ∞ (solutionSig S c X g₀) := by
  choose v hv h using R₀.majorant
  exact contDiff_tsum (N := ⊤) R₀.smooth (fun j _ => hv j) (fun j i x _ => h j i x)

lemma sums (R₀ : RunSig Z c X g₀) (x : R n) :
    Summable (fun i => incrementSig S c X g₀ i x) := by
  obtain ⟨v, hv, h⟩ := R₀.majorant 0
  exact hv.of_norm_bounded fun i => bound_zero.mp (h i) x

lemma limit_value (R₀ : RunSig Z c X g₀) (x : R n) :
    Tendsto (fun i => pathSig S c X g₀ i x) atTop (𝓝 (solutionSig S c X g₀ x)) := by
  have he (i : ℕ) : pathSig S c X g₀ i x = ∑ l ∈ Finset.range i, incrementSig S c X g₀ l x := by
    induction i with
    | zero => rw [Finset.sum_range_zero]; rfl
    | succ i ih => rw [pathSig_next, Pi.add_apply, ih, Finset.sum_range_succ]
  simp_rw [he]
  exact (R₀.sums x).hasSum.tendsto_sum_nat

lemma limit_order (R₀ : RunSig Z c X g₀) (x : R n) (j : ℕ) :
    Tendsto (fun i => iteratedFDeriv ℝ j (pathSig S c X g₀ i) x)
      atTop (𝓝 (iteratedFDeriv ℝ j (solutionSig S c X g₀) x)) := by
  choose v hv h using R₀.majorant
  have he (i : ℕ) : iteratedFDeriv ℝ j (pathSig S c X g₀ i) x =
      ∑ l ∈ Finset.range i, iteratedFDeriv ℝ j (incrementSig S c X g₀ l) x := by
    induction i with
    | zero =>
      change iteratedFDeriv ℝ j (0 : R n → R q) x = _
      simp
    | succ i ih =>
      rw [pathSig_next, iteratedFDeriv_add_apply ((R₀.valid i).smooth.contDiffAt.of_le (by simp))
        ((R₀.smooth i).contDiffAt.of_le (by simp)), ih, Finset.sum_range_succ]
  have hb : Summable (fun i => iteratedFDeriv ℝ j (incrementSig S c X g₀ i) x) :=
    (hv j).of_norm_bounded fun i => h j i x
  unfold solutionSig
  rw [iteratedFDeriv_tsum_apply (N := ⊤) R₀.smooth (fun a _ => hv a)
    (fun a i y _ => h a i y) (by simp)]
  simp_rw [he]
  exact hb.hasSum.tendsto_sum_nat

lemma limit_deriv (R₀ : RunSig Z c X g₀) (x : R n) :
    Tendsto (fun i => fderiv ℝ (pathSig S c X g₀ i) x)
      atTop (𝓝 (fderiv ℝ (solutionSig S c X g₀) x)) := by
  obtain ⟨v, hv, h⟩ := R₀.majorant 1
  have hd (i : ℕ) (x : R n) : ‖fderiv ℝ (incrementSig S c X g₀ i) x‖ ≤ v i := by
    rw [← norm_iteratedFDeriv_one]
    exact h i x
  have he (i : ℕ) : fderiv ℝ (pathSig S c X g₀ i) x =
      ∑ l ∈ Finset.range i, fderiv ℝ (incrementSig S c X g₀ l) x := by
    induction i with
    | zero =>
      change fderiv ℝ (0 : R n → R q) x = _
      simp
    | succ i ih =>
      rw [pathSig_next, fderiv_add ((R₀.valid i).smooth.differentiable (by simp) x)
        ((R₀.smooth i).differentiable (by simp) x), ih, Finset.sum_range_succ]
  have hb : Summable (fun i => fderiv ℝ (incrementSig S c X g₀ i) x) :=
    hv.of_norm_bounded fun i => hd i x
  unfold solutionSig
  rw [fderiv_tsum_apply hv (fun i => (R₀.smooth i).differentiable (by simp)) hd (R₀.sums x)]
  simp_rw [he]
  exact hb.hasSum.tendsto_sum_nat

lemma small (R₀ : RunSig Z c X g₀) : Small m (solutionSig S c X g₀) Z.δ :=
  fun x j hj => le_of_tendsto (R₀.limit_order x j).norm
    (Eventually.of_forall fun i => (R₀.valid i).small x j hj)

lemma off_outer (R₀ : RunSig Z c X g₀) : Off Z.outer (solutionSig S c X g₀) := by
  intro x hx
  refine tendsto_nhds_unique (R₀.limit_value x) (tendsto_const_nhds.congr' ?_)
  exact Eventually.of_forall fun i => ((R₀.valid i).off x (fun h => hx (Z.sub i h))).symm

lemma metric_limit (R₀ : RunSig Z c X g₀) (hx : x ∈ Z.outer) :
    Tendsto (fun i => phiSig η (X + pathSig S c X g₀ i) x) atTop
      (𝓝 (phiSig η (X + solutionSig S c X g₀) x)) := by
  have ha := (R₀.map x hx).atPt.differentiableAt (by simp)
  have he : Tendsto (fun i => fderiv ℝ (X + pathSig S c X g₀ i) x) atTop
      (𝓝 (fderiv ℝ (X + solutionSig S c X g₀) x)) := by
    rw [fderiv_add ha (R₀.limit_smooth.differentiable (by simp) x)]
    exact (tendsto_const_nhds.add (R₀.limit_deriv x)).congr'
      (Eventually.of_forall fun i =>
        (fderiv_add ha ((R₀.valid i).smooth.differentiable (by simp) x)).symm)
  have H : Continuous (fun z : Slope n q => gramSig n η z z) :=
    (gramSig n η).continuous.clm_apply continuous_id
  exact H.continuousAt.tendsto.comp he

theorem exact (R₀ : RunSig Z c X g₀) : phiSig η (X + solutionSig S c X g₀) = g₀ := by
  funext x
  by_cases hx : x ∈ Z.outer
  · have hh : Tendsto (fun i => g₀ x - phiSig η (X + pathSig S c X g₀ i) x) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_inv_atTop_zero.comp c.tends) (fun _ => norm_nonneg _) ?_
      intro i
      refine ((R₀.error i x).val).trans ?_
      rw [Function.comp_apply, ← one_div]
      exact one_div_le_one_div_of_le (c.pos _) (le_self_pow₀ (c.one _) (by unfold power; omega))
    exact (sub_eq_zero.mp (tendsto_nhds_unique
      (tendsto_const_nhds.sub (R₀.metric_limit hx)) hh)).symm
  · have hc : IsClosed Z.outer := Z.compact.cthickening.isClosed
    have he : X + solutionSig S c X g₀ =ᶠ[𝓝 x] X := by
      filter_upwards [R₀.off_outer.near hc hx] with y hy
      simp [hy]
    rw [R₀.toInputSig.off x (fun hh => hx (self_subset_cthickening Z.K hh))]
    simp only [phiSig_eq_pairSig, pairSig, he.fderiv_eq]

end RunSig

theorem compact_inversionSig (Z : SetupSig S m) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {X : R n → R q} {g₀ : R n → Mat n}, InputSig Z X g₀ →
    Small k (g₀ - phiSig η X) ε →
    ∃ u : R n → R q, ContDiff ℝ ∞ u ∧ Off Z.outer u ∧ Small m u Z.δ ∧
      phiSig η (X + u) = g₀ := by
  obtain ⟨c, H⟩ := Z.run
  refine ⟨1 / c.t 0 ^ power m, one_div_pos.mpr (pow_pos (c.pos _) _), ?_⟩
  intro X g₀ I h
  have R₀ := H I h
  exact ⟨solutionSig S c X g₀, R₀.limit_smooth, R₀.off_outer, R₀.small, R₀.exact⟩

lemma compact_regionSig {L : Set (R n)} (S : MachineSig (n := n) η k)
    (hL : IsCompact L) (hY : ∀ x ∈ L, Reg Y x)
    (hf : ∀ x ∈ L, jet k Y x ∈ S.domain) :
    ∃ (P : S.Region) (r : ℝ), 0 < r ∧ ∀ x ∈ L, ∀ z, dist z (jet k Y x) ≤ r → z ∈ P.carrier := by
  have : ProperSpace (Tower n k (R q)) := FiniteDimensional.proper ℝ _
  have hl := hL.image_of_continuousOn (f := jet k Y)
    (fun x hx => (jet_smooth (hY x hx).atPt k).continuousAt.continuousWithinAt)
  obtain ⟨r, hr, hh⟩ := hl.exists_cthickening_subset_open S.isOpen (image_subset_iff.mpr hf)
  exact ⟨⟨_, hl.cthickening, hh⟩, r, hr, fun x hx _ hz =>
    closedBall_subset_cthickening (mem_image_of_mem _ hx) r (mem_closedBall.mpr hz)⟩

lemma initial_boundSig (hY : Reg Y x) (hX : Reg X x) (he : Reg g₀ x)
    (hy : Control (j + 1) Y x B) (hx : Control (j + 1) (X - Y) x 1)
    (hg : Control j g₀ x 1) :
    Control j X x (B + 1) ∧ Control j (phiSig η X + g₀) x
      (‖gramSig n η‖ * 2^j * (B + 1) * (B + 1) + 1) := by
  have hh := hy.add hx hY.atPt (hX.sub hY).atPt
  rw [add_sub_cancel] at hh
  exact ⟨hh.mono (Nat.le_succ _) le_rfl, (bound_pairSig (η := η) hX hX hh hh).add hg
    (reg_phiSig (η := η) hX).atPt he.atPt⟩

theorem localizedSig {K L : Set (R n)} (S : MachineSig (n := n) η k) (hm : k + 1 ≤ m)
    (hK : IsCompact K) (hL : IsCompact L) (hKL : K ⊆ interior L)
    (hY : ∀ x ∈ L, Reg Y x) (hf : ∀ x ∈ L, jet k Y x ∈ S.domain)
    {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {X : R n → R q} {e : R n → Mat n},
      (∀ x ∈ L, Reg X x) → (∀ x ∈ L, Control (loss m) (X - Y) x ε) →
      ContDiff ℝ ∞ e → (∀ x i l, e x i l = e x l i) → Off K e → Small (loss m) e ε →
      ∃ u : R n → R q, ContDiff ℝ ∞ u ∧ Off L u ∧ Small m u r ∧
        phiSig η (X + u) = phiSig η X + e := by
  obtain ⟨P, rP, hrP, hP⟩ := compact_regionSig S hL hY hf
  obtain ⟨d, hd, hL'⟩ := hK.exists_cthickening_subset_open isOpen_interior hKL
  obtain ⟨D, hD⟩ := P.compact.exists_bound_of_continuousOn
    (S.regular.continuousOn.mono P.inside)
  obtain ⟨B, hB, h⟩ := compact_control hL (fun x hx => (hY x hx).atPt) (loss m)
  let δ := min r (min (d / 2) (rP / 2))
  have hp : 0 < δ := by unfold δ; positivity
  have hδr : δ ≤ r := min_le_left _ _
  have hδd : δ ≤ d / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδP : δ ≤ rP / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let b := max (B + 1) (‖gramSig n η‖ * 2^order m * (B + 1) * (B + 1) + 1)
  have hb : 1 ≤ b := (show 1 ≤ B + 1 by linarith).trans (le_max_left _ _)
  let W : SetupSig S m := ⟨hm, K, hK, δ, hp, P, max 0 D, le_max_left _ _,
    fun z hz => (hD z hz).trans (le_max_right _ _), b, hb⟩
  have hw : W.outer ⊆ L := (cthickening_mono (show δ * 2 ≤ d by linarith) K).trans
    (hL'.trans interior_subset)
  obtain ⟨a, ha, H⟩ := compact_inversionSig W
  let ε := min 1 (min δ a)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεδ : ε ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hεa : ε ≤ a := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, by unfold ε; positivity, ?_⟩
  intro X e hX hx he hs ho hm'
  have hg (x : R n) : Reg e x := Reg.of_global he
  have hi : InputSig W X (phiSig η X + e) := by
    refine ⟨fun x hz => hX x (hw hz), fun x hz => (reg_phiSig (hX x (hw hz))).add (hg x),
      ?_, fun x hz => by rw [Pi.add_apply, ho x hz, add_zero], ?_, ?_⟩
    · intro x _
      exact Eventually.of_forall fun y i l => by
        simp only [Pi.add_apply, phiSig_symm η X y i l, hs y i l]
    · intro x hz
      have hy := hw hz
      obtain ⟨h1, h2⟩ := initial_boundSig (η := η) (j := order m) (hY x hy) (hX x hy) (hg x)
        (h x hy) ((hx x hy).mono le_rfl hε1) ((hm' x).mono (Nat.le_succ _) hε1)
      exact ⟨h1.mono le_rfl (le_max_left _ _), h2.mono le_rfl (le_max_right _ _)⟩
    · intro x hz v hv hc
      have hy := hw hz
      apply hP x hy
      rw [dist_eq_norm_sub, jet_add (hX x hy).atPt hv, add_sub_right_comm,
        ← jet_sub (hX x hy).atPt (hY x hy).atPt]
      refine (norm_add_le _ _).trans ?_
      have a1 := control_iff.mp ((hx x hy).mono
        (show k ≤ loss m by have := after_loss m; omega) hεδ)
      have a2 := control_iff.mp (hc.mono (show k ≤ m by omega) (le_refl δ))
      exact (add_le_add a1 a2).trans (by linarith)
  have he' : Small k (phiSig η X + e - phiSig η X) a := by
    rw [add_sub_cancel_left]
    exact hm'.mono (by have := after_loss m; omega) hεa
  obtain ⟨u, hu, ho', h₀, h₁⟩ := H hi he'
  exact ⟨u, hu, fun x hx => ho' x (fun ht => hx (hw ht)), h₀.mono le_rfl hδr, h₁⟩

end NashIterSig

end Gromov.Lorentz
end
