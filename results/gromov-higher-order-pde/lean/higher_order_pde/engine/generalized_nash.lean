module

public import gromov.localized
public import higher_order_pde.defs.common

@[expose] public section

/-!
Generalized compactly supported Nash–Moser engine for arbitrary smooth nonlinear
differential operators of order r₀ ≥ 0 with finite-dimensional target W and
quadratic Taylor remainder (for small increments ‖Y‖_{k+r₀} ≤ 1).

Serves simultaneously:
- Monge–Ampère / Von Kármán (r₀ = 1, quadratic)
- Differential Waring Φ_p, p ≥ 3 (r₀ = 1, degree-p polynomial)
- Gromov 73–74 higher isometric immersions l = 2 (r₀ = 2, quadratic)
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Gromov.Targets Gromov.Nash Filter Metric Set Topology

namespace HigherOrderPDE.Engine

variable {n q r₀ k j m i d : ℕ}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Abstract specification of a smooth nonlinear differential operator of order `r₀`
with quadratic remainder on bounded increments. -/
structure NonlinearOp (n q r₀ : ℕ) (W : Type)
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] where
  phi : (R n → R q) → (R n → W)
  variation : (R n → R q) → (R n → R q) → (R n → W)
  Valid : W → Prop
  valid_sub : ∀ {a b}, Valid a → Valid b → Valid (a - b)
  valid_add : ∀ {a b}, Valid a → Valid b → Valid (a + b)
  valid_phi : ∀ {X x}, Reg X x → Valid (phi X x)
  reg_phi : ∀ {X x}, Reg X x → Reg (phi X) x
  local_phi : ∀ {X Y x}, X =ᶠ[𝓝 x] Y → phi X x = phi Y x
  growth_phi : ∀ (k j : ℕ) (B : ℝ), 1 ≤ B →
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {X x t}, Reg X x → 1 ≤ t →
      Growth (k + r₀) j X x B t → Growth k j (phi X) x M t
  step_bound : ∀ (k : ℕ) (B : ℝ), 0 ≤ B →
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {X Y V : R n → R q} {h : R n → W} {x : R n} {C D : ℝ},
      Reg X x → Reg Y x → Reg V x →
      variation X V =ᶠ[𝓝 x] h - phi X →
      Control (k + r₀) X x B →
      Control (k + r₀) Y x C → C ≤ 1 →
      Control (k + r₀) (V - Y) x D →
      Control k (h - phi (X + Y)) x (M * (D + C ^ 2))
  limit_phi : ∀ {X : R n → R q} {u : ℕ → R n → R q} {u_lim : R n → R q} {x : R n},
    Reg X x → (∀ i, ContDiff ℝ ∞ (u i)) → ContDiff ℝ ∞ u_lim →
    (∀ j ≤ r₀, Tendsto (fun i => iteratedFDeriv ℝ j (u i) x) atTop (𝓝 (iteratedFDeriv ℝ j u_lim x))) →
    Tendsto (fun i => phi (X + u i) x) atTop (𝓝 (phi (X + u_lim) x))

/-- A translation-invariant linear differential right inverse of order `k` for `Op.variation`. -/
structure GenMachine (Op : NonlinearOp n q r₀ W) (k : ℕ) where
  domain : Set (Tower n k (R q))
  coeff : Tower n k (R q) → Lin (Tower n k W) (R q)
  isOpen : IsOpen domain
  regular : ContDiffOn ℝ ∞ coeff domain
  solves : ∀ {X : R n → R q} {h : R n → W} {x : R n},
    Reg X x → jet k X x ∈ domain → Reg h x → (∀ᶠ y in 𝓝 x, Op.Valid (h y)) →
    Op.variation X (fun y => coeff (jet k X y) (jet k h y)) x = h x

namespace GenMachine

variable {Op : NonlinearOp n q r₀ W} (S : GenMachine Op k)
  {X : R n → R q} {h : R n → W} {x : R n} {B C : ℝ}

def correction (X : R n → R q) (h : R n → W) (x : R n) : R q :=
  S.coeff (jet k X x) (jet k (h - Op.phi X) x)

lemma coeff_reg {z : Tower n k (R q)} (hz : z ∈ S.domain) : Reg S.coeff z := by
  filter_upwards [S.isOpen.eventually_mem hz] with y hy
  exact S.regular.contDiffAt (S.isOpen.mem_nhds hy)

lemma reg (hX : Reg X x) (hd : jet k X x ∈ S.domain) (hh : Reg h x) :
    Reg (S.correction X h) x :=
  ((S.coeff_reg hd).comp (hX.jet_reg k)).bilin ((hh.sub (Op.reg_phi hX)).jet_reg k)
    (ContinuousLinearMap.id ℝ (Lin (Tower n k W) (R q)))

lemma exact_step (hX : Reg X x) (hd : jet k X x ∈ S.domain) (hh : Reg h x)
    (hv : ∀ᶠ y in 𝓝 x, Op.Valid (h y)) :
    Op.variation X (S.correction X h) =ᶠ[𝓝 x] h - Op.phi X := by
  have hu := (jet_smooth hX.atPt k).continuousAt (S.isOpen.mem_nhds hd)
  filter_upwards [eventually_eventually_nhds.mpr hX, hu,
    eventually_eventually_nhds.mpr hh, eventually_eventually_nhds.mpr hv] with z hz ht hr he
  refine S.solves hz ht ((show Reg h z from hr).sub (Op.reg_phi hz)) ?_
  filter_upwards [he, eventually_eventually_nhds.mpr hz] with y hy hyz
  exact Op.valid_sub hy (Op.valid_phi hyz)

lemma correction_zero (he : h =ᶠ[𝓝 x] Op.phi X) : S.correction X h x = 0 := by
  have hu : h - Op.phi X =ᶠ[𝓝 x] 0 := he.mono fun _ hy => sub_eq_zero.mpr hy
  rw [correction, jet_zero hu, map_zero]

lemma low (hC : ‖S.coeff (jet k X x)‖ ≤ C) (hB : Control k (h - Op.phi X) x B) :
    ‖S.correction X h x‖ ≤ C * B :=
  ((S.coeff _).le_opNorm _).trans (mul_le_mul hC (control_iff.mp hB)
    (norm_nonneg _) ((norm_nonneg _).trans hC))

structure Region where
  carrier : Set (Tower n k (R q))
  compact : IsCompact carrier
  inside : carrier ⊆ S.domain

theorem high (P : S.Region) (j : ℕ) (B : ℝ) (hb : 1 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X : R n → R q} {h : R n → W} {x : R n} {t : ℝ},
      Reg X x → jet k X x ∈ P.carrier → Reg h x → 1 ≤ t →
      Growth (k + r₀) j X x B t → Growth k j h x B t →
      Growth 0 j (S.correction X h) x C t := by
  obtain ⟨C, hC, H⟩ := compact_control P.compact
    (fun z hz => (S.coeff_reg (P.inside hz)).atPt) j
  obtain ⟨D, hD, U⟩ := tower_estimate n (R q) k j
  obtain ⟨E, hE, V⟩ := tower_estimate n W k j
  obtain ⟨Mφ, hMφ, Hφ⟩ := Op.growth_phi k j B hb
  let L : Lin (Lin (Tower n k W) (R q)) (Lin (Tower n k W) (R q)) := ContinuousLinearMap.id ℝ _
  let M := B + Mφ
  have hB := zero_le_one.trans hb
  have hC' := zero_le_one.trans hC
  have hD' := zero_le_one.trans hD
  have hE' := zero_le_one.trans hE
  refine ⟨‖L‖ * 2 ^ (0 + j) * (j.factorial * C * (D * B) ^ j) * (E * M),
    by unfold M; positivity, ?_⟩
  intro X h x t hX hp hh ht hx hr
  have ha := S.coeff_reg (P.inside hp)
  have hd := U hX ht (hx.mono ht (by omega) (by omega) le_rfl)
  have hf := hd.comp ht (one_le_mul_of_one_le_of_one_le hD hb) (hX.jet_reg k) ha (H _ hp)
  have hs := hr.sub (Hφ hX ht hx) hh.atPt (Op.reg_phi hX).atPt
  have hv := (hh.sub (Op.reg_phi hX)).jet_reg k
  exact hf.bilin (V (hh.sub (Op.reg_phi hX)) ht hs) ht (ha.comp (hX.jet_reg k)) hv L

end GenMachine

/-- Generalized `History.high` valid for any order `r ≤ m`. -/
lemma history_high_gen {c : Clock m} {D : ℝ} {i : ℕ} {u : R n → R q}
    (hu : History c D i u) (hD : 0 ≤ D) {r : ℕ} (hr : r ≤ m) (x : R n) (j : ℕ) :
    Growth r j u x (ceiling n q (r + j) D) (c.prev i) := by
  intro l hl
  have hp := elapsed_nonneg i
  have hC := zero_le_one.trans (Ksmooth n q (r + j)).pos
  have hD' := c.pos 0
  have ht := c.prev_one i
  refine (hu _ l hl x).trans ?_
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left ((div_le_self hp (c.one 0)).trans (elapsed_lt i).le)
      (mul_nonneg hC hD))
    (pow_le_pow_right₀ ht (by omega)) (pow_nonneg (zero_le_one.trans ht) _)
    (ceiling_nn n q _ hD)

lemma clock_t_ge_zero {c : Clock m} (i : ℕ) : c.t 0 ≤ c.t i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    have h := (c.grow i).2
    have hp := (c.pos i).le
    linarith

lemma clock_step_le_one {c : Clock m} {L : ℝ} (_hL0 : 0 ≤ L) (hL : L ≤ c.t 0)
    (hd : power m ≤ d) (i : ℕ) :
    L * c.t i ^ (m + 1) / c.t i ^ d ≤ 1 := by
  have hp := c.pos i
  have h1 := c.one i
  rw [div_le_one (pow_pos hp d)]
  calc
    L * c.t i ^ (m + 1) ≤ c.t i * c.t i ^ (m + 1) :=
      mul_le_mul_of_nonneg_right (hL.trans (clock_t_ge_zero i)) (pow_nonneg hp.le _)
    _ = c.t i ^ (m + 2) := by rw [pow_add, pow_add]; ring
    _ ≤ c.t i ^ d := pow_le_pow_right₀ h1 (by unfold power at hd; omega)

structure GenSetup {Op : NonlinearOp n q r₀ W} (S : GenMachine Op k) (m : ℕ) where
  hm : k + r₀ ≤ m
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

variable {Op : NonlinearOp n q r₀ W} {S : GenMachine Op k} {c : Clock m}
  {X u : R n → R q} {g₀ : R n → W} {Z : GenSetup S m}

def GenSetup.outer (Z : GenSetup S m) := cthickening (Z.δ * 2) Z.K

lemma GenSetup.closed (Z : GenSetup S m) (i : ℕ) : IsClosed (zone Z.K Z.δ i) :=
  Z.compact.cthickening.isClosed

lemma GenSetup.sub (Z : GenSetup S m) (i : ℕ) : zone Z.K Z.δ i ⊆ Z.outer :=
  cthickening_mono (mul_le_mul_of_nonneg_left (elapsed_lt i).le Z.pos.le) _

def GenDataBound (O : Set (R n)) (X : R n → R q) (g₀ : R n → W) (r : ℕ) (B : ℝ) :=
  ∀ x ∈ O, Control r X x B ∧ Control r g₀ x B

structure GenInput (Z : GenSetup S m) (X : R n → R q) (g₀ : R n → W) : Prop where
  map : ∀ x ∈ Z.outer, Reg X x
  target : ∀ x ∈ Z.outer, Reg g₀ x
  valid : ∀ x ∈ Z.outer, ∀ᶠ y in 𝓝 x, Op.Valid (g₀ y)
  off : ∀ x ∉ Z.K, g₀ x = Op.phi X x
  bound : GenDataBound Z.outer X g₀ (order m) Z.B
  guard : ∀ x ∈ Z.outer, ∀ v : R n → R q, ContDiffAt ℝ ∞ v x → Control m v x Z.δ →
    jet k (X + v) x ∈ Z.P.carrier

structure GenStage (Z : GenSetup S m) (c : Clock m) (i : ℕ) (u : R n → R q) : Prop where
  smooth : ContDiff ℝ ∞ u
  off : Off (zone Z.K Z.δ i) u
  bounds : History c Z.D i u
  small : Gromov.Nash.Small m u Z.δ

def GenError (Op : NonlinearOp n q r₀ W) (c : Clock m) (X : R n → R q) (g₀ : R n → W)
    (u : R n → R q) (k i d : ℕ) :=
  Gromov.Nash.Small k (g₀ - Op.phi (X + u)) (1 / c.t i ^ d)

def genStep (S : GenMachine Op k) (c : Clock m) (X : R n → R q) (g₀ : R n → W)
    (i : ℕ) (u : R n → R q) :=
  u + c.update i (S.correction (X + u) g₀)

lemma GenInput.unchanged (I : GenInput Z X g₀) (h : GenStage Z c i u)
    {x : R n} (hx : x ∉ zone Z.K Z.δ i) :
    g₀ =ᶠ[𝓝 x] Op.phi (X + u) := by
  filter_upwards [(Z.closed i).isOpen_compl.eventually_mem hx] with y hy
  have he : X + u =ᶠ[𝓝 y] X := by
    filter_upwards [h.off.near (Z.closed i) hy] with z hz
    simp [hz]
  rw [I.off y (fun hh => hy (self_subset_cthickening Z.K hh))]
  exact (Op.local_phi he).symm

lemma GenInput.vanish (I : GenInput Z X g₀) (h : GenStage Z c i u) :
    Off (zone Z.K Z.δ i) (S.correction (X + u) g₀) :=
  fun _ hx => S.correction_zero (I.unchanged h hx)

lemma GenInput.compact (I : GenInput Z X g₀) (h : GenStage Z c i u) :
    HasCompactSupport (S.correction (X + u) g₀) :=
  (I.vanish h).compact Z.compact.cthickening

lemma GenInput.smooth (I : GenInput Z X g₀) (h : GenStage Z c i u) :
    ContDiff ℝ ∞ (S.correction (X + u) g₀) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ zone Z.K Z.δ i
  · have hx' := Z.sub i hx
    exact (S.reg ((I.map x hx').add (Reg.of_global h.smooth))
      (Z.P.inside (I.guard x hx' u h.smooth.contDiffAt (h.small x))) (I.target x hx')).atPt
  · exact contDiffAt_const.congr_of_eventuallyEq ((I.vanish h).near (Z.closed i) hx)

lemma GenInput.low (I : GenInput Z X g₀) (h : GenStage Z c i u)
    (e : GenError Op c X g₀ u k i d) :
    Bound 0 (S.correction (X + u) g₀) (Z.D / c.t i ^ d) := by
  refine bound_zero.mpr fun x => ?_
  by_cases hx : x ∈ zone Z.K Z.δ i
  · have hC := Z.coeff _ (I.guard x (Z.sub i hx) u h.smooth.contDiffAt (h.small x))
    simpa only [← mul_div_assoc, mul_one] using S.low (X := X + u) hC (e x)
  · rw [I.vanish h x hx, norm_zero]
    exact div_nonneg Z.nonneg (pow_nonneg (c.pos _).le _)

lemma GenInput.all_orders (I : GenInput Z X g₀) (r : ℕ) :
    ∃ B, 1 ≤ B ∧ GenDataBound Z.outer X g₀ r B := by
  have hc : IsCompact Z.outer := Z.compact.cthickening
  obtain ⟨B, hB, H⟩ := compact_control hc (fun x hx => (I.map x hx).atPt) r
  obtain ⟨C, hC, J⟩ := compact_control hc (fun x hx => (I.target x hx).atPt) r
  exact ⟨max B C, hB.trans (le_max_left _ _), fun x hx =>
    ⟨(H x hx).mono le_rfl (le_max_left _ _), (J x hx).mono le_rfl (le_max_right _ _)⟩⟩

lemma GenInput.next (I : GenInput Z X g₀) (h : GenStage Z c i u)
    (e : GenError Op c X g₀ u k i (power m))
    (ht : 2 ^ start m / Z.δ ≤ c.t 0) (hl : ceiling n q m Z.D / Z.δ ≤ c.t 0) :
    GenStage Z c (i + 1) (genStep S c X g₀ i u) := by
  have hv := I.smooth h
  have hb := h.bounds.next h.smooth hv (I.compact h) Z.nonneg (I.low h e)
  exact ⟨h.smooth.add (smooth_reg hv _ _), h.off.next (I.vanish h) Z.pos ht, hb,
    hb.low Z.nonneg Z.pos hl⟩

lemma GenSetup.high (Z : GenSetup S m) (j : ℕ) {B : ℝ} (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X : R n → R q} {g₀ : R n → W}
      {c : Clock m} {i : ℕ} {u : R n → R q},
      GenInput Z X g₀ → GenStage Z c i u → GenDataBound Z.outer X g₀ (m + 1 + j) B →
      Gromov.Nash.Small j (S.correction (X + u) g₀) (C * c.prev i ^ j) := by
  have hp := ceiling_nn n q (k + r₀ + j) Z.nonneg
  have ha := Z.hm
  obtain ⟨C, hC, H⟩ := S.high Z.P j (B + ceiling n q (k + r₀ + j) Z.D)
    (hB.trans (le_add_of_nonneg_right hp))
  refine ⟨C, hC, ?_⟩
  intro X g₀ c i u I h hdata x
  have ht := c.prev_one i
  by_cases hx : x ∈ zone Z.K Z.δ i
  · have hs := Z.sub i hx
    obtain ⟨hx', hg'⟩ := hdata x hs
    have hu : Growth (k + r₀) j X x B (c.prev i) := (hx'.mono (by omega) le_rfl).growth ht
    have hv := hu.add (history_high_gen h.bounds Z.nonneg ha x j) (I.map x hs).atPt h.smooth.contDiffAt
    have hg : Growth k j g₀ x (B + ceiling n q (k + r₀ + j) Z.D) (c.prev i) :=
      (hg'.mono (by omega) (le_add_of_nonneg_right hp)).growth ht
    have he := H ((I.map x hs).add (Reg.of_global h.smooth))
      (I.guard x hs u h.smooth.contDiffAt (h.small x)) (I.target x hs) ht hv hg
    exact fun l hl => (he l (by omega)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht hl) hC)
  · rw [control_iff, jet_zero ((I.vanish h).near (Z.closed i) hx), norm_zero]
    exact mul_nonneg hC (pow_nonneg (zero_le_one.trans ht) _)

theorem GenSetup.improvement (Z : GenSetup S m) (hd : power m ≤ d) {B : ℝ} (hb : 1 ≤ B) :
    ∃ C : ℝ, ∀ {X : R n → R q} {g₀ : R n → W}
      {c : Clock m} {i : ℕ} {u : R n → R q},
      (Ksmooth n q m).cost * Z.D ≤ c.t 0 →
      GenInput Z X g₀ → GenDataBound Z.outer X g₀ (needed m d) B →
      GenStage Z c i u → GenStage Z c (i + 1) (genStep S c X g₀ i u) →
      depth m d ≤ passes m i → GenError Op c X g₀ u k i d →
      Gromov.Nash.Small k (g₀ - Op.phi (X + genStep S c X g₀ i u)) (C / c.t (i + 1) ^ (d + 2)) := by
  obtain ⟨A, hA, H⟩ := Z.high (m + depth m d) hb
  have hBδ : 0 ≤ Z.B + Z.δ := add_nonneg (zero_le_one.trans Z.large) Z.pos.le
  obtain ⟨M, hM, hstep⟩ := Op.step_bound k (Z.B + Z.δ) hBδ
  let L := (Ksmooth n q m).cost * Z.D
  have hL0 : 0 ≤ L := mul_nonneg (zero_le_one.trans (Ksmooth n q m).pos) Z.nonneg
  refine ⟨M * (A + L ^ 2), ?_⟩
  intro X g₀ c i u hL I Hdata h hn hp e x
  have hs := I.smooth h
  have hc := I.compact h
  have hy := c.update_low hs hc Z.nonneg (I.low h e)
  have hv := c.update_error hs hc hA (H I h Hdata) hp
  by_cases hx : x ∈ Z.outer
  · have hX := (I.map x hx).add (Reg.of_global h.smooth)
    have he := S.exact_step hX (Z.P.inside (I.guard x hx u h.smooth.contDiffAt (h.small x)))
      (I.target x hx) (I.valid x hx)
    have ha := ((I.bound x hx).1.mono (show k + r₀ ≤ order m by
      have := Z.hm; unfold order; omega) le_rfl).add
      ((h.small x).mono Z.hm le_rfl) (I.map x hx).atPt h.smooth.contDiffAt
    have hC1 : L * c.t i ^ (m + 1) / c.t i ^ d ≤ 1 := clock_step_le_one hL0 hL hd i
    rw [genStep, ← add_assoc]
    have hbd := hstep hX (Reg.of_global (smooth_reg hs _ _)) (Reg.of_global hs)
      he ha ((hy x).mono Z.hm le_rfl) hC1 ((hv x).mono Z.hm le_rfl)
    refine hbd.mono le_rfl ?_
    have hsq := c.squared hd i L
    conv_rhs => rw [mul_div_assoc, add_div]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hsq) hM
  · have he := I.unchanged hn (fun hz => hx (Z.sub _ hz))
    have hz : g₀ - Op.phi (X + genStep S c X g₀ i u) =ᶠ[𝓝 x] 0 :=
      he.mono fun _ hy => sub_eq_zero.mpr hy
    rw [control_iff, jet_zero hz, norm_zero]
    have ht := c.pos (i + 1)
    positivity

def genPath (S : GenMachine Op k) (c : Clock m) (X : R n → R q) (g₀ : R n → W) :
    ℕ → R n → R q := Nat.rec 0 (genStep S c X g₀)

def genIncrement (S : GenMachine Op k) (c : Clock m) (X : R n → R q) (g₀ : R n → W)
    (i : ℕ) := c.update i (S.correction (X + genPath S c X g₀ i) g₀)

lemma genPath_next (S : GenMachine Op k) (c : Clock m) (X : R n → R q) (g₀ : R n → W)
    (i : ℕ) : genPath S c X g₀ (i + 1) = genPath S c X g₀ i + genIncrement S c X g₀ i := rfl

structure GenRun (Z : GenSetup S m) (c : Clock m) (X : R n → R q) (g₀ : R n → W) :
    Prop extends GenInput Z X g₀ where
  large_clock : (Ksmooth n q m).cost * Z.D ≤ c.t 0
  valid_stage : ∀ i, GenStage Z c i (genPath S c X g₀ i)
  error : ∀ i, GenError Op c X g₀ (genPath S c X g₀ i) k i (power m)

theorem GenSetup.run (Z : GenSetup S m) :
    ∃ c : Clock m, ∀ {X : R n → R q} {g₀ : R n → W}, GenInput Z X g₀ →
      Gromov.Nash.Small k (g₀ - Op.phi X) (1 / c.t 0 ^ power m) → GenRun Z c X g₀ := by
  obtain ⟨C, H⟩ := Z.improvement le_rfl Z.large
  let L := (Ksmooth n q m).cost * Z.D
  obtain ⟨c, hc⟩ := Clock.exists_large m
    (max (max C L) (max (2 ^ start m / Z.δ) (ceiling n q m Z.D / Z.δ)))
  obtain ⟨hCL, hC'⟩ := max_le_iff.mp hc
  obtain ⟨hC, hL⟩ := max_le_iff.mp hCL
  obtain ⟨ht, hl⟩ := max_le_iff.mp hC'
  refine ⟨c, ?_⟩
  intro X g₀ I h0
  have good (i : ℕ) : GenStage Z c i (genPath S c X g₀ i) ∧
      GenError Op c X g₀ (genPath S c X g₀ i) k i (power m) := by
    induction i with
    | zero =>
      have h := history_zero (n := n) (q := q) c Z.D
      change GenStage Z c 0 0 ∧ GenError Op c X g₀ 0 k 0 (power m)
      refine ⟨⟨contDiff_const, fun _ _ => rfl, h, h.low Z.nonneg Z.pos hl⟩, ?_⟩
      rwa [GenError, add_zero]
    | succ i ih =>
      have hn := I.next ih.1 ih.2 ht hl
      have e := H hL I I.bound ih.1 hn (Nat.le_add_right _ _) ih.2
      exact ⟨hn, e.mono le_rfl (c.reset hC i _)⟩
  exact ⟨I, hL, fun i => (good i).1, fun i => (good i).2⟩

def genSolution (S : GenMachine Op k) (c : Clock m) (X : R n → R q) (g₀ : R n → W)
    (x : R n) : R q := ∑' i, genIncrement S c X g₀ i x

namespace GenRun

theorem rapid (R₀ : GenRun Z c X g₀) (hd : power m ≤ d) :
    ∀ᶠ i in atTop, GenError Op c X g₀ (genPath S c X g₀ i) k i d := by
  induction d, hd using Nat.le_induction with
  | base => exact Eventually.of_forall R₀.error
  | succ d hd ih =>
    obtain ⟨B, hB, h⟩ := R₀.toGenInput.all_orders (needed m d)
    obtain ⟨C, H⟩ := Z.improvement hd hB
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((ih.and (eventually_ge_atTop (depth m d))).and (c.improve C d))
    filter_upwards [eventually_ge_atTop (N + 1)] with i hi'
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    obtain ⟨⟨hi, hp⟩, hc⟩ := hN i (by omega)
    exact (H R₀.large_clock R₀.toGenInput h (R₀.valid_stage i) (R₀.valid_stage (i + 1))
      (hp.trans (Nat.le_add_left _ _)) hi).mono le_rfl hc

lemma smooth (R₀ : GenRun Z c X g₀) (i : ℕ) :
    ContDiff ℝ ∞ (genIncrement S c X g₀ i) :=
  smooth_reg (R₀.toGenInput.smooth (R₀.valid_stage i)) _ _

lemma term (R₀ : GenRun Z c X g₀) (j : ℕ) (i : ℕ)
    (he : GenError Op c X g₀ (genPath S c X g₀ i) k i d) :
    Bound j (genIncrement S c X g₀ i)
      ((Ksmooth n q j).cost * c.t i ^ j * 2 ^ passes m i * (Z.D / c.t i ^ d)) :=
  (Ksmooth n q j).bound (R₀.toGenInput.smooth (R₀.valid_stage i))
    (R₀.toGenInput.compact (R₀.valid_stage i))
    (R₀.toGenInput.low (R₀.valid_stage i) he) (c.pos i) _ j le_rfl

theorem majorant (R₀ : GenRun Z c X g₀) (j : ℕ) :
    ∃ v : ℕ → ℝ, Summable v ∧ ∀ i, Bound j (genIncrement S c X g₀ i) (v i) := by
  let d := power m + (j + 2)
  let A := (Ksmooth n q j).cost
  let b := fun i => A * c.t i ^ j * 2 ^ passes m i * (Z.D / c.t i ^ power m)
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
          unfold A; gcongr; exact c.cost i
        _ = A * Z.D * 1 * c.t i ^ (j + 2) := by rw [pow_add]; ring
        _ ≤ _ := by
          have ht := c.one i
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by unfold d; omega))
            (by unfold A; positivity)
    · exact R₀.term j i (R₀.error i)

theorem limit_smooth (R₀ : GenRun Z c X g₀) :
    ContDiff ℝ ∞ (genSolution S c X g₀) := by
  choose v hv h using R₀.majorant
  exact contDiff_tsum (N := ⊤) R₀.smooth (fun j _ => hv j) (fun j i x _ => h j i x)

lemma sums (R₀ : GenRun Z c X g₀) (x : R n) :
    Summable (fun i => genIncrement S c X g₀ i x) := by
  obtain ⟨v, hv, h⟩ := R₀.majorant 0
  exact hv.of_norm_bounded fun i => bound_zero.mp (h i) x

lemma limit_value (R₀ : GenRun Z c X g₀) (x : R n) :
    Tendsto (fun i => genPath S c X g₀ i x) atTop (𝓝 (genSolution S c X g₀ x)) := by
  have he (i : ℕ) : genPath S c X g₀ i x = ∑ l ∈ Finset.range i, genIncrement S c X g₀ l x := by
    induction i with
    | zero => rw [Finset.sum_range_zero]; rfl
    | succ i ih => rw [genPath_next, Pi.add_apply, ih, Finset.sum_range_succ]
  simp_rw [he]
  exact (R₀.sums x).hasSum.tendsto_sum_nat

lemma limit_order (R₀ : GenRun Z c X g₀) (x : R n) (j : ℕ) :
    Tendsto (fun i => iteratedFDeriv ℝ j (genPath S c X g₀ i) x)
      atTop (𝓝 (iteratedFDeriv ℝ j (genSolution S c X g₀) x)) := by
  choose v hv h using R₀.majorant
  have he (i : ℕ) : iteratedFDeriv ℝ j (genPath S c X g₀ i) x =
      ∑ l ∈ Finset.range i, iteratedFDeriv ℝ j (genIncrement S c X g₀ l) x := by
    induction i with
    | zero =>
      change iteratedFDeriv ℝ j (0 : R n → R q) x = _
      simp
    | succ i ih =>
      rw [genPath_next, iteratedFDeriv_add_apply ((R₀.valid_stage i).smooth.contDiffAt.of_le (by simp))
        ((R₀.smooth i).contDiffAt.of_le (by simp)), ih, Finset.sum_range_succ]
  have hb : Summable (fun i => iteratedFDeriv ℝ j (genIncrement S c X g₀ i) x) :=
    (hv j).of_norm_bounded fun i => h j i x
  unfold genSolution
  rw [iteratedFDeriv_tsum_apply (N := ⊤) R₀.smooth (fun a _ => hv a)
    (fun a i y _ => h a i y) (by simp)]
  simp_rw [he]
  exact hb.hasSum.tendsto_sum_nat

lemma small (R₀ : GenRun Z c X g₀) : Gromov.Nash.Small m (genSolution S c X g₀) Z.δ :=
  fun x j hj => le_of_tendsto (R₀.limit_order x j).norm
    (Eventually.of_forall fun i => (R₀.valid_stage i).small x j hj)

lemma off_outer (R₀ : GenRun Z c X g₀) : Off Z.outer (genSolution S c X g₀) := by
  intro x hx
  refine tendsto_nhds_unique (R₀.limit_value x) (tendsto_const_nhds.congr' ?_)
  exact Eventually.of_forall fun i => ((R₀.valid_stage i).off x (fun h => hx (Z.sub i h))).symm

theorem exact (R₀ : GenRun Z c X g₀) : Op.phi (X + genSolution S c X g₀) = g₀ := by
  funext x
  by_cases hx : x ∈ Z.outer
  · have hlim : Tendsto (fun i => Op.phi (X + genPath S c X g₀ i) x) atTop
        (𝓝 (Op.phi (X + genSolution S c X g₀) x)) :=
      Op.limit_phi (R₀.map x hx) (fun i => (R₀.valid_stage i).smooth) R₀.limit_smooth
        (fun j _ => R₀.limit_order x j)
    have hh : Tendsto (fun i => g₀ x - Op.phi (X + genPath S c X g₀ i) x) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_inv_atTop_zero.comp c.tends) (fun _ => norm_nonneg _) ?_
      intro i
      refine ((R₀.error i x).val).trans ?_
      rw [Function.comp_apply, ← one_div]
      exact one_div_le_one_div_of_le (c.pos _) (le_self_pow₀ (c.one _) (by unfold power; omega))
    exact (sub_eq_zero.mp (tendsto_nhds_unique (tendsto_const_nhds.sub hlim) hh)).symm
  · have hc : IsClosed Z.outer := Z.compact.cthickening.isClosed
    have he : X + genSolution S c X g₀ =ᶠ[𝓝 x] X := by
      filter_upwards [R₀.off_outer.near hc hx] with y hy
      simp [hy]
    rw [R₀.toGenInput.off x (fun hh => hx (self_subset_cthickening Z.K hh))]
    exact Op.local_phi he

end GenRun

theorem compact_inversion_gen (Z : GenSetup S m) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {X : R n → R q} {g₀ : R n → W}, GenInput Z X g₀ →
    Gromov.Nash.Small k (g₀ - Op.phi X) ε →
    ∃ u : R n → R q, ContDiff ℝ ∞ u ∧ Off Z.outer u ∧ Gromov.Nash.Small m u Z.δ ∧
      Op.phi (X + u) = g₀ := by
  obtain ⟨c, H⟩ := Z.run
  refine ⟨1 / c.t 0 ^ power m, one_div_pos.mpr (pow_pos (c.pos _) _), ?_⟩
  intro X g₀ I h
  have R₀ := H I h
  exact ⟨genSolution S c X g₀, R₀.limit_smooth, R₀.off_outer, R₀.small, R₀.exact⟩

lemma compact_region_gen (S : GenMachine Op k) {L : Set (R n)} {Y : R n → R q}
    (hL : IsCompact L) (hY : ∀ x ∈ L, Reg Y x) (hf : ∀ x ∈ L, jet k Y x ∈ S.domain) :
    ∃ (P : S.Region) (η : ℝ), 0 < η ∧ ∀ x ∈ L, ∀ z, dist z (jet k Y x) ≤ η → z ∈ P.carrier := by
  let : ProperSpace (Tower n k (R q)) := FiniteDimensional.proper ℝ _
  have hl := hL.image_of_continuousOn (f := jet k Y)
    (fun x hx => (jet_smooth (hY x hx).atPt k).continuousAt.continuousWithinAt)
  obtain ⟨η, hη, hh⟩ := hl.exists_cthickening_subset_open S.isOpen (image_subset_iff.mpr hf)
  exact ⟨⟨_, hl.cthickening, hh⟩, η, hη, fun x hx _ hz =>
    closedBall_subset_cthickening (mem_image_of_mem _ hx) η (mem_closedBall.mpr hz)⟩

def lossGen (m r₀ : ℕ) := order m + r₀

/-- Main generalized localized compactly supported Nash–Moser theorem. -/
theorem localized_gen (S : GenMachine Op k) (hm : k + r₀ ≤ m)
    {K L : Set (R n)} {Y : R n → R q}
    (hK : IsCompact K) (hL : IsCompact L) (hKL : K ⊆ interior L)
    (hY : ∀ x ∈ L, Reg Y x) (hf : ∀ x ∈ L, jet k Y x ∈ S.domain)
    {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {X : R n → R q} {e : R n → W},
      (∀ x ∈ L, Reg X x) → (∀ x ∈ L, Control (lossGen m r₀) (X - Y) x ε) →
      ContDiff ℝ ∞ e → (∀ x, Op.Valid (e x)) → Off K e → Gromov.Nash.Small (lossGen m r₀) e ε →
      ∃ u : R n → R q, ContDiff ℝ ∞ u ∧ Off L u ∧ Gromov.Nash.Small m u r ∧
        Op.phi (X + u) = Op.phi X + e := by
  obtain ⟨P, η, hη, hP⟩ := compact_region_gen S hL hY hf
  obtain ⟨d, hd, hL'⟩ := hK.exists_cthickening_subset_open isOpen_interior hKL
  obtain ⟨D, hD⟩ := P.compact.exists_bound_of_continuousOn
    (S.regular.continuousOn.mono P.inside)
  obtain ⟨B, hB, hYbd⟩ := compact_control hL (fun x hx => (hY x hx).atPt) (lossGen m r₀)
  obtain ⟨Mφ, hMφ, Hφ⟩ := Op.growth_phi (order m) 0 (B + 1) (by linarith)
  let δ := min r (min (d / 2) (η / 2))
  have hp : 0 < δ := by unfold δ; positivity
  have hδr : δ ≤ r := min_le_left _ _
  have hδd : δ ≤ d / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδη : δ ≤ η / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let b := max (B + 1) (Mφ + 1)
  have hb : 1 ≤ b := (show 1 ≤ B + 1 by linarith).trans (le_max_left _ _)
  let Wset : GenSetup S m := ⟨hm, K, hK, δ, hp, P, max 0 D, le_max_left _ _,
    fun z hz => (hD z hz).trans (le_max_right _ _), b, hb⟩
  have hw : Wset.outer ⊆ L := (cthickening_mono (show δ * 2 ≤ d by linarith) K).trans
    (hL'.trans interior_subset)
  obtain ⟨a, ha, H⟩ := compact_inversion_gen Wset
  let ε := min 1 (min δ a)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεδ : ε ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hεa : ε ≤ a := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, by unfold ε; positivity, ?_⟩
  intro X e hX hx he hv ho hm'
  have hg (x : R n) : Reg e x := Reg.of_global he
  have hi : GenInput Wset X (Op.phi X + e) := by
    refine ⟨fun x hz => hX x (hw hz),
      fun x hz => (Op.reg_phi (hX x (hw hz))).add (hg x),
      fun x hz => ?_,
      fun x hz => by rw [Pi.add_apply, ho x hz, add_zero],
      fun x hz => ?_,
      fun x hz v hv' hc => ?_⟩
    · filter_upwards [eventually_eventually_nhds.mpr (hX x (hw hz))] with y hy
      exact Op.valid_add (Op.valid_phi hy) (hv y)
    · have hy := hw hz
      have hX1 : Control (order m + r₀) X x (B + 1) := by
        have hh := (hYbd x hy).add ((hx x hy).mono le_rfl hε1)
          (hY x hy).atPt ((hX x hy).sub (hY x hy)).atPt
        rwa [add_sub_cancel] at hh
      have hphi1 : Control (order m) (Op.phi X) x Mφ :=
        (Hφ (hX x hy) le_rfl (hX1.growth (j := 0) le_rfl)).low
      have hsum := hphi1.add ((hm' x).mono (by unfold lossGen; omega) hε1)
        (Op.reg_phi (hX x hy)).atPt (hg x).atPt
      exact ⟨(hX1.mono (Nat.le_add_right _ _) le_rfl).mono le_rfl (le_max_left _ _),
        hsum.mono le_rfl (le_max_right _ _)⟩
    · have hy := hw hz
      apply hP x hy
      rw [dist_eq_norm_sub, jet_add (hX x hy).atPt hv', add_sub_right_comm,
        ← jet_sub (hX x hy).atPt (hY x hy).atPt]
      refine (norm_add_le _ _).trans ?_
      have a1 := control_iff.mp ((hx x hy).mono
        (show k ≤ lossGen m r₀ by unfold lossGen order; omega) hεδ)
      have a2 := control_iff.mp (hc.mono (show k ≤ m by omega) le_rfl)
      exact (add_le_add a1 a2).trans (by linarith)
  have he' : Gromov.Nash.Small k (Op.phi X + e - Op.phi X) a := by
    rw [add_sub_cancel_left]
    exact hm'.mono (by unfold lossGen order; omega) hεa
  obtain ⟨u, hu, ho', h₀, h₁⟩ := H hi he'
  exact ⟨u, hu, fun x hx => ho' x (fun ht => hx (hw ht)), h₀.mono le_rfl hδr, h₁⟩

/-- Any `GenMachine` immediately yields `UniformCompactOpen` on every nested compact pair `K ⊆ int L`
inside `S.domain`. -/
theorem uniformCompactOpen_of_machine (S : GenMachine Op k)
    {K L : Set (R n)} {Y : R n → R q}
    (hK : IsCompact K) (hL : IsCompact L) (hKL : K ⊆ interior L)
    (hY : ∀ x ∈ L, Reg Y x) (hf : ∀ x ∈ L, jet k Y x ∈ S.domain) :
    UniformCompactOpen Op.phi Op.Valid Y K L := by
  intro m r hr
  let m' := max m (k + r₀)
  obtain ⟨ε, hε, H⟩ := localized_gen S (le_max_right m (k + r₀)) hK hL hKL hY hf hr
  refine ⟨lossGen m' r₀, ε, hε, fun hX hXY he hv ho hsm => ?_⟩
  obtain ⟨u, hu, ho', hsm', hsol⟩ := H hX hXY he hv ho hsm
  exact ⟨u, hu, ho', hsm'.mono (le_max_left m (k + r₀)) le_rfl, hsol⟩

end HigherOrderPDE.Engine
end
