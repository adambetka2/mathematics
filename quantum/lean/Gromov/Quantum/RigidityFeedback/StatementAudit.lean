import Gromov.Quantum.RigidityFeedback

noncomputable section
set_option autoImplicit false

open Set Real Filter Topology Finset MeasureTheory
open scoped RealInnerProductSpace BigOperators

namespace StatementAudit

section FluxPairSharpAudit
open Gromov.Quantum.FluxPair
open Gromov.Quantum.FluxPair.Binary
open Gromov.Quantum.RigidityFeedback.FluxPairSharp

example {N R : Boxes} {c : ℕ → ℕ → ℕ → ℝ}
    (h : Gromov.Quantum.FluxPair.Law N R c)
    {ι : Type*} [Fintype ι]
    (rN : ℕ → ℕ → ℕ → ℕ → ℝ)
    (hrN : ∀ a b d, 3 ≤ a → 3 ≤ b → 3 ≤ d → ∀ i, 0 ≤ rN a b d i)
    (hN_sum : ∀ a b d t, 3 ≤ a → 3 ≤ b → 3 ≤ d → 3 ≤ t →
      HasSum (fun i => rN a b d i ^ t) (N a b d t - 1))
    (Z₁ Z₂ : ℕ → ℕ → ℕ → ι → ℕ → ℝ)
    (r₁ r₂ : ℕ → ℕ → ℕ → ι → ℕ → ℝ)
    (hr₁ : ∀ a b d, 3 ≤ a → 3 ≤ b → 3 ≤ d → ∀ α i, 0 ≤ r₁ a b d α i)
    (hr₂ : ∀ a b d, 3 ≤ a → 3 ≤ b → 3 ≤ d → ∀ α i, 0 ≤ r₂ a b d α i)
    (hZ₁ : ∀ a b d t, 3 ≤ a → 3 ≤ b → 3 ≤ d → 3 ≤ t → ∀ α,
      HasSum (fun i => r₁ a b d α i ^ t) (Z₁ a b d α t))
    (hZ₂ : ∀ a b d t, 3 ≤ a → 3 ≤ b → 3 ≤ d → 3 ≤ t → ∀ α,
      HasSum (fun i => r₂ a b d α i ^ t) (Z₂ a b d α t))
    (hR_eq : ∀ a b d t, 3 ≤ a → 3 ≤ b → 3 ≤ d → 3 ≤ t →
      R a b d t = ∑ α : ι, Z₁ a b d α t * Z₂ a b d α t) :
    ConvexLaw N R c :=
  ConvexLaw.of_spectral_traces h rN hrN hN_sum Z₁ Z₂ r₁ r₂ hr₁ hr₂ hZ₁ hZ₂ hR_eq

example {N R : Boxes} {c : ℕ → ℕ → ℕ → ℝ} (h : ConvexLaw N R c)
    {t n : ℕ} (ht : 3 ≤ t) (hn : 3 * t ≤ n) (hs : cost N R t ≤ 1 / 1000) :
    2 * (N n n n n - 1) + R n n n n ≤ exp (-(log (125 / 32)) * n / (6 * t)) :=
  h.symmetric_sharp ht hn hs

example {N R : Boxes} {c : ℕ → ℕ → ℕ → ℝ} (h : ConvexLaw N R c)
    {t n : ℕ} (ht : 3 ≤ t) (hn : 3 * t ≤ n) (hs : cost N R t ≤ 1 / 1000)
    {a τ E : ℝ} (ha : 0 < a) (htime : t * a ≤ τ) (hE : 0 ≤ E)
    (htrace : ∀ s : ℕ, 3 ≤ s → exp (-a * E) ^ s ≤ N n n n s - 1 + R n n n s) :
    log (125 / 32) / τ ≤ E :=
  h.physical_sharp ht hn hs ha htime hE htrace

example {N R : Boxes} {c : ℕ → ℕ → ℕ → ℝ} (h : ConvexLaw N R c)
    {t n : ℕ} (ht : 3 ≤ t) (hn : 3 * t ≤ n) (hs : cost N R t ≤ 1 / 1000) :
    ∃ s : ℕ, 3 ≤ s ∧ 3 * s ≤ n ∧ n < 6 * s ∧
      N n n n s ^ 2 + R n n n s - 1 ≤ exp (-(log (125 / 32)) * n / (6 * t)) :=
  h.samples_sharp ht hn hs

example {N R : Boxes} {c : ℕ → ℕ → ℕ → ℝ} (h : ConvexLaw N R c)
    {t a b d s : ℕ} (ht : 3 ≤ t) (hs : cost N R t ≤ 1 / 1000)
    (ha : 3 * t ≤ a) (hb : 3 * t ≤ b) (hd : 3 * t ≤ d)
    (ha' : a ≤ 6 * t) (hb' : b ≤ 6 * t) (hd' : d ≤ 6 * t) (hu : t ≤ s) :
    N a b d s ≤ 127 / 126 :=
  h.rectangle_sharp ht hs ha hb hd ha' hb' hd' hu

example {N R : Boxes} {c : ℕ → ℕ → ℕ → ℝ} (h : ConvexLaw N R c)
    {t n : ℕ} (ht : 3 ≤ t) (hn : 3 * t ≤ n) (hs : cost N R t ≤ 1 / 300) :
    2 * (N n n n n - 1) + R n n n n ≤ exp (-(log (300 / 289)) * n / (6 * t)) :=
  h.wide_300 ht hn hs

example {N R : Boxes} {c : ℕ → ℕ → ℕ → ℝ} (h : ConvexLaw N R c)
    {t n : ℕ} (ht : 3 ≤ t) (hn : 3 * t ≤ n) (hs : cost N R t ≤ 9 / 2500) :
    2 * (N n n n n - 1) + R n n n n ≤ exp (-(log (62500 / 62001)) * n / (6 * t)) :=
  h.ultra_wide_36 ht hn hs

example : (67 / 12 : ℝ) < log (125 / 32) / log (125 / 98) :=
  convex_boost_factor

example (σ : Equiv.Perm (Fin 4)) (Z Z' : Twist → ℝ)
    (hz : ∀ B, Z' (s4Act σ B) = Z B) :
    paired Binary.w Z' = paired Binary.w Z :=
  paired_s4_invariance σ Z Z' hz

example {Z : Twist → ℝ} (h : SymTwistArray Z) :
    (h.q - h.u ≤ 64 * h.eps / 3 ∧ h.a ≤ 8 * h.eps / 3 ∧
      h.b ≤ 8 * h.eps / 3 ∧ h.c ≤ 8 * h.eps / 3) ∨
    (h.u ≤ 8 * h.eps / 3) :=
  h.phase_dichotomy

example {Z : Twist → ℝ} (h : SymTwistArray Z) (ha : 1 / 2 ≤ h.a) :
    h.u ≤ 8 * h.eps / 3 ∧
    (∀ m k : Bits, (m, k) ≠ (zeroBits, zeroBits) → h.B m k ≤ 8 * h.eps / 3) ∧
    (∀ m e : Bits, m ≠ zeroBits → h.A m e ≤ 8 * h.eps / 3) ∧
    (∀ e : Bits, 1 - h.A zeroBits e ≤ 8 * h.eps / 3) :=
  h.electric_branch ha

example {Z : Twist → ℝ} (h : SymTwistArray Z) (ha : h.a ≤ 1 / 2) :
    h.a ≤ 8 * h.eps / 3 ∧
    (∀ m k : Bits, 0 ≤ h.D m k ∧ h.D m k ≤ 18 * h.a + 6 * h.hh) ∧
    (∀ m k : Bits, 0 ≤ 1 - h.B m k / h.q ∧
      1 - h.B m k / h.q ≤ 48 * h.eps + 2 * Real.sqrt (3 * h.eps)) ∧
    (∀ m : Bits, |h.A m zeroBits - 1| ≤ 18 * h.a + 6 * h.hh) ∧
    (∀ m e : Bits, e ≠ zeroBits → h.A m e ≤ 9 * h.a + 3 * h.hh) :=
  h.magnetic_branch ha

example {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∃ h : SymTwistArray (sharpSqrtWitness δ),
      h.eps = 7 * δ ^ 2 / 4 ∧ h.q = 1 ∧ 1 - h.B (unitBit 0) (unitBit 0) / h.q = δ :=
  sharpSqrtWitness_spec hδ0 hδ1

example {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ h : SymTwistArray (sharpLinearWitness p),
      h.eps = 14 * p * (1 - p) ∧ h.a = 1 - p ∧
      ∀ m k, (m, k) ≠ (zeroBits, zeroBits) → h.B m k = p :=
  sharpLinearWitness_spec hp0 hp1

example {N R : Boxes} {c : ℕ → ℕ → ℕ → ℝ} (hLaw : ConvexLaw N R c)
    {t n : ℕ} (ht : 3 ≤ t) (hn : 3 * t ≤ n) (hcost : cost N R t ≤ 1 / 1000)
    {a τ : ℝ} (ha : 0 < a) (htime : t * a ≤ τ)
    (hL_large : 2 * log 24 ≤ log (125 / 32) * n / (12 * t))
    (F : ℕ → Bits → Bits → ℝ)
    (hF_nn : ∀ l m e, 3 ≤ l → 0 ≤ F l m e)
    (hF_anti : ∀ l₁ l₂ m e, 3 ≤ l₁ → l₁ ≤ l₂ → F l₂ m e ≤ F l₁ m e)
    (hF_N : ∀ l, 3 ≤ l → F l zeroBits zeroBits = N n n n l)
    (hF_R : ∀ l, 3 ≤ l →
      (∑ m : Bits, ∑ e : Bits, F l m e * F l e m) - F l zeroBits zeroBits ^ 2 = R n n n l)
    (hZ_sym : SymTwistArray (fun T => ∑ e : Bits, (8 * Binary.w T.2 e) * F n T.1 e))
    (hZ_pos_s : ∀ l m k, 3 ≤ l → 0 ≤ ∑ e : Bits, (8 * Binary.w k e) * F l m e)
    (hZ_dom_s : ∀ l m, 3 ≤ l → ∑ e : Bits, F l m e ≤ ∑ e : Bits, F l zeroBits e)
    (rTop : Bits → Bits → ℝ)
    (hrTop : ∀ m e, 0 ≤ rTop m e ∧ rTop m e ≤ 1)
    (hTop_mag : ∀ s m, 3 ≤ s → s ≤ n → F n m zeroBits ≤ (rTop m zeroBits) ^ (n - s) * (∑ e : Bits, F s m e))
    (hTop_elec : ∀ s e, 3 ≤ s → s ≤ n → F n zeroBits e ≤ (rTop zeroBits e) ^ (n - s) * F s zeroBits e) :
    let L : ℝ := log (125 / 32) * n / (12 * t)
    let η : ℝ := exp (-L)
    ∃ s : ℕ, 3 ≤ s ∧ 3 * s ≤ n ∧ n < 6 * s ∧
      ((∀ m : Bits,
          1 - (rTop m zeroBits) ^ n ≤ 32 * η ∧
          (∑ e : Bits, F s m e) - (rTop m zeroBits) ^ s ≤ 24 * η ∧
          (∀ E' : ℝ, exp (-a * E') ^ s ≤ (∑ e : Bits, F s m e) - (rTop m zeroBits) ^ s →
            log (125 / 32) / (8 * τ) ≤ E')) ∨
       (∀ e : Bits,
          1 - (rTop zeroBits e) ^ n ≤ 32 * η ∧
          F s zeroBits e - (rTop zeroBits e) ^ s ≤ 24 * η ∧
          (∀ m : Bits, m ≠ zeroBits → ∀ e' : Bits, F s m e' ≤ 24 * η) ∧
          (∀ E' : ℝ, exp (-a * E') ^ s ≤ 24 * η →
            log (125 / 32) / (8 * τ) ≤ E'))) :=
  eight_sector_assembly_sharp hLaw ht hn hcost ha htime hL_large F
    hF_nn hF_anti hF_N hF_R hZ_sym hZ_pos_s hZ_dom_s rTop hrTop hTop_mag hTop_elec

example {y W : ℕ → ℝ} {C : ℝ} {n s : ℕ}
    (hs : 1 ≤ s) (hC : 1 ≤ C)
    (hy_nn : 0 ≤ y n) (hy1_nn : 0 ≤ y (n + 1))
    (hWn : 1 ≤ W n) (hWn1 : 1 ≤ W (n + 1)) (hWC : W n ≤ C)
    (hW_dec : W (n + 1) ≤ W n)
    (hyW_dec : y (n + 1) * W (n + 1) ≤ y n * W n)
    (hyW_prev : y (n - s) * W (n - s) ≤ C)
    (hyW_lc : (y n * W n) ^ (s + 1) ≤ (y (n - s) * W (n - s)) * (y (n + 1) * W (n + 1)) ^ s) :
    y (n + 1) ≤ C * y n ∧
    (y n) ^ (s + 1) ≤ C * (y (n + 1)) ^ s ∧
    (0 < y n → y n ≤ 1 → 0 < y (n + 1) →
      1 - y (n + 1) ≤ (1 + 1 / (s : ℝ)) * (1 - y n) + log C / (s : ℝ)) :=
  holder_interp hs hC hy_nn hy1_nn hWn hWn1 hWC hW_dec hyW_dec hyW_prev hyW_lc

example {p₀ p₁ p₂ p₃ p₄ : ℝ}
    (h₀ : p₀ ≤ 64 / 3 * (2 : ℝ) ^ (-22 : ℤ))
    (h₁ : p₁ ≤ 16 * p₀) (h₂ : p₂ ≤ 16 * p₁)
    (h₃ : (1 - p₂) ^ 2 ≤ 16 * (1 - p₃)) (h₄ : (1 - p₃) ^ 2 ≤ 16 * (1 - p₄))
    (h_dich : p₄ ≤ 64 / 3 * (2 : ℝ) ^ (-22 : ℤ) ∨ 1 - p₄ ≤ 64 / 3 * (2 : ℝ) ^ (-22 : ℤ)) :
    p₄ ≤ 64 / 3 * (2 : ℝ) ^ (-22 : ℤ) :=
  cube_branch_no_switch h₀ h₁ h₂ h₃ h₄ h_dich

example {branch : ℕ → Bool} {N₀ : ℕ}
    (hstep : ∀ n ≥ N₀, branch (n + 1) = branch n) :
    ∀ n ≥ N₀, branch n = branch N₀ :=
  eventual_branch_constant hstep

example {X : Type*} [TopologicalSpace X]
    {U : Set X} (hU : IsPreconnected U) (branch : X → Bool) {δ₀ : ℝ} (hδ₀ : δ₀ < 1 / 2)
    (hloc : ∀ β ∈ U, ∃ (V : Set X) (r : X → ℝ),
      IsOpen V ∧ β ∈ V ∧ ContinuousOn r V ∧
      (∀ β' ∈ V ∩ U, branch β' = false → 1 - δ₀ ≤ r β') ∧
      (∀ β' ∈ V ∩ U, branch β' = true → r β' ≤ δ₀)) :
    ∀ β₁ ∈ U, ∀ β₂ ∈ U, branch β₁ = branch β₂ :=
  branch_constant_on_connected hU branch hδ₀ hloc

example {X : Type*} [TopologicalSpace X]
    {U : Set X} (hU : IsPreconnected U) (branch : X → Bool) {δ₀ : ℝ} (hδ₀ : δ₀ < 1 / 2)
    (hloc : ∀ β ∈ U, ∃ (V : Set X) (r : X → ℝ),
      IsOpen V ∧ β ∈ V ∧ ContinuousOn r V ∧
      (∀ β' ∈ V ∩ U, branch β' = false → 1 - δ₀ ≤ r β') ∧
      (∀ β' ∈ V ∩ U, branch β' = true → r β' ≤ δ₀))
    {β₀ : X} (hβ₀ : β₀ ∈ U) (hmag : branch β₀ = false) :
    ∀ β ∈ U, branch β = false :=
  magnetic_continuation_from_basepoint hU branch hδ₀ hloc hβ₀ hmag

example {S : YMMassGap.Bending.Spectrum} (E : YMMassGap.Vacuum.Experiment S) (n : ℕ)
    {N R : Boxes} {c : ℕ → ℕ → ℕ → ℝ} (hLaw : ConvexLaw N R c)
    {t₀ m : ℕ} (ht₀ : 3 ≤ t₀) (hm : 3 * t₀ ≤ m) (hcost : cost N R t₀ ≤ 1 / 1000)
    {a τ : ℝ} (ha : 0 < a) (htime : t₀ * a ≤ τ)
    (htrace : ∀ s : ℕ, 3 ≤ s → exp (-a * (E.cutoff n).edge) ^ s ≤ N m m m s - 1 + R m m m s)
    {t : ℝ} (ht : (E.cutoff n).cut < t) :
    let δ : ℝ := log (125 / 32) / τ
    δ * (E.cutoff n).M t ≤ E.net n t ∧
    δ * (E.cutoff n).M t - (E.κ n / 2 * (E.cutoff n).M t + E.split.vacuum n t) ≤
      E.split.bend n t :=
  fluxPair_cutoff_bending_lower E n hLaw ht₀ hm hcost ha htime htrace ht

example {S : YMMassGap.Bending.Spectrum} (E : YMMassGap.Vacuum.Experiment S) (live : S.Excited)
    {N R : Boxes} {c : ℕ → ℕ → ℕ → ℝ} (hLaw : ConvexLaw N R c)
    {t₀ m : ℕ} (ht₀ : 3 ≤ t₀) (hm : 3 * t₀ ≤ m) (hcost : cost N R t₀ ≤ 1 / 1000)
    {a τ : ℝ} (ha : 0 < a) (htime : t₀ * a ≤ τ)
    (htrace : ∀ s : ℕ, 3 ≤ s → exp (-a * S.edge) ^ s ≤ N m m m s - 1 + R m m m s) :
    let δ : ℝ := log (125 / 32) / τ
    δ ≤ S.edge ∧
    E.Survives δ ∧
    (∀ r : ℝ, r < δ → ∃ᶠ t : ℝ in atTop, ∃ᶠ n in atTop,
      r * (E.cutoff n).M t - (E.κ n / 2 * (E.cutoff n).M t + E.split.vacuum n t) ≤
        E.split.bend n t) :=
  fluxPair_controls_vacuum_balance E live hLaw ht₀ hm hcost ha htime htrace

example {g : YMMassGap.ContinuumTarget.Gauge} {Ref : YMMassGap.ContinuumTarget.Reference g}
    (Q : YMMassGap.ContinuumTarget.Theory Ref) (F : YMMassGap.Vacuum.Family Q.sector)
    {τ : ℝ} (hτ : 0 < τ)
    (hflux : ∀ x, ∀ _hx : x ∈ F.probes, ∀ h : Q.sector.center x ≠ 0,
      ∃ (N R : Boxes) (c : ℕ → ℕ → ℕ → ℝ) (t₀ m : ℕ) (a : ℝ),
        ConvexLaw N R c ∧ 3 ≤ t₀ ∧ 3 * t₀ ≤ m ∧ cost N R t₀ ≤ 1 / 1000 ∧
        0 < a ∧ t₀ * a ≤ τ ∧
        (∀ s : ℕ, 3 ≤ s →
          exp (-a * (YMMassGap.Vacuum.detector Q.sector h).edge) ^ s ≤ N m m m s - 1 + R m m m s)) :
    ∃ m : ℝ, YMMassGap.Final.AtMass Q m ∧ log (125 / 32) / τ ≤ m :=
  fluxPair_family_mass_gap Q F hτ hflux

end FluxPairSharpAudit

section TraceFeedbackODEAudit
open Gromov.Quantum.RigidityFeedback.TraceFeedbackODE

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {v : H} (hv : v ≠ 0) (w : H) :
    ‖projKer v w‖ ^ 2 / ‖v‖ ^ 2 =
      (‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪w, v⟫ ^ 2) / (‖v‖ ^ 2) ^ 2 :=
  projKer_norm_sq_div hv w

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {v : H} (hv : v ≠ 0) (w : H) :
    (∀ h : H, ‖h‖ ≤ 1 → ⟪v, h⟫ = 0 →
      ⟪w, h⟫ ^ 2 / ‖v‖ ^ 2 ≤ ‖projKer v w‖ ^ 2 / ‖v‖ ^ 2) ∧
    (∃ h : H, ‖h‖ ≤ 1 ∧ ⟪v, h⟫ = 0 ∧
      ⟪w, h⟫ ^ 2 / ‖v‖ ^ 2 = ‖projKer v w‖ ^ 2 / ‖v‖ ^ 2) :=
  projected_trace_sup_eq hv w

example {D D1 D2 : ℝ → ℝ} {T u : ℝ} (hTu : T ≤ u)
    (hD_pos : ∀ t ∈ Icc T u, 0 < D t)
    (hD : ∀ t ∈ Icc T u, HasDerivAt D (D1 t) t)
    (hD1 : ∀ t ∈ Icc T u, HasDerivAt D1 (D2 t) t)
    (hInt : IntervalIntegrable (fun t => D2 t / D t - (-D1 t / D t) ^ 2) volume T u) :
    (-D1 u / D u) = (-D1 T / D T) - ∫ t in T..u, (D2 t / D t - (-D1 t / D t) ^ 2) :=
  mean_drop_eq_integral_var hTu hD_pos hD hD1 hInt

example {D C X J : ℝ → ℝ} {T₀ : ℝ} (h : TraceFeedbackData D C X J T₀) {t : ℝ} (ht : T₀ < t) :
    TraceFeedbackData.Y D C J t = 4 + TraceFeedbackData.A D C t + TraceFeedbackData.B D J t ∧
    HasDerivAt (TraceFeedbackData.A D C)
      ((TraceFeedbackData.A D C t * TraceFeedbackData.B D J t - TraceFeedbackData.Q D C X t) / t) t ∧
    HasDerivAt (fun s => TraceFeedbackData.A D C s / s)
      (-TraceFeedbackData.L D C X J t / t ^ 2) t ∧
    TraceFeedbackData.L D C X J t =
      (D t * X t - C t ^ 2 + C t * (2 * J t - D t)) / D t ^ 2 :=
  ⟨h.energy_rate_eq ht, h.trace_feedback_ode ht, h.trace_ratio_deriv ht, h.L_eq_correlator ht⟩

example {D D1 D2 K : ℝ → ℝ} {T₀ : ℝ} (h : TotalStressData D D1 D2 K T₀) {t : ℝ} (ht : T₀ < t) :
    K t / D t = TotalStressData.x D D1 t * (TotalStressData.x D D1 t + 1) +
      TotalStressData.V D D1 D2 t - 6 ∧
    HasDerivAt (TotalStressData.x D D1)
      ((TotalStressData.x D D1 t + 6 - TotalStressData.V D D1 D2 t) / t) t ∧
    HasDerivAt (fun s => TotalStressData.x D D1 s / s)
      (-(TotalStressData.V D D1 D2 t - 6) / t ^ 2) t :=
  ⟨h.total_var_eq ht, h.x_feedback_ode ht, h.x_ratio_deriv ht⟩

example {f R : ℝ → ℝ} {T a_star c : ℝ}
    (hT : 0 < T) (hca : c < a_star) (hinit : a_star ≤ f T)
    (hderiv : ∀ t ≥ T, HasDerivAt f ((f t - R t) / t) t)
    (hbound : ∀ t ≥ T, a_star ≤ f t → R t ≤ c) :
    (∀ t ≥ T, a_star ≤ f t) ∧ (∀ t ≥ T, c + (t / T) * (f T - c) ≤ f t) :=
  ode_trapping_and_linear_escape hT hca hinit hderiv hbound

example {D C X J : ℝ → ℝ} {T₀ T a_star c : ℝ}
    (h : TraceFeedbackData D C X J T₀) (hT₀ : T₀ < T)
    (hca : c < a_star) (hinit : a_star ≤ TraceFeedbackData.A D C T)
    (hL : ∀ t ≥ T, a_star ≤ TraceFeedbackData.A D C t →
      D t * X t - C t ^ 2 + C t * (2 * J t - D t) ≤ c * D t ^ 2) :
    (∀ t ≥ T, a_star ≤ TraceFeedbackData.A D C t) ∧
    (∀ t ≥ T, c + (t / T) * (TraceFeedbackData.A D C T - c) ≤ TraceFeedbackData.A D C t) ∧
    (∀ Γ : ℝ,
      (∀ᶠ t in atTop, (5 / 3 : ℝ) * TraceFeedbackData.A D C t ≤
        TraceFeedbackData.Y D C J t - 6) →
      Tendsto (fun t => (TraceFeedbackData.Y D C J t - 6) / t) atTop (𝓝 Γ) →
      5 * (TraceFeedbackData.A D C T - c) / (3 * T) ≤ Γ) :=
  trace_escape_linear h hT₀ hca hinit hL

example {D D1 D2 K : ℝ → ℝ} {T₀ T a_star c : ℝ}
    (h : TotalStressData D D1 D2 K T₀) (hT₀ : T₀ < T)
    (hca : c < a_star) (hinit : a_star ≤ TotalStressData.x D D1 T)
    (hK : ∀ t ≥ T, a_star ≤ TotalStressData.x D D1 t →
      K t / D t - TotalStressData.x D D1 t * (TotalStressData.x D D1 t + 1) ≤ c) :
    (∀ t ≥ T, a_star ≤ TotalStressData.x D D1 t) ∧
    (∀ t ≥ T, c + (t / T) * (TotalStressData.x D D1 T - c) ≤ TotalStressData.x D D1 t) ∧
    (∀ Γ : ℝ, Tendsto (fun t => TotalStressData.x D D1 t / t) atTop (𝓝 Γ) →
      (TotalStressData.x D D1 T - c) / T ≤ Γ) :=
  total_escape_threshold h hT₀ hca hinit hK

example {A : ℝ → ℝ} {T t_max α β : ℝ}
    (hT : 0 < T) (hTle : T ≤ t_max) (hα : 0 < α) (hβ : 0 ≤ β)
    (hinit : Real.sqrt (β / α) < A T)
    (hderiv : ∀ t ∈ Icc T t_max, ∃ d : ℝ, HasDerivAt A d t ∧ α * A t ^ 2 - β ≤ t * d) :
    t_max < T * Real.exp (1 / (α * (A T - Real.sqrt (β / α)))) :=
  superlinear_blowup_threshold hT hTle hα hβ hinit hderiv

example :
    let cM : ℝ := 3 / Real.pi ^ 4
    let D : ℝ → ℝ := fun t => cM * t ^ (-8 : ℤ)
    let D1 : ℝ → ℝ := fun t => (-8) * cM * t ^ (-9 : ℤ)
    let D2 : ℝ → ℝ := fun t => 72 * cM * t ^ (-10 : ℤ)
    let C : ℝ → ℝ := fun _ => 0
    let X : ℝ → ℝ := fun _ => 0
    let J : ℝ → ℝ := fun t => 2 * D t
    let K : ℝ → ℝ := fun t => 8 * D t
    TraceFeedbackData D C X J 0 ∧
    TotalStressData D D1 D2 K 0 ∧
    ∀ t > (0 : ℝ),
      TraceFeedbackData.A D C t = 0 ∧
      TraceFeedbackData.B D J t = 4 ∧
      TraceFeedbackData.Q D C X t = 0 ∧
      TraceFeedbackData.L D C X J t = 0 ∧
      TraceFeedbackData.Y D C J t = 8 ∧
      TotalStressData.x D D1 t = 2 ∧
      TotalStressData.V D D1 D2 t = 8 :=
  maxwell_exact_control

example :
    let cS : ℝ := 6 / (4 * Real.pi ^ 4)
    let D : ℝ → ℝ := fun t => cS * t ^ (-8 : ℤ)
    let C : ℝ → ℝ := fun t => -D t
    let X : ℝ → ℝ := fun t => 4 * D t
    let J : ℝ → ℝ := fun t => (3 / 2 : ℝ) * D t
    TraceFeedbackData D C X J 0 ∧
    ∀ t > (0 : ℝ),
      TraceFeedbackData.A D C t = 1 ∧
      TraceFeedbackData.B D J t = 3 ∧
      TraceFeedbackData.Q D C X t = 3 ∧
      TraceFeedbackData.L D C X J t = 1 ∧
      TraceFeedbackData.A D C t * TraceFeedbackData.B D J t - TraceFeedbackData.Q D C X t = 0 :=
  free_scalar_unimproved_control

example {D : ℝ → ℝ} {T η Γ : ℝ}
    (hT : 0 < T) (hη : 0 < η)
    (hD_pos : ∀ t > 0, 0 < D t)
    (hO : ∀ n : ℕ,
      let t := (2 : ℝ) ^ n * T
      let O13 := D (2 * t) / Real.sqrt (D t * D (3 * t))
      let O24 := D (3 * t) / Real.sqrt (D (2 * t) * D (4 * t))
      η ≤ O13 ^ 2 * O24)
    (hlim : Tendsto (fun n : ℕ => Real.log (D ((2 : ℝ) ^ n * T) / D (2 * ((2 : ℝ) ^ n * T))) /
      ((2 : ℝ) ^ n * T)) atTop (𝓝 Γ)) :
    Real.log (η ^ 2 * (D T / D (2 * T))) / T ≤ Γ :=
  four_time_overlap_rigidity hT hη hD_pos hO hlim

example {S : YMMassGap.Bending.Spectrum} (E : YMMassGap.Vacuum.Experiment S) (live : S.Excited)
    {D C X J : ℝ → ℝ} {T₀ T a_star c : ℝ}
    (hcut : S.cut ≤ T₀)
    (hD_eq : ∀ t > T₀, D t = S.D t)
    (hTF : TraceFeedbackData D C X J T₀) (hT₀ : T₀ < T)
    (hca : c < a_star) (hinit : a_star ≤ TraceFeedbackData.A D C T)
    (hL : ∀ t ≥ T, a_star ≤ TraceFeedbackData.A D C t →
      D t * X t - C t ^ 2 + C t * (2 * J t - D t) ≤ c * D t ^ 2)
    (hrel : ∀ᶠ t in atTop, (5 / 3 : ℝ) * TraceFeedbackData.A D C t ≤
      TraceFeedbackData.Y D C J t - 6) :
    5 * (TraceFeedbackData.A D C T - c) / (3 * T) ≤ S.edge ∧
    E.Survives (5 * (TraceFeedbackData.A D C T - c) / (3 * T)) :=
  trace_feedback_implies_experiment_survives E live hcut hD_eq hTF hT₀ hca hinit hL hrel

example {g : YMMassGap.ContinuumTarget.Gauge} {Ref : YMMassGap.ContinuumTarget.Reference g}
    (Q : YMMassGap.ContinuumTarget.Theory Ref) (F : YMMassGap.Vacuum.Family Q.sector)
    {δ : ℝ} (hδ : 0 < δ)
    (hesc : ∀ x, ∀ _hx : x ∈ F.probes, ∀ h : Q.sector.center x ≠ 0,
      ∃ (D C X J : ℝ → ℝ) (T₀ T a_star c : ℝ),
        (YMMassGap.Vacuum.detector Q.sector h).cut ≤ T₀ ∧
        (∀ t > T₀, D t = (YMMassGap.Vacuum.detector Q.sector h).D t) ∧
        TraceFeedbackData D C X J T₀ ∧ T₀ < T ∧ c < a_star ∧
        a_star ≤ TraceFeedbackData.A D C T ∧
        (∀ t ≥ T, a_star ≤ TraceFeedbackData.A D C t →
          D t * X t - C t ^ 2 + C t * (2 * J t - D t) ≤ c * D t ^ 2) ∧
        (∀ᶠ t in atTop, (5 / 3 : ℝ) * TraceFeedbackData.A D C t ≤
          TraceFeedbackData.Y D C J t - 6) ∧
        δ ≤ 5 * (TraceFeedbackData.A D C T - c) / (3 * T)) :
    ∃ m : ℝ, YMMassGap.Final.AtMass Q m ∧ δ ≤ m :=
  trace_feedback_family_mass_gap Q F hδ hesc

example {g : YMMassGap.ContinuumTarget.Gauge} {Ref : YMMassGap.ContinuumTarget.Reference g}
    (Q : YMMassGap.ContinuumTarget.Theory Ref) (F : YMMassGap.Vacuum.Family Q.sector)
    (p : F.Predictions) {s : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (clock : ∀ᶠ n in atTop, 0 < s n ∧ δ ≤ F.κ n / 2)
    (model rem floor : ∀ x, ∀ _ : x ∈ F.probes, ∀ _ : Q.sector.center x ≠ 0, ℕ → ℝ → ℝ)
    (decomp : ∀ x hx h n t, 0 < t →
      (F.read x hx h).split.vacuum n t = model x hx h n t + rem x hx h n t)
    (rem_bound : ∀ x hx h n t, 0 < t → floor x hx h n t ≤ rem x hx h n t)
    (escaped : ∀ x hx h,
      ∃ (D C X J : ℝ → ℝ) (T₀ T a_star c : ℝ),
        (YMMassGap.Vacuum.detector Q.sector h).cut ≤ T₀ ∧
        (∀ t > T₀, D t = (YMMassGap.Vacuum.detector Q.sector h).D t) ∧
        TraceFeedbackData D C X J T₀ ∧ T₀ < T ∧ c < a_star ∧
        a_star ≤ TraceFeedbackData.A D C T ∧
        (∀ t ≥ T, a_star ≤ TraceFeedbackData.A D C t →
          D t * X t - C t ^ 2 + C t * (2 * J t - D t) ≤ c * D t ^ 2) ∧
        (∀ t ≥ T,
          a_star ≤ TraceFeedbackData.A D C t →
          c + (t / T) * (TraceFeedbackData.A D C T - c) ≤ TraceFeedbackData.A D C t →
          (YMMassGap.Vacuum.detector Q.sector h).M t =
            (4 + TraceFeedbackData.A D C t + TraceFeedbackData.B D J t) / t →
          ∃ ht : 0 < t, ∃ᶠ n in atTop,
            0 ≤ (F.read x hx h).split.bend n t + model x hx h n t + floor x hx h n t +
              (F.κ n / 2 - δ) * (p x hx h n t ht).rate (s n))) :
    ∃ m : ℝ, YMMassGap.Final.AtMass Q m ∧ δ ≤ m :=
  trace_feedback_to_flexibility_bridge Q F p hδ clock model rem floor decomp rem_bound escaped

example {g : YMMassGap.ContinuumTarget.Gauge} {Ref : YMMassGap.ContinuumTarget.Reference g}
    (Q : YMMassGap.ContinuumTarget.Theory Ref) (F : YMMassGap.Vacuum.Family Q.sector)
    (hk : Tendsto F.κ atTop atTop)
    {x : Q.H} (hx : x ∈ F.probes) (h : Q.sector.center x ≠ 0)
    {D C X J : ℝ → ℝ} {T₀ T a_star c : ℝ}
    (hcut : (YMMassGap.Vacuum.detector Q.sector h).cut ≤ T₀)
    (hD_eq : ∀ t > T₀, D t = (YMMassGap.Vacuum.detector Q.sector h).D t)
    (hTF : TraceFeedbackData D C X J T₀) (hT₀ : T₀ < T)
    (hca : c < a_star) (hinit : a_star ≤ TraceFeedbackData.A D C T)
    (hL : ∀ t ≥ T, a_star ≤ TraceFeedbackData.A D C t →
      D t * X t - C t ^ 2 + C t * (2 * J t - D t) ≤ c * D t ^ 2)
    {t : ℝ} (htT : T ≤ t)
    (hrel : (5 / 3 : ℝ) * TraceFeedbackData.A D C t ≤ TraceFeedbackData.Y D C J t - 6)
    {model rem : ℕ → ℝ}
    (hdecomp : ∀ n, (F.read x hx h).split.vacuum n t = model n + rem n)
    (hmodel : ∀ n, 0 ≤ model n) :
    (YMMassGap.Vacuum.detector Q.sector h).M t =
      (4 + TraceFeedbackData.A D C t + TraceFeedbackData.B D J t) / t ∧
    (6 + (5 / 3 : ℝ) * (c + (t / T) * (TraceFeedbackData.A D C T - c))) / t ≤
      (YMMassGap.Vacuum.detector Q.sector h).M t ∧
    (∀ᶠ n in atTop,
      rem n < -(F.κ n * ((6 + (5 / 3 : ℝ) * (c + (t / T) * (TraceFeedbackData.A D C T - c))) / t)) / 4) ∧
    (0 ≤ 6 + (5 / 3 : ℝ) * c →
      ∀ᶠ n in atTop,
        rem n < -(F.κ n * (5 * (TraceFeedbackData.A D C T - c) / (3 * T))) / 4) :=
  trace_feedback_positive_model_obstruction Q F hk hx h hcut hD_eq hTF hT₀ hca hinit hL htT hrel
    hdecomp hmodel

end TraceFeedbackODEAudit

section SofteningBoundsAudit
open Gromov.Quantum.RigidityFeedback.SofteningBounds

example {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 800) :
    majorantU b ≤ 1 / 12 ∧ (2 / 9 : ℝ) * (majorantU b / (1 / 3 - majorantU b)) ^ 2 ≤ 2 / 81 :=
  slope_bound_1_800 hb0 hb1

example :
    majorantH (1 / 3) (1 / 16) < 1 / 4 ∧
    majorantH (2 / 9) (1 / 25) < 13 / 100 ∧
    majorantH (2 / 9) (1 / 20) < 1 / 3 :=
  majorantH_rational_bounds

example {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 50) :
    ∀ k : ℕ, 6 ≤ k → ((k : ℝ) ^ 2 / 4) * q ^ k ≤ 9 * q ^ 6 :=
  graph_stiffness_ratio hq0 hq1

example :
    ((1 / 50 : ℝ) ^ (10 : ℕ)) / (1 - (1 / 50 : ℝ) ^ (4 : ℕ)) < 1025 / (10 : ℝ) ^ (20 : ℕ) :=
  eq2_numerical_bound

example {c Cb b : ℝ} {N₀ : ℕ} (m : ℕ → ℝ)
    (hCb : 0 ≤ Cb) (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 25) (hN : 6 ≤ N₀)
    (hfloor : ∀ i, 2 ≤ m i)
    (herr : ∀ i : ℕ,
      |m i - c| ≤ Cb / ((N₀ : ℝ) + 2 * i) ^ 2 +
        19 * (20 * b) ^ (((2 * (N₀ + 2 * i) - 2 : ℕ) : ℝ) / 3)) (n : ℕ) :
    ∑ i ∈ range n, max (Real.log (m i) - Real.log (m (i + 1))) 0 ≤
      Cb / (2 * ((N₀ : ℝ) - 2)) +
      (19 * (20 * b) ^ (((2 * N₀ - 2 : ℕ) : ℝ) / 3)) / (1 - (20 * b) ^ (4 / 3 : ℝ)) :=
  eq3_grid_instantiation m hCb hb0 hb1 hN hfloor herr n

example {L H_star P_star : ℝ} (hL : 0 < L) (hH : 0 ≤ H_star) (hP : 0 ≤ P_star)
    (p d : Fin 3 → ℝ)
    (hp : ∑ i : Fin 3, p i ^ 2 ≤ P_star ^ 2)
    (hplus : ∀ i : Fin 3, 0 ≤ (2 * Real.pi / L) * d i + H_star * (2 * Real.pi / L) ^ 2 / 2)
    (hminus : ∀ i : Fin 3, 0 ≤ -(2 * Real.pi / L) * d i + H_star * (2 * Real.pi / L) ^ 2 / 2) :
    (∀ i : Fin 3, |d i| ≤ Real.pi * H_star / L) ∧
    Real.sqrt (∑ i : Fin 3, d i ^ 2) ≤ Real.sqrt 3 * Real.pi * H_star / L ∧
    |∑ i : Fin 3, p i * d i| ≤ Real.sqrt 3 * Real.pi * H_star * P_star / L :=
  momentum_3d hL hH hP p d hp hplus hminus

example {L₀ L₁ E_star D : ℝ} (hL : L₀ ≤ L₁)
    (hD0 : 0 ≤ D) (hDE : D < E_star)
    {m m' R : ℝ → ℝ}
    (hm_init : E_star ≤ m L₀)
    (hR_cont : ContinuousOn R (Icc L₀ L₁))
    (hR_nn : ∀ t ∈ Icc L₀ L₁, 0 ≤ R t)
    (hR_int : ∫ t in L₀..L₁, R t ≤ D)
    (hm_deriv : ∀ t ∈ Icc L₀ L₁, HasDerivAt m (m' t) t)
    (hm_rate : ∀ t ∈ Icc L₀ L₁, -R t ≤ m' t)
    (hint_loss : IntervalIntegrable (fun t => max (-m' t / m t) 0) volume L₀ L₁) :
    (∀ L ∈ Icc L₀ L₁, E_star - D ≤ (E_star - ∫ t in L₀..L, R t) ∧
      (E_star - ∫ t in L₀..L, R t) ≤ m L) ∧
    (∫ L in L₀..L₁, max (-m' L / m L) 0) ≤ Real.log (E_star / (E_star - D)) :=
  continuous_reserve hL hD0 hDE hm_init hR_cont hR_nn hR_int hm_deriv hm_rate hint_loss

example {D D' : ℝ → ℝ} {C r m : ℝ}
    (hC : 0 < C) (hr : 0 < r) (hm : 0 < m)
    (hD_pos : ∀ t ≥ 0, 0 < D t)
    (hD0 : D 0 ≤ 1)
    (hD_anti : AntitoneOn D (Ici 0))
    (hD_deriv : ∀ t ≥ 0, HasDerivAt D (D' t) t)
    (hD_nonpos : ∀ t ≥ 0, D' t ≤ 0)
    (hineq : ∀ t ≥ 0, D t ≤ C * Real.sqrt (r * (-D' t)) + C * r ^ 2 / m) :
    (∀ t ≥ 0, D t ≤ 4 * C ^ 2 * r / (4 * C ^ 2 * r + t) + 2 * C * r ^ 2 / m) ∧
    (∀ ω w : ℝ, 0 < ω → Real.exp (-1) * w ≤ D (1 / ω) →
      w ≤ Real.exp 1 * (4 * C ^ 2 * r * ω + 2 * C * r ^ 2 / m)) :=
  cube_spectral_depletion hC hr hm hD_pos hD0 hD_anti hD_deriv hD_nonpos hineq

example {m₀ : ℝ} (hm₀ : 0 < m₀) :
    Tendsto (mOsc m₀) atTop (𝓝 m₀) ∧
    Tendsto (fun u => (mOsc m₀ u + deriv (mOsc m₀) u) / mOsc m₀ u) atTop (𝓝 1) ∧
    Tendsto (fun N : ℕ => ∑ k ∈ range N,
      max (Real.log (mOsc m₀ (Real.pi / 2 + 2 * Real.pi * k)) -
           Real.log (mOsc m₀ (3 * Real.pi / 2 + 2 * Real.pi * k))) 0) atTop atTop :=
  oscillatory_infinite_log_variation hm₀

example :
    (∀ k : ℕ, 0 < omegaChain k) ∧
    (∀ k : ℕ, omegaChain (k + 1) < omegaChain k) ∧
    Tendsto omegaChain atTop (𝓝 0) ∧
    (∀ n : ℕ, ∑ k ∈ range n, max (Real.log (omegaChain k) - Real.log (omegaChain (k + 1))) 0 =
      Real.log (omegaChain 0) - Real.log (omegaChain n)) ∧
    Tendsto (fun n : ℕ => ∑ k ∈ range n,
      max (Real.log (omegaChain k) - Real.log (omegaChain (k + 1))) 0) atTop atTop :=
  acoustic_chain_counterexample

example {M B : ℝ} (hM : 0 < M) (hMB : M < B) :
    (∀ γ u : ℝ, 0 ≤ γ → γ ≤ 1 → 0 ≤ u →
      (mExc M B γ u - M) * (mExc M B γ u - B) - γ * M * B * u / (1 + u) = 0 ∧
      mExc M B γ 0 = M ∧ 0 < mExc M B γ u ∧ mExc M B γ u ≤ M) ∧
    (∀ γ : ℝ, 0 ≤ γ → γ < 1 →
      ∀ u ≥ 0, (1 - γ) * M * B / (M + B) ≤ mExc M B γ u ∧
        Real.log (mExc M B γ 0) - Real.log (mExc M B γ u) ≤
          Real.log (M / ((1 - γ) * M * B / (M + B)))) ∧
    ((∀ u ≥ 0, M * B / ((M + B) * (1 + u)) ≤ mExc M B 1 u ∧
               mExc M B 1 u ≤ M * B / (B * (1 + u))) ∧
      Tendsto (mExc M B 1) atTop (𝓝 0) ∧
      Tendsto (fun u => (mExc M B 1 u + deriv (mExc M B 1) u) / mExc M B 1 u) atTop (𝓝 1) ∧
      Tendsto (fun u => Real.log (mExc M B 1 0) - Real.log (mExc M B 1 u)) atTop atTop) :=
  saturated_two_level_counterexample hM hMB

end SofteningBoundsAudit

section InfraredUpgradesAudit
open Gromov.Physics.YangMills
open YMMassGap YMMassGap.Vacuum YMMassGap.Vacuum.Magnetic YMMassGap.Infrared
open Gromov.Quantum.RigidityFeedback.InfraredUpgrades

example (Ue V : SU2) :
    (∀ a : Fin 3, HasDeriv2 (fun t => SU2.normTrace (Ue * su2ExpAxis a t * V))
      (su2PlaqDeriv a Ue V) (-(1 / 4 : ℝ) * SU2.normTrace (Ue * V))) ∧
    (-(∑ a : Fin 3, deriv (deriv (fun t => SU2.normTrace (Ue * su2ExpAxis a t * V))) 0) =
      (3 / 4 : ℝ) * SU2.normTrace (Ue * V)) :=
  su2_plaq_laplacian_eigen Ue V

example :
    let P_L1 : Fin 3 → ℝ → ℝ := fun a t =>
      SU2.normTrace (su2ExpAxis a t * (1 : SU2) * (su2ExpAxis a t)⁻¹ * (1 : SU2)⁻¹)
    (∀ a : Fin 3, ∀ t : ℝ, P_L1 a t = 1) ∧
    -(∑ a : Fin 3, deriv (deriv (P_L1 a)) 0) = 0 ∧
    -(∑ a : Fin 3, deriv (deriv (P_L1 a)) 0) ≠ (3 / 4 : ℝ) * P_L1 0 0 :=
  su2_virial_fails_L1

example {L A : Type} [Fintype L] [CommRing A] [Algebra ℝ A]
    (C : Core (Axis L) A) (frame : C.Frame) (e : L) {b : ℝ} (hb : 0 ≤ b)
    (W : Fin 4 → A)
    (hlink : ∀ a : Fin 3, C.force (e, a) = b • ∑ p : Fin 4, C.X (e, a) (W p))
    (heigen : ∀ a : Fin 3, ∀ p : Fin 4, C.X (e, a) (C.X (e, a) (W p)) = (-1 / 4 : ℝ) • W p)
    (hW : ∀ p : Fin 4, C.avg (W p) ≤ 1) :
    linkHessSq C e + linkGradSq C e / 2 = (3 / 8 : ℝ) * b * ∑ p : Fin 4, C.avg (W p) ∧
    linkHessSq C e + linkGradSq C e / 2 ≤ (3 / 2 : ℝ) * b ∧
    linkGradSq C e ≤ 3 * b :=
  core_virial_wilson_su2 C frame e hb W hlink heigen hW

example {L : ℕ} (U : Conf L) (e : Edge L) (k : Fin 4) :
    plaqTrace U (incPlaq e k) = SU2.normTrace (U e * staple U e k) :=
  plaqTrace_incPlaq U e k

example {L : ℕ} (hL : 2 ≤ L) (p : Plaq L) :
    plaqE0 p ≠ plaqE1 p ∧ plaqE0 p ≠ plaqE2 p ∧ plaqE0 p ≠ plaqE3 p ∧
    plaqE1 p ≠ plaqE2 p ∧ plaqE1 p ≠ plaqE3 p ∧ plaqE2 p ≠ plaqE3 p :=
  plaqEdges_distinct hL p

example {L : ℕ} (hL : 2 ≤ L) (e : Edge L) :
    Function.Injective (incPlaq e) :=
  incPlaq_injective hL e

example (e : Edge 2) : plaqE2 (incPlaq e 0) = plaqE0 (incPlaq e 1) :=
  coplanar_collides_L2 e

example {L : ℕ} (hL : 3 ≤ L) (e : Edge L) :
    (∀ k : Fin 4, Function.Injective (stapleEdges e k)) ∧
    (∀ k₁ k₂ : Fin 4, k₁ ≠ k₂ → ∀ j₁ j₂ : Fin 3, stapleEdges e k₁ j₁ ≠ stapleEdges e k₂ j₂) :=
  staple_edges_disjoint hL e

example {L : ℕ} [NeZero L] (hL : 2 ≤ L) (p : Plaq L) (U : Conf L) :
    -latLap (fun V => plaqTrace V p) U = 3 * plaqTrace U p :=
  latLap_plaqTrace hL p U

example {L : ℕ} [NeZero L] (hL : 2 ≤ L) (p : Plaq L) (U : Conf L) :
    -latLap (fun V => 4 * plaqTrace V p ^ 2 - 1) U = 8 * (4 * plaqTrace U p ^ 2 - 1) :=
  latLap_plaqTrace_sq hL p U

example {L : ℕ} [NeZero L] (hL : 3 ≤ L) (e : Edge L)
    {k₁ k₂ : Fin 4} (hk : k₁ ≠ k₂) (U : Conf L) :
    -latLap (fun V => mergedTrace V e k₁ k₂) U = (9 / 2 : ℝ) * mergedTrace U e k₁ k₂ :=
  latLap_mergedTrace hL e hk U

example {L : ℕ} [NeZero L] (hL : 3 ≤ L) (e : Edge L)
    {k₁ k₂ : Fin 4} (hk : k₁ ≠ k₂) (U : Conf L) :
    -latLap (fun V => plaqTrace V (incPlaq e k₁) * plaqTrace V (incPlaq e k₂)) U =
      (13 / 2 : ℝ) * (plaqTrace U (incPlaq e k₁) * plaqTrace U (incPlaq e k₂)) -
      (1 / 2 : ℝ) * mergedTrace U e k₁ k₂ :=
  latLap_plaqProd_eigen hL e hk U

example {L : ℕ} [NeZero L] (hL : 3 ≤ L) (U : Conf L) :
    -latLap ell1 U = ∑ p : Plaq L, plaqTrace U p ∧
    -latLap ell2 U = latGradInner ell1 ell1 U - ((L : ℝ) ^ 3 / 4) ∧
    -2 * (ell1 U - ell1 (L := L) (fun _ => 1)) = (2 / 3 : ℝ) * ∑ p : Plaq L, (1 - plaqTrace U p) :=
  su2_lattice_strong_coupling_pde hL U

example {L : ℕ} [NeZero L] (hL : 3 ≤ L) :
    Tendsto (fun α : ℝ =>
      -2 * (ell2 (constNonAbConf L α) - ell2 (L := L) (fun _ => 1)) /
        ∑ p : Plaq L, (1 - plaqTrace (constNonAbConf L α) p))
      (𝓝[>] (0 : ℝ)) (𝓝 (73 / 702 : ℝ)) :=
  su2_lattice_nonabelian_const_b2_limit hL

example {L : ℕ} [NeZero L] (hL : 3 ≤ L) (m : ℤ)
    (hnonzero : Real.sin (Real.pi * m / L) ≠ 0) :
    Tendsto (fun ε : ℝ =>
      -2 * (ell2 (abelPlaneWave L m ε) - ell2 (L := L) (fun _ => 1)) /
        ∑ p : Plaq L, (1 - plaqTrace (abelPlaneWave L m ε) p))
      (𝓝[>] (0 : ℝ)) (𝓝 ((73 / 702 : ℝ) - (16 / 351 : ℝ) * (1 - Real.cos (2 * Real.pi * m / L)))) :=
  su2_lattice_plane_wave_b2_limit hL m hnonzero

example {α L : ℝ} (hL : 0 < L) (hα : 2 * Real.pi / L < α) (s x : ℝ) :
    let k : ℝ := 2 * Real.pi / L
    let U : SU2 := gribovFiniteU k s x
    let dU : Fin 4 → ℝ := gribovFiniteUDeriv k s x
    let A1 : Fin 4 → ℝ := ![0, α / 2, 0, 0]
    let A2 : Fin 4 → ℝ := ![0, 0, α / 2, 0]
    let J1 : Fin 4 → ℝ := SU2.qmul (SU2.qconj U.1) (fun i => dU i + SU2.qmul A1 U.1 i)
    let J2 : Fin 4 → ℝ := SU2.qmul (SU2.qconj U.1) (SU2.qmul A2 U.1)
    gribovFiniteU k s (x + L) = gribovFiniteU k s x ∧
    (∀ i : Fin 4, HasDerivAt (fun t => (gribovFiniteU k s t).1 i) (dU i) x) ∧
    J1 0 = 0 ∧ J2 0 = 0 ∧
    4 * (J1 1 ^ 2 + J1 2 ^ 2 + J1 3 ^ 2) = α ^ 2 + 4 * k * (k - α) * Real.sin (s / 2) ^ 2 ∧
    4 * (J2 1 ^ 2 + J2 2 ^ 2 + J2 3 ^ 2) = α ^ 2 ∧
    (Real.sin (s / 2) ≠ 0 →
      4 * (J1 1 ^ 2 + J1 2 ^ 2 + J1 3 ^ 2) + 4 * (J2 1 ^ 2 + J2 2 ^ 2 + J2 3 ^ 2) < 2 * α ^ 2) :=
  cornwall_exact_finite_gribov_drop hL hα s x

example (μ : Measure SU2) [IsProbabilityMeasure μ]
    [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
    (h4 : ∀ i j : Fin 4, Integrable (fun g : SU2 => g.1 i ^ 2 * g.1 j ^ 2) μ)
    (hodd : ∀ i j : Fin 4, Integrable (fun g : SU2 => g.1 i ^ 3 * g.1 j) μ) :
    (∫ g : SU2, (g.1 0) ^ 4 ∂μ = 1 / 8) ∧
    (∀ m : Fin 3, ∫ g : SU2, g.1 0 ^ 2 * g.1 m.succ ^ 2 ∂μ = 1 / 24) :=
  su2_haar_quartic_moments μ h4 hodd

example (μ : Measure SU2) [IsProbabilityMeasure μ]
    [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
    (h4 : ∀ i j : Fin 4, Integrable (fun g : SU2 => g.1 i ^ 2 * g.1 j ^ 2) μ)
    (hodd : ∀ i j : Fin 4, Integrable (fun g : SU2 => g.1 i ^ 3 * g.1 j) μ)
    (A : SU2) :
    ∫ g : SU2, (SU2.normTrace (g * A)) ^ 4 ∂μ = 1 / 8 :=
  su2_haar_integral_normTrace_fourth μ h4 hodd A

example (μ : Measure SU2) [IsProbabilityMeasure μ]
    [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
    (hc : ∀ i : Fin 4, Integrable (fun g : SU2 => (g.1 i) ^ 2) μ)
    (hcross : ∀ i j : Fin 4, Integrable (fun g : SU2 => g.1 i * g.1 j) μ)
    (hquart : ∀ i j k l : Fin 4, Integrable (fun g : SU2 => g.1 i * g.1 j * g.1 k * g.1 l) μ)
    (hpoly : ∀ (A B : SU2) (p q : ℕ), Integrable (fun g : SU2 =>
      SU2.normTrace (g * A) ^ p * SU2.normTrace (g⁻¹ * B) ^ q) μ)
    (U0 U1 U2 U3 : SU2) :
    (∫ g0, ∫ g1, ∫ g2, ∫ g3, plaqGNLS U0 U1 U2 U3 g0 g1 g2 g3 ∂μ ∂μ ∂μ ∂μ = 0) ∧
    (∫ g0, ∫ g1, ∫ g2, ∫ g3, (plaqGNLS U0 U1 U2 U3 g0 g1 g2 g3) ^ 2 ∂μ ∂μ ∂μ ∂μ = 1) ∧
    (∫ g0, ∫ g1, ∫ g2, ∫ g3, (plaqGNLS U0 U1 U2 U3 g0 g1 g2 g3) ^ 3 ∂μ ∂μ ∂μ ∂μ = 0) ∧
    (∫ g0, ∫ g1, ∫ g2, ∫ g3, (plaqGNLS U0 U1 U2 U3 g0 g1 g2 g3) ^ 4 ∂μ ∂μ ∂μ ∂μ =
      11 / 4 + (3 / 8 : ℝ) * SU2.normTrace (U0 * U1 * U2 * U3)) :=
  su2_haar_plaquette_complete_screening μ hc hcross hquart hpoly U0 U1 U2 U3

example {Z M β0 Λ : ℝ} (hΛ : 0 < Λ) (a_idx : Fin 3) (α : ℝ) :
    Tendsto (fun a : ℝ => (1 - SU2.normTrace (su2ExpAxis a_idx (a * α))) / a ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (α ^ 2 / 8)) ∧
    (∀ g0 a : ℝ, g0 ≠ 0 →
      ((8 * Z * M * a / g0 ^ 2) * (a ^ 2 * (α ^ 2 / 8)) = (Z * M / g0 ^ 2) * a ^ 3 * α ^ 2)) ∧
    Tendsto (fun a : ℝ => 8 * Z * M * β0 * (a * Real.log (1 / (a * Λ))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  cornwall_bare_coupling_factor_eight hΛ a_idx α

end InfraredUpgradesAudit

end StatementAudit
