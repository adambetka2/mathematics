module

public import MassGap.ThermalBridge.Wilson

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

open Real MeasureTheory Set Filter Topology
open scoped BigOperators Classical
open Gromov.Quantum.ThermalScale

namespace YMMassGap.VolumeGap

def piEquiv {E₁ E₂ : Type*} (σ : E₁ ≃ E₂) : (E₂ → SU2) ≃ᵐ (E₁ → SU2) where
  toFun U e := U (σ e)
  invFun U e := U (σ.symm e)
  left_inv U := by funext e; simp
  right_inv U := by funext e; simp
  measurable_toFun := measurable_pi_iff.mpr fun e => measurable_pi_apply (σ e)
  measurable_invFun := measurable_pi_iff.mpr fun e => measurable_pi_apply (σ.symm e)

lemma measurePreserving_piHaar_equiv {E₁ E₂ : Type*} [Fintype E₁] [Fintype E₂] (σ : E₁ ≃ E₂) :
    MeasurePreserving (piEquiv σ) (piHaar E₂) (piHaar E₁) := by
  refine ⟨(piEquiv σ).measurable, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (piEquiv σ).measurable (MeasurableSet.univ_pi hs)]
  have hpre : (piEquiv σ) ⁻¹' Set.univ.pi s = Set.univ.pi (fun e₂ => s (σ.symm e₂)) := by
    ext U
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, piEquiv,
      MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    constructor
    · intro h e₂; simpa using h (σ.symm e₂)
    · intro h e₁; simpa using h (σ e₁)
  rw [hpre, piHaar, Measure.pi_pi]
  exact σ.symm.prod_comp (fun e₁ => su2Haar (s e₁))

abbrev SiteRect (a b c t : ℕ) : Type := Fin a × Fin b × Fin c × Fin t

abbrev LinkRect (a b c t : ℕ) : Type := SiteRect a b c t × Fin 4

abbrev ConfigRect (a b c t : ℕ) : Type := LinkRect a b c t → SU2

def stepSiteRect {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (x : SiteRect a b c t) (μ : Fin 4) : SiteRect a b c t :=
  match μ with
  | 0 => (finSuccMod x.1, x.2.1, x.2.2.1, x.2.2.2)
  | 1 => (x.1, finSuccMod x.2.1, x.2.2.1, x.2.2.2)
  | 2 => (x.1, x.2.1, finSuccMod x.2.2.1, x.2.2.2)
  | 3 => (x.1, x.2.1, x.2.2.1, finSuccMod x.2.2.2)

def plaquetteHolRect {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (U : ConfigRect a b c t) (x : SiteRect a b c t) (μ ν : Fin 4) : SU2 :=
  U (x, μ) * U (stepSiteRect x μ, ν) * (U (stepSiteRect x ν, μ))⁻¹ * (U (x, ν))⁻¹

lemma plaquetteHolRect_inv {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (U : ConfigRect a b c t) (x : SiteRect a b c t) (μ ν : Fin 4) :
    (plaquetteHolRect U x μ ν)⁻¹ = plaquetteHolRect U x ν μ := by
  unfold plaquetteHolRect
  group

lemma normTrace_inv_su2 (g : SU2) : SU2.normTrace g⁻¹ = SU2.normTrace g := rfl

lemma normTrace_plaquetteHolRect_swap {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (U : ConfigRect a b c t) (x : SiteRect a b c t) (μ ν : Fin 4) :
    SU2.normTrace (plaquetteHolRect U x ν μ) = SU2.normTrace (plaquetteHolRect U x μ ν) := by
  rw [← plaquetteHolRect_inv, normTrace_inv_su2]

def wilsonActionRect {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (β : ℝ) (U : ConfigRect a b c t) : ℝ :=
  β * ∑ x : SiteRect a b c t, ∑ p ∈ plaqPairs4, SU2.normTrace (plaquetteHolRect U x p.1 p.2)

def configHaarRect (a b c t : ℕ) : Measure (ConfigRect a b c t) :=
  piHaar (LinkRect a b c t)

instance configHaarRect_isProbabilityMeasure (a b c t : ℕ) :
    IsProbabilityMeasure (configHaarRect a b c t) :=
  piHaar_isProbabilityMeasure (LinkRect a b c t)

def wilsonWeightRect {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (β : ℝ) (U : ConfigRect a b c t) : ℝ :=
  Real.exp (wilsonActionRect β U)

def wilsonPartitionRect (a b c t : ℕ) [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (β : ℝ) : ℝ :=
  ∫ U, wilsonWeightRect β U ∂configHaarRect a b c t

def wilsonExpectRect (a b c t : ℕ) [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (β : ℝ) (F : ConfigRect a b c t → ℝ) : ℝ :=
  (wilsonPartitionRect a b c t β)⁻¹ * ∫ U, F U * wilsonWeightRect β U ∂configHaarRect a b c t

theorem wilsonPartitionRect_eq_wilsonPartition4 (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ) :
    wilsonPartitionRect L L L T β = wilsonPartition4 L T β := rfl

theorem wilsonExpectRect_eq_wilsonExpect4 (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ)
    (F : Config4 L T → ℝ) :
    wilsonExpectRect L L L T β F = wilsonExpect4 L T β F := rfl

lemma continuous_plaquetteHolRect {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (x : SiteRect a b c t) (μ ν : Fin 4) :
    Continuous (fun U : ConfigRect a b c t => plaquetteHolRect U x μ ν) := by
  unfold plaquetteHolRect
  exact (((continuous_apply (x, μ)).mul (continuous_apply (stepSiteRect x μ, ν))).mul
    (continuous_apply (stepSiteRect x ν, μ)).inv).mul (continuous_apply (x, ν)).inv

lemma continuous_wilsonActionRect {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (β : ℝ) : Continuous (wilsonActionRect (a := a) (b := b) (c := c) (t := t) β) := by
  unfold wilsonActionRect
  refine continuous_const.mul (continuous_finsetSum _ fun x _ => ?_)
  refine continuous_finsetSum _ fun p _ => ?_
  exact SU2.continuous_normTrace.comp (continuous_plaquetteHolRect x p.1 p.2)

lemma wilsonActionRect_abs_le {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (β : ℝ) (U : ConfigRect a b c t) :
    |wilsonActionRect β U| ≤ |β| * ((Fintype.card (SiteRect a b c t) * plaqPairs4.card : ℕ) : ℝ) := by
  unfold wilsonActionRect
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
  calc
    |∑ x : SiteRect a b c t, ∑ p ∈ plaqPairs4, SU2.normTrace (plaquetteHolRect U x p.1 p.2)|
        ≤ ∑ x : SiteRect a b c t, |∑ p ∈ plaqPairs4, SU2.normTrace (plaquetteHolRect U x p.1 p.2)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : SiteRect a b c t, ∑ _p ∈ plaqPairs4, (1 : ℝ) := by
          refine Finset.sum_le_sum fun x _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
          exact Finset.sum_le_sum fun p _ => SU2.abs_normTrace_le_one _
    _ = ((Fintype.card (SiteRect a b c t) * plaqPairs4.card : ℕ) : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]

theorem wilsonPartitionRect_pos (a b c t : ℕ) [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (β : ℝ) : 0 < wilsonPartitionRect a b c t β := by
  unfold wilsonPartitionRect wilsonWeightRect
  set M : ℝ := |β| * ((Fintype.card (SiteRect a b c t) * plaqPairs4.card : ℕ) : ℝ)
  have hlow : ∀ U : ConfigRect a b c t, Real.exp (-M) ≤ Real.exp (wilsonActionRect β U) := fun U =>
    Real.exp_le_exp.mpr (neg_le_of_abs_le (wilsonActionRect_abs_le β U))
  have hint : Integrable (fun U : ConfigRect a b c t => Real.exp (wilsonActionRect β U))
      (configHaarRect a b c t) :=
    ci (Real.continuous_exp.comp (continuous_wilsonActionRect β))
  have hmono : ∫ _U : ConfigRect a b c t, Real.exp (-M) ∂configHaarRect a b c t ≤
      ∫ U : ConfigRect a b c t, Real.exp (wilsonActionRect β U) ∂configHaarRect a b c t :=
    integral_mono (integrable_const _) hint hlow
  simp only [integral_const, probReal_univ, one_smul] at hmono
  linarith [Real.exp_pos (-M)]

@[simp]
theorem wilsonPartitionRect_zero (a b c t : ℕ) [NeZero a] [NeZero b] [NeZero c] [NeZero t] :
    wilsonPartitionRect a b c t 0 = 1 := by
  simp [wilsonPartitionRect, wilsonWeightRect, wilsonActionRect]

private def swap03Dir : Fin 4 ≃ Fin 4 := Equiv.swap (0 : Fin 4) 3
private def swap13Dir : Fin 4 ≃ Fin 4 := Equiv.swap (1 : Fin 4) 3
private def swap23Dir : Fin 4 ≃ Fin 4 := Equiv.swap (2 : Fin 4) 3

private def swap03Site (a b c t : ℕ) : SiteRect a b c t ≃ SiteRect t b c a where
  toFun x := (x.2.2.2, x.2.1, x.2.2.1, x.1)
  invFun y := (y.2.2.2, y.2.1, y.2.2.1, y.1)
  left_inv _ := rfl
  right_inv _ := rfl

private def swap13Site (a b c t : ℕ) : SiteRect a b c t ≃ SiteRect a t c b where
  toFun x := (x.1, x.2.2.2, x.2.2.1, x.2.1)
  invFun y := (y.1, y.2.2.2, y.2.2.1, y.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

private def swap23Site (a b c t : ℕ) : SiteRect a b c t ≃ SiteRect a b t c where
  toFun x := (x.1, x.2.1, x.2.2.2, x.2.2.1)
  invFun y := (y.1, y.2.1, y.2.2.2, y.2.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma stepSiteRect_swap03 {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (x : SiteRect a b c t) (μ : Fin 4) :
    stepSiteRect (swap03Site a b c t x) (swap03Dir μ) = swap03Site a b c t (stepSiteRect x μ) := by
  rcases x with ⟨x0, x1, x2, x3⟩
  fin_cases μ <;> rfl

private lemma stepSiteRect_swap13 {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (x : SiteRect a b c t) (μ : Fin 4) :
    stepSiteRect (swap13Site a b c t x) (swap13Dir μ) = swap13Site a b c t (stepSiteRect x μ) := by
  rcases x with ⟨x0, x1, x2, x3⟩
  fin_cases μ <;> rfl

private lemma stepSiteRect_swap23 {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (x : SiteRect a b c t) (μ : Fin 4) :
    stepSiteRect (swap23Site a b c t x) (swap23Dir μ) = swap23Site a b c t (stepSiteRect x μ) := by
  rcases x with ⟨x0, x1, x2, x3⟩
  fin_cases μ <;> rfl

private lemma sum_plaqPairs4_perm (τ : Fin 4 ≃ Fin 4) (f : Fin 4 → Fin 4 → ℝ)
    (hsym : ∀ μ ν, f ν μ = f μ ν) :
    ∑ p ∈ plaqPairs4, f (τ p.1) (τ p.2) = ∑ p ∈ plaqPairs4, f p.1 p.2 := by
  have hcard : ∀ (g : Fin 4 → Fin 4 → ℝ), (∀ μ ν, g ν μ = g μ ν) →
      2 * (∑ p ∈ plaqPairs4, g p.1 p.2) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 ≠ p.2), g p.1 p.2 := by
    intro g hg
    have hsplit : Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 ≠ p.2) =
        plaqPairs4 ∪ Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.2 < p.1) := by
      ext ⟨μ, ν⟩
      simp only [plaqPairs4, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      exact ne_iff_lt_or_gt
    have hdisj : Disjoint plaqPairs4 (Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.2 < p.1)) := by
      unfold plaqPairs4
      rw [Finset.disjoint_filter]
      intro p _ h1 h2
      exact lt_asymm h1 h2
    rw [hsplit, Finset.sum_union hdisj]
    have hrev : ∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.2 < p.1), g p.1 p.2 =
        ∑ p ∈ plaqPairs4, g p.1 p.2 := by
      refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
      · intro p hp
        simp only [plaqPairs4, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
      · intro _ _ _ _ h; exact Prod.swap_injective h
      · intro p hp
        refine ⟨p.swap, ?_, Prod.swap_swap p⟩
        simp only [Finset.mem_coe, plaqPairs4, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
      · intro p _; exact (hg p.1 p.2).symm
    rw [hrev]; ring
  have h1 := hcard (fun μ ν => f (τ μ) (τ ν)) (fun μ ν => hsym (τ μ) (τ ν))
  have h2 := hcard f hsym
  have heq : ∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 ≠ p.2), f (τ p.1) (τ p.2) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 ≠ p.2), f p.1 p.2 := by
    refine Finset.sum_nbij (fun p => (τ p.1, τ p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact fun h => hp (τ.injective h)
    · intro p₁ _ p₂ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (τ.injective h.1) (τ.injective h.2)
    · intro q hq
      refine ⟨(τ.symm q.1, τ.symm q.2), ?_, by simp⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact fun h => hq (τ.symm.injective h)
    · intro _ _; rfl
  linarith

private theorem wilsonPartitionRect_perm_aux
    {a₁ b₁ c₁ t₁ a₂ b₂ c₂ t₂ : ℕ}
    [NeZero a₁] [NeZero b₁] [NeZero c₁] [NeZero t₁]
    [NeZero a₂] [NeZero b₂] [NeZero c₂] [NeZero t₂]
    (σS : SiteRect a₁ b₁ c₁ t₁ ≃ SiteRect a₂ b₂ c₂ t₂)
    (σD : Fin 4 ≃ Fin 4)
    (hstep : ∀ x μ, stepSiteRect (σS x) (σD μ) = σS (stepSiteRect x μ))
    (β : ℝ) :
    wilsonPartitionRect a₁ b₁ c₁ t₁ β = wilsonPartitionRect a₂ b₂ c₂ t₂ β := by
  let σL : LinkRect a₁ b₁ c₁ t₁ ≃ LinkRect a₂ b₂ c₂ t₂ := σS.prodCongr σD
  have hmp : MeasurePreserving (piEquiv σL) (configHaarRect a₂ b₂ c₂ t₂) (configHaarRect a₁ b₁ c₁ t₁) :=
    measurePreserving_piHaar_equiv σL
  unfold wilsonPartitionRect wilsonWeightRect
  rw [← hmp.integral_comp' (fun U => Real.exp (wilsonActionRect β U))]
  congr 1; funext U; congr 1
  unfold wilsonActionRect
  congr 1
  have hplaq : ∀ (x : SiteRect a₁ b₁ c₁ t₁) (μ ν : Fin 4),
      plaquetteHolRect (piEquiv σL U) x μ ν = plaquetteHolRect U (σS x) (σD μ) (σD ν) := by
    intro x μ ν
    simp only [plaquetteHolRect, piEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, σL,
      Equiv.prodCongr_apply, Prod.map_apply, hstep]
  simp_rw [hplaq]
  have hinner : ∀ x : SiteRect a₁ b₁ c₁ t₁,
      ∑ p ∈ plaqPairs4, SU2.normTrace (plaquetteHolRect U (σS x) (σD p.1) (σD p.2)) =
        ∑ p ∈ plaqPairs4, SU2.normTrace (plaquetteHolRect U (σS x) p.1 p.2) :=
    fun x => sum_plaqPairs4_perm σD (fun μ ν => SU2.normTrace (plaquetteHolRect U (σS x) μ ν))
      (fun μ ν => normTrace_plaquetteHolRect_swap U (σS x) μ ν)
  simp_rw [hinner]
  exact σS.sum_comp (fun y => ∑ p ∈ plaqPairs4, SU2.normTrace (plaquetteHolRect U y p.1 p.2))

theorem wilsonPartitionRect_swap03 (a b c t : ℕ) [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (β : ℝ) : wilsonPartitionRect a b c t β = wilsonPartitionRect t b c a β :=
  wilsonPartitionRect_perm_aux (swap03Site a b c t) swap03Dir stepSiteRect_swap03 β

theorem wilsonPartitionRect_swap13 (a b c t : ℕ) [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (β : ℝ) : wilsonPartitionRect a b c t β = wilsonPartitionRect a t c b β :=
  wilsonPartitionRect_perm_aux (swap13Site a b c t) swap13Dir stepSiteRect_swap13 β

theorem wilsonPartitionRect_swap23 (a b c t : ℕ) [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (β : ℝ) : wilsonPartitionRect a b c t β = wilsonPartitionRect a b t c β :=
  wilsonPartitionRect_perm_aux (swap23Site a b c t) swap23Dir stepSiteRect_swap23 β

def wilsonLogRect (k : ℕ) (β : ℝ) : ThermalBridge.Table :=
  fun a b c t =>
    if h : NeZero (k * a) ∧ NeZero (k * b) ∧ NeZero (k * c) ∧ NeZero (k * t) then
      haveI := h.1; haveI := h.2.1; haveI := h.2.2.1; haveI := h.2.2.2
      Real.log (wilsonPartitionRect (k * a) (k * b) (k * c) (k * t) β)
    else 0

lemma wilsonLogRect_apply {k a b c t : ℕ} (hk : 0 < k)
    [NeZero a] [NeZero b] [NeZero c] [NeZero t] (β : ℝ) :
    haveI : NeZero (k * a) := ⟨Nat.mul_ne_zero hk.ne' (NeZero.ne a)⟩
    haveI : NeZero (k * b) := ⟨Nat.mul_ne_zero hk.ne' (NeZero.ne b)⟩
    haveI : NeZero (k * c) := ⟨Nat.mul_ne_zero hk.ne' (NeZero.ne c)⟩
    haveI : NeZero (k * t) := ⟨Nat.mul_ne_zero hk.ne' (NeZero.ne t)⟩
    wilsonLogRect k β a b c t = Real.log (wilsonPartitionRect (k * a) (k * b) (k * c) (k * t) β) := by
  have h1 : NeZero (k * a) := ⟨Nat.mul_ne_zero hk.ne' (NeZero.ne a)⟩
  have h2 : NeZero (k * b) := ⟨Nat.mul_ne_zero hk.ne' (NeZero.ne b)⟩
  have h3 : NeZero (k * c) := ⟨Nat.mul_ne_zero hk.ne' (NeZero.ne c)⟩
  have h4 : NeZero (k * t) := ⟨Nat.mul_ne_zero hk.ne' (NeZero.ne t)⟩
  unfold wilsonLogRect
  rw [dite_eq_left ⟨h1, h2, h3, h4⟩]

theorem wilsonLogRect_matches (k : ℕ) (hk : 0 < k) (β : ℝ) :
    ThermalBridge.Wilson.Matches (wilsonLogRect k β) k β := by
  refine ⟨hk, 0, fun t ht => ?_⟩
  have : NeZero t := ⟨by omega⟩
  have hkt : NeZero (k * t) := ⟨Nat.mul_ne_zero hk.ne' (NeZero.ne t)⟩
  simp only [ThermalBridge.cube, wilsonLogRect_apply hk β, ThermalBridge.Wilson.free,
    dite_eq_left hkt, zero_mul, add_zero, wilsonPartitionRect_eq_wilsonPartition4]

theorem wilsonLogRect_axes (k : ℕ) (hk : 0 < k) (β : ℝ)
    (a b c t : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) (ht : 3 ≤ t) :
    wilsonLogRect k β a b c t = wilsonLogRect k β t b c a ∧
    wilsonLogRect k β a b c t = wilsonLogRect k β a t c b ∧
    wilsonLogRect k β a b c t = wilsonLogRect k β a b t c := by
  have : NeZero a := ⟨by omega⟩
  have : NeZero b := ⟨by omega⟩
  have : NeZero c := ⟨by omega⟩
  have : NeZero t := ⟨by omega⟩
  have : NeZero (k * a) := ⟨Nat.mul_ne_zero hk.ne' (NeZero.ne a)⟩
  have : NeZero (k * b) := ⟨Nat.mul_ne_zero hk.ne' (NeZero.ne b)⟩
  have : NeZero (k * c) := ⟨Nat.mul_ne_zero hk.ne' (NeZero.ne c)⟩
  have : NeZero (k * t) := ⟨Nat.mul_ne_zero hk.ne' (NeZero.ne t)⟩
  rw [wilsonLogRect_apply hk, wilsonLogRect_apply hk, wilsonLogRect_apply hk, wilsonLogRect_apply hk]
  exact ⟨congrArg Real.log (wilsonPartitionRect_swap03 _ _ _ _ β),
    congrArg Real.log (wilsonPartitionRect_swap13 _ _ _ _ β),
    congrArg Real.log (wilsonPartitionRect_swap23 _ _ _ _ β)⟩

def meanRect (a b c t : ℕ) (β : ℝ) : ℝ :=
  if h : NeZero a ∧ NeZero b ∧ NeZero c ∧ NeZero t then
    have := h.1; have := h.2.1; have := h.2.2.1; have := h.2.2.2
    wilsonExpectRect a b c t β (wilsonActionRect 1) / (6 * (a : ℝ) * (b : ℝ) * (c : ℝ) * (t : ℝ))
  else 0

lemma wilsonWeightRect_eq {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (β : ℝ) (U : ConfigRect a b c t) :
    wilsonWeightRect β U = Real.exp (β * wilsonActionRect 1 U) := by
  simp only [wilsonWeightRect, wilsonActionRect, one_mul]

theorem log_wilsonPartitionRect_deriv (a b c t : ℕ) [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (β : ℝ) :
    HasDerivAt (fun x => Real.log (wilsonPartitionRect a b c t x))
      (wilsonExpectRect a b c t β (wilsonActionRect 1)) β := by
  let S : ConfigRect a b c t → ℝ := wilsonActionRect 1
  let F (z : ℝ) (U : ConfigRect a b c t) := Real.exp (z * S U)
  let G (z : ℝ) (U : ConfigRect a b c t) := S U * F z U
  have hc : Continuous S := continuous_wilsonActionRect 1
  have hf (x : ℝ) : Continuous (F x) := (continuous_const.mul hc).rexp
  let M := |β| + 1
  let B (U : ConfigRect a b c t) := |S U| * Real.exp (M * |S U|)
  have he : ∀ᵐ U ∂configHaarRect a b c t, ∀ x ∈ {x : ℝ | |x| < M}, ‖G x U‖ ≤ B U := by
    filter_upwards with U
    intro x hx
    unfold G F B
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (le_of_lt hx) (abs_nonneg _)))) (abs_nonneg _)
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := configHaarRect a b c t) (F := F) (F' := G)
    (show {x : ℝ | |x| < M} ∈ 𝓝 β from
      (isOpen_lt continuous_abs continuous_const).mem_nhds (show |β| < |β| + 1 by linarith))
    (Eventually.of_forall fun x => (hf x).aestronglyMeasurable)
    (ci (hf β)) (hc.mul (hf β)).aestronglyMeasurable (bound := B) he
    (ci (hc.abs.mul ((continuous_const.mul hc.abs).rexp))) (Eventually.of_forall fun U x _ => by
      simpa only [G, F, one_mul, mul_comm] using ((hasDerivAt_id' x).mul_const (S U)).exp)
  unfold wilsonExpectRect wilsonPartitionRect
  have hh := hi.2.log (show (∫ U, F β U ∂configHaarRect a b c t) ≠ 0 by
    simpa only [wilsonPartitionRect, wilsonWeightRect_eq, F, S] using
      (wilsonPartitionRect_pos a b c t β).ne')
  simp only [wilsonWeightRect_eq]
  simpa only [G, F, S, div_eq_inv_mul] using hh

theorem wilsonExpectRect_action_cont (a b c t : ℕ) [NeZero a] [NeZero b] [NeZero c] [NeZero t] :
    Continuous (fun x => wilsonExpectRect a b c t x (wilsonActionRect 1)) := by
  have hc : Continuous (fun p : ℝ × ConfigRect a b c t => wilsonWeightRect p.1 p.2) := by
    simp only [wilsonWeightRect_eq]
    exact (continuous_fst.mul ((continuous_wilsonActionRect 1).comp continuous_snd)).rexp
  exact ((cp hc).inv₀ (fun x => (wilsonPartitionRect_pos a b c t x).ne')).mul
    (cp (((continuous_wilsonActionRect 1).comp continuous_snd).mul hc))

theorem meanRect_cont (a b c t : ℕ) : Continuous (meanRect a b c t) := by
  unfold meanRect
  by_cases h : NeZero a ∧ NeZero b ∧ NeZero c ∧ NeZero t
  · have := h.1; have := h.2.1; have := h.2.2.1; have := h.2.2.2
    simp only [dite_eq_left h]
    exact (wilsonExpectRect_action_cont a b c t).div_const _
  · simp only [dite_eq_right h]
    exact continuous_const

def rectDefect (t : ℕ) (b : ℝ) : ℝ :=
  ThermalBridge.defect (wilsonLogRect 1 b) t

lemma rectDefect_eq {t : ℕ} [NeZero t] (b : ℝ) :
    have : NeZero (3 * t) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne t)⟩
    have : NeZero (2 * t) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne t)⟩
    rectDefect t b =
      2 * Real.log (wilsonPartitionRect (3 * t) (3 * t) (3 * t) t b) -
        Real.log (wilsonPartitionRect (3 * t) (3 * t) (3 * t) (2 * t) b) := by
  have h3t : NeZero (3 * t) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne t)⟩
  have h2t : NeZero (2 * t) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne t)⟩
  unfold rectDefect ThermalBridge.defect
  rw [wilsonLogRect_apply (k := 1) (by decide), wilsonLogRect_apply (k := 1) (by decide)]
  simp only [one_mul]

@[simp]
theorem rectDefect_zero (t : ℕ) : rectDefect t 0 = 0 := by
  by_cases ht : NeZero t
  · have := ht
    have : NeZero (3 * t) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne t)⟩
    have : NeZero (2 * t) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne t)⟩
    rw [rectDefect_eq, wilsonPartitionRect_zero, wilsonPartitionRect_zero, Real.log_one]
    ring
  · have ht0 : t = 0 := by
      by_contra hne; exact ht ⟨hne⟩
    subst ht0
    simp [rectDefect, ThermalBridge.defect, wilsonLogRect]

theorem rectDefect_deriv (t : ℕ) [NeZero t] (b : ℝ) :
    HasDerivAt (rectDefect t)
      (324 * (t : ℝ) ^ 4 * (meanRect (3 * t) (3 * t) (3 * t) t b -
        meanRect (3 * t) (3 * t) (3 * t) (2 * t) b)) b := by
  have h3t : NeZero (3 * t) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne t)⟩
  have h2t : NeZero (2 * t) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne t)⟩
  have hfun : rectDefect t = fun x =>
      2 * Real.log (wilsonPartitionRect (3 * t) (3 * t) (3 * t) t x) -
        Real.log (wilsonPartitionRect (3 * t) (3 * t) (3 * t) (2 * t) x) :=
    funext fun x => rectDefect_eq x
  rw [hfun]
  have hd1 := (log_wilsonPartitionRect_deriv (3 * t) (3 * t) (3 * t) t b).const_mul 2
  have hd2 := log_wilsonPartitionRect_deriv (3 * t) (3 * t) (3 * t) (2 * t) b
  convert hd1.sub hd2 using 1
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast NeZero.pos t
  have hcond1 : NeZero (3 * t) ∧ NeZero (3 * t) ∧ NeZero (3 * t) ∧ NeZero t :=
    ⟨h3t, h3t, h3t, inferInstance⟩
  have hcond2 : NeZero (3 * t) ∧ NeZero (3 * t) ∧ NeZero (3 * t) ∧ NeZero (2 * t) :=
    ⟨h3t, h3t, h3t, h2t⟩
  simp only [meanRect, dite_eq_left hcond1, dite_eq_left hcond2]
  push_cast
  field_simp [ht_pos.ne']
  ring

theorem rectDefect_identity (t : ℕ) [NeZero t] (b : ℝ) :
    324 * (t : ℝ) ^ 4 * (∫ x in (0 : ℝ)..b,
      meanRect (3 * t) (3 * t) (3 * t) t x - meanRect (3 * t) (3 * t) (3 * t) (2 * t) x) =
      rectDefect t b := by
  have hc : Continuous (fun x => 324 * (t : ℝ) ^ 4 *
      (meanRect (3 * t) (3 * t) (3 * t) t x - meanRect (3 * t) (3 * t) (3 * t) (2 * t) x)) :=
    continuous_const.mul ((meanRect_cont _ _ _ _).sub (meanRect_cont _ _ _ _))
  rw [← intervalIntegral.integral_const_mul]
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => rectDefect_deriv t x)
    (hc.intervalIntegrable 0 b)
  simpa only [rectDefect_zero, sub_zero] using hi

end YMMassGap.VolumeGap
end
