module

public import MassGap.ClayTrack.PolymerCluster
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

open scoped Classical
open Set Real Topology Filter Metric Finset BigOperators
open YMMassGap.ClayTrack

namespace YMMassGap.MultiscalePolymer

section SitePinning

variable {V Γ : Type*} [DecidableEq V] [DecidableEq Γ]

def overlap (supp : Γ → Finset V) (γ₁ γ₂ : Γ) : Prop :=
  (supp γ₁ ∩ supp γ₂).Nonempty

omit [DecidableEq Γ] in
lemma overlap_symm (supp : Γ → Finset V) {γ₁ γ₂ : Γ}
    (h : overlap supp γ₁ γ₂) : overlap supp γ₂ γ₁ := by
  simpa [overlap, Finset.inter_comm] using h

omit [DecidableEq Γ] in
lemma disjoint_not_overlap {supp : Γ → Finset V} {γ₁ γ₂ : Γ}
    (h : Disjoint (supp γ₁) (supp γ₂)) : ¬ overlap supp γ₁ γ₂ := by
  rintro ⟨y, hy⟩
  exact Finset.disjoint_left.mp h (Finset.mem_inter.mp hy).1 (Finset.mem_inter.mp hy).2

def avoid (supp : Γ → Finset V) (Λ : Finset Γ) (A : Finset V) : Finset Γ :=
  Λ.filter fun γ => Disjoint (supp γ) A

def inside (supp : Γ → Finset V) (Λ : Finset Γ) (A : Finset V) : Finset Γ :=
  Λ.filter fun γ => supp γ ⊆ A

omit [DecidableEq Γ] in
lemma avoid_subset (supp : Γ → Finset V) (Λ : Finset Γ) (A : Finset V) :
    avoid supp Λ A ⊆ Λ :=
  Finset.filter_subset _ _

omit [DecidableEq Γ] in
lemma inside_subset (supp : Γ → Finset V) (Λ : Finset Γ) (A : Finset V) :
    inside supp Λ A ⊆ Λ :=
  Finset.filter_subset _ _

omit [DecidableEq Γ] in
lemma avoid_empty (supp : Γ → Finset V) (Λ : Finset Γ) :
    avoid supp Λ ∅ = Λ := by
  ext γ
  simp [avoid]

omit [DecidableEq Γ] in
lemma avoid_union (supp : Γ → Finset V) (Λ : Finset Γ) (A B : Finset V) :
    avoid supp (avoid supp Λ A) B = avoid supp Λ (A ∪ B) := by
  ext γ
  simp only [avoid, Finset.mem_filter, Finset.disjoint_union_right]
  tauto

omit [DecidableEq Γ] in
lemma avoid_insert (supp : Γ → Finset V) (Λ : Finset Γ) (x : V) (A : Finset V) :
    avoid supp Λ (insert x A) = avoid supp (avoid supp Λ A) {x} := by
  rw [avoid_union]
  congr 1
  ext y
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
  tauto

omit [DecidableEq Γ] in
lemma avoid_singleton_eq_filter (supp : Γ → Finset V) (Λ : Finset Γ) (x : V) :
    avoid supp Λ {x} = Λ.filter (fun γ => x ∉ supp γ) := by
  ext γ
  simp [avoid, Finset.disjoint_singleton_right]

omit [DecidableEq Γ] in
lemma avoid_supp_eq_avoid_erase (supp : Γ → Finset V) (Λ : Finset Γ) {γ : Γ} {x : V}
    (hx : x ∈ supp γ) :
    avoid supp Λ (supp γ) = avoid supp (avoid supp Λ {x}) ((supp γ).erase x) := by
  rw [avoid_union]
  congr 1
  ext y
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
  constructor
  · intro hy
    by_cases hxy : y = x
    · exact Or.inl hxy
    · exact Or.inr ⟨hxy, hy⟩
  · rintro (rfl | ⟨_, hy⟩)
    · exact hx
    · exact hy

theorem polymerZ_site_pin (supp : Γ → Finset V) (w : Γ → ℂ) (Λ : Finset Γ) (x : V) :
    polymerZ (overlap supp) w Λ =
      polymerZ (overlap supp) w (avoid supp Λ {x}) +
      ∑ γ ∈ Λ.filter (fun γ => x ∈ supp γ),
        w γ * polymerZ (overlap supp) w (avoid supp Λ (supp γ)) := by
  unfold polymerZ
  let F := Λ.powerset.filter (PolymerCompat (overlap supp))
  rw [← Finset.sum_filter_add_sum_filter_not F (fun S => ∀ γ ∈ S, x ∉ supp γ)]
  congr 1
  · congr 1
    ext S
    simp only [F, avoid_singleton_eq_filter, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hS, hC⟩, hno⟩
      exact ⟨fun γ hγ => Finset.mem_filter.mpr ⟨hS hγ, hno γ hγ⟩, hC⟩
    · rintro ⟨hS, hC⟩
      refine ⟨⟨fun γ hγ => (Finset.mem_filter.mp (hS hγ)).1, hC⟩, ?_⟩
      intro γ hγ
      exact (Finset.mem_filter.mp (hS hγ)).2
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma' (Λ.filter (fun γ => x ∈ supp γ))
      (fun γ => (avoid supp Λ (supp γ)).powerset.filter (PolymerCompat (overlap supp)))
      (fun γ T => w γ * ∏ γ' ∈ T, w γ')]
    refine (Finset.sum_nbij (fun p => insert p.1 p.2) ?_ ?_ ?_ ?_).symm
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hγ, hT⟩
      rcases Finset.mem_filter.mp hγ with ⟨hγΛ, hxγ⟩
      rcases Finset.mem_filter.mp hT with ⟨hTpow, hTcompat⟩
      have hTsub := Finset.mem_powerset.mp hTpow
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩, ?_⟩
      · intro γ' hγ'
        rcases Finset.mem_insert.mp hγ' with rfl | hγ'T
        · exact hγΛ
        · exact (Finset.mem_filter.mp (hTsub hγ'T)).1
      · intro γ₁ h1 γ₂ h2 hne
        rcases Finset.mem_insert.mp h1 with rfl | h1T <;>
        rcases Finset.mem_insert.mp h2 with rfl | h2T
        · exact False.elim (hne rfl)
        · exact disjoint_not_overlap (Finset.mem_filter.mp (hTsub h2T)).2.symm
        · exact disjoint_not_overlap (Finset.mem_filter.mp (hTsub h1T)).2
        · exact hTcompat γ₁ h1T γ₂ h2T hne
      · push Not
        exact ⟨p.1, Finset.mem_insert_self _ _, hxγ⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      rcases Finset.mem_sigma.mp hp₁ with ⟨hγ₁, hT₁⟩
      rcases Finset.mem_sigma.mp hp₂ with ⟨hγ₂, hT₂⟩
      have hx₁ : x ∈ supp p₁.1 := (Finset.mem_filter.mp hγ₁).2
      have hx₂ : x ∈ supp p₂.1 := (Finset.mem_filter.mp hγ₂).2
      have hT₁sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₁).1
      have hT₂sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₂).1
      have h1_not_T₁ : p₁.1 ∉ p₁.2 := fun h =>
        Finset.disjoint_left.mp (Finset.mem_filter.mp (hT₁sub h)).2 hx₁ hx₁
      have h2_not_T₂ : p₂.1 ∉ p₂.2 := fun h =>
        Finset.disjoint_left.mp (Finset.mem_filter.mp (hT₂sub h)).2 hx₂ hx₂
      have hfst : p₁.1 = p₂.1 := by
        by_contra hne
        have h1_in : p₁.1 ∈ insert p₂.1 p₂.2 := heq ▸ Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp h1_in with h | h1T₂
        · exact hne h
        · have hdisj := (Finset.mem_filter.mp (hT₂sub h1T₂)).2
          exact Finset.disjoint_left.mp hdisj hx₁ hx₂
      have hsnd : p₁.2 = p₂.2 := by
        have := congrArg (fun S => S.erase p₁.1) heq
        rw [Finset.erase_insert h1_not_T₁, hfst, Finset.erase_insert h2_not_T₂] at this
        exact this
      cases p₁; cases p₂; simp only at hfst hsnd; subst hfst; subst hsnd; rfl
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSF, hnot⟩
      rcases Finset.mem_filter.mp hSF with ⟨hSpow, hScompat⟩
      have hSsub := Finset.mem_powerset.mp hSpow
      push Not at hnot
      rcases hnot with ⟨γ, hγS, hxγ⟩
      refine ⟨⟨γ, S.erase γ⟩, ?_, Finset.insert_erase hγS⟩
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hSsub hγS, hxγ⟩, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
      · intro γ' hγ'
        rcases Finset.mem_erase.mp hγ' with ⟨hne, hγ'S⟩
        refine Finset.mem_filter.mpr ⟨hSsub hγ'S, ?_⟩
        have hno := hScompat γ' hγ'S γ hγS hne
        rw [Finset.disjoint_iff_inter_eq_empty]
        exact Finset.not_nonempty_iff_eq_empty.mp hno
      · intro γ₁ h1 γ₂ h2 hne
        exact hScompat γ₁ (Finset.mem_of_mem_erase h1) γ₂ (Finset.mem_of_mem_erase h2) hne
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hγ, hT⟩
      have hx : x ∈ supp p.1 := (Finset.mem_filter.mp hγ).2
      have hTsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
      have hnot : p.1 ∉ p.2 := fun h =>
        Finset.disjoint_left.mp (Finset.mem_filter.mp (hTsub h)).2 hx hx
      exact (Finset.prod_insert hnot).symm

end SitePinning

section KoteckyPreiss

variable {V Γ : Type*} [DecidableEq V] [DecidableEq Γ]

def KPCond (supp : Γ → Finset V) (U : Finset Γ) (w : Γ → ℂ) (c : V → ℝ) : Prop :=
  (∀ γ ∈ U, (supp γ).Nonempty) ∧
  (∀ x : V, 0 ≤ c x) ∧
  (∀ x : V, ∑ γ ∈ U.filter (fun γ => x ∈ supp γ),
    ‖w γ‖ * Real.exp (∑ y ∈ supp γ, c y) ≤ Real.exp (c x) - 1)

omit [DecidableEq Γ] in
lemma KPCond.mono {supp : Γ → Finset V} {U Λ : Finset Γ} {w : Γ → ℂ} {c : V → ℝ}
    (h : KPCond supp U w c) (hsub : Λ ⊆ U) : KPCond supp Λ w c := by
  refine ⟨fun γ hγ => h.1 γ (hsub hγ), h.2.1, fun x => ?_⟩
  refine le_trans ?_ (h.2.2 x)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hsub)
    (fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)

omit [DecidableEq Γ] in
lemma KPCond.mono_weight {supp : Γ → Finset V} {U : Finset Γ} {w w' : Γ → ℂ} {c : V → ℝ}
    (h : KPCond supp U w c) (hw : ∀ γ ∈ U, ‖w' γ‖ ≤ ‖w γ‖) : KPCond supp U w' c := by
  refine ⟨h.1, h.2.1, fun x => ?_⟩
  refine le_trans ?_ (h.2.2 x)
  refine Finset.sum_le_sum fun γ hγ => ?_
  exact mul_le_mul_of_nonneg_right (hw γ (Finset.mem_filter.mp hγ).1) (Real.exp_pos _).le

omit [DecidableEq Γ] in

lemma kpCond_of_standard {supp : Γ → Finset V} {U : Finset Γ} {w : Γ → ℂ} {c : V → ℝ}
    (hne : ∀ γ ∈ U, (supp γ).Nonempty) (hc : ∀ x : V, 0 ≤ c x)
    (hstd : ∀ x : V, ∑ γ ∈ U.filter (fun γ => x ∈ supp γ),
      ‖w γ‖ * Real.exp (∑ y ∈ supp γ, c y) ≤ c x) :
    KPCond supp U w c := by
  refine ⟨hne, hc, fun x => (hstd x).trans ?_⟩
  linarith [Real.add_one_le_exp (c x)]

theorem kp_ratio_bound {supp : Γ → Finset V} {U : Finset Γ} {w : Γ → ℂ} {c : V → ℝ}
    (hKP : KPCond supp U w c) :
    ∀ Λ ⊆ U,
      polymerZ (overlap supp) w Λ ≠ 0 ∧
      (∀ x : V, ‖polymerZ (overlap supp) w Λ /
          polymerZ (overlap supp) w (avoid supp Λ {x}) - 1‖ ≤ 1 - Real.exp (-c x)) ∧
      (∀ x : V, ‖polymerZ (overlap supp) w (avoid supp Λ {x}) /
          polymerZ (overlap supp) w Λ‖ ≤ Real.exp (c x)) := by
  intro Λ
  induction hcard : Λ.card using Nat.strong_induction_on generalizing Λ with
  | _ n ih =>
    intro hΛU

    have avoid_mul : ∀ Λ' ⊆ U, Λ'.card < n → ∀ A : Finset V,
        ‖polymerZ (overlap supp) w (avoid supp Λ' A) / polymerZ (overlap supp) w Λ'‖ ≤
          Real.exp (∑ y ∈ A, c y) := by
      intro Λ' hΛ'U hlt A
      induction A using Finset.induction_on with
      | empty =>
        rw [avoid_empty, Finset.sum_empty, Real.exp_zero]
        have hne' := (ih Λ'.card hlt Λ' rfl hΛ'U).1
        rw [div_self hne', norm_one]
      | insert y A' hyA ihA =>
        rw [avoid_insert, Finset.sum_insert hyA, Real.exp_add]
        have hsubA' : avoid supp Λ' A' ⊆ U := (avoid_subset supp Λ' A').trans hΛ'U
        have hltA' : (avoid supp Λ' A').card < n :=
          lt_of_le_of_lt (Finset.card_le_card (avoid_subset supp Λ' A')) hlt
        have hZ1 := (ih (avoid supp Λ' A').card hltA' (avoid supp Λ' A') rfl hsubA').1
        have hstep := (ih (avoid supp Λ' A').card hltA' (avoid supp Λ' A') rfl hsubA').2.2 y
        have hsplit :
            polymerZ (overlap supp) w (avoid supp (avoid supp Λ' A') {y}) /
              polymerZ (overlap supp) w Λ' =
            (polymerZ (overlap supp) w (avoid supp (avoid supp Λ' A') {y}) /
              polymerZ (overlap supp) w (avoid supp Λ' A')) *
            (polymerZ (overlap supp) w (avoid supp Λ' A') /
              polymerZ (overlap supp) w Λ') := by
          field_simp [hZ1]
        rw [hsplit, norm_mul]
        exact mul_le_mul hstep ihA (norm_nonneg _) (Real.exp_pos _).le

    have pin_step : ∀ x : V, (Λ.filter (fun γ => x ∈ supp γ)).Nonempty →
        polymerZ (overlap supp) w Λ ≠ 0 ∧
        ‖polymerZ (overlap supp) w Λ /
            polymerZ (overlap supp) w (avoid supp Λ {x}) - 1‖ ≤ 1 - Real.exp (-c x) ∧
        ‖polymerZ (overlap supp) w (avoid supp Λ {x}) /
            polymerZ (overlap supp) w Λ‖ ≤ Real.exp (c x) := by
      intro x hxne
      rcases hxne with ⟨γ₀, hγ₀⟩
      rcases Finset.mem_filter.mp hγ₀ with ⟨hγ₀Λ, hxγ₀⟩
      have hssub : avoid supp Λ {x} ⊂ Λ := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨avoid_subset supp Λ {x}, ?_⟩
        intro heq
        have hmem : γ₀ ∈ avoid supp Λ {x} := heq.symm ▸ hγ₀Λ
        rw [avoid_singleton_eq_filter] at hmem
        exact (Finset.mem_filter.mp hmem).2 hxγ₀
      have hlt : (avoid supp Λ {x}).card < n := by
        rw [← hcard]; exact Finset.card_lt_card hssub
      have hsubx : avoid supp Λ {x} ⊆ U := (avoid_subset supp Λ {x}).trans hΛU
      have hZx_ne : polymerZ (overlap supp) w (avoid supp Λ {x}) ≠ 0 :=
        (ih _ hlt _ rfl hsubx).1
      have hdiff :
          polymerZ (overlap supp) w Λ / polymerZ (overlap supp) w (avoid supp Λ {x}) - 1 =
          ∑ γ ∈ Λ.filter (fun γ => x ∈ supp γ),
            w γ * (polymerZ (overlap supp) w (avoid supp Λ (supp γ)) /
              polymerZ (overlap supp) w (avoid supp Λ {x})) := by
        rw [polymerZ_site_pin supp w Λ x, add_div, div_self hZx_ne, add_sub_cancel_left,
          Finset.sum_div]
        refine Finset.sum_congr rfl fun γ _ => ?_
        ring
      have hnorm :
          ‖polymerZ (overlap supp) w Λ / polymerZ (overlap supp) w (avoid supp Λ {x}) - 1‖ ≤
            1 - Real.exp (-c x) := by
        rw [hdiff]
        calc ‖∑ γ ∈ Λ.filter (fun γ => x ∈ supp γ),
                w γ * (polymerZ (overlap supp) w (avoid supp Λ (supp γ)) /
                  polymerZ (overlap supp) w (avoid supp Λ {x}))‖
            ≤ ∑ γ ∈ Λ.filter (fun γ => x ∈ supp γ),
                ‖w γ * (polymerZ (overlap supp) w (avoid supp Λ (supp γ)) /
                  polymerZ (overlap supp) w (avoid supp Λ {x}))‖ := norm_sum_le _ _
          _ ≤ ∑ γ ∈ Λ.filter (fun γ => x ∈ supp γ),
                ‖w γ‖ * Real.exp (∑ y ∈ (supp γ).erase x, c y) := by
              refine Finset.sum_le_sum fun γ hγ => ?_
              have hxγ : x ∈ supp γ := (Finset.mem_filter.mp hγ).2
              rw [norm_mul, avoid_supp_eq_avoid_erase supp Λ hxγ]
              exact mul_le_mul_of_nonneg_left
                (avoid_mul (avoid supp Λ {x}) hsubx hlt ((supp γ).erase x)) (norm_nonneg _)
          _ = Real.exp (-c x) * ∑ γ ∈ Λ.filter (fun γ => x ∈ supp γ),
                ‖w γ‖ * Real.exp (∑ y ∈ supp γ, c y) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun γ hγ => ?_
              have hxγ : x ∈ supp γ := (Finset.mem_filter.mp hγ).2
              have hsum : ∑ y ∈ supp γ, c y = c x + ∑ y ∈ (supp γ).erase x, c y :=
                (Finset.add_sum_erase (supp γ) c hxγ).symm
              rw [hsum, Real.exp_add]
              have hcancel : Real.exp (-c x) * Real.exp (c x) = 1 := by
                rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
              calc ‖w γ‖ * Real.exp (∑ y ∈ (supp γ).erase x, c y)
                  = 1 * (‖w γ‖ * Real.exp (∑ y ∈ (supp γ).erase x, c y)) := (one_mul _).symm
                _ = (Real.exp (-c x) * Real.exp (c x)) *
                      (‖w γ‖ * Real.exp (∑ y ∈ (supp γ).erase x, c y)) := by rw [hcancel]
                _ = Real.exp (-c x) *
                      (‖w γ‖ * (Real.exp (c x) * Real.exp (∑ y ∈ (supp γ).erase x, c y))) := by
                      ring
          _ ≤ Real.exp (-c x) * (Real.exp (c x) - 1) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
              exact (hKP.mono hΛU).2.2 x
          _ = 1 - Real.exp (-c x) := by
              rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      have hge : Real.exp (-c x) ≤
          ‖polymerZ (overlap supp) w Λ / polymerZ (overlap supp) w (avoid supp Λ {x})‖ := by
        have htri := norm_sub_norm_le (1 : ℂ)
          (polymerZ (overlap supp) w Λ / polymerZ (overlap supp) w (avoid supp Λ {x}))
        rw [norm_one, norm_sub_rev] at htri
        linarith
      have hratio_ne :
          polymerZ (overlap supp) w Λ / polymerZ (overlap supp) w (avoid supp Λ {x}) ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hge
        linarith [Real.exp_pos (-c x)]
      have hZ_ne : polymerZ (overlap supp) w Λ ≠ 0 := fun h0 => by
        rw [h0, zero_div] at hratio_ne; exact hratio_ne rfl
      have hinv :
          ‖polymerZ (overlap supp) w (avoid supp Λ {x}) / polymerZ (overlap supp) w Λ‖ ≤
            Real.exp (c x) := by
        have heq_inv :
            polymerZ (overlap supp) w (avoid supp Λ {x}) / polymerZ (overlap supp) w Λ =
            (polymerZ (overlap supp) w Λ / polymerZ (overlap supp) w (avoid supp Λ {x}))⁻¹ := by
          field_simp [hZx_ne, hZ_ne]
        rw [heq_inv, norm_inv, inv_le_comm₀ (norm_pos_iff.mpr hratio_ne) (Real.exp_pos _),
          ← Real.exp_neg]
        exact hge
      exact ⟨hZ_ne, hnorm, hinv⟩

    have hZ_ne : polymerZ (overlap supp) w Λ ≠ 0 := by
      by_cases hE : Λ = ∅
      · rw [hE, polymerZ_empty]; exact one_ne_zero
      · rcases Finset.ne_empty_iff_nonempty.mp hE with ⟨γ₀, hγ₀⟩
        rcases hKP.1 γ₀ (hΛU hγ₀) with ⟨x₀, hx₀⟩
        exact (pin_step x₀ ⟨γ₀, Finset.mem_filter.mpr ⟨hγ₀, hx₀⟩⟩).1
    refine ⟨hZ_ne, ?_, ?_⟩
    · intro x
      by_cases hx : (Λ.filter (fun γ => x ∈ supp γ)).Nonempty
      · exact (pin_step x hx).2.1
      · have hEq : avoid supp Λ {x} = Λ := by
          ext γ
          rw [avoid_singleton_eq_filter, Finset.mem_filter]
          refine ⟨fun h => h.1, fun hγ => ⟨hγ, fun hxγ => hx ⟨γ, Finset.mem_filter.mpr ⟨hγ, hxγ⟩⟩⟩⟩
        rw [hEq, div_self hZ_ne, sub_self, norm_zero]
        have hc0 : -c x ≤ 0 := neg_nonpos.mpr (hKP.2.1 x)
        linarith [Real.exp_le_one_iff.mpr hc0]
    · intro x
      by_cases hx : (Λ.filter (fun γ => x ∈ supp γ)).Nonempty
      · exact (pin_step x hx).2.2
      · have hEq : avoid supp Λ {x} = Λ := by
          ext γ
          rw [avoid_singleton_eq_filter, Finset.mem_filter]
          refine ⟨fun h => h.1, fun hγ => ⟨hγ, fun hxγ => hx ⟨γ, Finset.mem_filter.mpr ⟨hγ, hxγ⟩⟩⟩⟩
        rw [hEq, div_self hZ_ne, norm_one]
        exact Real.one_le_exp (hKP.2.1 x)

theorem kp_ne_zero {supp : Γ → Finset V} {U : Finset Γ} {w : Γ → ℂ} {c : V → ℝ}
    (hKP : KPCond supp U w c) {Λ : Finset Γ} (hΛ : Λ ⊆ U) :
    polymerZ (overlap supp) w Λ ≠ 0 :=
  (kp_ratio_bound hKP Λ hΛ).1

theorem kp_avoid_ratio_le {supp : Γ → Finset V} {U : Finset Γ} {w : Γ → ℂ} {c : V → ℝ}
    (hKP : KPCond supp U w c) {Λ : Finset Γ} (hΛ : Λ ⊆ U) (A : Finset V) :
    ‖polymerZ (overlap supp) w (avoid supp Λ A) / polymerZ (overlap supp) w Λ‖ ≤
      Real.exp (∑ y ∈ A, c y) := by
  induction A using Finset.induction_on with
  | empty =>
    rw [avoid_empty, Finset.sum_empty, Real.exp_zero, div_self (kp_ne_zero hKP hΛ), norm_one]
  | insert y A' hyA ih =>
    rw [avoid_insert, Finset.sum_insert hyA, Real.exp_add]
    have hsubA' : avoid supp Λ A' ⊆ U := (avoid_subset supp Λ A').trans hΛ
    have hZ1 := kp_ne_zero hKP hsubA'
    have hstep := (kp_ratio_bound hKP (avoid supp Λ A') hsubA').2.2 y
    have hsplit :
        polymerZ (overlap supp) w (avoid supp (avoid supp Λ A') {y}) /
          polymerZ (overlap supp) w Λ =
        (polymerZ (overlap supp) w (avoid supp (avoid supp Λ A') {y}) /
          polymerZ (overlap supp) w (avoid supp Λ A')) *
        (polymerZ (overlap supp) w (avoid supp Λ A') / polymerZ (overlap supp) w Λ) := by
      field_simp [hZ1]
    rw [hsplit, norm_mul]
    exact mul_le_mul hstep ih (norm_nonneg _) (Real.exp_pos _).le

end KoteckyPreiss

section CanonicalLog

theorem norm_clog_one_add_le {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    ‖Complex.log (1 + ζ)‖ ≤ -Real.log (1 - ‖ζ‖) := by
  have h1_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 - t * ‖ζ‖ := by
    intro t ht
    have h1 : t * ‖ζ‖ ≤ 1 * ‖ζ‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg ζ)
    linarith
  have hslit : ∀ t ∈ Icc (0 : ℝ) 1, (1 : ℂ) + (t : ℂ) * ζ ∈ Complex.slitPlane := by
    intro t ht
    rw [Complex.mem_slitPlane_iff]
    left
    have hre : ((t : ℂ) * ζ).re ≥ -(t * ‖ζ‖) := by
      have h1 : |((t : ℂ) * ζ).re| ≤ ‖(t : ℂ) * ζ‖ := Complex.abs_re_le_norm _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1] at h1
      linarith [(abs_le.mp h1).1]
    have hpos := h1_pos t ht
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => Complex.log (1 + (s : ℂ) * ζ))
        (ζ / (1 + (t : ℂ) * ζ)) t := by
    intro t ht
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
    have hlin_c : HasDerivAt (fun z : ℂ => (1 : ℂ) + z * ζ) ζ (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const ζ).const_add 1
    have hcomp := (hlin_c.clog (hslit t ht)).comp_ofReal
    exact hcomp
  have hcont_c : ContinuousOn (fun t : ℝ => ζ / (1 + (t : ℂ) * ζ)) (uIcc 0 1) := by
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    refine ContinuousOn.div continuousOn_const
      (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)) ?_
    intro t ht h0
    have hs := hslit t ht
    rw [h0] at hs
    exact Complex.zero_notMem_slitPlane hs
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_c.intervalIntegrable
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero,
    Complex.log_one, sub_zero] at hftc
  have hderiv_r : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => -Real.log (1 - s * ‖ζ‖)) (‖ζ‖ / (1 - t * ‖ζ‖)) t := by
    intro t ht
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
    have hlin : HasDerivAt (fun s : ℝ => 1 - s * ‖ζ‖) (-‖ζ‖) t := by
      simpa using ((hasDerivAt_id t).mul_const ‖ζ‖).const_sub 1
    have hlog := (hlin.log (h1_pos t ht).ne').neg
    convert hlog using 1
    ring
  have hcont_r : ContinuousOn (fun t : ℝ => ‖ζ‖ / (1 - t * ‖ζ‖)) (uIcc 0 1) := by
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    refine ContinuousOn.div continuousOn_const
      (continuousOn_const.sub (continuousOn_id.mul continuousOn_const)) ?_
    intro t ht
    exact (h1_pos t ht).ne'
  have hftc_r := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_r hcont_r.intervalIntegrable
  simp only [one_mul, zero_mul, sub_zero, Real.log_one, neg_zero, sub_zero] at hftc_r
  rw [← hftc, ← hftc_r]
  calc ‖∫ t in (0 : ℝ)..1, ζ / (1 + (t : ℂ) * ζ)‖
      ≤ ∫ t in (0 : ℝ)..1, ‖ζ / (1 + (t : ℂ) * ζ)‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, ‖ζ‖ / (1 - t * ‖ζ‖) := by
        refine intervalIntegral.integral_mono_on zero_le_one hcont_c.norm.intervalIntegrable
          hcont_r.intervalIntegrable fun t ht => ?_
        rw [norm_div]
        have hden : 1 - t * ‖ζ‖ ≤ ‖(1 : ℂ) + (t : ℂ) * ζ‖ := by
          have h1 := norm_sub_norm_le (1 : ℂ) (-((t : ℂ) * ζ))
          rw [norm_one, sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg ht.1] at h1
          exact h1
        exact div_le_div_of_nonneg_left (norm_nonneg ζ) (h1_pos t ht) hden

lemma norm_clog_one_add_le_two_mul {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1 / 2) :
    ‖Complex.log (1 + ζ)‖ ≤ 2 * ‖ζ‖ := by
  have hlt : ‖ζ‖ < 1 := by linarith
  have h1 := Complex.norm_log_one_add_le hlt
  have h2 : 1 / 2 ≤ 1 - ‖ζ‖ := by linarith
  have hinv : (1 - ‖ζ‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hsq : ‖ζ‖ ^ 2 * (1 - ‖ζ‖)⁻¹ / 2 ≤ ‖ζ‖ := by
    nlinarith [norm_nonneg ζ]
  linarith

variable {V Γ : Type*} [Fintype V] [DecidableEq V] [DecidableEq Γ]

def sitePrefix (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) : Finset V :=
  Finset.univ.filter fun x => ((Fintype.equivFin V) x).1 < k

lemma sitePrefix_zero : sitePrefix V 0 = ∅ := by
  ext x; simp [sitePrefix]

lemma sitePrefix_card : sitePrefix V (Fintype.card V) = Finset.univ := by
  ext x
  simp [sitePrefix]

lemma sitePrefix_succ (k : Fin (Fintype.card V)) :
    sitePrefix V (k.1 + 1) = insert ((Fintype.equivFin V).symm k) (sitePrefix V k.1) := by
  ext x
  simp only [sitePrefix, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro hlt
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
    · exact Or.inr h
    · left
      have heq : (Fintype.equivFin V) x = k := Fin.ext h
      exact ((Equiv.symm_apply_eq _).mpr heq.symm).symm
  · rintro (rfl | h)
    · simp
    · omega

def kpLog (supp : Γ → Finset V) (w : Γ → ℂ) (Λ : Finset Γ) : ℂ :=
  ∑ k : Fin (Fintype.card V),
    Complex.log (polymerZ (overlap supp) w (avoid supp Λ (sitePrefix V k.1)) /
      polymerZ (overlap supp) w (avoid supp Λ (sitePrefix V (k.1 + 1))))

omit [DecidableEq Γ] in
lemma avoid_univ_empty {supp : Γ → Finset V} {Λ : Finset Γ}
    (hne : ∀ γ ∈ Λ, (supp γ).Nonempty) :
    avoid supp Λ Finset.univ = ∅ := by
  ext γ
  simp only [avoid, Finset.mem_filter, Finset.disjoint_iff_inter_eq_empty, Finset.inter_univ,
    Finset.notMem_empty, iff_false, not_and]
  intro hγ hemp
  exact (hne γ hγ).ne_empty hemp

theorem exp_kpLog {supp : Γ → Finset V} {U : Finset Γ} {w : Γ → ℂ} {c : V → ℝ}
    (hKP : KPCond supp U w c) {Λ : Finset Γ} (hΛ : Λ ⊆ U) :
    Complex.exp (kpLog supp w Λ) = polymerZ (overlap supp) w Λ := by
  unfold kpLog
  rw [Complex.exp_sum]
  have hne : ∀ k : ℕ, polymerZ (overlap supp) w (avoid supp Λ (sitePrefix V k)) ≠ 0 :=
    fun k => kp_ne_zero hKP ((avoid_subset _ _ _).trans hΛ)
  have hterm : ∀ k : Fin (Fintype.card V),
      Complex.exp (Complex.log
        (polymerZ (overlap supp) w (avoid supp Λ (sitePrefix V k.1)) /
         polymerZ (overlap supp) w (avoid supp Λ (sitePrefix V (k.1 + 1))))) =
      polymerZ (overlap supp) w (avoid supp Λ (sitePrefix V k.1)) /
      polymerZ (overlap supp) w (avoid supp Λ (sitePrefix V (k.1 + 1))) :=
    fun k => Complex.exp_log (div_ne_zero (hne k.1) (hne (k.1 + 1)))
  simp_rw [hterm]
  have htele : ∀ m : ℕ,
      ∏ k ∈ Finset.range m,
        (polymerZ (overlap supp) w (avoid supp Λ (sitePrefix V k)) /
         polymerZ (overlap supp) w (avoid supp Λ (sitePrefix V (k + 1)))) =
      polymerZ (overlap supp) w (avoid supp Λ (sitePrefix V 0)) /
      polymerZ (overlap supp) w (avoid supp Λ (sitePrefix V m)) := by
    intro m
    induction m with
    | zero => simp [div_self (hne 0)]
    | succ m ih =>
      rw [Finset.prod_range_succ, ih]
      have hm := hne m
      field_simp [hm]
  rw [Fin.prod_univ_eq_prod_range (fun k =>
    polymerZ (overlap supp) w (avoid supp Λ (sitePrefix V k)) /
    polymerZ (overlap supp) w (avoid supp Λ (sitePrefix V (k + 1))))]
  rw [htele, sitePrefix_zero, avoid_empty, sitePrefix_card,
    avoid_univ_empty (fun γ hγ => hKP.1 γ (hΛ hγ)), polymerZ_empty, div_one]

theorem norm_kpLog_le {supp : Γ → Finset V} {U : Finset Γ} {w : Γ → ℂ} {c : V → ℝ}
    (hKP : KPCond supp U w c) {Λ : Finset Γ} (hΛ : Λ ⊆ U) :
    ‖kpLog supp w Λ‖ ≤ ∑ x : V, c x := by
  unfold kpLog
  calc ‖∑ k : Fin (Fintype.card V),
          Complex.log (polymerZ (overlap supp) w (avoid supp Λ (sitePrefix V k.1)) /
            polymerZ (overlap supp) w (avoid supp Λ (sitePrefix V (k.1 + 1))))‖
      ≤ ∑ k : Fin (Fintype.card V),
          ‖Complex.log (polymerZ (overlap supp) w (avoid supp Λ (sitePrefix V k.1)) /
            polymerZ (overlap supp) w (avoid supp Λ (sitePrefix V (k.1 + 1))))‖ := norm_sum_le _ _
    _ ≤ ∑ k : Fin (Fintype.card V), c ((Fintype.equivFin V).symm k) := by
        refine Finset.sum_le_sum fun k _ => ?_
        set Λk := avoid supp Λ (sitePrefix V k.1)
        set xk := (Fintype.equivFin V).symm k
        have hΛkU : Λk ⊆ U := (avoid_subset _ _ _).trans hΛ
        have hsucc : avoid supp Λ (sitePrefix V (k.1 + 1)) = avoid supp Λk {xk} := by
          rw [sitePrefix_succ k, avoid_insert]
        rw [hsucc]
        set ζ := polymerZ (overlap supp) w Λk / polymerZ (overlap supp) w (avoid supp Λk {xk}) - 1
        have hζ_le : ‖ζ‖ ≤ 1 - Real.exp (-c xk) := (kp_ratio_bound hKP Λk hΛkU).2.1 xk
        have hζ_lt : ‖ζ‖ < 1 := lt_of_le_of_lt hζ_le (by linarith [Real.exp_pos (-c xk)])
        have heq : polymerZ (overlap supp) w Λk / polymerZ (overlap supp) w (avoid supp Λk {xk}) =
            1 + ζ := by ring
        rw [heq]
        refine (norm_clog_one_add_le hζ_lt).trans ?_
        have hlog_le : Real.log (Real.exp (-c xk)) ≤ Real.log (1 - ‖ζ‖) :=
          Real.log_le_log (Real.exp_pos _) (by linarith)
        rw [Real.log_exp] at hlog_le
        linarith
    _ = ∑ x : V, c x :=
        Fintype.sum_equiv (Fintype.equivFin V).symm _ _ (fun _ => rfl)

lemma finset_prod_differentiableOn {Ω : Set ℂ} {ι : Type*} (S : Finset ι)
    (f : ι → ℂ → ℂ) (hf : ∀ i ∈ S, DifferentiableOn ℂ (f i) Ω) :
    DifferentiableOn ℂ (fun z => ∏ i ∈ S, f i z) Ω := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact differentiableOn_const (1 : ℂ)
  | insert a s ha ih =>
    have hprod : (fun z => ∏ i ∈ insert a s, f i z) = fun z => f a z * ∏ i ∈ s, f i z := by
      funext z; exact Finset.prod_insert ha
    rw [hprod]
    exact (hf a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma finset_sum_continuous {X ι : Type*} [TopologicalSpace X] (S : Finset ι)
    (f : ι → X → ℂ) (hf : ∀ i ∈ S, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ S, f i x) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a s ha ih =>
    have hsum : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma finset_prod_continuous {X ι : Type*} [TopologicalSpace X] (S : Finset ι)
    (f : ι → X → ℂ) (hf : ∀ i ∈ S, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ S, f i x) := by
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hprod : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      funext x; exact Finset.prod_insert ha
    rw [hprod]
    exact (hf a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma finset_sum_continuousOn {X ι : Type*} [TopologicalSpace X] {s0 : Set X} (S : Finset ι)
    (f : ι → X → ℂ) (hf : ∀ i ∈ S, ContinuousOn (f i) s0) :
    ContinuousOn (fun x => ∑ i ∈ S, f i x) s0 := by
  induction S using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have hsum : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma mem_slitPlane_of_norm_sub_one_lt {u : ℂ} (h : ‖u - 1‖ < 1) : u ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have h1 : |(u - 1).re| < 1 := lt_of_le_of_lt (Complex.abs_re_le_norm (u - 1)) h
  have h2 := (abs_lt.mp h1).1
  simp only [Complex.sub_re, Complex.one_re] at h2
  linarith

omit [Fintype V] [DecidableEq V] [DecidableEq Γ] in
lemma polymerZ_differentiableOn {Ω : Set ℂ} {inc : Γ → Γ → Prop}
    {w : ℂ → Γ → ℂ} {Λ : Finset Γ}
    (hw : ∀ γ ∈ Λ, DifferentiableOn ℂ (fun z => w z γ) Ω) :
    DifferentiableOn ℂ (fun z => polymerZ inc (w z) Λ) Ω := by
  unfold polymerZ
  refine DifferentiableOn.fun_sum fun S hS => ?_
  have hSsub : S ⊆ Λ := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  exact finset_prod_differentiableOn S (fun γ z => w z γ) fun γ hγ => hw γ (hSsub hγ)

theorem differentiableOn_kpLog {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {supp : Γ → Finset V} {U : Finset Γ} {w : ℂ → Γ → ℂ} {c : V → ℝ}
    (hw : ∀ γ ∈ U, DifferentiableOn ℂ (fun z => w z γ) Ω)
    (hKP : ∀ z ∈ Ω, KPCond supp U (w z) c)
    {Λ : Finset Γ} (hΛ : Λ ⊆ U) :
    DifferentiableOn ℂ (fun z => kpLog supp (w z) Λ) Ω := by
  unfold kpLog
  refine DifferentiableOn.fun_sum fun k _ => ?_
  intro z hz
  set Λk := avoid supp Λ (sitePrefix V k.1)
  set xk := (Fintype.equivFin V).symm k
  have hΛkU : Λk ⊆ U := (avoid_subset _ _ _).trans hΛ
  have hsucc : avoid supp Λ (sitePrefix V (k.1 + 1)) = avoid supp Λk {xk} := by
    rw [sitePrefix_succ k, avoid_insert]
  have hd1 : DifferentiableAt ℂ (fun u => polymerZ (overlap supp) (w u) Λk) z :=
    (polymerZ_differentiableOn fun γ hγ => hw γ (hΛkU hγ)).differentiableAt (hΩ.mem_nhds hz)
  have hd2 : DifferentiableAt ℂ (fun u => polymerZ (overlap supp) (w u) (avoid supp Λk {xk})) z :=
    (polymerZ_differentiableOn fun γ hγ =>
      hw γ ((avoid_subset _ _ _).trans hΛkU hγ)).differentiableAt (hΩ.mem_nhds hz)
  have hne2 : polymerZ (overlap supp) (w z) (avoid supp Λk {xk}) ≠ 0 :=
    kp_ne_zero (hKP z hz) ((avoid_subset _ _ _).trans hΛkU)
  have hratio_d : DifferentiableAt ℂ
      (fun u => polymerZ (overlap supp) (w u) Λk /
        polymerZ (overlap supp) (w u) (avoid supp Λk {xk})) z :=
    hd1.div hd2 hne2
  have hslit : polymerZ (overlap supp) (w z) Λk /
      polymerZ (overlap supp) (w z) (avoid supp Λk {xk}) ∈ Complex.slitPlane := by
    have hbd := (kp_ratio_bound (hKP z hz) Λk hΛkU).2.1 xk
    exact mem_slitPlane_of_norm_sub_one_lt
      (lt_of_le_of_lt hbd (by linarith [Real.exp_pos (-c xk)]))
  have hdlog := hratio_d.clog hslit
  simpa only [hsucc] using hdlog.differentiableWithinAt

lemma eq_of_continuousOn_exp_eq {f₁ f₂ : ℝ → ℂ}
    (hc₁ : ContinuousOn f₁ (Icc 0 1)) (hc₂ : ContinuousOn f₂ (Icc 0 1))
    (h0 : f₁ 0 = f₂ 0) (hexp : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (f₁ t) = Complex.exp (f₂ t)) :
    ∀ t ∈ Icc (0 : ℝ) 1, f₁ t = f₂ t := by
  let g : ℝ → ℝ := fun t => ((f₁ t - f₂ t) / (2 * Real.pi * Complex.I)).re
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hcont : ContinuousOn g (Icc 0 1) := by
    refine Complex.continuous_re.comp_continuousOn ?_
    exact (hc₁.sub hc₂).div_const _
  have hint : ∀ t ∈ Icc (0 : ℝ) 1, ∃ k : ℤ, f₁ t - f₂ t = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    intro t ht
    have h1 : Complex.exp (f₁ t - f₂ t) = 1 := by
      rw [Complex.exp_sub, hexp t ht, div_self (Complex.exp_ne_zero _)]
    rcases Complex.exp_eq_one_iff.mp h1 with ⟨k, hk⟩
    exact ⟨k, hk⟩
  have hg_int : ∀ t ∈ Icc (0 : ℝ) 1, ∃ k : ℤ, g t = k := by
    intro t ht
    rcases hint t ht with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    simp only [g, hk, mul_div_cancel_right₀ _ hpi, Complex.intCast_re]
  have hg0 : g 0 = 0 := by simp [g, h0]
  have hg_zero : ∀ t ∈ Icc (0 : ℝ) 1, g t = 0 := by
    intro t ht
    by_contra hne
    have hconn : IsPreconnected (g '' Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image g hcont
    have h0mem : (0 : ℝ) ∈ g '' Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, hg0⟩
    have htmem : g t ∈ g '' Icc (0 : ℝ) 1 := ⟨t, ht, rfl⟩
    rcases hg_int t ht with ⟨k, hk⟩
    have hk_ne : k ≠ 0 := fun h0' => hne (by rw [hk, h0', Int.cast_zero])
    have hhalf_mem : (if 0 < k then (1 / 2 : ℝ) else -1 / 2) ∈ g '' Icc (0 : ℝ) 1 := by
      split_ifs with hpos
      · have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hpos
        exact hconn.Icc_subset h0mem htmem ⟨by norm_num, by linarith⟩
      · have hneg : k ≤ -1 := by omega
        have h1 : (k : ℝ) ≤ -1 := by exact_mod_cast hneg
        exact hconn.Icc_subset htmem h0mem ⟨by linarith, by norm_num⟩
    rcases hhalf_mem with ⟨s, hs, hgs⟩
    rcases hg_int s hs with ⟨m, hm⟩
    rw [hm] at hgs
    split_ifs at hgs
    · have : (2 : ℝ) * (m : ℝ) = 1 := by linarith
      have : (2 * m : ℤ) = 1 := by exact_mod_cast this
      omega
    · have : (2 : ℝ) * (m : ℝ) = -1 := by linarith
      have : (2 * m : ℤ) = -1 := by exact_mod_cast this
      omega
  intro t ht
  rcases hint t ht with ⟨k, hk⟩
  have hgk : g t = k := by
    simp only [g, hk, mul_div_cancel_right₀ _ hpi, Complex.intCast_re]
  have hk0 : k = 0 := by
    have : (k : ℝ) = 0 := by linarith [hg_zero t ht]
    exact_mod_cast this
  rw [hk0, Int.cast_zero, zero_mul] at hk
  exact sub_eq_zero.mp hk

lemma kpLog_continuousOn_scale {supp : Γ → Finset V} {U : Finset Γ} {w : Γ → ℂ} {c : V → ℝ}
    (hKP : KPCond supp U w c) {Λ : Finset Γ} (hΛ : Λ ⊆ U) :
    ContinuousOn (fun t : ℝ => kpLog supp (fun γ => (t : ℂ) * w γ) Λ) (Icc 0 1) := by
  unfold kpLog
  refine finset_sum_continuousOn Finset.univ _ fun k _ => ?_
  intro t ht
  set Λk := avoid supp Λ (sitePrefix V k.1)
  set xk := (Fintype.equivFin V).symm k
  have hΛkU : Λk ⊆ U := (avoid_subset _ _ _).trans hΛ
  have hsucc : avoid supp Λ (sitePrefix V (k.1 + 1)) = avoid supp Λk {xk} := by
    rw [sitePrefix_succ k, avoid_insert]
  have hKP_t : KPCond supp U (fun γ => (t : ℂ) * w γ) c :=
    hKP.mono_weight fun γ _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hc1 : Continuous (fun s : ℝ => polymerZ (overlap supp) (fun γ => (s : ℂ) * w γ) Λk) := by
    unfold polymerZ
    exact finset_sum_continuous _ _ fun S _ =>
      finset_prod_continuous S _ fun γ _ => Complex.continuous_ofReal.mul continuous_const
  have hc2 : Continuous
      (fun s : ℝ => polymerZ (overlap supp) (fun γ => (s : ℂ) * w γ) (avoid supp Λk {xk})) := by
    unfold polymerZ
    exact finset_sum_continuous _ _ fun S _ =>
      finset_prod_continuous S _ fun γ _ => Complex.continuous_ofReal.mul continuous_const
  have hne2 : polymerZ (overlap supp) (fun γ => (t : ℂ) * w γ) (avoid supp Λk {xk}) ≠ 0 :=
    kp_ne_zero hKP_t ((avoid_subset _ _ _).trans hΛkU)
  have hslit : polymerZ (overlap supp) (fun γ => (t : ℂ) * w γ) Λk /
      polymerZ (overlap supp) (fun γ => (t : ℂ) * w γ) (avoid supp Λk {xk}) ∈ Complex.slitPlane := by
    have hbd := (kp_ratio_bound hKP_t Λk hΛkU).2.1 xk
    exact mem_slitPlane_of_norm_sub_one_lt
      (lt_of_le_of_lt hbd (by linarith [Real.exp_pos (-c xk)]))
  have hrat_c : ContinuousAt (fun s : ℝ =>
      polymerZ (overlap supp) (fun γ => (s : ℂ) * w γ) Λk /
      polymerZ (overlap supp) (fun γ => (s : ℂ) * w γ) (avoid supp Λk {xk})) t :=
    hc1.continuousAt.div hc2.continuousAt hne2
  have hlog_at : ContinuousAt Complex.log
      (polymerZ (overlap supp) (fun γ => (t : ℂ) * w γ) Λk /
       polymerZ (overlap supp) (fun γ => (t : ℂ) * w γ) (avoid supp Λk {xk})) :=
    ((hasDerivAt_id _).clog hslit).continuousAt
  have hlog_c := ContinuousAt.comp (g := Complex.log) (f := fun s : ℝ =>
      polymerZ (overlap supp) (fun γ => (s : ℂ) * w γ) Λk /
      polymerZ (overlap supp) (fun γ => (s : ℂ) * w γ) (avoid supp Λk {xk})) hlog_at hrat_c
  simpa only [Function.comp_def, hsucc] using hlog_c.continuousWithinAt

omit [Fintype V] [DecidableEq V] [DecidableEq Γ] in
lemma polymerZ_zero_weight (inc : Γ → Γ → Prop) (Λ : Finset Γ) :
    polymerZ inc (fun _ => (0 : ℂ)) Λ = 1 := by
  unfold polymerZ
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro S hS hSne
    rcases Finset.ne_empty_iff_nonempty.mp hSne with ⟨γ, hγ⟩
    exact Finset.prod_eq_zero hγ rfl
  · intro hnot
    exfalso
    refine hnot (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩)
    intro γ₁ h1; exact False.elim (Finset.notMem_empty _ h1)

omit [DecidableEq Γ] in
lemma kpLog_zero_weight (supp : Γ → Finset V) (Λ : Finset Γ) :
    kpLog supp (fun _ => (0 : ℂ)) Λ = 0 := by
  unfold kpLog
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [polymerZ_zero_weight, polymerZ_zero_weight, div_one, Complex.log_one]

theorem kpLog_eq_clog_of_path {supp : Γ → Finset V} {U : Finset Γ} {w : Γ → ℂ} {c : V → ℝ}
    (hKP : KPCond supp U w c) {Λ : Finset Γ} (hΛ : Λ ⊆ U)
    (hsmall : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖polymerZ (overlap supp) (fun γ => (t : ℂ) * w γ) Λ - 1‖ < 1) :
    kpLog supp w Λ = Complex.log (polymerZ (overlap supp) w Λ) := by
  have hc1 := kpLog_continuousOn_scale hKP hΛ
  have hc2 : ContinuousOn
      (fun t : ℝ => Complex.log (polymerZ (overlap supp) (fun γ => (t : ℂ) * w γ) Λ))
      (Icc 0 1) := by
    intro t ht
    have hcZ : Continuous (fun s : ℝ => polymerZ (overlap supp) (fun γ => (s : ℂ) * w γ) Λ) := by
      unfold polymerZ
      exact finset_sum_continuous _ _ fun S _ =>
        finset_prod_continuous S _ fun γ _ => Complex.continuous_ofReal.mul continuous_const
    have hslit : polymerZ (overlap supp) (fun γ => (t : ℂ) * w γ) Λ ∈ Complex.slitPlane :=
      mem_slitPlane_of_norm_sub_one_lt (hsmall t ht)
    have hlog_at : ContinuousAt Complex.log (polymerZ (overlap supp) (fun γ => (t : ℂ) * w γ) Λ) :=
      ((hasDerivAt_id _).clog hslit).continuousAt
    exact (ContinuousAt.comp (g := Complex.log)
      (f := fun s : ℝ => polymerZ (overlap supp) (fun γ => (s : ℂ) * w γ) Λ)
      hlog_at hcZ.continuousAt).continuousWithinAt
  have h0 : kpLog supp (fun γ => ((0 : ℝ) : ℂ) * w γ) Λ =
      Complex.log (polymerZ (overlap supp) (fun γ => ((0 : ℝ) : ℂ) * w γ) Λ) := by
    simp only [Complex.ofReal_zero, zero_mul]
    rw [kpLog_zero_weight, polymerZ_zero_weight, Complex.log_one]
  have hexp : ∀ t ∈ Icc (0 : ℝ) 1,
      Complex.exp (kpLog supp (fun γ => (t : ℂ) * w γ) Λ) =
      Complex.exp (Complex.log (polymerZ (overlap supp) (fun γ => (t : ℂ) * w γ) Λ)) := by
    intro t ht
    have hKP_t : KPCond supp U (fun γ => (t : ℂ) * w γ) c :=
      hKP.mono_weight fun γ _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    rw [exp_kpLog hKP_t hΛ, Complex.exp_log (kp_ne_zero hKP_t hΛ)]
  have h1 := eq_of_continuousOn_exp_eq hc1 hc2 h0 hexp 1 ⟨zero_le_one, le_rfl⟩
  simpa only [Complex.ofReal_one, one_mul] using h1

omit [Fintype V] in

theorem polymerZ_disjoint_union {supp : Γ → Finset V} (w : Γ → ℂ) {Λ₁ Λ₂ : Finset Γ}
    (hdisj : ∀ γ₁ ∈ Λ₁, ∀ γ₂ ∈ Λ₂, Disjoint (supp γ₁) (supp γ₂))
    (hne₁ : ∀ γ ∈ Λ₁, (supp γ).Nonempty) :
    polymerZ (overlap supp) w (Λ₁ ∪ Λ₂) =
      polymerZ (overlap supp) w Λ₁ * polymerZ (overlap supp) w Λ₂ := by
  have hΛdisj : Disjoint Λ₁ Λ₂ := by
    rw [Finset.disjoint_left]
    intro γ h1 h2
    have hd := hdisj γ h1 γ h2
    rcases hne₁ γ h1 with ⟨x, hx⟩
    exact Finset.disjoint_left.mp hd hx hx
  unfold polymerZ
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine (Finset.sum_nbij (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_).symm
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    rcases Finset.mem_filter.mp h1 with ⟨h1p, h1c⟩
    rcases Finset.mem_filter.mp h2 with ⟨h2p, h2c⟩
    have h1s := Finset.mem_powerset.mp h1p
    have h2s := Finset.mem_powerset.mp h2p
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset_union h1s h2s), ?_⟩
    intro γ₁ hg1 γ₂ hg2 hne
    rcases Finset.mem_union.mp hg1 with g1 | g1 <;>
    rcases Finset.mem_union.mp hg2 with g2 | g2
    · exact h1c γ₁ g1 γ₂ g2 hne
    · exact disjoint_not_overlap (hdisj γ₁ (h1s g1) γ₂ (h2s g2))
    · exact disjoint_not_overlap (hdisj γ₂ (h1s g2) γ₁ (h2s g1)).symm
    · exact h2c γ₁ g1 γ₂ g2 hne
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_product.mp hp₁ with ⟨h1, h2⟩
    rcases Finset.mem_product.mp hp₂ with ⟨h3, h4⟩
    have h1s := Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1
    have h2s := Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1
    have h3s := Finset.mem_powerset.mp (Finset.mem_filter.mp h3).1
    have h4s := Finset.mem_powerset.mp (Finset.mem_filter.mp h4).1
    have hfst : p₁.1 = p₂.1 := by
      ext γ
      have hmem : γ ∈ (p₁.1 ∪ p₁.2) ∩ Λ₁ ↔ γ ∈ (p₂.1 ∪ p₂.2) ∩ Λ₁ := by
        dsimp only at heq; rw [heq]
      have hL : (p₁.1 ∪ p₁.2) ∩ Λ₁ = p₁.1 := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨hx, hx1⟩ => hx.resolve_right (fun hx2 => Finset.disjoint_left.mp hΛdisj hx1 (h2s hx2)),
          fun hx => ⟨Or.inl hx, h1s hx⟩⟩
      have hR : (p₂.1 ∪ p₂.2) ∩ Λ₁ = p₂.1 := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨hx, hx1⟩ => hx.resolve_right (fun hx2 => Finset.disjoint_left.mp hΛdisj hx1 (h4s hx2)),
          fun hx => ⟨Or.inl hx, h3s hx⟩⟩
      simpa [hL, hR] using hmem
    have hsnd : p₁.2 = p₂.2 := by
      ext γ
      have hmem : γ ∈ (p₁.1 ∪ p₁.2) ∩ Λ₂ ↔ γ ∈ (p₂.1 ∪ p₂.2) ∩ Λ₂ := by
        dsimp only at heq; rw [heq]
      have hL : (p₁.1 ∪ p₁.2) ∩ Λ₂ = p₁.2 := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨hx, hx2⟩ => hx.resolve_left (fun hx1 => Finset.disjoint_left.mp hΛdisj (h1s hx1) hx2),
          fun hx => ⟨Or.inr hx, h2s hx⟩⟩
      have hR : (p₂.1 ∪ p₂.2) ∩ Λ₂ = p₂.2 := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨hx, hx2⟩ => hx.resolve_left (fun hx1 => Finset.disjoint_left.mp hΛdisj (h3s hx1) hx2),
          fun hx => ⟨Or.inr hx, h4s hx⟩⟩
      simpa [hL, hR] using hmem
    exact Prod.ext hfst hsnd
  · intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSp, hSc⟩
    have hSs := Finset.mem_powerset.mp hSp
    refine ⟨(S ∩ Λ₁, S ∩ Λ₂), ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩
        intro γ₁ h1 γ₂ h2 hne
        exact hSc γ₁ (Finset.mem_inter.mp h1).1 γ₂ (Finset.mem_inter.mp h2).1 hne
      · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩
        intro γ₁ h1 γ₂ h2 hne
        exact hSc γ₁ (Finset.mem_inter.mp h1).1 γ₂ (Finset.mem_inter.mp h2).1 hne
    · ext γ
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS
      · intro hγS
        rcases Finset.mem_union.mp (hSs hγS) with h1 | h2
        · exact Or.inl ⟨hγS, h1⟩
        · exact Or.inr ⟨hγS, h2⟩
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    have h1s := Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1
    have h2s := Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1
    have hdp : Disjoint p.1 p.2 := hΛdisj.mono h1s h2s
    exact (Finset.prod_union hdp).symm

theorem kpLog_disjoint_union {supp : Γ → Finset V} {U : Finset Γ} {w : Γ → ℂ} {c : V → ℝ}
    (hKP : KPCond supp U w c) {Λ₁ Λ₂ : Finset Γ} (h1 : Λ₁ ⊆ U) (h2 : Λ₂ ⊆ U)
    (hdisj : ∀ γ₁ ∈ Λ₁, ∀ γ₂ ∈ Λ₂, Disjoint (supp γ₁) (supp γ₂)) :
    kpLog supp w (Λ₁ ∪ Λ₂) = kpLog supp w Λ₁ + kpLog supp w Λ₂ := by
  have h12 : Λ₁ ∪ Λ₂ ⊆ U := Finset.union_subset h1 h2
  have hcL := kpLog_continuousOn_scale hKP h12
  have hcR := (kpLog_continuousOn_scale hKP h1).add (kpLog_continuousOn_scale hKP h2)
  have h0 : kpLog supp (fun γ => ((0 : ℝ) : ℂ) * w γ) (Λ₁ ∪ Λ₂) =
      kpLog supp (fun γ => ((0 : ℝ) : ℂ) * w γ) Λ₁ +
      kpLog supp (fun γ => ((0 : ℝ) : ℂ) * w γ) Λ₂ := by
    simp only [Complex.ofReal_zero, zero_mul, kpLog_zero_weight, add_zero]
  have hexp : ∀ t ∈ Icc (0 : ℝ) 1,
      Complex.exp (kpLog supp (fun γ => (t : ℂ) * w γ) (Λ₁ ∪ Λ₂)) =
      Complex.exp (kpLog supp (fun γ => (t : ℂ) * w γ) Λ₁ +
        kpLog supp (fun γ => (t : ℂ) * w γ) Λ₂) := by
    intro t ht
    have hKP_t : KPCond supp U (fun γ => (t : ℂ) * w γ) c :=
      hKP.mono_weight fun γ _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    rw [Complex.exp_add, exp_kpLog hKP_t h12, exp_kpLog hKP_t h1, exp_kpLog hKP_t h2]
    exact polymerZ_disjoint_union _ hdisj (fun γ hγ => hKP.1 γ (h1 hγ))
  have hEq := eq_of_continuousOn_exp_eq hcL hcR h0 hexp 1 ⟨zero_le_one, le_rfl⟩
  simpa only [Pi.add_apply, Complex.ofReal_one, one_mul] using hEq

theorem kpLog_ofReal {supp : Γ → Finset V} {U : Finset Γ} {w : Γ → ℝ} {c : V → ℝ}
    (hKP : KPCond supp U (fun γ => (w γ : ℂ)) c) {Λ : Finset Γ} (hΛ : Λ ⊆ U) :
    0 < (polymerZ (overlap supp) (fun γ => (w γ : ℂ)) Λ).re ∧
    kpLog supp (fun γ => (w γ : ℂ)) Λ =
      ((Real.log (polymerZ (overlap supp) (fun γ => (w γ : ℂ)) Λ).re : ℝ) : ℂ) := by
  let ZR : ℝ → ℝ := fun t => (polymerZ (overlap supp) (fun γ => ((t * w γ : ℝ) : ℂ)) Λ).re
  have hZ_eq : ∀ t : ℝ,
      polymerZ (overlap supp) (fun γ => (t : ℂ) * (w γ : ℂ)) Λ = (ZR t : ℂ) := by
    intro t
    have hreal : ∀ S : Finset Γ, ∏ γ ∈ S, ((t : ℂ) * (w γ : ℂ)) =
        (((∏ γ ∈ S, (t * w γ) : ℝ) : ℂ)) := by
      intro S
      push_cast
      rfl
    have hZ_cast : polymerZ (overlap supp) (fun γ => (t : ℂ) * (w γ : ℂ)) Λ =
        (((∑ S ∈ Λ.powerset.filter (PolymerCompat (overlap supp)), ∏ γ ∈ S, (t * w γ) : ℝ) : ℂ)) := by
      unfold polymerZ
      simp_rw [hreal]
      rw [Complex.ofReal_sum]
    have hZR_eq : ZR t = ∑ S ∈ Λ.powerset.filter (PolymerCompat (overlap supp)), ∏ γ ∈ S, (t * w γ) := by
      have h1 : polymerZ (overlap supp) (fun γ => ((t * w γ : ℝ) : ℂ)) Λ =
          (((∑ S ∈ Λ.powerset.filter (PolymerCompat (overlap supp)), ∏ γ ∈ S, (t * w γ) : ℝ) : ℂ)) := by
        simpa [Complex.ofReal_mul] using hZ_cast
      unfold ZR
      rw [h1, Complex.ofReal_re]
    rw [hZ_cast, hZR_eq]
  have hZR_cont : Continuous ZR := by
    unfold ZR polymerZ
    refine Complex.continuous_re.comp ?_
    exact finset_sum_continuous _ _ fun S _ =>
      finset_prod_continuous S _ fun γ _ =>
        Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)
  have hZR_ne : ∀ t ∈ Icc (0 : ℝ) 1, ZR t ≠ 0 := by
    intro t ht h0
    have hKP_t : KPCond supp U (fun γ => (t : ℂ) * (w γ : ℂ)) c :=
      hKP.mono_weight fun γ _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have hne := kp_ne_zero hKP_t hΛ
    rw [hZ_eq t, h0, Complex.ofReal_zero] at hne
    exact hne rfl
  have hZR_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < ZR t := by
    intro t ht
    by_contra hle
    push Not at hle
    have hlt : ZR t < 0 := lt_of_le_of_ne hle (hZR_ne t ht)
    have h0 : ZR 0 = 1 := by
      have := hZ_eq 0
      simp only [Complex.ofReal_zero, zero_mul, polymerZ_zero_weight] at this
      exact_mod_cast this.symm
    have hIVT : (0 : ℝ) ∈ ZR '' Icc (0 : ℝ) t :=
      intermediate_value_Icc' ht.1 (hZR_cont.continuousOn.mono (Icc_subset_Icc_right ht.2))
        ⟨hlt.le, by linarith⟩
    rcases hIVT with ⟨s, hs, hs0⟩
    exact hZR_ne s ⟨hs.1, hs.2.trans ht.2⟩ hs0
  have hpos1 : 0 < (polymerZ (overlap supp) (fun γ => (w γ : ℂ)) Λ).re := by
    have h1 := hZR_pos 1 ⟨zero_le_one, le_rfl⟩
    simpa [ZR] using h1
  refine ⟨hpos1, ?_⟩
  have hc1 := kpLog_continuousOn_scale hKP hΛ
  have hc2 : ContinuousOn (fun t : ℝ => ((Real.log (ZR t) : ℝ) : ℂ)) (Icc 0 1) := by
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    exact Real.continuousOn_log.comp hZR_cont.continuousOn (fun t ht => (hZR_pos t ht).ne')
  have h0 : kpLog supp (fun γ => ((0 : ℝ) : ℂ) * (w γ : ℂ)) Λ =
      ((Real.log (ZR 0) : ℝ) : ℂ) := by
    have hZR0 : ZR 0 = 1 := by
      have := hZ_eq 0
      simp only [Complex.ofReal_zero, zero_mul, polymerZ_zero_weight] at this
      exact_mod_cast this.symm
    simp only [Complex.ofReal_zero, zero_mul, kpLog_zero_weight, hZR0, Real.log_one,
      Complex.ofReal_zero]
  have hexp : ∀ t ∈ Icc (0 : ℝ) 1,
      Complex.exp (kpLog supp (fun γ => (t : ℂ) * (w γ : ℂ)) Λ) =
      Complex.exp ((Real.log (ZR t) : ℝ) : ℂ) := by
    intro t ht
    have hKP_t : KPCond supp U (fun γ => (t : ℂ) * (w γ : ℂ)) c :=
      hKP.mono_weight fun γ _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    rw [exp_kpLog hKP_t hΛ, hZ_eq t, ← Complex.ofReal_exp, Real.exp_log (hZR_pos t ht)]
  have hEq := eq_of_continuousOn_exp_eq hc1 hc2 h0 hexp 1 ⟨zero_le_one, le_rfl⟩
  simpa [ZR] using hEq

omit [Fintype V] in

lemma polymerZ_insert_eq {supp : Γ → Finset V} (w : Γ → ℂ) {M : Finset Γ} {γ : Γ}
    (hnot : γ ∉ M) :
    polymerZ (overlap supp) w (insert γ M) =
      polymerZ (overlap supp) w M +
      w γ * polymerZ (overlap supp) w (avoid supp M (supp γ)) := by
  unfold polymerZ
  let F := (insert γ M).powerset.filter (PolymerCompat (overlap supp))
  rw [← Finset.sum_filter_add_sum_filter_not F (fun S => γ ∉ S)]
  congr 1
  · congr 1
    ext S
    simp only [F, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hS, hC⟩, hγS⟩
      refine ⟨fun x hx => ?_, hC⟩
      rcases Finset.mem_insert.mp (hS hx) with rfl | hxM
      · exact False.elim (hγS hx)
      · exact hxM
    · rintro ⟨hS, hC⟩
      exact ⟨⟨fun x hx => Finset.mem_insert_of_mem (hS hx), hC⟩, fun h => hnot (hS h)⟩
  · rw [Finset.mul_sum]
    refine (Finset.sum_nbij (fun T => insert γ T) ?_ ?_ ?_ ?_).symm
    · intro T hT
      rcases Finset.mem_filter.mp hT with ⟨hTp, hTc⟩
      have hTs := Finset.mem_powerset.mp hTp
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mp (hTs hxT)).1
      · intro γ₁ h1 γ₂ h2 hne
        rcases Finset.mem_insert.mp h1 with rfl | h1T <;>
        rcases Finset.mem_insert.mp h2 with rfl | h2T
        · exact False.elim (hne rfl)
        · exact disjoint_not_overlap (Finset.mem_filter.mp (hTs h2T)).2.symm
        · exact disjoint_not_overlap (Finset.mem_filter.mp (hTs h1T)).2
        · exact hTc γ₁ h1T γ₂ h2T hne
      · simp
    · intro T₁ hT₁ T₂ hT₂ heq
      have h1s := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₁).1
      have h2s := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₂).1
      have h1not : γ ∉ T₁ := fun h => hnot (Finset.mem_filter.mp (h1s h)).1
      have h2not : γ ∉ T₂ := fun h => hnot (Finset.mem_filter.mp (h2s h)).1
      have := congrArg (fun S => S.erase γ) heq
      simpa [Finset.erase_insert h1not, Finset.erase_insert h2not] using this
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSF, hnotγ⟩
      rcases Finset.mem_filter.mp hSF with ⟨hSp, hSc⟩
      have hSs := Finset.mem_powerset.mp hSp
      have hγS : γ ∈ S := by simpa using hnotγ
      refine ⟨S.erase γ, ?_, Finset.insert_erase hγS⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_erase.mp hx with ⟨hne, hxS⟩
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · rcases Finset.mem_insert.mp (hSs hxS) with rfl | hxM
          · exact False.elim (hne rfl)
          · exact hxM
        · rw [Finset.disjoint_iff_inter_eq_empty]
          exact Finset.not_nonempty_iff_eq_empty.mp (hSc x hxS γ hγS hne)
      · intro γ₁ h1 γ₂ h2 hne
        exact hSc γ₁ (Finset.mem_of_mem_erase h1) γ₂ (Finset.mem_of_mem_erase h2) hne
    · intro T hT
      have hTs := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
      have hTnot : γ ∉ T := fun h => hnot (Finset.mem_filter.mp (hTs h)).1
      exact (Finset.prod_insert hTnot).symm

theorem kpLog_sub_subset_le {supp : Γ → Finset V} {U : Finset Γ} {w : Γ → ℂ} {c : V → ℝ}
    (hKP : KPCond supp U w c) {Λ₀ Λ : Finset Γ} (hsub : Λ₀ ⊆ Λ) (hΛ : Λ ⊆ U)
    (hsmall : ∀ γ ∈ Λ \ Λ₀, ‖w γ‖ * Real.exp (∑ y ∈ supp γ, c y) ≤ 1 / 2) :
    ‖kpLog supp w Λ - kpLog supp w Λ₀‖ ≤
      2 * ∑ γ ∈ Λ \ Λ₀, ‖w γ‖ * Real.exp (∑ y ∈ supp γ, c y) := by
  have hsingle : ∀ (M : Finset Γ) (γ : Γ), M ⊆ U → γ ∈ U → γ ∉ M →
      ‖w γ‖ * Real.exp (∑ y ∈ supp γ, c y) ≤ 1 / 2 →
      ‖kpLog supp w (insert γ M) - kpLog supp w M‖ ≤
        2 * (‖w γ‖ * Real.exp (∑ y ∈ supp γ, c y)) := by
    intro M γ hMU hγU hnot hγs
    have hMi : insert γ M ⊆ U := Finset.insert_subset hγU hMU
    have hrat_diff : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖polymerZ (overlap supp) (fun γ' => (t : ℂ) * w γ') (insert γ M) /
          polymerZ (overlap supp) (fun γ' => (t : ℂ) * w γ') M - 1‖ ≤
        ‖w γ‖ * Real.exp (∑ y ∈ supp γ, c y) := by
      intro t ht
      have hKP_t : KPCond supp U (fun γ' => (t : ℂ) * w γ') c :=
        hKP.mono_weight fun γ' _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
          exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      have hZM_ne := kp_ne_zero hKP_t hMU
      rw [polymerZ_insert_eq _ hnot, add_div, div_self hZM_ne, add_sub_cancel_left,
        mul_div_assoc, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      have hrat := kp_avoid_ratio_le hKP_t hMU (supp γ)
      have h1 : t * ‖w γ‖ ≤ ‖w γ‖ := mul_le_of_le_one_left (norm_nonneg _) ht.2
      exact mul_le_mul h1 hrat (norm_nonneg _) (norm_nonneg _)

    have hc1 : ContinuousOn (fun t : ℝ =>
        kpLog supp (fun γ' => (t : ℂ) * w γ') (insert γ M) -
        kpLog supp (fun γ' => (t : ℂ) * w γ') M) (Icc 0 1) :=
      (kpLog_continuousOn_scale hKP hMi).sub (kpLog_continuousOn_scale hKP hMU)
    have hc2 : ContinuousOn (fun t : ℝ =>
        Complex.log (polymerZ (overlap supp) (fun γ' => (t : ℂ) * w γ') (insert γ M) /
          polymerZ (overlap supp) (fun γ' => (t : ℂ) * w γ') M)) (Icc 0 1) := by
      intro t ht
      have hKP_t : KPCond supp U (fun γ' => (t : ℂ) * w γ') c :=
        hKP.mono_weight fun γ' _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
          exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      have hZM_ne := kp_ne_zero hKP_t hMU
      have hcA : Continuous (fun s : ℝ =>
          polymerZ (overlap supp) (fun γ' => (s : ℂ) * w γ') (insert γ M)) := by
        unfold polymerZ
        exact finset_sum_continuous _ _ fun _ _ =>
          finset_prod_continuous _ _ fun _ _ => Complex.continuous_ofReal.mul continuous_const
      have hcB : Continuous (fun s : ℝ =>
          polymerZ (overlap supp) (fun γ' => (s : ℂ) * w γ') M) := by
        unfold polymerZ
        exact finset_sum_continuous _ _ fun _ _ =>
          finset_prod_continuous _ _ fun _ _ => Complex.continuous_ofReal.mul continuous_const
      have hslit : polymerZ (overlap supp) (fun γ' => (t : ℂ) * w γ') (insert γ M) /
          polymerZ (overlap supp) (fun γ' => (t : ℂ) * w γ') M ∈ Complex.slitPlane :=
        mem_slitPlane_of_norm_sub_one_lt (lt_of_le_of_lt (hrat_diff t ht) (by linarith))
      have hlog_at : ContinuousAt Complex.log
          (polymerZ (overlap supp) (fun γ' => (t : ℂ) * w γ') (insert γ M) /
            polymerZ (overlap supp) (fun γ' => (t : ℂ) * w γ') M) :=
        ((hasDerivAt_id _).clog hslit).continuousAt
      have hrat_c : ContinuousAt (fun s : ℝ =>
          polymerZ (overlap supp) (fun γ' => (s : ℂ) * w γ') (insert γ M) /
          polymerZ (overlap supp) (fun γ' => (s : ℂ) * w γ') M) t :=
        hcA.continuousAt.div hcB.continuousAt hZM_ne
      exact (ContinuousAt.comp (g := Complex.log)
        (f := fun s : ℝ =>
          polymerZ (overlap supp) (fun γ' => (s : ℂ) * w γ') (insert γ M) /
          polymerZ (overlap supp) (fun γ' => (s : ℂ) * w γ') M)
        hlog_at hrat_c).continuousWithinAt
    have h0 : kpLog supp (fun γ' => ((0 : ℝ) : ℂ) * w γ') (insert γ M) -
        kpLog supp (fun γ' => ((0 : ℝ) : ℂ) * w γ') M =
        Complex.log (polymerZ (overlap supp) (fun γ' => ((0 : ℝ) : ℂ) * w γ') (insert γ M) /
          polymerZ (overlap supp) (fun γ' => ((0 : ℝ) : ℂ) * w γ') M) := by
      simp only [Complex.ofReal_zero, zero_mul, kpLog_zero_weight, sub_self,
        polymerZ_zero_weight, div_one, Complex.log_one]
    have hexp : ∀ t ∈ Icc (0 : ℝ) 1,
        Complex.exp (kpLog supp (fun γ' => (t : ℂ) * w γ') (insert γ M) -
          kpLog supp (fun γ' => (t : ℂ) * w γ') M) =
        Complex.exp (Complex.log
          (polymerZ (overlap supp) (fun γ' => (t : ℂ) * w γ') (insert γ M) /
            polymerZ (overlap supp) (fun γ' => (t : ℂ) * w γ') M)) := by
      intro t ht
      have hKP_t : KPCond supp U (fun γ' => (t : ℂ) * w γ') c :=
        hKP.mono_weight fun γ' _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
          exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      rw [Complex.exp_sub, exp_kpLog hKP_t hMi, exp_kpLog hKP_t hMU,
        Complex.exp_log (div_ne_zero (kp_ne_zero hKP_t hMi) (kp_ne_zero hKP_t hMU))]
    have hEq := eq_of_continuousOn_exp_eq hc1 hc2 h0 hexp 1 ⟨zero_le_one, le_rfl⟩
    simp only [Complex.ofReal_one, one_mul] at hEq
    rw [hEq]
    set ζ := polymerZ (overlap supp) w (insert γ M) / polymerZ (overlap supp) w M - 1
    have hζ : ‖ζ‖ ≤ ‖w γ‖ * Real.exp (∑ y ∈ supp γ, c y) := by
      simpa [ζ] using hrat_diff 1 ⟨zero_le_one, le_rfl⟩
    have heq1 : polymerZ (overlap supp) w (insert γ M) / polymerZ (overlap supp) w M = 1 + ζ := by
      ring
    rw [heq1]
    exact (norm_clog_one_add_le_two_mul (hζ.trans hγs)).trans
      (mul_le_mul_of_nonneg_left hζ (by norm_num))

  have haux : ∀ S : Finset Γ, Disjoint S Λ₀ → S ∪ Λ₀ ⊆ U →
      (∀ γ ∈ S, ‖w γ‖ * Real.exp (∑ y ∈ supp γ, c y) ≤ 1 / 2) →
      ‖kpLog supp w (S ∪ Λ₀) - kpLog supp w Λ₀‖ ≤
        2 * ∑ γ ∈ S, ‖w γ‖ * Real.exp (∑ y ∈ supp γ, c y) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ _ _
      simp
    | insert γ S' hγS' ih =>
      intro hdisj hSU hsm
      have hdisj' : Disjoint S' Λ₀ :=
        Finset.disjoint_of_subset_left (Finset.subset_insert _ _) hdisj
      have hS'U : S' ∪ Λ₀ ⊆ U :=
        (Finset.union_subset_union_left (Finset.subset_insert _ _)).trans hSU
      have hγU : γ ∈ U := hSU (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
      have hγnot : γ ∉ S' ∪ Λ₀ := by
        intro hmem
        rcases Finset.mem_union.mp hmem with h1 | h2
        · exact hγS' h1
        · exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_self _ _) h2
      have h1 := hsingle (S' ∪ Λ₀) γ hS'U hγU hγnot (hsm γ (Finset.mem_insert_self _ _))
      have h2 := ih hdisj' hS'U (fun x hx => hsm x (Finset.mem_insert_of_mem hx))
      rw [Finset.insert_union, Finset.sum_insert hγS', mul_add]
      calc ‖kpLog supp w (insert γ (S' ∪ Λ₀)) - kpLog supp w Λ₀‖
          = ‖(kpLog supp w (insert γ (S' ∪ Λ₀)) - kpLog supp w (S' ∪ Λ₀)) +
              (kpLog supp w (S' ∪ Λ₀) - kpLog supp w Λ₀)‖ := by ring_nf
        _ ≤ ‖kpLog supp w (insert γ (S' ∪ Λ₀)) - kpLog supp w (S' ∪ Λ₀)‖ +
              ‖kpLog supp w (S' ∪ Λ₀) - kpLog supp w Λ₀‖ := norm_add_le _ _
        _ ≤ 2 * (‖w γ‖ * Real.exp (∑ y ∈ supp γ, c y)) +
              2 * ∑ x ∈ S', ‖w x‖ * Real.exp (∑ y ∈ supp x, c y) := add_le_add h1 h2
  have hunion : (Λ \ Λ₀) ∪ Λ₀ = Λ := Finset.sdiff_union_of_subset hsub
  have hres := haux (Λ \ Λ₀) Finset.sdiff_disjoint (hunion.symm ▸ hΛ) hsmall
  rwa [hunion] at hres

end CanonicalLog

section MobiusAndSchwarz

variable {V Γ : Type*} [Fintype V] [DecidableEq V] [DecidableEq Γ]

def kpCluster (supp : Γ → Finset V) (w : Γ → ℂ) (Λ : Finset Γ) (A : Finset V) : ℂ :=
  ∑ B ∈ A.powerset, ((-1 : ℂ) ^ (A.card - B.card)) * kpLog supp w (inside supp Λ B)

lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (S : Finset α) :
    ∑ C ∈ S.powerset, ((-1 : ℂ) ^ C.card) = if S = ∅ then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S' ha ih =>
    have hdisj : Disjoint S'.powerset (S'.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro C hC1 hC2
      rcases Finset.mem_image.mp hC2 with ⟨D, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hC1 (Finset.mem_insert_self a D))
    have hinj : Set.InjOn (insert a) (S'.powerset : Set (Finset α)) := by
      intro D₁ hD₁ D₂ hD₂ heq
      have h1 : a ∉ D₁ := fun h => ha (Finset.mem_powerset.mp hD₁ h)
      have h2 : a ∉ D₂ := fun h => ha (Finset.mem_powerset.mp hD₂ h)
      have := congrArg (fun X => X.erase a) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
    have hneg : ∑ D ∈ S'.powerset, ((-1 : ℂ) ^ (insert a D).card) =
        -(∑ D ∈ S'.powerset, ((-1 : ℂ) ^ D.card)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun D hD => ?_
      have hnot : a ∉ D := fun h => ha (Finset.mem_powerset.mp hD h)
      rw [Finset.card_insert_of_notMem hnot, pow_succ]
      ring
    rw [hneg, add_neg_cancel]
    exact (ite_eq_right_iff.mpr fun h => False.elim ((Finset.insert_nonempty a S').ne_empty h)).symm

lemma sum_neg_one_pow_sdiff_eq_ite {α : Type*} [DecidableEq α] {U A : Finset α} (hUA : U ⊆ A) :
    ∑ B ∈ A.powerset.filter (fun B => U ⊆ B), ((-1 : ℂ) ^ (A.card - B.card)) =
      if U = A then 1 else 0 := by
  have hbij : ∑ B ∈ A.powerset.filter (fun B => U ⊆ B), ((-1 : ℂ) ^ (A.card - B.card)) =
      ∑ C ∈ (A \ U).powerset, ((-1 : ℂ) ^ C.card) := by
    refine Finset.sum_nbij (fun B => A \ B) ?_ ?_ ?_ ?_
    · intro B hB
      rcases Finset.mem_filter.mp hB with ⟨_, hUB⟩
      exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff Finset.Subset.rfl hUB)
    · intro B₁ hB₁ B₂ hB₂ heq
      have h1 : B₁ ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hB₁).1
      have h2 : B₂ ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hB₂).1
      have := congrArg (fun C => A \ C) heq
      simpa [Finset.sdiff_sdiff_eq_self h1, Finset.sdiff_sdiff_eq_self h2] using this
    · intro C hC
      have hCs : C ⊆ A \ U := Finset.mem_powerset.mp hC
      have hCA : C ⊆ A := hCs.trans Finset.sdiff_subset
      refine ⟨A \ C, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩,
        Finset.sdiff_sdiff_eq_self hCA⟩
      intro x hxU
      refine Finset.mem_sdiff.mpr ⟨hUA hxU, fun hxC => ?_⟩
      exact (Finset.mem_sdiff.mp (hCs hxC)).2 hxU
    · intro B hB
      have hBA : B ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1
      rw [Finset.card_sdiff_of_subset hBA]
  rw [hbij, sum_powerset_neg_one_pow]
  have hiff : A \ U = ∅ ↔ U = A := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    exact ⟨fun h => Finset.Subset.antisymm hUA h, fun h => h ▸ Finset.Subset.rfl⟩
  simp only [hiff]

omit [DecidableEq Γ] in

theorem kpLog_eq_sum_kpCluster (supp : Γ → Finset V) (w : Γ → ℂ) (Λ : Finset Γ) :
    kpLog supp w Λ = ∑ A ∈ (Finset.univ : Finset V).powerset, kpCluster supp w Λ A := by
  unfold kpCluster
  have hswap :
      ∑ A ∈ (Finset.univ : Finset V).powerset,
        ∑ B ∈ A.powerset, ((-1 : ℂ) ^ (A.card - B.card)) * kpLog supp w (inside supp Λ B) =
      ∑ B ∈ (Finset.univ : Finset V).powerset,
        (∑ A ∈ (Finset.univ : Finset V).powerset.filter (fun A => B ⊆ A),
          ((-1 : ℂ) ^ (A.card - B.card))) * kpLog supp w (inside supp Λ B) := by
    have h1 :
        ∑ A ∈ (Finset.univ : Finset V).powerset,
          ∑ B ∈ A.powerset, ((-1 : ℂ) ^ (A.card - B.card)) * kpLog supp w (inside supp Λ B) =
        ∑ A ∈ (Finset.univ : Finset V).powerset,
          ∑ B ∈ (Finset.univ : Finset V).powerset,
            if B ⊆ A then ((-1 : ℂ) ^ (A.card - B.card)) * kpLog supp w (inside supp Λ B) else 0 := by
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext B
      simp [Finset.mem_filter, Finset.mem_powerset]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    split_ifs <;> simp
  have hinner : ∀ B ∈ (Finset.univ : Finset V).powerset,
      ∑ A ∈ (Finset.univ : Finset V).powerset.filter (fun A => B ⊆ A),
        ((-1 : ℂ) ^ (A.card - B.card)) = if B = Finset.univ then 1 else 0 := by
    intro B _
    have hbij :
        ∑ A ∈ (Finset.univ : Finset V).powerset.filter (fun A => B ⊆ A),
          ((-1 : ℂ) ^ (A.card - B.card)) =
        ∑ C ∈ ((Finset.univ : Finset V) \ B).powerset, ((-1 : ℂ) ^ C.card) := by
      refine Finset.sum_nbij (fun A => A \ B) ?_ ?_ ?_ ?_
      · intro A _
        exact Finset.mem_powerset.mpr
          (Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl)
      · intro A₁ hA₁ A₂ hA₂ heq
        have h1 : B ⊆ A₁ := (Finset.mem_filter.mp hA₁).2
        have h2 : B ⊆ A₂ := (Finset.mem_filter.mp hA₂).2
        have := congrArg (fun C => C ∪ B) heq
        simpa [Finset.sdiff_union_of_subset h1, Finset.sdiff_union_of_subset h2] using this
      · intro C hC
        have hCs : C ⊆ Finset.univ \ B := Finset.mem_powerset.mp hC
        have hdisj : Disjoint C B :=
          Finset.disjoint_of_subset_left hCs Finset.sdiff_disjoint
        refine ⟨C ∪ B, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
          Finset.subset_union_right⟩, Finset.union_sdiff_cancel_right hdisj⟩
      · intro A hA
        have hBA : B ⊆ A := (Finset.mem_filter.mp hA).2
        rw [Finset.card_sdiff_of_subset hBA]
    rw [hbij, sum_powerset_neg_one_pow]
    have hiff : (Finset.univ : Finset V) \ B = ∅ ↔ B = Finset.univ := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun h => Finset.Subset.antisymm (Finset.subset_univ _) h,
        fun h => h ▸ Finset.Subset.rfl⟩
    simp only [hiff]
  rw [hswap]
  have heq_sum :
      ∑ B ∈ (Finset.univ : Finset V).powerset,
        (∑ A ∈ (Finset.univ : Finset V).powerset.filter (fun A => B ⊆ A),
          ((-1 : ℂ) ^ (A.card - B.card))) * kpLog supp w (inside supp Λ B) =
      ∑ B ∈ (Finset.univ : Finset V).powerset,
        (if B = Finset.univ then 1 else 0) * kpLog supp w (inside supp Λ B) :=
    Finset.sum_congr rfl fun B hB => by rw [hinner B hB]
  rw [heq_sum]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_powerset,
    Finset.Subset.rfl, ↓reduceIte]
  have hinside_univ : inside supp Λ Finset.univ = Λ := by
    ext γ; simp [inside]
  rw [hinside_univ]

theorem kpCluster_eq_zero_of_disconnected {supp : Γ → Finset V} {U : Finset Γ} {w : Γ → ℂ}
    {c : V → ℝ} (hKP : KPCond supp U w c) {Λ : Finset Γ} (hΛ : Λ ⊆ U)
    {A A₁ A₂ : Finset V} (hA : A = A₁ ∪ A₂) (hdisj : Disjoint A₁ A₂)
    (hne₁ : A₁.Nonempty) (hne₂ : A₂.Nonempty)
    (hsplit : ∀ γ ∈ inside supp Λ A, supp γ ⊆ A₁ ∨ supp γ ⊆ A₂) :
    kpCluster supp w Λ A = 0 := by
  unfold kpCluster
  have hbij :
      ∑ B ∈ A.powerset, ((-1 : ℂ) ^ (A.card - B.card)) * kpLog supp w (inside supp Λ B) =
      ∑ p ∈ A₁.powerset ×ˢ A₂.powerset,
        ((-1 : ℂ) ^ (A₁.card - p.1.card)) * ((-1 : ℂ) ^ (A₂.card - p.2.card)) *
          (kpLog supp w (inside supp Λ p.1) + kpLog supp w (inside supp Λ p.2)) := by
    refine (Finset.sum_nbij (fun p : Finset V × Finset V => p.1 ∪ p.2) ?_ ?_ ?_ ?_).symm
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      rw [hA]
      exact Finset.mem_powerset.mpr
        (Finset.union_subset_union (Finset.mem_powerset.mp h1) (Finset.mem_powerset.mp h2))
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_product.mp hp₁ with ⟨h1, h2⟩
      rcases Finset.mem_product.mp hp₂ with ⟨h3, h4⟩
      have h1s := Finset.mem_powerset.mp h1
      have h2s := Finset.mem_powerset.mp h2
      have h3s := Finset.mem_powerset.mp h3
      have h4s := Finset.mem_powerset.mp h4
      have hfst : p₁.1 = p₂.1 := by
        have := congrArg (fun X => X ∩ A₁) heq
        simp only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h1s,
          Finset.inter_eq_left.mpr h3s,
          Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left h2s hdisj.symm),
          Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left h4s hdisj.symm),
          Finset.union_empty] at this
        exact this
      have hsnd : p₁.2 = p₂.2 := by
        have := congrArg (fun X => X ∩ A₂) heq
        simp only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h2s,
          Finset.inter_eq_left.mpr h4s,
          Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left h1s hdisj),
          Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left h3s hdisj),
          Finset.empty_union] at this
        exact this
      exact Prod.ext hfst hsnd
    · intro B hB
      have hBA : B ⊆ A₁ ∪ A₂ := hA ▸ Finset.mem_powerset.mp hB
      refine ⟨(B ∩ A₁, B ∩ A₂), Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
        Finset.mem_powerset.mpr Finset.inter_subset_right⟩, ?_⟩
      dsimp only
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hBA]
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      have h1s := Finset.mem_powerset.mp h1
      have h2s := Finset.mem_powerset.mp h2
      have hpdisj : Disjoint p.1 p.2 := hdisj.mono h1s h2s
      have hcardA : A.card = A₁.card + A₂.card := by rw [hA, Finset.card_union_of_disjoint hdisj]
      have hcardB : (p.1 ∪ p.2).card = p.1.card + p.2.card := Finset.card_union_of_disjoint hpdisj
      have hle1 : p.1.card ≤ A₁.card := Finset.card_le_card h1s
      have hle2 : p.2.card ≤ A₂.card := Finset.card_le_card h2s
      have hpow : ((-1 : ℂ) ^ (A.card - (p.1 ∪ p.2).card)) =
          ((-1 : ℂ) ^ (A₁.card - p.1.card)) * ((-1 : ℂ) ^ (A₂.card - p.2.card)) := by
        rw [hcardA, hcardB, ← pow_add]
        congr 1
        omega
      have hinside_union : inside supp Λ (p.1 ∪ p.2) = inside supp Λ p.1 ∪ inside supp Λ p.2 := by
        ext γ
        simp only [inside, Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hγΛ, hsub⟩
          have hγA : γ ∈ inside supp Λ A := Finset.mem_filter.mpr ⟨hγΛ,
            hsub.trans (hA ▸ Finset.union_subset_union h1s h2s)⟩
          rcases hsplit γ hγA with hA1 | hA2
          · left
            refine ⟨hγΛ, fun x hx => ?_⟩
            rcases Finset.mem_union.mp (hsub hx) with hx1 | hx2
            · exact hx1
            · exact False.elim (Finset.disjoint_left.mp hdisj (hA1 hx) (h2s hx2))
          · right
            refine ⟨hγΛ, fun x hx => ?_⟩
            rcases Finset.mem_union.mp (hsub hx) with hx1 | hx2
            · exact False.elim (Finset.disjoint_left.mp hdisj (h1s hx1) (hA2 hx))
            · exact hx2
        · rintro (⟨hγΛ, h1'⟩ | ⟨hγΛ, h2'⟩)
          · exact ⟨hγΛ, h1'.trans Finset.subset_union_left⟩
          · exact ⟨hγΛ, h2'.trans Finset.subset_union_right⟩
      have hkp_add :
          kpLog supp w (inside supp Λ (p.1 ∪ p.2)) =
          kpLog supp w (inside supp Λ p.1) + kpLog supp w (inside supp Λ p.2) := by
        rw [hinside_union]
        refine kpLog_disjoint_union hKP ((inside_subset _ _ _).trans hΛ)
          ((inside_subset _ _ _).trans hΛ) ?_
        intro γ₁ hγ₁ γ₂ hγ₂
        exact hpdisj.mono (Finset.mem_filter.mp hγ₁).2 (Finset.mem_filter.mp hγ₂).2
      rw [hpow, hkp_add]
  rw [hbij, Finset.sum_product]
  have hsum1 : ∑ B₁ ∈ A₁.powerset, ((-1 : ℂ) ^ (A₁.card - B₁.card)) = 0 := by
    have h := sum_neg_one_pow_sdiff_eq_ite (Finset.empty_subset A₁)
    have hfilt : A₁.powerset.filter (fun B => ∅ ⊆ B) = A₁.powerset := by
      ext B; simp
    rw [hfilt, ite_eq_right_iff.mpr fun h0 => False.elim (hne₁.ne_empty h0.symm)] at h
    exact h
  have hsum2 : ∑ B₂ ∈ A₂.powerset, ((-1 : ℂ) ^ (A₂.card - B₂.card)) = 0 := by
    have h := sum_neg_one_pow_sdiff_eq_ite (Finset.empty_subset A₂)
    have hfilt : A₂.powerset.filter (fun B => ∅ ⊆ B) = A₂.powerset := by
      ext B; simp
    rw [hfilt, ite_eq_right_iff.mpr fun h0 => False.elim (hne₂.ne_empty h0.symm)] at h
    exact h
  have hsplit_sum :
      ∑ B₁ ∈ A₁.powerset, ∑ B₂ ∈ A₂.powerset,
        ((-1 : ℂ) ^ (A₁.card - B₁.card)) * ((-1 : ℂ) ^ (A₂.card - B₂.card)) *
          (kpLog supp w (inside supp Λ B₁) + kpLog supp w (inside supp Λ B₂)) =
      (∑ B₁ ∈ A₁.powerset, ((-1 : ℂ) ^ (A₁.card - B₁.card)) * kpLog supp w (inside supp Λ B₁)) *
        (∑ B₂ ∈ A₂.powerset, ((-1 : ℂ) ^ (A₂.card - B₂.card))) +
      (∑ B₁ ∈ A₁.powerset, ((-1 : ℂ) ^ (A₁.card - B₁.card))) *
        (∑ B₂ ∈ A₂.powerset, ((-1 : ℂ) ^ (A₂.card - B₂.card)) * kpLog supp w (inside supp Λ B₂)) := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun B₁ _ => Finset.sum_congr rfl fun B₂ _ => by ring
  rw [hsplit_sum, hsum1, hsum2, mul_zero, zero_mul, add_zero]

def scaleW (supp : Γ → Finset V) (w : Γ → ℂ) (ζ : ℂ) (γ : Γ) : ℂ :=
  ζ ^ (supp γ).card * w γ

omit [Fintype V] [DecidableEq V] [DecidableEq Γ] in
lemma scaleW_one (supp : Γ → Finset V) (w : Γ → ℂ) : scaleW supp w 1 = w := by
  funext γ; simp [scaleW]

theorem kpCluster_small_bound {supp : Γ → Finset V} {U : Finset Γ} {w : Γ → ℂ} {c : V → ℝ}
    (hKP : KPCond supp U w c) {Λ : Finset Γ} (hΛ : Λ ⊆ U) (A : Finset V) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ ζ : ℂ, ‖ζ‖ < δ →
      ‖kpCluster supp (scaleW supp w ζ) Λ A‖ ≤ C * ‖ζ‖ ^ A.card := by
  let M₀ : ℝ := ∑ S ∈ Λ.powerset, ∏ γ ∈ S, ‖w γ‖
  have hM₀_ge1 : 1 ≤ M₀ := by
    have hmem : (∅ : Finset Γ) ∈ Λ.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
    have h1 : (1 : ℝ) = ∏ γ ∈ (∅ : Finset Γ), ‖w γ‖ := by simp
    rw [h1]
    exact Finset.single_le_sum (f := fun S => ∏ γ ∈ S, ‖w γ‖)
      (fun S _ => Finset.prod_nonneg fun γ _ => norm_nonneg (w γ)) hmem
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one hM₀_ge1
  let δ : ℝ := 1 / (2 * M₀)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le1 : δ ≤ 1 := by
    unfold δ
    rw [div_le_one (by positivity)]
    linarith

  have hZ_sub_le : ∀ (B : Finset V) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      ∀ ζ : ℂ, ‖ζ‖ ≤ 1 →
        ‖polymerZ (overlap supp) (fun γ => (t : ℂ) * scaleW supp w ζ γ) (inside supp Λ B) - 1‖ ≤
          M₀ * ‖ζ‖ := by
    intro B t ht ζ hζ1
    have hsplit_empty :
        polymerZ (overlap supp) (fun γ => (t : ℂ) * scaleW supp w ζ γ) (inside supp Λ B) - 1 =
        ∑ S ∈ ((inside supp Λ B).powerset.filter (PolymerCompat (overlap supp))).erase ∅,
          ∏ γ ∈ S, ((t : ℂ) * scaleW supp w ζ γ) := by
      unfold polymerZ
      have hmem : (∅ : Finset Γ) ∈ (inside supp Λ B).powerset.filter (PolymerCompat (overlap supp)) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩
        intro γ₁ h1; exact False.elim (Finset.notMem_empty _ h1)
      rw [← Finset.add_sum_erase _ _ hmem, Finset.prod_empty, add_sub_cancel_left]
    rw [hsplit_empty]
    calc ‖∑ S ∈ ((inside supp Λ B).powerset.filter (PolymerCompat (overlap supp))).erase ∅,
            ∏ γ ∈ S, ((t : ℂ) * scaleW supp w ζ γ)‖
        ≤ ∑ S ∈ ((inside supp Λ B).powerset.filter (PolymerCompat (overlap supp))).erase ∅,
            ‖∏ γ ∈ S, ((t : ℂ) * scaleW supp w ζ γ)‖ := norm_sum_le _ _
      _ ≤ ∑ S ∈ ((inside supp Λ B).powerset.filter (PolymerCompat (overlap supp))).erase ∅,
            (∏ γ ∈ S, ‖w γ‖) * ‖ζ‖ := by
          refine Finset.sum_le_sum fun S hS => ?_
          have hSne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp (Finset.ne_of_mem_erase hS)
          have hSsub : S ⊆ Λ := (Finset.mem_powerset.mp (Finset.mem_filter.mp
            (Finset.mem_of_mem_erase hS)).1).trans (inside_subset _ _ _)
          rw [norm_prod]
          have hterm : ∀ γ ∈ S, ‖(t : ℂ) * scaleW supp w ζ γ‖ ≤ ‖ζ‖ ^ (supp γ).card * ‖w γ‖ := by
            intro γ _
            unfold scaleW
            rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1]
            have h1 : t * (‖ζ‖ ^ (supp γ).card * ‖w γ‖) ≤ 1 * (‖ζ‖ ^ (supp γ).card * ‖w γ‖) :=
              mul_le_mul_of_nonneg_right ht.2 (by positivity)
            simpa using h1
          calc ∏ γ ∈ S, ‖(t : ℂ) * scaleW supp w ζ γ‖
              ≤ ∏ γ ∈ S, (‖ζ‖ ^ (supp γ).card * ‖w γ‖) := by
                gcongr with γ hγ
                exact hterm γ hγ
            _ = (∏ γ ∈ S, ‖ζ‖ ^ (supp γ).card) * (∏ γ ∈ S, ‖w γ‖) := Finset.prod_mul_distrib
            _ = ‖ζ‖ ^ (∑ γ ∈ S, (supp γ).card) * (∏ γ ∈ S, ‖w γ‖) := by rw [Finset.prod_pow_eq_pow_sum]
            _ ≤ ‖ζ‖ ^ 1 * (∏ γ ∈ S, ‖w γ‖) := by
                refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
                rcases hSne with ⟨γ₀, hγ₀⟩
                have h1le : 1 ≤ ∑ γ ∈ S, (supp γ).card := by
                  have hcard_pos : 1 ≤ (supp γ₀).card :=
                    Finset.card_pos.mpr (hKP.1 γ₀ (hΛ (hSsub hγ₀)))
                  exact hcard_pos.trans
                    (Finset.single_le_sum (f := fun γ => (supp γ).card)
                      (fun _ _ => Nat.zero_le _) hγ₀)
                exact pow_le_pow_of_le_one (norm_nonneg _) hζ1 h1le
            _ = (∏ γ ∈ S, ‖w γ‖) * ‖ζ‖ := by rw [pow_one, mul_comm]
      _ ≤ (∑ S ∈ Λ.powerset, ∏ γ ∈ S, ‖w γ‖) * ‖ζ‖ := by
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_
            (fun _ _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)
          intro S hS
          exact Finset.mem_powerset.mpr ((Finset.mem_powerset.mp (Finset.mem_filter.mp
            (Finset.mem_of_mem_erase hS)).1).trans (inside_subset _ _ _))

  let F : Finset V → Finset (Finset Γ) := fun B =>
    ((inside supp Λ B).powerset.filter (PolymerCompat (overlap supp))).erase ∅
  have hPn_bound : ∀ n : ℕ, ∃ Cn ≥ 0, ∀ ζ : ℂ, ‖ζ‖ ≤ 1 →
      ‖∑ B ∈ A.powerset, ((-1 : ℂ) ^ (A.card - B.card)) *
        (polymerZ (overlap supp) (scaleW supp w ζ) (inside supp Λ B) - 1) ^ n‖ ≤
      Cn * ‖ζ‖ ^ A.card := by
    intro n
    let Tuples := Fintype.piFinset (fun _ : Fin n => F A)
    let suppUnion : (Fin n → Finset Γ) → Finset V := fun σ =>
      Finset.univ.biUnion fun j : Fin n => (σ j).biUnion supp
    refine ⟨∑ σ ∈ Tuples, ∏ j : Fin n, ∏ γ ∈ σ j, ‖w γ‖,
      Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
        Finset.prod_nonneg fun _ _ => norm_nonneg _, fun ζ hζ1 => ?_⟩
    have hZB_pow : ∀ B ∈ A.powerset,
        (polymerZ (overlap supp) (scaleW supp w ζ) (inside supp Λ B) - 1) ^ n =
        ∑ σ ∈ Tuples.filter (fun σ => suppUnion σ ⊆ B),
          ∏ j : Fin n, ∏ γ ∈ σ j, scaleW supp w ζ γ := by
      intro B hB
      have hBA : B ⊆ A := Finset.mem_powerset.mp hB
      have hsub1 : polymerZ (overlap supp) (scaleW supp w ζ) (inside supp Λ B) - 1 =
          ∑ S ∈ F B, ∏ γ ∈ S, scaleW supp w ζ γ := by
        unfold polymerZ F
        have hmem : (∅ : Finset Γ) ∈ (inside supp Λ B).powerset.filter (PolymerCompat (overlap supp)) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩
          intro γ₁ h1; exact False.elim (Finset.notMem_empty _ h1)
        rw [← Finset.add_sum_erase _ _ hmem, Finset.prod_empty, add_sub_cancel_left]
      rw [hsub1, Finset.sum_pow']
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext σ
      simp only [Tuples, Fintype.mem_piFinset, Finset.mem_filter, suppUnion,
        Finset.biUnion_subset_iff_forall_subset, Finset.mem_univ, true_implies]
      constructor
      · intro hσ
        refine ⟨fun j => ?_, fun j γ hγ => ?_⟩
        · have hj := hσ j
          simp only [F, Finset.mem_erase, Finset.mem_filter, Finset.mem_powerset] at hj ⊢
          refine ⟨hj.1, fun γ hγ => ?_, hj.2.2⟩
          have hm := Finset.mem_filter.mp (hj.2.1 hγ)
          exact Finset.mem_filter.mpr ⟨hm.1, hm.2.trans hBA⟩
        · have hj := hσ j
          simp only [F, Finset.mem_erase, Finset.mem_filter, Finset.mem_powerset] at hj
          exact (Finset.mem_filter.mp (hj.2.1 hγ)).2
      · rintro ⟨hσA, hsubB⟩ j
        have hj := hσA j
        simp only [F, Finset.mem_erase, Finset.mem_filter, Finset.mem_powerset] at hj ⊢
        refine ⟨hj.1, fun γ hγ => ?_, hj.2.2⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hj.2.1 hγ)).1, hsubB j γ hγ⟩
    have hrewrite :
        ∑ B ∈ A.powerset, ((-1 : ℂ) ^ (A.card - B.card)) *
          (polymerZ (overlap supp) (scaleW supp w ζ) (inside supp Λ B) - 1) ^ n =
        ∑ σ ∈ Tuples,
          (if suppUnion σ = A then 1 else 0) *
            (∏ j : Fin n, ∏ γ ∈ σ j, scaleW supp w ζ γ) := by
      calc ∑ B ∈ A.powerset, ((-1 : ℂ) ^ (A.card - B.card)) *
              (polymerZ (overlap supp) (scaleW supp w ζ) (inside supp Λ B) - 1) ^ n
          = ∑ B ∈ A.powerset, ∑ σ ∈ Tuples.filter (fun σ => suppUnion σ ⊆ B),
              ((-1 : ℂ) ^ (A.card - B.card)) *
                (∏ j : Fin n, ∏ γ ∈ σ j, scaleW supp w ζ γ) := by
              refine Finset.sum_congr rfl fun B hB => ?_
              rw [hZB_pow B hB, Finset.mul_sum]
        _ = ∑ σ ∈ Tuples,
              (∑ B ∈ A.powerset.filter (fun B => suppUnion σ ⊆ B),
                ((-1 : ℂ) ^ (A.card - B.card))) *
                (∏ j : Fin n, ∏ γ ∈ σ j, scaleW supp w ζ γ) := by
              simp_rw [Finset.sum_filter, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun B _ => ?_
              split_ifs <;> simp
        _ = ∑ σ ∈ Tuples,
              (if suppUnion σ = A then 1 else 0) *
                (∏ j : Fin n, ∏ γ ∈ σ j, scaleW supp w ζ γ) := by
              refine Finset.sum_congr rfl fun σ hσ => ?_
              have hUA : suppUnion σ ⊆ A := by
                simp only [suppUnion, Finset.biUnion_subset_iff_forall_subset, Finset.mem_univ,
                  true_implies]
                intro j γ hγ
                have hj := (Fintype.mem_piFinset.mp hσ) j
                simp only [F, Finset.mem_erase, Finset.mem_filter, Finset.mem_powerset] at hj
                exact (Finset.mem_filter.mp (hj.2.1 hγ)).2
              rw [sum_neg_one_pow_sdiff_eq_ite hUA]
    rw [hrewrite]
    calc ‖∑ σ ∈ Tuples, (if suppUnion σ = A then 1 else 0) *
            (∏ j : Fin n, ∏ γ ∈ σ j, scaleW supp w ζ γ)‖
        ≤ ∑ σ ∈ Tuples, ‖(if suppUnion σ = A then 1 else 0) *
            (∏ j : Fin n, ∏ γ ∈ σ j, scaleW supp w ζ γ)‖ := norm_sum_le _ _
      _ ≤ ∑ σ ∈ Tuples, (∏ j : Fin n, ∏ γ ∈ σ j, ‖w γ‖) * ‖ζ‖ ^ A.card := by
          refine Finset.sum_le_sum fun σ _ => ?_
          split_ifs with hEq
          · rw [one_mul, norm_prod]
            have hdeg : A.card ≤ ∑ j : Fin n, ∑ γ ∈ σ j, (supp γ).card := by
              rw [← hEq]
              exact (Finset.card_biUnion_le).trans
                (Finset.sum_le_sum fun j _ => Finset.card_biUnion_le)
            have hprod :
                ∏ j : Fin n, ‖∏ γ ∈ σ j, scaleW supp w ζ γ‖ =
                ‖ζ‖ ^ (∑ j : Fin n, ∑ γ ∈ σ j, (supp γ).card) *
                  (∏ j : Fin n, ∏ γ ∈ σ j, ‖w γ‖) := by
              simp_rw [norm_prod, scaleW, norm_mul, norm_pow, Finset.prod_mul_distrib,
                Finset.prod_pow_eq_pow_sum]
            rw [hprod, mul_comm]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (norm_nonneg _) hζ1 hdeg)
              (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)
          · rw [zero_mul, norm_zero]
            exact mul_nonneg (Finset.prod_nonneg fun _ _ =>
              Finset.prod_nonneg fun _ _ => norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
      _ = (∑ σ ∈ Tuples, ∏ j : Fin n, ∏ γ ∈ σ j, ‖w γ‖) * ‖ζ‖ ^ A.card :=
          (Finset.sum_mul _ _ _).symm
  choose Cn hCn_nn hCn_bd using hPn_bound
  let C_poly : ℝ := ∑ n ∈ Finset.range A.card, Cn n
  let C_tail : ℝ := (A.powerset.card : ℝ) * (2 * M₀ ^ A.card)
  refine ⟨δ, hδ_pos, C_poly + C_tail, add_nonneg (Finset.sum_nonneg fun n _ => hCn_nn n) (by positivity),
    fun ζ hζ => ?_⟩
  have hζ1 : ‖ζ‖ ≤ 1 := hζ.le.trans hδ_le1
  have hKP_ζ : KPCond supp U (scaleW supp w ζ) c :=
    hKP.mono_weight fun γ _ => by
      unfold scaleW
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hζ1)

  let u : Finset V → ℂ := fun B => polymerZ (overlap supp) (scaleW supp w ζ) (inside supp Λ B) - 1
  have hu_le : ∀ B : Finset V, ‖u B‖ ≤ M₀ * ‖ζ‖ := fun B => by
    simpa [u] using hZ_sub_le B 1 ⟨zero_le_one, le_rfl⟩ ζ hζ1
  have hu_half : ∀ B : Finset V, ‖u B‖ ≤ 1 / 2 := fun B => by
    have h1 := hu_le B
    have h2 : M₀ * ‖ζ‖ < M₀ * δ := mul_lt_mul_of_pos_left hζ hM₀_pos
    have h3 : M₀ * δ = 1 / 2 := by unfold δ; field_simp [hM₀_pos.ne']
    linarith
  have hlog_eq : ∀ B : Finset V,
      kpLog supp (scaleW supp w ζ) (inside supp Λ B) = Complex.log (1 + u B) := by
    intro B
    have hpath : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖polymerZ (overlap supp) (fun γ => (t : ℂ) * scaleW supp w ζ γ) (inside supp Λ B) - 1‖ < 1 := by
      intro t ht
      have h1 := hZ_sub_le B t ht ζ hζ1
      have h2 : M₀ * ‖ζ‖ < M₀ * δ := mul_lt_mul_of_pos_left hζ hM₀_pos
      have h3 : M₀ * δ = 1 / 2 := by unfold δ; field_simp [hM₀_pos.ne']
      linarith
    rw [kpLog_eq_clog_of_path hKP_ζ ((inside_subset _ _ _).trans hΛ) hpath]
    congr 1; simp [u]

  let pref : Finset V → ℂ := fun B =>
    ∑ n ∈ Finset.range A.card, ((-1 : ℂ) ^ (n + 1) * (u B) ^ n / (n : ℂ))
  have htail_bd : ∀ B : Finset V, ‖Complex.log (1 + u B) - pref B‖ ≤ 2 * M₀ ^ A.card * ‖ζ‖ ^ A.card := by
    intro B
    have hu_lt1 : ‖u B‖ < 1 := lt_of_le_of_lt (hu_half B) (by norm_num)
    have hsum := Complex.hasSum_taylorSeries_log hu_lt1
    have hshift : HasSum (fun k : ℕ => (-1 : ℂ) ^ (k + A.card + 1) * (u B) ^ (k + A.card) / ((k + A.card : ℕ) : ℂ))
        (Complex.log (1 + u B) - pref B) := by
      have h := (hasSum_nat_add_iff' A.card (f := fun n => (-1 : ℂ) ^ (n + 1) * (u B) ^ n / (n : ℂ))).mpr hsum
      simpa [pref, Nat.add_comm, Nat.add_assoc] using h
    have hgeom : HasSum (fun k : ℕ => ‖u B‖ ^ (k + A.card)) (‖u B‖ ^ A.card * (1 - ‖u B‖)⁻¹) := by
      have hg := (hasSum_geometric_of_lt_one (norm_nonneg _) hu_lt1).mul_left (‖u B‖ ^ A.card)
      refine hg.congr_fun fun k => ?_
      rw [pow_add, mul_comm]
    have hterm_le : ∀ k : ℕ,
        ‖(-1 : ℂ) ^ (k + A.card + 1) * (u B) ^ (k + A.card) / ((k + A.card : ℕ) : ℂ)‖ ≤
        ‖u B‖ ^ (k + A.card) := by
      intro k
      by_cases hk : k + A.card = 0
      · simp [hk]
      · rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
          Complex.norm_natCast]
        have hge1 : (1 : ℝ) ≤ (k + A.card : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
        exact div_le_self (pow_nonneg (norm_nonneg _) _) hge1
    have hle1 : ‖Complex.log (1 + u B) - pref B‖ ≤ ‖u B‖ ^ A.card * (1 - ‖u B‖)⁻¹ := by
      have htsum_eq : Complex.log (1 + u B) - pref B =
          ∑' k : ℕ, (-1 : ℂ) ^ (k + A.card + 1) * (u B) ^ (k + A.card) / ((k + A.card : ℕ) : ℂ) :=
        hshift.tsum_eq.symm
      rw [htsum_eq]
      have hsumm_norm : Summable (fun k : ℕ =>
          ‖(-1 : ℂ) ^ (k + A.card + 1) * (u B) ^ (k + A.card) / ((k + A.card : ℕ) : ℂ)‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hgeom.summable
      calc ‖∑' k : ℕ, (-1 : ℂ) ^ (k + A.card + 1) * (u B) ^ (k + A.card) / ((k + A.card : ℕ) : ℂ)‖
          ≤ ∑' k : ℕ, ‖(-1 : ℂ) ^ (k + A.card + 1) * (u B) ^ (k + A.card) / ((k + A.card : ℕ) : ℂ)‖ :=
            norm_tsum_le_tsum_norm hsumm_norm
        _ ≤ ∑' k : ℕ, ‖u B‖ ^ (k + A.card) := hsumm_norm.tsum_le_tsum hterm_le hgeom.summable
        _ = ‖u B‖ ^ A.card * (1 - ‖u B‖)⁻¹ := hgeom.tsum_eq
    have hinv_le : (1 - ‖u B‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith [hu_half B]) (by norm_num)]
      linarith [hu_half B]
    have hpow_le : ‖u B‖ ^ A.card ≤ M₀ ^ A.card * ‖ζ‖ ^ A.card := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hu_le B) A.card
    calc ‖Complex.log (1 + u B) - pref B‖
        ≤ ‖u B‖ ^ A.card * 2 := hle1.trans (mul_le_mul_of_nonneg_left hinv_le (pow_nonneg (norm_nonneg _) _))
      _ ≤ (M₀ ^ A.card * ‖ζ‖ ^ A.card) * 2 := mul_le_mul_of_nonneg_right hpow_le (by norm_num)
      _ = 2 * M₀ ^ A.card * ‖ζ‖ ^ A.card := by ring

  unfold kpCluster
  have hdecomp :
      ∑ B ∈ A.powerset, ((-1 : ℂ) ^ (A.card - B.card)) * kpLog supp (scaleW supp w ζ) (inside supp Λ B) =
      (∑ n ∈ Finset.range A.card,
        ((-1 : ℂ) ^ (n + 1) / (n : ℂ)) *
          (∑ B ∈ A.powerset, ((-1 : ℂ) ^ (A.card - B.card)) * (u B) ^ n)) +
      (∑ B ∈ A.powerset, ((-1 : ℂ) ^ (A.card - B.card)) * (Complex.log (1 + u B) - pref B)) := by
    simp_rw [hlog_eq]
    have h1 :
        ∑ B ∈ A.powerset, ((-1 : ℂ) ^ (A.card - B.card)) * Complex.log (1 + u B) =
        ∑ B ∈ A.powerset, ((-1 : ℂ) ^ (A.card - B.card)) * pref B +
        ∑ B ∈ A.powerset, ((-1 : ℂ) ^ (A.card - B.card)) * (Complex.log (1 + u B) - pref B) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun B _ => by ring
    rw [h1]
    congr 1
    simp only [pref, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    refine Finset.sum_congr rfl fun B _ => by ring
  rw [hdecomp]
  calc ‖(∑ n ∈ Finset.range A.card,
          ((-1 : ℂ) ^ (n + 1) / (n : ℂ)) *
            (∑ B ∈ A.powerset, ((-1 : ℂ) ^ (A.card - B.card)) * (u B) ^ n)) +
        (∑ B ∈ A.powerset, ((-1 : ℂ) ^ (A.card - B.card)) * (Complex.log (1 + u B) - pref B))‖
      ≤ ‖∑ n ∈ Finset.range A.card,
          ((-1 : ℂ) ^ (n + 1) / (n : ℂ)) *
            (∑ B ∈ A.powerset, ((-1 : ℂ) ^ (A.card - B.card)) * (u B) ^ n)‖ +
        ‖∑ B ∈ A.powerset, ((-1 : ℂ) ^ (A.card - B.card)) * (Complex.log (1 + u B) - pref B)‖ :=
          norm_add_le _ _
    _ ≤ C_poly * ‖ζ‖ ^ A.card + C_tail * ‖ζ‖ ^ A.card := by
        refine add_le_add ?_ ?_
        · calc ‖∑ n ∈ Finset.range A.card,
                  ((-1 : ℂ) ^ (n + 1) / (n : ℂ)) *
                    (∑ B ∈ A.powerset, ((-1 : ℂ) ^ (A.card - B.card)) * (u B) ^ n)‖
              ≤ ∑ n ∈ Finset.range A.card,
                  ‖((-1 : ℂ) ^ (n + 1) / (n : ℂ)) *
                    (∑ B ∈ A.powerset, ((-1 : ℂ) ^ (A.card - B.card)) * (u B) ^ n)‖ :=
                  norm_sum_le _ _
            _ ≤ ∑ n ∈ Finset.range A.card, Cn n * ‖ζ‖ ^ A.card := by
                refine Finset.sum_le_sum fun n _ => ?_
                by_cases hn : n = 0
                · simp only [hn, Nat.cast_zero, div_zero, zero_mul, norm_zero]
                  exact mul_nonneg (hCn_nn 0) (pow_nonneg (norm_nonneg _) _)
                · rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
                    Complex.norm_natCast]
                  have hinv : (1 : ℝ) / (n : ℝ) ≤ 1 := by
                    rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hn)]
                    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
                  calc 1 / (n : ℝ) * ‖∑ B ∈ A.powerset, ((-1 : ℂ) ^ (A.card - B.card)) * (u B) ^ n‖
                      ≤ 1 * ‖∑ B ∈ A.powerset, ((-1 : ℂ) ^ (A.card - B.card)) * (u B) ^ n‖ :=
                        mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
                    _ ≤ Cn n * ‖ζ‖ ^ A.card := by
                        rw [one_mul]; exact hCn_bd n ζ hζ1
            _ = C_poly * ‖ζ‖ ^ A.card := (Finset.sum_mul _ _ _).symm
        · calc ‖∑ B ∈ A.powerset, ((-1 : ℂ) ^ (A.card - B.card)) * (Complex.log (1 + u B) - pref B)‖
              ≤ ∑ B ∈ A.powerset, ‖((-1 : ℂ) ^ (A.card - B.card)) * (Complex.log (1 + u B) - pref B)‖ :=
                norm_sum_le _ _
            _ ≤ ∑ _B ∈ A.powerset, 2 * M₀ ^ A.card * ‖ζ‖ ^ A.card := by
                refine Finset.sum_le_sum fun B _ => ?_
                rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
                exact htail_bd B
            _ = C_tail * ‖ζ‖ ^ A.card := by
                simp only [Finset.sum_const, nsmul_eq_mul, C_tail]; ring
    _ = (C_poly + C_tail) * ‖ζ‖ ^ A.card := by ring

theorem schwarz_annulus_bound {D : ℂ → ℂ} {R B C δ : ℝ} {L : ℕ}
    (hR : 1 < R) (hB : 0 ≤ B) (hδ : 0 < δ)
    (hd : DifferentiableOn ℂ D (ball 0 R))
    (hbd : ∀ ζ ∈ ball 0 R, ‖D ζ‖ ≤ B)
    (hzero : ∀ ζ : ℂ, ‖ζ‖ < δ → ‖D ζ‖ ≤ C * ‖ζ‖ ^ L) :
    ‖D 1‖ ≤ B / R ^ L := by
  by_cases hL0 : L = 0
  · subst hL0
    simp only [pow_zero, div_one]
    exact hbd 1 (by simp [hR])
  have hLpos : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr hL0

  suffices hsub : ∀ R₀ : ℝ, 1 < R₀ → R₀ < R → ‖D 1‖ ≤ B / R₀ ^ L by
    have hcontR : ContinuousAt (fun R₀ : ℝ => B / R₀ ^ L) R :=
      continuousAt_const.div (continuousAt_id.pow L) (by positivity)
    have htend : Tendsto (fun R₀ : ℝ => B / R₀ ^ L) (𝓝[<] R) (𝓝 (B / R ^ L)) :=
      hcontR.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT hR] with R₀ hR₀
    exact hsub R₀ hR₀.1 hR₀.2
  intro R₀ h1R₀ hR₀R
  have hR₀_pos : 0 < R₀ := by linarith

  have hm_bd : ∀ m : ℕ, 1 ≤ m → ‖D 1‖ ^ m ≤ B ^ m / R₀ ^ (m * L - 1) := by
    intro m hm
    let k : ℕ := m * L - 1
    have hk_add : k + 1 = m * L := Nat.sub_add_cancel (by nlinarith)

    have hr_bd : ∀ r : ℝ, 0 < r → r < min 1 δ →
        ‖D 1‖ ^ m ≤ max (C ^ m * r) (B ^ m / R₀ ^ k) := by
      intro r hr hrmin
      have hr1 : r < 1 := lt_of_lt_of_le hrmin (min_le_left _ _)
      have hrδ : r < δ := lt_of_lt_of_le hrmin (min_le_right _ _)
      let U : Set ℂ := {ζ | r < ‖ζ‖ ∧ ‖ζ‖ < R₀}
      let h : ℂ → ℂ := fun ζ => D ζ ^ m / ζ ^ k
      have hU_bdd : Bornology.IsBounded U :=
        (Metric.isBounded_ball (x := (0 : ℂ)) (r := R₀)).subset fun ζ hζ => by
          simpa [Metric.mem_ball, dist_zero_right] using hζ.2
      have hcl_sub : closure U ⊆ {ζ | r ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ R₀} :=
        closure_minimal (fun ζ hζ => ⟨hζ.1.le, hζ.2.le⟩)
          ((isClosed_le continuous_const continuous_norm).inter
            (isClosed_le continuous_norm continuous_const))
      have hU_open : IsOpen U :=
        (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)
      have hcl_ball : closure U ⊆ ball 0 R := fun ζ hζ => by
        rw [mem_ball, dist_zero_right]
        exact lt_of_le_of_lt (hcl_sub hζ).2 hR₀R
      have hcl_ne0 : ∀ ζ ∈ closure U, ζ ≠ 0 := fun ζ hζ h0 => by
        have := (hcl_sub hζ).1
        rw [h0, norm_zero] at this
        linarith
      have hdiff : DiffContOnCl ℂ h U := by
        refine ⟨?_, ?_⟩
        · refine (hd.mono (subset_closure.trans hcl_ball)).pow m |>.div
            (differentiableOn_id.pow k) fun ζ hζ => pow_ne_zero k (hcl_ne0 ζ (subset_closure hζ))
        · exact ((hd.mono hcl_ball).continuousOn.pow m).div
            (continuousOn_id.pow k) fun ζ hζ => pow_ne_zero k (hcl_ne0 ζ hζ)
      have hfront : ∀ ζ ∈ frontier U, ‖h ζ‖ ≤ max (C ^ m * r) (B ^ m / R₀ ^ k) := by
        intro ζ hζ
        rw [hU_open.frontier_eq] at hζ
        have hζcl : ζ ∈ closure U := hζ.1
        have hζnot : ζ ∉ U := hζ.2
        have hle := hcl_sub hζcl
        have hcases : ‖ζ‖ = r ∨ ‖ζ‖ = R₀ := by
          by_contra hneither
          push Not at hneither
          exact hζnot ⟨lt_of_le_of_ne hle.1 hneither.1.symm, lt_of_le_of_ne hle.2 hneither.2⟩
        rcases hcases with hr_eq | hR_eq
        · refine le_trans ?_ (le_max_left _ _)
          simp only [h, norm_div, norm_pow, hr_eq]
          have hDζ : ‖D ζ‖ ≤ C * r ^ L := by
            have := hzero ζ (hr_eq.symm ▸ hrδ)
            rwa [hr_eq] at this
          have hpow : ‖D ζ‖ ^ m ≤ C ^ m * r ^ (m * L) := by
            calc ‖D ζ‖ ^ m ≤ (C * r ^ L) ^ m := pow_le_pow_left₀ (norm_nonneg _) hDζ m
              _ = C ^ m * (r ^ L) ^ m := mul_pow _ _ _
              _ = C ^ m * r ^ (m * L) := by rw [← pow_mul, Nat.mul_comm]
          rw [div_le_iff₀ (pow_pos hr k)]
          calc ‖D ζ‖ ^ m ≤ C ^ m * r ^ (m * L) := hpow
            _ = C ^ m * r ^ (k + 1) := by rw [hk_add]
            _ = C ^ m * r * r ^ k := by rw [pow_succ]; ring
        · refine le_trans ?_ (le_max_right _ _)
          simp only [h, norm_div, norm_pow, hR_eq]
          have hDζ : ‖D ζ‖ ≤ B := hbd ζ (hcl_ball hζcl)
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hDζ m)
            (pow_nonneg hR₀_pos.le k)
      have h1mem : (1 : ℂ) ∈ closure U := subset_closure ⟨by simpa using hr1, by simpa using h1R₀⟩
      have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hdiff hfront h1mem
      simpa [h] using hmax

    have hcont_r : ContinuousAt (fun r : ℝ => max (C ^ m * r) (B ^ m / R₀ ^ k)) 0 :=
      (continuousAt_const.mul continuousAt_id).max continuousAt_const
    have htend_r : Tendsto (fun r : ℝ => max (C ^ m * r) (B ^ m / R₀ ^ k))
        (𝓝[>] 0) (𝓝 (max (C ^ m * 0) (B ^ m / R₀ ^ k))) :=
      hcont_r.tendsto.mono_left nhdsWithin_le_nhds
    have hlim : ‖D 1‖ ^ m ≤ max (C ^ m * 0) (B ^ m / R₀ ^ k) := by
      refine ge_of_tendsto htend_r ?_
      filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one hδ)] with r hr
      exact hr_bd r hr.1 hr.2
    rw [mul_zero, max_eq_right (by positivity)] at hlim
    exact hlim

  by_contra hgt
  push Not at hgt
  by_cases hB0 : B = 0
  · have h1 := hm_bd 1 le_rfl
    simp [hB0] at h1 hgt
    exact hgt h1
  · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    have hstrict : 1 < ‖D 1‖ * R₀ ^ L / B := by
      rw [one_lt_div hBpos]
      exact (div_lt_iff₀ (pow_pos hR₀_pos L)).mp hgt
    obtain ⟨m, hm⟩ := exists_nat_gt (R₀ / (‖D 1‖ * R₀ ^ L / B - 1))
    let m' := max m 1
    have hm'_ge1 : 1 ≤ m' := le_max_right _ _
    have hm'_bd := hm_bd m' hm'_ge1
    have hstep : (‖D 1‖ * R₀ ^ L / B) ^ m' ≤ R₀ := by
      have hk_add : m' * L - 1 + 1 = m' * L := Nat.sub_add_cancel (by nlinarith)
      rw [div_pow, mul_pow, ← pow_mul, Nat.mul_comm L m', div_le_iff₀ (pow_pos hBpos m')]
      have hmul := mul_le_mul_of_nonneg_right hm'_bd (pow_nonneg hR₀_pos.le (m' * L))
      have hdiv_eq : B ^ m' / R₀ ^ (m' * L - 1) * R₀ ^ (m' * L) = B ^ m' * R₀ := by
        have hpow_split : R₀ ^ (m' * L) = R₀ ^ (m' * L - 1) * R₀ := by
          rw [← pow_succ, hk_add]
        rw [hpow_split, div_mul_eq_mul_div, mul_div_assoc,
          mul_div_cancel_left₀ _ (pow_ne_zero _ hR₀_pos.ne')]
      linarith
    have hbern : 1 + (m' : ℝ) * (‖D 1‖ * R₀ ^ L / B - 1) ≤ (‖D 1‖ * R₀ ^ L / B) ^ m' := by
      have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ ‖D 1‖ * R₀ ^ L / B - 1) m'
      simpa using this
    have hm'_gt : R₀ / (‖D 1‖ * R₀ ^ L / B - 1) < (m' : ℝ) :=
      lt_of_lt_of_le hm (by exact_mod_cast le_max_left m 1)
    have hpos_diff : 0 < ‖D 1‖ * R₀ ^ L / B - 1 := by linarith
    have hprod_gt : R₀ < (m' : ℝ) * (‖D 1‖ * R₀ ^ L / B - 1) :=
      (div_lt_iff₀ hpos_diff).mp hm'_gt
    linarith

def KPMargin (supp : Γ → Finset V) (U : Finset Γ) (w : Γ → ℂ) (c μ : ℝ) : Prop :=
  0 ≤ c ∧ 0 < μ ∧
  KPCond supp U (fun γ => ((Real.exp (μ * ((supp γ).card : ℝ)) : ℝ) : ℂ) * w γ) (fun _ => c)

omit [Fintype V] [DecidableEq Γ] in
lemma KPMargin.kpCond_scaleW {supp : Γ → Finset V} {U : Finset Γ} {w : Γ → ℂ} {c μ : ℝ}
    (hM : KPMargin supp U w c μ) {ζ : ℂ} (hζ : ‖ζ‖ ≤ Real.exp μ) :
    KPCond supp U (scaleW supp w ζ) (fun _ => c) := by
  refine hM.2.2.mono_weight fun γ _ => ?_
  unfold scaleW
  rw [norm_mul, norm_pow, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc ‖ζ‖ ^ (supp γ).card
      ≤ (Real.exp μ) ^ (supp γ).card := pow_le_pow_left₀ (norm_nonneg _) hζ _
    _ = Real.exp (((supp γ).card : ℝ) * μ) := (Real.exp_natCast_mul _ μ).symm
    _ = Real.exp (μ * ((supp γ).card : ℝ)) := by ring_nf

omit [Fintype V] [DecidableEq Γ] in
lemma KPMargin.kpCond_one {supp : Γ → Finset V} {U : Finset Γ} {w : Γ → ℂ} {c μ : ℝ}
    (hM : KPMargin supp U w c μ) : KPCond supp U w (fun _ => c) := by
  have h1 : (1 : ℝ) ≤ Real.exp μ := (Real.one_lt_exp_iff.mpr hM.2.1).le
  have h := hM.kpCond_scaleW (ζ := 1) (by simpa using h1)
  rwa [scaleW_one] at h

theorem kp_defect_exp_decay
    {V₁ Γ₁ V₂ Γ₂ : Type*} [Fintype V₁] [DecidableEq V₁] [DecidableEq Γ₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableEq Γ₂]
    {supp₁ : Γ₁ → Finset V₁} {U₁ Λ₁ : Finset Γ₁} {w₁ : Γ₁ → ℂ}
    {supp₂ : Γ₂ → Finset V₂} {U₂ Λ₂ : Finset Γ₂} {w₂ : Γ₂ → ℂ}
    {c μ : ℝ} (hM₁ : KPMargin supp₁ U₁ w₁ c μ) (hM₂ : KPMargin supp₂ U₂ w₂ c μ)
    (hΛ₁ : Λ₁ ⊆ U₁) (hΛ₂ : Λ₂ ⊆ U₂)
    (α β : ℂ) {L : ℕ}
    (hmatch : ∃ δ₀ > 0, ∀ ζ : ℂ, ‖ζ‖ < δ₀ →
      α * ∑ A ∈ (Finset.univ : Finset V₁).powerset.filter (fun A => A.card < L),
            kpCluster supp₁ (scaleW supp₁ w₁ ζ) Λ₁ A =
      β * ∑ A ∈ (Finset.univ : Finset V₂).powerset.filter (fun A => A.card < L),
            kpCluster supp₂ (scaleW supp₂ w₂ ζ) Λ₂ A) :
    ‖α * kpLog supp₁ w₁ Λ₁ - β * kpLog supp₂ w₂ Λ₂‖ ≤
      (‖α‖ * (Fintype.card V₁ : ℝ) + ‖β‖ * (Fintype.card V₂ : ℝ)) * c *
        Real.exp (-(μ * (L : ℝ))) := by
  let D : ℂ → ℂ := fun ζ =>
    α * kpLog supp₁ (scaleW supp₁ w₁ ζ) Λ₁ - β * kpLog supp₂ (scaleW supp₂ w₂ ζ) Λ₂
  have hD1 : D 1 = α * kpLog supp₁ w₁ Λ₁ - β * kpLog supp₂ w₂ Λ₂ := by
    simp only [D, scaleW_one]
  have hR : 1 < Real.exp μ := Real.one_lt_exp_iff.mpr hM₁.2.1
  have hB_nn : 0 ≤ (‖α‖ * (Fintype.card V₁ : ℝ) + ‖β‖ * (Fintype.card V₂ : ℝ)) * c :=
    mul_nonneg (by positivity) hM₁.1
  have hd : DifferentiableOn ℂ D (ball 0 (Real.exp μ)) := by
    have hd1 : DifferentiableOn ℂ (fun ζ => kpLog supp₁ (scaleW supp₁ w₁ ζ) Λ₁) (ball 0 (Real.exp μ)) :=
      differentiableOn_kpLog isOpen_ball
        (fun γ _ z _ =>
          (((hasDerivAt_id z).pow (supp₁ γ).card).mul_const (w₁ γ)).differentiableAt.differentiableWithinAt)
        (fun ζ hζ => hM₁.kpCond_scaleW (by rw [mem_ball, dist_zero_right] at hζ; exact hζ.le)) hΛ₁
    have hd2 : DifferentiableOn ℂ (fun ζ => kpLog supp₂ (scaleW supp₂ w₂ ζ) Λ₂) (ball 0 (Real.exp μ)) :=
      differentiableOn_kpLog isOpen_ball
        (fun γ _ z _ =>
          (((hasDerivAt_id z).pow (supp₂ γ).card).mul_const (w₂ γ)).differentiableAt.differentiableWithinAt)
        (fun ζ hζ => hM₂.kpCond_scaleW (by rw [mem_ball, dist_zero_right] at hζ; exact hζ.le)) hΛ₂
    exact (hd1.const_mul α).sub (hd2.const_mul β)
  have hbd : ∀ ζ ∈ ball 0 (Real.exp μ),
      ‖D ζ‖ ≤ (‖α‖ * (Fintype.card V₁ : ℝ) + ‖β‖ * (Fintype.card V₂ : ℝ)) * c := by
    intro ζ hζ
    have hζ_le : ‖ζ‖ ≤ Real.exp μ := by rw [mem_ball, dist_zero_right] at hζ; exact hζ.le
    have h1 := norm_kpLog_le (hM₁.kpCond_scaleW hζ_le) hΛ₁
    have h2 := norm_kpLog_le (hM₂.kpCond_scaleW hζ_le) hΛ₂
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1 h2
    calc ‖D ζ‖
        ≤ ‖α * kpLog supp₁ (scaleW supp₁ w₁ ζ) Λ₁‖ + ‖β * kpLog supp₂ (scaleW supp₂ w₂ ζ) Λ₂‖ :=
          norm_sub_le _ _
      _ = ‖α‖ * ‖kpLog supp₁ (scaleW supp₁ w₁ ζ) Λ₁‖ + ‖β‖ * ‖kpLog supp₂ (scaleW supp₂ w₂ ζ) Λ₂‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ ‖α‖ * ((Fintype.card V₁ : ℝ) * c) + ‖β‖ * ((Fintype.card V₂ : ℝ) * c) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
            (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      _ = (‖α‖ * (Fintype.card V₁ : ℝ) + ‖β‖ * (Fintype.card V₂ : ℝ)) * c := by ring

  have hKP1_1 : KPCond supp₁ U₁ w₁ (fun _ => c) := hM₁.kpCond_one
  have hKP2_1 : KPCond supp₂ U₂ w₂ (fun _ => c) := hM₂.kpCond_one
  rcases hmatch with ⟨δ₀, hδ₀_pos, hmatch_eq⟩
  have hA1 : ∀ A : Finset V₁, ∃ δA > 0, ∃ CA ≥ 0, ∀ ζ : ℂ, ‖ζ‖ < δA →
      ‖kpCluster supp₁ (scaleW supp₁ w₁ ζ) Λ₁ A‖ ≤ CA * ‖ζ‖ ^ A.card :=
    fun A => kpCluster_small_bound hKP1_1 hΛ₁ A
  have hA2 : ∀ A : Finset V₂, ∃ δA > 0, ∃ CA ≥ 0, ∀ ζ : ℂ, ‖ζ‖ < δA →
      ‖kpCluster supp₂ (scaleW supp₂ w₂ ζ) Λ₂ A‖ ≤ CA * ‖ζ‖ ^ A.card :=
    fun A => kpCluster_small_bound hKP2_1 hΛ₂ A
  choose δ₁ hδ₁_pos C₁ hC₁_nn hC₁_bd using hA1
  choose δ₂ hδ₂_pos C₂ hC₂_nn hC₂_bd using hA2
  let S₁ := (Finset.univ : Finset V₁).powerset.filter (fun A => ¬ A.card < L)
  let S₂ := (Finset.univ : Finset V₂).powerset.filter (fun A => ¬ A.card < L)
  let Dset : Finset ℝ := insert 1 (insert δ₀ (S₁.image δ₁ ∪ S₂.image δ₂))
  let hDset_ne : Dset.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
  let δ_all : ℝ := Dset.min' hDset_ne
  have hδ_all_pos : 0 < δ_all := by
    unfold δ_all
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr1
    · exact zero_lt_one
    · rcases Finset.mem_insert.mp hr1 with rfl | hr2
      · exact hδ₀_pos
      · rcases Finset.mem_union.mp hr2 with hr3 | hr3
        · rcases Finset.mem_image.mp hr3 with ⟨A, _, rfl⟩; exact hδ₁_pos A
        · rcases Finset.mem_image.mp hr3 with ⟨A, _, rfl⟩; exact hδ₂_pos A
  let C_tot : ℝ := ‖α‖ * (∑ A ∈ S₁, C₁ A) + ‖β‖ * (∑ A ∈ S₂, C₂ A)
  have hzero : ∀ ζ : ℂ, ‖ζ‖ < δ_all → ‖D ζ‖ ≤ C_tot * ‖ζ‖ ^ L := by
    intro ζ hζ
    have hζ1 : ‖ζ‖ ≤ 1 := hζ.le.trans (Finset.min'_le _ _ (Finset.mem_insert_self 1 _))
    have hζ0 : ‖ζ‖ < δ₀ := lt_of_lt_of_le hζ
      (Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_insert_self δ₀ _)))
    have hD_eq :
        D ζ =
        α * (∑ A ∈ S₁, kpCluster supp₁ (scaleW supp₁ w₁ ζ) Λ₁ A) -
        β * (∑ A ∈ S₂, kpCluster supp₂ (scaleW supp₂ w₂ ζ) Λ₂ A) := by
      unfold D
      rw [kpLog_eq_sum_kpCluster supp₁ (scaleW supp₁ w₁ ζ) Λ₁,
        kpLog_eq_sum_kpCluster supp₂ (scaleW supp₂ w₂ ζ) Λ₂]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V₁).powerset (fun A => A.card < L),
        ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V₂).powerset (fun A => A.card < L)]
      rw [mul_add, mul_add, hmatch_eq ζ hζ0]
      simp only [S₁, S₂]
      ring
    rw [hD_eq]
    calc ‖α * (∑ A ∈ S₁, kpCluster supp₁ (scaleW supp₁ w₁ ζ) Λ₁ A) -
            β * (∑ A ∈ S₂, kpCluster supp₂ (scaleW supp₂ w₂ ζ) Λ₂ A)‖
        ≤ ‖α * (∑ A ∈ S₁, kpCluster supp₁ (scaleW supp₁ w₁ ζ) Λ₁ A)‖ +
          ‖β * (∑ A ∈ S₂, kpCluster supp₂ (scaleW supp₂ w₂ ζ) Λ₂ A)‖ := norm_sub_le _ _
      _ = ‖α‖ * ‖∑ A ∈ S₁, kpCluster supp₁ (scaleW supp₁ w₁ ζ) Λ₁ A‖ +
          ‖β‖ * ‖∑ A ∈ S₂, kpCluster supp₂ (scaleW supp₂ w₂ ζ) Λ₂ A‖ := by rw [norm_mul, norm_mul]
      _ ≤ ‖α‖ * ((∑ A ∈ S₁, C₁ A) * ‖ζ‖ ^ L) + ‖β‖ * ((∑ A ∈ S₂, C₂ A) * ‖ζ‖ ^ L) := by
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
            (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          · calc ‖∑ A ∈ S₁, kpCluster supp₁ (scaleW supp₁ w₁ ζ) Λ₁ A‖
                ≤ ∑ A ∈ S₁, ‖kpCluster supp₁ (scaleW supp₁ w₁ ζ) Λ₁ A‖ := norm_sum_le _ _
              _ ≤ ∑ A ∈ S₁, C₁ A * ‖ζ‖ ^ L := by
                  refine Finset.sum_le_sum fun A hA => ?_
                  have hLle : L ≤ A.card := Nat.le_of_not_lt (Finset.mem_filter.mp hA).2
                  have hζA : ‖ζ‖ < δ₁ A := lt_of_lt_of_le hζ (Finset.min'_le _ _
                    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                      (Finset.mem_union_left _ (Finset.mem_image_of_mem δ₁ hA)))))
                  exact (hC₁_bd A ζ hζA).trans (mul_le_mul_of_nonneg_left
                    (pow_le_pow_of_le_one (norm_nonneg _) hζ1 hLle) (hC₁_nn A))
              _ = (∑ A ∈ S₁, C₁ A) * ‖ζ‖ ^ L := (Finset.sum_mul _ _ _).symm
          · calc ‖∑ A ∈ S₂, kpCluster supp₂ (scaleW supp₂ w₂ ζ) Λ₂ A‖
                ≤ ∑ A ∈ S₂, ‖kpCluster supp₂ (scaleW supp₂ w₂ ζ) Λ₂ A‖ := norm_sum_le _ _
              _ ≤ ∑ A ∈ S₂, C₂ A * ‖ζ‖ ^ L := by
                  refine Finset.sum_le_sum fun A hA => ?_
                  have hLle : L ≤ A.card := Nat.le_of_not_lt (Finset.mem_filter.mp hA).2
                  have hζA : ‖ζ‖ < δ₂ A := lt_of_lt_of_le hζ (Finset.min'_le _ _
                    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                      (Finset.mem_union_right _ (Finset.mem_image_of_mem δ₂ hA)))))
                  exact (hC₂_bd A ζ hζA).trans (mul_le_mul_of_nonneg_left
                    (pow_le_pow_of_le_one (norm_nonneg _) hζ1 hLle) (hC₂_nn A))
              _ = (∑ A ∈ S₂, C₂ A) * ‖ζ‖ ^ L := (Finset.sum_mul _ _ _).symm
      _ = C_tot * ‖ζ‖ ^ L := by unfold C_tot; ring
  have hschwarz := schwarz_annulus_bound hR hB_nn hδ_all_pos hd hbd hzero
  rw [hD1] at hschwarz
  have hexp_eq :
      (‖α‖ * (Fintype.card V₁ : ℝ) + ‖β‖ * (Fintype.card V₂ : ℝ)) * c / (Real.exp μ) ^ L =
      (‖α‖ * (Fintype.card V₁ : ℝ) + ‖β‖ * (Fintype.card V₂ : ℝ)) * c *
        Real.exp (-(μ * (L : ℝ))) := by
    rw [div_eq_mul_inv, ← Real.exp_natCast_mul, ← Real.exp_neg, mul_comm (L : ℝ) μ]
  rwa [hexp_eq] at hschwarz

theorem kp_defect_cauchy_deriv
    {V₁ Γ₁ V₂ Γ₂ : Type*} [Fintype V₁] [DecidableEq V₁] [DecidableEq Γ₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableEq Γ₂]
    {supp₁ : Γ₁ → Finset V₁} {U₁ Λ₁ : Finset Γ₁} {w₁ : ℂ → Γ₁ → ℂ}
    {supp₂ : Γ₂ → Finset V₂} {U₂ Λ₂ : Finset Γ₂} {w₂ : ℂ → Γ₂ → ℂ}
    {b : ℂ} {ρ c μ : ℝ} (hρ : 0 < ρ)
    (hΛ₁ : Λ₁ ⊆ U₁) (hΛ₂ : Λ₂ ⊆ U₂)
    (hw₁ : ∀ γ ∈ U₁, DifferentiableOn ℂ (fun z => w₁ z γ) (ball b ρ))
    (hw₂ : ∀ γ ∈ U₂, DifferentiableOn ℂ (fun z => w₂ z γ) (ball b ρ))
    (hM₁ : ∀ z ∈ ball b ρ, KPMargin supp₁ U₁ (w₁ z) c μ)
    (hM₂ : ∀ z ∈ ball b ρ, KPMargin supp₂ U₂ (w₂ z) c μ)
    (α β : ℂ) {L : ℕ}
    (hmatch : ∀ z ∈ ball b ρ, ∃ δ₀ > 0, ∀ ζ : ℂ, ‖ζ‖ < δ₀ →
      α * ∑ A ∈ (Finset.univ : Finset V₁).powerset.filter (fun A => A.card < L),
            kpCluster supp₁ (scaleW supp₁ (w₁ z) ζ) Λ₁ A =
      β * ∑ A ∈ (Finset.univ : Finset V₂).powerset.filter (fun A => A.card < L),
            kpCluster supp₂ (scaleW supp₂ (w₂ z) ζ) Λ₂ A) :
    ‖deriv (fun z => α * kpLog supp₁ (w₁ z) Λ₁ - β * kpLog supp₂ (w₂ z) Λ₂) b‖ ≤
      2 * ((‖α‖ * (Fintype.card V₁ : ℝ) + ‖β‖ * (Fintype.card V₂ : ℝ)) * c *
        Real.exp (-(μ * (L : ℝ)))) / ρ := by
  let f : ℂ → ℂ := fun z => α * kpLog supp₁ (w₁ z) Λ₁ - β * kpLog supp₂ (w₂ z) Λ₂
  let M : ℝ := (‖α‖ * (Fintype.card V₁ : ℝ) + ‖β‖ * (Fintype.card V₂ : ℝ)) * c *
    Real.exp (-(μ * (L : ℝ)))
  have hKP1 : ∀ z ∈ ball b ρ, KPCond supp₁ U₁ (w₁ z) (fun _ => c) := fun z hz =>
    (hM₁ z hz).kpCond_one
  have hKP2 : ∀ z ∈ ball b ρ, KPCond supp₂ U₂ (w₂ z) (fun _ => c) := fun z hz =>
    (hM₂ z hz).kpCond_one
  have hd : DifferentiableOn ℂ f (ball b ρ) :=
    ((differentiableOn_kpLog isOpen_ball hw₁ hKP1 hΛ₁).const_mul α).sub
      ((differentiableOn_kpLog isOpen_ball hw₂ hKP2 hΛ₂).const_mul β)
  have hbd : ∀ z ∈ ball b ρ, ‖f z‖ ≤ M := fun z hz =>
    kp_defect_exp_decay (hM₁ z hz) (hM₂ z hz) hΛ₁ hΛ₂ α β (hmatch z hz)
  have hb_mem : b ∈ ball b ρ := mem_ball_self hρ
  have hmaps : Set.MapsTo f (ball b ρ) (closedBall (f b) (2 * M)) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm]
    calc ‖f z - f b‖ ≤ ‖f z‖ + ‖f b‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hbd z hz) (hbd b hb_mem)
      _ = 2 * M := by ring
  exact Complex.norm_deriv_le_div_of_mapsTo_ball hd hmaps hρ

end MobiusAndSchwarz

end YMMassGap.MultiscalePolymer
