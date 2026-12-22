module

public import MassGap.Torus.Factors

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Real Topology Filter Metric
open scoped BigOperators Classical
open YMMassGap.Torus

namespace YMMassGap.ClayTrack

section PolymerGas

variable {Γ : Type*} [DecidableEq Γ]

def PolymerCompat (inc : Γ → Γ → Prop) (S : Finset Γ) : Prop :=
  ∀ γ₁ ∈ S, ∀ γ₂ ∈ S, γ₁ ≠ γ₂ → ¬ inc γ₁ γ₂

def polymerZ (inc : Γ → Γ → Prop) (w : Γ → ℂ) (Λ : Finset Γ) : ℂ :=
  ∑ S ∈ Λ.powerset.filter (PolymerCompat inc), ∏ γ ∈ S, w γ

omit [DecidableEq Γ] in
lemma polymerZ_empty (inc : Γ → Γ → Prop) (w : Γ → ℂ) :
    polymerZ inc w ∅ = 1 := by
  unfold polymerZ
  have hmem : PolymerCompat inc (∅ : Finset Γ) := by
    intro γ₁ h1; exact False.elim (Finset.notMem_empty γ₁ h1)
  have hfilt : (∅ : Finset Γ).powerset.filter (PolymerCompat inc) = {∅} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty, Finset.mem_singleton,
      and_iff_left_iff_imp]
    rintro rfl
    exact hmem
  rw [hfilt]
  simp

theorem polymerZ_decomp {inc : Γ → Γ → Prop}
    (hinc_refl : ∀ γ, inc γ γ) (hinc_symm : ∀ γ₁ γ₂, inc γ₁ γ₂ → inc γ₂ γ₁)
    (w : Γ → ℂ) (Λ : Finset Γ) {γ : Γ} (hγ : γ ∈ Λ) :
    polymerZ inc w Λ =
      polymerZ inc w (Λ.erase γ) +
      w γ * polymerZ inc w (Λ.filter fun γ' => ¬ inc γ γ') := by
  unfold polymerZ
  let F := Λ.powerset.filter (PolymerCompat inc)

  rw [← Finset.sum_filter_add_sum_filter_not F (fun S => γ ∉ S)]
  congr 1
  ·
    congr 1
    ext S
    simp only [F, Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]
    tauto
  ·
    rw [Finset.mul_sum]
    refine (Finset.sum_nbij (fun T => insert γ T) ?_ ?_ ?_ ?_).symm
    ·
      intro T hT
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT
      obtain ⟨hT_sub, hT_compat⟩ := hT
      simp only [F, Finset.mem_filter, Finset.mem_powerset, not_not]
      refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self γ T⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact hγ
        · exact (Finset.mem_filter.mp (hT_sub hxT)).1
      · intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | haT <;>
          rcases Finset.mem_insert.mp hb with rfl | hbT
        · exact False.elim (hab rfl)
        · exact (Finset.mem_filter.mp (hT_sub hbT)).2
        · intro hab; exact (Finset.mem_filter.mp (hT_sub haT)).2 (hinc_symm a b hab)
        · exact hT_compat a haT b hbT hab
    ·
      intro T₁ hT₁ T₂ hT₂ heq
      have h1 : γ ∉ T₁ := fun h =>
        (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hT₁).1) h)).2
          (hinc_refl γ)
      have h2 : γ ∉ T₂ := fun h =>
        (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hT₂).1) h)).2
          (hinc_refl γ)
      have he := congrArg (fun S => S.erase γ) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using he
    ·
      intro S hS
      rw [Finset.mem_coe, Finset.mem_filter] at hS
      obtain ⟨hSF, hnot⟩ := hS
      have hγS : γ ∈ S := not_not.mp hnot
      simp only [F, Finset.mem_filter, Finset.mem_powerset] at hSF
      obtain ⟨hS_sub, hS_compat⟩ := hSF
      refine ⟨S.erase γ, Finset.mem_coe.mpr ?_, Finset.insert_erase hγS⟩
      simp only [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, ?_⟩
      · intro x hx
        obtain ⟨hxne, hxS⟩ := Finset.mem_erase.mp hx
        exact Finset.mem_filter.mpr ⟨hS_sub hxS, hS_compat γ hγS x hxS (Ne.symm hxne)⟩
      · intro a ha b hb hab
        exact hS_compat a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab
    ·
      intro T hT
      have hnot : γ ∉ T := fun h =>
        (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) h)).2
          (hinc_refl γ)
      rw [Finset.prod_insert hnot]

theorem polymerZ_shearer_lll {inc : Γ → Γ → Prop}
    (hinc_refl : ∀ γ, inc γ γ) (hinc_symm : ∀ γ₁ γ₂, inc γ₁ γ₂ → inc γ₂ γ₁)
    (w : Γ → ℂ) (U : Finset Γ) (x : Γ → ℝ)
    (hx_pos : ∀ γ, 0 < x γ) (hx_lt : ∀ γ, x γ < 1)
    (hlll : ∀ γ ∈ U,
      ‖w γ‖ ≤ x γ * ∏ γ' ∈ (U.filter (inc γ)).erase γ, (1 - x γ')) :
    ∀ Λ ⊆ U,
      polymerZ inc w Λ ≠ 0 ∧
      ∀ γ ∈ Λ,
        ‖polymerZ inc w (Λ.erase γ)‖ ≤ (1 / (1 - x γ)) * ‖polymerZ inc w Λ‖ ∧
        ‖polymerZ inc w Λ - polymerZ inc w (Λ.erase γ)‖ ≤
          x γ * ‖polymerZ inc w (Λ.erase γ)‖ := by
  intro Λ
  induction Λ using Finset.strongInduction with
  | H Λ ih =>
    intro hΛU
    by_cases hempty : Λ = ∅
    · subst hempty
      refine ⟨by rw [polymerZ_empty]; exact one_ne_zero, fun γ hγ => False.elim (Finset.notMem_empty γ hγ)⟩
    ·
      have htele : ∀ (B : Finset Γ), B ⊂ Λ → ∀ A ⊆ B,
          ‖polymerZ inc w A‖ ≤
            (∏ γ' ∈ B \ A, (1 / (1 - x γ'))) * ‖polymerZ inc w B‖ := by
        intro B hB_ssub
        induction B using Finset.strongInduction with
        | H B ihB =>
          intro A hAB
          by_cases heq : A = B
          · subst heq; simp
          · have hdiff_ne : (B \ A).Nonempty := Finset.sdiff_nonempty.mpr (fun h => heq (Finset.Subset.antisymm hAB h))
            obtain ⟨g, hg_mem⟩ := hdiff_ne
            obtain ⟨hgB, hgNotA⟩ := Finset.mem_sdiff.mp hg_mem
            have hA_sub : A ⊆ B.erase g := by
              intro y hy
              exact Finset.mem_erase.mpr ⟨fun h => hgNotA (h ▸ hy), hAB hy⟩
            have hstep := ihB (B.erase g) (Finset.erase_ssubset hgB)
              ((Finset.erase_ssubset hgB).trans hB_ssub) A hA_sub
            have hratio := (ih B hB_ssub (hB_ssub.subset.trans hΛU)).2 g hgB
            have hdiff_eq : B \ A = insert g ((B.erase g) \ A) := by
              ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
              by_cases hyg : y = g
              · subst hyg; simp [hgB, hgNotA]
              · simp [hyg]
            have hg_not_in : g ∉ (B.erase g) \ A := by simp
            rw [hdiff_eq, Finset.prod_insert hg_not_in]
            have hprod_nn : 0 ≤ ∏ γ' ∈ (B.erase g) \ A, (1 / (1 - x γ')) :=
              Finset.prod_nonneg fun γ' _ => div_nonneg zero_le_one (by linarith [hx_lt γ'])
            calc ‖polymerZ inc w A‖
                ≤ (∏ γ' ∈ (B.erase g) \ A, (1 / (1 - x γ'))) * ‖polymerZ inc w (B.erase g)‖ := hstep
              _ ≤ (∏ γ' ∈ (B.erase g) \ A, (1 / (1 - x γ'))) *
                    ((1 / (1 - x g)) * ‖polymerZ inc w B‖) :=
                  mul_le_mul_of_nonneg_left hratio.1 hprod_nn
              _ = (1 / (1 - x g)) * (∏ γ' ∈ (B.erase g) \ A, (1 / (1 - x γ'))) *
                    ‖polymerZ inc w B‖ := by ring

      have hkey : ∀ γ ∈ Λ,
          polymerZ inc w Λ ≠ 0 ∧
          ‖polymerZ inc w (Λ.erase γ)‖ ≤ (1 / (1 - x γ)) * ‖polymerZ inc w Λ‖ ∧
          ‖polymerZ inc w Λ - polymerZ inc w (Λ.erase γ)‖ ≤
            x γ * ‖polymerZ inc w (Λ.erase γ)‖ := by
        intro γ hγ
        let Λ₁ := Λ.erase γ
        let Λ₂ := Λ.filter fun γ' => ¬ inc γ γ'
        have hΛ₁_ssub : Λ₁ ⊂ Λ := Finset.erase_ssubset hγ
        have hΛ₁_ne : polymerZ inc w Λ₁ ≠ 0 := (ih Λ₁ hΛ₁_ssub (hΛ₁_ssub.subset.trans hΛU)).1
        have hΛ₂_sub : Λ₂ ⊆ Λ₁ := by
          intro y hy
          obtain ⟨hyΛ, hyn⟩ := Finset.mem_filter.mp hy
          exact Finset.mem_erase.mpr ⟨fun h => hyn (h ▸ hinc_refl γ), hyΛ⟩
        have hdiff_sub : Λ₁ \ Λ₂ ⊆ (U.filter (inc γ)).erase γ := by
          intro y hy
          obtain ⟨hy₁, hy₂⟩ := Finset.mem_sdiff.mp hy
          obtain ⟨hyne, hyΛ⟩ := Finset.mem_erase.mp hy₁
          simp only [Λ₂, Finset.mem_filter, not_and, not_not] at hy₂
          exact Finset.mem_erase.mpr ⟨hyne, Finset.mem_filter.mpr ⟨hΛU hyΛ, hy₂ hyΛ⟩⟩
        have hprod_le : (∏ γ' ∈ Λ₁ \ Λ₂, (1 / (1 - x γ'))) ≤
            ∏ γ' ∈ (U.filter (inc γ)).erase γ, (1 / (1 - x γ')) := by
          rw [← Finset.prod_sdiff hdiff_sub]
          refine le_mul_of_one_le_left
            (Finset.prod_nonneg fun γ' _ => div_nonneg zero_le_one (by linarith [hx_lt γ'])) ?_
          have hone : ∀ s : Finset Γ, (∀ γ' ∈ s, (1 : ℝ) ≤ 1 / (1 - x γ')) →
              1 ≤ ∏ γ' ∈ s, (1 / (1 - x γ')) := by
            intro s
            induction s using Finset.induction_on with
            | empty => intro _; simp
            | insert a s ha ihs =>
              intro hs
              rw [Finset.prod_insert ha]
              exact one_le_mul_of_one_le_of_one_le (hs a (Finset.mem_insert_self a s))
                (ihs fun b hb => hs b (Finset.mem_insert_of_mem hb))
          exact hone _ fun γ' _ =>
            (one_le_div (by linarith [hx_lt γ'])).mpr (by linarith [hx_pos γ'])
        have hZ₂_le : ‖polymerZ inc w Λ₂‖ ≤
            (∏ γ' ∈ (U.filter (inc γ)).erase γ, (1 / (1 - x γ'))) * ‖polymerZ inc w Λ₁‖ :=
          (htele Λ₁ hΛ₁_ssub Λ₂ hΛ₂_sub).trans (mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _))
        have hdecomp := polymerZ_decomp hinc_refl hinc_symm w Λ hγ
        have hdiff_eq : polymerZ inc w Λ - polymerZ inc w Λ₁ = w γ * polymerZ inc w Λ₂ := by
          dsimp only [Λ₁, Λ₂]; rw [hdecomp]; ring
        have hdiff_bound : ‖polymerZ inc w Λ - polymerZ inc w Λ₁‖ ≤ x γ * ‖polymerZ inc w Λ₁‖ := by
          rw [hdiff_eq, norm_mul]
          have hprod_cancel : (∏ γ' ∈ (U.filter (inc γ)).erase γ, (1 - x γ')) *
              (∏ γ' ∈ (U.filter (inc γ)).erase γ, (1 / (1 - x γ'))) = 1 := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_eq_one fun γ' _ => ?_
            have hne : 1 - x γ' ≠ 0 := by linarith [hx_lt γ']
            field_simp [hne]
          calc ‖w γ‖ * ‖polymerZ inc w Λ₂‖
              ≤ (x γ * ∏ γ' ∈ (U.filter (inc γ)).erase γ, (1 - x γ')) *
                  ((∏ γ' ∈ (U.filter (inc γ)).erase γ, (1 / (1 - x γ'))) * ‖polymerZ inc w Λ₁‖) :=
                mul_le_mul (hlll γ (hΛU hγ)) hZ₂_le (norm_nonneg _)
                  (mul_nonneg (hx_pos γ).le (Finset.prod_nonneg fun γ' _ => by linarith [hx_lt γ']))
            _ = x γ * ((∏ γ' ∈ (U.filter (inc γ)).erase γ, (1 - x γ')) *
                  (∏ γ' ∈ (U.filter (inc γ)).erase γ, (1 / (1 - x γ')))) *
                  ‖polymerZ inc w Λ₁‖ := by ring
            _ = x γ * ‖polymerZ inc w Λ₁‖ := by rw [hprod_cancel, mul_one]
        have hlow : (1 - x γ) * ‖polymerZ inc w Λ₁‖ ≤ ‖polymerZ inc w Λ‖ := by
          have htri := norm_sub_norm_le (polymerZ inc w Λ₁) (polymerZ inc w Λ)
          rw [norm_sub_rev] at htri
          linarith
        have hZ₁_pos : 0 < ‖polymerZ inc w Λ₁‖ := norm_pos_iff.mpr hΛ₁_ne
        have hZ_pos : 0 < ‖polymerZ inc w Λ‖ :=
          lt_of_lt_of_le (mul_pos (by linarith [hx_lt γ]) hZ₁_pos) hlow
        have hratio : ‖polymerZ inc w Λ₁‖ ≤ (1 / (1 - x γ)) * ‖polymerZ inc w Λ‖ := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ (by linarith [hx_lt γ])]
          linarith
        exact ⟨norm_pos_iff.mp hZ_pos, hratio, hdiff_bound⟩
      obtain ⟨γ₀, hγ₀⟩ := Finset.ne_empty_iff_nonempty.mp hempty
      exact ⟨(hkey γ₀ hγ₀).1, fun γ hγ => ⟨(hkey γ hγ).2.1, (hkey γ hγ).2.2⟩⟩

theorem polymer_uniform_lll {inc : Γ → Γ → Prop}
    (hinc_refl : ∀ γ, inc γ γ) (hinc_symm : ∀ γ₁ γ₂, inc γ₁ γ₂ → inc γ₂ γ₁)
    (w : Γ → ℂ) (U : Finset Γ) {D : ℕ} (hD : 1 ≤ D)
    (hdeg : ∀ γ ∈ U, ((U.filter (inc γ)).erase γ).card ≤ D)
    (hact : ∀ γ ∈ U, ‖w γ‖ ≤ 1 / (Real.exp 1 * ((D : ℝ) + 1))) :
    ∀ Λ ⊆ U, polymerZ inc w Λ ≠ 0 := by
  let x : Γ → ℝ := fun _ => 1 / ((D : ℝ) + 1)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hD1_pos : (0 : ℝ) < (D : ℝ) + 1 := by linarith
  have hx_pos : ∀ γ, 0 < x γ := fun _ => div_pos one_pos hD1_pos
  have hx_lt : ∀ γ, x γ < 1 := fun _ => by
    dsimp only [x]
    rw [div_lt_one hD1_pos]
    have h1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    linarith
  have hbase : 1 / Real.exp 1 ≤ (1 - 1 / ((D : ℝ) + 1)) ^ D := by

    have h1 : 1 - 1 / ((D : ℝ) + 1) = (D : ℝ) / ((D : ℝ) + 1) := by field_simp [hD1_pos.ne']; ring
    rw [h1]
    have h2 : (1 + 1 / (D : ℝ)) ^ D ≤ Real.exp 1 := by
      have hstep : 1 + 1 / (D : ℝ) ≤ Real.exp (1 / (D : ℝ)) := by
        linarith [Real.add_one_le_exp (1 / (D : ℝ))]
      calc (1 + 1 / (D : ℝ)) ^ D
          ≤ (Real.exp (1 / (D : ℝ))) ^ D := pow_le_pow_left₀ (by positivity) hstep D
        _ = Real.exp ((D : ℝ) * (1 / (D : ℝ))) := (Real.exp_natCast_mul _ _).symm
        _ = Real.exp 1 := by rw [mul_one_div_cancel hD_pos.ne']
    have hinv : ((D : ℝ) / ((D : ℝ) + 1)) ^ D = 1 / (1 + 1 / (D : ℝ)) ^ D := by
      rw [one_div, ← inv_pow]
      congr 1; field_simp [hD_pos.ne', hD1_pos.ne']
    rw [hinv]
    exact one_div_le_one_div_of_le (by positivity) h2
  refine fun Λ hΛ => (polymerZ_shearer_lll hinc_refl hinc_symm w U x hx_pos hx_lt (fun γ hγ => ?_) Λ hΛ).1
  have hprod : (1 - 1 / ((D : ℝ) + 1)) ^ D ≤
      ∏ γ' ∈ (U.filter (inc γ)).erase γ, (1 - x γ') := by
    dsimp only [x]
    rw [Finset.prod_const]
    have h01 : 0 ≤ 1 - 1 / ((D : ℝ) + 1) := by linarith [hx_lt γ]
    have hle1 : 1 - 1 / ((D : ℝ) + 1) ≤ 1 := by linarith [hx_pos γ]
    exact pow_le_pow_of_le_one h01 hle1 (hdeg γ hγ)
  calc ‖w γ‖
      ≤ 1 / (Real.exp 1 * ((D : ℝ) + 1)) := hact γ hγ
    _ = (1 / ((D : ℝ) + 1)) * (1 / Real.exp 1) := by
        field_simp [hD1_pos.ne', (Real.exp_pos 1).ne']
    _ ≤ (1 / ((D : ℝ) + 1)) * (1 - 1 / ((D : ℝ) + 1)) ^ D :=
        mul_le_mul_of_nonneg_left hbase (by positivity)
    _ ≤ x γ * ∏ γ' ∈ (U.filter (inc γ)).erase γ, (1 - x γ') :=
        mul_le_mul_of_nonneg_left hprod (hx_pos γ).le

end PolymerGas

section SharpFactors

variable {I J G : Type} [Fintype I] [TopologicalSpace G]
variable {ε : ℝ} {s Δ : ℕ} (H : Factors I J G ε s Δ)
variable [CompactSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsProbabilityMeasure ν]

theorem sharp_held_ne {δ : ℝ} (hε1 : ε < 1) (hδ_pos : 0 < δ) (hδ_lt : δ < 1 / 2)
    (hsmall : (Real.exp ((Δ : ℝ) * ε) - 1) * ((1 + δ) / (1 - δ)) ^ ((s - 1) * Δ) ≤ δ)
    (S : Finset J) :
    (∀ (B : Finset I) (V : I → G), held H ν S B V ≠ 0) ∧
    ∀ (B : Finset I) (l : I) (V : I → G),
      ∫ U, ‖held H ν S (insert l B) (B.piecewise V U)‖ ∂(Measure.pi fun _ : I => ν) ≤
        ((1 + δ) / (1 - δ)) * ‖held H ν S B V‖ := by
  let κ : ℝ := (1 + δ) / (1 - δ)
  have h1mδ_pos : 0 < 1 - δ := by linarith
  have hκ_ge1 : 1 ≤ κ := by
    dsimp only [κ]
    rw [one_le_div h1mδ_pos]
    linarith
  have hκ_pos : 0 ≤ κ := zero_le_one.trans hκ_ge1
  induction S using Finset.strongInduction with
  | H S ih =>
    have key (B : Finset I) (l : I) (V : I → G) (meet : ∃ j ∈ S, l ∈ H.supp j) :
        ∃ z : ℂ, z ≠ 0 ∧ ∀ U, ‖held H ν S (insert l B) (B.piecewise V U) - z‖ ≤ δ * ‖z‖ := by
      let T := S.filter fun j => l ∈ H.supp j
      let R := S.filter fun j => l ∉ H.supp j
      have less : R ⊂ S := by
        refine Finset.filter_ssubset.mpr ?_
        obtain ⟨j, hj, hl⟩ := meet
        exact ⟨j, hj, not_not.mpr hl⟩
      obtain ⟨ne, avg⟩ := ih R less

      let E₀ := (T.biUnion H.supp).erase l
      have hT : T.card ≤ Δ := H.few S l
      have hE₀ : E₀.card ≤ (s - 1) * Δ := by
        have hsub : E₀ ⊆ T.biUnion (fun j => (H.supp j).erase l) := by
          intro i hi
          obtain ⟨hine, hbi⟩ := Finset.mem_erase.mp hi
          obtain ⟨j, hjT, hij⟩ := Finset.mem_biUnion.mp hbi
          exact Finset.mem_biUnion.mpr ⟨j, hjT, Finset.mem_erase.mpr ⟨hine, hij⟩⟩
        have hcard_each : ∀ j ∈ T, ((H.supp j).erase l).card ≤ s - 1 := by
          intro j hjT
          have hl_mem : l ∈ H.supp j := (Finset.mem_filter.mp hjT).2
          have hle := H.size j
          rw [Finset.card_erase_of_mem hl_mem]
          omega
        calc E₀.card
            ≤ (T.biUnion (fun j => (H.supp j).erase l)).card := Finset.card_le_card hsub
          _ ≤ T.card * (s - 1) := Finset.card_biUnion_le_card_mul T _ (s - 1) hcard_each
          _ = (s - 1) * T.card := mul_comm _ _
          _ ≤ (s - 1) * Δ := Nat.mul_le_mul_left (s - 1) hT
      refine ⟨held H ν R B V, ne B V, fun U => ?_⟩
      let W := B.piecewise V U
      let C := insert l B
      have same : held H ν R C W = held H ν R B V := by
        rw [held_drop H ν (fun j hj => (Finset.mem_filter.mp hj).2)]
        exact held_congr H ν R B fun i hi => by simp [W, hi]
      let g (X : I → G) : ℂ := ∏ j ∈ T, H.h j (C.piecewise W X) - 1
      have gc : Continuous g :=
        ((prod_cont H T).comp (pw_cont C continuous_const continuous_id)).sub continuous_const

      have gl (X Y : I → G) (h : ∀ i ∈ E₀, X i = Y i) : g X = g Y := by
        refine congrArg (· - 1) (Finset.prod_congr rfl fun j hj => H.local_ j _ _ fun i hi => ?_)
        by_cases hil : i = l
        · subst hil
          simp [C, Finset.piecewise]
        · have hiE₀ : i ∈ E₀ := Finset.mem_erase.mpr ⟨hil, Finset.mem_biUnion.mpr ⟨j, hj, hi⟩⟩
          by_cases c : i ∈ C <;> simp [Finset.piecewise, c, h i hiE₀]
      have gb (X : I → G) : ‖g X‖ ≤ Real.exp ((Δ : ℝ) * ε) - 1 := by
        have b := Finset.norm_prod_one_add_sub_one_le T fun j => H.h j (C.piecewise W X) - 1
        simp only [add_sub_cancel] at b
        refine b.trans (sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1)
        have e0 : 0 ≤ ε := by
          obtain ⟨j, _⟩ := meet
          exact (norm_nonneg _).trans (H.near j X)
        refine (Finset.sum_le_card_nsmul T _ ε fun j _ => H.near j _).trans ?_
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hT) e0
      have split : held H ν S C W - held H ν R B V =
          ∫ X, g X * held H ν R (C ∪ E₀) (C.piecewise W X) ∂Measure.pi fun _ : I => ν := by
        rw [← split_off H ν R C E₀ W gc gl, ← same]
        have ci (Q : Finset J) : Continuous fun X => ∏ j ∈ Q, H.h j (C.piecewise W X) :=
          (prod_cont H Q).comp (pw_cont C continuous_const continuous_id)
        refine (integral_sub (integrable_cont (ci S)) (integrable_cont (ci R))).symm.trans ?_
        refine integral_congr_ae (Eventually.of_forall fun X => ?_)
        have e := Finset.prod_filter_mul_prod_filter_not S (fun j => l ∈ H.supp j)
          fun j => H.h j (C.piecewise W X)
        dsimp only
        rw [← e]
        change _ = (∏ j ∈ T, _ - 1) * ∏ j ∈ R, _
        ring
      have hc : Continuous fun X => held H ν R (C ∪ E₀) (C.piecewise W X) :=
        (held_cont H ν R _).comp (pw_cont C continuous_const continuous_id)
      have η0 : 0 ≤ Real.exp ((Δ : ℝ) * ε) - 1 := (norm_nonneg _).trans (gb V)
      have sweep := sweep_norm H ν hκ_pos avg C W E₀
      rw [same] at sweep
      change ‖held H ν S C W - held H ν R B V‖ ≤ _
      rw [split]
      calc ‖∫ X, g X * held H ν R (C ∪ E₀) (C.piecewise W X) ∂Measure.pi fun _ : I => ν‖
          ≤ ∫ X, (Real.exp ((Δ : ℝ) * ε) - 1) * ‖held H ν R (C ∪ E₀) (C.piecewise W X)‖
              ∂Measure.pi fun _ : I => ν := by
            refine (norm_integral_le_integral_norm _).trans (integral_mono
              (integrable_cont (gc.mul hc).norm) ((integrable_cont hc.norm).const_mul _) fun X => ?_)
            dsimp only
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (gb X) (norm_nonneg _)
        _ ≤ (Real.exp ((Δ : ℝ) * ε) - 1) * (κ ^ ((s - 1) * Δ) * ‖held H ν R B V‖) := by
            rw [integral_const_mul]
            refine mul_le_mul_of_nonneg_left (sweep.trans ?_) η0
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hκ_ge1 hE₀) (norm_nonneg _)
        _ ≤ δ * ‖held H ν R B V‖ := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)

    have near (B : Finset I) (l : I) (V : I → G) (meet : ∃ j ∈ S, l ∈ H.supp j) :
        held H ν S B V ≠ 0 ∧ ∫ U, ‖held H ν S (insert l B) (B.piecewise V U)‖
          ∂(Measure.pi fun _ : I => ν) ≤ κ * ‖held H ν S B V‖ := by
      obtain ⟨z, z0, hz⟩ := key B l V meet
      have hc : Continuous fun U => held H ν S (insert l B) (B.piecewise V U) :=
        (held_cont H ν S _).comp (pw_cont B continuous_const continuous_id)
      have p := norm_pos_iff.mpr z0
      have a : ‖held H ν S B V - z‖ ≤ δ * ‖z‖ := by
        have e : held H ν S B V - z = ∫ U, (held H ν S (insert l B) (B.piecewise V U) - z)
            ∂Measure.pi fun _ : I => ν := by
          rw [integral_sub (integrable_cont hc) (integrable_const z), ← held_average H ν S B l V]
          simp
        rw [e]
        refine (norm_integral_le_of_norm_le_const (Eventually.of_forall hz)).trans_eq ?_
        simp
      have b := norm_sub_norm_le z (z - held H ν S B V)
      rw [sub_sub_cancel, norm_sub_rev z] at b
      have hlow : (1 - δ) * ‖z‖ ≤ ‖held H ν S B V‖ := by linarith
      have hne : held H ν S B V ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (mul_pos h1mδ_pos p) hlow)
      have c : ∫ U, ‖held H ν S (insert l B) (B.piecewise V U)‖ ∂(Measure.pi fun _ : I => ν) ≤
          ∫ _, (1 + δ) * ‖z‖ ∂(Measure.pi fun _ : I => ν) := by
        refine integral_mono (integrable_cont hc.norm) (integrable_const _) fun U => ?_
        have htri := norm_le_norm_add_norm_sub' (held H ν S (insert l B) (B.piecewise V U)) z
        linarith [htri, hz U]
      simp only [integral_const, probReal_univ, one_smul] at c
      have hscale : (1 + δ) * ‖z‖ ≤ κ * ‖held H ν S B V‖ := by
        dsimp only [κ]
        rw [div_mul_eq_mul_div, le_div_iff₀ h1mδ_pos]
        have hmul := mul_le_mul_of_nonneg_left hlow (show 0 ≤ 1 + δ by linarith)
        linarith
      exact ⟨hne, c.trans hscale⟩
    refine ⟨fun B V => ?_, fun B l V => ?_⟩
    · by_cases h : ∃ l : I, ∃ j ∈ S, l ∈ H.supp j
      · obtain ⟨l, hl⟩ := h
        exact (near B l V hl).1
      ·
        push Not at h
        have hconst : ∀ j ∈ S, ∀ U, H.h j U = H.h j V := fun j hj U =>
          H.local_ j U V fun i hi => False.elim (h i j hj hi)
        have hprod : held H ν S B V = ∏ j ∈ S, H.h j V := by
          unfold held
          have heq : ∀ U, ∏ j ∈ S, H.h j (B.piecewise V U) = ∏ j ∈ S, H.h j V := fun U =>
            Finset.prod_congr rfl fun j hj => hconst j hj _
          simp_rw [heq]
          simp
        rw [hprod]
        refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
        have hne1 : ‖H.h j V - 1‖ ≤ ε := H.near j V
        have hlow := norm_sub_norm_le (1 : ℂ) (1 - H.h j V)
        rw [sub_sub_cancel, norm_one, norm_sub_rev] at hlow
        exact norm_pos_iff.mp (by linarith)
    · by_cases meet : ∃ j ∈ S, l ∈ H.supp j
      · exact (near B l V meet).2
      · push Not at meet
        have hdrop : ∀ U, held H ν S (insert l B) (B.piecewise V U) = held H ν S B V := fun U => by
          rw [held_drop H ν meet]
          exact held_congr H ν S B fun i hi => by simp [Finset.piecewise, hi]
        simp_rw [hdrop]
        simp only [integral_const, probReal_univ, one_smul]
        exact le_mul_of_one_le_left (norm_nonneg _) hκ_ge1

end SharpFactors

section SharpGauge

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

lemma pow_52_div_51_le_three : ((52 : ℝ) / 51) ^ 51 ≤ 3 := by
  have h1 : (52 : ℝ) / 51 ≤ Real.exp (1 / 51) := by
    have h := Real.add_one_le_exp (1 / 51 : ℝ)
    linarith
  have h2 : ((52 : ℝ) / 51) ^ 51 ≤ Real.exp 1 := by
    calc ((52 : ℝ) / 51) ^ 51
        ≤ (Real.exp (1 / 51)) ^ 51 := pow_le_pow_left₀ (by norm_num) h1 51
      _ = Real.exp ((51 : ℝ) * (1 / 51)) := (Real.exp_natCast_mul _ _).symm
      _ = Real.exp 1 := by norm_num
  have h3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  linarith

theorem sharp_zero_free_disc (D : Action G) {M : ℝ} (hM : D.Bound M) (ν : Measure G)
    [IsProbabilityMeasure ν] (n : ℕ) {z : ℂ} (hz : ‖z‖ * M ≤ 1 / 12000) :
    partition (Action.none G) D ν n z ≠ 0 := by
  have hu := shift_inj (2 * n) (2 * n) (2 * n) (2 * n)
  have z1 : ‖z‖ * M ≤ 1 := hz.trans (by norm_num)
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM.1 1)
  have z0 : 0 ≤ ‖z‖ * M := mul_nonneg (norm_nonneg z) M0
  let H := weights D hM hu z z1
  have hε1 : 2 * (‖z‖ * M) < 1 := by linarith
  have hsmall : (Real.exp (((4 * Fintype.card (Fin 4) + 1 : ℕ) : ℝ) * (2 * (‖z‖ * M))) - 1) *
      ((1 + (1 / 103 : ℝ)) / (1 - (1 / 103 : ℝ))) ^ ((4 - 1) * (4 * Fintype.card (Fin 4) + 1)) ≤
      (1 / 103 : ℝ) := by
    simp only [Fintype.card_fin]
    have hκ : (1 + (1 / 103 : ℝ)) / (1 - (1 / 103 : ℝ)) = 52 / 51 := by norm_num
    rw [hκ]
    have hpow_eq : (4 - 1) * (4 * 4 + 1) = 51 := by norm_num
    rw [hpow_eq]
    have h17 : (((4 * 4 + 1 : ℕ) : ℝ)) = 17 := by norm_num
    rw [h17]
    have hx_le : (17 : ℝ) * (2 * (‖z‖ * M)) ≤ 34 / 12000 := by linarith
    have hx_nn : 0 ≤ (17 : ℝ) * (2 * (‖z‖ * M)) := by positivity
    have hx_lt1 : (17 : ℝ) * (2 * (‖z‖ * M)) < 1 := by linarith
    have hexp_le : Real.exp ((17 : ℝ) * (2 * (‖z‖ * M))) - 1 ≤ 1 / 310 := by
      have hb := Real.exp_bound_div_one_sub_of_interval (x := (17 : ℝ) * (2 * (‖z‖ * M)))
        hx_nn hx_lt1
      have hdiv : 1 / (1 - (17 : ℝ) * (2 * (‖z‖ * M))) ≤ 1 + 1 / 310 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      linarith
    have hpow_le : ((52 : ℝ) / 51) ^ 51 ≤ 3 := pow_52_div_51_le_three
    have hexp_nn : 0 ≤ Real.exp ((17 : ℝ) * (2 * (‖z‖ * M))) - 1 := by
      linarith [Real.one_le_exp hx_nn]
    nlinarith
  have hne := (sharp_held_ne H ν hε1 (by norm_num : (0 : ℝ) < 1 / 103)
    (by norm_num : (1 / 103 : ℝ) < 1 / 2) hsmall Finset.univ).1 ∅ (fun _ => 1)
  refine fun e => hne (Eq.trans ?_ e)
  unfold held partition
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  dsimp only
  simp only [Finset.piecewise_empty]
  have none : total (Action.none G) n U = 0 := energy_none _ U
  rw [none, Complex.ofReal_zero, zero_add, Fintype.prod_sum_type]
  simp only [H, weights, Sum.elim_inl, Sum.elim_inr]
  rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  unfold total energy
  rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← neg_add, ← mul_add]
  congr 2
  simp only [Fintype.sum_prod_type]
  push_cast
  simp only [Finset.sum_div]

theorem zero_free_improvement_factor {r : ℝ} (hr : r = 1 / 2 ^ 77) :
    (10 : ℝ) ^ 19 * r < 1 / 12000 := by
  subst hr; norm_num

theorem sharp_zero_free_start (D : Action G) {M : ℝ} (hM_pos : 0 < M) (hM : D.Bound M)
    (ν : Measure G) [IsProbabilityMeasure ν] :
    ∀ n : ℕ, ZeroFree (Action.none G) D ν (1 / (24000 * M)) (1 / (24000 * M)) n := by
  intro n c c₀ hc z hz
  refine sharp_zero_free_disc D hM ν n ?_
  rw [mem_ball, dist_eq_norm] at hz
  have t := norm_le_norm_add_norm_sub' z (c : ℂ)
  rw [Complex.norm_real, Real.norm_of_nonneg c₀] at t
  have hz_le : ‖z‖ ≤ 1 / (12000 * M) := by
    have hsum : 1 / (24000 * M) + 1 / (24000 * M) = 1 / (12000 * M) := by ring
    linarith
  have hmul := mul_le_mul_of_nonneg_right hz_le hM_pos.le
  rwa [show 1 / (12000 * M) * M = 1 / 12000 by field_simp [hM_pos.ne']] at hmul

end SharpGauge

end YMMassGap.ClayTrack
