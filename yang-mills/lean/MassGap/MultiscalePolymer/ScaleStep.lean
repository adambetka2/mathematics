module

public import MassGap.MultiscalePolymer.KoteckyPreiss
public import MassGap.ClayTrack.GroupCurvature
public import MassGap.ClayTrack.GeneralGroupRigidity

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

open scoped Classical
open Set Real Topology Filter Metric Finset BigOperators
open YMMassGap.ContinuumTarget YMMassGap.ClayTrack

namespace YMMassGap.MultiscalePolymer

section CoarseGraining

variable {Vf Vc Γ : Type*} [Fintype Vc] [DecidableEq Vf] [DecidableEq Vc] [DecidableEq Γ]

def coarseSupp (supp : Γ → Finset Vf) (proj : Vf → Vc) (γ : Γ) : Finset Vc :=
  (supp γ).image proj

def intraBlock (supp : Γ → Finset Vf) (proj : Vf → Vc) (Λ : Finset Γ) (b : Vc) : Finset Γ :=
  Λ.filter fun γ => ∀ x ∈ supp γ, proj x = b

def interBlock (supp : Γ → Finset Vf) (proj : Vf → Vc) (Λ : Finset Γ) : Finset Γ :=
  Λ.filter fun γ => ¬ ∃ b : Vc, ∀ x ∈ supp γ, proj x = b

omit [Fintype Vc] [DecidableEq Vf] [DecidableEq Γ] in
lemma intraBlock_subset (supp : Γ → Finset Vf) (proj : Vf → Vc) (Λ : Finset Γ) (b : Vc) :
    intraBlock supp proj Λ b ⊆ Λ :=
  Finset.filter_subset _ _

omit [DecidableEq Vf] [DecidableEq Γ] in
lemma interBlock_subset (supp : Γ → Finset Vf) (proj : Vf → Vc) (Λ : Finset Γ) :
    interBlock supp proj Λ ⊆ Λ :=
  Finset.filter_subset _ _

omit [DecidableEq Vf] [DecidableEq Γ] in
lemma interBlock_card_ge_two {supp : Γ → Finset Vf} {proj : Vf → Vc} {Λ : Finset Γ} {γ : Γ}
    (hγ : γ ∈ interBlock supp proj Λ) (hne : (supp γ).Nonempty) :
    2 ≤ (supp γ).card ∧ 2 ≤ (coarseSupp supp proj γ).card := by
  have hnot : ¬ ∃ b : Vc, ∀ x ∈ supp γ, proj x = b := (Finset.mem_filter.mp hγ).2
  rcases hne with ⟨x₀, hx₀⟩
  have hex : ∃ x₁ ∈ supp γ, proj x₁ ≠ proj x₀ := by
    by_contra hall
    push Not at hall
    exact hnot ⟨proj x₀, hall⟩
  rcases hex with ⟨x₁, hx₁, hne_b⟩
  have hc_sub : ({proj x₀, proj x₁} : Finset Vc) ⊆ coarseSupp supp proj γ := by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb1
    · exact Finset.mem_image_of_mem proj hx₀
    · rw [Finset.mem_singleton.mp hb1]; exact Finset.mem_image_of_mem proj hx₁
  have h2c : 2 ≤ (coarseSupp supp proj γ).card := by
    have hpair : ({proj x₀, proj x₁} : Finset Vc).card = 2 := Finset.card_pair hne_b.symm
    exact hpair ▸ Finset.card_le_card hc_sub
  have h2f : 2 ≤ (supp γ).card := h2c.trans Finset.card_image_le
  exact ⟨h2f, h2c⟩

omit [Fintype Vc] [DecidableEq Vf] [DecidableEq Γ] in

lemma intraBlock_disjoint_supp {supp : Γ → Finset Vf} {proj : Vf → Vc} {Λ : Finset Γ}
    {b₁ b₂ : Vc} (hne : b₁ ≠ b₂)
    {γ₁ γ₂ : Γ} (h1 : γ₁ ∈ intraBlock supp proj Λ b₁) (h2 : γ₂ ∈ intraBlock supp proj Λ b₂) :
    Disjoint (supp γ₁) (supp γ₂) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  have hb1 : proj x = b₁ := (Finset.mem_filter.mp h1).2 x hx1
  have hb2 : proj x = b₂ := (Finset.mem_filter.mp h2).2 x hx2
  exact hne (hb1.symm.trans hb2)

omit [Fintype Vc] in

lemma polymerZ_biUnion_intraBlock (supp : Γ → Finset Vf) (proj : Vf → Vc) (w : Γ → ℂ)
    (Λ : Finset Γ) (hne : ∀ γ ∈ Λ, (supp γ).Nonempty) (B : Finset Vc) :
    polymerZ (overlap supp) w (B.biUnion (intraBlock supp proj Λ)) =
      ∏ b ∈ B, polymerZ (overlap supp) w (intraBlock supp proj Λ b) := by
  induction B using Finset.induction_on with
  | empty =>
    simp [polymerZ_empty]
  | insert b B' hb ih =>
    rw [Finset.biUnion_insert, Finset.prod_insert hb, ← ih]
    refine polymerZ_disjoint_union w ?_ ?_
    · intro γ₁ hγ₁ γ₂ hγ₂
      rcases Finset.mem_biUnion.mp hγ₂ with ⟨b', hb', hγ₂'⟩
      have hne_b : b ≠ b' := fun h => hb (h ▸ hb')
      exact intraBlock_disjoint_supp hne_b hγ₁ hγ₂'
    · intro γ hγ
      exact hne γ (intraBlock_subset supp proj Λ b hγ)

theorem polymerZ_intra_inter_exact {supp : Γ → Finset Vf} {U Λ : Finset Γ} {w : Γ → ℂ}
    {c : Vf → ℝ} (hKP : KPCond supp U w c) (hΛ : Λ ⊆ U) (proj : Vf → Vc) :
    polymerZ (overlap supp) w Λ =
      (∏ b : Vc, polymerZ (overlap supp) w (intraBlock supp proj Λ b)) *
      ∑ S ∈ (interBlock supp proj Λ).powerset.filter (PolymerCompat (overlap supp)),
        (∏ γ ∈ S, w γ) *
          ∏ b : Vc,
            (polymerZ (overlap supp) w (avoid supp (intraBlock supp proj Λ b) (S.biUnion supp)) /
              polymerZ (overlap supp) w (intraBlock supp proj Λ b)) := by
  have hintra_ne : ∀ b : Vc, polymerZ (overlap supp) w (intraBlock supp proj Λ b) ≠ 0 :=
    fun b => kp_ne_zero hKP ((intraBlock_subset supp proj Λ b).trans hΛ)
  have hprod_ne : ∏ b : Vc, polymerZ (overlap supp) w (intraBlock supp proj Λ b) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun b _ => hintra_ne b
  have hunnorm :
      polymerZ (overlap supp) w Λ =
      ∑ S ∈ (interBlock supp proj Λ).powerset.filter (PolymerCompat (overlap supp)),
        (∏ γ ∈ S, w γ) *
          ∏ b : Vc, polymerZ (overlap supp) w (avoid supp (intraBlock supp proj Λ b) (S.biUnion supp)) := by
    let Λ_intra : Finset Γ := Finset.univ.biUnion (intraBlock supp proj Λ)
    have hdisj_ii : Disjoint (interBlock supp proj Λ) Λ_intra := by
      rw [Finset.disjoint_left]
      intro γ h1 h2
      rcases Finset.mem_biUnion.mp h2 with ⟨b, _, hb⟩
      exact (Finset.mem_filter.mp h1).2 ⟨b, (Finset.mem_filter.mp hb).2⟩
    have hunion_eq : interBlock supp proj Λ ∪ Λ_intra = Λ := by
      ext γ
      simp only [Finset.mem_union, interBlock, Λ_intra, Finset.mem_biUnion, Finset.mem_univ,
        true_and, intraBlock, Finset.mem_filter]
      constructor
      · rintro (⟨hγ, _⟩ | ⟨_, hγ, _⟩) <;> exact hγ
      · intro hγ
        by_cases hex : ∃ b : Vc, ∀ x ∈ supp γ, proj x = b
        · rcases hex with ⟨b, hb⟩; exact Or.inr ⟨b, hγ, hb⟩
        · exact Or.inl ⟨hγ, hex⟩
    have hprod_eq : ∀ S : Finset Γ,
        ∏ b : Vc, polymerZ (overlap supp) w (avoid supp (intraBlock supp proj Λ b) (S.biUnion supp)) =
        polymerZ (overlap supp) w (avoid supp Λ_intra (S.biUnion supp)) := by
      intro S
      have hbi : avoid supp Λ_intra (S.biUnion supp) =
          Finset.univ.biUnion (intraBlock supp proj (avoid supp Λ (S.biUnion supp))) := by
        ext γ
        simp only [avoid, Λ_intra, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
          true_and, intraBlock]
        constructor
        · rintro ⟨⟨b, hγΛ, hb⟩, hdisj⟩
          exact ⟨b, ⟨hγΛ, hdisj⟩, hb⟩
        · rintro ⟨b, ⟨hγΛ, hdisj⟩, hb⟩
          exact ⟨⟨b, hγΛ, hb⟩, hdisj⟩
      have hsub_eq : ∀ b : Vc,
          avoid supp (intraBlock supp proj Λ b) (S.biUnion supp) =
          intraBlock supp proj (avoid supp Λ (S.biUnion supp)) b := by
        intro b; ext γ; simp only [avoid, intraBlock, Finset.mem_filter]; tauto
      simp_rw [hsub_eq]
      rw [hbi]
      exact (polymerZ_biUnion_intraBlock supp proj w (avoid supp Λ (S.biUnion supp))
        (fun γ hγ => hKP.1 γ (hΛ (avoid_subset _ _ _ hγ))) Finset.univ).symm
    simp_rw [hprod_eq]
    unfold polymerZ
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma' ((interBlock supp proj Λ).powerset.filter (PolymerCompat (overlap supp)))
      (fun S => (avoid supp Λ_intra (S.biUnion supp)).powerset.filter (PolymerCompat (overlap supp)))
      (fun S T => (∏ γ ∈ S, w γ) * ∏ γ ∈ T, w γ)]
    refine (Finset.sum_nbij (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_).symm
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hS, hT⟩
      rcases Finset.mem_filter.mp hS with ⟨hSp, hSc⟩
      rcases Finset.mem_filter.mp hT with ⟨hTp, hTc⟩
      have hSs : p.1 ⊆ interBlock supp proj Λ := Finset.mem_powerset.mp hSp
      have hTs : p.2 ⊆ avoid supp Λ_intra (p.1.biUnion supp) := Finset.mem_powerset.mp hTp
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
      · rw [← hunion_eq]
        exact Finset.union_subset_union hSs (hTs.trans (avoid_subset _ _ _))
      · intro γ₁ h1 γ₂ h2 hne
        rcases Finset.mem_union.mp h1 with g1 | g1 <;>
        rcases Finset.mem_union.mp h2 with g2 | g2
        · exact hSc γ₁ g1 γ₂ g2 hne
        · have hd := (Finset.mem_filter.mp (hTs g2)).2
          have hsub1 : supp γ₁ ⊆ p.1.biUnion supp := Finset.subset_biUnion_of_mem supp g1
          exact disjoint_not_overlap (hd.symm.mono_left hsub1)
        · have hd := (Finset.mem_filter.mp (hTs g1)).2
          have hsub2 : supp γ₂ ⊆ p.1.biUnion supp := Finset.subset_biUnion_of_mem supp g2
          exact disjoint_not_overlap (hd.mono_right hsub2)
        · exact hTc γ₁ g1 γ₂ g2 hne
    · intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      rcases Finset.mem_sigma.mp hp₁ with ⟨hS1, hT1⟩
      rcases Finset.mem_sigma.mp hp₂ with ⟨hS2, hT2⟩
      have h1s : p₁.1 ⊆ interBlock supp proj Λ := Finset.mem_powerset.mp (Finset.mem_filter.mp hS1).1
      have h2s : p₁.2 ⊆ Λ_intra :=
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hT1).1).trans (avoid_subset _ _ _)
      have h3s : p₂.1 ⊆ interBlock supp proj Λ := Finset.mem_powerset.mp (Finset.mem_filter.mp hS2).1
      have h4s : p₂.2 ⊆ Λ_intra :=
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hT2).1).trans (avoid_subset _ _ _)
      have hfst : p₁.1 = p₂.1 := by
        have := congrArg (fun X => X ∩ interBlock supp proj Λ) heq
        simp only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h1s,
          Finset.inter_eq_left.mpr h3s,
          Finset.disjoint_iff_inter_eq_empty.mp (hdisj_ii.symm.mono_left h2s),
          Finset.disjoint_iff_inter_eq_empty.mp (hdisj_ii.symm.mono_left h4s),
          Finset.union_empty] at this
        exact this
      have hsnd : p₁.2 = p₂.2 := by
        have := congrArg (fun X => X ∩ Λ_intra) heq
        simp only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h2s,
          Finset.inter_eq_left.mpr h4s,
          Finset.disjoint_iff_inter_eq_empty.mp (hdisj_ii.mono_left h1s),
          Finset.disjoint_iff_inter_eq_empty.mp (hdisj_ii.mono_left h3s),
          Finset.empty_union] at this
        exact this
      cases p₁; cases p₂; simp only at hfst hsnd; subst hfst; subst hsnd; rfl
    · intro C hC
      rcases Finset.mem_filter.mp hC with ⟨hCp, hCc⟩
      have hCs : C ⊆ interBlock supp proj Λ ∪ Λ_intra := hunion_eq.symm ▸ Finset.mem_powerset.mp hCp
      refine ⟨⟨C ∩ interBlock supp proj Λ, C ∩ Λ_intra⟩, ?_, ?_⟩
      · refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩
          intro γ₁ h1 γ₂ h2 hne
          exact hCc γ₁ (Finset.mem_inter.mp h1).1 γ₂ (Finset.mem_inter.mp h2).1 hne
        · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
          · intro γ hγ
            rcases Finset.mem_inter.mp hγ with ⟨hγC, hγin⟩
            refine Finset.mem_filter.mpr ⟨hγin, ?_⟩
            rw [Finset.disjoint_right]
            intro x hx hxγ
            rcases Finset.mem_biUnion.mp hx with ⟨γ', hγ', hxγ'⟩
            rcases Finset.mem_inter.mp hγ' with ⟨hγ'C, hγ'out⟩
            have hne : γ ≠ γ' := fun h =>
              Finset.disjoint_left.mp hdisj_ii hγ'out (h ▸ hγin)
            exact hCc γ hγC γ' hγ'C hne ⟨x, Finset.mem_inter.mpr ⟨hxγ, hxγ'⟩⟩
          · intro γ₁ h1 γ₂ h2 hne
            exact hCc γ₁ (Finset.mem_inter.mp h1).1 γ₂ (Finset.mem_inter.mp h2).1 hne
      · dsimp only
        rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hCs]
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hS, hT⟩
      have hSs : p.1 ⊆ interBlock supp proj Λ := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      have hTs : p.2 ⊆ Λ_intra :=
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1).trans (avoid_subset _ _ _)
      exact (Finset.prod_union (hdisj_ii.mono hSs hTs)).symm
  rw [hunnorm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_div_distrib]
  field_simp [hprod_ne]

def renormActivity (supp : Γ → Finset Vf) (proj : Vf → Vc) (Λ : Finset Γ) (w : Γ → ℂ)
    (γ : Γ) : ℂ :=
  w γ * ∏ b ∈ coarseSupp supp proj γ,
    (polymerZ (overlap supp) w (avoid supp (intraBlock supp proj Λ b) (supp γ)) /
      polymerZ (overlap supp) w (intraBlock supp proj Λ b))

omit [Fintype Vc] [DecidableEq Γ] in

theorem renormActivity_norm_le {supp : Γ → Finset Vf} {U Λ : Finset Γ} {w : Γ → ℂ} {c : ℝ}
    (hKP : KPCond supp U w (fun _ => c)) (hΛ : Λ ⊆ U) (proj : Vf → Vc) (γ : Γ) :
    ‖renormActivity supp proj Λ w γ‖ ≤ ‖w γ‖ * Real.exp (c * ((supp γ).card : ℝ)) := by
  unfold renormActivity
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hblock : ∀ b ∈ coarseSupp supp proj γ,
      ‖polymerZ (overlap supp) w (avoid supp (intraBlock supp proj Λ b) (supp γ)) /
        polymerZ (overlap supp) w (intraBlock supp proj Λ b)‖ ≤
      Real.exp (c * (((supp γ).filter (fun x => proj x = b)).card : ℝ)) := by
    intro b _
    have hav : avoid supp (intraBlock supp proj Λ b) (supp γ) =
        avoid supp (intraBlock supp proj Λ b) ((supp γ).filter (fun x => proj x = b)) := by
      ext γ'
      simp only [avoid, intraBlock, Finset.mem_filter, Finset.disjoint_left]
      constructor
      · rintro ⟨⟨hγ'Λ, hγ'b⟩, hd⟩
        exact ⟨⟨hγ'Λ, hγ'b⟩, fun x hx hx' => hd hx hx'.1⟩
      · rintro ⟨⟨hγ'Λ, hγ'b⟩, hd⟩
        exact ⟨⟨hγ'Λ, hγ'b⟩, fun x hx hxγ => hd hx ⟨hxγ, hγ'b x hx⟩⟩
    rw [hav]
    have hbd := kp_avoid_ratio_le hKP ((intraBlock_subset supp proj Λ b).trans hΛ)
      ((supp γ).filter (fun x => proj x = b))
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hbd
  calc ∏ b ∈ coarseSupp supp proj γ,
          ‖polymerZ (overlap supp) w (avoid supp (intraBlock supp proj Λ b) (supp γ)) /
            polymerZ (overlap supp) w (intraBlock supp proj Λ b)‖
      ≤ ∏ b ∈ coarseSupp supp proj γ,
          Real.exp (c * (((supp γ).filter (fun x => proj x = b)).card : ℝ)) := by
        gcongr with b hb
        exact hblock b hb
    _ = Real.exp (∑ b ∈ coarseSupp supp proj γ,
          c * (((supp γ).filter (fun x => proj x = b)).card : ℝ)) :=
        (Real.exp_sum _ _).symm
    _ = Real.exp (c * ((supp γ).card : ℝ)) := by
        congr 1
        rw [← Finset.mul_sum]
        congr 1
        have hpart : ∑ b ∈ coarseSupp supp proj γ, ((supp γ).filter (fun x => proj x = b)).card =
            (supp γ).card := by
          have h := Finset.card_eq_sum_card_fiberwise (f := proj) (s := supp γ) (t := coarseSupp supp proj γ)
            (fun x hx => Finset.mem_image_of_mem proj hx)
          exact h.symm
        exact_mod_cast hpart

omit [DecidableEq Γ] in

theorem one_scale_kp_contraction [Fintype Vf]
    {supp : Γ → Finset Vf} {U Λ : Finset Γ} {w : Γ → ℂ} {c μ c' μ' α : ℝ} {M s_min : ℕ}
    (proj : Vf → Vc)
    (hM : KPMargin supp U w c μ) (hΛ : Λ ⊆ U)
    (hfiber : ∀ b : Vc, (Finset.univ.filter (fun x : Vf => proj x = b)).card ≤ M)
    (hα_pos : 0 < α)
    (hscale : ∀ γ ∈ interBlock supp proj Λ, α * ((coarseSupp supp proj γ).card : ℝ) ≤ ((supp γ).card : ℝ))
    (hsmin : ∀ γ ∈ interBlock supp proj Λ, s_min ≤ (supp γ).card)
    (hc' : 0 ≤ c') (hμ' : 0 < μ')
    (hmargin : (c' + μ') / α ≤ μ)
    (hcontract : (M : ℝ) * (Real.exp c - 1) *
      Real.exp (-((μ - (c' + μ') / α) * (s_min : ℝ))) ≤ Real.exp c' - 1) :
    KPMargin (coarseSupp supp proj) (interBlock supp proj Λ) (renormActivity supp proj Λ w) c' μ' := by
  let δ : ℝ := μ - (c' + μ') / α
  have hδ_nn : 0 ≤ δ := sub_nonneg.mpr hmargin
  have hKP_1 : KPCond supp U w (fun _ => c) := hM.kpCond_one
  refine ⟨hc', hμ', ?_, fun _ => hc', fun b => ?_⟩
  · intro γ hγ
    exact (hKP_1.1 γ (hΛ (interBlock_subset supp proj Λ hγ))).image proj
  · let fiberB := Finset.univ.filter (fun x : Vf => proj x = b)
    let Λi := interBlock supp proj Λ
    have hterm_le : ∀ γ ∈ Λi,
        ‖((Real.exp (μ' * ((coarseSupp supp proj γ).card : ℝ)) : ℝ) : ℂ) *
            renormActivity supp proj Λ w γ‖ *
          Real.exp (∑ _y ∈ coarseSupp supp proj γ, c') ≤
        Real.exp (-(δ * (s_min : ℝ))) *
          (‖((Real.exp (μ * ((supp γ).card : ℝ)) : ℝ) : ℂ) * w γ‖ *
            Real.exp (∑ _y ∈ supp γ, c)) := by
      intro γ hγ
      have hren := renormActivity_norm_le hKP_1 hΛ proj γ
      have hsc := hscale γ hγ
      have hcs_le : ((coarseSupp supp proj γ).card : ℝ) ≤ ((supp γ).card : ℝ) / α :=
        (le_div_iff₀ hα_pos).mpr (by linarith)
      have hexp_cmp :
          (c' + μ') * ((coarseSupp supp proj γ).card : ℝ) + c * ((supp γ).card : ℝ) ≤
          -(δ * (s_min : ℝ)) + (μ + c) * ((supp γ).card : ℝ) := by
        have h1 : (c' + μ') * ((coarseSupp supp proj γ).card : ℝ) ≤
            ((c' + μ') / α) * ((supp γ).card : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left hcs_le (by linarith : 0 ≤ c' + μ')
          linarith [show (c' + μ') * (((supp γ).card : ℝ) / α) = ((c' + μ') / α) * ((supp γ).card : ℝ) by ring]
        have h2 : δ * (s_min : ℝ) ≤ δ * ((supp γ).card : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hsmin γ hγ) hδ_nn
        unfold δ at h2 ⊢
        linarith
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Finset.sum_const, nsmul_eq_mul]
      calc Real.exp (μ' * ((coarseSupp supp proj γ).card : ℝ)) * ‖renormActivity supp proj Λ w γ‖ *
              Real.exp (((coarseSupp supp proj γ).card : ℝ) * c')
          ≤ Real.exp (μ' * ((coarseSupp supp proj γ).card : ℝ)) *
              (‖w γ‖ * Real.exp (c * ((supp γ).card : ℝ))) *
              Real.exp (((coarseSupp supp proj γ).card : ℝ) * c') := by
            gcongr
        _ = ‖w γ‖ * Real.exp ((c' + μ') * ((coarseSupp supp proj γ).card : ℝ) +
              c * ((supp γ).card : ℝ)) := by
            rw [Real.exp_add, show (c' + μ') * ((coarseSupp supp proj γ).card : ℝ) =
              μ' * ((coarseSupp supp proj γ).card : ℝ) + ((coarseSupp supp proj γ).card : ℝ) * c' by ring,
              Real.exp_add]
            ring
        _ ≤ ‖w γ‖ * Real.exp (-(δ * (s_min : ℝ)) + (μ + c) * ((supp γ).card : ℝ)) := by
            gcongr
        _ = Real.exp (-(δ * (s_min : ℝ))) *
              (Real.exp (μ * ((supp γ).card : ℝ)) * ‖w γ‖ * Real.exp (((supp γ).card : ℝ) * c)) := by
            rw [Real.exp_add, show (μ + c) * ((supp γ).card : ℝ) =
              μ * ((supp γ).card : ℝ) + ((supp γ).card : ℝ) * c by ring, Real.exp_add]
            ring
    let g_fine : Γ → ℝ := fun γ =>
      ‖((Real.exp (μ * ((supp γ).card : ℝ)) : ℝ) : ℂ) * w γ‖ * Real.exp (∑ _y ∈ supp γ, c)
    have hcover :
        ∑ γ ∈ Λi.filter (fun γ => b ∈ coarseSupp supp proj γ), g_fine γ ≤
        ∑ x ∈ fiberB, ∑ γ ∈ U.filter (fun γ => x ∈ supp γ), g_fine γ := by
      have h1 : ∀ γ ∈ Λi.filter (fun γ => b ∈ coarseSupp supp proj γ),
          g_fine γ ≤ ∑ x ∈ fiberB, if x ∈ supp γ then g_fine γ else 0 := by
        intro γ hγ
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hγ).2 with ⟨x₀, hx₀, hprojx₀⟩
        have hx₀_mem : x₀ ∈ fiberB := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprojx₀⟩
        have hle := Finset.single_le_sum (f := fun x => if x ∈ supp γ then g_fine γ else 0)
          (fun x _ => by split_ifs <;> positivity) hx₀_mem
        simpa [hx₀] using hle
      calc ∑ γ ∈ Λi.filter (fun γ => b ∈ coarseSupp supp proj γ), g_fine γ
          ≤ ∑ γ ∈ Λi.filter (fun γ => b ∈ coarseSupp supp proj γ),
              ∑ x ∈ fiberB, if x ∈ supp γ then g_fine γ else 0 :=
            Finset.sum_le_sum h1
        _ = ∑ x ∈ fiberB, ∑ γ ∈ Λi.filter (fun γ => b ∈ coarseSupp supp proj γ),
              if x ∈ supp γ then g_fine γ else 0 := Finset.sum_comm
        _ ≤ ∑ x ∈ fiberB, ∑ γ ∈ U.filter (fun γ => x ∈ supp γ), g_fine γ := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro γ hγ
            rcases Finset.mem_filter.mp hγ with ⟨hγ1, hxγ⟩
            exact Finset.mem_filter.mpr
              ⟨hΛ (interBlock_subset supp proj Λ (Finset.mem_filter.mp hγ1).1), hxγ⟩
    calc ∑ γ ∈ Λi.filter (fun γ => b ∈ coarseSupp supp proj γ),
            ‖((Real.exp (μ' * ((coarseSupp supp proj γ).card : ℝ)) : ℝ) : ℂ) *
                renormActivity supp proj Λ w γ‖ *
              Real.exp (∑ _y ∈ coarseSupp supp proj γ, c')
        ≤ ∑ γ ∈ Λi.filter (fun γ => b ∈ coarseSupp supp proj γ),
            Real.exp (-(δ * (s_min : ℝ))) * g_fine γ :=
          Finset.sum_le_sum fun γ hγ => hterm_le γ (Finset.mem_filter.mp hγ).1
      _ = Real.exp (-(δ * (s_min : ℝ))) *
            ∑ γ ∈ Λi.filter (fun γ => b ∈ coarseSupp supp proj γ), g_fine γ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp (-(δ * (s_min : ℝ))) *
            ∑ x ∈ fiberB, ∑ γ ∈ U.filter (fun γ => x ∈ supp γ), g_fine γ :=
          mul_le_mul_of_nonneg_left hcover (Real.exp_pos _).le
      _ ≤ Real.exp (-(δ * (s_min : ℝ))) * ∑ _x ∈ fiberB, (Real.exp c - 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          exact Finset.sum_le_sum fun x _ => hM.2.2.2.2 x
      _ = (fiberB.card : ℝ) * (Real.exp c - 1) * Real.exp (-(δ * (s_min : ℝ))) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (M : ℝ) * (Real.exp c - 1) * Real.exp (-(δ * (s_min : ℝ))) := by
          have hexp_nn : 0 ≤ Real.exp c - 1 := by linarith [Real.one_le_exp hM.1]
          have hM_le : (fiberB.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hfiber b
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM_le hexp_nn)
            (Real.exp_pos _).le
      _ ≤ Real.exp c' - 1 := hcontract

omit [DecidableEq Γ] in

theorem one_scale_4d_self_reproducing [Fintype Vf]
    {supp : Γ → Finset Vf} {U Λ : Finset Γ} {w : Γ → ℂ} {c μ : ℝ}
    (proj : Vf → Vc)
    (hM : KPMargin supp U w c μ) (hΛ : Λ ⊆ U)
    (hfiber : ∀ b : Vc, (Finset.univ.filter (fun x : Vf => proj x = b)).card ≤ 16)
    (hscale : ∀ γ ∈ interBlock supp proj Λ, 2 * ((coarseSupp supp proj γ).card : ℝ) ≤ ((supp γ).card : ℝ))
    (hthresh : c + Real.log 16 ≤ μ) :
    KPMargin (coarseSupp supp proj) (interBlock supp proj Λ) (renormActivity supp proj Λ w) c μ := by
  have hsmin : ∀ γ ∈ interBlock supp proj Λ, 2 ≤ (supp γ).card := fun γ hγ =>
    (interBlock_card_ge_two hγ (hM.kpCond_one.1 γ (hΛ (interBlock_subset supp proj Λ hγ)))).1
  have hlog16_pos : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have hmargin : (c + μ) / 2 ≤ μ := by linarith
  have hcontract : (16 : ℝ) * (Real.exp c - 1) *
      Real.exp (-((μ - (c + μ) / 2) * (2 : ℕ))) ≤ Real.exp c - 1 := by
    have hexp_nn : 0 ≤ Real.exp c - 1 := by linarith [Real.one_le_exp hM.1]
    have hpow : -((μ - (c + μ) / 2) * ((2 : ℕ) : ℝ)) = -(μ - c) := by push_cast; ring
    rw [hpow]
    have hle : Real.exp (-(μ - c)) ≤ (16 : ℝ)⁻¹ := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 16), ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    have h16 : (16 : ℝ) * Real.exp (-(μ - c)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 16)
      linarith [show (16 : ℝ) * (16 : ℝ)⁻¹ = 1 by norm_num]
    calc (16 : ℝ) * (Real.exp c - 1) * Real.exp (-(μ - c))
        = (Real.exp c - 1) * ((16 : ℝ) * Real.exp (-(μ - c))) := by ring
      _ ≤ (Real.exp c - 1) * 1 := mul_le_mul_of_nonneg_left h16 hexp_nn
      _ = Real.exp c - 1 := mul_one _
  exact one_scale_kp_contraction proj hM hΛ hfiber (by norm_num) hscale hsmin hM.1 hM.2.1
    hmargin hcontract

end CoarseGraining

section CurvatureRG

theorem multiscale_kp_induction
    {P : ℕ → Prop} (h0 : P 0) (hstep : ∀ k, P k → P (k + 1)) (k : ℕ) : P k := by
  induction k with
  | zero => exact h0
  | succ k ih => exact hstep k ih

lemma gauge_ca_pos (g : Gauge) : 0 < g.ca := by
  have h := (gauge_universal_nonabelian_invariants g).2.2.2.1
  unfold afBetaSlope at h
  have hden : 0 < 48 * Real.pi ^ 2 := by positivity
  have hnum : 0 < 11 * g.ca := (div_pos_iff_of_pos_right hden).mp h
  linarith

theorem curvature_rg_enters_universal_basin (g : Gauge) {M η : ℝ} (hη : 0 < η)
    {β : ℕ → ℝ} (hflow : ∀ k, β (k + 1) ≤ β k - η * (g.ca / 4)) :
    ∃ K : ℕ,
      β K ≤ strongCouplingRadius M ∧
      (K : ℝ) ≤ max 0 (β 0 - strongCouplingRadius M) / (η * (g.ca / 4)) + 1 := by
  have hca_pos : 0 < g.ca := gauge_ca_pos g
  have hδ : 0 < η * (g.ca / 4) := by positivity
  let r_star := strongCouplingRadius M
  have hstep_n : ∀ n : ℕ, β n ≤ β 0 - (n : ℝ) * (η * (g.ca / 4)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hflow n
      push_cast
      linarith
  let K : ℕ := Nat.ceil (max 0 (β 0 - r_star) / (η * (g.ca / 4)))
  have hK_ge : max 0 (β 0 - r_star) / (η * (g.ca / 4)) ≤ (K : ℝ) := Nat.le_ceil _
  have hK_lt : (K : ℝ) < max 0 (β 0 - r_star) / (η * (g.ca / 4)) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (le_max_left _ _) hδ.le)
  refine ⟨K, ?_, hK_lt.le⟩
  have hmul : max 0 (β 0 - r_star) ≤ (K : ℝ) * (η * (g.ca / 4)) :=
    (div_le_iff₀ hδ).mp hK_ge
  have hdiff : β 0 - r_star ≤ (K : ℝ) * (η * (g.ca / 4)) :=
    (le_max_right _ _).trans hmul
  linarith [hstep_n K]

theorem curvature_asymptotic_scaling_length (g : Gauge) {M η : ℝ} (hM : 0 < M) (hη : 0 < η)
    {β : ℕ → ℝ} (hβ0 : 0 ≤ β 0) (hflow : ∀ k, β (k + 1) ≤ β k - η * (g.ca / 4)) :
    ∃ K : ℕ,
      β K ≤ strongCouplingRadius M ∧
      ((2 : ℝ) ^ K) ≤ 2 * Real.exp ((4 * Real.log 2 / (η * g.ca)) * β 0) := by
  obtain ⟨K, hbasin, hK_le⟩ := curvature_rg_enters_universal_basin g (M := M) hη hflow
  refine ⟨K, hbasin, ?_⟩
  have hr_pos : 0 < strongCouplingRadius M := by
    unfold strongCouplingRadius; positivity
  have hca_pos : 0 < g.ca := gauge_ca_pos g
  have hδ : 0 < η * (g.ca / 4) := by positivity
  have hmax_le : max 0 (β 0 - strongCouplingRadius M) ≤ β 0 :=
    max_le hβ0 (by linarith)
  have hK_bd : (K : ℝ) ≤ β 0 / (η * (g.ca / 4)) + 1 := by
    linarith [div_le_div_of_nonneg_right hmax_le hδ.le]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow_eq : (2 : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log 2) := by
    rw [Real.exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [hpow_eq]
  have hexp_le : (K : ℝ) * Real.log 2 ≤ Real.log 2 + (4 * Real.log 2 / (η * g.ca)) * β 0 := by
    have hmul := mul_le_mul_of_nonneg_right hK_bd hlog2.le
    have hident : (β 0 / (η * (g.ca / 4)) + 1) * Real.log 2 =
        Real.log 2 + (4 * Real.log 2 / (η * g.ca)) * β 0 := by
      field_simp [hη.ne', hca_pos.ne']
      ring
    linarith
  calc Real.exp ((K : ℝ) * Real.log 2)
      ≤ Real.exp (Real.log 2 + (4 * Real.log 2 / (η * g.ca)) * β 0) :=
        Real.exp_le_exp.mpr hexp_le
    _ = Real.exp (Real.log 2) * Real.exp ((4 * Real.log 2 / (η * g.ca)) * β 0) :=
        Real.exp_add _ _
    _ = 2 * Real.exp ((4 * Real.log 2 / (η * g.ca)) * β 0) := by
        rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]

theorem abelian_never_enters_basin {M : ℝ} {β : ℕ → ℝ}
    (hflat : ∀ k, β k = β 0) (hweak : strongCouplingRadius M < β 0) :
    ∀ k : ℕ, ¬ (β k ≤ strongCouplingRadius M) := by
  intro k hle
  rw [hflat k] at hle
  linarith

end CurvatureRG

end YMMassGap.MultiscalePolymer
