module

public import MassGap.Lattice.Wilson4D

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators
open MeasureTheory YMMassGap

namespace Results.YMBalabanRG.ForestDecoupling

section GraphGaugeDecoupling

def graphGauge {V E : Type*} (src dst : E → V) (g : V → SU2) (U : E → SU2) : E → SU2 :=
  fun e => g (src e) * U e * (g (dst e))⁻¹

def IsGraphGaugeInvariant {V E : Type*} (src dst : E → V) (Φ : (E → SU2) → ℝ) : Prop :=
  ∀ (g : V → SU2) (U : E → SU2), Φ (graphGauge src dst g U) = Φ U

def IsGaugeFixable {V E : Type*} (src dst : E → V) (F : E → Prop) : Prop :=
  ∀ u : { e // F e } → SU2, ∃ g : V → SU2,
    ∀ e : { e // F e }, g (src e.1) * u e * (g (dst e.1))⁻¹ = 1

theorem single_link_isGaugeFixable {V E : Type*} [DecidableEq V]
    (src dst : E → V) (e₀ : E) (hne : src e₀ ≠ dst e₀) :
    IsGaugeFixable src dst (fun e => e = e₀) := by
  intro u
  refine ⟨fun w => if w = src e₀ then (u ⟨e₀, rfl⟩)⁻¹ else 1, ?_⟩
  intro ⟨e, he⟩
  subst he
  have hdst : dst e ≠ src e := hne.symm
  simp only [↓reduceIte, hdst, inv_one, mul_one, inv_mul_cancel]

def mergeSplit {E : Type*} (F : E → Prop) [DecidablePred F]
    (uF : { e // F e } → SU2) (uC : { e // ¬ F e } → SU2) : E → SU2 :=
  (piSplitEquiv F).symm (uF, uC)

@[simp] lemma mergeSplit_pos {E : Type*} (F : E → Prop) [DecidablePred F]
    (uF : { e // F e } → SU2) (uC : { e // ¬ F e } → SU2) (e : E) (he : F e) :
    mergeSplit F uF uC e = uF ⟨e, he⟩ := by
  simp [mergeSplit, piSplitEquiv, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]

@[simp] lemma mergeSplit_neg {E : Type*} (F : E → Prop) [DecidablePred F]
    (uF : { e // F e } → SU2) (uC : { e // ¬ F e } → SU2) (e : E) (he : ¬ F e) :
    mergeSplit F uF uC e = uC ⟨e, he⟩ := by
  simp [mergeSplit, piSplitEquiv, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]

lemma continuous_piSplitEquiv_symm {E : Type*} (F : E → Prop) [DecidablePred F] :
    Continuous (piSplitEquiv F).symm := by
  refine continuous_pi fun e => ?_
  by_cases he : F e
  · have hfun : (fun p : ({ e // F e } → SU2) × ({ e // ¬ F e } → SU2) =>
        (piSplitEquiv F).symm p e) = fun p => p.1 ⟨e, he⟩ := by
      funext p; exact mergeSplit_pos F p.1 p.2 e he
    rw [hfun]; exact (continuous_apply (⟨e, he⟩ : { e // F e })).comp continuous_fst
  · have hfun : (fun p : ({ e // F e } → SU2) × ({ e // ¬ F e } → SU2) =>
        (piSplitEquiv F).symm p e) = fun p => p.2 ⟨e, he⟩ := by
      funext p; exact mergeSplit_neg F p.1 p.2 e he
    rw [hfun]; exact (continuous_apply (⟨e, he⟩ : { e // ¬ F e })).comp continuous_snd

theorem universal_forest_conditional_const {V E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → V) (F : E → Prop) [DecidablePred F]
    (hFix : IsGaugeFixable src dst F)
    {Φ : (E → SU2) → ℝ} (hInv : IsGraphGaugeInvariant src dst Φ)
    (uF : { e // F e } → SU2) :
    ∫ uC, Φ (mergeSplit F uF uC) ∂(piHaar { e // ¬ F e }) =
      ∫ uC, Φ (mergeSplit F (fun _ => (1 : SU2)) uC) ∂(piHaar { e // ¬ F e }) := by
  rcases hFix uF with ⟨g, hg⟩
  have hpoint : ∀ uC : { e // ¬ F e } → SU2,
      Φ (mergeSplit F uF uC) =
        Φ (mergeSplit F (fun _ => (1 : SU2))
          (piMulEquiv (fun e : { e // ¬ F e } => g (src e.1))
            (fun e : { e // ¬ F e } => (g (dst e.1))⁻¹) uC)) := by
    intro uC
    rw [← hInv g (mergeSplit F uF uC)]
    congr 1
    funext e
    by_cases he : F e
    · simp only [graphGauge, mergeSplit_pos F _ _ e he]
      exact hg ⟨e, he⟩
    · simp only [graphGauge, mergeSplit_neg F _ _ e he, piMulEquiv, MeasurableEquiv.coe_mk,
        Equiv.coe_fn_mk]
  simp_rw [hpoint]
  exact (measurePreserving_piHaar_mul
    (fun e : { e // ¬ F e } => g (src e.1))
    (fun e : { e // ¬ F e } => (g (dst e.1))⁻¹)).integral_comp'
    (fun uC => Φ (mergeSplit F (fun _ => (1 : SU2)) uC))

theorem universal_single_link_conditional_const {V E : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
    (src dst : E → V) (e₀ : E) (hne : src e₀ ≠ dst e₀)
    {Φ : (E → SU2) → ℝ} (hInv : IsGraphGaugeInvariant src dst Φ)
    (uF : { e // e = e₀ } → SU2) :
    ∫ uC, Φ (mergeSplit (fun e => e = e₀) uF uC) ∂(piHaar { e // e ≠ e₀ }) =
      ∫ uC, Φ (mergeSplit (fun e => e = e₀) (fun _ => (1 : SU2)) uC) ∂(piHaar { e // e ≠ e₀ }) :=
  universal_forest_conditional_const src dst (fun e => e = e₀)
    (single_link_isGaugeFixable src dst e₀ hne) hInv uF

def DependsOnlyOn {E : Type*} (S : E → Prop) (Φ : (E → SU2) → ℝ) : Prop :=
  ∀ U₁ U₂ : E → SU2, (∀ e, S e → U₁ e = U₂ e) → Φ U₁ = Φ U₂

lemma integral_mul_of_disjoint_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S₁ : ι → Prop) [DecidablePred S₁]
    {f g : (ι → SU2) → ℝ}
    (hf_dep : DependsOnlyOn S₁ f)
    (hg_dep : DependsOnlyOn (fun e => ¬ S₁ e) g)
    (hf_cont : Continuous f)
    (hg_cont : Continuous g) :
    ∫ U, f U * g U ∂(piHaar ι) =
      (∫ U, f U ∂(piHaar ι)) * (∫ U, g U ∂(piHaar ι)) := by
  have hmp := measurePreserving_piSplitEquiv S₁
  have hsymm := continuous_piSplitEquiv_symm S₁
  let f₁ : ({ e // S₁ e } → SU2) → ℝ := fun u₁ => f (mergeSplit S₁ u₁ (fun _ => 1))
  let g₂ : ({ e // ¬ S₁ e } → SU2) → ℝ := fun u₂ => g (mergeSplit S₁ (fun _ => 1) u₂)
  have hf_eq : ∀ p : ({ e // S₁ e } → SU2) × ({ e // ¬ S₁ e } → SU2),
      f ((piSplitEquiv S₁).symm p) = f₁ p.1 := fun ⟨u₁, u₂⟩ => by
    apply hf_dep
    intro e he
    simp [mergeSplit, piSplitEquiv, MeasurableEquiv.piEquivPiSubtypeProd,
      Equiv.piEquivPiSubtypeProd, he]
  have hg_eq : ∀ p : ({ e // S₁ e } → SU2) × ({ e // ¬ S₁ e } → SU2),
      g ((piSplitEquiv S₁).symm p) = g₂ p.2 := fun ⟨u₁, u₂⟩ => by
    apply hg_dep
    intro e he
    simp [mergeSplit, piSplitEquiv, MeasurableEquiv.piEquivPiSubtypeProd,
      Equiv.piEquivPiSubtypeProd, he]
  have hfg_p : ∫ U, f U * g U ∂(piHaar ι) =
      ∫ p, f₁ p.1 * g₂ p.2 ∂((piHaar { e // S₁ e }).prod (piHaar { e // ¬ S₁ e })) := by
    have h1 := hmp.integral_comp' (fun p => f ((piSplitEquiv S₁).symm p) * g ((piSplitEquiv S₁).symm p))
    simp only [MeasurableEquiv.symm_apply_apply] at h1
    rw [h1]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p => by dsimp only; rw [hf_eq p, hg_eq p])
  have hf_int_p : Integrable (fun p : ({ e // S₁ e } → SU2) × ({ e // ¬ S₁ e } → SU2) => f₁ p.1)
      ((piHaar { e // S₁ e }).prod (piHaar { e // ¬ S₁ e })) := by
    have hcont : Continuous (fun p => f ((piSplitEquiv S₁).symm p)) := hf_cont.comp hsymm
    exact (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).congr
      (Filter.Eventually.of_forall hf_eq)
  have hg_int_p : Integrable (fun p : ({ e // S₁ e } → SU2) × ({ e // ¬ S₁ e } → SU2) => g₂ p.2)
      ((piHaar { e // S₁ e }).prod (piHaar { e // ¬ S₁ e })) := by
    have hcont : Continuous (fun p => g ((piSplitEquiv S₁).symm p)) := hg_cont.comp hsymm
    exact (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).congr
      (Filter.Eventually.of_forall hg_eq)
  have hfg_int_p : Integrable (fun p : ({ e // S₁ e } → SU2) × ({ e // ¬ S₁ e } → SU2) => f₁ p.1 * g₂ p.2)
      ((piHaar { e // S₁ e }).prod (piHaar { e // ¬ S₁ e })) := by
    have hcont : Continuous (fun p => f ((piSplitEquiv S₁).symm p) * g ((piSplitEquiv S₁).symm p)) :=
      (hf_cont.comp hsymm).mul (hg_cont.comp hsymm)
    exact (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).congr
      (Filter.Eventually.of_forall fun p => by dsimp only; rw [hf_eq p, hg_eq p])
  have hf_p : ∫ U, f U ∂(piHaar ι) = ∫ u₁, f₁ u₁ ∂(piHaar { e // S₁ e }) := by
    have h1 := hmp.integral_comp' (fun p => f ((piSplitEquiv S₁).symm p))
    simp only [MeasurableEquiv.symm_apply_apply] at h1
    rw [h1, integral_congr_ae (Filter.Eventually.of_forall hf_eq),
      MeasureTheory.integral_prod _ hf_int_p]
    simp [integral_const, measureReal_def]
  have hg_p : ∫ U, g U ∂(piHaar ι) = ∫ u₂, g₂ u₂ ∂(piHaar { e // ¬ S₁ e }) := by
    have h1 := hmp.integral_comp' (fun p => g ((piSplitEquiv S₁).symm p))
    simp only [MeasurableEquiv.symm_apply_apply] at h1
    rw [h1, integral_congr_ae (Filter.Eventually.of_forall hg_eq),
      MeasureTheory.integral_prod _ hg_int_p]
    simp [integral_const, measureReal_def]
  rw [hfg_p, hf_p, hg_p, MeasureTheory.integral_prod _ hfg_int_p]
  simp_rw [integral_const_mul]
  rw [integral_mul_const]

theorem universal_forest_polymer_factorization {V E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → V)
    (S₁ S₂ : E → Prop) [DecidablePred S₁] [DecidablePred S₂]
    (hFix : IsGaugeFixable src dst (fun e => S₁ e ∧ S₂ e))
    {Φ₁ Φ₂ : (E → SU2) → ℝ}
    (hInv₁ : IsGraphGaugeInvariant src dst Φ₁)
    (hInv₂ : IsGraphGaugeInvariant src dst Φ₂)
    (hDep₁ : DependsOnlyOn S₁ Φ₁)
    (hDep₂ : DependsOnlyOn S₂ Φ₂)
    (hCont₁ : Continuous Φ₁)
    (hCont₂ : Continuous Φ₂) :
    ∫ U, Φ₁ U * Φ₂ U ∂(piHaar E) =
      (∫ U, Φ₁ U ∂(piHaar E)) * (∫ U, Φ₂ U ∂(piHaar E)) := by
  let F : E → Prop := fun e => S₁ e ∧ S₂ e
  have hmp := measurePreserving_piSplitEquiv F
  have hsymm := continuous_piSplitEquiv_symm F
  have hInt_prod : Integrable (fun p : ({ e // F e } → SU2) × ({ e // ¬ F e } → SU2) =>
      Φ₁ ((piSplitEquiv F).symm p) * Φ₂ ((piSplitEquiv F).symm p))
      ((piHaar { e // F e }).prod (piHaar { e // ¬ F e })) :=
    ((hCont₁.comp hsymm).mul (hCont₂.comp hsymm)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hLHS : ∫ U, Φ₁ U * Φ₂ U ∂(piHaar E) =
      ∫ uF, (∫ uC, Φ₁ (mergeSplit F uF uC) * Φ₂ (mergeSplit F uF uC) ∂(piHaar { e // ¬ F e }))
        ∂(piHaar { e // F e }) := by
    have h1 := hmp.integral_comp' (fun p => Φ₁ ((piSplitEquiv F).symm p) * Φ₂ ((piSplitEquiv F).symm p))
    simp only [MeasurableEquiv.symm_apply_apply] at h1
    rw [h1, MeasureTheory.integral_prod _ hInt_prod]
    rfl
  have hinner : ∀ uF : { e // F e } → SU2,
      ∫ uC, Φ₁ (mergeSplit F uF uC) * Φ₂ (mergeSplit F uF uC) ∂(piHaar { e // ¬ F e }) =
        (∫ uC, Φ₁ (mergeSplit F uF uC) ∂(piHaar { e // ¬ F e })) *
        (∫ uC, Φ₂ (mergeSplit F uF uC) ∂(piHaar { e // ¬ F e })) := by
    intro uF
    have hcont_m : Continuous (fun uC : { e // ¬ F e } → SU2 => mergeSplit F uF uC) := by
      refine continuous_pi fun e => ?_
      by_cases he : F e
      · simp_rw [mergeSplit_pos F uF _ e he]; exact continuous_const
      · simp_rw [mergeSplit_neg F uF _ e he]; exact continuous_apply (⟨e, he⟩ : { e // ¬ F e })
    refine integral_mul_of_disjoint_support (fun e : { e // ¬ F e } => S₁ e.1)
      ?_ ?_ (hCont₁.comp hcont_m) (hCont₂.comp hcont_m)
    · intro u₁ u₂ h
      apply hDep₁
      intro e he1
      by_cases hFe : F e
      · rw [mergeSplit_pos F uF u₁ e hFe, mergeSplit_pos F uF u₂ e hFe]
      · rw [mergeSplit_neg F uF u₁ e hFe, mergeSplit_neg F uF u₂ e hFe]
        exact h ⟨e, hFe⟩ he1
    · intro u₁ u₂ h
      apply hDep₂
      intro e he2
      by_cases hFe : F e
      · rw [mergeSplit_pos F uF u₁ e hFe, mergeSplit_pos F uF u₂ e hFe]
      · rw [mergeSplit_neg F uF u₁ e hFe, mergeSplit_neg F uF u₂ e hFe]
        have hnot1 : ¬ S₁ e := fun h1 => hFe ⟨h1, he2⟩
        exact h ⟨e, hFe⟩ hnot1
  have hc1 : ∀ uF, ∫ uC, Φ₁ (mergeSplit F uF uC) ∂(piHaar { e // ¬ F e }) =
      ∫ uC, Φ₁ (mergeSplit F (fun _ => 1) uC) ∂(piHaar { e // ¬ F e }) :=
    universal_forest_conditional_const src dst F hFix hInv₁
  have hc2 : ∀ uF, ∫ uC, Φ₂ (mergeSplit F uF uC) ∂(piHaar { e // ¬ F e }) =
      ∫ uC, Φ₂ (mergeSplit F (fun _ => 1) uC) ∂(piHaar { e // ¬ F e }) :=
    universal_forest_conditional_const src dst F hFix hInv₂
  have hfull : ∀ {Φ : (E → SU2) → ℝ}, IsGraphGaugeInvariant src dst Φ → Continuous Φ →
      ∫ U, Φ U ∂(piHaar E) =
        ∫ uC, Φ (mergeSplit F (fun _ => 1) uC) ∂(piHaar { e // ¬ F e }) := by
    intro Φ hInv hCont
    have hI : Integrable (fun p => Φ ((piSplitEquiv F).symm p))
        ((piHaar { e // F e }).prod (piHaar { e // ¬ F e })) :=
      (hCont.comp hsymm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h1 := hmp.integral_comp' (fun p => Φ ((piSplitEquiv F).symm p))
    simp only [MeasurableEquiv.symm_apply_apply] at h1
    rw [h1, MeasureTheory.integral_prod _ hI]
    simp_rw [show ∀ uF uC, Φ ((piSplitEquiv F).symm (uF, uC)) = Φ (mergeSplit F uF uC) from fun _ _ => rfl]
    simp_rw [universal_forest_conditional_const src dst F hFix hInv]
    simp [integral_const, measureReal_def]
  rw [hLHS]
  simp_rw [hinner, hc1, hc2]
  rw [hfull hInv₁ hCont₁, hfull hInv₂ hCont₂]
  simp [integral_const, measureReal_def]

theorem config4_single_link_factorization {L T : ℕ} (hL : 2 ≤ L) (hT : 2 ≤ T)
    [NeZero L] [NeZero T]
    (e₀ : Link4 L T)
    (S₁ S₂ : Link4 L T → Prop) [DecidablePred S₁] [DecidablePred S₂]
    (hInter : ∀ e, (S₁ e ∧ S₂ e) ↔ e = e₀)
    {Φ₁ Φ₂ : Config4 L T → ℝ}
    (hInv₁ : ∀ g U, Φ₁ (gaugeTransform4 g U) = Φ₁ U)
    (hInv₂ : ∀ g U, Φ₂ (gaugeTransform4 g U) = Φ₂ U)
    (hDep₁ : DependsOnlyOn S₁ Φ₁)
    (hDep₂ : DependsOnlyOn S₂ Φ₂)
    (hCont₁ : Continuous Φ₁)
    (hCont₂ : Continuous Φ₂) :
    ∫ U, Φ₁ U * Φ₂ U ∂(piHaar (Link4 L T)) =
      (∫ U, Φ₁ U ∂(piHaar (Link4 L T))) * (∫ U, Φ₂ U ∂(piHaar (Link4 L T))) := by
  have hFix : IsGaugeFixable (fun e : Link4 L T => e.1)
      (fun e : Link4 L T => stepSite4 e.1 e.2) (fun e => S₁ e ∧ S₂ e) := by
    intro u
    have he0 : S₁ e₀ ∧ S₂ e₀ := (hInter e₀).mpr rfl
    refine ⟨fun w => if w = e₀.1 then (u ⟨e₀, he0⟩)⁻¹ else 1, ?_⟩
    intro ⟨e, he⟩
    have hee0 : e = e₀ := (hInter e).mp he
    subst hee0
    have hdst : stepSite4 e.1 e.2 ≠ e.1 := stepSite4_ne_self hL hT e.1 e.2
    simp only [↓reduceIte, hdst, inv_one, mul_one, inv_mul_cancel]
  exact universal_forest_polymer_factorization
    (fun e : Link4 L T => e.1) (fun e : Link4 L T => stepSite4 e.1 e.2)
    S₁ S₂ hFix hInv₁ hInv₂ hDep₁ hDep₂ hCont₁ hCont₂

end GraphGaugeDecoupling

section K1222Peeling

inductive BTree : Type
  | leaf : Nat → BTree
  | node : BTree → BTree → BTree
  deriving Repr

def btreeUnit : Nat → BTree
  | 0 => .leaf 1
  | d + 1 => .node (btreeUnit d) (btreeZero d)
where
  btreeZero : Nat → BTree
    | 0 => .leaf 0
    | d + 1 => .node (btreeZero d) (btreeZero d)

def btreeXorPair (u v : Nat) : Nat → BTree → BTree
  | _, .leaf a => .leaf a
  | 0, t => t
  | d + 1, .node l r =>
    if d == u || d == v then
      .node (btreeXorPair u v d r) (btreeXorPair u v d l)
    else
      .node (btreeXorPair u v d l) (btreeXorPair u v d r)

def btreeCombine (num den : Nat) : BTree → BTree → BTree
  | .leaf a, .leaf b => .leaf (a * den + b * num)
  | .node l1 r1, .node l2 r2 => .node (btreeCombine num den l1 l2) (btreeCombine num den r1 r2)
  | t, _ => t

def btreeEdgeStep (u v num den : Nat) (d : Nat) (t : BTree) : BTree :=
  btreeCombine num den t (btreeXorPair u v d t)

def btreeGet : Nat → Nat → BTree → Nat
  | _, _, .leaf a => a
  | 0, _, _ => 0
  | d + 1, m, .node l r =>
    if (m / (2 ^ d)) % 2 == 1 then btreeGet d m r else btreeGet d m l

def btreeAll (p : Nat → Nat → Bool) : Nat → Nat → BTree → Bool
  | _, acc, .leaf v => p acc v
  | 0, acc, _ => p acc 0
  | d + 1, acc, .node l r =>
    btreeAll p d acc l && btreeAll p d (acc + 2 ^ d) r

def k1222Edges : List (Nat × Nat) :=
  [ (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6),
    (1, 3), (1, 4), (1, 5), (1, 6),
    (2, 3), (2, 4), (2, 5), (2, 6),
    (3, 5), (3, 6),
    (4, 5), (4, 6) ]

theorem k1222Edges_length : k1222Edges.length = 18 := rfl

def k1222Table (num den : Nat) : BTree :=
  k1222Edges.foldl (fun t (u, v) => btreeEdgeStep u v num den 7 t) (btreeUnit 7)

def pop7 (m : Nat) : Nat :=
  m % 2 + (m / 2) % 2 + (m / 4) % 2 + (m / 8) % 2 +
  (m / 16) % 2 + (m / 32) % 2 + (m / 64) % 2

def checkK1222Peeling (num den : Nat) : Bool :=
  let rhs := den ^ 18
  btreeAll (fun m v => if m != 0 && pop7 m % 2 == 0 then v ≤ rhs else true) 7 0 (k1222Table num den)

private def k1222Stage1 : BTree :=
  .node (.node (.node (.node (.node (.node (.node (.leaf 125000000) (.leaf 0)) (.node (.leaf 0) (.leaf 30250000))) (.node (.node (.leaf 0) (.leaf 30250000)) (.node (.leaf 7320500) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 30250000)) (.node (.leaf 7320500) (.leaf 0))) (.node (.node (.leaf 7320500) (.leaf 0)) (.node (.leaf 0) (.leaf 1771561))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))))

private def k1222Stage2 : BTree :=
  .node (.node (.node (.node (.node (.node (.node (.leaf 15625000000000000) (.leaf 0)) (.node (.leaf 0) (.leaf 3781250000000000))) (.node (.node (.leaf 0) (.leaf 3781250000000000)) (.node (.leaf 915062500000000) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 3781250000000000)) (.node (.leaf 915062500000000) (.leaf 0))) (.node (.node (.leaf 915062500000000) (.leaf 0)) (.node (.leaf 0) (.leaf 221445125000000))))) (.node (.node (.node (.node (.leaf 0) (.leaf 3781250000000000)) (.node (.leaf 915062500000000) (.leaf 0))) (.node (.node (.leaf 915062500000000) (.leaf 0)) (.node (.leaf 0) (.leaf 221445125000000)))) (.node (.node (.node (.leaf 915062500000000) (.leaf 0)) (.node (.leaf 0) (.leaf 221445125000000))) (.node (.node (.leaf 0) (.leaf 221445125000000)) (.node (.leaf 53589720250000) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf 3781250000000000)) (.node (.leaf 915062500000000) (.leaf 0))) (.node (.node (.leaf 915062500000000) (.leaf 0)) (.node (.leaf 0) (.leaf 221445125000000)))) (.node (.node (.node (.leaf 915062500000000) (.leaf 0)) (.node (.leaf 0) (.leaf 221445125000000))) (.node (.node (.leaf 0) (.leaf 221445125000000)) (.node (.leaf 53589720250000) (.leaf 0))))) (.node (.node (.node (.node (.leaf 915062500000000) (.leaf 0)) (.node (.leaf 0) (.leaf 221445125000000))) (.node (.node (.leaf 0) (.leaf 221445125000000)) (.node (.leaf 53589720250000) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 221445125000000)) (.node (.leaf 53589720250000) (.leaf 0))) (.node (.node (.leaf 53589720250000) (.leaf 0)) (.node (.leaf 0) (.leaf 12968712300500))))))) (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 3781250000000000)) (.node (.leaf 915062500000000) (.leaf 0))) (.node (.node (.leaf 915062500000000) (.leaf 0)) (.node (.leaf 0) (.leaf 221445125000000)))) (.node (.node (.node (.leaf 915062500000000) (.leaf 0)) (.node (.leaf 0) (.leaf 221445125000000))) (.node (.node (.leaf 0) (.leaf 221445125000000)) (.node (.leaf 53589720250000) (.leaf 0))))) (.node (.node (.node (.node (.leaf 915062500000000) (.leaf 0)) (.node (.leaf 0) (.leaf 221445125000000))) (.node (.node (.leaf 0) (.leaf 221445125000000)) (.node (.leaf 53589720250000) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 221445125000000)) (.node (.leaf 53589720250000) (.leaf 0))) (.node (.node (.leaf 53589720250000) (.leaf 0)) (.node (.leaf 0) (.leaf 12968712300500)))))) (.node (.node (.node (.node (.node (.leaf 915062500000000) (.leaf 0)) (.node (.leaf 0) (.leaf 221445125000000))) (.node (.node (.leaf 0) (.leaf 221445125000000)) (.node (.leaf 53589720250000) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 221445125000000)) (.node (.leaf 53589720250000) (.leaf 0))) (.node (.node (.leaf 53589720250000) (.leaf 0)) (.node (.leaf 0) (.leaf 12968712300500))))) (.node (.node (.node (.node (.leaf 0) (.leaf 221445125000000)) (.node (.leaf 53589720250000) (.leaf 0))) (.node (.node (.leaf 53589720250000) (.leaf 0)) (.node (.leaf 0) (.leaf 12968712300500)))) (.node (.node (.node (.leaf 53589720250000) (.leaf 0)) (.node (.leaf 0) (.leaf 12968712300500))) (.node (.node (.leaf 0) (.leaf 12968712300500)) (.node (.leaf 3138428376721) (.leaf 0)))))))

private def k1222Stage3 : BTree :=
  .node (.node (.node (.node (.node (.node (.node (.leaf 2056358004427145810250000) (.leaf 0)) (.node (.leaf 0) (.leaf 821060258159777625000000))) (.node (.node (.leaf 0) (.leaf 497638637071369286080500)) (.node (.leaf 198696582474666185250000) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 657811166397152625000000)) (.node (.leaf 657811166397152625000000) (.leaf 0))) (.node (.node (.leaf 159190302268110935250000) (.leaf 0)) (.node (.leaf 0) (.leaf 159190302268110935250000))))) (.node (.node (.node (.node (.leaf 0) (.leaf 657811166397152625000000)) (.node (.leaf 657811166397152625000000) (.leaf 0))) (.node (.node (.leaf 159190302268110935250000) (.leaf 0)) (.node (.leaf 0) (.leaf 159190302268110935250000)))) (.node (.node (.node (.leaf 300766514387625000000000) (.leaf 0)) (.node (.leaf 0) (.leaf 300766514387625000000000))) (.node (.node (.leaf 0) (.leaf 72785496481805250000000)) (.node (.leaf 72785496481805250000000) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf 657811166397152625000000)) (.node (.leaf 657811166397152625000000) (.leaf 0))) (.node (.node (.leaf 159190302268110935250000) (.leaf 0)) (.node (.leaf 0) (.leaf 159190302268110935250000)))) (.node (.node (.node (.leaf 300766514387625000000000) (.leaf 0)) (.node (.leaf 0) (.leaf 300766514387625000000000))) (.node (.node (.leaf 0) (.leaf 72785496481805250000000)) (.node (.leaf 72785496481805250000000) (.leaf 0))))) (.node (.node (.node (.node (.leaf 300766514387625000000000) (.leaf 0)) (.node (.leaf 0) (.leaf 300766514387625000000000))) (.node (.node (.leaf 0) (.leaf 72785496481805250000000)) (.node (.leaf 72785496481805250000000) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 137517422625000000000000)) (.node (.leaf 137517422625000000000000) (.leaf 0))) (.node (.node (.leaf 33279216275250000000000) (.leaf 0)) (.node (.leaf 0) (.leaf 33279216275250000000000))))))) (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 497638637071369286080500)) (.node (.leaf 198696582474666185250000) (.leaf 0))) (.node (.node (.leaf 120428550171271367231481) (.leaf 0)) (.node (.leaf 0) (.leaf 48084572958869216830500)))) (.node (.node (.node (.leaf 159190302268110935250000) (.leaf 0)) (.node (.leaf 0) (.leaf 159190302268110935250000))) (.node (.node (.leaf 0) (.leaf 38524053148882846330500)) (.node (.leaf 38524053148882846330500) (.leaf 0))))) (.node (.node (.node (.node (.leaf 159190302268110935250000) (.leaf 0)) (.node (.leaf 0) (.leaf 159190302268110935250000))) (.node (.node (.leaf 0) (.leaf 38524053148882846330500)) (.node (.leaf 38524053148882846330500) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 72785496481805250000000)) (.node (.leaf 72785496481805250000000) (.leaf 0))) (.node (.node (.leaf 17614090148596870500000) (.leaf 0)) (.node (.leaf 0) (.leaf 17614090148596870500000)))))) (.node (.node (.node (.node (.node (.leaf 159190302268110935250000) (.leaf 0)) (.node (.leaf 0) (.leaf 159190302268110935250000))) (.node (.node (.leaf 0) (.leaf 38524053148882846330500)) (.node (.leaf 38524053148882846330500) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 72785496481805250000000)) (.node (.leaf 72785496481805250000000) (.leaf 0))) (.node (.node (.leaf 17614090148596870500000) (.leaf 0)) (.node (.leaf 0) (.leaf 17614090148596870500000))))) (.node (.node (.node (.node (.leaf 0) (.leaf 72785496481805250000000)) (.node (.leaf 72785496481805250000000) (.leaf 0))) (.node (.node (.leaf 17614090148596870500000) (.leaf 0)) (.node (.leaf 0) (.leaf 17614090148596870500000)))) (.node (.node (.node (.leaf 33279216275250000000000) (.leaf 0)) (.node (.leaf 0) (.leaf 33279216275250000000000))) (.node (.node (.leaf 0) (.leaf 8053570338610500000000)) (.node (.leaf 8053570338610500000000) (.leaf 0)))))))

private def k1222Stage4 : BTree :=
  .node (.node (.node (.node (.node (.node (.node (.leaf 275581071338132795923807600500000) (.leaf 0)) (.node (.leaf 0) (.leaf 130211850206262041567680225500000))) (.node (.node (.leaf 0) (.leaf 106351699410614894337805225500000)) (.node (.leaf 71172347896702171783622400750000) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 109875701521202921792925475500000)) (.node (.leaf 101362298454836042934813231910500) (.leaf 0))) (.node (.node (.leaf 95588141962289433305183481910500) (.leaf 0)) (.node (.leaf 0) (.leaf 60408790448376710751000657160500))))) (.node (.node (.node (.node (.leaf 0) (.leaf 109875701521202921792925475500000)) (.node (.leaf 101362298454836042934813231910500) (.leaf 0))) (.node (.node (.leaf 95588141962289433305183481910500) (.leaf 0)) (.node (.leaf 0) (.leaf 60408790448376710751000657160500)))) (.node (.node (.node (.leaf 65398191404155562153992650750000) (.leaf 0)) (.node (.leaf 0) (.leaf 56884788337788683295880407160500))) (.node (.node (.leaf 0) (.leaf 55487442466592403765510007660500)) (.node (.leaf 53427198924531619081846844711841) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf 92768965328259368987553000000000)) (.node (.leaf 92768965328259368987553000000000) (.leaf 0))) (.node (.node (.leaf 40584054859574602953988125000000) (.leaf 0)) (.node (.leaf 0) (.leaf 40584054859574602953988125000000)))) (.node (.node (.node (.leaf 48291455211212009348620175250000) (.leaf 0)) (.node (.leaf 0) (.leaf 48291455211212009348620175250000))) (.node (.node (.leaf 0) (.leaf 35662706877790295968497475500000)) (.node (.leaf 35662706877790295968497475500000) (.leaf 0))))) (.node (.node (.node (.node (.leaf 48291455211212009348620175250000) (.leaf 0)) (.node (.leaf 0) (.leaf 48291455211212009348620175250000))) (.node (.node (.leaf 0) (.leaf 35662706877790295968497475500000)) (.node (.leaf 35662706877790295968497475500000) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 27955306526152889573865425250000)) (.node (.leaf 27955306526152889573865425250000) (.leaf 0))) (.node (.node (.leaf 24899149429464834935875731910500) (.leaf 0)) (.node (.leaf 0) (.leaf 24899149429464834935875731910500))))))) (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 92768965328259368987553000000000)) (.node (.leaf 92768965328259368987553000000000) (.leaf 0))) (.node (.node (.leaf 40584054859574602953988125000000) (.leaf 0)) (.node (.leaf 0) (.leaf 40584054859574602953988125000000)))) (.node (.node (.node (.leaf 48291455211212009348620175250000) (.leaf 0)) (.node (.leaf 0) (.leaf 48291455211212009348620175250000))) (.node (.node (.leaf 0) (.leaf 35662706877790295968497475500000)) (.node (.leaf 35662706877790295968497475500000) (.leaf 0))))) (.node (.node (.node (.node (.leaf 48291455211212009348620175250000) (.leaf 0)) (.node (.leaf 0) (.leaf 48291455211212009348620175250000))) (.node (.node (.leaf 0) (.leaf 35662706877790295968497475500000)) (.node (.leaf 35662706877790295968497475500000) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 27955306526152889573865425250000)) (.node (.leaf 27955306526152889573865425250000) (.leaf 0))) (.node (.node (.leaf 24899149429464834935875731910500) (.leaf 0)) (.node (.leaf 0) (.leaf 24899149429464834935875731910500)))))) (.node (.node (.node (.node (.node (.leaf 42416121480493890393000000000000) (.leaf 0)) (.node (.leaf 0) (.leaf 42416121480493890393000000000000))) (.node (.node (.leaf 0) (.leaf 18555970684846743163125000000000)) (.node (.leaf 18555970684846743163125000000000) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 22079972795434770618245250000000)) (.node (.leaf 22079972795434770618245250000000) (.leaf 0))) (.node (.node (.leaf 16305816302888160988615500000000) (.leaf 0)) (.node (.leaf 0) (.leaf 16305816302888160988615500000000))))) (.node (.node (.node (.node (.leaf 0) (.leaf 22079972795434770618245250000000)) (.node (.leaf 22079972795434770618245250000000) (.leaf 0))) (.node (.node (.leaf 16305816302888160988615500000000) (.leaf 0)) (.node (.leaf 0) (.leaf 16305816302888160988615500000000)))) (.node (.node (.node (.leaf 12781814192300133533495250000000) (.leaf 0)) (.node (.leaf 0) (.leaf 12781814192300133533495250000000))) (.node (.node (.leaf 0) (.leaf 11384468321103854003124850500000)) (.node (.leaf 11384468321103854003124850500000) (.leaf 0)))))))

private def k1222Stage5 : BTree :=
  .node (.node (.node (.node (.node (.node (.node (.leaf 39578963953873644314131354779674380500000) (.leaf 0)) (.node (.leaf 0) (.leaf 21150280869632201934157537536092005500000))) (.node (.node (.leaf 0) (.leaf 21150280869632201934157537536092005500000)) (.node (.leaf 16690539563245772878203873763145070750000) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 19938686578205227693702642403880750000000)) (.node (.leaf 18616980752151769750980716586610875000000) (.leaf 0))) (.node (.node (.leaf 18616980752151769750980716586610875000000) (.leaf 0)) (.node (.leaf 0) (.leaf 13155386429616819574443833044173375000000))))) (.node (.node (.node (.node (.leaf 0) (.leaf 17438401273227891672331733257472755500000)) (.node (.leaf 16359143877082375840790946624419597290500) (.leaf 0))) (.node (.node (.leaf 16359143877082375840790946624419597290500) (.leaf 0)) (.node (.leaf 0) (.leaf 11899402570695946784837282851472662540500)))) (.node (.node (.node (.leaf 12140229237101626730718681756634630500000) (.leaf 0)) (.node (.leaf 0) (.leaf 10818523411048168787996755939364755500000))) (.node (.node (.leaf 0) (.leaf 10818523411048168787996755939364755500000)) (.node (.leaf 10498670601143231965858049891585445750000) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf 19938686578205227693702642403880750000000)) (.node (.leaf 18616980752151769750980716586610875000000) (.leaf 0))) (.node (.node (.leaf 18616980752151769750980716586610875000000) (.leaf 0)) (.node (.leaf 0) (.leaf 13155386429616819574443833044173375000000)))) (.node (.node (.node (.leaf 18780403038560454985904548628210250000000) (.leaf 0)) (.node (.leaf 0) (.leaf 13318808716025504809367665085772750000000))) (.node (.node (.leaf 0) (.leaf 13318808716025504809367665085772750000000)) (.node (.leaf 11997102889972046866645739268502875000000) (.leaf 0))))) (.node (.node (.node (.node (.leaf 12140229237101626730718681756634630500000) (.leaf 0)) (.node (.leaf 0) (.leaf 10818523411048168787996755939364755500000))) (.node (.node (.leaf 0) (.leaf 10818523411048168787996755939364755500000)) (.node (.leaf 10498670601143231965858049891585445750000) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 9606929119621194547541860807153500000000)) (.node (.leaf 9287076309716257725403154759374190250000) (.leaf 0))) (.node (.node (.leaf 9287076309716257725403154759374190250000) (.leaf 0)) (.node (.leaf 0) (.leaf 7965370483662799782681228942104315250000))))))) (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 17438401273227891672331733257472755500000)) (.node (.leaf 16359143877082375840790946624419597290500) (.leaf 0))) (.node (.node (.leaf 16359143877082375840790946624419597290500) (.leaf 0)) (.node (.leaf 0) (.leaf 11899402570695946784837282851472662540500)))) (.node (.node (.node (.leaf 12140229237101626730718681756634630500000) (.leaf 0)) (.node (.leaf 0) (.leaf 10818523411048168787996755939364755500000))) (.node (.node (.leaf 0) (.leaf 10818523411048168787996755939364755500000)) (.node (.leaf 10498670601143231965858049891585445750000) (.leaf 0))))) (.node (.node (.node (.node (.leaf 10641796948272811829930992379717201250000) (.leaf 0)) (.node (.leaf 0) (.leaf 9562539552127295998390205746664043040500))) (.node (.node (.leaf 0) (.leaf 9562539552127295998390205746664043040500)) (.node (.leaf 9301359262260081167157335381465178753801) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 7106643814643858526170951660745505500000)) (.node (.leaf 7029239434646863815213384797182912540500) (.leaf 0))) (.node (.node (.leaf 7029239434646863815213384797182912540500) (.leaf 0)) (.node (.leaf 0) (.leaf 6709386624741926993074678749403602790500)))))) (.node (.node (.node (.node (.node (.leaf 12140229237101626730718681756634630500000) (.leaf 0)) (.node (.leaf 0) (.leaf 10818523411048168787996755939364755500000))) (.node (.node (.leaf 0) (.leaf 10818523411048168787996755939364755500000)) (.node (.leaf 10498670601143231965858049891585445750000) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 9606929119621194547541860807153500000000)) (.node (.leaf 9287076309716257725403154759374190250000) (.leaf 0))) (.node (.node (.leaf 9287076309716257725403154759374190250000) (.leaf 0)) (.node (.leaf 0) (.leaf 7965370483662799782681228942104315250000))))) (.node (.node (.node (.node (.leaf 0) (.leaf 7106643814643858526170951660745505500000)) (.node (.leaf 7029239434646863815213384797182912540500) (.leaf 0))) (.node (.node (.leaf 7029239434646863815213384797182912540500) (.leaf 0)) (.node (.leaf 0) (.leaf 6709386624741926993074678749403602790500)))) (.node (.node (.node (.leaf 5948360274999085818372857885075005500000) (.leaf 0)) (.node (.leaf 0) (.leaf 5628507465094148996234151837295695750000))) (.node (.node (.leaf 0) (.leaf 5628507465094148996234151837295695750000)) (.node (.leaf 5551103085097154285276584973733102790500) (.leaf 0)))))))

private def k1222Stage6 : BTree :=
  .node (.node (.node (.node (.node (.node (.node (.leaf 6258329418005037437223446887041058027176000000000) (.leaf 0)) (.node (.leaf 0) (.leaf 3810765168771438973672380452539834882001250000000))) (.node (.node (.leaf 0) (.leaf 3810765168771438973672380452539834882001250000000)) (.node (.leaf 3218454620456908145493022375390538880868960500000) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 3810765168771438973672380452539834882001250000000)) (.node (.leaf 3587737066764752019612576682145637433719085500000) (.leaf 0))) (.node (.node (.leaf 3587737066764752019612576682145637433719085500000) (.leaf 0)) (.node (.leaf 0) (.leaf 2666133339464392705315866887128292606106835500000))))) (.node (.node (.node (.node (.leaf 0) (.leaf 3810765168771438973672380452539834882001250000000)) (.node (.leaf 3587737066764752019612576682145637433719085500000) (.leaf 0))) (.node (.node (.leaf 3587737066764752019612576682145637433719085500000) (.leaf 0)) (.node (.leaf 0) (.leaf 2666133339464392705315866887128292606106835500000)))) (.node (.node (.node (.leaf 3218454620456908145493022375390538880868960500000) (.leaf 0)) (.node (.leaf 0) (.leaf 2666133339464392705315866887128292606106835500000))) (.node (.node (.leaf 0) (.leaf 2666133339464392705315866887128292606106835500000)) (.node (.leaf 2532471589464203968792995258968829007614401250000) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf 3810765168771438973672380452539834882001250000000)) (.node (.leaf 3587737066764752019612576682145637433719085500000) (.leaf 0))) (.node (.node (.leaf 3587737066764752019612576682145637433719085500000) (.leaf 0)) (.node (.leaf 0) (.leaf 2666133339464392705315866887128292606106835500000)))) (.node (.node (.node (.leaf 3587737066764752019612576682145637433719085500000) (.leaf 0)) (.node (.leaf 0) (.leaf 2755499691470890922852799029363026455896565750000))) (.node (.node (.leaf 0) (.leaf 2755499691470890922852799029363026455896565750000)) (.node (.leaf 2554098246649776537436932837389634599263515970500) (.leaf 0))))) (.node (.node (.node (.node (.leaf 3587737066764752019612576682145637433719085500000) (.leaf 0)) (.node (.leaf 0) (.leaf 2755499691470890922852799029363026455896565750000))) (.node (.node (.leaf 0) (.leaf 2755499691470890922852799029363026455896565750000)) (.node (.leaf 2554098246649776537436932837389634599263515970500) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 2666133339464392705315866887128292606106835500000)) (.node (.leaf 2554098246649776537436932837389634599263515970500) (.leaf 0))) (.node (.node (.leaf 2554098246649776537436932837389634599263515970500) (.leaf 0)) (.node (.leaf 0) (.leaf 2091143317663759314796709491362122174291121220500))))))) (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 3810765168771438973672380452539834882001250000000)) (.node (.leaf 3587737066764752019612576682145637433719085500000) (.leaf 0))) (.node (.node (.leaf 3587737066764752019612576682145637433719085500000) (.leaf 0)) (.node (.leaf 0) (.leaf 2666133339464392705315866887128292606106835500000)))) (.node (.node (.node (.leaf 3587737066764752019612576682145637433719085500000) (.leaf 0)) (.node (.leaf 0) (.leaf 2755499691470890922852799029363026455896565750000))) (.node (.node (.leaf 0) (.leaf 2755499691470890922852799029363026455896565750000)) (.node (.leaf 2554098246649776537436932837389634599263515970500) (.leaf 0))))) (.node (.node (.node (.node (.leaf 3587737066764752019612576682145637433719085500000) (.leaf 0)) (.node (.leaf 0) (.leaf 2755499691470890922852799029363026455896565750000))) (.node (.node (.leaf 0) (.leaf 2755499691470890922852799029363026455896565750000)) (.node (.leaf 2554098246649776537436932837389634599263515970500) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 2666133339464392705315866887128292606106835500000)) (.node (.leaf 2554098246649776537436932837389634599263515970500) (.leaf 0))) (.node (.node (.leaf 2554098246649776537436932837389634599263515970500) (.leaf 0)) (.node (.leaf 0) (.leaf 2091143317663759314796709491362122174291121220500)))))) (.node (.node (.node (.node (.node (.leaf 3218454620456908145493022375390538880868960500000) (.leaf 0)) (.node (.leaf 0) (.leaf 2666133339464392705315866887128292606106835500000))) (.node (.node (.leaf 0) (.leaf 2666133339464392705315866887128292606106835500000)) (.node (.leaf 2532471589464203968792995258968829007614401250000) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 2666133339464392705315866887128292606106835500000)) (.node (.leaf 2554098246649776537436932837389634599263515970500) (.leaf 0))) (.node (.node (.leaf 2554098246649776537436932837389634599263515970500) (.leaf 0)) (.node (.leaf 0) (.leaf 2091143317663759314796709491362122174291121220500))))) (.node (.node (.node (.node (.leaf 0) (.leaf 2666133339464392705315866887128292606106835500000)) (.node (.leaf 2554098246649776537436932837389634599263515970500) (.leaf 0))) (.node (.node (.leaf 2554098246649776537436932837389634599263515970500) (.leaf 0)) (.node (.leaf 0) (.leaf 2091143317663759314796709491362122174291121220500)))) (.node (.node (.node (.leaf 2532471589464203968792995258968829007614401250000) (.leaf 0)) (.node (.leaf 0) (.leaf 2091143317663759314796709491362122174291121220500))) (.node (.node (.leaf 0) (.leaf 2091143317663759314796709491362122174291121220500)) (.node (.leaf 1984341875888051708529608335601299120626887453361) (.leaf 0)))))))

private def k1222RunEdges (es : List (Nat × Nat)) (num den : Nat) (t : BTree) : BTree :=
  es.foldl (fun acc (u, v) => btreeEdgeStep u v num den 7 acc) t

private lemma k1222_s1 : k1222RunEdges (k1222Edges.take 3) 121 500 (btreeUnit 7) = k1222Stage1 := rfl

private lemma k1222_s2 : k1222RunEdges ((k1222Edges.drop 3).take 3) 121 500 k1222Stage1 = k1222Stage2 := rfl

private lemma k1222_s3 : k1222RunEdges ((k1222Edges.drop 6).take 3) 121 500 k1222Stage2 = k1222Stage3 := rfl

private lemma k1222_s4 : k1222RunEdges ((k1222Edges.drop 9).take 3) 121 500 k1222Stage3 = k1222Stage4 := rfl

private lemma k1222_s5 : k1222RunEdges ((k1222Edges.drop 12).take 3) 121 500 k1222Stage4 = k1222Stage5 := rfl

private lemma k1222_s6 : k1222RunEdges (k1222Edges.drop 15) 121 500 k1222Stage5 = k1222Stage6 := rfl

private lemma k1222Table_eq_stage6 : k1222Table 121 500 = k1222Stage6 := by
  have hsplit : k1222Edges =
      k1222Edges.take 3 ++ (k1222Edges.drop 3).take 3 ++ (k1222Edges.drop 6).take 3 ++
      (k1222Edges.drop 9).take 3 ++ (k1222Edges.drop 12).take 3 ++ k1222Edges.drop 15 := rfl
  unfold k1222Table
  rw [hsplit, List.foldl_append, List.foldl_append, List.foldl_append, List.foldl_append, List.foldl_append]
  change k1222RunEdges (k1222Edges.drop 15) 121 500
    (k1222RunEdges ((k1222Edges.drop 12).take 3) 121 500
      (k1222RunEdges ((k1222Edges.drop 9).take 3) 121 500
        (k1222RunEdges ((k1222Edges.drop 6).take 3) 121 500
          (k1222RunEdges ((k1222Edges.drop 3).take 3) 121 500
            (k1222RunEdges (k1222Edges.take 3) 121 500 (btreeUnit 7)))))) = k1222Stage6
  rw [k1222_s1, k1222_s2, k1222_s3, k1222_s4, k1222_s5, k1222_s6]

theorem k1222_peeling_bound_242 : checkK1222Peeling 121 500 = true := by
  unfold checkK1222Peeling
  rw [k1222Table_eq_stage6]
  rfl

theorem k1222_all_63_even_masks_le_one :
    ∀ m : Fin 128, m.val ≠ 0 → pop7 m.val % 2 = 0 →
      btreeGet 7 m.val (k1222Table 121 500) ≤ 500 ^ 18 := by
  rw [k1222Table_eq_stage6]
  decide

theorem k1222_b2_orth_strict_margin :
    btreeGet 7 3 (k1222Table 121 500) < 500 ^ 18 := by
  rw [k1222Table_eq_stage6]
  decide

end K1222Peeling

section TreeOfCubesLowerBound

theorem tree_of_cubes_u4_upper_bound {u T : ℝ} (hT : 0 < T)
    (hrec : 1 + 3 * u ^ 4 * T ^ 5 ≤ T) :
    u ^ 4 ≤ 256 / 9375 := by
  have hpoly : 3125 * (T - 1) ≤ 256 * T ^ 5 := by
    have hfac : 256 * T ^ 5 - 3125 * (T - 1) =
        (4 * T - 5) ^ 2 * (16 * T ^ 3 + 40 * T ^ 2 + 75 * T + 125) := by ring
    have hpos : 0 ≤ 16 * T ^ 3 + 40 * T ^ 2 + 75 * T + 125 := by positivity
    nlinarith [sq_nonneg (4 * T - 5), hfac, hpos]
  have hT5 : 0 < T ^ 5 := pow_pos hT 5
  have h3 : 3 * u ^ 4 * T ^ 5 ≤ T - 1 := by linarith
  have hmul : 3125 * (3 * u ^ 4 * T ^ 5) ≤ 256 * T ^ 5 := by nlinarith
  have hdiv : 9375 * u ^ 4 ≤ 256 := by nlinarith
  linarith

theorem tree_of_cubes_u_lt_04066 {u T : ℝ} (hT : 0 < T)
    (hrec : 1 + 3 * u ^ 4 * T ^ 5 ≤ T) :
    u < 4066 / 10000 := by
  have h4 := tree_of_cubes_u4_upper_bound hT hrec
  have hnum : (256 / 9375 : ℝ) < (4066 / 10000 : ℝ) ^ 4 := by norm_num
  have hlt : u ^ 4 < (4066 / 10000 : ℝ) ^ 4 := lt_of_le_of_lt h4 hnum
  by_contra hge
  push Not at hge
  have hpow : (4066 / 10000 : ℝ) ^ 4 ≤ u ^ 4 :=
    pow_le_pow_left₀ (by norm_num) hge 4
  linarith

theorem single_scale_unsigned_beta18_obstruction {μ u : ℝ}
    (hμ : (2505 / 1000 : ℝ) ≤ μ) (hu : (3993 / 10000 : ℝ) ≤ u) :
    1 < μ * u := by
  nlinarith

end TreeOfCubesLowerBound

end Results.YMBalabanRG.ForestDecoupling
