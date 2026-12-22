module

public import MassGap.Defs
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.Normed.Module.Completion

@[expose] public section

set_option autoImplicit false
noncomputable section

open Filter Topology Set
open scoped RealInnerProductSpace

namespace YMMassGap

section PsdBilin

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

omit [Module ℝ V] in
lemma psdBilin_add_right (B : V → V → ℝ)
    (hadd : ∀ x y z, B (x + y) z = B x z + B y z)
    (hsymm : ∀ x y, B x y = B y x) (x y z : V) :
    B x (y + z) = B x y + B x z := by
  rw [hsymm, hadd, hsymm y x, hsymm z x]

lemma psdBilin_smul_right (B : V → V → ℝ)
    (hsmul : ∀ (c : ℝ) x y, B (c • x) y = c * B x y)
    (hsymm : ∀ x y, B x y = B y x) (c : ℝ) (x y : V) :
    B x (c • y) = c * B x y := by
  rw [hsymm, hsmul, hsymm y x]

lemma psdBilin_zero_left (B : V → V → ℝ)
    (hsmul : ∀ (c : ℝ) x y, B (c • x) y = c * B x y) (y : V) :
    B 0 y = 0 := by
  have h := hsmul 0 (0 : V) y
  simpa using h

lemma psdBilin_zero_right (B : V → V → ℝ)
    (hsmul : ∀ (c : ℝ) x y, B (c • x) y = c * B x y)
    (hsymm : ∀ x y, B x y = B y x) (x : V) :
    B x 0 = 0 := by
  rw [hsymm, psdBilin_zero_left B hsmul]

lemma psdBilin_neg_left (B : V → V → ℝ)
    (hsmul : ∀ (c : ℝ) x y, B (c • x) y = c * B x y) (x y : V) :
    B (-x) y = -B x y := by
  have h := hsmul (-1) x y
  simpa using h

lemma psdBilin_neg_right (B : V → V → ℝ)
    (hsmul : ∀ (c : ℝ) x y, B (c • x) y = c * B x y)
    (hsymm : ∀ x y, B x y = B y x) (x y : V) :
    B x (-y) = -B x y := by
  rw [hsymm, psdBilin_neg_left B hsmul, hsymm]

lemma psdBilin_sub_left (B : V → V → ℝ)
    (hadd : ∀ x y z, B (x + y) z = B x z + B y z)
    (hsmul : ∀ (c : ℝ) x y, B (c • x) y = c * B x y) (x y z : V) :
    B (x - y) z = B x z - B y z := by
  rw [sub_eq_add_neg, hadd, psdBilin_neg_left B hsmul, sub_eq_add_neg]

lemma psdBilin_sub_right (B : V → V → ℝ)
    (hadd : ∀ x y z, B (x + y) z = B x z + B y z)
    (hsmul : ∀ (c : ℝ) x y, B (c • x) y = c * B x y)
    (hsymm : ∀ x y, B x y = B y x) (x y z : V) :
    B x (y - z) = B x y - B x z := by
  rw [hsymm, psdBilin_sub_left B hadd hsmul, hsymm y x, hsymm z x]

theorem psdBilin_cauchy_schwarz (B : V → V → ℝ)
    (hadd : ∀ x y z, B (x + y) z = B x z + B y z)
    (hsmul : ∀ (c : ℝ) x y, B (c • x) y = c * B x y)
    (hsymm : ∀ x y, B x y = B y x)
    (hnonneg : ∀ x, 0 ≤ B x x) (x y : V) :
    (B x y) ^ 2 ≤ B x x * B y y := by
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * B x x + 2 * t * B x y + B y y := by
    intro t
    have h0 := hnonneg (t • x + y)
    rw [hadd, psdBilin_add_right B hadd hsymm, psdBilin_add_right B hadd hsymm,
      hsmul, psdBilin_smul_right B hsmul hsymm, hsmul, psdBilin_smul_right B hsmul hsymm,
      hsymm y x] at h0
    linarith
  by_cases hx : B x x = 0
  · by_cases hxy : B x y = 0
    · rw [hx, hxy]; norm_num
    · exfalso
      have ht := hquad (-(B y y + 1) / (2 * B x y))
      rw [hx, mul_zero, zero_add] at ht
      have hmul : 2 * (-(B y y + 1) / (2 * B x y)) * B x y = -(B y y + 1) := by
        field_simp [hxy]
      linarith
  · have hxpos : 0 < B x x := lt_of_le_of_ne (hnonneg x) (Ne.symm hx)
    have ht := hquad (-B x y / B x x)
    have hmul :
        ((-B x y / B x x) ^ 2 * B x x + 2 * (-B x y / B x x) * B x y + B y y) * B x x =
        B x x * B y y - (B x y) ^ 2 := by
      field_simp [hx]
      ring
    nlinarith

theorem psdBilin_eq_zero_of_self_eq_zero (B : V → V → ℝ)
    (hadd : ∀ x y z, B (x + y) z = B x z + B y z)
    (hsmul : ∀ (c : ℝ) x y, B (c • x) y = c * B x y)
    (hsymm : ∀ x y, B x y = B y x)
    (hnonneg : ∀ x, 0 ≤ B x x) {x : V} (hx : B x x = 0) (y : V) :
    B x y = 0 := by
  have hcs := psdBilin_cauchy_schwarz B hadd hsmul hsymm hnonneg x y
  rw [hx, zero_mul] at hcs
  nlinarith [sq_nonneg (B x y)]

theorem psdBilin_contraction_sq (B : V → V → ℝ)
    (hadd : ∀ x y z, B (x + y) z = B x z + B y z)
    (hsmul : ∀ (c : ℝ) x y, B (c • x) y = c * B x y)
    (hsymm : ∀ x y, B x y = B y x)
    (hnonneg : ∀ x, 0 ≤ B x x)
    (τ : V →ₗ[ℝ] V)
    (hτ_symm : ∀ x y, B (τ x) y = B x (τ y))
    (hτ_nonneg : ∀ x, 0 ≤ B x (τ x))
    (hτ_le : ∀ x, B x (τ x) ≤ B x x)
    (x : V) :
    B (τ x) (τ x) ≤ B x x := by
  let B' : V → V → ℝ := fun u v => B u (τ v)
  have hcs : (B' x (τ x)) ^ 2 ≤ B' x x * B' (τ x) (τ x) :=
    psdBilin_cauchy_schwarz B'
      (fun u v w => hadd u v (τ w))
      (fun c u v => hsmul c u (τ v))
      (fun u v => by dsimp only [B']; rw [← hτ_symm, hsymm])
      hτ_nonneg x (τ x)
  have heq : B' x (τ x) = B (τ x) (τ x) := (hτ_symm x (τ x)).symm
  rw [heq] at hcs
  have h1 : B' x x ≤ B x x := hτ_le x
  have h2 : B' (τ x) (τ x) ≤ B (τ x) (τ x) := hτ_le (τ x)
  have hprod : B' x x * B' (τ x) (τ x) ≤ B x x * B (τ x) (τ x) :=
    mul_le_mul h1 h2 (hτ_nonneg (τ x)) (hnonneg x)
  have hsq : (B (τ x) (τ x)) ^ 2 ≤ B x x * B (τ x) (τ x) := hcs.trans hprod
  by_cases h0 : B (τ x) (τ x) = 0
  · linarith [hnonneg x]
  · have hpos : 0 < B (τ x) (τ x) := lt_of_le_of_ne (hnonneg (τ x)) (Ne.symm h0)
    nlinarith

theorem psdBilin_center_self (B : V → V → ℝ)
    (hadd : ∀ x y z, B (x + y) z = B x z + B y z)
    (hsmul : ∀ (c : ℝ) x y, B (c • x) y = c * B x y)
    (hsymm : ∀ x y, B x y = B y x)
    {vac : V} (hvac : B vac vac = 1) (F : V) :
    B (F - B F vac • vac) (F - B F vac • vac) = B F F - (B F vac) ^ 2 := by
  rw [psdBilin_sub_left B hadd hsmul,
    psdBilin_sub_right B hadd hsmul hsymm,
    psdBilin_sub_right B hadd hsmul hsymm,
    hsmul, hsmul, psdBilin_smul_right B hsmul hsymm, psdBilin_smul_right B hsmul hsymm,
    hsymm vac F, hvac]
  ring

end PsdBilin

section RealCompletionHilbert

def realCompletionInner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : UniformSpace.Completion E) : ℝ :=
  (‖x + y‖ ^ 2 - ‖x - y‖ ^ 2) / 4

lemma realCompletionInner_coe {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) :
    realCompletionInner (a : UniformSpace.Completion E) (b : UniformSpace.Completion E) =
      inner ℝ a b := by
  dsimp only [realCompletionInner]
  rw [← UniformSpace.Completion.coe_add, ← UniformSpace.Completion.coe_sub,
    UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe,
    norm_add_sq_real, norm_sub_sq_real]
  ring

lemma Continuous.realCompletionInner {α E : Type*} [TopologicalSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : α → UniformSpace.Completion E} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => realCompletionInner (f x) (g x)) :=
  (((hf.add hg).norm.pow 2).sub ((hf.sub hg).norm.pow 2)).div_const 4

@[instance_reducible]
def realCompletionInnerProductSpace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    InnerProductSpace ℝ (UniformSpace.Completion E) where
  toNormedSpace := inferInstance
  inner := realCompletionInner
  norm_sq_eq_re_inner x := by
    simp only [RCLike.re_to_real, realCompletionInner, sub_self, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    have h2 : x + x = (2 : ℝ) • x := by rw [two_smul]
    rw [h2, norm_smul, Real.norm_ofNat]
    ring
  conj_inner_symm x y := by
    simp only [RCLike.conj_to_real, realCompletionInner]
    rw [add_comm y x, norm_sub_rev y x]
  add_left x y z := by
    refine UniformSpace.Completion.induction_on₃ x y z
      (isClosed_eq
        (Continuous.realCompletionInner
          (continuous_fst.add (continuous_fst.comp continuous_snd))
          (continuous_snd.comp continuous_snd))
        ((Continuous.realCompletionInner continuous_fst (continuous_snd.comp continuous_snd)).add
          (Continuous.realCompletionInner (continuous_fst.comp continuous_snd)
            (continuous_snd.comp continuous_snd))))
      fun a b c => ?_
    simp only [← UniformSpace.Completion.coe_add, realCompletionInner_coe, inner_add_left]
  smul_left x y r := by
    refine UniformSpace.Completion.induction_on₂ x y
      (isClosed_eq
        (Continuous.realCompletionInner (continuous_fst.const_smul r) continuous_snd)
        (continuous_const.mul (Continuous.realCompletionInner continuous_fst continuous_snd)))
      fun a b => ?_
    simp only [RCLike.conj_to_real, ← UniformSpace.Completion.coe_smul, realCompletionInner_coe,
      real_inner_smul_left]

end RealCompletionHilbert

section DiscreteReconstruction

theorem DiscreteOSSystem.osForm_cauchy_schwarz (S : DiscreteOSSystem) (F G : S.Obs) :
    (S.osForm F G) ^ 2 ≤ S.osForm F F * S.osForm G G :=
  psdBilin_cauchy_schwarz S.osForm S.osForm_add_left S.osForm_smul_left S.osForm_symm
    S.osForm_nonneg F G

theorem DiscreteOSSystem.osForm_center_self (S : DiscreteOSSystem) (F : S.Obs) :
    S.osForm (osCenter S F) (osCenter S F) = S.osForm F F - (S.osForm F S.vac) ^ 2 :=
  psdBilin_center_self S.osForm S.osForm_add_left S.osForm_smul_left S.osForm_symm S.osForm_vac F

theorem DiscreteOSSystem.osForm_shift_le (S : DiscreteOSSystem) (F : S.Obs) :
    S.osForm (S.shift F) (S.shift F) ≤ S.osForm F F :=
  psdBilin_contraction_sq S.osForm S.osForm_add_left S.osForm_smul_left S.osForm_symm
    S.osForm_nonneg S.shift S.shift_symm S.shift_nonneg S.shift_le F

def osNull (S : DiscreteOSSystem) : Submodule ℝ S.Obs where
  carrier := {F : S.Obs | S.osForm F F = 0}
  zero_mem' := psdBilin_zero_left S.osForm S.osForm_smul_left 0
  add_mem' {F G} hF hG := by
    have hFG : S.osForm F G = 0 :=
      psdBilin_eq_zero_of_self_eq_zero S.osForm S.osForm_add_left S.osForm_smul_left
        S.osForm_symm S.osForm_nonneg hF G
    have hGF : S.osForm G F = 0 := by rw [S.osForm_symm, hFG]
    change S.osForm (F + G) (F + G) = 0
    rw [S.osForm_add_left,
      psdBilin_add_right S.osForm S.osForm_add_left S.osForm_symm,
      psdBilin_add_right S.osForm S.osForm_add_left S.osForm_symm,
      hF, hFG, hGF, hG]
    ring
  smul_mem' c {F} hF := by
    change S.osForm (c • F) (c • F) = 0
    rw [S.osForm_smul_left, psdBilin_smul_right S.osForm S.osForm_smul_left S.osForm_symm, hF]
    ring

@[simp]
lemma mem_osNull_iff (S : DiscreteOSSystem) (F : S.Obs) :
    F ∈ osNull S ↔ S.osForm F F = 0 := Iff.rfl

def OSPreHilbert (S : DiscreteOSSystem) : Type := S.Obs ⧸ osNull S

instance osPreHilbertAddCommGroup (S : DiscreteOSSystem) : AddCommGroup (OSPreHilbert S) :=
  inferInstanceAs (AddCommGroup (S.Obs ⧸ osNull S))

instance osPreHilbertModule (S : DiscreteOSSystem) : Module ℝ (OSPreHilbert S) :=
  inferInstanceAs (Module ℝ (S.Obs ⧸ osNull S))

def osQuot (S : DiscreteOSSystem) : S.Obs →ₗ[ℝ] OSPreHilbert S :=
  Submodule.mkQ (osNull S)

lemma osQuot_surjective (S : DiscreteOSSystem) : Function.Surjective (osQuot S) :=
  Submodule.mkQ_surjective (osNull S)

lemma osForm_eq_of_mkQ_eq (S : DiscreteOSSystem) {F₁ F₂ G₁ G₂ : S.Obs}
    (hF : Submodule.Quotient.mk (p := osNull S) F₁ = Submodule.Quotient.mk F₂)
    (hG : Submodule.Quotient.mk (p := osNull S) G₁ = Submodule.Quotient.mk G₂) :
    S.osForm F₁ G₁ = S.osForm F₂ G₂ := by
  have hF' : F₁ - F₂ ∈ osNull S := (Submodule.Quotient.eq (osNull S)).mp hF
  have hG' : G₁ - G₂ ∈ osNull S := (Submodule.Quotient.eq (osNull S)).mp hG
  have h1 : S.osForm (F₁ - F₂) G₁ = 0 :=
    psdBilin_eq_zero_of_self_eq_zero S.osForm S.osForm_add_left S.osForm_smul_left
      S.osForm_symm S.osForm_nonneg hF' G₁
  have h2 : S.osForm F₂ (G₁ - G₂) = 0 := by
    rw [S.osForm_symm]
    exact psdBilin_eq_zero_of_self_eq_zero S.osForm S.osForm_add_left S.osForm_smul_left
      S.osForm_symm S.osForm_nonneg hG' F₂
  rw [psdBilin_sub_left S.osForm S.osForm_add_left S.osForm_smul_left] at h1
  rw [psdBilin_sub_right S.osForm S.osForm_add_left S.osForm_smul_left S.osForm_symm] at h2
  linarith

def osPreInner (S : DiscreteOSSystem) : OSPreHilbert S → OSPreHilbert S → ℝ :=
  Quotient.lift₂ S.osForm fun _ _ _ _ hF hG =>
    osForm_eq_of_mkQ_eq S (Quotient.sound hF) (Quotient.sound hG)

@[simp]
lemma osPreInner_quot (S : DiscreteOSSystem) (F G : S.Obs) :
    osPreInner S (osQuot S F) (osQuot S G) = S.osForm F G := rfl

@[instance_reducible]
def osPreHilbertCore (S : DiscreteOSSystem) : InnerProductSpace.Core ℝ (OSPreHilbert S) where
  inner := osPreInner S
  conj_inner_symm x y := by
    obtain ⟨F, rfl⟩ := osQuot_surjective S x
    obtain ⟨G, rfl⟩ := osQuot_surjective S y
    simpa only [RCLike.conj_to_real, osPreInner_quot] using S.osForm_symm G F
  re_inner_nonneg x := by
    obtain ⟨F, rfl⟩ := osQuot_surjective S x
    simpa only [RCLike.re_to_real, osPreInner_quot] using S.osForm_nonneg F
  add_left x y z := by
    obtain ⟨F, rfl⟩ := osQuot_surjective S x
    obtain ⟨G, rfl⟩ := osQuot_surjective S y
    obtain ⟨H, rfl⟩ := osQuot_surjective S z
    rw [← map_add]
    exact S.osForm_add_left F G H
  smul_left x y c := by
    obtain ⟨F, rfl⟩ := osQuot_surjective S x
    obtain ⟨G, rfl⟩ := osQuot_surjective S y
    rw [← map_smul]
    simpa only [RCLike.conj_to_real, osPreInner_quot] using S.osForm_smul_left c F G
  definite x hx := by
    obtain ⟨F, rfl⟩ := osQuot_surjective S x
    exact (Submodule.Quotient.mk_eq_zero (osNull S)).mpr hx

instance osPreHilbertNormedAddCommGroup (S : DiscreteOSSystem) :
    NormedAddCommGroup (OSPreHilbert S) :=
  (osPreHilbertCore S).toNormedAddCommGroup

instance osPreHilbertInnerProductSpace (S : DiscreteOSSystem) :
    InnerProductSpace ℝ (OSPreHilbert S) :=
  InnerProductSpace.ofCore (osPreHilbertCore S).toCore

@[simp]
lemma osPreHilbert_inner_quot (S : DiscreteOSSystem) (F G : S.Obs) :
    inner ℝ (osQuot S F) (osQuot S G) = S.osForm F G := rfl

lemma osPreHilbert_norm_sq_quot (S : DiscreteOSSystem) (F : S.Obs) :
    ‖osQuot S F‖ ^ 2 = S.osForm F F := by
  rw [← real_inner_self_eq_norm_sq, osPreHilbert_inner_quot]

def OSHilbert (S : DiscreteOSSystem) : Type :=
  UniformSpace.Completion (OSPreHilbert S)

instance osHilbertNormedAddCommGroup (S : DiscreteOSSystem) :
    NormedAddCommGroup (OSHilbert S) :=
  inferInstanceAs (NormedAddCommGroup (UniformSpace.Completion (OSPreHilbert S)))

instance osHilbertCompleteSpace (S : DiscreteOSSystem) :
    CompleteSpace (OSHilbert S) :=
  inferInstanceAs (CompleteSpace (UniformSpace.Completion (OSPreHilbert S)))

instance osHilbertInnerProductSpace (S : DiscreteOSSystem) :
    InnerProductSpace ℝ (OSHilbert S) :=
  realCompletionInnerProductSpace (OSPreHilbert S)

def osEmbed (S : DiscreteOSSystem) : S.Obs →ₗ[ℝ] OSHilbert S where
  toFun F := (osQuot S F : UniformSpace.Completion (OSPreHilbert S))
  map_add' F G := by
    change ((osQuot S (F + G) : OSPreHilbert S) : UniformSpace.Completion (OSPreHilbert S)) = _
    rw [map_add, UniformSpace.Completion.coe_add]
    rfl
  map_smul' c F := by
    change ((osQuot S (c • F) : OSPreHilbert S) : UniformSpace.Completion (OSPreHilbert S)) = _
    rw [map_smul, UniformSpace.Completion.coe_smul]
    rfl

@[simp]
lemma osEmbed_apply (S : DiscreteOSSystem) (F : S.Obs) :
    osEmbed S F = (osQuot S F : UniformSpace.Completion (OSPreHilbert S)) := rfl

@[simp]
theorem osEmbed_inner (S : DiscreteOSSystem) (F G : S.Obs) :
    inner ℝ (osEmbed S F) (osEmbed S G) = S.osForm F G := by
  change realCompletionInner (osQuot S F : UniformSpace.Completion (OSPreHilbert S))
      (osQuot S G : UniformSpace.Completion (OSPreHilbert S)) = S.osForm F G
  rw [realCompletionInner_coe, osPreHilbert_inner_quot]

theorem osEmbed_norm_sq (S : DiscreteOSSystem) (F : S.Obs) :
    ‖osEmbed S F‖ ^ 2 = S.osForm F F := by
  rw [← real_inner_self_eq_norm_sq, osEmbed_inner]

theorem osEmbed_norm (S : DiscreteOSSystem) (F : S.Obs) :
    ‖osEmbed S F‖ = Real.sqrt (S.osForm F F) := by
  rw [← osEmbed_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem osEmbed_denseRange (S : DiscreteOSSystem) : DenseRange (osEmbed S) := by
  change Dense (Set.range (fun F => (osQuot S F : UniformSpace.Completion (OSPreHilbert S))))
  have hrange :
      Set.range (fun F : S.Obs => (osQuot S F : UniformSpace.Completion (OSPreHilbert S))) =
        Set.range ((↑) : OSPreHilbert S → UniformSpace.Completion (OSPreHilbert S)) := by
    ext x
    constructor
    · rintro ⟨F, rfl⟩; exact ⟨osQuot S F, rfl⟩
    · rintro ⟨u, rfl⟩
      obtain ⟨F, rfl⟩ := osQuot_surjective S u
      exact ⟨F, rfl⟩
  rw [hrange]
  exact UniformSpace.Completion.denseRange_coe

def osVac (S : DiscreteOSSystem) : OSHilbert S := osEmbed S S.vac

theorem osVac_norm (S : DiscreteOSSystem) : ‖osVac S‖ = 1 := by
  rw [osVac, osEmbed_norm, S.osForm_vac, Real.sqrt_one]

def osPreTransferLM (S : DiscreteOSSystem) : OSPreHilbert S →ₗ[ℝ] OSPreHilbert S :=
  Submodule.mapQ (osNull S) (osNull S) S.shift fun F hF => by
    change S.osForm (S.shift F) (S.shift F) = 0
    have hle := S.osForm_shift_le F
    have hnn := S.osForm_nonneg (S.shift F)
    change S.osForm F F = 0 at hF
    linarith

@[simp]
lemma osPreTransferLM_quot (S : DiscreteOSSystem) (F : S.Obs) :
    osPreTransferLM S (osQuot S F) = osQuot S (S.shift F) := rfl

def osPreTransfer (S : DiscreteOSSystem) : OSPreHilbert S →L[ℝ] OSPreHilbert S :=
  (osPreTransferLM S).mkContinuous 1 fun u => by
    obtain ⟨F, rfl⟩ := osQuot_surjective S u
    rw [one_mul, osPreTransferLM_quot]
    have hsq : ‖osQuot S (S.shift F)‖ ^ 2 ≤ ‖osQuot S F‖ ^ 2 := by
      rw [osPreHilbert_norm_sq_quot, osPreHilbert_norm_sq_quot]
      exact S.osForm_shift_le F
    nlinarith [norm_nonneg (osQuot S (S.shift F)), norm_nonneg (osQuot S F)]

@[simp]
lemma osPreTransfer_quot (S : DiscreteOSSystem) (F : S.Obs) :
    osPreTransfer S (osQuot S F) = osQuot S (S.shift F) := rfl

def osTransfer (S : DiscreteOSSystem) : OSHilbert S →L[ℝ] OSHilbert S where
  toFun x := (osPreTransfer S).completion x
  map_add' x y := (osPreTransfer S).completion.map_add x y
  map_smul' c x := (osPreTransfer S).completion.map_smul c x
  cont := (osPreTransfer S).completion.continuous

@[simp]
theorem osTransfer_embed (S : DiscreteOSSystem) (F : S.Obs) :
    osTransfer S (osEmbed S F) = osEmbed S (S.shift F) := by
  change (osPreTransfer S).completion (osQuot S F : UniformSpace.Completion (OSPreHilbert S)) =
    (osQuot S (S.shift F) : UniformSpace.Completion (OSPreHilbert S))
  rw [ContinuousLinearMap.completion_apply_coe, osPreTransfer_quot]

theorem osTransfer_iterate_embed (S : DiscreteOSSystem) (k : ℕ) (F : S.Obs) :
    (osTransfer S)^[k] (osEmbed S F) = osEmbed S (S.shift^[k] F) := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, osTransfer_embed, ih]

theorem osTransfer_vac (S : DiscreteOSSystem) :
    osTransfer S (osVac S) = osVac S := by
  rw [osVac, osTransfer_embed, S.shift_vac]

theorem osTransfer_symm (S : DiscreteOSSystem) (x y : OSHilbert S) :
    inner ℝ (osTransfer S x) y = inner ℝ x (osTransfer S y) := by
  refine UniformSpace.Completion.induction_on₂ x y
    (isClosed_eq
      (Continuous.inner ((osTransfer S).continuous.comp continuous_fst) continuous_snd)
      (Continuous.inner continuous_fst ((osTransfer S).continuous.comp continuous_snd)))
    fun u v => ?_
  obtain ⟨F, rfl⟩ := osQuot_surjective S u
  obtain ⟨G, rfl⟩ := osQuot_surjective S v
  change inner ℝ (osTransfer S (osEmbed S F)) (osEmbed S G) =
    inner ℝ (osEmbed S F) (osTransfer S (osEmbed S G))
  rw [osTransfer_embed, osTransfer_embed, osEmbed_inner, osEmbed_inner, S.shift_symm]

theorem osTransfer_nonneg (S : DiscreteOSSystem) (x : OSHilbert S) :
    0 ≤ inner ℝ x (osTransfer S x) := by
  refine UniformSpace.Completion.induction_on x
    (isClosed_le continuous_const (Continuous.inner continuous_id (osTransfer S).continuous))
    fun u => ?_
  obtain ⟨F, rfl⟩ := osQuot_surjective S u
  change 0 ≤ inner ℝ (osEmbed S F) (osTransfer S (osEmbed S F))
  rw [osTransfer_embed, osEmbed_inner]
  exact S.shift_nonneg F

theorem osTransfer_le_one (S : DiscreteOSSystem) (x : OSHilbert S) :
    inner ℝ x (osTransfer S x) ≤ ‖x‖ ^ 2 := by
  refine UniformSpace.Completion.induction_on x
    (isClosed_le
      (Continuous.inner continuous_id (osTransfer S).continuous)
      (continuous_norm.pow 2))
    fun u => ?_
  obtain ⟨F, rfl⟩ := osQuot_surjective S u
  change inner ℝ (osEmbed S F) (osTransfer S (osEmbed S F)) ≤ ‖osEmbed S F‖ ^ 2
  rw [osTransfer_embed, osEmbed_inner, osEmbed_norm_sq]
  exact S.shift_le F

end DiscreteReconstruction

section MassGapEquivalence

theorem pos_selfAdj_opNorm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →L[ℝ] H) (r : ℝ) (hr : 0 ≤ r)
    (hsymm : ∀ x y : H, inner ℝ (A x) y = inner ℝ x (A y))
    (hnonneg : ∀ x : H, 0 ≤ inner ℝ x (A x))
    (hle : ∀ x : H, inner ℝ x (A x) ≤ r * ‖x‖ ^ 2)
    (x : H) :
    ‖A x‖ ≤ r * ‖x‖ := by
  let B : H → H → ℝ := fun u v => inner ℝ u (A v)
  have hcs : (B x (A x)) ^ 2 ≤ B x x * B (A x) (A x) :=
    psdBilin_cauchy_schwarz B
      (fun u v w => inner_add_left u v (A w))
      (fun c u v => real_inner_smul_left u (A v) c)
      (fun u v => by dsimp only [B]; rw [← hsymm, real_inner_comm])
      hnonneg x (A x)
  have hlhs : B x (A x) = ‖A x‖ ^ 2 := by
    dsimp only [B]
    rw [← hsymm, real_inner_self_eq_norm_sq]
  rw [hlhs] at hcs
  have h1 : B x x ≤ r * ‖x‖ ^ 2 := hle x
  have h2 : B (A x) (A x) ≤ r * ‖A x‖ ^ 2 := hle (A x)
  have hprod : B x x * B (A x) (A x) ≤ (r * ‖x‖ ^ 2) * (r * ‖A x‖ ^ 2) :=
    mul_le_mul h1 h2 (hnonneg (A x)) (by positivity)
  have h4 : (‖A x‖ ^ 2) ^ 2 ≤ (r * ‖x‖) ^ 2 * ‖A x‖ ^ 2 := by
    calc (‖A x‖ ^ 2) ^ 2 ≤ (r * ‖x‖ ^ 2) * (r * ‖A x‖ ^ 2) := hcs.trans hprod
      _ = (r * ‖x‖) ^ 2 * ‖A x‖ ^ 2 := by ring
  have h2le : ‖A x‖ ^ 2 ≤ (r * ‖x‖) ^ 2 := by
    by_cases h0 : ‖A x‖ = 0
    · rw [h0]; simp [sq_nonneg]
    · have hpos : 0 < ‖A x‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
      nlinarith
  nlinarith [norm_nonneg (A x), mul_nonneg hr (norm_nonneg x)]

theorem pos_selfAdj_vac_perp_norm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →L[ℝ] H) (Ω : H) (r : ℝ) (hr : 0 ≤ r)
    (hΩ : ‖Ω‖ = 1) (hAΩ : A Ω = Ω)
    (hsymm : ∀ x y : H, inner ℝ (A x) y = inner ℝ x (A y))
    (hnonneg : ∀ x : H, 0 ≤ inner ℝ x (A x))
    (hgap : ∀ ψ : H, inner ℝ ψ Ω = 0 → inner ℝ ψ (A ψ) ≤ r * ‖ψ‖ ^ 2)
    {ψ : H} (hψ : inner ℝ ψ Ω = 0) :
    ‖A ψ‖ ≤ r * ‖ψ‖ := by
  let P : H →L[ℝ] H :=
    ContinuousLinearMap.id ℝ H - (innerSL ℝ Ω).smulRight Ω
  let Aperp : H →L[ℝ] H := A.comp P
  have hΩsq : inner ℝ Ω Ω = 1 := by
    rw [real_inner_self_eq_norm_sq, hΩ, one_pow]
  have hP_apply : ∀ x : H, P x = x - inner ℝ x Ω • Ω := fun x => by
    simp [P, real_inner_comm]
  have hP_orth : ∀ x : H, inner ℝ (P x) Ω = 0 := fun x => by
    rw [hP_apply, inner_sub_left, real_inner_smul_left, hΩsq, mul_one, sub_self]
  have hP_norm_sq : ∀ x : H, ‖P x‖ ^ 2 + (inner ℝ x Ω) ^ 2 = ‖x‖ ^ 2 := fun x => by
    have h1 : ‖P x‖ ^ 2 = inner ℝ (P x) (P x) := (real_inner_self_eq_norm_sq (P x)).symm
    rw [h1, hP_apply, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm Ω x, hΩsq, real_inner_self_eq_norm_sq]
    ring
  have hAperp_eq : ∀ x : H, Aperp x = A x - inner ℝ x Ω • Ω := fun x => by
    change A (P x) = _
    rw [hP_apply, map_sub, map_smul, hAΩ]
  have hAperp_symm : ∀ x y : H, inner ℝ (Aperp x) y = inner ℝ x (Aperp y) := fun x y => by
    rw [hAperp_eq, hAperp_eq, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, hsymm x y, real_inner_comm Ω y]
    ring
  have hAperp_inner : ∀ x : H, inner ℝ x (Aperp x) = inner ℝ (P x) (A (P x)) := fun x => by
    have hx : x = P x + inner ℝ x Ω • Ω := by rw [hP_apply]; abel
    have horthA : inner ℝ Ω (A (P x)) = 0 := by
      rw [← hsymm, hAΩ, real_inner_comm, hP_orth]
    calc inner ℝ x (Aperp x)
        = inner ℝ (P x + inner ℝ x Ω • Ω) (A (P x)) := by
            change inner ℝ x (A (P x)) = _
            rw [← hx]
      _ = inner ℝ (P x) (A (P x)) := by
            rw [inner_add_left, real_inner_smul_left, horthA, mul_zero, add_zero]
  have hAperp_nonneg : ∀ x : H, 0 ≤ inner ℝ x (Aperp x) := fun x => by
    rw [hAperp_inner]; exact hnonneg (P x)
  have hAperp_le : ∀ x : H, inner ℝ x (Aperp x) ≤ r * ‖x‖ ^ 2 := fun x => by
    rw [hAperp_inner]
    have h1 := hgap (P x) (hP_orth x)
    have h2 : ‖P x‖ ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [hP_norm_sq x, sq_nonneg (inner ℝ x Ω)]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hr)
  have hbound := pos_selfAdj_opNorm_le Aperp r hr hAperp_symm hAperp_nonneg hAperp_le ψ
  have hAperp_ψ : Aperp ψ = A ψ := by rw [hAperp_eq, hψ, zero_smul, sub_zero]
  rwa [hAperp_ψ] at hbound

theorem pos_selfAdj_vac_connected_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →L[ℝ] H) (Ω : H) (r : ℝ) (hr : 0 ≤ r)
    (hΩ : ‖Ω‖ = 1) (hAΩ : A Ω = Ω)
    (hsymm : ∀ x y : H, inner ℝ (A x) y = inner ℝ x (A y))
    (hnonneg : ∀ x : H, 0 ≤ inner ℝ x (A x))
    (hgap : ∀ ψ : H, inner ℝ ψ Ω = 0 → inner ℝ ψ (A ψ) ≤ r * ‖ψ‖ ^ 2)
    (u v : H) :
    |inner ℝ u (A v) - inner ℝ u Ω * inner ℝ Ω v| ≤
      ‖u - inner ℝ u Ω • Ω‖ * ‖v - inner ℝ v Ω • Ω‖ * r := by
  let u' : H := u - inner ℝ u Ω • Ω
  let v' : H := v - inner ℝ v Ω • Ω
  have hΩsq : inner ℝ Ω Ω = 1 := by rw [real_inner_self_eq_norm_sq, hΩ, one_pow]
  have hv'_orth : inner ℝ v' Ω = 0 := by
    dsimp only [v']
    rw [inner_sub_left, real_inner_smul_left, hΩsq, mul_one, sub_self]
  have hAv'_orth : inner ℝ Ω (A v') = 0 := by
    rw [← hsymm, hAΩ, real_inner_comm, hv'_orth]
  have hconn : inner ℝ u (A v) - inner ℝ u Ω * inner ℝ Ω v = inner ℝ u' (A v') := by
    have hv : v = v' + inner ℝ v Ω • Ω := by dsimp only [v']; abel
    have hAv : A v = A v' + inner ℝ v Ω • Ω := by
      conv_lhs => rw [hv]
      rw [map_add, map_smul, hAΩ]
    rw [hAv, inner_add_right, real_inner_smul_right, real_inner_comm Ω v]
    dsimp only [u']
    rw [inner_sub_left, real_inner_smul_left, hAv'_orth, mul_zero, sub_zero]
    ring
  rw [hconn]
  have hcs : |inner ℝ u' (A v')| ≤ ‖u'‖ * ‖A v'‖ := abs_real_inner_le_norm u' (A v')
  have hAv'_norm : ‖A v'‖ ≤ r * ‖v'‖ :=
    pos_selfAdj_vac_perp_norm_le A Ω r hr hΩ hAΩ hsymm hnonneg hgap hv'_orth
  calc |inner ℝ u' (A v')| ≤ ‖u'‖ * ‖A v'‖ := hcs
    _ ≤ ‖u'‖ * (r * ‖v'‖) := mul_le_mul_of_nonneg_left hAv'_norm (norm_nonneg u')
    _ = ‖u'‖ * ‖v'‖ * r := by ring

theorem osTransfer_norm_le (S : DiscreteOSSystem) (x : OSHilbert S) :
    ‖osTransfer S x‖ ≤ ‖x‖ := by
  simpa using pos_selfAdj_opNorm_le (osTransfer S) 1 zero_le_one
    (osTransfer_symm S) (osTransfer_nonneg S)
    (fun y => by simpa using osTransfer_le_one S y) x

theorem hasTransferGap_iter_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {T : H →L[ℝ] H} {Ω : H} {Δ : ℝ}
    (hgap : HasTransferGap T Ω Δ) (k : ℕ) {ψ : H} (hψ : inner ℝ ψ Ω = 0) :
    ‖T^[k] ψ‖ ≤ Real.exp (-Δ * (k : ℝ)) * ‖ψ‖ := by
  rcases hgap with ⟨_, hΩ, hTΩ, hsymm, hnonneg, _, hspec⟩
  have horth_iter : ∀ n : ℕ, inner ℝ (T^[n] ψ) Ω = 0 := by
    intro n
    induction n with
    | zero => exact hψ
    | succ n ih =>
      rw [Function.iterate_succ_apply', hsymm, hTΩ, ih]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hstep : ‖T (T^[k] ψ)‖ ≤ Real.exp (-Δ) * ‖T^[k] ψ‖ :=
      pos_selfAdj_vac_perp_norm_le T Ω (Real.exp (-Δ)) (Real.exp_pos _).le hΩ hTΩ hsymm hnonneg
        hspec (horth_iter k)
    calc ‖T (T^[k] ψ)‖ ≤ Real.exp (-Δ) * ‖T^[k] ψ‖ := hstep
      _ ≤ Real.exp (-Δ) * (Real.exp (-Δ * (k : ℝ)) * ‖ψ‖) :=
        mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = Real.exp (-Δ * ((k + 1 : ℕ) : ℝ)) * ‖ψ‖ := by
        push_cast
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring

theorem hasTransferGap_iter_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {T : H →L[ℝ] H} {Ω : H} {Δ : ℝ}
    (hgap : HasTransferGap T Ω Δ) (u v : H) (k : ℕ) :
    |inner ℝ u (T^[k] v) - inner ℝ u Ω * inner ℝ Ω v| ≤
      ‖u - inner ℝ u Ω • Ω‖ * ‖v - inner ℝ v Ω • Ω‖ * Real.exp (-Δ * (k : ℝ)) := by
  rcases hgap with ⟨hΔ, hΩ, hTΩ, hsymm, hnonneg, hle1, hspec⟩
  let u' : H := u - inner ℝ u Ω • Ω
  let v' : H := v - inner ℝ v Ω • Ω
  have hΩsq : inner ℝ Ω Ω = 1 := by rw [real_inner_self_eq_norm_sq, hΩ, one_pow]
  have hv'_orth : inner ℝ v' Ω = 0 := by
    dsimp only [v']
    rw [inner_sub_left, real_inner_smul_left, hΩsq, mul_one, sub_self]
  have hiter_add : ∀ (n : ℕ) (x y : H), T^[n] (x + y) = T^[n] x + T^[n] y := by
    intro n
    induction n with
    | zero => intro x y; rfl
    | succ n ih =>
      intro x y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, map_add]
  have hiter_smul : ∀ (n : ℕ) (c : ℝ) (x : H), T^[n] (c • x) = c • T^[n] x := by
    intro n
    induction n with
    | zero => intro c x; rfl
    | succ n ih =>
      intro c x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]
  have hiter_vac : ∀ n : ℕ, T^[n] Ω = Ω := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hTΩ]
  have hiter_orth : ∀ n : ℕ, inner ℝ Ω (T^[n] v') = 0 := by
    intro n
    induction n with
    | zero => rw [Function.iterate_zero_apply, real_inner_comm, hv'_orth]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← hsymm, hTΩ, ih]
  have hconn : inner ℝ u (T^[k] v) - inner ℝ u Ω * inner ℝ Ω v = inner ℝ u' (T^[k] v') := by
    have hv : v = v' + inner ℝ v Ω • Ω := by dsimp only [v']; abel
    have hTv : T^[k] v = T^[k] v' + inner ℝ v Ω • Ω := by
      conv_lhs => rw [hv]
      rw [hiter_add, hiter_smul, hiter_vac]
    rw [hTv, inner_add_right, real_inner_smul_right, real_inner_comm Ω v]
    dsimp only [u']
    rw [inner_sub_left, real_inner_smul_left, hiter_orth k, mul_zero, sub_zero]
    ring
  rw [hconn]
  have hcs : |inner ℝ u' (T^[k] v')| ≤ ‖u'‖ * ‖T^[k] v'‖ := abs_real_inner_le_norm u' (T^[k] v')
  have hnorm : ‖T^[k] v'‖ ≤ Real.exp (-Δ * (k : ℝ)) * ‖v'‖ :=
    hasTransferGap_iter_norm ⟨hΔ, hΩ, hTΩ, hsymm, hnonneg, hle1, hspec⟩ k hv'_orth
  calc |inner ℝ u' (T^[k] v')| ≤ ‖u'‖ * ‖T^[k] v'‖ := hcs
    _ ≤ ‖u'‖ * (Real.exp (-Δ * (k : ℝ)) * ‖v'‖) :=
      mul_le_mul_of_nonneg_left hnorm (norm_nonneg u')
    _ = ‖u'‖ * ‖v'‖ * Real.exp (-Δ * (k : ℝ)) := by ring

theorem os_discrete_mass_gap_iff_exp_decay (S : DiscreteOSSystem) (Δ : ℝ) :
    HasTransferGap (osTransfer S) (osVac S) Δ ↔ OSHasExpDecay S Δ := by
  constructor
  · intro hgap
    refine ⟨hgap.1, fun F G k => ?_⟩
    have hbd := hasTransferGap_iter_bound hgap (osEmbed S F) (osEmbed S G) k
    have hconn :
        inner ℝ (osEmbed S F) ((osTransfer S)^[k] (osEmbed S G)) -
          inner ℝ (osEmbed S F) (osVac S) * inner ℝ (osVac S) (osEmbed S G) =
        OSConnectedTwoPoint S F G k := by
      rw [osTransfer_iterate_embed, osVac, osEmbed_inner, osEmbed_inner, osEmbed_inner]
      rfl
    have hcenter : ∀ H : S.Obs,
        osEmbed S H - inner ℝ (osEmbed S H) (osVac S) • osVac S = osEmbed S (osCenter S H) := by
      intro H
      rw [osVac, osEmbed_inner, osCenter, map_sub, map_smul]
    rw [hconn, hcenter F, hcenter G, osEmbed_norm, osEmbed_norm] at hbd
    exact hbd
  · rintro ⟨hΔ, hdec⟩
    refine ⟨hΔ, osVac_norm S, osTransfer_vac S, osTransfer_symm S,
      osTransfer_nonneg S, osTransfer_le_one S, ?_⟩
    let P : OSHilbert S → OSHilbert S := fun x => x - inner ℝ x (osVac S) • osVac S
    have hP_cont : Continuous P := by fun_prop
    have hall : ∀ x : OSHilbert S,
        inner ℝ (P x) (osTransfer S (P x)) ≤ Real.exp (-Δ) * ‖P x‖ ^ 2 := by
      intro x
      refine UniformSpace.Completion.induction_on x
        (isClosed_le
          (Continuous.inner hP_cont ((osTransfer S).continuous.comp hP_cont))
          (continuous_const.mul ((continuous_norm.comp hP_cont).pow 2)))
        fun u => ?_
      obtain ⟨F, rfl⟩ := osQuot_surjective S u
      change inner ℝ (P (osEmbed S F)) (osTransfer S (P (osEmbed S F))) ≤
        Real.exp (-Δ) * ‖P (osEmbed S F)‖ ^ 2
      have hPF : P (osEmbed S F) = osEmbed S (osCenter S F) := by
        dsimp only [P]
        rw [osVac, osEmbed_inner, osCenter, map_sub, map_smul]
      have hΩsq : inner ℝ (osVac S) (osVac S) = 1 := by
        rw [real_inner_self_eq_norm_sq, osVac_norm, one_pow]
      have hconn_eq :
          inner ℝ (P (osEmbed S F)) (osTransfer S (P (osEmbed S F))) =
            OSConnectedTwoPoint S F F 1 := by
        dsimp only [P]
        rw [map_sub, map_smul, osTransfer_vac, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          ← osTransfer_symm S (osVac S) (osEmbed S F), osTransfer_vac,
          real_inner_comm (osEmbed S F) (osVac S), hΩsq]
        have h1 : inner ℝ (osEmbed S F) (osTransfer S (osEmbed S F)) =
            S.osForm F (S.shift^[1] F) := by
          rw [Function.iterate_one, osTransfer_embed, osEmbed_inner]
        have h2 : inner ℝ (osEmbed S F) (osVac S) = S.osForm F S.vac := osEmbed_inner S F S.vac
        have h3 : S.osForm S.vac F = S.osForm F S.vac := S.osForm_symm S.vac F
        rw [h1, h2, OSConnectedTwoPoint, h3]
        ring
      have hbd := hdec F F 1
      have hsqrt_sq :
          Real.sqrt (S.osForm (osCenter S F) (osCenter S F)) *
            Real.sqrt (S.osForm (osCenter S F) (osCenter S F)) =
            S.osForm (osCenter S F) (osCenter S F) :=
        Real.mul_self_sqrt (S.osForm_nonneg (osCenter S F))
      rw [hsqrt_sq, Nat.cast_one, mul_one] at hbd
      rw [hconn_eq, hPF, osEmbed_norm_sq]
      calc OSConnectedTwoPoint S F F 1
          ≤ |OSConnectedTwoPoint S F F 1| := le_abs_self _
        _ ≤ S.osForm (osCenter S F) (osCenter S F) * Real.exp (-Δ) := hbd
        _ = Real.exp (-Δ) * S.osForm (osCenter S F) (osCenter S F) := mul_comm _ _
    intro ψ hψ
    have hPψ : P ψ = ψ := by dsimp only [P]; rw [hψ, zero_smul, sub_zero]
    simpa only [hPψ] using hall ψ

end MassGapEquivalence

section ContinuousReconstruction

theorem ContinuousOSSystem.osForm_cauchy_schwarz (S : ContinuousOSSystem) (F G : S.Obs) :
    (S.osForm F G) ^ 2 ≤ S.osForm F F * S.osForm G G :=
  psdBilin_cauchy_schwarz S.osForm S.osForm_add_left S.osForm_smul_left S.osForm_symm
    S.osForm_nonneg F G

theorem ContinuousOSSystem.osForm_center_self (S : ContinuousOSSystem) (F : S.Obs) :
    S.osForm (osContCenter S F) (osContCenter S F) = S.osForm F F - (S.osForm F S.vac) ^ 2 :=
  psdBilin_center_self S.osForm S.osForm_add_left S.osForm_smul_left S.osForm_symm S.osForm_vac F

theorem ContinuousOSSystem.osForm_shift_le (S : ContinuousOSSystem) {t : ℝ} (ht : 0 ≤ t)
    (F : S.Obs) :
    S.osForm (S.shift t F) (S.shift t F) ≤ S.osForm F F :=
  psdBilin_contraction_sq S.osForm S.osForm_add_left S.osForm_smul_left S.osForm_symm
    S.osForm_nonneg (S.shift t) (S.shift_symm ht) (S.shift_nonneg ht) (S.shift_le ht) F

def osContNull (S : ContinuousOSSystem) : Submodule ℝ S.Obs where
  carrier := {F : S.Obs | S.osForm F F = 0}
  zero_mem' := psdBilin_zero_left S.osForm S.osForm_smul_left 0
  add_mem' {F G} hF hG := by
    have hFG : S.osForm F G = 0 :=
      psdBilin_eq_zero_of_self_eq_zero S.osForm S.osForm_add_left S.osForm_smul_left
        S.osForm_symm S.osForm_nonneg hF G
    have hGF : S.osForm G F = 0 := by rw [S.osForm_symm, hFG]
    change S.osForm (F + G) (F + G) = 0
    rw [S.osForm_add_left,
      psdBilin_add_right S.osForm S.osForm_add_left S.osForm_symm,
      psdBilin_add_right S.osForm S.osForm_add_left S.osForm_symm,
      hF, hFG, hGF, hG]
    ring
  smul_mem' c {F} hF := by
    change S.osForm (c • F) (c • F) = 0
    rw [S.osForm_smul_left, psdBilin_smul_right S.osForm S.osForm_smul_left S.osForm_symm, hF]
    ring

@[simp]
lemma mem_osContNull_iff (S : ContinuousOSSystem) (F : S.Obs) :
    F ∈ osContNull S ↔ S.osForm F F = 0 := Iff.rfl

def OSContPreHilbert (S : ContinuousOSSystem) : Type := S.Obs ⧸ osContNull S

instance osContPreHilbertAddCommGroup (S : ContinuousOSSystem) :
    AddCommGroup (OSContPreHilbert S) :=
  inferInstanceAs (AddCommGroup (S.Obs ⧸ osContNull S))

instance osContPreHilbertModule (S : ContinuousOSSystem) : Module ℝ (OSContPreHilbert S) :=
  inferInstanceAs (Module ℝ (S.Obs ⧸ osContNull S))

def osContQuot (S : ContinuousOSSystem) : S.Obs →ₗ[ℝ] OSContPreHilbert S :=
  Submodule.mkQ (osContNull S)

lemma osContQuot_surjective (S : ContinuousOSSystem) : Function.Surjective (osContQuot S) :=
  Submodule.mkQ_surjective (osContNull S)

lemma osContForm_eq_of_mkQ_eq (S : ContinuousOSSystem) {F₁ F₂ G₁ G₂ : S.Obs}
    (hF : Submodule.Quotient.mk (p := osContNull S) F₁ = Submodule.Quotient.mk F₂)
    (hG : Submodule.Quotient.mk (p := osContNull S) G₁ = Submodule.Quotient.mk G₂) :
    S.osForm F₁ G₁ = S.osForm F₂ G₂ := by
  have hF' : F₁ - F₂ ∈ osContNull S := (Submodule.Quotient.eq (osContNull S)).mp hF
  have hG' : G₁ - G₂ ∈ osContNull S := (Submodule.Quotient.eq (osContNull S)).mp hG
  have h1 : S.osForm (F₁ - F₂) G₁ = 0 :=
    psdBilin_eq_zero_of_self_eq_zero S.osForm S.osForm_add_left S.osForm_smul_left
      S.osForm_symm S.osForm_nonneg hF' G₁
  have h2 : S.osForm F₂ (G₁ - G₂) = 0 := by
    rw [S.osForm_symm]
    exact psdBilin_eq_zero_of_self_eq_zero S.osForm S.osForm_add_left S.osForm_smul_left
      S.osForm_symm S.osForm_nonneg hG' F₂
  rw [psdBilin_sub_left S.osForm S.osForm_add_left S.osForm_smul_left] at h1
  rw [psdBilin_sub_right S.osForm S.osForm_add_left S.osForm_smul_left S.osForm_symm] at h2
  linarith

def osContPreInner (S : ContinuousOSSystem) : OSContPreHilbert S → OSContPreHilbert S → ℝ :=
  Quotient.lift₂ S.osForm fun _ _ _ _ hF hG =>
    osContForm_eq_of_mkQ_eq S (Quotient.sound hF) (Quotient.sound hG)

@[simp]
lemma osContPreInner_quot (S : ContinuousOSSystem) (F G : S.Obs) :
    osContPreInner S (osContQuot S F) (osContQuot S G) = S.osForm F G := rfl

@[instance_reducible]
def osContPreHilbertCore (S : ContinuousOSSystem) :
    InnerProductSpace.Core ℝ (OSContPreHilbert S) where
  inner := osContPreInner S
  conj_inner_symm x y := by
    obtain ⟨F, rfl⟩ := osContQuot_surjective S x
    obtain ⟨G, rfl⟩ := osContQuot_surjective S y
    simpa only [RCLike.conj_to_real, osContPreInner_quot] using S.osForm_symm G F
  re_inner_nonneg x := by
    obtain ⟨F, rfl⟩ := osContQuot_surjective S x
    simpa only [RCLike.re_to_real, osContPreInner_quot] using S.osForm_nonneg F
  add_left x y z := by
    obtain ⟨F, rfl⟩ := osContQuot_surjective S x
    obtain ⟨G, rfl⟩ := osContQuot_surjective S y
    obtain ⟨H, rfl⟩ := osContQuot_surjective S z
    rw [← map_add]
    exact S.osForm_add_left F G H
  smul_left x y c := by
    obtain ⟨F, rfl⟩ := osContQuot_surjective S x
    obtain ⟨G, rfl⟩ := osContQuot_surjective S y
    rw [← map_smul]
    simpa only [RCLike.conj_to_real, osContPreInner_quot] using S.osForm_smul_left c F G
  definite x hx := by
    obtain ⟨F, rfl⟩ := osContQuot_surjective S x
    exact (Submodule.Quotient.mk_eq_zero (osContNull S)).mpr hx

instance osContPreHilbertNormedAddCommGroup (S : ContinuousOSSystem) :
    NormedAddCommGroup (OSContPreHilbert S) :=
  (osContPreHilbertCore S).toNormedAddCommGroup

instance osContPreHilbertInnerProductSpace (S : ContinuousOSSystem) :
    InnerProductSpace ℝ (OSContPreHilbert S) :=
  InnerProductSpace.ofCore (osContPreHilbertCore S).toCore

@[simp]
lemma osContPreHilbert_inner_quot (S : ContinuousOSSystem) (F G : S.Obs) :
    inner ℝ (osContQuot S F) (osContQuot S G) = S.osForm F G := rfl

lemma osContPreHilbert_norm_sq_quot (S : ContinuousOSSystem) (F : S.Obs) :
    ‖osContQuot S F‖ ^ 2 = S.osForm F F := by
  rw [← real_inner_self_eq_norm_sq, osContPreHilbert_inner_quot]

def OSContHilbert (S : ContinuousOSSystem) : Type :=
  UniformSpace.Completion (OSContPreHilbert S)

instance osContHilbertNormedAddCommGroup (S : ContinuousOSSystem) :
    NormedAddCommGroup (OSContHilbert S) :=
  inferInstanceAs (NormedAddCommGroup (UniformSpace.Completion (OSContPreHilbert S)))

instance osContHilbertCompleteSpace (S : ContinuousOSSystem) :
    CompleteSpace (OSContHilbert S) :=
  inferInstanceAs (CompleteSpace (UniformSpace.Completion (OSContPreHilbert S)))

instance osContHilbertInnerProductSpace (S : ContinuousOSSystem) :
    InnerProductSpace ℝ (OSContHilbert S) :=
  realCompletionInnerProductSpace (OSContPreHilbert S)

def osContEmbed (S : ContinuousOSSystem) : S.Obs →ₗ[ℝ] OSContHilbert S where
  toFun F := (osContQuot S F : UniformSpace.Completion (OSContPreHilbert S))
  map_add' F G := by
    change ((osContQuot S (F + G) : OSContPreHilbert S) :
      UniformSpace.Completion (OSContPreHilbert S)) = _
    rw [map_add, UniformSpace.Completion.coe_add]
    rfl
  map_smul' c F := by
    change ((osContQuot S (c • F) : OSContPreHilbert S) :
      UniformSpace.Completion (OSContPreHilbert S)) = _
    rw [map_smul, UniformSpace.Completion.coe_smul]
    rfl

@[simp]
lemma osContEmbed_apply (S : ContinuousOSSystem) (F : S.Obs) :
    osContEmbed S F = (osContQuot S F : UniformSpace.Completion (OSContPreHilbert S)) := rfl

@[simp]
theorem osContEmbed_inner (S : ContinuousOSSystem) (F G : S.Obs) :
    inner ℝ (osContEmbed S F) (osContEmbed S G) = S.osForm F G := by
  change realCompletionInner (osContQuot S F : UniformSpace.Completion (OSContPreHilbert S))
      (osContQuot S G : UniformSpace.Completion (OSContPreHilbert S)) = S.osForm F G
  rw [realCompletionInner_coe, osContPreHilbert_inner_quot]

theorem osContEmbed_norm_sq (S : ContinuousOSSystem) (F : S.Obs) :
    ‖osContEmbed S F‖ ^ 2 = S.osForm F F := by
  rw [← real_inner_self_eq_norm_sq, osContEmbed_inner]

theorem osContEmbed_norm (S : ContinuousOSSystem) (F : S.Obs) :
    ‖osContEmbed S F‖ = Real.sqrt (S.osForm F F) := by
  rw [← osContEmbed_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem osContEmbed_denseRange (S : ContinuousOSSystem) : DenseRange (osContEmbed S) := by
  change Dense (Set.range (fun F =>
    (osContQuot S F : UniformSpace.Completion (OSContPreHilbert S))))
  have hrange :
      Set.range (fun F : S.Obs =>
          (osContQuot S F : UniformSpace.Completion (OSContPreHilbert S))) =
        Set.range ((↑) : OSContPreHilbert S → UniformSpace.Completion (OSContPreHilbert S)) := by
    ext x
    constructor
    · rintro ⟨F, rfl⟩; exact ⟨osContQuot S F, rfl⟩
    · rintro ⟨u, rfl⟩
      obtain ⟨F, rfl⟩ := osContQuot_surjective S u
      exact ⟨F, rfl⟩
  rw [hrange]
  exact UniformSpace.Completion.denseRange_coe

def osContVac (S : ContinuousOSSystem) : OSContHilbert S := osContEmbed S S.vac

theorem osContVac_norm (S : ContinuousOSSystem) : ‖osContVac S‖ = 1 := by
  rw [osContVac, osContEmbed_norm, S.osForm_vac, Real.sqrt_one]

def osContPreShiftLM (S : ContinuousOSSystem) (t : ℝ) (ht : 0 ≤ t) :
    OSContPreHilbert S →ₗ[ℝ] OSContPreHilbert S :=
  Submodule.mapQ (osContNull S) (osContNull S) (S.shift t) fun F hF => by
    change S.osForm (S.shift t F) (S.shift t F) = 0
    have hle := S.osForm_shift_le ht F
    have hnn := S.osForm_nonneg (S.shift t F)
    change S.osForm F F = 0 at hF
    linarith

def osContPreShift (S : ContinuousOSSystem) (t : ℝ) (ht : 0 ≤ t) :
    OSContPreHilbert S →L[ℝ] OSContPreHilbert S :=
  (osContPreShiftLM S t ht).mkContinuous 1 fun u => by
    obtain ⟨F, rfl⟩ := osContQuot_surjective S u
    rw [one_mul]
    have hsq : ‖osContQuot S (S.shift t F)‖ ^ 2 ≤ ‖osContQuot S F‖ ^ 2 := by
      rw [osContPreHilbert_norm_sq_quot, osContPreHilbert_norm_sq_quot]
      exact S.osForm_shift_le ht F
    change ‖osContQuot S (S.shift t F)‖ ≤ ‖osContQuot S F‖
    nlinarith [norm_nonneg (osContQuot S (S.shift t F)), norm_nonneg (osContQuot S F)]

@[simp]
lemma osContPreShift_quot (S : ContinuousOSSystem) (t : ℝ) (ht : 0 ≤ t) (F : S.Obs) :
    osContPreShift S t ht (osContQuot S F) = osContQuot S (S.shift t F) := rfl

def osContSemigroup (S : ContinuousOSSystem) (t : ℝ) :
    OSContHilbert S →L[ℝ] OSContHilbert S :=
  if ht : 0 ≤ t then
    { toFun := fun x => (osContPreShift S t ht).completion x
      map_add' := fun x y => (osContPreShift S t ht).completion.map_add x y
      map_smul' := fun c x => (osContPreShift S t ht).completion.map_smul c x
      cont := (osContPreShift S t ht).completion.continuous }
  else
    ContinuousLinearMap.id ℝ (OSContHilbert S)

theorem osContSemigroup_embed (S : ContinuousOSSystem) {t : ℝ} (ht : 0 ≤ t) (F : S.Obs) :
    osContSemigroup S t (osContEmbed S F) = osContEmbed S (S.shift t F) := by
  simp only [osContSemigroup, ht, ↓reduceDIte]
  change (osContPreShift S t ht).completion
      (osContQuot S F : UniformSpace.Completion (OSContPreHilbert S)) =
    (osContQuot S (S.shift t F) : UniformSpace.Completion (OSContPreHilbert S))
  rw [ContinuousLinearMap.completion_apply_coe, osContPreShift_quot]

theorem osContSemigroup_zero (S : ContinuousOSSystem) :
    osContSemigroup S 0 = ContinuousLinearMap.id ℝ (OSContHilbert S) := by
  ext x
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq (osContSemigroup S 0).continuous continuous_id)
    fun u => ?_
  obtain ⟨F, rfl⟩ := osContQuot_surjective S u
  change osContSemigroup S 0 (osContEmbed S F) = osContEmbed S F
  rw [osContSemigroup_embed S le_rfl, S.shift_zero, LinearMap.id_apply]

theorem osContSemigroup_add (S : ContinuousOSSystem) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    osContSemigroup S (s + t) = (osContSemigroup S s).comp (osContSemigroup S t) := by
  ext x
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq (osContSemigroup S (s + t)).continuous
      ((osContSemigroup S s).continuous.comp (osContSemigroup S t).continuous))
    fun u => ?_
  obtain ⟨F, rfl⟩ := osContQuot_surjective S u
  change osContSemigroup S (s + t) (osContEmbed S F) =
    osContSemigroup S s (osContSemigroup S t (osContEmbed S F))
  rw [osContSemigroup_embed S (add_nonneg hs ht), osContSemigroup_embed S ht,
    osContSemigroup_embed S hs, S.shift_add hs ht]

theorem osContSemigroup_vac (S : ContinuousOSSystem) {t : ℝ} (ht : 0 ≤ t) :
    osContSemigroup S t (osContVac S) = osContVac S := by
  rw [osContVac, osContSemigroup_embed S ht, S.shift_vac ht]

theorem osContSemigroup_symm (S : ContinuousOSSystem) {t : ℝ} (ht : 0 ≤ t)
    (x y : OSContHilbert S) :
    inner ℝ (osContSemigroup S t x) y = inner ℝ x (osContSemigroup S t y) := by
  refine UniformSpace.Completion.induction_on₂ x y
    (isClosed_eq
      (Continuous.inner ((osContSemigroup S t).continuous.comp continuous_fst) continuous_snd)
      (Continuous.inner continuous_fst ((osContSemigroup S t).continuous.comp continuous_snd)))
    fun u v => ?_
  obtain ⟨F, rfl⟩ := osContQuot_surjective S u
  obtain ⟨G, rfl⟩ := osContQuot_surjective S v
  change inner ℝ (osContSemigroup S t (osContEmbed S F)) (osContEmbed S G) =
    inner ℝ (osContEmbed S F) (osContSemigroup S t (osContEmbed S G))
  rw [osContSemigroup_embed S ht, osContSemigroup_embed S ht,
    osContEmbed_inner, osContEmbed_inner, S.shift_symm ht]

theorem osContSemigroup_nonneg (S : ContinuousOSSystem) {t : ℝ} (ht : 0 ≤ t)
    (x : OSContHilbert S) :
    0 ≤ inner ℝ x (osContSemigroup S t x) := by
  refine UniformSpace.Completion.induction_on x
    (isClosed_le continuous_const
      (Continuous.inner continuous_id (osContSemigroup S t).continuous))
    fun u => ?_
  obtain ⟨F, rfl⟩ := osContQuot_surjective S u
  change 0 ≤ inner ℝ (osContEmbed S F) (osContSemigroup S t (osContEmbed S F))
  rw [osContSemigroup_embed S ht, osContEmbed_inner]
  exact S.shift_nonneg ht F

theorem osContSemigroup_le_one (S : ContinuousOSSystem) {t : ℝ} (ht : 0 ≤ t)
    (x : OSContHilbert S) :
    inner ℝ x (osContSemigroup S t x) ≤ ‖x‖ ^ 2 := by
  refine UniformSpace.Completion.induction_on x
    (isClosed_le
      (Continuous.inner continuous_id (osContSemigroup S t).continuous)
      (continuous_norm.pow 2))
    fun u => ?_
  obtain ⟨F, rfl⟩ := osContQuot_surjective S u
  change inner ℝ (osContEmbed S F) (osContSemigroup S t (osContEmbed S F)) ≤ ‖osContEmbed S F‖ ^ 2
  rw [osContSemigroup_embed S ht, osContEmbed_inner, osContEmbed_norm_sq]
  exact S.shift_le ht F

theorem osContSemigroup_norm_le (S : ContinuousOSSystem) {t : ℝ} (ht : 0 ≤ t)
    (x : OSContHilbert S) :
    ‖osContSemigroup S t x‖ ≤ ‖x‖ := by
  simpa using pos_selfAdj_opNorm_le (osContSemigroup S t) 1 zero_le_one
    (osContSemigroup_symm S ht) (osContSemigroup_nonneg S ht)
    (fun y => by simpa using osContSemigroup_le_one S ht y) x

theorem hasContinuousGap_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {T : ℝ → (H →L[ℝ] H)} {Ω : H} {Δ : ℝ}
    (hgap : HasContinuousGap T Ω Δ) {t : ℝ} (ht : 0 ≤ t) {ψ : H} (hψ : inner ℝ ψ Ω = 0) :
    ‖T t ψ‖ ≤ Real.exp (-Δ * t) * ‖ψ‖ := by
  rcases hgap with ⟨_, hΩ, _, _, hTΩ, hsymm, hnonneg, _, hspec⟩
  exact pos_selfAdj_vac_perp_norm_le (T t) Ω (Real.exp (-Δ * t)) (Real.exp_pos _).le
    hΩ (hTΩ ht) (hsymm ht) (hnonneg ht) (hspec ht) hψ

theorem hasContinuousGap_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {T : ℝ → (H →L[ℝ] H)} {Ω : H} {Δ : ℝ}
    (hgap : HasContinuousGap T Ω Δ) (u v : H) {t : ℝ} (ht : 0 ≤ t) :
    |inner ℝ u (T t v) - inner ℝ u Ω * inner ℝ Ω v| ≤
      ‖u - inner ℝ u Ω • Ω‖ * ‖v - inner ℝ v Ω • Ω‖ * Real.exp (-Δ * t) := by
  rcases hgap with ⟨_, hΩ, _, _, hTΩ, hsymm, hnonneg, _, hspec⟩
  exact pos_selfAdj_vac_connected_bound (T t) Ω (Real.exp (-Δ * t)) (Real.exp_pos _).le
    hΩ (hTΩ ht) (hsymm ht) (hnonneg ht) (hspec ht) u v

theorem os_continuous_mass_gap_iff_exp_decay (S : ContinuousOSSystem) (Δ : ℝ) :
    HasContinuousGap (osContSemigroup S) (osContVac S) Δ ↔ OSContHasExpDecay S Δ := by
  constructor
  · intro hgap
    refine ⟨hgap.1, fun F G t ht => ?_⟩
    have hbd := hasContinuousGap_bound hgap (osContEmbed S F) (osContEmbed S G) ht
    have hconn :
        inner ℝ (osContEmbed S F) (osContSemigroup S t (osContEmbed S G)) -
          inner ℝ (osContEmbed S F) (osContVac S) * inner ℝ (osContVac S) (osContEmbed S G) =
        OSContConnected S F G t := by
      rw [osContSemigroup_embed S ht, osContVac, osContEmbed_inner, osContEmbed_inner,
        osContEmbed_inner]
      rfl
    have hcenter : ∀ H : S.Obs,
        osContEmbed S H - inner ℝ (osContEmbed S H) (osContVac S) • osContVac S =
          osContEmbed S (osContCenter S H) := by
      intro H
      rw [osContVac, osContEmbed_inner, osContCenter, map_sub, map_smul]
    rw [hconn, hcenter F, hcenter G, osContEmbed_norm, osContEmbed_norm] at hbd
    exact hbd
  · rintro ⟨hΔ, hdec⟩
    refine ⟨hΔ, osContVac_norm S, osContSemigroup_zero S,
      fun hs ht => osContSemigroup_add S hs ht,
      fun ht => osContSemigroup_vac S ht,
      fun ht => osContSemigroup_symm S ht,
      fun ht => osContSemigroup_nonneg S ht,
      fun ht => osContSemigroup_le_one S ht, ?_⟩
    intro t ht
    let P : OSContHilbert S → OSContHilbert S :=
      fun x => x - inner ℝ x (osContVac S) • osContVac S
    have hP_cont : Continuous P := by fun_prop
    have hall : ∀ x : OSContHilbert S,
        inner ℝ (P x) (osContSemigroup S t (P x)) ≤ Real.exp (-Δ * t) * ‖P x‖ ^ 2 := by
      intro x
      refine UniformSpace.Completion.induction_on x
        (isClosed_le
          (Continuous.inner hP_cont ((osContSemigroup S t).continuous.comp hP_cont))
          (continuous_const.mul ((continuous_norm.comp hP_cont).pow 2)))
        fun u => ?_
      obtain ⟨F, rfl⟩ := osContQuot_surjective S u
      change inner ℝ (P (osContEmbed S F)) (osContSemigroup S t (P (osContEmbed S F))) ≤
        Real.exp (-Δ * t) * ‖P (osContEmbed S F)‖ ^ 2
      have hPF : P (osContEmbed S F) = osContEmbed S (osContCenter S F) := by
        dsimp only [P]
        rw [osContVac, osContEmbed_inner, osContCenter, map_sub, map_smul]
      have hΩsq : inner ℝ (osContVac S) (osContVac S) = 1 := by
        rw [real_inner_self_eq_norm_sq, osContVac_norm, one_pow]
      have hconn_eq :
          inner ℝ (P (osContEmbed S F)) (osContSemigroup S t (P (osContEmbed S F))) =
            OSContConnected S F F t := by
        dsimp only [P]
        rw [map_sub, map_smul, osContSemigroup_vac S ht, inner_sub_left, inner_sub_right,
          inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
          real_inner_smul_right, ← osContSemigroup_symm S ht (osContVac S) (osContEmbed S F),
          osContSemigroup_vac S ht,
          real_inner_comm (osContEmbed S F) (osContVac S), hΩsq]
        have h1 : inner ℝ (osContEmbed S F) (osContSemigroup S t (osContEmbed S F)) =
            S.osForm F (S.shift t F) := by
          rw [osContSemigroup_embed S ht, osContEmbed_inner]
        have h2 : inner ℝ (osContEmbed S F) (osContVac S) = S.osForm F S.vac :=
          osContEmbed_inner S F S.vac
        have h3 : S.osForm S.vac F = S.osForm F S.vac := S.osForm_symm S.vac F
        rw [h1, h2, OSContConnected, h3]
        ring
      have hbd := hdec F F ht
      have hsqrt_sq :
          Real.sqrt (S.osForm (osContCenter S F) (osContCenter S F)) *
            Real.sqrt (S.osForm (osContCenter S F) (osContCenter S F)) =
            S.osForm (osContCenter S F) (osContCenter S F) :=
        Real.mul_self_sqrt (S.osForm_nonneg (osContCenter S F))
      rw [hsqrt_sq] at hbd
      rw [hconn_eq, hPF, osContEmbed_norm_sq]
      calc OSContConnected S F F t
          ≤ |OSContConnected S F F t| := le_abs_self _
        _ ≤ S.osForm (osContCenter S F) (osContCenter S F) * Real.exp (-Δ * t) := hbd
        _ = Real.exp (-Δ * t) * S.osForm (osContCenter S F) (osContCenter S F) := mul_comm _ _
    intro ψ hψ
    have hPψ : P ψ = ψ := by dsimp only [P]; rw [hψ, zero_smul, sub_zero]
    simpa only [hPψ] using hall ψ

end ContinuousReconstruction

section LimitPreservation

structure DiscreteOSForm {Obs : Type} [AddCommGroup Obs] [Module ℝ Obs]
    (vac : Obs) (shift : Obs →ₗ[ℝ] Obs) where
  osForm : Obs → Obs → ℝ
  osForm_add_left : ∀ F G H, osForm (F + G) H = osForm F H + osForm G H
  osForm_smul_left : ∀ (c : ℝ) F G, osForm (c • F) G = c * osForm F G
  osForm_symm : ∀ F G, osForm F G = osForm G F
  osForm_nonneg : ∀ F, 0 ≤ osForm F F
  osForm_vac : osForm vac vac = 1
  shift_vac : shift vac = vac
  shift_symm : ∀ F G, osForm (shift F) G = osForm F (shift G)
  shift_nonneg : ∀ F, 0 ≤ osForm F (shift F)
  shift_le : ∀ F, osForm F (shift F) ≤ osForm F F

def DiscreteOSForm.toDiscreteOSSystem {Obs : Type} [AddCommGroup Obs] [Module ℝ Obs]
    {vac : Obs} {shift : Obs →ₗ[ℝ] Obs} (B : DiscreteOSForm vac shift) : DiscreteOSSystem where
  Obs := Obs
  vac := vac
  osForm := B.osForm
  osForm_add_left := B.osForm_add_left
  osForm_smul_left := B.osForm_smul_left
  osForm_symm := B.osForm_symm
  osForm_nonneg := B.osForm_nonneg
  osForm_vac := B.osForm_vac
  shift := shift
  shift_vac := B.shift_vac
  shift_symm := B.shift_symm
  shift_nonneg := B.shift_nonneg
  shift_le := B.shift_le

def DiscreteOSForm.limit {Obs : Type} [AddCommGroup Obs] [Module ℝ Obs]
    {vac : Obs} {shift : Obs →ₗ[ℝ] Obs}
    (B : ℕ → DiscreteOSForm vac shift)
    (B_lim : Obs → Obs → ℝ)
    (hlim : ∀ F G, Tendsto (fun k => (B k).osForm F G) atTop (nhds (B_lim F G))) :
    DiscreteOSForm vac shift where
  osForm := B_lim
  osForm_add_left F G H := by
    have h1 := hlim (F + G) H
    have h2 : Tendsto (fun k => (B k).osForm (F + G) H) atTop (nhds (B_lim F H + B_lim G H)) := by
      simp_rw [fun k => (B k).osForm_add_left F G H]
      exact (hlim F H).add (hlim G H)
    exact tendsto_nhds_unique h1 h2
  osForm_smul_left c F G := by
    have h1 := hlim (c • F) G
    have h2 : Tendsto (fun k => (B k).osForm (c • F) G) atTop (nhds (c * B_lim F G)) := by
      simp_rw [fun k => (B k).osForm_smul_left c F G]
      exact (hlim F G).const_mul c
    exact tendsto_nhds_unique h1 h2
  osForm_symm F G := by
    have h1 := hlim F G
    have h2 : Tendsto (fun k => (B k).osForm F G) atTop (nhds (B_lim G F)) := by
      simp_rw [fun k => (B k).osForm_symm F G]
      exact hlim G F
    exact tendsto_nhds_unique h1 h2
  osForm_nonneg F := ge_of_tendsto' (hlim F F) fun k => (B k).osForm_nonneg F
  osForm_vac := by
    have h1 := hlim vac vac
    have h2 : Tendsto (fun k => (B k).osForm vac vac) atTop (nhds (1 : ℝ)) := by
      simp_rw [fun k => (B k).osForm_vac]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  shift_vac := (B 0).shift_vac
  shift_symm F G := by
    have h1 := hlim (shift F) G
    have h2 : Tendsto (fun k => (B k).osForm (shift F) G) atTop (nhds (B_lim F (shift G))) := by
      simp_rw [fun k => (B k).shift_symm F G]
      exact hlim F (shift G)
    exact tendsto_nhds_unique h1 h2
  shift_nonneg F := ge_of_tendsto' (hlim F (shift F)) fun k => (B k).shift_nonneg F
  shift_le F := le_of_tendsto_of_tendsto' (hlim F (shift F)) (hlim F F) fun k => (B k).shift_le F

theorem os_discrete_limit_preserves_mass_gap
    {Obs : Type} [AddCommGroup Obs] [Module ℝ Obs]
    (vac : Obs) (shift : Obs →ₗ[ℝ] Obs)
    (B : ℕ → DiscreteOSForm vac shift)
    (B_lim : Obs → Obs → ℝ)
    (hlim : ∀ F G, Tendsto (fun k => (B k).osForm F G) atTop (nhds (B_lim F G)))
    (Δ : ℝ)
    (hgap : ∀ k, OSHasExpDecay (B k).toDiscreteOSSystem Δ) :
    HasTransferGap
      (osTransfer (DiscreteOSForm.limit B B_lim hlim).toDiscreteOSSystem)
      (osVac (DiscreteOSForm.limit B B_lim hlim).toDiscreteOSSystem) Δ := by
  let S_lim : DiscreteOSSystem := (DiscreteOSForm.limit B B_lim hlim).toDiscreteOSSystem
  rw [os_discrete_mass_gap_iff_exp_decay]
  refine ⟨(hgap 0).1, fun F G m => ?_⟩
  have hlhs :
      Tendsto (fun k => |OSConnectedTwoPoint (B k).toDiscreteOSSystem F G m|) atTop
        (nhds |OSConnectedTwoPoint S_lim F G m|) := by
    refine Tendsto.abs ?_
    exact (hlim F (shift^[m] G)).sub ((hlim F vac).mul (hlim vac G))
  have hcenter_lim : ∀ H : Obs,
      Tendsto (fun k => Real.sqrt ((B k).toDiscreteOSSystem.osForm
        (osCenter (B k).toDiscreteOSSystem H) (osCenter (B k).toDiscreteOSSystem H)))
        atTop
        (nhds (Real.sqrt (S_lim.osForm (osCenter S_lim H) (osCenter S_lim H)))) := by
    intro H
    have hvar : ∀ k, (B k).toDiscreteOSSystem.osForm
        (osCenter (B k).toDiscreteOSSystem H) (osCenter (B k).toDiscreteOSSystem H) =
        (B k).osForm H H - ((B k).osForm H vac) ^ 2 := fun k =>
      (B k).toDiscreteOSSystem.osForm_center_self H
    have hvar_lim : S_lim.osForm (osCenter S_lim H) (osCenter S_lim H) =
        B_lim H H - (B_lim H vac) ^ 2 :=
      S_lim.osForm_center_self H
    simp_rw [hvar, hvar_lim]
    exact Real.continuous_sqrt.continuousAt.tendsto.comp ((hlim H H).sub ((hlim H vac).pow 2))
  have hrhs :
      Tendsto (fun k =>
          Real.sqrt ((B k).toDiscreteOSSystem.osForm
            (osCenter (B k).toDiscreteOSSystem F) (osCenter (B k).toDiscreteOSSystem F)) *
          Real.sqrt ((B k).toDiscreteOSSystem.osForm
            (osCenter (B k).toDiscreteOSSystem G) (osCenter (B k).toDiscreteOSSystem G)) *
          Real.exp (-Δ * (m : ℝ)))
        atTop
        (nhds (Real.sqrt (S_lim.osForm (osCenter S_lim F) (osCenter S_lim F)) *
          Real.sqrt (S_lim.osForm (osCenter S_lim G) (osCenter S_lim G)) *
          Real.exp (-Δ * (m : ℝ)))) :=
    ((hcenter_lim F).mul (hcenter_lim G)).mul tendsto_const_nhds
  exact le_of_tendsto_of_tendsto' hlhs hrhs fun k => (hgap k).2 F G m

structure ContinuousOSForm {Obs : Type} [AddCommGroup Obs] [Module ℝ Obs]
    (vac : Obs) (shift : ℝ → (Obs →ₗ[ℝ] Obs)) where
  osForm : Obs → Obs → ℝ
  osForm_add_left : ∀ F G H, osForm (F + G) H = osForm F H + osForm G H
  osForm_smul_left : ∀ (c : ℝ) F G, osForm (c • F) G = c * osForm F G
  osForm_symm : ∀ F G, osForm F G = osForm G F
  osForm_nonneg : ∀ F, 0 ≤ osForm F F
  osForm_vac : osForm vac vac = 1
  shift_zero : shift 0 = LinearMap.id
  shift_add : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → ∀ F, shift (s + t) F = shift s (shift t F)
  shift_vac : ∀ {t : ℝ}, 0 ≤ t → shift t vac = vac
  shift_symm : ∀ {t : ℝ}, 0 ≤ t → ∀ F G, osForm (shift t F) G = osForm F (shift t G)
  shift_nonneg : ∀ {t : ℝ}, 0 ≤ t → ∀ F, 0 ≤ osForm F (shift t F)
  shift_le : ∀ {t : ℝ}, 0 ≤ t → ∀ F, osForm F (shift t F) ≤ osForm F F

def ContinuousOSForm.toContinuousOSSystem {Obs : Type} [AddCommGroup Obs] [Module ℝ Obs]
    {vac : Obs} {shift : ℝ → (Obs →ₗ[ℝ] Obs)} (B : ContinuousOSForm vac shift) :
    ContinuousOSSystem where
  Obs := Obs
  vac := vac
  osForm := B.osForm
  osForm_add_left := B.osForm_add_left
  osForm_smul_left := B.osForm_smul_left
  osForm_symm := B.osForm_symm
  osForm_nonneg := B.osForm_nonneg
  osForm_vac := B.osForm_vac
  shift := shift
  shift_zero := B.shift_zero
  shift_add := B.shift_add
  shift_vac := B.shift_vac
  shift_symm := B.shift_symm
  shift_nonneg := B.shift_nonneg
  shift_le := B.shift_le

def ContinuousOSForm.limit {Obs : Type} [AddCommGroup Obs] [Module ℝ Obs]
    {vac : Obs} {shift : ℝ → (Obs →ₗ[ℝ] Obs)}
    (B : ℕ → ContinuousOSForm vac shift)
    (B_lim : Obs → Obs → ℝ)
    (hlim : ∀ F G, Tendsto (fun k => (B k).osForm F G) atTop (nhds (B_lim F G))) :
    ContinuousOSForm vac shift where
  osForm := B_lim
  osForm_add_left F G H := by
    have h1 := hlim (F + G) H
    have h2 : Tendsto (fun k => (B k).osForm (F + G) H) atTop (nhds (B_lim F H + B_lim G H)) := by
      simp_rw [fun k => (B k).osForm_add_left F G H]
      exact (hlim F H).add (hlim G H)
    exact tendsto_nhds_unique h1 h2
  osForm_smul_left c F G := by
    have h1 := hlim (c • F) G
    have h2 : Tendsto (fun k => (B k).osForm (c • F) G) atTop (nhds (c * B_lim F G)) := by
      simp_rw [fun k => (B k).osForm_smul_left c F G]
      exact (hlim F G).const_mul c
    exact tendsto_nhds_unique h1 h2
  osForm_symm F G := by
    have h1 := hlim F G
    have h2 : Tendsto (fun k => (B k).osForm F G) atTop (nhds (B_lim G F)) := by
      simp_rw [fun k => (B k).osForm_symm F G]
      exact hlim G F
    exact tendsto_nhds_unique h1 h2
  osForm_nonneg F := ge_of_tendsto' (hlim F F) fun k => (B k).osForm_nonneg F
  osForm_vac := by
    have h1 := hlim vac vac
    have h2 : Tendsto (fun k => (B k).osForm vac vac) atTop (nhds (1 : ℝ)) := by
      simp_rw [fun k => (B k).osForm_vac]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  shift_zero := (B 0).shift_zero
  shift_add hs ht := (B 0).shift_add hs ht
  shift_vac ht := (B 0).shift_vac ht
  shift_symm {t} ht F G := by
    have h1 := hlim (shift t F) G
    have h2 : Tendsto (fun k => (B k).osForm (shift t F) G) atTop (nhds (B_lim F (shift t G))) := by
      simp_rw [fun k => (B k).shift_symm ht F G]
      exact hlim F (shift t G)
    exact tendsto_nhds_unique h1 h2
  shift_nonneg {t} ht F := ge_of_tendsto' (hlim F (shift t F)) fun k => (B k).shift_nonneg ht F
  shift_le {t} ht F := le_of_tendsto_of_tendsto' (hlim F (shift t F)) (hlim F F) fun k =>
    (B k).shift_le ht F

theorem os_continuous_limit_preserves_mass_gap
    {Obs : Type} [AddCommGroup Obs] [Module ℝ Obs]
    (vac : Obs) (shift : ℝ → (Obs →ₗ[ℝ] Obs))
    (B : ℕ → ContinuousOSForm vac shift)
    (B_lim : Obs → Obs → ℝ)
    (hlim : ∀ F G, Tendsto (fun k => (B k).osForm F G) atTop (nhds (B_lim F G)))
    (Δ : ℝ)
    (hgap : ∀ k, OSContHasExpDecay (B k).toContinuousOSSystem Δ) :
    HasContinuousGap
      (osContSemigroup (ContinuousOSForm.limit B B_lim hlim).toContinuousOSSystem)
      (osContVac (ContinuousOSForm.limit B B_lim hlim).toContinuousOSSystem) Δ := by
  let S_lim : ContinuousOSSystem := (ContinuousOSForm.limit B B_lim hlim).toContinuousOSSystem
  rw [os_continuous_mass_gap_iff_exp_decay]
  refine ⟨(hgap 0).1, fun F G t ht => ?_⟩
  have hlhs :
      Tendsto (fun k => |OSContConnected (B k).toContinuousOSSystem F G t|) atTop
        (nhds |OSContConnected S_lim F G t|) := by
    refine Tendsto.abs ?_
    exact (hlim F (shift t G)).sub ((hlim F vac).mul (hlim vac G))
  have hcenter_lim : ∀ H : Obs,
      Tendsto (fun k => Real.sqrt ((B k).toContinuousOSSystem.osForm
        (osContCenter (B k).toContinuousOSSystem H) (osContCenter (B k).toContinuousOSSystem H)))
        atTop
        (nhds (Real.sqrt (S_lim.osForm (osContCenter S_lim H) (osContCenter S_lim H)))) := by
    intro H
    have hvar : ∀ k, (B k).toContinuousOSSystem.osForm
        (osContCenter (B k).toContinuousOSSystem H) (osContCenter (B k).toContinuousOSSystem H) =
        (B k).osForm H H - ((B k).osForm H vac) ^ 2 := fun k =>
      (B k).toContinuousOSSystem.osForm_center_self H
    have hvar_lim : S_lim.osForm (osContCenter S_lim H) (osContCenter S_lim H) =
        B_lim H H - (B_lim H vac) ^ 2 :=
      S_lim.osForm_center_self H
    simp_rw [hvar, hvar_lim]
    exact Real.continuous_sqrt.continuousAt.tendsto.comp ((hlim H H).sub ((hlim H vac).pow 2))
  have hrhs :
      Tendsto (fun k =>
          Real.sqrt ((B k).toContinuousOSSystem.osForm
            (osContCenter (B k).toContinuousOSSystem F)
            (osContCenter (B k).toContinuousOSSystem F)) *
          Real.sqrt ((B k).toContinuousOSSystem.osForm
            (osContCenter (B k).toContinuousOSSystem G)
            (osContCenter (B k).toContinuousOSSystem G)) *
          Real.exp (-Δ * t))
        atTop
        (nhds (Real.sqrt (S_lim.osForm (osContCenter S_lim F) (osContCenter S_lim F)) *
          Real.sqrt (S_lim.osForm (osContCenter S_lim G) (osContCenter S_lim G)) *
          Real.exp (-Δ * t))) :=
    ((hcenter_lim F).mul (hcenter_lim G)).mul tendsto_const_nhds
  exact le_of_tendsto_of_tendsto' hlhs hrhs fun k => (hgap k).2 F G ht

theorem os_scaling_limit_preserves_mass_gap
    (S_cont : ContinuousOSSystem)
    (S : ℕ → DiscreteOSSystem)
    (ι : ∀ k, S_cont.Obs → (S k).Obs)
    (hι_vac : ∀ k, ι k S_cont.vac = (S k).vac)
    (a : ℕ → ℝ) (ha_pos : ∀ k, 0 < a k) (ha_zero : Tendsto a atTop (nhds 0))
    (m : ℕ → ℝ) (Δ : ℝ) (hΔ : 0 < Δ) (hm_ge : ∀ k, Δ * a k ≤ m k)
    (hgap : ∀ k, OSHasExpDecay (S k) (m k))
    (hconv : ∀ (F G : S_cont.Obs) {t : ℝ}, 0 ≤ t →
      Tendsto (fun k => (S k).osForm (ι k F) ((S k).shift^[Nat.floor (t / a k)] (ι k G)))
        atTop (nhds (S_cont.osForm F (S_cont.shift t G)))) :
    HasContinuousGap (osContSemigroup S_cont) (osContVac S_cont) Δ := by
  rw [os_continuous_mass_gap_iff_exp_decay]
  have hconv0 : ∀ F G : S_cont.Obs,
      Tendsto (fun k => (S k).osForm (ι k F) (ι k G)) atTop (nhds (S_cont.osForm F G)) := by
    intro F G
    have h := hconv F G le_rfl
    have h0 : ∀ k, Nat.floor ((0 : ℝ) / a k) = 0 := fun k => by simp
    simp_rw [h0, Function.iterate_zero_apply] at h
    simpa only [S_cont.shift_zero, LinearMap.id_apply] using h
  have hconv_vac_right : ∀ F : S_cont.Obs,
      Tendsto (fun k => (S k).osForm (ι k F) (S k).vac) atTop
        (nhds (S_cont.osForm F S_cont.vac)) := by
    intro F
    simpa only [hι_vac] using hconv0 F S_cont.vac
  have hconv_vac_left : ∀ G : S_cont.Obs,
      Tendsto (fun k => (S k).osForm (S k).vac (ι k G)) atTop
        (nhds (S_cont.osForm S_cont.vac G)) := by
    intro G
    simpa only [hι_vac] using hconv0 S_cont.vac G
  have hcenter_lim : ∀ H : S_cont.Obs,
      Tendsto (fun k => Real.sqrt ((S k).osForm (osCenter (S k) (ι k H))
        (osCenter (S k) (ι k H))))
        atTop
        (nhds (Real.sqrt (S_cont.osForm (osContCenter S_cont H) (osContCenter S_cont H)))) := by
    intro H
    have hvar : ∀ k, (S k).osForm (osCenter (S k) (ι k H)) (osCenter (S k) (ι k H)) =
        (S k).osForm (ι k H) (ι k H) - ((S k).osForm (ι k H) (S k).vac) ^ 2 := fun k =>
      (S k).osForm_center_self (ι k H)
    have hvar_cont : S_cont.osForm (osContCenter S_cont H) (osContCenter S_cont H) =
        S_cont.osForm H H - (S_cont.osForm H S_cont.vac) ^ 2 :=
      S_cont.osForm_center_self H
    simp_rw [hvar, hvar_cont]
    exact Real.continuous_sqrt.continuousAt.tendsto.comp
      ((hconv0 H H).sub ((hconv_vac_right H).pow 2))
  refine ⟨hΔ, fun F G t ht => ?_⟩
  have hlhs :
      Tendsto (fun k => |OSConnectedTwoPoint (S k) (ι k F) (ι k G) (Nat.floor (t / a k))|)
        atTop (nhds |OSContConnected S_cont F G t|) := by
    refine Tendsto.abs ?_
    exact (hconv F G ht).sub ((hconv_vac_right F).mul (hconv_vac_left G))
  have hexp_lim :
      Tendsto (fun k => Real.exp (-Δ * (t - a k))) atTop (nhds (Real.exp (-Δ * t))) := by
    have harg : Tendsto (fun k => -Δ * (t - a k)) atTop (nhds (-Δ * t)) := by
      have hsub : Tendsto (fun k => t - a k) atTop (nhds (t - 0)) :=
        tendsto_const_nhds.sub ha_zero
      simpa only [sub_zero] using hsub.const_mul (-Δ)
    exact Real.continuous_exp.continuousAt.tendsto.comp harg
  have hrhs :
      Tendsto (fun k =>
          Real.sqrt ((S k).osForm (osCenter (S k) (ι k F)) (osCenter (S k) (ι k F))) *
          Real.sqrt ((S k).osForm (osCenter (S k) (ι k G)) (osCenter (S k) (ι k G))) *
          Real.exp (-Δ * (t - a k)))
        atTop
        (nhds (Real.sqrt (S_cont.osForm (osContCenter S_cont F) (osContCenter S_cont F)) *
          Real.sqrt (S_cont.osForm (osContCenter S_cont G) (osContCenter S_cont G)) *
          Real.exp (-Δ * t))) :=
    ((hcenter_lim F).mul (hcenter_lim G)).mul hexp_lim
  refine le_of_tendsto_of_tendsto' hlhs hrhs fun k => ?_
  have hdec_k := (hgap k).2 (ι k F) (ι k G) (Nat.floor (t / a k))
  have hexp_le : Real.exp (-m k * (Nat.floor (t / a k) : ℝ)) ≤ Real.exp (-Δ * (t - a k)) := by
    apply Real.exp_le_exp.mpr
    have hfl : t / a k < (Nat.floor (t / a k) : ℝ) + 1 := Nat.lt_floor_add_one (t / a k)
    have hmul_a : t - a k ≤ a k * (Nat.floor (t / a k) : ℝ) := by
      have hsub : t / a k - 1 ≤ (Nat.floor (t / a k) : ℝ) := by linarith
      have h := mul_le_mul_of_nonneg_left hsub (ha_pos k).le
      have hne : a k ≠ 0 := ne_of_gt (ha_pos k)
      have hl : a k * (t / a k - 1) = t - a k := by field_simp [hne]
      linarith
    have h1 : Δ * (t - a k) ≤ Δ * (a k * (Nat.floor (t / a k) : ℝ)) :=
      mul_le_mul_of_nonneg_left hmul_a hΔ.le
    have h2 : Δ * a k * (Nat.floor (t / a k) : ℝ) ≤ m k * (Nat.floor (t / a k) : ℝ) :=
      mul_le_mul_of_nonneg_right (hm_ge k) (Nat.cast_nonneg _)
    linarith
  have hfac_nn :
      0 ≤ Real.sqrt ((S k).osForm (osCenter (S k) (ι k F)) (osCenter (S k) (ι k F))) *
        Real.sqrt ((S k).osForm (osCenter (S k) (ι k G)) (osCenter (S k) (ι k G))) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact hdec_k.trans (mul_le_mul_of_nonneg_left hexp_le hfac_nn)

theorem os_scaling_limit_transfer_gap_preserves_mass_gap
    (S_cont : ContinuousOSSystem)
    (S : ℕ → DiscreteOSSystem)
    (ι : ∀ k, S_cont.Obs → (S k).Obs)
    (hι_vac : ∀ k, ι k S_cont.vac = (S k).vac)
    (a : ℕ → ℝ) (ha_pos : ∀ k, 0 < a k) (ha_zero : Tendsto a atTop (nhds 0))
    (m : ℕ → ℝ) (Δ : ℝ) (hΔ : 0 < Δ) (hm_ge : ∀ k, Δ * a k ≤ m k)
    (hgap : ∀ k, HasTransferGap (osTransfer (S k)) (osVac (S k)) (m k))
    (hconv : ∀ (F G : S_cont.Obs) {t : ℝ}, 0 ≤ t →
      Tendsto (fun k => (S k).osForm (ι k F) ((S k).shift^[Nat.floor (t / a k)] (ι k G)))
        atTop (nhds (S_cont.osForm F (S_cont.shift t G)))) :
    HasContinuousGap (osContSemigroup S_cont) (osContVac S_cont) Δ :=
  os_scaling_limit_preserves_mass_gap S_cont S ι hι_vac a ha_pos ha_zero m Δ hΔ hm_ge
    (fun k => (os_discrete_mass_gap_iff_exp_decay (S k) (m k)).mp (hgap k)) hconv

end LimitPreservation

end YMMassGap
end
