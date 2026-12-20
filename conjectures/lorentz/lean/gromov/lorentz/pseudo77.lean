module

public import gromov.lorentz.statement
public import gromov.glue
public import gromov.piece_rule
public import gromov.micro
public import gromov.machine
public import gromov.tests

@[expose] public section

/-!
Objective 1, Part B: Pseudo-Euclidean Gromov 77 (infinitesimal inversion + sharp threshold)
for arbitrary constant diagonal unit signatures η (in particular ℝ^{qp, qm}).

Key algebraic insight: for any unit signature η (`η r ^ 2 = 1`), the linear involution
`flipSigCLM η : R q →L[ℝ] R q` satisfies
  variationSig η X (flipSig η ∘ Y) = variation X Y.
Hence every Euclidean translation-invariant solver `S : Machine n q k` immediately upgrades
to a signature-η solver `fromMachineSig η hη S : MachineSig η k` with IDENTICAL regular domain
`S.domain`, yielding `ClassOfSig C (fromMachineSig η hη S) = ClassOf C S` and `InfinitesimalSig η`
with zero loss of regularity. Conversely, the sharp formal-jet obstruction `qp + qm ≤ s_n`
extends directly to `jetVariationSig η`.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets Gromov.Nash Gromov.Universal Gromov.Jets

namespace Gromov.Lorentz

/-! ### 1. Linear signature flip `flipSigCLM` and `MachineSig` construction -/

/-- Continuous linear involution `v ↦ (r ↦ η r * v r)` on `R q`. -/
def flipSigCLM {q : ℕ} (η : Sig q) : R q →L[ℝ] R q :=
  ContinuousLinearMap.pi fun r =>
    η r • (ContinuousLinearMap.proj r : R q →L[ℝ] ℝ)

lemma flipSigCLM_apply {q : ℕ} (η : Sig q) (v : R q) (r : Fin q) :
    flipSigCLM η v r = η r * v r := rfl

lemma flipSig_eq_clm {q : ℕ} (η : Sig q) (v : R q) :
    flipSig η v = flipSigCLM η v := rfl

lemma stdSig_isUnit (qp qm : ℕ) : IsUnitSig (stdSig qp qm) := by
  intro r
  unfold stdSig
  split_ifs <;> norm_num

lemma variationSig_flipSig {n q : ℕ} {η : Sig q} (hη : IsUnitSig η)
    (X Y : R n → R q) {x : R n} (hY : DifferentiableAt ℝ Y x) :
    variationSig η X (fun y => flipSig η (Y y)) x = variation X Y x := by
  have hcomp : fderiv ℝ (fun y => flipSigCLM η (Y y)) x =
      (flipSigCLM η).comp (fderiv ℝ Y x) :=
    ((flipSigCLM η).hasFDerivAt.comp x hY.hasFDerivAt).fderiv
  funext i j
  change ∑ r, η r * (fderiv ℝ X x (basisVector i) r *
      fderiv ℝ (fun y => flipSigCLM η (Y y)) x (basisVector j) r +
      fderiv ℝ X x (basisVector j) r *
      fderiv ℝ (fun y => flipSigCLM η (Y y)) x (basisVector i) r) =
    ∑ r, (fderiv ℝ X x (basisVector i) r * fderiv ℝ Y x (basisVector j) r +
      fderiv ℝ X x (basisVector j) r * fderiv ℝ Y x (basisVector i) r)
  rw [hcomp]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hr : η r * η r = 1 := by simpa [sq] using hη r
  simp only [ContinuousLinearMap.comp_apply, flipSigCLM_apply]
  linear_combination
    (fderiv ℝ X x (basisVector i) r * fderiv ℝ Y x (basisVector j) r +
      fderiv ℝ X x (basisVector j) r * fderiv ℝ Y x (basisVector i) r) * hr

lemma linearizedSig_flipSig {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {η : Sig q} (hη : IsUnitSig η) (X Y : M → R q) (hY : SmoothMap n Y) :
    same (linearizedSig (n := n) η X (fun p => flipSig η (Y p))) (linearized (n := n) X Y) := by
  intro c x hx
  have hdY := (patch_of_map hY c ⟨x, hx⟩).differentiableAt (by simp)
  exact variationSig_flipSig hη (localMap X c) (localMap Y c) hdY

/-- Upgrade any Euclidean `Machine n q k` to a signature-η `MachineSig η k` with the exact same
domain `S.domain`, by post-composing `S.coeff` with `flipSigCLM η`. -/
def fromMachineSig {n q k : ℕ} (η : Sig q) (hη : IsUnitSig η) (S : Machine n q k) :
    MachineSig (n := n) η k where
  domain := S.domain
  coeff := fun z => (flipSigCLM η).comp (S.coeff z)
  isOpen := S.isOpen
  regular := ContDiffOn.clm_comp contDiffOn_const S.regular
  solves := by
    intro X h x hX hdom hh hsym
    let Y : R n → R q := fun y => S.coeff (jet k X y) (jet k h y)
    have hreg_coeff : Reg S.coeff (jet k X x) := S.coeff_reg hdom
    have hregY : Reg Y x :=
      (hreg_coeff.comp (hX.jet_reg k)).bilin (hh.jet_reg k) (ContinuousLinearMap.id ℝ (Coef n q k))
    have hdY : DifferentiableAt ℝ Y x := hregY.atPt.differentiableAt (by simp)
    have h1 := variationSig_flipSig hη X Y hdY
    have h2 : variation X Y x = h x := S.solves hX hdom hh hsym
    exact h1.trans h2

/-- Signature-η `MachineSig` directly from an algebraic inversion `Plan.Inverts A b`. -/
def fromPlanSig {n q : ℕ} (η : Sig q) (hη : IsUnitSig η)
    {A : Plan.System n q} {b : RingX n q} (hA : Plan.Inverts A b) :
    MachineSig (n := n) η (Expr.budget A b) :=
  fromMachineSig η hη (fromPlan hA)

lemma classOfSig_fromMachineSig {n q k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (η : Sig q) (hη : IsUnitSig η) (C : Cover n M) (S : Machine n q k) :
    ClassOfSig C (fromMachineSig η hη S) = Gromov.Lifting.ClassOf C S := rfl

lemma classOfSig_fromPlanSig {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (η : Sig q) (hη : IsUnitSig η) (C : Cover n M) {A : Plan.System n q} {b : RingX n q}
    (hA : Plan.Inverts A b) :
    ClassOfSig C (fromPlanSig η hη hA) = C.admissible b (Expr.budget A b) := by
  ext X
  constructor
  · rintro ⟨hX, h⟩
    refine ⟨hX, fun i => ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact h i y hy trivial
  · rintro ⟨hX, h⟩
    exact ⟨hX, fun i y hy _ => h i _ ⟨y, hy, rfl⟩⟩

/-! ### 2. Infinitesimal inversion `InfinitesimalSig` for any unit signature η -/

theorem infinitesimalSig {n q : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M]
    (η : Sig q) (hη : IsUnitSig η)
    {C : Cover n M} {ρ : Partition n M} {A : Plan.System n q} {b : RingX n q}
    (hρ : Inside ρ C) (hA : Plan.Inverts A b) :
    InfinitesimalSig η n (C.admissible b (Expr.budget A b)) := by
  obtain ⟨a, b', Ω, r, hΩ, hfit, hsol⟩ := infinitesimal hρ hA
  refine ⟨a, b', Ω, fun c w => (flipSigCLM η).comp (r c w),
    fun c => ⟨(hΩ c).1, ContDiffOn.clm_comp contDiffOn_const (hΩ c).2⟩, hfit, ?_⟩
  intro X hX h hh
  obtain ⟨Y, hYsm, hYinv, hYrule⟩ := hsol X hX h hh
  refine ⟨fun p => flipSig η (Y p), ?_, ?_, ?_⟩
  · intro c
    exact (flipSigCLM η).contDiff.comp_contDiffOn (hYsm c)
  · intro c x hx
    exact (linearizedSig_flipSig hη X Y hYsm c hx).trans (hYinv c hx)
  · intro c x hx
    change flipSigCLM η (localMap Y c x) = flipSigCLM η (r c (x, jet a (localMap X c) x) (jet b' (h c) x))
    rw [hYrule c x hx]

/-! ### 3. Sharp obstruction at qp + qm ≤ s_n for arbitrary signature η -/

theorem metric_threshold_sig {n q : ℕ} {U : Type} [Nonempty U]
    {C : Calculus n U ℝ} (hn : 0 < n) (η : Sig q)
    (X : U → Jet n (Fin q) ℝ)
    {D : Op n U (Fin q) (SymSlot n) ℝ} {R : Op n U (SymSlot n) (Fin q) ℝ}
    (lin : LinearizesSig η X D) (hD : Prolonged C D) (hR : Prolonged C R)
    (inv : ∀ x y, D x (R x y) = y) : slots n < q := by
  have : Nonempty (SymSlot n) :=
    Fintype.card_pos_iff.mp (by rw [symSlot_card]; exact slots_pos hn)
  have hd : Loss D 1 := by
    refine hD.loss_of_value 1 ?_
    intro x z t h
    refine Quot.inductionOn t ?_
    rintro ⟨i, j⟩
    have he (r : Fin q) (l : Fin n) : z r (unitMI l) = 0 :=
      h r _ (fun k => by unfold unitMI; split <;> omega)
    rw [lin x z i j]
    simp [jetVariationSig, he]
  have trans : ∀ x r, D x (spike r 0) = 0 := by
    intro x r
    refine hD.translation r ?_ x
    intro y t
    refine Quot.inductionOn t ?_
    rintro ⟨i, j⟩
    have he (l : Fin n) : unitMI l ≠ 0 :=
      fun h => (unitMI_pos l).ne (congrArg toLex h.symm)
    rw [lin y _ i j]
    simp [jetVariationSig, spike, he]
  have bound := strict_threshold hD hR hd inv trans
  rwa [symSlot_card, Fintype.card_fin] at bound

theorem metric_threshold_sig_on_fields {n q : ℕ} {U : Type} [Nonempty U]
    {C : Calculus n U ℝ} (E : Coordinates C) (hn : 0 < n) (η : Sig q)
    (X : U → Jet n (Fin q) ℝ)
    {D : Op n U (Fin q) (SymSlot n) ℝ} {R : Op n U (SymSlot n) (Fin q) ℝ}
    (lin : LinearizesSig η X D) (hD : Prolonged C D) (hR : Prolonged C R)
    (right : ∀ z, Holonomic C z → ∀ x i j,
      jetVariationSig η (X x) (R x (z x)) i j = z x (Sym2.mk i j) 0) :
    slots n < q := by
  have hP := (hD.comp hR).complement
  have eq := zero_on_tests E hP (by
    intro z hz x t
    refine Quot.inductionOn t ?_
    rintro ⟨i, j⟩
    change z x (Sym2.mk i j) 0 - D x (R x (z x)) (Sym2.mk i j) 0 = 0
    rw [lin, right z hz, sub_self])
  exact metric_threshold_sig hn η X lin hD hR (fun x y => (sub_eq_zero.mp (eq x y)).symm)

theorem sharp_obstruction_pseudo_euclidean : SharpObstructionPseudoEuclidean := by
  intro n qp qm hn hle O hO p X ⟨D, R, hlin, hD, hR, hright⟩
  have : Nonempty O := ⟨p⟩
  have hlt : slots n < qp + qm :=
    metric_threshold_sig_on_fields (RealChart.frame hO p) hn (stdSig qp qm) X hlin hD hR hright
  omega

end Gromov.Lorentz
end
