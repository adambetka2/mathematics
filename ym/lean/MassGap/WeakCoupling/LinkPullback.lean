module

public import MassGap.WeakCoupling.PointwiseCertificate

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open scoped BigOperators
open Set Filter Topology Real Finset MeasureTheory
open YMMassGap YMMassGap.ScaleAnomaly

namespace YMMassGap.WeakCoupling

variable {l t L T : ℕ} [NeZero l] [NeZero t] [NeZero L] [NeZero T]

def pullLinks (φ : Link4 l t → Link4 L T) (U : Config4 L T) : Config4 l t := fun e => U (φ e)

lemma continuous_pullLinks (φ : Link4 l t → Link4 L T) : Continuous (pullLinks φ) :=
  continuous_pi fun e => continuous_apply (φ e)

lemma pullLinks_update {φ : Link4 l t → Link4 L T} (inj : Function.Injective φ) (U : Config4 L T)
    (e : Link4 l t) (g : SU2) :
    pullLinks φ (Function.update U (φ e) g) = Function.update (pullLinks φ U) e g := by
  funext x
  unfold pullLinks
  by_cases h : x = e
  · subst h
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_of_ne (inj.ne h)]

lemma pullLinks_update_far {φ : Link4 l t → Link4 L T} {e' : Link4 L T} (far : e' ∉ Set.range φ)
    (U : Config4 L T) (g : SU2) : pullLinks φ (Function.update U e' g) = pullLinks φ U := by
  funext x
  unfold pullLinks
  exact Function.update_of_ne (fun h => far ⟨x, h⟩) _ _

theorem link_pull {φ : Link4 l t → Link4 L T} (inj : Function.Injective φ) {e : Link4 l t}
    {a : Fin 3} {g Dg : Config4 l t → ℝ} (h : HasLinkLeftDeriv e a g Dg) :
    HasLinkLeftDeriv (φ e) a (fun U => g (pullLinks φ U)) fun U => Dg (pullLinks φ U) :=
  ⟨h.1.comp (continuous_pullLinks φ), h.2.1.comp (continuous_pullLinks φ), fun U s => by
    simp only [pullLinks_update inj]
    exact h.2.2 (pullLinks φ U) s⟩

theorem link_pull_far {φ : Link4 l t → Link4 L T} {e' : Link4 L T} (far : e' ∉ Set.range φ)
    {a : Fin 3} {g : Config4 l t → ℝ} (cg : Continuous g) :
    HasLinkLeftDeriv e' a (fun U => g (pullLinks φ U)) fun _ => 0 :=
  ⟨cg.comp (continuous_pullLinks φ), continuous_const, fun U s => by
    simp only [pullLinks_update_far far]
    exact hasDerivAt_const s _⟩

def carry (φ : Link4 l t → Link4 L T) (i : Direction l t) : Direction L T := (φ i.1, i.2)

lemma carry_injective {φ : Link4 l t → Link4 L T} (inj : Function.Injective φ) :
    Function.Injective (carry φ) := fun i j h => by
  unfold carry at h
  exact Prod.ext (inj (Prod.mk.inj h).1) (Prod.mk.inj h).2

lemma carry_range {φ : Link4 l t → Link4 L T} {i : Direction L T} :
    i ∈ Set.range (carry φ) ↔ i.1 ∈ Set.range φ :=
  ⟨fun ⟨j, h⟩ => ⟨j.1, congrArg Prod.fst h⟩, fun ⟨e, h⟩ => ⟨(e, i.2), Prod.ext h rfl⟩⟩

def carried (φ : Link4 l t → Link4 L T) (g : Direction l t → Config4 l t → ℝ) (i : Direction L T)
    (U : Config4 L T) : ℝ := Function.extend (carry φ) (fun j => g j (pullLinks φ U)) 0 i

lemma carried_near {φ : Link4 l t → Link4 L T} (inj : Function.Injective φ)
    (g : Direction l t → Config4 l t → ℝ) (j : Direction l t) :
    carried φ g (carry φ j) = fun U => g j (pullLinks φ U) := by
  funext U
  exact (carry_injective inj).extend_apply _ _ j

lemma carried_far {φ : Link4 l t → Link4 L T} (g : Direction l t → Config4 l t → ℝ)
    {i : Direction L T} (far : i ∉ Set.range (carry φ)) : carried φ g i = fun _ => 0 := by
  funext U
  exact Function.extend_apply' _ _ _ far

lemma patch_pull {φ : Link4 l t → Link4 L T} (inj : Function.Injective φ) {χ : Config4 l t → ℝ}
    {Dχ : Direction l t → Config4 l t → ℝ} (h : ∀ i, HasLinkLeftDeriv i.1 i.2 χ (Dχ i))
    (i : Direction L T) :
    HasLinkLeftDeriv i.1 i.2 (fun U => χ (pullLinks φ U)) (carried φ Dχ i) := by
  by_cases near : i ∈ Set.range (carry φ)
  · obtain ⟨j, rfl⟩ := near
    rw [carried_near inj]
    exact link_pull inj (h j)
  · rw [carried_far Dχ near]
    exact link_pull_far (fun r => near (carry_range.mpr r)) (h (default, 0)).1

lemma field_pull {φ : Link4 l t → Link4 L T} (inj : Function.Injective φ)
    {Y DY : Direction l t → Config4 l t → ℝ} (h : ∀ i, HasLinkLeftDeriv i.1 i.2 (Y i) (DY i))
    (i : Direction L T) : HasLinkLeftDeriv i.1 i.2 (carried φ Y i) (carried φ DY i) := by
  by_cases near : i ∈ Set.range (carry φ)
  · obtain ⟨j, rfl⟩ := near
    rw [carried_near inj, carried_near inj]
    exact link_pull inj (h j)
  · rw [carried_far Y near, carried_far DY near]
    exact link_const 0

lemma sum_carry {φ : Link4 l t → Link4 L T} (inj : Function.Injective φ) (g : Direction L T → ℝ)
    (far : ∀ i, i.1 ∉ Set.range φ → g i = 0) : ∑ i, g i = ∑ j, g (carry φ j) :=
  (Fintype.sum_of_injective (carry φ) (carry_injective inj) _ g
    (fun i h => far i fun r => h (carry_range.mpr r)) fun _ => rfl).symm

lemma patchedGain_pull {φ : Link4 l t → Link4 L T} (inj : Function.Injective φ)
    {B₀ : SmoothAction l t} {B : SmoothAction L T} {N₀ : Finset (Direction l t)} {ι : Type*}
    [Fintype ι] (same : ∀ i ∈ N₀, ∀ U, B.D1 (carry φ i) U = B₀.D1 i (pullLinks φ U))
    (χ : ι → Config4 l t → ℝ) (Dχ Y DY : ι → Direction l t → Config4 l t → ℝ) (U : Config4 L T) :
    patchedGain B (N₀.map ⟨carry φ, carry_injective inj⟩) (fun a U => χ a (pullLinks φ U))
      (fun a => carried φ (Dχ a)) (fun a => carried φ (Y a)) (fun a => carried φ (DY a)) U =
      patchedGain B₀ N₀ χ Dχ Y DY (pullLinks φ U) := by
  unfold patchedGain
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun a _ => ?_
  simp only [Function.Embedding.coeFn_mk, carried_near inj, same i hi U]

end YMMassGap.WeakCoupling
