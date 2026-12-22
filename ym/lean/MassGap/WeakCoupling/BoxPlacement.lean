module

public import MassGap.WeakCoupling.SliceAction

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open scoped BigOperators
open Set Filter Topology Real Finset MeasureTheory
open YMMassGap YMMassGap.ScaleAnomaly

namespace YMMassGap.WeakCoupling

variable {L T : ℕ} [NeZero L] [NeZero T]

def slide (a : Fin L) (k : Fin 8) : Fin L :=
  ⟨(a.val + k.val + (L - 3)) % L, Nat.mod_lt _ (NeZero.pos L)⟩

lemma slide_injective (hL : 8 ≤ L) (a : Fin L) : Function.Injective (slide a) := by
  intro j k h
  have e : (a.val + j.val + (L - 3)) % L = (a.val + k.val + (L - 3)) % L := congrArg Fin.val h
  have m : (a.val + (L - 3)) + j.val ≡ (a.val + (L - 3)) + k.val [MOD L] := by
    unfold Nat.ModEq
    rw [show a.val + (L - 3) + j.val = a.val + j.val + (L - 3) by omega,
      show a.val + (L - 3) + k.val = a.val + k.val + (L - 3) by omega]
    exact e
  have c := Nat.ModEq.add_left_cancel' _ m
  unfold Nat.ModEq at c
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at c
  exact Fin.ext c

lemma slide_base_injective (k : Fin 8) : Function.Injective fun a : Fin L => slide a k := by
  intro a b h
  have e : (a.val + k.val + (L - 3)) % L = (b.val + k.val + (L - 3)) % L := congrArg Fin.val h
  have m : (k.val + (L - 3)) + a.val ≡ (k.val + (L - 3)) + b.val [MOD L] := by
    unfold Nat.ModEq
    rw [show k.val + (L - 3) + a.val = a.val + k.val + (L - 3) by omega,
      show k.val + (L - 3) + b.val = b.val + k.val + (L - 3) by omega]
    exact e
  have c := Nat.ModEq.add_left_cancel' _ m
  unfold Nat.ModEq at c
  rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at c
  exact Fin.ext c

lemma slide_succ (a : Fin L) {k : Fin 8} (h : k.val < 7) :
    finSuccMod (slide a k) = slide a (finSuccMod k) := by
  apply Fin.ext
  change ((a.val + k.val + (L - 3)) % L + 1) % L = (a.val + (k.val + 1) % 8 + (L - 3)) % L
  rw [Nat.mod_add_mod, Nat.mod_eq_of_lt (show k.val + 1 < 8 by omega)]
  congr 1
  omega

def placeSite (x : Site4 L T) (s : Site4 8 1) : Site4 L T :=
  (slide x.1 s.1, slide x.2.1 s.2.1, slide x.2.2.1 s.2.2.1, x.2.2.2)

def placeLink (x : Site4 L T) (e : Link4 8 1) : Link4 L T := (placeSite x e.1, e.2)

lemma placeSite_injective (hL : 8 ≤ L) (x : Site4 L T) : Function.Injective (placeSite x) := by
  rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
  simp only [placeSite, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, _⟩ := h
  rw [slide_injective hL _ h1, slide_injective hL _ h2, slide_injective hL _ h3,
    Subsingleton.elim d d']

lemma placeLink_injective (hL : 8 ≤ L) (x : Site4 L T) : Function.Injective (placeLink x) := by
  rintro ⟨s, μ⟩ ⟨s', μ'⟩ h
  simp only [placeLink, Prod.mk.injEq] at h
  rw [placeSite_injective hL x h.1, h.2]

lemma placeSite_bijective (s : Site4 8 1) : Function.Bijective fun x : Site4 L T => placeSite x s := by
  rw [← Finite.injective_iff_bijective]
  rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
  simp only [placeSite, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [slide_base_injective _ h1, slide_base_injective _ h2, slide_base_injective _ h3, h4]

lemma sum_place (s : Site4 8 1) (g : Site4 L T → ℝ) : ∑ x, g (placeSite x s) = ∑ z, g z :=
  (placeSite_bijective s).sum_comp g

abbrev Low (s : Site4 8 1) : Prop := s.1.val < 7 ∧ s.2.1.val < 7 ∧ s.2.2.1.val < 7

abbrev Within (s : Site4 8 1) : Prop :=
  (1 ≤ s.1.val ∧ s.1.val ≤ 6) ∧ (1 ≤ s.2.1.val ∧ s.2.1.val ≤ 6) ∧
    (1 ≤ s.2.2.1.val ∧ s.2.2.1.val ≤ 6)

lemma place_step (x : Site4 L T) {s : Site4 8 1} (h : Low s) {μ : Fin 4} (hμ : μ ∈ spaceAxes) :
    stepSite4 (placeSite x s) μ = placeSite x (stepSite4 s μ) := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [spaceAxes, Finset.mem_insert, Finset.mem_singleton] at hμ
  rcases hμ with rfl | rfl | rfl
  · simp only [stepSite4, placeSite, slide_succ _ h1]
  · simp only [stepSite4, placeSite, slide_succ _ h2]
  · simp only [stepSite4, placeSite, slide_succ _ h3]

lemma within_low {s : Site4 8 1} (h : Within s) : Low s := by
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, _, h3⟩ := h
  exact ⟨by omega, by omega, by omega⟩

lemma back_low {s : Site4 8 1} (h : Within s) {μ : Fin 4} (hμ : μ ∈ spaceAxes) :
    Low (backSite4 s μ) := by
  have low : ∀ k : Fin 8, 1 ≤ k.val → k.val ≤ 6 → (finPredMod k).val < 7 := by decide
  obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, c, c'⟩ := h
  simp only [spaceAxes, Finset.mem_insert, Finset.mem_singleton] at hμ
  rcases hμ with rfl | rfl | rfl
  · exact ⟨low _ a a', by simp only [backSite4]; omega, by simp only [backSite4]; omega⟩
  · exact ⟨by simp only [backSite4]; omega, low _ b b', by simp only [backSite4]; omega⟩
  · exact ⟨by simp only [backSite4]; omega, by simp only [backSite4]; omega, low _ c c'⟩

lemma plaquette_pull (x : Site4 L T) {s : Site4 8 1} (h : Low s) {p : Fin 4 × Fin 4}
    (hp : p ∈ spacePairs) (U : Config4 L T) : (plaquetteAction (placeSite x s) p).S U =
      (plaquetteAction s p).S (pullLinks (placeLink x) U) := by
  have ax := pair_axes hp
  rw [plaquetteAction_S, plaquetteAction_S]
  dsimp only
  unfold plaquetteHol4
  rw [place_step x h ax.1, place_step x h ax.2]
  rfl

lemma link_pull_S (x : Site4 L T) (s : Site4 8 1) (μ : Fin 4) (U : Config4 L T) :
    (linkAction (placeSite x s, μ)).S U = (linkAction (s, μ)).S (pullLinks (placeLink x) U) := by
  rw [linkAction_S, linkAction_S]
  rfl

lemma site_pull (x : Site4 L T) {s : Site4 8 1} (h : Low s) (U : Config4 L T) :
    (siteAction (placeSite x s)).S U = (siteAction s).S (pullLinks (placeLink x) U) := by
  change ∑ p ∈ spacePairs, (plaquetteAction _ p).S U + ∑ μ ∈ spaceAxes, 2 * (linkAction (_, μ)).S U +
    2 * (linkAction (_, 3)).S U = ∑ p ∈ spacePairs, (plaquetteAction _ p).S _ +
      ∑ μ ∈ spaceAxes, 2 * (linkAction (_, μ)).S _ + 2 * (linkAction (_, 3)).S _
  rw [Finset.sum_congr rfl fun p hp => plaquette_pull x h hp U]
  simp only [link_pull_S]

lemma step_cancel {x y : Site4 L T} {μ : Fin 4} (h : stepSite4 x μ = stepSite4 y μ) : x = y := by
  rw [← backSite4_stepSite4 x μ, h, backSite4_stepSite4]

theorem placed_force (hL : 8 ≤ L) (x : Site4 L T) {i : Direction 8 1} (hi : Within i.1.1)
    (U : Config4 L T) : (sliceAction L T).D1 (carry (placeLink x) i) U =
      (sliceAction 8 1).D1 i (pullLinks (placeLink x) U) := by
  have inj := placeSite_injective (T := T) hL x
  have reach : ∀ z : Site4 L T, (z = placeSite x i.1.1 ∨
      ∃ μ ∈ spaceAxes, stepSite4 z μ = placeSite x i.1.1) → ∃ s, Low s ∧ placeSite x s = z := by
    rintro z (rfl | ⟨μ, hμ, h⟩)
    · exact ⟨_, within_low hi, rfl⟩
    · refine ⟨backSite4 i.1.1 μ, back_low hi hμ, step_cancel (μ := μ) ?_⟩
      rw [place_step x (back_low hi hμ) hμ, stepSite4_backSite4, h]
  have quiet : ∀ z : Site4 L T, (∀ s, Low s → placeSite x s ≠ z) →
      (siteAction z).D1 (carry (placeLink x) i) U = 0 := by
    intro z hz
    refine congrFun (SmoothAction.free_D1 (e := placeLink x i.1) (siteAction_free ?_ ?_) i.2) U
    · intro h
      obtain ⟨s, low, e⟩ := reach z (Or.inl h)
      exact hz s low e
    · intro μ hμ h
      obtain ⟨s, low, e⟩ := reach z (Or.inr ⟨μ, hμ, h⟩)
      exact hz s low e
  change ∑ z, (siteAction z).D1 (carry (placeLink x) i) U =
    ∑ s, (siteAction s).D1 i (pullLinks (placeLink x) U)
  refine (Fintype.sum_of_injective (placeSite x) inj _ _ (fun z hz => ?_) fun s => ?_).symm
  · exact quiet z fun s _ e => hz ⟨s, e⟩
  · by_cases low : Low s
    · exact (congrFun (SmoothAction.pull_D1 (placeLink_injective hL x) (site_pull x low) i) U).symm
    · rw [quiet (placeSite x s) fun r hr e => low (inj e ▸ hr)]
      refine congrFun (SmoothAction.free_D1 (e := i.1) (siteAction_free ?_ ?_) i.2) _
      · exact fun h => low (h ▸ within_low hi)
      · intro μ hμ h
        have e : s = backSite4 i.1.1 μ := by rw [← h, backSite4_stepSite4]
        exact low (e ▸ back_low hi hμ)

abbrev InCube (s : Site4 8 1) : Prop :=
  (s.1 = 3 ∨ s.1 = 4) ∧ (s.2.1 = 3 ∨ s.2.1 = 4) ∧ (s.2.2.1 = 3 ∨ s.2.2.1 = 4)

def centre : Site4 8 1 := (3, 3, 3, 0)

def cubeLinks : Finset (Link4 8 1) :=
  Finset.univ.filter fun e => e.2 ∈ spaceAxes ∧ InCube e.1 ∧ InCube (stepSite4 e.1 e.2)

def cubeFaces : Finset (Site4 8 1 × (Fin 4 × Fin 4)) :=
  Finset.univ.filter fun q => q.2 ∈ spacePairs ∧ InCube q.1 ∧ InCube (stepSite4 q.1 q.2.1) ∧
    InCube (stepSite4 q.1 q.2.2)

lemma cube_within {s : Site4 8 1} (h : InCube s) : Within s := by
  obtain ⟨a, b, c⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rcases a with a | a <;> rw [a] <;> decide
  · rcases b with b | b <;> rw [b] <;> decide
  · rcases c with c | c <;> rw [c] <;> decide

lemma link_count : ∀ μ ∈ spaceAxes, (Finset.univ.filter fun s : Site4 8 1 =>
    InCube s ∧ InCube (stepSite4 s μ)).card = 4 := by
  decide +kernel

lemma face_count : ∀ p ∈ spacePairs, (Finset.univ.filter fun s : Site4 8 1 =>
    InCube s ∧ InCube (stepSite4 s p.1) ∧ InCube (stepSite4 s p.2)).card = 2 := by
  decide +kernel

lemma sum_cubeLinks (g : Fin 4 → ℝ) : ∑ e ∈ cubeLinks, g e.2 = ∑ μ ∈ spaceAxes, 4 * g μ := by
  unfold cubeLinks
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm,
    ← Finset.sum_subset (Finset.subset_univ spaceAxes) fun μ _ h => Finset.sum_eq_zero fun s _ =>
      ite_eq_right fun k => h k.1]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  simp only [hμ, true_and]
  rw [← Finset.sum_filter, Finset.sum_const, link_count μ hμ, nsmul_eq_mul]
  norm_num

lemma sum_cubeFaces (g : Fin 4 × Fin 4 → ℝ) :
    ∑ q ∈ cubeFaces, g q.2 = ∑ p ∈ spacePairs, 2 * g p := by
  unfold cubeFaces
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm,
    ← Finset.sum_subset (Finset.subset_univ spacePairs) fun p _ h => Finset.sum_eq_zero fun s _ =>
      ite_eq_right fun k => h k.1]
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [hp, true_and]
  rw [← Finset.sum_filter, Finset.sum_const, face_count p hp, nsmul_eq_mul]
  norm_num

lemma mem_cubeLinks {e : Link4 8 1} :
    e ∈ cubeLinks ↔ e.2 ∈ spaceAxes ∧ InCube e.1 ∧ InCube (stepSite4 e.1 e.2) := by
  unfold cubeLinks
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma mem_cubeFaces {q : Site4 8 1 × (Fin 4 × Fin 4)} :
    q ∈ cubeFaces ↔ q.2 ∈ spacePairs ∧ InCube q.1 ∧ InCube (stepSite4 q.1 q.2.1) ∧
      InCube (stepSite4 q.1 q.2.2) := by
  unfold cubeFaces
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

attribute [local irreducible] cubeLinks cubeFaces

def boxAction : SmoothAction 8 1 :=
  ((SmoothAction.sum cubeLinks fun e => (linkAction e).scale (1 / 2)).add
    (SmoothAction.sum cubeFaces fun q => (plaquetteAction q.1 q.2).scale (1 / 2))).add
      ((linkAction (centre, 3)).scale 2)

lemma boxAction_stiffness (U : Config4 8 1) (v : Direction 8 1 → ℝ) :
    boxAction.stiffness U v = ∑ e ∈ cubeLinks, 1 / 2 * (linkAction e).stiffness U v +
      ∑ q ∈ cubeFaces, 1 / 2 * (plaquetteAction q.1 q.2).stiffness U v +
        2 * (linkAction (centre, 3)).stiffness U v := by
  unfold boxAction
  simp only [SmoothAction.stiffness_sum, SmoothAction.stiffness_add, SmoothAction.stiffness_scale]

theorem boxes_share (hL : 8 ≤ L) (U : Config4 L T) (v : Direction L T → ℝ) :
    ∑ x : Site4 L T, boxAction.stiffness (pullLinks (placeLink x) U)
      (fun j => v (carry (placeLink x) j)) = (sliceAction L T).stiffness U v := by
  have link : ∀ (x : Site4 L T) (e : Link4 8 1), (linkAction e).stiffness (pullLinks (placeLink x) U)
      (fun j => v (carry (placeLink x) j)) = (linkAction (placeSite x e.1, e.2)).stiffness U v :=
    fun x e => (SmoothAction.pull_stiffness (placeLink_injective hL x) (link_pull_S x e.1 e.2) U v).symm
  have face : ∀ (x : Site4 L T), ∀ q ∈ cubeFaces,
      (plaquetteAction q.1 q.2).stiffness (pullLinks (placeLink x) U)
        (fun j => v (carry (placeLink x) j)) = (plaquetteAction (placeSite x q.1) q.2).stiffness U v := by
    intro x q hq
    have h := mem_cubeFaces.mp hq
    exact (SmoothAction.pull_stiffness (placeLink_injective hL x)
      (plaquette_pull x (within_low (cube_within h.2.1)) h.1) U v).symm
  have expand : ∀ x : Site4 L T, boxAction.stiffness (pullLinks (placeLink x) U)
      (fun j => v (carry (placeLink x) j)) =
      ∑ e ∈ cubeLinks, 1 / 2 * (linkAction (placeSite x e.1, e.2)).stiffness U v +
        ∑ q ∈ cubeFaces, 1 / 2 * (plaquetteAction (placeSite x q.1) q.2).stiffness U v +
          2 * (linkAction (placeSite x centre, 3)).stiffness U v := by
    intro x
    rw [boxAction_stiffness]
    simp only [link]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl
      (Finset.sum_congr rfl fun q hq => by rw [face x q hq])) rfl
  have p1 : ∑ x : Site4 L T, ∑ e ∈ cubeLinks,
      1 / 2 * (linkAction (placeSite x e.1, e.2)).stiffness U v =
        ∑ x : Site4 L T, ∑ μ ∈ spaceAxes, 2 * (linkAction (x, μ)).stiffness U v := by
    rw [Finset.sum_comm, Finset.sum_comm (t := spaceAxes)]
    refine (Finset.sum_congr rfl fun e _ => sum_place e.1 fun z =>
      1 / 2 * (linkAction (z, e.2)).stiffness U v).trans ?_
    refine (sum_cubeLinks fun μ => ∑ z : Site4 L T, 1 / 2 * (linkAction (z, μ)).stiffness U v).trans ?_
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
  have p2 : ∑ x : Site4 L T, ∑ q ∈ cubeFaces,
      1 / 2 * (plaquetteAction (placeSite x q.1) q.2).stiffness U v =
        ∑ x : Site4 L T, ∑ p ∈ spacePairs, (plaquetteAction x p).stiffness U v := by
    rw [Finset.sum_comm, Finset.sum_comm (t := spacePairs)]
    refine (Finset.sum_congr rfl fun q _ => sum_place q.1 fun z =>
      1 / 2 * (plaquetteAction z q.2).stiffness U v).trans ?_
    refine (sum_cubeFaces fun p => ∑ z : Site4 L T,
      1 / 2 * (plaquetteAction z p).stiffness U v).trans ?_
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
  rw [sliceAction_stiffness, Finset.sum_congr rfl fun x _ => expand x]
  simp only [Finset.sum_add_distrib]
  rw [p1, p2, sum_place centre fun z => 2 * (linkAction (z, 3)).stiffness U v]
  ring

def boxWeight (j : Direction 8 1) : ℝ :=
  if j.1 ∈ cubeLinks then 1 / 4 else if j.1 = (centre, 3) then 1 else 0

lemma boxWeight_nonneg (j : Direction 8 1) : 0 ≤ boxWeight j := by
  unfold boxWeight; split_ifs <;> norm_num

lemma boxWeight_column (μ : Fin 4) (c : Fin 3) : ∑ s : Site4 8 1, boxWeight ((s, μ), c) = 1 := by
  unfold boxWeight
  by_cases h : μ ∈ spaceAxes
  · have e : ∀ s : Site4 8 1, (if (s, μ) ∈ cubeLinks then (1 / 4 : ℝ) else
        if (s, μ) = (centre, 3) then 1 else 0) =
        if InCube s ∧ InCube (stepSite4 s μ) then 1 / 4 else 0 := by
      intro s
      have k : (s, μ) ∈ cubeLinks ↔ InCube s ∧ InCube (stepSite4 s μ) := by
        rw [mem_cubeLinks]; exact and_iff_right h
      have n : ¬(s, μ) = (centre, 3) := fun e => axis_ne h (congrArg Prod.snd e)
      simp only [k, n, ite_false]
    simp_rw [e]
    rw [← Finset.sum_filter, Finset.sum_const, link_count μ h, nsmul_eq_mul]
    norm_num
  · have three : μ = 3 := by revert μ; decide
    subst three
    have e : ∀ s : Site4 8 1, (if (s, (3 : Fin 4)) ∈ cubeLinks then (1 / 4 : ℝ) else
        if (s, (3 : Fin 4)) = (centre, 3) then 1 else 0) = if s = centre then 1 else 0 := by
      intro s
      have k : (s, (3 : Fin 4)) ∉ cubeLinks := fun m => h (mem_cubeLinks.mp m).1
      simp only [k, ite_false, Prod.mk.injEq, and_true]
    simp_rw [e]
    rw [Finset.sum_ite_eq']
    simp

def placedWeight (x : Site4 L T) (j : Direction L T) : ℝ :=
  ∑ s, if placeSite x s = j.1.1 then boxWeight ((s, j.1.2), j.2) else 0

lemma placedWeight_near (hL : 8 ≤ L) (x : Site4 L T) (j : Direction 8 1) :
    placedWeight x (carry (placeLink x) j) = boxWeight j := by
  unfold placedWeight
  rw [Finset.sum_eq_single j.1.1]
  · exact ite_eq_left rfl
  · exact fun s _ ne => ite_eq_right fun h => ne (placeSite_injective hL x h)
  · exact fun h => absurd (Finset.mem_univ _) h

lemma placedWeight_far (x : Site4 L T) {j : Direction L T} (h : j.1 ∉ Set.range (placeLink x)) :
    placedWeight x j = 0 :=
  Finset.sum_eq_zero fun s _ => ite_eq_right fun e => h ⟨(s, j.1.2), Prod.ext e rfl⟩

theorem boxes_cover (j : Direction L T) : ∑ x : Site4 L T, placedWeight x j = 1 := by
  unfold placedWeight
  rw [Finset.sum_comm, ← boxWeight_column j.1.2 j.2]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [sum_place s fun z => if z = j.1.1 then boxWeight ((s, j.1.2), j.2) else 0, Finset.sum_ite_eq']
  simp

end YMMassGap.WeakCoupling
