module

public import MassGap.QuantumRigidity.WeakRGBlock4D
public import MassGap.ScaleAnomaly.BareWilsonUV
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open scoped BigOperators
open Set Filter Topology Real Finset MeasureTheory
open YMMassGap YMMassGap.ScaleAnomaly
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice
open YMMassGap.QuantumRigidity.Literal4DWeakRGBlock

namespace YMMassGap.WeakCoupling

def size (g : SU2) : ℝ := √(2 * (1 - SU2.normTrace g))

lemma size_nonneg (g : SU2) : 0 ≤ size g := Real.sqrt_nonneg _

lemma defect_nonneg (g : SU2) : 0 ≤ 2 * (1 - SU2.normTrace g) := by
  have := (abs_le.mp (SU2.abs_normTrace_le_one g)).2; linarith

lemma size_sq (g : SU2) : size g ^ 2 = 2 * (1 - SU2.normTrace g) := Real.sq_sqrt (defect_nonneg g)

lemma size_one : size 1 = 0 := by simp [size, SU2.normTrace_one]

lemma size_inv (g : SU2) : size g⁻¹ = size g := by unfold size; rw [SU2.normTrace_inv]

lemma size_conj (h g : SU2) : size (h * g * h⁻¹) = size g := by unfold size; rw [SU2.normTrace_conj]

lemma size_mul_le (p q : SU2) : size (p * q) ≤ size p + size q := by
  have hp := p.2
  have hq := q.2
  have hP := size_sq p
  have hQ := size_sq q
  have nP := size_nonneg p
  have nQ := size_nonneg q
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have e : SU2.normTrace (p * q) = p.1 0 * q.1 0 - p.1 1 * q.1 1 - p.1 2 * q.1 2 - p.1 3 * q.1 3 := rfl
  have tp : SU2.normTrace p = p.1 0 := rfl
  have tq : SU2.normTrace q = q.1 0 := rfl
  rw [tp] at hP
  rw [tq] at hQ
  set a := (1 - p.1 0) * (1 - q.1 0) + (p.1 1 * q.1 1 + p.1 2 * q.1 2 + p.1 3 * q.1 3) with ha
  have cs : a ^ 2 ≤ (size p * size q) ^ 2 := by
    have l : ((1 - p.1 0) ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 + p.1 3 ^ 2) *
        ((1 - q.1 0) ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 + q.1 3 ^ 2) = (size p * size q) ^ 2 := by
      rw [mul_pow, hP, hQ]
      have x1 : (1 - p.1 0) ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 + p.1 3 ^ 2 = 2 * (1 - p.1 0) := by linarith
      have x2 : (1 - q.1 0) ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 + q.1 3 ^ 2 = 2 * (1 - q.1 0) := by linarith
      rw [x1, x2]
    rw [← l, ha]
    nlinarith [sq_nonneg ((1 - p.1 0) * q.1 1 - p.1 1 * (1 - q.1 0)),
      sq_nonneg ((1 - p.1 0) * q.1 2 - p.1 2 * (1 - q.1 0)),
      sq_nonneg ((1 - p.1 0) * q.1 3 - p.1 3 * (1 - q.1 0)),
      sq_nonneg (p.1 1 * q.1 2 - p.1 2 * q.1 1), sq_nonneg (p.1 1 * q.1 3 - p.1 3 * q.1 1),
      sq_nonneg (p.1 2 * q.1 3 - p.1 3 * q.1 2)]
  have b : a ≤ size p * size q := le_trans (le_abs_self _) (abs_le_of_sq_le_sq cs (by positivity))
  rw [e, add_sq, hP, hQ]
  nlinarith

variable {L T : ℕ} [NeZero L] [NeZero T]

lemma bit_lt (x : Site4 (2 * L) (2 * T)) (μ : Fin 4) : localBit4 x μ = 0 ∨ localBit4 x μ = 1 := by
  fin_cases μ <;> simp only [localBit4] <;> omega

lemma succ_val {n : ℕ} [NeZero n] (a : Fin (2 * n)) (h : a.val % 2 = 0) :
    (finSuccMod a).val = a.val + 1 := by
  change (a.val + 1) % (2 * n) = a.val + 1
  have := a.isLt
  exact Nat.mod_eq_of_lt (by omega)

lemma pred_val {n : ℕ} [NeZero n] (a : Fin (2 * n)) (h : a.val % 2 = 1) :
    (finPredMod a).val = a.val - 1 := by
  change (a.val + 2 * n - 1) % (2 * n) = a.val - 1
  have := a.isLt
  have h1 : a.val + 2 * n - 1 = (a.val - 1) + 2 * n := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

lemma bit_back (x : Site4 (2 * L) (2 * T)) (μ ν : Fin 4) (h : localBit4 x μ = 1) :
    localBit4 (backSite4 x μ) ν = if ν = μ then 0 else localBit4 x ν := by
  fin_cases μ <;> fin_cases ν <;> simp only [localBit4, backSite4, ↓reduceIte] at h ⊢
  all_goals first
    | (rw [pred_val _ h]; omega)
    | rfl

lemma bit_step (x : Site4 (2 * L) (2 * T)) (μ ν : Fin 4) (hne : ν ≠ μ) :
    localBit4 (stepSite4 x μ) ν = localBit4 x ν := by
  fin_cases μ <;> fin_cases ν <;> first | exact absurd rfl hne | rfl

lemma block_back (x : Site4 (2 * L) (2 * T)) (μ : Fin 4) (h : localBit4 x μ = 1) :
    blockSite4 (backSite4 x μ) = blockSite4 x := by
  fin_cases μ <;> simp only [localBit4] at h <;>
    simp only [blockSite4, backSite4, Prod.mk.injEq, Fin.mk.injEq, and_true, true_and] <;>
    rw [pred_val _ h] <;> omega

def cellSum (W : Config4 (2 * L) (2 * T)) (y : Site4 L T) : ℝ :=
  ∑ x : Site4 (2 * L) (2 * T), if blockSite4 x = y then
    ∑ p ∈ plaqPairs4, size (plaquetteHol4 W x p.1 p.2) else 0

lemma cellSum_nonneg (W : Config4 (2 * L) (2 * T)) (y : Site4 L T) : 0 ≤ cellSum W y :=
  Finset.sum_nonneg fun x _ => by
    split_ifs
    · exact Finset.sum_nonneg fun _ _ => size_nonneg _
    · exact le_rfl

lemma plaquette_le (W : Config4 (2 * L) (2 * T)) (x : Site4 (2 * L) (2 * T)) {μ ν : Fin 4}
    (h : μ < ν) : size (plaquetteHol4 W x μ ν) ≤ cellSum W (blockSite4 x) := by
  have hp : (μ, ν) ∈ plaqPairs4 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  obtain ⟨g, hg⟩ : ∃ g : Site4 (2 * L) (2 * T) → ℝ, g = fun x' => if blockSite4 x' = blockSite4 x then
    ∑ p ∈ plaqPairs4, size (plaquetteHol4 W x' p.1 p.2) else 0 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : Fin 4 × Fin 4 → ℝ, k = fun p => size (plaquetteHol4 W x p.1 p.2) := ⟨_, rfl⟩
  have h1 : k (μ, ν) ≤ ∑ p ∈ plaqPairs4, k p :=
    Finset.single_le_sum (fun p _ => by rw [hk]; exact size_nonneg _) hp
  have h2 : g x ≤ ∑ x', g x' := Finset.single_le_sum (fun x' _ => by
    rw [hg]; dsimp only
    split_ifs
    · exact Finset.sum_nonneg fun _ _ => size_nonneg _
    · exact le_rfl) (Finset.mem_univ x)
  have h3 : g x = ∑ p ∈ plaqPairs4, k p := by rw [hg, hk]; exact ite_eq_left rfl
  have h4 : cellSum W (blockSite4 x) = ∑ x', g x' := by rw [hg]; rfl
  rw [h4]
  calc _ = k (μ, ν) := by rw [hk]
    _ ≤ _ := h1
    _ = g x := h3.symm
    _ ≤ _ := h2

def above (x : Site4 (2 * L) (2 * T)) (μ : Fin 4) : Finset (Fin 4) :=
  Finset.univ.filter fun ν => μ < ν ∧ localBit4 x ν = 1

lemma inner_le (W : Config4 (2 * L) (2 * T)) (tree : ∀ e, isBlockTreeLink4 e → W e = 1) :
    ∀ (n : ℕ) (x : Site4 (2 * L) (2 * T)) (μ : Fin 4), localBit4 x μ = 0 → (above x μ).card = n →
      size (W (x, μ)) ≤ n * cellSum W (blockSite4 x) := by
  intro n
  induction n with
  | zero =>
    intro x μ h0 hc
    have ht : isBlockTreeLink4 (x, μ) := ⟨h0, fun ν hν => by
      rcases bit_lt x ν with h | h
      · exact h
      · have : ν ∈ above x μ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hν, h⟩
        rw [Finset.card_eq_zero.mp hc] at this; simp at this⟩
    rw [tree _ ht, size_one]; simp
  | succ n ih =>
    intro x μ h0 hc
    have hne : (above x μ).Nonempty := Finset.card_pos.mp (by omega)
    set ν := (above x μ).max' hne
    have hν := Finset.mem_filter.mp ((above x μ).max'_mem hne)
    have hμν : μ < ν := hν.2.1
    have hb : localBit4 x ν = 1 := hν.2.2
    have top : ∀ κ, ν < κ → localBit4 x κ = 0 := fun κ hκ => by
      rcases bit_lt x κ with h | h
      · exact h
      · exact absurd ((above x μ).le_max' κ
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hμν.trans hκ, h⟩)) (not_le.mpr hκ)
    set y := backSite4 x ν
    have hy : stepSite4 y ν = x := stepSite4_backSite4 x ν
    have t1 : W (y, ν) = 1 := tree _ ⟨by simp [y, bit_back x ν ν hb], fun κ hκ => by
      change localBit4 y κ = 0
      rw [bit_back x ν κ hb, ite_eq_right (ne_of_gt hκ)]; exact top κ hκ⟩
    have t2 : W (stepSite4 y μ, ν) = 1 := tree _ ⟨by
        change localBit4 (stepSite4 y μ) ν = 0
        rw [bit_step y μ ν (ne_of_gt hμν), bit_back x ν ν hb]; simp, fun κ hκ => by
      change localBit4 (stepSite4 y μ) κ = 0
      rw [bit_step y μ κ (ne_of_gt (hμν.trans hκ)), bit_back x ν κ hb, ite_eq_right (ne_of_gt hκ)]
      exact top κ hκ⟩
    have hP : W (x, μ) = (plaquetteHol4 W y μ ν)⁻¹ * W (y, μ) := by
      unfold plaquetteHol4; rw [hy, t1, t2]; group
    have y0 : localBit4 y μ = 0 := by
      rw [bit_back x ν μ hb, ite_eq_right (ne_of_lt hμν)]; exact h0
    have yc : (above y μ).card = n := by
      have : above y μ = (above x μ).erase ν := by
        ext κ
        simp only [above, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        rw [bit_back x ν κ hb]
        by_cases k : κ = ν
        · simp [k]
        · simp [k]
      rw [this, Finset.card_erase_of_mem ((above x μ).max'_mem hne), hc]; rfl
    have hblock : blockSite4 y = blockSite4 x := block_back x ν hb
    have i1 := ih y μ y0 yc
    have i2 := plaquette_le W y hμν
    rw [hblock] at i1 i2
    rw [hP]
    calc _ ≤ size (plaquetteHol4 W y μ ν)⁻¹ + size (W (y, μ)) := size_mul_le _ _
      _ ≤ cellSum W (blockSite4 x) + n * cellSum W (blockSite4 x) := by
          rw [size_inv]; exact add_le_add i2 i1
      _ = _ := by push_cast; ring

lemma inner_le_three (W : Config4 (2 * L) (2 * T)) (tree : ∀ e, isBlockTreeLink4 e → W e = 1)
    (x : Site4 (2 * L) (2 * T)) (μ : Fin 4) (h : localBit4 x μ = 0) :
    size (W (x, μ)) ≤ 3 * cellSum W (blockSite4 x) := by
  refine (inner_le W tree _ x μ h rfl).trans (mul_le_mul_of_nonneg_right ?_ (cellSum_nonneg _ _))
  have : (above x μ).card ≤ 3 := by
    have hs : above x μ ⊆ Finset.univ.erase μ := fun ν hν =>
      Finset.mem_erase.mpr ⟨ne_of_gt (Finset.mem_filter.mp hν).2.1, Finset.mem_univ _⟩
    refine (Finset.card_le_card hs).trans ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
  exact_mod_cast this

def others (x : Site4 (2 * L) (2 * T)) (μ : Fin 4) : Finset (Fin 4) :=
  Finset.univ.filter fun ν => ν ≠ μ ∧ localBit4 x ν = 1

lemma cross_step (a P w b v : SU2) (W : SU2) (h : W = a⁻¹ * P * w * b) :
    size (v⁻¹ * W) ≤ size a + size P + size (v⁻¹ * w) + size b := by
  have e : v⁻¹ * W = v⁻¹ * a⁻¹ * v⁻¹⁻¹ * (v⁻¹ * P * v⁻¹⁻¹) * (v⁻¹ * w) * b := by rw [h]; group
  rw [e]
  calc _ ≤ size (v⁻¹ * a⁻¹ * v⁻¹⁻¹ * (v⁻¹ * P * v⁻¹⁻¹) * (v⁻¹ * w)) + size b := size_mul_le _ _
    _ ≤ size (v⁻¹ * a⁻¹ * v⁻¹⁻¹ * (v⁻¹ * P * v⁻¹⁻¹)) + size (v⁻¹ * w) + size b := by
        gcongr; exact size_mul_le _ _
    _ ≤ size (v⁻¹ * a⁻¹ * v⁻¹⁻¹) + size (v⁻¹ * P * v⁻¹⁻¹) + size (v⁻¹ * w) + size b := by
        gcongr; exact size_mul_le _ _
    _ = _ := by rw [size_conj, size_conj, size_inv]

lemma corner_of_bits (x : Site4 (2 * L) (2 * T)) (h : ∀ ν, localBit4 x ν = 0) :
    liftCorner4 (blockSite4 x) = x := by
  obtain ⟨a, b, c, d⟩ := x
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  simp only [localBit4] at h0 h1 h2 h3
  simp only [liftCorner4, blockSite4, Prod.mk.injEq]
  exact ⟨Fin.ext (by simp; omega), Fin.ext (by simp; omega), Fin.ext (by simp; omega),
    Fin.ext (by simp; omega)⟩

theorem cross_le (W : Config4 (2 * L) (2 * T)) (tree : ∀ e, isBlockTreeLink4 e → W e = 1)
    (V : Config4 L T) :
    ∀ (n : ℕ) (x : Site4 (2 * L) (2 * T)) (μ : Fin 4), localBit4 x μ = 1 → (others x μ).card = n →
      size ((V (blockSite4 x, μ))⁻¹ * W (x, μ)) ≤
        n * (4 * cellSum W (blockSite4 x) + 3 * cellSum W (blockSite4 (stepSite4 x μ))) +
          size ((V (blockSite4 x, μ))⁻¹ * coarseStraightMap4 W (blockSite4 x, μ)) := by
  intro n
  induction n with
  | zero =>
    intro x μ h1 hc
    have zero : ∀ ν, ν ≠ μ → localBit4 x ν = 0 := fun ν hν => by
      rcases bit_lt x ν with h | h
      · exact h
      · have : ν ∈ others x μ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hν, h⟩
        rw [Finset.card_eq_zero.mp hc] at this; simp at this
    set y := backSite4 x μ
    have hy : stepSite4 y μ = x := stepSite4_backSite4 x μ
    have yb : ∀ ν, localBit4 y ν = 0 := fun ν => by
      rw [bit_back x μ ν h1]; split_ifs with k
      · rfl
      · exact zero ν k
    have hyc : liftCorner4 (blockSite4 x) = y := by
      rw [← block_back x μ h1]; exact corner_of_bits y yb
    have ty : W (y, μ) = 1 := tree _ ⟨yb μ, fun κ _ => yb κ⟩
    have e : coarseStraightMap4 W (blockSite4 x, μ) = W (x, μ) := by
      unfold coarseStraightMap4
      dsimp only
      rw [hyc, hy, ty, one_mul]
    rw [e]; simp
  | succ n ih =>
    intro x μ h1 hc
    obtain ⟨ν, hν⟩ := Finset.card_pos.mp (show 0 < (others x μ).card by omega)
    have hν' := Finset.mem_filter.mp hν
    have hne : ν ≠ μ := hν'.2.1
    have hb : localBit4 x ν = 1 := hν'.2.2
    set y := backSite4 x ν
    have hy : stepSite4 y ν = x := stepSite4_backSite4 x ν
    have hblock : blockSite4 y = blockSite4 x := block_back x ν hb
    have y1 : localBit4 y μ = 1 := by rw [bit_back x ν μ hb, ite_eq_right hne.symm]; exact h1
    have yν : localBit4 y ν = 0 := by rw [bit_back x ν ν hb]; simp
    have yc : (others y μ).card = n := by
      have : others y μ = (others x μ).erase ν := by
        ext κ
        simp only [others, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        rw [bit_back x ν κ hb]
        by_cases k : κ = ν
        · simp [k]
        · simp [k]
      rw [this, Finset.card_erase_of_mem hν, hc]; rfl
    have zb : localBit4 (stepSite4 y μ) ν = 0 := by rw [bit_step y μ ν hne]; exact yν
    have zblock : blockSite4 (stepSite4 y μ) = blockSite4 (stepSite4 x μ) := by
      have k : backSite4 (stepSite4 x μ) ν = stepSite4 y μ := by
        have : stepSite4 (stepSite4 y μ) ν = stepSite4 x μ := by rw [stepSite4_comm, hy]
        rw [← this, backSite4_stepSite4]
      rw [← k]; exact block_back _ ν (by rw [bit_step x μ ν hne]; exact hb)
    have ha := inner_le_three W tree y ν yν
    have hbb := inner_le_three W tree (stepSite4 y μ) ν zb
    have hi := ih y μ y1 yc
    rw [hblock] at ha hi
    rw [zblock] at hbb hi
    have main : ∃ P : SU2, size P ≤ cellSum W (blockSite4 x) ∧
        W (x, μ) = (W (y, ν))⁻¹ * P * W (y, μ) * W (stepSite4 y μ, ν) := by
      rcases lt_or_gt_of_ne hne with h | h
      · refine ⟨plaquetteHol4 W y ν μ, by simpa [hblock] using plaquette_le W y h, ?_⟩
        unfold plaquetteHol4; rw [hy]; group
      · refine ⟨(plaquetteHol4 W y μ ν)⁻¹, by
          rw [size_inv]; simpa [hblock] using plaquette_le W y h, ?_⟩
        unfold plaquetteHol4; rw [hy]; group
    obtain ⟨P, hP, hW⟩ := main
    have c := cross_step _ P _ _ (V (blockSite4 x, μ)) _ hW
    push_cast
    linarith

def bits (x : Site4 (2 * L) (2 * T)) : Fin 4 → Fin 2 := fun μ =>
  ⟨localBit4 x μ, by rcases bit_lt x μ with h | h <;> omega⟩

lemma split_injective : Function.Injective fun x : Site4 (2 * L) (2 * T) => (blockSite4 x, bits x) := by
  rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have k0 := congrArg Fin.val (congrFun h2 0)
  have k1 := congrArg Fin.val (congrFun h2 1)
  have k2 := congrArg Fin.val (congrFun h2 2)
  have k3 := congrArg Fin.val (congrFun h2 3)
  simp only [bits, localBit4] at k0 k1 k2 k3
  simp only [blockSite4, Prod.mk.injEq, Fin.mk.injEq] at h1
  obtain ⟨j0, j1, j2, j3⟩ := h1
  simp only [Prod.mk.injEq]
  exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩

lemma sum_block_le (f : Site4 L T → ℝ) (hf : ∀ y, 0 ≤ f y) :
    ∑ x : Site4 (2 * L) (2 * T), f (blockSite4 x) ≤ 16 * ∑ y, f y := by
  classical
  calc ∑ x : Site4 (2 * L) (2 * T), f (blockSite4 x)
      = ∑ z ∈ Finset.univ.image fun x : Site4 (2 * L) (2 * T) => (blockSite4 x, bits x), f z.1 := by
        rw [Finset.sum_image fun _ _ _ _ h => split_injective h]
    _ ≤ ∑ z : Site4 L T × (Fin 4 → Fin 2), f z.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ => hf z.1
    _ = 16 * ∑ y, f y := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
          Finset.prod_const, nsmul_eq_mul, Finset.mul_sum]
        norm_num

lemma block_card (y : Site4 L T) :
    (Finset.univ.filter fun x : Site4 (2 * L) (2 * T) => blockSite4 x = y).card ≤ 16 := by
  classical
  have h := sum_block_le (L := L) (T := T) (fun z => if z = y then 1 else 0) fun z => by
    split_ifs <;> norm_num
  have e : ((Finset.univ.filter fun x : Site4 (2 * L) (2 * T) => blockSite4 x = y).card : ℝ) =
      ∑ x : Site4 (2 * L) (2 * T), if blockSite4 x = y then (1 : ℝ) else 0 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : ((Finset.univ.filter fun x : Site4 (2 * L) (2 * T) => blockSite4 x = y).card : ℝ) ≤ 16 := by
    rw [e]; simpa using h
  exact_mod_cast this

def curvature (W : Config4 (2 * L) (2 * T)) (x : Site4 (2 * L) (2 * T)) : ℝ :=
  ∑ p ∈ plaqPairs4, size (plaquetteHol4 W x p.1 p.2) ^ 2

lemma curvature_nonneg (W : Config4 (2 * L) (2 * T)) (x : Site4 (2 * L) (2 * T)) :
    0 ≤ curvature W x := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma cellSum_sq_le (W : Config4 (2 * L) (2 * T)) (y : Site4 L T) :
    cellSum W y ^ 2 ≤ 96 * ∑ x : Site4 (2 * L) (2 * T), if blockSite4 x = y then curvature W x else 0 := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset (Site4 (2 * L) (2 * T)),
      S = Finset.univ.filter fun x => blockSite4 x = y := ⟨_, rfl⟩
  have e1 : cellSum W y = ∑ x ∈ S, ∑ p ∈ plaqPairs4, size (plaquetteHol4 W x p.1 p.2) := by
    rw [hS, Finset.sum_filter]; rfl
  have e2 : (∑ x : Site4 (2 * L) (2 * T), if blockSite4 x = y then curvature W x else 0) =
      ∑ x ∈ S, curvature W x := by rw [hS, Finset.sum_filter]
  have c1 : (S.card : ℝ) ≤ 16 := by rw [hS]; exact_mod_cast block_card y
  have c2 : plaqPairs4.card = 6 := by decide
  have inner : ∀ x, (∑ p ∈ plaqPairs4, size (plaquetteHol4 W x p.1 p.2)) ^ 2 ≤ 6 * curvature W x := by
    intro x
    have := sq_sum_le_card_mul_sum_sq (s := plaqPairs4) (f := fun p => size (plaquetteHol4 W x p.1 p.2))
    rw [c2] at this; exact_mod_cast this
  rw [e1, e2]
  calc _ ≤ (S.card : ℝ) * ∑ x ∈ S, (∑ p ∈ plaqPairs4, size (plaquetteHol4 W x p.1 p.2)) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ 16 * ∑ x ∈ S, 6 * curvature W x := by
        refine mul_le_mul c1 (Finset.sum_le_sum fun x _ => inner x)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
    _ = _ := by rw [← Finset.mul_sum]; ring

def reference (V : Config4 L T) (e : Link4 (2 * L) (2 * T)) : SU2 :=
  if localBit4 e.1 e.2 = 0 then 1 else V (blockSite4 e.1, e.2)

lemma link_le (W : Config4 (2 * L) (2 * T)) (tree : ∀ e, isBlockTreeLink4 e → W e = 1)
    (V : Config4 L T) (e : Link4 (2 * L) (2 * T)) :
    size ((reference V e)⁻¹ * W e) ≤ 12 * cellSum W (blockSite4 e.1) +
      9 * cellSum W (blockSite4 (stepSite4 e.1 e.2)) +
        size ((V (blockSite4 e.1, e.2))⁻¹ * coarseStraightMap4 W (blockSite4 e.1, e.2)) := by
  obtain ⟨x, μ⟩ := e
  have p1 := cellSum_nonneg W (blockSite4 x)
  have p2 := cellSum_nonneg W (blockSite4 (stepSite4 x μ))
  have p3 := size_nonneg ((V (blockSite4 x, μ))⁻¹ * coarseStraightMap4 W (blockSite4 x, μ))
  unfold reference
  dsimp only
  rcases bit_lt x μ with h | h
  · rw [ite_eq_left h, inv_one, one_mul]
    have := inner_le_three W tree x μ h
    linarith
  · rw [ite_eq_right (by omega)]
    have hc := cross_le W tree V _ x μ h rfl
    have card : ((others x μ).card : ℝ) ≤ 3 := by
      have hs : others x μ ⊆ Finset.univ.erase μ := fun ν hν =>
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hν).2.1, Finset.mem_univ _⟩
      have := Finset.card_le_card hs
      rw [Finset.card_erase_of_mem (Finset.mem_univ _)] at this
      have h3 : (others x μ).card ≤ 3 := by simpa using this
      exact_mod_cast h3
    have := mul_le_mul_of_nonneg_right card
      (show 0 ≤ 4 * cellSum W (blockSite4 x) + 3 * cellSum W (blockSite4 (stepSite4 x μ)) by positivity)
    linarith

theorem energy_controls_links (W : Config4 (2 * L) (2 * T))
    (tree : ∀ e, isBlockTreeLink4 e → W e = 1) (V : Config4 L T) :
    ∑ e, size ((reference V e)⁻¹ * W e) ^ 2 ≤ 4147200 * (∑ x, curvature W x +
      ∑ c, size ((V c)⁻¹ * coarseStraightMap4 W c) ^ 2) := by
  classical
  obtain ⟨D, hD⟩ : ∃ D : Site4 L T → ℝ, D = fun y => cellSum W y ^ 2 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Link4 L T → ℝ, q = fun c => size ((V c)⁻¹ * coarseStraightMap4 W c) ^ 2 :=
    ⟨_, rfl⟩
  have D0 : ∀ y, 0 ≤ D y := fun y => by rw [hD]; exact sq_nonneg _
  have q0 : ∀ c, 0 ≤ q c := fun c => by rw [hq]; exact sq_nonneg _
  have point : ∀ e : Link4 (2 * L) (2 * T), size ((reference V e)⁻¹ * W e) ^ 2 ≤
      432 * D (blockSite4 e.1) + 243 * D (blockSite4 (stepSite4 e.1 e.2)) +
        3 * q (blockSite4 e.1, e.2) := by
    intro e
    have h := pow_le_pow_left₀ (size_nonneg _) (link_le W tree V e) 2
    rw [hD, hq]
    refine h.trans ?_
    dsimp only
    nlinarith [sq_nonneg (12 * cellSum W (blockSite4 e.1) - 9 * cellSum W (blockSite4 (stepSite4 e.1 e.2))),
      sq_nonneg (12 * cellSum W (blockSite4 e.1) -
        size ((V (blockSite4 e.1, e.2))⁻¹ * coarseStraightMap4 W (blockSite4 e.1, e.2))),
      sq_nonneg (9 * cellSum W (blockSite4 (stepSite4 e.1 e.2)) -
        size ((V (blockSite4 e.1, e.2))⁻¹ * coarseStraightMap4 W (blockSite4 e.1, e.2)))]
  have s1 : ∑ e : Link4 (2 * L) (2 * T), D (blockSite4 e.1) ≤ 64 * ∑ y, D y := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    have := sum_block_le D D0
    push_cast; linarith
  have s2 : ∑ e : Link4 (2 * L) (2 * T), D (blockSite4 (stepSite4 e.1 e.2)) ≤ 64 * ∑ y, D y := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have : ∀ μ : Fin 4, ∑ x : Site4 (2 * L) (2 * T), D (blockSite4 (stepSite4 x μ)) ≤ 16 * ∑ y, D y := by
      intro μ
      have inj : Function.Injective fun x : Site4 (2 * L) (2 * T) => stepSite4 x μ :=
        Function.LeftInverse.injective (g := fun x => backSite4 x μ) fun x => backSite4_stepSite4 x μ
      rw [(Finite.injective_iff_bijective.mp inj).sum_comp fun x => D (blockSite4 x)]
      exact sum_block_le D D0
    calc _ ≤ ∑ _μ : Fin 4, 16 * ∑ y, D y := Finset.sum_le_sum fun μ _ => this μ
      _ = _ := by simp; ring
  have s3 : ∑ e : Link4 (2 * L) (2 * T), q (blockSite4 e.1, e.2) ≤ 16 * ∑ c, q c := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type (fun c => q c), Finset.sum_comm (f := fun x y => q (x, y)), Finset.mul_sum]
    exact Finset.sum_le_sum fun μ _ => sum_block_le (fun y => q (y, μ)) fun y => q0 _
  have s4 : ∑ y, D y ≤ 96 * ∑ x, curvature W x := by
    calc _ ≤ ∑ y : Site4 L T, 96 * ∑ x : Site4 (2 * L) (2 * T),
            if blockSite4 x = y then curvature W x else 0 :=
          Finset.sum_le_sum fun y _ => by rw [hD]; exact cellSum_sq_le W y
      _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp
  have C0 : 0 ≤ ∑ x, curvature W x := Finset.sum_nonneg fun x _ => curvature_nonneg W x
  have Q0 : 0 ≤ ∑ c, q c := Finset.sum_nonneg fun c _ => q0 c
  calc _ ≤ ∑ e : Link4 (2 * L) (2 * T), (432 * D (blockSite4 e.1) +
          243 * D (blockSite4 (stepSite4 e.1 e.2)) + 3 * q (blockSite4 e.1, e.2)) :=
        Finset.sum_le_sum fun e _ => point e
    _ = 432 * ∑ e : Link4 (2 * L) (2 * T), D (blockSite4 e.1) +
          243 * ∑ e : Link4 (2 * L) (2 * T), D (blockSite4 (stepSite4 e.1 e.2)) +
            3 * ∑ e : Link4 (2 * L) (2 * T), q (blockSite4 e.1, e.2) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 4147200 * (∑ x, curvature W x + ∑ c, q c) := by linarith
    _ = _ := by rw [hq]

end YMMassGap.WeakCoupling
