module

public import gromov.local_decomp.conf_seed_aux

@[expose] public section

/-!
Conformal adjoint operator `L_inv` in total-degree jets, `PairLT` off-diagonal indexing,
general Leibniz vanishing `vanishesTo_mul_add`, and exact graph surjectivity
`graph_surjective` for all `n ≥ 3, q = s_n` at total degree `d = n * (n - 1) + 1`.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Matrix
open Filter Metric Set Topology Gromov Gromov.Jets Gromov.Universal Gromov.Targets
  Gromov.LocalDecomp.Conf Gromov.LocalDecomp.ConfCov Gromov.LocalDecomp.ConfSeed
  MvPolynomial Matrix

namespace Gromov.LocalDecomp.ConfGraph

-- ============================================================================
-- Section 1: General Leibniz Vanishing & Degree-Splitting Lemmas
-- ============================================================================

lemma vanishesTo_mul_left {n : ℕ} {k : ℕ} {f g : R n → ℝ}
    (hf : SmoothNear f 0) (hg : SmoothNear g 0)
    (hvf : VanishesTo k f) : VanishesTo k (fun y => f y * g y) := by
  have heq : (fun y => f y * g y) = fun y => g y * f y := funext fun y => mul_comm _ _
  rw [heq]
  exact vanishesTo_mul_right hg hf hvf

/-- General Leibniz vanishing: if `f` vanishes to order `k₁` and `g` vanishes to order `k₂`
at `0`, then `f * g` vanishes to order `k₁ + k₂ + 1` at `0`. -/
theorem vanishesTo_mul_add {n : ℕ} :
    ∀ (m k₁ k₂ : ℕ), k₁ + k₂ = m →
    ∀ {f g : R n → ℝ}, SmoothNear f 0 → SmoothNear g 0 →
      VanishesTo k₁ f → VanishesTo k₂ g →
      VanishesTo (m + 1) (fun y => f y * g y) := by
  intro m
  induction m with
  | zero =>
    intro k₁ k₂ hm f g hf hg hvf hvg
    have hk1 : k₁ = 0 := by omega
    have hk2 : k₂ = 0 := by omega
    subst hk1; subst hk2
    have hf0 : f 0 = 0 := by simpa [iterPartD_zero] using hvf 0 (by simp [deg])
    have hg0 : g 0 = 0 := by simpa [iterPartD_zero] using hvg 0 (by simp [deg])
    rw [vanishesTo_succ_iff (hf.mul hg)]
    refine ⟨by simp [hf0], fun i => ?_⟩
    intro a ha
    have ha0 : a = 0 := by
      ext j
      exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := a)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans ha)
    subst ha0
    rw [iterPartD_zero, partD_mul (hf.at.differentiableAt (by simp))
      (hg.at.differentiableAt (by simp)) i, hf0, hg0]
    ring
  | succ m ih =>
    intro k₁ k₂ hm f g hf hg hvf hvg
    have hf0 : f 0 = 0 := by simpa [iterPartD_zero] using hvf 0 (by simp [deg])
    rw [vanishesTo_succ_iff (hf.mul hg)]
    refine ⟨by simp [hf0], fun i => ?_⟩
    have hev : partD i (fun y => f y * g y) =ᶠ[𝓝 0]
        fun y => partD i f y * g y + f y * partD i g y :=
      (hf.and hg).mono fun _ ⟨hyf, hyg⟩ =>
        partD_mul (hyf.differentiableAt (by simp)) (hyg.differentiableAt (by simp)) i
    rw [vanishesTo_congr hev]
    refine vanishesTo_add ((hf.partD i).mul hg) (hf.mul (hg.partD i)) ?_ ?_
    · cases k₁ with
      | zero =>
        have hk2 : k₂ = m + 1 := by omega
        subst hk2
        exact vanishesTo_mul_right (hf.partD i) hg hvg
      | succ k₁' =>
        exact ih k₁' k₂ (by omega) (hf.partD i) hg (vanishesTo_partD hf hvf i) hvg
    · cases k₂ with
      | zero =>
        have hk1 : k₁ = m + 1 := by omega
        subst hk1
        exact vanishesTo_mul_left hf (hg.partD i) hvf
      | succ k₂' =>
        exact ih k₁ k₂' (by omega) hf (hg.partD i) hvf (vanishesTo_partD hg hvg i)

lemma iterPartD_mul_const_of_vanishes {n : ℕ} {t : ℕ} (ht : 1 ≤ t)
    {u g : R n → ℝ} (hu : SmoothNear u 0) (hg : SmoothNear g 0)
    (hvg : VanishesTo (t - 1) g) {a : MI n} (ha : deg a ≤ t) :
    iterPartD a (fun y => u y * g y) 0 = u 0 * iterPartD a g 0 := by
  let u₀ : R n → ℝ := fun y => u y - u 0
  have hu₀_sm : SmoothNear u₀ 0 := hu.add ((smoothNear_const (-u 0) 0))
  have hu₀_v : VanishesTo 0 u₀ := by
    intro b hb
    have hb0 : b = 0 := by
      ext j
      exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := b)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hb)
    subst hb0
    simp [iterPartD_zero, u₀]
  have hvprod : VanishesTo t (fun y => u₀ y * g y) := by
    have h1 := vanishesTo_mul_add (t - 1) 0 (t - 1) (zero_add _) hu₀_sm hg hu₀_v hvg
    rwa [Nat.sub_add_cancel ht] at h1
  have heq : (fun y => u y * g y) = fun y => u 0 * g y + u₀ y * g y := by
    funext y; simp only [u₀]; ring
  rw [heq, iterPartD_add ((smoothNear_const _ 0).mul hg) (hu₀_sm.mul hg),
    iterPartD_const_mul _ hg, hvprod a ha, add_zero]

lemma iterPartD_sub {n : ℕ} {f g : R n → ℝ} {x : R n}
    (hf : SmoothNear f x) (hg : SmoothNear g x) (a : MI n) :
    iterPartD a (fun y => f y - g y) x = iterPartD a f x - iterPartD a g x := by
  have h1 : (fun y => f y - g y) = fun y => f y + (-1 : ℝ) * g y := by
    funext y; ring
  rw [h1, iterPartD_add hf ((smoothNear_const _ x).mul hg), iterPartD_const_mul _ hg]
  ring

-- ============================================================================
-- Section 2: Off-Diagonal Pairs `PairLT`, `OutIdx`, `L_inv`, and `W_graph`
-- ============================================================================

/-- Strictly ordered pairs `(i, j)` with `i < j` in `Fin n`. -/
abbrev PairLT (n : ℕ) := { p : Fin n × Fin n // p.1.val < p.2.val }

lemma card_pairLT (n : ℕ) : Fintype.card (PairLT n) = slots n - n := by
  let e : SymSlot n ≃ Fin n ⊕ PairLT n :=
    { toFun := fun s =>
        if h : s.out.1 = s.out.2 then Sum.inl s.out.1
        else if hlt : s.out.1.val < s.out.2.val then Sum.inr ⟨(s.out.1, s.out.2), hlt⟩
        else Sum.inr ⟨(s.out.2, s.out.1),
          lt_of_le_of_ne (Nat.not_lt.mp hlt) (fun he => h (Fin.ext he.symm))⟩
      invFun := fun
        | Sum.inl i => Sym2.mk i i
        | Sum.inr p => Sym2.mk p.val.1 p.val.2
      left_inv := fun s => by
        by_cases h : s.out.1 = s.out.2
        · simp only [h, ↓reduceDIte]
          conv_rhs => rw [← Sym2.mk_fst_out_snd_out s, h]
        · simp only [h, ↓reduceDIte]
          by_cases hlt : s.out.1.val < s.out.2.val
          · simp only [hlt, ↓reduceDIte, Sym2.mk_fst_out_snd_out]
          · simp only [hlt, ↓reduceDIte]
            rw [Sym2.eq_swap, Sym2.mk_fst_out_snd_out]
      right_inv := fun x => by
        cases x with
        | inl i =>
          have h := Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out (Sym2.mk i i))
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
        | inr p =>
          have h := Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out (Sym2.mk p.val.1 p.val.2))
          have hp := p.property
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hne : (Sym2.mk p.val.1 p.val.2).out.1 ≠ (Sym2.mk p.val.1 p.val.2).out.2 := by
              rw [h1, h2]; intro he; have := congrArg Fin.val he; omega
            have hlt : (Sym2.mk p.val.1 p.val.2).out.1.val < (Sym2.mk p.val.1 p.val.2).out.2.val := by
              rw [h1, h2]; exact hp
            simp only [hne, hlt, ↓reduceDIte, Sum.inr.injEq]
            exact Subtype.ext (Prod.ext h1 h2)
          · have hne : (Sym2.mk p.val.1 p.val.2).out.1 ≠ (Sym2.mk p.val.1 p.val.2).out.2 := by
              rw [h1, h2]; intro he; have := congrArg Fin.val he; omega
            have hlt : ¬ (Sym2.mk p.val.1 p.val.2).out.1.val < (Sym2.mk p.val.1 p.val.2).out.2.val := by
              rw [h1, h2]; omega
            simp only [hne, hlt, ↓reduceDIte, Sum.inr.injEq]
            exact Subtype.ext (Prod.ext h2 h1) }
  have hcard := Fintype.card_congr e
  rw [symSlot_card, Fintype.card_sum, Fintype.card_fin] at hcard
  omega

/-- Canonical enumeration `PairLT n ≃ Fin (slots n - n)`. -/
def equivPairLT (n : ℕ) : PairLT n ≃ Fin (slots n - n) :=
  Fintype.equivFinOfCardEq (card_pairLT n)

lemma n_le_slots (n : ℕ) : n ≤ slots n := by
  unfold slots
  have h : 2 * n ≤ n * (n + 1) := by have := Nat.le_mul_self n; linarith
  omega

/-- Target coordinate `n + equivPairLT α` in `Fin (slots n)` associated with `α : PairLT n`. -/
def coordOfPair {n : ℕ} (α : PairLT n) : Fin (slots n) :=
  ⟨n + (equivPairLT n α).val, by
    have h1 := (equivPairLT n α).isLt
    have h2 := n_le_slots n
    omega⟩

lemma coordOfPair_ge {n : ℕ} (α : PairLT n) : n ≤ (coordOfPair α).val :=
  Nat.le_add_right n _

lemma coordOfPair_injective (n : ℕ) : Function.Injective (coordOfPair (n := n)) := by
  intro α β h
  have hv : (equivPairLT n α).val = (equivPairLT n β).val := by
    have := congrArg Fin.val h; dsimp [coordOfPair] at this; omega
  exact (equivPairLT n).injective (Fin.ext hv)

/-- Inverse of `coordOfPair` for any `r : Fin (slots n)` with `n ≤ r.val`. -/
def pairOfCoord {n : ℕ} (r : Fin (slots n)) (hr : n ≤ r.val) : PairLT n :=
  (equivPairLT n).symm ⟨r.val - n, by omega⟩

lemma coordOfPair_pairOfCoord {n : ℕ} (r : Fin (slots n)) (hr : n ≤ r.val) :
    coordOfPair (pairOfCoord r hr) = r := by
  apply Fin.ext
  simp [coordOfPair, pairOfCoord]
  omega

lemma pairOfCoord_coordOfPair {n : ℕ} (α : PairLT n) :
    pairOfCoord (coordOfPair α) (coordOfPair_ge α) = α := by
  apply (equivPairLT n).injective
  apply Fin.ext
  simp [coordOfPair, pairOfCoord]

/-- Ordered pair in `PairLT n` for distinct `i ≠ j`. -/
def pairOfNe {n : ℕ} {i j : Fin n} (hij : i ≠ j) : PairLT n :=
  if h : i.val < j.val then ⟨(i, j), h⟩
  else ⟨(j, i), lt_of_le_of_ne (Nat.not_lt.mp h) (fun he => hij (Fin.ext he.symm))⟩

lemma pairOfNe_symm {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    pairOfNe hij.symm = pairOfNe hij := by
  unfold pairOfNe
  by_cases h1 : j.val < i.val
  · have h2 : ¬ i.val < j.val := by omega
    simp [h1, h2]
  · have h2 : i.val < j.val :=
      lt_of_le_of_ne (Nat.not_lt.mp h1) (fun he => hij (Fin.ext he))
    simp [h1, h2]

lemma sym2_mk_pairOfNe {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Sym2.mk (pairOfNe hij).val.1 (pairOfNe hij).val.2 = Sym2.mk i j := by
  unfold pairOfNe
  split_ifs
  · rfl
  · exact Sym2.eq_swap

lemma sym2_out_ne_of_pairLT {n : ℕ} (β : PairLT n) :
    (Sym2.mk β.val.1 β.val.2).out.1 ≠ (Sym2.mk β.val.1 β.val.2).out.2 := by
  have hne : β.val.1 ≠ β.val.2 := fun h => by
    have := congrArg Fin.val h; have := β.property; omega
  rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out (Sym2.mk β.val.1 β.val.2)) with ⟨a, b⟩ | ⟨a, b⟩
  · rw [a, b]; exact hne
  · rw [a, b]; exact hne.symm

lemma pairOfNe_sym2_mk {n : ℕ} (β : PairLT n)
    (h : (Sym2.mk β.val.1 β.val.2).out.1 ≠ (Sym2.mk β.val.1 β.val.2).out.2) :
    pairOfNe h = β := by
  have h1 := sym2_mk_pairOfNe h
  rw [Sym2.mk_fst_out_snd_out] at h1
  rcases Sym2.eq_iff.mp h1 with ⟨a, b⟩ | ⟨a, b⟩
  · exact Subtype.ext (Prod.ext a b)
  · have hp1 := (pairOfNe h).property; have hp2 := β.property
    rw [a, b] at hp1; omega

/-- Graph `(n + 1)`-tuple `I_α = (0, ..., n - 1, coordOfPair α)`. -/
def graphI {n : ℕ} (α : PairLT n) : Fin (n + 1) → Fin (slots n) :=
  Fin.lastCases (coordOfPair α) (fun i => ⟨i.val, lt_of_lt_of_le i.isLt (n_le_slots n)⟩)

/-- Output index set for the invariant conformal adjoint operator `L_inv`. -/
abbrev OutIdx (n d : ℕ) :=
  (Fin (slots n) × TD n (d - 1)) ⊕ TD n d ⊕ ((Fin (n + 1) → Fin (slots n)) × TD n d)

/-- Output vector space for `L_inv`. -/
abbrev WInv (n d : ℕ) := OutIdx n d → ℝ

/-- Symbolic conformal differential rows indexed by `OutIdx n d`. -/
def symRow {n d : ℕ} : OutIdx n d → Row n (slots n)
  | Sum.inl (r, a) => wordD (slots n) (word_exists a.val).choose (F n (slots n) r)
  | Sum.inr (Sum.inl a) => wordD (slots n) (word_exists a.val).choose (confG n (slots n))
  | Sum.inr (Sum.inr (I, a)) => wordD (slots n) (word_exists a.val).choose (normalRow I)

lemma confEquations_wordD {n q : ℕ} (l : List (Fin n)) {w : Row n q}
    (hw : w ∈ confEquations n q) : wordD q l w ∈ confEquations n q := by
  induction l generalizing w with
  | nil => exact hw
  | cons i l ih => exact ih (confEquations_closed n q i w hw)

lemma symRow_mem {n d : ℕ} (idx : OutIdx n d) :
    symRow idx ∈ confEquations n (slots n) := by
  rcases idx with ⟨r, a⟩ | a | ⟨I, a⟩
  · exact confWord_F_mem n (slots n) r _
  · exact confWord_G_mem n (slots n) _
  · exact confEquations_wordD _ (normalRow_mem I)

lemma symRow_bounded {n d : ℕ} (hd : 1 ≤ d) (idx : OutIdx n d) :
    RowBounded (d + 2) d (symRow idx) := by
  rcases idx with ⟨r, a⟩ | a | ⟨I, a⟩
  · have h1 := rowBounded_wordD (word_exists a.val).choose (rowBounded_F (n := n) (q := slots n) r)
    rw [word_exists_length] at h1
    exact rowBounded_mono (by have := a.property; omega) (by have := a.property; omega) h1
  · have h1 := rowBounded_wordD (word_exists a.val).choose (rowBounded_confG (n := n) (q := slots n))
    rw [word_exists_length] at h1
    exact rowBounded_mono (by have := a.property; omega) (by have := a.property; omega) h1
  · have h1 := rowBounded_wordD (word_exists a.val).choose (rowBounded_normalRow I)
    rw [word_exists_length] at h1
    exact rowBounded_mono (by have := a.property; omega) (by have := a.property; omega) h1

/-- Extend a total-degree jet `JetTD n q k` to `Jet n (Fin q) ℝ` by zero outside `TD n k`. -/
def jetOfTD {n q k : ℕ} (Z : JetTD n q k) : Jet n (Fin q) ℝ :=
  fun r a => if h : deg a ≤ k then Z (r, ⟨a, h⟩) else 0

/-- Extend a total-degree density `DensTD n d` to `Slot n → ℝ` by zero outside `TD n d`. -/
def slotOfTD {n d : ℕ} (e : DensTD n d) : Slot n → ℝ :=
  fun t => if h : deg t.2 ≤ d then e (t.1, ⟨t.2, h⟩) else 0

/-- The total-degree invariant conformal adjoint operator `L_inv Z : DensTD n d →ₗ[ℝ] WInv n d`. -/
def LInv {n d : ℕ} (Z : JetTD n (slots n) (d + 2)) : DensTD n d →ₗ[ℝ] WInv n d where
  toFun := fun e idx => atJet (jetOfTD Z) (test (slots n) (slotOfTD e) (symRow idx))
  map_add' := fun e₁ e₂ => by
    funext idx
    have hslot : slotOfTD (e₁ + e₂) = slotOfTD e₁ + slotOfTD e₂ := by
      funext ⟨s, a⟩; simp only [slotOfTD, Pi.add_apply]; split_ifs <;> simp
    have htest : ∀ w : Row n (slots n),
        test (slots n) (slotOfTD e₁ + slotOfTD e₂) w =
        test (slots n) (slotOfTD e₁) w + test (slots n) (slotOfTD e₂) w := by
      intro w
      induction w using Finsupp.induction_linear with
      | zero => simp
      | add u v ihu ihv => simp only [map_add, ihu, ihv]; ring
      | single t f => simp [test_single, mul_add]
    rw [hslot, htest, map_add]; rfl
  map_smul' := fun c e => by
    funext idx
    have hslot : slotOfTD (c • e) = fun t => c * slotOfTD e t := by
      funext ⟨s, a⟩; simp only [slotOfTD, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
    have htest : ∀ w : Row n (slots n),
        test (slots n) (fun t => c * slotOfTD e t) w =
        C c * test (slots n) (slotOfTD e) w := by
      intro w
      induction w using Finsupp.induction_linear with
      | zero => simp
      | add u v ihu ihv => simp only [map_add, ihu, ihv]; ring
      | single t f => simp only [test_single, map_mul]; ring
    rw [hslot, htest, map_mul]
    simp [atJet]

/-- Extract the finite total-degree jet `JetTD n q k` of a smooth map `P` at `0`. -/
def jetTDOfSmooth {n q k : ℕ} (P : R n → R q) : JetTD n q k :=
  fun ra => iterPartD ra.2.val (fun x => P x ra.1) 0

/-- Extract the finite total-degree density `DensTD n d` of a smooth density `e` at `0`. -/
def densTDOfSmooth {n d : ℕ} (e : R n → SymSlot n → ℝ) : DensTD n d :=
  fun sa => iterPartD sa.2.val (fun x => e x sa.1) 0

/-- Smooth evaluation bridge for `LInv`: on any smooth `(P, e)` near `0`, `LInv` computes
the exact `iterPartD` Taylor coefficients of `(adjF, adjG, adjH)`. -/
theorem LInv_eq_smooth {n d : ℕ} (hd : 1 ≤ d)
    {P : R n → R (slots n)} (hP : SmoothNear P 0)
    {e : R n → SymSlot n → ℝ} (he : ∀ s, SmoothNear (fun y => e y s) 0) :
    (∀ r a, LInv (jetTDOfSmooth (k := d + 2) P) (densTDOfSmooth (d := d) e) (Sum.inl (r, a)) =
      iterPartD a.val (adjF P (matOfE e) r) 0) ∧
    (∀ a, LInv (jetTDOfSmooth (k := d + 2) P) (densTDOfSmooth (d := d) e) (Sum.inr (Sum.inl a)) =
      iterPartD a.val (adjG P (matOfE e)) 0) ∧
    (∀ I a, LInv (jetTDOfSmooth (k := d + 2) P) (densTDOfSmooth (d := d) e) (Sum.inr (Sum.inr (I, a))) =
      iterPartD a.val (adjH P (matOfE e) I) 0) := by
  have hZ : ∀ r a, a ≠ 0 → deg a ≤ d + 2 →
      jetOfTD (jetTDOfSmooth (k := d + 2) P) r a = jetAt P 0 r a := by
    intro r a _ ha
    simp [jetOfTD, jetTDOfSmooth, jetAt, ha]
  have hu : ∀ s a, deg a ≤ d →
      slotOfTD (densTDOfSmooth (d := d) e) (s, a) = slotAt e 0 (s, a) := by
    intro s a ha
    simp [slotOfTD, densTDOfSmooth, slotAt, ha]
  have hhe : ∀ᶠ y in 𝓝 (0 : R n), ∀ s, SmoothNear (fun z => e z s) y := by
    rw [Filter.eventually_all]; intro s; exact (he s).eventually
  refine ⟨fun r a => ?_, fun a => ?_, fun I a => ?_⟩
  · change atJet _ (test _ _ (symRow (Sum.inl (r, a)))) = _
    rw [eval_rowBounded_congr hZ hu (symRow_bounded hd _)]
    change evalRow P e (wordD _ (word_exists a.val).choose (F n (slots n) r)) 0 = _
    rw [evalRow_word_iterPartD hP he]
    exact iterPartD_congr_of_ev
      ((hP.eventually.and hhe).mono fun y ⟨hyP, hye⟩ => evalRow_F hyP hye r) a.val
  · change atJet _ (test _ _ (symRow (Sum.inr (Sum.inl a)))) = _
    rw [eval_rowBounded_congr hZ hu (symRow_bounded hd _)]
    change evalRow P e (wordD _ (word_exists a.val).choose (confG n (slots n))) 0 = _
    rw [evalRow_word_iterPartD hP he]
    exact iterPartD_congr_of_ev (hP.eventually.mono fun y hyP => evalRow_confG hyP) a.val
  · change atJet _ (test _ _ (symRow (Sum.inr (Sum.inr (I, a))))) = _
    rw [eval_rowBounded_congr hZ hu (symRow_bounded hd _)]
    change evalRow P e (wordD _ (word_exists a.val).choose (normalRow I)) 0 = _
    rw [evalRow_word_iterPartD hP he]
    exact iterPartD_congr_of_ev
      ((hP.eventually.and hhe).mono fun y ⟨hyP, hye⟩ => evalRow_normalRow hyP hye I) a.val

lemma LInv_eq_poly {n d : ℕ} (hd : 1 ≤ d)
    (Z : JetTD n (slots n) (d + 2)) (e : DensTD n d) :
    (∀ r a, LInv Z e (Sum.inl (r, a)) =
      iterPartD a.val (adjF (polyOfJet Z) (matOfE (polyOfE e)) r) 0) ∧
    (∀ a, LInv Z e (Sum.inr (Sum.inl a)) =
      iterPartD a.val (adjG (polyOfJet Z) (matOfE (polyOfE e))) 0) ∧
    (∀ I a, LInv Z e (Sum.inr (Sum.inr (I, a))) =
      iterPartD a.val (adjH (polyOfJet Z) (matOfE (polyOfE e)) I) 0) := by
  have hZ : ∀ r a, a ≠ 0 → deg a ≤ d + 2 →
      jetOfTD Z r a = jetOfTD (jetTDOfSmooth (k := d + 2) (polyOfJet Z)) r a := by
    intro r a ha0 had
    simp [jetOfTD, jetTDOfSmooth, iterPartD_polyOfJet_zero, ha0, had]
  have hu : ∀ s a, deg a ≤ d →
      slotOfTD e (s, a) = slotOfTD (densTDOfSmooth (d := d) (polyOfE e)) (s, a) := by
    intro s a had
    simp [slotOfTD, densTDOfSmooth, iterPartD_polyOfE_zero, had]
  have heq (idx : OutIdx n d) :
      LInv Z e idx = LInv (jetTDOfSmooth (polyOfJet Z)) (densTDOfSmooth (polyOfE e)) idx :=
    eval_rowBounded_congr hZ hu (symRow_bounded hd idx)
  obtain ⟨hF, hG, hH⟩ := LInv_eq_smooth hd (smoothNear_polyOfJet Z 0) (smoothNear_polyOfE e 0)
  exact ⟨fun r a => (heq _).trans (hF r a),
    fun a => (heq _).trans (hG a),
    fun I a => (heq _).trans (hH I a)⟩

/-- Polynomial differentiability of `LInv (Z + t • H) e` along every line `t : ℝ`. -/
lemma LInv_diff_line {n d : ℕ} (Z H : JetTD n (slots n) (d + 2)) (e : DensTD n d) :
    (∀ idx : OutIdx n d, DifferentiableAt ℝ (fun t : ℝ => LInv (Z + t • H) e idx) 0) ∧
    DifferentiableAt ℝ (fun t : ℝ => LInv (Z + t • H) e) 0 := by
  have hpoly (f : RingX n (slots n)) :
      DifferentiableAt ℝ (fun t : ℝ => atJet (jetOfTD (Z + t • H)) f) 0 := by
    induction f using MvPolynomial.induction_on with
    | C c => simp [atJet]
    | add f g ihf ihg =>
      simp only [map_add]; exact ihf.add ihg
    | mul_X f idx ihf =>
      obtain ⟨r, a⟩ := idx
      simp only [map_mul, atJet, MvPolynomial.eval_X]
      refine ihf.mul ?_
      unfold jetOfTD
      split_ifs with h
      · change DifferentiableAt ℝ (fun t : ℝ => Z (r, ⟨a, h⟩) + t * H (r, ⟨a, h⟩)) 0
        exact (differentiableAt_const _).add (differentiableAt_id.mul (differentiableAt_const _))
      · exact differentiableAt_const 0
  have hcoord (idx : OutIdx n d) :
      DifferentiableAt ℝ (fun t : ℝ => LInv (Z + t • H) e idx) 0 :=
    hpoly (test (slots n) (slotOfTD e) (symRow idx))
  exact ⟨hcoord, differentiableAt_pi.mpr hcoord⟩

/-- Graph output space `WGraph n d` (restricting `F` to `i < n` and `H` to `graphI α`). -/
abbrev WGraph (n d : ℕ) :=
  (Fin n × TD n (d - 1) → ℝ) × (TD n d → ℝ) × (PairLT n × TD n d → ℝ)

/-- Linear projection `πGraph : WInv n d →ₗ[ℝ] WGraph n d`. -/
def πGraph (n d : ℕ) : WInv n d →ₗ[ℝ] WGraph n d where
  toFun := fun w =>
    (fun ia => w (Sum.inl (⟨ia.1.val, lt_of_lt_of_le ia.1.isLt (n_le_slots n)⟩, ia.2)),
     fun a => w (Sum.inr (Sum.inl a)),
     fun αa => w (Sum.inr (Sum.inr (graphI αa.1, αa.2))))
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

/-- Strict dimension gap `dim (DensTD n d) < dim (WGraph n d)` for `n ≥ 3` at `d = n*(n-1)+1`. -/
theorem finrank_lt_WGraph {n : ℕ} (hn : 3 ≤ n) :
    let d := n * (n - 1) + 1
    Module.finrank ℝ (DensTD n d) < Module.finrank ℝ (WGraph n d) := by
  intro d
  have h1 : Module.finrank ℝ (DensTD n d) = slots n * Fintype.card (TD n d) := by
    rw [Module.finrank_pi, Fintype.card_prod, symSlot_card]
  have h2 : Module.finrank ℝ (WGraph n d) =
      n * Fintype.card (TD n (d - 1)) +
      (Fintype.card (TD n d) + (slots n - n) * Fintype.card (TD n d)) := by
    simp only [WGraph, Module.finrank_prod, Module.finrank_pi, Fintype.card_prod,
      Fintype.card_fin, card_pairLT]
  rw [h1, h2]
  have hgap := td_dim_gap hn
  dsimp only at hgap
  have h3 : (slots n - n + 1) * Fintype.card (TD n (n * (n - 1) + 1)) +
        n * Fintype.card (TD n (n * (n - 1) + 1 - 1)) =
      n * Fintype.card (TD n (n * (n - 1) + 1 - 1)) +
        (Fintype.card (TD n (n * (n - 1) + 1)) +
          (slots n - n) * Fintype.card (TD n (n * (n - 1) + 1))) := by ring
  dsimp only [d]
  omega

-- ============================================================================
-- Section 3: Exact Graph Identities & `graph_surjective`
-- ============================================================================

/-- A jet `Z : JetTD n (slots n) (d + 2)` is a graph jet with vanishing 1-jet on the
normal coordinates `r ≥ n`. -/
def IsGraphJet {n d : ℕ} (Z : JetTD n (slots n) (d + 2)) : Prop :=
  (∀ (i : Fin n) (a : TD n (d + 2)),
    Z (⟨i.val, lt_of_lt_of_le i.isLt (n_le_slots n)⟩, a) = if a.val = unitMI i then 1 else 0) ∧
  (∀ (r : Fin (slots n)), n ≤ r.val → ∀ j : Fin n,
    Z (r, ⟨unitMI j, by simp [deg, unitMI]⟩) = 0)

/-- The `m × m` off-diagonal Hessian matrix `M_0(Z)_{α, β} = 2 * ∂_{β.1} ∂_{β.2} f_α(0)`. -/
def graphHessMat {n d : ℕ} (Z : JetTD n (slots n) (d + 2)) :
    Matrix (PairLT n) (PairLT n) ℝ :=
  Matrix.of fun α β =>
    2 * Z (coordOfPair α, ⟨unitMI β.val.1 + unitMI β.val.2, by
      rw [deg_step]; simp [deg, unitMI]⟩)

lemma polyOfJet_add {n q k : ℕ} (Z₁ Z₂ : JetTD n q k) (x : R n) (r : Fin q) :
    polyOfJet (Z₁ + Z₂) x r = polyOfJet Z₁ x r + polyOfJet Z₂ x r := by
  simp only [polyOfJet, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

lemma polyOfJet_smul {n q k : ℕ} (c : ℝ) (Z : JetTD n q k) (x : R n) (r : Fin q) :
    polyOfJet (c • Z) x r = c * polyOfJet Z x r := by
  simp only [polyOfJet, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

lemma polyOfE_add {n d : ℕ} (e₁ e₂ : DensTD n d) (x : R n) (s : SymSlot n) :
    polyOfE (e₁ + e₂) x s = polyOfE e₁ x s + polyOfE e₂ x s := by
  simp only [polyOfE, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => by ring

lemma matOfE_polyOfE_add {n d : ℕ} (e₁ e₂ : DensTD n d) (x : R n) (i j : Fin n) :
    matOfE (polyOfE (e₁ + e₂)) x i j =
      matOfE (polyOfE e₁) x i j + matOfE (polyOfE e₂) x i j := by
  simp only [matOfE, Matrix.of_apply, polyOfE_add]; ring

lemma polyOfJet_graph_coord {n d : ℕ} {Z : JetTD n (slots n) (d + 2)} (hZ : IsGraphJet Z)
    (x : R n) (i : Fin n) :
    polyOfJet Z x ⟨i.val, lt_of_lt_of_le i.isLt (n_le_slots n)⟩ = x i := by
  unfold polyOfJet
  have hu_mem : deg (unitMI i) ≤ d + 2 := by simp [deg, unitMI]
  let ui : TD n (d + 2) := ⟨unitMI i, hu_mem⟩
  rw [Finset.sum_eq_single ui]
  · have hne0 : ui.val ≠ 0 := fun h => by have := congrFun h i; simp [ui, unitMI] at this
    rw [ite_eq_right hne0, hZ.1 i ui, ite_eq_left rfl]
    have hfac : (∏ j : Fin n, ((unitMI i j).factorial : ℝ)) = 1 := by
      refine Finset.prod_eq_one fun j _ => ?_
      by_cases h : j = i
      · subst h; simp [unitMI]
      · simp [unitMI, h]
    have hmono : monoFn (unitMI i) x = x i := by
      unfold monoFn
      rw [Finset.prod_eq_single i]
      · simp [unitMI]
      · intro j _ hji; simp [unitMI, hji]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [show ui.val = unitMI i from rfl, hfac, div_one, one_mul, hmono]
  · intro a _ hai
    split_ifs with h0
    · rfl
    · have hne : a.val ≠ unitMI i := fun h => hai (Subtype.ext h)
      rw [hZ.1 i a, ite_eq_right hne]
      simp
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Exact `adjF`, `adjG`, `adjH` formulas for any graph map `P` (`P x i = x i` for `i < n`). -/
lemma graph_adj_formulas {n : ℕ} {P : R n → R (slots n)} (hP : SmoothNear P 0)
    (hgraph : ∀ x (i : Fin n), P x ⟨i.val, lt_of_lt_of_le i.isLt (n_le_slots n)⟩ = x i)
    {e : R n → SymSlot n → ℝ} (he : ∀ s, SmoothNear (fun y => e y s) 0) :
    (∀ i : Fin n, adjF P (matOfE e) ⟨i.val, lt_of_lt_of_le i.isLt (n_le_slots n)⟩ =ᶠ[𝓝 0]
      fun x => ∑ k : Fin n, partD k (fun y => matOfE e y k i) x) ∧
    (adjG P (matOfE e) =ᶠ[𝓝 0] fun x =>
      (∑ i : Fin n, matOfE e x i i) +
      ∑ α : PairLT n, ∑ k : Fin n, ∑ l : Fin n,
        partD k (fun z => P z (coordOfPair α)) x *
        partD l (fun z => P z (coordOfPair α)) x * matOfE e x k l) ∧
    (∀ α : PairLT n, adjH P (matOfE e) (graphI α) =ᶠ[𝓝 0] fun x =>
      ∑ k : Fin n, ∑ l : Fin n,
        partD k (partD l (fun z => P z (coordOfPair α))) x * matOfE e x k l) := by
  have hdp_coord (i j : Fin n) (x : R n) :
      partD j (fun z => P z ⟨i.val, lt_of_lt_of_le i.isLt (n_le_slots n)⟩) x =
      if j = i then 1 else 0 := by
    have heq : (fun z => P z ⟨i.val, lt_of_lt_of_le i.isLt (n_le_slots n)⟩) = fun z => z i :=
      funext fun z => hgraph z i
    rw [heq]
    have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt (x := x)
    unfold partD
    change (fderiv ℝ (⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)) x) (basisVector j) = _
    rw [hproj.fderiv]
    simp [basisVector, Pi.single_apply, eq_comm]
  have hhe : ∀ᶠ y in 𝓝 (0 : R n), ∀ s, SmoothNear (fun z => e z s) y := by
    rw [Filter.eventually_all]; intro s; exact (he s).eventually
  refine ⟨fun i => Filter.Eventually.of_forall fun x => ?_,
    Filter.Eventually.of_forall fun x => ?_,
    fun α => (hP.eventually.and hhe).mono fun x ⟨hxP, hxe⟩ => ?_⟩
  · unfold adjF
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single i]
    · simp_rw [hdp_coord i i]; simp only [↓reduceIte, mul_one]
    · intro j _ hji
      simp_rw [hdp_coord i j, ite_eq_right hji, mul_zero]
      exact partD_const 0 k x
    · intro h; exact (h (Finset.mem_univ _)).elim
  · -- Split `∑ r : Fin (slots n)` into `r < n` and `r ≥ n` (`coordOfPair α`):
    have hsplit (k l : Fin n) :
        (∑ r : Fin (slots n), partD k (fun z => P z r) x * partD l (fun z => P z r) x) =
        (if k = l then 1 else 0) +
        ∑ α : PairLT n,
          partD k (fun z => P z (coordOfPair α)) x * partD l (fun z => P z (coordOfPair α)) x := by
      let S₁ : Finset (Fin (slots n)) := Finset.univ.filter fun r => r.val < n
      let S₂ : Finset (Fin (slots n)) := Finset.univ.filter fun r => n ≤ r.val
      have hunion : Finset.univ = S₁ ∪ S₂ := by
        ext r; simp only [S₁, S₂, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
          true_and, true_iff]
        omega
      have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      rw [hunion, Finset.sum_union hdisj]
      congr 1
      · have h1 : (∑ r ∈ S₁, partD k (fun z => P z r) x * partD l (fun z => P z r) x) =
            ∑ i : Fin n, (if k = i then 1 else 0) * (if l = i then 1 else 0) := by
          refine Finset.sum_bij (fun r hr => (⟨r.val, (Finset.mem_filter.mp hr).2⟩ : Fin n))
            (fun _ _ => Finset.mem_univ _)
            (fun r₁ _ r₂ _ h => Fin.ext (congrArg (Fin.val (n := n)) h))
            (fun i _ => ⟨⟨i.val, lt_of_lt_of_le i.isLt (n_le_slots n)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
            (fun r hr => by
              have hlt := (Finset.mem_filter.mp hr).2
              have hr_eq : r = ⟨(⟨r.val, hlt⟩ : Fin n).val, lt_of_lt_of_le hlt (n_le_slots n)⟩ :=
                Fin.ext rfl
              conv_lhs => rw [hr_eq]
              rw [hdp_coord, hdp_coord])
        rw [h1, Finset.sum_eq_single k]
        · by_cases hkl : k = l
          · subst hkl; simp
          · simp [hkl, Ne.symm hkl]
        · intro i _ hik; simp [Ne.symm hik]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · refine Finset.sum_bij (fun r hr => pairOfCoord r (Finset.mem_filter.mp hr).2)
          (fun _ _ => Finset.mem_univ _)
          (fun r₁ hr₁ r₂ hr₂ h => by
            have := congrArg coordOfPair h
            rwa [coordOfPair_pairOfCoord, coordOfPair_pairOfCoord] at this)
          (fun α _ => ⟨coordOfPair α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, coordOfPair_ge α⟩,
            pairOfCoord_coordOfPair α⟩)
          (fun r hr => by rw [coordOfPair_pairOfCoord])
    unfold adjG
    have hterm (i j : Fin n) :
        (∑ r : Fin (slots n), partD i (fun z => P z r) x * partD j (fun z => P z r) x) *
          matOfE e x i j =
        (if i = j then 1 else 0) * matOfE e x i j +
        ∑ α : PairLT n,
          partD i (fun z => P z (coordOfPair α)) x *
          partD j (fun z => P z (coordOfPair α)) x * matOfE e x i j := by
      rw [hsplit i j, add_mul, Finset.sum_mul]
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · calc (∑ i : Fin n, ∑ j : Fin n, ∑ α : PairLT n,
            partD i (fun z => P z (coordOfPair α)) x *
            partD j (fun z => P z (coordOfPair α)) x * matOfE e x i j)
          = ∑ i : Fin n, ∑ α : PairLT n, ∑ j : Fin n,
            partD i (fun z => P z (coordOfPair α)) x *
            partD j (fun z => P z (coordOfPair α)) x * matOfE e x i j :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ α : PairLT n, ∑ i : Fin n, ∑ j : Fin n,
            partD i (fun z => P z (coordOfPair α)) x *
            partD j (fun z => P z (coordOfPair α)) x * matOfE e x i j := Finset.sum_comm
  · -- `adjH P (matOfE e) (graphI α) x = evalRow P e (normalRow (graphI α)) x`:
    rw [← evalRow_normalRow hxP hxe (graphI α)]
    unfold normalRow evalRow
    simp only [map_sum, map_smul, smul_eq_mul, map_mul]
    rw [Finset.sum_eq_single (Fin.last n)]
    · have hcof : atJet (jetAt P x) (cof (graphI α) (Fin.last n)) = 1 := by
        unfold cof
        rw [map_mul, map_pow, map_neg, map_one, RingHom.map_det]
        have hsign : (-1 : ℝ) ^ ((Fin.last n : Fin (n + 1)).val + n) = 1 := by
          simp [← two_mul, pow_mul]
        have hmat : (atJet (jetAt P x)).mapMatrix
            (Matrix.of fun (a b : Fin n) => U (graphI α ((Fin.last n).succAbove a)) b) = 1 := by
          ext a b
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, U, atJet,
            MvPolynomial.eval_X, jetAt, Fin.succAbove_last, graphI, Fin.lastCases_castSucc,
            Matrix.one_apply]
          have h0 := iterPartD_step (hxP.pi_coord ⟨a.val, lt_of_lt_of_le a.isLt (n_le_slots n)⟩) 0 b
          rw [zero_add] at h0
          rw [h0, iterPartD_zero, hdp_coord a b x]
          simp [eq_comm]
        rw [hsign, one_mul, hmat, Matrix.det_one]
      rw [hcof, one_mul]
      unfold hessian
      simp only [map_sum, map_smul, smul_eq_mul, map_mul, graphI, Fin.lastCases_last]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      have h2 : atJet (jetAt P x) (rationalTotal (slots n) k (U (coordOfPair α) l)) =
          partD k (partD l (fun z => P z (coordOfPair α))) x := by
        simp only [rationalTotal, Derivation.restrictScalars_apply, U, total_X, atJet,
          MvPolynomial.eval_X, jetAt]
        rw [add_comm, iterPartD_step (hxP.pi_coord (coordOfPair α)),
          show unitMI k = 0 + unitMI k from (zero_add _).symm,
          iterPartD_step ((hxP.pi_coord (coordOfPair α)).partD l), iterPartD_zero]
      rw [h2]
      exact congrArg (_ * ·) (evalRow_weighted P e x k l)
    · intro k _ hk
      have hhess : atJet (jetAt P x) (test (slots n) (slotAt e x)
          (hessian (rationalTotal (slots n)) U Sym2.mk (weighted (slots n)) (graphI α k))) = 0 := by
        refine Fin.lastCases (fun h => (h rfl).elim) (fun i _ => ?_) k hk
        unfold hessian
        simp only [map_sum, map_smul, smul_eq_mul, map_mul, graphI, Fin.lastCases_castSucc]
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        have h0 : atJet (jetAt P x)
            (rationalTotal (slots n) a (U ⟨i.val, lt_of_lt_of_le i.isLt (n_le_slots n)⟩ b)) = 0 := by
          simp only [rationalTotal, Derivation.restrictScalars_apply, U, total_X, atJet,
            MvPolynomial.eval_X, jetAt]
          rw [iterPartD_step (hxP.pi_coord _),
            show unitMI b = 0 + unitMI b from (zero_add _).symm,
            iterPartD_step ((hxP.pi_coord _).partD a), iterPartD_zero]
          have hconst : partD a (fun y => P y ⟨i.val, lt_of_lt_of_le i.isLt (n_le_slots n)⟩) =ᶠ[𝓝 x]
              fun _ => if a = i then 1 else 0 :=
            Filter.Eventually.of_forall fun y => hdp_coord i a y
          rw [partD_congr_of_ev hconst b, partD_const]
        rw [h0, zero_mul]
      rw [hhess, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- `GraphPert H`: perturbation supported exclusively on normal coords `r ≥ n` and `deg ≥ 2`. -/
def GraphPert {n d : ℕ} (H : JetTD n (slots n) (d + 2)) : Prop :=
  ∀ r : Fin (slots n), ∀ a : TD n (d + 2), (r.val < n ∨ deg a.val ≤ 1) → H (r, a) = 0

/-- Explicit directional derivative `dLInv` on the graph projection `πGraph` for a graph jet
`Z_*` and normal perturbation `H` (`GraphPert H`). -/
lemma graph_dLInv_formulas {n d : ℕ} (hd : 1 ≤ d)
    {Z : JetTD n (slots n) (d + 2)} (hZ : IsGraphJet Z)
    {H : JetTD n (slots n) (d + 2)} (hH : GraphPert H)
    (e : DensTD n d) :
    (∀ i a, (πGraph n d (deriv (fun t : ℝ => LInv (Z + t • H) e) 0)).1 (i, a) = 0) ∧
    (∀ a, (πGraph n d (deriv (fun t : ℝ => LInv (Z + t • H) e) 0)).2.1 a =
      2 * ∑ α : PairLT n, ∑ k : Fin n, ∑ l : Fin n,
        iterPartD a.val (fun x =>
          partD k (fun z => polyOfJet Z z (coordOfPair α)) x *
          partD l (fun z => polyOfJet H z (coordOfPair α)) x *
          matOfE (polyOfE e) x k l) 0) ∧
    (∀ α a, (πGraph n d (deriv (fun t : ℝ => LInv (Z + t • H) e) 0)).2.2 (α, a) =
      ∑ k : Fin n, ∑ l : Fin n,
        iterPartD a.val (fun x =>
          partD k (partD l (fun z => polyOfJet H z (coordOfPair α))) x *
          matOfE (polyOfE e) x k l) 0) := by
  have hpi_deriv (idx : OutIdx n d) :
      deriv (fun t : ℝ => LInv (Z + t • H) e) 0 idx =
        deriv (fun t : ℝ => LInv (Z + t • H) e idx) 0 := by
    have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : OutIdx n d => ℝ) idx).hasFDerivAt.comp_hasDerivAt
      0 (LInv_diff_line Z H e).2.hasDerivAt).deriv
    exact h1.symm
  have hgraph_t (t : ℝ) (x : R n) (i : Fin n) :
      polyOfJet (Z + t • H) x ⟨i.val, lt_of_lt_of_le i.isLt (n_le_slots n)⟩ = x i := by
    rw [polyOfJet_add, polyOfJet_smul, polyOfJet_graph_coord hZ]
    have hH0 : polyOfJet H x ⟨i.val, lt_of_lt_of_le i.isLt (n_le_slots n)⟩ = 0 := by
      unfold polyOfJet
      refine Finset.sum_eq_zero fun a _ => ?_
      split_ifs
      · rfl
      · rw [hH _ a (Or.inl i.isLt)]; simp
    rw [hH0, mul_zero, add_zero]
  have hpartD_t (t : ℝ) (α : PairLT n) (k : Fin n) (x : R n) :
      partD k (fun z => polyOfJet (Z + t • H) z (coordOfPair α)) x =
        partD k (fun z => polyOfJet Z z (coordOfPair α)) x +
        t * partD k (fun z => polyOfJet H z (coordOfPair α)) x := by
    have heq : (fun z => polyOfJet (Z + t • H) z (coordOfPair α)) =
        fun z => polyOfJet Z z (coordOfPair α) + t * polyOfJet H z (coordOfPair α) :=
      funext fun z => by rw [polyOfJet_add, polyOfJet_smul]
    rw [heq, partD_add (((smoothNear_polyOfJet Z x).pi_coord _).at.differentiableAt (by simp))
      (((smoothNear_const t x).mul ((smoothNear_polyOfJet H x).pi_coord _)).at.differentiableAt (by simp)),
      partD_const_mul t (((smoothNear_polyOfJet H x).pi_coord _).at.differentiableAt (by simp))]
  have hpartD2_t (t : ℝ) (α : PairLT n) (k l : Fin n) (x : R n) :
      partD k (partD l (fun z => polyOfJet (Z + t • H) z (coordOfPair α))) x =
        partD k (partD l (fun z => polyOfJet Z z (coordOfPair α))) x +
        t * partD k (partD l (fun z => polyOfJet H z (coordOfPair α))) x := by
    have heq : partD l (fun z => polyOfJet (Z + t • H) z (coordOfPair α)) =
        fun z => partD l (fun y => polyOfJet Z y (coordOfPair α)) z +
          t * partD l (fun y => polyOfJet H y (coordOfPair α)) z :=
      funext fun z => hpartD_t t α l z
    rw [heq, partD_add ((((smoothNear_polyOfJet Z x).pi_coord _).partD l).at.differentiableAt (by simp))
      (((smoothNear_const t x).mul (((smoothNear_polyOfJet H x).pi_coord _).partD l)).at.differentiableAt (by simp)),
      partD_const_mul t ((((smoothNear_polyOfJet H x).pi_coord _).partD l).at.differentiableAt (by simp))]
  refine ⟨fun i a => ?_, fun a => ?_, fun α a => ?_⟩
  · change deriv (fun t : ℝ => LInv (Z + t • H) e) 0 _ = 0
    rw [hpi_deriv]
    have hconst : (fun t : ℝ => LInv (Z + t • H) e (Sum.inl (⟨i.val, lt_of_lt_of_le i.isLt (n_le_slots n)⟩, a))) =
        fun _ => iterPartD a.val (fun x => ∑ k : Fin n, partD k (fun y => matOfE (polyOfE e) y k i) x) 0 := by
      funext t
      rw [(LInv_eq_poly hd (Z + t • H) e).1]
      exact iterPartD_congr_of_ev
        ((graph_adj_formulas (smoothNear_polyOfJet _ 0) (hgraph_t t) (smoothNear_polyOfE e 0)).1 i) a.val
    rw [hconst, deriv_const]
  · change deriv (fun t : ℝ => LInv (Z + t • H) e) 0 _ = _
    rw [hpi_deriv]
    let c0 : ℝ := iterPartD a.val (fun x => (∑ i : Fin n, matOfE (polyOfE e) x i i) +
      ∑ α : PairLT n, ∑ k : Fin n, ∑ l : Fin n,
        partD k (fun z => polyOfJet Z z (coordOfPair α)) x *
        partD l (fun z => polyOfJet Z z (coordOfPair α)) x * matOfE (polyOfE e) x k l) 0
    let c1 : ℝ := 2 * ∑ α : PairLT n, ∑ k : Fin n, ∑ l : Fin n,
        iterPartD a.val (fun x =>
          partD k (fun z => polyOfJet Z z (coordOfPair α)) x *
          partD l (fun z => polyOfJet H z (coordOfPair α)) x * matOfE (polyOfE e) x k l) 0
    let c2 : ℝ := ∑ α : PairLT n, ∑ k : Fin n, ∑ l : Fin n,
        iterPartD a.val (fun x =>
          partD k (fun z => polyOfJet H z (coordOfPair α)) x *
          partD l (fun z => polyOfJet H z (coordOfPair α)) x * matOfE (polyOfE e) x k l) 0
    have hquad : (fun t : ℝ => LInv (Z + t • H) e (Sum.inr (Sum.inl a))) =
        fun t => c0 + t * c1 + t ^ 2 * c2 := by
      funext t
      rw [(LInv_eq_poly hd (Z + t • H) e).2.1]
      rw [iterPartD_congr_of_ev
        (graph_adj_formulas (smoothNear_polyOfJet _ 0) (hgraph_t t) (smoothNear_polyOfE e 0)).2.1 a.val]
      have hsmZ (α : PairLT n) (k : Fin n) := ((smoothNear_polyOfJet Z 0).pi_coord (coordOfPair α)).partD k
      have hsmH (α : PairLT n) (k : Fin n) := ((smoothNear_polyOfJet H 0).pi_coord (coordOfPair α)).partD k
      have hsmM (k l : Fin n) := smoothNear_matOfE (smoothNear_polyOfE e 0) k l
      have hexp : (fun x => (∑ i : Fin n, matOfE (polyOfE e) x i i) +
          ∑ α : PairLT n, ∑ k : Fin n, ∑ l : Fin n,
            partD k (fun z => polyOfJet (Z + t • H) z (coordOfPair α)) x *
            partD l (fun z => polyOfJet (Z + t • H) z (coordOfPair α)) x * matOfE (polyOfE e) x k l) =
          fun x =>
            ((∑ i : Fin n, matOfE (polyOfE e) x i i) +
             ∑ α : PairLT n, ∑ k : Fin n, ∑ l : Fin n,
               partD k (fun z => polyOfJet Z z (coordOfPair α)) x *
               partD l (fun z => polyOfJet Z z (coordOfPair α)) x * matOfE (polyOfE e) x k l) +
            (t * (2 * ∑ α : PairLT n, ∑ k : Fin n, ∑ l : Fin n,
               partD k (fun z => polyOfJet Z z (coordOfPair α)) x *
               partD l (fun z => polyOfJet H z (coordOfPair α)) x * matOfE (polyOfE e) x k l) +
             t ^ 2 * ∑ α : PairLT n, ∑ k : Fin n, ∑ l : Fin n,
               partD k (fun z => polyOfJet H z (coordOfPair α)) x *
               partD l (fun z => polyOfJet H z (coordOfPair α)) x * matOfE (polyOfE e) x k l) := by
        funext x
        simp_rw [hpartD_t t]
        have hcross (α : PairLT n) :
            (∑ k : Fin n, ∑ l : Fin n,
              (partD k (fun z => polyOfJet H z (coordOfPair α)) x *
               partD l (fun z => polyOfJet Z z (coordOfPair α)) x) * matOfE (polyOfE e) x k l) =
            ∑ k : Fin n, ∑ l : Fin n,
              (partD k (fun z => polyOfJet Z z (coordOfPair α)) x *
               partD l (fun z => polyOfJet H z (coordOfPair α)) x) * matOfE (polyOfE e) x k l := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          have hsym := congrFun (congrFun (matOfE_symm (polyOfE e) x) l) k
          simp only [Matrix.transpose_apply] at hsym
          rw [hsym]; ring
        have hterm (α : PairLT n) :
            (∑ k : Fin n, ∑ l : Fin n,
              (partD k (fun z => polyOfJet Z z (coordOfPair α)) x +
                t * partD k (fun z => polyOfJet H z (coordOfPair α)) x) *
              (partD l (fun z => polyOfJet Z z (coordOfPair α)) x +
                t * partD l (fun z => polyOfJet H z (coordOfPair α)) x) *
              matOfE (polyOfE e) x k l) =
            (∑ k : Fin n, ∑ l : Fin n,
              partD k (fun z => polyOfJet Z z (coordOfPair α)) x *
              partD l (fun z => polyOfJet Z z (coordOfPair α)) x * matOfE (polyOfE e) x k l) +
            t * (2 * ∑ k : Fin n, ∑ l : Fin n,
              partD k (fun z => polyOfJet Z z (coordOfPair α)) x *
              partD l (fun z => polyOfJet H z (coordOfPair α)) x * matOfE (polyOfE e) x k l) +
            t ^ 2 * ∑ k : Fin n, ∑ l : Fin n,
              partD k (fun z => polyOfJet H z (coordOfPair α)) x *
              partD l (fun z => polyOfJet H z (coordOfPair α)) x * matOfE (polyOfE e) x k l := by
          have hex1 (k l : Fin n) :
              (partD k (fun z => polyOfJet Z z (coordOfPair α)) x +
                t * partD k (fun z => polyOfJet H z (coordOfPair α)) x) *
              (partD l (fun z => polyOfJet Z z (coordOfPair α)) x +
                t * partD l (fun z => polyOfJet H z (coordOfPair α)) x) *
              matOfE (polyOfE e) x k l =
              (partD k (fun z => polyOfJet Z z (coordOfPair α)) x *
               partD l (fun z => polyOfJet Z z (coordOfPair α)) x * matOfE (polyOfE e) x k l) +
              (t * ((partD k (fun z => polyOfJet Z z (coordOfPair α)) x *
                partD l (fun z => polyOfJet H z (coordOfPair α)) x * matOfE (polyOfE e) x k l) +
               (partD k (fun z => polyOfJet H z (coordOfPair α)) x *
                partD l (fun z => polyOfJet Z z (coordOfPair α)) x * matOfE (polyOfE e) x k l)) +
              t ^ 2 * (partD k (fun z => polyOfJet H z (coordOfPair α)) x *
                partD l (fun z => polyOfJet H z (coordOfPair α)) x * matOfE (polyOfE e) x k l)) := by ring
          simp_rw [hex1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
          rw [hcross α]
          ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
      rw [hexp]
      have hsm0 : SmoothNear (fun x => (∑ i : Fin n, matOfE (polyOfE e) x i i) +
          ∑ α : PairLT n, ∑ k : Fin n, ∑ l : Fin n,
            partD k (fun z => polyOfJet Z z (coordOfPair α)) x *
            partD l (fun z => polyOfJet Z z (coordOfPair α)) x * matOfE (polyOfE e) x k l) 0 :=
        (SmoothNear.sum Finset.univ _ fun i _ => hsmM i i).add
          (SmoothNear.sum Finset.univ _ fun α _ => SmoothNear.sum Finset.univ _ fun k _ =>
            SmoothNear.sum Finset.univ _ fun l _ => ((hsmZ α k).mul (hsmZ α l)).mul (hsmM k l))
      have hsm1 : SmoothNear (fun x => ∑ α : PairLT n, ∑ k : Fin n, ∑ l : Fin n,
          partD k (fun z => polyOfJet Z z (coordOfPair α)) x *
          partD l (fun z => polyOfJet H z (coordOfPair α)) x * matOfE (polyOfE e) x k l) 0 :=
        SmoothNear.sum Finset.univ _ fun α _ => SmoothNear.sum Finset.univ _ fun k _ =>
          SmoothNear.sum Finset.univ _ fun l _ => ((hsmZ α k).mul (hsmH α l)).mul (hsmM k l)
      have hsm2 : SmoothNear (fun x => ∑ α : PairLT n, ∑ k : Fin n, ∑ l : Fin n,
          partD k (fun z => polyOfJet H z (coordOfPair α)) x *
          partD l (fun z => polyOfJet H z (coordOfPair α)) x * matOfE (polyOfE e) x k l) 0 :=
        SmoothNear.sum Finset.univ _ fun α _ => SmoothNear.sum Finset.univ _ fun k _ =>
          SmoothNear.sum Finset.univ _ fun l _ => ((hsmH α k).mul (hsmH α l)).mul (hsmM k l)
      rw [iterPartD_add hsm0 (((smoothNear_const _ 0).mul ((smoothNear_const _ 0).mul hsm1)).add
          ((smoothNear_const _ 0).mul hsm2)),
        iterPartD_add ((smoothNear_const _ 0).mul ((smoothNear_const _ 0).mul hsm1))
          ((smoothNear_const _ 0).mul hsm2),
        iterPartD_const_mul _ ((smoothNear_const _ 0).mul hsm1),
        iterPartD_const_mul _ hsm1, iterPartD_const_mul _ hsm2]
      have h1sum : iterPartD a.val (fun x => ∑ α : PairLT n, ∑ k : Fin n, ∑ l : Fin n,
            partD k (fun z => polyOfJet Z z (coordOfPair α)) x *
            partD l (fun z => polyOfJet H z (coordOfPair α)) x * matOfE (polyOfE e) x k l) 0 =
          ∑ α : PairLT n, ∑ k : Fin n, ∑ l : Fin n,
            iterPartD a.val (fun x =>
              partD k (fun z => polyOfJet Z z (coordOfPair α)) x *
              partD l (fun z => polyOfJet H z (coordOfPair α)) x * matOfE (polyOfE e) x k l) 0 := by
        rw [iterPartD_sum Finset.univ _ (fun α _ => SmoothNear.sum Finset.univ _ fun k _ =>
          SmoothNear.sum Finset.univ _ fun l _ => ((hsmZ α k).mul (hsmH α l)).mul (hsmM k l))]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [iterPartD_sum Finset.univ _ (fun k _ =>
          SmoothNear.sum Finset.univ _ fun l _ => ((hsmZ α k).mul (hsmH α l)).mul (hsmM k l))]
        refine Finset.sum_congr rfl fun k _ =>
          iterPartD_sum Finset.univ _ (fun l _ => ((hsmZ α k).mul (hsmH α l)).mul (hsmM k l)) a.val
      have h2sum : iterPartD a.val (fun x => ∑ α : PairLT n, ∑ k : Fin n, ∑ l : Fin n,
            partD k (fun z => polyOfJet H z (coordOfPair α)) x *
            partD l (fun z => polyOfJet H z (coordOfPair α)) x * matOfE (polyOfE e) x k l) 0 = c2 := by
        rw [iterPartD_sum Finset.univ _ (fun α _ => SmoothNear.sum Finset.univ _ fun k _ =>
          SmoothNear.sum Finset.univ _ fun l _ => ((hsmH α k).mul (hsmH α l)).mul (hsmM k l))]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [iterPartD_sum Finset.univ _ (fun k _ =>
          SmoothNear.sum Finset.univ _ fun l _ => ((hsmH α k).mul (hsmH α l)).mul (hsmM k l))]
        refine Finset.sum_congr rfl fun k _ =>
          iterPartD_sum Finset.univ _ (fun l _ => ((hsmH α k).mul (hsmH α l)).mul (hsmM k l)) a.val
      rw [h1sum, h2sum]; dsimp only [c0, c1]; ring
    rw [hquad]
    have hd1 : HasDerivAt (fun t : ℝ => c0 + t * c1 + t ^ 2 * c2) c1 0 := by
      have h1 := ((hasDerivAt_const (0 : ℝ) c0).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const c1)).fun_add
        ((hasDerivAt_pow 2 (0 : ℝ)).mul_const c2)
      convert h1 using 1; ring
    exact hd1.deriv
  · change deriv (fun t : ℝ => LInv (Z + t • H) e) 0 _ = _
    rw [hpi_deriv]
    let c0 : ℝ := ∑ k : Fin n, ∑ l : Fin n,
      iterPartD a.val (fun x =>
        partD k (partD l (fun z => polyOfJet Z z (coordOfPair α))) x * matOfE (polyOfE e) x k l) 0
    let c1 : ℝ := ∑ k : Fin n, ∑ l : Fin n,
      iterPartD a.val (fun x =>
        partD k (partD l (fun z => polyOfJet H z (coordOfPair α))) x * matOfE (polyOfE e) x k l) 0
    have haff : (fun t : ℝ => LInv (Z + t • H) e (Sum.inr (Sum.inr (graphI α, a)))) =
        fun t => c0 + t * c1 := by
      funext t
      rw [(LInv_eq_poly hd (Z + t • H) e).2.2]
      rw [iterPartD_congr_of_ev
        ((graph_adj_formulas (smoothNear_polyOfJet _ 0) (hgraph_t t) (smoothNear_polyOfE e 0)).2.2 α) a.val]
      have hsmZ2 (k l : Fin n) := (((smoothNear_polyOfJet Z 0).pi_coord (coordOfPair α)).partD l).partD k
      have hsmH2 (k l : Fin n) := (((smoothNear_polyOfJet H 0).pi_coord (coordOfPair α)).partD l).partD k
      have hsmM (k l : Fin n) := smoothNear_matOfE (smoothNear_polyOfE e 0) k l
      have hexp : (fun x => ∑ k : Fin n, ∑ l : Fin n,
            partD k (partD l (fun z => polyOfJet (Z + t • H) z (coordOfPair α))) x *
              matOfE (polyOfE e) x k l) =
          fun x => (∑ k : Fin n, ∑ l : Fin n,
            partD k (partD l (fun z => polyOfJet Z z (coordOfPair α))) x *
              matOfE (polyOfE e) x k l) +
            t * (∑ k : Fin n, ∑ l : Fin n,
              partD k (partD l (fun z => polyOfJet H z (coordOfPair α))) x *
                matOfE (polyOfE e) x k l) := by
        funext x
        simp_rw [hpartD2_t t α]
        have he1 (k l : Fin n) :
            (partD k (partD l (fun z => polyOfJet Z z (coordOfPair α))) x +
             t * partD k (partD l (fun z => polyOfJet H z (coordOfPair α))) x) *
            matOfE (polyOfE e) x k l =
            partD k (partD l (fun z => polyOfJet Z z (coordOfPair α))) x *
              matOfE (polyOfE e) x k l +
            t * (partD k (partD l (fun z => polyOfJet H z (coordOfPair α))) x *
              matOfE (polyOfE e) x k l) := by ring
        simp_rw [he1, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hexp]
      have hsmA : SmoothNear (fun x => ∑ k : Fin n, ∑ l : Fin n,
          partD k (partD l (fun z => polyOfJet Z z (coordOfPair α))) x * matOfE (polyOfE e) x k l) 0 :=
        SmoothNear.sum Finset.univ _ fun k _ => SmoothNear.sum Finset.univ _ fun l _ =>
          (hsmZ2 k l).mul (hsmM k l)
      have hsmB : SmoothNear (fun x => ∑ k : Fin n, ∑ l : Fin n,
          partD k (partD l (fun z => polyOfJet H z (coordOfPair α))) x * matOfE (polyOfE e) x k l) 0 :=
        SmoothNear.sum Finset.univ _ fun k _ => SmoothNear.sum Finset.univ _ fun l _ =>
          (hsmH2 k l).mul (hsmM k l)
      rw [iterPartD_add hsmA ((smoothNear_const t 0).mul hsmB), iterPartD_const_mul t hsmB]
      congr 1
      · rw [iterPartD_sum Finset.univ _ (fun k _ => SmoothNear.sum Finset.univ _ fun l _ =>
          (hsmZ2 k l).mul (hsmM k l))]
        exact Finset.sum_congr rfl fun k _ =>
          iterPartD_sum Finset.univ _ (fun l _ => (hsmZ2 k l).mul (hsmM k l)) a.val
      · congr 1
        rw [iterPartD_sum Finset.univ _ (fun k _ => SmoothNear.sum Finset.univ _ fun l _ =>
          (hsmH2 k l).mul (hsmM k l))]
        exact Finset.sum_congr rfl fun k _ =>
          iterPartD_sum Finset.univ _ (fun l _ => (hsmH2 k l).mul (hsmM k l)) a.val
    rw [haff]
    have hd1 : HasDerivAt (fun t : ℝ => c0 + t * c1) c1 0 := by
      have h1 := (hasDerivAt_const (0 : ℝ) c0).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const c1)
      convert h1 using 1; ring
    exact hd1.deriv

/-- **Graph Surjectivity Theorem (`n ≥ 3`)**: at any graph jet `Z_*` with invertible
off-diagonal Hessian matrix `(graphHessMat Z_*).det ≠ 0` and any density `e` with
nonzero value `e(0) ≠ 0`, the combined linearized operator
`(H, e_dot) ↦ πGraph (dLInv(Z_*, H)(e) + LInv(Z_*)(e_dot))` is surjective onto `WGraph n d`! -/
theorem graph_surjective {n d : ℕ} (hn : 3 ≤ n) (hd : 1 ≤ d)
    {Z : JetTD n (slots n) (d + 2)} (hZ : IsGraphJet Z)
    (hdet : (graphHessMat Z).det ≠ 0)
    (e : DensTD n d) (he0 : (fun s : SymSlot n => e (s, ⟨0, by simp [deg]⟩)) ≠ 0)
    (w : WGraph n d) :
    ∃ (H : JetTD n (slots n) (d + 2)) (ed : DensTD n d),
      πGraph n d (deriv (fun t : ℝ => LInv (Z + t • H) e) 0 + LInv Z ed) = w := by
  classical
  let M0 : Matrix (PairLT n) (PairLT n) ℝ := graphHessMat Z
  have hM0_unit : IsUnit M0.det := isUnit_iff_ne_zero.mpr hdet
  have hM0_mul : M0 * M0⁻¹ = 1 := Matrix.mul_nonsing_inv M0 hM0_unit
  let iLast : Fin n := ⟨n - 1, by omega⟩
  -- Helper shorthand for graph evaluation of `H` and `ed`:
  let dGVal (H : JetTD n (slots n) (d + 2)) (a : TD n d) : ℝ :=
    2 * ∑ α : PairLT n, ∑ k : Fin n, ∑ l : Fin n,
      iterPartD a.val (fun x =>
        partD k (fun z => polyOfJet Z z (coordOfPair α)) x *
        partD l (fun z => polyOfJet H z (coordOfPair α)) x *
        matOfE (polyOfE e) x k l) 0
  let dHVal (H : JetTD n (slots n) (d + 2)) (α : PairLT n) (a : TD n d) : ℝ :=
    ∑ k : Fin n, ∑ l : Fin n,
      iterPartD a.val (fun x =>
        partD k (partD l (fun z => polyOfJet H z (coordOfPair α))) x *
        matOfE (polyOfE e) x k l) 0
  let FVal (ed : DensTD n d) (i : Fin n) (b : TD n (d - 1)) : ℝ :=
    (πGraph n d (LInv Z ed)).1 (i, b)
  let GVal (ed : DensTD n d) (a : TD n d) : ℝ :=
    (πGraph n d (LInv Z ed)).2.1 a
  let HVal (ed : DensTD n d) (α : PairLT n) (a : TD n d) : ℝ :=
    (πGraph n d (LInv Z ed)).2.2 (α, a)
  -- Helper: exact `FVal` formula on `ed`:
  have hFVal_eq (ed : DensTD n d) (i : Fin n) (b : TD n (d - 1)) :
      FVal ed i b = 2 * ed (Sym2.mk i i, ⟨b.val + unitMI i, by rw [deg_step]; have := b.property; omega⟩) +
        ∑ j ∈ Finset.univ.erase i,
          ed (Sym2.mk i j, ⟨b.val + unitMI j, by rw [deg_step]; have := b.property; omega⟩) := by
    change LInv Z ed (Sum.inl _) = _
    rw [(LInv_eq_poly hd Z ed).1]
    rw [iterPartD_congr_of_ev
      ((graph_adj_formulas (smoothNear_polyOfJet Z 0) (polyOfJet_graph_coord hZ)
        (smoothNear_polyOfE ed 0)).1 i) b.val]
    rw [iterPartD_sum Finset.univ _ (fun k _ => (smoothNear_matOfE (smoothNear_polyOfE ed 0) k i).partD k)]
    have hterm (k : Fin n) :
        iterPartD b.val (partD k (fun y => matOfE (polyOfE ed) y k i)) 0 =
        (if k = i then 2 else 1) * ed (Sym2.mk k i, ⟨b.val + unitMI k, by rw [deg_step]; have := b.property; omega⟩) := by
      rw [← iterPartD_step (smoothNear_matOfE (smoothNear_polyOfE ed 0) k i)]
      change iterPartD (b.val + unitMI k) (fun y => (if k = i then 2 else 1) * polyOfE ed y (Sym2.mk k i)) 0 = _
      rw [iterPartD_const_mul _ (smoothNear_polyOfE ed 0 _), iterPartD_polyOfE_zero,
        dite_eq_left (by rw [deg_step]; have := b.property; omega)]
    simp_rw [hterm]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hj), one_mul, Sym2.eq_swap]
  -- Helper: `polyOfJet Z` has vanishing 1st derivatives at `0` on `coordOfPair α`:
  have hdZ_zero (α : PairLT n) (k : Fin n) :
      partD k (fun z => polyOfJet Z z (coordOfPair α)) 0 = 0 := by
    have h1 := iterPartD_step ((smoothNear_polyOfJet Z 0).pi_coord (coordOfPair α)) 0 k
    rw [zero_add, iterPartD_zero] at h1
    rw [← h1, iterPartD_polyOfJet_zero,
      dite_eq_left ⟨fun h => by have := congrFun h k; simp [unitMI] at this, by simp [deg, unitMI]⟩]
    exact hZ.2 (coordOfPair α) (coordOfPair_ge α) k
  have hdZ_van (α : PairLT n) (k : Fin n) :
      VanishesTo 0 (partD k (fun z => polyOfJet Z z (coordOfPair α))) := by
    intro b hb
    have hb0 : b = 0 := by
      ext j
      exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := b)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hb)
    subst hb0; rw [iterPartD_zero]; exact hdZ_zero α k
  -- Helper: vanishing of `polyOfJet δH` when `δH` is supported on `deg > m`:
  have hvan_polyOfJet {m : ℕ} {δH : JetTD n (slots n) (d + 2)}
      (hsup : ∀ r a, deg a.val ≤ m → δH (r, a) = 0) (r : Fin (slots n)) :
      VanishesTo m (fun x => polyOfJet δH x r) := by
    intro a ha
    rw [iterPartD_polyOfJet_zero]
    split_ifs with h
    · exact hsup r ⟨a, h.2⟩ ha
    · rfl
  -- Helper: vanishing of `polyOfE δe` when `δe` is supported on `deg > m`:
  have hvan_polyOfE {m : ℕ} {δe : DensTD n d}
      (hsup : ∀ s a, deg a.val ≤ m → δe (s, a) = 0) (s : SymSlot n) :
      VanishesTo m (fun x => polyOfE δe x s) := by
    intro a ha
    rw [iterPartD_polyOfE_zero]
    split_ifs with h
    · exact hsup s ⟨a, h⟩ ha
    · rfl
  -- Helper: `dGVal` is additive in `H`, and vanishes for `deg a ≤ t` when `δH` vanishes on `deg ≤ t + 1`:
  have hdGVal_add (H₁ H₂ : JetTD n (slots n) (d + 2)) (a : TD n d) :
      dGVal (H₁ + H₂) a = dGVal H₁ a + dGVal H₂ a := by
    have hsmZ (α : PairLT n) (k : Fin n) := ((smoothNear_polyOfJet Z 0).pi_coord (coordOfPair α)).partD k
    have hsm1 (α : PairLT n) (l : Fin n) := ((smoothNear_polyOfJet H₁ 0).pi_coord (coordOfPair α)).partD l
    have hsm2 (α : PairLT n) (l : Fin n) := ((smoothNear_polyOfJet H₂ 0).pi_coord (coordOfPair α)).partD l
    have hsmM (k l : Fin n) := smoothNear_matOfE (smoothNear_polyOfE e 0) k l
    have hterm (α : PairLT n) (k l : Fin n) :
        iterPartD a.val (fun x =>
          partD k (fun z => polyOfJet Z z (coordOfPair α)) x *
          partD l (fun z => polyOfJet (H₁ + H₂) z (coordOfPair α)) x * matOfE (polyOfE e) x k l) 0 =
        iterPartD a.val (fun x =>
          partD k (fun z => polyOfJet Z z (coordOfPair α)) x *
          partD l (fun z => polyOfJet H₁ z (coordOfPair α)) x * matOfE (polyOfE e) x k l) 0 +
        iterPartD a.val (fun x =>
          partD k (fun z => polyOfJet Z z (coordOfPair α)) x *
          partD l (fun z => polyOfJet H₂ z (coordOfPair α)) x * matOfE (polyOfE e) x k l) 0 := by
      have heq : (fun x => partD k (fun z => polyOfJet Z z (coordOfPair α)) x *
            partD l (fun z => polyOfJet (H₁ + H₂) z (coordOfPair α)) x * matOfE (polyOfE e) x k l) =
          fun x =>
            (partD k (fun z => polyOfJet Z z (coordOfPair α)) x *
             partD l (fun z => polyOfJet H₁ z (coordOfPair α)) x * matOfE (polyOfE e) x k l) +
            (partD k (fun z => polyOfJet Z z (coordOfPair α)) x *
             partD l (fun z => polyOfJet H₂ z (coordOfPair α)) x * matOfE (polyOfE e) x k l) := by
        funext x
        have hadd : partD l (fun z => polyOfJet (H₁ + H₂) z (coordOfPair α)) x =
            partD l (fun z => polyOfJet H₁ z (coordOfPair α)) x +
            partD l (fun z => polyOfJet H₂ z (coordOfPair α)) x := by
          have he : (fun z => polyOfJet (H₁ + H₂) z (coordOfPair α)) =
              fun z => polyOfJet H₁ z (coordOfPair α) + polyOfJet H₂ z (coordOfPair α) :=
            funext fun z => polyOfJet_add H₁ H₂ z _
          rw [he, partD_add (((smoothNear_polyOfJet H₁ x).pi_coord _).at.differentiableAt (by simp))
            (((smoothNear_polyOfJet H₂ x).pi_coord _).at.differentiableAt (by simp))]
        rw [hadd]; ring
      rw [heq, iterPartD_add (((hsmZ α k).mul (hsm1 α l)).mul (hsmM k l))
        (((hsmZ α k).mul (hsm2 α l)).mul (hsmM k l))]
    simp only [dGVal, hterm, Finset.sum_add_distrib, mul_add]
  have hdGVal_van {t : ℕ} {δH : JetTD n (slots n) (d + 2)}
      (hsup : ∀ r b, deg b.val ≤ t + 1 → δH (r, b) = 0)
      {a : TD n d} (ha : deg a.val ≤ t + 1) : dGVal δH a = 0 := by
    simp only [dGVal]
    rw [mul_eq_zero]; right
    refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
    have hv1 : VanishesTo 0 (partD k (fun z => polyOfJet Z z (coordOfPair α))) := hdZ_van α k
    have hv2 : VanishesTo t (partD l (fun z => polyOfJet δH z (coordOfPair α))) :=
      vanishesTo_partD ((smoothNear_polyOfJet δH 0).pi_coord _) (hvan_polyOfJet hsup _) l
    have hsm1 := ((smoothNear_polyOfJet Z 0).pi_coord (coordOfPair α)).partD k
    have hsm2 := ((smoothNear_polyOfJet δH 0).pi_coord (coordOfPair α)).partD l
    have hsmM := smoothNear_matOfE (smoothNear_polyOfE e 0) k l
    have hv12 : VanishesTo (t + 1) (fun x =>
        partD k (fun z => polyOfJet Z z (coordOfPair α)) x *
        partD l (fun z => polyOfJet δH z (coordOfPair α)) x) :=
      vanishesTo_mul_add t 0 t (zero_add t) hsm1 hsm2 hv1 hv2
    exact vanishesTo_mul_left (hsm1.mul hsm2) hsmM hv12 a.val ha
  -- Helper: `dHVal` is additive in `H`, vanishes on `deg ≤ t` when `δH` vanishes on `deg ≤ t + 2`,
  -- and at `deg = t + 1` equals `∑ p, 2 * e(p, 0) * δH_α(a + pairIndex p)`!
  have hdHVal_add (H₁ H₂ : JetTD n (slots n) (d + 2)) (α : PairLT n) (a : TD n d) :
      dHVal (H₁ + H₂) α a = dHVal H₁ α a + dHVal H₂ α a := by
    have hsm1 (k l : Fin n) := (((smoothNear_polyOfJet H₁ 0).pi_coord (coordOfPair α)).partD l).partD k
    have hsm2 (k l : Fin n) := (((smoothNear_polyOfJet H₂ 0).pi_coord (coordOfPair α)).partD l).partD k
    have hsmM (k l : Fin n) := smoothNear_matOfE (smoothNear_polyOfE e 0) k l
    have hterm (k l : Fin n) :
        iterPartD a.val (fun x =>
          partD k (partD l (fun z => polyOfJet (H₁ + H₂) z (coordOfPair α))) x * matOfE (polyOfE e) x k l) 0 =
        iterPartD a.val (fun x =>
          partD k (partD l (fun z => polyOfJet H₁ z (coordOfPair α))) x * matOfE (polyOfE e) x k l) 0 +
        iterPartD a.val (fun x =>
          partD k (partD l (fun z => polyOfJet H₂ z (coordOfPair α))) x * matOfE (polyOfE e) x k l) 0 := by
      have heq : (fun x => partD k (partD l (fun z => polyOfJet (H₁ + H₂) z (coordOfPair α))) x *
            matOfE (polyOfE e) x k l) =
          fun x =>
            partD k (partD l (fun z => polyOfJet H₁ z (coordOfPair α))) x * matOfE (polyOfE e) x k l +
            partD k (partD l (fun z => polyOfJet H₂ z (coordOfPair α))) x * matOfE (polyOfE e) x k l := by
        funext x
        have h1 : partD l (fun z => polyOfJet (H₁ + H₂) z (coordOfPair α)) =
            fun z => partD l (fun y => polyOfJet H₁ y (coordOfPair α)) z +
              partD l (fun y => polyOfJet H₂ y (coordOfPair α)) z := by
          funext z
          have he : (fun y => polyOfJet (H₁ + H₂) y (coordOfPair α)) =
              fun y => polyOfJet H₁ y (coordOfPair α) + polyOfJet H₂ y (coordOfPair α) :=
            funext fun y => polyOfJet_add H₁ H₂ y _
          rw [he, partD_add (((smoothNear_polyOfJet H₁ z).pi_coord _).at.differentiableAt (by simp))
            (((smoothNear_polyOfJet H₂ z).pi_coord _).at.differentiableAt (by simp))]
        rw [h1, partD_add ((((smoothNear_polyOfJet H₁ x).pi_coord _).partD l).at.differentiableAt (by simp))
          ((((smoothNear_polyOfJet H₂ x).pi_coord _).partD l).at.differentiableAt (by simp))]
        ring
      rw [heq, iterPartD_add ((hsm1 k l).mul (hsmM k l)) ((hsm2 k l).mul (hsmM k l))]
    simp only [dHVal, hterm, Finset.sum_add_distrib]
  have hdHVal_top {t : ℕ} {δH : JetTD n (slots n) (d + 2)}
      (hsup : ∀ r b, deg b.val ≤ t + 2 → δH (r, b) = 0)
      (α : PairLT n) {a : TD n d} (ha : deg a.val ≤ t + 1) :
      dHVal δH α a =
        if ha' : deg a.val = t + 1 then
          ∑ p : SymSlot n, (2 * e (p, ⟨0, by simp [deg]⟩)) *
            δH (coordOfPair α, ⟨a.val + pairIndex p, by rw [deg_add, pair_degree]; have := a.property; omega⟩)
        else 0 := by
    have hterm (k l : Fin n) :
        iterPartD a.val (fun x =>
          partD k (partD l (fun z => polyOfJet δH z (coordOfPair α))) x * matOfE (polyOfE e) x k l) 0 =
        matOfE (polyOfE e) 0 k l *
          δH (coordOfPair α, ⟨a.val + unitMI l + unitMI k, by
            rw [deg_step, deg_step]; have := a.property; omega⟩) := by
      have hv : VanishesTo t (partD k (partD l (fun z => polyOfJet δH z (coordOfPair α)))) :=
        vanishesTo_partD (((smoothNear_polyOfJet δH 0).pi_coord _).partD l)
          (vanishesTo_partD ((smoothNear_polyOfJet δH 0).pi_coord _) (hvan_polyOfJet hsup _) l) k
      have heq : (fun x => partD k (partD l (fun z => polyOfJet δH z (coordOfPair α))) x *
            matOfE (polyOfE e) x k l) =
          fun x => matOfE (polyOfE e) x k l *
            partD k (partD l (fun z => polyOfJet δH z (coordOfPair α))) x :=
        funext fun x => mul_comm _ _
      rw [heq, iterPartD_mul_const_of_vanishes (Nat.succ_pos t)
        (smoothNear_matOfE (smoothNear_polyOfE e 0) k l)
        ((((smoothNear_polyOfJet δH 0).pi_coord _).partD l).partD k)
        (by simpa using hv) ha]
      congr 1
      rw [← iterPartD_step (((smoothNear_polyOfJet δH 0).pi_coord _).partD l),
        ← iterPartD_step ((smoothNear_polyOfJet δH 0).pi_coord _),
        add_assoc, add_comm (unitMI k) (unitMI l), ← add_assoc,
        iterPartD_polyOfJet_zero, dite_eq_left]
      exact ⟨fun h => by have := congrFun h k; simp [unitMI] at this,
        by rw [deg_step, deg_step]; have := a.property; omega⟩
    simp only [dHVal, hterm]
    by_cases ha' : deg a.val = t + 1
    · rw [dite_eq_left ha']
      have he0_mat (k l : Fin n) :
          matOfE (polyOfE e) 0 k l = (if k = l then 2 else 1) * e (Sym2.mk k l, ⟨0, by simp [deg]⟩) := by
        simp only [matOfE, Matrix.of_apply]
        congr 1
        have h1 := iterPartD_polyOfE_zero e (Sym2.mk k l) 0
        rw [iterPartD_zero, dite_eq_left (by simp [deg])] at h1
        exact h1
      let w : Fin n → Fin n → ℝ := fun k l =>
        e (Sym2.mk k l, ⟨0, by simp [deg]⟩) *
          δH (coordOfPair α, ⟨a.val + unitMI l + unitMI k, by
            rw [deg_step, deg_step]; have := a.property; omega⟩)
      have h1 : (∑ k : Fin n, ∑ l : Fin n,
          matOfE (polyOfE e) 0 k l *
            δH (coordOfPair α, ⟨a.val + unitMI l + unitMI k, by
              rw [deg_step, deg_step]; have := a.property; omega⟩)) =
          ∑ k : Fin n, ∑ l : Fin n, if k = l then w k l + w k l else w k l := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [he0_mat]
        split_ifs <;> dsimp only [w] <;> ring
      rw [h1, ← double_count w]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hpi : a.val + unitMI p.out.2 + unitMI p.out.1 = a.val + pairIndex p := by
        rw [add_assoc, pairIndex, add_comm (unitMI p.out.2)]
      have hpi2 : a.val + unitMI p.out.1 + unitMI p.out.2 = a.val + pairIndex p := by
        rw [add_assoc, pairIndex]
      have hmk1 : Sym2.mk p.out.1 p.out.2 = p := Sym2.mk_fst_out_snd_out p
      have hmk2 : Sym2.mk p.out.2 p.out.1 = p := by rw [Sym2.eq_swap, hmk1]
      dsimp only [w]
      have hsub1 : (⟨a.val + unitMI p.out.2 + unitMI p.out.1,
          by rw [deg_step, deg_step]; have := a.property; omega⟩ : TD n (d + 2)) =
          ⟨a.val + pairIndex p, by rw [deg_add, pair_degree]; have := a.property; omega⟩ :=
        Subtype.ext hpi
      have hsub2 : (⟨a.val + unitMI p.out.1 + unitMI p.out.2,
          by rw [deg_step, deg_step]; have := a.property; omega⟩ : TD n (d + 2)) =
          ⟨a.val + pairIndex p, by rw [deg_add, pair_degree]; have := a.property; omega⟩ :=
        Subtype.ext hpi2
      rw [hmk1, hmk2, hsub1, hsub2]; ring
    · rw [dite_eq_right ha']
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
      rw [hsup _ _ (by rw [deg_step, deg_step]; omega), mul_zero]
  -- Helper: `GVal` and `HVal` on a perturbation `δe` vanishing on `deg ≤ t`:
  have hGVal_top {t : ℕ} {δe : DensTD n d}
      (hsup : ∀ s b, deg b.val ≤ t → δe (s, b) = 0)
      {a : TD n d} (ha : deg a.val ≤ t + 1) :
      GVal δe a = ∑ i : Fin n, 2 * δe (Sym2.mk i i, a) := by
    change LInv Z δe (Sum.inr (Sum.inl a)) = _
    rw [(LInv_eq_poly hd Z δe).2.1]
    rw [iterPartD_congr_of_ev
      (graph_adj_formulas (smoothNear_polyOfJet Z 0) (polyOfJet_graph_coord hZ)
        (smoothNear_polyOfE δe 0)).2.1 a.val]
    have hsmM (k l : Fin n) := smoothNear_matOfE (smoothNear_polyOfE δe 0) k l
    have hsmZ (α : PairLT n) (k : Fin n) := ((smoothNear_polyOfJet Z 0).pi_coord (coordOfPair α)).partD k
    have hsmQuad : SmoothNear (fun x => ∑ α : PairLT n, ∑ k : Fin n, ∑ l : Fin n,
        partD k (fun z => polyOfJet Z z (coordOfPair α)) x *
        partD l (fun z => polyOfJet Z z (coordOfPair α)) x * matOfE (polyOfE δe) x k l) 0 :=
      SmoothNear.sum Finset.univ _ fun α _ => SmoothNear.sum Finset.univ _ fun k _ =>
        SmoothNear.sum Finset.univ _ fun l _ => ((hsmZ α k).mul (hsmZ α l)).mul (hsmM k l)
    rw [iterPartD_add (SmoothNear.sum Finset.univ _ fun i _ => hsmM i i) hsmQuad]
    have hquad0 : iterPartD a.val (fun x => ∑ α : PairLT n, ∑ k : Fin n, ∑ l : Fin n,
        partD k (fun z => polyOfJet Z z (coordOfPair α)) x *
        partD l (fun z => polyOfJet Z z (coordOfPair α)) x * matOfE (polyOfE δe) x k l) 0 = 0 := by
      refine vanishesTo_sum Finset.univ (t + 1) _ (fun α _ => SmoothNear.sum Finset.univ _ fun k _ =>
          SmoothNear.sum Finset.univ _ fun l _ => ((hsmZ α k).mul (hsmZ α l)).mul (hsmM k l))
        (fun α _ => vanishesTo_sum Finset.univ (t + 1) _ (fun k _ =>
          SmoothNear.sum Finset.univ _ fun l _ => ((hsmZ α k).mul (hsmZ α l)).mul (hsmM k l))
        (fun k _ => vanishesTo_sum Finset.univ (t + 1) _ (fun l _ =>
          ((hsmZ α k).mul (hsmZ α l)).mul (hsmM k l)) (fun l _ => ?_))) a.val ha
      have hvZZ : VanishesTo 1 (fun x =>
          partD k (fun z => polyOfJet Z z (coordOfPair α)) x *
          partD l (fun z => polyOfJet Z z (coordOfPair α)) x) :=
        vanishesTo_mul_add 0 0 0 rfl (hsmZ α k) (hsmZ α l) (hdZ_van α k) (hdZ_van α l)
      have hvM : VanishesTo t (fun x => matOfE (polyOfE δe) x k l) :=
        vanishesTo_const_mul _ (smoothNear_polyOfE δe 0 _) (hvan_polyOfE hsup _)
      exact vanishesTo_of_le (by omega)
        (vanishesTo_mul_add (1 + t) 1 t rfl ((hsmZ α k).mul (hsmZ α l)) (hsmM k l) hvZZ hvM)
    rw [hquad0, add_zero, iterPartD_sum Finset.univ _ (fun i _ => hsmM i i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    change iterPartD a.val (fun y => (if i = i then 2 else 1) * polyOfE δe y (Sym2.mk i i)) 0 = _
    rw [ite_eq_left rfl, iterPartD_const_mul _ (smoothNear_polyOfE δe 0 _),
      iterPartD_polyOfE_zero, dite_eq_left a.property]
  have hHVal_top {t : ℕ} {δe : DensTD n d}
      (hsup : ∀ s b, deg b.val ≤ t → δe (s, b) = 0)
      (hdiag : ∀ i b, i ≠ iLast → δe (Sym2.mk i i, b) = 0)
      (α : PairLT n) {a : TD n d} (ha : deg a.val ≤ t + 1) :
      HVal δe α a =
        2 * Z (coordOfPair α, ⟨unitMI iLast + unitMI iLast, by rw [deg_step]; simp [deg, unitMI]⟩) *
          δe (Sym2.mk iLast iLast, a) +
        ∑ β : PairLT n, M0 α β * δe (Sym2.mk β.val.1 β.val.2, a) := by
    change LInv Z δe (Sum.inr (Sum.inr (graphI α, a))) = _
    rw [(LInv_eq_poly hd Z δe).2.2]
    rw [iterPartD_congr_of_ev
      ((graph_adj_formulas (smoothNear_polyOfJet Z 0) (polyOfJet_graph_coord hZ)
        (smoothNear_polyOfE δe 0)).2.2 α) a.val]
    have hsmZ2 (k l : Fin n) := (((smoothNear_polyOfJet Z 0).pi_coord (coordOfPair α)).partD l).partD k
    have hsmM (k l : Fin n) := smoothNear_matOfE (smoothNear_polyOfE δe 0) k l
    rw [iterPartD_sum Finset.univ _ (fun k _ => SmoothNear.sum Finset.univ _ fun l _ =>
      (hsmZ2 k l).mul (hsmM k l))]
    have hterm (k l : Fin n) :
        iterPartD a.val (fun x =>
          partD k (partD l (fun z => polyOfJet Z z (coordOfPair α))) x * matOfE (polyOfE δe) x k l) 0 =
        Z (coordOfPair α, ⟨unitMI k + unitMI l, by rw [deg_step]; simp [deg, unitMI]⟩) *
          ((if k = l then 2 else 1) * δe (Sym2.mk k l, a)) := by
      have hvM : VanishesTo t (fun x => matOfE (polyOfE δe) x k l) :=
        vanishesTo_const_mul _ (smoothNear_polyOfE δe 0 _) (hvan_polyOfE hsup _)
      rw [iterPartD_mul_const_of_vanishes (Nat.succ_pos t) (hsmZ2 k l) (hsmM k l)
        (by simpa using hvM) ha]
      congr 1
      · have h1 := iterPartD_step ((smoothNear_polyOfJet Z 0).pi_coord (coordOfPair α)) (unitMI k) l
        have h2 := iterPartD_step (((smoothNear_polyOfJet Z 0).pi_coord (coordOfPair α)).partD l) 0 k
        rw [zero_add, iterPartD_zero] at h2
        rw [← h2, ← h1, iterPartD_polyOfJet_zero,
          dite_eq_left ⟨fun h => by have := congrFun h l; simp [unitMI] at this,
            by rw [deg_step]; simp [deg, unitMI]⟩]
      · change iterPartD a.val (fun y => (if k = l then 2 else 1) * polyOfE δe y (Sym2.mk k l)) 0 = _
        rw [iterPartD_const_mul _ (smoothNear_polyOfE δe 0 _), iterPartD_polyOfE_zero,
          dite_eq_left a.property]
    have hsum1 : (∑ k : Fin n, iterPartD a.val (fun x => ∑ l : Fin n,
          partD k (partD l (fun z => polyOfJet Z z (coordOfPair α))) x * matOfE (polyOfE δe) x k l) 0) =
        ∑ k : Fin n, ∑ l : Fin n,
          Z (coordOfPair α, ⟨unitMI k + unitMI l, by rw [deg_step]; simp [deg, unitMI]⟩) *
            ((if k = l then 2 else 1) * δe (Sym2.mk k l, a)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [iterPartD_sum Finset.univ _ (fun l _ => (hsmZ2 k l).mul (hsmM k l))]
      exact Finset.sum_congr rfl fun l _ => hterm k l
    rw [hsum1]
    -- Split double sum into `k = l`, `k < l`, and `l < k`:
    have hsplit : (∑ k : Fin n, ∑ l : Fin n,
          Z (coordOfPair α, ⟨unitMI k + unitMI l, by rw [deg_step]; simp [deg, unitMI]⟩) *
            ((if k = l then 2 else 1) * δe (Sym2.mk k l, a))) =
        (∑ i : Fin n, 2 * Z (coordOfPair α, ⟨unitMI i + unitMI i, by rw [deg_step]; simp [deg, unitMI]⟩) *
          δe (Sym2.mk i i, a)) +
        ∑ β : PairLT n, M0 α β * δe (Sym2.mk β.val.1 β.val.2, a) := by
      let f : Fin n → Fin n → ℝ := fun k l =>
        Z (coordOfPair α, ⟨unitMI k + unitMI l, by rw [deg_step]; simp [deg, unitMI]⟩) *
          δe (Sym2.mk k l, a)
      have hf_symm (k l : Fin n) : f l k = f k l := by
        dsimp only [f]
        have h1 : (⟨unitMI l + unitMI k, by rw [deg_step]; simp [deg, unitMI]⟩ : TD n (d + 2)) =
            ⟨unitMI k + unitMI l, by rw [deg_step]; simp [deg, unitMI]⟩ := Subtype.ext (add_comm _ _)
        rw [h1, Sym2.eq_swap]
      have hlhs : (∑ k : Fin n, ∑ l : Fin n,
            Z (coordOfPair α, ⟨unitMI k + unitMI l, by rw [deg_step]; simp [deg, unitMI]⟩) *
              ((if k = l then 2 else 1) * δe (Sym2.mk k l, a))) =
          ∑ k : Fin n, ∑ l : Fin n, if k = l then f k l + f k l else f k l := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        by_cases hkl : k = l <;> simp only [hkl, ↓reduceIte, f] <;> ring
      rw [hlhs, ← double_count f]
      -- Now split `∑ p : SymSlot n` via the same bijection `SymSlot n ≃ Fin n ⊕ PairLT n`:
      have hsym_split : (∑ p : SymSlot n, (f p.out.1 p.out.2 + f p.out.2 p.out.1)) =
          (∑ i : Fin n, 2 * f i i) + ∑ β : PairLT n, 2 * f β.val.1 β.val.2 := by
        let S_diag : Finset (SymSlot n) := Finset.univ.filter fun p => p.out.1 = p.out.2
        let S_off : Finset (SymSlot n) := Finset.univ.filter fun p => p.out.1 ≠ p.out.2
        have hun : Finset.univ = S_diag ∪ S_off := by
          ext p; simp [S_diag, S_off, em]
        have hdj : Disjoint S_diag S_off := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
        rw [hun, Finset.sum_union hdj]
        congr 1
        · refine Finset.sum_bij (fun p _ => p.out.1)
            (fun _ _ => Finset.mem_univ _)
            (fun p₁ hp₁ p₂ hp₂ h => by
              have h1 := (Finset.mem_filter.mp hp₁).2
              have h2 := (Finset.mem_filter.mp hp₂).2
              rw [← Sym2.mk_fst_out_snd_out p₁, ← Sym2.mk_fst_out_snd_out p₂, ← h1, ← h2, h])
            (fun i _ => ⟨Sym2.mk i i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out (Sym2.mk i i)) with ⟨a, b⟩ | ⟨a, b⟩ <;>
                  rw [a, b]⟩, by
                rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out (Sym2.mk i i)) with ⟨a, _⟩ | ⟨a, _⟩ <;>
                  exact a⟩)
            (fun p hp => by
              have h1 := (Finset.mem_filter.mp hp).2; rw [← h1]; ring)
        · refine Finset.sum_bij (fun p hp => pairOfNe (Finset.mem_filter.mp hp).2)
            (fun _ _ => Finset.mem_univ _)
            (fun p₁ hp₁ p₂ hp₂ h => by
              have h1 := congrArg (fun β : PairLT n => Sym2.mk β.val.1 β.val.2) h
              rw [sym2_mk_pairOfNe, sym2_mk_pairOfNe, Sym2.mk_fst_out_snd_out,
                Sym2.mk_fst_out_snd_out] at h1
              exact h1)
            (fun β _ => ⟨Sym2.mk β.val.1 β.val.2,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, sym2_out_ne_of_pairLT β⟩,
              pairOfNe_sym2_mk β _⟩)
            (fun p hp => by
              have hne := (Finset.mem_filter.mp hp).2
              unfold pairOfNe
              split_ifs
              · rw [hf_symm]; ring
              · rw [hf_symm]; ring)
      rw [hsym_split]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => by dsimp only [f]; ring
      · refine Finset.sum_congr rfl fun β _ => by dsimp only [f, M0, graphHessMat, Matrix.of_apply]; ring
    rw [hsplit]
    congr 1
    rw [Finset.sum_eq_single iLast]
    · intro i _ hi; rw [hdiag i a hi, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  -- Now run the triangular induction on `t : ℕ` (`t ≤ d`):
  have hind : ∀ t ≤ d, ∃ (H : JetTD n (slots n) (d + 2)) (ed : DensTD n d),
      GraphPert H ∧
      (∀ r a, t + 2 < deg a.val → H (r, a) = 0) ∧
      (∀ s a, t < deg a.val → ed (s, a) = 0) ∧
      (∀ a : TD n d, deg a.val ≤ t → dGVal H a + GVal ed a = w.2.1 a) ∧
      (∀ α : PairLT n, ∀ a : TD n d, deg a.val ≤ t → dHVal H α a + HVal ed α a = w.2.2 (α, a)) ∧
      (∀ i : Fin n, ∀ b : TD n (d - 1), deg b.val + 1 ≤ t → FVal ed i b = w.1 (i, b)) := by
    intro t
    induction t with
    | zero =>
      intro _
      let a0 : TD n d := ⟨0, by simp [deg]⟩
      let g0 : ℝ := w.2.1 a0 / 2
      let rhs0 : PairLT n → ℝ := fun α =>
        w.2.2 (α, a0) -
          2 * Z (coordOfPair α, ⟨unitMI iLast + unitMI iLast, by rw [deg_step]; simp [deg, unitMI]⟩) * g0
      let off0 : PairLT n → ℝ := M0⁻¹ *ᵥ rhs0
      let ed0 : DensTD n d := fun sa =>
        if sa.2.val ≠ 0 then 0
        else if sa.1 = Sym2.mk iLast iLast then g0
        else if h : sa.1.out.1 = sa.1.out.2 then 0
        else off0 (pairOfNe h)
      refine ⟨0, ed0, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, ?_, ?_, ?_⟩
      · intro s a ha
        have hne : a.val ≠ 0 := fun h => by rw [h] at ha; simp [deg] at ha
        simp [ed0, hne]
      · intro a ha
        have ha0 : a = a0 := Subtype.ext (by
          ext j; exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := a.val)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans ha))
        subst ha0
        have hdG0 : dGVal 0 a0 = 0 := by
          simp only [dGVal, mul_eq_zero]; right
          refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
          rw [iterPartD_zero, hdZ_zero α k, zero_mul, zero_mul]
        have hG0 : GVal ed0 a0 = 2 * g0 := by
          change LInv Z ed0 (Sum.inr (Sum.inl a0)) = _
          rw [(LInv_eq_poly hd Z ed0).2.1]
          rw [iterPartD_congr_of_ev
            (graph_adj_formulas (smoothNear_polyOfJet Z 0) (polyOfJet_graph_coord hZ)
              (smoothNear_polyOfE ed0 0)).2.1 0, iterPartD_zero]
          have hq0 : (∑ α : PairLT n, ∑ k : Fin n, ∑ l : Fin n,
              partD k (fun z => polyOfJet Z z (coordOfPair α)) 0 *
              partD l (fun z => polyOfJet Z z (coordOfPair α)) 0 * matOfE (polyOfE ed0) 0 k l) = 0 :=
            Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
              rw [hdZ_zero α k, zero_mul, zero_mul]
          rw [hq0, add_zero, Finset.sum_eq_single iLast]
          · simp only [matOfE, Matrix.of_apply, ↓reduceIte]
            have hpe := iterPartD_polyOfE_zero ed0 (Sym2.mk iLast iLast) 0
            rw [iterPartD_zero, dite_eq_left (by simp [deg])] at hpe
            rw [hpe]; simp [ed0]
          · intro i _ hi
            simp only [matOfE, Matrix.of_apply, ↓reduceIte]
            have hpe := iterPartD_polyOfE_zero ed0 (Sym2.mk i i) 0
            rw [iterPartD_zero, dite_eq_left (by simp [deg])] at hpe
            rw [hpe]
            have hne : Sym2.mk i i ≠ Sym2.mk iLast iLast := fun h => by
              rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact hi h1
            have hout : (Sym2.mk i i).out.1 = (Sym2.mk i i).out.2 := by
              rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out (Sym2.mk i i)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                rw [h1, h2]
            simp [ed0, hne, hout]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hdG0, zero_add, hG0]; dsimp only [g0]; ring
      · intro α a ha
        have ha0 : a = a0 := Subtype.ext (by
          ext j; exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := a.val)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans ha))
        subst ha0
        have hdH0 : dHVal 0 α a0 = 0 := by
          simp only [dHVal]
          refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
          have hp0 : (fun z => polyOfJet (0 : JetTD n (slots n) (d + 2)) z (coordOfPair α)) = fun _ => 0 := by
            funext z; simp [polyOfJet]
          rw [iterPartD_zero, hp0, partD_congr_of_ev (Filter.Eventually.of_forall fun _ => partD_const 0 l _) k,
            partD_const, zero_mul]
        have hH0 : HVal ed0 α a0 =
            2 * Z (coordOfPair α, ⟨unitMI iLast + unitMI iLast, by rw [deg_step]; simp [deg, unitMI]⟩) * g0 +
            ∑ β : PairLT n, M0 α β * off0 β := by
          change LInv Z ed0 (Sum.inr (Sum.inr (graphI α, a0))) = _
          rw [(LInv_eq_poly hd Z ed0).2.2]
          rw [iterPartD_congr_of_ev
            ((graph_adj_formulas (smoothNear_polyOfJet Z 0) (polyOfJet_graph_coord hZ)
              (smoothNear_polyOfE ed0 0)).2.2 α) 0, iterPartD_zero]
          have hterm (k l : Fin n) :
              partD k (partD l (fun z => polyOfJet Z z (coordOfPair α))) 0 * matOfE (polyOfE ed0) 0 k l =
              Z (coordOfPair α, ⟨unitMI k + unitMI l, by rw [deg_step]; simp [deg, unitMI]⟩) *
                ((if k = l then 2 else 1) * ed0 (Sym2.mk k l, a0)) := by
            congr 1
            · have h1 := iterPartD_step ((smoothNear_polyOfJet Z 0).pi_coord (coordOfPair α)) (unitMI k) l
              have h2 := iterPartD_step (((smoothNear_polyOfJet Z 0).pi_coord (coordOfPair α)).partD l) 0 k
              rw [zero_add, iterPartD_zero] at h2
              rw [← h2, ← h1, iterPartD_polyOfJet_zero,
                dite_eq_left ⟨fun h => by have := congrFun h l; simp [unitMI] at this,
                  by rw [deg_step]; simp [deg, unitMI]⟩]
            · simp only [matOfE, Matrix.of_apply]
              congr 1
              have hpe := iterPartD_polyOfE_zero ed0 (Sym2.mk k l) 0
              rw [iterPartD_zero, dite_eq_left (by simp [deg])] at hpe
              exact hpe
          simp_rw [hterm]
          -- Same split into diagonal + PairLT as in `hHVal_top`:
          let f : Fin n → Fin n → ℝ := fun k l =>
            Z (coordOfPair α, ⟨unitMI k + unitMI l, by rw [deg_step]; simp [deg, unitMI]⟩) *
              ed0 (Sym2.mk k l, a0)
          have hf_symm (k l : Fin n) : f l k = f k l := by
            dsimp only [f]
            have h1 : (⟨unitMI l + unitMI k, by rw [deg_step]; simp [deg, unitMI]⟩ : TD n (d + 2)) =
                ⟨unitMI k + unitMI l, by rw [deg_step]; simp [deg, unitMI]⟩ := Subtype.ext (add_comm _ _)
            rw [h1, Sym2.eq_swap]
          have h1 : (∑ k : Fin n, ∑ l : Fin n,
              Z (coordOfPair α, ⟨unitMI k + unitMI l, by rw [deg_step]; simp [deg, unitMI]⟩) *
                ((if k = l then 2 else 1) * ed0 (Sym2.mk k l, a0))) =
              ∑ k : Fin n, ∑ l : Fin n, if k = l then f k l + f k l else f k l := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
            by_cases hkl : k = l <;> simp only [hkl, ↓reduceIte, f] <;> ring
          rw [h1, ← double_count f]
          have hdiag_val (i : Fin n) : ed0 (Sym2.mk i i, a0) = if i = iLast then g0 else 0 := by
            by_cases hi : i = iLast
            · subst hi; simp [ed0, a0]
            · have hne : Sym2.mk i i ≠ Sym2.mk iLast iLast := fun h => by
                rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact hi h1
              have hout : (Sym2.mk i i).out.1 = (Sym2.mk i i).out.2 := by
                rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out (Sym2.mk i i)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                  rw [h1, h2]
              simp [ed0, a0, hi, hne, hout]
          have hoff_val (β : PairLT n) : ed0 (Sym2.mk β.val.1 β.val.2, a0) = off0 β := by
            have hne_i : β.val.1 ≠ β.val.2 := fun h => by
              have := congrArg Fin.val h; have := β.property; omega
            have hne_last : Sym2.mk β.val.1 β.val.2 ≠ Sym2.mk iLast iLast := fun h => by
              rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hne_i (h1.trans h2.symm)
            have hout_ne : (Sym2.mk β.val.1 β.val.2).out.1 ≠ (Sym2.mk β.val.1 β.val.2).out.2 := by
              rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out (Sym2.mk β.val.1 β.val.2)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [h1, h2]; exact hne_i
              · rw [h1, h2]; exact hne_i.symm
            have hpair_eq : pairOfNe hout_ne = β := by
              have h1 := sym2_mk_pairOfNe hout_ne
              rw [Sym2.mk_fst_out_snd_out] at h1
              rcases Sym2.eq_iff.mp h1 with ⟨a, b⟩ | ⟨a, b⟩
              · exact Subtype.ext (Prod.ext a b)
              · have hp1 := (pairOfNe hout_ne).property; have hp2 := β.property
                rw [a, b] at hp1; omega
            simp only [ed0, a0, ne_eq, not_true_eq_false, ↓reduceIte, hne_last, hout_ne, ↓reduceDIte, hpair_eq]
          let S_diag : Finset (SymSlot n) := Finset.univ.filter fun p => p.out.1 = p.out.2
          let S_off : Finset (SymSlot n) := Finset.univ.filter fun p => p.out.1 ≠ p.out.2
          have hun : Finset.univ = S_diag ∪ S_off := by ext p; simp [S_diag, S_off, em]
          have hdj : Disjoint S_diag S_off := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
          rw [hun, Finset.sum_union hdj]
          congr 1
          · rw [Finset.sum_eq_single (Sym2.mk iLast iLast)]
            · rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out (Sym2.mk iLast iLast)) with ⟨a, b⟩ | ⟨a, b⟩ <;>
              · rw [a, b]; dsimp only [f]; rw [hdiag_val iLast, ite_eq_left rfl]; ring
            · intro p hp hne
              have h1 := (Finset.mem_filter.mp hp).2
              have hni : p.out.1 ≠ iLast := fun he => hne (by
                rw [← Sym2.mk_fst_out_snd_out p, ← h1, he])
              rw [← h1]; dsimp only [f]; rw [hdiag_val p.out.1, ite_eq_right hni]; ring
            · intro hmem
              exfalso; apply hmem
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out (Sym2.mk iLast iLast)) with ⟨a, b⟩ | ⟨a, b⟩ <;>
                rw [a, b]
          · refine Finset.sum_bij (fun p hp => pairOfNe (Finset.mem_filter.mp hp).2)
              (fun _ _ => Finset.mem_univ _)
              (fun p₁ hp₁ p₂ hp₂ h => by
                have h1 := congrArg (fun β : PairLT n => Sym2.mk β.val.1 β.val.2) h
                rw [sym2_mk_pairOfNe, sym2_mk_pairOfNe, Sym2.mk_fst_out_snd_out,
                  Sym2.mk_fst_out_snd_out] at h1
                exact h1)
              (fun β _ => ⟨Sym2.mk β.val.1 β.val.2,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, sym2_out_ne_of_pairLT β⟩,
                pairOfNe_sym2_mk β _⟩)
              (fun p hp => by
                have hne := (Finset.mem_filter.mp hp).2
                have hval := hoff_val (pairOfNe hne)
                rw [sym2_mk_pairOfNe, Sym2.mk_fst_out_snd_out] at hval
                dsimp only [M0, graphHessMat, Matrix.of_apply]
                unfold pairOfNe at hval ⊢
                split_ifs with hlt
                · simp only [hlt, ↓reduceDIte] at hval
                  rw [hf_symm p.out.1 p.out.2]; dsimp only [f]
                  rw [Sym2.mk_fst_out_snd_out, hval]; ring
                · simp only [hlt, ↓reduceDIte] at hval
                  rw [hf_symm p.out.2 p.out.1]; dsimp only [f]
                  rw [Sym2.eq_swap, Sym2.mk_fst_out_snd_out, hval]; ring)
        rw [hdH0, zero_add, hH0]
        have hmv : (∑ β : PairLT n, M0 α β * off0 β) = rhs0 α := by
          change (M0 *ᵥ (M0⁻¹ *ᵥ rhs0)) α = rhs0 α
          rw [Matrix.mulVec_mulVec, hM0_mul, Matrix.one_mulVec]
        rw [hmv]; dsimp only [rhs0]; ring
      · intro i b hb; omega
    | succ t ih =>
      intro ht1
      obtain ⟨H_prev, ed_prev, hHp_pert, hHp_sup, hed_sup, hG_prev, hH_prev, hF_prev⟩ :=
        ih (Nat.le_of_succ_le ht1)
      -- Step A: solve `G` at degree `t + 1` via `ed_diag` on `(iLast, iLast)`:
      let ed_diag : DensTD n d := fun sa =>
        if deg sa.2.val = t + 1 ∧ sa.1 = Sym2.mk iLast iLast then
          (w.2.1 sa.2 - dGVal H_prev sa.2 - GVal ed_prev sa.2) / 2
        else 0
      -- Step B: compute residual `K` of `H` at degree `t + 1`, and `K_tilde = M0⁻¹ * K`:
      let K : PairLT n → HomMI n (t + 1) → ℝ := fun α a =>
        let a_td : TD n d := ⟨a.val, by rw [a.property]; exact ht1⟩
        w.2.2 (α, a_td) - dHVal H_prev α a_td - HVal (ed_prev + ed_diag) α a_td
      let K_tilde : PairLT n → HomMI n (t + 1) → ℝ := fun β a =>
        ∑ α : PairLT n, M0⁻¹ β α * K α a
      -- Step C: compute residual `R'` of `F` at degree `t` (supported on `deg b = t`):
      let K_ext : Fin n → Fin n → MI n → ℝ := fun i j a =>
        if h : i ≠ j ∧ deg a = t + 1 then K_tilde (pairOfNe h.1) ⟨a, h.2⟩ else 0
      let R' : Fin n → MI n → ℝ := fun i b =>
        if hb : deg b = t then
          let b_td : TD n (d - 1) := ⟨b, by omega⟩
          (∑ j ∈ Finset.univ.erase i, K_ext i j (b + unitMI j)) +
          FVal (ed_prev + ed_diag) i b_td - w.1 (i, b_td)
        else 0
      have hR'_sup (i : Fin n) (b : MI n) (hb : deg b ≠ (t + 1) - 1) : R' i b = 0 := by
        simp only [Nat.add_sub_cancel] at hb
        simp [R', hb]
      -- Step D: solve `3-cycle + star` for `u` at degree `t + 1`:
      obtain ⟨u, hu_symm, _, hu_sup, hu_eq⟩ := cycleStar_solve hn (Nat.succ_pos t) R' hR'_sup
      -- Step E: solve `σ_{2 e(0)}(h̃_β) = u β.1 β.2` for each `β : PairLT n` at degree `t + 3`:
      let c0 : SymSlot n → ℝ := fun p => 2 * e (p, ⟨0, by simp [deg]⟩)
      have hc0 : c0 ≠ 0 := by
        intro hz
        apply he0
        funext p
        have hp := congrFun hz p
        simp only [c0, Pi.zero_apply] at hp ⊢
        linarith
      choose h_tilde hh_tilde using fun β : PairLT n =>
        sigma_surj c0 hc0 (t + 1) (fun a => u β.val.1 β.val.2 a.val)
      -- Define `δH` supported on `r ≥ n` and `deg = t + 3`:
      let δH : JetTD n (slots n) (d + 2) := fun ra =>
        if h : n ≤ ra.1.val ∧ deg ra.2.val = t + 3 then
          ∑ β : PairLT n, M0 (pairOfCoord ra.1 h.1) β * h_tilde β ⟨ra.2.val, h.2⟩
        else 0
      -- Define `ed_off` supported on off-diagonal slots and `deg = t + 1`:
      let ed_off : DensTD n d := fun sa =>
        if h : deg sa.2.val = t + 1 ∧ sa.1.out.1 ≠ sa.1.out.2 then
          let β := pairOfNe h.2
          K_tilde β ⟨sa.2.val, h.1⟩ - u β.val.1 β.val.2 sa.2.val
        else 0
      let H_new := H_prev + δH
      let ed_new := ed_prev + ed_diag + ed_off
      -- Verify properties of `δH`, `ed_diag`, `ed_off`:
      have hδH_pert : GraphPert δH := by
        intro r a h
        dsimp only [δH]
        rw [dite_eq_right]
        rintro ⟨hr, hd3⟩
        rcases h with hlt | hle <;> omega
      have hδH_van : ∀ r a, deg a.val ≤ t + 2 → δH (r, a) = 0 := by
        intro r a ha
        dsimp only [δH]
        rw [dite_eq_right]
        rintro ⟨_, hd3⟩; omega
      have hed_diag_van : ∀ s a, deg a.val ≤ t → ed_diag (s, a) = 0 := by
        intro s a ha
        dsimp only [ed_diag]
        rw [ite_eq_right]
        rintro ⟨hd1, _⟩; omega
      have hed_off_van : ∀ s a, deg a.val ≤ t → ed_off (s, a) = 0 := by
        intro s a ha
        dsimp only [ed_off]
        rw [dite_eq_right]
        rintro ⟨hd1, _⟩; omega
      have hed_off_diag : ∀ i a, ed_off (Sym2.mk i i, a) = 0 := by
        intro i a
        dsimp only [ed_off]
        rw [dite_eq_right]
        rintro ⟨_, hne⟩
        rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out (Sym2.mk i i)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact hne (h1.trans h2.symm)
      have hed_off_pair (β : PairLT n) (a : TD n d) (ha : deg a.val = t + 1) :
          ed_off (Sym2.mk β.val.1 β.val.2, a) =
            K_tilde β ⟨a.val, ha⟩ - u β.val.1 β.val.2 a.val := by
        have hne_i : β.val.1 ≠ β.val.2 := fun h => by
          have := congrArg Fin.val h; have := β.property; omega
        have hout_ne : (Sym2.mk β.val.1 β.val.2).out.1 ≠ (Sym2.mk β.val.1 β.val.2).out.2 := by
          rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out (Sym2.mk β.val.1 β.val.2)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]; exact hne_i
          · rw [h1, h2]; exact hne_i.symm
        have hpair_eq : pairOfNe hout_ne = β := by
          have h1 := sym2_mk_pairOfNe hout_ne
          rw [Sym2.mk_fst_out_snd_out] at h1
          rcases Sym2.eq_iff.mp h1 with ⟨a', b'⟩ | ⟨a', b'⟩
          · exact Subtype.ext (Prod.ext a' b')
          · have hp1 := (pairOfNe hout_ne).property; have hp2 := β.property
            rw [a', b'] at hp1; omega
        dsimp only [ed_off]
        rw [dite_eq_left ⟨ha, hout_ne⟩]
        simp only [hpair_eq]
      refine ⟨H_new, ed_new, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro r a h
        change H_prev (r, a) + δH (r, a) = 0
        rw [hHp_pert r a h, hδH_pert r a h, add_zero]
      · intro r a ha
        change H_prev (r, a) + δH (r, a) = 0
        rw [hHp_sup r a (by omega)]
        dsimp only [δH]
        rw [dite_eq_right (fun h => by omega), add_zero]
      · intro s a ha
        change ed_prev (s, a) + ed_diag (s, a) + ed_off (s, a) = 0
        rw [hed_sup s a (by omega)]
        dsimp only [ed_diag, ed_off]
        rw [ite_eq_right (fun h => by omega), dite_eq_right (fun h => by omega)]
        ring
      · -- Check `(G)` for `deg a ≤ t + 1`:
        intro a ha
        have hdG_new : dGVal H_new a = dGVal H_prev a := by
          rw [hdGVal_add, hdGVal_van (fun r b hb => hδH_van r b (by omega)) ha, add_zero]
        have hG_add : GVal ed_new a = GVal ed_prev a + GVal ed_diag a + GVal ed_off a := by
          change (πGraph n d (LInv Z (ed_prev + ed_diag + ed_off))).2.1 a = _
          simp only [map_add]; rfl
        have hG_off : GVal ed_off a = 0 := by
          rw [hGVal_top hed_off_van ha]
          refine Finset.sum_eq_zero fun i _ => by rw [hed_off_diag i a, mul_zero]
        have hG_diag : GVal ed_diag a =
            if deg a.val = t + 1 then w.2.1 a - dGVal H_prev a - GVal ed_prev a else 0 := by
          rw [hGVal_top hed_diag_van ha]
          rw [Finset.sum_eq_single iLast]
          · simp only [ed_diag, and_true]
            split_ifs <;> ring
          · intro i _ hi
            dsimp only [ed_diag]
            have hne : Sym2.mk i i ≠ Sym2.mk iLast iLast := fun h => by
              rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact hi h1
            simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hdG_new, hG_add, hG_off, add_zero, hG_diag]
        by_cases ha1 : deg a.val = t + 1
        · rw [ite_eq_left ha1]; ring
        · rw [ite_eq_right ha1, add_zero]
          exact hG_prev a (by omega)
      · -- Check `(H_α)` for `deg a ≤ t + 1`:
        intro α a ha
        have hH_add : HVal ed_new α a = HVal (ed_prev + ed_diag) α a + HVal ed_off α a := by
          change (πGraph n d (LInv Z ((ed_prev + ed_diag) + ed_off))).2.2 (α, a) = _
          rw [map_add, map_add]; rfl
        rw [hdHVal_add, hH_add]
        by_cases ha1 : deg a.val = t + 1
        · have hdH_step : dHVal δH α a = ∑ β : PairLT n, M0 α β * u β.val.1 β.val.2 a.val := by
            rw [hdHVal_top hδH_van α ha, dite_eq_left ha1]
            have hδ_eval (p : SymSlot n) :
                δH (coordOfPair α, ⟨a.val + pairIndex p, by rw [deg_add, pair_degree]; have := a.property; omega⟩) =
                ∑ β : PairLT n, M0 α β *
                  h_tilde β ⟨a.val + pairIndex p, by rw [deg_add, ha1, pair_degree]⟩ := by
              dsimp only [δH]
              rw [dite_eq_left ⟨coordOfPair_ge α, by rw [deg_add, ha1, pair_degree]⟩]
              simp only [pairOfCoord_coordOfPair]
            simp_rw [hδ_eval, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun β _ => ?_
            have hcomm : (∑ p : SymSlot n, c0 p * (M0 α β * h_tilde β ⟨a.val + pairIndex p, by rw [deg_add, ha1, pair_degree]⟩)) =
                M0 α β * ∑ p : SymSlot n, c0 p * h_tilde β ⟨a.val + pairIndex p, by rw [deg_add, ha1, pair_degree]⟩ := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
            rw [show (∑ p : SymSlot n, 2 * e (p, ⟨0, by simp [deg]⟩) * (M0 α β * h_tilde β ⟨a.val + pairIndex p, by rw [deg_add, ha1, pair_degree]⟩)) =
                ∑ p : SymSlot n, c0 p * (M0 α β * h_tilde β ⟨a.val + pairIndex p, by rw [deg_add, ha1, pair_degree]⟩) from rfl,
              hcomm, hh_tilde β ⟨a.val, ha1⟩]
          have hH_step : HVal ed_off α a =
              K α ⟨a.val, ha1⟩ - ∑ β : PairLT n, M0 α β * u β.val.1 β.val.2 a.val := by
            rw [hHVal_top hed_off_van (fun i b _ => hed_off_diag i b) α ha,
              hed_off_diag iLast a, mul_zero, zero_add]
            simp_rw [hed_off_pair _ a ha1, mul_sub, Finset.sum_sub_distrib]
            congr 1
            have hmv : (∑ β : PairLT n, M0 α β * K_tilde β ⟨a.val, ha1⟩) = K α ⟨a.val, ha1⟩ := by
              change (M0 *ᵥ (M0⁻¹ *ᵥ fun γ => K γ ⟨a.val, ha1⟩)) α = _
              rw [Matrix.mulVec_mulVec, hM0_mul, Matrix.one_mulVec]
            exact hmv
          rw [hdH_step, hH_step]
          dsimp only [K]
          have ha_eq : (⟨a.val, by rw [ha1]; exact ht1⟩ : TD n d) = a := Subtype.ext rfl
          rw [ha_eq]; ring
        · -- `deg a ≤ t`: all three increments vanish!
          have hdH0 : dHVal δH α a = 0 := by rw [hdHVal_top hδH_van α ha, dite_eq_right ha1]
          have hH_off0 : HVal ed_off α a = 0 := by
            rw [hHVal_top hed_off_van (fun i b _ => hed_off_diag i b) α ha,
              hed_off_diag iLast a, mul_zero, zero_add]
            refine Finset.sum_eq_zero fun β _ => by rw [hed_off_van _ a (by omega), mul_zero]
          have hH_diag0 : HVal ed_diag α a = 0 := by
            rw [hHVal_top hed_diag_van (fun i b hi => by
              dsimp only [ed_diag]
              have hne : Sym2.mk i i ≠ Sym2.mk iLast iLast := fun h => by
                rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact hi h1
              simp [hne]) α ha, hed_diag_van _ a (by omega), mul_zero, zero_add]
            refine Finset.sum_eq_zero fun β _ => by rw [hed_diag_van _ a (by omega), mul_zero]
          have hH_prev_add : HVal (ed_prev + ed_diag) α a = HVal ed_prev α a + HVal ed_diag α a := by
            change (πGraph n d (LInv Z (ed_prev + ed_diag))).2.2 (α, a) = _
            simp only [map_add]; rfl
          rw [hdH0, add_zero, hH_prev_add, hH_diag0, hH_off0, add_zero, add_zero]
          exact hH_prev α a (by omega)
      · -- Check `(F_i)` for `deg b + 1 ≤ t + 1`:
        intro i b hb
        have hF_add : FVal ed_new i b = FVal (ed_prev + ed_diag) i b + FVal ed_off i b := by
          change (πGraph n d (LInv Z ((ed_prev + ed_diag) + ed_off))).1 (i, b) = _
          rw [map_add, map_add]; rfl
        rw [hF_add]
        by_cases hbt : deg b.val = t
        · have hF_off : FVal ed_off i b =
              (∑ j ∈ Finset.univ.erase i, K_ext i j (b.val + unitMI j)) - R' i b.val := by
            rw [hFVal_eq, hed_off_diag i, mul_zero, zero_add]
            have hterm (j : Fin n) (hj : j ∈ Finset.univ.erase i) :
                ed_off (Sym2.mk i j, ⟨b.val + unitMI j, by rw [deg_step]; have := b.property; omega⟩) =
                K_ext i j (b.val + unitMI j) - dMI j (u i j) b.val := by
              have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
              have hdeg : deg (b.val + unitMI j) = t + 1 := by rw [deg_step, hbt]
              rw [← sym2_mk_pairOfNe hij, hed_off_pair (pairOfNe hij) _ hdeg]
              have hK : K_ext i j (b.val + unitMI j) = K_tilde (pairOfNe hij) ⟨b.val + unitMI j, hdeg⟩ := by
                dsimp only [K_ext]; rw [dite_eq_left ⟨hij, hdeg⟩]
              have hu_eq' : u (pairOfNe hij).val.1 (pairOfNe hij).val.2 (b.val + unitMI j) =
                  dMI j (u i j) b.val := by
                unfold pairOfNe dMI
                split_ifs
                · rfl
                · rw [hu_symm]
              rw [hK, hu_eq']
            rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, hu_eq i b.val]
          rw [hF_off]
          dsimp only [R']
          rw [dite_eq_left hbt]
          have hb_eq : (⟨b.val, by omega⟩ : TD n (d - 1)) = b := Subtype.ext rfl
          rw [hb_eq]; ring
        · -- `deg b + 1 ≤ t`: both `ed_diag` and `ed_off` vanish on `deg b + 1 ≤ t`!
          have hle : deg b.val + 1 ≤ t := by omega
          have hF_prev_add : FVal (ed_prev + ed_diag) i b = FVal ed_prev i b + FVal ed_diag i b := by
            change (πGraph n d (LInv Z (ed_prev + ed_diag))).1 (i, b) = _
            simp only [map_add]; rfl
          have hF_diag0 : FVal ed_diag i b = 0 := by
            rw [hFVal_eq, hed_diag_van _ _ (by rw [deg_step]; exact hle), mul_zero, zero_add]
            refine Finset.sum_eq_zero fun j _ => hed_diag_van _ _ (by rw [deg_step]; exact hle)
          have hF_off0 : FVal ed_off i b = 0 := by
            rw [hFVal_eq, hed_off_van _ _ (by rw [deg_step]; exact hle), mul_zero, zero_add]
            refine Finset.sum_eq_zero fun j _ => hed_off_van _ _ (by rw [deg_step]; exact hle)
          rw [hF_prev_add, hF_diag0, hF_off0, add_zero, add_zero]
          exact hF_prev i b hle
  -- Instantiate at `t = d`!
  obtain ⟨H, ed, hH_pert, _, _, hGd, hHd, hFd⟩ := hind d le_rfl
  obtain ⟨hdF, hdG, hdH⟩ := graph_dLInv_formulas hd hZ hH_pert e
  refine ⟨H, ed, ?_⟩
  rw [map_add]
  refine Prod.ext (funext fun ⟨i, b⟩ => ?_) (Prod.ext (funext fun a => ?_) (funext fun ⟨α, a⟩ => ?_))
  · change (πGraph n d (deriv (fun t : ℝ => LInv (Z + t • H) e) 0)).1 (i, b) + FVal ed i b = w.1 (i, b)
    rw [hdF i b, zero_add]
    exact hFd i b (by have := b.property; omega)
  · change (πGraph n d (deriv (fun t : ℝ => LInv (Z + t • H) e) 0)).2.1 a + GVal ed a = w.2.1 a
    rw [hdG a]
    exact hGd a a.property
  · change (πGraph n d (deriv (fun t : ℝ => LInv (Z + t • H) e) 0)).2.2 (α, a) + HVal ed α a = w.2.2 (α, a)
    rw [hdH α a]
    exact hHd α a a.property

end Gromov.LocalDecomp.ConfGraph
end
