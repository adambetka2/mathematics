module

public import gromov.curved_nonlinear.frontier.reorder_4r4
public import gromov.curved_nonlinear.ten_fifty_six_full
public import gromov.curved.coupled.cubic

@[expose] public section

/-! # Unconditional Closure of EVERY Nullity-Two Dimension Pair With `r ≥ 2`

Proves `Gromov.Curved.Case42 n q`, `Gromov.CurvedNonlinear.NonlinearCase42 n q`,
`¬Coisotropic.Persistent n q`, and `Dilation.Lift n q` unconditionally for **every** pair
`(n, q)` with `10 ≤ n`, `slots n + 2 ≤ q` (`r = q - slots n ≥ 2`), and `n < 3 * (q - slots n + 3)` —
in particular closing:
- **`13 → 93`** (`r = 2, loss = 5`) — the previously open `r = 2` pair of `InLoss5Region`!
- **`14 → 107`** (`r = 2, loss = 6`)
- **`17 → 156`** (`r = 3, loss = 7`)
- **`19 → 194`**, **`20 → 214`**, and every higher `r ≥ 2` nullity-two pair.

Combined with `n ≤ 9` (`Layer.range42`) and `10 → 56` (`TenFiftySixFull`), this proves
`case42_nullity_two_except_11_67`: **every single nullity-two pair `(n, q)` in `ℕ × ℕ`
(`0 < n`, `slots n < q`, `n < 3 * (q - slots n + 3)`) except the single point `(11, 67)`
is now unconditionally solved!**

## Key Structural Insight (The `L₀ ≤ N₀ ⊔ M₄` Dimensional Cancellation)
For `r = q - slots n ≥ 2` and `n < 3 * (r + 3)`:
- `n ≤ 3r + 8 ≤ 4r + 6` and `loss + 8 = (n - 2(r + 2)) + 8 ≤ n` hold **automatically**!
- Let `M₄ := (pure4 A).map Pr ≤ W = range O` be the image of the universal pure fourth-order
  subspace `pure4 A ≤ ker (acts C)` (from `reorder_4r4.lean`).
- Peeling `m - 3 = r - 1` rows out of `Reorder.Obstructed S M₄` produces a board `C = D e` with
  `finrank M₄ + 2(m - 3) ≤ finrank L₀` where `L₀ = (ker (acts C)).map Pr`.
- For ANY `(k, r)` and ANY symmetry variant `C'` of `C` (column swap / cyclic axis perm, which
  preserves `ker (acts C') = ker (acts C)`), let
  `N₀ := (ker (acts C') ∩ ker (readT C' k r)).map Pr ≤ L₀`.
  Because `pure4 A ≤ ker (acts C')` surjects onto traceless `3 × 3` blocks under `readT C' k r`
  (`image_eq_pure4_of_room`), every `v₀ ∈ ker (acts C')` decomposes as `(v₀ - v₄) + v₄` with
  `v₀ - v₄ ∈ ker (acts C') ∩ ker (readT C' k r)` and `v₄ ∈ pure4 A`. Hence:
    `L₀ ≤ N₀ ⊔ M₄`,
  so `finrank M₄` cancels from both sides and yields the **unconditional** bound:
    `finrank (W ⧸ N₀) ≤ finrank W - 2(m - 3)`!
- **Persistent (`finrank W ≤ loss - 1`)**: `finrank (W ⧸ L₀) ≤ finrank (W ⧸ N₀) ≤ n - 4r - 3 ≤ 3`,
  reproducing the exact 4-proposal third- and fourth-order machinery of `10 → 56` (`IntNet4`,
  `Layer`, `Torsion.Square`, `SymbolPairClass`, `BranchPCert`) across all 6 symmetry variants of `C`.
- **Moving (`finrank W ≤ loss`)**: `finrank (W ⧸ N₀) ≤ n - 4r - 2 ≤ 4` gives `TenFiftySix.Five`,
  killing every stationary root via `MovingM2.CanMove3`; for moving ratios, either
  `1 ≤ finrank M₄` gives `finrank (W ⧸ L₀) ≤ 3` (`Coupled.Free.impossible`), or `finrank M₄ = 0`
  gives `O|_{pure4} = 0` directly, killing `HUniv0 C k = 0` via `MovingM1.deriv_HUniv0_fourth`. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Gromov.Targets Gromov.Jets Gromov.Curved Gromov.Curved.Conormal Gromov.CurvedNonlinear
open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module MvPolynomial
open Overlap Reorder Many Mixed Coupled IsLocalRing
open Pencil (raw reads brackets atSymbol_field samples CanMove plane linear_plane Red pole red_scale)
open Gromov.CurvedNonlinear.Next42
open Gromov.CurvedNonlinear.TenFiftySix
open Gromov.CurvedNonlinear.MovingM1
open Gromov.CurvedNonlinear.MovingM2
open Gromov.CurvedNonlinear.MovingM2R3
open Gromov.CurvedNonlinear.PersistentTenFiftySix
open Gromov.CurvedNonlinear.SymbolPairClass
open Gromov.CurvedNonlinear.BranchPCert

namespace Gromov.CurvedNonlinear.Frontier

/-! ### 1. General-Loss Coupled Prescribing, Board Symmetries, and `L₀ ≤ N₀ ⊔ M₄` Cancellation -/

section KernelCancel

variable {n q loss d : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {b c : Sym n K} {t : SymSlot n} {A : Adapter p ν}

/-- Simultaneous third- and fourth-order prescribing under any `Room ... loss` with
`loss + 8 ≤ n` and `9 ≤ n`. -/
theorem prescribe_of_room (B : Board A ξ d) (k : Bool) (r : K)
    (h : Room A.mat ξ b c t loss) (hn : loss + 8 ≤ n) (hn9 : 9 ≤ n)
    (U : Data K) {T : Block K} (ht : traceless T) :
    ∃ v ∈ raw A, readData B k v = U ∧ readT B k r v = T := by
  obtain ⟨v, hv, he⟩ := raw_data_of_room B k h hn U
  have hd : traceless (T - readT B k r v) := by
    have hh := read_trace B k r hv
    simp only [traceless, Pi.sub_apply] at ht hh ⊢
    linear_combination ht - hh
  obtain ⟨w, hw_pure, hw_T⟩ := image_eq_pure4_of_room B k r h hn hn9 hd
  have hw_reads : reads B w.val = 0 := LinearMap.mem_ker.mp (pure4_le_ker_acts B hw_pure)
  have hw_data : readData B k w.val = 0 := by
    change extract k (reads B w.val) = 0
    rw [hw_reads]; rfl
  refine ⟨v + w.val, (raw A).add_mem hv w.2, ?_, ?_⟩
  · rw [map_add, he, hw_data, add_zero]
  · rw [map_add, hw_T, add_sub_cancel]

/-- Coupled kernel `ker (acts B) ∩ ker (readT B k r)` inside `↥(raw A)`. -/
def kerFull (B : Board A ξ d) (k : Bool) (r : K) : Submodule K ↥(raw A) :=
  LinearMap.ker (acts B) ⊓ LinearMap.ker ((readT B k r).comp (raw A).subtype)

/-- **Core Decomposition (`L₀ ≤ N₀ ⊔ M₄`)**: because `pure4 A ≤ ker (acts B)` surjects onto
traceless `3 × 3` blocks under `readT B k r`, the image of `ker (acts B)` under ANY linear map `Pr`
lies inside the sum of the images of `kerFull B k r` and `pure4 A`. -/
theorem acts_map_le_kerFull_sup_pure4 {W : Type} [AddCommGroup W] [Module K W]
    (B : Board A ξ d) (k : Bool) (r : K)
    (h : Room A.mat ξ b c t loss) (hn : loss + 8 ≤ n) (hn9 : 9 ≤ n)
    (Pr : ↥(raw A) →ₗ[K] W) :
    (LinearMap.ker (acts B)).map Pr ≤ (kerFull B k r).map Pr ⊔ (pure4 A).map Pr := by
  rintro y ⟨v₀, hv₀, rfl⟩
  have ht : traceless (readT B k r v₀.val) := read_trace B k r v₀.2
  obtain ⟨v₄, hv₄_mem, hv₄_T⟩ := image_eq_pure4_of_room B k r h hn hn9 ht
  have hv_acts : v₀ - v₄ ∈ LinearMap.ker (acts B) :=
    Submodule.sub_mem _ hv₀ (pure4_le_ker_acts B hv₄_mem)
  have hv_T : v₀ - v₄ ∈ LinearMap.ker ((readT B k r).comp (raw A).subtype) := by
    rw [LinearMap.mem_ker]
    change readT B k r (v₀.val - v₄.val) = 0
    rw [map_sub, hv₄_T, sub_self]
  have h1 : Pr (v₀ - v₄) ∈ (kerFull B k r).map Pr := ⟨v₀ - v₄, ⟨hv_acts, hv_T⟩, rfl⟩
  have h2 : Pr v₄ ∈ (pure4 A).map Pr := ⟨v₄, hv₄_mem, rfl⟩
  have heq : Pr v₀ = Pr (v₀ - v₄) + Pr v₄ := by rw [map_sub, sub_add_cancel]
  rw [heq]
  exact Submodule.add_mem_sup h1 h2

/-- **Dimensional Cancellation**: if `finrank M₄ + k₀ ≤ finrank L₀`, then `k₀ ≤ finrank N₀`
and hence `finrank (W ⧸ N₀) ≤ finrank W - k₀`, completely cancelling `finrank M₄`! -/
theorem finrank_kerFull_ge {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
    (B : Board A ξ d) (k : Bool) (r : K)
    (h : Room A.mat ξ b c t loss) (hn : loss + 8 ≤ n) (hn9 : 9 ≤ n)
    (Pr : ↥(raw A) →ₗ[K] W) {k₀ : ℕ}
    (hrank : finrank K ↥((pure4 A).map Pr) + k₀ ≤ finrank K ↥((LinearMap.ker (acts B)).map Pr)) :
    k₀ ≤ finrank K ↥((kerFull B k r).map Pr) := by
  have hle := Submodule.finrank_mono (acts_map_le_kerFull_sup_pure4 B k r h hn hn9 Pr)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq ((kerFull B k r).map Pr) ((pure4 A).map Pr)
  omega

/-- Swap index permutation on `Quadratic.I = Fin 6` matching `swapColBoard`. -/
private def swapColIdx (a : Quadratic.I) : Quadratic.I :=
  match a with
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4

private lemma swapColBoard_six (B : Board A ξ d) (a : Quadratic.I) :
    (swapColBoard B).six a = B.six (swapColIdx a) := by
  fin_cases a <;> simp [Board.six, swapColIdx, swapColBoard_out, join]

theorem ker_acts_swapColBoard (B : Board A ξ d) :
    LinearMap.ker (acts (swapColBoard B)) = LinearMap.ker (acts B) := by
  ext v
  simp only [LinearMap.mem_ker]
  change reads (swapColBoard B) v.val = 0 ↔ reads B v.val = 0
  have hbr (a b' : Quadratic.I) :
      brackets (swapColBoard B) a b' = brackets B (swapColIdx a) (swapColIdx b') := by
    simp [brackets, swapColBoard_six]
  have hinv (a : Quadratic.I) : swapColIdx (swapColIdx a) = a := by fin_cases a <;> rfl
  constructor
  · intro h0
    funext a b'
    have h1 := congrFun (congrFun h0 (swapColIdx a)) (swapColIdx b')
    change Pencil.atSymbol ξ (brackets (swapColBoard B) (swapColIdx a) (swapColIdx b')) v.val = 0 at h1
    rw [hbr, hinv, hinv] at h1
    exact h1
  · intro h0
    funext a b'
    change Pencil.atSymbol ξ (brackets (swapColBoard B) a b') v.val = 0
    rw [hbr]
    exact congrFun (congrFun h0 (swapColIdx a)) (swapColIdx b')

/-- Axis index permutation on `Quadratic.I = Fin 6` matching `permAxisBoard B σ`. -/
private def permAxisIdx (σ : Cut ≃ Cut) (a : Quadratic.I) : Quadratic.I :=
  match a with
  | 0 => fstCol (σ 0) | 1 => sndCol (σ 0)
  | 2 => fstCol (σ 1) | 3 => sndCol (σ 1)
  | 4 => fstCol (σ 2) | 5 => sndCol (σ 2)

private lemma permAxisBoard_six (B : Board A ξ d) (σ : Cut ≃ Cut) (a : Quadratic.I) :
    (permAxisBoard B σ).six a = B.six (permAxisIdx σ a) := by
  have hfst (j : Cut) : B.six (fstCol j) = B.out j false := by fin_cases j <;> rfl
  have hsnd (j : Cut) : B.six (sndCol j) = B.out j true := by fin_cases j <;> rfl
  fin_cases a
  · change (permAxisBoard B σ).out 0 false = B.six (fstCol (σ 0)); rw [hfst]; exact permAxisBoard_out B σ 0 false
  · change (permAxisBoard B σ).out 0 true = B.six (sndCol (σ 0)); rw [hsnd]; exact permAxisBoard_out B σ 0 true
  · change (permAxisBoard B σ).out 1 false = B.six (fstCol (σ 1)); rw [hfst]; exact permAxisBoard_out B σ 1 false
  · change (permAxisBoard B σ).out 1 true = B.six (sndCol (σ 1)); rw [hsnd]; exact permAxisBoard_out B σ 1 true
  · change (permAxisBoard B σ).out 2 false = B.six (fstCol (σ 2)); rw [hfst]; exact permAxisBoard_out B σ 2 false
  · change (permAxisBoard B σ).out 2 true = B.six (sndCol (σ 2)); rw [hsnd]; exact permAxisBoard_out B σ 2 true

private lemma permAxisIdx_fst (σ : Cut ≃ Cut) (j : Cut) :
    permAxisIdx σ (fstCol j) = fstCol (σ j) := by
  fin_cases j <;> rfl

private lemma permAxisIdx_snd (σ : Cut ≃ Cut) (j : Cut) :
    permAxisIdx σ (sndCol j) = sndCol (σ j) := by
  fin_cases j <;> rfl

private lemma permAxisIdx_symm (σ : Cut ≃ Cut) (a : Quadratic.I) :
    permAxisIdx σ (permAxisIdx σ.symm a) = a := by
  fin_cases a
  · exact (permAxisIdx_fst σ (σ.symm 0)).trans (by rw [σ.apply_symm_apply]; rfl)
  · exact (permAxisIdx_snd σ (σ.symm 0)).trans (by rw [σ.apply_symm_apply]; rfl)
  · exact (permAxisIdx_fst σ (σ.symm 1)).trans (by rw [σ.apply_symm_apply]; rfl)
  · exact (permAxisIdx_snd σ (σ.symm 1)).trans (by rw [σ.apply_symm_apply]; rfl)
  · exact (permAxisIdx_fst σ (σ.symm 2)).trans (by rw [σ.apply_symm_apply]; rfl)
  · exact (permAxisIdx_snd σ (σ.symm 2)).trans (by rw [σ.apply_symm_apply]; rfl)

theorem ker_acts_permAxisBoard (B : Board A ξ d) (σ : Cut ≃ Cut) :
    LinearMap.ker (acts (permAxisBoard B σ)) = LinearMap.ker (acts B) := by
  ext v
  simp only [LinearMap.mem_ker]
  change reads (permAxisBoard B σ) v.val = 0 ↔ reads B v.val = 0
  have hbr (a b' : Quadratic.I) :
      brackets (permAxisBoard B σ) a b' = brackets B (permAxisIdx σ a) (permAxisIdx σ b') := by
    simp [brackets, permAxisBoard_six]
  constructor
  · intro h0
    funext a b'
    have h1 := congrFun (congrFun h0 (permAxisIdx σ.symm a)) (permAxisIdx σ.symm b')
    change Pencil.atSymbol ξ
      (brackets (permAxisBoard B σ) (permAxisIdx σ.symm a) (permAxisIdx σ.symm b')) v.val = 0 at h1
    rw [hbr, permAxisIdx_symm, permAxisIdx_symm] at h1
    exact h1
  · intro h0
    funext a b'
    change Pencil.atSymbol ξ (brackets (permAxisBoard B σ) a b') v.val = 0
    rw [hbr]
    exact congrFun (congrFun h0 (permAxisIdx σ a)) (permAxisIdx σ b')

end KernelCancel

/-! ### 2. Moving-Prime Exclusion Under Peeled Quotient Bounds (`finrank (W ⧸ N₀) ≤ 4`) -/

section PeeledMoving

variable {n q loss d : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {b c : Sym n K} {t : SymSlot n} {A : Adapter p ν}

/-- `finrank (range O ⧸ N₀) ≤ 4` lifts directly to `TenFiftySix.Five (info C k) (blockT C k r) r`. -/
theorem five_of_quot4 (C : Board A ξ d) (k : Bool) (r : K)
    (h : Room A.mat ξ b c t loss) (hn : loss + 8 ≤ n) (hn9 : 9 ≤ n)
    (O : ↥(raw A) →ₗ[K] (Fin n → K))
    (ho : ∀ u : ↥(raw A), O u = 0 → ∃ δ : Derivation ℚ K K,
      (∀ i, δ (ξ i) = 0) ∧
      (∀ f ∈ samples (brackets C), δ (p f) = u.val f) ∧
      (∀ a : Quadratic.I, ∀ f ∈ samples (nest C a), δ (p f) = u.val f))
    (hquotN : finrank K (↥(range O) ⧸ (kerFull C k r).map O.rangeRestrict) ≤ 4) :
    Five (info C k) (blockT C k r) r := by
  classical
  let Pr := O.rangeRestrict
  let N₀ := (kerFull C k r).map Pr
  have hquotN' : finrank K (↥(range O) ⧸ N₀) ≤ 4 := hquotN
  intro P₁ P₂ P₃ P₄ P₅ C₁ C₂ C₃ hC₁ hC₂ hC₃
  have ht0 : traceless (0 : Block K) := by simp [traceless]
  obtain ⟨a₁, ha₁, ha₁', ha₁''⟩ := prescribe_of_room C k r h hn hn9 P₁ hC₁
  obtain ⟨a₂, ha₂, ha₂', ha₂''⟩ := prescribe_of_room C k r h hn hn9 P₂ hC₂
  obtain ⟨a₃, ha₃, ha₃', ha₃''⟩ := prescribe_of_room C k r h hn hn9 P₃ hC₃
  obtain ⟨a₄, ha₄, ha₄', ha₄''⟩ := prescribe_of_room C k r h hn hn9 P₄ ht0
  obtain ⟨a₅, ha₅, ha₅', ha₅''⟩ := prescribe_of_room C k r h hn hn9 P₅ ht0
  let u₁ : ↥(raw A) := ⟨a₁, ha₁⟩
  let u₂ : ↥(raw A) := ⟨a₂, ha₂⟩
  let u₃ : ↥(raw A) := ⟨a₃, ha₃⟩
  let u₄ : ↥(raw A) := ⟨a₄, ha₄⟩
  let u₅ : ↥(raw A) := ⟨a₅, ha₅⟩
  let φ : (Fin 5 → K) →ₗ[K] (↥(range O) ⧸ N₀) :=
    N₀.mkQ.comp (Fintype.linearCombination K ![Pr u₁, Pr u₂, Pr u₃, Pr u₄, Pr u₅])
  have hni : ¬ Function.Injective φ := by
    intro hinj
    have hr := Submodule.finrank_le (range φ)
    rw [finrank_range_of_inj hinj, finrank_pi, Fintype.card_fin] at hr
    omega
  rw [injective_iff_map_eq_zero] at hni
  push Not at hni
  obtain ⟨v, hv, hvne⟩ := hni
  have hmem : v 0 • Pr u₁ + v 1 • Pr u₂ + v 2 • Pr u₃ + v 3 • Pr u₄ + v 4 • Pr u₅ ∈ N₀ := by
    rw [← Submodule.Quotient.mk_eq_zero]
    simpa [φ, Fintype.linearCombination_apply, Fin.sum_univ_five] using hv
  obtain ⟨v₀, ⟨hv₀_acts, hv₀_T⟩, hPv₀⟩ := hmem
  let u : ↥(raw A) := v 0 • u₁ + v 1 • u₂ + v 2 • u₃ + v 3 • u₄ + v 4 • u₅ - v₀
  have hOu : O u = 0 := congrArg Subtype.val (show Pr u = 0 by
    simp only [u, map_sub, map_add, map_smul, hPv₀, sub_self])
  obtain ⟨δ, hξ, hbr, hnest⟩ := ho u hOu
  have hv0_data : readData C k v₀.val = 0 := by
    have hr0 : reads C v₀.val = 0 := LinearMap.mem_ker.mp hv₀_acts
    change extract k (reads C v₀.val) = 0
    rw [hr0]; rfl
  have hv0_T' : readT C k r v₀.val = 0 := LinearMap.mem_ker.mp hv₀_T
  have he (i j) : δ (C.omegaForm i j) = reads C u.val i j :=
    atSymbol_field (F := brackets C) (v := u.val) δ hξ hbr i j
  have hev : Evolves (info C k) δ (readData C k u.val) := by
    rw [← extract_info]
    exact ⟨fun _ => he _ _, fun _ _ => he _ _, fun _ => he _ _⟩
  have hdata : readData C k u.val =
      v 0 • P₁ + v 1 • P₂ + v 2 • P₃ + v 3 • P₄ + v 4 • P₅ := by
    simp only [u, u₁, u₂, u₃, u₄, u₅, Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul,
      map_sub, map_add, map_smul, ha₁', ha₂', ha₃', ha₄', ha₅', hv0_data, sub_zero]
  rw [hdata] at hev
  refine ⟨v 0, v 1, v 2, v 3, v 4, δ, ?_, hev, fun hr i j => ?_⟩
  · by_contra! hz
    exact hvne (by funext l; fin_cases l <;> simp [hz])
  · have hT : readT C k r u.val = v 0 • C₁ + v 1 • C₂ + v 2 • C₃ := by
      simp only [u, u₁, u₂, u₃, u₄, u₅, Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul,
        map_sub, map_add, map_smul, ha₁'', ha₂'', ha₃'', ha₄'', ha₅'', hv0_T', smul_zero,
        add_zero, sub_zero]
    rw [← hT]
    exact rateT C k r δ hr (fun a => atSymbol_field (F := nest C a) (v := u.val) δ hξ (hnest a)) i j

/-- `finrank (range O ⧸ L₀) ≤ 3` lifts directly to `Coupled.Free (info C k)`. -/
theorem free4_of_quot3 (C : Board A ξ d) (k : Bool)
    (h : Room A.mat ξ b c t loss) (hn : loss + 8 ≤ n)
    (O : ↥(raw A) →ₗ[K] (Fin n → K))
    (ho : ∀ u : ↥(raw A), O u = 0 → ∃ δ : Derivation ℚ K K,
      (∀ i, δ (ξ i) = 0) ∧
      (∀ f ∈ samples (brackets C), δ (p f) = u.val f))
    (hquotL : finrank K (↥(range O) ⧸ (LinearMap.ker (acts C)).map O.rangeRestrict) ≤ 3) :
    Coupled.Free (info C k) := by
  classical
  let Pr := O.rangeRestrict
  let L₀ := (LinearMap.ker (acts C)).map Pr
  have hquotL' : finrank K (↥(range O) ⧸ L₀) ≤ 3 := hquotL
  intro P₁ P₂ P₃ P₄
  obtain ⟨a₁, ha₁, ha₁'⟩ := raw_data_of_room C k h hn P₁
  obtain ⟨a₂, ha₂, ha₂'⟩ := raw_data_of_room C k h hn P₂
  obtain ⟨a₃, ha₃, ha₃'⟩ := raw_data_of_room C k h hn P₃
  obtain ⟨a₄, ha₄, ha₄'⟩ := raw_data_of_room C k h hn P₄
  let u₁ : ↥(raw A) := ⟨a₁, ha₁⟩
  let u₂ : ↥(raw A) := ⟨a₂, ha₂⟩
  let u₃ : ↥(raw A) := ⟨a₃, ha₃⟩
  let u₄ : ↥(raw A) := ⟨a₄, ha₄⟩
  let φ : (Fin 4 → K) →ₗ[K] (↥(range O) ⧸ L₀) :=
    L₀.mkQ.comp (Fintype.linearCombination K ![Pr u₁, Pr u₂, Pr u₃, Pr u₄])
  have hni : ¬ Function.Injective φ := by
    intro hinj
    have hr := Submodule.finrank_le (range φ)
    rw [finrank_range_of_inj hinj, finrank_pi, Fintype.card_fin] at hr
    omega
  rw [injective_iff_map_eq_zero] at hni
  push Not at hni
  obtain ⟨v, hv, hvne⟩ := hni
  have hmem : v 0 • Pr u₁ + v 1 • Pr u₂ + v 2 • Pr u₃ + v 3 • Pr u₄ ∈ L₀ := by
    rw [← Submodule.Quotient.mk_eq_zero]
    simpa [φ, Fintype.linearCombination_apply, Fin.sum_univ_four] using hv
  obtain ⟨v₀, hv₀, hPv₀⟩ := hmem
  let u : ↥(raw A) := v 0 • u₁ + v 1 • u₂ + v 2 • u₃ + v 3 • u₄ - v₀
  have hOu : O u = 0 := congrArg Subtype.val (show Pr u = 0 by
    simp only [u, map_sub, map_add, map_smul, hPv₀, sub_self])
  obtain ⟨δ, hξ, hbr⟩ := ho u hOu
  have hv0_data : readData C k v₀.val = 0 := by
    have hr0 : reads C v₀.val = 0 := LinearMap.mem_ker.mp hv₀
    change extract k (reads C v₀.val) = 0
    rw [hr0]; rfl
  have he (i j) : δ (C.omegaForm i j) = reads C u.val i j :=
    atSymbol_field (F := brackets C) (v := u.val) δ hξ hbr i j
  have hev : Evolves (info C k) δ (readData C k u.val) := by
    rw [← extract_info]
    exact ⟨fun _ => he _ _, fun _ _ => he _ _, fun _ => he _ _⟩
  have hdata : readData C k u.val = v 0 • P₁ + v 1 • P₂ + v 2 • P₃ + v 3 • P₄ := by
    simp only [u, u₁, u₂, u₃, u₄, Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul,
      map_sub, map_add, map_smul, ha₁', ha₂', ha₃', ha₄', hv0_data, sub_zero]
  rw [hdata] at hev
  refine ⟨v 0, v 1, v 2, v 3, δ, ?_, hev⟩
  by_contra! hz
  exact hvne (by funext l; fin_cases l <;> simp [hz])

/-- When `O` vanishes on all of `pure4 A` and `Free5 (info C k)` holds, every varying-ratio
`Mixed.Direction` is immediately killed by differentiating `HUniv0 C k = 0` directly along
`p ∘ C.V i u_pol 2 ∈ pure4 A`. -/
theorem no_moving_of_free5_and_pure4_zero (C : Board A ξ d) (k : Bool) (r : K)
    (h : Room A.mat ξ b c t loss) (hn : loss + 8 ≤ n) (hn9 : 9 ≤ n)
    (O : ↥(raw A) →ₗ[K] (Fin n → K))
    (ho : ∀ u : ↥(raw A), O u = 0 → ∃ δ : Derivation ℚ K K,
      (∀ i, δ (ξ i) = 0) ∧
      (∀ f ∈ samples (brackets C), δ (p f) = u.val f) ∧
      (∀ a : Quadratic.I, ∀ f ∈ samples (nest C a), δ (p f) = u.val f))
    (hfree : Free5 (info C k))
    (hpure4 : ∀ v ∈ pure4 A, O v = 0)
    {E : Type} [Field E] [CharZero E] {w : RingS n q →+* E} {u : E}
    (hj : Quadratic.Closed (horizontal q) (RingHom.ker w))
    (hd : Mixed.Direction (eval₂Hom p ξ) w (Mixed.column C k) (Mixed.column C (!k)) u r)
    (hh : ∃ i, atAxis (eval₂Hom p ξ) r (axis (poisson (horizontal q))
      (Mixed.column C k) (Mixed.column C (!k))) i ≠ 0) : False := by
  have he (m : Bool) : ∀ i, eval₂Hom p ξ (Mixed.column C m i) = 0 := fun i => C.zero_out i m
  obtain ⟨D, hEv⟩ := hamilton hd hj (he k) (he (!k))
  let U : Data K := info C k
  have hid : Coupled.Identity U := fun y => by
    simpa only [U, info, read_axis anti, test_axis anti] using continuum hd hEv (he (!k)) hh y
  have hH0 : HUniv0 C k = 0 := HUniv0_eq_zero C k r hj hd hh
  obtain ⟨i, hi⟩ := visible_of_free5 hfree hid
  have hint_zero : ∀ w' : Vec n K, Integral w' →
      dotADf C k w' * (U.1 i * dotADf C k w' * quad (C.vec (!k)) w' +
        coeffQuadB C k i w' * quad (C.vec k) w') = 0 := by
    intro w' hw'
    choose z hz using hw'
    let u_pol : Fin n → Pol n q := fun l => (z l : Pol n q)
    have hpu : p ∘ u_pol = w' := by ext l; simp [u_pol, hz]
    have hu_int : Integral u_pol := fun l => ⟨z l, rfl⟩
    let a5 : ↥(raw A) := ⟨p ∘ C.V i u_pol 2, raw_fourth _ _ (by omega)⟩
    have ha5_mem : a5 ∈ pure4 A :=
      Submodule.subset_span ⟨A.index (C.P.axis i), u_pol, hu_int, rfl⟩
    obtain ⟨δ, hi_δ, hbr, hnest_s⟩ := ho a5 (hpure4 a5 ha5_mem)
    have hω0 (a b' : Quadratic.I) : δ (C.omegaForm a b') = 0 := by
      change δ (eval₂Hom p ξ (brackets C a b')) = 0
      rw [atSymbol_field (F := brackets C) (v := a5.val) δ hi_δ hbr a b']
      change reads C (p ∘ C.V i u_pol 2) a b' = 0
      rw [fourth_zero C i u_pol hu_int]; rfl
    have hnest (a b' c' : Quadratic.I) :
        δ (eval₂Hom p ξ (nest C a b' c')) =
          1 * eval₂Hom p ξ (dx (C.V i u_pol 2) (nest C a b' c')) := by
      rw [one_mul, atSymbol_field (F := nest C a) (v := a5.val) δ hi_δ (hnest_s a) b' c',
        Pencil.atSymbol_push]
    have hdH := congrArg δ hH0
    rw [map_zero, deriv_HUniv0_fourth C k i u_pol hu_int 1 δ hω0 hnest, hpu, one_mul,
      mul_assoc (p A.scale)] at hdH
    exact (mul_eq_zero.mp hdH).resolve_left A.unit
  have hsurj_b : Function.Surjective (projection C.F (C.vec k)) := by
    have hmem : member C k 0 = C.vec k := by simp [member]
    simpa only [hmem] using project_of_room C.F (member_room_of_room C k 0 h) hn
  have hsurj_c : Function.Surjective (projection C.F (C.vec (!k))) := by
    have hmem : member C (!k) 0 = C.vec (!k) := by simp [member]
    simpa only [hmem] using project_of_room C.F (member_room_of_room C (!k) 0 h) hn
  let P_df : Poly n K := linPoly (dotADf C k)
  let P_rem : Poly n K :=
    MvPolynomial.C (U.1 i) * P_df * normPoly (C.vec (!k)) +
      linPoly (coeffQuadB C k i) * normPoly (C.vec k)
  have hprod0 : P_df * P_rem = 0 := by
    apply funext_set (fun _ => Set.range (fun z : ℤ => (z : K)))
      (fun _ => Set.infinite_range_of_injective (Int.cast_injective (α := K)))
    intro w' hw'
    have hint : Integral w' := fun l => by
      obtain ⟨z, hz⟩ := hw' l (Set.mem_univ _)
      exact ⟨z, hz.symm⟩
    simp only [P_df, P_rem, map_mul, map_add, eval_linPoly, MvPolynomial.eval_C, eval_norm, map_zero]
    exact hint_zero w' hint
  have hPdf_ne : P_df ≠ 0 := by
    obtain ⟨w1, hw1⟩ := hsurj_b (Mixed.unit i)
    intro h0
    have hev := congrArg (MvPolynomial.eval w1) h0
    simp only [P_df, eval_linPoly, map_zero, dotADf, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, smul_eq_mul, hw1] at hev
    have hsum : ∑ m : H, U.1 m * (Mixed.unit i : H → K) m = U.1 i := by
      fin_cases i <;> simp [Fin.sum_univ_three, Mixed.unit]
    rw [hsum] at hev
    exact hi hev
  have hPrem0 : P_rem = 0 := (mul_eq_zero.mp hprod0).resolve_left hPdf_ne
  have hL1_ne : (U.1 i • dotADf C k) ≠ 0 := by
    obtain ⟨w1, hw1⟩ := hsurj_b (Mixed.unit i)
    intro h0
    have hev := LinearMap.congr_fun h0 w1
    simp only [LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul, dotADf,
      LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, hw1] at hev
    have hsum : ∑ m : H, U.1 m * (Mixed.unit i : H → K) m = U.1 i := by
      fin_cases i <;> simp [Fin.sum_univ_three, Mixed.unit]
    rw [hsum] at hev
    exact mul_ne_zero hi hi hev
  exact no_quad_linear_relation C k hL1_ne hsurj_c fun w' => by
    have hev := congrArg (MvPolynomial.eval w') hPrem0
    simpa only [P_rem, P_df, map_add, map_mul, MvPolynomial.eval_C, eval_linPoly, eval_norm,
      map_zero, LinearMap.smul_apply, smul_eq_mul] using hev

/-- Any `Five (info C k) (blockT C k r) r` rules out a stationary `Mixed.Direction` via
`MovingM2`'s 6-orbit `GL₃` classification (`exclude_subcase1..4c`). -/
theorem no_stationary_of_five [IsAlgClosed K] (C : Board A ξ d) (k : Bool) (r : K)
    (hfive : Five (info C k) (blockT C k r) r)
    {E : Type} [Field E] [CharZero E] {w : RingS n q →+* E} {u : E}
    (hj : Quadratic.Closed (horizontal q) (RingHom.ker w))
    (hd : Mixed.Direction (eval₂Hom p ξ) w (Mixed.column C k) (Mixed.column C (!k)) u r)
    (hz : ∀ i, atAxis (eval₂Hom p ξ) r (axis (poisson (horizontal q))
      (Mixed.column C k) (Mixed.column C (!k))) i = 0) : False := by
  have he (m : Bool) : ∀ i, eval₂Hom p ξ (Mixed.column C m i) = 0 := fun i => C.zero_out i m
  obtain ⟨D, hEv, hD⟩ := hamilton_with_pulse hd hj (he k) (he (!k))
  obtain ⟨v0, hv0_ne, hv0_hid⟩ := stationary_witness hd hEv hz
  have hz_quad : ∀ i, quadLine (info C k) r i = 0 := by
    simpa only [info, read_axis anti] using hz
  have hM : CanMove3 (blockB C k r) (blockT C k r) := by
    intro B1 B2 B3 T1 T2 T3 h1 h2 h3
    obtain ⟨δ, x, y, z, hnz, hr, hv, ht⟩ := Five.joint hfive hz_quad B1 B2 B3 T1 T2 T3 h1 h2 h3
    have hc := cross_change anti hv hr (by intro i; simp [Mixed.adjust])
    refine ⟨δ, x, y, z, hnz, fun i j => ?_, ht⟩
    simpa only [blockB, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Mixed.adjust,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hc i j
  let B0 := blockB C k r
  let T0 := blockT C k r
  by_cases hax : ∀ i : H, axial B0 i = 0
  · exact exclude_subcase1 hM hax
  · push Not at hax
    by_cases hdet : det3 B0 ≠ 0
    · exact exclude_subcase2 hM hdet hax hv0_ne hv0_hid
    · push Not at hdet
      by_cases hcof : cof3 B0 = 0
      · exact exclude_subcase3 hM hcof hax
      · by_cases hsym : cof3 B0 = matT3 (cof3 B0)
        · exact exclude_subcase4a hM hdet hcof hsym
        · by_cases htr : trBtAdj B0 ≠ 0
          · exact exclude_subcase4b hM hdet hcof hsym htr hv0_ne hv0_hid
          · push Not at htr
            exact exclude_subcase4c hM hdet hcof hsym htr fun hax0 =>
              stationary_witness_R3 anti hd hEv hD (he (!k)) hz hax0

/-- **Unified Peeled Moving Exclusion**: if a board `C` satisfies
`finrank M₄ + k₀ ≤ finrank L₀` and `finrank (range O) ≤ k₀ + 4`, then NO Poisson-closed prime `J`
through `(p, ξ)` can contain all adapted minors. -/
theorem exclude_moving_of_peeled [IsAlgClosed K]
    (C : Board A ξ d) (h : Room A.mat ξ b c t loss) (hn : loss + 8 ≤ n) (hn9 : 9 ≤ n)
    (O : ↥(raw A) →ₗ[K] (Fin n → K))
    (ho : ∀ u : ↥(raw A), O u = 0 → ∃ δ : Derivation ℚ K K,
      (∀ i, δ (ξ i) = 0) ∧
      (∀ f ∈ samples (brackets C), δ (p f) = u.val f) ∧
      (∀ a : Quadratic.I, ∀ f ∈ samples (nest C a), δ (p f) = u.val f))
    {k₀ : ℕ}
    (hrank : finrank K ↥((pure4 A).map O.rangeRestrict) + k₀ ≤
      finrank K ↥((LinearMap.ker (acts C)).map O.rangeRestrict))
    (hW : finrank K ↥(range O) ≤ k₀ + 4)
    {J : Ideal (RingS n q)} (hp : J.IsPrime) (hl : J ≤ RingHom.ker (eval₂Hom p ξ))
    (hj : Quadratic.Closed (horizontal q) J)
    (hs : ∀ s, (A.bundle.submatrix s _root_.id).det ∈ J) : False := by
  let Pr := O.rangeRestrict
  let L₀ := (LinearMap.ker (acts C)).map Pr
  let M₄ := (pure4 A).map Pr
  have hrank' : finrank K ↥M₄ + k₀ ≤ finrank K ↥L₀ := hrank
  have hfive (k : Bool) (r : K) : Five (info C k) (blockT C k r) r := by
    have hN := finrank_kerFull_ge C k r h hn hn9 Pr hrank'
    have hqN := Submodule.finrank_quotient_add_finrank ((kerFull C k r).map Pr)
    exact five_of_quot4 C k r h hn hn9 O ho (show finrank K (↥(range O) ⧸ (kerFull C k r).map Pr) ≤ 4 by omega)
  obtain ⟨E, hE, w, hw, _⟩ := fraction_at J hp
  have : CharZero E := (RingHom.charZero_iff
    (w.comp (algebraMap ℚ (RingS n q))).injective).mp inferInstance
  have ht : SingularTests A.bundle w := fun s => by rw [← RingHom.mem_ker, hw]; exact hs s
  have hn' : w C.Z.det ≠ 0 := fun he => C.determinant (hl (by rw [← hw]; exact he))
  obtain ⟨x0, y0, hu, he⟩ := C.reduce w hn' ht
  have hm (i j) : w (Mixed.column C false i) * w (Mixed.column C true j) =
      w (Mixed.column C false j) * w (Mixed.column C true i) := by
    unfold Mixed.column
    rcases hu with ha | hb
    · apply mul_left_cancel₀ ha
      linear_combination w (C.out j true) * he i - w (C.out i true) * he j
    · apply mul_left_cancel₀ hb
      linear_combination w (C.out i false) * he j - w (C.out j false) * he i
  have hv : ∃ i, w (Mixed.column C false i) ≠ 0 ∨ w (Mixed.column C true i) ≠ 0 := by
    by_contra! hh
    have hz (j) : Mixed.column C false j ∈ J := by rw [← hw]; exact (hh j).1
    have hu' (j) : Mixed.column C true j ∈ J := by rw [← hw]; exact (hh j).2
    have h1 : (info C false).1 = 0 := by
      funext i; exact hl (hj _ (hz (nxt i)) _ (hz (prv i)))
    have h2 : (info C false).2.1 = 0 := by
      funext i j; exact hl (hj _ (hz i) _ (hu' j))
    have hq0 : ∀ i, quadLine (info C false) 0 i = 0 := fun i => by simp [quadLine, h1]
    obtain ⟨i, hi⟩ := (Five.plain (hfive false 0)).simple hq0
    exact hi (by simp [Mixed.slope, h2, axial])
  rw [← hw] at hj hl
  have kill_dir (k : Bool) {u : E} {r : K}
      (hd : Mixed.Direction (eval₂Hom p ξ) w (Mixed.column C k) (Mixed.column C (!k)) u r) : False := by
    by_cases hmov : ∃ i, atAxis (eval₂Hom p ξ) r
        (axis (poisson (horizontal q)) (Mixed.column C k) (Mixed.column C (!k))) i ≠ 0
    · have hqL := Submodule.finrank_quotient_add_finrank L₀
      by_cases hM0 : finrank K ↥M₄ = 0
      · have hM4_bot : M₄ = ⊥ := Submodule.finrank_eq_zero.mp hM0
        have hpure4_zero : ∀ v ∈ pure4 A, O v = 0 := by
          intro v hv'
          have hmem : Pr v ∈ M₄ := ⟨v, hv', rfl⟩
          rw [hM4_bot, Submodule.mem_bot] at hmem
          exact congrArg Subtype.val hmem
        exact no_moving_of_free5_and_pure4_zero C k r h hn hn9 O ho
          (Five.plain (hfive k r)) hpure4_zero hj hd hmov
      · have hquotL3 : finrank K (↥(range O) ⧸ L₀) ≤ 3 := by omega
        have hfree4 : Coupled.Free (info C k) :=
          free4_of_quot3 C k h hn O (fun u hu => let ⟨δ, hξ, hbr, _⟩ := ho u hu; ⟨δ, hξ, hbr⟩) hquotL3
        have he_col (m : Bool) : ∀ i, eval₂Hom p ξ (Mixed.column C m i) = 0 :=
          fun i => C.zero_out i m
        obtain ⟨D_ham, hEv⟩ := Mixed.hamilton hd hj (he_col k) (he_col (!k))
        exact hfree4.impossible fun y => by
          simpa only [info, read_axis anti, test_axis anti] using
            Mixed.continuum hd hEv (he_col (!k)) hmov y
    · push Not at hmov
      exact no_stationary_of_five C k r (hfive k r) hj hd hmov
  rcases orient hl hm hv with ⟨u, r, hd⟩ | ⟨u, r, hd⟩
  · exact kill_dir false hd
  · exact kill_dir true hd

end PeeledMoving

/-! ### 3. Persistent Exclusion Under Peeled Quotient Bounds (`finrank (W ⧸ N₀) ≤ 3`) -/

section PeeledPersistent

variable {n q loss d budget : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {b c : Sym n K} {t : SymSlot n} {A : Adapter p ν}

/-- The 6 symmetry variants of a board `B` (optional column swap × cyclic axis permutation). -/
def symmBoard (B : Board A ξ d) : Bool × Fin 3 → Board A ξ d
  | (false, 0) => B
  | (false, 1) => permAxisBoard B cyc1
  | (false, 2) => permAxisBoard B cyc2
  | (true, 0) => swapColBoard B
  | (true, 1) => permAxisBoard (swapColBoard B) cyc1
  | (true, 2) => permAxisBoard (swapColBoard B) cyc2

theorem ker_acts_symmBoard (B : Board A ξ d) (s : Bool × Fin 3) :
    LinearMap.ker (acts (symmBoard B s)) = LinearMap.ker (acts B) := by
  rcases s with ⟨sw, idx⟩
  cases sw <;> fin_cases idx <;>
    simp [symmBoard, ker_acts_swapColBoard, ker_acts_permAxisBoard]

/-- `finrank (range O ⧸ L₀) ≤ 3` yields `CanMove4 B.omegaForm N` for EVERY `IntNet4`. -/
theorem motion4_of_quot3 (B : Board A ξ d)
    (h : Room A.mat ξ b c t loss) (hn : loss + 8 ≤ n)
    (O : ↥(raw A) →ₗ[K] (Fin budget → K))
    (ho : ∀ u : ↥(raw A), O u = 0 → ∃ δ : Derivation ℚ K K,
      (∀ i, δ (ξ i) = 0) ∧
      (∀ f ∈ samples (brackets B), δ (p f) = u.val f))
    (hquotL : finrank K (↥(range O) ⧸ (LinearMap.ker (acts B)).map O.rangeRestrict) ≤ 3)
    (N : IntNet4) :
    CanMove4 B.omegaForm N := by
  classical
  let Pr := O.rangeRestrict
  let L₀ := (LinearMap.ker (acts B)).map Pr
  have hquotL' : finrank K (↥(range O) ⧸ L₀) ≤ 3 := hquotL
  obtain ⟨a₀, ha₀, ha₀'⟩ := steer_of_room B h hn (N.eval_skew (Pi.single 0 1))
  obtain ⟨a₁, ha₁, ha₁'⟩ := steer_of_room B h hn (N.eval_skew (Pi.single 1 1))
  obtain ⟨a₂, ha₂, ha₂'⟩ := steer_of_room B h hn (N.eval_skew (Pi.single 2 1))
  obtain ⟨a₃, ha₃, ha₃'⟩ := steer_of_room B h hn (N.eval_skew (Pi.single 3 1))
  let u₀ : ↥(raw A) := ⟨a₀, ha₀⟩
  let u₁ : ↥(raw A) := ⟨a₁, ha₁⟩
  let u₂ : ↥(raw A) := ⟨a₂, ha₂⟩
  let u₃ : ↥(raw A) := ⟨a₃, ha₃⟩
  let φ : (Fin 4 → K) →ₗ[K] (↥(range O) ⧸ L₀) :=
    L₀.mkQ.comp (Fintype.linearCombination K ![Pr u₀, Pr u₁, Pr u₂, Pr u₃])
  have hni : ¬ Function.Injective φ := by
    intro hinj
    have hr := Submodule.finrank_le (range φ)
    rw [finrank_range_of_inj hinj, finrank_pi, Fintype.card_fin] at hr
    omega
  rw [injective_iff_map_eq_zero] at hni
  push Not at hni
  obtain ⟨v, hv, hvne⟩ := hni
  have hmem : v 0 • Pr u₀ + v 1 • Pr u₁ + v 2 • Pr u₂ + v 3 • Pr u₃ ∈ L₀ := by
    rw [← Submodule.Quotient.mk_eq_zero]
    simpa [φ, Fintype.linearCombination_apply, Fin.sum_univ_four] using hv
  obtain ⟨v₀, hv₀, hPv₀⟩ := hmem
  let u : ↥(raw A) := v 0 • u₀ + v 1 • u₁ + v 2 • u₂ + v 3 • u₃ - v₀
  have hOu : O u = 0 := congrArg Subtype.val (show Pr u = 0 by
    simp only [u, map_sub, map_add, map_smul, hPv₀, sub_self])
  obtain ⟨δ, hξ, hbr⟩ := ho u hOu
  have hv0_reads : reads B v₀.val = 0 := LinearMap.mem_ker.mp hv₀
  have hreads : reads B u.val = N.eval v := by
    simp only [u, u₀, u₁, u₂, u₃, Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul,
      map_sub, map_add, map_smul, ha₀', ha₁', ha₂', ha₃', hv0_reads, sub_zero]
    exact N.eval_add v
  refine ⟨δ, v, hvne, fun i j => ?_⟩
  rw [← hreads]
  exact atSymbol_field (F := brackets B) (v := u.val) δ hξ hbr i j

/-- `finrank (range O ⧸ N₀) ≤ 3` yields `matched_line` (two root-preserving Layer directions plus
two spikes keeping `δ r = 0`). -/
theorem matched_line_of_quot3 (B : Board A ξ d) (k : Bool) (r : K)
    (h : Room A.mat ξ b c t loss) (hn : loss + 8 ≤ n) (hn9 : 9 ≤ n)
    (O : ↥(raw A) →ₗ[K] (Fin budget → K))
    (ho : ∀ u : ↥(raw A), O u = 0 → ∃ δ : Derivation ℚ K K,
      (∀ i, δ (ξ i) = 0) ∧
      (∀ f ∈ samples (brackets B), δ (p f) = u.val f) ∧
      (∀ a : Quadratic.I, ∀ f ∈ samples (nest B a), δ (p f) = u.val f))
    (hquotN : finrank K (↥(range O) ⧸ (kerFull B k r).map O.rangeRestrict) ≤ 3)
    (hz : ∀ i, quadLine (info B k) r i = 0) {i : H} (hi₀ : slope (info B k) r i ≠ 0)
    {W1 W2 : Data K} (hw1 : ∀ j, quadLine W1 r j = 0) (hw2 : ∀ j, quadLine W2 r j = 0)
    {T1 T2 : Block K} (ht1 : traceless T1) (ht2 : traceless T2) :
    ∃ (δ : Derivation ℚ K K) (x y : K), (x ≠ 0 ∨ y ≠ 0) ∧ δ r = 0 ∧
      Evolves (info B k) δ (x • W1 + y • W2) ∧
      ∀ a b', δ (blockT B k r a b') = (x • T1 + y • T2) a b' := by
  classical
  let Pr := O.rangeRestrict
  let N₀ := (kerFull B k r).map Pr
  have hquotN' : finrank K (↥(range O) ⧸ N₀) ≤ 3 := hquotN
  have ht0 : traceless (0 : Block K) := by simp [traceless]
  obtain ⟨a₁, ha₁, ha₁', ha₁''⟩ := prescribe_of_room B k r h hn hn9 W1 ht1
  obtain ⟨a₂, ha₂, ha₂', ha₂''⟩ := prescribe_of_room B k r h hn hn9 W2 ht2
  obtain ⟨a₃, ha₃, ha₃', ha₃''⟩ := prescribe_of_room B k r h hn hn9 (Mixed.spike (nxt i)) ht0
  obtain ⟨a₄, ha₄, ha₄', ha₄''⟩ := prescribe_of_room B k r h hn hn9 (Mixed.spike (prv i)) ht0
  let u₁ : ↥(raw A) := ⟨a₁, ha₁⟩
  let u₂ : ↥(raw A) := ⟨a₂, ha₂⟩
  let u₃ : ↥(raw A) := ⟨a₃, ha₃⟩
  let u₄ : ↥(raw A) := ⟨a₄, ha₄⟩
  let φ : (Fin 4 → K) →ₗ[K] (↥(range O) ⧸ N₀) :=
    N₀.mkQ.comp (Fintype.linearCombination K ![Pr u₁, Pr u₂, Pr u₃, Pr u₄])
  have hni : ¬ Function.Injective φ := by
    intro hinj
    have hr := Submodule.finrank_le (range φ)
    rw [finrank_range_of_inj hinj, finrank_pi, Fintype.card_fin] at hr
    omega
  rw [injective_iff_map_eq_zero] at hni
  push Not at hni
  obtain ⟨v, hv, hvne⟩ := hni
  have hmem : v 0 • Pr u₁ + v 1 • Pr u₂ + v 2 • Pr u₃ + v 3 • Pr u₄ ∈ N₀ := by
    rw [← Submodule.Quotient.mk_eq_zero]
    simpa [φ, Fintype.linearCombination_apply, Fin.sum_univ_four] using hv
  obtain ⟨v₀, ⟨hv₀_acts, hv₀_T⟩, hPv₀⟩ := hmem
  let u : ↥(raw A) := v 0 • u₁ + v 1 • u₂ + v 2 • u₃ + v 3 • u₄ - v₀
  have hOu : O u = 0 := congrArg Subtype.val (show Pr u = 0 by
    simp only [u, map_sub, map_add, map_smul, hPv₀, sub_self])
  obtain ⟨δ, hξ, hbr, hnest⟩ := ho u hOu
  have hv0_data : readData B k v₀.val = 0 := by
    have hr0 : reads B v₀.val = 0 := LinearMap.mem_ker.mp hv₀_acts
    change extract k (reads B v₀.val) = 0
    rw [hr0]; rfl
  have hv0_T' : readT B k r v₀.val = 0 := LinearMap.mem_ker.mp hv₀_T
  have he (a b') : δ (B.omegaForm a b') = reads B u.val a b' :=
    atSymbol_field (F := brackets B) (v := u.val) δ hξ hbr a b'
  have hh : Evolves (info B k) δ (readData B k u.val) := by
    rw [← extract_info]
    exact ⟨fun _ => he _ _, fun _ _ => he _ _, fun _ => he _ _⟩
  have hdata : readData B k u.val =
      v 0 • W1 + v 1 • W2 + v 2 • Mixed.spike (nxt i) + v 3 • Mixed.spike (prv i) := by
    simp only [u, u₁, u₂, u₃, u₄, Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul,
      map_sub, map_add, map_smul, ha₁', ha₂', ha₃', ha₄', hv0_data, sub_zero]
  rw [hdata] at hh
  have hnz : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 ∨ v 3 ≠ 0 := by
    by_contra! h0
    exact hvne (by funext l; fin_cases l <;> simp [h0])
  obtain ⟨hxy, hz0, hw0, hr⟩ := exhaust4 hi₀ hz hw1 hw2 hnz hh
  rw [hz0, hw0, zero_smul, zero_smul, add_zero, add_zero] at hh
  refine ⟨δ, v 0, v 1, hxy, hr, hh, fun a b' => ?_⟩
  have hT : readT B k r u.val = v 0 • T1 + v 1 • T2 := by
    simp only [u, u₁, u₂, u₃, u₄, Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul,
      map_sub, map_add, map_smul, ha₁'', ha₂'', ha₃'', ha₄'', hv0_T', smul_zero, add_zero, sub_zero]
  rw [← hT]
  exact rateT B k r δ hr (fun c' => atSymbol_field (F := nest B c') (v := u.val) δ hξ (hnest c')) a b'

theorem direction_line_of_quot3 (B : Board A ξ d) (r : K)
    (h : Room A.mat ξ b c t loss) (hn : loss + 8 ≤ n) (hn9 : 9 ≤ n)
    (O : ↥(raw A) →ₗ[K] (Fin budget → K))
    (ho : ∀ u : ↥(raw A), O u = 0 → ∃ δ : Derivation ℚ K K,
      (∀ i, δ (ξ i) = 0) ∧
      (∀ f ∈ samples (brackets B), δ (p f) = u.val f) ∧
      (∀ a : Quadratic.I, ∀ f ∈ samples (nest B a), δ (p f) = u.val f))
    (hquotN : finrank K (↥(range O) ⧸ (kerFull B false r).map O.rangeRestrict) ≤ 3)
    (hroot : Orbit.Root (info B false))
    (hr : r * Orbit.den (info B false) = Orbit.num (info B false)) :
    DrivenLine (Orbit.center (info B false) r).2.1 (info B false).2.2 (blockT B false r) := by
  obtain ⟨i, hi⟩ := Layer.transverse r hroot.1
  let N1 := fun a b' => pencilB (1 : K) 0 a b' + r * skewOf (pencilC (1 : K) 0) a b'
  let N2 := fun a b' => pencilB (0 : K) 1 a b' + r * skewOf (pencilC (0 : K) 1) a b'
  let W1 : Data K := (fun j => -(r * axial N1 j + r ^ 2 * pencilC 1 0 j), N1, pencilC 1 0)
  let W2 : Data K := (fun j => -(r * axial N2 j + r ^ 2 * pencilC 0 1 j), N2, pencilC 0 1)
  have hw1 (j : H) : quadLine W1 r j = 0 := by simp only [quadLine, W1]; ring
  have hw2 (j : H) : quadLine W2 r j = 0 := by simp only [quadLine, W2]; ring
  obtain ⟨δ, x, y, hxy, hr', hd, hT⟩ :=
    matched_line_of_quot3 B false r h hn hn9 O ho hquotN (hroot.2 _ hr) hi hw1 hw2
      (pencilT_traceless 1 0) (pencilT_traceless 0 1)
  have hC (j : H) : δ ((info B false).2.2 j) = pencilC x y j := by
    have := hd.2.2 j
    rw [← (add_pencil x y).2.1]
    exact this
  have hSkew (a b' : H) : δ (skewOf (info B false).2.2 a b') = skewOf (pencilC x y) a b' := by
    fin_cases a <;> fin_cases b' <;> simp [skewOf, hC]
  refine ⟨δ, x, y, hxy, fun a b' => ?_, hC, fun a b' => ?_⟩
  · have hB := hd.2.1 a b'
    have hN : (x • W1 + y • W2).2.1 a b' = pencilB x y a b' + r * skewOf (pencilC x y) a b' := by
      have h1 := congrFun (congrFun (add_pencil x y).1 a) b'
      have h2 : x * skewOf (pencilC (1 : K) 0) a b' + y * skewOf (pencilC (0 : K) 1) a b' =
          skewOf (pencilC x y) a b' := by
        fin_cases a <;> fin_cases b' <;> simp [skewOf, pencilC]
      simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, W1, W2, N1, N2] at h1 ⊢
      linear_combination h1 + r * h2
    simp only [Orbit.center, map_sub, Derivation.leibniz, hr', mul_zero, add_zero, hSkew, hB,
      hN, smul_eq_mul, add_sub_cancel_right]
  · rw [hT a b', (add_pencil x y).2.2]

private lemma grid_exclude_of_visible' {R S M : Type} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module S M] (G : Layer.Grid R S M K)
    (h : G.frame.Broken) (hL : ∀ l, Nonempty (G.Lift l))
    (hvis : ∀ v, Layer.Blind (Orbit.center (Layer.send (G.p.comp G.j) G.U) (G.p G.w)).2.1
      (Layer.send (G.p.comp G.j) G.U).2.2
      (Mixed.atBlock (G.p.comp G.j) (G.p G.w) (Mixed.triple G.P G.f G.g)) v → v = 0) : False := by
  obtain ⟨v, hv, hh⟩ := Layer.Frame.signal_exists h
    (fun l => Classical.choice (Classical.choice (hL l)).motion)
  rw [G.cross_image, G.nested_image] at hh
  exact hv (hvis v hh)

theorem layer_killed_of_quot3 (B : Board A ξ d)
    (h : Room A.mat ξ b c t loss) (hn : loss + 8 ≤ n) (hn9 : 9 ≤ n)
    (O : ↥(raw A) →ₗ[K] (Fin budget → K))
    (ho : ∀ u : ↥(raw A), O u = 0 → ∃ δ : Derivation ℚ K K,
      (∀ i, δ (ξ i) = 0) ∧
      (∀ f ∈ samples (brackets B), δ (p f) = u.val f) ∧
      (∀ a : Quadratic.I, ∀ f ∈ samples (nest B a), δ (p f) = u.val f))
    (hquotN : ∀ r : K, finrank K (↥(range O) ⧸ (kerFull B false r).map O.rangeRestrict) ≤ 3)
    (hroot : Orbit.Root (info B false)) :
    (Torsion.entries B) ^ 2 ≤ Torsion.localAnn (eval₂Hom p ξ) := by
  let ψ := eval₂Hom p ξ
  let P := Layer.outside ψ
  let S := Localization P
  let L := LocalizedModule P (SymbolPair.Residual n q)
  let u := LocalizedModule.mkLinearMap P (SymbolPair.Residual n q)
  obtain ⟨pS, he, hu⟩ := Layer.extend ψ S
  let j := algebraMap (Ambient.Graded.Symb n q) S
  let U := Layer.blocks (poisson (horizontal q)) (fun i => B.out i false) (fun i => B.out i true)
  have he' (a) : pS (j a) = ψ a := DFunLike.congr_fun he a
  have hD : B.Z.det ∈ P := B.determinant
  have hrow (i) : Graded.Lead (B.out i false • SymbolPair.gen B false + B.out i true • SymbolPair.gen B true) := by
    simpa only [SymbolPair.rowRel, Board.six, join_fst, join_snd] using SymbolPair.relations B i
  have hv (i) : ∃ k, B.six i = B.out k false ∨ B.six i = B.out k true := by
    obtain ⟨k, rfl | rfl⟩ := columns i
    · exact ⟨k, Or.inl (join_fst _ _ _)⟩
    · exact ⟨k, Or.inr (join_snd _ _ _)⟩
  have hd : IsUnit (j (Orbit.den U)) := by
    apply hu
    rw [he', ← Layer.send_den]
    exact hroot.1
  obtain ⟨b', hb'⟩ := isUnit_iff_exists_inv.mp hd
  let w := j (Orbit.num U) * b'
  have hw : w * j (Orbit.den U) = j (Orbit.num U) := by
    unfold w; rw [mul_assoc, mul_comm b', hb', mul_one]
  have hs := Layer.local_span (S := S) P u hD (Layer.spans_quotient (SymbolPair.span B))
  let G : Layer.Grid (Ambient.Graded.Symb n q) S L K := {
    P := poisson (horizontal q)
    f := fun i => B.out i false
    g := fun i => B.out i true
    j := j
    p := pS
    w := w
    x := u (SymbolPair.proj (SymbolPair.gen B false))
    y := u (SymbolPair.proj (SymbolPair.gen B true))
    anti := Mixed.anti
    zero := fun a => by rw [SymbolPair.comm, sub_self]
    live := hu
    spans := hs
    row := fun i => by
      have hh := congrArg u (SymbolPair.proj_zero.mpr (hrow i))
      simp only [map_add, map_smul, map_zero] at hh
      simp only [j, IsScalarTower.algebraMap_smul]
      exact hh
    vf := fun i => (he' _).trans (B.zero_out i false)
    vg := fun i => (he' _).trans (B.zero_out i true)
    tie := hw
    root := by rw [show pS.comp j = ψ from he]; exact hroot }
  by_contra hnot
  apply grid_exclude_of_visible' G
    (Layer.breaking P u rfl G rfl hD (SymbolPair.span B) hv hnot)
    (Layer.lift_of P u G rfl rfl hD (SymbolPair.span B) (SymbolPair.frozen_gen B) hrow rfl rfl)
  have he'' : G.p.comp G.j = ψ := he
  have hratio := G.ratio
  rw [he''] at hratio ⊢
  exact fun v hv' =>
    (direction_line_of_quot3 B (G.p G.w) h hn hn9 O ho (hquotN (G.p G.w)) hroot hratio).visible hv'

-- Valuation descent helpers (matching `persist_10_56.lean`)
omit [CharZero K] in
private lemma red_Qmat' {V : ValuationSubring K} {Ω : Form K} {W : Form (ResidueField V)} {s : K}
    (ho : ∀ i j, Red V ((s • Ω) i j) (W i j)) (i j : H) :
    Red V (s * Qmat Ω i j) (Qmat W i j) := by
  fin_cases i <;> fin_cases j <;>
    simp only [Qmat, extract, Mixed.index, axial, nxt, prv,
      Fin.isValue, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  all_goals
    first
    | exact ho _ _
    | (rw [mul_sub]; exact (ho _ _).sub (ho _ _))

private lemma red_Smat' {V : ValuationSubring K} [CharZero (ResidueField V)]
    (hQ : ∀ u : ℚ, algebraMap ℚ K u ∈ V)
    {Ω : Form K} {W : Form (ResidueField V)} {s : K}
    (ho : ∀ i j, Red V ((s • Ω) i j) (W i j)) (i j : H) :
    Red V (s * Smat Ω i j) (Smat W i j) := by
  have hhalf : Red V ((1 / 2 : K)) ((1 / 2 : ResidueField V)) := by
    have hmem : ((1 / 2 : ℚ) : K) ∈ V := by
      have h1 := hQ (1 / 2 : ℚ)
      rw [← IntNet4.rat_cast_eq_algebraMap] at h1
      exact h1
    refine ⟨⟨((1 / 2 : ℚ) : K), hmem⟩, by norm_num, ?_⟩
    have h2 : (2 : ResidueField V) ≠ 0 := two_ne_zero
    apply mul_left_cancel₀ h2
    have hmul : (2 : V) * ⟨((1 / 2 : ℚ) : K), hmem⟩ = 1 :=
      Subtype.ext (by change (2 : K) * ((1 / 2 : ℚ) : K) = 1; norm_num)
    have hr := congrArg (residue V) hmul
    rw [map_mul, map_ofNat, map_one] at hr
    rw [hr]; field_simp
  have h1 : Red V ((s • Ω) (fstCol i) (sndCol j) + (s • Ω) (fstCol j) (sndCol i))
      (W (fstCol i) (sndCol j) + W (fstCol j) (sndCol i)) :=
    (ho (fstCol i) (sndCol j)).add (ho (fstCol j) (sndCol i))
  have h2 := hhalf.mul h1
  have hL : (1 / 2 : K) * ((s • Ω) (fstCol i) (sndCol j) + (s • Ω) (fstCol j) (sndCol i)) =
      s * Smat Ω i j := by
    simp only [Smat, extract, Mixed.index, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      Pi.smul_apply, smul_eq_mul]; ring
  have hR : (1 / 2 : ResidueField V) * (W (fstCol i) (sndCol j) + W (fstCol j) (sndCol i)) =
      Smat W i j := by
    simp only [Smat, extract, Mixed.index, Bool.not_false, Bool.false_eq_true, ↓reduceIte]; ring
  rwa [hL, hR] at h2

omit [CharZero K] in
private lemma rankLe1Q_descend' {V : ValuationSubring K} {Ω : Form K} {W : Form (ResidueField V)}
    {s : K} (h : RankLe1Q Ω) (ho : ∀ i j, Red V ((s • Ω) i j) (W i j)) : RankLe1Q W := by
  intro i₁ i₂ j₁ j₂
  have hr := ((red_Qmat' ho i₁ j₁).mul (red_Qmat' ho i₂ j₂)).sub
    ((red_Qmat' ho i₁ j₂).mul (red_Qmat' ho i₂ j₁))
  apply hr.zero
  have := h i₁ i₂ j₁ j₂
  linear_combination s ^ 2 * this

omit [CharZero K] in
private lemma rankLe2_descend' {V : ValuationSubring K} {Ω : Form K} {W : Form (ResidueField V)}
    {s : K} (h : RankLe2 Ω) (ho : ∀ i j, Red V ((s • Ω) i j) (W i j)) : RankLe2 W := by
  intro i j k l
  have hr := (((ho i j).mul (ho k l)).sub ((ho i k).mul (ho j l))).add ((ho i l).mul (ho j k))
  apply hr.zero
  have := h i j k l
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination s ^ 2 * this

private lemma planar4_descend' {V : ValuationSubring K} {Ω : Form K} {W : Form (ResidueField V)}
    {s : K} (h : Planar4 Ω) (ho : ∀ i j, Red V ((s • Ω) i j) (W i j)) : Planar4 W := by
  obtain ⟨v, hvne, hQ, hquad⟩ := h
  obtain ⟨u, t', k, hk, hu⟩ := normalize V v (Function.ne_iff.mp hvne)
  let ρ := residue V
  let vbar : H → ResidueField V := ρ ∘ u
  have hvbar_ne : vbar ≠ 0 := by
    intro h0; have := congrFun h0 k; simp [vbar, hk] at this
  have hru (i : H) : Red V (t' * v i) (vbar i) := ⟨u i, hu i, rfl⟩
  refine ⟨vbar, hvbar_ne, fun j => ?_, fun wbar hwbar => ?_⟩
  · have hsum : Red V (∑ i : H, (t' * v i) * (s * Qmat Ω i j))
        (∑ i : H, vbar i * Qmat W i j) := by
      simp only [Fin.sum_univ_three]
      exact (((hru 0).mul (red_Qmat' ho 0 j)).add ((hru 1).mul (red_Qmat' ho 1 j))).add
        ((hru 2).mul (red_Qmat' ho 2 j))
    apply hsum.zero
    have := hQ j
    simp only [Fin.sum_univ_three] at this ⊢
    linear_combination t' * s * this
  · choose w0 hw0 using fun i : H => residue_surjective (wbar i)
    have hw0' (i : H) : ρ (w0 i) = wbar i := hw0 i
    let wV : H → V := fun i =>
      if i = k then -(∑ m ∈ Finset.univ.erase k, u m * w0 m) else w0 i
    have hw_red (i : H) : Red V (wV i : K) (wbar i) := by
      refine ⟨wV i, rfl, ?_⟩
      change ρ (wV i) = wbar i
      by_cases hik : i = k
      · subst hik
        simp only [wV, ↓reduceIte, map_neg, map_sum, map_mul, hw0']
        have hsum := hwbar
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
        have huk : ρ (u i) = 1 := by rw [hk, map_one]
        simp only [vbar, Function.comp_apply, huk, one_mul] at hsum ⊢
        linear_combination -hsum
      · simp [wV, hik, hw0']
    have ht_ne : t' ≠ 0 := by
      intro ht0; have h1 := hu k; rw [ht0, zero_mul, hk] at h1; simp at h1
    have hortho : ∑ i : H, v i * (wV i : K) = 0 := by
      apply mul_left_cancel₀ ht_ne
      rw [mul_zero, Finset.mul_sum]
      have hVsum : ∑ i : H, u i * wV i = 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        have h1 : u k * wV k = -(∑ m ∈ Finset.univ.erase k, u m * w0 m) := by simp [wV, hk]
        have h2 : ∑ m ∈ Finset.univ.erase k, u m * wV m =
            ∑ m ∈ Finset.univ.erase k, u m * w0 m :=
          Finset.sum_congr rfl fun m hm => by simp [wV, (Finset.mem_erase.mp hm).1]
        rw [h1, h2, neg_add_cancel]
      have hcast := congrArg V.toSubring.subtype hVsum
      rw [map_sum, map_zero] at hcast
      convert hcast using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      change t' * (v i * (wV i : K)) = (u i : K) * (wV i : K)
      rw [← mul_assoc, hu i]
    have hq0 := hquad (fun i => (wV i : K)) hortho
    have hsum2 : Red V (∑ i : H, ∑ j : H, (wV i : K) * (s • Ω) (fstCol i) (sndCol j) * (wV j : K))
        (∑ i : H, ∑ j : H, wbar i * (extract false W).2.1 i j * wbar j) := by
      have hrow (i : H) : Red V
          (∑ j : H, (wV i : K) * (s • Ω) (fstCol i) (sndCol j) * (wV j : K))
          (∑ j : H, wbar i * (extract false W).2.1 i j * wbar j) := by
        simp only [Fin.sum_univ_three, extract, Mixed.index, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        exact ((((hw_red i).mul (ho (fstCol i) (sndCol 0))).mul (hw_red 0)).add
          (((hw_red i).mul (ho (fstCol i) (sndCol 1))).mul (hw_red 1))).add
          (((hw_red i).mul (ho (fstCol i) (sndCol 2))).mul (hw_red 2))
      have h1 : (∑ i : H, ∑ j : H, (wV i : K) * (s • Ω) (fstCol i) (sndCol j) * (wV j : K)) =
          (∑ j : H, (wV 0 : K) * (s • Ω) (fstCol 0) (sndCol j) * (wV j : K)) +
          (∑ j : H, (wV 1 : K) * (s • Ω) (fstCol 1) (sndCol j) * (wV j : K)) +
          (∑ j : H, (wV 2 : K) * (s • Ω) (fstCol 2) (sndCol j) * (wV j : K)) :=
        Fin.sum_univ_three _
      have h2 : (∑ i : H, ∑ j : H, wbar i * (extract false W).2.1 i j * wbar j) =
          (∑ j : H, wbar 0 * (extract false W).2.1 0 j * wbar j) +
          (∑ j : H, wbar 1 * (extract false W).2.1 1 j * wbar j) +
          (∑ j : H, wbar 2 * (extract false W).2.1 2 j * wbar j) :=
        Fin.sum_univ_three _
      rw [h1, h2]
      exact ((hrow 0).add (hrow 1)).add (hrow 2)
    apply hsum2.zero
    simp only [Fin.sum_univ_three, extract, Mixed.index, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      Pi.smul_apply, smul_eq_mul] at hq0 ⊢
    linear_combination s * hq0

private lemma scalarJ0_descend' {V : ValuationSubring K} [CharZero (ResidueField V)]
    (hQ : ∀ u : ℚ, algebraMap ℚ K u ∈ V)
    {Ω : Form K} {W : Form (ResidueField V)} {s : K}
    (h : ScalarJ0 Ω) (ho : ∀ i j, Red V ((s • Ω) i j) (W i j)) : ScalarJ0 W := by
  obtain ⟨t', ht'⟩ := h
  let M : Matrix H H K := (Qmat (s • Ω))ᵀ * Smat (s • Ω) * Qmat (s • Ω)
  let Mbar : Matrix H H (ResidueField V) := (Qmat W)ᵀ * Smat W * Qmat W
  have hQeq (i j : H) : Qmat (s • Ω) i j = s * Qmat Ω i j := by rw [Qmat_smul]; rfl
  have hSeq (i j : H) : Smat (s • Ω) i j = s * Smat Ω i j := by rw [Smat_smul]; rfl
  have hMred (i j : H) : Red V (M i j) (Mbar i j) := by
    simp only [M, Mbar, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, hQeq, hSeq]
    have hinner (b' : H) : Red V
        ((s * Qmat Ω 0 i * (s * Smat Ω 0 b') + s * Qmat Ω 1 i * (s * Smat Ω 1 b') +
          s * Qmat Ω 2 i * (s * Smat Ω 2 b')) * (s * Qmat Ω b' j))
        ((Qmat W 0 i * Smat W 0 b' + Qmat W 1 i * Smat W 1 b' +
          Qmat W 2 i * Smat W 2 b') * Qmat W b' j) :=
      ((((red_Qmat' ho 0 i).mul (red_Smat' hQ ho 0 b')).add
        ((red_Qmat' ho 1 i).mul (red_Smat' hQ ho 1 b'))).add
        ((red_Qmat' ho 2 i).mul (red_Smat' hQ ho 2 b'))).mul (red_Qmat' ho b' j)
    exact ((hinner 0).add (hinner 1)).add (hinner 2)
  have hMeq : M = (s ^ 3 * t') • J0 := by
    simp only [M, Qmat_smul, Smat_smul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ht']
    congr 1; ring
  let lam : K := s ^ 3 * t'
  by_cases hmem : lam ∈ V
  · refine ⟨residue V ⟨lam, hmem⟩, ?_⟩
    ext i j
    have hL := hMred i j
    have hR : Red V (lam * J0 i j) (residue V ⟨lam, hmem⟩ * J0 i j) := by
      have hJ : Red V (J0 i j : K) (J0 i j : ResidueField V) := by
        fin_cases i <;> fin_cases j <;> simp [J0]
        all_goals
          first
          | exact ⟨0, rfl, map_zero _⟩
          | exact ⟨1, rfl, map_one _⟩
          | exact (by simpa using IntNet4.red_int hQ (-2))
      exact (show Red V lam (residue V ⟨lam, hmem⟩) from ⟨⟨lam, hmem⟩, rfl, rfl⟩).mul hJ
    have hdiff := hL.sub hR
    have h0 : M i j - lam * J0 i j = 0 := by
      have := congrFun (congrFun hMeq i) j
      simp only [Matrix.smul_apply, smul_eq_mul] at this
      linear_combination this
    exact sub_eq_zero.mp (hdiff.zero h0)
  · exfalso
    have hinv_mem : lam⁻¹ ∈ V := (V.mem_or_inv_mem lam).resolve_left hmem
    have hlam_ne : lam ≠ 0 := fun h0 => hmem (by rw [h0]; exact V.zero_mem)
    have hinv_red : Red V lam⁻¹ 0 := by
      refine ⟨⟨lam⁻¹, hinv_mem⟩, rfl, ?_⟩
      by_contra hne
      have hu := (residue_ne_zero_iff_isUnit (⟨lam⁻¹, hinv_mem⟩ : V)).mp hne
      obtain ⟨b', hb'⟩ := hu.exists_right_inv
      have hmul := congrArg Subtype.val hb'
      simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at hmul
      have hbeq : (b' : K) = lam := by
        apply mul_left_cancel₀ (inv_ne_zero hlam_ne)
        rw [hmul, inv_mul_cancel₀ hlam_ne]
      exact hmem (hbeq ▸ b'.2)
    have h02 := hinv_red.mul (hMred 0 2)
    rw [zero_mul] at h02
    have hval : lam⁻¹ * M 0 2 = 1 := by
      have := congrFun (congrFun hMeq 0) 2
      simp only [Matrix.smul_apply, smul_eq_mul, J0, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one] at this
      rw [this, inv_mul_cancel₀ hlam_ne]
    rw [hval] at h02
    obtain ⟨x, hx, hrx⟩ := h02
    have hx1 : x = 1 := Subtype.ext hx
    rw [hx1, map_one] at hrx
    exact one_ne_zero hrx

omit [CharZero K] in
private lemma orbit_root_of_den_ne' {U : Data K} {r : K} (hden : Orbit.den U ≠ 0)
    (hr : ∀ i, quadLine U r i = 0) : Orbit.Root U := by
  refine ⟨hden, fun r' hr' => ?_⟩
  have hrmul : r * Orbit.den U = Orbit.num U := by
    have h0 := hr 0; have h1 := hr 1
    simp only [quadLine] at h0 h1
    simp only [Orbit.den, Orbit.num]
    linear_combination U.2.2 1 * h0 - U.2.2 0 * h1
  have heq : r' = r := mul_right_cancel₀ hden (hr'.trans hrmul.symm)
  rw [heq]; exact hr

/-- **Unified Peeled Persistent Exclusion**: if a peeled board `C` satisfies
`finrank M₄ + k₀ ≤ finrank L₀` and `finrank (range O) ≤ k₀ + 3` over `[IsAlgClosed K]`, with `O`
controlling all 6 symmetry variants `symmBoard C s`, then `ann n q ≤ ker (eval₂Hom p ξ)` is
impossible! -/
theorem exclude_persistent_of_peeled [IsAlgClosed K]
    (C : Board A ξ d) (h : Room A.mat ξ b c t loss) (hn : loss + 8 ≤ n) (hn9 : 9 ≤ n)
    (htest : Ambient.Graded.ann n q ≤ RingHom.ker (eval₂Hom p ξ))
    (O : ↥(raw A) →ₗ[K] (Fin budget → K))
    (ho : ∀ (s : Bool × Fin 3) (u : ↥(raw A)), O u = 0 → ∃ δ : Derivation ℚ K K,
      (∀ i, δ (ξ i) = 0) ∧
      (∀ f ∈ samples (brackets (symmBoard C s)), δ (p f) = u.val f) ∧
      (∀ a : Quadratic.I, ∀ f ∈ samples (nest (symmBoard C s) a), δ (p f) = u.val f))
    {k₀ : ℕ}
    (hrank : finrank K ↥((pure4 A).map O.rangeRestrict) + k₀ ≤
      finrank K ↥((LinearMap.ker (acts C)).map O.rangeRestrict))
    (hW : finrank K ↥(range O) ≤ k₀ + 3) : False := by
  let Pr := O.rangeRestrict
  have hrank_s (s : Bool × Fin 3) :
      finrank K ↥((pure4 A).map Pr) + k₀ ≤
        finrank K ↥((LinearMap.ker (acts (symmBoard C s))).map Pr) := by
    rw [ker_acts_symmBoard]; exact hrank
  have hquotL_s (s : Bool × Fin 3) :
      finrank K (↥(range O) ⧸ (LinearMap.ker (acts (symmBoard C s))).map Pr) ≤ 3 := by
    have hq := Submodule.finrank_quotient_add_finrank ((LinearMap.ker (acts (symmBoard C s))).map Pr)
    have hr := hrank_s s
    omega
  have hquotN_s (s : Bool × Fin 3) (r : K) :
      finrank K (↥(range O) ⧸ (kerFull (symmBoard C s) false r).map Pr) ≤ 3 := by
    have hN := finrank_kerFull_ge (symmBoard C s) false r h hn hn9 Pr (hrank_s s)
    have hq := Submodule.finrank_quotient_add_finrank ((kerFull (symmBoard C s) false r).map Pr)
    omega
  have hmot (s : Bool × Fin 3) (N : IntNet4) : CanMove4 (symmBoard C s).omegaForm N :=
    motion4_of_quot3 (symmBoard C s) h hn O
      (fun u hu => let ⟨δ, hξ, hbr, _⟩ := ho s u hu; ⟨δ, hξ, hbr⟩) (hquotL_s s) N
  -- Step 1: Extract a symmetry tag `s' : Bool × Fin 3` with `Orbit.Root (info (symmBoard C s') false)`
  have hroot_ex : ∃ s' : Bool × Fin 3, Orbit.Root (info (symmBoard C s') false) := by
    have hnz : ∃ i j, C.omegaForm i j ≠ 0 := by
      obtain ⟨δ, v, hvne, hδ⟩ := hmot (false, 0) netRank1
      by_contra! hz
      have hv0 : v = 0 := funext fun k => by
        have := netRank1.deriv_coord hδ k
        simp only [symmBoard, IntNet4.coord, hz, mul_zero, Finset.sum_const_zero, map_zero] at this
        exact this.symm
      exact hvne hv0
    obtain ⟨z, hzne, hhid⟩ := SymbolPair.obstruction_all (SymbolPair.span C) C.determinant
      (SymbolPair.frozen_gen C) (SymbolPair.relations C) C.zero_six (fun _ x => htest x) hnz
    have hskew : Quadratic.skew C.omegaForm := form_skew
    have hnot_planar : ¬Planar4 C.omegaForm := by
      intro hp
      obtain ⟨V, _, c', s, _, hcne, ho'⟩ := reduce_intNet4 (hmot (false, 0) netPlanar)
      exact netPlanar_no_planar4 hcne (planar4_descend' hp ho')
    have hnot_sl2 : ¬ScalarSL2Orbit C.omegaForm := by
      rintro ⟨_, t', ht'⟩
      obtain ⟨V, _, c', s, hQ, hcne, ho'⟩ := reduce_intNet4 (hmot (false, 0) netCand3)
      exact netCand3_no_scalarJ0 hcne (scalarJ0_descend' hQ ⟨t', ht'⟩ ho')
    have hnot_rk1 : ¬RankLe1Q C.omegaForm := by
      intro hr1
      obtain ⟨V, _, c', s, _, hcne, ho'⟩ := reduce_intNet4 (hmot (false, 0) netRank1)
      exact netRank1_no_rankLe1Q hcne (rankLe1Q_descend' hr1 ho')
    have hiso : IsotropicRoot C.omegaForm :=
      (symbolPair_classification hskew hhid hzne).resolve_right
        (not_or.mpr ⟨hnot_planar, hnot_sl2⟩)
    have finish_finite (sw : Bool) (r : K)
        (hroot : ∀ i, quadLine (info (symmBoard C (sw, 0)) false) r i = 0)
        (hpair : ∃ i j : H, axial (info (symmBoard C (sw, 0)) false).2.1 i *
            (info (symmBoard C (sw, 0)) false).2.2 j -
            axial (info (symmBoard C (sw, 0)) false).2.1 j *
            (info (symmBoard C (sw, 0)) false).2.2 i ≠ 0) :
        ∃ s' : Bool × Fin 3, Orbit.Root (info (symmBoard C s') false) := by
      let B1 := symmBoard C (sw, 0)
      have hB1_1 : symmBoard C (sw, 1) = permAxisBoard B1 cyc1 := by cases sw <;> rfl
      have hB1_2 : symmBoard C (sw, 2) = permAxisBoard B1 cyc2 := by cases sw <;> rfl
      by_cases d01 : Orbit.den (info B1 false) ≠ 0
      · exact ⟨(sw, 0), orbit_root_of_den_ne' (r := r) d01 hroot⟩
      · by_cases d12 : Orbit.den (info (permAxisBoard B1 cyc1) false) ≠ 0
        · refine ⟨(sw, 1), ?_⟩
          rw [hB1_1]
          refine orbit_root_of_den_ne' (r := r) d12 fun i => ?_
          have hinf := info_permAxisBoard_cyc1 B1 i
          simpa [quadLine, hinf.1, hinf.2.1, hinf.2.2] using hroot (nxt i)
        · by_cases d20 : Orbit.den (info (permAxisBoard B1 cyc2) false) ≠ 0
          · refine ⟨(sw, 2), ?_⟩
            rw [hB1_2]
            refine orbit_root_of_den_ne' (r := r) d20 fun i => ?_
            have hinf := info_permAxisBoard_cyc2 B1 i
            simpa [quadLine, hinf.1, hinf.2.1, hinf.2.2] using hroot (prv i)
          · exfalso
            push Not at d01 d12 d20
            simp only [Orbit.den] at d01 d12 d20
            have h12 : axial (info B1 false).2.1 1 * (info B1 false).2.2 2 -
                axial (info B1 false).2.1 2 * (info B1 false).2.2 1 = 0 := by
              have h0 := info_permAxisBoard_cyc1 B1 0
              have h1' := info_permAxisBoard_cyc1 B1 1
              simpa [h0.2.1, h0.2.2, h1'.2.1, h1'.2.2, nxt] using d12
            have h20 : axial (info B1 false).2.1 2 * (info B1 false).2.2 0 -
                axial (info B1 false).2.1 0 * (info B1 false).2.2 2 = 0 := by
              have h0 := info_permAxisBoard_cyc2 B1 0
              have h1' := info_permAxisBoard_cyc2 B1 1
              simpa [h0.2.1, h0.2.2, h1'.2.1, h1'.2.2, prv] using d20
            obtain ⟨i, j, hij⟩ := hpair
            fin_cases i <;> fin_cases j <;>
              simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij
            · exact hij (by ring)
            · exact hij d01
            · exact hij (by linear_combination -h20)
            · exact hij (by linear_combination -d01)
            · exact hij (by ring)
            · exact hij h12
            · exact hij h20
            · exact hij (by linear_combination -h12)
            · exact hij (by ring)
    obtain ⟨s0, t0, hst, hcomb⟩ := hiso
    rw [extract_info] at hcomb
    by_cases hs0 : s0 = 0
    · subst hs0
      have ht0 : t0 ≠ 0 := hst.resolve_left (not_not.mpr rfl)
      have hC0 (i : H) : (info C false).2.2 i = 0 := by
        have hi := hcomb i
        simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add] at hi
        exact (mul_eq_zero.mp hi).resolve_left (pow_ne_zero 2 ht0)
      have hpair : ∃ i j : H, axial (info (symmBoard C (true, 0)) false).2.1 i *
          (info (symmBoard C (true, 0)) false).2.2 j -
          axial (info (symmBoard C (true, 0)) false).2.1 j *
          (info (symmBoard C (true, 0)) false).2.2 i ≠ 0 := by
        by_contra! hall
        apply hnot_rk1
        intro i₁ i₂ j₁ j₂
        have hsw := info_swapColBoard C
        have haxA (a b' : H) : axial (info C false).2.1 a * (info C false).1 b' -
            axial (info C false).2.1 b' * (info C false).1 a = 0 := by
          simpa [symmBoard, hsw.2.1, hsw.2.2] using hall a b'
        fin_cases j₁ <;> fin_cases j₂ <;>
          simp only [Qmat, extract_info, hC0, mul_zero, zero_mul, sub_self]
        · linear_combination -(haxA i₁ i₂)
        · linear_combination haxA i₁ i₂
      have hroot0 (i : H) : quadLine (info (symmBoard C (true, 0)) false) 0 i = 0 := by
        have hsw := info_swapColBoard C
        simp [symmBoard, quadLine, hsw.1, hC0]
      exact finish_finite true 0 hroot0 hpair
    · let r : K := t0 / s0
      have hroot (i : H) : quadLine (info C false) r i = 0 := by
        have hi := hcomb i
        simp only [quadLine, r]
        apply mul_left_cancel₀ (pow_ne_zero 2 hs0)
        field_simp [hs0]
        linear_combination hi
      have hpair : ∃ i j : H, axial (info C false).2.1 i * (info C false).2.2 j -
          axial (info C false).2.1 j * (info C false).2.2 i ≠ 0 := by
        by_contra! hall
        apply hnot_rk1
        intro i₁ i₂ j₁ j₂
        have hA (i : H) : (info C false).1 i =
            -(r * axial (info C false).2.1 i + r ^ 2 * (info C false).2.2 i) := by
          have := hroot i; simp only [quadLine] at this; linear_combination this
        fin_cases j₁ <;> fin_cases j₂ <;>
          simp only [Qmat, extract_info, hA]
        · ring
        · linear_combination -r ^ 2 * hall i₂ i₁
        · linear_combination -r * hall i₁ i₂
        · linear_combination r ^ 2 * hall i₂ i₁
        · ring
        · linear_combination hall i₁ i₂
        · linear_combination r * hall i₁ i₂
        · linear_combination hall i₂ i₁
        · ring
      exact finish_finite false r hroot hpair
  -- Step 2: Apply `layer_killed_of_quot3` + `Torsion.Square` wedge decomposition on `B' = symmBoard C s'`
  obtain ⟨s', hroot⟩ := hroot_ex
  let B' := symmBoard C s'
  have hsq : (Torsion.entries B') ^ 2 ≤ Torsion.localAnn (eval₂Hom p ξ) :=
    layer_killed_of_quot3 B' h hn hn9 O (ho s') (hquotN_s s') hroot
  have hnz' : ∃ i j, B'.omegaForm i j ≠ 0 := by
    by_contra! hz
    have hden0 : Orbit.den (info B' false) ≠ 0 := hroot.1
    apply hden0
    have hinfo : info B' false = (0, 0, 0) := by
      rw [← extract_info]
      refine Prod.ext (funext fun i => ?_)
        (Prod.ext (funext fun i => funext fun j => ?_) (funext fun i => ?_)) <;>
        exact hz _ _
    simp [hinfo, Orbit.den, axial]
  obtain ⟨z, hzne, hx⟩ := SymbolPair.read_exists (SymbolPair.span B') B'.determinant B'.zero_six
    (fun _ x => htest x) hnz'
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hzne
  have hloc (i : Quadratic.I) : B'.six i * B'.six j.1 ∈ Torsion.localAnn (eval₂Hom p ξ) := by
    apply hsq
    rw [pow_two]
    exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_range_self _))
      (Ideal.subset_span (Set.mem_range_self _))
  have hdeg : Torsion.Degenerate B'.omegaForm :=
    Torsion.rank_obstruction (SymbolPair.span B') B'.determinant B'.zero_six hx j hj hloc
  have hhid_z : SymbolPair.Hidden B'.omegaForm z := by
    intro w
    refine SymbolPair.detect (ψ := eval₂Hom p ξ) (SymbolPair.relations B') ?_
    induction w with
    | nil => exact hx
    | cons a ws ih =>
      exact SymbolPair.propagate (SymbolPair.span B') B'.determinant (SymbolPair.frozen_gen B')
        (SymbolPair.relations B') B'.zero_six ih a
  obtain ⟨c', e', hwedge⟩ :=
    rank_obstruction_wedge (SymbolPair.span B') B'.determinant B'.zero_six hx j hloc
  let r : K := Orbit.num (info B' false) / Orbit.den (info B' false)
  have hqr : ∀ i : H, quadLine (extract false B'.omegaForm) r i = 0 := by
    rw [extract_info]
    exact hroot.2 r (div_mul_cancel₀ _ hroot.1)
  have hhid_k (m : H) : SymbolPair.Hidden B'.omegaForm (k0Vec r m) :=
    hidden_k0Vec form_skew hqr m
  have hcases : RankLe2 B'.omegaForm ∨ (Torsion.Degenerate B'.omegaForm ∧ DimKerGe4 B'.omegaForm) := by
    by_cases hmem : ∃ α : H → K, z = ∑ m : H, α m • k0Vec r m
    · left
      obtain ⟨α, rfl⟩ := hmem
      have hratio (u : Quadratic.I) :
          (∑ m : H, α m • k0Vec r m) (u, true) = (-r) * (∑ m : H, α m • k0Vec r m) (u, false) := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, k0Vec_ratio, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      let a : Quadratic.I → K := fun u => (∑ m : H, α m • k0Vec r m) (u, false)
      let f' : Quadratic.I → K := fun u => c' u - r * e' u
      have hfac (i l : Quadratic.I) :
          (eval₂Hom p ξ B'.Z.det * (∑ m : H, α m • k0Vec r m) j) * B'.omegaForm i l =
            a i * f' l - a l * f' i := by
        have hw := hwedge i l
        simp only [hratio, a, f', Board.omegaForm] at hw ⊢
        linear_combination hw
      have hd_ne : eval₂Hom p ξ B'.Z.det * (∑ m : H, α m • k0Vec r m) j ≠ 0 :=
        mul_ne_zero B'.determinant hj
      intro i₁ i₂ i₃ i₄
      apply mul_left_cancel₀ (pow_ne_zero 2 hd_ne)
      rw [mul_zero]
      have h1 := hfac i₁ i₂; have h2 := hfac i₃ i₄
      have h3 := hfac i₁ i₃; have h4 := hfac i₂ i₄
      have h5 := hfac i₁ i₄; have h6 := hfac i₂ i₃
      set D := eval₂Hom p ξ B'.Z.det * (∑ m : H, α m • k0Vec r m) j
      have : D ^ 2 * (B'.omegaForm i₁ i₂ * B'.omegaForm i₃ i₄ -
          B'.omegaForm i₁ i₃ * B'.omegaForm i₂ i₄ + B'.omegaForm i₁ i₄ * B'.omegaForm i₂ i₃) =
          (D * B'.omegaForm i₁ i₂) * (D * B'.omegaForm i₃ i₄) -
          (D * B'.omegaForm i₁ i₃) * (D * B'.omegaForm i₂ i₄) +
          (D * B'.omegaForm i₁ i₄) * (D * B'.omegaForm i₂ i₃) := by ring
      rw [this, h1, h2, h3, h4, h5, h6]
      ring
    · right
      refine ⟨hdeg, ?_⟩
      let Z4 : Fin 4 → SymbolPair.Value K := fun k =>
        match k with
        | 0 => z | 1 => k0Vec r 0 | 2 => k0Vec r 1 | 3 => k0Vec r 2
      refine ⟨Z4, fun k => ?_, fun coeff hsum => ?_⟩
      · fin_cases k
        · exact hhid_z
        · exact hhid_k 0
        · exact hhid_k 1
        · exact hhid_k 2
      · have hc0 : coeff 0 = 0 := by
          by_contra h0
          apply hmem
          refine ⟨fun m => -(coeff 0)⁻¹ * coeff m.succ, ?_⟩
          funext u
          have hu := congrFun hsum u
          simp only [Z4, Fin.sum_univ_four, Finset.sum_apply, Pi.smul_apply,
            Pi.zero_apply, smul_eq_mul, Fin.sum_univ_three] at hu ⊢
          have hs0 : (0 : Fin 3).succ = 1 := rfl
          have hs1 : (1 : Fin 3).succ = 2 := rfl
          have hs2 : (2 : Fin 3).succ = 3 := rfl
          rw [hs0, hs1, hs2]
          apply mul_left_cancel₀ h0
          field_simp [h0]
          linear_combination hu
        have hcm (m : H) : coeff m.succ = 0 := by
          have hm := congrFun hsum (sndCol m, false)
          simp only [Z4, Fin.sum_univ_four, Finset.sum_apply, Pi.smul_apply,
            Pi.zero_apply, smul_eq_mul, hc0, zero_mul, zero_add, k0Vec_sndCol] at hm
          fin_cases m <;> simpa using hm
        funext k
        fin_cases k
        · exact hc0
        · exact hcm 0
        · exact hcm 1
        · exact hcm 2
  -- Step 3: Kill both branches via `netRank2` and `netPInt`
  rcases hcases with hrk2 | ⟨hdeg', hd4⟩
  · obtain ⟨V, _, cv, s, _, hcne, ho'⟩ := reduce_intNet4 (hmot s' netRank2)
    exact netRank2_no_rankLe2 hcne (rankLe2_descend' hrk2 ho')
  · obtain ⟨V, _, cv, s, _, hcne, ho'⟩ := reduce_intNet4 (hmot s' netPInt)
    have hdegV : Torsion.Degenerate (netP (cv 0) (cv 1) (cv 2) (cv 3)) := by
      rw [← netPInt_eval_eq]; exact Torsion.descend hdeg' ho'
    have hd4V : DimKerGe4 (netP (cv 0) (cv 1) (cv 2) (cv 3)) := by
      rw [← netPInt_eval_eq]; exact dimKerGe4_descend hd4 ho'
    have hw0 : cv 3 = 0 := netP_degenerate_w_zero hdegV
    rw [hw0] at hd4V
    have hxyu : cv 0 ≠ 0 ∨ cv 1 ≠ 0 ∨ cv 2 ≠ 0 := by
      by_contra! h0
      exact hcne (funext fun k => by fin_cases k <;> simp [h0, hw0])
    exact branchP_no_dimKerGe4 hxyu hd4V

end PeeledPersistent

/-! ### 4. Unconditional Closure of ALL `r ≥ 2` Nullity-Two Pairs (`13 → 93`, `14 → 107`, `17 → 156`, ...) -/

section MainNullityTwoR2

/-- The entire `r ≥ 2` nullity-two region: `10 ≤ n`, `slots n + 2 ≤ q`, `n < 3(q - slots n + 3)`.
Note that `r ≥ 2` and `n < 3r + 9` AUTOMATICALLY imply `n ≤ 4r + 6` and `loss + 8 ≤ n`. -/
def InNullityTwoR2Region (n q : ℕ) : Prop :=
  10 ≤ n ∧ slots n + 2 ≤ q ∧ n < 3 * (q - slots n + 3)

/-- **Unconditional Persistent Exclusion across ALL of `InNullityTwoR2Region`**
(`13 → 93`, `14 → 107`, `15 → 123`, `16 → 139`, `17 → 156`, `19 → 194`, `20 → 214`, ...). -/
theorem no_persistent_nullity_two_r2 :
    ∀ n q : ℕ, InNullityTwoR2Region n q → ¬Coisotropic.Persistent n q := by
  classical
  intro n q ⟨hn, hq2, h3⟩
  by_cases hlow : n ≤ 2 * (q - slots n + 2) + 1
  · intro hp
    exact SymbolPair.no_persistent (by omega) (by omega) (by omega) hp
  rintro ⟨E, hE, _, r, z, μ, hμ, N, hs, hm, hI, ⟨j, hj⟩, hz, _, _, _, _, hl, _⟩
  let L := AlgebraicClosure E
  let a := algebraMap E L
  let w := a.comp r
  let y := a ∘ z
  have he : RingHom.ker w = RingHom.ker r := RingHom.ker_comp_of_injective r a.injective
  have hy : y j = 1 := by rw [show y j = a (z j) from rfl, hj, map_one]
  have hne : y ≠ 0 := fun h => one_ne_zero (α := L) (hy.symm.trans (congrFun h j))
  have ha_mob : mobile (RingHom.ker w) := he.symm ▸ hm
  have hb : ∀ F ∈ Graded.ann n q, eval₂Hom w y F = 0 := by
    intro F hF
    have hu := congrArg a (show eval₂Hom r z F = 0 from hl hF)
    rw [MvPolynomial.map_eval₂Hom, map_zero] at hu
    exact hu
  have hq : slots n < q := by omega
  have hu2n : 2 * n ≤ q := by
    have := Nat.mul_le_mul_left n (show 4 ≤ n + 1 from by omega)
    rw [mul_comm n 4] at this
    unfold slots at hq
    omega
  have hf : Slice.Freedom w y (n - 1) := SymbolPair.free ha_mob hy
  have hg : Slice.Freedom w y := Many.expand hf (by omega)
  obtain ⟨ν, hν, ⟨A⟩⟩ := adapt w (Adapter.rank hg.no_tests hu2n)
  obtain ⟨u, v, t, hpair⟩ := A.pairs_of hq hne (Graded.slow ha_mob hb) (fun s => by
    apply hb
    rw [A.sub]
    exact Graded.minor_mem _ _ (A.normal_c s))
  have hc := hpair.either.resolve_right (fun ht =>
    hpair.fixed_simple hne ht (hg.fixed A) (hq.trans_le A.count))
  let m := q - slots n + 2
  let loss := n - 2 * m
  let extra := loss - 1
  have ha : Room A.mat y u v t loss :=
    room (loss := loss) hq (by unfold loss m; omega) h3 hpair hc hne (hg.fixed A)
  have hloss_n : loss + 8 ≤ n := by unfold loss m; omega
  have hsize : n - 1 ≤ 2 * finrank L ((ν → L) ⧸ imageS A.mat y) + extra := by
    have h1 := ha.sizes.1
    unfold extra loss m at h1 ⊢
    omega
  obtain ⟨d, row, ax, D, hD, hcol⟩ := Reorder.boards ha hloss_n (show m ≤ q - slots n + 2 from le_rfl)
  let F (e : Cut ↪ Fin m) (s : Bool × Fin 3) : Finset (Pol n q) :=
    samples (brackets (symmBoard (D e) s)) ∪
      Finset.univ.biUnion (fun idx => samples (nest (symmBoard (D e) s) idx))
  let g (idx : Σ e : Cut ↪ Fin m, Σ s : Bool × Fin 3, ↥(F e s)) : Pol n q := idx.2.2.val
  obtain ⟨O, hO, ho⟩ := ha.control_budget (by omega) hsize hf g
  -- If any triple can move its 6×6 pencil, `SymbolPair.plane_test` immediately gives `False`
  by_cases hmove : ∃ e : Cut ↪ Fin m, CanMove (D e).omegaForm
  · obtain ⟨e, hd⟩ := hmove
    have hnz : ∃ i j', (D e).omegaForm i j' ≠ 0 := by
      obtain ⟨δ, c1, c2, hn', hδ⟩ := hd
      by_contra! hh
      have hu := hδ 0 4
      have hv' := hδ 1 5
      simp [hh, plane] at hu hv'
      exact hn'.elim (fun h0 => h0 hu.symm) (fun h0 => h0 hv'.symm)
    obtain ⟨w0, hw0, ht0⟩ := SymbolPair.obstruction_all (SymbolPair.span (D e)) (D e).determinant
      (SymbolPair.frozen_gen (D e)) (SymbolPair.relations (D e)) (D e).zero_six hb hnz
    exact hw0 (SymbolPair.plane_test hd ht0)
  push Not at hmove
  let Pr := O.rangeRestrict
  let S (i : Fin m) : Submodule L ↥(range O) := (localRow A y row (ax i)).map Pr
  let Lsub (e : Cut ↪ Fin m) : Submodule L ↥(range O) := (LinearMap.ker (acts (D e))).map Pr
  let M₄ : Submodule L ↥(range O) := (pure4 A).map Pr
  have hM4_le (e : Cut ↪ Fin m) : M₄ ≤ Lsub e :=
    Submodule.map_mono (pure4_le_ker_acts (D e))
  have move_L (e f : Cut ↪ Fin m) (he' : ∀ i, ∃ j', f i = e j') : Lsub e ≤ Lsub f := by
    apply Submodule.map_mono
    apply Reorder.kernel_mono _ _ (hcol _ _)
    intro l
    obtain ⟨t', ht'⟩ := he' l
    exact ⟨t', by rw [(hD f).2, (hD e).2, Function.Embedding.trans_apply,
      Function.Embedding.trans_apply, ht']⟩
  have triple (i j' k : Fin m) (hij : i ≠ j') (hik : i ≠ k) (hjk : j' ≠ k) :
      let T := Lsub (Overlap.labels i j' k hij hik hjk)
      (∀ t', t' ≠ i → t' ≠ j' → t' ≠ k → S t' ≤ T) ∧ Separate T (S j') (S k) ∧
        (Shared T (S i) (S j') ∨ Shared T (S i) (S k) ∨ Shared T (S j') (S k)) := by
    let e := Overlap.labels i j' k hij hik hjk
    let C := D e
    have hr : C.P.row = row := (hD e).1
    have hax : C.P.axis = e.trans ax := (hD e).2
    have hei : (layer C 0).map Pr = S i := by unfold layer; rw [hr, hax]; rfl
    have hej : (layer C 1).map Pr = S j' := by unfold layer; rw [hr, hax]; rfl
    have hek : (layer C 2).map Pr = S k := by unfold layer; rw [hr, hax]; rfl
    have he0 (x' y' : L) (hxy : x' ≠ 0 ∨ y' ≠ 0)
        (hp' : plane x' y' ∈ (LinearMap.ker Pr).map (acts C)) : False := by
      obtain ⟨u0, hu0', hu0''⟩ := hp'
      have hz0 : O u0 = 0 := congrArg Subtype.val (show Pr u0 = 0 from hu0')
      obtain ⟨δ, hi', hδ⟩ := ho u0 hz0
      apply hmove e
      refine ⟨δ, x', y', hxy, fun l k' => ?_⟩
      exact (atSymbol_field (F := brackets C) (v := u0.val) δ hi'
        (fun f hm' => hδ ⟨e, ⟨(false, 0), ⟨f, Finset.mem_union_left _ hm'⟩⟩⟩) l k').trans
        (congrFun (congrFun hu0'' l) k')
    refine ⟨?_, ?_, ?_⟩
    · intro t' ti tj tk
      apply Submodule.map_mono
      intro x' hx'
      have hu' : x'.val ∈ Many.quiet A y row (ax t') := hx'
      apply hu'.2 C hr.symm
      rw [hax]
      intro l
      change ax t' ≠ ax (e l)
      apply ax.injective.ne
      fin_cases l <;> simp [e, Overlap.labels, ti, tj, tk]
    · intro v' hv'
      rw [← hej, ← hek, ← Submodule.map_sup] at hv'
      obtain ⟨u', x', y', hz', hxy, hr'⟩ := Many.cancel Pr (acts C) hv'
        (produce C ha hloss_n 1 0) (produce C ha hloss_n 0 1)
      rw [linear_plane] at hr'
      exact he0 x' y' hxy ⟨u', hz', hr'⟩
    rw [← hei, ← hej, ← hek]
    exact one_edge C Pr ha hloss_n (he0 1 0 (.inl one_ne_zero))
  have hhM4 : Obstructed S M₄ := by
    intro i j' k hij hik hjk
    obtain ⟨ho', hp', hs'⟩ := triple i j' k hij hik hjk
    refine ⟨_, hM4_le _, ho', hp', ?_, ?_, hs'⟩
    · apply (triple j' i k hij.symm hjk hik).2.1.shrink
      apply move_L
      intro l; fin_cases l
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
      exact ⟨2, rfl⟩
    · apply (triple k i j' hik.symm hjk.symm hij).2.1.shrink
      apply move_L
      intro l; fin_cases l
      · exact ⟨2, rfl⟩
      · exact ⟨0, rfl⟩
      exact ⟨1, rfl⟩
  obtain ⟨e, D', huni, hrank⟩ := peel_obstructed hhM4 (by unfold m; omega)
  have hij : e 0 ≠ e 1 := e.injective.ne (by decide)
  have hik : e 0 ≠ e 2 := e.injective.ne (by decide)
  have hjk : e 1 ≠ e 2 := e.injective.ne (by decide)
  have he_eq : Overlap.labels (e 0) (e 1) (e 2) hij hik hjk = e := by
    ext l; fin_cases l <;> rfl
  obtain ⟨hout, _, _⟩ := triple (e 0) (e 1) (e 2) hij hik hjk
  rw [he_eq] at hout
  have hD_le : D' ≤ Lsub e := huni (Lsub e) (hM4_le e) fun t' ht' =>
    hout t' (ht' 0).symm (ht' 1).symm (ht' 2).symm
  have hL_lb : finrank L ↥M₄ + 2 * (m - 3) ≤ finrank L ↥(Lsub e) :=
    hrank.trans (Submodule.finrank_mono hD_le)
  have hW_ub : finrank L ↥(range O) ≤ 2 * (m - 3) + 3 := by
    unfold extra loss m at hO; unfold m; omega
  refine exclude_persistent_of_peeled (D e) ha hloss_n (by omega) (fun _ hF => hb _ hF) O
    (fun s u0 hu0 => ?_) hL_lb hW_ub
  obtain ⟨δ, hξ, hδ⟩ := ho u0 hu0
  refine ⟨δ, hξ,
    fun f hm' => hδ ⟨e, ⟨s, ⟨f, Finset.mem_union_left _ hm'⟩⟩⟩,
    fun idx f hm' => hδ ⟨e, ⟨s, ⟨f, Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ _, hm'⟩)⟩⟩⟩⟩

/-- **Unconditional Flat-Multiplier Lift across ALL of `InNullityTwoR2Region`**. -/
theorem dilation_lift_nullity_two_r2 :
    ∀ n q : ℕ, InNullityTwoR2Region n q → Dilation.Lift n q := by
  intro n q hreg
  have hn : 10 ≤ n := hreg.1
  have hq : slots n < q := by have := hreg.2.1; omega
  have hu : 2 * n ≤ q := by
    have := Nat.mul_le_mul_left n (show 4 ≤ n + 1 from by omega)
    rw [mul_comm n 4] at this
    unfold slots at hq
    omega
  by_contra h
  exact no_persistent_nullity_two_r2 n q hreg
    ((Dilation.persistent_iff (by omega) hq hu).mpr h)

/-- **Unconditional Moving-Prime Exclusion across ALL of `InNullityTwoR2Region`**
with `2 * (q - slots n + 2) + 2 ≤ n`. -/
theorem no_displacement_nullity_two_r2 {n q : ℕ} {P : Ideal (Pol n q)}
    (hreg : InNullityTwoR2Region n q) (hhigh : 2 * (q - slots n + 2) + 2 ≤ n)
    (hp : P.IsPrime) (hb : I n q ≤ P) (ht : ¬Ambient.Tests P) (hi : ¬Invariant P) : False := by
  classical
  obtain ⟨hn, hq2, h3⟩ := hreg
  have hq : slots n < q := by omega
  have hu : 2 * n ≤ q := by
    have := Nat.mul_le_mul_left n (show 4 ≤ n + 1 from by omega)
    rw [mul_comm n 4] at this
    unfold slots at hq
    omega
  obtain ⟨K, hK, _, _, w, z, ν, hν, A, b, c, t, hf, hz', hbc, hc, Q, hQ, hl⟩ :=
    Mixed.displace_closed (by omega) hq hu hp hb ht hi
  let m := q - slots n + 2
  let loss := n - 2 * m
  have ha : Room A.mat z b c t loss :=
    room (loss := loss) hq (by unfold loss m; omega) h3 hbc hc hz' (hf.fixed A)
  have hloss_n : loss + 8 ≤ n := by unfold loss m; omega
  obtain ⟨d, row, a, D, hD, hcol⟩ := Reorder.boards ha hloss_n (show m ≤ q - slots n + 2 from le_rfl)
  let F (e : Cut ↪ Fin m) : Finset (Pol n q) :=
    samples (brackets (D e)) ∪ Finset.univ.biUnion (fun idx => samples (nest (D e) idx))
  let g (j : Σ e : Cut ↪ Fin m, ↥(F e)) : Pol n q := j.2.val
  obtain ⟨O, hO, ho⟩ := ha.control (by omega) hf g
  by_cases hmove : ∃ e : Cut ↪ Fin m, CanMove (D e).omegaForm
  · obtain ⟨e, hce⟩ := hmove
    have hQp := Slice.prime (horizontal q) hQ.1.1
    have hmin := (D e).minors hQp hl (fun G hG => hG.vanishes system commute hQ)
    exact Pencil.eliminate hQp hl (fun _ hF _ hG => Vanishes.bracket hF hG hQ.1.1 commute)
      hmin (D e).zero_six hce
  push Not at hmove
  let Pr := O.rangeRestrict
  let S (i : Fin m) : Submodule K ↥(range O) := (localRow A z row (a i)).map Pr
  let Lsub (e : Cut ↪ Fin m) : Submodule K ↥(range O) := (LinearMap.ker (acts (D e))).map Pr
  let M₄ : Submodule K ↥(range O) := (pure4 A).map Pr
  have hM4_le (e : Cut ↪ Fin m) : M₄ ≤ Lsub e :=
    Submodule.map_mono (pure4_le_ker_acts (D e))
  have move_L (e f : Cut ↪ Fin m) (he : ∀ i, ∃ j, f i = e j) : Lsub e ≤ Lsub f := by
    apply Submodule.map_mono
    apply Reorder.kernel_mono _ _ (hcol _ _)
    intro l
    obtain ⟨t', ht'⟩ := he l
    exact ⟨t', by rw [(hD f).2, (hD e).2, Function.Embedding.trans_apply,
      Function.Embedding.trans_apply, ht']⟩
  have triple (i j k : Fin m) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      let T := Lsub (Overlap.labels i j k hij hik hjk)
      (∀ t', t' ≠ i → t' ≠ j → t' ≠ k → S t' ≤ T) ∧ Separate T (S j) (S k) ∧
        (Shared T (S i) (S j) ∨ Shared T (S i) (S k) ∨ Shared T (S j) (S k)) := by
    let e := Overlap.labels i j k hij hik hjk
    let C := D e
    have hr : C.P.row = row := (hD e).1
    have hax : C.P.axis = e.trans a := (hD e).2
    have hei : (layer C 0).map Pr = S i := by unfold layer; rw [hr, hax]; rfl
    have hej : (layer C 1).map Pr = S j := by unfold layer; rw [hr, hax]; rfl
    have hek : (layer C 2).map Pr = S k := by unfold layer; rw [hr, hax]; rfl
    have he (x y : K) (hxy : x ≠ 0 ∨ y ≠ 0)
        (hp' : plane x y ∈ (LinearMap.ker Pr).map (acts C)) : False := by
      obtain ⟨u, hu', hu''⟩ := hp'
      have hz0 : O u = 0 := congrArg Subtype.val (show Pr u = 0 from hu')
      obtain ⟨δ, hi', hδ⟩ := ho u hz0
      apply hmove e
      refine ⟨δ, x, y, hxy, fun l k' => ?_⟩
      exact (atSymbol_field (F := brackets C) (v := u.val) δ hi'
        (fun f hm => hδ ⟨e, ⟨f, Finset.mem_union_left _ hm⟩⟩) l k').trans
        (congrFun (congrFun hu'' l) k')
    refine ⟨?_, ?_, ?_⟩
    · intro t' ti tj tk
      apply Submodule.map_mono
      intro x hx
      have hu' : x.val ∈ Many.quiet A z row (a t') := hx
      apply hu'.2 C hr.symm
      rw [hax]
      intro l
      change a t' ≠ a (e l)
      apply a.injective.ne
      fin_cases l <;> simp [e, Overlap.labels, ti, tj, tk]
    · intro v hv
      rw [← hej, ← hek, ← Submodule.map_sup] at hv
      obtain ⟨u', x, y, hz', hxy, hr'⟩ := Many.cancel Pr (acts C) hv
        (produce C ha hloss_n 1 0) (produce C ha hloss_n 0 1)
      rw [linear_plane] at hr'
      exact he x y hxy ⟨u', hz', hr'⟩
    rw [← hei, ← hej, ← hek]
    exact one_edge C Pr ha hloss_n (he 1 0 (.inl one_ne_zero))
  have hhM4 : Obstructed S M₄ := by
    intro i j k hij hik hjk
    obtain ⟨ho', hp', hs'⟩ := triple i j k hij hik hjk
    refine ⟨_, hM4_le _, ho', hp', ?_, ?_, hs'⟩
    · apply (triple j i k hij.symm hjk hik).2.1.shrink
      apply move_L
      intro l; fin_cases l
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
      exact ⟨2, rfl⟩
    · apply (triple k i j hik.symm hjk.symm hij).2.1.shrink
      apply move_L
      intro l; fin_cases l
      · exact ⟨2, rfl⟩
      · exact ⟨0, rfl⟩
      exact ⟨1, rfl⟩
  obtain ⟨e, D', huni, hrank⟩ := peel_obstructed hhM4 (by unfold m; omega)
  have hij : e 0 ≠ e 1 := e.injective.ne (by decide)
  have hik : e 0 ≠ e 2 := e.injective.ne (by decide)
  have hjk : e 1 ≠ e 2 := e.injective.ne (by decide)
  have he_eq : Overlap.labels (e 0) (e 1) (e 2) hij hik hjk = e := by
    ext l; fin_cases l <;> rfl
  obtain ⟨hout, _, _⟩ := triple (e 0) (e 1) (e 2) hij hik hjk
  rw [he_eq] at hout
  have hD_le : D' ≤ Lsub e := huni (Lsub e) (hM4_le e) fun t' ht' =>
    hout t' (ht' 0).symm (ht' 1).symm (ht' 2).symm
  have hL_lb : finrank K ↥M₄ + 2 * (m - 3) ≤ finrank K ↥(Lsub e) :=
    hrank.trans (Submodule.finrank_mono hD_le)
  have hW_ub : finrank K ↥(range O) ≤ 2 * (m - 3) + 4 := by
    unfold loss m at hO; unfold m; omega
  refine exclude_moving_of_peeled (D e) ha hloss_n (by omega) O
    (fun u hu' => ?_) hL_lb hW_ub (Slice.prime _ hQ.1.1) hl
    (fun _ hF _ hG => Vanishes.bracket hF hG hQ.1.1 commute)
    (fun s => by rw [A.sub]; exact minor_vanishes system hQ _ _ (A.normal_c s))
  obtain ⟨δ, hξ, hδ⟩ := ho u hu'
  refine ⟨δ, hξ, fun f hm => hδ ⟨e, ⟨f, Finset.mem_union_left _ hm⟩⟩,
    fun idx f hm => hδ ⟨e, ⟨f, Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ _, hm⟩)⟩⟩⟩

/-- **Unconditional `Case42` across ALL of `InNullityTwoR2Region`**
(`10 ≤ n`, `slots n + 2 ≤ q`, `n < 3(q - slots n + 3)`). -/
theorem case42_nullity_two_r2 : ∀ n q : ℕ, InNullityTwoR2Region n q → Curved.Case42 n q := by
  intro n q hreg
  obtain ⟨hn, hq2, h3⟩ := hreg
  by_cases hlow : n ≤ 2 * (q - slots n + 2) + 1
  · exact Reorder.range42 (by omega) (by omega) (by omega)
  have hq : slots n < q := by omega
  have hu : 2 * n ≤ q := by
    have := Nat.mul_le_mul_left n (show 4 ≤ n + 1 from by omega)
    rw [mul_comm n 4] at this
    unfold slots at hq
    omega
  apply of_tests (by omega)
  apply finite_of
  intro P hp hI
  by_contra ht
  have hb : Bounded P := by by_contra he; exact ht (Conditions.tests (many he _))
  exact no_displacement_nullity_two_r2 ⟨hn, hq2, h3⟩ (by omega) hp hI ht (fun hi =>
    no_persistent_nullity_two_r2 n q ⟨hn, hq2, h3⟩
      (Coisotropic.persistent (by omega) hq hu hp hb hi))

/-- **Unconditional `NonlinearCase42` across ALL of `InNullityTwoR2Region`**. -/
theorem nonlinear_case42_nullity_two_r2 :
    ∀ n q : ℕ, InNullityTwoR2Region n q → NonlinearCase42 n q :=
  fun n q hreg => case42_nonlinear (case42_nullity_two_r2 n q hreg)

/-- **Complete Closure of the Nullity-Two Frontier Except `(11, 67)`**:
For EVERY `(n, q)` with `0 < n`, `slots n < q`, and `n < 3 * (q - slots n + 3)`,
if `(n, q) ≠ (11, 67)` then `Gromov.Curved.Case42 n q` holds unconditionally! -/
theorem case42_nullity_two_except_11_67 :
    ∀ n q : ℕ, 0 < n → slots n < q → n < 3 * (q - slots n + 3) →
      (n, q) ≠ (11, 67) → Curved.Case42 n q := by
  intro n q hn hq h3 hne
  by_cases hn9 : n ≤ 9
  · exact Layer.range42 hn hq (Or.inl hn9)
  · by_cases hq2 : slots n + 2 ≤ q
    · exact case42_nullity_two_r2 n q ⟨by omega, hq2, h3⟩
    · have hr1 : q = slots n + 1 := by omega
      have hn11 : n = 10 ∨ n = 11 := by omega
      rcases hn11 with rfl | rfl
      · have hq56 : q = 56 := by unfold slots at hr1; omega
        subst hq56
        exact Gromov.CurvedNonlinear.ten_fifty_six
      · have hq67 : q = 67 := by unfold slots at hr1; omega
        exact (hne (Prod.ext rfl hq67)).elim

/-- **Complete Nonlinear Closure of the Nullity-Two Frontier Except `(11, 67)`**. -/
theorem nonlinear_case42_nullity_two_except_11_67 :
    ∀ n q : ℕ, 0 < n → slots n < q → n < 3 * (q - slots n + 3) →
      (n, q) ≠ (11, 67) → NonlinearCase42 n q :=
  fun n q hn hq h3 hne => case42_nonlinear (case42_nullity_two_except_11_67 n q hn hq h3 hne)

/-! ### 5. Named Unconditional Benchmark Theorems (`13 → 93`, `14 → 107`, `17 → 156`) -/

/-- **Unconditional Gromov 42 at `13 → 93`** (`r = 2, loss = 5`, closes `r = 2` of `InLoss5Region`). -/
theorem case42_13_93 : Curved.Case42 13 93 :=
  case42_nullity_two_r2 13 93 ⟨by decide, by decide, by decide⟩

theorem nonlinear_case42_13_93 : NonlinearCase42 13 93 :=
  case42_nonlinear case42_13_93

theorem no_persistent_13_93 : ¬Coisotropic.Persistent 13 93 :=
  no_persistent_nullity_two_r2 13 93 ⟨by decide, by decide, by decide⟩

theorem dilation_lift_13_93 : Dilation.Lift 13 93 :=
  dilation_lift_nullity_two_r2 13 93 ⟨by decide, by decide, by decide⟩

/-- **Unconditional Gromov 42 at `14 → 107`** (`r = 2, loss = 6`). -/
theorem case42_14_107 : Curved.Case42 14 107 :=
  case42_nullity_two_r2 14 107 ⟨by decide, by decide, by decide⟩

theorem nonlinear_case42_14_107 : NonlinearCase42 14 107 :=
  case42_nonlinear case42_14_107

theorem no_persistent_14_107 : ¬Coisotropic.Persistent 14 107 :=
  no_persistent_nullity_two_r2 14 107 ⟨by decide, by decide, by decide⟩

theorem dilation_lift_14_107 : Dilation.Lift 14 107 :=
  dilation_lift_nullity_two_r2 14 107 ⟨by decide, by decide, by decide⟩

/-- **Unconditional Gromov 42 at `17 → 156`** (`r = 3, loss = 7`). -/
theorem case42_17_156 : Curved.Case42 17 156 :=
  case42_nullity_two_r2 17 156 ⟨by decide, by decide, by decide⟩

theorem nonlinear_case42_17_156 : NonlinearCase42 17 156 :=
  case42_nonlinear case42_17_156

theorem no_persistent_17_156 : ¬Coisotropic.Persistent 17 156 :=
  no_persistent_nullity_two_r2 17 156 ⟨by decide, by decide, by decide⟩

theorem dilation_lift_17_156 : Dilation.Lift 17 156 :=
  dilation_lift_nullity_two_r2 17 156 ⟨by decide, by decide, by decide⟩

end MainNullityTwoR2

end Gromov.CurvedNonlinear.Frontier
end
