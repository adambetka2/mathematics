module

public import gromov.curved_nonlinear.next42.statement
public import gromov.curved.reorder.exclude

@[expose] public section

/-! # Independent Pure Third-Order `Reorder` Persistence Exclusion on `n ≤ 4r + 4`

Refines `Gromov.Curved.Conormal.Reorder.can_move` by passing the persistent freedom budget
`budget = n - 1` directly into `Room.control_budget` (instead of relaxing `n - 1` to `n` via
`Many.expand`). Because the extra restriction count drops by `1` (from `n - 2(r + 2)` to
`n - 2(r + 2) - 1`), `Reorder.Obstructed.size` immediately rules out persistence across the
entire region `InReorder4r4Region`:
  `10 ≤ n`, `slots n + 2 ≤ q`, `n ≤ 4 * (q - slots n) + 4`, `n < 3 * (q - slots n + 3)`.

This yields:
1. A **second, independent** pure third-order exclusion of `Coisotropic.Persistent 12 80`
   (and `Dilation.Lift 12 80`) that does not use `Layer`, `Torsion`, or `SymbolPairClass`;
2. **New unconditional exclusions** beyond `Reorder.range42` and beyond the loss-four boundary:
   - `¬Coisotropic.Persistent 16 139` and `Dilation.Lift 16 139` (`r = 3, n = 16`);
   - `¬Coisotropic.Persistent 20 214` and `Dilation.Lift 20 214` (`r = 4, n = 20`).
-/

set_option autoImplicit false
noncomputable section

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module MvPolynomial
open Overlap Reorder
open Pencil (reads raw plane linear_plane CanMove brackets samples atSymbol_field)
open Many (localRow acts produce room Room)

namespace Gromov.CurvedNonlinear.Next42

section BudgetReorder

variable {n q budget loss extra : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {b c : Sym n K} {t : SymSlot n} {A : Adapter p ν}

/-- Budget-aware version of `Reorder.can_move`: uses `Room.control_budget` with arbitrary
`(budget, extra)` rather than relaxing `budget` to `n`. -/
theorem can_move_budget (h : Room A.mat ξ b c t loss) (hn : loss + 8 ≤ n)
    (hq : slots n + 2 ≤ q)
    (hsize : budget ≤ 2 * finrank K ((ν → K) ⧸ imageS A.mat ξ) + extra)
    (hl : extra + 5 ≤ 2 * (q - slots n + 2))
    (hf : Slice.Freedom p ξ budget) :
    ∃ (d : ℕ) (B : Board A ξ d), CanMove B.omegaForm := by
  classical
  let m := q - slots n + 2
  obtain ⟨d, r, a, D, hD, hcol⟩ := Reorder.boards h hn (show m ≤ q - slots n + 2 from le_rfl)
  let F (e : Cut ↪ Fin m) := samples (brackets (D e))
  let g (j : Σ e : Cut ↪ Fin m, ↥(F e)) := j.2.val
  obtain ⟨O, hO, ho⟩ := h.control_budget (by omega) hsize hf g
  let P := O.rangeRestrict
  let S (i : Fin m) := (localRow A ξ r (a i)).map P
  by_contra! hno
  let L (e : Cut ↪ Fin m) := (LinearMap.ker (acts (D e))).map P
  have move (e f : Cut ↪ Fin m) (he : ∀ i, ∃ j, f i = e j) : L e ≤ L f := by
    apply Submodule.map_mono
    apply Reorder.kernel_mono _ _ (hcol _ _)
    intro l
    obtain ⟨t', ht'⟩ := he l
    exact ⟨t', by rw [(hD f).2, (hD e).2, Function.Embedding.trans_apply,
      Function.Embedding.trans_apply, ht']⟩
  have triple (i j k : Fin m) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      let T := L (labels i j k hij hik hjk)
      (∀ t', t' ≠ i → t' ≠ j → t' ≠ k → S t' ≤ T) ∧ Separate T (S j) (S k) ∧
        (Shared T (S i) (S j) ∨ Shared T (S i) (S k) ∨ Shared T (S j) (S k)) := by
    let e := labels i j k hij hik hjk
    let C := D e
    have hr : C.P.row = r := (hD e).1
    have ha : C.P.axis = e.trans a := (hD e).2
    have hei : (layer C 0).map P = S i := by unfold layer; rw [hr, ha]; rfl
    have hej : (layer C 1).map P = S j := by unfold layer; rw [hr, ha]; rfl
    have hek : (layer C 2).map P = S k := by unfold layer; rw [hr, ha]; rfl
    have he (x y : K) (hxy : x ≠ 0 ∨ y ≠ 0)
        (hp : plane x y ∈ (LinearMap.ker P).map (acts C)) : False := by
      obtain ⟨u, hu, hu'⟩ := hp
      have hz : O u = 0 := congrArg Subtype.val (show P u = 0 from hu)
      obtain ⟨δ, hi, hδ⟩ := ho u hz
      apply hno d C
      refine ⟨δ, x, y, hxy, fun l k' => ?_⟩
      exact (atSymbol_field (F := brackets C) (v := u.val) δ hi
        (fun f hm => hδ ⟨e, ⟨f, hm⟩⟩) l k').trans (congrFun (congrFun hu' l) k')
    refine ⟨?_, ?_, ?_⟩
    · intro t' ti tj tk
      apply Submodule.map_mono
      intro x hx
      have hu : x.val ∈ Many.quiet A ξ r (a t') := hx
      apply hu.2 C hr.symm
      rw [ha]
      intro l
      change a t' ≠ a (e l)
      apply a.injective.ne
      fin_cases l <;> simp [e, labels, ti, tj, tk]
    · intro w hw
      rw [← hej, ← hek, ← Submodule.map_sup] at hw
      obtain ⟨z, x, y, hz, hxy, hr'⟩ := Many.cancel P (acts C) hw
        (produce C h hn 1 0) (produce C h hn 0 1)
      rw [linear_plane] at hr'
      exact he x y hxy ⟨z, hz, hr'⟩
    rw [← hei, ← hej, ← hek]
    exact one_edge C P h hn (he 1 0 (.inl one_ne_zero))
  have hh : Obstructed S ⊥ := by
    intro i j k hij hik hjk
    obtain ⟨ho', hp, hs⟩ := triple i j k hij hik hjk
    refine ⟨_, bot_le, ho', hp, ?_, ?_, hs⟩
    · apply (triple j i k hij.symm hjk hik).2.1.shrink
      apply move
      intro l
      fin_cases l
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
      exact ⟨2, rfl⟩
    apply (triple k i j hik.symm hjk.symm hij).2.1.shrink
    apply move
    intro l
    fin_cases l
    · exact ⟨2, rfl⟩
    · exact ⟨0, rfl⟩
    exact ⟨1, rfl⟩
  have hs := hh.size (by unfold m; omega)
  rw [finrank_bot, zero_add] at hs
  unfold m at hs
  omega

end BudgetReorder

/-- **Independent `Reorder` Persistence Exclusion on `InReorder4r4Region`**
(`10 ≤ n`, `slots n + 2 ≤ q`, `n ≤ 4(q - slots n) + 4`, `n < 3(q - slots n + 3)`).
Covers `12 → 80`, `16 → 139`, and `20 → 214` via pure third-order `Reorder` without
invoking `Layer`, `Torsion`, or `SymbolPairClass`. -/
theorem no_persistent_reorder_4r4 : TargetNoPersistentReorder4r4 := by
  intro n q hreg
  obtain ⟨hn, hq2, h4, h3⟩ := hreg
  by_cases hlow : n ≤ 2 * (q - slots n + 2) + 1
  · intro hp
    exact SymbolPair.no_persistent (by omega) (by omega) (by omega) hp
  rintro ⟨E, hE, _, r, z, μ, hμ, N, _, hm, _, _, hz, hf, _, _, _, hl, hv, _⟩
  have hj : ∀ F ∈ Ambient.Graded.ann n q, eval₂Hom r z F = 0 := fun _ h => hl h
  obtain ⟨u, v, t, h⟩ := N.pairs_of (by omega) hz (Ambient.Graded.slow hm hj) (fun s => hl (hv s))
  have hg : Slice.Freedom r z := Many.expand (budget := n - 1) hf (by omega)
  have hc := h.either.resolve_right (fun he =>
    h.fixed_simple hz he (hg.fixed N) ((show slots n < q by omega).trans_le N.count))
  let loss := n - 2 * (q - slots n + 2)
  let extra := loss - 1
  have ha : Room N.mat z u v t loss :=
    room (loss := loss) (by omega) (by unfold loss; omega) h3 h hc hz (hg.fixed N)
  have hsize : n - 1 ≤ 2 * finrank E ((μ → E) ⧸ imageS N.mat z) + extra := by
    have h1 := ha.sizes.1
    unfold extra loss at h1 ⊢
    omega
  obtain ⟨d, B, hd⟩ :=
    can_move_budget ha (by unfold loss; omega) hq2 hsize (by unfold extra loss; omega) hf
  have hnz : ∃ i j, B.omegaForm i j ≠ 0 := by
    obtain ⟨δ, a, c, hn', hδ⟩ := hd
    by_contra! hh
    have hu := hδ 0 4
    have hv' := hδ 1 5
    simp [hh, plane] at hu hv'
    exact hn'.elim (fun h0 => h0 hu.symm) (fun h0 => h0 hv'.symm)
  obtain ⟨w, hw, ht⟩ := SymbolPair.obstruction_all (SymbolPair.span B) B.determinant
    (SymbolPair.frozen_gen B) (SymbolPair.relations B) B.zero_six hj hnz
  exact hw (SymbolPair.plane_test hd ht)

/-- **Flat-multiplier lift across `InReorder4r4Region`** (`12 → 80`, `16 → 139`, `20 → 214`). -/
theorem dilation_lift_reorder_4r4 : TargetDilationLiftReorder4r4 := by
  intro n q hreg
  have hn : 10 ≤ n := hreg.1
  have hq : slots n < q := by have := hreg.2.1; omega
  have hu : 2 * n ≤ q := by
    have := Nat.mul_le_mul_left n (show 4 ≤ n + 1 from by omega)
    rw [mul_comm n 4] at this
    unfold slots at hq
    omega
  by_contra h
  exact no_persistent_reorder_4r4 n q hreg
    ((Dilation.persistent_iff (by omega) hq hu).mpr h)

/-- Independent pure third-order exclusion of persistence at `12 → 80`. -/
theorem no_persistent_12_80_reorder : ¬Coisotropic.Persistent 12 80 :=
  no_persistent_reorder_4r4 12 80 ⟨by decide, by decide, by decide, by decide⟩

/-- Unconditional exclusion of persistence at `16 → 139`. -/
theorem no_persistent_16_139 : ¬Coisotropic.Persistent 16 139 :=
  no_persistent_reorder_4r4 16 139 ⟨by decide, by decide, by decide, by decide⟩

/-- Unconditional flat-multiplier lift at `16 → 139`. -/
theorem dilation_lift_16_139 : Dilation.Lift 16 139 :=
  dilation_lift_reorder_4r4 16 139 ⟨by decide, by decide, by decide, by decide⟩

/-- Unconditional exclusion of persistence at `20 → 214`. -/
theorem no_persistent_20_214 : ¬Coisotropic.Persistent 20 214 :=
  no_persistent_reorder_4r4 20 214 ⟨by decide, by decide, by decide, by decide⟩

/-- Unconditional flat-multiplier lift at `20 → 214`. -/
theorem dilation_lift_20_214 : Dilation.Lift 20 214 :=
  dilation_lift_reorder_4r4 20 214 ⟨by decide, by decide, by decide, by decide⟩

end Gromov.CurvedNonlinear.Next42
end
