module

public import gromov.curved_nonlinear.next42.case_16_139

@[expose] public section

/-! # Unconditional Gromov 42 Across the Full `InReorder4r4Region` (`20 → 214`, `19 → 194`, ...)

Closes `Gromov.Curved.Case42 n q` and `Gromov.CurvedNonlinear.NonlinearCase42 n q` unconditionally
across the **entire** nullity-two `Reorder` boundary `InReorder4r4Region`:
  `10 ≤ n`, `slots n + 2 ≤ q`, `n ≤ 4 * (q - slots n) + 4`, `n < 3 * (q - slots n + 3)`
(in particular closing `20 → 214`, `19 → 194`, `21 → 236`, `22 → 258`, ... — eliminating every
nullity-two open pair for `r ≥ 4`!).

## Key Idea (`pure4` + `Reorder.Obstructed.size`)
Let `pure4 A ≤ ↥(raw A)` be the subspace spanned by ALL pure fourth-order vertical variations
`p ∘ vertical l u 2` (`l : Fin q`, `Integral u`). Because `vertical l u 1` and `vertical l u 2`
fix `A.bundle` and hence `C.six` for **every** board `C`, the leading-order bracket formula
shows `reads C (p ∘ vertical l u 2) = 0` for **every** board `C` (independent of `l`).
Therefore `M₄ := (pure4 A).map O.rangeRestrict` lies inside `L e = (ker (acts (D e))).map Pr`
for **every** triple `e : Cut ↪ Fin m`, giving `Reorder.Obstructed S M₄`.
Applying `Obstructed.size` yields
  `finrank K M₄ + 2 * m ≤ finrank K (range O) + 4 ≤ loss + 4 = (n - 2 * m) + 4 ≤ 2 * m`,
forcing **`finrank K M₄ = 0`**, i.e., **`O v = 0` for EVERY `v ∈ pure4 A`**!
In particular, on a peeled triple `C = D e` with `finrank (W ⧸ L e) ≤ 2`, we obtain:
1. Quotient-2 `Mixed.Rich (info C k)` (killing moving ratios) and full `B`-steering (proving
   algebraic independence of `blockB C k r` over `ℚ`);
2. Unconstrained pure fourth-order steering (`O v = 0`, `reads C v = 0`, `readT C k r v = Cs5 0`)
   directly from `image_eq_pure4_of_room`, immediately triggering
   `Next42.contradiction_of_algIndep_and_steer5`! -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Gromov.Targets Gromov.Jets Gromov.Curved Gromov.Curved.Conormal Gromov.CurvedNonlinear
open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module MvPolynomial
open Overlap Reorder Many Mixed Coupled IsLocalRing
open Pencil (raw reads brackets atSymbol_field samples CanMove plane linear_plane)
open Gromov.CurvedNonlinear.Next42
open Gromov.CurvedNonlinear.Next42.Hidden4Cert

namespace Gromov.CurvedNonlinear.Frontier

/-! ### 1. Universal Pure Fourth-Order Subspace `pure4 A` -/

section Pure4

variable {n q loss d : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {b c : Sym n K} {t : SymSlot n} {A : Adapter p ν}

private lemma at_pos_gen (l : Fin q) (u : Fin n → Pol n q) {m : ℕ} (hm : m ≠ 0)
    (r : Fin n ⊕ ν) (s : SymSlot n) :
    dx (vertical l u m) (A.bundle r s) = 0 := by
  let f : SymSlot n → Fin n ⊕ ν := fun _ => r
  change dx (vertical l u m) (A.bundle.submatrix f _root_.id s s) = 0
  rw [A.sub]
  apply symbol_fixed (A.fc f) (A.fd f) (move_U l u m)
  intro k a b'
  change Ambient.motion l u m (Ambient.H k a b') = 0
  rw [move_H]
  simp [hm]

private lemma fixed_z_pos (C : Board A ξ d) (l : Fin q) (u : Fin n → Pol n q) {m : ℕ} (hm : m ≠ 0)
    (a s : SymSlot n) :
    dx (vertical l u m) (C.Z a s) = 0 := by
  obtain ⟨j, rfl⟩ := C.e.surjective a
  rw [C.entry]
  rcases j with j | j | k
  · exact at_pos_gen l u hm _ _
  · exact at_pos_gen l u hm _ _
  · rw [Board.pick, Pi.single_apply]
    split
    · rw [← C_1, dx_C, Derivation.map_one_eq_zero, map_zero]
    · exact dx_zero _

private lemma fixed_col_pos (C : Board A ξ d) (l : Fin q) (u : Fin n → Pol n q) {m : ℕ} (hm : m ≠ 0)
    (k : Bool) (s : SymSlot n) :
    dx (vertical l u m) (C.col k s) = 0 := by
  rw [Board.col, adjugate_apply]
  apply fixed_det
  intro a j
  rw [updateRow_apply]
  split
  · rw [Pi.single_apply]
    split
    · rw [← C_1, dx_C, Derivation.map_one_eq_zero, map_zero]
    · exact dx_zero _
  · exact fixed_z_pos C l u hm a j

private lemma still_out_pos (C : Board A ξ d) (l : Fin q) (u : Fin n → Pol n q) {m : ℕ} (hm : m ≠ 0)
    (j : Cut) (k : Bool) :
    dx (vertical l u m) (C.out j k) = 0 := by
  rw [Board.out, mulVec, dotProduct, ← deriv_apply, map_sum]
  simp only [deriv_apply, dx_mul, at_pos_gen l u hm, fixed_col_pos C l u hm,
    zero_mul, mul_zero, add_zero, Finset.sum_const_zero]

private lemma still_six_pos (C : Board A ξ d) (l : Fin q) (u : Fin n → Pol n q) {m : ℕ} (hm : m ≠ 0)
    (a : Quadratic.I) :
    dx (vertical l u m) (C.six a) = 0 := by
  obtain ⟨j, rfl | rfl⟩ := columns a <;>
    simp only [Board.six, join_fst, join_snd, still_out_pos C l u hm]

/-- Every pure fourth-order vertical variation `vertical l u 2` annihilates ALL third-order
brackets of EVERY board `C` (independent of `l`). -/
theorem reads_vertical_two_zero (C : Board A ξ d) (l : Fin q) (u : Fin n → Pol n q)
    (hu : Integral u) :
    reads C (p ∘ vertical l u 2) = 0 := by
  funext a b'
  have he : Shift (horizontal q) (vertical l u) u := shifts l hu
  change Pencil.atSymbol ξ (brackets C a b') _ = 0
  rw [Pencil.atSymbol_push, brackets,
    leading (k := 1) he (still_six_pos C l u (by decide) a) (still_six_pos C l u (by decide) b'),
    still_six_pos C l u (by decide) a, still_six_pos C l u (by decide) b',
    mul_zero, mul_zero, sub_zero, map_zero]

/-- Subspace of `↥(raw A)` spanned by ALL pure fourth-order vertical variations
`p ∘ vertical l u 2` (`l : Fin q`, `Integral u`). -/
def pure4 (A : Adapter p ν) : Submodule K ↥(raw A) :=
  Submodule.span K {v : ↥(raw A) | ∃ (l : Fin q) (u : Fin n → Pol n q),
    Integral u ∧ v.val = p ∘ vertical l u 2}

/-- `pure4 A` is contained in `ker (acts C)` for EVERY board `C`. -/
theorem pure4_le_ker_acts (C : Board A ξ d) :
    pure4 A ≤ LinearMap.ker (acts C) := by
  rw [pure4, Submodule.span_le]
  rintro v ⟨l, u, hu, hv⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  change reads C v.val = 0
  rw [hv]
  exact reads_vertical_two_zero C l u hu

/-- Fourth-order block image attainable strictly inside `pure4 A`. -/
def attainablePure4 (B : Board A ξ d) (k : Bool) (r : K) : Submodule K (Block K) :=
  (pure4 A).map ((readT B k r).comp (raw A).subtype)

lemma from_integral_pure4 (B : Board A ξ d) (hn : 9 ≤ n) (k : Bool) (r : K) (m : H)
    (w : Vec n K) (hw : Integral w) :
    quad (member B k r) w • dyad m (projection B.F (member B k r) w) ∈
      attainablePure4 B k r := by
  choose z hz using hw
  let u := fun j => (z j : Pol n q)
  have he : p ∘ u = w := by ext j; simp [u, hz]
  have hi : Integral u := fun j => ⟨z j, rfl⟩
  have hmem : (⟨p ∘ B.V m u 2, raw_fourth _ _ (by omega)⟩ : ↥(raw A)) ∈ pure4 A :=
    Submodule.subset_span ⟨A.index (B.P.axis m), u, hi, rfl⟩
  have hh : p A.scale • (quad (member B k r) w • dyad m (projection B.F (member B k r) w))
      ∈ attainablePure4 B k r := by
    refine ⟨⟨p ∘ B.V m u 2, raw_fourth _ _ (by omega)⟩, hmem, ?_⟩
    change readT B k r (p ∘ B.V m u 2) = _
    funext i j
    rw [fourth_dyad B k r m u hi, he, mul_assoc]
    rfl
  have ht := (attainablePure4 B k r).smul_mem (p A.scale)⁻¹ hh
  rwa [inv_smul_smul₀ A.unit] at ht

lemma have_dyad_pure4 (B : Board A ξ d) (k : Bool) (r : K) (m : H)
    (h : Room A.mat ξ b c t loss) (hn : loss + 8 ≤ n) (hn9 : 9 ≤ n) (v : H → K) :
    dyad m v ∈ attainablePure4 B k r := by
  obtain ⟨w, rfl⟩ := project_of_room B.F (member_room_of_room B k r h) hn v
  have hb : member B k r ≠ 0 := fun he => pivot B k r (congrFun he _)
  exact remove_quad m B.F h.ne hb _ (from_integral_pure4 B hn9 k r m) w

/-- Every traceless fourth-order block `T` is realized by some `v ∈ pure4 A`. -/
theorem image_eq_pure4_of_room (B : Board A ξ d) (k : Bool) (r : K)
    (h : Room A.mat ξ b c t loss) (hn : loss + 8 ≤ n) (hn9 : 9 ≤ n)
    {T : Block K} (ht : traceless T) :
    ∃ v ∈ pure4 A, readT B k r v.val = T := by
  obtain ⟨v, hv, hT⟩ :=
    generate (attainablePure4 B k r) (fun m => have_dyad_pure4 B k r m h hn hn9) ht
  exact ⟨v, hv, hT⟩

end Pure4

/-! ### 2. Board Exclusion from Quotient-2 `Rich` and `O|_{pure4} = 0` -/

section BoardExclusion4r4

variable {n q loss d : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {b c : Sym n K} {t : SymSlot n} {A : Adapter p ν}

/-- If a board `C` satisfies `finrank (range O ⧸ L₀) ≤ 2` AND `O` vanishes identically on
`pure4 A` (`(pure4 A).map O.rangeRestrict = ⊥`), then no Poisson-closed prime `J` through `(p, ξ)`
can contain all adapted minors. -/
theorem exclude_of_quot2_and_pure4_zero [IsAlgClosed K]
    (C : Board A ξ d) (h : Room A.mat ξ b c t loss) (hn : loss + 8 ≤ n) (hn9 : 9 ≤ n)
    (O : ↥(raw A) →ₗ[K] (Fin n → K))
    (ho : ∀ u : ↥(raw A), O u = 0 → ∃ δ : Derivation ℚ K K,
      (∀ i, δ (ξ i) = 0) ∧
      (∀ f ∈ samples (brackets C), δ (p f) = u.val f) ∧
      (∀ a : Quadratic.I, ∀ f ∈ samples (nest C a), δ (p f) = u.val f))
    (hquot : finrank K (↥(range O) ⧸ (LinearMap.ker (acts C)).map O.rangeRestrict) ≤ 2)
    (hpure4 : ∀ v ∈ pure4 A, O v = 0)
    {J : Ideal (RingS n q)} (hp : J.IsPrime) (hl : J ≤ RingHom.ker (eval₂Hom p ξ))
    (hj : Quadratic.Closed (horizontal q) J)
    (hs : ∀ s, (A.bundle.submatrix s _root_.id).det ∈ J) : False := by
  classical
  let P := O.rangeRestrict
  let L₀ : Submodule K ↥(range O) := (LinearMap.ker (acts C)).map P
  have hquot' : finrank K (↥(range O) ⧸ L₀) ≤ 2 := hquot
  -- Step A: Any 3 proposals in `raw A` admit a nonzero combination with `O u = 0` and same `reads C`
  have three_evolve (k : Bool) (u₁ u₂ u₃ : ↥(raw A)) :
      ∃ (x y z : K) (δ : Derivation ℚ K K), (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
        Evolves (info C k) δ (x • readData C k u₁.val + y • readData C k u₂.val + z • readData C k u₃.val) := by
    let φ : (Fin 3 → K) →ₗ[K] (↥(range O) ⧸ L₀) :=
      L₀.mkQ.comp (Fintype.linearCombination K ![P u₁, P u₂, P u₃])
    have hni : ¬ Function.Injective φ := by
      intro hinj
      have hr : finrank K (range φ) ≤ finrank K (↥(range O) ⧸ L₀) := Submodule.finrank_le (range φ)
      rw [finrank_range_of_inj hinj, finrank_pi, Fintype.card_fin] at hr
      omega
    rw [injective_iff_map_eq_zero] at hni
    push Not at hni
    obtain ⟨v, hv, hvne⟩ := hni
    have hmem : v 0 • P u₁ + v 1 • P u₂ + v 2 • P u₃ ∈ L₀ := by
      rw [← Submodule.Quotient.mk_eq_zero]
      simpa [φ, Fintype.linearCombination_apply, Fin.sum_univ_three] using hv
    obtain ⟨v₀, hv₀, hPv₀⟩ := hmem
    let u : ↥(raw A) := v 0 • u₁ + v 1 • u₂ + v 2 • u₃ - v₀
    have hPu : P u = 0 := by
      simp only [u, map_sub, map_add, map_smul, hPv₀, sub_self]
    have hOu : O u = 0 := congrArg Subtype.val hPu
    obtain ⟨δ, hξ, hbr, _⟩ := ho u hOu
    have hv0_data : readData C k v₀.val = 0 := by
      have hv0_reads : reads C v₀.val = 0 := LinearMap.mem_ker.mp hv₀
      change extract k (reads C v₀.val) = 0
      rw [hv0_reads]; rfl
    have hdata : readData C k u.val =
        v 0 • readData C k u₁.val + v 1 • readData C k u₂.val + v 2 • readData C k u₃.val := by
      simp only [u, Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul,
        map_sub, map_add, map_smul, hv0_data, sub_zero]
    have he (i j) : δ (C.omegaForm i j) = reads C u.val i j :=
      atSymbol_field (F := brackets C) (v := u.val) δ hξ hbr i j
    have hev : Evolves (info C k) δ (readData C k u.val) := by
      rw [← extract_info]
      exact ⟨fun _ => he _ _, fun _ _ => he _ _, fun _ => he _ _⟩
    rw [hdata] at hev
    refine ⟨v 0, v 1, v 2, δ, ?_, hev⟩
    by_contra! hz
    exact hvne (by funext i; fin_cases i <;> simp [hz])
  -- Step B: `Rich (info C k)` for both `k : Bool`
  have hrich (k : Bool) : Rich (info C k) := by
    intro P₁ P₂ P₃
    obtain ⟨u₁, hu₁, hP₁⟩ := raw_data_of_room C k h hn P₁
    obtain ⟨u₂, hu₂, hP₂⟩ := raw_data_of_room C k h hn P₂
    obtain ⟨u₃, hu₃, hP₃⟩ := raw_data_of_room C k h hn P₃
    obtain ⟨x, y, z, δ, hxyz, hev⟩ := three_evolve k ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ⟨u₃, hu₃⟩
    rw [hP₁, hP₂, hP₃] at hev
    exact ⟨x, y, z, δ, hxyz, hev⟩
  -- Step C: Extract `Mixed.Direction` from `J`
  obtain ⟨E, hE, w, hw, _⟩ := fraction_at J hp
  have : CharZero E := (RingHom.charZero_iff
    (w.comp (algebraMap ℚ (RingS n q))).injective).mp inferInstance
  have ht : SingularTests A.bundle w := fun s => by rw [← RingHom.mem_ker, hw]; exact hs s
  have hn' : w C.Z.det ≠ 0 := fun he => C.determinant (hl (by rw [← hw]; exact he))
  obtain ⟨x0, y0, hu, he⟩ := C.reduce w hn' ht
  have hm (i j) : w (column C false i) * w (column C true j) =
      w (column C false j) * w (column C true i) := by
    unfold Mixed.column
    rcases hu with ha | hb
    · apply mul_left_cancel₀ ha
      linear_combination w (C.out j true) * he i - w (C.out i true) * he j
    · apply mul_left_cancel₀ hb
      linear_combination w (C.out i false) * he j - w (C.out j false) * he i
  have hv : ∃ i, w (column C false i) ≠ 0 ∨ w (column C true i) ≠ 0 := by
    by_contra! hh
    have hz (j) : column C false j ∈ J := by rw [← hw]; exact (hh j).1
    have hu' (j) : column C true j ∈ J := by rw [← hw]; exact (hh j).2
    have h1 : (info C false).1 = 0 := by
      funext i; exact hl (hj _ (hz (nxt i)) _ (hz (prv i)))
    have h2 : (info C false).2.1 = 0 := by
      funext i j; exact hl (hj _ (hz i) _ (hu' j))
    have h3 : (info C false).2.2 = 0 := by
      funext i; exact hl (hj _ (hu' (nxt i)) _ (hu' (prv i)))
    have hq0 : ∀ i, quadLine (info C false) 0 i = 0 := fun i => by simp [quadLine, h1]
    obtain ⟨i, hi⟩ := (hrich false).simple hq0
    exact hi (by simp [Mixed.slope, h2, axial])
  rw [← hw] at hj hl
  have kill_dir (k : Bool) {u : E} {r : K}
      (hd : Mixed.Direction (eval₂Hom p ξ) w (column C k) (column C (!k)) u r) : False := by
    have hcol_zero (b' : Bool) (i : H) : eval₂Hom p ξ (column C b' i) = 0 := by
      rw [← Mixed.view]; exact C.zero_six _
    obtain ⟨D_ham, hEv⟩ := Mixed.hamilton hd hj (hcol_zero k) (hcol_zero (!k))
    by_cases hmov : ∃ i, atAxis (eval₂Hom p ξ) r
        (axis (poisson (horizontal q)) (column C k) (column C (!k))) i ≠ 0
    · have hcont := Mixed.continuum hd hEv (hcol_zero (!k)) hmov
      apply (hrich k).nonzero
      intro y
      have hy := hcont y
      rw [read_axis anti, test_axis anti] at hy
      exact hy
    · push Not at hmov
      have hz : ∀ i, quadLine (info C k) r i = 0 := fun i => by
        have h1 := hmov i
        rw [read_axis anti] at h1
        exact h1
      -- 1. Depth-4 stationary witness
      obtain ⟨v0, hv0_ne, hv0_hid⟩ := stationary_witness4 hd hEv hmov
      -- 2. Full B-steering -> algebraic independence of `blockB C k r`
      obtain ⟨i₀, hi₀⟩ := (hrich k).simple hz
      have hsteer : ∀ N : Block K, ∃ δ : Derivation ℚ K K, ∀ i j, δ (blockB C k r i j) = N i j := by
        intro N
        obtain ⟨u₁, hu₁, he₁⟩ := raw_data_of_room C k h hn (adjust r N)
        obtain ⟨u₂, hu₂, he₂⟩ := raw_data_of_room C k h hn (spike (nxt i₀))
        obtain ⟨u₃, hu₃, he₃⟩ := raw_data_of_room C k h hn (spike (prv i₀))
        obtain ⟨x, y, z, δ, hxyz, hev⟩ := three_evolve k ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ⟨u₃, hu₃⟩
        rw [he₁, he₂, he₃] at hev
        obtain ⟨hx, rfl, rfl, hr0⟩ := exhaust hi₀ hz (adjust_zero r N) hxyz hev
        simp only [zero_smul, add_zero] at hev
        have hev' : Evolves (info C k) (x⁻¹ • δ) (adjust r N) := by
          simpa only [inv_smul_smul₀ hx] using hev.scale x⁻¹
        refine ⟨x⁻¹ • δ, cross_change anti hev' (by simp [hr0]) (fun _ => rfl)⟩
      have halg := algIndep_of_first_steer hsteer
      -- 3. Unconstrained pure 4th-order steering along `Cs5 0` (`O v = 0`)
      obtain ⟨v4, hv4_mem, hv4_T⟩ := image_eq_pure4_of_room C k r h hn hn9 (Cs5_traceless 0)
      have hOv4 : O v4 = 0 := hpure4 v4 hv4_mem
      have hreads_v4 : reads C v4.val = 0 :=
        LinearMap.mem_ker.mp (pure4_le_ker_acts C hv4_mem)
      obtain ⟨d4, hd4_ξ, hd4_br, hd4_nest⟩ := ho v4 hOv4
      have hd4_ev : Evolves (info C k) d4 0 := by
        have he' (i j) : d4 (C.omegaForm i j) = reads C v4.val i j :=
          atSymbol_field (F := brackets C) (v := v4.val) d4 hd4_ξ hd4_br i j
        have hdata0 : readData C k v4.val = 0 := by
          change extract k (reads C v4.val) = 0
          rw [hreads_v4]; rfl
        rw [← hdata0, ← extract_info]
        exact ⟨fun _ => he' _ _, fun _ _ => he' _ _, fun _ => he' _ _⟩
      have hd4_r : d4 r = 0 := by
        have hreq := root_eq hd4_ev hz i₀
        have hq0 : quadLine (0 : Data K) r i₀ = 0 := by simp [quadLine, axial]
        rw [hq0, zero_add] at hreq
        exact (mul_eq_zero.mp hreq).resolve_right hi₀
      have hd4_B (i j : H) : d4 (blockB C k r i j) = 0 :=
        cross_change anti hd4_ev hd4_r (fun _ => rfl) i j
      let c5 : Fin 5 → K := ![1, 0, 0, 0, 0]
      have hd4_T (i j : H) : d4 (blockT C k r i j) = ∑ m : Fin 5, c5 m * castBlock (Cs5 m) i j := by
        have hrate := Coupled.rateT C k r d4 hd4_r (fun a b' c' =>
          atSymbol_field (F := nest C a) (v := v4.val) d4 hd4_ξ (hd4_nest a) b' c') i j
        rw [hrate, hv4_T]
        simp [c5, Fin.sum_univ_five]
      -- 4. Double valuation specialization contradiction
      exact contradiction_of_algIndep_and_steer5 halg hd4_B hd4_T
        ⟨0, by simp [c5]⟩ hv0_ne hv0_hid
  rcases orient hl hm hv with ⟨u, r, hd⟩ | ⟨u, r, hd⟩
  · exact kill_dir false hd
  · exact kill_dir true hd

end BoardExclusion4r4

/-! ### 3. Unconditional Moving-Prime Exclusion and `Case42` Across All of `InReorder4r4Region` -/

section Main4r4

/-- No non-invariant (moving) prime obstructing item 42 exists anywhere in `InReorder4r4Region`
with `2 * (q - slots n + 2) + 2 ≤ n` (in particular `12 → 80`, `16 → 139`, `19 → 194`,
`20 → 214`, `21 → 236`, `22 → 258`, ...). -/
theorem no_displacement_4r4 {n q : ℕ} {P : Ideal (Pol n q)}
    (hreg : InReorder4r4Region n q) (hhigh : 2 * (q - slots n + 2) + 2 ≤ n)
    (hp : P.IsPrime) (hb : I n q ≤ P) (ht : ¬Ambient.Tests P) (hi : ¬Invariant P) : False := by
  classical
  obtain ⟨hn, hq2, h4, h3⟩ := hreg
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
  have hloss_peel : loss ≤ 2 * (m - 3) + 2 := by unfold loss m; omega
  have hloss_n : loss + 8 ≤ n := by unfold loss m; omega
  obtain ⟨d, row, a, D, hD, hcol⟩ := Reorder.boards ha hloss_n (show m ≤ q - slots n + 2 from le_rfl)
  let F (e : Cut ↪ Fin m) : Finset (Pol n q) :=
    samples (brackets (D e)) ∪ Finset.univ.biUnion (fun idx => samples (nest (D e) idx))
  let g (j : Σ e : Cut ↪ Fin m, ↥(F e)) : Pol n q := j.2.val
  obtain ⟨O, hO, ho⟩ := ha.control (by omega) hf g
  -- If any triple can move its 6×6 pencil, `Pencil.eliminate` immediately gives `False`
  by_cases hmove : ∃ e : Cut ↪ Fin m, CanMove (D e).omegaForm
  · obtain ⟨e, hce⟩ := hmove
    have hQp := Slice.prime (horizontal q) hQ.1.1
    have hmin := (D e).minors hQp hl (fun G hG => hG.vanishes system commute hQ)
    exact Pencil.eliminate hQp hl (fun _ hF _ hG => Vanishes.bracket hF hG hQ.1.1 commute)
      hmin (D e).zero_six hce
  push Not at hmove
  let Pr := O.rangeRestrict
  let S (i : Fin m) : Submodule K ↥(range O) := (localRow A z row (a i)).map Pr
  let L (e : Cut ↪ Fin m) : Submodule K ↥(range O) := (LinearMap.ker (acts (D e))).map Pr
  let M₄ : Submodule K ↥(range O) := (pure4 A).map Pr
  have hM4_le (e : Cut ↪ Fin m) : M₄ ≤ L e :=
    Submodule.map_mono (pure4_le_ker_acts (D e))
  have move_L (e f : Cut ↪ Fin m) (he : ∀ i, ∃ j, f i = e j) : L e ≤ L f := by
    apply Submodule.map_mono
    apply Reorder.kernel_mono _ _ (hcol _ _)
    intro l
    obtain ⟨t', ht'⟩ := he l
    exact ⟨t', by rw [(hD f).2, (hD e).2, Function.Embedding.trans_apply,
      Function.Embedding.trans_apply, ht']⟩
  have triple (i j k : Fin m) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      let T := L (Overlap.labels i j k hij hik hjk)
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
  -- Build `Obstructed S M₄` (and `Obstructed S ⊥`)
  have hhM4 : Obstructed S M₄ := by
    intro i j k hij hik hjk
    obtain ⟨ho', hp', hs'⟩ := triple i j k hij hik hjk
    refine ⟨_, hM4_le _, ho', hp', ?_, ?_, hs'⟩
    · apply (triple j i k hij.symm hjk hik).2.1.shrink
      apply move_L
      intro l
      fin_cases l
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
      exact ⟨2, rfl⟩
    · apply (triple k i j hik.symm hjk.symm hij).2.1.shrink
      apply move_L
      intro l
      fin_cases l
      · exact ⟨2, rfl⟩
      · exact ⟨0, rfl⟩
      exact ⟨1, rfl⟩
  -- `Obstructed.size` forces `finrank K M₄ = 0`, hence `O v = 0` on all of `pure4 A`!
  have hM4_size := hhM4.size (by unfold m; omega)
  have hM4_zero : finrank K ↥M₄ = 0 := by unfold loss m at hM4_size hO; omega
  have hM4_bot : M₄ = ⊥ := Submodule.finrank_eq_zero.mp hM4_zero
  have hpure4_zero : ∀ v ∈ pure4 A, O v = 0 := by
    intro v hv
    have hmem : Pr v ∈ M₄ := ⟨v, hv, rfl⟩
    rw [hM4_bot, Submodule.mem_bot] at hmem
    exact congrArg Subtype.val hmem
  -- Peel `m - 3` rows out of `Obstructed S M₄` (with `finrank M₄ = 0`) to get quotient ≤ 2
  obtain ⟨e, D', huni, hrank⟩ := peel_obstructed hhM4 (by unfold m; omega)
  rw [hM4_zero, zero_add] at hrank
  have hij : e 0 ≠ e 1 := e.injective.ne (by decide)
  have hik : e 0 ≠ e 2 := e.injective.ne (by decide)
  have hjk : e 1 ≠ e 2 := e.injective.ne (by decide)
  have he_eq : Overlap.labels (e 0) (e 1) (e 2) hij hik hjk = e := by
    ext l; fin_cases l <;> rfl
  obtain ⟨hout, hsep, _⟩ := triple (e 0) (e 1) (e 2) hij hik hjk
  rw [he_eq] at hout hsep
  have hD_le : D' ≤ L e := huni (L e) (hM4_le e) fun t' ht' =>
    hout t' (ht' 0).symm (ht' 1).symm (ht' 2).symm
  have hL_lb : 2 * (m - 3) ≤ finrank K ↥(L e) := hrank.trans (Submodule.finrank_mono hD_le)
  have hL_budget : finrank K ↥(L e) + 2 ≤ finrank K ↥(range O) := hsep.budget
  have hq_add := Submodule.finrank_quotient_add_finrank (L e)
  have hquot : finrank K (↥(range O) ⧸ L e) ≤ 2 := by omega
  -- Apply `exclude_of_quot2_and_pure4_zero` to `D e`
  refine exclude_of_quot2_and_pure4_zero (D e) ha hloss_n (by omega) O
    (fun u hu' => ?_) hquot hpure4_zero (Slice.prime _ hQ.1.1) hl
    (fun _ hF _ hG => Vanishes.bracket hF hG hQ.1.1 commute)
    (fun s => by rw [A.sub]; exact minor_vanishes system hQ _ _ (A.normal_c s))
  obtain ⟨δ, hξ, hδ⟩ := ho u hu'
  refine ⟨δ, hξ, fun f hm => hδ ⟨e, ⟨f, Finset.mem_union_left _ hm⟩⟩,
    fun idx f hm => hδ ⟨e, ⟨f, Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ _, hm⟩)⟩⟩⟩

/-- **Unconditional `Case42` across the ENTIRE `InReorder4r4Region`**
(`10 ≤ n`, `slots n + 2 ≤ q`, `n ≤ 4(q - slots n) + 4`, `n < 3(q - slots n + 3)`),
closing `12 → 80`, `16 → 139`, `19 → 194`, `20 → 214`, `21 → 236`, `22 → 258`, ... -/
theorem case42_4r4 : ∀ n q : ℕ, InReorder4r4Region n q → Curved.Case42 n q := by
  intro n q hreg
  obtain ⟨hn, hq2, h4, h3⟩ := hreg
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
  exact no_displacement_4r4 ⟨hn, hq2, h4, h3⟩ (by omega) hp hI ht (fun hi =>
    no_persistent_reorder_4r4 n q ⟨hn, hq2, h4, h3⟩
      (Coisotropic.persistent (by omega) hq hu hp hb hi))

/-- **Unconditional `NonlinearCase42` across the ENTIRE `InReorder4r4Region`**. -/
theorem nonlinear_case42_4r4 : ∀ n q : ℕ, InReorder4r4Region n q → NonlinearCase42 n q :=
  fun n q hreg => case42_nonlinear (case42_4r4 n q hreg)

/-- **Gromov 42 at `20 → 214`** (`r = 4, loss = 8`, unconditional). -/
theorem case42_20_214 : Curved.Case42 20 214 :=
  case42_4r4 20 214 ⟨by decide, by decide, by decide, by decide⟩

/-- **Curved smooth local openness and parametric lifting at `20 → 214`**. -/
theorem nonlinear_case42_20_214 : NonlinearCase42 20 214 :=
  case42_nonlinear case42_20_214

/-- **Compact curved smooth openness and parametric lifting at `20 → 214`**. -/
theorem nonlinear_case42_20_214_compact
    (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
    [Nonempty M] [CompactSpace M] [Nonempty N]
    [T2Space M] [T2Space N]
    [SecondCountableTopology M] [SecondCountableTopology N]
    [ChartedSpace (R 20) M] [ChartedSpace (R 214) N]
    [IsManifold 𝓘(ℝ, R 20) ∞ M] [IsManifold 𝓘(ℝ, R 214) ∞ N]
    {h : Tensors 214 N} (hh : Curved.PseudoMetric h) :
    ∃ U₀ : Set (M → N),
      Curved.Generic 20 214 U₀ ∧ Curved.Inverts 20 h U₀ ∧
      CurvedLocallyOpen 20 214 h U₀ ∧ CurvedLifts 20 214 h U₀ :=
  case42_nonlinear_compact case42_20_214 M N hh

/-- **Gromov 42 at `19 → 194`** (`r = 4, loss = 7`, unconditional). -/
theorem case42_19_194 : Curved.Case42 19 194 :=
  case42_4r4 19 194 ⟨by decide, by decide, by decide, by decide⟩

/-- **Curved smooth local openness and parametric lifting at `19 → 194`**. -/
theorem nonlinear_case42_19_194 : NonlinearCase42 19 194 :=
  case42_nonlinear case42_19_194

end Main4r4

end Gromov.CurvedNonlinear.Frontier
end
