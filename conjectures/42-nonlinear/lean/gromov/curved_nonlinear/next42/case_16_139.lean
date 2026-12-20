module

public import gromov.curved_nonlinear.next42.reorder_persistent
public import gromov.curved_nonlinear.next42.hidden4_cert
public import gromov.curved.coupled.span
public import gromov.curved.coupled.limit
public import gromov.curved.mixed.range
public import gromov.curved.mixed.cross
public import gromov.curved.mixed.moving
public import gromov.curved.reorder.range
public import gromov.curved_nonlinear.cases_result

@[expose] public section

/-! # Unconditional Gromov 42 Beyond the Loss-4 Boundary (`16 → 139` & `InReorder4r4Loss6Region`)

Closes `Gromov.Curved.Case42 16 139` and `NonlinearCase42 16 139` (and the entire
`InReorder4r4Loss6Region`, unifying `12 → 80` and `16 → 139`) via:
1. **General-loss prescribing (`loss + 8 ≤ n`)**: lifts `raw_data`, `project`, and
   `image_eq_pure` (realizing every traceless fourth-order block `T` by a variation `v ∈ raw A`
   with `reads B v = 0`, hence inside `ker (acts B)`) to arbitrary `Room ... loss` with
   `loss + 8 ≤ n`.
2. **`Reorder` peeling (`peel_obstructed`)**: peeling `m - 3` rows from `Obstructed S ⊥` on
   `m = q - slots n + 2` rows yields a triple `e : Cut ↪ Fin m` (`C₀ = D e`) whose kernel
   subspace `L₀ = (ker (acts C₀)).map P ≤ W = range O` satisfies BOTH
   `finrank (W ⧸ L₀) ≤ 2` (since `loss ≤ 2(m - 3) + 2`) and `finrank L₀ ≤ 4` (since
   `finrank L₀ + 2 ≤ finrank W ≤ loss ≤ 6`).
3. **Quotient-2 `Rich` & full `B`-steering (`first_steer_all`)**: `finrank (W ⧸ L₀) ≤ 2`
   gives `Mixed.Rich (info C₀ k)` (killing every varying-ratio prime via `Mixed.Rich.nonzero`)
   and arbitrary `B`-steering `∀ N, ∃ δ, ∀ i j, δ (blockB C₀ k r i j) = N i j` at every
   stationary root, proving algebraic independence of the 9 entries of `blockB C₀ k r` over `ℚ`.
4. **Pure fourth-order 5D steering + double valuation specialization**: `finrank L₀ ≤ 4`
   yields a derivation `d` fixing `blockB C₀ k r` and steering `blockT C₀ k r` along a nonzero
   combination of `Cs5 = [H02, H12, E01, E02, E20]`. Pole valuation descent (`V`) preserves
   `Hidden4` and algebraic independence of `Bbar`; Krull valuation specialization
   (`Conormal.dominate`) specializes `Bbar → B1bZ`, contradicting `hidden4_B1b_Cs5_zero`. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Gromov.Targets Gromov.Jets Gromov.Curved Gromov.Curved.Conormal Gromov.CurvedNonlinear
open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module MvPolynomial
open Overlap Reorder Many Mixed Coupled IsLocalRing
open Pencil (raw reads brackets atSymbol_field samples CanMove plane linear_plane Red pole red_scale)
open Gromov.CurvedNonlinear.Next42.Hidden4Cert

namespace Gromov.CurvedNonlinear.Next42

/-! ### 1. General-Loss Third- and Pure Fourth-Order Prescribing (`loss + 8 ≤ n`) -/

section PrescribeRoom

variable {n q loss : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)

theorem five_of_room (F : Frame M ξ) (h : Room M ξ b c t loss) (hn : loss + 8 ≤ n) :
    5 ≤ finrank K (F.space b c) := by
  have hi := Many.independent_six F h hn
  change 5 ≤ finrank K (range (Fintype.linearCombination K (F.gradients b c)))
  rw [finrank_range_of_inj hi, finrank_pi, Fintype.card_fin]
  decide

theorem steer_of_room (h : Room A.mat ξ b c t loss) (hn : loss + 8 ≤ n)
    {G : Form K} (hs : skew G) : G ∈ Pencil.space B := by
  by_contra ht
  obtain ⟨L, hL, hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ht inferInstance
  let w (a : Quadratic.I) : Vec n K := ∑ j, weights L a j • B.v j
  have hh (i : Cut) : w (fstCol i) = 0 ∧ w (sndCol i) = 0 := by
    apply (Many.change_basis B h).no_relation (by omega) (by omega)
    intro u
    have hu : L (B.target i u.val) ∈ (Pencil.space B).map L :=
      ⟨_, Pencil.realize_target B (by omega) i u, rfl⟩
    rw [hz, Submodule.mem_bot, Board.target, map_add, map_smul, map_smul, read_pulse, read_pulse] at hu
    exact hu
  apply hL
  apply weights_zero (skew_zero B.v (five_of_room B.F (Many.change_basis B h) hn) (weights_skew L) ?_) hs
  intro i
  obtain ⟨a, rfl | rfl⟩ := columns i
  · exact (hh a).1
  · exact (hh a).2

theorem raw_data_of_room (k : Bool) (h : Room A.mat ξ b c t loss) (hn : loss + 8 ≤ n) (U : Data K) :
    ∃ v ∈ raw A, readData B k v = U := by
  obtain ⟨v, hv, he⟩ := steer_of_room B h hn (pack_skew k U)
  exact ⟨v, hv, (congrArg (extract k) he).trans (extract_pack k U)⟩

lemma one_absorb_of_room (F : Frame M ξ) (h : Room M ξ b c t loss) {a : H → K}
    (he : Adapter.contract (F.combine a) b = 0)
    {y z : Sym n K} (hmv : Pencil.ShiftPair M ξ b c y z) :
    Adapter.contract (F.combine a) y ∈ range (singleSpace F b c a) := by
  obtain ⟨δ, hi, hs, ⟨u, v, hy⟩, _⟩ := hmv
  have hh := F.unchanged h.ne δ hi hs
  have hm := congrArg (fun u => δ ∘ u) he
  rw [show δ ∘ (0 : Vec n K) = 0 by ext; simp, deriv_vary, F.rate_comb δ hh] at hm
  have hp := congrArg (Adapter.contract (F.combine a)) hy
  rw [show (fun i => -δ (b i)) = -(δ ∘ b) from rfl, map_add, map_smul, map_smul,
    map_sub, map_neg, he, smul_zero, zero_add] at hp
  refine ⟨(δ ∘ a, -v), ?_⟩
  change Adapter.vary b (Fintype.linearCombination K F.u (δ ∘ a)) +
    -v • Adapter.contract (F.combine a) c = _
  rw [Fintype.linearCombination_apply, neg_smul, hp]
  change Adapter.contract (F.combine (δ ∘ a)) b + _ = _
  rw [eq_neg_of_add_eq_zero_left hm]
  abel

theorem single_independent_of_room (F : Frame M ξ) (h : Room M ξ b c t loss) (hn : loss + 8 ≤ n)
    {a : H → K} (he : Adapter.contract (F.combine a) b = 0) : a = 0 := by
  by_contra ha
  obtain ⟨u, hu, hu'⟩ := Many.independent F h (by omega) ha
  have hk : finrank K (LinearMap.ker (Adapter.scalar ξ)) ≤
      finrank K (range (singleSpace F b c a)) + loss := by
    let g := (Adapter.contract (F.combine a)).domRestrict (Source ξ)
    have hg : LinearMap.ker (Adapter.scalar ξ) ≤ range g := fun w hw => move_ortho hu hu' hw
    apply (Submodule.finrank_mono hg).trans
    apply h.motion g _ 1 0
    intro y hm
    simpa only [g, one_smul, zero_smul, LinearMap.domRestrict_apply] using one_absorb_of_room F h he hm
  have hr := (Adapter.scalar ξ).finrank_range_add_finrank_ker
  have hu := (range (Adapter.scalar ξ)).finrank_le
  rw [finrank_self] at hu
  rw [finrank_pi, Fintype.card_fin] at hr
  have hc := hk.trans (Nat.add_le_add_right (singleSpace F b c a).finrank_range_le _)
  rw [finrank_prod, finrank_pi, Fintype.card_fin, finrank_self] at hc
  omega

lemma project_of_room (F : Frame M ξ) (h : Room M ξ b c t loss) (hn : loss + 8 ≤ n) :
    Function.Surjective (projection F b) := by
  by_contra hs
  unfold Function.Surjective at hs
  push Not at hs
  obtain ⟨v, hv⟩ := hs
  obtain ⟨L, hl, hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (show v ∉ range (projection F b) from fun ⟨x, hx⟩ => hv x hx) inferInstance
  let a := fun i : H => L (unitRows K i)
  have he (x : H → K) : L x = ∑ i, x i * a i := by
    have hh : ∑ i, x i • unitRows K i = x := by
      ext j; simp [unitRows, Finset.sum_apply, Pi.single_apply, mul_ite]
    conv_lhs => rw [← hh, map_sum]
    simp [a]
  have ha : a = 0 := by
    apply single_independent_of_room F h hn
    apply dotProduct_eq_zero
    intro x
    have hx : L (projection F b x) ∈ (range (projection F b)).map L := ⟨_, ⟨x, rfl⟩, rfl⟩
    rw [hz, Submodule.mem_bot, he] at hx
    change Adapter.vary b (F.combine a) ⬝ᵥ x = 0
    simp only [Frame.combine, map_sum, map_smul, sum_dotProduct, smul_dotProduct, smul_eq_mul]
    simpa only [projection, LinearMap.pi_apply, Adapter.scalar, LinearMap.coe_mk, AddHom.coe_mk,
      mul_comm] using hx
  exact hl (by simp [he, ha])

theorem member_room_of_room (k : Bool) (r : K) (h : Room A.mat ξ b c t loss) :
    Room A.mat ξ (member B k r) (B.vec (!k)) (B.tag k) loss := by
  have hc : B.vec (!k) (B.tag k) = 0 := by cases k <;> simp [B.tags]
  have hl : B.vec (!k) ≠ 0 := by
    intro he
    have hu := B.tags (!k) (!k)
    rw [he, Pi.zero_apply, ite_eq_left rfl] at hu
    exact B.determinant hu.symm
  exact ⟨⟨by simp [member, mulVec_sub, mulVec_smul, B.normal], B.normal _,
    by simp [member, B.kills], pivot B k r, hc, hl, .inl (B.kills _)⟩,
    B.kills _, h.ne, h.sizes, h.fixed⟩

/-- Pure fourth-order attainable image: variations in `raw A` that annihilate ALL 6×6 third-order
brackets `reads B v = 0` (hence belong directly to `ker (acts B)`). -/
def attainablePure (k : Bool) (r : K) : Submodule K (Block K) :=
  (raw A ⊓ LinearMap.ker (reads B)).map (readT B k r)

lemma from_integral_pure (k : Bool) (r : K) (m : H) (hn : 9 ≤ n) (w : Vec n K) (hw : Integral w) :
    quad (member B k r) w • dyad m (projection B.F (member B k r) w) ∈ attainablePure B k r := by
  choose z hz using hw
  let u := fun j => (z j : Pol n q)
  have he : p ∘ u = w := by ext j; simp [u, hz]
  have hi : Integral u := fun j => ⟨z j, rfl⟩
  have hh : p A.scale • (quad (member B k r) w • dyad m (projection B.F (member B k r) w))
      ∈ attainablePure B k r := by
    refine ⟨p ∘ B.V m u 2, ⟨raw_fourth _ _ (by omega), fourth_zero B m u hi⟩, ?_⟩
    funext i j
    rw [fourth_dyad B k r m u hi, he, mul_assoc]
    rfl
  have ht := (attainablePure B k r).smul_mem (p A.scale)⁻¹ hh
  rwa [inv_smul_smul₀ A.unit] at ht

theorem have_dyad_pure (k : Bool) (r : K) (m : H) (h : Room A.mat ξ b c t loss)
    (hn : loss + 8 ≤ n) (hn9 : 9 ≤ n) (v : H → K) :
    dyad m v ∈ attainablePure B k r := by
  obtain ⟨w, rfl⟩ := project_of_room B.F (member_room_of_room B k r h) hn v
  have hb : member B k r ≠ 0 := fun he => pivot B k r (congrFun he _)
  exact remove_quad m B.F h.ne hb _ (from_integral_pure B k r m hn9) w

/-- Every traceless fourth-order block `T` is realized by some `v ∈ raw A` with `reads B v = 0`. -/
theorem image_eq_pure_of_room (k : Bool) (r : K) (h : Room A.mat ξ b c t loss)
    (hn : loss + 8 ≤ n) (hn9 : 9 ≤ n) {T : Block K} (ht : traceless T) :
    ∃ v ∈ raw A, reads B v = 0 ∧ readT B k r v = T := by
  obtain ⟨v, ⟨hv, hker⟩, hT⟩ :=
    generate (attainablePure B k r) (fun m => have_dyad_pure B k r m h hn hn9) ht
  exact ⟨v, hv, LinearMap.mem_ker.mp hker, hT⟩

end PrescribeRoom

/-! ### 2. `Reorder` Peeling Lemma -/

section Peeling

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] [Module.Finite K W]

/-- Peeling `m - 3` rows out of `Reorder.Obstructed S D` produces a triple `e : Cut ↪ Fin m`
and a subspace `D'` generated by `D` and the `m - 3` peeled rows `S t` (`t ∉ range e`) with
`finrank D + 2 * (m - 3) ≤ finrank D'`. -/
lemma peel_obstructed {m : ℕ} {S : Fin m → Submodule K W} {D : Submodule K W}
    (h : Obstructed S D) (hm : 3 ≤ m) :
    ∃ (e : Cut ↪ Fin m) (D' : Submodule K W),
      (∀ M : Submodule K W, D ≤ M → (∀ t : Fin m, (∀ a : Cut, e a ≠ t) → S t ≤ M) → D' ≤ M) ∧
      finrank K D + 2 * (m - 3) ≤ finrank K D' := by
  induction m, hm using Nat.le_induction generalizing D with
  | base =>
    refine ⟨Function.Embedding.refl (Fin 3), D, fun M hDM _ => hDM, by omega⟩
  | succ k hk ih =>
    obtain ⟨l, hl⟩ := h.costly (by omega)
    obtain ⟨e₀, D', huni, hrank⟩ := ih (h.omit_row l)
    let e : Cut ↪ Fin (k + 1) := e₀.trans ⟨l.succAbove, Fin.succAbove_right_injective⟩
    refine ⟨e, D', ?_, by omega⟩
    intro M hDM hSM
    apply huni M
    · refine sup_le hDM (hSM l fun a => ?_)
      exact Fin.succAbove_ne l (e₀ a)
    · intro u hu
      apply hSM (l.succAbove u)
      intro a ha
      exact hu a (Fin.succAbove_right_injective ha)

end Peeling

/-! ### 3. Algebraic Independence from Full `B`-Steering & Double Valuation Specialization -/

section AlgIndepAndSpec

variable {K : Type} [Field K] [CharZero K]

lemma deriv_eval₂_mvPoly {σ : Type} [Fintype σ] (δ : Derivation ℚ K K) (vals : σ → K)
    (P : MvPolynomial σ ℚ) :
    δ (MvPolynomial.eval₂Hom (algebraMap ℚ K) vals P) =
      ∑ u : σ, MvPolynomial.eval₂Hom (algebraMap ℚ K) vals (MvPolynomial.pderiv u P) * δ (vals u) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [eval₂Hom_C, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
    exact δ.map_algebraMap a
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p u hp =>
    simp only [map_mul, eval₂Hom_X', Derivation.leibniz, smul_eq_mul, hp, pderiv_X,
      Pi.single_apply, map_add, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single u]
      · simp
      · intro v _ hvu; simp [hvu.symm]
      · intro hu'; exact absurd (Finset.mem_univ u) hu'
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by ring

lemma deriv_eval₂_mvPoly_zero {σ : Type} (δ : Derivation ℚ K K) (vals : σ → K)
    (hvals : ∀ u, δ (vals u) = 0) (P : MvPolynomial σ ℚ) :
    δ (MvPolynomial.eval₂Hom (algebraMap ℚ K) vals P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [eval₂Hom_C]
    exact δ.map_algebraMap a
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p u hp =>
    rw [map_mul, eval₂Hom_X', Derivation.leibniz, hp, hvals u, smul_zero, smul_zero, add_zero]

lemma exists_pderiv_lt_of_totalDegree_pos {σ : Type} [DecidableEq σ] {P : MvPolynomial σ ℚ}
    (hpos : 0 < P.totalDegree) :
    ∃ v : σ, MvPolynomial.pderiv v P ≠ 0 ∧ (MvPolynomial.pderiv v P).totalDegree < P.totalDegree := by
  have hex_s : ∃ s ∈ P.support, 0 < s.sum (fun _ e => e) := by
    by_contra! hle
    have h0 : P.totalDegree ≤ 0 := Finset.sup_le fun s hs => Nat.le_zero.mpr (Nat.eq_zero_of_le_zero (hle s hs))
    omega
  obtain ⟨s, hs, hs_pos⟩ := hex_s
  have hex_v : ∃ v ∈ s.support, s v ≠ 0 := by
    by_contra! h0
    have hsum0 : s.sum (fun _ e => e) = 0 := Finset.sum_eq_zero fun v hv => h0 v hv
    omega
  obtain ⟨v, _, hsv⟩ := hex_v
  let s' : σ →₀ ℕ := s - Finsupp.single v 1
  have hs_eq : s' + Finsupp.single v 1 = s := by
    ext u
    simp only [s', add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with hu
    · subst hu; omega
    · simp
  have hne : MvPolynomial.pderiv v P ≠ 0 := by
    intro h0
    have hc := congrArg (fun Q : MvPolynomial σ ℚ => Q.coeff s') h0
    simp only [MvPolynomial.coeff_pderiv, hs_eq] at hc
    rw [show ((s' v : ℚ) + 1) = ((s' v + 1 : ℕ) : ℚ) by push_cast; ring] at hc
    have hcoeff : P.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    have hnat : ((s' v + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    exact mul_ne_zero hcoeff hnat hc
  have hlt : (MvPolynomial.pderiv v P).totalDegree < P.totalDegree := by
    have hle : (MvPolynomial.pderiv v P).totalDegree ≤ P.totalDegree - 1 := by
      change (MvPolynomial.pderiv v P).support.sup (fun d => d.sum fun _ e => e) ≤ P.totalDegree - 1
      apply Finset.sup_le
      intro d hd
      have hcd : (MvPolynomial.pderiv v P).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
      rw [MvPolynomial.coeff_pderiv] at hcd
      have hmem : d + Finsupp.single v 1 ∈ P.support :=
        MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hcd)
      have hbound : (d + Finsupp.single v 1).sum (fun _ e => e) ≤ P.totalDegree :=
        Finset.le_sup (f := fun e : σ →₀ ℕ => e.sum fun _ c => c) hmem
      have hadd : (d + Finsupp.single v 1).sum (fun _ e => e) = d.sum (fun _ e => e) + 1 := by
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
      omega
    omega
  exact ⟨v, hne, hlt⟩

/-- Full `B`-steering (`∀ N, ∃ δ, δ B = N`) implies algebraic independence of the 9 entries of `B`
over `ℚ`. -/
theorem algIndep_of_first_steer {B : Block K}
    (hsteer : ∀ N : Block K, ∃ δ : Derivation ℚ K K, ∀ i j, δ (B i j) = N i j) :
    RingHom.ker (MvPolynomial.eval₂Hom (algebraMap ℚ K) (fun ij : H × H => B ij.1 ij.2)) = ⊥ := by
  classical
  rw [Submodule.eq_bot_iff]
  have hmain : ∀ deg : ℕ, ∀ P : MvPolynomial (H × H) ℚ,
      P.totalDegree = deg → MvPolynomial.eval₂Hom (algebraMap ℚ K) (fun ij : H × H => B ij.1 ij.2) P = 0 →
      P = 0 := by
    intro deg
    induction deg using Nat.strong_induction_on with
    | ind deg ih =>
      intro P hdeg hval
      by_cases h0 : P.totalDegree = 0
      · have hC : P = MvPolynomial.C (P.coeff 0) := by
          ext s
          by_cases hs0 : s = 0
          · subst hs0; simp
          · simp only [MvPolynomial.coeff_C, hs0, ↓reduceIte]
            by_contra hcs
            have hmem : s ∈ P.support := MvPolynomial.mem_support_iff.mpr hcs
            have hle : s.sum (fun _ e => e) ≤ P.totalDegree :=
              Finset.le_sup (f := fun d : (H × H) →₀ ℕ => d.sum fun _ e => e) hmem
            have hsum0 : s.sum (fun _ e => e) = 0 := by omega
            apply hs0
            ext u
            by_contra hsu
            simp only [zero_apply] at hsu
            have hu_mem : u ∈ s.support := Finsupp.mem_support_iff.mpr hsu
            have hu_le : s u ≤ s.sum (fun _ e => e) :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) hu_mem
            omega
        rw [hC, eval₂Hom_C] at hval
        have hc0 : P.coeff 0 = 0 :=
          (map_eq_zero_iff (algebraMap ℚ K) (algebraMap ℚ K).injective).mp hval
        rw [hC, hc0, map_zero]
      · obtain ⟨v, hpne, hplt⟩ := exists_pderiv_lt_of_totalDegree_pos (Nat.pos_of_ne_zero h0)
        let N : Block K := fun i j => if (i, j) = v then 1 else 0
        obtain ⟨δ, hδ⟩ := hsteer N
        have hd0 := congrArg δ hval
        rw [map_zero, deriv_eval₂_mvPoly] at hd0
        have hsum : (∑ u : H × H, MvPolynomial.eval₂Hom (algebraMap ℚ K) (fun ij : H × H => B ij.1 ij.2)
            (MvPolynomial.pderiv u P) * δ (B u.1 u.2)) =
            MvPolynomial.eval₂Hom (algebraMap ℚ K) (fun ij : H × H => B ij.1 ij.2)
              (MvPolynomial.pderiv v P) := by
          rw [Finset.sum_eq_single v]
          · simp [hδ, N]
          · intro u _ huv; simp [hδ, N, huv]
          · intro hv'; exact absurd (Finset.mem_univ v) hv'
        rw [hsum] at hd0
        exact absurd (ih _ (hdeg ▸ hplt) _ rfl hd0) hpne
  intro P hval
  exact hmain P.totalDegree P rfl hval

private lemma deriv_inv_eq_zero' {δ : Derivation ℚ K K} {a : K} (ha : δ a = 0) : δ a⁻¹ = 0 := by
  by_cases h0 : a = 0
  · rw [h0, _root_.inv_zero, map_zero]
  · have h := δ.leibniz a a⁻¹
    rw [mul_inv_cancel₀ h0, Derivation.map_one_eq_zero, ha, smul_eq_mul, smul_eq_mul,
      mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left h0

/-- **Double Valuation Specialization Contradiction**:
If `B : Block K` is algebraically independent over `ℚ`, `Hidden4 B T v` (`v ≠ 0`), and a
derivation `d` fixes `B` while steering `T` along a nonzero linear combination of `Cs5`, then:
1. Pole valuation descent (`V`) gives `(Bbar, ∑ cbar • Cs5, wbar)` with `Hidden4` and `Bbar`
   still algebraically independent over `ℚ`;
2. Krull valuation specialization (`Conormal.dominate`) reduces `Bbar → castBlock B1bZ`,
   contradicting `hidden4_B1b_Cs5_zero`. -/
theorem contradiction_of_algIndep_and_steer5
    {B T : Block K} {v : Mixed.State K} {d : Derivation ℚ K K} {c : Fin 5 → K}
    (halg : RingHom.ker (MvPolynomial.eval₂Hom (algebraMap ℚ K) (fun ij : H × H => B ij.1 ij.2)) = ⊥)
    (hB : ∀ i j, d (B i j) = 0)
    (hT : ∀ i j, d (T i j) = ∑ m : Fin 5, c m * castBlock (Cs5 m) i j)
    (hc : ∃ m, c m ≠ 0) (hv : v ≠ 0) (hh : Hidden4 B T v) : False := by
  -- Step 1: Pole valuation descent V of d, preserving B and algebraic independence over ℚ
  have hent (m : Fin 5) : d (T (Cs5Entries m).1 (Cs5Entries m).2) = c m := by
    rw [hT]
    rw [Finset.sum_eq_single m]
    · simp [castBlock, Cs5_entry_eq]
    · intro n _ hnm; simp [castBlock, Cs5_entry_eq, hnm]
    · intro hm'; exact absurd (Finset.mem_univ m) hm'
  let U : Fin 5 → K := fun m => T (Cs5Entries m).1 (Cs5Entries m).2
  obtain ⟨m0, hm0⟩ := hc
  have hUm0 : d (U m0) ≠ 0 := by rwa [hent m0]
  obtain ⟨V, hV⟩ := pole hUm0
  let ρ := residue V
  have hCQ : ∀ q : ℚ, algebraMap ℚ K q ∈ V := fun q => hV.1 _ (d.map_algebraMap q)
  let rQ : ℚ →+* V := (algebraMap ℚ K).codRestrict V.toSubring hCQ
  have hCharF : CharZero (ResidueField V) :=
    (RingHom.charZero_iff (ρ.comp rQ).injective).mp inferInstance
  have hUne : ∃ m, U m ≠ 0 := ⟨m0, fun h0 => hUm0 (by rw [h0, map_zero])⟩
  obtain ⟨u, s, m1, hm1, hu⟩ := normalize V U hUne
  have ha (m : Fin 5) : Red V (s * U m) (ρ (u m)) := ⟨u m, hu m, rfl⟩
  have hs0 : Red V s 0 := red_scale hV hUm0 (ha m0)
  have hs_ne : s ≠ 0 := by
    intro h0
    have h1 := hu m1
    rw [hm1, h0, zero_mul] at h1
    exact one_ne_zero (α := K) h1
  let v1 := scaleFalse s v
  have hv1_ne : v1 ≠ 0 := scaleFalse_ne_zero hs_ne hv
  have hh1 : Hidden4 B (s • T) v1 := hidden4_scaleFalse s hh
  obtain ⟨wV, t, j0, hj0, hw⟩ := normalize V v1 (Function.ne_iff.mp hv1_ne)
  have hh2 : Hidden4 B (s • T) (t • v1) := by
    simpa only [one_smul] using hidden4_scale 1 t hh1
  let Bbar : Block (ResidueField V) := fun i j => ρ ⟨B i j, hV.1 _ (hB i j)⟩
  let cbar : Fin 5 → ResidueField V := fun m => ρ (u m)
  let wbar : Mixed.State (ResidueField V) := ρ ∘ wV
  have hcbar_ne : ∃ m, cbar m ≠ 0 := ⟨m1, by dsimp [cbar]; rw [hm1, map_one]; exact one_ne_zero⟩
  have hwbar_ne : wbar ≠ 0 := by
    intro h0; have hj := congrFun h0 j0; simp [wbar, hj0] at hj
  have hhid_bar : Hidden4 Bbar (fun i j => ∑ m : Fin 5, cbar m * castBlock (Cs5 m) i j) wbar := by
    apply hidden4_down hh2
    · intro i j; exact ⟨⟨B i j, hV.1 _ (hB i j)⟩, rfl, rfl⟩
    · intro i j
      change Red V (s * T i j) (∑ m : Fin 5, ρ (u m) * castBlock (Cs5 m) i j)
      have hd_eq : d (T i j) = d (∑ m : Fin 5, U m * castBlock (Cs5 m) i j) := by
        rw [hT i j, map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hcast : d (castBlock (Cs5 m) i j : K) = 0 := by simp [castBlock]
        rw [Derivation.leibniz, hcast, hent m, smul_eq_mul, smul_eq_mul]; ring
      apply Coupled.at_pole hV.1 hs0 hd_eq
      rw [Finset.mul_sum]
      have hterm (m : Fin 5) : Red V (s * (U m * castBlock (Cs5 m) i j))
          (ρ (u m) * castBlock (Cs5 m) i j) := by
        rw [← mul_assoc]
        have hcm : Red V (castBlock (Cs5 m) i j : K) (castBlock (Cs5 m) i j) :=
          ⟨(Cs5 m i j : V), by simp [castBlock], by simp [castBlock]⟩
        exact (ha m).mul hcm
      have hsum : ∀ (S : Finset (Fin 5)),
          Red V (∑ m ∈ S, s * (U m * castBlock (Cs5 m) i j))
            (∑ m ∈ S, ρ (u m) * castBlock (Cs5 m) i j) := by
        classical
        intro S
        induction S using Finset.induction_on with
        | empty => exact ⟨0, by simp, by simp⟩
        | insert a S haS ih =>
          rw [Finset.sum_insert haS, Finset.sum_insert haS]
          exact (hterm a).add ih
      exact hsum Finset.univ
    · intro idx; exact ⟨wV idx, hw idx, rfl⟩
  -- Algebraic independence of Bbar over ℚ in F := ResidueField V
  let F := ResidueField V
  let evalBbar : MvPolynomial (H × H) ℚ →+* F :=
    MvPolynomial.eval₂Hom (algebraMap ℚ F) (fun ij : H × H => Bbar ij.1 ij.2)
  have hred_all : ∀ Q : MvPolynomial (H × H) ℚ,
      Red V (MvPolynomial.eval₂Hom (algebraMap ℚ K) (fun ij : H × H => B ij.1 ij.2) Q) (evalBbar Q) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C q =>
      refine ⟨rQ q, ?_, ?_⟩
      · simp [rQ]
      · simp only [evalBbar, eval₂Hom_C]
        have h1 : (ρ.comp rQ) (q : ℚ) = (q : F) := by
          simpa only [Rat.cast_id] using map_ratCast (ρ.comp rQ) q
        exact h1
    | add p₁ p₂ ih₁ ih₂ =>
      simpa only [map_add] using ih₁.add ih₂
    | mul_X p₁ ij ih₁ =>
      have hX : Red V (B ij.1 ij.2) (Bbar ij.1 ij.2) :=
        ⟨⟨B ij.1 ij.2, hV.1 _ (hB ij.1 ij.2)⟩, rfl, rfl⟩
      simpa only [evalBbar, map_mul, eval₂Hom_X'] using ih₁.mul hX
  have hker_Bbar : RingHom.ker evalBbar = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro P hP
    by_contra hPne
    let valK : K := MvPolynomial.eval₂Hom (algebraMap ℚ K) (fun ij : H × H => B ij.1 ij.2) P
    have hvalK_ne : valK ≠ 0 := by
      intro h0
      have hmem : P ∈ RingHom.ker (MvPolynomial.eval₂Hom (algebraMap ℚ K)
          (fun ij : H × H => B ij.1 ij.2)) := h0
      rw [halg, Ideal.mem_bot] at hmem
      exact hPne hmem
    have hd_valK : d valK = 0 :=
      deriv_eval₂_mvPoly_zero d (fun ij : H × H => B ij.1 ij.2) (fun ij => hB ij.1 ij.2) P
    have hvalK_mem : valK ∈ V := hV.1 _ hd_valK
    have hinv_mem : valK⁻¹ ∈ V := hV.1 _ (deriv_inv_eq_zero' hd_valK)
    obtain ⟨xV, hxV_val, hxV_res⟩ := hred_all P
    have hxV_eq : xV = ⟨valK, hvalK_mem⟩ := Subtype.ext hxV_val
    have hres_eq : ρ ⟨valK, hvalK_mem⟩ = evalBbar P := hxV_eq ▸ hxV_res
    have hprod : (⟨valK, hvalK_mem⟩ : V) * ⟨valK⁻¹, hinv_mem⟩ = 1 :=
      Subtype.ext (mul_inv_cancel₀ hvalK_ne)
    have hres1 := congrArg ρ hprod
    rw [map_mul, map_one, hres_eq, show evalBbar P = 0 from hP, zero_mul] at hres1
    exact zero_ne_one hres1
  -- Step 2: Krull valuation specialization W on F sending Bbar -> castBlock B1bZ
  let evalTarget : MvPolynomial (H × H) ℚ →+* ℚ :=
    MvPolynomial.eval₂Hom (RingHom.id ℚ) (fun ij : H × H => (B1bZ ij.1 ij.2 : ℚ))
  let Pspec : Ideal (MvPolynomial (H × H) ℚ) := RingHom.ker evalTarget
  have hPspec_prime : Pspec.IsPrime := RingHom.ker_isPrime evalTarget
  obtain ⟨W, aW, haW, hkerW⟩ := dominate hPspec_prime bot_le evalBbar hker_Bbar
  let ρW := residue W
  let L := ResidueField W
  have hCharL : CharZero L := by
    have hinj : Function.Injective (ρW.comp (aW.comp MvPolynomial.C)) := by
      rw [injective_iff_map_eq_zero]
      intro q hq
      have hmem : MvPolynomial.C q ∈ RingHom.ker (ρW.comp aW) := hq
      rw [hkerW, RingHom.mem_ker] at hmem
      simpa [evalTarget] using hmem
    exact (RingHom.charZero_iff hinj).mp inferInstance
  have hBred (i j : H) : Red W (Bbar i j) (castBlock (K := L) B1bZ i j) := by
    let xij : W := aW (MvPolynomial.X (i, j))
    have hval : (xij : F) = Bbar i j := by
      have h1 := congrArg (fun f => f (MvPolynomial.X (i, j))) haW
      simpa [xij, evalBbar] using h1
    have hdiff : MvPolynomial.X (i, j) - (B1bZ i j : MvPolynomial (H × H) ℚ) ∈ Pspec := by
      rw [RingHom.mem_ker]
      simp [evalTarget]
    rw [← hkerW, RingHom.mem_ker, map_sub, map_intCast, sub_eq_zero] at hdiff
    exact ⟨xij, hval, by simpa [xij, castBlock, ρW] using hdiff⟩
  obtain ⟨uW, sW, m2, hm2, huW⟩ := normalize W cbar hcbar_ne
  have hsW_ne : sW ≠ 0 := by
    intro h0
    have h1 := huW m2
    rw [hm2, h0, zero_mul] at h1
    exact one_ne_zero (α := F) h1
  let w1 := scaleFalse sW wbar
  have hw1_ne : w1 ≠ 0 := scaleFalse_ne_zero hsW_ne hwbar_ne
  have hhid_w1 : Hidden4 Bbar (sW • (fun i j => ∑ m : Fin 5, cbar m * castBlock (Cs5 m) i j)) w1 :=
    hidden4_scaleFalse sW hhid_bar
  obtain ⟨vW, tW, j1, hj1, hvW⟩ := normalize W w1 (Function.ne_iff.mp hw1_ne)
  have hhid_w2 : Hidden4 Bbar (sW • (fun i j => ∑ m : Fin 5, cbar m * castBlock (Cs5 m) i j)) (tW • w1) := by
    simpa only [one_smul] using hidden4_scale 1 tW hhid_w1
  let ctilde : Fin 5 → L := fun m => ρW (uW m)
  let vtilde : Mixed.State L := ρW ∘ vW
  have hctilde_ne : ∃ m, ctilde m ≠ 0 := ⟨m2, by dsimp [ctilde]; rw [hm2, map_one]; exact one_ne_zero⟩
  have hvtilde_ne : vtilde ≠ 0 := by
    intro h0; have hj := congrFun h0 j1; simp [vtilde, hj1] at hj
  have hhid_tilde : Hidden4 (castBlock (K := L) B1bZ)
      (fun i j => ∑ m : Fin 5, ctilde m * castBlock (Cs5 m) i j) vtilde := by
    apply hidden4_down hhid_w2 hBred
    · intro i j
      change Red W (sW * ∑ m : Fin 5, cbar m * castBlock (Cs5 m) i j)
        (∑ m : Fin 5, ρW (uW m) * castBlock (Cs5 m) i j)
      rw [Finset.mul_sum]
      have hterm (m : Fin 5) : Red W (sW * (cbar m * castBlock (Cs5 m) i j))
          (ρW (uW m) * castBlock (Cs5 m) i j) := by
        rw [← mul_assoc]
        have hu' : Red W (sW * cbar m) (ρW (uW m)) := ⟨uW m, huW m, rfl⟩
        have hcm : Red W (castBlock (Cs5 m) i j : F) (castBlock (Cs5 m) i j) :=
          ⟨(Cs5 m i j : W), by simp [castBlock], by simp [castBlock]⟩
        exact hu'.mul hcm
      have hsum : ∀ (S : Finset (Fin 5)),
          Red W (∑ m ∈ S, sW * (cbar m * castBlock (Cs5 m) i j))
            (∑ m ∈ S, ρW (uW m) * castBlock (Cs5 m) i j) := by
        classical
        intro S
        induction S using Finset.induction_on with
        | empty => exact ⟨0, by simp, by simp⟩
        | insert a S haS ih =>
          rw [Finset.sum_insert haS, Finset.sum_insert haS]
          exact (hterm a).add ih
      exact hsum Finset.univ
    · intro idx; exact ⟨vW idx, hvW idx, rfl⟩
  exact hvtilde_ne (hidden4_B1b_Cs5_zero hctilde_ne hhid_tilde)

end AlgIndepAndSpec

/-! ### 4. Quotient-2 `Rich`, `first_steer_all`, Pure 4th-Order 5D Steering, and Board Exclusion -/

section BoardExclusion

variable {n q loss d : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {b c : Sym n K} {t : SymSlot n} {A : Adapter p ν}

/-- Given a board `C` and an obstruction map `O : ↥(raw A) →ₗ[K] (Fin n → K)` whose kernel
controls both `samples (brackets C)` and `samples (nest C a)`, if
`L₀ := (ker (acts C)).map O.rangeRestrict ≤ W := range O` has `finrank (W ⧸ L₀) ≤ 2` and
`finrank L₀ ≤ 4`, then no Poisson-closed prime `J` through `(p, ξ)` can contain all adapted minors. -/
theorem exclude_of_quot2_and_ker4 [IsAlgClosed K]
    (C : Board A ξ d) (h : Room A.mat ξ b c t loss) (hn : loss + 8 ≤ n) (hn9 : 9 ≤ n)
    (O : ↥(raw A) →ₗ[K] (Fin n → K))
    (ho : ∀ u : ↥(raw A), O u = 0 → ∃ δ : Derivation ℚ K K,
      (∀ i, δ (ξ i) = 0) ∧
      (∀ f ∈ samples (brackets C), δ (p f) = u.val f) ∧
      (∀ a : Quadratic.I, ∀ f ∈ samples (nest C a), δ (p f) = u.val f))
    (hquot : finrank K (↥(range O) ⧸ (LinearMap.ker (acts C)).map O.rangeRestrict) ≤ 2)
    (hker : finrank K ↥((LinearMap.ker (acts C)).map O.rangeRestrict) ≤ 4)
    {J : Ideal (RingS n q)} (hp : J.IsPrime) (hl : J ≤ RingHom.ker (eval₂Hom p ξ))
    (hj : Quadratic.Closed (horizontal q) J)
    (hs : ∀ s, (A.bundle.submatrix s _root_.id).det ∈ J) : False := by
  classical
  let P := O.rangeRestrict
  let L₀ : Submodule K ↥(range O) := (LinearMap.ker (acts C)).map P
  have hquot' : finrank K (↥(range O) ⧸ L₀) ≤ 2 := hquot
  have hker' : finrank K L₀ ≤ 4 := hker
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
  -- Step C: Extract a `Mixed.Direction` from `J` (just like `MovingTenFiftySix.exclude4`)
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
  -- Helper ruling out any `Mixed.Direction` on column `k`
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
      -- 2. Full B-steering from `Rich` + `three_evolve` -> algebraic independence of `blockB C k r`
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
      -- 3. Pure 4th-order 5D steering from `finrank L₀ ≤ 4`
      have hex_v (m : Fin 5) : ∃ v : ↥(raw A), reads C v.val = 0 ∧
          readT C k r v.val = castBlock (Cs5 m) := by
        obtain ⟨v, hv, hrv, hTv⟩ := image_eq_pure_of_room C k r h hn hn9 (Cs5_traceless m)
        exact ⟨⟨v, hv⟩, hrv, hTv⟩
      choose vs hvs_reads hvs_T using hex_v
      have hvs_mem (m : Fin 5) : P (vs m) ∈ L₀ :=
        ⟨vs m, LinearMap.mem_ker.mpr (hvs_reads m), rfl⟩
      let ψ : (Fin 5 → K) →ₗ[K] L₀ :=
        Fintype.linearCombination K (fun m => (⟨P (vs m), hvs_mem m⟩ : L₀))
      have hni5 : ¬ Function.Injective ψ := by
        intro hinj
        have hr : finrank K (range ψ) ≤ finrank K L₀ := Submodule.finrank_le (range ψ)
        rw [finrank_range_of_inj hinj, finrank_pi, Fintype.card_fin] at hr
        omega
      rw [injective_iff_map_eq_zero] at hni5
      push Not at hni5
      obtain ⟨c5, hc5_zero, hc5_ne⟩ := hni5
      let vsum : ↥(raw A) := ∑ m : Fin 5, c5 m • vs m
      have hPvsum : P vsum = 0 := by
        have h1 := congrArg (Subtype.val : L₀ → ↥(range O)) hc5_zero
        simp only [ψ, Fintype.linearCombination_apply, Submodule.coe_sum, SetLike.val_smul,
          ZeroMemClass.coe_zero] at h1
        simpa only [vsum, map_sum, map_smul] using h1
      have hOvsum : O vsum = 0 := congrArg Subtype.val hPvsum
      obtain ⟨d4, hd4_ξ, hd4_br, hd4_nest⟩ := ho vsum hOvsum
      have hreads_vsum : reads C vsum.val = 0 := by
        have hval : vsum.val = ∑ m : Fin 5, c5 m • (vs m).val := by
          simp only [vsum, Submodule.coe_sum, SetLike.val_smul]
        rw [hval, map_sum]
        exact Finset.sum_eq_zero fun m _ => by rw [map_smul, hvs_reads m, smul_zero]
      have hd4_ev : Evolves (info C k) d4 0 := by
        have he' (i j) : d4 (C.omegaForm i j) = reads C vsum.val i j :=
          atSymbol_field (F := brackets C) (v := vsum.val) d4 hd4_ξ hd4_br i j
        have hdata0 : readData C k vsum.val = 0 := by
          change extract k (reads C vsum.val) = 0
          rw [hreads_vsum]; rfl
        rw [← hdata0, ← extract_info]
        exact ⟨fun _ => he' _ _, fun _ _ => he' _ _, fun _ => he' _ _⟩
      have hd4_r : d4 r = 0 := by
        have hreq := root_eq hd4_ev hz i₀
        have hq0 : quadLine (0 : Data K) r i₀ = 0 := by simp [quadLine, axial]
        rw [hq0, zero_add] at hreq
        exact (mul_eq_zero.mp hreq).resolve_right hi₀
      have hd4_B (i j : H) : d4 (blockB C k r i j) = 0 :=
        cross_change anti hd4_ev hd4_r (fun _ => rfl) i j
      have hd4_T (i j : H) : d4 (blockT C k r i j) = ∑ m : Fin 5, c5 m * castBlock (Cs5 m) i j := by
        have hrate := Coupled.rateT C k r d4 hd4_r (fun a b' c' =>
          atSymbol_field (F := nest C a) (v := vsum.val) d4 hd4_ξ (hd4_nest a) b' c') i j
        have hval : vsum.val = ∑ m : Fin 5, c5 m • (vs m).val := by
          simp only [vsum, Submodule.coe_sum, SetLike.val_smul]
        rw [hrate, hval, map_sum]
        simp only [map_smul, hvs_T, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      -- 4. Double valuation specialization contradiction
      exact contradiction_of_algIndep_and_steer5 halg hd4_B hd4_T
        (Function.ne_iff.mp hc5_ne) hv0_ne hv0_hid
  rcases orient hl hm hv with ⟨u, r, hd⟩ | ⟨u, r, hd⟩
  · exact kill_dir false hd
  · exact kill_dir true hd

end BoardExclusion

/-! ### 5. Unconditional Moving-Prime Exclusion and `Case42` on `InReorder4r4Loss6Region` (`16 → 139`) -/

section Main16

/-- No non-invariant (moving) prime obstructing item 42 exists anywhere in `InReorder4r4Loss6Region`
with `2 * (q - slots n + 2) + 2 ≤ n` (in particular `12 → 80` and `16 → 139`). -/
theorem no_displacement_4r4_loss6 {n q : ℕ} {P : Ideal (Pol n q)}
    (hreg : InReorder4r4Loss6Region n q) (hhigh : 2 * (q - slots n + 2) + 2 ≤ n)
    (hp : P.IsPrime) (hb : I n q ≤ P) (ht : ¬Ambient.Tests P) (hi : ¬Invariant P) : False := by
  classical
  obtain ⟨⟨hn, hq2, h4, h3⟩, h6⟩ := hreg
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
  have hloss_le6 : loss ≤ 6 := by unfold loss m; omega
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
  have hh : Obstructed S ⊥ := by
    intro i j k hij hik hjk
    obtain ⟨ho', hp', hs'⟩ := triple i j k hij hik hjk
    refine ⟨_, bot_le, ho', hp', ?_, ?_, hs'⟩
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
  -- Peel `m - 3` rows to obtain `e : Cut ↪ Fin m` with `finrank (W ⧸ L e) ≤ 2` and `finrank (L e) ≤ 4`
  obtain ⟨e, D', huni, hrank⟩ := peel_obstructed hh (by unfold m; omega)
  rw [finrank_bot, zero_add] at hrank
  have hij : e 0 ≠ e 1 := e.injective.ne (by decide)
  have hik : e 0 ≠ e 2 := e.injective.ne (by decide)
  have hjk : e 1 ≠ e 2 := e.injective.ne (by decide)
  have he_eq : Overlap.labels (e 0) (e 1) (e 2) hij hik hjk = e := by
    ext l; fin_cases l <;> rfl
  obtain ⟨hout, hsep, _⟩ := triple (e 0) (e 1) (e 2) hij hik hjk
  rw [he_eq] at hout hsep
  have hD_le : D' ≤ L e := huni (L e) bot_le fun t' ht' =>
    hout t' (ht' 0).symm (ht' 1).symm (ht' 2).symm
  have hL_lb : 2 * (m - 3) ≤ finrank K ↥(L e) := hrank.trans (Submodule.finrank_mono hD_le)
  have hL_budget : finrank K ↥(L e) + 2 ≤ finrank K ↥(range O) := hsep.budget
  have hq_add := Submodule.finrank_quotient_add_finrank (L e)
  have hquot : finrank K (↥(range O) ⧸ L e) ≤ 2 := by omega
  have hker : finrank K ↥(L e) ≤ 4 := by omega
  -- Apply `exclude_of_quot2_and_ker4` to `D e`
  refine exclude_of_quot2_and_ker4 (D e) ha hloss_n (by omega) O
    (fun u hu' => ?_) hquot hker (Slice.prime _ hQ.1.1) hl
    (fun _ hF _ hG => Vanishes.bracket hF hG hQ.1.1 commute)
    (fun s => by rw [A.sub]; exact minor_vanishes system hQ _ _ (A.normal_c s))
  obtain ⟨δ, hξ, hδ⟩ := ho u hu'
  refine ⟨δ, hξ, fun f hm => hδ ⟨e, ⟨f, Finset.mem_union_left _ hm⟩⟩,
    fun idx f hm => hδ ⟨e, ⟨f, Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ _, hm⟩)⟩⟩⟩

/-- **Unconditional `Case42` across `InReorder4r4Loss6Region`** (unifying `12 → 80` and `16 → 139`). -/
theorem case42_4r4_loss6 : TargetCase42_4r4Loss6 := by
  intro n q hreg
  obtain ⟨⟨hn, hq2, h4, h3⟩, h6⟩ := hreg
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
  exact no_displacement_4r4_loss6 ⟨⟨hn, hq2, h4, h3⟩, h6⟩ (by omega) hp hI ht (fun hi =>
    no_persistent_reorder_4r4 n q ⟨hn, hq2, h4, h3⟩
      (Coisotropic.persistent (by omega) hq hu hp hb hi))

/-- **Unconditional `NonlinearCase42` across `InReorder4r4Loss6Region`**. -/
theorem nonlinear_case42_4r4_loss6 : TargetNonlinearCase42_4r4Loss6 :=
  fun n q hreg => case42_nonlinear (case42_4r4_loss6 n q hreg)

/-- **Gromov 42 at `16 → 139`** (beyond `Reorder.range42` and beyond the loss-4 boundary). -/
theorem case42_16_139 : TargetCase42_16_139 :=
  case42_4r4_loss6 16 139 ⟨⟨by decide, by decide, by decide, by decide⟩, by decide⟩

/-- **Curved smooth local openness and parametric lifting at `16 → 139`**. -/
theorem nonlinear_case42_16_139 : TargetNonlinearCase42_16_139 :=
  case42_nonlinear case42_16_139

/-- **Compact curved smooth openness and parametric lifting at `16 → 139`**. -/
theorem nonlinear_case42_16_139_compact
    (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
    [Nonempty M] [CompactSpace M] [Nonempty N]
    [T2Space M] [T2Space N]
    [SecondCountableTopology M] [SecondCountableTopology N]
    [ChartedSpace (R 16) M] [ChartedSpace (R 139) N]
    [IsManifold 𝓘(ℝ, R 16) ∞ M] [IsManifold 𝓘(ℝ, R 139) ∞ N]
    {h : Tensors 139 N} (hh : Curved.PseudoMetric h) :
    ∃ U₀ : Set (M → N),
      Curved.Generic 16 139 U₀ ∧ Curved.Inverts 16 h U₀ ∧
      CurvedLocallyOpen 16 139 h U₀ ∧ CurvedLifts 16 139 h U₀ :=
  case42_nonlinear_compact case42_16_139 M N hh

end Main16

end Gromov.CurvedNonlinear.Next42
end
