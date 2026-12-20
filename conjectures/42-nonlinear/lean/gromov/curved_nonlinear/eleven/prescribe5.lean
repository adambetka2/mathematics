module

public import gromov.curved_nonlinear.eleven.statement
public import gromov.curved_nonlinear.ten_fifty_six
public import gromov.curved_nonlinear.moving_m2

@[expose] public section

/-! # Loss-5 Arithmetic, Prescribing (`prescribe5`), Six-Proposal Brackets, and Rank Lower Bound

Establishes the foundational loss-5 (`11 ≤ n`, covering `11 → 67` and `13 → 93`) tools:
1. **Exact arithmetic & split at `11 → 67`**:
   - `loss4_ineq_fails_11_67`: `loss = 4` misses by exact `1` (`143 > 142`);
   - `loss5_ineq_holds_11_67`: `loss = 5` holds (`143 ≤ 143`) and `Coisotropic.cost` still forbids
     3-dimensional symbol kernels (`11 < 12`);
   - `nullity_eq_two_11_67`: every multiple-root pairing at `11 → 67` still has `nullity = 2`;
   - `split_11_67`: exact split of `¬Case42 11 67` into `Coisotropic.Persistent 11 67` or a
     non-invariant (moving) prime obstructing `Ambient.Tests`.
2. **Full loss-5 third- and fourth-order prescribing (`prescribe5`)** for `11 ≤ n`, `Room ... 5`:
   lifts `five5`, `steer5`, `raw_data5`, `single_independent5`, `project5`, `have_dyad5`,
   `image_eq5`, and `prescribe5` cleanly from `loss = 4, 10 ≤ n` to `loss = 5, 11 ≤ n`.
3. **Six-proposal coupled brackets (`Six`, `Free6`, `CanMove4`)**:
   - `Six.lift`: 6 simultaneous third/fourth-order proposals surviving `loss = 5`;
   - `Six.joint` & `canMove4_of_board`: at any simple stationary root (`slope U r ≠ 0`),
     produces 4-parameter simultaneous `(B, T)` steering `CanMove4 B0 T0`.
4. **Two-vector `Many.motion` rank lower bound**:
   - `rank_vary_ge_of_room`: for any `Room M ξ b c t loss`,
     `2 * n ≤ 2 * finrank K (range (Adapter.vary b)) + 4 + loss`;
   - `rank_vary_comb_ge_five`: under `Room A.mat ξ b c t 5` and `11 ≤ n`, EVERY nonzero linear
     combination `α • B.vec k + β • B.vec (!k)` has symmetric-operator rank at least `7` (hence `≥ 5`).
-/

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Eleven

open Gromov.Curved.Conormal
open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets MvPolynomial
open Many Mixed Coupled
open Pencil (raw reads brackets atSymbol_field samples)
open Gromov.CurvedNonlinear.TenFiftySix

/-! ### 1. Exact arithmetic, nullity, and persistence-vs-moving split at `11 → 67` -/

section ArithmeticAndSplit

theorem loss4_ineq_fails_11_67 : TargetLoss4Fails11_67 :=
  ⟨by decide, by decide⟩

theorem loss5_ineq_holds_11_67 : TargetLoss5Holds11_67 :=
  ⟨by decide, by decide⟩

theorem nullity_eq_two_of_loss5 {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K} {A : Adapter p ν}
    {b c : Sym n K} {t : SymSlot n}
    (hreg : InLoss5Region n q)
    (hp : Pairing A.mat ξ b c t) (hc : Adapter.contract ξ c = 0)
    (hf : FixedBudget n A.mat ξ) (hξ : ξ ≠ 0) :
    Coisotropic.nullity (A.B ξ) = 2 := by
  have hle : Coisotropic.nullity (A.B ξ) ≤ 2 := by
    by_contra! hgt
    have h3le : 3 ≤ Coisotropic.nullity (A.B ξ) := hgt
    have hcost := Coisotropic.cost hreg.2.1.le hf hξ
    have hmul : 3 * (q - slots n + 3) ≤
        Coisotropic.nullity (A.B ξ) * (q - slots n + Coisotropic.nullity (A.B ξ)) :=
      Nat.mul_le_mul h3le (Nat.add_le_add_left h3le _)
    have := hreg.2.1
    have := hreg.2.2
    omega
  have hge : 2 ≤ Coisotropic.nullity (A.B ξ) := Coisotropic.multiple hp hc
  omega

theorem nullity_eq_two_11_67 : TargetNullity11_67 :=
  fun hp hc hf hξ => nullity_eq_two_of_loss5 ⟨by decide, by decide, by decide⟩ hp hc hf hξ

lemma two_mul_le_of_loss5 {n q : ℕ} (hn : 11 ≤ n) (hq : slots n < q) : 2 * n ≤ q := by
  have := Nat.mul_le_mul_left n (show 4 ≤ n + 1 from by omega)
  rw [mul_comm n 4] at this
  unfold slots at hq
  omega

theorem split_of_loss5 {n q : ℕ} (hreg : InLoss5Region n q) (h : ¬Curved.Case42 n q) :
    Coisotropic.Persistent n q ∨
    ∃ P : Ideal (Pol n q), P.IsPrime ∧ I n q ≤ P ∧ ¬Ambient.Tests P ∧ ¬Ambient.Invariant P := by
  by_contra hboth
  push Not at hboth
  obtain ⟨hnp, hnm⟩ := hboth
  have hu : 2 * n ≤ q := two_mul_le_of_loss5 hreg.1 hreg.2.1
  apply h
  apply of_tests (by have := hreg.1; omega)
  apply finite_of
  intro P hp hI
  by_contra ht
  have hb : Bounded P := by by_contra he; exact ht (Conditions.tests (many he _))
  by_cases hi : Ambient.Invariant P
  · exact hnp (Coisotropic.persistent (by have := hreg.1; omega) hreg.2.1 hu hp hb hi)
  · exact hi (hnm P hp hI ht)

theorem split_11_67 : TargetSplit11_67 :=
  split_of_loss5 ⟨by decide, by decide, by decide⟩

lemma room5_of_loss5 {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K} {A : Adapter p ν}
    {b c : Sym n K} {t : SymSlot n}
    (hreg : InLoss5Region n q)
    (h : Pairing A.mat ξ b c t) (hc : Adapter.contract ξ c = 0)
    (hz : ξ ≠ 0) (hf : FixedBudget n A.mat ξ) :
    Room A.mat ξ b c t 5 :=
  Many.room (loss := 5) hreg.2.1
    (by have := hreg.2.1; have := hreg.2.2; omega)
    (by have := hreg.2.1; have := hreg.2.2; omega)
    h hc hz hf

lemma room5_of_eleven_sixty_seven {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol 11 67 →+* K} {ξ : Fin 11 → K} {A : Adapter p ν}
    {b c : Sym 11 K} {t : SymSlot 11}
    (h : Pairing A.mat ξ b c t) (hc : Adapter.contract ξ c = 0)
    (hz : ξ ≠ 0) (hf : FixedBudget 11 A.mat ξ) :
    Room A.mat ξ b c t 5 :=
  room5_of_loss5 ⟨by decide, by decide, by decide⟩ h hc hz hf

end ArithmeticAndSplit

/-! ### 2. Full Loss-5 Prescribing at `11 ≤ n` (`11 → 67`, `13 → 93`, ...) -/

section Prescribe5

variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)

/-- With `loss = 5` and `11 ≤ n`, at least five momentum gradients remain independent. -/
theorem five5 (F : Frame M ξ) (h : Room M ξ b c t 5) (hn : 11 ≤ n) :
    5 ≤ finrank K (F.space b c) := by
  let L := Fintype.linearCombination K (F.gradients b c)
  by_cases hi : Function.Injective L
  · change 5 ≤ finrank K (range L)
    rw [finrank_range_of_inj hi, finrank_pi, Fintype.card_fin]
    decide
  have hh := Many.rank_if F h (by omega) hi
  omega

/-- With `loss = 5` and `11 ≤ n`, every skew 6×6 bracket perturbation is realizable in `Pencil.space B`. -/
theorem steer5 (h : Room A.mat ξ b c t 5) (hn : 11 ≤ n)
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
  apply weights_zero (skew_zero B.v (five5 B.F (Many.change_basis B h) hn) (weights_skew L) ?_) hs
  intro i
  obtain ⟨a, rfl | rfl⟩ := columns i
  · exact (hh a).1
  · exact (hh a).2

/-- With `loss = 5` and `11 ≤ n`, any third-order cubic response `U : Data K` is realizable in `raw A`. -/
theorem raw_data5 (k : Bool) (hn : 11 ≤ n) (h : Room A.mat ξ b c t 5) (U : Data K) :
    ∃ v ∈ raw A, readData B k v = U := by
  obtain ⟨v, hv, he⟩ := steer5 B h hn (pack_skew k U)
  exact ⟨v, hv, (congrArg (extract k) he).trans (extract_pack k U)⟩

lemma one_absorb5 (F : Frame M ξ) (h : Room M ξ b c t 5) {a : H → K}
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

theorem single_independent5 (F : Frame M ξ) (h : Room M ξ b c t 5) (hn : 11 ≤ n) {a : H → K}
    (he : Adapter.contract (F.combine a) b = 0) : a = 0 := by
  by_contra ha
  obtain ⟨u, hu, hu'⟩ := Many.independent F h (by omega) ha
  have hk : finrank K (LinearMap.ker (Adapter.scalar ξ)) ≤
      finrank K (range (singleSpace F b c a)) + 5 := by
    let g := (Adapter.contract (F.combine a)).domRestrict (Source ξ)
    have hg : LinearMap.ker (Adapter.scalar ξ) ≤ range g := fun w hw => move_ortho hu hu' hw
    apply (Submodule.finrank_mono hg).trans
    apply h.motion g _ 1 0
    intro y hm
    simpa only [g, one_smul, zero_smul, LinearMap.domRestrict_apply] using one_absorb5 F h he hm
  have hr := (Adapter.scalar ξ).finrank_range_add_finrank_ker
  have hu := (range (Adapter.scalar ξ)).finrank_le
  rw [finrank_self] at hu
  rw [finrank_pi, Fintype.card_fin] at hr
  have hc := hk.trans (Nat.add_le_add_right (singleSpace F b c a).finrank_range_le _)
  rw [finrank_prod, finrank_pi, Fintype.card_fin, finrank_self] at hc
  omega

lemma project5 (F : Frame M ξ) (h : Room M ξ b c t 5) (hn : 11 ≤ n) :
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
    apply single_independent5 F h hn
    apply dotProduct_eq_zero
    intro x
    have hx : L (projection F b x) ∈ (range (projection F b)).map L := ⟨_, ⟨x, rfl⟩, rfl⟩
    rw [hz, Submodule.mem_bot, he] at hx
    change Adapter.vary b (F.combine a) ⬝ᵥ x = 0
    simp only [Frame.combine, map_sum, map_smul, sum_dotProduct, smul_dotProduct, smul_eq_mul]
    simpa only [projection, LinearMap.pi_apply, Adapter.scalar, LinearMap.coe_mk, AddHom.coe_mk,
      mul_comm] using hx
  exact hl (by simp [he, ha])

theorem member_room5 (k : Bool) (r : K) (h : Room A.mat ξ b c t 5) :
    Room A.mat ξ (member B k r) (B.vec (!k)) (B.tag k) 5 := by
  have hc : B.vec (!k) (B.tag k) = 0 := by cases k <;> simp [B.tags]
  have hl : B.vec (!k) ≠ 0 := by
    intro he
    have hu := B.tags (!k) (!k)
    rw [he, Pi.zero_apply, ite_eq_left rfl] at hu
    exact B.determinant hu.symm
  exact ⟨⟨by simp [member, mulVec_sub, mulVec_smul, B.normal], B.normal _,
    by simp [member, B.kills], pivot B k r, hc, hl, .inl (B.kills _)⟩,
    B.kills _, h.ne, h.sizes, h.fixed⟩

theorem have_dyad5 (k : Bool) (r : K) (m : H) (h : Room A.mat ξ b c t 5) (hn : 11 ≤ n) (v : H → K) :
    dyad m v ∈ attainable B k r := by
  obtain ⟨w, rfl⟩ := project5 B.F (member_room5 B k r h) hn v
  have hb : member B k r ≠ 0 := fun he => pivot B k r (congrFun he _)
  exact remove_quad m B.F h.ne hb _ (from_integral B k r m (by omega)) w

theorem image_eq5 (k : Bool) (r : K) (h : Room A.mat ξ b c t 5) (hn : 11 ≤ n) {T : Block K} :
    T ∈ attainable B k r ↔ traceless T := by
  constructor
  · rintro ⟨v, ⟨hv, _⟩, rfl⟩
    exact read_trace B k r hv
  · exact generate _ (fun m => have_dyad5 B k r m h hn)

/-- **Full Loss-5 Simultaneous Prescribing (`11 ≤ n`, covering `11 → 67` and `13 → 93`)**:
Every third-order data `U : Data K` and every traceless fourth-order block `T : Block K` are
simultaneously realizable by a variation `v ∈ raw A`. -/
theorem prescribe5 (k : Bool) (r : K) (h : Room A.mat ξ b c t 5) (hn : 11 ≤ n) (U : Data K)
    {T : Block K} (ht : traceless T) :
    ∃ v ∈ raw A, readData B k v = U ∧ readT B k r v = T := by
  obtain ⟨v, hv, he⟩ := raw_data5 B k hn h U
  have hd : traceless (T - readT B k r v) := by
    have hh := read_trace B k r hv
    simp only [traceless, Pi.sub_apply] at ht hh ⊢
    linear_combination ht - hh
  obtain ⟨w, ⟨hw, hw'⟩, hw''⟩ := (image_eq5 B k r h hn).mpr hd
  refine ⟨v + w, (raw A).add_mem hv hw, ?_, ?_⟩
  · rw [map_add, he, LinearMap.mem_ker.mp hw', add_zero]
  · rw [map_add, hw'', add_sub_cancel]

end Prescribe5

/-! ### 3. Loss-5 Coupled Brackets (`Six`, `Free6`, `CanMove4`) -/

section CoupledLoss5

variable {K : Type} [Field K] [CharZero K]

omit [CharZero K] in
lemma six_comb {n : ℕ} {E : Type} [AddCommGroup E] [Module K E]
    (O : E →ₗ[K] (Fin n → K)) (ho : finrank K (range O) ≤ 5) (a b c d e f : E) :
    ∃ x1 x2 x3 x4 x5 x6 : K,
      (x1 ≠ 0 ∨ x2 ≠ 0 ∨ x3 ≠ 0 ∨ x4 ≠ 0 ∨ x5 ≠ 0 ∨ x6 ≠ 0) ∧
      O (x1 • a + x2 • b + x3 • c + x4 • d + x5 • e + x6 • f) = 0 := by
  let L : (Fin 6 → K) →ₗ[K] E := Fintype.linearCombination K ![a, b, c, d, e, f]
  have hi : ¬ Function.Injective (O.comp L) := by
    intro hi
    have hh := Submodule.finrank_mono (LinearMap.range_comp_le_range L O)
    rw [finrank_range_of_inj hi, finrank_pi, Fintype.card_fin] at hh
    omega
  rw [injective_iff_map_eq_zero] at hi
  push Not at hi
  obtain ⟨v, hv, hv'⟩ := hi
  refine ⟨v 0, v 1, v 2, v 3, v 4, v 5, ?_, ?_⟩
  · by_contra! h
    exact hv' (by funext i; fin_cases i <;> simp [h])
  simp only [LinearMap.comp_apply, L, Fintype.linearCombination_apply, Fin.sum_univ_six] at hv
  exact hv

/-- Six simultaneous proposals surviving `loss = 5`, acting on both third- and fourth-order
brackets (`C1, C2, C3, C4` traceless). -/
def Six (U : Data K) (T : Block K) (r : K) : Prop :=
  ∀ (P1 P2 P3 P4 P5 P6 : Data K) (C1 C2 C3 C4 : Block K),
    traceless C1 → traceless C2 → traceless C3 → traceless C4 →
    ∃ (x1 x2 x3 x4 x5 x6 : K) (δ : Derivation ℚ K K),
      (x1 ≠ 0 ∨ x2 ≠ 0 ∨ x3 ≠ 0 ∨ x4 ≠ 0 ∨ x5 ≠ 0 ∨ x6 ≠ 0) ∧
      Evolves U δ (x1 • P1 + x2 • P2 + x3 • P3 + x4 • P4 + x5 • P5 + x6 • P6) ∧
      (δ r = 0 → ∀ i j, δ (T i j) = (x1 • C1 + x2 • C2 + x3 • C3 + x4 • C4) i j)

/-- Six-proposal third-order evolution surviving `loss = 5`. -/
def Free6 (U : Data K) : Prop :=
  ∀ P1 P2 P3 P4 P5 P6 : Data K,
    ∃ (x1 x2 x3 x4 x5 x6 : K) (δ : Derivation ℚ K K),
      (x1 ≠ 0 ∨ x2 ≠ 0 ∨ x3 ≠ 0 ∨ x4 ≠ 0 ∨ x5 ≠ 0 ∨ x6 ≠ 0) ∧
      Evolves U δ (x1 • P1 + x2 • P2 + x3 • P3 + x4 • P4 + x5 • P5 + x6 • P6)

lemma Six.plain {U : Data K} {T : Block K} {r : K} (h : Six U T r) : Free6 U := by
  intro P1 P2 P3 P4 P5 P6
  have ht : traceless (0 : Block K) := by simp [traceless]
  obtain ⟨x1, x2, x3, x4, x5, x6, δ, hn, hv, _⟩ := h P1 P2 P3 P4 P5 P6 0 0 0 0 ht ht ht ht
  exact ⟨x1, x2, x3, x4, x5, x6, δ, hn, hv⟩

/-- Geometric lifting of `Room ... 5` (`11 ≤ n`) to `Six` on `(info B k, blockT B k r, r)`. -/
theorem Six.lift {n q d : ℕ} {ν : Type} [Fintype ν] {p : Pol n q →+* K} {ξ : Fin n → K}
    {A : Adapter p ν} (B : Board A ξ d) (k : Bool) (r : K)
    {b c : Sym n K} {t : SymSlot n}
    (hn : 11 ≤ n) (hq : 0 < q) (h : Room A.mat ξ b c t 5) (hf : Slice.Freedom p ξ) :
    Six (info B k) (blockT B k r) r := by
  classical
  intro P1 P2 P3 P4 P5 P6 C1 C2 C3 C4 hC1 hC2 hC3 hC4
  have ht0 : traceless (0 : Block K) := by simp [traceless]
  obtain ⟨a1, ha1, ha1', ha1''⟩ := prescribe5 B k r h hn P1 hC1
  obtain ⟨a2, ha2, ha2', ha2''⟩ := prescribe5 B k r h hn P2 hC2
  obtain ⟨a3, ha3, ha3', ha3''⟩ := prescribe5 B k r h hn P3 hC3
  obtain ⟨a4, ha4, ha4', ha4''⟩ := prescribe5 B k r h hn P4 hC4
  obtain ⟨a5, ha5, ha5', ha5''⟩ := prescribe5 B k r h hn P5 ht0
  obtain ⟨a6, ha6, ha6', ha6''⟩ := prescribe5 B k r h hn P6 ht0
  let L := samples (brackets B) ∪ Finset.univ.biUnion (fun a => samples (nest B a))
  obtain ⟨O, ho, hs⟩ := h.control hq hf (fun f : ↥L => f.val)
  obtain ⟨x1, x2, x3, x4, x5, x6, hnz, hm⟩ :=
    six_comb O ho ⟨a1, ha1⟩ ⟨a2, ha2⟩ ⟨a3, ha3⟩ ⟨a4, ha4⟩ ⟨a5, ha5⟩ ⟨a6, ha6⟩
  obtain ⟨δ, hi, hδ⟩ := hs _ hm
  let v := x1 • a1 + x2 • a2 + x3 • a3 + x4 • a4 + x5 • a5 + x6 • a6
  have he (i j) : δ (B.omegaForm i j) = reads B v i j :=
    atSymbol_field (F := brackets B) (v := v) δ hi
      (fun f hm => hδ ⟨f, Finset.mem_union_left _ hm⟩) i j
  have hh : Evolves (info B k) δ (readData B k v) := by
    rw [← extract_info]
    exact ⟨fun _ => he _ _, fun _ _ => he _ _, fun _ => he _ _⟩
  have hu : readData B k v = x1 • P1 + x2 • P2 + x3 • P3 + x4 • P4 + x5 • P5 + x6 • P6 := by
    simp only [v, map_add, map_smul, ha1', ha2', ha3', ha4', ha5', ha6']
  rw [hu] at hh
  refine ⟨x1, x2, x3, x4, x5, x6, δ, hnz, hh, fun hr i j => ?_⟩
  have hv : readT B k r v = x1 • C1 + x2 • C2 + x3 • C3 + x4 • C4 := by
    simp only [v, map_add, map_smul, ha1'', ha2'', ha3'', ha4'', ha5'', ha6'', smul_zero, add_zero]
  rw [← hv]
  apply rateT B k r δ hr
  intro a
  exact atSymbol_field (F := nest B a) (v := v) δ hi
    (fun f hm => hδ ⟨f, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hm⟩)⟩)

/-- Four-parameter simultaneous `(B, T)` steering property at a simple stationary root (`loss = 5`). -/
def CanMove4 (B0 T0 : Block K) : Prop :=
  ∀ (B1 B2 B3 B4 T1 T2 T3 T4 : Block K),
    traceless T1 → traceless T2 → traceless T3 → traceless T4 →
    ∃ (δ : Derivation ℚ K K) (x y z w : K), (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ w ≠ 0) ∧
      (∀ i j, δ (B0 i j) = (x • B1 + y • B2 + z • B3 + w • B4) i j) ∧
      (∀ i j, δ (T0 i j) = (x • T1 + y • T2 + z • T3 + w • T4) i j)

/-- At a simple stationary root (`quadLine U r = 0` and `slope U r ≠ 0`) under `loss = 5`,
`Six` produces a 4-parameter simultaneous `(B, T)` evolution keeping `δ r = 0`. -/
theorem Six.joint {U : Data K} {T : Block K} {r : K} (h : Six U T r)
    (hz : ∀ i, quadLine U r i = 0) (hs : ∃ i, slope U r i ≠ 0)
    (B1 B2 B3 B4 T1 T2 T3 T4 : Block K)
    (h1 : traceless T1) (h2 : traceless T2) (h3 : traceless T3) (h4 : traceless T4) :
    ∃ (δ : Derivation ℚ K K) (x y z w : K), (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ w ≠ 0) ∧ δ r = 0 ∧
      Evolves U δ (x • adjust r B1 + y • adjust r B2 + z • adjust r B3 + w • adjust r B4) ∧
      ∀ i j, δ (T i j) = (x • T1 + y • T2 + z • T3 + w • T4) i j := by
  obtain ⟨i, hi⟩ := hs
  obtain ⟨x, y, z, w, u1, u2, δ, hn, hv, ht⟩ :=
    h (adjust r B1) (adjust r B2) (adjust r B3) (adjust r B4) (spike (nxt i)) (spike (prv i))
      T1 T2 T3 T4 h1 h2 h3 h4
  obtain ⟨hn', hp, hnp⟩ := cycle i
  have he := root_eq hv hz
  simp only [line_add, line_scale, spike_value, adjust_zero, mul_zero, zero_add] at he
  have hδ : δ r = 0 := by simpa [Mixed.unit, Ne.symm hn', Ne.symm hp, hi] using he i
  have hu1 : u1 = 0 := by simpa [hδ, Mixed.unit, hnp] using he (nxt i)
  have hu2 : u2 = 0 := by simpa [hδ, Mixed.unit, Ne.symm hnp] using he (prv i)
  subst u1 u2
  exact ⟨δ, x, y, z, w, by simpa using hn, hδ, by simpa using hv, ht hδ⟩

theorem canMove4_of_board {n q d : ℕ} {ν : Type} [Fintype ν] {p : Pol n q →+* K} {ξ : Fin n → K}
    {A : Adapter p ν} (B : Quadratic.Board A ξ d) (k : Bool) (r : K) {b c : Sym n K} {t : SymSlot n}
    (hn : 11 ≤ n) (hq : 0 < q) (h : Room A.mat ξ b c t 5) (hf : Slice.Freedom p ξ)
    (hz : ∀ i, quadLine (info B k) r i = 0) (hs : ∃ i, slope (info B k) r i ≠ 0) :
    CanMove4 (blockB B k r) (blockT B k r) := by
  intro B1 B2 B3 B4 T1 T2 T3 T4 h1 h2 h3 h4
  obtain ⟨δ, x, y, z, w, hnz, hr, hv, ht⟩ :=
    (Six.lift B k r hn hq h hf).joint hz hs B1 B2 B3 B4 T1 T2 T3 T4 h1 h2 h3 h4
  have hc := cross_change anti hv hr (by intro i; simp [adjust])
  refine ⟨δ, x, y, z, w, hnz, fun i j => ?_, ht⟩
  simpa only [blockB, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, adjust, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] using hc i j

end CoupledLoss5

/-! ### 4. Two-Vector `Many.motion` Rank Lower Bound (`rank ≥ 7` at `loss = 5, 11 ≤ n`) -/

section RankBound

variable {n q loss : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

/-- Symmetric rank-2 tensor `a ⊙ b` (`(a ⊙ b)_{ij} = a_i b_j + a_j b_i`). -/
def symProd (a b : Vec n K) : Sym n K :=
  fun s => Sym2.lift ⟨fun i j => a i * b j + a j * b i, fun i j => by ring⟩ s

omit [CharZero K] in
lemma contract_symProd (u a b : Vec n K) :
    Adapter.contract u (symProd a b) = (u ⬝ᵥ a) • b + (u ⬝ᵥ b) • a := by
  ext j
  simp only [Adapter.contract, LinearMap.coe_mk, AddHom.coe_mk, symProd, Sym2.lift_mk,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

omit [CharZero K] in
private lemma exists_dual_coord {v : Vec n K} (hv : v ≠ 0) :
    ∃ L : Vec n K →ₗ[K] K, L v = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  refine ⟨(v i)⁻¹ • LinearMap.proj i, ?_⟩
  simp [inv_mul_cancel₀ hi]

omit [CharZero K] in
private lemma exists_nonzero_in_ker {W : Submodule K (Vec n K)} {L : Vec n K →ₗ[K] K}
    (hW : 2 ≤ finrank K W) :
    ∃ v ∈ W, v ≠ 0 ∧ L v = 0 := by
  let f : W →ₗ[K] K := L.comp W.subtype
  have hr := f.finrank_range_add_finrank_ker
  have hle : finrank K (range f) ≤ 1 := by
    have := (range f).finrank_le
    rwa [finrank_self] at this
  have hker : 1 ≤ finrank K (LinearMap.ker f) := by omega
  have hne : LinearMap.ker f ≠ ⊥ := fun h0 => by
    rw [h0, finrank_bot] at hker
    omega
  obtain ⟨⟨v, hvW⟩, hvker, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨v, hvW, fun h => hv0 (Subtype.ext h), hvker⟩

omit [CharZero K] in
private lemma dual_vec_dot (L : Vec n K →ₗ[K] K) (x : Vec n K) :
    x ⬝ᵥ (fun i => L (unitRows K i)) = L x := by
  have hsum : ∑ i : Fin n, x i • unitRows K i = x := by
    ext j; simp [unitRows, Finset.sum_apply, Pi.single_apply, mul_ite]
  conv_rhs => rw [← hsum, map_sum]
  simp only [dotProduct, map_smul, smul_eq_mul]

/-- **Two-vector `Many.motion` rank lower bound**:
Under `Room M ξ b c t loss`, the symmetric contraction operator `Adapter.vary b` satisfies
`2 * n ≤ 2 * finrank K (range (Adapter.vary b)) + 4 + loss`.
In particular, at `loss = 5` and `11 ≤ n`, `7 ≤ finrank K (range (Adapter.vary b))`. -/
theorem rank_vary_ge_of_room (h : Room M ξ b c t loss) :
    2 * n ≤ 2 * finrank K (range (Adapter.vary b)) + 4 + loss := by
  by_cases hbig : n ≤ finrank K (range (Adapter.vary b)) + 2
  · omega
  push Not at hbig
  let K_b : Submodule K (Vec n K) := LinearMap.ker (Adapter.vary b)
  have hr_b := (Adapter.vary b).finrank_range_add_finrank_ker
  rw [finrank_pi, Fintype.card_fin] at hr_b
  have hKb : 3 ≤ finrank K K_b := by
    change finrank K (range (Adapter.vary b)) + finrank K K_b = n at hr_b
    omega
  obtain ⟨α₀, hα₀ξ⟩ := exists_dual_coord h.ne
  let K₁ : Submodule K (Vec n K) := K_b ⊓ LinearMap.ker α₀
  have hK₁ : 2 ≤ finrank K K₁ := by
    let f₀ : K_b →ₗ[K] K := α₀.comp K_b.subtype
    have hrf := f₀.finrank_range_add_finrank_ker
    have hle : finrank K (range f₀) ≤ 1 := by
      have := (range f₀).finrank_le; rwa [finrank_self] at this
    have hker : 2 ≤ finrank K (LinearMap.ker f₀) := by omega
    let e : LinearMap.ker f₀ →ₗ[K] K₁ :=
      (K_b.subtype.comp (LinearMap.ker f₀).subtype).codRestrict K₁ (fun x => ⟨x.1.2, x.2⟩)
    have hinj : Function.Injective e := fun x y hxy =>
      Subtype.ext (Subtype.ext (congrArg (fun z : K₁ => z.val) hxy))
    exact hker.trans (finrank_le_finrank_of_injective hinj)
  obtain ⟨v₁, hv₁K₁, hv₁ne, _⟩ := exists_nonzero_in_ker (L := (0 : Vec n K →ₗ[K] K)) hK₁
  have hv₁b : Adapter.contract v₁ b = 0 := hv₁K₁.1
  have hα₀v₁ : α₀ v₁ = 0 := hv₁K₁.2
  obtain ⟨β₁, hβ₁⟩ := exists_dual_coord hv₁ne
  let α₁ : Vec n K →ₗ[K] K := β₁ - (β₁ ξ) • α₀
  have hα₁ξ : α₁ ξ = 0 := by simp [α₁, hα₀ξ]
  have hα₁v₁ : α₁ v₁ = 1 := by simp [α₁, hβ₁, hα₀v₁]
  obtain ⟨v₂, hv₂K₁, hv₂ne, hα₁v₂⟩ := exists_nonzero_in_ker (L := α₁) hK₁
  have hv₂b : Adapter.contract v₂ b = 0 := hv₂K₁.1
  have hα₀v₂ : α₀ v₂ = 0 := hv₂K₁.2
  obtain ⟨β₂, hβ₂⟩ := exists_dual_coord hv₂ne
  let α₂ : Vec n K →ₗ[K] K := β₂ - (β₂ ξ) • α₀ - (β₂ v₁) • α₁
  have hα₂ξ : α₂ ξ = 0 := by simp [α₂, hα₀ξ, hα₁ξ]
  have hα₂v₁ : α₂ v₁ = 0 := by simp [α₂, hα₀v₁, hα₁v₁]
  have hα₂v₂ : α₂ v₂ = 1 := by simp [α₂, hβ₂, hα₀v₂, hα₁v₂]
  let a₁ : Vec n K := fun i => α₁ (unitRows K i)
  let a₂ : Vec n K := fun i => α₂ (unitRows K i)
  have hξa₁ : ξ ⬝ᵥ a₁ = 0 := (dual_vec_dot α₁ ξ).trans hα₁ξ
  have hξa₂ : ξ ⬝ᵥ a₂ = 0 := (dual_vec_dot α₂ ξ).trans hα₂ξ
  have hv₁a₁ : v₁ ⬝ᵥ a₁ = 1 := (dual_vec_dot α₁ v₁).trans hα₁v₁
  have hv₁a₂ : v₁ ⬝ᵥ a₂ = 0 := (dual_vec_dot α₂ v₁).trans hα₂v₁
  have hv₂a₁ : v₂ ⬝ᵥ a₁ = 0 := (dual_vec_dot α₁ v₂).trans hα₁v₂
  have hv₂a₂ : v₂ ⬝ᵥ a₂ = 1 := (dual_vec_dot α₂ v₂).trans hα₂v₂
  let f : Source ξ →ₗ[K] (Vec n K × Vec n K) :=
    ((Adapter.contract v₁).prod (Adapter.contract v₂)).domRestrict (Source ξ)
  let G : (Vec n K × Vec n K) →ₗ[K] (K × K × K) :=
    (Adapter.scalar ξ).comp (LinearMap.fst K (Vec n K) (Vec n K)) |>.prod
      (((Adapter.scalar ξ).comp (LinearMap.snd K (Vec n K) (Vec n K))).prod
        (((Adapter.scalar v₂).comp (LinearMap.fst K (Vec n K) (Vec n K))) -
          ((Adapter.scalar v₁).comp (LinearMap.snd K (Vec n K) (Vec n K)))))
  have hker_le : LinearMap.ker G ≤ range f := by
    rintro ⟨w₁, w₂⟩ hw
    have hw1 : ξ ⬝ᵥ w₁ = 0 := congrArg Prod.fst hw
    have hw2 : ξ ⬝ᵥ w₂ = 0 := congrArg (fun p => p.2.1) hw
    have hsym : v₂ ⬝ᵥ w₁ - v₁ ⬝ᵥ w₂ = 0 := congrArg (fun p => p.2.2) hw
    have hsym' : v₂ ⬝ᵥ w₁ = v₁ ⬝ᵥ w₂ := sub_eq_zero.mp hsym
    let c11 : K := v₁ ⬝ᵥ w₁
    let c12 : K := v₂ ⬝ᵥ w₁
    let c22 : K := v₂ ⬝ᵥ w₂
    let y : Sym n K :=
      symProd a₁ w₁ + symProd a₂ w₂ -
      ((2 : K)⁻¹ * c11) • symProd a₁ a₁ -
      c12 • symProd a₁ a₂ -
      ((2 : K)⁻¹ * c22) • symProd a₂ a₂
    have hyξ : Adapter.contract ξ y = 0 := by
      simp only [y, map_sub, map_add, map_smul, contract_symProd, hξa₁, hξa₂, hw1, hw2,
        zero_smul, add_zero, smul_zero, sub_self]
    have hyv₁ : Adapter.contract v₁ y = w₁ := by
      simp only [y, map_sub, map_add, map_smul, contract_symProd, hv₁a₁, hv₁a₂,
        show v₁ ⬝ᵥ w₁ = c11 from rfl, show v₁ ⬝ᵥ w₂ = c12 from hsym'.symm]
      ext j
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h2 : (2 : K) ≠ 0 := two_ne_zero
      field_simp [h2]
      ring
    have hyv₂ : Adapter.contract v₂ y = w₂ := by
      simp only [y, map_sub, map_add, map_smul, contract_symProd, hv₂a₁, hv₂a₂,
        show v₂ ⬝ᵥ w₁ = c12 from rfl, show v₂ ⬝ᵥ w₂ = c22 from rfl]
      ext j
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h2 : (2 : K) ≠ 0 := two_ne_zero
      field_simp [h2]
      ring
    exact ⟨⟨y, hyξ⟩, Prod.ext hyv₁ hyv₂⟩
  let Smap : (range (Adapter.vary b) × range (Adapter.vary b) × K) →ₗ[K] (Vec n K × Vec n K) := {
    toFun := fun p => (p.1.val + p.2.2 • Adapter.contract v₁ c,
      p.2.1.val + p.2.2 • Adapter.contract v₂ c)
    map_add' := fun x y => by
      ext i <;> simp [add_smul] <;> ring
    map_smul' := fun r x => by
      ext i <;> simp [smul_add, mul_smul]
  }
  have hmot : finrank K (range f) ≤ finrank K (range Smap) + loss := by
    apply h.motion f (range Smap) 1 0
    intro x hshift
    obtain ⟨δ, hi, _, ⟨u, v, hy⟩, _⟩ := hshift
    have h1 := congrArg (Adapter.contract v₁) hy
    have h2 := congrArg (Adapter.contract v₂) hy
    simp only [map_add, map_smul, map_sub, one_smul, hv₁b, hv₂b, smul_zero, zero_add,
      derivative_contract δ hv₁b, derivative_contract δ hv₂b] at h1 h2
    refine ⟨(⟨Adapter.vary b (δ ∘ v₁), ⟨δ ∘ v₁, rfl⟩⟩,
      ⟨Adapter.vary b (δ ∘ v₂), ⟨δ ∘ v₂, rfl⟩⟩, -v), ?_⟩
    apply Prod.ext
    · change Adapter.vary b (δ ∘ v₁) + (-v) • Adapter.contract v₁ c = Adapter.contract v₁ x.val
      rw [neg_smul, h1]; abel
    · change Adapter.vary b (δ ∘ v₂) + (-v) • Adapter.contract v₂ c = Adapter.contract v₂ x.val
      rw [neg_smul, h2]; abel
  have hG_rk := G.finrank_range_add_finrank_ker
  have hG_rng : finrank K (range G) ≤ 3 := by
    have := (range G).finrank_le
    simpa [finrank_prod, finrank_self] using this
  have hdom : finrank K (Vec n K × Vec n K) = 2 * n := by
    rw [finrank_prod, finrank_pi, Fintype.card_fin]; omega
  rw [hdom] at hG_rk
  have hS_le : finrank K (range Smap) ≤ 2 * finrank K (range (Adapter.vary b)) + 1 := by
    have := Smap.finrank_range_le
    rw [finrank_prod, finrank_prod, finrank_self] at this
    omega
  have hker_f : finrank K (LinearMap.ker G) ≤ finrank K (range f) :=
    Submodule.finrank_mono hker_le
  omega

/-- Under `Room M ξ b c t 5` and `11 ≤ n`, `Adapter.vary b` has rank at least `7`. -/
theorem rank_vary_ge_seven_room5 (h : Room M ξ b c t 5) (hn : 11 ≤ n) :
    7 ≤ finrank K (range (Adapter.vary b)) := by
  have := rank_vary_ge_of_room h
  omega

omit [CharZero K] in
private lemma range_vary_smul {α : K} (hα : α ≠ 0) (u : Sym n K) :
    range (Adapter.vary (α • u)) = range (Adapter.vary u) := by
  ext w
  simp only [LinearMap.mem_range]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨α • x, ?_⟩
    ext j
    have := congrFun hx j
    simp only [Adapter.vary, Adapter.contract, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
      smul_eq_mul] at this ⊢
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => by ring
  · rintro ⟨x, hx⟩
    refine ⟨α⁻¹ • x, ?_⟩
    ext j
    have := congrFun hx j
    simp only [Adapter.vary, Adapter.contract, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
      smul_eq_mul] at this ⊢
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => by field_simp [hα]

/-- Under `Room A.mat ξ b c t 5` and `11 ≤ n`, EVERY nonzero linear combination
`α • B.vec k + β • B.vec (!k)` has symmetric-operator rank at least `5` (in fact `≥ 7`). -/
theorem rank_vary_comb_ge_five {d : ℕ} {A : Adapter p ν} (B : Board A ξ d) (k : Bool)
    (h : Room A.mat ξ b c t 5) (hn : 11 ≤ n) {α β : K} (hne : α ≠ 0 ∨ β ≠ 0) :
    5 ≤ finrank K (range (Adapter.vary (α • B.vec k + β • B.vec (!k)))) := by
  by_cases hα : α = 0
  · have hβ : β ≠ 0 := hne.resolve_left (not_not.mpr hα)
    rw [hα, zero_smul, zero_add, range_vary_smul hβ]
    have hmem : member B (!k) 0 = B.vec (!k) := by simp [member]
    have h7 := rank_vary_ge_seven_room5 (member_room5 B (!k) 0 h) hn
    rw [hmem] at h7
    omega
  · let r : K := -β / α
    have hcomb : α • B.vec k + β • B.vec (!k) = α • member B k r := by
      ext s
      simp only [member, r, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hα]
      ring
    rw [hcomb, range_vary_smul hα]
    have h7 := rank_vary_ge_seven_room5 (member_room5 B k r h) hn
    omega

end RankBound

end Gromov.CurvedNonlinear.Eleven
end
