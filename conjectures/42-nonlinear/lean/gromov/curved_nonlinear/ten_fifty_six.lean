module

public import gromov.curved.coupled.exclude
public import gromov.curved.layer.boundary
public import gromov.curved.torsion.boundary
public import gromov.curved.orbit.boundary

@[expose] public section

/-! # Gromov 42 at `10 → 56` (`loss = 4`): Prescribing, Coupled Brackets, and Layer Annihilation

At the first open dimension pair `10 → 56` (`n = 10, q = 56, slots 10 = 55, r = q - slots n = 1`),
the nullity-2 normal-matrix rank budget satisfies `n + 2 * slots n = 120 ≤ 2 * (q + 2) + 4` and
`n = 10 < 3 * (r + 3) = 12`, giving a `Many.Room` with `loss = 4` (one step beyond `9 → 46`'s
`loss = 3`).

This module establishes three main results at `loss = 4` (`10 ≤ n`, covering `10 → 56`):
1. **Full Loss-4 Prescribing (`prescribe4`)**: the complete third- and fourth-order prescribing
   machinery (`five4`, `steer4`, `raw_data4`, `single_independent4`, `project4`, `have_dyad4`,
   `image_eq4`, `prescribe4`) lifts verbatim from `loss = 3, 9 ≤ n` to `loss = 4, 10 ≤ n`.
2. **Loss-4 Coupled Brackets (`Five`, `Free5`, `PlanarDegenerate`)**: with 5 simultaneous
   proposals surviving `loss = 4`, we prove `Free5.simple` (no repeated roots), `Free5.diverge`
   (no collinear quadratic line under `Identity`), `Free5.not_onto` (quartic Vandermonde at
   `0, 1, -1, 2, -2`), `Free5.planar_of_identity` (every varying-ratio obstruction must collapse
   into a 2-plane `PlanarDegenerate`), and `Five.joint` (3-parameter simultaneous `(B, T)` motion
   at stationary roots).
3. **Complete Loss-4 `Layer` Annihilation at `10 → 56` (`layer_killed_loss4`)**: using `extra = 3`
   (4 simultaneous proposals: two disjoint-support `{0, 1}` Layer directions plus two spikes), we
   prove a kernel-verified (`decide` on `ℤ[r]` and `ℤ`, zero `native_decide`) unimodular
   elimination along the entire projective pencil `ℙ¹`, proving:
   - `layer_killed_loss4`: for every `ResidualPoint4 B` at `10 ≤ n` with `Orbit.Root (info B false)`,
     `(Torsion.entries B)^2 ≤ Torsion.localAnn (eval₂Hom p ξ)`;
   - `no_symplectic_isotropic_residual4`: every such `ResidualPoint4 B` at `10 → 56` must have
     `Torsion.Degenerate B.omegaForm` (ruling out any symplectic isotropic persistent obstruction).
-/

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.TenFiftySix

open Gromov.Curved.Conormal
open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets MvPolynomial
open Many Mixed Coupled
open Pencil (raw reads brackets atSymbol_field samples)
open SymbolPair (Value Hidden)

/-! ### 1. Full Loss-4 Prescribing at `10 ≤ n` (`10 → 56`) -/

section Prescribe4

variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)

/-- Arithmetic check showing `10 → 56` fits inside `Many.room (loss := 4)`. -/
lemma room4_of_ten_fifty_six {ν' : Type} [Fintype ν'] {p' : Pol 10 56 →+* K} {ξ' : Fin 10 → K}
    {A' : Adapter p' ν'} {b' c' : Sym 10 K} {t' : SymSlot 10}
    (h : Pairing A'.mat ξ' b' c' t') (hc : Adapter.contract ξ' c' = 0)
    (hz : ξ' ≠ 0) (hf : FixedBudget 10 A'.mat ξ') :
    Room A'.mat ξ' b' c' t' 4 :=
  Many.room (loss := 4) (by decide) (by decide) (by decide) h hc hz hf

/-- With `loss = 4` and `10 ≤ n`, at least five momentum gradients remain independent. -/
theorem five4 (F : Frame M ξ) (h : Room M ξ b c t 4) (hn : 10 ≤ n) :
    5 ≤ finrank K (F.space b c) := by
  let L := Fintype.linearCombination K (F.gradients b c)
  by_cases hi : Function.Injective L
  · change 5 ≤ finrank K (range L)
    rw [finrank_range_of_inj hi, finrank_pi, Fintype.card_fin]
    decide
  have hh := Many.rank_if F h (by omega) hi
  omega

/-- With `loss = 4` and `10 ≤ n`, every skew 6×6 bracket perturbation is realizable in `Pencil.space B`. -/
theorem steer4 (h : Room A.mat ξ b c t 4) (hn : 10 ≤ n)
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
  apply weights_zero (skew_zero B.v (five4 B.F (Many.change_basis B h) hn) (weights_skew L) ?_) hs
  intro i
  obtain ⟨a, rfl | rfl⟩ := columns i
  · exact (hh a).1
  · exact (hh a).2

/-- With `loss = 4` and `10 ≤ n`, any third-order cubic response `U : Data K` is realizable in `raw A`. -/
theorem raw_data4 (k : Bool) (hn : 10 ≤ n) (h : Room A.mat ξ b c t 4) (U : Data K) :
    ∃ v ∈ raw A, readData B k v = U := by
  obtain ⟨v, hv, he⟩ := steer4 B h hn (pack_skew k U)
  exact ⟨v, hv, (congrArg (extract k) he).trans (extract_pack k U)⟩

lemma one_absorb4 (F : Frame M ξ) (h : Room M ξ b c t 4) {a : H → K}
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

theorem single_independent4 (F : Frame M ξ) (h : Room M ξ b c t 4) (hn : 10 ≤ n) {a : H → K}
    (he : Adapter.contract (F.combine a) b = 0) : a = 0 := by
  by_contra ha
  obtain ⟨u, hu, hu'⟩ := Many.independent F h (by omega) ha
  have hk : finrank K (LinearMap.ker (Adapter.scalar ξ)) ≤
      finrank K (range (singleSpace F b c a)) + 4 := by
    let g := (Adapter.contract (F.combine a)).domRestrict (Source ξ)
    have hg : LinearMap.ker (Adapter.scalar ξ) ≤ range g := fun w hw => move_ortho hu hu' hw
    apply (Submodule.finrank_mono hg).trans
    apply h.motion g _ 1 0
    intro y hm
    simpa only [g, one_smul, zero_smul, LinearMap.domRestrict_apply] using one_absorb4 F h he hm
  have hr := (Adapter.scalar ξ).finrank_range_add_finrank_ker
  have hu := (range (Adapter.scalar ξ)).finrank_le
  rw [finrank_self] at hu
  rw [finrank_pi, Fintype.card_fin] at hr
  have hc := hk.trans (Nat.add_le_add_right (singleSpace F b c a).finrank_range_le _)
  rw [finrank_prod, finrank_pi, Fintype.card_fin, finrank_self] at hc
  omega

lemma project4 (F : Frame M ξ) (h : Room M ξ b c t 4) (hn : 10 ≤ n) :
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
    apply single_independent4 F h hn
    apply dotProduct_eq_zero
    intro x
    have hx : L (projection F b x) ∈ (range (projection F b)).map L := ⟨_, ⟨x, rfl⟩, rfl⟩
    rw [hz, Submodule.mem_bot, he] at hx
    change Adapter.vary b (F.combine a) ⬝ᵥ x = 0
    simp only [Frame.combine, map_sum, map_smul, sum_dotProduct, smul_dotProduct, smul_eq_mul]
    simpa only [projection, LinearMap.pi_apply, Adapter.scalar, LinearMap.coe_mk, AddHom.coe_mk,
      mul_comm] using hx
  exact hl (by simp [he, ha])

theorem member_room4 (k : Bool) (r : K) (h : Room A.mat ξ b c t 4) :
    Room A.mat ξ (member B k r) (B.vec (!k)) (B.tag k) 4 := by
  have hc : B.vec (!k) (B.tag k) = 0 := by cases k <;> simp [B.tags]
  have hl : B.vec (!k) ≠ 0 := by
    intro he
    have hu := B.tags (!k) (!k)
    rw [he, Pi.zero_apply, ite_eq_left rfl] at hu
    exact B.determinant hu.symm
  exact ⟨⟨by simp [member, mulVec_sub, mulVec_smul, B.normal], B.normal _,
    by simp [member, B.kills], pivot B k r, hc, hl, .inl (B.kills _)⟩,
    B.kills _, h.ne, h.sizes, h.fixed⟩

theorem have_dyad4 (k : Bool) (r : K) (m : H) (h : Room A.mat ξ b c t 4) (hn : 10 ≤ n) (v : H → K) :
    dyad m v ∈ attainable B k r := by
  obtain ⟨w, rfl⟩ := project4 B.F (member_room4 B k r h) hn v
  have hb : member B k r ≠ 0 := fun he => pivot B k r (congrFun he _)
  exact remove_quad m B.F h.ne hb _ (from_integral B k r m (by omega)) w

theorem image_eq4 (k : Bool) (r : K) (h : Room A.mat ξ b c t 4) (hn : 10 ≤ n) {T : Block K} :
    T ∈ attainable B k r ↔ traceless T := by
  constructor
  · rintro ⟨v, ⟨hv, _⟩, rfl⟩
    exact read_trace B k r hv
  · exact generate _ (fun m => have_dyad4 B k r m h hn)

/-- **Full Loss-4 Simultaneous Prescribing (`10 ≤ n`, covering `10 → 56`)**:
Every third-order data `U : Data K` and every traceless fourth-order block `T : Block K` are
simultaneously realizable by a variation `v ∈ raw A`. -/
theorem prescribe4 (k : Bool) (r : K) (h : Room A.mat ξ b c t 4) (hn : 10 ≤ n) (U : Data K)
    {T : Block K} (ht : traceless T) :
    ∃ v ∈ raw A, readData B k v = U ∧ readT B k r v = T := by
  obtain ⟨v, hv, he⟩ := raw_data4 B k hn h U
  have hd : traceless (T - readT B k r v) := by
    have hh := read_trace B k r hv
    simp only [traceless, Pi.sub_apply] at ht hh ⊢
    linear_combination ht - hh
  obtain ⟨w, ⟨hw, hw'⟩, hw''⟩ := (image_eq4 B k r h hn).mpr hd
  refine ⟨v + w, (raw A).add_mem hv hw, ?_, ?_⟩
  · rw [map_add, he, LinearMap.mem_ker.mp hw', add_zero]
  · rw [map_add, hw'', add_sub_cancel]

end Prescribe4

/-! ### 2. Loss-4 Coupled Brackets (`Five`, `Free5`, and `PlanarDegenerate`) -/

section CoupledLoss4

variable {K : Type} [Field K] [CharZero K]

omit [CharZero K] in
lemma five_comb {n : ℕ} {E : Type} [AddCommGroup E] [Module K E]
    (O : E →ₗ[K] (Fin n → K)) (ho : finrank K (range O) ≤ 4) (a b c d e : E) :
    ∃ x y z w u : K, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ w ≠ 0 ∨ u ≠ 0) ∧
      O (x • a + y • b + z • c + w • d + u • e) = 0 := by
  let L : (Fin 5 → K) →ₗ[K] E := Fintype.linearCombination K ![a, b, c, d, e]
  have hi : ¬ Function.Injective (O.comp L) := by
    intro hi
    have hh := Submodule.finrank_mono (LinearMap.range_comp_le_range L O)
    rw [finrank_range_of_inj hi, finrank_pi, Fintype.card_fin] at hh
    omega
  rw [injective_iff_map_eq_zero] at hi
  push Not at hi
  obtain ⟨v, hv, hv'⟩ := hi
  refine ⟨v 0, v 1, v 2, v 3, v 4, ?_, ?_⟩
  · by_contra! h
    exact hv' (by funext i; fin_cases i <;> simp [h])
  simp only [LinearMap.comp_apply, L, Fintype.linearCombination_apply, Fin.sum_univ_five] at hv
  exact hv

/-- Five simultaneous proposals surviving `loss = 4`, acting on both third- and fourth-order
brackets (`C, D, E` traceless). -/
def Five (U : Data K) (T : Block K) (r : K) : Prop :=
  ∀ (P Q R S W : Data K) (C D E : Block K), traceless C → traceless D → traceless E →
    ∃ (x y z w u : K) (δ : Derivation ℚ K K),
      (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ w ≠ 0 ∨ u ≠ 0) ∧
      Evolves U δ (x • P + y • Q + z • R + w • S + u • W) ∧
      (δ r = 0 → ∀ i j, δ (T i j) = (x • C + y • D + z • E) i j)

/-- Five-proposal third-order evolution surviving `loss = 4`. -/
def Free5 (U : Data K) : Prop :=
  ∀ P Q R S W : Data K,
    ∃ (x y z w u : K) (δ : Derivation ℚ K K),
      (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ w ≠ 0 ∨ u ≠ 0) ∧
      Evolves U δ (x • P + y • Q + z • R + w • S + u • W)

lemma Five.plain {U : Data K} {T : Block K} {r : K} (h : Five U T r) : Free5 U := by
  intro P Q R S W
  have ht : traceless (0 : Block K) := by simp [traceless]
  obtain ⟨x, y, z, w, u, δ, hn, hv, _⟩ := h P Q R S W 0 0 0 ht ht ht
  exact ⟨x, y, z, w, u, δ, hn, hv⟩

/-- Geometric lifting of `Room ... 4` (`10 ≤ n`) to `Five` on `(info B k, blockT B k r, r)`. -/
theorem Five.lift {n q d : ℕ} {ν : Type} [Fintype ν] {p : Pol n q →+* K} {ξ : Fin n → K}
    {A : Adapter p ν} (B : Board A ξ d) (k : Bool) (r : K)
    {b c : Sym n K} {t : SymSlot n}
    (hn : 10 ≤ n) (hq : 0 < q) (h : Room A.mat ξ b c t 4) (hf : Slice.Freedom p ξ) :
    Five (info B k) (blockT B k r) r := by
  classical
  intro P Q R S W C D E hC hD hE
  have ht0 : traceless (0 : Block K) := by simp [traceless]
  obtain ⟨a1, ha1, ha1', ha1''⟩ := prescribe4 B k r h hn P hC
  obtain ⟨a2, ha2, ha2', ha2''⟩ := prescribe4 B k r h hn Q hD
  obtain ⟨a3, ha3, ha3', ha3''⟩ := prescribe4 B k r h hn R hE
  obtain ⟨a4, ha4, ha4', ha4''⟩ := prescribe4 B k r h hn S ht0
  obtain ⟨a5, ha5, ha5', ha5''⟩ := prescribe4 B k r h hn W ht0
  let L := samples (brackets B) ∪ Finset.univ.biUnion (fun a => samples (nest B a))
  obtain ⟨O, ho, hs⟩ := h.control hq hf (fun f : ↥L => f.val)
  obtain ⟨x, y, z, w, u, hnz, hm⟩ :=
    five_comb O ho ⟨a1, ha1⟩ ⟨a2, ha2⟩ ⟨a3, ha3⟩ ⟨a4, ha4⟩ ⟨a5, ha5⟩
  obtain ⟨δ, hi, hδ⟩ := hs _ hm
  let v := x • a1 + y • a2 + z • a3 + w • a4 + u • a5
  have he (i j) : δ (B.omegaForm i j) = reads B v i j :=
    atSymbol_field (F := brackets B) (v := v) δ hi
      (fun f hm => hδ ⟨f, Finset.mem_union_left _ hm⟩) i j
  have hh : Evolves (info B k) δ (readData B k v) := by
    rw [← extract_info]
    exact ⟨fun _ => he _ _, fun _ _ => he _ _, fun _ => he _ _⟩
  have hu : readData B k v = x • P + y • Q + z • R + w • S + u • W := by
    simp only [v, map_add, map_smul, ha1', ha2', ha3', ha4', ha5']
  rw [hu] at hh
  refine ⟨x, y, z, w, u, δ, hnz, hh, fun hr i j => ?_⟩
  have hv : readT B k r v = x • C + y • D + z • E := by
    simp only [v, map_add, map_smul, ha1'', ha2'', ha3'', ha4'', ha5'', smul_zero, add_zero]
  rw [← hv]
  apply rateT B k r δ hr
  intro a
  exact atSymbol_field (F := nest B a) (v := v) δ hi
    (fun f hm => hδ ⟨f, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hm⟩)⟩)

/-- **No repeated roots at `loss = 4`**: `Free5 U` rules out `quadLine U r = 0 ∧ slope U r = 0`. -/
theorem Free5.simple {U : Data K} {r : K} (h : Free5 U) (hz : ∀ i, quadLine U r i = 0) :
    ∃ i, slope U r i ≠ 0 := by
  by_contra! h0
  have hpair (m1 m2 : H) (hne : m1 ≠ m2) :
      ∃ w u c : K, (w ≠ 0 ∨ u ≠ 0) ∧
        ∀ j, w * unit m1 j + u * unit m2 j + c * U.2.2 j = 0 := by
    obtain ⟨x, y, z, w, u, δ, hn, hv⟩ :=
      h (spike 0) (spike 1) (spike 2) (adjust r (arrow (unit m1))) (adjust r (arrow (unit m2)))
    have he := root_eq hv hz
    simp only [line_add, line_scale, spike_value, adjust_zero, h0, mul_zero, add_zero] at he
    have hx : x = 0 := by simpa [Mixed.unit] using he 0
    have hy : y = 0 := by simpa [Mixed.unit] using he 1
    have hZ : z = 0 := by simpa [Mixed.unit] using he 2
    subst x y z
    simp only [zero_smul, add_zero, zero_add] at hv
    refine ⟨w, u, 2 * δ r, by simpa using hn, fun j => ?_⟩
    have h2 : δ 2 = 0 := by rw [one_add_one_eq_two.symm]; simp
    have ha := congrArg δ (h0 j)
    simp only [Mixed.slope, map_zero, map_add, hv.ax, Derivation.leibniz, smul_eq_mul, hv.2.2,
      Prod.fst_add, Prod.snd_add, Prod.smul_snd, Prod.smul_fst, adjust, axial_add, axial_scale,
      axial_arrow, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, h2, mul_zero, add_zero, zero_add] at ha
    linear_combination ha
  have hkill (m1 m2 m3 : H) (h12 : m1 ≠ m2) (h13 : m1 ≠ m3) (h23 : m2 ≠ m3) : U.2.2 m3 = 0 := by
    obtain ⟨w, u, c, hwu, he⟩ := hpair m1 m2 h12
    have hc : c ≠ 0 := by
      intro hc0
      have h1 := he m1; have h2 := he m2
      simp [hc0, Mixed.unit, h12, h12.symm] at h1 h2
      exact hwu.elim (fun hw => hw h1) (fun hu => hu h2)
    have h3 := he m3
    simp [Mixed.unit, h13.symm, h23.symm, hc] at h3
    exact h3
  have hz0 : U.2.2 0 = 0 := hkill 1 2 0 (by decide) (by decide) (by decide)
  have hz1 : U.2.2 1 = 0 := hkill 0 2 1 (by decide) (by decide) (by decide)
  have hz2 : U.2.2 2 = 0 := hkill 0 1 2 (by decide) (by decide) (by decide)
  obtain ⟨w, u, c, hwu, he⟩ := hpair 0 1 (by decide)
  have h1 := he 0; have h2 := he 1
  simp [hz0, hz1, Mixed.unit] at h1 h2
  exact hwu.elim (fun hw => hw h1) (fun hu => hu h2)

/-- **No collinear quadratic line at `loss = 4`**: under `Free5 U` and `Identity U`, a nonzero
constant term `U.1 i ≠ 0` forces `quadLine U y` not to stay proportional to `U.1`. -/
theorem Free5.diverge {U : Data K} (h : Free5 U) (hz : Coupled.Identity U)
    {i : H} (hi : U.1 i ≠ 0) :
    ∃ j y, U.1 i * quadLine U y j - U.1 j * quadLine U y i ≠ 0 := by
  by_contra! hcol
  obtain ⟨x, y, z, w, u, δ, hn, hv⟩ :=
    h (0, 0, unit (nxt i)) (0, 0, unit (prv i))
      (0, arrow (unit (nxt i)), 0) (0, arrow (unit (prv i)), 0)
      (couple (unit i) (unit i))
  have h0 (k : H) : δ (U.1 k) = 0 := by simp [hv.1, couple]
  have ha0 (k : H) : axial (0 : Block K) k = 0 := sub_self _
  have hca (k : H) : axial (couple (unit (K := K) i) (unit (K := K) i)).2.1 k = 0 := by
    simp only [couple, axial]; ring
  obtain ⟨hn', hp, hnp⟩ := cycle i
  have he (j : H) (t : K) := congrArg δ (hcol j t)
  have h1 := he (nxt i) 1
  have h2 := he (nxt i) (-1)
  have h3 := he (prv i) 1
  have h4 := he (prv i) (-1)
  simp only [map_sub, map_zero, Derivation.leibniz, smul_eq_mul, h0, hv.line, map_neg,
    Derivation.map_one_eq_zero, neg_zero, zero_mul, mul_zero, add_zero] at h1 h2 h3 h4
  simp only [quadLine, mul_zero, add_zero, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, axial_add, axial_scale, axial_arrow, ha0, hca,
    Pi.add_apply, Pi.smul_apply, Pi.zero_apply, zero_add] at h1 h2 h3 h4
  simp only [couple] at h1 h2 h3 h4
  simp [Mixed.unit, hnp, Ne.symm hn', Ne.symm hp, Ne.symm hnp] at h1 h2 h3 h4
  replace h1 : z + x = 0 := h1.resolve_left hi
  replace h2 : -z + x = 0 := h2.resolve_left hi
  replace h3 : w + y = 0 := h3.resolve_left hi
  replace h4 : -w + y = 0 := h4.resolve_left hi
  have hx : x = 0 := by linear_combination (h1 + h2) / 2
  have hy : y = 0 := by linear_combination (h3 + h4) / 2
  have hz' : z = 0 := by linear_combination (h1 - h2) / 2
  have hw : w = 0 := by linear_combination (h3 - h4) / 2
  subst x y z w
  simp only [zero_smul, zero_add] at hv
  have hu : u ≠ 0 := by simpa using hn
  have hq0 (j : H) : δ (quadLine U 0 j) = 0 := by
    rw [hv.line]
    simp only [line_scale, couple_zero, map_zero, mul_zero, add_zero, zero_mul]
  have htest := test_field hv hq0
  rw [hz 0, map_zero] at htest
  simp only [Prod.smul_snd, Prod.smul_fst, test_scale, couple_test, pairing_unit, quadLine,
    zero_mul, add_zero] at htest
  have h2ne : (2 : K) ≠ 0 := two_ne_zero
  have hprod : 2 * u * (U.1 i * U.1 i) = 0 := by linear_combination -htest
  have hsq : U.1 i * U.1 i ≠ 0 := mul_ne_zero hi hi
  exact mul_ne_zero (mul_ne_zero h2ne hu) hsq hprod

/-- All vectors `quadLine U t` (`U.1, axial U.2.1, U.2.2`) collapse into a single 2-plane. -/
def PlanarDegenerate (U : Data K) : Prop :=
  ∃ v : H → K, v ≠ 0 ∧ ∀ t : K, pairing v (quadLine U t) = 0

/-- **Quartic Vandermonde Exclusion at `loss = 4`**: under `Free5 U` and `Identity U`, the linear
map `Coupled.compute U` cannot be surjective (5 symmetric products give a quartic vanishing at
`0, 1, -1, 2, -2`). -/
theorem Free5.not_onto {U : Data K} (h : Free5 U) (hz : Coupled.Identity U) :
    ¬ Function.Surjective (Coupled.compute U) := by
  intro hsurj
  obtain ⟨a, ha⟩ := hsurj ![1, 0, 0]
  obtain ⟨b, hb⟩ := hsurj ![0, 1, 0]
  obtain ⟨c, hc⟩ := hsurj ![0, 0, 1]
  have hp (t : K) : pairing a (quadLine U t) = 1 ∧ pairing b (quadLine U t) = t ∧
      pairing c (quadLine U t) = t ^ 2 := by
    have he (v : H → K) : pairing v (quadLine U t) =
        Coupled.compute U v 0 + t * Coupled.compute U v 1 + t ^ 2 * Coupled.compute U v 2 := by
      simp [Coupled.compute, pairing, quadLine]; ring
    rw [he, he, he, ha, hb, hc]; simp
  obtain ⟨x, y, z, w, u, δ, hn, hv⟩ :=
    h (couple a a) (couple a b) (couple a c) (couple b c) (couple c c)
  have he (t : K) (ht : δ t = 0) : x + y * t + z * t ^ 2 + w * t ^ 3 + u * t ^ 4 = 0 := by
    have hq (j : H) : δ (quadLine U t j) = 0 := by
      rw [hv.line, ht]
      simp only [line_add, line_scale, couple_zero, mul_zero, add_zero, zero_mul]
    have hh := test_field hv hq
    rw [hz t, map_zero] at hh
    simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, test_add, test_scale,
      couple_test, (hp t).1, (hp t).2.1, (hp t).2.2] at hh
    linear_combination -hh / 2
  have h2 : δ (2 : K) = 0 := by rw [one_add_one_eq_two.symm]; simp
  have h0 := he 0 (by simp)
  have h1 := he 1 (by simp)
  have hm1 := he (-1) (by simp)
  have hp2 := he 2 h2
  have hm2 := he (-2) (by rw [map_neg, h2, neg_zero])
  have hx : x = 0 := by simpa using h0
  have hy : y = 0 := by linear_combination (4 * (h1 - hm1) - (hp2 - hm2) / 2) / 6
  have hz' : z = 0 := by linear_combination (4 * (h1 + hm1) - (hp2 + hm2) / 4 - 15 * h0 / 2) / 6
  have hw : w = 0 := by linear_combination ((hp2 - hm2) / 2 - (h1 - hm1)) / 6
  have hu : u = 0 := by linear_combination ((hp2 + hm2) / 4 - (h1 + hm1) + 3 * h0 / 2) / 6
  simp [hx, hy, hz', hw, hu] at hn

/-- **Planar Collapse Theorem at `loss = 4`**: under `Free5 U` and `Identity U`, all three vectors
`U.1, axial U.2.1, U.2.2` are forced into a common 2-plane (`PlanarDegenerate U`). -/
theorem Free5.planar_of_identity {U : Data K} (h : Free5 U) (hz : Coupled.Identity U) :
    PlanarDegenerate U := by
  have hns : ¬ Function.Surjective (Coupled.compute U) := h.not_onto hz
  have hni : ¬ Function.Injective (Coupled.compute U) :=
    mt LinearMap.injective_iff_surjective.mp hns
  rw [injective_iff_map_eq_zero] at hni
  push Not at hni
  obtain ⟨v, hv, hne⟩ := hni
  refine ⟨v, hne, fun t => ?_⟩
  have h0 : pairing v U.1 = 0 := congrFun hv 0
  have h1 : pairing v (axial U.2.1) = 0 := congrFun hv 1
  have h2 : pairing v U.2.2 = 0 := congrFun hv 2
  have hlin : pairing v (quadLine U t) =
      pairing v U.1 + t * pairing v (axial U.2.1) + t ^ 2 * pairing v U.2.2 := by
    simp [pairing, quadLine]; ring
  rw [hlin, h0, h1, h2]; ring

/-- At `loss = 4` (`10 ≤ n`, covering `10 → 56`), any varying-ratio `Mixed.Direction` collapses the
third-order bracket quadratic into a 2-plane (`PlanarDegenerate (info B k)`). -/
theorem ten_fifty_six_moving_planar {n q d : ℕ} {ν : Type} [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K} {A : Adapter p ν} (B : Board A ξ d)
    (k : Bool) (r : K) {b c : Sym n K} {t : SymSlot n}
    (hn : 10 ≤ n) (hq : 0 < q) (h : Room A.mat ξ b c t 4) (hf : Slice.Freedom p ξ)
    {E : Type} [Field E] [CharZero E] {w : RingS n q →+* E} {u : E}
    (hj : Quadratic.Closed (horizontal q) (RingHom.ker w))
    (hd : Mixed.Direction (eval₂Hom p ξ) w (column B k) (column B (!k)) u r)
    (hh : ∃ i, atAxis (eval₂Hom p ξ) r
      (axis (poisson (horizontal q)) (column B k) (column B (!k))) i ≠ 0) :
    PlanarDegenerate (info B k) := by
  have he (m : Bool) : ∀ i, eval₂Hom p ξ (column B m i) = 0 := fun i => B.zero_out i m
  obtain ⟨D, H⟩ := hamilton hd hj (he k) (he (!k))
  apply (Five.lift B k r hn hq h hf).plain.planar_of_identity
  intro y
  simpa only [info, read_axis anti, test_axis anti] using continuum hd H (he (!k)) hh y

/-- At a stationary root `quadLine U r = 0` under `loss = 4`, `Five` produces a 3-parameter
simultaneous `(B, T)` evolution keeping `δ r = 0`. -/
theorem Five.joint {U : Data K} {T : Block K} {r : K} (h : Five U T r)
    (hz : ∀ i, quadLine U r i = 0)
    (B1 B2 B3 : Block K) (T1 T2 T3 : Block K)
    (h1 : traceless T1) (h2 : traceless T2) (h3 : traceless T3) :
    ∃ (δ : Derivation ℚ K K) (x y z : K), (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ δ r = 0 ∧
      Evolves U δ (x • adjust r B1 + y • adjust r B2 + z • adjust r B3) ∧
      ∀ i j, δ (T i j) = (x • T1 + y • T2 + z • T3) i j := by
  obtain ⟨i, hi⟩ := h.plain.simple hz
  obtain ⟨x, y, z, w, u, δ, hn, hv, ht⟩ :=
    h (adjust r B1) (adjust r B2) (adjust r B3) (spike (nxt i)) (spike (prv i))
      T1 T2 T3 h1 h2 h3
  obtain ⟨hn', hp, hnp⟩ := cycle i
  have he := root_eq hv hz
  simp only [line_add, line_scale, spike_value, adjust_zero, mul_zero, zero_add] at he
  have hδ : δ r = 0 := by simpa [Mixed.unit, Ne.symm hn', Ne.symm hp, hi] using he i
  have hw : w = 0 := by simpa [hδ, Mixed.unit, hnp] using he (nxt i)
  have hu : u = 0 := by simpa [hδ, Mixed.unit, Ne.symm hnp] using he (prv i)
  subst w u
  exact ⟨δ, x, y, z, by simpa using hn, hδ, by simpa using hv, ht hδ⟩

end CoupledLoss4

/-! ### 3. Loss-4 `Layer` Annihilation at `10 → 56` (`DrivenLine` & `layer_killed_loss4`) -/

section LayerLoss4

open Gromov.Curved.Conormal.Layer
open IsLocalRing
open Gromov.Curved.Conormal.Pencil (Red Pole pole red_scale)

/-! #### 3a. Exact polynomial arithmetic `PolyZ := List ℤ` and kernel-verified `ℙ¹` Layer pencil -/

abbrev PolyZ := List ℤ

def pTrim : PolyZ → PolyZ
  | [] => []
  | a :: t =>
    let t' := pTrim t
    if t' = [] ∧ a = 0 then [] else a :: t'

def pAdd : PolyZ → PolyZ → PolyZ
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a + b) :: pAdd as bs

def pNeg (a : PolyZ) : PolyZ := a.map (- ·)

def pSub (a b : PolyZ) : PolyZ := pAdd a (pNeg b)

def pScale (c : ℤ) (a : PolyZ) : PolyZ :=
  if c = 0 then [] else if c = 1 then a else a.map (c * ·)

def pMul : PolyZ → PolyZ → PolyZ
  | [], _ => []
  | _, [] => []
  | a :: as, b => pAdd (pScale a b) (0 :: pMul as b)

def pAddT (a b : PolyZ) : PolyZ := pTrim (pAdd a b)
def pSubT (a b : PolyZ) : PolyZ := pTrim (pSub a b)
def pScaleT (c : ℤ) (a : PolyZ) : PolyZ := pTrim (pScale c a)
def pMulT (a b : PolyZ) : PolyZ := pTrim (pMul a b)

def pEval {K : Type} [CommRing K] (r : K) : PolyZ → K
  | [] => 0
  | a :: t => (a : K) + r * pEval r t

section PolyEval
variable {K : Type} [CommRing K] (r : K)

lemma pEval_trim (a : PolyZ) : pEval r (pTrim a) = pEval r a := by
  induction a with
  | nil => rfl
  | cons x t ih =>
    dsimp only [pTrim]
    split_ifs with h
    · rcases h with ⟨ht, rfl⟩
      simp [pEval, ← ih, ht]
    · simp [pEval, ih]

lemma pEval_add (a b : PolyZ) : pEval r (pAdd a b) = pEval r a + pEval r b := by
  induction a generalizing b with
  | nil => simp [pAdd, pEval]
  | cons x xs ih =>
    cases b with
    | nil => simp [pAdd, pEval]
    | cons y ys =>
      simp only [pAdd, pEval, Int.cast_add, ih]
      ring

lemma pEval_neg (a : PolyZ) : pEval r (pNeg a) = -pEval r a := by
  induction a with
  | nil => simp [pNeg, pEval]
  | cons x xs ih =>
    change pEval r ((-x) :: pNeg xs) = -pEval r (x :: xs)
    simp only [pEval, Int.cast_neg, ih]
    ring

lemma pEval_sub (a b : PolyZ) : pEval r (pSub a b) = pEval r a - pEval r b := by
  rw [pSub, pEval_add, pEval_neg, sub_eq_add_neg]

lemma pEval_scale (c : ℤ) (a : PolyZ) : pEval r (pScale c a) = (c : K) * pEval r a := by
  unfold pScale
  split_ifs with hc hc1
  · subst hc; simp [pEval]
  · subst hc1; simp
  · induction a with
    | nil => simp [pEval]
    | cons x xs ih =>
      simp only [List.map_cons, pEval, Int.cast_mul, ih]
      ring

lemma pEval_mul (a b : PolyZ) : pEval r (pMul a b) = pEval r a * pEval r b := by
  induction a with
  | nil => simp [pMul, pEval]
  | cons x xs ih =>
    cases b with
    | nil => simp [pMul, pEval]
    | cons y ys =>
      simp only [pMul, pEval_add, pEval_scale, pEval, Int.cast_zero, zero_add, ih]
      ring

lemma pEval_addT (a b : PolyZ) : pEval r (pAddT a b) = pEval r a + pEval r b := by
  rw [pAddT, pEval_trim, pEval_add]

lemma pEval_subT (a b : PolyZ) : pEval r (pSubT a b) = pEval r a - pEval r b := by
  rw [pSubT, pEval_trim, pEval_sub]

lemma pEval_scaleT (c : ℤ) (a : PolyZ) : pEval r (pScaleT c a) = (c : K) * pEval r a := by
  rw [pScaleT, pEval_trim, pEval_scale]

lemma pEval_mulT (a b : PolyZ) : pEval r (pMulT a b) = pEval r a * pEval r b := by
  rw [pMulT, pEval_trim, pEval_mul]

end PolyEval

/-- Disjoint-support `{0, 1}` Layer pencil `x • (B₁, C₁, T₁) + y • (B₂, C₂, T₂)` where
`(B₁, C₁, T₁) = (Mixed.sampleB, Layer.sampleC, Mixed.sampleT)` and
`B₂ = {(0,1), (2,0), (2,2)}`, `C₂ = [1, 0, 0]`, `T₂ = {(0,2)}`. -/
def pencilB {K : Type} [CommRing K] (x y : K) (i j : H) : K :=
  if (i, j) = (0, 0) ∨ (i, j) = (1, 2) then x
  else if (i, j) = (0, 1) ∨ (i, j) = (2, 0) ∨ (i, j) = (2, 2) then y
  else 0

def pencilC {K : Type} [CommRing K] (x y : K) (i : H) : K :=
  if i = 1 then x else if i = 0 then y else 0

def pencilT {K : Type} [CommRing K] (x y : K) (i j : H) : K :=
  if (i, j) = (0, 1) then x else if (i, j) = (0, 2) then y else 0

lemma pencilT_traceless {K : Type} [Field K] (x y : K) : traceless (pencilT x y) := by
  simp [traceless, pencilT]

lemma scale_pencil {K : Type} [Field K] (s x y : K) :
    s • pencilB x y = pencilB (s * x) (s * y) ∧
    s • pencilC x y = pencilC (s * x) (s * y) ∧
    s • pencilT x y = pencilT (s * x) (s * y) := by
  refine ⟨?_, ?_, ?_⟩
  · funext i j; simp only [pencilB, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
  · funext i; simp only [pencilC, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
  · funext i j; simp only [pencilT, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

lemma add_pencil {K : Type} [Field K] (x y : K) :
    x • pencilB 1 0 + y • pencilB 0 1 = pencilB x y ∧
    x • pencilC 1 0 + y • pencilC 0 1 = pencilC x y ∧
    x • pencilT 1 0 + y • pencilT 0 1 = pencilT x y := by
  refine ⟨?_, ?_, ?_⟩
  · funext i j; simp only [pencilB, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
  · funext i; simp only [pencilC, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
  · funext i j; simp only [pencilT, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

/-- `PolyZ` encoding of `(pencilB 1 r, pencilC 1 r, pencilT 1 r)`. -/
def polyB (i j : H) : PolyZ :=
  if (i, j) = (0, 0) ∨ (i, j) = (1, 2) then [1]
  else if (i, j) = (0, 1) ∨ (i, j) = (2, 0) ∨ (i, j) = (2, 2) then [0, 1]
  else []

def polyC (i : H) : PolyZ :=
  if i = 1 then [1] else if i = 0 then [0, 1] else []

def polyT (i j : H) : PolyZ :=
  if (i, j) = (0, 1) then [1] else if (i, j) = (0, 2) then [0, 1] else []

def polyAx (i : H) : PolyZ := pSubT (polyB (prv i) (nxt i)) (polyB (nxt i) (prv i))

lemma pEval_polyB {K : Type} [CommRing K] (r : K) (i j : H) :
    pEval r (polyB i j) = pencilB 1 r i j := by
  unfold polyB pencilB; split_ifs <;> simp [pEval]

lemma pEval_polyC {K : Type} [CommRing K] (r : K) (i : H) :
    pEval r (polyC i) = pencilC 1 r i := by
  unfold polyC pencilC; split_ifs <;> simp [pEval]

lemma pEval_polyT {K : Type} [CommRing K] (r : K) (i j : H) :
    pEval r (polyT i j) = pencilT 1 r i j := by
  unfold polyT pencilT; split_ifs <;> simp [pEval]

lemma pEval_polyAx {K : Type} [CommRing K] (r : K) (i : H) :
    pEval r (polyAx i) = axial (pencilB 1 r) i := by
  rw [polyAx, pEval_subT, pEval_polyB, pEval_polyB, axial]

/-- Integer encoding of the endpoint `(pencilB 0 1, pencilC 0 1, pencilT 0 1)`. -/
def endB (i j : H) : ℤ :=
  if (i, j) = (0, 1) ∨ (i, j) = (2, 0) ∨ (i, j) = (2, 2) then 1 else 0

def endC (i : H) : ℤ := if i = 0 then 1 else 0

def endT (i j : H) : ℤ := if (i, j) = (0, 2) then 1 else 0

def endAx (i : H) : ℤ := endB (prv i) (nxt i) - endB (nxt i) (prv i)

lemma cast_endB {K : Type} [CommRing K] (i j : H) : (endB i j : K) = pencilB 0 1 i j := by
  fin_cases i <;> fin_cases j <;> simp [endB, pencilB]

lemma cast_endC {K : Type} [CommRing K] (i : H) : (endC i : K) = pencilC 0 1 i := by
  fin_cases i <;> simp [endC, pencilC]

lemma cast_endT {K : Type} [CommRing K] (i j : H) : (endT i j : K) = pencilT 0 1 i j := by
  fin_cases i <;> fin_cases j <;> simp [endT, pencilT]

lemma cast_endAx {K : Type} [CommRing K] (i : H) : (endAx i : K) = axial (pencilB 0 1) i := by
  rw [endAx, Int.cast_sub, cast_endB, cast_endB, axial]

/-- Canonical 18-coordinate indexing of symmetric `Layer.Signal` entries. -/
def quadIdx (i j : H) : Fin 18 :=
  match i.val, j.val with
  | 0, 0 => 12
  | 0, 1 => 13
  | 1, 0 => 13
  | 0, 2 => 14
  | 2, 0 => 14
  | 1, 1 => 15
  | 1, 2 => 16
  | 2, 1 => 16
  | _, _ => 17

def entryOfIdx (k : Fin 18) : Layer.Entry :=
  match k.val with
  | 0 => .inl (false, 0, 0)
  | 1 => .inl (false, 0, 1)
  | 2 => .inl (false, 0, 2)
  | 3 => .inl (false, 1, 0)
  | 4 => .inl (false, 1, 1)
  | 5 => .inl (false, 1, 2)
  | 6 => .inl (false, 2, 0)
  | 7 => .inl (false, 2, 1)
  | 8 => .inl (false, 2, 2)
  | 9 => .inr 0
  | 10 => .inr 1
  | 11 => .inr 2
  | 12 => .inl (true, 0, 0)
  | 13 => .inl (true, 0, 1)
  | 14 => .inl (true, 0, 2)
  | 15 => .inl (true, 1, 1)
  | 16 => .inl (true, 1, 2)
  | _ => .inl (true, 2, 2)

def idxOfEntry : Layer.Entry → Fin 18
  | .inl (false, i, j) => ⟨3 * i.val + j.val, by omega⟩
  | .inl (true, i, j) => quadIdx i j
  | .inr j => ⟨9 + j.val, by omega⟩

lemma idxOfEntry_entryOfIdx (k : Fin 18) : idxOfEntry (entryOfIdx k) = k := by
  fin_cases k <;> rfl

lemma signal_eq_of_sym {K : Type} [Field K] {v : Layer.Signal K}
    (hsym : ∀ i j, Layer.quad v i j = Layer.quad v j i) (e : Layer.Entry) :
    v (entryOfIdx (idxOfEntry e)) = v e := by
  rcases e with ⟨_ | _, i, j⟩ | j
  · fin_cases i <;> fin_cases j <;> rfl
  · fin_cases i <;> fin_cases j <;>
      first | rfl | exact (hsym _ _).symm
  · fin_cases j <;> rfl

/-- Polynomial vector step matching `Layer.step (pencilB 1 r) (pencilC 1 r) (pencilT 1 r)`. -/
def stepPoly (l : H) (u : Fin 18 → PolyZ) (k : Fin 18) : PolyZ :=
  let mixP (i j : H) : PolyZ := u ⟨3 * i.val + j.val, by omega⟩
  let lastP (j : H) : PolyZ := u ⟨9 + j.val, by omega⟩
  let quadP (i j : H) : PolyZ := u (quadIdx i j)
  let cDotL : PolyZ := pAddT (pAddT (pMulT (polyC 0) (lastP 0)) (pMulT (polyC 1) (lastP 1)))
    (pMulT (polyC 2) (lastP 2))
  let aDotL : PolyZ := pAddT (pAddT (pMulT (polyAx 0) (lastP 0)) (pMulT (polyAx 1) (lastP 1)))
    (pMulT (polyAx 2) (lastP 2))
  match entryOfIdx k with
  | .inl (false, i, j) =>
    let trM := pSubT (pMulT (polyB (nxt l) j) (mixP i (prv l)))
                     (pMulT (polyB (prv l) j) (mixP i (nxt l)))
    let chQ := pSubT (pMulT (polyT i (nxt l)) (quadP (prv l) j))
                     (pMulT (polyT i (prv l)) (quadP (nxt l) j))
    let p1 := pSubT (if l = j then cDotL else []) (pScaleT 2 (pMulT (polyC l) (lastP j)))
    let p2 := pSubT (pScaleT 2 (pMulT (polyAx l) (lastP j))) (if l = j then aDotL else [])
    pAddT (pAddT (pAddT (pMulT (polyAx i) (mixP l j)) chQ) trM)
          (pAddT (pMulT (polyAx i) p1) (pMulT (polyC i) p2))
  | .inl (true, i, j) =>
    let t1 := pSubT (pMulT (polyB (nxt l) i) (quadP (prv l) j))
                    (pMulT (polyB (prv l) i) (quadP (nxt l) j))
    let t2 := pSubT (pMulT (polyB (nxt l) j) (quadP i (prv l)))
                    (pMulT (polyB (prv l) j) (quadP i (nxt l)))
    pAddT t1 t2
  | .inr j =>
    let trL := pSubT (pMulT (polyB (nxt l) j) (lastP (prv l)))
                     (pMulT (polyB (prv l) j) (lastP (nxt l)))
    let p2 := pSubT (pScaleT 2 (pMulT (polyAx l) (lastP j))) (if l = j then aDotL else [])
    pAddT p2 trL

def basisPoly (k : Fin 18) : Fin 18 → PolyZ :=
  fun j => if j = k then [1] else []

/-- Endpoint integer vector step matching `Layer.step (pencilB 0 1) (pencilC 0 1) (pencilT 0 1)`. -/
def stepEnd (l : H) (u : Fin 18 → ℤ) (k : Fin 18) : ℤ :=
  let mixE (i j : H) : ℤ := u ⟨3 * i.val + j.val, by omega⟩
  let lastE (j : H) : ℤ := u ⟨9 + j.val, by omega⟩
  let quadE (i j : H) : ℤ := u (quadIdx i j)
  let cDotL : ℤ := endC 0 * lastE 0 + endC 1 * lastE 1 + endC 2 * lastE 2
  let aDotL : ℤ := endAx 0 * lastE 0 + endAx 1 * lastE 1 + endAx 2 * lastE 2
  match entryOfIdx k with
  | .inl (false, i, j) =>
    let trM := endB (nxt l) j * mixE i (prv l) - endB (prv l) j * mixE i (nxt l)
    let chQ := endT i (nxt l) * quadE (prv l) j - endT i (prv l) * quadE (nxt l) j
    let p1 := (if l = j then cDotL else 0) - 2 * (endC l * lastE j)
    let p2 := 2 * (endAx l * lastE j) - (if l = j then aDotL else 0)
    endAx i * mixE l j + chQ + trM + endAx i * p1 + endC i * p2
  | .inl (true, i, j) =>
    let t1 := endB (nxt l) i * quadE (prv l) j - endB (prv l) i * quadE (nxt l) j
    let t2 := endB (nxt l) j * quadE i (prv l) - endB (prv l) j * quadE i (nxt l)
    t1 + t2
  | .inr j =>
    let trL := endB (nxt l) j * lastE (prv l) - endB (prv l) j * lastE (nxt l)
    let p2 := 2 * (endAx l * lastE j) - (if l = j then aDotL else 0)
    p2 + trL

def basisEnd (k : Fin 18) : Fin 18 → ℤ :=
  fun j => if j = k then 1 else 0

-- Exact bridge between `stepPoly`/`stepEnd` and `Layer.step`:
lemma quadIdx_sym (i j : H) : quadIdx i j = quadIdx j i := by
  fin_cases i <;> fin_cases j <;> rfl

lemma stepPoly_spec {K : Type} [Field K] (r : K) (l : H) (u : Fin 18 → PolyZ) (e : Layer.Entry) :
    Layer.step (pencilB 1 r) (pencilC 1 r) (pencilT 1 r) l
      (fun e' => pEval r (u (idxOfEntry e'))) e =
      pEval r (stepPoly l u (idxOfEntry e)) := by
  rcases e with ⟨_ | _, i, j⟩ | j
  · have hEq : entryOfIdx (idxOfEntry (.inl (false, i, j))) = .inl (false, i, j) := by
      fin_cases i <;> fin_cases j <;> rfl
    unfold stepPoly
    rw [hEq]
    dsimp only
    by_cases hlj : l = j
    · subst hlj
      simp only [Layer.step, Layer.mix, Layer.quad, Layer.last, Mixed.change, Mixed.transport,
        pin, pairing, idxOfEntry, ↓reduceIte, pEval_addT, pEval_subT, pEval_mulT, pEval_scaleT,
        pEval_polyAx, pEval_polyB, pEval_polyC, pEval_polyT, Int.cast_ofNat]
      ring
    · simp only [Layer.step, Layer.mix, Layer.quad, Layer.last, Mixed.change, Mixed.transport,
        pin, idxOfEntry, hlj, Ne.symm hlj, ↓reduceIte, pEval_addT, pEval_subT,
        pEval_mulT, pEval_scaleT, pEval_polyAx, pEval_polyB, pEval_polyC, pEval_polyT,
        Int.cast_ofNat, pEval]
      ring
  · have hSym (a b : H) :
        Layer.step (pencilB 1 r) (pencilC 1 r) (pencilT 1 r) l
          (fun e' => pEval r (u (idxOfEntry e'))) (.inl (true, a, b)) =
        Layer.step (pencilB 1 r) (pencilC 1 r) (pencilT 1 r) l
          (fun e' => pEval r (u (idxOfEntry e'))) (.inl (true, b, a)) := by
      simp only [Layer.step, Layer.quad, Mixed.transport, idxOfEntry, quadIdx_sym]
      ring
    have hCore (a b : H) (hfix : entryOfIdx (quadIdx a b) = .inl (true, a, b)) :
        Layer.step (pencilB 1 r) (pencilC 1 r) (pencilT 1 r) l
          (fun e' => pEval r (u (idxOfEntry e'))) (.inl (true, a, b)) =
          pEval r (stepPoly l u (quadIdx a b)) := by
      unfold stepPoly
      rw [hfix]
      dsimp only
      simp only [Layer.step, Layer.quad, Mixed.transport, idxOfEntry,
        pEval_addT, pEval_subT, pEval_mulT, pEval_polyB]
    have hcases : (entryOfIdx (quadIdx i j) = .inl (true, i, j)) ∨
        (entryOfIdx (quadIdx j i) = .inl (true, j, i)) := by
      fin_cases i <;> fin_cases j <;> decide
    rcases hcases with h1 | h2
    · exact hCore i j h1
    · rw [hSym i j, idxOfEntry, quadIdx_sym i j]
      exact hCore j i h2
  · have hEq : entryOfIdx (idxOfEntry (.inr j)) = .inr j := by
      fin_cases j <;> rfl
    unfold stepPoly
    rw [hEq]
    dsimp only
    by_cases hlj : l = j
    · subst hlj
      simp only [Layer.step, Layer.last, Mixed.transport, pin, pairing, idxOfEntry, ↓reduceIte,
        pEval_addT, pEval_subT, pEval_mulT, pEval_scaleT, pEval_polyAx, pEval_polyB, Int.cast_ofNat]
    · simp only [Layer.step, Layer.last, Mixed.transport, pin, idxOfEntry, hlj, Ne.symm hlj,
        ↓reduceIte, pEval_addT, pEval_subT, pEval_mulT, pEval_scaleT, pEval_polyAx, pEval_polyB,
        Int.cast_ofNat, pEval]

lemma stepEnd_spec {K : Type} [Field K] (l : H) (u : Fin 18 → ℤ) (e : Layer.Entry) :
    Layer.step (pencilB 0 1) (pencilC 0 1) (pencilT 0 1) l
      (fun e' => (u (idxOfEntry e') : K)) e =
      (stepEnd l u (idxOfEntry e) : K) := by
  rcases e with ⟨_ | _, i, j⟩ | j
  · have hEq : entryOfIdx (idxOfEntry (.inl (false, i, j))) = .inl (false, i, j) := by
      fin_cases i <;> fin_cases j <;> rfl
    unfold stepEnd
    rw [hEq]
    dsimp only
    by_cases hlj : l = j
    · subst hlj
      simp only [Layer.step, Layer.mix, Layer.quad, Layer.last, Mixed.change, Mixed.transport,
        pin, pairing, idxOfEntry, ↓reduceIte, Int.cast_add, Int.cast_sub, Int.cast_mul,
        Int.cast_ofNat, cast_endAx, cast_endB, cast_endC, cast_endT]
      ring
    · simp only [Layer.step, Layer.mix, Layer.quad, Layer.last, Mixed.change, Mixed.transport,
        pin, idxOfEntry, hlj, Ne.symm hlj, ↓reduceIte, Int.cast_add, Int.cast_sub,
        Int.cast_mul, Int.cast_ofNat, Int.cast_zero, cast_endAx, cast_endB, cast_endC, cast_endT]
      ring
  · have hSym (a b : H) :
        Layer.step (pencilB 0 1) (pencilC 0 1) (pencilT 0 1) l
          (fun e' => (u (idxOfEntry e') : K)) (.inl (true, a, b)) =
        Layer.step (pencilB 0 1) (pencilC 0 1) (pencilT 0 1) l
          (fun e' => (u (idxOfEntry e') : K)) (.inl (true, b, a)) := by
      simp only [Layer.step, Layer.quad, Mixed.transport, idxOfEntry, quadIdx_sym]
      ring
    have hCore (a b : H) (hfix : entryOfIdx (quadIdx a b) = .inl (true, a, b)) :
        Layer.step (pencilB 0 1) (pencilC 0 1) (pencilT 0 1) l
          (fun e' => (u (idxOfEntry e') : K)) (.inl (true, a, b)) =
          (stepEnd l u (quadIdx a b) : K) := by
      unfold stepEnd
      rw [hfix]
      dsimp only
      simp only [Layer.step, Layer.quad, Mixed.transport, idxOfEntry,
        Int.cast_add, Int.cast_sub, Int.cast_mul, cast_endB]
    have hcases : (entryOfIdx (quadIdx i j) = .inl (true, i, j)) ∨
        (entryOfIdx (quadIdx j i) = .inl (true, j, i)) := by
      fin_cases i <;> fin_cases j <;> decide
    rcases hcases with h1 | h2
    · exact hCore i j h1
    · rw [hSym i j, idxOfEntry, quadIdx_sym i j]
      exact hCore j i h2
  · have hEq : entryOfIdx (idxOfEntry (.inr j)) = .inr j := by
      fin_cases j <;> rfl
    unfold stepEnd
    rw [hEq]
    dsimp only
    by_cases hlj : l = j
    · subst hlj
      simp only [Layer.step, Layer.last, Mixed.transport, pin, pairing, idxOfEntry, ↓reduceIte,
        Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, cast_endAx, cast_endB]
    · simp only [Layer.step, Layer.last, Mixed.transport, pin, idxOfEntry, hlj, Ne.symm hlj,
        ↓reduceIte, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_zero,
        cast_endAx, cast_endB]

lemma layer_step_sum {K : Type} [Field K] (B : Block K) (C : H → K) (T : Block K) (l : H)
    {ι : Type} (s : Finset ι) (f : ι → Layer.Signal K) :
    Layer.step B C T l (fun e => ∑ k ∈ s, f k e) = fun e => ∑ k ∈ s, Layer.step B C T l (f k) e := by
  funext e
  rcases e with ⟨_ | _, i, j⟩ | j
  · by_cases hjl : j = l
    · subst hjl
      simp only [Layer.step, Layer.mix, Layer.quad, Layer.last, Mixed.change, Mixed.transport,
        pin, pairing, ↓reduceIte, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    · simp only [Layer.step, Layer.mix, Layer.quad, Layer.last, Mixed.change, Mixed.transport,
        pin, hjl, ↓reduceIte, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib, zero_sub, sub_zero, mul_neg, ← Finset.sum_neg_distrib]
  · simp only [Layer.step, Layer.quad, Mixed.transport, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  · by_cases hjl : j = l
    · subst hjl
      simp only [Layer.step, Layer.last, Mixed.transport, pin, pairing, ↓reduceIte,
        Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    · simp only [Layer.step, Layer.last, Mixed.transport, pin, hjl, ↓reduceIte,
        Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, sub_zero]

lemma layer_step_smul {K : Type} [Field K] (B : Block K) (C : H → K) (T : Block K) (l : H)
    (c : K) (v : Layer.Signal K) :
    Layer.step B C T l (fun e => c * v e) = fun e => c * Layer.step B C T l v e := by
  funext e
  rcases e with ⟨_ | _, i, j⟩ | j
  · simp only [Layer.step, Layer.mix, Layer.quad, Layer.last, Mixed.change, Mixed.transport,
      pin, pairing]
    split_ifs <;> ring
  · simp only [Layer.step, Layer.quad, Mixed.transport]; ring
  · simp only [Layer.step, Layer.last, Mixed.transport, pin, pairing]
    split_ifs <;> ring

lemma layer_step_sym {K : Type} [Field K] (B : Block K) (C : H → K) (T : Block K) (l : H)
    {v : Layer.Signal K} (hsym : ∀ i j, Layer.quad v i j = Layer.quad v j i) (i j : H) :
    Layer.quad (Layer.step B C T l v) i j = Layer.quad (Layer.step B C T l v) j i := by
  simp only [Layer.quad, Layer.step, Mixed.transport]
  have h1 := hsym (prv l) j
  have h2 := hsym (nxt l) j
  have h3 := hsym i (prv l)
  have h4 := hsym i (nxt l)
  simp only [Layer.quad] at h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  ring

lemma layer_run_append {K : Type} [Field K] (B : Block K) (C : H → K) (T : Block K)
    (v : Layer.Signal K) (w : List H) (l : H) :
    Layer.run B C T v (w ++ [l]) = Layer.run B C T (Layer.step B C T l v) w := by
  induction w with
  | nil => rfl
  | cons a t ih => simp only [List.cons_append, Layer.run, ih]

lemma layer_step_affine_eq {K : Type} [Field K] (r : K) {v : Layer.Signal K}
    (hsym : ∀ i j, Layer.quad v i j = Layer.quad v j i) (l : H) (j : Fin 18) :
    Layer.step (pencilB 1 r) (pencilC 1 r) (pencilT 1 r) l v (entryOfIdx j) =
      ∑ k : Fin 18, pEval r (stepPoly l (basisPoly k) j) * v (entryOfIdx k) := by
  have hv : v = fun e => ∑ k : Fin 18, v (entryOfIdx k) * pEval r (basisPoly k (idxOfEntry e)) := by
    funext e
    rw [Finset.sum_eq_single (idxOfEntry e)]
    · simp [basisPoly, pEval, signal_eq_of_sym hsym e]
    · intro k _ hne; simp [basisPoly, pEval, hne.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  conv_lhs => rw [hv]
  rw [layer_step_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [layer_step_smul]; dsimp only
  rw [stepPoly_spec, idxOfEntry_entryOfIdx, mul_comm]

lemma layer_step_endpoint_eq {K : Type} [Field K] {v : Layer.Signal K}
    (hsym : ∀ i j, Layer.quad v i j = Layer.quad v j i) (l : H) (j : Fin 18) :
    Layer.step (pencilB 0 1) (pencilC 0 1) (pencilT 0 1) l v (entryOfIdx j) =
      ∑ k : Fin 18, (stepEnd l (basisEnd k) j : K) * v (entryOfIdx k) := by
  have hv : v = fun e => ∑ k : Fin 18, v (entryOfIdx k) * (basisEnd k (idxOfEntry e) : K) := by
    funext e
    rw [Finset.sum_eq_single (idxOfEntry e)]
    · simp [basisEnd, signal_eq_of_sym hsym e]
    · intro k _ hne; simp [basisEnd, hne.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  conv_lhs => rw [hv]
  rw [layer_step_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [layer_step_smul]; dsimp only
  rw [stepEnd_spec, idxOfEntry_entryOfIdx, mul_comm]

/-- Flat 18-coordinate vector for O(1) kernel field projection. -/
structure Vec18 (α : Type) where
  c0 : α
  c1 : α
  c2 : α
  c3 : α
  c4 : α
  c5 : α
  c6 : α
  c7 : α
  c8 : α
  c9 : α
  c10 : α
  c11 : α
  c12 : α
  c13 : α
  c14 : α
  c15 : α
  c16 : α
  c17 : α
  deriving DecidableEq

def Vec18.zero {α : Type} (z : α) : Vec18 α :=
  ⟨z, z, z, z, z, z, z, z, z, z, z, z, z, z, z, z, z, z⟩

def Vec18.get {α : Type} (v : Vec18 α) (k : Fin 18) : α :=
  match k.val with
  | 0 => v.c0
  | 1 => v.c1
  | 2 => v.c2
  | 3 => v.c3
  | 4 => v.c4
  | 5 => v.c5
  | 6 => v.c6
  | 7 => v.c7
  | 8 => v.c8
  | 9 => v.c9
  | 10 => v.c10
  | 11 => v.c11
  | 12 => v.c12
  | 13 => v.c13
  | 14 => v.c14
  | 15 => v.c15
  | 16 => v.c16
  | _ => v.c17

def stepColPoly (l : H) (k : Fin 18) : List (Fin 18 × PolyZ) :=
  match l.val, k.val with
  | 0, 0 => [(0, [-1]), (3, [0, -1]), (6, [0, -1])]
  | 0, 1 => [(0, [0, -1]), (1, [-1]), (2, [0, -1]), (4, [0, -1]), (7, [0, -1])]
  | 0, 2 => [(5, [0, -1]), (8, [0, -1])]
  | 0, 4 => [(3, [0, -1]), (5, [0, -1])]
  | 0, 5 => [(5, [1])]
  | 0, 7 => [(6, [0, -1]), (8, [0, -1])]
  | 0, 8 => [(8, [1])]
  | 0, 9 => [(3, [-1, 0, 1]), (6, [0, 0, 1]), (9, [-1])]
  | 0, 10 => [(0, [-1, 0, 1]), (4, [-2, 0, 2]), (6, [0, -1]), (7, [0, 0, 2]), (10, [-2]), (11, [0, -1])]
  | 0, 11 => [(0, [0, 0, 1]), (3, [0, 1]), (5, [-2, 0, 2]), (8, [0, 0, 2]), (9, [0, 1]), (11, [-1])]
  | 0, 13 => [(0, [0, -1]), (12, [0, -2]), (14, [0, -1])]
  | 0, 14 => [(0, [1]), (14, [1])]
  | 0, 15 => [(1, [0, -1]), (13, [0, -1]), (16, [0, -1])]
  | 0, 16 => [(1, [1]), (2, [0, -1]), (14, [0, -1]), (16, [1]), (17, [0, -2])]
  | 0, 17 => [(2, [1]), (17, [2])]
  | 1, 0 => [(0, [0, 1]), (2, [0, 1])]
  | 1, 2 => [(0, [-1]), (1, [0, -1])]
  | 1, 3 => [(0, [-1]), (5, [0, 1]), (6, [0, -1])]
  | 1, 4 => [(1, [-1]), (4, [0, -1]), (7, [0, -1])]
  | 1, 5 => [(2, [-1]), (3, [-1]), (4, [0, -1]), (5, [0, -1]), (8, [0, -1])]
  | 1, 6 => [(6, [0, 1]), (8, [0, 1])]
  | 1, 8 => [(6, [-1]), (7, [0, -1])]
  | 1, 9 => [(0, [2, 0, -2]), (4, [1, 0, -1]), (6, [0, 2]), (7, [0, 0, -1]), (9, [0, -1]), (10, [1]), (11, [0, 1])]
  | 1, 10 => [(1, [1, 0, -1]), (7, [0, 1]), (10, [0, -1])]
  | 1, 11 => [(1, [0, 0, 1]), (2, [2, 0, -2]), (4, [0, 1]), (8, [0, 2]), (9, [-1]), (11, [0, -2])]
  | 1, 12 => [(0, [0, 1]), (12, [0, 2]), (14, [0, 1])]
  | 1, 13 => [(1, [0, 1]), (13, [0, 1]), (16, [0, 1])]
  | 1, 14 => [(2, [0, 1]), (12, [-2]), (13, [0, -1]), (14, [0, 1]), (17, [0, 2])]
  | 1, 16 => [(13, [-1]), (15, [0, -2])]
  | 1, 17 => [(14, [-1]), (16, [0, -1])]
  | 2, 0 => [(2, [-1])]
  | 2, 1 => [(0, [1]), (1, [0, 1])]
  | 2, 3 => [(5, [-1])]
  | 2, 4 => [(3, [1]), (4, [0, 1])]
  | 2, 6 => [(0, [-1]), (3, [0, -1]), (6, [0, -1]), (8, [-1])]
  | 2, 7 => [(1, [-1]), (4, [0, -1]), (6, [1])]
  | 2, 8 => [(2, [-1]), (5, [0, -1]), (8, [0, -1])]
  | 2, 9 => [(0, [0, 0, -2]), (3, [0, -2]), (5, [1, 0, -1]), (8, [0, 0, -1]), (9, [0, -2])]
  | 2, 10 => [(1, [0, 0, -2]), (2, [-1, 0, 1]), (4, [0, -2]), (8, [0, -1]), (9, [1]), (10, [0, -1]), (11, [0, 1])]
  | 2, 11 => [(2, [0, 0, -1]), (5, [0, -1]), (11, [0, -1])]
  | 2, 12 => [(0, [-1]), (14, [-1])]
  | 2, 13 => [(1, [-1]), (12, [2]), (13, [0, 1]), (16, [-1])]
  | 2, 14 => [(2, [-1]), (17, [-2])]
  | 2, 15 => [(13, [1]), (15, [0, 2])]
  | 2, 16 => [(14, [1]), (16, [0, 1])]
  | _, _ => []

def stepColEnd (l : H) (k : Fin 18) : List (Fin 18 × ℤ) :=
  match l.val, k.val with
  | 0, 0 => [(3, -1), (6, -1)]
  | 0, 1 => [(0, -1), (2, -1), (4, -1), (7, -1)]
  | 0, 2 => [(5, -1), (8, -1)]
  | 0, 4 => [(3, -1), (5, -1)]
  | 0, 7 => [(6, -1), (8, -1)]
  | 0, 9 => [(3, 1), (6, 1)]
  | 0, 10 => [(0, 1), (4, 2), (7, 2), (11, -1)]
  | 0, 11 => [(0, 1), (5, 2), (8, 2), (9, 1)]
  | 0, 13 => [(0, -1), (12, -2), (14, -1)]
  | 0, 15 => [(1, -1), (13, -1), (16, -1)]
  | 0, 16 => [(2, -1), (14, -1), (17, -2)]
  | 1, 0 => [(0, 1), (2, 1)]
  | 1, 2 => [(1, -1)]
  | 1, 3 => [(5, 1), (6, -1)]
  | 1, 4 => [(4, -1), (7, -1)]
  | 1, 5 => [(4, -1), (5, -1), (8, -1)]
  | 1, 6 => [(6, 1), (8, 1)]
  | 1, 8 => [(7, -1)]
  | 1, 9 => [(0, -2), (4, -1), (7, -1), (9, -1), (11, 1)]
  | 1, 10 => [(1, -1), (10, -1)]
  | 1, 11 => [(1, 1), (2, -2), (11, -2)]
  | 1, 12 => [(0, 1), (12, 2), (14, 1)]
  | 1, 13 => [(1, 1), (13, 1), (16, 1)]
  | 1, 14 => [(2, 1), (13, -1), (14, 1), (17, 2)]
  | 1, 16 => [(15, -2)]
  | 1, 17 => [(16, -1)]
  | 2, 1 => [(1, 1)]
  | 2, 4 => [(4, 1)]
  | 2, 6 => [(3, -1), (6, -1)]
  | 2, 7 => [(4, -1)]
  | 2, 8 => [(5, -1), (8, -1)]
  | 2, 9 => [(0, -2), (5, -1), (8, -1), (9, -2)]
  | 2, 10 => [(1, -2), (2, 1), (10, -1), (11, 1)]
  | 2, 11 => [(2, -1), (11, -1)]
  | 2, 13 => [(13, 1)]
  | 2, 15 => [(15, 2)]
  | 2, 16 => [(16, 1)]
  | _, _ => []

def lookupPoly : List (Fin 18 × PolyZ) → Fin 18 → PolyZ
  | [], _ => []
  | (i, p) :: rest, j => if i = j then p else lookupPoly rest j

def lookupEnd : List (Fin 18 × ℤ) → Fin 18 → ℤ
  | [], _ => 0
  | (i, c) :: rest, j => if i = j then c else lookupEnd rest j

def sparseDotPoly (row : Vec18 PolyZ) (col : List (Fin 18 × PolyZ)) : PolyZ :=
  col.foldl (fun acc t => pAdd (pMul t.2 (row.get t.1)) acc) []

def sparseDotEnd (row : Vec18 ℤ) (col : List (Fin 18 × ℤ)) : ℤ :=
  col.foldl (fun acc t => acc + row.get t.1 * t.2) 0

private lemma stepColPoly_nodup : ∀ (l : H) (k : Fin 18), ((stepColPoly l k).map Prod.fst).Nodup := by
  decide

private lemma stepColPoly_ok : ∀ (l : H) (j k : Fin 18),
    lookupPoly (stepColPoly l k) j = stepPoly l (basisPoly k) j := by
  decide

private lemma stepColEnd_nodup : ∀ (l : H) (k : Fin 18), ((stepColEnd l k).map Prod.fst).Nodup := by
  decide

private lemma stepColEnd_ok : ∀ (l : H) (j k : Fin 18),
    lookupEnd (stepColEnd l k) j = stepEnd l (basisEnd k) j := by
  decide

private lemma lookupPoly_eq_nil_of_not_mem (xs : List (Fin 18 × PolyZ)) {j : Fin 18}
    (h : j ∉ xs.map Prod.fst) : lookupPoly xs j = [] := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    rcases a with ⟨i, p⟩
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [lookupPoly, ite_eq_right (Ne.symm h.1)]
    exact ih h.2

private lemma lookupEnd_eq_zero_of_not_mem (xs : List (Fin 18 × ℤ)) {j : Fin 18}
    (h : j ∉ xs.map Prod.fst) : lookupEnd xs j = 0 := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    rcases a with ⟨i, c⟩
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [lookupEnd, ite_eq_right (Ne.symm h.1)]
    exact ih h.2

private lemma pEval_sparseDotPoly {K : Type} [CommRing K] (r : K) (row : Vec18 PolyZ)
    (xs : List (Fin 18 × PolyZ)) (hnd : (xs.map Prod.fst).Nodup) :
    pEval r (sparseDotPoly row xs) =
      ∑ j : Fin 18, pEval r (row.get j) * pEval r (lookupPoly xs j) := by
  have hfold : pEval r (sparseDotPoly row xs) =
      (xs.map (fun t => pEval r (row.get t.1) * pEval r t.2)).sum := by
    unfold sparseDotPoly
    have hstep (l : List (Fin 18 × PolyZ)) (init : PolyZ) :
        pEval r (l.foldl (fun acc t => pAdd (pMul t.2 (row.get t.1)) acc) init) =
          pEval r init + (l.map (fun t => pEval r (row.get t.1) * pEval r t.2)).sum := by
      induction l generalizing init with
      | nil => simp
      | cons a t ih =>
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, pEval_add, pEval_mul]
        ring
    rw [hstep, pEval, zero_add]
  rw [hfold]; clear hfold
  induction xs with
  | nil => simp [lookupPoly, pEval]
  | cons a rest ih =>
    rcases a with ⟨i, p⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hsplit (j : Fin 18) :
        pEval r (lookupPoly ((i, p) :: rest) j) =
          (if j = i then pEval r p else 0) + pEval r (lookupPoly rest j) := by
      by_cases hji : j = i
      · subst hji
        simp [lookupPoly, lookupPoly_eq_nil_of_not_mem rest hnd.1, pEval]
      · simp [lookupPoly, hji, Ne.symm hji]
    simp only [hsplit, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [List.map_cons, List.sum_cons, ih hnd.2]

private lemma cast_sparseDotEnd {K : Type} [CommRing K] (row : Vec18 ℤ)
    (xs : List (Fin 18 × ℤ)) (hnd : (xs.map Prod.fst).Nodup) :
    (sparseDotEnd row xs : K) =
      ∑ j : Fin 18, (row.get j : K) * (lookupEnd xs j : K) := by
  have hfold : (sparseDotEnd row xs : K) =
      (xs.map (fun t => (row.get t.1 : K) * (t.2 : K))).sum := by
    unfold sparseDotEnd
    have hstep (l : List (Fin 18 × ℤ)) (init : ℤ) :
        ((l.foldl (fun acc t => acc + row.get t.1 * t.2) init : ℤ) : K) =
          (init : K) + (l.map (fun t => (row.get t.1 : K) * (t.2 : K))).sum := by
      induction l generalizing init with
      | nil => simp
      | cons a t ih =>
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Int.cast_add, Int.cast_mul]
        ring
    rw [hstep, Int.cast_zero, zero_add]
  rw [hfold]; clear hfold
  induction xs with
  | nil => simp [lookupEnd]
  | cons a rest ih =>
    rcases a with ⟨i, c⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hsplit (j : Fin 18) :
        (lookupEnd ((i, c) :: rest) j : K) =
          (if j = i then (c : K) else 0) + (lookupEnd rest j : K) := by
      by_cases hji : j = i
      · subst hji
        simp [lookupEnd, lookupEnd_eq_zero_of_not_mem rest hnd.1]
      · simp [lookupEnd, hji, Ne.symm hji]
    simp only [hsplit, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [List.map_cons, List.sum_cons, ih hnd.2]

def wordOfIdx (w : Fin 40) : List (Fin 3) :=
  match w.val with
  | 0 => []
  | 1 => [0]
  | 2 => [1]
  | 3 => [2]
  | 4 => [0, 0]
  | 5 => [0, 1]
  | 6 => [0, 2]
  | 7 => [1, 0]
  | 8 => [1, 1]
  | 9 => [1, 2]
  | 10 => [2, 0]
  | 11 => [2, 1]
  | 12 => [2, 2]
  | 13 => [0, 0, 0]
  | 14 => [0, 0, 1]
  | 15 => [0, 0, 2]
  | 16 => [0, 1, 0]
  | 17 => [0, 1, 1]
  | 18 => [0, 1, 2]
  | 19 => [0, 2, 0]
  | 20 => [0, 2, 1]
  | 21 => [0, 2, 2]
  | 22 => [1, 0, 0]
  | 23 => [1, 0, 1]
  | 24 => [1, 0, 2]
  | 25 => [1, 1, 0]
  | 26 => [1, 1, 1]
  | 27 => [1, 1, 2]
  | 28 => [1, 2, 0]
  | 29 => [1, 2, 1]
  | 30 => [1, 2, 2]
  | 31 => [2, 0, 0]
  | 32 => [2, 0, 1]
  | 33 => [2, 0, 2]
  | 34 => [2, 1, 0]
  | 35 => [2, 1, 1]
  | 36 => [2, 1, 2]
  | 37 => [2, 2, 0]
  | 38 => [2, 2, 1]
  | 39 => [2, 2, 2]
  | _ => []

def affineRowVec (w : Fin 40) : Vec18 PolyZ :=
  match w.val with
  | 0 => ⟨[1], [], [], [], [1], [], [], [], [1], [], [], [], [], [], [], [], [], []⟩
  | 1 => ⟨[-1], [0, -2], [0, -1], [], [], [], [], [0, -1], [1], [], [-3, 0, 3], [0, 0, 3], [], [0, -1], [1], [], [], []⟩
  | 2 => ⟨[0, 1], [], [-1], [-1], [0, -1], [0, -2], [0, 1], [], [], [3, 0, -3], [], [0, 3], [0, 1], [], [], [], [], []⟩
  | 3 => ⟨[], [1], [], [], [0, 1], [], [-2], [0, -1], [0, -1], [0, 0, -3], [0, -3], [], [-1], [], [], [], [], []⟩
  | 4 => ⟨[1], [0, 3, 2], [0, -1], [], [], [], [], [0, -1], [1], [], [7, 0, -7, -5], [0, 0, -2], [], [], [], [0, 0, 3], [0, -3, 1], [0, -1]⟩
  | 5 => ⟨[0, -1, -1], [], [1, 0, 2], [1], [0, 2, 1], [], [0, 1], [], [0, 0, 1], [-5, 0, 5, 4], [0, 1, -1, -1], [0, 0, 0, -6], [], [0, 0, -3], [0, 1], [], [0, 1], [-1]⟩
  | 6 => ⟨[0, 1], [-1, 0, -2], [], [], [], [], [], [0, 2], [], [0, 0, 1], [0, 3, 0, 3], [0, 0, 0, -2], [], [0, 2, -1], [0, 1], [0, -1], [1], []⟩
  | 7 => ⟨[0, 0, -1], [0, 1], [0, 0, 2], [], [0, 1, 2], [0, -2], [], [0, 0, -1], [], [-2, 0, 2, 1], [0, 1, -4, -1], [0, 3, 0, -6], [], [0, 0, -3], [0, 1], [], [0, 1], [-1]⟩
  | 8 => ⟨[0, -1, 1], [], [0, -1], [0, -1, -3], [0, 0, 1], [2, 0, 3], [0, 0, 1], [], [0, -1], [0, -2, 5, 2], [], [-5, 0, -2], [0, 0, 3], [], [0, -3], [], [], []⟩
  | 9 => ⟨[1], [0, 1], [], [0, 2], [-1, 0, -1], [], [0, 0, -1], [0, 1, 1], [1, 0, 2], [0, -6, 0, 6], [4, 0, 1], [], [0, -1], [0, 2], [1], [], [], []⟩
  | 10 => ⟨[0, 2], [-1], [0, 0, 1], [], [], [], [], [0, 2, 1], [0, -1], [0, 0, 1], [0, 6], [0, 0, 0, -5], [], [0, 2], [], [0, -1], [1], []⟩
  | 11 => ⟨[], [], [0, -1], [0, 2], [-1], [], [0, -2, -1], [], [2, 0, 1], [0, -6, 0, 3], [1, 0, 1], [0, 0, 3], [0, -2], [0, 1], [2], [], [], []⟩
  | 12 => ⟨[], [0, 1], [], [], [0, 0, 1], [], [0, 3], [-3, 0, -1], [0, 0, 1], [0, 0, 0, 7], [0, 0, -3], [], [], [-3], [], [], [], []⟩
  | 13 => ⟨[-1], [0, -4], [0, -1], [], [], [], [], [0, -1], [1], [], [-15, 0, 15, 10], [0, 0, 5], [], [0, -1], [1], [0, 0, 0, -3], [0, 0, 6], [0, -3]⟩
  | 14 => ⟨[0, 1, -1], [], [-1, 0, -3, -2], [-1], [0, -3, -1], [], [0, 1], [], [0, 0, 1], [9, 0, -9, -6], [0, -4, 1, 4, 3], [0, 0, 0, 9, 2], [0, 1], [0, 0, 0, 3], [0, 0, -3], [], [0, 0, 0, -6], [0, 0, 3, -1]⟩
  | 15 => ⟨[0, 1], [1, 0, 3, 2], [], [], [], [], [-2], [0, -3, -2], [], [0, 0, -3], [0, -7, 0, -2, 1], [0, 0, 0, 3], [-1], [0, 0, -3], [0, 3], [0, 0, 0, 6], [0, 0, -3, 1], []⟩
  | 16 => ⟨[], [0, -1, -1, -2], [0, 0, 0, -1], [], [0, -1], [], [], [0, 0, -1, -1], [0, 0, 1], [4, 0, -4, -3], [0, -5, 0, 5, 7], [0, -4, 0, 10, 5], [], [0, 0, 0, 1], [0, 0, -1], [0, 0, -1, 3], [0, 2, -1, -2], [-1, 0, 2]⟩
  | 17 => ⟨[0, 1, -1, 1], [], [0, 1, 1], [0, 1], [0, 0, -2, -1], [-2, 0, -4, -2], [0, 0, 1, 1], [], [0, -1], [0, 6, 0, -6, -9], [0, 0, -1, 1, 1], [7, 0, -1, -1, 8], [0, 0, 0, -1], [0, 0, 1, -3], [0, -1, 1, 5], [], [0, 0, 3], [0, -1, -1]⟩
  | 18 => ⟨[-1, 0, -2], [0, -1, -1], [], [], [1, 0, 2, 1], [], [0, 0, -1], [0, 1, -2, -1], [-1, 0, -2, -1], [0, 8, 0, -8, -7], [-6, 0, -1, 2, -3], [0, 0, -1, 0, 4], [0, 0, 1], [0, -1, 0, -3], [1, 0, -2], [0, 0, -3], [0, 1, 1], []⟩
  | 19 => ⟨[0, -1], [1, 0, -1], [], [], [], [], [], [], [], [0, 0, -1], [0, -7, 0, -1, 2], [0, 0, 0, 4], [], [0, 0, -2], [0, 2], [0, 0, -2, 3], [0, 0, -3], []⟩
  | 20 => ⟨[0, 0, 1], [], [0, 0, 0, 2], [0, -1], [1], [], [], [], [0, 0, -2], [0, 5, 0, -2, -2], [-1, 0, -2, 0, -1], [0, 0, -2, 0, 2], [0, 0, 2], [0, 0, 2, -3], [0, 0, -1, 1], [], [0, -2, 3], [0, -2]⟩
  | 21 => ⟨[], [0, 0, 0, -2], [], [], [], [], [0, -1], [1, 0, 2], [], [0, 0, 0, -4], [0, 0, 0, 0, -1], [0, 0, 0, 0, 2], [0, -2], [0, 0, 4, -1], [], [0, 2, -3], [0, 2], []⟩
  | 22 => ⟨[0, 0, 1], [0, -1, -1, -2], [0, 0, 2], [], [0, 0, 2], [0, -2], [], [], [], [2, 0, -2, -1], [0, -4, 2, 4, 7], [0, -1, 0, 4], [], [0, 0, -1, 1], [0, 1, -1], [0, 0, -2, 3], [0, 4, -1, -2], [-2, 0, 2]⟩
  | 23 => ⟨[0, 0, 0, 1], [], [], [0, 0, -1], [0, -1, -1, -1], [0, 0, -1, -2], [], [], [0, 0, 0, 1], [0, 4, -1, -4, -6], [0, 1, -1, 2, 1], [2, 0, -3, 2, 8], [0, 0, 1, -1], [0, 0, 2, -3], [0, -2, 1, 5], [], [0, 0, 3], [0, -1, -1]⟩
  | 24 => ⟨[0, 0, -2], [], [], [0, 2], [0, 0, 1, 2], [], [0, 0, 1], [0, -1, -1, -2], [], [0, 2, 0, -2], [-2, 0, 0, -1, -3], [0, 0, -1, 0, 4], [0, -1, 1], [0, -2, 0, -3], [2, 0, -2], [0, 0, -3], [0, 1, 1], []⟩
  | 25 => ⟨[0, 1, 0, 2], [0, 0, 2, -2], [0, -2, 1, -3], [], [0, -2, 1], [2, 0, 3], [], [0, 0, 1, -1], [0, -1], [0, 3, -2, -3, -2], [0, 6, -3, 0, 3], [1, 0, -3, -1, 9], [], [0, 0, 4, -7], [0, -4, 1], [], [0, 0, 4], [0, -1]⟩
  | 26 => ⟨[0, 0, -2, 1], [], [0, 1, -1], [0, 3, -1, 2], [0, 0, 0, -1], [0, 0, 4, -4], [0, 0, -1, 1], [], [0, 0, -1], [0, -7, 5, -3, -5], [], [0, 10, -7, 5], [0, 0, -4, 7], [], [0, 0, -10], [], [], [0, 3]⟩
  | 27 => ⟨[0, 1], [0, -1, 1], [], [-2, 0, -3], [0, -1, -3, 1], [], [0, 2, 0, 2], [0, 0, 1, -1], [0, -1, 1, -3], [2, 0, 7, -1, -9], [0, -6, 6, -3], [0, 3], [0, 4, -1], [0, 0, 6], [0, 1], [], [0, -3], []⟩
  | 28 => ⟨[-1, 0, -2, 1], [0, -1, -1], [0, -1, 0, -2], [], [0, 0, -2], [], [], [0, -1, 0, -1], [1, 0, 2], [0, 4, 0, -4, -1], [-7, 0, -1, 3], [0, 0, -1, 0, 10], [], [0, -2, 2], [2], [0, 0, -3], [], []⟩
  | 29 => ⟨[0, 1], [], [-1, 0, -1], [-1, 0, 0, 1], [0, 0, -1], [0, -2, 0, -1], [0, 1, 0, 1], [], [0, 0, 0, -1], [5, 0, 5, -3, -6], [0, -3, 1, -1], [0, 7, 0, -2], [0, 2, -2], [0, 0, 3], [0, 3, -2], [], [0, -2], [-1]⟩
  | 30 => ⟨[], [1, 0, 1], [], [], [0, 1, 0, -1], [], [-2, 0, -4, 1], [0, 0, -1, 1], [0, -1, 0, -2], [0, 0, 5, 0, -14], [0, -9, 0, 3], [], [-2], [0, -3, 2], [], [0, 2], [1], []⟩
  | 31 => ⟨[0, -2], [1, 0, -4, -2], [0, 0, 1], [], [], [], [], [0, 0, 1], [0, -1], [0, 0, -1], [0, -14, 0, 6, 7], [0, 0, 0, 6], [], [0, 0, -2], [0, 2], [0, 0, -2], [0, 0, 0, -1], [0, 0, 1]⟩
  | 32 => ⟨[0, 0, 2, 1], [], [0, -1], [0, -2], [1, 0, -2, -1], [], [0, 0, -1], [], [0, 0, -2, -1], [0, 10, 0, -7, -6], [-1, 0, -3, 1], [0, 0, -2, 0, 8], [0, 0, 2], [0, 0, 2], [0, 0, -2, 1], [], [0, -2, 2], [0, -1]⟩
  | 33 => ⟨[0, 0, -1], [0, 1], [], [], [], [], [0, -1], [1], [], [0, 0, 0, -5], [0, 0, -3, 0, -4], [0, 0, 0, 0, 4], [0, -2], [0, 0, 2], [0, 0, -1], [0, 2, -2], [0, 1], []⟩
  | 34 => ⟨[0, 0, 0, 1], [0, 1, 1], [0, -2, 0, -1], [], [0, 0, -2], [], [], [0, -2, 2], [2, 0, 1], [0, 4, 0, -3, -1], [0, 0, -2, -2], [0, 0, -3, 0, 5], [], [0, -2, 4], [2], [0, 0, -1], [0, -2, 1], [0, -1]⟩
  | 35 => ⟨[0, 0, -1], [], [], [0, 0, 2, 1], [0, 1], [0, -2, 0, -1], [0, 2, -2], [], [0, 2, 1], [0, 0, 4, 1, -3], [0, -1, 0, -1], [0, 7, 0, -5], [0, 2, -4], [0, 0, 1], [0, 6, -2], [], [0, -1], [-2]⟩
  | 36 => ⟨[0, 1], [], [], [], [0, 1], [], [-2, 0, -1, 1], [0, -1, -1], [0, -1, 0, -1], [0, 0, 6, 0, -7], [0, -6, 0, 3], [0, 0, 0, -2], [-2], [0, -4, 1], [0, 1], [0, 1], [2], []⟩
  | 37 => ⟨[0, 0, -3], [0, 2], [0, 0, 0, -1], [], [], [], [], [0, 0, -3, -1], [0, 0, 1], [0, 0, 0, -4], [0, 0, -5], [0, 0, 0, 0, 9], [], [], [], [0, 3, -1], [0, 1], []⟩
  | 38 => ⟨[], [], [0, 0, -1], [0, 0, -3], [0, 2], [0, 0, 0, -2], [0, 0, 3, 1], [], [0, 0, 0, 1], [0, 0, 7, 0, -7], [0, -2, 0, 1], [0, 0, 0, -3], [], [0, -3, 1], [0, 3], [], [3], []⟩
  | 39 => ⟨[], [0, 0, 1], [], [], [0, 0, 0, 1], [], [0, 0, -4], [0, 2, 0, -1], [0, 0, 0, -1], [0, 0, 0, 0, -15], [0, 0, 0, 5], [], [], [0, -4], [], [-3], [], []⟩
  | _ => Vec18.zero []

def endpointRowVec (w : Fin 40) : Vec18 ℤ :=
  match w.val with
  | 0 => ⟨1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 1 => ⟨0, -2, -1, 0, 0, 0, 0, -1, 0, 0, 3, 3, 0, -1, 0, 0, 0, 0⟩
  | 2 => ⟨1, 0, 0, 0, -1, -2, 1, 0, 0, -3, 0, 0, 1, 0, 0, 0, 0, 0⟩
  | 3 => ⟨0, 0, 0, 0, 1, 0, 0, -1, -1, -3, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 4 => ⟨0, 2, 0, 0, 0, 0, 0, 0, 0, 0, -5, 0, 0, 0, 0, 3, 1, 0⟩
  | 5 => ⟨-1, 0, 2, 0, 1, 0, 0, 0, 1, 4, -1, -6, 0, -3, 0, 0, 0, 0⟩
  | 6 => ⟨0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 3, -2, 0, -1, 0, 0, 0, 0⟩
  | 7 => ⟨-1, 0, 2, 0, 2, 0, 0, -1, 0, 1, -1, -6, 0, -3, 0, 0, 0, 0⟩
  | 8 => ⟨1, 0, 0, -3, 1, 3, 1, 0, 0, 2, 0, 0, 3, 0, 0, 0, 0, 0⟩
  | 9 => ⟨0, 0, 0, 0, -1, 0, -1, 1, 2, 6, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 10 => ⟨0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, -5, 0, 0, 0, 0, 0, 0⟩
  | 11 => ⟨0, 0, 0, 0, 0, 0, -1, 0, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 12 => ⟨0, 0, 0, 0, 1, 0, 0, -1, 1, 7, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 13 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 0, 0⟩
  | 14 => ⟨0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 3, 0, 0, -6, -1⟩
  | 15 => ⟨0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 6, 1, 0⟩
  | 16 => ⟨0, -2, -1, 0, 0, 0, 0, -1, 0, 0, 7, 5, 0, 1, 0, 3, -2, 0⟩
  | 17 => ⟨1, 0, 0, 0, -1, -2, 1, 0, 0, -9, 1, 8, -1, -3, 5, 0, 0, 0⟩
  | 18 => ⟨0, 0, 0, 0, 1, 0, 0, -1, -1, -7, -3, 4, 0, -3, 0, 0, 0, 0⟩
  | 19 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 3, 0, 0⟩
  | 20 => ⟨0, 0, 2, 0, 0, 0, 0, 0, 0, -2, -1, 2, 0, -3, 1, 0, 0, 0⟩
  | 21 => ⟨0, -2, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, 0, -1, 0, 0, 0, 0⟩
  | 22 => ⟨0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 1, 0, 3, -2, 0⟩
  | 23 => ⟨1, 0, 0, 0, -1, -2, 0, 0, 1, -6, 1, 8, -1, -3, 5, 0, 0, 0⟩
  | 24 => ⟨0, 0, 0, 0, 2, 0, 0, -2, 0, 0, -3, 4, 0, -3, 0, 0, 0, 0⟩
  | 25 => ⟨2, -2, -3, 0, 0, 0, 0, -1, 0, -2, 3, 9, 0, -7, 0, 0, 0, 0⟩
  | 26 => ⟨1, 0, 0, 2, -1, -4, 1, 0, 0, -5, 0, 0, 7, 0, 0, 0, 0, 0⟩
  | 27 => ⟨0, 0, 0, 0, 1, 0, 2, -1, -3, -9, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 28 => ⟨1, 0, -2, 0, 0, 0, 0, -1, 0, -1, 0, 10, 0, 0, 0, 0, 0, 0⟩
  | 29 => ⟨0, 0, 0, 1, 0, -1, 1, 0, -1, -6, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 30 => ⟨0, 0, 0, 0, -1, 0, 1, 1, -2, -14, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 31 => ⟨0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, -1, 0⟩
  | 32 => ⟨1, 0, 0, 0, -1, 0, 0, 0, -1, -6, 0, 8, 0, 0, 1, 0, 0, 0⟩
  | 33 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 4, 0, 0, 0, 0, 0, 0⟩
  | 34 => ⟨1, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 5, 0, 0, 0, 0, 0, 0⟩
  | 35 => ⟨0, 0, 0, 1, 0, -1, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 36 => ⟨0, 0, 0, 0, 0, 0, 1, 0, -1, -7, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 37 => ⟨0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0⟩
  | 38 => ⟨0, 0, 0, 0, 0, -2, 1, 0, 1, -7, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 39 => ⟨0, 0, 0, 0, 1, 0, 0, -1, -1, -15, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | _ => Vec18.zero 0

def affineCert : List (Fin 18 × ℤ × List (Fin 40 × List ℤ)) := [
  (0, 3887252375665560888521623896011108041448757914, [(0, [3667394711823965453728418787161921865402358729, 5342558188474370821030961770758187023756581766, 3559745468170325078171300672937599585750538883, 7561381078456214771982773545273827029737634762, 2664516295456818613094521009500099326993224695]), (1, [-5299207781637038336281672788052750305642536596]), (2, [2334594303361943047406833039319805128358367309, 13965638917670914961183094865887214853117159447, -20282092717782138102151042518805698186979694169, 25175718006706136429920655219342209241378480866, 24309419917856960428257739902753010034122007675]), (3, [-1917578110510591765622503254861572983606814019]), (4, [1842061954778996596105399569020541647130476969]), (5, [-4290404355660816486609307332276162849747466063]), (6, [-12219390833500971193953322569332154531960488519]), (7, [6239270446837792113013469428259770683090453630, -48185421716545925991413691257368487872769489904, -13372636598046367343889800821967336741305134675, -15096771852569917105263155700788588920220533105, -2564951322523364861670308709450025671977807479]), (8, [-5379032771781949473277178318896991630120600631, 6615804835310296435598099437384811581281168379, -9444953171354356629810399849153495714397342202, -10442736190823088653827428674033636112346561021, -633917119924904905857392192717435857401769010]), (9, [2305259721351324387676960207556473479163116312]), (10, [9914131112149646806276362361775681052797372207]), (13, [-431220658394555287040752054059156153913760495, -2357493807487082493254865150372835862646505152, 1382430783579061508672162714561512101786448555, -4372880972853304783367846992041588070732363882, 3433096972045823831126285259956582582031245392]), (14, [-12772446856152006362004326944437916454988734912, -6314932715372234668617374766687193873343812220, -25708330373375006662663929136424633044571974658, -5907935691900506078928687079722047734438178662]), (15, [1917578110510591765622503254861572983606814019, -13142355824358170484784397582256965281588365562, -3672896547964132584639363117665497584019366195, -25892441699514020629406585058255986992274073942, -5907935691900506078928687079722047734438178662]), (16, [25444610404437906074416753793912124584359490211, -31705273679899107443289856473120903966377934497, -22469932409105235026449034978731688409534358830, 101868930457710337642371612510079771600390969, -4151851117257114364377265412388573085187307334]), (17, [-6123341052675339589961713294220383916699705349, 22737763004151873232936514632082479073062465773, -8452292345267906156175251993658908524465015938, -21661153038791325639683223832042888089270099474, -570888515537320286537215403415588823736834000]), (18, [5871090200121505993249966615733382970971573053, 21574201563020987148325436617045877009648479606, 5001462728399255066167243134447269043121196734, -2922208798799356249099880425270991650210092106, -4407244069642626957898249816752253659180741496]), (19, [6629772770902750700717833064972651893001366878, 9151893696517884483101812181153628425760567998, 847808473547326128562174873423603086188804820, 43182354318471301289335820017635926713494193713, 16299186353125567592135209466839384541853308156]), (20, [495049667780981971910575277395723701928332818, -58069627961900678463091473397758998108294478228, 11639741294039918916105780414082062675395955492, 4069647729129378242690602397462830652107308401, -3019988794463310075155079660856395832517139122]), (21, [-8049764987088360793522862907461527156373054375, -28895272949726942083647204756770760098589186510, -74859188591737639871213573221705029927351112113, -17206488474535374050533446474623834633552150089, -2152029014689388342626112501626769905740890814]), (22, [-16770462346372064264404551231368840447292689659, 35934490625939310592411772777582964259147799037, 47982385192028004177570600034207472736389020316, 8117116904967347885339313207901101527544124652, 3101633119978382761225715364949866594241601894]), (23, [8356265895355509940015318220190560776437019503, -32453359100782639945330576335043741714996384841, 5676503611065082373075834172094583462289048985, 23498405529968815281267109930378580406988913806, 570888515537320286537215403415588823736834000]), (24, [-5009762992919431557863863884695327434121114271, -16699315870712881999271339617271516364115917950, -14053444400498161961993119056901826194400910603, 5199930466567569276987216470492292429075851811, 5223610829284623554104204569232522662107509870]), (25, [-744308280893390116684534975323392286579104718, 14072808769798494521342353003750351332820330214, 10646988222501379747045559936391192837859307834, -4961331938766558660082122171965349497656987863, 1101811017410656739474562454188063414795185374]), (26, [-5899715977986921832716205503966887239024048146, 3047202825511088204414271444821278811356142497, -955388284900268798948298277630956718991606397, 219340259447270125743848252587410437190535802]), (27, [0, -5782697051678237514014637748252223988752694082, 20679343202044792820114729654558205434194891048, 4849177377219533586063974367878008252407901655, -816366759641996596205954752480269002926768374]), (28, [3786802252198813179061612894106352438831918134, 5403975586067999592884979242604740712165067292, 12750875972658079086967460714749931658198963087, 16944241645007855395533723238229685664990602244, -5223610829284623554104204569232522662107509870]), (29, [6147448197129246827988186572841948476882901540, -4976274807963299129229977776123948499485240379, 5532271741387057717434456140335478263215112140, -4218643642057924471140521937352346631629849756]), (30, [0, 8851951468697353998175090249980802431840899499, -2729202155253395482746023456403960325309250417, 17978966906754910961565424423065974594212169388, 2203622034821313478949124908376126829590370748]), (31, [-8935032492254075088394793272529125372164483190, -10067190970055229134004422755353965839048010120, -3342145733696017600063354945515203327087838474, -14204129338261297072559012866543744793455873154, -3807499697343042872625586984844634752546767782]), (32, [-7728274858375129031212000472734555059139148288, 30204658244078096603568270965533369639822428014, -33250338798889703018150732108831994640264737853, -11076525952344689870046959251056157903400493497, 3019988794463310075155079660856395832517139122]), (33, [8049764987088360793522862907461527156373054375, 24053271466004728603299928594636656766279341548, 49026161504278416464215369568009892915719762420, -5433453805238468917045348108581386679276967280, -321309066385778344377803026105029595328898492]), (37, [-5453018538441221391710072531911000838526485236, 2928983996688860008072560539928921523666028815, 1898914580252861804391178575526040007735717127, -1354403162673647125802299241776124152480485320, 5253662134667771103851827866576636499982492708]), (38, [768419907117108129225653402518824493054372104, 7129299737490937453247333054029677998017525008, -14019990644893832886178097316521523153412688090, 1391562430491540522730256862494984695410414488]), (39, [0, -4684598631324113262484419129392176345472113132, 11532755567563213806608522050139865015952052340, -8745408853021429336181345346465656251993399836])]),
  (1, 206259608553384245532708711555522925907220, [(0, [203396457525454250782503934558411670967416, 300132298629730613174217032391092279684059, -80420764073641865634917482915369811263959, -17505367355309253709164876796605856183674, 730419292496002903614636497347996712238008]), (1, [-856326747847249602174423870602127526191467]), (2, [679179106400117966113333891320337292921507, -161375025641886596343387437666554516551626, -2271608997638938714287977907621432630623193, -922948510340902010934038857128259280588055, 81882912333878360728395560232029871514828]), (3, [167055306098944906189500708303755534654601]), (4, [972992284969482918465435430470158240490844]), (5, [747057018840483966500346828691667312803339]), (6, [40794861953877167346358954568447137285977]), (7, [535534471464408787034412518303524153826889, -896611949706529344115118220823105593939801, 3003303585044385949371137464987691678164748, 1454817582761719591015539181139058151905096]), (8, [441737252071313209458978116507288433495813, 886904359245870163404087968406920270509745, -1118469969496475455488263645070209594220592, -784799787945836812458197767043028831059019]), (9, [-516126457916298177051898390561720430995242]), (10, [475331595962421009705539435993273293709265]), (13, [136562357983445839877061334647441102411185, -125433897751704513605298377985125801112639, -219026859964711724642550983976020318754836, -142993552645228902533850225739486928179895]), (14, [92084108796383298893374172004952472143718, -217266547153073131218953137577106081664751, -241254332711361943058133641144284284083603]), (15, [-167055306098944906189500708303755534654601, 71395646193910026295395302150013729396751, -443810935858956653434663969836547826581758, -328582108577200677340697576776992786679081]), (16, [1106492004830798588583464747863160673096754, -1205688555134291252375254380970616301687521, 381497394034821277429750779489206175141573, -201104906359515540848378172335981984196820]), (17, [302538512290325764702864521386363832345109, 833927363313419246610495882233461655934918, -849330296000186988015071812015393230989823, -771405991040689806014123636386556321419006]), (18, [494789619794119507488482181589281392495820, 314890157970564679030591880720904255867765, -1366140809435503227550868088118802811798974, -247950148018741894966626875154980394311224]), (19, [1438956689763239807236233696893236205437795, -1445692659078803325845525531386373774469029, -309551769232472296070957534427302919915568, 584256486441110066252768573171674702383267]), (20, [-1121264466067723543951418610205899505347380, -2821304228733820848274157964008800788759500, -530976236391814325512522486620149587305389, 484273197730444505427284275881159175598804]), (21, [1963990364792784064517485989600814556094556, 141788345777952908563882718381643684035665, -1600811529826851484487326772268908420236688, -486655936518584105739235716978507215676803]), (22, [-1182438649389837021805931430112364843732548, 1383081218167989525192359439197477050170377, -219000701181638354287195527092815681612469, 131019084427577926743154526978805926991820]), (23, [115057707052636569565476263976409971107003, -276441061740679711735171042739395027685962, 464812766495680929099963733714747641733231, 684078215174851071731559700753847818823528]), (24, [-183741111086293061659414370613555604673232, -363182264071190822782772488943868355092729, 1569293464401252639592914744224393524084060, -982135503019156859446117608336132595635708]), (25, [-139198739780987444756113595120924601150704, -44908263813778483958138341295584463820865, 710035522430230133192792828911649745146351, 416570114586646491634012071621331158471803]), (26, [-103634734883754783919533393192120504556043, 300182076485698627824460368139385398550282, 329663045191264503505405519075221813499486, -12475396552262676326080562233244071799354]), (27, [0, 68215034043084217153420822662680682115841, -33826446808557726277553424386138875614028, 746912717135065166951203544519961516922141]), (28, [554291725079284277589803743077118335813084, 671085060440998640110815818608701421815096, -500470612597182755761844208419234075948644, -12031324531756217036564687063913202762244]), (29, [-24206196356017298506361234633622452261886, -300265973324622653987489963916611468601510, 198025033062048683699618926398815900799064, 24950793104525352652161124466488143598708]), (30, [0, 675661372646573940204951526541653583406588, 664410206013633032376102071502056528933086, -834698012199804614823008512752563358619462]), (31, [-716570623293557384651626594775992848535333, 984368550993194850325068405169987732027769, 655585483271688048323472302276915969582154, -188410464713325449130250286062640672269081]), (32, [-93048069168148391371465896503513989111098, 2252245927277464179309511322880253044371346, 879586382196197173419318641949217133799915, -47634318401250834014464597717616662621414]), (33, [-1963990364792784064517485989600814556094556, -863036526587590033384802440161122028985515, 382300613443269047962814037994795863063090, 971369779396028654171544805107402873626903]), (37, [-726698388932500642413003646112020121818393, 191920132656364363662415391651951871781727, 426041880748811254679081964971247811256452, -55996392876022489125960116637866734496493]), (38, [-172042152638766059017299463520573476998414, -182627789299051787959549998184608138455693, 167773581607717591600119771515918221289976, 99803172418101410608644497865952574394832]), (39, [0, -898740541571266701430303109632593598816807, -205378626553563168450099007209854563629524, 483172933902833587461540938971151473024791])]),
  (4, 55140517361908442196872015625397680390, [(0, [-53628045507704947883618736040965651912, -370121885594045794874432970468481903290, -806833376692190580541795571589581266796, -796665888855325192609545258626217982576]), (1, [245869856808167480823753512409490759473]), (2, [-568737352124982094734528155353512004647, 1044332823195078767013883770256422780288, -523605531470505107427184812632259295077, -952615742117386051017163149836910576619]), (3, [-82212943206212442976377884433648057288]), (4, [-226079090220223431148003226433227525094]), (5, [-563663158411902383987538634871652657383]), (6, [-205543721220283989705472308791760298230]), (7, [790344918023011055808380135323565766983, 1678185853195494848145069601180318146290, 312220777737187872446245989284908353439, -526842444329391264012169535788606349131]), (8, [-865465367417510908020845932089532970054, -923237795473133027364555747075868471572, -201546888048476005383538575540190691637, -12766721338029854655002787984121384802]), (9, [209140700328461638586801727969034159830]), (10, [-3596979108177648881329419177273861600]), (13, [-9513797136520317928685123552565341874, 41380650408715662026163955588909057210, 47660170103348256157010055287854381486, 21040918902986548422515350572473076588]), (14, [-106043608431775720634626274724683232836, -302556929461897196772442108193032734958, -165131829395474581598026086922759680284]), (15, [82212943206212442976377884433648057288, -458539378382590279712376114812532116072, -208691324708254549117190183937393277444, -165131829395474581598026086922759680284]), (16, [401729709093041635962888784832432048572, 2944557484868257623319430616511199284249, 96694273225052325653417060325646262150, -4415173884134086514510704063954288200]), (17, [-803727369248883732516872215347934798506, -1162913942830440450360143418802103925320, -46167483226086363118749463431592058635, -66323949061157232972333084237061988988]), (18, [-42706425049053250240442327571894899915, 959609641203342196245914412195915816542, 120641864590805703542342829382380507443, -44215966040771488648222056158041325992]), (19, [-454209232177884493414699697361285976184, 221824045257014578095881214117910174383, 413290032539634326482438492294779069172, 417564299555662321087785593136555982152]), (20, [631929298406362764525577929720059340661, -497295944746258147274764568759007036356, 68452352989155699540493057020656340438]), (21, [-1315080196663356643168150228319989560185, 492756674586025108305873115327347974489, -57095665648836715965057518233573540171, 30970444388369229104689943966178461392]), (22, [-369764635424502869582673040245443869136, -2378564544008695970741074759426400317190, 186684508867409954875957145866839973824, -61844547977592522954707364654609256796]), (23, [618513374743002206004951065123140283862, 1432511570562845047874240691880169602076, -27839860416512212032077890020779101439, 66323949061157232972333084237061988988]), (24, [7100881845705897069976587296628961581, -937123626674134565303702612990323062196, 412273184121883133043959016308504736814, 22107983020385744324111028079020662996]), (25, [61737998168627175503973716741598171548, -276715414738925900122792936795082980448, -295440351462054902095021985561262675, -4415173884134086514510704063954288200]), (26, [73040778430024259144855234199845387312, 156760899222193573688612099559162469371, -8259308949842107929990002511289666952]), (27, [0, 71602974714349860379927202853478780331, 119187449313539674798684783208290954357, 22107983020385744324111028079020662996]), (28, [-208496049321233672690690481923661300338, -346200802860970153294225573563096993132, -373927079998452764065763812240763466957, 8830347768268173029021408127908576400]), (29, [111117802144855431381615795206542580100, -260940423442740060039091702592412473119, 110866352007909117839637809544339157474]), (30, [0, -105123780029312104275162520059120541311, -302421671336305334232038851704095693035, 22107983020385744324111028079020662996]), (31, [58712981562515074503042733668205860146, -289823577852218208496231158969535155662, -389218766278171029434904265608632384564, -32612385672021362659589949485632590292]), (32, [-271313610159234485617843122512766948614, 444426300344649078325870631150144927330, 195523851205473164610714289428548877144]), (33, [1315080196663356643168150228319989560185, -267601860820189377399522023122457246420, -534071110198833299010261564175487453630]), (37, [-456922324469224184899572594779562940033, -1039974349939360671829221095930438530449, -161510920635780326618753620673683578101]), (38, [69713566776153879528933909323011386610, 875626306129785649077371899942308206225, 108805866296818169795217841986260389220]), (39, [0, -387208757693070305370638685456551553423, 25000369562440597002555629980497448299])]),
  (8, 1, [(0, [1])]),
  (5, 289320928714861178145910429771044, [(1, [250091141481347430897154686780738]), (2, [-380749348165370091745636520342775, 386442017671198582426345841336517, 18673156151434084115881079839148]), (3, [-123147395765640796551276549473828]), (4, [-352544295150075774826854322305218]), (5, [-264718695168359612231309226470946]), (6, [380816141589029628321934441906344]), (7, [-157975404482181623816727468318740, 951326636549172240443075858562915, -764927728106277301105729760291049]), (8, [-418708310204617937962879269515842, -97994855056915057728439044303249, 51523179029658291302867389999032]), (9, [74197078891665870021264391072728]), (10, [-455013220480695498343198832979072]), (13, [-105463246956945064579717782040238, -157862435110349979909972711722420, 78163233573142854427113931260396]), (14, [134495290313169493941243434263410, -937213219842043167473256123410]), (15, [123147395765640796551276549473828, -135870304627819270061009133669506, -937213219842043167473256123410]), (16, [-685529801171493885788218183185979, 1485728582160441800143549037461305, -313677425871123406147623820016716]), (17, [-511047345048968059147951345270975, -198525086823974127252022702084528, -1913344599112126390603639025656]), (18, [-163141121679672273563381756991316, 732809742098742059181053138357663, -94670947469464386769821057394963]), (19, [-355766793213329325000234757853568, 110319149705586965949325169294624, -41088588439758549802041941171099]), (20, [469087799599965101953572146727100, 677955670728168210865844603752649, -64606812417459464000521861676306]), (21, [-1333846895026594199050913882370209, 673859147710833942798155684526638, 277369241869958967356590573195843]), (22, [563344269069097068131585509183623, -1305099362536856197431538562997644, 434803674323708896711726204695031]), (23, [715734217403303128166689965093613, 173952581374263879651749940210726, 1913344599112126390603639025656]), (24, [36186674332715457722119561337131, -390549126114262069792933821248539, 138645039170595386125224523703354]), (25, [52321429513080467887883139130389, -94375352661672731381278277650752, -13477833038341154693876143201969]), (26, [21282330593527834685395981547007, -35108947250101215054278141905562]), (27, [0, 40351456795064440504121342467860, -20733151911780258125064956133989]), (28, [-64028600200913439109779330748087, -165896635707958486685254344487494, 16248371779036866101538045635448]), (29, [-18464637316159014426916140391581, 164501320452948656032567224431909]), (30, [0, -128848390540540342170300092801440, 43379648422672642640733551293634]), (31, [106674007515558630867129939407245, -92118959460557884993686719264571, -243189710125013024295678025480040]), (32, [-453760687354701569947685433801115, -598603272538285825994297013242342, 64606812417459464000521861676306]), (33, [1333846895026594199050913882370209, -425984482102085596008033624490612, -330669206369316961099123541032075]), (37, [-151314903788032929737827913203010, -431852480191089238730734714681644, 192400556593154210025132434999115]), (38, [24732359630555290007088130357576, 72477775609082244191937762203050]), (39, [0, -126582544157477639730739782845434])]),
  (7, 2957626347724380503200142690748, [(1, [6651654579185649594380374339658]), (2, [-731741859840477547368164196452, 37936014944047200651274300308203, -36852063369596075252017190232102]), (3, [2748047461497414924283349913876]), (4, [-8092839191503502686739001020936]), (5, [-9719085401654233463031651029408]), (6, [-44796366351602140324203141822009]), (7, [42290197412774912257228869657825, -65335555427277269268371455988552, 28952221543022664574641665222741]), (8, [-13520538090176335671069704150557, 13475587340112527827831882644967, 1730272914668801195132331264128]), (9, [11404416793930604505691194907452]), (10, [33391949557671535818511946914557]), (13, [-3941611922906811975386805029284, -267129630996581570031281266716, 2481030980143544022081083555540]), (14, [517435398424876595428604201172, 576683199750328912626856160580]), (15, [-2748047461497414924283349913876, -68349695428719076649633638696, 576683199750328912626856160580]), (16, [34704500861017136440370707237449, -34004437766965179564898293389803, -17270054116703590698437804794610]), (17, [-11433015871123876311396884501803, 21961793205477117280934024596281, 2987507264763437174805905066476]), (18, [-956971366915324907620070167862, 15428119554101836154537618420995, -562071031882828804347611321438]), (19, [12776205514168841658886700100816, 18652744635691466397823671518, 1039322980767721740513943154090]), (20, [32256905344751367363636177426572, -46516489800477227780002140031201]), (21, [-234226824626958519784324402729, -26868542401395048581404686390922, -10663054348984874915158071346730]), (22, [-28885416965949591361737917415869, 43800649092046156937439171540691, 17558395716578755154751232874900]), (23, [9841449825248956678172745166201, -18612788367329488191997260529929, -2987507264763437174805905066476]), (24, [-14216086375668103133601411241616, -16196967330858363480821917862865, 5235791392294752392196350352228]), (25, [-7254479003512457531915819572566, 3458473631744125438816977708200, -438537876053675913153531095050]), (26, [-79684023387625303439378320877, -717397233412711356700859460512]), (27, [0, -13443365987201378784949857413325, -1493753632381718587402952533238]), (28, [7637342334021044525069064216634, 11419804150519387010637893176700, 9292833872432309218949199039880]), (29, [-9504778940238632511092091034128, -843154951076766638216049952782]), (30, [0, -11129548880087704637982088736086]), (31, [-13011993689130597182828252174448, -10451476948463479645507236944422]), (32, [-23407292788827393262943658549064, 39845785806491769880482756936361]), (33, [3191853172351339022984467093477, 21772295062374424469871472902940]), (37, [-9746280802601710479362830084779, 2173266478151516562351751694949]), (38, [3801472264643534835230398302484, 7099397229893003355382490375479]), (39, [0, -3973057639475255308665669988463])]),
  (9, 17794534565483070732169658, [(1, [-6233645309279816169119968]), (2, [-2757896043186578502610366, -3751984236959236004813314, 10750246853604884282555197]), (3, [-7827013649579542927922432]), (4, [680655583657212020894374]), (5, [5067995653305141626810290]), (6, [-26780915059913120699151347]), (7, [-40360694921752990813423559, 36434226735952000916473515]), (8, [-2380135251306290088959930, -15672674198038843378553310]), (9, [2740548852318839602081029]), (10, [24040366207594281097070318]), (13, [4395384605632907820611492, 3565221544597177204939596]), (14, [3150809775206106583118181]), (15, [7827013649579542927922432, 2505995624012792626719847]), (16, [-37221167937460909957560570, 32402657625487827204366661]), (17, [-3745461626116024602894985, -22753798015158856871561980]), (18, [-1862389851383506848048199, -9706309031101848069947973]), (19, [-26574245237101855035544622, 633180790356033550936266]), (20, [-10930855719626940905223604, 2237305249814258452344778]), (21, [-33399073962977109130165978, -10225298927370316617218810]), (22, [33919392642311572798935682, -34482608119272268803803025]), (23, [7449207356822212630208841, 22108983863965542915163646]), (24, [4689342928785810729902255, 13662684770462090386340611]), (25, [-580859587363703484952437, -1214464582908240774176400]), (26, [1957463230918228224469427, -92116307313330565199762]), (27, [0, 6244222260468688486407024]), (28, [-4209292077430022932664432, -4648626060260337071227506]), (29, [4675081921285613546302475, 184232614626661130399524]), (30, [0, 5220404973848041892976069]), (31, [15428977822797339409388877, 6665896611581675825592575]), (32, [10688504850588194815131570, 986765506152311329646892]), (33, [28082264073865723344394726, 6926159647215698562113610]), (37, [774922591246575700486487, -14987401256613913834692893]), (38, [913516284106279867360343, 4952832213060107440572101]), (39, [0, -1856101050721401622667338])]),
  (10, 1531641811370250355102, [(1, [1460048622761113672804]), (2, [-70654060481708566363, -2721670475553822336154]), (3, [-32825411171926881974]), (4, [-518378414818333045549]), (5, [9962754745188337789]), (6, [1586882057883763534797]), (7, [-649727782141013851517, 2078665808476541392288]), (8, [1119624351384363362358, -1200189766435681375115]), (9, [-250191788513490710865]), (10, [-1336690269370272823932]), (13, [-323320817819522040370, -128025689905326969754]), (14, [-363113681891100109037]), (15, [32825411171926881974, -396959830222769954425]), (16, [-287965481537733145531, 53289983750702979701]), (17, [1101662218367836854532, -2167400559812300241420]), (18, [-447526624025420761259, -2006094964792126419492]), (19, [-239000161955611369901, 745878966382204723875]), (20, [-721661068503637252360, 169230741658349226940]), (21, [652104159641527006097, 266494842044944643913]), (22, [242000005907780823035, -133274979592694764480]), (23, [-1438125906824909496878, 2133554411480630396032]), (24, [453559255304050121084, 1558992193301715633055]), (25, [762738041996777823822, 84096385229179683709]), (26, [296482000611629074082, -4835164047381406484]), (27, [0, 836181516738350099050]), (28, [-673063951505390201239, 16441171939228211526]), (29, [443730497117997013189, 9670328094762812968]), (30, [0, 490202362288218636836]), (31, [863948451116503932148, -236989838538786384867]), (32, [1519758492442738056152]), (33, [-818663714282047695341]), (37, [194436965931510696451]), (38, [-83397262837830236955])]),
  (11, 31469053012275, [(1, [13547775937134]), (2, [1847143356099, -13979215913935]), (3, [2427399403539]), (4, [374399917938]), (5, [2108698797726]), (6, [17758880353837]), (7, [-4165916048391, 1748300803291]), (8, [3517722460990, -337408886217]), (9, [-5741962043085]), (10, [-12016918310752]), (13, [-1883403755082, 948087505962]), (14, [1217225842434]), (15, [-2427399403539, 1217225842434]), (16, [-3928054733256]), (17, [9803036833126]), (18, [-5386955274909, 3588152495351]), (19, [1829456219067, -2094977100123]), (20, [-3252233439757]), (21, [5677364673387, -1217225842434]), (22, [3470471192364, 608612921217]), (23, [-10404597473014]), (24, [2111872776402, -2979539574134]), (25, [1245602431371]), (26, [-28278128922]), (28, [-2379600208431]), (29, [-955670400807]), (31, [-493808567520]), (32, [8085875402848]), (33, [-3894418762803]), (37, [725356740639]), (38, [-1913987347695])]),
  (14, 22508694, [(1, [-89657914]), (2, [4113537, 131445969]), (3, [-11174352]), (4, [30744493]), (5, [920865]), (6, [-113872405]), (7, [6232842]), (8, [-25299948]), (9, [56047017]), (10, [65328286]), (13, [6790569]), (15, [11174352]), (16, [21950565]), (17, [-14585037]), (18, [92440290]), (19, [-24552900]), (20, [16109064]), (21, [-39997565]), (22, [-12955800]), (23, [25759389]), (24, [-62002284]), (25, [-17738848]), (26, [1596336]), (28, [40446650]), (29, [-3192672]), (31, [-6815178]), (32, [-71980824]), (33, [41839295]), (37, [-17409193]), (38, [16181373])]),
  (17, 760290, [(1, [1764888]), (2, [30330]), (3, [-106155]), (4, [-1294758]), (6, [-1193034]), (7, [997563]), (8, [-35385]), (9, [326789]), (10, [1193034]), (13, [61848]), (15, [106155]), (16, [1640811]), (17, [15165]), (18, [-379024]), (19, [-107106]), (20, [715923]), (22, [-1684167]), (23, [90990]), (24, [-357119]), (25, [-43023]), (26, [15165]), (28, [-39948]), (29, [-30330]), (31, [192867]), (32, [-340269])]),
  (15, 31473, [(1, [76416]), (2, [-75840]), (3, [-124656]), (4, [-101736]), (6, [-194664]), (7, [-1224]), (9, [13988]), (10, [194664]), (13, [7512]), (14, [75840]), (15, [124656]), (16, [-178392]), (18, [13988]), (19, [-76608]), (22, [13200]), (24, [-13988]), (25, [8904]), (39, [-10491])]),
  (16, 12, [(1, [-67]), (4, [-24]), (6, [-132]), (7, [-72]), (10, [144]), (13, [91]), (19, [174])]),
  (13, 6, [(1, [-2]), (2, [2]), (4, [2]), (5, [4]), (6, [-1]), (7, [-1]), (12, [-2]), (14, [2]), (16, [-4]), (21, [2])]),
  (2, 108, [(1, [-18]), (2, [-348]), (5, [42]), (7, [435]), (8, [-90]), (9, [150]), (12, [-28]), (14, [282]), (17, [-108]), (18, [-348]), (20, [282]), (23, [108]), (27, [54])]),
  (3, 3, [(5, [3]), (12, [-1])]),
  (6, 6, [(2, [-16]), (3, [-6]), (5, [16]), (8, [-1]), (9, [-16]), (17, [-3]), (23, [3]), (30, [3])]),
  (12, 1, [(3, [-1])]),
]

def endpointCert : List (Fin 18 × ℤ × List (Fin 40 × ℤ)) := [
  (15, 3, [(13, -1)]),
  (10, 6, [(4, -1), (15, 1)]),
  (11, 2, [(1, 1), (4, -2), (6, -2), (16, -1)]),
  (1, 18, [(0, -2), (1, -4), (3, -5), (5, -2), (6, -5), (12, 4), (18, 5)]),
  (13, 1, [(6, -1)]),
  (16, 1, [(4, 1)]),
  (9, 10, [(0, -1), (1, -2), (5, -1), (12, 2)]),
  (8, 4, [(0, 1), (1, 2), (3, -2), (5, 1)]),
  (6, 1, [(3, -1), (9, -1)]),
  (12, 24, [(0, -2), (2, -3), (8, 2), (26, 3)]),
  (14, 5, [(2, -1), (17, 1)]),
  (2, 2, [(20, 1)]),
  (7, 1, [(1, -1)]),
  (4, 1, [(3, 1)]),
  (0, 1, [(0, 1)]),
  (5, 2, [(2, -1)]),
  (3, 3, [(8, -1)]),
  (17, 1, [(14, -1)]),
]

def affineRowTable (w : Fin 40) (k : Fin 18) : PolyZ := (affineRowVec w).get k

def endpointRowTable (w : Fin 40) (k : Fin 18) : ℤ := (endpointRowVec w).get k

def childIdx (p : Fin 13) (l : H) : Fin 40 := ⟨3 * p.val + l.val + 1, by omega⟩

private theorem wordOfIdx_child : ∀ (p : Fin 13) (l : H),
    wordOfIdx (childIdx p l) = wordOfIdx ⟨p.val, by omega⟩ ++ [l] := by
  decide

private theorem affineRowRec_ok : ∀ (p : Fin 13) (l : H) (k : Fin 18),
    (affineRowVec (childIdx p l)).get k =
      pTrim (sparseDotPoly (affineRowVec ⟨p.val, by omega⟩) (stepColPoly l k)) := by
  decide

private theorem endpointRowRec_ok : ∀ (p : Fin 13) (l : H) (k : Fin 18),
    (endpointRowVec (childIdx p l)).get k =
      sparseDotEnd (endpointRowVec ⟨p.val, by omega⟩) (stepColEnd l k) := by
  decide

/-- Kernel-verified exact equality of the `40 × 18` polynomial table `affineRowTable` with the
actual `Layer.watch (Layer.run ...)` linear functional on all 40 words of length `≤ 3`
(zero `native_decide`). -/
theorem affineRowTable_eq {K : Type} [Field K] (r : K) (w : Fin 40) {v : Layer.Signal K}
    (hsym : ∀ i j, Layer.quad v i j = Layer.quad v j i) :
    Layer.watch (Layer.run (pencilB 1 r) (pencilC 1 r) (pencilT 1 r) v (wordOfIdx w)) =
      ∑ k : Fin 18, pEval r (affineRowTable w k) * v (entryOfIdx k) := by
  suffices h : ∀ (m : ℕ) (w : Fin 40), w.val = m →
      ∀ {v : Layer.Signal K}, (∀ i j, Layer.quad v i j = Layer.quad v j i) →
        Layer.watch (Layer.run (pencilB 1 r) (pencilC 1 r) (pencilT 1 r) v (wordOfIdx w)) =
          ∑ k : Fin 18, pEval r (affineRowTable w k) * v (entryOfIdx k) from
    h w.val w rfl hsym
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro w hwm v hsym
    by_cases hm0 : m = 0
    · have hw0 : w = 0 := Fin.ext (hwm.trans hm0)
      subst hw0
      have hcoef (k : Fin 18) : pEval r (affineRowTable 0 k) =
          (if k = 0 then (1 : K) else 0) + (if k = 4 then 1 else 0) + (if k = 8 then 1 else 0) := by
        fin_cases k <;> simp [affineRowTable, affineRowVec, Vec18.get, pEval]
      simp only [hcoef, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rfl
    · let p : Fin 13 := ⟨(w.val - 1) / 3, by omega⟩
      let l : H := ⟨(w.val - 1) % 3, by omega⟩
      have hw : w = childIdx p l := by
        apply Fin.ext
        simp only [childIdx, p, l]
        omega
      let p40 : Fin 40 := ⟨p.val, by omega⟩
      have hp_lt : p40.val < m := by
        simp only [p40, p]; omega
      rw [hw, wordOfIdx_child p l, layer_run_append]
      rw [ih p40.val hp_lt p40 rfl (layer_step_sym _ _ _ l hsym)]
      simp_rw [layer_step_affine_eq r hsym l, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      simp only [affineRowTable]
      rw [affineRowRec_ok p l k, pEval_trim, pEval_sparseDotPoly r _ _ (stepColPoly_nodup l k)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [stepColPoly_ok l j k]

/-- Kernel-verified exact equality of the `40 × 18` integer endpoint table `endpointRowTable`
with the actual `Layer.watch (Layer.run ...)` linear functional on all 40 words of length `≤ 3`
(zero `native_decide`). -/
theorem endpointRowTable_eq {K : Type} [Field K] (w : Fin 40) {v : Layer.Signal K}
    (hsym : ∀ i j, Layer.quad v i j = Layer.quad v j i) :
    Layer.watch (Layer.run (pencilB 0 1) (pencilC 0 1) (pencilT 0 1) v (wordOfIdx w)) =
      ∑ k : Fin 18, (endpointRowTable w k : K) * v (entryOfIdx k) := by
  suffices h : ∀ (m : ℕ) (w : Fin 40), w.val = m →
      ∀ {v : Layer.Signal K}, (∀ i j, Layer.quad v i j = Layer.quad v j i) →
        Layer.watch (Layer.run (pencilB 0 1) (pencilC 0 1) (pencilT 0 1) v (wordOfIdx w)) =
          ∑ k : Fin 18, (endpointRowTable w k : K) * v (entryOfIdx k) from
    h w.val w rfl hsym
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro w hwm v hsym
    by_cases hm0 : m = 0
    · have hw0 : w = 0 := Fin.ext (hwm.trans hm0)
      subst hw0
      have hcoef (k : Fin 18) : (endpointRowTable 0 k : K) =
          (if k = 0 then (1 : K) else 0) + (if k = 4 then 1 else 0) + (if k = 8 then 1 else 0) := by
        fin_cases k <;> simp [endpointRowTable, endpointRowVec, Vec18.get]
      simp only [hcoef, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rfl
    · let p : Fin 13 := ⟨(w.val - 1) / 3, by omega⟩
      let l : H := ⟨(w.val - 1) % 3, by omega⟩
      have hw : w = childIdx p l := by
        apply Fin.ext
        simp only [childIdx, p, l]
        omega
      let p40 : Fin 40 := ⟨p.val, by omega⟩
      have hp_lt : p40.val < m := by
        simp only [p40, p]; omega
      rw [hw, wordOfIdx_child p l, layer_run_append]
      rw [ih p40.val hp_lt p40 rfl (layer_step_sym _ _ _ l hsym)]
      simp_rw [layer_step_endpoint_eq hsym l, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      simp only [endpointRowTable]
      rw [endpointRowRec_ok p l k, cast_sparseDotEnd _ _ (stepColEnd_nodup l k)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [stepColEnd_ok l j k]

/-- Sparse polynomial linear combination of `affineRowTable · col` (sparse-first for fast kernel
reduction). -/
def affineCombCol (terms : List (Fin 40 × PolyZ)) (col : Fin 18) : PolyZ :=
  terms.foldl (fun acc t => pAdd (pMul (affineRowTable t.1 col) t.2) acc) []

def checkAffineSteps (killed : Fin 18 → Bool) :
    List (Fin 18 × ℤ × List (Fin 40 × PolyZ)) → Bool
  | [] => (List.finRange 18).all killed
  | (piv, c, terms) :: rest =>
    (c != 0) &&
    ((List.finRange 18).all fun col =>
      killed col || (pTrim (affineCombCol terms col) == if col = piv then [c] else [])) &&
    checkAffineSteps (fun col => killed col || (col == piv)) rest

/-- Kernel-verified unimodular `ℤ[r]` elimination certificate over the entire affine chart
`(pencilB 1 r, pencilC 1 r, pencilT 1 r)` (zero `native_decide`). -/
theorem affineCert_ok : checkAffineSteps (fun _ => false) affineCert = true := by
  decide

/-- Sparse integer linear combination of `endpointRowTable · col`. -/
def endpointCombCol (terms : List (Fin 40 × ℤ)) (col : Fin 18) : ℤ :=
  terms.foldl (fun acc t => acc + t.2 * endpointRowTable t.1 col) 0

def checkEndpointSteps (killed : Fin 18 → Bool) :
    List (Fin 18 × ℤ × List (Fin 40 × ℤ)) → Bool
  | [] => (List.finRange 18).all killed
  | (piv, c, terms) :: rest =>
    (c != 0) &&
    ((List.finRange 18).all fun col =>
      killed col || (endpointCombCol terms col == if col = piv then c else 0)) &&
    checkEndpointSteps (fun col => killed col || (col == piv)) rest

/-- Kernel-verified integer elimination certificate at the endpoint
`(pencilB 0 1, pencilC 0 1, pencilT 0 1)` (zero `native_decide`). -/
theorem endpointCert_ok : checkEndpointSteps (fun _ => false) endpointCert = true := by
  decide

private lemma pEval_foldl_pAdd {K : Type} [CommRing K] (r : K) {α : Type}
    (l : List α) (g : α → PolyZ) (init : PolyZ) :
    pEval r (l.foldl (fun acc x => pAdd (g x) acc) init) =
      pEval r init + (l.map (fun x => pEval r (g x))).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, pEval_add]
    ring

private lemma cast_foldl_add {K : Type} [CommRing K] {α : Type}
    (l : List α) (g : α → ℤ) (init : ℤ) :
    ((l.foldl (fun acc x => acc + g x) init : ℤ) : K) =
      (init : K) + (l.map (fun x => (g x : K))).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Int.cast_add, add_assoc]

private lemma list_sum_finset_sum {K : Type} [CommRing K] {α β : Type} [Fintype β]
    (l : List α) (f : α → β → K) :
    (∑ b : β, (l.map (fun a => f a b)).sum) = (l.map (fun a => ∑ b : β, f a b)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

private lemma affineSteps_sound {K : Type} [Field K] [CharZero K] (r : K) {v : Layer.Signal K}
    (hrow : ∀ w : Fin 40, ∑ col : Fin 18, pEval r (affineRowTable w col) * v (entryOfIdx col) = 0)
    (steps : List (Fin 18 × ℤ × List (Fin 40 × PolyZ))) :
    ∀ (killed : Fin 18 → Bool),
      (∀ col, killed col = true → v (entryOfIdx col) = 0) →
      checkAffineSteps killed steps = true →
      ∀ col : Fin 18, v (entryOfIdx col) = 0 := by
  induction steps with
  | nil =>
    intro killed hk hchk col
    simp only [checkAffineSteps, List.all_eq_true] at hchk
    exact hk col (hchk col (List.mem_finRange col))
  | cons step rest ih =>
    rcases step with ⟨piv, c, terms⟩
    intro killed hk hchk
    simp only [checkAffineSteps, Bool.and_eq_true, bne_iff_ne, ne_eq,
      List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨hcne, hcols⟩, hrest⟩
    have hsum0 : ∑ col : Fin 18, pEval r (affineCombCol terms col) * v (entryOfIdx col) = 0 := by
      have hterm (col : Fin 18) :
          pEval r (affineCombCol terms col) * v (entryOfIdx col) =
            (terms.map (fun t => pEval r t.2 * (pEval r (affineRowTable t.1 col) * v (entryOfIdx col)))).sum := by
        unfold affineCombCol
        rw [pEval_foldl_pAdd, pEval, zero_add, ← List.sum_map_mul_right]
        congr 1; refine List.map_congr_left fun t _ => ?_; rw [pEval_mul]; ring
      simp_rw [hterm]
      rw [list_sum_finset_sum]
      refine List.sum_eq_zero fun x hx => ?_
      rcases List.mem_map.mp hx with ⟨t, _, rfl⟩
      rw [← Finset.mul_sum, hrow t.1, mul_zero]
    have hpiv_mul : (c : K) * v (entryOfIdx piv) = 0 := by
      rw [← hsum0]
      symm
      rw [Finset.sum_eq_single piv]
      · rcases hcols piv (List.mem_finRange piv) with hkp | heq
        · rw [hk piv hkp, mul_zero, mul_zero]
        · rw [← pEval_trim r (affineCombCol terms piv), heq]
          simp [pEval]
      · intro col _ hne
        rcases hcols col (List.mem_finRange col) with hkc | heq
        · rw [hk col hkc, mul_zero]
        · rw [← pEval_trim r (affineCombCol terms col), heq, ite_eq_right hne]
          simp [pEval]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hpiv0 : v (entryOfIdx piv) = 0 :=
      (mul_eq_zero.mp hpiv_mul).resolve_left (Int.cast_ne_zero.mpr hcne)
    refine ih (fun col => killed col || (col == piv)) ?_ hrest
    intro col hcol
    simp only [Bool.or_eq_true, beq_iff_eq] at hcol
    rcases hcol with hkc | rfl
    · exact hk col hkc
    · exact hpiv0

private lemma endpointSteps_sound {K : Type} [Field K] [CharZero K] {v : Layer.Signal K}
    (hrow : ∀ w : Fin 40, ∑ col : Fin 18, (endpointRowTable w col : K) * v (entryOfIdx col) = 0)
    (steps : List (Fin 18 × ℤ × List (Fin 40 × ℤ))) :
    ∀ (killed : Fin 18 → Bool),
      (∀ col, killed col = true → v (entryOfIdx col) = 0) →
      checkEndpointSteps killed steps = true →
      ∀ col : Fin 18, v (entryOfIdx col) = 0 := by
  induction steps with
  | nil =>
    intro killed hk hchk col
    simp only [checkEndpointSteps, List.all_eq_true] at hchk
    exact hk col (hchk col (List.mem_finRange col))
  | cons step rest ih =>
    rcases step with ⟨piv, c, terms⟩
    intro killed hk hchk
    simp only [checkEndpointSteps, Bool.and_eq_true, bne_iff_ne, ne_eq,
      List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨hcne, hcols⟩, hrest⟩
    have hsum0 : ∑ col : Fin 18, (endpointCombCol terms col : K) * v (entryOfIdx col) = 0 := by
      have hterm (col : Fin 18) :
          (endpointCombCol terms col : K) * v (entryOfIdx col) =
            (terms.map (fun t => (t.2 : K) * ((endpointRowTable t.1 col : K) * v (entryOfIdx col)))).sum := by
        unfold endpointCombCol
        rw [cast_foldl_add, Int.cast_zero, zero_add, ← List.sum_map_mul_right]
        congr 1; refine List.map_congr_left fun t _ => ?_; rw [Int.cast_mul, mul_assoc]
      simp_rw [hterm]
      rw [list_sum_finset_sum]
      refine List.sum_eq_zero fun x hx => ?_
      rcases List.mem_map.mp hx with ⟨t, _, rfl⟩
      rw [← Finset.mul_sum, hrow t.1, mul_zero]
    have hpiv_mul : (c : K) * v (entryOfIdx piv) = 0 := by
      rw [← hsum0]
      symm
      rw [Finset.sum_eq_single piv]
      · rcases hcols piv (List.mem_finRange piv) with hkp | heq
        · rw [hk piv hkp, mul_zero, mul_zero]
        · rw [heq]; simp
      · intro col _ hne
        rcases hcols col (List.mem_finRange col) with hkc | heq
        · rw [hk col hkc, mul_zero]
        · rw [heq, ite_eq_right hne]; simp
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hpiv0 : v (entryOfIdx piv) = 0 :=
      (mul_eq_zero.mp hpiv_mul).resolve_left (Int.cast_ne_zero.mpr hcne)
    refine ih (fun col => killed col || (col == piv)) ?_ hrest
    intro col hcol
    simp only [Bool.or_eq_true, beq_iff_eq] at hcol
    rcases hcol with hkc | rfl
    · exact hk col hkc
    · exact hpiv0

/-- Every affine point `(pencilB 1 r, pencilC 1 r, pencilT 1 r)` kills `Layer.Blind`. -/
theorem affine_blind_zero {K : Type} [Field K] [CharZero K] (r : K) {v : Layer.Signal K}
    (h : Layer.Blind (pencilB 1 r) (pencilC 1 r) (pencilT 1 r) v) : v = 0 := by
  have hrow (w : Fin 40) :
      ∑ col : Fin 18, pEval r (affineRowTable w col) * v (entryOfIdx col) = 0 := by
    rw [← affineRowTable_eq r w h.1]
    exact h.2 (wordOfIdx w)
  have hzero := affineSteps_sound r hrow affineCert (fun _ => false) (by simp) affineCert_ok
  funext e
  rw [← signal_eq_of_sym h.1 e]
  exact hzero (idxOfEntry e)

/-- The endpoint `(pencilB 0 1, pencilC 0 1, pencilT 0 1)` kills `Layer.Blind`. -/
theorem endpoint_blind_zero {K : Type} [Field K] [CharZero K] {v : Layer.Signal K}
    (h : Layer.Blind (pencilB 0 1) (pencilC 0 1) (pencilT 0 1) v) : v = 0 := by
  have hrow (w : Fin 40) :
      ∑ col : Fin 18, (endpointRowTable w col : K) * v (entryOfIdx col) = 0 := by
    rw [← endpointRowTable_eq w h.1]
    exact h.2 (wordOfIdx w)
  have hzero := endpointSteps_sound hrow endpointCert (fun _ => false) (by simp) endpointCert_ok
  funext e
  rw [← signal_eq_of_sym h.1 e]
  exact hzero (idxOfEntry e)

/-- Every nonzero point `(x, y) ∈ ℙ¹(K)` of the Layer pencil kills `Layer.Blind`. -/
theorem pencil_blind_zero {K : Type} [Field K] [CharZero K] {x y : K} {v : Layer.Signal K}
    (hxy : x ≠ 0 ∨ y ≠ 0) (h : Layer.Blind (pencilB x y) (pencilC x y) (pencilT x y) v) :
    v = 0 := by
  by_cases hx : x = 0
  · have hy : y ≠ 0 := hxy.resolve_left (not_not.mpr hx)
    have hs := h.scale y⁻¹ 1
    rw [(scale_pencil y⁻¹ x y).1, (scale_pencil y⁻¹ x y).2.1, (scale_pencil y⁻¹ x y).2.2,
      hx, mul_zero, inv_mul_cancel₀ hy, one_smul] at hs
    have hw := endpoint_blind_zero hs
    by_contra hv
    exact Layer.weight_ne (inv_ne_zero hy) hv hw
  · have hs := h.scale x⁻¹ 1
    rw [(scale_pencil x⁻¹ x y).1, (scale_pencil x⁻¹ x y).2.1, (scale_pencil x⁻¹ x y).2.2,
      inv_mul_cancel₀ hx, one_smul] at hs
    have hw := affine_blind_zero (x⁻¹ * y) hs
    by_contra hv
    exact Layer.weight_ne (inv_ne_zero hx) hv hw

/-! #### 3b. Valuation-pole reduction along the `ℙ¹` Layer pencil (`DrivenLine.visible`) -/

/-- A 1-parameter (`ℙ¹`) Layer driving condition: `(B, C, T)` moves along a nonzero direction of
the disjoint-support `{0, 1}` pencil `(pencilB x y, pencilC x y, pencilT x y)`. -/
def DrivenLine {K : Type} [Field K] [CharZero K] (B : Block K) (C : H → K) (T : Block K) : Prop :=
  ∃ (δ : Derivation ℚ K K) (x y : K), (x ≠ 0 ∨ y ≠ 0) ∧
    (∀ i j, δ (B i j) = pencilB x y i j) ∧
    (∀ i, δ (C i) = pencilC x y i) ∧
    (∀ i j, δ (T i j) = pencilT x y i j)

/-- Valuation-pole specialization: `DrivenLine B C T` eliminates every `Layer.Blind B C T v`. -/
theorem DrivenLine.visible {K : Type} [Field K] [CharZero K]
    {B T : Block K} {C : H → K} {v : Layer.Signal K}
    (hd : DrivenLine B C T) (h : Layer.Blind B C T v) : v = 0 := by
  by_contra hn
  obtain ⟨δ, x, y, hxy, hB, hC, hT⟩ := hd
  let u0 : K := B 0 0
  let u1 : K := B 0 1
  have hu0 : δ u0 = x := by simp [u0, hB, pencilB]
  have hu1 : δ u1 = y := by simp [u1, hB, pencilB]
  let U : Bool → K := fun b => if b then u1 else u0
  obtain ⟨i, hi⟩ : ∃ i, δ (U i) ≠ 0 := by
    rcases hxy with hx | hy
    · exact ⟨false, by simpa [U, hu0] using hx⟩
    · exact ⟨true, by simpa [U, hu1] using hy⟩
  obtain ⟨V, hV⟩ := pole hi
  let ρ := residue V
  have hQ : ∀ q : ℚ, algebraMap ℚ K q ∈ V := fun q => hV.1 _ (δ.map_algebraMap _)
  let rQ := (algebraMap ℚ K).codRestrict V.toSubring hQ
  have : CharZero (ResidueField V) :=
    (RingHom.charZero_iff (ρ.comp rQ).injective).mp inferInstance
  obtain ⟨u, s, k, hk, hu⟩ := normalize V U ⟨i, fun he => hi (by rw [he, map_zero])⟩
  have ha (l : Bool) : Red V (s * U l) (ρ (u l)) := ⟨_, hu l, rfl⟩
  have hs0 : Red V s 0 := red_scale hV hi (ha i)
  have hs_ne : s ≠ 0 := by
    intro hs0'
    have h1 := hu k
    rw [hs0', zero_mul] at h1
    have h1' : u k = 0 := Subtype.ext h1
    have := congrArg ρ h1'
    rw [hk, map_one, map_zero] at this
    exact zero_ne_one this.symm
  obtain ⟨w, t, j, hj, hw⟩ := normalize V (Layer.weight s 1 v)
    (Function.ne_iff.mp (Layer.weight_ne hs_ne hn))
  have hw_ne : (ρ ∘ w) ≠ 0 := by
    intro he
    have hh := congrFun he j
    simp [hj] at hh
  have hab : ρ (u false) ≠ 0 ∨ ρ (u true) ≠ 0 := by
    have hh : ρ (u k) ≠ 0 := by rw [hk, map_one]; exact one_ne_zero
    cases k
    · exact .inl hh
    · exact .inr hh
  have h0 : Red V (s * 0) 0 := by rw [mul_zero]; exact ⟨0, rfl, map_zero _⟩
  apply hw_ne
  apply pencil_blind_zero hab
  refine (h.scale s t).down ?_ ?_ ?_ (fun e => ⟨_, hw e, rfl⟩)
  · intro a b
    simp only [pencilB, Pi.smul_apply, smul_eq_mul]
    have hdab := hB a b
    unfold pencilB at hdab
    split_ifs at hdab ⊢
    · exact Coupled.at_pole hV.1 hs0 (hdab.trans hu0.symm) (ha false)
    · exact Coupled.at_pole hV.1 hs0 (hdab.trans hu1.symm) (ha true)
    · exact Coupled.at_pole hV.1 hs0 (by rw [hdab, map_zero]) h0
  · intro a
    simp only [pencilC, Pi.smul_apply, smul_eq_mul]
    have hda := hC a
    unfold pencilC at hda
    split_ifs at hda ⊢
    · exact Coupled.at_pole hV.1 hs0 (hda.trans hu0.symm) (ha false)
    · exact Coupled.at_pole hV.1 hs0 (hda.trans hu1.symm) (ha true)
    · exact Coupled.at_pole hV.1 hs0 (by rw [hda, map_zero]) h0
  · intro a b
    simp only [pencilT, Pi.smul_apply, smul_eq_mul]
    have hdab := hT a b
    unfold pencilT at hdab
    split_ifs at hdab ⊢
    · exact Coupled.at_pole hV.1 hs0 (hdab.trans hu0.symm) (ha false)
    · exact Coupled.at_pole hV.1 hs0 (hdab.trans hu1.symm) (ha true)
    · exact Coupled.at_pole hV.1 hs0 (by rw [hdab, map_zero]) h0

/-! #### 3c. Loss-4 `ResidualPoint4`, `matched_line`, `layer_killed_loss4`, and `no_symplectic_isotropic_residual4` -/

section ResidualLoss4

variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K} {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)

/-- Persistent obstruction point at `loss = 4` (the exact structure at `10 → 56`). -/
structure ResidualPoint4 (B : Board A ξ d) : Prop where
  fixed : Stable (horizontal q) (RingHom.ker p)
  free : mobile (RingHom.ker p)
  normalized : ∃ i, ξ i = 1
  test : Ambient.Graded.ann n q ≤ RingHom.ker (eval₂Hom p ξ)
  budget : Slice.Freedom p ξ (n - 1)
  room : Many.Room A.mat ξ (B.vec false) (B.vec true) (B.tag false) 4

lemma exhaust4 {U : Data K} {r : K} {i : H} (hi : slope U r i ≠ 0)
    (hz : ∀ j, quadLine U r j = 0)
    {W1 W2 : Data K} (hw1 : ∀ j, quadLine W1 r j = 0) (hw2 : ∀ j, quadLine W2 r j = 0)
    {x y z w : K} {δ : Derivation ℚ K K} (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ w ≠ 0)
    (h : Evolves U δ (x • W1 + y • W2 + z • Mixed.spike (nxt i) + w • Mixed.spike (prv i))) :
    (x ≠ 0 ∨ y ≠ 0) ∧ z = 0 ∧ w = 0 ∧ δ r = 0 := by
  obtain ⟨hn', hp, hnp⟩ := cycle i
  have he := root_eq h hz
  simp only [line_add, line_scale, spike_value, hw1, hw2, mul_zero, zero_add] at he
  have hδ : δ r = 0 := by simpa [Mixed.unit, Ne.symm hn', Ne.symm hp, hi] using he i
  have hz0 : z = 0 := by simpa [hδ, Mixed.unit, hnp] using he (nxt i)
  have hw0 : w = 0 := by simpa [hδ, Mixed.unit, Ne.symm hnp] using he (prv i)
  exact ⟨by simpa [hz0, hw0] using hn, hz0, hw0, hδ⟩

/-- At `loss = 4` (`10 ≤ n`), two root-preserving Layer directions plus two spikes produce a
nonzero combination keeping `δ r = 0`. -/
theorem matched_line (k : Bool) (r : K) (hn : 10 ≤ n) (hq : 0 < q) (h : ResidualPoint4 B)
    (hz : ∀ i, quadLine (info B k) r i = 0) {i : H} (hi₀ : slope (info B k) r i ≠ 0)
    {W1 W2 : Data K} (hw1 : ∀ j, quadLine W1 r j = 0) (hw2 : ∀ j, quadLine W2 r j = 0)
    {T1 T2 : Block K} (ht1 : traceless T1) (ht2 : traceless T2) :
    ∃ (δ : Derivation ℚ K K) (x y : K), (x ≠ 0 ∨ y ≠ 0) ∧ δ r = 0 ∧
      Evolves (info B k) δ (x • W1 + y • W2) ∧
      ∀ a b, δ (blockT B k r a b) = (x • T1 + y • T2) a b := by
  classical
  have ht0 : traceless (0 : Block K) := by simp [traceless]
  obtain ⟨a1, ha1, ha1', ha1''⟩ := prescribe4 B k r h.room hn W1 ht1
  obtain ⟨a2, ha2, ha2', ha2''⟩ := prescribe4 B k r h.room hn W2 ht2
  obtain ⟨a3, ha3, ha3', ha3''⟩ := prescribe4 B k r h.room hn (Mixed.spike (nxt i)) ht0
  obtain ⟨a4, ha4, ha4', ha4''⟩ := prescribe4 B k r h.room hn (Mixed.spike (prv i)) ht0
  have hc : n - 1 ≤ 2 * finrank K ((ν → K) ⧸ imageS A.mat ξ) + 3 := by
    have := h.room.sizes.1
    omega
  let L := samples (brackets B) ∪ Finset.univ.biUnion (fun a => samples (nest B a))
  obtain ⟨O, ho, hs⟩ := h.room.control_budget hq hc h.budget (fun f : ↥L => f.val)
  obtain ⟨x, y, z, w, hnz, hm⟩ := Coupled.four O ho ⟨a1, ha1⟩ ⟨a2, ha2⟩ ⟨a3, ha3⟩ ⟨a4, ha4⟩
  obtain ⟨δ, hi, hδ⟩ := hs _ hm
  let v := x • a1 + y • a2 + z • a3 + w • a4
  have he (a b) : δ (B.omegaForm a b) = reads B v a b :=
    atSymbol_field (F := brackets B) (v := v) δ hi
      (fun f hm => hδ ⟨f, Finset.mem_union_left _ hm⟩) a b
  have hh : Evolves (info B k) δ (readData B k v) := by
    rw [← extract_info]
    exact ⟨fun _ => he _ _, fun _ _ => he _ _, fun _ => he _ _⟩
  have hu : readData B k v =
      x • W1 + y • W2 + z • Mixed.spike (nxt i) + w • Mixed.spike (prv i) := by
    simp only [v, map_add, map_smul, ha1', ha2', ha3', ha4']
  rw [hu] at hh
  obtain ⟨hxy, hz0, hw0, hr⟩ := exhaust4 hi₀ hz hw1 hw2 hnz hh
  rw [hz0, hw0, zero_smul, zero_smul, add_zero, add_zero] at hh
  refine ⟨δ, x, y, hxy, hr, hh, fun a b => ?_⟩
  have hv : readT B k r v = x • T1 + y • T2 := by
    simp only [v, map_add, map_smul, ha1'', ha2'', ha3'', ha4'', smul_zero, add_zero]
  rw [← hv]
  apply rateT B k r δ hr
  intro c
  exact atSymbol_field (F := nest B c) (v := v) δ hi
    (fun f hm => hδ ⟨f, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hm⟩)⟩)

/-- Every `ResidualPoint4 B` at `10 ≤ n` with `Orbit.Root (info B false)` satisfies `DrivenLine`
at the root `r`. -/
theorem direction_line (r : K) (hn : 10 ≤ n) (hq : 0 < q) (h : ResidualPoint4 B)
    (hroot : Orbit.Root (info B false))
    (hr : r * Orbit.den (info B false) = Orbit.num (info B false)) :
    DrivenLine (Orbit.center (info B false) r).2.1 (info B false).2.2 (blockT B false r) := by
  obtain ⟨i, hi⟩ := Layer.transverse r hroot.1
  let N1 := fun a b => pencilB (1 : K) 0 a b + r * skewOf (pencilC (1 : K) 0) a b
  let N2 := fun a b => pencilB (0 : K) 1 a b + r * skewOf (pencilC (0 : K) 1) a b
  let W1 : Data K := (fun j => -(r * axial N1 j + r ^ 2 * pencilC 1 0 j), N1, pencilC 1 0)
  let W2 : Data K := (fun j => -(r * axial N2 j + r ^ 2 * pencilC 0 1 j), N2, pencilC 0 1)
  have hw1 (j : H) : quadLine W1 r j = 0 := by simp only [quadLine, W1]; ring
  have hw2 (j : H) : quadLine W2 r j = 0 := by simp only [quadLine, W2]; ring
  obtain ⟨δ, x, y, hxy, hr', hd, hT⟩ :=
    matched_line B false r hn hq h (hroot.2 _ hr) hi hw1 hw2
      (pencilT_traceless 1 0) (pencilT_traceless 0 1)
  have hC (j : H) : δ ((info B false).2.2 j) = pencilC x y j := by
    have := hd.2.2 j
    rw [← (add_pencil x y).2.1]
    exact this
  have hSkew (a b : H) : δ (skewOf (info B false).2.2 a b) = skewOf (pencilC x y) a b := by
    fin_cases a <;> fin_cases b <;> simp [skewOf, hC]
  refine ⟨δ, x, y, hxy, fun a b => ?_, hC, fun a b => ?_⟩
  · have hB := hd.2.1 a b
    have hN : (x • W1 + y • W2).2.1 a b = pencilB x y a b + r * skewOf (pencilC x y) a b := by
      have h1 := congrFun (congrFun (add_pencil x y).1 a) b
      have h2 : x * skewOf (pencilC (1 : K) 0) a b + y * skewOf (pencilC (0 : K) 1) a b =
          skewOf (pencilC x y) a b := by
        fin_cases a <;> fin_cases b <;> simp [skewOf, pencilC]
      simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, W1, W2, N1, N2] at h1 ⊢
      linear_combination h1 + r * h2
    simp only [Orbit.center, map_sub, Derivation.leibniz, hr', mul_zero, add_zero, hSkew, hB,
      hN, smul_eq_mul, add_sub_cancel_right]
  · rw [hT a b, (add_pencil x y).2.2]

/-- Generalization of `Layer.Grid.exclude` to any visibility predicate `Blind → v = 0`. -/
private lemma grid_exclude_of_visible {R S M : Type} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module S M] (G : Layer.Grid R S M K)
    (h : G.frame.Broken) (hL : ∀ l, Nonempty (G.Lift l))
    (hvis : ∀ v, Layer.Blind (Orbit.center (Layer.send (G.p.comp G.j) G.U) (G.p G.w)).2.1
      (Layer.send (G.p.comp G.j) G.U).2.2
      (Mixed.atBlock (G.p.comp G.j) (G.p G.w) (Mixed.triple G.P G.f G.g)) v → v = 0) : False := by
  obtain ⟨v, hv, hh⟩ := Layer.Frame.signal_exists h
    (fun l => Classical.choice (Classical.choice (hL l)).motion)
  rw [G.cross_image, G.nested_image] at hh
  exact hv (hvis v hh)

/-- **Loss-4 `Layer` Annihilation Theorem (`10 ≤ n`, covering `10 → 56`)**:
For every persistent point `ResidualPoint4 B` at `loss = 4` (`10 ≤ n`) having an isotropic root
`Orbit.Root (info B false)`, the square of the six-entry ideal vanishes in the localized
annihilator: `(Torsion.entries B)^2 ≤ Torsion.localAnn (eval₂Hom p ξ)`. -/
theorem layer_killed_loss4 (hn : 10 ≤ n) (hq : 0 < q) (h : ResidualPoint4 B)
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
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp hd
  let w := j (Orbit.num U) * b
  have hw : w * j (Orbit.den U) = j (Orbit.num U) := by
    unfold w; rw [mul_assoc, mul_comm b, hb, mul_one]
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
  apply grid_exclude_of_visible G
    (Layer.breaking P u rfl G rfl hD (SymbolPair.span B) hv hnot)
    (Layer.lift_of P u G rfl rfl hD (SymbolPair.span B) (SymbolPair.frozen_gen B) hrow rfl rfl)
  have he'' : G.p.comp G.j = ψ := he
  have hratio := G.ratio
  rw [he''] at hratio ⊢
  exact fun v hv' => (direction_line B (G.p G.w) hn hq h hroot hratio).visible hv'

/-- **No Symplectic Isotropic Persistent Obstruction at `10 → 56` (`loss = 4`)**:
Combining `layer_killed_loss4` with `Torsion.rank_obstruction` proves that every `ResidualPoint4 B`
at `10 ≤ n` carrying an isotropic root `Orbit.Root (info B false)` must have a degenerate bracket
form `Torsion.Degenerate B.omegaForm`. -/
theorem no_symplectic_isotropic_residual4 (hn : 10 ≤ n) (hq : 0 < q) (h : ResidualPoint4 B)
    (hroot : Orbit.Root (info B false)) :
    Torsion.Degenerate B.omegaForm := by
  have hsq : (Torsion.entries B) ^ 2 ≤ Torsion.localAnn (eval₂Hom p ξ) :=
    layer_killed_loss4 B hn hq h hroot
  have hnz : ∃ i j, B.omegaForm i j ≠ 0 := by
    by_contra! hz
    apply hroot.1
    have hinfo : info B false = (0, 0, 0) := by
      rw [← extract_info]
      refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => funext fun j => ?_) (funext fun i => ?_)) <;>
        exact hz _ _
    simp [hinfo, Orbit.den, axial]
  obtain ⟨z, hz, hx⟩ := SymbolPair.read_exists (SymbolPair.span B) B.determinant B.zero_six
    (fun _ x => h.test x) hnz
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hz
  apply Torsion.rank_obstruction (SymbolPair.span B) B.determinant B.zero_six hx j hj
  intro i
  apply hsq
  rw [pow_two]
  exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_range_self _))
    (Ideal.subset_span (Set.mem_range_self _))

end ResidualLoss4

end LayerLoss4

end Gromov.CurvedNonlinear.TenFiftySix
end
