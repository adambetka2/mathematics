module

public import gromov.curved_nonlinear.eleven.persist_block
public import gromov.curved_nonlinear.eleven.moving_m2
public import Mathlib.RingTheory.Derivation.Lie

@[expose] public section

/-! # Loss-5 Saving, Rigidity, Frobenius Obstruction, and Linear-Form Trace Layers

Self-contained development inside `Gromov.CurvedNonlinear.Frontier` (depending only on
`gromov.curved_nonlinear.*` and Mathlib) of:
1. `Saving B` (`ResidualPoint5 B` with one saved projective freedom condition
   `Slice.Freedom p ξ (n - 2)`) and its unconditional exclusion `no_saving` at `11 ≤ n, 0 < q`
   over any algebraically closed field of characteristic zero;
2. `save_one`, `finite_support`, `Rigid`, and `rigidity` for every `ResidualPoint5 B`;
3. `FrobeniusSymbol`, `Vertical`, `TopAt`, `Top`, `exists_vertical`, `exists_top`,
   `symbol_step`, and `no_frobenius` (ruling out any `ResidualPoint5 B` whose characteristic
   covector `ξ` satisfies Frobenius integrability `curl t D ξ i j = 0`);
4. `LinearLayers` (block-upper-triangular exchange equations for a `ℚ`-linear form `ℓ = ∑ c_k X_k`)
   proving `curl_of_linearLayers` and projective invariance `curl_rescale` (`curl t D ξ i j = 0`). -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Gromov.CurvedNonlinear.Frontier

open Gromov Gromov.Jets Gromov.Curved.Conormal Gromov.CurvedNonlinear
open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module MvPolynomial
open Many Mixed Coupled SymbolPair Torsion IsLocalRing
open Pencil (raw reads brackets atSymbol_field samples Red Pole pole red_scale)
open Gromov.CurvedNonlinear.TenFiftySix
open Gromov.CurvedNonlinear.SymbolPairClass
open Gromov.CurvedNonlinear.BranchPCert
open Gromov.CurvedNonlinear.PersistentTenFiftySix
open Gromov.CurvedNonlinear.Eleven (ResidualPoint5 steer5 prescribe5
  no_rankLe2_residual5 no_scalarSL2_residual5)

/-! ### 1. `Saving B` and Unconditional `no_saving` at `11 ≤ n, 0 < q` -/

/-- A loss-5 persistent board with one saved projective condition (`Slice.Freedom p ξ (n - 2)`). -/
structure Saving {n q d : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K} {A : Adapter p ν} (B : Board A ξ d)
    : Prop extends ResidualPoint5 B where
  saving : Slice.Freedom p ξ (n - 2)

section SavingLayer

open Gromov.Curved.Conormal.Layer

variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K} {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)

private theorem matched_line_saving (k : Bool) (r : K) (hn : 11 ≤ n) (hq : 0 < q) (h : Saving B)
    (hz : ∀ i, quadLine (info B k) r i = 0) {i : H} (hi₀ : slope (info B k) r i ≠ 0)
    {W1 W2 : Data K} (hw1 : ∀ j, quadLine W1 r j = 0) (hw2 : ∀ j, quadLine W2 r j = 0)
    {T1 T2 : Block K} (ht1 : traceless T1) (ht2 : traceless T2) :
    ∃ (δ : Derivation ℚ K K) (x y : K), (x ≠ 0 ∨ y ≠ 0) ∧ δ r = 0 ∧
      Evolves (info B k) δ (x • W1 + y • W2) ∧
      ∀ a b, δ (blockT B k r a b) = (x • T1 + y • T2) a b := by
  classical
  have ht0 : traceless (0 : Block K) := by simp [traceless]
  obtain ⟨a1, ha1, ha1', ha1''⟩ := prescribe5 B k r h.room hn W1 ht1
  obtain ⟨a2, ha2, ha2', ha2''⟩ := prescribe5 B k r h.room hn W2 ht2
  obtain ⟨a3, ha3, ha3', ha3''⟩ := prescribe5 B k r h.room hn (Mixed.spike (nxt i)) ht0
  obtain ⟨a4, ha4, ha4', ha4''⟩ := prescribe5 B k r h.room hn (Mixed.spike (prv i)) ht0
  have hc : n - 2 ≤ 2 * finrank K ((ν → K) ⧸ imageS A.mat ξ) + 3 := by
    have := h.room.sizes.1
    omega
  let L := samples (brackets B) ∪ Finset.univ.biUnion (fun a => samples (nest B a))
  obtain ⟨O, ho, hs⟩ := h.room.control_budget hq hc h.saving (fun f : ↥L => f.val)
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

private theorem direction_line_saving (r : K) (hn : 11 ≤ n) (hq : 0 < q) (h : Saving B)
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
    matched_line_saving B false r hn hq h (hroot.2 _ hr) hi hw1 hw2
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

private theorem layer_killed_saving (hn : 11 ≤ n) (hq : 0 < q) (h : Saving B)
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
  apply grid_exclude_of_visible' G
    (Layer.breaking P u rfl G rfl hD (SymbolPair.span B) hv hnot)
    (Layer.lift_of P u G rfl rfl hD (SymbolPair.span B) (SymbolPair.frozen_gen B) hrow rfl rfl)
  have he'' : G.p.comp G.j = ψ := he
  have hratio := G.ratio
  rw [he''] at hratio ⊢
  exact fun v hv' => (direction_line_saving B (G.p G.w) hn hq h hroot hratio).visible hv'

private theorem no_symplectic_isotropic_saving (hn : 11 ≤ n) (hq : 0 < q) (h : Saving B)
    (hroot : Orbit.Root (info B false)) :
    Torsion.Degenerate B.omegaForm := by
  have hsq : (Torsion.entries B) ^ 2 ≤ Torsion.localAnn (eval₂Hom p ξ) :=
    layer_killed_saving B hn hq h hroot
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

end SavingLayer

section SavingExclude

variable {n q d : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K} {A : Adapter p ν}

private theorem motion4_saving (B : Board A ξ d) (hn : 11 ≤ n) (hq : 0 < q) (h : Saving B)
    (N : IntNet4) : CanMove4 B.omegaForm N := by
  classical
  obtain ⟨u0, hu0, hu0'⟩ := steer5 B h.room hn (N.eval_skew (Pi.single 0 1))
  obtain ⟨u1, hu1, hu1'⟩ := steer5 B h.room hn (N.eval_skew (Pi.single 1 1))
  obtain ⟨u2, hu2, hu2'⟩ := steer5 B h.room hn (N.eval_skew (Pi.single 2 1))
  obtain ⟨u3, hu3, hu3'⟩ := steer5 B h.room hn (N.eval_skew (Pi.single 3 1))
  have hc : n - 2 ≤ 2 * finrank K ((ν → K) ⧸ imageS A.mat ξ) + 3 := by
    have := h.room.sizes.1
    omega
  obtain ⟨O, ho, hs⟩ := h.room.control_budget hq hc h.saving
    (fun f : ↥(samples (brackets B)) => f.val)
  obtain ⟨x0, x1, x2, x3, hnz, hm⟩ :=
    Coupled.four O ho ⟨u0, hu0⟩ ⟨u1, hu1⟩ ⟨u2, hu2⟩ ⟨u3, hu3⟩
  obtain ⟨δ, hi, hδ⟩ := hs _ hm
  let a := x0 • u0 + x1 • u1 + x2 • u2 + x3 • u3
  let v : Fin 4 → K := ![x0, x1, x2, x3]
  have hvne : v ≠ 0 := by
    intro h0
    have h00 : x0 = 0 := congrFun h0 0
    have h01 : x1 = 0 := congrFun h0 1
    have h02 : x2 = 0 := congrFun h0 2
    have h03 : x3 = 0 := congrFun h0 3
    simp [h00, h01, h02, h03] at hnz
  have he : reads B a = N.eval v := by
    simp only [a, map_add, map_smul, hu0', hu1', hu2', hu3']
    simpa [v] using N.eval_add v
  refine ⟨δ, v, hvne, fun i j => ?_⟩
  rw [← he]
  exact atSymbol_field (F := brackets B) (v := a) δ hi (fun f hm => hδ ⟨f, hm⟩) i j

private lemma red_Qmat_s {K : Type} [Field K] [CharZero K] {V : ValuationSubring K}
    {Ω : Form K} {W : Form (ResidueField V)} {s : K}
    (ho : ∀ i j, Red V ((s • Ω) i j) (W i j)) (i j : H) :
    Red V (s * Qmat Ω i j) (Qmat W i j) := by
  fin_cases i <;> fin_cases j <;>
    simp only [Qmat, extract, Mixed.index, axial, nxt, prv,
      Fin.isValue, Fin.reduceFinMk]
  all_goals
    first
    | exact ho _ _
    | (rw [mul_sub]; exact (ho _ _).sub (ho _ _))

private lemma rankLe1Q_descend_s {K : Type} [Field K] [CharZero K] {V : ValuationSubring K}
    {Ω : Form K} {W : Form (ResidueField V)} {s : K}
    (h : RankLe1Q Ω) (ho : ∀ i j, Red V ((s • Ω) i j) (W i j)) :
    RankLe1Q W := by
  intro i₁ i₂ j₁ j₂
  have hr := ((red_Qmat_s ho i₁ j₁).mul (red_Qmat_s ho i₂ j₂)).sub
    ((red_Qmat_s ho i₁ j₂).mul (red_Qmat_s ho i₂ j₁))
  apply hr.zero
  have := h i₁ i₂ j₁ j₂
  linear_combination s ^ 2 * this

private lemma planar4_descend_s {K : Type} [Field K] [CharZero K] {V : ValuationSubring K}
    {Ω : Form K} {W : Form (ResidueField V)} {s : K}
    (h : Planar4 Ω) (ho : ∀ i j, Red V ((s • Ω) i j) (W i j)) :
    Planar4 W := by
  obtain ⟨v, hvne, hQ, hquad⟩ := h
  obtain ⟨u, t, k, hk, hu⟩ := normalize V v (Function.ne_iff.mp hvne)
  let ρ := residue V
  let vbar : H → ResidueField V := ρ ∘ u
  have hvbar_ne : vbar ≠ 0 := by
    intro h0
    have := congrFun h0 k
    simp [vbar, hk] at this
  have hru (i : H) : Red V (t * v i) (vbar i) := ⟨u i, hu i, rfl⟩
  refine ⟨vbar, hvbar_ne, fun j => ?_, fun wbar hwbar => ?_⟩
  · have hsum : Red V (∑ i : H, (t * v i) * (s * Qmat Ω i j))
        (∑ i : H, vbar i * Qmat W i j) := by
      simp only [Fin.sum_univ_three]
      exact (((hru 0).mul (red_Qmat_s ho 0 j)).add ((hru 1).mul (red_Qmat_s ho 1 j))).add
        ((hru 2).mul (red_Qmat_s ho 2 j))
    apply hsum.zero
    have := hQ j
    simp only [Fin.sum_univ_three] at this ⊢
    linear_combination t * s * this
  · have hsurj : ∀ i : H, ∃ a : V, ρ a = wbar i := fun i => residue_surjective (wbar i)
    choose w0 hw0 using hsurj
    let wV : H → V := fun i =>
      if i = k then -(∑ m ∈ Finset.univ.erase k, u m * w0 m) else w0 i
    have hw_red (i : H) : Red V (wV i : K) (wbar i) := by
      refine ⟨wV i, rfl, ?_⟩
      change ρ (wV i) = wbar i
      by_cases hik : i = k
      · subst hik
        simp only [wV, ↓reduceIte, map_neg, map_sum, map_mul, hw0]
        have hsum := hwbar
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
        have huk : ρ (u i) = 1 := by rw [hk, map_one]
        simp only [vbar, Function.comp_apply, huk, one_mul] at hsum ⊢
        linear_combination -hsum
      · simp [wV, hik, hw0]
    have ht_ne : t ≠ 0 := by
      intro ht0
      have h1 := hu k
      rw [ht0, zero_mul, hk] at h1
      simp at h1
    have hortho : ∑ i : H, v i * (wV i : K) = 0 := by
      apply mul_left_cancel₀ ht_ne
      rw [mul_zero, Finset.mul_sum]
      have hVsum : ∑ i : H, u i * wV i = 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        have h1 : u k * wV k = -(∑ m ∈ Finset.univ.erase k, u m * w0 m) := by
          simp [wV, hk]
        have h2 : ∑ m ∈ Finset.univ.erase k, u m * wV m =
            ∑ m ∈ Finset.univ.erase k, u m * w0 m :=
          Finset.sum_congr rfl fun m hm => by simp [wV, (Finset.mem_erase.mp hm).1]
        rw [h1, h2, neg_add_cancel]
      have hcast := congrArg V.toSubring.subtype hVsum
      rw [map_sum, map_zero] at hcast
      convert hcast using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      change t * (v i * (wV i : K)) = (u i : K) * (wV i : K)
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

private lemma swapColBoard_saving (B : Board A ξ d) (h : Saving B) :
    Saving (swapColBoard B) :=
  ⟨⟨h.fixed, h.free, h.normalized, h.test, h.budget, Many.change_basis (swapColBoard B) h.room⟩, h.saving⟩

private lemma permAxisBoard_saving (B : Board A ξ d) (σ : Cut ≃ Cut) (h : Saving B) :
    Saving (permAxisBoard B σ) :=
  ⟨⟨h.fixed, h.free, h.normalized, h.test, h.budget, Many.change_basis (permAxisBoard B σ) h.room⟩, h.saving⟩

omit [CharZero K] in
private lemma orbit_root_of_den_ne_s {U : Data K} {r : K} (hden : Orbit.den U ≠ 0)
    (hr : ∀ i, quadLine U r i = 0) : Orbit.Root U := by
  refine ⟨hden, fun r' hr' => ?_⟩
  have hrmul : r * Orbit.den U = Orbit.num U := by
    have h0 := hr 0; have h1 := hr 1
    simp only [quadLine] at h0 h1
    simp only [Orbit.den, Orbit.num]
    linear_combination U.2.2 1 * h0 - U.2.2 0 * h1
  have heq : r' = r := mul_right_cancel₀ hden (hr'.trans hrmul.symm)
  rw [heq]; exact hr

private theorem exists_orbit_root_board_saving [IsAlgClosed K] (B : Board A ξ d)
    (hn : 11 ≤ n) (hq : 0 < q) (h : Saving B) :
    ∃ B' : Board A ξ d, Saving B' ∧ Orbit.Root (info B' false) := by
  have hnz : ∃ i j, B.omegaForm i j ≠ 0 := by
    obtain ⟨δ, v, hvne, hδ⟩ := motion4_saving B hn hq h netRank1
    by_contra! hz
    have hv0 : v = 0 := funext fun k => by
      have := netRank1.deriv_coord hδ k
      simp only [IntNet4.coord, hz, mul_zero, Finset.sum_const_zero, map_zero] at this
      exact this.symm
    exact hvne hv0
  obtain ⟨z, hzne, hhid⟩ := obstruction_all (SymbolPair.span B) B.determinant (frozen_gen B)
    (relations B) B.zero_six (fun _ x => h.test x) hnz
  have hskew : Quadratic.skew B.omegaForm := form_skew
  have hnot_planar : ¬Planar4 B.omegaForm := by
    intro hp
    obtain ⟨V, _, c, s, _, hcne, ho⟩ := reduce_intNet4 (motion4_saving B hn hq h netPlanar)
    exact netPlanar_no_planar4 hcne (planar4_descend_s hp ho)
  have hnot_sl2 : ¬ScalarSL2Orbit B.omegaForm :=
    no_scalarSL2_residual5 B hn hq h.toResidualPoint5
  have hnot_rk1 : ¬RankLe1Q B.omegaForm := by
    intro hr1
    obtain ⟨V, _, c, s, _, hcne, ho⟩ := reduce_intNet4 (motion4_saving B hn hq h netRank1)
    exact netRank1_no_rankLe1Q hcne (rankLe1Q_descend_s hr1 ho)
  have hiso : IsotropicRoot B.omegaForm :=
    (symbolPair_classification hskew hhid hzne).resolve_right
      (not_or.mpr ⟨hnot_planar, hnot_sl2⟩)
  have finish_finite (B1 : Board A ξ d) (h1 : Saving B1) (r : K)
      (hroot : ∀ i, quadLine (info B1 false) r i = 0)
      (hpair : ∃ i j : H, axial (info B1 false).2.1 i * (info B1 false).2.2 j -
          axial (info B1 false).2.1 j * (info B1 false).2.2 i ≠ 0) :
      ∃ B' : Board A ξ d, Saving B' ∧ Orbit.Root (info B' false) := by
    by_cases d01 : Orbit.den (info B1 false) ≠ 0
    · exact ⟨B1, h1, orbit_root_of_den_ne_s (r := r) d01 hroot⟩
    · by_cases d12 : Orbit.den (info (permAxisBoard B1 cyc1) false) ≠ 0
      · refine ⟨permAxisBoard B1 cyc1, permAxisBoard_saving B1 cyc1 h1,
          orbit_root_of_den_ne_s (r := r) d12 fun i => ?_⟩
        have hinf := info_permAxisBoard_cyc1 B1 i
        simpa [quadLine, hinf.1, hinf.2.1, hinf.2.2] using hroot (nxt i)
      · by_cases d20 : Orbit.den (info (permAxisBoard B1 cyc2) false) ≠ 0
        · refine ⟨permAxisBoard B1 cyc2, permAxisBoard_saving B1 cyc2 h1,
            orbit_root_of_den_ne_s (r := r) d20 fun i => ?_⟩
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
  obtain ⟨s, t, hst, hcomb⟩ := hiso
  rw [extract_info] at hcomb
  by_cases hs0 : s = 0
  · subst hs0
    have ht0 : t ≠ 0 := hst.resolve_left (not_not.mpr rfl)
    have hC0 (i : H) : (info B false).2.2 i = 0 := by
      have hi := hcomb i
      simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add] at hi
      exact (mul_eq_zero.mp hi).resolve_left (pow_ne_zero 2 ht0)
    have hpair : ∃ i j : H, axial (info (swapColBoard B) false).2.1 i *
        (info (swapColBoard B) false).2.2 j -
        axial (info (swapColBoard B) false).2.1 j *
        (info (swapColBoard B) false).2.2 i ≠ 0 := by
      by_contra! hall
      apply hnot_rk1
      intro i₁ i₂ j₁ j₂
      have hsw := info_swapColBoard B
      have haxA (a b : H) : axial (info B false).2.1 a * (info B false).1 b -
          axial (info B false).2.1 b * (info B false).1 a = 0 := by
        simpa [hsw.2.1, hsw.2.2] using hall a b
      fin_cases j₁ <;> fin_cases j₂ <;>
        simp only [Qmat, extract_info, hC0, mul_zero, zero_mul, sub_self]
      · linear_combination -(haxA i₁ i₂)
      · linear_combination haxA i₁ i₂
    have hroot0 (i : H) : quadLine (info (swapColBoard B) false) 0 i = 0 := by
      have hsw := info_swapColBoard B
      simp [quadLine, hsw.1, hC0]
    exact finish_finite (swapColBoard B) (swapColBoard_saving B h) 0 hroot0 hpair
  · let r : K := t / s
    have hroot (i : H) : quadLine (info B false) r i = 0 := by
      have hi := hcomb i
      simp only [quadLine, r]
      apply mul_left_cancel₀ (pow_ne_zero 2 hs0)
      field_simp [hs0]
      linear_combination hi
    have hpair : ∃ i j : H, axial (info B false).2.1 i * (info B false).2.2 j -
        axial (info B false).2.1 j * (info B false).2.2 i ≠ 0 := by
      by_contra! hall
      apply hnot_rk1
      intro i₁ i₂ j₁ j₂
      have hA (i : H) : (info B false).1 i =
          -(r * axial (info B false).2.1 i + r ^ 2 * (info B false).2.2 i) := by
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
    exact finish_finite B h r hroot hpair

private theorem rankLe2_or_dimKerGe4_of_root_saving (B' : Board A ξ d)
    (hn : 11 ≤ n) (hq : 0 < q) (h : Saving B') (hroot : Orbit.Root (info B' false)) :
    RankLe2 B'.omegaForm ∨ (Torsion.Degenerate B'.omegaForm ∧ DimKerGe4 B'.omegaForm) := by
  have hsq : (Torsion.entries B') ^ 2 ≤ Torsion.localAnn (eval₂Hom p ξ) :=
    layer_killed_saving B' hn hq h hroot
  have hdeg : Torsion.Degenerate B'.omegaForm :=
    no_symplectic_isotropic_saving B' hn hq h hroot
  have hnz : ∃ i j, B'.omegaForm i j ≠ 0 := by
    by_contra! hz
    apply hroot.1
    have hinfo : info B' false = (0, 0, 0) := by
      rw [← extract_info]
      refine Prod.ext (funext fun i => ?_)
        (Prod.ext (funext fun i => funext fun j => ?_) (funext fun i => ?_)) <;>
        exact hz _ _
    simp [hinfo, Orbit.den, axial]
  obtain ⟨z, hzne, hx⟩ := SymbolPair.read_exists (SymbolPair.span B') B'.determinant B'.zero_six
    (fun _ x => h.test x) hnz
  have hhid_z : Hidden B'.omegaForm z := by
    intro w
    refine SymbolPair.detect (ψ := eval₂Hom p ξ) (SymbolPair.relations B') ?_
    induction w with
    | nil => exact hx
    | cons a ws ih =>
      exact SymbolPair.propagate (SymbolPair.span B') B'.determinant (frozen_gen B')
        (SymbolPair.relations B') B'.zero_six ih a
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hzne
  have hloc (i : Quadratic.I) : B'.six i * B'.six j.1 ∈ Torsion.localAnn (eval₂Hom p ξ) := by
    apply hsq
    rw [pow_two]
    exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_range_self _))
      (Ideal.subset_span (Set.mem_range_self _))
  obtain ⟨c, e', hwedge⟩ :=
    rank_obstruction_wedge (SymbolPair.span B') B'.determinant B'.zero_six hx j hloc
  let r : K := Orbit.num (info B' false) / Orbit.den (info B' false)
  have hqr : ∀ i : H, quadLine (extract false B'.omegaForm) r i = 0 := by
    rw [extract_info]
    exact hroot.2 r (div_mul_cancel₀ _ hroot.1)
  have hhid_k (m : H) : Hidden B'.omegaForm (k0Vec r m) := hidden_k0Vec form_skew hqr m
  by_cases hmem : ∃ α : H → K, z = ∑ m : H, α m • k0Vec r m
  · left
    obtain ⟨α, rfl⟩ := hmem
    have hratio (u : Quadratic.I) :
        (∑ m : H, α m • k0Vec r m) (u, true) = (-r) * (∑ m : H, α m • k0Vec r m) (u, false) := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, k0Vec_ratio, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    let a : Quadratic.I → K := fun u => (∑ m : H, α m • k0Vec r m) (u, false)
    let f' : Quadratic.I → K := fun u => c u - r * e' u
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
    let Z4 : Fin 4 → Value K := fun k =>
      match k with
      | 0 => z
      | 1 => k0Vec r 0
      | 2 => k0Vec r 1
      | 3 => k0Vec r 2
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

/-- No `Saving B` can exist at `11 ≤ n, 0 < q` over an algebraically closed field. -/
theorem no_saving [IsAlgClosed K] (B : Board A ξ d)
    (hn : 11 ≤ n) (hq : 0 < q) (h : Saving B) : False := by
  obtain ⟨B', h', hroot⟩ := exists_orbit_root_board_saving B hn hq h
  rcases rankLe2_or_dimKerGe4_of_root_saving B' hn hq h' hroot with hrk2 | ⟨hdeg, hd4⟩
  · exact no_rankLe2_residual5 B' hn hq h'.toResidualPoint5 hrk2
  · obtain ⟨V, _, c, s, _, hcne, ho⟩ := reduce_intNet4 (motion4_saving B' hn hq h' netPInt)
    have hdeg' : Torsion.Degenerate (netP (c 0) (c 1) (c 2) (c 3)) := by
      rw [← netPInt_eval_eq]; exact Torsion.descend hdeg ho
    have hd4' : DimKerGe4 (netP (c 0) (c 1) (c 2) (c 3)) := by
      rw [← netPInt_eval_eq]; exact dimKerGe4_descend hd4 ho
    have hw0 : c 3 = 0 := netP_degenerate_w_zero hdeg'
    rw [hw0] at hd4'
    have hxyu : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 := by
      by_contra! h0
      exact hcne (funext fun k => by fin_cases k <;> simp [h0, hw0])
    exact branchP_no_dimKerGe4 hxyu hd4'

end SavingExclude

/-! ### 2. Rigidity and Finite Support on `ResidualPoint5` -/

section Rigidity

variable {n q d : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K} {A : Adapter p ν}

/-- Every derivation vanishing on `p(Pol n q)` vanishes on `ξ`. -/
def Rigid (p : Pol n q →+* K) (ξ : Fin n → K) : Prop :=
  ∀ δ : Derivation ℚ K K, (∀ f, δ (p f) = 0) → ∀ i, δ (ξ i) = 0

lemma save_one (hm : mobile (RingHom.ker p)) {j : Fin n} (hj : ξ j = 1)
    (h : ∀ s : Finset (Pol n q), ∃ δ : Derivation ℚ K K,
      (∀ f ∈ s, δ (p f) = 0) ∧ ∃ i, δ (ξ i) ≠ 0) :
    Slice.Freedom p ξ (n - 2) := by
  classical
  intro ι E _ _ _ f t ht w
  obtain ⟨δ, hδ, k, hk⟩ := h (Finset.univ.image f)
  have hkj : k ≠ j := by
    rintro rfl
    exact hk (by rw [hj, Derivation.map_one_eq_zero])
  choose v hv using fun i => extend (p := p) (Slice.partialAt (t i).1 (t i).2)
    (fun g hg => hm _ _ (ht i) g hg)
  let u (i : ι) := v i - (v i (ξ k) / δ (ξ k)) • δ
  have huk (i : ι) : u i (ξ k) = 0 := by
    change v i (ξ k) - (v i (ξ k) / δ (ξ k)) * δ (ξ k) = 0
    rw [div_mul_cancel₀ _ hk, sub_self]
  let D (x : E) := ∑ i, w i x • u i
  have hd (x : E) (y : K) : D x y = ∑ i, w i x * u i y := by
    let L : Derivation ℚ K K →ₗ[K] K :=
      { toFun := fun d => d y, map_add' := by intros; rfl, map_smul' := by intros; rfl }
    change L (D x) = _
    unfold D
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ => rfl
  let e : Fin (n - 2) ≃ {i : Fin n // i ∉ ({k, j} : Finset (Fin n))} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype_compl, Fintype.card_coe]; simp [hkj])
  let obs : E →ₗ[K] (Fin (n - 2) → K) :=
    { toFun := fun x i => D x (ξ (e i))
      map_add' := by intros; ext; simp [hd, add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [hd, mul_assoc, Finset.mul_sum] }
  refine ⟨obs, fun x hx => ⟨D x, fun i => ?_, fun l => ?_⟩⟩
  · by_cases hi : i = j
    · rw [hi, hj, Derivation.map_one_eq_zero]
    by_cases hi' : i = k
    · simp [hd, hi', huk]
    obtain ⟨a, ha⟩ := e.surjective ⟨i, by simp [hi, hi']⟩
    have hh : D x (ξ (e a)) = 0 := congrFun hx a
    rw [ha] at hh
    exact hh
  rw [hd]
  apply Finset.sum_congr rfl
  intro i _
  change w i x * (v i (p (f l)) - _ * δ (p (f l))) = _
  rw [hδ _ (Finset.mem_image_of_mem f (Finset.mem_univ l)), mul_zero, sub_zero, hv]
  rfl

theorem finite_support [IsAlgClosed K] (B : Board A ξ d) (hn : 11 ≤ n) (hq : 0 < q)
    (h : ResidualPoint5 B) :
    ∃ s : Finset (Pol n q), ∀ δ : Derivation ℚ K K,
      (∀ f ∈ s, δ (p f) = 0) → ∀ i, δ (ξ i) = 0 := by
  by_contra! hbad
  obtain ⟨j, hj⟩ := h.normalized
  exact no_saving B hn hq ⟨h, save_one h.free hj hbad⟩

theorem rigidity [IsAlgClosed K] (B : Board A ξ d) (hn : 11 ≤ n) (hq : 0 < q)
    (h : ResidualPoint5 B) : Rigid p ξ := by
  intro δ hδ
  obtain ⟨s, hs⟩ := finite_support B hn hq h
  exact hs δ fun f _ => hδ f

end Rigidity

/-! ### 3. Frobenius Obstruction (`no_frobenius` and `symbol_step`) -/

section Frobenius

variable {n q d : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K} {A : Adapter p ν}

def FrobeniusSymbol {n : ℕ} {K : Type} [Field K] (ξ θ w : Fin n → K) : Prop :=
  ∀ i j k, ξ i * (θ j * w k - θ k * w j) + ξ j * (θ k * w i - θ i * w k) +
    ξ k * (θ i * w j - θ j * w i) = 0

def Vertical (p : Pol n q →+* K) (l : Fin q) (u : Fin n → Pol n q) (m : ℕ)
    (δ : Derivation ℚ K K) : Prop :=
  ∀ f, δ (p f) = p (vertical l u m f)

def TopAt (p : Pol n q →+* K) (ξ : Fin n → K) (l : Fin q)
    (u : Fin n → Pol n q) (m : ℕ) : Prop :=
  ∀ δ, Vertical p l u m δ → ∀ i, δ (ξ i) = 0

def Top (p : Pol n q →+* K) (ξ : Fin n → K) (m : ℕ) : Prop :=
  ∀ l u, Integral u → TopAt p ξ l u m

/-- Projective Frobenius integrability `dξ ∧ ξ = 0` in the chart `ξ t = 1`. -/
def curl {I : Type} (t : I) (D : I → Derivation ℚ K K) (ξ : I → K) (i j : I) : K :=
  D i (ξ j) - D j (ξ i) + D t (ξ i) * ξ j - D t (ξ j) * ξ i

omit [CharZero K] in
private lemma frob_parallel {θ w : Fin n → K} {t : Fin n} (h : FrobeniusSymbol ξ θ w)
    (ht : ξ t = 1) (hw : w t = 0) (hn : θ - θ t • ξ ≠ 0) :
    ∃ a : K, w = a • (θ - θ t • ξ) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
  change θ j - θ t * ξ j ≠ 0 at hj
  refine ⟨w j / (θ j - θ t * ξ j), ?_⟩
  funext k
  change w k = w j / (θ j - θ t * ξ j) * (θ k - θ t * ξ k)
  rw [div_mul_eq_mul_div, eq_div_iff hj]
  have e := h t j k
  rw [ht, hw] at e
  linear_combination e

omit [CharZero K] in
private lemma frob_vanish {θ w g : Fin n → K} {t : Fin n} (h : FrobeniusSymbol ξ θ w)
    (ht : ξ t = 1) (hw : w t = 0) (hg : ξ ⬝ᵥ g = 0) (hp : θ ⬝ᵥ g ≠ 0)
    (hz : w ⬝ᵥ g = 0) : w = 0 := by
  have he : (θ - θ t • ξ) ⬝ᵥ g ≠ 0 := by
    rwa [sub_dotProduct, smul_dotProduct, hg, smul_zero, sub_zero]
  obtain ⟨a, rfl⟩ := frob_parallel h ht hw (by intro h0; exact he (by rw [h0, zero_dotProduct]))
  rw [smul_dotProduct, smul_eq_mul] at hz
  rw [(mul_eq_zero.mp hz).resolve_right he, zero_smul]

private def boardGrad (B : Board A ξ d) (j : Cut) := Adapter.vary (B.vec false) (B.F.u j)

private lemma boardGrad_orth (B : Board A ξ d) (j : Cut) : ξ ⬝ᵥ boardGrad B j = 0 := by
  have he : ξ ⬝ᵥ boardGrad B j = B.F.u j ⬝ᵥ Adapter.contract ξ (B.vec false) := by
    simp only [boardGrad, Adapter.vary, Adapter.contract, LinearMap.coe_mk, AddHom.coe_mk,
      dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [Sym2.eq_swap]
    ring
  rw [he, B.kills, dotProduct_zero]

private lemma read_out_frob (B : Board A ξ d) {D : Derivation ℚ (Pol n q) (Pol n q)}
    {δ : Derivation ℚ K K} (h : ∀ f, δ (p f) = p (D f)) (j : Cut) :
    (δ ∘ ξ) ⬝ᵥ boardGrad B j = eval₂Hom p ξ (dx D (B.out j false)) := by
  have e := at_field h ξ (B.out j false)
  rw [B.zero_out, map_zero] at e
  simp only [B.momentum, neg_mul, Finset.sum_neg_distrib] at e
  rw [dotProduct_comm]
  exact (sub_eq_zero.mp (show _ - _ = 0 from (sub_eq_add_neg ..).trans e.symm)).symm

private lemma high_fixed_frob (B : Board A ξ d) (l : Fin q) (u : Fin n → Pol n q) (m : ℕ) (j : Cut) :
    dx (vertical l u (m + 1)) (B.out j false) = 0 := by
  let V := vertical l u (m + 1)
  have he (r : Fin n ⊕ ν) (s : SymSlot n) : dx V (A.bundle r s) = 0 := by
    let f : SymSlot n → Fin n ⊕ ν := fun _ => r
    change dx V (A.bundle.submatrix f _root_.id s s) = 0
    rw [A.sub]
    apply symbol_fixed (A.fc f) (A.fd f) (move_U _ _ _)
    intro k a b
    change Ambient.motion _ _ (m + 1) (H k a b) = 0
    simp [move_H]
  have hz (a s : SymSlot n) : dx V (B.Z a s) = 0 := by
    obtain ⟨r, rfl⟩ := B.e.surjective a
    rw [B.entry]
    rcases r with i | i | k
    · exact he _ _
    · exact he _ _
    · rw [Board.pick, Pi.single_apply]
      split
      · rw [← C_1, dx_C, Derivation.map_one_eq_zero, map_zero]
      exact dx_zero _
  have hc (s : SymSlot n) : dx V (B.col false s) = 0 := by
    rw [Board.col, adjugate_apply]
    apply fixed_det
    intro a i
    rw [updateRow_apply]
    split
    · rw [Pi.single_apply]
      split
      · rw [← C_1, dx_C, Derivation.map_one_eq_zero, map_zero]
      exact dx_zero _
    exact hz _ _
  change dx V (B.out j false) = 0
  rw [Board.out, mulVec, dotProduct, ← deriv_apply, map_sum]
  simp only [deriv_apply, dx_mul, he, hc, zero_mul, mul_zero, add_zero, Finset.sum_const_zero]

private lemma probe_frob (B : Board A ξ d) (v : Fin n → K) (hv : v ≠ 0) :
    ∃ u : Fin n → Pol n q, Integral u ∧
      quad (B.vec false) (p ∘ u) ≠ 0 ∧ (p ∘ u) ⬝ᵥ v ≠ 0 := by
  by_contra hb
  have he : B.vec false = 0 := by
    refine Quadratic.detect hv fun w => ?_
    choose z hz using w.property
    let u := fun j => (z j : Pol n q)
    have hu : p ∘ u = w.val := by ext j; simp [u, hz]
    by_contra ht
    apply hb
    refine ⟨u, fun j => ⟨z j, rfl⟩, ?_⟩
    rw [hu]
    exact ⟨left_ne_zero_of_mul ht, right_ne_zero_of_mul ht⟩
  have hh : B.vec false (B.tag false) ≠ 0 := by
    rw [B.tags, ite_eq_left rfl]
    exact B.determinant
  exact hh (congrFun he _)

private lemma read_axis_frob (B : Board A ξ d) {u : Fin n → Pol n q} {δ : Derivation ℚ K K} {i : Cut}
    (hd : Vertical p (A.index (B.P.axis i)) u 0 δ) (j : Cut) :
    (δ ∘ ξ) ⬝ᵥ boardGrad B j =
      (if j = i then p A.scale else 0) * quad (B.vec false) (p ∘ u) := by
  rw [read_out_frob B hd]
  exact B.shift_out i u j false

lemma exists_vertical (hm : mobile (RingHom.ker p)) (l : Fin q)
    (u : Fin n → Pol n q) (m : ℕ) : ∃ δ, Vertical p l u m δ := by
  apply extend (p := p) (vertical l u m)
  intro f hf
  let P := RingHom.ker p
  change motion l u m f ∈ P
  rw [decompose]
  apply P.sum_mem
  rintro (⟨r, a⟩ | ⟨g, a⟩) _
  · change motion l u m (coord r a) * Ambient.diff (r, a) f ∈ P
    rw [move_coord]
    split
    · rename_i ht
      have ha : a ≠ 0 := by
        rintro rfl
        simp [deg] at ht
      exact P.mul_mem_left _ (hm r a ha f hf)
    · rw [zero_mul]; exact P.zero_mem
  · rw [show motion l u m (X (.inr (g, a))) = 0 from move_gamma _ _ _ _ _, zero_mul]
    exact P.zero_mem

theorem exists_top [IsAlgClosed K] (B : Board A ξ d) (hn : 11 ≤ n) (hq : 0 < q)
    (h : ResidualPoint5 B) : ∃ m, Top p ξ m := by
  classical
  obtain ⟨s, hs⟩ := finite_support B hn hq h
  let b := s.biUnion fun f => f.vars
  let m := b.sup Ambient.height
  refine ⟨m, fun l u _ δ hδ => hs δ fun f hf => ?_⟩
  rw [hδ f]
  change p (motion l u m f) = 0
  rw [decompose]
  suffices ∀ t ∈ f.vars, motion l u m (X t) * pderiv t f = 0 by
    rw [Finset.sum_eq_zero this, map_zero]
  rintro (⟨r, a⟩ | ⟨g, a⟩) ht
  · have hh : deg a ≤ m := Finset.le_sup (f := Ambient.height)
      (show Sum.inl (r, a) ∈ b from Finset.mem_biUnion.mpr ⟨f, hf, ht⟩)
    rw [show motion l u m (X (.inl (r, a))) = 0 by
      change motion l u m (coord r a) = 0
      rw [move_coord, ite_eq_right (by omega)], zero_mul]
  · rw [show motion l u m (X (.inr (g, a))) = 0 from move_gamma _ _ _ _ _, zero_mul]

private lemma commute_at_line (hr : Rigid p ξ) {D : Fin n → Derivation ℚ K K}
    (hd : ∀ i f, D i (p f) = p (horizontal q i f))
    {l : Fin q} {u : Fin n → Pol n q} (hu : Integral u) {m : ℕ}
    {δ ε : Derivation ℚ K K} (hδ : Vertical p l u m δ) (hε : Vertical p l u (m + 1) ε)
    (hz : ∀ i, ε (ξ i) = 0) (i j : Fin n) : ε (D i (ξ j)) = p (u i) * δ (ξ j) := by
  let V := ⁅ε, D i⁆ - p (u i) • δ
  have hV (f) : V (p f) = 0 := by
    change ε (D i (p f)) - D i (ε (p f)) - p (u i) * δ (p f) = 0
    rw [hd, hε, hε, hd, hδ, shifts l hu m i, map_add, map_mul]
    ring
  have he := hr V hV j
  change ε (D i (ξ j)) - D i (ε (ξ j)) - p (u i) * δ (ξ j) = 0 at he
  rw [hz, map_zero, sub_zero] at he
  exact sub_eq_zero.mp he

theorem symbol_step (hm : mobile (RingHom.ker p)) (hr : Rigid p ξ)
    {D : Fin n → Derivation ℚ K K} {t : Fin n}
    (hd : ∀ i f, D i (p f) = p (horizontal q i f))
    (hc : ∀ i j, curl t D ξ i j = 0)
    (l : Fin q) (u : Fin n → Pol n q) (hu : Integral u) (m : ℕ)
    (ht : TopAt p ξ l u (m + 1)) :
    ∀ δ, Vertical p l u m δ → FrobeniusSymbol ξ (p ∘ u) (δ ∘ ξ) := by
  intro δ hδ
  obtain ⟨ε, hε⟩ := exists_vertical hm l u (m + 1)
  have hz := ht ε hε
  have hc' (i j) := congrArg ε (hc i j)
  have ha := commute_at_line hr hd hu hδ hε hz
  simp only [curl, map_sub, map_add, map_zero, Derivation.leibniz, smul_eq_mul,
    hz, ha, mul_zero] at hc'
  intro i j k
  simp only [Function.comp_apply]
  linear_combination ξ i * hc' j k + ξ j * hc' k i + ξ k * hc' i j

/-- **Frobenius Contradiction on `ResidualPoint5`**: if `ξ` satisfies Frobenius integrability
`curl t D ξ i j = 0` (at its normalized chart `ξ t = 1`) for horizontal extensions `D`,
then no `ResidualPoint5 B` can exist at `11 ≤ n, 0 < q` over `[IsAlgClosed K]`. -/
theorem no_residual5_of_curl [IsAlgClosed K] (B : Board A ξ d) (hn : 11 ≤ n) (hq : 0 < q)
    (h : ResidualPoint5 B) {t : Fin n} (ht' : ξ t = 1)
    {D : Fin n → Derivation ℚ K K}
    (hd : ∀ i f, D i (p f) = p (horizontal q i f))
    (hc : ∀ i j, curl t D ξ i j = 0) : False := by
  have hrig : Rigid p ξ := rigidity B hn hq h
  obtain ⟨m, hm⟩ := exists_top B hn hq h
  have hv : ∀ l u k, ∃ δ, Vertical p l u k δ := exists_vertical h.free
  have hs := symbol_step h.free hrig hd hc
  have hξ : ξ ≠ 0 := fun he => one_ne_zero (ht'.symm.trans (congrFun he t))
  have hg : boardGrad B 0 ≠ 0 := by
    obtain ⟨u, _, hu, _⟩ := probe_frob B ξ hξ
    obtain ⟨δ, hd0⟩ := hv (A.index (B.P.axis 0)) u 0
    intro he
    have e := read_axis_frob B hd0 0
    rw [he, dotProduct_zero, ite_eq_left rfl] at e
    exact mul_ne_zero A.unit hu e.symm
  obtain ⟨u, hu, hquad, hp⟩ := probe_frob B _ hg
  let l := A.index (B.P.axis 1)
  have step (k : ℕ) (hk : TopAt p ξ l u (k + 1)) : TopAt p ξ l u k := by
    intro δ hδ
    have hh : (δ ∘ ξ) ⬝ᵥ boardGrad B 0 = 0 := by
      cases k with
      | zero => rw [read_axis_frob B (i := 1) hδ, ite_eq_right (by decide : (0 : Cut) ≠ 1), zero_mul]
      | succ k => rw [read_out_frob B hδ, high_fixed_frob, map_zero]
    have hz : (δ ∘ ξ) t = 0 := by simp [ht']
    exact fun i => congrFun (frob_vanish (hs l u hu k hk δ hδ) ht' hz (boardGrad_orth B 0) hp hh) i
  have descend (k : ℕ) (hk : TopAt p ξ l u k) : TopAt p ξ l u 0 := by
    induction k with
    | zero => exact hk
    | succ k ih => exact ih (step k hk)
  obtain ⟨δ, hδ⟩ := hv l u 0
  have hz : δ ∘ ξ = 0 := funext (descend m (hm l u hu) δ hδ)
  have e := read_axis_frob B (i := 1) hδ 1
  rw [hz, zero_dotProduct, ite_eq_left rfl] at e
  exact mul_ne_zero A.unit hquad e.symm

end Frobenius

/-! ### 4. Generalized Linear-Form Trace Layers & Projective Invariance of `curl` -/

section TraceLinear

variable {n m : ℕ} {K : Type} [Field K] [CharZero K]

/-- Matrix exchange layers normalized along a `ℚ`-linear form `ℓ = ∑ c_k X_k` (`c : Fin n → ℚ`).
If `T_i` are upper-triangular with constant diagonal `ζ_i`, `∑ c_k T_k = 1`, `∑ c_k U_k = 0`,
`∑ c_k V_k = 0`, and `T_i U_j + V_i T_j + D_i(T_j) = T_j U_i + V_j T_i + D_j(T_i)`,
then `ζ` satisfies the Frobenius identity along `D_ℓ = ∑ c_k D_k`. -/
structure LinearLayers (n m : ℕ) (c : Fin n → ℚ) (D : Fin n → Derivation ℚ K K) (ζ : Fin n → K) where
  T : Fin n → Matrix (Fin m) (Fin m) K
  U : Fin n → Matrix (Fin m) (Fin m) K
  V : Fin n → Matrix (Fin m) (Fin m) K
  upper : ∀ i a b, b < a → T i a b = 0
  diagonal : ∀ i a, T i a a = ζ i
  unit : ∑ k : Fin n, (c k : K) • T k = 1
  before : ∑ k : Fin n, (c k : K) • U k = 0
  after : ∑ k : Fin n, (c k : K) • V k = 0
  exchange : ∀ i j,
    T i * U j + V i * T j + (T j).map (D i) =
    T j * U i + V j * T i + (T i).map (D j)

private lemma map_sum_rat_smul (d : Derivation ℚ K K) (c : Fin n → ℚ)
    (M : Fin n → Matrix (Fin m) (Fin m) K) :
    (∑ k : Fin n, (c k : K) • M k).map d = ∑ k : Fin n, (c k : K) • (M k).map d := by
  ext a b
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hrat : d (c k : K) = 0 := by
    have : (c k : K) = algebraMap ℚ K (c k) :=
      DFunLike.congr_fun (RingHom.ext_rat (Rat.castHom K) (algebraMap ℚ K)) (c k)
    rw [this]; exact d.map_algebraMap (c k)
  rw [Derivation.leibniz, hrat, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]

private lemma map_one_zero (d : Derivation ℚ K K) :
    (1 : Matrix (Fin m) (Fin m) K).map d = 0 := by
  ext a b
  simp only [Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply]
  split <;> simp

/-- Combined directional derivation `D_ℓ = ∑ (c k : K) • D k`. -/
def derivLin (c : Fin n → ℚ) (D : Fin n → Derivation ℚ K K) : Derivation ℚ K K :=
  ∑ k : Fin n, (c k : K) • D k

lemma derivLin_apply (c : Fin n → ℚ) (D : Fin n → Derivation ℚ K K) (x : K) :
    derivLin c D x = ∑ k : Fin n, (c k : K) * D k x := by
  let L : Derivation ℚ K K →ₗ[K] K :=
    { toFun := fun d => d x, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  change L (derivLin c D) = _
  unfold derivLin
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => rfl

lemma LinearLayers.increment {c : Fin n → ℚ} {D : Fin n → Derivation ℚ K K} {ζ : Fin n → K}
    (L : LinearLayers n m c D ζ) (j : Fin n) :
    L.V j = L.U j + (L.T j).map (derivLin c D) := by
  have hsum :
      ∑ k : Fin n, (c k : K) • (L.T k * L.U j + L.V k * L.T j + (L.T j).map (D k)) =
      ∑ k : Fin n, (c k : K) • (L.T j * L.U k + L.V j * L.T k + (L.T k).map (D j)) :=
    Finset.sum_congr rfl fun k _ => congrArg ((c k : K) • ·) (L.exchange k j)
  have hLHS :
      ∑ k : Fin n, (c k : K) • (L.T k * L.U j + L.V k * L.T j + (L.T j).map (D k)) =
      L.U j + (L.T j).map (derivLin c D) := by
    simp only [smul_add, Finset.sum_add_distrib, ← smul_mul_assoc, ← Finset.sum_mul,
      L.unit, L.after, one_mul, zero_mul, add_zero]
    congr 1
    ext a b
    simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, derivLin_apply, smul_eq_mul]
  have hRHS :
      ∑ k : Fin n, (c k : K) • (L.T j * L.U k + L.V j * L.T k + (L.T k).map (D j)) =
      L.V j := by
    simp only [smul_add, Finset.sum_add_distrib, ← mul_smul_comm, ← Finset.mul_sum,
      L.before, L.unit, mul_zero, mul_one, zero_add]
    rw [← map_sum_rat_smul, L.unit, map_one_zero, add_zero]
  rw [hLHS, hRHS] at hsum
  exact hsum.symm

lemma LinearLayers.curl_lin {c : Fin n → ℚ} {D : Fin n → Derivation ℚ K K} {ζ : Fin n → K}
    (L : LinearLayers n m c D ζ) (hm : 0 < m) (i j : Fin n) :
    D i (ζ j) - D j (ζ i) + derivLin c D (ζ i) * ζ j - derivLin c D (ζ j) * ζ i = 0 := by
  have htr := congrArg Matrix.trace (L.exchange i j)
  rw [L.increment i, L.increment j] at htr
  have hdiag (d : Derivation ℚ K K) (p q : Fin n) (a : Fin m) :
      ((L.T p).map d * L.T q) a a = d (ζ p) * ζ q := by
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · simp [L.diagonal]
    · intro b _ hb
      rcases lt_or_gt_of_ne hb with hlt | hgt
      · simp [L.upper p a b hlt]
      · rw [L.upper q b a hgt, mul_zero]
    · simp
  have htr_prod (d : Derivation ℚ K K) (p q : Fin n) :
      Matrix.trace ((L.T p).map d * L.T q) = (m : K) * (d (ζ p) * ζ q) := by
    simp [Matrix.trace, hdiag]
  have htr_map (d : Derivation ℚ K K) (p : Fin n) :
      Matrix.trace ((L.T p).map d) = (m : K) * d (ζ p) := by
    simp [Matrix.trace, L.diagonal]
  simp only [Matrix.add_mul, Matrix.trace_add, htr_prod, htr_map,
    Matrix.trace_mul_comm (L.T i) (L.U j), Matrix.trace_mul_comm (L.T j) (L.U i)] at htr
  have hmul : (m : K) *
      (D i (ζ j) - D j (ζ i) + derivLin c D (ζ i) * ζ j - derivLin c D (ζ j) * ζ i) = 0 := by
    linear_combination htr
  exact (mul_eq_zero.mp hmul).resolve_left (Nat.cast_ne_zero.mpr hm.ne')

/-- Projective invariance of Frobenius integrability: rescaling `ζ` to `ξ_i = ζ_t⁻¹ * ζ_i`
turns `curl_lin` (along ANY derivation `D_ℓ`) into the normalized `curl t D ξ i j = 0`. -/
theorem curl_of_linearLayers {c : Fin n → ℚ} {D : Fin n → Derivation ℚ K K} {ζ : Fin n → K}
    (L : LinearLayers n m c D ζ) (hm : 0 < m) {t : Fin n} (ht : ζ t ≠ 0) :
    ∀ i j : Fin n, curl t D (fun k => (ζ t)⁻¹ * ζ k) i j = 0 := by
  let ξ : Fin n → K := fun k => (ζ t)⁻¹ * ζ k
  have hζ (k : Fin n) : ζ k = ζ t * ξ k := by
    simp only [ξ]
    rw [mul_inv_cancel_left₀ ht]
  have hξt : ξ t = 1 := inv_mul_cancel₀ ht
  have hDξt (a : Fin n) : D a (ξ t) = 0 := by rw [hξt, Derivation.map_one_eq_zero]
  have hDζ (a b : Fin n) : D a (ζ b) = D a (ζ t) * ξ b + ζ t * D a (ξ b) := by
    conv_lhs => rw [hζ b]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  intro i j
  have eij := L.curl_lin hm i j
  have ejt := L.curl_lin hm j t
  have eti := L.curl_lin hm t i
  have h3 : ζ t * (D i (ζ j) - D j (ζ i)) +
      ζ i * (D j (ζ t) - D t (ζ j)) +
      ζ j * (D t (ζ i) - D i (ζ t)) = 0 := by
    linear_combination ζ t * eij + ζ i * ejt + ζ j * eti
  rw [hDζ i j, hDζ j i, hDζ t j, hDζ t i, hζ i, hζ j] at h3
  have hsq : ζ t ^ 2 * curl t D ξ i j = 0 := by
    unfold curl
    linear_combination h3
  exact (mul_eq_zero.mp hsq).resolve_left (pow_ne_zero 2 ht)

end TraceLinear

end Gromov.CurvedNonlinear.Frontier
end
