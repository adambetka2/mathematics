module

public import wave3.smooth_targets.statement

@[expose] public section

/-!
Adapt the four-direction argument of ten_fifty_six and persist_10_56 to a loss-five
board with one saved projective condition. Here the point, its basis changes and
all steering use Room 5. Only the residual rank estimate improves from four to three.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Wave3.SmoothTargets

open Gromov.CurvedNonlinear.PersistentTenFiftySix
open Gromov.CurvedNonlinear.Eleven (steer5 prescribe5)
open Gromov.Curved.Conormal
open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets MvPolynomial
open Many Mixed Coupled SymbolPair Torsion IsLocalRing
open Pencil (raw reads brackets atSymbol_field samples Red Pole pole red_scale)
open Gromov.CurvedNonlinear.TenFiftySix
open Gromov.CurvedNonlinear.SymbolPairClass
open Gromov.CurvedNonlinear.BranchPCert

section Layer
open Gromov.Curved.Conormal.Layer

variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K} {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)
/-- With a saving (`11 ≤ n`), two root-preserving Layer directions plus two spikes produce a
nonzero combination keeping `δ r = 0`. -/
theorem matched_line (k : Bool) (r : K) (hn : 11 ≤ n) (hq : 0 < q) (h : Saving B)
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

/-- Every `Saving B` at `11 ≤ n` with `Orbit.Root (info B false)` satisfies `DrivenLine`
at the root `r`. -/
theorem direction_line (r : K) (hn : 11 ≤ n) (hq : 0 < q) (h : Saving B)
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

/-- **Four-direction `Layer` Annihilation Theorem (`11 ≤ n`, with a saving)**:
For every persistent point `Saving B` at `loss = 4` (`11 ≤ n`) having an isotropic root
`Orbit.Root (info B false)`, the square of the six-entry ideal vanishes in the localized
annihilator: `(Torsion.entries B)^2 ≤ Torsion.localAnn (eval₂Hom p ξ)`. -/
theorem layer_killed_loss4 (hn : 11 ≤ n) (hq : 0 < q) (h : Saving B)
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
Combining `layer_killed_loss4` with `Torsion.rank_obstruction` proves that every `Saving B`
at `11 ≤ n` carrying an isotropic root `Orbit.Root (info B false)` must have a degenerate bracket
form `Torsion.Degenerate B.omegaForm`. -/
theorem no_symplectic_isotropic_residual4 (hn : 11 ≤ n) (hq : 0 < q) (h : Saving B)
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

end Layer
theorem motion4 {n q d : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K} {A : Adapter p ν} (B : Board A ξ d)
    (hn : 11 ≤ n) (hq : 0 < q) (h : Saving B) (N : IntNet4) :
    CanMove4 B.omegaForm N := by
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
private lemma red_Qmat {K : Type} [Field K] [CharZero K] {V : ValuationSubring K}
    {Ω : Form K} {W : Form (ResidueField V)} {s : K}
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

private lemma red_Smat {K : Type} [Field K] [CharZero K] {V : ValuationSubring K}
    [CharZero (ResidueField V)]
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
      Pi.smul_apply, smul_eq_mul]
    ring
  have hR : (1 / 2 : ResidueField V) * (W (fstCol i) (sndCol j) + W (fstCol j) (sndCol i)) =
      Smat W i j := by
    simp only [Smat, extract, Mixed.index, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    ring
  rwa [hL, hR] at h2

private lemma rankLe1Q_descend {K : Type} [Field K] [CharZero K] {V : ValuationSubring K}
    {Ω : Form K} {W : Form (ResidueField V)} {s : K}
    (h : RankLe1Q Ω) (ho : ∀ i j, Red V ((s • Ω) i j) (W i j)) :
    RankLe1Q W := by
  intro i₁ i₂ j₁ j₂
  have hr := ((red_Qmat ho i₁ j₁).mul (red_Qmat ho i₂ j₂)).sub
    ((red_Qmat ho i₁ j₂).mul (red_Qmat ho i₂ j₁))
  apply hr.zero
  have := h i₁ i₂ j₁ j₂
  linear_combination s ^ 2 * this

private lemma planar4_descend {K : Type} [Field K] [CharZero K] {V : ValuationSubring K}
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
      exact (((hru 0).mul (red_Qmat ho 0 j)).add ((hru 1).mul (red_Qmat ho 1 j))).add
        ((hru 2).mul (red_Qmat ho 2 j))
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

section BoardSym

variable {n q d : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K} {A : Adapter p ν}

lemma swapColBoard_residual (B : Board A ξ d) (h : Saving B) :
    Saving (swapColBoard B) :=
  ⟨⟨h.fixed, h.free, h.normalized, h.test, h.budget, Many.change_basis (swapColBoard B) h.room⟩, h.saving⟩
lemma permAxisBoard_residual (B : Board A ξ d) (σ : Cut ≃ Cut) (h : Saving B) :
    Saving (permAxisBoard B σ) :=
  ⟨⟨h.fixed, h.free, h.normalized, h.test, h.budget, Many.change_basis (permAxisBoard B σ) h.room⟩, h.saving⟩
omit [CharZero K] in
private lemma orbit_root_of_den_ne {U : Data K} {r : K} (hden : Orbit.den U ≠ 0)
    (hr : ∀ i, quadLine U r i = 0) : Orbit.Root U := by
  refine ⟨hden, fun r' hr' => ?_⟩
  have hrmul : r * Orbit.den U = Orbit.num U := by
    have h0 := hr 0; have h1 := hr 1
    simp only [quadLine] at h0 h1
    simp only [Orbit.den, Orbit.num]
    linear_combination U.2.2 1 * h0 - U.2.2 0 * h1
  have heq : r' = r := mul_right_cancel₀ hden (hr'.trans hrmul.symm)
  rw [heq]; exact hr

/-- From `Saving B` over an algebraically closed field (`11 ≤ n, 0 < q`), construct a
reindexed board `B'` with `Saving B'` and `Orbit.Root (info B' false)`. -/
theorem exists_orbit_root_board [IsAlgClosed K] (B : Board A ξ d)
    (hn : 11 ≤ n) (hq : 0 < q) (h : Saving B) :
    ∃ B' : Board A ξ d, Saving B' ∧ Orbit.Root (info B' false) := by
  have hnz : ∃ i j, B.omegaForm i j ≠ 0 := by
    obtain ⟨δ, v, hvne, hδ⟩ := motion4 B hn hq h netRank1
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
    obtain ⟨V, _, c, s, _, hcne, ho⟩ := reduce_intNet4 (motion4 B hn hq h netPlanar)
    exact netPlanar_no_planar4 hcne (planar4_descend hp ho)
  have hnot_sl2 : ¬ScalarSL2Orbit B.omegaForm := by
    exact Gromov.CurvedNonlinear.Eleven.no_scalarSL2_residual5 B hn hq h.toResidualPoint5
  have hnot_rk1 : ¬RankLe1Q B.omegaForm := by
    intro hr1
    obtain ⟨V, _, c, s, _, hcne, ho⟩ := reduce_intNet4 (motion4 B hn hq h netRank1)
    exact netRank1_no_rankLe1Q hcne (rankLe1Q_descend hr1 ho)
  have hiso : IsotropicRoot B.omegaForm :=
    (symbolPair_classification hskew hhid hzne).resolve_right
      (not_or.mpr ⟨hnot_planar, hnot_sl2⟩)
  -- Helper: given a board `B1` with finite root `r` and `¬RankLe1Q B1.omegaForm`, cyclic perm gives `Orbit.Root`
  have finish_finite (B1 : Board A ξ d) (h1 : Saving B1) (r : K)
      (hroot : ∀ i, quadLine (info B1 false) r i = 0)
      (hpair : ∃ i j : H, axial (info B1 false).2.1 i * (info B1 false).2.2 j -
          axial (info B1 false).2.1 j * (info B1 false).2.2 i ≠ 0) :
      ∃ B' : Board A ξ d, Saving B' ∧ Orbit.Root (info B' false) := by
    by_cases d01 : Orbit.den (info B1 false) ≠ 0
    · exact ⟨B1, h1, orbit_root_of_den_ne (r := r) d01 hroot⟩
    · by_cases d12 : Orbit.den (info (permAxisBoard B1 cyc1) false) ≠ 0
      · refine ⟨permAxisBoard B1 cyc1, permAxisBoard_residual B1 cyc1 h1,
          orbit_root_of_den_ne (r := r) d12 fun i => ?_⟩
        have hinf := info_permAxisBoard_cyc1 B1 i
        simpa [quadLine, hinf.1, hinf.2.1, hinf.2.2] using hroot (nxt i)
      · by_cases d20 : Orbit.den (info (permAxisBoard B1 cyc2) false) ≠ 0
        · refine ⟨permAxisBoard B1 cyc2, permAxisBoard_residual B1 cyc2 h1,
            orbit_root_of_den_ne (r := r) d20 fun i => ?_⟩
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
    exact finish_finite (swapColBoard B) (swapColBoard_residual B h) 0 hroot0 hpair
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

end BoardSym
theorem rankLe2_or_dimKerGe4_of_root {n q d : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K} {A : Adapter p ν} (B' : Board A ξ d)
    (hn : 11 ≤ n) (hq : 0 < q) (h : Saving B') (hroot : Orbit.Root (info B' false)) :
    RankLe2 B'.omegaForm ∨ (Torsion.Degenerate B'.omegaForm ∧ DimKerGe4 B'.omegaForm) := by
  have hsq : (Torsion.entries B') ^ 2 ≤ Torsion.localAnn (eval₂Hom p ξ) :=
    layer_killed_loss4 B' hn hq h hroot
  have hdeg : Torsion.Degenerate B'.omegaForm :=
    no_symplectic_isotropic_residual4 B' hn hq h hroot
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

theorem no_saving {n q d : ℕ} {K ν : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [Fintype ν] {p : Pol n q →+* K} {ξ : Fin n → K} {A : Adapter p ν} (B : Board A ξ d)
    (hn : 11 ≤ n) (hq : 0 < q) (h : Saving B) : False := by
  obtain ⟨B', h', hroot⟩ := exists_orbit_root_board B hn hq h
  rcases rankLe2_or_dimKerGe4_of_root B' hn hq h' hroot with hrk2 | ⟨hdeg, hd4⟩
  · exact Gromov.CurvedNonlinear.Eleven.no_rankLe2_residual5 B' hn hq h'.toResidualPoint5 hrk2
  · obtain ⟨V, _, c, s, _, hcne, ho⟩ := reduce_intNet4 (motion4 B' hn hq h' netPInt)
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


end Wave3.SmoothTargets
end
