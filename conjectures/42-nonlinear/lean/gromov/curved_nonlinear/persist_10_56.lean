module

public import gromov.curved_nonlinear.ten_fifty_six
public import gromov.curved_nonlinear.symbol_pair_class
public import gromov.curved_nonlinear.branch_pcert
public import gromov.curved.dilation.criterion

@[expose] public section

/-! # Unconditional Exclusion of Persistent Obstructions at `10 → 56` (`¬Persistent 10 56`, `Dilation.Lift 10 56`)

Combines:
1. The pure algebraic `SymbolPair.Hidden` classification (`SymbolPairClass.symbolPair_classification`),
2. Four explicit zero-`decide` `ℙ³` skew-symmetric nets killing `Planar4`, `ScalarSL2Orbit`,
   `RankLe1Q`, and `RankLe2` under `ResidualPoint4`,
3. Board column-swap and cyclic axis-permutation symmetries yielding `Orbit.Root (info B' false)`,
4. `TenFiftySix.layer_killed_loss4` + `Torsion.Square` wedge rank + the 3-dimensional root kernel
   `K₀(r) ≤ ker(Hidden Ω')`, forcing `RankLe2 Ω' ∨ (Degenerate Ω' ∧ DimKerGe4 Ω')`,
5. Valuation-ring Gaussian-elimination descent of `DimKerGe4` + `BranchPCert` (`netP_degenerate_w_zero`
   and `branchP_no_dimKerGe4`),

to prove unconditionally `no_persistent_ten_fifty_six : ¬Coisotropic.Persistent 10 56` and
`dilation_lift_ten_fifty_six : Dilation.Lift 10 56`.
-/

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.PersistentTenFiftySix

open Gromov.Curved.Conormal
open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets MvPolynomial
open Many Mixed Coupled SymbolPair Torsion IsLocalRing
open Pencil (raw reads brackets atSymbol_field samples Red Pole pole red_scale)
open Gromov.CurvedNonlinear.TenFiftySix
open Gromov.CurvedNonlinear.SymbolPairClass
open Gromov.CurvedNonlinear.BranchPCert

/-! ### 1. General 4-Parameter Integer Nets & Valuation Specialization -/

/-- A linearly independent 4-parameter skew-symmetric `6 × 6` net with explicit rational dual
coordinate functionals. -/
structure IntNet4 where
  M : Fin 4 → Quadratic.I → Quadratic.I → Int
  skew : ∀ k i j, M k j i = -M k i j
  dual : Fin 4 → Quadratic.I → Quadratic.I → ℚ
  ortho : ∀ k l : Fin 4,
    ∑ i : Quadratic.I, ∑ j : Quadratic.I, dual k i j * (M l i j : ℚ) =
      if k = l then 1 else 0

namespace IntNet4

def eval {K : Type} [Field K] (N : IntNet4) (c : Fin 4 → K) : Form K :=
  fun i j => ∑ k : Fin 4, (N.M k i j : K) * c k

lemma eval_skew {K : Type} [Field K] (N : IntNet4) (c : Fin 4 → K) :
    Quadratic.skew (N.eval c) := by
  intro i j
  simp only [eval, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [N.skew k j i, Int.cast_neg, neg_mul]

lemma eval_scale {K : Type} [Field K] (N : IntNet4) (s : K) (c : Fin 4 → K) :
    s • N.eval c = N.eval (s • c) := by
  funext i j
  simp only [eval, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma eval_add {K : Type} [Field K] (N : IntNet4) (c : Fin 4 → K) :
    c 0 • N.eval (Pi.single 0 1) + c 1 • N.eval (Pi.single 1 1) +
    c 2 • N.eval (Pi.single 2 1) + c 3 • N.eval (Pi.single 3 1) = N.eval c := by
  funext i j
  simp only [eval, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four,
    Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
    add_zero, zero_add]
  ring

def coord {K : Type} [Field K] (N : IntNet4) (Ω : Form K) (k : Fin 4) : K :=
  ∑ i : Quadratic.I, ∑ j : Quadratic.I, (N.dual k i j : K) * Ω i j

lemma coord_eval {K : Type} [Field K] [CharZero K] (N : IntNet4) (c : Fin 4 → K) (k : Fin 4) :
    N.coord (N.eval c) k = c k := by
  simp only [coord, eval, Finset.mul_sum]
  calc ∑ i : Quadratic.I, ∑ j : Quadratic.I, ∑ l : Fin 4,
          (N.dual k i j : K) * ((N.M l i j : K) * c l)
      = ∑ i : Quadratic.I, ∑ l : Fin 4, ∑ j : Quadratic.I,
          (N.dual k i j : K) * ((N.M l i j : K) * c l) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ l : Fin 4, ∑ i : Quadratic.I, ∑ j : Quadratic.I,
          (N.dual k i j : K) * ((N.M l i j : K) * c l) := Finset.sum_comm
    _ = ∑ l : Fin 4, (∑ i : Quadratic.I, ∑ j : Quadratic.I,
          (N.dual k i j : K) * (N.M l i j : K)) * c l := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ l : Fin 4, ((if k = l then (1 : ℚ) else 0 : ℚ) : K) * c l := by
        refine Finset.sum_congr rfl fun l _ => ?_
        have hq := congrArg (Rat.cast (K := K)) (N.ortho k l)
        simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] at hq
        rw [hq]
    _ = c k := by
        fin_cases k <;> simp [Fin.sum_univ_four]

lemma rat_cast_eq_algebraMap {K : Type} [Field K] [CharZero K] (q : ℚ) :
    (q : K) = algebraMap ℚ K q :=
  DFunLike.congr_fun (RingHom.ext_rat (Rat.castHom K) (algebraMap ℚ K)) q

lemma deriv_coord {K : Type} [Field K] [CharZero K] (N : IntNet4) {Ω : Form K}
    {δ : Derivation ℚ K K} {v : Fin 4 → K}
    (hδ : ∀ i j, δ (Ω i j) = N.eval v i j) (k : Fin 4) :
    δ (N.coord Ω k) = v k := by
  have hrat (q : ℚ) : δ (q : K) = 0 := by
    rw [rat_cast_eq_algebraMap]; exact δ.map_algebraMap q
  simp only [coord, map_sum, Derivation.leibniz, smul_eq_mul, hrat, mul_zero, add_zero, hδ]
  exact N.coord_eval v k

lemma red_int {K : Type} [Field K] [CharZero K] {V : ValuationSubring K}
    (hQ : ∀ u : ℚ, algebraMap ℚ K u ∈ V) (m : Int) :
    Red V (m : K) (m : ResidueField V) := by
  have hm : (m : K) ∈ V := by
    have h1 := hQ (m : ℚ)
    rw [← rat_cast_eq_algebraMap, Rat.cast_intCast] at h1
    exact h1
  refine ⟨⟨(m : K), hm⟩, rfl, ?_⟩
  have h1 : (⟨(m : K), hm⟩ : V) = (m : V) := Subtype.ext (by simp)
  rw [h1, map_intCast]

lemma red_eval {K : Type} [Field K] [CharZero K] {V : ValuationSubring K}
    (hQ : ∀ u : ℚ, algebraMap ℚ K u ∈ V) (N : IntNet4)
    {c : Fin 4 → K} {cbar : Fin 4 → ResidueField V}
    (hc : ∀ k, Red V (c k) (cbar k)) (i j : Quadratic.I) :
    Red V (N.eval c i j) (N.eval cbar i j) := by
  simp only [eval, Fin.sum_univ_four]
  exact ((((red_int hQ _).mul (hc 0)).add ((red_int hQ _).mul (hc 1))).add
    ((red_int hQ _).mul (hc 2))).add ((red_int hQ _).mul (hc 3))

end IntNet4

/-- Four-parameter velocity condition on a skew `6 × 6` form `Ω` along `N : IntNet4`. -/
def CanMove4 {K : Type} [Field K] [CharZero K] (Ω : Form K) (N : IntNet4) : Prop :=
  ∃ (δ : Derivation ℚ K K) (v : Fin 4 → K), v ≠ 0 ∧ ∀ i j, δ (Ω i j) = N.eval v i j

/-- Every `ResidualPoint4 B` at `10 ≤ n` satisfies `CanMove4 B.omegaForm N` for EVERY `IntNet4`. -/
theorem motion4 {n q d : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K} {A : Adapter p ν} (B : Board A ξ d)
    (hn : 10 ≤ n) (hq : 0 < q) (h : ResidualPoint4 B) (N : IntNet4) :
    CanMove4 B.omegaForm N := by
  classical
  obtain ⟨u0, hu0, hu0'⟩ := steer4 B h.room hn (N.eval_skew (Pi.single 0 1))
  obtain ⟨u1, hu1, hu1'⟩ := steer4 B h.room hn (N.eval_skew (Pi.single 1 1))
  obtain ⟨u2, hu2, hu2'⟩ := steer4 B h.room hn (N.eval_skew (Pi.single 2 1))
  obtain ⟨u3, hu3, hu3'⟩ := steer4 B h.room hn (N.eval_skew (Pi.single 3 1))
  have hc : n - 1 ≤ 2 * finrank K ((ν → K) ⧸ imageS A.mat ξ) + 3 := by
    have := h.room.sizes.1
    omega
  obtain ⟨O, ho, hs⟩ := h.room.control_budget hq hc h.budget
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

/-- Valuation specialization along any `IntNet4`: if `CanMove4 Ω N`, there exists a valuation
subring `V` with `CharZero (ResidueField V)`, nonzero `c : Fin 4 → ResidueField V`, and `s : K`
such that `s • Ω` reduces entrywise to `N.eval c`. -/
theorem reduce_intNet4 {K : Type} [Field K] [CharZero K] {Ω : Form K} {N : IntNet4}
    (hd : CanMove4 Ω N) :
    ∃ (V : ValuationSubring K) (_ : CharZero (ResidueField V))
      (c : Fin 4 → ResidueField V) (s : K),
      (∀ u : ℚ, algebraMap ℚ K u ∈ V) ∧ c ≠ 0 ∧ ∀ i j, Red V ((s • Ω) i j) (N.eval c i j) := by
  obtain ⟨δ, v, hvne, hδ⟩ := hd
  let U : Fin 4 → K := fun k => N.coord Ω k
  have hδU (k : Fin 4) : δ (U k) = v k := N.deriv_coord hδ k
  obtain ⟨i, hi⟩ : ∃ i, δ (U i) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hvne
    exact ⟨i, by rwa [hδU]⟩
  obtain ⟨V, hV⟩ := pole hi
  let ρ := residue V
  have hQ : ∀ u : ℚ, algebraMap ℚ K u ∈ V := fun u => hV.1 _ (δ.map_algebraMap _)
  let r := (algebraMap ℚ K).codRestrict V.toSubring hQ
  have : CharZero (ResidueField V) :=
    (RingHom.charZero_iff (ρ.comp r).injective).mp inferInstance
  obtain ⟨u, s, k, hk, hu⟩ := normalize V U ⟨i, fun he => hi (by rw [he, map_zero])⟩
  have ha (l : Fin 4) : Red V (s * U l) (ρ (u l)) := ⟨_, hu l, rfl⟩
  have hs : Red V s 0 := red_scale hV hi (ha i)
  have hcne : (fun l => ρ (u l)) ≠ 0 := by
    intro h0
    have := congrFun h0 k
    simp [hk] at this
  refine ⟨V, inferInstance, fun l => ρ (u l), s, hQ, hcne, fun a b => ?_⟩
  let rem := Ω a b - N.eval U a b
  have hrem_mem : rem ∈ V := hV.1 rem (by
    have hZ (m : Int) : δ (m : K) = 0 := by
      have h1 := δ.map_algebraMap (m : ℚ)
      rw [← IntNet4.rat_cast_eq_algebraMap, Rat.cast_intCast] at h1
      exact h1
    simp only [rem, IntNet4.eval, map_sub, map_sum, Derivation.leibniz, smul_eq_mul,
      hZ, mul_zero, add_zero, hδ, hδU, sub_self])
  have hrem : Red V rem (ρ ⟨rem, hrem_mem⟩) := ⟨⟨rem, hrem_mem⟩, rfl, rfl⟩
  have hnet := N.red_eval hQ ha a b
  have hcomb := (hs.mul hrem).add hnet
  have heq : s * rem + N.eval (fun l => s * U l) a b = (s • Ω) a b := by
    have hsc : s * N.eval U a b = N.eval (fun l => s * U l) a b :=
      congrFun (congrFun (N.eval_scale s U) a) b
    simp only [rem, Pi.smul_apply, smul_eq_mul]
    rw [← hsc]
    ring
  rw [zero_mul, zero_add, heq] at hcomb
  exact hcomb

/-! ### 2. Descent & Zero-`decide` `ℙ³` Net Killers for `RankLe1Q`, `RankLe2`, `Planar4`, `ScalarSL2Orbit` -/

/-- `RankLe1Q Ω`: all `2 × 2` minors of `Qmat Ω` vanish. -/
def RankLe1Q {K : Type} [Field K] (Ω : Form K) : Prop :=
  ∀ i₁ i₂ j₁ j₂ : H, Qmat Ω i₁ j₁ * Qmat Ω i₂ j₂ - Qmat Ω i₁ j₂ * Qmat Ω i₂ j₁ = 0

/-- `RankLe2 Ω`: all `4 × 4` Pfaffians of `Ω` vanish (`rank Ω ≤ 2`). -/
def RankLe2 {K : Type} [Field K] (Ω : Form K) : Prop :=
  ∀ i j k l : Quadratic.I, Ω i j * Ω k l - Ω i k * Ω j l + Ω i l * Ω j k = 0

/-- `ScalarJ0 Ω`: `Q(Ω)ᵀ S(Ω) Q(Ω)` is a scalar multiple of `J₀`. -/
def ScalarJ0 {K : Type} [Field K] (Ω : Form K) : Prop :=
  ∃ t : K, (Qmat Ω)ᵀ * Smat Ω * Qmat Ω = t • J0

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

private lemma rankLe2_descend {K : Type} [Field K] [CharZero K] {V : ValuationSubring K}
    {Ω : Form K} {W : Form (ResidueField V)} {s : K}
    (h : RankLe2 Ω) (ho : ∀ i j, Red V ((s • Ω) i j) (W i j)) :
    RankLe2 W := by
  intro i j k l
  have hr := (((ho i j).mul (ho k l)).sub ((ho i k).mul (ho j l))).add ((ho i l).mul (ho j k))
  apply hr.zero
  have := h i j k l
  simp only [Pi.smul_apply, smul_eq_mul]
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

private lemma scalarJ0_descend {K : Type} [Field K] [CharZero K] {V : ValuationSubring K}
    [CharZero (ResidueField V)]
    (hQ : ∀ u : ℚ, algebraMap ℚ K u ∈ V)
    {Ω : Form K} {W : Form (ResidueField V)} {s : K}
    (h : ScalarJ0 Ω) (ho : ∀ i j, Red V ((s • Ω) i j) (W i j)) :
    ScalarJ0 W := by
  obtain ⟨t, ht⟩ := h
  let M : Matrix H H K := (Qmat (s • Ω))ᵀ * Smat (s • Ω) * Qmat (s • Ω)
  let Mbar : Matrix H H (ResidueField V) := (Qmat W)ᵀ * Smat W * Qmat W
  have hQeq (i j : H) : Qmat (s • Ω) i j = s * Qmat Ω i j := by
    rw [Qmat_smul]; rfl
  have hSeq (i j : H) : Smat (s • Ω) i j = s * Smat Ω i j := by
    rw [Smat_smul]; rfl
  have hMred (i j : H) : Red V (M i j) (Mbar i j) := by
    simp only [M, Mbar, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, hQeq, hSeq]
    have hinner (b : H) : Red V
        ((s * Qmat Ω 0 i * (s * Smat Ω 0 b) + s * Qmat Ω 1 i * (s * Smat Ω 1 b) +
          s * Qmat Ω 2 i * (s * Smat Ω 2 b)) * (s * Qmat Ω b j))
        ((Qmat W 0 i * Smat W 0 b + Qmat W 1 i * Smat W 1 b +
          Qmat W 2 i * Smat W 2 b) * Qmat W b j) :=
      ((((red_Qmat ho 0 i).mul (red_Smat hQ ho 0 b)).add
        ((red_Qmat ho 1 i).mul (red_Smat hQ ho 1 b))).add
        ((red_Qmat ho 2 i).mul (red_Smat hQ ho 2 b))).mul (red_Qmat ho b j)
    exact ((hinner 0).add (hinner 1)).add (hinner 2)
  have hMeq : M = (s ^ 3 * t) • J0 := by
    simp only [M, Qmat_smul, Smat_smul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ht]
    congr 1; ring
  let lam : K := s ^ 3 * t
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
    have hinv_red : Red V lam⁻¹ 0 := by
      refine ⟨⟨lam⁻¹, hinv_mem⟩, rfl, ?_⟩
      by_contra hne
      have hu := (residue_ne_zero_iff_isUnit (⟨lam⁻¹, hinv_mem⟩ : V)).mp hne
      obtain ⟨b, hb⟩ := hu.exists_right_inv
      have hmul := congrArg Subtype.val hb
      simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at hmul
      have hlam_ne : lam ≠ 0 := fun h0 => hmem (by rw [h0]; exact V.zero_mem)
      have hbeq : (b : K) = lam := by
        apply mul_left_cancel₀ (inv_ne_zero hlam_ne)
        rw [hmul, inv_mul_cancel₀ hlam_ne]
      exact hmem (hbeq ▸ b.2)
    have h02 := hinv_red.mul (hMred 0 2)
    rw [zero_mul] at h02
    have hlam_ne : lam ≠ 0 := fun h0 => hmem (by rw [h0]; exact V.zero_mem)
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

/-! #### 2a. Explicit `IntNet4` for `RankLe1Q` (`Q = !![d, 2a, b; -a, 2d, c; -b, -2c, d]`) -/

def skewIntFn (v : H → Int) (i j : H) : Int :=
  match i, j with
  | 0, 1 => v 2 | 0, 2 => -v 1
  | 1, 0 => -v 2 | 1, 2 => v 0
  | 2, 0 => v 1 | 2, 1 => -v 0
  | _, _ => 0

def formInt (A B_ax C : H → Int) (S2 : H → H → Int) (a b : Quadratic.I) : Int :=
  let i := rowOf a; let j := rowOf b
  match colOf a, colOf b with
  | false, false => skewIntFn A i j
  | false, true  => S2 i j - skewIntFn B_ax i j
  | true,  false => -(S2 j i - skewIntFn B_ax j i)
  | true,  true  => skewIntFn C i j

lemma formInt_skew (A B_ax C : H → Int) (S2 : H → H → Int) (a b : Quadratic.I) :
    formInt A B_ax C S2 b a = -formInt A B_ax C S2 a b := by
  fin_cases a <;> fin_cases b <;> simp [formInt, skewIntFn, rowOf, colOf]

def qmatInt (M : Quadratic.I → Quadratic.I → Int) (i j : H) : Int :=
  match j with
  | 0 => M (fstCol (nxt i)) (fstCol (prv i))
  | 1 => M (fstCol (prv i)) (sndCol (nxt i)) - M (fstCol (nxt i)) (sndCol (prv i))
  | 2 => M (sndCol (nxt i)) (sndCol (prv i))

def smat2Int (M : Quadratic.I → Quadratic.I → Int) (i j : H) : Int :=
  M (fstCol i) (sndCol j) + M (fstCol j) (sndCol i)

private lemma Qmat_intNet4 {K : Type} [Field K] (N : IntNet4) (c : Fin 4 → K) (i j : H) :
    Qmat (N.eval c) i j =
      (qmatInt (N.M 0) i j : K) * c 0 + (qmatInt (N.M 1) i j : K) * c 1 +
      (qmatInt (N.M 2) i j : K) * c 2 + (qmatInt (N.M 3) i j : K) * c 3 := by
  fin_cases j
  · simp only [Qmat, extract, Mixed.index, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      qmatInt, IntNet4.eval, Fin.sum_univ_four]
  · simp only [Qmat, extract, Mixed.index, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      axial, qmatInt, IntNet4.eval, Fin.sum_univ_four, Int.cast_sub]
    ring
  · simp only [Qmat, extract, Mixed.index, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      qmatInt, IntNet4.eval, Fin.sum_univ_four]

private lemma Smat_intNet4 {K : Type} [Field K] [CharZero K] (N : IntNet4) (c : Fin 4 → K) (i j : H) :
    2 * Smat (N.eval c) i j =
      (smat2Int (N.M 0) i j : K) * c 0 + (smat2Int (N.M 1) i j : K) * c 1 +
      (smat2Int (N.M 2) i j : K) * c 2 + (smat2Int (N.M 3) i j : K) * c 3 := by
  simp only [Smat, extract, Mixed.index, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
    smat2Int, IntNet4.eval, Fin.sum_univ_four, Int.cast_add]
  ring

def netRank1M (k : Fin 4) : Quadratic.I → Quadratic.I → Int :=
  match k with
  | 0 => formInt ![0, -1, 0] ![1, 0, 0] ![0, 0, 0] (fun _ _ => 0)
  | 1 => formInt ![0, 0, -1] ![0, 0, 0] ![1, 0, 0] (fun _ _ => 0)
  | 2 => formInt ![0, 0, 0] ![0, 0, -1] ![0, 1, 0] (fun _ _ => 0)
  | 3 => formInt ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] (fun _ _ => 0)

def netRank1Dual (k : Fin 4) (i j : Quadratic.I) : ℚ :=
  match k with
  | 0 => if (i, j) = (4, 0) then -1 else 0
  | 1 => if (i, j) = (3, 5) then 1 else 0
  | 2 => if (i, j) = (5, 1) then 1 else 0
  | 3 => if (i, j) = (2, 4) then 1 else 0

def netRank1 : IntNet4 where
  M := netRank1M
  skew := fun k i j => by fin_cases k <;> dsimp [netRank1M] <;> exact formInt_skew _ _ _ _ i j
  dual := netRank1Dual
  ortho := fun k l => by
    fin_cases k <;> fin_cases l <;>
      simp [netRank1M, netRank1Dual, formInt, skewIntFn, rowOf, colOf, Fin.sum_univ_six]

private lemma netRank1_qmatInt :
    ∀ (k : Fin 4) (i j : H),
      qmatInt (netRank1M k) i j =
        match k with
        | 0 => (!![0, 2, 0; -1, 0, 0; 0, 0, 0] : Matrix H H Int) i j
        | 1 => (!![0, 0, 1; 0, 0, 0; -1, 0, 0] : Matrix H H Int) i j
        | 2 => (!![0, 0, 0; 0, 0, 1; 0, -2, 0] : Matrix H H Int) i j
        | 3 => (!![1, 0, 0; 0, 2, 0; 0, 0, 1] : Matrix H H Int) i j := by decide

lemma netRank1_no_rankLe1Q {K : Type} [Field K] [CharZero K] {c : Fin 4 → K}
    (hne : c ≠ 0) : ¬RankLe1Q (netRank1.eval c) := by
  intro h
  have hQ (i j : H) : Qmat (netRank1.eval c) i j =
      (!![c 3, 2 * c 0, c 1; -c 0, 2 * c 3, c 2; -c 1, -2 * c 2, c 3] : Matrix H H K) i j := by
    rw [Qmat_intNet4]
    change (qmatInt (netRank1M 0) i j : K) * c 0 + (qmatInt (netRank1M 1) i j : K) * c 1 +
      (qmatInt (netRank1M 2) i j : K) * c 2 + (qmatInt (netRank1M 3) i j : K) * c 3 = _
    rw [netRank1_qmatInt 0 i j, netRank1_qmatInt 1 i j, netRank1_qmatInt 2 i j, netRank1_qmatInt 3 i j]
    fin_cases i <;> fin_cases j <;> simp
  have m01 := h 0 1 0 1; have m02 := h 0 2 0 2; have m12 := h 1 2 1 2
  have m01_12 := h 0 1 1 2; have m12_01 := h 1 2 0 1
  simp only [hQ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at m01 m02 m12 m01_12 m12_01
  have hbd : c 1 * c 3 = 0 := by
    have h4 : (4 : K) * (c 1 * c 3) = 0 := by linear_combination m12_01 - m01_12
    exact (mul_eq_zero.mp h4).resolve_left (by norm_num)
  have hd : c 3 = 0 := by
    rcases mul_eq_zero.mp hbd with hb | hd
    · exact sq_eq_zero_iff.mp (by rw [hb] at m02; linear_combination m02 : c 3 ^ 2 = 0)
    · exact hd
  have ha : c 0 = 0 :=
    sq_eq_zero_iff.mp (by rw [hd] at m01; linear_combination m01 / 2 : c 0 ^ 2 = 0)
  have hb : c 1 = 0 :=
    sq_eq_zero_iff.mp (by rw [hd] at m02; linear_combination m02 : c 1 ^ 2 = 0)
  have hc : c 2 = 0 :=
    sq_eq_zero_iff.mp (by rw [hd] at m12; linear_combination m12 / 2 : c 2 ^ 2 = 0)
  exact hne (funext fun k => by fin_cases k <;> simp [ha, hb, hc, hd])

/-! #### 2b. Explicit `IntNet4` for `RankLe2` (`A = C = 0, B = !![d, a, b; -a, d, c; -b, -c, d]`) -/

def blockInt (M : H → H → Int) (a b : Quadratic.I) : Int :=
  match colOf a, colOf b with
  | false, true => M (rowOf a) (rowOf b)
  | true, false => -M (rowOf b) (rowOf a)
  | _, _ => 0

lemma blockInt_skew (M : H → H → Int) (a b : Quadratic.I) :
    blockInt M b a = -blockInt M a b := by
  fin_cases a <;> fin_cases b <;> simp [blockInt, rowOf, colOf]

def netRank2M (k : Fin 4) : Quadratic.I → Quadratic.I → Int :=
  match k with
  | 0 => blockInt !![0, 1, 0; -1, 0, 0; 0, 0, 0]
  | 1 => blockInt !![0, 0, 1; 0, 0, 0; -1, 0, 0]
  | 2 => blockInt !![0, 0, 0; 0, 0, 1; 0, -1, 0]
  | 3 => blockInt !![1, 0, 0; 0, 1, 0; 0, 0, 1]

def netRank2Dual (k : Fin 4) (i j : Quadratic.I) : ℚ :=
  match k with
  | 0 => if (i, j) = (0, 3) then 1 else 0
  | 1 => if (i, j) = (0, 5) then 1 else 0
  | 2 => if (i, j) = (2, 5) then 1 else 0
  | 3 => if (i, j) = (0, 1) then 1 else 0

def netRank2 : IntNet4 where
  M := netRank2M
  skew := fun k i j => by fin_cases k <;> dsimp [netRank2M] <;> exact blockInt_skew _ i j
  dual := netRank2Dual
  ortho := fun k l => by
    fin_cases k <;> fin_cases l <;>
      simp [netRank2M, netRank2Dual, blockInt, rowOf, colOf, Fin.sum_univ_six]

lemma netRank2_no_rankLe2 {K : Type} [Field K] [CharZero K] {c : Fin 4 → K}
    (hne : c ≠ 0) : ¬RankLe2 (netRank2.eval c) := by
  intro h
  have p01 := h 0 2 1 3; have p02 := h 0 4 1 5; have p12 := h 2 4 3 5
  have p01_12 := h 0 2 3 5; have p12_01 := h 2 4 1 3
  simp only [IntNet4.eval, netRank2, netRank2M, blockInt, rowOf, colOf, Fin.sum_univ_four,
    Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Int.cast_zero, Int.cast_one, Int.cast_neg,
    zero_mul, one_mul, neg_one_mul, add_zero, zero_add] at p01 p02 p12 p01_12 p12_01
  have hbd : c 1 * c 3 = 0 := by
    have h2 : (2 : K) * (c 1 * c 3) = 0 := by linear_combination p01_12 - p12_01
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hd : c 3 = 0 := by
    rcases mul_eq_zero.mp hbd with hb | hd
    · exact sq_eq_zero_iff.mp (by rw [hb] at p02; linear_combination -p02 : c 3 ^ 2 = 0)
    · exact hd
  have ha : c 0 = 0 :=
    sq_eq_zero_iff.mp (by rw [hd] at p01; linear_combination -p01 : c 0 ^ 2 = 0)
  have hb : c 1 = 0 :=
    sq_eq_zero_iff.mp (by rw [hd] at p02; linear_combination -p02 : c 1 ^ 2 = 0)
  have hc : c 2 = 0 :=
    sq_eq_zero_iff.mp (by rw [hd] at p12; linear_combination -p12 : c 2 ^ 2 = 0)
  exact hne (funext fun k => by fin_cases k <;> simp [ha, hb, hc, hd])

/-! #### 2c. Explicit `IntNet4` for `Planar4` (`Q = 2!![a, d, 0; 0, b, d; d, 0, c]`, `S = 2 diag(a, b, c)`) -/

def netPlanarM (k : Fin 4) : Quadratic.I → Quadratic.I → Int :=
  match k with
  | 0 => formInt ![2, 0, 0] ![0, 0, 0] ![0, 0, 0] !![2, 0, 0; 0, 0, 0; 0, 0, 0]
  | 1 => formInt ![0, 0, 0] ![0, 1, 0] ![0, 0, 0] !![0, 0, 0; 0, 2, 0; 0, 0, 0]
  | 2 => formInt ![0, 0, 0] ![0, 0, 0] ![0, 0, 2] !![0, 0, 0; 0, 0, 0; 0, 0, 2]
  | 3 => formInt ![0, 0, 2] ![1, 0, 0] ![0, 2, 0] (fun _ _ => 0)

def netPlanarDual (k : Fin 4) (i j : Quadratic.I) : ℚ :=
  match k with
  | 0 => if (i, j) = (0, 1) then 1 / 2 else 0
  | 1 => if (i, j) = (2, 3) then 1 / 2 else 0
  | 2 => if (i, j) = (4, 5) then 1 / 2 else 0
  | 3 => if (i, j) = (0, 2) then 1 / 2 else 0

def netPlanar : IntNet4 where
  M := netPlanarM
  skew := fun k i j => by fin_cases k <;> dsimp [netPlanarM] <;> exact formInt_skew _ _ _ _ i j
  dual := netPlanarDual
  ortho := fun k l => by
    fin_cases k <;> fin_cases l <;>
      simp [netPlanarM, netPlanarDual, formInt, skewIntFn, rowOf, colOf, Fin.sum_univ_six]

private lemma netPlanar_qmatInt :
    ∀ (k : Fin 4) (i j : H),
      qmatInt (netPlanarM k) i j =
        match k with
        | 0 => (!![2, 0, 0; 0, 0, 0; 0, 0, 0] : Matrix H H Int) i j
        | 1 => (!![0, 0, 0; 0, 2, 0; 0, 0, 0] : Matrix H H Int) i j
        | 2 => (!![0, 0, 0; 0, 0, 0; 0, 0, 2] : Matrix H H Int) i j
        | 3 => (!![0, 2, 0; 0, 0, 2; 2, 0, 0] : Matrix H H Int) i j := by decide

private lemma netPlanar_smat2Int :
    ∀ (k : Fin 4) (i j : H),
      smat2Int (netPlanarM k) i j =
        match k with
        | 0 => (!![4, 0, 0; 0, 0, 0; 0, 0, 0] : Matrix H H Int) i j
        | 1 => (!![0, 0, 0; 0, 4, 0; 0, 0, 0] : Matrix H H Int) i j
        | 2 => (!![0, 0, 0; 0, 0, 0; 0, 0, 4] : Matrix H H Int) i j
        | 3 => (!![0, 0, 0; 0, 0, 0; 0, 0, 0] : Matrix H H Int) i j := by decide

lemma netPlanar_no_planar4 {K : Type} [Field K] [CharZero K] {c : Fin 4 → K}
    (hne : c ≠ 0) : ¬Planar4 (netPlanar.eval c) := by
  rintro ⟨v, hvne, hQv, hquad⟩
  have hQ (i j : H) : Qmat (netPlanar.eval c) i j =
      (!![2 * c 0, 2 * c 3, 0; 0, 2 * c 1, 2 * c 3; 2 * c 3, 0, 2 * c 2] : Matrix H H K) i j := by
    rw [Qmat_intNet4]
    change (qmatInt (netPlanarM 0) i j : K) * c 0 + (qmatInt (netPlanarM 1) i j : K) * c 1 +
      (qmatInt (netPlanarM 2) i j : K) * c 2 + (qmatInt (netPlanarM 3) i j : K) * c 3 = _
    rw [netPlanar_qmatInt 0 i j, netPlanar_qmatInt 1 i j, netPlanar_qmatInt 2 i j, netPlanar_qmatInt 3 i j]
    fin_cases i <;> fin_cases j <;> simp
  have hS (i j : H) : Smat (netPlanar.eval c) i j =
      (!![2 * c 0, 0, 0; 0, 2 * c 1, 0; 0, 0, 2 * c 2] : Matrix H H K) i j := by
    apply mul_left_cancel₀ (two_ne_zero (α := K))
    rw [Smat_intNet4]
    change (smat2Int (netPlanarM 0) i j : K) * c 0 + (smat2Int (netPlanarM 1) i j : K) * c 1 +
      (smat2Int (netPlanarM 2) i j : K) * c 2 + (smat2Int (netPlanarM 3) i j : K) * c 3 = _
    rw [netPlanar_smat2Int 0 i j, netPlanar_smat2Int 1 i j, netPlanar_smat2Int 2 i j, netPlanar_smat2Int 3 i j]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have hqS (u : H → K) (hu : ∑ i : H, v i * u i = 0) :
      c 0 * u 0 ^ 2 + c 1 * u 1 ^ 2 + c 2 * u 2 ^ 2 = 0 := by
    have h1 := hquad u hu
    have h2 : ∑ i : H, ∑ j : H, u i * (extract false (netPlanar.eval c)).2.1 i j * u j =
        ∑ i : H, ∑ j : H, u i * Smat (netPlanar.eval c) i j * u j := by
      simp only [Smat, Fin.sum_univ_three]; ring
    rw [h2] at h1
    simp only [Fin.sum_univ_three, hS, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h1
    linear_combination h1 / 2
  have hq0 := hQv 0; have hq1 := hQv 1; have hq2 := hQv 2
  simp only [Fin.sum_univ_three, hQ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hq0 hq1 hq2
  have hdetQ : (c 0 * c 1 * c 2 + c 3 ^ 3) * v 0 = 0 ∧
      (c 0 * c 1 * c 2 + c 3 ^ 3) * v 1 = 0 ∧ (c 0 * c 1 * c 2 + c 3 ^ 3) * v 2 = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (c 1 * c 2 / 2) * hq0 + (c 3 ^ 2 / 2) * hq1 - (c 1 * c 3 / 2) * hq2
    · linear_combination -(c 2 * c 3 / 2) * hq0 + (c 0 * c 2 / 2) * hq1 + (c 3 ^ 2 / 2) * hq2
    · linear_combination (c 3 ^ 2 / 2) * hq0 - (c 0 * c 3 / 2) * hq1 + (c 0 * c 1 / 2) * hq2
  have habc_d : c 0 * c 1 * c 2 + c 3 ^ 3 = 0 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hvne
    fin_cases k
    · exact (mul_eq_zero.mp hdetQ.1).resolve_right hk
    · exact (mul_eq_zero.mp hdetQ.2.1).resolve_right hk
    · exact (mul_eq_zero.mp hdetQ.2.2).resolve_right hk
  -- Evaluate `hqS` on the three canonical vectors in `v^⊥` and their sums
  have e01 : c 0 * v 1 ^ 2 + c 1 * v 0 ^ 2 = 0 := by
    have := hqS ![-v 1, v 0, 0] (by simp [Fin.sum_univ_three]; ring)
    simpa [Fin.sum_univ_three] using this
  have e02 : c 0 * v 2 ^ 2 + c 2 * v 0 ^ 2 = 0 := by
    have := hqS ![-v 2, 0, v 0] (by simp [Fin.sum_univ_three]; ring)
    simpa [Fin.sum_univ_three] using this
  have e12 : c 1 * v 2 ^ 2 + c 2 * v 1 ^ 2 = 0 := by
    have := hqS ![0, -v 2, v 1] (by simp [Fin.sum_univ_three]; ring)
    simpa [Fin.sum_univ_three] using this
  have p0 : c 0 * v 1 * v 2 = 0 := by
    have hsum := hqS ![-(v 1 + v 2), v 0, v 0] (by simp [Fin.sum_univ_three]; ring)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hsum
    linear_combination (hsum - e01 - e02) / 2
  have p1 : c 1 * v 0 * v 2 = 0 := by
    have hsum := hqS ![v 1, -(v 0 + v 2), v 1] (by simp [Fin.sum_univ_three]; ring)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hsum
    linear_combination (hsum - e01 - e12) / 2
  have p2 : c 2 * v 0 * v 1 = 0 := by
    have hsum := hqS ![v 2, v 2, -(v 0 + v 1)] (by simp [Fin.sum_univ_three]; ring)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hsum
    linear_combination (hsum - e02 - e12) / 2
  have habc : c 0 * c 1 * c 2 = 0 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hvne
    fin_cases k
    · by_cases h1 : v 1 = 0
      · have hc1 : c 1 = 0 := (mul_eq_zero.mp (by rw [h1] at e01; linear_combination e01 : c 1 * v 0 ^ 2 = 0)).resolve_right (pow_ne_zero 2 hk)
        simp [hc1]
      · have h0 : c 2 * v 0 * v 1 = 0 := p2
        have hc2 : c 2 = 0 := (mul_eq_zero.mp (by linear_combination h0 : c 2 * (v 0 * v 1) = 0)).resolve_right (mul_ne_zero hk h1)
        simp [hc2]
    · by_cases h2 : v 2 = 0
      · have hc2 : c 2 = 0 := (mul_eq_zero.mp (by rw [h2] at e12; linear_combination e12 : c 2 * v 1 ^ 2 = 0)).resolve_right (pow_ne_zero 2 hk)
        simp [hc2]
      · have hc0 : c 0 = 0 := (mul_eq_zero.mp (by linear_combination p0 : c 0 * (v 1 * v 2) = 0)).resolve_right (mul_ne_zero hk h2)
        simp [hc0]
    · by_cases h0 : v 0 = 0
      · have hc0 : c 0 = 0 := (mul_eq_zero.mp (by rw [h0] at e02; linear_combination e02 : c 0 * v 2 ^ 2 = 0)).resolve_right (pow_ne_zero 2 hk)
        simp [hc0]
      · have hc1 : c 1 = 0 := (mul_eq_zero.mp (by linear_combination p1 : c 1 * (v 0 * v 2) = 0)).resolve_right (mul_ne_zero h0 hk)
        simp [hc1]
  have hd : c 3 = 0 := by
    have hd3 : c 3 ^ 3 = 0 := by linear_combination habc_d - habc
    exact eq_zero_of_pow_eq_zero hd3
  rw [hd] at hq0 hq1 hq2
  have ha0 : c 0 * v 0 = 0 := by linear_combination hq0 / 2
  have hb1 : c 1 * v 1 = 0 := by linear_combination hq1 / 2
  have hc2 : c 2 * v 2 = 0 := by linear_combination hq2 / 2
  have hall : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hvne
    fin_cases k
    · have h0 := (mul_eq_zero.mp ha0).resolve_right hk
      have h1 := (mul_eq_zero.mp (by rw [h0] at e01; linear_combination e01 : c 1 * v 0 ^ 2 = 0)).resolve_right (pow_ne_zero 2 hk)
      have h2 := (mul_eq_zero.mp (by rw [h0] at e02; linear_combination e02 : c 2 * v 0 ^ 2 = 0)).resolve_right (pow_ne_zero 2 hk)
      exact ⟨h0, h1, h2⟩
    · have h1 := (mul_eq_zero.mp hb1).resolve_right hk
      have h0 := (mul_eq_zero.mp (by rw [h1] at e01; linear_combination e01 : c 0 * v 1 ^ 2 = 0)).resolve_right (pow_ne_zero 2 hk)
      have h2 := (mul_eq_zero.mp (by rw [h1] at e12; linear_combination e12 : c 2 * v 1 ^ 2 = 0)).resolve_right (pow_ne_zero 2 hk)
      exact ⟨h0, h1, h2⟩
    · have h2 := (mul_eq_zero.mp hc2).resolve_right hk
      have h0 := (mul_eq_zero.mp (by rw [h2] at e02; linear_combination e02 : c 0 * v 2 ^ 2 = 0)).resolve_right (pow_ne_zero 2 hk)
      have h1 := (mul_eq_zero.mp (by rw [h2] at e12; linear_combination e12 : c 1 * v 2 ^ 2 = 0)).resolve_right (pow_ne_zero 2 hk)
      exact ⟨h0, h1, h2⟩
  exact hne (funext fun k => by fin_cases k <;> simp [hall.1, hall.2.1, hall.2.2, hd])

/-! #### 2d. Explicit `IntNet4` for `ScalarSL2Orbit` (`Cand3`: `Q = 2!![a,d,0;0,b,d;d,0,c]`, `S = 2!![a,d,0;d,b,0;0,0,c]`) -/

def netCand3M (k : Fin 4) : Quadratic.I → Quadratic.I → Int :=
  match k with
  | 0 => formInt ![2, 0, 0] ![0, 0, 0] ![0, 0, 0] !![2, 0, 0; 0, 0, 0; 0, 0, 0]
  | 1 => formInt ![0, 0, 0] ![0, 1, 0] ![0, 0, 0] !![0, 0, 0; 0, 2, 0; 0, 0, 0]
  | 2 => formInt ![0, 0, 0] ![0, 0, 0] ![0, 0, 2] !![0, 0, 0; 0, 0, 0; 0, 0, 2]
  | 3 => formInt ![0, 0, 2] ![1, 0, 0] ![0, 2, 0] !![0, 2, 0; 2, 0, 0; 0, 0, 0]

def netCand3Dual (k : Fin 4) (i j : Quadratic.I) : ℚ :=
  match k with
  | 0 => if (i, j) = (0, 1) then 1 / 2 else 0
  | 1 => if (i, j) = (2, 3) then 1 / 2 else 0
  | 2 => if (i, j) = (4, 5) then 1 / 2 else 0
  | 3 => if (i, j) = (0, 2) then 1 / 2 else 0

def netCand3 : IntNet4 where
  M := netCand3M
  skew := fun k i j => by fin_cases k <;> dsimp [netCand3M] <;> exact formInt_skew _ _ _ _ i j
  dual := netCand3Dual
  ortho := fun k l => by
    fin_cases k <;> fin_cases l <;>
      simp [netCand3M, netCand3Dual, formInt, skewIntFn, rowOf, colOf, Fin.sum_univ_six]

private lemma netCand3_qmatInt :
    ∀ (k : Fin 4) (i j : H),
      qmatInt (netCand3M k) i j =
        match k with
        | 0 => (!![2, 0, 0; 0, 0, 0; 0, 0, 0] : Matrix H H Int) i j
        | 1 => (!![0, 0, 0; 0, 2, 0; 0, 0, 0] : Matrix H H Int) i j
        | 2 => (!![0, 0, 0; 0, 0, 0; 0, 0, 2] : Matrix H H Int) i j
        | 3 => (!![0, 2, 0; 0, 0, 2; 2, 0, 0] : Matrix H H Int) i j := by decide

private lemma netCand3_smat2Int :
    ∀ (k : Fin 4) (i j : H),
      smat2Int (netCand3M k) i j =
        match k with
        | 0 => (!![4, 0, 0; 0, 0, 0; 0, 0, 0] : Matrix H H Int) i j
        | 1 => (!![0, 0, 0; 0, 4, 0; 0, 0, 0] : Matrix H H Int) i j
        | 2 => (!![0, 0, 0; 0, 0, 0; 0, 0, 4] : Matrix H H Int) i j
        | 3 => (!![0, 4, 0; 4, 0, 0; 0, 0, 0] : Matrix H H Int) i j := by decide

lemma netCand3_no_scalarJ0 {K : Type} [Field K] [CharZero K] {c : Fin 4 → K}
    (hne : c ≠ 0) : ¬ScalarJ0 (netCand3.eval c) := by
  rintro ⟨t, ht⟩
  have hQ (i j : H) : Qmat (netCand3.eval c) i j =
      (!![2 * c 0, 2 * c 3, 0; 0, 2 * c 1, 2 * c 3; 2 * c 3, 0, 2 * c 2] : Matrix H H K) i j := by
    rw [Qmat_intNet4]
    change (qmatInt (netCand3M 0) i j : K) * c 0 + (qmatInt (netCand3M 1) i j : K) * c 1 +
      (qmatInt (netCand3M 2) i j : K) * c 2 + (qmatInt (netCand3M 3) i j : K) * c 3 = _
    rw [netCand3_qmatInt 0 i j, netCand3_qmatInt 1 i j, netCand3_qmatInt 2 i j, netCand3_qmatInt 3 i j]
    fin_cases i <;> fin_cases j <;> simp
  have hS (i j : H) : Smat (netCand3.eval c) i j =
      (!![2 * c 0, 2 * c 3, 0; 2 * c 3, 2 * c 1, 0; 0, 0, 2 * c 2] : Matrix H H K) i j := by
    apply mul_left_cancel₀ (two_ne_zero (α := K))
    rw [Smat_intNet4]
    change (smat2Int (netCand3M 0) i j : K) * c 0 + (smat2Int (netCand3M 1) i j : K) * c 1 +
      (smat2Int (netCand3M 2) i j : K) * c 2 + (smat2Int (netCand3M 3) i j : K) * c 3 = _
    rw [netCand3_smat2Int 0 i j, netCand3_smat2Int 1 i j, netCand3_smat2Int 2 i j, netCand3_smat2Int 3 i j]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have e00 := congrFun (congrFun ht 0) 0
  have e01 := congrFun (congrFun ht 0) 1
  have e02 := congrFun (congrFun ht 0) 2
  have e11 := congrFun (congrFun ht 1) 1
  have e12 := congrFun (congrFun ht 1) 2
  have e22 := congrFun (congrFun ht 2) 2
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_three, hQ, hS, J0, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at e00 e01 e02 e11 e12 e22
  by_cases hd : c 3 = 0
  · rw [hd] at e00 e02 e11 e22
    have ha : c 0 = 0 := eq_zero_of_pow_eq_zero (by linear_combination e00 / 8 : c 0 ^ 3 = 0)
    have hc : c 2 = 0 := eq_zero_of_pow_eq_zero (by linear_combination e22 / 8 : c 2 ^ 3 = 0)
    have hb : c 1 = 0 := eq_zero_of_pow_eq_zero (by linear_combination (e11 + 2 * e02) / 8 : c 1 ^ 3 = 0)
    exact hne (funext fun k => by fin_cases k <;> simp [ha, hb, hc, hd])
  · have hb2 : c 1 ^ 2 + c 3 ^ 2 = 0 := by
      apply mul_left_cancel₀ hd
      linear_combination e12 / 8
    have hab : c 0 * (c 0 + c 1) = 0 := by
      apply mul_left_cancel₀ hd
      linear_combination e01 / 8
    rcases mul_eq_zero.mp hab with ha | hab'
    · rw [ha] at e00 e02 e11
      have hc : c 2 = 0 := (mul_eq_zero.mp (by linear_combination e00 / 8 : c 2 * c 3 ^ 2 = 0)).resolve_right (pow_ne_zero 2 hd)
      rw [hc] at e02
      have h11 : c 1 * (c 3 ^ 2) = 0 := by
        linear_combination (e11 + 2 * e02) / 8 - c 1 * hb2
      have hb : c 1 = 0 := (mul_eq_zero.mp h11).resolve_right (pow_ne_zero 2 hd)
      rw [hb] at hb2
      exact hd (sq_eq_zero_iff.mp (by linear_combination hb2 : c 3 ^ 2 = 0))
    · have ha : c 0 = -c 1 := by linear_combination hab'
      have hbne : c 1 ≠ 0 := fun hb0 => by
        rw [hb0] at hb2; exact hd (sq_eq_zero_iff.mp (by linear_combination hb2 : c 3 ^ 2 = 0))
      have hc : c 2 = -c 1 := by
        apply mul_left_cancel₀ (pow_ne_zero 2 hbne)
        rw [ha] at e00
        linear_combination -(e00 / 8) + c 2 * hb2
      rw [hc] at e22
      have hb3 : (2 : K) * c 1 ^ 3 = 0 := by linear_combination -(e22 / 8) + c 1 * hb2
      exact hbne (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hb3).resolve_left two_ne_zero))

/-! #### 2e. `IntNet4` Wrapper for `BranchPCert.netP` -/

def netPM (k : Fin 4) (i j : Quadratic.I) : Int :=
  match k with
  | 0 => M0Z i j
  | 1 => M1Z i j
  | 2 => M2Z i j
  | 3 => M3Z i j

def netPDual (k : Fin 4) (i j : Quadratic.I) : ℚ :=
  match k with
  | 0 => if (i, j) = (0, 1) then 1 else if (i, j) = (0, 5) then -1 else if (i, j) = (1, 5) then 1 else 0
  | 1 => if (i, j) = (1, 5) then -1 else 0
  | 2 => if (i, j) = (0, 1) then -1 else 0
  | 3 => if (i, j) = (0, 1) then 1 else if (i, j) = (0, 3) then -1 else 0

def netPInt : IntNet4 where
  M := netPM
  skew := fun k i j => by
    fin_cases k
    · exact M0Z_skew i j
    · exact M1Z_skew i j
    · exact M2Z_skew i j
    · exact M3Z_skew i j
  dual := netPDual
  ortho := fun k l => by
    fin_cases k <;> fin_cases l <;>
      simp [netPM, netPDual, M0Z, M1Z, M2Z, M3Z, Fin.sum_univ_six]

lemma netPInt_eval_eq {K : Type} [Field K] (c : Fin 4 → K) :
    netPInt.eval c = netP (c 0) (c 1) (c 2) (c 3) := by
  funext i j
  simp only [IntNet4.eval, netPInt, netPM, netP, Fin.sum_univ_four]

/-! ### 3. Board Symmetries (`swapColBoard` and `permAxisBoard`) & `Orbit.Root` Extraction -/

section BoardSym

variable {n q d : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K} {A : Adapter p ν}

def boolSwap : Bool ≃ Bool where
  toFun := (!·)
  invFun := (!·)
  left_inv := Bool.not_not
  right_inv := Bool.not_not

/-- Swap the two columns (`false ↔ true`) of a `Board`, preserving `Z` and `ResidualPoint4`. -/
def swapColBoard (B : Board A ξ d) : Board A ξ d where
  P := B.P
  e := (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) boolSwap)).trans B.e
  tag := fun k => B.tag (!k)
  F := B.F
  ax := B.ax
  value := B.value
  detect := fun z hm hc h0 h1 => B.detect z hm hc h1 h0

lemma swapColBoard_Z (B : Board A ξ d) : (swapColBoard B).Z = B.Z := by
  ext i s
  simp only [Board.Z, Matrix.of_apply, swapColBoard, Equiv.symm_trans_apply,
    Equiv.sumCongr_symm, Equiv.refl_symm]
  cases h : B.e.symm i with
  | inl j => simp [Board.pick]
  | inr y =>
    cases y with
    | inl r => simp [Board.pick]
    | inr k => simp [Board.pick, boolSwap]

lemma swapColBoard_place (B : Board A ξ d) (k : Bool) :
    (swapColBoard B).place k = B.place (!k) := by
  simp [Board.place, swapColBoard, boolSwap]

lemma swapColBoard_col (B : Board A ξ d) (k : Bool) :
    (swapColBoard B).col k = B.col (!k) := by
  funext s
  simp [Board.col, swapColBoard_Z, swapColBoard_place]

lemma swapColBoard_out (B : Board A ξ d) (j : Cut) (k : Bool) :
    (swapColBoard B).out j k = B.out j (!k) := by
  rw [Board.out, swapColBoard_col]; rfl

lemma swapColBoard_residual (B : Board A ξ d) (h : ResidualPoint4 B) :
    ResidualPoint4 (swapColBoard B) :=
  ⟨h.fixed, h.free, h.normalized, h.test, h.budget, Many.change_basis (swapColBoard B) h.room⟩

/-- Permute the three omitted axes of a `Board` by `σ : Cut ≃ Cut`, preserving `Z`, `vec`, `tag`,
and `ResidualPoint4`. -/
def permAxisBoard (B : Board A ξ d) (σ : Cut ≃ Cut) : Board A ξ d where
  P := {
    row := B.P.row
    iso := B.P.iso
    read := B.P.read
    axis := σ.toEmbedding.trans B.P.axis
    omit_row := fun i j => B.P.omit_row i (σ j) }
  e := B.e
  tag := B.tag
  F := {
    ax := fun i => B.F.ax (σ i)
    r := fun i => B.F.r (σ i)
    u := fun i => B.F.u (σ i)
    norm := fun i j => by simp [B.F.norm, σ.injective.eq_iff]
    rel := fun i z => B.F.rel (σ i) z
    frozen := fun i => B.F.frozen (σ i) }
  ax := fun i => B.ax (σ i)
  value := fun i z hz => B.value (σ i) z hz
  detect := B.detect

lemma permAxisBoard_Z (B : Board A ξ d) (σ : Cut ≃ Cut) : (permAxisBoard B σ).Z = B.Z := by
  ext i s
  simp only [Board.Z, Matrix.of_apply, permAxisBoard]
  cases B.e.symm i with
  | inl j => rfl
  | inr y => cases y <;> rfl

lemma permAxisBoard_col (B : Board A ξ d) (σ : Cut ≃ Cut) (k : Bool) :
    (permAxisBoard B σ).col k = B.col k := by
  funext s
  simp only [Board.col, Board.place, permAxisBoard_Z]
  rfl

lemma permAxisBoard_vec (B : Board A ξ d) (σ : Cut ≃ Cut) (k : Bool) :
    (permAxisBoard B σ).vec k = B.vec k := by
  funext s
  simp [Board.vec, permAxisBoard_col]

lemma permAxisBoard_out (B : Board A ξ d) (σ : Cut ≃ Cut) (j : Cut) (k : Bool) :
    (permAxisBoard B σ).out j k = B.out (σ j) k := by
  rw [Board.out, permAxisBoard_col]; rfl

lemma permAxisBoard_residual (B : Board A ξ d) (σ : Cut ≃ Cut) (h : ResidualPoint4 B) :
    ResidualPoint4 (permAxisBoard B σ) :=
  ⟨h.fixed, h.free, h.normalized, h.test, h.budget, Many.change_basis (permAxisBoard B σ) h.room⟩

def cyc1 : Cut ≃ Cut where
  toFun := nxt
  invFun := prv
  left_inv := fun i => by fin_cases i <;> rfl
  right_inv := fun i => by fin_cases i <;> rfl

def cyc2 : Cut ≃ Cut where
  toFun := prv
  invFun := nxt
  left_inv := fun i => by fin_cases i <;> rfl
  right_inv := fun i => by fin_cases i <;> rfl

lemma info_swapColBoard (B : Board A ξ d) :
    (info (swapColBoard B) false).1 = (info B false).2.2 ∧
    axial (info (swapColBoard B) false).2.1 = axial (info B false).2.1 ∧
    (info (swapColBoard B) false).2.2 = (info B false).1 := by
  refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun i => ?_⟩
  · simp [info, encode, Mixed.column, swapColBoard_out]
  · simp only [info, encode, Mixed.column, axial, swapColBoard_out, Bool.not_false, Bool.not_true]
    have h1 := Mixed.anti (d := horizontal q) (B.out (prv i) true) (B.out (nxt i) false)
    have h2 := Mixed.anti (d := horizontal q) (B.out (nxt i) true) (B.out (prv i) false)
    rw [h1, h2, map_neg, map_neg]
    ring
  · simp [info, encode, Mixed.column, swapColBoard_out]

lemma info_permAxisBoard_cyc1 (B : Board A ξ d) (i : H) :
    (info (permAxisBoard B cyc1) false).1 i = (info B false).1 (nxt i) ∧
    axial (info (permAxisBoard B cyc1) false).2.1 i = axial (info B false).2.1 (nxt i) ∧
    (info (permAxisBoard B cyc1) false).2.2 i = (info B false).2.2 (nxt i) := by
  fin_cases i <;>
    simp [info, encode, Mixed.column, axial, permAxisBoard_out, cyc1, nxt, prv]

lemma info_permAxisBoard_cyc2 (B : Board A ξ d) (i : H) :
    (info (permAxisBoard B cyc2) false).1 i = (info B false).1 (prv i) ∧
    axial (info (permAxisBoard B cyc2) false).2.1 i = axial (info B false).2.1 (prv i) ∧
    (info (permAxisBoard B cyc2) false).2.2 i = (info B false).2.2 (prv i) := by
  fin_cases i <;>
    simp [info, encode, Mixed.column, axial, permAxisBoard_out, cyc2, nxt, prv]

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

/-- From `ResidualPoint4 B` over an algebraically closed field (`10 ≤ n, 0 < q`), construct a
reindexed board `B'` with `ResidualPoint4 B'` and `Orbit.Root (info B' false)`. -/
theorem exists_orbit_root_board [IsAlgClosed K] (B : Board A ξ d)
    (hn : 10 ≤ n) (hq : 0 < q) (h : ResidualPoint4 B) :
    ∃ B' : Board A ξ d, ResidualPoint4 B' ∧ Orbit.Root (info B' false) := by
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
    rintro ⟨_, t, ht⟩
    obtain ⟨V, _, c, s, hQ, hcne, ho⟩ := reduce_intNet4 (motion4 B hn hq h netCand3)
    exact netCand3_no_scalarJ0 hcne (scalarJ0_descend hQ ⟨t, ht⟩ ho)
  have hnot_rk1 : ¬RankLe1Q B.omegaForm := by
    intro hr1
    obtain ⟨V, _, c, s, _, hcne, ho⟩ := reduce_intNet4 (motion4 B hn hq h netRank1)
    exact netRank1_no_rankLe1Q hcne (rankLe1Q_descend hr1 ho)
  have hiso : IsotropicRoot B.omegaForm :=
    (symbolPair_classification hskew hhid hzne).resolve_right
      (not_or.mpr ⟨hnot_planar, hnot_sl2⟩)
  -- Helper: given a board `B1` with finite root `r` and `¬RankLe1Q B1.omegaForm`, cyclic perm gives `Orbit.Root`
  have finish_finite (B1 : Board A ξ d) (h1 : ResidualPoint4 B1) (r : K)
      (hroot : ∀ i, quadLine (info B1 false) r i = 0)
      (hpair : ∃ i j : H, axial (info B1 false).2.1 i * (info B1 false).2.2 j -
          axial (info B1 false).2.1 j * (info B1 false).2.2 i ≠ 0) :
      ∃ B' : Board A ξ d, ResidualPoint4 B' ∧ Orbit.Root (info B' false) := by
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

/-! ### 4. Root Kernel `K₀(r)`, Wedge Decomposition, and `RankLe2 ∨ (Degenerate ∧ DimKerGe4)` -/

/-- The 3 basis vectors of `K₀(0) ≤ ker(Hidden Ω)` when `A = 0`. -/
def k0Base {K : Type} [Field K] (m : H) : Value K :=
  fun u => if u = (sndCol m, false) then 1 else 0

/-- The 3 basis vectors of `K₀(r) ≤ ker(Hidden Ω)` when `quadLine (extract false Ω) r = 0`. -/
def k0Vec {K : Type} [Field K] (r : K) (m : H) : Value K :=
  actValH 1 r 0 1 (k0Base m)

private lemma k0Base_in_subspace {K : Type} [Field K] (m : H) :
    (∀ i : Quadratic.I, k0Base (K := K) m (i, true) = 0) ∧
    (∀ j : H, k0Base (K := K) m (fstCol j, false) = 0) := by
  refine ⟨fun i => by simp [k0Base], fun j => ?_⟩
  fin_cases m <;> fin_cases j <;> simp [k0Base, fstCol, sndCol]

private lemma action_preserves_k0 {K : Type} [Field K] {Ω : Form K}
    (hA : ∀ i j : H, Ω (fstCol i) (fstCol j) = 0)
    {z : Value K} (ht : ∀ i : Quadratic.I, z (i, true) = 0)
    (hf : ∀ j : H, z (fstCol j, false) = 0) (cut : Cut) :
    (∀ i : Quadratic.I, SymbolPair.action Ω cut z (i, true) = 0) ∧
    (∀ j : H, SymbolPair.action Ω cut z (fstCol j, false) = 0) := by
  have hA01 : Ω 0 2 = 0 := hA 0 1
  have hA02 : Ω 0 4 = 0 := hA 0 2
  have hA12 : Ω 2 4 = 0 := hA 1 2
  have hA10 : Ω 2 0 = 0 := hA 1 0
  have hA20 : Ω 4 0 = 0 := hA 2 0
  have hA21 : Ω 4 2 = 0 := hA 2 1
  have hA00 : Ω 0 0 = 0 := hA 0 0
  have hA11 : Ω 2 2 = 0 := hA 1 1
  have hA22 : Ω 4 4 = 0 := hA 2 2
  have hf0 : z (0, false) = 0 := hf 0
  have hf1 : z (2, false) = 0 := hf 1
  have hf2 : z (4, false) = 0 := hf 2
  constructor
  · intro i
    fin_cases cut <;> fin_cases i <;>
      simp [SymbolPair.action, SymbolPair.term, SymbolPair.twist, Quadratic.left, Quadratic.right,
        ht, hA01, hA02, hA12]
  · intro j
    fin_cases cut <;> fin_cases j <;>
      simp [SymbolPair.action, SymbolPair.term, SymbolPair.twist, Quadratic.left, Quadratic.right,
        fstCol, ht, hf0, hf1, hf2, hA00, hA01, hA02, hA10, hA11, hA12, hA20, hA21, hA22]

private lemma hidden_of_A_zero {K : Type} [Field K] {Ω : Form K}
    (hA : ∀ i j : H, Ω (fstCol i) (fstCol j) = 0)
    {z : Value K} (ht : ∀ i : Quadratic.I, z (i, true) = 0)
    (hf : ∀ j : H, z (fstCol j, false) = 0) : Hidden Ω z := by
  have hiter : ∀ w : List Cut,
      (∀ i : Quadratic.I, iter Ω z w (i, true) = 0) ∧
      (∀ j : H, iter Ω z w (fstCol j, false) = 0) := by
    intro w
    induction w with
    | nil => exact ⟨ht, hf⟩
    | cons a ws ih => exact action_preserves_k0 hA ih.1 ih.2 a
  intro w j
  simp [observe, (hiter w).1, (hiter w).2]

lemma hidden_k0Vec {K : Type} [Field K] [CharZero K] {Ω : Form K} (hs : Quadratic.skew Ω)
    {r : K} (hroot : ∀ i : H, quadLine (extract false Ω) r i = 0) (m : H) :
    Hidden Ω (k0Vec r m) := by
  let Ω' := conjH 1 (-r) 0 1 Ω
  have hQ0 (i : H) : Qmat Ω' i 0 = 0 := by
    rw [Qmat_conjH 1 (-r) 0 1 hs, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [MH, Qmat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hi := hroot i
    simp only [quadLine] at hi
    linear_combination hi
  have hA' (i j : H) : Ω' (fstCol i) (fstCol j) = 0 := by
    have hs' : Quadratic.skew Ω' := conjH_skew 1 (-r) 0 1 hs
    have hd (a : Quadratic.I) : Ω' a a = 0 := by
      have h2 : (2 : K) * Ω' a a = 0 := by linear_combination hs' a a
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    have h0 := hQ0 0; have h1 := hQ0 1; have h2 := hQ0 2
    simp only [Qmat, extract, Mixed.index, Bool.false_eq_true, ↓reduceIte, nxt, prv,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at h0 h1 h2
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact hd _
    · exact h2
    · rw [hs']; simp [h1]
    · rw [hs']; simp [h2]
    · exact hd _
    · exact h0
    · exact h1
    · rw [hs']; simp [h0]
    · exact hd _
  have hhid' : Hidden Ω' (k0Base m) :=
    hidden_of_A_zero hA' (k0Base_in_subspace m).1 (k0Base_in_subspace m).2
  have hhid := hidden_conjH 1 r 0 1 (conjH_skew 1 (-r) 0 1 hs) hhid'
  have hinv : conjH 1 r 0 1 Ω' = Ω := by
    funext a b
    fin_cases a <;> fin_cases b <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Ω', conjH, Hentry, rowOf, colOf,
        fstCol, sndCol, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring)
  rwa [hinv] at hhid

lemma k0Vec_ratio {K : Type} [Field K] (r : K) (m : H) (u : Quadratic.I) :
    k0Vec r m (u, true) = (-r) * k0Vec r m (u, false) := by
  fin_cases m <;> fin_cases u <;>
    simp [k0Vec, actValH, k0Base, rowOf, colOf, fstCol, sndCol]

lemma k0Vec_sndCol {K : Type} [Field K] (r : K) (m j : H) :
    k0Vec r m (sndCol j, false) = if j = m then 1 else 0 := by
  fin_cases m <;> fin_cases j <;>
    simp [k0Vec, actValH, k0Base, rowOf, colOf, fstCol, sndCol]

/-- Wedge decomposition extracted from `torsion/square.lean`: when `f i * f j.1 ∈ localAnn ψ`,
`(ψ D * z j) • Ω` equals `(z_f ∧ c) + (z_t ∧ e')`. -/
lemma rank_obstruction_wedge {n q : ℕ} {K : Type} [Field K]
    {D : Graded.Symb n q} {e : Bool → Graded.Vec n q} {f : Quadratic.I → Graded.Symb n q}
    {ψ : Graded.Symb n q →+* K} {z : Value K}
    (h : generates D e) (_hD : ψ D ≠ 0) (hf : ∀ i, ψ (f i) = 0)
    (hx : Readout ψ f e z) (j : Coord) (ht : ∀ i, f i * f j.1 ∈ localAnn ψ) :
    ∃ c e' : Quadratic.I → K, ∀ i l : Quadratic.I,
      (ψ D * z j) * form (horizontal q) ψ f i l =
        (z (i, false) * c l + z (i, true) * e' l) -
        (z (l, false) * c i + z (l, true) * e' i) := by
  choose s w hs hw using Torsion.get_pair (e := e) ht
  let u := f j.1 • e j.2
  let v (i) := Graded.cross (s i * f i) u - w i
  choose a b hab using fun i => h (v i)
  refine ⟨fun i => ψ (a i) / ψ (s i), fun i => ψ (b i) / ψ (s i), fun i l => ?_⟩
  have he : poisson (horizontal q) (s i * f i) (s l * f l) • traceV f e j =
      (s i * f i) • proj (v l) - (s l * f l) • proj (v i) := by
    have hu := obstruction_pair (hw i) (hw l)
    rw [map_smul (proj (n := n) (q := q)) (f j.1)] at hu
    exact hu
  have hr : Has ψ f e z (D • (poisson (horizontal q) (s i * f i) (s l * f l) • traceV f e j))
      (ψ D * (ψ (poisson (horizontal q) (s i * f i) (s l * f l)) * z j)) :=
    Rep.smul _ (Rep.smul _ (Rep.base j))
  rw [he, smul_sub] at hr
  have hh := hr.eq (read_sub (read_mult (hab l) i (s i)) (read_mult (hab i) l (s l))) hx
  rw [scaled_bracket hf] at hh
  have hi := hs i
  have hl := hs l
  field_simp
  linear_combination hh

/-- Every `ResidualPoint4 B'` (`10 ≤ n, 0 < q`) with `Orbit.Root (info B' false)` satisfies
`RankLe2 B'.omegaForm ∨ (Degenerate B'.omegaForm ∧ DimKerGe4 B'.omegaForm)`. -/
theorem rankLe2_or_dimKerGe4_of_root {n q d : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K} {A : Adapter p ν} (B' : Board A ξ d)
    (hn : 10 ≤ n) (hq : 0 < q) (h : ResidualPoint4 B') (hroot : Orbit.Root (info B' false)) :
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

/-! ### 5. Valuation-Ring Gaussian Elimination Descent of `DimKerGe4` -/

private lemma hidden_finset_sum {K : Type} [Field K] {Ω : Form K} {ι : Type}
    (s : Finset ι) (f : ι → Value K) (hf : ∀ i ∈ s, Hidden Ω (f i)) :
    Hidden Ω (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro w j; simp [iter_zero, observe]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma valuation_echelon {K : Type} [Field K] (V : ValuationSubring K) (m : ℕ)
    (z : Fin m → Value K)
    (hlin : ∀ c : Fin m → K, (∑ k, c k • z k) = 0 → c = 0) :
    ∃ (a : Fin m → Value V),
      (∀ k, ∃ c : Fin m → K, (fun u => (a k u : K)) = ∑ j, c j • z j) ∧
      (∀ cbar : Fin m → ResidueField V,
        (∑ k, cbar k • (residue V ∘ a k)) = 0 → cbar = 0) := by
  induction m with
  | zero =>
    exact ⟨Fin.elim0, fun k => k.elim0, fun cbar _ => funext fun k => k.elim0⟩
  | succ m ih =>
    let flat : Fin (m + 1) × Coord → K := fun x => z x.1 x.2
    have hflat_ne : ∃ x, flat x ≠ 0 := by
      have hz0 : z 0 ≠ 0 := fun h0 => by
        have := hlin (Pi.single 0 1) (by simp [h0])
        have := congrFun this 0
        simp at this
      obtain ⟨u, hu⟩ := Function.ne_iff.mp hz0
      exact ⟨(0, u), hu⟩
    obtain ⟨uV, t, ⟨k0, p⟩, hkp, huV⟩ := normalize V flat hflat_ne
    let pivV : Value V := fun u => uV (k0, u)
    have hpiv_eq (u : Coord) : (pivV u : K) = t * z k0 u := huV (k0, u)
    have hpiv_p : pivV p = 1 := hkp
    have hpiv_pK : (pivV p : K) = 1 := by rw [hpiv_p]; rfl
    -- Eliminate coordinate `p` from the remaining `m` vectors
    let w : Fin m → Value K := fun j =>
      z (k0.succAbove j) - z (k0.succAbove j) p • (fun u => (pivV u : K))
    have hw_p (j : Fin m) : w j p = 0 := by
      simp [w, hpiv_pK]
    have hw_expand (c : Fin m → K) :
        ∑ j : Fin m, c j • w j =
          ∑ i : Fin (m + 1),
            Fin.insertNth (α := fun _ => K) k0 (-(t * ∑ j : Fin m, c j * z (k0.succAbove j) p)) c i • z i := by
      rw [Fin.sum_univ_succAbove _ k0, Fin.insertNth_apply_same]
      simp_rw [Fin.insertNth_apply_succAbove]
      funext u
      simp only [w, Finset.sum_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        hpiv_eq, Finset.mul_sum, mul_sub]
      rw [Finset.sum_sub_distrib, sub_eq_add_neg, add_comm]
      congr 1
      rw [neg_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    have hw_lin : ∀ c : Fin m → K, (∑ j, c j • w j) = 0 → c = 0 := by
      intro c hsum
      rw [hw_expand] at hsum
      have hall := hlin _ hsum
      funext j
      have := congrFun hall (k0.succAbove j)
      simpa [Fin.insertNth_apply_succAbove] using this
    obtain ⟨bV, hb_span, hb_lin⟩ := ih w hw_lin
    refine ⟨Fin.cons pivV bV, ?_, ?_⟩
    · intro k
      refine Fin.cases ?_ ?_ k
      · refine ⟨Pi.single k0 t, funext fun u => ?_⟩
        rw [Finset.sum_apply, Finset.sum_eq_single k0]
        · simp [hpiv_eq, Fin.cons_zero]
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro j
        obtain ⟨cj, hcj⟩ := hb_span j
        refine ⟨Fin.insertNth (α := fun _ => K) k0 (-(t * ∑ l : Fin m, cj l * z (k0.succAbove l) p)) cj, ?_⟩
        rw [← hw_expand, ← hcj]
        rfl
    · intro cbar hsum
      have hc0 : cbar 0 = 0 := by
        have hp := congrFun hsum p
        have hbp (j : Fin m) : residue V (bV j p) = 0 := by
          obtain ⟨cj, hcj⟩ := hb_span j
          have h0 : (bV j p : K) = 0 := by
            have := congrFun hcj p
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hw_p, mul_zero,
              Finset.sum_const_zero] at this
            exact this
          have h0V : bV j p = 0 := Subtype.ext h0
          rw [h0V, map_zero]
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_apply,
          Pi.smul_apply, Pi.zero_apply, Function.comp_apply, smul_eq_mul,
          hpiv_p, map_one, mul_one, hbp, mul_zero, Finset.sum_const_zero, add_zero] at hp
        exact hp
      have hcrest : (fun j : Fin m => cbar j.succ) = 0 := by
        apply hb_lin
        funext u
        have hu := congrFun hsum u
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.add_apply,
          Pi.zero_apply, hc0, zero_smul, zero_add] at hu
        exact hu
      funext k
      refine Fin.cases hc0 (fun j => congrFun hcrest j) k

theorem dimKerGe4_descend {K : Type} [Field K] {V : ValuationSubring K}
    {Ω : Form K} {W : Form (ResidueField V)} {s : K}
    (h : DimKerGe4 Ω) (ho : ∀ i j, Red V ((s • Ω) i j) (W i j)) :
    DimKerGe4 W := by
  obtain ⟨z, hz, hlin⟩ := h
  obtain ⟨a, ha_span, ha_lin⟩ := valuation_echelon V 4 z hlin
  refine ⟨fun k => residue V ∘ a k, fun k => ?_, ha_lin⟩
  obtain ⟨c, hc⟩ := ha_span k
  have hhid_k : Hidden Ω (fun u => (a k u : K)) := by
    rw [hc]
    exact hidden_finset_sum Finset.univ _ fun j _ => (hz j).smul (c j)
  have hscaled : Hidden (s • Ω) (fun u => (a k u : K)) := by
    simpa using hhid_k.scale s 1
  exact hscaled.down ho (fun u => ⟨a k u, rfl, rfl⟩)

/-! ### 6. Main Unconditional Results: `¬ResidualPoint4`, `¬Coisotropic.Persistent 10 56`, `Dilation.Lift 10 56` -/

/-- No `ResidualPoint4 B` can exist at `10 ≤ n, 0 < q` over an algebraically closed field. -/
theorem no_residualPoint4 {n q d : ℕ} {K ν : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [Fintype ν] {p : Pol n q →+* K} {ξ : Fin n → K} {A : Adapter p ν} (B : Board A ξ d)
    (hn : 10 ≤ n) (hq : 0 < q) (h : ResidualPoint4 B) : False := by
  obtain ⟨B', h', hroot⟩ := exists_orbit_root_board B hn hq h
  rcases rankLe2_or_dimKerGe4_of_root B' hn hq h' hroot with hrk2 | ⟨hdeg, hd4⟩
  · obtain ⟨V, _, c, s, _, hcne, ho⟩ := reduce_intNet4 (motion4 B' hn hq h' netRank2)
    exact netRank2_no_rankLe2 hcne (rankLe2_descend hrk2 ho)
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

/-- **Unconditional Persistent Exclusion at `10 → 56`**: `¬Coisotropic.Persistent 10 56`. -/
theorem no_persistent_ten_fifty_six : ¬Coisotropic.Persistent 10 56 := by
  rintro ⟨E, hE, _, r, z, μ, hμ, N, hs, hm, hI, ⟨j, hj⟩, hz, _, _, _, _, hl, _⟩
  let L := AlgebraicClosure E
  let a := algebraMap E L
  let w := a.comp r
  let y := a ∘ z
  have he : RingHom.ker w = RingHom.ker r := RingHom.ker_comp_of_injective r a.injective
  have hy : y j = 1 := by rw [show y j = a (z j) from rfl, hj, map_one]
  have hne : y ≠ 0 := fun h => one_ne_zero (α := L) (hy.symm.trans (congrFun h j))
  have ha : mobile (RingHom.ker w) := he.symm ▸ hm
  have hb : ∀ F ∈ Graded.ann 10 56, eval₂Hom w y F = 0 := by
    intro F hF
    have hu := congrArg a (show eval₂Hom r z F = 0 from hl hF)
    rw [MvPolynomial.map_eval₂Hom, map_zero] at hu
    exact hu
  have hf : Slice.Freedom w y (10 - 1) := SymbolPair.free ha hy
  have hg : Slice.Freedom w y := Many.expand hf (by omega)
  obtain ⟨ν, hν, ⟨A⟩⟩ := adapt w (Adapter.rank hg.no_tests (by decide : 2 * 10 ≤ 56))
  obtain ⟨u, v, t, hp⟩ := A.pairs_of (by decide : slots 10 < 56) hne (Graded.slow ha hb) (fun s => by
    apply hb
    rw [A.sub]
    exact Graded.minor_mem _ _ (A.normal_c s))
  have hc := hp.either.resolve_right (fun ht =>
    hp.fixed_simple hne ht (hg.fixed A) ((by decide : slots 10 < 56).trans_le A.count))
  have hr : Room A.mat y u v t 4 :=
    room4_of_ten_fifty_six hp hc hne (hg.fixed A)
  obtain ⟨d, _, ⟨B⟩⟩ := hr.board (by omega)
  have ht : ResidualPoint4 B :=
    ⟨he.symm ▸ hs, ha, ⟨j, hy⟩, fun _ => hb _, hf, Many.change_basis B hr⟩
  exact no_residualPoint4 B (by omega) (by decide) ht

/-- **Unconditional Flat-Multiplier Lift at `10 → 56`**: `Dilation.Lift 10 56`. -/
theorem dilation_lift_ten_fifty_six : Dilation.Lift 10 56 := by
  by_contra h
  exact no_persistent_ten_fifty_six
    ((Dilation.persistent_iff (by decide) (by decide) (by decide)).mpr h)

end Gromov.CurvedNonlinear.PersistentTenFiftySix
end
