module

public import gromov.curved_nonlinear.eleven.prescribe5
public import gromov.curved_nonlinear.persist_10_56
public import gromov.curved_nonlinear.moving_m2_r3

@[expose] public section

/-! # Loss-5 Persistence Exclusions (`RankLe2`, `ScalarSL2Orbit`) & Concrete Rational Obstruction Witnesses

Establishes the complete persistence and concrete-obstruction picture at `11 → 67` (`loss = 5`):

1. **Five-parameter integer nets & valuation specialization (`IntNet5`, `CanMove5`, `motion5`, `reduce_intNet5`)**:
   Every `ResidualPoint5 B` at `11 ≤ n, 0 < q` yields 5-parameter bracket steering (`extra = 4`)
   along every `IntNet5` and descends along a characteristic-zero valuation subring `V`.
2. **Unconditional exclusion of codimension `≥ 5` strata on `ResidualPoint5`**:
   - `no_rankLe2_residual5 : TargetNoRankLe2Residual5` (elementary 5-parameter Pfaffian net
     `netRank2_5`, zero `decide`, closed by `linear_combination`);
   - `no_scalarSL2_residual5 : TargetNoScalarSL2Residual5`: `ScalarSL2Orbit` implies the
     Zariski-closure equations `ScalarSL2Closure` (`ScalarJ0 ∧ Prop(S, adj(Q)ᵀ J₀ adj(Q))`),
     which exclude the codimension-4 `Planar4` component and descend along every valuation subring;
     our symmetric tridiagonal `IntNet5` `netQ7_17` (`Q = 2!![a,d,0; e,b,d; 0,e,c]`,
     `S = 2!![a,d,0; d,b,e; 0,e,c]`) avoids `ScalarSL2Closure` over every characteristic-zero field
     via exact 2-variable elimination and a degree-15 univariate Bézout certificate.
3. **Three concrete rational obstruction witnesses**:
   - `compatible_jet_planar4 : TargetCompatibleJetPlanar4`: sparse 2-entry rational form
     `Ω(2,4)=1, Ω(5,1)=1` in codimension-4 `Planar4` satisfying `skew`, `Planar4`, `Degenerate`,
     `DimKerGe4`, `SymbolPair.Hidden Ω z` (`z ≠ 0`), and `TorsionWedgeCompat Ω z`;
   - `compatible_jet_B4c : TargetCompatibleJetB4c`: sparse 2-entry rational form
     `Ω(0,3)=1, Ω(2,5)=1` in codimension-4 `Branch P` (`IsotropicRoot`, `A = 0, B₄c`) satisfying
     `skew`, `IsotropicRoot`, `Degenerate`, `DimKerGe4`, `SymbolPair.Hidden Ω z` (`z ≠ 0`), and
     `TorsionWedgeCompat Ω z`;
   - `moving_15dim_obstruction_I3 : TargetMoving15DimObstructionI3`: explicit rational triple
     `(I₃, E₀₁, (+E₀₁, I₃))` defeating the 15-dimensional `Hidden4 ∧ R3Symm` test at symmetric
     rank 3 (explaining why `Hidden21L` is needed at `11 → 67`). -/

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Eleven

open Gromov.Curved.Conormal
open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets MvPolynomial
open Many Mixed Coupled SymbolPair Torsion IsLocalRing
open Pencil (raw reads brackets atSymbol_field samples Red pole red_scale)
open Gromov.CurvedNonlinear.TenFiftySix (PolyZ pAddT pMulT pSubT pEval pEval_addT pEval_mulT pEval_subT)
open Gromov.CurvedNonlinear.SymbolPairClass
open Gromov.CurvedNonlinear.BranchPCert
open Gromov.CurvedNonlinear.PersistentTenFiftySix (RankLe2 ScalarJ0 formInt formInt_skew
  blockInt blockInt_skew qmatInt smat2Int)
open Gromov.CurvedNonlinear.MovingM2R3 (det3 adj3 matMul3 matT3 mul_adj3 adj3_mul R3Symm R3Ex)
open Gromov.CurvedNonlinear.Next42 (Hidden4)

/-! ### 1. Five-Parameter Integer Nets & Valuation Specialization (`loss = 5`) -/

section Net5

/-- A linearly independent 5-parameter skew-symmetric `6 × 6` net with explicit rational dual
coordinate functionals. -/
structure IntNet5 where
  M : Fin 5 → Quadratic.I → Quadratic.I → Int
  skew : ∀ k i j, M k j i = -M k i j
  dual : Fin 5 → Quadratic.I → Quadratic.I → ℚ
  ortho : ∀ k l : Fin 5,
    ∑ i : Quadratic.I, ∑ j : Quadratic.I, dual k i j * (M l i j : ℚ) =
      if k = l then 1 else 0

namespace IntNet5

def eval {K : Type} [Field K] (N : IntNet5) (c : Fin 5 → K) : Form K :=
  fun i j => ∑ k : Fin 5, (N.M k i j : K) * c k

lemma eval_skew {K : Type} [Field K] (N : IntNet5) (c : Fin 5 → K) :
    Quadratic.skew (N.eval c) := by
  intro i j
  simp only [eval, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [N.skew k j i, Int.cast_neg, neg_mul]

lemma eval_scale {K : Type} [Field K] (N : IntNet5) (s : K) (c : Fin 5 → K) :
    s • N.eval c = N.eval (s • c) := by
  funext i j
  simp only [eval, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma eval_add {K : Type} [Field K] (N : IntNet5) (c : Fin 5 → K) :
    c 0 • N.eval (Pi.single 0 1) + c 1 • N.eval (Pi.single 1 1) +
    c 2 • N.eval (Pi.single 2 1) + c 3 • N.eval (Pi.single 3 1) +
    c 4 • N.eval (Pi.single 4 1) = N.eval c := by
  funext i j
  simp only [eval, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_five,
    Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
    add_zero, zero_add]
  ring

def coord {K : Type} [Field K] (N : IntNet5) (Ω : Form K) (k : Fin 5) : K :=
  ∑ i : Quadratic.I, ∑ j : Quadratic.I, (N.dual k i j : K) * Ω i j

lemma coord_eval {K : Type} [Field K] [CharZero K] (N : IntNet5) (c : Fin 5 → K) (k : Fin 5) :
    N.coord (N.eval c) k = c k := by
  simp only [coord, eval, Finset.mul_sum]
  calc ∑ i : Quadratic.I, ∑ j : Quadratic.I, ∑ l : Fin 5,
          (N.dual k i j : K) * ((N.M l i j : K) * c l)
      = ∑ i : Quadratic.I, ∑ l : Fin 5, ∑ j : Quadratic.I,
          (N.dual k i j : K) * ((N.M l i j : K) * c l) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ l : Fin 5, ∑ i : Quadratic.I, ∑ j : Quadratic.I,
          (N.dual k i j : K) * ((N.M l i j : K) * c l) := Finset.sum_comm
    _ = ∑ l : Fin 5, (∑ i : Quadratic.I, ∑ j : Quadratic.I,
          (N.dual k i j : K) * (N.M l i j : K)) * c l := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ l : Fin 5, ((if k = l then (1 : ℚ) else 0 : ℚ) : K) * c l := by
        refine Finset.sum_congr rfl fun l _ => ?_
        have hq := congrArg (Rat.cast (K := K)) (N.ortho k l)
        simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] at hq
        rw [hq]
    _ = c k := by
        fin_cases k <;> simp [Fin.sum_univ_five]

lemma rat_cast_eq_algebraMap {K : Type} [Field K] [CharZero K] (q : ℚ) :
    (q : K) = algebraMap ℚ K q :=
  DFunLike.congr_fun (RingHom.ext_rat (Rat.castHom K) (algebraMap ℚ K)) q

lemma deriv_coord {K : Type} [Field K] [CharZero K] (N : IntNet5) {Ω : Form K}
    {δ : Derivation ℚ K K} {v : Fin 5 → K}
    (hδ : ∀ i j, δ (Ω i j) = N.eval v i j) (k : Fin 5) :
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
    (hQ : ∀ u : ℚ, algebraMap ℚ K u ∈ V) (N : IntNet5)
    {c : Fin 5 → K} {cbar : Fin 5 → ResidueField V}
    (hc : ∀ k, Red V (c k) (cbar k)) (i j : Quadratic.I) :
    Red V (N.eval c i j) (N.eval cbar i j) := by
  simp only [eval, Fin.sum_univ_five]
  exact (((((red_int hQ _).mul (hc 0)).add ((red_int hQ _).mul (hc 1))).add
    ((red_int hQ _).mul (hc 2))).add ((red_int hQ _).mul (hc 3))).add
    ((red_int hQ _).mul (hc 4))

end IntNet5

private lemma five_comb {n : ℕ} {K E : Type} [Field K] [AddCommGroup E] [Module K E]
    (O : E →ₗ[K] (Fin n → K)) (ho : finrank K (range O) ≤ 4) (a b c d e : E) :
    ∃ x0 x1 x2 x3 x4 : K, (x0 ≠ 0 ∨ x1 ≠ 0 ∨ x2 ≠ 0 ∨ x3 ≠ 0 ∨ x4 ≠ 0) ∧
      O (x0 • a + x1 • b + x2 • c + x3 • d + x4 • e) = 0 := by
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

/-- Five-parameter velocity condition on a skew `6 × 6` form `Ω` along `N : IntNet5`. -/
def CanMove5 {K : Type} [Field K] [CharZero K] (Ω : Form K) (N : IntNet5) : Prop :=
  ∃ (δ : Derivation ℚ K K) (v : Fin 5 → K), v ≠ 0 ∧ ∀ i j, δ (Ω i j) = N.eval v i j

/-- Every `ResidualPoint5 B` at `11 ≤ n, 0 < q` satisfies `CanMove5 B.omegaForm N` for EVERY
`IntNet5`. -/
theorem motion5 {n q d : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K} {A : Adapter p ν} (B : Board A ξ d)
    (hn : 11 ≤ n) (hq : 0 < q) (h : ResidualPoint5 B) (N : IntNet5) :
    CanMove5 B.omegaForm N := by
  classical
  obtain ⟨u0, hu0, hu0'⟩ := steer5 B h.room hn (N.eval_skew (Pi.single 0 1))
  obtain ⟨u1, hu1, hu1'⟩ := steer5 B h.room hn (N.eval_skew (Pi.single 1 1))
  obtain ⟨u2, hu2, hu2'⟩ := steer5 B h.room hn (N.eval_skew (Pi.single 2 1))
  obtain ⟨u3, hu3, hu3'⟩ := steer5 B h.room hn (N.eval_skew (Pi.single 3 1))
  obtain ⟨u4, hu4, hu4'⟩ := steer5 B h.room hn (N.eval_skew (Pi.single 4 1))
  have hc : n - 1 ≤ 2 * finrank K ((ν → K) ⧸ imageS A.mat ξ) + 4 := by
    have := h.room.sizes.1
    omega
  obtain ⟨O, ho, hs⟩ := h.room.control_budget hq hc h.budget
    (fun f : ↥(samples (brackets B)) => f.val)
  obtain ⟨x0, x1, x2, x3, x4, hnz, hm⟩ :=
    five_comb O ho ⟨u0, hu0⟩ ⟨u1, hu1⟩ ⟨u2, hu2⟩ ⟨u3, hu3⟩ ⟨u4, hu4⟩
  obtain ⟨δ, hi, hδ⟩ := hs _ hm
  let a := x0 • u0 + x1 • u1 + x2 • u2 + x3 • u3 + x4 • u4
  let v : Fin 5 → K := ![x0, x1, x2, x3, x4]
  have hvne : v ≠ 0 := by
    intro h0
    have h00 : x0 = 0 := congrFun h0 0
    have h01 : x1 = 0 := congrFun h0 1
    have h02 : x2 = 0 := congrFun h0 2
    have h03 : x3 = 0 := congrFun h0 3
    have h04 : x4 = 0 := congrFun h0 4
    simp [h00, h01, h02, h03, h04] at hnz
  have he : reads B a = N.eval v := by
    simp only [a, map_add, map_smul, hu0', hu1', hu2', hu3', hu4']
    simpa [v] using N.eval_add v
  refine ⟨δ, v, hvne, fun i j => ?_⟩
  rw [← he]
  exact atSymbol_field (F := brackets B) (v := a) δ hi (fun f hm => hδ ⟨f, hm⟩) i j

/-- Valuation specialization along any `IntNet5`: if `CanMove5 Ω N`, there exists a valuation
subring `V` with `CharZero (ResidueField V)`, nonzero `c : Fin 5 → ResidueField V`, and `s : K`
such that `s • Ω` reduces entrywise to `N.eval c`. -/
theorem reduce_intNet5 {K : Type} [Field K] [CharZero K] {Ω : Form K} {N : IntNet5}
    (hd : CanMove5 Ω N) :
    ∃ (V : ValuationSubring K) (_ : CharZero (ResidueField V))
      (c : Fin 5 → ResidueField V) (s : K),
      (∀ u : ℚ, algebraMap ℚ K u ∈ V) ∧ c ≠ 0 ∧ ∀ i j, Red V ((s • Ω) i j) (N.eval c i j) := by
  obtain ⟨δ, v, hvne, hδ⟩ := hd
  let U : Fin 5 → K := fun k => N.coord Ω k
  have hδU (k : Fin 5) : δ (U k) = v k := N.deriv_coord hδ k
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
  have ha (l : Fin 5) : Red V (s * U l) (ρ (u l)) := ⟨_, hu l, rfl⟩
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
      rw [← IntNet5.rat_cast_eq_algebraMap, Rat.cast_intCast] at h1
      exact h1
    simp only [rem, IntNet5.eval, map_sub, map_sum, Derivation.leibniz, smul_eq_mul,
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

end Net5

/-! ### 2. Unconditional Exclusion of `RankLe2` on `ResidualPoint5` -/

section RankLe2Five

private lemma rankLe2_descend5 {K : Type} [Field K] [CharZero K] {V : ValuationSubring K}
    {Ω : Form K} {W : Form (ResidueField V)} {s : K}
    (h : RankLe2 Ω) (ho : ∀ i j, Red V ((s • Ω) i j) (W i j)) :
    RankLe2 W := by
  intro i j k l
  have hr := (((ho i j).mul (ho k l)).sub ((ho i k).mul (ho j l))).add ((ho i l).mul (ho j k))
  apply hr.zero
  have := h i j k l
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination s ^ 2 * this

def netRank2_5M (k : Fin 5) : Quadratic.I → Quadratic.I → Int :=
  match k with
  | 0 => blockInt !![0, 1, 0; -1, 0, 0; 0, 0, 0]
  | 1 => blockInt !![0, 0, 1; 0, 0, 0; -1, 0, 0]
  | 2 => blockInt !![0, 0, 0; 0, 0, 1; 0, -1, 0]
  | 3 => blockInt !![1, 0, 0; 0, 1, 0; 0, 0, 1]
  | 4 => formInt ![1, -1, 1] ![0, 0, 0] ![0, 0, 1] (fun _ _ => 0)

def netRank2_5Dual (k : Fin 5) (i j : Quadratic.I) : ℚ :=
  match k with
  | 0 => if (i, j) = (0, 3) then 1 else 0
  | 1 => if (i, j) = (0, 5) then 1 else 0
  | 2 => if (i, j) = (2, 5) then 1 else 0
  | 3 => if (i, j) = (0, 1) then 1 else 0
  | 4 => if (i, j) = (0, 2) then 1 else 0

def netRank2_5 : IntNet5 where
  M := netRank2_5M
  skew := fun k i j => by
    fin_cases k
    · exact blockInt_skew _ i j
    · exact blockInt_skew _ i j
    · exact blockInt_skew _ i j
    · exact blockInt_skew _ i j
    · dsimp [netRank2_5M]; exact formInt_skew _ _ _ _ i j
  dual := netRank2_5Dual
  ortho := fun k l => by
    fin_cases k <;> fin_cases l <;>
      simp [netRank2_5M, netRank2_5Dual, blockInt, formInt, PersistentTenFiftySix.skewIntFn,
        rowOf, colOf, Fin.sum_univ_six]

lemma netRank2_5_no_rankLe2 {K : Type} [Field K] [CharZero K] {c : Fin 5 → K}
    (hne : c ≠ 0) : ¬RankLe2 (netRank2_5.eval c) := by
  intro h
  have p0135 := h 0 1 3 5
  have p1235 := h 1 2 3 5
  have p1345 := h 1 3 4 5
  have p0124 := h 0 1 2 4
  have p0123 := h 0 1 2 3
  have p0145 := h 0 1 4 5
  have p2345 := h 2 3 4 5
  have p0235 := h 0 2 3 5
  have p1234 := h 1 2 3 4
  simp only [IntNet5.eval, netRank2_5, netRank2_5M, blockInt, formInt,
    PersistentTenFiftySix.skewIntFn, rowOf, colOf, Fin.sum_univ_five, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Int.cast_zero, Int.cast_one, Int.cast_neg,
    zero_mul, one_mul, add_zero, zero_add] at p0135 p1235 p1345 p0124 p0123 p0145 p2345 p0235 p1234
  have he : c 4 = 0 := by
    by_contra he_ne
    have hb : c 1 = 0 := (mul_eq_zero.mp (by linear_combination p0135 : c 1 * c 4 = 0)).resolve_right he_ne
    have hc : c 2 = 0 := (mul_eq_zero.mp (by linear_combination -p1235 : c 2 * c 4 = 0)).resolve_right he_ne
    have hd : c 3 = 0 := (mul_eq_zero.mp (by linear_combination p1345 : c 3 * c 4 = 0)).resolve_right he_ne
    have ha : c 0 = 0 := by
      have : c 0 * c 4 = 0 := by rw [hb, hd] at p0124; linear_combination p0124
      exact (mul_eq_zero.mp this).resolve_right he_ne
    rw [ha, hd] at p0123
    exact he_ne (sq_eq_zero_iff.mp (by linear_combination -p0123 : c 4 ^ 2 = 0))
  rw [he] at p0123 p0145 p2345 p0235 p1234
  have hbd : c 1 * c 3 = 0 := by
    have h2 : (2 : K) * (c 1 * c 3) = 0 := by linear_combination p0235 + p1234
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hd : c 3 = 0 := by
    rcases mul_eq_zero.mp hbd with hb | hd
    · exact sq_eq_zero_iff.mp (by rw [hb] at p0145; linear_combination p0145 : c 3 ^ 2 = 0)
    · exact hd
  have ha : c 0 = 0 :=
    sq_eq_zero_iff.mp (by rw [hd] at p0123; linear_combination p0123 : c 0 ^ 2 = 0)
  have hb : c 1 = 0 :=
    sq_eq_zero_iff.mp (by rw [hd] at p0145; linear_combination p0145 : c 1 ^ 2 = 0)
  have hc : c 2 = 0 :=
    sq_eq_zero_iff.mp (by rw [hd] at p2345; linear_combination p2345 : c 2 ^ 2 = 0)
  exact hne (funext fun k => by fin_cases k <;> simp [ha, hb, hc, hd, he])

/-- **Codimension-6 `RankLe2` is unconditionally excluded on every `ResidualPoint5` (`11 ≤ n`)**. -/
theorem no_rankLe2_residual5 : TargetNoRankLe2Residual5 := by
  intro n q d K ν _ _ _ _ p ξ A B hn hq h hrank
  obtain ⟨V, _, c, s, _, hcne, ho⟩ := reduce_intNet5 (motion5 B hn hq h netRank2_5)
  exact netRank2_5_no_rankLe2 hcne (rankLe2_descend5 hrank ho)

end RankLe2Five

/-! ### 3. Unconditional Exclusion of `ScalarSL2Orbit` on `ResidualPoint5` -/

section ScalarSL2Five

/-- Adjugate Gram matrix `A(Ω) = adj(Q(Ω))ᵀ * J₀ * adj(Q(Ω))` cutting out the Zariski closure
of `ScalarSL2Orbit` together with `ScalarJ0` (excluding the codimension-4 `Planar4` locus). -/
def adjQ_J0 {K : Type} [Field K] (Ω : Form K) : Block K :=
  let aQ : Block K := adj3 (fun i j => Qmat Ω i j)
  matMul3 (matMul3 (matT3 aQ) (fun i j => J0 i j)) aQ

/-- Zariski-closed superset of `ScalarSL2Orbit`: `ScalarJ0 Ω` together with proportionality of
`Smat Ω` and `adjQ_J0 Ω`. -/
def ScalarSL2Closure {K : Type} [Field K] (Ω : Form K) : Prop :=
  ScalarJ0 Ω ∧ ∀ i j k l : H, Smat Ω i j * adjQ_J0 Ω k l = Smat Ω k l * adjQ_J0 Ω i j

lemma scalarSL2Closure_of_orbit {K : Type} [Field K] {Ω : Form K}
    (h : ScalarSL2Orbit Ω) : ScalarSL2Closure Ω := by
  obtain ⟨hdet, t, ht⟩ := h
  refine ⟨⟨t, ht⟩, ?_⟩
  let Q : Block K := fun i j => Qmat Ω i j
  let aQ : Block K := adj3 Q
  have hdet_ne : det3 Q ≠ 0 := by
    have hdet_eq : (Qmat Ω).det = det3 Q := by
      simp only [Matrix.det_fin_three, det3, Q]; ring
    rwa [hdet_eq] at hdet
  have hrel (i j : H) : (det3 Q) ^ 2 * Smat Ω i j = t * adjQ_J0 Ω i j := by
    have hht (a b : H) :
        ∑ c : H, ∑ d : H, Q c a * Smat Ω c d * Q d b = t * J0 a b := by
      have h1 := congrFun (congrFun ht a) b
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
        Fin.sum_univ_three, Q] at h1 ⊢
      linear_combination h1
    have hRHS : t * adjQ_J0 Ω i j =
        ∑ a : H, ∑ b : H, aQ a i * (t * J0 a b) * aQ b j := by
      simp only [adjQ_J0, aQ, Q, matMul3, matT3, Fin.sum_univ_three]; ring
    rw [hRHS]
    simp_rw [← hht]
    have hswap :
        ∑ a : H, ∑ b : H, aQ a i * (∑ c : H, ∑ d : H, Q c a * Smat Ω c d * Q d b) * aQ b j =
        ∑ c : H, ∑ d : H, (matMul3 Q (adj3 Q) c i) * Smat Ω c d * (matMul3 Q (adj3 Q) d j) := by
      simp only [aQ, matMul3, Fin.sum_univ_three]; ring
    rw [hswap]
    have hm (r c : H) : matMul3 Q (adj3 Q) r c = if r = c then det3 Q else 0 := mul_adj3 Q r c
    simp_rw [hm]
    simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  intro i j k l
  apply mul_left_cancel₀ (pow_ne_zero 2 hdet_ne)
  have h1 := hrel i j
  have h2 := hrel k l
  linear_combination adjQ_J0 Ω k l * h1 - adjQ_J0 Ω i j * h2

private lemma red_Qmat5 {K : Type} [Field K] [CharZero K] {V : ValuationSubring K}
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

private lemma red_Smat5 {K : Type} [Field K] [CharZero K] {V : ValuationSubring K}
    [CharZero (ResidueField V)]
    (hQ : ∀ u : ℚ, algebraMap ℚ K u ∈ V)
    {Ω : Form K} {W : Form (ResidueField V)} {s : K}
    (ho : ∀ i j, Red V ((s • Ω) i j) (W i j)) (i j : H) :
    Red V (s * Smat Ω i j) (Smat W i j) := by
  have hhalf : Red V ((1 / 2 : K)) ((1 / 2 : ResidueField V)) := by
    have hmem : ((1 / 2 : ℚ) : K) ∈ V := by
      have h1 := hQ (1 / 2 : ℚ)
      rw [← IntNet5.rat_cast_eq_algebraMap] at h1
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

private lemma red_adjQ5 {K : Type} [Field K] [CharZero K] {V : ValuationSubring K}
    {Ω : Form K} {W : Form (ResidueField V)} {s : K}
    (ho : ∀ i j, Red V ((s • Ω) i j) (W i j)) (i j : H) :
    Red V (s ^ 2 * adj3 (fun a b => Qmat Ω a b) i j) (adj3 (fun a b => Qmat W a b) i j) := by
  have h1 := ((red_Qmat5 ho (nxt j) (nxt i)).mul (red_Qmat5 ho (prv j) (prv i))).sub
    ((red_Qmat5 ho (nxt j) (prv i)).mul (red_Qmat5 ho (prv j) (nxt i)))
  have heq : s * Qmat Ω (nxt j) (nxt i) * (s * Qmat Ω (prv j) (prv i)) -
      s * Qmat Ω (nxt j) (prv i) * (s * Qmat Ω (prv j) (nxt i)) =
      s ^ 2 * adj3 (fun a b => Qmat Ω a b) i j := by
    simp only [adj3, matT3, MovingM2R3.cof3]; ring
  rwa [heq] at h1

private lemma red_adjQ_J0_5 {K : Type} [Field K] [CharZero K] {V : ValuationSubring K}
    (hQ : ∀ u : ℚ, algebraMap ℚ K u ∈ V)
    {Ω : Form K} {W : Form (ResidueField V)} {s : K}
    (ho : ∀ i j, Red V ((s • Ω) i j) (W i j)) (i j : H) :
    Red V (s ^ 4 * adjQ_J0 Ω i j) (adjQ_J0 W i j) := by
  have hJ (a b : H) : Red V (J0 a b : K) (J0 a b : ResidueField V) := by
    fin_cases a <;> fin_cases b <;> simp [J0]
    all_goals
      first
      | exact ⟨0, rfl, map_zero _⟩
      | exact ⟨1, rfl, map_one _⟩
      | exact (by simpa using IntNet5.red_int hQ (-2))
  have hinner (b : H) :
      Red V ((s ^ 2 * adj3 (fun r c => Qmat Ω r c) 0 i * J0 0 b +
          s ^ 2 * adj3 (fun r c => Qmat Ω r c) 1 i * J0 1 b +
          s ^ 2 * adj3 (fun r c => Qmat Ω r c) 2 i * J0 2 b) *
          (s ^ 2 * adj3 (fun r c => Qmat Ω r c) b j))
        ((adj3 (fun r c => Qmat W r c) 0 i * J0 0 b +
          adj3 (fun r c => Qmat W r c) 1 i * J0 1 b +
          adj3 (fun r c => Qmat W r c) 2 i * J0 2 b) *
          adj3 (fun r c => Qmat W r c) b j) :=
    ((((red_adjQ5 ho 0 i).mul (hJ 0 b)).add ((red_adjQ5 ho 1 i).mul (hJ 1 b))).add
      ((red_adjQ5 ho 2 i).mul (hJ 2 b))).mul (red_adjQ5 ho b j)
  have htot := ((hinner 0).add (hinner 1)).add (hinner 2)
  have hL :
      (s ^ 2 * adj3 (fun r c => Qmat Ω r c) 0 i * J0 0 0 +
          s ^ 2 * adj3 (fun r c => Qmat Ω r c) 1 i * J0 1 0 +
          s ^ 2 * adj3 (fun r c => Qmat Ω r c) 2 i * J0 2 0) *
          (s ^ 2 * adj3 (fun r c => Qmat Ω r c) 0 j) +
      (s ^ 2 * adj3 (fun r c => Qmat Ω r c) 0 i * J0 0 1 +
          s ^ 2 * adj3 (fun r c => Qmat Ω r c) 1 i * J0 1 1 +
          s ^ 2 * adj3 (fun r c => Qmat Ω r c) 2 i * J0 2 1) *
          (s ^ 2 * adj3 (fun r c => Qmat Ω r c) 1 j) +
      (s ^ 2 * adj3 (fun r c => Qmat Ω r c) 0 i * J0 0 2 +
          s ^ 2 * adj3 (fun r c => Qmat Ω r c) 1 i * J0 1 2 +
          s ^ 2 * adj3 (fun r c => Qmat Ω r c) 2 i * J0 2 2) *
          (s ^ 2 * adj3 (fun r c => Qmat Ω r c) 2 j) =
      s ^ 4 * adjQ_J0 Ω i j := by
    simp only [adjQ_J0, matMul3, matT3, Fin.sum_univ_three]; ring
  have hR :
      (adj3 (fun r c => Qmat W r c) 0 i * J0 0 0 +
          adj3 (fun r c => Qmat W r c) 1 i * J0 1 0 +
          adj3 (fun r c => Qmat W r c) 2 i * J0 2 0) *
          adj3 (fun r c => Qmat W r c) 0 j +
      (adj3 (fun r c => Qmat W r c) 0 i * J0 0 1 +
          adj3 (fun r c => Qmat W r c) 1 i * J0 1 1 +
          adj3 (fun r c => Qmat W r c) 2 i * J0 2 1) *
          adj3 (fun r c => Qmat W r c) 1 j +
      (adj3 (fun r c => Qmat W r c) 0 i * J0 0 2 +
          adj3 (fun r c => Qmat W r c) 1 i * J0 1 2 +
          adj3 (fun r c => Qmat W r c) 2 i * J0 2 2) *
          adj3 (fun r c => Qmat W r c) 2 j =
      adjQ_J0 W i j := by
    simp only [adjQ_J0, matMul3, matT3, Fin.sum_univ_three]
  rwa [hL, hR] at htot

private lemma scalarSL2Closure_descend {K : Type} [Field K] [CharZero K] {V : ValuationSubring K}
    [CharZero (ResidueField V)]
    (hQ : ∀ u : ℚ, algebraMap ℚ K u ∈ V)
    {Ω : Form K} {W : Form (ResidueField V)} {s : K}
    (h : ScalarSL2Closure Ω) (ho : ∀ i j, Red V ((s • Ω) i j) (W i j)) :
    ScalarSL2Closure W := by
  refine ⟨?_, ?_⟩
  · -- Descend `ScalarJ0`
    obtain ⟨t, ht⟩ := h.1
    let M : Matrix H H K := (Qmat (s • Ω))ᵀ * Smat (s • Ω) * Qmat (s • Ω)
    let Mbar : Matrix H H (ResidueField V) := (Qmat W)ᵀ * Smat W * Qmat W
    have hQeq (i j : H) : Qmat (s • Ω) i j = s * Qmat Ω i j := by rw [Qmat_smul]; rfl
    have hSeq (i j : H) : Smat (s • Ω) i j = s * Smat Ω i j := by rw [Smat_smul]; rfl
    have hMred (i j : H) : Red V (M i j) (Mbar i j) := by
      simp only [M, Mbar, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, hQeq, hSeq]
      have hinner (b : H) : Red V
          ((s * Qmat Ω 0 i * (s * Smat Ω 0 b) + s * Qmat Ω 1 i * (s * Smat Ω 1 b) +
            s * Qmat Ω 2 i * (s * Smat Ω 2 b)) * (s * Qmat Ω b j))
          ((Qmat W 0 i * Smat W 0 b + Qmat W 1 i * Smat W 1 b +
            Qmat W 2 i * Smat W 2 b) * Qmat W b j) :=
        ((((red_Qmat5 ho 0 i).mul (red_Smat5 hQ ho 0 b)).add
          ((red_Qmat5 ho 1 i).mul (red_Smat5 hQ ho 1 b))).add
          ((red_Qmat5 ho 2 i).mul (red_Smat5 hQ ho 2 b))).mul (red_Qmat5 ho b j)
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
            | exact (by simpa using IntNet5.red_int hQ (-2))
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
  · -- Descend proportionality `Smat W i j * adjQ_J0 W k l = Smat W k l * adjQ_J0 W i j`
    intro i j k l
    have hr := ((red_Smat5 hQ ho i j).mul (red_adjQ_J0_5 hQ ho k l)).sub
      ((red_Smat5 hQ ho k l).mul (red_adjQ_J0_5 hQ ho i j))
    apply sub_eq_zero.mp
    apply hr.zero
    have := h.2 i j k l
    linear_combination s ^ 5 * this

private lemma Qmat_intNet5 {K : Type} [Field K] (N : IntNet5) (c : Fin 5 → K) (i j : H) :
    Qmat (N.eval c) i j =
      (qmatInt (N.M 0) i j : K) * c 0 + (qmatInt (N.M 1) i j : K) * c 1 +
      (qmatInt (N.M 2) i j : K) * c 2 + (qmatInt (N.M 3) i j : K) * c 3 +
      (qmatInt (N.M 4) i j : K) * c 4 := by
  fin_cases j
  · simp only [Qmat, extract, Mixed.index, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      qmatInt, IntNet5.eval, Fin.sum_univ_five]
  · simp only [Qmat, extract, Mixed.index, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      axial, qmatInt, IntNet5.eval, Fin.sum_univ_five, Int.cast_sub]
    ring
  · simp only [Qmat, extract, Mixed.index, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      qmatInt, IntNet5.eval, Fin.sum_univ_five]

private lemma Smat_intNet5 {K : Type} [Field K] [CharZero K] (N : IntNet5) (c : Fin 5 → K) (i j : H) :
    2 * Smat (N.eval c) i j =
      (smat2Int (N.M 0) i j : K) * c 0 + (smat2Int (N.M 1) i j : K) * c 1 +
      (smat2Int (N.M 2) i j : K) * c 2 + (smat2Int (N.M 3) i j : K) * c 3 +
      (smat2Int (N.M 4) i j : K) * c 4 := by
  simp only [Smat, extract, Mixed.index, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
    smat2Int, IntNet5.eval, Fin.sum_univ_five, Int.cast_add]
  ring

/-- Symmetric tridiagonal 5-parameter net `Q7_17`:
`Q = 2 !![a, d, 0; e, b, d; 0, e, c]`, `S = 2 !![a, d, 0; d, b, e; 0, e, c]`. -/
def netQ7_17M (k : Fin 5) : Quadratic.I → Quadratic.I → Int :=
  match k with
  | 0 => formInt ![2, 0, 0] ![0, 0, 0] ![0, 0, 0] !![2, 0, 0; 0, 0, 0; 0, 0, 0]
  | 1 => formInt ![0, 0, 0] ![0, 1, 0] ![0, 0, 0] !![0, 0, 0; 0, 2, 0; 0, 0, 0]
  | 2 => formInt ![0, 0, 0] ![0, 0, 0] ![0, 0, 2] !![0, 0, 0; 0, 0, 0; 0, 0, 2]
  | 3 => formInt ![0, 0, 0] ![1, 0, 0] ![0, 2, 0] !![0, 2, 0; 2, 0, 0; 0, 0, 0]
  | 4 => formInt ![0, 2, 0] ![0, 0, 1] ![0, 0, 0] !![0, 0, 0; 0, 0, 2; 0, 2, 0]

def netQ7_17Dual (k : Fin 5) (i j : Quadratic.I) : ℚ :=
  match k with
  | 0 => if (i, j) = (0, 1) then 1 / 2 else 0
  | 1 => if (i, j) = (2, 3) then 1 / 2 else 0
  | 2 => if (i, j) = (4, 5) then 1 / 2 else 0
  | 3 => if (i, j) = (5, 1) then 1 / 2 else 0
  | 4 => if (i, j) = (4, 0) then 1 / 2 else 0

def netQ7_17 : IntNet5 where
  M := netQ7_17M
  skew := fun k i j => by fin_cases k <;> dsimp [netQ7_17M] <;> exact formInt_skew _ _ _ _ i j
  dual := netQ7_17Dual
  ortho := fun k l => by
    fin_cases k <;> fin_cases l <;>
      simp [netQ7_17M, netQ7_17Dual, formInt, PersistentTenFiftySix.skewIntFn,
        rowOf, colOf, Fin.sum_univ_six]

private lemma netQ7_17_qmatInt :
    ∀ (k : Fin 5) (i j : H),
      qmatInt (netQ7_17M k) i j =
        match k with
        | 0 => (!![2, 0, 0; 0, 0, 0; 0, 0, 0] : Matrix H H Int) i j
        | 1 => (!![0, 0, 0; 0, 2, 0; 0, 0, 0] : Matrix H H Int) i j
        | 2 => (!![0, 0, 0; 0, 0, 0; 0, 0, 2] : Matrix H H Int) i j
        | 3 => (!![0, 2, 0; 0, 0, 2; 0, 0, 0] : Matrix H H Int) i j
        | 4 => (!![0, 0, 0; 2, 0, 0; 0, 2, 0] : Matrix H H Int) i j := by decide

private lemma netQ7_17_smat2Int :
    ∀ (k : Fin 5) (i j : H),
      smat2Int (netQ7_17M k) i j =
        match k with
        | 0 => (!![4, 0, 0; 0, 0, 0; 0, 0, 0] : Matrix H H Int) i j
        | 1 => (!![0, 0, 0; 0, 4, 0; 0, 0, 0] : Matrix H H Int) i j
        | 2 => (!![0, 0, 0; 0, 0, 0; 0, 0, 4] : Matrix H H Int) i j
        | 3 => (!![0, 4, 0; 4, 0, 0; 0, 0, 0] : Matrix H H Int) i j
        | 4 => (!![0, 0, 0; 0, 0, 4; 0, 4, 0] : Matrix H H Int) i j := by decide

-- Exact univariate `PolyZ` certificate data for `Q7_17` elimination at `e = 1, u = a^2`:
private def q7_p0A : PolyZ := [-6, -16, -14, -23, -10, 8, -1, 14, 21, 12, 4]
private def q7_p1A : PolyZ := [0, -4, -38, -86, -69, -32, 33, 54, 28, 8]
private def q7_p012 : PolyZ := [0, 10, 48, 111, 161, 123, 82, 97, 63, -23, -66, -36, -8]
private def q7_p112 : PolyZ := [0, -12, -65, -95, 67, 383, 521, 243, -80, -168, -80, -16]

private def q7_quoA0 : PolyZ := [6, 16, 14, 17, -6, -20, -8]
private def q7_quoA1 : PolyZ := [0, -2, 3, 22, 28, 40, 32]
private def q7_quoA2 : PolyZ := [0, -6, -24, -8, 64, 64]
private def q7_quoA3 : PolyZ := [0, 8, 48, 96, 64]

private def q7_quo12_0 : PolyZ := [0, -10, -48, -113, -163, -99, 16, 72, 48, 16]
private def q7_quo12_1 : PolyZ := [9, 66, 175, 199, 94, 20, 8, 64, 64]
private def q7_quo12_2 : PolyZ := [0, -7, -32, -8, 160, 336, 384, 256]
private def q7_quo12_3 : PolyZ := [0, 8, 48, 144, 352, 576, 384]
private def q7_quo12_4 : PolyZ := [0, 16, 128, 384, 512, 256]

private def q7_P : PolyZ := [36, 120, 176, 328, 560, 570, 325, -30, -68, 43, -3, -61, -19, 22, 16, 4]
private def q7_Q : PolyZ := [0, 72, 334, 726, 1192, 1583, 1235, 186, -109, 328, 278, -34, -67, 18, 20, 4]

private def q7_U : PolyZ :=
  [-636613463418616473053623539814313748,
   -498628820565796176078670471196929167120,
   -1431749766783957777561007448608291324526,
   -2494027803559139664990532914062027957108,
   -3842406166702997600481603236255596743313,
   -4158800489270841402017399184707874824699,
   -1183977646236039005438062881446581629276,
   807261347061242420524632228250502404959,
   -676630411377945674094098837244662984626,
   -1072518870601044317795714341010402703636,
   -25131393189129834866966535702035747308,
   279568999095665918475141116786513274673,
   -31190007713773734491610888949065956910,
   -69371655250017515862267457970477539332,
   -15644105573893316302479070217733564220]

private def q7_V : PolyZ :=
  [250375432721929115494424608164821773140,
   387015271007713514524393657076206037892,
   535094304237340871387332266664349580082,
   1324480193000908958169722442318152727822,
   1533916963361525566747459847419927776748,
   1230512853224198245082836173379944836557,
   70539596685801927530409325761372027594,
   -332157304440827109786109780554304662846,
   117608450600727397256659215575759110571,
   89116254017538035343503213730681148099,
   -178727112551611926706693502717031425801,
   -105724500556894327876614705852117112561,
   55682985907116116444217852284989802898,
   53727549676124199559788387752743975112,
   15644105573893316302479070217733564220]

private def q7_C : ℤ := -22918084683070193029930447433315294928

private lemma q7_resA_factor :
    pAddT (pSubT (pMulT [1, 2] (pMulT q7_p0A q7_p0A))
      (pMulT [0, 1, 3] (pMulT q7_p0A q7_p1A)))
      (pMulT [1, 0, 0, 1] (pMulT q7_p1A q7_p1A)) =
    pMulT [1, 4, 4] q7_P := by decide

private lemma q7_cross_factor :
    pSubT (pMulT q7_p0A q7_p112) (pMulT q7_p1A q7_p012) =
    pMulT [1, 4, 4] q7_Q := by decide

private lemma q7_bezout :
    pAddT (pMulT q7_U q7_P) (pMulT q7_V q7_Q) = [q7_C] := by decide

private lemma q7_C_ne : q7_C ≠ 0 := by decide

private lemma q7_divA {K : Type} [Field K] (u d : K) :
    let b1 := -(u + 2 * d)
    let c3 := -(3 * d ^ 2 + u * b1 ^ 3 + 2 * b1 * d ^ 2 + 2 * b1 * d + 2 * b1)
    let M01 := (2 * u + 1) * d ^ 2 + (3 * u ^ 2 + u) * d + (u ^ 3 + 1)
    let A02_3 := u ^ 2 * b1 ^ 2 * c3 - 3 * u * b1 * d - 2 * u * c3 * d - u * b1 * c3 * d + 6 * d ^ 2
    (2 * u + 1) ^ 2 * A02_3 =
      (pEval u q7_quoA0 + pEval u q7_quoA1 * d + pEval u q7_quoA2 * d ^ 2 +
        pEval u q7_quoA3 * d ^ 3) * M01 +
      (pEval u q7_p0A + pEval u q7_p1A * d) := by
  simp only [q7_quoA0, q7_quoA1, q7_quoA2, q7_quoA3, q7_p0A, q7_p1A, pEval]
  ring

private lemma q7_div12 {K : Type} [Field K] (u d : K) :
    let b1 := -(u + 2 * d)
    let c3 := -(3 * d ^ 2 + u * b1 ^ 3 + 2 * b1 * d ^ 2 + 2 * b1 * d + 2 * b1)
    let M01 := (2 * u + 1) * d ^ 2 + (3 * u ^ 2 + u) * d + (u ^ 3 + 1)
    let M12_9 := 9 * u * b1 ^ 2 * d + 3 * u * b1 * c3 + u * c3 ^ 2 + 9 * d ^ 3 + 9 * d
    (2 * u + 1) ^ 3 * M12_9 =
      (pEval u q7_quo12_0 + pEval u q7_quo12_1 * d + pEval u q7_quo12_2 * d ^ 2 +
        pEval u q7_quo12_3 * d ^ 3 + pEval u q7_quo12_4 * d ^ 4) * M01 +
      (pEval u q7_p012 + pEval u q7_p112 * d) := by
  simp only [q7_quo12_0, q7_quo12_1, q7_quo12_2, q7_quo12_3, q7_quo12_4, q7_p012, q7_p112, pEval]
  ring

lemma netQ7_17_no_scalarSL2Closure {K : Type} [Field K] [CharZero K] {c : Fin 5 → K}
    (hne : c ≠ 0) : ¬ScalarSL2Closure (netQ7_17.eval c) := by
  rintro ⟨⟨t, ht⟩, hprop⟩
  have hQ (i j : H) : Qmat (netQ7_17.eval c) i j =
      (!![2 * c 0, 2 * c 3, 0; 2 * c 4, 2 * c 1, 2 * c 3; 0, 2 * c 4, 2 * c 2] : Matrix H H K) i j := by
    rw [Qmat_intNet5]
    change (qmatInt (netQ7_17M 0) i j : K) * c 0 + (qmatInt (netQ7_17M 1) i j : K) * c 1 +
      (qmatInt (netQ7_17M 2) i j : K) * c 2 + (qmatInt (netQ7_17M 3) i j : K) * c 3 +
      (qmatInt (netQ7_17M 4) i j : K) * c 4 = _
    rw [netQ7_17_qmatInt 0 i j, netQ7_17_qmatInt 1 i j, netQ7_17_qmatInt 2 i j,
      netQ7_17_qmatInt 3 i j, netQ7_17_qmatInt 4 i j]
    fin_cases i <;> fin_cases j <;> simp
  have hS (i j : H) : Smat (netQ7_17.eval c) i j =
      (!![2 * c 0, 2 * c 3, 0; 2 * c 3, 2 * c 1, 2 * c 4; 0, 2 * c 4, 2 * c 2] : Matrix H H K) i j := by
    apply mul_left_cancel₀ (two_ne_zero (α := K))
    rw [Smat_intNet5]
    change (smat2Int (netQ7_17M 0) i j : K) * c 0 + (smat2Int (netQ7_17M 1) i j : K) * c 1 +
      (smat2Int (netQ7_17M 2) i j : K) * c 2 + (smat2Int (netQ7_17M 3) i j : K) * c 3 +
      (smat2Int (netQ7_17M 4) i j : K) * c 4 = _
    rw [netQ7_17_smat2Int 0 i j, netQ7_17_smat2Int 1 i j, netQ7_17_smat2Int 2 i j,
      netQ7_17_smat2Int 3 i j, netQ7_17_smat2Int 4 i j]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  -- Since `S` is injective in `c` and `S 0 2 = 0`, `c ≠ 0` forces `adjQ_J0 (netQ7_17.eval c) 0 2 = 0`.
  have hS_ne : ∃ i j : H, Smat (netQ7_17.eval c) i j ≠ 0 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
    fin_cases k <;> dsimp at hk
    · exact ⟨0, 0, by simp [hS, hk]⟩
    · exact ⟨1, 1, by simp [hS, hk]⟩
    · exact ⟨2, 2, by simp [hS, hk]⟩
    · exact ⟨0, 1, by simp [hS, hk]⟩
    · exact ⟨1, 2, by simp [hS, hk]⟩
  have hA02_raw : adjQ_J0 (netQ7_17.eval c) 0 2 = 0 := by
    obtain ⟨i0, j0, hSij⟩ := hS_ne
    have hp := hprop i0 j0 0 2
    have hS02 : Smat (netQ7_17.eval c) 0 2 = 0 := by simp [hS]
    rw [hS02, zero_mul] at hp
    exact (mul_eq_zero.mp hp).resolve_left hSij
  have e00 := congrFun (congrFun ht 0) 0
  have e01 := congrFun (congrFun ht 0) 1
  have e02 := congrFun (congrFun ht 0) 2
  have e11 := congrFun (congrFun ht 1) 1
  have e12 := congrFun (congrFun ht 1) 2
  have e22 := congrFun (congrFun ht 2) 2
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_three, hQ, hS, J0, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at e00 e01 e02 e11 e12 e22
  have hM00 : c 0 ^ 3 + 2 * c 0 * c 3 * c 4 + c 1 * c 4 ^ 2 = 0 := by linear_combination e00 / 8
  have hM01 : c 0 ^ 2 * c 3 + c 0 * c 1 * c 3 + c 1 ^ 2 * c 4 + c 3 ^ 2 * c 4 + c 4 ^ 3 = 0 := by
    linear_combination e01 / 8
  have hM12 : c 1 ^ 2 * c 3 + c 1 * c 2 * c 4 + c 2 ^ 2 * c 4 + c 3 ^ 3 + c 3 * c 4 ^ 2 = 0 := by
    linear_combination e12 / 8
  have hM22 : c 1 * c 3 ^ 2 + c 2 ^ 3 + 2 * c 2 * c 3 * c 4 = 0 := by linear_combination e22 / 8
  have hM11_02 : 3 * c 0 * c 3 ^ 2 + c 1 ^ 3 + 2 * c 1 * c 3 ^ 2 + 2 * c 1 * c 3 * c 4 +
      2 * c 1 * c 4 ^ 2 + 3 * c 2 * c 4 ^ 2 = 0 := by
    linear_combination (e11 + 2 * e02) / 8
  have hA02 : c 0 * c 1 ^ 2 * c 2 - c 0 * c 1 * c 3 * c 4 - 2 * c 0 * c 2 * c 3 * c 4 -
      c 1 * c 2 * c 3 * c 4 + 2 * c 3 ^ 2 * c 4 ^ 2 = 0 := by
    simp only [adjQ_J0, adj3, MovingM2R3.cof3, matMul3, matT3, Fin.sum_univ_three, hQ, J0,
      nxt, prv, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hA02_raw
    linear_combination hA02_raw / 16
  by_cases he : c 4 = 0
  · rw [he] at hM00 hM12 hM22 hM11_02
    have ha : c 0 = 0 := eq_zero_of_pow_eq_zero (by linear_combination hM00 : c 0 ^ 3 = 0)
    rw [ha] at hM11_02
    by_cases hd : c 3 = 0
    · rw [hd] at hM22 hM11_02
      have hb : c 1 = 0 := eq_zero_of_pow_eq_zero (by linear_combination hM11_02 : c 1 ^ 3 = 0)
      have hc : c 2 = 0 := eq_zero_of_pow_eq_zero (by linear_combination hM22 : c 2 ^ 3 = 0)
      exact hne (funext fun k => by fin_cases k <;> simp [ha, hb, hc, hd, he])
    · have hb2d2 : c 1 ^ 2 + c 3 ^ 2 = 0 := by
        apply mul_left_cancel₀ hd
        linear_combination hM12
      have hbd2 : c 1 * c 3 ^ 2 = 0 := by
        linear_combination hM11_02 - c 1 * hb2d2
      have hb : c 1 = 0 := (mul_eq_zero.mp hbd2).resolve_right (pow_ne_zero 2 hd)
      rw [hb] at hb2d2
      exact hd (sq_eq_zero_iff.mp (by linear_combination hb2d2 : c 3 ^ 2 = 0))
  · -- Dehomogenize by `e = c 4 ≠ 0`
    let a : K := c 0 / c 4
    let b : K := c 1 / c 4
    let cc : K := c 2 / c 4
    let d : K := c 3 / c 4
    have he3 : c 4 ^ 3 ≠ 0 := pow_ne_zero 3 he
    have he4 : c 4 ^ 4 ≠ 0 := pow_ne_zero 4 he
    have ha_eq : c 0 = a * c 4 := (div_mul_cancel₀ _ he).symm
    have hb_eq : c 1 = b * c 4 := (div_mul_cancel₀ _ he).symm
    have hc_eq : c 2 = cc * c 4 := (div_mul_cancel₀ _ he).symm
    have hd_eq : c 3 = d * c 4 := (div_mul_cancel₀ _ he).symm
    have h00 : a ^ 3 + 2 * a * d + b = 0 :=
      (mul_eq_zero.mp (by rw [ha_eq, hb_eq, hd_eq] at hM00; linear_combination hM00 :
        c 4 ^ 3 * (a ^ 3 + 2 * a * d + b) = 0)).resolve_left he3
    have h01 : a ^ 2 * d + a * b * d + b ^ 2 + d ^ 2 + 1 = 0 :=
      (mul_eq_zero.mp (by rw [ha_eq, hb_eq, hd_eq] at hM01; linear_combination hM01 :
        c 4 ^ 3 * (a ^ 2 * d + a * b * d + b ^ 2 + d ^ 2 + 1) = 0)).resolve_left he3
    have h12 : b ^ 2 * d + b * cc + cc ^ 2 + d ^ 3 + d = 0 :=
      (mul_eq_zero.mp (by rw [hb_eq, hc_eq, hd_eq] at hM12; linear_combination hM12 :
        c 4 ^ 3 * (b ^ 2 * d + b * cc + cc ^ 2 + d ^ 3 + d) = 0)).resolve_left he3
    have h11 : 3 * a * d ^ 2 + b ^ 3 + 2 * b * d ^ 2 + 2 * b * d + 2 * b + 3 * cc = 0 :=
      (mul_eq_zero.mp (by rw [ha_eq, hb_eq, hc_eq, hd_eq] at hM11_02; linear_combination hM11_02 :
        c 4 ^ 3 * (3 * a * d ^ 2 + b ^ 3 + 2 * b * d ^ 2 + 2 * b * d + 2 * b + 3 * cc) = 0)).resolve_left he3
    have hA : a * b ^ 2 * cc - a * b * d - 2 * a * cc * d - b * cc * d + 2 * d ^ 2 = 0 :=
      (mul_eq_zero.mp (by rw [ha_eq, hb_eq, hc_eq, hd_eq] at hA02; linear_combination hA02 :
        c 4 ^ 4 * (a * b ^ 2 * cc - a * b * d - 2 * a * cc * d - b * cc * d + 2 * d ^ 2) = 0)).resolve_left he4
    have hb_sol : b = -(a ^ 3 + 2 * a * d) := by linear_combination h00
    have hc_sol : 3 * cc = -(3 * a * d ^ 2 + b ^ 3 + 2 * b * d ^ 2 + 2 * b * d + 2 * b) := by
      linear_combination h11
    let u : K := a ^ 2
    let b1 : K := -(u + 2 * d)
    let c3 : K := -(3 * d ^ 2 + u * b1 ^ 3 + 2 * b1 * d ^ 2 + 2 * b1 * d + 2 * b1)
    have hb1 : b = a * b1 := by rw [hb_sol]; dsimp only [u, b1]; ring
    have hc3 : 3 * cc = a * c3 := by rw [hc_sol, hb1]; dsimp only [u, b1, c3]; ring
    have hM01_ud : (2 * u + 1) * d ^ 2 + (3 * u ^ 2 + u) * d + (u ^ 3 + 1) = 0 := by
      rw [hb1] at h01
      dsimp only [u, b1] at h01 ⊢
      linear_combination h01
    have hA02_ud : u ^ 2 * b1 ^ 2 * c3 - 3 * u * b1 * d - 2 * u * c3 * d - u * b1 * c3 * d +
        6 * d ^ 2 = 0 := by
      have h3A : 3 * (a * b ^ 2 * cc - a * b * d - 2 * a * cc * d - b * cc * d + 2 * d ^ 2) = 0 := by
        rw [hA, mul_zero]
      have hsub : 3 * (a * b ^ 2 * cc - a * b * d - 2 * a * cc * d - b * cc * d + 2 * d ^ 2) =
          a * b ^ 2 * (3 * cc) - 3 * a * b * d - 2 * a * (3 * cc) * d - b * (3 * cc) * d +
            6 * d ^ 2 := by ring
      rw [hsub, hb1, hc3] at h3A
      dsimp only [u]
      linear_combination h3A
    have hM12_ud : 9 * u * b1 ^ 2 * d + 3 * u * b1 * c3 + u * c3 ^ 2 + 9 * d ^ 3 + 9 * d = 0 := by
      have h9 : 9 * (b ^ 2 * d + b * cc + cc ^ 2 + d ^ 3 + d) = 0 := by rw [h12, mul_zero]
      have hsub : 9 * (b ^ 2 * d + b * cc + cc ^ 2 + d ^ 3 + d) =
          9 * b ^ 2 * d + 3 * b * (3 * cc) + (3 * cc) ^ 2 + 9 * d ^ 3 + 9 * d := by ring
      rw [hsub, hb1, hc3] at h9
      dsimp only [u]
      linear_combination h9
    by_cases h2u : 2 * u + 1 = 0
    · have hu_val : u = -(1 / 2 : K) := by linear_combination h2u / 2
      have hd_val : d = -(7 / 2 : K) := by
        rw [hu_val] at hM01_ud
        linear_combination 4 * hM01_ud
      rw [hu_val, hd_val] at hA02_ud
      dsimp only [b1, c3] at hA02_ud
      rw [hu_val, hd_val] at hA02_ud
      norm_num at hA02_ud
    · have hlinA : pEval u q7_p0A + pEval u q7_p1A * d = 0 := by
        have hdiv := q7_divA u d
        dsimp only at hdiv
        rw [hA02_ud, mul_zero, hM01_ud, mul_zero, zero_add] at hdiv
        exact hdiv.symm
      have hlin12 : pEval u q7_p012 + pEval u q7_p112 * d = 0 := by
        have hdiv := q7_div12 u d
        dsimp only at hdiv
        rw [hM12_ud, mul_zero, hM01_ud, mul_zero, zero_add] at hdiv
        exact hdiv.symm
      have hresA : (2 * u + 1) * (pEval u q7_p0A) ^ 2 -
          (3 * u ^ 2 + u) * pEval u q7_p0A * pEval u q7_p1A +
          (u ^ 3 + 1) * (pEval u q7_p1A) ^ 2 = 0 := by
        linear_combination (pEval u q7_p1A) ^ 2 * hM01_ud -
          ((2 * u + 1) * (pEval u q7_p1A * d - pEval u q7_p0A) + (3 * u ^ 2 + u) * pEval u q7_p1A) * hlinA
      have hcross : pEval u q7_p0A * pEval u q7_p112 - pEval u q7_p1A * pEval u q7_p012 = 0 := by
        linear_combination pEval u q7_p112 * hlinA - pEval u q7_p1A * hlin12
      have hlin2 : pEval u [1, 4, 4] = (2 * u + 1) ^ 2 := by simp [pEval]; ring
      have hP0 : pEval u q7_P = 0 := by
        have hfac := congrArg (pEval u) q7_resA_factor
        simp only [pEval_addT, pEval_subT, pEval_mulT] at hfac
        have h12 : pEval u [1, 2] = 2 * u + 1 := by simp [pEval]; ring
        have h013 : pEval u [0, 1, 3] = 3 * u ^ 2 + u := by simp [pEval]; ring
        have h1001 : pEval u [1, 0, 0, 1] = u ^ 3 + 1 := by simp [pEval]; ring
        rw [h12, h013, h1001, hlin2] at hfac
        have h0 : (2 * u + 1) ^ 2 * pEval u q7_P = 0 := by
          rw [← hfac]; linear_combination hresA
        exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 h2u)
      have hQ0 : pEval u q7_Q = 0 := by
        have hfac := congrArg (pEval u) q7_cross_factor
        simp only [pEval_subT, pEval_mulT, hlin2] at hfac
        have h0 : (2 * u + 1) ^ 2 * pEval u q7_Q = 0 := by
          rw [← hfac]; exact hcross
        exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 h2u)
      have hbez := congrArg (pEval u) q7_bezout
      simp only [pEval_addT, pEval_mulT, hP0, hQ0, mul_zero, add_zero] at hbez
      have hC0 : (q7_C : K) = 0 := by simpa [pEval] using hbez.symm
      exact Int.cast_ne_zero.mpr q7_C_ne hC0

/-- **Codimension-5 `ScalarSL2Orbit` is unconditionally excluded on every `ResidualPoint5` (`11 ≤ n`)**. -/
theorem no_scalarSL2_residual5 : TargetNoScalarSL2Residual5 := by
  intro n q d K ν _ _ _ _ p ξ A B hn hq h horb
  have hcl : ScalarSL2Closure B.omegaForm := scalarSL2Closure_of_orbit horb
  obtain ⟨V, _, c, s, hQ, hcne, ho⟩ := reduce_intNet5 (motion5 B hn hq h netQ7_17)
  exact netQ7_17_no_scalarSL2Closure hcne (scalarSL2Closure_descend hQ hcl ho)

end ScalarSL2Five

/-! ### 4. Concrete Rational Obstruction Witnesses (Planar4, B4c, and 15D Moving `I₃`) -/

section ConcreteObstructions

/-! #### 4a. Concrete compatible jet in codimension-4 `Planar4` (`Ω(2,4)=1, Ω(5,1)=1`) -/

def omegaPlanar4 : Form ℚ :=
  buildForm ![1, 0, 0] ![0, 0, 0] ![0, 1, 0] 0

private def inPlanar4Sub (v : SymbolPair.Value ℚ) : Prop :=
  v (0, false) = 0 ∧ v (0, true) = 0 ∧ v (1, true) = 0 ∧ v (2, false) = 0 ∧
  v (3, false) = 0 ∧ v (3, true) = 0 ∧ v (1, false) = v (2, true) ∧
  v (4, false) + v (5, true) = 0

private lemma inPlanar4Sub_action (a : Cut) {v : SymbolPair.Value ℚ} (hv : inPlanar4Sub v) :
    inPlanar4Sub (SymbolPair.action omegaPlanar4 a v) := by
  rcases hv with ⟨h0f, h0t, h1t, h2f, h3f, h3t, h12, _⟩
  fin_cases a <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [SymbolPair.action, SymbolPair.term, SymbolPair.twist, Quadratic.left, Quadratic.right,
      omegaPlanar4, buildForm_apply, buildFormFn, skewOfFn, rowOf, colOf,
      h0f, h0t, h1t, h2f, h3f, h3t, h12]

private lemma inPlanar4Sub_hidden {v : SymbolPair.Value ℚ} (hv : inPlanar4Sub v) :
    SymbolPair.Hidden omegaPlanar4 v := by
  have hiter : ∀ w : List Cut, inPlanar4Sub (SymbolPair.iter omegaPlanar4 v w) := by
    intro w
    induction w with
    | nil => exact hv
    | cons a w ih => exact inPlanar4Sub_action a ih
  intro w i
  obtain ⟨h0f, _, h1t, h2f, _, h3t, _, h45⟩ := hiter w
  fin_cases i <;> simp [SymbolPair.observe, fstCol, sndCol, h0f, h1t, h2f, h3t, h45]

private def planar4Basis (k : Fin 4) : SymbolPair.Value ℚ :=
  match k with
  | 0 => fun c => if c = (1, false) ∨ c = (2, true) then 1 else 0
  | 1 => fun c => if c = (4, true) then 1 else 0
  | 2 => fun c => if c = (5, false) then 1 else 0
  | 3 => fun c => if c = (4, false) then -1 else if c = (5, true) then 1 else 0

/-- **Concrete rational compatible jet in codimension-4 `Planar4`**:
satisfies `skew`, `Planar4`, `Torsion.Degenerate`, `DimKerGe4`, `SymbolPair.Hidden Ω z (z ≠ 0)`,
and the exact `Torsion.Square` wedge-rank factorization `TorsionWedgeCompat Ω z`. -/
theorem compatible_jet_planar4 : TargetCompatibleJetPlanar4 := by
  refine ⟨omegaPlanar4, planar4Basis 0, buildForm_skew _ _ _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `Planar4 omegaPlanar4` with `v = ![0, 0, 1]`
    refine ⟨![0, 0, 1], fun h0 => by have := congrFun h0 2; norm_num at this, fun j => ?_, fun u _ => ?_⟩
    · fin_cases j <;>
        simp [Qmat, extract, Mixed.index, fstCol, sndCol, axial, nxt, prv, omegaPlanar4,
          buildForm_apply, buildFormFn, skewOfFn, rowOf, colOf, Fin.sum_univ_three]
    · simp [extract, Mixed.index, fstCol, sndCol, omegaPlanar4, buildForm_apply, buildFormFn,
        skewOfFn, rowOf, colOf, Fin.sum_univ_three]
  · -- `Torsion.Degenerate omegaPlanar4` with `v = ![1, 0, 0, 0, 0, 0]`
    refine ⟨![1, 0, 0, 0, 0, 0], fun h0 => by have := congrFun h0 0; norm_num at this, fun i => ?_⟩
    fin_cases i <;>
      simp [omegaPlanar4, buildForm_apply, buildFormFn, skewOfFn, rowOf, colOf, Fin.sum_univ_six]
  · -- `DimKerGe4 omegaPlanar4`
    refine ⟨planar4Basis, fun k => inPlanar4Sub_hidden (by
      fin_cases k <;> simp [inPlanar4Sub, planar4Basis]), fun c hc => ?_⟩
    have h0 := congrFun hc (1, false)
    have h1 := congrFun hc (4, true)
    have h2 := congrFun hc (5, false)
    have h3 := congrFun hc (5, true)
    simp [Fin.sum_univ_four, planar4Basis] at h0 h1 h2 h3
    funext k; fin_cases k <;> simp [h0, h1, h2, h3]
  · -- `planar4Basis 0 ≠ 0`
    intro h0; have := congrFun h0 (1, false); simp [planar4Basis] at this
  · -- `SymbolPair.Hidden omegaPlanar4 (planar4Basis 0)`
    exact inPlanar4Sub_hidden (by simp [inPlanar4Sub, planar4Basis])
  · -- `TorsionWedgeCompat omegaPlanar4 (planar4Basis 0)`
    refine ⟨![0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 1, 0], fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp [omegaPlanar4, buildForm_apply, buildFormFn, skewOfFn, rowOf, colOf, planar4Basis]

/-! #### 4b. Concrete compatible jet in codimension-4 `Branch P` (`A = 0, B₄c`: `Ω(0,3)=1, Ω(2,5)=1`) -/

def omegaB4c : Form ℚ :=
  fun i j =>
    match i.val, j.val with
    | 0, 3 => 1 | 3, 0 => -1
    | 2, 5 => 1 | 5, 2 => -1
    | _, _ => 0

private def inB4cSub (v : SymbolPair.Value ℚ) : Prop :=
  v (0, false) = 0 ∧ v (0, true) = 0 ∧ v (1, false) = 0 ∧ v (1, true) = 0 ∧
  v (4, false) = 0 ∧ v (4, true) = 0 ∧ v (5, true) = 0 ∧
  v (2, false) + v (3, true) = 0

private lemma inB4cSub_action (a : Cut) {v : SymbolPair.Value ℚ} (hv : inB4cSub v) :
    inB4cSub (SymbolPair.action omegaB4c a v) := by
  rcases hv with ⟨h0f, h0t, h1f, h1t, h4f, h4t, h5t, h23⟩
  fin_cases a <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [SymbolPair.action, SymbolPair.term, SymbolPair.twist, Quadratic.left, Quadratic.right,
      omegaB4c, h0f, h0t, h1f, h1t, h4f, h4t, h5t];
    linarith

private lemma inB4cSub_hidden {v : SymbolPair.Value ℚ} (hv : inB4cSub v) :
    SymbolPair.Hidden omegaB4c v := by
  have hiter : ∀ w : List Cut, inB4cSub (SymbolPair.iter omegaB4c v w) := by
    intro w
    induction w with
    | nil => exact hv
    | cons a w ih => exact inB4cSub_action a ih
  intro w i
  obtain ⟨h0f, _, _, h1t, h4f, _, h5t, h23⟩ := hiter w
  fin_cases i <;> simp [SymbolPair.observe, fstCol, sndCol, h0f, h1t, h4f, h5t, h23]

private def b4cBasis (k : Fin 4) : SymbolPair.Value ℚ :=
  match k with
  | 0 => fun c => if c = (2, false) then -1 else if c = (3, true) then 1 else 0
  | 1 => fun c => if c = (5, false) then 1 else 0
  | 2 => fun c => if c = (3, false) then 1 else 0
  | 3 => fun c => if c = (2, true) then 1 else 0

/-- **Concrete rational compatible jet in codimension-4 `Branch P` (`IsotropicRoot`, `A = 0, B₄c`)**:
satisfies `skew`, `IsotropicRoot`, `Torsion.Degenerate`, `DimKerGe4`,
`SymbolPair.Hidden Ω z (z ≠ 0)`, and `TorsionWedgeCompat Ω z`. -/
theorem compatible_jet_B4c : TargetCompatibleJetB4c := by
  refine ⟨omegaB4c, b4cBasis 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `Quadratic.skew omegaB4c`
    intro i j; fin_cases i <;> fin_cases j <;> simp [omegaB4c]
  · -- `IsotropicRoot omegaB4c` with `(s, t) = (1, 0)`
    refine ⟨1, 0, Or.inl one_ne_zero, fun i => ?_⟩
    fin_cases i <;> simp [extract, Mixed.index, fstCol, sndCol, nxt, prv, omegaB4c]
  · -- `Torsion.Degenerate omegaB4c` with `v = ![0, 1, 0, 0, 0, 0]`
    refine ⟨![0, 1, 0, 0, 0, 0], fun h0 => by have := congrFun h0 1; norm_num at this, fun i => ?_⟩
    fin_cases i <;> simp [omegaB4c, Fin.sum_univ_six]
  · -- `DimKerGe4 omegaB4c`
    refine ⟨b4cBasis, fun k => inB4cSub_hidden (by
      fin_cases k <;> simp [inB4cSub, b4cBasis]), fun c hc => ?_⟩
    have h0 := congrFun hc (3, true)
    have h1 := congrFun hc (5, false)
    have h2 := congrFun hc (3, false)
    have h3 := congrFun hc (2, true)
    simp [Fin.sum_univ_four, b4cBasis] at h0 h1 h2 h3
    funext k; fin_cases k <;> simp [h0, h1, h2, h3]
  · -- `b4cBasis 0 ≠ 0`
    intro h0; have := congrFun h0 (3, true); simp [b4cBasis] at this
  · -- `SymbolPair.Hidden omegaB4c (b4cBasis 0)`
    exact inB4cSub_hidden (by simp [inB4cSub, b4cBasis])
  · -- `TorsionWedgeCompat omegaB4c (b4cBasis 0)`
    refine ⟨![0, 0, 0, 0, 0, -1], ![-1, 0, 0, 0, 0, 0], fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;> simp [omegaB4c, b4cBasis]

/-! #### 4c. Concrete rational 15-dimensional obstruction at `I₃`: `(I₃, E₀₁, (+E₀₁, I₃))` -/

private def I3Q : Block ℚ := fun i j => if i = j then 1 else 0
private def E01Q : Block ℚ := fun i j => if i = 0 ∧ j = 1 then 1 else 0
private def vI3 : Mixed.State ℚ
  | (false, i, j) => E01Q i j
  | (true, i, j) => I3Q i j

private lemma step_I3_E01_vI3 (h : H) : Mixed.step I3Q E01Q h vI3 = 0 := by
  funext ⟨b, i, j⟩
  cases b <;> fin_cases h <;> fin_cases i <;> fin_cases j <;>
    simp [Mixed.step, Mixed.transport, Mixed.change, axial, I3Q, E01Q, vI3, nxt, prv]

/-- **Concrete rational 15-dimensional obstruction at symmetric rank 3 (`I₃`)**:
`(I₃, E₀₁, (+E₀₁, I₃))` satisfies `axial I₃ = 0`, `det3 I₃ = 1 ≠ 0`, `traceless E₀₁`,
`E₀₁ ≠ 0`, `vI3 ≠ 0`, AND both `Next42.Hidden4` and `MovingM2R3.R3Symm` (showing why
the 21-dimensional 4-operator system `Hidden21L` is needed at `11 → 67`). -/
theorem moving_15dim_obstruction_I3 : TargetMoving15DimObstructionI3 := by
  have hax : ∀ i : H, axial I3Q i = 0 := fun i => by fin_cases i <;> simp [axial, I3Q, nxt, prv]
  have hsee : Mixed.see vI3 = 0 := by simp [Mixed.see, vI3, E01Q]
  have hstep0 (h : H) : Mixed.step I3Q E01Q h (0 : Mixed.State ℚ) = 0 := by
    funext ⟨b, i, j⟩; cases b <;> simp [Mixed.step, Mixed.transport, Mixed.change]
  have hsee0 : Mixed.see (0 : Mixed.State ℚ) = 0 := by simp [Mixed.see]
  refine ⟨I3Q, E01Q, vI3, hax, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [det3, I3Q]
  · simp [traceless, E01Q]
  · intro h0; have := congrFun (congrFun h0 0) 1; simp [E01Q] at this
  · intro h0; have := congrFun h0 (true, 0, 0); simp [vI3, I3Q] at this
  · refine ⟨⟨fun i j => by fin_cases i <;> fin_cases j <;> simp [vI3, I3Q], hsee, ?_, ?_, ?_⟩, ?_⟩
    · intro h; rw [step_I3_E01_vI3, hsee0]
    · intro h k; rw [step_I3_E01_vI3, hstep0, hsee0]
    · intro h k l; rw [step_I3_E01_vI3, hstep0, hstep0, hsee0]
    · intro h k l m; rw [step_I3_E01_vI3, hstep0, hstep0, hstep0, hsee0]
  · intro h k l
    have hR0 (a b c : H) : R3Ex I3Q E01Q a b c vI3 = 0 := by
      simp [R3Ex, MovingM2R3.R2Lin, MovingM2R3.R1Lin, MovingM2R3.aE2Lin, MovingM2R3.chF1Lin,
        MovingM2R3.E1Lin, MovingM2R3.G0Lin, step_I3_E01_vI3, hstep0, hax]
    rw [hR0, hR0, hR0]
    exact ⟨rfl, rfl⟩

end ConcreteObstructions

end Gromov.CurvedNonlinear.Eleven
end
