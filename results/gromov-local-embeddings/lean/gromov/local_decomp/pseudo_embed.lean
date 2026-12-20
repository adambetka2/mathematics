module

public import gromov.local_decomp.local_embed
public import gromov.local_decomp.gen_localized

@[expose] public section

/-!
Local and global `C^∞` pseudo-Riemannian isometric embeddings & immersions:
1. `no_euclidean_indefinite`: no smooth pseudo-Riemannian metric with at least
   one negative eigenvalue (`m > 0`) embeds locally into any Euclidean `ℝ^q`.
2. `local_pseudo_embedding_of_flat_germ`: given ANY `RegularPseudoFlatGerm p m q₊ q₋`,
   every smooth pseudo-Riemannian metric germ of signature `(p, m)` embeds locally
   and smoothly into `ℝ^{q₊, q₋}` (proved via `GenLocalized.genLocalized`).
3. `local_pseudo_embedding_doubling`: UNCONDITIONALLY for ALL `n ≥ 1`, EVERY
   smooth symmetric 2-tensor germ `g` near `0 ∈ ℝⁿ` (Riemannian, Lorentzian,
   arbitrary signature, or even degenerate/vanishing!) admits a local `C^∞`
   pseudo-Euclidean isometric embedding into `ℝ^{s_n+1, s_n+1}`.
4. `global_pseudo_immersion_doubling`: UNCONDITIONALLY for ALL `n ≥ 1`, EVERY
   smooth symmetric 2-tensor `g` on a compact smooth `n`-manifold `M` admits a
   global `C^∞` pseudo-Euclidean isometric immersion into `ℝ^{s_n+1, s_n+1}`.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold Matrix
open Filter Metric Set Topology
open Gromov Gromov.Targets Gromov.Nash Gromov.LocalDecomp.GenNash

namespace Gromov.LocalDecomp.PseudoEmbed

-- ============================================================================
-- Part 1: Euclidean Obstruction for Indefinite Metrics
-- ============================================================================

/-- No smooth pseudo-Riemannian metric germ with at least one negative signature
entry (`0 < m`) admits a local isometric embedding into any Euclidean `ℝ^q`. -/
theorem no_euclidean_indefinite {p m q : ℕ} (hm : 0 < m)
    {g : R (p + m) → Mat (p + m)} (hg : PseudoRiemannianAt g 0) :
    ¬ LocalIsometricEmbedding g q := by
  rintro ⟨r, hr, F, _, _, _, hphi⟩
  obtain ⟨A, hA⟩ := hg.2
  let k : Fin (p + m) := ⟨p, by omega⟩
  let v : R (p + m) := A (basisVector k)
  have hphi0 : phi F 0 = g 0 := hphi 0 (Metric.mem_ball_self hr)
  have hquad : ∑ a : Fin (p + m), ∑ b : Fin (p + m), v a * v b * g 0 a b = -1 := by
    have h1 := hA k k
    simp only [pseudoFlatMatrix, ↓reduceIte, signature, k, lt_irrefl] at h1
    exact h1
  have hnonneg : 0 ≤ ∑ a : Fin (p + m), ∑ b : Fin (p + m), v a * v b * g 0 a b := by
    rw [← hphi0]
    have heq : ∑ a : Fin (p + m), ∑ b : Fin (p + m), v a * v b * phi F 0 a b =
        ∑ r : Fin q, (fderiv ℝ F 0 v r) ^ 2 := by
      simp_rw [LocalEmbed.clm_apply_coord_sum (fderiv ℝ F 0) v]
      trans ∑ r : Fin q, (∑ a : Fin (p + m), v a * fderiv ℝ F 0 (basisVector a) r) *
          (∑ b : Fin (p + m), v b * fderiv ℝ F 0 (basisVector b) r)
      · trans ∑ a : Fin (p + m), ∑ b : Fin (p + m), ∑ r : Fin q,
            (v a * fderiv ℝ F 0 (basisVector a) r) * (v b * fderiv ℝ F 0 (basisVector b) r)
        · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          change v a * v b * (∑ r : Fin q, fderiv ℝ F 0 (basisVector a) r *
            fderiv ℝ F 0 (basisVector b) r) = _
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ => by ring
        · trans ∑ r : Fin q, ∑ a : Fin (p + m), ∑ b : Fin (p + m),
              (v a * fderiv ℝ F 0 (basisVector a) r) * (v b * fderiv ℝ F 0 (basisVector b) r)
          · calc
              ∑ a, ∑ b, ∑ r, (v a * fderiv ℝ F 0 (basisVector a) r) *
                  (v b * fderiv ℝ F 0 (basisVector b) r)
                = ∑ a, ∑ r, ∑ b, (v a * fderiv ℝ F 0 (basisVector a) r) *
                    (v b * fderiv ℝ F 0 (basisVector b) r) :=
                    Finset.sum_congr rfl fun a _ => Finset.sum_comm
              _ = ∑ r, ∑ a, ∑ b, (v a * fderiv ℝ F 0 (basisVector a) r) *
                    (v b * fderiv ℝ F 0 (basisVector b) r) := Finset.sum_comm
          · refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.mul_sum]
      · exact Finset.sum_congr rfl fun r _ => (sq _).symm
    rw [heq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

-- ============================================================================
-- Part 2: Pseudo-Euclidean Operator `pseudoOp` & Signature-Sharp Local Embedding
-- ============================================================================

lemma signature_mul_self (p m : ℕ) (r : Fin (p + m)) :
    signature p m r * signature p m r = 1 := by
  unfold signature
  split_ifs <;> norm_num

def pseudoGramLinear (n p m : ℕ) :
    Slope n (p + m) →ₗ[ℝ] Slope n (p + m) →ₗ[ℝ] Mat n := by
  refine LinearMap.mk₂ ℝ (fun d e i l =>
      ∑ r : Fin (p + m), signature p m r * d (basisVector i) r * e (basisVector l) r)
    ?_ ?_ ?_ ?_
  · intro d e h; ext i l; simp [mul_add, add_mul, Finset.sum_add_distrib]
  · intro c d h; ext i l; simp [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  · intro d e h; ext i l; simp [mul_add, Finset.sum_add_distrib]
  · intro c d h; ext i l; simp [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

def pseudoGram (n p m : ℕ) :
    Lin (Slope n (p + m)) (Lin (Slope n (p + m)) (Mat n)) :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (pseudoGramLinear n p m))

def pseudoPair {n : ℕ} (p m : ℕ) (X Y : R n → R (p + m)) (x : R n) : Mat n :=
  pseudoGram n p m (fderiv ℝ X x) (fderiv ℝ Y x)

def pseudoVariation {n : ℕ} (p m : ℕ) (X V : R n → R (p + m)) : R n → Mat n :=
  pseudoPair p m X V + pseudoPair p m V X

lemma pseudoPhi_eq_pair {n : ℕ} (p m : ℕ) (X : R n → R (p + m)) :
    pseudoPhi p m X = pseudoPair p m X X := rfl

lemma pseudoPhi_symm {n : ℕ} (p m : ℕ) (X : R n → R (p + m)) (x : R n) (i l : Fin n) :
    pseudoPhi p m X x i l = pseudoPhi p m X x l i := by
  change (∑ r : Fin (p + m), signature p m r * fderiv ℝ X x (basisVector i) r *
      fderiv ℝ X x (basisVector l) r) =
    ∑ r : Fin (p + m), signature p m r * fderiv ℝ X x (basisVector l) r *
      fderiv ℝ X x (basisVector i) r
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- First-order `LocalOp` packaging the pseudo-Euclidean pullback `pseudoPhi p m`. -/
def pseudoOp (n p m : ℕ) : LocalOp n (p + m) where
  eval := pseudoPhi p m
  lin := pseudoVariation p m
  symm := pseudoPhi_symm p m
  local_eq := by
    intro X Y x he
    simp only [pseudoPhi_eq_pair, pseudoPair, he.fderiv_eq]
  reg := by
    intro X x hX
    exact hX.deriv.bilin hX.deriv (pseudoGram n p m)
  growth_bound := by
    intro k j B hB
    refine ⟨‖pseudoGram n p m‖ * 2 ^ (k + j) * B * B, by
      have : 0 ≤ B := zero_le_one.trans hB; positivity, ?_⟩
    intro X x t hX ht hx
    exact hx.deriv.bilin hx.deriv ht hX.deriv hX.deriv (pseudoGram n p m)
  step_bound := by
    intro k B_X _ hBX _
    let M : ℝ := ‖pseudoGram n p m‖ * 2 ^ k * max (2 * B_X) 1
    refine ⟨M, by unfold M; positivity, ?_⟩
    intro X Y V h x C D hX hY hV he hx _ hy hv
    have hstep : h - pseudoPhi p m (X + Y) =ᶠ[𝓝 x]
        pseudoPair p m X (V - Y) + pseudoPair p m (V - Y) X - pseudoPhi p m Y := by
      filter_upwards [hX, hY, hV, he] with y hXy hYy hVy hxy
      change pseudoPair p m X V y + pseudoPair p m V X y = h y - pseudoPair p m X X y at hxy
      have ha := hXy.differentiableAt (by simp)
      have hb := hYy.differentiableAt (by simp)
      have hc := hVy.differentiableAt (by simp)
      have addA (a b : Lin (Slope n (p + m)) (Mat n)) (z : Slope n (p + m)) :
          (a + b) z = a z + b z := rfl
      have subA (a b : Lin (Slope n (p + m)) (Mat n)) (z : Slope n (p + m)) :
          (a - b) z = a z - b z := rfl
      simp only [Pi.sub_apply, Pi.add_apply, pseudoPhi_eq_pair, pseudoPair,
        fderiv_add ha hb, fderiv_sub hc hb, map_add, map_sub, addA, subA] at hxy ⊢
      rw [← sub_add_cancel (h y) (pseudoGram n p m (fderiv ℝ X y) (fderiv ℝ X y)), ← hxy]
      abel
    have hbp {U W : R n → R (p + m)} {BU BW : ℝ} (hU : Reg U x) (hW : Reg W x)
        (hu : Control (k + 1) U x BU) (hw : Control (k + 1) W x BW) :
        Control k (pseudoPair p m U W) x (‖pseudoGram n p m‖ * 2 ^ k * BU * BW) := by
      have hg := (hu.growth (j := 0) le_rfl).deriv.bilin (hw.growth (j := 0) le_rfl).deriv
        le_rfl hU.deriv hW.deriv (pseudoGram n p m)
      exact hg.low
    have hu := hV.sub hY
    have hr1 : Reg (pseudoPair p m X (V - Y)) x := hX.deriv.bilin hu.deriv (pseudoGram n p m)
    have hr2 : Reg (pseudoPair p m (V - Y) X) x := hu.deriv.bilin hX.deriv (pseudoGram n p m)
    have hr := hr1.add hr2
    have hrY : Reg (pseudoPhi p m Y) x := hY.deriv.bilin hY.deriv (pseudoGram n p m)
    have hp := (hbp hX hu hx hv).add (hbp hu hX hv hx) hr1.atPt hr2.atPt
    have hcomb := (hp.sub (hbp hY hY hy hy) hr.atPt hrY.atPt).congr hstep.symm
    refine hcomb.mono le_rfl ?_
    have hD_nn : 0 ≤ D := hv.nonneg
    have hC_nn : 0 ≤ C := hy.nonneg
    have h1 : 2 * B_X * D + C ^ 2 ≤ max (2 * B_X) 1 * (D + C ^ 2) := by
      have hle1 : 2 * B_X ≤ max (2 * B_X) 1 := le_max_left _ _
      have hle2 : (1 : ℝ) ≤ max (2 * B_X) 1 := le_max_right _ _
      nlinarith [sq_nonneg C]
    have hfact : ‖pseudoGram n p m‖ * 2 ^ k * B_X * D + ‖pseudoGram n p m‖ * 2 ^ k * D * B_X +
        ‖pseudoGram n p m‖ * 2 ^ k * C * C = ‖pseudoGram n p m‖ * 2 ^ k * (2 * B_X * D + C ^ 2) := by
      ring
    rw [hfact]
    have hG_nn : 0 ≤ ‖pseudoGram n p m‖ * 2 ^ k := by positivity
    calc
      ‖pseudoGram n p m‖ * 2 ^ k * (2 * B_X * D + C ^ 2)
        ≤ ‖pseudoGram n p m‖ * 2 ^ k * (max (2 * B_X) 1 * (D + C ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 hG_nn
      _ = M * (D + C ^ 2) := by unfold M; ring
  limit_eval := by
    intro X u u_lim x hX hu hulim _ hlim_d
    have ha := hX.atPt.differentiableAt (by simp)
    have he : Tendsto (fun i => fderiv ℝ (X + u i) x) atTop (𝓝 (fderiv ℝ (X + u_lim) x)) := by
      rw [fderiv_add ha (hulim.differentiable (by simp) x)]
      exact (tendsto_const_nhds.add hlim_d).congr'
        (Eventually.of_forall fun i => (fderiv_add ha ((hu i).differentiable (by simp) x)).symm)
    have H : Continuous (fun z : Slope n (p + m) => pseudoGram n p m z z) :=
      (pseudoGram n p m).continuous.clm_apply continuous_id
    exact H.continuousAt.tendsto.comp he

/-- Coordinatewise sign-multiplication linear automorphism `v ↦ η • v` on `R (p + m)`. -/
def sigCLM (p m : ℕ) : R (p + m) →L[ℝ] R (p + m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v r => signature p m r * v r
      map_add' := fun v w => by funext r; simp [mul_add]
      map_smul' := fun c v => by funext r; simp; ring }

/-- Convert any Euclidean `Machine n (p + m) k` into a `GenMachine (pseudoOp n p m) k`
via sign multiplication `V ↦ η • V`. -/
def pseudoMachine {n p m k : ℕ} (S : Machine n (p + m) k) :
    GenMachine (pseudoOp n p m) k where
  domain := S.domain
  coeff := fun z => (sigCLM p m).comp (S.coeff z)
  isOpen := S.isOpen
  regular := by
    let post : Lin (Coef n (p + m) k) (Coef n (p + m) k) :=
      ContinuousLinearMap.compL ℝ (Tower n k (Mat n)) (R (p + m)) (R (p + m)) (sigCLM p m)
    exact post.contDiff.comp_contDiffOn S.regular
  solves := by
    intro X h x hX hd hh hs
    let V : R n → R (p + m) := fun y => S.coeff (jet k X y) (jet k h y)
    have hV_reg : Reg V x := by
      have hc : Reg S.coeff (jet k X x) := S.coeff_reg hd
      exact (hc.comp (hX.jet_reg k)).bilin (hh.jet_reg k) (ContinuousLinearMap.id ℝ _)
    have hV_diff : DifferentiableAt ℝ V x := hV_reg.atPt.differentiableAt (by simp)
    have hcomp_eq : (fun y => ((sigCLM p m).comp (S.coeff (jet k X y))) (jet k h y)) =
        (sigCLM p m) ∘ V := rfl
    have hfd : fderiv ℝ ((sigCLM p m) ∘ V) x = (sigCLM p m).comp (fderiv ℝ V x) :=
      ((sigCLM p m).hasFDerivAt.comp x hV_diff.hasFDerivAt).fderiv
    have hsol := S.solves hX hd hh hs
    rw [Nash.variation_eq] at hsol
    funext i j
    have hij := congrFun (congrFun hsol i) j
    change (∑ r : Fin (p + m), signature p m r * fderiv ℝ X x (basisVector i) r *
        fderiv ℝ ((sigCLM p m) ∘ V) x (basisVector j) r) +
      (∑ r : Fin (p + m), signature p m r * fderiv ℝ ((sigCLM p m) ∘ V) x (basisVector i) r *
        fderiv ℝ X x (basisVector j) r) = h x i j
    rw [hfd]
    have hstep1 : (∑ r : Fin (p + m), signature p m r * fderiv ℝ X x (basisVector i) r *
        ((sigCLM p m) (fderiv ℝ V x (basisVector j)) r)) =
        ∑ r : Fin (p + m), fderiv ℝ X x (basisVector i) r * fderiv ℝ V x (basisVector j) r := by
      refine Finset.sum_congr rfl fun r _ => ?_
      change signature p m r * fderiv ℝ X x (basisVector i) r *
        (signature p m r * fderiv ℝ V x (basisVector j) r) = _
      have hs2 := signature_mul_self p m r
      calc
        signature p m r * fderiv ℝ X x (basisVector i) r *
            (signature p m r * fderiv ℝ V x (basisVector j) r)
          = (signature p m r * signature p m r) *
              (fderiv ℝ X x (basisVector i) r * fderiv ℝ V x (basisVector j) r) := by ring
        _ = fderiv ℝ X x (basisVector i) r * fderiv ℝ V x (basisVector j) r := by rw [hs2, one_mul]
    have hstep2 : (∑ r : Fin (p + m), signature p m r *
        ((sigCLM p m) (fderiv ℝ V x (basisVector i)) r) * fderiv ℝ X x (basisVector j) r) =
        ∑ r : Fin (p + m), fderiv ℝ V x (basisVector i) r * fderiv ℝ X x (basisVector j) r := by
      refine Finset.sum_congr rfl fun r _ => ?_
      change signature p m r * (signature p m r * fderiv ℝ V x (basisVector i) r) *
        fderiv ℝ X x (basisVector j) r = _
      have hs2 := signature_mul_self p m r
      calc
        signature p m r * (signature p m r * fderiv ℝ V x (basisVector i) r) *
            fderiv ℝ X x (basisVector j) r
          = (signature p m r * signature p m r) *
              (fderiv ℝ V x (basisVector i) r * fderiv ℝ X x (basisVector j) r) := by ring
        _ = fderiv ℝ V x (basisVector i) r * fderiv ℝ X x (basisVector j) r := by rw [hs2, one_mul]
    simp only [ContinuousLinearMap.comp_apply]
    rw [hstep1, hstep2]
    exact hij

/-- Pullback of `pseudoPhi` under `F x = ε • f₁ (ε⁻¹ • A.symm x)` (`ε ≠ 0`). -/
lemma pseudoPhi_rescale_linear {n q_plus q_minus : ℕ} {f₁ : R n → R (q_plus + q_minus)}
    (hf₁ : ContDiff ℝ ∞ f₁) (A : R n ≃L[ℝ] R n) {ε : ℝ} (hε : ε ≠ 0) (x : R n) (i j : Fin n) :
    pseudoPhi q_plus q_minus (fun z => ε • f₁ (ε⁻¹ • A.symm z)) x i j =
      ∑ a : Fin n, ∑ b : Fin n,
        A.symm (basisVector i) a * A.symm (basisVector j) b *
          pseudoPhi q_plus q_minus f₁ (ε⁻¹ • A.symm x) a b := by
  let L_in : R n →L[ℝ] R n := ε⁻¹ • (A.symm : R n →L[ℝ] R n)
  let L_out : R (q_plus + q_minus) →L[ℝ] R (q_plus + q_minus) :=
    ε • ContinuousLinearMap.id ℝ (R (q_plus + q_minus))
  have hcomp : (fun z => ε • f₁ (ε⁻¹ • A.symm z)) = L_out ∘ f₁ ∘ L_in := rfl
  have hfd : fderiv ℝ (fun z => ε • f₁ (ε⁻¹ • A.symm z)) x =
      L_out.comp ((fderiv ℝ f₁ (L_in x)).comp L_in) := by
    rw [hcomp]
    have h1 := (hf₁.differentiable (by simp) (L_in x)).hasFDerivAt.comp x L_in.hasFDerivAt
    exact (L_out.hasFDerivAt.comp x h1).fderiv
  have hvec (k : Fin n) (r : Fin (q_plus + q_minus)) :
      fderiv ℝ (fun z => ε • f₁ (ε⁻¹ • A.symm z)) x (basisVector k) r =
        fderiv ℝ f₁ (ε⁻¹ • A.symm x) (A.symm (basisVector k)) r := by
    rw [hfd]
    change ε * fderiv ℝ f₁ (ε⁻¹ • A.symm x) (ε⁻¹ • A.symm (basisVector k)) r = _
    rw [map_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hε, one_mul]
  change ∑ r : Fin (q_plus + q_minus),
    signature q_plus q_minus r *
      fderiv ℝ (fun z => ε • f₁ (ε⁻¹ • A.symm z)) x (basisVector i) r *
      fderiv ℝ (fun z => ε • f₁ (ε⁻¹ • A.symm z)) x (basisVector j) r = _
  simp_rw [hvec]
  trans ∑ r : Fin (q_plus + q_minus), ∑ a : Fin n, ∑ b : Fin n,
      (A.symm (basisVector i) a * A.symm (basisVector j) b) *
        (signature q_plus q_minus r *
          fderiv ℝ f₁ (ε⁻¹ • A.symm x) (basisVector a) r *
          fderiv ℝ f₁ (ε⁻¹ • A.symm x) (basisVector b) r)
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [LocalEmbed.clm_apply_coord_sum (fderiv ℝ f₁ (ε⁻¹ • A.symm x)) (A.symm (basisVector i)) r,
      LocalEmbed.clm_apply_coord_sum (fderiv ℝ f₁ (ε⁻¹ • A.symm x)) (A.symm (basisVector j)) r,
      mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum]
    rfl

/-- Signature-sharp local `C^∞` pseudo-Riemannian embedding: given any
`RegularPseudoFlatGerm p m q_plus q_minus`, every smooth pseudo-Riemannian
metric germ of signature `(p, m)` embeds locally into `ℝ^{q_plus, q_minus}`. -/
theorem local_pseudo_embedding_of_flat_germ {p m q_plus q_minus : ℕ}
    (hf : RegularPseudoFlatGerm p m q_plus q_minus)
    {g : R (p + m) → Mat (p + m)} (hg : PseudoRiemannianAt g 0) :
    LocalPseudoEmbedding g q_plus q_minus := by
  obtain ⟨f₀, r₀, hr₀, hf₀_sm, hf₀_flat, k, S, hdom⟩ := hf
  obtain ⟨A, hA_diag⟩ := hg.2
  obtain ⟨Ug, hUg_open, hUg_0, hUg_cd⟩ := hg.1.1
  let g₁ : R (p + m) → Mat (p + m) := fun y i j =>
    ∑ a : Fin (p + m), ∑ b : Fin (p + m),
      A (basisVector i) a * A (basisVector j) b * g (A y) a b
  have hg₁_reg : Reg g₁ 0 := by
    have hpre : A ⁻¹' Ug ∈ 𝓝 (0 : R (p + m)) :=
      (hUg_open.preimage A.continuous).mem_nhds (by simpa [map_zero] using hUg_0)
    filter_upwards [hpre] with y hy
    refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
    refine ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => ?_
    refine contDiffAt_const.mul ?_
    have hcomp : ContDiffAt ℝ ∞ (fun z => g (A z)) y :=
      (hUg_cd.contDiffAt (hUg_open.mem_nhds hy)).comp y A.contDiff.contDiffAt
    have hcomp_a : ContDiffAt ℝ ∞ (fun z => g (A z) a) y :=
      (contDiff_apply ℝ (fun _ : Fin (p + m) => R (p + m)) a).contDiffAt.comp y hcomp
    exact (contDiff_apply ℝ (fun _ : Fin (p + m) => ℝ) b).contDiffAt.comp y hcomp_a
  have hg₁_0 : g₁ 0 = pseudoFlatMatrix p m := by
    funext i j; simp only [g₁, map_zero]; exact hA_diag i j
  have hg₁_symm : ∀ᶠ y in 𝓝 (0 : R (p + m)), ∀ i j, g₁ y i j = g₁ y j i := by
    have hcont : ContinuousAt (fun y : R (p + m) => A y) 0 := A.continuous.continuousAt
    have hpre : ∀ᶠ y in 𝓝 (0 : R (p + m)), ∀ a b, g (A y) a b = g (A y) b a := by
      have hmem : (fun y : R (p + m) => A y) ⁻¹' {z | ∀ a b, g z a b = g z b a} ∈ 𝓝 0 := by
        apply hcont.preimage_mem_nhds; rw [map_zero]; exact hg.1.2
      exact hmem
    filter_upwards [hpre] with y hy i j
    simp only [g₁]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    rw [hy a b]; ring
  let K : Set (R (p + m)) := closedBall 0 (r₀ / 2)
  let L : Set (R (p + m)) := closedBall 0 r₀
  have hKL : K ⊆ interior L := by
    intro y hy
    exact interior_maximal Metric.ball_subset_closedBall isOpen_ball
      (Metric.closedBall_subset_ball (by linarith) hy)
  obtain ⟨η, hη, hloc⟩ := genLocalized (pseudoMachine S) (m := k + 1) le_rfl
    (isCompact_closedBall 0 (r₀ / 2)) (isCompact_closedBall 0 r₀) hKL
    (fun _ _ => Reg.of_global hf₀_sm) hdom (r := 1) zero_lt_one
  obtain ⟨ρs, hρs, hsymm_ball⟩ := Metric.mem_nhds_iff.mp hg₁_symm
  let χs : ContDiffBump (0 : R (p + m)) := ⟨ρs / 4, ρs / 2, by linarith, by linarith⟩
  let h : R (p + m) → Mat (p + m) := fun y => χs y • (g₁ y - pseudoFlatMatrix p m)
  have hh_reg : Reg h 0 := by
    filter_upwards [hg₁_reg] with y hy
    exact χs.contDiff.contDiffAt.smul (hy.sub contDiffAt_const)
  have hh0 : h 0 = 0 := by simp [h, hg₁_0]
  have hh_symm (y : R (p + m)) (i j : Fin (p + m)) : h y i j = h y j i := by
    by_cases hy : y ∈ ball (0 : R (p + m)) ρs
    · have h1 := hsymm_ball hy i j
      have h2 : pseudoFlatMatrix p m i j = pseudoFlatMatrix p m j i := by
        unfold pseudoFlatMatrix
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      change χs y * (g₁ y i j - pseudoFlatMatrix p m i j) =
        χs y * (g₁ y j i - pseudoFlatMatrix p m j i)
      rw [h1, h2]
    · have hnot : y ∉ Function.support χs := by
        rw [χs.support_eq]; intro hm; dsimp only [χs] at hm
        exact hy (Metric.ball_subset_ball (by linarith) hm)
      simp only [Function.mem_support, not_not] at hnot
      simp [h, hnot]
  obtain ⟨ε, e, hε_pos, he_sm, he_off, he_small, he_eq, he_mult⟩ :=
    LocalEmbed.small_bump_rescale hh_reg hh0 hr₀ (loss (k + 1)) hη
  have he_symm (y : R (p + m)) (i j : Fin (p + m)) : e y i j = e y j i := by
    obtain ⟨c, hc⟩ := he_mult y
    rw [hc]; change c * h (ε • y) i j = c * h (ε • y) j i; rw [hh_symm]
  have hzero_ctrl : ∀ y ∈ L, Control (loss (k + 1)) (f₀ - f₀) y η := by
    intro y _
    rw [sub_self, control_iff, jet_zero (Eventually.of_forall fun _ => rfl), norm_zero]
    exact le_of_lt hη
  obtain ⟨u, hu_sm, _, _, hphi_eq⟩ :=
    hloc (fun _ _ => Reg.of_global hf₀_sm) hzero_ctrl he_sm he_symm he_off he_small
  let f₁ : R (p + m) → R (q_plus + q_minus) := f₀ + u
  have hf₁_sm : ContDiff ℝ ∞ f₁ := hf₀_sm.add hu_sm
  let F : R (p + m) → R (q_plus + q_minus) := fun x => ε • f₁ (ε⁻¹ • A.symm x)
  have hF_sm : ContDiff ℝ ∞ F :=
    (ε • ContinuousLinearMap.id ℝ (R (q_plus + q_minus))).contDiff.comp
      (hf₁_sm.comp (ε⁻¹ • (A.symm : R (p + m) →L[ℝ] R (p + m))).contDiff)
  let r₁ : ℝ := min (ε * (r₀ / 4)) (ρs / 4) / (‖(A.symm : R (p + m) →L[ℝ] R (p + m))‖ + 1)
  have hr₁_pos : 0 < r₁ := by
    unfold r₁
    have h1 : 0 < min (ε * (r₀ / 4)) (ρs / 4) := lt_min (by positivity) (by linarith)
    have h2 : 0 < ‖(A.symm : R (p + m) →L[ℝ] R (p + m))‖ + 1 := by positivity
    exact div_pos h1 h2
  have hphi_F (x : R (p + m)) (hx : x ∈ ball (0 : R (p + m)) r₁) :
      pseudoPhi q_plus q_minus F x = g x := by
    have hx_norm : ‖x‖ < r₁ := by simpa [mem_ball_zero_iff] using hx
    have hAx_lt : ‖A.symm x‖ < min (ε * (r₀ / 4)) (ρs / 4) := by
      have h1 : ‖A.symm x‖ ≤ ‖(A.symm : R (p + m) →L[ℝ] R (p + m))‖ * ‖x‖ :=
        (A.symm : R (p + m) →L[ℝ] R (p + m)).le_opNorm x
      have h2 : ‖(A.symm : R (p + m) →L[ℝ] R (p + m))‖ * ‖x‖ <
          (‖(A.symm : R (p + m) →L[ℝ] R (p + m))‖ + 1) * r₁ := by
        calc
          ‖(A.symm : R (p + m) →L[ℝ] R (p + m))‖ * ‖x‖
            ≤ (‖(A.symm : R (p + m) →L[ℝ] R (p + m))‖ + 1) * ‖x‖ :=
              mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x)
          _ < (‖(A.symm : R (p + m) →L[ℝ] R (p + m))‖ + 1) * r₁ :=
              mul_lt_mul_of_pos_left hx_norm (by positivity)
      have h3 : (‖(A.symm : R (p + m) →L[ℝ] R (p + m))‖ + 1) * r₁ =
          min (ε * (r₀ / 4)) (ρs / 4) := mul_div_cancel₀ _ (by positivity)
      linarith
    have hy_mem4 : ε⁻¹ • A.symm x ∈ closedBall (0 : R (p + m)) (r₀ / 4) := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε_pos)]
      have hle : ‖A.symm x‖ ≤ ε * (r₀ / 4) := le_of_lt (lt_of_lt_of_le hAx_lt (min_le_left _ _))
      calc
        ε⁻¹ * ‖A.symm x‖ ≤ ε⁻¹ * (ε * (r₀ / 4)) :=
          mul_le_mul_of_nonneg_left hle (le_of_lt (inv_pos.mpr hε_pos))
        _ = r₀ / 4 := by field_simp
    have hy_mem0 : ε⁻¹ • A.symm x ∈ closedBall (0 : R (p + m)) r₀ :=
      Metric.closedBall_subset_closedBall (by linarith) hy_mem4
    have hAx_mem_s : A.symm x ∈ closedBall (0 : R (p + m)) (ρs / 4) := by
      rw [mem_closedBall_zero_iff]
      exact le_of_lt (lt_of_lt_of_le hAx_lt (min_le_right _ _))
    have hphi_y : pseudoPhi q_plus q_minus f₁ (ε⁻¹ • A.symm x) = g₁ (A.symm x) := by
      have h1 := congrFun hphi_eq (ε⁻¹ • A.symm x)
      simp only [Pi.add_apply] at h1
      change pseudoPhi q_plus q_minus f₁ (ε⁻¹ • A.symm x) =
        pseudoPhi q_plus q_minus f₀ (ε⁻¹ • A.symm x) + e (ε⁻¹ • A.symm x) at h1
      rw [hf₀_flat _ hy_mem0, he_eq _ hy_mem4, smul_inv_smul₀ (ne_of_gt hε_pos)] at h1
      have hχ1 : χs (A.symm x) = 1 := χs.one_of_mem_closedBall hAx_mem_s
      simp only [h, hχ1, one_smul, add_sub_cancel] at h1
      exact h1
    funext i j
    rw [pseudoPhi_rescale_linear hf₁_sm A (ne_of_gt hε_pos) x i j, hphi_y]
    have hAA (k : Fin (p + m)) (c : Fin (p + m)) :
        ∑ a : Fin (p + m), A.symm (basisVector k) a * A (basisVector a) c =
          if c = k then 1 else 0 := by
      have hsum : (∑ a : Fin (p + m), A.symm (basisVector k) a * A (basisVector a) c) =
          A (A.symm (basisVector k)) c :=
        (LocalEmbed.clm_apply_coord_sum (A : R (p + m) →L[ℝ] R (p + m))
          (A.symm (basisVector k)) c).symm
      rw [hsum, A.apply_symm_apply]
      simp [basisVector, Pi.single_apply]
    simp only [g₁, A.apply_symm_apply]
    calc
      ∑ a, ∑ b, A.symm (basisVector i) a * A.symm (basisVector j) b *
          ∑ c, ∑ d, A (basisVector a) c * A (basisVector b) d * g x c d
        = ∑ c, ∑ d,
            (∑ a, A.symm (basisVector i) a * A (basisVector a) c) *
            (∑ b, A.symm (basisVector j) b * A (basisVector b) d) * g x c d := by
            trans ∑ a, ∑ b, ∑ c, ∑ d,
                (A.symm (basisVector i) a * A (basisVector a) c) *
                (A.symm (basisVector j) b * A (basisVector b) d) * g x c d
            · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun d _ => by ring
            · trans ∑ c, ∑ d, ∑ a, ∑ b,
                  (A.symm (basisVector i) a * A (basisVector a) c) *
                  (A.symm (basisVector j) b * A (basisVector b) d) * g x c d
              · calc
                  ∑ a, ∑ b, ∑ c, ∑ d,
                      (A.symm (basisVector i) a * A (basisVector a) c) *
                      (A.symm (basisVector j) b * A (basisVector b) d) * g x c d
                    = ∑ a, ∑ c, ∑ b, ∑ d,
                        (A.symm (basisVector i) a * A (basisVector a) c) *
                        (A.symm (basisVector j) b * A (basisVector b) d) * g x c d :=
                        Finset.sum_congr rfl fun a _ => Finset.sum_comm
                  _ = ∑ c, ∑ a, ∑ b, ∑ d,
                        (A.symm (basisVector i) a * A (basisVector a) c) *
                        (A.symm (basisVector j) b * A (basisVector b) d) * g x c d :=
                        Finset.sum_comm
                  _ = ∑ c, ∑ a, ∑ d, ∑ b,
                        (A.symm (basisVector i) a * A (basisVector a) c) *
                        (A.symm (basisVector j) b * A (basisVector b) d) * g x c d :=
                        Finset.sum_congr rfl fun c _ =>
                          Finset.sum_congr rfl fun a _ => Finset.sum_comm
                  _ = ∑ c, ∑ d, ∑ a, ∑ b,
                        (A.symm (basisVector i) a * A (basisVector a) c) *
                        (A.symm (basisVector j) b * A (basisVector b) d) * g x c d :=
                        Finset.sum_congr rfl fun c _ => Finset.sum_comm
              · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
                rw [Finset.sum_mul, Finset.sum_mul]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ c, ∑ d, (if c = i then (1 : ℝ) else 0) * (if d = j then (1 : ℝ) else 0) * g x c d := by
            simp_rw [hAA]
      _ = g x i j := by
            rw [Finset.sum_eq_single i]
            · rw [Finset.sum_eq_single j]
              · simp
              · intro d _ hdj; simp [hdj]
              · intro hj; exact (hj (Finset.mem_univ _)).elim
            · intro c _ hci; exact Finset.sum_eq_zero fun d _ => by simp [hci]
            · intro hi; exact (hi (Finset.mem_univ _)).elim
  -- Nondegeneracy of `pseudoFlatMatrix p m` implies `fderiv ℝ F 0` is injective!
  have hinj0 : Function.Injective (fderiv ℝ F 0) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hbilin (w : R (p + m)) :
        ∑ a : Fin (p + m), ∑ b : Fin (p + m), v a * w b * g 0 a b = 0 := by
      have hphi0 : pseudoPhi q_plus q_minus F 0 = g 0 := hphi_F 0 (Metric.mem_ball_self hr₁_pos)
      rw [← hphi0]
      have hsum : ∑ a : Fin (p + m), ∑ b : Fin (p + m),
          v a * w b * pseudoPhi q_plus q_minus F 0 a b =
          ∑ r : Fin (q_plus + q_minus),
            signature q_plus q_minus r * fderiv ℝ F 0 v r * fderiv ℝ F 0 w r := by
        simp_rw [LocalEmbed.clm_apply_coord_sum (fderiv ℝ F 0) v,
          LocalEmbed.clm_apply_coord_sum (fderiv ℝ F 0) w]
        trans ∑ a, ∑ b, ∑ r,
            signature q_plus q_minus r * (v a * fderiv ℝ F 0 (basisVector a) r) *
              (w b * fderiv ℝ F 0 (basisVector b) r)
        · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          change v a * w b * (∑ r, signature q_plus q_minus r *
            fderiv ℝ F 0 (basisVector a) r * fderiv ℝ F 0 (basisVector b) r) = _
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ => by ring
        · trans ∑ r, ∑ a, ∑ b,
              signature q_plus q_minus r * (v a * fderiv ℝ F 0 (basisVector a) r) *
                (w b * fderiv ℝ F 0 (basisVector b) r)
          · calc
              ∑ a, ∑ b, ∑ r, signature q_plus q_minus r * (v a * fderiv ℝ F 0 (basisVector a) r) *
                  (w b * fderiv ℝ F 0 (basisVector b) r)
                = ∑ a, ∑ r, ∑ b, signature q_plus q_minus r * (v a * fderiv ℝ F 0 (basisVector a) r) *
                    (w b * fderiv ℝ F 0 (basisVector b) r) :=
                    Finset.sum_congr rfl fun a _ => Finset.sum_comm
              _ = ∑ r, ∑ a, ∑ b, signature q_plus q_minus r * (v a * fderiv ℝ F 0 (basisVector a) r) *
                    (w b * fderiv ℝ F 0 (basisVector b) r) := Finset.sum_comm
          · refine Finset.sum_congr rfl fun r _ => ?_
            rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun b _ => by ring
      rw [hsum, hv]; simp
    let u₀ : R (p + m) := A.symm v
    have hu₀_zero : u₀ = 0 := by
      funext j
      have h1 := hbilin (A (basisVector j))
      have hv_eq : v = ∑ i : Fin (p + m), u₀ i • A (basisVector i) := by
        have hAeq : A u₀ = v := A.apply_symm_apply v
        rw [← hAeq]
        conv_lhs => rw [LocalEmbed.eq_sum_basisVector u₀]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => map_smul A _ _
      have hexp : ∑ a, ∑ b, v a * A (basisVector j) b * g 0 a b =
          ∑ i : Fin (p + m), u₀ i * pseudoFlatMatrix p m i j := by
        conv_lhs => rw [hv_eq]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        trans ∑ a, ∑ b, ∑ i, u₀ i * (A (basisVector i) a * A (basisVector j) b * g 0 a b)
        · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
        · trans ∑ i, ∑ a, ∑ b, u₀ i * (A (basisVector i) a * A (basisVector j) b * g 0 a b)
          · calc
              ∑ a, ∑ b, ∑ i, u₀ i * (A (basisVector i) a * A (basisVector j) b * g 0 a b)
                = ∑ a, ∑ i, ∑ b, u₀ i * (A (basisVector i) a * A (basisVector j) b * g 0 a b) :=
                    Finset.sum_congr rfl fun a _ => Finset.sum_comm
              _ = ∑ i, ∑ a, ∑ b, u₀ i * (A (basisVector i) a * A (basisVector j) b * g 0 a b) :=
                    Finset.sum_comm
          · refine Finset.sum_congr rfl fun i _ => ?_
            have hsum_b : ∑ a, ∑ b, u₀ i * (A (basisVector i) a * A (basisVector j) b * g 0 a b) =
                u₀ i * ∑ a, ∑ b, A (basisVector i) a * A (basisVector j) b * g 0 a b := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
            rw [hsum_b, hA_diag i j]
      rw [hexp] at h1
      rw [Finset.sum_eq_single j] at h1
      · simp only [pseudoFlatMatrix, ↓reduceIte] at h1
        have hsig_ne : signature p m j ≠ 0 := by
          unfold signature; split_ifs <;> norm_num
        exact (mul_eq_zero.mp h1).resolve_right hsig_ne
      · intro i _ hij; simp [pseudoFlatMatrix, hij]
      · intro hj; exact (hj (Finset.mem_univ _)).elim
    have hAv : A u₀ = v := A.apply_symm_apply v
    rw [hu₀_zero, map_zero] at hAv
    exact hAv.symm
  obtain ⟨r₂, hr₂_pos, hInj, hImm⟩ := LocalEmbed.local_inj_immersion_of_fderiv_inj hF_sm hinj0
  refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, F, hF_sm,
    hInj.mono (Metric.ball_subset_ball (min_le_right _ _)),
    fun x hx => hImm x (Metric.ball_subset_ball (min_le_right _ _) hx),
    fun x hx => hphi_F x (Metric.ball_subset_ball (min_le_left _ _) hx)⟩

-- ============================================================================
-- Part 3: Unconditional Isotropic Doubling (Global on Compact M & Local on ℝⁿ)
-- ============================================================================

/-- Trivial empty Whitney window on any manifold `M`. -/
def emptyWindow (n : ℕ) (M : Type) [Nonempty M] [TopologicalSpace M] [ChartedSpace (R n) M] :
    Window n M where
  order := 0
  chart := fun _ => ⟨chartAt (R n) (Classical.arbitrary M), chart_mem_atlas (R n) _⟩
  K := fun _ => ∅
  compact := fun _ => isCompact_empty
  inside := fun _ => empty_subset _
  localFinite := fun _ => ⟨univ, univ_mem, by simp⟩
  eps := fun _ => 1
  pos := fun _ => zero_lt_one

/-- Smoothness of `metric f` for any `SmoothMap n f`. -/
lemma smoothTensor_metric {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    [IsManifold 𝓘(ℝ, R n) ∞ M] {f : M → R q} (hf : SmoothMap n f) :
    SmoothTensor (n := n) (metric f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c
    refine contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => ?_
    refine ContDiffOn.sum fun r _ => ?_
    have hpart (k : Fin n) : ContDiffOn ℝ ∞ (fun x => partialMap f c x k r) c.val.target := by
      have h1 : ContDiffOn ℝ ∞ (fderiv ℝ (localMap f c)) c.val.target :=
        (hf c).fderiv_of_isOpen c.val.open_target (by simp)
      have h2 := (ContinuousLinearMap.apply ℝ (R q) (basisVector k)).contDiff.comp_contDiffOn h1
      exact (contDiff_apply ℝ (fun _ : Fin q => ℝ) r).comp_contDiffOn h2
    exact (hpart i).mul (hpart j)
  · intro c x _ i j
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · intro c d x hx hxd i j
    have htr : localMap f c =ᶠ[𝓝 x] localMap f d ∘ (d.val ∘ c.val.symm) := by
      have hmem : x ∈ c.val.target ∩ c.val.symm ⁻¹' d.val.source := ⟨hx, hxd⟩
      have hopen2 : IsOpen (c.val.target ∩ c.val.symm ⁻¹' d.val.source) :=
        c.val.continuousOn_invFun.isOpen_inter_preimage c.val.open_target d.val.open_source
      filter_upwards [hopen2.mem_nhds hmem] with y hy
      simp only [localMap, Function.comp_apply, d.val.left_inv hy.2]
    have hdiff_d : DifferentiableAt ℝ (localMap f d) (d.val (c.val.symm x)) :=
      ((hf d).contDiffAt (d.val.open_target.mem_nhds (d.val.map_source hxd))).differentiableAt
        (by simp)
    have hdiff_tr : DifferentiableAt ℝ (d.val ∘ c.val.symm) x := by
      have hsm : ContDiffAt ℝ ∞ (c.val.symm.trans d.val) x := by
        have hcomp := (contDiffGroupoid ∞ 𝓘(ℝ, R n)).compatible c.property d.property
        have hmem_src : x ∈ (c.val.symm.trans d.val).source := ⟨hx, hxd⟩
        have hcd : ContDiffOn ℝ ∞ (c.val.symm.trans d.val) (c.val.symm.trans d.val).source := by
          simpa [contDiffPregroupoid] using hcomp.1
        exact hcd.contDiffAt ((c.val.symm.trans d.val).open_source.mem_nhds hmem_src)
      exact hsm.differentiableAt (by simp)
    have hchain (k : Fin n) (r : Fin q) :
        partialMap f c x k r = ∑ a : Fin n, J c d x k a * partialMap f d (d.val (c.val.symm x)) a r := by
      unfold partialMap
      rw [htr.fderiv_eq]
      have hc := (hdiff_d.hasFDerivAt.comp x hdiff_tr.hasFDerivAt).fderiv
      change fderiv ℝ (localMap f d ∘ (d.val ∘ c.val.symm)) x (basisVector k) r = _
      rw [hc]
      exact LocalEmbed.clm_apply_coord_sum (fderiv ℝ (localMap f d) (d.val (c.val.symm x)))
        (fderiv ℝ (d.val ∘ c.val.symm) x (basisVector k)) r
    change ∑ r : Fin q, partialMap f c x i r * partialMap f c x j r = _
    simp_rw [hchain]
    trans ∑ r : Fin q, ∑ a : Fin n, ∑ b : Fin n,
        (J c d x i a * J c d x j b) *
          (partialMap f d (d.val (c.val.symm x)) a r * partialMap f d (d.val (c.val.symm x)) b r)
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.mul_sum]
      rfl

/-- Linear combinations of `SmoothTensor`s are `SmoothTensor`s. -/
lemma smoothTensor_add_smul {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {g₁ g₂ : Tensors n M} (h₁ : SmoothTensor g₁) (h₂ : SmoothTensor g₂) (c : ℝ) :
    SmoothTensor (fun ch x => g₁ ch x + c • g₂ ch x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ch
    exact (h₁.1 ch).add ((contDiffOn_const (c := c)).smul (h₂.1 ch))
  · intro ch x hx i j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h₁.2.1 ch x hx i j, h₂.2.1 ch x hx i j]
  · intro ch d x hx hxd i j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [h₁.2.2 ch d x hx hxd i j, h₂.2.2 ch d x hx hxd i j, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => by ring

/-- Splitting a `Fin (q + q)` sum with `signature q q` into `+` first half minus second half. -/
lemma sum_signature_double {q : ℕ} (a b : Fin q → ℝ) :
    ∑ r : Fin (q + q), signature q q r *
        (if h : r.val < q then a ⟨r.val, h⟩ else b ⟨r.val - q, by omega⟩) *
        (if h : r.val < q then a ⟨r.val, h⟩ else b ⟨r.val - q, by omega⟩) =
      (∑ r : Fin q, a r * a r) - (∑ r : Fin q, b r * b r) := by
  rw [Fin.sum_univ_add]
  have h1 : (∑ r : Fin q, signature q q (Fin.castAdd q r) *
      (if h : (Fin.castAdd q r).val < q then a ⟨(Fin.castAdd q r).val, h⟩
        else b ⟨(Fin.castAdd q r).val - q, by omega⟩) *
      (if h : (Fin.castAdd q r).val < q then a ⟨(Fin.castAdd q r).val, h⟩
        else b ⟨(Fin.castAdd q r).val - q, by omega⟩)) = ∑ r : Fin q, a r * a r := by
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [signature, Fin.val_castAdd, r.isLt, ↓reduceIte, ↓reduceDIte, one_mul, Fin.eta]
  have h2 : (∑ r : Fin q, signature q q (Fin.natAdd q r) *
      (if h : (Fin.natAdd q r).val < q then a ⟨(Fin.natAdd q r).val, h⟩
        else b ⟨(Fin.natAdd q r).val - q, by omega⟩) *
      (if h : (Fin.natAdd q r).val < q then a ⟨(Fin.natAdd q r).val, h⟩
        else b ⟨(Fin.natAdd q r).val - q, by omega⟩)) = -(∑ r : Fin q, b r * b r) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hnot : ¬(q + r.val < q) := by omega
    simp only [signature, Fin.val_natAdd, hnot, ↓reduceIte, ↓reduceDIte]
    have hidx : (⟨q + r.val - q, by omega⟩ : Fin q) = r := by ext; simp
    rw [hidx]; ring
  rw [h1, h2, sub_eq_add_neg]

/-- Bilinear version of `sum_signature_double`. -/
lemma sum_signature_double_bilin {q : ℕ} (a₁ a₂ b₁ b₂ : Fin q → ℝ) :
    ∑ r : Fin (q + q), signature q q r *
        (if h : r.val < q then a₁ ⟨r.val, h⟩ else b₁ ⟨r.val - q, by omega⟩) *
        (if h : r.val < q then a₂ ⟨r.val, h⟩ else b₂ ⟨r.val - q, by omega⟩) =
      (∑ r : Fin q, a₁ r * a₂ r) - (∑ r : Fin q, b₁ r * b₂ r) := by
  rw [Fin.sum_univ_add]
  have h1 : (∑ r : Fin q, signature q q (Fin.castAdd q r) *
      (if h : (Fin.castAdd q r).val < q then a₁ ⟨(Fin.castAdd q r).val, h⟩
        else b₁ ⟨(Fin.castAdd q r).val - q, by omega⟩) *
      (if h : (Fin.castAdd q r).val < q then a₂ ⟨(Fin.castAdd q r).val, h⟩
        else b₂ ⟨(Fin.castAdd q r).val - q, by omega⟩)) = ∑ r : Fin q, a₁ r * a₂ r := by
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [signature, Fin.val_castAdd, r.isLt, ↓reduceIte, ↓reduceDIte, one_mul, Fin.eta]
  have h2 : (∑ r : Fin q, signature q q (Fin.natAdd q r) *
      (if h : (Fin.natAdd q r).val < q then a₁ ⟨(Fin.natAdd q r).val, h⟩
        else b₁ ⟨(Fin.natAdd q r).val - q, by omega⟩) *
      (if h : (Fin.natAdd q r).val < q then a₂ ⟨(Fin.natAdd q r).val, h⟩
        else b₂ ⟨(Fin.natAdd q r).val - q, by omega⟩)) = -(∑ r : Fin q, b₁ r * b₂ r) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hnot : ¬(q + r.val < q) := by omega
    simp only [signature, Fin.val_natAdd, hnot, ↓reduceIte, ↓reduceDIte]
    have hidx : (⟨q + r.val - q, by omega⟩ : Fin q) = r := by ext; simp
    rw [hidx]; ring
  rw [h1, h2, sub_eq_add_neg]

/-- Double two maps `f₁, f₀ : M → R q` into `R (q + q)` scaled by `ε⁻¹`. -/
def doubleMap {α : Type*} {q : ℕ} (ε : ℝ) (f₁ f₀ : α → R q) (p : α) : R (q + q) :=
  fun r => if h : r.val < q then ε⁻¹ * f₁ p ⟨r.val, h⟩ else ε⁻¹ * f₀ p ⟨r.val - q, by omega⟩

lemma doubleMap_smooth {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (ε : ℝ) {f₁ f₀ : M → R q} (h₁ : SmoothMap n f₁) (h₀ : SmoothMap n f₀) :
    SmoothMap n (doubleMap ε f₁ f₀) := by
  intro c
  refine contDiffOn_pi.mpr fun r => ?_
  by_cases hr : r.val < q
  · have hfn : (fun x => localMap (doubleMap ε f₁ f₀) c x r) =
        fun x => ε⁻¹ * localMap f₁ c x ⟨r.val, hr⟩ := by
      funext x; simp [localMap, doubleMap, hr]
    rw [hfn]
    exact contDiffOn_const.mul ((contDiff_apply ℝ (fun _ : Fin q => ℝ) ⟨r.val, hr⟩).comp_contDiffOn (h₁ c))
  · have hfn : (fun x => localMap (doubleMap ε f₁ f₀) c x r) =
        fun x => ε⁻¹ * localMap f₀ c x ⟨r.val - q, by omega⟩ := by
      funext x; simp [localMap, doubleMap, hr]
    rw [hfn]
    exact contDiffOn_const.mul
      ((contDiff_apply ℝ (fun _ : Fin q => ℝ) ⟨r.val - q, by omega⟩).comp_contDiffOn (h₀ c))

lemma doubleMap_partial {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (ε : ℝ) {f₁ f₀ : M → R q} (h₁ : SmoothMap n f₁) (h₀ : SmoothMap n f₀)
    (c : Chart n M) {x : R n} (hx : x ∈ c.val.target) (i : Fin n) (r : Fin (q + q)) :
    partialMap (doubleMap ε f₁ f₀) c x i r =
      if h : r.val < q then ε⁻¹ * partialMap f₁ c x i ⟨r.val, h⟩
      else ε⁻¹ * partialMap f₀ c x i ⟨r.val - q, by omega⟩ := by
  have hsm := doubleMap_smooth ε h₁ h₀ c
  have hproj : partialMap (doubleMap ε f₁ f₀) c x i r =
      fderiv ℝ (fun y => localMap (doubleMap ε f₁ f₀) c y r) x (basisVector i) := by
    have hd := (hsm.contDiffAt (c.val.open_target.mem_nhds hx)).differentiableAt (by simp)
    have hp := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (q + q) => ℝ) r).hasFDerivAt.comp
      x hd.hasFDerivAt).fderiv
    exact (congrArg (fun L : R n →L[ℝ] ℝ => L (basisVector i)) hp).symm
  rw [hproj]
  by_cases hr : r.val < q
  · simp only [hr, ↓reduceDIte]
    have hfn : (fun y => localMap (doubleMap ε f₁ f₀) c y r) =
        fun y => ε⁻¹ * localMap f₁ c y ⟨r.val, hr⟩ := by
      funext y; simp [localMap, doubleMap, hr]
    rw [hfn]
    have hd := ((h₁ c).contDiffAt (c.val.open_target.mem_nhds hx)).differentiableAt (by simp)
    have hcoord : HasFDerivAt (fun y => ε⁻¹ * localMap f₁ c y ⟨r.val, hr⟩)
        (ε⁻¹ • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ)
          ⟨r.val, hr⟩).comp (fderiv ℝ (localMap f₁ c) x))) x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) ⟨r.val, hr⟩).hasFDerivAt.comp
        x hd.hasFDerivAt).const_mul ε⁻¹
    rw [hcoord.fderiv]
    rfl
  · simp only [hr, ↓reduceDIte]
    have hfn : (fun y => localMap (doubleMap ε f₁ f₀) c y r) =
        fun y => ε⁻¹ * localMap f₀ c y ⟨r.val - q, by omega⟩ := by
      funext y; simp [localMap, doubleMap, hr]
    rw [hfn]
    have hd := ((h₀ c).contDiffAt (c.val.open_target.mem_nhds hx)).differentiableAt (by simp)
    have hcoord : HasFDerivAt (fun y => ε⁻¹ * localMap f₀ c y ⟨r.val - q, by omega⟩)
        (ε⁻¹ • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ)
          ⟨r.val - q, by omega⟩).comp (fderiv ℝ (localMap f₀ c) x))) x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ)
        ⟨r.val - q, by omega⟩).hasFDerivAt.comp x hd.hasFDerivAt).const_mul ε⁻¹
    rw [hcoord.fderiv]
    rfl

/-- Unconditional global `C^∞` pseudo-Euclidean isometric immersion into `ℝ^{s_n+1, s_n+1}`
for EVERY smooth symmetric 2-tensor `g` on ANY compact smooth `n`-manifold `M` (`n ≥ 1`). -/
theorem global_pseudo_immersion_doubling {n : ℕ} (hn : 0 < n)
    (M : Type) [Nonempty M] [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M]
    {g : Tensors n M} (hg : SmoothTensor g) :
    GlobalPseudoImmersion M g (slots n + 1) (slots n + 1) := by
  let q := slots n + 1
  obtain ⟨U, hGood, _, hOpen⟩ := Gromov.Targets.joint n q hn (Nat.lt_succ_self (slots n)) M
  -- Pick any `f₀ ∈ U` (exists by density of `U` near `0`).
  have hzero_sm : SmoothMap n (fun _ : M => (0 : R q)) := fun _ => contDiffOn_const
  obtain ⟨f₀, hf₀_mem, _⟩ := hGood.2.2 (fun _ => 0) hzero_sm (emptyWindow n M)
  have hf₀_imm : Immersion n f₀ := hGood.1 f₀ hf₀_mem
  obtain ⟨w, hw⟩ := hOpen f₀ hf₀_mem (emptyWindow n M)
  -- Since `M` is compact and `w.K` is locally finite, only finitely many `i : ℕ` have `w.K i ≠ ∅`.
  have hfin : {i : ℕ | (w.K i ∩ (Set.univ : Set M)).Nonempty}.Finite :=
    w.localFinite.finite_nonempty_inter_compact isCompact_univ
  let S : Finset ℕ := hfin.toFinset
  have hmem_S (i : ℕ) (p : M) (hp : p ∈ w.K i) : i ∈ S :=
    hfin.mem_toFinset.mpr ⟨p, hp, trivial⟩
  -- Bound `‖jet w.order (g (w.chart i)) ((w.chart i).val p)‖` on each `i ∈ S`.
  have hbound_i (i : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ w.K i,
      ‖jet w.order (g (w.chart i)) ((w.chart i).val p)‖ ≤ B := by
    have hcomp : IsCompact ((w.chart i).val '' w.K i) :=
      (w.compact i).image_of_continuousOn ((w.chart i).val.continuousOn.mono (w.inside i))
    obtain ⟨B, hB1, hB⟩ := compact_control hcomp (fun x hx => by
      obtain ⟨p, hp, rfl⟩ := hx
      exact (hg.1 (w.chart i)).contDiffAt
        ((w.chart i).val.open_target.mem_nhds ((w.chart i).val.map_source (w.inside i hp)))) w.order
    refine ⟨B, by linarith, fun p hp => ?_⟩
    exact control_iff.mp (hB _ ⟨p, hp, rfl⟩)
  choose Bi hBi_nn hBi using hbound_i
  -- Choose `ε > 0` so `ε ^ 2 * Bi i < w.eps i` for all `i ∈ S`.
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ S, ε ^ 2 * Bi i < w.eps i := by
    let δs : Finset ℝ := S.image (fun i => w.eps i / (Bi i + 1))
    let m : ℝ := if hne : δs.Nonempty then δs.min' hne else 1
    have hm_pos : 0 < m := by
      unfold m
      split_ifs with hne
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem δs hne)
        rw [← hi]
        exact div_pos (w.pos i) (by linarith [hBi_nn i])
      · exact zero_lt_one
    refine ⟨Real.sqrt (m / 2), Real.sqrt_pos.mpr (by linarith), fun i hi => ?_⟩
    have hne : δs.Nonempty := ⟨w.eps i / (Bi i + 1), Finset.mem_image_of_mem _ hi⟩
    have hm_le : m ≤ w.eps i / (Bi i + 1) := by
      unfold m
      simp only [hne, ↓reduceDIte]
      exact Finset.min'_le δs _ (Finset.mem_image_of_mem _ hi)
    rw [Real.sq_sqrt (by linarith)]
    have hlt : m / 2 < w.eps i / (Bi i + 1) := by linarith
    have hBi1 : 0 < Bi i + 1 := by linarith [hBi_nn i]
    calc
      m / 2 * Bi i ≤ m / 2 * (Bi i + 1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ < (w.eps i / (Bi i + 1)) * (Bi i + 1) := mul_lt_mul_of_pos_right hlt hBi1
      _ = w.eps i := div_mul_cancel₀ _ (ne_of_gt hBi1)
  obtain ⟨ε, hε_pos, hε_bound⟩ := hex_eps
  let target : Tensors n M := fun c x => metric f₀ c x + (ε ^ 2) • g c x
  have htarget_sm : SmoothTensor target :=
    smoothTensor_add_smul (smoothTensor_metric hf₀_imm.1) hg (ε ^ 2)
  have htarget_close : Close w (metric f₀) target := by
    intro i p hp
    have hsub_eq : jet w.order (metric f₀ (w.chart i)) ((w.chart i).val p) -
        jet w.order (target (w.chart i)) ((w.chart i).val p) =
        -(ε ^ 2) • jet w.order (g (w.chart i)) ((w.chart i).val p) := by
      have hopen := (w.chart i).val.open_target.mem_nhds ((w.chart i).val.map_source (w.inside i hp))
      have hm_cd : ContDiffAt ℝ ∞ (metric f₀ (w.chart i)) ((w.chart i).val p) :=
        ((smoothTensor_metric hf₀_imm.1).1 (w.chart i)).contDiffAt hopen
      have hg_cd : ContDiffAt ℝ ∞ (g (w.chart i)) ((w.chart i).val p) :=
        (hg.1 (w.chart i)).contDiffAt hopen
      have ht_eq : target (w.chart i) = metric f₀ (w.chart i) + fun y => (ε ^ 2) • g (w.chart i) y := rfl
      rw [ht_eq, jet_add hm_cd (hg_cd.const_smul (ε ^ 2))]
      have hsmul : jet w.order (fun y => (ε ^ 2) • g (w.chart i) y) ((w.chart i).val p) =
          (ε ^ 2) • jet w.order (g (w.chart i)) ((w.chart i).val p) := by
        funext j
        change iteratedFDeriv ℝ j ((ε ^ 2) • g (w.chart i)) ((w.chart i).val p) =
          (ε ^ 2) • iteratedFDeriv ℝ j (g (w.chart i)) ((w.chart i).val p)
        exact iteratedFDeriv_const_smul_apply (hg_cd.of_le (by simp))
      rw [hsmul, sub_add_cancel_left]
      exact (neg_smul (ε ^ 2) (jet w.order (g (w.chart i)) ((w.chart i).val p))).symm
    rw [hsub_eq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (sq_pos_of_pos hε_pos)]
    exact (mul_le_mul_of_nonneg_left (hBi i p hp) (sq_nonneg ε)).trans_lt
      (hε_bound i (hmem_S i p hp))
  obtain ⟨f₁, hf₁_mem, _, hsame⟩ := hw target htarget_sm htarget_close
  have hf₁_imm : Immersion n f₁ := hGood.1 f₁ hf₁_mem
  let F : M → R (q + q) := doubleMap ε f₁ f₀
  refine ⟨F, ?_, ?_⟩
  · -- `Immersion n F`: smooth and injective differential (from `f₀` in the second block!)
    refine ⟨doubleMap_smooth ε hf₁_imm.1 hf₀_imm.1, fun c x hx => ?_⟩
    rw [injective_iff_map_eq_zero]
    intro v hv
    apply hf₀_imm.2 c x hx
    rw [map_zero]
    funext r
    have hv_r : fderiv ℝ (localMap F c) x v ⟨q + r.val, by omega⟩ = 0 := by
      rw [hv]; rfl
    have hcoord : fderiv ℝ (localMap F c) x v ⟨q + r.val, by omega⟩ =
        ε⁻¹ * fderiv ℝ (localMap f₀ c) x v r := by
      rw [LocalEmbed.clm_apply_coord_sum (fderiv ℝ (localMap F c) x) v,
        LocalEmbed.clm_apply_coord_sum (fderiv ℝ (localMap f₀ c) x) v, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hp := doubleMap_partial ε hf₁_imm.1 hf₀_imm.1 c hx i ⟨q + r.val, by omega⟩
      have hnot : ¬(q + r.val < q) := by omega
      simp only [hnot, ↓reduceDIte] at hp
      have hidx : (⟨q + r.val - q, by omega⟩ : Fin q) = r := by ext; simp
      rw [hidx] at hp
      change v i * partialMap (doubleMap ε f₁ f₀) c x i ⟨q + r.val, by omega⟩ =
        ε⁻¹ * (v i * partialMap f₀ c x i r)
      rw [hp]; ring
    rw [hcoord] at hv_r
    exact (mul_eq_zero.mp hv_r).resolve_left (inv_ne_zero (ne_of_gt hε_pos))
  · -- `same (pseudoMetric q q F) g`
    intro c x hx
    funext i j
    change ∑ r : Fin (q + q), signature q q r *
        partialMap (doubleMap ε f₁ f₀) c x i r * partialMap (doubleMap ε f₁ f₀) c x j r = g c x i j
    simp_rw [doubleMap_partial ε hf₁_imm.1 hf₀_imm.1 c hx]
    rw [sum_signature_double_bilin
      (fun r => ε⁻¹ * partialMap f₁ c x i r) (fun r => ε⁻¹ * partialMap f₁ c x j r)
      (fun r => ε⁻¹ * partialMap f₀ c x i r) (fun r => ε⁻¹ * partialMap f₀ c x j r)]
    have h1 : (∑ r : Fin q, (ε⁻¹ * partialMap f₁ c x i r) * (ε⁻¹ * partialMap f₁ c x j r)) =
        (ε ^ 2)⁻¹ * metric f₁ c x i j := by
      change _ = (ε ^ 2)⁻¹ * ∑ r : Fin q, partialMap f₁ c x i r * partialMap f₁ c x j r
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hne : ε ≠ 0 := ne_of_gt hε_pos
      field_simp
    have h2 : (∑ r : Fin q, (ε⁻¹ * partialMap f₀ c x i r) * (ε⁻¹ * partialMap f₀ c x j r)) =
        (ε ^ 2)⁻¹ * metric f₀ c x i j := by
      change _ = (ε ^ 2)⁻¹ * ∑ r : Fin q, partialMap f₀ c x i r * partialMap f₀ c x j r
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hne : ε ≠ 0 := ne_of_gt hε_pos
      field_simp
    rw [h1, h2]
    have hmet := congrFun (congrFun (hsame c hx) i) j
    change metric f₁ c x i j = metric f₀ c x i j + ε ^ 2 * g c x i j at hmet
    rw [hmet]
    have hne : ε ≠ 0 := ne_of_gt hε_pos
    field_simp
    ring

/-- Unconditional local `C^∞` pseudo-Euclidean isometric embedding into `ℝ^{s_n+1, s_n+1}`
for ALL `n ≥ 1` and EVERY smooth symmetric 2-tensor germ `g` near `0 ∈ ℝⁿ`
(Riemannian, Lorentzian, arbitrary signature, or even degenerate/vanishing!). -/
theorem local_pseudo_embedding_doubling {n : ℕ} (hn : 0 < n)
    {g : R n → Mat n} (hg : SymmetricGermAt g 0) :
    LocalPseudoEmbedding g (slots n + 1) (slots n + 1) := by
  let q := slots n + 1
  -- Cut off `g` smoothly inside a small compact ball around `0` where `g` is smooth & symmetric.
  obtain ⟨Ug, hUg_open, hUg_0, hUg_cd⟩ := hg.1
  have hev : ∀ᶠ x in 𝓝 (0 : R n), ContDiffAt ℝ ∞ g x ∧ ∀ i j, g x i j = g x j i :=
    ((hUg_open.eventually_mem hUg_0).mono fun z hz =>
      hUg_cd.contDiffAt (hUg_open.mem_nhds hz)).and hg.2
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hev
  let χ : ContDiffBump (0 : R n) := ⟨ρ / 4, ρ / 2, by linarith, by linarith⟩
  let g_cut : R n → Mat n := fun x => χ x • g x
  have hg_cut_sm : ContDiff ℝ ∞ g_cut := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ closedBall (0 : R n) (ρ / 2)
    · exact χ.contDiff.contDiffAt.smul (hball (Metric.closedBall_subset_ball (by linarith) hx)).1
    · have hzero : g_cut =ᶠ[𝓝 x] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
        have hnot : y ∉ Function.support χ := by
          rw [χ.support_eq]; intro hm; exact hy (Metric.ball_subset_closedBall hm)
        simp only [Function.mem_support, not_not] at hnot
        simp [g_cut, hnot]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  have hg_cut_off : Off (closedBall (0 : R n) (ρ / 2)) g_cut := by
    intro x hx
    have hnot : x ∉ Function.support χ := by
      rw [χ.support_eq]; intro hm; exact hx (Metric.ball_subset_closedBall hm)
    simp only [Function.mem_support, not_not] at hnot
    simp [g_cut, hnot]
  have hg_cut_symm (x : R n) (i j : Fin n) : g_cut x i j = g_cut x j i := by
    by_cases hx : x ∈ closedBall (0 : R n) (ρ / 2)
    · have h1 := (hball (Metric.closedBall_subset_ball (by linarith) hx)).2 i j
      change χ x * g x i j = χ x * g x j i; rw [h1]
    · rw [hg_cut_off x hx]; rfl
  -- View `g_cut` as a `SmoothTensor` on the manifold `M = R n` (whose atlas is `{refl}`).
  have hchart_refl (c : Chart n (R n)) : c.val = OpenPartialHomeomorph.refl (R n) := by
    exact Set.mem_singleton_iff.mp c.property
  let G_tens : Tensors n (R n) := fun _ x => g_cut x
  have hG_sm : SmoothTensor G_tens := by
    refine ⟨fun _ => hg_cut_sm.contDiffOn, fun _ x _ i j => hg_cut_symm x i j, ?_⟩
    intro c d x _ _ i j
    have hJ (k a : Fin n) : J c d x k a = if a = k then 1 else 0 := by
      unfold J
      rw [hchart_refl c, hchart_refl d]
      change fderiv ℝ id x (basisVector k) a = _
      rw [fderiv_id]
      simp [basisVector, Pi.single_apply]
    simp_rw [hJ]
    rw [hchart_refl c, hchart_refl d]
    simp only [OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.refl_symm]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [G_tens]
      · intro b _ hbj; simp [hbj]
      · intro hj; exact (hj (Finset.mem_univ _)).elim
    · intro a _ hai; exact Finset.sum_eq_zero fun b _ => by simp [hai]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  -- Invoke `Gromov.Targets.joint` on `M = R n`.
  obtain ⟨U, hGood, _, hOpen⟩ := Gromov.Targets.joint n q hn (Nat.lt_succ_self (slots n)) (R n)
  have hzero_sm : SmoothMap n (fun _ : R n => (0 : R q)) := fun _ => contDiffOn_const
  obtain ⟨f₀, hf₀_mem, _⟩ := hGood.2.2 (fun _ => 0) hzero_sm (emptyWindow n (R n))
  have hf₀_imm : Immersion n f₀ := hGood.1 f₀ hf₀_mem
  obtain ⟨w, hw⟩ := hOpen f₀ hf₀_mem (emptyWindow n (R n))
  -- Only finitely many `w.K i` meet the compact support `closedBall 0 (ρ / 2)`.
  have hfin : {i : ℕ | (w.K i ∩ closedBall (0 : R n) (ρ / 2)).Nonempty}.Finite :=
    w.localFinite.finite_nonempty_inter_compact (isCompact_closedBall 0 (ρ / 2))
  let S : Finset ℕ := hfin.toFinset
  obtain ⟨B, hB1, hB_ctrl⟩ := compact_control (isCompact_closedBall (0 : R n) (ρ / 2))
    (fun _ _ => hg_cut_sm.contDiffAt) w.order
  have hjet_le (x : R n) : ‖jet w.order g_cut x‖ ≤ B := by
    by_cases hx : x ∈ closedBall (0 : R n) (ρ / 2)
    · exact control_iff.mp (hB_ctrl x hx)
    · rw [jet_zero (hg_cut_off.near isClosed_closedBall hx), norm_zero]; linarith
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ S, ε ^ 2 * B < w.eps i := by
    let δs : Finset ℝ := S.image (fun i => w.eps i / (B + 1))
    let m : ℝ := if hne : δs.Nonempty then δs.min' hne else 1
    have hm_pos : 0 < m := by
      unfold m
      split_ifs with hne
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem δs hne)
        rw [← hi]; exact div_pos (w.pos i) (by linarith)
      · exact zero_lt_one
    refine ⟨Real.sqrt (m / 2), Real.sqrt_pos.mpr (by linarith), fun i hi => ?_⟩
    have hne : δs.Nonempty := ⟨w.eps i / (B + 1), Finset.mem_image_of_mem _ hi⟩
    have hm_le : m ≤ w.eps i / (B + 1) := by
      unfold m; simp only [hne, ↓reduceDIte]
      exact Finset.min'_le δs _ (Finset.mem_image_of_mem _ hi)
    rw [Real.sq_sqrt (by linarith)]
    calc
      m / 2 * B ≤ m / 2 * (B + 1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ < (w.eps i / (B + 1)) * (B + 1) := mul_lt_mul_of_pos_right (by linarith) (by linarith)
      _ = w.eps i := div_mul_cancel₀ _ (by linarith)
  obtain ⟨ε, hε_pos, hε_bound⟩ := hex_eps
  let target : Tensors n (R n) := fun c x => metric f₀ c x + (ε ^ 2) • G_tens c x
  have htarget_sm : SmoothTensor target :=
    smoothTensor_add_smul (smoothTensor_metric hf₀_imm.1) hG_sm (ε ^ 2)
  have htarget_close : Close w (metric f₀) target := by
    intro i p hp
    have hpt : (w.chart i).val p = p := by rw [hchart_refl (w.chart i)]; rfl
    have hsub_eq : jet w.order (metric f₀ (w.chart i)) ((w.chart i).val p) -
        jet w.order (target (w.chart i)) ((w.chart i).val p) =
        -(ε ^ 2) • jet w.order g_cut p := by
      have hm_cd : ContDiffAt ℝ ∞ (metric f₀ (w.chart i)) ((w.chart i).val p) :=
        ((smoothTensor_metric hf₀_imm.1).1 (w.chart i)).contDiffAt
          ((w.chart i).val.open_target.mem_nhds ((w.chart i).val.map_source (w.inside i hp)))
      have hg_cd : ContDiffAt ℝ ∞ g_cut ((w.chart i).val p) := hg_cut_sm.contDiffAt
      have ht_eq : target (w.chart i) = metric f₀ (w.chart i) + fun y => (ε ^ 2) • g_cut y := rfl
      rw [ht_eq, jet_add hm_cd (hg_cd.const_smul (ε ^ 2))]
      have hsmul : jet w.order (fun y => (ε ^ 2) • g_cut y) ((w.chart i).val p) =
          (ε ^ 2) • jet w.order g_cut ((w.chart i).val p) := by
        funext j
        change iteratedFDeriv ℝ j ((ε ^ 2) • g_cut) ((w.chart i).val p) =
          (ε ^ 2) • iteratedFDeriv ℝ j g_cut ((w.chart i).val p)
        exact iteratedFDeriv_const_smul_apply (hg_cd.of_le (by simp))
      rw [hsmul, sub_add_cancel_left, hpt]
      exact (neg_smul (ε ^ 2) (jet w.order g_cut p)).symm
    rw [hsub_eq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (sq_pos_of_pos hε_pos)]
    by_cases hp_in : p ∈ closedBall (0 : R n) (ρ / 2)
    · have hiS : i ∈ S := hfin.mem_toFinset.mpr ⟨p, hp, hp_in⟩
      exact (mul_le_mul_of_nonneg_left (hjet_le p) (sq_nonneg ε)).trans_lt (hε_bound i hiS)
    · rw [jet_zero (hg_cut_off.near isClosed_closedBall hp_in), norm_zero, mul_zero]
      exact w.pos i
  obtain ⟨f₁, hf₁_mem, _, hsame⟩ := hw target htarget_sm htarget_close
  have hf₁_imm : Immersion n f₁ := hGood.1 f₁ hf₁_mem
  let c0 : Chart n (R n) := ⟨OpenPartialHomeomorph.refl (R n), chart_mem_atlas (R n) 0⟩
  have hf₀_sm : ContDiff ℝ ∞ f₀ := by
    have h := hf₀_imm.1 c0
    simpa [localMap, c0, contDiffOn_univ] using h
  have hf₁_sm : ContDiff ℝ ∞ f₁ := by
    have h := hf₁_imm.1 c0
    simpa [localMap, c0, contDiffOn_univ] using h
  let F : R n → R (q + q) := doubleMap ε f₁ f₀
  have hF_sm : ContDiff ℝ ∞ F := by
    have h := doubleMap_smooth ε hf₁_imm.1 hf₀_imm.1 c0
    simpa [localMap, c0, contDiffOn_univ] using h
  have hinj0 : Function.Injective (fderiv ℝ F 0) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hf₀_inj : Function.Injective (fderiv ℝ f₀ 0) := by
      have h := hf₀_imm.2 c0 0 trivial
      simpa [localMap, c0] using h
    apply hf₀_inj
    rw [map_zero]
    funext r
    have hv_r : fderiv ℝ F 0 v ⟨q + r.val, by omega⟩ = 0 := by rw [hv]; rfl
    have hcoord : fderiv ℝ F 0 v ⟨q + r.val, by omega⟩ = ε⁻¹ * fderiv ℝ f₀ 0 v r := by
      rw [LocalEmbed.clm_apply_coord_sum (fderiv ℝ F 0) v,
        LocalEmbed.clm_apply_coord_sum (fderiv ℝ f₀ 0) v, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hp := doubleMap_partial ε hf₁_imm.1 hf₀_imm.1 c0 (x := 0) trivial i ⟨q + r.val, by omega⟩
      have hnot : ¬(q + r.val < q) := by omega
      simp only [hnot, ↓reduceDIte] at hp
      have hidx : (⟨q + r.val - q, by omega⟩ : Fin q) = r := by ext; simp
      rw [hidx] at hp
      change v i * partialMap (doubleMap ε f₁ f₀) c0 0 i ⟨q + r.val, by omega⟩ =
        ε⁻¹ * (v i * partialMap f₀ c0 0 i r)
      rw [hp]; ring
    rw [hcoord] at hv_r
    exact (mul_eq_zero.mp hv_r).resolve_left (inv_ne_zero (ne_of_gt hε_pos))
  obtain ⟨r₂, hr₂_pos, hInj, hImm⟩ := LocalEmbed.local_inj_immersion_of_fderiv_inj hF_sm hinj0
  refine ⟨min (ρ / 4) r₂, lt_min (by linarith) hr₂_pos, F, hF_sm,
    hInj.mono (Metric.ball_subset_ball (min_le_right _ _)),
    fun x hx => hImm x (Metric.ball_subset_ball (min_le_right _ _) hx), ?_⟩
  intro x hx
  have hx4 : x ∈ closedBall (0 : R n) (ρ / 4) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_left _ _) hx)
  funext i j
  change ∑ r : Fin (q + q), signature q q r *
      partialMap (doubleMap ε f₁ f₀) c0 x i r * partialMap (doubleMap ε f₁ f₀) c0 x j r = g x i j
  simp_rw [doubleMap_partial ε hf₁_imm.1 hf₀_imm.1 c0 (x := x) trivial]
  rw [sum_signature_double_bilin
    (fun r => ε⁻¹ * partialMap f₁ c0 x i r) (fun r => ε⁻¹ * partialMap f₁ c0 x j r)
    (fun r => ε⁻¹ * partialMap f₀ c0 x i r) (fun r => ε⁻¹ * partialMap f₀ c0 x j r)]
  have h1 : (∑ r : Fin q, (ε⁻¹ * partialMap f₁ c0 x i r) * (ε⁻¹ * partialMap f₁ c0 x j r)) =
      (ε ^ 2)⁻¹ * metric f₁ c0 x i j := by
    change _ = (ε ^ 2)⁻¹ * ∑ r : Fin q, partialMap f₁ c0 x i r * partialMap f₁ c0 x j r
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hne : ε ≠ 0 := ne_of_gt hε_pos; field_simp
  have h2 : (∑ r : Fin q, (ε⁻¹ * partialMap f₀ c0 x i r) * (ε⁻¹ * partialMap f₀ c0 x j r)) =
      (ε ^ 2)⁻¹ * metric f₀ c0 x i j := by
    change _ = (ε ^ 2)⁻¹ * ∑ r : Fin q, partialMap f₀ c0 x i r * partialMap f₀ c0 x j r
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hne : ε ≠ 0 := ne_of_gt hε_pos; field_simp
  rw [h1, h2]
  have hmet := congrFun (congrFun (hsame c0 (x := x) trivial) i) j
  change metric f₁ c0 x i j = metric f₀ c0 x i j + ε ^ 2 * g_cut x i j at hmet
  have hcut : g_cut x i j = g x i j := by
    change χ x * g x i j = g x i j
    rw [χ.one_of_mem_closedBall hx4, one_mul]
  rw [hmet, hcut]
  have hne : ε ≠ 0 := ne_of_gt hε_pos
  field_simp
  ring

end Gromov.LocalDecomp.PseudoEmbed
end
