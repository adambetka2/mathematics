module

public import gromov.local_decomp.conf_rule
public import gromov.local_decomp.conf_lower
public import gromov.local_decomp.gen_localized
public import gromov.joint

@[expose] public section

/-!
Sharp conformal infinitesimal inversion and smooth local conformal openness at and above
the exact dimension threshold `q ≥ s_n = n * (n + 1) / 2` (Gromov Item 75 / p. 68):

1. `confOp n q : LocalOp n (q + 1)` packaging `(X, w) ↦ (1 + w) • X*δ`, and
   `confMachine : GenMachine (confOp n q) k` constructed from any `ConfPlan.Inverts A b`
   via `InvExpr` / `prodRule` / `scaledData` with zero Faà di Bruno loss.
2. Manifold patching (`confOnePatch`, `confRounds`) and `log_small` yielding
   `ConformalLocallyOpen n U` for all `n ≥ 2, q = s_n`.
3. Exact closed-form conformal solver for `n = 1, q = 1` on `U = Immersion 1`, and
   `q > s_n` lifted directly from `Gromov.Targets.joint`.
4. Main sharp biconditional threshold theorems:
   - `conformal_sharp_domain`: chartwise `HasConformalInverse` exists iff `s_n ≤ q`.
   - `conformal_sharp_nonempty`: nonempty `ConformalInfinitesimal` on `ℝⁿ` exists iff `s_n ≤ q`.
   - `conformal_sharp_threshold`: `GenericConformalInversionAndOpenness n q ↔ slots n ≤ q`
     (for all `1 ≤ n ≤ q`).
   - `conformal_goodSet_of_two_mul_le`: full Whitney `GoodSet` + `ConformalInfinitesimal` +
     `ConformalLocallyOpen` on every manifold whenever `slots n ≤ q` and `2 * n ≤ q`.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Metric Set Topology MvPolynomial
open Gromov Gromov.Jets Gromov.Jets.RealChart Gromov.Universal Gromov.Targets
open Gromov.Nash Gromov.Patching
open Gromov.LocalDecomp Gromov.LocalDecomp.Conf Gromov.LocalDecomp.ConfSeed
open Gromov.LocalDecomp.ConfAlg Gromov.LocalDecomp.ConfRule Gromov.LocalDecomp.ConfLower
open Gromov.LocalDecomp.GenNash

namespace Gromov.LocalDecomp.ConfOpen

-- ============================================================================
-- Section 1: Conformal Local Operator `confOp` and Right-Inverse `confMachine`
-- ============================================================================

section OperatorAndMachine

variable {n q k : ℕ}

def projXLin (q : ℕ) : R (q + 1) →L[ℝ] R q :=
  ContinuousLinearMap.pi fun r : Fin q => ContinuousLinearMap.proj r.castSucc

def projWLin (q : ℕ) : R (q + 1) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (Fin.last q)

def pairXW {α : Type*} (X : α → R q) (w : α → ℝ) (x : α) : R (q + 1) :=
  fun r => if h : r.val < q then X x ⟨r.val, h⟩ else w x

@[simp] lemma projXLin_pairXW {α : Type*} (X : α → R q) (w : α → ℝ) (x : α) :
    projXLin q (pairXW X w x) = X x := by
  funext r
  simp [projXLin, pairXW, r.isLt]

@[simp] lemma projWLin_pairXW {α : Type*} (X : α → R q) (w : α → ℝ) (x : α) :
    projWLin q (pairXW X w x) = w x := by
  simp [projWLin, pairXW]

lemma pairXW_add {α : Type*} (X₁ X₂ : α → R q) (w₁ w₂ : α → ℝ) :
    pairXW (X₁ + X₂) (w₁ + w₂) = pairXW X₁ w₁ + pairXW X₂ w₂ := by
  funext x r; simp only [pairXW, Pi.add_apply]; split_ifs <;> rfl

lemma pairXW_sub {α : Type*} (X₁ X₂ : α → R q) (w₁ w₂ : α → ℝ) :
    pairXW (X₁ - X₂) (w₁ - w₂) = pairXW X₁ w₁ - pairXW X₂ w₂ := by
  funext x r; simp only [pairXW, Pi.sub_apply]; split_ifs <;> rfl

def projX (Z : R n → R (q + 1)) (x : R n) : R q := projXLin q (Z x)

def projW (Z : R n → R (q + 1)) (x : R n) : ℝ := projWLin q (Z x)

lemma projX_eq_comp (Z : R n → R (q + 1)) : projX Z = (projXLin q) ∘ Z := rfl
lemma projW_eq_comp (Z : R n → R (q + 1)) : projW Z = (projWLin q) ∘ Z := rfl

lemma projX_add (Z₁ Z₂ : R n → R (q + 1)) : projX (Z₁ + Z₂) = projX Z₁ + projX Z₂ := by
  funext x; exact map_add (projXLin q) (Z₁ x) (Z₂ x)

lemma projX_sub (Z₁ Z₂ : R n → R (q + 1)) : projX (Z₁ - Z₂) = projX Z₁ - projX Z₂ := by
  funext x; exact map_sub (projXLin q) (Z₁ x) (Z₂ x)

lemma projW_add (Z₁ Z₂ : R n → R (q + 1)) : projW (Z₁ + Z₂) = projW Z₁ + projW Z₂ := by
  funext x; exact map_add (projWLin q) (Z₁ x) (Z₂ x)

lemma projW_sub (Z₁ Z₂ : R n → R (q + 1)) : projW (Z₁ - Z₂) = projW Z₁ - projW Z₂ := by
  funext x; exact map_sub (projWLin q) (Z₁ x) (Z₂ x)

lemma reg_projX {Z : R n → R (q + 1)} {x : R n} (hZ : Reg Z x) : Reg (projX Z) x :=
  (Reg.of_global (projXLin q).contDiff).comp hZ

lemma reg_projW {Z : R n → R (q + 1)} {x : R n} (hZ : Reg Z x) : Reg (projW Z) x :=
  (Reg.of_global (projWLin q).contDiff).comp hZ

lemma ctrl_bilin {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : R n → E} {g : R n → F} {x : R n} {B C : ℝ}
    (hf : Control k f x B) (hg : Control k g x C)
    (rf : Reg f x) (rg : Reg g x) (L : Lin E (Lin F G)) :
    Control k (fun y => L (f y) (g y)) x (‖L‖ * 2 ^ k * B * C) := by
  have h := (hf.growth (j := 0) (t := 1) le_rfl).bilin (hg.growth (j := 0) le_rfl) le_rfl rf rg L
  simpa using h.low

lemma ctrl_clm {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : R n → E} {x : R n} {B : ℝ}
    (hf : Control k f x B) (rf : ContDiffAt ℝ ∞ f x) (L : E →L[ℝ] F) :
    Control k (L ∘ f) x (‖L‖ * B) := by
  have h := (hf.growth (j := 0) (t := 1) le_rfl).clm rf L
  simpa using h.low

lemma ctrl_deriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : R n → F} {x : R n} {B : ℝ}
    (hf : Control (k + 1) f x B) : Control k (fderiv ℝ f) x B := by
  intro i hi
  rw [norm_iteratedFDeriv_fderiv]
  exact hf (i + 1) (by omega)

lemma ctrl_const_one (k : ℕ) (x : R n) : Control k (fun _ : R n => (1 : ℝ)) x 1 := by
  intro i _
  cases i with
  | zero => simp [norm_iteratedFDeriv_zero]
  | succ i =>
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i)]
    simp

lemma variation_eq_pair_add (X V : R n → R q) (x : R n) :
    Targets.variation X V x = pair X V x + pair V X x := by
  funext i j
  change ∑ r : Fin q, (fderiv ℝ X x (basisVector i) r * fderiv ℝ V x (basisVector j) r +
      fderiv ℝ X x (basisVector j) r * fderiv ℝ V x (basisVector i) r) =
    (∑ r : Fin q, fderiv ℝ X x (basisVector i) r * fderiv ℝ V x (basisVector j) r) +
    (∑ r : Fin q, fderiv ℝ V x (basisVector i) r * fderiv ℝ X x (basisVector j) r)
  rw [Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

def confEval (Z : R n → R (q + 1)) (x : R n) : Mat n :=
  (1 + projW Z x) • phi (projX Z) x

def confLin (Z V : R n → R (q + 1)) (x : R n) : Mat n :=
  (1 + projW Z x) • Targets.variation (projX Z) (projX V) x +
    projW V x • phi (projX Z) x

lemma confEval_symm (Z : R n → R (q + 1)) (x : R n) (i l : Fin n) :
    confEval Z x i l = confEval Z x l i := by
  simp only [confEval, Pi.smul_apply, smul_eq_mul, phi_symm]

/-- First-order `LocalOp` for `(X, w) ↦ (1 + w) • phi X`. -/
def confOp (n q : ℕ) : LocalOp n (q + 1) where
  eval := confEval
  lin := confLin
  symm := confEval_symm
  local_eq := by
    intro X Y x he
    have heX : projX X =ᶠ[𝓝 x] projX Y := he.mono fun y hy => congrArg (projXLin q) hy
    have heW : projW X x = projW Y x := congrArg (projWLin q) he.eq_of_nhds
    simp only [confEval, phi, pair, heX.fderiv_eq, heW]
  reg := by
    intro Z x hZ
    have h1w : Reg (fun y => (1 : ℝ) + projW Z y) x :=
      (Reg.of_global contDiff_const).add (reg_projW hZ)
    exact h1w.bilin (reg_phi (reg_projX hZ)) (ContinuousLinearMap.lsmul ℝ ℝ)
  growth_bound := by
    intro k j B hB
    let Lsm : Lin ℝ (Lin (Mat n) (Mat n)) := ContinuousLinearMap.lsmul ℝ ℝ
    let cX := ‖projXLin q‖ * B
    let cW := 1 + ‖projWLin q‖ * B
    let cPhi := ‖gram n q‖ * 2 ^ (k + j) * cX * cX
    let M := ‖Lsm‖ * 2 ^ (k + j) * cW * cPhi
    have hB0 : 0 ≤ B := zero_le_one.trans hB
    refine ⟨M, by unfold M cPhi cW cX; positivity, ?_⟩
    intro Z x t hZ ht hgrowth
    have hgX : Growth (k + 1) j (projX Z) x cX t :=
      hgrowth.clm hZ.atPt (projXLin q)
    have hgPhi : Growth k j (phi (projX Z)) x cPhi t :=
      hgX.deriv.bilin hgX.deriv ht (reg_projX hZ).deriv (reg_projX hZ).deriv (gram n q)
    have hg1 : Growth k j (fun _ : R n => (1 : ℝ)) x 1 t :=
      (ctrl_const_one (k + j) x).growth ht
    have hgW : Growth k j (projW Z) x (‖projWLin q‖ * B) t :=
      (hgrowth.clm hZ.atPt (projWLin q)).mono ht (Nat.le_succ k) (by omega) le_rfl
    have hg1W : Growth k j (fun y => (1 : ℝ) + projW Z y) x cW t :=
      hg1.add hgW contDiffAt_const (reg_projW hZ).atPt
    have h1w_reg : Reg (fun y => (1 : ℝ) + projW Z y) x :=
      (Reg.of_global contDiff_const).add (reg_projW hZ)
    exact hg1W.bilin hgPhi ht h1w_reg (reg_phi (reg_projX hZ)) Lsm
  step_bound := by
    intro k B_X B_Y hBX hBY
    let Lsm : Lin ℝ (Lin (Mat n) (Mat n)) := ContinuousLinearMap.lsmul ℝ ℝ
    let nX := ‖projXLin q‖
    let nW := ‖projWLin q‖
    let nG := ‖gram n q‖
    let nS := ‖Lsm‖
    let c1 := nS * 2 ^ k * (1 + nW * B_X) * (2 * (nG * 2 ^ k * (nX * B_X) * nX))
    let c2 := nS * 2 ^ k * nW * (nG * 2 ^ k * (nX * B_X) * (nX * B_X))
    let c3 := nS * 2 ^ k * nW * (2 * (nG * 2 ^ k * (nX * B_X) * nX))
    let c4 := nS * 2 ^ k * (1 + nW * B_X + nW * B_Y) * (nG * 2 ^ k * nX * nX)
    let M := (c1 + c2) + (c3 + c4)
    refine ⟨M, by unfold M c1 c2 c3 c4 nX nW nG nS; positivity, ?_⟩
    intro X Y V h x C D hX hY hV he hBX_c hBY_c hYC hVD
    have hC0 : 0 ≤ C := hYC.nonneg
    have hD0 : 0 ≤ D := hVD.nonneg
    let T1 : R n → Mat n := fun y =>
      (1 + projW X y) • (pair (projX X) (projX (V - Y)) y + pair (projX (V - Y)) (projX X) y)
    let T2 : R n → Mat n := fun y => projW (V - Y) y • phi (projX X) y
    let T3 : R n → Mat n := fun y =>
      projW Y y • (pair (projX X) (projX Y) y + pair (projX Y) (projX X) y)
    let T4 : R n → Mat n := fun y => (1 + projW X y + projW Y y) • phi (projX Y) y
    have hstep : h - confEval (X + Y) =ᶠ[𝓝 x] (T1 + T2) - (T3 + T4) := by
      filter_upwards [hX, hY, hV, he] with y hXy hYy hVy hxy
      change (1 + projW X y) • Targets.variation (projX X) (projX V) y +
          projW V y • phi (projX X) y = h y - (1 + projW X y) • phi (projX X) y at hxy
      have ha : DifferentiableAt ℝ (projX X) y :=
        ((projXLin q).contDiff.contDiffAt.comp y hXy).differentiableAt (by simp)
      have hb : DifferentiableAt ℝ (projX Y) y :=
        ((projXLin q).contDiff.contDiffAt.comp y hYy).differentiableAt (by simp)
      have hc : DifferentiableAt ℝ (projX V) y :=
        ((projXLin q).contDiff.contDiffAt.comp y hVy).differentiableAt (by simp)
      have hphi_add : phi (projX (X + Y)) y =
          phi (projX X) y + (pair (projX X) (projX Y) y + pair (projX Y) (projX X) y) +
          phi (projX Y) y := by
        rw [projX_add]
        have addA (a b : Lin (Slope n q) (Mat n)) (z : Slope n q) : (a + b) z = a z + b z := rfl
        simp only [phi, pair, fderiv_add ha hb, map_add, addA]
        abel
      have hvar_sub : pair (projX X) (projX (V - Y)) y + pair (projX (V - Y)) (projX X) y =
          Targets.variation (projX X) (projX V) y -
          (pair (projX X) (projX Y) y + pair (projX Y) (projX X) y) := by
        rw [projX_sub, variation_eq_pair_add]
        have subA (a b : Lin (Slope n q) (Mat n)) (z : Slope n q) : (a - b) z = a z - b z := rfl
        simp only [pair, fderiv_sub hc hb, map_sub, subA]
        abel
      have hw_add : projW (X + Y) y = projW X y + projW Y y := congrFun (projW_add X Y) y
      have hw_sub : projW (V - Y) y = projW V y - projW Y y := congrFun (projW_sub V Y) y
      have hh_eq : h y = (1 + projW X y) • phi (projX X) y +
          (1 + projW X y) • Targets.variation (projX X) (projX V) y +
          projW V y • phi (projX X) y := by
        rw [← sub_add_cancel (h y) ((1 + projW X y) • phi (projX X) y), ← hxy]
        abel
      simp only [Pi.sub_apply, Pi.add_apply, confEval, T1, T2, T3, T4,
        hh_eq, hphi_add, hvar_sub, hw_add, hw_sub]
      module
    have rX0 := reg_projX hX
    have rY0 := reg_projX hY
    have rVY0 := reg_projX (hV.sub hY)
    have rWX := reg_projW hX
    have rWY := reg_projW hY
    have rWVY := reg_projW (hV.sub hY)
    have r1WX : Reg (fun y => (1 : ℝ) + projW X y) x := (Reg.of_global contDiff_const).add rWX
    have r1WXY : Reg (fun y => (1 : ℝ) + projW X y + projW Y y) x := r1WX.add rWY
    have rPairXVY : Reg (fun y => pair (projX X) (projX (V - Y)) y +
        pair (projX (V - Y)) (projX X) y) x :=
      (rX0.deriv.bilin rVY0.deriv (gram n q)).add (rVY0.deriv.bilin rX0.deriv (gram n q))
    have rPairXY : Reg (fun y => pair (projX X) (projX Y) y + pair (projX Y) (projX X) y) x :=
      (rX0.deriv.bilin rY0.deriv (gram n q)).add (rY0.deriv.bilin rX0.deriv (gram n q))
    have rT1 : Reg T1 x := r1WX.bilin rPairXVY Lsm
    have rT2 : Reg T2 x := rWVY.bilin (reg_phi rX0) Lsm
    have rT3 : Reg T3 x := rWY.bilin rPairXY Lsm
    have rT4 : Reg T4 x := r1WXY.bilin (reg_phi rY0) Lsm
    have cX0 : Control (k + 1) (projX X) x (nX * B_X) := ctrl_clm hBX_c hX.atPt (projXLin q)
    have cY0 : Control (k + 1) (projX Y) x (nX * C) := ctrl_clm hYC hY.atPt (projXLin q)
    have cVY0 : Control (k + 1) (projX (V - Y)) x (nX * D) :=
      ctrl_clm hVD (hV.sub hY).atPt (projXLin q)
    have cWX : Control k (projW X) x (nW * B_X) :=
      (ctrl_clm hBX_c hX.atPt (projWLin q)).mono (Nat.le_succ k) le_rfl
    have cWY_B : Control k (projW Y) x (nW * B_Y) :=
      (ctrl_clm hBY_c hY.atPt (projWLin q)).mono (Nat.le_succ k) le_rfl
    have cWY_C : Control k (projW Y) x (nW * C) :=
      (ctrl_clm hYC hY.atPt (projWLin q)).mono (Nat.le_succ k) le_rfl
    have cWVY : Control k (projW (V - Y)) x (nW * D) :=
      (ctrl_clm hVD (hV.sub hY).atPt (projWLin q)).mono (Nat.le_succ k) le_rfl
    have c1WX : Control k (fun y => (1 : ℝ) + projW X y) x (1 + nW * B_X) :=
      (ctrl_const_one k x).add cWX contDiffAt_const rWX.atPt
    have c1WXY : Control k (fun y => (1 : ℝ) + projW X y + projW Y y) x (1 + nW * B_X + nW * B_Y) :=
      c1WX.add cWY_B r1WX.atPt rWY.atPt
    have bPairXVY : Control k (fun y => pair (projX X) (projX (V - Y)) y +
        pair (projX (V - Y)) (projX X) y) x (2 * (nG * 2 ^ k * (nX * B_X) * nX) * D) := by
      have h1 := ctrl_bilin (ctrl_deriv cX0) (ctrl_deriv cVY0) rX0.deriv rVY0.deriv (gram n q)
      have h2 := ctrl_bilin (ctrl_deriv cVY0) (ctrl_deriv cX0) rVY0.deriv rX0.deriv (gram n q)
      have hsum := h1.add h2 (rX0.deriv.bilin rVY0.deriv (gram n q)).atPt
        (rVY0.deriv.bilin rX0.deriv (gram n q)).atPt
      exact hsum.mono le_rfl (le_of_eq (by ring))
    have bT1 : Control k T1 x (c1 * D) := by
      have h1 := ctrl_bilin c1WX bPairXVY r1WX rPairXVY Lsm
      exact h1.mono le_rfl (le_of_eq (by unfold c1; ring))
    have bPhiX : Control k (phi (projX X)) x (nG * 2 ^ k * (nX * B_X) * (nX * B_X)) :=
      ctrl_bilin (ctrl_deriv cX0) (ctrl_deriv cX0) rX0.deriv rX0.deriv (gram n q)
    have bT2 : Control k T2 x (c2 * D) := by
      have h1 := ctrl_bilin cWVY bPhiX rWVY (reg_phi rX0) Lsm
      exact h1.mono le_rfl (le_of_eq (by unfold c2; ring))
    have bPairXY : Control k (fun y => pair (projX X) (projX Y) y + pair (projX Y) (projX X) y) x
        (2 * (nG * 2 ^ k * (nX * B_X) * nX) * C) := by
      have h1 := ctrl_bilin (ctrl_deriv cX0) (ctrl_deriv cY0) rX0.deriv rY0.deriv (gram n q)
      have h2 := ctrl_bilin (ctrl_deriv cY0) (ctrl_deriv cX0) rY0.deriv rX0.deriv (gram n q)
      have hsum := h1.add h2 (rX0.deriv.bilin rY0.deriv (gram n q)).atPt
        (rY0.deriv.bilin rX0.deriv (gram n q)).atPt
      exact hsum.mono le_rfl (le_of_eq (by ring))
    have bT3 : Control k T3 x (c3 * C ^ 2) := by
      have h1 := ctrl_bilin cWY_C bPairXY rWY rPairXY Lsm
      exact h1.mono le_rfl (le_of_eq (by unfold c3; ring))
    have bPhiY : Control k (phi (projX Y)) x (nG * 2 ^ k * nX * nX * C ^ 2) := by
      have h1 := ctrl_bilin (ctrl_deriv cY0) (ctrl_deriv cY0) rY0.deriv rY0.deriv (gram n q)
      exact h1.mono le_rfl (le_of_eq (by ring))
    have bT4 : Control k T4 x (c4 * C ^ 2) := by
      have h1 := ctrl_bilin c1WXY bPhiY r1WXY (reg_phi rY0) Lsm
      exact h1.mono le_rfl (le_of_eq (by unfold c4; ring))
    have bTot := (bT1.add bT2 rT1.atPt rT2.atPt).sub (bT3.add bT4 rT3.atPt rT4.atPt)
      (rT1.add rT2).atPt (rT3.add rT4).atPt
    refine (bTot.mono le_rfl ?_).congr hstep.symm
    have hD_le : (c1 + c2) * D ≤ M * D := by
      unfold M; have : 0 ≤ c3 + c4 := by unfold c3 c4 nX nW nG nS; positivity
      nlinarith
    have hC_le : (c3 + c4) * C ^ 2 ≤ M * C ^ 2 := by
      unfold M; have : 0 ≤ c1 + c2 := by unfold c1 c2 nX nW nG nS; positivity
      have : 0 ≤ C ^ 2 := sq_nonneg C
      nlinarith
    linarith
  limit_eval := by
    intro X u u_lim x hX hu hu_lim hval hfd
    have hW : Tendsto (fun i => 1 + projW (X + u i) x) atTop (𝓝 (1 + projW (X + u_lim) x)) := by
      have h1 : Tendsto (fun i => 1 + (projWLin q (X x) + projWLin q (u i x))) atTop
          (𝓝 (1 + (projWLin q (X x) + projWLin q (u_lim x)))) :=
        tendsto_const_nhds.add (tendsto_const_nhds.add ((projWLin q).continuous.continuousAt.tendsto.comp hval))
      simpa [projW, map_add] using h1
    have hFX : Tendsto (fun i => fderiv ℝ (projX (X + u i)) x) atTop
        (𝓝 (fderiv ℝ (projX (X + u_lim)) x)) := by
      have hlin : ∀ v : R n → R (q + 1), DifferentiableAt ℝ v x →
          fderiv ℝ (projX (X + v)) x =
            (projXLin q).comp (fderiv ℝ X x + fderiv ℝ v x) := fun v hv => by
        change fderiv ℝ ((projXLin q) ∘ (X + v)) x = _
        have hsum : DifferentiableAt ℝ (X + v) x :=
          (hX.atPt.differentiableAt (by simp)).add hv
        rw [fderiv_comp x (projXLin q).differentiableAt hsum, ContinuousLinearMap.fderiv,
          fderiv_add (hX.atPt.differentiableAt (by simp)) hv]
      have h1 : ∀ i, fderiv ℝ (projX (X + u i)) x =
          (projXLin q).comp (fderiv ℝ X x + fderiv ℝ (u i) x) :=
        fun i => hlin (u i) ((hu i).differentiable (by simp) x)
      have h2 : fderiv ℝ (projX (X + u_lim)) x =
          (projXLin q).comp (fderiv ℝ X x + fderiv ℝ u_lim x) :=
        hlin u_lim (hu_lim.differentiable (by simp) x)
      simp_rw [h1, h2]
      let compL : (R n →L[ℝ] R (q + 1)) →L[ℝ] (R n →L[ℝ] R q) :=
        (ContinuousLinearMap.compL ℝ (R n) (R (q + 1)) (R q)) (projXLin q)
      exact compL.continuous.continuousAt.tendsto.comp (tendsto_const_nhds.add hfd)
    have hPhi : Tendsto (fun i => phi (projX (X + u i)) x) atTop
        (𝓝 (phi (projX (X + u_lim)) x)) := by
      have hc : Continuous (fun d : Slope n q => gram n q d d) :=
        (gram n q).continuous₂.comp (continuous_id.prodMk continuous_id)
      exact hc.continuousAt.tendsto.comp hFX
    exact hW.smul hPhi

-- ============================================================================
-- Exact Symbolic Leibniz Expansion of `iterD l ((1 + w)⁻¹ • h)` for `confMachine`
-- ============================================================================

/-- Symbolic algebraic expressions built from `(1 + w)⁻¹` and partial derivatives of `w`. -/
inductive InvExpr (n : ℕ) where
  | zero
  | one
  | neg (e : InvExpr n)
  | add (e₁ e₂ : InvExpr n)
  | mul (e₁ e₂ : InvExpr n)
  | der (l : List (Fin n))
  | inv

def invDepth : InvExpr n → ℕ
  | .zero => 0
  | .one => 0
  | .neg e => invDepth e
  | .add e₁ e₂ => max (invDepth e₁) (invDepth e₂)
  | .mul e₁ e₂ => max (invDepth e₁) (invDepth e₂)
  | .der l => l.length
  | .inv => 0

def diffInv (i : Fin n) : InvExpr n → InvExpr n
  | .zero => .zero
  | .one => .zero
  | .neg e => .neg (diffInv i e)
  | .add e₁ e₂ => .add (diffInv i e₁) (diffInv i e₂)
  | .mul e₁ e₂ => .add (.mul (diffInv i e₁) e₂) (.mul e₁ (diffInv i e₂))
  | .der l => .der (i :: l)
  | .inv => .neg (.mul .inv (.mul .inv (.der [i])))

lemma invDepth_diffInv (i : Fin n) (e : InvExpr n) :
    invDepth (diffInv i e) ≤ invDepth e + 1 := by
  induction e with
  | zero => simp [diffInv, invDepth]
  | one => simp [diffInv, invDepth]
  | neg e ih => simpa [diffInv, invDepth] using ih
  | add e₁ e₂ ih₁ ih₂ => simp [diffInv, invDepth]; omega
  | mul e₁ e₂ ih₁ ih₂ => simp [diffInv, invDepth]; omega
  | der l => simp [diffInv, invDepth]
  | inv => simp [diffInv, invDepth]

/-- Exact Leibniz expansion of `iterD l ((1 + w)⁻¹ * h_t)` without needing partial commutativity. -/
def prodRule : List (Fin n) → List (InvExpr n × List (Fin n))
  | [] => [(.inv, [])]
  | i :: l => (prodRule l).flatMap fun p => [(diffInv i p.1, p.2), (p.1, i :: p.2)]

lemma prodRule_depth (l : List (Fin n)) :
    ∀ p ∈ prodRule l, invDepth p.1 ≤ l.length ∧ p.2.length ≤ l.length := by
  induction l with
  | nil =>
    intro p hp
    simp only [prodRule, List.mem_singleton] at hp
    subst hp
    simp [invDepth]
  | cons i l ih =>
    intro p hp
    simp only [prodRule, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨q, hq, rfl | rfl⟩
    · have ⟨h1, h2⟩ := ih q hq
      exact ⟨(invDepth_diffInv i q.1).trans (by simp; omega), by simp; omega⟩
    · have ⟨h1, h2⟩ := ih q hq
      exact ⟨by simp; omega, by simp; omega⟩

def gatherX (k : ℕ) (z : Tower n k (R (q + 1))) (t : Index n q) : ℝ :=
  probe (F := R (q + 1)) k (word_exists t.2).choose z t.1.castSucc

def probeW (k : ℕ) (l : List (Fin n)) (z : Tower n k (R (q + 1))) : ℝ :=
  probe (F := R (q + 1)) k l z (Fin.last q)

lemma gatherX_smooth (k : ℕ) (t : Index n q) :
    ContDiff ℝ ∞ (fun z : Tower n k (R (q + 1)) => gatherX k z t) :=
  (ContinuousLinearMap.proj t.1.castSucc : R (q + 1) →L[ℝ] ℝ).contDiff.comp
    (probe (F := R (q + 1)) k (word_exists t.2).choose).contDiff

lemma probeW_smooth (k : ℕ) (l : List (Fin n)) :
    ContDiff ℝ ∞ (probeW (n := n) (q := q) k l) :=
  (ContinuousLinearMap.proj (Fin.last q) : R (q + 1) →L[ℝ] ℝ).contDiff.comp
    (probe (F := R (q + 1)) k l).contDiff

def evalInv (k : ℕ) (z : Tower n k (R (q + 1))) : InvExpr n → ℝ
  | .zero => 0
  | .one => 1
  | .neg e => -evalInv k z e
  | .add e₁ e₂ => evalInv k z e₁ + evalInv k z e₂
  | .mul e₁ e₂ => evalInv k z e₁ * evalInv k z e₂
  | .der l => probeW k l z
  | .inv => (1 + probeW k [] z)⁻¹

lemma evalInv_smooth {z : Tower n k (R (q + 1))} (hz : 1 + probeW k [] z ≠ 0) (e : InvExpr n) :
    ContDiffAt ℝ ∞ (fun w : Tower n k (R (q + 1)) => evalInv k w e) z := by
  induction e with
  | zero => exact contDiffAt_const
  | one => exact contDiffAt_const
  | neg e ih => exact ih.neg
  | add e₁ e₂ ih₁ ih₂ => exact ih₁.add ih₂
  | mul e₁ e₂ ih₁ ih₂ => exact ih₁.mul ih₂
  | der l => exact (probeW_smooth k l).contDiffAt
  | inv => exact (contDiffAt_const.add (probeW_smooth k []).contDiffAt).inv hz

def scaledData (k : ℕ) (z : Tower n k (R (q + 1))) : Expr.Data n (Tower n k (Mat n)) :=
  fun t l => ((prodRule l).map fun p => evalInv k z p.1 • tensorData k t p.2).sum

lemma scaledData_smooth {z : Tower n k (R (q + 1))} (hz : 1 + probeW k [] z ≠ 0)
    (t : SymSlot n) (l : List (Fin n)) :
    ContDiffAt ℝ ∞ (fun w : Tower n k (R (q + 1)) => scaledData k w t l) z := by
  unfold scaledData
  suffices ∀ L : List (InvExpr n × List (Fin n)),
      ContDiffAt ℝ ∞ (fun w : Tower n k (R (q + 1)) =>
        (L.map fun p => evalInv k w p.1 • tensorData k t p.2).sum) z from this (prodRule l)
  intro L
  induction L with
  | nil => exact contDiffAt_const
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ((evalInv_smooth hz p.1).smul contDiffAt_const).add ih

/-- Evaluate an `InvExpr` as an actual smooth function on an open chart `O`. -/
def evalInvFn {O : Set (Space n)} (p : O) (w invW : O → ℝ) : InvExpr n → O → ℝ
  | .zero => fun _ => 0
  | .one => fun _ => 1
  | .neg e => fun x => -evalInvFn p w invW e x
  | .add e₁ e₂ => fun x => evalInvFn p w invW e₁ x + evalInvFn p w invW e₂ x
  | .mul e₁ e₂ => fun x => evalInvFn p w invW e₁ x * evalInvFn p w invW e₂ x
  | .der l => iterD p l w
  | .inv => invW

lemma evalInvFn_smooth {O : Set (Space n)} {p : O} (hO : IsOpen O)
    {w invW : O → ℝ} (hw : Smooth p w) (hinv : Smooth p invW) (e : InvExpr n) :
    Smooth p (evalInvFn p w invW e) := by
  induction e with
  | zero => exact fun _ => contDiffAt_const
  | one => exact fun _ => contDiffAt_const
  | neg e ih => exact fun x => (ih x).neg
  | add e₁ e₂ ih₁ ih₂ => exact fun x => (ih₁ x).add (ih₂ x)
  | mul e₁ e₂ ih₁ ih₂ => exact fun x => (ih₁ x).mul (ih₂ x)
  | der l => exact hw.iter hO l
  | inv => exact hinv

lemma partialD_evalInvFn {O : Set (Space n)} {p : O} (hO : IsOpen O)
    {w invW : O → ℝ} (hw : Smooth p w) (hinv : Smooth p invW)
    (hmul : ∀ x : O, (1 + w x) * invW x = 1) (i : Fin n) (e : InvExpr n) (x : O) :
    partialD p i (evalInvFn p w invW e) x =
      evalInvFn p w invW (diffInv i e) x := by
  have hF := frame hO p
  induction e with
  | zero => exact congrFun ((calculus p).d_const i 0) x
  | one => exact congrFun ((calculus p).d_const i 1) x
  | neg e ih =>
    have h0 : evalInvFn p w invW (.neg e) =
        (fun _ : O => (0 : ℝ)) - evalInvFn p w invW e := by funext y; simp [evalInvFn]
    change (calculus p).d i (evalInvFn p w invW (.neg e)) x = _
    rw [h0, (calculus p).d_sub i (fun _ => 0) _
      (fun _ => contDiffAt_const) (evalInvFn_smooth hO hw hinv e)]
    simp only [Pi.sub_apply, (calculus p).d_const i 0, Pi.zero_apply, zero_sub]
    exact congrArg Neg.neg ih
  | add e₁ e₂ ih₁ ih₂ =>
    change partialD p i (fun y => evalInvFn p w invW e₁ y + evalInvFn p w invW e₂ y) x = _
    have h1 := hF.sum i (evalInvFn p w invW e₁) (evalInvFn p w invW e₂)
      (evalInvFn_smooth hO hw hinv e₁) (evalInvFn_smooth hO hw hinv e₂) x
    change partialD p i (fun y => evalInvFn p w invW e₁ y + evalInvFn p w invW e₂ y) x =
      partialD p i (evalInvFn p w invW e₁) x + partialD p i (evalInvFn p w invW e₂) x at h1
    rw [h1, ih₁, ih₂]
    rfl
  | mul e₁ e₂ ih₁ ih₂ =>
    change partialD p i (fun y => evalInvFn p w invW e₁ y * evalInvFn p w invW e₂ y) x = _
    have h1 := hF.product i (evalInvFn p w invW e₁) (evalInvFn p w invW e₂)
      (evalInvFn_smooth hO hw hinv e₁) (evalInvFn_smooth hO hw hinv e₂) x
    change partialD p i (fun y => evalInvFn p w invW e₁ y * evalInvFn p w invW e₂ y) x =
      partialD p i (evalInvFn p w invW e₁) x * evalInvFn p w invW e₂ x +
        evalInvFn p w invW e₁ x * partialD p i (evalInvFn p w invW e₂) x at h1
    rw [h1, ih₁, ih₂]
    rfl
  | der l => rfl
  | inv =>
    have h1w : Smooth p (fun y => 1 + w y) := fun y => contDiffAt_const.add (hw y)
    have hprod_eq : (fun y => (1 + w y) * invW y) = fun _ => (1 : ℝ) := funext hmul
    have hd := congrFun (congrArg (partialD p i) hprod_eq) x
    have hprod := hF.product i (fun y => 1 + w y) invW h1w hinv x
    change partialD p i (fun y => (1 + w y) * invW y) x =
      partialD p i (fun y => 1 + w y) x * invW x + (1 + w x) * partialD p i invW x at hprod
    rw [hprod, show partialD p i (fun _ : O => (1 : ℝ)) x = 0 from congrFun ((calculus p).d_const i 1) x] at hd
    have hsum1 := hF.sum i (fun _ : O => (1 : ℝ)) w (fun _ => contDiffAt_const) hw x
    change partialD p i (fun y => 1 + w y) x =
      partialD p i (fun _ : O => (1 : ℝ)) x + partialD p i w x at hsum1
    have hd1w : partialD p i (fun y => 1 + w y) x = partialD p i w x := by
      rw [hsum1, show partialD p i (fun _ : O => (1 : ℝ)) x = 0 from congrFun ((calculus p).d_const i 1) x,
        zero_add]
    rw [hd1w] at hd
    have hmul_x := hmul x
    have hsolve : partialD p i invW x = -(invW x * (invW x * partialD p i w x)) := by
      have h1 := congrArg (invW x * ·) hd
      simp only [mul_zero, mul_add] at h1
      have h2 : invW x * ((1 + w x) * partialD p i invW x) = partialD p i invW x := by
        rw [← mul_assoc, mul_comm (invW x), hmul_x, one_mul]
      rw [h2] at h1
      linarith
    exact hsolve

lemma evalInv_jet_eq {O : Set (Space n)} {p : O} (hO : IsOpen O)
    {Z : R n → R (q + 1)} (hZ : OnPatch O Z) (x : O)
    (e : InvExpr n) (he : invDepth e ≤ k) :
    evalInv k (jet k Z x.val) e =
      evalInvFn p (fun y : O => projW Z y.val) (fun y : O => (1 + projW Z y.val)⁻¹) e x := by
  induction e with
  | zero => rfl
  | one => rfl
  | neg e ih => simp only [evalInv, evalInvFn, ih he]
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [evalInv, evalInvFn, ih₁ (le_trans (le_max_left _ _) he),
      ih₂ (le_trans (le_max_right _ _) he)]
  | mul e₁ e₂ ih₁ ih₂ =>
    simp only [evalInv, evalInvFn, ih₁ (le_trans (le_max_left _ _) he),
      ih₂ (le_trans (le_max_right _ _) he)]
  | der l =>
    exact probe_apply hO p hZ (projWLin q) l he x
  | inv =>
    have h0 : probeW k [] (jet k Z x.val) = projW Z x.val :=
      probe_apply hO p hZ (projWLin q) [] (Nat.zero_le k) x
    simp [evalInv, evalInvFn, h0]

lemma scaledData_reads {O : Set (Space n)} {p : O} (hO : IsOpen O)
    {Z : R n → R (q + 1)} (hZ : OnPatch O Z)
    (h1w : ∀ y ∈ O, 1 + projW Z y ≠ 0)
    {h : R n → Mat n} (hh : OnPatch O h) :
    let hTilde : R n → Mat n := fun y => (1 + projW Z y)⁻¹ • h y
    have hhT : OnPatch O hTilde := fun y =>
      ((contDiffAt_const.add ((projWLin q).contDiff.contDiffAt.comp y.val (hZ y))).inv
        (h1w y.val y.property)).smul (hh y)
    ∀ x : O, Expr.ReadsData k (inputs hO p hhT) x (scaledData k (jet k Z x.val)) (jet k h x.val) := by
  intro hTilde hhT x t l hl
  let w : O → ℝ := fun y => projW Z y.val
  let invW : O → ℝ := fun y => (1 + projW Z y.val)⁻¹
  have hw : Smooth p w := restrict_smooth hO p fun y =>
    (projWLin q).contDiff.contDiffAt.comp y.val (hZ y)
  have hinv : Smooth p invW := restrict_smooth hO p fun y =>
    (contDiffAt_const.add ((projWLin q).contDiff.contDiffAt.comp y.val (hZ y))).inv
      (h1w y.val y.property)
  have hmul : ∀ y : O, (1 + w y) * invW y = 1 := fun y =>
    mul_inv_cancel₀ (h1w y.val y.property)
  have ht_sm : Smooth p (fun y : O => slot t (h y.val)) := (inputs hO p hh t).property
  have hsum_fn : ∀ (l' : List (Fin n)) (y : O),
      iterD p l' (inputs hO p hhT t).val y =
        ((prodRule l').map fun q => evalInvFn p w invW q.1 y *
          iterD p q.2 (fun z : O => slot t (h z.val)) y).sum := by
    intro l'
    induction l' with
    | nil =>
      intro y
      simp only [prodRule, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        evalInvFn, iterD, inputs, hTilde, slot]
      simp [invW]
    | cons i l' ih =>
      intro y
      have hfun : iterD p l' (inputs hO p hhT t).val =
          fun z => ((prodRule l').map fun q => evalInvFn p w invW q.1 z *
            iterD p q.2 (fun z' : O => slot t (h z'.val)) z).sum := funext ih
      change partialD p i (iterD p l' (inputs hO p hhT t).val) y = _
      rw [hfun]
      have hF := frame hO p
      have hlist : ∀ L : List (InvExpr n × List (Fin n)),
          partialD p i (fun z => (L.map fun q => evalInvFn p w invW q.1 z *
            iterD p q.2 (fun z' : O => slot t (h z'.val)) z).sum) y =
          ((L.flatMap fun q => [(diffInv i q.1, q.2), (q.1, i :: q.2)]).map fun q =>
            evalInvFn p w invW q.1 y *
              iterD p q.2 (fun z' : O => slot t (h z'.val)) y).sum := by
        intro L
        induction L with
        | nil =>
          simp only [List.map_nil, List.sum_nil, List.flatMap_nil]
          exact congrFun ((calculus p).d_const i 0) y
        | cons q L ihL =>
          let f1 : O → ℝ := fun z => evalInvFn p w invW q.1 z *
              iterD p q.2 (fun z' : O => slot t (h z'.val)) z
          let f2 : O → ℝ := fun z => (L.map fun q' => evalInvFn p w invW q'.1 z *
              iterD p q'.2 (fun z' : O => slot t (h z'.val)) z).sum
          have hsm_q : Smooth p f1 :=
            fun z => (evalInvFn_smooth hO hw hinv q.1 z).mul ((ht_sm.iter hO q.2) z)
          have hsm_L : Smooth p f2 := by
            clear ihL hsm_q f1
            change Smooth p (fun z => (L.map fun q' => evalInvFn p w invW q'.1 z *
              iterD p q'.2 (fun z' : O => slot t (h z'.val)) z).sum)
            induction L with
            | nil => exact fun _ => contDiffAt_const
            | cons a L' ih' =>
              simp only [List.map_cons, List.sum_cons]
              exact fun z => ((evalInvFn_smooth hO hw hinv a.1 z).mul
                ((ht_sm.iter hO a.2) z)).add (ih' z)
          simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append,
            List.map_nil, List.sum_nil, add_zero]
          have hsum_step := hF.sum i f1 f2 hsm_q hsm_L y
          change partialD p i (fun z => f1 z + f2 z) y = partialD p i f1 y + partialD p i f2 y at hsum_step
          have hprod_step := hF.product i (evalInvFn p w invW q.1)
            (iterD p q.2 (fun z' : O => slot t (h z'.val)))
            (evalInvFn_smooth hO hw hinv q.1) (ht_sm.iter hO q.2) y
          change partialD p i f1 y =
            partialD p i (evalInvFn p w invW q.1) y * iterD p q.2 (fun z' : O => slot t (h z'.val)) y +
              evalInvFn p w invW q.1 y * partialD p i (iterD p q.2 (fun z' : O => slot t (h z'.val))) y at hprod_step
          change partialD p i (fun z => f1 z + f2 z) y = _
          rw [hsum_step, hprod_step, partialD_evalInvFn hO hw hinv hmul i q.1 y,
            show partialD p i f2 y = _ from ihL]
          rfl
      exact hlist (prodRule l')
  rw [hsum_fn l x]
  unfold scaledData
  let ev : (Tower n k (Mat n) →L[ℝ] ℝ) →+ ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (jet k h x.val)).toAddMonoidHom
  change ev (((prodRule l).map fun q => evalInv k (jet k Z x.val) q.1 • tensorData k t q.2).sum) = _
  rw [map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun q hq => ?_
  have ⟨h1, h2⟩ := prodRule_depth l q hq
  change evalInv k (jet k Z x.val) q.1 * tensorData k t q.2 (jet k h x.val) = _
  rw [evalInv_jet_eq hO hZ x q.1 (h1.trans hl),
    tensor_reads hO p x hh k t q.2 (h2.trans hl)]
  rfl

lemma gatherX_reads {O : Set (Space n)} {p x : O} (hO : IsOpen O)
    {Z : R n → R (q + 1)} (hZ : OnPatch O Z) (k : ℕ) :
    Expr.Reads k (fields hO p (fun y => (projXLin q).contDiff.contDiffAt.comp y.val (hZ y)))
      x (gatherX k (jet k Z x.val)) := by
  intro t hl
  have h := probe_apply hO p hZ (ContinuousLinearMap.proj t.1.castSucc) (word_exists t.2).choose hl x
  exact h

private lemma contDiffAt_smul_clm {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → ℝ} {g : E → (F →L[ℝ] ℝ)} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun w => f w • g w) x :=
  hf.smul hg

/-- Build `GenMachine (confOp n q) k` from any conformal algebraic plan `ConfPlan.Inverts A b`
with `confBudget A b ≤ k`. -/
def confMachine {A : ConfPlan.System n q} {b : RingX n q}
    (hA : ConfPlan.Inverts A b) (hk : confBudget A b ≤ k) :
    GenMachine (confOp n q) k where
  domain := {z : Tower n k (R (q + 1)) | MvPolynomial.aeval (gatherX k z) b ≠ 0 ∧
    1 + probeW k [] z ≠ 0}
  coeff := fun z =>
    ContinuousLinearMap.pi fun r : Fin (q + 1) =>
      if hr : r.val < q then
        confComponent A b (some ⟨r.val, hr⟩) (gatherX k z) (scaledData k z)
      else
        (-2 * (1 + probeW k [] z)) • confComponent A b none (gatherX k z) (scaledData k z)
  isOpen :=
    (isOpen_ne_fun
      (contDiff_iff_contDiffAt.mpr fun _ =>
        Expr.polynomial_smooth (z := gatherX k) (fun t => (gatherX_smooth k t).contDiffAt) b).continuous
      continuous_const).inter
    (isOpen_ne_fun (continuous_const.add (probeW_smooth k []).continuous) continuous_const)
  regular := by
    intro z hz
    let L : (Fin (q + 1) → Tower n k (Mat n) →L[ℝ] ℝ) ≃L[ℝ] (Tower n k (Mat n) →L[ℝ] R (q + 1)) :=
      ContinuousLinearMap.piEquivL ℝ (Tower n k (Mat n)) (fun _ : Fin (q + 1) => ℝ)
    let c : Tower n k (R (q + 1)) → Fin (q + 1) → (Tower n k (Mat n) →L[ℝ] ℝ) :=
      fun w r =>
        if hr : r.val < q then
          confComponent A b (some ⟨r.val, hr⟩) (gatherX k w) (scaledData k w)
        else
          (-2 * (1 + probeW k [] w)) • confComponent A b none (gatherX k w) (scaledData k w)
    have hc : ContDiffAt ℝ ∞ c z := by
      refine contDiffAt_pi.mpr fun r => ?_
      dsimp only [c]
      split_ifs with hr
      · exact confComponent_smooth (fun t => (gatherX_smooth k t).contDiffAt)
          (scaledData_smooth hz.2) A b hz.1 (some ⟨r.val, hr⟩)
      · have hsc : ContDiffAt ℝ ∞ (fun w : Tower n k (R (q + 1)) => -2 * (1 + probeW k [] w)) z :=
          contDiffAt_const.mul (contDiffAt_const.add (probeW_smooth k []).contDiffAt)
        have hcomp := confComponent_smooth (fun t => (gatherX_smooth k t).contDiffAt)
          (scaledData_smooth hz.2) A b hz.1 none
        exact contDiffAt_smul_clm hsc hcomp
    have hL : ContDiff ℝ ∞ (fun w : Fin (q + 1) → Tower n k (Mat n) →L[ℝ] ℝ => L w) :=
      ContinuousLinearEquiv.contDiff (𝕜 := ℝ)
        (E := Fin (q + 1) → Tower n k (Mat n) →L[ℝ] ℝ)
        (F := Tower n k (Mat n) →L[ℝ] R (q + 1)) L
    exact (hL.contDiffAt.comp (f := c) z hc).contDiffWithinAt
  solves := by
    intro Z h x hZ ht hh hs
    let dom := {z : Tower n k (R (q + 1)) | MvPolynomial.aeval (gatherX k z) b ≠ 0 ∧
      1 + probeW k [] z ≠ 0}
    have hdom_open : IsOpen dom :=
      (isOpen_ne_fun
        (contDiff_iff_contDiffAt.mpr fun _ =>
          Expr.polynomial_smooth (z := gatherX k) (fun t => (gatherX_smooth k t).contDiffAt) b).continuous
        continuous_const).inter
      (isOpen_ne_fun (continuous_const.add (probeW_smooth k []).continuous) continuous_const)
    have he_dom : ∀ᶠ y in 𝓝 x, jet k Z y ∈ dom :=
      (jet_smooth hZ.atPt k).continuousAt (hdom_open.mem_nhds ht)
    obtain ⟨O, hO_sub, ho, hxO⟩ := _root_.mem_nhds_iff.mp (((hZ.and hh).and hs).and he_dom)
    let p : O := ⟨x, hxO⟩
    have hZ_O : OnPatch O Z := fun y => (hO_sub y.property).1.1.1
    have hh_O : OnPatch O h := fun y => (hO_sub y.property).1.1.2
    have hsym_O : SymmetricOn O h := fun _ hy => (hO_sub hy).1.2
    have hX_O : OnPatch O (projX Z) := fun y =>
      (projXLin q).contDiff.contDiffAt.comp y.val (hZ_O y)
    have h1w_O : ∀ y ∈ O, 1 + projW Z y ≠ 0 := by
      intro y hy
      have h0 : probeW k [] (jet k Z y) = projW Z y :=
        probe_apply ho p hZ_O (projWLin q) [] (Nat.zero_le k) ⟨y, hy⟩
      rw [← h0]
      exact (hO_sub hy).2.2
    have hclear : Clear b (fields ho p hX_O) := by
      intro y
      have h1 := Expr.read_weight (gatherX_reads (p := p) ho hZ_O k (x := y)) ((le_max_left _ _).trans hk)
      exact h1 ▸ (hO_sub y.property).2.1
    let hTilde : R n → Mat n := fun y => (1 + projW Z y)⁻¹ • h y
    have hhT : OnPatch O hTilde := fun y =>
      ((contDiffAt_const.add ((projWLin q).contDiff.contDiffAt.comp y.val (hZ_O y))).inv
        (h1w_O y.val y.property)).smul (hh_O y)
    obtain ⟨V, σ, hsol, hread⟩ := confSolve_all (F := Tower n k (Mat n)) ho
      (fields ho p hX_O) (inputs ho p hhT) A b hA hk hclear
    let W : R n → R (q + 1) := fun y =>
      (ContinuousLinearMap.pi fun r : Fin (q + 1) =>
        if hr : r.val < q then
          confComponent A b (some ⟨r.val, hr⟩) (gatherX k (jet k Z y)) (scaledData k (jet k Z y))
        else
          (-2 * (1 + probeW k [] (jet k Z y))) •
            confComponent A b none (gatherX k (jet k Z y)) (scaledData k (jet k Z y))) (jet k h y)
    have hW_X : ∀ y : O, ∀ r : Fin q, projX W y.val r = (V r).val y := by
      intro y r
      simp only [projX, projXLin, W, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
        Fin.val_castSucc, dite_eq_left r.isLt]
      exact (hread y _ _ _ (gatherX_reads ho hZ_O k) (scaledData_reads ho hZ_O h1w_O hh_O y)).1 r
    have hW_sigma : projW W x = -2 * (1 + projW Z x) * σ.val p := by
      have hnot : ¬ (Fin.last q).val < q := Nat.lt_irrefl q
      have h0 : probeW k [] (jet k Z x) = projW Z x :=
        probe_apply ho p hZ_O (projWLin q) [] (Nat.zero_le k) p
      have hW_val : projW W x =
          (-2 * (1 + probeW k [] (jet k Z x))) *
            confComponent A b none (gatherX k (jet k Z x)) (scaledData k (jet k Z x)) (jet k h x) := by
        simp only [projW, projWLin, W, ContinuousLinearMap.proj_apply, ContinuousLinearMap.pi_apply,
          dite_eq_right hnot]
        rfl
      rw [hW_val, h0, (hread p _ _ _ (gatherX_reads ho hZ_O k) (scaledData_reads ho hZ_O h1w_O hh_O p)).2]
    have hWX_smooth : OnPatch O (projX W) := by
      intro y
      have heq : projX W =ᶠ[𝓝 y.val] fun z => fun r => (V r).val (retract p z) := by
        filter_upwards [ho.eventually_mem y.property] with z hz
        funext r
        have hret : retract p z = ⟨z, hz⟩ := by simp [retract, hz]
        rw [hret]
        exact hW_X ⟨z, hz⟩ r
      exact (contDiffAt_pi.mpr fun r => (V r).property y).congr_of_eventuallyEq heq
    funext i j
    change (1 + projW Z x) * Targets.variation (projX Z) (projX W) x i j +
      projW W x * phi (projX Z) x i j = h x i j
    have hvar : Targets.variation (projX Z) (projX W) x i j =
        linearMetric p (underlying (fields ho p hX_O)) (underlying V) p i j := by
      rw [variation_eq ho p p hX_O hWX_smooth]
      congr 1
      funext r y
      exact hW_X y r
    have hphi_eq : phi (projX Z) x i j =
        ∑ r : Fin q, partialD p i (underlying (fields ho p hX_O) r) p *
          partialD p j (underlying (fields ho p hX_O) r) p := by
      rw [phi, pair_eq]
      refine Finset.sum_congr rfl fun r _ => ?_
      change fderiv ℝ (projX Z) x (basisVector i) r * fderiv ℝ (projX Z) x (basisVector j) r =
        partialD p i (fun y : O => projX Z y.val r) p * partialD p j (fun y : O => projX Z y.val r) p
      rw [partial_eq ho p p hX_O, partial_eq ho p p hX_O]
    have heq_ij : conformalLinearChart p (underlying (fields ho p hX_O)) (underlying V) σ.val p i j =
        (1 + projW Z x)⁻¹ * h x i j := by
      refine (hsol p i j).trans ?_
      change (1 + projW Z x)⁻¹ * h x (Sym2.mk i j).out.1 (Sym2.mk i j).out.2 = _
      rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out (Sym2.mk i j)) with ⟨a, d⟩ | ⟨a, d⟩
      · rw [a, d]
      · rw [a, d, hsym_O x hxO j i]
    rw [hvar, hW_sigma, hphi_eq]
    have hfact : (1 + projW Z x) * linearMetric p (underlying (fields ho p hX_O)) (underlying V) p i j +
        -2 * (1 + projW Z x) * σ.val p *
          ∑ r : Fin q, partialD p i (underlying (fields ho p hX_O) r) p *
            partialD p j (underlying (fields ho p hX_O) r) p =
        (1 + projW Z x) *
          conformalLinearChart p (underlying (fields ho p hX_O)) (underlying V) σ.val p i j := by
      unfold conformalLinearChart; ring
    rw [hfact, heq_ij, ← mul_assoc, mul_inv_cancel₀ (h1w_O x hxO), one_mul]

end OperatorAndMachine

-- ============================================================================
-- Section 2: Manifold Patching for `confOp`, `log_small`, and `ConformalLocallyOpen`
-- ============================================================================

section ManifoldConformalOpen

variable {n q k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]

def confMetricMap (n : ℕ) {q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (Z : M → R (q + 1)) : Tensors n M :=
  fun c x => (1 + projWLin q (Z (c.val.symm x))) • metric (n := n) (fun p => projXLin q (Z p)) c x

lemma confMetricMap_eq_eval (Z : M → R (q + 1)) (c : Chart n M) (x : R n) :
    confMetricMap n Z c x = confEval (localMap Z c) x := rfl

lemma confMetricMap_pairXW_zero (X : M → R q) :
    confMetricMap n (pairXW X (fun _ => 0)) = metric (n := n) X := by
  funext c x
  simp [confMetricMap]

lemma smoothMap_pairXW {X : M → R q} {w : M → ℝ}
    (hX : SmoothMap n X) (hw : SmoothScalar n w) :
    SmoothMap n (pairXW X w) := by
  intro c
  apply (onPatch_iff c.val.open_target _).mp
  intro x
  refine contDiffAt_pi.mpr fun r => ?_
  by_cases hr : r.val < q
  · have heq : (fun y => localMap (pairXW X w) c y r) = fun y => localMap X c y ⟨r.val, hr⟩ := by
      funext y; simp [localMap, pairXW, hr]
    rw [heq]
    exact (contDiffAt_pi.mp (patch_of_map hX c x)) ⟨r.val, hr⟩
  · have heq : (fun y => localMap (pairXW X w) c y r) = localScalar w c := by
      funext y; simp [localMap, localScalar, pairXW, hr]
    rw [heq]
    exact hw c x

lemma smoothMap_projX {Z : M → R (q + 1)} (hZ : SmoothMap n Z) :
    SmoothMap n (fun p => projXLin q (Z p)) := fun c =>
  (projXLin q).contDiff.contDiffOn.comp (hZ c) (mapsTo_univ _ _)

lemma smoothScalar_projW {Z : M → R (q + 1)} (hZ : SmoothMap n Z) :
    SmoothScalar n (fun p => projWLin q (Z p)) := fun c x =>
  (projWLin q).contDiff.contDiffAt.comp x.val (patch_of_map hZ c x)

lemma smoothTensor_smul_scalar [IsManifold 𝓘(ℝ, R n) ∞ M]
    {f : M → ℝ} {g : Tensors n M} (hf : SmoothScalar n f) (hg : SmoothTensor g) :
    SmoothTensor (fun c x => f (c.val.symm x) • g c x) := by
  refine ⟨fun c => ?_, fun c x hx a b => ?_, fun c d x hx hxd a b => ?_⟩
  · apply (onPatch_iff c.val.open_target _).mp
    intro x
    exact (hf c x).smul ((hg.1 c).contDiffAt (c.val.open_target.mem_nhds x.property))
  · simp [hg.2.1 c x hx a b]
  · simp only [Pi.smul_apply, smul_eq_mul, hg.2.2 c d x hx hxd a b, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [d.val.left_inv hxd]
    ring

lemma confMetricMap_tensor [IsManifold 𝓘(ℝ, R n) ∞ M]
    {Z : M → R (q + 1)} (hZ : SmoothMap n Z) :
    SmoothTensor (confMetricMap n Z) := by
  have hf : SmoothScalar n (fun p => 1 + projWLin q (Z p)) :=
    fun c x => contDiffAt_const.add (smoothScalar_projW hZ c x)
  exact smoothTensor_smul_scalar hf (metric_tensor (smoothMap_projX hZ))

lemma confMetricMap_place (D : Cover n M) (ρ : Partition n M) (i : ℕ) (Z : M → R (q + 1))
    (h : Tensors n M) {v : R n → R (q + 1)}
    (he : confEval (localMap Z (D.chart i) + v) =
      confEval (localMap Z (D.chart i)) + cut ρ i h (D.chart i))
    {x : R n} (hx : x ∈ (D.chart i).val.target) :
    (confMetricMap n (Z + place (D.chart i) v) - confMetricMap n Z) (D.chart i) x =
      ρ i ((D.chart i).val.symm x) • h (D.chart i) x := by
  have hh : localMap (Z + place (D.chart i) v) (D.chart i) =ᶠ[𝓝 x]
      localMap Z (D.chart i) + v :=
    (EventuallyEq.refl _ (localMap Z (D.chart i))).add (place_germ hx v)
  have he' := congrFun he x
  rw [Pi.add_apply, (cut_in ρ i h hx).eq_of_nhds] at he'
  change confEval (localMap (Z + place (D.chart i) v) (D.chart i)) x -
    confEval (localMap Z (D.chart i)) x = _
  have E : confEval (localMap (Z + place (D.chart i) v) (D.chart i)) x =
      confEval (localMap Z (D.chart i) + v) x := (confOp n q).local_eq hh
  rw [E, he', add_sub_cancel_left]
  rfl

structure ConfPrepared (D : Cover n M) (S : GenMachine (confOp n q) k)
    (Z : M → R (q + 1)) : Prop where
  smooth : SmoothMap n Z
  fits : ∀ i, ∀ x ∈ outer D i, jet k (localMap Z (D.chart i)) x ∈ S.domain

structure ConfChange (D : Cover n M) (ρ : Partition n M) (Y : M → R (q + 1))
    (g : Tensors n M) (i m : ℕ) (r : Pos) (U : M → R (q + 1)) : Prop where
  smooth : SmoothMap n U
  off : ∀ p ∉ D.L i, U p = 0
  small : ∀ p ∈ D.L i, Control m (localMap U (D.chart i)) ((D.chart i).val p) r.val
  delta : ∀ c : Chart n M, ∀ x ∈ c.val.target, c.val.symm x ∈ D.L i →
    (confMetricMap n (Y + U) - confMetricMap n Y) c x = ρ i (c.val.symm x) • g c x

section PatchingRounds

variable [T2Space M] [IsManifold 𝓘(ℝ, R n) ∞ M]

lemma confOnePatch {D : Cover n M} {ρ : Partition n M} {S : GenMachine (confOp n q) k}
    {Z : M → R (q + 1)} {m : ℕ}
    (hρ : Inside ρ D) (P : ConfPrepared D S Z) (hm : k + 1 ≤ m)
    (i : ℕ) (r : Pos) :
    ∃ ε : Pos, ∀ {Y : M → R (q + 1)} {g : Tensors n M}, SmoothMap n Y → SmoothTensor g →
      (∀ p ∈ D.L i, Control (loss m) (localMap (Y - Z) (D.chart i)) ((D.chart i).val p) ε.val) →
      (∀ p ∈ D.L i, Control (loss m) (g (D.chart i)) ((D.chart i).val p) ε.val) →
      ∃ U, ConfChange D ρ Y g i m r U := by
  obtain ⟨b, hb, H⟩ := genLocalized S hm (D.compact_image i) (outer_compact D i)
    (inner_nested D i) (fun _ hx => reg_map P.smooth (outer_in D i hx)) (P.fits i) r.property
  obtain ⟨a, ha⟩ := cut_small hρ i (loss m) hb
  refine ⟨⟨min b a.val, lt_min hb a.property⟩, ?_⟩
  intro Y g hY hg h₁ h₂
  have he := cut_smooth hρ i hg
  have hb' := ha hg (fun p hp => (h₂ p hp).mono le_rfl (min_le_right _ _))
  have hu : ∀ x ∈ outer D i,
      Control (loss m) (localMap Y (D.chart i) - localMap Z (D.chart i)) x b := by
    rintro _ ⟨p, hp, rfl⟩
    exact (h₁ p hp).mono le_rfl (min_le_left _ _)
  obtain ⟨v, hv, ho, hs, eq⟩ := H (fun x hx => reg_map hY (outer_in D i hx)) hu he
    (cut_symm ρ i hg _) (cut_off hρ i g) hb'
  have hU : SmoothMap n (place (D.chart i) v) :=
    extend_local (D.chart i) (D.large i).isClosed (D.inside i) (fun _ => place_off ho)
      (fun x => hv.contDiffAt.congr_of_eventuallyEq (place_germ x.property v))
  refine ⟨_, hU, fun _ => place_off ho, fun p hp => (hs _).congr
    (place_germ ((D.chart i).val.map_source (D.inside i hp)) v).symm, ?_⟩
  intro c x hx hp
  have hu : x ∈ overlap c (D.chart i) := ⟨hx, D.inside i hp⟩
  apply tensor_scale ((confMetricMap_tensor (hY.add hU)).sub (confMetricMap_tensor hY)) hg hu
  rw [confMetricMap_place D ρ i Y g eq (switched hu).1]
  simp only [changeCoord, Function.comp_apply, (D.chart i).val.left_inv (D.inside i hp)]

lemma confBatch_small {C D : Cover n M} {ρ : Partition n M}
    (H : Refinement C D) (r : Gauge) (m q : ℕ) :
    ∃ t : Gauge, ∀ {Y : M → R (q + 1)} {g : Tensors n M} {U₀ : ℕ → M → R (q + 1)},
      (∀ i, ConfChange D ρ Y g i m (t i) (U₀ i)) → ∀ a : ℕ,
      Box D m (half r) (localMap (batch D a U₀)) := by
  obtain ⟨t, ht⟩ := transfer D (tests D m r) (q + 1)
  refine ⟨t, ?_⟩
  intro Y g U₀ hu a j p hp
  have hc := D.inside j hp
  by_cases hh : ∃ i, Active D a p i
  · obtain ⟨i, hi⟩ := hh
    have he := batch_germ H hi (fun l => (hu l).off)
    exact (ht i j p hi.2 hp _ (hu i).smooth ((hu i).small p hi.2)).congr
      (he.symm.comp_tendsto ((D.chart j).val.tendsto_symm hc))
  · have he := (batch_empty D U₀ hh).comp_tendsto ((D.chart j).val.tendsto_symm hc)
    rw [control_iff, localMap, jet_zero he, norm_zero]
    exact ((half r j).property).le

omit [IsManifold 𝓘(ℝ, R n) ∞ M] in
lemma confBatch_delta {C D : Cover n M} {ρ : Partition n M}
    {Y : M → R (q + 1)} {g : Tensors n M} {U₀ : ℕ → M → R (q + 1)}
    {b : ℕ} {r : Gauge} {c : Chart n M} {x : R n}
    (H : Refinement C D) (hρ : Inside ρ D)
    (hu : ∀ i, ConfChange D ρ Y g i b (r i) (U₀ i)) (a : ℕ) (hx : x ∈ c.val.target) :
    confMetricMap n (Y + batch D a U₀) c x =
      confMetricMap n Y c x + Weight ρ a (c.val.symm x) • g c x := by
  by_cases hh : ∃ i, Active D a (c.val.symm x) i
  · obtain ⟨i, hi⟩ := hh
    rw [weight_active H hρ hi]
    have he := (hu i).delta c x hx hi.2
    have hg := local_congr hx ((EventuallyEq.refl _ Y).add
      (batch_germ H hi (fun j => (hu j).off)))
    have eq : confMetricMap n (Y + batch D a U₀) c x = confMetricMap n (Y + U₀ i) c x :=
      (confOp n q).local_eq hg
    rw [eq, ← he, Pi.sub_apply, Pi.sub_apply, add_sub_cancel]
  · have hg := local_congr hx ((EventuallyEq.refl _ Y).add (batch_empty D U₀ hh))
    rw [add_zero] at hg
    rw [weight_empty hρ hh, zero_smul, add_zero]
    exact (confOp n q).local_eq hg

lemma confRounds {C D : Cover n M} {ρ : Partition n M} {S : GenMachine (confOp n q) k}
    {Z : M → R (q + 1)} (H : Refinement C D) (hρ : Inside ρ D) (P : ConfPrepared D S Z)
    (b : ℕ) {m : ℕ} (hm : k + 1 ≤ m) (r : Gauge) :
    ∃ (l : ℕ) (s : Gauge), ∀ g : Tensors n M, SmoothTensor g → Box D l s g →
      ∃ Z' : M → R (q + 1), SmoothMap n Z' ∧ Box D m r (localMap (Z' - Z)) ∧
        ∀ c : Chart n M, ∀ x ∈ c.val.target,
          confMetricMap n Z' c x = confMetricMap n Z c x + partialWeight ρ b (c.val.symm x) • g c x := by
  induction b generalizing m r with
  | zero =>
    refine ⟨m, r, fun g _ _ => ⟨Z, P.smooth, ?_, ?_⟩⟩
    · intro i p _ l _
      rw [sub_self]
      change ‖iteratedFDeriv ℝ l (0 : R n → R (q + 1)) _‖ ≤ _
      simpa using (r i).property.le
    · intro c x _
      simp [partialWeight]
  | succ a ih =>
    obtain ⟨t, ht⟩ := confBatch_small (ρ := ρ) H r m q
    choose ε he using fun i => confOnePatch hρ P hm i (t i)
    obtain ⟨l, s, hs⟩ := ih (m := max m (loss m)) (hm.trans (le_max_left _ _)) (meet (half r) ε)
    refine ⟨max l (loss m), meet s ε, ?_⟩
    intro g hg hb
    obtain ⟨Y, hY, hy, hstep⟩ := hs g hg hb.left
    choose U₀ hu using fun i => he i hY hg (hy.right i) (hb.right i)
    have hU := batch_smooth H (fun i => (hu i).smooth) (fun i => (hu i).off) a
    refine ⟨Y + batch D a U₀, hY.add hU, add_small P.smooth hY hU hy.left (ht hu a), ?_⟩
    intro c x hx
    rw [confBatch_delta H hρ hu a hx, hstep c x hx, partialWeight, partialWeight,
      Finset.sum_range_succ, add_smul, add_assoc]

end PatchingRounds

-- ============================================================================
-- Smallness of `-(1/2) * Real.log (1 + f)` in `C^a` and Scalar Window Helpers
-- ============================================================================

lemma abs_neg_half_log_one_add_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |-(1 / 2 : ℝ) * Real.log (1 + t)| ≤ |t| := by
  have h1 : 1 / 2 ≤ 1 + t := by linarith [(abs_le.mp ht).1]
  have hpos : 0 < 1 + t := by linarith
  have hup : Real.log (1 + t) ≤ 2 * |t| := by
    have h := Real.log_le_sub_one_of_pos hpos
    linarith [le_abs_self t, abs_nonneg t]
  have hlow : -(2 * |t|) ≤ Real.log (1 + t) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h
    have hfrac : (1 + t)⁻¹ - 1 ≤ 2 * |t| := by
      have heq : (1 + t)⁻¹ - 1 = (-t) / (1 + t) := by field_simp; ring
      rw [heq, div_le_iff₀ hpos]
      have hnt : -t ≤ |t| := neg_le_abs t
      nlinarith [abs_nonneg t]
    linarith
  rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have habs : |Real.log (1 + t)| ≤ 2 * |t| := abs_le.mpr ⟨hlow, hup⟩
  linarith

/-- Uniform `C^a` smallness of `y ↦ -(1/2) * Real.log (1 + f y)` from `C^a` smallness of `f`. -/
lemma log_small (n a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ {f : R n → ℝ} {x : R n},
      Reg f x → Control a f x δ →
      Control a (fun y => -(1 / 2 : ℝ) * Real.log (1 + f y)) x ε := by
  let ψ : ℝ → ℝ := fun t => -(1 / 2 : ℝ) * (1 + t)⁻¹
  have hψ_reg : ∀ t ∈ closedBall (0 : ℝ) (1 / 2), ContDiffAt ℝ ∞ ψ t := by
    intro t ht
    have hpos : 1 + t ≠ 0 := by
      have : |t| ≤ 1 / 2 := by simpa [mem_closedBall_zero_iff] using ht
      linarith [(abs_le.mp this).1]
    exact contDiffAt_const.mul ((contDiffAt_const.add contDiffAt_id).inv hpos)
  obtain ⟨C, hC1, hC⟩ := compact_control (isCompact_closedBall (0 : ℝ) (1 / 2)) hψ_reg a
  let Lsm : Lin ℝ (Lin (R n →L[ℝ] ℝ) (R n →L[ℝ] ℝ)) := ContinuousLinearMap.lsmul ℝ ℝ
  let M : ℝ := ‖Lsm‖ * 2 ^ a * (a.factorial * C) + 1
  have hM : 0 < M := by unfold M; positivity
  let δ : ℝ := min (1 / 2) (min ε (ε / M))
  have hδ_pos : 0 < δ := by unfold δ; positivity
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_eps : δ ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_M : δ ≤ ε / M := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ_pos, hδ_half, fun {f x} hf hctrl => ?_⟩
  have hfx_half : |f x| ≤ 1 / 2 := by
    have h0 := hctrl.val
    rw [Real.norm_eq_abs] at h0
    exact h0.trans hδ_half
  have h1f_pos : ∀ᶠ y in 𝓝 x, 0 < 1 + f y := by
    have hcont : ContinuousAt (fun y => 1 + f y) x :=
      continuousAt_const.add hf.atPt.continuousAt
    exact hcont.eventually (Ioi_mem_nhds (by linarith [(abs_le.mp hfx_half).1]))
  have hderiv : fderiv ℝ (fun y => -(1 / 2 : ℝ) * Real.log (1 + f y)) =ᶠ[𝓝 x]
      fun y => ψ (f y) • fderiv ℝ f y := by
    filter_upwards [hf, h1f_pos] with y hfy hpos
    have hdiff : DifferentiableAt ℝ f y := hfy.differentiableAt (by simp)
    have h1 : HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * Real.log (1 + t)) (ψ (f y)) (f y) := by
      have hlog : HasDerivAt (fun t : ℝ => Real.log (1 + t)) ((1 + f y)⁻¹ * 1) (f y) :=
        (Real.hasDerivAt_log (ne_of_gt hpos)).comp (f y)
          ((hasDerivAt_const (f y) (1 : ℝ)).add (hasDerivAt_id (f y)) |>.congr_deriv (by ring))
      simpa [ψ] using hlog.const_mul (-(1 / 2 : ℝ))
    have hcomp := h1.comp_hasFDerivAt y hdiff.hasFDerivAt
    exact hcomp.fderiv
  intro i hi
  cases i with
  | zero =>
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    exact (abs_neg_half_log_one_add_le hfx_half).trans
      ((by simpa [Real.norm_eq_abs] using hctrl.val : |f x| ≤ δ).trans hδ_eps)
  | succ j =>
    rw [← norm_iteratedFDeriv_fderiv, (hderiv.iteratedFDeriv ℝ j).eq_of_nhds]
    have hctrl1 : Control (0 + a) f x 1 := by
      simpa only [Nat.zero_add] using hctrl.mono le_rfl (hδ_half.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))
    have hf_grow : Growth 0 a f x 1 1 := hctrl1.growth le_rfl
    have hψ_reg_at : Reg ψ (f x) := by
      have hopen : IsOpen {t : ℝ | 1 + t ≠ 0} :=
        isOpen_ne_fun (continuous_const.add continuous_id) continuous_const
      filter_upwards [hopen.eventually_mem (by linarith [(abs_le.mp hfx_half).1] : 1 + f x ≠ 0)] with t ht
      exact contDiffAt_const.mul ((contDiffAt_const.add contDiffAt_id).inv ht)
    have hcomp := hf_grow.comp (u := ψ) le_rfl le_rfl hf hψ_reg_at
      (hC (f x) (by simpa [mem_closedBall_zero_iff] using hfx_half))
    have hψf_ctrl : Control j (ψ ∘ f) x (a.factorial * C) := by
      intro m hm
      have h := hcomp m (by omega)
      simpa using h
    have hdf_ctrl : Control j (fderiv ℝ f) x δ :=
      ctrl_deriv (hctrl.mono (by omega : j + 1 ≤ a) le_rfl)
    have hbilin := ctrl_bilin hψf_ctrl hdf_ctrl (hψ_reg_at.comp hf) hf.deriv Lsm
    refine (hbilin j le_rfl).trans ?_
    have h2 : (2 : ℝ) ^ j ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) (by omega)
    have hstep : ‖Lsm‖ * 2 ^ j * (↑a.factorial * C) * δ ≤ M * δ := by
      unfold M
      have : 0 ≤ ‖Lsm‖ * (↑a.factorial * C) * δ := by positivity
      have h1 : ‖Lsm‖ * 2 ^ j * (↑a.factorial * C) * δ ≤ ‖Lsm‖ * 2 ^ a * (↑a.factorial * C) * δ := by
        nlinarith [norm_nonneg Lsm, hC1, hδ_pos]
      nlinarith
    exact hstep.trans (by
      calc M * δ ≤ M * (ε / M) := mul_le_mul_of_nonneg_left hδ_M hM.le
        _ = ε := mul_div_cancel₀ ε hM.ne')

/-- Lift a scalar function `f : M → ℝ` to `M → R 1` preserving all `C^k` norms identically. -/
def liftScalar {α : Type*} (f : α → ℝ) (x : α) : R 1 := fun _ => f x

def liftScalarEquiv : ℝ ≃ₗᵢ[ℝ] R 1 where
  toFun := fun t _ => t
  invFun := fun v => v 0
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
  left_inv := fun _ => rfl
  right_inv := fun v => by funext i; fin_cases i; rfl
  norm_map' := fun t => by
    rw [Pi.norm_def]
    simp [Finset.univ_unique]

lemma smoothMap_liftScalar {f : M → ℝ} (hf : SmoothScalar n f) :
    SmoothMap n (liftScalar f) := fun c =>
  (onPatch_iff c.val.open_target _).mp fun x => contDiffAt_pi.mpr fun _ => hf c x

lemma norm_iteratedFDeriv_liftScalar {f : R n → ℝ} {x : R n} (l : ℕ) :
    ‖iteratedFDeriv ℝ l (liftScalar f) x‖ = ‖iteratedFDeriv ℝ l f x‖ := by
  have he : liftScalar f = (liftScalarEquiv : ℝ → R 1) ∘ f := rfl
  rw [he, liftScalarEquiv.norm_iteratedFDeriv_comp_left]

lemma control_liftScalar_iff {f : R n → ℝ} {x : R n} (a : ℕ) (B : ℝ) :
    Control a (liftScalar f) x B ↔ Control a f x B := by
  simp only [Control, norm_iteratedFDeriv_liftScalar]

lemma close_scalar_of_lift {u u' : M → ℝ} (hu : SmoothScalar n u) (hu' : SmoothScalar n u')
    (w : Window n M) (h : Close w (localMap (liftScalar u)) (localMap (liftScalar u'))) :
    Close w (localScalar u) (localScalar u') := by
  intro j p hp
  have hx := (w.chart j).val.map_source (w.inside j hp)
  have hj := h j p hp
  have hu_at : ContDiffAt ℝ ∞ (localScalar u (w.chart j)) ((w.chart j).val p) := hu (w.chart j) ⟨_, hx⟩
  have hu'_at : ContDiffAt ℝ ∞ (localScalar u' (w.chart j)) ((w.chart j).val p) := hu' (w.chart j) ⟨_, hx⟩
  have hsub1 : jet w.order (localMap (liftScalar u) (w.chart j)) ((w.chart j).val p) -
      jet w.order (localMap (liftScalar u') (w.chart j)) ((w.chart j).val p) =
      jet w.order (liftScalar (localScalar (u - u') (w.chart j))) ((w.chart j).val p) := by
    have h1 := jet_sub (k := w.order)
      (contDiffAt_pi.mpr fun _ : Fin 1 => hu_at) (contDiffAt_pi.mpr fun _ : Fin 1 => hu'_at)
    exact h1.symm
  have hsub2 : jet w.order (localScalar u (w.chart j)) ((w.chart j).val p) -
      jet w.order (localScalar u' (w.chart j)) ((w.chart j).val p) =
      jet w.order (localScalar (u - u') (w.chart j)) ((w.chart j).val p) := by
    rw [← jet_sub hu_at hu'_at]
    rfl
  rw [hsub1] at hj
  rw [hsub2]
  have hnorm : ‖jet w.order (liftScalar (localScalar (u - u') (w.chart j))) ((w.chart j).val p)‖ =
      ‖jet w.order (localScalar (u - u') (w.chart j)) ((w.chart j).val p)‖ := by
    simp only [Pi.norm_def, jet]
    congr 1
    refine Finset.sup_congr rfl fun b _ => ?_
    exact NNReal.eq (norm_iteratedFDeriv_liftScalar b.val)
  rwa [← hnorm]

lemma scalar_to_window [T2Space M] [IsManifold 𝓘(ℝ, R n) ∞ M]
    (D : Cover n M) (v : Window n M) :
    ∃ r : Gauge, ∀ u u' : M → ℝ, SmoothScalar n u → SmoothScalar n u' →
      Box D v.order r (localScalar (u' - u)) → Close v (localScalar u) (localScalar u') := by
  obtain ⟨r, hr⟩ := to_window D v 1
  refine ⟨r, fun u u' hu hu' hbox => ?_⟩
  apply close_scalar_of_lift hu hu' v
  refine hr (liftScalar u) (liftScalar u') (smoothMap_liftScalar hu) (smoothMap_liftScalar hu') ?_
  intro i p hp
  have hfun : localMap (liftScalar u' - liftScalar u) (D.chart i) =
      liftScalar (localScalar (u' - u) (D.chart i)) := rfl
  rw [hfun]
  exact (control_liftScalar_iff v.order (r i).val).mpr (hbox i p hp)

/-- General nonlinear conformal openness theorem from any conformal plan `ConfPlan.Inverts A b`
on any smooth-open subset `U ⊆ C.admissible b k`. -/
theorem confLocallyOpen_of_plan [T2Space M] [SecondCountableTopology M]
    [IsManifold 𝓘(ℝ, R n) ∞ M]
    {C : Cover n M} {A : ConfPlan.System n q} {b : RingX n q} {U : Set (M → R q)}
    (hA : ConfPlan.Inverts A b) (hk : confBudget A b ≤ k)
    (hU_sub : U ⊆ C.admissible b k)
    (hU_open : ∀ X ∈ U, ∃ w : Window n M, ∀ Y, SmoothMap n Y →
      Close w (localMap X) (localMap Y) → Y ∈ U) :
    ConformalLocallyOpen n U := by
  obtain ⟨D, H⟩ := refine_cover C
  obtain ⟨ρ, hρ⟩ := D.split
  let S := confMachine hA hk
  intro X hX u hu v₁ v₂
  obtain ⟨wU, hwU⟩ := hU_open X hX
  let Z₀ : M → R (q + 1) := pairXW X (fun _ => 0)
  have hZ₀_sm : SmoothMap n Z₀ := smoothMap_pairXW (hU_sub hX).1 (fun _ _ => contDiffAt_const)
  have hP : ConfPrepared D S Z₀ := by
    refine ⟨hZ₀_sm, fun i x hx => ?_⟩
    rcases hx with ⟨p, hp, rfl⟩
    have hpK : p ∈ C.K (parent i) := H.inside i hp
    have hch : D.chart i = C.chart (parent i) := H.chart i
    have hX_good : denom b k (jet k (localMap X (D.chart i)) ((D.chart i).val p)) ≠ 0 := by
      rw [hch]
      exact (hU_sub hX).2 (parent i) _ ⟨p, hpK, rfl⟩
    have hgather_eq : gatherX k (jet k (localMap Z₀ (D.chart i)) ((D.chart i).val p)) =
        gather k (jet k (localMap X (D.chart i)) ((D.chart i).val p)) := by
      funext t
      have hx_t : (D.chart i).val p ∈ (D.chart i).val.target :=
        (D.chart i).val.map_source (D.inside i hp)
      have h1 := probe_apply (k := k) (D.chart i).val.open_target ⟨_, hx_t⟩
        (patch_of_map hZ₀_sm (D.chart i)) (ContinuousLinearMap.proj t.1.castSucc)
        (word_exists t.2).choose
      have h2 := probe_apply (k := k) (D.chart i).val.open_target ⟨_, hx_t⟩
        (patch_of_map (hU_sub hX).1 (D.chart i)) (ContinuousLinearMap.proj t.1)
        (word_exists t.2).choose
      by_cases hlen : (word_exists t.2).choose.length ≤ k
      · rw [gatherX, gather]
        have hcomp1 : (fun y : (D.chart i).val.target =>
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (q + 1) => ℝ) t.1.castSucc)
                (localMap Z₀ (D.chart i) y.val)) =
            fun y : (D.chart i).val.target =>
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) t.1)
                (localMap X (D.chart i) y.val) := by
          funext y; simp [localMap, Z₀, pairXW, t.1.isLt]
        exact (h1 hlen ⟨_, hx_t⟩).trans ((congrArg (fun fn => iterD _ _ fn _) hcomp1).trans (h2 hlen ⟨_, hx_t⟩).symm)
      · simp [gatherX, gather, probe, hlen]
    have hprobe0 : probeW k [] (jet k (localMap Z₀ (D.chart i)) ((D.chart i).val p)) = 0 := by
      have hx_t : (D.chart i).val p ∈ (D.chart i).val.target :=
        (D.chart i).val.map_source (D.inside i hp)
      have h1 := probe_apply (k := k) (D.chart i).val.open_target ⟨_, hx_t⟩
        (patch_of_map hZ₀_sm (D.chart i)) (projWLin q) [] (Nat.zero_le k) ⟨_, hx_t⟩
      simpa [probeW, projWLin, iterD, localMap, Z₀, pairXW] using h1
    exact show MvPolynomial.aeval (gatherX k (jet k (localMap Z₀ (D.chart i)) ((D.chart i).val p))) b ≠ 0 ∧
        1 + probeW k [] (jet k (localMap Z₀ (D.chart i)) ((D.chart i).val p)) ≠ 0 from
      ⟨by rw [hgather_eq]; exact hX_good, by rw [hprobe0]; norm_num⟩
  obtain ⟨r₁, hr₁⟩ := to_window D v₁ q
  obtain ⟨rU, hrU⟩ := to_window D wU q
  obtain ⟨r₂, hr₂⟩ := scalar_to_window D v₂
  choose δ₂ hδ₂_pos hδ₂_half hδ₂ using fun i => log_small n v₂.order (r₂ i).property
  let cX := ‖projXLin q‖ + 1
  let cW := ‖projWLin q‖ + 1
  have hcX : 0 < cX := by unfold cX; positivity
  have hcW : 0 < cW := by unfold cW; positivity
  let rZ : Gauge := fun i =>
    ⟨min (min ((r₁ i).val / cX) ((rU i).val / cX)) (min (δ₂ i / cW) (1 / (4 * cW))),
      by have := (r₁ i).property; have := (rU i).property; have := hδ₂_pos i; positivity⟩
  let m := max (k + 1) (max (max v₁.order wU.order) v₂.order)
  obtain ⟨l, s, hs⟩ := confRounds H hρ hP (n + 2) (le_max_left _ _) rZ
  let Lsm : Lin ℝ (Lin (Mat n) (Mat n)) := ContinuousLinearMap.lsmul ℝ ℝ
  have hexp_sm : SmoothScalar n (fun p => Real.exp (2 * u p)) := fun c x =>
    Real.contDiff_exp.contDiffAt.comp _ (contDiffAt_const.mul (hu c x))
  choose Be hBe1 hBe using fun i =>
    Nash.compact_control (outer_compact D i)
      (u := fun x => Real.exp (2 * u ((D.chart i).val.symm x)))
      (fun _ hx => hexp_sm (D.chart i) ⟨_, outer_in D i hx⟩) l
  let sIn : Gauge := fun i =>
    ⟨(s i).val / ((‖Lsm‖ + 1) * 2 ^ l * Be i),
      div_pos (s i).property (by have := hBe1 i; positivity)⟩
  refine ⟨tests D l sIn, fun h hh hclose => ?_⟩
  let g : Tensors n M := fun c x =>
    Real.exp (2 * u (c.val.symm x)) • (h c x - conformalMetric X u c x)
  have hnegexp_sm : SmoothScalar n (fun p => Real.exp (-2 * u p)) := fun c x =>
    Real.contDiff_exp.contDiffAt.comp _ ((contDiffAt_const (c := (-2 : ℝ))).mul (hu c x))
  have hX_conf : SmoothTensor (conformalMetric X u) :=
    smoothTensor_smul_scalar hnegexp_sm (metric_tensor (hU_sub hX).1)
  have hg_sm : SmoothTensor g := smoothTensor_smul_scalar hexp_sm (hh.sub hX_conf)
  have hg_box : Box D l s g := by
    intro i p hp
    have hx := (D.chart i).val.map_source (D.inside i hp)
    have hdiff : Control l (h (D.chart i) - conformalMetric X u (D.chart i))
        ((D.chart i).val p) (sIn i).val := from_close hX_conf hh hclose i p hp
    have hbe_at : Control l (fun x => Real.exp (2 * u ((D.chart i).val.symm x)))
        ((D.chart i).val p) (Be i) := hBe i _ ⟨p, hp, rfl⟩
    have hreg_exp : Reg (fun x => Real.exp (2 * u ((D.chart i).val.symm x))) ((D.chart i).val p) :=
      ((D.chart i).val.open_target.eventually_mem hx).mono fun y hy => hexp_sm (D.chart i) ⟨y, hy⟩
    have hprod := ctrl_bilin hbe_at hdiff hreg_exp (reg_tensor (hh.sub hX_conf) hx) Lsm
    refine hprod.mono le_rfl ?_
    have hden_pos : 0 < (‖Lsm‖ + 1) * 2 ^ l * Be i := by have := hBe1 i; positivity
    have hle1 : ‖Lsm‖ * 2 ^ l * Be i ≤ (‖Lsm‖ + 1) * 2 ^ l * Be i := by
      have : 0 ≤ 2 ^ l * Be i := by have := hBe1 i; positivity
      nlinarith
    calc
      ‖Lsm‖ * 2 ^ l * Be i * (sIn i).val
        ≤ ((‖Lsm‖ + 1) * 2 ^ l * Be i) * (sIn i).val :=
          mul_le_mul_of_nonneg_right hle1 (sIn i).property.le
      _ = (s i).val := mul_div_cancel₀ _ hden_pos.ne'
  obtain ⟨Z', hZ'_sm, hZ'_box, hZ'_eq⟩ := hs g hg_sm hg_box
  let Y : M → R q := fun p => projXLin q (Z' p)
  let w : M → ℝ := fun p => projWLin q (Z' p)
  have hY_sm : SmoothMap n Y := smoothMap_projX hZ'_sm
  have hw_sm : SmoothScalar n w := smoothScalar_projW hZ'_sm
  have hw_bound : ∀ p : M, |w p| ≤ 1 / 4 := by
    intro p
    obtain ⟨i, hi⟩ := D.covers p
    have hpL : p ∈ D.L i := interior_subset (D.nested i (interior_subset hi))
    have hx := (D.chart i).val.map_source (D.inside i hpL)
    have hctrl := ctrl_clm (hZ'_box i p hpL) (reg_map (hZ'_sm.sub hZ₀_sm) hx).atPt (projWLin q)
    have hval := hctrl.val
    have heq0 : (projWLin q ∘ localMap (Z' - Z₀) (D.chart i)) ((D.chart i).val p) = w p := by
      simp [localMap, Z₀, w, map_sub, (D.chart i).val.left_inv (D.inside i hpL)]
    rw [heq0, Real.norm_eq_abs] at hval
    have hrle : (rZ i).val ≤ 1 / (4 * cW) :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc
      |w p| ≤ ‖projWLin q‖ * (rZ i).val := hval
      _ ≤ cW * (1 / (4 * cW)) := by
          have : ‖projWLin q‖ ≤ cW := by unfold cW; linarith
          exact mul_le_mul this hrle (rZ i).property.le hcW.le
      _ = 1 / 4 := by field_simp
  let u' : M → ℝ := fun p => u p - (1 / 2 : ℝ) * Real.log (1 + w p)
  have hu'_sm : SmoothScalar n u' := by
    intro c x
    have hpos : 0 < 1 + w (c.val.symm x.val) := by
      linarith [(abs_le.mp (hw_bound (c.val.symm x.val))).1]
    exact (hu c x).sub (contDiffAt_const.mul
      (((contDiffAt_const (c := (1 : ℝ))).add (hw_sm c x)).log hpos.ne'))
  have hbox_Y_v₁ : Box D v₁.order r₁ (localMap (Y - X)) := by
    intro i p hp
    have hx := (D.chart i).val.map_source (D.inside i hp)
    have hctrl := ctrl_clm ((hZ'_box i p hp).mono (by omega : v₁.order ≤ m) le_rfl)
      (reg_map (hZ'_sm.sub hZ₀_sm) hx).atPt (projXLin q)
    have heq : (projXLin q) ∘ localMap (Z' - Z₀) (D.chart i) = localMap (Y - X) (D.chart i) := by
      funext y; simp [localMap, Y, Z₀, map_sub]
    rw [heq] at hctrl
    refine hctrl.mono le_rfl ?_
    have hrle : (rZ i).val ≤ (r₁ i).val / cX :=
      (min_le_left _ _).trans (min_le_left _ _)
    have hle : ‖projXLin q‖ ≤ cX := by unfold cX; linarith
    calc ‖projXLin q‖ * (rZ i).val ≤ cX * ((r₁ i).val / cX) :=
          mul_le_mul hle hrle (rZ i).property.le hcX.le
      _ = (r₁ i).val := mul_div_cancel₀ _ hcX.ne'
  have hbox_Y_wU : Box D wU.order rU (localMap (Y - X)) := by
    intro i p hp
    have hx := (D.chart i).val.map_source (D.inside i hp)
    have hctrl := ctrl_clm ((hZ'_box i p hp).mono (by omega : wU.order ≤ m) le_rfl)
      (reg_map (hZ'_sm.sub hZ₀_sm) hx).atPt (projXLin q)
    have heq : (projXLin q) ∘ localMap (Z' - Z₀) (D.chart i) = localMap (Y - X) (D.chart i) := by
      funext y; simp [localMap, Y, Z₀, map_sub]
    rw [heq] at hctrl
    refine hctrl.mono le_rfl ?_
    have hrle : (rZ i).val ≤ (rU i).val / cX :=
      (min_le_left _ _).trans (min_le_right _ _)
    have hle : ‖projXLin q‖ ≤ cX := by unfold cX; linarith
    calc ‖projXLin q‖ * (rZ i).val ≤ cX * ((rU i).val / cX) :=
          mul_le_mul hle hrle (rZ i).property.le hcX.le
      _ = (rU i).val := mul_div_cancel₀ _ hcX.ne'
  have hclose_v₁ : Close v₁ (localMap X) (localMap Y) := hr₁ X Y (hU_sub hX).1 hY_sm hbox_Y_v₁
  have hclose_wU : Close wU (localMap X) (localMap Y) := hrU X Y (hU_sub hX).1 hY_sm hbox_Y_wU
  have hYU : Y ∈ U := hwU Y hY_sm hclose_wU
  have hclose_v₂ : Close v₂ (localScalar u) (localScalar u') := by
    apply hr₂ u u' hu hu'_sm
    intro i p hp
    have hx := (D.chart i).val.map_source (D.inside i hp)
    have hctrl := ctrl_clm ((hZ'_box i p hp).mono (by omega : v₂.order ≤ m) le_rfl)
      (reg_map (hZ'_sm.sub hZ₀_sm) hx).atPt (projWLin q)
    have heq : (projWLin q) ∘ localMap (Z' - Z₀) (D.chart i) = localScalar w (D.chart i) := by
      funext y; simp [localMap, localScalar, w, Z₀, map_sub]
    rw [heq] at hctrl
    have hctrl_δ : Control v₂.order (localScalar w (D.chart i)) ((D.chart i).val p) (δ₂ i) := by
      refine hctrl.mono le_rfl ?_
      have hrle : (rZ i).val ≤ δ₂ i / cW :=
        (min_le_right _ _).trans (min_le_left _ _)
      have hle : ‖projWLin q‖ ≤ cW := by unfold cW; linarith
      calc ‖projWLin q‖ * (rZ i).val ≤ cW * (δ₂ i / cW) :=
            mul_le_mul hle hrle (rZ i).property.le hcW.le
        _ = δ₂ i := mul_div_cancel₀ _ hcW.ne'
    have hreg_w : Reg (localScalar w (D.chart i)) ((D.chart i).val p) :=
      ((D.chart i).val.open_target.eventually_mem hx).mono fun y hy => hw_sm (D.chart i) ⟨y, hy⟩
    have hlog := hδ₂ i hreg_w hctrl_δ
    have hu_diff : localScalar (u' - u) (D.chart i) =
        fun y => -(1 / 2 : ℝ) * Real.log (1 + localScalar w (D.chart i) y) := by
      funext y; simp [localScalar, u']
    rwa [hu_diff]
  refine ⟨Y, u', hYU, hu'_sm, hclose_v₁, hclose_v₂, fun c x hx => ?_⟩
  have h1 := hZ'_eq c x hx
  rw [full H hρ, one_smul, confMetricMap_pairXW_zero] at h1
  have h1w_pos : 0 < 1 + w (c.val.symm x) := by
    linarith [(abs_le.mp (hw_bound (c.val.symm x))).1]
  have hexp_u' : Real.exp (-2 * u' (c.val.symm x)) =
      Real.exp (-2 * u (c.val.symm x)) * (1 + w (c.val.symm x)) := by
    have hlog_eq : -2 * u' (c.val.symm x) = -2 * u (c.val.symm x) + Real.log (1 + w (c.val.symm x)) := by
      dsimp only [u']; ring
    rw [hlog_eq, Real.exp_add, Real.exp_log h1w_pos]
  have hcancel : Real.exp (-2 * u (c.val.symm x)) * Real.exp (2 * u (c.val.symm x)) = 1 := by
    rw [← Real.exp_add]; simp
  have hconf_eq : confMetricMap n Z' c x = Real.exp (2 * u (c.val.symm x)) • h c x := by
    rw [h1]
    dsimp only [g, conformalMetric]
    rw [smul_sub, smul_smul, show Real.exp (2 * u (c.val.symm x)) * Real.exp (-2 * u (c.val.symm x)) = 1 by
      rw [← Real.exp_add]; simp, one_smul, add_sub_cancel]
  change Real.exp (-2 * u' (c.val.symm x)) • metric Y c x = h c x
  rw [hexp_u', mul_smul]
  change Real.exp (-2 * u (c.val.symm x)) • confMetricMap n Z' c x = h c x
  rw [hconf_eq, smul_smul, hcancel, one_smul]

end ManifoldConformalOpen

-- ============================================================================
-- Section 3: Edge Cases (`n = 1, q = 1`; `q > s_n`) & Sharp Threshold Theorems
-- ============================================================================

section SharpThreshold

private lemma n_le_slots {n : ℕ} (hn : 1 ≤ n) : n ≤ slots n := by
  unfold slots
  have h : 2 * n ≤ n * (n + 1) := by nlinarith
  omega

private lemma slots_pos {n : ℕ} (hn : 1 ≤ n) : 0 < slots n :=
  lt_of_lt_of_le (by omega) (n_le_slots hn)

/-- 1D scalar ratio `h c x 0 0 / metric X c x 0 0` is chart-invariant on any 1-manifold. -/
private lemma oneD_ratio_chart_invariant {M : Type} [TopologicalSpace M] [ChartedSpace (R 1) M]
    [IsManifold 𝓘(ℝ, R 1) ∞ M] {X : M → R 1} {h : Tensors 1 M}
    (hX : Immersion 1 X) (hh : SmoothTensor h)
    {c d : Chart 1 M} {x : R 1} (hx : x ∈ overlap c d) :
    h c x 0 0 / metric X c x 0 0 =
      h d (changeCoord c d x) 0 0 / metric X d (changeCoord c d x) 0 0 := by
  have hJ_ne : J c d x 0 0 ≠ 0 := by
    intro h0
    have hinj := change_injective hx
    have hvec : fderiv ℝ (changeCoord c d) x (basisVector 0) = 0 := by
      funext j; fin_cases j; exact h0
    have hb0 : (basisVector 0 : R 1) = 0 :=
      (injective_iff_map_eq_zero _).mp hinj (basisVector 0) hvec
    have := congrFun hb0 0
    simp [basisVector] at this
  have hh_tr : h c x 0 0 = J c d x 0 0 * J c d x 0 0 * h d (changeCoord c d x) 0 0 := by
    change h c x 0 0 = J c d x 0 0 * J c d x 0 0 * h d (d.val (c.val.symm x)) 0 0
    simpa [Fin.sum_univ_one] using hh.2.2 c d x hx.1 hx.2 0 0
  have hm_tr : metric X c x 0 0 = J c d x 0 0 * J c d x 0 0 * metric X d (changeCoord c d x) 0 0 := by
    simpa [Fin.sum_univ_one] using metric_change hx hX.1 0 0
  rw [hh_tr, hm_tr, mul_div_mul_left _ _ (mul_ne_zero hJ_ne hJ_ne)]

private lemma oneD_metric_pos {M : Type} [TopologicalSpace M] [ChartedSpace (R 1) M]
    {X : M → R 1} (hX : Immersion 1 X) (c : Chart 1 M) {x : R 1} (hx : x ∈ c.val.target) :
    0 < metric X c x 0 0 := by
  have hne : partialMap X c x 0 0 ≠ 0 := by
    intro h0
    have hvec : fderiv ℝ (localMap X c) x (basisVector 0) = 0 := by
      funext r; fin_cases r; exact h0
    have hb0 : (basisVector 0 : R 1) = 0 :=
      (injective_iff_map_eq_zero _).mp (hX.2 c x hx) (basisVector 0) hvec
    have := congrFun hb0 0
    simp [basisVector] at this
  have hsq : metric X c x 0 0 = (partialMap X c x 0 0) ^ 2 := by
    simp [metric, sq]
  rw [hsq]
  exact sq_pos_of_ne_zero hne

/-- Explicit closed-form conformal inversion and openness for `n = 1, q = 1` on
`U = {X : M → R 1 | Immersion 1 X}`. -/
theorem conformal_one_one (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (R 1) M] [IsManifold 𝓘(ℝ, R 1) ∞ M] :
    RelativeGeneric 1 {X : M → R 1 | Immersion 1 X} ∧
    ConformalInfinitesimal 1 {X : M → R 1 | Immersion 1 X} ∧
    ConformalLocallyOpen 1 {X : M → R 1 | Immersion 1 X} := by
  obtain ⟨C⟩ := Cover.exists_cover 1 M
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun _ h => h, fun X _ => ⟨C.window 0 (fun _ => 1) (fun _ => zero_lt_one),
      fun Y hY _ => hY⟩, fun X hX w => ⟨X, hX, fun j _ _ => by simpa using w.pos j⟩⟩
  · let ev1 : Inputs 1 1 1 → ℝ := fun z => probe (F := R 1) 1 [0] z.2 0
    have hev1 : ContDiff ℝ ∞ ev1 :=
      ((ContinuousLinearMap.proj (0 : Fin 1) : R 1 →L[ℝ] ℝ).contDiff.comp
        (probe (F := R 1) 1 [0]).contDiff).comp contDiff_snd
    let Ω : Chart 1 M → Set (Inputs 1 1 1) := fun _ => {z | ev1 z ≠ 0}
    let mat00 : Mat 1 →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) (0 : Fin 1)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => R 1) (0 : Fin 1))
    let slot00 : Tower 1 0 (Mat 1) →L[ℝ] ℝ := mat00.comp (probe (F := Mat 1) 0 [])
    let r : Chart 1 M → ConfRule 1 1 1 0 := fun _ z =>
      (ContinuousLinearMap.inr ℝ (R 1) ℝ).comp ((-(2 * (ev1 z) ^ 2)⁻¹) • slot00)
    have hprobe1 : ∀ (X : M → R 1) (hX : SmoothMap 1 X) (c : Chart 1 M) (x : R 1)
        (hx : x ∈ c.val.target), ev1 (x, jet 1 (localMap X c) x) = partialMap X c x 0 0 := by
      intro X hX c x hx
      have h1 := probe_apply (k := 1) c.val.open_target ⟨x, hx⟩ (patch_of_map hX c)
        (ContinuousLinearMap.proj (0 : Fin 1)) [0] le_rfl ⟨x, hx⟩
      have h2 := partial_eq c.val.open_target ⟨x, hx⟩ ⟨x, hx⟩ (patch_of_map hX c) 0 0
      simpa [ev1, iterD, partialMap] using h1.trans h2
    have hslot00 : ∀ (h : Tensors 1 M) (hh : SmoothTensor h) (c : Chart 1 M) (x : R 1)
        (hx : x ∈ c.val.target), slot00 (jet 0 (h c) x) = h c x 0 0 := by
      intro h hh c x hx
      have h1 := probe_apply (k := 0) c.val.open_target ⟨x, hx⟩
        ((onPatch_iff c.val.open_target _).mpr (hh.1 c)) mat00 [] (Nat.zero_le 0) ⟨x, hx⟩
      simpa [slot00, mat00, iterD] using h1
    refine ⟨1, 0, Ω, r, fun c => ⟨isOpen_ne_fun hev1.continuous continuous_const, fun z hz => ?_⟩,
      fun X hX c x hx => ?_, fun X hX h hh => ?_⟩
    · have hcoeff : ContDiffAt ℝ ∞ (fun w : Inputs 1 1 1 => -(2 * (ev1 w) ^ 2)⁻¹) z :=
        ((contDiffAt_const.mul (hev1.contDiffAt.pow 2)).inv
          (mul_ne_zero two_ne_zero (pow_ne_zero 2 hz))).neg
      exact (contDiffAt_const.clm_comp (hcoeff.smul contDiffAt_const)).contDiffWithinAt
    · change ev1 (x, jet 1 (localMap X c) x) ≠ 0
      rw [hprobe1 X hX.1 c x hx]
      have hpos := oneD_metric_pos hX c hx
      have hsq : metric X c x 0 0 = (partialMap X c x 0 0) ^ 2 := by
        simp [metric, sq]
      intro h0; rw [h0] at hsq; norm_num at hsq; linarith
    · let ch : M → Chart 1 M := fun p => ⟨chartAt (R 1) p, chart_mem_atlas _ _⟩
      let σ : M → ℝ := fun p =>
        -(h (ch p) ((ch p).val p) 0 0 / (2 * metric X (ch p) ((ch p).val p) 0 0))
      have hσ_chart : ∀ (c : Chart 1 M) (x : R 1), x ∈ c.val.target →
          localScalar σ c x = -(h c x 0 0 / (2 * metric X c x 0 0)) := by
        intro c x hx
        have ho : x ∈ overlap c (ch (c.val.symm x)) :=
          ⟨hx, mem_chart_source (R 1) (c.val.symm x)⟩
        have hrat := oneD_ratio_chart_invariant hX hh ho
        have hch_eq : changeCoord c (ch (c.val.symm x)) x = (ch (c.val.symm x)).val (c.val.symm x) := rfl
        rw [hch_eq] at hrat
        simp only [localScalar, Function.comp_apply, σ]
        rw [mul_comm (2 : ℝ), div_mul_eq_div_div, mul_comm (2 : ℝ), div_mul_eq_div_div, hrat]
      have hσ_sm : SmoothScalar 1 σ := by
        intro c x
        have heq : localScalar σ c =ᶠ[𝓝 x.val] fun y => -(h c y 0 0 / (2 * metric X c y 0 0)) := by
          filter_upwards [c.val.open_target.eventually_mem x.property] with y hy
          exact hσ_chart c y hy
        have hnum : ContDiffAt ℝ ∞ (fun y => h c y 0 0) x.val :=
          (contDiffAt_pi.mp ((contDiffAt_pi.mp ((hh.1 c).contDiffAt (c.val.open_target.mem_nhds x.property))) 0)) 0
        have hden : ContDiffAt ℝ ∞ (fun y => 2 * metric X c y 0 0) x.val :=
          contDiffAt_const.mul
            (contDiffAt_pi.mp ((contDiffAt_pi.mp
              (((metric_tensor hX.1).1 c).contDiffAt (c.val.open_target.mem_nhds x.property))) 0) 0)
        have hne : 2 * metric X c x.val 0 0 ≠ 0 :=
          mul_ne_zero two_ne_zero (oneD_metric_pos hX c x.property).ne'
        exact ((hnum.div hden hne).neg).congr_of_eventuallyEq heq
      refine ⟨0, σ, fun _ => contDiffOn_const, hσ_sm, fun c x hx => ?_, fun c x hx => ?_⟩
      · funext a b; fin_cases a; fin_cases b
        have hlin0 : linearized X (0 : M → R 1) c x 0 0 = 0 := by
          simp [linearized, partialMap, localMap]
        have hσx := hσ_chart c x hx
        have hne : metric X c x 0 0 ≠ 0 := (oneD_metric_pos hX c hx).ne'
        change Real.exp (-2 * 0) * (linearized X (0 : M → R 1) c x 0 0 -
            2 * localScalar σ c x * metric X c x 0 0) = h c x 0 0
        rw [mul_zero, Real.exp_zero, one_mul, hlin0, zero_sub, hσx]
        field_simp
      · apply Prod.ext
        · funext j; simp [r, localMap]
        · change localScalar σ c x =
            (-(2 * (ev1 (x, jet 1 (localMap X c) x)) ^ 2)⁻¹) * slot00 (jet 0 (h c) x)
          rw [hprobe1 X hX.1 c x hx, hslot00 h hh c x hx, hσ_chart c x hx]
          have hsq : metric X c x 0 0 = (partialMap X c x 0 0) ^ 2 := by
            simp [metric, sq]
          rw [hsq]
          ring
  · intro X hX u hu v₁ v₂
    obtain ⟨r₂, hr₂⟩ := scalar_to_window C v₂
    choose δ₂ hδ₂_pos hδ₂_half hδ₂ using fun i => log_small 1 v₂.order (r₂ i).property
    have hnegexp_sm : SmoothScalar 1 (fun p => Real.exp (-2 * u p)) := fun c x =>
      Real.contDiff_exp.contDiffAt.comp _ ((contDiffAt_const (c := (-2 : ℝ))).mul (hu c x))
    have hX_conf : SmoothTensor (conformalMetric X u) :=
      smoothTensor_smul_scalar hnegexp_sm (metric_tensor hX.1)
    have hconf_pos : ∀ (c : Chart 1 M) (x : R 1), x ∈ c.val.target →
        0 < conformalMetric X u c x 0 0 := fun c x hx =>
      mul_pos (Real.exp_pos _) (oneD_metric_pos hX c hx)
    let Lsm : Lin ℝ (Lin ℝ ℝ) := ContinuousLinearMap.lsmul ℝ ℝ
    let invConf : (i : ℕ) → R 1 → ℝ := fun i x => (conformalMetric X u (C.chart i) x 0 0)⁻¹
    have hinv_reg : ∀ (i : ℕ) (x : R 1), x ∈ (C.chart i).val.target →
        ContDiffAt ℝ ∞ (invConf i) x := by
      intro i x hx
      have hc0 := (hX_conf.1 (C.chart i)).contDiffAt ((C.chart i).val.open_target.mem_nhds hx)
      exact (contDiffAt_pi.mp ((contDiffAt_pi.mp hc0) 0) 0).inv (hconf_pos (C.chart i) x hx).ne'
    choose B hB1 hB using fun i =>
      Nash.compact_control (outer_compact C i) (fun x hx => hinv_reg i x (outer_in C i hx)) v₂.order
    let eps : Gauge := fun i =>
      ⟨min (δ₂ i) (1 / 4) / ((‖Lsm‖ + 1) * 2 ^ v₂.order * B i),
        div_pos (lt_min (hδ₂_pos i) (by norm_num)) (by have := hB1 i; positivity)⟩
    refine ⟨tests C v₂.order eps, fun h hh hclose => ?_⟩
    let ch : M → Chart 1 M := fun p => ⟨chartAt (R 1) p, chart_mem_atlas _ _⟩
    let w : M → ℝ := fun p =>
      (h (ch p) ((ch p).val p) 0 0 - conformalMetric X u (ch p) ((ch p).val p) 0 0) /
        conformalMetric X u (ch p) ((ch p).val p) 0 0
    have hw_chart : ∀ (c : Chart 1 M) (x : R 1), x ∈ c.val.target →
        localScalar w c x =
          (h c x 0 0 - conformalMetric X u c x 0 0) / conformalMetric X u c x 0 0 := by
      intro c x hx
      have ho : x ∈ overlap c (ch (c.val.symm x)) :=
        ⟨hx, mem_chart_source (R 1) (c.val.symm x)⟩
      have hrat := oneD_ratio_chart_invariant hX hh ho
      have hch_eq : changeCoord c (ch (c.val.symm x)) x = (ch (c.val.symm x)).val (c.val.symm x) := rfl
      rw [hch_eq] at hrat
      have hne1 : conformalMetric X u (ch (c.val.symm x)) ((ch (c.val.symm x)).val (c.val.symm x)) 0 0 ≠ 0 :=
        (hconf_pos _ _ ((ch _).val.map_source (mem_chart_source (R 1) _))).ne'
      have hne2 : conformalMetric X u c x 0 0 ≠ 0 := (hconf_pos c x hx).ne'
      simp only [localScalar, Function.comp_apply, w, sub_div, div_self hne1, div_self hne2]
      congr 1
      change h (ch (c.val.symm x)) ((ch (c.val.symm x)).val (c.val.symm x)) 0 0 /
          (Real.exp (-2 * u ((ch (c.val.symm x)).val.symm ((ch (c.val.symm x)).val (c.val.symm x)))) *
            metric X (ch (c.val.symm x)) ((ch (c.val.symm x)).val (c.val.symm x)) 0 0) =
        h c x 0 0 / (Real.exp (-2 * u (c.val.symm x)) * metric X c x 0 0)
      rw [(ch (c.val.symm x)).val.left_inv (mem_chart_source (R 1) (c.val.symm x)),
        mul_comm (Real.exp _), div_mul_eq_div_div, mul_comm (Real.exp _), div_mul_eq_div_div, hrat]
    have hw_sm : SmoothScalar 1 w := by
      intro c x
      have heq : localScalar w c =ᶠ[𝓝 x.val]
          fun y => (h c y 0 0 - conformalMetric X u c y 0 0) / conformalMetric X u c y 0 0 := by
        filter_upwards [c.val.open_target.eventually_mem x.property] with y hy
        exact hw_chart c y hy
      have hnum : ContDiffAt ℝ ∞ (fun y => h c y 0 0 - conformalMetric X u c y 0 0) x.val :=
        (contDiffAt_pi.mp ((contDiffAt_pi.mp ((hh.1 c).contDiffAt (c.val.open_target.mem_nhds x.property))) 0) 0).sub
          (contDiffAt_pi.mp ((contDiffAt_pi.mp ((hX_conf.1 c).contDiffAt (c.val.open_target.mem_nhds x.property))) 0) 0)
      have hden : ContDiffAt ℝ ∞ (fun y => conformalMetric X u c y 0 0) x.val :=
        contDiffAt_pi.mp ((contDiffAt_pi.mp ((hX_conf.1 c).contDiffAt (c.val.open_target.mem_nhds x.property))) 0) 0
      exact (hnum.div hden (hconf_pos c x.val x.property).ne').congr_of_eventuallyEq heq
    have hw_ctrl : ∀ i, ∀ p ∈ C.L i,
        Control v₂.order (localScalar w (C.chart i)) ((C.chart i).val p) (min (δ₂ i) (1 / 4)) := by
      intro i p hp
      have hx := (C.chart i).val.map_source (C.inside i hp)
      have hdiff := from_close hX_conf hh hclose i p hp
      let ev00 : Mat 1 →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) (0 : Fin 1)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => R 1) (0 : Fin 1))
      have hev00_le : ‖ev00‖ ≤ 1 := by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro M
        simpa [ev00] using (norm_le_pi_norm (M 0) 0).trans (norm_le_pi_norm M 0)
      have hnum_ctrl : Control v₂.order (fun y => (h (C.chart i) - conformalMetric X u (C.chart i)) y 0 0)
          ((C.chart i).val p) (eps i).val :=
        (ctrl_clm hdiff (reg_tensor (hh.sub hX_conf) hx).atPt ev00).mono le_rfl
          (mul_le_of_le_one_left (eps i).property.le hev00_le)
      have hreg_inv : Reg (invConf i) ((C.chart i).val p) :=
        ((C.chart i).val.open_target.eventually_mem hx).mono fun y hy => hinv_reg i y hy
      have hreg_num : Reg (fun y => (h (C.chart i) - conformalMetric X u (C.chart i)) y 0 0)
          ((C.chart i).val p) :=
        (reg_tensor (hh.sub hX_conf) hx).mono fun _ hy =>
          (contDiffAt_pi.mp ((contDiffAt_pi.mp hy) 0)) 0
      have hprod := ctrl_bilin (hB i _ ⟨p, hp, rfl⟩) hnum_ctrl hreg_inv hreg_num Lsm
      have heq_germ : localScalar w (C.chart i) =ᶠ[𝓝 ((C.chart i).val p)]
          fun y => invConf i y • (h (C.chart i) - conformalMetric X u (C.chart i)) y 0 0 := by
        filter_upwards [(C.chart i).val.open_target.eventually_mem hx] with y hy
        rw [hw_chart (C.chart i) y hy]
        simp [invConf, div_eq_inv_mul]
      refine (hprod.mono le_rfl ?_).congr heq_germ.symm
      have hden_pos : 0 < (‖Lsm‖ + 1) * 2 ^ v₂.order * B i := by have := hB1 i; positivity
      have hle : ‖Lsm‖ * 2 ^ v₂.order * B i ≤ (‖Lsm‖ + 1) * 2 ^ v₂.order * B i := by
        have : 0 ≤ 2 ^ v₂.order * B i := by have := hB1 i; positivity
        nlinarith
      calc ‖Lsm‖ * 2 ^ v₂.order * B i * (eps i).val
          ≤ ((‖Lsm‖ + 1) * 2 ^ v₂.order * B i) * (eps i).val :=
            mul_le_mul_of_nonneg_right hle (eps i).property.le
        _ = min (δ₂ i) (1 / 4) := mul_div_cancel₀ _ hden_pos.ne'
    have hw_half : ∀ p : M, |w p| ≤ 1 / 4 := by
      intro p
      obtain ⟨i, hi⟩ := C.covers p
      have hpL : p ∈ C.L i := interior_subset (C.nested i (interior_subset hi))
      have hval := (hw_ctrl i p hpL).val
      simp only [localScalar, Function.comp_apply, (C.chart i).val.left_inv (C.inside i hpL),
        Real.norm_eq_abs] at hval
      exact hval.trans (min_le_right _ _)
    let u' : M → ℝ := fun p => u p - (1 / 2 : ℝ) * Real.log (1 + w p)
    have hu'_sm : SmoothScalar 1 u' := by
      intro c x
      have hpos : 0 < 1 + w (c.val.symm x.val) := by
        linarith [(abs_le.mp (hw_half (c.val.symm x.val))).1]
      exact (hu c x).sub (contDiffAt_const.mul
        (((contDiffAt_const (c := (1 : ℝ))).add (hw_sm c x)).log hpos.ne'))
    refine ⟨X, u', hX, hu'_sm, fun j _ _ => by simpa using v₁.pos j, ?_, ?_⟩
    · apply hr₂ u u' hu hu'_sm
      intro i p hp
      have hx := (C.chart i).val.map_source (C.inside i hp)
      have hreg_w : Reg (localScalar w (C.chart i)) ((C.chart i).val p) :=
        ((C.chart i).val.open_target.eventually_mem hx).mono fun y hy => hw_sm (C.chart i) ⟨y, hy⟩
      have hlog := hδ₂ i hreg_w ((hw_ctrl i p hp).mono le_rfl (min_le_left _ _))
      have hdiff_eq : localScalar (u' - u) (C.chart i) =
          fun y => -(1 / 2 : ℝ) * Real.log (1 + localScalar w (C.chart i) y) := by
        funext y; simp [localScalar, u']
      rwa [hdiff_eq]
    · intro c x hx
      funext a b; fin_cases a; fin_cases b
      have hpos : 0 < 1 + w (c.val.symm x) := by
        linarith [(abs_le.mp (hw_half (c.val.symm x))).1]
      have hexp_u' : Real.exp (-2 * u' (c.val.symm x)) =
          Real.exp (-2 * u (c.val.symm x)) * (1 + w (c.val.symm x)) := by
        have heq : -2 * u' (c.val.symm x) = -2 * u (c.val.symm x) + Real.log (1 + w (c.val.symm x)) := by
          dsimp only [u']; ring
        rw [heq, Real.exp_add, Real.exp_log hpos]
      change Real.exp (-2 * u' (c.val.symm x)) * metric X c x 0 0 = h c x 0 0
      rw [hexp_u', mul_comm (Real.exp (-2 * u (c.val.symm x))), mul_assoc]
      change (1 + localScalar w c x) * conformalMetric X u c x 0 0 = h c x 0 0
      rw [hw_chart c x hx]
      have hne : conformalMetric X u c x 0 0 ≠ 0 := (hconf_pos c x hx).ne'
      field_simp
      ring

/-- Above the threshold (`slots n < q`), `Gromov.Targets.joint` immediately yields full
`GoodSet` + `RelativeGeneric` + `ConformalInfinitesimal` + `ConformalLocallyOpen`
(taking `σ = 0` and `u' = u`). -/
theorem conformal_above {n q : ℕ} (hn : 0 < n) (hq : slots n < q)
    (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M] :
    ∃ U : Set (M → R q),
      GoodSet n U ∧ RelativeGeneric n U ∧ ConformalInfinitesimal n U ∧ ConformalLocallyOpen n U := by
  obtain ⟨U, hU, hinf, hopen⟩ := Gromov.Targets.joint n q hn hq M
  refine ⟨U, hU, ?_, ?_, ?_⟩
  · exact ⟨hU.1, fun X hX => let ⟨w, hw⟩ := hU.2.1 X hX; ⟨w, fun Y hY hc => hw Y hY.1 hc⟩,
      fun X hX w => hU.2.2 X hX.1 w⟩
  · obtain ⟨a, b, Ω, r, hr, hΩ, H⟩ := hinf
    refine ⟨a, b, Ω, fun c z => (ContinuousLinearMap.inl ℝ (R q) ℝ).comp (r c z),
      fun c => ⟨(hr c).1, fun z hz =>
        (contDiffAt_const.clm_comp ((hr c).2.contDiffAt ((hr c).1.mem_nhds hz))).contDiffWithinAt⟩,
      hΩ, fun X hX h hh => ?_⟩
    obtain ⟨V, hV, hlin, hrule⟩ := H X hX h hh
    refine ⟨V, 0, hV, fun _ _ => contDiffAt_const, fun c x hx => ?_, fun c x hx => ?_⟩
    · simp only [conformalLinearized, mul_zero, Real.exp_zero, one_smul, Pi.zero_apply,
        zero_smul, sub_zero]
      exact hlin c hx
    · apply Prod.ext
      · exact hrule c x hx
      · rfl
  · intro X hX u hu v₁ v₂
    obtain ⟨w₀, hw₀⟩ := hopen X hX v₁
    let Lsm : Lin ℝ (Lin (Mat n) (Mat n)) := ContinuousLinearMap.lsmul ℝ ℝ
    have hexp_sm : SmoothScalar n (fun p => Real.exp (2 * u p)) := fun c x =>
      Real.contDiff_exp.contDiffAt.comp _ (contDiffAt_const.mul (hu c x))
    have hnegexp_sm : SmoothScalar n (fun p => Real.exp (-2 * u p)) := fun c x =>
      Real.contDiff_exp.contDiffAt.comp _ ((contDiffAt_const (c := (-2 : ℝ))).mul (hu c x))
    choose B hB1 hB using fun i =>
      Nash.compact_control ((w₀.compact i).image_of_continuousOn
        ((w₀.chart i).val.continuousOn.mono (w₀.inside i)))
        (u := fun x => Real.exp (2 * u ((w₀.chart i).val.symm x)))
        (by rintro _ ⟨p, hp, rfl⟩; exact hexp_sm (w₀.chart i) ⟨_, (w₀.chart i).val.map_source (w₀.inside i hp)⟩)
        w₀.order
    let w : Window n M :=
      { order := w₀.order
        chart := w₀.chart
        K := w₀.K
        compact := w₀.compact
        inside := w₀.inside
        localFinite := w₀.localFinite
        eps := fun i => w₀.eps i / ((‖Lsm‖ + 1) * 2 ^ w₀.order * B i)
        pos := fun i => div_pos (w₀.pos i) (by have := hB1 i; positivity) }
    refine ⟨w, fun h hh hclose => ?_⟩
    let hScaled : Tensors n M := fun c x => Real.exp (2 * u (c.val.symm x)) • h c x
    have hhS_sm : SmoothTensor hScaled := smoothTensor_smul_scalar hexp_sm hh
    have hX_conf : SmoothTensor (conformalMetric X u) :=
      smoothTensor_smul_scalar hnegexp_sm (metric_tensor (hU.1 X hX).1)
    have hclose0 : Close w₀ (metric X) hScaled := by
      intro j p hp
      have hx := (w₀.chart j).val.map_source (w₀.inside j hp)
      have hdiff_lt := hclose j p hp
      have hdiff_ctrl : Control w₀.order
          (conformalMetric X u (w₀.chart j) - h (w₀.chart j)) ((w₀.chart j).val p) (w.eps j) := by
        rw [control_iff, jet_sub
          ((hX_conf.1 _).contDiffAt ((w₀.chart j).val.open_target.mem_nhds hx))
          ((hh.1 _).contDiffAt ((w₀.chart j).val.open_target.mem_nhds hx))]
        exact hdiff_lt.le
      have hreg_exp : Reg (fun x => Real.exp (2 * u ((w₀.chart j).val.symm x))) ((w₀.chart j).val p) :=
        ((w₀.chart j).val.open_target.eventually_mem hx).mono fun y hy => hexp_sm (w₀.chart j) ⟨y, hy⟩
      have hprod := ctrl_bilin (hB j _ ⟨p, hp, rfl⟩) hdiff_ctrl hreg_exp (reg_tensor (hX_conf.sub hh) hx) Lsm
      change Control w₀.order (fun x => Real.exp (2 * u ((w₀.chart j).val.symm x)) •
          (conformalMetric X u (w₀.chart j) - h (w₀.chart j)) x) _ _ at hprod
      have heq : (fun x => Real.exp (2 * u ((w₀.chart j).val.symm x)) •
            (conformalMetric X u (w₀.chart j) - h (w₀.chart j)) x) =
          metric X (w₀.chart j) - hScaled (w₀.chart j) := by
        funext y
        simp only [Pi.sub_apply, conformalMetric, hScaled, smul_sub, smul_smul]
        rw [← Real.exp_add, show 2 * u ((w₀.chart j).val.symm y) + -2 * u ((w₀.chart j).val.symm y) = 0 by ring,
          Real.exp_zero, one_smul]
      rw [heq] at hprod
      rw [← jet_sub
        (((metric_tensor (hU.1 X hX).1).1 _).contDiffAt ((w₀.chart j).val.open_target.mem_nhds hx))
        ((hhS_sm.1 _).contDiffAt ((w₀.chart j).val.open_target.mem_nhds hx))]
      have hbound : ‖jet w₀.order (metric X (w₀.chart j) - hScaled (w₀.chart j)) ((w₀.chart j).val p)‖ ≤
          ‖Lsm‖ * 2 ^ w₀.order * B j * w.eps j := control_iff.mp hprod
      have hlt : ‖Lsm‖ * 2 ^ w₀.order * B j * w.eps j < w₀.eps j := by
        have hden_pos : 0 < (‖Lsm‖ + 1) * 2 ^ w₀.order * B j := by have := hB1 j; positivity
        have hstrict : ‖Lsm‖ * 2 ^ w₀.order * B j < (‖Lsm‖ + 1) * 2 ^ w₀.order * B j := by
          have : 0 < 2 ^ w₀.order * B j := by have := hB1 j; positivity
          linarith
        calc
          ‖Lsm‖ * 2 ^ w₀.order * B j * w.eps j
            < ((‖Lsm‖ + 1) * 2 ^ w₀.order * B j) * w.eps j :=
              mul_lt_mul_of_pos_right hstrict (w.pos j)
          _ = w₀.eps j := mul_div_cancel₀ _ hden_pos.ne'
      exact hbound.trans_lt hlt
    obtain ⟨Y, hYU, hv₁, hmet⟩ := hw₀ hScaled hhS_sm hclose0
    refine ⟨Y, u, hYU, hu, hv₁, fun j _ _ => by simpa using v₂.pos j, fun c x hx => ?_⟩
    change Real.exp (-2 * u (c.val.symm x)) • metric Y c x = h c x
    rw [hmet c hx]
    dsimp only [hScaled]
    rw [smul_smul, ← Real.exp_add, show -2 * u (c.val.symm x) + 2 * u (c.val.symm x) = 0 by ring,
      Real.exp_zero, one_smul]

/-- At the sharp threshold `q = slots n` for `n ≥ 2`: relative Whitney genericity, uniform
conformal infinitesimal inversion, and smooth local conformal openness on EVERY smooth `n`-manifold. -/
theorem conformal_at_threshold_ge_two {n : ℕ} (hn : 2 ≤ n)
    (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M] :
    ∃ U : Set (M → R (slots n)),
      RelativeGeneric n U ∧ ConformalInfinitesimal n U ∧ ConformalLocallyOpen n U := by
  obtain ⟨b, hb, A, hA, hG⟩ := conf_algebraic_certificate hn
  obtain ⟨C⟩ := Cover.exists_cover n M
  obtain ⟨ρ, hρ⟩ := C.split
  let k := max (confBudget A b) (max (confLimit n) 1)
  have hk_bud : confBudget A b ≤ k := le_max_left _ _
  have hk_1 : 1 ≤ k := (le_max_right _ _).trans (le_max_right _ _)
  have hk_b : Expr.weight b ≤ k := (le_max_left _ _).trans hk_bud
  have hq_pos : 0 < slots n := slots_pos (by omega)
  let U := C.admissible (b * detPhi n (slots n)) k
  refine ⟨U, Cover.relativeGeneric_conf C hn hq_pos hG hk_b hk_1,
    confInfinitesimal hρ hA hk_bud (admissible_mul_subset_left C b _ k),
    confLocallyOpen_of_plan hA hk_bud (admissible_mul_subset_left C b _ k)
      (C.strong_open (b * detPhi n (slots n)) k)⟩

/-- At the sharp threshold `q = slots n` for `n ≥ 3`: full Whitney `GoodSet` (open and dense in
ALL smooth maps), `ConformalInfinitesimal`, and `ConformalLocallyOpen` on every smooth `n`-manifold. -/
theorem conformal_at_threshold_ge_three {n : ℕ} (hn : 3 ≤ n)
    (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M] :
    ∃ U : Set (M → R (slots n)),
      GoodSet n U ∧ ConformalInfinitesimal n U ∧ ConformalLocallyOpen n U := by
  obtain ⟨b, hb, A, hA, hcov⟩ := conf_covered_ge_three hn
  obtain ⟨C⟩ := Cover.exists_cover n M
  obtain ⟨ρ, hρ⟩ := C.split
  let k := max (confBudget A b) (max (confLimit n) 1)
  have hk_bud : confBudget A b ≤ k := le_max_left _ _
  have hk_1 : 1 ≤ k := (le_max_right _ _).trans (le_max_right _ _)
  have hk_b : Expr.weight b ≤ k := (le_max_left _ _).trans hk_bud
  have hk_mul : Expr.weight (b * detPhi n (slots n)) ≤ k :=
    (weight_mul_le b _).trans (max_le hk_b (weight_detPhi_le.trans hk_1))
  have hq_pos : 0 < slots n := slots_pos (by omega)
  let U := C.admissible (b * detPhi n (slots n)) k
  refine ⟨U, Cover.goodSet_conf C (by omega) hq_pos hcov hk_mul hk_1,
    confInfinitesimal hρ hA hk_bud (admissible_mul_subset_left C b _ k),
    confLocallyOpen_of_plan hA hk_bud (admissible_mul_subset_left C b _ k)
      (C.strong_open (b * detPhi n (slots n)) k)⟩

/-- Helper: build the standard linear immersion `ℝⁿ → ℝ^q` for `n ≤ q`. -/
private lemma exists_linear_immersion {n q : ℕ} (hnq : n ≤ q) :
    ∃ X0 : R n → R q, Immersion n X0 := by
  let L0 : R n →L[ℝ] R q :=
    ContinuousLinearMap.pi fun r =>
      if h : r.val < n then
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) ⟨r.val, h⟩
      else 0
  have hchart_eq : ∀ c : Chart n (R n), c = ⟨OpenPartialHomeomorph.refl (R n), Set.mem_singleton _⟩ :=
    fun c => Subtype.ext (Set.mem_singleton_iff.mp c.property)
  refine ⟨fun x => L0 x, fun c => ?_, fun c x _ => ?_⟩
  · rw [hchart_eq c]; exact L0.contDiff.contDiffOn
  · rw [hchart_eq c]
    change Function.Injective (fderiv ℝ (fun y => L0 y) x)
    rw [L0.fderiv]
    intro u v huv
    funext i
    have h1 := congrArg (fun w : R q => w ⟨i.val, lt_of_lt_of_le i.isLt hnq⟩) huv
    simpa [L0, i.isLt] using h1

private lemma axes_get {n : ℕ} :
    ∀ (l : List (Fin n)) (a : Fin l.length), axes l a = basisVector (l.get a)
  | [], a => Fin.elim0 a
  | _ :: l, a => Fin.cases rfl (fun a' => axes_get l a') a

/-- Helper: restrict a smooth linear jet rule on `R n` to an explicit `List (Term p)` on any
nonempty open `O ⊆ Space n`. -/
private lemma rule_to_terms_open {n b : ℕ} {O : Set (Space n)} (hO : IsOpen O) (p : O)
    (L : R n → (Tower n b (Mat n) →L[ℝ] ℝ)) (hL : ContDiff ℝ ∞ L) :
    ∃ terms : List (Term p), ∀ (h : SymSlot n → O → ℝ),
      (∀ t, Smooth p (h t)) → ∀ x : O,
        row p terms h x =
          L x.val (jet b (fun y i j => h (Sym2.mk i j) (retract p y)) x.val) := by
  let I := (k : Fin (b + 1)) × (Fin k.val → Fin n) × Fin n × Fin n
  let mkTerm : I → Term p := fun ⟨k, dirs, i, j⟩ =>
    { coeff := fun y => L y.val (towerBasisElem n b k dirs i j)
      regular := fun y => by
        have hret : (fun w : R n => L (retract p w).val (towerBasisElem n b k dirs i j)) =ᶠ[𝓝 y.val]
            fun w => L w (towerBasisElem n b k dirs i j) := by
          filter_upwards [hO.eventually_mem y.property] with w hw
          simp [retract, hw]
        exact ((hL.contDiffAt).clm_apply contDiffAt_const).congr_of_eventuallyEq hret
      indices := List.ofFn dirs
      component := Sym2.mk i j }
  refine ⟨(Finset.univ : Finset I).toList.map mkTerm, fun h hh x => ?_⟩
  let hMat : R n → Mat n := fun y i j => h (Sym2.mk i j) (retract p y)
  have hh_at (s : SymSlot n) (y : O) : ContDiffAt ℝ ∞ (fun w : R n => h s (retract p w)) y.val :=
    hh s y
  have hhMat_at : ContDiffAt ℝ ∞ hMat x.val :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => hh_at (Sym2.mk i j) x
  have hlist : row p ((Finset.univ : Finset I).toList.map mkTerm) h x =
      ∑ t : I, (mkTerm t).coeff x * iterD p (mkTerm t).indices (h (mkTerm t).component) x := by
    rw [row, List.map_map, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  rw [hlist, tower_expand_jet hMat x.val]
  simp only [map_sum, map_smul, smul_eq_mul]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun dirs _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mkTerm]
  rw [mul_comm]
  congr 1
  have h1 := iter_tower hO p (f := fun w => h (Sym2.mk i j) (retract p w))
    (fun y => hh_at (Sym2.mk i j) y) (List.ofFn dirs) x
  have h1' : iterD p (List.ofFn dirs) (h (Sym2.mk i j)) x =
      iteratedFDeriv ℝ (List.ofFn dirs).length (fun w => h (Sym2.mk i j) (retract p w)) x.val
        (axes (List.ofFn dirs)) := by
    have hfun : (fun y : O => h (Sym2.mk i j) (retract p y.val)) = h (Sym2.mk i j) := by
      funext y; simp [retract_val]
    rwa [hfun] at h1
  rw [h1']
  let ev : Mat n →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => R n) i)
  have hev_eq : (fun w => h (Sym2.mk i j) (retract p w)) = ev ∘ hMat := rfl
  have hmat_entry : iteratedFDeriv ℝ k.val hMat x.val (fun m => basisVector (dirs m)) i j =
      iteratedFDeriv ℝ k.val (fun w => h (Sym2.mk i j) (retract p w)) x.val
        (fun m => basisVector (dirs m)) := by
    rw [hev_eq, ev.iteratedFDeriv_comp_left hhMat_at (by simp)]
    rfl
  rw [hmat_entry]
  have hlen : (List.ofFn dirs).length = k.val := List.length_ofFn
  have hcast : ∀ (m : ℕ) (hm : m = k.val) (v : Fin m → R n),
      (∀ a : Fin m, v a = basisVector (dirs ⟨a.val, hm ▸ a.isLt⟩)) →
      iteratedFDeriv ℝ m (fun w => h (Sym2.mk i j) (retract p w)) x.val v =
      iteratedFDeriv ℝ k.val (fun w => h (Sym2.mk i j) (retract p w)) x.val
        (fun a => basisVector (dirs a)) := by
    rintro m rfl v hv
    congr 1; funext a; exact hv a
  exact hcast (List.ofFn dirs).length hlen (axes (List.ofFn dirs)) fun a => by
    rw [axes_get, List.get_ofFn]
    rfl

/-- Main Theorem 3A (Chartwise sharp conformal threshold, zero `n ≤ q` hypothesis):
on every nonempty open set `O ⊆ ℝⁿ` (`n > 0`), there exists a smooth map `X : O → ℝ^q`
admitting a finite-order smooth conformal differential right inverse iff `n * (n + 1) / 2 ≤ q`. -/
theorem conformal_sharp_domain {n : ℕ} (hn : 0 < n) {O : Set (Space n)} (hO : IsOpen O)
    (p : O) (q : ℕ) :
    (∃ X : Fin q → O → ℝ, (∀ r, Smooth p (X r)) ∧ HasConformalInverse p X) ↔
      n * (n + 1) / 2 ≤ q := by
  change (∃ X : Fin q → O → ℝ, (∀ r, Smooth p (X r)) ∧ HasConformalInverse p X) ↔ slots n ≤ q
  constructor
  · rintro ⟨X, hX, hinv⟩
    exact conformal_necessary_dimension hO p hn X hX hinv
  · intro hq
    rcases lt_or_eq_of_le hq with hgt | rfl
    · obtain ⟨Y, hY⟩ := dense_inverse hn hgt hO p
      obtain ⟨u, hu⟩ := (hY 0).nonempty
      let Z := (0 : Fields p q) + vary Y u
      obtain ⟨R, hR⟩ := hu
      refine ⟨underlying Z, fun r => (Z r).property, R, [], fun h hh x i j => ?_⟩
      simp only [conformalLinearChart, row, List.map_nil, List.sum_nil, mul_zero, zero_mul, sub_zero]
      exact hR h hh x i j
    · by_cases hn1 : n = 1
      · subst hn1
        let X : Fin 1 → O → ℝ := fun _ x => x.val 0
        have hX : ∀ r, Smooth p (X r) := fun _ x => by
          have heq : (fun y : Space 1 => X 0 (retract p y)) =ᶠ[𝓝 x.val] fun y => y 0 := by
            filter_upwards [hO.eventually_mem x.property] with y hy; simp [X, retract, hy]
          exact ((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).contDiffAt).congr_of_eventuallyEq heq
        let tσ : Term p :=
          { coeff := fun _ => -(1 / 2 : ℝ)
            regular := fun _ => contDiffAt_const
            indices := []
            component := Sym2.mk 0 0 }
        refine ⟨X, hX, fun _ => [], [tσ], fun h _ x i j => ?_⟩
        fin_cases i; fin_cases j
        have hdx : partialD p 0 (X 0) x = 1 := by
          have heq : (fun y : Space 1 => X 0 (retract p y)) =ᶠ[𝓝 x.val] fun y => y 0 := by
            filter_upwards [hO.eventually_mem x.property] with y hy; simp [X, retract, hy]
          unfold partialD
          rw [heq.fderiv_eq, (hasFDerivAt_apply (0 : Fin 1) x.val).fderiv]
          simp
        have hrow0 : row p [] h = fun _ => (0 : ℝ) := funext fun _ => rfl
        have hd0 : partialD p 0 (fun _ : O => (0 : ℝ)) x = 0 := congrFun ((calculus p).d_const 0 0) x
        change (∑ r : Fin 1, (partialD p 0 (X r) x * partialD p 0 (row p [] h) x +
              partialD p 0 (X r) x * partialD p 0 (row p [] h) x)) -
            2 * (-(1 / 2 : ℝ) * h (Sym2.mk 0 0) x + 0) *
              (∑ r : Fin 1, partialD p 0 (X r) x * partialD p 0 (X r) x) =
          h (Sym2.mk 0 0) x
        rw [Fin.sum_univ_one, Fin.sum_univ_one, hrow0, hd0, hdx]
        ring
      · have hn2 : 2 ≤ n := by omega
        obtain ⟨b, hb, A, hA, hG⟩ := conf_algebraic_certificate hn2
        obtain ⟨C⟩ := Cover.exists_cover n (R n)
        let k := max (confBudget A b) (max (confLimit n) 1)
        have hk_bud : confBudget A b ≤ k := le_max_left _ _
        have hk_1 : 1 ≤ k := (le_max_right _ _).trans (le_max_right _ _)
        have hk_b : Expr.weight b ≤ k := (le_max_left _ _).trans hk_bud
        have hq_pos : 0 < slots n := slots_pos (by omega)
        have hnq : n ≤ slots n := n_le_slots (by omega)
        obtain ⟨X0, hX0⟩ := exists_linear_immersion hnq
        let w0 : Window n (R n) := C.window 0 (fun _ => 1) (fun _ => zero_lt_one)
        obtain ⟨Y, hY_adm, _⟩ := Cover.strong_dense_rel C hn2 hq_pos hG hk_b hk_1 X0 hX0 w0
        have hchart_eq : ∀ c : Chart n (R n),
            c = ⟨OpenPartialHomeomorph.refl (R n), Set.mem_singleton _⟩ :=
          fun c => Subtype.ext (Set.mem_singleton_iff.mp c.property)
        have hY_sm : ContDiff ℝ ∞ Y := by
          have h1 := hY_adm.1 ⟨OpenPartialHomeomorph.refl (R n), Set.mem_singleton _⟩
          simpa [localMap, contDiffOn_univ] using h1
        have hY_fits : Fits Set.univ Y b k := by
          intro x _
          obtain ⟨i, hi⟩ := C.covers x
          have hgood := hY_adm.2 i ((C.chart i).val x) ⟨x, interior_subset hi, rfl⟩
          rw [hchart_eq (C.chart i)] at hgood
          change denom (b * detPhi n (slots n)) k (jet k Y x) ≠ 0 at hgood
          rw [denom_mul] at hgood
          exact left_ne_zero_of_mul hgood
        have hLall : ContDiff ℝ ∞ (fun x : R n => confRecipe A b k (x, jet k Y x)) := by
          rw [contDiff_iff_contDiffAt]
          intro x
          have hjetY : ContDiffAt ℝ ∞ (fun y : R n => (y, jet k Y y)) x :=
            contDiffAt_id.prodMk (jet_smooth hY_sm.contDiffAt k)
          exact ((confRecipe_smooth A b k).contDiffAt
            ((domain_open b k).mem_nhds (hY_fits x trivial))).comp x hjetY
        have hRv : ∀ idx : Fin (slots n), ∃ terms : List (Term p),
            ∀ (h : SymSlot n → O → ℝ), (∀ t, Smooth p (h t)) → ∀ x : O,
              row p terms h x =
                (confRecipe A b k (x.val, jet k Y x.val)
                  (jet k (fun y i j => h (Sym2.mk i j) (retract p y)) x.val)).1 idx := fun idx =>
          rule_to_terms_open hO p
            (fun x => ((ContinuousLinearMap.proj idx).comp
              (ContinuousLinearMap.fst ℝ (R (slots n)) ℝ)).comp (confRecipe A b k (x, jet k Y x)))
            (contDiff_const.clm_comp hLall)
        choose Rv hRv_eq using hRv
        obtain ⟨Rσ, hRσ_eq⟩ := rule_to_terms_open hO p
          (fun x => (ContinuousLinearMap.snd ℝ (R (slots n)) ℝ).comp (confRecipe A b k (x, jet k Y x)))
          (contDiff_const.clm_comp hLall)
        refine ⟨fun r y => Y y.val r, fun r => restrict_smooth hO p fun y =>
            (contDiffAt_pi.mp hY_sm.contDiffAt) r, Rv, Rσ, fun h hh x i j => ?_⟩
        let hMat : R n → Mat n := fun y a e => h (Sym2.mk a e) (retract p y)
        have hhMat : OnPatch O hMat := fun y =>
          contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun e => hh (Sym2.mk a e) y
        have hsym : SymmetricOn O hMat := fun y _ a e => by simp [hMat, Sym2.eq_swap]
        have hinv := confRecipe_inverse hA hk_bud hO (fun y => hY_sm.contDiffAt)
          (fun y _ => hY_fits y trivial) hhMat hsym x.val x.property i j
        have hdisp_sm : OnPatch O (confDisp A b k Y hMat) :=
          confDisp_smooth A b k (fun y => hY_sm.contDiffAt) (fun y _ => hY_fits y trivial) hhMat
        have hV_eq : (fun r => row p (Rv r) h) = fun r y => confDisp A b k Y hMat y.val r := by
          funext r y; exact hRv_eq r h hh y
        have hσ_eq : row p Rσ h = fun y => confSigma A b k Y hMat y.val := by
          funext y; exact hRσ_eq h hh y
        have hphi_eq : phi Y x.val i j =
            ∑ r : Fin (slots n), partialD p i (fun y => Y y.val r) x *
              partialD p j (fun y => Y y.val r) x := by
          simp only [phi, pair, partial_eq hO p x (fun y => hY_sm.contDiffAt)]
          rfl
        rw [hV_eq, hσ_eq]
        change linearMetric p (fun r y => Y y.val r) (fun r y => confDisp A b k Y hMat y.val r) x i j -
            2 * confSigma A b k Y hMat x.val *
              ∑ r : Fin (slots n), partialD p i (fun y => Y y.val r) x *
                partialD p j (fun y => Y y.val r) x = _
        rw [← variation_eq hO p x (fun y => hY_sm.contDiffAt) hdisp_sm, ← hphi_eq, hinv]
        simp [hMat]

/-- Main Theorem 3B (Sharp nonempty `ConformalInfinitesimal` threshold on `ℝⁿ`, zero `n ≤ q`
hypothesis): a nonempty smooth family `U ⊆ (ℝⁿ → ℝ^q)` admits a uniform conformal
differential right inverse iff `slots n ≤ q`. -/
theorem conformal_sharp_nonempty {n q : ℕ} (hn : 1 ≤ n) :
    (∃ U : Set (R n → R q), U.Nonempty ∧ (∀ X ∈ U, SmoothMap n X) ∧ ConformalInfinitesimal n U) ↔
      slots n ≤ q := by
  constructor
  · rintro ⟨U, hne, hsm, hinf⟩
    exact conformalInfinitesimal_nonempty_necessary (by omega) hne hsm hinf
  · intro hq
    have hnq : n ≤ q := le_trans (n_le_slots hn) hq
    obtain ⟨X0, hX0⟩ := exists_linear_immersion hnq
    rcases lt_or_eq_of_le hq with hgt | rfl
    · obtain ⟨U, hU, hrel, hinf, _⟩ := conformal_above (by omega) hgt (R n)
      obtain ⟨C⟩ := Cover.exists_cover n (R n)
      obtain ⟨Y, hYU, _⟩ := hrel.2.2 X0 hX0 (C.window 0 (fun _ => 1) (fun _ => zero_lt_one))
      exact ⟨U, ⟨Y, hYU⟩, fun Z hZ => (hU.1 Z hZ).1, hinf⟩
    · by_cases hn1 : n = 1
      · subst hn1
        obtain ⟨_, hinf, _⟩ := conformal_one_one (R 1)
        exact ⟨{X : R 1 → R 1 | Immersion 1 X}, ⟨X0, hX0⟩, fun _ h => h.1, hinf⟩
      · obtain ⟨U, hrel, hinf, _⟩ := conformal_at_threshold_ge_two (n := n) (by omega) (R n)
        obtain ⟨C⟩ := Cover.exists_cover n (R n)
        obtain ⟨Y, hYU, _⟩ := hrel.2.2 X0 hX0 (C.window 0 (fun _ => 1) (fun _ => zero_lt_one))
        exact ⟨U, ⟨Y, hYU⟩, fun Z hZ => (hrel.1 Z hZ).1, hinf⟩

/-- Main Theorem 3C (Global sharp conformal inversion and openness threshold):
for all `1 ≤ n ≤ q`, `GenericConformalInversionAndOpenness n q ↔ slots n ≤ q`. -/
theorem conformal_sharp_threshold {n q : ℕ} (hn : 1 ≤ n) (hnq : n ≤ q) :
    GenericConformalInversionAndOpenness n q ↔ slots n ≤ q := by
  constructor
  · intro hgen
    by_contra hlt
    exact not_conformal_generic_below (by omega) hnq (Nat.lt_of_not_ge hlt) hgen
  · intro hq M _ _ _ _ _ _
    rcases lt_or_eq_of_le hq with hgt | rfl
    · obtain ⟨U, _, hrel, hinf, hopen⟩ := conformal_above (by omega) hgt M
      exact ⟨U, hrel, hinf, hopen⟩
    · by_cases hn1 : n = 1
      · subst hn1
        exact ⟨{X : M → R 1 | Immersion 1 X}, conformal_one_one M⟩
      · exact conformal_at_threshold_ge_two (by omega) M

/-- Main Theorem 3D (Full Whitney `GoodSet` regime, `slots n ≤ q` and `2 * n ≤ q`):
whenever smooth immersions are Whitney-dense (`2 * n ≤ q`) and `slots n ≤ q`, there exists
a Whitney-open dense subset `U` of ALL smooth maps (`GoodSet n U`) with uniform
`ConformalInfinitesimal n U` and smooth `ConformalLocallyOpen n U` on EVERY smooth `n`-manifold. -/
theorem conformal_goodSet_of_two_mul_le {n q : ℕ} (hn : 1 ≤ n) (hq : slots n ≤ q)
    (h2n : 2 * n ≤ q)
    (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M] :
    ∃ U : Set (M → R q),
      GoodSet n U ∧ ConformalInfinitesimal n U ∧ ConformalLocallyOpen n U := by
  rcases lt_or_eq_of_le hq with hgt | rfl
  · obtain ⟨U, hU, _, hinf, hopen⟩ := conformal_above (by omega) hgt M
    exact ⟨U, hU, hinf, hopen⟩
  · have hn3 : 3 ≤ n := by
      unfold slots at h2n
      by_contra hlt
      interval_cases n <;> omega
    exact conformal_at_threshold_ge_three hn3 M

end SharpThreshold

end Gromov.LocalDecomp.ConfOpen
end
