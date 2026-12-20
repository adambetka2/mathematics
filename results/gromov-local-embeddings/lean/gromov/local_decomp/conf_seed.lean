module

public import gromov.local_decomp.conf_graph

@[expose] public section

/-!
Nonzero finite-order conformal seed multiplier for all `n ≥ 2, q = s_n`:
- For `n = 2, q = 3`: explicit order-4 seed `conf_seed_two` from `conf_plan.lean`.
- For `n ≥ 3, q = s_n`: rank invariance of `LInv` under `O(q)` × local diffeomorphisms,
  continuous Gram-Schmidt graph reduction on an open neighborhood `goodOpen n d` around
  the canonical graph jet `Z₀`, nonlinear rank maximization + `graph_surjective` contradiction,
  and polynomial Cramer lift via `mvPoly_eq_zero_of_open` at order `d + 2 = n*(n-1) + 3`.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Matrix
open Filter Metric Set Topology Gromov Gromov.Jets Gromov.Universal Gromov.Targets
  Gromov.LocalDecomp.Conf Gromov.LocalDecomp.ConfCov Gromov.LocalDecomp.ConfGraph
  MvPolynomial Matrix

namespace Gromov.LocalDecomp.ConfSeed

-- ============================================================================
-- Section 1: Jacobian Chain Rule, `pullM_inv`, `pullDens`, and Rank Invariance
-- ============================================================================

lemma jacMat_id {n : ℕ} (y : R n) : jacMat (id : R n → R n) y = 1 := by
  ext a i
  simp only [jacMat, Matrix.of_apply, id_eq, Matrix.one_apply, partD]
  have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) a).hasFDerivAt (x := y)
  change (fderiv ℝ (⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) a)) y) (basisVector i) = _
  rw [hproj.fderiv]
  simp [basisVector, Pi.single_apply]

lemma jacMat_comp {n : ℕ} {f g : R n → R n} {y : R n}
    (hf : DifferentiableAt ℝ f (g y)) (hg : DifferentiableAt ℝ g y) :
    jacMat (f ∘ g) y = jacMat f (g y) * jacMat g y := by
  ext a i
  simp only [jacMat, Matrix.of_apply, Matrix.mul_apply, Function.comp_apply]
  exact partD_comp ((differentiableAt_pi.mp hf) a) hg i

lemma jacMat_congr_of_ev {n : ℕ} {f g : R n → R n} {y : R n} (h : f =ᶠ[𝓝 y] g) :
    jacMat f y = jacMat g y := by
  ext a i
  exact partD_congr_of_ev (h.mono fun _ hz => congrFun hz a) i

private lemma matrix_mul_eq_one_comm {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (h : A * B = 1) : B * A = 1 := by
  have hdet : A.det * B.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)
  have hB : B = A⁻¹ := by
    calc B = 1 * B := (Matrix.one_mul _).symm
      _ = (A⁻¹ * A) * B := by rw [Matrix.nonsing_inv_mul A hA]
      _ = A⁻¹ * (A * B) := Matrix.mul_assoc _ _ _
      _ = A⁻¹ := by rw [h, Matrix.mul_one]
  rw [hB, Matrix.nonsing_inv_mul A hA]

/-- Local diffeomorphism inversion identity for `pullM`: if `ψ (ψinv x) = x` near `0`,
then `pullM ψinv (pullM ψ M) =ᶠ[𝓝 0] M`. -/
theorem pullM_inv {n : ℕ} {ψ ψinv : R n → R n}
    (hψ : SmoothNear ψ 0) (hψinv : SmoothNear ψinv 0)
    (hψinv0 : ψinv 0 = 0)
    (hright : ∀ᶠ x in 𝓝 (0 : R n), ψ (ψinv x) = x)
    (M : R n → Matrix (Fin n) (Fin n) ℝ) :
    pullM ψinv (pullM ψ M) =ᶠ[𝓝 0] M := by
  have hψ_at : ∀ᶠ y in 𝓝 (ψinv 0), ContDiffAt ℝ ∞ ψ y := by
    rw [hψinv0]; exact hψ
  have hψ_ev : ∀ᶠ x in 𝓝 (0 : R n), ContDiffAt ℝ ∞ ψ (ψinv x) :=
    hψinv.at.continuousAt.tendsto.eventually hψ_at
  have hcomp_ev : ∀ᶠ x in 𝓝 (0 : R n), (ψ ∘ ψinv) =ᶠ[𝓝 x] id :=
    eventually_eventually_nhds.mpr hright
  filter_upwards [hψ_ev, hψinv, hright, hcomp_ev] with x hxψ hxψinv hxid hcomp
  let J₁ := jacMat ψ (ψinv x)
  let J₂ := jacMat ψinv x
  have hJ12 : J₁ * J₂ = 1 := by
    rw [← jacMat_comp (hxψ.differentiableAt (by simp)) (hxψinv.differentiableAt (by simp)),
      jacMat_congr_of_ev hcomp, jacMat_id]
  have hJ21 : J₂ * J₁ = 1 := matrix_mul_eq_one_comm hJ12
  have hdet12 : J₁.det * J₂.det = 1 := by
    rw [← Matrix.det_mul, hJ12, Matrix.det_one]
  have hdet1 : J₁.det ≠ 0 := left_ne_zero_of_mul_eq_one hdet12
  have hdet2 : J₂.det ≠ 0 := right_ne_zero_of_mul_eq_one hdet12
  have hadj2 : J₂.adjugate = J₂.det • J₁ := by
    calc J₂.adjugate = J₂.adjugate * 1 := (Matrix.mul_one _).symm
      _ = J₂.adjugate * (J₂ * J₁) := by rw [hJ21]
      _ = (J₂.adjugate * J₂) * J₁ := (Matrix.mul_assoc _ _ _).symm
      _ = (J₂.det • (1 : Matrix (Fin n) (Fin n) ℝ)) * J₁ := by rw [Matrix.adjugate_mul]
      _ = J₂.det • J₁ := by rw [Matrix.smul_mul, Matrix.one_mul]
  have hadj1 : J₁.adjugate = J₁.det • J₂ := by
    calc J₁.adjugate = J₁.adjugate * 1 := (Matrix.mul_one _).symm
      _ = J₁.adjugate * (J₁ * J₂) := by rw [hJ12]
      _ = (J₁.adjugate * J₁) * J₂ := (Matrix.mul_assoc _ _ _).symm
      _ = (J₁.det • (1 : Matrix (Fin n) (Fin n) ℝ)) * J₂ := by rw [Matrix.adjugate_mul]
      _ = J₁.det • J₂ := by rw [Matrix.smul_mul, Matrix.one_mul]
  have hadj_prod : J₂.adjugate * J₁.adjugate = 1 := by
    rw [hadj2, hadj1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm J₂.det J₁.det,
      hdet12, one_smul, hJ12]
  have hadj_prodT : J₁.adjugateᵀ * J₂.adjugateᵀ = 1 := by
    rw [← Matrix.transpose_mul, hadj_prod, Matrix.transpose_one]
  change J₂.det⁻¹ • (J₂.adjugate * (J₁.det⁻¹ • (J₁.adjugate * M (ψ (ψinv x)) * J₁.adjugateᵀ)) *
      J₂.adjugateᵀ) = M x
  rw [hxid]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc J₂.adjugate J₁.adjugate, hadj_prod, Matrix.one_mul,
    hadj_prodT, Matrix.mul_one]
  have hinv : J₂.det⁻¹ * J₁.det⁻¹ = 1 := by
    have : J₂.det * J₁.det = 1 := by rw [mul_comm]; exact hdet12
    field_simp [hdet1, hdet2]
    linarith
  rw [hinv, one_smul]

/-- Convert a symmetric `n × n` matrix field `M` back into a `SymSlot n` density field `e`
so that `matOfE (eOfMat M) = M`. -/
def eOfMat {n : ℕ} (M : R n → Matrix (Fin n) (Fin n) ℝ) (y : R n) (s : SymSlot n) : ℝ :=
  (if s.out.1 = s.out.2 then (1 / 2 : ℝ) else 1) * M y s.out.1 s.out.2

lemma smoothNear_eOfMat {n : ℕ} {M : R n → Matrix (Fin n) (Fin n) ℝ} {x : R n}
    (hM : ∀ i j, SmoothNear (fun y => M y i j) x) (s : SymSlot n) :
    SmoothNear (fun y => eOfMat M y s) x :=
  (smoothNear_const _ x).mul (hM s.out.1 s.out.2)

lemma matOfE_eOfMat {n : ℕ} {M : R n → Matrix (Fin n) (Fin n) ℝ} {y : R n}
    (hMs : (M y)ᵀ = M y) : matOfE (eOfMat M) y = M y := by
  ext i j
  simp only [matOfE, Matrix.of_apply, eOfMat]
  by_cases h : i = j
  · subst h
    rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out (Sym2.mk i i)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    · rw [h1, h2]; simp
  · rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out (Sym2.mk i j)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, ite_eq_right h, ite_eq_right h]; ring
    · have hne : j ≠ i := Ne.symm h
      have hsym := congrFun (congrFun hMs i) j
      simp only [Matrix.transpose_apply] at hsym
      rw [h1, h2, ite_eq_right h, ite_eq_right hne, hsym]; ring

lemma eOfMat_matOfE {n : ℕ} (e : R n → SymSlot n → ℝ) (y : R n) (s : SymSlot n) :
    eOfMat (matOfE e) y s = e y s := by
  simp only [eOfMat, matOfE, Matrix.of_apply, Sym2.mk_fst_out_snd_out]
  split_ifs <;> ring

lemma polyOfE_smul {n d : ℕ} (c : ℝ) (e : DensTD n d) (x : R n) (s : SymSlot n) :
    polyOfE (c • e) x s = c * polyOfE e x s := by
  simp only [polyOfE, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by ring

lemma matOfE_polyOfE_smul {n d : ℕ} (c : ℝ) (e : DensTD n d) (x : R n) (i j : Fin n) :
    matOfE (polyOfE (c • e)) x i j = c * matOfE (polyOfE e) x i j := by
  simp only [matOfE, Matrix.of_apply, polyOfE_smul]; ring

/-- Pullback of total-degree densities `DensTD n d →ₗ[ℝ] DensTD n d` induced by a smooth
local diffeomorphism `ψ` fixing `0`. -/
def pullDens {n d : ℕ} (ψ : R n → R n) (hψ : SmoothNear ψ 0) (hdet : (jacMat ψ 0).det ≠ 0) :
    DensTD n d →ₗ[ℝ] DensTD n d where
  toFun := fun e => densTDOfSmooth (eOfMat (pullM ψ (matOfE (polyOfE e))))
  map_add' := fun e₁ e₂ => by
    funext ⟨s, a⟩
    have hsm (e : DensTD n d) : SmoothNear (fun y => eOfMat (pullM ψ (matOfE (polyOfE e))) y s) 0 :=
      smoothNear_eOfMat (fun i j => smoothNear_pullM hψ hdet
        (fun a' b' => smoothNear_matOfE (smoothNear_polyOfE e (ψ 0)) a' b') i j) s
    have heq : (fun y => eOfMat (pullM ψ (matOfE (polyOfE (e₁ + e₂)))) y s) =
        fun y => eOfMat (pullM ψ (matOfE (polyOfE e₁))) y s +
          eOfMat (pullM ψ (matOfE (polyOfE e₂))) y s := by
      funext y
      have hM : matOfE (polyOfE (e₁ + e₂)) (ψ y) =
          matOfE (polyOfE e₁) (ψ y) + matOfE (polyOfE e₂) (ψ y) := by
        ext i j; exact matOfE_polyOfE_add e₁ e₂ (ψ y) i j
      simp only [eOfMat, pullM, hM, Matrix.add_mul, smul_add, Matrix.add_apply, mul_add]
    change iterPartD a.val (fun y => eOfMat (pullM ψ (matOfE (polyOfE (e₁ + e₂)))) y s) 0 = _
    rw [heq, iterPartD_add (hsm e₁) (hsm e₂)]; rfl
  map_smul' := fun c e => by
    funext ⟨s, a⟩
    have hsm : SmoothNear (fun y => eOfMat (pullM ψ (matOfE (polyOfE e))) y s) 0 :=
      smoothNear_eOfMat (fun i j => smoothNear_pullM hψ hdet
        (fun a' b' => smoothNear_matOfE (smoothNear_polyOfE e (ψ 0)) a' b') i j) s
    have heq : (fun y => eOfMat (pullM ψ (matOfE (polyOfE (c • e)))) y s) =
        fun y => c * eOfMat (pullM ψ (matOfE (polyOfE e))) y s := by
      funext y
      have hM : matOfE (polyOfE (c • e)) (ψ y) = c • matOfE (polyOfE e) (ψ y) := by
        ext i j; exact matOfE_polyOfE_smul c e (ψ y) i j
      simp only [eOfMat, pullM, hM, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
        smul_eq_mul]
      ring
    change iterPartD a.val (fun y => eOfMat (pullM ψ (matOfE (polyOfE (c • e)))) y s) 0 = _
    rw [heq, iterPartD_const_mul c hsm]; rfl

lemma pullDens_zero_ne {n d : ℕ} {ψ : R n → R n}
    (hψ : SmoothNear ψ 0) (hψ0 : ψ 0 = 0) (hdet : (jacMat ψ 0).det ≠ 0)
    {e : DensTD n d} (he0 : (fun s : SymSlot n => e (s, ⟨0, by simp [deg]⟩)) ≠ 0) :
    (fun s : SymSlot n => pullDens ψ hψ hdet e (s, ⟨0, by simp [deg]⟩)) ≠ 0 := by
  intro hz
  apply he0
  funext s
  have hM0 : pullM ψ (matOfE (polyOfE e)) 0 = 0 := by
    rw [← matOfE_eOfMat (pullM_symm ψ (matOfE_symm (polyOfE e)) 0)]
    ext i j
    simp only [matOfE, Matrix.of_apply, Matrix.zero_apply]
    have hs := congrFun hz (Sym2.mk i j)
    simp only [pullDens, LinearMap.coe_mk, AddHom.coe_mk, densTDOfSmooth, iterPartD_zero,
      Pi.zero_apply] at hs
    rw [hs, mul_zero]
  let J := jacMat ψ 0
  have h1 : J * pullM ψ (matOfE (polyOfE e)) 0 * Jᵀ = 0 := by rw [hM0, Matrix.mul_zero, Matrix.zero_mul]
  have hJA : J * J.adjugate = J.det • (1 : Matrix (Fin n) (Fin n) ℝ) := Matrix.mul_adjugate J
  have hATJT : J.adjugateᵀ * Jᵀ = J.det • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [← Matrix.transpose_mul, hJA, Matrix.transpose_smul, Matrix.transpose_one]
  have h2 : J * pullM ψ (matOfE (polyOfE e)) 0 * Jᵀ = J.det • matOfE (polyOfE e) 0 := by
    unfold pullM
    rw [hψ0]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc J J.adjugate, hJA, Matrix.smul_mul, Matrix.one_mul,
      hATJT, Matrix.mul_smul, Matrix.mul_one, smul_smul, smul_smul]
    congr 1
    dsimp only [J]
    field_simp [hdet]
  rw [h2] at h1
  have hM_zero : matOfE (polyOfE e) 0 = 0 := (smul_eq_zero.mp h1).resolve_left hdet
  have hs0 : eOfMat (matOfE (polyOfE e)) 0 s = 0 := by simp [eOfMat, hM_zero]
  rw [eOfMat_matOfE] at hs0
  have hpe := iterPartD_polyOfE_zero e s 0
  rw [iterPartD_zero, dite_eq_left (by simp [deg])] at hpe
  exact hpe.symm.trans hs0

lemma LInv_congr_jet {n d : ℕ} (hd : 1 ≤ d) {Z₁ Z₂ : JetTD n (slots n) (d + 2)}
    (h : ∀ r (a : TD n (d + 2)), a.val ≠ 0 → Z₁ (r, a) = Z₂ (r, a)) :
    LInv Z₁ = LInv Z₂ := by
  ext e idx
  refine eval_rowBounded_congr (fun r a ha0 had => ?_) (fun _ _ _ => rfl) (symRow_bounded hd idx)
  simp only [jetOfTD, dite_eq_left had]
  exact h r ⟨a, had⟩ ha0

lemma polyOfJet_zero_eval {n q k : ℕ} (Z : JetTD n q k) : polyOfJet Z 0 = 0 := by
  funext r
  have h := iterPartD_polyOfJet_zero Z r 0
  rw [iterPartD_zero] at h
  simpa using h

/-- `Qᵀ ∘ (jet_{d+2}(Q ∘ P_Z ∘ ψ)) ∘ ψinv` reproduces `Z` on all nonzero multi-indices
up to total degree `d + 2`. -/
lemma jetTDOfSmooth_comp_inv {n q k : ℕ} {Q : Matrix (Fin q) (Fin q) ℝ} (hQ : Qᵀ * Q = 1)
    {ψ ψinv : R n → R n} (hψ : SmoothNear ψ 0) (hψinv : SmoothNear ψinv 0)
    (hψ0 : ψ 0 = 0) (hψinv0 : ψinv 0 = 0)
    (hright : ∀ᶠ x in 𝓝 (0 : R n), ψ (ψinv x) = x)
    (Z : JetTD n q k) :
    let P' : R n → R q := fun y => Q *ᵥ polyOfJet Z (ψ y)
    let Z' : JetTD n q k := jetTDOfSmooth P'
    let P'' : R n → R q := fun x => Qᵀ *ᵥ polyOfJet Z' (ψinv x)
    ∀ r (a : TD n k), a.val ≠ 0 → jetTDOfSmooth P'' (r, a) = Z (r, a) := by
  intro P' Z' P'' r a ha0
  have hP'_sm (s : Fin q) : SmoothNear (fun y => P' y s) 0 :=
    SmoothNear.sum Finset.univ _ fun t _ =>
      (smoothNear_const _ _).mul ((smoothNear_polyOfJet Z (ψ 0)).pi_coord t |>.comp hψ)
  have hdiff_sm (s : Fin q) : SmoothNear (fun y => polyOfJet Z' y s - P' y s) 0 :=
    (((smoothNear_polyOfJet Z' 0).pi_coord s).add
      ((smoothNear_const (-1 : ℝ) 0).mul (hP'_sm s))).mono fun _ hy =>
      hy.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by ring)
  have hdiff_comp (s : Fin q) :
      SmoothNear ((fun y => polyOfJet Z' y s - P' y s) ∘ ψinv) 0 := by
    have h0 : SmoothNear (fun y => polyOfJet Z' y s - P' y s) (ψinv 0) := by
      rw [hψinv0]; exact hdiff_sm s
    exact h0.comp hψinv
  have hdiff_van (s : Fin q) : VanishesTo k (fun y => polyOfJet Z' y s - P' y s) := by
    intro b hb
    rw [iterPartD_sub ((smoothNear_polyOfJet Z' 0).pi_coord s) (hP'_sm s)]
    by_cases hb0 : b = 0
    · subst hb0
      have h1 : polyOfJet Z' 0 s = 0 := congrFun (polyOfJet_zero_eval Z') s
      have h2 : P' 0 s = 0 := by simp [P', hψ0, polyOfJet_zero_eval]
      simp [iterPartD_zero, h1, h2]
    · rw [iterPartD_polyOfJet_zero, dite_eq_left ⟨hb0, hb⟩]
      simp [Z', jetTDOfSmooth]
  have hP''_sub_ev : (fun x => P'' x r - polyOfJet Z x r) =ᶠ[𝓝 0]
      fun x => ∑ s : Fin q, Qᵀ r s * ((fun y => polyOfJet Z' y s - P' y s) ∘ ψinv) x := by
    filter_upwards [hright] with x hx
    have hinv : Qᵀ *ᵥ P' (ψinv x) = polyOfJet Z x := by
      dsimp only [P']
      rw [hx, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
    have h1 := congrFun hinv r
    calc P'' x r - polyOfJet Z x r
        = (Qᵀ *ᵥ polyOfJet Z' (ψinv x)) r - (Qᵀ *ᵥ P' (ψinv x)) r := by rw [h1]
      _ = ∑ s : Fin q, Qᵀ r s * (polyOfJet Z' (ψinv x) s - P' (ψinv x) s) := by
          simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
  have hvan : VanishesTo k (fun x => P'' x r - polyOfJet Z x r) := by
    rw [vanishesTo_congr hP''_sub_ev]
    refine vanishesTo_sum Finset.univ k _
      (fun s _ => (smoothNear_const _ _).mul (hdiff_comp s))
      (fun s _ => vanishesTo_const_mul _ (hdiff_comp s)
        (vanishesTo_comp hψinv hψinv0 (hdiff_sm s) (hdiff_van s)))
  have hP''_sm : SmoothNear (fun x => P'' x r) 0 :=
    SmoothNear.sum Finset.univ _ fun s _ =>
      (smoothNear_const _ _).mul ((smoothNear_polyOfJet Z' (ψinv 0)).pi_coord s |>.comp hψinv)
  have h0 := hvan a.val a.property
  rw [iterPartD_sub hP''_sm ((smoothNear_polyOfJet Z 0).pi_coord r),
    iterPartD_polyOfJet_zero, dite_eq_left ⟨ha0, a.property⟩] at h0
  exact sub_eq_zero.mp h0

/-- **Covariance & Rank Invariance of `LInv`**: under an orthogonal target rotation `Q`
and a smooth local diffeomorphism `(ψ, ψinv)` fixing `0`, `pullDens ψ` embeds
`ker (LInv Z)` into `ker (LInv Z')` and `finrank (range (LInv Z)) = finrank (range (LInv Z'))`. -/
theorem rank_LInv_cov {n d : ℕ} (hd : 1 ≤ d)
    {Q : Matrix (Fin (slots n)) (Fin (slots n)) ℝ} (hQ : Qᵀ * Q = 1)
    {ψ ψinv : R n → R n} (hψ : SmoothNear ψ 0) (hψinv : SmoothNear ψinv 0)
    (hψ0 : ψ 0 = 0) (hψinv0 : ψinv 0 = 0)
    (hleft : ∀ᶠ y in 𝓝 (0 : R n), ψinv (ψ y) = y)
    (hright : ∀ᶠ x in 𝓝 (0 : R n), ψ (ψinv x) = x)
    (hdet_ψ : (jacMat ψ 0).det ≠ 0) (hdet_ψinv : (jacMat ψinv 0).det ≠ 0)
    (Z : JetTD n (slots n) (d + 2)) :
    let Z' : JetTD n (slots n) (d + 2) := jetTDOfSmooth (fun y => Q *ᵥ polyOfJet Z (ψ y))
    (∀ e : DensTD n d, LInv Z e = 0 → LInv Z' (pullDens ψ hψ hdet_ψ e) = 0) ∧
    Module.finrank ℝ (LinearMap.range (LInv Z)) = Module.finrank ℝ (LinearMap.range (LInv Z')) := by
  intro Z'
  have hker_le : ∀ (Q₁ : Matrix (Fin (slots n)) (Fin (slots n)) ℝ), Q₁ᵀ * Q₁ = 1 →
      ∀ (φ φinv : R n → R n) (hφ : SmoothNear φ 0) (hφinv : SmoothNear φinv 0),
      φ 0 = 0 → φinv 0 = 0 → (∀ᶠ x in 𝓝 (0 : R n), φ (φinv x) = x) →
      (hdet1 : (jacMat φ 0).det ≠ 0) →
      ∀ (W : JetTD n (slots n) (d + 2)),
      let W' : JetTD n (slots n) (d + 2) := jetTDOfSmooth (fun y => Q₁ *ᵥ polyOfJet W (φ y))
      (∀ e : DensTD n d, LInv W e = 0 → LInv W' (pullDens φ hφ hdet1 e) = 0) ∧
      Module.finrank ℝ (LinearMap.ker (LInv W)) ≤ Module.finrank ℝ (LinearMap.ker (LInv W')) := by
    intro Q₁ hQ₁ φ φinv hφ hφinv hφ0 hφinv0 hφright hdet1 W W'
    have hP'_sm : SmoothNear (fun y => Q₁ *ᵥ polyOfJet W (φ y)) 0 := by
      have hall : ∀ᶠ y in 𝓝 (0 : R n), ∀ r : Fin (slots n),
          ContDiffAt ℝ ∞ (fun z => (Q₁ *ᵥ polyOfJet W (φ z)) r) y := by
        rw [Filter.eventually_all]; intro r
        exact SmoothNear.sum Finset.univ _ fun s _ =>
          (smoothNear_const _ _).mul (((smoothNear_polyOfJet W (φ 0)).pi_coord s).comp hφ)
      exact hall.mono fun _ hy => contDiffAt_pi.mpr hy
    have hmap : ∀ e : DensTD n d, LInv W e = 0 → LInv W' (pullDens φ hφ hdet1 e) = 0 := by
      intro e he
      have hpoly := LInv_eq_poly hd W e
      have hF : ∀ r, VanishesTo (d - 1) (adjF (polyOfJet W) (matOfE (polyOfE e)) r) := by
        intro r a ha
        have h1 := hpoly.1 r ⟨a, ha⟩
        rw [he] at h1; exact h1.symm
      have hG : VanishesTo d (adjG (polyOfJet W) (matOfE (polyOfE e))) := by
        intro a ha
        have h1 := hpoly.2.1 ⟨a, ha⟩
        rw [he] at h1; exact h1.symm
      have hH : ∀ I, VanishesTo d (adjH (polyOfJet W) (matOfE (polyOfE e)) I) := by
        intro I a ha
        have h1 := hpoly.2.2 I ⟨a, ha⟩
        rw [he] at h1; exact h1.symm
      obtain ⟨hF', hG', hH'⟩ := vanishesTo_cov hQ₁ (smoothNear_polyOfJet W 0) hφ hφ0
        (fun a b => smoothNear_matOfE (smoothNear_polyOfE e 0) a b) hdet1 hF hG hH
      let e' : R n → SymSlot n → ℝ := eOfMat (pullM φ (matOfE (polyOfE e)))
      have he'_sm : ∀ s, SmoothNear (fun y => e' y s) 0 := fun s =>
        smoothNear_eOfMat (fun i j => smoothNear_pullM hφ hdet1
          (fun a b => smoothNear_matOfE (smoothNear_polyOfE e (φ 0)) a b) i j) s
      have hmat_e' : matOfE e' = pullM φ (matOfE (polyOfE e)) :=
        funext fun y => matOfE_eOfMat (pullM_symm φ (matOfE_symm (polyOfE e)) y)
      have hsm := LInv_eq_smooth hd hP'_sm he'_sm
      funext idx
      rcases idx with ⟨r, a⟩ | a | ⟨I, a⟩
      · change LInv (jetTDOfSmooth (k := d + 2) (fun y => Q₁ *ᵥ polyOfJet W (φ y)))
          (densTDOfSmooth (d := d) e') (Sum.inl (r, a)) = 0
        rw [hsm.1 r a, hmat_e']; exact hF' r a.val a.property
      · change LInv (jetTDOfSmooth (k := d + 2) (fun y => Q₁ *ᵥ polyOfJet W (φ y)))
          (densTDOfSmooth (d := d) e') (Sum.inr (Sum.inl a)) = 0
        rw [hsm.2.1 a, hmat_e']; exact hG' a.val a.property
      · change LInv (jetTDOfSmooth (k := d + 2) (fun y => Q₁ *ᵥ polyOfJet W (φ y)))
          (densTDOfSmooth (d := d) e') (Sum.inr (Sum.inr (I, a))) = 0
        rw [hsm.2.2 I a, hmat_e']; exact hH' I a.val a.property
    refine ⟨hmap, ?_⟩
    let φK : LinearMap.ker (LInv W) →ₗ[ℝ] LinearMap.ker (LInv W') :=
      ((pullDens φ hφ hdet1).domRestrict (LinearMap.ker (LInv W))).codRestrict
        (LinearMap.ker (LInv W')) (fun e => hmap e.val e.property)
    refine LinearMap.finrank_le_finrank_of_injective (f := φK) ?_
    rw [injective_iff_map_eq_zero]
    intro ⟨e, he⟩ h0
    apply Subtype.ext
    have hpd0 : pullDens φ hφ hdet1 e = 0 := congrArg Subtype.val h0
    have hM_van : ∀ i j : Fin n, VanishesTo d (fun y => pullM φ (matOfE (polyOfE e)) y i j) := by
      intro i j a ha
      have he'0 : iterPartD a (fun y => eOfMat (pullM φ (matOfE (polyOfE e))) y (Sym2.mk i j)) 0 = 0 := by
        exact congrFun hpd0 (Sym2.mk i j, ⟨a, ha⟩)
      have hmat_e' : (fun y => pullM φ (matOfE (polyOfE e)) y i j) =
          fun y => (if i = j then (2 : ℝ) else 1) * eOfMat (pullM φ (matOfE (polyOfE e))) y (Sym2.mk i j) := by
        funext y
        have hm := congrFun (congrFun (matOfE_eOfMat (pullM_symm φ (matOfE_symm (polyOfE e)) y)) i) j
        exact hm.symm
      rw [hmat_e', iterPartD_const_mul _ (smoothNear_eOfMat (fun a' b' => smoothNear_pullM hφ hdet1
        (fun c₁ c₂ => smoothNear_matOfE (smoothNear_polyOfE e (φ 0)) c₁ c₂) a' b') _), he'0, mul_zero]
    have hpull_van : ∀ i j : Fin n,
        VanishesTo d (fun x => pullM φinv (pullM φ (matOfE (polyOfE e))) x i j) := by
      intro i j
      have hJ : ∀ r c, SmoothNear (fun x => jacMat φinv x r c) 0 :=
        fun r c => smoothNear_jacMat_entry hφinv r c
      have hdet_inv_sm : SmoothNear (fun x => ((jacMat φinv x).det)⁻¹) 0 := by
        have hdet2 : (jacMat φinv 0).det ≠ 0 := by
          have h1 := jacMat_comp (by rw [hφinv0]; exact hφ.at.differentiableAt (by simp))
            (hφinv.at.differentiableAt (by simp))
          have hright' : (φ ∘ φinv) =ᶠ[𝓝 0] id := hφright
          rw [jacMat_congr_of_ev hright', jacMat_id] at h1
          have h2 := congrArg Matrix.det h1
          rw [Matrix.det_one, Matrix.det_mul] at h2
          exact right_ne_zero_of_mul_eq_one h2.symm
        exact (smoothNear_det hJ).inv hdet2
      have hAdj : ∀ r c, SmoothNear (fun x => (jacMat φinv x).adjugate r c) 0 := by
        intro r c
        have hall : ∀ᶠ x in 𝓝 (0 : R n), ∀ a' b', ContDiffAt ℝ ∞ (fun w => jacMat φinv w a' b') x := by
          rw [Filter.eventually_all]; intro a'; rw [Filter.eventually_all]; intro b'; exact hJ a' b'
        exact hall.mono fun _ hx => contDiffAt_adjugate_entry hx r c
      have hM_sm : ∀ a' b', SmoothNear (fun y => pullM φ (matOfE (polyOfE e)) y a' b') 0 :=
        fun a' b' => smoothNear_pullM hφ hdet1
          (fun c₁ c₂ => smoothNear_matOfE (smoothNear_polyOfE e (φ 0)) c₁ c₂) a' b'
      have hexp : (fun x => pullM φinv (pullM φ (matOfE (polyOfE e))) x i j) =
          fun x => ((jacMat φinv x).det)⁻¹ * ∑ b : Fin n, ∑ a : Fin n,
            ((jacMat φinv x).adjugate i a * (jacMat φinv x).adjugate j b) *
              ((fun y => pullM φ (matOfE (polyOfE e)) y a b) ∘ φinv) x := by
        funext x
        simp only [pullM, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
          Finset.sum_mul, Function.comp_apply]
        congr 1
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
      rw [hexp]
      refine vanishesTo_mul_right hdet_inv_sm
        (SmoothNear.sum Finset.univ _ fun b _ => SmoothNear.sum Finset.univ _ fun a _ =>
          ((hAdj i a).mul (hAdj j b)).mul
            (SmoothNear.comp (by rw [hφinv0]; exact hM_sm a b) hφinv))
        (vanishesTo_sum Finset.univ d _
          (fun b _ => SmoothNear.sum Finset.univ _ fun a _ =>
            ((hAdj i a).mul (hAdj j b)).mul
              (SmoothNear.comp (by rw [hφinv0]; exact hM_sm a b) hφinv))
          (fun b _ => vanishesTo_sum Finset.univ d _
            (fun a _ => ((hAdj i a).mul (hAdj j b)).mul
              (SmoothNear.comp (by rw [hφinv0]; exact hM_sm a b) hφinv))
            (fun a _ => vanishesTo_mul_right ((hAdj i a).mul (hAdj j b))
              (SmoothNear.comp (by rw [hφinv0]; exact hM_sm a b) hφinv)
              (vanishesTo_comp hφinv hφinv0 (hM_sm a b) (hM_van a b)))))
    funext ⟨s, a⟩
    have hinv_ev : (fun x => pullM φinv (pullM φ (matOfE (polyOfE e))) x s.out.1 s.out.2) =ᶠ[𝓝 0]
        fun x => matOfE (polyOfE e) x s.out.1 s.out.2 :=
      (pullM_inv hφ hφinv hφinv0 hφright (matOfE (polyOfE e))).mono fun x hx =>
        congrFun (congrFun hx s.out.1) s.out.2
    have hme := (vanishesTo_congr hinv_ev).mp (hpull_van s.out.1 s.out.2) a.val a.property
    change iterPartD a.val (fun x => (if s.out.1 = s.out.2 then (2 : ℝ) else 1) *
      polyOfE e x (Sym2.mk s.out.1 s.out.2)) 0 = 0 at hme
    rw [Sym2.mk_fst_out_snd_out, iterPartD_const_mul _ (smoothNear_polyOfE e 0 s),
      iterPartD_polyOfE_zero, dite_eq_left a.property] at hme
    have hcne : (if s.out.1 = s.out.2 then (2 : ℝ) else 1) ≠ 0 := by split_ifs <;> norm_num
    exact (mul_eq_zero.mp hme).resolve_left hcne
  have hfwd := hker_le Q hQ ψ ψinv hψ hψinv hψ0 hψinv0 hright hdet_ψ Z
  have hQTQ : Qᵀᵀ * Qᵀ = 1 := by
    rw [Matrix.transpose_transpose]
    exact matrix_mul_eq_one_comm hQ
  have hbwd := hker_le Qᵀ hQTQ ψinv ψ hψinv hψ hψinv0 hψ0 hleft hdet_ψinv Z'
  have hZ_back : LInv (jetTDOfSmooth (fun x => Qᵀ *ᵥ polyOfJet Z' (ψinv x))) = LInv Z :=
    LInv_congr_jet hd (jetTDOfSmooth_comp_inv hQ hψ hψinv hψ0 hψinv0 hright Z)
  dsimp only at hbwd
  rw [hZ_back] at hbwd
  have hker_eq : Module.finrank ℝ (LinearMap.ker (LInv Z)) =
      Module.finrank ℝ (LinearMap.ker (LInv Z')) := le_antisymm hfwd.2 hbwd.2
  have hr1 := (LInv Z).finrank_range_add_finrank_ker
  have hr2 := (LInv Z').finrank_range_add_finrank_ker
  exact ⟨hfwd.1, by omega⟩

-- ============================================================================
-- Section 2: Canonical Graph Jet `Z₀`, Open Set `goodOpen`, and Cramer Identity
-- ============================================================================

/-- Canonical graph jet `Z₀` with `IsGraphJet Z₀` and `graphHessMat Z₀ = 2 • 1`. -/
def Z₀ (n d : ℕ) : JetTD n (slots n) (d + 2) :=
  fun ra =>
    if hr : ra.1.val < n then
      if ra.2.val = unitMI ⟨ra.1.val, hr⟩ then 1 else 0
    else
      let α := pairOfCoord ra.1 (Nat.not_lt.mp hr)
      if ra.2.val = unitMI α.val.1 + unitMI α.val.2 then 1 else 0

lemma isGraphJet_Z₀ (n d : ℕ) : IsGraphJet (Z₀ n d) := by
  refine ⟨fun i a => ?_, fun r hr j => ?_⟩
  · simp [Z₀, i.isLt]
  · have hlt : ¬ r.val < n := Nat.not_lt.mpr hr
    simp only [Z₀, dite_eq_right hlt]
    have hne : unitMI j ≠ unitMI (pairOfCoord r hr).val.1 + unitMI (pairOfCoord r hr).val.2 := by
      intro h
      have hdeg := congrArg deg h
      rw [deg_step] at hdeg
      simp [deg, unitMI] at hdeg
    exact ite_eq_right hne

lemma graphHessMat_Z₀ (n d : ℕ) : graphHessMat (Z₀ n d) = (2 : ℝ) • (1 : Matrix (PairLT n) (PairLT n) ℝ) := by
  ext α β
  simp only [graphHessMat, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Z₀, dite_eq_right (Nat.not_lt.mpr (coordOfPair_ge α)), pairOfCoord_coordOfPair]
  have hiff : unitMI β.val.1 + unitMI β.val.2 = unitMI α.val.1 + unitMI α.val.2 ↔ α = β := by
    have hmk : ∀ γ : PairLT n, unitMI γ.val.1 + unitMI γ.val.2 = pairIndex (Sym2.mk γ.val.1 γ.val.2) := by
      intro γ
      unfold pairIndex
      rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out (Sym2.mk γ.val.1 γ.val.2)) with ⟨a, b⟩ | ⟨a, b⟩
      · rw [a, b]
      · rw [a, b, add_comm]
    rw [hmk β, hmk α, pair_injective.eq_iff, Sym2.eq_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Subtype.ext (Prod.ext h1.symm h2.symm)
      · have hα := α.property; have hβ := β.property
        rw [h1, h2] at hβ; omega
    · intro h; subst h; exact Or.inl ⟨rfl, rfl⟩
  by_cases h : α = β
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

lemma det_graphHessMat_Z₀_ne (n d : ℕ) : (graphHessMat (Z₀ n d)).det ≠ 0 := by
  rw [graphHessMat_Z₀, Matrix.det_smul, Matrix.det_one, mul_one]
  exact pow_ne_zero _ (by norm_num)

/-- Frame vectors of a jet `Z`: the first `n` columns of `dP_Z(0)` followed by the standard
basis vectors for `r ≥ n`. -/
def frameVecs {n d : ℕ} (Z : JetTD n (slots n) (d + 2)) : Fin (slots n) → R (slots n) :=
  fun i =>
    if hi : i.val < n then
      fun r => Z (r, ⟨unitMI ⟨i.val, hi⟩, by simp [deg, unitMI]⟩)
    else
      basisVector i

lemma frameVecs_Z₀ (n d : ℕ) : frameVecs (Z₀ n d) = basisVector := by
  funext i r
  unfold frameVecs
  by_cases hi : i.val < n
  · simp only [hi, ↓reduceDIte, Z₀]
    by_cases hr : r.val < n
    · simp only [hr, ↓reduceDIte]
      have hiff : unitMI ⟨i.val, hi⟩ = unitMI ⟨r.val, hr⟩ ↔ r = i := by
        rw [Universal.unit_inj]
        exact ⟨fun h => Fin.ext (congrArg Fin.val h).symm, fun h => Fin.ext (congrArg Fin.val h).symm⟩
      by_cases hri : r = i
      · subst hri; simp [basisVector]
      · rw [ite_eq_right (mt hiff.mp hri)]; simp [basisVector, hri]
    · simp only [hr, ↓reduceDIte]
      have hne : unitMI ⟨i.val, hi⟩ ≠
          unitMI (pairOfCoord r (Nat.not_lt.mp hr)).val.1 +
          unitMI (pairOfCoord r (Nat.not_lt.mp hr)).val.2 := by
        intro h
        have hd := congrArg deg h
        rw [deg_step] at hd; simp [deg, unitMI] at hd
      have hri : r ≠ i := fun h => hr (h ▸ hi)
      rw [ite_eq_right hne]; simp [basisVector, hri]
  · simp only [hi, ↓reduceDIte]

/-- The top `n × n` block `B(Z) = (Q(Z) * dP_Z(0))_{0..n-1}`. -/
def topBlock {n d : ℕ} (Z : JetTD n (slots n) (d + 2)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    ∑ s : Fin (slots n),
      gsMatrix (slots n) (frameVecs Z) ⟨i.val, lt_of_lt_of_le i.isLt (n_le_slots n)⟩ s *
      Z (s, ⟨unitMI j, by simp [deg, unitMI]⟩)

lemma topBlock_Z₀ (n d : ℕ) : topBlock (Z₀ n d) = 1 := by
  ext i j
  simp only [topBlock, Matrix.of_apply, frameVecs_Z₀, gsMatrix_basis, Matrix.one_apply]
  rw [Finset.sum_eq_single ⟨i.val, lt_of_lt_of_le i.isLt (n_le_slots n)⟩]
  · simp only [↓reduceIte, one_mul, Z₀, i.isLt, ↓reduceDIte]
    have hiff : unitMI j = unitMI i ↔ i = j := by rw [Universal.unit_inj, eq_comm]
    by_cases h : i = j <;> simp [hiff, h]
  · intro s _ hs; simp [Ne.symm hs]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- The transformed off-diagonal Hessian matrix `M_0(Z_*)` computed algebraically from `Z`. -/
def transHessMat {n d : ℕ} (Z : JetTD n (slots n) (d + 2)) : Matrix (PairLT n) (PairLT n) ℝ :=
  Matrix.of fun α β =>
    2 * ∑ a : Fin n, ∑ b : Fin n,
      (∑ s : Fin (slots n),
        gsMatrix (slots n) (frameVecs Z) (coordOfPair α) s *
        Z (s, ⟨unitMI a + unitMI b, by rw [deg_step]; simp [deg, unitMI]⟩)) *
      (topBlock Z)⁻¹ a β.val.1 * (topBlock Z)⁻¹ b β.val.2

lemma transHessMat_Z₀ (n d : ℕ) : transHessMat (Z₀ n d) = graphHessMat (Z₀ n d) := by
  have hinv1 : (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ = 1 := by simp
  ext α β
  simp only [transHessMat, graphHessMat, Matrix.of_apply, frameVecs_Z₀, gsMatrix_basis,
    topBlock_Z₀, hinv1, Matrix.one_apply]
  congr 1
  rw [Finset.sum_eq_single β.val.1]
  · rw [Finset.sum_eq_single β.val.2]
    · rw [Finset.sum_eq_single (coordOfPair α)]
      · simp
      · intro s _ hs; simp [Ne.symm hs]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro b _ hb; simp [hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => by simp [ha]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Open set of nondegenerate jets in `JetTD n (slots n) (d + 2)` admitting graph reduction
with invertible off-diagonal Hessian. -/
def goodOpen (n d : ℕ) : Set (JetTD n (slots n) (d + 2)) :=
  {Z | (Matrix.of (frameVecs Z)).det ≠ 0 ∧ (topBlock Z).det ≠ 0 ∧ (transHessMat Z).det ≠ 0}

lemma Z₀_mem_goodOpen (n d : ℕ) : Z₀ n d ∈ goodOpen n d := by
  refine ⟨?_, ?_, ?_⟩
  · have hmat : Matrix.of (frameVecs (Z₀ n d)) = (1 : Matrix (Fin (slots n)) (Fin (slots n)) ℝ) := by
      ext i j; simp [frameVecs_Z₀, basisVector, Pi.single_apply, Matrix.one_apply, eq_comm]
    rw [hmat, Matrix.det_one]; exact one_ne_zero
  · rw [topBlock_Z₀, Matrix.det_one]; exact one_ne_zero
  · rw [transHessMat_Z₀]; exact det_graphHessMat_Z₀_ne n d

lemma frameVecs_linearIndependent {n d : ℕ} {Z : JetTD n (slots n) (d + 2)}
    (hdet : (Matrix.of (frameVecs Z)).det ≠ 0) : LinearIndependent ℝ (frameVecs Z) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmv : (Matrix.of (frameVecs Z))ᵀ *ᵥ c = 0 := by
    ext r
    have hr := congrFun hc r
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hr
  have hdetT : ((Matrix.of (frameVecs Z))ᵀ).det ≠ 0 := by rwa [Matrix.det_transpose]
  have h1 := congrArg (fun v => ((Matrix.of (frameVecs Z))ᵀ).adjugate *ᵥ v) hmv
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero] at h1
  exact congrFun ((smul_eq_zero.mp h1).resolve_left hdetT)

lemma isOpen_goodOpen (n d : ℕ) : IsOpen (goodOpen n d) := by
  rw [isOpen_iff_mem_nhds]
  intro Z hZ
  have hframe_cont : Continuous (fun W : JetTD n (slots n) (d + 2) => frameVecs W) := by
    refine continuous_pi fun i => ?_
    unfold frameVecs
    split_ifs
    · exact continuous_pi fun r => continuous_apply (r, _)
    · exact continuous_const
  have hdet_frame_cont : Continuous (fun W : JetTD n (slots n) (d + 2) => (Matrix.of (frameVecs W)).det) := by
    apply Continuous.matrix_det
    refine continuous_pi fun i => continuous_pi fun r => ?_
    exact (continuous_apply r).comp ((continuous_apply i).comp hframe_cont)
  have hli := frameVecs_linearIndependent hZ.1
  have hgs_cont (r s : Fin (slots n)) :
      ContinuousAt (fun W : JetTD n (slots n) (d + 2) => gsMatrix (slots n) (frameVecs W) r s) Z :=
    (gsMatrix_continuousAt hli r s).comp hframe_cont.continuousAt
  have hB_cont (i j : Fin n) : ContinuousAt (fun W : JetTD n (slots n) (d + 2) => topBlock W i j) Z :=
    continuousAt_finset_sum' Finset.univ _ fun s _ =>
      (hgs_cont _ s).mul (continuous_apply (s, _)).continuousAt
  have hdetB_cont : ContinuousAt (fun W : JetTD n (slots n) (d + 2) => (topBlock W).det) Z := by
    have hpi : ContinuousAt (fun W : JetTD n (slots n) (d + 2) => topBlock W) Z :=
      continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => hB_cont i j
    exact (continuous_id.matrix_det.continuousAt).comp hpi
  have hBinv_cont (a b : Fin n) : ContinuousAt (fun W : JetTD n (slots n) (d + 2) => (topBlock W)⁻¹ a b) Z := by
    have heq : (fun W : JetTD n (slots n) (d + 2) => (topBlock W)⁻¹ a b) =
        fun W => (topBlock W).det⁻¹ * (topBlock W).adjugate a b := by
      funext W; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    rw [heq]
    refine (hdetB_cont.inv₀ hZ.2.1).mul ?_
    have hadj : (fun W : JetTD n (slots n) (d + 2) => (topBlock W).adjugate a b) =
        fun W => ((topBlock W).updateRow b (Pi.single a 1)).det := by
      funext W; exact Matrix.adjugate_apply _ a b
    rw [hadj]
    have hupd : ContinuousAt (fun W : JetTD n (slots n) (d + 2) => (topBlock W).updateRow b (Pi.single a 1)) Z := by
      refine continuousAt_pi.mpr fun r => continuousAt_pi.mpr fun c => ?_
      by_cases hrb : r = b
      · subst hrb; simp [Matrix.updateRow_self]; exact continuousAt_const
      · simp [Matrix.updateRow_ne hrb]; exact hB_cont r c
    exact (continuous_id.matrix_det.continuousAt).comp hupd
  have htrans_cont : ContinuousAt (fun W : JetTD n (slots n) (d + 2) => (transHessMat W).det) Z := by
    have hpi : ContinuousAt (fun W : JetTD n (slots n) (d + 2) => transHessMat W) Z := by
      refine continuousAt_pi.mpr fun α => continuousAt_pi.mpr fun β => ?_
      exact continuousAt_const.mul (continuousAt_finset_sum' Finset.univ _ fun a _ =>
        continuousAt_finset_sum' Finset.univ _ fun b _ =>
          ((continuousAt_finset_sum' Finset.univ _ fun s _ =>
            (hgs_cont _ s).mul (continuous_apply (s, _)).continuousAt).mul
              (hBinv_cont a β.val.1)).mul (hBinv_cont b β.val.2))
    exact (continuous_id.matrix_det.continuousAt).comp hpi
  filter_upwards [hdet_frame_cont.continuousAt.eventually_ne hZ.1,
    hdetB_cont.eventually_ne hZ.2.1, htrans_cont.eventually_ne hZ.2.2] with W h1 h2 h3
  exact ⟨h1, h2, h3⟩

lemma goodOpen_congr {n d : ℕ} {Z₁ Z₂ : JetTD n (slots n) (d + 2)}
    (h : ∀ r (a : TD n (d + 2)), a.val ≠ 0 → Z₁ (r, a) = Z₂ (r, a)) :
    Z₁ ∈ goodOpen n d ↔ Z₂ ∈ goodOpen n d := by
  have hunit (r : Fin (slots n)) (j : Fin n) :
      Z₁ (r, ⟨unitMI j, by simp [deg, unitMI]⟩) = Z₂ (r, ⟨unitMI j, by simp [deg, unitMI]⟩) :=
    h r _ (fun h0 => by have := congrFun h0 j; simp [unitMI] at this)
  have hpair (r : Fin (slots n)) (a b : Fin n) :
      Z₁ (r, ⟨unitMI a + unitMI b, by rw [deg_step]; simp [deg, unitMI]⟩) =
      Z₂ (r, ⟨unitMI a + unitMI b, by rw [deg_step]; simp [deg, unitMI]⟩) :=
    h r _ (fun h0 => by have := congrFun h0 b; simp [unitMI] at this)
  have hfv : frameVecs Z₁ = frameVecs Z₂ := by
    funext i r; unfold frameVecs; split_ifs with hi
    · exact hunit r _
    · rfl
  have htb : topBlock Z₁ = topBlock Z₂ := by
    ext i j; simp [topBlock, hfv, hunit]
  have hth : transHessMat Z₁ = transHessMat Z₂ := by
    ext α β; simp [transHessMat, hfv, htb, hpair]
  simp only [goodOpen, Set.mem_ofPred_eq, hfv, htb, hth]

/-- For every `Z ∈ goodOpen n d`, construct an orthogonal `Q`, local diffeomorphism `(ψ, ψinv)`
fixing `0`, transformed graph jet `Z_*` with invertible `graphHessMat Z_*`, and continuous
linear pullback map `T` returning `Z_*` into `goodOpen n d` with `LInv (T Z_*) = LInv Z`. -/
lemma graphTransform_of_goodOpen {n d : ℕ} (hd : 1 ≤ d) {Z : JetTD n (slots n) (d + 2)}
    (hZ : Z ∈ goodOpen n d) :
    ∃ (Q : Matrix (Fin (slots n)) (Fin (slots n)) ℝ) (ψ ψinv : R n → R n)
      (_hψ : SmoothNear ψ 0) (_hψinv : SmoothNear ψinv 0)
      (_hdet_ψ : (jacMat ψ 0).det ≠ 0) (_hdet_ψinv : (jacMat ψinv 0).det ≠ 0)
      (T : JetTD n (slots n) (d + 2) →ₗ[ℝ] JetTD n (slots n) (d + 2)),
      Qᵀ * Q = 1 ∧ ψ 0 = 0 ∧ ψinv 0 = 0 ∧
      (∀ᶠ y in 𝓝 (0 : R n), ψinv (ψ y) = y) ∧
      (∀ᶠ x in 𝓝 (0 : R n), ψ (ψinv x) = x) ∧
      let Z_star : JetTD n (slots n) (d + 2) := jetTDOfSmooth (fun y => Q *ᵥ polyOfJet Z (ψ y))
      IsGraphJet Z_star ∧ (graphHessMat Z_star).det ≠ 0 ∧
      T Z_star ∈ goodOpen n d ∧ LInv (T Z_star) = LInv Z ∧
      ∀ W : JetTD n (slots n) (d + 2),
        Module.finrank ℝ (LinearMap.range (LInv W)) =
        Module.finrank ℝ (LinearMap.range (LInv (T W))) := by
  let Q := gsMatrix (slots n) (frameVecs Z)
  have hli := frameVecs_linearIndependent hZ.1
  obtain ⟨hQQT, hQTQ, hQorth⟩ := gsMatrix_ortho (frameVecs Z) hli
  have hP0 : polyOfJet Z 0 = 0 := polyOfJet_zero_eval Z
  have hd1 (s : Fin (slots n)) (j : Fin n) :
      partD j (fun x => polyOfJet Z x s) 0 = Z (s, ⟨unitMI j, by simp [deg, unitMI]⟩) := by
    have h1 := iterPartD_step ((smoothNear_polyOfJet Z 0).pi_coord s) 0 j
    rw [zero_add, iterPartD_zero] at h1
    rw [← h1, iterPartD_polyOfJet_zero,
      dite_eq_left ⟨fun h => by have := congrFun h j; simp [unitMI] at this, by simp [deg, unitMI]⟩]
  have hd2 (s : Fin (slots n)) (a b : Fin n) :
      partD a (partD b (fun x => polyOfJet Z x s)) 0 =
        Z (s, ⟨unitMI a + unitMI b, by rw [deg_step]; simp [deg, unitMI]⟩) := by
    have h1 := iterPartD_step ((smoothNear_polyOfJet Z 0).pi_coord s) (unitMI a) b
    have h2 := iterPartD_step (((smoothNear_polyOfJet Z 0).pi_coord s).partD b) 0 a
    rw [zero_add, iterPartD_zero] at h2
    rw [← h2, ← h1, iterPartD_polyOfJet_zero,
      dite_eq_left ⟨fun h => by have := congrFun h b; simp [unitMI] at this,
        by rw [deg_step]; simp [deg, unitMI]⟩]
  have hQzero : ∀ r : Fin (slots n), n ≤ r.val → ∀ i : Fin n,
      ∑ s : Fin (slots n), Q r s * partD i (fun x => polyOfJet Z x s) 0 = 0 := by
    intro r hr i
    simp_rw [hd1]
    have hi_lt : (⟨i.val, lt_of_lt_of_le i.isLt (n_le_slots n)⟩ : Fin (slots n)).val < r.val := by
      have := i.isLt; dsimp; omega
    have h := hQorth ⟨i.val, lt_of_lt_of_le i.isLt (n_le_slots n)⟩ r hi_lt
    simpa [Q, dotProduct, frameVecs, i.isLt] using h
  have hB : ∀ i j : Fin n,
      topBlock Z i j =
        ∑ s : Fin (slots n), Q ⟨i.val, lt_of_lt_of_le i.isLt (n_le_slots n)⟩ s *
          partD j (fun x => polyOfJet Z x s) 0 := by
    intro i j; simp_rw [hd1]; rfl
  obtain ⟨ψ, ψinv, hψ, hψinv, hψ0, hψinv0, hleft, hright, _, hdet_ψ, hdet_ψinv, hgraph_ev, hnorm⟩ :=
    graphTransform (n_le_slots n) (smoothNear_polyOfJet Z 0) hP0 Q hQzero (topBlock Z) hB hZ.2.1
  let T : JetTD n (slots n) (d + 2) →ₗ[ℝ] JetTD n (slots n) (d + 2) :=
    { toFun := fun W => jetTDOfSmooth (fun x => Qᵀ *ᵥ polyOfJet W (ψinv x))
      map_add' := fun W₁ W₂ => by
        funext ⟨r, a⟩
        have hsm (W : JetTD n (slots n) (d + 2)) :
            SmoothNear (fun x => (Qᵀ *ᵥ polyOfJet W (ψinv x)) r) 0 :=
          SmoothNear.sum Finset.univ _ fun s _ =>
            (smoothNear_const _ _).mul (((smoothNear_polyOfJet W (ψinv 0)).pi_coord s).comp hψinv)
        have heq : (fun x => (Qᵀ *ᵥ polyOfJet (W₁ + W₂) (ψinv x)) r) =
            fun x => (Qᵀ *ᵥ polyOfJet W₁ (ψinv x)) r + (Qᵀ *ᵥ polyOfJet W₂ (ψinv x)) r := by
          funext x
          have h1 : polyOfJet (W₁ + W₂) (ψinv x) = polyOfJet W₁ (ψinv x) + polyOfJet W₂ (ψinv x) :=
            funext fun s => polyOfJet_add W₁ W₂ (ψinv x) s
          rw [h1, Matrix.mulVec_add]; rfl
        change iterPartD a.val (fun x => (Qᵀ *ᵥ polyOfJet (W₁ + W₂) (ψinv x)) r) 0 = _
        rw [heq, iterPartD_add (hsm W₁) (hsm W₂)]; rfl
      map_smul' := fun c W => by
        funext ⟨r, a⟩
        have hsm : SmoothNear (fun x => (Qᵀ *ᵥ polyOfJet W (ψinv x)) r) 0 :=
          SmoothNear.sum Finset.univ _ fun s _ =>
            (smoothNear_const _ _).mul (((smoothNear_polyOfJet W (ψinv 0)).pi_coord s).comp hψinv)
        have heq : (fun x => (Qᵀ *ᵥ polyOfJet (c • W) (ψinv x)) r) =
            fun x => c * (Qᵀ *ᵥ polyOfJet W (ψinv x)) r := by
          funext x
          have h1 : polyOfJet (c • W) (ψinv x) = c • polyOfJet W (ψinv x) :=
            funext fun s => polyOfJet_smul c W (ψinv x) s
          rw [h1, Matrix.mulVec_smul]; rfl
        change iterPartD a.val (fun x => (Qᵀ *ᵥ polyOfJet (c • W) (ψinv x)) r) 0 = _
        rw [heq, iterPartD_const_mul c hsm]; rfl }
  refine ⟨Q, ψ, ψinv, hψ, hψinv, hdet_ψ, hdet_ψinv, T, hQTQ, hψ0, hψinv0, hleft, hright, ?_, ?_, ?_, ?_, ?_⟩
  · -- `IsGraphJet Z_star`:
    refine ⟨fun i a => ?_, fun r hr j => ?_⟩
    · have hev : (fun y => (Q *ᵥ polyOfJet Z (ψ y)) ⟨i.val, lt_of_lt_of_le i.isLt (n_le_slots n)⟩) =ᶠ[𝓝 0]
          fun y => y i := hgraph_ev.mono fun y hy => hy i
      change iterPartD a.val _ 0 = _
      rw [iterPartD_congr_of_ev hev a.val]
      have hlin : (fun y : R n => y i) = monoFn (unitMI i) := by
        funext y; unfold monoFn
        rw [Finset.prod_eq_single i]
        · simp [unitMI]
        · intro j _ hji; simp [unitMI, hji]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hlin, iterPartD_monoFn_zero]
      by_cases ha : a.val = unitMI i
      · rw [ite_eq_left ha, ite_eq_left ha]
        refine Finset.prod_eq_one fun j _ => ?_
        by_cases hji : j = i
        · subst hji; simp [unitMI]
        · simp [unitMI, hji]
      · rw [ite_eq_right ha, ite_eq_right ha]
    · have hsm_r : SmoothNear (fun y => (Q *ᵥ polyOfJet Z (ψ y)) r) 0 :=
        SmoothNear.sum Finset.univ _ fun s _ =>
          (smoothNear_const (Q r s) 0).mul (((smoothNear_polyOfJet Z (ψ 0)).pi_coord s).comp hψ)
      have h1 := iterPartD_step hsm_r 0 j
      rw [zero_add, iterPartD_zero] at h1
      change iterPartD (unitMI j) (fun y => (Q *ᵥ polyOfJet Z (ψ y)) r) 0 = 0
      rw [h1]
      exact (hnorm r hr).2.1 j
  · -- `(graphHessMat Z_star).det ≠ 0`:
    have heq : graphHessMat (jetTDOfSmooth (k := d + 2) (fun y => Q *ᵥ polyOfJet Z (ψ y))) = transHessMat Z := by
      ext α β
      simp only [graphHessMat, transHessMat, Matrix.of_apply, jetTDOfSmooth]
      congr 1
      have hsm_α : SmoothNear (fun y => (Q *ᵥ polyOfJet Z (ψ y)) (coordOfPair α)) 0 :=
        SmoothNear.sum Finset.univ _ fun s _ =>
          (smoothNear_const (Q (coordOfPair α) s) 0).mul
            (((smoothNear_polyOfJet Z (ψ 0)).pi_coord s).comp hψ)
      have h1 := iterPartD_step hsm_α (unitMI β.val.1) β.val.2
      have h2 := iterPartD_step (hsm_α.partD β.val.2) 0 β.val.1
      rw [zero_add, iterPartD_zero] at h2
      rw [h1, h2, (hnorm (coordOfPair α) (coordOfPair_ge α)).2.2 β.val.1 β.val.2]
      simp_rw [hd2]
      rfl
    rw [heq]; exact hZ.2.2
  · -- `T Z_star ∈ goodOpen n d`:
    exact (goodOpen_congr (jetTDOfSmooth_comp_inv hQTQ hψ hψinv hψ0 hψinv0 hright Z)).mpr hZ
  · -- `LInv (T Z_star) = LInv Z`:
    exact LInv_congr_jet hd (jetTDOfSmooth_comp_inv hQTQ hψ hψinv hψ0 hψinv0 hright Z)
  · -- Rank invariance under `T`:
    intro W
    have hQTQT : Qᵀᵀ * Qᵀ = 1 := by rw [Matrix.transpose_transpose]; exact hQQT
    exact (rank_LInv_cov hd hQTQT hψinv hψ hψinv0 hψ0 hright hleft hdet_ψinv hdet_ψ W).2

/-- **Open-set Cramer identity for `n ≥ 3`**: there exist `k`, `f : Fin k → DensTD n d`,
`π : WInv n d →ₗ[ℝ] (Fin k → ℝ)`, and `Z_max ∈ goodOpen n d` such that the `k × k` minor
`M(Z) = (π (LInv Z (f j)) i)` equals `1` at `Z_max` and recovers every density's value at `0`
on the entire nonempty open set `goodOpen n d`. -/
theorem conf_open_cramer {n : ℕ} (hn : 3 ≤ n) :
    let d := n * (n - 1) + 1
    ∃ (k : ℕ) (f : Fin k → DensTD n d) (π : WInv n d →ₗ[ℝ] (Fin k → ℝ))
      (Z_max : JetTD n (slots n) (d + 2)),
      Z_max ∈ goodOpen n d ∧
      (Matrix.of fun i j => π (LInv Z_max (f j)) i) = 1 ∧
      ∀ Z ∈ goodOpen n d, ∀ (e : DensTD n d) (p : SymSlot n),
        let M : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => π (LInv Z (f j)) i
        M.det ^ 2 * e (p, ⟨0, by simp [deg]⟩) =
          M.det * ∑ i : Fin k, (M.adjugate *ᵥ π (LInv Z e)) i * f i (p, ⟨0, by simp [deg]⟩) := by
  intro d
  have hd : 1 ≤ d := by dsimp only [d]; omega
  -- Maximize `finrank ℝ (range (LInv Z))` over `Z ∈ goodOpen n d` (bounded by `finrank (DensTD n d)`):
  let S : Set ℕ := (fun Z : JetTD n (slots n) (d + 2) =>
    Module.finrank ℝ (LinearMap.range (LInv Z))) '' goodOpen n d
  have hS_ne : S.Nonempty := ⟨_, Z₀ n d, Z₀_mem_goodOpen n d, rfl⟩
  have hS_fin : S.Finite := by
    refine (Set.finite_Iic (Module.finrank ℝ (DensTD n d))).subset ?_
    rintro _ ⟨Z, _, rfl⟩
    exact LinearMap.finrank_range_le (LInv Z)
  obtain ⟨k, hk_mem, hk_max⟩ := hS_fin.exists_maximal hS_ne
  obtain ⟨Z_max, hZ_max_mem, hk_eq⟩ := hk_mem
  dsimp only at hk_eq
  have hmax : ∀ Z ∈ goodOpen n d, Module.finrank ℝ (LinearMap.range (LInv Z)) ≤ k := by
    intro Z hZ
    by_contra hlt
    have hgt : k < Module.finrank ℝ (LinearMap.range (LInv Z)) := not_le.mp hlt
    have hmem : Module.finrank ℝ (LinearMap.range (LInv Z)) ∈ S := ⟨Z, hZ, rfl⟩
    exact hgt.ne (le_antisymm hgt.le (hk_max hmem hgt.le))
  obtain ⟨f, π, hM_max⟩ := select_rank_minor (LInv Z_max)
  subst hk_eq
  let k := Module.finrank ℝ (LinearMap.range (LInv Z_max))
  refine ⟨k, f, π, Z_max, hZ_max_mem, hM_max, ?_⟩
  intro Z hZ e p
  let M : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => π (LInv Z (f j)) i
  by_cases hdet : M.det = 0
  · simp [M, hdet]
  · -- `M` is invertible, so `finrank (range (LInv Z)) = k` and `π` is injective on `range (LInv Z)`:
    have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
    have hsurj_comp : Function.Surjective (π.comp (LInv Z)) := by
      intro y
      let c : Fin k → ℝ := M⁻¹ *ᵥ y
      refine ⟨∑ j : Fin k, c j • f j, ?_⟩
      simp only [LinearMap.comp_apply, map_sum, map_smul]
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : (∑ j : Fin k, c j * π (LInv Z (f j)) i) = (M *ᵥ c) i := by
        simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [h1]
      change (M *ᵥ (M⁻¹ *ᵥ y)) i = y i
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_unit, Matrix.one_mulVec]
    have hk_le : k ≤ Module.finrank ℝ (LinearMap.range (LInv Z)) := by
      have h1 : Module.finrank ℝ (Fin k → ℝ) = k := Module.finrank_fin_fun ℝ
      rw [← h1]
      have htop : LinearMap.range (π.domRestrict (LinearMap.range (LInv Z))) = ⊤ := by
        rw [eq_top_iff]; intro y _
        obtain ⟨u, hu⟩ := hsurj_comp y
        exact ⟨⟨LInv Z u, u, rfl⟩, hu⟩
      have hle := LinearMap.finrank_range_le (π.domRestrict (LinearMap.range (LInv Z)))
      rwa [htop, finrank_top] at hle
    have hrank_Z : Module.finrank ℝ (LinearMap.range (LInv Z)) = k :=
      le_antisymm (hmax Z hZ) hk_le
    have hπ_inj : ∀ w ∈ LinearMap.range (LInv Z), π w = 0 → w = 0 := by
      let πr := π.domRestrict (LinearMap.range (LInv Z))
      have htop : LinearMap.range πr = ⊤ := by
        rw [eq_top_iff]; intro y _
        obtain ⟨u, hu⟩ := hsurj_comp y
        exact ⟨⟨LInv Z u, u, rfl⟩, hu⟩
      have hkn := πr.finrank_range_add_finrank_ker
      rw [htop, finrank_top, Module.finrank_fin_fun, hrank_Z] at hkn
      have hker0 : LinearMap.ker πr = ⊥ :=
        Submodule.finrank_eq_zero.mp (by omega)
      intro w hw hπw
      have hmem : (⟨w, hw⟩ : LinearMap.range (LInv Z)) ∈ LinearMap.ker πr := hπw
      rw [hker0, Submodule.mem_bot] at hmem
      exact congrArg Subtype.val hmem
    -- Construct `e_ker := M.det • e - ∑ i, (M.adjugate *ᵥ π (LInv Z e)) i • f i ∈ ker (LInv Z)`:
    let c : Fin k → ℝ := M.adjugate *ᵥ π (LInv Z e)
    let e_ker : DensTD n d := M.det • e - ∑ j : Fin k, c j • f j
    have he_ker : LInv Z e_ker = 0 := by
      apply hπ_inj (LInv Z e_ker) ⟨e_ker, rfl⟩
      simp only [e_ker, map_sub, map_smul, map_sum]
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.zero_apply]
      have hsum : (∑ j : Fin k, c j * π (LInv Z (f j)) i) = (M *ᵥ c) i := by
        simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hsum]
      change M.det * π (LInv Z e) i - (M *ᵥ (M.adjugate *ᵥ π (LInv Z e))) i = 0
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp [sub_self]
    -- Show `e_ker (p, 0) = 0` by contradiction via `graphTransform_of_goodOpen` + `nonlinear_tangent` + `graph_surjective`:
    have he_ker_zero : e_ker (p, ⟨0, by simp [deg]⟩) = 0 := by
      by_contra hne_p
      have he0 : (fun s : SymSlot n => e_ker (s, ⟨0, by simp [deg]⟩)) ≠ 0 :=
        fun hz => hne_p (congrFun hz p)
      obtain ⟨Q, ψ, ψinv, hψ, hψinv, hdet_ψ, hdet_ψinv, T, hQTQ, hψ0, hψinv0, hleft, hright,
        hZ_star_graph, hZ_star_det, hTZ_mem, hTZ_LInv, hT_rank⟩ := graphTransform_of_goodOpen hd hZ
      let Z_star : JetTD n (slots n) (d + 2) := jetTDOfSmooth (fun y => Q *ᵥ polyOfJet Z (ψ y))
      let e_star : DensTD n d := pullDens ψ hψ hdet_ψ e_ker
      have he_star_ker : LInv Z_star e_star = 0 :=
        (rank_LInv_cov hd hQTQ hψ hψinv hψ0 hψinv0 hleft hright hdet_ψ hdet_ψinv Z).1 e_ker he_ker
      have he_star_ne : (fun s : SymSlot n => e_star (s, ⟨0, by simp [deg]⟩)) ≠ 0 :=
        pullDens_zero_ne hψ hψ0 hdet_ψ he0
      let U_star : Set (JetTD n (slots n) (d + 2)) := T ⁻¹' goodOpen n d
      have hU_open : IsOpen U_star := (isOpen_goodOpen n d).preimage T.continuous_of_finiteDimensional
      have hZ_star_U : Z_star ∈ U_star := hTZ_mem
      have hZ_star_max : ∀ W ∈ U_star,
          Module.finrank ℝ (LinearMap.range (LInv W)) ≤
          Module.finrank ℝ (LinearMap.range (LInv Z_star)) := by
        intro W hW
        rw [hT_rank W, hT_rank Z_star, hTZ_LInv, hrank_Z]
        exact hmax (T W) hW
      -- Apply `nonlinear_tangent` at `Z_star` on `U_star`:
      have htan : ∀ H : JetTD n (slots n) (d + 2),
          deriv (fun t : ℝ => LInv (Z_star + t • H) e_star) 0 ∈ LinearMap.range (LInv Z_star) :=
        fun H => nonlinear_tangent (LInv (n := n) (d := d))
          (fun W H' e' φ => (φ.toContinuousLinearMap.differentiableAt).comp 0 (LInv_diff_line W H' e').2)
          (fun W H' e' => (LInv_diff_line W H' e').2)
          hU_open hZ_star_U hZ_star_max he_star_ker H
      -- Hence `(πGraph n d).comp (LInv Z_star)` is surjective onto `WGraph n d`:
      have hsurj_graph : Function.Surjective ((πGraph n d).comp (LInv Z_star)) := by
        intro w
        obtain ⟨H, ed, hHed⟩ := graph_surjective hn hd hZ_star_graph hZ_star_det e_star he_star_ne w
        obtain ⟨e₁, he₁⟩ := htan H
        refine ⟨e₁ + ed, ?_⟩
        simp only [LinearMap.comp_apply, map_add, he₁]
        exact hHed
      have hle : Module.finrank ℝ (WGraph n d) ≤ Module.finrank ℝ (DensTD n d) := by
        have htop : LinearMap.range ((πGraph n d).comp (LInv Z_star)) = ⊤ :=
          LinearMap.range_eq_top.mpr hsurj_graph
        have h1 := LinearMap.finrank_range_le ((πGraph n d).comp (LInv Z_star))
        rwa [htop, finrank_top] at h1
      exact (not_le_of_gt (finrank_lt_WGraph hn)) hle
    -- Unpack `e_ker (p, 0) = 0`:
    simp only [e_ker, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at he_ker_zero
    have h1 := sub_eq_zero.mp he_ker_zero
    have h2 := congrArg (M.det * ·) h1
    simpa only [sq, mul_assoc, c, M] using h2

-- ============================================================================
-- Section 3: Polynomial Cramer Lift (`n ≥ 3`) & Unified `conf_first_multiplier`
-- ============================================================================

/-- Contract symbolic conformal rows against a linear functional `π : WInv n d →ₗ[ℝ] (Fin k → ℝ)`. -/
def confContract {n d k : ℕ} (π : WInv n d →ₗ[ℝ] (Fin k → ℝ)) (i : Fin k) : Row n (slots n) := by
  classical
  exact ∑ idx : OutIdx n d, (C (π (Pi.single idx 1) i) : RingX n (slots n)) • symRow idx

lemma confContract_mem {n d k : ℕ} (π : WInv n d →ₗ[ℝ] (Fin k → ℝ)) (i : Fin k) :
    confContract π i ∈ confEquations n (slots n) :=
  (confEquations n (slots n)).sum_mem fun idx _ =>
    (confEquations n (slots n)).smul_mem _ (symRow_mem idx)

lemma confContract_bounded {n d k : ℕ} (hd : 1 ≤ d) (π : WInv n d →ₗ[ℝ] (Fin k → ℝ)) (i : Fin k) :
    RowBounded (d + 2) d (confContract π i) :=
  rowBounded_sum Finset.univ _ fun idx _ =>
    rowBounded_smul ((Universal.coeffs n (slots n) (d + 2)).algebraMap_mem _) (symRow_bounded hd idx)

lemma confContract_eval {n d k : ℕ} (hd : 1 ≤ d) (π : WInv n d →ₗ[ℝ] (Fin k → ℝ)) (i : Fin k)
    (Z : JetTD n (slots n) (d + 2)) (u : Slot n → ℝ) :
    atJet (jetOfTD Z) (test (slots n) u (confContract π i)) =
      π (LInv Z (fun sa => u (sa.1, sa.2.val))) i := by
  classical
  let e : DensTD n d := fun sa => u (sa.1, sa.2.val)
  let w : WInv n d := LInv Z e
  have hex : (∑ idx : OutIdx n d, w idx • (Pi.single idx 1 : WInv n d)) = w := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp
    · intro idx _ hidx; simp [Ne.symm hidx]
  have hπ := congrFun (congrArg π hex) i
  rw [← hπ]
  have hu_eq (idx : OutIdx n d) :
      atJet (jetOfTD Z) (test (slots n) u (symRow idx)) = w idx := by
    refine eval_rowBounded_congr (fun _ _ _ _ => rfl) (fun s a ha => ?_) (symRow_bounded hd idx)
    simp [slotOfTD, e, ha]
  have ec (r : ℝ) : atJet (jetOfTD Z) (C r) = r := MvPolynomial.eval_C _
  simp only [confContract, map_sum, map_smul, smul_eq_mul, map_mul, ec, hu_eq,
    Finset.sum_apply, Pi.smul_apply]
  refine Finset.sum_congr rfl fun idx _ => mul_comm _ _

/-- Symbolic `k × k` minor matrix in `RingX n (slots n)`. -/
def confSymbolicMinor {n d k : ℕ} (f : Fin k → DensTD n d)
    (π : WInv n d →ₗ[ℝ] (Fin k → ℝ)) : Matrix (Fin k) (Fin k) (RingX n (slots n)) :=
  Matrix.of fun i j => test (slots n) (slotOfTD (f j)) (confContract π i)

lemma confSymbolicMinor_mem {n d k : ℕ} (hd : 1 ≤ d) (f : Fin k → DensTD n d)
    (π : WInv n d →ₗ[ℝ] (Fin k → ℝ)) (i j : Fin k) :
    confSymbolicMinor f π i j ∈ coeffs n (slots n) (d + 2) := by
  have hb := confContract_bounded hd π i
  change test (slots n) (slotOfTD (f j)) (confContract π i) ∈ coeffs n (slots n) (d + 2)
  rw [test, Finsupp.linearCombination_apply]
  refine (coeffs n (slots n) (d + 2)).sum_mem fun t _ => ?_
  dsimp only
  rw [smul_eq_mul]
  exact mul_mem (hb.1 t) ((coeffs n (slots n) (d + 2)).algebraMap_mem _)

lemma confSymbolicMinor_det_mem {n d k : ℕ} (hd : 1 ≤ d) (f : Fin k → DensTD n d)
    (π : WInv n d →ₗ[ℝ] (Fin k → ℝ)) :
    (confSymbolicMinor f π).det ∈ coeffs n (slots n) (d + 2) :=
  determinant_mem (coeffs n (slots n) (d + 2)).toSubring _ (confSymbolicMinor_mem hd f π)

lemma confSymbolicMinor_eval {n d k : ℕ} (hd : 1 ≤ d) (f : Fin k → DensTD n d)
    (π : WInv n d →ₗ[ℝ] (Fin k → ℝ)) (Z : JetTD n (slots n) (d + 2)) :
    (atJet (jetOfTD Z)).mapMatrix (confSymbolicMinor f π) =
      Matrix.of fun i j => π (LInv Z (f j)) i := by
  ext i j
  change atJet (jetOfTD Z) (test (slots n) (slotOfTD (f j)) (confContract π i)) = _
  rw [confContract_eval hd π i Z (slotOfTD (f j))]
  have heq : (fun sa : SymSlot n × TD n d => slotOfTD (f j) (sa.1, sa.2.val)) = f j := by
    funext ⟨s, a⟩; simp [slotOfTD, a.property]
  rw [heq]
  rfl

/-- Adjugate row combination lifting Cramer's rule into `confEquations n (slots n)`. -/
def confSolveRow {n d k : ℕ} (f : Fin k → DensTD n d)
    (π : WInv n d →ₗ[ℝ] (Fin k → ℝ)) (i : Fin k) : Row n (slots n) :=
  ∑ j : Fin k, (confSymbolicMinor f π).adjugate i j • confContract π j

lemma confSolveRow_eval {n d k : ℕ} (hd : 1 ≤ d) (f : Fin k → DensTD n d)
    (π : WInv n d →ₗ[ℝ] (Fin k → ℝ)) (i : Fin k)
    (Z : JetTD n (slots n) (d + 2)) (u : Slot n → ℝ) :
    let M : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun a b => π (LInv Z (f b)) a
    atJet (jetOfTD Z) (test (slots n) u (confSolveRow f π i)) =
      (M.adjugate *ᵥ π (LInv Z (fun sa => u (sa.1, sa.2.val)))) i := by
  dsimp only
  rw [← confSymbolicMinor_eval hd f π Z, ← RingHom.map_adjugate]
  simp only [confSolveRow, map_sum, map_smul, smul_eq_mul, map_mul, confContract_eval hd,
    Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply]

/-- Lifted multiplier row in `confEquations n (slots n)`. -/
def confLiftRow {n d k : ℕ} (f : Fin k → DensTD n d)
    (π : WInv n d →ₗ[ℝ] (Fin k → ℝ)) (p : SymSlot n) : Row n (slots n) :=
  (confSymbolicMinor f π).det •
    ∑ i : Fin k, (C (f i (p, ⟨0, by simp [deg]⟩)) : RingX n (slots n)) • confSolveRow f π i

lemma confLiftRow_mem {n d k : ℕ} (f : Fin k → DensTD n d)
    (π : WInv n d →ₗ[ℝ] (Fin k → ℝ)) (p : SymSlot n) :
    confLiftRow f π p ∈ confEquations n (slots n) :=
  (confEquations n (slots n)).smul_mem _ ((confEquations n (slots n)).sum_mem fun _i _ =>
    (confEquations n (slots n)).smul_mem _ ((confEquations n (slots n)).sum_mem fun j _ =>
      (confEquations n (slots n)).smul_mem _ (confContract_mem π j)))

lemma confLiftRow_coeff_mem {n d k : ℕ} (hd : 1 ≤ d) (f : Fin k → DensTD n d)
    (π : WInv n d →ₗ[ℝ] (Fin k → ℝ)) (p : SymSlot n) (t : Slot n) :
    confLiftRow f π p t ∈ coeffs n (slots n) (d + 2) := by
  have hadj_mem (i j : Fin k) : (confSymbolicMinor f π).adjugate i j ∈ coeffs n (slots n) (d + 2) := by
    rw [Matrix.adjugate_apply]
    apply determinant_mem (coeffs n (slots n) (d + 2)).toSubring
    intro r c
    by_cases h : r = j
    · subst h
      simp only [Matrix.updateRow_self, Pi.single_apply]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · simp only [Matrix.updateRow_ne h]
      exact confSymbolicMinor_mem hd f π r c
  have hct_mem (j : Fin k) : confContract π j t ∈ coeffs n (slots n) (d + 2) :=
    (confContract_bounded hd π j).1 t
  have hsum_mem : ∀ {ι : Type} (s : Finset ι) (g : ι → Row n (slots n)),
      (∀ a ∈ s, g a t ∈ coeffs n (slots n) (d + 2)) →
      (∑ a ∈ s, g a) t ∈ coeffs n (slots n) (d + 2) := by
    intro ι s g hg
    classical
    induction s using Finset.induction_on with
    | empty => simp [zero_mem]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, add_apply]
      exact add_mem (hg a (Finset.mem_insert_self a s))
        (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))
  rw [confLiftRow, smul_apply, smul_eq_mul]
  refine mul_mem (confSymbolicMinor_det_mem hd f π) (hsum_mem Finset.univ _ fun i _ => ?_)
  rw [smul_apply, smul_eq_mul]
  refine mul_mem ((coeffs n (slots n) (d + 2)).algebraMap_mem _)
    (hsum_mem Finset.univ _ fun j _ => ?_)
  rw [smul_apply, smul_eq_mul]
  exact mul_mem (hadj_mem i j) (hct_mem j)

/-- If `P ∈ coeffs n q k` vanishes at `jetOfTD Z` for every `Z` in a nonempty open set
`U ⊆ JetTD n q k`, then `P = 0` in `RingX n q`. -/
lemma poly_eq_zero_of_open_jetTD {n q k : ℕ} {U : Set (JetTD n q k)}
    (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    {P : RingX n q} (hP_mem : P ∈ coeffs n q k)
    (hP_zero : ∀ Z ∈ U, atJet (jetOfTD Z) P = 0) : P = 0 := by
  let ι := Fin q × TD n k
  let proj : RingX n q →ₐ[ℝ] MvPolynomial ι ℝ :=
    MvPolynomial.aeval fun x : Index n q =>
      if h : deg x.2 ≤ k then MvPolynomial.X (x.1, ⟨x.2, h⟩) else 0
  let emb : MvPolynomial ι ℝ →ₐ[ℝ] RingX n q :=
    MvPolynomial.aeval fun x : ι => MvPolynomial.X (x.1, x.2.val)
  have heval (Z : JetTD n q k) (f : RingX n q) :
      MvPolynomial.eval Z (proj f) = atJet (jetOfTD Z) f := by
    induction f using MvPolynomial.induction_on with
    | C r => simp [proj, atJet]
    | add f₁ f₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | mul_X f₁ x ih =>
      simp only [map_mul, ih, proj, MvPolynomial.aeval_X, atJet, MvPolynomial.eval_X, jetOfTD]
      split_ifs <;> simp
  have hemb_proj : ∀ Q ∈ coeffs n q k, emb (proj Q) = Q := by
    intro Q hQ
    unfold Universal.coeffs at hQ
    induction hQ using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨x, ⟨_, hdeg⟩, rfl⟩ := hz
      simp [proj, emb, hdeg]
    | algebraMap r => simp [proj, emb]
    | add f₁ f₂ _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | mul f₁ f₂ _ _ ih₁ ih₂ => simp [map_mul, ih₁, ih₂]
  have hproj_zero : proj P = 0 :=
    mvPoly_eq_zero_of_open hU_open hU_ne (proj P) fun Z hZ => (heval Z P).trans (hP_zero Z hZ)
  rw [← hemb_proj P hP_mem, hproj_zero, map_zero]

/-- **Conformal seed multiplier for all `n ≥ 3, q = s_n`** at total degree `n * (n - 1) + 3`. -/
theorem conf_seed_ge_three {n : ℕ} (hn : 3 ≤ n) :
    ∃ f ∈ coeffs n (slots n) (n * (n - 1) + 3), f ∈ confIdeal n (slots n) ∧ f ≠ 0 := by
  let d := n * (n - 1) + 1
  have hd : 1 ≤ d := by dsimp only [d]; omega
  obtain ⟨k, f, π, Z_max, hZ_max_mem, hM_max, hcramer⟩ := conf_open_cramer hn
  refine ⟨(confSymbolicMinor f π).det ^ 2, ?_, ?_, ?_⟩
  · change (confSymbolicMinor f π).det ^ 2 ∈ coeffs n (slots n) (d + 2)
    exact pow_mem (confSymbolicMinor_det_mem hd f π) 2
  · intro p
    have heq : (confSymbolicMinor f π).det ^ 2 • valueRow (slots n) p = confLiftRow f π p := by
      apply Finsupp.ext
      intro t
      apply sub_eq_zero.mp
      let P : RingX n (slots n) :=
        ((confSymbolicMinor f π).det ^ 2 • valueRow (slots n) p) t - confLiftRow f π p t
      have hP_mem : P ∈ coeffs n (slots n) (d + 2) := by
        refine sub_mem ?_ (confLiftRow_coeff_mem hd f π p t)
        simp only [valueRow, Finsupp.smul_single, Finsupp.single_apply, smul_eq_mul, mul_one]
        split_ifs
        · exact pow_mem (confSymbolicMinor_det_mem hd f π) 2
        · exact zero_mem _
      refine poly_eq_zero_of_open_jetTD (isOpen_goodOpen n d) ⟨Z₀ n d, Z₀_mem_goodOpen n d⟩ hP_mem ?_
      intro Z hZ
      have htest_single (w : Row n (slots n)) :
          test (slots n) (Pi.single t (1 : ℝ)) w = w t := by
        rw [test, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_eq_single t]
        · simp
        · intro s _ hst; simp [hst]
        · intro ht; rw [Finsupp.notMem_support_iff.mp ht, zero_smul]
      have hP_eval : atJet (jetOfTD Z) P =
          atJet (jetOfTD Z) (test (slots n) (Pi.single t 1)
            ((confSymbolicMinor f π).det ^ 2 • valueRow (slots n) p)) -
          atJet (jetOfTD Z) (test (slots n) (Pi.single t 1) (confLiftRow f π p)) := by
        simp only [P, map_sub, htest_single]
      rw [hP_eval]
      let e : DensTD n d := fun sa => (Pi.single t (1 : ℝ) : Slot n → ℝ) (sa.1, sa.2.val)
      have h1 := hcramer Z hZ e p
      have hLHS : atJet (jetOfTD Z) (test (slots n) (Pi.single t 1)
            ((confSymbolicMinor f π).det ^ 2 • valueRow (slots n) p)) =
          (Matrix.of fun i j => π (LInv Z (f j)) i).det ^ 2 * e (p, ⟨0, by simp [deg]⟩) := by
        have ec (r : ℝ) : atJet (jetOfTD Z) (C r) = r := MvPolynomial.eval_C _
        rw [map_smul, smul_eq_mul, map_mul, map_pow, RingHom.map_det, confSymbolicMinor_eval hd,
          valueRow, test_single, one_mul, ec]
      have hRHS : atJet (jetOfTD Z) (test (slots n) (Pi.single t 1) (confLiftRow f π p)) =
          (Matrix.of fun i j => π (LInv Z (f j)) i).det *
            ∑ i : Fin k, ((Matrix.of fun a b => π (LInv Z (f b)) a).adjugate *ᵥ π (LInv Z e)) i *
              f i (p, ⟨0, by simp [deg]⟩) := by
        have ec (r : ℝ) : atJet (jetOfTD Z) (C r) = r := MvPolynomial.eval_C _
        simp only [confLiftRow, map_smul, map_sum, smul_eq_mul, map_mul, RingHom.map_det,
          confSymbolicMinor_eval hd, ec, confSolveRow_eval hd]
        congr 1
        refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hLHS, hRHS, h1, sub_self]
    rw [heq]
    exact confLiftRow_mem f π p
  · intro hz
    have h1 := congrArg (atJet (jetOfTD Z_max)) hz
    rw [map_pow, RingHom.map_det, confSymbolicMinor_eval hd, hM_max, Matrix.det_one,
      one_pow, map_zero] at h1
    exact one_ne_zero h1

/-- Starting order for the conformal multiplier ideal at `q = s_n` (`n ≥ 2`). -/
def confStart (n : ℕ) : ℕ :=
  if n = 2 then 4 else n * (n - 1) + 3

lemma confStart_ge_four {n : ℕ} (hn : 2 ≤ n) : 4 ≤ confStart n := by
  unfold confStart
  split_ifs with h2
  · omega
  · have h3 : 3 ≤ n := by omega
    have hmul : 3 * 2 ≤ n * (n - 1) := Nat.mul_le_mul h3 (by omega)
    omega

/-- **Unified Conformal Seed Multiplier (`n ≥ 2, q = s_n`)**:
for every `n ≥ 2`, there is a nonzero polynomial `f ∈ coeffs n (slots n) (confStart n)`
belonging to the conformal multiplier ideal `confIdeal n (slots n)`. -/
theorem conf_first_multiplier {n : ℕ} (hn : 2 ≤ n) :
    ∃ f ∈ coeffs n (slots n) (confStart n), f ∈ confIdeal n (slots n) ∧ f ≠ 0 := by
  by_cases h2 : n = 2
  · subst h2
    change ∃ f ∈ coeffs 2 3 4, f ∈ confIdeal 2 3 ∧ f ≠ 0
    exact conf_seed_two
  · have h3 : 3 ≤ n := by omega
    simpa [confStart, h2] using conf_seed_ge_three h3

end Gromov.LocalDecomp.ConfSeed
end
