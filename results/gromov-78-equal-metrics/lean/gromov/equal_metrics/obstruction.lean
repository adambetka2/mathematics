module

public import gromov.equal_metrics.statement
public import gromov.lorentz.pseudo77
public import gromov.lorentz.rigidity_sig
public import gromov.sharp
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
Sharp obstructions, rigidity disproofs, and the explicit `(2, 3)` sharpness witness for Objective 3:
1. `isotropic_infinitesimal_obstruction`: for `qp + qm ≤ s_n + n`, no smooth isotropic immersion
   `F : O ⊆ ℝ^n → ℝ^{qp, qm}` admits a prolonged differential right inverse (tangential gauge
   reduction drops `q` unknowns to `q - n ≤ s_n`, contradicting `strict_threshold`).
2. `isotropic_invertible_witness_23`: at `(n, q) = (2, 3)` (`2q = 6 = s_2 + 2 + 1`), an explicit
   polynomial equal-metric pair `f₁ = u + v, f₂ = u - v : ℝ² → ℝ³` with a closed-form smooth
   differential right inverse on `O = {(x, y) | 0 < x ∧ 0 < y ∧ 2y < x²}`.
3. `equal_metric_immersion_obstruction_at_n`: at `q = n` on any connected smooth `n`-manifold,
   equal-metric pairs forming a joint immersion are globally congruent (`f₂ = O f₁ + c`), so
   equal-metric immersions are not `C⁰`-dense.
4. `compact_rigidity_test_below_sn`: Cartan rigidity for generic `f₁` at `q < s_n`.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold Matrix
open Filter Topology Set Metric Matrix Gromov Gromov.Targets Gromov.Lorentz Gromov.Rigidity
  Gromov.Jets Gromov.Jets.RealChart

namespace Gromov.EqualMetrics

/-! ### 1. Sharp obstruction for isotropic immersions at `qp + qm ≤ s_n + n` -/

section IsotropicObstruction

/-- Smooth 1D product bump on `Space n = Fin n → ℝ`, equal to `1` near `x₀` and supported
inside `Metric.ball x₀ r`. -/
private lemma exists_space_bump {n : ℕ} {O : Set (Space n)} (hO : IsOpen O) {x₀ : Space n}
    (hx₀ : x₀ ∈ O) :
    ∃ χ : Space n → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ᶠ y in 𝓝 x₀, χ y = 1) ∧
      ∃ r > 0, Metric.closedBall x₀ r ⊆ O ∧ ∀ y, y ∉ Metric.closedBall x₀ r → χ y = 0 := by
  obtain ⟨R, hRpos, hRball⟩ := Metric.isOpen_iff.mp hO x₀ hx₀
  let r : ℝ := R / 2
  have hrpos : 0 < r := by positivity
  let b : ContDiffBump (0 : ℝ) := ⟨r / 2, r, by positivity, by linarith⟩
  let χ : Space n → ℝ := fun y => ∏ i : Fin n, b (y i - x₀ i)
  refine ⟨χ, ?_, ?_, r, hrpos, ?_, ?_⟩
  · have hprod_sm : ∀ (s : Finset (Fin n)),
        ContDiff ℝ ∞ (fun y : Space n => ∏ i ∈ s, b (y i - x₀ i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using contDiff_const
      | @insert a s has ih =>
        have hfn : (fun y : Space n => ∏ i ∈ insert a s, b (y i - x₀ i)) =
            fun y => b (y a - x₀ a) * ∏ i ∈ s, b (y i - x₀ i) := by
          funext y; exact Finset.prod_insert has
        rw [hfn]
        exact (b.contDiff.comp ((contDiff_apply ℝ _ a).sub contDiff_const)).mul ih
    exact hprod_sm Finset.univ
  · have hmem : Metric.ball x₀ (r / 2) ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ (by positivity)
    filter_upwards [hmem] with y hy
    refine Finset.prod_eq_one fun i _ => ?_
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    have hi : ‖y i - x₀ i‖ ≤ ‖y - x₀‖ := norm_le_pi_norm (y - x₀) i
    rw [Real.norm_eq_abs] at hi
    have hlt : ‖y - x₀‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    exact hi.trans hlt.le
  · intro y hy
    apply hRball
    rw [Metric.mem_ball]
    rw [Metric.mem_closedBall] at hy
    dsimp only [r] at hy
    linarith
  · intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hy
    by_cases hn : n = 0
    · subst hn
      have : ‖y - x₀‖ = 0 := by simp [Subsingleton.elim y x₀]
      linarith
    · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne (fun j : Fin n => ‖(y - x₀) j‖₊)
      have hnorm : ‖y - x₀‖ = |y i - x₀ i| := by
        rw [Pi.norm_def]
        have hsup : Finset.univ.sup (fun j : Fin n => ‖(y - x₀) j‖₊) =
            Finset.univ.sup' hne (fun j : Fin n => ‖(y - x₀) j‖₊) := by
          rw [Finset.sup'_eq_sup]
        rw [hsup, hi]
        simp [Real.norm_eq_abs]
      have hbi : b (y i - x₀ i) = 0 := by
        apply b.zero_of_le_dist
        rw [dist_zero_right, Real.norm_eq_abs, ← hnorm]
        exact hy.le
      exact Finset.prod_eq_zero (Finset.mem_univ i) hbi

/-- Restriction of a `Prolonged` operator on open `O` to an open subset `O' ⊆ O`. -/
private lemma prolonged_restrict {n : ℕ} {S T : Type} {O O' : Set (Space n)}
    (hO : IsOpen O) (hO' : IsOpen O') (hsub : O' ⊆ O) (p : O) (p' : O')
    {A : Op n O S T ℝ} (hA : Prolonged (calculus p) A) :
    Prolonged (calculus p') (fun x : O' => A ⟨x.val, hsub x.property⟩) := by
  let A' : Op n O' S T ℝ := fun x => A ⟨x.val, hsub x.property⟩
  obtain ⟨m, hm⟩ := hA.finite
  -- Helper: extend any regular jet z on O' locally around x₀ ∈ O' to all of O
  have hloc_ext : ∀ (z : O' → Jet n S ℝ), Regular (calculus p') z → ∀ x₀ : O',
      ∃ z_ext : O → Jet n S ℝ, Regular (calculus p) z_ext ∧
        ∃ (V : Set (Space n)) (hVO' : V ⊆ O'), IsOpen V ∧ x₀.val ∈ V ∧
          ∀ y (hy : y ∈ V), z_ext ⟨y, hsub (hVO' hy)⟩ = z ⟨y, hVO' hy⟩ := by
    intro z hz x₀
    obtain ⟨χ, hχsm, hχ1, r, hrpos, hrsub, hχ0⟩ := exists_space_bump hO' x₀.property
    obtain ⟨V', hV'sub, hV'open, hx₀V'⟩ := _root_.mem_nhds_iff.mp hχ1
    let V := V' ∩ O'
    have hVopen : IsOpen V := hV'open.inter hO'
    have hx₀V : x₀.val ∈ V := ⟨hx₀V', x₀.property⟩
    let z_ext : O → Jet n S ℝ := fun y s a =>
      open Classical in if hy : y.val ∈ O' then χ y.val * z ⟨y.val, hy⟩ s a else 0
    have hz_ext_reg : Regular (calculus p) z_ext := by
      intro s a x
      by_cases hx : x.val ∈ Metric.closedBall x₀.val r
      · have hx' : x.val ∈ O' := hrsub hx
        have hsm_z : ContDiffAt ℝ ∞ (fun w => z (retract p' w) s a) x.val := hz s a ⟨x.val, hx'⟩
        have hprod : ContDiffAt ℝ ∞ (fun w => χ w * z (retract p' w) s a) x.val :=
          (hχsm.contDiffAt).mul hsm_z
        refine hprod.congr_of_eventuallyEq ?_
        filter_upwards [hO'.eventually_mem hx'] with w hw
        have hwO : w ∈ O := hsub hw
        have hrp : retract p w = ⟨w, hwO⟩ := by simp [retract, hwO]
        have hrp' : retract p' w = ⟨w, hw⟩ := by simp [retract, hw]
        simp [z_ext, hrp, hrp', hw]
      · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.eventually_mem hx,
          hO.eventually_mem x.property] with w hw1 hwO
        have hrp : retract p w = ⟨w, hwO⟩ := by simp [retract, hwO]
        simp only [z_ext, hrp]
        split_ifs
        · rw [hχ0 w hw1, zero_mul]
        · rfl
    refine ⟨z_ext, hz_ext_reg, V, inter_subset_right, hVopen, hx₀V, fun y hy => ?_⟩
    funext s a
    have hyO' : y ∈ O' := hy.2
    have hχy : χ y = 1 := hV'sub hy.1
    simp [z_ext, hyO', hχy]
  refine ⟨⟨m, fun x z t a h => hm ⟨x.val, hsub x.property⟩ z t a h⟩, ?_, ?_⟩
  · intro z hz t a x₀
    obtain ⟨z_ext, hz_ext, V, hVO', hVopen, hx₀V, hagree⟩ := hloc_ext z hz x₀
    have hsm := hA.regular z_ext hz_ext t a ⟨x₀.val, hsub x₀.property⟩
    refine hsm.congr_of_eventuallyEq ?_
    filter_upwards [hVopen.eventually_mem hx₀V] with w hw
    have hwO' : w ∈ O' := hVO' hw
    have hwO : w ∈ O := hsub hwO'
    have hrp : retract p w = ⟨w, hwO⟩ := by simp [retract, hwO]
    have hrp' : retract p' w = ⟨w, hwO'⟩ := by simp [retract, hwO']
    simp only [hrp, hrp']
    have heq := hagree w hw
    exact congrFun (congrFun (congrArg (A ⟨w, hwO⟩) heq.symm) t) a
  · intro i z hz
    funext x₀ t a
    obtain ⟨z_ext, hz_ext, V, hVO', hVopen, hx₀V, hagree⟩ := hloc_ext z hz x₀
    have hcomm := congrFun (congrFun (congrFun (hA.commute i z_ext hz_ext)
      ⟨x₀.val, hsub x₀.property⟩) t) a
    have hpd_lhs : partialD p' i (fun y => A' y (z y) t a) x₀ =
        partialD p i (fun y => A y (z_ext y) t a) ⟨x₀.val, hsub x₀.property⟩ := by
      unfold partialD
      congr 1
      apply Filter.EventuallyEq.fderiv_eq
      filter_upwards [hVopen.eventually_mem hx₀V] with w hw
      have hwO' : w ∈ O' := hVO' hw
      have hwO : w ∈ O := hsub hwO'
      have hrp : retract p w = ⟨w, hwO⟩ := by simp [retract, hwO]
      have hrp' : retract p' w = ⟨w, hwO'⟩ := by simp [retract, hwO']
      simp only [A', hrp, hrp']
      exact congrFun (congrFun (congrArg (A ⟨w, hwO⟩) (hagree w hw).symm) t) a
    have hsp_arg : spencer (calculus p') i z x₀ =
        spencer (calculus p) i z_ext ⟨x₀.val, hsub x₀.property⟩ := by
      funext s b
      change partialD p' i (fun y => z y s b) x₀ - z x₀ s (b + unitMI i) =
        partialD p i (fun y => z_ext y s b) ⟨x₀.val, hsub x₀.property⟩ -
        z_ext ⟨x₀.val, hsub x₀.property⟩ s (b + unitMI i)
      have hz0 : z_ext ⟨x₀.val, hsub x₀.property⟩ = z x₀ := hagree x₀.val hx₀V
      have hpd_z : partialD p' i (fun y => z y s b) x₀ =
          partialD p i (fun y => z_ext y s b) ⟨x₀.val, hsub x₀.property⟩ := by
        unfold partialD
        congr 1
        apply Filter.EventuallyEq.fderiv_eq
        filter_upwards [hVopen.eventually_mem hx₀V] with w hw
        have hwO' : w ∈ O' := hVO' hw
        have hwO : w ∈ O := hsub hwO'
        have hrp : retract p w = ⟨w, hwO⟩ := by simp [retract, hwO]
        have hrp' : retract p' w = ⟨w, hwO'⟩ := by simp [retract, hwO']
        simp only [hrp, hrp']
        exact congrFun (congrFun (hagree w hw).symm s) b
      rw [hpd_z, hz0]
    have hval_eq : A' x₀ (z x₀) t (a + unitMI i) =
        A ⟨x₀.val, hsub x₀.property⟩ (z_ext ⟨x₀.val, hsub x₀.property⟩) t (a + unitMI i) := by
      simp only [A', hagree x₀.val hx₀V]
    change partialD p' i (fun y => A' y (z y) t a) x₀ - A' x₀ (z x₀) t (a + unitMI i) =
      A' x₀ (spencer (calculus p') i z x₀) t a
    rw [hpd_lhs, hval_eq, hsp_arg]
    exact hcomm

/-- Extract an invertible `n × n` row submatrix from an injective `q × n` linear map. -/
private lemma exists_invertible_row_block {n q : ℕ} (A : Matrix (Fin q) (Fin n) ℝ)
    (hinj : Function.Injective A.mulVec) :
    ∃ eI : Fin n ↪ Fin q, (A.submatrix eI id).det ≠ 0 := by
  classical
  -- First show the rows `fun r : Fin q => A r` span all of `Fin n → ℝ`.
  have hspan : Submodule.span ℝ (Set.range (fun r : Fin q => A r)) = ⊤ := by
    by_contra hne
    let W := Submodule.span ℝ (Set.range (fun r : Fin q => A r))
    -- Pick a nonzero vector orthogonal to W (via complement or dual)
    obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
    have hW'ne : W' ≠ ⊥ := by
      intro hbot
      apply hne
      have := hcompl.sup_eq_top
      rwa [hbot, sup_bot_eq] at this
    obtain ⟨v, hvW', hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW'ne
    -- Use the finite-dimensional inner product on `Fin n → ℝ` via `WithLp 2` or linear functional vanishing on W!
    -- Even simpler: linear functional φ : (Fin n → ℝ) →ₗ[ℝ] ℝ vanishing on W with φ v = 1!
    let projW' : (Fin n → ℝ) →ₗ[ℝ] W' :=
      (LinearMap.snd ℝ W W').comp (Submodule.prodEquivOfIsCompl W W' hcompl).symm.toLinearMap
    -- Pick a coordinate functional on W' nonzero at v
    have hcoord : ∃ φ : W' →ₗ[ℝ] ℝ, φ ⟨v, hvW'⟩ ≠ 0 := by
      have hv_ne : (⟨v, hvW'⟩ : W') ≠ 0 := fun h => hvne (congrArg Subtype.val h)
      obtain ⟨j, hj⟩ : ∃ j : Fin n, v j ≠ 0 := by
        by_contra hall; push Not at hall; exact hvne (funext hall)
      exact ⟨(LinearMap.proj j).comp W'.subtype, hj⟩
    obtain ⟨φ, hφ⟩ := hcoord
    let ψ : (Fin n → ℝ) →ₗ[ℝ] ℝ := φ.comp projW'
    let w : Fin n → ℝ := fun j => ψ (Pi.single j 1)
    have hψ_eq : ∀ u : Fin n → ℝ, ψ u = ∑ j, u j * w j := by
      intro u
      conv_lhs => rw [← Finset.univ_sum_single u]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hs : Pi.single j (u j) = u j • Pi.single j (1 : ℝ) := by
        ext k; by_cases hk : k = j <;> simp [hk]
      rw [hs, map_smul, smul_eq_mul]
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hφ
      have hv1 : ψ v = 0 := by rw [hψ_eq, hw0]; simp
      have hv2 : ψ v = φ ⟨v, hvW'⟩ := by
        change φ ((Submodule.prodEquivOfIsCompl W W' hcompl).symm (⟨v, hvW'⟩ : W')).2 = _
        rw [Submodule.prodEquivOfIsCompl_symm_apply_right W W' hcompl ⟨v, hvW'⟩]
      exact hv2.symm.trans hv1
    have hAw : A.mulVec w = 0 := by
      funext r
      change ∑ j, A r j * w j = 0
      rw [← hψ_eq (A r)]
      have hrW : A r ∈ W := Submodule.subset_span ⟨r, rfl⟩
      change φ ((Submodule.prodEquivOfIsCompl W W' hcompl).symm (⟨A r, hrW⟩ : W)).2 = 0
      rw [Submodule.prodEquivOfIsCompl_symm_apply_left W W' hcompl ⟨A r, hrW⟩]
      exact map_zero φ
    exact hw_ne (hinj (hAw.trans (Matrix.mulVec_zero A).symm))
  -- Extract a basis of `Fin n → ℝ` from the spanning set `Set.range (fun r : Fin q => A r)`.
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℝ (Set.range (fun r : Fin q => A r))
  rw [hspan] at hs_span
  have hs_range : Submodule.span ℝ (Set.range (Subtype.val : s → Fin n → ℝ)) = ⊤ := by
    rwa [Subtype.range_coe_subtype]
  let b : Module.Basis s ℝ (Fin n → ℝ) := Module.Basis.mk hs_li (le_of_eq hs_range.symm)
  let : Fintype s := Set.Finite.fintype (Set.finite_range _ |>.subset hs_sub)
  have hcard : Fintype.card s = n := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun] at h1
    exact h1.symm
  let eqv : Fin n ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  have hpick : ∀ x : s, ∃ r : Fin q, A r = x.val := fun x => hs_sub x.property
  choose rowOf hrowOf using hpick
  have hinj_eI : Function.Injective (fun i : Fin n => rowOf (eqv i)) := by
    intro i j hij
    dsimp only at hij
    apply eqv.injective
    apply Subtype.ext
    rw [← hrowOf (eqv i), ← hrowOf (eqv j), hij]
  let eI : Fin n ↪ Fin q := ⟨fun i => rowOf (eqv i), hinj_eI⟩
  refine ⟨eI, ?_⟩
  have hli_rows : LinearIndependent ℝ (fun i : Fin n => (A.submatrix eI id) i) := by
    have hfun : (fun i : Fin n => (A.submatrix eI id) i) = fun i => (eqv i).val := by
      funext i j
      change A (rowOf (eqv i)) j = (eqv i).val j
      rw [hrowOf]
    rw [hfun]
    exact hs_li.comp eqv eqv.injective
  intro hdet0
  have hdetT : (A.submatrix eI id)ᵀ.det = 0 := by rwa [Matrix.det_transpose]
  obtain ⟨u, hune, hu0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  have hsum0 : ∑ i : Fin n, u i • (A.submatrix eI id) i = 0 := by
    funext j
    have hj := congrFun hu0 j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hj
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    simpa [mul_comm] using hj
  have hall0 := Fintype.linearIndependent_iff.mp hli_rows u hsum0
  exact hune (funext hall0)

/-- Helper: finite sum of `Formula`s over `Fin m`. -/
private def formulaSumFin {n m : ℕ} {U S : Type} {C : Calculus n U ℝ}
    (f : Fin m → Formula C S) : Formula C S :=
  (List.finRange m).foldr (fun a acc => .add (f a) acc) .zero

private lemma formulaSumFin_value {n m : ℕ} {U S : Type} {C : Calculus n U ℝ}
    (f : Fin m → Formula C S) (x : U) (z : Jet n S ℝ) :
    (formulaSumFin f).value x z = ∑ a : Fin m, (f a).value x z := by
  have hfold : ∀ (l : List (Fin m)),
      (l.foldr (fun a acc => Formula.add (f a) acc) Formula.zero).value x z =
        (l.map fun a => (f a).value x z).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih => simp [Formula.value, ih]
  unfold formulaSumFin
  rw [hfold]
  exact (Fin.sum_univ_def (fun a => (f a).value x z)).symm

/-- Helper: `partialD p j (fun y => F y.val r) x` equals `fderiv ℝ F x.val (basisVector j) r`. -/
private lemma partialD_eq_fderiv {n q : ℕ} {O : Set (Space n)} (hO : IsOpen O) (p : O)
    {F : Space n → R q} (hF : ContDiffOn ℝ ∞ F O) (x : O) (j : Fin n) (r : Fin q) :
    partialD p j (fun y : O => F y.val r) x = fderiv ℝ F x.val (basisVector j) r := by
  have heq : (fun w : Space n => F (retract p w).val r) =ᶠ[𝓝 x.val] (fun w => F w r) := by
    filter_upwards [hO.eventually_mem x.property] with w hw
    simp [retract, hw]
  unfold partialD
  rw [heq.fderiv_eq]
  have hFc : ContDiffAt ℝ ∞ F x.val := (hF x.val x.property).contDiffAt (hO.mem_nhds x.property)
  have hpi := fderiv_pi (φ := fun (s : Fin q) (w : Space n) => F w s)
    (fun s => ((contDiffAt_pi.mp hFc) s).differentiableAt (by simp))
  have h1 := congrFun (congrArg (fun L => L (Pi.single j (1 : ℝ))) hpi) r
  have hb : basisVector j = Pi.single j (1 : ℝ) := by
    funext k; by_cases hk : k = j <;> simp [basisVector, hk]
  rw [hb]
  simpa [ContinuousLinearMap.pi_apply] using h1.symm

/-- Main Objective 3, Part 1: Sharp obstruction for isotropic immersions at `qp + qm ≤ s_n + n`. -/
theorem isotropic_infinitesimal_obstruction : IsotropicInfinitesimalObstruction := by
  intro n qp qm hn hq O hO p F hF hF_inj hF_iso XF
  rintro ⟨D, R, hlin, hD, hR, hright⟩
  let q := qp + qm
  let η := stdSig qp qm
  have hF_sm : ∀ r : Fin q, RealChart.Smooth p (fun y : O => F y.val r) := by
    intro r x
    have hFc : ContDiffAt ℝ ∞ (fun w => F w r) x.val :=
      ((contDiffAt_pi.mp ((hF x.val x.property).contDiffAt (hO.mem_nhds x.property))) r)
    refine hFc.congr_of_eventuallyEq ?_
    filter_upwards [hO.eventually_mem x.property] with w hw
    simp [retract, hw]
  -- Step 1: On O, `D x (R x y) = y` for ALL formal jets y (via `zero_on_tests`).
  have hinv_all : ∀ x : O, ∀ y : Jet n (SymSlot n) ℝ, D x (R x y) = y := by
    have hP : Prolonged (calculus p) (fun x => LinearMap.id - (D x).comp (R x)) :=
      (hD.comp hR).complement
    have h0 := zero_on_tests (RealChart.frame hO p) hP (by
      intro z hz x t
      refine Quot.inductionOn t ?_
      rintro ⟨i, j⟩
      change z x (Sym2.mk i j) 0 - D x (R x (z x)) (Sym2.mk i j) 0 = 0
      rw [hlin, hright z hz, sub_self])
    exact fun x y => (sub_eq_zero.mp (h0 x y)).symm
  -- Step 2: Extract an invertible n×n row block eI : Fin n ↪ Fin q of dF(p).
  let A_mat : Space n → Matrix (Fin q) (Fin n) ℝ :=
    fun x r j => fderiv ℝ F x (basisVector j) r
  have hAp_inj : Function.Injective (A_mat p.val).mulVec := by
    intro u v huv
    apply hF_inj p.val p.property
    funext r
    have hr := congrFun huv r
    have hexp (w : Space n) : fderiv ℝ F p.val w r = ∑ j, A_mat p.val r j * w j := by
      conv_lhs => rw [← basis_sum w]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, A_mat]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hexp u, hexp v]
    exact hr
  obtain ⟨eI, hdet_p⟩ := exists_invertible_row_block (A_mat p.val) hAp_inj
  -- Step 3: Restrict to open neighborhood O' ⊆ O where det(M(x)) ≠ 0.
  let M_mat : Space n → Matrix (Fin n) (Fin n) ℝ := fun x => (A_mat x).submatrix eI id
  have hM_sm : ∀ i j : Fin n, ContDiffOn ℝ ∞ (fun x => M_mat x i j) O := by
    intro i j
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ F) O :=
      fun x hx => ((hF x hx).contDiffAt (hO.mem_nhds hx)).fderiv_right (m := ∞) (by simp) |>.contDiffWithinAt
    have h1 : ContDiffOn ℝ ∞ (fun x => fderiv ℝ F x (basisVector j)) O :=
      hfd.clm_apply contDiffOn_const
    exact (contDiffOn_pi.mp h1) (eI i)
  have hprod_cd : ∀ (f : Fin n → Space n → ℝ), (∀ i, ContDiffOn ℝ ∞ (f i) O) →
      ContDiffOn ℝ ∞ (fun x => ∏ i : Fin n, f i x) O := by
    intro f hf
    have haux : ∀ s : Finset (Fin n), ContDiffOn ℝ ∞ (fun x => ∏ i ∈ s, f i x) O := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using contDiffOn_const
      | @insert a s has ih =>
        have hfn : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
          funext x; exact Finset.prod_insert has
        rw [hfn]
        exact (hf a).mul ih
    exact haux Finset.univ
  have hdet_of_entries : ∀ (M : Space n → Matrix (Fin n) (Fin n) ℝ),
      (∀ i j, ContDiffOn ℝ ∞ (fun x => M x i j) O) →
      ContDiffOn ℝ ∞ (fun x => (M x).det) O := by
    intro M hM
    have h1 : (fun x => (M x).det) =
        fun x => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, M x (σ i) i := by
      funext x
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]
    rw [h1]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (hprod_cd (fun i x => M x (σ i) i) (fun i => hM (σ i) i))
  have hdet_sm : ContDiffOn ℝ ∞ (fun x => (M_mat x).det) O := hdet_of_entries M_mat hM_sm
  let O' : Set (Space n) := O ∩ (fun x => (M_mat x).det) ⁻¹' {0}ᶜ
  have hO' : IsOpen O' := hdet_sm.continuousOn.isOpen_inter_preimage hO isOpen_compl_singleton
  have hp'mem : p.val ∈ O' := ⟨p.property, hdet_p⟩
  let p' : O' := ⟨p.val, hp'mem⟩
  have hsub : O' ⊆ O := inter_subset_left
  let D_sub : Op n O' (Fin q) (SymSlot n) ℝ := fun x => D ⟨x.val, hsub x.property⟩
  let R_sub : Op n O' (SymSlot n) (Fin q) ℝ := fun x => R ⟨x.val, hsub x.property⟩
  have hD_sub : Prolonged (calculus p') D_sub := prolonged_restrict hO hO' hsub p p' hD
  have hR_sub : Prolonged (calculus p') R_sub := prolonged_restrict hO hO' hsub p p' hR
  -- Step 4: Smoothness of F_r and (M_mat x)⁻¹ entries on O'.
  have hF_sm' : ∀ r : Fin q, RealChart.Smooth p' (fun y : O' => F y.val r) := by
    intro r x
    have hFc := (contDiffAt_pi.mp ((hF x.val (hsub x.property)).contDiffAt (hO.mem_nhds (hsub x.property)))) r
    refine hFc.congr_of_eventuallyEq ?_
    filter_upwards [hO'.eventually_mem x.property] with w hw
    simp [retract, hw]
  have hMinv_sm : ∀ j i : Fin n, RealChart.Smooth p' (fun y : O' => (M_mat y.val)⁻¹ j i) := by
    intro j i x
    -- Cramer's rule: M⁻¹ = (det M)⁻¹ • adjugate M, smooth on O'!
    have hdet_at : ContDiffAt ℝ ∞ (fun w => (M_mat w).det) x.val :=
      (hdet_sm x.val (hsub x.property)).contDiffAt (hO.mem_nhds (hsub x.property))
    have hadj_on : ContDiffOn ℝ ∞ (fun w => (M_mat w).adjugate j i) O := by
      have h1 : (fun w => (M_mat w).adjugate j i) =
          fun w => (Matrix.updateRow (M_mat w) i (Pi.single j (1 : ℝ))).det := by
        funext w; exact Matrix.adjugate_apply (M_mat w) j i
      rw [h1]
      refine hdet_of_entries (fun w => Matrix.updateRow (M_mat w) i (Pi.single j (1 : ℝ))) fun a b => ?_
      by_cases ha : a = i
      · subst ha; simpa [Matrix.updateRow_self] using contDiffOn_const
      · simpa [Matrix.updateRow_ne ha] using hM_sm a b
    have hadj_at : ContDiffAt ℝ ∞ (fun w => (M_mat w).adjugate j i) x.val :=
      (hadj_on x.val (hsub x.property)).contDiffAt (hO.mem_nhds (hsub x.property))
    have hinv_at : ContDiffAt ℝ ∞ (fun w => (M_mat w).det⁻¹ * (M_mat w).adjugate j i) x.val :=
      (hdet_at.inv x.property.2).mul hadj_at
    refine hinv_at.congr_of_eventuallyEq ?_
    filter_upwards [hO'.eventually_mem x.property] with w hw
    have hrp' : retract p' w = ⟨w, hw⟩ := by simp [retract, hw]
    rw [hrp']
    change (M_mat w)⁻¹ j i = (M_mat w).det⁻¹ * (M_mat w).adjugate j i
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  -- Step 5: Define the complementary index set J = {r : Fin q // r ∉ range eI} (card J = q - n)
  -- and the prolonged 0th-order operators ι : J → Fin q and PiOp : Fin q → J on O'.
  let J := {r : Fin q // r ∉ Set.range eI}
  let E' := RealChart.frame hO' p'
  have h1_field : ScalarField (calculus p') (RealChart.lift p' (fun _ : O' => (1 : ℝ))) :=
    RealChart.lift_regular (fun _ => contDiffAt_const) hO'
  -- Inclusion ι : Op n O' J (Fin q) ℝ
  let p_ι : Fin q → Formula (calculus p') J := fun r =>
    open Classical in
    if hr : r ∉ Set.range eI then .term ⟨r, hr⟩ 0 _ h1_field else .zero
  let ι : Op n O' J (Fin q) ℝ := Formula.system p_ι
  have hι : Prolonged (calculus p') ι := Formula.system_prolonged E' p_ι
  -- Projection PiOp : Op n O' (Fin q) J ℝ along dF(TO')
  let coeffB (r : J) (k : Fin n) : O' → ℝ := fun y =>
    -(∑ j : Fin n, A_mat y.val r.val j * (M_mat y.val)⁻¹ j k)
  have hcoeffB_sm : ∀ (r : J) (k : Fin n), RealChart.Smooth p' (coeffB r k) := by
    intro r k x
    have hsum : RealChart.Smooth p' (fun y : O' => ∑ j : Fin n, A_mat y.val r.val j * (M_mat y.val)⁻¹ j k) := by
      intro y
      have hterm : ∀ j : Fin n, ContDiffAt ℝ ∞
          (fun w => A_mat (retract p' w).val r.val j * (M_mat (retract p' w).val)⁻¹ j k) y.val := by
        intro j
        have hA_at : ContDiffAt ℝ ∞ (fun w => A_mat (retract p' w).val r.val j) y.val := by
          have h1 : ContDiffAt ℝ ∞ (fun w => A_mat w r.val j) y.val := by
            have hfd := ((hF y.val (hsub y.property)).contDiffAt (hO.mem_nhds (hsub y.property))).fderiv_right (m := ∞) (by simp)
            exact (contDiffAt_pi.mp (hfd.clm_apply contDiffAt_const)) r.val
          refine h1.congr_of_eventuallyEq ?_
          filter_upwards [hO'.eventually_mem y.property] with w hw
          simp [retract, hw]
        exact hA_at.mul (hMinv_sm j k y)
      simpa using ContDiffAt.sum fun j _ => hterm j
    exact (hsum x).neg
  let p_Pi : J → Formula (calculus p') (Fin q) := fun r =>
    .add (.term r.val 0 _ h1_field)
      (formulaSumFin fun k : Fin n =>
        .term (eI k) 0 _ (RealChart.lift_regular (hcoeffB_sm r k) hO'))
  let PiOp : Op n O' (Fin q) J ℝ := Formula.system p_Pi
  have hPiOp : Prolonged (calculus p') PiOp := Formula.system_prolonged E' p_Pi
  -- Step 6: Prove that for every holonomic v on O', D_sub(v - ι(PiOp v)) = 0 at order 0!
  have hpd_sub : ∀ (i : Fin n) (f g : O' → ℝ), (calculus p').good f → (calculus p').good g →
      ∀ y : O', partialD p' i (fun u => f u - g u) y = partialD p' i f y - partialD p' i g y := by
    intro i f g hf hg y
    unfold partialD
    rw [fderiv_fun_sub ((hf y).differentiableAt (by simp)) ((hg y).differentiableAt (by simp))]
    rfl
  have hXF_eq_lift' : ∀ (x : O') (r : Fin q) (j : Fin n),
      XF ⟨x.val, hsub x.property⟩ r (unitMI j) = A_mat x.val r j := by
    intro x r j
    have hord : RealChart.order [j] = unitMI j := by
      funext l
      by_cases h : l = j
      · subst h; simp [RealChart.order, unitMI]
      · simp [RealChart.order, unitMI, h, Ne.symm h]
    change RealChart.lift p (fun y : O => F y.val r) ⟨x.val, hsub x.property⟩ (unitMI j) = _
    rw [← hord, RealChart.lift_word (hF_sm r) hO [j]]
    exact partialD_eq_fderiv hO p hF ⟨x.val, hsub x.property⟩ j r
  have hkill_hol : ∀ (v : O' → Jet n (Fin q) ℝ), Holonomic (calculus p') v →
      ∀ (x : O') (t : SymSlot n),
        (D_sub x (v x) - D_sub x (ι x (PiOp x (v x)))) t 0 = 0 := by
    intro v hv x t
    refine Quot.inductionOn t ?_
    rintro ⟨a, b⟩
    -- Let w := v - ι (PiOp v), holonomic on O'!
    let w : O' → Jet n (Fin q) ℝ := fun y => v y - ι y (PiOp y (v y))
    have hw_hol : Holonomic (calculus p') w := by
      have h1 := hι.holonomic (hPiOp.holonomic hv)
      refine ⟨fun r a y => (hv.regular r a y).sub (h1.regular r a y), fun i r m y => ?_⟩
      change partialD p' i (fun u => v u r m - ι u (PiOp u (v u)) r m) y =
        v y r (m + unitMI i) - ι y (PiOp y (v y)) r (m + unitMI i)
      rw [hpd_sub i _ _ (hv.regular r m) (h1.regular r m) y]
      exact congrArg₂ (· - ·) (hv.deriv i r m y) (h1.deriv i r m y)
    -- Define the tangential vector field ξ_j(y) := ∑ k, (M_mat y)⁻¹ j k * v y (eI k) 0.
    let ξ : Fin n → O' → ℝ := fun j y => ∑ k : Fin n, (M_mat y.val)⁻¹ j k * v y (eI k) 0
    have hξ_sm : ∀ j, RealChart.Smooth p' (ξ j) := fun j y => by
      have hterm : ∀ k : Fin n, ContDiffAt ℝ ∞
          (fun u => (M_mat (retract p' u).val)⁻¹ j k * v (retract p' u) (eI k) 0) y.val :=
        fun k => (hMinv_sm j k y).mul (hv.regular (eI k) 0 y)
      simpa [ξ] using ContDiffAt.sum fun k _ => hterm k
    -- Key identity: for EVERY y ∈ O' and EVERY r : Fin q, w y r 0 = ∑ j, ξ j y * A_mat y.val r j!
    have hw0 : ∀ (y : O') (r : Fin q), w y r 0 = ∑ j : Fin n, ξ j y * A_mat y.val r j := by
      intro y r
      classical
      change v y r 0 - (Formula.system p_ι y (Formula.system p_Pi y (v y))) r 0 = _
      rw [Formula.system_value]
      dsimp only [p_ι]
      split_ifs with hr
      · obtain ⟨i₀, rfl⟩ := hr
        simp only [Formula.value, sub_zero, ξ, Finset.sum_mul]
        rw [Finset.sum_comm]
        have hM_mul (k : Fin n) :
            ∑ j : Fin n, (M_mat y.val)⁻¹ j k * A_mat y.val (eI i₀) j = if i₀ = k then 1 else 0 := by
          have hinv_mul : M_mat y.val * (M_mat y.val)⁻¹ = 1 :=
            Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr y.property.2)
          have hentry := congrFun (congrFun hinv_mul i₀) k
          simpa [Matrix.mul_apply, Matrix.one_apply, M_mat, mul_comm] using hentry
        calc v y (eI i₀) 0 = ∑ k : Fin n, (if i₀ = k then (1 : ℝ) else 0) * v y (eI k) 0 := by simp
          _ = ∑ k : Fin n, (∑ j : Fin n, (M_mat y.val)⁻¹ j k * A_mat y.val (eI i₀) j) * v y (eI k) 0 :=
                Finset.sum_congr rfl fun k _ => by rw [hM_mul k]
          _ = ∑ k : Fin n, ∑ j : Fin n, (M_mat y.val)⁻¹ j k * v y (eI k) 0 * A_mat y.val (eI i₀) j := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun j _ => by ring
      · have h10 : RealChart.lift p' (fun _ : O' => (1 : ℝ)) y 0 = 1 :=
          RealChart.lift_zero (f := fun _ : O' => (1 : ℝ)) (fun _ => contDiffAt_const) hO' y
        simp only [Formula.value, h10, one_mul]
        rw [Formula.system_value]
        simp only [p_Pi, Formula.value, formulaSumFin_value, h10, one_mul,
          RealChart.lift_zero (hcoeffB_sm ⟨r, hr⟩ _) hO']
        simp only [coeffB, ξ, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
        rw [sub_add_eq_sub_sub, sub_self, zero_sub, neg_neg, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    -- Differentiate `hw0` along `∂_l` to compute `w x r (unitMI l)`!
    have hw1 (l : Fin n) (r : Fin q) :
        w x r (unitMI l) =
          ∑ j : Fin n, (partialD p' l (ξ j) x * A_mat x.val r j +
            ξ j x * partialD p' l (fun y : O' => A_mat y.val r j) x) := by
      have hderiv := hw_hol.deriv l r 0 x
      rw [zero_add] at hderiv
      rw [← hderiv]
      have hfn : (fun y : O' => w y r 0) = fun y => ∑ j : Fin n, ξ j y * A_mat y.val r j := by
        funext y; exact hw0 y r
      rw [hfn]
      have hA_sm' (j : Fin n) : RealChart.Smooth p' (fun y : O' => A_mat y.val r j) := by
        intro y
        have h1 : ContDiffAt ℝ ∞ (fun u => A_mat u r j) y.val :=
          (contDiffAt_pi.mp ((((hF y.val (hsub y.property)).contDiffAt
            (hO.mem_nhds (hsub y.property))).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)) r
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [hO'.eventually_mem y.property] with u hu
        simp [retract, hu]
      -- Compute partialD p' l of a finite sum of products using `fderiv_fun_sum` & `fderiv_fun_mul`!
      change partialD p' l (fun y : O' => ∑ j : Fin n, ξ j y * A_mat y.val r j) x = _
      unfold partialD
      have hdiff_j (j : Fin n) :
          DifferentiableAt ℝ (fun u => ξ j (retract p' u) * A_mat (retract p' u).val r j) x.val :=
        ((hξ_sm j x).differentiableAt (by simp)).mul ((hA_sm' j x).differentiableAt (by simp))
      rw [fderiv_fun_sum (fun j _ => hdiff_j j),
        show (∑ j : Fin n, fderiv ℝ (fun u => ξ j (retract p' u) * A_mat (retract p' u).val r j) x.val) (Pi.single l 1) =
          ∑ j : Fin n, fderiv ℝ (fun u => ξ j (retract p' u) * A_mat (retract p' u).val r j) x.val (Pi.single l 1) from
          map_sum (ContinuousLinearMap.apply ℝ ℝ (Pi.single l (1 : ℝ) : RealChart.Space n)) _ _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [fderiv_fun_mul ((hξ_sm j x).differentiableAt (by simp)) ((hA_sm' j x).differentiableAt (by simp))]
      change ξ j (retract p' x.val) * fderiv ℝ (fun u => A_mat (retract p' u).val r j) x.val (Pi.single l 1) +
        A_mat (retract p' x.val).val r j * fderiv ℝ (fun u => ξ j (retract p' u)) x.val (Pi.single l 1) = _
      rw [show retract p' x.val = x by simp [retract, x.property]]
      ring
    -- Use `phiSig η F = 0` on O' and its partial derivative along `∂_j` + Clairaut symmetry!
    have hphi0 : ∀ (y : O') (i l : Fin n), ∑ r : Fin q, η r * A_mat y.val r i * A_mat y.val r l = 0 := by
      intro y i l
      have h0 := congrFun (congrFun (hF_iso y.val (hsub y.property)) i) l
      simpa [phiSig, A_mat] using h0
    have hA_eq_pd (r : Fin q) (i : Fin n) :
        (fun y : O' => A_mat y.val r i) = partialD p' i (fun y : O' => F y.val r) := by
      funext y
      exact (partialD_eq_fderiv hO' p' (hF.mono hsub) y i r).symm
    have hclairaut (r : Fin q) (i j : Fin n) :
        partialD p' i (fun y : O' => A_mat y.val r j) x =
        partialD p' j (fun y : O' => A_mat y.val r i) x := by
      rw [hA_eq_pd r j, hA_eq_pd r i]
      exact congrFun ((hF_sm' r).commute hO' i j) x
    have hdphi0 (j : Fin n) :
        ∑ r : Fin q, η r * (partialD p' j (fun y : O' => A_mat y.val r a) x * A_mat x.val r b +
          A_mat x.val r a * partialD p' j (fun y : O' => A_mat y.val r b) x) = 0 := by
      have hconst : (fun y : O' => ∑ r : Fin q, η r * A_mat y.val r a * A_mat y.val r b) = fun _ => 0 :=
        funext fun y => hphi0 y a b
      have h0 : partialD p' j (fun y : O' => ∑ r : Fin q, η r * A_mat y.val r a * A_mat y.val r b) x = 0 := by
        rw [hconst]; unfold partialD; simp
      have hA_sm' (r : Fin q) (i : Fin n) : RealChart.Smooth p' (fun y : O' => A_mat y.val r i) := by
        intro y
        have h1 : ContDiffAt ℝ ∞ (fun u => A_mat u r i) y.val :=
          (contDiffAt_pi.mp ((((hF y.val (hsub y.property)).contDiffAt
            (hO.mem_nhds (hsub y.property))).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)) r
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [hO'.eventually_mem y.property] with u hu
        simp [retract, hu]
      rw [← h0]
      unfold partialD
      have hdiff_r1 (r : Fin q) :
          DifferentiableAt ℝ (fun u => η r * A_mat (retract p' u).val r a) x.val :=
        ((hA_sm' r a x).differentiableAt (by simp)).const_mul (η r)
      have hdiff_r (r : Fin q) :
          DifferentiableAt ℝ (fun u => η r * A_mat (retract p' u).val r a * A_mat (retract p' u).val r b) x.val :=
        (hdiff_r1 r).mul ((hA_sm' r b x).differentiableAt (by simp))
      rw [fderiv_fun_sum (fun r _ => hdiff_r r),
        show (∑ r : Fin q, fderiv ℝ (fun u => η r * A_mat (retract p' u).val r a * A_mat (retract p' u).val r b) x.val) (Pi.single j 1) =
          ∑ r : Fin q, fderiv ℝ (fun u => η r * A_mat (retract p' u).val r a * A_mat (retract p' u).val r b) x.val (Pi.single j 1) from
          map_sum (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ) : RealChart.Space n)) _ _]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [fderiv_fun_mul (hdiff_r1 r) ((hA_sm' r b x).differentiableAt (by simp)),
          fderiv_const_mul ((hA_sm' r a x).differentiableAt (by simp))]
      change _ = (η r * A_mat (retract p' x.val).val r a) *
          fderiv ℝ (fun u => A_mat (retract p' u).val r b) x.val (Pi.single j 1) +
        A_mat (retract p' x.val).val r b *
          (η r * fderiv ℝ (fun u => A_mat (retract p' u).val r a) x.val (Pi.single j 1))
      rw [show retract p' x.val = x by simp [retract, x.property]]
      ring
    -- Finally compute `(D_sub x (v x) - D_sub x (ι x (PiOp x (v x)))) (Sym2.mk a b) 0 = D_sub x (w x) (Sym2.mk a b) 0`!
    have hDw : (D_sub x (v x) - D_sub x (ι x (PiOp x (v x)))) (Sym2.mk a b) 0 =
        jetVariationSig η (XF ⟨x.val, hsub x.property⟩) (w x) a b := by
      have h1 : D_sub x (v x) - D_sub x (ι x (PiOp x (v x))) = D_sub x (w x) := (map_sub (D_sub x) _ _).symm
      rw [h1]
      exact hlin ⟨x.val, hsub x.property⟩ (w x) a b
    rw [hDw]
    unfold jetVariationSig
    simp only [hXF_eq_lift', hw1]
    have hrew : (∑ r : Fin q, η r *
        (A_mat x.val r a * ∑ j : Fin n, (partialD p' b (ξ j) x * A_mat x.val r j +
            ξ j x * partialD p' b (fun y : O' => A_mat y.val r j) x) +
         A_mat x.val r b * ∑ j : Fin n, (partialD p' a (ξ j) x * A_mat x.val r j +
            ξ j x * partialD p' a (fun y : O' => A_mat y.val r j) x))) =
        ∑ j : Fin n, partialD p' b (ξ j) x * (∑ r : Fin q, η r * A_mat x.val r a * A_mat x.val r j) +
        ∑ j : Fin n, partialD p' a (ξ j) x * (∑ r : Fin q, η r * A_mat x.val r b * A_mat x.val r j) +
        ∑ j : Fin n, ξ j x * (∑ r : Fin q, η r * (partialD p' j (fun y : O' => A_mat y.val r a) x * A_mat x.val r b +
            A_mat x.val r a * partialD p' j (fun y : O' => A_mat y.val r b) x)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
      rw [hclairaut r a j, hclairaut r b j]
      ring
    rw [hrew]
    simp only [hphi0 x a _, hphi0 x b _, hdphi0, mul_zero, Finset.sum_const_zero, add_zero]
  -- Step 7: By `zero_on_tests` on `D_sub - D_sub ∘ ι ∘ PiOp`, `D_sub ∘ ι ∘ PiOp = D_sub` on ALL jets!
  have hfactor : ∀ (x : O') (z : Jet n (Fin q) ℝ), D_sub x (ι x (PiOp x z)) = D_sub x z := by
    let Qop : Op n O' (Fin q) (SymSlot n) ℝ := fun x => D_sub x - (D_sub x).comp ((ι x).comp (PiOp x))
    have hQop : Prolonged (calculus p') Qop := by
      -- Difference of prolonged operators `D_sub` and `D_sub ∘ (ι ∘ PiOp)`:
      have h2 := hD_sub.comp (hι.comp hPiOp)
      obtain ⟨m1, hm1⟩ := hD_sub.finite
      obtain ⟨m2, hm2⟩ := h2.finite
      refine ⟨⟨max m1 m2, fun x z t a h => ?_⟩,
        fun z hz t a y => (hD_sub.regular z hz t a y).sub (h2.regular z hz t a y), fun i z hz => ?_⟩
      · change D_sub x z t a - (D_sub x (ι x (PiOp x z))) t a = 0
        have h10 : D_sub x z t a = 0 :=
          hm1 x z t a (fun s c hc => h s c fun l => (hc l).trans (Nat.add_le_add_left (le_max_left _ _) _))
        have h20 : (D_sub x (ι x (PiOp x z))) t a = 0 :=
          hm2 x z t a (fun s c hc => h s c fun l => (hc l).trans (Nat.add_le_add_left (le_max_right _ _) _))
        rw [h10, h20, sub_self]
      · funext x t a
        have hc1 := congrFun (congrFun (congrFun (hD_sub.commute i z hz) x) t) a
        have hc2 := congrFun (congrFun (congrFun (h2.commute i z hz) x) t) a
        have hsub_d := hpd_sub i _ _ (hD_sub.regular z hz t a) (h2.regular z hz t a) x
        change partialD p' i (fun y => D_sub y (z y) t a - D_sub y (ι y (PiOp y (z y))) t a) x =
          partialD p' i (fun y => D_sub y (z y) t a) x -
            partialD p' i (fun y => D_sub y (ι y (PiOp y (z y))) t a) x at hsub_d
        change partialD p' i (fun y => D_sub y (z y) t a) x - D_sub x (z x) t (a + unitMI i) =
          D_sub x (spencer (calculus p') i z x) t a at hc1
        change partialD p' i (fun y => D_sub y (ι y (PiOp y (z y))) t a) x -
            D_sub x (ι x (PiOp x (z x))) t (a + unitMI i) =
          D_sub x (ι x (PiOp x (spencer (calculus p') i z x))) t a at hc2
        change partialD p' i (fun y => D_sub y (z y) t a - D_sub y (ι y (PiOp y (z y))) t a) x -
          (D_sub x (z x) t (a + unitMI i) - D_sub x (ι x (PiOp x (z x))) t (a + unitMI i)) =
          D_sub x (spencer (calculus p') i z x) t a - D_sub x (ι x (PiOp x (spencer (calculus p') i z x))) t a
        rw [hsub_d]
        linarith
    have h0 := zero_on_tests E' hQop hkill_hol
    exact fun x z => (sub_eq_zero.mp (h0 x z)).symm
  -- Step 8: Apply `strict_threshold` to `D' := D_sub ∘ ι` and `R' := PiOp ∘ R_sub`!
  let D' : Op n O' J (SymSlot n) ℝ := fun x => (D_sub x).comp (ι x)
  let R' : Op n O' (SymSlot n) J ℝ := fun x => (PiOp x).comp (R_sub x)
  have hD' : Prolonged (calculus p') D' := hD_sub.comp hι
  have hR' : Prolonged (calculus p') R' := hPiOp.comp hR_sub
  have hinv' : ∀ (x : O') (y : Jet n (SymSlot n) ℝ), D' x (R' x y) = y := fun x y => by
    change D_sub x (ι x (PiOp x (R_sub x y))) = y
    rw [hfactor x (R_sub x y)]
    exact hinv_all ⟨x.val, hsub x.property⟩ y
  have hd' : Loss D' 1 := by
    refine hD'.loss_of_value 1 ?_
    intro x z t h
    refine Quot.inductionOn t ?_
    rintro ⟨i, j⟩
    change D ⟨x.val, hsub x.property⟩ (ι x z) (Sym2.mk i j) 0 = 0
    rw [hlin]
    have hι1 (r : Fin q) (l : Fin n) : ι x z r (unitMI l) = 0 := by
      classical
      change (p_ι r).act x z (unitMI l) = 0
      dsimp only [p_ι]
      split_ifs with hr
      · rfl
      · refine (Formula.term (⟨r, hr⟩ : J) 0 _ h1_field).finite x z (unitMI l) fun s c hc => h s c fun k => ?_
        have hbk : (Formula.term (C := calculus p') (⟨r, hr⟩ : J) 0 _ h1_field).bound = 0 := by
          simp [Formula.bound]
        rw [hbk] at hc
        have hck : c k ≤ unitMI l k := by simpa using hc k
        exact hck.trans (by unfold unitMI; split <;> omega)
    simp [jetVariationSig, hι1]
  have htrans' : ∀ (x : O') (s : J), D' x (spike s 0) = 0 := by
    intro x s
    refine hD'.translation s ?_ x
    intro y t
    refine Quot.inductionOn t ?_
    rintro ⟨i, j⟩
    change D ⟨y.val, hsub y.property⟩ (ι y (spike s 0)) (Sym2.mk i j) 0 = 0
    rw [hlin]
    have hι_sp (r : Fin q) (l : Fin n) : ι y (spike s 0) r (unitMI l) = 0 := by
      classical
      change (p_ι r).act y (spike s 0) (unitMI l) = 0
      dsimp only [p_ι]
      split_ifs with hr
      · rfl
      · change times (RealChart.lift p' (fun _ : O' => (1 : ℝ)) y)
          (fun a => spike s 0 (⟨r, hr⟩ : J) (a + 0)) (unitMI l) = 0
        rw [show (unitMI l : MI n) = 0 + unitMI l from (zero_add _).symm,
          times_next (K := ℝ), times_zero, times_zero]
        have hdl1 : delta l (RealChart.lift p' (fun _ : O' => (1 : ℝ)) y) 0 = 0 := by
          change RealChart.lift p' (fun _ : O' => (1 : ℝ)) y (0 + unitMI l) = 0
          rw [← h1_field.deriv l 0 y]
          have hfn0 : (fun z : O' => RealChart.lift p' (fun _ : O' => (1 : ℝ)) z 0) = fun _ => 1 :=
            funext fun z => RealChart.lift_zero (f := fun _ : O' => (1 : ℝ)) (fun _ => contDiffAt_const) hO' z
          rw [hfn0]
          change partialD p' l (fun _ : O' => (1 : ℝ)) y = 0
          unfold partialD; simp
        have hdl2 : delta l (fun a => spike (K := ℝ) s 0 (⟨r, hr⟩ : J) (a + 0)) 0 = 0 := by
          change spike (K := ℝ) s 0 (⟨r, hr⟩ : J) (0 + unitMI l + 0) = 0
          have hne0 : (unitMI l : MI n) ≠ 0 := by
            intro h0; have := congrFun h0 l; simp [unitMI] at this
          simp [spike, hne0]
        rw [hdl1, hdl2, zero_mul, mul_zero, add_zero]
    simp [jetVariationSig, hι_sp]
  have : Nonempty (SymSlot n) :=
    Fintype.card_pos_iff.mp (by rw [symSlot_card]; exact slots_pos hn)
  have : Nonempty O' := ⟨p'⟩
  have hbound := strict_threshold hD' hR' hd' hinv' htrans'
  rw [symSlot_card] at hbound
  -- Compute Fintype.card J = q - n!
  have hcard_J : Fintype.card J + n = q := by
    classical
    have h1 : Fintype.card {r : Fin q // r ∉ Set.range eI} =
        Fintype.card (Fin q) - Fintype.card {r : Fin q // r ∈ Set.range eI} :=
      Fintype.card_subtype_compl (fun r : Fin q => r ∈ Set.range eI)
    have h2 : Fintype.card {r : Fin q // r ∈ Set.range eI} = n := by
      have heq := Fintype.card_congr (Equiv.ofInjective eI eI.injective)
      rw [Fintype.card_fin] at heq
      exact heq.symm
    have hle : n ≤ q := by
      have := Fintype.card_le_of_injective eI eI.injective
      simpa using this
    rw [Fintype.card_fin, h2] at h1
    change Fintype.card {r : Fin q // r ∉ Set.range eI} + n = q
    omega
  omega

end IsotropicObstruction

/-! ### 2. Explicit `(2, 3)` sharpness witness (`2q = 6 = s_2 + 2 + 1`) -/

section Witness23

private def u23 (x : R 2) : R 3 :=
  ![x 0, x 1, x 0 * x 1 + (x 0) ^ 3 / 6]

private def v23 (x : R 2) : R 3 :=
  ![-(x 0) ^ 2 * (x 1) ^ 2 / 2 - (x 0) ^ 4 * x 1 / 8 - (x 1) ^ 3 / 3,
    -(x 0) ^ 3 * x 1 / 2 - x 0 * (x 1) ^ 2 - (x 0) ^ 5 / 40,
    (x 0) ^ 2 * x 1 / 2 + (x 1) ^ 2]

private def f1_23 (x : R 2) : R 3 := u23 x + v23 x
private def f2_23 (x : R 2) : R 3 := u23 x - v23 x

private def O23 : Set (R 2) := {x : R 2 | 0 < x 0 ∧ 0 < x 1 ∧ 2 * x 1 < (x 0) ^ 2}

private lemma O23_isOpen : IsOpen O23 :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt continuous_const (continuous_apply 1)).inter
      (isOpen_lt (continuous_const.mul (continuous_apply 1)) ((continuous_apply 0).pow 2)))

/-- Partial derivative along coordinate `i` on `R 2`. -/
private def pd2 (i : Fin 2) (φ : R 2 → ℝ) (x : R 2) : ℝ :=
  fderiv ℝ φ x (basisVector i)

private lemma pd2_contDiffOn {O : Set (R 2)} (hO : IsOpen O) (i : Fin 2)
    {φ : R 2 → ℝ} (hφ : ContDiffOn ℝ ∞ φ O) : ContDiffOn ℝ ∞ (pd2 i φ) O := by
  intro x hx
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ φ) x :=
    ((hφ x hx).contDiffAt (hO.mem_nhds hx)).fderiv_right (m := ∞) (by simp)
  exact (h1.clm_apply contDiffAt_const).contDiffWithinAt

private lemma pd2_comm {O : Set (R 2)} (hO : IsOpen O) {φ : R 2 → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ O) {x : R 2} (hx : x ∈ O) :
    pd2 0 (pd2 1 φ) x = pd2 1 (pd2 0 φ) x := by
  have hsm : ContDiffAt ℝ ∞ φ x := (hφ x hx).contDiffAt (hO.mem_nhds hx)
  have h1 (i j : Fin 2) :
      pd2 i (pd2 j φ) x = fderiv ℝ (fderiv ℝ φ) x (basisVector i) (basisVector j) := by
    unfold pd2
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ φ) x := hsm.fderiv_right (by simp)
    rw [fderiv_clm_apply (hfd.differentiableAt (by simp)) (differentiableAt_const _)]
    simp
  rw [h1 0 1, h1 1 0]
  exact hsm.isSymmSndFDerivAt (by simp) _ _

private lemma hasDeriv_pd2 {φ : R 2 → ℝ} {x : R 2} {L : R 2 →L[ℝ] ℝ}
    (h : HasFDerivAt φ L x) (i : Fin 2) : pd2 i φ x = L (basisVector i) := by
  unfold pd2; rw [h.fderiv]

private lemma pd2_add {φ ψ : R 2 → ℝ} {x : R 2}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) (i : Fin 2) :
    pd2 i (fun y => φ y + ψ y) x = pd2 i φ x + pd2 i ψ x := by
  unfold pd2; rw [fderiv_fun_add hφ hψ]; rfl

private lemma pd2_sub {φ ψ : R 2 → ℝ} {x : R 2}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) (i : Fin 2) :
    pd2 i (fun y => φ y - ψ y) x = pd2 i φ x - pd2 i ψ x := by
  unfold pd2; rw [fderiv_fun_sub hφ hψ]; rfl

private lemma pd2_mul {φ ψ : R 2 → ℝ} {x : R 2}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) (i : Fin 2) :
    pd2 i (fun y => φ y * ψ y) x = φ x * pd2 i ψ x + pd2 i φ x * ψ x := by
  unfold pd2
  rw [fderiv_fun_mul hφ hψ]
  simp [smul_eq_mul, mul_comm]

private lemma pd2_const_mul (c : ℝ) {φ : R 2 → ℝ} {x : R 2}
    (hφ : DifferentiableAt ℝ φ x) (i : Fin 2) :
    pd2 i (fun y => c * φ y) x = c * pd2 i φ x := by
  unfold pd2; rw [fderiv_const_mul hφ]; rfl

private lemma pd2_div {φ ψ : R 2 → ℝ} {x : R 2}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) (hψ0 : ψ x ≠ 0) (i : Fin 2) :
    pd2 i (fun y => φ y / ψ y) x = (pd2 i φ x * ψ x - φ x * pd2 i ψ x) / (ψ x) ^ 2 := by
  have hinv : DifferentiableAt ℝ (fun y => (ψ y)⁻¹) x := hψ.inv hψ0
  have h1 : (fun y => φ y / ψ y) = fun y => φ y * (ψ y)⁻¹ := by funext y; exact div_eq_mul_inv _ _
  rw [h1, pd2_mul hφ hinv]
  have hpd_inv : pd2 i (fun y => (ψ y)⁻¹) x = -pd2 i ψ x / (ψ x) ^ 2 := by
    have hf := ((hasDerivAt_inv hψ0).hasFDerivAt).comp x hψ.hasFDerivAt
    change pd2 i ((fun t : ℝ => t⁻¹) ∘ ψ) x = -pd2 i ψ x / (ψ x) ^ 2
    rw [hasDeriv_pd2 hf i]
    simp [pd2, div_eq_mul_inv]
  rw [hpd_inv]
  field_simp [hψ0]
  ring

private lemma pd2_coord (k i : Fin 2) (x : R 2) :
    pd2 i (fun y : R 2 => y k) x = if k = i then 1 else 0 := by
  have h : HasFDerivAt (fun y : R 2 => y k) (ContinuousLinearMap.proj k) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) k).hasFDerivAt
  rw [hasDeriv_pd2 h i]
  by_cases hki : k = i
  · subst hki; simp [basisVector]
  · simp [basisVector, hki]

private lemma pd2_const (c : ℝ) (i : Fin 2) (x : R 2) :
    pd2 i (fun _ : R 2 => c) x = 0 := by
  unfold pd2; simp

private lemma pd2_pow (m : ℕ) {φ : R 2 → ℝ} {x : R 2}
    (hφ : DifferentiableAt ℝ φ x) (i : Fin 2) :
    pd2 i (fun y => (φ y) ^ m) x = (m : ℝ) * (φ x) ^ (m - 1) * pd2 i φ x := by
  induction m with
  | zero => simp [pd2_const]
  | succ m ih =>
    have hfn : (fun y => (φ y) ^ (m + 1)) = fun y => (φ y) ^ m * φ y := by funext y; ring
    have hpow : DifferentiableAt ℝ (fun y => (φ y) ^ m) x := hφ.pow m
    rw [hfn, pd2_mul hpow hφ, ih]
    cases m with
    | zero => simp
    | succ k =>
      push_cast
      have h1 : (φ x) ^ (k + 1) = (φ x) ^ k * φ x := by ring
      rw [h1]
      ring

private lemma pd2_neg {φ : R 2 → ℝ} {x : R 2} (_hφ : DifferentiableAt ℝ φ x) (i : Fin 2) :
    pd2 i (fun y => -φ y) x = -pd2 i φ x := by
  unfold pd2; rw [fderiv_fun_neg]; rfl

private lemma pd2_div_const (c : ℝ) {φ : R 2 → ℝ} {x : R 2}
    (hφ : DifferentiableAt ℝ φ x) (i : Fin 2) :
    pd2 i (fun y => φ y / c) x = pd2 i φ x / c := by
  have hfn : (fun y => φ y / c) = fun y => c⁻¹ * φ y := by funext y; ring
  rw [hfn, pd2_const_mul c⁻¹ hφ]; ring

private lemma da_add {f g : R 2 → ℝ} {x : R 2} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => f y + g y) x := hf.add hg
private lemma da_sub {f g : R 2 → ℝ} {x : R 2} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => f y - g y) x := hf.sub hg
private lemma da_mul {f g : R 2 → ℝ} {x : R 2} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => f y * g y) x := hf.mul hg
private lemma da_pow {f : R 2 → ℝ} {x : R 2} (hf : DifferentiableAt ℝ f x) (m : ℕ) :
    DifferentiableAt ℝ (fun y => f y ^ m) x := hf.pow m
private lemma da_neg {f : R 2 → ℝ} {x : R 2} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y => -f y) x := hf.neg
private lemma da_cmul {f : R 2 → ℝ} {x : R 2} (c : ℝ) (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y => c * f y) x := hf.const_mul c
private lemma da_divc {f : R 2 → ℝ} {x : R 2} (c : ℝ) (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y => f y / c) x := by
  have hfn : (fun y => f y / c) = fun y => c⁻¹ * f y := by funext y; ring
  rw [hfn]; exact hf.const_mul c⁻¹
private lemma da_div {f g : R 2 → ℝ} {x : R 2} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hg0 : g x ≠ 0) : DifferentiableAt ℝ (fun y => f y / g y) x := by
  have hfn : (fun y => f y / g y) = fun y => f y * (g y)⁻¹ := by funext y; exact div_eq_mul_inv _ _
  rw [hfn]; exact hf.mul (hg.inv hg0)

private lemma contDiff_u23 : ContDiff ℝ ∞ u23 := by
  refine contDiff_pi.mpr fun r => ?_
  fin_cases r
  · exact contDiff_apply ℝ _ 0
  · exact contDiff_apply ℝ _ 1
  · exact ((contDiff_apply ℝ _ 0).mul (contDiff_apply ℝ _ 1)).add
      (((contDiff_apply ℝ _ 0).pow 3).div_const 6)

private lemma contDiff_v23 : ContDiff ℝ ∞ v23 := by
  refine contDiff_pi.mpr fun r => ?_
  fin_cases r
  · exact (((((contDiff_apply ℝ _ 0).pow 2).neg.mul ((contDiff_apply ℝ _ 1).pow 2)).div_const 2).sub
      ((((contDiff_apply ℝ _ 0).pow 4).mul (contDiff_apply ℝ _ 1)).div_const 8)).sub
      (((contDiff_apply ℝ _ 1).pow 3).div_const 3)
  · exact (((((contDiff_apply ℝ _ 0).pow 3).neg.mul (contDiff_apply ℝ _ 1)).div_const 2).sub
      ((contDiff_apply ℝ _ 0).mul ((contDiff_apply ℝ _ 1).pow 2))).sub
      (((contDiff_apply ℝ _ 0).pow 5).div_const 40)
  · exact ((((contDiff_apply ℝ _ 0).pow 2).mul (contDiff_apply ℝ _ 1)).div_const 2).add
      ((contDiff_apply ℝ _ 1).pow 2)

private lemma pd2_u23 (x : R 2) (i : Fin 2) (r : Fin 3) :
    pd2 i (fun y => u23 y r) x =
      match i, r with
      | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => x 1 + (x 0) ^ 2 / 2
      | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => x 0 := by
  have hd0 : DifferentiableAt ℝ (fun y : R 2 => y 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).differentiableAt
  have hd1 : DifferentiableAt ℝ (fun y : R 2 => y 1) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).differentiableAt
  fin_cases i <;> fin_cases r
  · change pd2 0 (fun y => y 0) x = 1; simp [pd2_coord]
  · change pd2 0 (fun y => y 1) x = 0; simp [pd2_coord]
  · change pd2 0 (fun y => y 0 * y 1 + (y 0) ^ 3 / 6) x = x 1 + (x 0) ^ 2 / 2
    rw [pd2_add (da_mul hd0 hd1) (da_divc 6 (da_pow hd0 3)), pd2_mul hd0 hd1,
      pd2_div_const 6 (da_pow hd0 3), pd2_pow 3 hd0, pd2_coord, pd2_coord]
    simp; ring
  · change pd2 1 (fun y => y 0) x = 0; simp [pd2_coord]
  · change pd2 1 (fun y => y 1) x = 1; simp [pd2_coord]
  · change pd2 1 (fun y => y 0 * y 1 + (y 0) ^ 3 / 6) x = x 0
    rw [pd2_add (da_mul hd0 hd1) (da_divc 6 (da_pow hd0 3)), pd2_mul hd0 hd1,
      pd2_div_const 6 (da_pow hd0 3), pd2_pow 3 hd0, pd2_coord, pd2_coord]
    simp

private lemma pd2_v23 (x : R 2) (i : Fin 2) (r : Fin 3) :
    pd2 i (fun y => v23 y r) x =
      match i, r with
      | 0, 0 => -(x 0) * (x 1) ^ 2 - (x 0) ^ 3 * x 1 / 2
      | 0, 1 => -3 * (x 0) ^ 2 * x 1 / 2 - (x 1) ^ 2 - (x 0) ^ 4 / 8
      | 0, 2 => x 0 * x 1
      | 1, 0 => -(x 0) ^ 2 * x 1 - (x 0) ^ 4 / 8 - (x 1) ^ 2
      | 1, 1 => -(x 0) ^ 3 / 2 - 2 * x 0 * x 1
      | 1, 2 => (x 0) ^ 2 / 2 + 2 * x 1 := by
  have hd0 : DifferentiableAt ℝ (fun y : R 2 => y 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).differentiableAt
  have hd1 : DifferentiableAt ℝ (fun y : R 2 => y 1) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).differentiableAt
  fin_cases i <;> fin_cases r
  · change pd2 0 (fun y => -(y 0) ^ 2 * (y 1) ^ 2 / 2 - (y 0) ^ 4 * y 1 / 8 - (y 1) ^ 3 / 3) x = _
    rw [pd2_sub (da_sub (da_divc 2 (da_mul (da_neg (da_pow hd0 2)) (da_pow hd1 2)))
          (da_divc 8 (da_mul (da_pow hd0 4) hd1))) (da_divc 3 (da_pow hd1 3)),
      pd2_sub (da_divc 2 (da_mul (da_neg (da_pow hd0 2)) (da_pow hd1 2)))
        (da_divc 8 (da_mul (da_pow hd0 4) hd1)),
      pd2_div_const 2 (da_mul (da_neg (da_pow hd0 2)) (da_pow hd1 2)),
      pd2_mul (da_neg (da_pow hd0 2)) (da_pow hd1 2), pd2_neg (da_pow hd0 2),
      pd2_pow 2 hd0, pd2_pow 2 hd1,
      pd2_div_const 8 (da_mul (da_pow hd0 4) hd1), pd2_mul (da_pow hd0 4) hd1, pd2_pow 4 hd0,
      pd2_div_const 3 (da_pow hd1 3), pd2_pow 3 hd1, pd2_coord, pd2_coord]
    simp; ring
  · change pd2 0 (fun y => -(y 0) ^ 3 * y 1 / 2 - y 0 * (y 1) ^ 2 - (y 0) ^ 5 / 40) x = _
    rw [pd2_sub (da_sub (da_divc 2 (da_mul (da_neg (da_pow hd0 3)) hd1)) (da_mul hd0 (da_pow hd1 2)))
          (da_divc 40 (da_pow hd0 5)),
      pd2_sub (da_divc 2 (da_mul (da_neg (da_pow hd0 3)) hd1)) (da_mul hd0 (da_pow hd1 2)),
      pd2_div_const 2 (da_mul (da_neg (da_pow hd0 3)) hd1),
      pd2_mul (da_neg (da_pow hd0 3)) hd1, pd2_neg (da_pow hd0 3), pd2_pow 3 hd0,
      pd2_mul hd0 (da_pow hd1 2), pd2_pow 2 hd1,
      pd2_div_const 40 (da_pow hd0 5), pd2_pow 5 hd0, pd2_coord, pd2_coord]
    simp; ring
  · change pd2 0 (fun y => (y 0) ^ 2 * y 1 / 2 + (y 1) ^ 2) x = _
    rw [pd2_add (da_divc 2 (da_mul (da_pow hd0 2) hd1)) (da_pow hd1 2),
      pd2_div_const 2 (da_mul (da_pow hd0 2) hd1), pd2_mul (da_pow hd0 2) hd1,
      pd2_pow 2 hd0, pd2_pow 2 hd1, pd2_coord, pd2_coord]
    simp; ring
  · change pd2 1 (fun y => -(y 0) ^ 2 * (y 1) ^ 2 / 2 - (y 0) ^ 4 * y 1 / 8 - (y 1) ^ 3 / 3) x = _
    rw [pd2_sub (da_sub (da_divc 2 (da_mul (da_neg (da_pow hd0 2)) (da_pow hd1 2)))
          (da_divc 8 (da_mul (da_pow hd0 4) hd1))) (da_divc 3 (da_pow hd1 3)),
      pd2_sub (da_divc 2 (da_mul (da_neg (da_pow hd0 2)) (da_pow hd1 2)))
        (da_divc 8 (da_mul (da_pow hd0 4) hd1)),
      pd2_div_const 2 (da_mul (da_neg (da_pow hd0 2)) (da_pow hd1 2)),
      pd2_mul (da_neg (da_pow hd0 2)) (da_pow hd1 2), pd2_neg (da_pow hd0 2),
      pd2_pow 2 hd0, pd2_pow 2 hd1,
      pd2_div_const 8 (da_mul (da_pow hd0 4) hd1), pd2_mul (da_pow hd0 4) hd1, pd2_pow 4 hd0,
      pd2_div_const 3 (da_pow hd1 3), pd2_pow 3 hd1, pd2_coord, pd2_coord]
    simp; ring
  · change pd2 1 (fun y => -(y 0) ^ 3 * y 1 / 2 - y 0 * (y 1) ^ 2 - (y 0) ^ 5 / 40) x = _
    rw [pd2_sub (da_sub (da_divc 2 (da_mul (da_neg (da_pow hd0 3)) hd1)) (da_mul hd0 (da_pow hd1 2)))
          (da_divc 40 (da_pow hd0 5)),
      pd2_sub (da_divc 2 (da_mul (da_neg (da_pow hd0 3)) hd1)) (da_mul hd0 (da_pow hd1 2)),
      pd2_div_const 2 (da_mul (da_neg (da_pow hd0 3)) hd1),
      pd2_mul (da_neg (da_pow hd0 3)) hd1, pd2_neg (da_pow hd0 3), pd2_pow 3 hd0,
      pd2_mul hd0 (da_pow hd1 2), pd2_pow 2 hd1,
      pd2_div_const 40 (da_pow hd0 5), pd2_pow 5 hd0, pd2_coord, pd2_coord]
    simp; ring
  · change pd2 1 (fun y => (y 0) ^ 2 * y 1 / 2 + (y 1) ^ 2) x = _
    rw [pd2_add (da_divc 2 (da_mul (da_pow hd0 2) hd1)) (da_pow hd1 2),
      pd2_div_const 2 (da_mul (da_pow hd0 2) hd1), pd2_mul (da_pow hd0 2) hd1,
      pd2_pow 2 hd0, pd2_pow 2 hd1, pd2_coord, pd2_coord]
    simp

private lemma fderiv_coord_eq_pd2 {m : ℕ} {F : R 2 → R m} {x : R 2}
    (hF : DifferentiableAt ℝ F x) (i : Fin 2) (r : Fin m) :
    fderiv ℝ F x (basisVector i) r = pd2 i (fun y => F y r) x := by
  have hpi := fderiv_pi (φ := fun (s : Fin m) y => F y s)
    (fun s => (differentiableAt_pi.mp hF) s)
  have h1 := congrFun (congrArg (fun L => L (basisVector i)) hpi) r
  simpa [pd2, ContinuousLinearMap.pi_apply] using h1

/-- Exact commutator right-inverse identity for `X(p) + Y(q) = (48 x / (x² - 2y)) g` on `O23`. -/
private lemma pq23_identity {g : R 2 → ℝ} (hg : ContDiffOn ℝ ∞ g O23) {x : R 2} (hx : x ∈ O23) :
    let D : R 2 → ℝ := fun y => (y 0) ^ 2 - 2 * y 1
    let rC : R 2 → ℝ := fun y => 4 * ((y 0) ^ 2 + y 1) / D y
    let sC : R 2 → ℝ := fun y => 12 * y 0 / D y
    let p : R 2 → ℝ := fun y => 2 * y 0 * pd2 0 g y - 2 * ((y 0) ^ 2 - y 1) * pd2 1 g y + rC y * g y
    let q : R 2 → ℝ := fun y => 4 * pd2 0 g y - 2 * y 0 * pd2 1 g y + sC y * g y
    4 * pd2 0 p x - 2 * x 0 * (pd2 1 p x + pd2 0 q x) + 2 * ((x 0) ^ 2 - x 1) * pd2 1 q x =
      48 * x 0 / D x * g x := by
  intro D rC sC p q
  have hDne : D x ≠ 0 := by dsimp [D]; linarith [hx.2.2]
  have hd0 : DifferentiableAt ℝ (fun y : R 2 => y 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).differentiableAt
  have hd1 : DifferentiableAt ℝ (fun y : R 2 => y 1) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).differentiableAt
  have hdg : DifferentiableAt ℝ g x := ((hg x hx).contDiffAt (O23_isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hgx_sm : ContDiffOn ℝ ∞ (pd2 0 g) O23 := pd2_contDiffOn O23_isOpen 0 hg
  have hgy_sm : ContDiffOn ℝ ∞ (pd2 1 g) O23 := pd2_contDiffOn O23_isOpen 1 hg
  have hdgx : DifferentiableAt ℝ (pd2 0 g) x :=
    ((hgx_sm x hx).contDiffAt (O23_isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hdgy : DifferentiableAt ℝ (pd2 1 g) x :=
    ((hgy_sm x hx).contDiffAt (O23_isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hdD : DifferentiableAt ℝ D x := da_sub (da_pow hd0 2) (da_cmul 2 hd1)
  have hdR : DifferentiableAt ℝ rC x := da_div (da_cmul 4 (da_add (da_pow hd0 2) hd1)) hdD hDne
  have hdS : DifferentiableAt ℝ sC x := da_div (da_cmul 12 hd0) hdD hDne
  have hD0 : pd2 0 D x = 2 * x 0 := by
    dsimp [D]; rw [pd2_sub (da_pow hd0 2) (da_cmul 2 hd1), pd2_pow 2 hd0, pd2_const_mul 2 hd1,
      pd2_coord, pd2_coord]; simp
  have hD1 : pd2 1 D x = -2 := by
    dsimp [D]; rw [pd2_sub (da_pow hd0 2) (da_cmul 2 hd1), pd2_pow 2 hd0, pd2_const_mul 2 hd1,
      pd2_coord, pd2_coord]; simp
  have hr0 : pd2 0 rC x = (8 * x 0 * D x - 4 * ((x 0) ^ 2 + x 1) * (2 * x 0)) / (D x) ^ 2 := by
    dsimp [rC]
    rw [pd2_div (da_cmul 4 (da_add (da_pow hd0 2) hd1)) hdD hDne, hD0,
      pd2_const_mul 4 (da_add (da_pow hd0 2) hd1), pd2_add (da_pow hd0 2) hd1, pd2_pow 2 hd0,
      pd2_coord, pd2_coord]
    simp; ring
  have hr1 : pd2 1 rC x = (4 * D x - 4 * ((x 0) ^ 2 + x 1) * (-2)) / (D x) ^ 2 := by
    dsimp [rC]
    rw [pd2_div (da_cmul 4 (da_add (da_pow hd0 2) hd1)) hdD hDne, hD1,
      pd2_const_mul 4 (da_add (da_pow hd0 2) hd1), pd2_add (da_pow hd0 2) hd1, pd2_pow 2 hd0,
      pd2_coord, pd2_coord]
    simp
  have hs0 : pd2 0 sC x = (12 * D x - 12 * x 0 * (2 * x 0)) / (D x) ^ 2 := by
    dsimp [sC]
    rw [pd2_div (da_cmul 12 hd0) hdD hDne, hD0, pd2_const_mul 12 hd0, pd2_coord]
    simp
  have hs1 : pd2 1 sC x = (-12 * x 0 * (-2)) / (D x) ^ 2 := by
    dsimp [sC]
    rw [pd2_div (da_cmul 12 hd0) hdD hDne, hD1, pd2_const_mul 12 hd0, pd2_coord]
    simp
  have hp0 : pd2 0 p x = 2 * pd2 0 g x + 2 * x 0 * pd2 0 (pd2 0 g) x -
      4 * x 0 * pd2 1 g x - 2 * ((x 0) ^ 2 - x 1) * pd2 0 (pd2 1 g) x +
      pd2 0 rC x * g x + rC x * pd2 0 g x := by
    dsimp [p]
    rw [pd2_add (da_sub (da_mul (da_cmul 2 hd0) hdgx) (da_mul (da_cmul 2 (da_sub (da_pow hd0 2) hd1)) hdgy))
          (da_mul hdR hdg),
      pd2_sub (da_mul (da_cmul 2 hd0) hdgx) (da_mul (da_cmul 2 (da_sub (da_pow hd0 2) hd1)) hdgy),
      pd2_mul (da_cmul 2 hd0) hdgx, pd2_const_mul 2 hd0,
      pd2_mul (da_cmul 2 (da_sub (da_pow hd0 2) hd1)) hdgy, pd2_const_mul 2 (da_sub (da_pow hd0 2) hd1),
      pd2_sub (da_pow hd0 2) hd1, pd2_pow 2 hd0, pd2_mul hdR hdg, pd2_coord, pd2_coord]
    simp; ring
  have hp1 : pd2 1 p x = 2 * x 0 * pd2 1 (pd2 0 g) x + 2 * pd2 1 g x -
      2 * ((x 0) ^ 2 - x 1) * pd2 1 (pd2 1 g) x + pd2 1 rC x * g x + rC x * pd2 1 g x := by
    dsimp [p]
    rw [pd2_add (da_sub (da_mul (da_cmul 2 hd0) hdgx) (da_mul (da_cmul 2 (da_sub (da_pow hd0 2) hd1)) hdgy))
          (da_mul hdR hdg),
      pd2_sub (da_mul (da_cmul 2 hd0) hdgx) (da_mul (da_cmul 2 (da_sub (da_pow hd0 2) hd1)) hdgy),
      pd2_mul (da_cmul 2 hd0) hdgx, pd2_const_mul 2 hd0,
      pd2_mul (da_cmul 2 (da_sub (da_pow hd0 2) hd1)) hdgy, pd2_const_mul 2 (da_sub (da_pow hd0 2) hd1),
      pd2_sub (da_pow hd0 2) hd1, pd2_pow 2 hd0, pd2_mul hdR hdg, pd2_coord, pd2_coord]
    simp; ring
  have hq0 : pd2 0 q x = 4 * pd2 0 (pd2 0 g) x - 2 * pd2 1 g x - 2 * x 0 * pd2 0 (pd2 1 g) x +
      pd2 0 sC x * g x + sC x * pd2 0 g x := by
    dsimp [q]
    rw [pd2_add (da_sub (da_cmul 4 hdgx) (da_mul (da_cmul 2 hd0) hdgy)) (da_mul hdS hdg),
      pd2_sub (da_cmul 4 hdgx) (da_mul (da_cmul 2 hd0) hdgy),
      pd2_const_mul 4 hdgx, pd2_mul (da_cmul 2 hd0) hdgy, pd2_const_mul 2 hd0,
      pd2_mul hdS hdg, pd2_coord]
    simp; ring
  have hq1 : pd2 1 q x = 4 * pd2 1 (pd2 0 g) x - 2 * x 0 * pd2 1 (pd2 1 g) x +
      pd2 1 sC x * g x + sC x * pd2 1 g x := by
    dsimp [q]
    rw [pd2_add (da_sub (da_cmul 4 hdgx) (da_mul (da_cmul 2 hd0) hdgy)) (da_mul hdS hdg),
      pd2_sub (da_cmul 4 hdgx) (da_mul (da_cmul 2 hd0) hdgy),
      pd2_const_mul 4 hdgx, pd2_mul (da_cmul 2 hd0) hdgy, pd2_const_mul 2 hd0,
      pd2_mul hdS hdg, pd2_coord]
    simp; ring
  have hcomm := pd2_comm O23_isOpen hg hx
  rw [hp0, hp1, hq0, hq1, hr0, hr1, hs0, hs1, hcomm]
  dsimp only [rC, sC, D]
  have hDne' : (x 0) ^ 2 - 2 * x 1 ≠ 0 := hDne
  field_simp [hDne']
  ring

/-- Main Objective 3, Part 2: Explicit `(2, 3)` sharpness witness at `2q = s_2 + 2 + 1 = 6`. -/
theorem isotropic_invertible_witness_23 : IsotropicInvertibleWitness23 := by
  refine ⟨O23, f1_23, f2_23, O23_isOpen, ⟨![2, 1], by dsimp [O23]; norm_num⟩,
    (contDiff_u23.add contDiff_v23).contDiffOn, (contDiff_u23.sub contDiff_v23).contDiffOn,
    ?_, ?_, ?_⟩
  · -- Immersion: (f1_23 + f2_23) / 2 = u23 has Jacobian identity block in coords 0, 1!
    intro x _ u v huv
    have hf1_diff : DifferentiableAt ℝ f1_23 x := (contDiff_u23.add contDiff_v23).differentiable (by simp) x
    have hf2_diff : DifferentiableAt ℝ f2_23 x := (contDiff_u23.sub contDiff_v23).differentiable (by simp) x
    have hu_diff : DifferentiableAt ℝ u23 x := contDiff_u23.differentiable (by simp) x
    have hv_diff : DifferentiableAt ℝ v23 x := contDiff_v23.differentiable (by simp) x
    have hpair_diff : DifferentiableAt ℝ (pairMap f1_23 f2_23) x := by
      refine differentiableAt_pi.mpr fun r => ?_
      change DifferentiableAt ℝ (fun y => if h : r.val < 3 then f1_23 y ⟨r.val, h⟩
        else f2_23 y ⟨r.val - 3, by omega⟩) x
      split_ifs with h
      · exact (differentiableAt_pi.mp hf1_diff) _
      · exact (differentiableAt_pi.mp hf2_diff) _
    have hcomp (w : R 2) (r : Fin 3) :
        fderiv ℝ (pairMap f1_23 f2_23) x w (Fin.castAdd 3 r) = fderiv ℝ f1_23 x w r ∧
        fderiv ℝ (pairMap f1_23 f2_23) x w (Fin.natAdd 3 r) = fderiv ℝ f2_23 x w r := by
      have hpi := fderiv_pi (φ := fun (s : Fin 6) y => pairMap f1_23 f2_23 y s)
        (fun s => (differentiableAt_pi.mp hpair_diff) s)
      have hpi1 := fderiv_pi (φ := fun (s : Fin 3) y => f1_23 y s)
        (fun s => (differentiableAt_pi.mp hf1_diff) s)
      have hpi2 := fderiv_pi (φ := fun (s : Fin 3) y => f2_23 y s)
        (fun s => (differentiableAt_pi.mp hf2_diff) s)
      constructor
      · have h1 := congrFun (congrArg (fun L => L w) hpi) (Fin.castAdd 3 r)
        have h2 := congrFun (congrArg (fun L => L w) hpi1) r
        simp only [ContinuousLinearMap.pi_apply] at h1 h2
        have hfn : (fun y => pairMap f1_23 f2_23 y (Fin.castAdd 3 r)) = fun y => f1_23 y r := by
          funext y; simp [pairMap, Fin.is_lt]
        rw [h1, hfn, ← h2]
      · have h1 := congrFun (congrArg (fun L => L w) hpi) (Fin.natAdd 3 r)
        have h2 := congrFun (congrArg (fun L => L w) hpi2) r
        simp only [ContinuousLinearMap.pi_apply] at h1 h2
        have hfn : (fun y => pairMap f1_23 f2_23 y (Fin.natAdd 3 r)) = fun y => f2_23 y r := by
          funext y
          simp [pairMap]
        rw [h1, hfn, ← h2]
    have hdu (w : R 2) (r : Fin 2) : fderiv ℝ u23 x w ⟨r.val, by omega⟩ = w r := by
      conv_lhs => rw [← basis_sum w]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Fin.sum_univ_two, fderiv_coord_eq_pd2 hu_diff 0, fderiv_coord_eq_pd2 hu_diff 1]
      fin_cases r <;> simp [pd2_u23]
    funext r
    have h1 := congrFun huv (Fin.castAdd 3 ⟨r.val, by omega⟩)
    have h2 := congrFun huv (Fin.natAdd 3 ⟨r.val, by omega⟩)
    rw [(hcomp u _).1, (hcomp v _).1] at h1
    rw [(hcomp u _).2, (hcomp v _).2] at h2
    have hadd (w : R 2) : fderiv ℝ f1_23 x w + fderiv ℝ f2_23 x w = (2 : ℝ) • fderiv ℝ u23 x w := by
      change fderiv ℝ (u23 + v23) x w + fderiv ℝ (u23 - v23) x w = _
      rw [fderiv_add hu_diff hv_diff, fderiv_sub hu_diff hv_diff]
      simp [two_smul]
    have hsum_eq : fderiv ℝ f1_23 x u ⟨r.val, by omega⟩ + fderiv ℝ f2_23 x u ⟨r.val, by omega⟩ =
        fderiv ℝ f1_23 x v ⟨r.val, by omega⟩ + fderiv ℝ f2_23 x v ⟨r.val, by omega⟩ := by
      rw [h1, h2]
    have h2u : (2 : ℝ) * u r = (2 : ℝ) * v r := by
      have ha := congrFun (hadd u) ⟨r.val, by omega⟩
      have hb := congrFun (hadd v) ⟨r.val, by omega⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdu] at ha hb
      linarith
    linarith
  · -- Isotropic: phiSig (splitSig 3) (pairMap f1_23 f2_23) = 0 on O23!
    intro x _
    have hu_diff : DifferentiableAt ℝ u23 x := contDiff_u23.differentiable (by simp) x
    have hv_diff : DifferentiableAt ℝ v23 x := contDiff_v23.differentiable (by simp) x
    have hf1_diff : DifferentiableAt ℝ f1_23 x := hu_diff.add hv_diff
    have hf2_diff : DifferentiableAt ℝ f2_23 x := hu_diff.sub hv_diff
    have hpair_diff : DifferentiableAt ℝ (pairMap f1_23 f2_23) x := by
      refine differentiableAt_pi.mpr fun r => ?_
      change DifferentiableAt ℝ (fun y => if h : r.val < 3 then f1_23 y ⟨r.val, h⟩
        else f2_23 y ⟨r.val - 3, by omega⟩) x
      split_ifs with h
      · exact (differentiableAt_pi.mp hf1_diff) _
      · exact (differentiableAt_pi.mp hf2_diff) _
    have hdp (i : Fin 2) (r : Fin 3) :
        fderiv ℝ (pairMap f1_23 f2_23) x (basisVector i) (Fin.castAdd 3 r) =
          pd2 i (fun y => u23 y r) x + pd2 i (fun y => v23 y r) x ∧
        fderiv ℝ (pairMap f1_23 f2_23) x (basisVector i) (Fin.natAdd 3 r) =
          pd2 i (fun y => u23 y r) x - pd2 i (fun y => v23 y r) x := by
      rw [fderiv_coord_eq_pd2 hpair_diff, fderiv_coord_eq_pd2 hpair_diff]
      have h1 : (fun y => pairMap f1_23 f2_23 y (Fin.castAdd 3 r)) = fun y => u23 y r + v23 y r := by
        funext y; simp [pairMap, f1_23, Fin.is_lt]
      have h2 : (fun y => pairMap f1_23 f2_23 y (Fin.natAdd 3 r)) = fun y => u23 y r - v23 y r := by
        funext y
        simp only [pairMap, f2_23, Fin.val_natAdd, show ¬ (3 + r.val < 3) by omega, ↓reduceDIte,
          Nat.add_sub_cancel_left, Pi.sub_apply]
      rw [h1, h2, pd2_add ((differentiableAt_pi.mp hu_diff) r) ((differentiableAt_pi.mp hv_diff) r),
        pd2_sub ((differentiableAt_pi.mp hu_diff) r) ((differentiableAt_pi.mp hv_diff) r)]
      exact ⟨rfl, rfl⟩
    funext i j
    simp only [phiSig, splitSig, stdSig]
    rw [Fin.sum_univ_add]
    have hs1 : (∑ r : Fin 3, (if (Fin.castAdd 3 r).val < 3 then (1 : ℝ) else -1) *
        fderiv ℝ (pairMap f1_23 f2_23) x (basisVector i) (Fin.castAdd 3 r) *
        fderiv ℝ (pairMap f1_23 f2_23) x (basisVector j) (Fin.castAdd 3 r)) =
        ∑ r : Fin 3, (pd2 i (fun y => u23 y r) x + pd2 i (fun y => v23 y r) x) *
          (pd2 j (fun y => u23 y r) x + pd2 j (fun y => v23 y r) x) :=
      Finset.sum_congr rfl fun r _ => by
        rw [(hdp i r).1, (hdp j r).1]
        simp [Fin.is_lt]
    have hs2 : (∑ r : Fin 3, (if (Fin.natAdd 3 r).val < 3 then (1 : ℝ) else -1) *
        fderiv ℝ (pairMap f1_23 f2_23) x (basisVector i) (Fin.natAdd 3 r) *
        fderiv ℝ (pairMap f1_23 f2_23) x (basisVector j) (Fin.natAdd 3 r)) =
        - ∑ r : Fin 3, (pd2 i (fun y => u23 y r) x - pd2 i (fun y => v23 y r) x) *
          (pd2 j (fun y => u23 y r) x - pd2 j (fun y => v23 y r) x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [(hdp i r).2, (hdp j r).2]
      simp; ring
    rw [hs1, hs2, Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [pd2_u23, pd2_v23] <;> ring
  · -- Explicit smooth differential right inverse `inv` on O23!
    let inv23 : (R 2 → Mat 2) → (R 2 → R 6) := fun h =>
      let f : R 2 → ℝ := fun y => 2 * h y 0 0 - 2 * y 0 * h y 0 1 + ((y 0) ^ 2 - y 1) * h y 1 1
      let D : R 2 → ℝ := fun y => (y 0) ^ 2 - 2 * y 1
      let g : R 2 → ℝ := fun y => (D y / (48 * y 0)) * f y
      let rC : R 2 → ℝ := fun y => 4 * ((y 0) ^ 2 + y 1) / D y
      let sC : R 2 → ℝ := fun y => 12 * y 0 / D y
      let p : R 2 → ℝ := fun y => 2 * y 0 * pd2 0 g y - 2 * ((y 0) ^ 2 - y 1) * pd2 1 g y + rC y * g y
      let q : R 2 → ℝ := fun y => 4 * pd2 0 g y - 2 * y 0 * pd2 1 g y + sC y * g y
      let r2 : R 2 → ℝ := fun y => h y 0 0 - 2 * pd2 0 p y
      let r3 : R 2 → ℝ := fun y => h y 0 1 - pd2 1 p y - pd2 0 q y
      let w : R 2 → ℝ := fun y => (r2 y - y 0 * r3 y) / (2 * ((y 0) ^ 2 - y 1))
      let W22 : R 2 → ℝ := fun y => (y 1 * r3 y - y 0 * r2 y) / (2 * ((y 0) ^ 2 - y 1))
      let W20 : R 2 → ℝ := fun y => p y - y 0 * y 1 * w y - (y 1 + (y 0) ^ 2 / 2) * W22 y
      let W21 : R 2 → ℝ := fun y => q y - ((y 0) ^ 2 / 2 + 2 * y 1) * w y - y 0 * W22 y
      let W1 : R 2 → R 3 := fun y => ![0, 0, w y]
      let W2 : R 2 → R 3 := fun y => ![W20 y, W21 y, W22 y]
      pairMap (fun y => (1 / 2 : ℝ) • (W2 y + W1 y)) (fun y => (1 / 2 : ℝ) • (W1 y - W2 y))
    refine ⟨inv23, fun h hh hsymm => ?_⟩
    -- Smoothness of all intermediate scalar functions on O23
    have hc0 : ContDiffOn ℝ ∞ (fun y : R 2 => y 0) O23 := (contDiff_apply ℝ _ 0).contDiffOn
    have hc1 : ContDiffOn ℝ ∞ (fun y : R 2 => y 1) O23 := (contDiff_apply ℝ _ 1).contDiffOn
    have hhij (a b : Fin 2) : ContDiffOn ℝ ∞ (fun y => h y a b) O23 :=
      (contDiffOn_pi.mp ((contDiffOn_pi.mp hh) a)) b
    let f : R 2 → ℝ := fun y => 2 * h y 0 0 - 2 * y 0 * h y 0 1 + ((y 0) ^ 2 - y 1) * h y 1 1
    let D : R 2 → ℝ := fun y => (y 0) ^ 2 - 2 * y 1
    let g : R 2 → ℝ := fun y => (D y / (48 * y 0)) * f y
    let rC : R 2 → ℝ := fun y => 4 * ((y 0) ^ 2 + y 1) / D y
    let sC : R 2 → ℝ := fun y => 12 * y 0 / D y
    let p : R 2 → ℝ := fun y => 2 * y 0 * pd2 0 g y - 2 * ((y 0) ^ 2 - y 1) * pd2 1 g y + rC y * g y
    let q : R 2 → ℝ := fun y => 4 * pd2 0 g y - 2 * y 0 * pd2 1 g y + sC y * g y
    let r2 : R 2 → ℝ := fun y => h y 0 0 - 2 * pd2 0 p y
    let r3 : R 2 → ℝ := fun y => h y 0 1 - pd2 1 p y - pd2 0 q y
    let w : R 2 → ℝ := fun y => (r2 y - y 0 * r3 y) / (2 * ((y 0) ^ 2 - y 1))
    let W22 : R 2 → ℝ := fun y => (y 1 * r3 y - y 0 * r2 y) / (2 * ((y 0) ^ 2 - y 1))
    let W20 : R 2 → ℝ := fun y => p y - y 0 * y 1 * w y - (y 1 + (y 0) ^ 2 / 2) * W22 y
    let W21 : R 2 → ℝ := fun y => q y - ((y 0) ^ 2 / 2 + 2 * y 1) * w y - y 0 * W22 y
    let W1 : R 2 → R 3 := fun y => ![0, 0, w y]
    let W2 : R 2 → R 3 := fun y => ![W20 y, W21 y, W22 y]
    have hD_sm : ContDiffOn ℝ ∞ D O23 := (hc0.pow 2).sub (contDiffOn_const.mul hc1)
    have hD_ne : ∀ y ∈ O23, D y ≠ 0 := fun y hy => by dsimp [D]; linarith [hy.2.2]
    have hx0_ne : ∀ y ∈ O23, 48 * y 0 ≠ 0 := fun y hy => by linarith [hy.1]
    have hdenom_ne : ∀ y ∈ O23, 2 * ((y 0) ^ 2 - y 1) ≠ 0 := fun y hy => by linarith [hy.2.1, hy.2.2]
    have hf_sm : ContDiffOn ℝ ∞ f O23 :=
      ((contDiffOn_const.mul (hhij 0 0)).sub ((contDiffOn_const.mul hc0).mul (hhij 0 1))).add
        (((hc0.pow 2).sub hc1).mul (hhij 1 1))
    have hg_sm : ContDiffOn ℝ ∞ g O23 :=
      (hD_sm.div (contDiffOn_const.mul hc0) hx0_ne).mul hf_sm
    have hrC_sm : ContDiffOn ℝ ∞ rC O23 :=
      (contDiffOn_const.mul ((hc0.pow 2).add hc1)).div hD_sm hD_ne
    have hsC_sm : ContDiffOn ℝ ∞ sC O23 :=
      (contDiffOn_const.mul hc0).div hD_sm hD_ne
    have hp_sm : ContDiffOn ℝ ∞ p O23 :=
      (((contDiffOn_const.mul hc0).mul (pd2_contDiffOn O23_isOpen 0 hg_sm)).sub
        ((contDiffOn_const.mul ((hc0.pow 2).sub hc1)).mul (pd2_contDiffOn O23_isOpen 1 hg_sm))).add
        (hrC_sm.mul hg_sm)
    have hq_sm : ContDiffOn ℝ ∞ q O23 :=
      ((contDiffOn_const.mul (pd2_contDiffOn O23_isOpen 0 hg_sm)).sub
        ((contDiffOn_const.mul hc0).mul (pd2_contDiffOn O23_isOpen 1 hg_sm))).add
        (hsC_sm.mul hg_sm)
    have hr2_sm : ContDiffOn ℝ ∞ r2 O23 :=
      (hhij 0 0).sub (contDiffOn_const.mul (pd2_contDiffOn O23_isOpen 0 hp_sm))
    have hr3_sm : ContDiffOn ℝ ∞ r3 O23 :=
      ((hhij 0 1).sub (pd2_contDiffOn O23_isOpen 1 hp_sm)).sub (pd2_contDiffOn O23_isOpen 0 hq_sm)
    have hw_sm : ContDiffOn ℝ ∞ w O23 :=
      (hr2_sm.sub (hc0.mul hr3_sm)).div (contDiffOn_const.mul ((hc0.pow 2).sub hc1)) hdenom_ne
    have hW22_sm : ContDiffOn ℝ ∞ W22 O23 :=
      ((hc1.mul hr3_sm).sub (hc0.mul hr2_sm)).div (contDiffOn_const.mul ((hc0.pow 2).sub hc1)) hdenom_ne
    have hW20_sm : ContDiffOn ℝ ∞ W20 O23 :=
      (hp_sm.sub ((hc0.mul hc1).mul hw_sm)).sub ((hc1.add ((hc0.pow 2).div_const 2)).mul hW22_sm)
    have hW21_sm : ContDiffOn ℝ ∞ W21 O23 :=
      (hq_sm.sub ((((hc0.pow 2).div_const 2).add (contDiffOn_const.mul hc1)).mul hw_sm)).sub
        (hc0.mul hW22_sm)
    have hW1_sm : ContDiffOn ℝ ∞ W1 O23 := by
      refine contDiffOn_pi.mpr fun r => ?_
      fin_cases r
      · exact contDiffOn_const
      · exact contDiffOn_const
      · exact hw_sm
    have hW2_sm : ContDiffOn ℝ ∞ W2 O23 := by
      refine contDiffOn_pi.mpr fun r => ?_
      fin_cases r
      · exact hW20_sm
      · exact hW21_sm
      · exact hW22_sm
    have hinv_sm : ContDiffOn ℝ ∞ (inv23 h) O23 := by
      refine contDiffOn_pi.mpr fun s => ?_
      change ContDiffOn ℝ ∞ (fun y => if h : s.val < 3 then
          ((1 / 2 : ℝ) • (W2 y + W1 y)) ⟨s.val, h⟩
        else ((1 / 2 : ℝ) • (W1 y - W2 y)) ⟨s.val - 3, by omega⟩) O23
      split_ifs with hs
      · exact (contDiffOn_pi.mp ((hW2_sm.add hW1_sm).const_smul (1 / 2 : ℝ))) _
      · exact (contDiffOn_pi.mp ((hW1_sm.sub hW2_sm).const_smul (1 / 2 : ℝ))) _
    refine ⟨hinv_sm, fun x hx => ?_⟩
    -- Differentiate the two identities p(y) = ⟨v_x, W1⟩ + ⟨u_x, W2⟩ and q(y) = ⟨v_y, W1⟩ + ⟨u_y, W2⟩!
    have hdp_W : ∀ (i : Fin 2) (r : Fin 3),
        fderiv ℝ (inv23 h) x (basisVector i) (Fin.castAdd 3 r) =
          (pd2 i (fun y => W2 y r) x + pd2 i (fun y => W1 y r) x) / 2 ∧
        fderiv ℝ (inv23 h) x (basisVector i) (Fin.natAdd 3 r) =
          (pd2 i (fun y => W1 y r) x - pd2 i (fun y => W2 y r) x) / 2 := by
      intro i r
      have hinv_diff : DifferentiableAt ℝ (inv23 h) x :=
        ((hinv_sm x hx).contDiffAt (O23_isOpen.mem_nhds hx)).differentiableAt (by simp)
      have hW1_d : DifferentiableAt ℝ (fun y => W1 y r) x :=
        ((contDiffOn_pi.mp hW1_sm r x hx).contDiffAt (O23_isOpen.mem_nhds hx)).differentiableAt (by simp)
      have hW2_d : DifferentiableAt ℝ (fun y => W2 y r) x :=
        ((contDiffOn_pi.mp hW2_sm r x hx).contDiffAt (O23_isOpen.mem_nhds hx)).differentiableAt (by simp)
      rw [fderiv_coord_eq_pd2 hinv_diff, fderiv_coord_eq_pd2 hinv_diff]
      have h1 : (fun y => inv23 h y (Fin.castAdd 3 r)) = fun y => (1 / 2 : ℝ) * (W2 y r + W1 y r) := by
        funext y
        simp only [inv23, pairMap, Fin.val_castAdd, Fin.is_lt, ↓reduceDIte, Pi.smul_apply,
          Pi.add_apply, smul_eq_mul]
        rfl
      have h2 : (fun y => inv23 h y (Fin.natAdd 3 r)) = fun y => (1 / 2 : ℝ) * (W1 y r - W2 y r) := by
        funext y
        simp only [inv23, pairMap, Fin.val_natAdd, show ¬ (3 + r.val < 3) by omega, ↓reduceDIte,
          Nat.add_sub_cancel_left, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        rfl
      rw [h1, h2, pd2_const_mul (1 / 2) (da_add hW2_d hW1_d), pd2_add hW2_d hW1_d,
        pd2_const_mul (1 / 2) (da_sub hW1_d hW2_d), pd2_sub hW1_d hW2_d]
      constructor <;> ring
    have hdp_F : ∀ (i : Fin 2) (r : Fin 3),
        fderiv ℝ (pairMap f1_23 f2_23) x (basisVector i) (Fin.castAdd 3 r) =
          pd2 i (fun y => u23 y r) x + pd2 i (fun y => v23 y r) x ∧
        fderiv ℝ (pairMap f1_23 f2_23) x (basisVector i) (Fin.natAdd 3 r) =
          pd2 i (fun y => u23 y r) x - pd2 i (fun y => v23 y r) x := by
      intro i r
      have hu_diff : DifferentiableAt ℝ u23 x := contDiff_u23.differentiable (by simp) x
      have hv_diff : DifferentiableAt ℝ v23 x := contDiff_v23.differentiable (by simp) x
      have hpair_diff : DifferentiableAt ℝ (pairMap f1_23 f2_23) x := by
        refine differentiableAt_pi.mpr fun s => ?_
        change DifferentiableAt ℝ (fun y => if h : s.val < 3 then f1_23 y ⟨s.val, h⟩
          else f2_23 y ⟨s.val - 3, by omega⟩) x
        split_ifs with hs
        · exact (differentiableAt_pi.mp (hu_diff.add hv_diff)) _
        · exact (differentiableAt_pi.mp (hu_diff.sub hv_diff)) _
      rw [fderiv_coord_eq_pd2 hpair_diff, fderiv_coord_eq_pd2 hpair_diff]
      have h1 : (fun y => pairMap f1_23 f2_23 y (Fin.castAdd 3 r)) = fun y => u23 y r + v23 y r := by
        funext y; simp [pairMap, f1_23, Fin.is_lt]
      have h2 : (fun y => pairMap f1_23 f2_23 y (Fin.natAdd 3 r)) = fun y => u23 y r - v23 y r := by
        funext y
        simp only [pairMap, f2_23, Fin.val_natAdd, show ¬ (3 + r.val < 3) by omega, ↓reduceDIte,
          Nat.add_sub_cancel_left, Pi.sub_apply]
      rw [h1, h2, pd2_add ((differentiableAt_pi.mp hu_diff) r) ((differentiableAt_pi.mp hv_diff) r),
        pd2_sub ((differentiableAt_pi.mp hu_diff) r) ((differentiableAt_pi.mp hv_diff) r)]
      exact ⟨rfl, rfl⟩
    -- Express `variationSig (splitSig 3) (pairMap f1_23 f2_23) (inv23 h) x i j` directly in terms of `(u23, v23, W1, W2)`:
    have hvar_uv (i j : Fin 2) :
        variationSig (splitSig 3) (pairMap f1_23 f2_23) (inv23 h) x i j =
          ∑ r : Fin 3,
            (pd2 i (fun y => u23 y r) x * pd2 j (fun y => W2 y r) x +
             pd2 j (fun y => u23 y r) x * pd2 i (fun y => W2 y r) x +
             pd2 i (fun y => v23 y r) x * pd2 j (fun y => W1 y r) x +
             pd2 j (fun y => v23 y r) x * pd2 i (fun y => W1 y r) x) := by
      simp only [variationSig, splitSig, stdSig]
      rw [Fin.sum_univ_add]
      have hs1 : (∑ r : Fin 3, (if (Fin.castAdd 3 r).val < 3 then (1 : ℝ) else -1) *
          (fderiv ℝ (pairMap f1_23 f2_23) x (basisVector i) (Fin.castAdd 3 r) *
            fderiv ℝ (inv23 h) x (basisVector j) (Fin.castAdd 3 r) +
           fderiv ℝ (pairMap f1_23 f2_23) x (basisVector j) (Fin.castAdd 3 r) *
            fderiv ℝ (inv23 h) x (basisVector i) (Fin.castAdd 3 r))) =
          ∑ r : Fin 3,
            ((pd2 i (fun y => u23 y r) x + pd2 i (fun y => v23 y r) x) *
              ((pd2 j (fun y => W2 y r) x + pd2 j (fun y => W1 y r) x) / 2) +
             (pd2 j (fun y => u23 y r) x + pd2 j (fun y => v23 y r) x) *
              ((pd2 i (fun y => W2 y r) x + pd2 i (fun y => W1 y r) x) / 2)) :=
        Finset.sum_congr rfl fun r _ => by
          rw [(hdp_F i r).1, (hdp_F j r).1, (hdp_W i r).1, (hdp_W j r).1]
          simp [Fin.is_lt]
      have hs2 : (∑ r : Fin 3, (if (Fin.natAdd 3 r).val < 3 then (1 : ℝ) else -1) *
          (fderiv ℝ (pairMap f1_23 f2_23) x (basisVector i) (Fin.natAdd 3 r) *
            fderiv ℝ (inv23 h) x (basisVector j) (Fin.natAdd 3 r) +
           fderiv ℝ (pairMap f1_23 f2_23) x (basisVector j) (Fin.natAdd 3 r) *
            fderiv ℝ (inv23 h) x (basisVector i) (Fin.natAdd 3 r))) =
          ∑ r : Fin 3, -(
            (pd2 i (fun y => u23 y r) x - pd2 i (fun y => v23 y r) x) *
              ((pd2 j (fun y => W1 y r) x - pd2 j (fun y => W2 y r) x) / 2) +
            (pd2 j (fun y => u23 y r) x - pd2 j (fun y => v23 y r) x) *
              ((pd2 i (fun y => W1 y r) x - pd2 i (fun y => W2 y r) x) / 2)) :=
        Finset.sum_congr rfl fun r _ => by
          rw [(hdp_F i r).2, (hdp_F j r).2, (hdp_W i r).2, (hdp_W j r).2]
          simp
      rw [hs1, hs2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    -- Product-rule identities for `pd2 i p x` and `pd2 i q x` directly from `p = W20 + x0*x1*w + (x1 + x0^2/2)*W22`!
    have hd0 : DifferentiableAt ℝ (fun y : R 2 => y 0) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).differentiableAt
    have hd1 : DifferentiableAt ℝ (fun y : R 2 => y 1) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).differentiableAt
    have hdw : DifferentiableAt ℝ w x := ((hw_sm x hx).contDiffAt (O23_isOpen.mem_nhds hx)).differentiableAt (by simp)
    have hdW20 : DifferentiableAt ℝ W20 x := ((hW20_sm x hx).contDiffAt (O23_isOpen.mem_nhds hx)).differentiableAt (by simp)
    have hdW21 : DifferentiableAt ℝ W21 x := ((hW21_sm x hx).contDiffAt (O23_isOpen.mem_nhds hx)).differentiableAt (by simp)
    have hdW22 : DifferentiableAt ℝ W22 x := ((hW22_sm x hx).contDiffAt (O23_isOpen.mem_nhds hx)).differentiableAt (by simp)
    have hp_eq : p = fun y => W20 y + y 0 * y 1 * w y + (y 1 + (y 0) ^ 2 / 2) * W22 y := by
      funext y; dsimp [W20]; ring
    have hq_eq : q = fun y => W21 y + ((y 0) ^ 2 / 2 + 2 * y 1) * w y + y 0 * W22 y := by
      funext y; dsimp [W21]; ring
    have hpd_p (i : Fin 2) :
        pd2 i p x = pd2 i W20 x + x 0 * x 1 * pd2 i w x + (x 1 + (x 0) ^ 2 / 2) * pd2 i W22 x +
          (if i = 0 then x 1 * w x + x 0 * W22 x else x 0 * w x + W22 x) := by
      conv_lhs => rw [hp_eq]
      rw [pd2_add (da_add hdW20 (da_mul (da_mul hd0 hd1) hdw)) (da_mul (da_add hd1 (da_divc 2 (da_pow hd0 2))) hdW22),
        pd2_add hdW20 (da_mul (da_mul hd0 hd1) hdw),
        pd2_mul (da_mul hd0 hd1) hdw, pd2_mul hd0 hd1,
        pd2_mul (da_add hd1 (da_divc 2 (da_pow hd0 2))) hdW22,
        pd2_add hd1 (da_divc 2 (da_pow hd0 2)), pd2_div_const 2 (da_pow hd0 2), pd2_pow 2 hd0,
        pd2_coord, pd2_coord]
      fin_cases i <;> simp <;> ring
    have hpd_q (i : Fin 2) :
        pd2 i q x = pd2 i W21 x + ((x 0) ^ 2 / 2 + 2 * x 1) * pd2 i w x + x 0 * pd2 i W22 x +
          (if i = 0 then x 0 * w x + W22 x else 2 * w x) := by
      conv_lhs => rw [hq_eq]
      rw [pd2_add (da_add hdW21 (da_mul (da_add (da_divc 2 (da_pow hd0 2)) (da_cmul 2 hd1)) hdw)) (da_mul hd0 hdW22),
        pd2_add hdW21 (da_mul (da_add (da_divc 2 (da_pow hd0 2)) (da_cmul 2 hd1)) hdw),
        pd2_mul (da_add (da_divc 2 (da_pow hd0 2)) (da_cmul 2 hd1)) hdw,
        pd2_add (da_divc 2 (da_pow hd0 2)) (da_cmul 2 hd1),
        pd2_div_const 2 (da_pow hd0 2), pd2_pow 2 hd0, pd2_const_mul 2 hd1,
        pd2_mul hd0 hdW22, pd2_coord, pd2_coord]
      fin_cases i <;> simp <;> ring
    -- Algebraic identities for w, W22, and the commutator identity on O23!
    have hxy_ne : (x 0) ^ 2 - x 1 ≠ 0 := by linarith [hx.2.1, hx.2.2]
    have hx0_ne' : x 0 ≠ 0 := by linarith [hx.1]
    have hD_ne' : D x ≠ 0 := hD_ne x hx
    have hcomm_pq : 4 * pd2 0 p x - 2 * x 0 * (pd2 1 p x + pd2 0 q x) + 2 * ((x 0) ^ 2 - x 1) * pd2 1 q x = f x := by
      have hid := pq23_identity hg_sm hx
      have hfg : 48 * x 0 / D x * g x = f x := by
        dsimp only [g]
        field_simp [hD_ne', hx0_ne']
      exact hid.trans hfg
    have hW1_0 (i : Fin 2) : pd2 i (fun y => W1 y 0) x = 0 := pd2_const 0 i x
    have hW1_1 (i : Fin 2) : pd2 i (fun y => W1 y 1) x = 0 := pd2_const 0 i x
    have hW1_2 (i : Fin 2) : pd2 i (fun y => W1 y 2) x = pd2 i w x := rfl
    have hW2_0 (i : Fin 2) : pd2 i (fun y => W2 y 0) x = pd2 i W20 x := rfl
    have hW2_1 (i : Fin 2) : pd2 i (fun y => W2 y 1) x = pd2 i W21 x := rfl
    have hW2_2 (i : Fin 2) : pd2 i (fun y => W2 y 2) x = pd2 i W22 x := rfl
    funext i j
    rw [hvar_uv i j, Fin.sum_univ_three]
    have hp0 := hpd_p 0; have hp1 := hpd_p 1
    have hq0 := hpd_q 0; have hq1 := hpd_q 1
    simp only [ite_true, ite_false, Fin.isValue, one_ne_zero] at hp0 hp1 hq0 hq1
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, pd2_u23, pd2_v23, hW1_0, hW1_1, hW1_2, hW2_0, hW2_1, hW2_2]
    · have hw_eq : x 1 * w x + x 0 * W22 x = -r2 x / 2 := by
        dsimp only [w, W22]; field_simp [hxy_ne]; ring
      dsimp only [r2] at hw_eq
      linarith
    · have hw_eq : x 0 * w x + W22 x = -r3 x / 2 := by
        dsimp only [w, W22]; field_simp [hxy_ne]; ring
      dsimp only [r3] at hw_eq
      linarith
    · rw [hsymm x hx 1 0]
      have hw_eq : x 0 * w x + W22 x = -r3 x / 2 := by
        dsimp only [w, W22]; field_simp [hxy_ne]; ring
      dsimp only [r3] at hw_eq
      linarith
    · have hw_eq : 4 * w x = 2 * pd2 1 q x - h x 1 1 := by
        dsimp only [w, r2, r3]
        dsimp only [f] at hcomm_pq
        have hnum : (h x 0 0 - 2 * pd2 0 p x - x 0 * (h x 0 1 - pd2 1 p x - pd2 0 q x)) * 2 =
            ((x 0) ^ 2 - x 1) * (2 * pd2 1 q x - h x 1 1) := by linarith
        field_simp [hxy_ne]
        linarith
      linarith

end Witness23

/-! ### 3. Global congruence rigidity and C⁰-density obstruction at `q = n` -/

section EqualMetricAtN

/-- Local Euclidean isometry on a convex open ball in `R n` is an orthogonal affine map. -/
private lemma local_euclid_isometry_affine {n : ℕ} {B : Set (R n)} (hBopen : IsOpen B)
    (hBconv : Convex ℝ B) {x₀ : R n} (hx₀ : x₀ ∈ B)
    {F : R n → R n} (hF : ContDiffOn ℝ ∞ F B)
    (hiso : ∀ y ∈ B, ∀ i j : Fin n,
      ∑ k : Fin n, fderiv ℝ F y (basisVector i) k * fderiv ℝ F y (basisVector j) k =
        if i = j then 1 else 0) :
    ∃ (O : Matrix (Fin n) (Fin n) ℝ) (c : R n),
      Oᵀ * O = 1 ∧ ∀ y ∈ B, F y = O *ᵥ y + c := by
  -- Step 1: Differentiate ⟨∂_i F, ∂_j F⟩ = δ_{ij} along ∂_l and apply Koszul identity ⇒ D²F = 0 on B!
  have hD2_zero : ∀ y ∈ B, fderiv ℝ (fderiv ℝ F) y = 0 := by
    intro y hy
    have hFy : ContDiffAt ℝ ∞ F y := (hF y hy).contDiffAt (hBopen.mem_nhds hy)
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ F) y := hFy.fderiv_right (by simp)
    have hsymm : ∀ u v, fderiv ℝ (fderiv ℝ F) y u v = fderiv ℝ (fderiv ℝ F) y v u :=
      hFy.isSymmSndFDerivAt (by simp)
    have hE (i j l : Fin n) :
        ∑ k : Fin n, (fderiv ℝ (fderiv ℝ F) y (basisVector l) (basisVector i) k *
            fderiv ℝ F y (basisVector j) k +
          fderiv ℝ F y (basisVector i) k *
            fderiv ℝ (fderiv ℝ F) y (basisVector l) (basisVector j) k) = 0 := by
      have hconst : (fun z => ∑ k : Fin n, fderiv ℝ F z (basisVector i) k * fderiv ℝ F z (basisVector j) k) =ᶠ[𝓝 y]
          fun _ => if i = j then (1 : ℝ) else 0 := by
        filter_upwards [hBopen.eventually_mem hy] with z hz
        exact hiso z hz i j
      have h0 : fderiv ℝ (fun z => ∑ k : Fin n, fderiv ℝ F z (basisVector i) k * fderiv ℝ F z (basisVector j) k) y
          (basisVector l) = 0 := by
        rw [hconst.fderiv_eq]; simp
      have hdiff_c (a : Fin n) (k : Fin n) :
          DifferentiableAt ℝ (fun z => fderiv ℝ F z (basisVector a) k) y :=
        ((contDiffAt_pi.mp (hfd.clm_apply contDiffAt_const)) k).differentiableAt (by simp)
      have hfd_c (a : Fin n) (k : Fin n) :
          fderiv ℝ (fun z => fderiv ℝ F z (basisVector a) k) y (basisVector l) =
            fderiv ℝ (fderiv ℝ F) y (basisVector l) (basisVector a) k := by
        have h1 : fderiv ℝ (fun z => fderiv ℝ F z (basisVector a)) y (basisVector l) =
            fderiv ℝ (fderiv ℝ F) y (basisVector l) (basisVector a) := by
          rw [fderiv_clm_apply (hfd.differentiableAt (by simp)) (differentiableAt_const _)]
          simp
        have hpi := fderiv_pi (φ := fun (s : Fin n) z => fderiv ℝ F z (basisVector a) s)
          (fun s => hdiff_c a s)
        have h2 := congrFun (congrArg (fun L => L (basisVector l)) hpi) k
        rw [h1] at h2
        simpa [ContinuousLinearMap.pi_apply] using h2.symm
      have hdiff_prod (k : Fin n) :
          DifferentiableAt ℝ (fun z => fderiv ℝ F z (basisVector i) k * fderiv ℝ F z (basisVector j) k) y :=
        (hdiff_c i k).mul (hdiff_c j k)
      rw [← h0, fderiv_fun_sum (fun k _ => hdiff_prod k),
        show (∑ k : Fin n, fderiv ℝ (fun z => fderiv ℝ F z (basisVector i) k * fderiv ℝ F z (basisVector j) k) y) (basisVector l) =
          ∑ k : Fin n, fderiv ℝ (fun z => fderiv ℝ F z (basisVector i) k * fderiv ℝ F z (basisVector j) k) y (basisVector l) from
          map_sum (ContinuousLinearMap.apply ℝ ℝ (basisVector l)) _ _]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [fderiv_fun_mul (hdiff_c i k) (hdiff_c j k)]
      change _ = fderiv ℝ F y (basisVector i) k * fderiv ℝ (fun z => fderiv ℝ F z (basisVector j) k) y (basisVector l) +
        fderiv ℝ F y (basisVector j) k * fderiv ℝ (fun z => fderiv ℝ F z (basisVector i) k) y (basisVector l)
      rw [hfd_c, hfd_c]
      ring
    -- Koszul identity: E(i, j, l) + E(i, l, j) - E(j, l, i) = 2 ⟨D²F(e_i, e_j), ∂_l F⟩ = 0!
    have horth (i j l : Fin n) :
        ∑ k : Fin n, fderiv ℝ (fderiv ℝ F) y (basisVector i) (basisVector j) k *
          fderiv ℝ F y (basisVector l) k = 0 := by
      have e1 := hE j l i
      have e2 := hE i l j
      have e3 := hE i j l
      have h1 : ∀ k, fderiv ℝ (fderiv ℝ F) y (basisVector j) (basisVector i) k =
          fderiv ℝ (fderiv ℝ F) y (basisVector i) (basisVector j) k :=
        fun k => congrFun (hsymm (basisVector j) (basisVector i)) k
      have h2 : ∀ k, fderiv ℝ (fderiv ℝ F) y (basisVector l) (basisVector i) k =
          fderiv ℝ (fderiv ℝ F) y (basisVector i) (basisVector l) k :=
        fun k => congrFun (hsymm (basisVector l) (basisVector i)) k
      have h3 : ∀ k, fderiv ℝ (fderiv ℝ F) y (basisVector l) (basisVector j) k =
          fderiv ℝ (fderiv ℝ F) y (basisVector j) (basisVector l) k :=
        fun k => congrFun (hsymm (basisVector l) (basisVector j)) k
      have hcomb : 2 * (∑ k : Fin n, fderiv ℝ (fderiv ℝ F) y (basisVector i) (basisVector j) k *
            fderiv ℝ F y (basisVector l) k) =
          (∑ k : Fin n, (fderiv ℝ (fderiv ℝ F) y (basisVector i) (basisVector j) k * fderiv ℝ F y (basisVector l) k +
              fderiv ℝ F y (basisVector j) k * fderiv ℝ (fderiv ℝ F) y (basisVector i) (basisVector l) k)) +
          (∑ k : Fin n, (fderiv ℝ (fderiv ℝ F) y (basisVector j) (basisVector i) k * fderiv ℝ F y (basisVector l) k +
              fderiv ℝ F y (basisVector i) k * fderiv ℝ (fderiv ℝ F) y (basisVector j) (basisVector l) k)) -
          (∑ k : Fin n, (fderiv ℝ (fderiv ℝ F) y (basisVector l) (basisVector i) k * fderiv ℝ F y (basisVector j) k +
              fderiv ℝ F y (basisVector i) k * fderiv ℝ (fderiv ℝ F) y (basisVector l) (basisVector j) k)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [h1 k, h2 k, h3 k]; ring
      linarith
    -- Since the columns `fderiv ℝ F y (basisVector l)` form an orthogonal matrix M (Mᵀ M = 1),
    -- `vᵀ M = 0 ⇒ v = 0`!
    let M : Matrix (Fin n) (Fin n) ℝ := fun k l => fderiv ℝ F y (basisVector l) k
    have hMorth : Mᵀ * M = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [M]
      exact hiso y hy i j
    have hMright : M * Mᵀ = 1 := mul_eq_one_comm.mp hMorth
    have hbasis_zero (i j : Fin n) : fderiv ℝ (fderiv ℝ F) y (basisVector i) (basisVector j) = 0 := by
      let v : R n := fderiv ℝ (fderiv ℝ F) y (basisVector i) (basisVector j)
      have hMv : Mᵀ *ᵥ v = 0 := by
        funext l
        change ∑ k : Fin n, M k l * v k = 0
        simp only [M, v]
        simpa [mul_comm] using horth i j l
      have hv0 : v = 0 := by
        calc v = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
          _ = (M * Mᵀ) *ᵥ v := by rw [hMright]
          _ = M *ᵥ (Mᵀ *ᵥ v) := (Matrix.mulVec_mulVec v M Mᵀ).symm
          _ = 0 := by rw [hMv, Matrix.mulVec_zero]
      exact hv0
    ext u v
    conv_lhs => rw [← basis_sum u, ← basis_sum v]
    simp [map_sum, map_smul, hbasis_zero]
  -- Step 2: `fderiv ℝ F` is constant on the convex open set B!
  have hDF_const : ∀ y ∈ B, fderiv ℝ F y = fderiv ℝ F x₀ := by
    have hdiff : DifferentiableOn ℝ (fderiv ℝ F) B := fun y hy =>
      ((((hF y hy).contDiffAt (hBopen.mem_nhds hy)).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).differentiableWithinAt
    intro y hy
    exact hBconv.is_const_of_fderivWithin_eq_zero hdiff (fun z hz => by
      rw [fderivWithin_of_isOpen hBopen hz]; exact hD2_zero z hz) hy hx₀
  -- Step 3: Set O := matrix of fderiv ℝ F x₀, then F y - O *ᵥ y has zero derivative on B!
  let L₀ : R n →L[ℝ] R n := fderiv ℝ F x₀
  let O : Matrix (Fin n) (Fin n) ℝ := fun k j => L₀ (basisVector j) k
  have hO_apply (v : R n) : O *ᵥ v = L₀ v := by
    funext k
    conv_rhs => rw [← basis_sum v]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, O]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hO_orth : Oᵀ * O = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [O, L₀]
    exact hiso x₀ hx₀ i j
  let G : R n → R n := fun y => F y - L₀ y
  have hG_const : ∀ y ∈ B, G y = G x₀ := by
    have hGdiff : DifferentiableOn ℝ G B := fun y hy =>
      (((hF y hy).contDiffAt (hBopen.mem_nhds hy)).differentiableAt (by simp) |>.sub
        L₀.differentiableAt).differentiableWithinAt
    intro y hy
    exact hBconv.is_const_of_fderivWithin_eq_zero hGdiff (fun z hz => by
      rw [fderivWithin_of_isOpen hBopen hz]
      have hFz : DifferentiableAt ℝ F z := ((hF z hz).contDiffAt (hBopen.mem_nhds hz)).differentiableAt (by simp)
      change fderiv ℝ (fun w => F w - L₀ w) z = 0
      rw [fderiv_fun_sub hFz L₀.differentiableAt, L₀.fderiv, hDF_const z hz, sub_self]) hy hx₀
  refine ⟨O, G x₀, hO_orth, fun y hy => ?_⟩
  rw [hO_apply, ← hG_const y hy]
  simp [G]

/-- Main Objective 3, Part 3: Global congruence rigidity and C⁰-density disproof at `q = n`. -/
theorem equal_metric_immersion_obstruction_at_n : EqualMetricImmersionObstructionAtN := by
  intro n hn M _ _ _ _ _ _
  have hcongr : ∀ f₁ f₂ : M → R n, SmoothMap n f₁ → SmoothMap n f₂ →
      Immersion n (pairMap f₁ f₂) → EqualMetric (n := n) f₁ f₂ →
      ∃ (O : Matrix (Fin n) (Fin n) ℝ) (c : R n),
        Oᵀ * O = 1 ∧ ∀ p : M, f₂ p = O *ᵥ f₁ p + c := by
    intro f₁ f₂ hf₁ hf₂ himm heq
    -- First show `f₁` is an immersion!
    have hf1_imm : ∀ (c : Chart n M), ∀ x ∈ c.val.target, Function.Injective (fderiv ℝ (localMap f₁ c) x) := by
      intro c x hx
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hmet_eq : metric f₁ c x = metric f₂ c x := heq c hx
      have hnorm_sq (f : M → R n) (hf : SmoothMap n f) :
          ∑ r : Fin n, (fderiv ℝ (localMap f c) x v r) ^ 2 =
            ∑ i : Fin n, ∑ j : Fin n, v i * v j * metric f c x i j := by
        have hpart (r : Fin n) :
            fderiv ℝ (localMap f c) x v r = ∑ i : Fin n, v i * partialMap f c x i r := by
          conv_lhs => rw [← basis_sum v]
          simp [map_sum, map_smul, partialMap]
        simp_rw [hpart, sq]
        have hinner (r : Fin n) :
            (∑ i : Fin n, v i * partialMap f c x i r) * (∑ j : Fin n, v j * partialMap f c x j r) =
            ∑ i : Fin n, ∑ j : Fin n, v i * v j * (partialMap f c x i r * partialMap f c x j r) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        simp_rw [hinner]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [metric, Finset.mul_sum]
      have hf2v_sq : ∑ r : Fin n, (fderiv ℝ (localMap f₂ c) x v r) ^ 2 = 0 := by
        rw [hnorm_sq f₂ hf₂, ← hmet_eq, ← hnorm_sq f₁ hf₁, hv]
        simp
      have hf2v : fderiv ℝ (localMap f₂ c) x v = 0 := by
        funext r
        have hle : (fderiv ℝ (localMap f₂ c) x v r) ^ 2 ≤
            ∑ s : Fin n, (fderiv ℝ (localMap f₂ c) x v s) ^ 2 :=
          Finset.single_le_sum (fun s _ => sq_nonneg _) (Finset.mem_univ r)
        have hsq0 : (fderiv ℝ (localMap f₂ c) x v r) ^ 2 = 0 :=
          le_antisymm (hf2v_sq ▸ hle) (sq_nonneg _)
        exact sq_eq_zero_iff.mp hsq0
      have hpair_zero : fderiv ℝ (localMap (pairMap f₁ f₂) c) x v = 0 := by
        have hd1 := (patch_of_map hf₁ c ⟨x, hx⟩).differentiableAt (by simp)
        have hd2 := (patch_of_map hf₂ c ⟨x, hx⟩).differentiableAt (by simp)
        have hpi := fderiv_pi (φ := fun (s : Fin (n + n)) y => localMap (pairMap f₁ f₂) c y s) (fun s => by
          change DifferentiableAt ℝ (fun y => if h : s.val < n then localMap f₁ c y ⟨s.val, h⟩
            else localMap f₂ c y ⟨s.val - n, by omega⟩) x
          split_ifs with h
          · exact (differentiableAt_pi.mp hd1) _
          · exact (differentiableAt_pi.mp hd2) _)
        funext s
        have hs := congrFun (congrArg (fun L => L v) hpi) s
        simp only [ContinuousLinearMap.pi_apply, Pi.zero_apply] at hs ⊢
        rw [hs]
        change fderiv ℝ (fun y => if h : s.val < n then localMap f₁ c y ⟨s.val, h⟩
          else localMap f₂ c y ⟨s.val - n, by omega⟩) x v = 0
        split_ifs with h
        · have hpi1 := fderiv_pi (φ := fun (r : Fin n) y => localMap f₁ c y r)
            (fun r => (differentiableAt_pi.mp hd1) r)
          have h1 := congrFun (congrArg (fun L => L v) hpi1) ⟨s.val, h⟩
          simpa [hv, ContinuousLinearMap.pi_apply] using h1.symm
        · have hpi2 := fderiv_pi (φ := fun (r : Fin n) y => localMap f₂ c y r)
            (fun r => (differentiableAt_pi.mp hd2) r)
          have h2 := congrFun (congrArg (fun L => L v) hpi2) ⟨s.val - n, by omega⟩
          simpa [hf2v, ContinuousLinearMap.pi_apply] using h2.symm
      exact (injective_iff_map_eq_zero _).mp (himm.2 c x hx) v hpair_zero
    -- Step 2: Every point `p : M` has an open neighborhood `U_p` where `f₂ = O_p *ᵥ f₁ + c_p` (`O_pᵀ * O_p = 1`).
    have hlocal_congr : ∀ p : M, ∃ (U : Set M) (O : Matrix (Fin n) (Fin n) ℝ) (c : R n),
        IsOpen U ∧ p ∈ U ∧ Oᵀ * O = 1 ∧ ∀ q ∈ U, f₂ q = O *ᵥ f₁ q + c := by
      intro p
      let ch : Chart n M := ⟨chartAt (R n) p, chart_mem_atlas _ _⟩
      have hp_src : p ∈ ch.val.source := mem_chart_source _ _
      have hx₀ : ch.val p ∈ ch.val.target := ch.val.map_source hp_src
      let x₀ := ch.val p
      have hf1_at : ContDiffAt ℝ ∞ (localMap f₁ ch) x₀ := patch_of_map hf₁ ch ⟨x₀, hx₀⟩
      have hinj : Function.Injective (fderiv ℝ (localMap f₁ ch) x₀) := hf1_imm ch x₀ hx₀
      have hbij : Function.Bijective (fderiv ℝ (localMap f₁ ch) x₀) :=
        ⟨hinj, LinearMap.surjective_of_injective (f := (fderiv ℝ (localMap f₁ ch) x₀).toLinearMap) hinj⟩
      let L_equiv : R n ≃L[ℝ] R n :=
        (LinearEquiv.ofBijective (fderiv ℝ (localMap f₁ ch) x₀).toLinearMap hbij).toContinuousLinearEquiv
      have hL_eq : (L_equiv : R n →L[ℝ] R n) = fderiv ℝ (localMap f₁ ch) x₀ := by ext v; rfl
      have hfd : HasFDerivAt (localMap f₁ ch) (L_equiv : R n →L[ℝ] R n) x₀ := by
        rw [hL_eq]; exact (hf1_at.differentiableAt (by simp)).hasFDerivAt
      let φ := hf1_at.toOpenPartialHomeomorph (localMap f₁ ch) hfd (by simp)
      have hφ_tgt : localMap f₁ ch x₀ ∈ φ.target :=
        hf1_at.image_mem_toOpenPartialHomeomorph_target hfd (by simp)
      have hφ_open : IsOpen (φ.target ∩ φ.symm ⁻¹' ch.val.target) :=
        φ.symm.isOpen_inter_preimage ch.val.open_target
      have hφ_mem : localMap f₁ ch x₀ ∈ φ.target ∩ φ.symm ⁻¹' ch.val.target := by
        refine ⟨hφ_tgt, ?_⟩
        change φ.symm (localMap f₁ ch x₀) ∈ ch.val.target
        have hleft := φ.left_inv (hf1_at.mem_toOpenPartialHomeomorph_source hfd (by simp))
        change φ.symm (φ x₀) ∈ ch.val.target
        rwa [hleft]
      obtain ⟨r, hrpos, hrsub⟩ := Metric.isOpen_iff.mp hφ_open (localMap f₁ ch x₀) hφ_mem
      let B : Set (R n) := Metric.ball (localMap f₁ ch x₀) r
      have hφ_symm_sm : ∀ y ∈ B, ContDiffAt ℝ ∞ φ.symm y := by
        intro y hy
        have hy1 := hrsub hy
        have hf1_y : ContDiffAt ℝ ∞ (localMap f₁ ch) (φ.symm y) := patch_of_map hf₁ ch ⟨φ.symm y, hy1.2⟩
        have hinj_y : Function.Injective (fderiv ℝ (localMap f₁ ch) (φ.symm y)) :=
          hf1_imm ch (φ.symm y) hy1.2
        have hbij_y : Function.Bijective (fderiv ℝ (localMap f₁ ch) (φ.symm y)) :=
          ⟨hinj_y, LinearMap.surjective_of_injective (f := (fderiv ℝ (localMap f₁ ch) (φ.symm y)).toLinearMap) hinj_y⟩
        let Ly : R n ≃L[ℝ] R n :=
          (LinearEquiv.ofBijective (fderiv ℝ (localMap f₁ ch) (φ.symm y)).toLinearMap hbij_y).toContinuousLinearEquiv
        have hLy : (Ly : R n →L[ℝ] R n) = fderiv ℝ (localMap f₁ ch) (φ.symm y) := by ext v; rfl
        have hfd_y : HasFDerivAt (localMap f₁ ch) (Ly : R n →L[ℝ] R n) (φ.symm y) := by
          rw [hLy]; exact (hf1_y.differentiableAt (by simp)).hasFDerivAt
        exact φ.contDiffAt_symm hy1.1 hfd_y hf1_y
      let F : R n → R n := (localMap f₂ ch) ∘ φ.symm
      have hF_sm : ContDiffOn ℝ ∞ F B := fun y hy => by
        have hy1 := hrsub hy
        exact ((patch_of_map hf₂ ch ⟨φ.symm y, hy1.2⟩).comp y (hφ_symm_sm y hy)).contDiffWithinAt
      have hF_iso : ∀ y ∈ B, ∀ i j : Fin n,
          ∑ k : Fin n, fderiv ℝ F y (basisVector i) k * fderiv ℝ F y (basisVector j) k =
            if i = j then 1 else 0 := by
        intro y hy i j
        have hy1 := hrsub hy
        have hφ_right : (localMap f₁ ch) ∘ φ.symm =ᶠ[𝓝 y] id := by
          filter_upwards [φ.open_target.eventually_mem hy1.1] with z hz
          exact φ.right_inv hz
        have hdiff_symm : DifferentiableAt ℝ φ.symm y := (hφ_symm_sm y hy).differentiableAt (by simp)
        have hdiff_f1 : DifferentiableAt ℝ (localMap f₁ ch) (φ.symm y) :=
          (patch_of_map hf₁ ch ⟨φ.symm y, hy1.2⟩).differentiableAt (by simp)
        have hdiff_f2 : DifferentiableAt ℝ (localMap f₂ ch) (φ.symm y) :=
          (patch_of_map hf₂ ch ⟨φ.symm y, hy1.2⟩).differentiableAt (by simp)
        have hid_fd := hφ_right.fderiv_eq (𝕜 := ℝ)
        rw [fderiv_comp y hdiff_f1 hdiff_symm, fderiv_id] at hid_fd
        have hcomp_val (l : Fin n) :
            fderiv ℝ (localMap f₁ ch) (φ.symm y) (fderiv ℝ φ.symm y (basisVector l)) = basisVector l :=
          DFunLike.congr_fun hid_fd (basisVector l)
        have hF_fd (l : Fin n) :
            fderiv ℝ F y (basisVector l) = fderiv ℝ (localMap f₂ ch) (φ.symm y) (fderiv ℝ φ.symm y (basisVector l)) := by
          unfold F
          rw [fderiv_comp y hdiff_f2 hdiff_symm]; rfl
        -- By EqualMetric at `φ.symm y ∈ ch.val.target`, `⟨df₂ u, df₂ v⟩ = ⟨df₁ u, df₁ v⟩` for all u, v!
        have hbilin (u v : R n) :
            ∑ k : Fin n, fderiv ℝ (localMap f₂ ch) (φ.symm y) u k * fderiv ℝ (localMap f₂ ch) (φ.symm y) v k =
            ∑ k : Fin n, fderiv ℝ (localMap f₁ ch) (φ.symm y) u k * fderiv ℝ (localMap f₁ ch) (φ.symm y) v k := by
          have hexp (f : M → R n) (w : R n) (k : Fin n) :
              fderiv ℝ (localMap f ch) (φ.symm y) w k = ∑ a : Fin n, w a * partialMap f ch (φ.symm y) a k := by
            conv_lhs => rw [← basis_sum w]
            simp [map_sum, map_smul, partialMap]
          have hform (f : M → R n) :
              ∑ k : Fin n, fderiv ℝ (localMap f ch) (φ.symm y) u k * fderiv ℝ (localMap f ch) (φ.symm y) v k =
              ∑ a : Fin n, ∑ b : Fin n, u a * v b * metric f ch (φ.symm y) a b := by
            simp_rw [hexp]
            have hinner (k : Fin n) :
                (∑ a : Fin n, u a * partialMap f ch (φ.symm y) a k) *
                  (∑ b : Fin n, v b * partialMap f ch (φ.symm y) b k) =
                ∑ a : Fin n, ∑ b : Fin n, u a * v b * (partialMap f ch (φ.symm y) a k * partialMap f ch (φ.symm y) b k) := by
              simp only [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
            simp_rw [hinner]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            simp only [metric, Finset.mul_sum]
          rw [hform f₂, hform f₁, heq ch hy1.2]
        rw [hF_fd i, hF_fd j, hbilin, hcomp_val i, hcomp_val j]
        by_cases hij : i = j
        · subst hij
          rw [Finset.sum_eq_single i]
          · simp [basisVector]
          · intro k _ hki; simp [basisVector, hki]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        · simp only [hij, ↓reduceIte]
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hki : k = i
          · subst hki; simp [basisVector, hij]
          · simp [basisVector, hki]
      obtain ⟨O, c₀, hOorth, hFaff⟩ := local_euclid_isometry_affine Metric.isOpen_ball
        (convex_ball _ _) (Metric.mem_ball_self hrpos) hF_sm hF_iso
      -- Pull back B to an open neighborhood U of p in M!
      let U : Set M := ch.val.source ∩ ch.val ⁻¹' (φ.source ∩ localMap f₁ ch ⁻¹' B)
      have hUopen : IsOpen U := by
        have hcont : ContinuousOn (localMap f₁ ch) ch.val.target := (hf₁ ch).continuousOn
        have hopen_t : IsOpen (ch.val.target ∩ (φ.source ∩ localMap f₁ ch ⁻¹' B)) := by
          have h1 : IsOpen (ch.val.target ∩ localMap f₁ ch ⁻¹' B) :=
            hcont.isOpen_inter_preimage ch.val.open_target Metric.isOpen_ball
          have heqU : ch.val.target ∩ (φ.source ∩ localMap f₁ ch ⁻¹' B) =
              φ.source ∩ (ch.val.target ∩ localMap f₁ ch ⁻¹' B) := by
            ext z; simp only [mem_inter_iff]; tauto
          rw [heqU]
          exact φ.open_source.inter h1
        have heqU' : U = ch.val.source ∩ ch.val ⁻¹' (ch.val.target ∩ (φ.source ∩ localMap f₁ ch ⁻¹' B)) := by
          ext q; constructor
          · rintro ⟨hq, h1, h2⟩; exact ⟨hq, ch.val.map_source hq, h1, h2⟩
          · rintro ⟨hq, _, h1, h2⟩; exact ⟨hq, h1, h2⟩
        rw [heqU']
        exact ch.val.isOpen_inter_preimage hopen_t
      have hpU : p ∈ U := ⟨hp_src, hf1_at.mem_toOpenPartialHomeomorph_source hfd (by simp), Metric.mem_ball_self hrpos⟩
      refine ⟨U, O, c₀, hUopen, hpU, hOorth, fun q hq => ?_⟩
      have hqB : localMap f₁ ch (ch.val q) ∈ B := hq.2.2
      have h1 := hFaff (localMap f₁ ch (ch.val q)) hqB
      have hφl : φ.symm (localMap f₁ ch (ch.val q)) = ch.val q := by
        change φ.symm (φ (ch.val q)) = ch.val q
        exact φ.left_inv hq.2.1
      have hf1q : localMap f₁ ch (ch.val q) = f₁ q := congrArg f₁ (ch.val.left_inv hq.1)
      have hf2q : F (localMap f₁ ch (ch.val q)) = f₂ q := by
        change localMap f₂ ch (φ.symm (localMap f₁ ch (ch.val q))) = f₂ q
        rw [hφl]
        simp only [localMap, Function.comp_apply, ch.val.left_inv hq.1]
      rwa [hf2q, hf1q] at h1
    -- Step 3: Globalize via connectedness of M!
    obtain ⟨p₀⟩ : Nonempty M := inferInstance
    obtain ⟨U₀, O₀, c₀, hU₀open, hp₀U₀, hO₀orth, hU₀eq⟩ := hlocal_congr p₀
    let S : Set M := {q : M | ∃ U, IsOpen U ∧ q ∈ U ∧ ∀ z ∈ U, f₂ z = O₀ *ᵥ f₁ z + c₀}
    have hSopen : IsOpen S := isOpen_iff_mem_nhds.mpr fun q ⟨U, hUopen, hqU, hUeq⟩ =>
      Filter.mem_of_superset (hUopen.mem_nhds hqU) fun z hz => ⟨U, hUopen, hz, hUeq⟩
    have hSclosed : IsClosed S := by
      rw [← isOpen_compl_iff]
      refine isOpen_iff_mem_nhds.mpr fun q hqnotS => ?_
      obtain ⟨Uq, Oq, cq, hUq_open, hqUq, _, hUq_eq⟩ := hlocal_congr q
      refine Filter.mem_of_superset (hUq_open.mem_nhds hqUq) fun z hz hzS => hqnotS ?_
      obtain ⟨Uz, hUz_open, hzUz, hUz_eq⟩ := hzS
      -- On the nonempty open neighborhood `Uq ∩ Uz` of `z`, `Oq *ᵥ f₁ + cq = O₀ *ᵥ f₁ + c₀`!
      -- Differentiating in a chart at `z` and using surjectivity of `df₁(z)` gives `Oq = O₀`, then `cq = c₀`!
      let ch : Chart n M := ⟨chartAt (R n) z, chart_mem_atlas _ _⟩
      have hz_src : z ∈ ch.val.source := mem_chart_source _ _
      have hz_tgt : ch.val z ∈ ch.val.target := ch.val.map_source hz_src
      have hev : (fun y => Oq *ᵥ localMap f₁ ch y + cq) =ᶠ[𝓝 (ch.val z)]
          (fun y => O₀ *ᵥ localMap f₁ ch y + c₀) := by
        have hopen_int : IsOpen (ch.val.target ∩ ch.val.symm ⁻¹' (Uq ∩ Uz)) :=
          ch.val.symm.isOpen_inter_preimage (hUq_open.inter hUz_open)
        have hmem_int : ch.val z ∈ ch.val.target ∩ ch.val.symm ⁻¹' (Uq ∩ Uz) := by
          refine ⟨hz_tgt, ?_⟩
          change ch.val.symm (ch.val z) ∈ Uq ∩ Uz
          rw [ch.val.left_inv hz_src]
          exact ⟨hz, hzUz⟩
        filter_upwards [hopen_int.mem_nhds hmem_int] with y hy
        have h1 := hUq_eq (ch.val.symm y) hy.2.1
        have h2 := hUz_eq (ch.val.symm y) hy.2.2
        exact h1.symm.trans h2
      have hfd_eq := hev.fderiv_eq (𝕜 := ℝ)
      have hdiff_f1 : DifferentiableAt ℝ (localMap f₁ ch) (ch.val z) :=
        (patch_of_map hf₁ ch ⟨ch.val z, hz_tgt⟩).differentiableAt (by simp)
      have hfd_aff (O : Matrix (Fin n) (Fin n) ℝ) (c : R n) :
          fderiv ℝ (fun y => O *ᵥ localMap f₁ ch y + c) (ch.val z) =
            O.mulVecLin.toContinuousLinearMap.comp (fderiv ℝ (localMap f₁ ch) (ch.val z)) :=
        ((O.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp (ch.val z) hdiff_f1.hasFDerivAt).add_const c).fderiv
      rw [hfd_aff Oq cq, hfd_aff O₀ c₀] at hfd_eq
      have hsurj : Function.Surjective (fderiv ℝ (localMap f₁ ch) (ch.val z)) :=
        LinearMap.surjective_of_injective (f := (fderiv ℝ (localMap f₁ ch) (ch.val z)).toLinearMap)
          (hf1_imm ch (ch.val z) hz_tgt)
      have hOeq : Oq = O₀ := by
        ext i j
        obtain ⟨u, hu⟩ := hsurj (basisVector j)
        have h1 := congrFun (DFunLike.congr_fun hfd_eq u) i
        simp only [ContinuousLinearMap.comp_apply, hu, LinearMap.coe_toContinuousLinearMap',
          Matrix.mulVecLin_apply] at h1
        have hmv (O : Matrix (Fin n) (Fin n) ℝ) : (O *ᵥ basisVector j) i = O i j := by
          simp only [Matrix.mulVec, dotProduct, basisVector]
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj; simp [hkj]
          · intro hj; exact (hj (Finset.mem_univ j)).elim
        rwa [hmv Oq, hmv O₀] at h1
      have hceq : cq = c₀ := by
        have h1 := (hUq_eq z hz).symm.trans (hUz_eq z hzUz)
        rw [hOeq] at h1
        exact add_left_cancel h1
      exact ⟨Uq, hUq_open, hqUq, fun w hw => by rw [hUq_eq w hw, hOeq, hceq]⟩
    have hSuniv : S = univ :=
      IsClopen.eq_univ ⟨hSclosed, hSopen⟩ ⟨p₀, U₀, hU₀open, hp₀U₀, hU₀eq⟩
    refine ⟨O₀, c₀, hO₀orth, fun p => ?_⟩
    have hpS : p ∈ S := hSuniv ▸ mem_univ p
    obtain ⟨U, _, hpU, hUeq⟩ := hpS
    exact hUeq p hpU
  refine ⟨hcongr, ?_⟩
  -- Step 4: Construct continuous `f₁₀ = 0`, `f₂₀` separating `p₁ ≠ p₂`, compact `K = {p₁, p₂}`, `ε = 1`.
  obtain ⟨p₁, p₂, hne⟩ := exists_pair_ne M
  let ch : Chart n M := ⟨chartAt (R n) p₁, chart_mem_atlas _ _⟩
  have hp1_src : p₁ ∈ ch.val.source := mem_chart_source _ _
  have hopen_sep : IsOpen (ch.val.source \ {p₂}) := ch.val.open_source.sdiff isClosed_singleton
  have hp1_sep : p₁ ∈ ch.val.source \ {p₂} := ⟨hp1_src, hne⟩
  -- Pull back an open ball around `ch p₁` inside `ch '' (ch.source \ {p₂})`!
  have hopen_img : IsOpen (ch.val '' (ch.val.source \ {p₂})) :=
    ch.val.isOpen_image_of_subset_source hopen_sep sdiff_subset
  obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp hopen_img (ch.val p₁) ⟨p₁, hp1_sep, rfl⟩
  let scale : ℝ := 10 * ((n : ℝ) + 1)
  let ψ : M → ℝ := fun p =>
    open Classical in
    if p ∈ ch.val.source then scale * max 0 (1 - dist (ch.val p) (ch.val p₁) / (r / 2)) else 0
  have hψ_cont : Continuous ψ := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p ∈ ch.val.source
    · have hcont_in : ContinuousAt (fun q => scale * max 0 (1 - dist (ch.val q) (ch.val p₁) / (r / 2))) p :=
        continuousAt_const.mul (continuousAt_const.max
          (continuousAt_const.sub (((ch.val.continuousAt hp).dist continuousAt_const).div_const _)))
      refine hcont_in.congr ?_
      filter_upwards [ch.val.open_source.eventually_mem hp] with q hq
      simp [ψ, hq]
    · -- Outside ch.source, we are also outside the compact ball `ch.symm '' closedBall (ch p₁) (r / 2)`!
      let Cball : Set M := ch.val.symm '' Metric.closedBall (ch.val p₁) (r / 2)
      have hcb_sub : Metric.closedBall (ch.val p₁) (r / 2) ⊆ ch.val.target := by
        intro y hy
        have hyb : y ∈ Metric.ball (ch.val p₁) r := by
          rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hy; linarith
        obtain ⟨q, hq, rfl⟩ := hrball hyb
        exact ch.val.map_source hq.1
      have hCball_comp : IsCompact Cball :=
        (isCompact_closedBall _ _).image_of_continuousOn (ch.val.symm.continuousOn.mono hcb_sub)
      have hp_notC : p ∉ Cball := by
        rintro ⟨y, hy, rfl⟩
        exact hp (ch.val.map_target (hcb_sub hy))
      refine (continuousAt_const (y := (0 : ℝ)) : ContinuousAt (fun _ : M => (0 : ℝ)) p).congr ?_
      filter_upwards [hCball_comp.isClosed.isOpen_compl.eventually_mem hp_notC] with q hq
      classical
      dsimp only [ψ]
      split_ifs with hqsrc
      · have hge : r / 2 ≤ dist (ch.val q) (ch.val p₁) := by
          by_contra hlt; push Not at hlt
          exact hq ⟨ch.val q, Metric.mem_closedBall.mpr hlt.le, ch.val.left_inv hqsrc⟩
        have h1 : 1 - dist (ch.val q) (ch.val p₁) / (r / 2) ≤ 0 := by
          have : 1 ≤ dist (ch.val q) (ch.val p₁) / (r / 2) := (one_le_div (by positivity)).mpr hge
          linarith
        rw [max_eq_left h1, mul_zero]
      · rfl
  let f₁₀ : M → R n := 0
  let f₂₀ : M → R n := fun p => ψ p • basisVector ⟨0, hn⟩
  have hf20_cont : Continuous f₂₀ := hψ_cont.smul continuous_const
  have hp1_val : f₂₀ p₁ ⟨0, hn⟩ = scale := by
    classical
    simp [f₂₀, ψ, hp1_src, basisVector]
  have hp2_val : f₂₀ p₂ ⟨0, hn⟩ = 0 := by
    classical
    simp only [f₂₀, Pi.smul_apply, smul_eq_mul, basisVector, Pi.single_eq_same, mul_one]
    dsimp only [ψ]
    split_ifs with hp2src
    · have hge : r ≤ dist (ch.val p₂) (ch.val p₁) := by
        by_contra hlt; push Not at hlt
        obtain ⟨q, hq, hqeq⟩ := hrball (Metric.mem_ball.mpr hlt)
        have hqeq' : q = p₂ := ch.val.injOn hq.1 hp2src hqeq
        exact hq.2 hqeq'
      have h1 : 1 - dist (ch.val p₂) (ch.val p₁) / (r / 2) ≤ 0 := by
        have : 1 ≤ dist (ch.val p₂) (ch.val p₁) / (r / 2) := (one_le_div (by positivity)).mpr (by linarith)
        linarith
      rw [max_eq_left h1, mul_zero]
    · rfl
  refine ⟨f₁₀, f₂₀, {p₁, p₂}, 1, continuous_const, hf20_cont, isCompact_singleton.insert p₁, zero_lt_one, ?_⟩
  rintro ⟨f₁, f₂, hf₁, hf₂, himm, heq, happrox⟩
  obtain ⟨O, c₀, hOorth, haff⟩ := hcongr f₁ f₂ hf₁ hf₂ himm heq
  have h1 := happrox p₁ (by simp)
  have h2 := happrox p₂ (by simp)
  -- `‖f₁ p₁ - f₁ p₂‖ < 2`, hence `∑ i, (f₁ p₁ i - f₁ p₂ i)² < 4 n`.
  have hd1_norm : ‖f₁ p₁ - f₁ p₂‖ < 2 := by
    have ha : ‖f₁ p₁‖ < 1 := by simpa [f₁₀] using h1.1
    have hb : ‖f₁ p₂‖ < 1 := by simpa [f₁₀] using h2.1
    calc ‖f₁ p₁ - f₁ p₂‖ ≤ ‖f₁ p₁‖ + ‖f₁ p₂‖ := norm_sub_le _ _
      _ < 1 + 1 := add_lt_add ha hb
      _ = 2 := by norm_num
  have hsq1 : ∑ i : Fin n, (f₁ p₁ i - f₁ p₂ i) ^ 2 ≤ (n : ℝ) * 4 := by
    calc ∑ i : Fin n, (f₁ p₁ i - f₁ p₂ i) ^ 2
        ≤ ∑ _i : Fin n, (4 : ℝ) := Finset.sum_le_sum fun i _ => by
          have hi : |f₁ p₁ i - f₁ p₂ i| ≤ ‖f₁ p₁ - f₁ p₂‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (f₁ p₁ - f₁ p₂) i
          have hlt : |f₁ p₁ i - f₁ p₂ i| ≤ 2 := hi.trans hd1_norm.le
          nlinarith [sq_abs (f₁ p₁ i - f₁ p₂ i), abs_nonneg (f₁ p₁ i - f₁ p₂ i)]
      _ = (n : ℝ) * 4 := by simp
  -- `f₂ p₁ - f₂ p₂ = O *ᵥ (f₁ p₁ - f₁ p₂)` has the EXACT same Euclidean norm squared!
  have hsq_eq : ∑ i : Fin n, (f₂ p₁ i - f₂ p₂ i) ^ 2 = ∑ i : Fin n, (f₁ p₁ i - f₁ p₂ i) ^ 2 := by
    let v : R n := f₁ p₁ - f₁ p₂
    have hdiff2 : f₂ p₁ - f₂ p₂ = O *ᵥ v := by
      rw [haff p₁, haff p₂, add_sub_add_right_eq_sub, Matrix.mulVec_sub]
    have hdot : (O *ᵥ v) ⬝ᵥ (O *ᵥ v) = v ⬝ᵥ v := by
      have hvt : (O *ᵥ v) ᵥ* O = Oᵀ *ᵥ (O *ᵥ v) := by
        simpa using Matrix.vecMul_transpose Oᵀ (O *ᵥ v)
      rw [Matrix.dotProduct_mulVec, hvt, Matrix.mulVec_mulVec, hOorth, Matrix.one_mulVec]
    have hlhs : ∑ i : Fin n, (f₂ p₁ i - f₂ p₂ i) ^ 2 = (O *ᵥ v) ⬝ᵥ (O *ᵥ v) := by
      simp only [dotProduct, sq]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := congrFun hdiff2 i
      simp only [Pi.sub_apply] at hi
      rw [hi]
    rw [hlhs, hdot]
    simp [dotProduct, sq, v]
  -- Meanwhile coordinate 0 of `f₂ p₁ - f₂ p₂` exceeds `scale - 2 = 10 n + 8`!
  have h0_1 : |f₂ p₁ ⟨0, hn⟩ - scale| < 1 := by
    have hi : ‖f₂ p₁ ⟨0, hn⟩ - f₂₀ p₁ ⟨0, hn⟩‖ ≤ ‖f₂ p₁ - f₂₀ p₁‖ :=
      norm_le_pi_norm (f₂ p₁ - f₂₀ p₁) ⟨0, hn⟩
    rw [Real.norm_eq_abs, hp1_val] at hi
    exact hi.trans_lt h1.2
  have h0_2 : |f₂ p₂ ⟨0, hn⟩| < 1 := by
    have hi : ‖f₂ p₂ ⟨0, hn⟩ - f₂₀ p₂ ⟨0, hn⟩‖ ≤ ‖f₂ p₂ - f₂₀ p₂‖ :=
      norm_le_pi_norm (f₂ p₂ - f₂₀ p₂) ⟨0, hn⟩
    rw [Real.norm_eq_abs, hp2_val, sub_zero] at hi
    exact hi.trans_lt h2.2
  have hbig : scale - 2 < f₂ p₁ ⟨0, hn⟩ - f₂ p₂ ⟨0, hn⟩ := by
    have ha := (abs_lt.mp h0_1).1
    have hb := (abs_lt.mp h0_2).2
    linarith
  have hsq2_ge : (scale - 2) ^ 2 < ∑ i : Fin n, (f₂ p₁ i - f₂ p₂ i) ^ 2 := by
    have hpos : 0 ≤ scale - 2 := by dsimp [scale]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hlt_sq : (scale - 2) ^ 2 < (f₂ p₁ ⟨0, hn⟩ - f₂ p₂ ⟨0, hn⟩) ^ 2 := by nlinarith
    exact hlt_sq.trans_le
      (Finset.single_le_sum (f := fun i : Fin n => (f₂ p₁ i - f₂ p₂ i) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ (⟨0, hn⟩ : Fin n)))
  have hcontra : (scale - 2) ^ 2 < (n : ℝ) * 4 := by linarith
  dsimp only [scale] at hcontra
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

end EqualMetricAtN

/-! ### 4. Compact Cartan rigidity test at `q < s_n` -/

theorem compact_rigidity_test_below_sn : CompactRigidityTestBelowSn := by
  intro n q hn hq M _ _ _ _ _ _ _
  have hq' : q + 0 < slots n := by omega
  obtain ⟨U, hUgen, hrig⟩ := cartan76_pseudo_euclidean n q 0 hn hq' M
  refine ⟨U, hUgen, fun f₁ hf₁ f₂ hf₂ heq => ?_⟩
  have hstd1 : ∀ r : Fin (q + 0), stdSig q 0 r = 1 := fun r => by
    simp [stdSig]
  have heq_sig : same (metricSig (n := n) (stdSig q 0) f₁) (metricSig (n := n) (stdSig q 0) f₂) := by
    intro c x hx
    funext i j
    have hm (f : M → R q) : metricSig (n := n) (stdSig q 0) f c x i j = metric f c x i j := by
      simp [metricSig, metric, hstd1]
    rw [hm f₁, hm f₂]
    exact congrFun (congrFun (heq c hx) i) j
  obtain ⟨O, c, hO, haff⟩ :=
    (hrig f₁ hf₁).2 univ isOpen_univ isConnected_univ f₂
      (fun c x hx _ => ⟨patch_of_map hf₂ c ⟨x, hx⟩, (heq_sig c hx).symm⟩)
  refine ⟨O, c, ?_, fun p => haff p (mem_univ p)⟩
  have hJ1 : diagSig (stdSig q 0) = (1 : Matrix (Fin (q + 0)) (Fin (q + 0)) ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [diagSig, Matrix.diagonal, hstd1]
    · simp [diagSig, Matrix.diagonal, hij]
  rwa [hJ1, Matrix.mul_one] at hO

end Gromov.EqualMetrics
end
