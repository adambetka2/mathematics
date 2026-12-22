module

public import DPHolonomy
public import DualThomsonOneLoop
public import MassGap.QuantumRigidity.WeakRGBlock4D

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators
open Finset Matrix Real
open YMMassGap YMMassGap.Torus
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice
open YMMassGap.QuantumRigidity.Sharp4DSU2DecayAndOneill
open YMMassGap.QuantumRigidity.Literal4DWeakRGBlock
open DPGTG.HolonomyYM Results.YMDualThomson1LoopAF

namespace YMMassGap.FrontierVerified

section Literal4DBundleFrame

def wilsonBundleGraph4 (L T : ℕ) [NeZero L] [NeZero T] :
    BundleGraph (Site4 (2 * L) (2 * T)) (Link4 (2 * L) (2 * T)) where
  src := fun e => e.1
  dst := fun e => stepSite4 e.1 e.2

theorem gaugeAct_wilsonBundleGraph4 {L T : ℕ} [NeZero L] [NeZero T]
    (g : Site4 (2 * L) (2 * T) → SU2) (U : Config4 (2 * L) (2 * T)) :
    gaugeAct (wilsonBundleGraph4 L T) g U = gaugeTransform4 g U := by
  funext e
  rfl

def blockTreeWalk4 {L T : ℕ} [NeZero L] [NeZero T]
    (x : Site4 (2 * L) (2 * T)) : List (Link4 (2 * L) (2 * T) × Bool) :=
  let s0 := blockOrigin4 x
  let s1 := if localBit4 x 0 = 1 then stepSite4 s0 0 else s0
  let s2 := if localBit4 x 1 = 1 then stepSite4 s1 1 else s1
  let s3 := if localBit4 x 2 = 1 then stepSite4 s2 2 else s2
  (if localBit4 x 0 = 1 then [((s0, 0), true)] else []) ++
  (if localBit4 x 1 = 1 then [((s1, 1), true)] else []) ++
  (if localBit4 x 2 = 1 then [((s2, 2), true)] else []) ++
  (if localBit4 x 3 = 1 then [((s3, 3), true)] else [])

private lemma isWalk_append {V E : Type*} {Γ : BundleGraph V E} {u w v : V}
    {w₁ w₂ : List (E × Bool)} (h₁ : IsWalk Γ u w w₁) (h₂ : IsWalk Γ w v w₂) :
    IsWalk Γ u v (w₁ ++ w₂) := by
  induction h₁ with
  | nil _ => exact h₂
  | cons oe rest hsrc hdst _ ih => exact IsWalk.cons oe _ hsrc hdst (ih h₂)

private lemma isWalk_step_ite {L T : ℕ} [NeZero L] [NeZero T]
    (s : Site4 (2 * L) (2 * T)) (μ : Fin 4) (P : Prop) [Decidable P] :
    IsWalk (wilsonBundleGraph4 L T) s (if P then stepSite4 s μ else s)
      (if P then [((s, μ), true)] else []) := by
  split_ifs
  · exact IsWalk.cons ((s, μ), true) [] rfl rfl (IsWalk.nil _)
  · exact IsWalk.nil s

private lemma finSuccMod_even_val_fv {n : ℕ} [NeZero n] (a : Fin (2 * n)) (heven : a.val % 2 = 0) :
    (finSuccMod a).val = a.val + 1 := by
  change (a.val + 1) % (2 * n) = a.val + 1
  have ha := a.isLt
  exact Nat.mod_eq_of_lt (by omega)

private lemma site_eq_blockOrigin_steps_fv {L T : ℕ} [NeZero L] [NeZero T]
    (x : Site4 (2 * L) (2 * T)) :
    let s0 := blockOrigin4 x
    let s1 := if localBit4 x 0 = 1 then stepSite4 s0 0 else s0
    let s2 := if localBit4 x 1 = 1 then stepSite4 s1 1 else s1
    let s3 := if localBit4 x 2 = 1 then stepSite4 s2 2 else s2
    (if localBit4 x 3 = 1 then stepSite4 s3 3 else s3) = x := by
  dsimp only
  have hstep_coord : ∀ (n : ℕ) [NeZero n] (a : Fin (2 * n)),
      (if a.val % 2 = 1 then finSuccMod ⟨2 * (a.val / 2), by have := a.isLt; omega⟩
       else ⟨2 * (a.val / 2), by have := a.isLt; omega⟩) = a := by
    intro n _ a
    split_ifs with h1
    · apply Fin.ext
      have heven : (⟨2 * (a.val / 2), by have := a.isLt; omega⟩ : Fin (2 * n)).val % 2 = 0 := by simp
      rw [finSuccMod_even_val_fv _ heven]; dsimp only; omega
    · apply Fin.ext; dsimp only; omega
  rcases x with ⟨a0, a1, a2, a3⟩
  have h0 := hstep_coord L a0
  have h1 := hstep_coord L a1
  have h2 := hstep_coord L a2
  have h3 := hstep_coord T a3
  simp only [blockOrigin4, localBit4]
  by_cases c0 : a0.val % 2 = 1 <;> by_cases c1 : a1.val % 2 = 1 <;>
    by_cases c2 : a2.val % 2 = 1 <;> by_cases c3 : a3.val % 2 = 1 <;>
    simp only [c0, c1, c2, c3, ↓reduceIte, stepSite4] at h0 h1 h2 h3 ⊢ <;>
    exact Prod.ext h0 (Prod.ext h1 (Prod.ext h2 h3))

theorem blockTreeWalk4_isWalk {L T : ℕ} [NeZero L] [NeZero T]
    (x : Site4 (2 * L) (2 * T)) :
    IsWalk (wilsonBundleGraph4 L T) (blockOrigin4 x) x (blockTreeWalk4 x) := by
  unfold blockTreeWalk4
  set s0 := blockOrigin4 x
  set s1 := if localBit4 x 0 = 1 then stepSite4 s0 0 else s0
  set s2 := if localBit4 x 1 = 1 then stepSite4 s1 1 else s1
  set s3 := if localBit4 x 2 = 1 then stepSite4 s2 2 else s2
  have hw0 : IsWalk (wilsonBundleGraph4 L T) s0 s1
      (if localBit4 x 0 = 1 then [((s0, 0), true)] else []) := isWalk_step_ite s0 0 _
  have hw1 : IsWalk (wilsonBundleGraph4 L T) s1 s2
      (if localBit4 x 1 = 1 then [((s1, 1), true)] else []) := isWalk_step_ite s1 1 _
  have hw2 : IsWalk (wilsonBundleGraph4 L T) s2 s3
      (if localBit4 x 2 = 1 then [((s2, 2), true)] else []) := isWalk_step_ite s2 2 _
  have hw3 : IsWalk (wilsonBundleGraph4 L T) s3 x
      (if localBit4 x 3 = 1 then [((s3, 3), true)] else []) := by
    have heq : (if localBit4 x 3 = 1 then stepSite4 s3 3 else s3) = x :=
      site_eq_blockOrigin_steps_fv x
    have h := isWalk_step_ite s3 3 (localBit4 x 3 = 1)
    rwa [heq] at h
  exact isWalk_append (isWalk_append (isWalk_append hw0 hw1) hw2) hw3

theorem pathHol_blockTreeWalk4_eq {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 (2 * L) (2 * T)) (x : Site4 (2 * L) (2 * T)) :
    pathHol U (blockTreeWalk4 x) = blockTreeGaugeField4 U x := by
  unfold blockTreeWalk4 blockTreeGaugeField4
  simp only [pathHol_append]
  by_cases h0 : localBit4 x 0 = 1 <;> by_cases h1 : localBit4 x 1 = 1 <;>
    by_cases h2 : localBit4 x 2 = 1 <;> by_cases h3 : localBit4 x 3 = 1 <;>
    simp [h0, h1, h2, h3, pathHol, edgeHol]

theorem blockTreeGaugeField4_residual_gauge {L T : ℕ} [NeZero L] [NeZero T]
    {g : Site4 (2 * L) (2 * T) → SU2} (hg : ∀ x, g (blockOrigin4 x) = 1)
    (U : Config4 (2 * L) (2 * T)) (x : Site4 (2 * L) (2 * T)) :
    blockTreeGaugeField4 (gaugeTransform4 g U) x = blockTreeGaugeField4 U x * (g x)⁻¹ := by
  rw [← pathHol_blockTreeWalk4_eq, ← gaugeAct_wilsonBundleGraph4,
    pathHol_gaugeAct (wilsonBundleGraph4 L T) g U (blockTreeWalk4_isWalk x),
    hg x, one_mul, pathHol_blockTreeWalk4_eq]

def blockTreeReduce4 {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 (2 * L) (2 * T)) : Config4 (2 * L) (2 * T) :=
  gaugeTransform4 (blockTreeGaugeField4 U) U

theorem blockTreeReduce4_properties {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 (2 * L) (2 * T)) :
    (∀ (g : Site4 (2 * L) (2 * T) → SU2), (∀ x, g (blockOrigin4 x) = 1) →
      blockTreeReduce4 (gaugeTransform4 g U) = blockTreeReduce4 U) ∧
    (∀ e : Link4 (2 * L) (2 * T), isBlockTreeLink4 e → blockTreeReduce4 U e = 1) ∧
    (∀ β : ℝ, wilsonAction4 β (blockTreeReduce4 U) = wilsonAction4 β U) ∧
    wilsonDefect4 (blockTreeReduce4 U) = wilsonDefect4 U := by
  refine ⟨fun g hg => ?_, fun e he => gaugeTransform4_blockTree_eq_one U e he,
    fun β => wilsonAction4_gauge_invariant β (blockTreeGaugeField4 U) U,
    (wilsonDefect4_gauge_invariant_and_coercive (2 * L) (2 * T)
      (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) < 1)).2.1 _ U⟩
  funext e
  simp only [blockTreeReduce4, gaugeTransform4, blockTreeGaugeField4_residual_gauge hg]
  group

def blockTreeFlux4 {L T : ℕ} [NeZero L] [NeZero T]
    (U_star : Config4 (2 * L) (2 * T)) (W_star : Link4 (2 * L) (2 * T) → Alg3)
    (U : Config4 (2 * L) (2 * T)) (e : Link4 (2 * L) (2 * T)) : Alg3 :=
  su2Ad ((blockTreeGaugeField4 U (stepSite4 e.1 e.2))⁻¹ *
    blockTreeGaugeField4 U_star (stepSite4 e.1 e.2)) (W_star e)

theorem blockTreeFlux4_properties {L T : ℕ} [NeZero L] [NeZero T]
    (U_star : Config4 (2 * L) (2 * T)) (W_star : Link4 (2 * L) (2 * T) → Alg3)
    (U : Config4 (2 * L) (2 * T)) :
    (∑ e : Link4 (2 * L) (2 * T), ∑ a : Fin 3, (blockTreeFlux4 U_star W_star U e a) ^ 2 =
      ∑ e : Link4 (2 * L) (2 * T), ∑ a : Fin 3, (W_star e a) ^ 2) ∧
    (∀ (grad : Config4 (2 * L) (2 * T) → Link4 (2 * L) (2 * T) → Alg3),
      (∀ (g : Site4 (2 * L) (2 * T) → SU2) (V : Config4 (2 * L) (2 * T)) (e : Link4 (2 * L) (2 * T)),
        grad (gaugeTransform4 g V) e = su2Ad (g (stepSite4 e.1 e.2)) (grad V e)) →
      ∀ (g : Site4 (2 * L) (2 * T) → SU2), (∀ x, g (blockOrigin4 x) = 1) →
      ∑ e : Link4 (2 * L) (2 * T), ∑ a : Fin 3,
          grad (gaugeTransform4 g U) e a * blockTreeFlux4 U_star W_star (gaugeTransform4 g U) e a =
        ∑ e : Link4 (2 * L) (2 * T), ∑ a : Fin 3,
          grad U e a * blockTreeFlux4 U_star W_star U e a) ∧
    (∀ e : Link4 (2 * L) (2 * T),
      ∑ a : Fin 3, (-2 * su2Cross (algBasis a) (blockTreeFlux4 U_star W_star U e) a) = 0) := by
  refine ⟨?_, ?_, fun e => su2Ad_deriv_trace_zero _⟩
  · refine Finset.sum_congr rfl fun e _ => su2Ad_isometry _ _
  · intro grad hcov g hg
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hcov g U e]
    have htf : blockTreeFlux4 U_star W_star (gaugeTransform4 g U) e =
        su2Ad (g (stepSite4 e.1 e.2)) (blockTreeFlux4 U_star W_star U e) := by
      unfold blockTreeFlux4
      rw [blockTreeGaugeField4_residual_gauge hg, _root_.mul_inv_rev, inv_inv, mul_assoc, su2Ad_mul]
    rw [htf]
    exact su2Ad_inner_invariant _ _ _

end Literal4DBundleFrame

section Literal4DPlaquetteSylvester

def plaqEdgeSign (i j : Fin 4) : ℝ :=
  match i.val, j.val with
  | 0, 1 =>  1 | 1, 0 => -1
  | 0, 2 => -1 | 2, 0 =>  1
  | 0, 3 => -1 | 3, 0 =>  1
  | 1, 2 => -1 | 2, 1 =>  1
  | 1, 3 => -1 | 3, 1 =>  1
  | 2, 3 =>  1 | 3, 2 => -1
  | _, _ =>  0

def leviCivita (a b c : Fin 3) : ℝ :=
  match a.val, b.val, c.val with
  | 0, 1, 2 =>  1 | 1, 2, 0 =>  1 | 2, 0, 1 =>  1
  | 0, 2, 1 => -1 | 2, 1, 0 => -1 | 1, 0, 2 => -1
  | _, _, _ =>  0

private lemma plaqEdgeSign_skew (i j : Fin 4) : plaqEdgeSign j i = -plaqEdgeSign i j := by
  fin_cases i <;> fin_cases j <;> norm_num [plaqEdgeSign]

private lemma leviCivita_skew (a b c : Fin 3) : leviCivita b a c = -leviCivita a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [leviCivita]

private lemma leviCivita_diag_zero (a c : Fin 3) : leviCivita a a c = 0 := by
  fin_cases a <;> fin_cases c <;> norm_num [leviCivita]

def plaqCommMat4 (w : Alg3) : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℝ :=
  fun p q => plaqEdgeSign p.1 q.1 * ∑ c : Fin 3, leviCivita p.2 q.2 c * w c

theorem plaqCommMat4_symm (w : Alg3) : (plaqCommMat4 w).transpose = plaqCommMat4 w := by
  ext ⟨i, a⟩ ⟨j, b⟩
  change plaqEdgeSign j i * ∑ c : Fin 3, leviCivita b a c * w c =
    plaqEdgeSign i j * ∑ c : Fin 3, leviCivita a b c * w c
  rw [plaqEdgeSign_skew i j]
  have hsum : ∑ c : Fin 3, leviCivita b a c * w c = -(∑ c : Fin 3, leviCivita a b c * w c) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [leviCivita_skew a b c]; ring
  rw [hsum]; ring

theorem plaqCommMat4_color_offdiag (w : Alg3) (i j : Fin 4) (c : Fin 3) :
    plaqCommMat4 w (i, c) (j, c) = 0 := by
  unfold plaqCommMat4
  have hsum : ∑ k : Fin 3, leviCivita c c k * w k = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [leviCivita_diag_zero c k, zero_mul]
  rw [hsum, mul_zero]

theorem plaqCommMat4_quadratic_form_eq (w : Alg3) (a : Fin 4 → Alg3) :
    let u : Fin 4 × Fin 3 → ℝ := fun p => a p.1 p.2
    (1 / 2 : ℝ) * dotProduct u ((plaqCommMat4 w).mulVec u) =
      vecDot3 w (vecCross3 (a 0) (a 1) - vecCross3 (a 0 + a 1) (a 2 + a 3) + vecCross3 (a 2) (a 3)) := by
  intro u
  have hcross : ∀ x y : Alg3,
      ∑ p : Fin 3, ∑ q : Fin 3, x p * ((∑ c : Fin 3, leviCivita p q c * w c) * y q) =
      vecDot3 w (vecCross3 x y) := fun x y => by
    simp only [Fin.sum_univ_three, leviCivita, vecDot3, vecCross3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num; ring
  have hskew_pair : ∀ x y : Alg3,
      vecDot3 w (vecCross3 y x) = -vecDot3 w (vecCross3 x y) := fun x y => by
    simp only [vecDot3, vecCross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hlhs : dotProduct u ((plaqCommMat4 w).mulVec u) =
      ∑ i : Fin 4, ∑ j : Fin 4, plaqEdgeSign i j * vecDot3 w (vecCross3 (a i) (a j)) := by
    unfold dotProduct Matrix.mulVec
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc ∑ p : Fin 3, u (i, p) * ∑ x : Fin 4 × Fin 3, plaqCommMat4 w (i, p) x * u x
        = ∑ p : Fin 3, ∑ j : Fin 4, ∑ q : Fin 3,
            a i p * (plaqEdgeSign i j * (∑ c : Fin 3, leviCivita p q c * w c) * a j q) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => rfl
      _ = ∑ j : Fin 4, plaqEdgeSign i j *
            (∑ p : Fin 3, ∑ q : Fin 3, a i p * ((∑ c : Fin 3, leviCivita p q c * w c) * a j q)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring
      _ = ∑ j : Fin 4, plaqEdgeSign i j * vecDot3 w (vecCross3 (a i) (a j)) := by
          refine Finset.sum_congr rfl fun j _ => by rw [hcross (a i) (a j)]
  rw [hlhs]
  simp only [Fin.sum_univ_four, plaqEdgeSign]
  norm_num
  rw [hskew_pair (a 0) (a 1), hskew_pair (a 0) (a 2), hskew_pair (a 0) (a 3),
      hskew_pair (a 1) (a 2), hskew_pair (a 1) (a 3), hskew_pair (a 2) (a 3)]
  simp only [vecDot3, vecCross3, Pi.add_apply, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem plaq_sylvester_trace_zero_4d (w : Alg3)
    (H H_inv : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℝ)
    (hH_sym : H.transpose = H) (hinv : H * H_inv = 1)
    (hH_diag : ∀ (i j : Fin 4) (c c' : Fin 3), c ≠ c' → H_inv (i, c) (j, c') = 0)
    (lam : Fin 12 → ℝ) (a : Fin 4 → Alg3) (β : ℝ) :
    let Q := plaqCommMat4 w
    let u : Fin 4 × Fin 3 → ℝ := fun p => a p.1 p.2
    let Q12 : Fin 12 → Fin 12 → ℝ :=
      fun p q => Q ((finProdFinEquiv (m := 4) (n := 3)).symm p) ((finProdFinEquiv (m := 4) (n := 3)).symm q)
    Matrix.trace ((1 / 2 : ℝ) • (H_inv * Q)) = 0 ∧
    (1 / 2 : ℝ) * β * dotProduct u (Q.mulVec u) -
      β * dotProduct (H.mulVec u) ((1 / 2 : ℝ) • (H_inv.mulVec (Q.mulVec u))) = 0 ∧
    ∑ k : Fin 12, M_sylv lam Q12 k k = 0 ∧
    plaqCommMat4 (algBasis 0) (0, 1) (1, 2) = 1 := by
  intro Q u Q12
  refine ⟨color_antisymmetric_trace_zero H_inv Q hH_diag (plaqCommMat4_color_offdiag w),
    sylvester_quadratic_commutator_cancellation H H_inv Q hH_sym hinv u β, ?_, ?_⟩
  · refine sylvester_trace_zero_of_color_offdiag lam
      (fun k => ((finProdFinEquiv (m := 4) (n := 3)).symm k).2) ?_
    intro p q hcol
    dsimp only [Q12, Q]
    rcases hp : (finProdFinEquiv (m := 4) (n := 3)).symm p with ⟨i, c⟩
    rcases hq : (finProdFinEquiv (m := 4) (n := 3)).symm q with ⟨j, c'⟩
    have hc : c = c' := by simpa [hp, hq] using hcol
    subst hc
    exact plaqCommMat4_color_offdiag w i j c
  · simp [plaqCommMat4, plaqEdgeSign, leviCivita, algBasis]

end Literal4DPlaquetteSylvester

section Item4Master

theorem dual_thomson (L T : ℕ) [NeZero L] [NeZero T]
    (U_star U : Config4 (2 * L) (2 * T)) (W_star : Link4 (2 * L) (2 * T) → Alg3) :

    (∀ e : Link4 (2 * L) (2 * T), isBlockTreeLink4 e → blockTreeReduce4 U e = 1) ∧
    (∑ e : Link4 (2 * L) (2 * T), ∑ a : Fin 3, (blockTreeFlux4 U_star W_star U e a) ^ 2 =
      ∑ e : Link4 (2 * L) (2 * T), ∑ a : Fin 3, (W_star e a) ^ 2) ∧

    (∀ w : Alg3, (plaqCommMat4 w).transpose = plaqCommMat4 w ∧
      ∀ i j : Fin 4, ∀ c : Fin 3, plaqCommMat4 w (i, c) (j, c) = 0) ∧
    (plaqCommMat4 (algBasis 0) (0, 1) (1, 2) = 1) ∧

    (q8HomSU2 Q8.qi * q8HomSU2 Q8.qj * (q8HomSU2 Q8.qi)⁻¹ * (q8HomSU2 Q8.qj)⁻¹ =
      q8HomSU2 Q8.negOne ∧ q8HomSU2 Q8.negOne ≠ 1) ∧

    (∀ {C₀ C_W C_r lam_min : ℝ}, 0 < C₀ → 0 ≤ C_W → 0 ≤ C_r → 0 < lam_min →
      ∃ β_star > 0, ∀ β ≥ β_star, thetaDT1 C_W C_r lam_min β < thetaDT0 C₀ lam_min β) ∧

    (∀ {N : ℕ} {lam : Fin N → ℝ} {Q M : Fin N → Fin N → ℝ},
      (∀ a, 0 < lam a) → (∀ a b, Q a b = Q b a) →
      (∀ a b, lam a * M a b + lam b * M b a = Q a b) →
      energy1 lam (M_sylv lam Q) ≤ energy1 lam M) ∧
    (∀ {N : ℕ} {lam w₀ : Fin N → ℝ} {T G : Fin N → Fin N → Fin N → ℝ},
      (∀ a, 0 < lam a) → (∀ a b c, G a b c = G a c b) →
      (∀ a b c, lam a * G a b c + lam b * G b c a + lam c * G c a b = T a b c) →
      cCross lam w₀ G + cDiv lam w₀ G = cTotal lam w₀ T) := by
  refine ⟨(blockTreeReduce4_properties U).2.1,
    (blockTreeFlux4_properties U_star W_star U).1,
    fun w => ⟨plaqCommMat4_symm w, plaqCommMat4_color_offdiag w⟩,
    by simp [plaqCommMat4, plaqEdgeSign, leviCivita, algBasis],
    ⟨q8_center_vortex_commutator.1, q8_center_vortex_commutator.2.1⟩,
    fun hC0 hCW hCr hlam => (dual_thomson_sqrt_to_inv_beta hC0 hCW hCr hlam).2.2,
    fun hlam hQ hM => (sylvester_gradient_energy_optimal hlam hQ hM).2.1,
    fun hlam hGsym hGcub => universal_w2_invariance hlam hGsym hGcub⟩

end Item4Master

end YMMassGap.FrontierVerified
