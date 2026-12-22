module
public import FundamentalConfinement.Statement
@[expose] public section
noncomputable section
namespace Wave3.Area
open Wave3.Center YMMassGap YMMassGap.Strings YMMassGap.Infrared MeasureTheory
abbrev Q := Fin 4 → ℝ
def pair (p q : Q) := ∑ i, p i * q i

lemma left (p q r : Q) : pair p (SU2.qmul q r) = pair q (SU2.qmul p (SU2.qconj r)) := by
  simp [pair, Fin.sum_univ_four,SU2.qmul,SU2.qconj]
  ring

lemma right (p q r : Q) : pair q (SU2.qmul p (SU2.qconj r)) =
    pair (SU2.qmul (SU2.qconj q) p) r := by
  simp [pair,Fin.sum_univ_four,SU2.qmul,SU2.qconj]
  ring

lemma cmul {p q : ConfigZ4 → Q} (h : Continuous p) (k : Continuous q) :
    Continuous (fun U => SU2.qmul (p U) (q U)) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [SU2.qmul] <;> fun_prop

lemma cstar {p : ConfigZ4 → Q} (h : Continuous p) :
    Continuous (fun U => SU2.qconj (p U)) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [SU2.qconj] <;> fun_prop

lemma bias_cont (β : ℝ) (R : ℕ) : Continuous (bias β R) :=
  continuous_pi fun i => (mean_cont (component_cont 0 1 i)).comp ((wilson β 1).cont R)

variable {μ : Law} {β b : ℝ} {R : ℕ}

lemma split_pair {p q : ConfigZ4 → Q} (h : Continuous p) (k : Continuous q) :
    mean μ (fun U => pair (p U) (q U)) =
    ∑ i, mean μ (fun U => p U i * q U i) := by
  unfold mean pair
  apply integral_finsetSum
  intro i _
  exact (((continuous_apply i).comp h).mul ((continuous_apply i).comp k)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma replace_link (hm : Bulk (wilson β 1) μ) (t : ℕ) {g : ConfigZ4 → Q}
    (hg : Continuous g) (ho : Exterior t 1 R g) :
    mean μ (fun U => pair (line t 1 U).val (g U)) =
    mean μ (fun U => pair (bias β R (shift t U)) (g U)) := by
  have hc : Continuous (shift t) := by unfold shift; fun_prop
  rw [split_pair (p := fun U => (line t 1 U).val) (continuous_subtypeVal.comp (line_cont t 1)) hg,
    split_pair (p := fun U => bias β R (shift t U)) ((bias_cont β R).comp hc) hg]
  apply Finset.sum_congr rfl
  intro i _
  have e := hm t R (component 0 1 i) (fun U => g U i) (component_cont ..)
    (component_local 1 i) ((continuous_apply i).comp hg)
    (fun U V h => congrFun (ho U V h) i)
  simpa only [component,line_shift,bias,Function.comp_apply] using e

theorem iterate (hm : Bulk (wilson β 1) μ) (hb : 0 ≤ b)
    (small : ∀ U, qnorm (bias β R U) ≤ b)
    (k t : ℕ) {p : ConfigZ4 → Q} (hp : Continuous p) {M : ℝ} (hM : ∀ U, qnorm (p U) ≤ M)
    (out : ∀ s, t ≤ s → s < t+k → Exterior s 1 R p) :
    |mean μ (fun U => pair (p U) (line t k U).val)| ≤ M * b^k := by
  induction k generalizing t p M with
  | zero =>
    rw [pow_zero,mul_one]
    apply mean_le
    intro U
    change |pair (p U) SU2.qone| ≤ M
    simp [pair, Fin.sum_univ_four,SU2.qone]
    apply le_trans _ (hM U)
    rw [qnorm,← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg (p U 1),sq_nonneg (p U 2),sq_nonneg (p U 3)]
  | succ k ih =>
    let q U := bias β R (shift t U)
    let r (U : ConfigZ4) := (line (t+1) k U).val
    let g U := SU2.qmul (p U) (SU2.qconj (r U))
    have hg : Continuous g := cmul hp (cstar (continuous_subtypeVal.comp (line_cont _ _)))
    have ho : Exterior t 1 R g := by
      intro U V e
      unfold g r
      rw [out t le_rfl (by omega) U V e,line_out (.inl le_rfl) U V e]
    have eq (U) : pair (p U) (line t (k+1) U).val = pair (line t 1 U).val (g U) := by
      rw [Nat.add_comm k 1,line_add]
      exact left _ _ _
    simp_rw [eq]
    rw [replace_link hm t hg ho]
    let P U := SU2.qmul (SU2.qconj (q U)) (p U)
    have hc : Continuous q := (bias_cont β R).comp (show Continuous (shift t) by unfold shift; fun_prop)
    have hP : Continuous P := cmul (cstar hc) hp
    have H (U) : qnorm (P U) ≤ b*M := by
      unfold P
      rw [qnorm_qmul,show qnorm (SU2.qconj (q U)) = qnorm (q U) by simp [qnorm,SU2.qconj]]
      exact mul_le_mul (small _) (hM U) (qnorm_nonneg _) hb
    have O (s) (a : t+1 ≤ s) (d : s < t+1+k) : Exterior s 1 R P := by
      intro U V e
      have E : q U = q V := by
        funext i
        exact earlier ((wilson β 1).localize R _ (component_cont 0 1 i)
          (component_local 1 i)) a U V e
      unfold P
      rw [E,out s (by omega) (by omega) U V e]
    have eq' (U) : pair (bias β R (shift t U)) (g U) = pair (P U) (r U) := right _ _ _
    simp_rw [eq']
    rw [pow_succ,show M*(b^k*b) = b*M*b^k by ring]
    exact ih (t+1) hP H O

theorem power_bound (hm : DLR β μ) (hb : 0 ≤ b) (small : ∀ U, qnorm (bias β R U) ≤ b)
    (T : ℕ) : |mean μ (rectWilsonLoopZ4 R T)| ≤ b^T := by
  have e : rectWilsonLoopZ4 R T = fun U => pair (rest R T U).val (line 0 T U).val := by
    funext U
    rw [rectangle]
    simp [SU2.inner,pair,Fin.sum_univ_four]
  rw [e,← one_mul (b^T)]
  refine iterate (hm.bulk 1) hb small T 0 (continuous_subtypeVal.comp (rest_cont R T))
    (fun U => (qnorm_unit _).le) ?_
  intro s _ h U V a
  exact congrArg Subtype.val (rest_out (T := T) (by omega) U V a)
end Wave3.Area
