module

public import ym_mass_gap.opposite.residual

/-! Exact dissipation of triangular discrimination under Wilson heat baths.
Every deleted term is nonnegative, including at a zero marginal. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real
namespace YMMassGap.Opposite.Bath

def pred (p q : ℝ) := (p-q)/(p+q)
def slope (u : ℝ) := 2*u-u^2

lemma pred_bound {p q : ℝ} (a : 0 ≤ p) (b : 0 ≤ q) : |pred p q| ≤ 1 := by
  rcases (add_nonneg a b).eq_or_lt with h|h
  · simp [pred,← h]
  rw [pred,abs_div,abs_of_pos h,div_le_iff₀ h,one_mul]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma decrease {p x q : ℝ} (a : 0 ≤ p) (b : 0 ≤ x) (c : 0 ≤ q) :
    score p q - score x q - (p-x)*slope (pred x q) =
      (p+q)*(pred p q-pred x q)^2 := by
  have h := predictor_gain a c (pred x q)
  have k := predictor_gain b c (pred x q)
  change score x q = _ + (x+q)*(pred x q-pred x q)^2 at k
  rw [sub_self] at k
  change score p q = _ + (p+q)*(pred x q-pred p q)^2 at h
  rw [sub_sq_comm (pred x q)] at h
  unfold slope
  linarith only [h,k]

variable {E : Type} [Fintype E] {S F G : (E → SU2) → ℝ} {q : ℝ}

omit [Fintype E] in
lemma reg_score (h : Regular F) (nn : ∀ U, 0 ≤ F U) (nq : 0 ≤ q) :
    Regular (fun U => score (F U) q) := by
  obtain ⟨m,M,h⟩ := h
  refine ⟨((m.sub measurable_const).pow_const _).div (m.add measurable_const),M+q,fun U => ?_⟩
  rw [abs_of_nonneg ((sq_nonneg _).trans (score_bounds (nn U) nq).1)]
  exact (score_abs (nn U) nq).trans ((abs_sub _ _).trans
    (add_le_add (h U) (abs_of_nonneg nq).le))

omit [Fintype E] in
lemma reg_slope (h : Regular F) (nn : ∀ U, 0 ≤ F U) (nq : 0 ≤ q) :
    Regular (fun U => slope (pred (F U) q)) := by
  have m : Measurable (fun U => pred (F U) q) :=
    (h.1.sub measurable_const).div (h.1.add measurable_const)
  refine ⟨(measurable_const.mul m).sub (m.pow_const _),3,fun U => ?_⟩
  have t := pred_bound (nn U) nq
  unfold slope
  rw [abs_le]
  constructor <;> nlinarith [abs_le.mp t |>.1,abs_le.mp t |>.2]

def energy (S F : (E → SU2) → ℝ) (q : ℝ) :=
  gibbsExpect S (fun U => score (F U) q)

variable [DecidableEq E]

omit [Fintype E] in
lemma nonneg (hs : Regular S) (nn : ∀ U, 0 ≤ F U) (e : E) (U) :
    0 ≤ singleLinkCond S e F U :=
  mul_nonneg (inv_nonneg.mpr (singleLinkZ_pos hs.1 hs.2 e U).le)
    (integral_nonneg fun _ => mul_nonneg (nn _) (exp_pos _).le)

def drop (S F : (E → SU2) → ℝ) (q : ℝ) (e : E) :=
  gibbsExpect S (fun U => (F U+q)*(pred (F U) q-pred (singleLinkCond S e F U) q)^2)

theorem one (hs : Regular S) (hf : Regular F) (nn : ∀ U, 0 ≤ F U) (nq : 0 ≤ q) (e : E) :
    energy S F q - energy S (singleLinkCond S e F) q = drop S F q e := by
  let A := singleLinkCond S e F
  let H := fun U => slope (pred (A U) q)
  have ha : Regular A := hs.cond hf e
  have na : ∀ U, 0 ≤ A U := nonneg hs nn e
  have hg : Regular H := reg_slope ha na nq
  have off : ∀ U u, H (Function.update U e u) = H U := by
    intros;unfold H A;rw [singleLinkCond_update_indep]
  have z : gibbsExpect S (fun U => (F U-A U)*H U) = 0 := by
    simp_rw [sub_mul]
    rw [gibbsExpect_sub hs.1 hs.2 (hf.mul hg).1 (hf.mul hg).2 (ha.mul hg).1 (ha.mul hg).2,
      show gibbsExpect S (fun U => A U*H U) = _ from
        gibbsExpect_singleLinkCond_mul hs.1 hs.2 hf.1 hf.2 hg.1 hg.2 e off,sub_self]
  have f := reg_score hf nn nq
  have g := reg_score ha na nq
  have r := (hf.sub ha).mul hg
  unfold energy drop
  have eq (U) := decrease (nn U) (nonneg hs nn e U) nq
  simp_rw [← eq]
  rw [gibbsExpect_sub hs.1 hs.2 (f.sub g).1 (f.sub g).2 r.1 r.2,
    gibbsExpect_sub hs.1 hs.2 f.1 f.2 g.1 g.2,z,sub_zero]

omit [DecidableEq E] in
lemma positive (hs : Regular S) (nn : ∀ U, 0 ≤ F U) : 0 ≤ gibbsExpect S F :=
  mul_nonneg (inv_nonneg.mpr (gibbsPartition_pos hs.1 hs.2).le)
    (integral_nonneg fun U => mul_nonneg (nn U) (exp_pos _).le)

def sweep (S F : (E → SU2) → ℝ) : List E → (E → SU2) → ℝ
  | [] => F
  | e :: l => sweep S (singleLinkCond S e F) l

def credit (S F : (E → SU2) → ℝ) (q : ℝ) : List E → ℝ
  | [] => 0
  | e :: l => drop S F q e + credit S (singleLinkCond S e F) q l

theorem telescope (hs : Regular S) (hf : Regular F) (nn : ∀ U, 0 ≤ F U) (nq : 0 ≤ q)
    (l : List E) :
    Regular (sweep S F l) ∧ (∀ U, 0 ≤ sweep S F l U) ∧ 0 ≤ credit S F q l ∧
    energy S (sweep S F l) q = energy S F q - credit S F q l := by
  induction l generalizing F with
  | nil => simp [sweep,credit,hf,nn]
  | cons e l ih =>
    obtain ⟨a,b,c,h⟩ := ih (hs.cond hf e) (nonneg hs nn e)
    have d : 0 ≤ drop S F q e :=
      positive hs fun U => mul_nonneg (add_nonneg (nn U) nq) (sq_nonneg _)
    rw [sweep,credit]
    exact ⟨a,b,add_nonneg d c,by linarith only [one hs hf nn nq e,h]⟩

theorem preserve (hs : Regular S) (hf : Regular F) (hg : Regular G)
    {l : List E} (off : ∀ e ∈ l, ∀ U u, G (Function.update U e u) = G U) :
    gibbsExpect S (fun U => sweep S F l U * G U) = gibbsExpect S (fun U => F U * G U) := by
  induction l generalizing F with
  | nil => rfl
  | cons e l ih =>
    rw [sweep,ih (hs.cond hf e) (fun d hd => off d (List.mem_cons_of_mem _ hd))]
    exact gibbsExpect_singleLinkCond_mul hs.1 hs.2 hf.1 hf.2 hg.1 hg.2 e
      (off e (List.mem_cons_self ..))

end YMMassGap.Opposite.Bath
