module
public import higher_order_pde.waring.exact_result.frame
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.Deriv.Prod
@[expose] public section
noncomputable section
namespace Wave3.Waring.Strata
open HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.Waring.Exact Gromov.Targets
open TopologicalSpace Topology Set
open scoped ContDiff
variable {n p : ℕ}

def eval (z : Slots n p × R n) : ℝ := ∑ s, z.1 s * veronese p z.2 s

lemma smooth : ContDiff ℝ ω (eval (n := n) (p := p)) := by
  unfold eval veronese
  fun_prop

def step (w : R n) : ℕ → Slots n p × R n → ℝ
  | 0 => eval
  | k+1 => fun z => fderiv ℝ (step w k) z (0,w)

lemma regular (w : R n) (k : ℕ) : ContDiff ℝ ∞ (step (p := p) w k) := by
  induction k with
  | zero => exact smooth.of_le (by simp)
  | succ k ih =>
    rw [step]
    exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

lemma line (w : R n) (z : Slots n p × R n) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ => eval (z + s • (0,w))) t = step w k (z+t • (0,w)) := by
  induction k generalizing t with
  | zero => simp [step]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    simp_rw [funext ih]
    exact (((regular w k).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id' t).smul_const ((0,w) : Slots n p × R n)).const_add z)).deriv.trans
      (by simp [step])

lemma nonzero (hn : 0 < n) (b : Slots n p) (hb : b ≠ 0) : ∃ v, eval (b,v) ≠ 0 := by
  obtain ⟨B⟩ := frame_exists hn p
  by_contra! h
  apply hb
  funext s
  have he : ∑ i, B.read (Pi.single s 1) i * eval (b,B.vector i) = 0 := by simp [h]
  simp only [eval,Finset.mul_sum] at he
  rw [Finset.sum_comm] at he
  have eq (t) : ∑ i, B.read (Pi.single s 1) i * (b t * veronese p (B.vector i) t) =
      b t * (Pi.single s (1:ℝ) : Slots n p) t := by
    conv_rhs => rw [← B.expand (Pi.single s 1) t,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [eq] at he
  simpa [Pi.single_apply] using he

theorem hit (hn : 0 < n) (b : Slots n p) (hb : b ≠ 0) (v : R n) (hz : eval (b,v) = 0) :
    ∃ a k : ℕ, step (denseSeq (R n) a) k (b,v) = 0 ∧
      step (denseSeq (R n) a) (k+1) (b,v) ≠ 0 := by
  obtain ⟨u,hu⟩ := nonzero hn b hb
  have ho : IsOpen {w : R n | eval (b,v+w) ≠ 0} :=
    isOpen_ne_fun (smooth.continuous.comp (continuous_const.prodMk (continuous_const.add continuous_id)))
      continuous_const
  obtain ⟨a,ha⟩ := (denseRange_denseSeq (R n)).exists_mem_open ho
    ⟨u-v,by simpa using hu⟩
  let w := denseSeq (R n) a
  let f := fun t : ℝ => eval ((b,v)+t • (0,w))
  have hs : ContDiff ℝ ω f := smooth.comp (by fun_prop)
  have han : AnalyticOnNhd ℝ f univ := hs.analyticOnNhd
  have hne : analyticOrderAt f 0 ≠ ⊤ := by
    intro he
    have eq := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      isPreconnected_univ (Set.mem_univ 0) (analyticOrderAt_eq_top.mp he)
    apply ha
    simpa [f,w] using eq (Set.mem_univ 1)
  obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp hne
  obtain ⟨lo,hi⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (han 0 (mem_univ _))).mp hk.symm
  cases k with
  | zero => exact (hi (by simpa [f] using hz)).elim
  | succ k =>
    refine ⟨a,k,?_,?_⟩
    · simpa only [f,line,zero_smul,add_zero] using lo k (by omega)
    · simpa only [f,line,zero_smul,add_zero] using hi
end Wave3.Waring.Strata
