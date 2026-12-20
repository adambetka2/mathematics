module
public import wave3.killing_data.path
@[expose] public section
noncomputable section
namespace Wave3.KID
open Filter Topology Set
open scoped ContDiff
set_option maxHeartbeats 2000000

lemma tr_add (a b : S) : tr (a+b) = tr a + tr b := by simp [tr,Finset.sum_add_distrib]
lemma tr_mul (s : ℝ) (a : S) : tr (s • a) = s*tr a := by simp [tr,Finset.mul_sum]
lemma dot_add (a b c : S) : dot a (b+c) = dot a b + dot a c := by
  simp [dot,mul_add,Finset.sum_add_distrib]
lemma dot_mul (r s : ℝ) (a b : S) : dot (r • a) (s • b) = r*s*dot a b := by
  simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intros
  ring

lemma mom_add (a b : T) (i : I) : mom (a+b) i = mom a i + mom b i := by
  simp only [mom,Pi.add_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intros
  ring
lemma mom_mul (s : ℝ) (a : T) (i : I) : mom (s • a) i = s * mom a i := by
  simp [mom,Finset.mul_sum,mul_sub]

variable {Λ : ℝ} {z : Data}

theorem vacuum_path (h : Vacuum Λ z) (s : ℝ) : Vacuum Λ (path Λ z s) := by
  constructor
  · intro i j
    change (s^2 • R z + (1-s^2) • iso Λ) i j = _
    simp only [R,path,Pi.smul_apply,Pi.add_apply,iso,δsym i j]
    rw [show z.1 i j = z.1 j i from h.ric i j]
  · intro i j
    change s * K z i j = s * K z j i
    rw [h.second i j]
  · intro a i j
    change s^2*V z a i j + (1-s)*seedV a i j + s*(1-s)*W (target (K z)) a i j = _
    rw [h.dric a i j,seed_vsym a i j,wsym _ a i j]
    rfl
  · intro a i j
    change s*B z a i j + (1-s)*seedB a i j = _
    rw [h.dsecond a i j,seed_bsym a i j]
    rfl
  · intro a b i j
    change s^3*H z a b i j + (1-s)*seedH a b i j + s*(1-s^2)*(Λ/3)*L (K z) a b i j = _
    rw [h.ddsecond a b i j,seed_hsym a b i j,lsym _ a b i j]
    rfl
  · intro a b i j
    rw [comm_path,iso_comm _ _ h.second,←h.commute]
    change s^3*H z a b i j + (1-s)*seedH a b i j + s*(1-s^2)*(Λ/3)*L (K z) a b i j -
      (s^3*H z b a i j + (1-s)*seedH b a i j + s*(1-s^2)*(Λ/3)*L (K z) b a i j) = _
    rw [seed_hcomm a b i j]
    ring
  · intro a
    change 2 * (∑ j, (s^2 * V z j a j + (1-s)*seedV j a j +
      s*(1-s)*W (target (K z)) j a j)) =
      tr (s^2 • V z a + (1-s) • seedV a + (s*(1-s)) • W (target (K z)) a)
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,tr_add,tr_mul,seed_trace,seed_div,wtr]
    linear_combination s^2 * h.bianchi a + s*(1-s)*wdiv (target (K z)) a
  · change tr (s^2 • R z + (1-s^2) • iso Λ) + tr (s • K z)^2 - dot (s • K z) (s • K z) = _
    rw [tr_add,tr_mul,tr_mul,tric,tr_mul,dot_mul]
    linear_combination s^2 * h.scalar
  · intro i
    change mom (s • B z + (1-s) • seedB) i = _
    rw [mom_add,mom_mul,mom_mul,h.vector,seed_vector]
    ring
  · intro a
    change tr (s^2 • V z a + (1-s) • seedV a + (s*(1-s)) • W (target (K z)) a) +
      2*tr (s • K z)*tr (s • B z a + (1-s) • seedB a) -
      2*dot (s • K z) (s • B z a + (1-s) • seedB a) = _
    simp only [tr_add,tr_mul,wtr,target,dot_add,dot_mul,seed_trace]
    linear_combination s^2 * h.dscalar a
  · intro a i
    change mom (s^3 • H z a + (1-s) • seedH a +
      (s*(1-s^2)*(Λ/3)) • L (K z) a) i = _
    simp only [mom_add,mom_mul,seed_dvector,lmom _ h.second,h.dvector,mul_zero,add_zero]
end Wave3.KID
