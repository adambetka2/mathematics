module
public import wave3.killing_data.seed
@[expose] public section
noncomputable section
namespace Wave3.KID
open Filter Topology Set
open scoped ContDiff
set_option maxHeartbeats 2000000

/-- Correction to ∇Ric matching both its trace and contracted Bianchi relation. -/
def W (f : I → ℝ) : T := fun a i j =>
  (6*f a * δ i j + f i * δ a j + f j * δ a i)/20

def target (k : S) (a : I) := 2*dot k (seedB a) - 2*tr k * tr (seedB a)

/-- Correction to ∇²K for a constant-sectional-curvature increment. -/
def L (k : S) : U := fun a b i j =>
  δ a i * k b j + δ a j * k b i + δ i j * (δ a b * tr k - k a b)/2

lemma δsym (i j : I) : δ i j = δ j i := by simp [δ,eq_comm]
lemma wsym (f : I → ℝ) (a i j : I) : W f a i j = W f a j i := by
  unfold W
  rw [δsym i j]
  ring

lemma wtr (f : I → ℝ) (a : I) : tr (W f a) = f a := by
  fin_cases a <;> norm_num [tr,W,δ,Fin.sum_univ_succ] <;> ring

lemma wdiv (f : I → ℝ) (a : I) : 2 * (∑ j, W f j a j) = f a := by
  fin_cases a <;> norm_num [W,δ,Fin.sum_univ_succ] <;> ring

lemma lsym (k : S) (a b i j : I) : L k a b i j = L k a b j i := by
  unfold L
  rw [δsym i j]
  ring

lemma lmom (k : S) (h : ∀ i j, k i j = k j i) (a i : I) : mom (L k a) i = 0 := by
  fin_cases a <;> fin_cases i <;> norm_num [mom,L,tr,δ,Fin.sum_univ_succ,
    h 0 1,h 0 2,h 1 2] <;> ring

lemma tric (Λ : ℝ) : tr (iso Λ) = 2*Λ := by
  norm_num [tr,iso,δ,Fin.sum_univ_succ]
  ring

lemma iso_curv (Λ : ℝ) (a b i j : I) :
    curv (iso Λ) a b i j = Λ/3*(δ a i*δ b j - δ a j*δ b i) := by
  rw [curv,tric]
  unfold iso
  ring

lemma iso_comm (Λ : ℝ) (k : S) (h : ∀ i j, k i j = k j i) (a b i j : I) :
    comm (iso Λ) k a b i j = Λ/3*(L k a b i j - L k b a i j) := by
  simp only [comm,iso_curv,mul_sub,sub_mul,mul_assoc,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,←Finset.mul_sum]
  simp [δ,ite_mul,mul_ite,Finset.sum_ite_eq,L,h b a,h i b,h i a,eq_comm]
  split_ifs <;> ring

def path (Λ : ℝ) (z : Data) (s : ℝ) : Data :=
  (s^2 • R z + (1-s^2) • iso Λ,
   s • K z,
   s^2 • V z + (1-s) • seedV + (s*(1-s)) • W (target (K z)),
   s • B z + (1-s) • seedB,
   s^3 • H z + (1-s) • seedH + (s*(1-s^2)*(Λ/3)) • L (K z))

@[simp] lemma path_zero (Λ : ℝ) (z : Data) : path Λ z 0 = seed Λ := by simp [path,seed]
@[simp] lemma path_one (Λ : ℝ) (z : Data) : path Λ z 1 = z := by simp [path,R,K,V,B,H]

lemma curvature_path (Λ : ℝ) (z : Data) (s : ℝ) (a b i j : I) :
    curv (R (path Λ z s)) a b i j =
      s^2*curv (R z) a b i j + (1-s^2)*curv (iso Λ) a b i j := by
  simp only [curv,tr,R,path,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
    ←Finset.mul_sum]
  ring

lemma comm_path (Λ : ℝ) (z : Data) (s : ℝ) (a b i j : I) :
    comm (R (path Λ z s)) (K (path Λ z s)) a b i j =
      s^3 * comm (R z) (K z) a b i j + s*(1-s^2)*comm (iso Λ) (K z) a b i j := by
  simp only [comm,curvature_path,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  simp only [K,path,Pi.smul_apply,smul_eq_mul]
  ring
end Wave3.KID
