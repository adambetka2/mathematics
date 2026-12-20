module

public import ym_mass_gap.opposite.split_mass

/-! Compact duality reduces the test for an arbitrary change in mass and
direction to nonnegativity of two diagonal entries and a determinant. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real Set
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Opposite.Mixed
open Reveal YMMassGap.Opposite.Field
open YMMassGap.MasterAssembly.SU2SchwingerDyson

lemma rescale {A B C : ℝ} (test : ∀ p : fractions,
    2*p.val.1*p.val.2*C ≤ p.val.1^2*A+p.val.2^2*B)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2*x*y*C ≤ x^2*A+y^2*B := by
  rcases (add_nonneg (sq_nonneg x) (sq_nonneg y)).eq_or_lt with h|h
  · have z : x = 0 := by nlinarith [sq_nonneg y]
    have w : y = 0 := by nlinarith [sq_nonneg x]
    simp [z,w]
  let r := √(2/(x^2+y^2))
  have hr : 0 < r := by unfold r; positivity
  have eq : (r*x)^2 + (r*y)^2 = 2 := by
    rw [mul_pow,mul_pow,← mul_add,show r^2 = _ from Real.sq_sqrt (by positivity : 0 ≤ 2/(x^2+y^2)),
      div_mul_cancel₀ _ h.ne']
  have v := test ⟨(r*x,r*y),mul_nonneg hr.le hx,mul_nonneg hr.le hy,eq⟩
  apply le_of_mul_le_mul_left _ (pow_pos hr 2)
  dsimp only at v
  linarith only [v]

theorem determinant {A B C : ℝ} (hc : 0 ≤ C) :
    (∀ p : fractions, 2*p.val.1*p.val.2*C ≤ p.val.1^2*A+p.val.2^2*B) ↔
      0 ≤ A ∧ 0 ≤ B ∧ C^2 ≤ A*B := by
  constructor
  · intro test
    have a : 0 ≤ A := by simpa using rescale test zero_le_one le_rfl
    have b : 0 ≤ B := by simpa using rescale test le_rfl zero_le_one
    refine ⟨a,b,?_⟩
    rcases a.eq_or_lt with h|h
    · subst A
      have u := rescale test (add_nonneg b zero_le_one) hc
      linarith only [u,mul_nonneg b (sq_nonneg C)]
    apply le_of_mul_le_mul_left _ h
    linarith only [rescale test hc a]
  · rintro ⟨a,b,k⟩ ⟨⟨x,y⟩,hx,hy,h⟩
    change 0 ≤ x at hx
    change 0 ≤ y at hy
    change 2*x*y*C ≤ x^2*A+y^2*B
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    linarith only [sq_nonneg (x^2*A-y^2*B),
      mul_le_mul_of_nonneg_left k (show 0 ≤ 4*x^2*y^2 by positivity)]

variable {J : Type} [Fintype J] (M : Observation SU2 J) (R : ℝ)

def left (l : StrongDual ℝ (Pair J)) (r u : ℝ) (a : SU2) :=
  u/2+r-l ((shellLaw M R a).mass,0)
def right (l : StrongDual ℝ (Pair J)) (r u : ℝ) (b : SU2) :=
  u/2+r-l (0,(shellLaw M R b).mass)

def Admissible (l : StrongDual ℝ (Pair J)) (r u : ℝ) :=
  ∀ a b, 0 ≤ left M R l r u a ∧ 0 ≤ right M R l r u b ∧
    (r*overlap R a b)^2 ≤ left M R l r u a * right M R l r u b

theorem admissible_iff (l : StrongDual ℝ (Pair J)) {r : ℝ} (u : ℝ) (hr : 0 ≤ r) :
    Admissible M R l r u ↔ ∀ x, l (image M R x) ≤ u + r*cost R x := by
  have eq (a b : SU2) (p : fractions) :
      l (image M R (p,a,b)) ≤ u + r*cost R (p,a,b) ↔
      2*p.val.1*p.val.2*(r*overlap R a b) ≤
        p.val.1^2*left M R l r u a+p.val.2^2*right M R l r u b := by
    have d : image M R (p,a,b) = p.val.1^2 • ((shellLaw M R a).mass, (0 : J → ℝ)) +
        p.val.2^2 • ((0 : J → ℝ),(shellLaw M R b).mass) := by
      ext j <;> simp [image]
    rw [d,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    change _ ≤ u + r*(2-2*p.val.1*p.val.2*overlap R a b) ↔ _
    unfold left right
    have k := congrArg (fun t => t*(u/2+r)) p.property.2.2
    constructor <;> intro t <;> linarith only [t,k]
  constructor
  · rintro h ⟨p,a,b⟩
    exact (eq a b p).mpr ((determinant (mul_nonneg hr (le_max_left 0 _))).mpr (h a b) p)
  · intro h a b
    apply (determinant (mul_nonneg hr (le_max_left 0 _))).mp
    exact fun p => (eq a b p).mp (h _)

def Budget (p q : J → ℝ) (z : ℝ) :=
  ∀ (l : StrongDual ℝ (Pair J)) (r u : ℝ), 0 ≤ r → Admissible M R l r u → l (p,q) ≤ u+r*z

theorem budget_iff (p q : J → ℝ) (z : ℝ) :
    Budget M R p q z ↔ ∃ c ≤ z, ((p,q),c) ∈ convexHull ℝ
      (range fun x => (image M R x,cost R x)) := by
  have k : Continuous (fun a => (shellLaw M R a).mass) :=
    continuous_pi fun i => (cont_reading M i).comp
      (cont_axis.comp (continuous_const.prodMk continuous_id'))
  have f : Continuous (image M R) := by
    unfold image
    exact ((by fun_prop : Continuous (fun x : Atom => x.1.val.1^2)).smul
      (k.comp (continuous_fst.comp continuous_snd))).prodMk
        ((by fun_prop : Continuous (fun x : Atom => x.1.val.2^2)).smul
          (k.comp (continuous_snd.comp continuous_snd)))
  have g : Continuous (cost R) := by unfold cost overlap displacement qnormSq qdot;fun_prop
  rw [← dual_hull f g]
  exact ⟨fun h l r u hr a => h l r u hr ((admissible_iff M R l u hr).mpr a),
    fun h l r u hr a => h l r u hr ((admissible_iff M R l u hr).mp a)⟩


theorem finite_budget (p q : J → ℝ) (z : ℝ) :
    Budget M R p q z ↔ ∃ n ≤ 2*Fintype.card J + 2, ∃ (w : weights n) (x : Fin n → Atom),
      (∑ i, w.val i • image M R (x i)) = (p,q) ∧ (∑ i, w.val i * cost R (x i)) ≤ z := by
  rw [budget_iff]
  constructor
  · rintro ⟨c,hc,h⟩
    rw [hull_image] at h
    obtain ⟨n,h⟩ := Set.mem_iUnion.mp h
    obtain ⟨size,⟨⟨w,x⟩,eq⟩⟩ := Set.mem_iUnion.mp h
    simp only [mem_Iic,Module.finrank_prod,Module.finrank_pi,Module.finrank_self] at size
    refine ⟨n,by omega,w,x,?_,?_⟩
    · simpa only [Prod.fst_sum,Prod.smul_fst] using congrArg Prod.fst eq
    · apply le_trans _ hc
      apply le_of_eq
      simpa only [Prod.snd_sum,Prod.smul_snd,smul_eq_mul] using congrArg Prod.snd eq
  · rintro ⟨n,_,w,x,h,le⟩
    refine ⟨_,le,?_⟩
    have d : ((p,q),∑ i, w.val i * cost R (x i)) =
        ∑ i, w.val i • (image M R (x i),cost R (x i)) := by
      exact Prod.ext (by rw [Prod.fst_sum]; simp only [Prod.smul_fst,h])
        (by rw [Prod.snd_sum];simp only [Prod.smul_snd,smul_eq_mul])
    rw [d]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => w.property.1 i)
      w.property.2 (fun i _ => subset_convexHull ℝ _ (mem_range_self (x i)))

variable {M R} {p q : J → ℝ} {z : ℝ}

theorem Budget.control (h : Budget M R p q z) (hr : 0 ≤ R) : Reveal.dist p q ≤ z := by
  obtain ⟨n,_,w,x,eq,le⟩ := (finite_budget M R p q z).mp h
  have v := average M hr w.val w.property.1 x
  rw [eq] at v
  exact v.trans le

theorem of_plan {S : Type} [Fintype S] (w : S → ℝ) (hw : ∀ i, 0 ≤ w i)
    (one : ∑ i, w i = 1) (x : S → Atom)
    (eq : ∑ i, w i • image M R (x i) = (p,q))
    (le : ∑ i, w i * cost R (x i) ≤ z) : Budget M R p q z := by
  rw [budget_iff]
  refine ⟨_,le,?_⟩
  have d : ((p,q),∑ i, w i * cost R (x i)) =
      ∑ i, w i • (image M R (x i),cost R (x i)) := by
    exact Prod.ext (by rw [Prod.fst_sum];simp only [Prod.smul_fst,eq])
      (by rw [Prod.snd_sum];simp only [Prod.smul_snd,smul_eq_mul])
  rw [d]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => hw i) one
    (fun i _ => subset_convexHull ℝ _ (mem_range_self (x i)))

theorem old (d : Directions) (M : Observation SU2 J) (R : ℝ) {c : ℝ}
    (h : R/4*d.energy ≤ c) :
    Budget M R (d.law M R d.a).mass (d.law M R d.b).mass c := by
  let unit : fractions := ⟨(1,1),by norm_num,by norm_num,by norm_num⟩
  refine of_plan d.w d.nn d.unit (fun i => (unit,d.a i,d.b i)) ?_ ?_
  · ext j <;> simp [Directions.law,image,unit,shellLaw,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply]
  · apply le_trans _ h
    unfold Directions.energy
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_left_comm (R/4)]
    apply mul_le_mul_of_nonneg_left _ (d.nn _)
    change 2-2*1*1*overlap R (d.a i) (d.b i) ≤ R/4 * displacement (d.a i,d.b i)
    unfold overlap
    linarith only [le_max_right 0 (1-R/8*displacement (d.a i,d.b i))]

end YMMassGap.Opposite.Mixed
