module
public import wave3.minimum_width.statement
public import Mathlib.Tactic.LinearCombination
@[expose] public section
noncomputable section
namespace Wave3.Width
open Finset
abbrev U := ℝ × ℝ × ℝ
def w (B : V) (i : Fin 5) := if B i = 0 then (1:ℝ) else B i

def form (B : V) : LinearMap.BilinForm ℝ V :=
  LinearMap.mk₂ ℝ (fun x y => ∑ i, w B i * x i * y i)
    (by intros; simp [mul_add,add_mul,sum_add_distrib])
    (by intros; simp [mul_sum]; apply sum_congr rfl; intros; ring)
    (by intros; simp [mul_add,sum_add_distrib])
    (by intros; simp [mul_sum]; apply sum_congr rfl; intros; ring)

lemma nd (B : V) : (form B).Nondegenerate := by
  have hw (i : Fin 5) : w B i ≠ 0 := by unfold w; split <;> simp_all
  constructor <;> intro x h <;> funext i <;>
    have e := h (Pi.single i 1) <;>
    simpa [form,Pi.single_apply,ite_mul,mul_ite,hw] using e

def col (A B C : V) : U →ₗ[ℝ] V where
  toFun r i := if B i = 0 then 0 else r.1*A i + r.2.1*C i + r.2.2*B i
  map_add' x y := by funext i; simp; split <;> ring
  map_smul' t x := by funext i; simp; split <;> ring

lemma null (A B C : V) (h : ∀ t s : ℝ, ∑ i, B i * (A i + t*C i + s*B i)^2 = 0)
    (r : U) : form B (col A B C r) (col A B C r) = 0 := by
  rcases r with ⟨a,t,s⟩
  have e := h t s
  have f := h (-t) (-s)
  have g := h 0 0
  calc
    _ = (a^2-1) * (∑ i, B i * (A i + 0*C i + 0*B i)^2) +
        ((1+a)/2) * (∑ i, B i * (A i + t*C i + s*B i)^2) +
        ((1-a)/2) * (∑ i, B i * (A i + -t*C i + -s*B i)^2) := by
          simp only [form,LinearMap.mk₂_apply,mul_sum,← sum_add_distrib]
          apply sum_congr rfl
          intro i _
          by_cases hi : B i = 0
          · simp [col,hi]
          · simp [col,w,hi]; ring
    _ = 0 := by rw [e,f,g]; ring

lemma dependence (A B C : V) (h : ∀ t s : ℝ, ∑ i, B i * (A i + t*C i + s*B i)^2 = 0) :
    ∃ r : U, col A B C r = 0 ∧ r ≠ 0 := by
  let L := col A B C
  have sub : L.range ≤ (form B).orthogonal L.range := by
    rintro _ ⟨x,rfl⟩
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    rintro _ ⟨y,rfl⟩
    have e := null A B C h (x+y)
    have sym : form B (L x) (L y) = form B (L y) (L x) := by
      simp only [form,LinearMap.mk₂_apply]
      apply sum_congr rfl; intros; ring
    change form B (L (x+y)) (L (x+y)) = 0 at e
    simp only [map_add,LinearMap.add_apply,sym] at e
    have ex : form B (L x) (L x) = 0 := null A B C h x
    have ey : form B (L y) (L y) = 0 := null A B C h y
    linarith
  by_contra! h'
  have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp
    (LinearMap.ker_eq_bot'.mpr h')
  have e := Submodule.finrank_mono sub
  rw [LinearMap.BilinForm.finrank_orthogonal (nd B),LinearMap.finrank_range_of_inj hinj] at e
  simp [U,V,Module.finrank_prod] at e

lemma slope (A C : V) (t : ℝ) :
    HasDerivAt (Cubic A C) (3 * ∑ i, C i * (A i + t*C i)^2) t := by
  have d (i : Fin 5) := (((hasDerivAt_id' t).mul_const (C i)).const_add (A i)).pow 3
  have e := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => d i)
  unfold Cubic
  convert e using 1
  simp only [mul_sum]
  apply sum_congr rfl
  intros
  norm_num
  ring

theorem ruled : RuledObstruction := by
  intro A B C supp h
  have z : ∑ i, B i ^ 2 * C i = 0 := by
    calc
      _ = ((∑ i, B i * (A i + 1*C i + 1*B i)^2) -
           (∑ i, B i * (A i + 1*C i + 0*B i)^2) -
           (∑ i, B i * (A i + 0*C i + 1*B i)^2) +
           (∑ i, B i * (A i + 0*C i + 0*B i)^2)) / 2 := by
        rw [← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib,Finset.sum_div]
        apply sum_congr rfl
        intros; ring
      _ = 0 := by simp only [h]; norm_num
  obtain ⟨⟨a,b,c⟩,he,hne⟩ := dependence A B C h
  have rel (i : Fin 5) (hi : B i ≠ 0) : a*A i + b*C i + c*B i = 0 := by
    simpa [col,hi] using congrFun he i
  suffices ∃ t : ℝ, ∑ i, C i * (A i + t*C i)^2 = 0 by
    obtain ⟨t,ht⟩ := this
    exact ⟨t,by simpa only [ht,mul_zero] using slope A C t⟩
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      have hc : c ≠ 0 := fun hc => hne (by subst c; rfl)
      refine ⟨0,Finset.sum_eq_zero fun i _ => ?_⟩
      have hi : B i = 0 := by
        by_contra hi
        have r := rel i hi
        simp [hc,hi] at r
      rw [supp i hi,zero_mul]
    refine ⟨0,?_⟩
    calc
      _ = (-c/b) * ∑ i, B i * (A i + 0*C i + 0*B i)^2 := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        by_cases hi : B i = 0
        · simp [hi,supp i hi]
        have e : C i = (-c/b)*B i := by
          field_simp
          linarith [rel i hi]
        rw [e]; ring
      _ = 0 := by rw [h,mul_zero]
  · refine ⟨b/a,?_⟩
    calc
      _ = (-c/a)^2 * ∑ i, B i ^ 2 * C i := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        by_cases hi : B i = 0
        · simp [hi,supp i hi]
        have e : A i + b/a*C i = (-c/a)*B i := by
          field_simp
          linarith [rel i hi]
        rw [e]; ring
      _ = 0 := by rw [z,mul_zero]

lemma onto {t f : ℝ → ℝ} (ht : Continuous t) (hf : Continuous f)
    (inv : Function.LeftInverse f t) : Function.Surjective t := by
  have closed : IsClosed (Set.range t) := by
    have e : Set.range t = {x | t (f x) = x} := by
      ext x
      exact ⟨by rintro ⟨y,rfl⟩; exact congrArg t (inv y),fun h => ⟨f x,h⟩⟩
    rw [e]
    exact isClosed_eq (ht.comp hf) continuous_id
  have op : IsOpen (Set.range t) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x,rfl⟩
    obtain h|h := ht.strictMono_of_inj inv.injective
    · apply Filter.mem_of_superset (Ioo_mem_nhds (h (sub_one_lt x)) (h (lt_add_one x)))
      exact Set.Ioo_subset_Icc_self.trans ((isPreconnected_range ht).ordConnected.out
        (Set.mem_range_self _) (Set.mem_range_self _))
    · apply Filter.mem_of_superset (Ioo_mem_nhds (h (lt_add_one x)) (h (sub_one_lt x)))
      exact Set.Ioo_subset_Icc_self.trans ((isPreconnected_range ht).ordConnected.out
        (Set.mem_range_self _) (Set.mem_range_self _))
  exact Set.range_eq_univ.mp (IsClopen.eq_univ ⟨closed,op⟩ (Set.range_nonempty _))

theorem no_reparam (A B C : V) (supp : ∀ i, B i = 0 → C i = 0)
    (t : ℝ → ℝ) (dt : Differentiable ℝ t)
    (h : ∀ y s : ℝ, ∑ i, (A i + t y*C i + s*B i)^3 = y) : False := by
  have inv : Function.LeftInverse (Cubic A C) t := fun y => by
    simpa [Cubic] using h y 0
  have sur := onto dt.continuous (continuous_iff_continuousAt.mpr fun x => (slope A C x).continuousAt) inv
  have mix (r s : ℝ) : ∑ i, B i * (A i + r*C i + s*B i)^2 = 0 := by
    obtain ⟨y,rfl⟩ := sur r
    let P (u : ℝ) := ∑ i, (A i + t y*C i + u*B i)^3
    have e (u : ℝ) : P u = y := h y u
    calc
      _ = (8*(P (s+1)-P (s-1))-(P (s+2)-P (s-2)))/36 := by
        unfold P
        rw [← sum_sub_distrib,← sum_sub_distrib,mul_sum,← sum_sub_distrib,Finset.sum_div]
        apply sum_congr rfl
        intros; ring
      _ = 0 := by simp only [e]; ring
  obtain ⟨r,hr⟩ := ruled A B C supp mix
  obtain ⟨y,rfl⟩ := sur r
  have e := hr.comp y (dt y).hasDerivAt
  rw [inv.id,zero_mul] at e
  exact zero_ne_one (e.unique (hasDerivAt_id y))
end Wave3.Width
