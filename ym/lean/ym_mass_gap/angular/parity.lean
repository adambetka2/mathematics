module

public import ym_mass_gap.angular.many

/-! Resolve a coherent sum by the set of links on which each term changes
sign under the central element of SU(2). The supports may overlap. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Real MeasureTheory Finset
namespace YMMassGap.Angular
open MasterAssembly.SU2SchwingerDyson Holonomy
variable {L T : ℕ} [NeZero L] [NeZero T]
variable {F G : Config4 L T → ℝ} {e : Link4 L T} {b : ℝ}

open Polynomial
variable {s : Finset (Link4 L T)} {m d : ℕ} {ι : Type*}

omit [NeZero L] [NeZero T] in
lemma Band.add {i : Fin 3} (h : Band e i m F) (h' : Band e i m G) :
    Band e i m (fun U => F U + G U) := by
  intro U
  obtain ⟨P,Q,p,q,w⟩ := h U
  obtain ⟨R,S,r,s,v⟩ := h' U
  refine ⟨P+R,Q+S,(natDegree_add_le _ _).trans (max_le p r),
    (natDegree_add_le _ _).trans (max_le q s),fun t => ?_⟩
  simp only [w,v,eval_add]
  ring

omit [NeZero L] [NeZero T] in
lemma Blind.band (h : Blind e F) (i : Fin 3) (m : ℕ) : Band e i m F :=
  fun U => ⟨C (F U),0,by simp,by simp,fun t => by simp [h _ _]⟩

def superpose (I : Finset ι) (H : ι → Config4 L T → ℝ) (U : Config4 L T) :=
  ∑ j ∈ I, H j U

omit [NeZero L] [NeZero T] in
lemma superpose_obs {I : Finset ι} {H : ι → Config4 L T → ℝ}
    (obs : ∀ j ∈ I, Observable (H j)) : Observable (superpose I H) := by
  classical
  unfold superpose
  induction I using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .const _
  | @insert j I hj ih =>
    simp only [sum_insert hj]
    exact add_obs (obs j (mem_insert_self _ _)) (ih fun l hl => obs l (mem_insert_of_mem hl))

omit [NeZero L] [NeZero T] in
lemma superpose_band {I : Finset ι} {H : ι → Config4 L T → ℝ}
    (h : ∀ j ∈ I, Band e 0 m (H j)) : Band e 0 m (superpose I H) := by
  classical
  unfold superpose
  induction I using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact Blind.band (F:=fun _ => 0) (e:=e) (fun _ _ => rfl) _ _
  | @insert j I hj ih =>
    simp only [sum_insert hj]
    exact (h j (mem_insert_self _ _)).add (ih fun l hl => h l (mem_insert_of_mem hl))

/-- The selected links in A are odd. All other selected links are absent.
The unselected links can affect the observable without restriction. -/
def Tagged (s A : Finset (Link4 L T)) (F : Config4 L T → ℝ) : Prop :=
  (∀ e ∈ s, e ∉ A → Blind e F) ∧
  (∀ e ∈ A, ∀ U, F (singleLinkMul e (rotPath 0 π) U) = -F U)

variable {I : Finset ι} {A : ι → Finset (Link4 L T)} {H : ι → Config4 L T → ℝ}

omit [NeZero L] [NeZero T] in
lemma Tagged.erase {R : Finset (Link4 L T)} (h : Tagged s R F) (e : Link4 L T) :
    Tagged (s.erase e) (R.erase e) F := by
  refine ⟨fun l hl ne => h.1 l (mem_erase.mp hl).2 ?_,fun l hl => h.2 l (mem_erase.mp hl).2⟩
  exact fun a => ne (mem_erase.mpr ⟨(mem_erase.mp hl).1,a⟩)

lemma zero_error (b : ℝ) (F : Config4 L T → ℝ) :
    error b F (fun _ => 0) = pair b F F := by simp [error,pair,sq]

lemma tag_response (b : ℝ) (h : ∀ j ∈ I, Tagged s (A j) (H j)) (he : e ∈ s) :
    response b e (rotPath 0 π) (superpose I H) =
      4 * pair b (superpose (I.filter fun j => e ∈ A j) H)
        (superpose (I.filter fun j => e ∈ A j) H) := by
  let X := superpose (I.filter fun j => e ∈ A j) H
  have eq (U : Config4 L T) : superpose I H (singleLinkMul e (rotPath 0 π) U) -
      superpose I H U = -2 * X U := by
    unfold X superpose
    rw [← sum_sub_distrib,sum_filter,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    by_cases t : e ∈ A j
    · rw [(h j hj).2 e t U,ite_eq_left t]; ring
    · rw [(h j hj).1 e he t _ U,ite_eq_right t]; ring
  have w : (fun U => (superpose I H (singleLinkMul e (rotPath 0 π) U) - superpose I H U)^2) =
      (fun U => 4 * (X U * X U)) := by funext U; rw [eq]; ring
  rw [response,error,w,Holonomy.expect_mul]
  rfl

lemma count_tags (b : ℝ) (H : ι → Config4 L T → ℝ)
    (size : ∀ j ∈ I, A j ⊆ s ∧ (A j).card = d) :
    ∑ e ∈ s, (∑ j ∈ I.filter (fun j => e ∈ A j), pair b (H j) (H j)) =
      (d:ℝ) * ∑ j ∈ I, pair b (H j) (H j) := by
  simp_rw [sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have eq : s.filter (fun e => e ∈ A j) = A j := by
    ext e
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun h => (size j hj).1 h
  rw [← sum_filter,eq,sum_const,(size j hj).2,nsmul_eq_mul]

end YMMassGap.Angular
