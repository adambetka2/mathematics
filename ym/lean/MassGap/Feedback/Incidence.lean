module

public import MassGap.Lattice.Slab.Decay

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace YMMassGap.Feedback

theorem insert_le {ι : Type*} [DecidableEq ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (a : ι) (s : Finset ι) : ∑ i ∈ insert a s, w i ≤ w a + ∑ i ∈ s, w i := by
  by_cases ha : a ∈ s
  · rw [insert_eq_of_mem ha]
    exact le_add_of_nonneg_left (hw a)
  · exact le_of_eq (sum_insert ha)

theorem union_le {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {w : κ → ℝ} (hw : ∀ i, 0 ≤ w i) (s : Finset ι) (F : ι → Finset κ) :
    ∑ i ∈ s.biUnion F, w i ≤ ∑ j ∈ s, ∑ i ∈ F j, w i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have eq : (insert a s).biUnion F = F a ∪ s.biUnion F := by ext; simp
    rw [eq,sum_insert ha]
    refine le_trans ?_ (add_le_add le_rfl ih)
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => hw i)

variable {L T : ℕ} [NeZero L] [NeZero T]
abbrev Face (L T : ℕ) := Site4 L T × (Fin 4 × Fin 4)
variable (w : Link4 L T → ℝ) (hw : ∀ i, 0 ≤ w i)

def rest (e : Link4 L T) (p : Face L T) :=
  ∑ f ∈ (plaqLinks4 p.1 p.2.1 p.2.2).erase e, w f

def six (x : Site4 L T) (μ γ : Fin 4) :=
  w (stepSite4 x γ, μ) + w (x,γ) + w (stepSite4 x μ,γ) +
  w (backSite4 x γ,μ) + w (backSite4 x γ,γ) + w (stepSite4 (backSite4 x γ) μ,γ)

theorem row_eq (b : ℝ) (e : Link4 L T) :
    ∑ f, wilson4DMatrix (b/4) e f * w f = b * ∑ p ∈ incidentPlaqs4 e, rest w e p := by
  have he (f : Link4 L T) : wilson4DMatrix (b/4) e f * w f =
      ∑ p ∈ incidentPlaqs4 e,
        if f ∈ (plaqLinks4 p.1 p.2.1 p.2.2).erase e then b * w f else 0 := by
    unfold wilson4DMatrix
    by_cases h : f = e
    · simp [h]
    · simp only [h,↓reduceIte,sum_mul,mem_erase,ne_eq,not_false_eq_true,true_and]
      refine sum_congr rfl fun p _ => ?_
      split <;> ring
  simp_rw [he]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_filter,rest,mul_sum]
  congr 1
  ext
  simp

include hw

theorem three (x : Site4 L T) (i j : Fin 4) (e : Link4 L T)
    (he : e ∈ plaqLinks4 x i j) :
    rest w e (x,i,j) + w e ≤ w (x,i) + w (stepSite4 x i,j) +
        w (stepSite4 x j,i) + w (x,j) := by
  change (∑ f ∈ (plaqLinks4 x i j).erase e, w f) + w e ≤ _
  rw [sum_erase_add _ _ he]
  unfold plaqLinks4
  refine (insert_le hw _ _).trans ?_
  refine (add_le_add le_rfl (insert_le hw _ _)).trans ?_
  refine (add_le_add le_rfl (add_le_add le_rfl (insert_le hw _ _))).trans ?_
  rw [sum_singleton]
  exact le_of_eq (by ring)

theorem adjacent (x : Site4 L T) (μ γ : Fin 4) :
    let p : Fin 4 × Fin 4 := if μ < γ then (μ,γ) else (γ,μ)
    ∑ q ∈ ({(x,p),(backSite4 x γ,p)} : Finset (Face L T)), rest w (x,μ) q ≤
      six w x μ γ := by
  have hr (q : Face L T) : 0 ≤ rest w (x,μ) q := sum_nonneg fun f _ => hw f
  intro p
  refine (insert_le hr _ _).trans ?_
  rw [sum_singleton]
  unfold six
  dsimp only [p]
  split
  · have h₁ := three w hw x μ γ (x,μ) (by simp [plaqLinks4])
    have h₂ := three w hw (backSite4 x γ) μ γ (x,μ) (by simp [plaqLinks4,stepSite4_backSite4])
    rw [stepSite4_backSite4] at h₂
    linarith only [h₁,h₂]
  · have h₁ := three w hw x γ μ (x,μ) (by simp [plaqLinks4])
    have h₂ := three w hw (backSite4 x γ) γ μ (x,μ) (by simp [plaqLinks4,stepSite4_backSite4])
    rw [stepSite4_backSite4] at h₂
    linarith only [h₁,h₂]

theorem row_le {b : ℝ} (hb : 0 ≤ b) (x : Site4 L T) (μ : Fin 4) :
    ∑ f, wilson4DMatrix (b/4) (x,μ) f * w f ≤
      b * ∑ γ : Fin 4, if γ ≠ μ then six w x μ γ else 0 := by
  rw [row_eq,← sum_filter]
  apply mul_le_mul_of_nonneg_left _ hb
  have hr (q : Face L T) : 0 ≤ rest w (x,μ) q := sum_nonneg fun f _ => hw f
  unfold incidentPlaqs4
  exact (union_le hr _ _).trans (sum_le_sum fun γ _ => adjacent w hw x μ γ)

end YMMassGap.Feedback
