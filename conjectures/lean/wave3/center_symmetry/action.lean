module
public import wave3.center_symmetry.statement
@[expose] public section
noncomputable section
namespace Wave3.Center
open YMMassGap

theorem active_finite (N R : ℕ) : Set.Finite {l | active 0 N R l} := by
  have hs := Set.finite_Icc (-(R:ℤ)) R
  have ht := Set.finite_Icc (0:ℤ) N
  refine ((hs.prod (hs.prod (hs.prod ht))).prod (Set.finite_univ (α := Fin 4))).subset ?_
  rintro ⟨⟨x,y,z,t⟩,i⟩ ⟨hi,hs',_⟩
  simp only [interior,time] at hi
  simp only [spatial,abs_lt] at hs'
  simp only [Set.mem_prod,Set.mem_Icc,Set.mem_univ,and_true]
  split at hi <;> omega

/-- A face is indexed by its base vertex and two strictly increasing axes.
Each positive link occurs in the holonomy directly or with inverse. -/
abbrev Face := SiteZ4 × Fin 4 × Fin 4

def edges (p : Face) : Finset LinkZ4 :=
  {(p.1,p.2.1),(stepSiteZ4 p.1 p.2.1,p.2.2),(stepSiteZ4 p.1 p.2.2,p.2.1),(p.1,p.2.2)}

def touched (N R : ℕ) : Set Face :=
  {p | p.2.1 < p.2.2 ∧ ∃ l ∈ edges p, active 0 N R l}

lemma touched_finite (N R : ℕ) : (touched N R).Finite := by
  let S : Set SiteZ4 := Prod.fst '' {l | active 0 N R l}
  have hs : S.Finite := (active_finite N R).image _
  have ht := hs.union (Set.finite_iUnion (fun i : Fin 4 => hs.image (fun z => backSiteZ4 z i)))
  refine (ht.prod (Set.finite_univ (α := Fin 4 × Fin 4))).subset ?_
  rintro ⟨z,i,j⟩ ⟨_,l,hl,ha⟩
  refine ⟨?_,Set.mem_univ _⟩
  have h : l.1 ∈ S := ⟨l,ha,rfl⟩
  simp only [edges,Finset.mem_insert,Finset.mem_singleton] at hl
  rcases hl with rfl|rfl|rfl|rfl
  · exact Or.inl h
  · exact Or.inr (Set.mem_iUnion.mpr ⟨i,_,h,backSiteZ4_stepSiteZ4 z i⟩)
  · exact Or.inr (Set.mem_iUnion.mpr ⟨j,_,h,backSiteZ4_stepSiteZ4 z j⟩)
  · exact Or.inl h

private lemma touched_mono {N r R : ℕ} (h : r ≤ R) : touched N r ⊆ touched N R := by
  rintro p ⟨hi,l,hl,ha,hx,hy⟩
  refine ⟨hi,l,hl,ha,?_⟩
  unfold spatial at *
  omega

private lemma time_step (z : SiteZ4) (i : Fin 4) :
    (stepSiteZ4 z i).2.2.2 = z.2.2.2 + if i = 3 then 1 else 0 := by
  fin_cases i <;> simp [stepSiteZ4]

/-- Every plaquette meeting the active links is wholly visible in the slab,
including the boundary spatial links at times 0 and N. -/
lemma touched_local {N R : ℕ} {p : Face} (h : p ∈ touched N R) :
    ∀ l ∈ edges p, strip 0 N l := by
  rcases p with ⟨z,i,j⟩
  obtain ⟨hij,k,hk,ha,_⟩ := h
  change i < j at hij
  have hi : i ≠ 3 := by omega
  intro l hl
  simp only [edges,Finset.mem_insert,Finset.mem_singleton] at hk hl
  rcases hk with rfl|rfl|rfl|rfl <;> rcases hl with rfl|rfl|rfl|rfl <;>
    simp only [strip,interior,time_step,hi,ite_false,time] at ha ⊢ <;>
    by_cases hj : j = 3 <;> simp [hj] at ha ⊢ <;> omega

def faceWeight (β : ℝ) (p : Face) (U : ConfigZ4) : ℝ :=
  β * SU2.normTrace (plaquetteHolZ4 U p.1 p.2.1 p.2.2)

private lemma face_eq (β : ℝ) (p : Face) (U V : ConfigZ4)
    (h : ∀ l ∈ edges p, U l = V l) : faceWeight β p U = faceWeight β p V := by
  unfold faceWeight plaquetteHolZ4
  rw [h (p.1,p.2.1) (by simp [edges]),h (p.1,p.2.2) (by simp [edges]),
    h (stepSiteZ4 p.1 p.2.1,p.2.2) (by simp [edges]),
    h (stepSiteZ4 p.1 p.2.2,p.2.1) (by simp [edges])]

/-- Wilson convention, counting each unoriented plaquette once. -/
def wilsonAction (β : ℝ) (N R : ℕ) : Obs :=
  fun U => ∑ p ∈ (touched_finite N R).toFinset, faceWeight β p U

lemma wilson_cont (β : ℝ) (N R : ℕ) : Continuous (wilsonAction β N R) := by
  unfold wilsonAction
  apply continuous_finsetSum
  intro p _
  have ev (l : LinkZ4) : Continuous (fun U : ConfigZ4 => U l) := continuous_apply _
  have hh : Continuous (fun U => plaquetteHolZ4 U p.1 p.2.1 p.2.2) := by
    unfold plaquetteHolZ4
    exact (((ev (p.1,p.2.1)).mul (ev (stepSiteZ4 p.1 p.2.1,p.2.2))).mul
      (ev (stepSiteZ4 p.1 p.2.2,p.2.1)).inv).mul (ev (p.1,p.2.2)).inv
  exact continuous_const.mul (SU2.continuous_normTrace.comp hh)

lemma wilson_local (β : ℝ) (N R : ℕ) : Local 0 N (wilsonAction β N R) := by
  intro U V h
  exact Finset.sum_congr rfl fun p hp => face_eq β p U V fun l hl =>
    h l (touched_local ((touched_finite N R).mem_toFinset.mp hp) l hl)

lemma wilson_exterior (β : ℝ) (N r R : ℕ) (h : r ≤ R) :
    Exterior 0 N r (fun U => wilsonAction β N R U - wilsonAction β N r U) := by
  intro U V he
  have hs : (touched_finite N r).toFinset ⊆ (touched_finite N R).toFinset :=
    Set.Finite.toFinset_mono (touched_mono h)
  simp only [wilsonAction,← Finset.sum_sdiff_eq_sub hs]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hp,hq⟩ := Finset.mem_sdiff.mp hp
  have hi := ((touched_finite N R).mem_toFinset.mp hp).1
  exact face_eq β p U V fun l hl => he l fun ha =>
    hq ((touched_finite N r).mem_toFinset.mpr ⟨hi,l,hl,ha⟩)
end Wave3.Center
