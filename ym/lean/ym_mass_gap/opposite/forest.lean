module

public import ym_mass_gap.opposite.history

/-! Prefixes supported on a spatial tree carry zero information about the
opposite slice at any coupling. A directed tree is peeled from its sources. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Opposite.Reveal

variable {L T : ℕ} [NeZero L] [NeZero T]
  {F : Config4 L T → ℝ} (b : ℝ)

def spin (a : Site4 L T) (g : SU2) (x : Site4 L T) : SU2 :=
  if x = a then g else 1

def FixedAt (a : Site4 L T) (F : Config4 L T → ℝ) :=
  ∀ g U, F (gaugeTransform4 (spin a g) U) = F U

lemma leaf (e : Link4 L T) (openEnd : stepSite4 e.1 e.2 ≠ e.1)
    (cf : Continuous F) (inv : FixedAt e.1 F) {m : SU2 → ℝ} (cm : Continuous m) :
    wilsonExpect4 L T b (fun U => m (U e)*F U) =
      (∫ g, m g ∂su2Haar)*wilsonExpect4 L T b F := by
  let f := fun (g : SU2) (U : Config4 L T) => m (g * U e)*F U
  have eq (g : SU2) : wilsonExpect4 L T b (f g) =
      wilsonExpect4 L T b (fun U => m (U e)*F U) := by
    rw [← wilsonExpect4_gauge_invariant L T b (spin e.1 g) (fun U => m (U e)*F U)]
    have r (U : Config4 L T) : gaugeTransform4 (spin e.1 g) U e = g * U e := by
      simp [gaugeTransform4,spin,openEnd]
    simp_rw [inv g,r]
    rfl
  have w : Continuous (wilsonWeight4 (L:=L) (T:=T) b) :=
    Real.continuous_exp.comp (continuous_wilsonAction4 b)
  have hc : Continuous (fun p : SU2 × Config4 L T => f p.1 p.2 * wilsonWeight4 b p.2) :=
    ((cm.comp (continuous_fst.mul ((continuous_apply e).comp continuous_snd))).mul
      (cf.comp continuous_snd)).mul (w.comp continuous_snd)
  have h : (∫ g, wilsonExpect4 L T b (f g) ∂su2Haar) =
      wilsonExpect4 L T b (fun U => m (U e)*F U) := by simp [eq]
  rw [← h]
  unfold wilsonExpect4
  rw [integral_const_mul,integral_integral_swap (ci hc)]
  have inner (U : Config4 L T) : (∫ g, f g U * wilsonWeight4 b U ∂su2Haar) =
      (∫ g, m g ∂su2Haar) * (F U * wilsonWeight4 b U) := by
    unfold f
    rw [integral_mul_const,integral_mul_const,integral_su2Haar_mul_right,mul_assoc]
  simp_rw [inner,integral_const_mul]
  ring

def Peel (D : Finset (Link4 L T)) :=
  ∀ B : Finset (Link4 L T), B ⊆ D → B.Nonempty → ∃ e ∈ B,
    stepSite4 e.1 e.2 ≠ e.1 ∧ ∀ d ∈ B, d ≠ e → d.1 ≠ e.1 ∧ stepSite4 d.1 d.2 ≠ e.1

theorem forest (D : Finset (Link4 L T)) (tree : Peel D)
    (cf : Continuous F) (inv : ∀ e ∈ D, FixedAt e.1 F)
    (m : Link4 L T → SU2 → ℝ) (cm : ∀ e, Continuous (m e)) :
    wilsonExpect4 L T b (fun U => (∏ e ∈ D, m e (U e))*F U) =
      (∏ e ∈ D, ∫ g, m e g ∂su2Haar)*wilsonExpect4 L T b F := by
  suffices h : ∀ B : Finset (Link4 L T), B ⊆ D →
      wilsonExpect4 L T b (fun U => (∏ e ∈ B, m e (U e))*F U) =
      (∏ e ∈ B, ∫ g, m e g ∂su2Haar)*wilsonExpect4 L T b F from h D (Finset.Subset.refl _)
  intro B
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    intro hB
    rcases B.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨e,he,op,sep⟩ := tree B hB h
    let H := fun U : Config4 L T => (∏ d ∈ B.erase e, m d (U d))*F U
    have ch : Continuous H :=
      (continuous_finsetProd _ fun d _ => (cm d).comp (continuous_apply d)).mul cf
    have hfix : FixedAt e.1 H := by
      intro g U
      unfold H
      rw [inv e (hB he) g U]
      congr 1
      refine Finset.prod_congr rfl fun d hd => ?_
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hd
      obtain ⟨x,y⟩ := sep d mem ne
      simp [gaugeTransform4,spin,x,y]
    have a (U : Config4 L T) : (∏ d ∈ B, m d (U d))*F U = m e (U e)*H U := by
      unfold H
      rw [← mul_assoc,Finset.mul_prod_erase B (fun d => m d (U d)) he]
    simp_rw [a]
    rw [leaf b e op ch hfix (cm e)]
    have k := ih (B.erase e) (Finset.erase_ssubset he) ((Finset.erase_subset _ _).trans hB)
    change wilsonExpect4 L T b H = _ at k
    rw [k,← mul_assoc,Finset.mul_prod_erase B (fun d => ∫ g, m d g ∂su2Haar) he]



lemma peel_rank {D : Finset (Link4 L T)} (r : Site4 L T → ℕ)
    (one : ∀ e ∈ D, ∀ d ∈ D, d.1 = e.1 → d = e)
    (inc : ∀ e ∈ D, r e.1 < r (stepSite4 e.1 e.2)) : Peel D := by
  intro B sub nep
  obtain ⟨e,he,h⟩ := Finset.exists_min_image B (fun d => r d.1) nep
  refine ⟨e,he,fun eq => ?_,fun d hd ne => ⟨fun eq => ne (one e (sub he) d (sub hd) eq),
    fun eq => ?_⟩⟩
  · have u := inc e (sub he)
    rw [eq] at u
    exact lt_irrefl _ u
  · have v := inc d (sub hd)
    rw [eq] at v
    exact (h d hd).not_gt v

variable {t : ℕ} [NeZero (2*t)]
lemma far_fixed (ht : 0 < t) (v : Spatial L → ℝ) (x : Site4 L (2*t))
    (near : x.2.2.2 = 0) : FixedAt x (fun U => v (readAt (middleAt t ht) U)) := by
  intro g U
  dsimp only
  apply congrArg v
  funext l
  let e : Link4 L (2*t) :=
    ((l.1.1,l.1.2.1,l.1.2.2,middleAt t ht),l.2.castSucc)
  have different (y : Site4 L (2*t)) (h : y.2.2.2 = middleAt t ht) : y ≠ x := by
    rintro rfl
    have d := congrArg Fin.val (near.symm.trans h)
    simp [middleAt] at d
    omega
  have a : e.1 ≠ x := different _ rfl
  have c : stepSite4 e.1 e.2 ≠ x := by
    apply different
    rcases l with ⟨p,j⟩
    fin_cases j <;> rfl
  change gaugeTransform4 (spin x g) U e = U e
  simp [gaugeTransform4,spin,a,c]

theorem forest_independent (ht : 0 < t) (D : Finset (Link4 L (2*t))) (tree : Peel D)
    (near : ∀ e ∈ D, e.1.2.2.2 = 0)
    (m : Link4 L (2*t) → SU2 → ℝ) (cm : ∀ e, Continuous (m e))
    {v : Spatial L → ℝ} (cv : Continuous v) :
    wilsonExpect4 L (2*t) b (fun U => (∏ e ∈ D, m e (U e))*v (readAt (middleAt t ht) U)) =
      (∏ e ∈ D, ∫ g, m e g ∂su2Haar) *
        wilsonExpect4 L (2*t) b (fun U => v (readAt (middleAt t ht) U)) :=
  forest b D tree (cv.comp (read_cont _)) (fun e h => far_fixed ht v _ (near e h)) m cm

end YMMassGap.Opposite.Reveal
