module

public import ym_mass_gap.opposite.staple

/-! A direct comparison against the same Wilson law with the far
measurement erased. Both sides retain the earlier near readings. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Opposite.Reveal
open YMMassGap.Opposite.Field
variable {L T : ℕ} [NeZero L] [NeZero T]
  {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

abbrev Pair (L T : ℕ) := Config4 L T × Config4 L T

/-- Only the distributions of the staple sums have to be coupled. -/
structure Match (b : ℝ) (e : Link4 L T) (F G : Config4 L T → ℝ) where
  ρ : Measure (Pair L T)
  [prob : IsProbabilityMeasure ρ]
  left : ∀ a : Vec → ℝ, Continuous a →
    wilsonExpect4 L T b (fun U => a (external b e U)*F U) =
      wilsonExpect4 L T b F * ∫ p, a (external b e p.1) ∂ρ
  right : ∀ a : Vec → ℝ, Continuous a →
    wilsonExpect4 L T b (fun U => a (external b e U)*G U) =
      wilsonExpect4 L T b G * ∫ p, a (external b e p.2) ∂ρ

attribute [instance] Match.prob

variable {b : ℝ} {e : Link4 L T} {F G : Config4 L T → ℝ}

def Match.plan (m : Match b e F G) (M : Observation SU2 J) : Plan J where
  Ω := Pair L T
  ρ := m.ρ
  M := M
  V := fun p => external b e p.1
  W := fun p => external b e p.2
  left := (cont_external _ _).comp continuous_fst
  right := (cont_external _ _).comp continuous_snd

def Match.bill (m : Match b e F G) :=
  ∫ p, price (external b e p.1) (external b e p.2) ∂m.ρ

lemma expectation_nn (b : ℝ) (h : ∀ U, 0 ≤ F U) : 0 ≤ wilsonExpect4 L T b F :=
  mul_nonneg (inv_pos.mpr (wilsonPartition4_pos L T b)).le
    (integral_nonneg fun U => mul_nonneg (h U) (exp_pos _).le)

def extend (M : Observation SU2 J) (e : Link4 L T) (F : I → Config4 L T → ℝ)
    (r : I × J ≃ K) (k : K) (U : Config4 L T) := M.mask (r.symm k).2 (U e)*F (r.symm k).1 U

theorem append (hL : 2 ≤ L) (hT : 2 ≤ T) (M : Observation SU2 J)
    {A B : I → Config4 L T → ℝ} {c : ℝ}
    (prev : Tree I (fun i => wilsonExpect4 L T b (A i)) (fun i => wilsonExpect4 L T b (B i)) c)
    (ca : ∀ i, Continuous (A i)) (cb : ∀ i, Continuous (B i))
    (na : ∀ i U, 0 ≤ A i U) (nb : ∀ i U, 0 ≤ B i U)
    (oa : ∀ i, Blind e (A i)) (ob : ∀ i, Blind e (B i))
    (r : I × J ≃ K) (m : ∀ i, Match b e (A i) (B i)) :
    Tree K (fun k => wilsonExpect4 L T b (extend M e A r k))
      (fun k => wilsonExpect4 L T b (extend M e B r k))
      (c + ∑ i, √(wilsonExpect4 L T b (A i))*√(wilsonExpect4 L T b (B i))*(m i).bill) := by
  refine Tree.next prev (fun i => expectation_nn b (na i)) (fun i => expectation_nn b (nb i))
    r (fun i => (m i).plan M) ?_ ?_
  · intro i j
    unfold extend
    simp only [Equiv.symm_apply_apply]
    rw [fresh b e hL hT M (ca i) (oa i) j]
    exact (m i).left _ (cont_reading M j)
  · intro i j
    unfold extend
    simp only [Equiv.symm_apply_apply]
    rw [fresh b e hL hT M (cb i) (ob i) j]
    exact (m i).right _ (cont_reading M j)



open Torus
section Ends
variable {t : ℕ} [NeZero (2*t)] (b : ℝ) (ht : 0 < t) (M : Observation (Spatial L) I)

def nearMask (t : ℕ) [NeZero (2*t)] (i : I) (U : Config4 L (2*t)) := M.mask i (readAt 0 U)
def farMask (ht : 0 < t) (j : I) (U : Config4 L (2*t)) := M.mask j (readAt (middleAt t ht) U)
def same (k : I × I) :=
  wilsonExpect4 L (2*t) b (fun U => nearMask M t k.1 U * farMask M ht k.2 U)
def separate (k : I × I) :=
  wilsonExpect4 L (2*t) b (nearMask M t k.1) * wilsonExpect4 L (2*t) b (farMask M ht k.2)

lemma start :
    Tree I (fun i => wilsonExpect4 L (2*t) b (farMask M ht i))
      (fun i => wilsonExpect4 L (2*t) b
        (fun _ => wilsonExpect4 L (2*t) b (farMask M ht i))) 0 := by
  have hs := regular_cont (continuous_wilsonAction4 (L:=L) (T:=2*t) b)
  have eq (a : ℝ) : wilsonExpect4 L (2*t) b (fun _ => a) = a :=
    gibbsExpect_const hs.1 hs.2 _
  simp_rw [eq]
  exact Tree.start _

theorem visible_dist :
    let μ := links su2Haar (Cube L L L × Fin 3)
    let K := fullSlab L t b
    2 * (twins M).visible (μ.prod μ) (joint μ K) (independent μ K) =
      dist (same b ht M) (separate b ht M) := by
  have gl := slab_gluing (ν:=su2Haar) (su2 b) (shift₃ L L L)
  obtain ⟨_,l,hl,d⟩ := gl.levels
  have hp := (pow_pos (pow_pos hl t) 2).trans_le (d t ht).lower
  have hc := gl.cont t ht
  dsimp only
  rw [visible_eq (twins M) (joint_cont hc) (independent_cont hc)
    (joint_norm hc hp) (independent_norm hp)]
  refine Finset.sum_congr rfl ?_
  rintro ⟨i,j⟩ _
  rw [independent_mix M i j]
  unfold same separate nearMask farMask
  dsimp only
  rw [marked_wilson b ht (M.cont i) (M.cont j),near_avg b ht (M.cont i),far_avg b ht (M.cont j)]
  rfl

end Ends

variable {t : ℕ} [NeZero (2*t)] [NeZero (side t)]

theorem loss_bound (b : ℝ) (ht : 0 < t) (M : Fine (su2 b) t I)
    {r : ℝ} (p : Tree (I × I) (same b ht M.obs) (separate b ht M.obs) r) :
    2*loss (su2 b) su2Haar t ≤ r + 1/4096 := by
  have a := product_bound su2Haar M ht
  have c := (visible_dist b ht M.obs).le.trans p.bound
  dsimp only [loss,shiftAt,fullSlab,space] at *
  have m := microscopic (Cube (side t) (side t) (side t) × Fin 3)
  linarith only [m,c,a]

theorem calibrate (b : ℝ) (ht : 2000 ≤ t) (M : Fine (su2 b) t I)
    {r : ℝ} (p : Tree (I × I) (same b (by omega : 0 < t) M.obs)
      (separate b (by omega : 0 < t) M.obs) r)
    (small : r ≤ 1/600) :
    ThermalBridge.pressure (table (su2 b) su2Haar) (6*t) ≤ 1/2000 ∧
    Test (table (su2 b) su2Haar) (6*t) := by
  apply calibrated ht
  linarith only [loss_bound b (by omega : 0 < t) M p,small]

end YMMassGap.Opposite.Reveal
