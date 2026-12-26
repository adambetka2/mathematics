module

public import WeightedPullbacks.DirectionsChange

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Pullbacks.Frame

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Module LinearMap
open scoped ContDiff
variable {n a d k : ℕ}

open scoped Matrix

def entries (g : MetricJet n) (b : MI n) : Change n :=
  Matrix.of fun i j => g (slotOf i j) b

def reindex (A : Change n) (g : MetricJet n) : MetricJet n := fun i => coordinate A (g i)

def both (A : Change n) (g : MetricJet n) : MetricJet n :=
  fun i b => (A * entries g b * Aᵀ) (repT i 0) (repT i 1)

def pull (A : Change n) (g : MetricJet n) : MetricJet n := both A (reindex A g)

lemma entries_symm (g : MetricJet n) (b : MI n) : (entries g b)ᵀ = entries g b := by
  ext i j
  simp only [Matrix.transpose_apply,entries,Matrix.of_apply,slot_comm j i]

lemma entries_injective {g h : MetricJet n} (he : ∀ b, entries g b = entries h b) : g = h := by
  funext t b
  simpa only [entries,Matrix.of_apply,slot] using
    congrArg (fun M : Change n => M (repT t 0) (repT t 1)) (he b)

lemma both_entries (A : Change n) (g : MetricJet n) (b : MI n) :
    entries (both A g) b = A * entries g b * Aᵀ := by
  have he : (A * entries g b * Aᵀ)ᵀ = A * entries g b * Aᵀ := by
    simp [Matrix.transpose_mul,entries_symm,Matrix.mul_assoc]
  ext i j
  rcases indices i j with ⟨h,h'⟩|⟨h,h'⟩
  · simp [entries,both,h,h']
  · simp only [entries,Matrix.of_apply,both,h,h']
    exact congrArg (fun M : Change n => M i j) he

lemma both_mul (A B : Change n) (g : MetricJet n) :
    both A (both B g) = both (A*B) g := by
  apply entries_injective
  intro b
  simp only [both_entries,Matrix.transpose_mul,Matrix.mul_assoc]

lemma both_entry (A : Change n) (g : MetricJet n) (t : SymSlotP n 2) :
    both A g t = ∑ j, ∑ i, (A (repT t 0) i * A (repT t 1) j) • g (slotOf i j) := by
  funext b
  simp only [both,entries, Matrix.mul_apply,Matrix.of_apply,Matrix.transpose_apply,Finset.sum_mul,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma pull_mul (A B : Change n) (g : MetricJet n) :
    pull A (pull B g) = pull (A*B) g := by
  have h (x : MetricJet n) : reindex A (both B x) = both B (reindex A x) := by
    funext t
    simp only [both_entry,reindex,map_sum,map_smul]
  have h' : reindex A (reindex B g) = reindex (A*B) g := by
    ext; simp [reindex,coordinate_mul]
  rw [pull,pull,pull,h,both_mul,h']

lemma pull_one (g : MetricJet n) : pull 1 g = g := by
  have he : reindex 1 g = g := funext fun _ => coordinate_one _
  apply entries_injective
  intro b
  simp [pull,he,both_entries]

lemma origin_pull (A : Change n) (g : MetricJet n) :
    atOrigin (pull A g) = A * atOrigin g * Aᵀ := by
  change entries (both A (reindex A g)) 0 = A * entries g 0 * Aᵀ
  have he : entries (reindex A g) 0 = entries g 0 := by
    ext; simp [entries,reindex,coordinate_zero]
  rw [both_entries,he]

lemma gram_slot (z : Maps n d) (r : Fin d) (i j : Fin n) :
    gram z r (slotOf i j) = times (delta i (z r)) (delta j (z r)) := by
  rcases indices i j with ⟨h,h'⟩|⟨h,h'⟩
  · simp [gram,h,h']
  · simp only [gram,h,h']; exact funext (times_symm _ _)

def pre (A : Change n) (z : Maps n d) : Maps n d := fun r => coordinate A (z r)

lemma gram_pre (A : Change n) (z : Maps n d) (r : Fin d) (t : SymSlotP n 2) :
    gram (pre A z) r t =
      ∑ j, ∑ i, (A (repT t 0) i * A (repT t 1) j) •
        coordinate A (gram z r (slotOf i j)) := by
  change times (delta (repT t 0) (coordinate A (z r)))
    (delta (repT t 1) (coordinate A (z r))) = _
  rw [delta_coordinate,delta_coordinate,←coordinate_times,along_sum,along_sum,times_sum]
  simp only [times_sum_left,map_sum,gram_slot]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [←map_smul]
  congr 1
  funext b
  simp only [Pi.smul_apply,smul_eq_mul,times_scale,times_scale_left]
  ring


lemma term_pre (A : Change n) (w : Maps n a) (z : Maps n d) (r : Fin d)
    (o : Option (Fin a)) (t : SymSlotP n 2) :
    term (squaredJet (pre A w)) o (gram (pre A z) r t) =
      ∑ j, ∑ i, (A (repT t 0) i * A (repT t 1) j) •
        coordinate A (term (squaredJet w) o (gram z r (slotOf i j))) := by
  cases o with
  | none => exact gram_pre A z r t
  | some a =>
    rw [gram_pre]
    simp only [term,squaredJet,times_sum,coordinate_times]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    exact funext (times_scale _ _ _)

lemma pull_rows (A : Change n) (c : Assignment a d) (w : Maps n a) (z : Maps n d) :
    rows c (squaredJet (pre A w)) (pre A z) = pull A (rows c (squaredJet w) z) := by
  have he (W : Maps n a) (Z : Maps n d) (t : SymSlotP n 2) :
      rows c (squaredJet W) Z t = ∑ r, term (squaredJet W) (c r) (gram Z r t) := by
    funext b
    rw [Finset.sum_apply]
    rfl
  funext t
  rw [he,pull,both_entry]
  simp only [term_pre,reindex,he,map_sum,Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma SolvedAt.pull_back {c : Assignment a d} {g : MetricJet n}
    (h : SolvedAt c g) (A : Change n) : SolvedAt c (pull A g) := by
  obtain ⟨w,z,hw,rfl⟩ := h
  exact ⟨pre A w,pre A z,fun i => by simpa [pre,coordinate_zero] using hw i,pull_rows _ _ _ _⟩

end Wave3.Pullbacks.Frame
end
