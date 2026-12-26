module

public import WeightedPullbacks.HigherOrders

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Pullbacks.Frame

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Module LinearMap
open scoped ContDiff
variable {n a d k : ℕ}

variable {c : Assignment a d} {l : Fin n} {w W : Maps n a} {z V : Maps n d}

def Fit (c : Assignment a d) (w : Maps n a) (z : Maps n d) (g : MetricJet n) (k : ℕ) :=
  ∀ t b, deg b < k → rows c (squaredJet w) z t b = g t b

lemma Matches.trans {m : ℕ} {u v y : Maps n d} (h : Matches u v m) (h' : Matches v y m) :
    Matches u y m := fun i b hb => (h i b hb).trans (h' i b hb)

lemma Matches.refl (u : Maps n d) (m : ℕ) : Matches u u m := fun _ _ _ => rfl

lemma Matches.rows_eq {k : ℕ} (hw : Matches W w (k+2)) (hz : Matches V z (k+2))
    (c : Assignment a d) (t : SymSlotP n 2) (b : MI n) (hb : deg b ≤ k) :
    rows c (squaredJet W) V t b = rows c (squaredJet w) z t b := by
  refine Finset.sum_congr rfl fun r _ => ?_
  have he (m : MI n) (hm : m ≤ b) : gram V r t m = gram z r t m := by
    refine Wave3.JetDimension.product_agrees _ _ _ _ _ ?_ ?_ <;> intro i hi <;>
      exact hz r _ (by have := deg_mono (hi.trans hm); rw [deg_step]; omega)
  cases ho : c r with
  | none => exact he _ le_rfl
  | some i =>
    simp only [term]
    refine Wave3.JetDimension.product_agrees _ _ _ _ _ ?_ he
    intro m hm
    refine Wave3.JetDimension.product_agrees _ _ _ _ _ ?_ ?_ <;>
      intro e hh <;> exact hw i e (by have := deg_mono (hh.trans hm); omega)

lemma fill_layer {g : MetricJet n} (hr : Ready l c w z) (hk : 3 ≤ k)
    (hg : Fit c w z g k) (s : Finset (MI n)) (hs : ∀ b ∈ s, deg b = k) :
    ∃ (W : Maps n a) (V : Maps n d), Matches W w k ∧ Matches V z k ∧
      Fit c W V g k ∧ ∀ b ∈ s, ∀ t, rows c (squaredJet W) V t b = g t b := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hne : s.Nonempty
    · obtain ⟨b,hb,hmax⟩ := s.exists_max_image (priority l) hne
      obtain ⟨W,V,hw,hv,hf,hrest⟩ := ih (s.erase b) (Finset.erase_ssubset hb)
        (fun i hi => hs i (Finset.mem_of_mem_erase hi))
      have he := hs b hb
      have hr' := hr.matches (hw.mono hk) (hv.mono hk)
      obtain ⟨W',V',hw',hv',hp⟩ := nonlinear_pulse hr' b (by omega)
        (fun t => g t b - rows c (squaredJet W) V t b)
      rw [he] at hw' hv'
      refine ⟨W+W',V+V',(Matches.plus hw').trans hw,(Matches.plus hv').trans hv,?_,?_⟩
      · intro t i hi
        have hle : priority l i ≤ priority l b := Prod.Lex.le_iff.mpr (Or.inl (by
          change deg i < deg b
          omega))
        rw [hp i hle t,hf t i hi]
        simp [ne_of_apply_ne deg (show deg i ≠ deg b by omega)]
      · intro i hi t
        rw [hp i (hmax i hi) t]
        by_cases h : i = b
        · subst i
          simp
        · simp [h,hrest i (Finset.mem_erase.mpr ⟨h,hi⟩) t]
    · exact ⟨w,z,Matches.refl _ _,Matches.refl _ _,hg,fun i hi => (hne ⟨i,hi⟩).elim⟩

lemma layer (n k : ℕ) : ∃ s : Finset (MI n), ∀ b : MI n, b ∈ s ↔ deg b = k := by
  classical
  refine ⟨(Finset.univ.image (@coord n (k+1))).filter fun b => deg b = k, fun b => ?_⟩
  rw [Finset.mem_filter,and_iff_right_of_imp]
  intro hb
  have he (i : Fin n) : b i < k+1 := by
    have hh : b i ≤ deg b := Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ _)
    omega
  exact Finset.mem_image.mpr ⟨fun i => ⟨b i,he i⟩, Finset.mem_univ _,rfl⟩

structure Approx (l : Fin n) (c : Assignment a d) (g : MetricJet n) (i : ℕ) where
  w : Maps n a
  z : Maps n d
  ready : Ready l c w z
  fit : Fit c w z g (i+3)

lemma extend_one {g : MetricJet n} (i : ℕ) (u : Approx l c g i) :
    ∃ u' : Approx l c g (i+1), Matches u'.w u.w (i+3) ∧ Matches u'.z u.z (i+3) := by
  obtain ⟨s,hs⟩ := layer n (i+3)
  obtain ⟨W,V,hw,hv,hf,he⟩ := fill_layer u.ready (by omega) u.fit s
    (fun b hb => (hs b).mp hb)
  refine ⟨⟨W,V,u.ready.matches (hw.mono (by omega)) (hv.mono (by omega)),?_⟩,hw,hv⟩
  intro t b hb
  rcases Nat.lt_or_eq_of_le (show deg b ≤ i + 3 by omega) with h|h
  · exact hf t b h
  · exact he b ((hs b).mpr h) t

lemma stabilized (u : ℕ → Maps n d) (h : ∀ i, Matches (u (i+1)) (u i) (i+3)) :
    ∃ v, ∀ i, Matches v (u i) (i+3) := by
  have he (i j : ℕ) (hij : i ≤ j) : Matches (u j) (u i) (i+3) := by
    induction j, hij using Nat.le_induction with
    | base => exact Matches.refl _ _
    | succ j hj ih => exact ((h j).mono (by omega)).trans ih
  refine ⟨fun r b => u (deg b) r b,fun i r b hb => ?_⟩
  rcases le_total i (deg b) with h'|h'
  · exact he i _ h' r b hb
  · exact (he _ i h' r b (by omega)).symm

lemma formal_limit {g : MetricJet n} (hr : Ready l c w z) (hg : Fit c w z g 3) :
    ∃ (W : Maps n a) (V : Maps n d), (∀ i, 0 < W i 0) ∧ rows c (squaredJet W) V = g := by
  let seq : ∀ i, Approx l c g i :=
    Nat.rec (motive := fun i => Approx l c g i) ⟨w,z,hr,hg⟩ (fun i u => (extend_one i u).choose)
  obtain ⟨W,hW⟩ := stabilized (fun i => (seq i).w)
    (fun i => (extend_one i (seq i)).choose_spec.1)
  obtain ⟨V,hV⟩ := stabilized (fun i => (seq i).z)
    (fun i => (extend_one i (seq i)).choose_spec.2)
  refine ⟨W,V,fun i => ?_,?_⟩
  · rw [hW 0 i 0 (by simp [deg])]
    exact (seq 0).ready.2 i
  · funext t b
    rw [Matches.rows_eq ((hW (deg b)).mono (by omega : deg b + 2 ≤ deg b + 3))
      ((hV (deg b)).mono (by omega)) c t b le_rfl]
    exact (seq (deg b)).fit t b (by omega)

end Wave3.Pullbacks.Frame
end
