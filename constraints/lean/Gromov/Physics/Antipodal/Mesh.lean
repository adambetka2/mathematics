module

public import Gromov.Physics.Antipodal.Chain
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Antipodal

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

def Fine (K : Set X) (ε : ℝ) (l : List X) : Prop :=
  (∀ x ∈ l, x ∈ K) ∧ ∀ x ∈ l, ∀ y ∈ l, dist x y < ε

variable {K : Set X} {L : Set Y} {δ ε : ℝ} {a : Chain X}

theorem close_pair {g h : X → Y}
    (mem : ∀ x ∈ K, g x ∈ L ∧ h x ∈ L)
    (close : ∀ x ∈ K, ∀ y ∈ K, dist x y < δ →
      dist (g x) (g y) < ε ∧ dist (g x) (h y) < ε ∧
      dist (h x) (g y) < ε ∧ dist (h x) (h y) < ε)
    (ha : Carried a (Fine K δ)) (hc : Cycle a) :
    Joins a (Fine L ε) g h := by
  apply step ha hc
  intro l hl k hk
  constructor
  · intro y hy
    obtain ⟨x,hx,rfl|rfl⟩ := hk y hy
    · exact (mem x (hl.1 x hx)).1
    · exact (mem x (hl.1 x hx)).2
  · intro u hu v hv
    obtain ⟨x,hx,h₁⟩ := hk u hu
    obtain ⟨y,hy,h₂⟩ := hk v hv
    obtain ⟨hgg,hgh,hhg,hhh⟩ := close x (hl.1 x hx) y (hl.1 y hy) (hl.2 x hx y hy)
    rcases h₁ with rfl|rfl <;> rcases h₂ with rfl|rfl <;> assumption

omit [MetricSpace X] [MetricSpace Y] in
theorem finite_steps (f : ℕ → X → Y) (N : ℕ) {R : List Y → Prop}
    (h : ∀ i < N, Joins a R (f i) (f (i+1))) : Joins a R (f 0) (f N) := by
  induction N with
  | zero => exact Joins.refl _ _ _
  | succ N ih => exact (ih (fun i hi => h i (by omega))).trans (h _ (by omega))

theorem mesh (hK : IsCompact K) (H : ℝ × X → Y)
    (hc : ContinuousOn H (Set.Icc (0:ℝ) 1 ×ˢ K))
    (hm : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x ∈ K, H (t,x) ∈ L)
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : Chain X, Carried a (Fine K δ) → Cycle a →
      Joins a (Fine L ε) (fun x => H (0,x)) (fun x => H (1,x)) := by
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod hK).uniformContinuousOn_of_continuous hc) ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (1/δ)
  have hn : (0:ℝ) < N := lt_trans (by positivity) hN
  let t (i : ℕ) := (i:ℝ)/N
  have ht (i) (hi : i ≤ N) : t i ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hn.le,(div_le_one hn).mpr (by exact_mod_cast hi)⟩
  have hg (i : ℕ) : dist (t i) (t (i+1)) < δ := by
    rw [dist_comm,Real.dist_eq]
    unfold t
    rw [← sub_div,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,abs_of_pos (by positivity),
      div_lt_iff₀ hn,mul_comm]
    exact (div_lt_iff₀ hδ).mp hN
  refine ⟨δ,hδ,fun z hz hcy => ?_⟩
  let f (i : ℕ) := fun x => H (t i,x)
  have h₀ : (fun x => H (0,x)) = f 0 := by simp [f,t]
  have h₁ : (fun x => H (1,x)) = f N := by simp [f,t,hn.ne']
  rw [h₀,h₁]
  apply finite_steps
  intro i hi
  refine close_pair (fun x hx => ⟨hm _ (ht i hi.le) x hx,hm _ (ht _ hi) x hx⟩) ?_ hz hcy
  intro x hx y hy hxy
  have he (j k) (hj : j ≤ N) (hk : k ≤ N) (hd' : dist (t j) (t k) < δ) :
      dist (f j x) (f k y) < ε := hd (x := (t j,x)) (y := (t k,y)) ⟨ht _ hj,hx⟩ ⟨ht _ hk,hy⟩
        (by rw [Prod.dist_eq]; exact max_lt hd' hxy)
  exact ⟨he _ _ hi.le hi.le (by simpa using hδ),he _ _ hi.le hi (hg _),
    he _ _ hi hi.le (by rw [dist_comm]; exact hg _),he _ _ hi hi (by simpa using hδ)⟩

end Gromov.Physics.Antipodal
