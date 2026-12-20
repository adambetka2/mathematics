module
public import wave3.free_tori.all_pairs
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
noncomputable section
namespace Wave3.FreeTori
open Matrix Real
variable {I : Type} [Fintype I] [DecidableEq I] {f : Space I → ℝ}

theorem Periodic.first (hf : Periodic f) (j : I) : Periodic (D f j) := by
  refine ⟨smoothD hf.smooth j,fun i x => ?_⟩
  have he : (fun y => f (y + (2*π) • e i)) = f := funext (hf.period i)
  unfold D
  rw [← fderiv_comp_add_right,he]

theorem Periodic.reduce (hf : Periodic f) (s : Finset I) (x : Space I) :
    ∃ y, f x = f y ∧ ∀ i ∈ s, y i ∈ Set.Icc (0:ℝ) (2*π) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨x,rfl,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨y,hy,hs⟩ := ih
    let a := y - (y i) • e i
    have hp : Function.Periodic (fun t : ℝ => f (a + t • e i)) (2*π) := by
      intro t
      simp only [add_smul,← add_assoc,hf.period]
    obtain ⟨t,ht,he⟩ := hp.exists_mem_Ico₀ two_pi_pos (y i)
    refine ⟨a + t • e i,hy.trans (by simpa [a] using he),?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|hk
    · simpa [a,e] using (show t ∈ Set.Icc (0:ℝ) (2*π) from ⟨ht.1,ht.2.le⟩)
    · have hki : k ≠ i := by rintro rfl; contradiction
      simpa [a,e,hki] using hs k hk

theorem Periodic.stationary (hf : Periodic f) : ∃ x, ∀ i, D f i x = 0 := by
  have hp : (0 : Space I) ≤ (fun _ => 2*π) := fun _ => two_pi_pos.le
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hp)
    hf.smooth.continuous.continuousOn
  have hm : IsLocalMax f x := by
    apply Filter.Eventually.of_forall
    intro z
    obtain ⟨y,he,hy⟩ := hf.reduce Finset.univ z
    change f z ≤ f x
    rw [he]
    exact hx ⟨fun i => (hy i (Finset.mem_univ _)).1,fun i => (hy i (Finset.mem_univ _)).2⟩
  exact ⟨x,fun i => by rw [D,hm.fderiv_eq_zero];rfl⟩

theorem no_circle (n : ℕ) (hn : 1 ≤ n) : ¬ ExistsCross n 1 := by
  classical
  rintro ⟨I,J,A,_,_,_,_,_,hi,hj,ha,F,hf⟩
  rw [Nat.mul_one] at ha
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card A by omega)
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card J by omega)
  obtain ⟨x,hx⟩ := ((hf.regular a).first (.inr j)).stationary
  let M : Matrix A I ℝ := of fun l i => H (F l) (.inl i) (.inr j) x
  have hs : Function.Surjective M.vecMulLinear := by
    intro g
    obtain ⟨c,hc⟩ := hf.onto x (fun i _ => g i)
    exact ⟨c,funext fun i => hc i j⟩
  have hi' : Function.Injective M.vecMulLinear :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [ha,hi])).mpr hs
  have he : (Pi.single a (1:ℝ) : A → ℝ) = 0 := by
    apply hi'
    rw [map_zero]
    funext i
    change Pi.single a (1:ℝ) ⬝ᵥ (fun l => M l i) = 0
    rw [single_dotProduct,one_mul]
    exact hx (.inl i)
  simpa using congrFun he a

theorem cross_iff (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ExistsCross m n ↔ 2 ≤ m ∧ 2 ≤ n := by
  refine ⟨fun h => ?_,fun h => all_pairs m n h.1 h.2⟩
  constructor
  · by_contra ht
    have he : m = 1 := by omega
    subst m
    exact no_circle _ hn (cross_swap h)
  · by_contra ht
    have he : n = 1 := by omega
    subst n
    exact no_circle _ hm h
end Wave3.FreeTori
