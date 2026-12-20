module

public import ym_mass_gap.angular.parity

/-! No count of terms, overlap lengths, or geometry of the supports.
The individual second moments must still be paid for after interference. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Real MeasureTheory Finset
namespace YMMassGap.Angular
open MasterAssembly.SU2SchwingerDyson Holonomy
variable {L T : ℕ} [NeZero L] [NeZero T]
variable {F G : Config4 L T → ℝ} {e : Link4 L T} {b : ℝ}

variable {s : Finset (Link4 L T)} {m d : ℕ} {ι : Type*}
variable {I : Finset ι} {A : ι → Finset (Link4 L T)} {H : ι → Config4 L T → ℝ}

private lemma empty_case (b : ℝ) (H : ι → Config4 L T → ℝ)
    (inj : Set.InjOn A (I : Set ι)) (sz : ∀ j ∈ I, (A j).card = 0) :
    ∑ j ∈ I, pair b (H j) (H j) = error b (superpose I H) (fun _ => 0) := by
  classical
  by_cases ne : I.Nonempty
  · obtain ⟨j,hj⟩ := ne
    have eq : I = {j} := by
      ext l
      rw [mem_singleton]
      exact ⟨fun hl => inj hl hj ((card_eq_zero.mp (sz l hl)).trans
        (card_eq_zero.mp (sz j hj)).symm),fun t => t.symm ▸ hj⟩
    rw [eq,zero_error]
    rw [sum_singleton,show superpose {j} H = H j by funext U; simp [superpose]]
  · rw [not_nonempty_iff_eq_empty.mp ne]
    simp [superpose,error,Holonomy.expect_const]

omit [NeZero L] [NeZero T] in
private lemma erase_inj (inj : Set.InjOn A (I : Set ι)) (e : Link4 L T) :
    Set.InjOn (fun j => (A j).erase e) (↑(I.filter fun j => e ∈ A j) : Set ι) := by
  intro j hj l hl heq
  obtain ⟨u,v⟩ := mem_filter.mp hj
  obtain ⟨w,z⟩ := mem_filter.mp hl
  exact inj u w ((insert_erase v).symm.trans ((congrArg (insert e) heq).trans (insert_erase z)))

/-- A lower bound on mean square error for sums with distinct sets of d
active links. All other links are allowed as side information. -/
theorem overlap (hL : 2 ≤ L) (hT : 2 ≤ T) (hb : 0 ≤ b)
    {k : ℕ} {a r : ℝ} (ha : 0 ≤ a) (hk : 4 / 2^k ≤ a^2)
    (cost : (8*k+9) * (m+1) + 6*a*b ≤ r)
    (inj : Set.InjOn A (I : Set ι)) (sz : ∀ j ∈ I, A j ⊆ s ∧ (A j).card = d)
    (tags : ∀ j ∈ I, Tagged s (A j) (H j))
    (obs : ∀ j ∈ I, Observable (H j))
    (bands : ∀ j ∈ I, ∀ e ∈ s, Band e 0 m (H j))
    (hg : Observable G) (out : ∀ e ∈ s, Blind e G) (base : d = 0 → G = fun _ => 0) :
    ∑ j ∈ I, pair b (H j) (H j) ≤ (6 * exp r)^d * error b (superpose I H) G := by
  induction d generalizing s I A G with
  | zero =>
    rw [pow_zero,one_mul,base rfl]
    exact (empty_case b H inj (fun j hj => (sz j hj).2)).le
  | succ d ih =>
    let K := 6 * exp r
    let B := fun e => I.filter (fun j => e ∈ A j)
    let g : Link4 L T → SU2 := fun _ => rotPath 0 π
    have one (e : Link4 L T) (he : e ∈ s) :
        4 * (∑ j ∈ B e, pair b (H j) (H j)) ≤
          K^d * response b e (g e) (superpose I H) := by
      have sub (j : ι) (hj : j ∈ B e) : j ∈ I := (mem_filter.mp hj).1
      have size (j : ι) (hj : j ∈ B e) :
          (A j).erase e ⊆ s.erase e ∧ ((A j).erase e).card = d := by
        have z := sz j (sub j hj)
        rw [card_erase_of_mem (mem_filter.mp hj).2,z.2]
        exact ⟨erase_subset_erase e z.1,by omega⟩
      have w := ih (s:=s.erase e) (G:=fun _ => 0) (erase_inj inj e) size
        (fun j hj => (tags j (sub j hj)).erase e) (fun j hj => obs j (sub j hj))
        (fun j hj u hu => bands j (sub j hj) u (mem_erase.mp hu).2)
        (.const 0) (fun _ _ _ _ => rfl) (fun _ => rfl)
      rw [zero_error] at w
      unfold g K B
      rw [tag_response b tags he]
      linarith only [w]
    have ord : OrderAtMost (d+1) s (superpose I H) :=
      order_sum I H (fun j hj => ⟨A j,(sz j hj).2.le,(tags j hj).1⟩)
    have bd (e : Link4 L T) (he : e ∈ s) : Band e 0 m (superpose I H) :=
      superpose_band (fun j hj => bands j hj e he)
    have norm : total b s g (superpose I H) ≤
        24 * exp r * (↑(d+1:ℕ)) * error b (superpose I H) G :=
      many_budget hL hT hb ha hk cost (superpose_obs obs) hg out ord (fun _ => 0) bd
        (fun _ => π)
    have sum := sum_le_sum one
    unfold B at sum
    rw [← mul_sum,count_tags b H sz,← mul_sum] at sum
    have high := sum.trans (mul_le_mul_of_nonneg_left norm (show 0 ≤ K^d by unfold K; positivity))
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4 * (↑(d+1:ℕ)) by positivity)
    unfold K at high
    rw [pow_succ]
    linarith only [high]

end YMMassGap.Angular
