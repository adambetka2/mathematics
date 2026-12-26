module

public import Conway99.FarVertices

@[expose] public section
set_option autoImplicit false

namespace Conway99.Diagonal

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v : V} {S T : Finset V}

def deviation (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) : ℤ :=
  hit G S x - 3 * mark S x - 1

omit [Fintype V] in
lemma mark_square (S : Finset V) (x : V) : mark S x * mark S x = mark S x := by
  unfold mark
  split <;> norm_num

lemma sum_deviation (h : G.IsSRGWith 99 14 1 2) (sz : S.card = 9) :
    ∑ x, deviation G S x = 0 := by
  simp only [deviation, sum_sub_distrib, total h, ← mul_sum, mark_sum, sum_const, card_univ,
    h.card, sz, nsmul_eq_mul]
  norm_num

lemma deviation_norm (h : G.IsSRGWith 99 14 1 2) (sz : S.card = 9) :
    ∑ x, deviation G S x * deviation G S x = 7 * (36 - mass G S S) := by
  have K (x : V) : deviation G S x * deviation G S x =
      hit G S x * hit G S x - 6 * (mark S x * hit G S x) + 15 * mark S x - 2 * hit G S x + 1 := by
    unfold deviation
    linear_combination 9 * mark_square S x
  simp only [K, sum_sub_distrib, sum_add_distrib, moment h, inter_self, ← mul_sum, total h,
    sum_mark_hit, mark_sum, sum_const, card_univ, h.card, nsmul_eq_mul, sz]
  ring

lemma square_nine (h : G.IsSRGWith 99 14 1 2) (sz : S.card = 9) :
    mass G S S ≤ 36 := by
  have k := deviation_norm h sz
  have q : 0 ≤ ∑ x, deviation G S x * deviation G S x := sum_nonneg fun _ _ => mul_self_nonneg _
  omega

lemma nine_regular (h : G.IsSRGWith 99 14 1 2) (sz : S.card = 9)
    (e : mass G S S = 36) (x : V) : hit G S x = 3 * mark S x + 1 := by
  have k := deviation_norm h sz
  rw [e, sub_self, mul_zero] at k
  have t := (sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).mp k x (mem_univ _)
  have := mul_self_eq_zero.mp t
  unfold deviation at this
  omega

lemma deviation_equation (h : G.IsSRGWith 99 14 1 2) (sz : S.card = 9) (x : V) :
    ∑ y ∈ G.neighborFinset x, deviation G S y = -4 * deviation G S x := by
  have e := sum_edge_hit h x S
  have E : (∑ y, edge G y x * hit G S y) = mass G (G.neighborFinset x) S := by
    simp_rw [Rigidity.symm (G := G) _ x]
    simp only [mass, edge, ite_mul, one_mul, zero_mul, ← sum_filter]
    rw [show univ.filter (G.Adj x) = G.neighborFinset x by ext; simp]
  have F : ∑ y ∈ G.neighborFinset x, mark S y = hit G S x := by
    rw [hit_eq]
    simp only [mark, sum_boole]
    congr 2
    ext
    simp [and_comm]
  rw [E, sz] at e
  simp only [deviation, sum_sub_distrib, ← mul_sum, F, sum_const, nsmul_eq_mul,
    SimpleGraph.card_neighborFinset_eq_degree, h.regular x]
  unfold mass at e
  omega

omit [Fintype V] [DecidableEq V] in
lemma entry_bound (v : V → ℤ) (sv : ∑ x ∈ S, v x * v x = 14) (sm : ∑ x ∈ S, v x = 0)
    (q : T ⊆ S) : -7 ≤ ∑ x ∈ T, v x ∧ ∑ x ∈ T, v x ≤ 7 := by
  have n (a : ℤ) : 0 ≤ a * a - a := by
    rcases le_or_gt a 0 with k | k <;> nlinarith
  have p := sum_le_sum_of_subset_of_nonneg (f := fun x => v x * v x - v x) q fun i _ _ => n _
  have m := sum_le_sum_of_subset_of_nonneg (f := fun x => v x * v x + v x) q fun i _ _ =>
    by simpa using n (-v i)
  have r := sum_nonneg (s := T) fun x _ => n (v x)
  have t : 0 ≤ ∑ x ∈ T, (v x * v x + v x) := sum_nonneg fun i _ => by simpa using n (-v i)
  simp only [sum_add_distrib, sum_sub_distrib, sv, sm] at p m r t
  omega

lemma norm_fourteen (h : G.IsSRGWith 99 14 1 2) (v : V → ℤ)
    (e : ∀ x, ∑ y ∈ G.neighborFinset x, v y = -4 * v x)
    (s : ∑ x, v x = 0) (n : ∑ x, v x * v x = 14) {t : V} (ht : v t = 0) :
    hit G (univ.filter (fun x => v x = -1)) t ≤ 1 := by
  let N := univ.filter (fun x => v x = -1)
  have l (x : V) : -1 ≤ v x ∧ v x ≤ 1 := by
    have k := entry_bound v n s (subset_univ (G.neighborFinset x))
    rw [e] at k
    omega
  have d (x : V) : 2 * mark N x = v x * v x - v x := by
    obtain ⟨_,_⟩ := l x
    simp only [mark, N, mem_filter, mem_univ, true_and]
    interval_cases v x <;> decide
  have c := sum_congr (s₁ := univ) rfl fun x _ => d x
  rw [← mul_sum, mark_sum, sum_sub_distrib, n, s] at c
  have k (x : V) : 4 * v x ≤ hit G N x := by
    have z (y : V) : -v y ≤ mark N y := by
      have := l y
      simp only [mark, N, mem_filter, mem_univ, true_and]
      split <;> omega
    have E := sum_le_sum (s := G.neighborFinset x) fun y _ => z y
    rw [sum_neg_distrib, e] at E
    have r : ∑ y ∈ G.neighborFinset x, mark N y = hit G N x := by
      rw [hit_eq]
      simp only [mark, sum_boole]
      congr 2
      ext
      simp [and_comm]
    rw [r] at E
    omega
  have p (x : V) : 6 * (v x * v x + v x) ≤ hit G N x * hit G N x - hit G N x := by
    rcases l x with ⟨_,_⟩
    have m := k x
    rcases le_or_gt (hit G N x) 0 with y | y <;> interval_cases v x <;> nlinarith
  have P := sum_le_sum (s := univ) fun x _ => p x
  have Q : ∑ x, (6 * (v x * v x + v x)) = ∑ x, (hit G N x * hit G N x - hit G N x) := by
    have sz : N.card = 7 := by omega
    rw [← mul_sum, sum_add_distrib, n, s, sum_sub_distrib, moment h, inter_self, total h, sz]
    simp only [← mul_sum, sum_add_distrib, n, s, sum_sub_distrib, moment h, inter_self, total h,
      sz] at P
    have m := mass_nonneg (G := G) N N
    omega
  have E := (sum_eq_sum_iff_of_le (fun x _ => p x)).mp Q t (mem_univ _)
  rw [ht] at E
  change hit G N t ≤ 1
  nlinarith

theorem missing_edge (h : G.IsSRGWith 99 14 1 2) (sz : S.card = 9)
    (e : mass G S S = 34) (xS : x ∈ S) (yS : y ∈ S) (tS : z ∈ S)
    (dx : hit G S x = 3) (dy : hit G S y = 3) (dz : hit G S z = 4)
    (xz : G.Adj x z) (yz : G.Adj y z) : x = y := by
  have n := deviation_norm h sz
  rw [e] at n
  let N := univ.filter fun a => deviation G S a = -1
  have k : hit G N z ≤ 1 := norm_fourteen h _ (deviation_equation h sz)
    (sum_deviation h sz) n (by simp [deviation, dz, mark, tS])
  rw [hit_eq] at k
  apply card_le_one.mp (show (N ∩ G.neighborFinset z).card ≤ 1 by omega)
  · simp [N, deviation, dx, mark, xS, xz.symm]
  · simp [N, deviation, dy, mark, yS, yz.symm]

end Conway99.Diagonal
