module

public import MassGap.Lattice.Excitation.Defs
public import MassGap.Lattice.Excitation.HaarMoments
public import MassGap.Lattice.Survival

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped BigOperators RealInnerProductSpace
open Filter MeasureTheory Topology

namespace YMMassGap.Excitation

theorem abs_exp_sub_poly3_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)| ≤ |x| ^ 4 := by
  have h := Real.exp_bound hx (n := 4) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 4, x ^ m / (m.factorial : ℝ) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, Nat.cast_one, Nat.cast_mul, pow_zero, pow_one, div_one]
    ring
  rw [hsum] at h
  have hcoeff : ((Nat.succ 4 : ℕ) : ℝ) / ((Nat.factorial 4 : ℕ) * (4 : ℕ) : ℝ) ≤ 1 := by
    norm_num [Nat.factorial]
  calc
    |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)|
        ≤ |x| ^ 4 * (((Nat.succ 4 : ℕ) : ℝ) / ((Nat.factorial 4 : ℕ) * (4 : ℕ) : ℝ)) := h
    _ ≤ |x| ^ 4 * 1 := mul_le_mul_of_nonneg_left hcoeff (by positivity)
    _ = |x| ^ 4 := mul_one _

theorem abs_exp_sub_poly4_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24)| ≤ |x| ^ 5 := by
  have h := Real.exp_bound hx (n := 5) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 5, x ^ m / (m.factorial : ℝ) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, Nat.cast_one, Nat.cast_mul, pow_zero, pow_one, div_one]
    ring
  rw [hsum] at h
  have hcoeff : ((Nat.succ 5 : ℕ) : ℝ) / ((Nat.factorial 5 : ℕ) * (5 : ℕ) : ℝ) ≤ 1 := by
    norm_num [Nat.factorial]
  calc
    |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24)|
        ≤ |x| ^ 5 * (((Nat.succ 5 : ℕ) : ℝ) / ((Nat.factorial 5 : ℕ) * (5 : ℕ) : ℝ)) := h
    _ ≤ |x| ^ 5 * 1 := mul_le_mul_of_nonneg_left hcoeff (by positivity)
    _ = |x| ^ 5 := mul_one _

theorem exp_le_four_thirds {x : ℝ} (hx : x ≤ 1 / 4) : Real.exp x ≤ 4 / 3 := by
  calc
    Real.exp x ≤ Real.exp (1 / 4 : ℝ) := Real.exp_le_exp.mpr hx
    _ ≤ 1 / (1 - (1 / 4 : ℝ)) := Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
    _ = 4 / 3 := by norm_num

theorem exp_le_eleven_tenths {x : ℝ} (hx : x ≤ 1 / 12) : Real.exp x ≤ 11 / 10 := by
  calc
    Real.exp x ≤ Real.exp (1 / 12 : ℝ) := Real.exp_le_exp.mpr hx
    _ ≤ 1 / (1 - (1 / 12 : ℝ)) := Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
    _ ≤ 11 / 10 := by norm_num

def cubeActionSum (K : ℕ) (W : CubeLink K → SU2) : ℝ :=
  ∑ q ∈ cubePlaqSet K, cubePlaqVal K q W

def cubePlaqLinks (K : ℕ) (q : CubeSite K × (Fin 4 × Fin 4)) : Finset LinkZ4 :=
  plaqLinksZ4 (cubeToZ4 K q.1) q.2.1 q.2.2

private lemma integrable_of_meas_bound {E : Type*} [Fintype E] {F : (E → SU2) → ℝ}
    (hFm : Measurable F) {M : ℝ} (hFb : ∀ W, |F W| ≤ M) :
    Integrable F (piHaar E) :=
  Integrable.of_bound hFm.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun W => by rw [Real.norm_eq_abs]; exact hFb W)

private lemma mul_le_one_of_le {x y : ℝ} (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    x * y ≤ 1 :=
  (mul_le_mul_of_nonneg_right hx1 hy0).trans (by linarith)

private lemma piHaar_integrable_add {K : ℕ} {f g : (CubeLink K → SU2) → ℝ}
    (hf : Integrable f (piHaar (CubeLink K))) (hg : Integrable g (piHaar (CubeLink K))) :
    Integrable (fun W => f W + g W) (piHaar (CubeLink K)) :=
  hf.add hg

private lemma mul_sum_pow_two {ι : Type*} (s : Finset ι) (c : ℝ) (f : ι → ℝ) :
    c * (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, ∑ j ∈ s, c * f i * f j := by
  rw [sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma mul_sum_pow_three {ι : Type*} (s : Finset ι) (c : ℝ) (f : ι → ℝ) :
    c * (∑ i ∈ s, f i) ^ 3 = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, c * f i * f j * f k := by
  calc c * (∑ i ∈ s, f i) ^ 3
      = (c * (∑ i ∈ s, f i) ^ 2) * (∑ k ∈ s, f k) := by ring
    _ = (∑ i ∈ s, ∑ j ∈ s, c * f i * f j) * (∑ k ∈ s, f k) := by rw [mul_sum_pow_two]
    _ = ∑ i ∈ s, (∑ j ∈ s, c * f i * f j) * (∑ k ∈ s, f k) := Finset.sum_mul ..
    _ = ∑ i ∈ s, ∑ j ∈ s, (c * f i * f j) * (∑ k ∈ s, f k) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_mul ..
    _ = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, c * f i * f j * f k :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..

private lemma mul_sum_pow_four {ι : Type*} (s : Finset ι) (c : ℝ) (f : ι → ℝ) :
    c * (∑ i ∈ s, f i) ^ 4 = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, ∑ l ∈ s, c * f i * f j * f k * f l := by
  calc c * (∑ i ∈ s, f i) ^ 4
      = (c * (∑ i ∈ s, f i) ^ 3) * (∑ l ∈ s, f l) := by ring
    _ = (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, c * f i * f j * f k) * (∑ l ∈ s, f l) := by
          rw [mul_sum_pow_three]
    _ = ∑ i ∈ s, (∑ j ∈ s, ∑ k ∈ s, c * f i * f j * f k) * (∑ l ∈ s, f l) := Finset.sum_mul ..
    _ = ∑ i ∈ s, ∑ j ∈ s, (∑ k ∈ s, c * f i * f j * f k) * (∑ l ∈ s, f l) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_mul ..
    _ = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, (c * f i * f j * f k) * (∑ l ∈ s, f l) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_mul ..
    _ = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, ∑ l ∈ s, c * f i * f j * f k * f l :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..

lemma measurable_cubeActionSum (K : ℕ) : Measurable (cubeActionSum K) := by
  unfold cubeActionSum
  exact Finset.measurable_sum _ fun q _ => measurable_cubePlaqVal K q

lemma abs_cubeActionSum_le (K : ℕ) (W : CubeLink K → SU2) :
    |cubeActionSum K W| ≤ ((cubePlaqSet K).card : ℝ) := by
  unfold cubeActionSum
  calc
    |∑ q ∈ cubePlaqSet K, cubePlaqVal K q W|
        ≤ ∑ q ∈ cubePlaqSet K, |cubePlaqVal K q W| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q ∈ cubePlaqSet K, (1 : ℝ) := Finset.sum_le_sum fun q _ => abs_cubePlaqVal_le_one K q W
    _ = ((cubePlaqSet K).card : ℝ) := by simp

lemma cubePlaqLinks_card {K : ℕ} {q : CubeSite K × (Fin 4 × Fin 4)}
    (hq : q ∈ cubePlaqSet K) : (cubePlaqLinks K q).card = 4 := by
  have hp : q.2.1 < q.2.2 := (mem_plaqPairs4_iff q.2).mp (Finset.mem_filter.mp hq).2.1
  exact plaqLinksZ4_card (cubeToZ4 K q.1) hp

lemma cubePlaqLinks_inter_card_le_one {K : ℕ} {q₁ q₂ : CubeSite K × (Fin 4 × Fin 4)}
    (hq₁ : q₁ ∈ cubePlaqSet K) (hq₂ : q₂ ∈ cubePlaqSet K) (hne : q₁ ≠ q₂) :
    (cubePlaqLinks K q₁ ∩ cubePlaqLinks K q₂).card ≤ 1 := by
  have hp₁ : q₁.2 ∈ plaqPairs4 := (Finset.mem_filter.mp hq₁).2.1
  have hp₂ : q₂.2 ∈ plaqPairs4 := (Finset.mem_filter.mp hq₂).2.1
  have hne' : (cubeToZ4 K q₁.1, q₁.2) ≠ (cubeToZ4 K q₂.1, q₂.2) := fun h =>
    hne (Prod.ext (cubeToZ4_injective K (congrArg Prod.fst h)) (by simpa using congrArg Prod.snd h))
  exact plaqLinksZ4_inter_card_le_one hp₁ hp₂ hne'

lemma cubePlaqLinks_unitPlaq0_eq {K : ℕ} (hK : 1 ≤ K) :
    cubePlaqLinks K (unitPlaq0 K hK) = plaqLinksZ4 (0, 0, 0, 0) 0 1 := by
  unfold cubePlaqLinks unitPlaq0 mkCubePlaq
  simp [cubeToZ4_z4ToCube]

lemma cubePlaqLinks_unitPlaq1_eq {K : ℕ} (hK : 1 ≤ K) :
    cubePlaqLinks K (unitPlaq1 K hK) = plaqLinksZ4 (0, 0, 0, 1) 0 1 := by
  unfold cubePlaqLinks unitPlaq1 mkCubePlaq
  simp [cubeToZ4_z4ToCube]

lemma cubePlaqLinks_unitPlaq0_disjoint_unitPlaq1 {K : ℕ} (hK : 1 ≤ K) :
    Disjoint (cubePlaqLinks K (unitPlaq0 K hK)) (cubePlaqLinks K (unitPlaq1 K hK)) := by
  rw [cubePlaqLinks_unitPlaq0_eq hK, cubePlaqLinks_unitPlaq1_eq hK, Finset.disjoint_left]
  intro e he0 he1
  simp only [plaqLinksZ4, stepSiteZ4, Finset.mem_insert, Finset.mem_singleton] at he0 he1
  rcases he0 with rfl | rfl | rfl | rfl <;> rcases he1 with h | h | h | h <;>
    simp only [Prod.mk.injEq] at h <;> omega

lemma cubePlaqProd_update_negOne {K : ℕ} (l : List (CubeSite K × (Fin 4 × Fin 4)))
    (hl : ∀ q ∈ l, q ∈ cubePlaqSet K) (e : CubeLink K) (W : CubeLink K → SU2) :
    (l.map fun q => cubePlaqVal K q (Function.update W e (SU2.negOne * W e))).prod =
      (-1 : ℝ) ^ (l.countP fun q => decide ((cubeToZ4 K e.1, e.2) ∈ cubePlaqLinks K q)) *
        (l.map fun q => cubePlaqVal K q W).prod := by
  induction l with
  | nil => simp
  | cons q qs ih =>
    have hq : q ∈ cubePlaqSet K := hl q (List.mem_cons_self ..)
    have hqs : ∀ r ∈ qs, r ∈ cubePlaqSet K := fun r hr => hl r (List.mem_cons_of_mem _ hr)
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, List.countP_cons,
      cubePlaqVal_update_negOne hq e W, ih hqs]
    change (if (cubeToZ4 K e.1, e.2) ∈ cubePlaqLinks K q then -cubePlaqVal K q W else cubePlaqVal K q W) *
        ((-1 : ℝ) ^ _ * _) = _
    by_cases hmem : (cubeToZ4 K e.1, e.2) ∈ cubePlaqLinks K q
    · simp only [hmem, ↓reduceIte, decide_true, pow_succ]; ring
    · simp only [hmem, ↓reduceIte, decide_false, Bool.false_eq_true, add_zero]; ring

theorem integral_cubePlaqProd_eq_zero_of_odd_link {K : ℕ}
    (l : List (CubeSite K × (Fin 4 × Fin 4))) (hl : ∀ q ∈ l, q ∈ cubePlaqSet K)
    (hodd : ∃ ez : LinkZ4, Odd (l.countP fun q => decide (ez ∈ cubePlaqLinks K q))) :
    ∫ W : CubeLink K → SU2, (l.map fun q => cubePlaqVal K q W).prod ∂piHaar (CubeLink K) = 0 := by
  rcases hodd with ⟨ez, hodd_ez⟩
  have hpos : 0 < l.countP (fun q => decide (ez ∈ cubePlaqLinks K q)) := by
    rcases hodd_ez with ⟨m, hm⟩
    omega
  obtain ⟨q₀, hq₀_mem, hq₀_p⟩ := List.countP_pos_iff.mp hpos
  have hez_mem : ez ∈ cubePlaqLinks K q₀ := of_decide_eq_true hq₀_p
  have hnorm : siteZ4Norm ez.1 ≤ K := siteZ4Norm_le_of_mem_plaqLinksZ4 (hl q₀ hq₀_mem) hez_mem
  let e : CubeLink K := (z4ToCube K ez.1 hnorm, ez.2)
  have he_eq : (cubeToZ4 K e.1, e.2) = ez := by
    rcases ez with ⟨z, μ⟩
    exact Prod.ext (cubeToZ4_z4ToCube K z hnorm) rfl
  refine integral_piHaar_eq_zero_of_negOne_flip e fun W => ?_
  rw [cubePlaqProd_update_negOne l hl e W, he_eq, hodd_ez.neg_one_pow]
  ring

private lemma exists_link_avoiding_finset {K : ℕ} {q : CubeSite K × (Fin 4 × Fin 4)}
    (hq : q ∈ cubePlaqSet K) (s : Finset (CubeSite K × (Fin 4 × Fin 4)))
    (hs : ∀ r ∈ s, r ∈ cubePlaqSet K ∧ r ≠ q) (hcard : s.card ≤ 3) :
    ∃ ez ∈ cubePlaqLinks K q, ∀ r ∈ s, ez ∉ cubePlaqLinks K r := by
  let U : Finset LinkZ4 := s.biUnion fun r => cubePlaqLinks K q ∩ cubePlaqLinks K r
  have hU_le : U.card ≤ 3 := by
    calc
      U.card ≤ ∑ r ∈ s, (cubePlaqLinks K q ∩ cubePlaqLinks K r).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ s, 1 := Finset.sum_le_sum fun r hr =>
            cubePlaqLinks_inter_card_le_one hq (hs r hr).1 (hs r hr).2.symm
      _ = s.card := by simp
      _ ≤ 3 := hcard
  have hq_card : (cubePlaqLinks K q).card = 4 := cubePlaqLinks_card hq
  have hne : (cubePlaqLinks K q \ U).Nonempty := by
    rw [← Finset.card_pos]
    have hsub : (cubePlaqLinks K q).card - U.card ≤ (cubePlaqLinks K q \ U).card :=
      Finset.le_card_sdiff U (cubePlaqLinks K q)
    omega
  obtain ⟨ez, hez⟩ := hne
  rw [Finset.mem_sdiff] at hez
  refine ⟨ez, hez.1, fun r hr hmem => hez.2 ?_⟩
  exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_inter.mpr ⟨hez.1, hmem⟩⟩

private lemma countP_eq_count_of_unique {α : Type*} [DecidableEq α] (l : List α)
    (q : α) (p : α → Bool) (hp : ∀ r ∈ l, p r = decide (r = q)) :
    l.countP p = l.count q := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.countP_cons, List.count_cons,
      hp a (List.mem_cons_self ..),
      ih fun r hr => hp r (List.mem_cons_of_mem _ hr)]
    by_cases h : a = q
    · subst h; simp
    · simp [h]

private lemma integral_cubePlaqProd_eq_zero_of_odd_count {K : ℕ}
    (l : List (CubeSite K × (Fin 4 × Fin 4))) (hl : ∀ q ∈ l, q ∈ cubePlaqSet K)
    {q : CubeSite K × (Fin 4 × Fin 4)} (hodd : Odd (l.count q))
    (hcard : (l.toFinset.erase q).card ≤ 3) :
    ∫ W : CubeLink K → SU2, (l.map fun r => cubePlaqVal K r W).prod ∂piHaar (CubeLink K) = 0 := by
  have hq_mem : q ∈ l := List.count_pos_iff.mp (by rcases hodd with ⟨m, hm⟩; omega)
  have hq : q ∈ cubePlaqSet K := hl q hq_mem
  obtain ⟨ez, hez_q, hez_avoid⟩ := exists_link_avoiding_finset hq (l.toFinset.erase q)
    (fun r hr => by
      rw [Finset.mem_erase, List.mem_toFinset] at hr
      exact ⟨hl r hr.2, hr.1⟩) hcard
  refine integral_cubePlaqProd_eq_zero_of_odd_link l hl ⟨ez, ?_⟩
  have hcnt : l.countP (fun r => decide (ez ∈ cubePlaqLinks K r)) = l.count q := by
    refine countP_eq_count_of_unique l q _ fun r hr => ?_
    by_cases hrq : r = q
    · subst hrq; simp [hez_q]
    · have hnot : ez ∉ cubePlaqLinks K r :=
        hez_avoid r (Finset.mem_erase.mpr ⟨hrq, List.mem_toFinset.mpr hr⟩)
      simp [hnot, hrq]
  rw [hcnt]
  exact hodd

private lemma sum_count_toFinset {α : Type*} [DecidableEq α] (l : List α) :
    ∑ a ∈ l.toFinset, l.count a = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : x ∈ xs
    · have hset : (x :: xs).toFinset = xs.toFinset := by
        ext a; simp only [List.mem_toFinset, List.mem_cons]; exact ⟨by rintro (rfl | h); exact hx; exact h, Or.inr⟩
      rw [hset, List.length_cons]
      have hsplit : ∑ a ∈ xs.toFinset, (x :: xs).count a =
          (∑ a ∈ xs.toFinset, xs.count a) + 1 := by
        rw [← Finset.add_sum_erase _ _ (List.mem_toFinset.mpr hx),
          ← Finset.add_sum_erase _ _ (List.mem_toFinset.mpr hx)]
        have hrest : ∑ a ∈ xs.toFinset.erase x, (x :: xs).count a =
            ∑ a ∈ xs.toFinset.erase x, xs.count a := by
          refine Finset.sum_congr rfl fun a ha => ?_
          have hne : a ≠ x := (Finset.mem_erase.mp ha).1
          simp [hne.symm]
        rw [hrest, List.count_cons_self]
        omega
      omega
    · have hset : (x :: xs).toFinset = insert x xs.toFinset := by
        ext a; simp
      rw [hset, Finset.sum_insert (by simp [hx]), List.count_cons_self,
        List.count_eq_zero.mpr hx, List.length_cons]
      have hrest : ∑ a ∈ xs.toFinset, (x :: xs).count a = ∑ a ∈ xs.toFinset, xs.count a := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have hne : a ≠ x := fun h => hx (h ▸ List.mem_toFinset.mp ha)
        simp [hne.symm]
      rw [hrest, ih]
      omega

private lemma exists_odd_count_of_odd_length {α : Type*} [DecidableEq α] (l : List α)
    (hodd : Odd l.length) : ∃ a ∈ l, Odd (l.count a) := by
  by_contra hall
  push Not at hall
  have hev : ∀ a ∈ l.toFinset, Even (l.count a) := fun a ha =>
    hall a (List.mem_toFinset.mp ha)
  have hsum_even : Even (∑ a ∈ l.toFinset, l.count a) :=
    Finset.even_sum _ hev
  rw [sum_count_toFinset] at hsum_even
  exact (Nat.not_even_iff_odd.mpr hodd) hsum_even

theorem integral_cubePlaqVal_eq_zero {K : ℕ} {q : CubeSite K × (Fin 4 × Fin 4)}
    (hq : q ∈ cubePlaqSet K) :
    ∫ W : CubeLink K → SU2, cubePlaqVal K q W ∂piHaar (CubeLink K) = 0 := by
  have h := integral_cubePlaqProd_eq_zero_of_odd_count [q] (by simp [hq]) (q := q)
    (by simp) (by simp)
  simpa using h

theorem integral_cubePlaqVal_mul_ne {K : ℕ} {q₁ q₂ : CubeSite K × (Fin 4 × Fin 4)}
    (hq₁ : q₁ ∈ cubePlaqSet K) (hq₂ : q₂ ∈ cubePlaqSet K) (hne : q₁ ≠ q₂) :
    ∫ W : CubeLink K → SU2, cubePlaqVal K q₁ W * cubePlaqVal K q₂ W ∂piHaar (CubeLink K) = 0 := by
  have h := integral_cubePlaqProd_eq_zero_of_odd_count [q₁, q₂] (by simp [hq₁, hq₂]) (q := q₁)
    (by simp [hne.symm])
    (by
      have hle : ([q₁, q₂].toFinset.erase q₁).card ≤ [q₁, q₂].toFinset.card :=
        Finset.card_erase_le
      have hle2 : [q₁, q₂].toFinset.card ≤ [q₁, q₂].length := List.toFinset_card_le _
      simp only [List.length_cons, List.length_nil] at hle2
      omega)
  simpa [mul_assoc] using h

theorem integral_cubePlaqVal_triple {K : ℕ} {q₁ q₂ q₃ : CubeSite K × (Fin 4 × Fin 4)}
    (hq₁ : q₁ ∈ cubePlaqSet K) (hq₂ : q₂ ∈ cubePlaqSet K) (hq₃ : q₃ ∈ cubePlaqSet K) :
    ∫ W : CubeLink K → SU2,
      cubePlaqVal K q₁ W * cubePlaqVal K q₂ W * cubePlaqVal K q₃ W
      ∂piHaar (CubeLink K) = 0 := by
  let l := [q₁, q₂, q₃]
  obtain ⟨q, hq_mem, hq_odd⟩ := exists_odd_count_of_odd_length l (by show Odd 3; decide)
  have hcard : (l.toFinset.erase q).card ≤ 3 := by
    have h1 : (l.toFinset.erase q).card ≤ l.toFinset.card := Finset.card_erase_le
    have h2 : l.toFinset.card ≤ l.length := List.toFinset_card_le l
    have h3 : l.length = 3 := rfl
    omega
  have h := integral_cubePlaqProd_eq_zero_of_odd_count l (by simp [l, hq₁, hq₂, hq₃]) hq_odd hcard
  simpa [l, mul_assoc] using h

theorem integral_cubePlaqVal_four_classify {K : ℕ}
    {q₀ q₁ q₂ q₃ : CubeSite K × (Fin 4 × Fin 4)}
    (h0 : q₀ ∈ cubePlaqSet K) (h1 : q₁ ∈ cubePlaqSet K)
    (h2 : q₂ ∈ cubePlaqSet K) (h3 : q₃ ∈ cubePlaqSet K)
    (hnot : ¬ ((q₀ = q₁ ∧ q₁ = q₂ ∧ q₂ = q₃) ∨
      (q₀ = q₁ ∧ q₂ = q₃ ∧ q₀ ≠ q₂) ∨
      (q₀ = q₂ ∧ q₁ = q₃ ∧ q₀ ≠ q₁) ∨
      (q₀ = q₃ ∧ q₁ = q₂ ∧ q₀ ≠ q₁))) :
    ∫ W : CubeLink K → SU2,
      cubePlaqVal K q₀ W * cubePlaqVal K q₁ W * cubePlaqVal K q₂ W * cubePlaqVal K q₃ W
      ∂piHaar (CubeLink K) = 0 := by
  let l := [q₀, q₁, q₂, q₃]
  have hl : ∀ r ∈ l, r ∈ cubePlaqSet K := by simp [l, h0, h1, h2, h3]
  have hcard_erase : ∀ q ∈ l, (l.toFinset.erase q).card ≤ 3 := fun q hq => by
    have hmem : q ∈ l.toFinset := List.mem_toFinset.mpr hq
    have hsub : (l.toFinset.erase q).card = l.toFinset.card - 1 := Finset.card_erase_of_mem hmem
    have hlen : l.toFinset.card ≤ l.length := List.toFinset_card_le l
    have hlen4 : l.length = 4 := rfl
    omega
  suffices hex : ∃ q ∈ l, Odd (l.count q) by
    rcases hex with ⟨q, hqm, hqodd⟩
    have h := integral_cubePlaqProd_eq_zero_of_odd_count l hl hqodd (hcard_erase q hqm)
    simpa [l, mul_assoc] using h
  by_contra hall
  push Not at hall
  have hev0 : Even (l.count q₀) := hall q₀ (by simp [l])
  have hev1 : Even (l.count q₁) := hall q₁ (by simp [l])
  have hev2 : Even (l.count q₂) := hall q₂ (by simp [l])
  apply hnot
  by_cases h01 : q₀ = q₁
  · subst h01
    by_cases h02 : q₀ = q₂
    · subst h02
      by_cases h03 : q₀ = q₃
      · exact Or.inl ⟨rfl, rfl, h03⟩
      · exfalso
        have hc : l.count q₀ = 3 := by simp [l, Ne.symm h03]
        rw [hc] at hev0; exact (by decide : ¬ Even 3) hev0
    · by_cases h23 : q₂ = q₃
      · exact Or.inr (Or.inl ⟨rfl, h23, h02⟩)
      · exfalso
        have hc : l.count q₂ = 1 := by simp [l, h02, Ne.symm h23]
        rw [hc] at hev2; exact (by decide : ¬ Even 1) hev2
  · by_cases h02 : q₀ = q₂
    · subst h02
      by_cases h13 : q₁ = q₃
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, h13, h01⟩))
      · exfalso
        have hc : l.count q₁ = 1 := by simp [l, h01, Ne.symm h13]
        rw [hc] at hev1; exact (by decide : ¬ Even 1) hev1
    · by_cases h03 : q₀ = q₃
      · subst h03
        by_cases h12 : q₁ = q₂
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, h12, h01⟩))
        · exfalso
          have hc : l.count q₁ = 1 := by simp [l, h01, Ne.symm h12]
          rw [hc] at hev1; exact (by decide : ¬ Even 1) hev1
      · exfalso
        have hc : l.count q₀ = 1 := by
          simp [l, Ne.symm h01, Ne.symm h02, Ne.symm h03]
        rw [hc] at hev0; exact (by decide : ¬ Even 1) hev0

theorem integral_cubePlaqVal_P0_P1_triple {K : ℕ} (hK : 1 ≤ K)
    {q₁ q₂ q₃ : CubeSite K × (Fin 4 × Fin 4)}
    (h1 : q₁ ∈ cubePlaqSet K) (h2 : q₂ ∈ cubePlaqSet K) (h3 : q₃ ∈ cubePlaqSet K) :
    ∫ W : CubeLink K → SU2,
      cubePlaqVal K (unitPlaq0 K hK) W * cubePlaqVal K (unitPlaq1 K hK) W *
      cubePlaqVal K q₁ W * cubePlaqVal K q₂ W * cubePlaqVal K q₃ W
      ∂piHaar (CubeLink K) = 0 := by
  let P0 := unitPlaq0 K hK
  let P1 := unitPlaq1 K hK
  let l := [P0, P1, q₁, q₂, q₃]
  have hl : ∀ r ∈ l, r ∈ cubePlaqSet K := by
    simp [l, P0, P1, unitPlaq0_mem hK, unitPlaq1_mem hK, h1, h2, h3]
  by_cases hmem : P0 = q₁ ∨ P0 = q₂ ∨ P0 = q₃
  · obtain ⟨q, hqm, hqodd⟩ := exists_odd_count_of_odd_length l (by show Odd 5; decide)
    have hcard4 : l.toFinset.card ≤ 4 := by
      rcases hmem with rfl | rfl | rfl
      · have hsub : l.toFinset ⊆ ({P0, P1, q₂, q₃} : Finset _) := by
          intro x hx; simp [l] at hx ⊢; tauto
        exact (Finset.card_le_card hsub).trans (by
          exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right
            ((Finset.card_insert_le ..).trans (Nat.add_le_add_right
              ((Finset.card_insert_le ..).trans (by simp)) 1)) 1))
      · have hsub : l.toFinset ⊆ ({P0, P1, q₁, q₃} : Finset _) := by
          intro x hx; simp [l] at hx ⊢; tauto
        exact (Finset.card_le_card hsub).trans (by
          exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right
            ((Finset.card_insert_le ..).trans (Nat.add_le_add_right
              ((Finset.card_insert_le ..).trans (by simp)) 1)) 1))
      · have hsub : l.toFinset ⊆ ({P0, P1, q₁, q₂} : Finset _) := by
          intro x hx; simp [l] at hx ⊢; tauto
        exact (Finset.card_le_card hsub).trans (by
          exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right
            ((Finset.card_insert_le ..).trans (Nat.add_le_add_right
              ((Finset.card_insert_le ..).trans (by simp)) 1)) 1))
    have herase : (l.toFinset.erase q).card ≤ 3 := by
      have hsub := Finset.card_erase_of_mem (List.mem_toFinset.mpr hqm)
      omega
    have h := integral_cubePlaqProd_eq_zero_of_odd_count l hl hqodd herase
    simpa [l, P0, P1, mul_assoc] using h
  · push Not at hmem
    rcases hmem with ⟨hne1, hne2, hne3⟩
    let s : Finset (CubeSite K × (Fin 4 × Fin 4)) := {q₁, q₂, q₃}
    have hs_card : s.card ≤ 3 :=
      (Finset.card_insert_le ..).trans (Nat.add_le_add_right
        ((Finset.card_insert_le ..).trans (by simp)) 1)
    obtain ⟨ez, hez0, hez_avoid⟩ := exists_link_avoiding_finset (unitPlaq0_mem hK) s
      (fun r hr => by
        simp only [s, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        · exact ⟨h1, hne1.symm⟩
        · exact ⟨h2, hne2.symm⟩
        · exact ⟨h3, hne3.symm⟩) hs_card
    have hez1 : ez ∉ cubePlaqLinks K P1 :=
      Finset.disjoint_left.mp (cubePlaqLinks_unitPlaq0_disjoint_unitPlaq1 hK) hez0
    have hez_q1 : ez ∉ cubePlaqLinks K q₁ := hez_avoid q₁ (by simp [s])
    have hez_q2 : ez ∉ cubePlaqLinks K q₂ := hez_avoid q₂ (by simp [s])
    have hez_q3 : ez ∉ cubePlaqLinks K q₃ := hez_avoid q₃ (by simp [s])
    have h := integral_cubePlaqProd_eq_zero_of_odd_link l hl ⟨ez, by
      simp [l, P0, P1, hez0, hez1, hez_q1, hez_q2, hez_q3]⟩
    simpa [l, P0, P1, mul_assoc] using h

lemma integral_cubeActionSum_one (K : ℕ) :
    ∫ W : CubeLink K → SU2, cubeActionSum K W ∂piHaar (CubeLink K) = 0 := by
  unfold cubeActionSum
  rw [integral_finsetSum _ fun q _ =>
    integrable_of_meas_bound (measurable_cubePlaqVal K q) (abs_cubePlaqVal_le_one K q)]
  exact Finset.sum_eq_zero fun q hq => integral_cubePlaqVal_eq_zero hq

lemma integral_cubeActionSum_two (K : ℕ) :
    ∫ W : CubeLink K → SU2, (cubeActionSum K W) ^ 2 ∂piHaar (CubeLink K) =
      ((cubePlaqSet K).card : ℝ) / 4 := by
  have hexp : (fun W => (cubeActionSum K W) ^ 2) =
      fun W => ∑ q₁ ∈ cubePlaqSet K, ∑ q₂ ∈ cubePlaqSet K,
        cubePlaqVal K q₁ W * cubePlaqVal K q₂ W := by
    funext W; unfold cubeActionSum; rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q₁ _ => Finset.mul_sum _ _ _
  have hint : ∀ q₁ q₂, Integrable (fun W => cubePlaqVal K q₁ W * cubePlaqVal K q₂ W)
      (piHaar (CubeLink K)) := fun q₁ q₂ =>
    integrable_of_meas_bound ((measurable_cubePlaqVal K q₁).mul (measurable_cubePlaqVal K q₂))
      (M := 1) fun W => by
        rw [abs_mul]
        exact mul_le_one_of_le (abs_cubePlaqVal_le_one K q₁ W) (abs_nonneg _)
          (abs_cubePlaqVal_le_one K q₂ W)
  rw [hexp, integral_finsetSum _ fun q₁ _ => integrable_finsetSum _ fun q₂ _ => hint q₁ q₂]
  have hinner : ∀ q₁ ∈ cubePlaqSet K,
      (∫ W, ∑ q₂ ∈ cubePlaqSet K, cubePlaqVal K q₁ W * cubePlaqVal K q₂ W ∂piHaar (CubeLink K)) =
        1 / 4 := fun q₁ hq₁ => by
    rw [integral_finsetSum _ fun q₂ _ => hint q₁ q₂, ← Finset.add_sum_erase _ _ hq₁]
    have hdiag : (∫ W, cubePlaqVal K q₁ W * cubePlaqVal K q₁ W ∂piHaar (CubeLink K)) = 1 / 4 := by
      simpa only [sq] using integral_cubePlaqVal_sq hq₁
    have hoff : ∑ q₂ ∈ (cubePlaqSet K).erase q₁,
        ∫ W, cubePlaqVal K q₁ W * cubePlaqVal K q₂ W ∂piHaar (CubeLink K) = 0 :=
      Finset.sum_eq_zero fun q₂ hq₂ =>
        integral_cubePlaqVal_mul_ne hq₁ (Finset.mem_of_mem_erase hq₂)
          (Finset.ne_of_mem_erase hq₂).symm
    rw [hdiag, hoff, add_zero]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  ring

lemma integral_cubeActionSum_three (K : ℕ) :
    ∫ W : CubeLink K → SU2, (cubeActionSum K W) ^ 3 ∂piHaar (CubeLink K) = 0 := by
  have hexp : (fun W => (cubeActionSum K W) ^ 3) =
      fun W => ∑ q₁ ∈ cubePlaqSet K, ∑ q₂ ∈ cubePlaqSet K, ∑ q₃ ∈ cubePlaqSet K,
        cubePlaqVal K q₁ W * cubePlaqVal K q₂ W * cubePlaqVal K q₃ W := by
    funext W
    rw [← one_mul ((cubeActionSum K W) ^ 3)]
    unfold cubeActionSum
    rw [mul_sum_pow_three]
    simp only [one_mul]
  have hint : ∀ q₁ q₂ q₃,
      Integrable (fun W => cubePlaqVal K q₁ W * cubePlaqVal K q₂ W * cubePlaqVal K q₃ W)
        (piHaar (CubeLink K)) := fun q₁ q₂ q₃ =>
    integrable_of_meas_bound
      (((measurable_cubePlaqVal K q₁).mul (measurable_cubePlaqVal K q₂)).mul
        (measurable_cubePlaqVal K q₃)) (M := 1) fun W => by
      rw [abs_mul, abs_mul]
      have h12 : |cubePlaqVal K q₁ W| * |cubePlaqVal K q₂ W| ≤ 1 :=
        mul_le_one_of_le (abs_cubePlaqVal_le_one K q₁ W) (abs_nonneg _) (abs_cubePlaqVal_le_one K q₂ W)
      exact mul_le_one_of_le h12 (abs_nonneg _) (abs_cubePlaqVal_le_one K q₃ W)
  rw [hexp, integral_finsetSum _ fun q₁ _ =>
    integrable_finsetSum _ fun q₂ _ => integrable_finsetSum _ fun q₃ _ => hint q₁ q₂ q₃]
  refine Finset.sum_eq_zero fun q₁ hq₁ => ?_
  rw [integral_finsetSum _ fun q₂ _ => integrable_finsetSum _ fun q₃ _ => hint q₁ q₂ q₃]
  refine Finset.sum_eq_zero fun q₂ hq₂ => ?_
  rw [integral_finsetSum _ fun q₃ _ => hint q₁ q₂ q₃]
  exact Finset.sum_eq_zero fun q₃ hq₃ => integral_cubePlaqVal_triple hq₁ hq₂ hq₃

lemma integral_cubePlaq_mul_actionSum_one {K : ℕ} {q₀ : CubeSite K × (Fin 4 × Fin 4)}
    (hq₀ : q₀ ∈ cubePlaqSet K) :
    ∫ W : CubeLink K → SU2, cubePlaqVal K q₀ W * cubeActionSum K W ∂piHaar (CubeLink K) =
      1 / 4 := by
  have hexp : (fun W => cubePlaqVal K q₀ W * cubeActionSum K W) =
      fun W => ∑ q ∈ cubePlaqSet K, cubePlaqVal K q₀ W * cubePlaqVal K q W := by
    funext W; unfold cubeActionSum; rw [Finset.mul_sum]
  have hint : ∀ q, Integrable (fun W => cubePlaqVal K q₀ W * cubePlaqVal K q W)
      (piHaar (CubeLink K)) := fun q =>
    integrable_of_meas_bound ((measurable_cubePlaqVal K q₀).mul (measurable_cubePlaqVal K q))
      (M := 1) fun W => by
        rw [abs_mul]
        exact mul_le_one_of_le (abs_cubePlaqVal_le_one K q₀ W) (abs_nonneg _)
          (abs_cubePlaqVal_le_one K q W)
  rw [hexp, integral_finsetSum _ fun q _ => hint q, ← Finset.add_sum_erase _ _ hq₀]
  have hdiag : (∫ W, cubePlaqVal K q₀ W * cubePlaqVal K q₀ W ∂piHaar (CubeLink K)) = 1 / 4 := by
    simpa only [sq] using integral_cubePlaqVal_sq hq₀
  have hoff : ∑ q ∈ (cubePlaqSet K).erase q₀,
      ∫ W, cubePlaqVal K q₀ W * cubePlaqVal K q W ∂piHaar (CubeLink K) = 0 :=
    Finset.sum_eq_zero fun q hq =>
      integral_cubePlaqVal_mul_ne hq₀ (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq).symm
  rw [hdiag, hoff, add_zero]

lemma integral_cubePlaq_mul_actionSum_two {K : ℕ} {q₀ : CubeSite K × (Fin 4 × Fin 4)}
    (hq₀ : q₀ ∈ cubePlaqSet K) :
    ∫ W : CubeLink K → SU2, cubePlaqVal K q₀ W * (cubeActionSum K W) ^ 2 ∂piHaar (CubeLink K) =
      0 := by
  have hexp : (fun W => cubePlaqVal K q₀ W * (cubeActionSum K W) ^ 2) =
      fun W => ∑ q₁ ∈ cubePlaqSet K, ∑ q₂ ∈ cubePlaqSet K,
        cubePlaqVal K q₀ W * cubePlaqVal K q₁ W * cubePlaqVal K q₂ W := by
    funext W; unfold cubeActionSum; exact mul_sum_pow_two _ _ _
  have hint : ∀ q₁ q₂,
      Integrable (fun W => cubePlaqVal K q₀ W * cubePlaqVal K q₁ W * cubePlaqVal K q₂ W)
        (piHaar (CubeLink K)) := fun q₁ q₂ =>
    integrable_of_meas_bound
      (((measurable_cubePlaqVal K q₀).mul (measurable_cubePlaqVal K q₁)).mul
        (measurable_cubePlaqVal K q₂)) (M := 1) fun W => by
      rw [abs_mul, abs_mul]
      have h12 : |cubePlaqVal K q₀ W| * |cubePlaqVal K q₁ W| ≤ 1 :=
        mul_le_one_of_le (abs_cubePlaqVal_le_one K q₀ W) (abs_nonneg _) (abs_cubePlaqVal_le_one K q₁ W)
      exact mul_le_one_of_le h12 (abs_nonneg _) (abs_cubePlaqVal_le_one K q₂ W)
  rw [hexp, integral_finsetSum _ fun q₁ _ => integrable_finsetSum _ fun q₂ _ => hint q₁ q₂]
  refine Finset.sum_eq_zero fun q₁ hq₁ => ?_
  rw [integral_finsetSum _ fun q₂ _ => hint q₁ q₂]
  exact Finset.sum_eq_zero fun q₂ hq₂ => integral_cubePlaqVal_triple hq₀ hq₁ hq₂

lemma integral_cubePlaq_mul_actionSum_three {K : ℕ} {q₀ : CubeSite K × (Fin 4 × Fin 4)}
    (hq₀ : q₀ ∈ cubePlaqSet K) :
    ∫ W : CubeLink K → SU2, cubePlaqVal K q₀ W * (cubeActionSum K W) ^ 3 ∂piHaar (CubeLink K) =
      1 / 8 + 3 * (((cubePlaqSet K).card : ℝ) - 1) / 16 := by
  let S₀ := (cubePlaqSet K).erase q₀
  let R₀ : (CubeLink K → SU2) → ℝ := fun W => ∑ q ∈ S₀, cubePlaqVal K q W
  have hA : ∀ W, cubeActionSum K W = cubePlaqVal K q₀ W + R₀ W := fun W => by
    unfold cubeActionSum; exact (Finset.add_sum_erase _ _ hq₀).symm
  have hm_q0 : Measurable (cubePlaqVal K q₀) := measurable_cubePlaqVal K q₀
  have hm_R0 : Measurable R₀ := Finset.measurable_sum _ fun q _ => measurable_cubePlaqVal K q
  have hb_R0 : ∀ W, |R₀ W| ≤ (S₀.card : ℝ) := fun W => by
    calc
      |∑ q ∈ S₀, cubePlaqVal K q W| ≤ ∑ q ∈ S₀, |cubePlaqVal K q W| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q ∈ S₀, (1 : ℝ) := Finset.sum_le_sum fun q _ => abs_cubePlaqVal_le_one K q W
      _ = (S₀.card : ℝ) := by simp
  have hint_pow : ∀ a b : ℕ, Integrable (fun W => cubePlaqVal K q₀ W ^ a * R₀ W ^ b)
      (piHaar (CubeLink K)) := fun a b =>
    integrable_of_meas_bound ((hm_q0.pow_const a).mul (hm_R0.pow_const b))
      (M := (S₀.card : ℝ) ^ b) fun W => by
        rw [abs_mul, abs_pow, abs_pow]
        have h1 : |cubePlaqVal K q₀ W| ^ a ≤ 1 :=
          pow_le_one₀ (abs_nonneg _) (abs_cubePlaqVal_le_one K q₀ W)
        have h2 : |R₀ W| ^ b ≤ (S₀.card : ℝ) ^ b :=
          pow_le_pow_left₀ (abs_nonneg _) (hb_R0 W) b
        calc
          |cubePlaqVal K q₀ W| ^ a * |R₀ W| ^ b ≤ 1 * (S₀.card : ℝ) ^ b :=
            mul_le_mul h1 h2 (by positivity) zero_le_one
          _ = (S₀.card : ℝ) ^ b := one_mul _
  have hexp : (fun W => cubePlaqVal K q₀ W * (cubeActionSum K W) ^ 3) =
      fun W => ((cubePlaqVal K q₀ W ^ 4 + 3 * (cubePlaqVal K q₀ W ^ 3 * R₀ W)) +
        3 * (cubePlaqVal K q₀ W ^ 2 * R₀ W ^ 2)) + cubePlaqVal K q₀ W * R₀ W ^ 3 := by
    funext W; rw [hA W]; ring
  have hI4 : ∫ W, cubePlaqVal K q₀ W ^ 4 ∂piHaar (CubeLink K) = 1 / 8 :=
    integral_cubePlaqVal_pow_four hq₀
  have hI31 : ∫ W, cubePlaqVal K q₀ W ^ 3 * R₀ W ∂piHaar (CubeLink K) = 0 := by
    have hfun : (fun W => cubePlaqVal K q₀ W ^ 3 * R₀ W) =
        fun W => ∑ q ∈ S₀, cubePlaqVal K q₀ W * cubePlaqVal K q₀ W *
          cubePlaqVal K q₀ W * cubePlaqVal K q W := by
      funext W; dsimp only [R₀]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    have hint1 : ∀ q,
        Integrable (fun W => cubePlaqVal K q₀ W * cubePlaqVal K q₀ W *
          cubePlaqVal K q₀ W * cubePlaqVal K q W) (piHaar (CubeLink K)) := fun q =>
      integrable_of_meas_bound
        (((hm_q0.mul hm_q0).mul hm_q0).mul (measurable_cubePlaqVal K q)) (M := 1) fun W => by
          simp only [abs_mul]
          have hq := abs_cubePlaqVal_le_one K q₀ W
          have hr := abs_cubePlaqVal_le_one K q W
          have h2 : |cubePlaqVal K q₀ W| * |cubePlaqVal K q₀ W| ≤ 1 :=
            mul_le_one_of_le hq (abs_nonneg _) hq
          have h3 : |cubePlaqVal K q₀ W| * |cubePlaqVal K q₀ W| * |cubePlaqVal K q₀ W| ≤ 1 :=
            mul_le_one_of_le h2 (abs_nonneg _) hq
          exact mul_le_one_of_le h3 (abs_nonneg _) hr
    rw [hfun, integral_finsetSum _ fun q _ => hint1 q]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hne : q ≠ q₀ := Finset.ne_of_mem_erase hq
    exact integral_cubePlaqVal_four_classify hq₀ hq₀ hq₀ (Finset.mem_of_mem_erase hq)
      (by rintro (⟨_, _, h⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩) <;> exact hne h.symm)
  have hI22 : ∫ W, cubePlaqVal K q₀ W ^ 2 * R₀ W ^ 2 ∂piHaar (CubeLink K) =
      (S₀.card : ℝ) / 16 := by
    have hfun : (fun W => cubePlaqVal K q₀ W ^ 2 * R₀ W ^ 2) =
        fun W => ∑ q₁ ∈ S₀, ∑ q₂ ∈ S₀,
          cubePlaqVal K q₀ W * cubePlaqVal K q₀ W * cubePlaqVal K q₁ W * cubePlaqVal K q₂ W := by
      funext W; dsimp only [R₀]; rw [mul_sum_pow_two]
      exact Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => by ring
    have hint2 : ∀ q₁ q₂,
        Integrable (fun W => cubePlaqVal K q₀ W * cubePlaqVal K q₀ W *
          cubePlaqVal K q₁ W * cubePlaqVal K q₂ W) (piHaar (CubeLink K)) := fun q₁ q₂ =>
      integrable_of_meas_bound
        (((hm_q0.mul hm_q0).mul (measurable_cubePlaqVal K q₁)).mul (measurable_cubePlaqVal K q₂))
        (M := 1) fun W => by
          simp only [abs_mul]
          have h01 := mul_le_one_of_le (abs_cubePlaqVal_le_one K q₀ W) (abs_nonneg _)
            (abs_cubePlaqVal_le_one K q₀ W)
          have h012 := mul_le_one_of_le h01 (abs_nonneg _) (abs_cubePlaqVal_le_one K q₁ W)
          exact mul_le_one_of_le h012 (abs_nonneg _) (abs_cubePlaqVal_le_one K q₂ W)
    rw [hfun, integral_finsetSum _ fun q₁ _ => integrable_finsetSum _ fun q₂ _ => hint2 q₁ q₂]
    have hinner : ∀ q₁ ∈ S₀,
        (∫ W, ∑ q₂ ∈ S₀, cubePlaqVal K q₀ W * cubePlaqVal K q₀ W *
          cubePlaqVal K q₁ W * cubePlaqVal K q₂ W ∂piHaar (CubeLink K)) = 1 / 16 := fun q₁ hq₁ => by
      rw [integral_finsetSum _ fun q₂ _ => hint2 q₁ q₂, ← Finset.add_sum_erase _ _ hq₁]
      have hne1 : q₀ ≠ q₁ := (Finset.ne_of_mem_erase hq₁).symm
      have hdiag : (∫ W, cubePlaqVal K q₀ W * cubePlaqVal K q₀ W *
            cubePlaqVal K q₁ W * cubePlaqVal K q₁ W ∂piHaar (CubeLink K)) = 1 / 16 := by
        have hsq : (fun W => cubePlaqVal K q₀ W * cubePlaqVal K q₀ W *
              cubePlaqVal K q₁ W * cubePlaqVal K q₁ W) =
            fun W => cubePlaqVal K q₀ W ^ 2 * cubePlaqVal K q₁ W ^ 2 := by funext W; ring
        rw [hsq]
        exact integral_cubePlaqVal_sq_mul_sq hq₀ (Finset.mem_of_mem_erase hq₁) hne1
      have hoff : ∑ q₂ ∈ S₀.erase q₁,
          ∫ W, cubePlaqVal K q₀ W * cubePlaqVal K q₀ W *
            cubePlaqVal K q₁ W * cubePlaqVal K q₂ W ∂piHaar (CubeLink K) = 0 := by
        refine Finset.sum_eq_zero fun q₂ hq₂ => ?_
        have hne12 : q₁ ≠ q₂ := (Finset.ne_of_mem_erase hq₂).symm
        have hq₂' : q₂ ∈ S₀ := Finset.mem_of_mem_erase hq₂
        have hne02 : q₀ ≠ q₂ := (Finset.ne_of_mem_erase hq₂').symm
        exact integral_cubePlaqVal_four_classify hq₀ hq₀ (Finset.mem_of_mem_erase hq₁)
          (Finset.mem_of_mem_erase hq₂')
          (by rintro (⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩)
              · exact hne1 h
              · exact hne12 h
              · exact hne1 h
              · exact hne02 h)
      rw [hdiag, hoff, add_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    ring
  have hI13 : ∫ W, cubePlaqVal K q₀ W * R₀ W ^ 3 ∂piHaar (CubeLink K) = 0 := by
    have hfun : (fun W => cubePlaqVal K q₀ W * R₀ W ^ 3) =
        fun W => ∑ q₁ ∈ S₀, ∑ q₂ ∈ S₀, ∑ q₃ ∈ S₀,
          cubePlaqVal K q₀ W * cubePlaqVal K q₁ W * cubePlaqVal K q₂ W * cubePlaqVal K q₃ W := by
      funext W; dsimp only [R₀]; exact mul_sum_pow_three _ _ _
    have hint3 : ∀ q₁ q₂ q₃,
        Integrable (fun W => cubePlaqVal K q₀ W * cubePlaqVal K q₁ W *
          cubePlaqVal K q₂ W * cubePlaqVal K q₃ W) (piHaar (CubeLink K)) := fun q₁ q₂ q₃ =>
      integrable_of_meas_bound
        (((hm_q0.mul (measurable_cubePlaqVal K q₁)).mul (measurable_cubePlaqVal K q₂)).mul
          (measurable_cubePlaqVal K q₃)) (M := 1) fun W => by
          simp only [abs_mul]
          have h01 := mul_le_one_of_le (abs_cubePlaqVal_le_one K q₀ W) (abs_nonneg _)
            (abs_cubePlaqVal_le_one K q₁ W)
          have h012 := mul_le_one_of_le h01 (abs_nonneg _) (abs_cubePlaqVal_le_one K q₂ W)
          exact mul_le_one_of_le h012 (abs_nonneg _) (abs_cubePlaqVal_le_one K q₃ W)
    rw [hfun, integral_finsetSum _ fun q₁ _ =>
      integrable_finsetSum _ fun q₂ _ => integrable_finsetSum _ fun q₃ _ => hint3 q₁ q₂ q₃]
    refine Finset.sum_eq_zero fun q₁ hq₁ => ?_
    rw [integral_finsetSum _ fun q₂ _ => integrable_finsetSum _ fun q₃ _ => hint3 q₁ q₂ q₃]
    refine Finset.sum_eq_zero fun q₂ hq₂ => ?_
    rw [integral_finsetSum _ fun q₃ _ => hint3 q₁ q₂ q₃]
    refine Finset.sum_eq_zero fun q₃ hq₃ => ?_
    have hne1 : q₀ ≠ q₁ := (Finset.ne_of_mem_erase hq₁).symm
    have hne2 : q₀ ≠ q₂ := (Finset.ne_of_mem_erase hq₂).symm
    have hne3 : q₀ ≠ q₃ := (Finset.ne_of_mem_erase hq₃).symm
    exact integral_cubePlaqVal_four_classify hq₀ (Finset.mem_of_mem_erase hq₁)
      (Finset.mem_of_mem_erase hq₂) (Finset.mem_of_mem_erase hq₃)
      (by rintro (⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩)
          · exact hne1 h
          · exact hne1 h
          · exact hne2 h
          · exact hne3 h)
  have hi4 : Integrable (fun W => cubePlaqVal K q₀ W ^ 4) (piHaar (CubeLink K)) := by
    simpa using hint_pow 4 0
  have hi31 : Integrable (fun W => (3 : ℝ) * (cubePlaqVal K q₀ W ^ 3 * R₀ W)) (piHaar (CubeLink K)) := by
    simpa only [pow_one] using (hint_pow 3 1).const_mul 3
  have hi22 : Integrable (fun W => (3 : ℝ) * (cubePlaqVal K q₀ W ^ 2 * R₀ W ^ 2)) (piHaar (CubeLink K)) :=
    (hint_pow 2 2).const_mul 3
  have hi13 : Integrable (fun W => cubePlaqVal K q₀ W * R₀ W ^ 3) (piHaar (CubeLink K)) := by
    simpa only [pow_one] using hint_pow 1 3
  rw [hexp, integral_add (piHaar_integrable_add (piHaar_integrable_add hi4 hi31) hi22) hi13,
    integral_add (piHaar_integrable_add hi4 hi31) hi22,
    integral_add hi4 hi31, integral_const_mul, integral_const_mul, hI4, hI31, hI22, hI13]
  have hcard : (S₀.card : ℝ) = ((cubePlaqSet K).card : ℝ) - 1 := by
    have h1 : 1 ≤ (cubePlaqSet K).card := Finset.card_pos.mpr ⟨q₀, hq₀⟩
    have hc : S₀.card = (cubePlaqSet K).card - 1 := Finset.card_erase_of_mem hq₀
    rw [hc, Nat.cast_sub h1, Nat.cast_one]
  rw [hcard]
  ring

lemma integral_unitPlaqs_mul_actionSum_zero {K : ℕ} (hK : 1 ≤ K) :
    ∫ W : CubeLink K → SU2,
      cubePlaqVal K (unitPlaq0 K hK) W * cubePlaqVal K (unitPlaq1 K hK) W
      ∂piHaar (CubeLink K) = 0 :=
  integral_cubePlaqVal_mul_ne (unitPlaq0_mem hK) (unitPlaq1_mem hK) (unitPlaq0_ne_unitPlaq1 hK)

lemma integral_unitPlaqs_mul_actionSum_one {K : ℕ} (hK : 1 ≤ K) :
    ∫ W : CubeLink K → SU2,
      cubePlaqVal K (unitPlaq0 K hK) W * cubePlaqVal K (unitPlaq1 K hK) W * cubeActionSum K W
      ∂piHaar (CubeLink K) = 0 := by
  have hexp : (fun W => cubePlaqVal K (unitPlaq0 K hK) W * cubePlaqVal K (unitPlaq1 K hK) W *
        cubeActionSum K W) =
      fun W => ∑ q ∈ cubePlaqSet K,
        cubePlaqVal K (unitPlaq0 K hK) W * cubePlaqVal K (unitPlaq1 K hK) W *
          cubePlaqVal K q W := by
    funext W; unfold cubeActionSum; rw [Finset.mul_sum]
  have hint : ∀ q,
      Integrable (fun W => cubePlaqVal K (unitPlaq0 K hK) W * cubePlaqVal K (unitPlaq1 K hK) W *
        cubePlaqVal K q W) (piHaar (CubeLink K)) := fun q =>
    integrable_of_meas_bound
      (((measurable_cubePlaqVal K _).mul (measurable_cubePlaqVal K _)).mul
        (measurable_cubePlaqVal K q)) (M := 1) fun W => by
      simp only [abs_mul]
      have h01 := mul_le_one_of_le (abs_cubePlaqVal_le_one K (unitPlaq0 K hK) W) (abs_nonneg _)
        (abs_cubePlaqVal_le_one K (unitPlaq1 K hK) W)
      exact mul_le_one_of_le h01 (abs_nonneg _) (abs_cubePlaqVal_le_one K q W)
  rw [hexp, integral_finsetSum _ fun q _ => hint q]
  exact Finset.sum_eq_zero fun q hq =>
    integral_cubePlaqVal_triple (unitPlaq0_mem hK) (unitPlaq1_mem hK) hq

lemma integral_unitPlaqs_mul_actionSum_three {K : ℕ} (hK : 1 ≤ K) :
    ∫ W : CubeLink K → SU2,
      cubePlaqVal K (unitPlaq0 K hK) W * cubePlaqVal K (unitPlaq1 K hK) W *
        (cubeActionSum K W) ^ 3
      ∂piHaar (CubeLink K) = 0 := by
  have hexp : (fun W => cubePlaqVal K (unitPlaq0 K hK) W * cubePlaqVal K (unitPlaq1 K hK) W *
        (cubeActionSum K W) ^ 3) =
      fun W => ∑ q₁ ∈ cubePlaqSet K, ∑ q₂ ∈ cubePlaqSet K, ∑ q₃ ∈ cubePlaqSet K,
        cubePlaqVal K (unitPlaq0 K hK) W * cubePlaqVal K (unitPlaq1 K hK) W *
          cubePlaqVal K q₁ W * cubePlaqVal K q₂ W * cubePlaqVal K q₃ W := by
    funext W; unfold cubeActionSum; exact mul_sum_pow_three _ _ _
  have hint : ∀ q₁ q₂ q₃,
      Integrable (fun W => cubePlaqVal K (unitPlaq0 K hK) W * cubePlaqVal K (unitPlaq1 K hK) W *
        cubePlaqVal K q₁ W * cubePlaqVal K q₂ W * cubePlaqVal K q₃ W)
        (piHaar (CubeLink K)) := fun q₁ q₂ q₃ =>
    integrable_of_meas_bound
      (((((measurable_cubePlaqVal K _).mul (measurable_cubePlaqVal K _)).mul
        (measurable_cubePlaqVal K q₁)).mul (measurable_cubePlaqVal K q₂)).mul
        (measurable_cubePlaqVal K q₃)) (M := 1) fun W => by
      simp only [abs_mul]
      have h01 := mul_le_one_of_le (abs_cubePlaqVal_le_one K (unitPlaq0 K hK) W) (abs_nonneg _)
        (abs_cubePlaqVal_le_one K (unitPlaq1 K hK) W)
      have h012 := mul_le_one_of_le h01 (abs_nonneg _) (abs_cubePlaqVal_le_one K q₁ W)
      have h0123 := mul_le_one_of_le h012 (abs_nonneg _) (abs_cubePlaqVal_le_one K q₂ W)
      exact mul_le_one_of_le h0123 (abs_nonneg _) (abs_cubePlaqVal_le_one K q₃ W)
  rw [hexp, integral_finsetSum _ fun q₁ _ =>
    integrable_finsetSum _ fun q₂ _ => integrable_finsetSum _ fun q₃ _ => hint q₁ q₂ q₃]
  refine Finset.sum_eq_zero fun q₁ hq₁ => ?_
  rw [integral_finsetSum _ fun q₂ _ => integrable_finsetSum _ fun q₃ _ => hint q₁ q₂ q₃]
  refine Finset.sum_eq_zero fun q₂ hq₂ => ?_
  rw [integral_finsetSum _ fun q₃ _ => hint q₁ q₂ q₃]
  exact Finset.sum_eq_zero fun q₃ hq₃ => integral_cubePlaqVal_P0_P1_triple hK hq₁ hq₂ hq₃

private def restPlaqSet (K : ℕ) (hK : 1 ≤ K) : Finset (CubeSite K × (Fin 4 × Fin 4)) :=
  ((cubePlaqSet K).erase (unitPlaq0 K hK)).erase (unitPlaq1 K hK)

private lemma restPlaqSet_mem {K : ℕ} (hK : 1 ≤ K) {q : CubeSite K × (Fin 4 × Fin 4)}
    (hq : q ∈ restPlaqSet K hK) :
    q ∈ cubePlaqSet K ∧ q ≠ unitPlaq0 K hK ∧ q ≠ unitPlaq1 K hK := by
  unfold restPlaqSet at hq
  have h1 := Finset.ne_of_mem_erase hq
  have h2 := Finset.mem_of_mem_erase hq
  exact ⟨Finset.mem_of_mem_erase h2, Finset.ne_of_mem_erase h2, h1⟩

private lemma restPlaqSet_card {K : ℕ} (hK : 1 ≤ K) :
    ((restPlaqSet K hK).card : ℝ) = ((cubePlaqSet K).card : ℝ) - 2 := by
  have hmem1 : unitPlaq1 K hK ∈ (cubePlaqSet K).erase (unitPlaq0 K hK) :=
    Finset.mem_erase.mpr ⟨(unitPlaq0_ne_unitPlaq1 hK).symm, unitPlaq1_mem hK⟩
  have h2 : 2 ≤ (cubePlaqSet K).card := by
    have hsub : ({unitPlaq0 K hK, unitPlaq1 K hK} : Finset _) ⊆ cubePlaqSet K := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact unitPlaq0_mem hK
      · exact unitPlaq1_mem hK
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair (unitPlaq0_ne_unitPlaq1 hK)] at hc
    exact hc
  have hc1 : ((cubePlaqSet K).erase (unitPlaq0 K hK)).card = (cubePlaqSet K).card - 1 :=
    Finset.card_erase_of_mem (unitPlaq0_mem hK)
  have hc2 : (restPlaqSet K hK).card = ((cubePlaqSet K).erase (unitPlaq0 K hK)).card - 1 :=
    Finset.card_erase_of_mem hmem1
  have hc : (restPlaqSet K hK).card = (cubePlaqSet K).card - 2 := by omega
  rw [hc, Nat.cast_sub h2, Nat.cast_ofNat]

private lemma cubeActionSum_split_P0_P1 {K : ℕ} (hK : 1 ≤ K) (W : CubeLink K → SU2) :
    cubeActionSum K W =
      cubePlaqVal K (unitPlaq0 K hK) W + cubePlaqVal K (unitPlaq1 K hK) W +
        ∑ q ∈ restPlaqSet K hK, cubePlaqVal K q W := by
  unfold cubeActionSum restPlaqSet
  have hmem1 : unitPlaq1 K hK ∈ (cubePlaqSet K).erase (unitPlaq0 K hK) :=
    Finset.mem_erase.mpr ⟨(unitPlaq0_ne_unitPlaq1 hK).symm, unitPlaq1_mem hK⟩
  rw [← Finset.add_sum_erase _ _ (unitPlaq0_mem hK), ← Finset.add_sum_erase _ _ hmem1, add_assoc]

private lemma integral_P0_pow_P1_pow_eq_zero {K : ℕ} (hK : 1 ≤ K) {a b : ℕ}
    (hodd : Odd a ∨ Odd b) :
    ∫ W : CubeLink K → SU2,
      cubePlaqVal K (unitPlaq0 K hK) W ^ a * cubePlaqVal K (unitPlaq1 K hK) W ^ b
      ∂piHaar (CubeLink K) = 0 := by
  have hdisj := cubePlaqLinks_unitPlaq0_disjoint_unitPlaq1 hK
  rcases hodd with ha | hb
  · have hez : ((0, 0, 0, 0), (0 : Fin 4)) ∈ cubePlaqLinks K (unitPlaq0 K hK) := by
      rw [cubePlaqLinks_unitPlaq0_eq hK]; simp [plaqLinksZ4]
    have hnorm : siteZ4Norm (0, 0, 0, 0) ≤ K := by simp [siteZ4Norm]
    let e : CubeLink K := (z4ToCube K (0, 0, 0, 0) hnorm, 0)
    have he_eq : (cubeToZ4 K e.1, e.2) = ((0, 0, 0, 0), (0 : Fin 4)) := by
      simp [e, cubeToZ4_z4ToCube]
    have hnot1 : (cubeToZ4 K e.1, e.2) ∉ cubePlaqLinks K (unitPlaq1 K hK) := by
      rw [he_eq]; exact Finset.disjoint_left.mp hdisj hez
    refine integral_piHaar_eq_zero_of_negOne_flip e fun W => ?_
    rw [cubePlaqVal_update_negOne (unitPlaq0_mem hK) e W,
      cubePlaqVal_update_negOne (unitPlaq1_mem hK) e W]
    change (if (cubeToZ4 K e.1, e.2) ∈ cubePlaqLinks K (unitPlaq0 K hK) then _ else _) ^ a *
      (if (cubeToZ4 K e.1, e.2) ∈ cubePlaqLinks K (unitPlaq1 K hK) then _ else _) ^ b = _
    simp only [he_eq ▸ hez, hnot1, ↓reduceIte]
    rw [ha.neg_pow]
    ring
  · have hez : ((0, 0, 0, 1), (0 : Fin 4)) ∈ cubePlaqLinks K (unitPlaq1 K hK) := by
      rw [cubePlaqLinks_unitPlaq1_eq hK]; simp [plaqLinksZ4]
    have hnorm : siteZ4Norm (0, 0, 0, 1) ≤ K := by simp [siteZ4Norm]; omega
    let e : CubeLink K := (z4ToCube K (0, 0, 0, 1) hnorm, 0)
    have he_eq : (cubeToZ4 K e.1, e.2) = ((0, 0, 0, 1), (0 : Fin 4)) := by
      simp [e, cubeToZ4_z4ToCube]
    have hnot0 : (cubeToZ4 K e.1, e.2) ∉ cubePlaqLinks K (unitPlaq0 K hK) := by
      rw [he_eq]; exact Finset.disjoint_right.mp hdisj hez
    refine integral_piHaar_eq_zero_of_negOne_flip e fun W => ?_
    rw [cubePlaqVal_update_negOne (unitPlaq0_mem hK) e W,
      cubePlaqVal_update_negOne (unitPlaq1_mem hK) e W]
    change (if (cubeToZ4 K e.1, e.2) ∈ cubePlaqLinks K (unitPlaq0 K hK) then _ else _) ^ a *
      (if (cubeToZ4 K e.1, e.2) ∈ cubePlaqLinks K (unitPlaq1 K hK) then _ else _) ^ b = _
    simp only [hnot0, he_eq ▸ hez, ↓reduceIte]
    rw [hb.neg_pow]
    ring

private lemma integral_P0_pow_P1_pow_mul_rest_eq_zero {K : ℕ} (hK : 1 ≤ K) (a b : ℕ)
    {r : CubeSite K × (Fin 4 × Fin 4)} (hr : r ∈ restPlaqSet K hK) :
    ∫ W : CubeLink K → SU2,
      cubePlaqVal K (unitPlaq0 K hK) W ^ a * cubePlaqVal K (unitPlaq1 K hK) W ^ b *
        cubePlaqVal K r W
      ∂piHaar (CubeLink K) = 0 := by
  rcases restPlaqSet_mem hK hr with ⟨hr_mem, hr0, hr1⟩
  obtain ⟨e, he_r, he_0, he_1⟩ :=
    exists_free_link_of_ne_two hr_mem (unitPlaq0_mem hK) (unitPlaq1_mem hK) hr0 hr1
  refine integral_piHaar_eq_zero_of_negOne_flip e fun W => ?_
  rw [cubePlaqVal_update_negOne (unitPlaq0_mem hK) e W,
    cubePlaqVal_update_negOne (unitPlaq1_mem hK) e W,
    cubePlaqVal_update_negOne hr_mem e W]
  simp only [he_0, he_1, he_r, ↓reduceIte]
  ring

private lemma integral_P0_pow_P1_pow_R1_eq_zero {K : ℕ} (hK : 1 ≤ K) (a b : ℕ) :
    ∫ W : CubeLink K → SU2,
      cubePlaqVal K (unitPlaq0 K hK) W ^ a * cubePlaqVal K (unitPlaq1 K hK) W ^ b *
        (∑ q ∈ restPlaqSet K hK, cubePlaqVal K q W)
      ∂piHaar (CubeLink K) = 0 := by
  have hexp : (fun W => cubePlaqVal K (unitPlaq0 K hK) W ^ a *
        cubePlaqVal K (unitPlaq1 K hK) W ^ b * (∑ q ∈ restPlaqSet K hK, cubePlaqVal K q W)) =
      fun W => ∑ q ∈ restPlaqSet K hK,
        cubePlaqVal K (unitPlaq0 K hK) W ^ a * cubePlaqVal K (unitPlaq1 K hK) W ^ b *
          cubePlaqVal K q W := by
    funext W; rw [Finset.mul_sum]
  have hint : ∀ q,
      Integrable (fun W => cubePlaqVal K (unitPlaq0 K hK) W ^ a *
        cubePlaqVal K (unitPlaq1 K hK) W ^ b * cubePlaqVal K q W) (piHaar (CubeLink K)) := fun q =>
    integrable_of_meas_bound
      ((((measurable_cubePlaqVal K _).pow_const a).mul ((measurable_cubePlaqVal K _).pow_const b)).mul
        (measurable_cubePlaqVal K q)) (M := 1) fun W => by
      simp only [abs_mul, abs_pow]
      have h1 := pow_le_one₀ (abs_nonneg _) (abs_cubePlaqVal_le_one K (unitPlaq0 K hK) W) (n := a)
      have h2 := pow_le_one₀ (abs_nonneg _) (abs_cubePlaqVal_le_one K (unitPlaq1 K hK) W) (n := b)
      have h12 := mul_le_one_of_le h1 (by positivity) h2
      exact mul_le_one_of_le h12 (abs_nonneg _) (abs_cubePlaqVal_le_one K q W)
  rw [hexp, integral_finsetSum _ fun q _ => hint q]
  exact Finset.sum_eq_zero fun q hq => integral_P0_pow_P1_pow_mul_rest_eq_zero hK a b hq

private lemma integral_P0_pow_P1_pow_mul_rest2_eq_zero {K : ℕ} (hK : 1 ≤ K) {a b : ℕ}
    (hodd : Odd a ∨ Odd b) {r₁ r₂ : CubeSite K × (Fin 4 × Fin 4)}
    (hr₁ : r₁ ∈ restPlaqSet K hK) (hr₂ : r₂ ∈ restPlaqSet K hK) :
    ∫ W : CubeLink K → SU2,
      cubePlaqVal K (unitPlaq0 K hK) W ^ a * cubePlaqVal K (unitPlaq1 K hK) W ^ b *
        cubePlaqVal K r₁ W * cubePlaqVal K r₂ W
      ∂piHaar (CubeLink K) = 0 := by
  rcases restPlaqSet_mem hK hr₁ with ⟨h1, h10, h11⟩
  rcases restPlaqSet_mem hK hr₂ with ⟨h2, h20, h21⟩
  have hdisj := cubePlaqLinks_unitPlaq0_disjoint_unitPlaq1 hK
  rcases hodd with ha | hb
  · obtain ⟨e, he0, he_r1, he_r2⟩ :=
      exists_free_link_of_ne_two (unitPlaq0_mem hK) h1 h2 h10.symm h20.symm
    have he1 : (cubeToZ4 K e.1, e.2) ∉ plaqLinksZ4 (cubeToZ4 K (unitPlaq1 K hK).1)
        (unitPlaq1 K hK).2.1 (unitPlaq1 K hK).2.2 :=
      Finset.disjoint_left.mp hdisj he0
    refine integral_piHaar_eq_zero_of_negOne_flip e fun W => ?_
    rw [cubePlaqVal_update_negOne (unitPlaq0_mem hK) e W,
      cubePlaqVal_update_negOne (unitPlaq1_mem hK) e W,
      cubePlaqVal_update_negOne h1 e W, cubePlaqVal_update_negOne h2 e W]
    simp only [he0, he1, he_r1, he_r2, ↓reduceIte]
    rw [ha.neg_pow]
    ring
  · obtain ⟨e, he1, he_r1, he_r2⟩ :=
      exists_free_link_of_ne_two (unitPlaq1_mem hK) h1 h2 h11.symm h21.symm
    have he0 : (cubeToZ4 K e.1, e.2) ∉ plaqLinksZ4 (cubeToZ4 K (unitPlaq0 K hK).1)
        (unitPlaq0 K hK).2.1 (unitPlaq0 K hK).2.2 :=
      Finset.disjoint_right.mp hdisj he1
    refine integral_piHaar_eq_zero_of_negOne_flip e fun W => ?_
    rw [cubePlaqVal_update_negOne (unitPlaq0_mem hK) e W,
      cubePlaqVal_update_negOne (unitPlaq1_mem hK) e W,
      cubePlaqVal_update_negOne h1 e W, cubePlaqVal_update_negOne h2 e W]
    simp only [he0, he1, he_r1, he_r2, ↓reduceIte]
    rw [hb.neg_pow]
    ring

private lemma integral_P0_pow_P1_pow_R2_eq_zero {K : ℕ} (hK : 1 ≤ K) {a b : ℕ}
    (hodd : Odd a ∨ Odd b) :
    ∫ W : CubeLink K → SU2,
      cubePlaqVal K (unitPlaq0 K hK) W ^ a * cubePlaqVal K (unitPlaq1 K hK) W ^ b *
        (∑ q ∈ restPlaqSet K hK, cubePlaqVal K q W) ^ 2
      ∂piHaar (CubeLink K) = 0 := by
  have hexp : (fun W => cubePlaqVal K (unitPlaq0 K hK) W ^ a *
        cubePlaqVal K (unitPlaq1 K hK) W ^ b *
        (∑ q ∈ restPlaqSet K hK, cubePlaqVal K q W) ^ 2) =
      fun W => ∑ r₁ ∈ restPlaqSet K hK, ∑ r₂ ∈ restPlaqSet K hK,
        cubePlaqVal K (unitPlaq0 K hK) W ^ a * cubePlaqVal K (unitPlaq1 K hK) W ^ b *
          cubePlaqVal K r₁ W * cubePlaqVal K r₂ W := by
    funext W; exact mul_sum_pow_two _ _ _
  have hint : ∀ r₁ r₂,
      Integrable (fun W => cubePlaqVal K (unitPlaq0 K hK) W ^ a *
        cubePlaqVal K (unitPlaq1 K hK) W ^ b * cubePlaqVal K r₁ W * cubePlaqVal K r₂ W)
        (piHaar (CubeLink K)) := fun r₁ r₂ =>
    integrable_of_meas_bound
      (((((measurable_cubePlaqVal K _).pow_const a).mul
        ((measurable_cubePlaqVal K _).pow_const b)).mul (measurable_cubePlaqVal K r₁)).mul
        (measurable_cubePlaqVal K r₂)) (M := 1) fun W => by
      simp only [abs_mul, abs_pow]
      have h1 := pow_le_one₀ (abs_nonneg _) (abs_cubePlaqVal_le_one K (unitPlaq0 K hK) W) (n := a)
      have h2 := pow_le_one₀ (abs_nonneg _) (abs_cubePlaqVal_le_one K (unitPlaq1 K hK) W) (n := b)
      have h12 := mul_le_one_of_le h1 (by positivity) h2
      have h123 := mul_le_one_of_le h12 (abs_nonneg _) (abs_cubePlaqVal_le_one K r₁ W)
      exact mul_le_one_of_le h123 (abs_nonneg _) (abs_cubePlaqVal_le_one K r₂ W)
  rw [hexp, integral_finsetSum _ fun r₁ _ => integrable_finsetSum _ fun r₂ _ => hint r₁ r₂]
  refine Finset.sum_eq_zero fun r₁ hr₁ => ?_
  rw [integral_finsetSum _ fun r₂ _ => hint r₁ r₂]
  exact Finset.sum_eq_zero fun r₂ hr₂ => integral_P0_pow_P1_pow_mul_rest2_eq_zero hK hodd hr₁ hr₂

private lemma integral_P0_pow_P1_pow_R3_eq_zero {K : ℕ} (hK : 1 ≤ K) {a b : ℕ}
    (hodd : Odd a ∨ Odd b) :
    ∫ W : CubeLink K → SU2,
      cubePlaqVal K (unitPlaq0 K hK) W ^ a * cubePlaqVal K (unitPlaq1 K hK) W ^ b *
        (∑ q ∈ restPlaqSet K hK, cubePlaqVal K q W) ^ 3
      ∂piHaar (CubeLink K) = 0 := by
  have hexp : (fun W => cubePlaqVal K (unitPlaq0 K hK) W ^ a *
        cubePlaqVal K (unitPlaq1 K hK) W ^ b *
        (∑ q ∈ restPlaqSet K hK, cubePlaqVal K q W) ^ 3) =
      fun W => ∑ r₁ ∈ restPlaqSet K hK, ∑ r₂ ∈ restPlaqSet K hK, ∑ r₃ ∈ restPlaqSet K hK,
        cubePlaqVal K (unitPlaq0 K hK) W ^ a * cubePlaqVal K (unitPlaq1 K hK) W ^ b *
          cubePlaqVal K r₁ W * cubePlaqVal K r₂ W * cubePlaqVal K r₃ W := by
    funext W; exact mul_sum_pow_three _ _ _
  have hint : ∀ r₁ r₂ r₃,
      Integrable (fun W => cubePlaqVal K (unitPlaq0 K hK) W ^ a *
        cubePlaqVal K (unitPlaq1 K hK) W ^ b * cubePlaqVal K r₁ W *
        cubePlaqVal K r₂ W * cubePlaqVal K r₃ W) (piHaar (CubeLink K)) := fun r₁ r₂ r₃ =>
    integrable_of_meas_bound
      ((((((measurable_cubePlaqVal K _).pow_const a).mul
        ((measurable_cubePlaqVal K _).pow_const b)).mul (measurable_cubePlaqVal K r₁)).mul
        (measurable_cubePlaqVal K r₂)).mul (measurable_cubePlaqVal K r₃)) (M := 1) fun W => by
      simp only [abs_mul, abs_pow]
      have h1 := pow_le_one₀ (abs_nonneg _) (abs_cubePlaqVal_le_one K (unitPlaq0 K hK) W) (n := a)
      have h2 := pow_le_one₀ (abs_nonneg _) (abs_cubePlaqVal_le_one K (unitPlaq1 K hK) W) (n := b)
      have h12 := mul_le_one_of_le h1 (by positivity) h2
      have h123 := mul_le_one_of_le h12 (abs_nonneg _) (abs_cubePlaqVal_le_one K r₁ W)
      have h1234 := mul_le_one_of_le h123 (abs_nonneg _) (abs_cubePlaqVal_le_one K r₂ W)
      exact mul_le_one_of_le h1234 (abs_nonneg _) (abs_cubePlaqVal_le_one K r₃ W)
  rw [hexp, integral_finsetSum _ fun r₁ _ =>
    integrable_finsetSum _ fun r₂ _ => integrable_finsetSum _ fun r₃ _ => hint r₁ r₂ r₃]
  refine Finset.sum_eq_zero fun r₁ hr₁ => ?_
  rw [integral_finsetSum _ fun r₂ _ => integrable_finsetSum _ fun r₃ _ => hint r₁ r₂ r₃]
  refine Finset.sum_eq_zero fun r₂ hr₂ => ?_
  rw [integral_finsetSum _ fun r₃ _ => hint r₁ r₂ r₃]
  refine Finset.sum_eq_zero fun r₃ hr₃ => ?_
  rcases restPlaqSet_mem hK hr₁ with ⟨h1, h10, h11⟩
  rcases restPlaqSet_mem hK hr₂ with ⟨h2, h20, h21⟩
  rcases restPlaqSet_mem hK hr₃ with ⟨h3, h30, h31⟩
  have hdisj := cubePlaqLinks_unitPlaq0_disjoint_unitPlaq1 hK
  let s : Finset (CubeSite K × (Fin 4 × Fin 4)) := {r₁, r₂, r₃}
  have hs_card : s.card ≤ 3 :=
    (Finset.card_insert_le ..).trans (Nat.add_le_add_right
      ((Finset.card_insert_le ..).trans (by simp)) 1)
  rcases hodd with ha | hb
  · obtain ⟨ez, hez0, hez_avoid⟩ := exists_link_avoiding_finset (unitPlaq0_mem hK) s
      (fun r hr => by
        simp only [s, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        · exact ⟨h1, h10⟩
        · exact ⟨h2, h20⟩
        · exact ⟨h3, h30⟩) hs_card
    have hnorm : siteZ4Norm ez.1 ≤ K := siteZ4Norm_le_of_mem_plaqLinksZ4 (unitPlaq0_mem hK) hez0
    let e : CubeLink K := (z4ToCube K ez.1 hnorm, ez.2)
    have he_eq : (cubeToZ4 K e.1, e.2) = ez := by
      rcases ez with ⟨z, μ⟩; exact Prod.ext (cubeToZ4_z4ToCube K z hnorm) rfl
    have he1 : ez ∉ cubePlaqLinks K (unitPlaq1 K hK) := Finset.disjoint_left.mp hdisj hez0
    refine integral_piHaar_eq_zero_of_negOne_flip e fun W => ?_
    rw [cubePlaqVal_update_negOne (unitPlaq0_mem hK) e W,
      cubePlaqVal_update_negOne (unitPlaq1_mem hK) e W,
      cubePlaqVal_update_negOne h1 e W, cubePlaqVal_update_negOne h2 e W,
      cubePlaqVal_update_negOne h3 e W]
    change (if (cubeToZ4 K e.1, e.2) ∈ cubePlaqLinks K (unitPlaq0 K hK) then _ else _) ^ a *
      (if (cubeToZ4 K e.1, e.2) ∈ cubePlaqLinks K (unitPlaq1 K hK) then _ else _) ^ b *
      (if (cubeToZ4 K e.1, e.2) ∈ cubePlaqLinks K r₁ then _ else _) *
      (if (cubeToZ4 K e.1, e.2) ∈ cubePlaqLinks K r₂ then _ else _) *
      (if (cubeToZ4 K e.1, e.2) ∈ cubePlaqLinks K r₃ then _ else _) = _
    rw [he_eq]
    simp only [hez0, he1, hez_avoid r₁ (by simp [s]), hez_avoid r₂ (by simp [s]),
      hez_avoid r₃ (by simp [s]), ↓reduceIte]
    rw [ha.neg_pow]
    ring
  · obtain ⟨ez, hez1, hez_avoid⟩ := exists_link_avoiding_finset (unitPlaq1_mem hK) s
      (fun r hr => by
        simp only [s, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        · exact ⟨h1, h11⟩
        · exact ⟨h2, h21⟩
        · exact ⟨h3, h31⟩) hs_card
    have hnorm : siteZ4Norm ez.1 ≤ K := siteZ4Norm_le_of_mem_plaqLinksZ4 (unitPlaq1_mem hK) hez1
    let e : CubeLink K := (z4ToCube K ez.1 hnorm, ez.2)
    have he_eq : (cubeToZ4 K e.1, e.2) = ez := by
      rcases ez with ⟨z, μ⟩; exact Prod.ext (cubeToZ4_z4ToCube K z hnorm) rfl
    have he0 : ez ∉ cubePlaqLinks K (unitPlaq0 K hK) := Finset.disjoint_right.mp hdisj hez1
    refine integral_piHaar_eq_zero_of_negOne_flip e fun W => ?_
    rw [cubePlaqVal_update_negOne (unitPlaq0_mem hK) e W,
      cubePlaqVal_update_negOne (unitPlaq1_mem hK) e W,
      cubePlaqVal_update_negOne h1 e W, cubePlaqVal_update_negOne h2 e W,
      cubePlaqVal_update_negOne h3 e W]
    change (if (cubeToZ4 K e.1, e.2) ∈ cubePlaqLinks K (unitPlaq0 K hK) then _ else _) ^ a *
      (if (cubeToZ4 K e.1, e.2) ∈ cubePlaqLinks K (unitPlaq1 K hK) then _ else _) ^ b *
      (if (cubeToZ4 K e.1, e.2) ∈ cubePlaqLinks K r₁ then _ else _) *
      (if (cubeToZ4 K e.1, e.2) ∈ cubePlaqLinks K r₂ then _ else _) *
      (if (cubeToZ4 K e.1, e.2) ∈ cubePlaqLinks K r₃ then _ else _) = _
    rw [he_eq]
    simp only [he0, hez1, hez_avoid r₁ (by simp [s]), hez_avoid r₂ (by simp [s]),
      hez_avoid r₃ (by simp [s]), ↓reduceIte]
    rw [hb.neg_pow]
    ring

private lemma integrable_P0_P1_R_pow {K : ℕ} (hK : 1 ≤ K) (a b c : ℕ) :
    Integrable (fun W : CubeLink K → SU2 =>
      cubePlaqVal K (unitPlaq0 K hK) W ^ a * cubePlaqVal K (unitPlaq1 K hK) W ^ b *
        (∑ q ∈ restPlaqSet K hK, cubePlaqVal K q W) ^ c)
      (piHaar (CubeLink K)) := by
  have hm_R : Measurable (fun W : CubeLink K → SU2 =>
      ∑ q ∈ restPlaqSet K hK, cubePlaqVal K q W) :=
    Finset.measurable_sum _ fun q _ => measurable_cubePlaqVal K q
  refine integrable_of_meas_bound
    ((((measurable_cubePlaqVal K _).pow_const a).mul ((measurable_cubePlaqVal K _).pow_const b)).mul
      (hm_R.pow_const c)) (M := ((restPlaqSet K hK).card : ℝ) ^ c) fun W => ?_
  simp only [abs_mul, abs_pow]
  have h1 := pow_le_one₀ (abs_nonneg _) (abs_cubePlaqVal_le_one K (unitPlaq0 K hK) W) (n := a)
  have h2 := pow_le_one₀ (abs_nonneg _) (abs_cubePlaqVal_le_one K (unitPlaq1 K hK) W) (n := b)
  have h12 := mul_le_one_of_le h1 (by positivity) h2
  have hR : |∑ q ∈ restPlaqSet K hK, cubePlaqVal K q W| ≤ ((restPlaqSet K hK).card : ℝ) := by
    calc
      |∑ q ∈ restPlaqSet K hK, cubePlaqVal K q W|
          ≤ ∑ q ∈ restPlaqSet K hK, |cubePlaqVal K q W| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q ∈ restPlaqSet K hK, (1 : ℝ) :=
          Finset.sum_le_sum fun q _ => abs_cubePlaqVal_le_one K q W
      _ = ((restPlaqSet K hK).card : ℝ) := by simp
  have hRc : |∑ q ∈ restPlaqSet K hK, cubePlaqVal K q W| ^ c ≤ ((restPlaqSet K hK).card : ℝ) ^ c :=
    pow_le_pow_left₀ (abs_nonneg _) hR c
  calc
    |cubePlaqVal K (unitPlaq0 K hK) W| ^ a * |cubePlaqVal K (unitPlaq1 K hK) W| ^ b *
        |∑ q ∈ restPlaqSet K hK, cubePlaqVal K q W| ^ c
        ≤ 1 * ((restPlaqSet K hK).card : ℝ) ^ c :=
          mul_le_mul h12 hRc (by positivity) zero_le_one
    _ = ((restPlaqSet K hK).card : ℝ) ^ c := one_mul _

theorem integral_unitPlaqs_mul_actionSum_two {K : ℕ} (hK : 1 ≤ K) :
    ∫ W : CubeLink K → SU2,
      cubePlaqVal K (unitPlaq0 K hK) W * cubePlaqVal K (unitPlaq1 K hK) W *
        (cubeActionSum K W) ^ 2
      ∂piHaar (CubeLink K) = 1 / 8 := by
  let P0 (W : CubeLink K → SU2) := cubePlaqVal K (unitPlaq0 K hK) W
  let P1 (W : CubeLink K → SU2) := cubePlaqVal K (unitPlaq1 K hK) W
  let R (W : CubeLink K → SU2) := ∑ q ∈ restPlaqSet K hK, cubePlaqVal K q W
  have hexp : (fun W => P0 W * P1 W * (cubeActionSum K W) ^ 2) =
      fun W => ((((P0 W ^ 3 * P1 W ^ 1 + P0 W ^ 1 * P1 W ^ 3) +
        P0 W ^ 1 * P1 W ^ 1 * R W ^ 2) + 2 * (P0 W ^ 2 * P1 W ^ 2)) +
        2 * (P0 W ^ 2 * P1 W ^ 1 * R W)) + 2 * (P0 W ^ 1 * P1 W ^ 2 * R W) := by
    funext W; rw [cubeActionSum_split_P0_P1 hK W]; dsimp only [P0, P1, R]; ring
  have hi31 : Integrable (fun W => P0 W ^ 3 * P1 W ^ 1) (piHaar (CubeLink K)) := by
    simpa [P0, P1] using integrable_P0_P1_R_pow hK 3 1 0
  have hi13 : Integrable (fun W => P0 W ^ 1 * P1 W ^ 3) (piHaar (CubeLink K)) := by
    simpa [P0, P1] using integrable_P0_P1_R_pow hK 1 3 0
  have hi112 : Integrable (fun W => P0 W ^ 1 * P1 W ^ 1 * R W ^ 2) (piHaar (CubeLink K)) :=
    integrable_P0_P1_R_pow hK 1 1 2
  have hi22 : Integrable (fun W => (2 : ℝ) * (P0 W ^ 2 * P1 W ^ 2)) (piHaar (CubeLink K)) := by
    simpa [P0, P1] using (integrable_P0_P1_R_pow hK 2 2 0).const_mul 2
  have hi211 : Integrable (fun W => (2 : ℝ) * (P0 W ^ 2 * P1 W ^ 1 * R W)) (piHaar (CubeLink K)) := by
    simpa [P0, P1, R] using (integrable_P0_P1_R_pow hK 2 1 1).const_mul 2
  have hi121 : Integrable (fun W => (2 : ℝ) * (P0 W ^ 1 * P1 W ^ 2 * R W)) (piHaar (CubeLink K)) := by
    simpa [P0, P1, R] using (integrable_P0_P1_R_pow hK 1 2 1).const_mul 2
  change ∫ W, P0 W * P1 W * (cubeActionSum K W) ^ 2 ∂piHaar (CubeLink K) = 1 / 8
  rw [hexp,
    integral_add (piHaar_integrable_add (piHaar_integrable_add (piHaar_integrable_add (piHaar_integrable_add hi31 hi13) hi112) hi22) hi211) hi121,
    integral_add (piHaar_integrable_add (piHaar_integrable_add (piHaar_integrable_add hi31 hi13) hi112) hi22) hi211,
    integral_add (piHaar_integrable_add (piHaar_integrable_add hi31 hi13) hi112) hi22,
    integral_add (piHaar_integrable_add hi31 hi13) hi112,
    integral_add hi31 hi13,
    integral_const_mul, integral_const_mul, integral_const_mul]
  rw [integral_P0_pow_P1_pow_eq_zero hK (Or.inl (by decide)),
    integral_P0_pow_P1_pow_eq_zero hK (Or.inl (by decide)),
    integral_P0_pow_P1_pow_R2_eq_zero hK (Or.inl (by decide)),
    integral_cubePlaqVal_sq_mul_sq (unitPlaq0_mem hK) (unitPlaq1_mem hK) (unitPlaq0_ne_unitPlaq1 hK),
    integral_P0_pow_P1_pow_R1_eq_zero hK 2 1,
    integral_P0_pow_P1_pow_R1_eq_zero hK 1 2]
  norm_num

private lemma integral_P0_sq_P1_sq_R2 {K : ℕ} (hK : 1 ≤ K) :
    ∫ W : CubeLink K → SU2,
      cubePlaqVal K (unitPlaq0 K hK) W ^ 2 * cubePlaqVal K (unitPlaq1 K hK) W ^ 2 *
        (∑ q ∈ restPlaqSet K hK, cubePlaqVal K q W) ^ 2
      ∂piHaar (CubeLink K) = (((cubePlaqSet K).card : ℝ) - 2) / 64 := by
  have hexp : (fun W => cubePlaqVal K (unitPlaq0 K hK) W ^ 2 *
        cubePlaqVal K (unitPlaq1 K hK) W ^ 2 *
        (∑ q ∈ restPlaqSet K hK, cubePlaqVal K q W) ^ 2) =
      fun W => ∑ r₁ ∈ restPlaqSet K hK, ∑ r₂ ∈ restPlaqSet K hK,
        cubePlaqVal K (unitPlaq0 K hK) W ^ 2 * cubePlaqVal K (unitPlaq1 K hK) W ^ 2 *
          cubePlaqVal K r₁ W * cubePlaqVal K r₂ W := by
    funext W; exact mul_sum_pow_two _ _ _
  have hint : ∀ r₁ r₂,
      Integrable (fun W => cubePlaqVal K (unitPlaq0 K hK) W ^ 2 *
        cubePlaqVal K (unitPlaq1 K hK) W ^ 2 * cubePlaqVal K r₁ W * cubePlaqVal K r₂ W)
        (piHaar (CubeLink K)) := fun r₁ r₂ =>
    integrable_of_meas_bound
      (((((measurable_cubePlaqVal K _).pow_const 2).mul
        ((measurable_cubePlaqVal K _).pow_const 2)).mul (measurable_cubePlaqVal K r₁)).mul
        (measurable_cubePlaqVal K r₂)) (M := 1) fun W => by
      simp only [abs_mul, abs_pow]
      have h1 := pow_le_one₀ (abs_nonneg _) (abs_cubePlaqVal_le_one K (unitPlaq0 K hK) W) (n := 2)
      have h2 := pow_le_one₀ (abs_nonneg _) (abs_cubePlaqVal_le_one K (unitPlaq1 K hK) W) (n := 2)
      have h12 := mul_le_one_of_le h1 (by positivity) h2
      have h123 := mul_le_one_of_le h12 (abs_nonneg _) (abs_cubePlaqVal_le_one K r₁ W)
      exact mul_le_one_of_le h123 (abs_nonneg _) (abs_cubePlaqVal_le_one K r₂ W)
  rw [hexp, integral_finsetSum _ fun r₁ _ => integrable_finsetSum _ fun r₂ _ => hint r₁ r₂]
  have hinner : ∀ r₁ ∈ restPlaqSet K hK,
      (∫ W, ∑ r₂ ∈ restPlaqSet K hK, cubePlaqVal K (unitPlaq0 K hK) W ^ 2 *
        cubePlaqVal K (unitPlaq1 K hK) W ^ 2 * cubePlaqVal K r₁ W * cubePlaqVal K r₂ W
        ∂piHaar (CubeLink K)) = 1 / 64 := fun r₁ hr₁ => by
    rw [integral_finsetSum _ fun r₂ _ => hint r₁ r₂, ← Finset.add_sum_erase _ _ hr₁]
    rcases restPlaqSet_mem hK hr₁ with ⟨h1, h10, h11⟩
    have hdiag : (∫ W, cubePlaqVal K (unitPlaq0 K hK) W ^ 2 *
          cubePlaqVal K (unitPlaq1 K hK) W ^ 2 * cubePlaqVal K r₁ W * cubePlaqVal K r₁ W
          ∂piHaar (CubeLink K)) = 1 / 64 := by
      have hsq : (fun W => cubePlaqVal K (unitPlaq0 K hK) W ^ 2 *
            cubePlaqVal K (unitPlaq1 K hK) W ^ 2 * cubePlaqVal K r₁ W * cubePlaqVal K r₁ W) =
          fun W => cubePlaqVal K (unitPlaq0 K hK) W ^ 2 *
            cubePlaqVal K (unitPlaq1 K hK) W ^ 2 * cubePlaqVal K r₁ W ^ 2 := by funext W; ring
      rw [hsq]
      exact integral_cubePlaqVal_sq_sq_sq (unitPlaq0_mem hK) (unitPlaq1_mem hK) h1
        (unitPlaq0_ne_unitPlaq1 hK) h10.symm h11.symm
    have hoff : ∑ r₂ ∈ (restPlaqSet K hK).erase r₁,
        ∫ W, cubePlaqVal K (unitPlaq0 K hK) W ^ 2 * cubePlaqVal K (unitPlaq1 K hK) W ^ 2 *
          cubePlaqVal K r₁ W * cubePlaqVal K r₂ W ∂piHaar (CubeLink K) = 0 := by
      refine Finset.sum_eq_zero fun r₂ hr₂ => ?_
      have hne12 : r₂ ≠ r₁ := Finset.ne_of_mem_erase hr₂
      rcases restPlaqSet_mem hK (Finset.mem_of_mem_erase hr₂) with ⟨h2, h20, h21⟩
      let s : Finset (CubeSite K × (Fin 4 × Fin 4)) := {unitPlaq0 K hK, unitPlaq1 K hK, r₁}
      have hs_card : s.card ≤ 3 :=
        (Finset.card_insert_le ..).trans (Nat.add_le_add_right
          ((Finset.card_insert_le ..).trans (by simp)) 1)
      obtain ⟨ez, hez2, hez_avoid⟩ := exists_link_avoiding_finset h2 s
        (fun r hr => by
          simp only [s, Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl | rfl
          · exact ⟨unitPlaq0_mem hK, h20.symm⟩
          · exact ⟨unitPlaq1_mem hK, h21.symm⟩
          · exact ⟨h1, hne12.symm⟩) hs_card
      have hnorm : siteZ4Norm ez.1 ≤ K := siteZ4Norm_le_of_mem_plaqLinksZ4 h2 hez2
      let e : CubeLink K := (z4ToCube K ez.1 hnorm, ez.2)
      have he_eq : (cubeToZ4 K e.1, e.2) = ez := by
        rcases ez with ⟨z, μ⟩; exact Prod.ext (cubeToZ4_z4ToCube K z hnorm) rfl
      refine integral_piHaar_eq_zero_of_negOne_flip e fun W => ?_
      rw [cubePlaqVal_update_negOne (unitPlaq0_mem hK) e W,
        cubePlaqVal_update_negOne (unitPlaq1_mem hK) e W,
        cubePlaqVal_update_negOne h1 e W, cubePlaqVal_update_negOne h2 e W]
      change (if (cubeToZ4 K e.1, e.2) ∈ cubePlaqLinks K (unitPlaq0 K hK) then _ else _) ^ 2 *
        (if (cubeToZ4 K e.1, e.2) ∈ cubePlaqLinks K (unitPlaq1 K hK) then _ else _) ^ 2 *
        (if (cubeToZ4 K e.1, e.2) ∈ cubePlaqLinks K r₁ then _ else _) *
        (if (cubeToZ4 K e.1, e.2) ∈ cubePlaqLinks K r₂ then _ else _) = _
      rw [he_eq]
      simp only [hez_avoid (unitPlaq0 K hK) (by simp [s]), hez_avoid (unitPlaq1 K hK) (by simp [s]),
        hez_avoid r₁ (by simp [s]), hez2, ↓reduceIte]
      ring
    rw [hdiag, hoff, add_zero]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, restPlaqSet_card hK]
  ring

private def unitSidesSet (K : ℕ) (hK : 1 ≤ K) : Finset (CubeSite K × (Fin 4 × Fin 4)) :=
  {unitSide1 K hK, unitSide2 K hK, unitSide3 K hK, unitSide4 K hK}

private lemma unitSides_ne_P0_P1 {K : ℕ} (hK : 1 ≤ K) :
    unitSide1 K hK ≠ unitPlaq0 K hK ∧ unitSide1 K hK ≠ unitPlaq1 K hK ∧
    unitSide2 K hK ≠ unitPlaq0 K hK ∧ unitSide2 K hK ≠ unitPlaq1 K hK ∧
    unitSide3 K hK ≠ unitPlaq0 K hK ∧ unitSide3 K hK ≠ unitPlaq1 K hK ∧
    unitSide4 K hK ≠ unitPlaq0 K hK ∧ unitSide4 K hK ≠ unitPlaq1 K hK := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
    (have h2 := congrArg Prod.snd h; simp [unitSide1, unitSide2, unitSide3, unitSide4,
      unitPlaq0, unitPlaq1, mkCubePlaq] at h2)

private lemma unitSides_pairwise_ne {K : ℕ} (hK : 1 ≤ K) :
    unitSide1 K hK ≠ unitSide2 K hK ∧ unitSide1 K hK ≠ unitSide3 K hK ∧
    unitSide1 K hK ≠ unitSide4 K hK ∧ unitSide2 K hK ≠ unitSide3 K hK ∧
    unitSide2 K hK ≠ unitSide4 K hK ∧ unitSide3 K hK ≠ unitSide4 K hK := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have h2 := congrArg Prod.snd h; simp [unitSide1, unitSide2, mkCubePlaq] at h2
  · intro h; have h1 := congrArg (fun q => cubeToZ4 K q.1) h
    simp [unitSide1, unitSide3, mkCubePlaq, cubeToZ4_z4ToCube] at h1
  · intro h; have h2 := congrArg Prod.snd h; simp [unitSide1, unitSide4, mkCubePlaq] at h2
  · intro h; have h2 := congrArg Prod.snd h; simp [unitSide2, unitSide3, mkCubePlaq] at h2
  · intro h; have h1 := congrArg (fun q => cubeToZ4 K q.1) h
    simp [unitSide2, unitSide4, mkCubePlaq, cubeToZ4_z4ToCube] at h1
  · intro h; have h2 := congrArg Prod.snd h; simp [unitSide3, unitSide4, mkCubePlaq] at h2

private lemma unitSidesSet_subset_rest {K : ℕ} (hK : 1 ≤ K) :
    unitSidesSet K hK ⊆ restPlaqSet K hK := by
  have hne := unitSides_ne_P0_P1 hK
  intro q hq
  simp only [unitSidesSet, Finset.mem_insert, Finset.mem_singleton] at hq
  unfold restPlaqSet
  rcases hq with rfl | rfl | rfl | rfl
  · exact Finset.mem_erase.mpr ⟨hne.2.1, Finset.mem_erase.mpr ⟨hne.1, unitSide1_mem hK⟩⟩
  · exact Finset.mem_erase.mpr ⟨hne.2.2.2.1, Finset.mem_erase.mpr ⟨hne.2.2.1, unitSide2_mem hK⟩⟩
  · exact Finset.mem_erase.mpr ⟨hne.2.2.2.2.2.1, Finset.mem_erase.mpr ⟨hne.2.2.2.2.1, unitSide3_mem hK⟩⟩
  · exact Finset.mem_erase.mpr ⟨hne.2.2.2.2.2.2.2, Finset.mem_erase.mpr ⟨hne.2.2.2.2.2.2.1, unitSide4_mem hK⟩⟩

private lemma integral_P0_P1_four_rest_eq_zero_of_first_not_side {K : ℕ} (hK : 1 ≤ K)
    {q₁ q₂ q₃ q₄ : CubeSite K × (Fin 4 × Fin 4)}
    (h1 : q₁ ∈ restPlaqSet K hK) (h2 : q₂ ∈ restPlaqSet K hK)
    (h3 : q₃ ∈ restPlaqSet K hK) (h4 : q₄ ∈ restPlaqSet K hK)
    (hnot : q₁ ∉ unitSidesSet K hK) :
    ∫ W : CubeLink K → SU2,
      cubePlaqVal K (unitPlaq0 K hK) W * cubePlaqVal K (unitPlaq1 K hK) W *
      cubePlaqVal K q₁ W * cubePlaqVal K q₂ W * cubePlaqVal K q₃ W * cubePlaqVal K q₄ W
      ∂piHaar (CubeLink K) = 0 := by
  rcases restPlaqSet_mem hK h1 with ⟨hq1, h10, h11⟩
  rcases restPlaqSet_mem hK h2 with ⟨hq2, h20, h21⟩
  rcases restPlaqSet_mem hK h3 with ⟨hq3, h30, h31⟩
  rcases restPlaqSet_mem hK h4 with ⟨hq4, h40, h41⟩
  have hdisj01 := cubePlaqLinks_unitPlaq0_disjoint_unitPlaq1 hK
  have hdisj_or : Disjoint (cubePlaqLinks K q₁) (cubePlaqLinks K (unitPlaq0 K hK)) ∨
      Disjoint (cubePlaqLinks K q₁) (cubePlaqLinks K (unitPlaq1 K hK)) := by
    by_contra hboth
    push Not at hboth
    simp only [Finset.not_disjoint_iff] at hboth
    obtain ⟨⟨e₀, he₀q, he₀P⟩, ⟨e₁, he₁q, he₁P⟩⟩ := hboth
    rw [cubePlaqLinks_unitPlaq0_eq hK] at he₀P
    rw [cubePlaqLinks_unitPlaq1_eq hK] at he₁P
    have hside := eq_unitSide_of_inter_plaq0_plaq1 hK hq1 he₀q he₀P he₁q he₁P
    apply hnot
    simp only [unitSidesSet, Finset.mem_insert, Finset.mem_singleton]
    exact hside
  let l := [unitPlaq0 K hK, unitPlaq1 K hK, q₁, q₂, q₃, q₄]
  have hl : ∀ r ∈ l, r ∈ cubePlaqSet K := by
    simp [l, unitPlaq0_mem hK, unitPlaq1_mem hK, hq1, hq2, hq3, hq4]
  let s : Finset (CubeSite K × (Fin 4 × Fin 4)) := {q₂, q₃, q₄}
  have hs_card : s.card ≤ 3 :=
    (Finset.card_insert_le ..).trans (Nat.add_le_add_right
      ((Finset.card_insert_le ..).trans (by simp)) 1)
  rcases hdisj_or with hd0 | hd1
  · obtain ⟨ez, hez0, hez_avoid⟩ := exists_link_avoiding_finset (unitPlaq0_mem hK) s
      (fun r hr => by
        simp only [s, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        · exact ⟨hq2, h20⟩
        · exact ⟨hq3, h30⟩
        · exact ⟨hq4, h40⟩) hs_card
    have hez1 : ez ∉ cubePlaqLinks K (unitPlaq1 K hK) := Finset.disjoint_left.mp hdisj01 hez0
    have hezq1 : ez ∉ cubePlaqLinks K q₁ := Finset.disjoint_right.mp hd0 hez0
    have h := integral_cubePlaqProd_eq_zero_of_odd_link l hl ⟨ez, by
      simp [l, hez0, hez1, hezq1, hez_avoid q₂ (by simp [s]), hez_avoid q₃ (by simp [s]),
        hez_avoid q₄ (by simp [s])]⟩
    simpa [l, mul_assoc] using h
  · obtain ⟨ez, hez1, hez_avoid⟩ := exists_link_avoiding_finset (unitPlaq1_mem hK) s
      (fun r hr => by
        simp only [s, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        · exact ⟨hq2, h21⟩
        · exact ⟨hq3, h31⟩
        · exact ⟨hq4, h41⟩) hs_card
    have hez0 : ez ∉ cubePlaqLinks K (unitPlaq0 K hK) := Finset.disjoint_right.mp hdisj01 hez1
    have hezq1 : ez ∉ cubePlaqLinks K q₁ := Finset.disjoint_right.mp hd1 hez1
    have h := integral_cubePlaqProd_eq_zero_of_odd_link l hl ⟨ez, by
      simp [l, hez0, hez1, hezq1, hez_avoid q₂ (by simp [s]), hez_avoid q₃ (by simp [s]),
        hez_avoid q₄ (by simp [s])]⟩
    simpa [l, mul_assoc] using h

private lemma integral_P0_P1_poly_eq_zero_of_flip {K : ℕ} (hK : 1 ≤ K) (e : CubeLink K)
    (heP0 : (cubeToZ4 K e.1, e.2) ∈ cubePlaqLinks K (unitPlaq0 K hK))
    (F : (CubeLink K → SU2) → ℝ)
    (hF : ∀ W, F (Function.update W e (SU2.negOne * W e)) = F W) :
    ∫ W : CubeLink K → SU2,
      cubePlaqVal K (unitPlaq0 K hK) W * cubePlaqVal K (unitPlaq1 K hK) W * F W
      ∂piHaar (CubeLink K) = 0 := by
  have heP1 : (cubeToZ4 K e.1, e.2) ∉ cubePlaqLinks K (unitPlaq1 K hK) :=
    Finset.disjoint_left.mp (cubePlaqLinks_unitPlaq0_disjoint_unitPlaq1 hK) heP0
  refine integral_piHaar_eq_zero_of_negOne_flip e fun W => ?_
  rw [cubePlaqVal_update_negOne (unitPlaq0_mem hK) e W,
    cubePlaqVal_update_negOne (unitPlaq1_mem hK) e W, hF W]
  change (if (cubeToZ4 K e.1, e.2) ∈ cubePlaqLinks K (unitPlaq0 K hK) then _ else _) *
    (if (cubeToZ4 K e.1, e.2) ∈ cubePlaqLinks K (unitPlaq1 K hK) then _ else _) * F W = _
  simp only [heP0, heP1, ↓reduceIte]
  ring

private lemma integral_P0_P1_R4 {K : ℕ} (hK : 1 ≤ K) :
    ∫ W : CubeLink K → SU2,
      cubePlaqVal K (unitPlaq0 K hK) W * cubePlaqVal K (unitPlaq1 K hK) W *
        (∑ q ∈ restPlaqSet K hK, cubePlaqVal K q W) ^ 4
      ∂piHaar (CubeLink K) = 3 / 128 := by
  have hint : ∀ q₁ q₂ q₃ q₄,
      Integrable (fun W => cubePlaqVal K (unitPlaq0 K hK) W * cubePlaqVal K (unitPlaq1 K hK) W *
        cubePlaqVal K q₁ W * cubePlaqVal K q₂ W * cubePlaqVal K q₃ W * cubePlaqVal K q₄ W)
        (piHaar (CubeLink K)) := fun q₁ q₂ q₃ q₄ =>
    integrable_of_meas_bound
      ((((((measurable_cubePlaqVal K _).mul (measurable_cubePlaqVal K _)).mul
        (measurable_cubePlaqVal K q₁)).mul (measurable_cubePlaqVal K q₂)).mul
        (measurable_cubePlaqVal K q₃)).mul (measurable_cubePlaqVal K q₄)) (M := 1) fun W => by
      simp only [abs_mul]
      have h01 := mul_le_one_of_le (abs_cubePlaqVal_le_one K (unitPlaq0 K hK) W) (abs_nonneg _)
        (abs_cubePlaqVal_le_one K (unitPlaq1 K hK) W)
      have h012 := mul_le_one_of_le h01 (abs_nonneg _) (abs_cubePlaqVal_le_one K q₁ W)
      have h0123 := mul_le_one_of_le h012 (abs_nonneg _) (abs_cubePlaqVal_le_one K q₂ W)
      have h01234 := mul_le_one_of_le h0123 (abs_nonneg _) (abs_cubePlaqVal_le_one K q₃ W)
      exact mul_le_one_of_le h01234 (abs_nonneg _) (abs_cubePlaqVal_le_one K q₄ W)
  have hexp_pow4 : ∀ (T : Finset (CubeSite K × (Fin 4 × Fin 4))),
      (∫ W, cubePlaqVal K (unitPlaq0 K hK) W * cubePlaqVal K (unitPlaq1 K hK) W *
        (∑ q ∈ T, cubePlaqVal K q W) ^ 4 ∂piHaar (CubeLink K)) =
      ∑ q₁ ∈ T, ∑ q₂ ∈ T, ∑ q₃ ∈ T, ∑ q₄ ∈ T,
        ∫ W, cubePlaqVal K (unitPlaq0 K hK) W * cubePlaqVal K (unitPlaq1 K hK) W *
          cubePlaqVal K q₁ W * cubePlaqVal K q₂ W * cubePlaqVal K q₃ W * cubePlaqVal K q₄ W
          ∂piHaar (CubeLink K) := fun T => by
    have hfun : (fun W => cubePlaqVal K (unitPlaq0 K hK) W * cubePlaqVal K (unitPlaq1 K hK) W *
          (∑ q ∈ T, cubePlaqVal K q W) ^ 4) =
        fun W => ∑ q₁ ∈ T, ∑ q₂ ∈ T, ∑ q₃ ∈ T, ∑ q₄ ∈ T,
          cubePlaqVal K (unitPlaq0 K hK) W * cubePlaqVal K (unitPlaq1 K hK) W *
            cubePlaqVal K q₁ W * cubePlaqVal K q₂ W * cubePlaqVal K q₃ W * cubePlaqVal K q₄ W := by
      funext W
      exact mul_sum_pow_four _ _ _
    rw [hfun,
      integral_finsetSum _ fun q₁ _ => integrable_finsetSum _ fun q₂ _ =>
        integrable_finsetSum _ fun q₃ _ => integrable_finsetSum _ fun q₄ _ => hint q₁ q₂ q₃ q₄]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [integral_finsetSum _ fun q₂ _ =>
      integrable_finsetSum _ fun q₃ _ => integrable_finsetSum _ fun q₄ _ => hint q₁ q₂ q₃ q₄]
    refine Finset.sum_congr rfl fun q₂ _ => ?_
    rw [integral_finsetSum _ fun q₃ _ => integrable_finsetSum _ fun q₄ _ => hint q₁ q₂ q₃ q₄]
    refine Finset.sum_congr rfl fun q₃ _ => ?_
    exact integral_finsetSum _ fun q₄ _ => hint q₁ q₂ q₃ q₄
  have hsub := unitSidesSet_subset_rest hK
  have hzero_any : ∀ {q₁ q₂ q₃ q₄}, q₁ ∈ restPlaqSet K hK → q₂ ∈ restPlaqSet K hK →
      q₃ ∈ restPlaqSet K hK → q₄ ∈ restPlaqSet K hK →
      (q₁ ∉ unitSidesSet K hK ∨ q₂ ∉ unitSidesSet K hK ∨
       q₃ ∉ unitSidesSet K hK ∨ q₄ ∉ unitSidesSet K hK) →
      ∫ W, cubePlaqVal K (unitPlaq0 K hK) W * cubePlaqVal K (unitPlaq1 K hK) W *
        cubePlaqVal K q₁ W * cubePlaqVal K q₂ W * cubePlaqVal K q₃ W * cubePlaqVal K q₄ W
        ∂piHaar (CubeLink K) = 0 := by
    intro q₁ q₂ q₃ q₄ h1 h2 h3 h4 hor
    rcases hor with hn1 | hn2 | hn3 | hn4
    · exact integral_P0_P1_four_rest_eq_zero_of_first_not_side hK h1 h2 h3 h4 hn1
    · have hc := integral_P0_P1_four_rest_eq_zero_of_first_not_side hK h2 h1 h3 h4 hn2
      convert hc using 2; funext W; ring
    · have hc := integral_P0_P1_four_rest_eq_zero_of_first_not_side hK h3 h1 h2 h4 hn3
      convert hc using 2; funext W; ring
    · have hc := integral_P0_P1_four_rest_eq_zero_of_first_not_side hK h4 h1 h2 h3 hn4
      convert hc using 2; funext W; ring
  have hreduce : (∫ W, cubePlaqVal K (unitPlaq0 K hK) W * cubePlaqVal K (unitPlaq1 K hK) W *
        (∑ q ∈ restPlaqSet K hK, cubePlaqVal K q W) ^ 4 ∂piHaar (CubeLink K)) =
      ∫ W, cubePlaqVal K (unitPlaq0 K hK) W * cubePlaqVal K (unitPlaq1 K hK) W *
        (∑ q ∈ unitSidesSet K hK, cubePlaqVal K q W) ^ 4 ∂piHaar (CubeLink K) := by
    rw [hexp_pow4 (restPlaqSet K hK), hexp_pow4 (unitSidesSet K hK)]
    rw [← Finset.sum_subset hsub (fun q₁ hq₁ hn1 => Finset.sum_eq_zero fun q₂ hq₂ =>
      Finset.sum_eq_zero fun q₃ hq₃ => Finset.sum_eq_zero fun q₄ hq₄ =>
        hzero_any hq₁ hq₂ hq₃ hq₄ (Or.inl hn1))]
    refine Finset.sum_congr rfl fun q₁ hq₁ => ?_
    rw [← Finset.sum_subset hsub (fun q₂ hq₂ hn2 => Finset.sum_eq_zero fun q₃ hq₃ =>
      Finset.sum_eq_zero fun q₄ hq₄ =>
        hzero_any (hsub hq₁) hq₂ hq₃ hq₄ (Or.inr (Or.inl hn2)))]
    refine Finset.sum_congr rfl fun q₂ hq₂ => ?_
    rw [← Finset.sum_subset hsub (fun q₃ hq₃ hn3 => Finset.sum_eq_zero fun q₄ hq₄ =>
      hzero_any (hsub hq₁) (hsub hq₂) hq₃ hq₄ (Or.inr (Or.inr (Or.inl hn3))))]
    refine Finset.sum_congr rfl fun q₃ hq₃ => ?_
    exact (Finset.sum_subset hsub fun q₄ hq₄ hn4 =>
      hzero_any (hsub hq₁) (hsub hq₂) (hsub hq₃) hq₄ (Or.inr (Or.inr (Or.inr hn4)))).symm
  rw [hreduce]
  let S1 (W : CubeLink K → SU2) := cubePlaqVal K (unitSide1 K hK) W
  let S2 (W : CubeLink K → SU2) := cubePlaqVal K (unitSide2 K hK) W
  let S3 (W : CubeLink K → SU2) := cubePlaqVal K (unitSide3 K hK) W
  let S4 (W : CubeLink K → SU2) := cubePlaqVal K (unitSide4 K hK) W
  have hsum_sides : ∀ W, ∑ q ∈ unitSidesSet K hK, cubePlaqVal K q W =
      S1 W + S2 W + S3 W + S4 W := fun W => by
    have hne := unitSides_pairwise_ne hK
    unfold unitSidesSet
    rw [Finset.sum_insert (by simp [hne.1, hne.2.1, hne.2.2.1]),
      Finset.sum_insert (by simp [hne.2.2.2.1, hne.2.2.2.2.1]),
      Finset.sum_insert (by simp [hne.2.2.2.2.2]),
      Finset.sum_singleton]
    dsimp only [S1, S2, S3, S4]; ring
  simp_rw [hsum_sides]

  let P0 (W : CubeLink K → SU2) := cubePlaqVal K (unitPlaq0 K hK) W
  let P1 (W : CubeLink K → SU2) := cubePlaqVal K (unitPlaq1 K hK) W
  let e1 : CubeLink K := (z4ToCube K (0, 0, 0, 0) (by simp [siteZ4Norm]), 0)
  let e2 : CubeLink K := (z4ToCube K (1, 0, 0, 0) (by simp [siteZ4Norm]; omega), 1)
  let e3 : CubeLink K := (z4ToCube K (0, 1, 0, 0) (by simp [siteZ4Norm]; omega), 0)
  let e4 : CubeLink K := (z4ToCube K (0, 0, 0, 0) (by simp [siteZ4Norm]), 1)
  have he1_P0 : (cubeToZ4 K e1.1, e1.2) ∈ cubePlaqLinks K (unitPlaq0 K hK) := by
    rw [cubePlaqLinks_unitPlaq0_eq hK]; simp [e1, cubeToZ4_z4ToCube, plaqLinksZ4]
  have he2_P0 : (cubeToZ4 K e2.1, e2.2) ∈ cubePlaqLinks K (unitPlaq0 K hK) := by
    rw [cubePlaqLinks_unitPlaq0_eq hK]; simp [e2, cubeToZ4_z4ToCube, plaqLinksZ4, stepSiteZ4]
  have he3_P0 : (cubeToZ4 K e3.1, e3.2) ∈ cubePlaqLinks K (unitPlaq0 K hK) := by
    rw [cubePlaqLinks_unitPlaq0_eq hK]; simp [e3, cubeToZ4_z4ToCube, plaqLinksZ4, stepSiteZ4]
  have he4_P0 : (cubeToZ4 K e4.1, e4.2) ∈ cubePlaqLinks K (unitPlaq0 K hK) := by
    rw [cubePlaqLinks_unitPlaq0_eq hK]; simp [e4, cubeToZ4_z4ToCube, plaqLinksZ4]

  have hnot_e1_S2 : ∀ W, S2 (Function.update W e1 (SU2.negOne * W e1)) = S2 W := fun W => by
    refine cubePlaqVal_update_indep ?_ W _
    simp [e1, unitSide2, mkCubePlaq, cubeToZ4_z4ToCube, plaqLinksZ4, stepSiteZ4]
  have hnot_e1_S3 : ∀ W, S3 (Function.update W e1 (SU2.negOne * W e1)) = S3 W := fun W => by
    refine cubePlaqVal_update_indep ?_ W _
    simp [e1, unitSide3, mkCubePlaq, cubeToZ4_z4ToCube, plaqLinksZ4, stepSiteZ4]
  have hnot_e1_S4 : ∀ W, S4 (Function.update W e1 (SU2.negOne * W e1)) = S4 W := fun W => by
    refine cubePlaqVal_update_indep ?_ W _
    simp [e1, unitSide4, mkCubePlaq, cubeToZ4_z4ToCube, plaqLinksZ4, stepSiteZ4]
  have hnot_e2_S1 : ∀ W, S1 (Function.update W e2 (SU2.negOne * W e2)) = S1 W := fun W => by
    refine cubePlaqVal_update_indep ?_ W _
    simp [e2, unitSide1, mkCubePlaq, cubeToZ4_z4ToCube, plaqLinksZ4, stepSiteZ4]
  have hnot_e2_S3 : ∀ W, S3 (Function.update W e2 (SU2.negOne * W e2)) = S3 W := fun W => by
    refine cubePlaqVal_update_indep ?_ W _
    simp [e2, unitSide3, mkCubePlaq, cubeToZ4_z4ToCube, plaqLinksZ4, stepSiteZ4]
  have hnot_e2_S4 : ∀ W, S4 (Function.update W e2 (SU2.negOne * W e2)) = S4 W := fun W => by
    refine cubePlaqVal_update_indep ?_ W _
    simp [e2, unitSide4, mkCubePlaq, cubeToZ4_z4ToCube, plaqLinksZ4, stepSiteZ4]
  have hnot_e3_S1 : ∀ W, S1 (Function.update W e3 (SU2.negOne * W e3)) = S1 W := fun W => by
    refine cubePlaqVal_update_indep ?_ W _
    simp [e3, unitSide1, mkCubePlaq, cubeToZ4_z4ToCube, plaqLinksZ4, stepSiteZ4]
  have hnot_e3_S2 : ∀ W, S2 (Function.update W e3 (SU2.negOne * W e3)) = S2 W := fun W => by
    refine cubePlaqVal_update_indep ?_ W _
    simp [e3, unitSide2, mkCubePlaq, cubeToZ4_z4ToCube, plaqLinksZ4, stepSiteZ4]
  have hnot_e3_S4 : ∀ W, S4 (Function.update W e3 (SU2.negOne * W e3)) = S4 W := fun W => by
    refine cubePlaqVal_update_indep ?_ W _
    simp [e3, unitSide4, mkCubePlaq, cubeToZ4_z4ToCube, plaqLinksZ4, stepSiteZ4]
  have hnot_e4_S1 : ∀ W, S1 (Function.update W e4 (SU2.negOne * W e4)) = S1 W := fun W => by
    refine cubePlaqVal_update_indep ?_ W _
    simp [e4, unitSide1, mkCubePlaq, cubeToZ4_z4ToCube, plaqLinksZ4, stepSiteZ4]
  have hnot_e4_S2 : ∀ W, S2 (Function.update W e4 (SU2.negOne * W e4)) = S2 W := fun W => by
    refine cubePlaqVal_update_indep ?_ W _
    simp [e4, unitSide2, mkCubePlaq, cubeToZ4_z4ToCube, plaqLinksZ4, stepSiteZ4]
  have hnot_e4_S3 : ∀ W, S3 (Function.update W e4 (SU2.negOne * W e4)) = S3 W := fun W => by
    refine cubePlaqVal_update_indep ?_ W _
    simp [e4, unitSide3, mkCubePlaq, cubeToZ4_z4ToCube, plaqLinksZ4, stepSiteZ4]
  let E1 (W : CubeLink K → SU2) : ℝ :=
    (S2 W + S3 W + S4 W) ^ 4 - (S2 W + S3 W) ^ 4 - (S2 W + S4 W) ^ 4 - (S3 W + S4 W) ^ 4 +
      S2 W ^ 4 + S3 W ^ 4 + S4 W ^ 4
  let E2 (W : CubeLink K → SU2) : ℝ :=
    (S1 W + S3 W + S4 W) ^ 4 - (S1 W + S3 W) ^ 4 - (S1 W + S4 W) ^ 4 + S1 W ^ 4
  let E3 (W : CubeLink K → SU2) : ℝ :=
    (S1 W + S2 W + S4 W) ^ 4 - (S1 W + S2 W) ^ 4
  let E4 (W : CubeLink K → SU2) : ℝ :=
    (S1 W + S2 W + S3 W) ^ 4
  have hpol : (fun W => P0 W * P1 W * (S1 W + S2 W + S3 W + S4 W) ^ 4) =
      fun W => (((24 * (P0 W * P1 W * S1 W * S2 W * S3 W * S4 W) +
        P0 W * P1 W * E1 W) + P0 W * P1 W * E2 W) + P0 W * P1 W * E3 W) +
        P0 W * P1 W * E4 W := by
    funext W; dsimp only [E1, E2, E3, E4]; ring
  have hm_P0 : Measurable P0 := measurable_cubePlaqVal K _
  have hm_P1 : Measurable P1 := measurable_cubePlaqVal K _
  have hm_S1 : Measurable S1 := measurable_cubePlaqVal K _
  have hm_S2 : Measurable S2 := measurable_cubePlaqVal K _
  have hm_S3 : Measurable S3 := measurable_cubePlaqVal K _
  have hm_S4 : Measurable S4 := measurable_cubePlaqVal K _
  have hi_main : Integrable (fun W => (24 : ℝ) * (P0 W * P1 W * S1 W * S2 W * S3 W * S4 W))
      (piHaar (CubeLink K)) := (hint _ _ _ _).const_mul 24
  have hbd_sum3 : ∀ (f g h : (CubeLink K → SU2) → ℝ),
      (∀ W, |f W| ≤ 1) → (∀ W, |g W| ≤ 1) → (∀ W, |h W| ≤ 1) →
      ∀ W, |(f W + g W + h W) ^ 4| ≤ 81 := fun f g h hf hg hh W => by
    rw [abs_pow]
    have hs : |f W + g W + h W| ≤ 3 := by
      calc |f W + g W + h W| ≤ |f W + g W| + |h W| := abs_add_le _ _
        _ ≤ |f W| + |g W| + |h W| := by linarith [abs_add_le (f W) (g W)]
        _ ≤ 1 + 1 + 1 := by linarith [hf W, hg W, hh W]
        _ = 3 := by norm_num
    calc |f W + g W + h W| ^ 4 ≤ (3 : ℝ) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hs 4
      _ = 81 := by norm_num
  have hbd_sum2 : ∀ (f g : (CubeLink K → SU2) → ℝ),
      (∀ W, |f W| ≤ 1) → (∀ W, |g W| ≤ 1) →
      ∀ W, |(f W + g W) ^ 4| ≤ 16 := fun f g hf hg W => by
    rw [abs_pow]
    have hs : |f W + g W| ≤ 2 := by
      calc |f W + g W| ≤ |f W| + |g W| := abs_add_le _ _
        _ ≤ 1 + 1 := by linarith [hf W, hg W]
        _ = 2 := by norm_num
    calc |f W + g W| ^ 4 ≤ (2 : ℝ) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hs 4
      _ = 16 := by norm_num
  have hbd_p4 : ∀ (f : (CubeLink K → SU2) → ℝ), (∀ W, |f W| ≤ 1) → ∀ W, |f W ^ 4| ≤ 1 :=
    fun f hf W => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hf W)
  have hbd_P01 : ∀ W, |P0 W * P1 W| ≤ 1 := fun W => by
    rw [abs_mul]
    exact mul_le_one_of_le (abs_cubePlaqVal_le_one K (unitPlaq0 K hK) W) (abs_nonneg _)
      (abs_cubePlaqVal_le_one K (unitPlaq1 K hK) W)
  have hi_E1 : Integrable (fun W => P0 W * P1 W * E1 W) (piHaar (CubeLink K)) := by
    refine integrable_of_meas_bound ((hm_P0.mul hm_P1).mul ?_) (M := 132) fun W => ?_
    · exact (((((((hm_S2.add hm_S3).add hm_S4).pow_const 4).sub
        ((hm_S2.add hm_S3).pow_const 4)).sub ((hm_S2.add hm_S4).pow_const 4)).sub
        ((hm_S3.add hm_S4).pow_const 4)).add (hm_S2.pow_const 4)).add
        (hm_S3.pow_const 4) |>.add (hm_S4.pow_const 4)
    · rw [abs_mul]
      have hE : |E1 W| ≤ 132 := by
        dsimp only [E1]
        have a1 := hbd_sum3 S2 S3 S4 (abs_cubePlaqVal_le_one K _) (abs_cubePlaqVal_le_one K _)
          (abs_cubePlaqVal_le_one K _) W
        have a2 := hbd_sum2 S2 S3 (abs_cubePlaqVal_le_one K _) (abs_cubePlaqVal_le_one K _) W
        have a3 := hbd_sum2 S2 S4 (abs_cubePlaqVal_le_one K _) (abs_cubePlaqVal_le_one K _) W
        have a4 := hbd_sum2 S3 S4 (abs_cubePlaqVal_le_one K _) (abs_cubePlaqVal_le_one K _) W
        have a5 := hbd_p4 S2 (abs_cubePlaqVal_le_one K _) W
        have a6 := hbd_p4 S3 (abs_cubePlaqVal_le_one K _) W
        have a7 := hbd_p4 S4 (abs_cubePlaqVal_le_one K _) W
        have t1 := abs_add_le
          ((S2 W + S3 W + S4 W) ^ 4 - (S2 W + S3 W) ^ 4 - (S2 W + S4 W) ^ 4 - (S3 W + S4 W) ^ 4 +
            S2 W ^ 4 + S3 W ^ 4) (S4 W ^ 4)
        have t2 := abs_add_le
          ((S2 W + S3 W + S4 W) ^ 4 - (S2 W + S3 W) ^ 4 - (S2 W + S4 W) ^ 4 - (S3 W + S4 W) ^ 4 +
            S2 W ^ 4) (S3 W ^ 4)
        have t3 := abs_add_le
          ((S2 W + S3 W + S4 W) ^ 4 - (S2 W + S3 W) ^ 4 - (S2 W + S4 W) ^ 4 - (S3 W + S4 W) ^ 4)
          (S2 W ^ 4)
        have t4 := abs_sub
          ((S2 W + S3 W + S4 W) ^ 4 - (S2 W + S3 W) ^ 4 - (S2 W + S4 W) ^ 4) ((S3 W + S4 W) ^ 4)
        have t5 := abs_sub
          ((S2 W + S3 W + S4 W) ^ 4 - (S2 W + S3 W) ^ 4) ((S2 W + S4 W) ^ 4)
        have t6 := abs_sub ((S2 W + S3 W + S4 W) ^ 4) ((S2 W + S3 W) ^ 4)
        linarith
      calc |P0 W * P1 W| * |E1 W| ≤ 1 * 132 := mul_le_mul (hbd_P01 W) hE (abs_nonneg _) zero_le_one
        _ = 132 := one_mul _
  have hi_E2 : Integrable (fun W => P0 W * P1 W * E2 W) (piHaar (CubeLink K)) := by
    refine integrable_of_meas_bound ((hm_P0.mul hm_P1).mul ?_) (M := 114) fun W => ?_
    · exact (((((hm_S1.add hm_S3).add hm_S4).pow_const 4).sub
        ((hm_S1.add hm_S3).pow_const 4)).sub ((hm_S1.add hm_S4).pow_const 4)).add
        (hm_S1.pow_const 4)
    · rw [abs_mul]
      have hE : |E2 W| ≤ 114 := by
        dsimp only [E2]
        have a1 := hbd_sum3 S1 S3 S4 (abs_cubePlaqVal_le_one K _) (abs_cubePlaqVal_le_one K _)
          (abs_cubePlaqVal_le_one K _) W
        have a2 := hbd_sum2 S1 S3 (abs_cubePlaqVal_le_one K _) (abs_cubePlaqVal_le_one K _) W
        have a3 := hbd_sum2 S1 S4 (abs_cubePlaqVal_le_one K _) (abs_cubePlaqVal_le_one K _) W
        have a4 := hbd_p4 S1 (abs_cubePlaqVal_le_one K _) W
        have t1 := abs_add_le
          ((S1 W + S3 W + S4 W) ^ 4 - (S1 W + S3 W) ^ 4 - (S1 W + S4 W) ^ 4) (S1 W ^ 4)
        have t2 := abs_sub ((S1 W + S3 W + S4 W) ^ 4 - (S1 W + S3 W) ^ 4) ((S1 W + S4 W) ^ 4)
        have t3 := abs_sub ((S1 W + S3 W + S4 W) ^ 4) ((S1 W + S3 W) ^ 4)
        linarith
      calc |P0 W * P1 W| * |E2 W| ≤ 1 * 114 := mul_le_mul (hbd_P01 W) hE (abs_nonneg _) zero_le_one
        _ = 114 := one_mul _
  have hi_E3 : Integrable (fun W => P0 W * P1 W * E3 W) (piHaar (CubeLink K)) := by
    refine integrable_of_meas_bound ((hm_P0.mul hm_P1).mul ?_) (M := 97) fun W => ?_
    · exact (((hm_S1.add hm_S2).add hm_S4).pow_const 4).sub ((hm_S1.add hm_S2).pow_const 4)
    · rw [abs_mul]
      have hE : |E3 W| ≤ 97 := by
        dsimp only [E3]
        have a1 := hbd_sum3 S1 S2 S4 (abs_cubePlaqVal_le_one K _) (abs_cubePlaqVal_le_one K _)
          (abs_cubePlaqVal_le_one K _) W
        have a2 := hbd_sum2 S1 S2 (abs_cubePlaqVal_le_one K _) (abs_cubePlaqVal_le_one K _) W
        have t1 := abs_sub ((S1 W + S2 W + S4 W) ^ 4) ((S1 W + S2 W) ^ 4)
        linarith
      calc |P0 W * P1 W| * |E3 W| ≤ 1 * 97 := mul_le_mul (hbd_P01 W) hE (abs_nonneg _) zero_le_one
        _ = 97 := one_mul _
  have hi_E4 : Integrable (fun W => P0 W * P1 W * E4 W) (piHaar (CubeLink K)) := by
    refine integrable_of_meas_bound ((hm_P0.mul hm_P1).mul (((hm_S1.add hm_S2).add hm_S3).pow_const 4))
      (M := 81) fun W => ?_
    rw [abs_mul]
    have hE := hbd_sum3 S1 S2 S3 (abs_cubePlaqVal_le_one K _) (abs_cubePlaqVal_le_one K _)
      (abs_cubePlaqVal_le_one K _) W
    calc |P0 W * P1 W| * |E4 W| ≤ 1 * 81 := mul_le_mul (hbd_P01 W) hE (abs_nonneg _) zero_le_one
      _ = 81 := one_mul _
  change ∫ W, P0 W * P1 W * (S1 W + S2 W + S3 W + S4 W) ^ 4 ∂piHaar (CubeLink K) = 3 / 128
  rw [hpol,
    integral_add (piHaar_integrable_add (piHaar_integrable_add (piHaar_integrable_add hi_main hi_E1) hi_E2) hi_E3) hi_E4,
    integral_add (piHaar_integrable_add (piHaar_integrable_add hi_main hi_E1) hi_E2) hi_E3,
    integral_add (piHaar_integrable_add hi_main hi_E1) hi_E2,
    integral_add hi_main hi_E1,
    integral_const_mul]
  have hz1 : ∫ W, P0 W * P1 W * E1 W ∂piHaar (CubeLink K) = 0 :=
    integral_P0_P1_poly_eq_zero_of_flip hK e1 he1_P0 E1 fun W => by
      dsimp only [E1]; rw [hnot_e1_S2 W, hnot_e1_S3 W, hnot_e1_S4 W]
  have hz2 : ∫ W, P0 W * P1 W * E2 W ∂piHaar (CubeLink K) = 0 :=
    integral_P0_P1_poly_eq_zero_of_flip hK e2 he2_P0 E2 fun W => by
      dsimp only [E2]; rw [hnot_e2_S1 W, hnot_e2_S3 W, hnot_e2_S4 W]
  have hz3 : ∫ W, P0 W * P1 W * E3 W ∂piHaar (CubeLink K) = 0 :=
    integral_P0_P1_poly_eq_zero_of_flip hK e3 he3_P0 E3 fun W => by
      dsimp only [E3]; rw [hnot_e3_S1 W, hnot_e3_S2 W, hnot_e3_S4 W]
  have hz4 : ∫ W, P0 W * P1 W * E4 W ∂piHaar (CubeLink K) = 0 :=
    integral_P0_P1_poly_eq_zero_of_flip hK e4 he4_P0 E4 fun W => by
      dsimp only [E4]; rw [hnot_e4_S1 W, hnot_e4_S2 W, hnot_e4_S3 W]
  rw [hz1, hz2, hz3, hz4, integral_unitCube_six_plaqs hK]
  norm_num

theorem integral_unitPlaqs_mul_actionSum_four {K : ℕ} (hK : 1 ≤ K) :
    ∫ W : CubeLink K → SU2,
      cubePlaqVal K (unitPlaq0 K hK) W * cubePlaqVal K (unitPlaq1 K hK) W *
        (cubeActionSum K W) ^ 4
      ∂piHaar (CubeLink K) =
      1 / 4 + 3 * (((cubePlaqSet K).card : ℝ) - 2) / 16 + 3 / 128 := by
  let P0 (W : CubeLink K → SU2) := cubePlaqVal K (unitPlaq0 K hK) W
  let P1 (W : CubeLink K → SU2) := cubePlaqVal K (unitPlaq1 K hK) W
  let R (W : CubeLink K → SU2) := ∑ q ∈ restPlaqSet K hK, cubePlaqVal K q W

  let T : Fin 15 → (CubeLink K → SU2) → ℝ
    | 0, W => 4 * (P0 W ^ 4 * P1 W ^ 2)
    | 1, W => 4 * (P0 W ^ 2 * P1 W ^ 4)
    | 2, W => 12 * (P0 W ^ 2 * P1 W ^ 2 * R W ^ 2)
    | 3, W => P0 W * P1 W * R W ^ 4
    | 4, W => P0 W ^ 5 * P1 W ^ 1
    | 5, W => P0 W ^ 1 * P1 W ^ 5
    | 6, W => 6 * (P0 W ^ 3 * P1 W ^ 3)
    | 7, W => 4 * (P0 W ^ 4 * P1 W ^ 1 * R W)
    | 8, W => 4 * (P0 W ^ 1 * P1 W ^ 4 * R W)
    | 9, W => 12 * (P0 W ^ 3 * P1 W ^ 2 * R W)
    | 10, W => 12 * (P0 W ^ 2 * P1 W ^ 3 * R W)
    | 11, W => 6 * (P0 W ^ 3 * P1 W ^ 1 * R W ^ 2)
    | 12, W => 6 * (P0 W ^ 1 * P1 W ^ 3 * R W ^ 2)
    | 13, W => 4 * (P0 W ^ 2 * P1 W ^ 1 * R W ^ 3)
    | 14, W => 4 * (P0 W ^ 1 * P1 W ^ 2 * R W ^ 3)
  have hsum15 : ∀ g : Fin 15 → ℝ,
      ∑ k : Fin 15, g k =
        g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 +
        g 8 + g 9 + g 10 + g 11 + g 12 + g 13 + g 14 := fun g => by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, add_zero]
    change g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 + (g 7 +
      (g 8 + (g 9 + (g 10 + (g 11 + (g 12 + (g 13 + g 14))))))))))))) = _
    ring
  have hexp : (fun W => P0 W * P1 W * (cubeActionSum K W) ^ 4) =
      fun W => ∑ k : Fin 15, T k W := by
    funext W
    rw [cubeActionSum_split_P0_P1 hK W, hsum15]
    dsimp only [T, P0, P1, R]
    ring
  have hTint : ∀ k : Fin 15, Integrable (T k) (piHaar (CubeLink K)) := fun k => by
    fin_cases k
    · simpa [T, P0, P1] using (integrable_P0_P1_R_pow hK 4 2 0).const_mul 4
    · simpa [T, P0, P1] using (integrable_P0_P1_R_pow hK 2 4 0).const_mul 4
    · exact (integrable_P0_P1_R_pow hK 2 2 2).const_mul 12
    · simpa [T, P0, P1, R] using integrable_P0_P1_R_pow hK 1 1 4
    · simpa [T, P0, P1] using integrable_P0_P1_R_pow hK 5 1 0
    · simpa [T, P0, P1] using integrable_P0_P1_R_pow hK 1 5 0
    · simpa [T, P0, P1] using (integrable_P0_P1_R_pow hK 3 3 0).const_mul 6
    · simpa [T, P0, P1, R] using (integrable_P0_P1_R_pow hK 4 1 1).const_mul 4
    · simpa [T, P0, P1, R] using (integrable_P0_P1_R_pow hK 1 4 1).const_mul 4
    · simpa [T, P0, P1, R] using (integrable_P0_P1_R_pow hK 3 2 1).const_mul 12
    · simpa [T, P0, P1, R] using (integrable_P0_P1_R_pow hK 2 3 1).const_mul 12
    · exact (integrable_P0_P1_R_pow hK 3 1 2).const_mul 6
    · exact (integrable_P0_P1_R_pow hK 1 3 2).const_mul 6
    · exact (integrable_P0_P1_R_pow hK 2 1 3).const_mul 4
    · exact (integrable_P0_P1_R_pow hK 1 2 3).const_mul 4
  change ∫ W, P0 W * P1 W * (cubeActionSum K W) ^ 4 ∂piHaar (CubeLink K) = _
  rw [hexp, integral_finsetSum _ fun k _ => hTint k, hsum15]
  dsimp only [T]
  rw [integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul]
  have hP04P12 : ∫ W, P0 W ^ 4 * P1 W ^ 2 ∂piHaar (CubeLink K) = 1 / 32 :=
    integral_cubePlaqVal_pow_four_mul_sq (unitPlaq0_mem hK) (unitPlaq1_mem hK)
      (unitPlaq0_ne_unitPlaq1 hK)
  have hP02P14 : ∫ W, P0 W ^ 2 * P1 W ^ 4 ∂piHaar (CubeLink K) = 1 / 32 := by
    have hsw : (fun W => P0 W ^ 2 * P1 W ^ 4) = fun W => P1 W ^ 4 * P0 W ^ 2 := by funext W; ring
    rw [hsw]
    exact integral_cubePlaqVal_pow_four_mul_sq (unitPlaq1_mem hK) (unitPlaq0_mem hK)
      (unitPlaq0_ne_unitPlaq1 hK).symm
  rw [hP04P12, hP02P14, integral_P0_sq_P1_sq_R2 hK, integral_P0_P1_R4 hK,
    integral_P0_pow_P1_pow_eq_zero hK (Or.inl (by decide)),
    integral_P0_pow_P1_pow_eq_zero hK (Or.inl (by decide)),
    integral_P0_pow_P1_pow_eq_zero hK (Or.inl (by decide)),
    integral_P0_pow_P1_pow_R1_eq_zero hK 4 1,
    integral_P0_pow_P1_pow_R1_eq_zero hK 1 4,
    integral_P0_pow_P1_pow_R1_eq_zero hK 3 2,
    integral_P0_pow_P1_pow_R1_eq_zero hK 2 3,
    integral_P0_pow_P1_pow_R2_eq_zero hK (Or.inl (by decide)),
    integral_P0_pow_P1_pow_R2_eq_zero hK (Or.inl (by decide)),
    integral_P0_pow_P1_pow_R3_eq_zero hK (Or.inr (by decide)),
    integral_P0_pow_P1_pow_R3_eq_zero hK (Or.inl (by decide))]
  ring

def cubeErrConst (K : ℕ) : ℝ :=
  7 * ((cubePlaqSet K).card : ℝ) ^ 5

lemma two_le_cubePlaqSet_card {K : ℕ} (hK : 1 ≤ K) :
    (2 : ℝ) ≤ ((cubePlaqSet K).card : ℝ) := by
  have hsub : ({unitPlaq0 K hK, unitPlaq1 K hK} : Finset _) ⊆ cubePlaqSet K := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact unitPlaq0_mem hK
    · exact unitPlaq1_mem hK
  have hc := Finset.card_le_card hsub
  rw [Finset.card_pair (unitPlaq0_ne_unitPlaq1 hK)] at hc
  exact_mod_cast hc

private lemma cov_taylor_algebra_lower {N β Z M0 M1 Num : ℝ}
    (hN2 : 2 ≤ N) (hβ_pos : 0 < β) (hβ_small : β * N ≤ 1 / 12)
    (hβ_err : 7 * N ^ 5 * β ≤ 1 / 4096) (hZ_pos : 0 < Z) (hZ_upper : Z ≤ 11 / 10)
    (hrZ : |Z - (1 + (N / 8) * β ^ 2)| ≤ N ^ 4 * β ^ 4)
    (hrM0 : |M0 - ((1 / 4) * β + ((3 * N - 1) / 96) * β ^ 3)| ≤ N ^ 4 * β ^ 4)
    (hrM1 : |M1 - ((1 / 4) * β + ((3 * N - 1) / 96) * β ^ 3)| ≤ N ^ 4 * β ^ 4)
    (hrN : |Num - ((1 / 16) * β ^ 2 + ((24 * N - 13) / 3072) * β ^ 4)| ≤ N ^ 5 * β ^ 5) :
    (1 / 2048 : ℝ) * β ^ 4 ≤ (Z * Num - M0 * M1) / Z ^ 2 := by
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hβN1 : β * N ≤ 1 := by linarith
  have hβ1 : β ≤ 1 := by
    have : β * 1 ≤ β * N := mul_le_mul_of_nonneg_left hN1 hβ_pos.le
    linarith
  have hβNβ : (β * N) * β ≤ 1 := by
    calc (β * N) * β ≤ 1 * 1 := mul_le_mul hβN1 hβ1 hβ_pos.le zero_le_one
      _ = 1 := one_mul _
  set pZ : ℝ := 1 + (N / 8) * β ^ 2
  set pM : ℝ := (1 / 4) * β + ((3 * N - 1) / 96) * β ^ 3
  set pN : ℝ := (1 / 16) * β ^ 2 + ((24 * N - 13) / 3072) * β ^ 4
  set rZ : ℝ := Z - pZ
  set rM0 : ℝ := M0 - pM
  set rM1 : ℝ := M1 - pM
  set rN : ℝ := Num - pN
  have hpoly_exact : pZ * pN - pM ^ 2 = (1 / 1024 : ℝ) * β ^ 4 + ((9 * N - 8) / 73728) * β ^ 6 := by
    dsimp only [pZ, pM, pN]; ring
  have hpoly_ge : (1 / 1024 : ℝ) * β ^ 4 ≤ pZ * pN - pM ^ 2 := by
    rw [hpoly_exact]
    have h6 : 0 ≤ ((9 * N - 8) / 73728) * β ^ 6 := by
      have h9 : 0 ≤ 9 * N - 8 := by linarith
      positivity
    linarith
  have hpZ_bd : |pZ| ≤ 2 := by
    have hnn : 0 ≤ pZ := by dsimp only [pZ]; positivity
    rw [abs_of_nonneg hnn]
    have h1 : N * β ^ 2 ≤ 1 := by
      calc N * β ^ 2 = (β * N) * β := by ring
        _ ≤ 1 := hβNβ
    dsimp only [pZ]; linarith
  have hpN_bd : |pN| ≤ β ^ 2 := by
    have hnn : 0 ≤ pN := by
      dsimp only [pN]
      have h24 : 0 ≤ 24 * N - 13 := by linarith
      positivity
    rw [abs_of_nonneg hnn]
    have h1 : N * β ^ 4 ≤ β ^ 2 := by
      calc N * β ^ 4 = ((β * N) * β) * β ^ 2 := by ring
        _ ≤ 1 * β ^ 2 := mul_le_mul_of_nonneg_right hβNβ (sq_nonneg β)
        _ = β ^ 2 := one_mul _
    have hsplit : pN = (1 / 16 : ℝ) * β ^ 2 + (24 / 3072) * (N * β ^ 4) - (13 / 3072) * β ^ 4 := by
      dsimp only [pN]; ring
    rw [hsplit]
    linarith only [h1, sq_nonneg β, pow_nonneg hβ_pos.le 4]
  have hpM_bd : |pM| ≤ β := by
    have hnn : 0 ≤ pM := by
      dsimp only [pM]
      have h3 : 0 ≤ 3 * N - 1 := by linarith
      positivity
    rw [abs_of_nonneg hnn]
    have h1 : N * β ^ 3 ≤ β := by
      calc N * β ^ 3 = ((β * N) * β) * β := by ring
        _ ≤ 1 * β := mul_le_mul_of_nonneg_right hβNβ hβ_pos.le
        _ = β := one_mul _
    have hsplit : pM = (1 / 4 : ℝ) * β + (3 / 96) * (N * β ^ 3) - (1 / 96) * β ^ 3 := by
      dsimp only [pM]; ring
    rw [hsplit]
    linarith only [h1, hβ_pos, pow_nonneg hβ_pos.le 3]
  have hN4_le_N5 : N ^ 4 ≤ N ^ 5 := by
    calc N ^ 4 = N ^ 4 * 1 := (mul_one _).symm
      _ ≤ N ^ 4 * N := mul_le_mul_of_nonneg_left hN1 (by positivity)
      _ = N ^ 5 := by ring
  have hβ6_le_β5 : β ^ 6 ≤ β ^ 5 := by
    calc β ^ 6 = β ^ 5 * β := by ring
      _ ≤ β ^ 5 * 1 := mul_le_mul_of_nonneg_left hβ1 (by positivity)
      _ = β ^ 5 := mul_one _
  have ht1 : |pZ * rN| ≤ 2 * (N ^ 5 * β ^ 5) := by
    rw [abs_mul]; exact mul_le_mul hpZ_bd hrN (abs_nonneg _) (by norm_num)
  have ht2 : |rZ * pN| ≤ N ^ 5 * β ^ 5 := by
    rw [abs_mul]
    calc |rZ| * |pN| ≤ (N ^ 4 * β ^ 4) * β ^ 2 := mul_le_mul hrZ hpN_bd (abs_nonneg _) (by positivity)
      _ = N ^ 4 * β ^ 6 := by ring
      _ ≤ N ^ 5 * β ^ 5 := mul_le_mul hN4_le_N5 hβ6_le_β5 (by positivity) (by positivity)
  have ht3 : |rZ * rN| ≤ N ^ 5 * β ^ 5 := by
    rw [abs_mul]
    have h4 : (β * N) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) hβN1
    calc |rZ| * |rN| ≤ (N ^ 4 * β ^ 4) * (N ^ 5 * β ^ 5) :=
          mul_le_mul hrZ hrN (abs_nonneg _) (by positivity)
      _ = (β * N) ^ 4 * (N ^ 5 * β ^ 5) := by ring
      _ ≤ 1 * (N ^ 5 * β ^ 5) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = N ^ 5 * β ^ 5 := one_mul _
  have ht4 : |pM * rM1| ≤ N ^ 5 * β ^ 5 := by
    rw [abs_mul]
    calc |pM| * |rM1| ≤ β * (N ^ 4 * β ^ 4) := mul_le_mul hpM_bd hrM1 (abs_nonneg _) hβ_pos.le
      _ = N ^ 4 * β ^ 5 := by ring
      _ ≤ N ^ 5 * β ^ 5 := mul_le_mul_of_nonneg_right hN4_le_N5 (by positivity)
  have ht5 : |pM * rM0| ≤ N ^ 5 * β ^ 5 := by
    rw [abs_mul]
    calc |pM| * |rM0| ≤ β * (N ^ 4 * β ^ 4) := mul_le_mul hpM_bd hrM0 (abs_nonneg _) hβ_pos.le
      _ = N ^ 4 * β ^ 5 := by ring
      _ ≤ N ^ 5 * β ^ 5 := mul_le_mul_of_nonneg_right hN4_le_N5 (by positivity)
  have ht6 : |rM0 * rM1| ≤ N ^ 5 * β ^ 5 := by
    rw [abs_mul]
    have h3 : (β * N) ^ 3 ≤ 1 := pow_le_one₀ (by positivity) hβN1
    calc |rM0| * |rM1| ≤ (N ^ 4 * β ^ 4) * (N ^ 4 * β ^ 4) :=
          mul_le_mul hrM0 hrM1 (abs_nonneg _) (by positivity)
      _ = (β * N) ^ 3 * (N ^ 5 * β ^ 5) := by ring
      _ ≤ 1 * (N ^ 5 * β ^ 5) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = N ^ 5 * β ^ 5 := one_mul _
  have hdecomp : Z * Num - M0 * M1 =
      (pZ * pN - pM ^ 2) + pZ * rN + rZ * pN + rZ * rN - pM * rM1 - pM * rM0 - rM0 * rM1 := by
    dsimp only [rZ, rM0, rM1, rN]; ring
  have hnum_low : (3 / 4096 : ℝ) * β ^ 4 ≤ Z * Num - M0 * M1 := by
    have herr : 7 * N ^ 5 * β ^ 5 ≤ (1 / 4096 : ℝ) * β ^ 4 := by
      calc 7 * N ^ 5 * β ^ 5 = (7 * N ^ 5 * β) * β ^ 4 := by ring
        _ ≤ (1 / 4096 : ℝ) * β ^ 4 := mul_le_mul_of_nonneg_right hβ_err (by positivity)
    have h1 := neg_abs_le (pZ * rN)
    have h2 := neg_abs_le (rZ * pN)
    have h3 := neg_abs_le (rZ * rN)
    have h4 := le_abs_self (pM * rM1)
    have h5 := le_abs_self (pM * rM0)
    have h6 := le_abs_self (rM0 * rM1)
    linarith only [hdecomp, hpoly_ge, herr, ht1, ht2, ht3, ht4, ht5, ht6, h1, h2, h3, h4, h5, h6]
  have hZ2_pos : 0 < Z ^ 2 := sq_pos_of_pos hZ_pos
  have hZ2_le : Z ^ 2 ≤ 4 / 3 := by
    calc Z ^ 2 = Z * Z := sq Z
      _ ≤ (11 / 10 : ℝ) * (11 / 10) := mul_le_mul hZ_upper hZ_upper hZ_pos.le (by norm_num)
      _ ≤ 4 / 3 := by norm_num
  rw [le_div_iff₀ hZ2_pos]
  calc (1 / 2048 : ℝ) * β ^ 4 * Z ^ 2
      ≤ (1 / 2048 : ℝ) * β ^ 4 * (4 / 3) :=
        mul_le_mul_of_nonneg_left hZ2_le (by positivity)
    _ ≤ (3 / 4096 : ℝ) * β ^ 4 := by
        have hβ4 : 0 ≤ β ^ 4 := pow_nonneg hβ_pos.le 4
        linarith only [hβ4]
    _ ≤ Z * Num - M0 * M1 := hnum_low

theorem wilsonCube_one_step_cov_lower (K : ℕ) (hK : 1 ≤ K) {β : ℝ}
    (hβ_pos : 0 < β)
    (hβ_small : β * ((cubePlaqSet K).card : ℝ) ≤ 1 / 12)
    (hβ_err : cubeErrConst K * β ≤ 1 / 4096) :
    (1 / 2048 : ℝ) * β ^ 4 ≤
      wilsonCubeExpect K β (fun U => spatialPlaqObs U * spatialPlaqObsShift1 U) -
        wilsonCubeExpect K β spatialPlaqObs * wilsonCubeExpect K β spatialPlaqObsShift1 := by
  set N : ℝ := ((cubePlaqSet K).card : ℝ)
  have hN2 : (2 : ℝ) ≤ N := two_le_cubePlaqSet_card hK
  have hβN1 : β * N ≤ 1 := by linarith
  let A (W : CubeLink K → SU2) : ℝ := cubeActionSum K W
  let P0 (W : CubeLink K → SU2) : ℝ := cubePlaqVal K (unitPlaq0 K hK) W
  let P1 (W : CubeLink K → SU2) : ℝ := cubePlaqVal K (unitPlaq1 K hK) W
  let Z : ℝ := ∫ W, Real.exp (β * A W) ∂piHaar (CubeLink K)
  let M0 : ℝ := ∫ W, P0 W * Real.exp (β * A W) ∂piHaar (CubeLink K)
  let M1 : ℝ := ∫ W, P1 W * Real.exp (β * A W) ∂piHaar (CubeLink K)
  let Num : ℝ := ∫ W, P0 W * P1 W * Real.exp (β * A W) ∂piHaar (CubeLink K)

  have hact_eq : wilsonCubeAction K β = fun W => β * A W := funext (wilsonCubeAction_eq_mul_sum K β)
  have hZ_eq : gibbsPartition (wilsonCubeAction K β) = Z := by
    unfold gibbsPartition gibbsWeight; rw [hact_eq]
  have hZ_pos : 0 < Z := by
    rw [← hZ_eq]
    exact gibbsPartition_pos (measurable_wilsonCubeAction K β) (bounded_wilsonCubeAction K β)
  have hE0 : wilsonCubeExpect K β spatialPlaqObs = Z⁻¹ * M0 := by
    unfold wilsonCubeExpect gibbsExpect gibbsWeight
    rw [hZ_eq, hact_eq]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    dsimp only [P0]; rw [cubePlaqVal_unitPlaq0 hK W]
  have hE1 : wilsonCubeExpect K β spatialPlaqObsShift1 = Z⁻¹ * M1 := by
    unfold wilsonCubeExpect gibbsExpect gibbsWeight
    rw [hZ_eq, hact_eq]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    dsimp only [P1]; rw [cubePlaqVal_unitPlaq1 hK W]
  have hE01 : wilsonCubeExpect K β (fun U => spatialPlaqObs U * spatialPlaqObsShift1 U) =
      Z⁻¹ * Num := by
    unfold wilsonCubeExpect gibbsExpect gibbsWeight
    rw [hZ_eq, hact_eq]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    dsimp only [P0, P1]; rw [cubePlaqVal_unitPlaq0 hK W, cubePlaqVal_unitPlaq1 hK W]
  have hcov_eq :
      wilsonCubeExpect K β (fun U => spatialPlaqObs U * spatialPlaqObsShift1 U) -
        wilsonCubeExpect K β spatialPlaqObs * wilsonCubeExpect K β spatialPlaqObsShift1 =
      (Z * Num - M0 * M1) / Z ^ 2 := by
    rw [hE01, hE0, hE1]
    field_simp [ne_of_gt hZ_pos]
  rw [hcov_eq]

  have hβA_le : ∀ W, |β * A W| ≤ β * N := fun W => by
    rw [abs_mul, abs_of_pos hβ_pos]
    exact mul_le_mul_of_nonneg_left (abs_cubeActionSum_le K W) hβ_pos.le
  have hβA_le1 : ∀ W, |β * A W| ≤ 1 := fun W => (hβA_le W).trans hβN1
  have hint_exp : Integrable (fun W => Real.exp (β * A W)) (piHaar (CubeLink K)) := by
    have h := integrable_gibbsWeight (measurable_wilsonCubeAction K β) (bounded_wilsonCubeAction K β)
    unfold gibbsWeight at h; rw [hact_eq] at h; exact h
  have hZ_upper : Z ≤ 11 / 10 := by
    have hle : Z ≤ ∫ _W : CubeLink K → SU2, (11 / 10 : ℝ) ∂piHaar (CubeLink K) :=
      integral_mono hint_exp (integrable_const _) fun W =>
        exp_le_eleven_tenths (((le_abs_self _).trans (hβA_le W)).trans hβ_small)
    simpa [integral_const] using hle

  let poly3 (W : CubeLink K → SU2) : ℝ :=
    1 + β * A W + (β * A W) ^ 2 / 2 + (β * A W) ^ 3 / 6
  let poly4 (W : CubeLink K → SU2) : ℝ :=
    1 + β * A W + (β * A W) ^ 2 / 2 + (β * A W) ^ 3 / 6 + (β * A W) ^ 4 / 24
  have hm_A : Measurable A := measurable_cubeActionSum K
  have hm_P0 : Measurable P0 := measurable_cubePlaqVal K _
  have hm_P1 : Measurable P1 := measurable_cubePlaqVal K _
  have hint_Ak : ∀ k : ℕ, Integrable (fun W => A W ^ k) (piHaar (CubeLink K)) := fun k =>
    integrable_of_meas_bound (hm_A.pow_const k) (M := N ^ k) fun W => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_cubeActionSum_le K W) k
  have hint_qAk : ∀ (q : CubeSite K × (Fin 4 × Fin 4)) (k : ℕ),
      Integrable (fun W => cubePlaqVal K q W * A W ^ k) (piHaar (CubeLink K)) := fun q k =>
    integrable_of_meas_bound ((measurable_cubePlaqVal K q).mul (hm_A.pow_const k))
      (M := N ^ k) fun W => by
        rw [abs_mul, abs_pow]
        calc |cubePlaqVal K q W| * |A W| ^ k ≤ 1 * N ^ k :=
              mul_le_mul (abs_cubePlaqVal_le_one K q W)
                (pow_le_pow_left₀ (abs_nonneg _) (abs_cubeActionSum_le K W) k)
                (by positivity) zero_le_one
          _ = N ^ k := one_mul _
  have hint_P01Ak : ∀ k : ℕ,
      Integrable (fun W => P0 W * P1 W * A W ^ k) (piHaar (CubeLink K)) := fun k =>
    integrable_of_meas_bound ((hm_P0.mul hm_P1).mul (hm_A.pow_const k))
      (M := N ^ k) fun W => by
        rw [abs_mul, abs_mul, abs_pow]
        have h01 := mul_le_one_of_le (abs_cubePlaqVal_le_one K (unitPlaq0 K hK) W) (abs_nonneg _)
          (abs_cubePlaqVal_le_one K (unitPlaq1 K hK) W)
        calc |P0 W| * |P1 W| * |A W| ^ k ≤ 1 * N ^ k :=
              mul_le_mul h01 (pow_le_pow_left₀ (abs_nonneg _) (abs_cubeActionSum_le K W) k)
                (by positivity) zero_le_one
          _ = N ^ k := one_mul _

  let pZ : ℝ := 1 + (N / 8) * β ^ 2
  let pM : ℝ := (1 / 4) * β + ((3 * N - 1) / 96) * β ^ 3
  let pN : ℝ := (1 / 16) * β ^ 2 + ((24 * N - 13) / 3072) * β ^ 4
  have hint_poly3 : Integrable poly3 (piHaar (CubeLink K)) := by
    have hfun : poly3 = fun W => (((1 : ℝ) + β * A W) + (β ^ 2 / 2) * A W ^ 2) +
        (β ^ 3 / 6) * A W ^ 3 := by funext W; dsimp only [poly3]; ring
    have i1 : Integrable (fun W => β * A W) (piHaar (CubeLink K)) := by
      simpa only [pow_one] using (hint_Ak 1).const_mul β
    rw [hfun]
    exact (((integrable_const (1 : ℝ)).add i1).add
      ((hint_Ak 2).const_mul (β ^ 2 / 2))).add ((hint_Ak 3).const_mul (β ^ 3 / 6))
  have hI_poly3 : ∫ W, poly3 W ∂piHaar (CubeLink K) = pZ := by
    have hfun : poly3 = fun W => (((1 : ℝ) + β * A W) + (β ^ 2 / 2) * A W ^ 2) +
        (β ^ 3 / 6) * A W ^ 3 := by funext W; dsimp only [poly3]; ring
    have i0 : Integrable (fun _ : CubeLink K → SU2 => (1 : ℝ)) (piHaar (CubeLink K)) :=
      integrable_const _
    have i1 : Integrable (fun W => β * A W) (piHaar (CubeLink K)) := by
      simpa only [pow_one] using (hint_Ak 1).const_mul β
    have i2 : Integrable (fun W => (β ^ 2 / 2) * A W ^ 2) (piHaar (CubeLink K)) :=
      (hint_Ak 2).const_mul _
    have i3 : Integrable (fun W => (β ^ 3 / 6) * A W ^ 3) (piHaar (CubeLink K)) :=
      (hint_Ak 3).const_mul _
    rw [hfun, integral_add (piHaar_integrable_add (piHaar_integrable_add i0 i1) i2) i3,
      integral_add (piHaar_integrable_add i0 i1) i2, integral_add i0 i1,
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_cubeActionSum_one K, integral_cubeActionSum_two K,
      integral_cubeActionSum_three K]
    dsimp only [pZ, N]; ring
  have hI_q_poly3 : ∀ {q : CubeSite K × (Fin 4 × Fin 4)}, q ∈ cubePlaqSet K →
      Integrable (fun W => cubePlaqVal K q W * poly3 W) (piHaar (CubeLink K)) ∧
      ∫ W, cubePlaqVal K q W * poly3 W ∂piHaar (CubeLink K) = pM := fun {q} hq => by
    have hfun : (fun W => cubePlaqVal K q W * poly3 W) =
        fun W => ((cubePlaqVal K q W + β * (cubePlaqVal K q W * A W)) +
          (β ^ 2 / 2) * (cubePlaqVal K q W * A W ^ 2)) +
          (β ^ 3 / 6) * (cubePlaqVal K q W * A W ^ 3) := by funext W; dsimp only [poly3]; ring
    have i0 : Integrable (cubePlaqVal K q) (piHaar (CubeLink K)) :=
      integrable_of_meas_bound (measurable_cubePlaqVal K q) (abs_cubePlaqVal_le_one K q)
    have i1 : Integrable (fun W => β * (cubePlaqVal K q W * A W)) (piHaar (CubeLink K)) := by
      simpa only [pow_one] using (hint_qAk q 1).const_mul β
    have i2 : Integrable (fun W => (β ^ 2 / 2) * (cubePlaqVal K q W * A W ^ 2))
        (piHaar (CubeLink K)) := (hint_qAk q 2).const_mul _
    have i3 : Integrable (fun W => (β ^ 3 / 6) * (cubePlaqVal K q W * A W ^ 3))
        (piHaar (CubeLink K)) := (hint_qAk q 3).const_mul _
    refine ⟨by rw [hfun]; exact ((i0.add i1).add i2).add i3, ?_⟩
    rw [hfun, integral_add (piHaar_integrable_add (piHaar_integrable_add i0 i1) i2) i3,
      integral_add (piHaar_integrable_add i0 i1) i2, integral_add i0 i1,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_cubePlaqVal_eq_zero hq, integral_cubePlaq_mul_actionSum_one hq,
      integral_cubePlaq_mul_actionSum_two hq, integral_cubePlaq_mul_actionSum_three hq]
    dsimp only [pM, N]; ring
  have hI_P01_poly4 :
      Integrable (fun W => P0 W * P1 W * poly4 W) (piHaar (CubeLink K)) ∧
      ∫ W, P0 W * P1 W * poly4 W ∂piHaar (CubeLink K) = pN := by
    have hfun : (fun W => P0 W * P1 W * poly4 W) =
        fun W => (((P0 W * P1 W + β * (P0 W * P1 W * A W)) +
          (β ^ 2 / 2) * (P0 W * P1 W * A W ^ 2)) +
          (β ^ 3 / 6) * (P0 W * P1 W * A W ^ 3)) +
          (β ^ 4 / 24) * (P0 W * P1 W * A W ^ 4) := by funext W; dsimp only [poly4]; ring
    have i0 : Integrable (fun W => P0 W * P1 W) (piHaar (CubeLink K)) := by
      simpa using hint_P01Ak 0
    have i1 : Integrable (fun W => β * (P0 W * P1 W * A W)) (piHaar (CubeLink K)) := by
      simpa only [pow_one] using (hint_P01Ak 1).const_mul β
    have i2 : Integrable (fun W => (β ^ 2 / 2) * (P0 W * P1 W * A W ^ 2)) (piHaar (CubeLink K)) :=
      (hint_P01Ak 2).const_mul _
    have i3 : Integrable (fun W => (β ^ 3 / 6) * (P0 W * P1 W * A W ^ 3)) (piHaar (CubeLink K)) :=
      (hint_P01Ak 3).const_mul _
    have i4 : Integrable (fun W => (β ^ 4 / 24) * (P0 W * P1 W * A W ^ 4)) (piHaar (CubeLink K)) :=
      (hint_P01Ak 4).const_mul _
    refine ⟨by rw [hfun]; exact (((i0.add i1).add i2).add i3).add i4, ?_⟩
    rw [hfun,
      integral_add (piHaar_integrable_add (piHaar_integrable_add (piHaar_integrable_add i0 i1) i2) i3) i4,
      integral_add (piHaar_integrable_add (piHaar_integrable_add i0 i1) i2) i3,
      integral_add (piHaar_integrable_add i0 i1) i2, integral_add i0 i1,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_unitPlaqs_mul_actionSum_zero hK, integral_unitPlaqs_mul_actionSum_one hK,
      integral_unitPlaqs_mul_actionSum_two hK, integral_unitPlaqs_mul_actionSum_three hK,
      integral_unitPlaqs_mul_actionSum_four hK]
    dsimp only [pN, N]; ring

  have hint_P0exp : Integrable (fun W => P0 W * Real.exp (β * A W)) (piHaar (CubeLink K)) := by
    have h := integrable_mul_gibbsWeight (measurable_wilsonCubeAction K β)
      (bounded_wilsonCubeAction K β) hm_P0 ⟨1, abs_cubePlaqVal_le_one K (unitPlaq0 K hK)⟩
    unfold gibbsWeight at h; rw [hact_eq] at h; exact h
  have hint_P1exp : Integrable (fun W => P1 W * Real.exp (β * A W)) (piHaar (CubeLink K)) := by
    have h := integrable_mul_gibbsWeight (measurable_wilsonCubeAction K β)
      (bounded_wilsonCubeAction K β) hm_P1 ⟨1, abs_cubePlaqVal_le_one K (unitPlaq1 K hK)⟩
    unfold gibbsWeight at h; rw [hact_eq] at h; exact h
  have hint_P01exp : Integrable (fun W => P0 W * P1 W * Real.exp (β * A W)) (piHaar (CubeLink K)) := by
    have h := integrable_mul_gibbsWeight (measurable_wilsonCubeAction K β)
      (bounded_wilsonCubeAction K β) (hm_P0.mul hm_P1) ⟨1, fun W => by
        change |P0 W * P1 W| ≤ 1
        rw [abs_mul]; exact mul_le_one_of_le (abs_cubePlaqVal_le_one K (unitPlaq0 K hK) W) (abs_nonneg _)
          (abs_cubePlaqVal_le_one K (unitPlaq1 K hK) W)⟩
    unfold gibbsWeight at h; rw [hact_eq] at h; exact h
  have hrZ : |Z - pZ| ≤ N ^ 4 * β ^ 4 := by
    have hsub : Z - pZ = ∫ W, (Real.exp (β * A W) - poly3 W) ∂piHaar (CubeLink K) := by
      dsimp only [Z]; rw [← hI_poly3, ← integral_sub hint_exp hint_poly3]
    rw [hsub]
    calc
      |∫ W, (Real.exp (β * A W) - poly3 W) ∂piHaar (CubeLink K)|
          ≤ ∫ W, |Real.exp (β * A W) - poly3 W| ∂piHaar (CubeLink K) := abs_integral_le_integral_abs
      _ ≤ ∫ _W : CubeLink K → SU2, N ^ 4 * β ^ 4 ∂piHaar (CubeLink K) := by
            refine integral_mono (hint_exp.sub hint_poly3).abs (integrable_const _) fun W => ?_
            calc |Real.exp (β * A W) - poly3 W| ≤ |β * A W| ^ 4 := abs_exp_sub_poly3_le (hβA_le1 W)
              _ ≤ (β * N) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) (hβA_le W) 4
              _ = N ^ 4 * β ^ 4 := by ring
      _ = N ^ 4 * β ^ 4 := by simp [integral_const]
  have hrM0 : |M0 - pM| ≤ N ^ 4 * β ^ 4 := by
    have h0 := hI_q_poly3 (unitPlaq0_mem hK)
    have hsub : M0 - pM = ∫ W, (P0 W * Real.exp (β * A W) - P0 W * poly3 W) ∂piHaar (CubeLink K) := by
      dsimp only [M0]; rw [← h0.2, ← integral_sub hint_P0exp h0.1]
    rw [hsub]
    calc
      |∫ W, (P0 W * Real.exp (β * A W) - P0 W * poly3 W) ∂piHaar (CubeLink K)|
          ≤ ∫ W, |P0 W * Real.exp (β * A W) - P0 W * poly3 W| ∂piHaar (CubeLink K) :=
            abs_integral_le_integral_abs
      _ ≤ ∫ _W : CubeLink K → SU2, N ^ 4 * β ^ 4 ∂piHaar (CubeLink K) := by
            refine integral_mono (hint_P0exp.sub h0.1).abs (integrable_const _) fun W => ?_
            rw [← mul_sub, abs_mul]
            have h1 : |Real.exp (β * A W) - poly3 W| ≤ N ^ 4 * β ^ 4 :=
              (abs_exp_sub_poly3_le (hβA_le1 W)).trans
                ((pow_le_pow_left₀ (abs_nonneg _) (hβA_le W) 4).trans (by ring_nf; rfl))
            calc |P0 W| * |Real.exp (β * A W) - poly3 W| ≤ 1 * (N ^ 4 * β ^ 4) :=
                  mul_le_mul (abs_cubePlaqVal_le_one K _ W) h1 (abs_nonneg _) zero_le_one
              _ = N ^ 4 * β ^ 4 := one_mul _
      _ = N ^ 4 * β ^ 4 := by simp [integral_const]
  have hrM1 : |M1 - pM| ≤ N ^ 4 * β ^ 4 := by
    have h1 := hI_q_poly3 (unitPlaq1_mem hK)
    have hsub : M1 - pM = ∫ W, (P1 W * Real.exp (β * A W) - P1 W * poly3 W) ∂piHaar (CubeLink K) := by
      dsimp only [M1]; rw [← h1.2, ← integral_sub hint_P1exp h1.1]
    rw [hsub]
    calc
      |∫ W, (P1 W * Real.exp (β * A W) - P1 W * poly3 W) ∂piHaar (CubeLink K)|
          ≤ ∫ W, |P1 W * Real.exp (β * A W) - P1 W * poly3 W| ∂piHaar (CubeLink K) :=
            abs_integral_le_integral_abs
      _ ≤ ∫ _W : CubeLink K → SU2, N ^ 4 * β ^ 4 ∂piHaar (CubeLink K) := by
            refine integral_mono (hint_P1exp.sub h1.1).abs (integrable_const _) fun W => ?_
            rw [← mul_sub, abs_mul]
            have hbd : |Real.exp (β * A W) - poly3 W| ≤ N ^ 4 * β ^ 4 :=
              (abs_exp_sub_poly3_le (hβA_le1 W)).trans
                ((pow_le_pow_left₀ (abs_nonneg _) (hβA_le W) 4).trans (by ring_nf; rfl))
            calc |P1 W| * |Real.exp (β * A W) - poly3 W| ≤ 1 * (N ^ 4 * β ^ 4) :=
                  mul_le_mul (abs_cubePlaqVal_le_one K _ W) hbd (abs_nonneg _) zero_le_one
              _ = N ^ 4 * β ^ 4 := one_mul _
      _ = N ^ 4 * β ^ 4 := by simp [integral_const]
  have hrN : |Num - pN| ≤ N ^ 5 * β ^ 5 := by
    have hsub : Num - pN = ∫ W, (P0 W * P1 W * Real.exp (β * A W) - P0 W * P1 W * poly4 W)
        ∂piHaar (CubeLink K) := by
      dsimp only [Num]; rw [← hI_P01_poly4.2, ← integral_sub hint_P01exp hI_P01_poly4.1]
    rw [hsub]
    calc
      |∫ W, (P0 W * P1 W * Real.exp (β * A W) - P0 W * P1 W * poly4 W) ∂piHaar (CubeLink K)|
          ≤ ∫ W, |P0 W * P1 W * Real.exp (β * A W) - P0 W * P1 W * poly4 W| ∂piHaar (CubeLink K) :=
            abs_integral_le_integral_abs
      _ ≤ ∫ _W : CubeLink K → SU2, N ^ 5 * β ^ 5 ∂piHaar (CubeLink K) := by
            refine integral_mono (hint_P01exp.sub hI_P01_poly4.1).abs (integrable_const _) fun W => ?_
            rw [← mul_sub, abs_mul, abs_mul]
            have h01 := mul_le_one_of_le (abs_cubePlaqVal_le_one K (unitPlaq0 K hK) W) (abs_nonneg _)
              (abs_cubePlaqVal_le_one K (unitPlaq1 K hK) W)
            have hbd : |Real.exp (β * A W) - poly4 W| ≤ N ^ 5 * β ^ 5 :=
              (abs_exp_sub_poly4_le (hβA_le1 W)).trans
                ((pow_le_pow_left₀ (abs_nonneg _) (hβA_le W) 5).trans (by ring_nf; rfl))
            calc |P0 W| * |P1 W| * |Real.exp (β * A W) - poly4 W| ≤ 1 * (N ^ 5 * β ^ 5) :=
                  mul_le_mul h01 hbd (abs_nonneg _) zero_le_one
              _ = N ^ 5 * β ^ 5 := one_mul _
      _ = N ^ 5 * β ^ 5 := by simp [integral_const]
  exact cov_taylor_algebra_lower hN2 hβ_pos hβ_small hβ_err hZ_pos hZ_upper hrZ hrM0 hrM1 hrN

lemma card_cubeLink_one : Fintype.card (CubeLink 1) = 324 := by
  simp [CubeLink, CubeSite]

theorem wilson4DInfExpect_sub_cube6_le {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72)
    {F : ConfigZ4 → ℝ} (hFm : Measurable F) (hFb : ∀ U, |F U| ≤ 1)
    (hFd : ∀ U V, (∀ e : LinkZ4, siteZ4Norm e.1 ≤ 1 → U e = V e) → F U = F V) :
    |wilson4DInfExpect β hβ F - wilsonCubeExpect 6 β F| ≤ 648 * (72 * β) ^ 5 := by
  have hFloc : IsLocalObs4 F := ⟨1, 1, hFm, hFb, hFd⟩
  have hlim : Tendsto (fun N : ℕ => |wilsonPeriodicBoxExpect N β F - wilsonCubeExpect 6 β F|)
      atTop (𝓝 |wilson4DInfExpect β hβ F - wilsonCubeExpect 6 β F|) :=
    ((wilson4D_infinite_volume_exists hβ hFloc).1.sub tendsto_const_nhds).abs
  refine le_of_tendsto hlim ?_
  rw [Filter.eventually_atTop]
  refine ⟨6, fun N hN => ?_⟩
  unfold wilsonPeriodicBoxExpect
  have : NeZero (2 * N + 3) := ⟨by omega⟩
  have : NeZero (2 * (N + 2)) := ⟨by omega⟩
  have hcomp := wilsonPeriodic_cube_comparison (2 * N + 3) (2 * (N + 2)) hβ.1 hβ.2
    (K := 6) (R := 1) (by omega) (by omega) (by omega) hFm hFb hFd
  have h72 : 0 < 72 * β := by linarith
  have hexp : Real.exp (-(-Real.log (72 * β)) * (((6 : ℕ) : ℝ) - ((1 : ℕ) : ℝ))) = (72 * β) ^ 5 := by
    have h1 : -(-Real.log (72 * β)) * (((6 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) =
        ((5 : ℕ) : ℝ) * Real.log (72 * β) := by
      push_cast; ring
    rw [h1, Real.exp_natCast_mul, Real.exp_log h72]
  rw [card_cubeLink_one, hexp] at hcomp
  exact hcomp.trans_eq (by rw [max_eq_left zero_le_one]; push_cast; ring)

def betaStar : ℝ :=
  min (1 / 72 : ℝ)
    (min (1 / (12 * (((cubePlaqSet 6).card : ℝ) + 1)))
      (min (1 / (4096 * (cubeErrConst 6 + 1)))
        (1 / (4096 * (1944 * 72 ^ 5)))))

theorem betaStar_pos : 0 < betaStar := by
  unfold betaStar cubeErrConst
  refine lt_min (by norm_num) (lt_min ?_ (lt_min ?_ (by norm_num))) <;> positivity

theorem betaStar_le : betaStar ≤ 1 / 72 :=
  min_le_left _ _

theorem wilson4D_plaq_one_step_lower {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72)
    (hβ_small : β < betaStar) :
    (1 / 4096 : ℝ) * β ^ 4 ≤
      inner ℝ (plaqExcitedVec β hβ)
        (osTransfer (wilson4DInfiniteOS β hβ) (plaqExcitedVec β hβ)) := by
  rw [plaqExcitedVec_one_step_eq hβ]

  have h1 : β < 1 / (12 * (((cubePlaqSet 6).card : ℝ) + 1)) :=
    lt_of_lt_of_le hβ_small ((min_le_right _ _).trans (min_le_left _ _))
  have h2 : β < 1 / (4096 * (cubeErrConst 6 + 1)) :=
    lt_of_lt_of_le hβ_small
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h3 : β < 1 / (4096 * (1944 * 72 ^ 5)) :=
    lt_of_lt_of_le hβ_small
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hβN : β * ((cubePlaqSet 6).card : ℝ) ≤ 1 / 12 := by
    have hpos : 0 < 12 * (((cubePlaqSet 6).card : ℝ) + 1) := by positivity
    have hmul : β * (12 * (((cubePlaqSet 6).card : ℝ) + 1)) < 1 := (lt_div_iff₀ hpos).mp h1
    nlinarith [hβ.1]
  have hβerr : cubeErrConst 6 * β ≤ 1 / 4096 := by
    have hce_nn : 0 ≤ cubeErrConst 6 := by unfold cubeErrConst; positivity
    have hpos : 0 < 4096 * (cubeErrConst 6 + 1) := by positivity
    have hmul : β * (4096 * (cubeErrConst 6 + 1)) < 1 := (lt_div_iff₀ hpos).mp h2
    nlinarith [hβ.1]
  have hβdob : (1944 * 72 ^ 5 : ℝ) * β ≤ 1 / 4096 := by
    have hpos : (0 : ℝ) < 4096 * (1944 * 72 ^ 5) := by norm_num
    have hmul : β * (4096 * (1944 * 72 ^ 5)) < 1 := (lt_div_iff₀ hpos).mp h3
    linarith

  have hcube := wilsonCube_one_step_cov_lower 6 (by norm_num) hβ.1 hβN hβerr

  have hprod_meas : Measurable (fun U => spatialPlaqObs U * spatialPlaqObsShift1 U) :=
    spatialPlaqObs_measurable.mul spatialPlaqObsShift1_measurable
  have hprod_bd : ∀ U, |spatialPlaqObs U * spatialPlaqObsShift1 U| ≤ 1 := fun U => by
    rw [abs_mul]
    exact mul_le_one_of_le (spatialPlaqObs_abs_le_one U) (abs_nonneg _) (spatialPlaqObsShift1_abs_le_one U)
  have hprod_dep : ∀ U V, (∀ e : LinkZ4, siteZ4Norm e.1 ≤ 1 → U e = V e) →
      spatialPlaqObs U * spatialPlaqObsShift1 U = spatialPlaqObs V * spatialPlaqObsShift1 V :=
    fun U V hUV => by
      rw [spatialPlaqObs_dep_radius_one U V hUV, spatialPlaqObsShift1_dep_radius_one U V hUV]
  have hd_prod := wilson4DInfExpect_sub_cube6_le hβ hprod_meas hprod_bd hprod_dep
  have hd_0 := wilson4DInfExpect_sub_cube6_le hβ spatialPlaqObs_measurable
    spatialPlaqObs_abs_le_one spatialPlaqObs_dep_radius_one
  have hd_1 := wilson4DInfExpect_sub_cube6_le hβ spatialPlaqObsShift1_measurable
    spatialPlaqObsShift1_abs_le_one spatialPlaqObsShift1_dep_radius_one
  have hshift_eq : wilson4DInfExpect β hβ spatialPlaqObsShift1 =
      wilson4DInfExpect β hβ spatialPlaqObs :=
    wilson4DInfExpect_timeShift hβ 1 spatialPlaqObs_isLocalObs4
  have hbd_inf0 : |wilson4DInfExpect β hβ spatialPlaqObs| ≤ 1 :=
    abs_wilson4DInfExpect_le hβ spatialPlaqObs_isLocalObs4 spatialPlaqObs_abs_le_one
  have hbd_c1 : |wilsonCubeExpect 6 β spatialPlaqObsShift1| ≤ 1 := by
    unfold wilsonCubeExpect
    exact abs_gibbsExpect_le (measurable_wilsonCubeAction 6 β) (bounded_wilsonCubeAction 6 β)
      (spatialPlaqObsShift1_measurable.comp (measurable_extendCubeConfig 6))
      fun W => spatialPlaqObsShift1_abs_le_one _
  let E_ip := wilson4DInfExpect β hβ (fun U => spatialPlaqObs U * spatialPlaqObsShift1 U)
  let E_i0 := wilson4DInfExpect β hβ spatialPlaqObs
  let E_i1 := wilson4DInfExpect β hβ spatialPlaqObsShift1
  let E_cp := wilsonCubeExpect 6 β (fun U => spatialPlaqObs U * spatialPlaqObsShift1 U)
  let E_c0 := wilsonCubeExpect 6 β spatialPlaqObs
  let E_c1 := wilsonCubeExpect 6 β spatialPlaqObsShift1
  have hdiff_cov : |(E_ip - E_i0 * E_i1) - (E_cp - E_c0 * E_c1)| ≤ 1944 * (72 * β) ^ 5 := by
    have hsplit : (E_ip - E_i0 * E_i1) - (E_cp - E_c0 * E_c1) =
        (E_ip - E_cp) - (E_i0 - E_c0) * E_c1 - E_i0 * (E_i1 - E_c1) := by ring
    rw [hsplit]
    have t1 : |(E_ip - E_cp) - (E_i0 - E_c0) * E_c1 - E_i0 * (E_i1 - E_c1)| ≤
        |E_ip - E_cp| + |(E_i0 - E_c0) * E_c1| + |E_i0 * (E_i1 - E_c1)| := by
      have a := abs_sub ((E_ip - E_cp) - (E_i0 - E_c0) * E_c1) (E_i0 * (E_i1 - E_c1))
      have b := abs_sub (E_ip - E_cp) ((E_i0 - E_c0) * E_c1)
      linarith
    have t2 : |(E_i0 - E_c0) * E_c1| ≤ 648 * (72 * β) ^ 5 := by
      rw [abs_mul]
      calc |E_i0 - E_c0| * |E_c1| ≤ (648 * (72 * β) ^ 5) * 1 :=
            mul_le_mul hd_0 hbd_c1 (abs_nonneg _) (by have := hβ.1; positivity)
        _ = 648 * (72 * β) ^ 5 := mul_one _
    have t3 : |E_i0 * (E_i1 - E_c1)| ≤ 648 * (72 * β) ^ 5 := by
      rw [abs_mul]
      calc |E_i0| * |E_i1 - E_c1| ≤ 1 * (648 * (72 * β) ^ 5) :=
            mul_le_mul hbd_inf0 hd_1 (abs_nonneg _) zero_le_one
        _ = 648 * (72 * β) ^ 5 := one_mul _
    linarith
  have hdob_β4 : 1944 * (72 * β) ^ 5 ≤ (1 / 4096 : ℝ) * β ^ 4 := by
    calc 1944 * (72 * β) ^ 5 = ((1944 * 72 ^ 5 : ℝ) * β) * β ^ 4 := by ring
      _ ≤ (1 / 4096 : ℝ) * β ^ 4 := mul_le_mul_of_nonneg_right hβdob (by positivity)
  have hsq_eq : E_i0 ^ 2 = E_i0 * E_i1 := by dsimp only [E_i0, E_i1]; rw [hshift_eq, sq]
  change (1 / 4096 : ℝ) * β ^ 4 ≤ E_ip - E_i0 ^ 2
  rw [hsq_eq]
  have habs := neg_abs_le ((E_ip - E_i0 * E_i1) - (E_cp - E_c0 * E_c1))
  linarith

theorem wilson4D_plaq_one_step_upper {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72) :
    inner ℝ (plaqExcitedVec β hβ)
        (osTransfer (wilson4DInfiniteOS β hβ) (plaqExcitedVec β hβ)) ≤
      72 * β * ‖plaqExcitedVec β hβ‖ ^ 2 := by
  have hgap := (wilson4D_transfer_gap_below_one_seventy_second hβ).1
  have hspec := hgap.2.2.2.2.2.2 (plaqExcitedVec β hβ) (plaqExcitedVec_orth_vac hβ)
  have h72 : 0 < 72 * β := by linarith
  have hexp : Real.exp (-(-Real.log (72 * β))) = 72 * β := by
    rw [neg_neg, Real.exp_log h72]
  rwa [hexp] at hspec

theorem wilson4D_plaq_multi_step_upper {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72) (k : ℕ) :
    inner ℝ (plaqExcitedVec β hβ)
        ((osTransfer (wilson4DInfiniteOS β hβ))^[k] (plaqExcitedVec β hβ)) ≤
      (72 * β) ^ k * ‖plaqExcitedVec β hβ‖ ^ 2 := by
  have hgap := (wilson4D_transfer_gap_below_one_seventy_second hβ).1
  have hnorm := hasTransferGap_iter_norm hgap k (plaqExcitedVec_orth_vac hβ)
  have h72 : 0 < 72 * β := by linarith
  have hexp : Real.exp (-(-Real.log (72 * β)) * (k : ℝ)) = (72 * β) ^ k := by
    rw [neg_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log h72]
  rw [hexp] at hnorm
  calc
    inner ℝ (plaqExcitedVec β hβ)
        ((osTransfer (wilson4DInfiniteOS β hβ))^[k] (plaqExcitedVec β hβ))
        ≤ ‖plaqExcitedVec β hβ‖ *
            ‖(osTransfer (wilson4DInfiniteOS β hβ))^[k] (plaqExcitedVec β hβ)‖ :=
          real_inner_le_norm _ _
    _ ≤ ‖plaqExcitedVec β hβ‖ * ((72 * β) ^ k * ‖plaqExcitedVec β hβ‖) :=
          mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
    _ = (72 * β) ^ k * ‖plaqExcitedVec β hβ‖ ^ 2 := by ring

theorem wilson4D_plaq_one_step_pos {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72)
    (hβ_small : β < betaStar) :
    0 < inner ℝ (plaqExcitedVec β hβ)
        (osTransfer (wilson4DInfiniteOS β hβ) (plaqExcitedVec β hβ)) ∧
      osTransfer (wilson4DInfiniteOS β hβ) (plaqExcitedVec β hβ) ≠ 0 := by
  have hlow := wilson4D_plaq_one_step_lower hβ hβ_small
  have hpos : 0 < inner ℝ (plaqExcitedVec β hβ)
      (osTransfer (wilson4DInfiniteOS β hβ) (plaqExcitedVec β hβ)) :=
    lt_of_lt_of_le (by have := hβ.1; positivity) hlow
  refine ⟨hpos, fun hzero => ?_⟩
  rw [hzero, inner_zero_right] at hpos
  exact lt_irrefl 0 hpos

theorem wilson4D_plaq_multi_step_tendsto_zero {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72) :
    Tendsto (fun k : ℕ =>
        inner ℝ (plaqExcitedVec β hβ)
          ((osTransfer (wilson4DInfiniteOS β hβ))^[k] (plaqExcitedVec β hβ)))
      atTop (𝓝 0) := by
  have hgap := (wilson4D_transfer_gap_below_one_seventy_second hβ).1
  have h72_pos : 0 < 72 * β := by linarith
  have h72_lt : 72 * β < 1 := by linarith
  have hupper : Tendsto (fun k : ℕ => (72 * β) ^ k * ‖plaqExcitedVec β hβ‖ ^ 2) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one h72_pos.le h72_lt).mul_const
        (‖plaqExcitedVec β hβ‖ ^ 2)
  refine squeeze_zero_norm (fun k => ?_) hupper
  rw [Real.norm_eq_abs]
  have hnorm := hasTransferGap_iter_norm hgap k (plaqExcitedVec_orth_vac hβ)
  have hexp : Real.exp (-(-Real.log (72 * β)) * (k : ℝ)) = (72 * β) ^ k := by
    rw [neg_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log h72_pos]
  rw [hexp] at hnorm
  calc
    |inner ℝ (plaqExcitedVec β hβ)
        ((osTransfer (wilson4DInfiniteOS β hβ))^[k] (plaqExcitedVec β hβ))|
        ≤ ‖plaqExcitedVec β hβ‖ *
            ‖(osTransfer (wilson4DInfiniteOS β hβ))^[k] (plaqExcitedVec β hβ)‖ :=
          abs_real_inner_le_norm _ _
    _ ≤ ‖plaqExcitedVec β hβ‖ * ((72 * β) ^ k * ‖plaqExcitedVec β hβ‖) :=
          mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
    _ = (72 * β) ^ k * ‖plaqExcitedVec β hβ‖ ^ 2 := by ring

theorem wilson4D_fixed_lattice_vs_physical_survival {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72)
    (hβ_small : β < betaStar) :
    (1 / 4096 : ℝ) * β ^ 4 ≤
        inner ℝ (plaqExcitedVec β hβ)
          (osTransfer (wilson4DInfiniteOS β hβ) (plaqExcitedVec β hβ)) ∧
      inner ℝ (plaqExcitedVec β hβ)
          (osTransfer (wilson4DInfiniteOS β hβ) (plaqExcitedVec β hβ)) ≤
        72 * β * ‖plaqExcitedVec β hβ‖ ^ 2 ∧
      (∀ k : ℕ, inner ℝ (plaqExcitedVec β hβ)
          ((osTransfer (wilson4DInfiniteOS β hβ))^[k] (plaqExcitedVec β hβ)) ≤
        (72 * β) ^ k * ‖plaqExcitedVec β hβ‖ ^ 2) ∧
      (∀ (S : ContinuousOSSystem) (a : ℕ → ℝ),
        Survival.Scaling S (fun _ => wilson4DInfiniteOS β hβ) a → ¬ Survival.Survives S) :=
  ⟨wilson4D_plaq_one_step_lower hβ hβ_small,
   wilson4D_plaq_one_step_upper hβ,
   wilson4D_plaq_multi_step_upper hβ,
   fun _ _ hScal => Survival.no_survival_below (fun _ => hβ) hScal hβ.2
     (Filter.Eventually.of_forall fun _ => le_rfl)⟩

end YMMassGap.Excitation
end
