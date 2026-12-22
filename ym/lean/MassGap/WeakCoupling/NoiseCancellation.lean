module

public import MassGap.ScaleAnomaly.BareWilsonRGStep

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

open scoped BigOperators
open Set Filter Topology Real Finset MeasureTheory
open YMMassGap YMMassGap.ScaleAnomaly

namespace YMMassGap.WeakCoupling

variable {L T : ℕ} [NeZero L] [NeZero T]

abbrev Direction (L T : ℕ) := Link4 L T × Fin 3

def twist (v : Direction L T → ℝ) (i j : Direction L T) : ℝ :=
  if i.1 = j.1 then 2 * ∑ c : Fin 3, su2Eps i.2 j.2 c * v (i.1, c) else 0

def pull (M : Direction L T → Direction L T → Direction L T → ℝ) (v : Direction L T → ℝ)
    (i j : Direction L T) : ℝ := ∑ k, M i j k * v k

def correctedCurvature (H : Direction L T → Direction L T → ℝ) (force : Direction L T → ℝ)
    (M DM : Direction L T → Direction L T → Direction L T → ℝ) (v : Direction L T → ℝ) : ℝ :=
  2 * ∑ i, v i ^ 2 + ∑ i, ∑ j, H i j * v i * v j +
    ∑ i, ∑ j, ∑ k, (DM i j k - force i * M i j k) * v j * v k +
    ∑ i, ∑ j, twist v i j * pull M v i j - ∑ i, ∑ j, ((pull M v i j + pull M v j i) / 2) ^ 2

lemma integrable_of_continuous {f : Config4 L T → ℝ} (h : Continuous f) :
    Integrable f (configHaar4 L T) :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma integral_sum_continuous {ι : Type*} [Fintype ι] (f : ι → Config4 L T → ℝ)
    (h : ∀ i, Continuous (f i)) :
    ∫ U, ∑ i, f i U ∂configHaar4 L T = ∑ i, ∫ U, f i U ∂configHaar4 L T :=
  integral_finsetSum _ fun i _ => integrable_of_continuous (h i)

lemma integral_triple_sum {S : Config4 L T → ℝ} (cw : Continuous fun U => Real.exp (-S U))
    (F : Direction L T → Direction L T → Direction L T → Config4 L T → ℝ)
    (h : ∀ i j k, Continuous (F i j k)) :
    ∫ U, (∑ i, ∑ j, ∑ k, F i j k U) * Real.exp (-S U) ∂configHaar4 L T =
      ∑ i, ∑ j, ∑ k, ∫ U, F i j k U * Real.exp (-S U) ∂configHaar4 L T := by
  have e : ∀ U, (∑ i, ∑ j, ∑ k, F i j k U) * Real.exp (-S U) =
      ∑ i, ∑ j, ∑ k, F i j k U * Real.exp (-S U) := fun U => by simp only [Finset.sum_mul]
  simp_rw [e]
  rw [integral_sum_continuous (fun i U => ∑ j, ∑ k, F i j k U * Real.exp (-S U)) fun i =>
    continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ => (h i j k).mul cw]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_sum_continuous (fun j U => ∑ k, F i j k U * Real.exp (-S U)) fun j =>
    continuous_finsetSum _ fun k _ => (h i j k).mul cw]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact integral_sum_continuous (fun k U => F i j k U * Real.exp (-S U)) fun k => (h i j k).mul cw

lemma continuous_corrected {H : Direction L T → Direction L T → Config4 L T → ℝ}
    {f : Direction L T → Config4 L T → ℝ}
    {M DM : Direction L T → Direction L T → Direction L T → Config4 L T → ℝ}
    {v : Direction L T → Config4 L T → ℝ} (cH : ∀ i j, Continuous (H i j))
    (cf : ∀ i, Continuous (f i)) (cM : ∀ i j k, Continuous (M i j k))
    (cD : ∀ i j k, Continuous (DM i j k)) (cv : ∀ i, Continuous (v i)) :
    Continuous fun U => correctedCurvature (fun i j => H i j U) (fun i => f i U)
      (fun i j k => M i j k U) (fun i j k => DM i j k U) fun i => v i U := by
  unfold correctedCurvature pull twist
  have ct : ∀ i j : Direction L T, Continuous fun U : Config4 L T =>
      if i.1 = j.1 then 2 * ∑ c : Fin 3, su2Eps i.2 j.2 c * v (i.1, c) U else 0 := by
    intro i j
    have hc : ∀ c : Fin 3, Continuous fun U : Config4 L T => su2Eps i.2 j.2 c * v (i.1, c) U :=
      fun c => continuous_const.mul (cv (i.1, c))
    have hs : Continuous fun U : Config4 L T => ∑ c : Fin 3, su2Eps i.2 j.2 c * v (i.1, c) U :=
      continuous_finsetSum _ fun c _ => hc c
    split_ifs
    · exact continuous_const.mul hs
    · exact continuous_const
  have cp : ∀ i j : Direction L T, Continuous fun U : Config4 L T =>
      ∑ k : Direction L T, M i j k U * v k U := fun i j =>
    continuous_finsetSum _ fun k _ => (cM i j k).mul (cv k)
  exact ((((continuous_const.mul (continuous_finsetSum _ fun i _ => (cv i).pow 2)).add
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((cH i j).mul (cv i)).mul (cv j))).add
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun k _ =>
        (((cD i j k).sub ((cf i).mul (cM i j k))).mul (cv j)).mul (cv k))).add
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (ct i j).mul (cp i j))).sub
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (((cp i j).add (cp j i)).div_const 2).pow 2)

theorem noise_cancelled_identity
    {S : Config4 L T → ℝ} {XS : Link4 L T → Fin 3 → Config4 L T → ℝ}
    {XXS : Link4 L T → Fin 3 → Link4 L T → Fin 3 → Config4 L T → ℝ}
    (hS : ∀ e a, HasLinkLeftDeriv e a S (XS e a))
    (hXS : ∀ e a e' b, HasLinkLeftDeriv e' b (XS e a) (XXS e' b e a))
    (hS_comm : ∀ e a e' b U, XXS e' b e a U - XXS e a e' b U =
      if e' = e then 2 * ∑ c : Fin 3, su2Eps b a c * XS e c U else 0)
    {u : Config4 L T → ℝ} {Xu : Link4 L T → Fin 3 → Config4 L T → ℝ}
    {XXu : Link4 L T → Fin 3 → Link4 L T → Fin 3 → Config4 L T → ℝ}
    {XXXu : Link4 L T → Fin 3 → Link4 L T → Fin 3 → Link4 L T → Fin 3 → Config4 L T → ℝ}
    (hu : ∀ e a, HasLinkLeftDeriv e a u (Xu e a))
    (hXu : ∀ e a e' b, HasLinkLeftDeriv e' b (Xu e a) (XXu e' b e a))
    (hXXu : ∀ e a e' b e'' c, HasLinkLeftDeriv e'' c (XXu e' b e a) (XXXu e'' c e' b e a))
    (hu_comm : ∀ e a e' b U, XXu e' b e a U - XXu e a e' b U =
      if e' = e then 2 * ∑ c : Fin 3, su2Eps b a c * Xu e c U else 0)
    (hXu_comm : ∀ e a e' b e'' c U, XXXu e'' c e' b e a U - XXXu e' b e'' c e a U =
      if e'' = e' then 2 * ∑ d : Fin 3, su2Eps c b d * XXu e' d e a U else 0)
    {M DM : Direction L T → Direction L T → Direction L T → Config4 L T → ℝ}
    (hM : ∀ i j k, HasLinkLeftDeriv i.1 i.2 (M i j k) (DM i j k))
    (hsym : ∀ i j k U, M i j k U = M i k j U) :
    ∫ U, (∑ e, ∑ a, (-XXu e a e a U + XS e a U * Xu e a U)) ^ 2 * Real.exp (-S U)
        ∂configHaar4 L T =
      ∫ U, (correctedCurvature
          (fun i j => (XXS j.1 j.2 i.1 i.2 U + XXS i.1 i.2 j.1 j.2 U) / 2) (fun i => XS i.1 i.2 U)
          (fun i j k => M i j k U) (fun i j k => DM i j k U) (fun i => Xu i.1 i.2 U) +
        ∑ i : Direction L T, ∑ j : Direction L T,
          ((XXu j.1 j.2 i.1 i.2 U + XXu i.1 i.2 j.1 j.2 U) / 2 +
            (pull (fun i j k => M i j k U) (fun i => Xu i.1 i.2 U) i j +
              pull (fun i j k => M i j k U) (fun i => Xu i.1 i.2 U) j i) / 2) ^ 2) *
          Real.exp (-S U) ∂configHaar4 L T := by
  have base := (config4_s3_bochner_bakry_emery_poincare_and_bl hS hXS hS_comm hu hXu hXXu hu_comm
    hXu_comm).1
  dsimp only at base
  rw [base]
  have cw : Continuous fun U => Real.exp (-S U) :=
    Real.continuous_exp.comp (hS (default : Link4 L T) 0).1.neg
  have cu : ∀ i : Direction L T, Continuous (Xu i.1 i.2) := fun i => (hu i.1 i.2).2.1
  have cd : ∀ i j : Direction L T, Continuous (XXu i.1 i.2 j.1 j.2) := fun i j =>
    (hXu j.1 j.2 i.1 i.2).2.1
  have cs : ∀ i : Direction L T, Continuous (XS i.1 i.2) := fun i => (hS i.1 i.2).2.1
  have ch : ∀ i j : Direction L T, Continuous (XXS i.1 i.2 j.1 j.2) := fun i j =>
    (hXS j.1 j.2 i.1 i.2).2.1
  have cM : ∀ i j k, Continuous (M i j k) := fun i j k => (hM i j k).1
  have cD : ∀ i j k, Continuous (DM i j k) := fun i j k => (hM i j k).2.1
  have parts : ∀ i j k : Direction L T,
      ∫ U, (XXu i.1 i.2 j.1 j.2 U * Xu k.1 k.2 U + Xu j.1 j.2 U * XXu i.1 i.2 k.1 k.2 U) * M i j k U *
        Real.exp (-S U) ∂configHaar4 L T =
      ∫ U, (Xu j.1 j.2 U * Xu k.1 k.2 U) * (-DM i j k U + XS i.1 i.2 U * M i j k U) *
        Real.exp (-S U) ∂configHaar4 L T := by
    intro i j k
    have hp : HasLinkLeftDeriv i.1 i.2 (fun U => Xu j.1 j.2 U * Xu k.1 k.2 U)
        (fun U => XXu i.1 i.2 j.1 j.2 U * Xu k.1 k.2 U + Xu j.1 j.2 U * XXu i.1 i.2 k.1 k.2 U) :=
      ⟨(cu j).mul (cu k), ((cd i j).mul (cu k)).add ((cu j).mul (cd i k)), fun U t =>
        ((hXu j.1 j.2 i.1 i.2).2.2 U t).mul ((hXu k.1 k.2 i.1 i.2).2.2 U t)⟩
    exact configHaar4_ibp_boltzmann i.1 i.2 hp (hM i j k) (hS i.1 i.2)
  obtain ⟨A, hA⟩ : ∃ A : Config4 L T → ℝ, A = fun U => ∑ i : Direction L T, ∑ j : Direction L T,
      ∑ k : Direction L T, (XXu i.1 i.2 j.1 j.2 U * Xu k.1 k.2 U +
        Xu j.1 j.2 U * XXu i.1 i.2 k.1 k.2 U) * M i j k U := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Config4 L T → ℝ, B = fun U => ∑ i : Direction L T, ∑ j : Direction L T,
      ∑ k : Direction L T, (Xu j.1 j.2 U * Xu k.1 k.2 U) *
        (-DM i j k U + XS i.1 i.2 U * M i j k U) := ⟨_, rfl⟩
  have cA : Continuous A := by
    rw [hA]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun k _ =>
        (((cd i j).mul (cu k)).add ((cu j).mul (cd i k))).mul (cM i j k)
  have cB : Continuous B := by
    rw [hB]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun k _ =>
        ((cu j).mul (cu k)).mul ((cD i j k).neg.add ((cs i).mul (cM i j k)))
  have swap : ∫ U, A U * Real.exp (-S U) ∂configHaar4 L T =
      ∫ U, B U * Real.exp (-S U) ∂configHaar4 L T := by
    rw [hA, hB]
    refine (integral_triple_sum (S := S) cw _ fun i j k =>
      (((cd i j).mul (cu k)).add ((cu j).mul (cd i k))).mul (cM i j k)).trans (Eq.trans ?_
        (integral_triple_sum (S := S) cw _ fun i j k =>
          ((cu j).mul (cu k)).mul ((cD i j k).neg.add ((cs i).mul (cM i j k)))).symm)
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => parts i j k
  obtain ⟨R, hR⟩ : ∃ R : Config4 L T → ℝ, R = fun U => correctedCurvature
      (fun i j => (XXS j.1 j.2 i.1 i.2 U + XXS i.1 i.2 j.1 j.2 U) / 2) (fun i => XS i.1 i.2 U)
      (fun i j k => M i j k U) (fun i j k => DM i j k U) (fun i => Xu i.1 i.2 U) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Config4 L T → ℝ, Q = fun U =>
      (∑ e : Link4 L T, ∑ a : Fin 3, ∑ e' : Link4 L T, ∑ b : Fin 3,
        ((XXu e' b e a U + XXu e a e' b U) / 2) ^ 2) +
      (2 * (∑ e : Link4 L T, ∑ a : Fin 3, Xu e a U ^ 2) +
        ∑ e : Link4 L T, ∑ a : Fin 3, ∑ e' : Link4 L T, ∑ b : Fin 3,
          ((XXS e' b e a U + XXS e a e' b U) / 2) * Xu e a U * Xu e' b U) := ⟨_, rfl⟩
  have cR : Continuous R := by
    rw [hR]
    unfold correctedCurvature pull twist
    have ct : ∀ i j : Direction L T, Continuous fun U : Config4 L T =>
        if i.1 = j.1 then 2 * ∑ c : Fin 3, su2Eps i.2 j.2 c * Xu (i.1, c).1 (i.1, c).2 U else 0 := by
      intro i j
      have hc : ∀ c : Fin 3, Continuous fun U : Config4 L T =>
          su2Eps i.2 j.2 c * Xu (i.1, c).1 (i.1, c).2 U := fun c => continuous_const.mul (cu (i.1, c))
      have hs : Continuous fun U : Config4 L T =>
          ∑ c : Fin 3, su2Eps i.2 j.2 c * Xu (i.1, c).1 (i.1, c).2 U :=
        continuous_finsetSum _ fun c _ => hc c
      split_ifs
      · exact continuous_const.mul hs
      · exact continuous_const
    have cp : ∀ i j : Direction L T, Continuous fun U : Config4 L T =>
        ∑ k : Direction L T, M i j k U * Xu k.1 k.2 U := fun i j =>
      continuous_finsetSum _ fun k _ => (cM i j k).mul (cu k)
    exact ((((continuous_const.mul (continuous_finsetSum _ fun i _ => (cu i).pow 2)).add
      (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        ((((ch j i).add (ch i j)).div_const 2).mul (cu i)).mul (cu j))).add
      (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        continuous_finsetSum _ fun k _ =>
          (((cD i j k).sub ((cs i).mul (cM i j k))).mul (cu j)).mul (cu k))).add
      (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (ct i j).mul (cp i j))).sub
      (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        (((cp i j).add (cp j i)).div_const 2).pow 2)
  have cQ : Continuous Q := by
    rw [hQ]
    exact (continuous_finsetSum _ fun e _ => continuous_finsetSum _ fun a _ =>
      continuous_finsetSum _ fun e' _ => continuous_finsetSum _ fun b _ =>
        (((cd (e', b) (e, a)).add (cd (e, a) (e', b))).div_const 2).pow 2).add
      ((continuous_const.mul (continuous_finsetSum _ fun e _ => continuous_finsetSum _ fun a _ =>
        (cu (e, a)).pow 2)).add (continuous_finsetSum _ fun e _ => continuous_finsetSum _ fun a _ =>
          continuous_finsetSum _ fun e' _ => continuous_finsetSum _ fun b _ =>
            ((((ch (e', b) (e, a)).add (ch (e, a) (e', b))).div_const 2).mul (cu (e, a))).mul
              (cu (e', b))))
  obtain ⟨T2, hT⟩ : ∃ T2 : Config4 L T → ℝ, T2 = fun U => ∑ i : Direction L T, ∑ j : Direction L T,
      ((XXu j.1 j.2 i.1 i.2 U + XXu i.1 i.2 j.1 j.2 U) / 2 +
        (pull (fun i j k => M i j k U) (fun i => Xu i.1 i.2 U) i j +
          pull (fun i j k => M i j k U) (fun i => Xu i.1 i.2 U) j i) / 2) ^ 2 := ⟨_, rfl⟩
  have point : ∀ U, Q U - R U + A U - B U = T2 U := by
    intro U
    have flat2 : ∀ f : Link4 L T → Fin 3 → Link4 L T → Fin 3 → ℝ,
        ∑ e, ∑ a, ∑ e', ∑ b, f e a e' b = ∑ i : Direction L T, ∑ j : Direction L T, f i.1 i.2 j.1 j.2 := by
      intro f
      rw [Fintype.sum_prod_type (f := fun i : Direction L T => ∑ j : Direction L T, f i.1 i.2 j.1 j.2)]
      exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ =>
        (Fintype.sum_prod_type (f := fun j : Direction L T => f e a j.1 j.2)).symm
    have flat1 : ∑ e : Link4 L T, ∑ a : Fin 3, Xu e a U ^ 2 = ∑ i : Direction L T, Xu i.1 i.2 U ^ 2 :=
      (Fintype.sum_prod_type (f := fun i : Direction L T => Xu i.1 i.2 U ^ 2)).symm
    obtain ⟨D, hD⟩ : ∃ D : Direction L T → Direction L T → ℝ,
        D = fun i j => XXu i.1 i.2 j.1 j.2 U := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v : Direction L T → ℝ, v = fun i => Xu i.1 i.2 U := ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m : Direction L T → Direction L T → Direction L T → ℝ,
        m = fun i j k => M i j k U := ⟨_, rfl⟩
    have comm : ∀ i j, D i j - D j i = twist v i j := by
      rintro ⟨e', b⟩ ⟨e, a⟩
      rw [hD, hv]
      unfold twist
      dsimp only
      rw [hu_comm e a e' b U]
      by_cases h : e' = e
      · subst h; simp
      · simp [h]
    have symm : ∀ i j k, m i j k = m i k j := fun i j k => by rw [hm]; exact hsym i j k U
    have eA : A U = 2 * ∑ i, ∑ j, D i j * pull m v i j := by
      have e1 : ∀ i, ∑ j, ∑ k, v j * D i k * m i j k = ∑ j, ∑ k, D i j * v k * m i j k := fun i => by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by
          rw [symm i j k]; ring
      have e2 : A U = ∑ i, (∑ j, ∑ k, D i j * v k * m i j k + ∑ j, ∑ k, v j * D i k * m i j k) := by
        rw [hA, hD, hv, hm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [e2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [e1 i, Finset.mul_sum]
      have e3 : ∀ j, ∑ k, D i j * v k * m i j k = D i j * pull m v i j := fun j => by
        unfold pull; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      simp_rw [e3]
      rw [← Finset.mul_sum]; ring
    have eQ : Q U - R U - B U = ∑ i, ∑ j, ((D j i + D i j) / 2) ^ 2 -
        ∑ i, ∑ j, twist v i j * pull m v i j +
          ∑ i, ∑ j, ((pull m v i j + pull m v j i) / 2) ^ 2 := by
      rw [hQ, hR, hB]
      dsimp only
      rw [flat2 (fun e a e' b => ((XXu e' b e a U + XXu e a e' b U) / 2) ^ 2),
        flat2 (fun e a e' b => ((XXS e' b e a U + XXS e a e' b U) / 2) * Xu e a U * Xu e' b U), flat1]
      unfold correctedCurvature
      have e4 : ∑ i : Direction L T, ∑ j : Direction L T, ∑ k : Direction L T,
          (DM i j k U - XS i.1 i.2 U * M i j k U) * Xu j.1 j.2 U * Xu k.1 k.2 U =
          -∑ i : Direction L T, ∑ j : Direction L T, ∑ k : Direction L T,
            (Xu j.1 j.2 U * Xu k.1 k.2 U) * (-DM i j k U + XS i.1 i.2 U * M i j k U) := by
        simp_rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => by ring
      rw [e4, hD, hv, hm]
      ring
    have flip : ∀ f : Direction L T → Direction L T → ℝ, ∑ i, ∑ j, f i j = ∑ i, ∑ j, f j i :=
      fun f => Finset.sum_comm
    have total : Q U - R U + A U - B U =
        ∑ i, ∑ j, ((D j i + D i j) / 2 + (pull m v i j + pull m v j i) / 2) ^ 2 := by
      have e5 : Q U - R U + A U - B U = (Q U - R U - B U) + A U := by ring
      have e6 : ∑ i, ∑ j, ((D j i + D i j) / 2 + (pull m v i j + pull m v j i) / 2) ^ 2 =
          ∑ i, ∑ j, ((D j i + D i j) / 2) ^ 2 + ∑ i, ∑ j, ((pull m v i j + pull m v j i) / 2) ^ 2 +
            ∑ i, ∑ j, (D j i + D i j) / 2 * (pull m v i j + pull m v j i) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have e7 : ∑ i, ∑ j, (D j i + D i j) / 2 * (pull m v i j + pull m v j i) =
          ∑ i, ∑ j, (D j i + D i j) * pull m v i j := by
        have h1 : ∑ i, ∑ j, (D j i + D i j) / 2 * (pull m v i j + pull m v j i) =
            ∑ i, ∑ j, (D j i + D i j) / 2 * pull m v i j +
              ∑ i, ∑ j, (D j i + D i j) / 2 * pull m v j i := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [h1, flip fun i j => (D j i + D i j) / 2 * pull m v j i, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have e8 : ∑ i, ∑ j, (D j i + D i j) * pull m v i j =
          2 * ∑ i, ∑ j, D i j * pull m v i j - ∑ i, ∑ j, twist v i j * pull m v i j := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [← comm i j]; ring
      rw [e5, eQ, eA, e6, e7, e8]; ring
    rw [total, hT, hD, hv, hm]
  have split : ∫ U, (Q U - R U + A U - B U) * Real.exp (-S U) ∂configHaar4 L T =
      ∫ U, Q U * Real.exp (-S U) ∂configHaar4 L T - ∫ U, R U * Real.exp (-S U) ∂configHaar4 L T +
        ∫ U, A U * Real.exp (-S U) ∂configHaar4 L T - ∫ U, B U * Real.exp (-S U) ∂configHaar4 L T := by
    have iQ : Integrable (fun U => Q U * Real.exp (-S U)) (configHaar4 L T) :=
      integrable_of_continuous (cQ.mul cw)
    have iR : Integrable (fun U => R U * Real.exp (-S U)) (configHaar4 L T) :=
      integrable_of_continuous (cR.mul cw)
    have iA : Integrable (fun U => A U * Real.exp (-S U)) (configHaar4 L T) :=
      integrable_of_continuous (cA.mul cw)
    have iB : Integrable (fun U => B U * Real.exp (-S U)) (configHaar4 L T) :=
      integrable_of_continuous (cB.mul cw)
    have i1 : Integrable (fun U => Q U * Real.exp (-S U) - R U * Real.exp (-S U)) (configHaar4 L T) :=
      iQ.sub iR
    have i2 : Integrable (fun U => Q U * Real.exp (-S U) - R U * Real.exp (-S U) +
        A U * Real.exp (-S U)) (configHaar4 L T) := i1.add iA
    rw [← integral_sub iQ iR, ← integral_add i1 iA, ← integral_sub i2 iB]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only
    ring
  have goal1 : ∫ U, Q U * Real.exp (-S U) ∂configHaar4 L T =
      ∫ U, (R U + T2 U) * Real.exp (-S U) ∂configHaar4 L T := by
    have e9 : ∀ U, (R U + T2 U) * Real.exp (-S U) =
        R U * Real.exp (-S U) + (Q U - R U + A U - B U) * Real.exp (-S U) := fun U => by
      rw [point U]; ring
    have j1 : Integrable (fun U => R U * Real.exp (-S U)) (configHaar4 L T) :=
      integrable_of_continuous (cR.mul cw)
    have j2 : Integrable (fun U => (Q U - R U + A U - B U) * Real.exp (-S U)) (configHaar4 L T) :=
      integrable_of_continuous ((((cQ.sub cR).add cA).sub cB).mul cw)
    simp_rw [e9]
    rw [integral_add j1 j2, split, swap]
    ring
  rw [hR, hQ, hT] at goal1
  exact goal1

theorem noise_cancelled_curvature
    {S : Config4 L T → ℝ} {XS : Link4 L T → Fin 3 → Config4 L T → ℝ}
    {XXS : Link4 L T → Fin 3 → Link4 L T → Fin 3 → Config4 L T → ℝ}
    (hS : ∀ e a, HasLinkLeftDeriv e a S (XS e a))
    (hXS : ∀ e a e' b, HasLinkLeftDeriv e' b (XS e a) (XXS e' b e a))
    (hS_comm : ∀ e a e' b U, XXS e' b e a U - XXS e a e' b U =
      if e' = e then 2 * ∑ c : Fin 3, su2Eps b a c * XS e c U else 0)
    {u : Config4 L T → ℝ} {Xu : Link4 L T → Fin 3 → Config4 L T → ℝ}
    {XXu : Link4 L T → Fin 3 → Link4 L T → Fin 3 → Config4 L T → ℝ}
    {XXXu : Link4 L T → Fin 3 → Link4 L T → Fin 3 → Link4 L T → Fin 3 → Config4 L T → ℝ}
    (hu : ∀ e a, HasLinkLeftDeriv e a u (Xu e a))
    (hXu : ∀ e a e' b, HasLinkLeftDeriv e' b (Xu e a) (XXu e' b e a))
    (hXXu : ∀ e a e' b e'' c, HasLinkLeftDeriv e'' c (XXu e' b e a) (XXXu e'' c e' b e a))
    (hu_comm : ∀ e a e' b U, XXu e' b e a U - XXu e a e' b U =
      if e' = e then 2 * ∑ c : Fin 3, su2Eps b a c * Xu e c U else 0)
    (hXu_comm : ∀ e a e' b e'' c U, XXXu e'' c e' b e a U - XXXu e' b e'' c e a U =
      if e'' = e' then 2 * ∑ d : Fin 3, su2Eps c b d * XXu e' d e a U else 0)
    {M DM : Direction L T → Direction L T → Direction L T → Config4 L T → ℝ}
    (hM : ∀ i j k, HasLinkLeftDeriv i.1 i.2 (M i j k) (DM i j k))
    (hsym : ∀ i j k U, M i j k U = M i k j U) :
    ∫ U, correctedCurvature
        (fun i j => (XXS j.1 j.2 i.1 i.2 U + XXS i.1 i.2 j.1 j.2 U) / 2) (fun i => XS i.1 i.2 U)
        (fun i j k => M i j k U) (fun i j k => DM i j k U) (fun i => Xu i.1 i.2 U) *
          Real.exp (-S U) ∂configHaar4 L T ≤
      ∫ U, (∑ e, ∑ a, (-XXu e a e a U + XS e a U * Xu e a U)) ^ 2 * Real.exp (-S U)
        ∂configHaar4 L T := by
  rw [noise_cancelled_identity hS hXS hS_comm hu hXu hXXu hu_comm hXu_comm hM hsym]
  have cw : Continuous fun U => Real.exp (-S U) :=
    Real.continuous_exp.comp (hS (default : Link4 L T) 0).1.neg
  have cR : Continuous fun U => correctedCurvature
      (fun i j => (XXS j.1 j.2 i.1 i.2 U + XXS i.1 i.2 j.1 j.2 U) / 2) (fun i => XS i.1 i.2 U)
      (fun i j k => M i j k U) (fun i j k => DM i j k U) (fun i => Xu i.1 i.2 U) :=
    continuous_corrected (fun i j => (((hXS i.1 i.2 j.1 j.2).2.1.add (hXS j.1 j.2 i.1 i.2).2.1).div_const 2))
      (fun i => (hS i.1 i.2).2.1) (fun i j k => (hM i j k).1) (fun i j k => (hM i j k).2.1)
      fun i => (hu i.1 i.2).2.1
  have cp : ∀ i j : Direction L T, Continuous fun U =>
      pull (fun i j k => M i j k U) (fun i => Xu i.1 i.2 U) i j := fun i j =>
    continuous_finsetSum _ fun k _ => (hM i j k).1.mul (hu k.1 k.2).2.1
  refine integral_mono (integrable_of_continuous (cR.mul cw)) (integrable_of_continuous
    ((cR.add (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((((hXu i.1 i.2 j.1 j.2).2.1.add (hXu j.1 j.2 i.1 i.2).2.1).div_const 2).add
        (((cp i j).add (cp j i)).div_const 2)).pow 2)).mul cw)) fun U => ?_
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _)) (Real.exp_pos _).le

lemma dirichlet_form
    {S : Config4 L T → ℝ} {XS : Link4 L T → Fin 3 → Config4 L T → ℝ}
    (hS : ∀ e a, HasLinkLeftDeriv e a S (XS e a))
    {G : Config4 L T → ℝ} {XG : Link4 L T → Fin 3 → Config4 L T → ℝ}
    (hG : ∀ e a, HasLinkLeftDeriv e a G (XG e a))
    {Xu : Link4 L T → Fin 3 → Config4 L T → ℝ} {DXu : Link4 L T → Fin 3 → Config4 L T → ℝ}
    (hXu : ∀ e a, HasLinkLeftDeriv e a (Xu e a) (DXu e a)) :
    ∫ U, G U * (∑ e, ∑ a, (-DXu e a U + XS e a U * Xu e a U)) * Real.exp (-S U) ∂configHaar4 L T =
      ∫ U, (∑ e, ∑ a, XG e a U * Xu e a U) * Real.exp (-S U) ∂configHaar4 L T := by
  have cw : Continuous fun U => Real.exp (-S U) :=
    Real.continuous_exp.comp (hS (default : Link4 L T) 0).1.neg
  have e1 : ∀ U, G U * (∑ e, ∑ a, (-DXu e a U + XS e a U * Xu e a U)) * Real.exp (-S U) =
      ∑ i : Direction L T, G U * (-DXu i.1 i.2 U + XS i.1 i.2 U * Xu i.1 i.2 U) * Real.exp (-S U) := by
    intro U
    rw [← Fintype.sum_prod_type (f := fun i : Direction L T =>
      -DXu i.1 i.2 U + XS i.1 i.2 U * Xu i.1 i.2 U), Finset.mul_sum, Finset.sum_mul]
  have e2 : ∀ U, (∑ e, ∑ a, XG e a U * Xu e a U) * Real.exp (-S U) =
      ∑ i : Direction L T, XG i.1 i.2 U * Xu i.1 i.2 U * Real.exp (-S U) := by
    intro U
    rw [← Fintype.sum_prod_type (f := fun i : Direction L T => XG i.1 i.2 U * Xu i.1 i.2 U),
      Finset.sum_mul]
  simp_rw [e1, e2]
  rw [integral_sum_continuous (fun (i : Direction L T) U =>
      G U * (-DXu i.1 i.2 U + XS i.1 i.2 U * Xu i.1 i.2 U) * Real.exp (-S U)) fun i =>
        ((hG i.1 i.2).1.mul ((hXu i.1 i.2).2.1.neg.add ((hS i.1 i.2).2.1.mul (hXu i.1 i.2).1))).mul cw,
    integral_sum_continuous (fun (i : Direction L T) U =>
      XG i.1 i.2 U * Xu i.1 i.2 U * Real.exp (-S U)) fun i =>
        ((hG i.1 i.2).2.1.mul (hXu i.1 i.2).1).mul cw]
  exact Finset.sum_congr rfl fun i _ =>
    (configHaar4_ibp_boltzmann i.1 i.2 (hG i.1 i.2) (hXu i.1 i.2) (hS i.1 i.2)).symm

theorem gap_of_energy
    {S : Config4 L T → ℝ} {XS : Link4 L T → Fin 3 → Config4 L T → ℝ}
    (hS : ∀ e a, HasLinkLeftDeriv e a S (XS e a))
    {u : Config4 L T → ℝ} {Xu : Link4 L T → Fin 3 → Config4 L T → ℝ}
    {XXu : Link4 L T → Fin 3 → Link4 L T → Fin 3 → Config4 L T → ℝ}
    (hu : ∀ e a, HasLinkLeftDeriv e a u (Xu e a))
    (hXu : ∀ e a e' b, HasLinkLeftDeriv e' b (Xu e a) (XXu e' b e a))
    {F : Config4 L T → ℝ} {XF : Link4 L T → Fin 3 → Config4 L T → ℝ}
    (hF : ∀ e a, HasLinkLeftDeriv e a F (XF e a)) {m ρ : ℝ} (hρ : 0 < ρ)
    (poisson : ∀ U, ∑ e, ∑ a, (-XXu e a e a U + XS e a U * Xu e a U) = F U - m)
    (energy : ρ * ∫ U, (∑ e, ∑ a, Xu e a U ^ 2) * Real.exp (-S U) ∂configHaar4 L T ≤
      ∫ U, (∑ e, ∑ a, (-XXu e a e a U + XS e a U * Xu e a U)) ^ 2 * Real.exp (-S U)
        ∂configHaar4 L T) :
    ∫ U, (F U - m) ^ 2 * Real.exp (-S U) ∂configHaar4 L T ≤
      (1 / ρ) * ∫ U, (∑ e, ∑ a, XF e a U ^ 2) * Real.exp (-S U) ∂configHaar4 L T := by
  have cw : Continuous fun U => Real.exp (-S U) :=
    Real.continuous_exp.comp (hS (default : Link4 L T) 0).1.neg
  have h1 := energy
  have hG : ∀ e a, HasLinkLeftDeriv e a (fun U => F U - m) (XF e a) := fun e a =>
    ⟨(hF e a).1.sub continuous_const, (hF e a).2.1, fun U t => ((hF e a).2.2 U t).sub_const m⟩
  have h2 := dirichlet_form hS hG fun e a => hXu e a e a
  simp_rw [poisson] at h1 h2
  have h3 : ∫ U, (F U - m) ^ 2 * Real.exp (-S U) ∂configHaar4 L T =
      ∫ U, (∑ e, ∑ a, XF e a U * Xu e a U) * Real.exp (-S U) ∂configHaar4 L T := by
    rw [← h2]; exact integral_congr_ae (Eventually.of_forall fun U => by dsimp only; ring)
  obtain ⟨a1, ha1⟩ : ∃ a1 : Config4 L T → ℝ, a1 = fun U => ∑ e, ∑ a, XF e a U ^ 2 := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ a2 : Config4 L T → ℝ, a2 = fun U => ∑ e, ∑ a, Xu e a U ^ 2 := ⟨_, rfl⟩
  have c1 : Continuous a1 := by
    rw [ha1]; exact continuous_finsetSum _ fun e _ => continuous_finsetSum _ fun a _ =>
      (hF e a).2.1.pow 2
  have c2 : Continuous a2 := by
    rw [ha2]; exact continuous_finsetSum _ fun e _ => continuous_finsetSum _ fun a _ =>
      (hu e a).2.1.pow 2
  have i1 : Integrable (fun U => 1 / (2 * ρ) * (a1 U * Real.exp (-S U))) (configHaar4 L T) :=
    integrable_of_continuous (continuous_const.mul (c1.mul cw))
  have i2 : Integrable (fun U => ρ / 2 * (a2 U * Real.exp (-S U))) (configHaar4 L T) :=
    integrable_of_continuous (continuous_const.mul (c2.mul cw))
  have i3 : Integrable (fun U => (∑ e, ∑ a, XF e a U * Xu e a U) * Real.exp (-S U)) (configHaar4 L T) :=
    integrable_of_continuous ((continuous_finsetSum _ fun e _ => continuous_finsetSum _ fun a _ =>
      (hF e a).2.1.mul (hu e a).2.1).mul cw)
  have point : ∀ U, (∑ e, ∑ a, XF e a U * Xu e a U) * Real.exp (-S U) ≤
      1 / (2 * ρ) * (a1 U * Real.exp (-S U)) + ρ / 2 * (a2 U * Real.exp (-S U)) := by
    intro U
    have h : ∑ e, ∑ a, XF e a U * Xu e a U ≤ 1 / (2 * ρ) * a1 U + ρ / 2 * a2 U := by
      rw [ha1, ha2]
      dsimp only
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun e _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      have h0 : 1 / (2 * ρ) * XF e a U ^ 2 + ρ / 2 * Xu e a U ^ 2 - XF e a U * Xu e a U =
          (XF e a U - ρ * Xu e a U) ^ 2 / (2 * ρ) := by field_simp; ring
      have h5 : 0 ≤ (XF e a U - ρ * Xu e a U) ^ 2 / (2 * ρ) := by positivity
      linarith
    calc _ ≤ (1 / (2 * ρ) * a1 U + ρ / 2 * a2 U) * Real.exp (-S U) :=
          mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
      _ = _ := by ring
  have h4 := integral_mono i3 (i1.add i2) point
  have h5 : ∫ U, (1 / (2 * ρ) * (a1 U * Real.exp (-S U)) + ρ / 2 * (a2 U * Real.exp (-S U)))
      ∂configHaar4 L T = 1 / (2 * ρ) * ∫ U, a1 U * Real.exp (-S U) ∂configHaar4 L T +
        ρ / 2 * ∫ U, a2 U * Real.exp (-S U) ∂configHaar4 L T := by
    rw [integral_add i1 i2, integral_const_mul, integral_const_mul]
  have h6 : ∫ U, (∑ e, ∑ a, XF e a U * Xu e a U) * Real.exp (-S U) ∂configHaar4 L T ≤
      1 / (2 * ρ) * ∫ U, a1 U * Real.exp (-S U) ∂configHaar4 L T +
        ρ / 2 * ∫ U, a2 U * Real.exp (-S U) ∂configHaar4 L T := by
    rw [← h5]; exact h4
  have h7 : ρ * ∫ U, a2 U * Real.exp (-S U) ∂configHaar4 L T ≤
      ∫ U, (F U - m) ^ 2 * Real.exp (-S U) ∂configHaar4 L T := by
    rw [ha2]; exact h1
  have h8 : 1 / ρ * ∫ U, a1 U * Real.exp (-S U) ∂configHaar4 L T =
      2 * (1 / (2 * ρ) * ∫ U, a1 U * Real.exp (-S U) ∂configHaar4 L T) := by field_simp
  have goal1 : ∫ U, (F U - m) ^ 2 * Real.exp (-S U) ∂configHaar4 L T ≤
      1 / ρ * ∫ U, a1 U * Real.exp (-S U) ∂configHaar4 L T := by
    rw [h8]; rw [h3] at h7 ⊢; linarith
  rw [ha1] at goal1
  exact goal1

theorem corrected_gap
    {S : Config4 L T → ℝ} {XS : Link4 L T → Fin 3 → Config4 L T → ℝ}
    {XXS : Link4 L T → Fin 3 → Link4 L T → Fin 3 → Config4 L T → ℝ}
    (hS : ∀ e a, HasLinkLeftDeriv e a S (XS e a))
    (hXS : ∀ e a e' b, HasLinkLeftDeriv e' b (XS e a) (XXS e' b e a))
    (hS_comm : ∀ e a e' b U, XXS e' b e a U - XXS e a e' b U =
      if e' = e then 2 * ∑ c : Fin 3, su2Eps b a c * XS e c U else 0)
    {u : Config4 L T → ℝ} {Xu : Link4 L T → Fin 3 → Config4 L T → ℝ}
    {XXu : Link4 L T → Fin 3 → Link4 L T → Fin 3 → Config4 L T → ℝ}
    {XXXu : Link4 L T → Fin 3 → Link4 L T → Fin 3 → Link4 L T → Fin 3 → Config4 L T → ℝ}
    (hu : ∀ e a, HasLinkLeftDeriv e a u (Xu e a))
    (hXu : ∀ e a e' b, HasLinkLeftDeriv e' b (Xu e a) (XXu e' b e a))
    (hXXu : ∀ e a e' b e'' c, HasLinkLeftDeriv e'' c (XXu e' b e a) (XXXu e'' c e' b e a))
    (hu_comm : ∀ e a e' b U, XXu e' b e a U - XXu e a e' b U =
      if e' = e then 2 * ∑ c : Fin 3, su2Eps b a c * Xu e c U else 0)
    (hXu_comm : ∀ e a e' b e'' c U, XXXu e'' c e' b e a U - XXXu e' b e'' c e a U =
      if e'' = e' then 2 * ∑ d : Fin 3, su2Eps c b d * XXu e' d e a U else 0)
    {M DM : Direction L T → Direction L T → Direction L T → Config4 L T → ℝ}
    (hM : ∀ i j k, HasLinkLeftDeriv i.1 i.2 (M i j k) (DM i j k))
    (hsym : ∀ i j k U, M i j k U = M i k j U)
    {F : Config4 L T → ℝ} {XF : Link4 L T → Fin 3 → Config4 L T → ℝ}
    (hF : ∀ e a, HasLinkLeftDeriv e a F (XF e a)) {m ρ : ℝ} (hρ : 0 < ρ)
    (poisson : ∀ U, ∑ e, ∑ a, (-XXu e a e a U + XS e a U * Xu e a U) = F U - m)
    (curved : ρ * ∫ U, (∑ e, ∑ a, Xu e a U ^ 2) * Real.exp (-S U) ∂configHaar4 L T ≤
      ∫ U, correctedCurvature
        (fun i j => (XXS j.1 j.2 i.1 i.2 U + XXS i.1 i.2 j.1 j.2 U) / 2) (fun i => XS i.1 i.2 U)
        (fun i j k => M i j k U) (fun i j k => DM i j k U) (fun i => Xu i.1 i.2 U) *
          Real.exp (-S U) ∂configHaar4 L T) :
    ∫ U, (F U - m) ^ 2 * Real.exp (-S U) ∂configHaar4 L T ≤
      (1 / ρ) * ∫ U, (∑ e, ∑ a, XF e a U ^ 2) * Real.exp (-S U) ∂configHaar4 L T :=
  gap_of_energy hS hu hXu hF hρ poisson (curved.trans
    (noise_cancelled_curvature hS hXS hS_comm hu hXu hXXu hu_comm hXu_comm hM hsym))

end YMMassGap.WeakCoupling
