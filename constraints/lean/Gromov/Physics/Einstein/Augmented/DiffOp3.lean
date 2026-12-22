module

public import Gromov.Physics.Einstein.Augmented.Statement

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix Topology
open Filter Topology Set MeasureTheory Gromov.Targets Gromov.Nash
open Gromov.Physics Gromov.Physics.Einstein

namespace Gromov.Physics.Einstein.Augmented.DiffOp3

variable {n : ℕ} {ι κ μ : Type*}

lemma adj_smoothOn {P : DiffOp3 n ι κ} {U : Set (Vec n)} (hP : P.SmoothOn U) :
    P.adj.SmoothOn U := by
  intro x hx
  obtain ⟨h0, h1, h2, h3⟩ := hP x hx
  refine ⟨fun a b => ?_, fun p a b => ?_, fun p q a b => ?_, fun p q r a b => (h3 r q p b a).neg⟩
  · exact (((h0 b a).sub (ContDiffAt.sum fun i _ => pderiv_contDiffAt i (h1 i b a))).add
      (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
        pderiv_contDiffAt j (pderiv_contDiffAt i (h2 i j b a)))).sub
      (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ContDiffAt.sum fun l _ =>
        pderiv_contDiffAt l (pderiv_contDiffAt j (pderiv_contDiffAt i (h3 i j l b a))))
  · exact (((((h1 p b a).neg.add
      (ContDiffAt.sum fun j _ => pderiv_contDiffAt j (h2 j p b a))).add
      (ContDiffAt.sum fun i _ => pderiv_contDiffAt i (h2 p i b a))).sub
      (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
        pderiv_contDiffAt j (pderiv_contDiffAt i (h3 i j p b a)))).sub
      (ContDiffAt.sum fun i _ => ContDiffAt.sum fun l _ =>
        pderiv_contDiffAt l (pderiv_contDiffAt i (h3 i p l b a)))).sub
      (ContDiffAt.sum fun j _ => ContDiffAt.sum fun l _ =>
        pderiv_contDiffAt l (pderiv_contDiffAt j (h3 p j l b a)))
  · exact (((h2 q p b a).sub
      (ContDiffAt.sum fun i _ => pderiv_contDiffAt i (h3 i q p b a))).sub
      (ContDiffAt.sum fun j _ => pderiv_contDiffAt j (h3 q j p b a))).sub
      (ContDiffAt.sum fun l _ => pderiv_contDiffAt l (h3 q p l b a))

lemma contDiffAt_apply [Fintype ι] [Fintype κ] {P : DiffOp3 n ι κ} {U : Set (Vec n)}
    {u : Vec n → (ι → ℝ)} {x : Vec n}
    (hx : x ∈ U) (hP : P.SmoothOn U) (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (P.apply u) x := by
  obtain ⟨h0, h1, h2, h3⟩ := hP x hx
  refine contDiffAt_pi.mpr fun b => ContDiffAt.sum fun a _ => ?_
  have hua : ContDiffAt ℝ ∞ (fun y => u y a) x := contDiffAt_pi.mp hu a
  exact ((((h0 b a).mul hua).add
    (ContDiffAt.sum fun i _ => (h1 i b a).mul (pderiv_contDiffAt i hua))).add
    (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      (h2 i j b a).mul (pderiv_contDiffAt i (pderiv_contDiffAt j hua)))).add
    (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ContDiffAt.sum fun l _ =>
      (h3 i j l b a).mul (pderiv_contDiffAt i (pderiv_contDiffAt j (pderiv_contDiffAt l hua))))

lemma apply_eq_zero_of_eventuallyEq_zero [Fintype ι] (P : DiffOp3 n ι κ) {u : Vec n → (ι → ℝ)}
    {x : Vec n} (hu : u =ᶠ[𝓝 x] 0) : P.apply u x = 0 := by
  funext b
  unfold apply
  refine Finset.sum_eq_zero fun a _ => ?_
  have hua : (fun y => u y a) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := hu.mono fun y hy => by simp [hy]
  have hd1 : ∀ l, pderiv l (fun y => u y a) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := fun l => by
    filter_upwards [eventually_eventually_nhds.mpr hua] with y hy
    rw [pderiv_congr l hy, pderiv_const]
  have hd2 : ∀ j l, (fun y => pderiv j (fun z => pderiv l (fun w => u w a) z) y) =ᶠ[𝓝 x]
      fun _ => (0 : ℝ) := fun j l => by
    filter_upwards [eventually_eventually_nhds.mpr (hd1 l)] with y hy
    rw [pderiv_congr j hy, pderiv_const]
  have hd3 : ∀ i j l, pderiv i (fun y => pderiv j (fun z => pderiv l (fun w => u w a) z) y) x = 0 :=
    fun i j l => by rw [pderiv_congr i (hd2 j l), pderiv_const]
  simp [hua.self_of_nhds, fun i => (hd1 i).self_of_nhds, fun i j => (hd2 i j).self_of_nhds, hd3]

lemma apply_off_closed [Fintype ι] (P : DiffOp3 n ι κ) {K : Set (Vec n)} (hK : IsClosed K)
    {u : Vec n → (ι → ℝ)} (hu : ∀ x ∉ K, u x = 0) :
    ∀ x ∉ K, P.apply u x = 0 := fun _ hx =>
  P.apply_eq_zero_of_eventuallyEq_zero
    (Filter.eventually_of_mem (hK.isOpen_compl.mem_nhds hx) hu)

private lemma pderiv3_mul_expand {U : Set (Vec n)} (hU : IsOpen U) {c w : Vec n → ℝ}
    {x : Vec n} (hx : x ∈ U)
    (hc : ∀ y ∈ U, ContDiffAt ℝ ∞ c y) (hw : ∀ y ∈ U, ContDiffAt ℝ ∞ w y) (i j l : Fin n) :
    pderiv l (fun y => pderiv j (fun z => pderiv i (fun t => c t * w t) z) y) x =
      pderiv l (fun y => pderiv j (fun z => pderiv i c z) y) x * w x +
      pderiv j (fun y => pderiv i c y) x * pderiv l w x +
      pderiv l (fun y => pderiv i c y) x * pderiv j w x +
      pderiv i c x * pderiv l (fun y => pderiv j w y) x +
      pderiv l (fun y => pderiv j c y) x * pderiv i w x +
      pderiv j c x * pderiv l (fun y => pderiv i w y) x +
      pderiv l c x * pderiv j (fun y => pderiv i w y) x +
      c x * pderiv l (fun y => pderiv j (fun z => pderiv i w z) y) x := by
  have h1_ev : pderiv i (fun t => c t * w t) =ᶠ[𝓝 x]
      fun z => pderiv i c z * w z + c z * pderiv i w z := by
    filter_upwards [hU.mem_nhds hx] with z hz
    exact pderiv_mul i ((hc z hz).differentiableAt (by simp)) ((hw z hz).differentiableAt (by simp))
  have h2_ev : (fun y => pderiv j (fun z => pderiv i (fun t => c t * w t) z) y) =ᶠ[𝓝 x]
      fun y =>
        (pderiv j (fun z => pderiv i c z) y * w y + pderiv i c y * pderiv j w y) +
        (pderiv j c y * pderiv i w y + c y * pderiv j (fun z => pderiv i w z) y) := by
    filter_upwards [hU.mem_nhds hx, eventually_eventually_nhds.mpr h1_ev] with y hy h1y
    have hcy := hc y hy
    have hwy := hw y hy
    rw [pderiv_congr j h1y,
      pderiv_add j
        (((pderiv_contDiffAt i hcy).mul hwy).differentiableAt (by simp))
        ((hcy.mul (pderiv_contDiffAt i hwy)).differentiableAt (by simp)),
      pderiv_mul j ((pderiv_contDiffAt i hcy).differentiableAt (by simp)) (hwy.differentiableAt (by simp)),
      pderiv_mul j (hcy.differentiableAt (by simp)) ((pderiv_contDiffAt i hwy).differentiableAt (by simp))]
  have hcx := hc x hx
  have hwx := hw x hx
  have hA1 : ContDiffAt ℝ ∞ (fun y => pderiv j (fun z => pderiv i c z) y) x :=
    pderiv_contDiffAt j (pderiv_contDiffAt i hcx)
  have hA2 : ContDiffAt ℝ ∞ (fun y => pderiv i c y) x := pderiv_contDiffAt i hcx
  have hA3 : ContDiffAt ℝ ∞ (fun y => pderiv j c y) x := pderiv_contDiffAt j hcx
  have hB1 : ContDiffAt ℝ ∞ (fun y => pderiv j w y) x := pderiv_contDiffAt j hwx
  have hB2 : ContDiffAt ℝ ∞ (fun y => pderiv i w y) x := pderiv_contDiffAt i hwx
  have hB3 : ContDiffAt ℝ ∞ (fun y => pderiv j (fun z => pderiv i w z) y) x :=
    pderiv_contDiffAt j (pderiv_contDiffAt i hwx)
  rw [pderiv_congr l h2_ev,
    pderiv_add l
      (((hA1.mul hwx).add (hA2.mul hB1)).differentiableAt (by simp))
      (((hA3.mul hB2).add (hcx.mul hB3)).differentiableAt (by simp)),
    pderiv_add l ((hA1.mul hwx).differentiableAt (by simp)) ((hA2.mul hB1).differentiableAt (by simp)),
    pderiv_add l ((hA3.mul hB2).differentiableAt (by simp)) ((hcx.mul hB3).differentiableAt (by simp)),
    pderiv_mul l (hA1.differentiableAt (by simp)) (hwx.differentiableAt (by simp)),
    pderiv_mul l (hA2.differentiableAt (by simp)) (hB1.differentiableAt (by simp)),
    pderiv_mul l (hA3.differentiableAt (by simp)) (hB2.differentiableAt (by simp)),
    pderiv_mul l (hcx.differentiableAt (by simp)) (hB3.differentiableAt (by simp))]
  ring

set_option maxHeartbeats 800000 in

theorem adj_integral_on [Fintype ι] [Fintype κ] {P : DiffOp3 n ι κ} {U : Set (Vec n)}
    (hU : IsOpen U) (hP : P.SmoothOn U) {v : Vec n → (ι → ℝ)} {w : Vec n → (κ → ℝ)}
    (hv : ContDiff ℝ ∞ v) (hcs : HasCompactSupport v) (hsupp : tsupport v ⊆ U)
    (hw : ∀ x ∈ U, ContDiffAt ℝ ∞ w x) :
    ∫ x : Vec n, ∑ b : κ, P.apply v x b * w x b =
      ∫ x : Vec n, ∑ a : ι, v x a * P.adj.apply w x a := by
  have hva : ∀ a, ContDiff ℝ ∞ (fun y => v y a) := fun a => contDiff_pi.mp hv a
  have hcs_a : ∀ a, HasCompactSupport (fun y => v y a) := fun a =>
    HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => by
      by_contra hnot; exact hx (congrFun (image_eq_zero_of_notMem_tsupport hnot) a)
  have hsupp_a : ∀ a, tsupport (fun y => v y a) ⊆ U := fun a =>
    (closure_mono (s := Function.support (fun y => v y a)) (t := Function.support v)
      fun y hy h0 => hy (congrFun h0 a)).trans hsupp
  have hwb : ∀ b, ∀ x ∈ U, ContDiffAt ℝ ∞ (fun y => w y b) x := fun b x hx =>
    contDiffAt_pi.mp (hw x hx) b
  have hint_prod : ∀ {f g : Vec n → ℝ}, (∀ x ∈ U, ContDiffAt ℝ ∞ f x) →
      ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      Integrable (fun x => f x * g x) volume := fun hf hg hcg hsg =>
    (contDiff_mul_of_tsupport_subset hU hf hg hsg).continuous.integrable_of_hasCompactSupport hcg.mul_left

  have hpair : ∀ (b : κ) (a : ι),
      ∫ x : Vec n,
        (P.c0 x b a * v x a +
         ∑ i : Fin n, P.c1 i x b a * pderiv i (fun y => v y a) x +
         ∑ i : Fin n, ∑ j : Fin n, P.c2 i j x b a *
           pderiv i (fun y => pderiv j (fun z => v z a) y) x +
         ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, P.c3 i j l x b a *
           pderiv i (fun y => pderiv j (fun z => pderiv l (fun t => v t a) z) y) x) * w x b =
      ∫ x : Vec n,
        v x a *
        (P.adj.c0 x a b * w x b +
         ∑ p : Fin n, P.adj.c1 p x a b * pderiv p (fun y => w y b) x +
         ∑ p : Fin n, ∑ q : Fin n, P.adj.c2 p q x a b *
           pderiv p (fun y => pderiv q (fun z => w z b) y) x +
         ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, P.adj.c3 p q r x a b *
           pderiv p (fun y => pderiv q (fun z => pderiv r (fun t => w t b) z) y) x) := by
    intro b a
    have hc0 : ∀ x ∈ U, ContDiffAt ℝ ∞ (fun y => P.c0 y b a) x := fun x hx => (hP x hx).1 b a
    have hc1 : ∀ i, ∀ x ∈ U, ContDiffAt ℝ ∞ (fun y => P.c1 i y b a) x := fun i x hx => (hP x hx).2.1 i b a
    have hc2 : ∀ i j, ∀ x ∈ U, ContDiffAt ℝ ∞ (fun y => P.c2 i j y b a) x := fun i j x hx => (hP x hx).2.2.1 i j b a
    have hc3 : ∀ i j l, ∀ x ∈ U, ContDiffAt ℝ ∞ (fun y => P.c3 i j l y b a) x := fun i j l x hx => (hP x hx).2.2.2 i j l b a

    have hterm1 : ∀ i : Fin n,
        ∫ x : Vec n, P.c1 i x b a * pderiv i (fun y => v y a) x * w x b =
        ∫ x : Vec n, v x a * (-pderiv i (fun y => P.c1 i y b a) x * w x b -
          P.c1 i x b a * pderiv i (fun y => w y b) x) := fun i => by
      have hre : (fun x => P.c1 i x b a * pderiv i (fun y => v y a) x * w x b) =
          fun x => (P.c1 i x b a * w x b) * pderiv i (fun y => v y a) x := funext fun _ => by ring
      rw [hre, integral_mul_pderiv_eq_neg_on hU (fun x hx => (hc1 i x hx).mul (hwb b x hx))
        (hva a) (hcs_a a) (hsupp_a a) i, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      by_cases hx : x ∈ U
      · rw [pderiv_mul i ((hc1 i x hx).differentiableAt (by simp))
          ((hwb b x hx).differentiableAt (by simp))]; ring
      · have hv0 : v x a = 0 :=
          image_eq_zero_of_notMem_tsupport (f := fun y => v y a) fun hm => hx (hsupp_a a hm)
        simp [hv0]

    have hterm2 : ∀ i j : Fin n,
        ∫ x : Vec n, P.c2 i j x b a * pderiv i (fun y => pderiv j (fun z => v z a) y) x * w x b =
        ∫ x : Vec n, v x a *
          (pderiv j (fun y => pderiv i (fun z => P.c2 i j z b a) y) x * w x b +
           pderiv i (fun y => P.c2 i j y b a) x * pderiv j (fun y => w y b) x +
           pderiv j (fun y => P.c2 i j y b a) x * pderiv i (fun y => w y b) x +
           P.c2 i j x b a * pderiv j (fun y => pderiv i (fun z => w z b) y) x) := fun i j => by
      have hre : (fun x => P.c2 i j x b a * pderiv i (fun y => pderiv j (fun z => v z a) y) x * w x b) =
          fun x => (P.c2 i j x b a * w x b) * pderiv i (fun y => pderiv j (fun z => v z a) y) x :=
        funext fun _ => by ring
      have hdv_cd : ContDiff ℝ ∞ (pderiv j (fun y => v y a)) := pderiv_contDiff j (hva a)
      have hdv_cs : HasCompactSupport (pderiv j (fun y => v y a)) := hasCompactSupport_pderiv j (hcs_a a)
      have hdv_supp : tsupport (pderiv j (fun y => v y a)) ⊆ U :=
        (tsupport_pderiv_subset j _).trans (hsupp_a a)
      have hfw_cd : ∀ x ∈ U, ContDiffAt ℝ ∞ (fun y => P.c2 i j y b a * w y b) x :=
        fun x hx => (hc2 i j x hx).mul (hwb b x hx)
      rw [hre, integral_mul_pderiv_eq_neg_on hU hfw_cd hdv_cd hdv_cs hdv_supp i,
        integral_mul_pderiv_eq_neg_on hU (fun x hx => pderiv_contDiffAt i (hfw_cd x hx))
          (hva a) (hcs_a a) (hsupp_a a) j, neg_neg]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      by_cases hx : x ∈ U
      · have hprod_near : pderiv i (fun z => P.c2 i j z b a * w z b) =ᶠ[𝓝 x]
            fun y => pderiv i (fun z => P.c2 i j z b a) y * w y b +
                     P.c2 i j y b a * pderiv i (fun z => w z b) y := by
          filter_upwards [hU.mem_nhds hx] with y hy
          exact pderiv_mul i ((hc2 i j y hy).differentiableAt (by simp))
            ((hwb b y hy).differentiableAt (by simp))
        rw [pderiv_congr j hprod_near,
          pderiv_add j
            (((pderiv_contDiffAt i (hc2 i j x hx)).mul (hwb b x hx)).differentiableAt (by simp))
            (((hc2 i j x hx).mul (pderiv_contDiffAt i (hwb b x hx))).differentiableAt (by simp)),
          pderiv_mul j ((pderiv_contDiffAt i (hc2 i j x hx)).differentiableAt (by simp))
            ((hwb b x hx).differentiableAt (by simp)),
          pderiv_mul j ((hc2 i j x hx).differentiableAt (by simp))
            ((pderiv_contDiffAt i (hwb b x hx)).differentiableAt (by simp))]
        ring
      · have hv0 : v x a = 0 :=
          image_eq_zero_of_notMem_tsupport (f := fun y => v y a) fun hm => hx (hsupp_a a hm)
        simp [hv0]

    have hterm3 : ∀ i j l : Fin n,
        ∫ x : Vec n, P.c3 i j l x b a *
          pderiv i (fun y => pderiv j (fun z => pderiv l (fun t => v t a) z) y) x * w x b =
        ∫ x : Vec n, v x a *
          (-(pderiv l (fun y => pderiv j (fun z => pderiv i (fun t => P.c3 i j l t b a) z) y) x * w x b +
             pderiv j (fun y => pderiv i (fun z => P.c3 i j l z b a) y) x * pderiv l (fun y => w y b) x +
             pderiv l (fun y => pderiv i (fun z => P.c3 i j l z b a) y) x * pderiv j (fun y => w y b) x +
             pderiv i (fun y => P.c3 i j l y b a) x * pderiv l (fun y => pderiv j (fun z => w z b) y) x +
             pderiv l (fun y => pderiv j (fun z => P.c3 i j l z b a) y) x * pderiv i (fun y => w y b) x +
             pderiv j (fun y => P.c3 i j l y b a) x * pderiv l (fun y => pderiv i (fun z => w z b) y) x +
             pderiv l (fun y => P.c3 i j l y b a) x * pderiv j (fun y => pderiv i (fun z => w z b) y) x +
             P.c3 i j l x b a * pderiv l (fun y => pderiv j (fun z => pderiv i (fun t => w t b) z) y) x)) :=
      fun i j l => by
        have hre : (fun x => P.c3 i j l x b a *
              pderiv i (fun y => pderiv j (fun z => pderiv l (fun t => v t a) z) y) x * w x b) =
            fun x => (P.c3 i j l x b a * w x b) *
              pderiv i (fun y => pderiv j (fun z => pderiv l (fun t => v t a) z) y) x :=
          funext fun _ => by ring
        have hdv1_cd : ContDiff ℝ ∞ (pderiv l (fun y => v y a)) := pderiv_contDiff l (hva a)
        have hdv2_cd : ContDiff ℝ ∞ (fun y => pderiv j (fun z => pderiv l (fun t => v t a) z) y) :=
          pderiv_contDiff j hdv1_cd
        have hdv1_cs : HasCompactSupport (pderiv l (fun y => v y a)) := hasCompactSupport_pderiv l (hcs_a a)
        have hdv2_cs : HasCompactSupport (fun y => pderiv j (fun z => pderiv l (fun t => v t a) z) y) :=
          hasCompactSupport_pderiv j hdv1_cs
        have hdv1_supp : tsupport (pderiv l (fun y => v y a)) ⊆ U :=
          (tsupport_pderiv_subset l _).trans (hsupp_a a)
        have hdv2_supp : tsupport (fun y => pderiv j (fun z => pderiv l (fun t => v t a) z) y) ⊆ U :=
          (tsupport_pderiv_subset j _).trans hdv1_supp
        have hfw_cd : ∀ x ∈ U, ContDiffAt ℝ ∞ (fun y => P.c3 i j l y b a * w y b) x :=
          fun x hx => (hc3 i j l x hx).mul (hwb b x hx)
        rw [hre,
          integral_mul_pderiv_eq_neg_on hU hfw_cd hdv2_cd hdv2_cs hdv2_supp i,
          integral_mul_pderiv_eq_neg_on hU (fun x hx => pderiv_contDiffAt i (hfw_cd x hx))
            hdv1_cd hdv1_cs hdv1_supp j,
          neg_neg,
          integral_mul_pderiv_eq_neg_on hU
            (fun x hx => pderiv_contDiffAt j (pderiv_contDiffAt i (hfw_cd x hx)))
            (hva a) (hcs_a a) (hsupp_a a) l,
          ← integral_neg]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        by_cases hx : x ∈ U
        · rw [pderiv3_mul_expand hU hx (hc3 i j l) (hwb b) i j l]; ring
        · have hv0 : v x a = 0 :=
            image_eq_zero_of_notMem_tsupport (f := fun y => v y a) fun hm => hx (hsupp_a a hm)
          simp [hv0]

    have hL_split :
        (fun x => (P.c0 x b a * v x a +
          ∑ i : Fin n, P.c1 i x b a * pderiv i (fun y => v y a) x +
          ∑ i : Fin n, ∑ j : Fin n, P.c2 i j x b a *
            pderiv i (fun y => pderiv j (fun z => v z a) y) x +
          ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, P.c3 i j l x b a *
            pderiv i (fun y => pderiv j (fun z => pderiv l (fun t => v t a) z) y) x) * w x b) =
        fun x => (P.c0 x b a * w x b) * v x a +
          (∑ i : Fin n, P.c1 i x b a * pderiv i (fun y => v y a) x * w x b) +
          (∑ i : Fin n, ∑ j : Fin n, P.c2 i j x b a *
            pderiv i (fun y => pderiv j (fun z => v z a) y) x * w x b) +
          (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, P.c3 i j l x b a *
            pderiv i (fun y => pderiv j (fun z => pderiv l (fun t => v t a) z) y) x * w x b) := by
      funext x; simp_rw [add_mul, Finset.sum_mul]; ring
    have hint_L0 : Integrable (fun x => (P.c0 x b a * w x b) * v x a) volume :=
      hint_prod (fun x hx => (hc0 x hx).mul (hwb b x hx)) (hva a) (hcs_a a) (hsupp_a a)
    have hint_L1 : ∀ i, Integrable (fun x => P.c1 i x b a * pderiv i (fun y => v y a) x * w x b) volume :=
      fun i => by
        have heq : (fun x => P.c1 i x b a * pderiv i (fun y => v y a) x * w x b) =
            fun x => (P.c1 i x b a * w x b) * pderiv i (fun y => v y a) x := funext fun _ => by ring
        rw [heq]
        exact hint_prod (fun x hx => (hc1 i x hx).mul (hwb b x hx)) (pderiv_contDiff i (hva a))
          (hasCompactSupport_pderiv i (hcs_a a)) ((tsupport_pderiv_subset i _).trans (hsupp_a a))
    have hint_L2 : ∀ i j, Integrable (fun x => P.c2 i j x b a *
        pderiv i (fun y => pderiv j (fun z => v z a) y) x * w x b) volume := fun i j => by
      have heq : (fun x => P.c2 i j x b a * pderiv i (fun y => pderiv j (fun z => v z a) y) x * w x b) =
          fun x => (P.c2 i j x b a * w x b) * pderiv i (fun y => pderiv j (fun z => v z a) y) x :=
        funext fun _ => by ring
      rw [heq]
      exact hint_prod (fun x hx => (hc2 i j x hx).mul (hwb b x hx))
        (pderiv_contDiff i (pderiv_contDiff j (hva a)))
        (hasCompactSupport_pderiv i (hasCompactSupport_pderiv j (hcs_a a)))
        ((tsupport_pderiv_subset i _).trans ((tsupport_pderiv_subset j _).trans (hsupp_a a)))
    have hint_L3 : ∀ i j l, Integrable (fun x => P.c3 i j l x b a *
        pderiv i (fun y => pderiv j (fun z => pderiv l (fun t => v t a) z) y) x * w x b) volume :=
      fun i j l => by
        have heq : (fun x => P.c3 i j l x b a *
              pderiv i (fun y => pderiv j (fun z => pderiv l (fun t => v t a) z) y) x * w x b) =
            fun x => (P.c3 i j l x b a * w x b) *
              pderiv i (fun y => pderiv j (fun z => pderiv l (fun t => v t a) z) y) x :=
          funext fun _ => by ring
        rw [heq]
        exact hint_prod (fun x hx => (hc3 i j l x hx).mul (hwb b x hx))
          (pderiv_contDiff i (pderiv_contDiff j (pderiv_contDiff l (hva a))))
          (hasCompactSupport_pderiv i (hasCompactSupport_pderiv j (hasCompactSupport_pderiv l (hcs_a a))))
          ((tsupport_pderiv_subset i _).trans ((tsupport_pderiv_subset j _).trans
            ((tsupport_pderiv_subset l _).trans (hsupp_a a))))
    have hint_L1s := integrable_sum_finset Finset.univ fun i _ => hint_L1 i
    have hint_L2s := integrable_sum_finset Finset.univ fun i _ =>
      integrable_sum_finset Finset.univ fun j _ => hint_L2 i j
    have hint_L3s := integrable_sum_finset Finset.univ fun i _ =>
      integrable_sum_finset Finset.univ fun j _ =>
        integrable_sum_finset Finset.univ fun l _ => hint_L3 i j l
    have hint_L01 : Integrable (fun x => (P.c0 x b a * w x b) * v x a +
        ∑ i : Fin n, P.c1 i x b a * pderiv i (fun y => v y a) x * w x b) volume :=
      hint_L0.add hint_L1s
    have hint_L012 : Integrable (fun x => (P.c0 x b a * w x b) * v x a +
        ∑ i : Fin n, P.c1 i x b a * pderiv i (fun y => v y a) x * w x b +
        ∑ i : Fin n, ∑ j : Fin n, P.c2 i j x b a *
          pderiv i (fun y => pderiv j (fun z => v z a) y) x * w x b) volume :=
      hint_L01.add hint_L2s
    rw [hL_split,
      integral_add hint_L012 hint_L3s,
      integral_add hint_L01 hint_L2s,
      integral_add hint_L0 hint_L1s,
      integral_sum_finset Finset.univ fun i _ => hint_L1 i,
      integral_sum_finset Finset.univ fun i _ => integrable_sum_finset Finset.univ fun j _ => hint_L2 i j,
      integral_sum_finset Finset.univ fun i _ => integrable_sum_finset Finset.univ fun j _ =>
        integrable_sum_finset Finset.univ fun l _ => hint_L3 i j l]
    simp_rw [fun i => integral_sum_finset Finset.univ fun j _ => hint_L2 i j,
      fun i => integral_sum_finset Finset.univ fun j _ =>
        integrable_sum_finset Finset.univ fun l _ => hint_L3 i j l,
      fun i j => integral_sum_finset Finset.univ fun l _ => hint_L3 i j l,
      hterm1, hterm2, hterm3]

    have hint_R1 : ∀ i, Integrable (fun x => v x a * (-pderiv i (fun y => P.c1 i y b a) x * w x b -
        P.c1 i x b a * pderiv i (fun y => w y b) x)) volume := fun i => by
      have heq : (fun x => v x a * (-pderiv i (fun y => P.c1 i y b a) x * w x b -
          P.c1 i x b a * pderiv i (fun y => w y b) x)) =
          fun x => (-pderiv i (fun y => P.c1 i y b a) x * w x b -
            P.c1 i x b a * pderiv i (fun y => w y b) x) * v x a := funext fun _ => by ring
      rw [heq]
      exact hint_prod (fun x hx => ((pderiv_contDiffAt i (hc1 i x hx)).neg.mul (hwb b x hx)).sub
        ((hc1 i x hx).mul (pderiv_contDiffAt i (hwb b x hx)))) (hva a) (hcs_a a) (hsupp_a a)
    have hint_R2 : ∀ i j, Integrable (fun x => v x a *
        (pderiv j (fun y => pderiv i (fun z => P.c2 i j z b a) y) x * w x b +
         pderiv i (fun y => P.c2 i j y b a) x * pderiv j (fun y => w y b) x +
         pderiv j (fun y => P.c2 i j y b a) x * pderiv i (fun y => w y b) x +
         P.c2 i j x b a * pderiv j (fun y => pderiv i (fun z => w z b) y) x)) volume := fun i j => by
      have heq : (fun x => v x a *
          (pderiv j (fun y => pderiv i (fun z => P.c2 i j z b a) y) x * w x b +
           pderiv i (fun y => P.c2 i j y b a) x * pderiv j (fun y => w y b) x +
           pderiv j (fun y => P.c2 i j y b a) x * pderiv i (fun y => w y b) x +
           P.c2 i j x b a * pderiv j (fun y => pderiv i (fun z => w z b) y) x)) =
          fun x => (pderiv j (fun y => pderiv i (fun z => P.c2 i j z b a) y) x * w x b +
           pderiv i (fun y => P.c2 i j y b a) x * pderiv j (fun y => w y b) x +
           pderiv j (fun y => P.c2 i j y b a) x * pderiv i (fun y => w y b) x +
           P.c2 i j x b a * pderiv j (fun y => pderiv i (fun z => w z b) y) x) * v x a := funext fun _ => by ring
      rw [heq]
      exact hint_prod (fun x hx =>
        ((((pderiv_contDiffAt j (pderiv_contDiffAt i (hc2 i j x hx))).mul (hwb b x hx)).add
          ((pderiv_contDiffAt i (hc2 i j x hx)).mul (pderiv_contDiffAt j (hwb b x hx)))).add
          ((pderiv_contDiffAt j (hc2 i j x hx)).mul (pderiv_contDiffAt i (hwb b x hx)))).add
          ((hc2 i j x hx).mul (pderiv_contDiffAt j (pderiv_contDiffAt i (hwb b x hx)))))
        (hva a) (hcs_a a) (hsupp_a a)
    have hint_R3 : ∀ i j l, Integrable (fun x => v x a *
        (-(pderiv l (fun y => pderiv j (fun z => pderiv i (fun t => P.c3 i j l t b a) z) y) x * w x b +
           pderiv j (fun y => pderiv i (fun z => P.c3 i j l z b a) y) x * pderiv l (fun y => w y b) x +
           pderiv l (fun y => pderiv i (fun z => P.c3 i j l z b a) y) x * pderiv j (fun y => w y b) x +
           pderiv i (fun y => P.c3 i j l y b a) x * pderiv l (fun y => pderiv j (fun z => w z b) y) x +
           pderiv l (fun y => pderiv j (fun z => P.c3 i j l z b a) y) x * pderiv i (fun y => w y b) x +
           pderiv j (fun y => P.c3 i j l y b a) x * pderiv l (fun y => pderiv i (fun z => w z b) y) x +
           pderiv l (fun y => P.c3 i j l y b a) x * pderiv j (fun y => pderiv i (fun z => w z b) y) x +
           P.c3 i j l x b a * pderiv l (fun y => pderiv j (fun z => pderiv i (fun t => w t b) z) y) x))) volume :=
      fun i j l => by
        have heq : (fun x => v x a *
            (-(pderiv l (fun y => pderiv j (fun z => pderiv i (fun t => P.c3 i j l t b a) z) y) x * w x b +
               pderiv j (fun y => pderiv i (fun z => P.c3 i j l z b a) y) x * pderiv l (fun y => w y b) x +
               pderiv l (fun y => pderiv i (fun z => P.c3 i j l z b a) y) x * pderiv j (fun y => w y b) x +
               pderiv i (fun y => P.c3 i j l y b a) x * pderiv l (fun y => pderiv j (fun z => w z b) y) x +
               pderiv l (fun y => pderiv j (fun z => P.c3 i j l z b a) y) x * pderiv i (fun y => w y b) x +
               pderiv j (fun y => P.c3 i j l y b a) x * pderiv l (fun y => pderiv i (fun z => w z b) y) x +
               pderiv l (fun y => P.c3 i j l y b a) x * pderiv j (fun y => pderiv i (fun z => w z b) y) x +
               P.c3 i j l x b a * pderiv l (fun y => pderiv j (fun z => pderiv i (fun t => w t b) z) y) x))) =
            fun x => (-(pderiv l (fun y => pderiv j (fun z => pderiv i (fun t => P.c3 i j l t b a) z) y) x * w x b +
               pderiv j (fun y => pderiv i (fun z => P.c3 i j l z b a) y) x * pderiv l (fun y => w y b) x +
               pderiv l (fun y => pderiv i (fun z => P.c3 i j l z b a) y) x * pderiv j (fun y => w y b) x +
               pderiv i (fun y => P.c3 i j l y b a) x * pderiv l (fun y => pderiv j (fun z => w z b) y) x +
               pderiv l (fun y => pderiv j (fun z => P.c3 i j l z b a) y) x * pderiv i (fun y => w y b) x +
               pderiv j (fun y => P.c3 i j l y b a) x * pderiv l (fun y => pderiv i (fun z => w z b) y) x +
               pderiv l (fun y => P.c3 i j l y b a) x * pderiv j (fun y => pderiv i (fun z => w z b) y) x +
               P.c3 i j l x b a * pderiv l (fun y => pderiv j (fun z => pderiv i (fun t => w t b) z) y) x)) * v x a :=
          funext fun _ => by ring
        rw [heq]
        refine hint_prod (fun x hx => ?_) (hva a) (hcs_a a) (hsupp_a a)
        have hcx := hc3 i j l x hx
        have hwx := hwb b x hx
        have t1 := (pderiv_contDiffAt l (pderiv_contDiffAt j (pderiv_contDiffAt i hcx))).mul hwx
        have t2 := (pderiv_contDiffAt j (pderiv_contDiffAt i hcx)).mul (pderiv_contDiffAt l hwx)
        have t3 := (pderiv_contDiffAt l (pderiv_contDiffAt i hcx)).mul (pderiv_contDiffAt j hwx)
        have t4 := (pderiv_contDiffAt i hcx).mul (pderiv_contDiffAt l (pderiv_contDiffAt j hwx))
        have t5 := (pderiv_contDiffAt l (pderiv_contDiffAt j hcx)).mul (pderiv_contDiffAt i hwx)
        have t6 := (pderiv_contDiffAt j hcx).mul (pderiv_contDiffAt l (pderiv_contDiffAt i hwx))
        have t7 := (pderiv_contDiffAt l hcx).mul (pderiv_contDiffAt j (pderiv_contDiffAt i hwx))
        have t8 := hcx.mul (pderiv_contDiffAt l (pderiv_contDiffAt j (pderiv_contDiffAt i hwx)))
        exact ((((((t1.add t2).add t3).add t4).add t5).add t6).add t7).add t8 |>.neg
    have hint_R1s := integrable_sum_finset Finset.univ fun i _ => hint_R1 i
    have hint_R2s := integrable_sum_finset Finset.univ fun i _ =>
      integrable_sum_finset Finset.univ fun j _ => hint_R2 i j
    have hint_R3s := integrable_sum_finset Finset.univ fun i _ =>
      integrable_sum_finset Finset.univ fun j _ =>
        integrable_sum_finset Finset.univ fun l _ => hint_R3 i j l
    have hint_R01 : Integrable (fun x => (P.c0 x b a * w x b) * v x a +
        ∑ i : Fin n, v x a * (-pderiv i (fun y => P.c1 i y b a) x * w x b -
          P.c1 i x b a * pderiv i (fun y => w y b) x)) volume :=
      hint_L0.add hint_R1s
    have hint_R012 : Integrable (fun x => (P.c0 x b a * w x b) * v x a +
        ∑ i : Fin n, v x a * (-pderiv i (fun y => P.c1 i y b a) x * w x b -
          P.c1 i x b a * pderiv i (fun y => w y b) x) +
        ∑ i : Fin n, ∑ j : Fin n, v x a *
          (pderiv j (fun y => pderiv i (fun z => P.c2 i j z b a) y) x * w x b +
           pderiv i (fun y => P.c2 i j y b a) x * pderiv j (fun y => w y b) x +
           pderiv j (fun y => P.c2 i j y b a) x * pderiv i (fun y => w y b) x +
           P.c2 i j x b a * pderiv j (fun y => pderiv i (fun z => w z b) y) x)) volume :=
      hint_R01.add hint_R2s
    simp_rw [← fun i j => integral_sum_finset Finset.univ fun l _ => hint_R3 i j l]
    simp_rw [← fun i => integral_sum_finset Finset.univ fun j _ => hint_R2 i j,
      ← fun i => integral_sum_finset Finset.univ fun j _ =>
        integrable_sum_finset Finset.univ fun l _ => hint_R3 i j l]
    rw [← integral_sum_finset Finset.univ fun i _ => hint_R1 i,
      ← integral_sum_finset Finset.univ fun i _ => integrable_sum_finset Finset.univ fun j _ => hint_R2 i j,
      ← integral_sum_finset Finset.univ fun i _ => integrable_sum_finset Finset.univ fun j _ =>
        integrable_sum_finset Finset.univ fun l _ => hint_R3 i j l,
      ← integral_add hint_L0 hint_R1s,
      ← integral_add hint_R01 hint_R2s,
      ← integral_add hint_R012 hint_R3s]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    unfold adj

    have hrhs :
        (P.c0 x b a - ∑ i, pderiv i (fun y => P.c1 i y b a) x +
          ∑ i, ∑ j, pderiv j (fun y => pderiv i (fun z => P.c2 i j z b a) y) x -
          ∑ i, ∑ j, ∑ l, pderiv l (fun y => pderiv j (fun z => pderiv i (fun t => P.c3 i j l t b a) z) y) x) * w x b +
        ∑ p, (-P.c1 p x b a +
          ∑ j, pderiv j (fun y => P.c2 j p y b a) x +
          ∑ i, pderiv i (fun y => P.c2 p i y b a) x -
          ∑ i, ∑ j, pderiv j (fun y => pderiv i (fun z => P.c3 i j p z b a) y) x -
          ∑ i, ∑ l, pderiv l (fun y => pderiv i (fun z => P.c3 i p l z b a) y) x -
          ∑ j, ∑ l, pderiv l (fun y => pderiv j (fun z => P.c3 p j l z b a) y) x) * pderiv p (fun y => w y b) x +
        ∑ p, ∑ q, (P.c2 q p x b a -
          ∑ i, pderiv i (fun y => P.c3 i q p y b a) x -
          ∑ j, pderiv j (fun y => P.c3 q j p y b a) x -
          ∑ l, pderiv l (fun y => P.c3 q p l y b a) x) * pderiv p (fun y => pderiv q (fun z => w z b) y) x +
        ∑ p, ∑ q, ∑ r, (-P.c3 r q p x b a) *
          pderiv p (fun y => pderiv q (fun z => pderiv r (fun t => w t b) z) y) x =
        P.c0 x b a * w x b +
        (∑ i, (-pderiv i (fun y => P.c1 i y b a) x * w x b - P.c1 i x b a * pderiv i (fun y => w y b) x)) +
        ∑ i, ∑ j, (pderiv j (fun y => pderiv i (fun z => P.c2 i j z b a) y) x * w x b +
          pderiv i (fun y => P.c2 i j y b a) x * pderiv j (fun y => w y b) x +
          pderiv j (fun y => P.c2 i j y b a) x * pderiv i (fun y => w y b) x +
          P.c2 i j x b a * pderiv j (fun y => pderiv i (fun z => w z b) y) x) +
        ∑ i, ∑ j, ∑ l, -(pderiv l (fun y => pderiv j (fun z => pderiv i (fun t => P.c3 i j l t b a) z) y) x * w x b +
          pderiv j (fun y => pderiv i (fun z => P.c3 i j l z b a) y) x * pderiv l (fun y => w y b) x +
          pderiv l (fun y => pderiv i (fun z => P.c3 i j l z b a) y) x * pderiv j (fun y => w y b) x +
          pderiv i (fun y => P.c3 i j l y b a) x * pderiv l (fun y => pderiv j (fun z => w z b) y) x +
          pderiv l (fun y => pderiv j (fun z => P.c3 i j l z b a) y) x * pderiv i (fun y => w y b) x +
          pderiv j (fun y => P.c3 i j l y b a) x * pderiv l (fun y => pderiv i (fun z => w z b) y) x +
          pderiv l (fun y => P.c3 i j l y b a) x * pderiv j (fun y => pderiv i (fun z => w z b) y) x +
          P.c3 i j l x b a * pderiv l (fun y => pderiv j (fun z => pderiv i (fun t => w t b) z) y) x) := by

      have h3_pij : ∀ (f : Fin n → Fin n → Fin n → ℝ),
          ∑ p, ∑ i, ∑ j, f i j p = ∑ i, ∑ j, ∑ l, f i j l := fun f => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      have h3_pil : ∀ (f : Fin n → Fin n → Fin n → ℝ),
          ∑ p, ∑ i, ∑ l, f i p l = ∑ i, ∑ j, ∑ l, f i j l := fun f => Finset.sum_comm
      have h3_pqi : ∀ (f : Fin n → Fin n → Fin n → ℝ),
          ∑ p, ∑ q, ∑ i, f i q p = ∑ i, ∑ j, ∑ l, f i j l := fun f => by
        calc ∑ p, ∑ q, ∑ i, f i q p
            = ∑ p, ∑ i, ∑ q, f i q p := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ i, ∑ p, ∑ q, f i q p := Finset.sum_comm
          _ = ∑ i, ∑ j, ∑ l, f i j l := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      have h3_pqj : ∀ (f : Fin n → Fin n → Fin n → ℝ),
          ∑ p, ∑ q, ∑ j, f q j p = ∑ i, ∑ j, ∑ l, f i j l := fun f => by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      have h3_pql : ∀ (f : Fin n → Fin n → Fin n → ℝ),
          ∑ p, ∑ q, ∑ l, f q p l = ∑ i, ∑ j, ∑ l, f i j l := fun f => Finset.sum_comm
      simp only [add_mul, sub_mul, neg_mul, Finset.sum_mul, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      have s_c2_1 : ∑ p, ∑ j, pderiv j (fun y => P.c2 j p y b a) x * pderiv p (fun y => w y b) x =
          ∑ i, ∑ j, pderiv i (fun y => P.c2 i j y b a) x * pderiv j (fun y => w y b) x := Finset.sum_comm
      have s_c2_2 : ∑ p, ∑ q, P.c2 q p x b a * pderiv p (fun y => pderiv q (fun z => w z b) y) x =
          ∑ i, ∑ j, P.c2 i j x b a * pderiv j (fun y => pderiv i (fun z => w z b) y) x := Finset.sum_comm
      have s_c3_1 : ∑ p, ∑ i, ∑ j, pderiv j (fun y => pderiv i (fun z => P.c3 i j p z b a) y) x *
            pderiv p (fun y => w y b) x =
          ∑ i, ∑ j, ∑ l, pderiv j (fun y => pderiv i (fun z => P.c3 i j l z b a) y) x *
            pderiv l (fun y => w y b) x :=
        h3_pij fun i j l => pderiv j (fun y => pderiv i (fun z => P.c3 i j l z b a) y) x * pderiv l (fun y => w y b) x
      have s_c3_2 : ∑ p, ∑ i, ∑ l, pderiv l (fun y => pderiv i (fun z => P.c3 i p l z b a) y) x *
            pderiv p (fun y => w y b) x =
          ∑ i, ∑ j, ∑ l, pderiv l (fun y => pderiv i (fun z => P.c3 i j l z b a) y) x *
            pderiv j (fun y => w y b) x :=
        h3_pil fun i j l => pderiv l (fun y => pderiv i (fun z => P.c3 i j l z b a) y) x * pderiv j (fun y => w y b) x
      have s_c3_3 : ∑ p, ∑ q, ∑ i, pderiv i (fun y => P.c3 i q p y b a) x *
            pderiv p (fun y => pderiv q (fun z => w z b) y) x =
          ∑ i, ∑ j, ∑ l, pderiv i (fun y => P.c3 i j l y b a) x *
            pderiv l (fun y => pderiv j (fun z => w z b) y) x :=
        h3_pqi fun i j l => pderiv i (fun y => P.c3 i j l y b a) x * pderiv l (fun y => pderiv j (fun z => w z b) y) x
      have s_c3_4 : ∑ p, ∑ q, ∑ j, pderiv j (fun y => P.c3 q j p y b a) x *
            pderiv p (fun y => pderiv q (fun z => w z b) y) x =
          ∑ i, ∑ j, ∑ l, pderiv j (fun y => P.c3 i j l y b a) x *
            pderiv l (fun y => pderiv i (fun z => w z b) y) x :=
        h3_pqj fun i j l => pderiv j (fun y => P.c3 i j l y b a) x * pderiv l (fun y => pderiv i (fun z => w z b) y) x
      have s_c3_5 : ∑ p, ∑ q, ∑ l, pderiv l (fun y => P.c3 q p l y b a) x *
            pderiv p (fun y => pderiv q (fun z => w z b) y) x =
          ∑ i, ∑ j, ∑ l, pderiv l (fun y => P.c3 i j l y b a) x *
            pderiv j (fun y => pderiv i (fun z => w z b) y) x :=
        h3_pql fun i j l => pderiv l (fun y => P.c3 i j l y b a) x * pderiv j (fun y => pderiv i (fun z => w z b) y) x
      have s_c3_6 : ∑ p, ∑ q, ∑ r, P.c3 r q p x b a *
            pderiv p (fun y => pderiv q (fun z => pderiv r (fun t => w t b) z) y) x =
          ∑ i, ∑ j, ∑ l, P.c3 i j l x b a *
            pderiv l (fun y => pderiv j (fun z => pderiv i (fun t => w t b) z) y) x :=
        h3_pqi fun i j l => P.c3 i j l x b a * pderiv l (fun y => pderiv j (fun z => pderiv i (fun t => w t b) z) y) x
      rw [s_c2_1, s_c2_2, s_c3_1, s_c3_2, s_c3_3, s_c3_4, s_c3_5, s_c3_6]
      ring
    rw [hrhs, mul_add, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    ring

  have hint_ba_L : ∀ b a, Integrable (fun x =>
      (P.c0 x b a * v x a +
       ∑ i : Fin n, P.c1 i x b a * pderiv i (fun y => v y a) x +
       ∑ i : Fin n, ∑ j : Fin n, P.c2 i j x b a *
         pderiv i (fun y => pderiv j (fun z => v z a) y) x +
       ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, P.c3 i j l x b a *
         pderiv i (fun y => pderiv j (fun z => pderiv l (fun t => v t a) z) y) x) * w x b) volume := by
    intro b a
    have hcd : ContDiff ℝ ∞ (fun x =>
        (P.c0 x b a * v x a +
         ∑ i : Fin n, P.c1 i x b a * pderiv i (fun y => v y a) x +
         ∑ i : Fin n, ∑ j : Fin n, P.c2 i j x b a *
           pderiv i (fun y => pderiv j (fun z => v z a) y) x +
         ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, P.c3 i j l x b a *
           pderiv i (fun y => pderiv j (fun z => pderiv l (fun t => v t a) z) y) x) * w x b) := by
      refine contDiff_iff_contDiffAt.mpr fun x => ?_
      by_cases hx : x ∈ U
      · obtain ⟨h0, h1, h2, h3⟩ := hP x hx
        exact (((((h0 b a).mul (hva a).contDiffAt).add
          (ContDiffAt.sum fun i _ => (h1 i b a).mul (pderiv_contDiffAt i (hva a).contDiffAt))).add
          (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
            (h2 i j b a).mul (pderiv_contDiffAt i (pderiv_contDiffAt j (hva a).contDiffAt)))).add
          (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ContDiffAt.sum fun l _ =>
            (h3 i j l b a).mul
              (pderiv_contDiffAt i (pderiv_contDiffAt j (pderiv_contDiffAt l (hva a).contDiffAt))))).mul
          (hwb b x hx)
      · have hnot : x ∉ tsupport (fun y => v y a) := fun hm => hx (hsupp_a a hm)
        have hnear : (fun y => v y a) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport (f := fun y => v y a) hy
        have hzero : (fun y =>
            (P.c0 y b a * v y a +
             ∑ i : Fin n, P.c1 i y b a * pderiv i (fun z => v z a) y +
             ∑ i : Fin n, ∑ j : Fin n, P.c2 i j y b a *
               pderiv i (fun z => pderiv j (fun t => v t a) z) y +
             ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, P.c3 i j l y b a *
               pderiv i (fun z => pderiv j (fun t => pderiv l (fun s => v s a) t) z) y) * w y b) =ᶠ[𝓝 x]
            fun _ => (0 : ℝ) := by
          filter_upwards [eventually_eventually_nhds.mpr hnear] with y hy
          have hd1 : ∀ l, pderiv l (fun z => v z a) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := fun l => by
            filter_upwards [eventually_eventually_nhds.mpr hy] with z hz
            rw [pderiv_congr l hz, pderiv_const]
          have hd2 : ∀ j l, (fun z => pderiv j (fun t => pderiv l (fun s => v s a) t) z) =ᶠ[𝓝 y]
              fun _ => (0 : ℝ) := fun j l => by
            filter_upwards [eventually_eventually_nhds.mpr (hd1 l)] with z hz
            rw [pderiv_congr j hz, pderiv_const]
          have hd3 : ∀ i j l, pderiv i (fun z => pderiv j (fun t => pderiv l (fun s => v s a) t) z) y = 0 :=
            fun i j l => by rw [pderiv_congr i (hd2 j l), pderiv_const]
          simp [hy.self_of_nhds, fun i => (hd1 i).self_of_nhds, fun i j => (hd2 i j).self_of_nhds, hd3]
        exact contDiffAt_const.congr_of_eventuallyEq hzero
    exact hcd.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hcs_a a).isCompact fun x hx => by
        by_contra hnot
        have hnear : (fun y => v y a) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport (f := fun y => v y a) hy
        have hd1 : ∀ l, pderiv l (fun z => v z a) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := fun l => by
          filter_upwards [eventually_eventually_nhds.mpr hnear] with z hz
          rw [pderiv_congr l hz, pderiv_const]
        have hd2 : ∀ j l, (fun z => pderiv j (fun t => pderiv l (fun s => v s a) t) z) =ᶠ[𝓝 x]
            fun _ => (0 : ℝ) := fun j l => by
          filter_upwards [eventually_eventually_nhds.mpr (hd1 l)] with z hz
          rw [pderiv_congr j hz, pderiv_const]
        have hd3 : ∀ i j l, pderiv i (fun z => pderiv j (fun t => pderiv l (fun s => v s a) t) z) x = 0 :=
          fun i j l => by rw [pderiv_congr i (hd2 j l), pderiv_const]
        exact hx (by simp [hnear.self_of_nhds, fun i => (hd1 i).self_of_nhds,
          fun i j => (hd2 i j).self_of_nhds, hd3]))
  have hint_ba_R : ∀ b a, Integrable (fun x =>
      v x a *
      (P.adj.c0 x a b * w x b +
       ∑ p : Fin n, P.adj.c1 p x a b * pderiv p (fun y => w y b) x +
       ∑ p : Fin n, ∑ q : Fin n, P.adj.c2 p q x a b *
         pderiv p (fun y => pderiv q (fun z => w z b) y) x +
       ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, P.adj.c3 p q r x a b *
         pderiv p (fun y => pderiv q (fun z => pderiv r (fun t => w t b) z) y) x)) volume := by
    intro b a
    have hPadj := P.adj_smoothOn hP
    have heq : (fun x => v x a *
        (P.adj.c0 x a b * w x b +
         ∑ p : Fin n, P.adj.c1 p x a b * pderiv p (fun y => w y b) x +
         ∑ p : Fin n, ∑ q : Fin n, P.adj.c2 p q x a b *
           pderiv p (fun y => pderiv q (fun z => w z b) y) x +
         ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, P.adj.c3 p q r x a b *
           pderiv p (fun y => pderiv q (fun z => pderiv r (fun t => w t b) z) y) x)) =
        fun x => (P.adj.c0 x a b * w x b +
         ∑ p : Fin n, P.adj.c1 p x a b * pderiv p (fun y => w y b) x +
         ∑ p : Fin n, ∑ q : Fin n, P.adj.c2 p q x a b *
           pderiv p (fun y => pderiv q (fun z => w z b) y) x +
         ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, P.adj.c3 p q r x a b *
           pderiv p (fun y => pderiv q (fun z => pderiv r (fun t => w t b) z) y) x) * v x a :=
      funext fun _ => by ring
    rw [heq]
    exact hint_prod (fun x hx => by
      obtain ⟨h0, h1, h2, h3⟩ := hPadj x hx
      exact ((((h0 a b).mul (hwb b x hx)).add
        (ContDiffAt.sum fun p _ => (h1 p a b).mul (pderiv_contDiffAt p (hwb b x hx)))).add
        (ContDiffAt.sum fun p _ => ContDiffAt.sum fun q _ =>
          (h2 p q a b).mul (pderiv_contDiffAt p (pderiv_contDiffAt q (hwb b x hx))))).add
        (ContDiffAt.sum fun p _ => ContDiffAt.sum fun q _ => ContDiffAt.sum fun r _ =>
          (h3 p q r a b).mul
            (pderiv_contDiffAt p (pderiv_contDiffAt q (pderiv_contDiffAt r (hwb b x hx))))))
      (hva a) (hcs_a a) (hsupp_a a)
  have hLHS : ∫ x : Vec n, ∑ b : κ, P.apply v x b * w x b =
      ∑ b : κ, ∑ a : ι, ∫ x : Vec n,
        (P.c0 x b a * v x a +
         ∑ i : Fin n, P.c1 i x b a * pderiv i (fun y => v y a) x +
         ∑ i : Fin n, ∑ j : Fin n, P.c2 i j x b a *
           pderiv i (fun y => pderiv j (fun z => v z a) y) x +
         ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, P.c3 i j l x b a *
           pderiv i (fun y => pderiv j (fun z => pderiv l (fun t => v t a) z) y) x) * w x b := by
    have hpt : (fun x => ∑ b : κ, P.apply v x b * w x b) = fun x => ∑ b : κ, ∑ a : ι,
        (P.c0 x b a * v x a +
         ∑ i : Fin n, P.c1 i x b a * pderiv i (fun y => v y a) x +
         ∑ i : Fin n, ∑ j : Fin n, P.c2 i j x b a *
           pderiv i (fun y => pderiv j (fun z => v z a) y) x +
         ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, P.c3 i j l x b a *
           pderiv i (fun y => pderiv j (fun z => pderiv l (fun t => v t a) z) y) x) * w x b := by
      funext x; refine Finset.sum_congr rfl fun b _ => ?_; unfold apply; rw [Finset.sum_mul]
    rw [hpt, integral_sum_finset Finset.univ fun b _ => integrable_sum_finset Finset.univ fun a _ => hint_ba_L b a]
    exact Finset.sum_congr rfl fun b _ => integral_sum_finset Finset.univ fun a _ => hint_ba_L b a
  have hRHS : ∫ x : Vec n, ∑ a : ι, v x a * P.adj.apply w x a =
      ∑ b : κ, ∑ a : ι, ∫ x : Vec n,
        v x a *
        (P.adj.c0 x a b * w x b +
         ∑ p : Fin n, P.adj.c1 p x a b * pderiv p (fun y => w y b) x +
         ∑ p : Fin n, ∑ q : Fin n, P.adj.c2 p q x a b *
           pderiv p (fun y => pderiv q (fun z => w z b) y) x +
         ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, P.adj.c3 p q r x a b *
           pderiv p (fun y => pderiv q (fun z => pderiv r (fun t => w t b) z) y) x) := by
    have hpt : (fun x => ∑ a : ι, v x a * P.adj.apply w x a) = fun x => ∑ a : ι, ∑ b : κ,
        v x a *
        (P.adj.c0 x a b * w x b +
         ∑ p : Fin n, P.adj.c1 p x a b * pderiv p (fun y => w y b) x +
         ∑ p : Fin n, ∑ q : Fin n, P.adj.c2 p q x a b *
           pderiv p (fun y => pderiv q (fun z => w z b) y) x +
         ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, P.adj.c3 p q r x a b *
           pderiv p (fun y => pderiv q (fun z => pderiv r (fun t => w t b) z) y) x) := by
      funext x; refine Finset.sum_congr rfl fun a _ => ?_; unfold apply; rw [Finset.mul_sum]
    rw [hpt, integral_sum_finset Finset.univ fun a _ => integrable_sum_finset Finset.univ fun b _ => hint_ba_R b a]
    simp_rw [fun a => integral_sum_finset Finset.univ fun b _ => hint_ba_R b a]
    exact Finset.sum_comm
  rw [hLHS, hRHS]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => hpair b a

theorem transpose_left_inverse_integral [Fintype ι] [Fintype κ]
    {U : Set (Vec n)} (hU : IsOpen U)
    {Q : DiffOp3 n ι κ} (hQ : Q.SmoothOn U)
    {ξ : Vec n → (κ → ℝ)} (hξ : ∀ x ∈ U, ContDiffAt ℝ ∞ ξ x)
    {v : Vec n → (κ → ℝ)} {Lv : Vec n → (ι → ℝ)}
    (hLv_cd : ContDiff ℝ ∞ Lv) (hLv_cs : HasCompactSupport Lv) (hLv_supp : tsupport Lv ⊆ U)
    (hv_supp : tsupport v ⊆ U)
    (hleft : ∀ x ∈ U, Q.apply Lv x = v x) :
    ∫ x : Vec n, ∑ a : ι, Lv x a * Q.adj.apply ξ x a =
      ∫ x : Vec n, ∑ b : κ, v x b * ξ x b := by
  rw [← Q.adj_integral_on hU hQ hLv_cd hLv_cs hLv_supp hξ]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  by_cases hx : x ∈ U
  · rw [hleft x hx]
  · have hLv0 : Lv =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport Lv).isOpen_compl.mem_nhds fun hm => hx (hLv_supp hm)] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hv0 : v x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm => hx (hv_supp hm)
    rw [Q.apply_eq_zero_of_eventuallyEq_zero hLv0, hv0]

lemma apply_ofDiffOp2 [Fintype ι] (P : DiffOp2 n ι κ) (u : Vec n → (ι → ℝ)) (x : Vec n) :
    (ofDiffOp2 P).apply u x = P.apply u x := by
  funext b; unfold apply ofDiffOp2 DiffOp2.apply; simp

lemma smoothOn_ofDiffOp2 {P : DiffOp2 n ι κ} {U : Set (Vec n)} (hP : P.SmoothOn U) :
    (ofDiffOp2 P).SmoothOn U := fun x hx =>
  ⟨(hP x hx).1, (hP x hx).2.1, (hP x hx).2.2, fun _ _ _ _ _ => contDiffAt_const⟩

lemma apply_zero [Fintype ι] (u : Vec n → (ι → ℝ)) (x : Vec n) :
    (zero : DiffOp3 n ι κ).apply u x = 0 := by
  funext b; unfold apply zero; simp

lemma apply_add [Fintype ι] (P Q : DiffOp3 n ι κ) (u : Vec n → (ι → ℝ)) (x : Vec n) :
    (P.add Q).apply u x = P.apply u x + Q.apply u x := by
  funext b; unfold apply add
  simp only [Pi.add_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  ring

lemma apply_neg [Fintype ι] (P : DiffOp3 n ι κ) (u : Vec n → (ι → ℝ)) (x : Vec n) :
    P.neg.apply u x = -P.apply u x := by
  funext b; unfold apply neg
  rw [Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]
  ring

lemma apply_sub [Fintype ι] (P Q : DiffOp3 n ι κ) (u : Vec n → (ι → ℝ)) (x : Vec n) :
    (P.sub Q).apply u x = P.apply u x - Q.apply u x := by
  rw [sub, apply_add, apply_neg, sub_eq_add_neg]

lemma apply_leftMul [Fintype ι] [Fintype κ] (A : Vec n → Matrix μ κ ℝ) (P : DiffOp3 n ι κ)
    (u : Vec n → (ι → ℝ)) (x : Vec n) :
    (leftMul A P).apply u x = A x *ᵥ P.apply u x := by
  funext c
  unfold apply leftMul
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [mul_add, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun b _ => by ring
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring
    · have hsw2 : ∀ (f : κ → Fin n → Fin n → ℝ), ∑ b, ∑ i, ∑ j, f b i j = ∑ i, ∑ j, ∑ b, f b i j :=
        fun f => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hsw2]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun b _ => by ring
  · have hsw3 : ∀ (f : κ → Fin n → Fin n → Fin n → ℝ),
        ∑ b, ∑ i, ∑ j, ∑ l, f b i j l = ∑ i, ∑ j, ∑ l, ∑ b, f b i j l := fun f => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
    rw [hsw3]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun b _ => by ring

lemma apply_pderivLeftOfDiffOp2 [Fintype ι] [Fintype κ] {P : DiffOp2 n ι κ} {U : Set (Vec n)}
    {x : Vec n} (hx : x ∈ U) (hP : P.SmoothOn U)
    {u : Vec n → (ι → ℝ)} (hu : ContDiffAt ℝ ∞ u x) (d : Fin n) :
    (pderivLeftOfDiffOp2 d P).apply u x = pderiv d (P.apply u) x := by
  funext b
  have hua : ∀ a, ContDiffAt ℝ ∞ (fun y => u y a) x := fun a => contDiffAt_pi.mp hu a
  have hda : ∀ a j, ContDiffAt ℝ ∞ (fun y => pderiv j (fun z => u z a) y) x :=
    fun a j => pderiv_contDiffAt j (hua a)
  have hd2a : ∀ a i j, ContDiffAt ℝ ∞ (fun y => pderiv i (fun z => pderiv j (fun t => u t a) z) y) x :=
    fun a i j => pderiv_contDiffAt i (hda a j)
  have hterm_d : ∀ b' a, DifferentiableAt ℝ (fun y =>
      P.c0 y b' a * u y a +
      (∑ i : Fin n, P.c1 i y b' a * pderiv i (fun z => u z a) y) +
      (∑ i : Fin n, ∑ j : Fin n, P.c2 i j y b' a *
        pderiv i (fun z => pderiv j (fun t => u t a) z) y)) x := fun b' a =>
    ((((hP x hx).1 b' a).mul (hua a)).add
      (ContDiffAt.sum fun i _ => ((hP x hx).2.1 i b' a).mul (hda a i))).add
      (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
        ((hP x hx).2.2 i j b' a).mul (hd2a a i j)) |>.differentiableAt (by simp)
  have hPu_d : DifferentiableAt ℝ (P.apply u) x :=
    differentiableAt_pi.mpr fun b' => DifferentiableAt.fun_sum fun a _ => hterm_d b' a
  rw [← pderiv_pi_apply d b hPu_d]
  change (pderivLeftOfDiffOp2 d P).apply u x b =
    pderiv d (fun y => ∑ a : ι, (P.c0 y b a * u y a +
      (∑ i : Fin n, P.c1 i y b a * pderiv i (fun z => u z a) y) +
      (∑ i : Fin n, ∑ j : Fin n, P.c2 i j y b a *
        pderiv i (fun z => pderiv j (fun t => u t a) z) y))) x
  rw [pderiv_sum Finset.univ d fun a _ => hterm_d b a]
  unfold apply pderivLeftOfDiffOp2
  refine Finset.sum_congr rfl fun a _ => ?_
  have h0d : DifferentiableAt ℝ (fun y => P.c0 y b a * u y a) x :=
    (((hP x hx).1 b a).mul (hua a)).differentiableAt (by simp)
  have h1d : ∀ i, DifferentiableAt ℝ (fun y => P.c1 i y b a * pderiv i (fun z => u z a) y) x :=
    fun i => (((hP x hx).2.1 i b a).mul (hda a i)).differentiableAt (by simp)
  have h2d : ∀ i j, DifferentiableAt ℝ (fun y => P.c2 i j y b a *
      pderiv i (fun z => pderiv j (fun t => u t a) z) y) x :=
    fun i j => (((hP x hx).2.2 i j b a).mul (hd2a a i j)).differentiableAt (by simp)
  rw [pderiv_add d (h0d.fun_add (DifferentiableAt.fun_sum fun i _ => h1d i))
        (DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => h2d i j),
    pderiv_add d h0d (DifferentiableAt.fun_sum fun i _ => h1d i),
    pderiv_mul d (((hP x hx).1 b a).differentiableAt (by simp)) ((hua a).differentiableAt (by simp)),
    pderiv_sum Finset.univ d fun i _ => h1d i,
    pderiv_sum Finset.univ d fun i _ => DifferentiableAt.fun_sum fun j _ => h2d i j]
  have h1_mul : ∀ i, pderiv d (fun y => P.c1 i y b a * pderiv i (fun z => u z a) y) x =
      pderiv d (fun y => P.c1 i y b a) x * pderiv i (fun z => u z a) x +
      P.c1 i x b a * pderiv d (fun y => pderiv i (fun z => u z a) y) x := fun i =>
    pderiv_mul d (((hP x hx).2.1 i b a).differentiableAt (by simp)) ((hda a i).differentiableAt (by simp))
  have h2_mul : ∀ i, pderiv d (fun y => ∑ j : Fin n, P.c2 i j y b a *
        pderiv i (fun z => pderiv j (fun t => u t a) z) y) x =
      ∑ j : Fin n, (pderiv d (fun y => P.c2 i j y b a) x *
          pderiv i (fun z => pderiv j (fun t => u t a) z) x +
        P.c2 i j x b a *
          pderiv d (fun y => pderiv i (fun z => pderiv j (fun t => u t a) z) y) x) := fun i => by
    rw [pderiv_sum Finset.univ d fun j _ => h2d i j]
    exact Finset.sum_congr rfl fun j _ =>
      pderiv_mul d (((hP x hx).2.2 i j b a).differentiableAt (by simp)) ((hd2a a i j).differentiableAt (by simp))
  simp_rw [h1_mul, h2_mul, Finset.sum_add_distrib, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h2_ite : ∑ i : Fin n, ∑ j : Fin n,
      (if i = d then P.c1 j x b a * pderiv i (fun y => pderiv j (fun z => u z a) y) x else 0) =
      ∑ j : Fin n, P.c1 j x b a * pderiv d (fun y => pderiv j (fun z => u z a) y) x := by
    have hin : ∀ i, ∑ j : Fin n,
        (if i = d then P.c1 j x b a * pderiv i (fun y => pderiv j (fun z => u z a) y) x else 0) =
        if i = d then ∑ j : Fin n, P.c1 j x b a * pderiv d (fun y => pderiv j (fun z => u z a) y) x else 0 :=
      fun i => by by_cases hi : i = d <;> simp [hi]
    simp_rw [hin]; simp
  have h3_ite : ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
      (if i = d then P.c2 j l x b a *
        pderiv i (fun y => pderiv j (fun z => pderiv l (fun t => u t a) z) y) x else 0) =
      ∑ j : Fin n, ∑ l : Fin n, P.c2 j l x b a *
        pderiv d (fun y => pderiv j (fun z => pderiv l (fun t => u t a) z) y) x := by
    have hin : ∀ i, ∑ j : Fin n, ∑ l : Fin n,
        (if i = d then P.c2 j l x b a *
          pderiv i (fun y => pderiv j (fun z => pderiv l (fun t => u t a) z) y) x else 0) =
        if i = d then ∑ j : Fin n, ∑ l : Fin n, P.c2 j l x b a *
          pderiv d (fun y => pderiv j (fun z => pderiv l (fun t => u t a) z) y) x else 0 :=
      fun i => by by_cases hi : i = d <;> simp [hi]
    simp_rw [hin]; simp
  rw [h2_ite, h3_ite]; ring

lemma smoothOn_zero (U : Set (Vec n)) : (zero : DiffOp3 n ι κ).SmoothOn U :=
  fun _ _ => ⟨fun _ _ => contDiffAt_const, fun _ _ _ => contDiffAt_const,
    fun _ _ _ _ => contDiffAt_const, fun _ _ _ _ _ => contDiffAt_const⟩

lemma smoothOn_add {P Q : DiffOp3 n ι κ} {U : Set (Vec n)} (hP : P.SmoothOn U) (hQ : Q.SmoothOn U) :
    (P.add Q).SmoothOn U := fun x hx =>
  ⟨fun b a => ((hP x hx).1 b a).add ((hQ x hx).1 b a),
   fun i b a => ((hP x hx).2.1 i b a).add ((hQ x hx).2.1 i b a),
   fun i j b a => ((hP x hx).2.2.1 i j b a).add ((hQ x hx).2.2.1 i j b a),
   fun i j l b a => ((hP x hx).2.2.2 i j l b a).add ((hQ x hx).2.2.2 i j l b a)⟩

lemma smoothOn_neg {P : DiffOp3 n ι κ} {U : Set (Vec n)} (hP : P.SmoothOn U) :
    P.neg.SmoothOn U := fun x hx =>
  ⟨fun b a => ((hP x hx).1 b a).neg,
   fun i b a => ((hP x hx).2.1 i b a).neg,
   fun i j b a => ((hP x hx).2.2.1 i j b a).neg,
   fun i j l b a => ((hP x hx).2.2.2 i j l b a).neg⟩

lemma smoothOn_sub {P Q : DiffOp3 n ι κ} {U : Set (Vec n)} (hP : P.SmoothOn U) (hQ : Q.SmoothOn U) :
    (P.sub Q).SmoothOn U := smoothOn_add hP (smoothOn_neg hQ)

lemma smoothOn_leftMul [Fintype κ] {A : Vec n → Matrix μ κ ℝ} {P : DiffOp3 n ι κ} {U : Set (Vec n)}
    (hA : ∀ x ∈ U, ∀ c b, ContDiffAt ℝ ∞ (fun y => A y c b) x) (hP : P.SmoothOn U) :
    (leftMul A P).SmoothOn U := fun x hx =>
  ⟨fun c a => ContDiffAt.sum fun b _ => (hA x hx c b).mul ((hP x hx).1 b a),
   fun i c a => ContDiffAt.sum fun b _ => (hA x hx c b).mul ((hP x hx).2.1 i b a),
   fun i j c a => ContDiffAt.sum fun b _ => (hA x hx c b).mul ((hP x hx).2.2.1 i j b a),
   fun i j l c a => ContDiffAt.sum fun b _ => (hA x hx c b).mul ((hP x hx).2.2.2 i j l b a)⟩

lemma smoothOn_pderivLeftOfDiffOp2 {P : DiffOp2 n ι κ} {U : Set (Vec n)} (d : Fin n)
    (hP : P.SmoothOn U) : (pderivLeftOfDiffOp2 d P).SmoothOn U := fun x hx => by
  refine ⟨fun b a => pderiv_contDiffAt d ((hP x hx).1 b a),
    fun i b a => ?_, fun i j b a => ?_, fun i j l b a => ?_⟩
  · have h_ite : ContDiffAt ℝ ∞ (fun y => if i = d then P.c0 y b a else 0) x := by
      split_ifs; exact (hP x hx).1 b a; exact contDiffAt_const
    exact h_ite.add (pderiv_contDiffAt d ((hP x hx).2.1 i b a))
  · have h_ite : ContDiffAt ℝ ∞ (fun y => if i = d then P.c1 j y b a else 0) x := by
      split_ifs; exact (hP x hx).2.1 j b a; exact contDiffAt_const
    exact h_ite.add (pderiv_contDiffAt d ((hP x hx).2.2 i j b a))
  · dsimp only [pderivLeftOfDiffOp2]
    split_ifs; exact (hP x hx).2.2 j l b a; exact contDiffAt_const

lemma adj_apply_inl_eq_restrictInl [Fintype κ] {ι₁ ι₂ : Type*}
    (P : DiffOp3 n (ι₁ ⊕ ι₂) κ)
    (hc3 : ∀ i j l y b a, P.c3 i j l y b (Sum.inl a) = 0)
    (w : Vec n → (κ → ℝ)) (x : Vec n) (a : ι₁) :
    P.adj.apply w x (Sum.inl a) = P.restrictInlToDiffOp2.adj.apply w x a := by
  have hpd0 : ∀ (m : Fin n) (y : Vec n), pderiv m (fun _ : Vec n => (0 : ℝ)) y = 0 :=
    fun m y => pderiv_const m (0 : ℝ) y
  unfold apply DiffOp2.apply
  refine Finset.sum_congr rfl fun b _ => ?_
  have hc0 : P.adj.c0 x (Sum.inl a) b = P.restrictInlToDiffOp2.adj.c0 x a b := by
    simp [adj, DiffOp2.adj, restrictInlToDiffOp2, hc3, hpd0]
  have hc1 : ∀ p, P.adj.c1 p x (Sum.inl a) b = P.restrictInlToDiffOp2.adj.c1 p x a b := fun p => by
    simp [adj, DiffOp2.adj, restrictInlToDiffOp2, hc3, hpd0]
  have hc2 : ∀ p q, P.adj.c2 p q x (Sum.inl a) b = P.restrictInlToDiffOp2.adj.c2 p q x a b :=
    fun p q => by simp [adj, DiffOp2.adj, restrictInlToDiffOp2, hc3, hpd0]
  have hc3' : ∀ p q r, P.adj.c3 p q r x (Sum.inl a) b = 0 := fun p q r => by
    simp [adj, hc3]
  simp only [hc0, hc1, hc2, hc3', zero_mul, Finset.sum_const_zero, add_zero]

def jetVal3 {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (k : ℕ) (hk : 3 ≤ k) (i j l : Fin n) : Tower n k U →L[ℝ] U :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 => R n) U ![eVec i, eVec j, eVec l]).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun a : Fin (k + 1) => Layer n U a.val)
      ⟨3, by omega⟩)

lemma jetVal3_jet {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (k : ℕ) (hk : 3 ≤ k) (i j l : Fin n) {f : R n → U} {x : R n}
    (hf : Reg f x) :
    jetVal3 k hk i j l (jet k f x) = pderiv i (pderiv j (pderiv l f)) x := by
  change iteratedFDeriv ℝ 3 f x ![eVec i, eVec j, eVec l] = pderiv i (pderiv j (pderiv l f)) x
  have hstep1 : iteratedFDeriv ℝ 3 f x ![eVec i, eVec j, eVec l] =
      iteratedFDeriv ℝ 2 (fderiv ℝ f) x ![eVec i, eVec j] (eVec l) := by
    rw [iteratedFDeriv_succ_apply_right]
    have hinit : Fin.init ![eVec i, eVec j, eVec l] = ![eVec i, eVec j] := by
      ext m; fin_cases m <;> rfl
    rw [hinit]
    rfl
  rw [hstep1]
  let evl : (R n →L[ℝ] U) →L[ℝ] U := ContinuousLinearMap.apply ℝ U (eVec l)
  have hfd_cd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.atPt.fderiv_right (m := ∞) (by simp)
  have hevl_eq : iteratedFDeriv ℝ 2 (evl ∘ fderiv ℝ f) x =
      evl.compContinuousMultilinearMap (iteratedFDeriv ℝ 2 (fderiv ℝ f) x) :=
    evl.iteratedFDeriv_comp_left hfd_cd (by simp)
  have h1 : iteratedFDeriv ℝ 2 (fderiv ℝ f) x ![eVec i, eVec j] (eVec l) =
      iteratedFDeriv ℝ 2 (pderiv l f) x ![eVec i, eVec j] := by
    change evl (iteratedFDeriv ℝ 2 (fderiv ℝ f) x ![eVec i, eVec j]) = _
    have h2 : evl (iteratedFDeriv ℝ 2 (fderiv ℝ f) x ![eVec i, eVec j]) =
        iteratedFDeriv ℝ 2 (evl ∘ fderiv ℝ f) x ![eVec i, eVec j] := by
      rw [hevl_eq]; rfl
    exact h2
  rw [h1]
  exact jetVal2_jet 2 le_rfl i j (pderiv_contDiffAt l hf.atPt)

lemma diffOp2_apply_congr_jet2 {ι κ : Type} [Fintype ι] (Q : DiffOp2 n ι κ)
    {u₁ u₂ : Vec n → (ι → ℝ)} {x : Vec n}
    (h1 : Reg u₁ x) (h2 : Reg u₂ x) (hjet : jet 2 u₁ x = jet 2 u₂ x) :
    Q.apply u₁ x = Q.apply u₂ x := by
  have h0 : u₁ x = u₂ x := by
    have := congrArg (jetVal0 2) hjet
    rwa [jetVal0_jet, jetVal0_jet] at this
  have hd1 : ∀ i a, pderiv i (fun y => u₁ y a) x = pderiv i (fun y => u₂ y a) x := fun i a => by
    have h := congrFun (congrArg (jetVal1 2 (by omega) i) hjet) a
    rw [jetVal1_jet, jetVal1_jet,
      ← pderiv_pi_apply i a (h1.atPt.differentiableAt (by simp)),
      ← pderiv_pi_apply i a (h2.atPt.differentiableAt (by simp))] at h
    exact h
  have hd2 : ∀ i j a, pderiv i (fun y => pderiv j (fun z => u₁ z a) y) x =
      pderiv i (fun y => pderiv j (fun z => u₂ z a) y) x := fun i j a => by
    have h := congrFun (congrArg (jetVal2 2 le_rfl i j) hjet) a
    rw [jetVal2_jet 2 le_rfl i j h1.atPt, jetVal2_jet 2 le_rfl i j h2.atPt] at h
    have hpi : ∀ {u : Vec n → (ι → ℝ)}, Reg u x →
        pderiv i (pderiv j u) x a = pderiv i (fun y => pderiv j (fun z => u z a) y) x := fun {u} hu => by
      rw [← pderiv_pi_apply i a ((pderiv_contDiffAt j hu.atPt).differentiableAt (by simp))]
      refine pderiv_congr i ?_
      filter_upwards [hu] with y hy
      exact (pderiv_pi_apply j a (hy.differentiableAt (by simp))).symm
    rw [hpi h1, hpi h2] at h
    exact h
  funext b
  unfold DiffOp2.apply
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [congrFun h0 a, hd1, hd2]

lemma apply_congr_jet3 {ι κ : Type} [Fintype ι] (P : DiffOp3 n ι κ)
    {u₁ u₂ : Vec n → (ι → ℝ)} {x : Vec n}
    (h1 : Reg u₁ x) (h2 : Reg u₂ x) (hjet : jet 3 u₁ x = jet 3 u₂ x) :
    P.apply u₁ x = P.apply u₂ x := by
  have hjet2 : jet 2 u₁ x = jet 2 u₂ x := by
    have := congrArg (truncateTower (by omega : 2 ≤ 3)) hjet
    rwa [truncate_jet, truncate_jet] at this
  have h0 : u₁ x = u₂ x := by
    have := congrArg (jetVal0 2) hjet2
    rwa [jetVal0_jet, jetVal0_jet] at this
  have hd1 : ∀ i a, pderiv i (fun y => u₁ y a) x = pderiv i (fun y => u₂ y a) x := fun i a => by
    have h := congrFun (congrArg (jetVal1 2 (by omega) i) hjet2) a
    rw [jetVal1_jet, jetVal1_jet,
      ← pderiv_pi_apply i a (h1.atPt.differentiableAt (by simp)),
      ← pderiv_pi_apply i a (h2.atPt.differentiableAt (by simp))] at h
    exact h
  have hd2 : ∀ i j a, pderiv i (fun y => pderiv j (fun z => u₁ z a) y) x =
      pderiv i (fun y => pderiv j (fun z => u₂ z a) y) x := fun i j a => by
    have h := congrFun (congrArg (jetVal2 2 le_rfl i j) hjet2) a
    rw [jetVal2_jet 2 le_rfl i j h1.atPt, jetVal2_jet 2 le_rfl i j h2.atPt] at h
    have hpi : ∀ {u : Vec n → (ι → ℝ)}, Reg u x →
        pderiv i (pderiv j u) x a = pderiv i (fun y => pderiv j (fun z => u z a) y) x := fun {u} hu => by
      rw [← pderiv_pi_apply i a ((pderiv_contDiffAt j hu.atPt).differentiableAt (by simp))]
      refine pderiv_congr i ?_
      filter_upwards [hu] with y hy
      exact (pderiv_pi_apply j a (hy.differentiableAt (by simp))).symm
    rw [hpi h1, hpi h2] at h
    exact h
  have hd3 : ∀ i j l a, pderiv i (fun y => pderiv j (fun z => pderiv l (fun w => u₁ w a) z) y) x =
      pderiv i (fun y => pderiv j (fun z => pderiv l (fun w => u₂ w a) z) y) x := fun i j l a => by
    have h := congrFun (congrArg (jetVal3 3 le_rfl i j l) hjet) a
    rw [jetVal3_jet 3 le_rfl i j l h1, jetVal3_jet 3 le_rfl i j l h2] at h
    have hpi : ∀ {u : Vec n → (ι → ℝ)}, Reg u x →
        pderiv i (pderiv j (pderiv l u)) x a =
        pderiv i (fun y => pderiv j (fun z => pderiv l (fun w => u w a) z) y) x := fun {u} hu => by
      rw [← pderiv_pi_apply i a ((pderiv_contDiffAt j (pderiv_contDiffAt l hu.atPt)).differentiableAt (by simp))]
      refine pderiv_congr i ?_
      filter_upwards [eventually_eventually_nhds.mpr hu] with y hy
      rw [← pderiv_pi_apply j a ((pderiv_contDiffAt l hy.self_of_nhds).differentiableAt (by simp))]
      refine pderiv_congr j ?_
      filter_upwards [hy] with z hz
      exact (pderiv_pi_apply l a (hz.differentiableAt (by simp))).symm
    rw [hpi h1, hpi h2] at h
    exact h
  funext b
  unfold apply
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [congrFun h0 a, hd1, hd2, hd3]

end Gromov.Physics.Einstein.Augmented.DiffOp3
end
