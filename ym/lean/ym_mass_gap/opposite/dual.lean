module

public import ym_mass_gap.opposite.angular_budget

/-! A dual criterion for matching one-link predictions with a prescribed cost.
The coefficients are applied to unnormalized masses, including zero prefixes. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real Set
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep
open YMMassGap.MasterAssembly.SU2SchwingerDyson

namespace YMMassGap.Opposite.Field

variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every affine lower bound on the cost holds at the proposed budget. -/
def Tests (f : Ω → E) (g : Ω → ℝ) (p : E) (c : ℝ) :=
  ∀ (l : StrongDual ℝ E) (r u : ℝ), 0 ≤ r →
    (∀ x, l (f x) ≤ u + r*g x) → l p ≤ u + r*c

theorem dual_hull {f : Ω → E} {g : Ω → ℝ} {p : E} {c : ℝ}
    (cf : Continuous f) (cg : Continuous g) :
    Tests f g p c ↔ ∃ z ≤ c, (p,z) ∈ convexHull ℝ (range fun x => (f x,g x)) := by
  let F := fun x => (f x,g x)
  let H := convexHull ℝ (range F)
  constructor
  · intro test
    by_contra no
    have disj : Disjoint H ({p} ×ˢ Iic c) := by
      rw [Set.disjoint_left]
      rintro ⟨x,z⟩ h ⟨rfl : x = p,hz⟩
      exact no ⟨z,hz,h⟩
    obtain ⟨L,u,v,lo,gap,hi⟩ := geometric_hahn_banach_compact_closed
      (convex_convexHull ℝ _) (hull_compact (cf.prodMk cg))
      ((convex_singleton p).prod (convex_Iic c)) (isClosed_singleton.prod isClosed_Iic) disj
    let l := L.comp (ContinuousLinearMap.inl ℝ E ℝ)
    let r := -L (0,1)
    have decomp (x : E) (z : ℝ) : L (x,z) = l x - r*z := by
      have eq : (x,z) = (x,0) + z • ((0,1) : E × ℝ) := by simp
      rw [eq,map_add,map_smul,smul_eq_mul]
      change L (x,0) + z * L (0,1) = L (x,0) - -L (0,1)*z
      ring
    have right (z : ℝ) (hz : z ≤ c) : v < l p - r*z := by
      rw [← decomp]
      exact hi (p,z) ⟨rfl,hz⟩
    have pos : 0 ≤ r := by
      by_contra! h
      have k := right (min c ((l p-v)/r)) (min_le_left _ _)
      have t := (le_div_iff_of_neg h).mp (min_le_right c ((l p-v)/r))
      linarith
    have lower (x : Ω) : l (f x) ≤ u + r*g x := by
      have k : L (f x,g x) < u := lo _ (subset_convexHull ℝ _ (mem_range_self (f:=F) x))
      rw [decomp] at k
      linarith
    linarith [test l r u pos lower,right c le_rfl]
  · rintro ⟨z,hz,h⟩ l r u hr bd
    obtain ⟨ι,fi,w,a,sub,_,pos,one,repr⟩ := eq_pos_convex_span_of_mem_convexHull h
    choose x eq using fun i => sub (mem_range_self (f:=w) i)
    have hp := congrArg Prod.fst repr
    have hq := congrArg Prod.snd repr
    simp only [Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,← eq,smul_eq_mul] at hp hq
    have b := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_left (bd (x i)) (pos i).le
    simp_rw [mul_add,mul_left_comm (a _) r _,Finset.sum_add_distrib,← Finset.sum_mul,
      ← Finset.mul_sum,one,hq] at b
    rw [← hp,map_sum]
    simp_rw [map_smul,smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left hz hr]


variable {J : Type} [Fintype J] {L T : ℕ} [NeZero L] [NeZero T]
  (M : Observation SU2 J) (e : Link4 L T) (b : ℝ) (F G : Config4 L T → ℝ)

def prediction (a : SU2 × SU2) : (J → ℝ) × (J → ℝ) :=
  (wilsonExpect4 L T b F • reading M (axis (6*|b|) a.1),
   wilsonExpect4 L T b G • reading M (axis (6*|b|) a.2))

def displacement (a : SU2 × SU2) := qnormSq (a.1.1-a.2.1)

def observed : (J → ℝ) × (J → ℝ) :=
  (fun j => wilsonExpect4 L T b (fun U => M.mask j (U e)*F U),
   fun j => wilsonExpect4 L T b (fun U => M.mask j (U e)*G U))

def Price (c : ℝ) :=
  Tests (prediction M b F G) displacement (observed M e b F G) c

lemma prediction_cont : Continuous (prediction M b F G) := by
  have k : Continuous (fun a : SU2 => reading M (axis (6*|b|) a)) :=
    continuous_pi fun i => (cont_reading M i).comp
      (cont_axis.comp (continuous_const.prodMk continuous_id'))
  exact ((k.comp continuous_fst).const_smul (wilsonExpect4 L T b F)).prodMk
    ((k.comp continuous_snd).const_smul (wilsonExpect4 L T b G))

lemma representation (d : Directions) :
    Fits d M e b F G ↔
      (∑ i, d.w i • (prediction M b F G (d.a i,d.b i), displacement (d.a i,d.b i))) =
        (observed M e b F G,d.energy) := by
  rw [Prod.ext_iff,Prod.ext_iff]
  simp only [Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    prediction,observed,Directions.energy,displacement,and_true,funext_iff,
    Finset.sum_apply,Pi.smul_apply]
  simp_rw [mul_left_comm (d.w _) (wilsonExpect4 _ _ _ _) _,← Finset.mul_sum]
  exact ⟨fun h => ⟨fun j => (h.left j).symm,fun j => (h.right j).symm⟩,
    fun h => ⟨fun j => (h.1 j).symm,fun j => (h.2 j).symm⟩⟩

theorem price_iff (c : ℝ) :
    Price M e b F G c ↔ ∃ d : Directions, Fits d M e b F G ∧ d.energy ≤ c ∧
      Fintype.card d.S ≤ 2*Fintype.card J + 2 := by
  have cd : Continuous displacement := by unfold displacement qnormSq qdot;fun_prop
  rw [Price,dual_hull (prediction_cont M b F G) cd]
  constructor
  · rintro ⟨z,hz,h⟩
    rw [hull_image] at h
    obtain ⟨n,h⟩ := Set.mem_iUnion.mp h
    obtain ⟨hn,⟨⟨w,a⟩,eq⟩⟩ := Set.mem_iUnion.mp h
    let d : Directions := {
      S := Fin n
      w := w.val
      nn := w.property.1
      unit := w.property.2
      a := fun i => (a i).1
      b := fun i => (a i).2 }
    have en := congrArg Prod.snd eq
    simp only [Prod.snd_sum,Prod.smul_snd,smul_eq_mul] at en
    change d.energy = z at en
    refine ⟨d,(representation M e b F G d).mpr ?_,en.trans_le hz,?_⟩
    · rw [en]
      exact eq
    · change Fintype.card (Fin n) ≤ _
      rw [Fintype.card_fin]
      simp only [mem_Iic,Module.finrank_prod,Module.finrank_pi,Module.finrank_self] at hn
      omega
  · rintro ⟨d,h,hc,_⟩
    refine ⟨d.energy,hc,?_⟩
    rw [← (representation M e b F G d).mp h]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => d.nn i)
      d.unit (fun i _ => subset_convexHull ℝ _ (mem_range_self (d.a i,d.b i)))


theorem price_of_fits {d : Directions} (h : Fits d M e b F G) {c : ℝ} (hc : d.energy ≤ c) :
    Price M e b F G c := by
  have cd : Continuous displacement := by unfold displacement qnormSq qdot;fun_prop
  rw [Price,dual_hull (prediction_cont M b F G) cd]
  refine ⟨d.energy,hc,?_⟩
  rw [← (representation M e b F G d).mp h]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => d.nn i)
    d.unit (fun i _ => subset_convexHull ℝ _ (mem_range_self (d.a i,d.b i)))

/-- Once a prediction has any representation, the dual multiplier
on displacement may be fixed to one. -/
theorem fixed_price {c : ℝ} (feasible : ∃ d : Directions, Fits d M e b F G) :
    Price M e b F G c ↔
      ∀ (l : StrongDual ℝ ((J → ℝ) × (J → ℝ))) (u : ℝ),
        (∀ x, l (prediction M b F G x) ≤ u + displacement x) →
          l (observed M e b F G) ≤ u + c := by
  constructor
  · intro test l u bd
    simpa only [one_mul] using test l 1 u zero_le_one (by simpa only [one_mul] using bd)
  · intro test l r u hr bd
    rcases hr.eq_or_lt with h|h
    · obtain ⟨d,fit⟩ := feasible
      subst r
      simpa using price_of_fits M e b F G fit le_rfl l 0 u le_rfl bd
    · have h' := test (r⁻¹ • l) (r⁻¹*u) (by
        intro x
        change r⁻¹ * l (prediction M b F G x) ≤ _
        have v := mul_le_mul_of_nonneg_left (bd x) (inv_nonneg.mpr hr)
        rwa [mul_add,inv_mul_cancel_left₀ h.ne'] at v)
      change r⁻¹ * l (observed M e b F G) ≤ _ at h'
      have v := mul_le_mul_of_nonneg_left h' hr
      rwa [mul_add,mul_inv_cancel_left₀ h.ne',mul_inv_cancel_left₀ h.ne'] at v

end YMMassGap.Opposite.Field

namespace YMMassGap.Opposite
open YMMassGap.Opposite.Field Reveal
variable {L T : ℕ} [NeZero L] [NeZero T]
  {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem priced_step {b : ℝ} {e : Link4 L T} (M : Observation SU2 J)
    {A B : I → Config4 L T → ℝ} {c : ℝ}
    (prev : Angular b (fun i => wilsonExpect4 L T b (A i))
      (fun i => wilsonExpect4 L T b (B i)) c)
    (na : ∀ i U, 0 ≤ A i U) (nb : ∀ i U, 0 ≤ B i U)
    (r : I × J ≃ K) (z : I → ℝ) (fit : ∀ i, Price M e b (A i) (B i) (z i)) :
    ∃ c' ≤ c + ∑ i, √(wilsonExpect4 L T b (A i))*√(wilsonExpect4 L T b (B i))*z i,
      Angular b (fun k => wilsonExpect4 L T b (Reveal.extend M e A r k))
        (fun k => wilsonExpect4 L T b (Reveal.extend M e B r k)) c' := by
  choose d f bound using fun i => (price_iff _ _ _ _ _ _).mp (fit i)
  refine ⟨_,?_,Angular.step M prev na nb r d f⟩
  exact add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (bound i).1 (by positivity))

end YMMassGap.Opposite
