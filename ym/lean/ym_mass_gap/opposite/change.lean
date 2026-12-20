module

public import ym_mass_gap.opposite.reserve
public import ym_mass_gap.opposite.schedule

/-! A one-link sufficient condition involving just the signed change
of shell predictions. The background component is automatic. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real Set
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Opposite.Field

variable {I : Type} [Fintype I] (M : Observation SU2 I)

theorem uniform_shell (R : ℝ) :
    (∫ a, reading M (axis R a) ∂su2Haar) = reading M 0 := by
  have c : Continuous (fun a => reading M (axis R a)) :=
    continuous_pi fun i => (cont_reading M i).comp
      (cont_axis.comp (continuous_const.prodMk continuous_id'))
  have int : Integrable (fun a => reading M (axis R a)) su2Haar :=
    c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have p := zp (axis R 1)
  rw [z_axis] at p
  ext i
  let l := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I => ℝ) i
  obtain ⟨f,cf,eq⟩ := linear_test M l
  change l (∫ a, reading M (axis R a) ∂su2Haar) = l (reading M 0)
  rw [← l.integral_comp_comm int]
  simp_rw [eq,z_axis,integral_div]
  have h := spherical cf 0 R
  simp only [zero_add] at h
  rw [h,mul_div_cancel_right₀ _ p.ne',z_zero,div_one]

variable {L T : ℕ} [NeZero L] [NeZero T]
  (b : ℝ) (e : Link4 L T) (F G : Config4 L T → ℝ)

def liftPair : (I → ℝ) →L[ℝ] ((I → ℝ) × (I → ℝ)) :=
  ((wilsonExpect4 L T b F) • ContinuousLinearMap.id ℝ (I → ℝ)).prod
    ((wilsonExpect4 L T b G) • ContinuousLinearMap.id ℝ (I → ℝ))

theorem lifted {p : I → ℝ} (hp : p ∈ convexHull ℝ (range fun a => reading M (axis (6*|b|) a))) :
    liftPair (I:=I) b F G p ∈ convexHull ℝ (range (diagonal M b F G)) := by
  rw [hull_image] at hp
  obtain ⟨n,h⟩ := Set.mem_iUnion.mp hp
  obtain ⟨_,⟨⟨w,a⟩,rfl⟩⟩ := Set.mem_iUnion.mp h
  rw [map_sum]
  simp_rw [map_smul]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => w.property.1 i)
    w.property.2 (fun i _ => subset_convexHull ℝ _ (mem_range_self (a i)))

def Change (ε : ℝ) :=
  ∀ q : I → ℝ, (∀ i, wilsonExpect4 L T b (fun U => M.mask i (U e)*G U) =
      wilsonExpect4 L T b G * q i) →
    ∃ h : SU2 → ℝ, Continuous h ∧ (∀ u, |h u| ≤ ε) ∧ (∫ u, h u ∂su2Haar) = 0 ∧
      observed M e b F G = liftPair b F G q +
        (∫ u, h u • first M b F G u ∂su2Haar)

theorem spread_of_change (hL : 2 ≤ L) (hT : 2 ≤ T) (sp : e.2 ≠ 3) (hb : 3 ≤ |b|)
    (cg : Continuous G) (ng : ∀ U, 0 ≤ G U) (fixed : ∀ U, G (flip e U) = G U)
    (og : Blind e G) {ε : ℝ} (change : Change M b e F G ε) :
    Spread M e b F G (reserve b) ε := by
  obtain ⟨p,hp,r⟩ := fresh_reserve M b e hL hT sp hb cg ng fixed og
  let q := (1-reserve b) • p + reserve b • reading M 0
  obtain ⟨h,ch,uh,mh,eq⟩ := change q r
  refine ⟨_,lifted M b F G hp,h,ch,uh,mh,?_⟩
  have c : Continuous (fun a => reading M (axis (6*|b|) a)) :=
    continuous_pi fun i => (cont_reading M i).comp
      (cont_axis.comp (continuous_const.prodMk continuous_id'))
  have int : Integrable (fun a => reading M (axis (6*|b|) a)) su2Haar :=
    c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have t := (liftPair (I:=I) b F G).integral_comp_comm int
  rw [uniform_shell] at t
  change (∫ a, diagonal M b F G a ∂su2Haar) = liftPair b F G (reading M 0) at t
  rw [eq,t]
  unfold q
  rw [map_add,map_smul,map_smul]

theorem change_price (hL : 2 ≤ L) (hT : 2 ≤ T) (sp : e.2 ≠ 3) (hb : 3 ≤ |b|)
    (cf : Continuous F) (nf : ∀ U, 0 ≤ F U) (of' : Blind e F)
    (cg : Continuous G) (ng : ∀ U, 0 ≤ G U) (fixed : ∀ U, G (flip e U) = G U)
    (og : Blind e G) {ε : ℝ} (small : 2*ε ≤ reserve b) (change : Change M b e F G ε) :
    Price M e b F G (4*π^2*ε^2/reserve b) :=
  fresh_price M e b F G (reserve_bounds b).1 (reserve_bounds b).2.le small hL hT
    cf nf of' cg ng og (spread_of_change M b e F G hL hT sp hb cg ng fixed og change)

end YMMassGap.Opposite.Field

namespace YMMassGap.Opposite.Schedule
open YMMassGap.Opposite.Field Reveal Torus

variable {L t : ℕ} [NeZero L] [NeZero (2*t)] {K P : Type} [Fintype K] [Fintype P]
  {b : ℝ} (ht : 0 < t) (M : Observation SU2 K) (N : Observation (Spatial L) P)

theorem conditional_price (hL : 2 ≤ L) (hb : 3 ≤ |b|) {S : Finset (Edges L)} {j : Edges L}
    (fresh : j ∉ S) (i : Hist S K P) {ε : ℝ} (small : 2*ε ≤ reserve b)
    (test : Change M b (link t j) (weight M (link t) (farMask N ht) S i)
        (weight M (link t) (erased b ht N) S i) ε) :
    Price M (link t j) b (weight M (link t) (farMask N ht) S i)
        (weight M (link t) (erased b ht N) S i) (4*π^2*ε^2/reserve b) := by
  have sp (k : Edges L) : (link t k).2 ≠ 3 := by
    change k.2.castSucc ≠ 3
    exact Fin.castSucc_ne_last _
  have nf : ∀ i U, 0 ≤ farMask N ht i U := fun i U => N.nn i _
  have ng : ∀ i U, 0 ≤ erased b ht N i U := fun i _ => expectation_nn b (nf i)
  have inj : Function.Injective (link (L:=L) t) := by
    rintro ⟨⟨a,b,c⟩,i⟩ ⟨⟨d,f,g⟩,j⟩
    simp [link]
  have off (i) : Blind (link t j) (farMask N ht i) := by
    intro U u
    apply congrArg (N.mask i)
    funext k
    have ne : ((k.1.1,k.1.2.1,k.1.2.2,middleAt t ht),k.2.castSucc) ≠ link t j := by
      intro eq
      have d := congrArg (fun e => e.1.2.2.2.val) eq
      simp [link,middleAt] at d
      omega
    exact Function.update_of_ne ne _ _
  refine change_price M b (link t j) _ _ hL (by omega) (sp j) hb
    (cont (fun i => (N.cont i).comp (read_cont _)) S i) (positive M _ _ nf S i)
    (blind inj off fresh i) (cont (fun _ => continuous_const) S i)
    (positive M _ _ ng S i) ?_ (blind inj (fun _ _ _ => rfl) fresh i) small test
  intro U
  unfold weight
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  have ne : link t k ≠ ((link t j).1,3) := fun h => sp k (congrArg Prod.snd h)
  simp only [Field.flip,MasterAssembly.SU2SchwingerDyson.singleLinkMul,ne,↓reduceIte]

theorem change_step (hL : 2 ≤ L) (hb : 3 ≤ |b|) {S : Finset (Edges L)} {j : Edges L}
    (fresh : j ∉ S) {c : ℝ}
    (prev : Paid M (link t) (farMask N ht) (erased b ht N) b S c)
    (ε : Hist S K P → ℝ) (small : ∀ i, 2*ε i ≤ reserve b)
    (test : ∀ i, Change M b (link t j) (weight M (link t) (farMask N ht) S i)
        (weight M (link t) (erased b ht N) S i) (ε i)) :
    Paid M (link t) (farMask N ht) (erased b ht N) b (insert j S)
      (c + ∑ i, √(wilsonExpect4 L (2*t) b (weight M (link t) (farMask N ht) S i))*
        √(wilsonExpect4 L (2*t) b (weight M (link t) (erased b ht N) S i))*
        (4*π^2*(ε i)^2/reserve b)) :=
  Paid.step fresh prev _ (fun i => conditional_price ht M N hL hb fresh i (small i) (test i))

end YMMassGap.Opposite.Schedule
