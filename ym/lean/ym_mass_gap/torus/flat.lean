module

public import ym_mass_gap.torus.factors

/-!
# The volume of nearly flat gauge fields

How large is the set of gauge fields on a torus whose plaquettes all lie near
one? Choose one link crossing the seam in each direction and let it vary in a
ball P. Let every other link vary in a smaller ball around the link of the same
direction, or around one if it does not cross the seam. Gauge transformations
enlarge this set. Those which keep a field inside move all sites by almost the
same group element, so they form a small set. Averaging over the gauge group
then bounds the volume of the nearly flat fields from below.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Set Real Topology Filter
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep
open scoped Classical ENNReal

namespace YMMassGap.Torus

/-- A periodic grid cut open along a seam. The links which do not cross the
seam connect every site to the base. -/
structure Frame {W ι : Type} (u : ι → W → W) (L : ℕ) where
  comm : ∀ i j p, u i (u j p) = u j (u i p)
  wrap : W × ι → Prop
  same : ∀ p i j, i ≠ j → (wrap (u j p,i) ↔ wrap (p,i))
  root : ι → W
  cross : ∀ i, wrap (root i,i)
  base : W
  level : W → ℕ
  le : ∀ p, level p ≤ L
  step : ∀ p, p ≠ base → ∃ q i, ¬ wrap (q,i) ∧ u i q = p ∧ level q < level p

variable {G : Type} [Group G] {W ι : Type} {u : ι → W → W} {L : ℕ}

/-- The link next to which a given link has to lie. -/
def Frame.anchor (F : Frame u L) (U : W × ι → G) (l : W × ι) : G :=
  if F.wrap l then U (F.root l.2,l.2) else 1

/-- Seam links in P, and all links within Q of their anchors. -/
def Frame.seeds (F : Frame u L) (P Q : Set G) : Set (W × ι → G) :=
  {U | (∀ i, U (F.root i,i) ∈ P) ∧ ∀ l, (F.anchor U l)⁻¹ * U l ∈ Q}

/-- The action of gauge transformations. -/
def act (u : ι → W → W) (g : W → G) (U : W × ι → G) : W × ι → G :=
  fun l => g l.1 * U l * (g (u l.2 l.1))⁻¹

theorem hol_act (comm : ∀ i j p, u i (u j p) = u j (u i p)) (g : W → G) (U : W × ι → G)
    (p : W) (i j : ι) : hol u (act u g U) p i j = g p * hol u U p i j * (g p)⁻¹ := by
  unfold hol act
  dsimp only
  rw [comm j i p]
  group

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem Frame.anchor_cont (F : Frame u L) (l : W × ι) :
    Continuous fun U : W × ι → G => F.anchor U l := by
  unfold Frame.anchor
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

theorem Frame.seeds_closed (F : Frame u L) {P Q : Set G} (hP : IsClosed P) (hQ : IsClosed Q) :
    IsClosed (F.seeds P Q) := by
  have e : F.seeds P Q = (⋂ i, (fun U : W × ι → G => U (F.root i,i)) ⁻¹' P) ∩
      ⋂ l, (fun U : W × ι → G => (F.anchor U l)⁻¹ * U l) ⁻¹' Q := by
    ext U
    simp [Frame.seeds]
  rw [e]
  exact (isClosed_iInter fun i => hP.preimage (continuous_apply _)).inter
    (isClosed_iInter fun l => hQ.preimage ((F.anchor_cont l).inv.mul (continuous_apply l)))

theorem act_cont [Finite W] [Finite ι] :
    Continuous fun q : (W → G) × (W × ι → G) => act u q.1 q.2 := by
  refine continuous_pi fun l => ?_
  unfold act
  fun_prop

variable [Fintype W] [Fintype ι] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsProbabilityMeasure ν]
  [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] [ν.IsInvInvariant]

/-- The volume of the seeds is the product over all links. -/
theorem Frame.seeds_volume (F : Frame u L) {P Q : Set G} (hP : IsClosed P) (hQ : IsClosed Q)
    (one : 1 ∈ Q) : ν P ^ Fintype.card ι * ν Q ^ (Fintype.card (W × ι) - Fintype.card ι) ≤
      links ν (W × ι) (F.seeds P Q) := by
  let R : Finset (W × ι) := Finset.univ.image fun i => (F.root i,i)
  have hR : R.card = Fintype.card ι := by
    rw [Finset.card_image_of_injective _ fun i j h => (Prod.ext_iff.mp h).2, Finset.card_univ]
  have hm := (F.seeds_closed hP hQ).measurableSet
  have m : MeasurePreserving (fun p : (W × ι → G) × (W × ι → G) => R.piecewise p.1 p.2)
      ((links ν (W × ι)).prod (links ν (W × ι))) (links ν (W × ι)) := by
    convert mixed (ν := ν) R
  let A : Set (W × ι → G) := univ.pi fun l => if l ∈ R then P else univ
  have hA : links ν (W × ι) A = ν P ^ Fintype.card ι := by
    rw [Measure.pi_pi]
    have e (l : W × ι) : ν (if l ∈ R then P else univ) = if l ∈ R then ν P else 1 := by
      split_ifs <;> simp
    simp_rw [e]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, hR]
  have sect (U : W × ι → G) (hU : U ∈ A) :
      ν Q ^ (Fintype.card (W × ι) - Fintype.card ι) ≤
        links ν (W × ι) (Prod.mk U ⁻¹' ((fun p : (W × ι → G) × (W × ι → G) =>
          R.piecewise p.1 p.2) ⁻¹' F.seeds P Q)) := by
    let B : Set (W × ι → G) := univ.pi fun l =>
      if l ∈ R then univ else (fun x => (F.anchor U l)⁻¹ * x) ⁻¹' Q
    have hB : links ν (W × ι) B = ν Q ^ (Fintype.card (W × ι) - Fintype.card ι) := by
      rw [Measure.pi_pi]
      have e (l : W × ι) : ν (if l ∈ R then univ else (fun x => (F.anchor U l)⁻¹ * x) ⁻¹' Q) =
          if l ∈ R then 1 else ν Q := by
        split_ifs
        · simp
        · exact measure_preimage_mul ν _ Q
      simp_rw [e]
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
      congr 1
      rw [← hR, Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
        Finset.card_univ]
      congr 2
      ext l
      simp
    rw [← hB]
    refine measure_mono fun V hV => ?_
    have roots (i : ι) : R.piecewise U V (F.root i,i) = U (F.root i,i) := by
      have : (F.root i,i) ∈ R := Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩
      simp [Finset.piecewise,this]
    have anch (l : W × ι) : F.anchor (R.piecewise U V) l = F.anchor U l := by
      unfold Frame.anchor
      split_ifs
      · exact roots _
      · rfl
    refine ⟨fun i => ?_,fun l => ?_⟩
    · dsimp only
      rw [roots]
      have := hU (F.root i,i) (mem_univ _)
      simpa [Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩,R] using this
    · dsimp only
      rw [anch]
      by_cases h : l ∈ R
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
        rw [roots]
        unfold Frame.anchor
        rw [ite_eq_left (F.cross i), inv_mul_cancel]
        exact one
      · have := hV l (mem_univ _)
        simpa [Finset.piecewise,h] using this
  calc
    _ = ∫⁻ U, A.indicator (fun _ => ν Q ^ (Fintype.card (W × ι) - Fintype.card ι)) U
        ∂links ν (W × ι) := by
      have hAm : MeasurableSet A := MeasurableSet.univ_pi fun l => by
        split_ifs
        · exact hP.measurableSet
        · exact MeasurableSet.univ
      rw [lintegral_indicator hAm, setLIntegral_const, hA, mul_comm]
    _ ≤ ∫⁻ U, links ν (W × ι) (Prod.mk U ⁻¹' ((fun p : (W × ι → G) × (W × ι → G) =>
          R.piecewise p.1 p.2) ⁻¹' F.seeds P Q)) ∂links ν (W × ι) := by
      refine lintegral_mono fun U => ?_
      by_cases h : U ∈ A
      · rw [indicator_of_mem h]
        exact sect U h
      · rw [indicator_of_notMem h]
        exact zero_le
    _ = _ := (Measure.prod_apply (m.measurable hm)).symm.trans
      (m.measure_preimage hm.nullMeasurableSet)

/-- Fields related by gauge transformations to the seeds fill a set which is
larger by the inverse of the volume q of the transformations left over. -/
theorem orbit_volume {S₀ S : Set (W × ι → G)} (h₀ : IsClosed S₀) (hS : MeasurableSet S)
    (sub : ∀ g U, act u g U ∈ S₀ → U ∈ S) {q : ℝ≥0∞}
    (few : ∀ U, links ν W {g | act u g U ∈ S₀} ≤ q) :
    links ν (W × ι) S₀ ≤ q * links ν (W × ι) S := by
  have hm : MeasurableSet {p : (W → G) × (W × ι → G) | act u p.1 p.2 ∈ S₀} :=
    (h₀.preimage act_cont).measurableSet
  have turn (g : W → G) : MeasurePreserving (act u g) (links ν (W × ι)) (links ν (W × ι)) :=
    measurePreserving_pi _ _ fun l =>
      (measurePreserving_mul_right ν _).comp (measurePreserving_mul_left ν _)
  calc
    _ = ∫⁻ g, links ν (W × ι) (Prod.mk g ⁻¹' {p | act u p.1 p.2 ∈ S₀}) ∂links ν W := by
      have e (g : W → G) : links ν (W × ι) (Prod.mk g ⁻¹' {p | act u p.1 p.2 ∈ S₀}) =
          links ν (W × ι) S₀ := (turn g).measure_preimage h₀.measurableSet.nullMeasurableSet
      simp_rw [e]
      simp
    _ = ∫⁻ U, links ν W ((fun g => (g,U)) ⁻¹' {p | act u p.1 p.2 ∈ S₀}) ∂links ν (W × ι) :=
      (Measure.prod_apply hm).symm.trans (Measure.prod_apply_symm hm)
    _ ≤ ∫⁻ U, S.indicator (fun _ => q) U ∂links ν (W × ι) := by
      refine lintegral_mono fun U => ?_
      by_cases h : U ∈ S
      · rw [indicator_of_mem h]
        exact few U
      · rw [indicator_of_notMem h]
        refine (measure_mono_null (fun g hg => h (sub g U hg)) measure_empty).le
    _ = _ := by rw [lintegral_indicator hS, setLIntegral_const]

/-- Transformations which keep a field among the seeds are nearly constant. -/
theorem Frame.few (F : Frame u L) {δ : G → ℝ} (cont : Continuous δ)
    (mul : ∀ g h, δ (g*h) ≤ δ g + δ h) (inv : ∀ g, δ g⁻¹ = δ g)
    (conj : ∀ g h, δ (h*g*h⁻¹) = δ g) (one : δ 1 = 0) {P Q : Set G} {r : ℝ} (hr : 0 ≤ r)
    (near : ∀ g ∈ Q, δ g ≤ r) (U : W × ι → G) :
    links ν W {g | act u g U ∈ F.seeds P Q} ≤
      ν {x | δ x ≤ 2*L*r} ^ (Fintype.card W - 1) := by
  let B : Set G := {x | δ x ≤ 2*L*r}
  have hB : IsClosed B := isClosed_le cont continuous_const
  rcases {g | act u g U ∈ F.seeds P Q}.eq_empty_or_nonempty with e|⟨g₀,h₀⟩
  · rw [e, measure_empty]
    exact zero_le
  -- along links off the seam two transformations differ by nearly the same element
  have link (g : W → G) (hg : act u g U ∈ F.seeds P Q) (q : W) (i : ι) (h : ¬ F.wrap (q,i)) :
      δ (act u g U (q,i)) ≤ r := by
    have := near _ (hg.2 (q,i))
    unfold Frame.anchor at this
    rwa [ite_eq_right h, inv_one, one_mul] at this
  let k (g : W → G) (p : W) : G := g p * (g₀ p)⁻¹
  have close (g : W → G) (hg : act u g U ∈ F.seeds P Q) : ∀ n p, F.level p ≤ n →
      δ (k g F.base * (k g p)⁻¹) ≤ 2*n*r := by
    intro n
    induction n with
    | zero =>
      intro p hp
      have e : p = F.base := by
        by_contra ne
        obtain ⟨q,i,_,_,lt⟩ := F.step p ne
        omega
      rw [e, mul_inv_cancel, one]
      simp
    | succ n ih =>
      intro p hp
      by_cases e : p = F.base
      · rw [e, mul_inv_cancel, one]
        positivity
      obtain ⟨q,i,off,rfl,lt⟩ := F.step p e
      have a := ih q (by omega)
      have b : δ (k g q * (k g (u i q))⁻¹) ≤ 2*r := by
        have x := link g₀ h₀ q i off
        have y := link g hg q i off
        have id : k g q * (k g (u i q))⁻¹ = act u g U (q,i) *
            (k g (u i q) * (act u g₀ U (q,i))⁻¹ * (k g (u i q))⁻¹) := by
          unfold k act
          group
        rw [id]
        refine (mul _ _).trans ?_
        rw [conj, inv]
        linarith only [x,y]
      have id : k g F.base * (k g (u i q))⁻¹ =
          (k g F.base * (k g q)⁻¹) * (k g q * (k g (u i q))⁻¹) := by group
      rw [id]
      refine (mul _ _).trans ?_
      push_cast
      linarith only [a,b]
  let C : Finset W := {F.base}
  have m : MeasurePreserving (fun p : (W → G) × (W → G) => C.piecewise p.1 p.2)
      ((links ν W).prod (links ν W)) (links ν W) := by
    convert mixed (ν := ν) C
  let D : Set (W → G) := {g | ∀ p, p ≠ F.base →
    g F.base * ((g₀ F.base)⁻¹ * g₀ p) * (g p)⁻¹ ∈ B}
  have hD : IsClosed D := by
    have e : D = ⋂ p, ⋂ (_ : p ≠ F.base),
        (fun g : W → G => g F.base * ((g₀ F.base)⁻¹ * g₀ p) * (g p)⁻¹) ⁻¹' B := by
      ext g
      simp [D]
    rw [e]
    refine isClosed_iInter fun p => isClosed_iInter fun _ => hB.preimage ?_
    fun_prop
  have sub : {g | act u g U ∈ F.seeds P Q} ⊆ D := by
    intro g hg p _
    have a := close g hg L p (F.le p)
    have id : k g F.base * (k g p)⁻¹ = g F.base * ((g₀ F.base)⁻¹ * g₀ p) * (g p)⁻¹ := by
      unfold k
      group
    rw [id] at a
    exact a
  refine (measure_mono sub).trans ?_
  rw [← m.measure_preimage hD.measurableSet.nullMeasurableSet,
    Measure.prod_apply (m.measurable hD.measurableSet)]
  have sect (g : W → G) : links ν W (Prod.mk g ⁻¹'
      ((fun p : (W → G) × (W → G) => C.piecewise p.1 p.2) ⁻¹' D)) ≤
        ν B ^ (Fintype.card W - 1) := by
    let a (p : W) : G := g F.base * ((g₀ F.base)⁻¹ * g₀ p)
    have inc : (Prod.mk g ⁻¹' ((fun p : (W → G) × (W → G) => C.piecewise p.1 p.2) ⁻¹' D)) ⊆
        univ.pi fun p => if p = F.base then univ else (fun x => a p * x⁻¹) ⁻¹' B := by
      intro h hh p _
      by_cases e : p = F.base
      · simp [e]
      · have := hh p e
        simpa [C,Finset.piecewise,e] using this
    refine (measure_mono inc).trans ?_
    rw [Measure.pi_pi]
    have e (p : W) : ν (if p = F.base then univ else (fun x => a p * x⁻¹) ⁻¹' B) =
        if p = F.base then 1 else ν B := by
      split_ifs
      · simp
      · exact ((measurePreserving_mul_left ν (a p)).comp (Measure.measurePreserving_inv ν)
          ).measure_preimage hB.measurableSet.nullMeasurableSet
    simp_rw [e]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const,
      show (Finset.univ.filter fun p => ¬ p = F.base) = Finset.univ.erase F.base by ext; simp,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  refine (lintegral_mono sect).trans ?_
  simp [B]

/-- The four-torus cut open at the last coordinate in each direction. -/
def torusFrame {a b c t : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : 0 < t) :
    Frame (shift a b c t) (a+b+c+t) where
  comm i j p := by fin_cases i <;> fin_cases j <;> rfl
  wrap l := ![(l.1.1 : ℕ)+1 = a,(l.1.2.1 : ℕ)+1 = b,(l.1.2.2.1 : ℕ)+1 = c,
    (l.1.2.2.2 : ℕ)+1 = t] l.2
  same p i j h := by fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | rfl
  root _ := (⟨a-1,by omega⟩,⟨b-1,by omega⟩,⟨c-1,by omega⟩,⟨t-1,by omega⟩)
  cross i := by
    fin_cases i
    · exact Nat.sub_add_cancel ha
    · exact Nat.sub_add_cancel hb
    · exact Nat.sub_add_cancel hc
    · exact Nat.sub_add_cancel ht
  base := (⟨0,ha⟩,⟨0,hb⟩,⟨0,hc⟩,⟨0,ht⟩)
  level p := p.1 + p.2.1 + p.2.2.1 + p.2.2.2
  le p := by
    have := p.1.isLt
    have := p.2.1.isLt
    have := p.2.2.1.isLt
    have := p.2.2.2.isLt
    omega
  step := by
    have back {n : ℕ} (x : Fin n) (h : (x : ℕ) ≠ 0) :
        ∃ y : Fin n, (y : ℕ)+1 ≠ n ∧ finRotate n y = x ∧ (y : ℕ) < x := by
      obtain ⟨x,hx⟩ := x
      obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
      dsimp only at h
      refine ⟨⟨x-1,by omega⟩,by dsimp only; omega,?_,by dsimp only; omega⟩
      rw [finRotate_of_lt (show x-1 < m by omega)]
      exact Fin.ext (Nat.sub_add_cancel (by omega))
    rintro ⟨x,y,z,s⟩ ne
    by_cases hx : (x : ℕ) = 0
    · by_cases hy : (y : ℕ) = 0
      · by_cases hz : (z : ℕ) = 0
        · by_cases hs : (s : ℕ) = 0
          · refine absurd ?_ ne
            exact Prod.ext (Fin.ext hx) (Prod.ext (Fin.ext hy) (Prod.ext (Fin.ext hz) (Fin.ext hs)))
          · obtain ⟨q,h₁,h₂,h₃⟩ := back s hs
            exact ⟨(x,y,z,q),3,h₁,congrArg (fun q => (x,y,z,q)) h₂,by dsimp only; omega⟩
        · obtain ⟨q,h₁,h₂,h₃⟩ := back z hz
          exact ⟨(x,y,q,s),2,h₁,congrArg (fun q => (x,y,q,s)) h₂,by dsimp only; omega⟩
      · obtain ⟨q,h₁,h₂,h₃⟩ := back y hy
        exact ⟨(x,q,z,s),1,h₁,congrArg (fun q => (x,q,z,s)) h₂,by dsimp only; omega⟩
    · obtain ⟨q,h₁,h₂,h₃⟩ := back x hx
      exact ⟨(q,y,z,s),0,h₁,congrArg (fun q => (q,y,z,s)) h₂,by dsimp only; omega⟩

/-- Integrate a leaf of the tree last. Each site other than the base costs
one independent Haar factor, regardless of its distance from the base. -/
theorem Frame.tree_few (F : Frame u L) {P Q : Set G} (hQ : IsClosed Q)
    (U : W × ι → G) :
    links ν W {g | act u g U ∈ F.seeds P Q} ≤ ν Q ^ (Fintype.card W - 1) := by
  let D (s : Finset W) : Set (W → G) := {g | ∀ q i, ¬ F.wrap (q,i) →
    u i q ∈ s → F.level q < F.level (u i q) → act u g U (q,i) ∈ Q}
  have closed (s : Finset W) : IsClosed (D s) := by
    have e : D s = ⋂ q, ⋂ i, ⋂ (_ : ¬ F.wrap (q,i)), ⋂ (_ : u i q ∈ s),
        ⋂ (_ : F.level q < F.level (u i q)), (fun g => act u g U (q,i)) ⁻¹' Q := by
      ext g
      simp [D]
    rw [e]
    refine isClosed_iInter fun q => isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => hQ.preimage ?_
    unfold act
    fun_prop
  have bound (s : Finset W) (hs : F.base ∉ s) : links ν W (D s) ≤ ν Q ^ s.card := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      rcases s.eq_empty_or_nonempty with rfl|hne
      · simp only [Finset.card_empty, pow_zero]; exact prob_le_one
      obtain ⟨p,hp,top⟩ := Finset.exists_max_image s F.level hne
      obtain ⟨q,i,off,eq,lt⟩ := F.step p (by rintro rfl; exact hs hp)
      have ne : q ≠ p := fun e => lt.ne (congrArg F.level e)
      let C : Finset W := {p}
      let mix := fun v : (W → G) × (W → G) => C.piecewise v.2 v.1
      have m : MeasurePreserving mix ((links ν W).prod (links ν W)) (links ν W) := by
        convert (mixed (ν := ν) C).comp Measure.measurePreserving_swap
        rfl
      have sec (g : W → G) : links ν W (Prod.mk g ⁻¹' (mix ⁻¹' D s)) ≤
          (D (s.erase p)).indicator (fun _ => ν Q) g := by
        by_cases hg : g ∈ D (s.erase p)
        · rw [indicator_of_mem hg]
          let a := g q * U (q,i)
          have sub : Prod.mk g ⁻¹' (mix ⁻¹' D s) ⊆
              (fun h => a * (h p)⁻¹) ⁻¹' Q := by
            intro h hh
            have he := hh q i off (eq.symm ▸ hp) (by rwa [eq])
            simpa [act,mix,C,Finset.piecewise,eq,ne,a] using he
          refine (measure_mono sub).trans_eq ?_
          exact ((measurePreserving_mul_left ν a).comp ((Measure.measurePreserving_inv ν).comp
            (measurePreserving_eval _ p))).measure_preimage hQ.measurableSet.nullMeasurableSet
        · rw [indicator_of_notMem hg]
          refine (measure_mono_null (fun h hh => hg ?_) measure_empty).le
          intro w j hw hj hl
          obtain ⟨n,mj⟩ := Finset.mem_erase.mp hj
          have nw : w ≠ p := fun e => (not_lt.mpr (top _ mj)) (e ▸ hl)
          simpa [act,mix,C,Finset.piecewise,n,nw] using hh w j hw mj hl
      rw [← m.measure_preimage (closed s).measurableSet.nullMeasurableSet,
        Measure.prod_apply (m.measurable (closed s).measurableSet)]
      refine (lintegral_mono sec).trans ?_
      rw [lintegral_indicator (closed _).measurableSet, setLIntegral_const]
      refine (mul_le_mul_right (ih _ (Finset.erase_ssubset hp)
        (fun h => hs (Finset.mem_of_mem_erase h))) _).trans_eq ?_
      rw [← pow_succ', Finset.card_erase_add_one hp]
  refine (measure_mono (t := D (Finset.univ.erase F.base)) ?_).trans ?_
  · intro g hg q i off _ _
    have h := hg.2 (q,i)
    simpa [Frame.anchor,off] using h
  · simpa [Finset.card_erase_of_mem] using bound (Finset.univ.erase F.base) (by simp)

/-- **Lower bound for the partition function.** Here P and Q are balls for the
seam links and for all other links. A field among the seeds has all plaquette
energies at most e. -/
theorem Frame.part_ge_of_few (F : Frame u L) (A : Action G) (plain : ∀ g, A.link g = 0)
    {P Q : Set G} (hP : IsClosed P) (hQ : IsClosed Q) (one' : 1 ∈ Q) {e : ℝ}
    {B : Set G} (few : ∀ U, links ν W {g | act u g U ∈ F.seeds P Q} ≤ ν B ^ (Fintype.card W - 1))
    (e0 : 0 ≤ e) (square : ∀ a ∈ insert 1 P, ∀ b ∈ insert 1 P, ∀ v₁ ∈ Q, ∀ v₂ ∈ Q, ∀ v₃ ∈ Q,
      ∀ v₄ ∈ Q, A.E (a*v₁ * (b*v₂) * (a*v₃)⁻¹ * (b*v₄)⁻¹) ≤ e) :
    ν.real P ^ Fintype.card ι * ν.real Q ^ (Fintype.card (W × ι) - Fintype.card ι) *
        exp (-(Fintype.card W * (Fintype.card ι)^2 * e / 2)) ≤
      ν.real B ^ (Fintype.card W - 1) * part A ν u := by
  let S : Set (W × ι → G) := {U | ∀ p i j, A.E (hol u U p i j) ≤ e}
  have hS : IsClosed S := by
    have id : S = ⋂ p, ⋂ i, ⋂ j, {U | A.E (hol u U p i j) ≤ e} := by
      ext U
      simp [S]
    rw [id]
    refine isClosed_iInter fun p => isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le ?_ continuous_const
    have := A.cont
    unfold hol
    fun_prop
  have flat (U : W × ι → G) (hU : U ∈ F.seeds P Q) : U ∈ S := by
    intro p i j
    by_cases ij : i = j
    · rw [ij, hol_one, A.one]
      exact e0
    have mem (l : W × ι) : F.anchor U l ∈ insert 1 P := by
      unfold Frame.anchor
      split_ifs
      · exact Or.inr (hU.1 l.2)
      · exact Or.inl rfl
    have split (l : W × ι) : U l = F.anchor U l * ((F.anchor U l)⁻¹ * U l) := by group
    have a : F.anchor U (u j p,i) = F.anchor U (p,i) := by
      unfold Frame.anchor
      simp only [F.same p i j ij]
    have b : F.anchor U (u i p,j) = F.anchor U (p,j) := by
      unfold Frame.anchor
      simp only [F.same p j i (Ne.symm ij)]
    have h := square _ (mem (p,i)) _ (mem (p,j)) _ (hU.2 (p,i)) _ (hU.2 (u i p,j))
      _ (hU.2 (u j p,i)) _ (hU.2 (p,j))
    rw [← split (p,i), ← b, ← split (u i p,j), ← a, ← split (u j p,i), b, ← split (p,j)] at h
    exact h
  have sub (g : W → G) (U : W × ι → G) (h : act u g U ∈ F.seeds P Q) : U ∈ S := by
    intro p i j
    have := flat _ h p i j
    rwa [hol_act F.comm, A.cyc, ← mul_assoc, inv_mul_cancel, one_mul] at this
  have v := orbit_volume (ν := ν) (F.seeds_closed hP hQ) hS.measurableSet sub
    few
  have v := ENNReal.toReal_mono (by finiteness) ((F.seeds_volume (ν := ν) hP hQ one').trans v)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_pow] at v
  change ν.real P ^ _ * ν.real Q ^ _ ≤ ν.real _ ^ _ * (links ν (W × ι)).real S at v
  have low : (links ν (W × ι)).real S * exp (-(Fintype.card W * (Fintype.card ι)^2 * e / 2)) ≤
      part A ν u := by
    unfold part
    have ic : Integrable (fun U => exp (-(energy A u U))) (links ν (W × ι)) :=
      ci (energy_cont A u).neg.rexp
    rw [← smul_eq_mul, ← setIntegral_const]
    refine (setIntegral_mono_on (integrable_const _).integrableOn ic.integrableOn
      hS.measurableSet fun U hU => ?_).trans
        (setIntegral_le_integral ic (Eventually.of_forall fun _ => (exp_pos _).le))
    refine exp_le_exp.mpr (neg_le_neg ?_)
    unfold energy
    simp only [plain, Finset.sum_const_zero, add_zero]
    refine div_le_div_of_nonneg_right ?_ two_pos.le
    calc
      _ ≤ ∑ _p : W, ∑ _i : ι, ∑ _j : ι, e :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hU p i j
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  have q0 : 0 ≤ ν.real B ^ (Fintype.card W - 1) := by positivity
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right v (exp_pos _).le
    _ = _ := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left low q0

/-- **Lower bound for the partition function.** Here P and Q are balls for the
seam links and for all other links. A field among the seeds has all plaquette
energies at most e. -/
theorem Frame.part_ge (F : Frame u L) (A : Action G) (plain : ∀ g, A.link g = 0)
    {δ : G → ℝ} (cont : Continuous δ)
    (mul : ∀ g h, δ (g*h) ≤ δ g + δ h) (inv : ∀ g, δ g⁻¹ = δ g)
    (conj : ∀ g h, δ (h*g*h⁻¹) = δ g) (one : δ 1 = 0) {P Q : Set G} (hP : IsClosed P)
    (hQ : IsClosed Q) (one' : 1 ∈ Q) {r e : ℝ} (hr : 0 ≤ r) (near : ∀ g ∈ Q, δ g ≤ r)
    (e0 : 0 ≤ e) (square : ∀ a ∈ insert 1 P, ∀ b ∈ insert 1 P, ∀ v₁ ∈ Q, ∀ v₂ ∈ Q, ∀ v₃ ∈ Q,
      ∀ v₄ ∈ Q, A.E (a*v₁ * (b*v₂) * (a*v₃)⁻¹ * (b*v₄)⁻¹) ≤ e) :
    ν.real P ^ Fintype.card ι * ν.real Q ^ (Fintype.card (W × ι) - Fintype.card ι) *
        exp (-(Fintype.card W * (Fintype.card ι)^2 * e / 2)) ≤
      ν.real {x | δ x ≤ 2*L*r} ^ (Fintype.card W - 1) * part A ν u := by
  exact F.part_ge_of_few A plain hP hQ one' (F.few cont mul inv conj one hr near) e0 square

end YMMassGap.Torus
