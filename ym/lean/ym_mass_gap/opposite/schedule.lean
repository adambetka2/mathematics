module

public import ym_mass_gap.opposite.dual

/-! A finite sequence of distinct reveals with a common far alphabet.
All costs are tested on actual partial products of one-link masks. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Opposite.Schedule
open YMMassGap.Opposite.Field Reveal
variable {L T : ℕ} [NeZero L] [NeZero T]
  {J K P : Type} [Fintype K] [Fintype P] [DecidableEq J]

abbrev Hist (S : Finset J) (K P : Type) := (∀ j ∈ S, K) × P

def weight (M : Observation SU2 K) (e : J → Link4 L T) (F : P → Config4 L T → ℝ)
    (S : Finset J) (i : Hist S K P) (U : Config4 L T) : ℝ :=
  (∏ j ∈ S, if h : j ∈ S then M.mask (i.1 j h) (U (e j)) else 1)*F i.2 U

def split {S : Finset J} {j : J} (h : j ∉ S) : Hist (insert j S) K P ≃ Hist S K P × K :=
  ((Equiv.prodCongr (Finset.insertPiProdEquiv (fun _ => K) h) (Equiv.refl P)).trans
    (Equiv.prodAssoc _ _ _)).trans (Equiv.prodComm _ _)

variable (M : Observation SU2 K) (e : J → Link4 L T)
  (F G : P → Config4 L T → ℝ) (b : ℝ)

omit [NeZero L] [NeZero T] [Fintype P] in
lemma positive (nf : ∀ i U, 0 ≤ F i U) (S : Finset J) (i : Hist S K P) (U : Config4 L T) :
    0 ≤ weight M e F S i U := by
  refine mul_nonneg (Finset.prod_nonneg fun j hj => ?_) (nf _ _)
  rw [dite_eq_left hj]
  exact M.nn _ _

omit [NeZero L] [NeZero T] [Fintype P] in
lemma insert_weight {S : Finset J} {j : J} (h : j ∉ S)
    {I : Type} (r : I ≃ Hist (insert j S) K P) :
    (fun i => weight M e F (insert j S) (r i)) =
      Reveal.extend M (e j) (weight M e F S) (r.trans (split h)).symm := by
  funext i U
  unfold weight Reveal.extend
  rw [Finset.prod_insert h,dite_eq_left (Finset.mem_insert_self _ _),mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro k hk
  rw [dite_eq_left (Finset.mem_insert_of_mem hk),dite_eq_left hk]
  rfl

variable [Fintype J]

inductive Paid : Finset J → ℝ → Prop where
  | start : Paid ∅ 0
  | free {S : Finset J} (eq : ∀ i, wilsonExpect4 L T b (weight M e F S i) =
      wilsonExpect4 L T b (weight M e G S i)) : Paid S 0
  | step {S : Finset J} {j : J} {c : ℝ} (h : j ∉ S) (prev : Paid S c)
      (z : Hist S K P → ℝ)
      (tests : ∀ i, Price M (e j) b (weight M e F S i) (weight M e G S i) (z i)) :
      Paid (insert j S) (c + ∑ i, √(wilsonExpect4 L T b (weight M e F S i))*
        √(wilsonExpect4 L T b (weight M e G S i))*z i)

variable {M e F G b}
theorem assemble (nf : ∀ i U, 0 ≤ F i U) (ng : ∀ i U, 0 ≤ G i U)
    (start : ∀ i, wilsonExpect4 L T b (F i) = wilsonExpect4 L T b (G i))
    {S : Finset J} {c : ℝ} (pay : Paid M e F G b S c)
    {I : Type} [Fintype I] (r : I ≃ Hist S K P) :
    ∃ c' ≤ c, Angular b (fun i => wilsonExpect4 L T b (weight M e F S (r i)))
      (fun i => wilsonExpect4 L T b (weight M e G S (r i))) c' := by
  induction pay generalizing I with
  | start =>
    refine ⟨0,le_rfl,?_⟩
    have l (H : P → Config4 L T → ℝ) (i : Hist (∅ : Finset J) K P) :
        weight M e H ∅ i = H i.2 := by funext U; simp [weight]
    simp only [l,start]
    exact Angular.start _
  | free eq =>
    refine ⟨0,le_rfl,?_⟩
    simp only [eq]
    exact Angular.start _
  | @step S j c h _ z tests ih =>
    obtain ⟨c',hc,prev⟩ := ih (Equiv.refl (Hist S K P))
    obtain ⟨d,hd,w⟩ := priced_step M prev (positive M e F nf S) (positive M e G ng S)
      (r.trans (split h)).symm z tests
    have l := insert_weight M e F h r
    have g := insert_weight M e G h r
    simp only [Equiv.refl_apply] at w
    rw [← l,← g] at w
    exact ⟨d,hd.trans (add_le_add hc le_rfl),w⟩


omit [NeZero L] [NeZero T] [Fintype P] [Fintype J] in
lemma cont (cf : ∀ i, Continuous (F i)) (S : Finset J) (i : Hist S K P) :
    Continuous (weight M e F S i) := by
  refine Continuous.mul (continuous_finsetProd _ fun j hj => ?_) (cf _)
  simp only [dite_eq_left hj]
  exact (M.cont _).comp (continuous_apply _)

omit [NeZero L] [NeZero T] [Fintype P] [Fintype J] in
lemma blind (inj : Function.Injective e) {j : J} (off : ∀ i, Blind (e j) (F i))
    {S : Finset J} (h : j ∉ S) (i : Hist S K P) :
    Blind (e j) (weight M e F S i) := by
  intro U u
  unfold weight
  rw [off i.2 U u]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  have ne : e k ≠ e j := fun eq => h (inj eq ▸ hk)
  rw [Function.update_of_ne ne]

theorem feasible (hL : 2 ≤ L) (hT : 2 ≤ T) (inj : Function.Injective e)
    (nf : ∀ i U, 0 ≤ F i U) (ng : ∀ i U, 0 ≤ G i U)
    (cf : ∀ i, Continuous (F i)) (cg : ∀ i, Continuous (G i))
    (of' : ∀ j i, Blind (e j) (F i)) (og : ∀ j i, Blind (e j) (G i))
    (M : Observation SU2 K) (b : ℝ) (S : Finset J) :
    ∃ c, Paid M e F G b S c := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,Paid.start⟩
  | @insert j S h ih =>
    obtain ⟨c,prev⟩ := ih
    choose d fit _ using fun i : Hist S K P =>
      fits_exists hL hT M b (cont (M:=M) (e:=e) cf S i) (positive M e F nf S i)
        (blind inj (of' j) h i) (cont cg S i) (positive M e G ng S i) (blind inj (og j) h i)
    exact ⟨_,Paid.step h prev (fun i => (d i).energy)
      (fun i => price_of_fits _ _ _ _ _ (fit i) le_rfl)⟩

def allLabels (J K P : Type) [Fintype J] : ((J → K) × P) ≃ Hist (Finset.univ : Finset J) K P where
  toFun i := (fun j _ => i.1 j,i.2)
  invFun i := (fun j => i.1 j (Finset.mem_univ _),i.2)
  left_inv _ := rfl
  right_inv _ := rfl

open Torus
variable {t : ℕ} [NeZero (2*t)]
abbrev Edges (L : ℕ) := Cube L L L × Fin 3

def link (t : ℕ) [NeZero (2*t)] (l : Edges L) : Link4 L (2*t) :=
  ((l.1.1,l.1.2.1,l.1.2.2,0),l.2.castSucc)

def erased (b : ℝ) (ht : 0 < t) (N : Observation (Spatial L) P) (i : P)
    (_ : Config4 L (2*t)) := wilsonExpect4 L (2*t) b (farMask N ht i)

theorem whole (M : Observation SU2 K) (ht : 0 < t) (b : ℝ) {c : ℝ}
    (pay : Paid M (link (L:=L) t) (farMask (tensor M (Edges L)) ht)
      (erased b ht (tensor M (Edges L))) b Finset.univ c) :
    ∃ d ≤ c, Angular b (same b ht (tensor M (Edges L))) (separate b ht (tensor M (Edges L))) d := by
  let N := tensor M (Edges L)
  have nf : ∀ i U, 0 ≤ farMask N ht i U := fun i U => N.nn i _
  have ng : ∀ i U, 0 ≤ erased b ht N i U := fun i _ => expectation_nn b (nf i)
  have start (i) : wilsonExpect4 L (2*t) b (farMask N ht i) =
      wilsonExpect4 L (2*t) b (erased b ht N i) := by
    have hs := regular_cont (continuous_wilsonAction4 (L:=L) (T:=2*t) b)
    exact (gibbsExpect_const hs.1 hs.2 _).symm
  obtain ⟨d,hd,w⟩ := assemble nf ng start pay (allLabels (Edges L) K (Edges L → K))
  refine ⟨d,hd,?_⟩
  have eq (H : (Edges L → K) → Config4 L (2*t) → ℝ) (i : (Edges L → K) × (Edges L → K)) :
      weight M (link t) H Finset.univ (allLabels _ _ _ i) =
        fun U => nearMask N t i.1 U * H i.2 U := by
    funext U
    simp only [weight,Finset.mem_univ,↓reduceDIte]
    rfl
  simp only [eq] at w
  have sep (i : (Edges L → K) × (Edges L → K)) :
      wilsonExpect4 L (2*t) b (fun U => nearMask N t i.1 U * erased b ht N i.2 U) =
        separate b ht N i := by
    unfold erased separate
    rw [mul_comm (wilsonExpect4 _ _ _ (nearMask _ _ _))]
    simp_rw [mul_comm (nearMask _ _ _ _)]
    exact gibbsExpect_const_mul (S:=wilsonAction4 b) _
  simp only [sep] at w
  exact w


def Total (b : ℝ) (ht : 0 < t) (L : ℕ) [NeZero L] (M : Observation SU2 K) (c : ℝ) :=
  Paid M (link (L:=L) t) (farMask (tensor M (Edges L)) ht)
    (erased b ht (tensor M (Edges L))) b Finset.univ c

theorem total_exists (M : Observation SU2 K) (ht : 0 < t) (b : ℝ) (hL : 2 ≤ L) :
    ∃ c, Total b ht L M c := by
  let N := tensor M (Edges L)
  have nf : ∀ i U, 0 ≤ farMask N ht i U := fun i U => N.nn i _
  have ng : ∀ i U, 0 ≤ erased b ht N i U := fun i _ => expectation_nn b (nf i)
  have inj : Function.Injective (link (L:=L) t) := by
    rintro ⟨⟨a,b,c⟩,i⟩ ⟨⟨d,f,g⟩,j⟩
    simp [link]
  apply feasible hL (by omega) inj nf ng
    (fun i => (N.cont i).comp (read_cont _)) (fun _ => continuous_const) _ (fun _ _ _ _ => rfl)
  intro j i U u
  apply congrArg (N.mask i)
  funext k
  have ne : ((k.1.1,k.1.2.1,k.1.2.2,middleAt t ht),k.2.castSucc) ≠ link t j := by
    intro eq
    have d := congrArg (fun e => e.1.2.2.2.val) eq
    simp [link,middleAt] at d
    omega
  exact Function.update_of_ne ne _ _

def Affordable (b : ℝ) (t : ℕ) :=
  ∃ (ht : 0 < t) (K : Type) (_ : Fintype K) (M : Observation SU2 K)
    (N : Fine (su2 b) t (Edges (side t) → K)) (c : ℝ),
    let instT : NeZero (2*t) := ⟨by omega⟩
    let instL : NeZero (side t) := ⟨by unfold side;omega⟩
    N.obs = tensor M (Edges (side t)) ∧ Total b ht (side t) M c ∧ |b| * c ≤ 1/900

omit [NeZero (2*t)] in
theorem pass (h : Affordable b t) : PassAngles b t := by
  obtain ⟨ht,K,inst,M,N,c,eq,pay,small⟩ := h
  let instL : NeZero (side t) := ⟨by unfold side;omega⟩
  let instT : NeZero (2*t) := ⟨by omega⟩
  obtain ⟨d,hd,w⟩ := whole M ht b pay
  refine ⟨ht,_,inferInstance,N,d,?_,(mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans small⟩
  rw [eq]
  exact w

omit [NeZero (2*t)] in
theorem finite_total (b : ℝ) (ht : 0 < t) :
    ∃ (K : Type) (_ : Fintype K) (M : Observation SU2 K)
      (N : Fine (su2 b) t (Edges (side t) → K)) (c : ℝ),
      let instT : NeZero (2*t) := ⟨by omega⟩
      let instL : NeZero (side t) := ⟨by unfold side;omega⟩
      N.obs = tensor M (Edges (side t)) ∧ Total b ht (side t) M c := by
  let instT : NeZero (2*t) := ⟨by omega⟩
  let instL : NeZero (side t) := ⟨by unfold side;omega⟩
  obtain ⟨K,fi,M,N,eq⟩ := finite_tensor (su2 b) (shiftAt t) (tolerance_pos (space t × Fin 3))
  obtain ⟨c,hc⟩ := total_exists M ht b (L:=side t) (by unfold side;omega)
  exact ⟨K,fi,M,N,c,eq,hc⟩

theorem free_forest (b : ℝ) (ht : 0 < t) (M : Observation SU2 K)
    (N : Observation (Spatial L) P) (S : Finset (Edges L))
    (tree : Peel (S.image (link t))) :
    Paid M (link t) (farMask N ht) (erased b ht N) b S 0 := by
  apply Paid.free
  intro i
  have inj : Function.Injective (link (L:=L) t) := by
    rintro ⟨⟨a,b,c⟩,i⟩ ⟨⟨d,f,g⟩,j⟩
    simp [link]
  let m := fun e : Link4 L (2*t) =>
    if h : ∃ j ∈ S, link t j = e then M.mask (i.1 h.choose h.choose_spec.1)
    else fun _ => (1:ℝ)
  have cm (e) : Continuous (m e) := by
    unfold m
    split
    · exact M.cont _
    · exact continuous_const
  have near : ∀ e ∈ S.image (link t), e.1.2.2.2 = 0 := by
    intro e he
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
    rfl
  have eq (U : Config4 L (2*t)) :
      (∏ j ∈ S, if h : j ∈ S then M.mask (i.1 j h) (U (link t j)) else 1) =
        ∏ e ∈ S.image (link t), m e (U e) := by
    rw [Finset.prod_image inj.injOn]
    refine Finset.prod_congr rfl fun j hj => ?_
    have h : ∃ k ∈ S, link t k = link t j := ⟨j,hj,rfl⟩
    rw [dite_eq_left hj]
    unfold m
    rw [dite_eq_left h]
    congr 2
    exact congrArg (fun k : S => i.1 k.1 k.2) (Subtype.ext (inj h.choose_spec.2.symm) : (⟨j,hj⟩ : S) = ⟨h.choose,h.choose_spec.1⟩)
  let a := wilsonExpect4 L (2*t) b (farMask N ht i.2)
  have hs := regular_cont (continuous_wilsonAction4 (L:=L) (T:=2*t) b)
  have avg : wilsonExpect4 L (2*t) b (fun _ => a) = a := gibbsExpect_const hs.1 hs.2 _
  have f := forest_independent b ht _ tree near m cm (N.cont i.2)
  have g := forest_independent b ht _ tree near m cm (v:=fun _ => a) continuous_const
  rw [avg] at g
  unfold weight
  simp_rw [eq]
  exact f.trans g.symm

end YMMassGap.Opposite.Schedule
