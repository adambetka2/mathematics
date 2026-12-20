module

public import ym_mass_gap.angular.incoherent

/-! All parallel spatial plaquettes in an entire time slice, with arbitrary
coefficients measurable in the remaining links. Consecutive faces share
one of their two active links. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Real MeasureTheory Finset
namespace YMMassGap.Angular
open MasterAssembly.SU2SchwingerDyson Holonomy
variable {L T : ℕ} [NeZero L] [NeZero T]
variable {F G : Config4 L T → ℝ} {e : Link4 L T} {b : ℝ}

open Polynomial SU2

def row (L : ℕ) {T : ℕ} (t : Fin T) : Finset (Link4 L T) :=
  univ.filter (fun e => e.1.2.2.2 = t ∧ e.2 = 0)

def ends (x : Site4 L T) : Finset (Link4 L T) := {(x,0),(stepSite4 x 1,0)}

def face (x : Site4 L T) (C : Config4 L T → ℝ) (U : Config4 L T) :=
  C U * normTrace (plaquetteHol4 U x 0 1)

lemma face_obs (x : Site4 L T) (hc : Observable F) : Observable (face x F) :=
  hc.mul ⟨(continuous_normTrace.comp (continuous_plaquetteHol4 x 0 1)).measurable,
    1,fun _ => abs_normTrace_le_one _⟩

lemma face_invariant (x : Site4 L T) (hc : ∀ a U, F (gaugeTransform4 a U) = F U)
    (a : Site4 L T → SU2) (U : Config4 L T) :
    face x F (gaugeTransform4 a U) = face x F U := by
  rw [face,face,hc,plaquetteHol4_gaugeTransform,normTrace_conj]

lemma ends_inj (hL : 3 ≤ L) : Function.Injective (ends (L:=L) (T:=T)) := by
  intro x y heq
  have a : (x,0) ∈ ends y := heq ▸ mem_insert_self _ _
  have b : (y,0) ∈ ends x := heq.symm ▸ mem_insert_self _ _
  simp only [ends,mem_insert,mem_singleton,Prod.mk.injEq,and_true] at a b
  rcases a with rfl|a
  · rfl
  rcases b with rfl|b
  · rfl
  have bad : y = stepSite4 (stepSite4 y 1) 1 := by rw [← a]; exact b
  exact False.elim (two_steps hL y.2.1 (congrArg (fun z => z.2.1) bad.symm))

lemma ends_size (hL : 2 ≤ L) (hT : 2 ≤ T) {x : Site4 L T} {t : Fin T}
    (hx : x ∈ slice L t) : ends x ⊆ row L t ∧ (ends x).card = 2 := by
  have tx : x.2.2.2 = t := mem_singleton.mp (mem_product.mp (mem_product.mp (mem_product.mp hx).2).2).2
  have n : (x,(0:Fin 4)) ≠ (stepSite4 x 1,0) :=
    fun h => stepSite4_ne_self hL hT x 1 (congrArg Prod.fst h.symm)
  constructor
  · simp [ends,row,stepSite4,tx,Finset.insert_subset_iff,Finset.singleton_subset_iff]
  · rw [ends,card_insert_of_notMem (by simpa using n),card_singleton]

/-- At either active link the face is a linear form in a quaternion.
The unit coefficient vector is unchanged by varying that link. -/
def linearAt (e : Link4 L T) (F C : Config4 L T → ℝ) : Prop :=
  ∀ U, ∃ v : SU2, F U = C U * qdot (U e).1 v.1 ∧
    ∀ g : SU2, F (singleLinkMul e g U) = C U * qdot (g * U e).1 v.1

variable {x : Site4 L T} {t : Fin T}

lemma face_linear (hL : 2 ≤ L) (hT : 2 ≤ T)
    (he : e ∈ ends x) (hc : Blind e F) : linearAt e (face x F) F := by
  have n : (stepSite4 x 1,(0:Fin 4)) ≠ (x,0) :=
    fun h => stepSite4_ne_self hL hT x 1 (congrArg Prod.fst h)
  intro U
  simp only [ends,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl
  · refine ⟨fwdStaple4 U x 0 1,by rw [face,qdot_fwdStaple4],fun g => ?_⟩
    rw [face,hc g U,← qdot_fwdStaple4]
    simp [fwdStaple4,singleLinkMul,n]
  · let v := (U (x,1))⁻¹ * U (x,0) * U (stepSite4 x 0,1)
    have eq (a b c d : SU2) : normTrace (a*b*c⁻¹*d⁻¹) = qdot c.1 (d⁻¹*a*b).1 := by
      rw [qdot_comm,qdot_su2_eq_normTrace_mul_inv,normTrace_mul_comm _ d⁻¹]
      simp only [mul_assoc]
    refine ⟨v,by rw [face,plaquetteHol4,eq],fun g => ?_⟩
    rw [face,hc g U,plaquetteHol4,eq]
    simp [v,singleLinkMul,Ne.symm (stepSite4_ne_self hL hT x 1)]

omit [NeZero L] [NeZero T] in
lemma linearAt.trig {C : Config4 L T → ℝ} (h : linearAt e F C)
    (U : Config4 L T) (i : Fin 3) (t : ℝ) :
    F (singleLinkMul e (rotPath i t) U) =
      cos t * F U + sin t * F (singleLinkMul e (imagUnit i) U) := by
  obtain ⟨v,a,b⟩ := h U
  rw [b,a,b]
  simp only [qdot,rotPath_mul_coord]
  ring

omit [NeZero L] [NeZero T] in
lemma linearAt.band {B : Config4 L T → ℝ} (h : linearAt e F B) (i : Fin 3) :
    Band e i 1 F := by
  intro U
  refine ⟨X * C (F U),C (F (singleLinkMul e (imagUnit i) U)),natDegree_mul_le.trans (by simp),
    by simp,fun t => ?_⟩
  simp only [eval_mul,eval_C,eval_X,h.trig]

lemma face_out (he : e ∈ row L t) (hn : e ∉ ends x) (hc : Blind e F) :
    Blind e (face x F) := by
  have nd : ∀ z, (z,(1:Fin 4)) ≠ e :=
    fun z h => (by decide : (1:Fin 4) ≠ 0) ((congrArg Prod.snd h).trans (mem_filter.mp he).2.2)
  have f : (x,(0:Fin 4)) ≠ e := fun a => hn (a ▸ mem_insert_self _ _)
  have r : (stepSite4 x 1,(0:Fin 4)) ≠ e :=
    fun a => hn (a ▸ mem_insert_of_mem (mem_singleton_self _))
  intro g U
  simp only [face,hc g U,plaquetteHol4,singleLinkMul,f,r,nd,↓reduceIte]

lemma face_tag (hL : 2 ≤ L) (hT : 2 ≤ T) (hx : x ∈ slice L t)
    (hc : ∀ e ∈ row L t, Blind e F) : Tagged (row L t) (ends x) (face x F) := by
  refine ⟨fun e he hn => face_out he hn (hc e he),?_⟩
  intro e he U
  have w := face_linear hL hT he (hc e ((ends_size hL hT hx).1 he))
  simp [w.trig]

lemma face_band (hL : 2 ≤ L) (hT : 2 ≤ T) (he : e ∈ row L t) (hc : Blind e F) :
    Band e 0 1 (face x F) := by
  by_cases hn : e ∈ ends x
  · exact (face_linear hL hT hn hc).band 0
  · exact (face_out he hn hc).band 0 1

end YMMassGap.Angular
