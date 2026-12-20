module

public import ym_mass_gap.opposite.boundary_law

/-! The two mixtures may use arbitrary representations. At fixed radius,
the discrepancy is bounded by the cost of matching their directions. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep
open YMMassGap.MasterAssembly.SU2SchwingerDyson

namespace YMMassGap.Opposite.Field
open Reveal
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

lemma convex_sqrt {n : Type} [Fintype n] (w : n → ℝ) (hw : ∀ i, 0 ≤ w i)
    {p q : n → ℝ} (a : ∀ i, 0 ≤ p i) (b : ∀ i, 0 ≤ q i) :
    (√(∑ i, w i*p i)-√(∑ i, w i*q i))^2 ≤
      ∑ i, w i*(√(p i)-√(q i))^2 := by
  let u := fun i => √(w i*p i)
  let v := fun i => √(w i*q i)
  have f (i) : u i ^ 2 = w i*p i := Real.sq_sqrt (mul_nonneg (hw i) (a i))
  have g (i) : v i ^ 2 = w i*q i := Real.sq_sqrt (mul_nonneg (hw i) (b i))
  have c := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  simp_rw [f,g] at c
  have l := Finset.sum_nonneg (s:=Finset.univ) fun i _ => mul_nonneg (hw i) (a i)
  have r := Finset.sum_nonneg (s:=Finset.univ) fun i _ => mul_nonneg (hw i) (b i)
  have h : ∑ i, u i*v i ≤ √(∑ i, w i*p i)*√(∑ i, w i*q i) := by
    rw [← Real.sqrt_mul l]
    exact (le_abs_self _).trans ((Real.le_sqrt (abs_nonneg _) (mul_nonneg l r)).mpr
      (by rw [sq_abs]; exact c))
  have e (i) : w i*(√(p i)-√(q i))^2 = w i*p i+w i*q i-2*(u i*v i) := by
    unfold u v
    rw [Real.sqrt_mul (hw i),Real.sqrt_mul (hw i),sub_sq,Real.sq_sqrt (a i),Real.sq_sqrt (b i)]
    linear_combination 2*√(p i)*√(q i)*Real.sq_sqrt (hw i)
  simp_rw [e,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [sub_sq,Real.sq_sqrt l,Real.sq_sqrt r]
  linarith

structure Directions where
  S : Type
  [finite : Fintype S]
  w : S → ℝ
  nn : ∀ s, 0 ≤ w s
  unit : ∑ s, w s = 1
  a : S → SU2
  b : S → SU2

attribute [instance] Directions.finite

namespace Directions
variable (d : Directions) (M : Observation SU2 J) (r : ℝ)

def law (a : d.S → SU2) : Law J where
  mass j := ∑ s, d.w s * reading M (axis r (a s)) j
  nn j := Finset.sum_nonneg fun s _ => mul_nonneg (d.nn s) (M.nn_mix _ _ _)
  unit := by
    rw [Finset.sum_comm]
    have h (s) : ∑ j, reading M (axis r (a s)) j = 1 :=
      (M.sum_mix _ (ca _) (ca _)).trans (norm _)
    simp_rw [← Finset.mul_sum,h,mul_one,d.unit]

def energy := ∑ s, d.w s*qnormSq ((d.a s).1-(d.b s).1)

theorem comparison (hr : 0 ≤ r) :
    Reveal.dist (d.law M r d.a).mass (d.law M r d.b).mass ≤ r/4*d.energy := by
  let f := fun j s => reading M (axis r (d.a s)) j
  let g := fun j s => reading M (axis r (d.b s)) j
  calc
    _ ≤ ∑ j, ∑ s, d.w s * (√(f j s)-√(g j s))^2 :=
      Finset.sum_le_sum fun j _ => convex_sqrt d.w d.nn (p:=f j) (q:=g j)
        (fun _ => M.nn_mix _ _ _) (fun _ => M.nn_mix _ _ _)
    _ ≤ _ := by
      unfold energy
      rw [Finset.sum_comm,Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [← Finset.mul_sum,mul_left_comm (r/4)]
      exact mul_le_mul_of_nonneg_left (angular M hr (d.a s) (d.b s)) (d.nn s)
end Directions


variable {L T : ℕ} [NeZero L] [NeZero T]
  {F G : Config4 L T → ℝ} {e : Link4 L T} {b : ℝ}

/-- The constraints only involve predictions of the fresh link. -/
structure Fits (d : Directions) (M : Observation SU2 J) (e : Link4 L T)
    (b : ℝ) (F G : Config4 L T → ℝ) : Prop where
  left : ∀ j, wilsonExpect4 L T b (fun U => M.mask j (U e)*F U) =
      wilsonExpect4 L T b F * (d.law M (6*|b|) d.a).mass j
  right : ∀ j, wilsonExpect4 L T b (fun U => M.mask j (U e)*G U) =
      wilsonExpect4 L T b G * (d.law M (6*|b|) d.b).mass j

lemma finite_shell (hL : 2 ≤ L) (hT : 2 ≤ T) (M : Observation SU2 J)
    (cf : Continuous F) (nn : ∀ U, 0 ≤ F U) (off : Blind e F) (b : ℝ) :
    ∃ n ≤ Fintype.card J + 1, ∃ (w : weights n) (a : Fin n → SU2), ∀ j,
      wilsonExpect4 L T b (fun U => M.mask j (U e)*F U) =
        wilsonExpect4 L T b F * ∑ s, w.val s * reading M (axis (6*|b|) (a s)) j := by
  obtain ⟨p,hp,u⟩ := fresh_shell b e hL hT M cf nn off
  rw [hull_image,Module.finrank_pi] at hp
  obtain ⟨n,h⟩ := Set.mem_iUnion.mp hp
  obtain ⟨hn,⟨⟨w,a⟩,rfl⟩⟩ := Set.mem_iUnion.mp h
  exact ⟨n,hn,w,a,fun j => by simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using u j⟩

/-- Feasibility at every prefix. The independent starting coupling can
be expensive. Other decompositions and correlations are permitted. -/
theorem fits_exists (hL : 2 ≤ L) (hT : 2 ≤ T) (M : Observation SU2 J) (b : ℝ)
    (cf : Continuous F) (nf : ∀ U, 0 ≤ F U) (of' : Blind e F)
    (cg : Continuous G) (ng : ∀ U, 0 ≤ G U) (og : Blind e G) :
    ∃ d : Directions, Fits d M e b F G ∧ Fintype.card d.S ≤ (Fintype.card J+1)^2 := by
  obtain ⟨n,hn,w,a,f⟩ := finite_shell hL hT M cf nf of' b
  obtain ⟨m,hm,v,c,g⟩ := finite_shell hL hT M cg ng og b
  let d : Directions := {
    S := Fin n × Fin m
    w := fun p => w.val p.1*v.val p.2
    nn := fun p => mul_nonneg (w.property.1 p.1) (v.property.1 p.2)
    unit := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum,v.property.2,mul_one,w.property.2]
    a := fun p => a p.1
    b := fun p => c p.2 }
  refine ⟨d,⟨fun j => ?_,fun j => ?_⟩,?_⟩
  · rw [f]
    dsimp only [d,Directions.law]
    rw [Fintype.sum_prod_type]
    simp_rw [mul_right_comm (w.val _) (v.val _),← Finset.mul_sum,v.property.2,mul_one]
  · rw [g]
    dsimp only [d,Directions.law]
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    simp_rw [mul_assoc,← Finset.sum_mul,w.property.2,one_mul]
  · change Fintype.card (Fin n × Fin m) ≤ _
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,sq]
    exact Nat.mul_le_mul hn hm

theorem append_angles (M : Observation SU2 J) {A B : I → Config4 L T → ℝ} {c : ℝ}
    (prev : Tree I (fun i => wilsonExpect4 L T b (A i)) (fun i => wilsonExpect4 L T b (B i)) c)
    (na : ∀ i U, 0 ≤ A i U) (nb : ∀ i U, 0 ≤ B i U)
    (r : I × J ≃ K) (d : I → Directions) (fit : ∀ i, Fits (d i) M e b (A i) (B i)) :
    Tree K (fun k => wilsonExpect4 L T b (Reveal.extend M e A r k))
      (fun k => wilsonExpect4 L T b (Reveal.extend M e B r k))
      (c + ∑ i, √(wilsonExpect4 L T b (A i))*√(wilsonExpect4 L T b (B i))*
        (6*|b|/4*(d i).energy)) := by
  refine Tree.split prev (fun i => expectation_nn b (na i)) (fun i => expectation_nn b (nb i))
    r _ _ _ (fun i => (d i).comparison M (6*|b|) (by positivity)) ?_ ?_
  · intro i j
    unfold Reveal.extend
    simp only [Equiv.symm_apply_apply]
    exact (fit i).left j
  · intro i j
    unfold Reveal.extend
    simp only [Equiv.symm_apply_apply]
    exact (fit i).right j

end YMMassGap.Opposite.Field
