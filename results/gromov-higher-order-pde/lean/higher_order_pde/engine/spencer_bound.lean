module

public import gromov.obstruction
public import gromov.sharp
public import higher_order_pde.defs.common

@[expose] public section

/-!
Generalized Spencer lower-bound engine for linear differential operators of arbitrary
order `r` annihilating constant sections, plus chart-level bridge to `ChartTerm` / `evalRow`.
-/

set_option autoImplicit false
noncomputable section

open Gromov.Jets Gromov.Jets.RealChart

namespace HigherOrderPDE.Engine

variable {n k r : ℕ} {S T U K : Type} [Field K]

/-- Generalization of `Loss.first` to differential order `r`: if a jet vanishes on the
`(k + r)`-box, then an order-`r` operator vanishes on the `k`-box. -/
lemma loss_box {A : Op n U S T K} (hl : Loss A r) (x : U) {z : Jet n S K}
    (h : cut (k + r) z = 0) (t : T) (a : Box n k) : A x z t (coord a) = 0 := by
  refine hl x z t _ fun s d hd => cut_zero h (fun i => ?_) s
  have hi := (a i).isLt
  have hd' := hd i
  change d i ≤ (a i).val + r at hd'
  omega

/-- Generalization of `Gromov.Jets.extra_copy` to differential order `r`. -/
theorem extra_copy_order {C : Calculus n U K} {D : Op n U S T K} {R : Op n U T S K}
    (hD : Prolonged C D) (hR : Prolonged C R)
    (hd : Loss D r) (inv : ∀ x y, D x (R x y) = y)
    (s : S) (trans : ∀ x, D x (spike s 0) = 0) [Nonempty U] (k : ℕ) :
    ∃ f : ((Option T × Box n k) → K) →ₗ[K] ((S × Box n (k + r)) → K),
      Function.Injective f := by
  let P : Op n U S S K := fun x => LinearMap.id - (R x).comp (D x)
  have hP : Prolonged C P := (hR.comp hD).complement
  have hzero (x : U) (v) : D x (P x v) = 0 := by
    change D x (v - R x (D x v)) = 0
    rw [map_sub, inv, sub_self]
  have h : ∃ x, P x (spike s 0) s 0 ≠ 0 := by
    obtain ⟨x⟩ := ‹Nonempty U›
    use x
    change ((spike s 0 : Jet n S K) - R x (D x (spike s 0))) s 0 ≠ 0
    rw [trans, map_zero, sub_zero]
    simp [spike]
  obtain ⟨b, ⟨x, lead⟩, top⟩ := leading_column hP s s h
  let A : ((Option T × Box n k) → K) →ₗ[K] Jet n S K :=
    (R x).comp fill + (P x).comp (extra s b)
  refine ⟨(cut (k + r)).comp A, ?_⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  change cut (k + r) (A c) = 0 at hc
  have de : D x (A c) = fill c := by
    change D x (R x (fill c) + P x (extra s b c)) = _
    rw [map_add, inv, hzero, add_zero]
  have he (t : T) (a : Box n k) : c (some t, a) = 0 := by
    rw [← fill_entry c t a, ← de]
    exact loss_box hd x hc t a
  have hz : A c = P x (extra s b c) := by
    change R x (fill c) + P x (extra s b c) = _
    rw [fill_zero he, map_zero, zero_add]
  rw [hz] at hc
  have hn := extra_injective hP s b x lead top (c := c) (fun a =>
    cut_zero hc (fun i => lt_of_lt_of_le (a i).isLt (Nat.le_add_right k r)) s)
  funext ⟨o, a⟩
  cases o with
  | none => exact hn a
  | some t => exact he t a

/-- Any prolonged linear differential operator of order `r` annihilating constant columns
that admits a prolonged differential right inverse satisfies `Fintype.card T < Fintype.card S`. -/
theorem strict_threshold_order [Fintype S] [Fintype T] [Nonempty T] [Nonempty U]
    {C : Calculus n U K} {D : Op n U S T K} {R : Op n U T S K}
    (hD : Prolonged C D) (hR : Prolonged C R) (hd : Loss D r)
    (inv : ∀ x y, D x (R x y) = y)
    (trans : ∀ x s, D x (spike s 0) = 0) :
    Fintype.card T < Fintype.card S := by
  classical
  have hs : Nonempty S := by
    by_contra h
    obtain ⟨x⟩ := ‹Nonempty U›
    obtain ⟨t⟩ := ‹Nonempty T›
    have hz : R x (spike t 0) = 0 := funext fun s => (h ⟨s⟩).elim
    have he := inv x (spike t 0)
    rw [hz, map_zero] at he
    have he' := congrFun (congrFun he t) 0
    simp [spike] at he'
  obtain ⟨s⟩ := hs
  let k := (Fintype.card T + 1) * n * r + 1
  obtain ⟨f, hf⟩ := extra_copy_order hD hR hd inv s (fun x => trans x s) k
  have bd := LinearMap.finrank_le_finrank_of_injective hf
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Box,
    Fintype.card_option, Fintype.card_fun, Fintype.card_fin] at bd
  by_contra! h
  have eq := bd.trans (Nat.mul_le_mul_right ((k + r) ^ n) h)
  exact (not_le_of_gt (Gromov.box_gap (Fintype.card T) r n k (Nat.lt_succ_self _))) eq

/-- Translate a `ChartTerm` list into a formal `Formula (calculus p) T`. -/
def translateTerms {O : Set (Space n)} {p : O} (hO : IsOpen O) :
    List (ChartTerm p T) → Formula (calculus p) T
  | [] => .zero
  | t :: ts =>
      .add (.term t.component (order t.indices) (lift p t.coeff)
        (lift_regular t.regular hO)) (translateTerms hO ts)

theorem translateTerms_eval {O : Set (Space n)} {p : O} (hO : IsOpen O)
    (terms : List (ChartTerm p T))
    {z : O → Jet n T ℝ} (hz : Holonomic (calculus p) z) (x : O) :
    (translateTerms hO terms).value x (z x) = evalRow p terms (fun t y => z y t 0) x := by
  induction terms with
  | nil => rfl
  | cons t ts ih =>
    simp only [translateTerms, Formula.value, lift_zero t.regular hO, ih, evalRow,
      List.map_cons, List.sum_cons, test_word hz]

/-- Helper for evaluating `lift p f x (unitMI i + unitMI j) = partialD p i (partialD p j f) x`. -/
theorem lift_second {O : Set (Space n)} {p : O} {f : O → ℝ} (hO : IsOpen O)
    (hf : Smooth p f) (i j : Fin n) (x : O) :
    lift p f x (unitMI i + unitMI j) = partialD p i (partialD p j f) x := by
  have e : order [i, j] = unitMI i + unitMI j := by
    rw [order_cons, order_cons, show order ([] : List (Fin n)) = 0 by funext l; simp [order],
        zero_add, add_comm]
  rw [← e, lift_word hf hO]
  rfl

/-- Any holonomic field `z` whose values match `evalRow p (R s) h` has its full jet equal to
`Formula.system (translateTerms hO ∘ R) x (z x)`. -/
lemma holonomic_const_spike {C : Calculus n U K} (s : S) :
    Holonomic C (fun _ : U => (spike s 0 : Jet n S K)) := by
  refine ⟨fun _ _ => C.const_good _, fun i r a x => ?_⟩
  have he : a + unitMI i ≠ 0 := by
    intro h
    have := congrFun h i
    simp [unitMI] at this
  simp [C.d_const, spike, he]

/-- General chart-level Spencer lower bound: any system of `Formula` rows `D_rows : T → Formula (calculus p) S`
with order `≤ r`, annihilating all constant spikes `spike s 0`, forces `Fintype.card T < Fintype.card S`
whenever it admits a smooth chart-level differential right inverse `R : S → List (ChartTerm p T)`. -/
theorem chart_spencer_lower_bound [Fintype S] [Fintype T] [Nonempty T]
    {O : Set (Space n)} (hO : IsOpen O) (p : O)
    (D_rows : T → Formula (calculus p) S)
    (hord : ∀ t, (D_rows t).bound ≤ r)
    (hconst : ∀ t x s, (D_rows t).value x (spike s 0) = 0)
    (R : S → List (ChartTerm p T))
    (hinv : ∀ h : T → O → ℝ, (∀ t, Smooth p (h t)) → ∀ x t,
      (D_rows t).value x (liftAll p (fun s => evalRow p (R s) h) x) = h t x) :
    Fintype.card T < Fintype.card S := by
  have : Nonempty O := ⟨p⟩
  let E := frame hO p
  let D : Op n O S T ℝ := Formula.system D_rows
  let Rf : S → Formula (calculus p) T := fun s => translateTerms hO (R s)
  let Rop : Op n O T S ℝ := Formula.system Rf
  have hD : Prolonged (calculus p) D := Formula.system_prolonged E D_rows
  have hR : Prolonged (calculus p) Rop := Formula.system_prolonged E Rf
  have hloss : Loss D r := by
    intro x z t a hz
    exact (D_rows t).finite x z a fun s c hc =>
      hz s c fun i => (hc i).trans (Nat.add_le_add_left (hord t) _)
  have htrans : ∀ x s, D x (spike s 0) = 0 := by
    intro x s
    have hhol : Holonomic (calculus p) (fun y => D y (spike s 0)) :=
      hD.holonomic (holonomic_const_spike s)
    exact hhol.zero (fun y t => by
      change (D_rows t).act y (spike s 0) 0 = 0
      rw [Formula.act_value]
      exact hconst t y s) x
  have hP := (hD.comp hR).complement
  have heq : ∀ x y, D x (Rop x y) = y := by
    have hzero := zero_on_tests E hP (by
      intro z hz x t
      change z x t 0 - D x (Rop x (z x)) t 0 = 0
      have hholR : Holonomic (calculus p) (fun y => Rop y (z y)) := hR.holonomic hz
      let h : T → O → ℝ := fun t y => z y t 0
      have hh : ∀ t, Smooth p (h t) := fun t => hz.regular t 0
      have hval (y : O) (s : S) : Rop y (z y) s 0 = evalRow p (R s) h y := by
        change (Rf s).act y (z y) 0 = _
        rw [Formula.act_value]
        exact translateTerms_eval hO (R s) hz y
      have hjet : Rop x (z x) = liftAll p (fun s => evalRow p (R s) h) x := by
        have hsm : ∀ s, Smooth p (evalRow p (R s) h) := fun s => by
          have : evalRow p (R s) h = fun y => Rop y (z y) s 0 := funext fun y => (hval y s).symm
          rw [this]
          exact hholR.regular s 0
        have hholL := lift_holonomic hO hsm
        have hdiff : Holonomic (calculus p) (fun y => Rop y (z y) - liftAll p (fun s => evalRow p (R s) h) y) := by
          refine ⟨fun s a => (calculus p).sub_good _ _ (hholR.regular s a) (hholL.regular s a), ?_⟩
          intro i s a y
          change (calculus p).d i ((fun w => Rop w (z w) s a) - (fun w => liftAll p (fun s => evalRow p (R s) h) w s a)) y = _
          rw [(calculus p).d_sub i _ _ (hholR.regular s a) (hholL.regular s a), Pi.sub_apply,
              hholR.deriv i s a y, hholL.deriv i s a y]
          rfl
        have hz0 := hdiff.zero (fun y s => by
          change Rop y (z y) s 0 - lift p (evalRow p (R s) h) y 0 = 0
          rw [lift_zero (hsm s) hO, hval y s, sub_self]) x
        exact sub_eq_zero.mp hz0
      have hd0 : D x (Rop x (z x)) t 0 = (D_rows t).value x (Rop x (z x)) :=
        Formula.act_value (D_rows t) x (Rop x (z x))
      rw [hd0, hjet, hinv h hh x t, sub_self])
    intro x y
    exact (sub_eq_zero.mp (hzero x y)).symm
  exact strict_threshold_order hD hR hloss heq htrans

end HigherOrderPDE.Engine
end
