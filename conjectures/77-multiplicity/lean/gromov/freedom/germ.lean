module

public import gromov.freedom.count
public import gromov.bendings.splice

@[expose] public section

/-! Derivative boxes of actual sections in arbitrary source and target charts. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Freedom

open scoped ContDiff Manifold
open Filter Topology Set Targets Jets Jets.RealChart

variable {n q : ℕ} {O : Set (R n)} {p : O} {S : Type} {z w : O → Jet n S ℝ}

lemma difference (hz : Holonomic (calculus p) z) (hw : Holonomic (calculus p) w) :
    Holonomic (calculus p) (z - w) := by
  refine ⟨fun s a => (calculus p).sub_good _ _ (hz.regular s a) (hw.regular s a),?_⟩
  intro i s a x
  have he := congrFun ((calculus p).d_sub i _ _ (hz.regular s a) (hw.regular s a)) x
  exact he.trans (congrArg₂ (· - ·) (hz.deriv i s a x) (hw.deriv i s a x))

lemma local_eq (hO : IsOpen O) (hz : Holonomic (calculus p) z) (hw : Holonomic (calculus p) w)
    (he : ∀ s, (fun x => z (retract p x) s 0) =ᶠ[𝓝 p.val] fun x => w (retract p x) s 0) :
    z p = w p := by
  have ht (s : S) (a : MI n) :
      (fun x => z (retract p x) s a) =ᶠ[𝓝 p.val] fun x => w (retract p x) s a := by
    induction a using mi_induction with
    | base => exact he s
    | step a i ih =>
      filter_upwards [hO.eventually_mem p.property,ih.eventuallyEq_nhds] with x hx h
      rw [← hz.deriv i s a _,← hw.deriv i s a _]
      change fderiv ℝ _ (retract p x).val _ = fderiv ℝ _ (retract p x).val _
      rw [show (retract p x).val = x by simp [retract,hx],h.fderiv_eq]
  funext s a
  simpa only [retract_val] using (ht s a).eq_of_nhds

def readField (p : O) (V : R n → R q) : O → Jet n (Fin q) ℝ :=
  liftAll p fun r x => V x.val r

lemma read_smooth (hO : IsOpen O) (p : O) {V : R n → R q} (hv : OnPatch O V) (r : Fin q) :
    Jets.RealChart.Smooth p (fun x => V x.val r) :=
  restrict_smooth hO p (f := fun x => V x r) (fun x => contDiffAt_pi.mp (hv x) r)

lemma read_hol (hO : IsOpen O) (p : O) {V : R n → R q} (hv : OnPatch O V) :
    Holonomic (calculus p) (readField p V) :=
  lift_holonomic hO (read_smooth hO p hv)

lemma read_val (hO : IsOpen O) (p : O) {V : R n → R q} (hv : OnPatch O V) (x : O) (r : Fin q) :
    readField p V x r 0 = V x.val r := lift_zero (read_smooth hO p hv r) hO x

end Gromov.Freedom
end
