module

public import gromov.rule
public import gromov.targets

@[expose] public section

/-! Read coordinate partial derivatives from the Fréchet derivative
towers used in the original statement, including the order-zero slot. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Filter Topology Gromov.Jets Gromov.Jets.RealChart Gromov.Universal

namespace Gromov.Targets

variable {n q k : ℕ} {O : Set (R n)} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def axes : (l : List (Fin n)) → Fin l.length → R n
  | [] => Fin.elim0
  | i::l => Fin.cons (basisVector i) (axes l)

def probe (k : ℕ) (l : List (Fin n)) : Tower n k F →L[ℝ] F :=
  if h : l.length ≤ k then
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin l.length => R n) F (axes l)).comp
      (ContinuousLinearMap.proj (⟨l.length,Nat.lt_succ_of_le h⟩ : Fin (k+1)))
  else 0

def OnPatch (O : Set (R n)) (f : R n → F) := ∀ x : O, ContDiffAt ℝ ∞ f x.val

lemma onPatch_iff (hO : IsOpen O) (f : R n → F) :
    OnPatch O f ↔ ContDiffOn ℝ ∞ f O :=
  ⟨fun h x hx => (h ⟨x,hx⟩).contDiffWithinAt,
    fun h x => h.contDiffAt (hO.mem_nhds x.property)⟩

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
lemma restrict_germ (hO : IsOpen O) (p x : O) (g : R n → F) :
    (fun y => g (retract p y).val) =ᶠ[𝓝 x.val] g := by
  filter_upwards [hO.eventually_mem x.property] with y hy
  simp [retract,hy]

lemma restrict_smooth (hO : IsOpen O) (p : O) {f : R n → ℝ} (hf : OnPatch O f) :
    Smooth p (fun x : O => f x.val) :=
  fun x => (hf x).congr_of_eventuallyEq (restrict_germ hO p x f)

lemma iter_tower (hO : IsOpen O) (p : O) {f : R n → ℝ} (hf : OnPatch O f)
    (l : List (Fin n)) (x : O) :
    iterD p l (fun y => f y.val) x = iteratedFDeriv ℝ l.length f x.val (axes l) := by
  induction l generalizing x with
  | nil => exact (iteratedFDeriv_zero_apply (f := f) (x := x.val) (axes [])).symm
  | cons i l ih =>
    let g : R n → ℝ := fun y => iteratedFDeriv ℝ l.length f y (axes l)
    have he : (fun y => iterD p l (fun w => f w.val) (retract p y)) =ᶠ[𝓝 x.val] g := by
      simp_rw [ih]
      exact restrict_germ hO p x g
    have hc : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ l.length f) x.val :=
      (hf x).iteratedFDeriv_right (by simp)
    rw [iterD,partialD,he.fderiv_eq]
    have hh := (hc.differentiableAt (by simp)).iteratedFDeriv_succ_apply_left'
      (m := Fin.cons (basisVector i) (axes l))
    simp only [Fin.cons_zero,Fin.tail_cons] at hh
    exact hh.symm

lemma probe_apply (hO : IsOpen O) (p : O) {f : R n → F} (hf : OnPatch O f)
    (L : F →L[ℝ] ℝ) (l : List (Fin n)) (hl : l.length ≤ k) (x : O) :
    L (probe k l (jet k f x.val)) = iterD p l (fun y => L (f y.val)) x := by
  have hc : OnPatch O (L ∘ f) := fun y => L.contDiff.contDiffAt.comp _ (hf y)
  change _ = iterD p l (fun y => (L ∘ f) y.val) x
  rw [iter_tower hO p hc l x,L.iteratedFDeriv_comp_left (hf x) (by simp),probe,dite_eq_left hl]
  rfl

def gather (k : ℕ) (z : Tower n k (R q)) (t : Index n q) : ℝ :=
  probe k (word_exists t.2).choose z t.1

def slot (t : SymSlot n) : Mat n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj t.out.2 : R n →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj t.out.1 : Mat n →L[ℝ] R n)

def tensorData (k : ℕ) : Expr.Data n (Tower n k (Mat n)) :=
  fun t l => (slot t).comp (probe k l)

def fields (hO : IsOpen O) (p : O) {X : R n → R q} (hX : OnPatch O X) : Fields p q :=
  fun r => ⟨fun y => X y.val r,restrict_smooth hO p
    (fun x => (contDiffAt_pi.mp (hX x)) r)⟩

def inputs (hO : IsOpen O) (p : O) {h : R n → Mat n} (hh : OnPatch O h) : Input p :=
  fun t => ⟨fun y => slot t (h y.val),restrict_smooth hO p
    (fun x => (slot t).contDiff.contDiffAt.comp _ (hh x))⟩

lemma gather_reads (hO : IsOpen O) (p x : O) {X : R n → R q} (hX : OnPatch O X) (k : ℕ) :
    Expr.Reads k (fields hO p hX) x (gather k (jet k X x.val)) :=
  fun t hl => probe_apply hO p hX (ContinuousLinearMap.proj t.1) _ hl x

lemma tensor_reads (hO : IsOpen O) (p x : O) {h : R n → Mat n} (hh : OnPatch O h) (k : ℕ) :
    Expr.ReadsData k (inputs hO p hh) x (tensorData k) (jet k h x.val) :=
  fun t l hl => probe_apply hO p hh (slot t) l hl x

end Gromov.Targets
end
