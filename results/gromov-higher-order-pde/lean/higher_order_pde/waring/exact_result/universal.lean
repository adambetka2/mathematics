module

public import higher_order_pde.waring.exact_result.assembly

@[expose] public section

/-! A single pointwise formula, affine in the input tensor, for exact
differential Waring realization. A fixed linear left inverse recovers
the source point. For odd degree the operator is precisely PhiP. -/

set_option autoImplicit false
noncomputable section

namespace HigherOrderPDE.Waring.Exact
open Finset
open scoped ContDiff
open Gromov.Targets

variable {n p : ℕ}

variable {q : ℕ}

def labels (n p : ℕ) : Fin (width n p) ≃ Output n p :=
  (Fintype.equivFinOfCardEq (output_card n p)).symm

def Design.graph (D : Design n p) (z : Input n p) (i : Fin (width n p)) :=
  D.build z (labels n p i)

def Design.signs (D : Design n p) (i : Fin (width n p)) :=
  D.packet.sign (labels n p i).2

def signed (p : ℕ) (σ : R q) (f : R n → R q) (x : R n) : TenP n p :=
  fun I => ∑ i, σ i * ∏ m, d1 (I m) f x i

theorem signed_sym (σ : R q) (f : R n → R q) (x : R n) :
    IsSymTen (signed p σ f x) := by
  intro τ I
  apply sum_congr rfl
  intro i _
  exact congrArg (σ i * ·) (Equiv.prod_comp τ (fun m => d1 (I m) f x i))

theorem Design.graph_smooth (D : Design n p) : ContDiff ℝ ∞ D.graph :=
  contDiff_pi.mpr fun i => (contDiff_pi.mp D.smooth) (labels n p i)

theorem Design.affine (D : Design n p) (x : R n) (a b : TenP n p) (s : ℝ) :
    D.graph (x,a+s • b) = D.graph (x,a) + s • (D.graph (x,b) - D.graph (x,0)) := by
  funext i
  simp only [graph,build,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  generalize labels n p i = j
  rcases j with ⟨j|j,k⟩ <;> simp [X,Y,highX,smul_eq_mul] <;> ring

theorem Design.coordinate_eq (D : Design n p) {c : R n → TenP n p} {x : R n}
    (h : DifferentiableAt ℝ c x) (i : Fin (width n p)) (k : Fin n) :
    d1 k (D.graph ∘ along c) x i = d1 k (fun y => D.build (along c y) (labels n p i)) x := by
  have hd (j : Fin (width n p)) : DifferentiableAt ℝ (fun y => D.graph (along c y) j) x :=
    (((contDiff_pi.mp D.graph_smooth) j).differentiable (by simp) _).comp x (along_deriv h)
  change fderiv ℝ (fun y j => D.graph (along c y) j) x (basisVector k) i = _
  rw [fderiv_pi hd]
  rfl

theorem Design.signed_exact (D : Design n p) {c : R n → TenP n p} {x : R n}
    (h : DifferentiableAt ℝ c x) (hc : IsSymTen (c x)) :
    signed p D.signs (D.graph ∘ along c) x = c x := by
  apply slotP_separates _ _ (signed_sym _ _ _) hc
  intro t
  change (∑ i, D.signs i * ∏ m, d1 (repT t m) (D.graph ∘ along c) x i) = c x (repT t)
  simp_rw [D.coordinate_eq h]
  exact (Equiv.sum_comp (labels n p) (fun j => D.packet.sign j.2 *
    ∏ k, d1 (repT t k) (fun y => D.build (along c y) j) x)).trans (D.slot h t)

theorem Design.odd_exact (D : Design n p) (ho : Odd p) {c : R n → TenP n p}
    {x : R n} (h : DifferentiableAt ℝ c x) (hc : IsSymTen (c x)) :
    PhiP p (D.graph ∘ along c) x = c x := by
  have hh := D.signed_exact h hc
  funext I
  simpa [signed,signs,D.packet.positive ho,PhiP] using congrFun hh I

def Design.readRow (D : Design n p) (a : Row n p) : R (width n p) →L[ℝ] ℝ :=
  ∑ j : Fin p, (D.packet.sign j * D.packet.factor j^(p-1) * node j^(p-2)) •
    (ContinuousLinearMap.proj ((labels n p).symm (a,j)) : R (width n p) →L[ℝ] ℝ)

theorem Design.readRow_graph (D : Design n p) (a : Row n p) (z : Input n p) :
    D.readRow a (D.graph z) = D.Y a z := by
  simpa [readRow,graph,build] using D.packet.read D.degree (D.X a z) (D.Y a z)

/-- The lower frame contains the linear coordinates of the source. Reading
them out gives an immersion and injection without extra cancelling pairs. -/
theorem Design.projection (D : Design n p) :
    ∃ B : R (width n p) →L[ℝ] R n, ∀ z, B (D.graph z) = z.1 := by
  obtain ⟨b,hb⟩ := D.low.left (by have := D.degree; omega)
  let A (i : Fin n) : R (width n p) →L[ℝ] ℝ :=
    ∑ j, b i j • D.readRow (.inr j)
  refine ⟨ContinuousLinearMap.pi A,?_⟩
  intro z
  funext i
  change A i (D.graph z) = z.1 i
  simpa [A,readRow_graph,Y] using hb z.1 i

/-- Smooth dependence on the point and the tensor value. The reconstruction
identity is local to any point where c has a derivative and c x is symmetric. -/
def SectionAt (p : ℕ) (H : Input n p → R q) : Prop :=
  ∀ c : R n → TenP n p, ∀ x, DifferentiableAt ℝ c x → IsSymTen (c x) →
    PhiP p (fun y => H (y,c y)) x = c x

def AffineInput (H : Input n p → R q) : Prop :=
  ∀ x a b (s : ℝ), H (x,a+s • b) = H (x,a) + s • (H (x,b)-H (x,0))

theorem universal_odd (hn : 0 < n) (hp : 2 ≤ p) (ho : Odd p) :
    ∃ (H : Input n p → R (width n p)) (B : R (width n p) →L[ℝ] R n),
      ContDiff ℝ ∞ H ∧ AffineInput H ∧ (∀ z, B (H z) = z.1) ∧ SectionAt p H := by
  obtain ⟨D⟩ := design_exists hn hp
  obtain ⟨B,hB⟩ := D.projection
  exact ⟨D.graph,B,D.graph_smooth,D.affine,hB,fun _ _ h hc => D.odd_exact ho h hc⟩

theorem universal_signed (hn : 0 < n) (hp : 2 ≤ p) :
    ∃ (σ : R (width n p)) (H : Input n p → R (width n p))
      (B : R (width n p) →L[ℝ] R n),
      (∀ j, σ j = 1 ∨ σ j = -1) ∧ (Odd p → ∀ j, σ j = 1) ∧
      ContDiff ℝ ∞ H ∧ AffineInput H ∧ (∀ z, B (H z) = z.1) ∧
      ∀ c : R n → TenP n p, ∀ x, DifferentiableAt ℝ c x → IsSymTen (c x) →
        signed p σ (fun y => H (y,c y)) x = c x := by
  obtain ⟨D⟩ := design_exists hn hp
  obtain ⟨B,hB⟩ := D.projection
  exact ⟨D.signs,D.graph,B,fun j => D.packet.signs _,fun h j => D.packet.positive h _,
    D.graph_smooth,D.affine,hB,fun _ _ h hc => D.signed_exact h hc⟩

end HigherOrderPDE.Waring.Exact
