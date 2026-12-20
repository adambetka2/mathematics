module

public import gromov.lifting.conclusion

@[expose] public section

/-! Any given first variation at a regular map extends through every formal order.
This says nothing about convergence in the formal parameter. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Gromov.Targets

namespace Gromov.Lifting.Formal

variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    [IsManifold 𝓘(ℝ,R n) ∞ M] {X V : M → R q} {U : Set (M → R q)}

/-- Symmetric bilinear polarization of the quadratic metric operator. -/
def pair (X V : M → R q) : Tensors n M :=
  (1/2 : ℝ) • (metric (X+V) - metric X - metric V)

lemma pair_smooth (hX : SmoothMap n X) (hV : SmoothMap n V) : SmoothTensor (pair (n := n) X V) := by
  have h := ((metric_tensor (hX.add hV)).sub (metric_tensor hX)).sub (metric_tensor hV)
  refine ⟨fun c => (h.1 c).const_smul (1/2 : ℝ),?_,?_⟩
  · intro c x hx i j
    exact congrArg ((1/2 : ℝ) • ·) (h.2.1 c x hx i j)
  · intro c d x hx hd i j
    have e := congrArg (fun z : ℝ => (1/2 : ℝ) * z) (h.2.2 c d x hx hd i j)
    simp only [Finset.mul_sum] at e
    refine e.trans ?_
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [IsManifold 𝓘(ℝ,R n) ∞ M] in
lemma pair_eq (hX : SmoothMap n X) (hV : SmoothMap n V)
    {c : Chart n M} {x : R n} (hx : x ∈ c.val.target) (i j : Fin n) :
    pair X V c x i j = (1/2 : ℝ) * linearized X V c x i j := by
  simp only [pair,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,metric_sum hX hV hx]
  ring

omit [IsManifold 𝓘(ℝ,R n) ∞ M] in
lemma residual {g : Tensors n M} {ι : Type} [Fintype ι] (f : ι → Tensors n M)
    (hg : SmoothTensor g) (hf : ∀ i, SmoothTensor (f i)) :
    SmoothTensor (g - ∑ i, f i) := by
  classical
  suffices ∀ s : Finset ι, SmoothTensor (g - ∑ i ∈ s, f i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,add_comm,← sub_sub]
    exact ih.sub (hf _)

/-- The coefficient of order m+2 of the metric of
X + t*Y(0) + t²*Y(1) + ... , with ordinary power series coefficients. -/
def coefficient (X : M → R q) (Y : ℕ → M → R q) (m : ℕ) : Tensors n M :=
  linearized X (Y (m+1)) + (∑ i : Fin (m+1), (1/2 : ℝ) • linearized (Y i) (Y (m-i.val)))

/-- The constant coefficient is the metric of X and the first coefficient is
the linearized tensor of the prescribed V. Every higher coefficient is arbitrary. -/
theorem extend (hi : Infinitesimal n U) (hX : X ∈ U) (hV : SmoothMap n V)
    (g : ℕ → Tensors n M) (hg : ∀ m, SmoothTensor (g m)) :
    ∃ Y : ℕ → M → R q, Y 0 = V ∧ (∀ i, SmoothMap n (Y i)) ∧
      ∀ m, same (coefficient X Y m) (g m) := by
  classical
  obtain ⟨_,_,_,_,_,_,H⟩ := hi
  let A := {Y : M → R q // SmoothMap n Y}
  let B := {f : Tensors n M // SmoothTensor f}
  have solve (f : B) : ∃ w : A, same (linearized X w.val) f.val := by
    obtain ⟨w,hw,he,_⟩ := H X hX f.val f.property
    exact ⟨⟨w,hw⟩,he⟩
  choose R₀ hR using solve
  let err := fun m (a : ∀ j, j < m+1 → A) (i : Fin (m+1)) =>
    pair (n := n) (a i.val i.isLt).val (a (m-i.val) (by omega)).val
  have he (m : ℕ) (a : ∀ j, j < m+1 → A) :
      SmoothTensor (g m - ∑ i, err m a i) :=
    residual _ (hg _) (fun _ => pair_smooth (Subtype.property _) (Subtype.property _))
  let step : ∀ m, (∀ j, j < m → A) → A
    | 0, _ => ⟨V,hV⟩
    | m+1, a => R₀ ⟨_,he m a⟩
  let Y : ℕ → A := Nat.strongRec (motive := fun _ => A) step
  refine ⟨fun j => (Y j).val,?_,fun i => (Y i).property,?_⟩
  · have eq : Y 0 = ⟨V,hV⟩ := Nat.strongRec_eq (motive := fun _ => A) step 0
    exact congrArg Subtype.val eq
  intro m c x hx
  let a := fun j (_ : j < m+1) => Y j
  have h₁ : Y (m+1) = R₀ ⟨_,he m a⟩ := Nat.strongRec_eq (motive := fun _ => A) step (m+1)
  have h₂ : linearized X (Y (m+1)).val c x = (g m - ∑ i, err m a i) c x := by
    rw [h₁]
    exact hR _ c hx
  funext i j
  simp only [coefficient,Pi.add_apply,h₂,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have h₃ (l : Fin (m+1)) : err m a l c x i j =
      (1/2 : ℝ) * linearized (Y l.val).val (Y (m-l.val)).val c x i j :=
    pair_eq (Y l.val).property (Y (m-l.val)).property hx i j
  simp only [h₃,sub_add_cancel]

/-- Infinitesimal isometric bendings have no higher formal obstruction on
the very same family for which short homotopy lifting was proved. -/
theorem bending (hn : 0 < n) (hq : slots n < q)
    [Nonempty M] [T2Space M] [SecondCountableTopology M] :
    ∃ (k : ℕ) (C : Cover n M) (S : Nash.Machine n q k),
      GoodSet n (ClassOf C S) ∧ Lifts C S ∧
      ∀ X ∈ ClassOf C S, ∀ V, SmoothMap n V → same (linearized X V) (0 : Tensors n M) →
        ∃ Y : ℕ → M → R q, Y 0 = V ∧ (∀ i, SmoothMap n (Y i)) ∧
          same (linearized X (Y 0)) (0 : Tensors n M) ∧
          ∀ m, same (coefficient X Y m) (0 : Tensors n M) := by
  obtain ⟨k,C,S,hg,hi,_,hl⟩ := parametric n q hn hq M
  refine ⟨k,C,S,hg,hl,?_⟩
  intro X hx V hv he
  have hz : SmoothTensor (0 : Tensors n M) := by
    have H := metric_tensor hv
    simpa using H.sub H
  obtain ⟨Y,h₀,hr,h⟩ := extend hi hx hv (fun _ => 0) (fun _ => hz)
  exact ⟨Y,h₀,hr,h₀.symm ▸ he,h⟩

end Gromov.Lifting.Formal
end
