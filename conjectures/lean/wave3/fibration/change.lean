module
public import wave3.fibration.arc
@[expose] public section
noncomputable section
namespace Wave3.Lift
open Function Filter
variable {A : Type} [TopologicalSpace A] {u v : Fam A}

def reparam (u v : Fam A) := plug (back u) (normed v)
def scale (u v : Fam A) : Fam A := fun a _ => len v a / len u a

namespace Speed
variable (h : Speed u) (k : Speed v)
include h
lemma bd (a : A) (x : ℝ) : HasDerivAt (back u a) (u a (back u a x) / len u a)⁻¹ x := by
  have hc : Continuous (back u a) := h.bc.comp (continuous_const.prodMk continuous_id)
  exact HasDerivAt.of_local_left_inverse hc.continuousAt (h.nd a _)
    (div_pos (h.pos _ _) (h.lp _)).ne' (Eventually.of_forall (h.nb a))

include k
lemma rc : Continuous (uncurry (reparam u v)) :=
  h.bc.comp (continuous_fst.prodMk k.nc)

lemma rd (a : A) (x : ℝ) : HasDerivAt (reparam u v a)
    ((u a (reparam u v a x) / len u a)⁻¹ * (v a x / len v a)) x :=
  (h.bd a _).comp x (k.nd a x)

lemma rs : Smooth (reparam u v) := by
  intro n
  induction n with
  | zero => exact h.rc k
  | succ n ih =>
    rw [Jet]
    refine ⟨h.rc k,fun a x => (h.rd k a x).differentiableAt,?_⟩
    let l (w : Fam A) : Fam A := fun a _ => len w a
    have e : D (reparam u v) =
        (plug u (reparam u v) * (l u)⁻¹)⁻¹ * (v * (l v)⁻¹) := by
      funext a x
      simp only [D,(h.rd k a x).deriv,div_eq_mul_inv]
      rfl
    rw [e]
    have a1 : Jet n (l u)⁻¹ := (constFamily h.lc n).inv fun a _ => (h.lp a).ne'
    have a2 : Jet n (l v)⁻¹ := (constFamily k.lc n).inv fun a _ => (k.lp a).ne'
    exact ((((h.sm n).comp ih).mul a1).inv (fun a x =>
      mul_ne_zero (h.pos _ _).ne' (inv_ne_zero (h.lp a).ne'))).mul ((k.sm n).mul a2)

lemma rp (a : A) (x : ℝ) : reparam u v a (x+1) = reparam u v a x + 1 := by
  apply (h.ni a).injective
  unfold reparam plug
  rw [h.shift,h.nb,h.nb,k.shift]

lemma sc : Smooth (scale u v) :=
  constFamily (k.lc.div h.lc fun a => (h.lp a).ne')

lemma factor (a : A) (x : ℝ) :
    scale u v a x * D (reparam u v) a x * u a (reparam u v a x) = v a x := by
  have p := h.lp a
  have q := k.lp a
  have r := h.pos a (reparam u v a x)
  rw [D,(h.rd k a x).deriv,scale]
  field_simp
end Speed
end Wave3.Lift
