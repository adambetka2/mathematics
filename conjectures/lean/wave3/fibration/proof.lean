module
public import wave3.fibration.change
@[expose] public section
noncomputable section
namespace Wave3.Lift
open Function
variable {A : Type} [TopologicalSpace A] {u v f : Fam A}

def move (u v f : Fam A) := scale u v * plug f (reparam u v)

omit [TopologicalSpace A] in
lemma dscale (u v : Fam A) : D (scale u v) = 0 := by
  funext a x
  exact deriv_const _ _

lemma first (h : Speed u) (k : Speed v) (hf : Smooth f) :
    D (move u v f) = scale u v * (plug (D f) (reparam u v) * D (reparam u v)) := by
  unfold move
  have H : Smooth (plug f (reparam u v)) := fun n => (hf n).comp (h.rs k n)
  rw [dmul (h.sc k).diff H.diff,dscale,zero_mul,zero_add,dplug hf.diff (h.rs k).diff]

lemma Smooth.d (h : Smooth f) : Smooth (D f) := by
  intro n
  have e := h (n+1)
  rw [Jet] at e
  exact e.2.2

lemma second (h : Speed u) (k : Speed v) (hf : Smooth f) :
    let r := reparam u v
    D (D (move u v f)) = scale u v * ((plug (D (D f)) r * D r) * D r + plug (D f) r * D (D r)) := by
  let r := reparam u v
  have H : Smooth (plug (D f) r) := fun n => (hf.d n).comp (h.rs k n)
  have J : Smooth (plug (D f) r * D r) := fun n => (H n).mul ((h.rs k).d n)
  rw [first h k hf,dmul (h.sc k).diff J.diff,dscale,zero_mul,zero_add,
    dmul H.diff (h.rs k).d.diff,dplug hf.d.diff (h.rs k).diff]

theorem circle (A : Type) [TopologicalSpace A] (q : ℕ) : Transport A q := by
  intro u v h k F M
  refine ⟨fun i => move u v (F i),⟨?_,?_,?_,?_⟩,?_⟩
  · intro i n
    exact (h.sc k n).mul ((M.sm i n).comp (h.rs k n))
  · intro i a x
    simp only [move,scale,Pi.mul_apply,plug,h.rp k,M.per i a _]
  · intro a x
    have e (i) : D (move u v (F i)) a x ^ 2 =
        (scale u v a x * D (reparam u v) a x)^2 * D (F i) a (reparam u v a x)^2 := by
      rw [first h k (M.sm i)]
      simp only [Pi.mul_apply,plug]
      ring
    simp_rw [e]
    rw [← Finset.mul_sum,M.metric,← mul_pow,h.factor k]
  · intro a x
    let r := reparam u v
    obtain ⟨i,j,e⟩ := M.free a (r a x)
    have p : scale u v a x * D r a x ≠ 0 :=
      left_ne_zero_of_mul (show scale u v a x * D r a x * u a (r a x) ≠ 0 by
        rw [show r = reparam u v from rfl,h.factor k]; exact (k.pos _ _).ne')
    refine ⟨i,j,?_⟩
    rw [second h k (M.sm j),second h k (M.sm i),first h k (M.sm i),first h k (M.sm j)]
    simp only [Pi.mul_apply,Pi.add_apply,plug]
    convert mul_ne_zero (mul_ne_zero (pow_ne_zero 2 p) (right_ne_zero_of_mul p)) e using 1
    unfold r
    ring
  · intro a ha i
    have e : len u a = len v a := by simp [len,arc,ha]
    have b (x) : reparam u v a x = x := by
      apply (h.ni a).injective
      unfold reparam plug
      rw [h.nb]
      simp [normed,arc,e,ha]
    funext x
    simp only [move,Pi.mul_apply,scale,plug,b,e,div_self (k.lp a).ne',one_mul]
end Wave3.Lift
