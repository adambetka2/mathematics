module

public import MinimumWidth.Powers.StripData
public import MinimumWidth.Powers.Evaluation

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Width.Powers

open PowerSeries Wave3.Width.CK

namespace StripData

variable {p : ℕ} (D : StripData p) {x : ℝ × ℝ}

lemma validA (hx : |x.1| < D.ε) (hy : |x.2| < 1) (i : Fin (p+2)) :
    Valid x (D.A i) :=
  ⟨_,_,D.boundedA i,hx,hy.trans (by unfold r0 R0; norm_num)⟩

lemma validB (hx : |x.1| < D.ε) (hy : |x.2| < 1) (i : Fin (p+2)) :
    Valid x (D.B i) :=
  ⟨_,_,D.boundedB i,hx,hy.trans (by unfold r0 R0; norm_num)⟩

lemma sum_power (hx : |x.1| < D.ε) (hy : |x.2| < 1) (u v : ℝ) :
    ∑ i, (u * value x (D.A i) + v * value x (D.B i))^p = D.scale * x.2 * u^p := by
  have hu := Valid.scalar (x := x) u
  have hv := Valid.scalar (x := x) v
  have ha i := hu.mul (D.validA hx hy i)
  have hb i := hv.mul (D.validB hx hy i)
  have h := congrArg (value x) (D.identity (real u) (real v))
  have hs := Valid.scalar (x := x) D.scale
  rw [value_sum (fun i => ((ha i).add (hb i)).pow p),
    value_mul (hs.mul Valid.var) (hu.pow p), value_mul hs Valid.var,
    value_pow hu, value_real, value_real, value_z] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  rw [value_pow ((ha i).add (hb i)), value_add (ha i) (hb i),
    value_mul hu (D.validA hx hy i), value_mul hv (D.validB hx hy i), value_real, value_real]

lemma along_relation (hx : |x.1| < D.ε) (hy : |x.2| < 1) (i : Fin (p+2)) :
    (1-x.2^2) * value x (Ds (along (D.A i))) +
      ((p:ℝ)⁻¹*x.2) * value x (along (D.A i)) =
      value x (D.B i) - value (0,x.2) (D.B i) := by
  have ha := (D.validA hx hy i).primitive
  have hb := D.validB hx hy i
  have hv := Valid.var (x := x)
  have h₁ := Valid.one.sub (hv.pow 2)
  have hr := Valid.scalar (x := x) (p:ℝ)⁻¹
  have h₂ := hr.mul hv
  have h := congrArg (value x) (along_push (D.equation i))
  rw [push, speed, growth, value_add (h₁.mul ha.deriv) (h₂.mul ha),
    value_mul h₁ ha.deriv, value_mul h₂ ha, value_mul hr hv,
    value_sub Valid.one (hv.pow 2), value_pow hv, value_sub hb hb.initial, value_initial,
    value_one, value_z, value_real] at h
  exact h

end StripData

end Wave3.Width.Powers
end
