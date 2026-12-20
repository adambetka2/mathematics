module
public import wave3.elliptic_surfaces.statement
@[expose] public section
noncomputable section
namespace Wave3.Elliptic
open scoped unitInterval
variable {D : Type} [TopologicalSpace D]

def shear (B : Form D) : C(D, ℂ) :=
  ⟨fun x => ↑(B.a x - B.c x) + ↑(2 * B.b x) * Complex.I, by fun_prop⟩

lemma ne_zero (B : Form D) (x : D) (h : B.det x < 0) : shear B x ≠ 0 := by
  intro e
  have a : B.a x - B.c x = 0 := by simpa [shear] using congrArg Complex.re e
  have b : 2 * B.b x = 0 := by simpa [shear] using congrArg Complex.im e
  unfold Form.det at h
  rw [sub_eq_zero.mp a,show B.b x = 0 by linarith] at h
  nlinarith [sq_nonneg (B.c x)]

lemma rotate {B : Form D} {x y : D} {θ : ℝ} (h : Matches B x y θ) :
    shear B x = shear B y * Complex.exp (-(θ:ℂ)*Complex.I + -(θ:ℂ)*Complex.I) := by
  obtain ⟨ha,hb,hc⟩ := h
  rw [Complex.exp_add, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext <;> simp [shear,ha,hb,hc, -Complex.ofReal_cos, -Complex.ofReal_sin, pow_two] <;> ring

lemma constant (u : C(I, ℂ)) (h : ∀ t, Complex.exp (u t) = 1) : u 0 = u 1 := by
  apply Complex.isCoveringMap_exp.const_of_comp u.continuous _ 0 1
  intro t t'
  exact Subtype.ext ((h t).trans (h t').symm)

lemma edge_change {B : Form D} {x y : C(I, D)} {θ : C(I, ℝ)}
    (h : ∀ t, Matches B (x t) (y t) (θ t))
    (L : C(D, ℂ)) (hl : Complex.exp ∘ L = shear B) (ht : θ 0 < θ 1) :
    (L (x 1)).im - (L (x 0)).im < (L (y 1)).im - (L (y 0)).im := by
  let u : C(I, ℂ) := ⟨fun t => L (x t) - (L (y t) +
    (-(θ t:ℂ)*Complex.I + -(θ t:ℂ)*Complex.I)), by fun_prop⟩
  have he (z) : Complex.exp (L z) = shear B z := congrFun hl z
  have hu : ∀ t, Complex.exp (u t) = 1 := by
    intro t
    simp only [u,ContinuousMap.coe_mk,Complex.exp_sub]
    rw [Complex.exp_add,he,he,← rotate (h t),div_self]
    rw [← he]
    exact Complex.exp_ne_zero _
  have e := congrArg Complex.im (constant u hu)
  simp [u] at e
  linarith

theorem obstruction [SimplyConnectedSpace D] [LocallyPathConnectedSpace D]
    (P : Octagon D) : ¬ EllipticData P := by
  rintro ⟨A,B,pos,gauss,glue⟩
  have hn (z : D) : shear B z ≠ 0 :=
    ne_zero B z (by linarith [(pos z).2,gauss z])
  obtain ⟨L,⟨_,hl⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (shear B) (a₀ := P.vertex 0) (Complex.exp_log (hn _)) hn
  let a (i : Fin 8) := (L (P.vertex i)).im
  have h (i : Fin 4) : a (Fin.castAdd 4 i + 1) - a (Fin.castAdd 4 i) <
      a (Fin.natAdd 4 i) - a (Fin.natAdd 4 i + 1) := by
    let y : C(I,D) := (P.edge (Fin.natAdd 4 i)).comp
      ⟨unitInterval.symm,unitInterval.continuous_symm⟩
    have e := edge_change (x := P.edge (Fin.castAdd 4 i)) (y := y) (θ := P.angle i)
      (glue i) L hl (P.turn i)
    simpa [a,y,P.start,P.finish] using e
  have h₀ : a 1 - a 0 < a 4 - a 5 := h 0
  have h₁ : a 2 - a 1 < a 5 - a 6 := h 1
  have h₂ : a 3 - a 2 < a 6 - a 7 := h 2
  have h₃ : a 4 - a 3 < a 7 - a 0 := h 3
  linarith only [h₀,h₁,h₂,h₃]
end Wave3.Elliptic
