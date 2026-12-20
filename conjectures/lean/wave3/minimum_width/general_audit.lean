import wave3.minimum_width.general_quadratic

open Wave3.Width Wave3.Width.General
open HigherOrderPDE.Waring.Cone (Plane e v)
open scoped ContDiff

example (H : Plane → V) (hs : ContDiff ℝ ∞ H) (h : Realizes H)
    (z : Plane) : fderiv ℝ H z v ≠ 0 := (nonvanish hs h z).1

example (H : Plane → V) (hs : ContDiff ℝ ∞ H) (h : Realizes H) :
    ¬ ∀ (z : Plane) (r s : ℝ), ∑ i,
      (r * fderiv ℝ H z v i + s * fderiv ℝ (fun p => fderiv ℝ H p v) z v i)^3 = 0 :=
  obstruction H hs h

example (D E F : ℝ → V) (hd : ContDiff ℝ ∞ D) (he : ContDiff ℝ ∞ E)
    (hf : ContDiff ℝ ∞ F) :
    ¬ ∀ x y b : ℝ, (∑ i, (fderiv ℝ
      (fun z : Plane => D z.1 + z.2 • E z.1 + z.2^2 • F z.1) (x,y) (1,b) i)^3) = y :=
  quadratic D E F hd he hf

#print axioms Wave3.Width.General.nonvanish
#print axioms Wave3.Width.General.obstruction
#print axioms Wave3.Width.General.quadratic
