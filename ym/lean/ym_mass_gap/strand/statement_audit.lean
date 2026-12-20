import ym_mass_gap.strand

noncomputable section
set_option autoImplicit false
open MeasureTheory YMMassGap.Strand

example (d : ℕ → ℝ) (η : ℝ) (hn : 0 ≤ η) (left : d 0 = 0)
    (hd : ∀ i, 0 ≤ d i) (n : ℕ) (right : d (n+1) ≤ 2)
    (cmp : ∀ i, 1 ≤ i → i ≤ n → 3*d i ≤ d (i-1)+d (i+1)+12*η) :
    d 1 ≤ 2*(1/2:ℝ)^n + 24*η := forget d η hn left hd n right cmp

example {X Y Z : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {K : X → Y → ℝ} {H : Y → Z → ℝ} {p q : ℝ}
    (h : Cross K p) (k : Cross H q)
    (hi : ∀ x z, Integrable (fun y => K x y * H y z) μ) :
    Cross (fun x z => ∫ y, K x y * H y z ∂μ) (p*q) := compose h k hi

example {c : ℕ → ℝ} {v a b δ ε : ℝ} {r : ℕ}
    (convex : ∀ j, 2*c (j+1) ≤ c j + c (j+2))
    (pins : v ≤ 2*(c 0 - c r) + a + b)
    (past : a ≤ 2*(c 0 - c r) + 2*(δ*c 0))
    (future : b ≤ 2*(c 0 - c r) + 2*(δ*c 0))
    (slow : c 0 - c 1 ≤ ε*c 0) :
    v ≤ (6*r*ε+4*δ)*c 0 := band convex pins past future slow

example {s l u v a b : ℝ} (hs : 0 ≤ s-u ∧ s-u ≤ a) (hl : 0 ≤ l-v ∧ l-v ≤ b) :
    2*u-v-b ≤ 2*s-l ∧ 2*s-l ≤ 2*u-v+2*a := doubling hs hl

example {ι : Type*} [Fintype ι] {d : ℝ} (W : ι → ι → ℝ)
    (sym : ∀ i j, W i j = W j i) (ward : ∀ i, ∑ j, W i j = d) (v : ι → ℝ) :
    2 * (d * ∑ i, v i^2 - ∑ i, ∑ j, W i j * (v i * v j)) =
      ∑ i, ∑ j, W i j * (v i-v j)^2 := signed W sym ward v

example {b E A B Δ : ℝ} (hb : 1 ≤ b) (ha : 0 ≤ A) (hn : 0 ≤ B)
    (test : E ≤ 3*A/8+B/16)
    (comparison : b^2/(2*(4+6*b))*A + b^3/(4+6*b)^2*B ≤ Δ) :
    2*b/15*E ≤ Δ := YMMassGap.Strand.floor hb ha hn test comparison

example (N : ℕ) {b : ℝ} (hb : 0 < b) :
    (∑ n ∈ Finset.range N, b*((1/3:ℝ)^n/6)*(1-(6*b/(6*b+4+2*n))^(n+1))) ≤ 3/8 :=
  walk_sum N hb

example {b a c y : ℝ} {w : ℕ → ℝ} (hb : 0 < b)
    (hw : ∀ n, 0 ≤ w n) (ha : HasSum w a)
    (hc : HasSum (fun n : ℕ => ((n:ℝ)+1)*(n+2) * w n) c) (hca : c ≤ 27/2*a)
    (hy : HasSum (fun n : ℕ => (6*b/(6*b+4+2*n))^(n+1) * w n) y) :
    Real.exp (-(9/(2*b)))*a ≤ y := relative hb hw ha hc hca hy
