import Gromov.Quantum.Softening

noncomputable section
set_option autoImplicit false
open Gromov.Quantum.Softening Finset

example {N k : ℕ} {ι : Type*} [Fintype ι] (hits : Fin N → ι → ℕ)
    (visible : ∀ i, ∃ e f, e ≠ f ∧ 0 < hits i e ∧ 0 < hits i f)
    (parity : ∀ i e, Even (hits i e))
    (available : (∑ i, ∑ e, hits i e) ≤ 2*(k+2)) :
    2*N-2 ≤ k := crossing hits visible parity available

example {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (N : ℕ) (hN : 6 ≤ N) (m : ℕ → ℝ) (F : ℕ → ℝ → ℝ)
    (h : ∀ i, 2 ≤ m i) (root : ∀ i, F i (m i) = 0)
    (slope : ∀ i, |m i - m (i+1)|/4 ≤ |F (i+1) (m i) - F (i+1) (m (i+1))|)
    (A B : ℕ → ℕ → ℝ) (C : ℕ → ℝ)
    (same : ∀ i k, k < 2*(N+2*i)-2 → A i k = B i k)
    (hC : ∀ k, 0 ≤ C k) (hs : ∀ s : Finset ℕ, ∑ k ∈ s, C k ≤ 1/4)
    (ha : ∀ i k, |A i k| ≤ C k * q^k) (hb : ∀ i k, |B i k| ≤ C k * q^k)
    (hA : ∀ i, HasSum (A i) (1-m i/3-F i (m i)))
    (hB : ∀ i, HasSum (B i) (1-m i/3-F (i+1) (m i))) (n : ℕ) :
    ∑ i ∈ range n, max (Real.log (m i) - Real.log (m (i+1))) 0 ≤ q^(2*N-2)/(1-q^4) :=
  from_coefficients hq hq' N hN m F h root slope A B C same hC hs ha hb hA hB n

example (m r : ℕ → ℝ) (init : r 0 ≤ m 0)
    (pos : ∀ i, 0 < r i) (dec : ∀ i, r (i+1) ≤ r i)
    (steps : ∀ i, m i-m (i+1) ≤ r i-r (i+1)) (n : ℕ) :
    r n ≤ m n ∧ ∑ i ∈ range n, max (Real.log (m i) - Real.log (m (i+1))) 0 ≤
      Real.log (r 0) - Real.log (r n) :=
  reserve m r init pos dec steps n

example {c C D r N : ℝ} (m : ℕ → ℝ)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hr : 0 ≤ r) (hr' : r < 1) (hN : 2 < N)
    (floorBound : ∀ i, 2 ≤ m i)
    (err : ∀ i : ℕ, |m i - c| ≤ C/(N+2*i)^2 + D*r^i) (n : ℕ) :
    ∑ i ∈ range n, max (Real.log (m i) - Real.log (m (i+1))) 0 ≤
      C/(2*(N-2)) + D/(1-r) := grid_total m hC hD hr hr' hN floorBound err n

example {L m A w C Z u v : ℝ} (hL : 0 < L) (hm : 0 < m)
    (hw : 0 ≤ w) (hc : 0 ≤ C) (hz : 1 ≤ Z)
    (hu : -w ≤ u) (hv : v ≤ C/L^2)
    (active : Z*((A-m)/L) = u-v) :
    max (1-A/m) 0 / L ≤ (w+C/L^2)/m :=
  scaled_rate_bound hL hm hw hc hz hu hv active
