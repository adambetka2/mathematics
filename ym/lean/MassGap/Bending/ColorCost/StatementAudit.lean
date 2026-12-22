import MassGap.Bending.ColorCost

open scoped RealInnerProductSpace
open YMMassGap.Bending.ColorCost
set_option autoImplicit false

example (q x g : ℝ) (hq : 0 < q) (hx : q ≤ x)
    (test : ∀ r : ℝ, 0 < r → r ≤ 1/2 → ∃ z : ℝ,
      z ≤ 24*r*Real.sqrt (q*x) ∧ 2*r^2*(q-z) ≤ 16*g) :
    q^2/36864 ≤ g*x := uncertainty hq hx test

example (beta t g w : ℝ) (hb : 1 ≤ beta) (hg : 0 ≤ g)
    (mixed : 1/36864 ≤ g * (t + (1+beta))) (sq : t^2 ≤ w) :
    beta/221184 ≤ w + beta^2/2*g := rigidity hb hg mixed sq

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a m n k : H) (f c : ℝ)
    (p : 2 * ⟪a,m-k⟫ = -f + 2 * ‖n‖^2 + 2 * c) :
    ‖a - (2:ℝ) • m‖^2 = ‖a‖^2 + 2*f + 4*(‖m‖^2-‖n‖^2)
      - 4*⟪a,k⟫ - 4*c := signed_identity a m n k f c p

example (p r c k d K I mass : ℝ) (hc : 0 < c) (hk : 0 < k) (hK : 0 ≤ K)
    (cost : c*I ≤ p) (response : -(1-d^2/(c*k^2))*p ≤ r)
    (id : p+r = K) (cs : mass^2 ≤ K*I) : d*mass ≤ k*K :=
  integrated hc hk hK cost response id cs

example (x d : ℝ) (h : 0 ≤ x) (hd : 0 < d) :
    x-d ≤ x^2 / Real.sqrt (x^2+d^2) := singular h hd

example (D m E z s d : ℝ) (hm : 0 < m) (hd : 0 < d) (hs : 0 ≤ s)
    (hz : z ≤ 1) (upper : m ≤ d*D) (cost : s*(2/3)*(1-z)*D ≤ E) :
    s*(2/3)*(1-z)/d ≤ E/m := normalized hm hd hs hz upper cost
