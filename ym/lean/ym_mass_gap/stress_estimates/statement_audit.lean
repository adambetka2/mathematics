import ym_mass_gap.stress_estimates

open YMMassGap
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

-- Each microscopic step can have its own weights and modes.
example {ι : Type*} (I : Finset ι) (H : ℕ) (Q U : ℕ → K) (η : K)
    (r t s z w S c : ℕ → ι → K)
    (data : ∀ j < H, ∀ i ∈ I, 0 ≤ c j i ∧ 0 ≤ w j i ∧ w j i ≤ 1 ∧ 0 ≤ t j i ∧
      t j i ≤ s j i ∧ s j i ≤ z j i ∧ z j i ≤ 1 ∧ 0 < S j i ∧
      S j i*(1-r j i^2) = 1-t j i^2)
    (response : ∀ j < H, Q j ≤ ∑ i ∈ I,
      c j i * (((1-z j i) + t j i*w j i*(1-z j i))^2 / S j i))
    (before : ∀ j < H, U j = ∑ i ∈ I, c j i * (1+(r j i*s j i)^2))
    (after : ∀ j < H, U (j+1) = ∑ i ∈ I, c j i * (r j i^2+s j i^2))
    (lower : η * U 0 ≤ ∑ j ∈ Finset.range H, Q j) :
    U H ≤ (1-η)*U 0 := by
  refine FilteredOdd.fractional Q U H η ?_ lower
  intro j hj
  exact FilteredOdd.finite_modes I (r j) (t j) (s j) (z j) (w j) (S j) (c j)
    (data j hj) (response j hj) (before j hj) (after j hj)

example {ι : Type*} (I : Finset ι) (p x a : ι → K) (mass : ∑ i ∈ I, p i = 1) :
    let m := ∑ i ∈ I, p i * x i
    m^2 - ∑ i ∈ I, p i * a i =
      (∑ i ∈ I, p i * (x i ^ 2 - a i)) - ∑ i ∈ I, p i * (x i - m)^2 :=
  StressDilation.finite_mix I p x a mass

example {δ N moved projected loss tail : K}
    (hd : δ ≤ 1) (hs : 0 ≤ loss) (hp : N - loss ≤ moved)
    (hc : (1-δ)*(moved-tail) ≤ projected) (ht : 0 ≤ tail) (h0 : 0 ≤ δ) :
    N - projected ≤ δ*N + loss + tail :=
  BridgeShortening.far hd hs hp hc ht h0

-- The retained estimate still depends on the exceptional gradient weight.
example {ι : Type*} (s : Finset ι) (w A B D H I e : ι → K) {κ η : K}
    (hk : 0 ≤ κ) (hη : 0 ≤ η)
    (data : ∀ i ∈ s, 0 ≤ w i ∧ 0 ≤ A i ∧ 0 ≤ B i ∧ 0 ≤ I i ∧
      B i = A i + D i + H i ∧ (A i + e i)^2 ≤ κ*A i*I i ∧ -(η/4)*B i ≤ e i)
    (budget : ∑ i ∈ s, w i * H i ≤ η/2 * ∑ i ∈ s, w i * B i) :
    max 0 ((1-η)*(∑ i ∈ s, w i * B i) - ∑ i ∈ s, w i * D i)
      ≤ κ * ∑ i ∈ s, w i * I i :=
  StressCapped.averaged s w A B D H I e hk hη data budget

example {ι : Type*} (s : Finset ι) (e : ι → K) (p : ℕ)
    {t r C : K} (hr : 0 < r) (ht : 0 ≤ t) (he : ∀ i ∈ s, 0 ≤ e i)
    (moment : ∑ i ∈ s, 1 / (e i+r)^p ≤ C) :
    ((s.filter (fun i => e i ≤ t)).card : K) ≤ C * (t+r)^p :=
  StressCapped.count_small s e p hr ht he moment
