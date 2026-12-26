module

public import MinimumWidth.Powers.RegularFlow
public import MinimumWidth.Powers.CrossMoments

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Width.Powers

open PowerSeries Wave3.Width.CK

variable {p : ℕ}

namespace Evolution

variable {m : Seed p} {v : Id p → Sheet}

lemma dw_first (v : Id p → Sheet) (j : ℕ) :
    dw (first v) j = Ds (w (first v) j) := by
  unfold dw w
  split
  · rfl
  exact (map_zero Ds).symm

lemma shear_constant (m : Seed p) (y : Data p) : Ds (shear m y) = 0 := by
  simp [shear, Derivation.leibniz]

def motion (hp : 3 ≤ p) (hv : Same (init m) v)
    (hd : ∀ i, Dx (v i) = velocity m (first v) i) : Motion m where
  a := a (first v)
  b := b (first v)
  x := x m (first v)
  μ := shear m (first v)
  α := adjust m (first v)
  w := w (first v)
  startA := start_a m (same_first hv)
  startB := start_b m (same_first hv)
  shear := shear_constant _ _
  flowA i := by
    rw [drag_eq]
    change Dx (v (none,i)) - _ = _
    rw [hd, velocity]
    exact add_sub_cancel_right _ _
  flowB i := by
    rw [drag_eq]
    change Dx (v (some false,i)) - _ = _
    rw [hd, velocity]
    exact add_sub_cancel_right _ _
  lower := low m (same_first hv)
  top := top m hp _
  force := by
    have hh := reserved m hp (same_first hv)
    rw [dw_first] at hh
    exact hh
  startW j k h _ := by
    rw [cross, map_pair, start_a m (same_first hv), start_b m (same_first hv)]
    have he : initial ∘ (Ds ∘ b (first v)) = derivative ∘ m.b :=
      start_db m (same_first hv)
    rw [he, w, dite_eq_left (by omega)]
    have hh := hv (some true,⟨j,by omega⟩)
    simp only [init, show p-1-j=k by omega] at hh
    exact hh
  flowW j k h _ := by
    rw [drag_eq]
    have hh : Dx (w (first v) j) = velocity m (first v) (some true,⟨j,by omega⟩) := by
      rw [w, dite_eq_left (by omega)]
      exact hd _
    rw [hh]
    simp only [velocity, show p-1-j=k by omega, dw_first, add_sub_cancel_right]
    rfl

end Evolution

open Evolution in
theorem solve_motion (hp : 3 ≤ p) (m : Seed p) :
    ∃ (s : Motion m) (ε : ℝ), 0 < ε ∧
      (∀ i, Converges (s.a i + s.μ * s.b i) ε) ∧ ∀ i, Converges (s.b i) ε := by
    obtain ⟨v,hv,hd⟩ := formal_solution (F := velocity m) (rvelocity m)
    obtain ⟨ε,hε,he⟩ := converge_family (rvelocity m) hv hd
      (G := observation m) (robservation m)
    exact ⟨motion hp hv hd, ε, hε, fun i => he (false,i), fun i => he (true,i)⟩

lemma binary {R : Type} [CommRing R] (a b : Vec p R) (t : R)
    (h : ∀ j k : ℕ, j+k=p → moment a b j k = if j=p then t else 0) (u v : R) :
    ∑ i, (u * a i + v * b i)^p = t * u ^ p := by
  simp only [add_pow]
  rw [Finset.sum_comm]
  have he (j : ℕ) (hj : j ∈ Finset.range (p+1)) :
      ∑ i, (u * a i)^j * (v * b i)^(p-j) * (p.choose j : R) =
        (u^j * v^(p-j) * (p.choose j : R)) * (if j=p then t else 0) := by
    have hle : j ≤ p := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [← h j (p-j) (Nat.add_sub_of_le hle), moment, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow, mul_pow]
    ring
  rw [Finset.sum_congr rfl he]
  simp [mul_ite, mul_comm]

lemma Motion.identity {m : Seed p} (s : Motion m) (hp : 3 ≤ p) (u v : Sheet) :
    ∑ i, (u * (s.a i + s.μ * s.b i) + v * s.b i)^p = real m.scale * z * u ^ p := by
  rw [← binary _ _ _ (s.powers hp) u (v + u*s.μ)]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ring

structure StripData (p : ℕ) where
  A : Vec p Sheet
  B : Vec p Sheet
  ε : ℝ
  pos : 0 < ε
  scale : ℝ
  live : 0 < scale
  boundedA : ∀ i, Converges (A i) ε
  boundedB : ∀ i, Converges (B i) ε
  equation : ∀ i, Dx (B i) = push p (A i) (Ds (A i))
  identity : ∀ u v : Sheet, ∑ i, (u * A i + v * B i)^p = real scale * z * u ^ p

theorem strip_data (hp : 3 ≤ p) (ho : Odd p) : Nonempty (StripData p) := by
  obtain ⟨n⟩ := nodes hp ho
  obtain ⟨m⟩ := construct_seed hp n
  obtain ⟨s,ε,hε,ha,hb⟩ := solve_motion hp m
  exact ⟨⟨_, _, ε,hε,m.scale,m.pos,ha,hb,s.dx_b,s.identity hp⟩⟩

end Wave3.Width.Powers
end
