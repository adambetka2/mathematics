import Gromov.Physics.Projected

set_option autoImplicit false
noncomputable section
open Gromov.Physics.Projected Module

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] {k : ℕ}

example (A : ℕ → X →L[ℝ] Y) (L : ℝ → X →L[ℝ] Y) (B : Z →L[ℝ] Y) (C : ℝ)
    (hc : 0 < C) (h0 : ∀ y, ∃ x z, A 0 x + B z = y)
    (ht : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ n : ℕ, n ≤ k → ∀ x : X,
      ‖L r x - ∑ j ∈ Finset.range (n+1), r^j • A j x‖ ≤ C * r^(n+1) * ‖x‖)
    (hk : ∀ y : Y, ∃ u : Fin (k+1) → X, ∀ i : Fin (k+1),
      (∑ j : Fin (k+1), if j ≤ i then A (i.val-j.val) (u j) else 0) =
        if i = Fin.last k then y else 0)
    (m : Fin (k+1)) (y : Y) :
    (∃ D > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ r : ℝ, 0 < r → r ≤ δ →
      ∃ x, L r x = y ∧ r^m.val * ‖x‖ ≤ D) ↔
    (∃ u : Fin (k+1) → X, ∀ i : Fin (k+1),
      (∑ j : Fin (k+1), if j ≤ i then A (i.val-j.val) (u j) else 0) =
        if i = m then y else 0) := by
  have he : obstacles A (Fin.last k) = ⊥ := by
    refine eq_bot_iff.mpr fun ℓ hℓ => ?_
    change ℓ = 0
    apply LinearMap.ext
    intro w
    obtain ⟨u, hu⟩ := hk w
    have hh : w ∈ (obstacles A (Fin.last k)).dualCoannihilator := by
      refine (neutral_iff _ _ _).mpr ⟨u, ?_⟩
      funext i
      rw [slot_apply]
      exact hu i
    exact (Submodule.mem_dualCoannihilator w).mp hh ℓ hℓ
  refine (order_iff_jet (k := k) (B := B) (L := L) ht hc h0 he m y).trans ?_
  simp only [funext_iff, slot_apply, block_apply]

example (A : ℕ → X →L[ℝ] Y) (L : ℝ → X →L[ℝ] Y) (B : Z →L[ℝ] Y)
    (C : ℝ) (hc : 0 < C) (h0 : Completes (A 0) B) (ht : Expansion k L A C)
    (m : Fin (k+1)) (y : Y)
    (hbad : ¬∃ u, block k A u = slot m y) :
    ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ r : ℝ, 0 < r → r ≤ δ →
      ∀ x, L r x = y → c ≤ r^(m.val+1) * ‖x‖ :=
  ht.lower hc (h0.block k).closed m (fun hn => hbad ((neutral_iff A m y).mp hn))

example : ¬ HasOrder Example.L 0 (1,0) ∧ HasOrder Example.L 1 (1,0) ∧
    NeedsOrder Example.L 1 (1,0) ∧ NeedsOrder Example.L 2 (0,1) :=
  Example.rotation_counterexample.2

example : finrank ℝ (Vacuum.rows 0).ker = 4 ∧
    finrank ℝ ((Vacuum.rows 0).ker.map Vacuum.observe) = 2 :=
  ⟨Vacuum.kernel_dim, Vacuum.projected_dim⟩

example (L : X →L[ℝ] Y) (B : Z →L[ℝ] Y)
    (G : Y →L[ℝ] X) (Q : Y →L[ℝ] Z) (K : Z →L[ℝ] X)
    (hr : ∀ f, ∃ z, f - L (G f) = B z)
    (he : ‖(Q.comp L).comp K - ContinuousLinearMap.id ℝ Z‖ +
      ‖Q.comp L‖ * ‖G‖ * ‖L.comp K‖ ≤ 1/2) :
    ∃ R : Y →L[ℝ] X, ∀ f, L (R f) = f ∧
      ‖R f‖ ≤ ‖G‖ * ‖f‖ + (‖K‖ + ‖G‖ * ‖L.comp K‖) *
        (2 * (‖Q f‖ + ‖Q.comp L‖ * (‖G‖ * ‖f‖))) ∧
      (∀ x, L x = f → ‖f‖ + ‖Q f‖ ≤ (‖L‖ + ‖Q.comp L‖) * ‖x‖) := by
  obtain ⟨R,hi,hb⟩ := probe_repair L B G Q K hr he
  refine ⟨R,fun f => ⟨hi f,hb f,?_⟩⟩
  rintro x rfl
  exact measured_lower L Q x

example (L : X →L[ℝ] Y) (R : Y →L[ℝ] X) (N : X → Y) (f : Y)
    {A s d e D : ℝ} (hA : 1 ≤ A) (hs : 0 ≤ s) (hD : 1 ≤ D)
    (hd : 0 < d) (hd' : d ≤ 2) (he : 0 < e)
    (hR : ∀ y, L (R y) = y) (hn : N 0 = 0)
    (hq : ∀ x y, s * ‖x‖ ≤ 1 → s * ‖y‖ ≤ 1 →
      ‖N x - N y‖ ≤ A * s * (‖x‖ + ‖y‖) * ‖x - y‖)
    (hb : d * ‖R‖ ≤ D) (hc : e * ‖R f‖ ≤ D * ‖f‖)
    (hf : 8 * A * s * D^2 * ‖f‖ ≤ d * e) :
    (∃ x, L x + N x = f ∧ e * ‖x‖ ≤ 2 * D * ‖f‖ ∧ s * ‖x‖ ≤ 1) ∧
    (∀ x, L x + N x = f → ‖R f‖ ≤ (‖R.comp L‖ + 1) * ‖x‖) := by
  obtain ⟨⟨x,hx,hb',hs',_⟩,hl⟩ := mixed_scales L R (ContinuousLinearMap.id ℝ Y) N f
    hA hs hD hd hd' he hR ⟨hn,hq⟩ hb hc hf
  exact ⟨⟨x,hx,hb',hs'⟩,hl⟩

open Gromov.Physics.Projected.Weight in
example {n m : ℕ} (a : Fin n → Fin m → ℝ) (b p q : ℕ) :
    (∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ s : ℝ, 0 < s → s ≤ δ → ∀ t : ℝ, |t| ≤ 1 →
        |∑ i, (∑ j, a i j * t^j.val) * s^i.val| ≤ C * s^b * (|t|^p+s^q)) ↔
    (∀ i j, a i j ≠ 0 → b ≤ i.val ∧ p*b+p*q ≤ p*i.val+q*j.val) :=
  uniform_iff

open Gromov.Physics.Projected.MomentTable Gromov.Physics.Projected.Measurements

example (d : Fin 9) :
    ∃ S : Submodule ℝ (Fin 4 → Fin 35 → ℝ),
      (∀ f, f ∈ S ↔ ∀ i : Fin 10, ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ s : ℝ, 0 < s → s ≤ δ → ∀ t : ℝ, |t| ≤ 1 →
        |∑ l : Fin 82, if (addr l).mode = i then
          raw f l * t^(addr l).parameter.val * s^(addr l).radius.val else 0| ≤
          C*s^(8-d.val)*(|t|^power i + s^2)) ∧
      finrank ℝ ((Fin 4 → Fin 35 → ℝ) ⧸ S) = ![26,24,16,15,10,8,2,2,0] d := by
  obtain ⟨S,hS,hc⟩ := Profile.uniform_profile d
  refine ⟨S, fun f => ?_, hc⟩
  rw [hS]
  unfold Bounded Weight.Uniform
  simp_rw [evaluation]

example (f : Source) :
    Bounded addr (raw f) 6 ↔ f 2 0 = 0 ∧ f 3 0 = 0 := Observable.two_momenta f

example (f : Source) :
    Bounded addr (raw f) 4 ↔ f 0 0 = 0 ∧ f 0 1 = 0 ∧ f 0 2 = 0 ∧ f 0 3 = 0 ∧
      f 1 0 = 0 ∧ f 2 0 = 0 ∧ f 3 0 = 0 ∧ -f 1 2 + f 2 1 = 0 ∧
      -f 1 3 + f 3 1 = 0 ∧ -f 2 3 + f 3 2 = 0 := Observable.ten_moments f

example (w : Fin 10 → ℝ) (t : ℝ) :
    (7*t^2+6)⁻¹ • Channels.numerator t (Channels.cubic t w) = Channels.weights t * w ∧
    Channels.decoder (Channels.quartic t w) = w :=
  ⟨Channels.cubic_recovery t w,Channels.quartic_recovery t w⟩

open Gromov.Physics.Einstein.SharpCost
open Gromov.Physics.Projected.Bridge

section Conditional
variable (L : ℝ → ℝ → X →L[ℝ] Y) (E : ℝ → ℝ → Y →L[ℝ] State)
  (μ : Y →ₗ[ℝ] (Fin 4 → Fin 35 → ℝ)) (ε C : ℝ)
  (he : 0 < ε) (hc : 1 ≤ C)
  (h : ∀ s : ℝ, 0 < s → s ≤ ε → ∀ t : ℝ, |t| ≤ 1 →
    ∃ (L₀ : X →L[ℝ] Y) (S : Y →L[ℝ] X) (B : State →L[ℝ] Y)
      (M : Y →L[ℝ] State) (U V : State →L[ℝ] X),
      Transfer.Tests (L t (s^2)) L₀ S B M (E t (s^2)) U V (Channels.weights t) (s^2) C)
  (hm : ∀ s : ℝ, 0 < s → s ≤ ε → ∀ t : ℝ, |t| ≤ 1 → ∀ f i,
    s^2 * E t (s^2) f i = Dipole.polynomial (raw (μ f)) i s t)

include he hc h hm

example (hu : Function.Surjective μ) (d : Fin 9) :
    ∃ S : Submodule ℝ Y, (∀ f, f ∈ S ↔
      ∃ D : ℝ, 0 < D ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ s : ℝ, 0 < s → s ≤ δ → ∀ t : ℝ, |t| ≤ 1 →
          ∃ x, L t (s^2) x = f ∧ s^d.val * ‖x‖ ≤ D) ∧
      finrank ℝ (Y ⧸ S) = ![26,24,16,15,10,8,2,2,0] d :=
  HasTests.ranks (L := L) (E := E) (μ := μ) h hc he hm hu d

example (f : Y) (hf : Observable.Eight (μ f)) (hy : μ f 0 2 = -1) :
    (∀ t : ℝ, |t| ≤ 1 → ∃ D : ℝ, 0 < D ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ s : ℝ, 0 < s → s ≤ δ → ∃ x, L t (s^2) x = f ∧ s^4 * ‖x‖ ≤ D) ∧
    (∃ D : ℝ, 0 < D ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ s : ℝ, 0 < s → s ≤ δ → ∀ t : ℝ, |t| ≤ 1 →
        ∃ x, L t (s^2) x = f ∧ s^5 * ‖x‖ ≤ D) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 < s → s ≤ δ → ∀ x, L s (s^2) x = f →
      1/12 ≤ 2*C * (s^5 * ‖x‖)) :=
  HasTests.dipole (L := L) (E := E) (μ := μ) h hc he hm f hf hy
end Conditional
