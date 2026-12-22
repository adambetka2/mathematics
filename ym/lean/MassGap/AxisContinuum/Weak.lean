module

public import MassGap.AxisContinuum.Bound

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open YMMassGap.ContinuumTarget

namespace YMMassGap.AxisContinuum

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {g : Gauge} {S : Sector H} {F : Fields g S} {T : Stress F} {P : Profiles}
  {A a : End F} {N : ℕ} {U : Descent.Channel (H →L[ℝ] H) N} {s B M : ℝ} {x : H}

omit [CompleteSpace H] in

theorem weak_unique {v : ℕ → H} {D : Set H} {c : ℂ} (hd : Dense D)
    (hb : ∃ C : ℝ, ∀ᶠ j in atTop, ‖v j‖ ≤ C)
    (hw : ∀ y ∈ D, Tendsto (fun j => inner ℂ y (v j)) atTop (𝓝 0))
    (hl : Tendsto (fun j => inner ℂ x (v j)) atTop (𝓝 c)) : c = 0 := by
  obtain ⟨C,hC⟩ := hb
  let A := {y : H | ‖c‖ ≤ ‖x - y‖ * C}
  have closed : IsClosed A := isClosed_le continuous_const (by fun_prop)
  have incl : D ⊆ A := by
    intro y hy
    have h := (hl.sub (hw y hy)).norm
    rw [sub_zero] at h
    apply le_of_tendsto h
    filter_upwards [hC] with j hj
    rw [← inner_sub_left]
    exact (norm_inner_le_norm (x-y) (v j)).trans
      (mul_le_mul_of_nonneg_left hj (norm_nonneg _))
  have hz : ‖c‖ ≤ ‖x-x‖ * C := closure_minimal incl closed (hd x)
  simpa using hz

theorem Product.vacuum_weak (h : Product F A a) (m : Match T P U s)
    (test : U.BandTest B M) (y : H) (hy : y ∈ F.D) :
    Tendsto (fun j => inner ℂ y (A (current T P j F.vacuum) : H)) atTop (𝓝 0) := by
  obtain ⟨L,_,_,adj⟩ := h.adjoint
  let w : F.D := ⟨y,hy⟩
  have ht := (tendsto_const_nhds (x := (L w : H))).inner (𝕜 := ℂ) (m.vacuum_zero test)
  rw [inner_zero_right] at ht
  exact ht.congr fun j => (adj w (current T P j F.vacuum)).symm

theorem Match.left_zero (m : Match T P U s) (test : U.BandTest B M)
    (hx : Axis.Low U x) (w : F.D) :
    Tendsto (fun j => inner ℂ x (current T P j w : H)) atTop (𝓝 0) := by
  have he : Continuous (fun q : H →L[ℝ] H => s • q x) := by fun_prop
  have hz : Tendsto (fun j => s • U.charge j x) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (he.tendsto 0).comp test.charge_zero
  have ht := hz.inner (𝕜 := ℂ) (tendsto_const_nhds (x := (w : H)))
  rw [inner_zero_left] at ht
  exact ht.congr fun j => (m.charge j x hx w).symm

theorem Product.derivative_zero (h : Product F A a) (m : Match T P U s)
    (test : U.BandTest B M) (vol : Volume T P) (hx : Axis.Low U x) :
    inner ℂ x (a F.vacuum : H) = 0 := by
  let v (j : ℕ) := (A (current T P j F.vacuum) : H)
  let d := inner ℂ x (a F.vacuum : H)
  have hl : Tendsto (fun j => inner ℂ x (v j)) atTop (𝓝 (Complex.I * d)) := by
    have he := (m.left_zero test hx (A F.vacuum)).add
      (tendsto_const_nhds (x := Complex.I * d))
    rw [zero_add] at he
    refine he.congr' ?_
    filter_upwards [h.ward T P] with j hj
    have eq : Complex.I * (inner ℂ x (current T P j (A F.vacuum) : H) -
        inner ℂ x (v j)) = d := by
      rw [← inner_sub_right, ← inner_smul_right]
      exact congrArg (fun L : End F => inner ℂ x (L F.vacuum : H)) hj
    rw [← eq, ← mul_assoc,Complex.I_mul_I]
    ring
  exact (mul_eq_zero.mp (weak_unique F.dense (h.uniform m test vol)
    (h.vacuum_weak m test) hl)).resolve_left Complex.I_ne_zero

end YMMassGap.AxisContinuum
