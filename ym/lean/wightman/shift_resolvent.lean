import ShiftMean

/-! Local prediction losses and pointwise approximation on the realized hierarchy.
The local analytic estimates are hypotheses of this file. -/
noncomputable section
set_option autoImplicit false
open YangMills YangMills.Wilson YangMills.Reconstruction Filter Real
open scoped Topology InnerProductSpace

namespace YMMassGap.Shift.OpenAI.TubeWave.Collar

/-- F is the current prediction, G the next prediction and Z a divergence
orthogonal to the outer pins. The gain includes the localization cost. -/
theorem gain {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F G Z : E) (proj : ⟪F,G⟫_ℝ = ‖G‖^2) (ortho : ⟪G,Z⟫_ℝ = 0)
    {q : ℝ} (test : (1-q)*‖F‖^2 ≤ 2*⟪F,Z⟫_ℝ - ‖Z‖^2) :
    ‖G‖^2 ≤ q*‖F‖^2 := by
  have p := sq_nonneg ‖F-G-Z‖
  rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_left, proj, ortho] at p
  linarith

/-- Resolvent score s, energy e and penalty m. The test uses half the
localized divergence when the cutoff loss is at most m times the norm. -/
theorem localization {s w e m x q a : ℝ}
    (ims : w ≤ s + m*x) (energy : m*x ≤ s) (norm : e ≤ w)
    (score : 2*(1-q)*a ≤ s) :
    (1-q)*a ≤ 2*(s/2)-e/4 := by
  linarith

/-- The signed square gives a lower bound for mean orbit disagreement. -/
theorem signed_square (a b : ℝ) :
    (a-b)^2 ≤ 2*abs (a * abs a - b * abs b) := by
  rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb]
    rcases le_total a b with h|h
    · nlinarith [neg_le_abs (a*a-b*b),mul_nonneg ha (sub_nonneg.mpr h)]
    · nlinarith [le_abs_self (a*a-b*b),mul_nonneg hb (sub_nonneg.mpr h)]
  · rw [abs_of_nonneg ha, abs_of_nonpos hb]
    nlinarith [le_abs_self (a*a-b*(-b)),sq_nonneg (a+b)]
  · rw [abs_of_nonpos ha, abs_of_nonneg hb]
    nlinarith [neg_le_abs (a*(-a)-b*b),sq_nonneg (a+b)]
  · rw [abs_of_nonpos ha, abs_of_nonpos hb]
    rcases le_total a b with h|h
    · nlinarith [neg_le_abs (a*(-a)-b*(-b)),mul_nonpos_of_nonpos_of_nonneg hb (sub_nonneg.mpr h)]
    · nlinarith [le_abs_self (a*(-a)-b*(-b)),mul_nonpos_of_nonpos_of_nonneg ha (sub_nonneg.mpr h)]

/-- t is the square root of the normalized resolvent score.
The two terms are integrated pin error and scaled perimeter. -/
theorem coarea {t C err per drift : ℝ} (hc : 1 ≤ C) (ht : 0 ≤ t)
    (low : (1-t^2)^2 ≤ drift) (iso : drift ≤ C*(err+per))
    (he : err ≤ 2*t) (hp : per ≤ 2*t) : 1/(64*C^2) ≤ t^2 := by
  have pos : 0 < C := by linarith
  have l : 1 ≤ 8*C*t := by
    by_contra! h
    have ts : t < 1/8 := by nlinarith
    have a : (1-t^2)^2 ≤ 4*C*t :=
      low.trans (iso.trans (by nlinarith [mul_le_mul_of_nonneg_left (add_le_add he hp) pos.le]))
    nlinarith [sq_nonneg (t^2)]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (8*C*t-1)]

/-- The integrated event inequality suffices at each step. No derivative
bound on the conditional density and no inverse eigenvalue occur here. -/
theorem prediction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F G Z : E) (proj : ⟪F,G⟫_ℝ = ‖G‖^2) (ortho : ⟪G,Z⟫_ℝ = 0)
    {t C err per drift s w m x : ℝ} (hc : 1 ≤ C) (ht : 0 ≤ t)
    (low : (1-t^2)^2 ≤ drift) (iso : drift ≤ C*(err+per))
    (he : err ≤ 2*t) (hp : per ≤ 2*t)
    (pair : ⟪F,Z⟫_ℝ = s/2) (normalize : s = t^2 * ‖F‖^2)
    (ims : w ≤ s + m*x) (energy : m*x ≤ s) (norm : 4*‖Z‖^2 ≤ w) :
    ‖G‖^2 ≤ (1-1/(128*C^2))*‖F‖^2 := by
  apply gain F G Z proj ortho
  have b := mul_le_mul_of_nonneg_right (coarea hc ht low iso he hp) (sq_nonneg ‖F‖)
  have e : 2*(1-(1-1/(128*C^2))) = 1/(64*C^2) := by
    have cp : 0 < C := by linarith
    field_simp
    ring
  rw [pair]
  have z := localization (q := 1-1/(128*C^2)) (a := ‖F‖^2)
    ims energy norm (by rw [e,normalize]; exact b)
  linarith

def Chain (γ B c : ℝ) (n : ℕ) :=
  ∃ X : ℕ → ℝ, X 0 ≤ B ∧ c^2 ≤ B * X n ∧
    ∀ j < n, exp (2*γ) * X (j+1) ≤ X j

theorem bound {γ B c : ℝ} {n : ℕ} (p : 0 ≤ B) (h : Chain γ B c n) :
    exp (γ*n) * c ≤ B := by
  obtain ⟨X,start,last,step⟩ := h
  have it (k : ℕ) (hk : k ≤ n) : exp (2*γ*k) * X k ≤ B := by
    induction k with
    | zero => simpa using start
    | succ k ih =>
      rw [Nat.cast_succ,mul_add,mul_one,exp_add,mul_assoc]
      exact (mul_le_mul_of_nonneg_left (step k hk) (exp_pos _).le).trans (ih (by omega))
  have a : (exp (γ*n)*c)^2 ≤ B^2 := by
    rw [mul_pow,sq (exp _),← exp_add,show γ*n+γ*n = 2*γ*n by ring]
    refine (mul_le_mul_of_nonneg_left last (exp_pos _).le).trans ?_
    rw [mul_left_comm,sq]
    exact mul_le_mul_of_nonneg_left (it n le_rfl) p
  nlinarith

/-- A different finite bound for every approximant is sufficient. -/
def Approx (γ : ℝ) (u : ℕ → ℝ) :=
  ∃ f : ℕ → ℕ → ℝ, (∀ n, Tendsto (fun k => f k n) atTop (𝓝 (u n))) ∧
    ∀ k, (Monotone (fun n : ℕ => exp (γ*(n+1 : ℕ))*f k (n+1)-exp (γ*n)*f k n)) ∧
      ∃ B, 0 ≤ B ∧ ∀ n, Chain γ B (f k n) n

theorem dips {γ : ℝ} {u : ℕ → ℝ} (h : Approx γ u) : Wave.Dips γ u := by
  obtain ⟨f,lim,cert⟩ := h
  refine ⟨u 0, (Eventually.of_forall ?_).frequently⟩
  intro n
  apply le_of_tendsto_of_tendsto ((lim n).const_mul (exp (γ*n))) (lim 0)
  apply Eventually.of_forall
  intro k
  obtain ⟨m,B,p,chain⟩ := cert k
  let v (i : ℕ) := exp (γ*i)*f k i
  have b : ∃ᶠ i in atTop, v i ≤ B :=
    (Eventually.of_forall (fun i => bound p (chain i))).frequently
  have a : Antitone v := antitone_nat_of_succ_le (Wave.sparse_anti m b)
  simpa [v] using a (Nat.zero_le n)

theorem edge {g : GaugeGroup} {B : Maxwell.Reference g} {run : Construction g}
    (r : run.Realizes B) {p : ℕ → ℕ} (h : StrictMono p)
    {γ : ℝ} (pos : 0 < γ)
    (test : ∀ (recn : (run.refine p h).hierarchy.Reconstructed)
      (U : Block (run.refine p h).hierarchy),
      Approx γ (fun n => Block.raw recn U none n)) :
    Edge (run.refine p h).hierarchy γ :=
  realized_average r h pos (fun recn U => dips (test recn U))

end YMMassGap.Shift.OpenAI.TubeWave.Collar

#print axioms YMMassGap.Shift.OpenAI.TubeWave.Collar.gain
#print axioms YMMassGap.Shift.OpenAI.TubeWave.Collar.localization
#print axioms YMMassGap.Shift.OpenAI.TubeWave.Collar.edge
#print axioms YMMassGap.Shift.OpenAI.TubeWave.Collar.signed_square
#print axioms YMMassGap.Shift.OpenAI.TubeWave.Collar.coarea
#print axioms YMMassGap.Shift.OpenAI.TubeWave.Collar.prediction
