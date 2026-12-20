module
public import wave3.center_symmetry.compact
public import wave3.center_symmetry.quaternion
@[expose] public section
noncomputable section
namespace Wave3.Center
open YMMassGap MeasureTheory Filter Topology
variable {N R : ℕ} {S : Spec N} {μ : Law}

lemma mean_le {f : Obs} {M : ℝ} (h : ∀ U, |f U| ≤ M) :
    |mean μ f| ≤ M := by
  simpa [mean] using norm_integral_le_of_norm_le_const
    (μ := (μ : Measure ConfigZ4)) (f := f) (C := M)
    (Eventually.of_forall fun U => by simpa using h U)

lemma earlier {f : Obs} (h : Local 0 N f) {t s : ℕ} (ht : t+N ≤ s) :
    Exterior s N R (f ∘ shift t) := by
  intro U V he
  apply h
  intro l hl
  apply he
  intro e
  have ha := e.1
  unfold strip at hl
  simp only [interior,time] at ha
  unfold time at hl
  by_cases q : l.2 = 3 <;> simp only [q,↓reduceIte] at hl ha <;> omega

/-- Each complete slab gives one factor of 4b. The running exterior
multiplier may depend on all preceding slabs and all horizontal faces. -/
theorem chain (hn : 1 ≤ N) (hm : Bulk S μ) {b : ℝ} (hb : 0 ≤ b)
    (hs : ∀ U i, |mean (S.K R U) (component 0 N i)| ≤ b)
    (k t : ℕ) {g : Obs} (hg : Continuous g) {M : ℝ} (hM : ∀ U, |g U| ≤ M)
    (out : ∀ s, t ≤ s → s+N ≤ t+k → Exterior s N R g) (i : Fin 4) :
    |mean μ (fun U => (line t k U).val i * g U)| ≤ M * (4*b)^(k/N) := by
  induction k using Nat.strong_induction_on generalizing t g M i with
  | ind k ih =>
    by_cases h : k < N
    · rw [Nat.div_eq_of_lt h,pow_zero,mul_one]
      apply mean_le
      intro U
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (coord_le _ _)).trans (hM U)
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
    have hq : (N+l)/N = l/N+1 := by rw [Nat.add_comm,Nat.add_div_right _ hn]
    rw [hq,pow_succ,show M * ((4*b)^(l/N)*(4*b)) = 4*((b*M)*(4*b)^(l/N)) by ring]
    simp only [line_add t N l]
    refine mul_bound (line_cont t N) (line_cont (t+N) l) hg ?_ i
    intro a j
    let f := component 0 N a
    let G (U : ConfigZ4) := (line (t+N) l U).val j * g U
    have e : Exterior t N R G := by
      intro U V he
      unfold G
      rw [line_out (s := t+N) (k := l) (.inl le_rfl) U V he,out t le_rfl (by omega) U V he]
    have eq := hm t R f G (component_cont ..) (component_local N a)
      ((component_cont _ _ _).mul hg) e
    have hl (U) : f (shift t U) = (line t N U).val a := by
      unfold f component
      rw [line_shift]
    simp only [hl] at eq
    rw [eq]
    let m (U) := mean (S.K R U) f
    have hc : Continuous m := (mean_cont (component_cont ..)).comp (S.cont R)
    have hm' : Local 0 N m := S.localize R f (component_cont ..) (component_local N a)
    let g' (U) := m (shift t U) * g U
    have hgc : Continuous g' :=
      (hc.comp (show Continuous (shift t) by unfold shift; fun_prop)).mul hg
    have hgb (U) : |g' U| ≤ b*M := by
      unfold g'
      rw [abs_mul]
      exact mul_le_mul (hs _ a) (hM U) (abs_nonneg _) hb
    have hgo (s) (p : t+N ≤ s) (q : s+N ≤ t+N+l) : Exterior s N R g' := by
      intro U V he
      change (m ∘ shift t) U * g U = (m ∘ shift t) V * g V
      rw [earlier hm' p U V he,out s (by omega) (by omega) U V he]
    have step := ih l (by omega) (t+N) hgc hgb hgo j
    convert step using 3
    funext U
    change m (shift t U) * ((line (t+N) l U).val j * g U) = _
    unfold g'
    ring
end Wave3.Center
