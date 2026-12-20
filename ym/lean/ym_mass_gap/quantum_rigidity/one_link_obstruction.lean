import ym_mass_gap.quantum_rigidity.gtg_crossover_simplification

/-! A necessary condition for the uniform six-staple chordal comparison.
This concerns a single heat bath, without assumptions on blocking or spectral gaps. -/
open Set Filter Topology
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice
open YMMassGap.QuantumRigidity.GTGCrossoverSimplification

namespace YMMassGap.QuantumRigidity.OneLink

noncomputable def response (β : ℝ) (a b c d e f : SU2) : ℝ :=
  su2Expect (fun i => β * (a.1 i + b.1 i + c.1 i + d.1 i + e.1 i + f.1 i))
    (fun u => u.1 0)

def Controls (β K : ℝ) : Prop :=
  ∀ a a' b c d e f : SU2,
    |response β a' b c d e f - response β a b c d e f| ≤ K * su2ChordDist a' a

theorem coordinate_lip (p q : SU2) : |p.1 0 - q.1 0| ≤ su2ChordDist p q := by
  unfold su2ChordDist su2ChordSq qnormSq qdot
  simp only [Pi.sub_apply]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  nlinarith [sq_nonneg (p.1 1 - q.1 1), sq_nonneg (p.1 2 - q.1 2),
    sq_nonneg (p.1 3 - q.1 3)]

theorem probe {β K : ℝ} (h : Controls β K) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    su2Mean (β * (2*t)) ≤ K * (2*t) := by
  let s := Real.sqrt (1 - t^2)
  have hs : s^2 = 1 - t^2 := Real.sq_sqrt (by nlinarith)
  let a : SU2 := ⟨![-t,s,0,0], by simp; nlinarith⟩
  let a' : SU2 := ⟨![t,s,0,0], by simp; nlinarith⟩
  let b : SU2 := ⟨![t,-s,0,0], by simp; nlinarith⟩
  have hd : su2ChordDist a' a = 2*t := by
    unfold su2ChordDist su2ChordSq qnormSq qdot
    simp [a',a]
    convert Real.sqrt_sq (show 0 ≤ 2*t by positivity) using 2; ring
  have hz : su2Mean 0 = 0 := by
    exact le_antisymm (by simpa using (su2Mean_le_quarter_mul (β := 0) le_rfl).2.1)
      (by simpa [su2RationalLower] using su2Mean_ge_rational_subsolution (r := 0) le_rfl)
  have h0 : response β a b a b a b = su2Mean 0 := by
    unfold response su2Mean
    congr 1
    funext i
    fin_cases i <;> simp [a,b]
  have h1 : response β a' b a b a b = su2Mean (β * (2*t)) := by
    unfold response su2Mean
    congr 1
    funext i
    fin_cases i <;> simp [a',a,b,e0Vec]; ring_nf; simp
  have hh := h a a' b a b a b
  rw [h1,h0,hz,sub_zero,hd] at hh
  exact (le_abs_self _).trans hh

theorem necessary {β K : ℝ} (hb : 0 ≤ β) (h : Controls β K) : β / 4 ≤ K := by
  let g := fun t : ℝ => β * (2*(β*(2*t)) + 6) / (2*(β*(2*t))^2 + 9*(β*(2*t)) + 24)
  have hc : ContinuousAt g 0 := by
    unfold g
    fun_prop (disch := norm_num)
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), g t ≤ K := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht ht1
    change 0 < t at ht
    have hh := (su2Mean_ge_rational_subsolution (r := β*(2*t)) (by positivity)).trans
      (probe h ht (le_of_lt ht1))
    apply le_of_mul_le_mul_right _ (show 0 < 2*t by positivity)
    convert hh using 1
    unfold g su2RationalLower
    ring
  have hl := le_of_tendsto (hc.continuousWithinAt (s := Ioi 0)).tendsto he
  norm_num [g] at hl
  linarith

theorem row_obstruction {β K : ℝ} (hb : 2 / 9 ≤ β) (h : Controls β K) :
    1 ≤ 18*K := by
  linarith [necessary (by linarith : 0 ≤ β) h]

#print axioms row_obstruction
end YMMassGap.QuantumRigidity.OneLink
