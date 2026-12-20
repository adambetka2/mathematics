module
public import wave3.null_dust.calculus
@[expose] public section
noncomputable section
namespace Wave3.Dust
open Wave3.FreeTori
open scoped ContDiff
variable {A : Coeff} {m : Mode} {a b : Field} {l : ℝ} {J : Type} [Fintype J]

def transport (A : Coeff) (v a : Field) (x : X) :=
  ∑ s, A s x * crossTerm v a s x

def correction (m : Mode) (a b : Field) (l : ℝ) : Field :=
  l^2 • (a * C m l) + l^3 • (b * S m l)

lemma smoothJet (ha : Smooth a) (s : Slot) : Smooth (jet a s) := by
  rcases s with i|⟨i,j⟩
  · exact smoothD ha _
  · exact smoothD (smoothD ha _) _

lemma smoothLap (h : ∀ s, Smooth (A s)) (ha : Smooth a) : Smooth (lap A a) :=
  ContDiff.sum fun s _ => (h s).mul (smoothJet ha s)

lemma smoothEnergy (h : ∀ s, Smooth (A s)) (ha : Smooth a) : Smooth (energy A a) := by
  apply ContDiff.sum
  intro s _
  apply (h s).mul
  rcases s with i|⟨i,j⟩
  · exact contDiff_const
  · exact (smoothD ha i).mul (smoothD ha j)

lemma smoothTransport (h : ∀ s, Smooth (A s)) (ha : Smooth a) (hb : Smooth b) :
    Smooth (transport A a b) := by
  apply ContDiff.sum
  intro s _
  apply (h s).mul
  rcases s with i|⟨i,j⟩
  · exact hb.mul (smoothD ha i)
  · exact (((smoothD hb j).mul (smoothD ha i)).add ((smoothD hb i).mul (smoothD ha j))).add
      (hb.mul (smoothD (smoothD ha j) i))

lemma smoothCorrection (hv : Smooth m.phase) (ha : Smooth a) (hb : Smooth b) (l : ℝ) :
    Smooth (correction m a b l) :=
  (contDiff_const.mul (ha.mul (smoothC hv l))).add (contDiff_const.mul (hb.mul (smoothS hv l)))

lemma lap_sum {F : J → Field} (h : ∀ j, Smooth (F j)) (A : Coeff) (x : X) :
    lap A (fun y => ∑ j, F j y) x = ∑ j, lap A (F j) x := by
  simp only [lap,jet_sum h,Finset.mul_sum]
  exact Finset.sum_comm

/-- Exact expansion at positive wavelength. The two singular powers of the
phase derivative disappear when multiplied by the ansatz prefactors. -/
theorem expansion (A : Coeff) (hv : Smooth m.phase) (ha : Smooth a) (hb : Smooth b)
    (hl : 0 < l) (x : X) :
    lap A (correction m a b l) x =
      -energy A m.phase x * a x * C m l x -
      l * (transport A m.phase a x + energy A m.phase x * b x) * S m l x +
      l^2 * ((lap A a x + transport A m.phase b x) * C m l x +
        l * lap A b x * S m l x) := by
  have hc : Smooth (a * C m l) := ha.mul (smoothC hv l)
  have hs : Smooth (b * S m l) := hb.mul (smoothS hv l)
  have hc' : Smooth (l^2 • (a * C m l)) := contDiff_const.mul hc
  have hs' : Smooth (l^3 • (b * S m l)) := contDiff_const.mul hs
  simp only [lap,energy,transport,correction,jet_add hc' hs',jet_scale hc,jet_scale hs,
    cosJet hv ha,sinJet hv hb,← Finset.sum_neg_distrib,Finset.sum_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  field_simp
  ring

end Wave3.Dust
