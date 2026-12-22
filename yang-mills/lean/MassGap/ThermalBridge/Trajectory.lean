module

public import MassGap.ThermalBridge.Scale

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Real Gromov.Quantum.Thermal
namespace YMMassGap.ThermalBridge

abbrev Run := ℕ → ℕ → Table

def steps (D : ℕ → ℕ) (f : ℕ → ℕ → ℕ → Prop) : Set ℝ :=
  {h | 0 < h ∧ ∀ᶠ p in atTop, ∃ᶠ N in atTop, ∃ t : ℕ, 3 ≤ t ∧ (t:ℝ) ≤ h*D N ∧ f p N t}

def thermal (D : ℕ → ℕ) (Z : Run) :=
  steps D fun p N t => defect (Z p N) t ≤ 1/1000

def symmetric (D : ℕ → ℕ) (Z : Run) :=
  steps D fun p N t => pressure (Z p N) t ≤ 3/2000

def wide (D : ℕ → ℕ) (Z : Run) :=
  steps D fun p N t => 2000 ≤ t ∧ pressure (Z p N) t ≤ 3/100

def Transfer (Z : Run) : Prop :=
  ∀ᶠ p in atTop, ∀ᶠ N in atTop, Nonempty (Tori (Z p N))

variable {D : ℕ → ℕ} {Z : Run} {h : ℝ}

theorem promote {f g : ℕ → ℕ → ℕ → Prop} {k : ℕ} (hk : 0 < k)
    (imp : ∀ᶠ p in atTop, ∀ᶠ N in atTop, ∀ t, 3 ≤ t → f p N t → g p N (k*t))
    (hf : h ∈ steps D f) : (k:ℝ)*h ∈ steps D g := by
  refine ⟨mul_pos (by positivity) hf.1,?_⟩
  filter_upwards [imp,hf.2] with p hp hN
  apply (hN.and_eventually hp).mono
  rintro N ⟨⟨t,ht,hu,hs⟩,himp⟩
  refine ⟨k*t,ht.trans (Nat.le_mul_of_pos_left _ hk),?_,himp t ht hs⟩
  rw [Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

theorem to_symmetric (law : Transfer Z) (hf : h ∈ thermal D Z) :
    3*h ∈ symmetric D Z := by
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num]
  refine promote (g:=fun p N t => pressure (Z p N) t ≤ 3/2000) (by decide : 0 < 3) ?_ hf
  filter_upwards [law] with p hp
  filter_upwards [hp] with N hN
  exact fun _ ht hs => (symmetric_of_standard hN.some ht hs).trans (by norm_num)

theorem of_symmetric (law : Transfer Z) (hf : h ∈ symmetric D Z) :
    h ∈ thermal D Z := by
  refine ⟨hf.1,?_⟩
  filter_upwards [law,hf.2] with p hp hN
  apply (hN.and_eventually hp).mono
  rintro N ⟨⟨t,ht,hu,hs⟩,hZ⟩
  exact ⟨t,ht,hu,test hZ.some ht hs⟩

theorem of_wide (law : Transfer Z) (hf : h ∈ wide D Z) :
    148*h ∈ thermal D Z := by
  rw [show (148:ℝ) = ((148:ℕ):ℝ) by norm_num]
  refine promote (g:=fun p N t => defect (Z p N) t ≤ 1/1000) (by decide : 0 < 148) ?_ hf
  filter_upwards [law] with p hp
  filter_upwards [hp] with N hN
  exact fun _ _ hs => symmetric_standard hN.some hs.1 hs.2

theorem to_wide (law : Transfer Z) (hf : h ∈ thermal D Z) :
    2187*h ∈ wide D Z := by
  rw [show (2187:ℝ) = ((2187:ℕ):ℝ) by norm_num]
  refine promote (g:=fun p N t => 2000 ≤ t ∧ pressure (Z p N) t ≤ 3/100)
    (by decide : 0 < 2187) ?_ hf
  filter_upwards [law] with p hp
  filter_upwards [hp] with N hN
  intro t ht hs
  have cold (j : ℕ) : pressure (Z p N) (3^j*(3*t)) ≤ 3/2000 := by
    induction j with
    | zero =>
      simpa using (symmetric_of_standard hN.some ht hs).trans
        (by norm_num : (1:ℝ)/2000 ≤ 3/2000)
    | succ j ih =>
      rw [pow_succ',mul_assoc]
      exact (reserve hN.some ((show 3 ≤ 3*t by omega).trans
        (Nat.le_mul_of_pos_left _ (by positivity))) ih).trans (by norm_num)
  refine ⟨by omega,?_⟩
  rw [show 2187*t = 3^6*(3*t) by ring]
  exact (cold 6).trans (by norm_num)

theorem equivalent (law : Transfer Z) :
    ((thermal D Z).Nonempty ↔ (symmetric D Z).Nonempty) ∧
    ((thermal D Z).Nonempty ↔ (wide D Z).Nonempty) :=
  ⟨⟨fun ⟨_,hh⟩ => ⟨_,to_symmetric law hh⟩,fun ⟨_,hh⟩ => ⟨_,of_symmetric law hh⟩⟩,
    ⟨fun ⟨_,hh⟩ => ⟨_,to_wide law hh⟩,fun ⟨_,hh⟩ => ⟨_,of_wide law hh⟩⟩⟩

namespace Wilson

def measured (D : ℕ → ℕ) (k : ℕ) (β : ℕ → ℕ → ℝ) :=
  steps D fun p N t => ((k*t:ℕ):ℝ)^4 *
    (∫ x in (0:ℝ)..β p N, mean (k*t) x - mean (3*(k*t)) x) ≤ 1/324000

theorem measured_iff {k : ℕ} {β : ℕ → ℕ → ℝ}
    (law : Transfer Z) (hz : ∀ᶠ p in atTop, ∀ᶠ N in atTop, Matches (Z p N) k (β p N)) :
    (thermal D Z).Nonempty ↔ (measured D k β).Nonempty := by
  rw [(equivalent law).1]
  have eq : symmetric D Z = measured D k β := by
    ext h
    apply and_congr_right
    intro _
    apply eventually_congr
    filter_upwards [hz] with p hp
    apply frequently_congr
    filter_upwards [hp] with N hN
    apply exists_congr
    intro t
    apply and_congr_right
    intro ht
    exact and_congr Iff.rfl (response_test hN ht)
  rw [eq]

def Calibrated (D : ℕ → ℕ) (Z : Run) (k A : ℕ) (β : ℕ → ℕ → ℝ)
    (Φ v : ℝ → ℝ) (B C : ℝ) : Prop :=
  3 ≤ A ∧ exp (-(A:ℝ)) < high ∧ B < log A + potential C high ∧
  0 ≤ C ∧ (∀ x, HasDerivAt Φ (v x) x) ∧
  ∀ᶠ p in atTop, ∃ᶠ N in atTop,
    0 < D N ∧ 0 ≤ β p N ∧ Nonempty (Tori (Z p N)) ∧ Matches (Z p N) k (β p N) ∧
    MonotoneOn Φ (Icc 0 (β p N)) ∧ Φ (β p N) - Φ 0 ≤ log (D N) + B ∧
    Control (k*(A*D N)) (β p N) C v

theorem calibrated {k A : ℕ} {β : ℕ → ℕ → ℝ} {Φ v : ℝ → ℝ} {B C : ℝ}
    (h : Calibrated D Z k A β Φ v B C) : (A:ℝ) ∈ thermal D Z := by
  obtain ⟨hA,ha,hs,hc,hd,hr⟩ := h
  refine ⟨by exact_mod_cast (show 0 < A by omega),?_⟩
  filter_upwards [hr] with p hp
  apply hp.mono
  rintro N ⟨hD,hb,⟨H⟩,hz,hm,hq,hv⟩
  exact ⟨A*D N,hA.trans (Nat.le_mul_of_pos_right _ hD),by rw [Nat.cast_mul],
    one_box H hz hD hA ha hs hc hb hd hm hq hv⟩

end Wilson

end YMMassGap.ThermalBridge
