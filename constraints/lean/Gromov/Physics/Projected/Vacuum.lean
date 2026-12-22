module

public import Gromov.Physics.Projected.Duality
public import Gromov.Physics.Einstein.SharpCost.Pencil

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Projected.Vacuum
open Module LinearMap Gromov.Physics.Einstein.SharpCost

abbrev Pair := Fin 2 → ℝ

def observe : State →ₗ[ℝ] Values where
  toFun := physical
  map_add' u v := by funext i; fin_cases i <;> simp [physical]
  map_smul' t v := by funext i; fin_cases i <;> simp [physical]

def rows (t : ℝ) : State →ₗ[ℝ] State where
  toFun := sample t
  map_add' u v := by funext i; fin_cases i <;> simp [sample] <;> ring
  map_smul' a v := by funext i; fin_cases i <;> simp [sample] <;> ring

def free : Values →ₗ[ℝ] State where
  toFun a :=
    ![0, a 0, (-2*a 2 + a 3)/3, (a 2 - a 3/2)/3, 0, a 2, a 3, a 2/3, 0, a 1]
  map_add' u v := by funext i; fin_cases i <;> simp <;> ring
  map_smul' t v := by funext i; fin_cases i <;> simp <;> ring

theorem free_injective : Function.Injective free := by
  intro u v he
  have ha := congrFun he 1
  have hb := congrFun he 9
  have hc := congrFun he 5
  have hd := congrFun he 6
  funext i
  fin_cases i <;> first | exact ha | exact hb | exact hc | exact hd

theorem kernel_eq : (rows 0).ker = range free := by
  ext w
  rw [mem_ker, mem_range]
  constructor
  · intro h
    change sample 0 w = 0 at h
    have hz (i : Fin 10) : sample 0 w i = 0 := congrFun h i
    have h0 := hz 0
    have h1 := hz 1
    have h2 := hz 2
    have h5 := hz 5
    have h6 := hz 6
    have h9 := hz 9
    simp [sample] at h0 h1 h2 h5 h6 h9
    refine ⟨![w 1, w 9, w 5, w 6], ?_⟩
    funext i
    fin_cases i <;> simp [free] <;> linarith
  · rintro ⟨a, rfl⟩
    funext i
    fin_cases i <;> simp [rows, sample, free] <;> ring

theorem kernel_dim : finrank ℝ (rows 0).ker = 4 := by
  rw [kernel_eq, finrank_range_of_inj free_injective]
  simp [Values]

def transverse : Pair →ₗ[ℝ] Values where
  toFun a := ![0,0,a 0,a 1]
  map_add' u v := by funext i; fin_cases i <;> simp
  map_smul' t v := by funext i; fin_cases i <;> simp

theorem transverse_injective : Function.Injective transverse := by
  intro u v he
  funext i
  fin_cases i
  · exact congrFun he 2
  · exact congrFun he 3

theorem projected_eq : visibleKernel (rows 0) observe = range transverse := by
  unfold visibleKernel
  rw [kernel_eq]
  ext z
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨![a 2, a 3], by funext i; fin_cases i <;> simp [transverse, observe, physical, free]⟩
  · rintro ⟨b, rfl⟩
    refine ⟨free ![0,0,b 0,b 1], ⟨_, rfl⟩, ?_⟩
    funext i
    fin_cases i <;> simp [transverse, observe, physical, free]

theorem projected_dim : finrank ℝ (visibleKernel (rows 0) observe) = 2 := by
  rw [projected_eq, finrank_range_of_inj transverse_injective]
  simp [Pair]

theorem moment_criterion (ℓ : Dual ℝ Values) :
    (∃ d : Dual ℝ State, ∀ w, d (sample 0 w) = ℓ (physical w)) ↔
      ℓ ![0,0,1,0] = 0 ∧ ℓ ![0,0,0,1] = 0 := by
  change (∃ d : Dual ℝ State, ∀ w, d (rows 0 w) = ℓ (observe w)) ↔ _
  rw [recoverable_iff, projected_eq, Submodule.mem_dualAnnihilator]
  constructor
  · intro h
    exact ⟨h _ ⟨![1,0], rfl⟩, h _ ⟨![0,1], rfl⟩⟩
  · rintro ⟨hy,hz⟩ _ ⟨b, rfl⟩
    have he : transverse b = b 0 • (![0,0,1,0] : Values) + b 1 • (![0,0,0,1] : Values) := by
      funext i
      fin_cases i <;> simp [transverse]
    rw [he, map_add, map_smul, map_smul, hy, hz, smul_zero, smul_zero, add_zero]

def longitudinal (v : Values) : Pair := ![v 0, v 1]
def readLong (t : ℝ) (a : State) : Pair := ![recoverN t a, a 2 + 8 * recoverN t a]

theorem longitudinal_exact (t : ℝ) (w : State) :
    readLong t (sample t w) = longitudinal (physical w) := by
  unfold readLong
  rw [recoverN_exact]
  funext i
  fin_cases i <;> simp [longitudinal, physical, sample]

theorem longitudinal_perturbed (t r : ℝ) (w b δ : State) (h : sample t w = b + r • δ) :
    readLong t b + r • readLong t δ = longitudinal (physical w) := by
  rw [← longitudinal_exact, h]
  funext i
  fin_cases i <;> simp [readLong, recoverN] <;> ring

theorem longitudinal_bound {t : ℝ} (ht : |t| ≤ 1) (a : State) :
    ‖readLong t a‖ ≤ 17 * ‖a‖ := by
  have hn := recoverN_bound ht a
  have ha := norm_le_pi_norm a 2
  rw [Real.norm_eq_abs] at ha
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
  intro i
  fin_cases i <;> simp [readLong, Real.norm_eq_abs]
  · linarith [norm_nonneg a]
  · apply abs_le.mpr
    constructor <;> linarith [abs_le.mp hn, abs_le.mp ha]

end Gromov.Physics.Projected.Vacuum
