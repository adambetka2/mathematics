module

public import gromov.freedom.section_result

@[expose] public section

/-! Pass the common inverse rule to rectangular jets of the independent tensor entries. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Freedom

open scoped ContDiff Manifold
open Filter Topology Set Targets Jets Jets.RealChart
open Curved Curved.Atlas

variable {n q b : ℕ} {O : Set (R n)} {p : O} {L : R n → Nash.Coef n q b}
    {g : R n → Mat n} {Y : R n → R q}

def entries (_p : O) (g : R n → Mat n) (s : SymSlot n) (x : O) : ℝ :=
  g x.val s.out.1 s.out.2

def readTensor (p : O) (g : R n → Mat n) : O → Jet n (SymSlot n) ℝ :=
  liftAll p (entries p g)

lemma entries_smooth (hO : IsOpen O) (p : O) (hg : OnPatch O g) (s : SymSlot n) :
    Jets.RealChart.Smooth p (entries p g s) :=
  restrict_smooth hO p (f := fun x => g x s.out.1 s.out.2)
    (fun x => contDiffAt_pi.mp (contDiffAt_pi.mp (hg x) _) _)

lemma entries_eq (hO : IsOpen O) (p x : O) (hs : SymmetricOn O g) :
    Compare.matrix p (entries p g) =ᶠ[𝓝 x.val] g := by
  filter_upwards [hO.eventually_mem x.property] with y hy
  funext i j
  simp only [Compare.matrix,entries,show (retract p y).val = y by simp [retract,hy]]
  rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out (Sym2.mk i j)) with ⟨a,d⟩ | ⟨a,d⟩
  · rw [a,d]
  rw [a,d,hs y hy j i]

theorem rule (hO : IsOpen O) (p : O) (hL : OnPatch O L) :
    ∃ A : Op n O (SymSlot n) (Fin q) ℝ, Prolonged (calculus p) A ∧
      ∀ g, OnPatch O g → SymmetricOn O g → ∀ Y : R n → R q, OnPatch O Y →
      (∀ x ∈ O, Y x = L x (jet b g x)) → readField p Y p = A p (readTensor p g p) := by
  obtain ⟨T,hT⟩ := Compare.expand hO p hL
  let t := fun r => translate hO (T r)
  have ha := Formula.system_prolonged (frame hO p) t
  refine ⟨Formula.system t,ha,?_⟩
  intro g hg hs Y hy he
  have hh := entries_smooth hO p hg
  have hz : Holonomic (calculus p) (readTensor p g) := lift_holonomic hO hh
  refine local_eq hO (read_hol hO p hy) (ha.holonomic hz) ?_
  have h0 : (fun s y => readTensor p g y s 0) = entries p g :=
    funext fun s => funext (lift_zero (hh s) hO)
  intro r
  suffices ∀ x : O, readField p Y x r 0 = Formula.system t x (readTensor p g x) r 0 from
    Eventually.of_forall fun x => this (retract p x)
  intro x
  rw [read_val hO p hy,he x.val x.property,Formula.system_value,
    show t r = translate hO (T r) from rfl,translate_row hO _ hz,h0,hT _ hh,
    jet_eq (entries_eq hO p x hs)]

end Gromov.Freedom
end
