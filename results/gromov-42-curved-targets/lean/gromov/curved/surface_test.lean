module

public import gromov.curved.surface_complete

@[expose] public section

/-! Finite smooth tests on derivative towers and agreement of the denominators at actual jets. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Surface.ChartRing

open Gromov.Jets Gromov.Universal Gromov.Curved.FreeMap

variable {Ω : Region} {ι κ : Type} [Fintype ι] [Fintype κ] {z : Seq}
    {K : Param} {a : ι → Key} {g : Param → (ι → ℝ) → ℝ}

open Gromov.Jets.RealChart

variable {O : Set (R 2)} {o : O} {p : Pair} {X : Fields o 4} {hO : IsOpen O} {k : ℕ}

abbrev Source := Tower 2 bound (R 4)
abbrev Datum := Tower 2 bound (Mat 2)
def source (y : Source) : Seq := gather bound y
def packet (y : Source) : Box := twoJet (source y)

def enabled (p : Pair) : Set Source := packet ⁻¹' active p

def readAt (p : Pair) (K : Param) (y : Source) := address p K (source y)
def denom (p : Pair) (K : Param) (y : Source) :=
  MvPolynomial.aeval (readAt p K y) (scheme p).b
def good (p : Pair) (K : Param) : Set Source := {y | y ∈ enabled p ∧ denom p K y ≠ 0}
def valid (K : Param) : Set Source := ⋃ p, good p K

variable {y : Source}

lemma packet_smooth : ContDiff ℝ ∞ packet :=
  contDiff_pi.mpr fun _ => contDiff_pi.mpr fun _ => gather_smooth bound _

lemma open_enabled (p : Pair) : IsOpen (enabled p) :=
  (open_active p).preimage packet_smooth.continuous

lemma enabled_iff (p : Pair) (y : Source) : y ∈ enabled p ↔ source y ∈ (region p).dom := Iff.rfl

lemma val_smooth (hy : y ∈ enabled p) (K : Param) (f : Obs (region p)) :
    ContDiffAt ℝ ∞ (fun w : Source => val f K (source w)) y := by
  obtain ⟨ι,hi,a,g,h⟩ := has_reader f
  have hh : ContDiff ℝ ∞ (fun w => draw a (source w)) :=
    contDiff_pi.mpr fun _ => gather_smooth bound _
  apply ((h K (source y) hy).2.comp (f := fun w => draw a (source w)) _ hh.contDiffAt
    ).congr_of_eventuallyEq
  filter_upwards [(open_enabled p).eventually_mem hy] with w hw
  rw [val_eq _ _ ((enabled_iff p w).mp hw)]
  exact (h K _ hw).1

lemma read_smooth (hy : y ∈ enabled p) (K : Param) (t : Addr) :
    ContDiffAt ℝ ∞ (fun w => readAt p K w t) y := val_smooth hy K (letter p t)

lemma open_good (p : Pair) (K : Param) : IsOpen (good p K) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨hy,hb⟩
  have hh : ContDiffAt ℝ ∞ (denom p K) y :=
    Expr.polynomial_smooth (z := readAt p K) (read_smooth hy K) _
  exact inter_mem ((open_enabled p).mem_nhds hy) (hh.continuousAt.eventually_ne hb)

lemma open_valid (K : Param) : IsOpen (valid K) := isOpen_iUnion fun p => open_good p K

lemma eval_poly (K : Param) (hz : z ∈ (region p).dom) (b : Pol) :
    MvPolynomial.aeval (address p K z) b = point K hz (η p b) := by
  induction b using MvPolynomial.induction_on with
  | C a =>
    simp only [η,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,MvPolynomial.aeval_C]
    rfl
  | add b c hb hc => simp only [map_add,hb,hc]
  | mul_X b t hb =>
    rw [map_mul,hb,map_mul,map_mul]
    simp only [η,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,MvPolynomial.aeval_X,
      address,val_eq _ K hz]

lemma test_eq (K : Param) (hz : z ∈ (region p).dom) (he : Same bound (source y) z) :
    denom p K y = point K hz (η p (scheme p).b) := by
  have hy : source y ∈ (region p).dom := by
    change twoJet _ ∈ active p
    rw [he.block_eq (by have := three; omega)]
    exact hz
  rw [← eval_poly]
  apply MvPolynomial.eval₂Hom_congr' rfl _ rfl
  intro t ht _
  have hb : deg t.2 ≤ budget p := by
    rw [← word_deg]
    exact (Finset.le_sup (f := fun t : Addr => (word_exists t.2).choose.length) ht).trans
      (le_max_left _ _)
  rw [readAt,address,address,val_eq _ _ hy,val_eq _ _ hz]
  exact he.agree _ (depth_le p _ hb) K hy hz

lemma packet_on {F : R 2 → R 4} (hO : IsOpen O) (o x : O) (hF : OnPatch O F) :
    packet (jet bound F x.val) = read 2 4 (jet 2 F x.val) := by
  rw [present hO o x hF]
  exact (same_jet hO o x hF bound).block_eq (by have := three; omega)

end Gromov.Curved.Surface.ChartRing
end
