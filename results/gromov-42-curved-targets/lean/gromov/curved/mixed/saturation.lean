module

public import gromov.curved.mixed.rich

@[expose] public section

/-! At a common root the moving parameter accounts for one equation. The remaining two equations exhaust the spare conditions. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Mixed

variable {K : Type} [Field K] [CharZero K]
variable {U : Data K}

def slope (U : Data K) (r : K) (i : H) := axial U.2.1 i + 2 * r * U.2.2 i

def spike (i : H) : Data K := (unit i,0,0)

omit [CharZero K] in
lemma spike_value (i : H) (r : K) (j : H) :
    quadLine (spike i) r j = (unit i : H → K) j := by simp [quadLine,spike,axial]

variable {r : K}
lemma root_eq {V : Data K} {δ : Derivation ℚ K K} (h : Evolves U δ V)
    (hz : ∀ i, quadLine U r i = 0) (j : H) :
    quadLine V r j + δ r * slope U r j = 0 := by
  rw [slope,← h.line,hz,map_zero]

lemma Rich.simple (h : Rich U) (hz : ∀ i, quadLine U r i = 0) :
    ∃ i, slope U r i ≠ 0 := by
  by_contra! h0
  obtain ⟨x,y,z,δ,hn,hv⟩ := h (spike 0) (spike 1) (spike 2)
  have he := root_eq hv hz
  have hx := he 0
  have hy := he 1
  have hw := he 2
  simp only [line_add,line_scale,spike_value,h0,mul_zero,add_zero] at hx hy hw
  simp [unit] at hx hy hw
  simp [hx,hy,hw] at hn

lemma exhaust {i : H} (hi : slope U r i ≠ 0) (hz : ∀ i, quadLine U r i = 0)
    {V : Data K} (hv : ∀ j, quadLine V r j = 0)
    {x y z : K} {δ : Derivation ℚ K K} (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (h : Evolves U δ (x • V + y • spike (nxt i) + z • spike (prv i))) :
    x ≠ 0 ∧ y = 0 ∧ z = 0 ∧ δ r = 0 := by
  obtain ⟨hn',hp,hnp⟩ := cycle i
  have he := root_eq h hz
  simp only [line_add,line_scale,spike_value,hv,mul_zero,zero_add] at he
  have hδ : δ r = 0 := by simpa [unit,Ne.symm hn',Ne.symm hp,hi] using he i
  have hy : y = 0 := by simpa [hδ,unit,hnp] using he (nxt i)
  have hZ : z = 0 := by simpa [hδ,unit,Ne.symm hnp] using he (prv i)
  exact ⟨by simpa [hy,hZ] using hn,hy,hZ,hδ⟩

lemma Evolves.scale {V : Data K} {δ : Derivation ℚ K K}
    (h : Evolves U δ V) (x : K) : Evolves U (x • δ) (x • V) := by
  refine ⟨fun i => ?_,fun i j => ?_,fun i => ?_⟩ <;>
    simp [h.1,h.2.1,h.2.2]

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q : ℕ} {ν : Type} [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open MvPolynomial
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)
open Gromov.Curved.Conormal.Pencil (raw reads brackets atSymbol_field samples)

theorem full (k : Bool) (hn : 8 ≤ n) (hq : 0 < q)
    (h : Gap A.mat ξ b c t) (hf : Slice.Freedom p ξ) (hz : ∀ j, quadLine (info B k) r j = 0)
    {v : Pol n q → K} (hv : v ∈ raw A) (he : ∀ j, quadLine (readData B k v) r j = 0)
    (S : Finset (Pol n q)) :
    ∃ δ : Derivation ℚ K K, (∀ i, δ (ξ i) = 0) ∧ δ r = 0 ∧
      Evolves (info B k) δ (readData B k v) ∧ ∀ f ∈ S, δ (p f) = v f := by
  obtain ⟨i,hi⟩ := (rich B k hn hq h hf).simple hz
  obtain ⟨w,hw,hew⟩ := raw_data B k hn h (spike (nxt i))
  obtain ⟨u,hu,heu⟩ := raw_data B k hn h (spike (prv i))
  obtain ⟨x,y,z,δ,hxyz,hξ,hh,hδ⟩ := augmented B k hq h hf hv hw hu S
  rw [map_add,map_add,map_smul,map_smul,map_smul,hew,heu] at hh
  obtain ⟨hx,rfl,rfl,hr⟩ := exhaust hi hz he hxyz hh
  simp only [zero_smul,add_zero] at hh hδ
  refine ⟨x⁻¹ • δ,fun i => by simp [hξ],by simp [hr],?_,fun f hF => ?_⟩
  · simpa only [inv_smul_smul₀ hx] using hh.scale x⁻¹
  rw [_root_.smul_apply,hδ _ hF,← Pi.smul_apply,inv_smul_smul₀ hx]

end Gromov.Curved.Conormal.Mixed
end
