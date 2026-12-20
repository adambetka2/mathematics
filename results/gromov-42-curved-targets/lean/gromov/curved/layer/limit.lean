module

public import gromov.curved.layer.reduce
public import gromov.curved.layer.sample
public import gromov.curved.layer.detect

@[expose] public section

/-! At a pole of B₀₀ the coefficient blocks specialize to the exact sample. Normalize the weighted signal separately to avoid losing the witness. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Layer

open Mixed (H Block nxt prv axial pairing transport change)
variable {K : Type} [Field K]

variable {B T : Block K} {C : H → K} {v : Signal K}

open IsLocalRing
open Gromov.Curved.Conormal.Pencil (Red Pole pole)
open Orbit (red0 red2 red_diag red_pair)
variable {V : ValuationSubring K} {D E : Block (ResidueField V)} {A : H → ResidueField V}
    {w : Signal (ResidueField V)}

variable [CharZero K]
def Driven (B : Block K) (C : H → K) (T : Block K) :=
  ∃ δ : Derivation ℚ K K, (∀ i j, δ (B i j) = Mixed.sampleB K i j) ∧
    (∀ i, δ (C i) = sampleC K i) ∧ ∀ i j, δ (T i j) = Mixed.sampleT K i j

lemma unit_rate {δ : Derivation ℚ K K} {u a : K} {b : ResidueField V}
    (hu : δ u = 1) (hv : Pole δ u V) (ha : δ a = 0 ∧ b = 0 ∨ δ a = 1 ∧ b = 1) :
    Red V (u⁻¹ * a) b := by
  have hh {x : K} (hx : δ x = 0) : Red V (u⁻¹*x) 0 := by
    let r : V := ⟨x,hv.1 x hx⟩
    have hr : Red V x (residue V r) := ⟨r,rfl,rfl⟩
    simpa using (show Red V u⁻¹ 0 from hv.2).mul hr
  rcases ha with ⟨hz,rfl⟩|⟨he,rfl⟩
  · exact hh hz
  have hn : u ≠ 0 := fun h => zero_ne_one (by rwa [h,map_zero] at hu)
  have he' := (hh (show δ (a-u) = 0 by rw [map_sub,he,hu,sub_self])).add
    (show Red V 1 1 from ⟨1,rfl,map_one _⟩)
  rwa [mul_sub,inv_mul_cancel₀ hn,sub_add_cancel,zero_add] at he'

theorem Driven.visible (hd : Driven B C T) (h : Blind B C T v) : v = 0 := by
  by_contra hn
  obtain ⟨δ,hb,hc,ht⟩ := hd
  let u := B 0 0
  have hu : δ u = 1 := by unfold u; rw [hb]; rfl
  have hne : δ u ≠ 0 := by rw [hu]; exact one_ne_zero
  have hu' : u ≠ 0 := fun he => hne (by rw [he,map_zero])
  obtain ⟨V,hV⟩ := pole hne
  let ρ := residue V
  have hC : ∀ a, algebraMap ℚ K a ∈ V := fun a => hV.1 _ (δ.map_algebraMap _)
  let r := (algebraMap ℚ K).codRestrict V.toSubring hC
  have : CharZero (ResidueField V) :=
    (RingHom.charZero_iff (ρ.comp r).injective).mp inferInstance
  obtain ⟨w,t,j,hj,hw⟩ := normalize V (weight u⁻¹ 1 v)
    (Function.ne_iff.mp (weight_ne (inv_ne_zero hu') hn))
  have hz : (ρ ∘ w) ≠ 0 := by
    intro he
    have hh := congrFun he j
    simp [hj] at hh
  apply hz
  apply sample
  refine (h.scale u⁻¹ t).down ?_ ?_ ?_ (fun i => ⟨_,hw i,rfl⟩)
  · intro i j
    apply unit_rate hu hV
    rw [hb]
    unfold Mixed.sampleB
    split <;> simp
  · intro i
    apply unit_rate hu hV
    rw [hc]
    fin_cases i <;> simp [sampleC]
  intro i j
  apply unit_rate hu hV
  rw [ht]
  unfold Mixed.sampleT
  split <;> simp

theorem impossible {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {F : Frame R M K} (h : F.Broken) (L : ∀ l, F.Motion l)
    (hd : Driven (Frame.image F.p F.b) (Frame.Motion.side F) (Frame.image F.p F.t)) : False := by
  obtain ⟨v,hv,hh⟩ := Frame.signal_exists h L
  exact hv (hd.visible hh)

end Gromov.Curved.Conormal.Layer
end
