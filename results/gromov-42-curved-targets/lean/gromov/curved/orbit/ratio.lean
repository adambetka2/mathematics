module

public import gromov.curved.orbit.alignment

@[expose] public section

/-! A nonzero hidden state with the three available proposals forces a unique finite common root, with an explicit rational formula. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Orbit

open Quadratic SymbolPair
open Mixed (H Data Block nxt prv axial quadLine skewOf pairing)
variable {K : Type} [Field K] {Ω : Form K} {v : Value K} {U : Data K}

open IsLocalRing
open Gromov.Curved.Conormal.Pencil (Red)
variable {V : ValuationSubring K} {D : Data (ResidueField V)}
    {r : K} {s : ResidueField V} {w : State K} {w' : State (ResidueField V)}

open Mixed (extract)
variable [CharZero K]

lemma unpack_skew (h : skew Ω) (k : Bool) (i j : H) :
    skewOf (fun a => Ω (Mixed.index k (nxt a)) (Mixed.index k (prv a))) i j =
      Ω (Mixed.index k i) (Mixed.index k j) := by
  have hd (a) : Ω a a = 0 := by linear_combination h a a / 2
  fin_cases i <;> fin_cases j <;> simp [skewOf,nxt,prv,hd] <;> rw [h,neg_neg]

lemma complete (h : skew Ω) : Mixed.pack false (extract false Ω) = Ω := by
  funext i j
  obtain ⟨i,rfl|rfl⟩ := Mixed.cover false i <;> obtain ⟨j,rfl|rfl⟩ := Mixed.cover false j
  · rw [(Mixed.unpack _ _ _ _).1]; exact unpack_skew h _ _ _
  · rw [(Mixed.unpack _ _ _ _).2.1]; rfl
  · rw [(Mixed.unpack _ _ _ _).2.2.1]; exact (h _ _).symm
  rw [(Mixed.unpack _ _ _ _).2.2.2]; exact unpack_skew h _ _ _

omit [CharZero K] in
lemma near_extract (h : ∀ i j, Red V (Ω i j) (family 0 0 1 i j)) :
    Near V (extract false Ω) (special (ResidueField V)) := by
  have ht : extract false (family (0 : ResidueField V) 0 1) = special (ResidueField V) := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => funext fun j => ?_)
      (funext fun i => ?_))
    · fin_cases i <;> simp [extract,Mixed.index,fstCol,nxt,prv,family,special]
    · fin_cases i <;> fin_cases j <;> simp [extract,Mixed.index,fstCol,sndCol,family,special]
    fin_cases i <;> simp [extract,Mixed.index,sndCol,nxt,prv,family,special]
  rw [← ht]
  exact ⟨fun _ => h _ _,fun _ _ => h _ _,fun _ => h _ _⟩

omit [CharZero K] in
lemma scale_den (a : K) (U : Data K) : den (a • U) = a^2 * den U := by
  simp [den,axial]; ring

omit [CharZero K] in
lemma scale_num (a : K) (U : Data K) : num (a • U) = a^2 * num U := by
  simp [num]; ring

def Root (U : Data K) := den U ≠ 0 ∧
  ∀ r, r * den U = num U → ∀ i, quadLine U r i = 0

theorem root (ha : skew Ω) (hd : CanMove Ω) (hv : Hidden Ω v) (hn : v ≠ 0) :
    Root (extract false Ω) := by
  obtain ⟨V,hV,a,ha',ho⟩ := limit hd hv hn
  have ht : Near V (a • extract false Ω) (special (ResidueField V)) := near_extract ho
  constructor
  · have hh := ht.disjoint
    rw [scale_den] at hh
    exact right_ne_zero_of_mul hh
  intro r hr i
  have hp : r * den (a • extract false Ω) = num (a • extract false Ω) := by
    rw [scale_den,scale_num,mul_left_comm,hr]
  have hs : skew (a • Ω) := fun i j => by
    simp only [Pi.smul_apply,smul_eq_mul,ha i j,mul_neg]
  have he : Hidden (Mixed.pack false (a • extract false Ω)) ((1 : K) • v) := by
    rw [show a • extract false Ω = extract false (a • Ω) from rfl,complete hs]
    exact hv.scale a 1
  have hh := ht.root he (by rwa [one_smul]) hp i
  rw [Mixed.line_scale] at hh
  exact (mul_eq_zero.mp hh).resolve_left ha'

omit [CharZero K] in
theorem Root.unique (h : Root U) (x : K) :
    (∀ i, quadLine U x i = 0) ↔ x = num U / den U := by
  rw [eq_div_iff h.1]
  refine ⟨fun hh => ?_,h.2 _⟩
  simp only [den,num]
  have h0 := hh 0
  have h1 := hh 1
  unfold quadLine at h0 h1
  linear_combination U.2.2 1 * h0 - U.2.2 0 * h1

end Gromov.Curved.Conormal.Orbit
end
