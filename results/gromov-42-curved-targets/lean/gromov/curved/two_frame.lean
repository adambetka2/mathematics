module

public import gromov.curved.incidence

@[expose] public section

/-! The covariant second jet is triangular in the ordinary second jet. No algebraicity hypothesis. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.FreeMap

variable {n q : ℕ}

open Gromov.Jets Gromov.Jets.RealChart Gromov.Universal

abbrev Tag (n : ℕ) := Fin n ⊕ SymSlot n
abbrev Packet (n q : ℕ) := Option (Tag n) → R q
abbrev Correction (q : ℕ) := R q → R q → R q → R q
def Regular (G : Correction q) := ContDiff ℝ ∞ (fun z : R q × R q × R q => G z.1 z.2.1 z.2.2)

def code : Option (Tag n) → MI n
  | none => 0
  | some (.inl i) => unitMI i
  | some (.inr s) => pairIndex s

lemma code_deg (a : Option (Tag n)) : deg (code a) ≤ 2 := by
  rcases a with _ | (i|s)
  · simp [code,deg]
  · simp [code,single_deg]
  · simp [code,pair_degree]

lemma code_inj : Function.Injective (code (n := n)) := by
  intro a b he
  have hd := congrArg deg he
  have hz : deg (0 : MI n) = 0 := by simp [deg]
  rcases a with _ | (i|s) <;> rcases b with _ | (j|t) <;>
    simp only [code,single_deg,pair_degree,hz] at he hd <;> try omega
  · rfl
  · rw [Universal.unit_inj.mp he]
  · have eq : unitMI s.out.2 + unitMI s.out.1 = pairIndex t := (add_comm _ _).trans he
    rw [← (double_slot _ _ _).mp eq,Sym2.mk_fst_out_snd_out]

def frame (G : Correction q) (z : Packet n q) : Tag n → R q
  | .inl i => z (some (.inl i))
  | .inr s => z (some (.inr s)) +
      G (z none) (z (some (.inl s.out.1))) (z (some (.inl s.out.2)))

lemma smooth_frame {G : Correction q} (h : Regular G) :
    ContDiff ℝ ∞ (frame (n := n) G) := by
  apply contDiff_pi.mpr
  rintro (i|s)
  · exact contDiff_apply _ _ _
  · exact (contDiff_apply _ _ _).add
      (h.comp (f := fun z : Packet n q =>
        (z none,z (some (.inl s.out.1)),z (some (.inl s.out.2)))) (by fun_prop))

def read (n q : ℕ) : Tower n 2 (R q) →L[ℝ] Packet n q :=
  ContinuousLinearMap.pi fun a =>
    match a with
    | none => value n 2 (R q)
    | some (.inl i) => probe 2 [i]
    | some (.inr s) => probe 2 [s.out.1,s.out.2]

def test (G : Correction q) := {z : Tower n 2 (R q) | independent (frame G (read n q z))}

lemma open_test {G : Correction q} (hg : Regular G) : IsOpen (test (n := n) G) :=
  open_independent.preimage ((smooth_frame hg).continuous.comp (read n q).continuous)

variable {O : Set (R n)} {X : R n → R q}

def pack {p : O} (hO : IsOpen O) (Z : Fields p q) (x : O) : Packet n q :=
  fun i r => sample hO p x (r,code i) Z

lemma present (hO : IsOpen O) (p x : O) (hx : OnPatch O X) :
    read n q (jet 2 X x.val) = pack hO (fields hO p hx) x := by
  funext a r
  let Z := fields hO p hx
  have he (l : List (Fin n)) (hl : l.length ≤ 2) :
      probe 2 l (jet 2 X x.val) r = lift p (Z r).val x (order l) := by
    rw [lift_word (Z r).property hO]
    exact probe_apply hO p hx (ContinuousLinearMap.proj r) l hl x
  have h₀ : order ([] : List (Fin n)) = 0 := by funext i; simp [order]
  rw [pack,sample_apply]
  rcases a with _ | (i|s)
  · change value n 2 (R q) (jet 2 X x.val) r = lift p (Z r).val x 0
    rw [value_jet,lift_zero (Z r).property hO]
    rfl
  · change probe 2 [i] (jet 2 X x.val) r = lift p (Z r).val x (unitMI i)
    simpa only [order_cons,h₀,zero_add] using he [i] (by simp)
  · have hh : order [s.out.1,s.out.2] = pairIndex s := by
      rw [order_cons,order_cons,h₀,zero_add,add_comm]
      rfl
    change probe 2 [s.out.1,s.out.2] (jet 2 X x.val) r = lift p (Z r).val x (pairIndex s)
    simpa only [hh] using he [s.out.1,s.out.2] (by simp)

end Gromov.Curved.FreeMap
end
