module

public import gromov.curved.layer.products

@[expose] public section

/-! Combine the first two blocks to cancel the variation of the center. This leaves nine mixed entries, three second moments and six symmetric products. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Layer

open Mixed (H Block nxt prv axial pairing transport change)
variable {K : Type} [Field K]

abbrev Entry := (Bool × H × H) ⊕ H
abbrev Signal (K : Type) := Entry → K

abbrev mix (v : Signal K) (i j : H) := v (.inl (false,i,j))
abbrev quad (v : Signal K) (i j : H) := v (.inl (true,i,j))
abbrev last (v : Signal K) (i : H) := v (.inr i)
def watch (v : Signal K) := mix v 0 0 + mix v 1 1 + mix v 2 2

def step (B : Block K) (C : H → K) (T : Block K) (l : H) (v : Signal K) : Signal K
  | .inl (false,i,j) =>
    axial B i * mix v l j + Mixed.change T l i (fun k => quad v k j) +
      transport B l j (mix v i) +
      axial B i * (pin l j (pairing C (last v)) - 2 * C l * last v j) +
      C i * (2 * (axial B l * last v j) - pin l j (pairing (axial B) (last v)))
  | .inl (true,i,j) =>
    transport B l i (fun k => quad v k j) + transport B l j (quad v i)
  | .inr j =>
    2 * (axial B l * last v j) - pin l j (pairing (axial B) (last v)) +
      transport B l j (last v)

def run (B : Block K) (C : H → K) (T : Block K) (v : Signal K) : List H → Signal K
  | [] => v
  | l :: a => step B C T l (run B C T v a)

def Blind (B : Block K) (C : H → K) (T : Block K) (v : Signal K) :=
  (∀ i j, quad v i j = quad v j i) ∧ ∀ a, watch (run B C T v a) = 0

namespace Frame
open Motion
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {F : Frame R M K} {l : H} {w : Reading K}

def signal (F : Frame R M K) (w : Reading K) : Signal K
  | .inl (false,i,j) => valA w i j + Motion.slope F i * valV w j + side F i * valU w j
  | .inl (true,i,j) => valQ w i j
  | .inr j => valU w j

lemma axial_image (F : Frame R M K) : axial (image F.p F.b) = Motion.slope F := by
  funext i
  simp [axial,image,Motion.slope,d]

lemma evolve (D : F.Motion l) (w : Reading K) :
    signal F (D.next w) = step (image F.p F.b) (side F) (image F.p F.t) l (signal F w) := by
  funext e
  rcases e with ⟨_|_,i,j⟩|j
  · simp only [signal,step,mix,quad,last,valA,valU,valV,valQ,Motion.next,
      rateA,rateV,rateU,axial_image,Mixed.transport,pairing,Mixed.change]
    ring
  · rfl
  simp only [step,axial_image]; rfl

lemma Test.symmetry (hw : F.Test w) (i j : H) :
    quad (signal F w) i j = quad (signal F w) j i := by
  have hh : F.Q i j = F.Q j i := smul_comm _ _ _
  have he := repQ (F := F) (w := w) i j
  rw [hh] at he
  exact he.eq (repQ _ _) hw

lemma Test.watch (hw : F.Test w) (D : F.Motion l) : Layer.watch (signal F w) = 0 := by
  have ha := ((repA (F := F) (w := w) 0 0).add (repA 1 1)).add (repA 2 2)
  have he := ((ha.add (rep_dot F.d repV)).add (rep_dot F.c repU)).zero hw D.trace
  simp only [Layer.watch,signal,mix,Motion.slope,side,pairing,Function.comp_apply] at he ⊢
  linear_combination he

theorem Test.blind (hw : F.Test w) (L : ∀ l, F.Motion l) :
    Blind (image F.p F.b) (side F) (image F.p F.t) (signal F w) := by
  refine ⟨hw.symmetry,fun a => ?_⟩
  suffices ∃ y, F.Test y ∧
      run (image F.p F.b) (side F) (image F.p F.t) (signal F w) a = signal F y by
    obtain ⟨y,hy,he⟩ := this
    rw [he]
    exact hy.watch (L 0)
  induction a with
  | nil => exact ⟨w,hw,rfl⟩
  | cons l a ih =>
    obtain ⟨y,hy,he⟩ := ih
    exact ⟨_,(L l).propagate hy,by rw [run,he,evolve]⟩

end Frame

end Gromov.Curved.Conormal.Layer
end
