import MassGap.Freedom

noncomputable section
set_option autoImplicit false
open Finset
open scoped RealInnerProductSpace
open YMMassGap.Freedom

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : Core E) {x v : E}
    {e₁ e₀ : ℝ} (hx : C.H x = e₁ • x) (hv : C.H v = e₀ • v) :
    2 * ((⟪x, C.K x⟫ - ⟪v, C.K v⟫) - (⟪x, C.U x⟫ - ⟪v, C.U v⟫)) =
      ⟪x, C.W x⟫ - ⟪v, C.W v⟫ := C.excess_balance hx hv

example {c l z : ℝ → ℝ} {u run work : ℝ} (hz : ∀ s, z s = c (l s))
    (hc : HasDerivAt c work (l u)) (hl : HasDerivAt l run u) :
    HasDerivAt z (run * work) u := price hz hc hl

section
variable {V Λ F : Type*} [DecidableEq V] [Fintype Λ]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

example (G : Lattice V Λ F) (n : V → F) (f : Λ → F) (S : Finset V)
    (hf : ∀ x, ∑ e with G.src e = x, f e = ∑ e with G.tgt e = x, (G.T e).symm (f e)) :
    ((∑ e with G.src e ∈ S ∧ G.tgt e ∉ S, ⟪n (G.src e), f e⟫) -
      ∑ e with G.src e ∉ S ∧ G.tgt e ∈ S, ⟪G.T e (n (G.tgt e)), f e⟫) =
    ∑ e with G.src e ∈ S ∧ G.tgt e ∈ S, ⟪G.T e (n (G.tgt e)) - n (G.src e), f e⟫ :=
  leak G hf S

example (G : Lattice V Λ F) (hT : ∀ e, G.T e = LinearIsometryEquiv.refl ℝ F) (a : F)
    {f : Λ → F} (hf : Gauss G f) (S : Finset V) : flux G (fun _ => a) f S = 0 :=
  conserved G hf S fun e _ => by simp [turn, hT e]
end
