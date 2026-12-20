module

public import wave3.smooth_targets.statement

@[expose] public section

namespace Wave3.SmoothTargets

def FrobeniusSymbol {n : ℕ} {K : Type} [Field K] (ξ θ w : Fin n → K) : Prop :=
  ∀ i j k, ξ i * (θ j*w k - θ k*w j) + ξ j * (θ k*w i - θ i*w k) +
    ξ k * (θ i*w j - θ j*w i) = 0

open Gromov Gromov.Curved.Conormal Ambient
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]

def Vertical (p : Pol n q →+* K) (l : Fin q) (u : Fin n → Pol n q) (m : ℕ)
    (δ : Derivation ℚ K K) := ∀ f, δ (p f) = p (vertical l u m f)

def TopAt (p : Pol n q →+* K) (ξ : Fin n → K) (l : Fin q)
    (u : Fin n → Pol n q) (m : ℕ) :=
  ∀ δ, Vertical p l u m δ → ∀ i, δ (ξ i) = 0

def Top (p : Pol n q →+* K) (ξ : Fin n → K) (m : ℕ) :=
  ∀ l u, Integral u → TopAt p ξ l u m

end Wave3.SmoothTargets
