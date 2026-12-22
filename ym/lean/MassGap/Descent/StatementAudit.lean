import MassGap.Descent

noncomputable section
set_option autoImplicit false
open YMMassGap.Descent YMMassGap.Bending MeasureTheory Filter Topology
open Gromov.Targets

example (S : Spectrum) (r k : ℝ) (hr : 0 < r) (hk : 0 < k) :
    (∃ᶠ l in 𝓝[>] (0:ℝ), ∃ᶠ t in atTop, Current.Block (S.D t) (S.D (t+l)) l r k)
      ↔ r^2 ≤ k*S.edge := Current.Diagnostic.short_blocks_iff_edge S hr hk

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]
  {a g m : ℝ} {N : ℕ} {B M : ℝ}

example (p k : V) (w : ℝ) (ha : a < g) :
    Completion.Inside a g p w k ↔
      a - Real.sqrt ((g-a)^2+‖k-p‖^2) < w ∧ w < g :=
  Completion.exact ha p k w

example (D : Completion.Packet V a g) (ha : 0 < a) (hg : a < g) :
    (g-a)^2+‖D.p‖^2 ≤ a^2 := D.invariant ha hg

example (h : Completion.HasPackets V m g) : g ≤ 2*m := Completion.threshold h

example (J : Jet V) {r w : ℝ} (d : ℝ) (hr : r ≠ 0) (hw : w ≠ 0)
    {f : R 4 → ℝ} {x : R 4} (hf : DifferentiableAt ℝ f x) :
    variation (Helix.X r w d) (Helix.Y (Helix.lift r w f) w) x 1 1 •
      (J.spatial (1/4) - J.spatial (-(1/4))) = (f x) • J.T01 :=
  helical_pair J d hr hw hf

example (v : ℕ → V) (h : ∀ i, ‖v i‖ ≤ B) (k : ∀ i, ‖diff (diff (diff v)) i‖ ≤ M)
    (n : ℕ) : (n:ℝ)^2*‖(v 2 - v 1)-(v 1-v 0)‖ ≤ 4*B + 2*(n:ℝ)^3*M :=
  interpolate h k n

example (j : ℕ) : width j * (window j - window (j+1)) = 2 := spacing j
example : Budget 192 ((1:ℝ)/10^27) 1 := Control.possible
example (hb : Budget N B M) : B < (7/32:ℝ)/(512*(2*Real.pi)^3) :=
  lt_of_not_ge fun h => Control.massless h hb

example (h : ∀ i : Fin 3, 0 < (fun _ : Fin 3 => (1:ℝ)) i) :
    ¬ (∀ i, ∑ j, |Control.triangle i j| * 1 ≤ 3 * 1) :=
  fun q => Control.strict_rows.2 ⟨_,h,q⟩

example {ι κ : Type*} [Fintype κ] (F : ι → κ → ℝ) (J : κ → κ → ℝ)
    (ha : ∀ i j, J i j = -J j i) (x y : ι) :
    (∑ i, ∑ j, J i j * (F x i*F y j - F x j*F y i)) =
      2 * ∑ i, ∑ j, J i j * (F x i * F y j) := Wedge.minor F J ha x y

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace X] (U : Fin 3 → Channel (E →L[ℝ] E) N)
  (Y : ∀ i, Kernel (U i).Y) (Z : ∀ i, Kernel (U i).Z) (L : ∀ i, Signed (Z i))
  (S : Data X) (hb : Budget N B M) (hw : ∀ i, (U i).Translation)
  (hy : ∀ i, (Y i).Rows (M/3)) (ho : S.Observed (fun i => (U i).F)) (ht : S.Reads g)

example (D : Kernel (U 0).Z) (c : ℝ) (hc : 0 ≤ c) (h : D.Rows c) :
    ‖(U 0).D * ((U 0).J.spatial (1/4) - (U 0).J.spatial (-(1/4)))‖ ≤ c :=
  D.bound hc h

include hb hw hy ho in
example (hz : ∀ i, (Z i).Rows (B/9)) :
    ∀ᵐ x ∂S.μ, ¬ (0 < S.E x ∧ S.E x ≤ 1/2 ∧ 0 < S.density x) :=
  S.silent ho (run_of_rows U Y Z hb hw hy hz)

include hb hw hy ho ht in
example (hz : ∀ i, ∀ᶠ n in atTop, (L i).TestAt (B/9) n)
    (hp : Completion.HasPackets V m g) : 1/2 ≤ g ∧ 1/4 ≤ m :=
  signed_scale U Y Z L S hb hw hy hz ho ht hp

include hb hw hy ho ht in
example (h : g < 1/2) : ∃ i, ∃ᶠ n in atTop, ¬ (L i).TestAt (B/9) n :=
  failure U Y Z L S hb hw hy ho ht h

example (k : ℕ) :
    Budget (2*k) (1/(2^54 * ((k:ℝ)+20)^5)) (2^k * (1/(2^54 * ((k:ℝ)+20)^5))) :=
  Infrared.budget k

example (scale : ℕ → ℝ) (W : ∀ k, Fin 3 → Channel (E →L[ℝ] E) (2*k))
    (spec : ℕ → Data X) (pos : ∀ n, 0 < scale n) (law : ∀ n i, (W n i).Translation)
    (link : ∀ n, (spec n).Observed (fun i => (W n i).F))
    (read : ∀ n, (spec n).Reads (g/scale n))
    (left : ∀ i, Tendsto (fun n : ℕ => ((n:ℝ)+20)^5 * ‖(W n i).Y‖ / 2^n) atTop (𝓝 0))
    (right : ∀ i, Tendsto (fun n : ℕ => ((n:ℝ)+20)^5 * ‖(W n i).Z‖) atTop (𝓝 0))
    (packets : Completion.HasPackets V m g) : 0 < g ∧ 0 < m :=
  Infrared.both scale W spec pos law link read left right packets

example (scale : ℕ → ℝ) (W : ∀ k, Fin 3 → Channel (E →L[ℝ] E) (2*k))
    (spec : ℕ → Data X) (pos : ∀ n, 0 < scale n)
    (rate : Tendsto (fun n : ℕ => n * scale n) atTop (𝓝 0))
    (law : ∀ n i, (W n i).Translation)
    (link : ∀ n, (spec n).Observed (fun i => (W n i).F))
    (read : ∀ n, (spec n).Reads (g/scale n))
    (left : ∀ i, Tendsto (fun n : ℕ => ((n:ℝ)+20)^5 * ‖(W n i).Y‖ / 2^n) atTop (𝓝 0))
    (packets : Completion.HasPackets V m g) (P : E →L[ℝ] E)
    (vac : ∀ n i, Infrared.Vacuum P (W n i).D (W n i).Y)
    (tail : ∀ n i, ‖(W n i).D - P‖ ≤ Real.exp (-(m/scale n))) :
    0 < g ↔ ∀ i, Tendsto (fun n : ℕ => ((n:ℝ)+20)^5 * ‖(W n i).Z‖) atTop (𝓝 0) :=
  Infrared.iff_decay W spec pos rate law link read packets left P vac tail
