import ShiftTrack

/-!
# Separated words, exact finite coordinates and locality

A frame is a finite list of integer lifts with strictly ordered
limiting times. Every fixed stencil fits in a strict interior margin.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open YangMills YangMills.Wilson YangMills.Reconstruction MeasureTheory Filter Set Real
open scoped Topology
open YMMassGap.Torus YMMassGap.Shift.Cycle
namespace YMMassGap.Shift.OpenAI.TubeWave

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {B : Maxwell.Reference g}
    {p : ℕ → ℕ} {m n : ℕ} {D : WilsonData B C}

abbrev periodSide (C : WilsonFamily g) (p : ℕ → ℕ) (u : ℕ × ℕ) :=
  C.period (p u.1) * C.denominator u.2

abbrev Config (C : WilsonFamily g) (p : ℕ → ℕ) (u : ℕ × ℕ) :=
  Configuration g (periodSide C p u)

abbrev Signal (C : WilsonFamily g) (p : ℕ → ℕ) :=
  (u : ℕ × ℕ) → Config C p u → ℂ

theorem inner {P : ℕ → Prop} (h : ∀ᶠ N in atTop, P N) :
    ∀ᶠ u in iterated, P u.2 :=
  eventually_curry_iff.mpr (Eventually.of_forall fun _ => h)

theorem large_time (x : Track C) (d : Length C)
    (h : time x.z ∈ Ioo 0 d.unit) (b : ℤ) :
    ∀ᶠ N in atTop, 0 < b + x.grid N timeAxis ∧ b + x.grid N timeAxis < (d.steps N:ℤ) := by
  have t : Tendsto (fun N => C.mesh N * ((b:ℝ) + x.grid N timeAxis)) atTop (𝓝 (time x.z)) := by
    simpa [mul_add,time] using ((mesh_zero C).mul_const (b:ℝ)).add (x.path timeAxis)
  filter_upwards [t.eventually (lt_mem_nhds h.1),t.eventually_lt d.scale h.2] with N a b'
  have r : 0 < (b:ℝ) + x.grid N timeAxis := pos_of_mul_pos_right a (mesh_pos C N).le
  have s := lt_of_mul_lt_mul_left b' (mesh_pos C N).le
  exact ⟨by exact_mod_cast r,by exact_mod_cast s⟩

theorem stencil (D : WilsonData B C) (x : Track C) (v : C.Token) (d : Length C)
    (h : time x.z ∈ Ioo 0 d.unit) (e : EvenPeriods C) :
    ∀ᶠ N in atTop, ∀ a, ∀ [NeZero (half C a N)], Local (d.steps N)
      (fun U : Loop g.image (half C a N) =>
        C.insertion N a v (x.site a N) (decode (twice C e a N) U)) := by
  obtain ⟨s,hs⟩ := D.regular.localSupport v
  have r : ∀ᶠ N in atTop, ∀ z ∈ s, 0 < z timeAxis + x.grid N timeAxis ∧
      z timeAxis + x.grid N timeAxis < (d.steps N:ℤ) :=
    (eventually_all_finite s.finite_toSet).mpr fun z _ => large_time x d h (z timeAxis)
  filter_upwards [r] with N hN
  intro a inst U V eq _
  refine hs N a _ _ _ (fun b hb _ => ?_)
  obtain ⟨z,hz,hb⟩ := Finset.mem_image.mp hb
  obtain ⟨za,zb⟩ := hN z hz
  let j := (z timeAxis + x.grid N timeAxis).toNat
  have hj : j < d.steps N := by unfold j; omega
  have k : b.1 timeAxis = (j:ZMod (periodSide C id (a,N)).val) := by
    rw [← hb,site_add]
    change (↑(z timeAxis) + ↑(x.grid N timeAxis) : ZMod (C.period a * C.denominator N).val) =
      (j:ZMod (C.period a * C.denominator N).val)
    rw [← Int.cast_add,← Int.cast_natCast,Int.toNat_of_nonneg za.le]
  exact decode_eq _ U V _ _ (by rw [row_eq _ _ k]; exact eq j hj)

structure Frame (C : WilsonFamily g) (n : ℕ) where
  x : Fin n → Track C
  order : StrictMono (fun i => time (x i).z)

namespace Frame

variable (f : Frame C n)

def z : Points n := WithLp.toLp 2 (fun i => (f.x i).z)

def Inside (l r : ℝ) := ∀ i, time (f.x i).z ∈ Ioo l r

def Before (k : Frame C m) := ∀ i j, time (f.x i).z < time (k.x j).z

def turn : Frame C n where
  x i := (f.x i.rev).turn
  order := by
    intro i j ij
    simp only [Track.turn,time,WithLp.ofLp_toLp,ite_true]
    exact neg_lt_neg (f.order (Fin.rev_lt_rev.mpr ij))

def later (d : Length C) : Frame C n where
  x i := (f.x i).addTime d
  order := by
    intro i j ij
    simpa [Track.addTime,time] using add_lt_add_left (f.order ij) (clock d.unit timeAxis)

def aside (d : Length C) : Frame C n where
  x i := (f.x i).addSpace d
  order := by
    intro i j ij
    simpa [Track.addSpace,time] using add_lt_add_left (f.order ij) (space (-d.unit) timeAxis)

def append (k : Frame C m) (h : f.Before k) : Frame C (n+m) where
  x := Fin.append f.x k.x
  order := by
    have eq : (fun i => time ((Fin.append f.x k.x) i).z) =
        Fin.append (fun i => time (f.x i).z) (fun j => time (k.x j).z) := by
      funext i
      induction i using Fin.addCases <;> simp
    rw [eq]
    exact append_strict f.order k.order h

def word (p : ℕ → ℕ) (v : Fin n → C.Token) : Signal C p :=
  fun u V => ∏ i, C.insertion u.2 (p u.1) (v i) ((f.x i).site (p u.1) u.2) V

theorem separated : f.z ∈ WilsonFamily.separated n := by
  change Function.Injective f.z.ofLp
  exact fun _ _ e => f.order.injective (congrArg time e)

def term (hp : StrictMono p) (c : ℂ) (v : Fin n → C.Token) : Term C p where
  n := n
  z := f.z
  sep := f.separated
  v := v
  x i N j := (f.x j).site (p i) N
  loc := by
    have h := eventually_all.mpr (fun j => (f.x j).box hp)
    filter_upwards [h] with i hi
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin n => Spacetime)).tendsto _).comp
      (tendsto_pi_nhds.mpr hi)
  coeff := c

theorem word_cont (D : WilsonData B C) (v : Fin n → C.Token) (u : ℕ × ℕ) :
    Continuous (f.word p v u) :=
  continuous_finsetProd _ fun _ _ => D.regular.continuous _ _ _ _

theorem word_local (D : WilsonData B C) (v : Fin n → C.Token) (d : Length C)
    (h : f.Inside 0 d.unit) (e : EvenPeriods C) :
    ∀ᶠ N in atTop, ∀ a, ∀ [NeZero (half C a N)], Local (d.steps N)
      (fun U : Loop g.image (half C a N) =>
        f.word id v (a,N) (decode (twice C e a N) U)) := by
  filter_upwards [eventually_all.mpr (fun i => stencil D (f.x i) (v i) d (h i) e)] with N hN
  intro a inst U V h k
  exact Finset.prod_congr rfl fun i _ => hN i a U V h k

end Frame
end YMMassGap.Shift.OpenAI.TubeWave
