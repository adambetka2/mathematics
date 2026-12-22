module

public import MassGap.Torus.Chain

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Topology Filter
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Torus

structure Action (G : Type) [Group G] [TopologicalSpace G] where
  E : G → ℝ
  cont : Continuous E
  cyc : ∀ a b, E (a*b) = E (b*a)
  inv : ∀ a, E a⁻¹ = E a
  one : E 1 = 0
  link : G → ℝ := fun _ => 0
  link_cont : Continuous link := by exact continuous_const
  link_inv : ∀ a, link a⁻¹ = link a := by exact fun _ => rfl

section Algebra
variable {G : Type} [Group G] {W W' ι ι' : Type}

def hol (u : ι → W → W) (U : W × ι → G) (p : W) (i j : ι) : G :=
  U (p,i) * U (u i p,j) * (U (u j p,i))⁻¹ * (U (p,j))⁻¹

theorem hol_inv (u : ι → W → W) (U : W × ι → G) (p : W) (i j : ι) :
    (hol u U p i j)⁻¹ = hol u U p j i := by
  unfold hol
  group

variable [TopologicalSpace G]

def energy [Fintype W] [Fintype ι] (A : Action G) (u : ι → W → W) (U : W × ι → G) : ℝ :=
  (∑ p, ∑ i, ∑ j, A.E (hol u U p i j)) / 2 + ∑ p, ∑ i, A.link (U (p,i))

theorem energy_congr [Fintype W] [Fintype ι] [Fintype W'] [Fintype ι']
    (A : Action G) {u : ι → W → W} {u' : ι' → W' → W'} (φ : W ≃ W') (σ : ι ≃ ι')
    (h : ∀ i p, φ (u i p) = u' (σ i) (φ p)) (U : W × ι → G) :
    energy A u' (fun l => U (φ.symm l.1, σ.symm l.2)) = energy A u U := by
  unfold energy
  congr 1
  · congr 1
    rw [← φ.sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← σ.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← σ.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    unfold hol
    simp only [← h, Equiv.symm_apply_apply]
  · rw [← φ.sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← σ.sum_comp]
    simp only [Equiv.symm_apply_apply]

end Algebra

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν]

abbrev links (ν : Measure G) (I : Type) [Fintype I] : Measure (I → G) :=
  Measure.pi fun _ : I => ν

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] [TopologicalSpace G] in
theorem hol_one {W ι : Type} (u : ι → W → W) (U : W × ι → G) (p : W) (i : ι) :
    hol u U p i i = 1 := by
  unfold hol
  group

omit [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem energy_cont {W ι : Type} [Fintype W] [Fintype ι] (A : Action G) (u : ι → W → W) :
    Continuous (energy A u) := by
  unfold energy hol
  have := A.cont
  have := A.link_cont
  fun_prop

def part (A : Action G) (ν : Measure G) {W ι : Type} [Fintype W] [Fintype ι]
    (u : ι → W → W) : ℝ :=
  ∫ U, exp (-(energy A u U)) ∂(links ν (W × ι))

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] in

theorem part_congr (A : Action G) {W W' ι ι' : Type} [Fintype W] [Fintype ι]
    [Fintype W'] [Fintype ι'] {u : ι → W → W} {u' : ι' → W' → W'} (φ : W ≃ W') (σ : ι ≃ ι')
    (h : ∀ i p, φ (u i p) = u' (σ i) (φ p)) :
    part A ν u = part A ν u' := by
  have e := (measurePreserving_arrowCongr' (fun _ : W × ι => ν) (fun _ : W' × ι' => ν)
    (φ.prodCongr σ) (MeasurableEquiv.refl G) fun _ => MeasurePreserving.id ν).integral_comp'
    (fun U => exp (-(energy A u' U)))
  unfold part links
  rw [← e]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  exact congrArg (fun r => exp (-r)) (energy_congr A φ σ h U).symm

section Slice
variable {V : Type} [Fintype V] (A : Action G) (s : Fin 3 → V → V)

abbrev Slice (G V : Type) := V × Fin 3 → G
abbrev Verticals (G V : Type) := V → G

def cyl (s : Fin 3 → V → V) (T : ℕ) : Fin 3 ⊕ Unit → V × Fin T → V × Fin T :=
  Sum.elim (fun i p => (s i p.1,p.2)) (fun _ p => (p.1,finRotate T p.2))

def vertical (x y : Slice G V) (g : Verticals G V) : ℝ :=
  ∑ p : V, (∑ i : Fin 3, A.E (x (p,i) * g (s i p) * (y (p,i))⁻¹ * (g p)⁻¹) + A.link (g p))

def stepEnergy (x y : Slice G V) (g : Verticals G V) : ℝ :=
  energy A s x / 2 + vertical A s x y g + energy A s y / 2

def kern (ν : Measure G) (x y : Slice G V) : ℝ :=
  ∫ g, exp (-(stepEnergy A s x y g)) ∂(links ν V)

omit [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem vertical_cont {Y : Type} [TopologicalSpace Y] {x y : Y → Slice G V} {g : Y → Verticals G V}
    (hx : Continuous x) (hy : Continuous y) (hg : Continuous g) :
    Continuous (fun p => vertical A s (x p) (y p) (g p)) := by
  unfold vertical
  refine continuous_finsetSum _ fun p _ => Continuous.add ?_
    (A.link_cont.comp ((continuous_apply p).comp hg))
  refine continuous_finsetSum _ fun i _ => A.cont.comp ?_
  exact ((((continuous_apply (p,i)).comp hx).mul ((continuous_apply (s i p)).comp hg)).mul
    ((continuous_apply (p,i)).comp hy).inv).mul ((continuous_apply p).comp hg).inv

omit [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem step_cont {Y : Type} [TopologicalSpace Y] {x y : Y → Slice G V} {g : Y → Verticals G V}
    (hx : Continuous x) (hy : Continuous y) (hg : Continuous g) :
    Continuous (fun p => stepEnergy A s (x p) (y p) (g p)) :=
  ((((energy_cont A s).comp hx).div_const 2).add (vertical_cont A s hx hy hg)).add
    (((energy_cont A s).comp hy).div_const 2)

theorem kern_cont :
    Continuous (fun p : Slice G V × Slice G V => kern A s ν p.1 p.2) :=
  cp (f := fun (p : Slice G V × Slice G V) (g : Verticals G V) =>
    exp (-(stepEnergy A s p.1 p.2 g)))
    (step_cont A s (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst)
      continuous_snd).neg.rexp

theorem kern_pos [ν.IsOpenPosMeasure] (x y : Slice G V) : 0 < kern A s ν x y :=
  cp_pos (a := 1) (step_cont A s continuous_const continuous_const continuous_id).neg.rexp
    (fun _ => (exp_pos _).le) (exp_pos _)

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in

theorem vertical_reverse (x y : Slice G V) (g : Verticals G V) :
    vertical A s x y (fun p => (g p)⁻¹) = vertical A s y x g := by
  unfold vertical
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [A.link_inv]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← A.inv, A.cyc (y (p,i) * g (s i p) * (x (p,i))⁻¹)]
  congr 1
  group

omit [CompactSpace G] in
theorem kern_sym [ν.IsInvInvariant] (x y : Slice G V) : kern A s ν x y = kern A s ν y x := by
  have m : MeasurePreserving (fun (g : Verticals G V) p => (g p)⁻¹) (links ν V) (links ν V) :=
    measurePreserving_pi _ _ fun _ => Measure.measurePreserving_inv ν
  have c : Continuous (fun g : Verticals G V => exp (-(stepEnergy A s x y g))) :=
    (step_cont A s continuous_const continuous_const continuous_id).neg.rexp
  unfold kern
  conv_lhs => rw [← m.map_eq, integral_map m.measurable.aemeasurable c.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  dsimp only
  unfold stepEnergy
  rw [vertical_reverse]
  congr 2
  ring

def assemble {T : ℕ} (q : (Fin T → Slice G V) × (Fin T → Verticals G V)) :
    (V × Fin T) × (Fin 3 ⊕ Unit) → G :=
  fun l => Sum.elim (fun i => q.1 l.1.2 (l.1.1,i)) (fun _ => q.2 l.1.2 l.1.1) l.2

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [BorelSpace G] [Fintype V] [MeasurableSpace G] in
theorem assemble_cont {T : ℕ} : Continuous (assemble (G := G) (V := V) (T := T)) := by
  refine continuous_pi fun l => ?_
  obtain ⟨⟨p,t⟩,d⟩ := l
  rcases d with i|⟨⟩
  · exact (continuous_apply (p,i)).comp ((continuous_apply t).comp continuous_fst)
  · exact (continuous_apply p).comp ((continuous_apply t).comp continuous_snd)

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [BorelSpace G] [TopologicalSpace G] in
theorem assemble_measure {T : ℕ} :
    MeasurePreserving (assemble (G := G) (V := V) (T := T))
      ((Measure.pi fun _ : Fin T => links ν (V × Fin 3)).prod
        (Measure.pi fun _ : Fin T => links ν V)) (links ν _) := by
  have hm : Measurable (assemble (G := G) (V := V) (T := T)) := by
    refine measurable_pi_iff.mpr fun l => ?_
    obtain ⟨⟨p,t⟩,d⟩ := l
    rcases d with i|⟨⟩
    · exact (measurable_pi_apply (p,i)).comp ((measurable_pi_apply t).comp measurable_fst)
    · exact (measurable_pi_apply p).comp ((measurable_pi_apply t).comp measurable_snd)
  refine ⟨hm,(Measure.pi_eq fun S hS => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hS)]
  have pre : assemble (G := G) (V := V) (T := T) ⁻¹' univ.pi S =
      (univ.pi fun t : Fin T => univ.pi fun e : V × Fin 3 => S ((e.1,t),.inl e.2)) ×ˢ
      (univ.pi fun t : Fin T => univ.pi fun p : V => S ((p,t),.inr ())) := by
    ext q
    simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, mem_prod]
    constructor
    · exact fun h => ⟨fun t e => h ((e.1,t),.inl e.2),fun t p => h ((p,t),.inr ())⟩
    · rintro ⟨h₁,h₂⟩ ⟨⟨p,t⟩,i|⟨⟩⟩
      · exact h₁ t (p,i)
      · exact h₂ t p
  rw [pre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  simp only [Measure.pi_pi]
  rw [Fintype.prod_prod_type]
  simp only [Fintype.prod_sum_type, Finset.univ_unique, Finset.prod_singleton,
    Finset.prod_mul_distrib, Fintype.prod_prod_type]
  congr 1
  · exact Finset.prod_comm
  · exact Finset.prod_comm

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in

theorem assemble_energy {T : ℕ} (x : Fin T → Slice G V) (g : Fin T → Verticals G V) :
    energy A (cyl s T) (assemble (x,g)) =
      ∑ t, stepEnergy A s (x t) (x (finRotate T t)) (g t) := by
  have back (p : V) (t : Fin T) (i : Fin 3) :
      A.E (hol (cyl s T) (assemble (x,g)) (p,t) (.inr ()) (.inl i)) =
      A.E (hol (cyl s T) (assemble (x,g)) (p,t) (.inl i) (.inr ())) := by
    rw [← hol_inv, A.inv]
  have turn : (∑ t, energy A s (x (finRotate T t))) = ∑ t, energy A s (x t) :=
    Equiv.sum_comp (finRotate T) fun t => energy A s (x t)
  have all : (∑ t, stepEnergy A s (x t) (x (finRotate T t)) (g t)) =
      (∑ t, energy A s (x t)) + ∑ t, vertical A s (x t) (x (finRotate T t)) (g t) := by
    unfold stepEnergy
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, turn]
    ring
  rw [all]
  unfold energy
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, hol_one, A.one,
    add_zero, Finset.sum_add_distrib, PUnit.default_eq_unit, back]
  have hs : (∑ t : Fin T, (∑ p, ∑ i, ∑ j, A.E (hol s (x t) p i j)) / 2) =
      (∑ p : V, ∑ t : Fin T, ∑ i : Fin 3, ∑ j : Fin 3,
        A.E (hol (cyl s T) (assemble (x,g)) (p,t) (.inl i) (.inl j))) / 2 := by
    rw [← Finset.sum_div, Finset.sum_comm]
    rfl
  have hl : (∑ t : Fin T, ∑ p : V, ∑ i : Fin 3, A.link (x t (p,i))) =
      ∑ p : V, ∑ t : Fin T, ∑ i : Fin 3, A.link (assemble (x,g) ((p,t),.inl i)) := by
    rw [Finset.sum_comm]
    rfl
  have hv : (∑ t : Fin T, vertical A s (x t) (x (finRotate T t)) (g t)) =
      (∑ p : V, ∑ t : Fin T, ∑ i : Fin 3,
        A.E (hol (cyl s T) (assemble (x,g)) (p,t) (.inl i) (.inr ()))) +
      ∑ p : V, ∑ t : Fin T, A.link (assemble (x,g) ((p,t),.inr ())) := by
    unfold vertical
    simp only [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      rfl
    · rw [Finset.sum_comm]
      rfl
  rw [hs,hl,hv]
  ring

theorem part_circle (T : ℕ) :
    part A ν (cyl s T) = circle (links ν (V × Fin 3)) (kern A s ν) T := by
  have ec : Continuous (fun U => exp (-(energy A (cyl s T) U))) :=
    (energy_cont A (cyl s T)).neg.rexp
  have m := assemble_measure (ν := ν) (V := V) (T := T)
  unfold part
  rw [← m.map_eq, integral_map m.measurable.aemeasurable ec.aestronglyMeasurable,
    integral_prod (fun q => exp (-(energy A (cyl s T) (assemble q)))) (ci (ec.comp assemble_cont))]
  unfold circle
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  simp_rw [assemble_energy, ← Finset.sum_neg_distrib, exp_sum]
  exact integral_fintype_prod_eq_prod (μ := fun _ : Fin T => links ν V)
    (fun t g => exp (-(stepEnergy A s (x t) (x (finRotate T t)) g)))

end Slice
end YMMassGap.Torus
