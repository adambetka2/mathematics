module
public import wave3.homotopy_classes.loop
public import wave3.homotopy_classes.seed
public import wave3.homotopy_classes.two
public import wave3.homotopy_classes.base
@[expose] public section
noncomputable section
namespace Wave3.Classes
open Wave3.FreeTori Real
variable {I : Type} [DecidableEq I] {a b : Space I → ℝ}

lemma coordinate (i : I) : Phase (fun x : Space I => x i) := by
  refine ⟨continuous_apply i,fun j x => ?_⟩
  by_cases h : i = j
  · exact ⟨1,by simp [e,h]⟩
  · exact ⟨0,by simp [e,h]⟩

lemma Phase.add (ha : Phase a) (hb : Phase b) : Phase (fun x => a x + b x) := by
  refine ⟨ha.cont.add hb.cont,fun i x => ?_⟩
  obtain ⟨n,hn⟩ := ha.shift i x
  obtain ⟨m,hm⟩ := hb.shift i x
  exact ⟨n+m,by rw [hn,hm];push_cast;ring⟩

lemma Phase.sub (ha : Phase a) (hb : Phase b) : Phase (fun x => a x - b x) := by
  refine ⟨ha.cont.sub hb.cont,fun i x => ?_⟩
  obtain ⟨n,hn⟩ := ha.shift i x
  obtain ⟨m,hm⟩ := hb.shift i x
  exact ⟨n-m,by rw [hn,hm];push_cast;ring⟩

lemma null_three : Null (frame order3 Tri.F) := by
  have hc : 3 ≤ Fintype.card (Fin 9) := by simp
  have x := coordinate (0 : Fin 3)
  have y := coordinate (1 : Fin 3)
  have z := coordinate (2 : Fin 3)
  have r (i j : Fin 9) (h : i ≠ j) {p : Tri.P → ℝ} (hp : Phase p) :=
    rot_even hc h hp.cont hp.shift
  have d := ((((r 0 1 (by decide) x).mul (r 2 3 (by decide) y)).mul
    (r 4 5 (by decide) (x.add y))).mul (r 6 7 (by decide) (x.sub y))).mul
      (circuit_even hc seed_circuit z rfl)
  refine ⟨Tri.M ![0,0,0],?_⟩
  rw [seed_frame]
  have eq (w : Tri.P) := seed_factor ((2:ℝ) • w)
  simp only [Pi.smul_apply,smul_eq_mul,← mul_add,← mul_sub] at eq
  simp only [eq]
  simpa only [one_mul] using d

lemma null_two : Null (frame order2 FreeTori.Two.F) := by
  have hc : 3 ≤ Fintype.card (Fin 5) := by simp
  have x := coordinate (0 : Fin 2)
  have y := coordinate (1 : Fin 2)
  have d := (rot_even hc (show (0 : Fin 5) ≠ 1 by decide) x.cont x.shift).mul
    ((rot_even hc (show (2 : Fin 5) ≠ 3 by decide) (x.add x).cont (x.add x).shift).mul
      (circuit_even hc Two.circuit y rfl))
  refine ⟨Two.loop 0,?_⟩
  simp only [Two.factor,Pi.smul_apply,smul_eq_mul]
  simpa only [one_mul,← two_mul] using d
end Wave3.Classes
