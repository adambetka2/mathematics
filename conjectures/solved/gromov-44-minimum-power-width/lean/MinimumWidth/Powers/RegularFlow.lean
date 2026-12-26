module

public import MinimumWidth.Powers.Dynamics

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Width.Powers

open PowerSeries Wave3.Width.CK

variable {p : ℕ}

lemma Good.nat (n : ℕ) : Good (n : Curve) := by simpa using Good.const n

lemma Good.pair {a b v : Vec p Curve} (ha : ∀ i, Good (a i)) (hb : ∀ i, Good (b i))
    (hv : ∀ i, Good (v i)) (j k : ℕ) : Good (pair a b j k v) :=
  Good.sum fun i => (((ha i).pow _).mul ((hb i).pow _)).mul (hv i)

lemma Seed.good_pair (m : Seed p) (j k : ℕ) :
    Good (pair m.a m.b j k (derivative ∘ m.b)) ∧
    Good (derivative (pair m.a m.b j k (derivative ∘ m.b))) := by
  have ha (i) := (m.prep_a i).1
  have hb (i) := (m.prep_b i).1
  refine ⟨Good.pair ha hb (fun i => (m.prep_b i).2.1) j k,?_⟩
  rw [diff_pair]
  exact ((Good.nat j).mul (Good.pair ha hb (fun i =>
    (m.prep_a i).2.1.mul (m.prep_b i).2.1) _ _)).add
    ((Good.nat k).mul (Good.pair ha hb (fun i => (m.prep_b i).2.1.mul (m.prep_b i).2.1) _ _))
    |>.add (Good.pair ha hb (fun i => (m.prep_b i).2.2) _ _)

namespace Regular

variable {ι : Type} {h : ι → Curve}

lemma speed : Regular h (fun _ => speed) := one.sub (var.pow 2)
lemma growth (p : ℕ) : Regular h (fun _ => growth p) := (scalar _).mul var
lemma slope : Regular h (fun _ => Ds Powers.speed) := by
  have hh : Ds Powers.speed = 0 - (z*1+z*1) := by
    rw [Powers.speed, pow_two, map_sub, Derivation.map_one_eq_zero, Derivation.leibniz,
      Ds_z, smul_eq_mul]
  rw [hh]
  exact zero.sub ((var.mul one).add (var.mul one))

lemma scale (p : ℕ) : Regular h (fun _ => Ds (Powers.growth p)) := by
  have hh : Ds (Powers.growth p) = real ((p : ℝ)⁻¹) := by simp [Powers.growth, Derivation.leibniz]
  rw [hh]
  exact scalar _

lemma invNat (j : ℕ) : Regular h (fun _ => Powers.invNat j) := scalar _

end Regular

namespace Evolution

variable (m : Seed p)

lemma good_input (i : Inputs (Id p)) : Good (firstBase (init m) i) := by
  rcases i with ⟨d,j,i⟩
  rcases j with _|j
  · cases d
    · exact (m.prep_a i).1
    exact (m.prep_a i).2.1
  cases j
  · cases d
    · exact (m.prep_b i).1
    exact (m.prep_b i).2.1
  cases d
  · exact (m.good_pair i.val _).1
  exact (m.good_pair i.val _).2

abbrev R (y : Data p → Sheet) := Regular (firstBase (init m)) y

lemma ra (i) : R m (fun y => a y i) :=
  Regular.coord (false,none,i) (good_input m _)

lemma rb (i) : R m (fun y => b y i) :=
  Regular.coord (false,some false,i) (good_input m _)

lemma rda (i) : R m (fun y => da y i) :=
  Regular.coord (true,none,i) (good_input m _)

lemma rdb (i) : R m (fun y => db y i) :=
  Regular.coord (true,some false,i) (good_input m _)

lemma rw_val (j) : R m (fun y => w y j) := by
  unfold w
  split
  · exact Regular.coord _ (good_input m _)
  exact Regular.zero

lemma rdw (j) : R m (fun y => dw y j) := by
  unfold dw
  split
  · exact Regular.coord _ (good_input m _)
  exact Regular.zero

lemma rlift (i) : R m (fun y => lifted y i) :=
  (Regular.speed.mul (rda m i)).add ((Regular.growth p).mul (ra m i))

lemma rtail (j k l : ℕ) :
    R m (fun y => sourceTail (a y) (b y) (da y) (db y) j k (dw y l)) := by
  have hs : R m (fun y => pair (a y) (b y) (j-1) k (fun i => da y i * da y i)) :=
    Regular.pair (ra m) (rb m) _ _ (fun i => (rda m i).mul (rda m i))
  have h₁ := (((Regular.invNat (j+1)).mul (Regular.nat k)).mul (rdw m l)).neg
  exact (((Regular.speed.mul (h₁.sub ((Regular.nat j).mul hs))).add
    ((Regular.slope.add (Regular.growth p)).mul (Regular.pair (ra m) (rb m) j k (rda m)))).add
    ((Regular.scale p).mul (Regular.moment (ra m) (rb m) (j+1) k))).add
    (((Regular.nat k).mul (Regular.growth p)).mul
      (Regular.pair (ra m) (rb m) (j+1) (k-1) (rdb m)))

lemma rforce (i) : R m (fun y => force m y i) := by
  unfold force
  split
  · exact ((Regular.scalar _).mul (rtail m _ _ _)).neg
  exact (((Regular.invNat _).mul (Regular.nat _)).mul
    (Regular.pair (ra m) (rb m) _ _ (rlift m))).neg

lemma rmatrix (i j) : R m (fun y => matrix m y i j) :=
  Regular.board (ra m) (rb m)
    (fun l => (Regular.scalar _).mul (((rb m l).pow _).mul (rdb m l))) i j

lemma rx (i) : R m (fun y => x m y i) :=
  Regular.linear (M := matrix m) (b := force m) (rmatrix m) (rforce m) m.good
    (fun _ hy => initial_matrix m hy) i

lemma rexcess : R m (excess m) :=
  (Regular.nat p).mul (Regular.pair (ra m) (rb m) _ _ (rx m))

lemma rshear : R m (shear m) := ((Regular.scalar _).mul (rexcess m).flat).neg

lemma radjust : R m (adjust m) :=
  (((Regular.invNat p).mul (Regular.scalar _)).mul (rexcess m).shift).neg

lemma rsource (j k : ℕ) :
    R m (fun y => source (a y) (b y) (da y) (db y) (x m y) j k (dw y (j+1))) :=
  ((Regular.nat j).mul (Regular.pair (ra m) (rb m) (j-1) k
    (fun i => (rdb m i).mul (rx m i)))).add (rtail m j k (j+1))

lemma rcoefficient (j : ℕ) : R m (fun y => coefficient p j (adjust m y) (shear m y)) :=
  ((Regular.nat j).mul (radjust m)).add ((rshear m).mul
    (Regular.slope.add ((Regular.nat p).mul (Regular.growth p))))

lemma rvelocity (i : Id p) : R m (fun y => velocity m y i) := by
  have h := (rshear m).mul Regular.speed
  rcases i with ⟨_|b,i⟩
  · exact ((rx m i).add (((radjust m).add ((rshear m).mul (Regular.growth p))).mul
      (ra m i))).add (h.mul (rda m i))
  cases b
  · exact ((rlift m i).add (((rshear m).mul (Regular.growth p)).mul (rb m i))).add (h.mul (rdb m i))
  exact ((rsource m _ _).add ((rcoefficient m _).mul (rw_val m _))).add (h.mul (rdw m _))

lemma robservation (i : Inputs (Slots p)) : R m (fun y => observation m y i) := by
  rcases i with ⟨b,i⟩
  cases b
  · exact (ra m i).add ((rshear m).mul (rb m i))
  exact rb m i

end Evolution

end Wave3.Width.Powers
end
