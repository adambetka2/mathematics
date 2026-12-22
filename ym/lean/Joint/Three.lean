import Plaquette

noncomputable section
set_option autoImplicit false
open Finset
namespace YM.Three
open Exterior Newton Gap

inductive Letter where
  | f | s | a
open Letter

def price : Letter → ℝ
  | f => 8/3
  | s => 14/3
  | a => 9/2

def dim : Letter → ℕ
  | f => 3
  | s => 6
  | a => 8

def triple : Letter → ℕ
  | f => 8
  | s => 20
  | a => 18

def row : Letter → Letter → List (ℕ × ℕ)
  | f,f => [(6,20),(3,8),(8,18),(1,0)]
  | f,s | s,f => [(10,36),(8,18),(15,32),(3,8)]
  | f,a | a,f => [(15,32),(6,20),(3,8),(15,32),(6,20),(3,8)]
  | s,s => [(15,56),(15,32),(6,20),(27,48),(8,18),(1,0)]
  | s,a | a,s => [(24,50),(15,32),(6,20),(3,8),(24,50),(15,32),(6,20),(3,8)]
  | a,a => [(27,48),(10,36),(10,36),(8,18),(8,18),(1,0),
            (27,48),(10,36),(10,36),(8,18),(8,18),(1,0)]

def cost (x y : Letter) (z : ℕ × ℕ) : ℝ :=
  (z.1:ℝ)*|((triple x:ℝ)+triple y-z.2)/6|/(2*dim x*dim y)

def total (x y : Letter) : ℝ := ((row x y).map (cost x y)).sum
def low (x y : Letter) : ℝ :=
  ((row x y).map (fun z => if z.1 ≤ 3 then cost x y z else 0)).sum

theorem table (x y : Letter) :
    ((row x y).map Prod.fst).sum = 2*dim x*dim y ∧
    2*low x y ≤ total x y ∧ total x y ≤ K 3*price x*price y := by
  cases x <;> cases y <;>
    norm_num [row,dim,low,total,cost,price,triple,K,g]

theorem least (x : Letter) {p : ℝ} (h : total f x ≤ K 3*price f*p) : price x ≤ p := by
  cases x <;> norm_num [total,cost,row,dim,price,triple,K,g] at * <;> linarith

theorem compression {ι κ : Type} [Fintype ι] [Fintype κ]
    (x : ι → Letter) (y : κ → Letter) {h : ℝ}
    (ht : h ≤ ∑ i, ∑ j, total (x i) (y j)) :
    h ≤ K 3*(∑ i, price (x i))*(∑ j, price (y j)) := by
  have hp (u : Letter) : 0 ≤ price u := by cases u <;> norm_num [price]
  exact Colors.compression (by norm_num) (fun i => price (x i)) (fun j => price (y j))
    (fun i j => total (x i) (y j)) (fun i => hp _) (fun j => hp _)
    le_rfl le_rfl ht (fun i j => (table _ _).2.2)

def fee (i j k : ℝ) := 8/3*i + 14/3*j + 9/2*k
def energy (a b : ℝ) := 2/3*(a^2+b^2+a*b + 3*a + 3*b)

theorem cheaper {i j k : ℕ} :
    fee i j k ≤ energy (i+2*j+(k:ℝ)) k := by
  have hi : (i:ℝ) ≤ (i:ℝ)^2 := by exact_mod_cast (show i ≤ i^2 by nlinarith)
  have hj : (j:ℝ) ≤ (j:ℝ)^2 := by exact_mod_cast (show j ≤ j^2 by nlinarith)
  have hk : (k:ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast (show k ≤ k^2 by nlinarith)
  unfold fee energy
  nlinarith [show (0:ℝ) ≤ i by positivity, show (0:ℝ) ≤ j by positivity,
    show (0:ℝ) ≤ k by positivity]

theorem payment {c w r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) (x y : Letter)
    (hc : 0 ≤ c) (hw : w ≤ c*(low x y + (1-r)*(total x y-low x y))) :
    w ≤ c*((1-r/2)*(K 3*price x*price y)) := by
  obtain ⟨_,hl,ht⟩ := table x y
  apply hw.trans
  apply mul_le_mul_of_nonneg_left _ hc
  refine le_trans (b:=(1-r/2)*total x y) ?_ (mul_le_mul_of_nonneg_left ht (by linarith))
  nlinarith only [mul_le_mul_of_nonneg_left hl hr]

theorem output_discount {d n p e : ℝ} (hd : 1 ≤ d) (hn : n ≤ 4*d)
    (hp : p+2/3 ≤ 8/3*n) (he : 8/3*n+2/3 ≤ e) (h : 0 < e) :
    p/e ≤ 1-2/(16*d+1) := by
  rw [div_le_iff₀ h]
  have hh : 0 < 16*d+1 := by linarith
  have hr : 0 ≤ 1-2/(16*d+1) := by rw [sub_nonneg,div_le_iff₀ hh]; linarith
  refine le_trans (b:=(1-2/(16*d+1))*(8/3*n+2/3)) ?_ (mul_le_mul_of_nonneg_left he hr)
  rw [sub_mul,one_mul,le_sub_comm,div_mul_eq_mul_div,div_le_iff₀ hh]
  nlinarith only [hn,mul_le_mul_of_nonneg_right hp hh.le]

theorem expensive {i j k : ℕ} (h : 1 ≤ j+k) :
    fee i j k + 2/3 ≤ 8/3*((i:ℝ)+2*j+2*k) ∧
    8/3*((i:ℝ)+2*j+2*k)+2/3 ≤ energy (i+2*j+(k:ℝ)) k := by
  have hi : (i:ℝ) ≤ (i:ℝ)^2 := by exact_mod_cast (show i ≤ i^2 by nlinarith)
  have hj : (j:ℝ) ≤ (j:ℝ)^2 := by exact_mod_cast (show j ≤ j^2 by nlinarith)
  have hk : (k:ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast (show k ≤ k^2 by nlinarith)
  have ha : 1 ≤ (j:ℝ)+k := by exact_mod_cast h
  have hh : (0:ℝ) ≤ j := by positivity
  have hh' : (0:ℝ) ≤ k := by positivity
  unfold fee energy
  constructor <;> nlinarith [show (0:ℝ) ≤ i by positivity]

def same : ℝ := 2*((1-1/3)*6^2*(price s/(20/3)) + (1+1/3)*3^2 +
    8^2/3*(price a/6))
def near : ℝ := 81/2*(4/9*(1+(16+price s)/(16+20/3)) +
    8/27*(1+(16+price a)/(16+6)))
def seed : ℝ := 821223/119680

theorem ledger :
    same = 448/5 ∧ near = 10770/187 ∧
    (same+12*near)/(4*cas 3 1)^2 = seed ∧ seed < Plaquette.ratio 3*K 3*9^2 := by
  norm_num [same,near,price,cas,seed,Plaquette.ratio,K,g]

def mass (b : ℝ) : ℝ := 9*b+seed*b^2
def err (b : ℝ) : ℝ := K 3*(2*(1-1/49)*(9*b)*(seed*b^2) + (1-1/65)*(seed*b^2)^2)
def D (b : ℝ) : ℝ := (1-2*K 3*mass b)^2-4*K 3*err b
def R (b : ℝ) : ℝ := (1-2*K 3*mass b - Real.sqrt (D b))/(2*K 3)

theorem constants :
    0 < 1-2*K 3*mass (2812/10000) ∧
    (6/1000:ℝ)^2 < D (2812/10000) ∧
    (637/10000:ℝ)^2 < D (28/100) ∧ (3245/10000:ℝ)^2 < D (1/4) := by
  norm_num [D,err,mass,seed,K,g]

theorem monotone {b x : ℝ} (hb : 0 ≤ b) (hx : b ≤ x) (h : 0 < 1-2*K 3*mass x) :
    0 < 1-2*K 3*mass b ∧ D x ≤ D b := by
  have hk := (Colors.scale (N:=3) (by norm_num)).1
  have hh : mass b ≤ mass x := by unfold mass seed; gcongr
  have he : err b ≤ err x := by
    have hut : 0 < 1 - (1:ℝ)/49 := by norm_num
    have huu : 0 < 1 - (1:ℝ)/65 := by norm_num
    have hx0 := hb.trans hx
    unfold err seed
    gcongr
  have ht : 1-2*K 3*mass x ≤ 1-2*K 3*mass b := by gcongr
  exact ⟨h.trans_le ht,sub_le_sub (pow_le_pow_left₀ h.le ht 2)
    (mul_le_mul_of_nonneg_left he (by positivity))⟩

theorem rates {b : ℝ} (hb : 0 ≤ b) :
    (b ≤ 2812/10000 → 64/1000 < 4*cas 3 1*Real.sqrt (D b)) ∧
    (b ≤ 28/100 → 679/1000 < 4*cas 3 1*Real.sqrt (D b)) ∧
    (b ≤ 1/4 → 346/100 < 4*cas 3 1*Real.sqrt (D b)) := by
  have h (x : ℝ) (hx : x ≤ 2812/10000) (h₀ : 0 ≤ x) := (monotone h₀ hx constants.1).1
  unfold cas
  refine ⟨fun hu => ?_,fun hu => ?_,fun hu => ?_⟩
  · have hh := constants.2.1.trans_le (monotone hb hu constants.1).2
    linarith only [(Real.lt_sqrt (by norm_num)).mpr hh]
  · have hh := constants.2.2.1.trans_le (monotone hb hu (h _ (by norm_num) (by norm_num))).2
    linarith only [(Real.lt_sqrt (by norm_num)).mpr hh]
  · have hh := constants.2.2.2.trans_le (monotone hb hu (h _ (by norm_num) (by norm_num))).2
    linarith only [(Real.lt_sqrt (by norm_num)).mpr hh]

theorem radius {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 2812/10000) :
    0 ≤ R b ∧ err b+2*K 3*mass b*R b+K 3*R b^2 = R b ∧
    2*K 3*mass b+2*K 3*R b < 1 := by
  obtain ⟨h,h₁⟩ := monotone hb hu constants.1
  have hd : 0 < D b := by linarith only [constants.2.1,h₁]
  have hk := (Colors.scale (N:=3) (by norm_num)).1
  have hp := Real.sqrt_pos.mpr hd
  have he := Real.sq_sqrt hd.le
  have ha : 0 ≤ err b := by
    have hut : 0 < 1 - (1:ℝ)/49 := by norm_num
    have huu : 0 < 1 - (1:ℝ)/65 := by norm_num
    unfold err seed
    positivity
  have hs : Real.sqrt (D b) ≤ 1-2*K 3*mass b := by
    apply (Real.sqrt_le_left h.le).mpr
    exact sub_le_self _ (by positivity)
  have hh : D b = (1-2*K 3*mass b)^2-4*K 3*err b := rfl
  unfold R
  refine ⟨div_nonneg (by linarith) (by positivity),?_,?_⟩
  · field_simp
    linarith only [he,hh]
  · field_simp
    linarith only [hp]

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem sectors (B : X →ₗ[ℝ] X →ₗ[ℝ] X) (C : X →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (v : X) {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 2812/10000) (hv : ‖v‖ ≤ 9*b)
    (quad : ∀ x y, ‖B x y‖ ≤ K 3*‖x‖*‖y‖)
    (mix : ∀ x y, ‖C x y‖ ≤ K 3*‖x‖*‖y‖)
    (hs : B v (B v v) = B (B v v) v) (hq : ‖B v v‖ ≤ seed*b^2)
    (hc : ‖B v (B v v)‖ ≤ (1-1/49)*K 3*(9*b)*(seed*b^2))
    (hf : ‖B (B v v) (B v v)‖ ≤ (1-1/65)*K 3*(seed*b^2)^2) :
    ∃ z, v+B z z = z ∧ ‖z-(v+B v v)‖ ≤ R b ∧
      ∀ (lam G : ℝ) (f y : Y), 0 ≤ lam → 0 < G → y ≠ 0 →
      G*‖f‖ ≤ ‖y‖ → drift C z y = lam • f →
      G*Real.sqrt (D b) ≤ lam := by
  let w := v+B v v
  have hk := (Colors.scale (N:=3) (by norm_num)).1
  obtain ⟨h0,h1,h2⟩ := radius hb hu
  have hw : ‖w‖ ≤ mass b := (norm_add_le _ _).trans (add_le_add hv hq)
  have he : ‖residual B v w‖ ≤ err b := by
    have hh : residual B v w =
        B v (B v v) + B (B v v) v + B (B v v) (B v v) := by
      simp only [Newton.residual,w,map_add,LinearMap.add_apply]
      abel
    rw [hh,← hs]
    have hn := (norm_add_le (B v (B v v)+B v (B v v)) (B (B v v) (B v v))).trans
      (add_le_add (norm_add_le _ _) hf)
    exact hn.trans (by unfold err;linarith only [hc])
  have ht (x : X) : ‖x - (LinearMap.id : X →ₗ[ℝ] X) (linear B w x)‖ ≤
      2*K 3*mass b*‖x‖ := by
    simp only [LinearMap.id_apply,linear,sub_sub_cancel]
    refine (norm_add_le _ _).trans ?_
    linarith only [quad w x,quad x w,mul_le_mul_of_nonneg_right hw
      (show 0 ≤ K 3*‖x‖ by positivity)]
  have hm := (norm_nonneg _).trans hw
  obtain ⟨z,hz,hf'⟩ := solve B LinearMap.id v w hk.le (by positivity) h0 (fun _ _ h => h)
    he ht quad h1.le h2
  refine ⟨z,hf',hz,?_⟩
  intro lam G f y hlam hG hy hg heig
  have hw' : ‖z‖ ≤ mass b+R b := by linarith only [hz,hw,norm_sub_norm_le z w]
  have h := direct C z hk.le hlam hG mix hw' hy hg heig
  have hh : 2*K 3*(mass b + R b) = 1-Real.sqrt (D b) := by
    unfold R
    field_simp
    ring
  rw [hh] at h
  linarith only [h]

end YM.Three

#print axioms YM.Three.table
#print axioms YM.Three.least
#print axioms YM.Three.compression
#print axioms YM.Three.cheaper
#print axioms YM.Three.payment
#print axioms YM.Three.output_discount
#print axioms YM.Three.expensive
#print axioms YM.Three.ledger
#print axioms YM.Three.constants
#print axioms YM.Three.monotone
#print axioms YM.Three.rates
#print axioms YM.Three.radius
#print axioms YM.Three.sectors
