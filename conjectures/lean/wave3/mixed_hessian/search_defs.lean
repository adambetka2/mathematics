module
public import wave3.mixed_hessian.statement

@[expose] public section
namespace Wave3.MixedHessian

def col : Block ≃ Fin 3 × Fin 3 := finSumFinEquiv.trans (finProdFinEquiv (m := 3) (n := 3)).symm

def p (i : Fin 5) (j : Fin 3) : ℤ := match i.val,j.val with
  | 0,1 => -2
  | 0,2 => 1
  | 1,0 => 2
  | 1,1 => 2
  | 1,2 => 2
  | 2,0 => 2
  | 2,1 => 2
  | 2,2 => 1
  | 3,0 => 2
  | 3,1 => -1
  | 3,2 => -1
  | _,_ => 0

def q (i : Fin 5) (j : Fin 3) : ℤ := match i.val,j.val with
  | 0,0 => -2
  | 0,2 => 2
  | 1,1 => -1
  | 1,2 => 2
  | 2,0 => -2
  | 3,0 => -2
  | 3,1 => 2
  | 3,2 => 1
  | _,_ => 0

def h (i : Fin 4) (j : Fin 3) : ℤ := match i.val,j.val with
  | 0,1 => 1
  | 1,0 => 1
  | 1,1 => -1
  | 2,0 => 1
  | 3,0 => 1
  | 3,1 => 1
  | _,_ => 0

def a (i : Fin 5) (j : Fin 4) : ℤ := match i.val,j.val with
  | 0,0 => -617
  | 0,1 => -3363
  | 0,2 => 663
  | 0,3 => -151
  | 1,0 => -11
  | 1,1 => -42
  | 1,2 => 182
  | 1,3 => -21
  | 2,0 => -1692
  | 2,1 => -516
  | 2,2 => 1672
  | 2,3 => 78
  | 3,0 => -409
  | 3,1 => -1663
  | 3,2 => 632
  | 3,3 => 293
  | 4,0 => 9
  | 4,1 => 97
  | 4,2 => 3363
  | 4,3 => 6
  | _,_ => 0

def b (i : Fin 5) (j : Fin 4) : ℤ := match i.val,j.val with
  | 0,0 => 750
  | 0,1 => -2541
  | 0,2 => -1106
  | 0,3 => 121
  | 1,0 => 14
  | 1,1 => -117
  | 1,2 => -3363
  | 1,3 => 2
  | 2,0 => 3363
  | 2,1 => 2223
  | 2,2 => 1027
  | 2,3 => -334
  | 3,0 => -395
  | 3,1 => 1377
  | 3,2 => -3363
  | 3,3 => -347
  | 4,0 => -5
  | 4,1 => -90
  | 4,2 => -42
  | 4,3 => -11
  | _,_ => 0

def c (i : Fin 5) (j : Fin 4) : ℤ := match i.val,j.val with
  | 0,0 => -167
  | 0,1 => 388
  | 0,3 => -54
  | 1,0 => -3
  | 1,1 => 13
  | 2,0 => 794
  | 2,1 => -56
  | 2,2 => 514
  | 2,3 => -177
  | 3,0 => 13
  | 3,1 => -98
  | 3,3 => -251
  | _,_ => 0

def d (i : Fin 5) (j : Fin 4) : ℤ := match i.val,j.val with
  | 0,0 => 35
  | 0,1 => -414
  | 0,2 => 1
  | 0,3 => -14
  | 1,0 => 4
  | 1,1 => 14
  | 1,3 => -3
  | 2,0 => 708
  | 2,1 => -65
  | 2,2 => -892
  | 2,3 => -162
  | 3,0 => 18
  | 3,1 => -60
  | 3,2 => -1
  | 3,3 => -70
  | _,_ => 0

noncomputable section
def theta (l : Fin 4) (t s : ℝ) : ℝ := h l 0*t + h l 1*s

def upper (i : Fin 4) (j k : Fin 3) : ℝ := (p i.castSucc j:ℝ) * q i.castSucc k

def lower (i : Fin 5) (t s : ℝ) (j k : Fin 3) : ℝ :=
  ∑ l : Fin 4,
    ((a i l * Real.cos (theta l t s) + b i l * Real.sin (theta l t s)) *
      ((p i j:ℝ)*q i k + (h l j:ℝ)*h l k) +
    (c i l * Real.cos (theta l t s) + d i l * Real.sin (theta l t s)) *
      ((p i j:ℝ)*h l k + (h l j:ℝ)*q i k))

def leading (t s : ℝ) : Matrix Block Block ℝ :=
  Matrix.of fun i j => Sum.elim (fun r => upper r (col j).1 (col j).2)
    (fun r => lower r t s (col j).1 (col j).2) i
end
end Wave3.MixedHessian
