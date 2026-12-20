module
public import wave3.local_embedding.check
@[expose] public section
noncomputable section
namespace Wave3.Long
open Matrix
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def middle : Mat 10 6 ℤ :=
  Matrix.of ![![85, 13, 504, -11, 48, 24],
  ![37, -11, 48, -11, 24, 0],
  ![-11, 37, 24, -11, 0, 48],
  ![48, 24, 456, 0, 24, 24],
  ![13, -11, 24, 85, 504, 48],
  ![-11, -11, 0, 37, 48, 24],
  ![24, 0, 24, 48, 456, 24],
  ![-11, 85, 48, 13, 24, 504],
  ![0, 48, 24, 24, 24, 456],
  ![24, 24, 432, 24, 432, 432]]

def incl : Mat 10 6 ℤ :=
  Matrix.of ![![0, 0, 0, 0, 0, 0],
  ![1, 0, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0],
  ![0, 0, 0, 0, 1, 0],
  ![0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 1],
  ![0, 0, 0, 0, 0, 0]]

def diagIncl : Mat 10 4 ℤ :=
  Matrix.of ![![1, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 1, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 1, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 1]]

def right : Mat 21 20 ℤ :=
  Matrix.of ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![165, -440, -132, -253, 99, -253, 0, 0, 253, -121, 0, 0, -66, 0, 0, 0, 0, 0, 0, 0],
  ![1056, -781, -1089, 253, -99, 253, 0, 0, -253, 121, 0, 0, 66, 0, 0, 0, 0, 0, 0, 0],
  ![165, 374, -132, 154, 99, 154, 0, 0, -154, 286, 0, 0, -66, 0, 0, 0, 0, 0, 0, 0],
  ![528, -187, 66, -77, 561, -77, 0, 0, 77, -143, 0, 0, 33, 0, 0, 0, 0, 0, 0, 0],
  ![0, 407, 0, -407, 0, -407, 0, 0, 407, 814, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![-555, 962, 444, 1369, -333, 1813, 555, -333, 407, -1073, 444, 0, 222, -222, 0, 0, 0, 0, 0, 0],
  ![-360, 701, 288, 811, -216, 1033, 888, -777, 77, -476, 222, 0, 144, -111, 0, 0, 0, 0, 0, 0],
  ![165, -33, -132, -660, 99, -660, 0, 0, -561, 693, 0, 0, -66, 0, 0, 0, 0, 0, 0, 0],
  ![0, 407, 0, -407, 0, 814, 0, 0, 407, -407, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![-720, 995, 576, 2029, -432, 2473, 1776, -333, -253, -1766, 1665, 0, 288, -222, 0, 0, 0, 0, 0, 0],
  ![4704, 3810, -7182, 1830, -108, 3162, 5328, -7104, 3498, -4308, 1332, 1221, 72, -666, 0, 0, 0, 0, 0, 0],
  ![0, 407, 0, -407, 0, -407, 0, 0, 407, -407, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![528, -594, 66, 330, -660, 330, 0, 0, -330, 264, 0, 0, 33, 0, 0, 0, 0, 0, 0, 0],
  ![-360, 294, 288, 1218, -216, 1440, 888, 444, -330, -1290, 222, 0, 144, -111, 0, 0, 0, 0, 0, 0],
  ![-555, -407, 444, 962, -333, 740, 0, 0, 1369, -1813, 0, 0, 222, 0, 555, -444, 333, 0, -222, 0],
  ![-720, -781, 576, 2029, -432, 586, 0, 0, 1523, -2099, 0, 0, 288, 0, 1776, -1665, 333, 0, -222, 0],
  ![-360, -187, 288, 811, -216, 700, 0, 0, 965, -1253, 0, 0, 144, 0, 888, -222, 777, 0, -111, 0],
  ![-1512, -1518, 4140, 8046, 3000, 10266, 0, 0, 15042, -19182, 0, 0, 2070, 0, 11544, -12654, 3996, 1221, -2664, 0],
  ![-360, -594, 288, 1218, -216, -114, 0, 0, 558, -846, 0, 0, 144, 0, 888, -222, -444, 0, -111, 0],
  ![-6840, 10026, 5472, 13374, -4104, 18036, 11544, -3996, 8826, -12078, 12654, 0, 2736, -2664, 5328, -1332, 7104, 0, -666, 1221]]

lemma factor : seed = basisᵀ * metric * basis := by
  have e : basisᵀ * metric = middle := by apply certify; decide +kernel
  rw [e]
  symm; apply certify; decide +kernel

lemma flat : ∀ i j k l, seed (face i j) (face k l) = seed (face i k) (face j l) := by
  decide +kernel

lemma restrict : cast basis * cast incl = 1 := by
  have h : basis * incl = 1 := by apply certify; decide +kernel
  rw [←cast_mul,h,cast_one]

lemma independent : cast quadrics * cast diagIncl = 1 := by
  have h : quadrics * diagIncl = 1 := by apply certify; decide +kernel
  rw [←cast_mul,h,cast_one]

lemma annihilate : cast seed * (cast quadrics)ᵀ = 0 := by
  have h : seed * quadricsᵀ = 0 := by apply certify; decide +kernel
  rw [←cast_tr,←cast_mul,h]
  ext i j
  simp [cast]

lemma gauss_right : cast gauss * cast right = (1221 : ℝ) • (1 : Mat 20 20 ℝ) := by
  have h : gauss * right = (1221 : ℤ) • (1 : Mat 20 20 ℤ) := by apply certify; decide +kernel
  rw [←cast_mul,h]
  ext i j
  simp only [cast,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]; simp

def col : Mat 21 1 ℤ := Matrix.of fun i _ => metric (slot i).1 (slot i).2

lemma gauss_zero : cast gauss *ᵥ weights = 0 := by
  have h : gauss * col = 0 := by apply certify; decide +kernel
  have he : cast gauss * cast col = 0 := by
    rw [←cast_mul,h]
    ext i j
    simp [cast]
  funext i
  exact congrArg (fun A : Mat 20 1 ℝ => A i 0) he
end Wave3.Long
