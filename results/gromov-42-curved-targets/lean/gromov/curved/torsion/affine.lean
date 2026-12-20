module

public import gromov.curved.torsion.net

@[expose] public section

/-! Exact elimination on the singular part of the three-parameter test. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Torsion

open Quadratic
open SymbolPair
variable {K : Type} [Field K] [CharZero K] {z : Value K}

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 8192 in
theorem affine (r : K) (h : Hidden (net 1 r 0) z) : z = 0 := by
  have e0 := h [] 0
  have e1 := h [] 1
  have e2 := h [] 2
  have e3 := h [0] 2
  have e4 := h [0,2] 2
  have e5 := h [1,0] 1
  have e6 := h [2,1] 0
  have e7 := h [2,2] 0
  have e8 := h [0,1,0] 2
  have e9 := h [0,2,1] 2
  have e10 := h [0,2,2] 2
  have e11 := h [1,0,0] 1
  have e12 := h [1,0,2] 1
  have e13 := h [1,2,1] 1
  have e14 := h [2,0,1] 0
  have e15 := h [2,0,2] 0
  have e16 := h [2,1,1] 0
  have e17 := h [2,2,0] 0
  have e18 := h [2,2,2] 0
  have e19 := h [0,1,0,0] 2
  have e20 := h [0,1,0,1] 2
  have e21 := h [0,1,1,0] 2
  have e22 := h [0,2,1,1] 2
  have e23 := h [0,2,2,0] 2
  have e24 := h [1,0,0,0] 1
  have e25 := h [1,0,0,1] 1
  have e26 := h [1,0,0,2] 1
  have e27 := h [1,0,1,1] 1
  have e28 := h [1,0,1,2] 1
  have e29 := h [1,0,2,0] 1
  have e30 := h [1,0,2,1] 1
  have e31 := h [1,2,2,1] 1
  have e32 := h [2,0,1,0] 0
  have e33 := h [2,0,1,1] 0
  have e34 := h [2,0,2,2] 0
  have e35 := h [2,1,1,1] 0
  have e36 := h [2,1,1,2] 0
  have e37 := h [2,1,2,0] 0
  have e38 := h [2,2,2,2] 0
  have e39 := h [0,2,2,1,2] 2
  simp [observe,fstCol,sndCol] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 e30 e31 e32 e33 e34 e35 e36 e37 e38 e39
  simp [strip,action,term,twist,left,right,net] at e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 e30 e31 e32 e33 e34 e35 e36 e37 e38 e39
  simp only [tailValue] at e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 e30 e31 e32 e33 e34 e35 e36 e37 e38 e39
  simp [strip,action,term,twist,left,right,net] at e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 e30 e31 e32 e33 e34 e35 e36 e37 e38 e39
  simp only [tailValue] at e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 e30 e31 e32 e33 e34 e35 e36 e37 e38 e39
  simp [strip,action,term,twist,left,right,net] at e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 e30 e31 e32 e33 e34 e35 e36 e37 e38 e39
  simp only [tailValue] at e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 e30 e31 e32 e33 e34 e35 e36 e37 e38 e39
  simp [strip,action,term,twist,left,right,net] at e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 e30 e31 e32 e33 e34 e35 e36 e37 e38 e39
  simp only [tailValue] at e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 e30 e31 e32 e33 e34 e35 e36 e37 e38 e39
  simp [strip,action,term,twist,left,right,net] at e39
  simp only [tailValue] at e39
  simp only [iter] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 e30 e31 e32 e33 e34 e35 e36 e37 e38 e39
  have c11 : z (1,true) = 0 := by
    linear_combination (8367447959/26006158999) * e0 - (51124006405/26006158999) * r * e0 - (19435007654/78018476997) * r * e1 - (158163418/26006158999) * r * e2 - (158163418/26006158999) * e3 + (144853960580/78018476997) * r^2 * e0 - (24401853527/156036953994) * r^2 * e1 - (140920356065/156036953994) * r^2 * e2 + (33848738279/78018476997) * r * e3 - (26891698049/156036953994) * e5 + (12818690923/156036953994) * e6 + (334023916279/104024635996) * r^3 * e0 + (130863503627/104024635996) * r^3 * e1 + (158038086429/104024635996) * r^3 * e2 + (461327599783/312073907988) * r^2 * e3 + (35374422889/78018476997) * e11 - (291345206831/52012317998) * r * e5 - (52003051001/78018476997) * r * e4 - (572413176547/312073907988) * r * e6 - (37091817463/156036953994) * e14 + (186412926/26006158999) * e15 + (79081709/26006158999) * e9 + (20677423261/312073907988) * e16 - (87857805977/78018476997) * r^4 * e0 + (308280676067/156036953994) * r^4 * e1 + (145883252729/156036953994) * r^4 * e2 + (32921071855/78018476997) * r^3 * e3 - (784605697517/936221723964) * r * e11 + (182665784921/468110861982) * e24 - (155512975763/78018476997) * r^2 * e5 - (93338168821/104024635996) * r^2 * e4 + (648134414891/312073907988) * r^2 * e6 + (79081709/52012317998) * r * e10 - (18876788321/52012317998) * e25 - (140506308769/156036953994) * r * e14 + (91976339519/312073907988) * e32 + (48860020811/312073907988) * r * e15 + (9481288637/26006158999) * r * e9 + (83254467557/312073907988) * r * e16 - (31553190059/312073907988) * e27 - (2547248248/78018476997) * e26 + (20150148463/52012317998) * e28 + (116321846257/312073907988) * e21 + (237245127/52012317998) * e34 + (65202407369/78018476997) * e29 - (11240283914/26006158999) * e35 - (28681052221/312073907988) * e37 + (58453561439/312073907988) * e30 - (9480258700/78018476997) * e22 - (27282799973/156036953994) * e36 + (79081709/78018476997) * r^5 * e1 + (79081709/78018476997) * r^4 * e3 - (79081709/468110861982) * r^2 * e11 + (79081709/234055430991) * r * e24 - (79081709/78018476997) * r^3 * e5 + (79081709/78018476997) * r^3 * e4 - (158163418/78018476997) * r^2 * e10
  have c00 : z (0,false) = 0 := by
    simp only [c11] at e0
    linear_combination e0
  have c10 : z (1,false) = 0 := by
    simp only [c11,c00] at e1 e2 e3 e5 e6 e7 e9 e11 e12 e14 e16 e19 e21 e24 e25 e26 e28 e29 e33 e35
    linear_combination (4721/12) * r^2 * e1 - (5/4) * r^2 * e2 + (3/2) * r * e3 + (1/4) * e5 - (2528/3) * r^3 * e1 + (2155/12) * r^3 * e2 - (7441/12) * r^2 * e3 + (11927/6) * r * e5 - (3089/12) * e11 - (2647/8) * r * e6 + (7391/24) * e14 - (1/4) * e16 - (10169/12) * r^4 * e1 - (25/4) * r^4 * e2 - (448) * r^3 * e3 + (21755/96) * r^2 * e5 + (3343/96) * r * e11 + (107/16) * e24 + (845/96) * e25 - (10151/32) * r^2 * e6 + (20563/96) * r * e14 + (917/4) * r^2 * e7 - (8839/48) * e33 + (1931/6) * r * e16 - (9683/96) * e19 + (1861/24) * e26 - r * e9 - (3671/24) * r * e12 - (8407/48) * e21 + (9/8) * e28 - (2371/12) * e29 - (431/12) * e35
  have c30 : z (3,false) = 0 := by
    simp only [c11,c00,c10] at e1 e2 e3 e5 e6 e7 e9 e10 e11 e14 e16 e17 e20 e23 e25 e26 e33 e35
    linear_combination (1/4) * r * e2 - (5/4) * e3 - (19/36) * r^2 * e1 - (13/36) * r^2 * e2 + (5/3) * r * e3 - (41/72) * e5 - (5/12) * r^3 * e1 + (725/216) * r^3 * e2 - (677/288) * e11 - (833/216) * r^2 * e3 + (487/144) * r * e5 + (41/144) * e14 - (83/108) * r * e6 + (3/8) * r * e7 + (11/72) * e16 - (5/8) * e17 + (1/4) * e9 - (13/18) * r^4 * e1 + (11/18) * r^4 * e2 - (539/864) * r * e11 - (13/6) * r^3 * e3 + (719/432) * r^2 * e5 + (509/432) * e25 + (167/144) * r * e14 - (265/432) * r^2 * e6 - (1/144) * r^2 * e7 - (1/24) * e33 - (247/432) * e20 + (1/8) * r * e10 + (73/144) * r * e17 + (11/72) * r * e9 + (5/24) * e26 - (17/108) * e35 + (1/8) * e23
  have c01 : z (0,true) = 0 := by
    simp only [c11,c00,c10,c30] at e1 e2 e3 e5 e6 e7 e8 e9 e10 e12 e14 e16 e20 e21 e25 e26 e29
    linear_combination (2/3) * r * e1 - (1/3) * r * e2 + (2/3) * e3 - (29/9) * r^2 * e1 + (13/3) * r^2 * e2 - (53/6) * e5 - (23/3) * r * e3 - (25/6) * e6 + (163/18) * r^3 * e1 - (35/2) * r^3 * e2 + (7/9) * r * e5 + (55/2) * r^2 * e3 - (7/2) * e14 - (17/18) * e8 - (7/6) * r * e7 - (2/3) * e16 + (13/6) * e12 + (1/6) * e9 + (241/18) * r^4 * e1 + (1/9) * r^2 * e5 + (83/6) * r^3 * e3 - (7) * e25 + (10/3) * r * e14 - (95/6) * r * e8 - (41/6) * r^2 * e7 + (29/6) * e20 - (1/3) * e21 - (1/6) * r * e10 - (2/9) * e29 + (83/18) * r * e12 - (83/36) * e26
  have c41 : z (4,true) = 0 := by
    simp only [c11,c00,c10,c30,c01] at e1 e2 e3 e5 e6 e7 e8 e12 e13 e14 e18 e25 e38
    linear_combination (245/132) * r * e1 - (53/66) * r * e2 + (245/132) * e3 - (83/33) * r^2 * e1 + (215/33) * r^2 * e2 - (898/33) * e5 - (269/22) * r * e3 - (2117/132) * e6 + (281/66) * r^3 * e1 + (215/33) * r^3 * e2 - (931/66) * r * e5 - (38/11) * r^2 * e3 - (3845/132) * e8 + (1729/132) * e14 - (134/33) * r * e7 + (1151/132) * e12 - (53/132) * e13 + (631/132) * e25 - (41/2) * r * e8 + (496/33) * r * e14 + (75/88) * r^2 * e7 - (53/132) * r * e18 - (1/8) * e38
  have c50 : z (5,false) = 0 := by
    simp only [c11,c00,c10,c30,c01,c41] at e1 e2 e3 e5 e6 e7 e8 e12 e13 e14 e25 e31
    linear_combination -(1/2) * e1 - (3/4) * r * e1 + r * e2 - (3/4) * e3 - (59/2) * r^2 * e1 + (18) * r^2 * e2 - (143/2) * e5 - (145/4) * r * e3 - (75/2) * e6 - (1/4) * e7 + (63) * r^3 * e1 - (127/4) * r^3 * e2 + (67/8) * r * e5 + (307/4) * r^2 * e3 - (179/2) * e8 + (421/8) * e14 - (27/4) * r * e7 + (1/2) * e13 + (23) * e12 - (1/2) * r^4 * e1 + r^4 * e2 - (1/4) * r^2 * e5 - r^3 * e3 + (15/8) * e25 + (13/4) * r * e8 - (1/8) * r^2 * e7 - (1/4) * e31
  have c31 : z (3,true) = 0 := by
    simp only [c11,c00,c10,c30,c01,c41,c50] at e1 e2 e3 e5 e7 e9 e14
    linear_combination (1/3) * e1 + (1/9) * r * e1 - (2/3) * r * e2 + e3 + (20/9) * r^2 * e1 - (14/9) * r^2 * e2 + (40/9) * r * e3 + (13/9) * e5 - (1/3) * e7 + (8/9) * r^3 * e1 + (2/9) * r^3 * e2 + (16/9) * r^2 * e3 + (4/9) * r * e5 + (1/9) * e14 - (7/9) * r * e7 + (1/3) * e9
  have c20 : z (2,false) = 0 := by
    simp only [c31] at e1
    linear_combination e1
  have c51 : z (5,true) = 0 := by
    simp only [c11,c00,c10,c30,c01,c41,c50,c31,c20] at e2 e3 e5 e10 e39
    linear_combination (3/4) * e2 - e5 + (13/8) * r^2 * e2 - (15/8) * r * e3 - (9/8) * r * e5 + (3/2) * r^3 * e2 - (2) * r^2 * e3 - (1/8) * e10 + (1/8) * r^2 * e5 + (1/8) * r^3 * e3 + (1/8) * r^3 * e5 + (1/8) * r^4 * e3 + (1/8) * e39
  have c40 : z (4,false) = 0 := by
    simp only [c51] at e2
    linear_combination e2
  have c21 : z (2,true) = 0 := by
    simp only [c00,c30,c01,c41,c50,c31,c20,c51,c40] at e3 e10
    linear_combination -(1/3) * r * e3 - (1/3) * r^2 * e3 + (1/3) * e10
  funext u
  rcases u with ⟨i,j⟩
  fin_cases i <;> cases j <;> simp only [Fin.isValue,Fin.reduceFinMk,Pi.zero_apply,
    c11,c00,c10,c30,c01,c41,c50,c31,c20,c51,c40,c21]

end Gromov.Curved.Conormal.Torsion
end
