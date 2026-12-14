import Mathlib.Data.Nat.Prime.Basic
import Conjectures.Erdos.P708.Part018
import Conjectures.Erdos.P708.Part019

-- John Tripodo, Apache-2.0. Modified for P708; see P708.lean.

-- SlimGrid.lean
section
namespace Erdos708.Slim
set_option maxRecDepth 100000 in
structure Grid where
  p : Nat
  lo : Nat
  hi : Nat
  F8 : Nat
  U8 : Nat
  Fw : Nat
  Uw : Nat
set_option maxRecDepth 100000 in
def Grid.F (x : Grid) (j : Nat) : Nat := limb x.Fw j
set_option maxRecDepth 100000 in
def Grid.U (x : Grid) (j : Nat) : Nat := limb x.Uw j
def packCells (cell : Nat → Nat) : Nat → Nat
  | 0 => 0
  | index+1 => packCells cell index + (cell index <<< (64 * index))

def advanceGrid (prev : Grid) (prime low high lowerTail upperTail shift : Nat) : Grid :=
  let nextF (index : Nat) := if index < shift then high
    else min high (prev.F index + up (prev.U (index-shift)) prime)
  let nextU (index : Nat) := prev.U index +
    up (if index < shift then prev.hi else prev.F (index-shift)) prime
  ⟨prime, low, high, lowerTail, upperTail, packCells nextF 193, packCells nextU 193⟩

def gridRow0 : Grid := ⟨2, 5000000000000000, 5000000000000000, 1, 1, gridWord1n0, gridWord1n1⟩
def gridRow1 : Grid := advanceGrid gridRow0 3 3333333333333333 3333333333333334 2 2 5
def gridRow2 : Grid := advanceGrid gridRow1 5 2666666666666666 2666666666666668 3 3 7
def gridRow3 : Grid := advanceGrid gridRow2 7 2285714285714285 2285714285714287 4 4 8
def gridRow4 : Grid := advanceGrid gridRow3 11 2077922077922077 2077922077922080 5 5 10
def gridRow5 : Grid := advanceGrid gridRow4 13 1918081918081917 1918081918081920 6 6 11
def gridRow6 : Grid := advanceGrid gridRow5 17 1805253569959451 1805253569959455 7 7 12
def gridRow7 : Grid := advanceGrid gridRow6 19 1710240224172111 1710240224172116 8 8 12
def gridRow8 : Grid := advanceGrid gridRow7 23 1635881953555932 1635881953555938 9 9 13
def gridRow9 : Grid := advanceGrid gridRow8 29 1579472231019520 1579472231019527 10 10 14
def gridRow10 : Grid := advanceGrid gridRow9 31 1528521513889858 1528521513889865 11 11 14
def gridRow11 : Grid := advanceGrid gridRow10 37 1487210121622564 1487210121622572 12 12 15
def gridRow12 : Grid := ⟨41, 1450936704022013, 1450936704022022, 13, 13, gridWord1n24, gridWord1n25⟩
def gridRow13 : Grid := advanceGrid gridRow12 43 1417193989974989 1417193989974999 14 14 16
def gridRow14 : Grid := advanceGrid gridRow13 47 1387040926358499 1387040926358510 16 16 16
def gridRow15 : Grid := advanceGrid gridRow14 53 1360870342842300 1360870342842312 18 18 16
def gridRow16 : Grid := advanceGrid gridRow15 59 1337804743811074 1337804743811087 22 22 17
def gridRow17 : Grid := advanceGrid gridRow16 61 1315873518502695 1315873518502709 29 29 17
def gridRow18 : Grid := advanceGrid gridRow17 67 1296233615241460 1296233615241475 42 42 17
def gridRow19 : Grid := advanceGrid gridRow18 71 1277976803759185 1277976803759201 71 71 18
def gridRow20 : Grid := advanceGrid gridRow19 73 1260470272200840 1260470272200856 131 131 18
def gridRow21 : Grid := advanceGrid gridRow20 79 1244514952299563 1244514952299580 245 244 18
def gridRow22 : Grid := advanceGrid gridRow21 83 1229520796247761 1229520796247778 448 447 18
def gridRow23 : Grid := advanceGrid gridRow22 89 1215705955840482 1215705955840500 786 786 18
def gridRow24 : Grid := ⟨97, 1203172904749343, 1203172904749361, 1443, 1443, gridWord2n12, gridWord2n13⟩
def gridRow25 : Grid := advanceGrid gridRow24 101 1191260301732022 1191260301732041 2519 2519 19
def gridRow26 : Grid := advanceGrid gridRow25 103 1179694667734623 1179694667734643 4226 4226 19
def gridRow27 : Grid := advanceGrid gridRow26 107 1168669483924019 1168669483924039 6803 6800 19
def gridRow28 : Grid := advanceGrid gridRow27 109 1157947745539394 1157947745539415 10608 10598 19
def gridRow29 : Grid := advanceGrid gridRow28 113 1147700420357629 1147700420357651 15998 15974 19
def gridRow30 : Grid := advanceGrid gridRow29 127 1138663409173710 1138663409173733 24512 24462 20
def gridRow31 : Grid := advanceGrid gridRow30 131 1129971322080780 1129971322080804 36305 36218 20
def gridRow32 : Grid := advanceGrid gridRow31 137 1121723356226175 1121723356226200 52029 51897 20
def gridRow33 : Grid := advanceGrid gridRow32 139 1113653404023108 1113653404023134 72940 72760 20
def gridRow34 : Grid := advanceGrid gridRow33 149 1106179220103489 1106179220103516 104635 104429 21
def gridRow35 : Grid := advanceGrid gridRow34 151 1098853529904128 1098853529904155 146667 146482 21
def gridRow36 : Grid := ⟨157, 1091854462834674, 1091854462834702, 200332, 200242, gridWord3n0, gridWord3n1⟩
def gridRow37 : Grid := advanceGrid gridRow36 163 1085155969197651 1085155969197680 267493 267599 21
def gridRow38 : Grid := advanceGrid gridRow37 167 1078658029262335 1078658029262365 350899 351329 21
def gridRow39 : Grid := advanceGrid gridRow38 173 1072423011752148 1072423011752178 452133 453036 21
def gridRow40 : Grid := advanceGrid gridRow39 179 1066431821742359 1066431821742390 573329 574872 21
def gridRow41 : Grid := advanceGrid gridRow40 181 1060539933224445 1060539933224477 719237 721615 21
def gridRow42 : Grid := advanceGrid gridRow41 191 1054987368129029 1054987368129061 919741 923325 22
def gridRow43 : Grid := advanceGrid gridRow42 193 1049521112335614 1049521112335647 1162246 1167229 22
def gridRow44 : Grid := advanceGrid gridRow43 197 1044193593998884 1044193593998918 1450654 1457172 22
def gridRow45 : Grid := advanceGrid gridRow44 199 1038946390008939 1038946390008974 1793248 1801387 22
def gridRow46 : Grid := advanceGrid gridRow45 211 1034022473468612 1034022473468648 2181679 2191382 22
def gridRow47 : Grid := advanceGrid gridRow46 223 1029385601390277 1029385601390314 2617105 2628232 22
def gridRow48 : Grid := ⟨227, 1024850863058161, 1024850863058199, 3114251, 3126619, gridWord3n24, gridWord3n25⟩
def gridRow49 : Grid := advanceGrid gridRow48 229 1020375531778431 1020375531778469 3682541 3695873 22
def gridRow50 : Grid := advanceGrid gridRow49 233 1015996237650626 1015996237650665 4324714 4338610 22
def gridRow51 : Grid := advanceGrid gridRow50 239 1011745207367568 1011745207367608 5041747 5055686 22
def gridRow52 : Grid := advanceGrid gridRow51 241 1007547094473926 1007547094473967 5848693 5862032 22
def gridRow53 : Grid := advanceGrid gridRow52 251 1003532962623432 1003532962623474 6882987 6893343 23
def gridRow54 : Grid := advanceGrid gridRow53 257 999628165103496 999628165103539 8038952 8044821 23
def gridRow55 : Grid := advanceGrid gridRow54 263 995827297555573 995827297555617 9323716 9323439 23
def gridRow56 : Grid := advanceGrid gridRow55 269 992125337341611 992125337341656 10744328 10736105 23
def gridRow57 : Grid := advanceGrid gridRow56 271 988464358237029 988464358237075 12326438 12308227 23
def gridRow58 : Grid := advanceGrid gridRow57 277 984895894849891 984895894849938 14062190 14031904 23
def gridRow59 : Grid := advanceGrid gridRow58 281 981390927252560 981390927252608 15969545 15924920 23
def gridRow60 : Grid := ⟨283, 977923114788770, 977923114788818, 18070385, 18008942, gridWord4n12, gridWord4n13⟩
def gridRow61 : Grid := advanceGrid gridRow60 293 974585493236589 974585493236638 20327036 20246579 23
def gridRow62 : Grid := advanceGrid gridRow61 307 971410947656013 971410947656063 22715556 22614142 23
def gridRow63 : Grid := advanceGrid gridRow62 311 968287439785736 968287439785787 25298846 25174043 23
def gridRow64 : Grid := advanceGrid gridRow63 313 965193869690573 965193869690625 28100399 27949595 23
def gridRow65 : Grid := advanceGrid gridRow64 317 962149094076407 962149094076459 31597708 31413518 24
def gridRow66 : Grid := advanceGrid gridRow65 331 959242299230254 959242299230307 35302550 35083392 24
def gridRow67 : Grid := advanceGrid gridRow66 337 956395882912063 956395882912117 39286631 39030540 24
def gridRow68 : Grid := advanceGrid gridRow67 347 953639698811451 953639698811506 43519194 43224800 24
def gridRow69 : Grid := advanceGrid gridRow68 349 950907206837779 950907206837835 48085013 47750499 24
def gridRow70 : Grid := advanceGrid gridRow69 353 948213418716425 948213418716482 52979195 52603153 24
def gridRow71 : Grid := advanceGrid gridRow70 359 945572155711643 945572155711701 58191191 57772674 24
def gridRow72 : Grid := ⟨367, 942995664824145, 942995664824204, 63705069, 63243612, gridWord5n0, gridWord5n1⟩
def gridRow73 : Grid := advanceGrid gridRow72 373 940467526312552 940467526312611 69550342 69045596 24
def gridRow74 : Grid := advanceGrid gridRow73 379 937986081652096 937986081652156 75735007 75186929 24
def gridRow75 : Grid := advanceGrid gridRow74 383 935537031830550 935537031830610 82294471 81703147 24
def gridRow76 : Grid := advanceGrid gridRow75 389 933132052314276 933132052314336 89212066 88578088 24
def gridRow77 : Grid := advanceGrid gridRow76 397 930781593744214 930781593744275 96465591 95790045 24
def gridRow78 : Grid := advanceGrid gridRow77 401 928460442637619 928460442637681 104119483 103403440 24
def gridRow79 : Grid := advanceGrid gridRow78 409 926190368205742 926190368205805 113298793 112551221 25
def gridRow80 : Grid := advanceGrid gridRow79 419 923979890000000 923979890000064 122911554 122137671 25
def gridRow81 : Grid := advanceGrid gridRow80 421 921785163420427 921785163420492 133112664 132317769 25
def gridRow82 : Grid := advanceGrid gridRow81 431 919646450744277 919646450744343 143763151 142953427 25
def gridRow83 : Grid := advanceGrid gridRow82 433 917522555938862 917522555938929 155028769 154210624 25
def gridRow84 : Grid := ⟨439, 915432527337634, 915432527337702, 166845067, 166025562, gridWord5n24, gridWord5n25⟩
def gridRow85 : Grid := advanceGrid gridRow84 443 913366088224005 913366088224073 179267281 178453969 25
def gridRow86 : Grid := advanceGrid gridRow85 449 911331865310365 911331865310434 192264652 191465579 25
def gridRow87 : Grid := advanceGrid gridRow86 457 909337703679488 909337703679558 205798741 205022308 25
def gridRow88 : Grid := advanceGrid gridRow87 461 907365170699706 907365170699776 219971952 219227097 25
def gridRow89 : Grid := advanceGrid gridRow88 463 905405418711153 905405418711224 234851659 234147957 25
def gridRow90 : Grid := advanceGrid gridRow89 467 903466649077938 903466649078010 250406838 249754281 25
def gridRow91 : Grid := advanceGrid gridRow90 479 901580497409716 901580497409789 266433368 265841589 25
def gridRow92 : Grid := advanceGrid gridRow91 487 899729202753843 899729202753917 283034473 282513600 25
def gridRow93 : Grid := advanceGrid gridRow92 491 897896760385708 897896760385783 300325779 299886678 25
def gridRow94 : Grid := advanceGrid gridRow93 499 896097368080325 896097368080401 318205026 317858363 25
def gridRow95 : Grid := advanceGrid gridRow94 503 894315862378376 894315862378452 336793009 336550277 25
def gridRow96 : Grid := ⟨509, 892558856754842, 892558856754919, 356042397, 355915087, gridWord6n12, gridWord6n13⟩
def gridRow97 : Grid := advanceGrid gridRow96 521 890845691962606 890845691962684 378473702 378521124 26
def gridRow98 : Grid := advanceGrid gridRow97 523 889142354119465 889142354119544 401913944 402152863 26
def gridRow99 : Grid := advanceGrid gridRow98 541 887498837753255 887498837753335 425805689 426248149 26
def gridRow100 : Grid := advanceGrid gridRow99 547 885876353589172 885876353589253 450561895 451222970 26
def gridRow101 : Grid := advanceGrid gridRow100 557 884285911302656 884285911302738 476044206 476937513 26
def gridRow102 : Grid := advanceGrid gridRow101 563 882715243609400 882715243609483 502400287 503540480 26
def gridRow103 : Grid := advanceGrid gridRow102 569 881163898717292 881163898717375 529639910 531041488 26
def gridRow104 : Grid := advanceGrid gridRow103 571 879620704498872 879620704498956 557931716 559610558 26
def gridRow105 : Grid := advanceGrid gridRow104 577 878096231874090 878096231874175 587137274 589107674 26
def gridRow106 : Grid := advanceGrid gridRow105 587 876600326879415 876600326879501 617099850 619374188 26
def gridRow107 : Grid := advanceGrid gridRow106 593 875122080122451 875122080122538 647983000 650574918 26
def gridRow108 : Grid := ⟨599, 873661108369325, 873661108369412, 679795310, 682718183, gridWord7n0, gridWord7n1⟩
set_option maxRecDepth 100000 in
def table : Nat → Grid
| 0 => gridRow0
| 1 => gridRow1
| 2 => gridRow2
| 3 => gridRow3
| 4 => gridRow4
| 5 => gridRow5
| 6 => gridRow6
| 7 => gridRow7
| 8 => gridRow8
| 9 => gridRow9
| 10 => gridRow10
| 11 => gridRow11
| 12 => gridRow12
| 13 => gridRow13
| 14 => gridRow14
| 15 => gridRow15
| 16 => gridRow16
| 17 => gridRow17
| 18 => gridRow18
| 19 => gridRow19
| 20 => gridRow20
| 21 => gridRow21
| 22 => gridRow22
| 23 => gridRow23
| 24 => gridRow24
| 25 => gridRow25
| 26 => gridRow26
| 27 => gridRow27
| 28 => gridRow28
| 29 => gridRow29
| 30 => gridRow30
| 31 => gridRow31
| 32 => gridRow32
| 33 => gridRow33
| 34 => gridRow34
| 35 => gridRow35
| 36 => gridRow36
| 37 => gridRow37
| 38 => gridRow38
| 39 => gridRow39
| 40 => gridRow40
| 41 => gridRow41
| 42 => gridRow42
| 43 => gridRow43
| 44 => gridRow44
| 45 => gridRow45
| 46 => gridRow46
| 47 => gridRow47
| 48 => gridRow48
| 49 => gridRow49
| 50 => gridRow50
| 51 => gridRow51
| 52 => gridRow52
| 53 => gridRow53
| 54 => gridRow54
| 55 => gridRow55
| 56 => gridRow56
| 57 => gridRow57
| 58 => gridRow58
| 59 => gridRow59
| 60 => gridRow60
| 61 => gridRow61
| 62 => gridRow62
| 63 => gridRow63
| 64 => gridRow64
| 65 => gridRow65
| 66 => gridRow66
| 67 => gridRow67
| 68 => gridRow68
| 69 => gridRow69
| 70 => gridRow70
| 71 => gridRow71
| 72 => gridRow72
| 73 => gridRow73
| 74 => gridRow74
| 75 => gridRow75
| 76 => gridRow76
| 77 => gridRow77
| 78 => gridRow78
| 79 => gridRow79
| 80 => gridRow80
| 81 => gridRow81
| 82 => gridRow82
| 83 => gridRow83
| 84 => gridRow84
| 85 => gridRow85
| 86 => gridRow86
| 87 => gridRow87
| 88 => gridRow88
| 89 => gridRow89
| 90 => gridRow90
| 91 => gridRow91
| 92 => gridRow92
| 93 => gridRow93
| 94 => gridRow94
| 95 => gridRow95
| 96 => gridRow96
| 97 => gridRow97
| 98 => gridRow98
| 99 => gridRow99
| 100 => gridRow100
| 101 => gridRow101
| 102 => gridRow102
| 103 => gridRow103
| 104 => gridRow104
| 105 => gridRow105
| 106 => gridRow106
| 107 => gridRow107
| 108 => gridRow108
| _ => ⟨0,0,0,0,0,0,0⟩
end Erdos708.Slim
end

-- SlimChecks.lean
section
namespace Erdos708.Slim
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ball_at {p : Nat → Bool} {n i : Nat} (hp : ball p n = true)
    (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [ball, Bool.and_eq_true] at hp
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h|h
    · exact h.symm ▸ hp.1
    · exact ih hp.2 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Segment (p : Nat → Bool) (a b : Nat) : Prop := ∀ i, a ≤ i → i < b → p i = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem span_at {a b : Nat} {p : Nat → Bool} (h : span a b p = true) :
    Segment p a b := by
  intro i ha hb
  have he : i-a < b-a := by omega
  have hu := ball_at (p := fun j => p (a+j)) h he
  simpa only [Nat.add_sub_of_le ha] using hu
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem segJoin {a b c : Nat} {p : Nat → Bool}
    (h : Segment p a b) (k : Segment p b c) : Segment p a c := by
  intro i ha hc
  by_cases hh : i < b
  · exact h i ha hh
  · exact k i (Nat.le_of_not_lt hh) hc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def initGrid : Bool :=
  let x := table 0
  decide (x.p = 2 ∧ x.lo = S/2 ∧ x.hi = S/2 ∧ x.F8 = x.F 192 ∧ x.U8 = x.U 192) &&
  span 0 193 (fun j => decide (x.F j = up (S*100000^j) (128402^j) ∧ x.U j = x.F j))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def jump (p : Nat) : Nat := up (4*hiLog p) S
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def updateCell (x y : Grid) (j : Nat) : Bool :=
  let s := jump y.p
  if j < s then decide (y.F j = y.hi ∧ y.U j = x.U j + up x.hi y.p)
  else decide (y.U j = x.U j + up (x.F (j-s)) y.p ∧
               y.F j = min y.hi (x.F j + up (x.U (j-s)) y.p))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tailStep (x y : Grid) : Bool :=
  let s := jump y.p
  let m := (48*S)^8
  let n := y.p*(48*S-hiLog y.p)^8
  decide (s ≤ 192 ∧ hiLog y.p < 48*S ∧
    y.U8 = x.U8 + up (m*max x.F8 (x.F (192-s))) n ∧
    y.F8 = x.F8 + up (m*max x.U8 (x.U (192-s))) n)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def shortCost (p j : Nat) : Nat :=
  if p < 41 then
    let r := oddPrimes.foldl (fun v q =>
      if p < q ∧ 8*loLog q ≤ (j+1)*S then v + up S q else v) 0
    up (2*(j+12)*r) j
  else
    let z := 8*loLog p
    let t := (j+1)*S-z
    up ((j+12)*(6*t*z*z-3*t*t*z+2*t^3+9*64*S*S*z)*S) (3*j*z^3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def shortGrid (y : Grid) : Bool :=
  let p := y.p
  let a := 8*loLog p / S
  let b := up (12*hiLog p) S
  if p = 3 then true else
  decide (0 < a ∧ a ≤ b ∧ b ≤ 192) &&
  span a b (fun j =>
     decide (y.F j ≤ y.lo ∧ 8*loLog p ≤ (j+1)*S ∧ (j+1)*S-8*loLog p ≤ 8*loLog p ∧
       j*(y.lo-y.F j)/4 > shortCost p j))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def longGrid (y : Grid) : Bool :=
  decide (5*48*(y.F8+y.U8) < 3*S) &&
  span (12*loLog y.p / S) 193 (fun j => decide (5*(j+1)*(y.F j+y.U j) < 12*S))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gridStep (i : Nat) : Bool :=
  let x := table i
  let y := table (i+1)
  decide (y.p = oddPrimes[i]! ∧ x.p < y.p ∧ y.lo = x.lo*(y.p-1)/y.p ∧
    y.hi = up (x.hi*(y.p-1)) y.p ∧ 0 < y.lo ∧ y.lo ≤ y.hi) &&
  tailStep x y && shortGrid y && longGrid y && span 0 193 (updateCell x y)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem initGrid_pass : initGrid = true := by decide +kernel
end Erdos708.Slim
end

-- SlimValue.lean
section
namespace Erdos708.Slim
open Erdos708.ProductClock
noncomputable section
def val (n : ℕ) : ℝ := (n:ℝ)/S
theorem S_pos : 0 < (S:ℝ) := by norm_num [S]
theorem val_mono {x y : ℕ} (h : x ≤ y) : val x ≤ val y :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) S_pos.le
theorem val_nonneg (x : ℕ) : 0 ≤ val x :=
  div_nonneg (Nat.cast_nonneg _) S_pos.le
theorem val_add (x y : ℕ) : val (x+y) = val x + val y := by
  simp only [val,Nat.cast_add,add_div]
theorem val_mul (x y : ℕ) : val (x*y) = val x * y := by
  simp only [val,Nat.cast_mul,div_mul_eq_mul_div]
theorem up_ge {b : ℕ} (a : ℕ) (hb : 0 < b) :
    (a:ℝ)/b ≤ up a b := by
  apply (div_le_iff₀ (by exact_mod_cast hb)).mpr
  have h : a ≤ up a b * b := by
    unfold up
    have hh := Nat.mod_lt (a+b-1) hb
    have he := Nat.mod_add_div (a+b-1) b
    rw [Nat.mul_comm _ b]
    omega
  exact_mod_cast h
theorem val_up {b : ℕ} (a : ℕ) (hb : 0 < b) : val a / b ≤ val (up a b) := by
  unfold val
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right (up_ge a hb) S_pos.le
theorem val_floor {b : ℕ} (a : ℕ) (hb : 0 < b) : val (a / b) ≤ val a / b := by
  unfold val
  rw [div_right_comm]
  apply div_le_div_of_nonneg_right _ S_pos.le
  apply (le_div_iff₀ (by exact_mod_cast hb)).mpr
  exact_mod_cast Nat.div_mul_le_self a b
theorem val_ratio {p : ℕ} (hp : 0 < p) (x : ℕ) :
    val (x*(p-1))/p = val x - val x / p := by
  rw [val_mul,Nat.cast_sub hp,Nat.cast_one]
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  field_simp
structure Interpreted (L : ℝ → ℝ) (x : Grid) : Prop where
  lo : val x.lo ≤ density x.p
  hi : density x.p ≤ val x.hi
  env : Envelope L 4 192 x.p (fun j ↦ val (x.F j)) (fun j ↦ val (x.U j))
    (val x.F8) (val x.U8)
structure Transition (x y : Grid) : Prop where
  grow : x.p < y.p
  lower : y.lo = x.lo*(y.p-1)/y.p
  upper : y.hi = up (x.hi*(y.p-1)) y.p
  tail : tailStep x y = true
  cells : ∀ j ≤ 192, updateCell x y j = true
end
end Erdos708.Slim
end

-- SlimTail.lean
section
namespace Erdos708.Slim
open Erdos708.ProductClock
noncomputable section
theorem val_max (x y : ℕ) : max (val x) (val y) = val (max x y) := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,max_eq_right (val_mono h)]
  · rw [max_eq_left h,max_eq_left (val_mono h)]
theorem val_jump (p : ℕ) : 4 * val (hiLog p) ≤ jump p := by
  have hu := up_ge (4 * hiLog p) (show 0 < S from by decide)
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc] at hu
  exact hu
theorem tail_ratio {b p y : ℕ} (hp : 0 < p) (hb : b < 48*S) {z : ℝ}
    (hz : z ≤ val b) :
    ((192:ℝ)/(192-4*z))^8 * val y / p ≤
      val (up ((48*S)^8 * y) (p*(48*S-b)^8)) := by
  have hS := S_pos
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hsub : (b:ℝ) < 48*S := by exact_mod_cast hb
  have h1 : val b < 48 := (div_lt_iff₀ hS).mpr hsub
  have h2 : (192:ℝ)/(192-4*z) ≤ (48*(S:ℝ))/(48*S-b) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    have hv := (le_div_iff₀ hS).mp hz
    linarith
  refine le_trans ?_ (val_up _ (Nat.mul_pos hp (pow_pos (Nat.sub_pos_of_lt hb) 8)))
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (div_nonneg (by norm_num) (by linarith)) h2 8) (val_nonneg y)) hp'.le)
  unfold val
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_sub hb.le,Nat.cast_mul,Nat.cast_ofNat,div_pow]
  apply le_of_eq
  have hx : 0 < 48*(S:ℝ)-b := by linarith
  field_simp
end
end Erdos708.Slim
end

-- SlimTransition.lean
section
namespace Erdos708.Slim
open Erdos708.ProductClock
noncomputable section
variable {x y : Grid} {L : ℝ → ℝ}
theorem Transition.density_bounds (D : Transition x y) (X : Interpreted L x)
    (hp : y.p.Prime) (he : density (y.p-1) = density x.p) :
    val y.lo ≤ density y.p ∧ density y.p ≤ val y.hi := by
  have hpos : 0 < (y.p:ℝ) := by exact_mod_cast hp.pos
  have mono : Monotone (fun z : ℝ ↦ z - z/y.p) := by
    intro a b hab
    have h1 : 1 ≤ (y.p:ℝ) := by exact_mod_cast hp.one_lt.le
    change a-a/y.p ≤ b-b/y.p
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr h1)]
  rw [density_update hp,he,D.lower,D.upper]
  constructor
  · refine (val_floor _ hp.pos).trans ?_
    rw [val_ratio hp.pos]
    exact mono X.lo
  · refine le_trans ?_ (val_up _ hp.pos)
    rw [val_ratio hp.pos]
    exact mono X.hi
theorem Transition.as_step (D : Transition x y) (X : Interpreted L x)
    (hp : y.p.Prime) (he : density (y.p-1) = density x.p)
    (hz : 0 ≤ L y.p) (hlog : L y.p ≤ val (hiLog y.p))
    (hdiv : ∀ T : ℝ, 0 < T → L (T/y.p) = L T - L y.p) :
    GridStep L 4 192 y.p (jump y.p)
      (fun j ↦ val (x.F j)) (fun j ↦ val (x.U j))
      (fun j ↦ val (y.F j)) (fun j ↦ val (y.U j))
      (val x.F8) (val x.U8) (val y.F8) (val y.U8) := by
  obtain ⟨_,hy⟩ := D.density_bounds X hp he
  have ht := D.tail
  simp only [tailStep,decide_eq_true_eq] at ht
  obtain ⟨hw,hb,hU,hF⟩ := ht
  have hreach : val (hiLog y.p) < 48 := (div_lt_iff₀ S_pos).mpr (by exact_mod_cast hb)
  refine ⟨hw,?_,hdiv,?_,?_,val_nonneg _,val_nonneg _,?_,?_⟩
  · norm_num
    have := val_jump y.p
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj
    have hc := D.cells j hj
    unfold updateCell at hc
    dsimp only at hc
    split at hc
    · obtain ⟨hf,_⟩ := of_decide_eq_true hc
      exact Or.inl (hf.symm ▸ hy)
    · rename_i hn
      obtain ⟨_,hf⟩ := of_decide_eq_true hc
      rw [hf]
      rcases le_total y.hi (x.F j + up (x.U (j-jump y.p)) y.p) with h|h
      · rw [min_eq_left h]
        exact Or.inl hy
      · rw [min_eq_right h,val_add]
        exact Or.inr ⟨le_of_not_gt hn,add_le_add le_rfl (val_up _ hp.pos)⟩
  · intro j hj
    have hc := D.cells j hj
    unfold updateCell at hc
    dsimp only at hc
    split at hc
    · rename_i hs
      obtain ⟨_,hu⟩ := of_decide_eq_true hc
      rw [hu,val_add,ite_eq_left hs,he]
      exact add_le_add le_rfl ((div_le_div_of_nonneg_right X.hi
        (Nat.cast_nonneg _)).trans (val_up _ hp.pos))
    · rename_i hs
      obtain ⟨hu,_⟩ := of_decide_eq_true hc
      rw [hu,val_add,ite_eq_right hs]
      exact add_le_add le_rfl (val_up _ hp.pos)
  · rw [hF,val_add,val_max]
    norm_num
    exact tail_ratio hp.pos hb hlog
  · rw [hU,val_add,val_max]
    norm_num
    exact tail_ratio hp.pos hb hlog
end
end Erdos708.Slim
end

-- SlimGap.lean
section
namespace Erdos708.Slim
open Erdos708.ProductClock Erdos708.Double.Problem
noncomputable section
variable {L : ℝ → ℝ} {x : Grid} {N p j : ℕ} {z : ℤ} {w : ℝ}
theorem floor_lower {a b : ℕ} (ha : (a:ℝ)/S ≤ w) (hb : w < (b:ℝ)+1) :
    a / S ≤ b := by
  have h0 : 0 < S := by decide
  have h1 := (div_lt_iff₀ S_pos).mp (ha.trans_lt hb)
  have h2 : a < (b+1)*S := by exact_mod_cast h1
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul h0).mpr h2)
theorem upper_jump {a b : ℕ} (ha : w < (a:ℝ)/S) (hb : (b:ℝ) ≤ w) :
    b < up a S := by
  exact_mod_cast (hb.trans_lt ha).trans_le (up_ge a (show 0 < S by decide))
theorem signed_gain (hN : 0 < N) (t : ℤ) (hw : 0 < w) {C : ℝ}
    (hshort : w * ((pairProducts p N).card / (N:ℝ)) ≤ C)
    (hcert : C ≤ w*(density p-error (density p) p t N)) :
    (pairProducts p N).card ≤ (survivors p N t).card := by
  have hc := hshort.trans hcert
  unfold error at hc
  rw [count_int,sub_sub_cancel] at hc
  exact Nat.cast_le (α := ℝ) |>.mp
    ((div_le_div_iff_of_pos_right (by exact_mod_cast hN : (0:ℝ)<N)).mp
      (le_of_mul_le_mul_left hc hw))
theorem signed_gap (hN : 0 < N) (t : ℤ) (hw : 0 < w)
    (hpr : 63/100 ≤ w*((largePrimes p N).card / (N:ℝ)))
    (hcert : w*(error (density p) p t N + -error (density p) p 1 N) ≤ 3/5) :
    (twoLarge p N).card ≤ (survivors p N t).card := by
  have hc := hcert.trans ((show (3:ℝ)/5 ≤ 63/100 by norm_num).trans hpr)
  unfold error at hc
  rw [count_int,←Int.cast_one (R:=ℝ),count_int,neg_sub,
    show ∀ a b c : ℝ, a - b + (c-a) = c-b by intros;ring,←sub_div] at hc
  have hnat : (survivors p N 1).card ≤ (survivors p N t).card + (largePrimes p N).card := by
    have h := (div_le_div_iff_of_pos_right (by exact_mod_cast hN : (0:ℝ)<N)).mp
      (le_of_mul_le_mul_left hc hw)
    rw [sub_le_iff_le_add,add_comm] at h
    exact_mod_cast h
  exact Nat.le_of_add_le_add_right ((positive_supply p N).trans hnat)
theorem table_cell_bound (X : Interpreted L x) (hj : j ≤ 192)
    (h₀ : (j:ℝ) ≤ 4*L N) (h₁ : 4*L N < (j:ℝ)+1) (hN : 0 < N)
    (h : 5*(j+1)*(x.F j+x.U j) < 12*S) :
    L N * (error (density x.p) x.p z N + -error (density x.p) x.p 1 N) ≤ 3/5 := by
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hl : 0 ≤ L N := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have h₀' : (j:ℝ) ≤ (↑(4:ℕ):ℝ)*L N := by simpa using h₀
  have hA := (X.env.cells j hj z N hN' h₀').1
  have hB := (X.env.cells j hj 1 N hN' h₀').2
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add hA hB) hl)
  rw [←val_add]
  have hcap : (5:ℝ)*(j+1)*↑(x.F j+x.U j:ℕ) < 12*S := by exact_mod_cast h
  have hs : L N ≤ ((j:ℝ)+1)/4 := by linarith
  apply le_trans (mul_le_mul_of_nonneg_right hs (val_nonneg _))
  unfold val
  rw [←mul_div_assoc]
  apply (div_le_iff₀ S_pos).mpr
  linarith only [hcap]
theorem table_tail_bound (X : Interpreted L x) (hw : 192 ≤ 4*L N) (hN : 0 < N)
    (h : 5*48*(x.F8+x.U8) < 3*S) :
    L N * (error (density x.p) x.p z N + -error (density x.p) x.p 1 N) ≤ 3/5 := by
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hw' : (↑(192:ℕ):ℝ) ≤ (↑(4:ℕ):ℝ)*L N := by simpa using hw
  have hA := (X.env.tail z N hN' hw').1
  have hB := (X.env.tail 1 N hN' hw').2
  have hC := add_le_add hA hB
  rw [←add_mul,←val_add] at hC
  norm_num only [Nat.cast_ofNat] at hC
  have hcap : (5:ℝ)*48*↑(x.F8+x.U8:ℕ) < 3*S := by exact_mod_cast h
  have hb : 48*val (x.F8+x.U8) ≤ 3/5 := by
    unfold val
    rw [←mul_div_assoc]
    apply (div_le_iff₀ S_pos).mpr
    linarith only [hcap]
  let d := error (density x.p) x.p z N + -error (density x.p) x.p 1 N
  change L N * d ≤ 3/5
  by_cases hd : d ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ L N) hd).trans (by norm_num)
  have hr : 1 ≤ 4*L N/192 := by linarith
  have hr' : L N ≤ 48*(4*L N/192)^8 := by
    have h' := pow_le_pow_right₀ hr (show 1 ≤ (8:ℕ) by decide)
    rw [pow_one] at h'
    linarith only [h']
  apply le_trans (mul_le_mul_of_nonneg_right hr' (le_of_not_ge hd))
  rw [mul_assoc,mul_comm _ d]
  exact (mul_le_mul_of_nonneg_left hC (by norm_num : (0:ℝ) ≤ 48)).trans hb
theorem table_long (D : LogRules L) {B : ℝ} (H : PrimeEstimates L B)
    (X : Interpreted L x) (h3 : 3 ≤ x.p) (hlog : val (loLog x.p) ≤ L x.p)
    (g : longGrid x = true) (hw : x.p^3 ≤ N) (z : ℤ) :
    (twoLarge x.p N).card ≤ (survivors x.p N z).card := by
  simp only [longGrid,Bool.and_eq_true,decide_eq_true_eq] at g
  have hp : 1 < (x.p:ℝ) := by exact_mod_cast (show 1 < x.p by omega)
  have hlow : 3 * L x.p ≤ L N := by
    rw [← D.cube (by linarith)]
    exact D.mono (by positivity) (by exact_mod_cast hw)
  have hl : 0 < L N := by linarith [D.pos _ hp]
  have hN : 0 < N := lt_of_lt_of_le (pow_pos (by omega) 3) hw
  apply signed_gap hN z hl (H.long D h3 hw)
  rcases le_or_gt 192 (4*L N) with h|h
  · exact table_tail_bound X h hN g.1
  let j := ⌊4*L N⌋₊
  have hl' : (j:ℝ) ≤ 4*L N := Nat.floor_le (by positivity)
  have hu' : 4*L N < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hj : j < 192 := by exact_mod_cast hl'.trans_lt h
  have hb : 12*loLog x.p / S ≤ j := by
    apply floor_lower _ hu'
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc]
    unfold val at hlog
    linarith only [hlog,hlow]
  exact table_cell_bound X hj.le hl' hu' hN
    (of_decide_eq_true (span_at g.2 j hb (by omega)))
end
end Erdos708.Slim
end

-- SlimInitLog.lean
section
namespace Erdos708.Slim
open Erdos708.ProductClock
noncomputable section
variable {L : ℝ → ℝ}
theorem log_one (D : LogRules L) : L 1 = 0 := by
  have := D.mul (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1)
  rw [one_mul] at this
  linarith
theorem log_power (D : LogRules L) {x : ℝ} (hx : 0 < x) (n : ℕ) :
    L (x^n) = n * L x := by
  induction n with
  | zero => simp [log_one D]
  | succ n ih =>
    rw [pow_succ,D.mul (by positivity) hx,ih,Nat.cast_succ]
    ring
theorem double_log (D : LogRules L) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : x ≤ y*y) : L x ≤ 2 * L y := by
  have hL := D.mono hx h
  rw [D.mul hy hy] at hL
  linarith
set_option maxHeartbeats 1200000 in
theorem init_calibration (D : LogRules L) : L (128402/100000) ≤ 1/4 := by
  have step0 : L (1000015258789/1000000000000) ≤ 1/65536 := by
    have h := D.tangent (by norm_num : (0:ℝ)<1)
      (by norm_num : (0:ℝ)<1000015258789/1000000000000)
    rw [log_one D] at h
    linarith
  have step1 : L (1000030517810/1000000000000) ≤ 1/32768 := by
    have h := double_log D (by norm_num : (0:ℝ)<1000030517810/1000000000000)
      (by norm_num : (0:ℝ)<1000015258789/1000000000000) (by norm_num)
    linarith only [h,step0]
  have step2 : L (1000061036551/1000000000000) ≤ 1/16384 := by
    have h := double_log D (by norm_num : (0:ℝ)<1000061036551/1000000000000)
      (by norm_num : (0:ℝ)<1000030517810/1000000000000) (by norm_num)
    linarith only [h,step1]
  have step3 : L (1000122076827/1000000000000) ≤ 1/8192 := by
    have h := double_log D (by norm_num : (0:ℝ)<1000122076827/1000000000000)
      (by norm_num : (0:ℝ)<1000061036551/1000000000000) (by norm_num)
    linarith only [h,step2]
  have step4 : L (1000244168556/1000000000000) ≤ 1/4096 := by
    have h := double_log D (by norm_num : (0:ℝ)<1000244168556/1000000000000)
      (by norm_num : (0:ℝ)<1000122076827/1000000000000) (by norm_num)
    linarith only [h,step3]
  have step5 : L (1000488396730/1000000000000) ≤ 1/2048 := by
    have h := double_log D (by norm_num : (0:ℝ)<1000488396730/1000000000000)
      (by norm_num : (0:ℝ)<1000244168556/1000000000000) (by norm_num)
    linarith only [h,step4]
  have step6 : L (1000977031991/1000000000000) ≤ 1/1024 := by
    have h := double_log D (by norm_num : (0:ℝ)<1000977031991/1000000000000)
      (by norm_num : (0:ℝ)<1000488396730/1000000000000) (by norm_num)
    linarith only [h,step5]
  have step7 : L (1001955018573/1000000000000) ≤ 1/512 := by
    have h := double_log D (by norm_num : (0:ℝ)<1001955018573/1000000000000)
      (by norm_num : (0:ℝ)<1000977031991/1000000000000) (by norm_num)
    linarith only [h,step6]
  have step8 : L (1003913859243/1000000000000) ≤ 1/256 := by
    have h := double_log D (by norm_num : (0:ℝ)<1003913859243/1000000000000)
      (by norm_num : (0:ℝ)<1001955018573/1000000000000) (by norm_num)
    linarith only [h,step7]
  have step9 : L (1007843036780/1000000000000) ≤ 1/128 := by
    have h := double_log D (by norm_num : (0:ℝ)<1007843036780/1000000000000)
      (by norm_num : (0:ℝ)<1003913859243/1000000000000) (by norm_num)
    linarith only [h,step8]
  have step10 : L (1015747586785/1000000000000) ≤ 1/64 := by
    have h := double_log D (by norm_num : (0:ℝ)<1015747586785/1000000000000)
      (by norm_num : (0:ℝ)<1007843036780/1000000000000) (by norm_num)
    linarith only [h,step9]
  have step11 : L (1031743160059/1000000000000) ≤ 1/32 := by
    have h := double_log D (by norm_num : (0:ℝ)<1031743160059/1000000000000)
      (by norm_num : (0:ℝ)<1015747586785/1000000000000) (by norm_num)
    linarith only [h,step10]
  have step12 : L (1064493948328/1000000000000) ≤ 1/16 := by
    have h := double_log D (by norm_num : (0:ℝ)<1064493948328/1000000000000)
      (by norm_num : (0:ℝ)<1031743160059/1000000000000) (by norm_num)
    linarith only [h,step11]
  have step13 : L (1133147366026/1000000000000) ≤ 1/8 := by
    have h := double_log D (by norm_num : (0:ℝ)<1133147366026/1000000000000)
      (by norm_num : (0:ℝ)<1064493948328/1000000000000) (by norm_num)
    linarith only [h,step12]
  have step14 : L (128402/100000) ≤ 1/4 := by
    have h := double_log D (by norm_num : (0:ℝ)<128402/100000)
      (by norm_num : (0:ℝ)<1133147366026/1000000000000) (by norm_num)
    linarith only [h,step13]
  exact step14
end
end Erdos708.Slim
end

-- SlimInitial.lean
section
namespace Erdos708.Slim
open Erdos708.ProductClock
noncomputable section
variable {L : ℝ → ℝ}
theorem initial_rounded (j : ℕ) :
    1/(128402/100000:ℝ)^j ≤ val (up (S*100000^j) (128402^j)) := by
  have hb : 0 < (128402:ℕ)^j := by positivity
  refine le_trans ?_ (val_up _ hb)
  rw [val_mul]
  have hv : val S = 1 := div_self S_pos.ne'
  rw [hv,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_mul,one_div,inv_div]
theorem initial_cell (D : LogRules L) (j : ℕ) {T : ℝ} (hT : 0 < T)
    (hw : (j:ℝ) ≤ 4 * L T) :
    1/T ≤ val (up (S*100000^j) (128402^j)) := by
  apply le_trans _ (initial_rounded j)
  apply one_div_le_one_div_of_le (by positivity)
  apply (D.compare (by positivity) hT).mp
  rw [log_power D (by norm_num)]
  linarith only [hw,mul_le_mul_of_nonneg_left (init_calibration D) (Nat.cast_nonneg j)]
theorem initial_tail (D : LogRules L) {T : ℝ} (hT : 0 < T)
    (hw : (192:ℝ) ≤ 4 * L T) :
    1/T * (4*L T/192)^8 ≤ val (up (S*100000^192) (128402^192)) := by
  have hw' : 0 < (4*L T/192) := by linarith
  apply le_trans _ (initial_rounded 192)
  rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ hT (by positivity),one_mul]
  apply (D.compare (by positivity) hT).mp
  rw [D.mul (by positivity) (by positivity),log_power D hw',log_power D (by norm_num)]
  have ht := D.tangent (by norm_num : (0:ℝ)<1) hw'
  rw [log_one D] at ht
  linarith only [ht,hw,init_calibration D]
theorem interpreted_start (D : LogRules L) : Interpreted L (table 0) := by
  have h := initGrid_pass
  simp only [initGrid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hp,hl,hh,hf,hu⟩,hc⟩ := h
  have half : val (S/2) = 1/2 := by norm_num [val,S]
  refine ⟨by rw [hl,hp,density_two,half],by rw [hh,hp,density_two,half],?_⟩
  rw [hp]
  apply Envelope.start
  · intro j hj T hT hw
    obtain ⟨hf',hu'⟩ := of_decide_eq_true (span_at hc j (Nat.zero_le _) (by omega))
    rw [hu',hf']
    norm_num only [Nat.cast_ofNat] at hw
    exact ⟨initial_cell D j hT hw,initial_cell D j hT hw⟩
  · intro T hT hw
    obtain ⟨hf',hu'⟩ := of_decide_eq_true (span_at hc 192 (Nat.zero_le _) (by omega))
    rw [hf,hu,hu',hf']
    norm_num only [Nat.cast_ofNat] at hw ⊢
    exact ⟨initial_tail D hT hw,initial_tail D hT hw⟩
end
end Erdos708.Slim
end

-- SlimPrimes.lean
section
namespace Erdos708.Slim
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private theorem span_intro {a b : ℕ} {p : ℕ → Bool} (h : Segment p a b) :
    span a b p = true := by
  unfold span
  suffices hh : ∀ n ≤ b-a, ball (fun i => p (a+i)) n = true from hh _ le_rfl
  intro n
  induction n with
  | zero => intro; rfl
  | succ n ih =>
    intro hn
    rw [ball, Bool.and_eq_true]
    exact ⟨h (a+n) (by omega) (by omega), ih (by omega)⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
theorem prime600_iff {x : ℕ} : prime600 x = true ↔ x.Prime ∧ x ≤ 600 := by
  rw [prime600, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h2,h6⟩,hs⟩
    refine ⟨Nat.prime_def_le_sqrt.mpr ⟨h2, ?_⟩, h6⟩
    intro m hm hsq hd
    have hm' : m < 25 := lt_of_le_of_lt hsq
      (lt_of_le_of_lt (Nat.sqrt_le_sqrt h6) (Nat.sqrt_lt.mpr (by decide)))
    have hlt := lt_of_le_of_lt hsq (Nat.sqrt_lt_self h2)
    have h := of_decide_eq_true (span_at hs m hm hm')
    exact (h.resolve_left (not_le.mpr hlt)) (Nat.mod_eq_zero_of_dvd hd)
  · rintro ⟨hp,h6⟩
    refine ⟨⟨hp.two_le,h6⟩, span_intro ?_⟩
    intro m hm _
    apply decide_eq_true
    exact or_iff_not_imp_left.mpr fun ht hd =>
      (Nat.prime_def_lt'.mp hp).2 m hm (lt_of_not_ge ht) (Nat.dvd_of_mod_eq_zero hd)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private def rowOK (i : ℕ) : Bool :=
  prime600 (table (i+1)).p &&
  span ((table i).p+1) (table (i+1)).p (fun n => !(prime600 n))
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private theorem rows : span 0 108 rowOK = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
theorem table_prime {i : ℕ} (hi : i < 108) :
    (table (i+1)).p.Prime ∧ (table (i+1)).p ≤ 600 ∧
    ∀ n : ℕ, (table i).p < n → n < (table (i+1)).p → ¬n.Prime := by
  have hr := span_at rows i (Nat.zero_le _) hi
  rw [rowOK, Bool.and_eq_true] at hr
  obtain ⟨h,hgap⟩ := hr
  obtain ⟨hp,h6⟩ := prime600_iff.mp h
  refine ⟨hp,h6,fun n hn hn' hn'' => ?_⟩
  have hnot := span_at hgap n hn hn'
  have hy := prime600_iff.mpr ⟨hn'', hn'.le.trans h6⟩
  change (!prime600 n) = true at hnot
  rw [hy] at hnot
  contradiction
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private theorem covered : span 3 601 (fun n => !prime600 n ||
    (List.range 108).any (fun i => (table (i+1)).p == n)) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
theorem table_cover {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (h6 : p ≤ 600) :
    ∃ i < 108, (table (i+1)).p = p := by
  have h := span_at covered p h3 (by omega)
  simpa only [prime600_iff.mpr ⟨hp,h6⟩, Bool.not_true, Bool.false_or, List.any_eq_true,
    List.mem_range, beq_iff_eq] using h
end Erdos708.Slim
end

-- SlimRun.lean
section
namespace Erdos708.Slim
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page0 : Segment gridStep 0 3 := span_at (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page3 : Segment gridStep 3 6 := span_at (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page6 : Segment gridStep 6 9 := span_at (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page9 : Segment gridStep 9 12 := span_at (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page12 : Segment gridStep 12 15 := span_at (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page15 : Segment gridStep 15 18 := span_at (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page18 : Segment gridStep 18 21 := span_at (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page21 : Segment gridStep 21 24 := span_at (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page24 : Segment gridStep 24 27 := span_at (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page27 : Segment gridStep 27 30 := span_at (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page30 : Segment gridStep 30 33 := span_at (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page33 : Segment gridStep 33 36 := span_at (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page36 : Segment gridStep 36 39 := span_at (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page39 : Segment gridStep 39 42 := span_at (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page42 : Segment gridStep 42 45 := span_at (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page45 : Segment gridStep 45 48 := span_at (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page48 : Segment gridStep 48 51 := span_at (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page51 : Segment gridStep 51 54 := span_at (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page54 : Segment gridStep 54 57 := span_at (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page57 : Segment gridStep 57 60 := span_at (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page60 : Segment gridStep 60 63 := span_at (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page63 : Segment gridStep 63 66 := span_at (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page66 : Segment gridStep 66 69 := span_at (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page69 : Segment gridStep 69 72 := span_at (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page72 : Segment gridStep 72 75 := span_at (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page75 : Segment gridStep 75 78 := span_at (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page78 : Segment gridStep 78 81 := span_at (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page81 : Segment gridStep 81 84 := span_at (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page84 : Segment gridStep 84 87 := span_at (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page87 : Segment gridStep 87 90 := span_at (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page90 : Segment gridStep 90 93 := span_at (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page93 : Segment gridStep 93 96 := span_at (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page96 : Segment gridStep 96 99 := span_at (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page99 : Segment gridStep 99 102 := span_at (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page102 : Segment gridStep 102 105 := span_at (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page105 : Segment gridStep 105 108 := span_at (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gridStep_pass : Segment gridStep 0 108 := (segJoin (segJoin (segJoin (segJoin (segJoin (segJoin page0 page3) (segJoin page6 page9)) (segJoin (segJoin page12 page15) (segJoin page18 page21))) (segJoin (segJoin (segJoin page24 page27) (segJoin page30 page33)) (segJoin (segJoin page36 page39) (segJoin page42 page45)))) (segJoin (segJoin (segJoin (segJoin page48 page51) (segJoin page54 page57)) (segJoin (segJoin page60 page63) (segJoin page66 page69))) (segJoin (segJoin (segJoin page72 page75) (segJoin page78 page81)) (segJoin (segJoin page84 page87) (segJoin page90 page93))))) (segJoin (segJoin page96 page99) (segJoin page102 page105)))
end Erdos708.Slim
end

-- SlimTableLink.lean
section
namespace Erdos708.Slim
open Erdos708.ProductClock
noncomputable section
variable {L : ℝ → ℝ}
theorem table_transition {i : ℕ} (hi : i < 108) :
    Transition (table i) (table (i+1)) := by
  have h := gridStep_pass i (Nat.zero_le i) hi
  simp only [gridStep,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨_,hg,hl,hu,_⟩,ht⟩,_⟩,_⟩,hc⟩ := h
  exact ⟨hg,hl,hu,ht,fun j hj ↦ span_at hc j (Nat.zero_le _) (by omega)⟩
def TableLogs (L : ℝ → ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p → p ≤ 600 → val (loLog p) ≤ L p ∧ L p ≤ val (hiLog p)
theorem interpreted_table (D : LogRules L) (H : TableLogs L) {i : ℕ} (hi : i ≤ 108) :
    Interpreted L (table i) := by
  induction i with
  | zero => exact interpreted_start D
  | succ i ih =>
    have hi' : i < 108 := by omega
    have X := ih hi'.le
    have Y := table_transition hi'
    obtain ⟨hp,h6,hgap⟩ := table_prime hi'
    have hp3 : 3 ≤ (table (i+1)).p := by
      have h2 := Y.grow
      have : 2 ≤ (table i).p := by
        cases i with
        | zero => exact le_refl _
        | succ j => exact (table_prime (by omega : j < 108)).1.two_le
      omega
    have hle := Nat.le_sub_one_of_lt Y.grow
    have he := (skip_gap hle (fun n hn hn' ↦ hgap n hn (by omega))).1
    have hstep := Y.as_step X hp he (D.pos _
      (by exact_mod_cast (show 1 < (table (i+1)).p from hp.one_lt))).le
      (H _ hp hp3 h6).2 (fun _ hT ↦ D.div hT (by exact_mod_cast hp.pos))
    obtain ⟨hl,hh⟩ := Y.density_bounds X hp he
    exact ⟨hl,hh,Envelope.advance hp hstep
      (X.env.skip hle (fun n hn hn' ↦ hgap n hn (by omega)))⟩
end
end Erdos708.Slim
end
