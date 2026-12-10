import Statements
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.R32TaoZieglerPartialSumsets.MaynardQuadS1
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic

namespace Polymath246

open Finset BigOperators

/-!
Shared definitions, explicit data arrays, pure-Nat Kronecker certificate functions,
exact Irwin-Hall B-spline moments, and discrete Maynard-Polymath8b sieve objects
for Option II (K = 50, N = 1200, m0 = 100, eps = 1/25, diameter 246).
-/

/-- Explicit admissible 50-tuple contained in [0, 246]. -/
def H50 : Finset ℕ :=
  {0, 4, 6, 16, 30, 34, 36, 46, 48, 58,
   60, 64, 70, 78, 84, 88, 90, 94, 100, 106,
   108, 114, 118, 126, 130, 136, 144, 148, 150, 156,
   160, 168, 174, 178, 184, 190, 196, 198, 204, 210,
   214, 216, 220, 226, 228, 234, 238, 240, 244, 246}

def K_dim : ℕ := 50
def N_bin : ℕ := 1200
def m0_bin : ℕ := 100
def S48_shift : ℕ := 1343

noncomputable def eps_val : ℝ := 1 / 25
noncomputable def delta_bin : ℝ := 1 / 1250

/-- Quantized 1D profile g on 1200 bins of [0, 24/25). -/
private def gIntChunk0 : List ℕ := [
  9187, 7908, 6947, 6200, 5601, 5111, 4702, 4356, 4058, 3801, 3575, 3376, 3199, 3040, 2898, 2768,
  2651, 2543, 2445, 2354, 2270, 2193, 2121, 2054, 1991, 1932, 1877, 1826, 1777, 1731, 1688, 1647,
  1608, 1571, 1536, 1502, 1471, 1440, 1411, 1384, 1357, 1332, 1307, 1284, 1262, 1240, 1220, 1200,
  1180, 1162, 1144, 1127, 1110, 1094, 1079, 1064, 1049, 1035, 1021, 1008, 995, 983, 971, 959,
  948, 937, 926, 915, 905, 895, 886, 876, 867, 858, 849, 841, 833, 824, 817, 809
]

private def gIntChunk1 : List ℕ := [
  801, 794, 787, 780, 773, 766, 759, 753, 747, 740, 734, 728, 723, 717, 711, 706,
  701, 695, 690, 685, 680, 675, 670, 666, 661, 657, 652, 648, 643, 639, 635, 631,
  627, 623, 619, 615, 612, 608, 604, 601, 597, 594, 590, 587, 584, 580, 577, 574,
  571, 568, 565, 562, 559, 556, 553, 550, 548, 545, 542, 540, 537, 534, 532, 529,
  527, 524, 522, 520, 517, 515, 513, 510, 508, 506, 504, 502, 499, 497, 495, 493
]

private def gIntChunk2 : List ℕ := [
  491, 489, 487, 485, 483, 481, 479, 478, 476, 474, 472, 470, 469, 467, 465, 463,
  462, 460, 458, 457, 455, 454, 452, 450, 449, 447, 446, 444, 443, 441, 440, 438,
  437, 436, 434, 433, 431, 430, 429, 427, 426, 425, 424, 422, 421, 420, 418, 417,
  416, 415, 414, 412, 411, 410, 409, 408, 407, 406, 404, 403, 402, 401, 400, 399,
  398, 397, 396, 395, 394, 393, 392, 391, 390, 389, 388, 387, 386, 385, 384, 383
]

private def gIntChunk3 : List ℕ := [
  382, 381, 380, 379, 379, 378, 377, 376, 375, 374, 373, 373, 372, 371, 370, 369,
  368, 368, 367, 366, 365, 364, 364, 363, 362, 361, 361, 360, 359, 358, 358, 357,
  356, 355, 355, 354, 353, 353, 352, 351, 351, 350, 349, 349, 348, 347, 347, 346,
  345, 345, 344, 343, 343, 342, 341, 341, 340, 340, 339, 338, 338, 337, 337, 336,
  335, 335, 334, 334, 333, 333, 332, 331, 331, 330, 330, 329, 329, 328, 328, 327
]

private def gIntChunk4 : List ℕ := [
  327, 326, 326, 325, 325, 324, 324, 323, 323, 322, 322, 321, 321, 320, 320, 319,
  319, 318, 318, 317, 317, 316, 316, 315, 315, 314, 314, 314, 313, 313, 312, 312,
  311, 311, 310, 310, 310, 309, 309, 308, 308, 308, 307, 307, 306, 306, 305, 305,
  305, 304, 304, 304, 303, 303, 302, 302, 302, 301, 301, 300, 300, 300, 299, 299,
  299, 298, 298, 297, 297, 297, 296, 296, 296, 295, 295, 295, 294, 294, 294, 293
]

private def gIntChunk5 : List ℕ := [
  293, 293, 292, 292, 292, 291, 291, 291, 290, 290, 290, 289, 289, 289, 288, 288,
  288, 287, 287, 287, 286, 286, 286, 286, 285, 285, 285, 284, 284, 284, 283, 283,
  283, 283, 282, 282, 282, 281, 281, 281, 281, 280, 280, 280, 280, 279, 279, 279,
  278, 278, 278, 278, 277, 277, 277, 277, 276, 276, 276, 276, 275, 275, 275, 274,
  274, 274, 274, 273, 273, 273, 273, 272, 272, 272, 272, 272, 271, 271, 271, 271
]

private def gIntChunk6 : List ℕ := [
  270, 270, 270, 270, 269, 269, 269, 269, 268, 268, 268, 268, 268, 267, 267, 267,
  267, 266, 266, 266, 266, 266, 265, 265, 265, 265, 265, 264, 264, 264, 264, 263,
  263, 263, 263, 263, 262, 262, 262, 262, 262, 261, 261, 261, 261, 261, 260, 260,
  260, 260, 260, 259, 259, 259, 259, 259, 258, 258, 258, 258, 258, 258, 257, 257,
  257, 257, 257, 256, 256, 256, 256, 256, 256, 255, 255, 255, 255, 255, 254, 254
]

private def gIntChunk7 : List ℕ := [
  254, 254, 254, 254, 253, 253, 253, 253, 253, 253, 252, 252, 252, 252, 252, 252,
  251, 251, 251, 251, 251, 251, 250, 250, 250, 250, 250, 250, 249, 249, 249, 249,
  249, 249, 249, 248, 248, 248, 248, 248, 248, 247, 247, 247, 247, 247, 247, 247,
  246, 246, 246, 246, 246, 246, 246, 245, 245, 245, 245, 245, 245, 245, 244, 244,
  244, 244, 244, 244, 244, 243, 243, 243, 243, 243, 243, 243, 242, 242, 242, 242
]

private def gIntChunk8 : List ℕ := [
  242, 242, 242, 242, 241, 241, 241, 241, 241, 241, 241, 240, 240, 240, 240, 240,
  240, 240, 240, 239, 239, 239, 239, 239, 239, 239, 239, 238, 238, 238, 238, 238,
  238, 238, 238, 237, 237, 237, 237, 237, 237, 237, 237, 237, 236, 236, 236, 236,
  236, 236, 236, 236, 235, 235, 235, 235, 235, 235, 235, 235, 235, 234, 234, 234,
  234, 234, 234, 234, 234, 234, 233, 233, 233, 233, 233, 233, 233, 233, 233, 233
]

private def gIntChunk9 : List ℕ := [
  232, 232, 232, 232, 232, 232, 232, 232, 232, 231, 231, 231, 231, 231, 231, 231,
  231, 231, 231, 230, 230, 230, 230, 230, 230, 230, 230, 230, 230, 229, 229, 229,
  229, 229, 229, 229, 229, 229, 229, 229, 228, 228, 228, 228, 228, 228, 228, 228,
  228, 228, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 226, 226, 226,
  226, 226, 226, 226, 226, 226, 226, 226, 225, 225, 225, 225, 225, 225, 225, 225
]

private def gIntChunk10 : List ℕ := [
  225, 225, 225, 225, 224, 224, 224, 224, 224, 224, 224, 224, 224, 224, 224, 224,
  223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 222, 222, 222, 222,
  222, 222, 222, 222, 222, 222, 222, 222, 222, 221, 221, 221, 221, 221, 221, 221,
  221, 221, 221, 221, 221, 221, 220, 220, 220, 220, 220, 220, 220, 220, 220, 220,
  220, 220, 220, 220, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219
]

private def gIntChunk11 : List ℕ := [
  219, 219, 218, 218, 218, 218, 218, 218, 218, 218, 218, 218, 218, 218, 218, 218,
  217, 217, 217, 217, 217, 217, 217, 217, 217, 217, 217, 217, 217, 217, 217, 216,
  216, 216, 216, 216, 216, 216, 216, 216, 216, 216, 216, 216, 216, 216, 215, 215,
  215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 214, 214,
  214, 214, 214, 214, 214, 214, 214, 214, 214, 214, 214, 214, 214, 214, 214, 213
]

private def gIntChunk12 : List ℕ := [
  213, 213, 213, 213, 213, 213, 213, 213, 213, 213, 213, 213, 213, 213, 213, 213,
  212, 212, 212, 212, 212, 212, 212, 212, 212, 212, 212, 212, 212, 212, 212, 212,
  212, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211,
  211, 211, 211, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210,
  210, 210, 210, 210, 210, 210, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209
]

private def gIntChunk13 : List ℕ := [
  209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 208, 208, 208, 208, 208, 208,
  208, 208, 208, 208, 208, 208, 208, 208, 208, 208, 208, 208, 208, 208, 208, 207,
  207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207,
  207, 207, 207, 207, 206, 206, 206, 206, 206, 206, 206, 206, 206, 206, 206, 206,
  206, 206, 206, 206, 206, 206, 206, 206, 206, 206, 205, 205, 205, 205, 205, 205
]

private def gIntChunk14 : List ℕ := [
  205, 205, 205, 205, 205, 205, 205, 205, 205, 205, 205, 205, 205, 205, 205, 205,
  205, 204, 204, 204, 204, 204, 204, 204, 204, 204, 204, 204, 204, 204, 204, 204,
  204, 204, 204, 204, 204, 204, 204, 204, 204, 203, 203, 203, 203, 203, 203, 203,
  203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203,
  203, 203, 202, 202, 202, 202, 202, 202, 202, 202, 202, 202, 202, 202, 202, 202
]

def gInt : List ℕ :=
  gIntChunk0 ++
  gIntChunk1 ++
  gIntChunk2 ++
  gIntChunk3 ++
  gIntChunk4 ++
  gIntChunk5 ++
  gIntChunk6 ++
  gIntChunk7 ++
  gIntChunk8 ++
  gIntChunk9 ++
  gIntChunk10 ++
  gIntChunk11 ++
  gIntChunk12 ++
  gIntChunk13 ++
  gIntChunk14

/-- Exact cubic radial weight h(m) = 186700000 + 1555000*(1199-m) - (1199-m)^3 > 0 on [0, 1200). -/
def hPolyNat (m : ℕ) : ℕ :=
  let u := Nat.sub 1199 m
  Nat.sub (Nat.add 186700000 (Nat.mul 1555000 u)) (Nat.mul u (Nat.mul u u))

def hInt : List ℕ := (List.range 1200).map hPolyNat

/-- 60-bit scaled floor/ceil bounds for Irwin-Hall B-spline moments (k = 49, 48). -/
def e49_0_lo : List ℕ := [
  0, 0, 0, 0,
  0, 0, 0, 0,
  92, 13931, 1201478, 63771126,
  2203365963, 51728062586, 853208422804, 10151925647351,
  88996599303721, 584653263057171, 2917793989844884, 11184025601405694,
  33212433162204394, 76928900441185870, 139684735882277518, 199522593038457408,
  224651122390402977, 199522593038457408, 139684735882277518, 76928900441185870,
  33212433162204394, 11184025601405694, 2917793989844884, 584653263057171,
  88996599303721, 10151925647351, 853208422804, 51728062586,
  2203365963, 63771126, 1201478, 13931,
  92, 0, 0, 0,
  0, 0, 0, 0,
  0
]

def e49_0_hi : List ℕ := [
  1, 1, 1, 1,
  1, 1, 1, 1,
  93, 13932, 1201479, 63771127,
  2203365964, 51728062587, 853208422805, 10151925647352,
  88996599303722, 584653263057172, 2917793989844885, 11184025601405695,
  33212433162204395, 76928900441185871, 139684735882277519, 199522593038457409,
  224651122390402978, 199522593038457409, 139684735882277519, 76928900441185871,
  33212433162204395, 11184025601405695, 2917793989844885, 584653263057172,
  88996599303722, 10151925647352, 853208422805, 51728062587,
  2203365964, 63771127, 1201479, 13932,
  93, 1, 1, 1,
  1, 1, 1, 1,
  1
]

def e49_1mw_lo : List ℕ := [
  0, 0, 0, 0,
  0, 0, 0, 0,
  16, 2786, 264325, 15305070,
  572875150, 14483857524, 255962526841, 3248616207152,
  30258843763265, 210475174700581, 1108761716141056, 4473610240562277,
  13949221928125845, 33848716194121782, 64254978505847658, 95770844658459556,
  112325561195201488, 103751748379997852, 75429757376429859, 43080184247064087,
  19263211234078548, 6710415360843416, 1809032273703828, 374178088356589,
  58737755540456, 6903309440199, 597245895963, 37244205062,
  1630490812, 48466056, 937152, 11145,
  75, 0, 0, 0,
  0, 0, 0, 0,
  0
]

def e48_b0_lo : List ℕ := [
  0, 0, 0, 0,
  0, 0, 0, 0,
  31, 5110, 467469, 25960604,
  927515988, 22285252554, 372730603282, 4459601476653,
  39009034982654, 253848738312942, 1246234991954311, 4667526369682220,
  13454001157584929, 30048475356976359, 52256919080933138, 70998121464693212,
  75491143912501272, 62836540729902059, 40895568549602741, 20754423755992377,
  8177888035297339, 2486749688635191, 578885132646201, 102104130718636,
  13468995728674, 1307360588542, 91490839535, 4499546705,
  150549848, 3287044, 44344, 343,
  1, 0, 0, 0,
  0, 0, 0, 0
]

def e48_b1_lo : List ℕ := [
  0, 0, 0, 0,
  0, 0, 0, 0,
  118, 16836, 1362491, 67684463,
  2182915788, 47703610864, 730270349108, 8039656815201,
  64997480369583, 392403307681599, 1792944422807144, 6266554663369422,
  16894533275274828, 35357469381159437, 57707027122323840, 73668834565400432,
  73668834565400432, 57707027122323840, 35357469381159437, 16894533275274828,
  6266554663369422, 1792944422807144, 392403307681599, 64997480369583,
  8039656815201, 730270349108, 47703610864, 2182915788,
  67684463, 1362491, 16836, 118,
  0, 0, 0, 0,
  0, 0, 0, 0
]

def e48_b2_lo : List ℕ := [
  0, 0, 0, 0,
  0, 0, 0, 1,
  343, 44344, 3287044, 150549848,
  4499546705, 91490839535, 1307360588542, 13468995728674,
  102104130718636, 578885132646201, 2486749688635191, 8177888035297339,
  20754423755992377, 40895568549602741, 62836540729902059, 75491143912501272,
  70998121464693212, 52256919080933138, 30048475356976359, 13454001157584929,
  4667526369682220, 1246234991954311, 253848738312942, 39009034982654,
  4459601476653, 372730603282, 22285252554, 927515988,
  25960604, 467469, 5110, 31,
  0, 0, 0, 0,
  0, 0, 0, 0
]

/-! ### Pure-Nat Kronecker convolution and strict kernel-reducible certificate evaluators -/

def packRev (bits : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | x :: xs, acc =>
    let a1 := Nat.add (Nat.shiftLeft acc bits) x
    match Nat.beq a1 0 with
    | false => packRev bits xs a1
    | true => packRev bits xs 0

def packNat (bits : ℕ) (xs : List ℕ) : ℕ :=
  packRev bits xs.reverse 0

def unpackNat (bits mask : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, v =>
    let hd := Nat.land v mask
    let tl := Nat.shiftRight v bits
    match Nat.beq tl 0 with
    | false => hd :: unpackNat bits mask n tl
    | true => hd :: unpackNat bits mask n 0

def convKronecker (bits outLen : ℕ) (a b : List ℕ) : List ℕ :=
  let pa := packNat bits a
  let pb := packNat bits b
  let prod := Nat.mul pa pb
  let mask := Nat.sub (Nat.shiftLeft 1 bits) 1
  unpackNat bits mask outLen prod

def shrFloor (sh : ℕ) (xs : List ℕ) : List ℕ :=
  xs.map (fun x => Nat.shiftRight x sh)

def shrCeil (sh : ℕ) (xs : List ℕ) : List ℕ :=
  let addend := Nat.sub (Nat.shiftLeft 1 sh) 1
  xs.map (fun x => Nat.shiftRight (Nat.add x addend) sh)

def g2List : List ℕ := gInt.map (fun x => Nat.mul x x)
def L2List : List ℕ := shrFloor 4 (convKronecker 66 1200 g2List g2List)
def U2List : List ℕ := shrCeil 4 (convKronecker 66 1200 g2List g2List)
def L4List : List ℕ := shrFloor 53 (convKronecker 120 1200 L2List L2List)
def U4List : List ℕ := shrCeil 53 (convKronecker 120 1200 U2List U2List)
def L8List : List ℕ := shrFloor 54 (convKronecker 120 1200 L4List L4List)
def U8List : List ℕ := shrCeil 54 (convKronecker 120 1200 U4List U4List)
def L16List : List ℕ := shrFloor 56 (convKronecker 120 1200 L8List L8List)
def U16List : List ℕ := shrCeil 56 (convKronecker 120 1200 U8List U8List)
def L32List : List ℕ := shrFloor 60 (convKronecker 120 1200 L16List L16List)
def U32List : List ℕ := shrCeil 60 (convKronecker 120 1200 U16List U16List)
def L48List : List ℕ := shrFloor 59 (convKronecker 120 1200 L32List L16List)
def U48List : List ℕ := shrCeil 59 (convKronecker 120 1200 U32List U16List)
def L49List : List ℕ := convKronecker 96 1200 L48List g2List
def U49List : List ℕ := convKronecker 96 1200 U48List g2List

def W49_0_hi : List ℕ := convKronecker 160 1200 U49List e49_0_hi
def W49_0_lo : List ℕ := convKronecker 160 1200 L49List e49_0_lo
def W49_1mw_lo : List ℕ := convKronecker 160 1200 L49List e49_1mw_lo
def W48_b0 : List ℕ := convKronecker 128 1200 L48List e48_b0_lo
def W48_b1 : List ℕ := convKronecker 128 1200 L48List e48_b1_lo
def W48_b2 : List ℕ := convKronecker 128 1200 L48List e48_b2_lo

def sumDenLoop : List ℕ → List ℕ → ℕ → ℕ
  | h :: hs, w :: ws, acc =>
    let acc1 := Nat.add acc (Nat.mul (Nat.mul h h) w)
    match Nat.beq acc1 0 with
    | false => sumDenLoop hs ws acc1
    | true => sumDenLoop hs ws 0
  | _, _, acc => acc

def DenHiNat : ℕ := Nat.mul 250000 (sumDenLoop hInt W49_0_hi 0)

def sumDiagLoop : ℕ → List ℕ → List ℕ → List ℕ → ℕ → ℕ
  | n, h :: hs, w0 :: w0s, w1 :: w1s, acc =>
    let coeff := Nat.sub 1299 n
    let term := Nat.mul (Nat.mul h h) (Nat.add (Nat.mul coeff w0) w1)
    let acc1 := Nat.add acc term
    match Nat.beq acc1 0 with
    | false => sumDiagLoop (Nat.add n 1) hs w0s w1s acc1
    | true => sumDiagLoop (Nat.add n 1) hs w0s w1s 0
  | _, _, _, _, acc => acc

def DiagLoNat : ℕ := Nat.mul 200 (sumDiagLoop 0 hInt W49_0_lo W49_1mw_lo 0)

def mkPowG (d : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | i, g :: gs => Nat.mul (Nat.pow i d) g :: mkPowG d (Nat.add i 1) gs

def fVec (d : ℕ) : List ℕ := mkPowG d 0 gInt
def ftVec (d : ℕ) : List ℕ := List.replicate 100 0 ++ (fVec d).drop 100

def sumListStrict : List ℕ → ℕ → ℕ
  | [], acc => acc
  | x :: xs, acc =>
    let a1 := Nat.add acc x
    match Nat.beq a1 0 with
    | false => sumListStrict xs a1
    | true => sumListStrict xs 0

def PmVal (d : ℕ) : ℕ := sumListStrict ((fVec d).take 100) 0

def cumSumsStrict : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, acc =>
    let a1 := Nat.add acc x
    match Nat.beq a1 0 with
    | false => a1 :: cumSumsStrict xs a1
    | true => 0 :: cumSumsStrict xs 0

def buildTUpper (p1 p2 : ℕ) : List ℕ → List ℕ → List ℕ → ℕ → List ℕ
  | x1 :: xs1, x2 :: xs2, c :: cs, prev =>
    let nxt := Nat.add prev (Nat.add (Nat.mul x1 p2) (Nat.add (Nat.mul p1 x2) c))
    match Nat.beq nxt 0 with
    | false => nxt :: buildTUpper p1 p2 xs1 xs2 cs nxt
    | true => 0 :: buildTUpper p1 p2 xs1 xs2 cs 0
  | _, _, _, _ => []

def buildTList (d1 d2 : ℕ) : List ℕ :=
  let v1 := fVec d1
  let v2 := fVec d2
  let s1 := cumSumsStrict (v1.take 100) 0
  let s2 := cumSumsStrict (v2.take 100) 0
  let low := List.zipWith Nat.mul s1 s2
  let p1 := PmVal d1
  let p2 := PmVal d2
  let t100 := Nat.mul p1 p2
  let conv := convKronecker 88 1300 (ftVec d1) (ftVec d2)
  let high := buildTUpper p1 p2 (v1.drop 100) (v2.drop 100) (conv.drop 199) t100
  low ++ high

def coeffOne (d1 d2 x0 x1p x1n x2n y0 y1p y1n y2n : ℕ) : ℕ × ℕ :=
  match d1, d2 with
  | 0, 0 => (Nat.mul x0 y0, 0)
  | 0, 1 => (Nat.add (Nat.mul x0 y1p) (Nat.mul x1p y0), Nat.add (Nat.mul x0 y1n) (Nat.mul x1n y0))
  | 0, 2 => (0, Nat.add (Nat.mul x0 y2n) (Nat.mul x2n y0))
  | 0, 3 => (Nat.add x0 y0, 0)
  | 1, 1 => (Nat.add (Nat.mul x1p y1p) (Nat.mul x1n y1n), Nat.add (Nat.mul x1p y1n) (Nat.mul x1n y1p))
  | 1, 2 => (Nat.add (Nat.mul x1n y2n) (Nat.mul x2n y1n), Nat.add (Nat.mul x1p y2n) (Nat.mul x2n y1p))
  | 1, 3 => (Nat.add x1p y1p, Nat.add x1n y1n)
  | 2, 2 => (Nat.mul x2n y2n, 0)
  | 2, 3 => (0, Nat.add x2n y2n)
  | _, _ => (1, 0)

def dotPairLoop (d1 d2 : ℕ) : ℕ → List ℕ → List ℕ → List ℕ → List ℕ → ℕ → ℕ → ℕ × ℕ
  | v, t :: ts, w0 :: rw0, w1 :: rw1, w2 :: rw2, accP, accN =>
    let v1 := Nat.sub v 1
    let a0 := Nat.sub (Nat.add 186700000 (Nat.mul 1555000 v)) (Nat.mul v (Nat.mul v v))
    let a1p := Nat.mul 3 (Nat.mul v v)
    let a2n := Nat.mul 3 v
    let b0 := Nat.sub (Nat.add 186700000 (Nat.mul 1555000 v1)) (Nat.mul v1 (Nat.mul v1 v1))
    let b1p := Nat.mul 3 (Nat.mul v1 v1)
    let b2n := Nat.mul 3 v1
    let (pa, na) := coeffOne d1 d2 a0 a1p 1555000 a2n a0 a1p 1555000 a2n
    let (pab, nab) := coeffOne d1 d2 a0 a1p 1555000 a2n b0 b1p 1555000 b2n
    let (pb, nb) := coeffOne d1 d2 b0 b1p 1555000 b2n b0 b1p 1555000 b2n
    let rowP := Nat.mul (Nat.mul 2 t) (Nat.add (Nat.mul pa w0) (Nat.add (Nat.mul pab w1) (Nat.mul pb w2)))
    let rowN := Nat.mul (Nat.mul 2 t) (Nat.add (Nat.mul na w0) (Nat.add (Nat.mul nab w1) (Nat.mul nb w2)))
    let p1 := Nat.add accP rowP
    let n1 := Nat.add accN rowN
    match Nat.beq p1 0, Nat.beq n1 0 with
    | false, false => dotPairLoop d1 d2 (Nat.add v 1) ts rw0 rw1 rw2 p1 n1
    | false, true => dotPairLoop d1 d2 (Nat.add v 1) ts rw0 rw1 rw2 p1 0
    | true, false => dotPairLoop d1 d2 (Nat.add v 1) ts rw0 rw1 rw2 0 n1
    | true, true => dotPairLoop d1 d2 (Nat.add v 1) ts rw0 rw1 rw2 0 0
  | _, _, _, _, _, accP, accN => (accP, accN)

def offAllPairs : ℕ × ℕ :=
  let w0r := (W48_b0.take 1199).reverse
  let w1r := (W48_b1.take 1199).reverse
  let w2r := (W48_b2.take 1199).reverse
  let go (d1 d2 : ℕ) (acc : ℕ × ℕ) : ℕ × ℕ :=
    let (p, n) := dotPairLoop d1 d2 1 (buildTList d1 d2) w0r w1r w2r 0 0
    (Nat.add acc.1 p, Nat.add acc.2 n)
  let acc := go 0 0 (0, 0)
  let acc := go 0 1 acc
  let acc := go 0 2 acc
  let acc := go 0 3 acc
  let acc := go 1 1 acc
  let acc := go 1 2 acc
  let acc := go 1 3 acc
  let acc := go 2 2 acc
  let acc := go 2 3 acc
  go 3 3 acc

def OffLoNat : ℕ :=
  let (p, n) := offAllPairs
  Nat.mul 4900 (Nat.sub p n)

/-! ### Exact discrete convolution specification and continuous-scale B-spline integrals -/

def convSpec (a b : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), a i * b (n - i)

def g2Fn (i : ℕ) : ℕ :=
  let x := gInt.getD i 0
  x * x

def dConv : ℕ → ℕ → ℕ
  | 0, j => if j = 0 then 1 else 0
  | k + 1, j => convSpec (dConv k) g2Fn j

/-- Exact rational Irwin-Hall B-spline bin moment mu_{k, r}[m] = int_0^1 w^r B_k(m + w) dw. -/
noncomputable def muBSpline (k r m : ℕ) : ℝ :=
  (1 / ((Nat.factorial (k - 1) : ℕ) : ℝ)) *
    ∑ j ∈ Finset.range (m + 1),
      ((-1 : ℝ) ^ j) * ((Nat.choose k j : ℕ) : ℝ) *
        ∑ s ∈ Finset.range k,
          ((Nat.choose (k - 1) s : ℕ) : ℝ) * (((m - j : ℕ) : ℝ) ^ (k - 1 - s)) /
            (((r + s + 1 : ℕ) : ℝ))

noncomputable def W49Exact0 (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range 49,
    if m ≤ n then (dConv 49 (n - m) : ℝ) * muBSpline 49 0 m else 0

noncomputable def W49Exact1mw (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range 49,
    if m ≤ n then (dConv 49 (n - m) : ℝ) * (muBSpline 49 0 m - muBSpline 49 1 m) else 0

noncomputable def W48ExactB0 (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range 48,
    if m ≤ n then
      (dConv 48 (n - m) : ℝ) * (muBSpline 48 0 m - 2 * muBSpline 48 1 m + muBSpline 48 2 m)
    else 0

noncomputable def W48ExactB1 (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range 48,
    if m ≤ n then
      (dConv 48 (n - m) : ℝ) * (2 * muBSpline 48 1 m - 2 * muBSpline 48 2 m)
    else 0

noncomputable def W48ExactB2 (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range 48,
    if m ≤ n then (dConv 48 (n - m) : ℝ) * muBSpline 48 2 m else 0

/-- Reduction barrier preventing Real.lt from unfolding 1200-term Finset.range sums in WHNF. -/
noncomputable def freezeReal (x : ℝ) : ℝ :=
  @ite ℝ True (Classical.propDecidable True) x 0

lemma freezeReal_eq (x : ℝ) : freezeReal x = x := by
  simp [freezeReal]

noncomputable def DenExact : ℝ :=
  freezeReal (50 * (delta_bin ^ 49) *
    ∑ n ∈ Finset.range N_bin, ((hPolyNat n : ℝ) ^ 2) * W49Exact0 n)

noncomputable def DiagExact : ℝ :=
  freezeReal (50 * (delta_bin ^ 50) *
    ∑ n ∈ Finset.range N_bin,
      ((hPolyNat n : ℝ) ^ 2) *
        (((N_bin + m0_bin - n - 1 : ℕ) : ℝ) * W49Exact0 n + W49Exact1mw n))

def optIIPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  let M := N_bin - n - 1
  ((Finset.range M) ×ˢ (Finset.range M)).filter (fun p => p.1 + p.2 ≤ M + m0_bin - 2)

noncomputable def rowSaa (n : ℕ) : ℝ :=
  ∑ p ∈ optIIPairs n,
    ((hPolyNat (n + p.1) : ℝ) * (gInt.getD p.1 0 : ℝ)) *
    ((hPolyNat (n + p.2) : ℝ) * (gInt.getD p.2 0 : ℝ))

noncomputable def rowSab (n : ℕ) : ℝ :=
  ∑ p ∈ optIIPairs n,
    ((hPolyNat (n + p.1) : ℝ) * (gInt.getD p.1 0 : ℝ)) *
    ((hPolyNat (n + 1 + p.2) : ℝ) * (gInt.getD p.2 0 : ℝ))

noncomputable def rowSbb (n : ℕ) : ℝ :=
  ∑ p ∈ optIIPairs n,
    ((hPolyNat (n + 1 + p.1) : ℝ) * (gInt.getD p.1 0 : ℝ)) *
    ((hPolyNat (n + 1 + p.2) : ℝ) * (gInt.getD p.2 0 : ℝ))

noncomputable def OffExact : ℝ :=
  freezeReal (50 * 49 * (delta_bin ^ 50) *
    ∑ n ∈ Finset.range N_bin,
      (rowSaa n * W48ExactB0 n + rowSab n * W48ExactB1 n + rowSbb n * W48ExactB2 n))

/-! ### Continuous step functions and discrete Maynard-Polymath8b sieve objects -/

noncomputable def gStep (t : ℝ) : ℝ :=
  if 0 ≤ t ∧ t < (N_bin : ℝ) * delta_bin then
    (gInt.getD (Nat.floor (t / delta_bin)) 0 : ℝ)
  else 0

noncomputable def hStep (s : ℝ) : ℝ :=
  if 0 ≤ s ∧ s < (N_bin : ℝ) * delta_bin then
    (hPolyNat (Nat.floor (s / delta_bin)) : ℝ)
  else 0

noncomputable def GStep (m : Fin 50) (t : Fin 50 → ℝ) : ℝ :=
  hStep (∑ j ∈ Finset.univ.erase m, t j) * ∏ j ∈ Finset.univ.erase m, gStep (t j)

noncomputable def FStep (t : Fin 50 → ℝ) : ℝ :=
  if (∑ i : Fin 50, t i) < ((N_bin + m0_bin : ℕ) : ℝ) * delta_bin then
    ∑ m : Fin 50, GStep m t
  else 0

noncomputable def tOf (R : ℕ) (u : Fin 50 → ℕ) (i : Fin 50) : ℝ :=
  Real.log (u i : ℝ) / Real.log (R : ℝ)

noncomputable def Rplus (R : ℕ) : ℕ :=
  Nat.floor ((R : ℝ) ^ ((26 : ℝ) / 25))

noncomputable def Rminus (R : ℕ) : ℕ :=
  Nat.floor ((R : ℝ) ^ ((24 : ℝ) / 25))

noncomputable def Tplus (R W : ℕ) : Finset (Fin 50 → ℕ) :=
  TZPS.TupleBox 50 (Rplus R) W

noncomputable def TplusM (R W : ℕ) (m : Fin 50) : Finset (Fin 50 → ℕ) :=
  (Tplus R W).filter (fun d => d m = 1)

noncomputable def Tminus (R W : ℕ) : Finset (Fin 50 → ℕ) :=
  TZPS.TupleBox 50 (Rminus R) W

noncomputable def TminusM (R W : ℕ) (m : Fin 50) : Finset (Fin 50 → ℕ) :=
  (Tminus R W).filter (fun e => e m = 1)

noncomputable def yWeight (R W : ℕ) (u : Fin 50 → ℕ) : ℝ :=
  if u ∈ Tplus R W then FStep (tOf R u) else 0

noncomputable def lamWeight (R W : ℕ) (d : Fin 50 → ℕ) : ℝ :=
  TZPS.lambdaOfY 50 (Rplus R) W (yWeight R W) d

noncomputable def Ytilde (R W : ℕ) (m : Fin 50) (α : ℝ) (a : Fin 50 → ℕ) : ℝ :=
  if a ∈ TminusM R W m then α * GStep m (tOf R a) else 0

noncomputable def lamTilde (R W : ℕ) (m : Fin 50) (Y : (Fin 50 → ℕ) → ℝ) (e : Fin 50 → ℕ) : ℝ :=
  if e ∈ TminusM R W m then
    (∏ i : Fin 50, (ArithmeticFunction.moebius (e i) : ℝ) * ((e i).totient : ℝ)) *
      ∑ a ∈ (TminusM R W m).filter (fun a => ∀ i : Fin 50, e i ∣ a i),
        Y a / (∏ i : Fin 50, (TZPS.totient2 (a i) : ℝ))
  else 0

noncomputable def lamTildeUnit (R W : ℕ) (m : Fin 50) (e : Fin 50 → ℕ) : ℝ :=
  lamTilde R W m (Ytilde R W m 1) e

noncomputable def Yminus (R W : ℕ) (m : Fin 50) (y : (Fin 50 → ℕ) → ℝ) (a : Fin 50 → ℕ) : ℝ :=
  ∑ rm ∈ TZPS.CoordSqf (Rplus R) W, y (Function.update a m rm) / (rm.totient : ℝ)

noncomputable def Dsqf49 (R W : ℕ) (m : Fin 50) : ℝ :=
  ∑ a ∈ TminusM R W m,
    (GStep m (tOf R a)) ^ 2 / (∏ i : Fin 50, ((a i).totient : ℝ))

noncomputable def Q2bilin (R1 R2 W : ℕ) (m : Fin 50)
    (lam1 lam2 : (Fin 50 → ℕ) → ℝ) : ℝ :=
  ∑ d ∈ (TZPS.TupleBox 50 R1 W).filter (fun d => d m = 1),
    ∑ e ∈ (TZPS.TupleBox 50 R2 W).filter (fun e => e m = 1),
      if ∀ u v : Fin 50, u ≠ v → Nat.Coprime (d u) (e v) then
        lam1 d * lam2 e / (∏ i : Fin 50, ((Nat.lcm (d i) (e i)).totient : ℝ))
      else 0

noncomputable def qbin (Q R d : ℕ) : ℕ :=
  Nat.floor ((Q : ℝ) * Real.log (d : ℝ) / (delta_bin * Real.log (R : ℝ)))

def irwinHallCount (k Q t : ℕ) : ℕ :=
  ((Fintype.piFinset (fun _ : Fin k => Finset.range Q)).filter
    (fun u => (∑ i : Fin k, u i) = t)).card

end Polymath246

