import Mathlib
namespace ChenMass.Pack.Hybrid
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem series4_0 {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (e b m H ν x0 x1 x2 x3 : K) (he : 0 < e) (hb : 499970*e-ν ≤ b) (hb0 : 0 ≤ b) (hm : m ≤ 332800*e) (hl : 333000*e ≤ ν) (hu : ν ≤ 500000*e)
    (h0 : x0 ≤ 90000*e)
    (h1 : x1 ≤ x0)
    (h2 : x2 ≤ x1)
    (h3 : x3 ≤ x2)
    (h4 : 0 ≤ x3)
    (h5 : m + (x0 + x1 + x2 + x3) + x3 ≤ H)
    (h6 : 2*(499835*e + (1248617*e-2*H)) < 2*m + 2*(x0 + x1 + x2 + x3) + 3*x3)
    (h7 : m + (0) + 3*x0 ≤ H)
    (h8 : m + (x0 + x1) + 3*x2 ≤ H)
    (hz : (110000*e ≤ m ∧ m ≤ 120000*e ∧ H = 574500*e)) :
    (x1 + x2 ≤ ν - 135*e - m ∧ 2*(x3) + (0) ≤ 2*b ∧ 2*(x0) + (0) ≤ 2*(1248617*e - 2*H) ∧ x0 + x3 ≤ H + 135*e - ν) ∨
    (x1 + x2 + x3 ≤ ν - 135*e - m ∧ 2*(0) + (0) ≤ 2*b ∧ 2*(x0) + (0) ≤ 2*(1248617*e - 2*H) ∧ x0 ≤ H + 135*e - ν) ∨
    (x0 + x1 + x2 + x3 ≤ ν - 135*e - m ∧ 2*(0) + (0) ≤ 2*b ∧ 2*(0) + (0) ≤ 2*(1248617*e - 2*H) ∧ 0 ≤ H + 135*e - ν) := by
  grind (splits := 5000) (ematch := 0)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem series4_4 {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (e b m H ν x0 x1 x2 x3 : K) (he : 0 < e) (hb : 499970*e-ν ≤ b) (hb0 : 0 ≤ b) (hm : m ≤ 332800*e) (hl : 333000*e ≤ ν) (hu : ν ≤ 500000*e)
    (h0 : x0 ≤ 90000*e)
    (h1 : x1 ≤ x0)
    (h2 : x2 ≤ x1)
    (h3 : x3 ≤ x2)
    (h4 : 0 ≤ x3)
    (h5 : m + (x0 + x1 + x2 + x3) + x3 ≤ H)
    (h6 : 2*(499835*e + (1248617*e-2*H)) < 2*m + 2*(x0 + x1 + x2 + x3) + 3*x3)
    (h7 : m + (0) + 3*x0 ≤ H)
    (h8 : m + (x0 + x1) + 3*x2 ≤ H)
    (hz : (150000*e ≤ m ∧ m ≤ 160000*e ∧ H = 576250*e)) :
    (x0 + x1 + x2 ≤ ν - 135*e - m ∧ 2*(0) + (0) ≤ 2*b ∧ 2*(x3) + (0) ≤ 2*(1248617*e - 2*H) ∧ x3 ≤ H + 135*e - ν) ∨
    (x1 + x2 ≤ ν - 135*e - m ∧ 2*(x3) + (0) ≤ 2*b ∧ 2*(x0) + (0) ≤ 2*(1248617*e - 2*H) ∧ x0 + x3 ≤ H + 135*e - ν) ∨
    (x0 + x1 + x2 + x3 ≤ ν - 135*e - m ∧ 2*(0) + (0) ≤ 2*b ∧ 2*(0) + (0) ≤ 2*(1248617*e - 2*H) ∧ 0 ≤ H + 135*e - ν) ∨
    (x1 + x2 + x3 ≤ ν - 135*e - m ∧ 2*(0) + (0) ≤ 2*b ∧ 2*(x0) + (0) ≤ 2*(1248617*e - 2*H) ∧ x0 ≤ H + 135*e - ν) := by
  grind (splits := 5000) (ematch := 0)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem series4_8 {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (e b m H ν x0 x1 x2 x3 : K) (he : 0 < e) (hb : 499970*e-ν ≤ b) (hb0 : 0 ≤ b) (hm : m ≤ 332800*e) (hl : 333000*e ≤ ν) (hu : ν ≤ 500000*e)
    (h0 : x0 ≤ 90000*e)
    (h1 : x1 ≤ x0)
    (h2 : x2 ≤ x1)
    (h3 : x3 ≤ x2)
    (h4 : 0 ≤ x3)
    (h5 : m + (x0 + x1 + x2 + x3) + x3 ≤ H)
    (h6 : 2*(499835*e + (1248617*e-2*H)) < 2*m + 2*(x0 + x1 + x2 + x3) + 3*x3)
    (h7 : m + (0) + 3*x0 ≤ H)
    (h8 : m + (x0 + x1) + 3*x2 ≤ H)
    (hz : (190000*e ≤ m ∧ m ≤ 200000*e ∧ H = 574750*e)) :
    (x1 + x2 ≤ ν - 135*e - m ∧ 2*(x3) + (0) ≤ 2*b ∧ 2*(x0) + (0) ≤ 2*(1248617*e - 2*H) ∧ x0 + x3 ≤ H + 135*e - ν) ∨
    (x0 + x1 + x2 + x3 ≤ ν - 135*e - m ∧ 2*(0) + (0) ≤ 2*b ∧ 2*(0) + (0) ≤ 2*(1248617*e - 2*H) ∧ 0 ≤ H + 135*e - ν) ∨
    (x1 + x2 + x3 ≤ ν - 135*e - m ∧ 2*(0) + (0) ≤ 2*b ∧ 2*(x0) + (0) ≤ 2*(1248617*e - 2*H) ∧ x0 ≤ H + 135*e - ν) ∨
    (x0 + x1 + x2 ≤ ν - 135*e - m ∧ 2*(0) + (0) ≤ 2*b ∧ 2*(x3) + (0) ≤ 2*(1248617*e - 2*H) ∧ x3 ≤ H + 135*e - ν) ∨
    (x1 ≤ ν - 135*e - m ∧ 2*(x2 + x3) + (0) ≤ 2*b ∧ 2*(x0) + (0) ≤ 2*(1248617*e - 2*H) ∧ x0 + x2 + x3 ≤ H + 135*e - ν) := by
  grind (splits := 5000) (ematch := 0)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem series4_12 {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (e b m H ν x0 x1 x2 x3 : K) (he : 0 < e) (hb : 499970*e-ν ≤ b) (hb0 : 0 ≤ b) (hm : m ≤ 332800*e) (hl : 333000*e ≤ ν) (hu : ν ≤ 500000*e)
    (h0 : x0 ≤ 90000*e)
    (h1 : x1 ≤ x0)
    (h2 : x2 ≤ x1)
    (h3 : x3 ≤ x2)
    (h4 : 0 ≤ x3)
    (h5 : m + (x0 + x1 + x2 + x3) + x3 ≤ H)
    (h6 : 2*(499835*e + (1248617*e-2*H)) < 2*m + 2*(x0 + x1 + x2 + x3) + 3*x3)
    (h7 : m + (0) + 3*x0 ≤ H)
    (h8 : m + (x0 + x1) + 3*x2 ≤ H)
    (hz : (240000*e ≤ m ∧ m ≤ 250000*e ∧ H = 574000*e)) :
    (x0 ≤ ν - 135*e - m ∧ 2*(0) + (x1 + x2 + x3) ≤ 2*b ∧ 2*(0) + (x1 + x2 + x3) ≤ 2*(1248617*e - 2*H) ∧ x1 + x2 + x3 ≤ H + 135*e - ν) ∨
    (x3 ≤ ν - 135*e - m ∧ 2*(x1 + x2) + (0) ≤ 2*b ∧ 2*(x0) + (0) ≤ 2*(1248617*e - 2*H) ∧ x0 + x1 + x2 ≤ H + 135*e - ν) ∨
    (x1 + x2 + x3 ≤ ν - 135*e - m ∧ 2*(0) + (0) ≤ 2*b ∧ 2*(x0) + (0) ≤ 2*(1248617*e - 2*H) ∧ x0 ≤ H + 135*e - ν) ∨
    (x1 + x2 ≤ ν - 135*e - m ∧ 2*(x3) + (0) ≤ 2*b ∧ 2*(x0) + (0) ≤ 2*(1248617*e - 2*H) ∧ x0 + x3 ≤ H + 135*e - ν) ∨
    (x0 + x1 ≤ ν - 135*e - m ∧ 2*(0) + (x2) ≤ 2*b ∧ 2*(x3) + (x2) ≤ 2*(1248617*e - 2*H) ∧ x2 + x3 ≤ H + 135*e - ν) ∨
    (x0 + x1 + x2 ≤ ν - 135*e - m ∧ 2*(0) + (0) ≤ 2*b ∧ 2*(x3) + (0) ≤ 2*(1248617*e - 2*H) ∧ x3 ≤ H + 135*e - ν) := by
  grind (splits := 5000) (ematch := 0)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem series4_16 {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (e b m H ν x0 x1 x2 x3 : K) (he : 0 < e) (hb : 499970*e-ν ≤ b) (hb0 : 0 ≤ b) (hm : m ≤ 332800*e) (hl : 333000*e ≤ ν) (hu : ν ≤ 500000*e)
    (h0 : x0 ≤ 90000*e)
    (h1 : x1 ≤ x0)
    (h2 : x2 ≤ x1)
    (h3 : x3 ≤ x2)
    (h4 : 0 ≤ x3)
    (h5 : m + (x0 + x1 + x2 + x3) + x3 ≤ H)
    (h6 : 2*(499835*e + (1248617*e-2*H)) < 2*m + 2*(x0 + x1 + x2 + x3) + 3*x3)
    (h7 : m + (0) + 3*x0 ≤ H)
    (h8 : m + (x0 + x1) + 3*x2 ≤ H)
    (hz : (280000*e ≤ m ∧ m ≤ 290000*e ∧ H = 577750*e)) :
    (x1 + x2 ≤ ν - 135*e - m ∧ 2*(x3) + (0) ≤ 2*b ∧ 2*(x0) + (0) ≤ 2*(1248617*e - 2*H) ∧ x0 + x3 ≤ H + 135*e - ν) ∨
    (0 ≤ ν - 135*e - m ∧ 2*(x1 + x2 + x3) + (0) ≤ 2*b ∧ 2*(x0) + (0) ≤ 2*(1248617*e - 2*H) ∧ x0 + x1 + x2 + x3 ≤ H + 135*e - ν) ∨
    (x3 ≤ ν - 135*e - m ∧ 2*(x1 + x2) + (0) ≤ 2*b ∧ 2*(x0) + (0) ≤ 2*(1248617*e - 2*H) ∧ x0 + x1 + x2 ≤ H + 135*e - ν) ∨
    (0 ≤ ν - 135*e - m ∧ 2*(x0) + (x1 + x2 + x3) ≤ 2*b ∧ 2*(0) + (x1 + x2 + x3) ≤ 2*(1248617*e - 2*H) ∧ x0 + x1 + x2 + x3 ≤ H + 135*e - ν) ∨
    (x0 + x1 + x2 ≤ ν - 135*e - m ∧ 2*(0) + (0) ≤ 2*b ∧ 2*(x3) + (0) ≤ 2*(1248617*e - 2*H) ∧ x3 ≤ H + 135*e - ν) ∨
    (x0 ≤ ν - 135*e - m ∧ 2*(0) + (x1 + x2 + x3) ≤ 2*b ∧ 2*(0) + (x1 + x2 + x3) ≤ 2*(1248617*e - 2*H) ∧ x1 + x2 + x3 ≤ H + 135*e - ν) ∨
    (x0 + x1 ≤ ν - 135*e - m ∧ 2*(0) + (0) ≤ 2*b ∧ 2*(x2 + x3) + (0) ≤ 2*(1248617*e - 2*H) ∧ x2 + x3 ≤ H + 135*e - ν) ∨
    (x0 + x2 ≤ ν - 135*e - m ∧ 2*(0) + (x3) ≤ 2*b ∧ 2*(x1) + (x3) ≤ 2*(1248617*e - 2*H) ∧ x1 + x3 ≤ H + 135*e - ν) ∨
    (x1 + x2 + x3 ≤ ν - 135*e - m ∧ 2*(0) + (0) ≤ 2*b ∧ 2*(x0) + (0) ≤ 2*(1248617*e - 2*H) ∧ x0 ≤ H + 135*e - ν) ∨
    (x2 + x3 ≤ ν - 135*e - m ∧ 2*(0) + (x0 + x1) ≤ 2*b ∧ 2*(0) + (x0 + x1) ≤ 2*(1248617*e - 2*H) ∧ x0 + x1 ≤ H + 135*e - ν) ∨
    (x0 + x1 ≤ ν - 135*e - m ∧ 2*(0) + (x2) ≤ 2*b ∧ 2*(x3) + (x2) ≤ 2*(1248617*e - 2*H) ∧ x2 + x3 ≤ H + 135*e - ν) ∨
    (x3 ≤ ν - 135*e - m ∧ 2*(x0) + (x1) ≤ 2*b ∧ 2*(x2) + (x1) ≤ 2*(1248617*e - 2*H) ∧ x0 + x1 + x2 ≤ H + 135*e - ν) := by
  grind (splits := 5000) (ematch := 0)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem series4_20 {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (e b m H ν x0 x1 x2 x3 : K) (he : 0 < e) (hb : 499970*e-ν ≤ b) (hb0 : 0 ≤ b) (hm : m ≤ 332800*e) (hl : 333000*e ≤ ν) (hu : ν ≤ 500000*e)
    (h0 : x0 ≤ 90000*e)
    (h1 : x1 ≤ x0)
    (h2 : x2 ≤ x1)
    (h3 : x3 ≤ x2)
    (h4 : 0 ≤ x3)
    (h5 : m + (x0 + x1 + x2 + x3) + x3 ≤ H)
    (h6 : 2*(499835*e + (1248617*e-2*H)) < 2*m + 2*(x0 + x1 + x2 + x3) + 3*x3)
    (h7 : m + (0) + 3*x0 ≤ H)
    (h8 : m + (x0 + x1) + 3*x2 ≤ H)
    (hz : (320000*e ≤ m ∧ m ≤ 330000*e ∧ H = 574500*e)) :
    (x0 + x1 + x2 ≤ ν - 135*e - m ∧ 2*(0) + (0) ≤ 2*b ∧ 2*(x3) + (0) ≤ 2*(1248617*e - 2*H) ∧ x3 ≤ H + 135*e - ν) ∨
    (x3 ≤ ν - 135*e - m ∧ 2*(x0) + (x1) ≤ 2*b ∧ 2*(x2) + (x1) ≤ 2*(1248617*e - 2*H) ∧ x0 + x1 + x2 ≤ H + 135*e - ν) ∨
    (x0 + x1 ≤ ν - 135*e - m ∧ 2*(0) + (x2) ≤ 2*b ∧ 2*(x3) + (x2) ≤ 2*(1248617*e - 2*H) ∧ x2 + x3 ≤ H + 135*e - ν) ∨
    (x2 + x3 ≤ ν - 135*e - m ∧ 2*(0) + (x0 + x1) ≤ 2*b ∧ 2*(0) + (x0 + x1) ≤ 2*(1248617*e - 2*H) ∧ x0 + x1 ≤ H + 135*e - ν) ∨
    (0 ≤ ν - 135*e - m ∧ 2*(x0) + (x1 + x2 + x3) ≤ 2*b ∧ 2*(0) + (x1 + x2 + x3) ≤ 2*(1248617*e - 2*H) ∧ x0 + x1 + x2 + x3 ≤ H + 135*e - ν) := by
  grind (splits := 5000) (ematch := 0)

end ChenMass.Pack.Hybrid
