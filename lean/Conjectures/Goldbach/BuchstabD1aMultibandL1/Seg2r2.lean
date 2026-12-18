import Mathlib
namespace ChenMass.Pack.Hybrid
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem series2_2 {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (e b m H ν x0 x1 : K) (he : 0 < e) (hb : 499970*e-ν ≤ b) (hb0 : 0 ≤ b) (hm : m ≤ 332800*e) (hl : 333000*e ≤ ν) (hu : ν ≤ 500000*e)
    (h0 : x0 ≤ 90000*e)
    (h1 : x1 ≤ x0)
    (h2 : 0 ≤ x1)
    (h3 : m + (x0 + x1) + x1 ≤ H)
    (h4 : 2*(499835*e + (1248617*e-2*H)) < 2*m + 2*(x0 + x1) + 3*x1)
    (h5 : m + (0) + 3*x0 ≤ H)
    (hz : (300000*e ≤ m ∧ m ≤ 310000*e ∧ H = 576250*e)) :
    (x0 ≤ ν - 135*e - m ∧ 2*(0) + (0) ≤ 2*b ∧ 2*(x1) + (0) ≤ 2*(1248617*e - 2*H) ∧ x1 ≤ H + 135*e - ν) ∨
    (x0 + x1 ≤ ν - 135*e - m ∧ 2*(0) + (0) ≤ 2*b ∧ 2*(0) + (0) ≤ 2*(1248617*e - 2*H) ∧ 0 ≤ H + 135*e - ν) ∨
    (0 ≤ ν - 135*e - m ∧ 2*(0) + (x0 + x1) ≤ 2*b ∧ 2*(0) + (x0 + x1) ≤ 2*(1248617*e - 2*H) ∧ x0 + x1 ≤ H + 135*e - ν) := by
  grind (splits := 5000) (ematch := 0)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem series2_6 {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (e b m H ν x0 x1 : K) (he : 0 < e) (hb : 499970*e-ν ≤ b) (hb0 : 0 ≤ b) (hm : m ≤ 332800*e) (hl : 333000*e ≤ ν) (hu : ν ≤ 500000*e)
    (h0 : x0 ≤ 90000*e)
    (h1 : x1 ≤ x0)
    (h2 : 0 ≤ x1)
    (h3 : m + (x0 + x1) + x1 ≤ H)
    (h4 : 2*(499835*e + (1248617*e-2*H)) < 2*m + 2*(x0 + x1) + 3*x1)
    (h5 : m + (0) + 3*x0 ≤ H)
    (hz : (110000*e ≤ m ∧ m ≤ 120000*e ∧ H = 574500*e) ∨
      (120000*e ≤ m ∧ m ≤ 130000*e ∧ H = 574500*e) ∨
      (130000*e ≤ m ∧ m ≤ 140000*e ∧ H = 574750*e) ∨
      (140000*e ≤ m ∧ m ≤ 150000*e ∧ H = 575750*e) ∨
      (150000*e ≤ m ∧ m ≤ 160000*e ∧ H = 576250*e) ∨
      (160000*e ≤ m ∧ m ≤ 170000*e ∧ H = 576750*e) ∨
      (170000*e ≤ m ∧ m ≤ 180000*e ∧ H = 577250*e) ∨
      (180000*e ≤ m ∧ m ≤ 190000*e ∧ H = 577250*e) ∨
      (190000*e ≤ m ∧ m ≤ 200000*e ∧ H = 574750*e) ∨
      (200000*e ≤ m ∧ m ≤ 210000*e ∧ H = 572250*e) ∨
      (210000*e ≤ m ∧ m ≤ 220000*e ∧ H = 570750*e) ∨
      (220000*e ≤ m ∧ m ≤ 230000*e ∧ H = 571500*e) ∨
      (230000*e ≤ m ∧ m ≤ 240000*e ∧ H = 572750*e) ∨
      (240000*e ≤ m ∧ m ≤ 250000*e ∧ H = 574000*e) ∨
      (250000*e ≤ m ∧ m ≤ 260000*e ∧ H = 575250*e) ∨
      (260000*e ≤ m ∧ m ≤ 270000*e ∧ H = 576250*e) ∨
      (270000*e ≤ m ∧ m ≤ 280000*e ∧ H = 576250*e)) :
    False := by
  grind (splits := 5000) (ematch := 0)

end ChenMass.Pack.Hybrid
