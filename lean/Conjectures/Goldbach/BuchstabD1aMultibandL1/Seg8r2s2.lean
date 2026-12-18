import Mathlib
namespace ChenMass.Pack.Hybrid
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem series8_10 {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (e b m H ν x0 x1 x2 x3 x4 x5 x6 x7 : K) (he : 0 < e) (hb : 499970*e-ν ≤ b) (hb0 : 0 ≤ b) (hm : m ≤ 332800*e) (hl : 333000*e ≤ ν) (hu : ν ≤ 500000*e)
    (h0 : x0 ≤ 90000*e)
    (h1 : x1 ≤ x0)
    (h2 : x2 ≤ x1)
    (h3 : x3 ≤ x2)
    (h4 : x4 ≤ x3)
    (h5 : x5 ≤ x4)
    (h6 : x6 ≤ x5)
    (h7 : x7 ≤ x6)
    (h8 : 0 ≤ x7)
    (h9 : m + (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7) + x7 ≤ H)
    (h10 : 2*(499835*e + (1248617*e-2*H)) < 2*m + 2*(x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7) + 3*x7)
    (h11 : m + (0) + 3*x0 ≤ H)
    (h12 : m + (x0 + x1) + 3*x2 ≤ H)
    (h13 : m + (x0 + x1 + x2 + x3) + 3*x4 ≤ H)
    (h14 : m + (x0 + x1 + x2 + x3 + x4 + x5) + 3*x6 ≤ H)
    (hz : (190000*e ≤ m ∧ m ≤ 200000*e ∧ H = 574750*e) ∨
      (200000*e ≤ m ∧ m ≤ 210000*e ∧ H = 572250*e) ∨
      (210000*e ≤ m ∧ m ≤ 220000*e ∧ H = 570750*e) ∨
      (220000*e ≤ m ∧ m ≤ 230000*e ∧ H = 571500*e) ∨
      (230000*e ≤ m ∧ m ≤ 240000*e ∧ H = 572750*e) ∨
      (240000*e ≤ m ∧ m ≤ 250000*e ∧ H = 574000*e) ∨
      (250000*e ≤ m ∧ m ≤ 260000*e ∧ H = 575250*e) ∨
      (260000*e ≤ m ∧ m ≤ 270000*e ∧ H = 576250*e) ∨
      (270000*e ≤ m ∧ m ≤ 280000*e ∧ H = 576250*e) ∨
      (300000*e ≤ m ∧ m ≤ 310000*e ∧ H = 576250*e) ∨
      (310000*e ≤ m ∧ m ≤ 320000*e ∧ H = 576500*e) ∨
      (320000*e ≤ m ∧ m ≤ 330000*e ∧ H = 574500*e) ∨
      (330000*e ≤ m ∧ m ≤ 340000*e ∧ H = 575250*e)) :
    False := by
  grind (splits := 5000) (ematch := 0)

end ChenMass.Pack.Hybrid
