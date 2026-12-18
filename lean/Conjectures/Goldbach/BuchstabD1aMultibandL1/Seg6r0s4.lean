import Mathlib
namespace ChenMass.Pack.Hybrid
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem series6_16 {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (e b m H ν x0 x1 x2 x3 x4 x5 : K) (he : 0 < e) (hb : 499970*e-ν ≤ b) (hb0 : 0 ≤ b) (hm : m ≤ 332800*e) (hl : 333000*e ≤ ν) (hu : ν ≤ 500000*e)
    (h0 : x0 ≤ 90000*e)
    (h1 : x1 ≤ x0)
    (h2 : x2 ≤ x1)
    (h3 : x3 ≤ x2)
    (h4 : x4 ≤ x3)
    (h5 : x5 ≤ x4)
    (h6 : 0 ≤ x5)
    (h7 : m + (x0 + x1 + x2 + x3 + x4 + x5) + x5 ≤ H)
    (h8 : 2*(499835*e + (1248617*e-2*H)) < 2*m + 2*(x0 + x1 + x2 + x3 + x4 + x5) + 3*x5)
    (h9 : m + (0) + 3*x0 ≤ H)
    (h10 : m + (x0 + x1) + 3*x2 ≤ H)
    (h11 : m + (x0 + x1 + x2 + x3) + 3*x4 ≤ H)
    (hz : (200000*e ≤ m ∧ m ≤ 210000*e ∧ H = 572250*e) ∨
      (210000*e ≤ m ∧ m ≤ 220000*e ∧ H = 570750*e) ∨
      (220000*e ≤ m ∧ m ≤ 230000*e ∧ H = 571500*e) ∨
      (230000*e ≤ m ∧ m ≤ 240000*e ∧ H = 572750*e) ∨
      (240000*e ≤ m ∧ m ≤ 250000*e ∧ H = 574000*e) ∨
      (320000*e ≤ m ∧ m ≤ 330000*e ∧ H = 574500*e) ∨
      (330000*e ≤ m ∧ m ≤ 340000*e ∧ H = 575250*e)) :
    False := by
  grind (splits := 5000) (ematch := 0)

end ChenMass.Pack.Hybrid
