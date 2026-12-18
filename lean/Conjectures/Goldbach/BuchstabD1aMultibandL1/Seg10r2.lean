import Mathlib
namespace ChenMass.Pack.Hybrid
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem series10_2 {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (e b m H ν x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : K) (he : 0 < e) (hb : 499970*e-ν ≤ b) (hb0 : 0 ≤ b) (hm : m ≤ 332800*e) (hl : 333000*e ≤ ν) (hu : ν ≤ 500000*e)
    (h0 : x0 ≤ 90000*e)
    (h1 : x1 ≤ x0)
    (h2 : x2 ≤ x1)
    (h3 : x3 ≤ x2)
    (h4 : x4 ≤ x3)
    (h5 : x5 ≤ x4)
    (h6 : x6 ≤ x5)
    (h7 : x7 ≤ x6)
    (h8 : x8 ≤ x7)
    (h9 : x9 ≤ x8)
    (h10 : 0 ≤ x9)
    (h11 : m + (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9) + x9 ≤ H)
    (h12 : 2*(499835*e + (1248617*e-2*H)) < 2*m + 2*(x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9) + 3*x9)
    (h13 : m + (0) + 3*x0 ≤ H)
    (h14 : m + (x0 + x1) + 3*x2 ≤ H)
    (h15 : m + (x0 + x1 + x2 + x3) + 3*x4 ≤ H)
    (h16 : m + (x0 + x1 + x2 + x3 + x4 + x5) + 3*x6 ≤ H)
    (h17 : m + (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7) + 3*x8 ≤ H)
    (hz : (180000*e ≤ m ∧ m ≤ 190000*e ∧ H = 577250*e)) :
    (x0 + x1 + x2 + x3 + x7 + x8 + x9 ≤ ν - 135*e - m ∧ 2*(0) + (x4 + x5) ≤ 2*b ∧ 2*(x6) + (x4 + x5) ≤ 2*(1248617*e - 2*H) ∧ x4 + x5 + x6 ≤ H + 135*e - ν) ∨
    (x0 + x1 + x2 ≤ ν - 135*e - m ∧ 2*(x3 + x4) + (x5 + x6 + x7 + x8 + x9) ≤ 2*b ∧ 2*(0) + (x5 + x6 + x7 + x8 + x9) ≤ 2*(1248617*e - 2*H) ∧ x3 + x4 + x5 + x6 + x7 + x8 + x9 ≤ H + 135*e - ν) ∨
    (x0 + x1 + x2 + x7 + x8 ≤ ν - 135*e - m ∧ 2*(x3 + x4) + (x5 + x6) ≤ 2*b ∧ 2*(x9) + (x5 + x6) ≤ 2*(1248617*e - 2*H) ∧ x3 + x4 + x5 + x6 + x9 ≤ H + 135*e - ν) ∨
    (x0 + x1 + x2 + x7 ≤ ν - 135*e - m ∧ 2*(x3 + x4 + x8) + (x9) ≤ 2*b ∧ 2*(x5 + x6) + (x9) ≤ 2*(1248617*e - 2*H) ∧ x3 + x4 + x5 + x6 + x8 + x9 ≤ H + 135*e - ν) ∨
    (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 ≤ ν - 135*e - m ∧ 2*(0) + (0) ≤ 2*b ∧ 2*(x8 + x9) + (0) ≤ 2*(1248617*e - 2*H) ∧ x8 + x9 ≤ H + 135*e - ν) ∨
    (x0 + x1 + x2 + x3 + x4 + x5 + x6 ≤ ν - 135*e - m ∧ 2*(0) + (x7) ≤ 2*b ∧ 2*(x8 + x9) + (x7) ≤ 2*(1248617*e - 2*H) ∧ x7 + x8 + x9 ≤ H + 135*e - ν) ∨
    (x0 + x1 + x2 + x8 ≤ ν - 135*e - m ∧ 2*(x3 + x9) + (x4 + x5 + x6) ≤ 2*b ∧ 2*(x7) + (x4 + x5 + x6) ≤ 2*(1248617*e - 2*H) ∧ x3 + x4 + x5 + x6 + x7 + x9 ≤ H + 135*e - ν) ∨
    (x0 + x1 + x2 + x3 + x4 ≤ ν - 135*e - m ∧ 2*(0) + (x5 + x6 + x7 + x8 + x9) ≤ 2*b ∧ 2*(0) + (x5 + x6 + x7 + x8 + x9) ≤ 2*(1248617*e - 2*H) ∧ x5 + x6 + x7 + x8 + x9 ≤ H + 135*e - ν) ∨
    (x0 + x1 + x2 + x3 + x8 + x9 ≤ ν - 135*e - m ∧ 2*(x4) + (x5) ≤ 2*b ∧ 2*(x6 + x7) + (x5) ≤ 2*(1248617*e - 2*H) ∧ x4 + x5 + x6 + x7 ≤ H + 135*e - ν) ∨
    (x0 + x1 + x2 + x3 + x4 + x7 ≤ ν - 135*e - m ∧ 2*(x8) + (x9) ≤ 2*b ∧ 2*(x5 + x6) + (x9) ≤ 2*(1248617*e - 2*H) ∧ x5 + x6 + x8 + x9 ≤ H + 135*e - ν) ∨
    (x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 ≤ ν - 135*e - m ∧ 2*(0) + (x9) ≤ 2*b ∧ 2*(x0) + (x9) ≤ 2*(1248617*e - 2*H) ∧ x0 + x9 ≤ H + 135*e - ν) := by
  grind (splits := 5000) (ematch := 0)

end ChenMass.Pack.Hybrid
