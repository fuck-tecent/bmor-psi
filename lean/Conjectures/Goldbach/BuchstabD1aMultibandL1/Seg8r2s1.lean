import Mathlib
namespace ChenMass.Pack.Hybrid
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem series8_6 {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (e b m H ν x0 x1 x2 x3 x4 x5 x6 x7 : K) (he : 0 < e) (hb : 499970*e-ν ≤ b) (hb0 : 0 ≤ b) (hm : m ≤ 332800*e) (hl : 333000*e ≤ ν) (hu : ν ≤ 500000*e)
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
    (hz : (170000*e ≤ m ∧ m ≤ 180000*e ∧ H = 577250*e)) :
    (x0 + x1 + x3 ≤ ν - 135*e - m ∧ 2*(x4) + (x2 + x5 + x6 + x7) ≤ 2*b ∧ 2*(0) + (x2 + x5 + x6 + x7) ≤ 2*(1248617*e - 2*H) ∧ x2 + x4 + x5 + x6 + x7 ≤ H + 135*e - ν) ∨
    (x1 + x2 + x3 + x4 ≤ ν - 135*e - m ∧ 2*(x0) + (x5 + x6) ≤ 2*b ∧ 2*(x7) + (x5 + x6) ≤ 2*(1248617*e - 2*H) ∧ x0 + x5 + x6 + x7 ≤ H + 135*e - ν) ∨
    (x0 + x1 + x2 + x3 + x4 + x5 + x6 ≤ ν - 135*e - m ∧ 2*(0) + (0) ≤ 2*b ∧ 2*(x7) + (0) ≤ 2*(1248617*e - 2*H) ∧ x7 ≤ H + 135*e - ν) ∨
    (x0 + x1 + x2 + x5 + x6 ≤ ν - 135*e - m ∧ 2*(0) + (x3 + x7) ≤ 2*b ∧ 2*(x4) + (x3 + x7) ≤ 2*(1248617*e - 2*H) ∧ x3 + x4 + x7 ≤ H + 135*e - ν) ∨
    (x0 + x1 + x6 + x7 ≤ ν - 135*e - m ∧ 2*(x2 + x3) + (0) ≤ 2*b ∧ 2*(x4 + x5) + (0) ≤ 2*(1248617*e - 2*H) ∧ x2 + x3 + x4 + x5 ≤ H + 135*e - ν) ∨
    (x0 + x2 + x3 ≤ ν - 135*e - m ∧ 2*(x1 + x4 + x5) + (0) ≤ 2*b ∧ 2*(x6 + x7) + (0) ≤ 2*(1248617*e - 2*H) ∧ x1 + x4 + x5 + x6 + x7 ≤ H + 135*e - ν) ∨
    (x0 + x4 + x5 + x6 ≤ ν - 135*e - m ∧ 2*(x1) + (x2 + x3) ≤ 2*b ∧ 2*(x7) + (x2 + x3) ≤ 2*(1248617*e - 2*H) ∧ x1 + x2 + x3 + x7 ≤ H + 135*e - ν) ∨
    (x0 + x3 + x4 + x5 + x6 + x7 ≤ ν - 135*e - m ∧ 2*(0) + (x1) ≤ 2*b ∧ 2*(x2) + (x1) ≤ 2*(1248617*e - 2*H) ∧ x1 + x2 ≤ H + 135*e - ν) ∨
    (x1 + x2 + x3 ≤ ν - 135*e - m ∧ 2*(x0) + (x4 + x5 + x6) ≤ 2*b ∧ 2*(x7) + (x4 + x5 + x6) ≤ 2*(1248617*e - 2*H) ∧ x0 + x4 + x5 + x6 + x7 ≤ H + 135*e - ν) ∨
    (x0 + x1 + x2 + x3 + x4 ≤ ν - 135*e - m ∧ 2*(0) + (x5 + x6) ≤ 2*b ∧ 2*(x7) + (x5 + x6) ≤ 2*(1248617*e - 2*H) ∧ x5 + x6 + x7 ≤ H + 135*e - ν) ∨
    (x0 + x1 + x5 + x6 ≤ ν - 135*e - m ∧ 2*(x2) + (x3 + x7) ≤ 2*b ∧ 2*(x4) + (x3 + x7) ≤ 2*(1248617*e - 2*H) ∧ x2 + x3 + x4 + x7 ≤ H + 135*e - ν) ∨
    (x0 + x2 + x3 + x4 + x5 ≤ ν - 135*e - m ∧ 2*(0) + (x1 + x6) ≤ 2*b ∧ 2*(x7) + (x1 + x6) ≤ 2*(1248617*e - 2*H) ∧ x1 + x6 + x7 ≤ H + 135*e - ν) ∨
    (x0 + x1 + x2 + x3 + x4 ≤ ν - 135*e - m ∧ 2*(0) + (x5) ≤ 2*b ∧ 2*(x6 + x7) + (x5) ≤ 2*(1248617*e - 2*H) ∧ x5 + x6 + x7 ≤ H + 135*e - ν) ∨
    (x0 + x1 + x2 + x3 + x4 ≤ ν - 135*e - m ∧ 2*(0) + (x5 + x6 + x7) ≤ 2*b ∧ 2*(0) + (x5 + x6 + x7) ≤ 2*(1248617*e - 2*H) ∧ x5 + x6 + x7 ≤ H + 135*e - ν) ∨
    (x0 + x1 + x2 + x7 ≤ ν - 135*e - m ∧ 2*(x3 + x4) + (0) ≤ 2*b ∧ 2*(x5 + x6) + (0) ≤ 2*(1248617*e - 2*H) ∧ x3 + x4 + x5 + x6 ≤ H + 135*e - ν) ∨
    (x0 + x1 + x2 ≤ ν - 135*e - m ∧ 2*(0) + (x3 + x4 + x5 + x6 + x7) ≤ 2*b ∧ 2*(0) + (x3 + x4 + x5 + x6 + x7) ≤ 2*(1248617*e - 2*H) ∧ x3 + x4 + x5 + x6 + x7 ≤ H + 135*e - ν) ∨
    (x0 + x1 + x2 + x3 ≤ ν - 135*e - m ∧ 2*(0) + (x4 + x5 + x6) ≤ 2*b ∧ 2*(x7) + (x4 + x5 + x6) ≤ 2*(1248617*e - 2*H) ∧ x4 + x5 + x6 + x7 ≤ H + 135*e - ν) ∨
    (x0 + x1 + x2 ≤ ν - 135*e - m ∧ 2*(x3) + (x4 + x5 + x6 + x7) ≤ 2*b ∧ 2*(0) + (x4 + x5 + x6 + x7) ≤ 2*(1248617*e - 2*H) ∧ x3 + x4 + x5 + x6 + x7 ≤ H + 135*e - ν) ∨
    (x1 + x2 + x3 + x4 + x5 + x6 ≤ ν - 135*e - m ∧ 2*(0) + (x0 + x7) ≤ 2*b ∧ 2*(0) + (x0 + x7) ≤ 2*(1248617*e - 2*H) ∧ x0 + x7 ≤ H + 135*e - ν) ∨
    (x0 + x1 + x5 ≤ ν - 135*e - m ∧ 2*(x2 + x6 + x7) + (0) ≤ 2*b ∧ 2*(x3 + x4) + (0) ≤ 2*(1248617*e - 2*H) ∧ x2 + x3 + x4 + x6 + x7 ≤ H + 135*e - ν) ∨
    (x0 + x1 + x6 ≤ ν - 135*e - m ∧ 2*(x7) + (x2 + x3 + x4 + x5) ≤ 2*b ∧ 2*(0) + (x2 + x3 + x4 + x5) ≤ 2*(1248617*e - 2*H) ∧ x2 + x3 + x4 + x5 + x7 ≤ H + 135*e - ν) ∨
    (x3 + x4 + x5 + x6 + x7 ≤ ν - 135*e - m ∧ 2*(x0) + (0) ≤ 2*b ∧ 2*(x1 + x2) + (0) ≤ 2*(1248617*e - 2*H) ∧ x0 + x1 + x2 ≤ H + 135*e - ν) ∨
    (x0 + x2 + x6 ≤ ν - 135*e - m ∧ 2*(x1 + x7) + (x3 + x4) ≤ 2*b ∧ 2*(x5) + (x3 + x4) ≤ 2*(1248617*e - 2*H) ∧ x1 + x3 + x4 + x5 + x7 ≤ H + 135*e - ν) ∨
    (x0 + x1 + x2 + x3 + x4 + x5 ≤ ν - 135*e - m ∧ 2*(0) + (0) ≤ 2*b ∧ 2*(x6 + x7) + (0) ≤ 2*(1248617*e - 2*H) ∧ x6 + x7 ≤ H + 135*e - ν) ∨
    (x0 + x1 ≤ ν - 135*e - m ∧ 2*(x4 + x5 + x6 + x7) + (0) ≤ 2*b ∧ 2*(x2 + x3) + (0) ≤ 2*(1248617*e - 2*H) ∧ x2 + x3 + x4 + x5 + x6 + x7 ≤ H + 135*e - ν) ∨
    (x1 + x2 + x3 + x4 + x5 + x6 + x7 ≤ ν - 135*e - m ∧ 2*(0) + (0) ≤ 2*b ∧ 2*(x0) + (0) ≤ 2*(1248617*e - 2*H) ∧ x0 ≤ H + 135*e - ν) ∨
    (x0 + x5 + x6 ≤ ν - 135*e - m ∧ 2*(x1 + x2) + (x3 + x4) ≤ 2*b ∧ 2*(x7) + (x3 + x4) ≤ 2*(1248617*e - 2*H) ∧ x1 + x2 + x3 + x4 + x7 ≤ H + 135*e - ν) ∨
    (x0 + x1 + x2 + x3 ≤ ν - 135*e - m ∧ 2*(0) + (x4 + x5 + x6 + x7) ≤ 2*b ∧ 2*(0) + (x4 + x5 + x6 + x7) ≤ 2*(1248617*e - 2*H) ∧ x4 + x5 + x6 + x7 ≤ H + 135*e - ν) ∨
    (x0 + x1 + x2 + x3 ≤ ν - 135*e - m ∧ 2*(x4) + (x5 + x6 + x7) ≤ 2*b ∧ 2*(0) + (x5 + x6 + x7) ≤ 2*(1248617*e - 2*H) ∧ x4 + x5 + x6 + x7 ≤ H + 135*e - ν) ∨
    (x0 + x2 + x3 + x4 ≤ ν - 135*e - m ∧ 2*(x5) + (x1 + x6) ≤ 2*b ∧ 2*(x7) + (x1 + x6) ≤ 2*(1248617*e - 2*H) ∧ x1 + x5 + x6 + x7 ≤ H + 135*e - ν) ∨
    (x0 + x4 + x5 + x6 + x7 ≤ ν - 135*e - m ∧ 2*(x1) + (0) ≤ 2*b ∧ 2*(x2 + x3) + (0) ≤ 2*(1248617*e - 2*H) ∧ x1 + x2 + x3 ≤ H + 135*e - ν) ∨
    (x0 + x1 + x4 + x5 + x6 ≤ ν - 135*e - m ∧ 2*(x7) + (x2) ≤ 2*b ∧ 2*(x3) + (x2) ≤ 2*(1248617*e - 2*H) ∧ x2 + x3 + x7 ≤ H + 135*e - ν) ∨
    (x1 + x2 + x3 + x4 + x5 + x6 ≤ ν - 135*e - m ∧ 2*(0) + (x7) ≤ 2*b ∧ 2*(x0) + (x7) ≤ 2*(1248617*e - 2*H) ∧ x0 + x7 ≤ H + 135*e - ν) ∨
    (x0 + x1 ≤ ν - 135*e - m ∧ 2*(x2 + x3) + (x4 + x5 + x6 + x7) ≤ 2*b ∧ 2*(0) + (x4 + x5 + x6 + x7) ≤ 2*(1248617*e - 2*H) ∧ x2 + x3 + x4 + x5 + x6 + x7 ≤ H + 135*e - ν) ∨
    (x0 + x1 ≤ ν - 135*e - m ∧ 2*(x2) + (x3 + x4 + x5 + x6 + x7) ≤ 2*b ∧ 2*(0) + (x3 + x4 + x5 + x6 + x7) ≤ 2*(1248617*e - 2*H) ∧ x2 + x3 + x4 + x5 + x6 + x7 ≤ H + 135*e - ν) := by
  by_cases cut0 : ν ≤ 340000*e
  · have ht : (x0 + x1 ≤ ν - 135*e - m ∧ 2*(x2) + (x3 + x4 + x5 + x6 + x7) ≤ 2*b ∧ 2*(0) + (x3 + x4 + x5 + x6 + x7) ≤ 2*(1248617*e - 2*H) ∧ x2 + x3 + x4 + x5 + x6 + x7 ≤ H + 135*e - ν) ∨
      (x0 + x5 + x6 ≤ ν - 135*e - m ∧ 2*(x1 + x2) + (x3 + x4) ≤ 2*b ∧ 2*(x7) + (x3 + x4) ≤ 2*(1248617*e - 2*H) ∧ x1 + x2 + x3 + x4 + x7 ≤ H + 135*e - ν) ∨
      (x0 + x1 ≤ ν - 135*e - m ∧ 2*(x4 + x5 + x6 + x7) + (0) ≤ 2*b ∧ 2*(x2 + x3) + (0) ≤ 2*(1248617*e - 2*H) ∧ x2 + x3 + x4 + x5 + x6 + x7 ≤ H + 135*e - ν) ∨
      (x0 + x2 + x6 ≤ ν - 135*e - m ∧ 2*(x1 + x7) + (x3 + x4) ≤ 2*b ∧ 2*(x5) + (x3 + x4) ≤ 2*(1248617*e - 2*H) ∧ x1 + x3 + x4 + x5 + x7 ≤ H + 135*e - ν) ∨
      (x1 + x2 + x3 ≤ ν - 135*e - m ∧ 2*(x0) + (x4 + x5 + x6) ≤ 2*b ∧ 2*(x7) + (x4 + x5 + x6) ≤ 2*(1248617*e - 2*H) ∧ x0 + x4 + x5 + x6 + x7 ≤ H + 135*e - ν) ∨
      (x0 + x2 + x3 ≤ ν - 135*e - m ∧ 2*(x1 + x4 + x5) + (0) ≤ 2*b ∧ 2*(x6 + x7) + (0) ≤ 2*(1248617*e - 2*H) ∧ x1 + x4 + x5 + x6 + x7 ≤ H + 135*e - ν) := by
      grind (splits := 5000) (ematch := 0)
    rcases ht with hz1 | hz1 | hz1 | hz1 | hz1 | hz1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hz1))))))))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1)))))
  by_cases cut1 : ν ≤ 350000*e
  · have ht : (x1 + x2 + x3 + x4 ≤ ν - 135*e - m ∧ 2*(x0) + (x5 + x6) ≤ 2*b ∧ 2*(x7) + (x5 + x6) ≤ 2*(1248617*e - 2*H) ∧ x0 + x5 + x6 + x7 ≤ H + 135*e - ν) ∨
      (x0 + x1 ≤ ν - 135*e - m ∧ 2*(x2) + (x3 + x4 + x5 + x6 + x7) ≤ 2*b ∧ 2*(0) + (x3 + x4 + x5 + x6 + x7) ≤ 2*(1248617*e - 2*H) ∧ x2 + x3 + x4 + x5 + x6 + x7 ≤ H + 135*e - ν) ∨
      (x0 + x1 + x6 ≤ ν - 135*e - m ∧ 2*(x7) + (x2 + x3 + x4 + x5) ≤ 2*b ∧ 2*(0) + (x2 + x3 + x4 + x5) ≤ 2*(1248617*e - 2*H) ∧ x2 + x3 + x4 + x5 + x7 ≤ H + 135*e - ν) ∨
      (x0 + x2 + x6 ≤ ν - 135*e - m ∧ 2*(x1 + x7) + (x3 + x4) ≤ 2*b ∧ 2*(x5) + (x3 + x4) ≤ 2*(1248617*e - 2*H) ∧ x1 + x3 + x4 + x5 + x7 ≤ H + 135*e - ν) ∨
      (x0 + x1 ≤ ν - 135*e - m ∧ 2*(x4 + x5 + x6 + x7) + (0) ≤ 2*b ∧ 2*(x2 + x3) + (0) ≤ 2*(1248617*e - 2*H) ∧ x2 + x3 + x4 + x5 + x6 + x7 ≤ H + 135*e - ν) ∨
      (x0 + x1 + x2 ≤ ν - 135*e - m ∧ 2*(x3) + (x4 + x5 + x6 + x7) ≤ 2*b ∧ 2*(0) + (x4 + x5 + x6 + x7) ≤ 2*(1248617*e - 2*H) ∧ x3 + x4 + x5 + x6 + x7 ≤ H + 135*e - ν) ∨
      (x0 + x5 + x6 ≤ ν - 135*e - m ∧ 2*(x1 + x2) + (x3 + x4) ≤ 2*b ∧ 2*(x7) + (x3 + x4) ≤ 2*(1248617*e - 2*H) ∧ x1 + x2 + x3 + x4 + x7 ≤ H + 135*e - ν) := by
      grind (splits := 5000) (ematch := 0)
    rcases ht with hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1
    · exact Or.inr (Or.inl hz1)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hz1))))))))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1)))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1))))))))))))))))))))))))))
  by_cases cut2 : ν ≤ 360000*e
  · have ht : (x0 + x2 + x6 ≤ ν - 135*e - m ∧ 2*(x1 + x7) + (x3 + x4) ≤ 2*b ∧ 2*(x5) + (x3 + x4) ≤ 2*(1248617*e - 2*H) ∧ x1 + x3 + x4 + x5 + x7 ≤ H + 135*e - ν) ∨
      (x0 + x4 + x5 + x6 ≤ ν - 135*e - m ∧ 2*(x1) + (x2 + x3) ≤ 2*b ∧ 2*(x7) + (x2 + x3) ≤ 2*(1248617*e - 2*H) ∧ x1 + x2 + x3 + x7 ≤ H + 135*e - ν) ∨
      (x0 + x1 + x6 ≤ ν - 135*e - m ∧ 2*(x7) + (x2 + x3 + x4 + x5) ≤ 2*b ∧ 2*(0) + (x2 + x3 + x4 + x5) ≤ 2*(1248617*e - 2*H) ∧ x2 + x3 + x4 + x5 + x7 ≤ H + 135*e - ν) ∨
      (x0 + x1 + x3 ≤ ν - 135*e - m ∧ 2*(x4) + (x2 + x5 + x6 + x7) ≤ 2*b ∧ 2*(0) + (x2 + x5 + x6 + x7) ≤ 2*(1248617*e - 2*H) ∧ x2 + x4 + x5 + x6 + x7 ≤ H + 135*e - ν) ∨
      (x0 + x1 ≤ ν - 135*e - m ∧ 2*(x2) + (x3 + x4 + x5 + x6 + x7) ≤ 2*b ∧ 2*(0) + (x3 + x4 + x5 + x6 + x7) ≤ 2*(1248617*e - 2*H) ∧ x2 + x3 + x4 + x5 + x6 + x7 ≤ H + 135*e - ν) := by
      grind (splits := 5000) (ematch := 0)
    rcases ht with hz1 | hz1 | hz1 | hz1 | hz1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1))))))))))))))))))))
    · exact Or.inl hz1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hz1))))))))))))))))))))))))))))))))))
  by_cases cut3 : ν ≤ 370000*e
  · have ht : (x0 + x4 + x5 + x6 ≤ ν - 135*e - m ∧ 2*(x1) + (x2 + x3) ≤ 2*b ∧ 2*(x7) + (x2 + x3) ≤ 2*(1248617*e - 2*H) ∧ x1 + x2 + x3 + x7 ≤ H + 135*e - ν) ∨
      (x0 + x1 + x6 ≤ ν - 135*e - m ∧ 2*(x7) + (x2 + x3 + x4 + x5) ≤ 2*b ∧ 2*(0) + (x2 + x3 + x4 + x5) ≤ 2*(1248617*e - 2*H) ∧ x2 + x3 + x4 + x5 + x7 ≤ H + 135*e - ν) ∨
      (x0 + x1 + x3 ≤ ν - 135*e - m ∧ 2*(x4) + (x2 + x5 + x6 + x7) ≤ 2*b ∧ 2*(0) + (x2 + x5 + x6 + x7) ≤ 2*(1248617*e - 2*H) ∧ x2 + x4 + x5 + x6 + x7 ≤ H + 135*e - ν) ∨
      (x0 + x1 ≤ ν - 135*e - m ∧ 2*(x2) + (x3 + x4 + x5 + x6 + x7) ≤ 2*b ∧ 2*(0) + (x3 + x4 + x5 + x6 + x7) ≤ 2*(1248617*e - 2*H) ∧ x2 + x3 + x4 + x5 + x6 + x7 ≤ H + 135*e - ν) := by
      grind (splits := 5000) (ematch := 0)
    rcases ht with hz1 | hz1 | hz1 | hz1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1))))))))))))))))))))
    · exact Or.inl hz1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hz1))))))))))))))))))))))))))))))))))
  by_cases cut4 : ν ≤ 380000*e
  · have ht : (x0 + x1 + x6 ≤ ν - 135*e - m ∧ 2*(x7) + (x2 + x3 + x4 + x5) ≤ 2*b ∧ 2*(0) + (x2 + x3 + x4 + x5) ≤ 2*(1248617*e - 2*H) ∧ x2 + x3 + x4 + x5 + x7 ≤ H + 135*e - ν) ∨
      (x0 + x1 ≤ ν - 135*e - m ∧ 2*(x2) + (x3 + x4 + x5 + x6 + x7) ≤ 2*b ∧ 2*(0) + (x3 + x4 + x5 + x6 + x7) ≤ 2*(1248617*e - 2*H) ∧ x2 + x3 + x4 + x5 + x6 + x7 ≤ H + 135*e - ν) ∨
      (x0 + x1 + x6 + x7 ≤ ν - 135*e - m ∧ 2*(x2 + x3) + (0) ≤ 2*b ∧ 2*(x4 + x5) + (0) ≤ 2*(1248617*e - 2*H) ∧ x2 + x3 + x4 + x5 ≤ H + 135*e - ν) ∨
      (x0 + x1 + x3 ≤ ν - 135*e - m ∧ 2*(x4) + (x2 + x5 + x6 + x7) ≤ 2*b ∧ 2*(0) + (x2 + x5 + x6 + x7) ≤ 2*(1248617*e - 2*H) ∧ x2 + x4 + x5 + x6 + x7 ≤ H + 135*e - ν) ∨
      (x0 + x1 + x2 + x7 ≤ ν - 135*e - m ∧ 2*(x3 + x4) + (0) ≤ 2*b ∧ 2*(x5 + x6) + (0) ≤ 2*(1248617*e - 2*H) ∧ x3 + x4 + x5 + x6 ≤ H + 135*e - ν) := by
      grind (splits := 5000) (ematch := 0)
    rcases ht with hz1 | hz1 | hz1 | hz1 | hz1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hz1))))))))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1))))
    · exact Or.inl hz1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1))))))))))))))
  by_cases cut5 : ν ≤ 390000*e
  · have ht : (x0 + x1 + x5 + x6 ≤ ν - 135*e - m ∧ 2*(x2) + (x3 + x7) ≤ 2*b ∧ 2*(x4) + (x3 + x7) ≤ 2*(1248617*e - 2*H) ∧ x2 + x3 + x4 + x7 ≤ H + 135*e - ν) ∨
      (x0 + x2 + x3 + x4 ≤ ν - 135*e - m ∧ 2*(x5) + (x1 + x6) ≤ 2*b ∧ 2*(x7) + (x1 + x6) ≤ 2*(1248617*e - 2*H) ∧ x1 + x5 + x6 + x7 ≤ H + 135*e - ν) ∨
      (x0 + x1 + x6 + x7 ≤ ν - 135*e - m ∧ 2*(x2 + x3) + (0) ≤ 2*b ∧ 2*(x4 + x5) + (0) ≤ 2*(1248617*e - 2*H) ∧ x2 + x3 + x4 + x5 ≤ H + 135*e - ν) ∨
      (x0 + x1 + x2 ≤ ν - 135*e - m ∧ 2*(0) + (x3 + x4 + x5 + x6 + x7) ≤ 2*b ∧ 2*(0) + (x3 + x4 + x5 + x6 + x7) ≤ 2*(1248617*e - 2*H) ∧ x3 + x4 + x5 + x6 + x7 ≤ H + 135*e - ν) ∨
      (x3 + x4 + x5 + x6 + x7 ≤ ν - 135*e - m ∧ 2*(x0) + (0) ≤ 2*b ∧ 2*(x1 + x2) + (0) ≤ 2*(1248617*e - 2*H) ∧ x0 + x1 + x2 ≤ H + 135*e - ν) ∨
      (x0 + x1 + x2 + x7 ≤ ν - 135*e - m ∧ 2*(x3 + x4) + (0) ≤ 2*b ∧ 2*(x5 + x6) + (0) ≤ 2*(1248617*e - 2*H) ∧ x3 + x4 + x5 + x6 ≤ H + 135*e - ν) ∨
      (x0 + x1 + x2 ≤ ν - 135*e - m ∧ 2*(x3) + (x4 + x5 + x6 + x7) ≤ 2*b ∧ 2*(0) + (x4 + x5 + x6 + x7) ≤ 2*(1248617*e - 2*H) ∧ x3 + x4 + x5 + x6 + x7 ≤ H + 135*e - ν) := by
      grind (splits := 5000) (ematch := 0)
    rcases ht with hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1)))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1)))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1)))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1)))))))))))))))))
  by_cases cut6 : ν ≤ 400000*e
  · have ht : (x0 + x1 + x2 + x3 ≤ ν - 135*e - m ∧ 2*(0) + (x4 + x5 + x6 + x7) ≤ 2*b ∧ 2*(0) + (x4 + x5 + x6 + x7) ≤ 2*(1248617*e - 2*H) ∧ x4 + x5 + x6 + x7 ≤ H + 135*e - ν) ∨
      (x0 + x2 + x3 + x4 ≤ ν - 135*e - m ∧ 2*(x5) + (x1 + x6) ≤ 2*b ∧ 2*(x7) + (x1 + x6) ≤ 2*(1248617*e - 2*H) ∧ x1 + x5 + x6 + x7 ≤ H + 135*e - ν) ∨
      (x0 + x1 + x2 ≤ ν - 135*e - m ∧ 2*(0) + (x3 + x4 + x5 + x6 + x7) ≤ 2*b ∧ 2*(0) + (x3 + x4 + x5 + x6 + x7) ≤ 2*(1248617*e - 2*H) ∧ x3 + x4 + x5 + x6 + x7 ≤ H + 135*e - ν) ∨
      (x0 + x4 + x5 + x6 + x7 ≤ ν - 135*e - m ∧ 2*(x1) + (0) ≤ 2*b ∧ 2*(x2 + x3) + (0) ≤ 2*(1248617*e - 2*H) ∧ x1 + x2 + x3 ≤ H + 135*e - ν) ∨
      (x0 + x1 + x2 + x7 ≤ ν - 135*e - m ∧ 2*(x3 + x4) + (0) ≤ 2*b ∧ 2*(x5 + x6) + (0) ≤ 2*(1248617*e - 2*H) ∧ x3 + x4 + x5 + x6 ≤ H + 135*e - ν) := by
      grind (splits := 5000) (ematch := 0)
    rcases ht with hz1 | hz1 | hz1 | hz1 | hz1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1)))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1)))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1)))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1))))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1))))))))))))))
  by_cases cut7 : ν ≤ 410000*e
  · have ht : (x0 + x1 + x4 + x5 + x6 ≤ ν - 135*e - m ∧ 2*(x7) + (x2) ≤ 2*b ∧ 2*(x3) + (x2) ≤ 2*(1248617*e - 2*H) ∧ x2 + x3 + x7 ≤ H + 135*e - ν) ∨
      (x0 + x1 + x2 ≤ ν - 135*e - m ∧ 2*(0) + (x3 + x4 + x5 + x6 + x7) ≤ 2*b ∧ 2*(0) + (x3 + x4 + x5 + x6 + x7) ≤ 2*(1248617*e - 2*H) ∧ x3 + x4 + x5 + x6 + x7 ≤ H + 135*e - ν) ∨
      (x0 + x1 + x2 + x3 ≤ ν - 135*e - m ∧ 2*(0) + (x4 + x5 + x6 + x7) ≤ 2*b ∧ 2*(0) + (x4 + x5 + x6 + x7) ≤ 2*(1248617*e - 2*H) ∧ x4 + x5 + x6 + x7 ≤ H + 135*e - ν) ∨
      (x0 + x1 + x2 + x7 ≤ ν - 135*e - m ∧ 2*(x3 + x4) + (0) ≤ 2*b ∧ 2*(x5 + x6) + (0) ≤ 2*(1248617*e - 2*H) ∧ x3 + x4 + x5 + x6 ≤ H + 135*e - ν) := by
      grind (splits := 5000) (ematch := 0)
    rcases ht with hz1 | hz1 | hz1 | hz1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1)))))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1)))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1)))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1))))))))))))))
  by_cases cut8 : ν ≤ 420000*e
  · have ht : (x0 + x1 + x2 + x3 ≤ ν - 135*e - m ∧ 2*(0) + (x4 + x5 + x6 + x7) ≤ 2*b ∧ 2*(0) + (x4 + x5 + x6 + x7) ≤ 2*(1248617*e - 2*H) ∧ x4 + x5 + x6 + x7 ≤ H + 135*e - ν) ∨
      (x0 + x1 + x4 + x5 + x6 ≤ ν - 135*e - m ∧ 2*(x7) + (x2) ≤ 2*b ∧ 2*(x3) + (x2) ≤ 2*(1248617*e - 2*H) ∧ x2 + x3 + x7 ≤ H + 135*e - ν) ∨
      (x0 + x1 + x2 ≤ ν - 135*e - m ∧ 2*(0) + (x3 + x4 + x5 + x6 + x7) ≤ 2*b ∧ 2*(0) + (x3 + x4 + x5 + x6 + x7) ≤ 2*(1248617*e - 2*H) ∧ x3 + x4 + x5 + x6 + x7 ≤ H + 135*e - ν) ∨
      (x0 + x1 + x2 + x7 ≤ ν - 135*e - m ∧ 2*(x3 + x4) + (0) ≤ 2*b ∧ 2*(x5 + x6) + (0) ≤ 2*(1248617*e - 2*H) ∧ x3 + x4 + x5 + x6 ≤ H + 135*e - ν) := by
      grind (splits := 5000) (ematch := 0)
    rcases ht with hz1 | hz1 | hz1 | hz1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1)))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1)))))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1)))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1))))))))))))))
  by_cases cut9 : ν ≤ 430000*e
  · have ht : (x0 + x4 + x5 + x6 + x7 ≤ ν - 135*e - m ∧ 2*(x1) + (0) ≤ 2*b ∧ 2*(x2 + x3) + (0) ≤ 2*(1248617*e - 2*H) ∧ x1 + x2 + x3 ≤ H + 135*e - ν) ∨
      (x1 + x2 + x3 + x4 + x5 + x6 ≤ ν - 135*e - m ∧ 2*(0) + (x0 + x7) ≤ 2*b ∧ 2*(0) + (x0 + x7) ≤ 2*(1248617*e - 2*H) ∧ x0 + x7 ≤ H + 135*e - ν) ∨
      (x0 + x1 + x4 + x5 + x6 ≤ ν - 135*e - m ∧ 2*(x7) + (x2) ≤ 2*b ∧ 2*(x3) + (x2) ≤ 2*(1248617*e - 2*H) ∧ x2 + x3 + x7 ≤ H + 135*e - ν) ∨
      (x0 + x2 + x3 + x4 + x5 ≤ ν - 135*e - m ∧ 2*(0) + (x1 + x6) ≤ 2*b ∧ 2*(x7) + (x1 + x6) ≤ 2*(1248617*e - 2*H) ∧ x1 + x6 + x7 ≤ H + 135*e - ν) := by
      grind (splits := 5000) (ematch := 0)
    rcases ht with hz1 | hz1 | hz1 | hz1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1))))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1)))))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1)))))))))))
  by_cases cut10 : ν ≤ 440000*e
  · have ht : (x0 + x2 + x3 + x4 + x5 ≤ ν - 135*e - m ∧ 2*(0) + (x1 + x6) ≤ 2*b ∧ 2*(x7) + (x1 + x6) ≤ 2*(1248617*e - 2*H) ∧ x1 + x6 + x7 ≤ H + 135*e - ν) ∨
      (x1 + x2 + x3 + x4 + x5 + x6 ≤ ν - 135*e - m ∧ 2*(0) + (x0 + x7) ≤ 2*b ∧ 2*(0) + (x0 + x7) ≤ 2*(1248617*e - 2*H) ∧ x0 + x7 ≤ H + 135*e - ν) ∨
      (x0 + x1 + x4 + x5 + x6 ≤ ν - 135*e - m ∧ 2*(x7) + (x2) ≤ 2*b ∧ 2*(x3) + (x2) ≤ 2*(1248617*e - 2*H) ∧ x2 + x3 + x7 ≤ H + 135*e - ν) ∨
      (x0 + x3 + x4 + x5 + x6 + x7 ≤ ν - 135*e - m ∧ 2*(0) + (x1) ≤ 2*b ∧ 2*(x2) + (x1) ≤ 2*(1248617*e - 2*H) ∧ x1 + x2 ≤ H + 135*e - ν) := by
      grind (splits := 5000) (ematch := 0)
    rcases ht with hz1 | hz1 | hz1 | hz1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1)))))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1)))))))
  by_cases cut11 : ν ≤ 450000*e
  · have ht : (x1 + x2 + x3 + x4 + x5 + x6 ≤ ν - 135*e - m ∧ 2*(0) + (x7) ≤ 2*b ∧ 2*(x0) + (x7) ≤ 2*(1248617*e - 2*H) ∧ x0 + x7 ≤ H + 135*e - ν) ∨
      (x0 + x2 + x3 + x4 + x5 ≤ ν - 135*e - m ∧ 2*(0) + (x1 + x6) ≤ 2*b ∧ 2*(x7) + (x1 + x6) ≤ 2*(1248617*e - 2*H) ∧ x1 + x6 + x7 ≤ H + 135*e - ν) ∨
      (x0 + x1 + x2 + x3 ≤ ν - 135*e - m ∧ 2*(0) + (x4 + x5 + x6) ≤ 2*b ∧ 2*(x7) + (x4 + x5 + x6) ≤ 2*(1248617*e - 2*H) ∧ x4 + x5 + x6 + x7 ≤ H + 135*e - ν) ∨
      (x0 + x1 + x2 + x5 + x6 ≤ ν - 135*e - m ∧ 2*(0) + (x3 + x7) ≤ 2*b ∧ 2*(x4) + (x3 + x7) ≤ 2*(1248617*e - 2*H) ∧ x3 + x4 + x7 ≤ H + 135*e - ν) := by
      grind (splits := 5000) (ematch := 0)
    rcases ht with hz1 | hz1 | hz1 | hz1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1))))))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hz1)))
  by_cases cut12 : ν ≤ 460000*e
  · have ht : (x0 + x1 + x2 + x3 + x4 ≤ ν - 135*e - m ∧ 2*(0) + (x5 + x6) ≤ 2*b ∧ 2*(x7) + (x5 + x6) ≤ 2*(1248617*e - 2*H) ∧ x5 + x6 + x7 ≤ H + 135*e - ν) ∨
      (x0 + x3 + x4 + x5 + x6 + x7 ≤ ν - 135*e - m ∧ 2*(0) + (x1) ≤ 2*b ∧ 2*(x2) + (x1) ≤ 2*(1248617*e - 2*H) ∧ x1 + x2 ≤ H + 135*e - ν) := by
      grind (splits := 5000) (ematch := 0)
    rcases ht with hz1 | hz1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1)))))))
  by_cases cut13 : ν ≤ 470000*e
  · have ht : (x1 + x2 + x3 + x4 + x5 + x6 + x7 ≤ ν - 135*e - m ∧ 2*(0) + (0) ≤ 2*b ∧ 2*(x0) + (0) ≤ 2*(1248617*e - 2*H) ∧ x0 ≤ H + 135*e - ν) ∨
      (x1 + x2 + x3 + x4 + x5 + x6 ≤ ν - 135*e - m ∧ 2*(0) + (x7) ≤ 2*b ∧ 2*(x0) + (x7) ≤ 2*(1248617*e - 2*H) ∧ x0 + x7 ≤ H + 135*e - ν) ∨
      (x0 + x1 + x2 + x3 + x4 ≤ ν - 135*e - m ∧ 2*(0) + (x5) ≤ 2*b ∧ 2*(x6 + x7) + (x5) ≤ 2*(1248617*e - 2*H) ∧ x5 + x6 + x7 ≤ H + 135*e - ν) ∨
      (x0 + x3 + x4 + x5 + x6 + x7 ≤ ν - 135*e - m ∧ 2*(0) + (x1) ≤ 2*b ∧ 2*(x2) + (x1) ≤ 2*(1248617*e - 2*H) ∧ x1 + x2 ≤ H + 135*e - ν) := by
      grind (splits := 5000) (ematch := 0)
    rcases ht with hz1 | hz1 | hz1 | hz1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1)))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1))))))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1)))))))
  by_cases cut14 : ν ≤ 480000*e
  · have ht : (x1 + x2 + x3 + x4 + x5 + x6 ≤ ν - 135*e - m ∧ 2*(0) + (x7) ≤ 2*b ∧ 2*(x0) + (x7) ≤ 2*(1248617*e - 2*H) ∧ x0 + x7 ≤ H + 135*e - ν) ∨
      (x1 + x2 + x3 + x4 + x5 + x6 + x7 ≤ ν - 135*e - m ∧ 2*(0) + (0) ≤ 2*b ∧ 2*(x0) + (0) ≤ 2*(1248617*e - 2*H) ∧ x0 ≤ H + 135*e - ν) ∨
      (x0 + x1 + x2 + x3 + x4 + x5 ≤ ν - 135*e - m ∧ 2*(0) + (0) ≤ 2*b ∧ 2*(x6 + x7) + (0) ≤ 2*(1248617*e - 2*H) ∧ x6 + x7 ≤ H + 135*e - ν) := by
      grind (splits := 5000) (ematch := 0)
    rcases ht with hz1 | hz1 | hz1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1))))))))))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1)))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1)))))))))))))))))))))))
  by_cases cut15 : ν ≤ 490000*e
  · have ht : (x1 + x2 + x3 + x4 + x5 + x6 + x7 ≤ ν - 135*e - m ∧ 2*(0) + (0) ≤ 2*b ∧ 2*(x0) + (0) ≤ 2*(1248617*e - 2*H) ∧ x0 ≤ H + 135*e - ν) ∨
      (x0 + x1 + x2 + x3 + x4 + x5 ≤ ν - 135*e - m ∧ 2*(0) + (0) ≤ 2*b ∧ 2*(x6 + x7) + (0) ≤ 2*(1248617*e - 2*H) ∧ x6 + x7 ≤ H + 135*e - ν) := by
      grind (splits := 5000) (ematch := 0)
    rcases ht with hz1 | hz1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1)))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1)))))))))))))))))))))))
  · have ht : (x0 + x1 + x2 + x3 + x4 + x5 + x6 ≤ ν - 135*e - m ∧ 2*(0) + (0) ≤ 2*b ∧ 2*(x7) + (0) ≤ 2*(1248617*e - 2*H) ∧ x7 ≤ H + 135*e - ν) ∨
      (x0 + x1 + x2 + x3 + x4 + x5 ≤ ν - 135*e - m ∧ 2*(0) + (0) ≤ 2*b ∧ 2*(x6 + x7) + (0) ≤ 2*(1248617*e - 2*H) ∧ x6 + x7 ≤ H + 135*e - ν) := by
      grind (splits := 5000) (ematch := 0)
    rcases ht with hz1 | hz1
    · exact Or.inr (Or.inr (Or.inl hz1))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz1)))))))))))))))))))))))
end ChenMass.Pack.Hybrid
