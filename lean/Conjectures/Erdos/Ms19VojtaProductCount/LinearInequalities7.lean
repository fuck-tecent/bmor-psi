import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith

/-
Linear consequences for the logarithmic estimates. The hypotheses are
kept as separate real inequalities and verified by rational arithmetic.
-/

section

namespace OAI.Linear.SmallMasks
noncomputable section

set_option maxHeartbeats 3000000 in
theorem linearBound5202252108637203037 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 : ℝ)
    (h0 : (z0 : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z2))
    (h3 : (z3 : ℝ) ≤ z4)
    (h4 : (z5 : ℝ) = (300 * z6))
    (h5 : (z7 : ℝ) = z8)
    (h6 : (z8 : ℝ) = (-(385 * z4)))
    (h7 : (z9 : ℝ) = z10)
    (h8 : (z10 : ℝ) = (-(387 * z4)))
    (h9 : (z11 : ℝ) = z12)
    (h10 : (z12 : ℝ) = ((6 * z13) + z14))
    (h11 : (z13 : ℝ) = z2)
    (h12 : (z14 : ℝ) = (6 * z15))
    (h13 : ((594 * z2) : ℝ) ≤ (256 * z15))
    (h14 : (z11 : ℝ) ≤ z1)
    (h15 : ((65536 * z5) : ℝ) < (z3 + (1048576 * (1 : ℝ))))
    (h16 : (z1 : ℝ) ≤ z6)
    (h17 : (z16 : ℝ) < z17)
    (h18 : (z16 : ℝ) = (z7 + z18))
    (h19 : (z19 : ℝ) = (z9 + z18))
    (h20 : (z17 : ℝ) = (z0 + z19)) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1641831491450980595 (z0 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : (z0 : ℝ) = (1000000 * (1 : ℝ))) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound11085142288073381269 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 : ℝ)
    (h0 : (z0 : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) ≤ z3)
    (h3 : (z4 : ℝ) = (300 * z5))
    (h4 : (z6 : ℝ) = z7)
    (h5 : (z7 : ℝ) = (-(399 * z3)))
    (h6 : (z8 : ℝ) = z9)
    (h7 : (z9 : ℝ) = (-(385 * z3)))
    (h8 : ((65536 * z4) : ℝ) < (z2 + (1048576 * (1 : ℝ))))
    (h9 : (z10 : ℝ) ≤ z5)
    (h10 : (z1 : ℝ) = (z6 + z11))
    (h11 : (z12 : ℝ) = (z8 + z11))
    (h12 : (z13 : ℝ) = (z10 + z0))
    (h13 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z2)
    (h14 : (z12 : ℝ) ≤ z13) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15131096269418115979 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) ≤ (0 : ℝ))
    (h1 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h2 : ((263925 * (1 : ℝ)) : ℝ) < (64 * z2))
    (h3 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((z0 + (64 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17793059364664089148 (z0 : ℝ)
    (h0 : ((100 * z0) : ℝ) < (70 * (1 : ℝ))) :
    ((10 * z0) : ℝ) < (7 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2195068009318849335 (z0 z1 : ℝ)
    (h0 : ((3519 * (1 : ℝ)) : ℝ) < (256 * z1))
    (h1 : (z0 : ℝ) = (300 * z1)) :
    ((263925 * (1 : ℝ)) : ℝ) < (64 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound16692554440304503606 (z0 z1 : ℝ)
    (h0 : ((3519 * (1 : ℝ)) : ℝ) < (256 * z1))
    (h1 : (z1 : ℝ) ≤ z0) :
    ((3519 * (1 : ℝ)) : ℝ) < (256 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound8334996119584232403 (z0 z1 : ℝ)
    (h0 : ((3519 * (1 : ℝ)) : ℝ) < (256 * z1))
    (h1 : (z0 : ℝ) = z1) :
    ((3519 * (1 : ℝ)) : ℝ) < (256 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5453296106465186747 (z0 z1 z2 : ℝ)
    (h0 : ((69 * (1 : ℝ)) : ℝ) < (100 * z1))
    (h1 : ((61479 * (1 : ℝ)) : ℝ) < (6400 * z2))
    (h2 : (z0 : ℝ) = ((6 * z1) + z2)) :
    ((3519 * (1 : ℝ)) : ℝ) < (256 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14098799684080148085 (z0 z1 : ℝ)
    (h0 : ((69 * (1 : ℝ)) : ℝ) < (100 * z1))
    (h1 : (z0 : ℝ) = z1) :
    ((69 * (1 : ℝ)) : ℝ) < (100 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17579110205602800253 (z0 z1 : ℝ)
    (h0 : ((20493 * (1 : ℝ)) : ℝ) < (12800 * z1))
    (h1 : (z0 : ℝ) = (6 * z1)) :
    ((61479 * (1 : ℝ)) : ℝ) < (6400 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6497414349204489324 (z0 z1 : ℝ)
    (h0 : ((69 * (1 : ℝ)) : ℝ) < (100 * z1))
    (h1 : ((594 * z1) : ℝ) ≤ (256 * z0)) :
    ((20493 * (1 : ℝ)) : ℝ) < (12800 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound8709745869492462495 (z0 z1 z2 z3 z4 z5 z6 z7 : ℝ)
    (h0 : (z2 : ℝ) < z3)
    (h1 : (z4 : ℝ) = z3)
    (h2 : (z5 : ℝ) = z6)
    (h3 : (z2 : ℝ) = z0)
    (h4 : (z6 : ℝ) = z7)
    (h5 : (z7 : ℝ) = z1)
    (h6 : (z4 : ℝ) ≤ z5) :
    (z0 : ℝ) ≤ z1 := by
  linarith

end

end OAI.Linear.SmallMasks

end

section

namespace OAI.Linear.ChartBound
noncomputable section

set_option maxHeartbeats 3000000 in
theorem linearBound11445283651425795131 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 : ℝ)
    (h0 : (z0 : ℝ) < z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z0 : ℝ) = z2)
    (h3 : (z1 : ℝ) = (10 * z3))
    (h4 : (z4 : ℝ) = z5)
    (h5 : (z6 : ℝ) = z7)
    (h6 : (z8 : ℝ) = z9)
    (h7 : (z10 : ℝ) = z11)
    (h8 : (z12 : ℝ) = z13)
    (h9 : ((65536 * z4) : ℝ) < (z2 + (1048576 * (1 : ℝ))))
    (h10 : ((65536 * z6) : ℝ) < (z5 + (1048576 * (1 : ℝ))))
    (h11 : ((65536 * z8) : ℝ) < (z7 + (1048576 * (1 : ℝ))))
    (h12 : ((65536 * z10) : ℝ) < (z9 + (1048576 * (1 : ℝ))))
    (h13 : ((65536 * z12) : ℝ) < (z11 + (1048576 * (1 : ℝ))))
    (h14 : ((65536 * z3) : ℝ) < (z13 + (1048576 * (1 : ℝ))))
    (h15 : ((16384 * (1 : ℝ)) : ℝ) < z11) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound10526659750913806611
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : ((10 : ℝ) : ℝ) = (10 * (1 : ℝ))) :
    ((0 : ℝ) : ℝ) < (10 : ℝ) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17313080435533239705 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) ≤ (0 : ℝ))
    (h1 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h2 : ((10 * (1 : ℝ)) : ℝ) ≤ z2)
    (h3 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((z0 + (14 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17793059364664089148 (z0 : ℝ)
    (h0 : ((100 * z0) : ℝ) < (70 * (1 : ℝ))) :
    ((10 * z0) : ℝ) < (7 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2463294677626385936 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ)
    (h0 : (z0 : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((100 * z2) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z3 : ℝ) ≤ z4)
    (h4 : (z1 : ℝ) = (z3 + (1 : ℝ)))
    (h5 : (z5 : ℝ) = z6)
    (h6 : (z7 : ℝ) = z4)
    (h7 : (z8 : ℝ) = (20 * z9))
    (h8 : ((65536 * z7) : ℝ) < (z6 + (1048576 * (1 : ℝ))))
    (h9 : ((65536 * z9) : ℝ) < (z0 + (1048576 * (1 : ℝ))))
    (h10 : ((16384 * (1 : ℝ)) : ℝ) < z6)
    (h11 : (z5 : ℝ) ≤ (z8 + ((Nat.cast (1 : ℕ) : ℝ) * z2))) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5423547142144307837 (z0 z1 z2 : ℝ)
    (h0 : ((10 * (1 : ℝ)) : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) ≤ z2)
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((10 * (1 : ℝ)) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9098206387905327846 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 : ℝ)
    (h0 : (z2 : ℝ) < z3)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((10 : ℝ) : ℝ) ≤ z4)
    (h3 : (z5 : ℝ) ≤ z6)
    (h4 : (z0 : ℝ) < z7)
    (h5 : ((10 : ℝ) : ℝ) = (10 * (1 : ℝ)))
    (h6 : (z5 : ℝ) = (z4 + z8))
    (h7 : (z2 : ℝ) = z9)
    (h8 : (z7 : ℝ) = (z1 + z8))
    (h9 : (z10 : ℝ) = z6)
    (h10 : ((65536 * z10) : ℝ) < (z9 + (1048576 * (1 : ℝ))))
    (h11 : ((65536 * z3) : ℝ) < (z7 + (1048576 * (1 : ℝ))))
    (h12 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z1) :
    (z0 : ℝ) ≤ (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound11805576535911779601 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) ≤ (0 : ℝ))
    (h1 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h2 : ((5865 * (1 : ℝ)) : ℝ) < (128 * z2))
    (h3 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((z0 + (64 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17397724185576874852 (z0 z1 : ℝ)
    (h0 : ((1173 * (1 : ℝ)) : ℝ) < (512 * z1))
    (h1 : (z0 : ℝ) = (20 * z1)) :
    ((5865 * (1 : ℝ)) : ℝ) < (128 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound10302111341333132698 (z0 z1 : ℝ)
    (h0 : ((1173 * (1 : ℝ)) : ℝ) < (512 * z1))
    (h1 : (z1 : ℝ) ≤ z0) :
    ((1173 * (1 : ℝ)) : ℝ) < (512 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5299537338566889069 (z0 z1 : ℝ)
    (h0 : ((1173 * (1 : ℝ)) : ℝ) < (512 * z1))
    (h1 : (z0 : ℝ) = z1) :
    ((1173 * (1 : ℝ)) : ℝ) < (512 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound13886082655150106014 (z0 z1 z2 : ℝ)
    (h0 : ((69 * (1 : ℝ)) : ℝ) < (100 * z1))
    (h1 : ((20493 * (1 : ℝ)) : ℝ) < (12800 * z2))
    (h2 : (z0 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z1) + z2)) :
    ((1173 * (1 : ℝ)) : ℝ) < (512 * z0) := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14098799684080148085 (z0 z1 : ℝ)
    (h0 : ((69 * (1 : ℝ)) : ℝ) < (100 * z1))
    (h1 : (z0 : ℝ) = z1) :
    ((69 * (1 : ℝ)) : ℝ) < (100 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6497414349204489324 (z0 z1 : ℝ)
    (h0 : ((69 * (1 : ℝ)) : ℝ) < (100 * z1))
    (h1 : ((594 * z1) : ℝ) ≤ (256 * z0)) :
    ((20493 * (1 : ℝ)) : ℝ) < (12800 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2627769719805345980 (z0 z1 : ℝ)
    (h0 : ((128 * z0) : ℝ) ≤ (4255 * (1 : ℝ)))
    (h1 : ((10625 * (1 : ℝ)) : ℝ) ≤ (16 * z1))
    (h2 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h3 : (z1 : ℝ) < z0) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound7698911742150238417 (z0 z1 : ℝ)
    (h0 : ((128 * z1) : ℝ) ≤ (4255 * (1 : ℝ)))
    (h1 : (z0 : ℝ) = z1) :
    ((128 * z0) : ℝ) ≤ (4255 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1895853691916310011 (z0 z1 z2 : ℝ)
    (h0 : (z1 : ℝ) ≤ (1 : ℝ))
    (h1 : ((128 * z2) : ℝ) ≤ (2975 * (1 : ℝ)))
    (h2 : (z0 : ℝ) = ((10 * z1) + z2)) :
    ((128 * z0) : ℝ) ≤ (4255 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15340195664594917362 (z0 z1 : ℝ)
    (h0 : ((256 * z1) : ℝ) ≤ (595 * (1 : ℝ)))
    (h1 : (z0 : ℝ) = (10 * z1)) :
    ((128 * z0) : ℝ) ≤ (2975 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3622383974836048819 (z0 z1 : ℝ)
    (h0 : (z1 : ℝ) ≤ (1 : ℝ))
    (h1 : ((256 * z0) : ℝ) ≤ (595 * z1)) :
    ((256 * z0) : ℝ) ≤ (595 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9796593955874328298 (z0 z1 : ℝ)
    (h0 : ((2125 * (1 : ℝ)) : ℝ) ≤ (64 * z1))
    (h1 : (z0 : ℝ) = (20 * z1)) :
    ((10625 * (1 : ℝ)) : ℝ) ≤ (16 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15782057639392457543 (z0 z1 : ℝ)
    (h0 : ((2125 * (1 : ℝ)) : ℝ) ≤ (64 * z1))
    (h1 : (z1 : ℝ) ≤ z0) :
    ((2125 * (1 : ℝ)) : ℝ) ≤ (64 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15934650917845288887 (z0 z1 : ℝ)
    (h0 : ((425 * (1 : ℝ)) : ℝ) ≤ (128 * z1))
    (h1 : (z0 : ℝ) = (10 * z1)) :
    ((2125 * (1 : ℝ)) : ℝ) ≤ (64 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9586989739649239114 (z0 z1 : ℝ)
    (h0 : ((425 * (1 : ℝ)) : ℝ) ≤ (128 * z1))
    (h1 : (z1 : ℝ) ≤ z0) :
    ((425 * (1 : ℝ)) : ℝ) ≤ (128 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound12475805182400746482 (z0 z1 : ℝ)
    (h0 : ((425 * (1 : ℝ)) : ℝ) ≤ (128 * z1))
    (h1 : (z0 : ℝ) = z1) :
    ((425 * (1 : ℝ)) : ℝ) ≤ (128 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2212053468682306190 (z0 z1 z2 : ℝ)
    (h0 : ((1 : ℝ) : ℝ) ≤ z1)
    (h1 : ((297 * (1 : ℝ)) : ℝ) ≤ (128 * z2))
    (h2 : (z0 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z1) + z2)) :
    ((425 * (1 : ℝ)) : ℝ) ≤ (128 * z0) := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15981870790374341977 (z0 z1 : ℝ)
    (h0 : ((1 : ℝ) : ℝ) ≤ z1)
    (h1 : ((594 * z1) : ℝ) ≤ (256 * z0)) :
    ((297 * (1 : ℝ)) : ℝ) ≤ (128 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound13718843195476875137 (z0 z1 : ℝ)
    (h0 : ((425 * (1 : ℝ)) : ℝ) ≤ (128 * z0))
    (h1 : ((32768 * z1) : ℝ) < (1024287 * (1 : ℝ)))
    (h2 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h3 : (z1 : ℝ) = (10 * z0)) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound257071499972159337 (z0 z1 : ℝ)
    (h0 : (z1 : ℝ) ≤ (999998 * (1 : ℝ)))
    (h1 : ((65536 * z0) : ℝ) < (z1 + (1048576 * (1 : ℝ)))) :
    ((32768 * z0) : ℝ) < (1024287 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17207995738480818342 (z0 z1 z2 : ℝ)
    (h0 : ((1 : ℝ) : ℝ) ≤ z1)
    (h1 : (z2 : ℝ) ≤ (999999 * (1 : ℝ)))
    (h2 : (z2 : ℝ) = (z0 + z1)) :
    (z0 : ℝ) ≤ (999998 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14482660559941941751 (z0 z1 : ℝ)
    (h0 : (z1 : ℝ) ≤ (1000000 * (1 : ℝ)))
    (h1 : ((z0 + (1 : ℝ)) : ℝ) ≤ z1) :
    (z0 : ℝ) ≤ (999999 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2067699764127235091 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ)
    (h0 : ((594 * z0) : ℝ) ≤ (256 * z1))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z0 : ℝ) = (1 : ℝ))
    (h3 : (z2 : ℝ) = (10 * z3))
    (h4 : (z4 : ℝ) = (20 * z5))
    (h5 : (z6 : ℝ) = z7)
    (h6 : (z7 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z8) + z1))
    (h7 : (z8 : ℝ) = z0)
    (h8 : (z6 : ℝ) ≤ z3)
    (h9 : (z2 : ℝ) ≤ z5)
    (h10 : (z4 : ℝ) < z9)
    (h11 : (z9 : ℝ) ≤ (z5 + ((Nat.cast (1 : ℕ) : ℝ) * z0))) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1552477703312973685 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) = (z1 + z2))
    (h1 : (z2 : ℝ) ≤ z1) :
    (z0 : ℝ) ≤ (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound10278656648683108909 (z0 z1 : ℝ)
    (h0 : (z0 : ℝ) ≤ (1 : ℝ))
    (h1 : ((1127424 * (1 : ℝ)) : ℝ) < z1)
    (h2 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    (z0 : ℝ) ≤ z1 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound7990123377106370072 (z0 z1 : ℝ)
    (h0 : ((2125 * (1 : ℝ)) : ℝ) ≤ (64 * z1))
    (h1 : ((65536 * z1) : ℝ) < (z0 + (1048576 * (1 : ℝ)))) :
    ((1127424 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3931755482693962606 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 : ℝ)
    (h0 : ((594 * z0) : ℝ) ≤ (256 * z1))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z0 : ℝ) = (1 : ℝ))
    (h3 : (z2 : ℝ) = (10 * z3))
    (h4 : (z4 : ℝ) = (20 * z5))
    (h5 : (z6 : ℝ) = z7)
    (h6 : (z7 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z8) + z1))
    (h7 : (z8 : ℝ) = z0)
    (h8 : (z6 : ℝ) ≤ z3)
    (h9 : (z2 : ℝ) ≤ z5)
    (h10 : (z9 : ℝ) ≤ z3)
    (h11 : (z10 : ℝ) ≤ z3)
    (h12 : (z11 : ℝ) = (z9 + z10))
    (h13 : (z4 : ℝ) ≤ (z11 + (2 * z0))) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound8539607686308133905 (z0 z1 z2 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : ((0 : ℝ) : ℝ) ≤ z2)
    (h2 : (z0 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z1) + z2)) :
    ((0 : ℝ) : ℝ) < z0 := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1654644151487068079 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : ((594 * z1) : ℝ) ≤ (256 * z0)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound4188322826654487659 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : (z1 : ℝ) ≤ (4 * z0)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6326151790625380939 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ)
    (h0 : (z0 : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (0 : ℝ))
    (h3 : (z3 : ℝ) = (1 : ℝ))
    (h4 : (z4 : ℝ) = (10 * z1))
    (h5 : (z5 : ℝ) = (20 * z6))
    (h6 : (z7 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z8) + z9))
    (h7 : (z8 : ℝ) = z3)
    (h8 : ((594 * z3) : ℝ) ≤ (256 * z9))
    (h9 : (z4 : ℝ) ≤ z6)
    (h10 : ((z2 + z7) : ℝ) < z1)
    (h11 : (z5 : ℝ) ≤ (z0 + (2 * z3))) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9437461897479873519 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ)
    (h0 : (z1 : ℝ) < z2)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z3 : ℝ) ≤ z0)
    (h3 : (z4 : ℝ) ≤ z0)
    (h4 : (z2 : ℝ) = (z5 + z6))
    (h5 : (z5 : ℝ) = (z7 + z4))
    (h6 : (z6 : ℝ) = (4 * (1 : ℝ)))
    (h7 : (z7 : ℝ) = (z3 + z8))
    (h8 : (z8 : ℝ) = z9)
    (h9 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z5)
    (h10 : ((4 * z9) : ℝ) < z1) :
    ((10 * (1 : ℝ)) : ℝ) < ((Nat.cast (1 : ℕ) : ℝ) * z0) := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound4341871541875896656 (z0 : ℝ)
    (h0 : ((42471420 * (1 : ℝ)) : ℝ) < z0)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3777923046460326790 (z0 z1 z2 : ℝ)
    (h0 : (z1 : ℝ) ≤ (4 * (1 : ℝ)))
    (h1 : ((42471424 * (1 : ℝ)) : ℝ) < z2)
    (h2 : (z2 : ℝ) = (z0 + z1)) :
    ((42471420 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound13160125059642999484 (z0 z1 : ℝ)
    (h0 : ((10625 * (1 : ℝ)) : ℝ) ≤ (16 * z1))
    (h1 : ((65536 * z1) : ℝ) < (z0 + (1048576 * (1 : ℝ)))) :
    ((42471424 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14227828769269598792 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) ≤ (0 : ℝ))
    (h1 : (z1 : ℝ) ≤ (1 : ℝ))
    (h2 : ((10609 * (1 : ℝ)) : ℝ) < (16 * z2))
    (h3 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((z0 + (64 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1776024030215609866 (z0 z1 z2 : ℝ)
    (h0 : (z1 : ℝ) ≤ (1 : ℝ))
    (h1 : ((10625 * (1 : ℝ)) : ℝ) < (16 * z2))
    (h2 : (z2 : ℝ) ≤ (z0 + ((Nat.cast (1 : ℕ) : ℝ) * z1))) :
    ((10609 * (1 : ℝ)) : ℝ) < (16 * z0) := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2480568347025474907 (z0 z1 : ℝ)
    (h0 : ((10625 * (1 : ℝ)) : ℝ) ≤ (16 * z1))
    (h1 : (z1 : ℝ) < z0) :
    ((10625 * (1 : ℝ)) : ℝ) < (16 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound12733264983110238514 (z0 z1 : ℝ)
    (h0 : (z0 : ℝ) ≤ (4 * (1 : ℝ)))
    (h1 : ((42471420 * (1 : ℝ)) : ℝ) < z1)
    (h2 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    (z0 : ℝ) ≤ z1 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14471837194043424661 (z0 z1 z2 z3 z4 z5 z6 z7 z8 : ℝ)
    (h0 : (z0 : ℝ) < z2)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (z3 + z4))
    (h3 : (z3 : ℝ) = (z5 + z1))
    (h4 : (z4 : ℝ) = (4 * (1 : ℝ)))
    (h5 : (z5 : ℝ) = (z6 + z7))
    (h6 : (z7 : ℝ) = z8)
    (h7 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z3)
    (h8 : ((4 * z8) : ℝ) < z0)
    (h9 : ((4 * z6) : ℝ) < z0) :
    (z0 : ℝ) ≤ (4 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15883632139662212453 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ)
    (h0 : (z0 : ℝ) ≤ z3)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z1 : ℝ) = (1 : ℝ))
    (h3 : (z4 : ℝ) = (10 * z3))
    (h4 : (z2 : ℝ) = (20 * z5))
    (h5 : (z6 : ℝ) = z7)
    (h6 : (z7 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z8) + z9))
    (h7 : (z8 : ℝ) = z1)
    (h8 : ((594 * z1) : ℝ) ≤ (256 * z9))
    (h9 : (z6 : ℝ) ≤ z3)
    (h10 : (z4 : ℝ) ≤ z5) :
    ((z0 + (2 * z1)) : ℝ) < z2 := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound7984706329930565994 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ)
    (h0 : (z0 : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (1 : ℝ))
    (h3 : (z3 : ℝ) = (10 * z1))
    (h4 : (z4 : ℝ) = (20 * z5))
    (h5 : (z6 : ℝ) = z7)
    (h6 : (z7 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z8) + z9))
    (h7 : (z8 : ℝ) = z2)
    (h8 : ((594 * z2) : ℝ) ≤ (256 * z9))
    (h9 : (z6 : ℝ) ≤ z1)
    (h10 : (z3 : ℝ) ≤ z5)
    (h11 : (z4 : ℝ) < z0) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1881592844020506472 (z0 z1 : ℝ)
    (h0 : ((425 * (1 : ℝ)) : ℝ) ≤ (128 * z0))
    (h1 : (z1 : ℝ) < (0 : ℝ))
    (h2 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h3 : (z1 : ℝ) = (6 * z0)) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3561270422159772482 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : (z1 : ℝ) = (-z0)) :
    (z0 : ℝ) < (0 : ℝ) := by
  linarith

end

end OAI.Linear.ChartBound

end

section

namespace OAI.Linear.ArchimedeanGain
noncomputable section

set_option maxHeartbeats 3000000 in
theorem linearBound7948181591316617335 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 : ℝ)
    (h0 : ((594 * z0) : ℝ) ≤ (256 * z1))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z0 : ℝ) = (1 : ℝ))
    (h3 : (z2 : ℝ) = (20 * z3))
    (h4 : (z4 : ℝ) = z5)
    (h5 : (z5 : ℝ) = (3 * z3))
    (h6 : (z6 : ℝ) = z7)
    (h7 : (z7 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z8) + z1))
    (h8 : (z8 : ℝ) = z0)
    (h9 : (z6 : ℝ) ≤ z9)
    (h10 : (z9 : ℝ) ≤ z3)
    (h11 : (z10 : ℝ) = (z11 + z4))
    (h12 : (z2 : ℝ) < z10)
    (h13 : (z12 : ℝ) ≤ z9)
    (h14 : (z11 : ℝ) ≤ (z12 + ((Nat.cast (1 : ℕ) : ℝ) * z0))) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound10526659750913806611
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : ((10 : ℝ) : ℝ) = (10 * (1 : ℝ))) :
    ((0 : ℝ) : ℝ) < (10 : ℝ) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound8539607686308133905 (z0 z1 z2 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : ((0 : ℝ) : ℝ) ≤ z2)
    (h2 : (z0 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z1) + z2)) :
    ((0 : ℝ) : ℝ) < z0 := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1654644151487068079 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : ((594 * z1) : ℝ) ≤ (256 * z0)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2888992029279486161 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z0 : ℝ) = (z1 + (1 : ℝ))) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound13349669893463904505 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 : ℝ)
    (h0 : ((594 * z2) : ℝ) ≤ (256 * z3))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (1 : ℝ))
    (h3 : (z4 : ℝ) = (20 * z5))
    (h4 : (z0 : ℝ) = (z1 + (1 : ℝ)))
    (h5 : (z6 : ℝ) = z7)
    (h6 : (z7 : ℝ) = (3 * z5))
    (h7 : (z8 : ℝ) = z9)
    (h8 : (z9 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z10) + z3))
    (h9 : (z10 : ℝ) = z2)
    (h10 : (z8 : ℝ) ≤ z11)
    (h11 : ((65536 * z12) : ℝ) < (z0 + (1048576 * (1 : ℝ))))
    (h12 : (z11 : ℝ) ≤ z5)
    (h13 : (z13 : ℝ) = (z12 + z6))
    (h14 : (z4 : ℝ) < z13) :
    (z0 : ℝ) ≤ (2 * z1) := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound8830626822957895891 (z0 z1 z2 z3 z4 z5 z6 z7 : ℝ)
    (h0 : ((2 * z0) : ℝ) ≤ z1)
    (h1 : (z0 : ℝ) = z2)
    (h2 : (z1 : ℝ) = z3)
    (h3 : (z3 : ℝ) = (z4 + z5))
    (h4 : (z4 : ℝ) = z2)
    (h5 : (z5 : ℝ) = z6)
    (h6 : (z6 : ℝ) = (2 * z7))
    (h7 : ((4 * z7) : ℝ) < z1) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound7318398158683846977 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 : ℝ)
    (h0 : (z1 : ℝ) ≤ (z2 + ((Nat.cast (1 : ℕ) : ℝ) * z3)))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z3 : ℝ) = (1 : ℝ))
    (h3 : (z4 : ℝ) = (20 * z2))
    (h4 : (z5 : ℝ) = (3 * z2))
    (h5 : (z6 : ℝ) = z7)
    (h6 : (z8 : ℝ) = z9)
    (h7 : (z10 : ℝ) = z3)
    (h8 : (z11 : ℝ) = z12)
    (h9 : (z12 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z10) + z13))
    (h10 : ((594 * z3) : ℝ) ≤ (256 * z13))
    (h11 : (z11 : ℝ) ≤ z14)
    (h12 : ((65536 * z15) : ℝ) < (z0 + (1048576 * (1 : ℝ))))
    (h13 : (z14 : ℝ) ≤ z2)
    (h14 : (z4 : ℝ) < z16)
    (h15 : (z9 : ℝ) = (z15 + z5))
    (h16 : (z7 : ℝ) = (z1 + z8))
    (h17 : (z16 : ℝ) ≤ (z17 + ((Nat.cast (1 : ℕ) : ℝ) * z3)))
    (h18 : (z17 : ℝ) ≤ (z18 + ((Nat.cast (1 : ℕ) : ℝ) * z3)))
    (h19 : (z18 : ℝ) ≤ (z6 + ((Nat.cast (1 : ℕ) : ℝ) * z3))) :
    ((2 * (1 : ℝ)) : ℝ) ≤ z0 := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound7765831755110475137 (z0 z1 z2 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : ((0 : ℝ) : ℝ) ≤ z2)
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1552477703312973685 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) = (z1 + z2))
    (h1 : (z2 : ℝ) ≤ z1) :
    (z0 : ℝ) ≤ (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound11192171374785999509 (z0 z1 : ℝ)
    (h0 : (z0 : ℝ) ≤ (1 : ℝ))
    (h1 : ((10 * (1 : ℝ)) : ℝ) ≤ z1)
    (h2 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    (z0 : ℝ) ≤ z1 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound4693082494989732966 (z0 z1 : ℝ)
    (h0 : (z0 : ℝ) = ((1 : ℝ) + z1))
    (h1 : ((1 : ℝ) : ℝ) ≤ z1) :
    (z0 : ℝ) ≤ (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound7781934647956870059 (z0 : ℝ)
    (h0 : ((3303423 * (1 : ℝ)) : ℝ) < z0)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((1 : ℝ) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound16911976337776147014 (z0 z1 : ℝ)
    (h0 : ((3303424 * (1 : ℝ)) : ℝ) < z1)
    (h1 : (z1 : ℝ) = ((1 : ℝ) + z0)) :
    ((3303423 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9455735095756312716 (z0 z1 : ℝ)
    (h0 : ((2125 * (1 : ℝ)) : ℝ) ≤ (32 * z1))
    (h1 : ((65536 * z1) : ℝ) < (z0 + (1048576 * (1 : ℝ)))) :
    ((3303424 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound13900556074766417458 (z0 z1 : ℝ)
    (h0 : ((425 * (1 : ℝ)) : ℝ) ≤ (128 * z1))
    (h1 : (z0 : ℝ) = (20 * z1)) :
    ((2125 * (1 : ℝ)) : ℝ) ≤ (32 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9586989739649239114 (z0 z1 : ℝ)
    (h0 : ((425 * (1 : ℝ)) : ℝ) ≤ (128 * z1))
    (h1 : (z1 : ℝ) ≤ z0) :
    ((425 * (1 : ℝ)) : ℝ) ≤ (128 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound12475805182400746482 (z0 z1 : ℝ)
    (h0 : ((425 * (1 : ℝ)) : ℝ) ≤ (128 * z1))
    (h1 : (z0 : ℝ) = z1) :
    ((425 * (1 : ℝ)) : ℝ) ≤ (128 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2212053468682306190 (z0 z1 z2 : ℝ)
    (h0 : ((1 : ℝ) : ℝ) ≤ z1)
    (h1 : ((297 * (1 : ℝ)) : ℝ) ≤ (128 * z2))
    (h2 : (z0 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z1) + z2)) :
    ((425 * (1 : ℝ)) : ℝ) ≤ (128 * z0) := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15981870790374341977 (z0 z1 : ℝ)
    (h0 : ((1 : ℝ) : ℝ) ≤ z1)
    (h1 : ((594 * z1) : ℝ) ≤ (256 * z0)) :
    ((297 * (1 : ℝ)) : ℝ) ≤ (128 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound8638335018796701650 (z0 : ℝ)
    (h0 : ((3303423 * (1 : ℝ)) : ℝ) < z0)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound13960764641696354850 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ)
    (h0 : (z2 : ℝ) < z3)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z4 : ℝ) ≤ z5)
    (h3 : (z3 : ℝ) = ((1 : ℝ) + z0))
    (h4 : (z0 : ℝ) = (z1 + z6))
    (h5 : (z7 : ℝ) = (z4 + (1 : ℝ)))
    (h6 : (z6 : ℝ) = (z8 + z7))
    (h7 : (z8 : ℝ) = (z9 + z5))
    (h8 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z0)
    (h9 : ((8 * z9) : ℝ) < z2)
    (h10 : ((11 * z5) : ℝ) ≤ z8) :
    (z0 : ℝ) ≤ (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14523266978606080759 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) ≤ (0 : ℝ))
    (h1 : (z1 : ℝ) ≤ (1 : ℝ))
    (h2 : ((2093 * (1 : ℝ)) : ℝ) < (32 * z2))
    (h3 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((z0 + (64 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound16884328581490430382 (z0 z1 z2 : ℝ)
    (h0 : (z1 : ℝ) ≤ (1 : ℝ))
    (h1 : ((2125 * (1 : ℝ)) : ℝ) < (32 * z2))
    (h2 : (z2 : ℝ) ≤ (z0 + ((Nat.cast (1 : ℕ) : ℝ) * z1))) :
    ((2093 * (1 : ℝ)) : ℝ) < (32 * z0) := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound4376779323597588926 (z0 z1 : ℝ)
    (h0 : ((2125 * (1 : ℝ)) : ℝ) ≤ (32 * z1))
    (h1 : (z1 : ℝ) < z0) :
    ((2125 * (1 : ℝ)) : ℝ) < (32 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound16900932211727439718 (z0 z1 z2 z3 z4 z5 z6 z7 z8 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : (z1 : ℝ) = (1 : ℝ))
    (h2 : (z2 : ℝ) = (20 * z3))
    (h3 : (z4 : ℝ) = z1)
    (h4 : (z5 : ℝ) = z6)
    (h5 : (z6 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z4) + z7))
    (h6 : ((594 * z1) : ℝ) ≤ (256 * z7))
    (h7 : (z5 : ℝ) ≤ z8)
    (h8 : (z8 : ℝ) ≤ z3)
    (h9 : (z0 : ℝ) = (z3 + z8)) :
    ((z0 + (3 * z1)) : ℝ) < z2 := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9192772956004916436 (z0 z1 : ℝ)
    (h0 : ((10 * (1 : ℝ)) : ℝ) ≤ z1)
    (h1 : (z0 : ℝ) = (z1 + (1 : ℝ))) :
    ((11 * (1 : ℝ)) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5940952022364924592 (z0 z1 z2 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) ≤ z2)
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((0 : ℝ) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3441293075696829334 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 : ℝ)
    (h0 : (z2 : ℝ) < z3)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z4 : ℝ) ≤ z5)
    (h3 : (z3 : ℝ) = ((1 : ℝ) + z6))
    (h4 : (z6 : ℝ) = (z0 + z7))
    (h5 : (z0 : ℝ) = (z8 + z9))
    (h6 : (z9 : ℝ) = z1)
    (h7 : (z10 : ℝ) = (z4 + (1 : ℝ)))
    (h8 : (z7 : ℝ) = (z11 + z10))
    (h9 : (z8 : ℝ) = z12)
    (h10 : (z11 : ℝ) = (z13 + z5))
    (h11 : (z12 : ℝ) = (z14 + z15))
    (h12 : (z14 : ℝ) = z16)
    (h13 : ((8 * z13) : ℝ) < z2)
    (h14 : ((11 * z5) : ℝ) ≤ z11)
    (h15 : ((8 * z16) : ℝ) < z2)
    (h16 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z0)
    (h17 : ((8 * z15) : ℝ) < z6) :
    (z0 : ℝ) ≤ (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound8963696543957137981 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 : ℝ)
    (h0 : ((594 * z1) : ℝ) ≤ (256 * z3))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z1 : ℝ) = (1 : ℝ))
    (h3 : (z2 : ℝ) = (20 * z4))
    (h4 : (z5 : ℝ) = (3 * z4))
    (h5 : (z6 : ℝ) = (-z7))
    (h6 : (z7 : ℝ) = (6 * z8))
    (h7 : (z9 : ℝ) = z1)
    (h8 : (z10 : ℝ) = z11)
    (h9 : (z11 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z9) + z3))
    (h10 : (z10 : ℝ) ≤ z8)
    (h11 : (z8 : ℝ) ≤ z4)
    (h12 : (z0 : ℝ) = (z5 + z6)) :
    ((z0 + (3 * z1)) : ℝ) < z2 := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2205067979379541417 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) ≤ (0 : ℝ))
    (h1 : (z1 : ℝ) ≤ (1 : ℝ))
    (h2 : ((2061 * (1 : ℝ)) : ℝ) < (32 * z2))
    (h3 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((z0 + (64 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15200852368386411338 (z0 z1 z2 : ℝ)
    (h0 : (z1 : ℝ) ≤ (1 : ℝ))
    (h1 : ((2093 * (1 : ℝ)) : ℝ) < (32 * z2))
    (h2 : (z2 : ℝ) ≤ (z0 + ((Nat.cast (1 : ℕ) : ℝ) * z1))) :
    ((2061 * (1 : ℝ)) : ℝ) < (32 * z0) := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5756326935553315912 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 : ℝ)
    (h0 : ((524288 * z3) : ℝ) < (1 : ℝ))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z1 : ℝ) = (1 : ℝ))
    (h3 : (z4 : ℝ) = (20 * z5))
    (h4 : (z6 : ℝ) = z3)
    (h5 : (z7 : ℝ) = (3 * z5))
    (h6 : (z8 : ℝ) = ((1 : ℝ) + z6))
    (h7 : (z9 : ℝ) = z1)
    (h8 : (z10 : ℝ) = z11)
    (h9 : (z11 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z9) + z12))
    (h10 : ((594 * z1) : ℝ) ≤ (256 * z12))
    (h11 : (z10 : ℝ) ≤ z13)
    (h12 : (z13 : ℝ) ≤ z5)
    (h13 : (z4 : ℝ) < z14)
    (h14 : ((65536 * z15) : ℝ) < (z8 + (1048576 * (1 : ℝ))))
    (h15 : (z14 : ℝ) ≤ (z2 + ((Nat.cast (1 : ℕ) : ℝ) * z1)))
    (h16 : (z0 : ℝ) ≤ (z7 + z16))
    (h17 : (z16 : ℝ) ≤ (z15 + z17))
    (h18 : (z17 : ℝ) ≤ z13) :
    ((z0 + (3 * z1)) : ℝ) < z2 := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound10665439359917336995 (z0 z1 z2 : ℝ)
    (h0 : ((64 * z0) : ℝ) ≤ (-(1275 * (1 : ℝ))))
    (h1 : (z1 : ℝ) ≤ (1 : ℝ))
    (h2 : ((0 : ℝ) : ℝ) ≤ z2)
    (h3 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((z0 + (19 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound8243338157990004027 (z0 z1 : ℝ)
    (h0 : ((1275 * (1 : ℝ)) : ℝ) ≤ (64 * z1))
    (h1 : (z0 : ℝ) = (-z1)) :
    ((64 * z0) : ℝ) ≤ (-(1275 * (1 : ℝ))) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound16206631904432488036 (z0 z1 : ℝ)
    (h0 : ((425 * (1 : ℝ)) : ℝ) ≤ (128 * z1))
    (h1 : (z0 : ℝ) = (6 * z1)) :
    ((1275 * (1 : ℝ)) : ℝ) ≤ (64 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3865125835964532861 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : ((0 : ℝ) : ℝ) ≤ z1)
    (h2 : (z0 : ℝ) = ((1 : ℝ) + z1)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1653967787765674493 (z0 : ℝ)
    (h0 : ((512 * (1 : ℝ)) : ℝ) < z0)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((1 : ℝ) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound16938908050046248069 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) ≤ (0 : ℝ))
    (h1 : (z1 : ℝ) ≤ (1 : ℝ))
    (h2 : ((1275 * (1 : ℝ)) : ℝ) ≤ (128 * z2))
    (h3 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((z0 + (9 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound8186454114417530438 (z0 z1 : ℝ)
    (h0 : ((425 * (1 : ℝ)) : ℝ) ≤ (128 * z1))
    (h1 : (z0 : ℝ) = (3 * z1)) :
    ((1275 * (1 : ℝ)) : ℝ) ≤ (128 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound18008473799561123848 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : (z0 : ℝ) = ((1 : ℝ) + z1)) :
    ((1 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3462746125823518611 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 : ℝ)
    (h0 : ((594 * z1) : ℝ) ≤ (256 * z3))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z1 : ℝ) = (1 : ℝ))
    (h3 : (z4 : ℝ) = (20 * z5))
    (h4 : (z6 : ℝ) = (3 * z5))
    (h5 : (z7 : ℝ) = z8)
    (h6 : (z9 : ℝ) = z1)
    (h7 : (z10 : ℝ) = z11)
    (h8 : (z11 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z9) + z3))
    (h9 : (z10 : ℝ) ≤ z12)
    (h10 : (z12 : ℝ) ≤ z5)
    (h11 : (z4 : ℝ) < z13)
    (h12 : (z8 : ℝ) = (z14 + z2))
    (h13 : (z13 : ℝ) ≤ (z15 + ((Nat.cast (1 : ℕ) : ℝ) * z1)))
    (h14 : (z14 : ℝ) ≤ (z5 + ((Nat.cast (1 : ℕ) : ℝ) * z1)))
    (h15 : (z0 : ℝ) ≤ (z6 + z16))
    (h16 : (z16 : ℝ) ≤ z12)
    (h17 : (z15 : ℝ) ≤ (z17 + ((Nat.cast (1 : ℕ) : ℝ) * z1)))
    (h18 : (z17 : ℝ) ≤ (z7 + ((Nat.cast (1 : ℕ) : ℝ) * z1))) :
    ((z0 + (2 * z1)) : ℝ) < z2 := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14521466204118974822 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 : ℝ)
    (h0 : ((594 * z0) : ℝ) ≤ (256 * z1))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z0 : ℝ) = (1 : ℝ))
    (h3 : (z2 : ℝ) = (10 * z3))
    (h4 : (z4 : ℝ) = (-z3))
    (h5 : (z5 : ℝ) = (3 * z6))
    (h6 : (z7 : ℝ) = z8)
    (h7 : (z9 : ℝ) = z10)
    (h8 : (z10 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z11) + z1))
    (h9 : (z11 : ℝ) = z0)
    (h10 : (z9 : ℝ) ≤ z3)
    (h11 : (z2 : ℝ) ≤ z6)
    (h12 : (z12 : ℝ) = (z13 + z14))
    (h13 : (z8 : ℝ) = (z4 + z5))
    (h14 : (z7 : ℝ) < z15)
    (h15 : (z13 : ℝ) ≤ (z6 + ((Nat.cast (1 : ℕ) : ℝ) * z0)))
    (h16 : (z14 : ℝ) ≤ (z3 + ((Nat.cast (1 : ℕ) : ℝ) * z0)))
    (h17 : (z15 : ℝ) ≤ (z16 + ((Nat.cast (1 : ℕ) : ℝ) * z0)))
    (h18 : (z16 : ℝ) ≤ (z12 + ((Nat.cast (1 : ℕ) : ℝ) * z0))) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3475387689998181290 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : ((0 : ℝ) : ℝ) ≤ (1 : ℝ))
    (h2 : (z0 : ℝ) = (z1 + (1 : ℝ))) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1067645308095894131 (z0 z1 : ℝ)
    (h0 : (z0 : ℝ) = (z1 + (1 : ℝ)))
    (h1 : ((1 : ℝ) : ℝ) ≤ z1) :
    (z0 : ℝ) ≤ (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound10181397311378846963 (z0 : ℝ)
    (h0 : ((10 * (1 : ℝ)) : ℝ) ≤ z0)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((1 : ℝ) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound10637355836668010177 (z0 z1 : ℝ)
    (h0 : ((18446744073709551616 * z0) : ℝ) < (1 : ℝ))
    (h1 : ((2472459 * (1 : ℝ)) : ℝ) < z1)
    (h2 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    (z0 : ℝ) ≤ z1 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound7720098978225226110 (z0 z1 : ℝ)
    (h0 : ((18446744073709551616 * z1) : ℝ) < (1 : ℝ))
    (h1 : (z0 : ℝ) = z1) :
    ((18446744073709551616 * z0) : ℝ) < (1 : ℝ) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3314205946548645421 (z0 z1 z2 : ℝ)
    (h0 : ((16 * z0) : ℝ) ≤ (-(10625 * (1 : ℝ))))
    (h1 : (z1 : ℝ) ≤ (1 : ℝ))
    (h2 : ((0 : ℝ) : ℝ) ≤ z2)
    (h3 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((z0 + (64 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound10309409298576005934 (z0 z1 : ℝ)
    (h0 : ((10625 * (1 : ℝ)) : ℝ) ≤ (16 * z1))
    (h1 : (z0 : ℝ) = (-z1)) :
    ((16 * z0) : ℝ) ≤ (-(10625 * (1 : ℝ))) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9796593955874328298 (z0 z1 : ℝ)
    (h0 : ((2125 * (1 : ℝ)) : ℝ) ≤ (64 * z1))
    (h1 : (z0 : ℝ) = (20 * z1)) :
    ((10625 * (1 : ℝ)) : ℝ) ≤ (16 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15782057639392457543 (z0 z1 : ℝ)
    (h0 : ((2125 * (1 : ℝ)) : ℝ) ≤ (64 * z1))
    (h1 : (z1 : ℝ) ≤ z0) :
    ((2125 * (1 : ℝ)) : ℝ) ≤ (64 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15934650917845288887 (z0 z1 : ℝ)
    (h0 : ((425 * (1 : ℝ)) : ℝ) ≤ (128 * z1))
    (h1 : (z0 : ℝ) = (10 * z1)) :
    ((2125 * (1 : ℝ)) : ℝ) ≤ (64 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1515984289673094982 (z0 z1 z2 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : ((2472459 * (1 : ℝ)) : ℝ) < z2)
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((2472459 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound7454254727225244928 (z0 z1 z2 : ℝ)
    (h0 : ((2472448 * (1 : ℝ)) : ℝ) < z1)
    (h1 : ((11 * (1 : ℝ)) : ℝ) ≤ z2)
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((2472459 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound7147002211520459089 (z0 z1 z2 : ℝ)
    (h0 : ((1345024 * (1 : ℝ)) : ℝ) < z1)
    (h1 : ((1127424 * (1 : ℝ)) : ℝ) < z2)
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((2472448 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound13685971606142105653 (z0 z1 : ℝ)
    (h0 : ((4675 * (1 : ℝ)) : ℝ) ≤ (128 * z1))
    (h1 : ((65536 * z1) : ℝ) < (z0 + (1048576 * (1 : ℝ)))) :
    ((1345024 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2767878712115497983 (z0 z1 z2 : ℝ)
    (h0 : ((2125 * (1 : ℝ)) : ℝ) ≤ (64 * z1))
    (h1 : ((425 * (1 : ℝ)) : ℝ) ≤ (128 * z2))
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((4675 * (1 : ℝ)) : ℝ) ≤ (128 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound7990123377106370072 (z0 z1 : ℝ)
    (h0 : ((2125 * (1 : ℝ)) : ℝ) ≤ (64 * z1))
    (h1 : ((65536 * z1) : ℝ) < (z0 + (1048576 * (1 : ℝ)))) :
    ((1127424 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound18252651837837225506 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 : ℝ)
    (h0 : ((18446744073709551616 * z2) : ℝ) < (1 : ℝ))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z3 : ℝ) ≤ z4)
    (h3 : (z5 : ℝ) < z6)
    (h4 : (z6 : ℝ) = (z0 + z7))
    (h5 : (z0 : ℝ) = (z8 + z1))
    (h6 : (z7 : ℝ) = z2)
    (h7 : (z5 : ℝ) = z9)
    (h8 : (z8 : ℝ) = z10)
    (h9 : (z10 : ℝ) = (z11 + z12))
    (h10 : (z13 : ℝ) = (z14 + z4))
    (h11 : (z11 : ℝ) = z15)
    (h12 : (z12 : ℝ) = z16)
    (h13 : ((8589934592 * (1 : ℝ)) : ℝ) < z3)
    (h14 : ((11 * z4) : ℝ) ≤ z13)
    (h15 : ((10 * z11) : ℝ) ≤ z12)
    (h16 : ((8 * z16) : ℝ) < z9)
    (h17 : (z14 : ℝ) < (8 * z15)) :
    (z0 : ℝ) ≤ (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2377889613529524317 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) ≤ (0 : ℝ))
    (h1 : (z1 : ℝ) ≤ (1 : ℝ))
    (h2 : ((2125 * (1 : ℝ)) : ℝ) ≤ (64 * z2))
    (h3 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((z0 + (33 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6725165640445143470 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : (z1 : ℝ) = (1 : ℝ))
    (h2 : (z3 : ℝ) = (-z4))
    (h3 : (z5 : ℝ) = (-z6))
    (h4 : (z6 : ℝ) = (6 * z4))
    (h5 : (z7 : ℝ) = z8)
    (h6 : (z9 : ℝ) = z0)
    (h7 : (z10 : ℝ) = z11)
    (h8 : (z11 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z12) + z13))
    (h9 : (z12 : ℝ) = z1)
    (h10 : ((594 * z1) : ℝ) ≤ (256 * z13))
    (h11 : (z10 : ℝ) ≤ z4)
    (h12 : (z8 : ℝ) = (z4 + z5))
    (h13 : (z2 : ℝ) = (z3 + z14))
    (h14 : (z9 : ℝ) = (z14 + z7)) :
    ((z0 + (3 * z1)) : ℝ) < z2 := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound16174988555900631564 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 : ℝ)
    (h0 : ((594 * z2) : ℝ) ≤ (256 * z3))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (1 : ℝ))
    (h3 : (z4 : ℝ) = (10 * z5))
    (h4 : (z6 : ℝ) = (3 * z7))
    (h5 : (z8 : ℝ) = (-z9))
    (h6 : (z9 : ℝ) = (6 * z5))
    (h7 : (z10 : ℝ) = z11)
    (h8 : (z11 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z12) + z3))
    (h9 : (z12 : ℝ) = z2)
    (h10 : (z10 : ℝ) ≤ z5)
    (h11 : (z4 : ℝ) ≤ z7)
    (h12 : (z0 : ℝ) = (z7 + z5))
    (h13 : (z1 : ℝ) = (z6 + z8)) :
    (z0 : ℝ) < (z1 + (3 * z2)) := by
  simp only [Nat.cast_one] at *
  linarith

end

end OAI.Linear.ArchimedeanGain

end
