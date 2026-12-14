import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith

/-
Linear consequences for the logarithmic estimates. The hypotheses are
kept as separate real inequalities and verified by rational arithmetic.
-/

section

namespace OAI.Linear.TranslationPath
noncomputable section

set_option maxHeartbeats 3000000 in
theorem linearBound16514466139345605747 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 : ℝ)
    (h0 : (z0 : ℝ) < z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z2))
    (h3 : (z3 : ℝ) ≤ z4)
    (h4 : (z4 : ℝ) ≤ z5)
    (h5 : (z6 : ℝ) = z7)
    (h6 : (z8 : ℝ) = (280 * z9))
    (h7 : (z10 : ℝ) = (-z11))
    (h8 : (z12 : ℝ) = z13)
    (h9 : (z14 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z15) + z16))
    (h10 : (z13 : ℝ) = (-(387 * z5)))
    (h11 : (z15 : ℝ) = z2)
    (h12 : ((594 * z2) : ℝ) ≤ (256 * z16))
    (h13 : (z17 : ℝ) = z18)
    (h14 : (z18 : ℝ) = ((6 * z15) + z19))
    (h15 : (z19 : ℝ) = (6 * z16))
    (h16 : (z17 : ℝ) ≤ z20)
    (h17 : ((65536 * z6) : ℝ) < (z3 + (1048576 * (1 : ℝ))))
    (h18 : ((65536 * z8) : ℝ) < (z7 + (1048576 * (1 : ℝ))))
    (h19 : (z20 : ℝ) ≤ z9)
    (h20 : (z21 : ℝ) = (z22 + z14))
    (h21 : ((65536 * z11) : ℝ) < (z4 + (1048576 * (1 : ℝ))))
    (h22 : (z0 : ℝ) = (z21 + z10))
    (h23 : (z1 : ℝ) = (z12 + z22)) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound13035573672986536943 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : (z0 : ℝ) = (10 * z1)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1641831491450980595 (z0 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : (z0 : ℝ) = (1000000 * (1 : ℝ))) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound10673174897232659004 (z0 z1 z2 z3 z4 z5 : ℝ)
    (h0 : (z0 : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((100 * z2) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z1 : ℝ) = z3)
    (h4 : (z4 : ℝ) = z5)
    (h5 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < (-z5))
    (h6 : ((256 * (-z5)) : ℝ) < (-z3))
    (h7 : (z4 : ℝ) ≤ (z0 + (3 * z2))) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15514623104489703325 (z0 : ℝ)
    (h0 : (z0 : ℝ) < (-(197141504 * (1 : ℝ))))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((0 : ℝ) : ℝ) < (-z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17798501808968478528 (z0 z1 : ℝ)
    (h0 : ((197141504 * (1 : ℝ)) : ℝ) < z1)
    (h1 : (z0 : ℝ) = (-z1)) :
    (z0 : ℝ) < (-(197141504 * (1 : ℝ))) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15195490982645172282 (z0 z1 : ℝ)
    (h0 : ((193545 * (1 : ℝ)) : ℝ) < (64 * z1))
    (h1 : ((65536 * z1) : ℝ) < (z0 + (1048576 * (1 : ℝ)))) :
    ((197141504 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound4296915979490085751 (z0 z1 : ℝ)
    (h0 : ((3519 * (1 : ℝ)) : ℝ) < (256 * z1))
    (h1 : (z0 : ℝ) = (220 * z1)) :
    ((193545 * (1 : ℝ)) : ℝ) < (64 * z0) := by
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
theorem linearBound15971532099821077264 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) ≤ (0 : ℝ))
    (h1 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h2 : ((193545 * (1 : ℝ)) : ℝ) < (64 * z2))
    (h3 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((z0 + (64 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17793059364664089148 (z0 : ℝ)
    (h0 : ((100 * z0) : ℝ) < (70 * (1 : ℝ))) :
    ((10 * z0) : ℝ) < (7 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound4332038611554293035 (z0 z1 : ℝ)
    (h0 : ((193545 * (1 : ℝ)) : ℝ) < (64 * z1))
    (h1 : (z0 : ℝ) = z1) :
    ((193545 * (1 : ℝ)) : ℝ) < (64 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound13062855562271067491 (z0 : ℝ)
    (h0 : (z0 : ℝ) < (-(206150144 * (1 : ℝ))))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((0 : ℝ) : ℝ) < (-z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3319758513019775455 (z0 z1 : ℝ)
    (h0 : ((206150144 * (1 : ℝ)) : ℝ) < z1)
    (h1 : (z0 : ℝ) = (-z1)) :
    (z0 : ℝ) < (-(206150144 * (1 : ℝ))) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound10319108632517236280 (z0 z1 : ℝ)
    (h0 : ((404685 * (1 : ℝ)) : ℝ) < (128 * z1))
    (h1 : ((65536 * z1) : ℝ) < (z0 + (1048576 * (1 : ℝ)))) :
    ((206150144 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17712222719364760508 (z0 z1 : ℝ)
    (h0 : ((3519 * (1 : ℝ)) : ℝ) < (256 * z1))
    (h1 : (z0 : ℝ) = (230 * z1)) :
    ((404685 * (1 : ℝ)) : ℝ) < (128 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound10240681342770080067 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 : ℝ)
    (h0 : ((594 * z1) : ℝ) ≤ (256 * z3))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z1))
    (h3 : (z2 : ℝ) = z4)
    (h4 : (z0 : ℝ) = z5)
    (h5 : (z4 : ℝ) = (230 * z6))
    (h6 : (z5 : ℝ) = (220 * z6))
    (h7 : (z7 : ℝ) = z8)
    (h8 : (z8 : ℝ) = ((6 * z9) + z10))
    (h9 : (z9 : ℝ) = z1)
    (h10 : (z10 : ℝ) = (6 * z3))
    (h11 : (z7 : ℝ) ≤ z11)
    (h12 : (z11 : ℝ) ≤ z6) :
    ((z0 + (8 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound8006934303997670355 (z0 z1 z2 z3 z4 z5 z6 z7 z8 : ℝ)
    (h0 : (z2 : ℝ) ≤ z3)
    (h1 : ((0 : ℝ) : ℝ) < z2)
    (h2 : (z0 : ℝ) < z4)
    (h3 : (z4 : ℝ) = (z5 + z6))
    (h4 : (z5 : ℝ) = (z6 + z7))
    (h5 : (z6 : ℝ) = (z3 + z3))
    (h6 : (z7 : ℝ) = (z8 + z1))
    (h7 : (z8 : ℝ) = (z1 + z2))
    (h8 : ((16 * z3) : ℝ) < z0) :
    (z0 : ℝ) ≤ (8 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1517201969798169721 (z0 z1 z2 z3 z4 : ℝ)
    (h0 : ((100 * z1) : ℝ) < (70 * (1 : ℝ)))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z0 : ℝ) = z3)
    (h3 : (z2 : ℝ) = z4)
    (h4 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < (-z4))
    (h5 : ((256 * (-z4)) : ℝ) < (-z3)) :
    ((z0 + (4 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9627106353494914608 (z0 : ℝ)
    (h0 : ((5 * z0) : ℝ) < (-(1345823744 * (1 : ℝ))))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((0 : ℝ) : ℝ) < (-z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15175051749767463326 (z0 z1 : ℝ)
    (h0 : ((1319401 * (1 : ℝ)) : ℝ) < (320 * z1))
    (h1 : ((65536 * z1) : ℝ) < ((-z0) + (1048576 * (1 : ℝ)))) :
    ((5 * z0) : ℝ) < (-(1345823744 * (1 : ℝ))) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound11623894394701168360 (z0 z1 z2 : ℝ)
    (h0 : ((263925 * (1 : ℝ)) : ℝ) < (64 * z1))
    (h1 : ((-(7 * (1 : ℝ))) : ℝ) < (10 * z2))
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((1319401 * (1 : ℝ)) : ℝ) < (320 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound8719839268941140849 (z0 z1 : ℝ)
    (h0 : ((263925 * (1 : ℝ)) : ℝ) < (64 * z1))
    (h1 : (z0 : ℝ) = z1) :
    ((263925 * (1 : ℝ)) : ℝ) < (64 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound7986335297471232852 (z0 z1 : ℝ)
    (h0 : ((263925 * (1 : ℝ)) : ℝ) < (64 * z1))
    (h1 : (z1 : ℝ) ≤ z0) :
    ((263925 * (1 : ℝ)) : ℝ) < (64 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2195068009318849335 (z0 z1 : ℝ)
    (h0 : ((3519 * (1 : ℝ)) : ℝ) < (256 * z1))
    (h1 : (z0 : ℝ) = (300 * z1)) :
    ((263925 * (1 : ℝ)) : ℝ) < (64 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound16516095736635512186 (z0 z1 : ℝ)
    (h0 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h1 : (z0 : ℝ) = (-z1)) :
    ((-(7 * (1 : ℝ))) : ℝ) < (10 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14678289325516672373 (z0 z1 : ℝ)
    (h0 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h1 : (z0 : ℝ) = z1) :
    ((10 * z0) : ℝ) < (7 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5893579633131836170 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : (z0 : ℝ) = (-z1)) :
    (z0 : ℝ) < (0 : ℝ) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1196809415320053656 (z0 z1 : ℝ)
    (h0 : (z1 : ℝ) ≤ (0 : ℝ))
    (h1 : ((2 * z0) : ℝ) = z1) :
    (z0 : ℝ) ≤ (0 : ℝ) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound16685182244674746185 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ z1)
    (h1 : (z0 : ℝ) = (-z1)) :
    (z0 : ℝ) ≤ (0 : ℝ) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1459555302362965335 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 : ℝ)
    (h0 : ((594 * z1) : ℝ) ≤ (256 * z3))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z1))
    (h3 : (z4 : ℝ) = (300 * z5))
    (h4 : (z0 : ℝ) = z6)
    (h5 : (z7 : ℝ) = z8)
    (h6 : (z6 : ℝ) = (220 * z5))
    (h7 : (z9 : ℝ) = z10)
    (h8 : (z10 : ℝ) = ((6 * z11) + z12))
    (h9 : (z13 : ℝ) = (-z11))
    (h10 : (z11 : ℝ) = z1)
    (h11 : (z12 : ℝ) = (6 * z3))
    (h12 : (z9 : ℝ) ≤ z14)
    (h13 : (z14 : ℝ) ≤ z5)
    (h14 : (z4 : ℝ) ≤ z8)
    (h15 : (z2 : ℝ) = (z7 + z13)) :
    ((z0 + (8 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2201975628694406258 (z0 z1 z2 z3 z4 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z0)
    (h1 : (z1 : ℝ) ≤ z2)
    (h2 : (z3 : ℝ) < z4)
    (h3 : ((2 * z3) : ℝ) = z2)
    (h4 : (z1 : ℝ) = (10 * z0))
    (h5 : (z4 : ℝ) = (3 * z0)) :
    False := by
  linarith

end

end OAI.Linear.TranslationPath

end

section

namespace OAI.Linear.ElementaryTransport
noncomputable section

set_option maxHeartbeats 3000000 in
theorem linearBound16420242658879099852 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ)
    (h0 : (z0 : ℝ) ≤ (z1 + ((Nat.cast (1 : ℕ) : ℝ) * z2)))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((100 * z2) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z3 : ℝ) ≤ z4)
    (h4 : (z5 : ℝ) = z6)
    (h5 : (z7 : ℝ) = z8)
    (h6 : (z6 : ℝ) = (-(385 * z4)))
    (h7 : (z8 : ℝ) = (-(383 * z4)))
    (h8 : (z1 : ℝ) = (z5 + z9))
    (h9 : (z0 : ℝ) = (z7 + z9))
    (h10 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z3) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6653081069076674745 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : ((100 * z2) : ℝ) < (70 * (1 : ℝ)))
    (h2 : (z3 : ℝ) ≤ z4)
    (h3 : (z5 : ℝ) = z6)
    (h4 : (z7 : ℝ) = z1)
    (h5 : (z8 : ℝ) = z0)
    (h6 : (z6 : ℝ) = (10000 * z4))
    (h7 : (z9 : ℝ) = z10)
    (h8 : (z10 : ℝ) = (-(383 * z4)))
    (h9 : (z5 : ℝ) ≤ z11)
    (h10 : (z12 : ℝ) = (z9 + z11))
    (h11 : ((65536 * z12) : ℝ) < (z0 + (1048576 * (1 : ℝ))))
    (h12 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z3)
    (h13 : (z13 : ℝ) ≤ z7)
    (h14 : (z8 : ℝ) ≤ (z13 + ((Nat.cast (1 : ℕ) : ℝ) * z2))) :
    (z0 : ℝ) ≤ (2 * z1) := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1641831491450980595 (z0 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : (z0 : ℝ) = (1000000 * (1 : ℝ))) :
    ((0 : ℝ) : ℝ) < z0 := by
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
theorem linearBound15302411238826466931 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 : ℝ)
    (h0 : (z0 : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((100 * z2) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z3 : ℝ) ≤ z4)
    (h4 : (z5 : ℝ) = z6)
    (h5 : (z1 : ℝ) = z7)
    (h6 : (z8 : ℝ) = z9)
    (h7 : (z6 : ℝ) = (10000 * z4))
    (h8 : (z7 : ℝ) = (3 * z4))
    (h9 : (z10 : ℝ) = z11)
    (h10 : (z11 : ℝ) = (-(383 * z4)))
    (h11 : (z5 : ℝ) ≤ z12)
    (h12 : (z13 : ℝ) = (z10 + z12))
    (h13 : ((65536 * z13) : ℝ) < (z9 + (1048576 * (1 : ℝ))))
    (h14 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z3)
    (h15 : (z8 : ℝ) ≤ (z0 + ((Nat.cast (1 : ℕ) : ℝ) * z2))) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3767828527730364039 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ z1)
    (h1 : (z0 : ℝ) = (3 * z1)) :
    ((0 : ℝ) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound12796074346051368013 (z0 z1 z2 z3 : ℝ)
    (h0 : (z0 : ℝ) < z2)
    (h1 : (z2 : ℝ) = (z3 + z1))
    (h2 : ((2 * z3) : ℝ) < z0) :
    (z0 : ℝ) ≤ (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2159976835978739589 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 : ℝ)
    (h0 : ((69 * (1 : ℝ)) : ℝ) < (100 * z0))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z1 : ℝ) ≤ z2)
    (h3 : (z3 : ℝ) = (300 * z4))
    (h4 : (z5 : ℝ) = z6)
    (h5 : (z6 : ℝ) = (10000 * z2))
    (h6 : (z7 : ℝ) = z8)
    (h7 : (z8 : ℝ) = (-(385 * z2)))
    (h8 : (z5 : ℝ) ≤ z9)
    (h9 : ((65536 * z3) : ℝ) < (z1 + (1048576 * (1 : ℝ))))
    (h10 : (z10 : ℝ) ≤ z4)
    (h11 : (z11 : ℝ) = (z7 + z9))
    (h12 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z1)
    (h13 : ((z11 + ((Nat.cast (1 : ℕ) : ℝ) * z0)) : ℝ) ≤ z10) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound16993249908602289066 (z0 z1 z2 z3 z4 z5 : ℝ)
    (h0 : (z2 : ℝ) < z3)
    (h1 : (z3 : ℝ) = (z4 + z5))
    (h2 : (z4 : ℝ) = (z1 + z0))
    (h3 : ((4 * z0) : ℝ) < z2)
    (h4 : ((4 * z5) : ℝ) < z2) :
    ((2 * z0) : ℝ) ≤ z1 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound37847830698654605 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : ((100 * z1) : ℝ) < (70 * (1 : ℝ)))
    (h2 : (z3 : ℝ) ≤ z4)
    (h3 : (z5 : ℝ) = z6)
    (h4 : (z6 : ℝ) = (-(380 * z4)))
    (h5 : (z7 : ℝ) = z8)
    (h6 : (z8 : ℝ) = (-(385 * z4)))
    (h7 : (z2 : ℝ) = (z5 + z9))
    (h8 : (z0 : ℝ) = (z7 + z9))
    (h9 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z3) :
    ((z0 + (2 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound16121809083245458435 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : ((100 * z1) : ℝ) < (70 * (1 : ℝ)))
    (h2 : (z3 : ℝ) ≤ z4)
    (h3 : (z5 : ℝ) = z6)
    (h4 : (z6 : ℝ) = (-(380 * z4)))
    (h5 : (z7 : ℝ) = z8)
    (h6 : (z8 : ℝ) = (-(383 * z4)))
    (h7 : (z2 : ℝ) = (z5 + z9))
    (h8 : (z0 : ℝ) = (z7 + z9))
    (h9 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z3) :
    ((z0 + (2 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound16560118600830821185 (z0 z1 z2 z3 z4 z5 z6 z7 z8 : ℝ)
    (h0 : (z0 : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) ≤ z3)
    (h3 : (z4 : ℝ) = z5)
    (h4 : (z6 : ℝ) = z7)
    (h5 : (z5 : ℝ) = (-(385 * z3)))
    (h6 : (z7 : ℝ) = (-(360 * z3)))
    (h7 : (z1 : ℝ) = (z4 + z8))
    (h8 : (z0 : ℝ) = (z6 + z8))
    (h9 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z2) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6342516159261376994 (z0 z1 z2 z3 z4 : ℝ)
    (h0 : (z2 : ℝ) = z1)
    (h1 : (z3 : ℝ) = z0)
    (h2 : (z3 : ℝ) < z4)
    (h3 : (z4 : ℝ) ≤ z2) :
    (z0 : ℝ) < z1 := by
  linarith

end

end OAI.Linear.ElementaryTransport

end

section

namespace OAI.Linear.WittLengthThreshold
noncomputable section

set_option maxHeartbeats 3000000 in
theorem linearBound8677826359212796884 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 : ℝ)
    (h0 : (z0 : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z2))
    (h3 : (z3 : ℝ) = (8 * z1))
    (h4 : (z4 : ℝ) = z2)
    (h5 : (z5 : ℝ) = z6)
    (h6 : (z6 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z4) + z7))
    (h7 : ((594 * z2) : ℝ) ≤ (256 * z7))
    (h8 : (z5 : ℝ) ≤ z1)
    (h9 : (z8 : ℝ) ≤ (z0 + ((Nat.cast (1 : ℕ) : ℝ) * z2)))
    (h10 : (z9 : ℝ) = (z10 + z0))
    (h11 : (z3 : ℝ) < (z9 + (2 * z2)))
    (h12 : ((4 * z10) : ℝ) < (z8 + (8 * (1 : ℝ)))) :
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
theorem linearBound9820617760702590814 (z0 z1 z2 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < z2)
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
theorem linearBound11825106577500398686 (z0 z1 z2 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < z2)
    (h2 : ((z1 + ((Nat.cast (1 : ℕ) : ℝ) * z2)) : ℝ) ≤ z0) :
    ((0 : ℝ) : ℝ) < z0 := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5811928107307658890 (z0 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ (1 : ℝ))
    (h1 : ((69 * (1 : ℝ)) : ℝ) < (100 * z0)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound8445755240191275946 (z0 z1 z2 : ℝ)
    (h0 : ((1 : ℝ) : ℝ) ≤ z1)
    (h1 : ((1 : ℝ) : ℝ) ≤ z2)
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((2 * (1 : ℝ)) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15526751916096458912 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 : ℝ)
    (h0 : ((100 * z2) : ℝ) < (70 * (1 : ℝ)))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z3 : ℝ) = z0)
    (h3 : (z4 : ℝ) = z5)
    (h4 : (z6 : ℝ) = (8 * z7))
    (h5 : (z8 : ℝ) = z9)
    (h6 : (z10 : ℝ) = z11)
    (h7 : (z9 : ℝ) = z12)
    (h8 : (z11 : ℝ) = (2 * z13))
    (h9 : (z12 : ℝ) = (z14 + z15))
    (h10 : (z14 : ℝ) = z16)
    (h11 : (z15 : ℝ) = z17)
    (h12 : (z16 : ℝ) = (2 * z1))
    (h13 : (z3 : ℝ) < z4)
    (h14 : ((65536 * z6) : ℝ) < (z0 + (1048576 * (1 : ℝ))))
    (h15 : (z5 : ℝ) = (z8 + z10))
    (h16 : (z13 : ℝ) ≤ z7)
    (h17 : ((67108864 * (1 : ℝ)) : ℝ) < z0)
    (h18 : (z17 : ℝ) ≤ (z13 + ((Nat.cast (1 : ℕ) : ℝ) * z2))) :
    (z0 : ℝ) < (4 * z1) := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound11765334357493613743 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) ≤ (0 : ℝ))
    (h1 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h2 : ((1173 * (1 : ℝ)) : ℝ) < (64 * z2))
    (h3 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((z0 + (26 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17793059364664089148 (z0 : ℝ)
    (h0 : ((100 * z0) : ℝ) < (70 * (1 : ℝ))) :
    ((10 * z0) : ℝ) < (7 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6516056106542838087 (z0 z1 : ℝ)
    (h0 : ((1173 * (1 : ℝ)) : ℝ) < (512 * z1))
    (h1 : (z0 : ℝ) = (8 * z1)) :
    ((1173 * (1 : ℝ)) : ℝ) < (64 * z0) := by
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
theorem linearBound7405125104401745716 (z0 z1 z2 z3 z4 z5 z6 : ℝ)
    (h0 : ((69 * (1 : ℝ)) : ℝ) < (100 * z0))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z1 : ℝ) = (8 * z2))
    (h3 : (z3 : ℝ) = (z4 + z5))
    (h4 : (z4 : ℝ) ≤ z2)
    (h5 : (z5 : ℝ) < (z6 + (3 * z0)))
    (h6 : ((z6 + (63 * z0)) : ℝ) < z3)
    (h7 : (z1 : ℝ) ≤ (z4 + (4 * z0))) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15951257547710556476 (z0 : ℝ)
    (h0 : ((1525753 * (1 : ℝ)) : ℝ) < (10 * z0))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound7396790047834974380 (z0 z1 z2 : ℝ)
    (h0 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h1 : ((152576 * (1 : ℝ)) : ℝ) < z2)
    (h2 : (z2 : ℝ) = (z0 + z1)) :
    ((1525753 * (1 : ℝ)) : ℝ) < (10 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14678289325516672373 (z0 z1 : ℝ)
    (h0 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h1 : (z0 : ℝ) = z1) :
    ((10 * z0) : ℝ) < (7 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound11218997077482394125 (z0 z1 : ℝ)
    (h0 : ((1173 * (1 : ℝ)) : ℝ) < (64 * z1))
    (h1 : ((65536 * z1) : ℝ) < (z0 + (1048576 * (1 : ℝ)))) :
    ((152576 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound779877930039277095 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : (z0 : ℝ) = (2 * z1)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2649903103025190898 (z0 : ℝ)
    (h0 : ((49990631424 * (1 : ℝ)) : ℝ) < (5 * z0))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((1 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound10824669535974874506 (z0 z1 : ℝ)
    (h0 : ((1525753 * (1 : ℝ)) : ℝ) < (10 * z1))
    (h1 : ((65536 * z1) : ℝ) < (z0 + (1048576 * (1 : ℝ)))) :
    ((49990631424 * (1 : ℝ)) : ℝ) < (5 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound7765831755110475137 (z0 z1 z2 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : ((0 : ℝ) : ℝ) ≤ z2)
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6285221590718955096
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : ((5 : ℝ) : ℝ) = (5 * (1 : ℝ))) :
    ((0 : ℝ) : ℝ) < (5 : ℝ) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5861238594257958202 (z0 : ℝ)
    (h0 : ((10 * z0) : ℝ) < (57 * (1 : ℝ)))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    (z0 : ℝ) < (8 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5361214189558124442 (z0 z1 z2 : ℝ)
    (h0 : (z1 : ℝ) ≤ (5 * (1 : ℝ)))
    (h1 : ((10 * z2) : ℝ) < (7 * (1 : ℝ)))
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((10 * z0) : ℝ) < (57 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound11977624245747845155 (z0 : ℝ)
    (h0 : ((184467440737095516153 * (1 : ℝ)) : ℝ) < (10 * z0))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((9223372036854775808 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6662167435956777159 (z0 z1 : ℝ)
    (h0 : ((184467440737095516153 * (1 : ℝ)) : ℝ) < (10 * z1))
    (h1 : (z1 : ℝ) = z0) :
    ((184467440737095516153 * (1 : ℝ)) : ℝ) < (10 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound12897874329220443267 (z0 z1 z2 : ℝ)
    (h0 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h1 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z2)
    (h2 : (z2 : ℝ) = (z0 + z1)) :
    ((184467440737095516153 * (1 : ℝ)) : ℝ) < (10 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound13021793222855040627 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) ≤ (0 : ℝ))
    (h1 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h2 : ((1926 * (1 : ℝ)) : ℝ) < (25 * z2))
    (h3 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((z0 + (64 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6700242708758667947 (z0 z1 : ℝ)
    (h0 : ((963 * (1 : ℝ)) : ℝ) < (100 * z1))
    (h1 : (z0 : ℝ) = (8 * z1)) :
    ((1926 * (1 : ℝ)) : ℝ) < (25 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound182129882050840578 (z0 z1 : ℝ)
    (h0 : ((963 * (1 : ℝ)) : ℝ) < (100 * z1))
    (h1 : (z1 : ℝ) ≤ z0) :
    ((963 * (1 : ℝ)) : ℝ) < (100 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6356961653671256158 (z0 z1 z2 : ℝ)
    (h0 : ((10 * z1) : ℝ) < (21 * (1 : ℝ)))
    (h1 : ((1173 * (1 : ℝ)) : ℝ) < (100 * z2))
    (h2 : (z2 : ℝ) = (z0 + z1)) :
    ((963 * (1 : ℝ)) : ℝ) < (100 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9779425100349421389 (z0 z1 z2 : ℝ)
    (h0 : (z1 : ℝ) ≤ (0 : ℝ))
    (h1 : ((10 * z2) : ℝ) < (7 * (1 : ℝ)))
    (h2 : (z0 : ℝ) < (z1 + (3 * z2))) :
    ((10 * z0) : ℝ) < (21 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3026170296305340599 (z0 z1 z2 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ z1)
    (h1 : ((69 * (1 : ℝ)) : ℝ) < (100 * z2))
    (h2 : ((z1 + (17 * z2)) : ℝ) < z0) :
    ((1173 * (1 : ℝ)) : ℝ) < (100 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1313928517347749768 (z0 : ℝ)
    (h0 : ((1525753 * (1 : ℝ)) : ℝ) < (10 * z0))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((131072 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17975658152055306170 (z0 z1 : ℝ)
    (h0 : ((1525753 * (1 : ℝ)) : ℝ) < (10 * z1))
    (h1 : (z1 : ℝ) = z0) :
    ((1525753 * (1 : ℝ)) : ℝ) < (10 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound11071393284536894454 (z0 z1 z2 z3 z4 z5 z6 z7 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : ((100 * z2) : ℝ) < (70 * (1 : ℝ)))
    (h2 : (z3 : ℝ) = z0)
    (h3 : (z4 : ℝ) = z5)
    (h4 : (z6 : ℝ) = z2)
    (h5 : (z3 : ℝ) < z7)
    (h6 : (z7 : ℝ) = (z4 + z6))
    (h7 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z0)
    (h8 : ((10 * z5) : ℝ) < (57 * z1)) :
    (z0 : ℝ) ≤ (16 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2772585784497866783 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ)
    (h0 : (z0 : ℝ) < z1)
    (h1 : (z2 : ℝ) = (4 * z3))
    (h2 : (z0 : ℝ) = z4)
    (h3 : (z1 : ℝ) = z5)
    (h4 : (z4 : ℝ) = (-z2))
    (h5 : (z6 : ℝ) = z7)
    (h6 : (z7 : ℝ) = (-z8))
    (h7 : (z8 : ℝ) = (8 * z3))
    (h8 : (z5 : ℝ) = (z9 + z6))
    (h9 : (z9 : ℝ) ≤ z2) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17155458569672341665 (z0 z1 : ℝ)
    (h0 : ((425 * (1 : ℝ)) : ℝ) ≤ (128 * z0))
    (h1 : (z1 : ℝ) < (0 : ℝ))
    (h2 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h3 : (z1 : ℝ) = (4 * z0)) :
    False := by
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
theorem linearBound3561270422159772482 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : (z1 : ℝ) = (-z0)) :
    (z0 : ℝ) < (0 : ℝ) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15649278601134748321 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 : ℝ)
    (h0 : (z0 : ℝ) < z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (1 : ℝ))
    (h3 : (z3 : ℝ) = z4)
    (h4 : (z4 : ℝ) = (-z5))
    (h5 : (z5 : ℝ) = (4 * z6))
    (h6 : (z7 : ℝ) = z2)
    (h7 : (z8 : ℝ) = z9)
    (h8 : (z0 : ℝ) = z10)
    (h9 : (z9 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z7) + z11))
    (h10 : (z10 : ℝ) = (-z7))
    (h11 : ((594 * z2) : ℝ) ≤ (256 * z11))
    (h12 : (z8 : ℝ) ≤ z6)
    (h13 : (z1 : ℝ) = (z12 + z13))
    (h14 : (z12 : ℝ) ≤ z6)
    (h15 : (z14 : ℝ) ≤ z3)
    (h16 : (z13 : ℝ) = (z14 + z7)) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1859795408925165060 (z0 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : ((2 * z0) : ℝ) = (1 : ℝ)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17185146877918715035 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ z1)
    (h1 : (z0 : ℝ) = (2 * z1)) :
    ((0 : ℝ) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6527868649870186531 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : (z1 : ℝ) = (2 * z0)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound12914117583009500431 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 : ℝ)
    (h0 : ((594 * z0) : ℝ) ≤ (256 * z1))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (0 : ℝ))
    (h3 : (z0 : ℝ) = (1 : ℝ))
    (h4 : (z3 : ℝ) = z4)
    (h5 : (z4 : ℝ) = (-z5))
    (h6 : (z5 : ℝ) = (8 * z6))
    (h7 : (z7 : ℝ) = z8)
    (h8 : (z9 : ℝ) = z10)
    (h9 : (z8 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z11) + z1))
    (h10 : (z10 : ℝ) = (-z11))
    (h11 : (z11 : ℝ) = z0)
    (h12 : (z7 : ℝ) ≤ z6)
    (h13 : (z9 : ℝ) < z12)
    (h14 : (z12 : ℝ) = (z13 + z14))
    (h15 : (z13 : ℝ) = (z15 + z3))
    (h16 : (z16 : ℝ) ≤ z6)
    (h17 : (z15 : ℝ) ≤ (z17 + ((Nat.cast (1 : ℕ) : ℝ) * z0)))
    (h18 : (z14 : ℝ) ≤ (z2 + ((Nat.cast (1 : ℕ) : ℝ) * z0)))
    (h19 : (z17 : ℝ) ≤ (z16 + ((Nat.cast (1 : ℕ) : ℝ) * z0))) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2888992029279486161 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z0 : ℝ) = (z1 + (1 : ℝ))) :
    ((0 : ℝ) : ℝ) < z0 := by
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
theorem linearBound13284639473010930607 (z0 z1 z2 z3 z4 z5 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : (z2 : ℝ) ≤ z3)
    (h2 : (z2 : ℝ) = (z4 + (-z5)))
    (h3 : ((2 * z3) : ℝ) = (1 : ℝ))
    (h4 : (z0 : ℝ) = (z4 + z1))
    (h5 : (z1 : ℝ) = (z5 + (1 : ℝ))) :
    (z0 : ℝ) ≤ (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1067645308095894131 (z0 z1 : ℝ)
    (h0 : (z0 : ℝ) = (z1 + (1 : ℝ)))
    (h1 : ((1 : ℝ) : ℝ) ≤ z1) :
    (z0 : ℝ) ≤ (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound425451186197885511 (z0 : ℝ)
    (h0 : ((495615 * (1 : ℝ)) : ℝ) < z0)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((1 : ℝ) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5692012878769043481 (z0 z1 : ℝ)
    (h0 : ((495616 * (1 : ℝ)) : ℝ) < z1)
    (h1 : (z1 : ℝ) = (z0 + (1 : ℝ))) :
    ((495615 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9582848042306804182 (z0 z1 : ℝ)
    (h0 : ((377 * (1 : ℝ)) : ℝ) < (16 * z1))
    (h1 : ((65536 * z1) : ℝ) < (z0 + (1048576 * (1 : ℝ)))) :
    ((495616 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound12172175819634865368 (z0 z1 z2 : ℝ)
    (h0 : (z1 : ℝ) ≤ (1 : ℝ))
    (h1 : ((393 * (1 : ℝ)) : ℝ) < (16 * z2))
    (h2 : (z2 : ℝ) ≤ (z0 + ((Nat.cast (1 : ℕ) : ℝ) * z1))) :
    ((377 * (1 : ℝ)) : ℝ) < (16 * z0) := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound13550708096088396007 (z0 z1 z2 : ℝ)
    (h0 : (z1 : ℝ) ≤ (1 : ℝ))
    (h1 : ((409 * (1 : ℝ)) : ℝ) < (16 * z2))
    (h2 : (z2 : ℝ) = (z1 + z0)) :
    ((393 * (1 : ℝ)) : ℝ) < (16 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound13163031773784946414 (z0 z1 z2 : ℝ)
    (h0 : (z1 : ℝ) ≤ (0 : ℝ))
    (h1 : (z2 : ℝ) ≤ (1 : ℝ))
    (h2 : (z0 : ℝ) ≤ (z1 + ((Nat.cast (1 : ℕ) : ℝ) * z2))) :
    (z0 : ℝ) ≤ (1 : ℝ) := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17104487950499766431 (z0 z1 z2 : ℝ)
    (h0 : ((16 * z1) : ℝ) ≤ (-(425 * (1 : ℝ))))
    (h1 : ((-(1 : ℝ)) : ℝ) < z2)
    (h2 : (z2 : ℝ) = (z0 + z1)) :
    ((409 * (1 : ℝ)) : ℝ) < (16 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound690172080241189369 (z0 z1 : ℝ)
    (h0 : ((425 * (1 : ℝ)) : ℝ) ≤ (16 * z1))
    (h1 : (z0 : ℝ) = (-z1)) :
    ((16 * z0) : ℝ) ≤ (-(425 * (1 : ℝ))) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2547807840377298638 (z0 z1 : ℝ)
    (h0 : ((425 * (1 : ℝ)) : ℝ) ≤ (128 * z1))
    (h1 : (z0 : ℝ) = (8 * z1)) :
    ((425 * (1 : ℝ)) : ℝ) ≤ (16 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3912548564969473106 (z0 z1 : ℝ)
    (h0 : (z1 : ℝ) ≤ (1 : ℝ))
    (h1 : (z0 : ℝ) = (-z1)) :
    ((-(1 : ℝ)) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound313478214269929017 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 : ℝ)
    (h0 : (z0 : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (1 : ℝ))
    (h3 : (z3 : ℝ) = z4)
    (h4 : (z4 : ℝ) = (-z5))
    (h5 : (z5 : ℝ) = (8 * z1))
    (h6 : (z6 : ℝ) = z7)
    (h7 : (z8 : ℝ) = z9)
    (h8 : (z7 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z10) + z11))
    (h9 : (z9 : ℝ) = (-z10))
    (h10 : (z10 : ℝ) = z2)
    (h11 : ((594 * z2) : ℝ) ≤ (256 * z11))
    (h12 : (z6 : ℝ) ≤ z1)
    (h13 : (z8 : ℝ) < z12)
    (h14 : (z12 : ℝ) = (z13 + z14))
    (h15 : (z13 : ℝ) = (z15 + z3))
    (h16 : (z16 : ℝ) ≤ z1)
    (h17 : (z15 : ℝ) ≤ (z17 + ((Nat.cast (1 : ℕ) : ℝ) * z2)))
    (h18 : (z14 : ℝ) ≤ (z0 + ((Nat.cast (1 : ℕ) : ℝ) * z2)))
    (h19 : (z17 : ℝ) ≤ (z16 + ((Nat.cast (1 : ℕ) : ℝ) * z2))) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6043933243905274249 (z0 z1 : ℝ)
    (h0 : ((2 * (1 : ℝ)) : ℝ) < z1)
    (h1 : (z1 : ℝ) = (z0 + (1 : ℝ))) :
    ((1 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound12510570031297215662 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 : ℝ)
    (h0 : (z2 : ℝ) ≤ z3)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z4 : ℝ) ≤ z5)
    (h3 : (z6 : ℝ) = (1 : ℝ))
    (h4 : (z4 : ℝ) = (z7 + (-z1)))
    (h5 : ((2 * z5) : ℝ) = (1 : ℝ))
    (h6 : (z8 : ℝ) = (z7 + z0))
    (h7 : (z9 : ℝ) = z10)
    (h8 : (z0 : ℝ) = (z1 + (1 : ℝ)))
    (h9 : (z10 : ℝ) = (-z11))
    (h10 : (z11 : ℝ) = (8 * z3))
    (h11 : (z12 : ℝ) = z13)
    (h12 : (z14 : ℝ) = z15)
    (h13 : (z13 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z16) + z17))
    (h14 : (z15 : ℝ) = (-z16))
    (h15 : (z16 : ℝ) = z6)
    (h16 : ((594 * z6) : ℝ) ≤ (256 * z17))
    (h17 : (z12 : ℝ) ≤ z3)
    (h18 : (z14 : ℝ) < z18)
    (h19 : (z18 : ℝ) = (z19 + z20))
    (h20 : ((65536 * z21) : ℝ) < (z8 + (1048576 * (1 : ℝ))))
    (h21 : (z19 : ℝ) = (z21 + z9))
    (h22 : (z20 : ℝ) ≤ (z2 + ((Nat.cast (1 : ℕ) : ℝ) * z6))) :
    (z0 : ℝ) ≤ (2 * z1) := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound354747373440989156 (z0 z1 : ℝ)
    (h0 : ((425 * (1 : ℝ)) : ℝ) ≤ (128 * z0))
    (h1 : (z1 : ℝ) < (0 : ℝ))
    (h2 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h3 : (z1 : ℝ) = (8 * z0)) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15597925370310970447 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 : ℝ)
    (h0 : (z0 : ℝ) < z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (1 : ℝ))
    (h3 : (z3 : ℝ) = (20 * z4))
    (h4 : (z1 : ℝ) = (4 * z4))
    (h5 : (z5 : ℝ) = (-z6))
    (h6 : (z6 : ℝ) = (8 * z4))
    (h7 : (z7 : ℝ) = z8)
    (h8 : (z9 : ℝ) = z10)
    (h9 : (z10 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z11) + z12))
    (h10 : (z11 : ℝ) = z2)
    (h11 : (z13 : ℝ) = (-z11))
    (h12 : ((594 * z2) : ℝ) ≤ (256 * z12))
    (h13 : (z9 : ℝ) ≤ z4)
    (h14 : (z3 : ℝ) ≤ z14)
    (h15 : (z8 : ℝ) = (z15 + z5))
    (h16 : (z14 : ℝ) = (z15 + z11))
    (h17 : (z0 : ℝ) = (z7 + z13)) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2526176192146890826 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : ((2 * z0) : ℝ) = z1) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound13882127623406197965 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 : ℝ)
    (h0 : (z0 : ℝ) = (z1 + z2))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z3 : ℝ) = (0 : ℝ))
    (h3 : (z4 : ℝ) = (1 : ℝ))
    (h4 : (z5 : ℝ) = (20 * z6))
    (h5 : (z2 : ℝ) = z7)
    (h6 : (z7 : ℝ) = (-z8))
    (h7 : (z9 : ℝ) = (-z10))
    (h8 : (z8 : ℝ) = (8 * z6))
    (h9 : (z10 : ℝ) = z4)
    (h10 : (z11 : ℝ) = z12)
    (h11 : (z13 : ℝ) = z14)
    (h12 : (z14 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z10) + z15))
    (h13 : ((594 * z4) : ℝ) ≤ (256 * z15))
    (h14 : (z13 : ℝ) ≤ z6)
    (h15 : (z5 : ℝ) ≤ z16)
    (h16 : (z12 : ℝ) = (z17 + z7))
    (h17 : (z16 : ℝ) = (z17 + z10))
    (h18 : (z1 : ℝ) = (z11 + z9))
    (h19 : (z0 : ℝ) < z3) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6528352361052256525 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ)
    (h0 : (z0 : ℝ) < z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z2))
    (h3 : (z3 : ℝ) = z4)
    (h4 : (z5 : ℝ) = (8 * z1))
    (h5 : (z6 : ℝ) = z7)
    (h6 : (z7 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z8) + z9))
    (h7 : (z8 : ℝ) = z2)
    (h8 : ((594 * z2) : ℝ) ≤ (256 * z9))
    (h9 : (z6 : ℝ) ≤ z1)
    (h10 : (z3 : ℝ) ≤ z0)
    (h11 : ((65536 * z5) : ℝ) < (z4 + (1048576 * (1 : ℝ)))) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound11164632943280828905 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 : ℝ)
    (h0 : (z0 : ℝ) ≤ z1)
    (h1 : (z2 : ℝ) = (4 * z1))
    (h2 : (z3 : ℝ) = (-z4))
    (h3 : (z4 : ℝ) = z5)
    (h4 : (z5 : ℝ) = (-z6))
    (h5 : (z6 : ℝ) = (2 * z1))
    (h6 : (z7 : ℝ) = (z8 + z3))
    (h7 : (z8 : ℝ) = (z9 + z10))
    (h8 : (z9 : ℝ) ≤ z0)
    (h9 : (z10 : ℝ) ≤ z0)
    (h10 : (z2 : ℝ) < z7) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3488382173017167744 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 : ℝ)
    (h0 : (z0 : ℝ) < z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (1 : ℝ))
    (h3 : (z0 : ℝ) = z3)
    (h4 : (z1 : ℝ) = z4)
    (h5 : (z3 : ℝ) = (-z5))
    (h6 : (z4 : ℝ) = (-z6))
    (h7 : (z6 : ℝ) = (8 * z5))
    (h8 : (z7 : ℝ) = z8)
    (h9 : (z8 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z9) + z10))
    (h10 : (z9 : ℝ) = z2)
    (h11 : ((594 * z2) : ℝ) ≤ (256 * z10))
    (h12 : (z7 : ℝ) ≤ z5) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6879015501448179536 (z0 z1 z2 z3 z4 z5 z6 z7 z8 : ℝ)
    (h0 : (z0 : ℝ) ≤ z1)
    (h1 : (z2 : ℝ) = z3)
    (h2 : (z3 : ℝ) = (-z1))
    (h3 : (z4 : ℝ) = z5)
    (h4 : (z5 : ℝ) = (-z6))
    (h5 : (z6 : ℝ) = (2 * z1))
    (h6 : (z2 : ℝ) < z7)
    (h7 : (z7 : ℝ) = (z8 + z4))
    (h8 : (z8 : ℝ) ≤ z0) :
    False := by
  linarith

end

end OAI.Linear.WittLengthThreshold

end
