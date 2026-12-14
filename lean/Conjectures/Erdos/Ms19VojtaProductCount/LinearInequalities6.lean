import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith

/-
Linear consequences for the logarithmic estimates. The hypotheses are
kept as separate real inequalities and verified by rational arithmetic.
-/

section

namespace OAI.Linear.CongruenceCorrection
noncomputable section

set_option maxHeartbeats 3000000 in
theorem linearBound3752203752584417033 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 : ℝ)
    (h0 : (z0 : ℝ) < z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z2))
    (h3 : (z3 : ℝ) ≤ z4)
    (h4 : (z5 : ℝ) = (300 * z6))
    (h5 : (z7 : ℝ) = z8)
    (h6 : (z1 : ℝ) = (4 * z9))
    (h7 : (z8 : ℝ) = (10000 * z4))
    (h8 : (z10 : ℝ) = z11)
    (h9 : (z11 : ℝ) = (-(300 * z4)))
    (h10 : (z12 : ℝ) = z13)
    (h11 : (z13 : ℝ) = ((6 * z14) + z15))
    (h12 : (z14 : ℝ) = z2)
    (h13 : (z15 : ℝ) = (6 * z16))
    (h14 : ((594 * z2) : ℝ) ≤ (256 * z16))
    (h15 : (z12 : ℝ) ≤ z9)
    (h16 : (z7 : ℝ) ≤ z17)
    (h17 : ((65536 * z5) : ℝ) < (z3 + (1048576 * (1 : ℝ))))
    (h18 : (z9 : ℝ) ≤ z6)
    (h19 : (z18 : ℝ) ≤ z0)
    (h20 : (z18 : ℝ) = (z10 + z17)) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1641831491450980595 (z0 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : (z0 : ℝ) = (1000000 * (1 : ℝ))) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound11001896327723980288 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 : ℝ)
    (h0 : ((100 * z0) : ℝ) < (70 * (1 : ℝ)))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z1 : ℝ) ≤ z2)
    (h3 : (z3 : ℝ) = (300 * z4))
    (h4 : (z5 : ℝ) = z6)
    (h5 : (z7 : ℝ) = z8)
    (h6 : (z6 : ℝ) = (-(300 * z2)))
    (h7 : (z8 : ℝ) = (-(360 * z2)))
    (h8 : (z9 : ℝ) = (-z10))
    (h9 : (z11 : ℝ) = (3 * z12))
    (h10 : (z12 : ℝ) = z0)
    (h11 : ((65536 * z3) : ℝ) < (z1 + (1048576 * (1 : ℝ))))
    (h12 : (z13 : ℝ) ≤ z4)
    (h13 : (z10 : ℝ) = (z13 + z11))
    (h14 : (z14 : ℝ) ≤ z15)
    (h15 : (z14 : ℝ) = (z5 + z16))
    (h16 : (z17 : ℝ) = (z7 + z16))
    (h17 : (z18 : ℝ) = (z15 + z9))
    (h18 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z1)
    (h19 : (z18 : ℝ) ≤ z17) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14646021509387274456 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : (z0 : ℝ) = (8 * z1)) :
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
theorem linearBound11244563041829595140 (z0 z1 z2 z3 z4 : ℝ)
    (h0 : (z2 : ℝ) < z1)
    (h1 : (z2 : ℝ) = (z3 + z4))
    (h2 : (z3 : ℝ) = (-z0))
    (h3 : ((2 * z0) : ℝ) < z4) :
    (z0 : ℝ) ≤ z1 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound10292789434546120830 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 : ℝ)
    (h0 : ((594 * z1) : ℝ) ≤ (256 * z3))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z4 : ℝ) = (0 : ℝ))
    (h3 : ((69 * (1 : ℝ)) : ℝ) < (100 * z1))
    (h4 : (z5 : ℝ) = z4)
    (h5 : (z6 : ℝ) = (-z7))
    (h6 : (z8 : ℝ) = (3 * z9))
    (h7 : (z9 : ℝ) = z1)
    (h8 : (z10 : ℝ) = z11)
    (h9 : (z11 : ℝ) = ((6 * z9) + z12))
    (h10 : (z12 : ℝ) = (6 * z3))
    (h11 : (z10 : ℝ) ≤ z13)
    (h12 : (z5 : ℝ) ≤ z14)
    (h13 : (z7 : ℝ) = (z13 + z8))
    (h14 : (z2 : ℝ) = (z14 + z15))
    (h15 : (z0 : ℝ) = (z15 + z6)) :
    ((z0 + ((Nat.cast (1 : ℕ) : ℝ) * z1)) : ℝ) < z2 := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6180040061828767902 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 z26 z27 z28 z29 z30 z31 z32 : ℝ)
    (h0 : (z0 : ℝ) < z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z2))
    (h3 : (z3 : ℝ) = (300 * z4))
    (h4 : (z5 : ℝ) = z6)
    (h5 : (z0 : ℝ) = (4 * z7))
    (h6 : (z1 : ℝ) = z8)
    (h7 : (z6 : ℝ) = (10000 * z9))
    (h8 : (z10 : ℝ) = z11)
    (h9 : (z7 : ℝ) = z12)
    (h10 : (z8 : ℝ) = (-z13))
    (h11 : (z11 : ℝ) = (-(300 * z9)))
    (h12 : ((5 * z12) : ℝ) = z14)
    (h13 : ((2 * z13) : ℝ) = z15)
    (h14 : (z14 : ℝ) = (-z9))
    (h15 : (z16 : ℝ) = z17)
    (h16 : (z18 : ℝ) = (-z19))
    (h17 : (z20 : ℝ) = z2)
    (h18 : (z21 : ℝ) = (3 * z20))
    (h19 : (z22 : ℝ) = z23)
    (h20 : (z23 : ℝ) = ((6 * z20) + z24))
    (h21 : (z25 : ℝ) = (-z26))
    (h22 : (z24 : ℝ) = (6 * z26))
    (h23 : ((594 * z2) : ℝ) ≤ (256 * z26))
    (h24 : (z22 : ℝ) ≤ z27)
    (h25 : (z5 : ℝ) ≤ z28)
    (h26 : (z27 : ℝ) ≤ z4)
    (h27 : (z19 : ℝ) = (z27 + z21))
    (h28 : (z3 : ℝ) ≤ z17)
    (h29 : (z29 : ℝ) ≤ z30)
    (h30 : (z29 : ℝ) = (z10 + z28))
    (h31 : (z31 : ℝ) = (z16 + z25))
    (h32 : ((65536 * z31) : ℝ) < ((-z12) + (1048576 * (1 : ℝ))))
    (h33 : (z32 : ℝ) = (z30 + z18))
    (h34 : ((65536 * z32) : ℝ) < (z15 + (1048576 * (1 : ℝ)))) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5893579633131836170 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : (z0 : ℝ) = (-z1)) :
    (z0 : ℝ) < (0 : ℝ) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5613876946794782328 (z0 z1 : ℝ)
    (h0 : (z1 : ℝ) ≤ (0 : ℝ))
    (h1 : ((5 * z0) : ℝ) = z1) :
    (z0 : ℝ) ≤ (0 : ℝ) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound16685182244674746185 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ z1)
    (h1 : (z0 : ℝ) = (-z1)) :
    (z0 : ℝ) ≤ (0 : ℝ) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9839492498034876318 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 : ℝ)
    (h0 : (z0 : ℝ) = (z1 + z2))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z3))
    (h3 : (z4 : ℝ) ≤ z5)
    (h4 : (z6 : ℝ) = (300 * z7))
    (h5 : (z8 : ℝ) = z9)
    (h6 : (z1 : ℝ) = z10)
    (h7 : (z9 : ℝ) = (-(360 * z5)))
    (h8 : (z10 : ℝ) = (-(380 * z5)))
    (h9 : (z11 : ℝ) = z12)
    (h10 : (z12 : ℝ) = ((6 * z13) + z14))
    (h11 : (z13 : ℝ) = z3)
    (h12 : (z14 : ℝ) = (6 * z15))
    (h13 : ((594 * z3) : ℝ) ≤ (256 * z15))
    (h14 : (z11 : ℝ) ≤ z16)
    (h15 : ((65536 * z6) : ℝ) < (z4 + (1048576 * (1 : ℝ))))
    (h16 : (z16 : ℝ) ≤ z7)
    (h17 : (z17 : ℝ) < z0)
    (h18 : (z17 : ℝ) = (z8 + z2)) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound11004126497415537382 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 : ℝ)
    (h0 : (z0 : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z2))
    (h3 : (z3 : ℝ) ≤ z4)
    (h4 : (z5 : ℝ) = (300 * z6))
    (h5 : (z7 : ℝ) = z8)
    (h6 : (z1 : ℝ) = z9)
    (h7 : (z10 : ℝ) = z11)
    (h8 : (z8 : ℝ) = (10000 * z4))
    (h9 : (z9 : ℝ) = (3 * z4))
    (h10 : (z12 : ℝ) = z13)
    (h11 : (z13 : ℝ) = (-(360 * z4)))
    (h12 : (z14 : ℝ) = z15)
    (h13 : (z15 : ℝ) = ((6 * z16) + z17))
    (h14 : (z16 : ℝ) = z2)
    (h15 : (z17 : ℝ) = (6 * z18))
    (h16 : ((594 * z2) : ℝ) ≤ (256 * z18))
    (h17 : (z14 : ℝ) ≤ z19)
    (h18 : (z7 : ℝ) ≤ z20)
    (h19 : (z10 : ℝ) < z0)
    (h20 : ((65536 * z5) : ℝ) < (z3 + (1048576 * (1 : ℝ))))
    (h21 : (z19 : ℝ) ≤ z6)
    (h22 : (z21 : ℝ) = (z12 + z20))
    (h23 : ((65536 * z21) : ℝ) < (z11 + (1048576 * (1 : ℝ)))) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14592708549175137928 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 : ℝ)
    (h0 : ((594 * z0) : ℝ) ≤ (256 * z1))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z0))
    (h3 : (z2 : ℝ) = (300 * z3))
    (h4 : (z4 : ℝ) = (2 * z5))
    (h5 : (z6 : ℝ) = z7)
    (h6 : (z7 : ℝ) = ((6 * z8) + z9))
    (h7 : (z8 : ℝ) = z0)
    (h8 : (z9 : ℝ) = (6 * z1))
    (h9 : (z6 : ℝ) ≤ z5)
    (h10 : (z5 : ℝ) ≤ z3)
    (h11 : (z2 : ℝ) ≤ z10)
    (h12 : ((z10 + (3 * z0)) : ℝ) ≤ z4) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound13177081959679204537 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : ((100 * z2) : ℝ) < (70 * (1 : ℝ)))
    (h2 : (z3 : ℝ) ≤ z0)
    (h3 : (z4 : ℝ) = z1)
    (h4 : (z5 : ℝ) = z6)
    (h5 : (z6 : ℝ) = (-(360 * z0)))
    (h6 : (z7 : ℝ) = z8)
    (h7 : (z8 : ℝ) = (-(380 * z0)))
    (h8 : (z9 : ℝ) = (z5 + z10))
    (h9 : (z11 : ℝ) = (z7 + z10))
    (h10 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z3)
    (h11 : (z12 : ℝ) ≤ z4)
    (h12 : (z13 : ℝ) = (z12 + z11))
    (h13 : (z9 : ℝ) ≤ (z13 + (2 * z2))) :
    ((8 * z0) : ℝ) ≤ z1 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound4188322826654487659 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : (z1 : ℝ) ≤ (4 * z0)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3982889828943494483 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 : ℝ)
    (h0 : ((z0 + (2 * z1)) : ℝ) ≤ z2)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z3 : ℝ) ≤ z4)
    (h3 : (z5 : ℝ) = (300 * z6))
    (h4 : (z7 : ℝ) = z8)
    (h5 : (z8 : ℝ) = (10000 * z4))
    (h6 : (z9 : ℝ) = z10)
    (h7 : (z10 : ℝ) = (-(380 * z4)))
    (h8 : (z7 : ℝ) ≤ z11)
    (h9 : ((65536 * z5) : ℝ) < (z3 + (1048576 * (1 : ℝ))))
    (h10 : (z12 : ℝ) ≤ z6)
    (h11 : (z13 : ℝ) = (z9 + z11))
    (h12 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z3)
    (h13 : (z14 : ℝ) ≤ (z15 + z12))
    (h14 : (z2 : ℝ) ≤ (z14 + (2 * z1)))
    (h15 : (z0 : ℝ) = (z15 + z13)) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound4848562295381818298 (z0 z1 z2 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < z2)
    (h2 : ((z1 + (20 * z2)) : ℝ) ≤ z0) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5811928107307658890 (z0 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ (1 : ℝ))
    (h1 : ((69 * (1 : ℝ)) : ℝ) < (100 * z0)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound12466716228109876353 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 : ℝ)
    (h0 : ((4 * z1) : ℝ) < z2)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((100 * z3) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z4 : ℝ) ≤ z5)
    (h4 : (z2 : ℝ) < z6)
    (h5 : (z7 : ℝ) = z8)
    (h6 : (z6 : ℝ) = (z9 + z1))
    (h7 : (z8 : ℝ) = (10000 * z5))
    (h8 : (z10 : ℝ) = z11)
    (h9 : (z9 : ℝ) = (z12 + z13))
    (h10 : (z11 : ℝ) = (-(360 * z5)))
    (h11 : (z13 : ℝ) = (z0 + z14))
    (h12 : (z7 : ℝ) ≤ z15)
    (h13 : (z16 : ℝ) < z17)
    (h14 : (z16 : ℝ) = (z10 + z15))
    (h15 : ((65536 * z18) : ℝ) < (z9 + (1048576 * (1 : ℝ))))
    (h16 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z4)
    (h17 : (z17 : ℝ) ≤ (z18 + ((Nat.cast (1 : ℕ) : ℝ) * z3)))
    (h18 : ((4 * z14) : ℝ) < z2)
    (h19 : ((4 * z12) : ℝ) < z9) :
    ((1048576 * (1 : ℝ)) : ℝ) ≤ z0 := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14071914004368624129 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : ((100 * z1) : ℝ) < (70 * (1 : ℝ)))
    (h2 : (z3 : ℝ) ≤ z4)
    (h3 : (z5 : ℝ) = z6)
    (h4 : (z6 : ℝ) = (-(360 * z4)))
    (h5 : (z7 : ℝ) = z8)
    (h6 : (z8 : ℝ) = (-(380 * z4)))
    (h7 : (z2 : ℝ) = (z5 + z9))
    (h8 : (z0 : ℝ) = (z7 + z9))
    (h9 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z3) :
    ((z0 + (2 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound7765831755110475137 (z0 z1 z2 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : ((0 : ℝ) : ℝ) ≤ z2)
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound4762773632458626225 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : (z2 : ℝ) ≤ z3)
    (h2 : (z4 : ℝ) < z0)
    (h3 : (z5 : ℝ) = z6)
    (h4 : (z0 : ℝ) = (z1 + z7))
    (h5 : (z6 : ℝ) = (10000 * z3))
    (h6 : (z8 : ℝ) = z9)
    (h7 : (z9 : ℝ) = (-(380 * z3)))
    (h8 : (z5 : ℝ) ≤ z10)
    (h9 : (z11 : ℝ) = (z8 + z10))
    (h10 : ((65536 * z11) : ℝ) < (z7 + (1048576 * (1 : ℝ))))
    (h11 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z2)
    (h12 : ((4 * z7) : ℝ) < z4) :
    (z0 : ℝ) ≤ (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound12107550345354898010 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : ((100 * z1) : ℝ) < (70 * (1 : ℝ)))
    (h2 : (z3 : ℝ) ≤ z4)
    (h3 : (z5 : ℝ) = (300 * z6))
    (h4 : (z7 : ℝ) = z8)
    (h5 : (z8 : ℝ) = (10000 * z4))
    (h6 : (z9 : ℝ) = z10)
    (h7 : (z10 : ℝ) = (-(360 * z4)))
    (h8 : (z7 : ℝ) ≤ z11)
    (h9 : ((65536 * z5) : ℝ) < (z3 + (1048576 * (1 : ℝ))))
    (h10 : (z0 : ℝ) ≤ z6)
    (h11 : (z12 : ℝ) < z13)
    (h12 : (z12 : ℝ) = (z9 + z11))
    (h13 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z3)
    (h14 : (z13 : ℝ) ≤ (z2 + ((Nat.cast (1 : ℕ) : ℝ) * z1))) :
    ((z0 + (2 * z1)) : ℝ) < z2 := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15527950246771991132 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 : ℝ)
    (h0 : ((4 * z2) : ℝ) < z0)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z3 : ℝ) ≤ z4)
    (h3 : (z0 : ℝ) < z5)
    (h4 : (z6 : ℝ) = z7)
    (h5 : (z5 : ℝ) = (z8 + z2))
    (h6 : (z7 : ℝ) = (10000 * z4))
    (h7 : (z8 : ℝ) = (z9 + z10))
    (h8 : (z11 : ℝ) = z12)
    (h9 : (z12 : ℝ) = (-(380 * z4)))
    (h10 : (z10 : ℝ) = (z1 + z13))
    (h11 : (z6 : ℝ) ≤ z14)
    (h12 : (z15 : ℝ) = (z11 + z14))
    (h13 : ((65536 * z15) : ℝ) < (z2 + (1048576 * (1 : ℝ))))
    (h14 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z3)
    (h15 : ((4 * z13) : ℝ) < z0)
    (h16 : ((4 * z9) : ℝ) < z8) :
    (z0 : ℝ) ≤ (4 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6748638345255964442 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 : ℝ)
    (h0 : ((69 * (1 : ℝ)) : ℝ) < (100 * z0))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z1 : ℝ) = (300 * z2))
    (h3 : (z3 : ℝ) = (2 * z4))
    (h4 : (z5 : ℝ) = z0)
    (h5 : (z6 : ℝ) = z7)
    (h6 : (z7 : ℝ) = ((6 * z5) + z8))
    (h7 : (z8 : ℝ) = (6 * z9))
    (h8 : ((594 * z0) : ℝ) ≤ (256 * z9))
    (h9 : (z6 : ℝ) ≤ z4)
    (h10 : (z4 : ℝ) ≤ z2)
    (h11 : (z1 : ℝ) ≤ z10)
    (h12 : (z10 : ℝ) ≤ (z3 + (3 * z0))) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound11885901412151313051 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 : ℝ)
    (h0 : ((100 * z2) : ℝ) < (70 * (1 : ℝ)))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z3 : ℝ) = z1)
    (h3 : (z4 : ℝ) = z5)
    (h4 : ((2 * z5) : ℝ) = z6)
    (h5 : (z6 : ℝ) = (-z0))
    (h6 : (z7 : ℝ) = (4 * z8))
    (h7 : (z8 : ℝ) = z9)
    (h8 : ((5 * z9) : ℝ) = z6)
    (h9 : ((256 * z10) : ℝ) ≤ (595 * z2))
    (h10 : (z4 : ℝ) < z11)
    (h11 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < (-z9))
    (h12 : (z12 : ℝ) ≤ z3)
    (h13 : ((z13 + (-z10)) : ℝ) ≤ z7)
    (h14 : (z14 : ℝ) = (z12 + z13))
    (h15 : (z11 : ℝ) ≤ (z14 + ((Nat.cast (1 : ℕ) : ℝ) * z2))) :
    (z0 : ℝ) ≤ (8 * z1) := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound16953022129078280146 (z0 : ℝ)
    (h0 : (z0 : ℝ) < (-(269104000 * (1 : ℝ))))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((0 : ℝ) : ℝ) < (-z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound10365056738774969854 (z0 z1 : ℝ)
    (h0 : ((2110567 * (1 : ℝ)) : ℝ) < (512 * z1))
    (h1 : ((65536 * z1) : ℝ) < ((-z0) + (1048576 * (1 : ℝ)))) :
    (z0 : ℝ) < (-(269104000 * (1 : ℝ))) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound10933920632022654328 (z0 z1 z2 : ℝ)
    (h0 : ((263925 * (1 : ℝ)) : ℝ) < (64 * z1))
    (h1 : ((-(833 * (1 : ℝ))) : ℝ) < (512 * z2))
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((2110567 * (1 : ℝ)) : ℝ) < (512 * z0) := by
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
theorem linearBound5724212533270190312 (z0 z1 : ℝ)
    (h0 : ((512 * z1) : ℝ) < (833 * (1 : ℝ)))
    (h1 : (z0 : ℝ) = (-z1)) :
    ((-(833 * (1 : ℝ))) : ℝ) < (512 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15886237344224761545 (z0 z1 : ℝ)
    (h0 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h1 : ((256 * z0) : ℝ) ≤ (595 * z1)) :
    ((512 * z0) : ℝ) < (833 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3328925990628984868 (z0 z1 : ℝ)
    (h0 : (z1 : ℝ) < (0 : ℝ))
    (h1 : ((5 * z0) : ℝ) = z1) :
    (z0 : ℝ) < (0 : ℝ) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5641534278315781579 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) ≤ (0 : ℝ))
    (h1 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h2 : ((2110567 * (1 : ℝ)) : ℝ) < (512 * z2))
    (h3 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((z0 + (64 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9820617760702590814 (z0 z1 z2 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < z2)
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5940952022364924592 (z0 z1 z2 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) ≤ z2)
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((0 : ℝ) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17185146877918715035 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ z1)
    (h1 : (z0 : ℝ) = (2 * z1)) :
    ((0 : ℝ) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound779877930039277095 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : (z0 : ℝ) = (2 * z1)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2733809064086726840 (z0 z1 z2 z3 : ℝ)
    (h0 : (z2 : ℝ) = (2 * z1))
    (h1 : (z0 : ℝ) = (z3 + z2))
    (h2 : (z3 : ℝ) = (z1 + z2)) :
    (((Nat.cast (1 : ℕ) : ℝ) * z0) : ℝ) ≤ (5 * z1) := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2229797224339607105 (z0 z1 z2 z3 z4 : ℝ)
    (h0 : (z1 : ℝ) < z2)
    (h1 : (z2 : ℝ) = (z0 + z3))
    (h2 : (z3 : ℝ) = (2 * z4))
    (h3 : ((0 : ℝ) : ℝ) < z4)
    (h4 : ((4 * z4) : ℝ) < z1) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound4497604220399772102 (z0 z1 z2 z3 z4 z5 z6 : ℝ)
    (h0 : ((100 * z1) : ℝ) < (70 * (1 : ℝ)))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = z3)
    (h3 : ((2 * z3) : ℝ) = z4)
    (h4 : (z0 : ℝ) = (4 * z5))
    (h5 : (z5 : ℝ) = z6)
    (h6 : ((5 * z6) : ℝ) = z4)
    (h7 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < (-z6)) :
    ((z0 + (2 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound11966455313693450516 (z0 z1 z2 z3 z4 z5 z6 : ℝ)
    (h0 : (z0 : ℝ) = (z1 + z2))
    (h1 : (z2 : ℝ) = (2 * z3))
    (h2 : (z1 : ℝ) = (z4 + z5))
    (h3 : (z4 : ℝ) = (z6 + z5))
    (h4 : (z5 : ℝ) = (2 * z6))
    (h5 : ((0 : ℝ) : ℝ) < z3)
    (h6 : (z2 : ℝ) ≤ z5) :
    (z0 : ℝ) ≤ (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound8288116252696530567 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 : ℝ)
    (h0 : ((69 * (1 : ℝ)) : ℝ) < (100 * z0))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z1 : ℝ) = (300 * z2))
    (h3 : (z3 : ℝ) = (230 * z2))
    (h4 : (z4 : ℝ) = z5)
    (h5 : (z5 : ℝ) = ((6 * z6) + z7))
    (h6 : (z6 : ℝ) = z0)
    (h7 : (z7 : ℝ) = (6 * z8))
    (h8 : ((594 * z0) : ℝ) ≤ (256 * z8))
    (h9 : (z4 : ℝ) ≤ z9)
    (h10 : (z9 : ℝ) ≤ z2)
    (h11 : (z1 : ℝ) ≤ z10)
    (h12 : (z10 : ℝ) ≤ (z3 + (3 * z0))) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6648301878627080625 (z0 z1 z2 z3 z4 z5 z6 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : (z2 : ℝ) = z3)
    (h2 : (z4 : ℝ) = z5)
    (h3 : (z3 : ℝ) = (-z1))
    (h4 : ((5 * z5) : ℝ) = z6)
    (h5 : (z6 : ℝ) = (-z0))
    (h6 : (z2 : ℝ) < z4)
    (h7 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < (-z5)) :
    (z0 : ℝ) ≤ (8 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14720180716035396166 (z0 z1 z2 z3 z4 z5 z6 z7 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ z0)
    (h1 : (z0 : ℝ) ≤ z1)
    (h2 : (z2 : ℝ) = z3)
    (h3 : (z4 : ℝ) = (4 * z5))
    (h4 : ((2 * z3) : ℝ) = z6)
    (h5 : (z5 : ℝ) = z7)
    (h6 : (z6 : ℝ) = (-z1))
    (h7 : ((5 * z7) : ℝ) = z6)
    (h8 : (z2 : ℝ) < z4) :
    False := by
  linarith

end

end OAI.Linear.CongruenceCorrection

end

section

namespace OAI.Linear.AsymptoticEstimates
noncomputable section

set_option maxHeartbeats 3000000 in
theorem linearBound13338538149702246267 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 z26 z27 z28 z29 z30 : ℝ)
    (h0 : (z0 : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (0 : ℝ))
    (h3 : ((69 * (1 : ℝ)) : ℝ) < (100 * z3))
    (h4 : (z4 : ℝ) = z2)
    (h5 : (z5 : ℝ) = z6)
    (h6 : (z7 : ℝ) = z8)
    (h7 : ((256 * z9) : ℝ) ≤ (406 * z3))
    (h8 : (z10 : ℝ) = (200 * z11))
    (h9 : (z8 : ℝ) = (-z11))
    (h10 : (z12 : ℝ) = z13)
    (h11 : (z13 : ℝ) = (-(160 * z14)))
    (h12 : (z15 : ℝ) = z3)
    (h13 : ((594 * z3) : ℝ) ≤ (256 * z16))
    (h14 : (z6 : ℝ) = (100 * z14))
    (h15 : (z17 : ℝ) = z18)
    (h16 : (z18 : ℝ) = ((10 * z15) + z19))
    (h17 : (z20 : ℝ) = (-z21))
    (h18 : (z19 : ℝ) = (10 * z16))
    (h19 : (z21 : ℝ) = (2 * z15))
    (h20 : (z4 : ℝ) ≤ z22)
    (h21 : (z17 : ℝ) ≤ z11)
    (h22 : (z1 : ℝ) = (z5 + z15))
    (h23 : (z23 : ℝ) = (z22 + z10))
    (h24 : ((65536 * z23) : ℝ) < (z14 + (1048576 * (1 : ℝ))))
    (h25 : (z24 : ℝ) = (z25 + z26))
    (h26 : (z25 : ℝ) ≤ z0)
    (h27 : (z26 : ℝ) = (z27 + z9))
    (h28 : (z27 : ℝ) = (z12 + z28))
    (h29 : (z29 : ℝ) = (z7 + z28))
    (h30 : (z30 : ℝ) = (z29 + z20))
    (h31 : (z30 : ℝ) < z24) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3767828527730364039 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ z1)
    (h1 : (z0 : ℝ) = (3 * z1)) :
    ((0 : ℝ) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5925261504907060561 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ z1)
    (h1 : ((4 * z0) : ℝ) = z1) :
    ((0 : ℝ) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound65085994082540919 (z0 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : (z0 : ℝ) = (10000000000 * (1 : ℝ))) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound13589581203904599812 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : (z1 : ℝ) = (3 * z0)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound16124286928416280579 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : ((4 * z0) : ℝ) = z1) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2340532982029824435 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 : ℝ)
    (h0 : ((1 : ℝ) : ℝ) ≤ z0)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((100 * z1) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z2 : ℝ) = z3)
    (h4 : (z3 : ℝ) = (1000 * z0))
    (h5 : (z4 : ℝ) = z5)
    (h6 : (z6 : ℝ) = z7)
    (h7 : (z5 : ℝ) = (-(400 * z0)))
    (h8 : (z8 : ℝ) = z9)
    (h9 : (z9 : ℝ) = (-(10 * z0)))
    (h10 : ((256 * z10) : ℝ) ≤ (595 * z1))
    (h11 : (z2 : ℝ) ≤ z11)
    (h12 : (z12 : ℝ) = (z8 + z13))
    (h13 : (z14 : ℝ) = (z13 + z10))
    (h14 : (z7 : ℝ) = z15)
    (h15 : (z11 : ℝ) ≤ (z15 + ((Nat.cast (1 : ℕ) : ℝ) * z1)))
    (h16 : (z16 : ℝ) ≤ z14)
    (h17 : (z12 : ℝ) < (z17 + ((Nat.cast (1 : ℕ) : ℝ) * z1)))
    (h18 : (z18 : ℝ) = (z6 + z17))
    (h19 : (z16 : ℝ) = (z18 + z4)) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1078657090508845749 (z0 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : ((1048576 * (1 : ℝ)) : ℝ) ≤ z0) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound8036994840485573657 (z0 : ℝ)
    (h0 : ((64487423 * (1 : ℝ)) : ℝ) < z0)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound7409112868925990937 (z0 z1 z2 : ℝ)
    (h0 : ((64487424 * (1 : ℝ)) : ℝ) < z1)
    (h1 : (z2 : ℝ) ≤ (1 : ℝ))
    (h2 : (z0 : ℝ) = (z1 + (-z2))) :
    ((64487423 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound13918929297937347557 (z0 z1 : ℝ)
    (h0 : ((1000 * (1 : ℝ)) : ℝ) ≤ z1)
    (h1 : ((65536 * z1) : ℝ) < (z0 + (1048576 * (1 : ℝ)))) :
    ((64487424 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound16439566711504445335 (z0 z1 : ℝ)
    (h0 : ((1 : ℝ) : ℝ) ≤ z1)
    (h1 : (z0 : ℝ) = (1000 * z1)) :
    ((1000 * (1 : ℝ)) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3431704488035977020 (z0 z1 z2 : ℝ)
    (h0 : (z1 : ℝ) = (z0 + (-z2)))
    (h1 : (z2 : ℝ) ≤ z1) :
    (z0 : ℝ) ≤ (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound12155166093423822696 (z0 z1 : ℝ)
    (h0 : (z0 : ℝ) ≤ (1 : ℝ))
    (h1 : ((64487423 * (1 : ℝ)) : ℝ) < z1)
    (h2 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    (z0 : ℝ) ≤ z1 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound7765831755110475137 (z0 z1 z2 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : ((0 : ℝ) : ℝ) ≤ z2)
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1654644151487068079 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : ((594 * z1) : ℝ) ≤ (256 * z0)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5811928107307658890 (z0 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ (1 : ℝ))
    (h1 : ((69 * (1 : ℝ)) : ℝ) < (100 * z0)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound397974242000427423 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 : ℝ)
    (h0 : ((1048576 * z2) : ℝ) ≤ z3)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z3 : ℝ) < z4)
    (h3 : (z0 : ℝ) < (z1 + (1 : ℝ)))
    (h4 : (z5 : ℝ) = (z6 + (-z7)))
    (h5 : (z8 : ℝ) = z9)
    (h6 : (z7 : ℝ) = (1 : ℝ))
    (h7 : (z9 : ℝ) = (-(10 * z2)))
    (h8 : ((1048576 * z6) : ℝ) ≤ z3)
    (h9 : ((65536 * z10) : ℝ) < (z11 + (1048576 * (1 : ℝ))))
    (h10 : ((65536 * z12) : ℝ) < (z13 + (1048576 * (1 : ℝ))))
    (h11 : ((65536 * z4) : ℝ) < (z12 + (1048576 * (1 : ℝ))))
    (h12 : (z11 : ℝ) = z0)
    (h13 : (z10 : ℝ) = z14)
    (h14 : (z14 : ℝ) = (z8 + z13))
    (h15 : (z15 : ℝ) = z5)
    (h16 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z15) :
    (z0 : ℝ) < (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound8650937685748063137 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) ≤ (0 : ℝ))
    (h1 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h2 : ((9993 * (1 : ℝ)) : ℝ) < (10 * z2))
    (h3 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((z0 + (64 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17793059364664089148 (z0 : ℝ)
    (h0 : ((100 * z0) : ℝ) < (70 * (1 : ℝ))) :
    ((10 * z0) : ℝ) < (7 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6296257625075553766 (z0 z1 : ℝ)
    (h0 : ((9993 * (1 : ℝ)) : ℝ) < (10 * z1))
    (h1 : (z1 : ℝ) ≤ z0) :
    ((9993 * (1 : ℝ)) : ℝ) < (10 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound13105984399196571288 (z0 z1 z2 : ℝ)
    (h0 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h1 : ((1000 * (1 : ℝ)) : ℝ) ≤ z2)
    (h2 : (z2 : ℝ) ≤ (z0 + ((Nat.cast (1 : ℕ) : ℝ) * z1))) :
    ((9993 * (1 : ℝ)) : ℝ) < (10 * z0) := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound7664021132061882753 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 : ℝ)
    (h0 : ((1048576 * z1) : ℝ) ≤ z2)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) < z3)
    (h3 : (z4 : ℝ) < (z0 + (1 : ℝ)))
    (h4 : (z5 : ℝ) = (z6 + (-z7)))
    (h5 : (z8 : ℝ) = z9)
    (h6 : (z7 : ℝ) = (1 : ℝ))
    (h7 : (z9 : ℝ) = (-(10 * z1)))
    (h8 : ((1048576 * z6) : ℝ) ≤ z2)
    (h9 : ((65536 * z10) : ℝ) < (z11 + (1048576 * (1 : ℝ))))
    (h10 : ((65536 * z12) : ℝ) < (z13 + (1048576 * (1 : ℝ))))
    (h11 : ((65536 * z3) : ℝ) < (z12 + (1048576 * (1 : ℝ))))
    (h12 : (z11 : ℝ) = z4)
    (h13 : (z10 : ℝ) = z14)
    (h14 : (z14 : ℝ) = (z8 + z13))
    (h15 : (z15 : ℝ) = z5)
    (h16 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z15) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6837028627088475089 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 : ℝ)
    (h0 : ((1048576 * z0) : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((100 * z2) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z1 : ℝ) < z3)
    (h4 : ((1048576 * (-z4)) : ℝ) ≤ z1)
    (h5 : ((1048576 * (-z5)) : ℝ) ≤ z1)
    (h6 : ((65536 * z6) : ℝ) < (z7 + (1048576 * (1 : ℝ))))
    (h7 : ((65536 * z3) : ℝ) < (z6 + (1048576 * (1 : ℝ))))
    (h8 : (z8 : ℝ) = (z7 + z5))
    (h9 : (z9 : ℝ) = (z4 + z8))
    (h10 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z6)
    (h11 : (z10 : ℝ) ≤ (z0 + z6))
    (h12 : (z9 : ℝ) ≤ (z10 + (4 * z2))) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6733213402842253000 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) ≤ (0 : ℝ))
    (h1 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h2 : ((16777216 * (1 : ℝ)) : ℝ) < z2)
    (h3 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((z0 + (64 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound20892148475177232 (z0 : ℝ)
    (h0 : ((16 * (1 : ℝ)) : ℝ) ≤ (16 : ℝ))
    (h1 : ((1048576 * (16 : ℝ)) : ℝ) ≤ z0) :
    ((16777216 * (1 : ℝ)) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17702684980111937312 (z0 : ℝ)
    (h0 : ((1208925819614629173657600 * (1 : ℝ)) : ℝ) < z0)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((1 : ℝ) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1444520016904695736 (z0 z1 : ℝ)
    (h0 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z1)
    (h1 : ((65536 * z1) : ℝ) < (z0 + (1048576 * (1 : ℝ)))) :
    ((1208925819614629173657600 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14391378454809980995 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 : ℝ)
    (h0 : (z0 : ℝ) < z2)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z3 : ℝ) < z4)
    (h3 : (z2 : ℝ) = ((16 : ℝ) + z5))
    (h4 : ((16 : ℝ) : ℝ) = (16 * (1 : ℝ)))
    (h5 : (z5 : ℝ) = (8 * z1))
    (h6 : ((1048576 * (-z6)) : ℝ) ≤ z3)
    (h7 : ((1048576 * (-z7)) : ℝ) ≤ z3)
    (h8 : ((65536 * z8) : ℝ) < (z4 + (1048576 * (1 : ℝ))))
    (h9 : (z9 : ℝ) = (z4 + z7))
    (h10 : (z10 : ℝ) = (z6 + z9))
    (h11 : (z10 : ℝ) < z11)
    (h12 : ((65536 * z11) : ℝ) < (z2 + (1048576 * (1 : ℝ))))
    (h13 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z8) :
    (z0 : ℝ) ≤ (16 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2733970854131957219 (z0 z1 z2 z3 z4 z5 z6 : ℝ)
    (h0 : ((1048576 * (-z0)) : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) < (2 : ℝ))
    (h3 : (z1 : ℝ) < z3)
    (h4 : ((2 : ℝ) : ℝ) = (2 * (1 : ℝ)))
    (h5 : ((1048576 * (2 : ℝ)) : ℝ) ≤ z1)
    (h6 : (z4 : ℝ) = (z5 + z0))
    (h7 : ((65536 * z6) : ℝ) < (z5 + (1048576 * (1 : ℝ))))
    (h8 : ((65536 * z3) : ℝ) < (z6 + (1048576 * (1 : ℝ))))
    (h9 : ((65536 * z4) : ℝ) < (z2 + (1048576 * (1 : ℝ)))) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound4720519677509952371 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 : ℝ)
    (h0 : (z0 : ℝ) < (1 : ℝ))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z1))
    (h3 : (z2 : ℝ) < z3)
    (h4 : (z4 : ℝ) = ((5 * z5) + z6))
    (h5 : (z5 : ℝ) = z1)
    (h6 : ((594 * z1) : ℝ) ≤ (256 * z6))
    (h7 : ((1048576 * (-z7)) : ℝ) ≤ z2)
    (h8 : ((1048576 * (-z8)) : ℝ) ≤ z2)
    (h9 : ((1048576 * z4) : ℝ) ≤ z2)
    (h10 : ((65536 * z9) : ℝ) < (z10 + (1048576 * (1 : ℝ))))
    (h11 : ((65536 * z3) : ℝ) < (z9 + (1048576 * (1 : ℝ))))
    (h12 : (z11 : ℝ) = (z10 + z8))
    (h13 : (z12 : ℝ) = (z7 + z11))
    (h14 : ((65536 * z12) : ℝ) < (z0 + (1048576 * (1 : ℝ)))) :
    False := by
  linarith

end

end OAI.Linear.AsymptoticEstimates

end

section

namespace OAI.Linear.ProbeDimensions
noncomputable section

set_option maxHeartbeats 3000000 in
theorem linearBound14687214815733065823 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 : ℝ)
    (h0 : ((594 * z0) : ℝ) ≤ (256 * z1))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = z3)
    (h3 : (z0 : ℝ) = (1 : ℝ))
    (h4 : (z3 : ℝ) = (4 * z4))
    (h5 : (z5 : ℝ) = (100 * z6))
    (h6 : (z7 : ℝ) = (2 * z6))
    (h7 : (z8 : ℝ) = (-z9))
    (h8 : (z9 : ℝ) = (3 * z2))
    (h9 : (z10 : ℝ) = z11)
    (h10 : (z12 : ℝ) = z13)
    (h11 : (z13 : ℝ) = ((10 * z14) + z15))
    (h12 : (z14 : ℝ) = z0)
    (h13 : (z15 : ℝ) = (10 * z1))
    (h14 : (z12 : ℝ) ≤ z4)
    (h15 : (z4 : ℝ) ≤ z6)
    (h16 : (z5 : ℝ) ≤ z16)
    (h17 : (z17 : ℝ) = (z7 + z18))
    (h18 : (z19 : ℝ) = (z18 + z16))
    (h19 : (z11 : ℝ) = (z19 + z8))
    (h20 : (z10 : ℝ) < z20)
    (h21 : (z20 : ℝ) ≤ (z17 + ((Nat.cast (1 : ℕ) : ℝ) * z0))) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound65085994082540919 (z0 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : (z0 : ℝ) = (10000000000 * (1 : ℝ))) :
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
theorem linearBound1067645308095894131 (z0 z1 : ℝ)
    (h0 : (z0 : ℝ) = (z1 + (1 : ℝ)))
    (h1 : ((1 : ℝ) : ℝ) ≤ z1) :
    (z0 : ℝ) ≤ (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17513900149718627694 (z0 : ℝ)
    (h0 : ((3303424 * (1 : ℝ)) : ℝ) < z0)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((1 : ℝ) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9455735095756312716 (z0 z1 : ℝ)
    (h0 : ((2125 * (1 : ℝ)) : ℝ) ≤ (32 * z1))
    (h1 : ((65536 * z1) : ℝ) < (z0 + (1048576 * (1 : ℝ)))) :
    ((3303424 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1726630226505995344 (z0 z1 z2 : ℝ)
    (h0 : ((2125 * (1 : ℝ)) : ℝ) ≤ (32 * z1))
    (h1 : ((0 : ℝ) : ℝ) ≤ z2)
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((2125 * (1 : ℝ)) : ℝ) ≤ (32 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound8478753028439806138 (z0 z1 : ℝ)
    (h0 : ((2125 * (1 : ℝ)) : ℝ) ≤ (64 * z1))
    (h1 : (z0 : ℝ) = (2 * z1)) :
    ((2125 * (1 : ℝ)) : ℝ) ≤ (32 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15782057639392457543 (z0 z1 : ℝ)
    (h0 : ((2125 * (1 : ℝ)) : ℝ) ≤ (64 * z1))
    (h1 : (z1 : ℝ) ≤ z0) :
    ((2125 * (1 : ℝ)) : ℝ) ≤ (64 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound12936076637513486913 (z0 z1 : ℝ)
    (h0 : ((2125 * (1 : ℝ)) : ℝ) ≤ (64 * z1))
    (h1 : (z0 : ℝ) = z1) :
    ((2125 * (1 : ℝ)) : ℝ) ≤ (64 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound12257532415795490489 (z0 z1 z2 : ℝ)
    (h0 : ((1 : ℝ) : ℝ) ≤ z1)
    (h1 : ((1485 * (1 : ℝ)) : ℝ) ≤ (64 * z2))
    (h2 : (z0 : ℝ) = ((10 * z1) + z2)) :
    ((2125 * (1 : ℝ)) : ℝ) ≤ (64 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound7323668552080256655 (z0 z1 : ℝ)
    (h0 : ((297 * (1 : ℝ)) : ℝ) ≤ (128 * z1))
    (h1 : (z0 : ℝ) = (10 * z1)) :
    ((1485 * (1 : ℝ)) : ℝ) ≤ (64 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15981870790374341977 (z0 z1 : ℝ)
    (h0 : ((1 : ℝ) : ℝ) ≤ z1)
    (h1 : ((594 * z1) : ℝ) ≤ (256 * z0)) :
    ((297 * (1 : ℝ)) : ℝ) ≤ (128 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound809154953730126686 (z0 z1 : ℝ)
    (h0 : (z0 : ℝ) ≤ (0 : ℝ))
    (h1 : ((10000000000 * (1 : ℝ)) : ℝ) ≤ z1)
    (h2 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h3 : (z1 : ℝ) ≤ z0) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1229132450454068436 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 : ℝ)
    (h0 : ((69 * (1 : ℝ)) : ℝ) < (100 * z0))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z1 : ℝ) = (100 * z2))
    (h3 : (z3 : ℝ) = z4)
    (h4 : (z4 : ℝ) = ((10 * z5) + z6))
    (h5 : (z5 : ℝ) = z0)
    (h6 : (z6 : ℝ) = (10 * z7))
    (h7 : ((594 * z0) : ℝ) ≤ (256 * z7))
    (h8 : (z3 : ℝ) ≤ z2)
    (h9 : (z8 : ℝ) = z2)
    (h10 : (z1 : ℝ) ≤ z9)
    (h11 : (z9 : ℝ) < z10)
    (h12 : ((65536 * z11) : ℝ) < (z12 + (1048576 * (1 : ℝ))))
    (h13 : (z13 : ℝ) = (z14 + z11))
    (h14 : (z14 : ℝ) ≤ z2)
    (h15 : (z10 : ℝ) ≤ (z13 + ((Nat.cast (1 : ℕ) : ℝ) * z0)))
    (h16 : (z12 : ℝ) < (z8 + ((Nat.cast (1 : ℕ) : ℝ) * z0))) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15945445393354190737 (z0 : ℝ)
    (h0 : ((3 * (1 : ℝ)) : ℝ) < (10 * z0))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound11972034114007549108 (z0 z1 z2 : ℝ)
    (h0 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h1 : ((1 : ℝ) : ℝ) < z2)
    (h2 : (z2 : ℝ) = (z1 + z0)) :
    ((3 * (1 : ℝ)) : ℝ) < (10 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17793059364664089148 (z0 : ℝ)
    (h0 : ((100 * z0) : ℝ) < (70 * (1 : ℝ))) :
    ((10 * z0) : ℝ) < (7 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9769168965509856064 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) = (z2 + z1))
    (h1 : (z2 : ℝ) ≤ z1) :
    (z0 : ℝ) ≤ (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6701968947127701223 (z0 z1 : ℝ)
    (h0 : ((10 * z0) : ℝ) < (7 * (1 : ℝ)))
    (h1 : ((1490954233 * (1 : ℝ)) : ℝ) < (10 * z1))
    (h2 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    (z0 : ℝ) ≤ z1 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6461645775068526971 (z0 z1 z2 : ℝ)
    (h0 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h1 : ((149095424 * (1 : ℝ)) : ℝ) < z2)
    (h2 : (z2 : ℝ) = (z1 + z0)) :
    ((1490954233 * (1 : ℝ)) : ℝ) < (10 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound18439117361606956593 (z0 z1 : ℝ)
    (h0 : ((146625 * (1 : ℝ)) : ℝ) < (64 * z1))
    (h1 : ((65536 * z1) : ℝ) < (z0 + (1048576 * (1 : ℝ)))) :
    ((149095424 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17802043274221797977 (z0 z1 : ℝ)
    (h0 : ((146625 * (1 : ℝ)) : ℝ) < (64 * z1))
    (h1 : (z1 : ℝ) < z0) :
    ((146625 * (1 : ℝ)) : ℝ) < (64 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5288682810936043046 (z0 z1 : ℝ)
    (h0 : ((146625 * (1 : ℝ)) : ℝ) < (64 * z1))
    (h1 : (z1 : ℝ) ≤ z0) :
    ((146625 * (1 : ℝ)) : ℝ) < (64 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14088345054690873790 (z0 z1 : ℝ)
    (h0 : ((5865 * (1 : ℝ)) : ℝ) < (256 * z1))
    (h1 : (z0 : ℝ) = (100 * z1)) :
    ((146625 * (1 : ℝ)) : ℝ) < (64 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound12693047097452605422 (z0 z1 : ℝ)
    (h0 : ((5865 * (1 : ℝ)) : ℝ) < (256 * z1))
    (h1 : (z1 : ℝ) ≤ z0) :
    ((5865 * (1 : ℝ)) : ℝ) < (256 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3531707819143201180 (z0 z1 : ℝ)
    (h0 : ((5865 * (1 : ℝ)) : ℝ) < (256 * z1))
    (h1 : (z0 : ℝ) = z1) :
    ((5865 * (1 : ℝ)) : ℝ) < (256 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9084418815546127095 (z0 z1 z2 : ℝ)
    (h0 : ((69 * (1 : ℝ)) : ℝ) < (100 * z1))
    (h1 : ((20493 * (1 : ℝ)) : ℝ) < (1280 * z2))
    (h2 : (z0 : ℝ) = ((10 * z1) + z2)) :
    ((5865 * (1 : ℝ)) : ℝ) < (256 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14098799684080148085 (z0 z1 : ℝ)
    (h0 : ((69 * (1 : ℝ)) : ℝ) < (100 * z1))
    (h1 : (z0 : ℝ) = z1) :
    ((69 * (1 : ℝ)) : ℝ) < (100 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1737373841077408677 (z0 z1 : ℝ)
    (h0 : ((20493 * (1 : ℝ)) : ℝ) < (12800 * z1))
    (h1 : (z0 : ℝ) = (10 * z1)) :
    ((20493 * (1 : ℝ)) : ℝ) < (1280 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6497414349204489324 (z0 z1 : ℝ)
    (h0 : ((69 * (1 : ℝ)) : ℝ) < (100 * z1))
    (h1 : ((594 * z1) : ℝ) ≤ (256 * z0)) :
    ((20493 * (1 : ℝ)) : ℝ) < (12800 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5152687867275987453 (z0 z1 : ℝ)
    (h0 : (z0 : ℝ) < (z1 + (1 : ℝ)))
    (h1 : ((1 : ℝ) : ℝ) ≤ z1) :
    (z0 : ℝ) < (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6205510955102708597 (z0 : ℝ)
    (h0 : ((10000000000 * (1 : ℝ)) : ℝ) ≤ z0)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((1 : ℝ) : ℝ) ≤ z0 := by
  linarith

end

end OAI.Linear.ProbeDimensions

end
