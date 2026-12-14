import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith

/-
Linear consequences for the logarithmic estimates. The hypotheses are
kept as separate real inequalities and verified by rational arithmetic.
-/

section

namespace OAI.Linear.ProbeBounds
noncomputable section

set_option maxHeartbeats 3000000 in
theorem linearBound18243165355500780174 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 z26 z27 : ℝ)
    (h0 : ((34359738368 * z0) : ℝ) < (1 : ℝ))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((100 * z1) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z2 : ℝ) ≤ z3)
    (h4 : (z4 : ℝ) ≤ z3)
    (h5 : (z5 : ℝ) ≤ z3)
    (h6 : (z3 : ℝ) ≤ z6)
    (h7 : (z6 : ℝ) ≤ z7)
    (h8 : (z7 : ℝ) ≤ z8)
    (h9 : (z5 : ℝ) = (10000000000 * (1 : ℝ)))
    (h10 : (z9 : ℝ) = z10)
    (h11 : (z10 : ℝ) = (100000 * z8))
    (h12 : (z11 : ℝ) = z12)
    (h13 : (z13 : ℝ) = (-z14))
    (h14 : (z12 : ℝ) = (-z15))
    (h15 : (z14 : ℝ) = z1)
    (h16 : (z16 : ℝ) = (z17 + z0))
    (h17 : (z17 : ℝ) = (z2 + z4))
    (h18 : (z18 : ℝ) = (2 * z14))
    (h19 : (z9 : ℝ) ≤ z19)
    (h20 : (z15 : ℝ) = (z20 + z18))
    (h21 : ((65536 * z20) : ℝ) < (z3 + (1048576 * (1 : ℝ))))
    (h22 : ((65536 * z21) : ℝ) < (z6 + (1048576 * (1 : ℝ))))
    (h23 : (z22 : ℝ) = (z11 + z13))
    (h24 : (z23 : ℝ) < z24)
    (h25 : (z23 : ℝ) = (z22 + z19))
    (h26 : (z25 : ℝ) ≤ (z26 + z21))
    (h27 : (z24 : ℝ) ≤ (z25 + ((Nat.cast (1 : ℕ) : ℝ) * z1)))
    (h28 : (z26 : ℝ) = (z27 + z14))
    (h29 : ((65536 * z27) : ℝ) < (z16 + (1048576 * (1 : ℝ)))) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound10923965642901605991 (z0 z1 z2 : ℝ)
    (h0 : ((6400 * z0) : ℝ) < (-(159873 * (1 : ℝ))))
    (h1 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h2 : ((0 : ℝ) : ℝ) ≤ z2)
    (h3 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((z0 + (35 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15215874594534112219 (z0 z1 z2 : ℝ)
    (h0 : ((6400 * z1) : ℝ) < (-(155457 * (1 : ℝ))))
    (h1 : ((100 * z2) : ℝ) < (-(69 * (1 : ℝ))))
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((6400 * z0) : ℝ) < (-(159873 * (1 : ℝ))) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3762384782907033452 (z0 z1 : ℝ)
    (h0 : ((6400 * z1) : ℝ) < (-(155457 * (1 : ℝ))))
    (h1 : (z0 : ℝ) = z1) :
    ((6400 * z0) : ℝ) < (-(155457 * (1 : ℝ))) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17769221435325736102 (z0 z1 : ℝ)
    (h0 : ((155457 * (1 : ℝ)) : ℝ) < (6400 * z1))
    (h1 : (z0 : ℝ) = (-z1)) :
    ((6400 * z0) : ℝ) < (-(155457 * (1 : ℝ))) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9107524132530049977 (z0 z1 z2 : ℝ)
    (h0 : ((5865 * (1 : ℝ)) : ℝ) < (256 * z1))
    (h1 : ((69 * (1 : ℝ)) : ℝ) < (50 * z2))
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((155457 * (1 : ℝ)) : ℝ) < (6400 * z0) := by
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
theorem linearBound65085994082540919 (z0 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : (z0 : ℝ) = (10000000000 * (1 : ℝ))) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1902642682695603101 (z0 z1 : ℝ)
    (h0 : ((69 * (1 : ℝ)) : ℝ) < (100 * z1))
    (h1 : (z0 : ℝ) = (2 * z1)) :
    ((69 * (1 : ℝ)) : ℝ) < (50 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3362013073568670802 (z0 z1 : ℝ)
    (h0 : ((69 * (1 : ℝ)) : ℝ) < (100 * z1))
    (h1 : (z0 : ℝ) = (-z1)) :
    ((100 * z0) : ℝ) < (-(69 * (1 : ℝ))) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2905013424863439817 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : (z0 : ℝ) = (4 * z1)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17793059364664089148 (z0 : ℝ)
    (h0 : ((100 * z0) : ℝ) < (70 * (1 : ℝ))) :
    ((10 * z0) : ℝ) < (7 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2526176192146890826 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : ((2 * z0) : ℝ) = z1) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6205510955102708597 (z0 : ℝ)
    (h0 : ((10000000000 * (1 : ℝ)) : ℝ) ≤ z0)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((1 : ℝ) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound10243372798365439637 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 : ℝ)
    (h0 : ((100 * z2) : ℝ) < (70 * (1 : ℝ)))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z3 : ℝ) ≤ z4)
    (h3 : (z4 : ℝ) ≤ z5)
    (h4 : (z5 : ℝ) ≤ z6)
    (h5 : (z6 : ℝ) ≤ z7)
    (h6 : (z3 : ℝ) = (10000000000 * (1 : ℝ)))
    (h7 : (z8 : ℝ) = z9)
    (h8 : (z0 : ℝ) = (z6 + z1))
    (h9 : (z9 : ℝ) = (100000 * z7))
    (h10 : (z10 : ℝ) = z11)
    (h11 : (z12 : ℝ) = (-z13))
    (h12 : (z11 : ℝ) = (-z14))
    (h13 : (z13 : ℝ) = z2)
    (h14 : (z15 : ℝ) = (2 * z13))
    (h15 : (z8 : ℝ) ≤ z16)
    (h16 : (z14 : ℝ) = (z17 + z15))
    (h17 : ((65536 * z17) : ℝ) < (z4 + (1048576 * (1 : ℝ))))
    (h18 : (z18 : ℝ) = (z10 + z12))
    (h19 : (z19 : ℝ) < z20)
    (h20 : (z19 : ℝ) = (z18 + z16))
    (h21 : ((65536 * z20) : ℝ) < (z0 + (1048576 * (1 : ℝ)))) :
    (z0 : ℝ) ≤ (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5654369481046685232 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 : ℝ)
    (h0 : ((100 * z1) : ℝ) < (70 * (1 : ℝ)))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) ≤ z3)
    (h3 : (z3 : ℝ) ≤ z4)
    (h4 : (z4 : ℝ) ≤ z5)
    (h5 : (z5 : ℝ) ≤ z6)
    (h6 : (z2 : ℝ) = (10000000000 * (1 : ℝ)))
    (h7 : (z7 : ℝ) = z8)
    (h8 : (z9 : ℝ) = (z5 + z10))
    (h9 : (z8 : ℝ) = (100000 * z6))
    (h10 : (z11 : ℝ) = z12)
    (h11 : (z13 : ℝ) = (-z14))
    (h12 : (z12 : ℝ) = (-z15))
    (h13 : (z14 : ℝ) = z1)
    (h14 : (z16 : ℝ) = (2 * z14))
    (h15 : (z10 : ℝ) = (2 * z0))
    (h16 : (z7 : ℝ) ≤ z17)
    (h17 : (z15 : ℝ) = (z18 + z16))
    (h18 : ((65536 * z18) : ℝ) < (z3 + (1048576 * (1 : ℝ))))
    (h19 : (z19 : ℝ) = (z11 + z13))
    (h20 : (z20 : ℝ) < z21)
    (h21 : (z20 : ℝ) = (z19 + z17))
    (h22 : ((65536 * z21) : ℝ) < (z9 + (1048576 * (1 : ℝ)))) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound11600392505815135074 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 : ℝ)
    (h0 : ((34359738368 * z0) : ℝ) < (1 : ℝ))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((100 * z1) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z2 : ℝ) ≤ z3)
    (h4 : (z4 : ℝ) ≤ z3)
    (h5 : (z3 : ℝ) ≤ z5)
    (h6 : (z5 : ℝ) ≤ z6)
    (h7 : (z6 : ℝ) ≤ z7)
    (h8 : (z4 : ℝ) = (10000000000 * (1 : ℝ)))
    (h9 : (z8 : ℝ) = z9)
    (h10 : (z9 : ℝ) = (-(300 * z7)))
    (h11 : (z10 : ℝ) = (z11 + z0))
    (h12 : (z12 : ℝ) = z13)
    (h13 : (z11 : ℝ) = (z3 + z2))
    (h14 : (z13 : ℝ) = (-(390 * z7)))
    (h15 : (z14 : ℝ) = (z8 + z15))
    (h16 : (z16 : ℝ) = (z14 + z17))
    (h17 : (z18 : ℝ) = (z12 + z17))
    (h18 : ((65536 * z19) : ℝ) < (z5 + (1048576 * (1 : ℝ))))
    (h19 : (z16 : ℝ) < z20)
    (h20 : (z21 : ℝ) ≤ (z22 + z19))
    (h21 : (z23 : ℝ) ≤ (z21 + z15))
    (h22 : (z24 : ℝ) ≤ (z23 + z25))
    (h23 : (z20 : ℝ) ≤ (z24 + ((Nat.cast (1 : ℕ) : ℝ) * z1)))
    (h24 : ((65536 * z22) : ℝ) < (z10 + (1048576 * (1 : ℝ))))
    (h25 : (z25 : ℝ) ≤ (z18 + ((Nat.cast (1 : ℕ) : ℝ) * z1))) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17453072319405428281 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : (z0 : ℝ) = (z1 + (1 : ℝ))) :
    ((1 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15308270513467041315 (z0 z1 z2 z3 : ℝ)
    (h0 : (z2 : ℝ) < z0)
    (h1 : (z0 : ℝ) = (z3 + z1))
    (h2 : ((2 * z3) : ℝ) < z2) :
    (z0 : ℝ) ≤ (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound10982654097681589084 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 : ℝ)
    (h0 : ((65536 * z3) : ℝ) < (z4 + (1048576 * (1 : ℝ))))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((100 * z1) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z5 : ℝ) ≤ z6)
    (h4 : (z6 : ℝ) ≤ z7)
    (h5 : (z7 : ℝ) ≤ z4)
    (h6 : (z4 : ℝ) ≤ z8)
    (h7 : (z5 : ℝ) = (10000000000 * (1 : ℝ)))
    (h8 : (z9 : ℝ) = z10)
    (h9 : (z10 : ℝ) = (100000 * z8))
    (h10 : (z11 : ℝ) = z12)
    (h11 : (z12 : ℝ) = (-(300 * z8)))
    (h12 : (z9 : ℝ) ≤ z13)
    (h13 : (z14 : ℝ) = (z11 + z15))
    (h14 : (z2 : ℝ) = (z14 + z13))
    (h15 : (z0 : ℝ) = (z15 + z3)) :
    ((z0 + ((Nat.cast (1 : ℕ) : ℝ) * z1)) : ℝ) < z2 := by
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
theorem linearBound16704495868129006821 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 : ℝ)
    (h0 : (z1 : ℝ) < z2)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z3 : ℝ) = (0 : ℝ))
    (h3 : (z4 : ℝ) ≤ z5)
    (h4 : (z5 : ℝ) ≤ z6)
    (h5 : (z6 : ℝ) ≤ z7)
    (h6 : (z7 : ℝ) ≤ z8)
    (h7 : (z4 : ℝ) = (10000000000 * (1 : ℝ)))
    (h8 : (z9 : ℝ) = z10)
    (h9 : (z2 : ℝ) = (z11 + z0))
    (h10 : (z10 : ℝ) = (100000 * z8))
    (h11 : (z12 : ℝ) = z13)
    (h12 : (z13 : ℝ) = (-(300 * z8)))
    (h13 : (z9 : ℝ) ≤ z14)
    (h14 : (z15 : ℝ) = (z12 + z16))
    (h15 : (z17 : ℝ) = (z15 + z14))
    (h16 : (z3 : ℝ) ≤ z16)
    (h17 : (z17 : ℝ) < z18)
    (h18 : ((65536 * z18) : ℝ) < (z2 + (1048576 * (1 : ℝ))))
    (h19 : ((2 * z11) : ℝ) < z1) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9611431431304726892 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 : ℝ)
    (h0 : ((65536 * z2) : ℝ) < (z1 + (1048576 * (1 : ℝ))))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z3 : ℝ) ≤ z4)
    (h3 : (z4 : ℝ) ≤ z5)
    (h4 : (z5 : ℝ) ≤ z6)
    (h5 : (z6 : ℝ) ≤ z7)
    (h6 : (z3 : ℝ) = (10000000000 * (1 : ℝ)))
    (h7 : (z8 : ℝ) = z9)
    (h8 : (z9 : ℝ) = (100000 * z7))
    (h9 : (z0 : ℝ) = (z1 + (1 : ℝ)))
    (h10 : (z10 : ℝ) = z11)
    (h11 : (z11 : ℝ) = (-(390 * z7)))
    (h12 : (z8 : ℝ) ≤ z12)
    (h13 : (z2 : ℝ) = (z10 + z12)) :
    (z0 : ℝ) ≤ (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9775563341903682116 (z0 z1 : ℝ)
    (h0 : ((64 * z0) : ℝ) ≤ (-(2253 * (1 : ℝ))))
    (h1 : ((4675 * (1 : ℝ)) : ℝ) < (128 * z1))
    (h2 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h3 : (z1 : ℝ) = z0) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9591296345745344898 (z0 z1 : ℝ)
    (h0 : ((2253 * (1 : ℝ)) : ℝ) ≤ (64 * z1))
    (h1 : (z0 : ℝ) = (-z1)) :
    ((64 * z0) : ℝ) ≤ (-(2253 * (1 : ℝ))) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound11270846211291629721 (z0 z1 z2 : ℝ)
    (h0 : ((2125 * (1 : ℝ)) : ℝ) ≤ (64 * z1))
    (h1 : ((2 * (1 : ℝ)) : ℝ) ≤ z2)
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((2253 * (1 : ℝ)) : ℝ) ≤ (64 * z0) := by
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
theorem linearBound5502529294171731651 (z0 z1 : ℝ)
    (h0 : ((1 : ℝ) : ℝ) ≤ z1)
    (h1 : (z0 : ℝ) = (2 * z1)) :
    ((2 * (1 : ℝ)) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound16958923579973512646 (z0 z1 : ℝ)
    (h0 : ((4675 * (1 : ℝ)) : ℝ) ≤ (128 * z1))
    (h1 : (z1 : ℝ) < z0) :
    ((4675 * (1 : ℝ)) : ℝ) < (128 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2767878712115497983 (z0 z1 z2 : ℝ)
    (h0 : ((2125 * (1 : ℝ)) : ℝ) ≤ (64 * z1))
    (h1 : ((425 * (1 : ℝ)) : ℝ) ≤ (128 * z2))
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((4675 * (1 : ℝ)) : ℝ) ≤ (128 * z0) := by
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
theorem linearBound13035573672986536943 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : (z0 : ℝ) = (10 * z1)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3959046608882615086 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 z26 : ℝ)
    (h0 : (z0 : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = z3)
    (h3 : (z4 : ℝ) = (1 : ℝ))
    (h4 : (z3 : ℝ) = (4 * z1))
    (h5 : (z5 : ℝ) = z6)
    (h6 : (z7 : ℝ) = z4)
    (h7 : (z6 : ℝ) = (-z8))
    (h8 : (z8 : ℝ) = (3 * z2))
    (h9 : (z9 : ℝ) = (-z2))
    (h10 : (z10 : ℝ) = (2 * z7))
    (h11 : (z11 : ℝ) = z12)
    (h12 : (z13 : ℝ) = z14)
    (h13 : (z14 : ℝ) = ((10 * z7) + z15))
    (h14 : (z15 : ℝ) = (10 * z16))
    (h15 : ((594 * z4) : ℝ) ≤ (256 * z16))
    (h16 : (z13 : ℝ) ≤ z1)
    (h17 : (z17 : ℝ) = (z1 + z10))
    (h18 : (z18 : ℝ) = (z17 + z19))
    (h19 : (z12 : ℝ) = (z20 + z9))
    (h20 : (z21 : ℝ) = (z5 + z7))
    (h21 : (z22 : ℝ) = (z11 + z18))
    (h22 : (z23 : ℝ) = (z21 + z20))
    (h23 : (z24 : ℝ) = (z25 + z26))
    (h24 : (z25 : ℝ) = (z0 + z19))
    (h25 : (z26 : ℝ) ≤ z23)
    (h26 : (z22 : ℝ) ≤ (z24 + (2 * z4))) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3767828527730364039 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ z1)
    (h1 : (z0 : ℝ) = (3 * z1)) :
    ((0 : ℝ) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3859198362863058052 (z0 z1 z2 z3 z4 z5 : ℝ)
    (h0 : (z1 : ℝ) < z2)
    (h1 : (z2 : ℝ) = (z0 + z3))
    (h2 : (z1 : ℝ) = (2 * z4))
    (h3 : (z4 : ℝ) = z5)
    (h4 : ((0 : ℝ) : ℝ) < z3)
    (h5 : (z3 : ℝ) < z5) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15730093158123797831 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 : ℝ)
    (h0 : ((594 * z2) : ℝ) ≤ (256 * z3))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z4 : ℝ) = z5)
    (h3 : (z2 : ℝ) = (1 : ℝ))
    (h4 : (z5 : ℝ) = (4 * z6))
    (h5 : (z7 : ℝ) = z2)
    (h6 : (z8 : ℝ) = (-z9))
    (h7 : (z10 : ℝ) = (-z4))
    (h8 : (z11 : ℝ) = (2 * z7))
    (h9 : (z12 : ℝ) = z13)
    (h10 : (z14 : ℝ) = z15)
    (h11 : (z15 : ℝ) = ((10 * z7) + z16))
    (h12 : (z16 : ℝ) = (10 * z3))
    (h13 : (z14 : ℝ) ≤ z6)
    (h14 : (z9 : ℝ) = (z6 + z11))
    (h15 : (z17 : ℝ) = (z18 + z19))
    (h16 : (z20 : ℝ) = (z9 + z19))
    (h17 : (z1 : ℝ) = (z17 + z8))
    (h18 : (z13 : ℝ) = (z18 + z10))
    (h19 : (z0 : ℝ) = (z12 + z20)) :
    (z0 : ℝ) < z1 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound779877930039277095 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : (z0 : ℝ) = (2 * z1)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound4180980388562915934 (z0 z1 z2 z3 z4 z5 z6 : ℝ)
    (h0 : (z1 : ℝ) < z2)
    (h1 : (z2 : ℝ) = (z3 + z4))
    (h2 : (z1 : ℝ) = (2 * z5))
    (h3 : (z3 : ℝ) = (3 * z0))
    (h4 : (z5 : ℝ) = z6)
    (h5 : ((0 : ℝ) : ℝ) < z4)
    (h6 : (z4 : ℝ) < z6) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound395950302795193722 (z0 z1 z2 z3 z4 z5 z6 : ℝ)
    (h0 : (z2 : ℝ) < z3)
    (h1 : (z3 : ℝ) = (z4 + z0))
    (h2 : (z2 : ℝ) = (2 * z5))
    (h3 : (z4 : ℝ) = (3 * z1))
    (h4 : (z5 : ℝ) = z6)
    (h5 : ((0 : ℝ) : ℝ) < z0)
    (h6 : (z0 : ℝ) < z6) :
    (z0 : ℝ) ≤ (4 * z1) := by
  linarith

end

end OAI.Linear.ProbeBounds

end

section

namespace OAI.Linear.GluingCorrection
noncomputable section

set_option maxHeartbeats 3000000 in
theorem linearBound5108418946177304603 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 : ℝ)
    (h0 : (z0 : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (1 : ℝ))
    (h3 : (z3 : ℝ) = (3 * z1))
    (h4 : (z4 : ℝ) = z5)
    (h5 : (z5 : ℝ) = ((10 * z6) + z7))
    (h6 : (z8 : ℝ) = (-z6))
    (h7 : (z6 : ℝ) = z2)
    (h8 : (z7 : ℝ) = (10 * z9))
    (h9 : ((594 * z2) : ℝ) ≤ (256 * z9))
    (h10 : (z4 : ℝ) ≤ z1)
    (h11 : (z10 : ℝ) = (z3 + z8))
    (h12 : (z10 : ℝ) < z11)
    (h13 : (z11 : ℝ) = (z12 + z1))
    (h14 : (z12 : ℝ) ≤ z0) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14804004244595793938 (z0 z1 z2 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : ((0 : ℝ) : ℝ) ≤ z2)
    (h2 : (z2 : ℝ) = (z0 + (-z1))) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound65085994082540919 (z0 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : (z0 : ℝ) = (10000000000 * (1 : ℝ))) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2526176192146890826 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : ((2 * z0) : ℝ) = z1) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound850954296105024931 (z0 z1 : ℝ)
    (h0 : (z0 : ℝ) = (z1 + (-(1 : ℝ))))
    (h1 : ((-(1 : ℝ)) : ℝ) ≤ (0 : ℝ)) :
    (z0 : ℝ) ≤ z1 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9193211819757123052
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((-(1 : ℝ)) : ℝ) ≤ (0 : ℝ) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17624953282958625348 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 : ℝ)
    (h0 : ((594 * z0) : ℝ) ≤ (256 * z1))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (0 : ℝ))
    (h3 : (z0 : ℝ) = (1 : ℝ))
    (h4 : (z3 : ℝ) = (2 * z4))
    (h5 : (z5 : ℝ) = z6)
    (h6 : (z6 : ℝ) = ((10 * z7) + z8))
    (h7 : (z7 : ℝ) = z0)
    (h8 : (z8 : ℝ) = (10 * z1))
    (h9 : (z5 : ℝ) ≤ z4)
    (h10 : (z2 : ℝ) ≤ z9)
    (h11 : (z10 : ℝ) = (z9 + z3))
    (h12 : (z10 : ℝ) ≤ z4) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound10749140368869475713 (z0 z1 z2 z3 z4 : ℝ)
    (h0 : (z2 : ℝ) < z3)
    (h1 : ((2 * z2) : ℝ) = z4)
    (h2 : (z3 : ℝ) = (z0 + z1))
    (h3 : ((4 * z0) : ℝ) < z4) :
    (z0 : ℝ) ≤ z1 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound13337158297543666714 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 : ℝ)
    (h0 : ((594 * z1) : ℝ) ≤ (256 * z3))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z1 : ℝ) = (1 : ℝ))
    (h3 : (z4 : ℝ) = (3 * z5))
    (h4 : (z6 : ℝ) = (2 * z5))
    (h5 : (z7 : ℝ) = z8)
    (h6 : (z8 : ℝ) = ((10 * z9) + z10))
    (h7 : (z9 : ℝ) = z1)
    (h8 : (z10 : ℝ) = (10 * z3))
    (h9 : (z7 : ℝ) ≤ z5)
    (h10 : (z2 : ℝ) = (z4 + z11))
    (h11 : (z0 : ℝ) = (z11 + z6)) :
    ((z0 + (2 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6257371747775231558 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ)
    (h0 : (z0 : ℝ) < z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (1 : ℝ))
    (h3 : (z3 : ℝ) = (3 * z1))
    (h4 : (z4 : ℝ) = z5)
    (h5 : (z5 : ℝ) = ((10 * z6) + z7))
    (h6 : (z8 : ℝ) = (-z6))
    (h7 : (z6 : ℝ) = z2)
    (h8 : (z7 : ℝ) = (10 * z9))
    (h9 : ((594 * z2) : ℝ) ≤ (256 * z9))
    (h10 : (z4 : ℝ) ≤ z1)
    (h11 : (z0 : ℝ) = (z3 + z8)) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9604492826888601905 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 : ℝ)
    (h0 : (z0 : ℝ) ≤ (z1 + (2 * z2)))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z2))
    (h3 : (z3 : ℝ) = (-z4))
    (h4 : (z5 : ℝ) = (3 * z4))
    (h5 : (z6 : ℝ) = (-z5))
    (h6 : (z7 : ℝ) = z8)
    (h7 : (z8 : ℝ) = ((10 * z9) + z10))
    (h8 : (z9 : ℝ) = z2)
    (h9 : (z10 : ℝ) = (10 * z11))
    (h10 : ((594 * z2) : ℝ) ≤ (256 * z11))
    (h11 : (z7 : ℝ) ≤ z4)
    (h12 : (z0 : ℝ) = (z12 + z3))
    (h13 : (z1 : ℝ) = (z12 + z6)) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9145415437100028932 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 : ℝ)
    (h0 : ((65536 * z2) : ℝ) < (z3 + (1048576 * (1 : ℝ))))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z0 : ℝ) < z4)
    (h3 : (z5 : ℝ) = z3)
    (h4 : (z4 : ℝ) = (z6 + z1))
    (h5 : (z7 : ℝ) = (-z2))
    (h6 : (z6 : ℝ) = (z8 + z3))
    (h7 : (z5 : ℝ) ≤ z9)
    (h8 : (z10 : ℝ) = (z9 + z7))
    (h9 : ((65536 * z10) : ℝ) < (z0 + (1048576 * (1 : ℝ))))
    (h10 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z8)
    (h11 : ((4 * z8) : ℝ) < z0) :
    (z0 : ℝ) ≤ (4 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound10774122376559986004 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) ≤ (0 : ℝ))
    (h1 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h2 : ((17595 * (1 : ℝ)) : ℝ) < (256 * z2))
    (h3 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((z0 + (64 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17793059364664089148 (z0 : ℝ)
    (h0 : ((100 * z0) : ℝ) < (70 * (1 : ℝ))) :
    ((10 * z0) : ℝ) < (7 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17171061640992732147 (z0 z1 : ℝ)
    (h0 : ((5865 * (1 : ℝ)) : ℝ) < (256 * z1))
    (h1 : (z0 : ℝ) = (3 * z1)) :
    ((17595 * (1 : ℝ)) : ℝ) < (256 * z0) := by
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
theorem linearBound4956314328578557942 (z0 z1 z2 z3 z4 z5 z6 z7 z8 : ℝ)
    (h0 : ((65536 * z3) : ℝ) < (z4 + (1048576 * (1 : ℝ))))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((100 * z1) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z5 : ℝ) ≤ z4)
    (h4 : (z5 : ℝ) = (10000000000 * (1 : ℝ)))
    (h5 : (z6 : ℝ) = z4)
    (h6 : (z7 : ℝ) = (-z3))
    (h7 : (z0 : ℝ) = (3 * z3))
    (h8 : (z6 : ℝ) ≤ z8)
    (h9 : (z2 : ℝ) = (z8 + z7)) :
    ((z0 + (2 * z1)) : ℝ) < z2 := by
  linarith

end

end OAI.Linear.GluingCorrection

end

section

namespace OAI.Linear.LabelBounds
noncomputable section

set_option maxHeartbeats 3000000 in
theorem linearBound5571389802386196839 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 : ℝ)
    (h0 : (z0 : ℝ) ≤ (z1 + (2 * z2)))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (1 : ℝ))
    (h3 : (z3 : ℝ) = (4 * z4))
    (h4 : (z5 : ℝ) = (2 * z4))
    (h5 : (z6 : ℝ) = z7)
    (h6 : (z7 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z8) + z9))
    (h7 : (z8 : ℝ) = z2)
    (h8 : ((594 * z2) : ℝ) ≤ (256 * z9))
    (h9 : (z6 : ℝ) ≤ z10)
    (h10 : (z10 : ℝ) ≤ z4)
    (h11 : (z0 : ℝ) = (z3 + z11))
    (h12 : (z1 : ℝ) = (z10 + z12))
    (h13 : (z12 : ℝ) = (z5 + z11)) :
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
theorem linearBound15768891731698287766 (z0 z1 z2 z3 z4 z5 z6 z7 : ℝ)
    (h0 : (z0 : ℝ) < z2)
    (h1 : (z2 : ℝ) = (z3 + z1))
    (h2 : (z3 : ℝ) = (z4 + z5))
    (h3 : (z5 : ℝ) = (z6 + z7))
    (h4 : ((4 * z4) : ℝ) < z0)
    (h5 : ((4 * z7) : ℝ) < z0)
    (h6 : ((4 * z6) : ℝ) < z0) :
    (z0 : ℝ) ≤ (4 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6125755792699189452 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 : ℝ)
    (h0 : (z3 : ℝ) ≤ z4)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z5 : ℝ) = (0 : ℝ))
    (h3 : (z1 : ℝ) = (1 : ℝ))
    (h4 : (z6 : ℝ) = (4 * z7))
    (h5 : (z8 : ℝ) = z9)
    (h6 : (z9 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z10) + z11))
    (h7 : (z10 : ℝ) = z1)
    (h8 : ((594 * z1) : ℝ) ≤ (256 * z11))
    (h9 : (z8 : ℝ) ≤ z4)
    (h10 : (z5 : ℝ) ≤ z12)
    (h11 : (z4 : ℝ) ≤ z7)
    (h12 : (z2 : ℝ) = (z6 + z12))
    (h13 : (z0 : ℝ) ≤ (z3 + z4)) :
    ((z0 + (2 * z1)) : ℝ) < z2 := by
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
theorem linearBound10181397311378846963 (z0 : ℝ)
    (h0 : ((10 * (1 : ℝ)) : ℝ) ≤ z0)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((1 : ℝ) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound8051449789571017953 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : (z3 : ℝ) = (0 : ℝ))
    (h2 : (z1 : ℝ) = (1 : ℝ))
    (h3 : (z4 : ℝ) = (4 * z5))
    (h4 : (z6 : ℝ) = z7)
    (h5 : (z7 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z8) + z9))
    (h6 : (z8 : ℝ) = z1)
    (h7 : ((594 * z1) : ℝ) ≤ (256 * z9))
    (h8 : (z6 : ℝ) ≤ z0)
    (h9 : (z3 : ℝ) ≤ z10)
    (h10 : (z0 : ℝ) ≤ z5)
    (h11 : (z2 : ℝ) = (z4 + z10)) :
    ((z0 + (2 * z1)) : ℝ) < z2 := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6418037919819552968 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : (z1 : ℝ) = (1 : ℝ))
    (h2 : (z3 : ℝ) = (4 * z4))
    (h3 : (z5 : ℝ) = z6)
    (h4 : (z6 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z7) + z8))
    (h5 : (z7 : ℝ) = z1)
    (h6 : ((594 * z1) : ℝ) ≤ (256 * z8))
    (h7 : (z5 : ℝ) ≤ z9)
    (h8 : (z9 : ℝ) ≤ z4)
    (h9 : (z2 : ℝ) = (z3 + z0)) :
    ((z0 + (2 * z1)) : ℝ) < z2 := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5961267175516371753 (z0 z1 z2 z3 z4 z5 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ z0)
    (h1 : (z1 : ℝ) = (z2 + z3))
    (h2 : (z3 : ℝ) = (z4 + z0))
    (h3 : (z4 : ℝ) = (z5 + z5))
    (h4 : ((8 * z5) : ℝ) < z1)
    (h5 : (z0 : ℝ) < (2 * z5))
    (h6 : ((4 * z2) : ℝ) < z1) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1909200192836742504 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : (z1 : ℝ) = (1 : ℝ))
    (h2 : (z3 : ℝ) = (10 * z4))
    (h3 : (z5 : ℝ) = z6)
    (h4 : (z6 : ℝ) = (3 * z4))
    (h5 : (z7 : ℝ) = (4 * z4))
    (h6 : (z8 : ℝ) = z9)
    (h7 : (z9 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z10) + z11))
    (h8 : (z10 : ℝ) = z1)
    (h9 : ((594 * z1) : ℝ) ≤ (256 * z11))
    (h10 : (z8 : ℝ) ≤ z12)
    (h11 : (z12 : ℝ) ≤ z4)
    (h12 : (z13 : ℝ) = (z5 + z2))
    (h13 : (z14 : ℝ) < z13)
    (h14 : (z14 : ℝ) = (z3 + z15))
    (h15 : (z16 : ℝ) = (z7 + z15))
    (h16 : (z17 : ℝ) ≤ z12)
    (h17 : (z0 : ℝ) = (z17 + z16)) :
    ((z0 + (3 * z1)) : ℝ) < z2 := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound13684383841311529297 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 : ℝ)
    (h0 : (z3 : ℝ) ≤ z4)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z5 : ℝ) = (0 : ℝ))
    (h3 : (z2 : ℝ) = (1 : ℝ))
    (h4 : (z6 : ℝ) = (4 * z4))
    (h5 : (z7 : ℝ) = z8)
    (h6 : (z8 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z9) + z10))
    (h7 : (z9 : ℝ) = z2)
    (h8 : ((594 * z2) : ℝ) ≤ (256 * z10))
    (h9 : (z7 : ℝ) ≤ z3)
    (h10 : (z5 : ℝ) ≤ z11)
    (h11 : (z12 : ℝ) = (z6 + z11))
    (h12 : (z1 : ℝ) = (z0 + z12)) :
    (z0 : ℝ) < (z1 + ((Nat.cast (1 : ℕ) : ℝ) * z2)) := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound4155394894092428611 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : (z3 : ℝ) = (0 : ℝ))
    (h2 : (z1 : ℝ) = (1 : ℝ))
    (h3 : (z4 : ℝ) = (10 * z5))
    (h4 : (z6 : ℝ) = z7)
    (h5 : (z7 : ℝ) = (3 * z5))
    (h6 : (z8 : ℝ) = z9)
    (h7 : (z9 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z10) + z11))
    (h8 : (z10 : ℝ) = z1)
    (h9 : ((594 * z1) : ℝ) ≤ (256 * z11))
    (h10 : (z8 : ℝ) ≤ z12)
    (h11 : (z3 : ℝ) ≤ z13)
    (h12 : (z12 : ℝ) ≤ z5)
    (h13 : (z14 : ℝ) = (z6 + z15))
    (h14 : (z16 : ℝ) < z14)
    (h15 : (z16 : ℝ) = (z4 + z13))
    (h16 : (z15 : ℝ) = (z0 + z2))
    (h17 : (z0 : ℝ) ≤ z12) :
    ((z0 + (2 * z1)) : ℝ) < z2 := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1043412469416387731 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 : ℝ)
    (h0 : (z0 : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (1 : ℝ))
    (h3 : (z3 : ℝ) = (19 * z4))
    (h4 : (z5 : ℝ) = z6)
    (h5 : (z7 : ℝ) = (4 * z4))
    (h6 : (z8 : ℝ) = z9)
    (h7 : (z10 : ℝ) = z11)
    (h8 : (z11 : ℝ) = (3 * z4))
    (h9 : (z12 : ℝ) = z2)
    (h10 : (z13 : ℝ) = z14)
    (h11 : (z14 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z12) + z15))
    (h12 : ((594 * z2) : ℝ) ≤ (256 * z15))
    (h13 : (z13 : ℝ) ≤ z1)
    (h14 : (z1 : ℝ) ≤ z4)
    (h15 : (z16 : ℝ) = (z3 + z17))
    (h16 : (z16 : ℝ) < z18)
    (h17 : (z18 : ℝ) = (z5 + z19))
    (h18 : (z19 : ℝ) = (z7 + z17))
    (h19 : (z6 : ℝ) = (z8 + z10))
    (h20 : (z9 : ℝ) = (z0 + z12)) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6527868649870186531 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : (z1 : ℝ) = (2 * z0)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17717025589250162838 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 : ℝ)
    (h0 : ((594 * z0) : ℝ) ≤ (256 * z1))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z0 : ℝ) = (1 : ℝ))
    (h3 : (z2 : ℝ) = (19 * z3))
    (h4 : (z4 : ℝ) = (12 * z3))
    (h5 : (z5 : ℝ) = z6)
    (h6 : (z7 : ℝ) = (3 * z3))
    (h7 : (z8 : ℝ) = z9)
    (h8 : (z10 : ℝ) = z11)
    (h9 : (z12 : ℝ) = z0)
    (h10 : (z13 : ℝ) = z14)
    (h11 : (z14 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z12) + z1))
    (h12 : (z13 : ℝ) ≤ z15)
    (h13 : (z15 : ℝ) ≤ z3)
    (h14 : (z16 : ℝ) = (z2 + z17))
    (h15 : (z11 : ℝ) = (z18 + z7))
    (h16 : (z19 : ℝ) = (z4 + z17))
    (h17 : (z9 : ℝ) = (z20 + z10))
    (h18 : (z21 : ℝ) = (z19 + z8))
    (h19 : (z20 : ℝ) ≤ (z3 + ((Nat.cast (1 : ℕ) : ℝ) * z0)))
    (h20 : (z22 : ℝ) ≤ z15)
    (h21 : (z16 : ℝ) ≤ (z21 + ((Nat.cast (1 : ℕ) : ℝ) * z0)))
    (h22 : (z6 : ℝ) = (z22 + z12))
    (h23 : (z18 : ℝ) ≤ (z5 + ((Nat.cast (1 : ℕ) : ℝ) * z0))) :
    False := by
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
theorem linearBound8267735166824496105 (z0 z1 z2 : ℝ)
    (h0 : (z1 : ℝ) ≤ (1 : ℝ))
    (h1 : ((2 * (1 : ℝ)) : ℝ) < z2)
    (h2 : (z2 : ℝ) = (z1 + z0)) :
    ((1 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14733156328498221392 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 : ℝ)
    (h0 : ((594 * z1) : ℝ) ≤ (256 * z3))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z0 : ℝ) = (0 : ℝ))
    (h3 : (z1 : ℝ) = (1 : ℝ))
    (h4 : (z4 : ℝ) = (19 * z5))
    (h5 : (z6 : ℝ) = (12 * z5))
    (h6 : (z7 : ℝ) = (3 * z5))
    (h7 : (z8 : ℝ) = z9)
    (h8 : (z10 : ℝ) = z11)
    (h9 : (z12 : ℝ) = z1)
    (h10 : (z13 : ℝ) = z14)
    (h11 : (z14 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z12) + z3))
    (h12 : (z13 : ℝ) ≤ z15)
    (h13 : (z15 : ℝ) ≤ z5)
    (h14 : (z16 : ℝ) = (z4 + z17))
    (h15 : (z11 : ℝ) = (z2 + z7))
    (h16 : (z18 : ℝ) = (z6 + z17))
    (h17 : (z9 : ℝ) = (z19 + z10))
    (h18 : (z20 : ℝ) = (z18 + z8))
    (h19 : (z19 : ℝ) ≤ (z5 + ((Nat.cast (1 : ℕ) : ℝ) * z1)))
    (h20 : (z16 : ℝ) ≤ (z20 + ((Nat.cast (1 : ℕ) : ℝ) * z1))) :
    ((z0 + ((Nat.cast (1 : ℕ) : ℝ) * z1)) : ℝ) < z2 := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9769168965509856064 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) = (z2 + z1))
    (h1 : (z2 : ℝ) ≤ z1) :
    (z0 : ℝ) ≤ (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound13186180582475220463 (z0 z1 : ℝ)
    (h0 : (z0 : ℝ) ≤ (1 : ℝ))
    (h1 : ((2 * (1 : ℝ)) : ℝ) ≤ z1)
    (h2 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    (z0 : ℝ) ≤ z1 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5502529294171731651 (z0 z1 : ℝ)
    (h0 : ((1 : ℝ) : ℝ) ≤ z1)
    (h1 : (z0 : ℝ) = (2 * z1)) :
    ((2 * (1 : ℝ)) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound13573463515162036690 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 : ℝ)
    (h0 : (z0 : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z0 : ℝ) = (0 : ℝ))
    (h3 : (z2 : ℝ) = (1 : ℝ))
    (h4 : (z3 : ℝ) = (4 * z4))
    (h5 : (z5 : ℝ) = (12 * z4))
    (h6 : (z6 : ℝ) = (3 * z4))
    (h7 : (z7 : ℝ) = z8)
    (h8 : (z9 : ℝ) = z10)
    (h9 : (z11 : ℝ) = z2)
    (h10 : (z12 : ℝ) = z13)
    (h11 : (z13 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z11) + z14))
    (h12 : ((594 * z2) : ℝ) ≤ (256 * z14))
    (h13 : (z12 : ℝ) ≤ z15)
    (h14 : (z15 : ℝ) ≤ z4)
    (h15 : (z10 : ℝ) = (z1 + z6))
    (h16 : (z16 : ℝ) = (z17 + z18))
    (h17 : (z18 : ℝ) = (z3 + z19))
    (h18 : (z20 : ℝ) = (z5 + z19))
    (h19 : (z8 : ℝ) = (z17 + z9))
    (h20 : (z21 : ℝ) = (z20 + z7))
    (h21 : (z21 : ℝ) ≤ z16) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6355501553139060244 (z0 z1 z2 z3 z4 : ℝ)
    (h0 : (z2 : ℝ) < z3)
    (h1 : (z3 : ℝ) = (z1 + z4))
    (h2 : (z4 : ℝ) = z0)
    (h3 : ((2 * z0) : ℝ) < z2) :
    (z0 : ℝ) ≤ z1 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15920837179474775269 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 : ℝ)
    (h0 : ((594 * z0) : ℝ) ≤ (256 * z1))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z0 : ℝ) = (1 : ℝ))
    (h3 : (z2 : ℝ) = (19 * z3))
    (h4 : (z4 : ℝ) = (12 * z3))
    (h5 : (z5 : ℝ) = z6)
    (h6 : (z6 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z7) + z1))
    (h7 : (z7 : ℝ) = z0)
    (h8 : (z5 : ℝ) ≤ z8)
    (h9 : (z8 : ℝ) ≤ z3)
    (h10 : (z9 : ℝ) = (z2 + z10))
    (h11 : (z11 : ℝ) = (z4 + z10))
    (h12 : (z9 : ℝ) ≤ (z11 + (2 * z0))) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound4958364713670790639 (z0 z1 z2 z3 z4 z5 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : (z0 : ℝ) < z2)
    (h2 : (z2 : ℝ) = (z3 + z4))
    (h3 : (z4 : ℝ) = (z1 + z5))
    (h4 : ((9223372036854775808 * (1 : ℝ)) : ℝ) < z0)
    (h5 : ((4 * z3) : ℝ) < z0)
    (h6 : ((4 * z5) : ℝ) < z0) :
    (z0 : ℝ) ≤ (4 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9972344816309438087 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) ≤ (0 : ℝ))
    (h1 : (z1 : ℝ) ≤ (1 : ℝ))
    (h2 : ((8075 * (1 : ℝ)) : ℝ) ≤ (128 * z2))
    (h3 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((z0 + (63 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound12987452875953473584 (z0 z1 z2 : ℝ)
    (h0 : ((8075 * (1 : ℝ)) : ℝ) ≤ (128 * z1))
    (h1 : ((0 : ℝ) : ℝ) ≤ z2)
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((8075 * (1 : ℝ)) : ℝ) ≤ (128 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound7301303799417558772 (z0 z1 : ℝ)
    (h0 : ((425 * (1 : ℝ)) : ℝ) ≤ (128 * z1))
    (h1 : (z0 : ℝ) = (19 * z1)) :
    ((8075 * (1 : ℝ)) : ℝ) ≤ (128 * z0) := by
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
theorem linearBound9098917871627511052 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 : ℝ)
    (h0 : (z3 : ℝ) ≤ z4)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z3 : ℝ) = (0 : ℝ))
    (h3 : (z1 : ℝ) = (1 : ℝ))
    (h4 : (z5 : ℝ) = (19 * z6))
    (h5 : (z7 : ℝ) = z8)
    (h6 : (z8 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z9) + z10))
    (h7 : (z9 : ℝ) = z1)
    (h8 : ((594 * z1) : ℝ) ≤ (256 * z10))
    (h9 : (z7 : ℝ) ≤ z11)
    (h10 : (z11 : ℝ) ≤ z6)
    (h11 : (z2 : ℝ) = (z5 + z4))
    (h12 : (z0 : ℝ) ≤ z11) :
    ((z0 + (2 * z1)) : ℝ) < z2 := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound13888927375489155968 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 : ℝ)
    (h0 : ((594 * z1) : ℝ) ≤ (256 * z3))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z1 : ℝ) = (1 : ℝ))
    (h3 : (z4 : ℝ) = (19 * z5))
    (h4 : (z6 : ℝ) = (10 * z5))
    (h5 : (z7 : ℝ) = z8)
    (h6 : (z8 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z9) + z3))
    (h7 : (z9 : ℝ) = z1)
    (h8 : (z7 : ℝ) ≤ z10)
    (h9 : (z10 : ℝ) ≤ z5)
    (h10 : (z2 : ℝ) = (z4 + z11))
    (h11 : (z0 : ℝ) = (z6 + z11)) :
    ((z0 + (2 * z1)) : ℝ) < z2 := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3652262340276618215 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 : ℝ)
    (h0 : ((594 * z0) : ℝ) ≤ (256 * z1))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z0 : ℝ) = (1 : ℝ))
    (h3 : (z2 : ℝ) = (20 * z3))
    (h4 : (z4 : ℝ) = (19 * z3))
    (h5 : (z5 : ℝ) = z6)
    (h6 : (z6 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z7) + z1))
    (h7 : (z7 : ℝ) = z0)
    (h8 : (z5 : ℝ) ≤ z8)
    (h9 : (z8 : ℝ) ≤ z3)
    (h10 : (z9 : ℝ) = (z4 + z10))
    (h11 : (z11 : ℝ) = (z2 + z10))
    (h12 : (z11 : ℝ) ≤ (z9 + (2 * z0))) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3039347428234651611 (z0 z1 z2 z3 : ℝ)
    (h0 : (z0 : ℝ) < z2)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (z3 + z1))
    (h3 : (z3 : ℝ) = (z1 + z1))
    (h4 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z0) :
    (z0 : ℝ) ≤ (4 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3449552258442493719 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) ≤ (0 : ℝ))
    (h1 : (z1 : ℝ) ≤ (1 : ℝ))
    (h2 : ((2125 * (1 : ℝ)) : ℝ) ≤ (32 * z2))
    (h3 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((z0 + (64 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1726630226505995344 (z0 z1 z2 : ℝ)
    (h0 : ((2125 * (1 : ℝ)) : ℝ) ≤ (32 * z1))
    (h1 : ((0 : ℝ) : ℝ) ≤ z2)
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((2125 * (1 : ℝ)) : ℝ) ≤ (32 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound13900556074766417458 (z0 z1 : ℝ)
    (h0 : ((425 * (1 : ℝ)) : ℝ) ≤ (128 * z1))
    (h1 : (z0 : ℝ) = (20 * z1)) :
    ((2125 * (1 : ℝ)) : ℝ) ≤ (32 * z0) := by
  linarith

end

end OAI.Linear.LabelBounds

end
