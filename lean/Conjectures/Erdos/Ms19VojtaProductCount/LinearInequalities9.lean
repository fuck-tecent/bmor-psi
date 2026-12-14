import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith

/-
Linear consequences for the logarithmic estimates. The hypotheses are
kept as separate real inequalities and verified by rational arithmetic.
-/

section

namespace OAI.Linear.TransportParameters
noncomputable section

set_option maxHeartbeats 3000000 in
theorem linearBound3488971436372662725 (z0 z1 z2 z3 z4 z5 : ℝ)
    (h0 : (z0 : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z0 : ℝ) = z2)
    (h3 : (z1 : ℝ) = (280 * z3))
    (h4 : (z4 : ℝ) = z5)
    (h5 : ((65536 * z4) : ℝ) < (z2 + (1048576 * (1 : ℝ))))
    (h6 : ((65536 * z3) : ℝ) < (z5 + (1048576 * (1 : ℝ))))
    (h7 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z2) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15777946716004401379 (z0 z1 z2 z3 z4 : ℝ)
    (h0 : (z2 : ℝ) = z0)
    (h1 : (z3 : ℝ) = z1)
    (h2 : (z2 : ℝ) ≤ z4)
    (h3 : (z4 : ℝ) < z3) :
    (z0 : ℝ) ≤ z1 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound65085994082540919 (z0 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : (z0 : ℝ) = (10000000000 * (1 : ℝ))) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17619565904403732664 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) ≤ (0 : ℝ))
    (h1 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h2 : ((10000000000 * (1 : ℝ)) : ℝ) ≤ z2)
    (h3 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((z0 + (64 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17793059364664089148 (z0 : ℝ)
    (h0 : ((100 * z0) : ℝ) < (70 * (1 : ℝ))) :
    ((10 * z0) : ℝ) < (7 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound12439268868052015758 (z0 z1 z2 z3 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ z0)
    (h1 : (z1 : ℝ) = z0)
    (h2 : (z2 : ℝ) < z3)
    (h3 : (z2 : ℝ) = (z3 + z1)) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound12761973653450657496 (z0 z1 z2 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : ((0 : ℝ) : ℝ) ≤ z2)
    (h2 : (z0 : ℝ) = ((10 * z1) + z2)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound13035573672986536943 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : (z0 : ℝ) = (10 * z1)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1654644151487068079 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : ((594 * z1) : ℝ) ≤ (256 * z0)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound16689100637613072615 (z0 z1 z2 z3 z4 : ℝ)
    (h0 : ((65536 * z0) : ℝ) < (z1 + (1048576 * (1 : ℝ))))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z1 : ℝ) ≤ z2)
    (h3 : (z2 : ℝ) ≤ z3)
    (h4 : (z3 : ℝ) < z4)
    (h5 : (z0 : ℝ) = z4)
    (h6 : ((32 * (1 : ℝ)) : ℝ) < z1) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound549476243761617377 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) ≤ (0 : ℝ))
    (h1 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h2 : ((4 * (1 : ℝ)) : ℝ) < z2)
    (h3 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((z0 + (5 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound10128396919649612426 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) ≤ (0 : ℝ))
    (h1 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h2 : ((2 * (1 : ℝ)) : ℝ) < z2)
    (h3 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((z0 + (2 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound300091770770009688 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) ≤ (0 : ℝ))
    (h1 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h2 : ((1 : ℝ) : ℝ) < z2)
    (h3 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((z0 + ((Nat.cast (1 : ℕ) : ℝ) * z1)) : ℝ) < z2 := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound4491885425278938632 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 : ℝ)
    (h0 : ((65536 * z0) : ℝ) < (z1 + (1048576 * (1 : ℝ))))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((100 * z2) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z3 : ℝ) ≤ z4)
    (h4 : (z5 : ℝ) ≤ z1)
    (h5 : (z6 : ℝ) = z7)
    (h6 : (z8 : ℝ) = z4)
    (h7 : (z9 : ℝ) = (280 * z10))
    (h8 : (z11 : ℝ) = z1)
    (h9 : (z12 : ℝ) = (200 * z10))
    (h10 : ((65536 * z6) : ℝ) < (z3 + (1048576 * (1 : ℝ))))
    (h11 : ((65536 * z8) : ℝ) < (z5 + (1048576 * (1 : ℝ))))
    (h12 : ((65536 * z9) : ℝ) < (z7 + (1048576 * (1 : ℝ))))
    (h13 : (z13 : ℝ) = (z0 + z12))
    (h14 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z7)
    (h15 : (z11 : ℝ) ≤ (z13 + (14 * z2))) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6547223000812224884 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) ≤ (0 : ℝ))
    (h1 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h2 : ((205275 * (1 : ℝ)) : ℝ) < (32 * z2))
    (h3 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((z0 + (64 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2546334281777047846 (z0 z1 : ℝ)
    (h0 : ((5865 * (1 : ℝ)) : ℝ) < (256 * z1))
    (h1 : (z0 : ℝ) = (280 * z1)) :
    ((205275 * (1 : ℝ)) : ℝ) < (32 * z0) := by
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
theorem linearBound2858334299497528160 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : (z2 : ℝ) ≤ z3)
    (h2 : (z4 : ℝ) ≤ z5)
    (h3 : (z6 : ℝ) = z7)
    (h4 : (z8 : ℝ) = z3)
    (h5 : (z9 : ℝ) = z0)
    (h6 : (z10 : ℝ) = z11)
    (h7 : (z12 : ℝ) = z5)
    (h8 : (z11 : ℝ) = (10000 * z1))
    (h9 : (z9 : ℝ) ≤ z13)
    (h10 : ((65536 * z6) : ℝ) < (z2 + (1048576 * (1 : ℝ))))
    (h11 : ((65536 * z8) : ℝ) < (z4 + (1048576 * (1 : ℝ))))
    (h12 : ((65536 * z12) : ℝ) < (z0 + (1048576 * (1 : ℝ))))
    (h13 : (z13 : ℝ) < z10)
    (h14 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z7) :
    (z0 : ℝ) ≤ (16384 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound16878319111382121403 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 : ℝ)
    (h0 : (z0 : ℝ) < z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z2))
    (h3 : (z3 : ℝ) = z4)
    (h4 : (z1 : ℝ) = (300 * z5))
    (h5 : (z6 : ℝ) = (280 * z5))
    (h6 : (z7 : ℝ) = z8)
    (h7 : (z8 : ℝ) = ((10 * z9) + z10))
    (h8 : (z9 : ℝ) = z2)
    (h9 : (z10 : ℝ) = (10 * z11))
    (h10 : ((594 * z2) : ℝ) ≤ (256 * z11))
    (h11 : (z7 : ℝ) ≤ z5)
    (h12 : (z3 : ℝ) ≤ z12)
    (h13 : ((65536 * z6) : ℝ) < (z4 + (1048576 * (1 : ℝ))))
    (h14 : (z12 : ℝ) ≤ z0) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17835011813127025235 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 z26 z27 z28 z29 z30 z31 z32 z33 z34 : ℝ)
    (h0 : (z0 : ℝ) = (0 : ℝ))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z1 : ℝ) = (0 : ℝ))
    (h3 : ((69 * (1 : ℝ)) : ℝ) < (100 * z2))
    (h4 : (z3 : ℝ) ≤ z4)
    (h5 : (z5 : ℝ) ≤ z0)
    (h6 : (z6 : ℝ) = (300 * z7))
    (h7 : (z8 : ℝ) = z9)
    (h8 : (z10 : ℝ) = z11)
    (h9 : (z12 : ℝ) = z1)
    (h10 : (z13 : ℝ) < (z5 + (1 : ℝ)))
    (h11 : (z9 : ℝ) = (10000 * z4))
    (h12 : (z14 : ℝ) = (2 * z15))
    (h13 : (z16 : ℝ) = z17)
    (h14 : (z18 : ℝ) = (-z19))
    (h15 : (z17 : ℝ) = (-(10 * z4)))
    (h16 : (z19 : ℝ) = (3 * z7))
    (h17 : (z20 : ℝ) = z21)
    (h18 : (z22 : ℝ) = z23)
    (h19 : (z23 : ℝ) = ((6 * z24) + z25))
    (h20 : (z24 : ℝ) = z2)
    (h21 : (z25 : ℝ) = (6 * z26))
    (h22 : ((594 * z2) : ℝ) ≤ (256 * z26))
    (h23 : (z22 : ℝ) ≤ z27)
    (h24 : (z8 : ℝ) ≤ z15)
    (h25 : (z10 : ℝ) ≤ z28)
    (h26 : (z12 : ℝ) ≤ z29)
    (h27 : ((65536 * z6) : ℝ) < (z3 + (1048576 * (1 : ℝ))))
    (h28 : ((65536 * z14) : ℝ) < (z11 + (1048576 * (1 : ℝ))))
    (h29 : ((65536 * z30) : ℝ) < (z31 + (1048576 * (1 : ℝ))))
    (h30 : (z27 : ℝ) ≤ z7)
    (h31 : (z31 : ℝ) = z13)
    (h32 : (z30 : ℝ) = z32)
    (h33 : (z33 : ℝ) = (z28 + z29))
    (h34 : (z21 : ℝ) = (z33 + z18))
    (h35 : (z20 : ℝ) ≤ z34)
    (h36 : (z32 : ℝ) = (z16 + z34)) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1641831491450980595 (z0 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : (z0 : ℝ) = (1000000 * (1 : ℝ))) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2763928540445379659 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 z26 z27 z28 : ℝ)
    (h0 : (z0 : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z2))
    (h3 : (z3 : ℝ) ≤ z1)
    (h4 : (z4 : ℝ) = (300 * z5))
    (h5 : (z6 : ℝ) = z7)
    (h6 : (z7 : ℝ) = (-(9 * z1)))
    (h7 : (z8 : ℝ) = z9)
    (h8 : (z10 : ℝ) = z11)
    (h9 : (z12 : ℝ) = z2)
    (h10 : (z9 : ℝ) = (-(10 * z1)))
    (h11 : (z11 : ℝ) = (-z13))
    (h12 : (z13 : ℝ) = (3 * z5))
    (h13 : (z14 : ℝ) = z15)
    (h14 : (z15 : ℝ) = ((6 * z12) + z16))
    (h15 : (z16 : ℝ) = (6 * z17))
    (h16 : ((594 * z2) : ℝ) ≤ (256 * z17))
    (h17 : (z14 : ℝ) ≤ z18)
    (h18 : ((65536 * z4) : ℝ) < (z3 + (1048576 * (1 : ℝ))))
    (h19 : ((65536 * z19) : ℝ) < (z0 + (1048576 * (1 : ℝ))))
    (h20 : (z18 : ℝ) ≤ z5)
    (h21 : (z20 : ℝ) = z21)
    (h22 : (z22 : ℝ) ≤ z20)
    (h23 : (z21 : ℝ) = (z8 + z23))
    (h24 : (z24 : ℝ) = (z10 + z12))
    (h25 : (z23 : ℝ) ≤ z25)
    (h26 : (z25 : ℝ) = (z26 + z27))
    (h27 : (z26 : ℝ) = (z24 + z19))
    (h28 : (z28 : ℝ) < z22)
    (h29 : (z28 : ℝ) = (z6 + z27)) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound779877930039277095 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : (z0 : ℝ) = (2 * z1)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17828325431226114681 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 : ℝ)
    (h0 : ((65536 * z0) : ℝ) < (z1 + (1048576 * (1 : ℝ))))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((100 * z2) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z3 : ℝ) ≤ z1)
    (h4 : (z3 : ℝ) = (10000000000 * (1 : ℝ)))
    (h5 : (z4 : ℝ) = (-z5))
    (h6 : (z6 : ℝ) = z7)
    (h7 : (z8 : ℝ) = z9)
    (h8 : (z10 : ℝ) = (-z11))
    (h9 : (z7 : ℝ) = (-z0))
    (h10 : (z12 : ℝ) = (3 * z13))
    (h11 : (z9 : ℝ) = (-z1))
    (h12 : (z11 : ℝ) = (3 * z0))
    (h13 : (z13 : ℝ) = z2)
    (h14 : (z14 : ℝ) = z15)
    (h15 : (z16 : ℝ) = (z8 + z17))
    (h16 : (z5 : ℝ) = (z18 + z12))
    (h17 : (z15 : ℝ) = (z18 + z10))
    (h18 : (z19 : ℝ) = (z16 + z20))
    (h19 : (z21 : ℝ) ≤ z22)
    (h20 : (z21 : ℝ) = (z14 + z20))
    (h21 : (z23 : ℝ) = (z22 + z17))
    (h22 : (z24 : ℝ) = (z6 + z23))
    (h23 : (z25 : ℝ) < z19)
    (h24 : (z25 : ℝ) = (z24 + z4)) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3181840651663249192 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ z1)
    (h1 : (z0 : ℝ) = (8 * z1)) :
    ((0 : ℝ) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14646021509387274456 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : (z0 : ℝ) = (8 * z1)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound10938160792619898185 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ)
    (h0 : ((594 * z0) : ℝ) ≤ (256 * z1))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z0))
    (h3 : (z2 : ℝ) = (300 * z3))
    (h4 : (z4 : ℝ) = z5)
    (h5 : (z5 : ℝ) = ((6 * z6) + z7))
    (h6 : (z6 : ℝ) = z0)
    (h7 : (z7 : ℝ) = (6 * z1))
    (h8 : (z4 : ℝ) ≤ z8)
    (h9 : (z8 : ℝ) ≤ z3)
    (h10 : (z2 : ℝ) ≤ z9)
    (h11 : ((z9 + (7 * z0)) : ℝ) ≤ z3) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1665305970923867876 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 : ℝ)
    (h0 : (z2 : ℝ) < z3)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z4 : ℝ) ≤ z0)
    (h3 : (z5 : ℝ) = z6)
    (h4 : (z7 : ℝ) = z8)
    (h5 : (z6 : ℝ) = (-z1))
    (h6 : (z8 : ℝ) = (-(220 * z0)))
    (h7 : (z9 : ℝ) = (z5 + z10))
    (h8 : (z11 : ℝ) = (z7 + z10))
    (h9 : (z3 : ℝ) = (z11 + z12))
    (h10 : (z13 : ℝ) ≤ z2)
    (h11 : (z13 : ℝ) = (z9 + z12))
    (h12 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z4) :
    ((128 * z0) : ℝ) ≤ z1 := by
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
theorem linearBound17579110205602800253 (z0 z1 : ℝ)
    (h0 : ((20493 * (1 : ℝ)) : ℝ) < (12800 * z1))
    (h1 : (z0 : ℝ) = (6 * z1)) :
    ((61479 * (1 : ℝ)) : ℝ) < (6400 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14752818542386630771 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 z26 z27 z28 z29 z30 z31 z32 z33 z34 : ℝ)
    (h0 : (z0 : ℝ) < z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z2))
    (h3 : (z3 : ℝ) ≤ z4)
    (h4 : (z5 : ℝ) = (300 * z6))
    (h5 : (z7 : ℝ) = (-z8))
    (h6 : (z9 : ℝ) = z10)
    (h7 : (z11 : ℝ) = z12)
    (h8 : (z13 : ℝ) = (-z14))
    (h9 : (z10 : ℝ) = (-z6))
    (h10 : (z15 : ℝ) = z16)
    (h11 : (z17 : ℝ) = (3 * z18))
    (h12 : (z12 : ℝ) = (-(220 * z4)))
    (h13 : (z14 : ℝ) = (3 * z6))
    (h14 : (z16 : ℝ) = (-(210 * z4)))
    (h15 : (z18 : ℝ) = z2)
    (h16 : (z19 : ℝ) = z20)
    (h17 : (z21 : ℝ) = z22)
    (h18 : (z22 : ℝ) = ((6 * z18) + z23))
    (h19 : (z23 : ℝ) = (6 * z24))
    (h20 : ((594 * z2) : ℝ) ≤ (256 * z24))
    (h21 : (z21 : ℝ) ≤ z25)
    (h22 : ((65536 * z5) : ℝ) < (z3 + (1048576 * (1 : ℝ))))
    (h23 : (z25 : ℝ) ≤ z6)
    (h24 : (z8 : ℝ) = (z26 + z17))
    (h25 : (z27 : ℝ) = (z11 + z28))
    (h26 : (z20 : ℝ) = (z26 + z13))
    (h27 : (z1 : ℝ) = (z27 + z29))
    (h28 : (z30 : ℝ) ≤ z31)
    (h29 : (z30 : ℝ) = (z19 + z29))
    (h30 : (z32 : ℝ) = (z31 + z28))
    (h31 : (z33 : ℝ) = (z15 + z32))
    (h32 : (z34 : ℝ) = (z9 + z33))
    (h33 : (z0 : ℝ) = (z34 + z7)) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9827412550428048911 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 : ℝ)
    (h0 : (z0 : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((100 * z2) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z3 : ℝ) ≤ z4)
    (h4 : (z5 : ℝ) = (300 * z6))
    (h5 : (z7 : ℝ) = z8)
    (h6 : (z8 : ℝ) = (10000 * z4))
    (h7 : (z9 : ℝ) = (2 * z1))
    (h8 : (z10 : ℝ) = (3 * z11))
    (h9 : (z12 : ℝ) = (2 * z13))
    (h10 : (z13 : ℝ) = z2)
    (h11 : (z7 : ℝ) ≤ z1)
    (h12 : ((65536 * z5) : ℝ) < (z3 + (1048576 * (1 : ℝ))))
    (h13 : (z11 : ℝ) ≤ z6)
    (h14 : (z14 : ℝ) ≤ z15)
    (h15 : (z16 : ℝ) = (z10 + z12))
    (h16 : (z15 : ℝ) = (z16 + z0))
    (h17 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z3)
    (h18 : (z9 : ℝ) ≤ z14) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9732538336766292052 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ z1)
    (h1 : (z0 : ℝ) = (4 * z1)) :
    ((0 : ℝ) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound8844791177472900582 (z0 z1 z2 z3 : ℝ)
    (h0 : (z2 : ℝ) = z0)
    (h1 : (z2 : ℝ) ≤ z3)
    (h2 : (z3 : ℝ) < z1) :
    (z0 : ℝ) ≤ z1 := by
  linarith

end

end OAI.Linear.TransportParameters

end

section

namespace OAI.Linear.TargetLabel
noncomputable section

set_option maxHeartbeats 3000000 in
theorem linearBound15100691977245833960 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 : ℝ)
    (h0 : ((594 * z0) : ℝ) ≤ (256 * z1))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z0 : ℝ) = (1 : ℝ))
    (h3 : (z2 : ℝ) = (12 * z3))
    (h4 : (z4 : ℝ) = (10 * z3))
    (h5 : (z5 : ℝ) = z6)
    (h6 : (z6 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z7) + z1))
    (h7 : (z7 : ℝ) = z0)
    (h8 : (z5 : ℝ) ≤ z8)
    (h9 : (z8 : ℝ) ≤ z3)
    (h10 : (z9 : ℝ) = (z2 + z10))
    (h11 : (z11 : ℝ) = (z4 + z10))
    (h12 : (z9 : ℝ) ≤ (z11 + (3 * z0))) :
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
theorem linearBound10058529371977799 (z0 z1 z2 z3 z4 z5 z6 : ℝ)
    (h0 : (z0 : ℝ) < z2)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (z3 + (1 : ℝ)))
    (h3 : (z3 : ℝ) = (z4 + (1 : ℝ)))
    (h4 : (z4 : ℝ) = (z5 + z6))
    (h5 : (z6 : ℝ) = (z1 + z1))
    (h6 : ((549755813888 * (1 : ℝ)) : ℝ) < z0)
    (h7 : ((4 * z5) : ℝ) < z3) :
    (z0 : ℝ) ≤ (8 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound4789879772875118382 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) ≤ (0 : ℝ))
    (h1 : (z1 : ℝ) ≤ (1 : ℝ))
    (h2 : ((1275 * (1 : ℝ)) : ℝ) ≤ (32 * z2))
    (h3 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((z0 + (39 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound8053415367637744021 (z0 z1 z2 : ℝ)
    (h0 : ((1275 * (1 : ℝ)) : ℝ) ≤ (32 * z1))
    (h1 : ((0 : ℝ) : ℝ) ≤ z2)
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((1275 * (1 : ℝ)) : ℝ) ≤ (32 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5761682063435000518 (z0 z1 : ℝ)
    (h0 : ((425 * (1 : ℝ)) : ℝ) ≤ (128 * z1))
    (h1 : (z0 : ℝ) = (12 * z1)) :
    ((1275 * (1 : ℝ)) : ℝ) ≤ (32 * z0) := by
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
theorem linearBound2888992029279486161 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z0 : ℝ) = (z1 + (1 : ℝ))) :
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
theorem linearBound10632785964531983324 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) ≤ z1)
    (h2 : (z0 : ℝ) = (z1 + z1)) :
    ((0 : ℝ) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound10096361210649302119 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 : ℝ)
    (h0 : ((594 * z1) : ℝ) ≤ (256 * z3))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z4 : ℝ) = (0 : ℝ))
    (h3 : (z1 : ℝ) = (1 : ℝ))
    (h4 : (z5 : ℝ) = (12 * z6))
    (h5 : (z7 : ℝ) = z8)
    (h6 : (z8 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z9) + z3))
    (h7 : (z9 : ℝ) = z1)
    (h8 : (z7 : ℝ) ≤ z10)
    (h9 : (z4 : ℝ) ≤ z11)
    (h10 : (z10 : ℝ) ≤ z6)
    (h11 : (z12 : ℝ) < z13)
    (h12 : (z12 : ℝ) = (z5 + z11))
    (h13 : (z13 : ℝ) ≤ (z2 + ((Nat.cast (1 : ℕ) : ℝ) * z1)))
    (h14 : (z0 : ℝ) ≤ z10) :
    ((z0 + (2 * z1)) : ℝ) < z2 := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1067645308095894131 (z0 z1 : ℝ)
    (h0 : (z0 : ℝ) = (z1 + (1 : ℝ)))
    (h1 : ((1 : ℝ) : ℝ) ≤ z1) :
    (z0 : ℝ) ≤ (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14078475535171356808 (z0 : ℝ)
    (h0 : ((2254849 * (1 : ℝ)) : ℝ) < z0)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((1 : ℝ) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound10384500757345793389 (z0 z1 : ℝ)
    (h0 : ((2254848 * (1 : ℝ)) : ℝ) < z1)
    (h1 : (z0 : ℝ) = (z1 + (1 : ℝ))) :
    ((2254849 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3331583171716466084 (z0 z1 z2 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ z1)
    (h1 : ((2254848 * (1 : ℝ)) : ℝ) < z2)
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((2254848 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14751991621444992099 (z0 z1 : ℝ)
    (h0 : ((1127424 * (1 : ℝ)) : ℝ) < z1)
    (h1 : ((1127424 * (1 : ℝ)) : ℝ) < z1)
    (h2 : (z0 : ℝ) = (z1 + z1)) :
    ((2254848 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound7990123377106370072 (z0 z1 : ℝ)
    (h0 : ((2125 * (1 : ℝ)) : ℝ) ≤ (64 * z1))
    (h1 : ((65536 * z1) : ℝ) < (z0 + (1048576 * (1 : ℝ)))) :
    ((1127424 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15085509548377887011 (z0 z1 z2 : ℝ)
    (h0 : ((2125 * (1 : ℝ)) : ℝ) ≤ (64 * z1))
    (h1 : ((0 : ℝ) : ℝ) ≤ z2)
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((2125 * (1 : ℝ)) : ℝ) ≤ (64 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15934650917845288887 (z0 z1 : ℝ)
    (h0 : ((425 * (1 : ℝ)) : ℝ) ≤ (128 * z1))
    (h1 : (z0 : ℝ) = (10 * z1)) :
    ((2125 * (1 : ℝ)) : ℝ) ≤ (64 * z0) := by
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

end

end OAI.Linear.TargetLabel

end

section

namespace OAI.Linear.ChartCertificate
noncomputable section

set_option maxHeartbeats 3000000 in
theorem linearBound12422642989902070892 (z0 z1 z2 z3 z4 z5 : ℝ)
    (h0 : ((16384 * (1 : ℝ)) : ℝ) < z0)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z1 : ℝ) = z0)
    (h3 : (z2 : ℝ) = (64 * z3))
    (h4 : (z4 : ℝ) = z5)
    (h5 : ((65536 * z4) : ℝ) < (z0 + (1048576 * (1 : ℝ))))
    (h6 : ((65536 * z3) : ℝ) < (z5 + (1048576 * (1 : ℝ))))
    (h7 : (z1 : ℝ) ≤ z2) :
    False := by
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
theorem linearBound10526659750913806611
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : ((10 : ℝ) : ℝ) = (10 * (1 : ℝ))) :
    ((0 : ℝ) : ℝ) < (10 : ℝ) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound12627517599775212440 (z0 z1 z2 z3 : ℝ)
    (h0 : (z2 : ℝ) = z0)
    (h1 : (z3 : ℝ) = z1)
    (h2 : (z2 : ℝ) < z3) :
    (z0 : ℝ) ≤ z1 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound11965654078483556285 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 : ℝ)
    (h0 : (z0 : ℝ) = z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (1 : ℝ))
    (h3 : (z3 : ℝ) = (8 * z1))
    (h4 : (z4 : ℝ) = z5)
    (h5 : (z6 : ℝ) = z7)
    (h6 : (z7 : ℝ) = (3 * z8))
    (h7 : (z9 : ℝ) = z10)
    (h8 : (z10 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z11) + z12))
    (h9 : (z13 : ℝ) = (2 * z11))
    (h10 : (z11 : ℝ) = z2)
    (h11 : ((594 * z2) : ℝ) ≤ (256 * z12))
    (h12 : (z9 : ℝ) ≤ z1)
    (h13 : (z14 : ℝ) ≤ z0)
    (h14 : (z5 : ℝ) = (z6 + z13))
    (h15 : (z3 : ℝ) < z4)
    (h16 : (z8 : ℝ) ≤ (z14 + ((Nat.cast (1 : ℕ) : ℝ) * z2))) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15552366621785603428 (z0 : ℝ)
    (h0 : ((9 * (1 : ℝ)) : ℝ) < z0)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound11405200946742956589 (z0 z1 : ℝ)
    (h0 : ((10 * (1 : ℝ)) : ℝ) ≤ z1)
    (h1 : (z1 : ℝ) < (z0 + (1 : ℝ))) :
    ((9 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound16463302949330530036 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : (z1 : ℝ) = (4 * z0)) :
    ((0 : ℝ) : ℝ) < z0 := by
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
theorem linearBound18337947002895904206 (z0 z1 : ℝ)
    (h0 : (z0 : ℝ) ≤ (1 : ℝ))
    (h1 : ((9 * (1 : ℝ)) : ℝ) < z1)
    (h2 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    (z0 : ℝ) ≤ z1 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound8876318338099525139 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 : ℝ)
    (h0 : (z0 : ℝ) = z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (0 : ℝ))
    (h3 : ((69 * (1 : ℝ)) : ℝ) < (100 * z3))
    (h4 : (z4 : ℝ) = (8 * z1))
    (h5 : (z5 : ℝ) = (2 * z6))
    (h6 : (z7 : ℝ) = z8)
    (h7 : (z9 : ℝ) = z3)
    (h8 : (z10 : ℝ) = z11)
    (h9 : (z11 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z9) + z12))
    (h10 : ((594 * z3) : ℝ) ≤ (256 * z12))
    (h11 : (z10 : ℝ) ≤ z1)
    (h12 : (z13 : ℝ) ≤ z0)
    (h13 : (z8 : ℝ) = (z5 + z14))
    (h14 : (z14 : ℝ) < (z2 + ((Nat.cast (1 : ℕ) : ℝ) * z3)))
    (h15 : (z6 : ℝ) ≤ (z13 + ((Nat.cast (1 : ℕ) : ℝ) * z3)))
    (h16 : (z4 : ℝ) ≤ (z7 + ((Nat.cast (1 : ℕ) : ℝ) * z3))) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound4179137132518184848 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : ((405 * z1) : ℝ) ≤ (256 * z0)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5811928107307658890 (z0 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ (1 : ℝ))
    (h1 : ((69 * (1 : ℝ)) : ℝ) < (100 * z0)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2006945975146263094 (z0 : ℝ)
    (h0 : ((1280 * z0) : ℝ) < (1421 * (1 : ℝ)))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    (z0 : ℝ) < (2 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14692435824310013074 (z0 z1 : ℝ)
    (h0 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h1 : ((256 * z0) : ℝ) ≤ (406 * z1)) :
    ((1280 * z0) : ℝ) < (1421 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound11434116210629546492 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 : ℝ)
    (h0 : (z2 : ℝ) = z3)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((100 * z4) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z5 : ℝ) ≤ z0)
    (h4 : (z6 : ℝ) = (8 * z3))
    (h5 : (z7 : ℝ) = z0)
    (h6 : (z8 : ℝ) = z9)
    (h7 : (z10 : ℝ) = z1)
    (h8 : (z11 : ℝ) = z12)
    (h9 : (z9 : ℝ) = z13)
    (h10 : (z14 : ℝ) = (2 * z15))
    (h11 : (z15 : ℝ) = z4)
    (h12 : (z7 : ℝ) < z8)
    (h13 : ((65536 * z6) : ℝ) < (z0 + (1048576 * (1 : ℝ))))
    (h14 : ((65536 * z16) : ℝ) < (z5 + (1048576 * (1 : ℝ))))
    (h15 : (z17 : ℝ) ≤ z2)
    (h16 : (z13 : ℝ) = (z18 + z10))
    (h17 : (z18 : ℝ) = (z16 + z19))
    (h18 : (z12 : ℝ) = (z17 + z14))
    (h19 : ((67108864 * (1 : ℝ)) : ℝ) < z0)
    (h20 : (z19 : ℝ) ≤ (z11 + ((Nat.cast (1 : ℕ) : ℝ) * z4))) :
    (z0 : ℝ) ≤ (2 * z1) := by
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
theorem linearBound7190085562425612164 (z0 z1 : ℝ)
    (h0 : (z0 : ℝ) ≤ (1 : ℝ))
    (h1 : ((36 * (1 : ℝ)) : ℝ) < z1)
    (h2 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    (z0 : ℝ) ≤ z1 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound10330266869153710189 (z0 z1 : ℝ)
    (h0 : ((9 * (1 : ℝ)) : ℝ) < z1)
    (h1 : (z0 : ℝ) = (4 * z1)) :
    ((36 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound8872980059649536437 (z0 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z0)
    (h1 : (z0 : ℝ) ≤ (0 : ℝ)) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound16144569049985360745 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 : ℝ)
    (h0 : (z0 : ℝ) < z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z2))
    (h3 : (z3 : ℝ) = z4)
    (h4 : (z0 : ℝ) = z5)
    (h5 : (z1 : ℝ) = z6)
    (h6 : (z7 : ℝ) = (64 * z8))
    (h7 : (z5 : ℝ) = (-z9))
    (h8 : (z6 : ℝ) = (-z10))
    (h9 : (z9 : ℝ) = (6 * z8))
    (h10 : (z11 : ℝ) = z12)
    (h11 : (z12 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z13) + z14))
    (h12 : (z13 : ℝ) = z2)
    (h13 : ((594 * z2) : ℝ) ≤ (256 * z14))
    (h14 : (z11 : ℝ) ≤ z8)
    (h15 : (z3 : ℝ) ≤ z10)
    (h16 : ((65536 * z7) : ℝ) < (z4 + (1048576 * (1 : ℝ)))) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound13507121839644322830 (z0 z1 z2 z3 z4 z5 z6 z7 : ℝ)
    (h0 : ((594 * z0) : ℝ) ≤ (256 * z1))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z0))
    (h3 : (z2 : ℝ) = (64 * z3))
    (h4 : (z4 : ℝ) = (8 * z3))
    (h5 : (z5 : ℝ) = z6)
    (h6 : (z6 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z7) + z1))
    (h7 : (z7 : ℝ) = z0)
    (h8 : (z5 : ℝ) ≤ z3)
    (h9 : (z2 : ℝ) ≤ (z4 + ((Nat.cast (1 : ℕ) : ℝ) * z0))) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2855383077512658656 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : (z2 : ℝ) = z0)
    (h2 : (z3 : ℝ) = z1)
    (h3 : (z4 : ℝ) = z5)
    (h4 : (z6 : ℝ) = (64 * z7))
    (h5 : (z5 : ℝ) = (-z8))
    (h6 : (z9 : ℝ) = z10)
    (h7 : (z8 : ℝ) = (6 * z7))
    (h8 : (z10 : ℝ) = (-z11))
    (h9 : (z2 : ℝ) ≤ z11)
    (h10 : ((65536 * z6) : ℝ) < (z0 + (1048576 * (1 : ℝ))))
    (h11 : (z12 : ℝ) = (z13 + z9))
    (h12 : (z13 : ℝ) ≤ z3)
    (h13 : (z4 : ℝ) < z12)
    (h14 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z0) :
    (z0 : ℝ) ≤ (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17159485747695134198 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) ≤ (0 : ℝ))
    (h1 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h2 : ((1173 * (1 : ℝ)) : ℝ) < (8 * z2))
    (h3 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((z0 + (64 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound7082971919842389351 (z0 z1 : ℝ)
    (h0 : ((1173 * (1 : ℝ)) : ℝ) < (512 * z1))
    (h1 : (z0 : ℝ) = (64 * z1)) :
    ((1173 * (1 : ℝ)) : ℝ) < (8 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound12522338844651394876 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : (z2 : ℝ) = (0 : ℝ))
    (h2 : ((100 * z3) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z4 : ℝ) = z0)
    (h4 : (z5 : ℝ) = z6)
    (h5 : (z7 : ℝ) = z1)
    (h6 : (z8 : ℝ) = (-z9))
    (h7 : (z10 : ℝ) = z11)
    (h8 : (z4 : ℝ) ≤ z9)
    (h9 : (z2 : ℝ) < z10)
    (h10 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z0)
    (h11 : (z5 : ℝ) ≤ z7)
    (h12 : (z12 : ℝ) = (z8 + z6))
    (h13 : (z11 : ℝ) < (z12 + ((Nat.cast (1 : ℕ) : ℝ) * z3))) :
    (z0 : ℝ) ≤ (2 * z1) := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5940952022364924592 (z0 z1 z2 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) ≤ z2)
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((0 : ℝ) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound178392455539435624 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : (z1 : ℝ) = (0 : ℝ))
    (h2 : (z2 : ℝ) = z3)
    (h3 : (z4 : ℝ) = z0)
    (h4 : (z5 : ℝ) = (z4 + z6))
    (h5 : (z7 : ℝ) = z8)
    (h6 : (z8 : ℝ) = (-z9))
    (h7 : (z2 : ℝ) ≤ z9)
    (h8 : (z1 : ℝ) < z10)
    (h9 : (z10 : ℝ) = (z11 + z7))
    (h10 : ((65536 * z11) : ℝ) < (z5 + (1048576 * (1 : ℝ))))
    (h11 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z3)
    (h12 : ((2 * z6) : ℝ) < z5) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound450322605003058058 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 : ℝ)
    (h0 : ((65536 * z3) : ℝ) < (z4 + (1048576 * (1 : ℝ))))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z5 : ℝ) = (0 : ℝ))
    (h3 : ((100 * z1) : ℝ) < (70 * (1 : ℝ)))
    (h4 : (z6 : ℝ) = z4)
    (h5 : (z3 : ℝ) = (64 * z7))
    (h6 : (z8 : ℝ) = z9)
    (h7 : (z9 : ℝ) = (-z10))
    (h8 : (z6 : ℝ) ≤ z10)
    (h9 : (z5 : ℝ) < z11)
    (h10 : (z11 : ℝ) = (z2 + z8))
    (h11 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z4)
    (h12 : (z0 : ℝ) ≤ z7) :
    ((z0 + ((Nat.cast (1 : ℕ) : ℝ) * z1)) : ℝ) < z2 := by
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
theorem linearBound14778469858463123624 (z0 z1 z2 : ℝ)
    (h0 : (z2 : ℝ) = z1)
    (h1 : (z0 : ℝ) < (2 * z2)) :
    (z0 : ℝ) < (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9075517863430085567 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) = (z1 + z2))
    (h1 : ((2 * z2) : ℝ) < z0) :
    (z0 : ℝ) < (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound4753204978192477131 (z0 z1 : ℝ)
    (h0 : ((1173 * (1 : ℝ)) : ℝ) < (512 * z0))
    (h1 : ((2147483648 * z1) : ℝ) < (34360262661 * (1 : ℝ)))
    (h2 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h3 : (z1 : ℝ) = (64 * z0)) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5343731246246817047 (z0 z1 : ℝ)
    (h0 : ((32768 * z1) : ℝ) < (524293 * (1 : ℝ)))
    (h1 : ((65536 * z0) : ℝ) < (z1 + (1048576 * (1 : ℝ)))) :
    ((2147483648 * z0) : ℝ) < (34360262661 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9555626064327307383 (z0 z1 : ℝ)
    (h0 : ((32768 * z1) : ℝ) < (524293 * (1 : ℝ)))
    (h1 : (z1 : ℝ) = z0) :
    ((32768 * z0) : ℝ) < (524293 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5197737164736170545 (z0 z1 : ℝ)
    (h0 : (z1 : ℝ) < (10 * (1 : ℝ)))
    (h1 : ((65536 * z0) : ℝ) < (z1 + (1048576 * (1 : ℝ)))) :
    ((32768 * z0) : ℝ) < (524293 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound4522221060553114538 (z0 z1 : ℝ)
    (h0 : ((262144 * z0) : ℝ) < (524293 * (1 : ℝ)))
    (h1 : ((425 * (1 : ℝ)) : ℝ) ≤ (128 * z1))
    (h2 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h3 : (z1 : ℝ) ≤ z0) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound11519504635084813700 (z0 z1 : ℝ)
    (h0 : ((32768 * z1) : ℝ) < (524293 * (1 : ℝ)))
    (h1 : (z1 : ℝ) = (8 * z0)) :
    ((262144 * z0) : ℝ) < (524293 * (1 : ℝ)) := by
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
theorem linearBound7843768409997364405 (z0 z1 z2 z3 z4 z5 z6 z7 : ℝ)
    (h0 : (z0 : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (1 : ℝ))
    (h3 : (z3 : ℝ) = (8 * z1))
    (h4 : (z4 : ℝ) = z5)
    (h5 : (z5 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z6) + z7))
    (h6 : (z6 : ℝ) = z2)
    (h7 : ((594 * z2) : ℝ) ≤ (256 * z7))
    (h8 : (z4 : ℝ) ≤ z1)
    (h9 : (z3 : ℝ) < z0) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14882166291002240984 (z0 z1 z2 z3 z4 z5 z6 z7 : ℝ)
    (h0 : ((11 * z0) : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) < z3)
    (h3 : (z3 : ℝ) = (z4 + z5))
    (h4 : (z5 : ℝ) = (4 * z6))
    (h5 : (z6 : ℝ) = (z0 + (1 : ℝ)))
    (h6 : (z4 : ℝ) = (z1 + z6))
    (h7 : (z1 : ℝ) = (z7 + z0))
    (h8 : ((67108864 * (1 : ℝ)) : ℝ) < z2)
    (h9 : ((4 * z7) : ℝ) < z2) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9192772956004916436 (z0 z1 : ℝ)
    (h0 : ((10 * (1 : ℝ)) : ℝ) ≤ z1)
    (h1 : (z0 : ℝ) = (z1 + (1 : ℝ))) :
    ((11 * (1 : ℝ)) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound12737808884616238081 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) ≤ (0 : ℝ))
    (h1 : (z1 : ℝ) ≤ (1 : ℝ))
    (h2 : ((425 * (1 : ℝ)) : ℝ) ≤ (16 * z2))
    (h3 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((z0 + (26 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2547807840377298638 (z0 z1 : ℝ)
    (h0 : ((425 * (1 : ℝ)) : ℝ) ≤ (128 * z1))
    (h1 : (z0 : ℝ) = (8 * z1)) :
    ((425 * (1 : ℝ)) : ℝ) ≤ (16 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9586989739649239114 (z0 z1 : ℝ)
    (h0 : ((425 * (1 : ℝ)) : ℝ) ≤ (128 * z1))
    (h1 : (z1 : ℝ) ≤ z0) :
    ((425 * (1 : ℝ)) : ℝ) ≤ (128 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3025591896802422896 (z0 z1 z2 z3 z4 z5 z6 z7 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : (z1 : ℝ) = (1 : ℝ))
    (h2 : (z2 : ℝ) = (8 * z3))
    (h3 : (z4 : ℝ) = z5)
    (h4 : (z5 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z6) + z7))
    (h5 : (z6 : ℝ) = z1)
    (h6 : ((594 * z1) : ℝ) ≤ (256 * z7))
    (h7 : (z4 : ℝ) ≤ z3)
    (h8 : (z0 : ℝ) = (z3 + z3)) :
    ((z0 + (2 * z1)) : ℝ) < z2 := by
  simp only [Nat.cast_one] at *
  linarith

end

end OAI.Linear.ChartCertificate

end
