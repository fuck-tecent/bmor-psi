import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith

/-
Linear consequences for the logarithmic estimates. The hypotheses are
kept as separate real inequalities and verified by rational arithmetic.
-/

section

namespace OAI.Linear.TaylorProbes
noncomputable section

set_option maxHeartbeats 3000000 in
theorem linearBound1390079248707113781 (z0 z1 : ℝ)
    (h0 : ((2125 * (1 : ℝ)) : ℝ) ≤ (16 * z0))
    (h1 : ((128 * z1) : ℝ) < (851 * (1 : ℝ)))
    (h2 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h3 : (z1 : ℝ) = (3 * z0)) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14160423270946972795 (z0 z1 : ℝ)
    (h0 : ((2125 * (1 : ℝ)) : ℝ) ≤ (64 * z1))
    (h1 : (z0 : ℝ) = (4 * z1)) :
    ((2125 * (1 : ℝ)) : ℝ) ≤ (16 * z0) := by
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
theorem linearBound65085994082540919 (z0 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : (z0 : ℝ) = (10000000000 * (1 : ℝ))) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5788160836739512676 (z0 z1 : ℝ)
    (h0 : ((-(851 * (1 : ℝ))) : ℝ) < (128 * z1))
    (h1 : (z1 : ℝ) = (-z0)) :
    ((128 * z0) : ℝ) < (851 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound10412994417675398419 (z0 z1 : ℝ)
    (h0 : ((-(851 * (1 : ℝ))) : ℝ) < (128 * z1))
    (h1 : (z1 : ℝ) = z0) :
    ((-(851 * (1 : ℝ))) : ℝ) < (128 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17222809364791090176 (z0 z1 : ℝ)
    (h0 : ((-(851 * (1 : ℝ))) : ℝ) ≤ (128 * z1))
    (h1 : (z1 : ℝ) < z0) :
    ((-(851 * (1 : ℝ))) : ℝ) < (128 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17222091158265867437 (z0 z1 : ℝ)
    (h0 : ((-(851 * (1 : ℝ))) : ℝ) ≤ (128 * z1))
    (h1 : (z0 : ℝ) = z1) :
    ((-(851 * (1 : ℝ))) : ℝ) ≤ (128 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound8873730097163735074 (z0 z1 : ℝ)
    (h0 : ((128 * z1) : ℝ) ≤ (851 * (1 : ℝ)))
    (h1 : (z0 : ℝ) = (-z1)) :
    ((-(851 * (1 : ℝ))) : ℝ) ≤ (128 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound18189248250101409289 (z0 z1 z2 : ℝ)
    (h0 : (z1 : ℝ) ≤ (1 : ℝ))
    (h1 : ((128 * z2) : ℝ) ≤ (595 * (1 : ℝ)))
    (h2 : (z0 : ℝ) = ((2 * z1) + z2)) :
    ((128 * z0) : ℝ) ≤ (851 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound11053581103191499800 (z0 z1 : ℝ)
    (h0 : ((256 * z1) : ℝ) ≤ (595 * (1 : ℝ)))
    (h1 : (z0 : ℝ) = (2 * z1)) :
    ((128 * z0) : ℝ) ≤ (595 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3622383974836048819 (z0 z1 : ℝ)
    (h0 : (z1 : ℝ) ≤ (1 : ℝ))
    (h1 : ((256 * z0) : ℝ) ≤ (595 * z1)) :
    ((256 * z0) : ℝ) ≤ (595 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17379296678509336316 (z0 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : ((100 * z0) : ℝ) = (1 : ℝ)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15447477337924405336 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 : ℝ)
    (h0 : ((594 * z0) : ℝ) ≤ (256 * z1))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = z3)
    (h3 : (z0 : ℝ) = (1 : ℝ))
    (h4 : (z3 : ℝ) = (4 * z4))
    (h5 : (z5 : ℝ) = (100 * z4))
    (h6 : (z6 : ℝ) = z7)
    (h7 : (z8 : ℝ) = z0)
    (h8 : (z7 : ℝ) = (-z9))
    (h9 : (z10 : ℝ) = z11)
    (h10 : (z9 : ℝ) = (3 * z2))
    (h11 : (z11 : ℝ) = (-z12))
    (h12 : (z13 : ℝ) = (2 * z8))
    (h13 : (z14 : ℝ) = z15)
    (h14 : (z16 : ℝ) = z17)
    (h15 : (z17 : ℝ) = ((10 * z8) + z18))
    (h16 : (z18 : ℝ) = (10 * z1))
    (h17 : (z16 : ℝ) ≤ z4)
    (h18 : (z12 : ℝ) = (z4 + z13))
    (h19 : (z5 : ℝ) ≤ z19)
    (h20 : (z14 : ℝ) = (z20 + z10))
    (h21 : (z20 : ℝ) = (z19 + z21))
    (h22 : (z22 : ℝ) = (z6 + z8))
    (h23 : (z23 : ℝ) = (z22 + z21))
    (h24 : (z24 : ℝ) ≤ z23)
    (h25 : (z15 : ℝ) ≤ (z24 + (3 * z0))) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2905013424863439817 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : (z0 : ℝ) = (4 * z1)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound779877930039277095 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : (z0 : ℝ) = (2 * z1)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14285020779048243073 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : (z1 : ℝ) ≤ (8 * z0)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound4627418656253505336 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 z26 z27 z28 z29 z30 : ℝ)
    (h0 : (z0 : ℝ) < z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = z3)
    (h3 : (z4 : ℝ) = (1 : ℝ))
    (h4 : (z3 : ℝ) = (4 * z5))
    (h5 : (z6 : ℝ) = z7)
    (h6 : (z8 : ℝ) = z4)
    (h7 : (z7 : ℝ) = (-z9))
    (h8 : (z10 : ℝ) = z11)
    (h9 : (z12 : ℝ) = (-z8))
    (h10 : (z9 : ℝ) = (3 * z2))
    (h11 : (z11 : ℝ) = (-z13))
    (h12 : (z14 : ℝ) = (2 * z8))
    (h13 : (z15 : ℝ) = z16)
    (h14 : (z16 : ℝ) = ((10 * z8) + z17))
    (h15 : (z17 : ℝ) = (10 * z18))
    (h16 : ((594 * z4) : ℝ) ≤ (256 * z18))
    (h17 : (z15 : ℝ) ≤ z5)
    (h18 : (z13 : ℝ) = (z5 + z14))
    (h19 : (z19 : ℝ) = (z5 + z20))
    (h20 : (z21 : ℝ) = (z10 + z12))
    (h21 : (z0 : ℝ) = (z22 + z23))
    (h22 : (z24 : ℝ) = (z6 + z8))
    (h23 : (z22 : ℝ) = (z21 + z20))
    (h24 : (z25 : ℝ) = (z24 + z23))
    (h25 : (z26 : ℝ) ≤ z19)
    (h26 : (z1 : ℝ) ≤ (z27 + ((Nat.cast (1 : ℕ) : ℝ) * z4)))
    (h27 : (z27 : ℝ) ≤ (z28 + ((Nat.cast (1 : ℕ) : ℝ) * z4)))
    (h28 : (z28 : ℝ) = (z29 + z26))
    (h29 : (z30 : ℝ) ≤ z25)
    (h30 : (z29 : ℝ) = (z30 + z8)) :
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
theorem linearBound7765831755110475137 (z0 z1 z2 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : ((0 : ℝ) : ℝ) ≤ z2)
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((0 : ℝ) : ℝ) < z0 := by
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
theorem linearBound6792472149286417821 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : (z0 : ℝ) = (100 * z1)) :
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
theorem linearBound17185146877918715035 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ z1)
    (h1 : (z0 : ℝ) = (2 * z1)) :
    ((0 : ℝ) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14808222804305933133 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 z26 : ℝ)
    (h0 : (z2 : ℝ) < z0)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z3 : ℝ) = (0 : ℝ))
    (h3 : (z4 : ℝ) = (1 : ℝ))
    (h4 : (z5 : ℝ) = (100 * z6))
    (h5 : (z0 : ℝ) = (z1 + z7))
    (h6 : (z1 : ℝ) = (z8 + (1 : ℝ)))
    (h7 : (z9 : ℝ) = z4)
    (h8 : (z10 : ℝ) = z11)
    (h9 : (z11 : ℝ) = (-z12))
    (h10 : (z13 : ℝ) = (2 * z9))
    (h11 : ((2 * z2) : ℝ) = z14)
    (h12 : (z8 : ℝ) = (2 * z15))
    (h13 : (z14 : ℝ) = z16)
    (h14 : (z17 : ℝ) = z18)
    (h15 : (z19 : ℝ) = z20)
    (h16 : (z20 : ℝ) = ((10 * z9) + z21))
    (h17 : (z21 : ℝ) = (10 * z22))
    (h18 : ((594 * z4) : ℝ) ≤ (256 * z22))
    (h19 : (z19 : ℝ) ≤ z6)
    (h20 : (z3 : ℝ) ≤ z23)
    (h21 : (z12 : ℝ) = (z6 + z13))
    (h22 : ((65536 * z24) : ℝ) < (z15 + (1048576 * (1 : ℝ))))
    (h23 : (z5 : ℝ) ≤ z25)
    (h24 : (z17 : ℝ) = (z26 + z10))
    (h25 : (z26 : ℝ) = (z25 + z23))
    (h26 : ((8 * z7) : ℝ) < z16)
    (h27 : (z18 : ℝ) ≤ (z24 + (4 * z4))) :
    (z0 : ℝ) ≤ (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14059014583219739492 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 z26 z27 : ℝ)
    (h0 : (z2 : ℝ) < z3)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z4 : ℝ) = (0 : ℝ))
    (h3 : (z5 : ℝ) = (1 : ℝ))
    (h4 : (z6 : ℝ) = (100 * z7))
    (h5 : (z3 : ℝ) = (z8 + z9))
    (h6 : (z8 : ℝ) = (z10 + (1 : ℝ)))
    (h7 : (z11 : ℝ) = z5)
    (h8 : (z12 : ℝ) = z13)
    (h9 : (z14 : ℝ) = (-z11))
    (h10 : (z13 : ℝ) = (-z15))
    (h11 : (z16 : ℝ) = (2 * z11))
    (h12 : ((2 * z2) : ℝ) = z17)
    (h13 : (z10 : ℝ) = (2 * z1))
    (h14 : (z17 : ℝ) = z0)
    (h15 : (z18 : ℝ) = z19)
    (h16 : (z19 : ℝ) = ((10 * z11) + z20))
    (h17 : (z20 : ℝ) = (10 * z21))
    (h18 : ((594 * z5) : ℝ) ≤ (256 * z21))
    (h19 : (z18 : ℝ) ≤ z7)
    (h20 : (z4 : ℝ) ≤ z22)
    (h21 : (z15 : ℝ) = (z7 + z16))
    (h22 : (z6 : ℝ) ≤ z23)
    (h23 : ((65536 * z24) : ℝ) < (z3 + (1048576 * (1 : ℝ))))
    (h24 : (z25 : ℝ) = (z12 + z14))
    (h25 : (z26 : ℝ) < z24)
    (h26 : (z26 : ℝ) = (z27 + z22))
    (h27 : (z27 : ℝ) = (z25 + z23))
    (h28 : ((8 * z9) : ℝ) < z0) :
    (z0 : ℝ) ≤ (16 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound7716491473863543684 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : (z2 : ℝ) = (0 : ℝ))
    (h2 : (z3 : ℝ) = (1 : ℝ))
    (h3 : (z4 : ℝ) = (100 * z5))
    (h4 : (z0 : ℝ) = (z1 + (1 : ℝ)))
    (h5 : (z6 : ℝ) = z3)
    (h6 : (z7 : ℝ) = z8)
    (h7 : (z8 : ℝ) = (-z9))
    (h8 : (z10 : ℝ) = (2 * z6))
    (h9 : (z1 : ℝ) = (2 * z11))
    (h10 : (z12 : ℝ) = z13)
    (h11 : (z14 : ℝ) = z15)
    (h12 : (z15 : ℝ) = ((10 * z6) + z16))
    (h13 : (z16 : ℝ) = (10 * z17))
    (h14 : ((594 * z3) : ℝ) ≤ (256 * z17))
    (h15 : (z14 : ℝ) ≤ z5)
    (h16 : (z2 : ℝ) ≤ z18)
    (h17 : (z9 : ℝ) = (z5 + z10))
    (h18 : ((65536 * z19) : ℝ) < (z11 + (1048576 * (1 : ℝ))))
    (h19 : (z4 : ℝ) ≤ z20)
    (h20 : (z12 : ℝ) = (z21 + z7))
    (h21 : (z21 : ℝ) = (z20 + z18))
    (h22 : (z13 : ℝ) ≤ (z19 + (3 * z3))) :
    (z0 : ℝ) ≤ (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9691610800035812703 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 z26 z27 z28 : ℝ)
    (h0 : (z2 : ℝ) < z3)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z4 : ℝ) = (0 : ℝ))
    (h3 : (z5 : ℝ) = (1 : ℝ))
    (h4 : (z6 : ℝ) = (100 * z7))
    (h5 : (z3 : ℝ) = (z8 + z9))
    (h6 : (z8 : ℝ) = (z10 + (1 : ℝ)))
    (h7 : (z11 : ℝ) = z5)
    (h8 : (z12 : ℝ) = z13)
    (h9 : (z14 : ℝ) = (-z11))
    (h10 : (z13 : ℝ) = (-z15))
    (h11 : (z16 : ℝ) = (2 * z11))
    (h12 : ((2 * z2) : ℝ) = z17)
    (h13 : (z10 : ℝ) = (2 * z1))
    (h14 : (z17 : ℝ) = z0)
    (h15 : (z18 : ℝ) = z19)
    (h16 : (z19 : ℝ) = ((10 * z11) + z20))
    (h17 : (z20 : ℝ) = (10 * z21))
    (h18 : ((594 * z5) : ℝ) ≤ (256 * z21))
    (h19 : (z18 : ℝ) ≤ z7)
    (h20 : (z4 : ℝ) ≤ z22)
    (h21 : (z15 : ℝ) = (z7 + z16))
    (h22 : ((65536 * z23) : ℝ) < (z1 + (1048576 * (1 : ℝ))))
    (h23 : (z6 : ℝ) ≤ z24)
    (h24 : (z25 : ℝ) = (z12 + z14))
    (h25 : (z26 : ℝ) < z27)
    (h26 : (z26 : ℝ) = (z28 + z22))
    (h27 : (z28 : ℝ) = (z25 + z24))
    (h28 : ((8 * z9) : ℝ) < z0)
    (h29 : (z27 : ℝ) ≤ (z23 + (3 * z5))) :
    (z0 : ℝ) ≤ (8 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3914927693214911021 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 z26 : ℝ)
    (h0 : (z2 : ℝ) < z0)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z3 : ℝ) = (0 : ℝ))
    (h3 : (z4 : ℝ) = (1 : ℝ))
    (h4 : (z5 : ℝ) = (100 * z6))
    (h5 : (z0 : ℝ) = (z7 + z8))
    (h6 : (z7 : ℝ) = (z9 + (1 : ℝ)))
    (h7 : (z10 : ℝ) = z4)
    (h8 : (z11 : ℝ) = z12)
    (h9 : (z12 : ℝ) = (-z13))
    (h10 : (z14 : ℝ) = (2 * z10))
    (h11 : ((2 * z2) : ℝ) = z15)
    (h12 : (z9 : ℝ) = (2 * z1))
    (h13 : (z15 : ℝ) = z16)
    (h14 : (z17 : ℝ) = z18)
    (h15 : (z19 : ℝ) = z20)
    (h16 : (z20 : ℝ) = ((10 * z10) + z21))
    (h17 : (z21 : ℝ) = (10 * z22))
    (h18 : ((594 * z4) : ℝ) ≤ (256 * z22))
    (h19 : (z19 : ℝ) ≤ z6)
    (h20 : (z3 : ℝ) ≤ z23)
    (h21 : (z13 : ℝ) = (z6 + z14))
    (h22 : ((65536 * z24) : ℝ) < (z1 + (1048576 * (1 : ℝ))))
    (h23 : (z5 : ℝ) ≤ z25)
    (h24 : (z17 : ℝ) = (z26 + z11))
    (h25 : (z26 : ℝ) = (z25 + z23))
    (h26 : ((8 * z8) : ℝ) < z16)
    (h27 : (z18 : ℝ) ≤ (z24 + (4 * z4))) :
    (z0 : ℝ) ≤ (8 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound8932964697812072307 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : (z1 : ℝ) = (0 : ℝ))
    (h2 : (z2 : ℝ) = (1 : ℝ))
    (h3 : (z3 : ℝ) = (100 * z4))
    (h4 : (z5 : ℝ) = z2)
    (h5 : (z6 : ℝ) = z7)
    (h6 : (z7 : ℝ) = (-z8))
    (h7 : (z9 : ℝ) = (2 * z5))
    (h8 : (z0 : ℝ) = (2 * z10))
    (h9 : (z11 : ℝ) = z12)
    (h10 : (z13 : ℝ) = z14)
    (h11 : (z14 : ℝ) = ((10 * z5) + z15))
    (h12 : (z15 : ℝ) = (10 * z16))
    (h13 : ((594 * z2) : ℝ) ≤ (256 * z16))
    (h14 : (z13 : ℝ) ≤ z4)
    (h15 : (z1 : ℝ) ≤ z17)
    (h16 : (z8 : ℝ) = (z4 + z9))
    (h17 : ((65536 * z18) : ℝ) < (z10 + (1048576 * (1 : ℝ))))
    (h18 : (z3 : ℝ) ≤ z19)
    (h19 : (z11 : ℝ) = (z20 + z6))
    (h20 : (z20 : ℝ) = (z19 + z17))
    (h21 : (z12 : ℝ) < (z18 + (3 * z2))) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1918022732669260367 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 z26 : ℝ)
    (h0 : (z2 : ℝ) < z3)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z4 : ℝ) = (0 : ℝ))
    (h3 : (z5 : ℝ) = (1 : ℝ))
    (h4 : (z6 : ℝ) = (100 * z7))
    (h5 : (z3 : ℝ) = (z8 + z9))
    (h6 : (z8 : ℝ) = (z10 + (1 : ℝ)))
    (h7 : (z11 : ℝ) = z5)
    (h8 : (z12 : ℝ) = z13)
    (h9 : (z13 : ℝ) = (-z14))
    (h10 : (z15 : ℝ) = (2 * z11))
    (h11 : ((2 * z2) : ℝ) = z16)
    (h12 : (z10 : ℝ) = (2 * z1))
    (h13 : (z16 : ℝ) = z0)
    (h14 : (z17 : ℝ) = z18)
    (h15 : (z19 : ℝ) = z20)
    (h16 : (z20 : ℝ) = ((10 * z11) + z21))
    (h17 : (z21 : ℝ) = (10 * z22))
    (h18 : ((594 * z5) : ℝ) ≤ (256 * z22))
    (h19 : (z19 : ℝ) ≤ z7)
    (h20 : (z4 : ℝ) ≤ z23)
    (h21 : (z14 : ℝ) = (z7 + z15))
    (h22 : ((65536 * z24) : ℝ) < (z1 + (1048576 * (1 : ℝ))))
    (h23 : (z6 : ℝ) ≤ z25)
    (h24 : (z17 : ℝ) = (z26 + z12))
    (h25 : (z26 : ℝ) = (z25 + z23))
    (h26 : ((8 * z9) : ℝ) < z0)
    (h27 : (z18 : ℝ) ≤ (z24 + (3 * z5))) :
    (z0 : ℝ) < (8 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6527868649870186531 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : (z1 : ℝ) = (2 * z0)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17753338725594550223 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 : ℝ)
    (h0 : (z0 : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (1 : ℝ))
    (h3 : (z3 : ℝ) = (100 * z1))
    (h4 : (z4 : ℝ) = z2)
    (h5 : (z5 : ℝ) = z6)
    (h6 : (z6 : ℝ) = ((10 * z4) + z7))
    (h7 : (z7 : ℝ) = (10 * z8))
    (h8 : ((594 * z2) : ℝ) ≤ (256 * z8))
    (h9 : (z5 : ℝ) ≤ z1)
    (h10 : (z3 : ℝ) ≤ z9)
    (h11 : (z9 : ℝ) < z10)
    (h12 : (z10 : ℝ) ≤ (z0 + ((Nat.cast (1 : ℕ) : ℝ) * z2))) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17175823489163281474 (z0 : ℝ)
    (h0 : ((1267650600228229401496703205375 * (1 : ℝ)) : ℝ) < (68719476736 * z0))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3448250001256670125 (z0 z1 z2 : ℝ)
    (h0 : ((68719476736 * z1) : ℝ) < (1 : ℝ))
    (h1 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z2)
    (h2 : (z2 : ℝ) = (z0 + z1)) :
    ((1267650600228229401496703205375 * (1 : ℝ)) : ℝ) < (68719476736 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15390084383052284907 (z0 z1 z2 : ℝ)
    (h0 : ((64 * z0) : ℝ) ≤ (-(2317 * (1 : ℝ))))
    (h1 : (z1 : ℝ) ≤ (1 : ℝ))
    (h2 : ((0 : ℝ) : ℝ) ≤ z2)
    (h3 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((z0 + (36 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17413788042633374738 (z0 z1 z2 : ℝ)
    (h0 : ((64 * z1) : ℝ) ≤ (-(2253 * (1 : ℝ))))
    (h1 : (z2 : ℝ) ≤ (-(1 : ℝ)))
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((64 * z0) : ℝ) ≤ (-(2317 * (1 : ℝ))) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound12564027064942819781 (z0 z1 : ℝ)
    (h0 : ((64 * z1) : ℝ) ≤ (-(2253 * (1 : ℝ))))
    (h1 : (z0 : ℝ) = z1) :
    ((64 * z0) : ℝ) ≤ (-(2253 * (1 : ℝ))) := by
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
theorem linearBound5502529294171731651 (z0 z1 : ℝ)
    (h0 : ((1 : ℝ) : ℝ) ≤ z1)
    (h1 : (z0 : ℝ) = (2 * z1)) :
    ((2 * (1 : ℝ)) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14240144468221585005 (z0 z1 : ℝ)
    (h0 : ((1 : ℝ) : ℝ) ≤ z1)
    (h1 : (z0 : ℝ) = (-z1)) :
    (z0 : ℝ) ≤ (-(1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14619615342409465445 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) ≤ (0 : ℝ))
    (h1 : (z1 : ℝ) ≤ (1 : ℝ))
    (h2 : ((53125 * (1 : ℝ)) : ℝ) < (16 * z2))
    (h3 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((z0 + (64 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17653726353467178003 (z0 z1 : ℝ)
    (h0 : ((53125 * (1 : ℝ)) : ℝ) ≤ (16 * z1))
    (h1 : (z1 : ℝ) < z0) :
    ((53125 * (1 : ℝ)) : ℝ) < (16 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15071496767738516431 (z0 z1 : ℝ)
    (h0 : ((53125 * (1 : ℝ)) : ℝ) ≤ (16 * z1))
    (h1 : (z1 : ℝ) ≤ z0) :
    ((53125 * (1 : ℝ)) : ℝ) ≤ (16 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17372956783125584790 (z0 z1 : ℝ)
    (h0 : ((2125 * (1 : ℝ)) : ℝ) ≤ (64 * z1))
    (h1 : (z0 : ℝ) = (100 * z1)) :
    ((53125 * (1 : ℝ)) : ℝ) ≤ (16 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1552477703312973685 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) = (z1 + z2))
    (h1 : (z2 : ℝ) ≤ z1) :
    (z0 : ℝ) ≤ (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound18387300066892888640 (z0 z1 : ℝ)
    (h0 : ((68719476736 * z0) : ℝ) < (1 : ℝ))
    (h1 : ((1267650600228229401496703205375 * (1 : ℝ)) : ℝ) < (68719476736 * z1))
    (h2 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    (z0 : ℝ) ≤ z1 := by
  linarith

end

end OAI.Linear.TaylorProbes

end

section

namespace OAI.Linear.SimulationPrimes
noncomputable section

set_option maxHeartbeats 3000000 in
theorem linearBound10711036696967678508 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ)
    (h0 : ((69 * z0) : ℝ) < (100 * z1))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z2))
    (h3 : (z3 : ℝ) < z0)
    (h4 : (z4 : ℝ) = z5)
    (h5 : (z6 : ℝ) = z7)
    (h6 : (z8 : ℝ) = z9)
    (h7 : (z3 : ℝ) = (2 * z5))
    (h8 : (z7 : ℝ) = z1)
    (h9 : (z6 : ℝ) ≤ z8)
    (h10 : (z9 : ℝ) ≤ z4)
    (h11 : (z2 : ℝ) ≤ z1) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17185146877918715035 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ z1)
    (h1 : (z0 : ℝ) = (2 * z1)) :
    ((0 : ℝ) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5811928107307658890 (z0 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ (1 : ℝ))
    (h1 : ((69 * (1 : ℝ)) : ℝ) < (100 * z0)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound11446091068935140635
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : ((2 : ℝ) : ℝ) = (2 * (1 : ℝ))) :
    ((0 : ℝ) : ℝ) < (2 : ℝ) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound13165784419472399146 (z0 z1 : ℝ)
    (h0 : ((1280 * z0) : ℝ) < (5957 * (1 : ℝ)))
    (h1 : ((10 * (1 : ℝ)) : ℝ) ≤ z1)
    (h2 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h3 : (z1 : ℝ) < z0) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound937980148737371730 (z0 z1 : ℝ)
    (h0 : ((1280 * z1) : ℝ) < (5957 * (1 : ℝ)))
    (h1 : (z0 : ℝ) = z1) :
    ((1280 * z0) : ℝ) < (5957 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound13415629301846053222 (z0 z1 z2 : ℝ)
    (h0 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h1 : ((256 * z2) : ℝ) < (833 * (1 : ℝ)))
    (h2 : (z0 : ℝ) = ((2 * z1) + z2)) :
    ((1280 * z0) : ℝ) < (5957 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14678289325516672373 (z0 z1 : ℝ)
    (h0 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h1 : (z0 : ℝ) = z1) :
    ((10 * z0) : ℝ) < (7 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17793059364664089148 (z0 : ℝ)
    (h0 : ((100 * z0) : ℝ) < (70 * (1 : ℝ))) :
    ((10 * z0) : ℝ) < (7 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6470329188806278439 (z0 z1 : ℝ)
    (h0 : ((512 * z1) : ℝ) < (833 * (1 : ℝ)))
    (h1 : (z0 : ℝ) = (2 * z1)) :
    ((256 * z0) : ℝ) < (833 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15886237344224761545 (z0 z1 : ℝ)
    (h0 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h1 : ((256 * z0) : ℝ) ≤ (595 * z1)) :
    ((512 * z0) : ℝ) < (833 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound10439465120294047975 (z0 z1 z2 z3 z4 z5 z6 z7 z8 : ℝ)
    (h0 : ((10 : ℝ) : ℝ) ≤ z0)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((100 * z1) : ℝ) < (70 * (1 : ℝ)))
    (h3 : ((10 : ℝ) : ℝ) = (10 * (1 : ℝ)))
    (h4 : (z2 : ℝ) = z3)
    (h5 : (z4 : ℝ) = z5)
    (h6 : (z3 : ℝ) = (6 * z0))
    (h7 : (z5 : ℝ) = (3 * z6))
    (h8 : (z7 : ℝ) = z0)
    (h9 : (z2 : ℝ) < z4)
    (h10 : (z8 : ℝ) = z7)
    (h11 : (z6 : ℝ) < (z8 + ((Nat.cast (1 : ℕ) : ℝ) * z1))) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5152687867275987453 (z0 z1 : ℝ)
    (h0 : (z0 : ℝ) < (z1 + (1 : ℝ)))
    (h1 : ((1 : ℝ) : ℝ) ≤ z1) :
    (z0 : ℝ) < (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6852362919496507473 (z0 : ℝ)
    (h0 : ((262143 * (1 : ℝ)) : ℝ) < z0)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((1 : ℝ) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1842895810395844346 (z0 z1 : ℝ)
    (h0 : ((262144 * (1 : ℝ)) : ℝ) < z1)
    (h1 : (z1 : ℝ) < (z0 + (1 : ℝ))) :
    ((262143 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound8280370309911946625 (z0 z1 : ℝ)
    (h0 : ((20 * (1 : ℝ)) : ℝ) < z1)
    (h1 : ((65536 * z1) : ℝ) < (z0 + (1048576 * (1 : ℝ)))) :
    ((262144 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3054760115552910137 (z0 z1 : ℝ)
    (h0 : ((60 * (1 : ℝ)) : ℝ) < z1)
    (h1 : (z1 : ℝ) = (3 * z0)) :
    ((20 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound13152918815401425433 (z0 z1 : ℝ)
    (h0 : ((10 * (1 : ℝ)) : ℝ) ≤ z1)
    (h1 : (z0 : ℝ) = (6 * z1)) :
    ((60 * (1 : ℝ)) : ℝ) ≤ z0 := by
  linarith

end

end OAI.Linear.SimulationPrimes

end

section

namespace OAI.Linear.TargetDigits
noncomputable section

set_option maxHeartbeats 3000000 in
theorem linearBound1499488599673080162 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 : ℝ)
    (h0 : (z0 : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (1 : ℝ))
    (h3 : (z3 : ℝ) = (3 * z1))
    (h4 : (z4 : ℝ) = z5)
    (h5 : (z5 : ℝ) = ((10 * z6) + z7))
    (h6 : (z6 : ℝ) = z2)
    (h7 : (z7 : ℝ) = (10 * z8))
    (h8 : ((594 * z2) : ℝ) ≤ (256 * z8))
    (h9 : (z4 : ℝ) ≤ z1)
    (h10 : (z9 : ℝ) < z10)
    (h11 : (z9 : ℝ) = (z3 + z11))
    (h12 : (z12 : ℝ) = (z11 + z0))
    (h13 : (z10 : ℝ) ≤ (z12 + ((Nat.cast (1 : ℕ) : ℝ) * z2))) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3713160824895058506 (z0 : ℝ)
    (h0 : ((5479423 * (1 : ℝ)) : ℝ) < z0)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3917392293747654918 (z0 z1 : ℝ)
    (h0 : ((5479424 * (1 : ℝ)) : ℝ) < z1)
    (h1 : (z1 : ℝ) = (z0 + (1 : ℝ))) :
    ((5479423 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound8128271667086897772 (z0 z1 : ℝ)
    (h0 : ((6375 * (1 : ℝ)) : ℝ) ≤ (64 * z1))
    (h1 : ((65536 * z1) : ℝ) < (z0 + (1048576 * (1 : ℝ)))) :
    ((5479424 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5838230160214779499 (z0 z1 z2 : ℝ)
    (h0 : ((6375 * (1 : ℝ)) : ℝ) ≤ (64 * z1))
    (h1 : ((0 : ℝ) : ℝ) ≤ z2)
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((6375 * (1 : ℝ)) : ℝ) ≤ (64 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound875593524144348444 (z0 z1 : ℝ)
    (h0 : ((2125 * (1 : ℝ)) : ℝ) ≤ (64 * z1))
    (h1 : (z0 : ℝ) = (3 * z1)) :
    ((6375 * (1 : ℝ)) : ℝ) ≤ (64 * z0) := by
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
theorem linearBound65085994082540919 (z0 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : (z0 : ℝ) = (10000000000 * (1 : ℝ))) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1067645308095894131 (z0 z1 : ℝ)
    (h0 : (z0 : ℝ) = (z1 + (1 : ℝ)))
    (h1 : ((1 : ℝ) : ℝ) ≤ z1) :
    (z0 : ℝ) ≤ (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound11942977075264077321 (z0 : ℝ)
    (h0 : ((5479423 * (1 : ℝ)) : ℝ) < z0)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((1 : ℝ) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound8324532173568174473 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 : ℝ)
    (h0 : ((65536 * z0) : ℝ) < (z1 + (1048576 * (1 : ℝ))))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((100 * z2) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z3 : ℝ) ≤ z1)
    (h4 : (z4 : ℝ) = z5)
    (h5 : (z6 : ℝ) = z7)
    (h6 : (z8 : ℝ) = z1)
    (h7 : (z4 : ℝ) < z9)
    (h8 : ((65536 * z6) : ℝ) < (z5 + (1048576 * (1 : ℝ))))
    (h9 : ((65536 * z8) : ℝ) < (z7 + (1048576 * (1 : ℝ))))
    (h10 : ((65536 * z10) : ℝ) < (z3 + (1048576 * (1 : ℝ))))
    (h11 : (z11 : ℝ) = (z0 + z10))
    (h12 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z7)
    (h13 : (z9 : ℝ) ≤ (z11 + ((Nat.cast (1 : ℕ) : ℝ) * z2))) :
    False := by
  simp only [Nat.cast_one] at *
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
theorem linearBound16560473636135439509 (z0 : ℝ)
    (h0 : ((2814749762602891652104191 * (1 : ℝ)) : ℝ) < z0)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((1 : ℝ) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5246783460159615825 (z0 z1 : ℝ)
    (h0 : ((2814749762602891652104192 * (1 : ℝ)) : ℝ) < z1)
    (h1 : (z1 : ℝ) = (z0 + (1 : ℝ))) :
    ((2814749762602891652104191 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound16512790459452012654 (z0 z1 : ℝ)
    (h0 : ((42949672891279474688 * (1 : ℝ)) : ℝ) < z1)
    (h1 : ((65536 * z1) : ℝ) < (z0 + (1048576 * (1 : ℝ)))) :
    ((2814749762602891652104192 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1817558996856708669 (z0 z1 : ℝ)
    (h0 : ((655359998951424 * (1 : ℝ)) : ℝ) < z1)
    (h1 : ((65536 * z1) : ℝ) < (z0 + (1048576 * (1 : ℝ)))) :
    ((42949672891279474688 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3570190404458065528 (z0 z1 : ℝ)
    (h0 : ((10000000000 * (1 : ℝ)) : ℝ) ≤ z1)
    (h1 : ((65536 * z1) : ℝ) < (z0 + (1048576 * (1 : ℝ)))) :
    ((655359998951424 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14831586580399508610 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 : ℝ)
    (h0 : (z0 : ℝ) ≤ (z1 + ((Nat.cast (1 : ℕ) : ℝ) * z2)))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((100 * z2) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z3 : ℝ) ≤ z4)
    (h4 : (z4 : ℝ) ≤ z5)
    (h5 : (z6 : ℝ) = z7)
    (h6 : (z8 : ℝ) = z5)
    (h7 : (z6 : ℝ) < z9)
    (h8 : ((65536 * z8) : ℝ) < (z7 + (1048576 * (1 : ℝ))))
    (h9 : ((65536 * z10) : ℝ) < (z3 + (1048576 * (1 : ℝ))))
    (h10 : ((65536 * z11) : ℝ) < (z4 + (1048576 * (1 : ℝ))))
    (h11 : ((65536 * z12) : ℝ) < (z5 + (1048576 * (1 : ℝ))))
    (h12 : (z1 : ℝ) = (z12 + z11))
    (h13 : (z13 : ℝ) = (z10 + z0))
    (h14 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z7)
    (h15 : (z9 : ℝ) ≤ (z13 + ((Nat.cast (1 : ℕ) : ℝ) * z2))) :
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
theorem linearBound6993790565203437267 (z0 : ℝ)
    (h0 : ((1954304 * (1 : ℝ)) : ℝ) < z0)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((1 : ℝ) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3430125991414802197 (z0 z1 : ℝ)
    (h0 : ((5865 * (1 : ℝ)) : ℝ) < (128 * z1))
    (h1 : ((65536 * z1) : ℝ) < (z0 + (1048576 * (1 : ℝ)))) :
    ((1954304 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound16379250029558036636 (z0 z1 z2 : ℝ)
    (h0 : ((5865 * (1 : ℝ)) : ℝ) < (256 * z1))
    (h1 : ((5865 * (1 : ℝ)) : ℝ) < (256 * z2))
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((5865 * (1 : ℝ)) : ℝ) < (128 * z0) := by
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
theorem linearBound8137181481580703720 (z0 : ℝ)
    (h0 : ((42949672891279474687 * (1 : ℝ)) : ℝ) < z0)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14334340617147332953 (z0 z1 : ℝ)
    (h0 : ((42949672891279474688 * (1 : ℝ)) : ℝ) < z1)
    (h1 : (z1 : ℝ) = (z0 + (1 : ℝ))) :
    ((42949672891279474687 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound4230131424215383302 (z0 : ℝ)
    (h0 : ((42949672891279474687 * (1 : ℝ)) : ℝ) < z0)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((1 : ℝ) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6291222451538495537 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 : ℝ)
    (h0 : (z0 : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((100 * z2) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z3 : ℝ) ≤ z4)
    (h4 : (z4 : ℝ) ≤ z5)
    (h5 : (z3 : ℝ) = (10000000000 * (1 : ℝ)))
    (h6 : (z6 : ℝ) = z5)
    (h7 : (z7 : ℝ) = z8)
    (h8 : (z9 : ℝ) = (2 * z10))
    (h9 : (z11 : ℝ) = (z6 + z12))
    (h10 : ((65536 * z13) : ℝ) < (z4 + (1048576 * (1 : ℝ))))
    (h11 : ((65536 * z10) : ℝ) < (z5 + (1048576 * (1 : ℝ))))
    (h12 : (z14 : ℝ) = (z10 + z13))
    (h13 : (z8 : ℝ) = (z9 + z12))
    (h14 : (z1 : ℝ) ≤ (z14 + ((Nat.cast (1 : ℕ) : ℝ) * z2)))
    (h15 : (z15 : ℝ) = (z0 + z7))
    (h16 : (z11 : ℝ) ≤ (z15 + ((Nat.cast (1 : ℕ) : ℝ) * z2))) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1758726008953809136 (z0 z1 z2 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) ≤ z2)
    (h2 : ((z1 + (20 * z2)) : ℝ) < z0) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5811928107307658890 (z0 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ (1 : ℝ))
    (h1 : ((69 * (1 : ℝ)) : ℝ) < (100 * z0)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound659475876085337279 (z0 : ℝ)
    (h0 : ((1954305 * (1 : ℝ)) : ℝ) < z0)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((1048576 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound18061867196657910458 (z0 z1 : ℝ)
    (h0 : ((1954304 * (1 : ℝ)) : ℝ) < z1)
    (h1 : (z0 : ℝ) = (z1 + (1 : ℝ))) :
    ((1954305 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17008519791655624348 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 : ℝ)
    (h0 : ((100 * z1) : ℝ) < (70 * (1 : ℝ)))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (0 : ℝ))
    (h3 : (z3 : ℝ) ≤ z4)
    (h4 : (z5 : ℝ) = z6)
    (h5 : (z7 : ℝ) = z0)
    (h6 : (z8 : ℝ) = z4)
    (h7 : (z2 : ℝ) ≤ z9)
    (h8 : (z5 : ℝ) < z10)
    (h9 : (z10 : ℝ) = (z11 + z7))
    (h10 : (z12 : ℝ) = (z8 + z9))
    (h11 : ((65536 * z13) : ℝ) < (z3 + (1048576 * (1 : ℝ))))
    (h12 : ((65536 * z12) : ℝ) < (z6 + (1048576 * (1 : ℝ))))
    (h13 : ((65536 * z14) : ℝ) < (z4 + (1048576 * (1 : ℝ))))
    (h14 : (z15 : ℝ) = (z14 + z13))
    (h15 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z6)
    (h16 : (z11 : ℝ) ≤ (z15 + ((Nat.cast (1 : ℕ) : ℝ) * z1))) :
    ((0 : ℝ) : ℝ) < z0 := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14461443220003268532 (z0 z1 z2 : ℝ)
    (h0 : ((10000000000 * (1 : ℝ)) : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) ≤ z2)
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((10000000000 * (1 : ℝ)) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound13537241560423904021 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 : ℝ)
    (h0 : (z2 : ℝ) ≤ z3)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (0 : ℝ))
    (h3 : ((100 * z4) : ℝ) < (70 * (1 : ℝ)))
    (h4 : (z5 : ℝ) ≤ z6)
    (h5 : (z7 : ℝ) = z0)
    (h6 : (z8 : ℝ) = z1)
    (h7 : (z9 : ℝ) = z6)
    (h8 : (z7 : ℝ) < z10)
    (h9 : (z10 : ℝ) = (z11 + z8))
    (h10 : (z12 : ℝ) = (z9 + z3))
    (h11 : ((65536 * z13) : ℝ) < (z5 + (1048576 * (1 : ℝ))))
    (h12 : ((65536 * z12) : ℝ) < (z0 + (1048576 * (1 : ℝ))))
    (h13 : ((65536 * z14) : ℝ) < (z6 + (1048576 * (1 : ℝ))))
    (h14 : (z15 : ℝ) = (z14 + z13))
    (h15 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z0)
    (h16 : (z11 : ℝ) ≤ (z15 + ((Nat.cast (1 : ℕ) : ℝ) * z4))) :
    (z0 : ℝ) ≤ (2 * z1) := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound4131944681008756180 (z0 z1 z2 z3 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ z0)
    (h1 : (z1 : ℝ) = z0)
    (h2 : (z2 : ℝ) = z3)
    (h3 : ((256 * z0) : ℝ) < z3)
    (h4 : (z2 : ℝ) ≤ z1) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17066125740806413985 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ)
    (h0 : (z3 : ℝ) ≤ z4)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((100 * z1) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z4 : ℝ) ≤ z5)
    (h4 : (z3 : ℝ) = (10000000000 * (1 : ℝ)))
    (h5 : (z6 : ℝ) = z5)
    (h6 : (z7 : ℝ) = (2 * z8))
    (h7 : (z2 : ℝ) = (z6 + z9))
    (h8 : ((65536 * z8) : ℝ) < (z5 + (1048576 * (1 : ℝ))))
    (h9 : (z0 : ℝ) = (z7 + z9)) :
    ((z0 + (8 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound10837235886753204393 (z0 z1 z2 : ℝ)
    (h0 : (z2 : ℝ) = (z1 + z0))
    (h1 : ((2 * z0) : ℝ) < z2) :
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
theorem linearBound10244075481762001975 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : (z3 : ℝ) = (0 : ℝ))
    (h2 : ((100 * z1) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z4 : ℝ) = z5)
    (h4 : (z6 : ℝ) = z7)
    (h5 : (z0 : ℝ) = z8)
    (h6 : (z3 : ℝ) ≤ z9)
    (h7 : (z4 : ℝ) < z10)
    (h8 : (z11 : ℝ) = (z6 + z9))
    (h9 : ((65536 * z11) : ℝ) < (z5 + (1048576 * (1 : ℝ))))
    (h10 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z12)
    (h11 : (z10 : ℝ) < (z2 + ((Nat.cast (1 : ℕ) : ℝ) * z1)))
    (h12 : ((256 * z12) : ℝ) < z7)
    (h13 : ((256 * z8) : ℝ) < z5) :
    ((z0 + ((Nat.cast (1 : ℕ) : ℝ) * z1)) : ℝ) < z2 := by
  simp only [Nat.cast_one] at *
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
theorem linearBound10569073033453427164 (z0 z1 : ℝ)
    (h0 : ((5865 * (1 : ℝ)) : ℝ) < (256 * z1))
    (h1 : (z0 : ℝ) = (2 * z1)) :
    ((5865 * (1 : ℝ)) : ℝ) < (128 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound16413960987493410544 (z0 z1 z2 z3 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z2)
    (h1 : (z0 : ℝ) = (z3 + z1))
    (h2 : (z1 : ℝ) = (z3 + z2)) :
    (z0 : ℝ) < (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14840920871692910485 (z0 z1 z2 z3 z4 z5 z6 z7 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : ((100 * z1) : ℝ) < (70 * (1 : ℝ)))
    (h2 : (z3 : ℝ) = z4)
    (h3 : ((65536 * z5) : ℝ) < (z4 + (1048576 * (1 : ℝ))))
    (h4 : (z2 : ℝ) = (z3 + z6))
    (h5 : (z0 : ℝ) = (z5 + z6))
    (h6 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z7)
    (h7 : ((256 * z7) : ℝ) < z4) :
    ((z0 + (8 * z1)) : ℝ) < z2 := by
  linarith

end

end OAI.Linear.TargetDigits

end
