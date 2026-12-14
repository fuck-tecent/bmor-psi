import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith

/-
Linear consequences for the logarithmic estimates. The hypotheses are
kept as separate real inequalities and verified by rational arithmetic.
-/

section

namespace OAI.Linear.NetworkExistence
noncomputable section

set_option maxHeartbeats 3000000 in
theorem linearBound11119451052036437675 (z0 : ℝ)
    (h0 : ((10000000000 * (1 : ℝ)) : ℝ) ≤ z0)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z0 : ℝ) ≤ (0 : ℝ)) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17940353502615703423 (z0 z1 : ℝ)
    (h0 : (z1 : ℝ) ≤ (0 : ℝ))
    (h1 : (z1 : ℝ) = (1000 * z0)) :
    (z0 : ℝ) ≤ (0 : ℝ) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound626682798165693705 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 : ℝ)
    (h0 : (z0 : ℝ) < z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (1 : ℝ))
    (h3 : (z0 : ℝ) = (214 * z3))
    (h4 : (z4 : ℝ) = (196 * z3))
    (h5 : (z5 : ℝ) = z6)
    (h6 : (z6 : ℝ) = ((10 * z7) + z8))
    (h7 : (z9 : ℝ) = ((3 * z7) + z10))
    (h8 : (z7 : ℝ) = z2)
    (h9 : (z8 : ℝ) = (10 * z11))
    (h10 : (z10 : ℝ) = (3 * z11))
    (h11 : ((594 * z2) : ℝ) ≤ (256 * z11))
    (h12 : (z5 : ℝ) ≤ z3)
    (h13 : (z1 : ℝ) = (z4 + z9)) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound65085994082540919 (z0 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : (z0 : ℝ) = (10000000000 * (1 : ℝ))) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound10988716969908162222 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : (z1 : ℝ) = (1000 * z0)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound12444285390512345427 (z0 : ℝ)
    (h0 : (z0 : ℝ) ≤ (0 : ℝ))
    (h1 : ((0 : ℝ) : ℝ) < z0) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1641831491450980595 (z0 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : (z0 : ℝ) = (1000000 * (1 : ℝ))) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15734674740680621688 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 : ℝ)
    (h0 : (z0 : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z2))
    (h3 : (z3 : ℝ) ≤ z4)
    (h4 : (z5 : ℝ) = (300 * z6))
    (h5 : (z7 : ℝ) = z8)
    (h6 : (z9 : ℝ) = (214 * z6))
    (h7 : (z8 : ℝ) = (10000 * z4))
    (h8 : (z10 : ℝ) = z11)
    (h9 : (z11 : ℝ) = (-(300 * z4)))
    (h10 : (z12 : ℝ) = z13)
    (h11 : (z13 : ℝ) = ((6 * z14) + z15))
    (h12 : (z14 : ℝ) = z2)
    (h13 : (z15 : ℝ) = (6 * z16))
    (h14 : ((594 * z2) : ℝ) ≤ (256 * z16))
    (h15 : (z12 : ℝ) ≤ z17)
    (h16 : (z7 : ℝ) ≤ z18)
    (h17 : ((65536 * z5) : ℝ) < (z3 + (1048576 * (1 : ℝ))))
    (h18 : (z17 : ℝ) ≤ z6)
    (h19 : (z19 : ℝ) < z0)
    (h20 : (z19 : ℝ) = (z10 + z18))
    (h21 : (z1 : ℝ) = (z9 + z14)) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5800696145462295688 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 : ℝ)
    (h0 : ((z0 + (9 * z1)) : ℝ) ≤ z2)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z1))
    (h3 : (z3 : ℝ) = (200 * z4))
    (h4 : (z5 : ℝ) = (-z6))
    (h5 : (z7 : ℝ) = (-z8))
    (h6 : (z9 : ℝ) = (196 * z4))
    (h7 : (z10 : ℝ) = (6 * z11))
    (h8 : (z8 : ℝ) = (5 * z4))
    (h9 : (z11 : ℝ) = z1)
    (h10 : (z12 : ℝ) ≤ z4)
    (h11 : (z6 : ℝ) = (z12 + z10))
    (h12 : (z0 : ℝ) = (z5 + z9))
    (h13 : (z2 : ℝ) = (z3 + z7)) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound4367672154917131727 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : (z0 : ℝ) = (64 * z1)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14438503545867285563 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 : ℝ)
    (h0 : ((594 * z2) : ℝ) ≤ (256 * z3))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z2))
    (h3 : (z4 : ℝ) = z5)
    (h4 : (z6 : ℝ) = z7)
    (h5 : (z8 : ℝ) = (-z9))
    (h6 : (z10 : ℝ) = (196 * z11))
    (h7 : (z12 : ℝ) = (6 * z13))
    (h8 : (z13 : ℝ) = z2)
    (h9 : (z5 : ℝ) = (-z14))
    (h10 : (z7 : ℝ) = (-z15))
    (h11 : (z14 : ℝ) = z1)
    (h12 : (z15 : ℝ) = (1000 * z0))
    (h13 : (z16 : ℝ) = z17)
    (h14 : (z17 : ℝ) = ((6 * z13) + z18))
    (h15 : (z18 : ℝ) = (6 * z3))
    (h16 : (z16 : ℝ) ≤ z19)
    (h17 : (z4 : ℝ) < z6)
    (h18 : (z19 : ℝ) ≤ z11)
    (h19 : (z9 : ℝ) = (z19 + z12))
    (h20 : (z20 : ℝ) = (z8 + z10))
    (h21 : ((65536 * z20) : ℝ) < (z0 + (1048576 * (1 : ℝ)))) :
    ((512 * z0) : ℝ) ≤ z1 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound16176656199491834439 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ z1)
    (h1 : (z0 : ℝ) = (64 * z1)) :
    ((0 : ℝ) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound12540573200074310253 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 : ℝ)
    (h0 : (z0 : ℝ) < z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (1 : ℝ))
    (h3 : (z1 : ℝ) = (4 * z3))
    (h4 : (z4 : ℝ) = (196 * z5))
    (h5 : (z6 : ℝ) = z7)
    (h6 : (z7 : ℝ) = ((10 * z8) + z9))
    (h7 : (z10 : ℝ) = ((3 * z8) + z11))
    (h8 : (z8 : ℝ) = z2)
    (h9 : (z9 : ℝ) = (10 * z12))
    (h10 : (z11 : ℝ) = (3 * z12))
    (h11 : ((594 * z2) : ℝ) ≤ (256 * z12))
    (h12 : (z6 : ℝ) ≤ z5)
    (h13 : (z3 : ℝ) ≤ z5)
    (h14 : (z0 : ℝ) = (z4 + z10)) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2570686530385090907 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : (z0 : ℝ) = (1000 * z1)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound8172465565358189764 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 : ℝ)
    (h0 : (z0 : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (1 : ℝ))
    (h3 : (z3 : ℝ) = (200 * z1))
    (h4 : (z4 : ℝ) = (3 * z0))
    (h5 : (z5 : ℝ) = (196 * z1))
    (h6 : (z6 : ℝ) = (2 * z7))
    (h7 : (z8 : ℝ) = ((3 * z7) + z9))
    (h8 : (z7 : ℝ) = z2)
    (h9 : (z9 : ℝ) = (3 * z10))
    (h10 : ((594 * z2) : ℝ) ≤ (256 * z10))
    (h11 : (z11 : ℝ) = z12)
    (h12 : (z12 : ℝ) = ((10 * z7) + z13))
    (h13 : (z13 : ℝ) = (10 * z10))
    (h14 : (z11 : ℝ) ≤ z1)
    (h15 : (z14 : ℝ) = (z15 + z16))
    (h16 : (z3 : ℝ) < z14)
    (h17 : (z15 : ℝ) = (z4 + z6))
    (h18 : (z16 : ℝ) = (z5 + z8)) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound13384330309788224587 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 : ℝ)
    (h0 : (z0 : ℝ) < z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (1 : ℝ))
    (h3 : (z1 : ℝ) = (8 * z3))
    (h4 : (z4 : ℝ) = (196 * z5))
    (h5 : (z3 : ℝ) = (8 * z5))
    (h6 : (z6 : ℝ) = z7)
    (h7 : (z7 : ℝ) = ((10 * z8) + z9))
    (h8 : (z10 : ℝ) = ((3 * z8) + z11))
    (h9 : (z8 : ℝ) = z2)
    (h10 : (z9 : ℝ) = (10 * z12))
    (h11 : (z11 : ℝ) = (3 * z12))
    (h12 : ((594 * z2) : ℝ) ≤ (256 * z12))
    (h13 : (z6 : ℝ) ≤ z5)
    (h14 : (z0 : ℝ) = (z4 + z10)) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15332658453110185610 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 : ℝ)
    (h0 : (z0 : ℝ) = (z1 + z2))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z3))
    (h3 : (z4 : ℝ) ≤ z5)
    (h4 : (z6 : ℝ) = (300 * z7))
    (h5 : (z8 : ℝ) = z9)
    (h6 : (z9 : ℝ) = (-(300 * z5)))
    (h7 : (z10 : ℝ) = z11)
    (h8 : (z11 : ℝ) = ((6 * z2) + z12))
    (h9 : (z2 : ℝ) = z3)
    (h10 : (z12 : ℝ) = (6 * z13))
    (h11 : ((594 * z3) : ℝ) ≤ (256 * z13))
    (h12 : (z10 : ℝ) ≤ z14)
    (h13 : ((65536 * z6) : ℝ) < (z4 + (1048576 * (1 : ℝ))))
    (h14 : (z14 : ℝ) ≤ z7)
    (h15 : (z15 : ℝ) < z16)
    (h16 : (z16 : ℝ) ≤ z0)
    (h17 : (z1 : ℝ) = (z8 + z15)) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound283593485945083358 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 : ℝ)
    (h0 : (z0 : ℝ) < z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (1 : ℝ))
    (h3 : (z3 : ℝ) = (214 * z4))
    (h4 : (z1 : ℝ) = (8 * z5))
    (h5 : (z5 : ℝ) = (8 * z4))
    (h6 : (z6 : ℝ) = z7)
    (h7 : (z7 : ℝ) = ((10 * z8) + z9))
    (h8 : (z8 : ℝ) = z2)
    (h9 : (z9 : ℝ) = (10 * z10))
    (h10 : ((594 * z2) : ℝ) ≤ (256 * z10))
    (h11 : (z6 : ℝ) ≤ z4)
    (h12 : (z3 : ℝ) ≤ z0) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound12664907978058992392 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 : ℝ)
    (h0 : (z0 : ℝ) < z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (1 : ℝ))
    (h3 : (z3 : ℝ) = (214 * z4))
    (h4 : (z1 : ℝ) = (4 * z5))
    (h5 : (z6 : ℝ) = z7)
    (h6 : (z7 : ℝ) = ((6 * z8) + z9))
    (h7 : (z8 : ℝ) = z2)
    (h8 : (z9 : ℝ) = (6 * z10))
    (h9 : ((594 * z2) : ℝ) ≤ (256 * z10))
    (h10 : (z6 : ℝ) ≤ z5)
    (h11 : (z5 : ℝ) ≤ z4)
    (h12 : (z3 : ℝ) ≤ z0) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2570968695087656089 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 : ℝ)
    (h0 : (z0 : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (1 : ℝ))
    (h3 : (z3 : ℝ) = (214 * z4))
    (h4 : (z5 : ℝ) = (20 * z4))
    (h5 : (z6 : ℝ) = (200 * z4))
    (h6 : (z7 : ℝ) = (3 * z8))
    (h7 : (z9 : ℝ) = (2 * z10))
    (h8 : (z10 : ℝ) = z2)
    (h9 : (z11 : ℝ) = z12)
    (h10 : (z12 : ℝ) = ((6 * z10) + z13))
    (h11 : (z13 : ℝ) = (6 * z14))
    (h12 : ((594 * z2) : ℝ) ≤ (256 * z14))
    (h13 : (z11 : ℝ) ≤ z8)
    (h14 : (z8 : ℝ) ≤ z4)
    (h15 : (z15 : ℝ) = (z16 + z0))
    (h16 : (z16 : ℝ) = (z7 + z9))
    (h17 : (z1 : ℝ) = (z3 + z10))
    (h18 : (z17 : ℝ) < z15)
    (h19 : (z17 : ℝ) = (z5 + z6)) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9732538336766292052 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ z1)
    (h1 : (z0 : ℝ) = (4 * z1)) :
    ((0 : ℝ) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound10290299188459797318 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ)
    (h0 : ((100 * z0) : ℝ) < (70 * (1 : ℝ)))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z1 : ℝ) = z2)
    (h3 : (z3 : ℝ) = z4)
    (h4 : (z4 : ℝ) = (-z5))
    (h5 : (z2 : ℝ) = (-z6))
    (h6 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < (-z7))
    (h7 : ((256 * (-z7)) : ℝ) < z8)
    (h8 : ((256 * z8) : ℝ) < (-z2))
    (h9 : ((2 * z6) : ℝ) < z5)
    (h10 : (z9 : ℝ) ≤ z3)
    (h11 : (z1 : ℝ) ≤ (z9 + (2 * z0))) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound7329041969461248348 (z0 : ℝ)
    (h0 : (z0 : ℝ) < (-(8860928 * (1 : ℝ))))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((0 : ℝ) : ℝ) < (-z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound8805771275979148354 (z0 z1 : ℝ)
    (h0 : ((8860928 * (1 : ℝ)) : ℝ) < z1)
    (h1 : (z0 : ℝ) = (-z1)) :
    (z0 : ℝ) < (-(8860928 * (1 : ℝ))) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound7536735272215587114 (z0 z1 : ℝ)
    (h0 : ((38709 * (1 : ℝ)) : ℝ) < (256 * z1))
    (h1 : ((65536 * z1) : ℝ) < (z0 + (1048576 * (1 : ℝ)))) :
    ((8860928 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound46081497115781007 (z0 z1 : ℝ)
    (h0 : ((3519 * (1 : ℝ)) : ℝ) < (256 * z1))
    (h1 : (z0 : ℝ) = (11 * z1)) :
    ((38709 * (1 : ℝ)) : ℝ) < (256 * z0) := by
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
theorem linearBound8227532646995269819 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) ≤ (0 : ℝ))
    (h1 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h2 : ((38709 * (1 : ℝ)) : ℝ) < (256 * z2))
    (h3 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((z0 + (64 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17793059364664089148 (z0 : ℝ)
    (h0 : ((100 * z0) : ℝ) < (70 * (1 : ℝ))) :
    ((10 * z0) : ℝ) < (7 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9908419802002390044 (z0 z1 : ℝ)
    (h0 : ((38709 * (1 : ℝ)) : ℝ) < (256 * z1))
    (h1 : (z0 : ℝ) = z1) :
    ((38709 * (1 : ℝ)) : ℝ) < (256 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound4784880614868891769 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 : ℝ)
    (h0 : ((594 * z1) : ℝ) ≤ (256 * z3))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z1))
    (h3 : (z0 : ℝ) = z4)
    (h4 : (z2 : ℝ) = (200 * z5))
    (h5 : (z4 : ℝ) = (11 * z5))
    (h6 : (z6 : ℝ) = z1)
    (h7 : (z7 : ℝ) = z8)
    (h8 : (z8 : ℝ) = ((6 * z6) + z9))
    (h9 : (z9 : ℝ) = (6 * z3))
    (h10 : (z7 : ℝ) ≤ z10)
    (h11 : (z10 : ℝ) ≤ z5) :
    ((z0 + (8 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound13398597774155487027 (z0 : ℝ)
    (h0 : (z0 : ℝ) < (-(189033728 * (1 : ℝ))))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((0 : ℝ) : ℝ) < (-z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2840645910757134629 (z0 z1 : ℝ)
    (h0 : ((742509 * (1 : ℝ)) : ℝ) < (256 * z1))
    (h1 : ((65536 * z1) : ℝ) < ((-z0) + (1048576 * (1 : ℝ)))) :
    (z0 : ℝ) < (-(189033728 * (1 : ℝ))) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9034222268980410188 (z0 z1 z2 : ℝ)
    (h0 : ((38709 * (1 : ℝ)) : ℝ) < (256 * z1))
    (h1 : ((87975 * (1 : ℝ)) : ℝ) < (32 * z2))
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((742509 * (1 : ℝ)) : ℝ) < (256 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound11118089058662981798 (z0 z1 : ℝ)
    (h0 : ((3519 * (1 : ℝ)) : ℝ) < (256 * z1))
    (h1 : (z0 : ℝ) = (200 * z1)) :
    ((87975 * (1 : ℝ)) : ℝ) < (32 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5893579633131836170 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : (z0 : ℝ) = (-z1)) :
    (z0 : ℝ) < (0 : ℝ) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14455131127518429161 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 : ℝ)
    (h0 : (z3 : ℝ) ≤ z4)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z1))
    (h3 : (z5 : ℝ) = z6)
    (h4 : (z6 : ℝ) = (11 * z7))
    (h5 : (z8 : ℝ) = z1)
    (h6 : (z3 : ℝ) = z9)
    (h7 : (z9 : ℝ) = ((6 * z8) + z10))
    (h8 : (z10 : ℝ) = (6 * z11))
    (h9 : ((594 * z1) : ℝ) ≤ (256 * z11))
    (h10 : (z4 : ℝ) ≤ z7)
    (h11 : (z2 : ℝ) = (z5 + z0)) :
    ((z0 + (8 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14285146427812659318 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 : ℝ)
    (h0 : (z3 : ℝ) ≤ z4)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z1))
    (h3 : (z5 : ℝ) = (200 * z6))
    (h4 : (z7 : ℝ) = (11 * z6))
    (h5 : (z2 : ℝ) = (220 * z6))
    (h6 : (z8 : ℝ) = z1)
    (h7 : (z3 : ℝ) = z9)
    (h8 : (z9 : ℝ) = ((6 * z8) + z10))
    (h9 : (z10 : ℝ) = (6 * z11))
    (h10 : ((594 * z1) : ℝ) ≤ (256 * z11))
    (h11 : (z4 : ℝ) ≤ z6)
    (h12 : (z0 : ℝ) = (z5 + z7)) :
    ((z0 + ((Nat.cast (1 : ℕ) : ℝ) * z1)) : ℝ) < z2 := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound12729125376563957177 (z0 z1 z2 : ℝ)
    (h0 : (z2 : ℝ) ≤ (2 * z1))
    (h1 : (z2 : ℝ) = (z0 + z1)) :
    (z0 : ℝ) ≤ z1 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3872293580740823062 (z0 z1 z2 z3 z4 : ℝ)
    (h0 : (z0 : ℝ) < z2)
    (h1 : (z2 : ℝ) = (z3 + z1))
    (h2 : (z3 : ℝ) = (z1 + z4))
    (h3 : ((2 * z4) : ℝ) < z0) :
    (z0 : ℝ) ≤ (4 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound13786306148350024487 (z0 z1 z2 z3 z4 z5 z6 z7 z8 : ℝ)
    (h0 : ((100 * z1) : ℝ) < (70 * (1 : ℝ)))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = z3)
    (h3 : (z0 : ℝ) = z4)
    (h4 : (z4 : ℝ) = (-z5))
    (h5 : (z3 : ℝ) = (-z6))
    (h6 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < (-z7))
    (h7 : ((256 * (-z7)) : ℝ) < z8)
    (h8 : ((256 * z8) : ℝ) < (-z3))
    (h9 : ((2 * z6) : ℝ) < z5) :
    ((z0 + ((Nat.cast (1 : ℕ) : ℝ) * z1)) : ℝ) < z2 := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9273755330883404971 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 : ℝ)
    (h0 : (z0 : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z2))
    (h3 : (z0 : ℝ) = (214 * z3))
    (h4 : (z4 : ℝ) = (200 * z3))
    (h5 : (z5 : ℝ) = (11 * z3))
    (h6 : (z6 : ℝ) = (-z7))
    (h7 : (z8 : ℝ) = (6 * z9))
    (h8 : (z9 : ℝ) = z2)
    (h9 : (z10 : ℝ) = z11)
    (h10 : (z11 : ℝ) = ((6 * z9) + z12))
    (h11 : (z12 : ℝ) = (6 * z13))
    (h12 : ((594 * z2) : ℝ) ≤ (256 * z13))
    (h13 : (z10 : ℝ) ≤ z14)
    (h14 : (z14 : ℝ) ≤ z3)
    (h15 : (z7 : ℝ) = (z14 + z8))
    (h16 : (z15 : ℝ) = (z4 + z5))
    (h17 : (z16 : ℝ) = (z6 + z1))
    (h18 : (z16 : ℝ) ≤ (z15 + ((Nat.cast (1 : ℕ) : ℝ) * z2))) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound225275685910143592 (z0 z1 z2 z3 z4 z5 z6 z7 z8 : ℝ)
    (h0 : ((100 * z2) : ℝ) < (70 * (1 : ℝ)))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z3 : ℝ) = z4)
    (h3 : (z5 : ℝ) = z6)
    (h4 : (z4 : ℝ) = (-z1))
    (h5 : (z6 : ℝ) = (-z0))
    (h6 : (z3 : ℝ) < z7)
    (h7 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < (-z4))
    (h8 : (z8 : ℝ) < (z5 + ((Nat.cast (1 : ℕ) : ℝ) * z2)))
    (h9 : (z7 : ℝ) ≤ (z8 + ((Nat.cast (1 : ℕ) : ℝ) * z2))) :
    (z0 : ℝ) ≤ (2 * z1) := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9446880490499759424 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) ≤ (0 : ℝ))
    (h1 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h2 : ((742509 * (1 : ℝ)) : ℝ) < (256 * z2))
    (h3 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((z0 + (64 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound7765831755110475137 (z0 z1 z2 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : ((0 : ℝ) : ℝ) ≤ z2)
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9075517863430085567 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) = (z1 + z2))
    (h1 : ((2 * z2) : ℝ) < z0) :
    (z0 : ℝ) < (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound12268594021264373256 (z0 z1 z2 z3 : ℝ)
    (h0 : (z0 : ℝ) = (z1 + z2))
    (h1 : (z1 : ℝ) = (z2 + z3))
    (h2 : ((0 : ℝ) : ℝ) < z3) :
    (z0 : ℝ) ≤ (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound7071726387520107677 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 : ℝ)
    (h0 : ((594 * z0) : ℝ) ≤ (256 * z1))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z0))
    (h3 : (z2 : ℝ) = (300 * z3))
    (h4 : (z4 : ℝ) = (196 * z3))
    (h5 : (z5 : ℝ) = z6)
    (h6 : (z6 : ℝ) = ((6 * z7) + z8))
    (h7 : (z7 : ℝ) = z0)
    (h8 : (z8 : ℝ) = (6 * z1))
    (h9 : (z5 : ℝ) ≤ z9)
    (h10 : (z9 : ℝ) ≤ z3)
    (h11 : (z2 : ℝ) ≤ z10)
    (h12 : ((z10 + ((Nat.cast (1 : ℕ) : ℝ) * z0)) : ℝ) ≤ z4) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14097185722015934874 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : ((100 * z2) : ℝ) < (70 * (1 : ℝ)))
    (h2 : (z3 : ℝ) ≤ z0)
    (h3 : (z4 : ℝ) = (300 * z5))
    (h4 : (z6 : ℝ) = z7)
    (h5 : (z8 : ℝ) = (214 * z5))
    (h6 : (z7 : ℝ) = (10000 * z0))
    (h7 : (z9 : ℝ) = z10)
    (h8 : (z11 : ℝ) = z12)
    (h9 : (z10 : ℝ) = (1000 * z1))
    (h10 : (z12 : ℝ) = (-(220 * z0)))
    (h11 : (z13 : ℝ) = z2)
    (h12 : (z6 : ℝ) ≤ z14)
    (h13 : ((65536 * z4) : ℝ) < (z3 + (1048576 * (1 : ℝ))))
    (h14 : (z15 : ℝ) = (z11 + z14))
    (h15 : (z16 : ℝ) = (z8 + z13))
    (h16 : (z17 : ℝ) ≤ z16)
    (h17 : (z18 : ℝ) ≤ z19)
    (h18 : (z18 : ℝ) = (z15 + z20))
    (h19 : (z21 : ℝ) = (z20 + z17))
    (h20 : (z19 : ℝ) < z22)
    (h21 : (z22 : ℝ) = (z21 + z9))
    (h22 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z3) :
    ((2 * z0) : ℝ) ≤ z1 := by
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
theorem linearBound15522120295542083441 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 : ℝ)
    (h0 : (z0 : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z2))
    (h3 : (z3 : ℝ) = (300 * z1))
    (h4 : (z4 : ℝ) = (214 * z1))
    (h5 : (z5 : ℝ) = (-z6))
    (h6 : (z7 : ℝ) = (6 * z8))
    (h7 : (z8 : ℝ) = z2)
    (h8 : (z9 : ℝ) = z10)
    (h9 : (z10 : ℝ) = ((6 * z8) + z11))
    (h10 : (z11 : ℝ) = (6 * z12))
    (h11 : ((594 * z2) : ℝ) ≤ (256 * z12))
    (h12 : (z9 : ℝ) ≤ z0)
    (h13 : (z6 : ℝ) = (z0 + z7))
    (h14 : (z3 : ℝ) ≤ z13)
    (h15 : (z14 : ℝ) = (z4 + z8))
    (h16 : (z15 : ℝ) ≤ z14)
    (h17 : (z16 : ℝ) = (z5 + z15))
    (h18 : ((z13 + (4 * z2)) : ℝ) ≤ z16) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6833946109592791790 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 : ℝ)
    (h0 : ((100 * z2) : ℝ) < (70 * (1 : ℝ)))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z3 : ℝ) ≤ z0)
    (h3 : (z4 : ℝ) = z5)
    (h4 : (z6 : ℝ) = z7)
    (h5 : (z8 : ℝ) = z9)
    (h6 : (z5 : ℝ) = (-(300 * z0)))
    (h7 : (z10 : ℝ) = z11)
    (h8 : (z11 : ℝ) = (-(220 * z0)))
    (h9 : (z12 : ℝ) = z2)
    (h10 : (z7 : ℝ) = (-z1))
    (h11 : (z13 : ℝ) = (z4 + z14))
    (h12 : (z15 : ℝ) = (z10 + z14))
    (h13 : (z16 : ℝ) = (z13 + z12))
    (h14 : (z17 : ℝ) ≤ z16)
    (h15 : (z18 : ℝ) ≤ z19)
    (h16 : (z18 : ℝ) = (z15 + z20))
    (h17 : (z21 : ℝ) = (z20 + z17))
    (h18 : (z22 : ℝ) = (z6 + z19))
    (h19 : (z22 : ℝ) < z23)
    (h20 : (z23 : ℝ) = (z21 + z8))
    (h21 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z3)
    (h22 : (z9 : ℝ) < (16 * z0)) :
    ((16 * z0) : ℝ) ≤ z1 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound18052209605239802698 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 : ℝ)
    (h0 : ((594 * z2) : ℝ) ≤ (256 * z3))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z2))
    (h3 : (z4 : ℝ) = (300 * z5))
    (h4 : (z6 : ℝ) = (214 * z5))
    (h5 : (z7 : ℝ) = z2)
    (h6 : (z8 : ℝ) = z9)
    (h7 : (z9 : ℝ) = ((6 * z7) + z10))
    (h8 : (z10 : ℝ) = (6 * z3))
    (h9 : (z8 : ℝ) ≤ z11)
    (h10 : (z11 : ℝ) ≤ z5)
    (h11 : (z4 : ℝ) ≤ z1)
    (h12 : (z12 : ℝ) = (z6 + z7))
    (h13 : (z0 : ℝ) ≤ z12) :
    (z0 : ℝ) < (z1 + (4 * z2)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3141435389721825612 (z0 : ℝ)
    (h0 : (z0 : ℝ) < (0 : ℝ))
    (h1 : ((0 : ℝ) : ℝ) ≤ z0) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound8740366688429235663 (z0 z1 : ℝ)
    (h0 : ((2125 * (1 : ℝ)) : ℝ) ≤ (64 * z0))
    (h1 : (z1 : ℝ) < (2 * (1 : ℝ)))
    (h2 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h3 : (z1 : ℝ) = (7 * z0)) :
    False := by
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
theorem linearBound18038122448889660772 (z0 z1 : ℝ)
    (h0 : ((-(2 * (1 : ℝ))) : ℝ) < z1)
    (h1 : (z1 : ℝ) = (-z0)) :
    (z0 : ℝ) < (2 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound8585563423349147267 (z0 z1 : ℝ)
    (h0 : (z1 : ℝ) ≤ (2 * (1 : ℝ)))
    (h1 : (z0 : ℝ) = (-z1)) :
    ((-(2 * (1 : ℝ))) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6302690851589809569 (z0 z1 : ℝ)
    (h0 : (z1 : ℝ) ≤ (1 : ℝ))
    (h1 : (z0 : ℝ) = (2 * z1)) :
    (z0 : ℝ) ≤ (2 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1826999658559112468 (z0 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : ((4 * z0) : ℝ) = (1 : ℝ)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3079312065934641182 (z0 z1 z2 z3 z4 z5 z6 z7 z8 : ℝ)
    (h0 : (z0 : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (1 : ℝ))
    (h3 : (z3 : ℝ) = (8 * z1))
    (h4 : (z4 : ℝ) = z5)
    (h5 : (z5 : ℝ) = ((10 * z6) + z7))
    (h6 : (z6 : ℝ) = z2)
    (h7 : (z7 : ℝ) = (10 * z8))
    (h8 : ((594 * z2) : ℝ) ≤ (256 * z8))
    (h9 : (z4 : ℝ) ≤ z1)
    (h10 : (z3 : ℝ) < z0) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9382694672602941223 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 : ℝ)
    (h0 : (z0 : ℝ) < z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (1 : ℝ))
    (h3 : (z0 : ℝ) = (8 * z3))
    (h4 : (z1 : ℝ) = z4)
    (h5 : (z4 : ℝ) = (-z5))
    (h6 : (z5 : ℝ) = z6)
    (h7 : (z6 : ℝ) = (-z7))
    (h8 : (z7 : ℝ) = (7 * z3))
    (h9 : (z8 : ℝ) = z9)
    (h10 : (z9 : ℝ) = ((10 * z10) + z11))
    (h11 : (z10 : ℝ) = z2)
    (h12 : (z11 : ℝ) = (10 * z12))
    (h13 : ((594 * z2) : ℝ) ≤ (256 * z12))
    (h14 : (z8 : ℝ) ≤ z3) :
    False := by
  linarith

end

end OAI.Linear.NetworkExistence

end

section

namespace OAI.Linear.Padding
noncomputable section

set_option maxHeartbeats 3000000 in
theorem linearBound6230741945039208627 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 : ℝ)
    (h0 : (z0 : ℝ) = (z1 + z2))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z3))
    (h3 : (z4 : ℝ) ≤ z5)
    (h4 : (z6 : ℝ) = (300 * z7))
    (h5 : (z8 : ℝ) = z9)
    (h6 : (z1 : ℝ) = z10)
    (h7 : (z9 : ℝ) = (-(380 * z5)))
    (h8 : (z10 : ℝ) = (-(385 * z5)))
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
theorem linearBound1641831491450980595 (z0 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : (z0 : ℝ) = (1000000 * (1 : ℝ))) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

end

end OAI.Linear.Padding

end

section

namespace OAI.Linear.ProbeScales
noncomputable section

set_option maxHeartbeats 3000000 in
theorem linearBound1278068616658494818 (z0 z1 : ℝ)
    (h0 : ((2125 * (1 : ℝ)) : ℝ) ≤ (64 * z0))
    (h1 : ((128 * z1) : ℝ) < (4255 * (1 : ℝ)))
    (h2 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h3 : (z1 : ℝ) = (4 * z0)) :
    False := by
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
theorem linearBound10170478096368087999 (z0 z1 : ℝ)
    (h0 : ((128 * z1) : ℝ) ≤ (4255 * (1 : ℝ)))
    (h1 : (z0 : ℝ) < z1) :
    ((128 * z0) : ℝ) < (4255 * (1 : ℝ)) := by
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
theorem linearBound4969951119339327213 (z0 z1 z2 z3 z4 : ℝ)
    (h0 : ((65536 * z0) : ℝ) < (z1 + (1048576 * (1 : ℝ))))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) ≤ z1)
    (h3 : (z2 : ℝ) = (10000000000 * (1 : ℝ)))
    (h4 : (z3 : ℝ) = z1)
    (h5 : (z4 : ℝ) = (4 * z0))
    (h6 : (z3 : ℝ) < z4) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14009989948293274322 (z0 z1 z2 z3 z4 : ℝ)
    (h0 : ((65536 * z0) : ℝ) < (z1 + (1048576 * (1 : ℝ))))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) ≤ z1)
    (h3 : (z2 : ℝ) = (10000000000 * (1 : ℝ)))
    (h4 : (z3 : ℝ) = z1)
    (h5 : (z4 : ℝ) = (100 * z0))
    (h6 : (z3 : ℝ) < z4) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3369662518939293212 (z0 z1 : ℝ)
    (h0 : ((128 * z0) : ℝ) < (4255 * (1 : ℝ)))
    (h1 : ((53125 * (1 : ℝ)) : ℝ) ≤ (16 * z1))
    (h2 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h3 : (z1 : ℝ) ≤ z0) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17372956783125584790 (z0 z1 : ℝ)
    (h0 : ((2125 * (1 : ℝ)) : ℝ) ≤ (64 * z1))
    (h1 : (z0 : ℝ) = (100 * z1)) :
    ((53125 * (1 : ℝ)) : ℝ) ≤ (16 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound7768837507988654411 (z0 z1 z2 z3 z4 z5 z6 : ℝ)
    (h0 : ((65536 * z0) : ℝ) < (z1 + (1048576 * (1 : ℝ))))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) ≤ z1)
    (h3 : (z2 : ℝ) = (10000000000 * (1 : ℝ)))
    (h4 : (z3 : ℝ) = z4)
    (h5 : (z5 : ℝ) = (100 * z0))
    (h6 : (z6 : ℝ) = z1)
    (h7 : (z3 : ℝ) < z5)
    (h8 : ((65536 * z6) : ℝ) < (z4 + (1048576 * (1 : ℝ)))) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5563299200705168475 (z0 z1 z2 z3 z4 z5 z6 : ℝ)
    (h0 : ((65536 * z0) : ℝ) < (z1 + (1048576 * (1 : ℝ))))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) ≤ z1)
    (h3 : (z2 : ℝ) = (10000000000 * (1 : ℝ)))
    (h4 : (z3 : ℝ) = z4)
    (h5 : (z5 : ℝ) = (100 * z0))
    (h6 : (z4 : ℝ) = z6)
    (h7 : (z1 : ℝ) ≤ z6)
    (h8 : (z3 : ℝ) < z5) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15353583798008684018 (z0 z1 z2 z3 z4 z5 z6 : ℝ)
    (h0 : (z0 : ℝ) < z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) ≤ z3)
    (h3 : (z2 : ℝ) = (10000000000 * (1 : ℝ)))
    (h4 : (z4 : ℝ) = (100 * z5))
    (h5 : (z6 : ℝ) = z3)
    (h6 : (z5 : ℝ) = z1)
    (h7 : ((65536 * z4) : ℝ) < (z0 + (1048576 * (1 : ℝ))))
    (h8 : ((65536 * z6) : ℝ) < (z1 + (1048576 * (1 : ℝ)))) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15930221647308539924 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 : ℝ)
    (h0 : (z0 : ℝ) < z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (1 : ℝ))
    (h3 : (z3 : ℝ) = (100 * z1))
    (h4 : (z4 : ℝ) = (100 * z5))
    (h5 : (z6 : ℝ) = z7)
    (h6 : (z7 : ℝ) = ((10 * z8) + z9))
    (h7 : (z8 : ℝ) = z2)
    (h8 : (z9 : ℝ) = (10 * z10))
    (h9 : ((594 * z2) : ℝ) ≤ (256 * z10))
    (h10 : (z6 : ℝ) ≤ z1)
    (h11 : (z3 : ℝ) ≤ z5)
    (h12 : (z4 : ℝ) ≤ z0) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound12676536924912890001 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 : ℝ)
    (h0 : (z0 : ℝ) = z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((100 * z2) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z3 : ℝ) ≤ z1)
    (h4 : (z4 : ℝ) = z5)
    (h5 : (z6 : ℝ) = z1)
    (h6 : (z7 : ℝ) = z8)
    (h7 : (z9 : ℝ) = (200 * z10))
    (h8 : (z8 : ℝ) = (2 * z11))
    (h9 : (z10 : ℝ) = (4 * z12))
    (h10 : (z11 : ℝ) = z13)
    (h11 : (z13 : ℝ) = z14)
    (h12 : (z15 : ℝ) < (z0 + (1 : ℝ)))
    (h13 : (z16 : ℝ) = ((5 * z17) + z18))
    (h14 : (z17 : ℝ) = z2)
    (h15 : (z18 : ℝ) = (5 * z19))
    (h16 : ((256 * z19) : ℝ) ≤ (595 * z2))
    (h17 : (z4 : ℝ) < z20)
    (h18 : ((65536 * z6) : ℝ) < (z5 + (1048576 * (1 : ℝ))))
    (h19 : ((65536 * z12) : ℝ) < (z3 + (1048576 * (1 : ℝ))))
    (h20 : (z21 : ℝ) = (z7 + z9))
    (h21 : (z20 : ℝ) = (z21 + z16))
    (h22 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z5)
    (h23 : ((10 * z14) : ℝ) < (7 * z15)) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound12607857330139094271 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : (z1 : ℝ) = (100000 * z0)) :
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
theorem linearBound17488485657117397622 (z0 z1 : ℝ)
    (h0 : ((64 * z0) : ℝ) < (9766649 * (1 : ℝ)))
    (h1 : ((1000000000000000 * (1 : ℝ)) : ℝ) ≤ z1)
    (h2 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h3 : (z1 : ℝ) ≤ z0) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound18133367941509407579 (z0 z1 : ℝ)
    (h0 : (z1 : ℝ) < (10000000000 * (1 : ℝ)))
    (h1 : ((65536 * z0) : ℝ) < (z1 + (1048576 * (1 : ℝ)))) :
    ((64 * z0) : ℝ) < (9766649 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound7817862111626150184 (z0 z1 : ℝ)
    (h0 : ((10000000000 * (1 : ℝ)) : ℝ) ≤ z1)
    (h1 : (z0 : ℝ) = (100000 * z1)) :
    ((1000000000000000 * (1 : ℝ)) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound16348552662261974487 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 : ℝ)
    (h0 : (z0 : ℝ) < z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (1 : ℝ))
    (h3 : (z3 : ℝ) = (2 * z4))
    (h4 : (z4 : ℝ) = z2)
    (h5 : (z5 : ℝ) = z6)
    (h6 : (z6 : ℝ) = ((10 * z4) + z7))
    (h7 : (z7 : ℝ) = (10 * z8))
    (h8 : ((594 * z2) : ℝ) ≤ (256 * z8))
    (h9 : (z5 : ℝ) ≤ z9)
    (h10 : (z10 : ℝ) = (z9 + z3))
    (h11 : (z0 : ℝ) = (z10 + z1)) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2905013424863439817 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : (z0 : ℝ) = (4 * z1)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound943982839063129947 (z0 z1 z2 z3 z4 z5 z6 z7 z8 : ℝ)
    (h0 : (z0 : ℝ) < z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (1 : ℝ))
    (h3 : (z3 : ℝ) = (100 * z1))
    (h4 : (z4 : ℝ) = z5)
    (h5 : (z5 : ℝ) = ((10 * z6) + z7))
    (h6 : (z6 : ℝ) = z2)
    (h7 : (z7 : ℝ) = (10 * z8))
    (h8 : ((594 * z2) : ℝ) ≤ (256 * z8))
    (h9 : (z4 : ℝ) ≤ z1)
    (h10 : (z3 : ℝ) ≤ z0) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14200035629897383742 (z0 z1 z2 z3 z4 z5 z6 : ℝ)
    (h0 : (z0 : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) ≤ z3)
    (h3 : (z4 : ℝ) ≤ z3)
    (h4 : (z1 : ℝ) < z2)
    (h5 : (z4 : ℝ) = (10000000000 * (1 : ℝ)))
    (h6 : (z5 : ℝ) = z6)
    (h7 : (z6 : ℝ) = (100000 * z3))
    (h8 : ((65536 * z5) : ℝ) < (z0 + (1048576 * (1 : ℝ)))) :
    False := by
  linarith

end

end OAI.Linear.ProbeScales

end

section

namespace OAI.Linear.LabelLifts
noncomputable section

set_option maxHeartbeats 3000000 in
theorem linearBound11698421955866307463 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 : ℝ)
    (h0 : (z0 : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z2))
    (h3 : (z3 : ℝ) = (2 * z4))
    (h4 : (z5 : ℝ) = z6)
    (h5 : (z6 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z7) + z8))
    (h6 : (z7 : ℝ) = z2)
    (h7 : ((594 * z2) : ℝ) ≤ (256 * z8))
    (h8 : (z5 : ℝ) ≤ z9)
    (h9 : (z9 : ℝ) ≤ z4)
    (h10 : (z10 : ℝ) = (z11 + z0))
    (h11 : (z12 : ℝ) < z10)
    (h12 : (z12 : ℝ) = (z3 + z1))
    (h13 : (z11 : ℝ) ≤ (z4 + ((Nat.cast (1 : ℕ) : ℝ) * z2))) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9820617760702590814 (z0 z1 z2 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < z2)
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound11399769780088538736 (z0 z1 z2 : ℝ)
    (h0 : (z1 : ℝ) = (z0 + z2))
    (h1 : ((-z2) : ℝ) ≤ (0 : ℝ)) :
    (z0 : ℝ) ≤ z1 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9749535743766883636 (z0 : ℝ)
    (h0 : ((1 : ℝ) : ℝ) ≤ z0)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((-z0) : ℝ) ≤ (0 : ℝ) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound10526659750913806611
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : ((10 : ℝ) : ℝ) = (10 * (1 : ℝ))) :
    ((0 : ℝ) : ℝ) < (10 : ℝ) := by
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
theorem linearBound9235909229353403202 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 : ℝ)
    (h0 : ((594 * z0) : ℝ) ≤ (256 * z1))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z0 : ℝ) = (1 : ℝ))
    (h3 : (z2 : ℝ) = (4 * z3))
    (h4 : (z4 : ℝ) = (2 * z3))
    (h5 : (z5 : ℝ) = z6)
    (h6 : (z6 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z7) + z1))
    (h7 : (z7 : ℝ) = z0)
    (h8 : (z5 : ℝ) ≤ z8)
    (h9 : (z8 : ℝ) ≤ z3)
    (h10 : (z9 : ℝ) = (z2 + z10))
    (h11 : (z11 : ℝ) = (z4 + z10))
    (h12 : (z9 : ℝ) ≤ z11) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1204094125359177216 (z0 z1 z2 z3 : ℝ)
    (h0 : (z2 : ℝ) < z3)
    (h1 : (z3 : ℝ) = (z0 + z1))
    (h2 : ((2 * z0) : ℝ) < z2) :
    (z0 : ℝ) < z1 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound384775790872693825 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 : ℝ)
    (h0 : ((594 * z1) : ℝ) ≤ (256 * z3))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z1 : ℝ) = (1 : ℝ))
    (h3 : (z4 : ℝ) = (12 * z5))
    (h4 : (z6 : ℝ) = (4 * z5))
    (h5 : (z7 : ℝ) = z8)
    (h6 : (z8 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z9) + z3))
    (h7 : (z9 : ℝ) = z1)
    (h8 : (z7 : ℝ) ≤ z10)
    (h9 : (z10 : ℝ) ≤ z5)
    (h10 : (z2 : ℝ) = (z4 + z11))
    (h11 : (z0 : ℝ) = (z6 + z11)) :
    ((z0 + ((Nat.cast (1 : ℕ) : ℝ) * z1)) : ℝ) < z2 := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1754643730844167916 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 : ℝ)
    (h0 : (z0 : ℝ) < z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (1 : ℝ))
    (h3 : (z3 : ℝ) = (12 * z4))
    (h4 : (z5 : ℝ) = (2 * z4))
    (h5 : (z6 : ℝ) = z7)
    (h6 : (z7 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z8) + z9))
    (h7 : (z8 : ℝ) = z2)
    (h8 : ((594 * z2) : ℝ) ≤ (256 * z9))
    (h9 : (z6 : ℝ) ≤ z10)
    (h10 : (z10 : ℝ) ≤ z4)
    (h11 : (z1 : ℝ) = (z5 + z11))
    (h12 : (z0 : ℝ) = (z3 + z11)) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

end

end OAI.Linear.LabelLifts

end
