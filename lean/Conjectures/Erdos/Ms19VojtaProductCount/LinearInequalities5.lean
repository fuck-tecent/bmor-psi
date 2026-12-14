import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith

/-
Linear consequences for the logarithmic estimates. The hypotheses are
kept as separate real inequalities and verified by rational arithmetic.
-/

section

namespace OAI.Linear.TransportSchedule
noncomputable section

set_option maxHeartbeats 3000000 in
theorem linearBound5603766665931033205 (z0 : ℝ)
    (h0 : ((8000000 * (1 : ℝ)) : ℝ) ≤ z0)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z0 : ℝ) ≤ (0 : ℝ)) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound11995605198834154281 (z0 z1 : ℝ)
    (h0 : ((1000000 * (1 : ℝ)) : ℝ) ≤ z1)
    (h1 : (z0 : ℝ) = (8 * z1)) :
    ((8000000 * (1 : ℝ)) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound4346466899186143032 (z0 z1 : ℝ)
    (h0 : (z1 : ℝ) ≤ (1 : ℝ))
    (h1 : (z1 : ℝ) = ((1 : ℝ) + z0)) :
    (z0 : ℝ) ≤ (0 : ℝ) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5791610751364669844 (z0 z1 : ℝ)
    (h0 : ((64 * z0) : ℝ) ≤ (-(1467 * (1 : ℝ))))
    (h1 : ((0 : ℝ) : ℝ) ≤ z1)
    (h2 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h3 : (z1 : ℝ) < z0) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2517964850300085761 (z0 z1 : ℝ)
    (h0 : ((1467 * (1 : ℝ)) : ℝ) ≤ (64 * z1))
    (h1 : (z0 : ℝ) = (-z1)) :
    ((64 * z0) : ℝ) ≤ (-(1467 * (1 : ℝ))) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound730543267207388117 (z0 z1 z2 : ℝ)
    (h0 : ((1275 * (1 : ℝ)) : ℝ) ≤ (64 * z1))
    (h1 : ((3 * (1 : ℝ)) : ℝ) ≤ z2)
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((1467 * (1 : ℝ)) : ℝ) ≤ (64 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound10455474177589171082 (z0 z1 : ℝ)
    (h0 : ((1275 * (1 : ℝ)) : ℝ) ≤ (64 * z1))
    (h1 : (z1 : ℝ) ≤ z0) :
    ((1275 * (1 : ℝ)) : ℝ) ≤ (64 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3321713107609161062 (z0 z1 : ℝ)
    (h0 : ((1275 * (1 : ℝ)) : ℝ) ≤ (64 * z1))
    (h1 : (z0 : ℝ) = z1) :
    ((1275 * (1 : ℝ)) : ℝ) ≤ (64 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3869292436256457105 (z0 z1 z2 : ℝ)
    (h0 : ((1 : ℝ) : ℝ) ≤ z1)
    (h1 : ((891 * (1 : ℝ)) : ℝ) ≤ (64 * z2))
    (h2 : (z0 : ℝ) = ((6 * z1) + z2)) :
    ((1275 * (1 : ℝ)) : ℝ) ≤ (64 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3328496939040613570 (z0 z1 : ℝ)
    (h0 : ((297 * (1 : ℝ)) : ℝ) ≤ (128 * z1))
    (h1 : (z0 : ℝ) = (6 * z1)) :
    ((891 * (1 : ℝ)) : ℝ) ≤ (64 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15981870790374341977 (z0 z1 : ℝ)
    (h0 : ((1 : ℝ) : ℝ) ≤ z1)
    (h1 : ((594 * z1) : ℝ) ≤ (256 * z0)) :
    ((297 * (1 : ℝ)) : ℝ) ≤ (128 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1641831491450980595 (z0 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : (z0 : ℝ) = (1000000 * (1 : ℝ))) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound8383658057840102330 (z0 z1 : ℝ)
    (h0 : ((1 : ℝ) : ℝ) ≤ z1)
    (h1 : (z0 : ℝ) = (3 * z1)) :
    ((3 * (1 : ℝ)) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound13052672441921533362 (z0 z1 : ℝ)
    (h0 : ((2 * (1 : ℝ)) : ℝ) < z1)
    (h1 : (z1 : ℝ) = ((1 : ℝ) + z0)) :
    ((1 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5006607755909897727 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 : ℝ)
    (h0 : (z0 : ℝ) < z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z2))
    (h3 : (z3 : ℝ) ≤ z4)
    (h4 : (z5 : ℝ) = (300 * z6))
    (h5 : (z7 : ℝ) = z8)
    (h6 : (z1 : ℝ) = (4 * z9))
    (h7 : (z8 : ℝ) = (10000 * z4))
    (h8 : (z10 : ℝ) = z11)
    (h9 : (z11 : ℝ) = (-(387 * z4)))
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
theorem linearBound5462465909997010747 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 : ℝ)
    (h0 : (z0 : ℝ) = (z1 + z2))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z3))
    (h3 : (z4 : ℝ) = z5)
    (h4 : (z6 : ℝ) = (280 * z7))
    (h5 : (z2 : ℝ) = (-z8))
    (h6 : (z9 : ℝ) = ((2 * z10) + z11))
    (h7 : (z10 : ℝ) = z3)
    (h8 : ((594 * z3) : ℝ) ≤ (256 * z11))
    (h9 : (z12 : ℝ) = z13)
    (h10 : (z13 : ℝ) = ((6 * z10) + z14))
    (h11 : (z14 : ℝ) = (6 * z11))
    (h12 : (z12 : ℝ) ≤ z15)
    (h13 : (z4 : ℝ) ≤ z8)
    (h14 : ((65536 * z6) : ℝ) < (z5 + (1048576 * (1 : ℝ))))
    (h15 : (z15 : ℝ) ≤ z7)
    (h16 : (z16 : ℝ) < z17)
    (h17 : (z1 : ℝ) = (z16 + z9))
    (h18 : (z17 : ℝ) ≤ z0) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound7589856164270065809 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : (z0 : ℝ) = (20 * z1)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound16697620223596852914 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 : ℝ)
    (h0 : ((65536 * z0) : ℝ) < (z1 + (1048576 * (1 : ℝ))))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z2))
    (h3 : (z3 : ℝ) ≤ z4)
    (h4 : (z1 : ℝ) ≤ z5)
    (h5 : (z6 : ℝ) = (300 * z7))
    (h6 : (z8 : ℝ) = z9)
    (h7 : (z10 : ℝ) = z11)
    (h8 : (z12 : ℝ) = z13)
    (h9 : (z9 : ℝ) = (10000 * z4))
    (h10 : (z14 : ℝ) = z15)
    (h11 : ((4 * z11) : ℝ) = z5)
    (h12 : (z13 : ℝ) = (3 * z4))
    (h13 : (z15 : ℝ) = (-(387 * z4)))
    (h14 : (z16 : ℝ) = z17)
    (h15 : (z17 : ℝ) = ((6 * z18) + z19))
    (h16 : (z18 : ℝ) = z2)
    (h17 : (z19 : ℝ) = (6 * z20))
    (h18 : ((594 * z2) : ℝ) ≤ (256 * z20))
    (h19 : (z16 : ℝ) ≤ z21)
    (h20 : (z8 : ℝ) ≤ z22)
    (h21 : (z10 : ℝ) < z12)
    (h22 : ((65536 * z6) : ℝ) < (z3 + (1048576 * (1 : ℝ))))
    (h23 : (z21 : ℝ) ≤ z7)
    (h24 : (z0 : ℝ) = (z14 + z22)) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound7974244391981943355 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 z26 : ℝ)
    (h0 : (z0 : ℝ) = (z1 + z2))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z3))
    (h3 : (z4 : ℝ) = (300 * z5))
    (h4 : (z6 : ℝ) = z7)
    (h5 : (z8 : ℝ) = z9)
    (h6 : (z10 : ℝ) = z11)
    (h7 : ((10000 * z7) : ℝ) = z0)
    (h8 : ((20 * z9) : ℝ) = z12)
    (h9 : (z11 : ℝ) = (-(387 * z13)))
    (h10 : (z12 : ℝ) = (-z13))
    (h11 : (z14 : ℝ) = z15)
    (h12 : (z2 : ℝ) = (-z16))
    (h13 : (z17 : ℝ) = z18)
    (h14 : (z18 : ℝ) = ((6 * z19) + z20))
    (h15 : (z21 : ℝ) = (-z22))
    (h16 : (z19 : ℝ) = z3)
    (h17 : (z20 : ℝ) = (6 * z23))
    (h18 : (z22 : ℝ) = ((2 * z19) + z23))
    (h19 : ((594 * z3) : ℝ) ≤ (256 * z23))
    (h20 : (z17 : ℝ) ≤ z24)
    (h21 : (z6 : ℝ) < z8)
    (h22 : (z24 : ℝ) ≤ z5)
    (h23 : (z4 : ℝ) ≤ z15)
    (h24 : (z25 : ℝ) ≤ z1)
    (h25 : (z25 : ℝ) = (z10 + z16))
    (h26 : (z26 : ℝ) = (z14 + z21))
    (h27 : ((65536 * z26) : ℝ) < ((-z9) + (1048576 * (1 : ℝ)))) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5893579633131836170 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : (z0 : ℝ) = (-z1)) :
    (z0 : ℝ) < (0 : ℝ) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14361128230050344629 (z0 z1 : ℝ)
    (h0 : (z1 : ℝ) ≤ (0 : ℝ))
    (h1 : ((20 * z0) : ℝ) = z1) :
    (z0 : ℝ) ≤ (0 : ℝ) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound16685182244674746185 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ z1)
    (h1 : (z0 : ℝ) = (-z1)) :
    (z0 : ℝ) ≤ (0 : ℝ) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14152202368039915506 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 : ℝ)
    (h0 : (z0 : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z2))
    (h3 : (z3 : ℝ) ≤ z4)
    (h4 : (z5 : ℝ) = (300 * z6))
    (h5 : (z0 : ℝ) = z7)
    (h6 : (z8 : ℝ) = z9)
    (h7 : ((20 * z7) : ℝ) = z10)
    (h8 : ((5 * z9) : ℝ) = z10)
    (h9 : (z10 : ℝ) = (-z4))
    (h10 : (z11 : ℝ) = z12)
    (h11 : (z12 : ℝ) = ((6 * z13) + z14))
    (h12 : (z13 : ℝ) = z2)
    (h13 : (z14 : ℝ) = (6 * z15))
    (h14 : ((594 * z2) : ℝ) ≤ (256 * z15))
    (h15 : (z11 : ℝ) ≤ z16)
    (h16 : ((65536 * z5) : ℝ) < (z3 + (1048576 * (1 : ℝ))))
    (h17 : (z16 : ℝ) ≤ z6)
    (h18 : (z1 : ℝ) < z8) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound16584874554917537638 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ)
    (h0 : ((594 * z0) : ℝ) ≤ (256 * z1))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z0))
    (h3 : (z2 : ℝ) = (280 * z3))
    (h4 : (z4 : ℝ) = (230 * z3))
    (h5 : (z5 : ℝ) = z0)
    (h6 : (z6 : ℝ) = z7)
    (h7 : (z7 : ℝ) = ((6 * z5) + z8))
    (h8 : (z8 : ℝ) = (6 * z1))
    (h9 : (z6 : ℝ) ≤ z9)
    (h10 : (z9 : ℝ) ≤ z3)
    (h11 : (z2 : ℝ) ≤ (z4 + (15 * z0))) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6076337917379299340 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 : ℝ)
    (h0 : (z2 : ℝ) ≤ z3)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((100 * z4) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z2 : ℝ) = z0)
    (h4 : (z5 : ℝ) = z6)
    (h5 : (z7 : ℝ) = z8)
    (h6 : (z9 : ℝ) = (-z3))
    (h7 : (z6 : ℝ) = (-z1))
    (h8 : ((10000 * z8) : ℝ) = z10)
    (h9 : (z11 : ℝ) = ((2 * z12) + z13))
    (h10 : (z12 : ℝ) = z4)
    (h11 : ((256 * z13) : ℝ) ≤ (595 * z4))
    (h12 : (z14 : ℝ) = (-z15))
    (h13 : (z16 : ℝ) ≤ z17)
    (h14 : (z5 : ℝ) < z7)
    (h15 : (z17 : ℝ) = (z18 + z9))
    (h16 : (z18 : ℝ) = (z15 + z11))
    (h17 : (z10 : ℝ) = (z16 + z14))
    (h18 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < (-z6)) :
    (z0 : ℝ) ≤ (32768 * z1) := by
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
theorem linearBound973385134368545137 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) ≤ (0 : ℝ))
    (h1 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h2 : ((404685 * (1 : ℝ)) : ℝ) < (128 * z2))
    (h3 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((z0 + (64 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17793059364664089148 (z0 : ℝ)
    (h0 : ((100 * z0) : ℝ) < (70 * (1 : ℝ))) :
    ((10 * z0) : ℝ) < (7 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound529490270518294280 (z0 z1 : ℝ)
    (h0 : ((404685 * (1 : ℝ)) : ℝ) < (128 * z1))
    (h1 : (z0 : ℝ) = z1) :
    ((404685 * (1 : ℝ)) : ℝ) < (128 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound203579694611809727 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 : ℝ)
    (h0 : (z0 : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((100 * z2) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z0 : ℝ) = z3)
    (h4 : (z1 : ℝ) = z4)
    (h5 : ((10000 * z3) : ℝ) = z5)
    (h6 : (z6 : ℝ) = (100 * z0))
    (h7 : (z7 : ℝ) = (-z8))
    (h8 : (z9 : ℝ) = (z6 + z8))
    (h9 : (z5 : ℝ) = (z10 + z7))
    (h10 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < (-z4))
    (h11 : (z9 : ℝ) ≤ (z10 + ((Nat.cast (1 : ℕ) : ℝ) * z2))) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound10096883691903520218 (z0 z1 z2 z3 z4 : ℝ)
    (h0 : (z2 : ℝ) < z3)
    (h1 : (z2 : ℝ) = z0)
    (h2 : (z3 : ℝ) = z4)
    (h3 : (z4 : ℝ) = (2 * z1)) :
    (z0 : ℝ) ≤ (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15800227721916242522 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 z26 z27 z28 z29 z30 : ℝ)
    (h0 : ((65536 * z0) : ℝ) < (z1 + (1048576 * (1 : ℝ))))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z2))
    (h3 : (z3 : ℝ) = (300 * z4))
    (h4 : (z5 : ℝ) = z6)
    (h5 : (z7 : ℝ) = z8)
    (h6 : (z9 : ℝ) = z10)
    (h7 : (z6 : ℝ) = (10000 * z11))
    (h8 : (z12 : ℝ) = z13)
    (h9 : ((2 * z8) : ℝ) = z14)
    (h10 : (z13 : ℝ) = (-(387 * z11)))
    (h11 : (z14 : ℝ) = (-z11))
    (h12 : (z15 : ℝ) = z16)
    (h13 : (z17 : ℝ) = (-z18))
    (h14 : (z19 : ℝ) = (4 * z20))
    (h15 : (z20 : ℝ) = z2)
    (h16 : (z10 : ℝ) = (-z1))
    (h17 : (z21 : ℝ) = z22)
    (h18 : (z22 : ℝ) = ((6 * z20) + z23))
    (h19 : (z24 : ℝ) = (-z20))
    (h20 : (z23 : ℝ) = (6 * z25))
    (h21 : ((594 * z2) : ℝ) ≤ (256 * z25))
    (h22 : (z21 : ℝ) ≤ z26)
    (h23 : (z5 : ℝ) ≤ z27)
    (h24 : (z7 : ℝ) < z9)
    (h25 : (z26 : ℝ) ≤ z4)
    (h26 : (z18 : ℝ) = (z26 + z19))
    (h27 : (z3 : ℝ) ≤ z16)
    (h28 : (z28 : ℝ) ≤ z29)
    (h29 : (z28 : ℝ) = (z12 + z27))
    (h30 : (z30 : ℝ) = (z15 + z24))
    (h31 : ((65536 * z30) : ℝ) < ((-z8) + (1048576 * (1 : ℝ))))
    (h32 : (z0 : ℝ) = (z17 + z29)) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3997997881571137828 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : (z0 : ℝ) = (16 * z1)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1196809415320053656 (z0 z1 : ℝ)
    (h0 : (z1 : ℝ) ≤ (0 : ℝ))
    (h1 : ((2 * z0) : ℝ) = z1) :
    (z0 : ℝ) ≤ (0 : ℝ) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2299069004850142956 (z0 z1 z2 z3 z4 z5 z6 z7 z8 : ℝ)
    (h0 : (z0 : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z0 : ℝ) = z2)
    (h3 : (z3 : ℝ) = z4)
    (h4 : (z5 : ℝ) = (2 * z1))
    (h5 : ((20 * z2) : ℝ) = z6)
    (h6 : ((2 * z4) : ℝ) = z6)
    (h7 : (z7 : ℝ) ≤ z3)
    (h8 : (z5 : ℝ) < z8)
    (h9 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < (-z2))
    (h10 : (z8 : ℝ) ≤ z7) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound11250723027693228865 (z0 : ℝ)
    (h0 : ((5 * z0) : ℝ) < (-(1345061248 * (1 : ℝ))))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((0 : ℝ) : ℝ) < (-z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5483748320352707152 (z0 z1 : ℝ)
    (h0 : ((10549251 * (1 : ℝ)) : ℝ) < (2560 * z1))
    (h1 : ((65536 * z1) : ℝ) < ((-z0) + (1048576 * (1 : ℝ)))) :
    ((5 * z0) : ℝ) < (-(1345061248 * (1 : ℝ))) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound10161285790833967479 (z0 z1 z2 : ℝ)
    (h0 : ((263925 * (1 : ℝ)) : ℝ) < (64 * z1))
    (h1 : ((-(7749 * (1 : ℝ))) : ℝ) < (2560 * z2))
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((10549251 * (1 : ℝ)) : ℝ) < (2560 * z0) := by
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
theorem linearBound6603477687538746158 (z0 z1 : ℝ)
    (h0 : ((2560 * z1) : ℝ) < (7749 * (1 : ℝ)))
    (h1 : (z0 : ℝ) = (-z1)) :
    ((-(7749 * (1 : ℝ))) : ℝ) < (2560 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1755514202776503309 (z0 z1 z2 : ℝ)
    (h0 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h1 : ((512 * z2) : ℝ) < (833 * (1 : ℝ)))
    (h2 : (z0 : ℝ) = ((2 * z1) + z2)) :
    ((2560 * z0) : ℝ) < (7749 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14678289325516672373 (z0 z1 : ℝ)
    (h0 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h1 : (z0 : ℝ) = z1) :
    ((10 * z0) : ℝ) < (7 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15886237344224761545 (z0 z1 : ℝ)
    (h0 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h1 : ((256 * z0) : ℝ) ≤ (595 * z1)) :
    ((512 * z0) : ℝ) < (833 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound12982579178514899383 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) ≤ (0 : ℝ))
    (h1 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h2 : ((10549251 * (1 : ℝ)) : ℝ) < (2560 * z2))
    (h3 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((z0 + (64 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1866001241373675910 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) = (z2 + z1))
    (h1 : (z2 : ℝ) ≤ (0 : ℝ)) :
    (z0 : ℝ) ≤ z1 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound12688590538661807386 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ)
    (h0 : ((69 * (1 : ℝ)) : ℝ) < (100 * z0))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z1 : ℝ) = (2 * z2))
    (h3 : (z3 : ℝ) = (230 * z4))
    (h4 : (z5 : ℝ) = z6)
    (h5 : (z6 : ℝ) = ((6 * z7) + z8))
    (h6 : (z7 : ℝ) = z0)
    (h7 : (z8 : ℝ) = (6 * z9))
    (h8 : ((594 * z0) : ℝ) ≤ (256 * z9))
    (h9 : (z5 : ℝ) ≤ z2)
    (h10 : (z2 : ℝ) ≤ z4)
    (h11 : (z3 : ℝ) ≤ z1) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5799291752309666259 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : ((100 * z2) : ℝ) < (70 * (1 : ℝ)))
    (h2 : (z3 : ℝ) = z1)
    (h3 : (z4 : ℝ) = z5)
    (h4 : (z6 : ℝ) = (2 * z7))
    (h5 : (z5 : ℝ) = (-z0))
    (h6 : (z8 : ℝ) = (4 * z7))
    (h7 : (z7 : ℝ) ≤ z4)
    (h8 : (z6 : ℝ) < z9)
    (h9 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < (-z5))
    (h10 : (z10 : ℝ) ≤ z3)
    (h11 : (z11 : ℝ) ≤ (z8 + (2 * z2)))
    (h12 : (z12 : ℝ) = (z10 + z11))
    (h13 : (z9 : ℝ) ≤ (z12 + ((Nat.cast (1 : ℕ) : ℝ) * z2))) :
    (z0 : ℝ) ≤ z1 := by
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
theorem linearBound6834577157715839664 (z0 z1 z2 z3 z4 z5 z6 : ℝ)
    (h0 : (z2 : ℝ) ≤ z3)
    (h1 : ((0 : ℝ) : ℝ) < z2)
    (h2 : (z0 : ℝ) = (z4 + z2))
    (h3 : (z4 : ℝ) = (z2 + z5))
    (h4 : (z5 : ℝ) = (z6 + z3))
    (h5 : (z6 : ℝ) = (z3 + z1))
    (h6 : ((8 * z3) : ℝ) < z4) :
    (z0 : ℝ) ≤ (4 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3904494635731175275 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 : ℝ)
    (h0 : (z3 : ℝ) ≤ z4)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((100 * z1) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z5 : ℝ) = z6)
    (h4 : (z0 : ℝ) = z7)
    (h5 : ((20 * z6) : ℝ) = z8)
    (h6 : ((2 * z7) : ℝ) = z8)
    (h7 : (z3 : ℝ) = (4 * z9))
    (h8 : (z5 : ℝ) ≤ z9)
    (h9 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < (-z6))
    (h10 : (z10 : ℝ) ≤ z2)
    (h11 : (z4 : ℝ) ≤ z10) :
    ((z0 + (3 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound13288209280446278968 (z0 z1 z2 : ℝ)
    (h0 : (z1 : ℝ) = (z2 + z0))
    (h1 : ((-z2) : ℝ) ≤ (0 : ℝ)) :
    (z0 : ℝ) ≤ z1 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound13024995916357564241 (z0 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z0) :
    ((-z0) : ℝ) ≤ (0 : ℝ) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound11399769780088538736 (z0 z1 z2 : ℝ)
    (h0 : (z1 : ℝ) = (z0 + z2))
    (h1 : ((-z2) : ℝ) ≤ (0 : ℝ)) :
    (z0 : ℝ) ≤ z1 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3793032877407299793 (z0 z1 z2 z3 : ℝ)
    (h0 : (z2 : ℝ) < z0)
    (h1 : ((0 : ℝ) : ℝ) < z3)
    (h2 : (z0 : ℝ) = (z1 + z3))
    (h3 : ((4 * z3) : ℝ) < z2) :
    (z0 : ℝ) ≤ (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound957656665203878051 (z0 z1 z2 z3 z4 z5 z6 z7 z8 : ℝ)
    (h0 : (z3 : ℝ) ≤ z4)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((100 * z1) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z3 : ℝ) = z5)
    (h4 : (z6 : ℝ) = z7)
    (h5 : (z2 : ℝ) = (2 * z4))
    (h6 : ((20 * z5) : ℝ) = z8)
    (h7 : ((2 * z7) : ℝ) = z8)
    (h8 : (z0 : ℝ) ≤ z6)
    (h9 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < (-z5)) :
    ((z0 + (2 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5702185591274521650 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 z26 : ℝ)
    (h0 : ((594 * z0) : ℝ) ≤ (256 * z1))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z0))
    (h3 : (z2 : ℝ) < z3)
    (h4 : (z4 : ℝ) = z5)
    (h5 : ((10000 * z2) : ℝ) = z6)
    (h6 : (z5 : ℝ) = (-z7))
    (h7 : (z8 : ℝ) = z9)
    (h8 : (z10 : ℝ) = (-z6))
    (h9 : (z11 : ℝ) = (230 * z12))
    (h10 : (z9 : ℝ) = (-z13))
    (h11 : (z14 : ℝ) = (3 * z15))
    (h12 : (z15 : ℝ) = z0)
    (h13 : (z16 : ℝ) = z17)
    (h14 : (z17 : ℝ) = ((6 * z15) + z18))
    (h15 : (z19 : ℝ) = (-z20))
    (h16 : (z20 : ℝ) = ((4 * z15) + z21))
    (h17 : (z18 : ℝ) = (6 * z1))
    (h18 : (z21 : ℝ) = (4 * z1))
    (h19 : (z16 : ℝ) ≤ z22)
    (h20 : ((65536 * z11) : ℝ) < (z7 + (1048576 * (1 : ℝ))))
    (h21 : (z22 : ℝ) ≤ z12)
    (h22 : (z13 : ℝ) = (z22 + z14))
    (h23 : (z23 : ℝ) ≤ z24)
    (h24 : (z23 : ℝ) = (z8 + z10))
    (h25 : (z25 : ℝ) = (z24 + z19))
    (h26 : (z25 : ℝ) < z26)
    (h27 : (z26 : ℝ) ≤ z4)
    (h28 : ((18446744073709551616 * z3) : ℝ) < (1 : ℝ)) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14646021509387274456 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : (z0 : ℝ) = (8 * z1)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3865125835964532861 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : ((0 : ℝ) : ℝ) ≤ z1)
    (h2 : (z0 : ℝ) = ((1 : ℝ) + z1)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3181840651663249192 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ z1)
    (h1 : (z0 : ℝ) = (8 * z1)) :
    ((0 : ℝ) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound16756920015103455328 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : ((10000 * z0) : ℝ) = z1) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound4440228213176926285 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) < (-(206150144 * (1 : ℝ))))
    (h1 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h2 : ((0 : ℝ) : ℝ) ≤ z2)
    (h3 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((z0 + (64 * z1)) : ℝ) < z2 := by
  linarith

end

end OAI.Linear.TransportSchedule

end

section

namespace OAI.Linear.PaddedPath
noncomputable section

set_option maxHeartbeats 3000000 in
theorem linearBound17467614194003160791 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 : ℝ)
    (h0 : ((69 * (1 : ℝ)) : ℝ) < (100 * z0))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z1 : ℝ) ≤ z2)
    (h3 : (z3 : ℝ) = (300 * z4))
    (h4 : (z5 : ℝ) = z6)
    (h5 : (z6 : ℝ) = (10000 * z2))
    (h6 : (z7 : ℝ) = z8)
    (h7 : (z8 : ℝ) = (-(388 * z2)))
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
theorem linearBound16993249908602289066 (z0 z1 z2 z3 z4 z5 : ℝ)
    (h0 : (z2 : ℝ) < z3)
    (h1 : (z3 : ℝ) = (z4 + z5))
    (h2 : (z4 : ℝ) = (z1 + z0))
    (h3 : ((4 * z0) : ℝ) < z2)
    (h4 : ((4 * z5) : ℝ) < z2) :
    ((2 * z0) : ℝ) ≤ z1 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound18368545458356942336 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : ((100 * z1) : ℝ) < (70 * (1 : ℝ)))
    (h2 : (z3 : ℝ) ≤ z4)
    (h3 : (z5 : ℝ) = z6)
    (h4 : (z6 : ℝ) = (-(380 * z4)))
    (h5 : (z7 : ℝ) = z8)
    (h6 : (z8 : ℝ) = (-(388 * z4)))
    (h7 : (z2 : ℝ) = (z5 + z9))
    (h8 : (z0 : ℝ) = (z7 + z9))
    (h9 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z3) :
    ((z0 + (2 * z1)) : ℝ) < z2 := by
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

end

end OAI.Linear.PaddedPath

end

section

namespace OAI.Linear.CongruentLabels
noncomputable section

set_option maxHeartbeats 3000000 in
theorem linearBound8632035504682433242 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 : ℝ)
    (h0 : ((65536 * z0) : ℝ) < (z1 + (1048576 * (1 : ℝ))))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((100 * z2) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z3 : ℝ) ≤ z1)
    (h4 : (z1 : ℝ) ≤ z4)
    (h5 : (z3 : ℝ) = (10000000000 * (1 : ℝ)))
    (h6 : (z5 : ℝ) = z6)
    (h7 : (z7 : ℝ) = z8)
    (h8 : (z6 : ℝ) = (-(399 * z4)))
    (h9 : (z8 : ℝ) = (-(390 * z4)))
    (h10 : (z9 : ℝ) = (z5 + z10))
    (h11 : (z11 : ℝ) = (z7 + z10))
    (h12 : (z12 : ℝ) ≤ (z0 + z13))
    (h13 : (z13 : ℝ) ≤ z9)
    (h14 : (z11 : ℝ) ≤ (z12 + ((Nat.cast (1 : ℕ) : ℝ) * z2))) :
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
theorem linearBound6205510955102708597 (z0 : ℝ)
    (h0 : ((10000000000 * (1 : ℝ)) : ℝ) ≤ z0)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((1 : ℝ) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3276079736333531498 (z0 z1 z2 : ℝ)
    (h0 : (z1 : ℝ) = (z0 + z2))
    (h1 : ((0 : ℝ) : ℝ) < z2)
    (h2 : ((2 * z2) : ℝ) < z1) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound11137277642698725017 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 : ℝ)
    (h0 : ((65536 * z3) : ℝ) < (z4 + (1048576 * (1 : ℝ))))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((100 * z1) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z5 : ℝ) ≤ z4)
    (h4 : (z4 : ℝ) ≤ z6)
    (h5 : (z5 : ℝ) = (10000000000 * (1 : ℝ)))
    (h6 : (z7 : ℝ) = z8)
    (h7 : (z9 : ℝ) = z10)
    (h8 : (z11 : ℝ) = z12)
    (h9 : (z10 : ℝ) = (100000 * z6))
    (h10 : (z12 : ℝ) = (-(390 * z6)))
    (h11 : (z13 : ℝ) = (-z14))
    (h12 : (z7 : ℝ) ≤ z14)
    (h13 : (z15 : ℝ) ≤ z16)
    (h14 : ((65536 * z9) : ℝ) < (z8 + (1048576 * (1 : ℝ))))
    (h15 : (z17 : ℝ) < z18)
    (h16 : (z17 : ℝ) = (z11 + z16))
    (h17 : (z0 : ℝ) = (z15 + z13))
    (h18 : (z18 : ℝ) = (z3 + z2)) :
    ((z0 + ((Nat.cast (1 : ℕ) : ℝ) * z1)) : ℝ) < z2 := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound7605805103380283228 (z0 z1 z2 z3 : ℝ)
    (h0 : (z0 : ℝ) < z2)
    (h1 : (z2 : ℝ) = (z1 + z3))
    (h2 : ((2 * z3) : ℝ) < z0) :
    (z0 : ℝ) ≤ (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9531739079042901231 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 : ℝ)
    (h0 : ((65536 * z3) : ℝ) < (z4 + (1048576 * (1 : ℝ))))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((100 * z1) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z5 : ℝ) ≤ z4)
    (h4 : (z4 : ℝ) ≤ z6)
    (h5 : (z5 : ℝ) = (10000000000 * (1 : ℝ)))
    (h6 : (z7 : ℝ) = z8)
    (h7 : (z9 : ℝ) = z10)
    (h8 : (z11 : ℝ) = z12)
    (h9 : (z10 : ℝ) = (100000 * z6))
    (h10 : (z12 : ℝ) = (-(390 * z6)))
    (h11 : (z13 : ℝ) = (-z14))
    (h12 : (z7 : ℝ) ≤ z14)
    (h13 : (z15 : ℝ) ≤ z16)
    (h14 : ((65536 * z9) : ℝ) < (z8 + (1048576 * (1 : ℝ))))
    (h15 : (z2 : ℝ) = (z11 + z16))
    (h16 : (z17 : ℝ) = (z15 + z13))
    (h17 : (z0 : ℝ) = (z3 + z17)) :
    ((z0 + ((Nat.cast (1 : ℕ) : ℝ) * z1)) : ℝ) < z2 := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound7126000071718648335 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ)
    (h0 : (z0 : ℝ) = z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((100 * z2) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z3 : ℝ) ≤ z4)
    (h4 : (z3 : ℝ) = (10000000000 * (1 : ℝ)))
    (h5 : (z5 : ℝ) = z6)
    (h6 : (z6 : ℝ) = (100000 * z4))
    (h7 : (z1 : ℝ) = z7)
    (h8 : (z7 : ℝ) = (1000 * z4))
    (h9 : (z5 : ℝ) ≤ z8)
    (h10 : (z9 : ℝ) < (z0 + ((Nat.cast (1 : ℕ) : ℝ) * z2)))
    (h11 : (z8 : ℝ) ≤ (z9 + ((Nat.cast (1 : ℕ) : ℝ) * z2))) :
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
theorem linearBound10470671246197002408 (z0 : ℝ)
    (h0 : ((655359999998951424 * (1 : ℝ)) : ℝ) < z0)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((1 : ℝ) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17547235169868695498 (z0 z1 : ℝ)
    (h0 : ((10000000000000 * (1 : ℝ)) : ℝ) ≤ z1)
    (h1 : ((65536 * z1) : ℝ) < (z0 + (1048576 * (1 : ℝ)))) :
    ((655359999998951424 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6203698957379922138 (z0 z1 : ℝ)
    (h0 : ((10000000000 * (1 : ℝ)) : ℝ) ≤ z1)
    (h1 : (z0 : ℝ) = (1000 * z1)) :
    ((10000000000000 * (1 : ℝ)) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3199652458470169954 (z0 z1 z2 z3 z4 z5 : ℝ)
    (h0 : (z2 : ℝ) < z3)
    (h1 : (z3 : ℝ) = (z1 + z4))
    (h2 : (z4 : ℝ) = (2 * z5))
    (h3 : ((4 * z5) : ℝ) = z0)
    (h4 : (z0 : ℝ) < z2) :
    (z0 : ℝ) ≤ (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound12716207127454878639 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ)
    (h0 : (z2 : ℝ) ≤ z3)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (10000000000 * (1 : ℝ)))
    (h3 : (z4 : ℝ) = z5)
    (h4 : (z1 : ℝ) = z6)
    (h5 : (z5 : ℝ) = (100000 * z3))
    (h6 : (z7 : ℝ) = z8)
    (h7 : (z8 : ℝ) = (-(400 * z3)))
    (h8 : (z4 : ℝ) ≤ z0)
    (h9 : (z9 : ℝ) = (z7 + z0))
    (h10 : ((65536 * z9) : ℝ) < (z6 + (1048576 * (1 : ℝ)))) :
    (z0 : ℝ) < z1 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound16326833834436816524 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 : ℝ)
    (h0 : ((256 * z0) : ℝ) ≤ (595 * z1))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((100 * z1) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z2 : ℝ) ≤ z3)
    (h4 : (z2 : ℝ) = (10000000000 * (1 : ℝ)))
    (h5 : (z4 : ℝ) = z5)
    (h6 : (z5 : ℝ) = (100000 * z3))
    (h7 : (z6 : ℝ) = z7)
    (h8 : (z7 : ℝ) = (-(400 * z3)))
    (h9 : (z8 : ℝ) = z9)
    (h10 : (z9 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z10) + z0))
    (h11 : (z10 : ℝ) = z1)
    (h12 : (z4 : ℝ) ≤ z11)
    (h13 : (z12 : ℝ) < z8)
    (h14 : (z12 : ℝ) = (z6 + z11)) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3716096069343606290 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 : ℝ)
    (h0 : ((256 * z0) : ℝ) ≤ (406 * z1))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((100 * z1) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z2 : ℝ) ≤ z3)
    (h4 : (z2 : ℝ) = (10000000000 * (1 : ℝ)))
    (h5 : (z4 : ℝ) = z5)
    (h6 : (z5 : ℝ) = (-(399 * z3)))
    (h7 : (z6 : ℝ) = z7)
    (h8 : (z7 : ℝ) = (-(400 * z3)))
    (h9 : (z8 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z9) + z0))
    (h10 : (z9 : ℝ) = z1)
    (h11 : (z10 : ℝ) < z11)
    (h12 : (z10 : ℝ) = (z4 + z12))
    (h13 : (z13 : ℝ) = (z6 + z12))
    (h14 : (z11 : ℝ) = (z13 + z8)) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15568067854514458229 (z0 z1 z2 z3 z4 z5 z6 z7 : ℝ)
    (h0 : (z0 : ℝ) < z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (1 : ℝ))
    (h3 : (z0 : ℝ) = (4 * z1))
    (h4 : (z3 : ℝ) = z4)
    (h5 : (z4 : ℝ) = ((10 * z5) + z6))
    (h6 : (z5 : ℝ) = z2)
    (h7 : (z6 : ℝ) = (10 * z7))
    (h8 : ((594 * z2) : ℝ) ≤ (256 * z7))
    (h9 : (z3 : ℝ) ≤ z1) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound11503027563108625725 (z0 z1 : ℝ)
    (h0 : ((6553600 * z0) : ℝ) < (1048577 * (1 : ℝ)))
    (h1 : ((2125 * (1 : ℝ)) : ℝ) ≤ (64 * z1))
    (h2 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h3 : (z1 : ℝ) ≤ z0) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound8505627793830577321 (z0 z1 : ℝ)
    (h0 : ((65536 * z1) : ℝ) < (1048577 * (1 : ℝ)))
    (h1 : (z1 : ℝ) = (100 * z0)) :
    ((6553600 * z0) : ℝ) < (1048577 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound10336808629477513705 (z0 z1 : ℝ)
    (h0 : (z1 : ℝ) ≤ (1 : ℝ))
    (h1 : ((65536 * z0) : ℝ) < (z1 + (1048576 * (1 : ℝ)))) :
    ((65536 * z0) : ℝ) < (1048577 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound4797072707401097371 (z0 : ℝ)
    (h0 : ((2 : ℝ) : ℝ) ≤ (2 * (1 : ℝ)))
    (h1 : ((z0 + (1 : ℝ)) : ℝ) ≤ (2 : ℝ)) :
    (z0 : ℝ) ≤ (1 : ℝ) := by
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
theorem linearBound12740529667332280148 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ)
    (h0 : (z0 : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (1 : ℝ))
    (h3 : (z3 : ℝ) = (100 * z1))
    (h4 : (z4 : ℝ) = z5)
    (h5 : (z5 : ℝ) = ((10 * z6) + z7))
    (h6 : (z6 : ℝ) = z2)
    (h7 : (z7 : ℝ) = (10 * z8))
    (h8 : ((594 * z2) : ℝ) ≤ (256 * z8))
    (h9 : (z4 : ℝ) ≤ z1)
    (h10 : (z3 : ℝ) ≤ z9)
    (h11 : (z9 : ℝ) < z0) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17766641829327699214 (z0 z1 z2 z3 z4 z5 z6 : ℝ)
    (h0 : ((2 * z0) : ℝ) ≤ z1)
    (h1 : (z2 : ℝ) = z1)
    (h2 : (z3 : ℝ) = z0)
    (h3 : (z1 : ℝ) = (2 * z4))
    (h4 : (z2 : ℝ) < z5)
    (h5 : (z5 : ℝ) = (z3 + z6))
    (h6 : (z6 : ℝ) < z4) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound11020491002357231460 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) ≤ z2)
    (h1 : (z1 : ℝ) = (2 * z2)) :
    ((2 * z0) : ℝ) ≤ z1 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5407657805019790345 (z0 z1 z2 z3 z4 z5 z6 : ℝ)
    (h0 : (z2 : ℝ) ≤ z3)
    (h1 : (z4 : ℝ) = (0 : ℝ))
    (h2 : (z5 : ℝ) = (-z6))
    (h3 : (z6 : ℝ) ≤ z2)
    (h4 : (z1 : ℝ) = (z5 + z3))
    (h5 : (z0 : ℝ) < z4) :
    (z0 : ℝ) < z1 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5811928107307658890 (z0 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ (1 : ℝ))
    (h1 : ((69 * (1 : ℝ)) : ℝ) < (100 * z0)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound7957673351921528096 (z0 : ℝ)
    (h0 : ((10 * z0) : ℝ) < (7 * (1 : ℝ)))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    (z0 : ℝ) < (1 : ℝ) := by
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

end

end OAI.Linear.CongruentLabels

end

section

namespace OAI.Linear.SingleTargetGluing
noncomputable section

set_option maxHeartbeats 3000000 in
theorem linearBound17400626367734433714 (z0 z1 z2 z3 z4 : ℝ)
    (h0 : ((65536 * z0) : ℝ) < (z1 + (1048576 * (1 : ℝ))))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) ≤ z1)
    (h3 : (z2 : ℝ) = (10000000000 * (1 : ℝ)))
    (h4 : (z3 : ℝ) = z1)
    (h5 : (z4 : ℝ) = (3 * z0))
    (h6 : (z3 : ℝ) < z4) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound65085994082540919 (z0 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : (z0 : ℝ) = (10000000000 * (1 : ℝ))) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6094980905617418014 (z0 z1 z2 z3 z4 z5 z6 z7 : ℝ)
    (h0 : (z0 : ℝ) < z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) ≤ z3)
    (h3 : ((1 : ℝ) : ℝ) ≤ z1)
    (h4 : (z4 : ℝ) ≤ z5)
    (h5 : (z2 : ℝ) = (10000000000 * (1 : ℝ)))
    (h6 : (z6 : ℝ) = z7)
    (h7 : ((100 * z0) : ℝ) = z5)
    (h8 : (z7 : ℝ) = (z3 + z1))
    (h9 : ((65536 * z6) : ℝ) < (z4 + (1048576 * (1 : ℝ)))) :
    False := by
  linarith

end

end OAI.Linear.SingleTargetGluing

end
