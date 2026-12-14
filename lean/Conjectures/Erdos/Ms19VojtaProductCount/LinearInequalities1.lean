import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith

/-
Linear consequences for the logarithmic estimates. The hypotheses are
kept as separate real inequalities and verified by rational arithmetic.
-/

section

namespace OAI.Linear.FullProbeCertificate
noncomputable section

set_option maxHeartbeats 3000000 in
theorem linearBound13411018079082407452 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 : ℝ)
    (h0 : (z0 : ℝ) < z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (1 : ℝ))
    (h3 : (z0 : ℝ) = z3)
    (h4 : (z3 : ℝ) = (-z4))
    (h5 : (z5 : ℝ) = z6)
    (h6 : (z7 : ℝ) = (3 * z8))
    (h7 : (z9 : ℝ) = (2 * z8))
    (h8 : (z6 : ℝ) = (-z10))
    (h9 : (z8 : ℝ) = z2)
    (h10 : (z10 : ℝ) = (3 * z11))
    (h11 : (z11 : ℝ) = (4 * z12))
    (h12 : (z13 : ℝ) = z14)
    (h13 : (z14 : ℝ) = ((10 * z8) + z15))
    (h14 : (z15 : ℝ) = (10 * z16))
    (h15 : ((594 * z2) : ℝ) ≤ (256 * z16))
    (h16 : (z13 : ℝ) ≤ z12)
    (h17 : (z4 : ℝ) = (z12 + z9))
    (h18 : (z1 : ℝ) = (z17 + z12))
    (h19 : (z17 : ℝ) = (z5 + z7)) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2905013424863439817 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : (z0 : ℝ) = (4 * z1)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound65085994082540919 (z0 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : (z0 : ℝ) = (10000000000 * (1 : ℝ))) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound12986614336237606705 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ)
    (h0 : ((594 * z0) : ℝ) ≤ (256 * z1))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z0 : ℝ) = (1 : ℝ))
    (h3 : (z2 : ℝ) = (2 * z3))
    (h4 : (z3 : ℝ) = (4 * z4))
    (h5 : (z5 : ℝ) = z6)
    (h6 : (z6 : ℝ) = ((10 * z7) + z8))
    (h7 : (z7 : ℝ) = z0)
    (h8 : (z8 : ℝ) = (10 * z1))
    (h9 : (z5 : ℝ) ≤ z4)
    (h10 : (z2 : ℝ) < z9)
    (h11 : (z9 : ℝ) ≤ (z4 + ((Nat.cast (1 : ℕ) : ℝ) * z0))) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound8827552726796390487 (z0 z1 : ℝ)
    (h0 : (z0 : ℝ) = (z1 + (3 : ℝ)))
    (h1 : ((3 : ℝ) : ℝ) ≤ z1) :
    (z0 : ℝ) ≤ (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3405365999857680190 (z0 : ℝ)
    (h0 : ((3 : ℝ) : ℝ) ≤ (3 * (1 : ℝ)))
    (h1 : ((10000000000 * (1 : ℝ)) : ℝ) ≤ z0)
    (h2 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((3 : ℝ) : ℝ) ≤ z0 := by
  linarith

end

end OAI.Linear.FullProbeCertificate

end

section

namespace OAI.Linear.ProbeCongruences
noncomputable section

set_option maxHeartbeats 3000000 in
theorem linearBound8688056978579632457 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ)
    (h0 : ((65536 * z0) : ℝ) < (z1 + (1048576 * (1 : ℝ))))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) ≤ z1)
    (h3 : (z1 : ℝ) ≤ z3)
    (h4 : (z2 : ℝ) = (10000000000 * (1 : ℝ)))
    (h5 : (z4 : ℝ) = z5)
    (h6 : (z6 : ℝ) = z7)
    (h7 : (z5 : ℝ) = (-z8))
    (h8 : (z7 : ℝ) = (-(10 * z3)))
    (h9 : (z8 : ℝ) = (3 * z9))
    (h10 : (z9 : ℝ) = (4 * z0))
    (h11 : (z4 : ℝ) < z6) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound65085994082540919 (z0 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : (z0 : ℝ) = (10000000000 * (1 : ℝ))) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3711739578792812528 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 : ℝ)
    (h0 : (z0 : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z0 : ℝ) = (10000000000 * (1 : ℝ)))
    (h3 : (z2 : ℝ) = z3)
    (h4 : (z4 : ℝ) = z5)
    (h5 : (z3 : ℝ) = (-(10 * z1)))
    (h6 : (z5 : ℝ) = (-(399 * z1)))
    (h7 : (z6 : ℝ) = z7)
    (h8 : (z7 : ℝ) = (-(300 * z1)))
    (h9 : (z8 : ℝ) = (z2 + z9))
    (h10 : (z10 : ℝ) = (z4 + z11))
    (h11 : (z12 : ℝ) = (z6 + z9))
    (h12 : (z13 : ℝ) = (z12 + z11))
    (h13 : (z14 : ℝ) ≤ z8)
    (h14 : (z15 : ℝ) ≤ z10)
    (h15 : (z16 : ℝ) = (z14 + z15))
    (h16 : (z13 : ℝ) ≤ z16) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15827604728556150645 (z0 z1 z2 z3 : ℝ)
    (h0 : (z1 : ℝ) < z2)
    (h1 : (z2 : ℝ) = (z3 + z0))
    (h2 : ((0 : ℝ) : ℝ) < z3)
    (h3 : ((2 * z3) : ℝ) < z1) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound8349155967445358311 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 : ℝ)
    (h0 : ((100 * z1) : ℝ) < (70 * (1 : ℝ)))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z3 : ℝ) ≤ z4)
    (h3 : (z3 : ℝ) = (10000000000 * (1 : ℝ)))
    (h4 : (z5 : ℝ) = z6)
    (h5 : (z6 : ℝ) = (-(160 * z4)))
    (h6 : (z7 : ℝ) = z8)
    (h7 : (z8 : ℝ) = (-(300 * z4)))
    (h8 : (z9 : ℝ) = (z5 + z10))
    (h9 : (z11 : ℝ) = (z7 + z10))
    (h10 : (z2 : ℝ) = (z9 + z12))
    (h11 : (z0 : ℝ) = (z11 + z12)) :
    ((z0 + ((Nat.cast (1 : ℕ) : ℝ) * z1)) : ℝ) < z2 := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound10739014881725710331 (z0 z1 z2 z3 : ℝ)
    (h0 : (z2 : ℝ) < z3)
    (h1 : (z3 : ℝ) = (z0 + z1))
    (h2 : ((2 * z0) : ℝ) < z2) :
    (z0 : ℝ) ≤ z1 := by
  linarith

end

end OAI.Linear.ProbeCongruences

end

section

namespace OAI.Linear.ShortRows
noncomputable section

set_option maxHeartbeats 3000000 in
theorem linearBound8310485269434536262 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 : ℝ)
    (h0 : ((65536 * z0) : ℝ) < (z1 + (1048576 * (1 : ℝ))))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((100 * z2) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z3 : ℝ) ≤ z1)
    (h4 : (z1 : ℝ) ≤ z4)
    (h5 : (z3 : ℝ) = (10000000000 * (1 : ℝ)))
    (h6 : (z5 : ℝ) = z6)
    (h7 : (z7 : ℝ) = z4)
    (h8 : (z8 : ℝ) = ((1 : ℝ) + z4))
    (h9 : (z9 : ℝ) = (-z10))
    (h10 : (z11 : ℝ) = z2)
    (h11 : (z10 : ℝ) = ((2 * z11) + z12))
    (h12 : ((256 * z13) : ℝ) ≤ (595 * z2))
    (h13 : (z12 : ℝ) = (2 * z13))
    (h14 : (z5 : ℝ) ≤ z14)
    (h15 : ((65536 * z7) : ℝ) < (z6 + (1048576 * (1 : ℝ))))
    (h16 : (z15 : ℝ) = (z14 + z9))
    (h17 : (z15 : ℝ) < z16)
    (h18 : (z16 : ℝ) = (z17 + z0))
    (h19 : ((65536 * z17) : ℝ) < (z8 + (1048576 * (1 : ℝ)))) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound65085994082540919 (z0 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : (z0 : ℝ) = (10000000000 * (1 : ℝ))) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5240807084137755948 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : ((100 * z0) : ℝ) = z1) :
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
theorem linearBound697386550799481682 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 : ℝ)
    (h0 : (z0 : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((100 * z2) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z3 : ℝ) ≤ z1)
    (h4 : (z1 : ℝ) ≤ z4)
    (h5 : (z3 : ℝ) = (10000000000 * (1 : ℝ)))
    (h6 : (z5 : ℝ) = (z4 + (1 : ℝ)))
    (h7 : (z6 : ℝ) = z4)
    (h8 : ((65536 * z7) : ℝ) < (z0 + (1048576 * (1 : ℝ))))
    (h9 : ((65536 * z8) : ℝ) < (z5 + (1048576 * (1 : ℝ))))
    (h10 : ((65536 * z9) : ℝ) < (z8 + (1048576 * (1 : ℝ))))
    (h11 : (z10 : ℝ) = (z7 + z9))
    (h12 : (z6 : ℝ) ≤ (z10 + ((Nat.cast (1 : ℕ) : ℝ) * z2))) :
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
theorem linearBound1733238673937531177 (z0 z1 z2 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) ≤ z2)
    (h2 : ((z1 + (33 * z2)) : ℝ) < z0) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5811928107307658890 (z0 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ (1 : ℝ))
    (h1 : ((69 * (1 : ℝ)) : ℝ) < (100 * z0)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound10821945169215400100 (z0 : ℝ)
    (h0 : ((10000000001 * (1 : ℝ)) : ℝ) ≤ z0)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((8589934592 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound8510755331218349417 (z0 z1 : ℝ)
    (h0 : ((10000000000 * (1 : ℝ)) : ℝ) ≤ z1)
    (h1 : (z0 : ℝ) = (z1 + (1 : ℝ))) :
    ((10000000001 * (1 : ℝ)) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound8217426692858680009 (z0 : ℝ)
    (h0 : ((302231454903657293414400 * (1 : ℝ)) : ℝ) < z0)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((1 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14806577625466149931 (z0 z1 : ℝ)
    (h0 : ((1208925819614629173657600 * (1 : ℝ)) : ℝ) < z1)
    (h1 : (z1 : ℝ) ≤ (4 * z0)) :
    ((302231454903657293414400 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1444520016904695736 (z0 z1 : ℝ)
    (h0 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z1)
    (h1 : ((65536 * z1) : ℝ) < (z0 + (1048576 * (1 : ℝ)))) :
    ((1208925819614629173657600 * (1 : ℝ)) : ℝ) < z0 := by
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
theorem linearBound18083514417542062913 (z0 z1 z2 z3 z4 z5 z6 : ℝ)
    (h0 : ((100 * z2) : ℝ) < (70 * (1 : ℝ)))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z3 : ℝ) = z1)
    (h3 : (z4 : ℝ) = z0)
    (h4 : (z4 : ℝ) ≤ z5)
    (h5 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z0)
    (h6 : (z6 : ℝ) ≤ z3)
    (h7 : (z5 : ℝ) ≤ (z6 + (2 * z2))) :
    (z0 : ℝ) ≤ (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9744267992763045939 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 : ℝ)
    (h0 : (z0 : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((100 * z2) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z3 : ℝ) ≤ z1)
    (h4 : (z1 : ℝ) ≤ z4)
    (h5 : (z0 : ℝ) = (10000000000 * (1 : ℝ)))
    (h6 : (z5 : ℝ) = (z4 + (1 : ℝ)))
    (h7 : (z6 : ℝ) = z4)
    (h8 : ((65536 * z7) : ℝ) < (z3 + (1048576 * (1 : ℝ))))
    (h9 : ((65536 * z8) : ℝ) < (z5 + (1048576 * (1 : ℝ))))
    (h10 : ((65536 * z9) : ℝ) < (z8 + (1048576 * (1 : ℝ))))
    (h11 : (z10 : ℝ) ≤ (z7 + z9))
    (h12 : (z6 : ℝ) ≤ (z10 + (2 * z2))) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound7763913102305585454 (z0 : ℝ)
    (h0 : ((5865 * (1 : ℝ)) : ℝ) < (256 * z0))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((1 : ℝ) : ℝ) ≤ z0 := by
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
theorem linearBound4165573448485262838 (z0 z1 : ℝ)
    (h0 : (z1 : ℝ) = (z0 + (1 : ℝ)))
    (h1 : ((-(1 : ℝ)) : ℝ) ≤ (0 : ℝ)) :
    (z0 : ℝ) ≤ z1 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9193211819757123052
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((-(1 : ℝ)) : ℝ) ≤ (0 : ℝ) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9956610412134855802 (z0 z1 z2 z3 z4 z5 z6 z7 z8 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : ((100 * z2) : ℝ) < (70 * (1 : ℝ)))
    (h2 : (z3 : ℝ) = z1)
    (h3 : (z4 : ℝ) = z0)
    (h4 : (z4 : ℝ) ≤ z5)
    (h5 : (z5 : ℝ) < z6)
    (h6 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z0)
    (h7 : (z7 : ℝ) ≤ z3)
    (h8 : (z6 : ℝ) ≤ (z8 + (3 * z2)))
    (h9 : (z8 : ℝ) = (z7 + z7)) :
    (z0 : ℝ) ≤ (4 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2644984313221079052 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 : ℝ)
    (h0 : (z2 : ℝ) ≤ z3)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((100 * z4) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z3 : ℝ) ≤ z5)
    (h4 : (z6 : ℝ) < z0)
    (h5 : (z7 : ℝ) = z8)
    (h6 : (z0 : ℝ) = (z2 + z9))
    (h7 : (z10 : ℝ) = z5)
    (h8 : (z9 : ℝ) = (z11 + z12))
    (h9 : (z12 : ℝ) = (z13 + z13))
    (h10 : (z13 : ℝ) = z1)
    (h11 : (z7 : ℝ) ≤ z14)
    (h12 : ((65536 * z10) : ℝ) < (z8 + (1048576 * (1 : ℝ))))
    (h13 : ((65536 * z15) : ℝ) < (z1 + (1048576 * (1 : ℝ))))
    (h14 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z8)
    (h15 : ((4 * z11) : ℝ) < z6)
    (h16 : (z14 : ℝ) ≤ (z15 + (3 * z4))) :
    (z0 : ℝ) ≤ (8 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound4707160879492829005 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 : ℝ)
    (h0 : (z2 : ℝ) ≤ z3)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((100 * z4) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z3 : ℝ) ≤ z5)
    (h4 : (z0 : ℝ) < z6)
    (h5 : (z7 : ℝ) = z8)
    (h6 : (z6 : ℝ) = (z2 + z9))
    (h7 : (z10 : ℝ) = z5)
    (h8 : (z9 : ℝ) = (z11 + z12))
    (h9 : (z12 : ℝ) = (z13 + z13))
    (h10 : (z13 : ℝ) = z1)
    (h11 : (z7 : ℝ) ≤ z14)
    (h12 : ((65536 * z10) : ℝ) < (z8 + (1048576 * (1 : ℝ))))
    (h13 : ((65536 * z15) : ℝ) < (z9 + (1048576 * (1 : ℝ))))
    (h14 : (z14 : ℝ) < z16)
    (h15 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z8)
    (h16 : (z16 : ℝ) ≤ (z15 + ((Nat.cast (1 : ℕ) : ℝ) * z4)))
    (h17 : ((4 * z11) : ℝ) < z0) :
    (z0 : ℝ) ≤ (8 * z1) := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound356029531151963134 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : (z2 : ℝ) ≤ z3)
    (h2 : (z3 : ℝ) ≤ z4)
    (h3 : (z5 : ℝ) = z6)
    (h4 : (z0 : ℝ) = (z2 + z1))
    (h5 : (z7 : ℝ) = z4)
    (h6 : (z5 : ℝ) ≤ z8)
    (h7 : ((65536 * z7) : ℝ) < (z6 + (1048576 * (1 : ℝ))))
    (h8 : ((65536 * z9) : ℝ) < (z0 + (1048576 * (1 : ℝ))))
    (h9 : (z8 : ℝ) < z9)
    (h10 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z6) :
    (z0 : ℝ) ≤ (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17545892969354738185 (z0 : ℝ)
    (h0 : ((184467440737095516139 * (1 : ℝ)) : ℝ) < (10 * z0))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound7616362764529823 (z0 z1 z2 : ℝ)
    (h0 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h1 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z2)
    (h2 : (z2 : ℝ) ≤ (z0 + (3 * z1))) :
    ((184467440737095516139 * (1 : ℝ)) : ℝ) < (10 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound12179341905309015700 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 : ℝ)
    (h0 : (z0 : ℝ) < z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (0 : ℝ))
    (h3 : (z3 : ℝ) = (1 : ℝ))
    (h4 : (z1 : ℝ) < (z4 + (1 : ℝ)))
    (h5 : ((10 * z5) : ℝ) = z0)
    (h6 : (z6 : ℝ) = z7)
    (h7 : (z7 : ℝ) = ((10 * z8) + z9))
    (h8 : (z8 : ℝ) = z3)
    (h9 : (z9 : ℝ) = (10 * z10))
    (h10 : ((594 * z3) : ℝ) ≤ (256 * z10))
    (h11 : (z2 : ℝ) ≤ z11)
    (h12 : (z6 : ℝ) ≤ z12)
    (h13 : ((65536 * z13) : ℝ) < (z1 + (1048576 * (1 : ℝ))))
    (h14 : (z14 : ℝ) = (z11 + z12))
    (h15 : (z14 : ℝ) < z13)
    (h16 : (z4 : ℝ) = z5) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound8463361266507671773 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : ((10 * z0) : ℝ) = z1) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14360511031025952806 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 : ℝ)
    (h0 : (z0 : ℝ) < z1)
    (h1 : (z2 : ℝ) = (-z3))
    (h2 : (z4 : ℝ) = (-z5))
    (h3 : (z1 : ℝ) = (z6 + z7))
    (h4 : (z8 : ℝ) = (z3 + z4))
    (h5 : (z9 : ℝ) = (z5 + z6))
    (h6 : (z10 : ℝ) = (z9 + z7))
    (h7 : (z10 : ℝ) ≤ z11)
    (h8 : (z12 : ℝ) = (z11 + z13))
    (h9 : (z8 : ℝ) ≤ z13)
    (h10 : (z0 : ℝ) = (z14 + z2))
    (h11 : (z12 : ℝ) ≤ z14) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound7765831755110475137 (z0 z1 z2 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : ((0 : ℝ) : ℝ) ≤ z2)
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1574688611544739034 (z0 : ℝ)
    (h0 : (z0 : ℝ) ≤ (-(1 : ℝ))) :
    ((1 : ℝ) : ℝ) ≤ (-z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound10909330472428592923 (z0 z1 : ℝ)
    (h0 : (z1 : ℝ) ≤ (0 : ℝ))
    (h1 : ((z0 + (1 : ℝ)) : ℝ) ≤ z1) :
    (z0 : ℝ) ≤ (-(1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound16002452750760188241 (z0 z1 : ℝ)
    (h0 : (z1 : ℝ) ≤ (0 : ℝ))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((z0 + (1 : ℝ)) : ℝ) ≤ z1) :
    (z0 : ℝ) < (0 : ℝ) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound4642865363884871926 (z0 z1 z2 : ℝ)
    (h0 : (z2 : ℝ) = z0)
    (h1 : (z2 : ℝ) ≤ z1) :
    (z0 : ℝ) ≤ z1 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15589811728070115343 (z0 z1 z2 z3 z4 z5 z6 : ℝ)
    (h0 : (z2 : ℝ) = (0 : ℝ))
    (h1 : (z1 : ℝ) = z3)
    (h2 : (z4 : ℝ) = z5)
    (h3 : (z5 : ℝ) = z0)
    (h4 : (z3 : ℝ) = (z4 + z6))
    (h5 : (z2 : ℝ) ≤ z6) :
    (z0 : ℝ) ≤ z1 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound16938455518695717378 (z0 : ℝ)
    (h0 : ((4294967296 * (1 : ℝ)) : ℝ) < z0)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z0 : ℝ) = (0 : ℝ)) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound12770441184943845294 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) ≤ (0 : ℝ))
    (h1 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h2 : ((5865 * (1 : ℝ)) : ℝ) < (256 * z2))
    (h3 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((z0 + (32 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17433165555459754349 (z0 z1 z2 : ℝ)
    (h0 : (z1 : ℝ) ≤ (0 : ℝ))
    (h1 : ((5865 * (1 : ℝ)) : ℝ) < (256 * z2))
    (h2 : (z2 : ℝ) = (z0 + z1)) :
    ((5865 * (1 : ℝ)) : ℝ) < (256 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound16685182244674746185 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ z1)
    (h1 : (z0 : ℝ) = (-z1)) :
    (z0 : ℝ) ≤ (0 : ℝ) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound4767285331415624429 (z0 z1 : ℝ)
    (h0 : ((5865 * (1 : ℝ)) : ℝ) < (256 * z1))
    (h1 : (z1 : ℝ) < z0) :
    ((5865 * (1 : ℝ)) : ℝ) < (256 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound4345113274911072077 (z0 z1 : ℝ)
    (h0 : (z1 : ℝ) ≤ (0 : ℝ))
    (h1 : ((-z0) : ℝ) ≤ z1) :
    ((0 : ℝ) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5262518713686743440 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 : ℝ)
    (h0 : ((594 * z0) : ℝ) ≤ (256 * z1))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z0))
    (h3 : (z2 : ℝ) = (-z3))
    (h4 : (z4 : ℝ) = z0)
    (h5 : (z5 : ℝ) = (-z6))
    (h6 : (z6 : ℝ) = ((2 * z4) + z7))
    (h7 : (z7 : ℝ) = (2 * z1))
    (h8 : (z8 : ℝ) < z9)
    (h9 : (z10 : ℝ) = (z8 + z5))
    (h10 : (z9 : ℝ) = (z11 + z2))
    (h11 : (z12 : ℝ) = (z13 + z3))
    (h12 : (z11 : ℝ) ≤ (z12 + ((Nat.cast (1 : ℕ) : ℝ) * z0)))
    (h13 : (z13 : ℝ) ≤ z10) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14585274375283223324 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : (z1 : ℝ) ≤ (2 * z0)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound13613205888397380992 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 : ℝ)
    (h0 : (z0 : ℝ) = z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z2))
    (h3 : (z3 : ℝ) = (-z4))
    (h4 : (z5 : ℝ) = (-z6))
    (h5 : (z7 : ℝ) = z2)
    (h6 : (z8 : ℝ) = (-z9))
    (h7 : (z9 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z7) + z10))
    (h8 : ((594 * z2) : ℝ) ≤ (256 * z10))
    (h9 : (z11 : ℝ) < z12)
    (h10 : (z13 : ℝ) = (z4 + z5))
    (h11 : (z14 : ℝ) = (z6 + z11))
    (h12 : (z12 : ℝ) = (z15 + z3))
    (h13 : (z1 : ℝ) = (z14 + z8))
    (h14 : (z16 : ℝ) < (z0 + ((Nat.cast (1 : ℕ) : ℝ) * z2)))
    (h15 : (z17 : ℝ) ≤ (z16 + z18))
    (h16 : (z15 : ℝ) ≤ (z17 + ((Nat.cast (1 : ℕ) : ℝ) * z2)))
    (h17 : (z18 : ℝ) ≤ (z13 + ((Nat.cast (1 : ℕ) : ℝ) * z2))) :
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
theorem linearBound416504467483362788 (z0 : ℝ)
    (h0 : ((1501824 * (1 : ℝ)) : ℝ) < (5 * z0))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((1 : ℝ) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound11157077044447170786 (z0 z1 : ℝ)
    (h0 : ((1501824 * (1 : ℝ)) : ℝ) < (5 * z1))
    (h1 : (z1 : ℝ) ≤ z0) :
    ((1501824 * (1 : ℝ)) : ℝ) < (5 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14619472937745496280 (z0 z1 : ℝ)
    (h0 : ((52693 * (1 : ℝ)) : ℝ) < (2560 * z1))
    (h1 : ((65536 * z1) : ℝ) < (z0 + (1048576 * (1 : ℝ)))) :
    ((1501824 * (1 : ℝ)) : ℝ) < (5 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15439419333227224027 (z0 z1 z2 : ℝ)
    (h0 : ((5865 * (1 : ℝ)) : ℝ) < (256 * z1))
    (h1 : ((-(5957 * (1 : ℝ))) : ℝ) < (2560 * z2))
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((52693 * (1 : ℝ)) : ℝ) < (2560 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound7810621407398906848 (z0 z1 z2 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ z1)
    (h1 : ((5865 * (1 : ℝ)) : ℝ) < (256 * z2))
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((5865 * (1 : ℝ)) : ℝ) < (256 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6037444082037410699 (z0 z1 : ℝ)
    (h0 : ((2560 * z1) : ℝ) < (5957 * (1 : ℝ)))
    (h1 : (z0 : ℝ) = (-z1)) :
    ((-(5957 * (1 : ℝ))) : ℝ) < (2560 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound7537661500995837693 (z0 z1 z2 : ℝ)
    (h0 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h1 : ((512 * z2) : ℝ) < (833 * (1 : ℝ)))
    (h2 : (z0 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z1) + z2)) :
    ((2560 * z0) : ℝ) < (5957 * (1 : ℝ)) := by
  simp only [Nat.cast_one] at *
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
theorem linearBound13132498742677830514 (z0 z1 z2 z3 z4 z5 z6 z7 z8 : ℝ)
    (h0 : (z2 : ℝ) = z3)
    (h1 : (z4 : ℝ) = z5)
    (h2 : (z0 : ℝ) = z6)
    (h3 : (z7 : ℝ) = z1)
    (h4 : (z6 : ℝ) = z8)
    (h5 : (z8 : ℝ) ≤ (z3 + z7))
    (h6 : (z2 : ℝ) ≤ z4)
    (h7 : ((2 * z5) : ℝ) < z0) :
    (z0 : ℝ) ≤ (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound16201514380962488435 (z0 : ℝ)
    (h0 : ((28429 * (1 : ℝ)) : ℝ) < (1280 * z0))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5094862536335014013 (z0 z1 z2 : ℝ)
    (h0 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h1 : ((5865 * (1 : ℝ)) : ℝ) < (256 * z2))
    (h2 : (z2 : ℝ) ≤ (z0 + ((Nat.cast (1 : ℕ) : ℝ) * z1))) :
    ((28429 * (1 : ℝ)) : ℝ) < (1280 * z0) := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17528734284940991920 (z0 z1 z2 z3 z4 z5 : ℝ)
    (h0 : ((100 * z2) : ℝ) < (70 * (1 : ℝ)))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z3 : ℝ) = z1)
    (h3 : (z4 : ℝ) = z2)
    (h4 : (z0 : ℝ) ≤ z5)
    (h5 : (z5 : ℝ) = (z3 + z4))
    (h6 : ((2 * (1 : ℝ)) : ℝ) < z0) :
    (z0 : ℝ) ≤ (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6881179258152645871 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 : ℝ)
    (h0 : (z3 : ℝ) = z4)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z0 : ℝ) = (0 : ℝ))
    (h3 : ((69 * (1 : ℝ)) : ℝ) < (100 * z1))
    (h4 : (z5 : ℝ) = (-z6))
    (h5 : (z7 : ℝ) = z1)
    (h6 : (z8 : ℝ) = (-z9))
    (h7 : (z9 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z7) + z10))
    (h8 : ((594 * z1) : ℝ) ≤ (256 * z10))
    (h9 : (z11 : ℝ) ≤ z6)
    (h10 : (z12 : ℝ) < z13)
    (h11 : (z14 : ℝ) = (z11 + z12))
    (h12 : (z13 : ℝ) = (z15 + z5))
    (h13 : (z4 : ℝ) = (z14 + z8))
    (h14 : (z16 : ℝ) < (z3 + ((Nat.cast (1 : ℕ) : ℝ) * z1)))
    (h15 : (z17 : ℝ) ≤ (z16 + z2))
    (h16 : (z15 : ℝ) ≤ (z17 + ((Nat.cast (1 : ℕ) : ℝ) * z1))) :
    ((z0 + ((Nat.cast (1 : ℕ) : ℝ) * z1)) : ℝ) < z2 := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound12390478789251683014 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 : ℝ)
    (h0 : ((10 * z0) : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((100 * z2) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z3 : ℝ) ≤ z4)
    (h4 : (z4 : ℝ) ≤ z5)
    (h5 : (z5 : ℝ) ≤ z6)
    (h6 : (z3 : ℝ) = (10000000000 * (1 : ℝ)))
    (h7 : (z7 : ℝ) = z1)
    (h8 : (z8 : ℝ) = z0)
    (h9 : (z9 : ℝ) = z10)
    (h10 : ((100 * z11) : ℝ) = z4)
    (h11 : (z12 : ℝ) = (-z13))
    (h12 : (z13 : ℝ) = ((2 * z14) + z15))
    (h13 : (z14 : ℝ) = z2)
    (h14 : (z15 : ℝ) = (2 * z16))
    (h15 : ((256 * z16) : ℝ) ≤ (595 * z2))
    (h16 : (z7 : ℝ) ≤ z17)
    (h17 : (z17 : ℝ) = (z18 + z8))
    (h18 : (z18 : ℝ) = (z19 + z9))
    (h19 : (z20 : ℝ) = (z21 + z12))
    (h20 : (z19 : ℝ) ≤ z21)
    (h21 : ((65536 * z20) : ℝ) < (z11 + (1048576 * (1 : ℝ))))
    (h22 : ((1000000000 * z6) : ℝ) ≤ z1)
    (h23 : ((4 * z10) : ℝ) < z1) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound13059061691569220310 (z0 z1 z2 z3 : ℝ)
    (h0 : (z2 : ℝ) ≤ z1)
    (h1 : ((10 * z2) : ℝ) = z3)
    (h2 : ((100 * z0) : ℝ) = z3) :
    ((10 * z0) : ℝ) ≤ z1 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound16086655485229341592 (z0 z1 : ℝ)
    (h0 : ((10000000000 * (1 : ℝ)) : ℝ) ≤ z1)
    (h1 : ((10 * z0) : ℝ) = z1) :
    ((1000000000 * (1 : ℝ)) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound10998240727445910145 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 : ℝ)
    (h0 : (z3 : ℝ) ≤ z4)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z5 : ℝ) = (0 : ℝ))
    (h3 : ((69 * (1 : ℝ)) : ℝ) < (100 * z1))
    (h4 : (z6 : ℝ) = (-z7))
    (h5 : (z8 : ℝ) = z1)
    (h6 : ((594 * z1) : ℝ) ≤ (256 * z9))
    (h7 : (z3 : ℝ) = z10)
    (h8 : (z10 : ℝ) = ((10 * z8) + z11))
    (h9 : (z12 : ℝ) = (-z13))
    (h10 : (z11 : ℝ) = (10 * z9))
    (h11 : (z13 : ℝ) = (((Nat.cast (1 : ℕ) : ℝ) * z8) + z9))
    (h12 : (z5 : ℝ) ≤ z7)
    (h13 : (z14 : ℝ) = (z4 + z12))
    (h14 : (z14 : ℝ) ≤ z15)
    (h15 : (z2 : ℝ) = (z15 + z16))
    (h16 : (z0 : ℝ) = (z16 + z6)) :
    ((z0 + (2 * z1)) : ℝ) < z2 := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound5356006853329162711 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 : ℝ)
    (h0 : ((594 * z0) : ℝ) ≤ (256 * z1))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((69 * (1 : ℝ)) : ℝ) < (100 * z0))
    (h3 : (z2 : ℝ) = (-z3))
    (h4 : (z4 : ℝ) = z0)
    (h5 : (z5 : ℝ) = (-z6))
    (h6 : (z7 : ℝ) = z8)
    (h7 : (z9 : ℝ) = (-z10))
    (h8 : (z10 : ℝ) = ((2 * z4) + z11))
    (h9 : (z11 : ℝ) = (2 * z1))
    (h10 : (z3 : ℝ) ≤ z12)
    (h11 : (z12 : ℝ) = (z6 + z9))
    (h12 : (z13 : ℝ) = (z14 + z2))
    (h13 : (z8 : ℝ) = (z14 + z5))
    (h14 : (z13 : ℝ) ≤ (z7 + (2 * z0))) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3879871275691676294 (z0 z1 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < z1)
    (h1 : ((100 * z1) : ℝ) = z0) :
    ((0 : ℝ) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound8164583342123927862 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 : ℝ)
    (h0 : (z2 : ℝ) ≤ z3)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((100 * z4) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z5 : ℝ) ≤ z3)
    (h4 : (z6 : ℝ) ≤ z7)
    (h5 : (z5 : ℝ) = (10000000000 * (1 : ℝ)))
    (h6 : ((100 * z7) : ℝ) = z3)
    (h7 : (z8 : ℝ) = z3)
    (h8 : (z9 : ℝ) = z0)
    (h9 : (z10 : ℝ) = (3 * z11))
    (h10 : (z12 : ℝ) = (-z13))
    (h11 : (z14 : ℝ) = z1)
    (h12 : (z15 : ℝ) = z4)
    (h13 : (z8 : ℝ) ≤ z16)
    (h14 : (z9 : ℝ) ≤ z17)
    (h15 : (z18 : ℝ) = (z14 + z15))
    (h16 : ((65536 * z11) : ℝ) < (z2 + (1048576 * (1 : ℝ))))
    (h17 : ((65536 * z13) : ℝ) < (z6 + (1048576 * (1 : ℝ))))
    (h18 : (z17 : ℝ) = (z10 + z18))
    (h19 : (z19 : ℝ) = (z16 + z12))
    (h20 : ((65536 * z19) : ℝ) < (z0 + (1048576 * (1 : ℝ)))) :
    (z0 : ℝ) ≤ (4 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2098412258128845473 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 : ℝ)
    (h0 : ((594 * z0) : ℝ) ≤ (256 * z1))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : (z2 : ℝ) = (0 : ℝ))
    (h3 : ((69 * (1 : ℝ)) : ℝ) < (100 * z0))
    (h4 : (z3 : ℝ) = (-z4))
    (h5 : (z5 : ℝ) = z6)
    (h6 : (z7 : ℝ) = z0)
    (h7 : (z6 : ℝ) = ((10 * z7) + z8))
    (h8 : (z8 : ℝ) = (10 * z1))
    (h9 : (z2 : ℝ) ≤ z4)
    (h10 : (z5 : ℝ) ≤ z9)
    (h11 : (z10 : ℝ) = (z11 + z3))
    (h12 : (z12 : ℝ) = (z9 + z11))
    (h13 : (z12 : ℝ) ≤ (z10 + ((Nat.cast (1 : ℕ) : ℝ) * z0))) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound1937350995897735715 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : ((100 * z2) : ℝ) < (70 * (1 : ℝ)))
    (h2 : (z3 : ℝ) = z1)
    (h3 : (z4 : ℝ) = z0)
    (h4 : (z5 : ℝ) = z6)
    (h5 : (z7 : ℝ) = z2)
    (h6 : (z4 : ℝ) < z5)
    (h7 : (z8 : ℝ) = (z3 + z7))
    (h8 : (z6 : ℝ) ≤ z8)
    (h9 : ((281474976710656 * (1 : ℝ)) : ℝ) < z9)
    (h10 : ((10000000000 * z9) : ℝ) ≤ z0) :
    (z0 : ℝ) ≤ (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound17761375284667646667 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) ≤ (0 : ℝ))
    (h1 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h2 : ((3381 * (1 : ℝ)) : ℝ) < (100 * z2))
    (h3 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((z0 + (48 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound9672574401479027468 (z0 z1 z2 : ℝ)
    (h0 : (z1 : ℝ) ≤ (0 : ℝ))
    (h1 : ((3381 * (1 : ℝ)) : ℝ) < (100 * z2))
    (h2 : (z2 : ℝ) = (z0 + z1)) :
    ((3381 * (1 : ℝ)) : ℝ) < (100 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound11558369459106916817 (z0 z1 z2 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ z1)
    (h1 : ((69 * (1 : ℝ)) : ℝ) < (100 * z2))
    (h2 : ((z1 + (49 * z2)) : ℝ) < z0) :
    ((3381 * (1 : ℝ)) : ℝ) < (100 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound8792216937837687648 (z0 : ℝ)
    (h0 : ((11258999068426233 * (1 : ℝ)) : ℝ) < (10 * z0))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((562949953421312 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6120016865485687273 (z0 z1 : ℝ)
    (h0 : ((11258999068426233 * (1 : ℝ)) : ℝ) < (10 * z1))
    (h1 : (z1 : ℝ) = z0) :
    ((11258999068426233 * (1 : ℝ)) : ℝ) < (10 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound12584081224132703051 (z0 z1 z2 : ℝ)
    (h0 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h1 : ((1125899906842624 * (1 : ℝ)) : ℝ) < z2)
    (h2 : (z2 : ℝ) = (z0 + z1)) :
    ((11258999068426233 * (1 : ℝ)) : ℝ) < (10 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound13360395135770261432 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) ≤ (0 : ℝ))
    (h1 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h2 : ((226113 * (1 : ℝ)) : ℝ) < (6400 * z2))
    (h3 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((z0 + (50 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound18080149425601505295 (z0 z1 z2 : ℝ)
    (h0 : ((5865 * (1 : ℝ)) : ℝ) < (256 * z1))
    (h1 : ((621 * (1 : ℝ)) : ℝ) < (50 * z2))
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((226113 * (1 : ℝ)) : ℝ) < (6400 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15313013721914746872 (z0 z1 z2 : ℝ)
    (h0 : (z1 : ℝ) ≤ (0 : ℝ))
    (h1 : ((621 * (1 : ℝ)) : ℝ) < (50 * z2))
    (h2 : (z2 : ℝ) = (z0 + z1)) :
    ((621 * (1 : ℝ)) : ℝ) < (50 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound4581835278943868562 (z0 z1 z2 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) ≤ z1)
    (h1 : ((69 * (1 : ℝ)) : ℝ) < (100 * z2))
    (h2 : ((z1 + (18 * z2)) : ℝ) < z0) :
    ((621 * (1 : ℝ)) : ℝ) < (50 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3211520593038937327 (z0 : ℝ)
    (h0 : ((4528633 * (1 : ℝ)) : ℝ) < (10 * z0))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((262144 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3592785411052978714 (z0 z1 : ℝ)
    (h0 : ((4528633 * (1 : ℝ)) : ℝ) < (10 * z1))
    (h1 : (z1 : ℝ) = z0) :
    ((4528633 * (1 : ℝ)) : ℝ) < (10 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound13805230746912674387 (z0 z1 z2 : ℝ)
    (h0 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h1 : ((452864 * (1 : ℝ)) : ℝ) < z2)
    (h2 : (z2 : ℝ) = (z0 + z1)) :
    ((4528633 * (1 : ℝ)) : ℝ) < (10 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound10197303431071898743 (z0 z1 : ℝ)
    (h0 : ((5865 * (1 : ℝ)) : ℝ) < (256 * z1))
    (h1 : ((65536 * z1) : ℝ) < (z0 + (1048576 * (1 : ℝ)))) :
    ((452864 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14160404127864493196 (z0 z1 z2 : ℝ)
    (h0 : ((5865 * (1 : ℝ)) : ℝ) < (256 * z1))
    (h1 : ((0 : ℝ) : ℝ) ≤ z2)
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((5865 * (1 : ℝ)) : ℝ) < (256 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6028018362988559677 (z0 z1 z2 z3 z4 z5 : ℝ)
    (h0 : (z0 : ℝ) ≤ (z1 + ((Nat.cast (1 : ℕ) : ℝ) * z2)))
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((100 * z2) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z3 : ℝ) = z4)
    (h4 : (z1 : ℝ) = z5)
    (h5 : ((100 * z5) : ℝ) = z4)
    (h6 : (z3 : ℝ) < z0)
    (h7 : ((288230376151711744 * (1 : ℝ)) : ℝ) < z5) :
    False := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound4693082494989732966 (z0 z1 : ℝ)
    (h0 : (z0 : ℝ) = ((1 : ℝ) + z1))
    (h1 : ((1 : ℝ) : ℝ) ≤ z1) :
    (z0 : ℝ) ≤ (2 * z1) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6491177882828601711 (z0 : ℝ)
    (h0 : ((10808888131583 * (1 : ℝ)) : ℝ) < z0)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((1 : ℝ) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound7997375600880140694 (z0 z1 : ℝ)
    (h0 : ((10808888131584 * (1 : ℝ)) : ℝ) < z1)
    (h1 : (z1 : ℝ) = ((1 : ℝ) + z0)) :
    ((10808888131583 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound10909755932214628942 (z0 z1 : ℝ)
    (h0 : ((164930560 * (1 : ℝ)) : ℝ) < z1)
    (h1 : ((65536 * z1) : ℝ) < (z0 + (1048576 * (1 : ℝ)))) :
    ((10808888131584 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15549606379186640842 (z0 z1 : ℝ)
    (h0 : ((8246528 * (1 : ℝ)) : ℝ) < (5 * z1))
    (h1 : ((100 * z1) : ℝ) = z0) :
    ((164930560 * (1 : ℝ)) : ℝ) < z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound868388725897887574 (z0 z1 : ℝ)
    (h0 : ((52693 * (1 : ℝ)) : ℝ) < (1280 * z1))
    (h1 : ((65536 * z1) : ℝ) < (z0 + (1048576 * (1 : ℝ)))) :
    ((8246528 * (1 : ℝ)) : ℝ) < (5 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound822490125021826342 (z0 z1 z2 : ℝ)
    (h0 : ((2921 * (1 : ℝ)) : ℝ) < (160 * z1))
    (h1 : ((5865 * (1 : ℝ)) : ℝ) < (256 * z2))
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((52693 * (1 : ℝ)) : ℝ) < (1280 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2905581598774180931 (z0 z1 z2 : ℝ)
    (h0 : ((5865 * (1 : ℝ)) : ℝ) < (256 * z1))
    (h1 : ((-(5957 * (1 : ℝ))) : ℝ) < (1280 * z2))
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((2921 * (1 : ℝ)) : ℝ) < (160 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6997866302385566125 (z0 z1 : ℝ)
    (h0 : ((1280 * z1) : ℝ) < (5957 * (1 : ℝ)))
    (h1 : (z0 : ℝ) = (-z1)) :
    ((-(5957 * (1 : ℝ))) : ℝ) < (1280 * z0) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound13415629301846053222 (z0 z1 z2 : ℝ)
    (h0 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h1 : ((256 * z2) : ℝ) < (833 * (1 : ℝ)))
    (h2 : (z0 : ℝ) = ((2 * z1) + z2)) :
    ((1280 * z0) : ℝ) < (5957 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound6470329188806278439 (z0 z1 : ℝ)
    (h0 : ((512 * z1) : ℝ) < (833 * (1 : ℝ)))
    (h1 : (z0 : ℝ) = (2 * z1)) :
    ((256 * z0) : ℝ) < (833 * (1 : ℝ)) := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound16184618137308415546 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) ≤ (0 : ℝ))
    (h1 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h2 : ((52693 * (1 : ℝ)) : ℝ) < (1280 * z2))
    (h3 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((z0 + (58 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound13189069504988300816 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ)
    (h0 : (z0 : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((100 * z2) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z0 : ℝ) = (10000000000 * (1 : ℝ)))
    (h4 : (z3 : ℝ) = z1)
    (h5 : (z4 : ℝ) = (2 * z5))
    (h6 : (z3 : ℝ) ≤ z5)
    (h7 : ((65536 * z6) : ℝ) < (z1 + (1048576 * (1 : ℝ))))
    (h8 : (z7 : ℝ) = (z6 + z8))
    (h9 : (z9 : ℝ) = (z4 + z8))
    (h10 : (z9 : ℝ) ≤ (z7 + (2 * z2))) :
    False := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound14922861403071441567 (z0 z1 z2 z3 z4 z5 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : ((100 * z2) : ℝ) < (70 * (1 : ℝ)))
    (h2 : (z3 : ℝ) = z0)
    (h3 : (z4 : ℝ) = z1)
    (h4 : (z5 : ℝ) = (z4 + z4))
    (h5 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z0)
    (h6 : (z3 : ℝ) ≤ (z5 + ((Nat.cast (1 : ℕ) : ℝ) * z2))) :
    (z0 : ℝ) ≤ (4 * z1) := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound2797494262233944724 (z0 z1 z2 : ℝ)
    (h0 : (z0 : ℝ) ≤ (0 : ℝ))
    (h1 : ((10 * z1) : ℝ) < (7 * (1 : ℝ)))
    (h2 : ((20000000000 * (1 : ℝ)) : ℝ) ≤ z2)
    (h3 : ((0 : ℝ) : ℝ) < (1 : ℝ)) :
    ((z0 + (64 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound4690066159749046838 (z0 z1 z2 : ℝ)
    (h0 : ((20000000000 * (1 : ℝ)) : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) ≤ z2)
    (h2 : (z0 : ℝ) = (z1 + z2)) :
    ((20000000000 * (1 : ℝ)) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound10156814764910085118 (z0 z1 : ℝ)
    (h0 : ((10000000000 * (1 : ℝ)) : ℝ) ≤ z1)
    (h1 : (z0 : ℝ) = (2 * z1)) :
    ((20000000000 * (1 : ℝ)) : ℝ) ≤ z0 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound3317840780411355744 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 : ℝ)
    (h0 : (z0 : ℝ) ≤ z1)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((100 * z2) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z3 : ℝ) ≤ z4)
    (h4 : (z3 : ℝ) = (10000000000 * (1 : ℝ)))
    (h5 : (z5 : ℝ) = z4)
    (h6 : (z6 : ℝ) = (2 * z7))
    (h7 : (z8 : ℝ) = z9)
    (h8 : (z5 : ℝ) ≤ z7)
    (h9 : (z1 : ℝ) = (z7 + z10))
    (h10 : ((65536 * z10) : ℝ) < (z4 + (1048576 * (1 : ℝ))))
    (h11 : (z9 : ℝ) = (z10 + z11))
    (h12 : (z12 : ℝ) = (z6 + z11))
    (h13 : (z13 : ℝ) = (z0 + z8))
    (h14 : (z12 : ℝ) ≤ (z13 + (2 * z2))) :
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
theorem linearBound1204094125359177216 (z0 z1 z2 z3 : ℝ)
    (h0 : (z2 : ℝ) < z3)
    (h1 : (z3 : ℝ) = (z0 + z1))
    (h2 : ((2 * z0) : ℝ) < z2) :
    (z0 : ℝ) < z1 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound8369233202091191583 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ)
    (h0 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h1 : ((100 * z2) : ℝ) < (70 * (1 : ℝ)))
    (h2 : (z3 : ℝ) = z0)
    (h3 : (z4 : ℝ) = z5)
    (h4 : (z6 : ℝ) = z1)
    (h5 : (z3 : ℝ) < z7)
    (h6 : (z8 : ℝ) = (z6 + z4))
    (h7 : (z9 : ℝ) = (z8 + z4))
    (h8 : ((18446744073709551616 * (1 : ℝ)) : ℝ) < z0)
    (h9 : ((8 * z5) : ℝ) < z0)
    (h10 : (z7 : ℝ) < (z9 + ((Nat.cast (1 : ℕ) : ℝ) * z2))) :
    (z0 : ℝ) ≤ (4 * z1) := by
  simp only [Nat.cast_one] at *
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound8375568301087669401 (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ)
    (h0 : (z3 : ℝ) ≤ z4)
    (h1 : ((0 : ℝ) : ℝ) < (1 : ℝ))
    (h2 : ((100 * z1) : ℝ) < (70 * (1 : ℝ)))
    (h3 : (z3 : ℝ) = (10000000000 * (1 : ℝ)))
    (h4 : (z5 : ℝ) = z4)
    (h5 : (z6 : ℝ) = (2 * z7))
    (h6 : (z5 : ℝ) ≤ z7)
    (h7 : ((65536 * z8) : ℝ) < (z4 + (1048576 * (1 : ℝ))))
    (h8 : (z0 : ℝ) = (z8 + z9))
    (h9 : (z2 : ℝ) = (z6 + z9)) :
    ((z0 + (3 * z1)) : ℝ) < z2 := by
  linarith

set_option maxHeartbeats 3000000 in
theorem linearBound15882659994836330210 (z0 z1 z2 z3 : ℝ)
    (h0 : (z2 : ℝ) < z0)
    (h1 : (z0 : ℝ) = (z3 + z1))
    (h2 : ((2 * z3) : ℝ) < z2) :
    (z0 : ℝ) < (2 * z1) := by
  linarith

end

end OAI.Linear.ShortRows

end
