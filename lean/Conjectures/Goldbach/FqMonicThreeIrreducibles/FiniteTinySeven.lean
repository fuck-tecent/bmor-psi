import Conjectures.Goldbach.FqMonicThreeIrreducibles.FiniteCore
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases



namespace FqSmallGate.FS5_7
open Polynomial
abbrev K := ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def loS : Array Nat := #[2,3,138,9,2,27,2,3,14,27,38,2,3,9,31,37,2,3,9,37,27,2,3,9,27,3,14,14,139,2,14,9,19,2,3,2,3,24,61,2,2,3,9,61,2,19,9,9,2,3,2,3,14,81,27,19,43,9,27,38,2,3,14,2,3,2,3,9,2,3,9,38,9,27,31,2,3,9,37,38,2,3,9,2,3,9,38,9,27,46,14,43,14,27,31,2,3,19,2,3,3,9,9,147,2,2,3,14,27,2,24,9,9,2,3,9,14,14,2,3,2,3,19,27,2,9,2,3,19,27,2,3,24,9,38,2,2,3,14,37,3,24,9,9,2,3,9,14,2,2,38,9,14,2,3,2,2,3,24,37,14,2,3,9,31,2,3,14,9,27,3,37,9,14,2,3,19,24,9,2,2,3,31,14,2,3,9,9,2,2,9,2,3,24,43,14,2,3,9,27,2,3,38,2,3,9,14,9,14,27,14,19,14,2,3,9,24,19,24,37,3,2,3,37,2,3,98,9,24,2,14,2,3,2,3,9,14,19,9,38,14,19,24,14,43,2,3,46,2,3,19,2,3,24,31,2,2,3,9,53,3,19,9,2,2,2,3,14,14,43,3,14,9,19,2,3,27,19,14,2,19,9,24,19,37,2,3,38,2,3,9,2,3,2,3,9,24,14,9,27,2,3,38,2,3,9,24,9,2,3,3,2,3,27,2,14,9,19,9,31,19,14,24,14,38,3,14,14,9,2,3,9,19,2,2,9,2,3,19,27,2,3,53,9,2,19,2,3,14,37,31,19,9,2,3,9,2,3,19,27,3,27,19,9,2,2,2,3,14,27,2,3,9,9,31,14,2,3,9,37,3,19,14,9,2,2,3,19,14,31,3,14,9,2,2,2,2,3,24,53,3,27,14,19,2,19,9,19,24,27,24,2,3,2,3,2,3,43,2,3,9,24,9,14,42,2,3,43,2,3,9,19,9,19,43,14,24,14,24,37,3,2,3,27,2,24,9,24,2,3,3,9,19,14,2,14,2,3,19,31,2,3,53,9,2,24,2,3,14,27,3,14,14,2,2,42,14,19,2,3,2,3,24,14,37,2,2,3,19,27,3,27,9,9,2,24,2,3,14,27,24,2,3,14,27,3,24,14,2,2,3,9,19,14,2,2,2,3,19,38,2,3,9,9,43,37,24,9,2,3,3,38,14,14,2,2,3,19,19,27,19,2,3,24,37,2,2,3,9,31,3,9,9,19,2,19,2,3,24,27,24,2,3,9,38,3,19,24,2,2,2,3,46,14,2,2,3,43,2,3,3,2,3,31,2,14,9,14,9,37,19,14,19,2,3,9,19,24,19,27,3,83,24,9,2,2,3,31,2,3,9,14,9,19,38,14,19,14,24,37,19,2,3,2,3]
private def loN (w0 w1 w2 w3 : K) : Nat := loS[1*w0.val+5*w1.val+25*w2.val+125*w3.val]?.getD 0
private def lo0 (w0 w1 w2 w3 : K) : K := (((loN w0 w1 w2 w3/1) % 5 : Nat) : K)
private def lo1 (w0 w1 w2 w3 : K) : K := (((loN w0 w1 w2 w3/5) % 5 : Nat) : K)
private def lo2 (w0 w1 w2 w3 : K) : K := (((loN w0 w1 w2 w3/25) % 5 : Nat) : K)
private def lo3 (w0 w1 w2 w3 : K) : K := (((loN w0 w1 w2 w3/125) % 5 : Nat) : K)
private def hiS : Array Nat := #[6,4,3,2,1,6,8,8,7,7,31,3,4,1,2,26,2,1,4,3,22,18,21,24,16,1,7,6,6,3,4,9,2,1,1,9,8,3,2,1,4,11,6,3,2,6,6,1,12,7,1,8,4,6,14,8,2,6,9,16,2,9,1,11,4,7,4,3,6,1,2,1,3,8,3,2,11,9,1,7,7,19,6,9,2,3,1,11,4,6,8,4,8,2,1,3,2,7,2,4,3,2,9,7,7,1,4,4,3,6,6,4,3,2,7,1,3,2,6,14,9,8,13,1,9]
private def hiN (h0 h1 h2 : K) : Nat := hiS[1*h0.val+5*h1.val+25*h2.val]?.getD 0
private def hi0 (h0 h1 h2 : K) : K := (((hiN h0 h1 h2/1) % 5 : Nat) : K)
private def hi1 (h0 h1 h2 : K) : K := (((hiN h0 h1 h2/5) % 5 : Nat) : K)
private def hi2 (h0 h1 h2 : K) : K := (((hiN h0 h1 h2/25) % 5 : Nat) : K)
private def hi3 (h0 h1 h2 : K) : K := (((hiN h0 h1 h2/125) % 5 : Nat) : K)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem hf0_0 : ∀ h0 : K, Gate7 (hi0 h0 0 0) (hi1 h0 0 0) (hi2 h0 0 0) (hi3 h0 0 0) h0 0 0 := by unfold Gate7; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem hf0_1 : ∀ h0 : K, Gate7 (hi0 h0 1 0) (hi1 h0 1 0) (hi2 h0 1 0) (hi3 h0 1 0) h0 1 0 := by unfold Gate7; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem hf0_2 : ∀ h0 : K, Gate7 (hi0 h0 2 0) (hi1 h0 2 0) (hi2 h0 2 0) (hi3 h0 2 0) h0 2 0 := by unfold Gate7; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem hf0_3 : ∀ h0 : K, Gate7 (hi0 h0 3 0) (hi1 h0 3 0) (hi2 h0 3 0) (hi3 h0 3 0) h0 3 0 := by unfold Gate7; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem hf0_4 : ∀ h0 : K, Gate7 (hi0 h0 4 0) (hi1 h0 4 0) (hi2 h0 4 0) (hi3 h0 4 0) h0 4 0 := by unfold Gate7; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem hiC0 : ∀ h0 h1 : K, Gate7 (hi0 h0 h1 0) (hi1 h0 h1 0) (hi2 h0 h1 0) (hi3 h0 h1 0) h0 h1 0 := by
  intro h0 h1
  fin_cases h1
  · exact hf0_0 h0
  · exact hf0_1 h0
  · exact hf0_2 h0
  · exact hf0_3 h0
  · exact hf0_4 h0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem hf1_0 : ∀ h0 : K, Gate7 (hi0 h0 0 1) (hi1 h0 0 1) (hi2 h0 0 1) (hi3 h0 0 1) h0 0 1 := by unfold Gate7; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem hf1_1 : ∀ h0 : K, Gate7 (hi0 h0 1 1) (hi1 h0 1 1) (hi2 h0 1 1) (hi3 h0 1 1) h0 1 1 := by unfold Gate7; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem hf1_2 : ∀ h0 : K, Gate7 (hi0 h0 2 1) (hi1 h0 2 1) (hi2 h0 2 1) (hi3 h0 2 1) h0 2 1 := by unfold Gate7; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem hf1_3 : ∀ h0 : K, Gate7 (hi0 h0 3 1) (hi1 h0 3 1) (hi2 h0 3 1) (hi3 h0 3 1) h0 3 1 := by unfold Gate7; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem hf1_4 : ∀ h0 : K, Gate7 (hi0 h0 4 1) (hi1 h0 4 1) (hi2 h0 4 1) (hi3 h0 4 1) h0 4 1 := by unfold Gate7; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem hiC1 : ∀ h0 h1 : K, Gate7 (hi0 h0 h1 1) (hi1 h0 h1 1) (hi2 h0 h1 1) (hi3 h0 h1 1) h0 h1 1 := by
  intro h0 h1
  fin_cases h1
  · exact hf1_0 h0
  · exact hf1_1 h0
  · exact hf1_2 h0
  · exact hf1_3 h0
  · exact hf1_4 h0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem hf2_0 : ∀ h0 : K, Gate7 (hi0 h0 0 2) (hi1 h0 0 2) (hi2 h0 0 2) (hi3 h0 0 2) h0 0 2 := by unfold Gate7; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem hf2_1 : ∀ h0 : K, Gate7 (hi0 h0 1 2) (hi1 h0 1 2) (hi2 h0 1 2) (hi3 h0 1 2) h0 1 2 := by unfold Gate7; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem hf2_2 : ∀ h0 : K, Gate7 (hi0 h0 2 2) (hi1 h0 2 2) (hi2 h0 2 2) (hi3 h0 2 2) h0 2 2 := by unfold Gate7; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem hf2_3 : ∀ h0 : K, Gate7 (hi0 h0 3 2) (hi1 h0 3 2) (hi2 h0 3 2) (hi3 h0 3 2) h0 3 2 := by unfold Gate7; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem hf2_4 : ∀ h0 : K, Gate7 (hi0 h0 4 2) (hi1 h0 4 2) (hi2 h0 4 2) (hi3 h0 4 2) h0 4 2 := by unfold Gate7; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem hiC2 : ∀ h0 h1 : K, Gate7 (hi0 h0 h1 2) (hi1 h0 h1 2) (hi2 h0 h1 2) (hi3 h0 h1 2) h0 h1 2 := by
  intro h0 h1
  fin_cases h1
  · exact hf2_0 h0
  · exact hf2_1 h0
  · exact hf2_2 h0
  · exact hf2_3 h0
  · exact hf2_4 h0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem hf3_0 : ∀ h0 : K, Gate7 (hi0 h0 0 3) (hi1 h0 0 3) (hi2 h0 0 3) (hi3 h0 0 3) h0 0 3 := by unfold Gate7; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem hf3_1 : ∀ h0 : K, Gate7 (hi0 h0 1 3) (hi1 h0 1 3) (hi2 h0 1 3) (hi3 h0 1 3) h0 1 3 := by unfold Gate7; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem hf3_2 : ∀ h0 : K, Gate7 (hi0 h0 2 3) (hi1 h0 2 3) (hi2 h0 2 3) (hi3 h0 2 3) h0 2 3 := by unfold Gate7; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem hf3_3 : ∀ h0 : K, Gate7 (hi0 h0 3 3) (hi1 h0 3 3) (hi2 h0 3 3) (hi3 h0 3 3) h0 3 3 := by unfold Gate7; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem hf3_4 : ∀ h0 : K, Gate7 (hi0 h0 4 3) (hi1 h0 4 3) (hi2 h0 4 3) (hi3 h0 4 3) h0 4 3 := by unfold Gate7; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem hiC3 : ∀ h0 h1 : K, Gate7 (hi0 h0 h1 3) (hi1 h0 h1 3) (hi2 h0 h1 3) (hi3 h0 h1 3) h0 h1 3 := by
  intro h0 h1
  fin_cases h1
  · exact hf3_0 h0
  · exact hf3_1 h0
  · exact hf3_2 h0
  · exact hf3_3 h0
  · exact hf3_4 h0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem hf4_0 : ∀ h0 : K, Gate7 (hi0 h0 0 4) (hi1 h0 0 4) (hi2 h0 0 4) (hi3 h0 0 4) h0 0 4 := by unfold Gate7; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem hf4_1 : ∀ h0 : K, Gate7 (hi0 h0 1 4) (hi1 h0 1 4) (hi2 h0 1 4) (hi3 h0 1 4) h0 1 4 := by unfold Gate7; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem hf4_2 : ∀ h0 : K, Gate7 (hi0 h0 2 4) (hi1 h0 2 4) (hi2 h0 2 4) (hi3 h0 2 4) h0 2 4 := by unfold Gate7; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem hf4_3 : ∀ h0 : K, Gate7 (hi0 h0 3 4) (hi1 h0 3 4) (hi2 h0 3 4) (hi3 h0 3 4) h0 3 4 := by unfold Gate7; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem hf4_4 : ∀ h0 : K, Gate7 (hi0 h0 4 4) (hi1 h0 4 4) (hi2 h0 4 4) (hi3 h0 4 4) h0 4 4 := by unfold Gate7; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem hiC4 : ∀ h0 h1 : K, Gate7 (hi0 h0 h1 4) (hi1 h0 h1 4) (hi2 h0 h1 4) (hi3 h0 h1 4) h0 h1 4 := by
  intro h0 h1
  fin_cases h1
  · exact hf4_0 h0
  · exact hf4_1 h0
  · exact hf4_2 h0
  · exact hf4_3 h0
  · exact hf4_4 h0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem hiC (h0 h1 h2 : K) : Gate7 (hi0 h0 h1 h2) (hi1 h0 h1 h2) (hi2 h0 h1 h2) (hi3 h0 h1 h2) h0 h1 h2 := by
  fin_cases h2 <;> first | exact hiC0 h0 h1 | exact hiC1 h0 h1 | exact hiC2 h0 h1 | exact hiC3 h0 h1 | exact hiC4 h0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem lf_0_0 : ∀ w2 w3 : K, Gate4 (lo0 0 0 w2 w3) (lo1 0 0 w2 w3) (lo2 0 0 w2 w3) (lo3 0 0 w2 w3) ∧ Gate4 (0-(lo0 0 0 w2 w3)) (0-(lo1 0 0 w2 w3)) (w2-(lo2 0 0 w2 w3)) (w3-(lo3 0 0 w2 w3)) := by unfold Gate4; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem lf_0_1 : ∀ w2 w3 : K, Gate4 (lo0 0 1 w2 w3) (lo1 0 1 w2 w3) (lo2 0 1 w2 w3) (lo3 0 1 w2 w3) ∧ Gate4 (0-(lo0 0 1 w2 w3)) (1-(lo1 0 1 w2 w3)) (w2-(lo2 0 1 w2 w3)) (w3-(lo3 0 1 w2 w3)) := by unfold Gate4; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem lf_0_2 : ∀ w2 w3 : K, Gate4 (lo0 0 2 w2 w3) (lo1 0 2 w2 w3) (lo2 0 2 w2 w3) (lo3 0 2 w2 w3) ∧ Gate4 (0-(lo0 0 2 w2 w3)) (2-(lo1 0 2 w2 w3)) (w2-(lo2 0 2 w2 w3)) (w3-(lo3 0 2 w2 w3)) := by unfold Gate4; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem lf_0_3 : ∀ w2 w3 : K, Gate4 (lo0 0 3 w2 w3) (lo1 0 3 w2 w3) (lo2 0 3 w2 w3) (lo3 0 3 w2 w3) ∧ Gate4 (0-(lo0 0 3 w2 w3)) (3-(lo1 0 3 w2 w3)) (w2-(lo2 0 3 w2 w3)) (w3-(lo3 0 3 w2 w3)) := by unfold Gate4; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem lf_0_4 : ∀ w2 w3 : K, Gate4 (lo0 0 4 w2 w3) (lo1 0 4 w2 w3) (lo2 0 4 w2 w3) (lo3 0 4 w2 w3) ∧ Gate4 (0-(lo0 0 4 w2 w3)) (4-(lo1 0 4 w2 w3)) (w2-(lo2 0 4 w2 w3)) (w3-(lo3 0 4 w2 w3)) := by unfold Gate4; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem lf_1_0 : ∀ w2 w3 : K, Gate4 (lo0 1 0 w2 w3) (lo1 1 0 w2 w3) (lo2 1 0 w2 w3) (lo3 1 0 w2 w3) ∧ Gate4 (1-(lo0 1 0 w2 w3)) (0-(lo1 1 0 w2 w3)) (w2-(lo2 1 0 w2 w3)) (w3-(lo3 1 0 w2 w3)) := by unfold Gate4; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem lf_1_1 : ∀ w2 w3 : K, Gate4 (lo0 1 1 w2 w3) (lo1 1 1 w2 w3) (lo2 1 1 w2 w3) (lo3 1 1 w2 w3) ∧ Gate4 (1-(lo0 1 1 w2 w3)) (1-(lo1 1 1 w2 w3)) (w2-(lo2 1 1 w2 w3)) (w3-(lo3 1 1 w2 w3)) := by unfold Gate4; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem lf_1_2 : ∀ w2 w3 : K, Gate4 (lo0 1 2 w2 w3) (lo1 1 2 w2 w3) (lo2 1 2 w2 w3) (lo3 1 2 w2 w3) ∧ Gate4 (1-(lo0 1 2 w2 w3)) (2-(lo1 1 2 w2 w3)) (w2-(lo2 1 2 w2 w3)) (w3-(lo3 1 2 w2 w3)) := by unfold Gate4; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem lf_1_3 : ∀ w2 w3 : K, Gate4 (lo0 1 3 w2 w3) (lo1 1 3 w2 w3) (lo2 1 3 w2 w3) (lo3 1 3 w2 w3) ∧ Gate4 (1-(lo0 1 3 w2 w3)) (3-(lo1 1 3 w2 w3)) (w2-(lo2 1 3 w2 w3)) (w3-(lo3 1 3 w2 w3)) := by unfold Gate4; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem lf_1_4 : ∀ w2 w3 : K, Gate4 (lo0 1 4 w2 w3) (lo1 1 4 w2 w3) (lo2 1 4 w2 w3) (lo3 1 4 w2 w3) ∧ Gate4 (1-(lo0 1 4 w2 w3)) (4-(lo1 1 4 w2 w3)) (w2-(lo2 1 4 w2 w3)) (w3-(lo3 1 4 w2 w3)) := by unfold Gate4; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem lf_2_0 : ∀ w2 w3 : K, Gate4 (lo0 2 0 w2 w3) (lo1 2 0 w2 w3) (lo2 2 0 w2 w3) (lo3 2 0 w2 w3) ∧ Gate4 (2-(lo0 2 0 w2 w3)) (0-(lo1 2 0 w2 w3)) (w2-(lo2 2 0 w2 w3)) (w3-(lo3 2 0 w2 w3)) := by unfold Gate4; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem lf_2_1 : ∀ w2 w3 : K, Gate4 (lo0 2 1 w2 w3) (lo1 2 1 w2 w3) (lo2 2 1 w2 w3) (lo3 2 1 w2 w3) ∧ Gate4 (2-(lo0 2 1 w2 w3)) (1-(lo1 2 1 w2 w3)) (w2-(lo2 2 1 w2 w3)) (w3-(lo3 2 1 w2 w3)) := by unfold Gate4; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem lf_2_2 : ∀ w2 w3 : K, Gate4 (lo0 2 2 w2 w3) (lo1 2 2 w2 w3) (lo2 2 2 w2 w3) (lo3 2 2 w2 w3) ∧ Gate4 (2-(lo0 2 2 w2 w3)) (2-(lo1 2 2 w2 w3)) (w2-(lo2 2 2 w2 w3)) (w3-(lo3 2 2 w2 w3)) := by unfold Gate4; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem lf_2_3 : ∀ w2 w3 : K, Gate4 (lo0 2 3 w2 w3) (lo1 2 3 w2 w3) (lo2 2 3 w2 w3) (lo3 2 3 w2 w3) ∧ Gate4 (2-(lo0 2 3 w2 w3)) (3-(lo1 2 3 w2 w3)) (w2-(lo2 2 3 w2 w3)) (w3-(lo3 2 3 w2 w3)) := by unfold Gate4; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem lf_2_4 : ∀ w2 w3 : K, Gate4 (lo0 2 4 w2 w3) (lo1 2 4 w2 w3) (lo2 2 4 w2 w3) (lo3 2 4 w2 w3) ∧ Gate4 (2-(lo0 2 4 w2 w3)) (4-(lo1 2 4 w2 w3)) (w2-(lo2 2 4 w2 w3)) (w3-(lo3 2 4 w2 w3)) := by unfold Gate4; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem lf_3_0 : ∀ w2 w3 : K, Gate4 (lo0 3 0 w2 w3) (lo1 3 0 w2 w3) (lo2 3 0 w2 w3) (lo3 3 0 w2 w3) ∧ Gate4 (3-(lo0 3 0 w2 w3)) (0-(lo1 3 0 w2 w3)) (w2-(lo2 3 0 w2 w3)) (w3-(lo3 3 0 w2 w3)) := by unfold Gate4; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem lf_3_1 : ∀ w2 w3 : K, Gate4 (lo0 3 1 w2 w3) (lo1 3 1 w2 w3) (lo2 3 1 w2 w3) (lo3 3 1 w2 w3) ∧ Gate4 (3-(lo0 3 1 w2 w3)) (1-(lo1 3 1 w2 w3)) (w2-(lo2 3 1 w2 w3)) (w3-(lo3 3 1 w2 w3)) := by unfold Gate4; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem lf_3_2 : ∀ w2 w3 : K, Gate4 (lo0 3 2 w2 w3) (lo1 3 2 w2 w3) (lo2 3 2 w2 w3) (lo3 3 2 w2 w3) ∧ Gate4 (3-(lo0 3 2 w2 w3)) (2-(lo1 3 2 w2 w3)) (w2-(lo2 3 2 w2 w3)) (w3-(lo3 3 2 w2 w3)) := by unfold Gate4; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem lf_3_3 : ∀ w2 w3 : K, Gate4 (lo0 3 3 w2 w3) (lo1 3 3 w2 w3) (lo2 3 3 w2 w3) (lo3 3 3 w2 w3) ∧ Gate4 (3-(lo0 3 3 w2 w3)) (3-(lo1 3 3 w2 w3)) (w2-(lo2 3 3 w2 w3)) (w3-(lo3 3 3 w2 w3)) := by unfold Gate4; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem lf_3_4 : ∀ w2 w3 : K, Gate4 (lo0 3 4 w2 w3) (lo1 3 4 w2 w3) (lo2 3 4 w2 w3) (lo3 3 4 w2 w3) ∧ Gate4 (3-(lo0 3 4 w2 w3)) (4-(lo1 3 4 w2 w3)) (w2-(lo2 3 4 w2 w3)) (w3-(lo3 3 4 w2 w3)) := by unfold Gate4; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem lf_4_0 : ∀ w2 w3 : K, Gate4 (lo0 4 0 w2 w3) (lo1 4 0 w2 w3) (lo2 4 0 w2 w3) (lo3 4 0 w2 w3) ∧ Gate4 (4-(lo0 4 0 w2 w3)) (0-(lo1 4 0 w2 w3)) (w2-(lo2 4 0 w2 w3)) (w3-(lo3 4 0 w2 w3)) := by unfold Gate4; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem lf_4_1 : ∀ w2 w3 : K, Gate4 (lo0 4 1 w2 w3) (lo1 4 1 w2 w3) (lo2 4 1 w2 w3) (lo3 4 1 w2 w3) ∧ Gate4 (4-(lo0 4 1 w2 w3)) (1-(lo1 4 1 w2 w3)) (w2-(lo2 4 1 w2 w3)) (w3-(lo3 4 1 w2 w3)) := by unfold Gate4; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem lf_4_2 : ∀ w2 w3 : K, Gate4 (lo0 4 2 w2 w3) (lo1 4 2 w2 w3) (lo2 4 2 w2 w3) (lo3 4 2 w2 w3) ∧ Gate4 (4-(lo0 4 2 w2 w3)) (2-(lo1 4 2 w2 w3)) (w2-(lo2 4 2 w2 w3)) (w3-(lo3 4 2 w2 w3)) := by unfold Gate4; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem lf_4_3 : ∀ w2 w3 : K, Gate4 (lo0 4 3 w2 w3) (lo1 4 3 w2 w3) (lo2 4 3 w2 w3) (lo3 4 3 w2 w3) ∧ Gate4 (4-(lo0 4 3 w2 w3)) (3-(lo1 4 3 w2 w3)) (w2-(lo2 4 3 w2 w3)) (w3-(lo3 4 3 w2 w3)) := by unfold Gate4; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem lf_4_4 : ∀ w2 w3 : K, Gate4 (lo0 4 4 w2 w3) (lo1 4 4 w2 w3) (lo2 4 4 w2 w3) (lo3 4 4 w2 w3) ∧ Gate4 (4-(lo0 4 4 w2 w3)) (4-(lo1 4 4 w2 w3)) (w2-(lo2 4 4 w2 w3)) (w3-(lo3 4 4 w2 w3)) := by unfold Gate4; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem loC : ∀ w0 w1 w2 w3 : K, Gate4 (lo0 w0 w1 w2 w3) (lo1 w0 w1 w2 w3) (lo2 w0 w1 w2 w3) (lo3 w0 w1 w2 w3) ∧ Gate4 (w0-(lo0 w0 w1 w2 w3)) (w1-(lo1 w0 w1 w2 w3)) (w2-(lo2 w0 w1 w2 w3)) (w3-(lo3 w0 w1 w2 w3)) := by
  intro w0 w1 w2 w3
  fin_cases w0 <;> fin_cases w1
  · exact lf_0_0 w2 w3
  · exact lf_0_1 w2 w3
  · exact lf_0_2 w2 w3
  · exact lf_0_3 w2 w3
  · exact lf_0_4 w2 w3
  · exact lf_1_0 w2 w3
  · exact lf_1_1 w2 w3
  · exact lf_1_2 w2 w3
  · exact lf_1_3 w2 w3
  · exact lf_1_4 w2 w3
  · exact lf_2_0 w2 w3
  · exact lf_2_1 w2 w3
  · exact lf_2_2 w2 w3
  · exact lf_2_3 w2 w3
  · exact lf_2_4 w2 w3
  · exact lf_3_0 w2 w3
  · exact lf_3_1 w2 w3
  · exact lf_3_2 w2 w3
  · exact lf_3_3 w2 w3
  · exact lf_3_4 w2 w3
  · exact lf_4_0 w2 w3
  · exact lf_4_1 w2 w3
  · exact lf_4_2 w2 w3
  · exact lf_4_3 w2 w3
  · exact lf_4_4 w2 w3
 
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem exact_three (f : K[X]) (hm : f.Monic) (hd : f.natDegree=7) :
    ∃ g h k : K[X], g.Monic ∧ h.Monic ∧ k.Monic ∧ Irreducible g ∧ Irreducible h ∧
      Irreducible k ∧ f=g+h+k := by
  let a0 := hi0 (f.coeff 4-2) (f.coeff 5) (f.coeff 6)
  let a1 := hi1 (f.coeff 4-2) (f.coeff 5) (f.coeff 6)
  let a2 := hi2 (f.coeff 4-2) (f.coeff 5) (f.coeff 6)
  let a3 := hi3 (f.coeff 4-2) (f.coeff 5) (f.coeff 6)
  have hg : Gate7 a0 a1 a2 a3 (f.coeff 4-2) (f.coeff 5) (f.coeff 6) := hiC (f.coeff 4-2) (f.coeff 5) (f.coeff 6)
  let w0 := f.coeff 0-a0
  let w1 := f.coeff 1-a1
  let w2 := f.coeff 2-a2
  let w3 := f.coeff 3-a3
  let b0 := lo0 w0 w1 w2 w3
  let b1 := lo1 w0 w1 w2 w3
  let b2 := lo2 w0 w1 w2 w3
  let b3 := lo3 w0 w1 w2 w3
  have hj : Gate4 b0 b1 b2 b3 ∧ Gate4 (w0-b0) (w1-b1) (w2-b2) (w3-b3) := loC w0 w1 w2 w3
  refine ⟨_,_,_,monic7 _ _ _ _ _ _ _,monic4 _ _ _ _,monic4 _ _ _ _, irr7 hg,irr4 hj.1,irr4 hj.2,?_⟩
  conv_lhs => rw [form7 hm hd]
  simp only [P7,P4,w0,w1,w2,w3,map_sub,map_ofNat]
  ring
end FqSmallGate.FS5_7



open Polynomial FqSmallGate FqMonicThreeOrbit
namespace FqCertV3.SevenHigh7
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private def codeA : Array ℕ := #[
0x203d97ea15f11979ed5de5d753cdcb97313f441aa070d012ca02588002b]
def code : ℕ→ℕ := fixedWidth 18 codeA
private def selA : Array ℕ := #[
0x350d8354d240901400ff3f8fd3f0dc37cdb378da374d933ccc340cd344ce32c461dca8268690e007,
0x716287ddc6655644ce5994e227c5c063d5e4b50b4310d4390f4410a4250841d064150440cd634cd7,
0x7059057d2e951915812f956247cdc27d1c3649614c256895f5711935893195e26651634ca5889df6,
0x4ea608a9f9721975993596dfb729995a1379762c66d6a4e65f8b9fd7325a8a5f871d965953488df2,
0x4f96f681d180a335b19d739ff8c2614ed9859d369722b7e9c97f1cb669694e25e8b62f7f9cd6716b,
0x74a038d13c5b59e73e008c66281235999405c5a274e018ca634f56e67dd05057268dd48163699e64,
0x699755126a8e60875e3d831db6a9795226e825d869d765166b8ea688de06755a45cd429953f5c1a1,
0x5397f6c1e15e9ab7720d8fa6f5260a765a85dd469b23b8e207759a55d1439a5a95e1479b63c82dda,
0x77a735357e6bde08464253d806c5e284e449d54a5edac7760e8fe709c94c5f5ae77e109061290e74,
0x615b679e189261992a7b555866dde8559876e1e986a4b9f1816c9e3852459d95083e409c54b5f1ad,
0x151609b37921591a7785a479e15260db47967954d846d5e685e489e954]
def sel : ℕ→ℕ := fixedWidth 10 selA
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem fromGate (k:ℕ) (h:Gate7 (digit 7 (k) 0) (digit 7 (k) 1) (digit 7 (k) 2) (digit 7 (k) 3) (digit 7 (k) 4) (digit 7 (k) 5) (digit 7 (k) 6)) : Irreducible (wordPoly 7 7 k) := by
  have h' := form7 (word_monic (q:=7) 7 k) (word_degree (q:=7) 7 k)
  have he : wordPoly 7 7 k = P7 (digit 7 (k) 0) (digit 7 (k) 1) (digit 7 (k) 2) (digit 7 (k) 3) (digit 7 (k) 4) (digit 7 (k) 5) (digit 7 (k) 6) := by norm_num [word_coeff,vals] at h'; exact h'
  rw [he]; exact irr7 h
def ix (i:ℕ) := sel i/49 % 13
def v (i:ℕ) := digitNat 7 (sel i) 1
def b (i:ℕ) := digitNat 7 (sel i) 0
def primeTest (i:ℕ) : Prop := Gate7 (digit 7 (code i) 0) (digit 7 (code i) 1) (digit 7 (code i) 2) (digit 7 (code i) 3) (digit 7 (code i) 4) (digit 7 (code i) 5) (digit 7 (code i) 6)
instance (i:ℕ) : Decidable (primeTest i) := by unfold primeTest Gate7; infer_instance
def rowTest (i:ℕ) : Prop := (v i:ZMod 7) ≠ 0 ∧ ∀ j: Fin 3,
  (rowN 7 7 (code (ix i)) (v i) (b i) (4+j.val)) % 7=digitNat 7 i j.val
instance (i:ℕ) : Decidable (rowTest i) := by unfold rowTest; infer_instance
end FqCertV3.SevenHigh7



open Polynomial FqSmallGate FqMonicThreeOrbit
namespace FqCertV3.SevenHigh7
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem primeTestB1 : span primeTest 0 13 :=
  bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem primeTestRoot : span primeTest 0 13 :=
  primeTestB1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem primeTestAll : ∀ i : Fin 13, primeTest i.val := by simpa only [span,Nat.zero_add] using primeTestRoot
end FqCertV3.SevenHigh7



open Polynomial FqSmallGate FqMonicThreeOrbit
namespace FqCertV3.SevenHigh7
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB1 : span rowTest 0 171 :=
  bisect (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))) (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB2 : span rowTest 171 172 :=
  bisect (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))) (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestRoot : span rowTest 0 343 :=
  bisect (rowTestB1) (rowTestB2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem rowTestAll : ∀ i : Fin 343, rowTest i.val := by simpa only [span,Nat.zero_add] using rowTestRoot
end FqCertV3.SevenHigh7



open Polynomial FqSmallGate FqMonicThreeOrbit
namespace FqCertV3.SevenLow4
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private def codeLA : Array ℕ := #[
0x162440826b0989102d589102c5891023394162440816dca1422205cb,
0x2224426284c5911220414262c58910d08931644488262c889105098b,
0x1650488]
def codeL : ℕ→ℕ := fixedWidth 7 codeLA
private def codeRA : Array ℕ := #[
0x1c8e874391a12cb8341a0dc80371b974b85d2e97252550a050280905cd45c2c170b05d44,
0x5029d4eb24ca6540995028130c361a6530994c99570bc61af186c31c9007240200e8743a,
0x51a8146a3]
def codeR : ℕ→ℕ := fixedWidth 9 codeRA
private def selA : Array ℕ := #[
0x24520d2141ce2292372062221f81f11c01961a417318f16515e12d1031110e00fc0d20cb09a07007704606903f038007,
0x5014d049f46e43d40c3db3aa3793483172e62b528425311810a0d911f0e70ee0a81ab19d16c1b217a18113b23e2301ff,
0x49146042f3fe3cd64a6195e85b75865555247a177073f70e6dd6ac67b77e74d71c6eb6ba6896586275f65c5594563532,
0x6c866676270069e7937316cf66d60b5a954763c5da5785164b44523f04e54834213bf3562f42923873252c32614f34c2,
0x9fb9ca9999689379068d58a48738428117e07af4ad44b3e94de47c41a3b86045a25406355d357150f75b6f969778c72a,
0x98b95a929ba6b75b44b13ae2ab1a80cfdcccc9bc6ac39c08bd7cdaca9c78c47c16be5bb4b83b52b21af0abfa8ea5da2c,
0x6f27856c175469072365f59b62e56a5fd5395cc5084444d74134a63e24753b12ed3802bc34f28b31e25aa4fa1e9ed9bc,
0xa0293e9d190d8498dc8188ab7e787a7b64594ec4284bb3f748a3c65b064357f61254e5e151d70779a6d67696a5738674,
0x922b0cb9fadbb6eaaab3da79c63cf6c32cc5c01c94bd0c4ece1c1dcb0becc7fbbbaf7b8aac6b59a95b28a649a0a3396f,
0xbfacefc8dc2bbc9b67b05aa3b98b36ad4a72a109ae94ca419df97d91b8b28507ee8e388181f7bd9b5a48984a179539e6,
0x6d166f51860d5ab54963e5dc57aa099a7945a3a9d8976914b60afea9cb91b2facda6bcb7c55bf3ce8c86c24bc2cbec5c,
0x2c826635b2f929738c4e348141f3bd4b24503ee54563a5d85765146095a76fe69c79172f6cd66b7607647026a0795733,
0xbe6bb5cdbb84b53b22af1ac0a8fa5e907a2d9fc9cb99a9699387e17b08d68a58748438124233c14b64543f24e748532a,
0x5515e45205b364658261599196092fa55a249f39c2b19ae8ab7a86bacb7bb4aca1c70c3fc0ebddd03cd2caac79c48c17,
0x7276636f678963256e60153d5d050c59f4484db4174aa3e64793b525e2f13842c035328f32248d3c945c4ef42b4be3fa,
0x9e9b40a7cb0fba2adeb71aadc04c97bd3c66cf9c35cc8cb4bf0c83bbfc52ce5c2176c6a873b67770a79d6d96c5758694,
0x9e197f91da129b0acab5da99b2ca68afbb8ea37973a069429d59119a484d8e081c8af7eb87e7ba9259b8a4b987a1a956,
0x97b919a70b65b03aa1b96b34ad2c29bc7cbcc5abf8cedc8bc8fc2dbcbcc0c5ebfccf1b9ab38ad6a74b69b07aa594ea43,
0xd60cc09b1071130e204b06a04303900807407c10f0de1250ea0f40ad11b8557f38e88868247c28b7a0e9ac94aa3f9dd,
0x6e36b26811ae1a21711b817d1871401d324123520424b21021a1f21c122d2392082231fc16915f12e19a1a61751900fd,
0x40d3dc3ab4d14a046f43e2e72b628525437a3493184974664354043d34f94c861f5ee5bd58c55b52a6507a7776745714,
0x6b16807a677578074f71e6ed6bc68b65a5345036295f85c759656565977f74e71d6ec6bb68a5335026285f75c6595564,
0x60743f40e3dd3ac4d24a147034a3192e82b728625537b3d24f84c749646543440358b55a52964f61e5ed5bc7447136e2,
0x5de57c51a60f5ad4b84563f44e94874253c32c62643592f729538a3284e147f41d3bb4b044e3ec5a55436385d6574512,
0xbb6cdca5fb85b54b23af2ac1a9096a939908a2e9fd9cc99b66975e6fc69a78f72d6cb7356d36717667046a279754b640,
0x8448137e27b18d78a6a54a239f29c199095f92eab6a85babb7ab49b18ae7c6fc3ec0dbdcd02cd1ca0cabc7ac49c18be7,
0x4763b244525b2ee3812bd35028c31f3fd4903cc45f4f242e4c15856185545e75235b664970d7a06dc76f6ab73e67a875,
0x9d290e9a1a34970a0393f8ac7e887b7b784a8dd8197246606f37866c27556915fe53a5cd50959c62f56b4d84144a73e3,
0x9599ec9289bba7fb12ba5ae1b74ab0b43c07c9abd6c69cfcc38ccbc1ecb1bedc80bbcc4fce2af8b8bac7b5aa96b29a65,
0x7c0979917a0c9aa948a3d9dbb94b32ad0a6eb63b01a9fc58bf6cebc89c27bc5cbabcdcc2c60bfecf3c91c2fa4e98aa1d,
0x907107a04906b0dc1240ed0f30ab11e10db3aad8a76b6bb09aa7b9c950a459e398191fa149b28b58537f18e6884822,
0x18613e2191d124423320224a2132241f91f31c222a23b20a1a817719116616012f19709c1041150e40fe0d30cd04003a,
0x3b64494dc4184ab3e72c135429032325f2f23853c845b4ee42a4bd3f948c6145505e351f5b26455811b11a016f1b7180,
0x8e181d8b0a4a986a199559e89249b770979c6d876b6a773a6766957286646f778a6c675963356f60253e5d150d5a047a,
0xc34cc7c03c96bd2c65cf8bc0c53ce6c22cb5bf1c84b5ea9ab2da69afcb8facb9a5a38974a079439d69127ec87f7bb84e,
0xc93c31bcfcc4adaa78b6db0baa9b9eb3c952a479e5983921a169b47be8b38517ef8e4882820b3fa7bb0eba1addb70aac,
0x1300d70ce09d1081170e60ffa3b9d9977915a0a9a8946b61affa9db92b30acea6cc87c25bc3cb8c56bf4ce9c62c00cf5,
0x11a10b0da1230e916d1b617c18513c1ad19e1cf24023120024920f2182251fd1f41c322e23d20c19b1aa17919216a161,
0x5ec5bb7747437126e16b067f7a568c65b78175071f6ee6bd5c859756653550462a5f907804706c04403b00a0750f20a9,
0x7066a47997376d56733ad4d34a247144040f3de2e92b828725637c34b31a4f74c64954644334023d158a55952864e61d,
0x4273c54ba2c42623572f52933883263ea4df47d41b3b94ae44c5106055a35416365d457278d72b6c966775c6fa698768,
0x98f95e92da53a229f19c0b79b48b17ae6ab5a84baac0cbdbd01cd0c9fc6ec3d5e057e51c6115af54d6424583f64eb489,
0x50a59d63056cc7bc4ac19be8bb7cddcaca60b86b55b24af3ac2a9199c96b93a909a2f9fe9cd8d88a78768458147e37b2,
0x38248f3cb45e4f142d4c03fc6485846175535e65225b56aa73d67970c79f6db76e6f47876c37566927256615ff53b5ce,
0xbeec81bbdc50ce3b2aa66af9b8cac8b5ba97a35971a049409d390f9a23b34464d94154a83e44772be35128d32025c2ef,
0x8878257e987c7b884b8de81a8ad9baa4d989a1c9589eb927b73aafb42a7eb11ba4ae0bd5c68cfbc37ccac06c99c1fcb2,
0xbf9ceec8cc2abc8cbdc8ec2cbcacbfc5dbfbcf0b68b06aa4b99b37ad5a73a429e097e91ca119af94d7c38b88567f48e9,
0xe11000d407d04c06d04103c00b0720ec0f10ae11d1100df12294ba409de97c91aa0f9adad3a71b66b04aa2b97b35c5b,
0x1b01a31721b517f1841412482122171d42432362051c422b2382072261fa1f51741931671621311981a50cf09e105112,
0x62b5fa5c95984d44a34724414103df3ae2ea2b928825737d34c31b3d04f64c54944634324015eb5ba58955852764d61c,
0x4b35d957751560a5a854663b7616ff69d7927306ce66c6af67e7a47737427116e07517206ef6be68d65c782567536505,
0x6d066e76370169f51760c5aa54863d5db5793f14e64844223c04b54532c926735c2fa29838d32b4513ef4e44824203be,
0x7e47b39bf98e95d92ca52a219f0a83ba9b78b47b16ae5ab4c9ec6dc3cc0bbdad00ccfbe9bb8cdecadc7cc4bc1a794732,
0x4314003cf4f54c449355752664c61b5ea5b9588b56b25af4ac3a92a61b8796c93b90aa309ff9ce99d8d98a8877846815,
0x6df6ae67d7216f06bf68e65d78375256853750662c5fb5ca5993af4d54a44734424113e034d31c2eb2ba28925837e462,
0x5446395d75755136085a672e6cc66a75f6fd69b7906707657036a17967346d25ac54a63f5dd57b51960e7a3772741710,
0x7e57b48da8a998d95c92ba51a209ef9be4e84864243c24b74553f32c726535a2f829638b3294b144f3ed4e248041e3bc,
0xab3ccec9dc6cc3bc0abd9cffc4cc1bbeabb9cdfcaec7da93a62b88b57b26af5ac4a31a009cf99e96d93c90b878847816,
0x4bc3f848b3c745a61354f5e251e5b164458073967570879b6d776a6a66f878b6c775a696729665a82ba8b77b46b15ae4,
0x9139a68b17ed8807bc84f8e281e57060353f5d250e5a16343e847b3b744a4dd4194ac2602f33862c23552913244ed429,
0xba0adcb6faabb3ea7ac33cc6c02c95bd1c64cf7bf2c85bc1c54ce7c23cb6a6aafdb90accb5fa9bb2ea39975a089449d7,
0x8858237c1949a3e9dc97a918a0d9abb33ad1a6fb64b02aa0b95bc6cbbc59bf7cecc8ac289e79239b6a49985a18954b0d,
0xe31010d80d009f109114c5fbfdcf2c90c2ebcccc1b9bb39ad7a75b6ab08aa698091ea139b194fa449e28b68547f28e7,
0xdd1210e80f01a11701b417b18313f1ac24720e2161d223f2342031f61c522f23a2092271fe19c1a717619416b163132,
0x3f53272c52633582f629438941c3ba4af44d3eb4e047e5116065a45426375d557304503d00c07607b04a06e0ac11910e,
0x8db8aa87984881775d6fb69978e72c6ca6687056a37987366d467276754c6415df57d51b6105ae4ea4884263c44b9457,
0xab2a81ccdc9cc6bc3ac09bd8cfec7ec4dc1cbebbbace0cafaf6ac5a94a63b89b58b2796e93d90ca32a019d099f7e67b5,
0x76d6a973c67870b79e7576937266626f57886c453c5cf50b59e63156d60092aa50a1f9ee9bd98c95bba7b76b45b14ae3,
0xc67cfac364783b44474da4164a93e525d2f03832bf35228e32145d4f042c4bf3fb48e3ca6475836165525e55215b46da,
0x9109a3a36972a059419d484c8df81b8ae7ea87d7b9a4c988a1b9579ea9269b9adfb72aaeb41a7db10ba3cc9c05c98bd4,
0xa469e49829208527f08e58838217bf8b4947a3c9da978916a0b9a9befc82bbec51ce4c20cb3b2ba67afab8dac9b5ca98,
0x106b93b31acfa6db62b00a9ec88c26bc4cb9c57bf5ceac30bcecc3c61bffcf4c92a77b6cb0aaa8b9db3bad9a159b3951,
0x13d1af19f16e1b32151d02422322012462111c622c23c20b2281fb1f71991a91781951681641331160e51020d50d10a0,
0x5b858767c7a277174070f6de6ad7847537226f16c068f65e04806f04203e00d0730791200eb0ef0aa11c10c0db17e182,
0x5cb59a56953850762d4744434123e13b04d64a52ec2bb28a25937f34e31d4303ff3ce4f44c349246155652564b61a5e9,
0x5fc]
def sel : ℕ→ℕ := fixedWidth 12 selA
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem fromGate (k:ℕ) (h:Gate4 (digit 7 (k) 0) (digit 7 (k) 1) (digit 7 (k) 2) (digit 7 (k) 3)) : Irreducible (wordPoly 7 4 k) := by
  have h' := form4 (word_monic (q:=7) 4 k) (word_degree (q:=7) 4 k)
  have he : wordPoly 7 4 k = P4 (digit 7 (k) 0) (digit 7 (k) 1) (digit 7 (k) 2) (digit 7 (k) 3) := by norm_num [word_coeff,vals] at h'; exact h'
  rw [he]; exact irr4 h
def ix (i:ℕ) := sel i/49 % 68
def v (i:ℕ) := digitNat 7 (sel i) 1
def b (i:ℕ) := digitNat 7 (sel i) 0
def primeTest (i:ℕ) : Prop := Gate4 (digit 7 (codeL i) 0) (digit 7 (codeL i) 1) (digit 7 (codeL i) 2) (digit 7 (codeL i) 3) ∧ Gate4 (digit 7 (codeR i) 0) (digit 7 (codeR i) 1) (digit 7 (codeR i) 2) (digit 7 (codeR i) 3)
instance (i:ℕ) : Decidable (primeTest i) := by unfold primeTest Gate4; infer_instance
def rowTest (i:ℕ) : Prop := (v i:ZMod 7) ≠ 0 ∧ ∀ j:Fin 4,
  (rowN 7 4 (codeL (ix i)) (v i) (b i) j.val + rowN 7 4 (codeR (ix i)) (v i) (b i) j.val) % 7 = digitNat 7 i j.val
instance (i:ℕ) : Decidable (rowTest i) := by unfold rowTest; infer_instance
end FqCertV3.SevenLow4



open Polynomial FqSmallGate FqMonicThreeOrbit
namespace FqCertV3.SevenLow4
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem primeTestB1 : span primeTest 0 68 :=
  bisect (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))) (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem primeTestRoot : span primeTest 0 68 :=
  primeTestB1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem primeTestAll : ∀ i : Fin 68, primeTest i.val := by simpa only [span,Nat.zero_add] using primeTestRoot
end FqCertV3.SevenLow4



open Polynomial FqSmallGate FqMonicThreeOrbit
namespace FqCertV3.SevenLow4
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB1 : span rowTest 0 150 :=
  bisect (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))) (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB2 : span rowTest 150 150 :=
  bisect (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))) (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB3 : span rowTest 300 150 :=
  bisect (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))) (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB4 : span rowTest 450 150 :=
  bisect (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))) (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB5 : span rowTest 600 150 :=
  bisect (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))) (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB6 : span rowTest 750 150 :=
  bisect (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))) (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB7 : span rowTest 900 150 :=
  bisect (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))) (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB8 : span rowTest 1050 150 :=
  bisect (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))) (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB9 : span rowTest 1200 150 :=
  bisect (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))) (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB10 : span rowTest 1350 150 :=
  bisect (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))) (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB11 : span rowTest 1500 150 :=
  bisect (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))) (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB12 : span rowTest 1650 150 :=
  bisect (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))) (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB13 : span rowTest 1800 150 :=
  bisect (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))) (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB14 : span rowTest 1950 150 :=
  bisect (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))) (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB15 : span rowTest 2100 150 :=
  bisect (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))) (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB16 : span rowTest 2250 151 :=
  bisect (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))) (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestRoot : span rowTest 0 2401 :=
  bisect (bisect (bisect (bisect (rowTestB1) (rowTestB2)) (bisect (rowTestB3) (rowTestB4))) (bisect (bisect (rowTestB5) (rowTestB6)) (bisect (rowTestB7) (rowTestB8)))) (bisect (bisect (bisect (rowTestB9) (rowTestB10)) (bisect (rowTestB11) (rowTestB12))) (bisect (bisect (rowTestB13) (rowTestB14)) (bisect (rowTestB15) (rowTestB16))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem rowTestAll : ∀ i : Fin 2401, rowTest i.val := by simpa only [span,Nat.zero_add] using rowTestRoot
end FqCertV3.SevenLow4



open Polynomial FqSmallGate FqMonicThreeOrbit
namespace FqCertV3.Q7N7
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem exact_three (f:(ZMod 7)[X]) (hm:f.Monic) (hn:f.natDegree=7) :
    ∃ g h k:(ZMod 7)[X],g.Monic ∧ h.Monic ∧ k.Monic ∧ Irreducible g ∧
      Irreducible h ∧ Irreducible k ∧ f=g+h+k := by
  apply cover_of_codes (q:=7) (n:=7) (s:=4) (by decide)
    (fun i:Fin 13 => SevenHigh7.code i.val) (fun i:Fin 68 => SevenLow4.codeL i.val)
    (fun i => SevenLow4.codeR i.val) _ _ _ _ _ f hm hn
  · intro i; exact SevenHigh7.fromGate _ (SevenHigh7.primeTestAll i)
  · intro i; exact SevenLow4.fromGate _ (SevenLow4.primeTestAll i).1
  · intro i; exact SevenLow4.fromGate _ (SevenLow4.primeTestAll i).2
  · intro t
    obtain ⟨hz,hh⟩ := SevenHigh7.rowTestAll t
    refine ⟨⟨SevenHigh7.ix t.val,Nat.mod_lt _ (by decide)⟩, (SevenHigh7.v t.val:ZMod 7), (SevenHigh7.b t.val:ZMod 7), hz, ?_⟩
    intro j; rw [←cast_rowN]; exact zmod_of_mod_eq (hh j)
  · intro t
    obtain ⟨hz,hl⟩ := SevenLow4.rowTestAll t
    refine ⟨⟨SevenLow4.ix t.val,Nat.mod_lt _ (by decide)⟩, (SevenLow4.v t.val:ZMod 7), (SevenLow4.b t.val:ZMod 7), hz, ?_⟩
    intro j; rw [←cast_rowN,←cast_rowN,←Nat.cast_add]; exact zmod_of_mod_eq (hl j)
end FqCertV3.Q7N7
