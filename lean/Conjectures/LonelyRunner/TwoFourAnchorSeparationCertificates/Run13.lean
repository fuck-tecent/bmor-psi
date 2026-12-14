import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Opt
import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Stage
import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Lower
namespace LR
noncomputable section
def L1_12_0 : List (ℕ × ℕ) := [(337, 114), (337, 229), (337, 230), (337, 231), (337, 232), (337, 233), (337, 234)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L1_12_0 : flags4 71 234 L1_12_0 = taOnes (401 * L1_12_0.length) := by
  rw [← opt4_eq]
  decide +kernel
def p1_12 : List (ℕ × ℕ) := L1_12_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma first_p1_12 : taFlags 71 234 312 26 + lowBits 312 26 p1_12 = taOnes (401 * 26) := by
  rw [← optFlags_eq]
  decide +kernel
def L1_13_0 : List (ℕ × ℕ) := [(338, 114), (338, 229), (338, 230), (338, 231), (338, 232), (338, 233), (338, 234), (338, 235), (339, 232), (339, 233), (339, 234), (339, 235), (356, 44), (357, 44), (357, 45), (357, 46), (357, 164), (357, 355), (358, 164), (358, 355)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L1_13_0 : flags4 71 234 L1_13_0 = taOnes (401 * L1_13_0.length) := by
  rw [← opt4_eq]
  decide +kernel
def p1_13 : List (ℕ × ℕ) := L1_13_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma first_p1_13 : taFlags 71 234 338 26 + lowBits 338 26 p1_13 = taOnes (401 * 26) := by
  rw [← optFlags_eq]
  decide +kernel
def L1_14_0 : List (ℕ × ℕ) := [(366, 25), (366, 116), (366, 117), (367, 25), (376, 260)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L1_14_0 : flags4 71 234 L1_14_0 = taOnes (401 * L1_14_0.length) := by
  rw [← opt4_eq]
  decide +kernel
def p1_14 : List (ℕ × ℕ) := L1_14_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma first_p1_14 : taFlags 71 234 364 26 + lowBits 364 26 p1_14 = taOnes (401 * 26) := by
  rw [← optFlags_eq]
  decide +kernel
def L1_15_0 : List (ℕ × ℕ) := [(393, 213), (393, 214), (393, 333), (394, 50), (394, 51), (394, 52), (394, 213), (394, 214), (394, 333), (395, 52)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L1_15_0 : flags4 71 234 L1_15_0 = taOnes (401 * L1_15_0.length) := by
  rw [← opt4_eq]
  decide +kernel
def p1_15 : List (ℕ × ℕ) := L1_15_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma first_p1_15 : taFlags 71 234 390 11 + lowBits 390 11 p1_15 = taOnes (401 * 11) := by
  rw [← optFlags_eq]
  decide +kernel
end
end LR
