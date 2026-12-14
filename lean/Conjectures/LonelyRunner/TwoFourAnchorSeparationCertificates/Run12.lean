import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Opt
import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Stage
import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Lower
namespace LR
noncomputable section
def L1_8_0 : List (ℕ × ℕ) := [(225, 77), (225, 192), (225, 193), (225, 194), (225, 195), (225, 196), (225, 197), (226, 77), (226, 192), (226, 193), (226, 194), (226, 195), (226, 196), (226, 197), (226, 198), (227, 195), (227, 196), (227, 197), (227, 198)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L1_8_0 : flags4 71 234 L1_8_0 = taOnes (401 * L1_8_0.length) := by
  rw [← opt4_eq]
  decide +kernel
def p1_8 : List (ℕ × ℕ) := L1_8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma first_p1_8 : taFlags 71 234 208 26 + lowBits 208 26 p1_8 = taOnes (401 * 26) := by
  rw [← optFlags_eq]
  decide +kernel
def L1_9_0 : List (ℕ × ℕ) := [(244, 6), (244, 7), (244, 8), (244, 9), (245, 6), (245, 7), (245, 8), (245, 9), (245, 10), (245, 11), (245, 12), (245, 127), (246, 7), (246, 8), (246, 9), (246, 10), (246, 11), (246, 12), (246, 127)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L1_9_0 : flags4 71 234 L1_9_0 = taOnes (401 * L1_9_0.length) := by
  rw [← opt4_eq]
  decide +kernel
def p1_9 : List (ℕ × ℕ) := L1_9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma first_p1_9 : taFlags 71 234 234 26 + lowBits 234 26 p1_9 = taOnes (401 * 26) := by
  rw [← optFlags_eq]
  decide +kernel
def L1_10_0 : List (ℕ × ℕ) := [(281, 10), (281, 11), (281, 12), (281, 13), (281, 14), (281, 15), (281, 296), (282, 10), (282, 11), (282, 12), (282, 13), (282, 14), (282, 15), (282, 16), (282, 296), (283, 13), (283, 14), (283, 15), (283, 16)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L1_10_0 : flags4 71 234 L1_10_0 = taOnes (401 * L1_10_0.length) := by
  rw [← opt4_eq]
  decide +kernel
def p1_10 : List (ℕ × ℕ) := L1_10_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma first_p1_10 : taFlags 71 234 260 26 + lowBits 260 26 p1_10 = taOnes (401 * 26) := by
  rw [← optFlags_eq]
  decide +kernel
def L1_11_0 : List (ℕ × ℕ) := [(300, 225), (300, 226), (300, 227), (300, 228), (301, 225), (301, 226), (301, 227), (301, 228), (301, 229), (301, 230), (301, 231), (301, 346), (302, 226), (302, 227), (302, 228), (302, 229), (302, 230), (302, 231), (302, 346)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L1_11_0 : flags4 71 234 L1_11_0 = taOnes (401 * L1_11_0.length) := by
  rw [← opt4_eq]
  decide +kernel
def p1_11 : List (ℕ × ℕ) := L1_11_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma first_p1_11 : taFlags 71 234 286 26 + lowBits 286 26 p1_11 = taOnes (401 * 26) := by
  rw [← optFlags_eq]
  decide +kernel
end
end LR
