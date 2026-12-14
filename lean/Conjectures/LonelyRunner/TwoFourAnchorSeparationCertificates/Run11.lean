import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Opt
import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Stage
import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Lower
namespace LR
noncomputable section
def L1_4_0 : List (ℕ × ℕ) := [(104, 85), (104, 86), (104, 87), (104, 88), (104, 178), (104, 179), (104, 180), (105, 85), (105, 86), (105, 87), (105, 88), (105, 89), (105, 178), (105, 179), (105, 180), (106, 87), (106, 88), (106, 89)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L1_4_0 : flags4 71 234 L1_4_0 = taOnes (401 * L1_4_0.length) := by
  rw [← opt4_eq]
  decide +kernel
def p1_4 : List (ℕ × ℕ) := L1_4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma first_p1_4 : taFlags 71 234 104 26 + lowBits 104 26 p1_4 = taOnes (401 * 26) := by
  rw [← optFlags_eq]
  decide +kernel
def L1_5_0 : List (ℕ × ℕ) := [(132, 371), (133, 90), (133, 209), (133, 210), (133, 371), (133, 372), (133, 373), (134, 90), (134, 209), (134, 210), (151, 163)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L1_5_0 : flags4 71 234 L1_5_0 = taOnes (401 * L1_5_0.length) := by
  rw [← opt4_eq]
  decide +kernel
def p1_5 : List (ℕ × ℕ) := L1_5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma first_p1_5 : taFlags 71 234 130 26 + lowBits 130 26 p1_5 = taOnes (401 * 26) := by
  rw [← optFlags_eq]
  decide +kernel
def L1_6_0 : List (ℕ × ℕ) := [(160, 398), (161, 306), (161, 307), (161, 398), (169, 68), (169, 259), (170, 68), (170, 259), (170, 377), (170, 378), (170, 379), (171, 379)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L1_6_0 : flags4 71 234 L1_6_0 = taOnes (401 * L1_6_0.length) := by
  rw [← opt4_eq]
  decide +kernel
def p1_6 : List (ℕ × ℕ) := L1_6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma first_p1_6 : taFlags 71 234 156 26 + lowBits 156 26 p1_6 = taOnes (401 * 26) := by
  rw [← optFlags_eq]
  decide +kernel
def L1_7_0 : List (ℕ × ℕ) := [(188, 188), (188, 189), (188, 190), (188, 191), (189, 188), (189, 189), (189, 190), (189, 191), (189, 192), (189, 193), (189, 194), (189, 309), (190, 189), (190, 190), (190, 191), (190, 192), (190, 193), (190, 194), (190, 309)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L1_7_0 : flags4 71 234 L1_7_0 = taOnes (401 * L1_7_0.length) := by
  rw [← opt4_eq]
  decide +kernel
def p1_7 : List (ℕ × ℕ) := L1_7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma first_p1_7 : taFlags 71 234 182 26 + lowBits 182 26 p1_7 = taOnes (401 * 26) := by
  rw [← optFlags_eq]
  decide +kernel
end
end LR
