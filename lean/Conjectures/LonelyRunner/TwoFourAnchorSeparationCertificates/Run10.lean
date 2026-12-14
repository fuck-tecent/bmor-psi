import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Opt
import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Stage
import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Lower
namespace LR
noncomputable section
def L1_0_0 : List (ℕ × ℕ) := [(20, 334), (20, 335), (20, 336), (21, 243), (21, 244), (21, 245), (21, 334), (21, 335), (21, 336), (21, 337), (21, 338), (22, 243), (22, 244), (22, 245), (22, 335), (22, 336), (22, 337), (22, 338)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L1_0_0 : flags4 71 234 L1_0_0 = taOnes (401 * L1_0_0.length) := by
  rw [← opt4_eq]
  decide +kernel
def p1_0 : List (ℕ × ℕ) := L1_0_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma first_p1_0 : taFlags 71 234 0 26 + lowBits 0 26 p1_0 = taOnes (401 * 26) := by
  rw [← optFlags_eq]
  decide +kernel
def L1_1_0 : List (ℕ × ℕ) := [(30, 5), (31, 78), (39, 196), (40, 196), (40, 199), (48, 31), (48, 32), (48, 151), (48, 266), (48, 267), (48, 268), (48, 269), (48, 360), (48, 361), (48, 362), (49, 31), (49, 32), (49, 151), (49, 266), (49, 267), (49, 268), (49, 269), (49, 270), (49, 271), (49, 360), (49, 361)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L1_1_0 : flags4 71 234 L1_1_0 = taOnes (401 * L1_1_0.length) := by
  rw [← opt4_eq]
  decide +kernel
def L1_1_26 : List (ℕ × ℕ) := [(49, 362), (50, 269), (50, 271)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L1_1_26 : flags4 71 234 L1_1_26 = taOnes (401 * L1_1_26.length) := by
  rw [← opt4_eq]
  decide +kernel
def p1_1 : List (ℕ × ℕ) := L1_1_0 ++ L1_1_26
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma first_p1_1 : taFlags 71 234 26 26 + lowBits 26 26 p1_1 = taOnes (401 * 26) := by
  rw [← optFlags_eq]
  decide +kernel
def L1_2_0 : List (ℕ × ℕ) := [(57, 31), (57, 32), (57, 222), (58, 31), (58, 32), (58, 33), (58, 222), (58, 340), (59, 33), (67, 390), (68, 83), (68, 201), (68, 390), (68, 391), (68, 392), (69, 201), (69, 391), (69, 392), (76, 152), (76, 154), (77, 61), (77, 62), (77, 63), (77, 152), (77, 153), (77, 154)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L1_2_0 : flags4 71 234 L1_2_0 = taOnes (401 * L1_2_0.length) := by
  rw [← opt4_eq]
  decide +kernel
def L1_2_26 : List (ℕ × ℕ) := [(77, 155), (77, 156), (77, 157), (77, 272), (77, 391), (77, 392)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L1_2_26 : flags4 71 234 L1_2_26 = taOnes (401 * L1_2_26.length) := by
  rw [← opt4_eq]
  decide +kernel
def p1_2 : List (ℕ × ℕ) := L1_2_0 ++ L1_2_26
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma first_p1_2 : taFlags 71 234 52 26 + lowBits 52 26 p1_2 = taOnes (401 * 26) := by
  rw [← optFlags_eq]
  decide +kernel
def L1_3_0 : List (ℕ × ℕ) := [(78, 61), (78, 62), (78, 63), (78, 154), (78, 155), (78, 156), (78, 157), (78, 272), (78, 391), (78, 392), (86, 224), (86, 227), (87, 227), (95, 345), (96, 17)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L1_3_0 : flags4 71 234 L1_3_0 = taOnes (401 * L1_3_0.length) := by
  rw [← opt4_eq]
  decide +kernel
def p1_3 : List (ℕ × ℕ) := L1_3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma first_p1_3 : taFlags 71 234 78 26 + lowBits 78 26 p1_3 = taOnes (401 * 26) := by
  rw [← optFlags_eq]
  decide +kernel
end
end LR
