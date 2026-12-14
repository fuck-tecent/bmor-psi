import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Opt
import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Stage
import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Lower
namespace LR
noncomputable section
def L2_0_0 : List (ℕ × ℕ) := [(9, 351), (10, 348), (10, 349), (10, 350), (10, 351), (10, 352), (11, 201), (11, 344), (11, 347), (11, 348), (11, 349), (11, 350), (11, 351), (11, 352), (12, 200), (12, 201), (12, 342), (12, 343), (12, 344), (12, 345), (12, 347), (12, 348), (12, 349), (12, 350), (12, 351), (12, 352)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L2_0_0 : flags4 150 101 L2_0_0 = taOnes (401 * L2_0_0.length) := by
  rw [← opt4_eq]
  decide +kernel
def L2_0_26 : List (ℕ × ℕ) := [(12, 353), (12, 354), (13, 200), (13, 201), (13, 344), (13, 345), (13, 347), (13, 348), (13, 349), (13, 350), (13, 351), (13, 352), (13, 353), (13, 354), (19, 93), (19, 351), (20, 91), (20, 92), (20, 93), (20, 341), (20, 342), (20, 343), (20, 344), (20, 350), (20, 351), (20, 352)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L2_0_26 : flags4 150 101 L2_0_26 = taOnes (401 * L2_0_26.length) := by
  rw [← opt4_eq]
  decide +kernel
def L2_0_52 : List (ℕ × ℕ) := [(21, 91), (21, 92), (21, 93), (21, 94), (21, 96), (21, 100), (21, 341), (21, 342), (21, 343), (21, 344), (21, 345), (21, 347), (21, 348), (21, 349), (21, 350), (21, 351), (21, 352), (22, 93), (22, 94), (22, 96), (22, 100), (22, 341), (22, 342), (22, 343), (22, 344), (22, 345)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L2_0_52 : flags4 150 101 L2_0_52 = taOnes (401 * L2_0_52.length) := by
  rw [← opt4_eq]
  decide +kernel
def L2_0_78 : List (ℕ × ℕ) := [(22, 347), (22, 348), (22, 349), (22, 350), (22, 351)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L2_0_78 : flags4 150 101 L2_0_78 = taOnes (401 * L2_0_78.length) := by
  rw [← opt4_eq]
  decide +kernel
def p2_0 : List (ℕ × ℕ) := L2_0_0 ++ L2_0_26 ++ L2_0_52 ++ L2_0_78
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma first_p2_0 : taFlags 150 101 0 26 + lowBits 0 26 p2_0 = taOnes (401 * 26) := by
  rw [← optFlags_eq]
  decide +kernel
def L2_1_0 : List (ℕ × ℕ) := [(48, 223), (48, 227), (48, 230), (48, 373), (48, 374), (48, 380), (49, 223), (49, 227), (49, 230), (49, 373), (49, 374), (49, 380), (50, 230), (50, 373), (50, 380)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L2_1_0 : flags4 150 101 L2_1_0 = taOnes (401 * L2_1_0.length) := by
  rw [← opt4_eq]
  decide +kernel
def p2_1 : List (ℕ × ℕ) := L2_1_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma first_p2_1 : taFlags 150 101 26 26 + lowBits 26 26 p2_1 = taOnes (401 * 26) := by
  rw [← optFlags_eq]
  decide +kernel
def L2_2_0 : List (ℕ × ℕ) := [(57, 122), (57, 123), (57, 371), (57, 372), (57, 373), (57, 374), (57, 375), (57, 376), (57, 377), (57, 380), (58, 122), (58, 123), (58, 223), (58, 371), (58, 372), (58, 373), (58, 374), (58, 375), (58, 376), (58, 377), (58, 380), (59, 122), (59, 372), (59, 373), (59, 374), (59, 375)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L2_2_0 : flags4 150 101 L2_2_0 = taOnes (401 * L2_2_0.length) := by
  rw [← opt4_eq]
  decide +kernel
def L2_2_26 : List (ℕ × ℕ) := [(59, 376), (59, 380), (60, 373), (66, 215), (67, 65), (67, 208), (67, 212), (67, 213), (67, 214), (67, 215), (67, 216), (68, 64), (68, 65), (68, 208), (68, 211), (68, 212), (68, 213), (68, 214), (68, 215), (68, 216), (68, 217), (68, 365), (69, 64), (69, 65), (69, 208), (69, 211)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L2_2_26 : flags4 150 101 L2_2_26 = taOnes (401 * L2_2_26.length) := by
  rw [← opt4_eq]
  decide +kernel
def L2_2_52 : List (ℕ × ℕ) := [(69, 212), (69, 213), (69, 214), (69, 215), (69, 216), (69, 217), (76, 208), (76, 215), (76, 358), (77, 208), (77, 214), (77, 215), (77, 358), (77, 361), (77, 365)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L2_2_52 : flags4 150 101 L2_2_52 = taOnes (401 * L2_2_52.length) := by
  rw [← opt4_eq]
  decide +kernel
def p2_2 : List (ℕ × ℕ) := L2_2_0 ++ L2_2_26 ++ L2_2_52
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma first_p2_2 : taFlags 150 101 52 26 + lowBits 52 26 p2_2 = taOnes (401 * 26) := by
  rw [← optFlags_eq]
  decide +kernel
def L2_3_0 : List (ℕ × ℕ) := [(78, 208), (78, 214), (78, 215), (78, 358), (78, 361), (78, 365)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L2_3_0 : flags4 150 101 L2_3_0 = taOnes (401 * L2_3_0.length) := by
  rw [← opt4_eq]
  decide +kernel
def p2_3 : List (ℕ × ℕ) := L2_3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma first_p2_3 : taFlags 150 101 78 26 + lowBits 78 26 p2_3 = taOnes (401 * 26) := by
  rw [← optFlags_eq]
  decide +kernel
end
end LR
