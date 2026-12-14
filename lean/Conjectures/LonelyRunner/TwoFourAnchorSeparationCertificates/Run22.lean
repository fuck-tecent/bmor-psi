import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Opt
import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Stage
import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Lower
namespace LR
noncomputable section
def L2_8_0 : List (ℕ × ℕ) := [(216, 223), (216, 373), (217, 223), (217, 366), (217, 373), (218, 122), (218, 223), (218, 224), (218, 373), (219, 223), (225, 115), (225, 116), (225, 119), (225, 121), (225, 122), (225, 123), (225, 124), (225, 125), (225, 364), (225, 365), (225, 366), (225, 367), (225, 368), (225, 369), (225, 370), (225, 373)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L2_8_0 : flags4 150 101 L2_8_0 = taOnes (401 * L2_8_0.length) := by
  rw [← opt4_eq]
  decide +kernel
def L2_8_26 : List (ℕ × ℕ) := [(226, 115), (226, 116), (226, 119), (226, 121), (226, 122), (226, 123), (226, 124), (226, 125), (226, 364), (226, 365), (226, 366), (226, 367), (226, 368), (226, 369), (226, 370), (226, 373), (226, 374), (226, 375), (227, 115), (227, 122), (227, 123), (227, 124), (227, 125), (227, 365), (227, 366), (227, 367)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L2_8_26 : flags4 150 101 L2_8_26 = taOnes (401 * L2_8_26.length) := by
  rw [← opt4_eq]
  decide +kernel
def L2_8_52 : List (ℕ × ℕ) := [(227, 368), (227, 369), (227, 370), (227, 373), (227, 374), (227, 375)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L2_8_52 : flags4 150 101 L2_8_52 = taOnes (401 * L2_8_52.length) := by
  rw [← opt4_eq]
  decide +kernel
def p2_8 : List (ℕ × ℕ) := L2_8_0 ++ L2_8_26 ++ L2_8_52
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma first_p2_8 : taFlags 150 101 208 26 + lowBits 208 26 p2_8 = taOnes (401 * 26) := by
  rw [← optFlags_eq]
  decide +kernel
def L2_9_0 : List (ℕ × ℕ) := [(243, 351), (244, 201), (244, 349), (244, 350), (244, 351), (244, 358), (245, 198), (245, 199), (245, 200), (245, 201), (245, 202), (245, 348), (245, 349), (245, 350), (245, 351), (245, 352), (245, 354), (245, 355), (245, 356), (245, 357), (245, 358), (245, 359), (245, 360), (246, 198), (246, 199), (246, 200)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L2_9_0 : flags4 150 101 L2_9_0 = taOnes (401 * L2_9_0.length) := by
  rw [← opt4_eq]
  decide +kernel
def L2_9_26 : List (ℕ × ℕ) := [(246, 201), (246, 202), (246, 349), (246, 350), (246, 351), (246, 352), (246, 354), (246, 355), (246, 356), (246, 357), (246, 358), (246, 359), (246, 360), (252, 100), (253, 100), (253, 201), (253, 348), (253, 349), (253, 350), (253, 351), (254, 87), (254, 100), (254, 101), (254, 103), (254, 201), (254, 348)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L2_9_26 : flags4 150 101 L2_9_26 = taOnes (401 * L2_9_26.length) := by
  rw [← opt4_eq]
  decide +kernel
def L2_9_52 : List (ℕ × ℕ) := [(254, 349), (254, 350), (254, 351), (254, 352), (255, 100), (255, 348), (255, 349), (255, 350), (255, 351), (255, 352)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L2_9_52 : flags4 150 101 L2_9_52 = taOnes (401 * L2_9_52.length) := by
  rw [← opt4_eq]
  decide +kernel
def p2_9 : List (ℕ × ℕ) := L2_9_0 ++ L2_9_26 ++ L2_9_52
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma first_p2_9 : taFlags 150 101 234 26 + lowBits 234 26 p2_9 = taOnes (401 * 26) := by
  rw [← optFlags_eq]
  decide +kernel
def L2_10_0 : List (ℕ × ℕ) := [(272, 87), (272, 236), (272, 237), (272, 238), (272, 239), (272, 240), (273, 84), (273, 86), (273, 87), (273, 100), (273, 236), (273, 237), (273, 238), (273, 239), (273, 240), (273, 387), (274, 87), (274, 237), (274, 238), (274, 239), (274, 240), (274, 387), (275, 87), (281, 228), (281, 229), (281, 230)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L2_10_0 : flags4 150 101 L2_10_0 = taOnes (401 * L2_10_0.length) := by
  rw [← opt4_eq]
  decide +kernel
def L2_10_26 : List (ℕ × ℕ) := [(281, 231), (281, 232), (281, 233), (281, 234), (281, 236), (281, 237), (281, 238), (281, 239), (281, 386), (281, 387), (281, 388), (281, 389), (281, 390), (282, 228), (282, 229), (282, 230), (282, 231), (282, 232), (282, 233), (282, 234), (282, 236), (282, 237), (282, 238), (282, 239), (282, 240), (282, 386)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L2_10_26 : flags4 150 101 L2_10_26 = taOnes (401 * L2_10_26.length) := by
  rw [← opt4_eq]
  decide +kernel
def L2_10_52 : List (ℕ × ℕ) := [(282, 387), (282, 388), (282, 389), (282, 390), (283, 230), (283, 237), (283, 238), (283, 239), (283, 387), (284, 237)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L2_10_52 : flags4 150 101 L2_10_52 = taOnes (401 * L2_10_52.length) := by
  rw [← opt4_eq]
  decide +kernel
def p2_10 : List (ℕ × ℕ) := L2_10_0 ++ L2_10_26 ++ L2_10_52
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma first_p2_10 : taFlags 150 101 260 26 + lowBits 260 26 p2_10 = taOnes (401 * 26) := by
  rw [← optFlags_eq]
  decide +kernel
def L2_11_0 : List (ℕ × ℕ) := [(300, 62), (300, 63), (300, 64), (300, 65), (300, 72), (300, 213), (300, 214), (300, 215), (300, 218), (300, 219), (300, 220), (300, 221), (300, 222), (300, 223), (301, 62), (301, 63), (301, 64), (301, 65), (301, 66), (301, 68), (301, 71), (301, 72), (301, 213), (301, 214), (301, 215), (301, 218)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L2_11_0 : flags4 150 101 L2_11_0 = taOnes (401 * L2_11_0.length) := by
  rw [← opt4_eq]
  decide +kernel
def L2_11_26 : List (ℕ × ℕ) := [(301, 219), (301, 220), (301, 221), (301, 222), (301, 223), (301, 224), (302, 62), (302, 63), (302, 64), (302, 65), (302, 66), (302, 68), (302, 71), (302, 72), (302, 215), (302, 218), (302, 219), (302, 220), (302, 221), (302, 222), (302, 223), (302, 224), (308, 365), (309, 65), (309, 215), (309, 364)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L2_11_26 : flags4 150 101 L2_11_26 = taOnes (401 * L2_11_26.length) := by
  rw [← opt4_eq]
  decide +kernel
def L2_11_52 : List (ℕ × ℕ) := [(309, 365), (310, 215), (310, 222), (310, 365), (311, 215), (311, 365)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L2_11_52 : flags4 150 101 L2_11_52 = taOnes (401 * L2_11_52.length) := by
  rw [← opt4_eq]
  decide +kernel
def p2_11 : List (ℕ × ℕ) := L2_11_0 ++ L2_11_26 ++ L2_11_52
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma first_p2_11 : taFlags 150 101 286 26 + lowBits 286 26 p2_11 = taOnes (401 * 26) := by
  rw [← optFlags_eq]
  decide +kernel
end
end LR
