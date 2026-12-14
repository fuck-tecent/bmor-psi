import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Opt
import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Stage
import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Lower
namespace LR
noncomputable section
def L2_12_0 : List (ℕ × ℕ) := [(328, 100), (328, 101), (328, 349), (328, 351), (329, 100), (329, 101), (329, 251), (329, 349), (329, 351), (330, 101), (330, 251), (337, 94), (337, 98), (337, 100), (337, 101), (337, 250), (337, 251), (337, 252), (337, 253), (337, 254)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L2_12_0 : flags4 150 101 L2_12_0 = taOnes (401 * L2_12_0.length) := by
  rw [← opt4_eq]
  decide +kernel
def p2_12 : List (ℕ × ℕ) := L2_12_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma first_p2_12 : taFlags 150 101 312 26 + lowBits 312 26 p2_12 = taOnes (401 * 26) := by
  rw [← optFlags_eq]
  decide +kernel
def L2_13_0 : List (ℕ × ℕ) := [(338, 94), (338, 98), (338, 100), (338, 101), (338, 102), (338, 103), (338, 244), (338, 250), (338, 251), (338, 252), (338, 253), (338, 254), (339, 101), (339, 102), (339, 103), (339, 251), (339, 252), (339, 253), (339, 254), (340, 101), (354, 86), (355, 83), (355, 84), (355, 85), (355, 86), (355, 87)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L2_13_0 : flags4 150 101 L2_13_0 = taOnes (401 * L2_13_0.length) := by
  rw [← opt4_eq]
  decide +kernel
def L2_13_26 : List (ℕ × ℕ) := [(356, 79), (356, 82), (356, 83), (356, 84), (356, 85), (356, 86), (356, 87), (356, 337), (357, 77), (357, 78), (357, 79), (357, 80), (357, 82), (357, 83), (357, 84), (357, 85), (357, 86), (357, 87), (357, 88), (357, 89), (357, 336), (357, 337), (358, 79), (358, 80), (358, 82), (358, 83)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L2_13_26 : flags4 150 101 L2_13_26 = taOnes (401 * L2_13_26.length) := by
  rw [← opt4_eq]
  decide +kernel
def L2_13_52 : List (ℕ × ℕ) := [(358, 84), (358, 85), (358, 86), (358, 87), (358, 88), (358, 89), (358, 336), (358, 337)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L2_13_52 : flags4 150 101 L2_13_52 = taOnes (401 * L2_13_52.length) := by
  rw [← opt4_eq]
  decide +kernel
def p2_13 : List (ℕ × ℕ) := L2_13_0 ++ L2_13_26 ++ L2_13_52
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma first_p2_13 : taFlags 150 101 338 26 + lowBits 338 26 p2_13 = taOnes (401 * 26) := by
  rw [← optFlags_eq]
  decide +kernel
def L2_14_0 : List (ℕ × ℕ) := [(365, 79), (365, 86), (365, 229), (366, 79), (366, 85), (366, 86), (366, 229), (367, 79), (367, 85), (367, 86), (367, 229), (384, 365), (384, 366), (385, 115), (385, 365), (385, 366), (386, 115), (386, 366)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L2_14_0 : flags4 150 101 L2_14_0 = taOnes (401 * L2_14_0.length) := by
  rw [← opt4_eq]
  decide +kernel
def p2_14 : List (ℕ × ℕ) := L2_14_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma first_p2_14 : taFlags 150 101 364 26 + lowBits 364 26 p2_14 = taOnes (401 * 26) := by
  rw [← optFlags_eq]
  decide +kernel
def L2_15_0 : List (ℕ × ℕ) := [(393, 114), (393, 115), (393, 116), (393, 117), (393, 118), (393, 359), (393, 363), (393, 365), (393, 366), (394, 108), (394, 114), (394, 115), (394, 116), (394, 117), (394, 118), (394, 359), (394, 363), (394, 365), (394, 366), (394, 367), (394, 368), (395, 115), (395, 116), (395, 117), (395, 118), (395, 366)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L2_15_0 : flags4 150 101 L2_15_0 = taOnes (401 * L2_15_0.length) := by
  rw [← opt4_eq]
  decide +kernel
def L2_15_26 : List (ℕ × ℕ) := [(395, 367), (395, 368), (396, 366)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L2_15_26 : flags4 150 101 L2_15_26 = taOnes (401 * L2_15_26.length) := by
  rw [← opt4_eq]
  decide +kernel
def p2_15 : List (ℕ × ℕ) := L2_15_0 ++ L2_15_26
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma first_p2_15 : taFlags 150 101 390 11 + lowBits 390 11 p2_15 = taOnes (401 * 11) := by
  rw [← optFlags_eq]
  decide +kernel
end
end LR
