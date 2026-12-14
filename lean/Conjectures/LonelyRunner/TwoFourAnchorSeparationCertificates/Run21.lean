import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Opt
import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Stage
import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Lower
namespace LR
noncomputable section
def L2_4_0 : List (ℕ × ℕ) := [(104, 87), (104, 91), (104, 93), (104, 94), (104, 237), (104, 238), (104, 239), (104, 240), (104, 241), (104, 243), (104, 244), (104, 245), (104, 246), (104, 247), (105, 87), (105, 91), (105, 93), (105, 94), (105, 95), (105, 96), (105, 236), (105, 237), (105, 238), (105, 239), (105, 240), (105, 241)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L2_4_0 : flags4 150 101 L2_4_0 = taOnes (401 * L2_4_0.length) := by
  rw [← opt4_eq]
  decide +kernel
def L2_4_26 : List (ℕ × ℕ) := [(105, 243), (105, 244), (105, 245), (105, 246), (105, 247), (106, 94), (106, 95), (106, 96), (106, 236), (106, 237), (106, 238), (106, 244), (106, 245), (106, 246), (106, 247), (107, 94), (107, 237), (113, 234), (113, 235), (113, 236), (113, 237), (113, 238), (113, 239), (113, 240), (113, 241), (113, 243)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L2_4_26 : flags4 150 101 L2_4_26 = taOnes (401 * L2_4_26.length) := by
  rw [← opt4_eq]
  decide +kernel
def L2_4_52 : List (ℕ × ℕ) := [(113, 244), (113, 387), (113, 388), (114, 234), (114, 235), (114, 236), (114, 237), (114, 238), (114, 239), (114, 240), (114, 241), (114, 243), (114, 244), (114, 245), (114, 246), (114, 387), (114, 388), (115, 236), (115, 237), (115, 238), (115, 239), (115, 240), (115, 241), (115, 244), (115, 387), (116, 236)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L2_4_52 : flags4 150 101 L2_4_52 = taOnes (401 * L2_4_52.length) := by
  rw [← opt4_eq]
  decide +kernel
def L2_4_78 : List (ℕ × ℕ) := [(116, 237), (116, 238), (116, 239), (116, 240), (117, 237)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L2_4_78 : flags4 150 101 L2_4_78 = taOnes (401 * L2_4_78.length) := by
  rw [← opt4_eq]
  decide +kernel
def p2_4 : List (ℕ × ℕ) := L2_4_0 ++ L2_4_26 ++ L2_4_52 ++ L2_4_78
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma first_p2_4 : taFlags 150 101 104 26 + lowBits 104 26 p2_4 = taOnes (401 * 26) := by
  rw [← optFlags_eq]
  decide +kernel
def L2_5_0 : List (ℕ × ℕ) := [(131, 222), (132, 69), (132, 70), (132, 71), (132, 72), (132, 220), (132, 221), (132, 222), (133, 69), (133, 70), (133, 71), (133, 72), (133, 73), (133, 79), (133, 220), (133, 221), (133, 222), (133, 223), (133, 225), (133, 229), (134, 69), (134, 70), (134, 71), (134, 72), (134, 73), (134, 222)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L2_5_0 : flags4 150 101 L2_5_0 = taOnes (401 * L2_5_0.length) := by
  rw [← opt4_eq]
  decide +kernel
def L2_5_26 : List (ℕ × ℕ) := [(134, 223), (134, 225), (134, 229), (141, 72), (141, 222), (142, 72), (142, 222), (142, 223), (143, 222), (143, 223)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L2_5_26 : flags4 150 101 L2_5_26 = taOnes (401 * L2_5_26.length) := by
  rw [← opt4_eq]
  decide +kernel
def p2_5 : List (ℕ × ℕ) := L2_5_0 ++ L2_5_26
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma first_p2_5 : taFlags 150 101 130 26 + lowBits 130 26 p2_5 = taOnes (401 * 26) := by
  rw [← optFlags_eq]
  decide +kernel
def L2_6_0 : List (ℕ × ℕ) := [(160, 101), (160, 102), (160, 108), (160, 359), (161, 101), (161, 102), (161, 108), (161, 359), (162, 101), (162, 108), (162, 359), (169, 98), (169, 99), (169, 100), (169, 101), (169, 102), (169, 103), (169, 104), (169, 105), (169, 107), (169, 108), (169, 251), (169, 252), (170, 98), (170, 99), (170, 100)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L2_6_0 : flags4 150 101 L2_6_0 = taOnes (401 * L2_6_0.length) := by
  rw [← opt4_eq]
  decide +kernel
def L2_6_26 : List (ℕ × ℕ) := [(170, 101), (170, 102), (170, 103), (170, 104), (170, 105), (170, 107), (170, 108), (170, 109), (170, 110), (170, 251), (170, 252), (171, 100), (171, 101), (171, 102), (171, 103), (171, 104), (171, 105), (171, 108), (171, 251), (172, 100), (172, 101), (172, 102), (172, 103), (172, 104), (173, 101)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L2_6_26 : flags4 150 101 L2_6_26 = taOnes (401 * L2_6_26.length) := by
  rw [← opt4_eq]
  decide +kernel
def p2_6 : List (ℕ × ℕ) := L2_6_0 ++ L2_6_26
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma first_p2_6 : taFlags 150 101 156 26 + lowBits 156 26 p2_6 = taOnes (401 * 26) := by
  rw [← optFlags_eq]
  decide +kernel
def L2_7_0 : List (ℕ × ℕ) := [(187, 86), (188, 84), (188, 85), (188, 86), (188, 334), (188, 335), (188, 336), (188, 337), (189, 84), (189, 85), (189, 86), (189, 87), (189, 89), (189, 93), (189, 334), (189, 335), (189, 336), (189, 337), (189, 338), (189, 344), (190, 86), (190, 87), (190, 89), (190, 93), (190, 334), (190, 335)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L2_7_0 : flags4 150 101 L2_7_0 = taOnes (401 * L2_7_0.length) := by
  rw [← opt4_eq]
  decide +kernel
def L2_7_26 : List (ℕ × ℕ) := [(190, 336), (190, 337), (190, 338), (197, 86), (197, 337), (198, 86), (198, 87), (198, 237), (198, 239), (198, 337), (199, 86), (199, 87), (199, 237), (199, 239)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma four_L2_7_26 : flags4 150 101 L2_7_26 = taOnes (401 * L2_7_26.length) := by
  rw [← opt4_eq]
  decide +kernel
def p2_7 : List (ℕ × ℕ) := L2_7_0 ++ L2_7_26
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma first_p2_7 : taFlags 150 101 182 26 + lowBits 182 26 p2_7 = taOnes (401 * 26) := by
  rw [← optFlags_eq]
  decide +kernel
end
end LR
