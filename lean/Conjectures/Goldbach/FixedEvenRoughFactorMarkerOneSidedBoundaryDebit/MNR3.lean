import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.MNCheck
noncomputable section
namespace MarkerConst.Numeric

set_option maxHeartbeats 4000000 in
lemma t3_0 : (687346759:ℝ)/1000000000 ≤ term 3 0 β := by
  have he := term0 1 (by norm_num [ν])
  exact Cert.lower he (Wpos 2) 687346759 (by decide +kernel)

set_option maxHeartbeats 4000000 in
lemma t3_1 : term 3 1 β ≤ (1796415421:ℝ)/1000000000 := by
  have he := terms 3 1 β (by norm_num) (by norm_num) 49999
    (by norm_num [ν,β,ρ,min_def]) (by norm_num [ν,β,ρ,min_def])
  exact Cert.upper he (Nat.mul_pos (Wpos 1) (Wpos 2)) 1796415421 (by decide +kernel)

set_option maxHeartbeats 4000000 in
lemma t3_2 : (265586909:ℝ)/1000000000 ≤ term 3 2 β := by
  have he := terms 3 2 β (by norm_num) (by norm_num) 49999
    (by norm_num [ν,β,ρ,min_def]) (by norm_num [ν,β,ρ,min_def])
  exact Cert.lower he (Nat.mul_pos (Wpos 2) (Wpos 1)) 265586909 (by decide +kernel)

set_option maxHeartbeats 4000000 in
lemma t3_2r : term 3 2 ρ ≤ (77843598:ℝ)/1000000000 := by
  have he := terms 3 2 ρ (by norm_num) (by norm_num) 41685
    (by norm_num [ν,β,ρ,min_def]) (by norm_num [ν,β,ρ,min_def])
  exact Cert.upper he (Nat.mul_pos (Wpos 2) (Wpos 1)) 77843598 (by decide +kernel)

lemma t3_3 : term 3 3 β = 0 := by norm_num [term]

lemma row3 : (-921325351:ℝ)/1000000000 ≤ entry 3 := by
  rw [entry]
  linarith only [t3_0, t3_1, t3_2, t3_2r, t3_3]

end MarkerConst.Numeric
