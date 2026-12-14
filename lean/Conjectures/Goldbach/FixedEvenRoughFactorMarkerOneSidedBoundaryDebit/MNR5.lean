import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.MNCheck
noncomputable section
namespace MarkerConst.Numeric

set_option maxHeartbeats 4000000 in
lemma t5_0 : (914452:ℝ)/1000000000 ≤ term 5 0 β := by
  have he := term0 3 (by norm_num [ν])
  exact Cert.lower he (Wpos 4) 914452 (by decide +kernel)

set_option maxHeartbeats 4000000 in
lemma t5_1 : term 5 1 β ≤ (4572346:ℝ)/1000000000 := by
  have he := terms 5 1 β (by norm_num) (by norm_num) 33480
    (by norm_num [ν,β,ρ,min_def]) (by norm_num [ν,β,ρ,min_def])
  exact Cert.upper he (Nat.mul_pos (Wpos 1) (Wpos 4)) 4572346 (by decide +kernel)

set_option maxHeartbeats 4000000 in
lemma t5_2 : (9144485:ℝ)/1000000000 ≤ term 5 2 β := by
  have he := terms 5 2 β (by norm_num) (by norm_num) 49999
    (by norm_num [ν,β,ρ,min_def]) (by norm_num [ν,β,ρ,min_def])
  exact Cert.lower he (Nat.mul_pos (Wpos 2) (Wpos 3)) 9144485 (by decide +kernel)

set_option maxHeartbeats 4000000 in
lemma t5_2r : term 5 2 ρ ≤ (6272409:ℝ)/1000000000 := by
  have he := terms 5 2 ρ (by norm_num) (by norm_num) 41685
    (by norm_num [ν,β,ρ,min_def]) (by norm_num [ν,β,ρ,min_def])
  exact Cert.upper he (Nat.mul_pos (Wpos 2) (Wpos 3)) 6272409 (by decide +kernel)

set_option maxHeartbeats 4000000 in
lemma t5_3 : term 5 3 β ≤ (11:ℝ)/1000000000 := by
  have he := terms 5 3 β (by norm_num) (by norm_num) 49999
    (by norm_num [ν,β,ρ,min_def]) (by norm_num [ν,β,ρ,min_def])
  exact Cert.upper he (Nat.mul_pos (Wpos 3) (Wpos 2)) 11 (by decide +kernel)

lemma row5 : (-785829:ℝ)/1000000000 ≤ entry 5 := by
  rw [entry]
  linarith only [t5_0, t5_1, t5_2, t5_2r, t5_3]

end MarkerConst.Numeric
