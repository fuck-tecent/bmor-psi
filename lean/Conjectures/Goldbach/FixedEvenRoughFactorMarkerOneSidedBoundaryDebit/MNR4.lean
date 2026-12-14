import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.MNCheck
noncomputable section
namespace MarkerConst.Numeric

set_option maxHeartbeats 4000000 in
lemma t4_0 : (75841181:ℝ)/1000000000 ≤ term 4 0 β := by
  have he := term0 2 (by norm_num [ν])
  exact Cert.lower he (Wpos 3) 75841181 (by decide +kernel)

set_option maxHeartbeats 4000000 in
lemma t4_1 : term 4 1 β ≤ (303369026:ℝ)/1000000000 := by
  have he := terms 4 1 β (by norm_num) (by norm_num) 49999
    (by norm_num [ν,β,ρ,min_def]) (by norm_num [ν,β,ρ,min_def])
  exact Cert.upper he (Nat.mul_pos (Wpos 1) (Wpos 3)) 303369026 (by decide +kernel)

set_option maxHeartbeats 4000000 in
lemma t4_2 : (227503637:ℝ)/1000000000 ≤ term 4 2 β := by
  have he := terms 4 2 β (by norm_num) (by norm_num) 49999
    (by norm_num [ν,β,ρ,min_def]) (by norm_num [ν,β,ρ,min_def])
  exact Cert.lower he (Nat.mul_pos (Wpos 2) (Wpos 2)) 227503637 (by decide +kernel)

set_option maxHeartbeats 4000000 in
lemma t4_2r : term 4 2 ρ ≤ (76769684:ℝ)/1000000000 := by
  have he := terms 4 2 ρ (by norm_num) (by norm_num) 41685
    (by norm_num [ν,β,ρ,min_def]) (by norm_num [ν,β,ρ,min_def])
  exact Cert.upper he (Nat.mul_pos (Wpos 2) (Wpos 2)) 76769684 (by decide +kernel)

set_option maxHeartbeats 4000000 in
lemma t4_3 : term 4 3 β ≤ (16:ℝ)/1000000000 := by
  have he := terms 4 3 β (by norm_num) (by norm_num) 49999
    (by norm_num [ν,β,ρ,min_def]) (by norm_num [ν,β,ρ,min_def])
  exact Cert.upper he (Nat.mul_pos (Wpos 3) (Wpos 1)) 16 (by decide +kernel)

lemma row4 : (-76793908:ℝ)/1000000000 ≤ entry 4 := by
  rw [entry]
  linarith only [t4_0, t4_1, t4_2, t4_2r, t4_3]

end MarkerConst.Numeric
