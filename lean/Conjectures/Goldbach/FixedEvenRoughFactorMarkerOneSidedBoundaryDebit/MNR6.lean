import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.MNCheck
noncomputable section
namespace MarkerConst.Numeric

set_option maxHeartbeats 4000000 in
lemma t6_0 : (0:ℝ)/1000000000 ≤ term 6 0 β := by
  have he := term0 4 (by norm_num [ν])
  exact Cert.lower he (Wpos 5) 0 (by decide +kernel)

set_option maxHeartbeats 4000000 in
lemma t6_1 : term 6 1 β ≤ (1:ℝ)/1000000000 := by
  have he := terms 6 1 β (by norm_num) (by norm_num) 16850
    (by norm_num [ν,β,ρ,min_def]) (by norm_num [ν,β,ρ,min_def])
  exact Cert.upper he (Nat.mul_pos (Wpos 1) (Wpos 5)) 1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
lemma t6_2 : (0:ℝ)/1000000000 ≤ term 6 2 β := by
  have he := terms 6 2 β (by norm_num) (by norm_num) 33480
    (by norm_num [ν,β,ρ,min_def]) (by norm_num [ν,β,ρ,min_def])
  exact Cert.lower he (Nat.mul_pos (Wpos 2) (Wpos 4)) 0 (by decide +kernel)

set_option maxHeartbeats 4000000 in
lemma t6_2r : term 6 2 ρ ≤ (1:ℝ)/1000000000 := by
  have he := terms 6 2 ρ (by norm_num) (by norm_num) 33480
    (by norm_num [ν,β,ρ,min_def]) (by norm_num [ν,β,ρ,min_def])
  exact Cert.upper he (Nat.mul_pos (Wpos 2) (Wpos 4)) 1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
lemma t6_3 : term 6 3 β ≤ (1:ℝ)/1000000000 := by
  have he := terms 6 3 β (by norm_num) (by norm_num) 49999
    (by norm_num [ν,β,ρ,min_def]) (by norm_num [ν,β,ρ,min_def])
  exact Cert.upper he (Nat.mul_pos (Wpos 3) (Wpos 3)) 1 (by decide +kernel)

lemma row6 : (-3:ℝ)/1000000000 ≤ entry 6 := by
  rw [entry]
  linarith only [t6_0, t6_1, t6_2, t6_2r, t6_3]

end MarkerConst.Numeric
