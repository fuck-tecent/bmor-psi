import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.MNCheck
noncomputable section
namespace MarkerConst.Numeric

set_option maxHeartbeats 4000000 in
lemma t2_0 : (1612077194:ℝ)/1000000000 ≤ term 2 0 β := by
  have he := term0 0 (by norm_num [ν])
  exact Cert.lower he (Wpos 1) 1612077194 (by decide +kernel)

set_option maxHeartbeats 4000000 in
lemma t2_1 : term 2 1 β ≤ (1612047193:ℝ)/1000000000 := by
  have he := terms 2 1 β (by norm_num) (by norm_num) 49999
    (by norm_num [ν,β,ρ,min_def]) (by norm_num [ν,β,ρ,min_def])
  exact Cert.upper he (Nat.mul_pos (Wpos 1) (Wpos 1)) 1612047193 (by decide +kernel)

lemma t2_2 : term 2 2 β = 0 := by norm_num [term]

lemma t2_2r : term 2 2 ρ = 0 := by norm_num [term]

lemma t2_3 : term 2 3 β = 0 := by norm_num [term]

lemma row2 : (30001:ℝ)/1000000000 ≤ entry 2 := by
  rw [entry]
  linarith only [t2_0, t2_1, t2_2, t2_2r, t2_3]

end MarkerConst.Numeric
