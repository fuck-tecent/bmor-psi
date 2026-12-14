import Conjectures.Goldbach.GaussianChenRepresentation.GaussianLinearSieve

namespace Conjectures.Goldbach.Ogp12SieveShift_aux
open GaussianChen Finset
noncomputable section

theorem ss_sievef_seven : (0.9995:ℝ) ≤ sievef 7 := by
  have hb := buchstabLimit_bounds.1
  have hω := (abs_le.mp (abs_buchstabOmega_sub_limit_le (s:=7) (by norm_num))).1
  have hr := dickmanRho_le_inv_factorial 6 (u := 7 - 1) (by norm_num)
  norm_num [Nat.factorial] at hω hr
  rw [sievef, one_div, inv_mul_eq_div, le_div_iff₀ (by linarith : 0 < buchstabLimit)]
  linarith only [hb,hω,hr]

end
end Conjectures.Goldbach.Ogp12SieveShift_aux
