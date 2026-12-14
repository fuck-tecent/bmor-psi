import Conjectures.Goldbach.Anon12Factor.AfDefs

namespace Conjectures.Goldbach.Anon12Factor_aux

open Finset Filter Topology Ogp12ErdosTotal_aux Ogp12SieveShift_aux
open scoped Classical
noncomputable section

open ChenMertens
theorem afRecip :
    ∀ᶠ X : ℕ in atTop, (∑ q ∈ ssBlock X 0.1 0.4, 1/(q:ℝ)) ≤ 4 := by
  have htop : Tendsto (fun X : ℕ => (X:ℝ)^(0.1:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.1)).comp tendsto_natCast_atTop_atTop
  have he : Tendsto (fun X : ℕ => (2*mertensC+1)/Real.log ((X:ℝ)^(0.1:ℝ))) atTop
      (𝓝 (0:ℝ)) := tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp htop)
  filter_upwards [htop.eventually (eventually_ge_atTop 2),he.eventually (gt_mem_nhds
    (by norm_num : (0:ℝ) < 1)),(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_gt_atTop 1)] with X hA he hx
  have hxa : 0 < (X:ℝ) := by linarith only [hx]
  have hm := ssRecip_diff (S := ssBlock X 0.1 0.4)
    (fun _ h => (ssBlock_mem.mp h).1) hA
    (Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num : (0.1:ℝ) ≤ 0.4))
    (fun _ h => (ssBlock_mem.mp h).2.1) (fun _ h => (ssBlock_mem.mp h).2.2.le)
  have hw (y : ℝ) (hy : 0 < y) :
      Real.log (Real.log ((X:ℝ)^y)) = Real.log y + Real.log (Real.log X) := by
    rw [Real.log_rpow hxa, Real.log_mul hy.ne' (Real.log_pos hx).ne']
  rw [hw 0.4 (by norm_num),hw 0.1 (by norm_num)] at hm
  have hl := Real.log_le_sub_one_of_pos (show (0:ℝ) < 0.4/0.1 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)] at hl
  linarith only [hm,hl,he]

end
end Conjectures.Goldbach.Anon12Factor_aux
