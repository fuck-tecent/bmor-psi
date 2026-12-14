import Conjectures.Goldbach.Ogp05Divisor.AdUnit

open Finset Real Filter GaussianChen GaussDisk
open scoped Classical
noncomputable section
namespace Dv05Aux

namespace Sieve

lemma endpoints {X : ℕ} (hx : 2 ≤ (X:ℝ)) (g : G → ℂ) :
    (∑ w ∈ As05.S X, g (As05.Z w)) =
    (∑ z ∈ disk X, g z) - g 0 - g (-1) := by
  let h (z : G) := g z - (if z = 0 then g z else 0) - (if z = -1 then g z else 0)
  have hh := As05.S_sum X h (by simp [h]) (by simp [h])
  have hz : (0:G) ∈ disk X := by simp
  have hm : (-1:G) ∈ disk X := by rw [mem_disk,N_neg,N_one];linarith
  calc
    _ = ∑ w ∈ As05.S X, h (As05.Z w) := by
      refine sum_congr rfl fun w hw => ?_
      have he := (As05.in_S.mp hw).2
      have hn : As05.Z w ≠ -1 := mt add_eq_zero_iff_eq_neg.mpr he.2
      simp [h,he.1,hn]
    _ = _ := by rw [← hh];simp only [h,sum_sub_distrib,sum_ite_eq',ite_eq_left hz,ite_eq_left hm]

lemma transfer {X : ℕ} (hx : 2 ≤ (X:ℝ)) (f : G → ℂ) (c : ℂ)
    (hf : ∀ z, ‖f z‖ ≤ 1) (hc : ‖c‖ ≤ 1) {E : ℝ}
    (he : ‖(∑ z ∈ disk X, f z) - (↑(π * X) : ℂ) * c‖ ≤ E) :
    ‖(∑ w ∈ As05.S X, f (As05.Z w)) - ((As05.S X).card:ℂ) * c‖ ≤
      E + edge X + 4 := by
  have h : ‖(↑(π * X) : ℂ) - ((disk X).card : ℂ)‖ ≤ edge X := by
    rw [norm_sub_rev, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    exact disk_count (by positivity)
  have hd : ‖∑ z ∈ disk X, (f z - c)‖ ≤ E + edge X := by
    have a := norm_add_le_of_le he (norm_mul_le_of_le h hc)
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    rw [mul_one] at a
    convert a using 2
    ring
  have hz (z) := norm_sub_le_of_le (hf z) hc
  have b := norm_sub_le_of_le (norm_sub_le_of_le hd (hz 0)) (hz (-1))
  rw [← endpoints hx (fun z => f z - c),sum_sub_distrib,sum_const,nsmul_eq_mul] at b
  exact b.trans (by linarith)

end Sieve
end Dv05Aux
