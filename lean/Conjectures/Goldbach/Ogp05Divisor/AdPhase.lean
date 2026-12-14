import Conjectures.Goldbach.Ogp05Divisor.AdUnit

open Finset Real Filter GaussianChen GaussDisk
open scoped Classical
noncomputable section
namespace Dv05Aux

namespace Sieve

lemma norm_phase (t : ℝ) : ‖phase t‖ = 1 := by simp [phase,Complex.norm_exp]

lemma shift_phase (t : ℝ) (ht : |t| ≤ 1/200) : ‖phase t - 1‖ ≤ 1/100 := by
  have h : ‖Complex.I * (t : ℂ)‖ = |t| := by simp
  have hm := Complex.norm_exp_sub_one_le (h.le.trans (ht.trans (by norm_num)))
  rw [h] at hm
  exact hm.trans (by linarith)

lemma phase_prod (X : ℕ) (s t : ℝ) (z : G) :
    (∏ p ∈ P X, coeff (phase t - 1) (phase s - 1) p z) =
      phase (t * small X (z+1) + s * small X z) := by
  have h (p : G) (hp : p ∈ P X) :
      coeff (phase t - 1) (phase s - 1) p z =
        (if p ∣ z + 1 then phase t else 1) * (if p ∣ z then phase s else 1) := by
    by_cases a : p ∣ z
    · simp [coeff, a, disjoint_dvd (mem_gPrimaryPrimes.mp hp).1 a]
    by_cases b : p ∣ z + 1 <;> simp [coeff, a, b]
  rw [prod_congr rfl h, prod_mul_distrib,
    ← prod_filter (fun p => p ∣ z+1) (fun _ => phase t),
    ← prod_filter (fun p => p ∣ z) (fun _ => phase s),
    prod_const,prod_const,phase,phase,phase,← Complex.exp_nat_mul,← Complex.exp_nat_mul,
    ← Complex.exp_add]
  apply congrArg Complex.exp
  unfold small
  push_cast
  ring

end Sieve
end Dv05Aux
