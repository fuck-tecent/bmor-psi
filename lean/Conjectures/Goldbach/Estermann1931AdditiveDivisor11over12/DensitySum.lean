import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.DensityApprox
import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.MobiusShift
import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.LogPolynomial

open Finset
namespace Estermann
noncomputable section

theorem model_log_density (f : ℕ) (hf : 0 < f) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M →
      |model f M - 4*∑ n ∈ Icc 1 M, ∑ g ∈ f.divisors,
          1/(g:ℝ)*logDensity (Real.sqrt n/g)| ≤ C*(M:ℝ)^(3/4:ℝ) := by
  let A : ℝ := ∑ g ∈ f.divisors, 1/(g:ℝ) * (25*(g:ℝ)^(1/2:ℝ)*majorSum)
  have hZ : 0 ≤ majorSum := tsum_nonneg fun r => Real.rpow_nonneg (Nat.cast_nonneg r) _
  have hA : 0 ≤ A := sum_nonneg fun g _ => by positivity
  let F : ℝ := (f:ℝ)+1
  have hF : 0 ≤ F := by dsimp [F]; positivity
  refine ⟨1+4*f*Real.sqrt F+8*A,by positivity,?_⟩
  intro M hM
  have hm : 1 ≤ (M:ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have hT : ((M+f).sqrt : ℝ) ≤ Real.sqrt F*(M:ℝ)^(3/4:ℝ) := by
    calc
      _ ≤ Real.sqrt ((M:ℝ)+f) := by simpa using (Real.nat_sqrt_le_real_sqrt (a:=M+f))
      _ ≤ Real.sqrt (F*(M:ℝ)) := by
        apply Real.sqrt_le_sqrt
        dsimp [F]
        nlinarith [mul_nonneg (sub_nonneg.mpr hm) (Nat.cast_nonneg f)]
      _ = Real.sqrt F*(M:ℝ)^(1/2:ℝ) := by rw [Real.sqrt_mul hF,Real.sqrt_eq_rpow (M:ℝ)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm (by norm_num))
          (Real.sqrt_nonneg _)
  let S := ∑ n ∈ Icc 1 M, localDensity f n.sqrt
  let L := ∑ n ∈ Icc 1 M, ∑ g ∈ f.divisors, 1/(g:ℝ)*logDensity (Real.sqrt n/g)
  have hSL : |S-L| ≤ A * (2*(M:ℝ)^(3/4:ℝ)) := by
    dsimp [S,L]
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ n ∈ Icc 1 M, A*(n:ℝ)^(-(1/4):ℝ) :=
        sum_le_sum fun n hn => localDensity_approx hf (mem_Icc.mp hn).1
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_neg_quarter (by omega)) hA
  have hsh := (model_symmetric_error f M).trans (mul_le_mul_of_nonneg_left hT
    (by positivity : 0 ≤ 4*(f:ℝ)))
  change |model f M-4*L| ≤ _
  refine (abs_sub_le (model f M) (4*S) (4*L)).trans ?_
  rw [← mul_sub, abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
  change |model f M-4*S| ≤ _ at hsh
  nlinarith [Real.rpow_nonneg (Nat.cast_nonneg M) (3/4:ℝ)]

end
end Estermann
