import Conjectures.TwinPrimes.RefinedChenCount1715218.HighPack055

noncomputable section
open Finset SwitchSqrt
open scoped Classical

namespace Chen1715.High

def smoothVariance (M N Q : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (e : ℕ) : ℝ :=
  ∑ q ∈ outer Q e, bumpFun ((q:ℝ)/Q) * ∑ v ∈ range e,
    ∑ m ∈ Icc 1 (3*M), bumpFun ((m:ℝ)/M) *
      ‖count N T β F e q v m - center N T β F e q v m‖^2

theorem smoothVariance_nonneg (M N Q : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (e : ℕ) :
    0 ≤ smoothVariance M N Q T β F e := by
  exact sum_nonneg fun q _ => mul_nonneg (bumpFun_nonneg _) (sum_nonneg fun v _ =>
    sum_nonneg fun m _ => mul_nonneg (bumpFun_nonneg _) (sq_nonneg _))

end Chen1715.High
end
