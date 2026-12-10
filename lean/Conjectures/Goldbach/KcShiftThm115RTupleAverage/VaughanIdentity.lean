import Conjectures.Goldbach.KcShiftThm115RTupleAverage.VaughanPair

open Finset KcShiftP71 KcShiftP71.TypeI

namespace KcShiftTuple

/-- The two Type I sums cancel against Φ before the bilinear estimate is used.
The identity is valid for arbitrary complex weights. -/
theorem vaughan_identity (X : ℕ) (z U : ℝ) (hU : 1 ≤ U) (F : ℕ → ℂ)
    (hF : ∀ n, F n ≠ 0 → U < (n : ℝ) ∧ 1 ≤ n ∧ n ≤ X) :
    ∑ n ∈ Icc 1 X, ((ArithmeticFunction.vonMangoldt n * Rz z n - Phi z U U n : ℝ) : ℂ) * F n =
      ∑ m ∈ Ioc ⌊U⌋₊ X, ∑ n ∈ Ioc ⌊U⌋₊ X, ((nuz z m*cV U n*Rz z n : ℝ) : ℂ) * F (m*n) := by
  have hI : (Icc 1 X).filter (fun d : ℕ => U < (d : ℝ)) = Ioc ⌊U⌋₊ X := by
    ext d
    simp only [mem_filter,mem_Icc,mem_Ioc, ← Nat.floor_lt (zero_le_one.trans hU)]
    omega
  have hr (f : ℕ → ℝ) (hf : ∀ n, f n ≠ 0 → F n ≠ 0) :
      ∑ n ∈ Icc 1 X, (ArithmeticFunction.vonMangoldt n*Rz z n - Phi z U U n)*f n =
      ∑ m ∈ Ioc ⌊U⌋₊ X, ∑ n ∈ Ioc ⌊U⌋₊ X, nuz z m*cV U n*Rz z n*f (m*n) := by
    have hs := vaughanRough X z U U hU hU f (fun n hn => hF n (hf n hn))
    rw [T1_sub_T2_eq X z U U f (fun n hn => (hF n (hf n hn)).2),T3,hI] at hs
    simp only [sub_mul,sum_sub_distrib]
    have hf' : (∑ n ∈ Icc 1 X, Phi z U U n*f n) = ∑ n ∈ Icc 1 X, f n*Phi z U U n :=
      sum_congr rfl (fun n _ => mul_comm _ _)
    linarith only [hs,hf']
  apply Complex.ext
  · simpa only [Complex.re_sum,Complex.re_ofReal_mul] using hr (fun n => (F n).re)
      (fun n hn h => hn (by rw [h]; rfl))
  · simpa only [Complex.im_sum,Complex.im_ofReal_mul] using hr (fun n => (F n).im)
      (fun n hn h => hn (by rw [h]; rfl))

end KcShiftTuple
