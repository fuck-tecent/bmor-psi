import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriFrontAll

/- TriFirstPair -/
section

/-! Gram expansion over the completed interval. -/
namespace Tri
open Finset
noncomputable section

theorem pair_eq_block (x q : ℕ) (S : Finset ℕ) (a : ℕ → ℂ) (n y : ℕ) (R : ℝ) :
    pair x q S a n y R =
      ∑ m ∈ wide R, Wc ((m:ℝ)/R) * (block x q S a n m * star (block x q S a y m)) := by
  unfold pair corr block
  simp_rw [star_sum, star_mul, sum_mul_sum, mul_sum]
  rw [sum_comm (s := wide R)]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm (s := wide R)]
  exact sum_congr rfl fun t _ => sum_congr rfl fun m _ => by ring

theorem pair_swap (x q : ℕ) (S : Finset ℕ) (a : ℕ → ℂ) (n y : ℕ) (R : ℝ) :
    pair x q S a n y R = star (pair x q S a y n R) := by
  rw [pair_eq_block, pair_eq_block, star_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [star_mul, star_mul, star_star]
  simp only [Wc, Complex.star_def, Complex.conj_ofReal]
  ring

end
end Tri

end
