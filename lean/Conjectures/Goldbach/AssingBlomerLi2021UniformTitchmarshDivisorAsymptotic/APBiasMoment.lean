import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APBiasMean

/-! Separate the two short factors in the smoothed second moment. -/

noncomputable section
open Dwork.Tau.Mean.Geom Finset
open scoped Classical

namespace TDAP.Complete


open Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap FourierTransform
open scoped ContDiff Topology

open Filter
namespace Bias


open TDAP.Complete.Frame
variable {x M N Q c b n m q w z : ℕ} {a : ℤ} {S r : ℝ}

/-- The short sum at one value of the long variable. -/
def row (Q c b n z : ℕ) (a : ℤ) (S r : ℝ) (l : ℕ) : ℝ :=
  ∑ q ∈ active Q c b n a, cut S r ((q:ℝ)/Q) * ker z a q (l*n)

def line (Q c b z : ℕ) (a : ℤ) (S r : ℝ) (A : Finset ℕ) (β : ℕ → ℝ) (l : ℕ) : ℝ :=
  ∑ n ∈ A, β n * row Q c b n z a S r l

def quad (M Q c b n m z : ℕ) (a : ℤ) (S r : ℝ) : ℝ :=
  ∑ l ∈ Icc 1 ⌊4*(M:ℝ)⌋₊, long ((l:ℝ)/M) *
    (row Q c b n z a S r l * row Q c b m z a S r l)

private theorem pair_row (l : ℕ) :
    ((row Q c b n z a S r l * row Q c b m z a S r l : ℝ) : ℂ) =
    ∑ u ∈ Frame.units Q c b n m a, band Q S r u.1 * band Q S r u.2 *
      ((ker z a u.1 (l*n) * ker z a u.2 (l*m):ℝ):ℂ) := by
  rw [unit_sets,sum_product,row,row,sum_mul]
  simp only [Complex.ofReal_sum,mul_sum,Complex.ofReal_mul,band,cutC]
  exact sum_congr rfl fun q _ => sum_congr rfl fun w _ => by ring

private theorem quad_cast :
    (quad M Q c b n m z a S r : ℂ) =
    cumul M Q c b n m z a S r + (M:ℂ) * majorHat 0 *
      (∑ u ∈ Frame.units Q c b n m a,
        band Q S r u.1 * band Q S r u.2 * (average z a n m u.1 u.2 : ℂ)) := by
  rw [quad,cumul,Complex.ofReal_sum]
  simp only [Complex.ofReal_mul (long _) (_ * _), pair_row,mul_sum]
  rw [sum_comm,← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [corr,center,mul_sub,mul_sum,average]
  conv_lhs =>
    arg 2
    ext l
    rw [mul_left_comm]
  rw [mul_left_comm ((M:ℂ) * majorHat 0),sub_add_cancel]
  rfl

theorem quad_bound :
    |quad M Q c b n m z a S r| ≤
    ‖cumul M Q c b n m z a S r‖ + (M:ℝ) * ‖majorHat 0‖ * mass z Q c b n m a := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real,quad_cast]
  refine (norm_add_le ..).trans (add_le_add_right ?_ _)
  rw [norm_mul,norm_mul,Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans ?_) (by positivity)
  refine sum_le_sum fun u _ => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (band_pair ..)

variable {A : Finset ℕ} {β : ℕ → ℝ}

private theorem expand_sq (l : ℕ) :
    (line Q c b z a S r A β l)^2 =
      ∑ n ∈ A, ∑ m ∈ A, β n * β m *
        (row Q c b n z a S r l * row Q c b m z a S r l) := by
  rw [line,sq,sum_mul]
  simp only [mul_sum]
  exact sum_congr rfl fun n _ => sum_congr rfl fun m _ => by ring

def moment (M Q c b z : ℕ) (a : ℤ) (S r : ℝ) (A : Finset ℕ) (β : ℕ → ℝ) : ℝ :=
  ∑ l ∈ Icc 1 ⌊4*(M:ℝ)⌋₊, long ((l:ℝ)/M) * (line Q c b z a S r A β l)^2

theorem expand_moment :
    moment M Q c b z a S r A β =
      ∑ n ∈ A, ∑ m ∈ A, β n * β m * quad M Q c b n m z a S r := by
  simp only [moment,expand_sq,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun m _ => by
    rw [quad,mul_sum]
    exact sum_congr rfl fun l _ => mul_left_comm ..

end Bias

end TDAP.Complete
end
