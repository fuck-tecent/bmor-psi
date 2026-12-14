import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Bilinear.Lem1019Core
namespace KcShift95
open scoped BigOperators
open Finset Classical
noncomputable section

lemma quarter_geo (J : ℕ) (A x : ℝ) (hA : 0 ≤ A) (hx : 0 ≤ x) :
    (∑ j ∈ range J, if A*(2:ℝ)^j ≤ x then (A*(2:ℝ)^j)^((1:ℝ)/4) else 0) ≤
      12*x^((1:ℝ)/4) := by
  let S := (range J).filter (fun j => A*(2:ℝ)^j ≤ x)
  rw [← sum_filter]
  change (∑ j ∈ S, (A*(2:ℝ)^j)^((1:ℝ)/4)) ≤ _
  by_cases hS : S.Nonempty
  · let r := S.max' hS
    have hr : r ∈ S := S.max'_mem hS
    have hrx : A*(2:ℝ)^r ≤ x := (mem_filter.mp hr).2
    have hsub : S ⊆ range (r+1) := fun j hj => mem_range.mpr (Nat.lt_succ_of_le (S.le_max' j hj))
    calc ∑ j ∈ S,(A*(2:ℝ)^j)^((1:ℝ)/4) ≤ ∑ j ∈ range (r+1),(A*(2:ℝ)^j)^((1:ℝ)/4) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
       _ = A^((1:ℝ)/4)*∑ j ∈ range (r+1),((2:ℝ)^((1:ℝ)/4))^j := by
          rw [mul_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [Real.mul_rpow hA (by positivity),← Real.rpow_natCast (2:ℝ) j,← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast ((2:ℝ)^((1:ℝ)/4)) j,← Real.rpow_mul (by norm_num)]
          congr 2
          ring
       _ ≤ A^((1:ℝ)/4)*(12*((2:ℝ)^((1:ℝ)/4))^r) :=
          mul_le_mul_of_nonneg_left (KcSec10.Bil.sum_two_quarter_pow_le r) (by positivity)
       _ = 12*(A*(2:ℝ)^r)^((1:ℝ)/4) := by
          rw [Real.mul_rpow hA (by positivity)]
          have h : (((2:ℝ)^((1:ℝ)/4))^r) = ((2:ℝ)^r)^((1:ℝ)/4) := by
            rw [← Real.rpow_natCast ((2:ℝ)^((1:ℝ)/4)) r,← Real.rpow_mul (by norm_num),
              mul_comm,Real.rpow_mul (by norm_num),Real.rpow_natCast]
          rw [h]
          ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hrx (by norm_num)) (by norm_num)
  · rw [not_nonempty_iff_eq_empty.mp hS,sum_empty]
    positivity

lemma dyadic_length (H : ℕ) (hH : 2 ≤ H) :
    ((Nat.log 2 H+1:ℕ):ℝ) ≤ Real.log (H:ℝ)/Real.log 2+1 := by
  have h := Nat.pow_log_le_self 2 (by omega : H ≠ 0)
  have h₂ : (2:ℝ)^Nat.log 2 H ≤ (H:ℝ) := by exact_mod_cast h
  have hp := Real.log_le_log (by positivity) h₂
  rw [Real.log_pow] at hp
  push_cast
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact add_le_add_left ((le_div_iff₀ hlog).mpr hp) _

lemma prod_quarter_sum {J : ℕ} {x M : ℝ} (hx : 0 ≤ x) (hM : 0 ≤ M) :
    (∑ i ∈ range J, ∑ j ∈ range J, if (M*(2:ℝ)^i)*(M*(2:ℝ)^j) ≤ x
        then ((M*(2:ℝ)^i)*(M*(2:ℝ)^j))^((1:ℝ)/4) else 0) ≤
      (J:ℝ)*12*x^((1:ℝ)/4) := by
  calc
    _ ≤ ∑ _i ∈ range J,12*x^((1:ℝ)/4) := by
      apply sum_le_sum
      intro i hi
      have he (j : ℕ) : (M*(2:ℝ)^i)*(M*(2:ℝ)^j) = ((M*(2:ℝ)^i)*M)*(2:ℝ)^j := by ring
      simp only [he]
      exact quarter_geo J _ _ (by positivity) hx
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring

end
end KcShift95
