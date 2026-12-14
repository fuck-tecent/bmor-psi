import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomMod

/-! Compactly supported tests and orthogonality of the integer modes. -/
noncomputable section
open MeasureTheory Finset ComplexConjugate
namespace Dwork.Tau.Mean.Geom

theorem β₀_good : GoodBeta β₀ := by
  refine ⟨?_, ?_, ?_⟩
  · have he : β₀ = (Set.Icc (1 / 8 : ℝ) 8 ×ˢ Set.Icc (-1000 : ℝ) 1000).indicator
        (fun _ => (1 : ℂ)) := by
      funext t
      simp only [β₀, Set.indicator, Set.mem_prod, Set.mem_Icc, abs_le, and_assoc]
    rw [he]
    exact measurable_const.indicator (measurableSet_Icc.prod measurableSet_Icc)
  · intro t
    unfold β₀
    split <;> simp
  · intro t ht
    by_contra h
    exact ht (ite_eq_right h)

theorem expo_continuous : Continuous expo := by
  unfold expo
  fun_prop

theorem norm_expo (x : ℝ) : ‖expo x‖ = 1 := by
  unfold expo
  convert Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x) using 3
  push_cast
  ring

theorem expo_add (x y : ℝ) : expo (x+y) = expo x * expo y := by
  unfold expo
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]

theorem expo_sub (x y : ℝ) : expo (x-y) = expo x * conj (expo y) := by
  unfold expo
  rw [← Complex.exp_conj, ← Complex.exp_add, Complex.ofReal_sub]
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  ring

theorem expo_integer (n : ℤ) : expo n = 1 := by
  unfold expo
  rw [Complex.ofReal_intCast, mul_comm, Complex.exp_int_mul_two_pi_mul_I]

theorem trig_continuous (s : Finset ℤ) (b : ℤ → ℂ) :
    Continuous (trig s b) := by
  unfold trig expo
  fun_prop

theorem trig_periodic (s : Finset ℤ) (b : ℤ → ℂ) :
    Function.Periodic (trig s b) 1 := by
  intro x
  simp only [trig, mul_add, mul_one, expo_add, ← Int.cast_neg, expo_integer, mul_one]

theorem trig_bound (s : Finset ℤ) (b : ℤ → ℂ) (x : ℝ) :
    ‖trig s b x‖ ≤ ∑ n ∈ s, ‖b n‖ := by
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [norm_mul, norm_expo, mul_one]

theorem integral_expo_mode (n : ℤ) :
    (∫ t in (0:ℝ)..1, expo ((n:ℝ)*t)) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · simp [expo, hn]
  have hc : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (by exact_mod_cast hn)
  simp only [expo, Complex.ofReal_mul, Complex.ofReal_intCast, ← mul_assoc]
  rw [integral_exp_mul_complex hc, Complex.ofReal_one, Complex.ofReal_zero,
    mul_one, mul_zero, Complex.exp_zero, mul_comm _ (n:ℂ),
    Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div, ite_eq_right hn]

private theorem mono_integral (q : ℤ) (a : ℂ) :
    (∫ t in (0:ℝ)..1, a * expo ((q:ℝ)*t)) = a * (if q = 0 then 1 else 0) := by
  rw [intervalIntegral.integral_const_mul, integral_expo_mode]

theorem trig_parseval (s : Finset ℤ) (b : ℤ → ℂ) :
    (∫ x in Set.Ico (0:ℝ) 1, ‖trig s b x‖^2) = ∑ n ∈ s, ‖b n‖^2 := by
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal, Complex.ofReal_sum]
  simp_rw [Complex.ofReal_pow, ← Complex.mul_conj']
  have h (x : ℝ) : trig s b x * conj (trig s b x) =
      ∑ m ∈ s, ∑ n ∈ s, (b m * conj (b n)) * expo (((n-m:ℤ):ℝ)*x) := by
    simp only [trig, map_sum, map_mul, sum_mul_sum]
    refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
    rw [Int.cast_sub, show ((n:ℝ)-m)*x = -(m:ℝ)*x - (-(n:ℝ)*x) by ring,
      expo_sub]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum]
  · refine sum_congr rfl fun m hm => ?_
    rw [intervalIntegral.integral_finsetSum]
    · simp only [mono_integral, sub_eq_zero, mul_ite, mul_one, mul_zero]
      exact sum_ite_eq' _ _ _ |>.trans (ite_eq_left hm)
    · intro n _
      apply Continuous.intervalIntegrable
      unfold expo
      fun_prop
  · intro m _
    apply Continuous.intervalIntegrable
    unfold expo
    fun_prop

end Dwork.Tau.Mean.Geom
