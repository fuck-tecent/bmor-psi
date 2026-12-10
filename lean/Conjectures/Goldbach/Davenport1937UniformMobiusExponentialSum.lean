import Mathlib
import Main
import Conjectures.NegMoments.ExpsumUniformGrhClosure

private theorem davenport_rate (A : ℝ) :
    ∃ B : ℝ, ∀ x : ℝ, B ≤ x →
      x ^ (3 / 4 : ℝ) * (Real.log x) ^ (3 / 4 : ℝ) ≤ x / (Real.log x) ^ A := by
  apply Filter.eventually_atTop.mp
  have small := (isLittleO_log_rpow_rpow_atTop ((3 / 4 : ℝ) + A)
    (by norm_num : (0 : ℝ) < 1 / 4)).bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [small, Filter.eventually_gt_atTop (1 : ℝ)] with x h hx
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlog : 0 < Real.log x := Real.log_pos hx
  have bound : (Real.log x) ^ ((3 / 4 : ℝ) + A) ≤ x ^ (1 / 4 : ℝ) := by
    simpa only [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hlog.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] using h
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hlog A)).mpr
  calc
    _ = x ^ (3 / 4 : ℝ) * (Real.log x) ^ ((3 / 4 : ℝ) + A) := by
      rw [Real.rpow_add hlog, mul_assoc]
    _ ≤ x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left bound (Real.rpow_nonneg hx0.le _)
    _ = x := by
      rw [← Real.rpow_add hx0, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]

private theorem davenport_crude (x α : ℝ) (hx : 3 ≤ x) :
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      ((ArithmeticFunction.moebius n : ℤ) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((α * (n : ℝ) : ℝ) : ℂ))‖ ≤ x := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro n _
      rw [norm_mul, Complex.norm_exp]
      have hphase : (2 * (Real.pi : ℂ) * Complex.I * ((α * (n : ℝ) : ℝ) : ℂ)).re = 0 := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [hphase, Real.exp_zero, mul_one]
      rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;> simp [h]
    _ = (⌊x⌋₊ : ℝ) := by simp [Nat.card_Icc]
    _ ≤ x := Nat.floor_le (by linarith)

theorem Conjectures.Goldbach.Davenport1937UniformMobiusExponentialSum : (letI := Classical.propDecidable;
∀ A : ℝ, 0 < A →
  ∃ C_dav : ℝ, 0 < C_dav ∧
    ∀ (x α : ℝ),
      3 ≤ x →
      ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ((ArithmeticFunction.moebius n : ℤ) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((α * (n : ℝ) : ℝ) : ℂ))‖ ≤
        C_dav * x / ((Real.log x) ^ A)) := by
  classical
  intro A hA
  obtain ⟨C, X₀, hC, _, hsum⟩ :=
    Conjectures.NegMoments.ExpsumUniformGrhClosure LFunction_eq_zero_re
  obtain ⟨B, hB⟩ := davenport_rate A
  let T := max 3 (max B X₀)
  let K := max C ((Real.log T) ^ A)
  have hCK : C ≤ K := le_max_left _ _
  refine ⟨K, lt_of_lt_of_le hC hCK, ?_⟩
  intro x α hx
  have hxpos : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hTx : T ≤ x
  · have hxB : B ≤ x := (le_max_left B X₀).trans ((le_max_right 3 _).trans hTx)
    have hxX : X₀ ≤ x := (le_max_right B X₀).trans ((le_max_right 3 _).trans hTx)
    have he := (hsum x α hxX).1
    calc
      _ ≤ C * x ^ (3 / 4 : ℝ) * (Real.log x) ^ (3 / 4 : ℝ) := by
        simpa only [Complex.ofReal_intCast, mul_comm α] using he
      _ = C * (x ^ (3 / 4 : ℝ) * (Real.log x) ^ (3 / 4 : ℝ)) := mul_assoc _ _ _
      _ ≤ C * (x / (Real.log x) ^ A) := mul_le_mul_of_nonneg_left (hB x hxB) hC.le
      _ ≤ K * (x / (Real.log x) ^ A) := mul_le_mul_of_nonneg_right hCK (by positivity)
      _ = _ := (mul_div_assoc _ _ _).symm
  · have hlogT : Real.log x ≤ Real.log T :=
      Real.log_le_log hxpos (le_of_not_ge hTx)
    have hk : (Real.log x) ^ A ≤ K :=
      (Real.rpow_le_rpow hlog.le hlogT hA.le).trans (le_max_right _ _)
    apply (davenport_crude x α hx).trans
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hlog A)).mpr
    simpa only [mul_comm K x] using mul_le_mul_of_nonneg_left hk hxpos.le
