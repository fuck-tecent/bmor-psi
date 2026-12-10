import Mathlib
import Conjectures.Goldbach.GrhGoldbachExceptionDensity

namespace Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtTargetCoefficientAux

theorem term_eq (X : ℝ) (hX : 0 < X) (N j : ℕ) (hN : 0 < N) (hj : j ≤ N) (a b : ℝ) :
    Real.sqrt ((j : ℝ) / X) * a * Real.exp (-(j : ℝ) / X) *
      (Real.sqrt (((N - j : ℕ) : ℝ) / X) * b * Real.exp (-((N - j : ℕ) : ℝ) / X)) =
    (N : ℝ) ^ 2 / X * Real.exp (-(N : ℝ) / X) *
      (Real.sqrt ((j : ℝ) * ((N - j : ℕ) : ℝ)) / (N : ℝ) ^ 2 * a * b) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ ((N - j : ℕ) : ℝ) := Nat.cast_nonneg _
  have hs : Real.sqrt ((j : ℝ) / X) * Real.sqrt (((N - j : ℕ) : ℝ) / X) =
      Real.sqrt ((j : ℝ) * ((N - j : ℕ) : ℝ)) / X := by
    rw [← Real.sqrt_mul (div_nonneg hj0 hX.le)]
    have e : (j : ℝ) / X * (((N - j : ℕ) : ℝ) / X) =
        (j : ℝ) * ((N - j : ℕ) : ℝ) / X ^ 2 := by
      field_simp
    rw [e, Real.sqrt_div (mul_nonneg hj0 hm0), Real.sqrt_sq hX.le]
  have hE : Real.exp (-(j : ℝ) / X) * Real.exp (-((N - j : ℕ) : ℝ) / X) =
      Real.exp (-(N : ℝ) / X) := by
    rw [← Real.exp_add, Nat.cast_sub hj]
    congr 1
    ring
  calc Real.sqrt ((j : ℝ) / X) * a * Real.exp (-(j : ℝ) / X) *
        (Real.sqrt (((N - j : ℕ) : ℝ) / X) * b * Real.exp (-((N - j : ℕ) : ℝ) / X))
      = (Real.sqrt ((j : ℝ) / X) * Real.sqrt (((N - j : ℕ) : ℝ) / X)) *
          (Real.exp (-(j : ℝ) / X) * Real.exp (-((N - j : ℕ) : ℝ) / X)) * (a * b) := by ring
    _ = Real.sqrt ((j : ℝ) * ((N - j : ℕ) : ℝ)) / X * Real.exp (-(N : ℝ) / X) * (a * b) := by
        rw [hs, hE]
    _ = (N : ℝ) ^ 2 / X * Real.exp (-(N : ℝ) / X) *
          (Real.sqrt ((j : ℝ) * ((N - j : ℕ) : ℝ)) / (N : ℝ) ^ 2 * a * b) := by
        field_simp

theorem mangoldt_le (n : ℕ) : ArithmeticFunction.vonMangoldt n ≤ (n : ℝ) := by
  refine le_trans ArithmeticFunction.vonMangoldt_le_log ?_
  rcases Nat.eq_zero_or_pos n with h | h
  · rw [h]
    simp
  · have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr h
    linarith [Real.log_le_sub_one_of_pos hpos]

theorem weight_summable (X : ℝ) (hX : 0 < X) :
    Summable (fun n : ℕ => ‖((Real.sqrt ((n : ℝ) / X) : ℂ) *
      (ArithmeticFunction.vonMangoldt n : ℂ) * (Real.exp (-(n : ℝ) / X) : ℂ))‖) := by
  have hb : Summable (fun n : ℕ => (n : ℝ) ^ 1 * Real.exp (-(1 / (2 * X)) * n)) :=
    Real.summable_pow_mul_exp_neg_nat_mul 1 (by positivity)
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hb
  have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  have hy : 0 ≤ (n : ℝ) / X := div_nonneg (Nat.cast_nonneg _) hX.le
  have e : ‖((Real.sqrt ((n : ℝ) / X) : ℂ) *
      (ArithmeticFunction.vonMangoldt n : ℂ) * (Real.exp (-(n : ℝ) / X) : ℂ))‖ =
      Real.sqrt ((n : ℝ) / X) * ArithmeticFunction.vonMangoldt n * Real.exp (-(n : ℝ) / X) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hΛ0) (Real.exp_pos _).le)]
  rw [e]
  have hs : Real.sqrt ((n : ℝ) / X) ≤ Real.exp ((n : ℝ) / X / 2) := by
    rw [Real.exp_half]
    exact Real.sqrt_le_sqrt (by linarith [Real.add_one_le_exp ((n : ℝ) / X)])
  calc Real.sqrt ((n : ℝ) / X) * ArithmeticFunction.vonMangoldt n * Real.exp (-(n : ℝ) / X)
      ≤ Real.exp ((n : ℝ) / X / 2) * (n : ℝ) * Real.exp (-(n : ℝ) / X) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hs (mangoldt_le n) hΛ0 (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = (n : ℝ) * (Real.exp ((n : ℝ) / X / 2) * Real.exp (-(n : ℝ) / X)) := by ring
    _ = (n : ℝ) ^ 1 * Real.exp (-(1 / (2 * X)) * n) := by
        rw [← Real.exp_add, pow_one]
        congr 2
        field_simp
        ring

theorem main (hF : Fact (0 < (1 : ℝ))) (X : ℝ) (hX : 0 < X) (N : ℕ) (hN : 0 < N) :
    fourierCoeff (fun t : AddCircle (1 : ℝ) =>
        (∑' n : ℕ, ((Real.sqrt ((n : ℝ) / X) : ℂ) *
          (ArithmeticFunction.vonMangoldt n : ℂ) * (Real.exp (-(n : ℝ) / X) : ℂ)) *
            fourier (n : ℤ) t) ^ 2) (N : ℤ) =
      (((N : ℝ) ^ 2 / X * Real.exp (-(N : ℝ) / X) *
        (∑ n ∈ Finset.range (N + 1),
          Real.sqrt ((n : ℝ) * ((N - n : ℕ) : ℝ)) / (N : ℝ) ^ 2 *
            ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (N - n)) : ℝ) : ℂ) := by
  refine (GoldbachDensityCircle.square_series_coefficient
    (w := fun n : ℕ => ((Real.sqrt ((n : ℝ) / X) : ℂ) *
      (ArithmeticFunction.vonMangoldt n : ℂ) * (Real.exp (-(n : ℝ) / X) : ℂ)))
    (weight_summable X hX) N).trans ?_
  rw [Finset.mul_sum, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hle : j ≤ N := by
    have := Finset.mem_range.mp hj
    omega
  have h := congrArg (fun r : ℝ => (r : ℂ)) (term_eq X hX N j hN hle
    (ArithmeticFunction.vonMangoldt j) (ArithmeticFunction.vonMangoldt (N - j)))
  simp only [Complex.ofReal_mul] at h ⊢
  exact h

end Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtTargetCoefficientAux

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtTargetCoefficient : (by
  classical
  exact
    letI : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
    let Λ := ArithmeticFunction.vonMangoldt
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let w := fun (X : ℝ) (n : ℕ) =>
      (Real.sqrt ((n : ℝ)/X)*Λ n*Real.exp (-(n : ℝ)/X) : ℂ)
    let W := fun (X : ℝ) (t : AddCircle (1 : ℝ)) =>
      ∑' n : ℕ, w X n*fourier (n : ℤ) t
    ∀ (X : ℝ), 0 < X → ∀ N : ℕ, 0 < N →
      let U := ∑ n ∈ Finset.range (N+1),
        Real.sqrt ((n : ℝ)*((N-n : ℕ) : ℝ))/(N : ℝ)^2*Λ n*Λ (N-n)
      fourierCoeff (fun t : AddCircle (1 : ℝ) => (W X t)^2) (N : ℤ) =
        (((N : ℝ)^2/X*Real.exp (-(N : ℝ)/X)*U : ℝ) : ℂ)) := by
  intro Λ e w W X hX N hN U
  exact Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtTargetCoefficientAux.main _ X hX N hN
