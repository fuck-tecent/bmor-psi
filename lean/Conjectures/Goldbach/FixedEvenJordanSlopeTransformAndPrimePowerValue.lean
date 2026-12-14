import Mathlib

open Finset ArithmeticFunction

private lemma slopeIntegralDiff (a : ℝ) :
    Differentiable ℂ (fun z : ℂ => ∫ v in (0:ℝ)..a, Complex.exp (-z * (v : ℂ))) := by
  let f := fun z : ℂ => Complex.exp (z * (a : ℂ))
  have hf : Differentiable ℂ f := by dsimp only [f]; fun_prop
  have hg : Differentiable ℂ (dslope f 0) :=
    fun z => ((hf.analyticAt z).dslope 0).differentiableAt
  have he : (fun z : ℂ => ∫ v in (0:ℝ)..a, Complex.exp (-z * (v : ℂ))) =
      dslope f 0 ∘ (fun z : ℂ => -z) := by
    funext z
    rw [Function.comp_apply]
    by_cases hz : z = 0
    · subst z
      rw [neg_zero,dslope_same]
      have hd : HasDerivAt f (Complex.exp (0 * (a : ℂ)) * (1 * (a : ℂ))) 0 :=
        ((hasDerivAt_id' (0:ℂ)).mul_const (a : ℂ)).cexp
      rw [hd.deriv]
      simp [intervalIntegral.integral_const,Complex.real_smul]
    · rw [integral_exp_mul_complex (neg_ne_zero.mpr hz),
        dslope_of_ne f (neg_ne_zero.mpr hz),slope_def_field]
      simp [f]
  rw [he]
  exact hg.comp (differentiable_id.neg)



theorem Conjectures.Goldbach.FixedEvenJordanSlopeTransformAndPrimePowerValue : (by
  classical
  exact ∀ (n : ℕ) (L : ℝ), 2 ≤ n → 0 < L →
    let t := fun d : ℕ => Real.log (d : ℝ) / L
    let J := fun z : ℂ => ∏ p ∈ n.primeFactors, (1 - Complex.exp (-z * (t p : ℂ)))
    let V := fun z : ℂ =>
      -(L : ℂ) * ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ) *
        (∫ v in (0 : ℝ)..t d, Complex.exp (-z*(v : ℂ)))
    Differentiable ℂ V ∧
      V 0 = (ArithmeticFunction.vonMangoldt n : ℂ) ∧
      ∀ z : ℂ, z ≠ 0 → V z = (L : ℂ) * J z / z) := by
  intro n L hn hL t J V
  have hn0 : n ≠ 0 := by omega
  have he (z : ℂ) : J z =
      ∑ d ∈ n.divisors, (moebius d : ℂ) * Complex.exp (-z * (t d : ℂ)) := by
    let u : ArithmeticFunction ℂ := ⟨fun d => if d = 0 then 0 else
      Complex.exp (-z * (t d : ℂ)), by simp⟩
    have hu (d : ℕ) (hd : d ≠ 0) : u d = Complex.exp (-z * (t d : ℂ)) :=
      ite_eq_right hd
    have hm : u.IsMultiplicative := by
      rw [IsMultiplicative.iff_ne_zero]
      refine ⟨by rw [hu 1 one_ne_zero]; simp [t],?_⟩
      intro i j hi hj _
      rw [hu _ (mul_ne_zero hi hj),hu _ hi,hu _ hj]
      dsimp only [t]
      rw [Nat.cast_mul,Real.log_mul (by exact_mod_cast hi) (by exact_mod_cast hj),
        div_eq_mul_inv,add_mul,← div_eq_mul_inv,← div_eq_mul_inv,Complex.ofReal_add,mul_add,Complex.exp_add]
    calc
      _ = ∏ p ∈ n.primeFactors, (1 - u p) := prod_congr rfl
        (fun p hp => by rw [hu p (Nat.pos_of_mem_primeFactors hp).ne'])
      _ = _ := by
        rw [hm.prodPrimeFactors_one_sub u hn0]
        exact sum_congr rfl (fun d hd => by rw [hu d (Nat.pos_of_mem_divisors hd).ne'])
  have hzero : (∑ d ∈ n.divisors, (moebius d : ℂ)) = 0 := by
    have hj : J 0 = 0 := by
      apply prod_eq_zero (i := n.minFac)
      · exact Nat.mem_primeFactors.mpr
          ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd _,hn0⟩
      · simp
    rw [he] at hj
    simpa using hj
  refine ⟨?_,?_,?_⟩
  · apply Differentiable.const_mul
    apply Differentiable.fun_sum
    intro i _
    exact (slopeIntegralDiff (t i)).const_mul _
  · have hs := congrArg (fun x : ℝ => (x : ℂ)) (sum_moebius_mul_log_eq (n := n))
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast,
      Complex.ofReal_neg,ArithmeticFunction.log_apply] at hs
    dsimp only [V,t]
    simp only [neg_zero,zero_mul,Complex.exp_zero,intervalIntegral.integral_const,
      sub_zero,Complex.real_smul,mul_one,Complex.ofReal_div,← mul_div_assoc,← sum_div]
    rw [hs]
    have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    field_simp
  · intro z hz
    dsimp only [V]
    simp_rw [integral_exp_mul_complex (neg_ne_zero.mpr hz), Complex.ofReal_zero,
      mul_zero,Complex.exp_zero,← mul_div_assoc,mul_sub,mul_one]
    rw [← sum_div,sum_sub_distrib,hzero,sub_zero,← he]
    ring
