import Mathlib

open Finset MeasureTheory
open scoped Classical

noncomputable section

namespace YuAlmostEqual

def wave (x : ℝ) : ℂ := Complex.exp ((↑(2 * Real.pi * x) : ℂ) * Complex.I)

theorem wave_add (x y : ℝ) : wave (x + y) = wave x * wave y := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem wave_int (z : ℤ) : wave z = 1 := by
  rw [wave, Complex.exp_eq_one_iff]
  exact ⟨z, by push_cast; ring⟩

theorem norm_wave (x : ℝ) : ‖wave x‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _

def primeSum (L R : ℕ) (α : ℝ) : ℂ :=
  ∑ p ∈ (Ioc L R).filter Nat.Prime, wave ((p : ℝ) * α)

def modelSum (L R : ℕ) (β : ℝ) : ℂ :=
  ∑ n ∈ Ioc L R, wave ((n : ℝ) * β)

def polynomialSum (k P : ℕ) (α : ℝ) : ℂ :=
  ∑ p ∈ (Icc 1 P).filter Nat.Prime, wave ((((2 * p) ^ k : ℕ) : ℝ) * α)

def ratCenter (q a : ℕ) : ℝ := (a : ℝ) / q

def ramanujanFactor (q : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)

def arcReps (Q : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 Q ×ˢ Icc 1 Q).filter fun qa => qa.2 ≤ qa.1 ∧ qa.2.Coprime qa.1

theorem mem_arcReps {Q : ℕ} {qa : ℕ × ℕ} :
    qa ∈ arcReps Q ↔ 1 ≤ qa.1 ∧ qa.1 ≤ Q ∧ 1 ≤ qa.2 ∧
      qa.2 ≤ qa.1 ∧ qa.2.Coprime qa.1 := by
  simp only [arcReps, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨⟨hq, hQ⟩, ⟨ha, _⟩⟩, haq, hc⟩
    exact ⟨hq, hQ, ha, haq, hc⟩
  · rintro ⟨hq, hQ, ha, haq, hc⟩
    exact ⟨⟨⟨hq, hQ⟩, ⟨ha, haq.trans hQ⟩⟩, haq, hc⟩

theorem arcReps_card_le (Q : ℕ) : (arcReps Q).card ≤ Q ^ 2 := by
  unfold arcReps
  exact (card_filter_le _ _).trans (by rw [card_product, Nat.card_Icc]; simp [pow_two])

theorem wave_periodic_mul (n : ℤ) : Function.Periodic (fun x : ℝ => wave ((n : ℝ) * x)) 1 := by
  intro x
  change wave ((n : ℝ) * (x + 1)) = wave ((n : ℝ) * x)
  rw [mul_add, mul_one, wave_add, wave_int, mul_one]

theorem norm_primeSum_le (L R : ℕ) (x : ℝ) : ‖primeSum L R x‖ ≤ ((R - L : ℕ) : ℝ) := by
  unfold primeSum
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_wave, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (card_filter_le _ _).trans (by simp)

theorem continuous_wave : Continuous wave := by
  unfold wave
  fun_prop

theorem continuous_primeSum (L R : ℕ) : Continuous (primeSum L R) := by
  unfold primeSum
  exact continuous_finsetSum _ (fun _ _ => continuous_wave.comp (by fun_prop))

theorem continuous_polynomialSum (k P : ℕ) : Continuous (polynomialSum k P) := by
  unfold polynomialSum
  exact continuous_finsetSum _ (fun _ _ => continuous_wave.comp (by fun_prop))

theorem continuous_modelSum (L R : ℕ) : Continuous (modelSum L R) := by
  unfold modelSum
  exact continuous_finsetSum _ (fun _ _ => continuous_wave.comp (by fun_prop))

theorem integral_wave_int (m : ℤ) :
    (∫ x in (0 : ℝ)..1, wave ((m : ℝ) * x)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst m
    simp [wave]
  · let c : ℂ := (↑(2 * Real.pi * (m : ℝ)) : ℂ) * Complex.I
    have hc : c ≠ 0 := by
      dsimp [c]
      exact mul_ne_zero (by exact_mod_cast mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hm))
        Complex.I_ne_zero
    have hw (x : ℝ) : wave ((m : ℝ) * x) = Complex.exp (c * (x : ℂ)) := by
      unfold wave c
      apply congrArg Complex.exp
      push_cast
      ring
    rw [intervalIntegral.integral_congr (fun x _ => hw x)]
    rw [integral_exp_mul_complex hc]
    have hc1 := hw 1
    rw [mul_one, wave_int, Complex.ofReal_one, mul_one] at hc1
    simp [← hc1, hm]

def integrand (k P N U : ℕ) (α : ℝ) : ℂ :=
  primeSum (N-U) (N+U) α ^ 2 * polynomialSum k P α * wave (-(2*(N:ℝ)) * α)

theorem continuous_integrand (k P N U : ℕ) : Continuous (integrand k P N U) := by
  exact ((continuous_primeSum _ _).pow 2 |>.mul (continuous_polynomialSum _ _)).mul
    (continuous_wave.comp (by fun_prop))

theorem periodic_integrand (k P N U : ℕ) : Function.Periodic (integrand k P N U) 1 := by
  intro α
  have h (n : ℕ) : wave ((n : ℝ) * (α + 1)) = wave ((n : ℝ) * α) := by
    exact_mod_cast wave_periodic_mul (n : ℤ) α
  have ht : wave (-(2*(N:ℝ)) * (α + 1)) = wave (-(2*(N:ℝ)) * α) := by
    simpa using wave_periodic_mul (-(2*(N:ℤ))) α
  simp only [integrand, primeSum, polynomialSum, h, ht]

theorem exists_representation_of_integral_pos {k P N U : ℕ}
    (hpos : 0 < (∫ α in (0 : ℝ)..1, integrand k P N U α).re) :
    ∃ p₁ ∈ (Ioc (N-U) (N+U)).filter Nat.Prime,
      ∃ p₂ ∈ (Ioc (N-U) (N+U)).filter Nat.Prime,
        ∃ p₃ ∈ (Icc 1 P).filter Nat.Prime, p₁ + p₂ + (2*p₃)^k = 2*N := by
  classical
  by_contra! h
  let A := (Ioc (N-U) (N+U)).filter Nat.Prime
  let B := (Icc 1 P).filter Nat.Prime
  let m (i j p : ℕ) : ℤ := (i : ℤ) + j + ((2*p)^k : ℕ) - 2*(N:ℤ)
  have heq (α : ℝ) : integrand k P N U α =
      ∑ p ∈ B, ∑ j ∈ A, ∑ i ∈ A, wave ((m i j p : ℝ) * α) := by
    unfold integrand primeSum polynomialSum
    simp only [pow_two, mul_assoc, sum_mul, mul_sum]
    apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro j hj
    apply sum_congr rfl
    intro i hi
    repeat rw [← wave_add]
    congr 1
    dsimp [m]
    push_cast
    ring
  have hcont (i j p : ℕ) : Continuous (fun α : ℝ => wave ((m i j p : ℝ) * α)) :=
    continuous_wave.comp (by fun_prop)
  have hintegral : (∫ α in (0 : ℝ)..1, integrand k P N U α) = 0 := by
    simp_rw [heq]
    rw [intervalIntegral.integral_finsetSum (fun p _ =>
      (continuous_finsetSum _ (fun j _ =>
        continuous_finsetSum _ (fun i _ => hcont i j p))).intervalIntegrable _ _)]
    apply sum_eq_zero
    intro p hp
    rw [intervalIntegral.integral_finsetSum (fun j _ =>
      (continuous_finsetSum _ (fun i _ => hcont i j p)).intervalIntegrable _ _)]
    apply sum_eq_zero
    intro j hj
    rw [intervalIntegral.integral_finsetSum (fun i _ => (hcont i j p).intervalIntegrable _ _)]
    apply sum_eq_zero
    intro i hi
    have hm : m i j p ≠ 0 := by
      intro hz
      apply h i hi j hj p hp
      dsimp [m] at hz
      exact_mod_cast (sub_eq_zero.mp hz)
    rw [integral_wave_int, ite_eq_right hm]
  simp [hintegral] at hpos

end YuAlmostEqual
