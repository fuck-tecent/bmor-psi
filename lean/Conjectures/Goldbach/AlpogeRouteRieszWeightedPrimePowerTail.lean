import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

open Finset
open scoped BigOperators Real

private lemma logFourBound : Real.log 4 ≤ 7 / 5 := by
  rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_lt_d9]

private lemma chebPsiLinear {x : ℝ} (hx : 0 ≤ x) : Chebyshev.psi x ≤ 6 * x :=
  (Chebyshev.psi_le_const_mul_self hx).trans
    (mul_le_mul_of_nonneg_right (by linarith [logFourBound]) hx)

private lemma largePower {x : ℝ} (hx : 1000000000000000000 ≤ x) :
    (1000 : ℝ) ≤ x ^ (1 / 6 : ℝ) := by
  calc
    (1000 : ℝ) = ((1000 : ℝ) ^ 6) ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1000)]
      norm_num
    _ ≤ x ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by positivity) (by norm_num; linarith) (by norm_num)

private lemma properPowersMass {x : ℝ} (hx : 1000000000000000000 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ (29 / 20) * x ^ (1 / 2 : ℝ) := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by positivity
  have hxpos : 0 < x := by positivity
  have hmono {a b : ℝ} (hab : a ≤ b) : x ^ a ≤ x ^ b :=
    Real.rpow_le_rpow_of_exponent_le hx1 hab
  have smallPower (a : ℝ) (ha : a ≤ 1 / 3) :
      1000 * x ^ a ≤ x ^ (1 / 2 : ℝ) := by
    calc
      1000 * x ^ a ≤ x ^ (1 / 6 : ℝ) * x ^ (1 / 3 : ℝ) :=
        mul_le_mul (largePower hx) (hmono ha) (by positivity) (by positivity)
      _ = x ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
  have smallPsi (a : ℝ) (ha : a ≤ 1 / 3) :
      Chebyshev.psi (x ^ a) ≤ (6 / 1000) * x ^ (1 / 2 : ℝ) := by
    linarith [chebPsiLinear (x := x ^ a) (by positivity), smallPower a ha]
  have thetaSqrt : Chebyshev.theta (x ^ (1 / 2 : ℝ)) ≤ (7 / 5) * x ^ (1 / 2 : ℝ) :=
    (Chebyshev.theta_le_log4_mul_x (by positivity)).trans
      (mul_le_mul_of_nonneg_right logFourBound (by positivity))
  have psiSqrt : Chebyshev.psi (x ^ (1 / 2 : ℝ)) ≤ (7 / 5 + 18 / 1000) * x ^ (1 / 2 : ℝ) := by
    have hs := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi (x ^ (1 / 2 : ℝ))
    simp only [← Real.rpow_mul hx0] at hs
    linarith [smallPsi ((1 / 2) * (2 : ℝ)⁻¹) (by norm_num),
      smallPsi ((1 / 2) * (3 : ℝ)⁻¹) (by norm_num),
      smallPsi ((1 / 2) * (5 : ℝ)⁻¹) (by norm_num)]
  have h := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  norm_num [one_div] at psiSqrt ⊢
  linarith [smallPsi ((3 : ℝ)⁻¹) (by norm_num), smallPsi ((5 : ℝ)⁻¹) (by norm_num),
    Real.rpow_nonneg hx0 ((2 : ℝ)⁻¹)]

private theorem primePowerMass {N : ℕ} (hN : 4000000000000000000 ≤ N) :
    (∑ m ∈ Finset.range (N+1), (ArithmeticFunction.vonMangoldt m -
      (if m.Prime then Real.log (m : ℝ) else 0))) ≤ (29/20 : ℝ) * (N : ℝ) ^ (1/2 : ℝ) := by
  classical
  have hx : (1000000000000000000 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (show 1000000000000000000 ≤ N by omega)
  rw [Finset.sum_sub_distrib]
  convert properPowersMass hx using 1
  rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, Finset.sum_filter]
  have hs : Finset.range (N + 1) = Finset.Icc 0 N := by
    ext m
    simp only [Finset.mem_range, Finset.mem_Icc, zero_le, true_and]
    omega
  rw [hs]

private lemma twoRpowBound : (2 : ℝ) ^ (-7 / 8 : ℝ) ≤ 4 / 7 := by
  apply (Real.rpow_le_rpow_iff (by positivity) (by norm_num) (show (0 : ℝ) < 8 by norm_num)).mp
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h : (-7 / 8 : ℝ) * 8 = -(7 : ℝ) := by norm_num
  rw [h, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_ofNat, Real.rpow_ofNat]
  norm_num

private lemma rieszWeightBound {x a b η : ℝ} (hx : 1 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = x) (hη : η ≤ 1 / 16) :
    (a * b) ^ (1 / 2 - η) / x ^ 2 ≤ (4 / 7) * x ^ (-1 - 2 * η) := by
  have hx0 : 0 ≤ x := by positivity
  have hxpos : 0 < x := by positivity
  have hprod : a * b ≤ (x / 2) ^ 2 := by rw [← hab]; nlinarith [sq_nonneg (a - b)]
  have hexp : 0 ≤ (1 / 2 : ℝ) - η := by linarith
  have htwo : (2 : ℝ) ^ (-(1 - 2 * η)) ≤ 4 / 7 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (show -(1 - 2 * η) ≤ (-7 / 8 : ℝ) by linarith)).trans
      twoRpowBound
  calc
    (a * b) ^ (1 / 2 - η) / x ^ 2 ≤ ((x / 2) ^ 2) ^ (1 / 2 - η) / x ^ 2 :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) hprod hexp) (by positivity)
    _ = x ^ (-1 - 2 * η) * (2 : ℝ) ^ (-(1 - 2 * η)) := by
      rw [← Real.rpow_ofNat (x / 2) 2, ← Real.rpow_mul (by positivity : 0 ≤ x / 2)]
      rw [show (2 : ℝ) * (1 / 2 - η) = 1 - 2 * η by ring]
      rw [Real.div_rpow hx0 (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm, ← Real.rpow_ofNat x 2,
        ← Real.rpow_neg hx0, ← Real.rpow_add hxpos]
      ring_nf
    _ ≤ (4 / 7) * x ^ (-1 - 2 * η) := by
      rw [mul_comm (4 / 7 : ℝ)]
      exact mul_le_mul_of_nonneg_left htwo (by positivity)

theorem Conjectures.Goldbach.AlpogeRouteRieszWeightedPrimePowerTail : by
  classical
  exact
    let mangoldt := fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ)
    let θ := fun n : ℕ => if n.Prime then Real.log (n : ℝ) else 0
    let W := fun (N m : ℕ) (η : ℝ) =>
      ((m : ℝ)*((N-m : ℕ) : ℝ))^(1/2-η)/(N : ℝ)^2
    ∀ (N : ℕ), 4000000000000000000 ≤ N → ∀ η : ℝ, 0 ≤ η → η ≤ 1/16 →
      let A := ∑ m ∈ Finset.range (N+1), W N m η * mangoldt m * mangoldt (N-m)
      let P := ∑ m ∈ Finset.range (N+1), W N m η * θ m * θ (N-m)
      0 ≤ A-P ∧ A-P ≤ (5/3)*(N : ℝ)^(-1/2-2*η)*Real.log (N : ℝ) := by
  classical
  dsimp only
  intro N hN η hη hη'
  let Λ := fun m : ℕ => ArithmeticFunction.vonMangoldt m
  let θ := fun m : ℕ => if m.Prime then Real.log (m : ℝ) else 0
  let D := fun m : ℕ => Λ m - θ m
  let x : ℝ := N
  let W := fun m : ℕ => ((m : ℝ) * ((N - m : ℕ) : ℝ)) ^ (1 / 2 - η) / x ^ 2
  let K : ℝ := (4 / 7) * x ^ (-1 - 2 * η)
  let S := Finset.range (N+1)
  change (0 ≤ (∑ m ∈ S, W m * Λ m * Λ (N - m)) - ∑ m ∈ S, W m * θ m * θ (N - m)) ∧ _
  have hx1 : 1 ≤ x := by
    dsimp [x]
    exact_mod_cast (show 1 ≤ N by omega)
  have hxpos : 0 < x := by positivity
  have θnonneg (m : ℕ) : 0 ≤ θ m := by
    dsimp [θ]
    split
    · apply Real.log_nonneg
      exact_mod_cast (Nat.Prime.one_le ‹m.Prime›)
    · positivity
  have θle (m : ℕ) : θ m ≤ Λ m := by
    dsimp [θ, Λ]
    split
    · rw [ArithmeticFunction.vonMangoldt_apply_prime ‹m.Prime›]
    · exact ArithmeticFunction.vonMangoldt_nonneg
  have Dnonneg (m : ℕ) : 0 ≤ D m := sub_nonneg.mpr (θle m)
  have Wnonneg (m : ℕ) : 0 ≤ W m := by dsimp [W]; positivity
  have Wle (m : ℕ) (hm : m ∈ S) : W m ≤ K := by
    have hmN : m ≤ N := by
      dsimp [S] at hm
      have := Finset.mem_range.mp hm
      omega
    have hadd : (m : ℝ) + ((N - m : ℕ) : ℝ) = x := by
      dsimp [x]
      rw [Nat.cast_sub hmN]
      ring
    exact rieszWeightBound hx1 (by positivity) (by positivity) hadd hη'
  have lognonneg : 0 ≤ Real.log x := Real.log_nonneg hx1
  have Λle (m : ℕ) (hm : m ≤ N) : Λ m ≤ Real.log x := by
    by_cases hm0 : m = 0
    · subst m
      simpa [Λ] using lognonneg
    · exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by positivity) (by dsimp [x]; exact_mod_cast hm))
  have hpoint (m : ℕ) (hm : m ∈ S) :
      W m * Λ m * Λ (N - m) - W m * θ m * θ (N - m) ≤
        (K * Real.log x) * D m + (K * Real.log x) * D (N - m) := by
    have hmN : m ≤ N := by
      dsimp [S] at hm
      have := Finset.mem_range.mp hm
      omega
    have h₁ : W m * Λ (N - m) ≤ K * Real.log x :=
      mul_le_mul (Wle m hm) (Λle (N - m) (by omega))
        ArithmeticFunction.vonMangoldt_nonneg (by dsimp [K]; positivity)
    have h₂ : W m * θ m ≤ K * Real.log x :=
      mul_le_mul (Wle m hm) ((θle m).trans (Λle m hmN)) (θnonneg m)
        (by dsimp [K]; positivity)
    calc
      _ = (W m * Λ (N - m)) * D m + (W m * θ m) * D (N - m) := by dsimp [D]; ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right h₁ (Dnonneg m))
        (mul_le_mul_of_nonneg_right h₂ (Dnonneg (N - m)))
  have reflect : (∑ m ∈ S, D (N - m)) = ∑ m ∈ S, D m := by
    simpa [S] using Finset.sum_range_reflect D (N + 1)
  have herr :
      ((∑ m ∈ S, W m * Λ m * Λ (N - m)) - ∑ m ∈ S, W m * θ m * θ (N - m)) ≤
        (2 * (K * Real.log x)) * ((29 / 20 : ℝ) * x ^ (1 / 2 : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ m ∈ S, ((K * Real.log x) * D m + (K * Real.log x) * D (N - m)) :=
        Finset.sum_le_sum hpoint
      _ = (2 * (K * Real.log x)) * ∑ m ∈ S, D m := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, reflect]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (primePowerMass hN) (by dsimp [K]; positivity)
  constructor
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun m _ ↦ sub_nonneg.mpr ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (θle m) (Wnonneg m)) (θle (N - m))
      (θnonneg (N - m)) (by dsimp [Λ]; positivity)
  · change ((∑ m ∈ S, W m * Λ m * Λ (N - m)) - ∑ m ∈ S, W m * θ m * θ (N - m)) ≤ _
    refine herr.trans ?_
    calc
      _ = (58 / 35 : ℝ) * x ^ (-1 / 2 - 2 * η) * Real.log x := by
        dsimp only [K]
        rw [show (2 * ((4 / 7 : ℝ) * x ^ (-1 - 2 * η) * Real.log x)) *
              ((29 / 20 : ℝ) * x ^ (1 / 2 : ℝ)) =
            (58 / 35 : ℝ) * (x ^ (-1 - 2 * η) * x ^ (1 / 2 : ℝ)) * Real.log x by ring,
          ← Real.rpow_add hxpos]
        rw [show (-1 - 2 * η + 1 / 2 : ℝ) = -1 / 2 - 2 * η by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) lognonneg
