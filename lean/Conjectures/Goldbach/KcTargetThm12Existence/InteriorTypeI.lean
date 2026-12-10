import Conjectures.Goldbach.KcTargetThm12Existence.InteriorComparison
import Conjectures.Goldbach.KcTargetThm12Existence.InteriorReindex

/- Adapted from zicanc, KcTargetThm12Asymptotic, verified at d0eb482f7 (Apache-2.0). -/


/-!
The Type I part: the sums for the primes agree with those of the model up to the factor
`kappa ζ N / log N`.
-/

namespace KcSieveInterior

open Finset

variable {ζ : ℝ}

/-- The indicator `Rz` has norm at most one. -/
theorem typeI_norm_Rz_le (z : ℝ) (n : ℕ) : ‖Rz z n‖ ≤ 1 := by
  unfold Rz
  split_ifs <;> simp

/-- The indicator `Rz` vanishes unless all prime factors exceed `z`. -/
theorem typeI_Rz_eq_zero (z : ℝ) (n : ℕ) (h : ¬ ∀ p ∈ n.primeFactors, z < (p : ℝ)) :
    Rz z n = 0 := by
  unfold Rz
  rw [ite_eq_right h]

/-- The Moebius function has norm at most one. -/
theorem typeI_norm_moebius_le (d : ℕ) :
    ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast, ← Int.cast_abs]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))

/-- A term of the first sum: it vanishes unless `d` is free of prime factors up to `z`. -/
theorem typeI_term1 (z : ℝ) (d : ℕ) (Δ : ℂ) (B : ℝ) (hB : 0 ≤ B)
    (h : (∀ p ∈ d.primeFactors, z < (p : ℝ)) → ‖Δ‖ ≤ B) : ‖nu z d * Δ‖ ≤ B := by
  by_cases hR : ∀ p ∈ d.primeFactors, z < (p : ℝ)
  · have h1 : ‖nu z d‖ ≤ 1 := by
      unfold nu
      rw [norm_mul]
      calc ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ * ‖Rz z d‖ ≤ 1 * 1 :=
            mul_le_mul (typeI_norm_moebius_le d) (typeI_norm_Rz_le z d) (norm_nonneg _)
              zero_le_one
        _ = 1 := one_mul 1
    rw [norm_mul]
    calc ‖nu z d‖ * ‖Δ‖ ≤ 1 * B := mul_le_mul h1 (h hR) (norm_nonneg _) zero_le_one
      _ = B := one_mul B
  · have h0 : nu z d = 0 := by
      unfold nu
      rw [typeI_Rz_eq_zero z d hR, mul_zero]
    rw [h0, zero_mul, norm_zero]
    exact hB

/-- A term of the second sum: it vanishes unless `d * l` is free of prime factors up to `z`. -/
theorem typeI_term2 (z : ℝ) (d l : ℕ) (Δ : ℂ) (B : ℝ) (hB : 0 ≤ B)
    (h : (∀ p ∈ (d * l).primeFactors, z < (p : ℝ)) → ‖Δ‖ ≤ B) :
    ‖((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ) * Rz z (d * l) * Δ‖ ≤
      ArithmeticFunction.vonMangoldt l * B := by
  have hΛ : (0 : ℝ) ≤ ArithmeticFunction.vonMangoldt l := ArithmeticFunction.vonMangoldt_nonneg
  by_cases hR : ∀ p ∈ (d * l).primeFactors, z < (p : ℝ)
  · rw [norm_mul, norm_mul, norm_mul, Complex.norm_of_nonneg hΛ]
    have h1 : ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ * ArithmeticFunction.vonMangoldt l ≤
        1 * ArithmeticFunction.vonMangoldt l :=
      mul_le_mul_of_nonneg_right (typeI_norm_moebius_le d) hΛ
    have h2 : ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ * ArithmeticFunction.vonMangoldt l *
        ‖Rz z (d * l)‖ ≤ 1 * ArithmeticFunction.vonMangoldt l * 1 :=
      mul_le_mul h1 (typeI_norm_Rz_le z (d * l)) (norm_nonneg _) (mul_nonneg zero_le_one hΛ)
    have h3 : ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ * ArithmeticFunction.vonMangoldt l *
        ‖Rz z (d * l)‖ * ‖Δ‖ ≤ 1 * ArithmeticFunction.vonMangoldt l * 1 * B :=
      mul_le_mul h2 (h hR) (norm_nonneg _)
        (mul_nonneg (mul_nonneg zero_le_one hΛ) zero_le_one)
    calc ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ * ArithmeticFunction.vonMangoldt l *
          ‖Rz z (d * l)‖ * ‖Δ‖ ≤ 1 * ArithmeticFunction.vonMangoldt l * 1 * B := h3
      _ = ArithmeticFunction.vonMangoldt l * B := by ring
  · rw [typeI_Rz_eq_zero z (d * l) hR, mul_zero, zero_mul, norm_zero]
    exact mul_nonneg hΛ hB

/-- The harmonic sum up to `n ≤ x` is at most `1 + log x`. -/
theorem typeI_harmonic (n : ℕ) (x : ℝ) (hn : (n : ℝ) ≤ x) (hx : 1 ≤ x) :
    ∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log x := by
  have h := harmonic_le_one_add_log n
  simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  have h1 : ∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / (d : ℝ) = ∑ d ∈ Finset.Icc 1 n, ((d : ℝ))⁻¹ := by
    apply Finset.sum_congr rfl
    intro d _
    rw [one_div]
  rw [h1]
  have h2 : Real.log (n : ℝ) ≤ Real.log x := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg hx
    · exact Real.log_le_log (by exact_mod_cast h0) hn
  linarith

/-- A sum of terms `c / d + W` over `d ≤ n`. -/
theorem typeI_sum_le (n : ℕ) (c W Hb nb : ℝ) (hc : 0 ≤ c) (hW : 0 ≤ W)
    (hH : ∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / (d : ℝ) ≤ Hb) (hn : (n : ℝ) ≤ nb) :
    ∑ d ∈ Finset.Icc 1 n, (c * (1 / (d : ℝ)) + W) ≤ c * Hb + nb * W := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
    Nat.add_sub_cancel]
  have h2 : c * ∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / (d : ℝ) ≤ c * Hb :=
    mul_le_mul_of_nonneg_left hH hc
  have h3 : (n : ℝ) * W ≤ nb * W := mul_le_mul_of_nonneg_right hn hW
  linarith

/-- The algebraic rearrangement behind the decomposition of the difference. -/
theorem typeI_alg_sum (A D R : Finset ℕ) (v κ : ℂ) (w1 : ℕ → ℂ) (w2 : ℕ → ℕ → ℂ)
    (s1 s1' s2 s2' : ℕ → ℕ → ℂ) :
    (v * ∑ a ∈ A, ∑ d ∈ D, w1 d * s1 a d -
          v * ∑ a ∈ A, ∑ d ∈ D, ∑ l ∈ R, w2 d l * s2 a (d * l)) -
        κ * (v * ∑ a ∈ A, ∑ d ∈ D, w1 d * s1' a d -
          v * ∑ a ∈ A, ∑ d ∈ D, ∑ l ∈ R, w2 d l * s2' a (d * l)) =
      v * ∑ a ∈ A, ((∑ d ∈ D, w1 d * (s1 a d - κ * s1' a d)) -
        ∑ d ∈ D, ∑ l ∈ R, w2 d l * (s2 a (d * l) - κ * s2' a (d * l))) := by
  have hX : ∀ a : ℕ, ∑ d ∈ D, w1 d * (s1 a d - κ * s1' a d) =
      (∑ d ∈ D, w1 d * s1 a d) - κ * ∑ d ∈ D, w1 d * s1' a d := by
    intro a
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    ring
  have hY : ∀ a : ℕ, ∑ d ∈ D, ∑ l ∈ R, w2 d l * (s2 a (d * l) - κ * s2' a (d * l)) =
      (∑ d ∈ D, ∑ l ∈ R, w2 d l * s2 a (d * l)) -
        κ * ∑ d ∈ D, ∑ l ∈ R, w2 d l * s2' a (d * l) := by
    intro a
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hZ : ∑ a ∈ A, ((∑ d ∈ D, w1 d * (s1 a d - κ * s1' a d)) -
        ∑ d ∈ D, ∑ l ∈ R, w2 d l * (s2 a (d * l) - κ * s2' a (d * l))) =
      ((∑ a ∈ A, ∑ d ∈ D, w1 d * s1 a d) - κ * ∑ a ∈ A, ∑ d ∈ D, w1 d * s1' a d) -
        ((∑ a ∈ A, ∑ d ∈ D, ∑ l ∈ R, w2 d l * s2 a (d * l)) -
          κ * ∑ a ∈ A, ∑ d ∈ D, ∑ l ∈ R, w2 d l * s2' a (d * l)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_congr rfl (fun a _ => hX a),
      Finset.sum_congr rfl (fun a _ => hY a), Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hZ]
  ring

/-- The difference of the Type I sums as a sum over the multipliers. -/
theorem typeI_decomp (ε η : ℝ) (N k : ℕ) (κ : ℂ) (hu : 1 ≤ u0 η N) (hv : v0 η N < N) :
    (T1 ζ N (Fc ε η N k (c1 N)) - T2 ζ N (Fc ε η N k (c1 N))) -
        κ * (T1 ζ N (Fc ε η N k (c2 N)) - T2 ζ N (Fc ε η N k (c2 N))) =
      (1 / ((Vn ε N k : ℝ) : ℂ)) *
        ∑ a ∈ Aset ε N k,
          ((∑ d ∈ Finset.Icc 1 (D0 N),
              nu (zz ζ N) d * (S1 ζ η N a d (c1 N) - κ * S1 ζ η N a d (c2 N))) -
            ∑ d ∈ Finset.Icc 1 (D0 N), ∑ l ∈ Finset.Icc 1 (R0 N),
              ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
                ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ) * Rz (zz ζ N) (d * l) *
                  (S2 ζ η N a (d * l) (c1 N) - κ * S2 ζ η N a (d * l) (c2 N))) := by
  rw [T1_reindex ε η N k (c1 N) hu hv, T1_reindex ε η N k (c2 N) hu hv,
    T2_reindex ε η N k (c1 N) hu hv, T2_reindex ε η N k (c2 N) hu hv]
  exact typeI_alg_sum (Aset ε N k) (Finset.Icc 1 (D0 N)) (Finset.Icc 1 (R0 N))
    (1 / ((Vn ε N k : ℝ) : ℂ)) κ (fun d => nu (zz ζ N) d)
    (fun d l => ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
      ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ) * Rz (zz ζ N) (d * l))
    (fun a d => S1 ζ η N a d (c1 N)) (fun a d => S1 ζ η N a d (c2 N))
    (fun a h => S2 ζ η N a h (c1 N)) (fun a h => S2 ζ η N a h (c2 N))

/-- The contribution of one multiplier. -/
theorem typeI_per_a (η : ℝ) (N a : ℕ) (κ : ℂ) (E W : ℝ) (hN : 1 ≤ N) (ha : 1 ≤ a)
    (hE : 0 ≤ E) (hW : 0 ≤ W)
    (h1 : ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ (N : ℝ) ^ ((23 : ℝ) / 50) →
      (∀ p ∈ h.primeFactors, zz ζ N < (p : ℝ)) →
      ‖S1 ζ η N a h (c1 N) - κ * S1 ζ η N a h (c2 N)‖ ≤ (N : ℝ) / ((a : ℝ) * (h : ℝ)) * E + W)
    (h2 : ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ (N : ℝ) ^ ((23 : ℝ) / 50) →
      (∀ p ∈ h.primeFactors, zz ζ N < (p : ℝ)) →
      ‖S2 ζ η N a h (c1 N) - κ * S2 ζ η N a h (c2 N)‖ ≤ (N : ℝ) / ((a : ℝ) * (h : ℝ)) * E + W) :
    ‖(∑ d ∈ Finset.Icc 1 (D0 N),
          nu (zz ζ N) d * (S1 ζ η N a d (c1 N) - κ * S1 ζ η N a d (c2 N))) -
        ∑ d ∈ Finset.Icc 1 (D0 N), ∑ l ∈ Finset.Icc 1 (R0 N),
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
            ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ) * Rz (zz ζ N) (d * l) *
              (S2 ζ η N a (d * l) (c1 N) - κ * S2 ζ η N a (d * l) (c2 N))‖ ≤
      1 / (a : ℝ) * ((N : ℝ) * E * ((1 + Real.log (N : ℝ)) +
          Real.log (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2)) +
        (N : ℝ) ^ ((3 : ℝ) / 50) * W * (1 + Real.log (N : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 5)) := by
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNr
  have hD : (D0 N : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 50) := by
    unfold D0 U0
    exact Nat.floor_le (Real.rpow_nonneg hN0.le _)
  have hR : (R0 N : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 5) := by
    unfold R0 V0
    exact Nat.floor_le (Real.rpow_nonneg hN0.le _)
  have hDN : (N : ℝ) ^ ((3 : ℝ) / 50) ≤ (N : ℝ) := by
    calc (N : ℝ) ^ ((3 : ℝ) / 50) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hNr (by norm_num)
      _ = (N : ℝ) := Real.rpow_one _
  have hRN : (N : ℝ) ^ ((2 : ℝ) / 5) ≤ (N : ℝ) := by
    calc (N : ℝ) ^ ((2 : ℝ) / 5) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hNr (by norm_num)
      _ = (N : ℝ) := Real.rpow_one _
  have hD23 : (N : ℝ) ^ ((3 : ℝ) / 50) ≤ (N : ℝ) ^ ((23 : ℝ) / 50) :=
    Real.rpow_le_rpow_of_exponent_le hNr (by norm_num)
  have hDR : (N : ℝ) ^ ((3 : ℝ) / 50) * (N : ℝ) ^ ((2 : ℝ) / 5) =
      (N : ℝ) ^ ((23 : ℝ) / 50) := by
    rw [← Real.rpow_add hN0]
    norm_num
  have hHD : ∑ d ∈ Finset.Icc 1 (D0 N), (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log (N : ℝ) :=
    typeI_harmonic (D0 N) (N : ℝ) (hD.trans hDN) hNr
  have hHR : ∑ l ∈ Finset.Icc 1 (R0 N), (1 : ℝ) / (l : ℝ) ≤ 1 + Real.log (N : ℝ) :=
    typeI_harmonic (R0 N) (N : ℝ) (hR.trans hRN) hNr
  have hfirst : ‖∑ d ∈ Finset.Icc 1 (D0 N),
        nu (zz ζ N) d * (S1 ζ η N a d (c1 N) - κ * S1 ζ η N a d (c2 N))‖ ≤
      (N : ℝ) * E / (a : ℝ) * (1 + Real.log (N : ℝ)) + (N : ℝ) ^ ((3 : ℝ) / 50) * W := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ d ∈ Finset.Icc 1 (D0 N),
          ‖nu (zz ζ N) d * (S1 ζ η N a d (c1 N) - κ * S1 ζ η N a d (c2 N))‖
        ≤ ∑ d ∈ Finset.Icc 1 (D0 N), ((N : ℝ) * E / (a : ℝ) * (1 / (d : ℝ)) + W) := by
          apply Finset.sum_le_sum
          intro d hd
          rw [Finset.mem_Icc] at hd
          have hdD : (d : ℝ) ≤ (D0 N : ℝ) := by exact_mod_cast hd.2
          have hB : 0 ≤ (N : ℝ) / ((a : ℝ) * (d : ℝ)) * E + W := by positivity
          have h3 := typeI_term1 (zz ζ N) d (S1 ζ η N a d (c1 N) - κ * S1 ζ η N a d (c2 N))
            ((N : ℝ) / ((a : ℝ) * (d : ℝ)) * E + W) hB
            (fun hp => h1 d hd.1 ((hdD.trans hD).trans hD23) hp)
          calc ‖nu (zz ζ N) d * (S1 ζ η N a d (c1 N) - κ * S1 ζ η N a d (c2 N))‖
              ≤ (N : ℝ) / ((a : ℝ) * (d : ℝ)) * E + W := h3
            _ = (N : ℝ) * E / (a : ℝ) * (1 / (d : ℝ)) + W := by ring
      _ ≤ (N : ℝ) * E / (a : ℝ) * (1 + Real.log (N : ℝ)) + (N : ℝ) ^ ((3 : ℝ) / 50) * W :=
          typeI_sum_le (D0 N) ((N : ℝ) * E / (a : ℝ)) W (1 + Real.log (N : ℝ))
            ((N : ℝ) ^ ((3 : ℝ) / 50)) (by positivity) hW hHD hD
  have hsecond : ‖∑ d ∈ Finset.Icc 1 (D0 N), ∑ l ∈ Finset.Icc 1 (R0 N),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
          ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ) * Rz (zz ζ N) (d * l) *
            (S2 ζ η N a (d * l) (c1 N) - κ * S2 ζ η N a (d * l) (c2 N))‖ ≤
      Real.log (N : ℝ) * ((N : ℝ) * E * (1 + Real.log (N : ℝ)) / (a : ℝ)) *
          (1 + Real.log (N : ℝ)) +
        (N : ℝ) ^ ((3 : ℝ) / 50) * (Real.log (N : ℝ) * ((N : ℝ) ^ ((2 : ℝ) / 5) * W)) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ d ∈ Finset.Icc 1 (D0 N), ‖∑ l ∈ Finset.Icc 1 (R0 N),
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
            ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ) * Rz (zz ζ N) (d * l) *
              (S2 ζ η N a (d * l) (c1 N) - κ * S2 ζ η N a (d * l) (c2 N))‖
        ≤ ∑ d ∈ Finset.Icc 1 (D0 N),
            (Real.log (N : ℝ) * ((N : ℝ) * E * (1 + Real.log (N : ℝ)) / (a : ℝ)) *
                (1 / (d : ℝ)) +
              Real.log (N : ℝ) * ((N : ℝ) ^ ((2 : ℝ) / 5) * W)) := by
          apply Finset.sum_le_sum
          intro d hd
          rw [Finset.mem_Icc] at hd
          have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd.1
          have hdD : (d : ℝ) ≤ (D0 N : ℝ) := by exact_mod_cast hd.2
          refine (norm_sum_le _ _).trans ?_
          calc ∑ l ∈ Finset.Icc 1 (R0 N), ‖((ArithmeticFunction.moebius d : ℤ) : ℂ) *
                ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ) * Rz (zz ζ N) (d * l) *
                  (S2 ζ η N a (d * l) (c1 N) - κ * S2 ζ η N a (d * l) (c2 N))‖
              ≤ ∑ l ∈ Finset.Icc 1 (R0 N), Real.log (N : ℝ) *
                  ((N : ℝ) * E / ((a : ℝ) * (d : ℝ)) * (1 / (l : ℝ)) + W) := by
                apply Finset.sum_le_sum
                intro l hl
                rw [Finset.mem_Icc] at hl
                have hl0 : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl.1
                have hlR : (l : ℝ) ≤ (R0 N : ℝ) := by exact_mod_cast hl.2
                have hdl1 : 1 ≤ d * l := Nat.mul_pos hd.1 hl.1
                have hdl : ((d * l : ℕ) : ℝ) ≤ (N : ℝ) ^ ((23 : ℝ) / 50) := by
                  rw [Nat.cast_mul, ← hDR]
                  exact mul_le_mul (hdD.trans hD) (hlR.trans hR) hl0.le
                    (Real.rpow_nonneg hN0.le _)
                have hB : 0 ≤ (N : ℝ) / ((a : ℝ) * ((d * l : ℕ) : ℝ)) * E + W := by
                  positivity
                have h3 := typeI_term2 (zz ζ N) d l
                  (S2 ζ η N a (d * l) (c1 N) - κ * S2 ζ η N a (d * l) (c2 N))
                  ((N : ℝ) / ((a : ℝ) * ((d * l : ℕ) : ℝ)) * E + W) hB
                  (fun hp => h2 (d * l) hdl1 hdl hp)
                have hΛ : ArithmeticFunction.vonMangoldt l ≤ Real.log (N : ℝ) := by
                  calc ArithmeticFunction.vonMangoldt l ≤ Real.log (l : ℝ) :=
                        ArithmeticFunction.vonMangoldt_le_log
                    _ ≤ Real.log (N : ℝ) := Real.log_le_log hl0 ((hlR.trans hR).trans hRN)
                calc ‖((ArithmeticFunction.moebius d : ℤ) : ℂ) *
                      ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ) * Rz (zz ζ N) (d * l) *
                        (S2 ζ η N a (d * l) (c1 N) - κ * S2 ζ η N a (d * l) (c2 N))‖
                    ≤ ArithmeticFunction.vonMangoldt l *
                        ((N : ℝ) / ((a : ℝ) * ((d * l : ℕ) : ℝ)) * E + W) := h3
                  _ ≤ Real.log (N : ℝ) *
                        ((N : ℝ) / ((a : ℝ) * ((d * l : ℕ) : ℝ)) * E + W) :=
                      mul_le_mul_of_nonneg_right hΛ hB
                  _ = Real.log (N : ℝ) *
                        ((N : ℝ) * E / ((a : ℝ) * (d : ℝ)) * (1 / (l : ℝ)) + W) := by
                      rw [Nat.cast_mul]
                      ring
            _ = Real.log (N : ℝ) * ∑ l ∈ Finset.Icc 1 (R0 N),
                  ((N : ℝ) * E / ((a : ℝ) * (d : ℝ)) * (1 / (l : ℝ)) + W) := by
                rw [Finset.mul_sum]
            _ ≤ Real.log (N : ℝ) * ((N : ℝ) * E / ((a : ℝ) * (d : ℝ)) *
                  (1 + Real.log (N : ℝ)) + (N : ℝ) ^ ((2 : ℝ) / 5) * W) :=
                mul_le_mul_of_nonneg_left
                  (typeI_sum_le (R0 N) ((N : ℝ) * E / ((a : ℝ) * (d : ℝ))) W
                    (1 + Real.log (N : ℝ)) ((N : ℝ) ^ ((2 : ℝ) / 5)) (by positivity) hW hHR hR)
                  hL
            _ = Real.log (N : ℝ) * ((N : ℝ) * E * (1 + Real.log (N : ℝ)) / (a : ℝ)) *
                    (1 / (d : ℝ)) +
                  Real.log (N : ℝ) * ((N : ℝ) ^ ((2 : ℝ) / 5) * W) := by ring
      _ ≤ Real.log (N : ℝ) * ((N : ℝ) * E * (1 + Real.log (N : ℝ)) / (a : ℝ)) *
            (1 + Real.log (N : ℝ)) +
          (N : ℝ) ^ ((3 : ℝ) / 50) * (Real.log (N : ℝ) * ((N : ℝ) ^ ((2 : ℝ) / 5) * W)) :=
          typeI_sum_le (D0 N)
            (Real.log (N : ℝ) * ((N : ℝ) * E * (1 + Real.log (N : ℝ)) / (a : ℝ)))
            (Real.log (N : ℝ) * ((N : ℝ) ^ ((2 : ℝ) / 5) * W)) (1 + Real.log (N : ℝ))
            ((N : ℝ) ^ ((3 : ℝ) / 50)) (by positivity) (by positivity) hHD hD
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add hfirst hsecond).trans (le_of_eq ?_)
  ring

/-- The logarithm is eventually at least two. -/
theorem typeI_eventually_two_le_log :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ Real.log (N : ℝ) := by
  have h2 : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact Filter.eventually_atTop.mp (h2.eventually (Filter.eventually_ge_atTop 2))

/-- A fixed power of the logarithm is eventually below `N ^ (1 / 100)`. -/
theorem typeI_eventually_log_pow (K : ℝ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    K * Real.log (N : ℝ) ^ 11 ≤ (N : ℝ) ^ ((1 : ℝ) / 100) := by
  have h1 : Asymptotics.IsLittleO Filter.atTop (fun x : ℝ => Real.log x ^ (11 : ℝ))
      (fun x : ℝ => x ^ ((1 : ℝ) / 100)) :=
    isLittleO_log_rpow_rpow_atTop 11 (by norm_num)
  have hK : (0 : ℝ) < |K| + 1 := by positivity
  have h2 : ∀ᶠ x : ℝ in Filter.atTop, ‖Real.log x ^ (11 : ℝ)‖ ≤
      1 / (|K| + 1) * ‖x ^ ((1 : ℝ) / 100)‖ := h1.def (by positivity)
  have h3 : ∀ᶠ N : ℕ in Filter.atTop, ‖Real.log (N : ℝ) ^ (11 : ℝ)‖ ≤
      1 / (|K| + 1) * ‖(N : ℝ) ^ ((1 : ℝ) / 100)‖ :=
    tendsto_natCast_atTop_atTop.eventually h2
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp h3
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have h := hN₀ N (le_trans (le_max_left _ _) hN)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hN
  have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h
  have h11 : Real.log (N : ℝ) ^ (11 : ℝ) = Real.log (N : ℝ) ^ 11 := by
    exact_mod_cast Real.rpow_natCast (Real.log (N : ℝ)) 11
  rw [h11] at h
  have hP : 0 ≤ Real.log (N : ℝ) ^ 11 := pow_nonneg hL 11
  have h4 : (|K| + 1) * Real.log (N : ℝ) ^ 11 ≤ (N : ℝ) ^ ((1 : ℝ) / 100) := by
    calc (|K| + 1) * Real.log (N : ℝ) ^ 11
        ≤ (|K| + 1) * (1 / (|K| + 1) * (N : ℝ) ^ ((1 : ℝ) / 100)) :=
          mul_le_mul_of_nonneg_left h hK.le
      _ = (N : ℝ) ^ ((1 : ℝ) / 100) := by field_simp
  calc K * Real.log (N : ℝ) ^ 11 ≤ (|K| + 1) * Real.log (N : ℝ) ^ 11 := by
        apply mul_le_mul_of_nonneg_right _ hP
        linarith [le_abs_self K]
    _ ≤ (N : ℝ) ^ ((1 : ℝ) / 100) := h4

/-- The final inequality in the variables `x = N ^ (1 / 100)`, `L = log N`,
`q = L ^ (-10)`. -/
theorem typeI_alg (K x L q : ℝ) (hK : 0 ≤ K) (hL : 2 ≤ L) (hq0 : 0 < q)
    (hq : q * L ^ 10 = 1) (hx : K * 4 * L ^ 11 ≤ x) (hx1 : 1 ≤ x) :
    x ^ 100 * (q * q) * ((1 + L) + L * (1 + L) ^ 2) +
        K * (x * (x ^ 6 * x ^ 52 * (1 + L * x ^ 40))) ≤ x ^ 100 * q := by
  have hL0 : 0 < L := by linarith
  have hx0 : 0 < x := by linarith
  have hP : (1 + L) + L * (1 + L) ^ 2 ≤ 6 * L ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hL),
      mul_nonneg hL0.le (sub_nonneg.mpr hL)]
  have hL7 : (12 : ℝ) ≤ L ^ 7 := by
    calc (12 : ℝ) ≤ 2 ^ 7 := by norm_num
      _ ≤ L ^ 7 := pow_le_pow_left₀ (by norm_num) hL 7
  have hP2 : (1 + L) + L * (1 + L) ^ 2 ≤ 1 / 2 * L ^ 10 := by
    calc (1 + L) + L * (1 + L) ^ 2 ≤ 6 * L ^ 3 := hP
      _ = 1 / 2 * (L ^ 3 * 12) := by ring
      _ ≤ 1 / 2 * (L ^ 3 * L ^ 7) := by gcongr
      _ = 1 / 2 * L ^ 10 := by ring
  have hA : x ^ 100 * (q * q) * ((1 + L) + L * (1 + L) ^ 2) ≤ 1 / 2 * (x ^ 100 * q) := by
    calc x ^ 100 * (q * q) * ((1 + L) + L * (1 + L) ^ 2)
        ≤ x ^ 100 * (q * q) * (1 / 2 * L ^ 10) := by gcongr
      _ = 1 / 2 * (x ^ 100 * q) * (q * L ^ 10) := by ring
      _ = 1 / 2 * (x ^ 100 * q) := by rw [hq, mul_one]
  have h40 : 1 ≤ L * x ^ 40 := by
    have h1 : (1 : ℝ) ≤ x ^ 40 := one_le_pow₀ hx1
    nlinarith
  have hLq : L ^ 11 * q = L := by
    calc L ^ 11 * q = L * (q * L ^ 10) := by ring
      _ = L := by rw [hq, mul_one]
  have hB : K * (x * (x ^ 6 * x ^ 52 * (1 + L * x ^ 40))) ≤ 1 / 2 * (x ^ 100 * q) := by
    calc K * (x * (x ^ 6 * x ^ 52 * (1 + L * x ^ 40)))
        ≤ K * (x * (x ^ 6 * x ^ 52 * (2 * (L * x ^ 40)))) := by
          gcongr
          linarith
      _ = 2 * K * x ^ 99 * (L ^ 11 * q) := by
          rw [hLq]
          ring
      _ = 1 / 2 * (x ^ 99 * q) * (K * 4 * L ^ 11) := by ring
      _ ≤ 1 / 2 * (x ^ 99 * q) * x := by gcongr
      _ = 1 / 2 * (x ^ 100 * q) := by ring
  linarith

/-- The total bound is at most `N * L ^ (-10)` for large `N`. -/
theorem typeI_final (k : ℕ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (N : ℝ) * Real.log (N : ℝ) ^ (-(20 : ℝ)) *
          ((1 + Real.log (N : ℝ)) + Real.log (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2) +
        (2 : ℝ) ^ k * ((N : ℝ) ^ ((1 : ℝ) / 100) *
          ((N : ℝ) ^ ((3 : ℝ) / 50) * (N : ℝ) ^ ((13 : ℝ) / 25) *
            (1 + Real.log (N : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 5)))) ≤
      (N : ℝ) * Real.log (N : ℝ) ^ (-(10 : ℝ)) := by
  obtain ⟨N₁, hN₁⟩ := typeI_eventually_log_pow ((2 : ℝ) ^ k * 4)
  obtain ⟨N₂, hN₂⟩ := typeI_eventually_two_le_log
  refine ⟨max (max N₁ N₂) 1, fun N hN => ?_⟩
  have hNN₁ : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNN₂ : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hL : 2 ≤ Real.log (N : ℝ) := hN₂ N hNN₂
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  have hx := hN₁ N hNN₁
  have hx1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100) := Real.one_le_rpow hNr (by norm_num)
  have e6 : (N : ℝ) ^ ((3 : ℝ) / 50) = ((N : ℝ) ^ ((1 : ℝ) / 100)) ^ 6 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    congr 1
    norm_num
  have e52 : (N : ℝ) ^ ((13 : ℝ) / 25) = ((N : ℝ) ^ ((1 : ℝ) / 100)) ^ 52 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    congr 1
    norm_num
  have e40 : (N : ℝ) ^ ((2 : ℝ) / 5) = ((N : ℝ) ^ ((1 : ℝ) / 100)) ^ 40 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    congr 1
    norm_num
  have e100 : ((N : ℝ) ^ ((1 : ℝ) / 100)) ^ 100 = (N : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    have h100 : (1 : ℝ) / 100 * ((100 : ℕ) : ℝ) = 1 := by norm_num
    rw [h100, Real.rpow_one]
  have hq20 : Real.log (N : ℝ) ^ (-(20 : ℝ)) =
      Real.log (N : ℝ) ^ (-(10 : ℝ)) * Real.log (N : ℝ) ^ (-(10 : ℝ)) := by
    rw [← Real.rpow_add hL0]
    norm_num
  have hq1 : Real.log (N : ℝ) ^ (-(10 : ℝ)) * Real.log (N : ℝ) ^ 10 = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hL0]
    norm_num
  have hq0 : 0 < Real.log (N : ℝ) ^ (-(10 : ℝ)) := Real.rpow_pos_of_pos hL0 _
  have key := typeI_alg ((2 : ℝ) ^ k) ((N : ℝ) ^ ((1 : ℝ) / 100)) (Real.log (N : ℝ))
    (Real.log (N : ℝ) ^ (-(10 : ℝ))) (by positivity) hL hq0 hq1 hx hx1
  rw [e100] at key
  rw [hq20, e6, e52, e40]
  exact key

/-- Combination of the sum over the multipliers with the normalisation. -/
theorem typeI_combine (V C1 C2 cd M K B : ℝ) (hV : 0 < V) (hC2 : 0 ≤ C2) (hcd0 : 0 ≤ cd)
    (hcd : cd ≤ M) (hK : 1 / V ≤ K) (hfin : C1 + K * (M * C2) ≤ B) :
    1 / V * (V * C1 + cd * C2) ≤ B := by
  have h1 : 1 / V * (V * C1 + cd * C2) = C1 + 1 / V * (cd * C2) := by
    field_simp
  have hV1 : 0 ≤ 1 / V := by positivity
  have h2 : 1 / V * (cd * C2) ≤ K * (M * C2) :=
    mul_le_mul hK (mul_le_mul_of_nonneg_right hcd hC2) (mul_nonneg hcd0 hC2) (hV1.trans hK)
  rw [h1]
  linarith

theorem typeI_main (hζ₀ : 0 < ζ) (hζ₁ : ζ < 1) (C : ℝ) (hC0 : 0 ≤ C) (hC : ProgressionEstimate C)
    (ε : ℝ) (hε : 0 < ε) (k : ℕ) (η : ℝ) (hη : 0 < η) (hη4 : η ≤ 1 / 4) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → AGood ζ ε N k →
      ‖(T1 ζ N (Fc ε η N k (c1 N)) - T2 ζ N (Fc ε η N k (c1 N))) -
          ((kappa ζ N / Real.log (N : ℝ) : ℝ) : ℂ) *
            (T1 ζ N (Fc ε η N k (c2 N)) - T2 ζ N (Fc ε η N k (c2 N)))‖ ≤
        (N : ℝ) * Real.log (N : ℝ) ^ (-(10 : ℝ)) := by
  obtain ⟨N₁, hN₁⟩ := compare_S1 hζ₀ hζ₁ C hC0 hC ε hε k η hη hη4
  obtain ⟨N₂, hN₂⟩ := compare_S2 hζ₀ hζ₁ C hC0 hC ε hε k η hη hη4
  obtain ⟨N₃, hN₃⟩ := typeI_final k
  refine ⟨max (max N₁ N₂) (max N₃ 1), fun N hN hev hG => ?_⟩
  have hNN₁ : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNN₂ : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNN₃ : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN1 : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hu : 1 ≤ u0 η N := by
    unfold u0
    rw [Nat.one_le_ceil_iff]
    exact mul_pos hη hN0
  have hv : v0 η N < N := by
    unfold v0
    rw [Nat.floor_lt (mul_nonneg (by linarith) hN0.le)]
    nlinarith [mul_pos hη hN0]
  have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNr
  have hE : 0 ≤ Real.log (N : ℝ) ^ (-(20 : ℝ)) := Real.rpow_nonneg hL _
  have hW : 0 ≤ (N : ℝ) ^ ((13 : ℝ) / 25) := Real.rpow_nonneg hN0.le _
  have hVlo : (1 / 2 : ℝ) ^ k ≤ Vn ε N k := hG.V_lo
  have hVpos : 0 < Vn ε N k := lt_of_lt_of_le (by positivity) hVlo
  have h2k : 1 / Vn ε N k ≤ (2 : ℝ) ^ k := by
    have h := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ k) hVlo
    rw [one_div_pow, one_div_one_div] at h
    exact h
  have hnV : ‖(1 / ((Vn ε N k : ℝ) : ℂ))‖ = 1 / Vn ε N k := by
    rw [norm_div, norm_one, Complex.norm_of_nonneg hVpos.le]
  rw [typeI_decomp ε η N k ((kappa ζ N / Real.log (N : ℝ) : ℝ) : ℂ) hu hv, norm_mul, hnV]
  refine le_trans (mul_le_mul_of_nonneg_left
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha =>
      typeI_per_a η N a ((kappa ζ N / Real.log (N : ℝ) : ℝ) : ℂ)
        (Real.log (N : ℝ) ^ (-(20 : ℝ))) ((N : ℝ) ^ ((13 : ℝ) / 25)) hN1 (Aset_pos ha) hE hW
        (fun h hh1 hh2 hh3 => hN₁ N hNN₁ hev hG a ha h hh1 hh2 hh3)
        (fun h hh1 hh2 hh3 => hN₂ N hNN₂ hev hG a ha h hh1 hh2 hh3)))
    (by positivity)) ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hG.sum_inv, Finset.sum_const, nsmul_eq_mul]
  exact typeI_combine _ _ _ _ _ _ _ hVpos (by positivity) (Nat.cast_nonneg _) hG.card_le h2k
    (hN₃ N hNN₃)

end KcSieveInterior
