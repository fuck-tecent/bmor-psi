import Mathlib
import Conjectures.Goldbach.Dfi1997BilinearKloostermanFractionTheoremOne
import Conjectures.Goldbach.Dfi1997BilinearKloostermanFractionTheoremTwo

/-
Theorem 3 of Duke-Friedlander-Iwaniec, Bilinear forms with Kloosterman fractions,
Invent. Math. 128 (1997), eq. (1.6), deduced from Theorems 1 and 2 of the same paper
(the verified modules for eqs. (1.4) and (1.5)) by interpolation.

Write s = M + N, P = M N, T = a + P, mu = min, m = max.  Theorem 1 gives the factor
sqrt s + sqrt (T / P) mu up to P to the power eps / 2, and the second summand squared is
T mu / m.  If T mu^29 is at most s m^29 this is at most T^(28/29) s^(1/29), which is the
square of the target.  Otherwise m^59 is at most T^30, so s^(295/1392) is at most
2 T^(25/232) and Theorem 2 is at most twice the target.
-/

namespace DFIThree

theorem three_core (x A1 A2 a M N ε C1 C2 : ℝ) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2)
    (ha : 1 ≤ a) (hM : 1 ≤ M) (hN : 1 ≤ N) (hε : 0 < ε) (hC1 : 0 < C1) (hC2 : 0 < C2)
    (e1 : x ≤ C1 * A1 * A2 *
      (Real.sqrt (M + N) + Real.sqrt (1 + a / (M * N)) * min M N) * (M * N) ^ (ε / 2))
    (e2 : x ≤ C2 * A1 * A2 * (a + M * N) ^ ((3 : ℝ) / 8) * (M + N) ^ ((11 : ℝ) / 48 + ε)) :
    x ≤ (2 * C1 + 2 * C2) * A1 * A2 * (a + M * N) ^ ((14 : ℝ) / 29) *
      (M + N) ^ ((1 : ℝ) / 58 + ε) := by
  have hμm : min M N * max M N = M * N := min_mul_max M N
  have hμ1 : 1 ≤ min M N := le_min hM hN
  have hμm' : min M N ≤ max M N := min_le_max
  have hms : max M N ≤ M + N := max_le (by linarith) (by linarith)
  have hs2m : M + N ≤ 2 * max M N := by
    have h1 := le_max_left M N
    have h2 := le_max_right M N
    linarith
  have hP1 : 1 ≤ M * N := by nlinarith
  have hsT : M + N ≤ a + M * N := by nlinarith
  have hPs : M * N ≤ (M + N) ^ 2 := by nlinarith
  generalize hsdef : M + N = s at *
  generalize hPdef : M * N = P at *
  generalize hμdef : min M N = μ at *
  generalize hmdef : max M N = m at *
  generalize hTdef : a + P = T at *
  have hPT : P ≤ T := by rw [← hTdef]; linarith
  have hm1 : 1 ≤ m := hμ1.trans hμm'
  have hs0 : 0 < s := by linarith
  have hT0 : 0 < T := by linarith
  have hP0 : 0 < P := by linarith
  have hμ0 : 0 < μ := by linarith
  have hm0 : 0 < m := by linarith
  have hB3pos : 0 < T ^ ((14 : ℝ) / 29) * s ^ ((1 : ℝ) / 58 + ε) := by positivity
  have hK : 0 ≤ A1 * A2 * (T ^ ((14 : ℝ) / 29) * s ^ ((1 : ℝ) / 58 + ε)) := by positivity
  have hB3split : T ^ ((14 : ℝ) / 29) * s ^ ((1 : ℝ) / 58 + ε) =
      T ^ ((14 : ℝ) / 29) * s ^ ((1 : ℝ) / 58) * s ^ ε := by
    rw [Real.rpow_add hs0, mul_assoc]
  by_cases hcase : T * μ ^ 29 ≤ s * m ^ 29
  · -- Theorem 1 wins
    have hPε : P ^ (ε / 2) ≤ s ^ ε := by
      calc P ^ (ε / 2) ≤ (s ^ 2) ^ (ε / 2) := Real.rpow_le_rpow hP0.le hPs (by positivity)
        _ = s ^ ε := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
            congr 1
            push_cast
            ring
    have hsqrt : Real.sqrt s ≤ T ^ ((14 : ℝ) / 29) * s ^ ((1 : ℝ) / 58) := by
      rw [Real.sqrt_eq_rpow]
      have h1 : s ^ ((1 : ℝ) / 2) = s ^ ((14 : ℝ) / 29) * s ^ ((1 : ℝ) / 58) := by
        rw [← Real.rpow_add hs0]
        norm_num
      have h2 : s ^ ((14 : ℝ) / 29) ≤ T ^ ((14 : ℝ) / 29) :=
        Real.rpow_le_rpow hs0.le hsT (by norm_num)
      rw [h1]
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    have hE0nn : 0 ≤ Real.sqrt (1 + a / P) * μ := by positivity
    have hT' : T = a + μ * m := by rw [← hTdef, hμm]
    have hE0sq : (Real.sqrt (1 + a / P) * μ) ^ 2 = T * μ / m := by
      rw [mul_pow, Real.sq_sqrt (by positivity), hT', ← hμm]
      field_simp
      ring
    have h1 : T ≤ s * (m / μ) ^ 29 := by
      rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
      exact hcase
    have h2 : T ^ ((1 : ℝ) / 29) ≤ s ^ ((1 : ℝ) / 29) * (m / μ) := by
      calc T ^ ((1 : ℝ) / 29) ≤ (s * (m / μ) ^ 29) ^ ((1 : ℝ) / 29) :=
            Real.rpow_le_rpow hT0.le h1 (by norm_num)
        _ = s ^ ((1 : ℝ) / 29) * (m / μ) := by
            rw [Real.mul_rpow hs0.le (by positivity), ← Real.rpow_natCast (m / μ) 29,
              ← Real.rpow_mul (by positivity)]
            norm_num
    have hT28 : (T ^ ((14 : ℝ) / 29)) ^ 2 = T ^ ((28 : ℝ) / 29) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
      norm_num
    have hs29 : (s ^ ((1 : ℝ) / 58)) ^ 2 = s ^ ((1 : ℝ) / 29) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
      norm_num
    have hTsplit : T ^ ((28 : ℝ) / 29) * T ^ ((1 : ℝ) / 29) = T := by
      rw [← Real.rpow_add hT0]
      norm_num
    have h3 : (Real.sqrt (1 + a / P) * μ) ^ 2 ≤
        (T ^ ((14 : ℝ) / 29) * s ^ ((1 : ℝ) / 58)) ^ 2 := by
      rw [hE0sq, mul_pow, hT28, hs29]
      calc T * μ / m = T ^ ((28 : ℝ) / 29) * (T ^ ((1 : ℝ) / 29) * (μ / m)) := by
            rw [← mul_assoc, hTsplit, mul_div_assoc]
        _ ≤ T ^ ((28 : ℝ) / 29) * (s ^ ((1 : ℝ) / 29) * (m / μ) * (μ / m)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = T ^ ((28 : ℝ) / 29) * s ^ ((1 : ℝ) / 29) := by
            field_simp
    have hE0 : Real.sqrt (1 + a / P) * μ ≤ T ^ ((14 : ℝ) / 29) * s ^ ((1 : ℝ) / 58) :=
      (pow_le_pow_iff_left₀ hE0nn (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).mp h3
    have hYZ : (Real.sqrt s + Real.sqrt (1 + a / P) * μ) * P ^ (ε / 2) ≤
        2 * (T ^ ((14 : ℝ) / 29) * s ^ ((1 : ℝ) / 58 + ε)) := by
      have hsum : Real.sqrt s + Real.sqrt (1 + a / P) * μ ≤
          2 * (T ^ ((14 : ℝ) / 29) * s ^ ((1 : ℝ) / 58)) := by linarith
      calc (Real.sqrt s + Real.sqrt (1 + a / P) * μ) * P ^ (ε / 2)
          ≤ (2 * (T ^ ((14 : ℝ) / 29) * s ^ ((1 : ℝ) / 58))) * s ^ ε :=
            mul_le_mul hsum hPε (by positivity) (by positivity)
        _ = 2 * (T ^ ((14 : ℝ) / 29) * s ^ ((1 : ℝ) / 58 + ε)) := by
            rw [hB3split]
            ring
    have hC2K : 0 ≤ C2 * (A1 * A2 * (T ^ ((14 : ℝ) / 29) * s ^ ((1 : ℝ) / 58 + ε))) :=
      mul_nonneg hC2.le hK
    calc x ≤ C1 * A1 * A2 * (Real.sqrt s + Real.sqrt (1 + a / P) * μ) * P ^ (ε / 2) := e1
      _ = C1 * A1 * A2 * ((Real.sqrt s + Real.sqrt (1 + a / P) * μ) * P ^ (ε / 2)) := by ring
      _ ≤ C1 * A1 * A2 * (2 * (T ^ ((14 : ℝ) / 29) * s ^ ((1 : ℝ) / 58 + ε))) :=
          mul_le_mul_of_nonneg_left hYZ (by positivity)
      _ ≤ (2 * C1 + 2 * C2) * A1 * A2 * T ^ ((14 : ℝ) / 29) * s ^ ((1 : ℝ) / 58 + ε) := by
          linarith
  · -- Theorem 2 wins
    have hlt : s * m ^ 29 < T * μ ^ 29 := not_le.mp hcase
    have hA : (μ * m) ^ 29 ≤ T ^ 29 := by
      apply pow_le_pow_left₀ (by positivity)
      rw [hμm]
      exact hPT
    have hB : m ^ 30 ≤ T * μ ^ 29 := by
      have h' : m * m ^ 29 ≤ s * m ^ 29 := mul_le_mul_of_nonneg_right hms (by positivity)
      have h'' : m ^ 30 = m * m ^ 29 := by ring
      linarith
    have hC : μ ^ 29 * m ^ 59 ≤ μ ^ 29 * T ^ 30 := by
      calc μ ^ 29 * m ^ 59 = (μ * m) ^ 29 * m ^ 30 := by ring
        _ ≤ T ^ 29 * (T * μ ^ 29) := mul_le_mul hA hB (by positivity) (by positivity)
        _ = μ ^ 29 * T ^ 30 := by ring
    have h30 : m ^ 59 ≤ T ^ 30 := le_of_mul_le_mul_left hC (by positivity)
    have hs59 : s ^ 59 ≤ (2 : ℝ) ^ 59 * T ^ 30 := by
      calc s ^ 59 ≤ (2 * m) ^ 59 := pow_le_pow_left₀ hs0.le hs2m 59
        _ = 2 ^ 59 * m ^ 59 := by rw [mul_pow]
        _ ≤ 2 ^ 59 * T ^ 30 := mul_le_mul_of_nonneg_left h30 (by positivity)
    have hsle : s ≤ 2 * T ^ ((30 : ℝ) / 59) := by
      have h := Real.rpow_le_rpow (by positivity) hs59 (by norm_num : (0 : ℝ) ≤ 1 / 59)
      have hl : (s ^ 59) ^ ((1 : ℝ) / 59) = s := by
        rw [← Real.rpow_natCast s 59, ← Real.rpow_mul hs0.le]
        norm_num
      have hr : ((2 : ℝ) ^ 59 * T ^ 30) ^ ((1 : ℝ) / 59) = 2 * T ^ ((30 : ℝ) / 59) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (2 : ℝ) 59,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast T 30, ← Real.rpow_mul hT0.le]
        norm_num
      rw [hl, hr] at h
      exact h
    have hpow : s ^ ((295 : ℝ) / 1392) ≤ 2 * T ^ ((25 : ℝ) / 232) := by
      calc s ^ ((295 : ℝ) / 1392) ≤ (2 * T ^ ((30 : ℝ) / 59)) ^ ((295 : ℝ) / 1392) :=
            Real.rpow_le_rpow hs0.le hsle (by norm_num)
        _ = 2 ^ ((295 : ℝ) / 1392) * T ^ ((25 : ℝ) / 232) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hT0.le]
            norm_num
        _ ≤ 2 * T ^ ((25 : ℝ) / 232) := by
            have h2 : (2 : ℝ) ^ ((295 : ℝ) / 1392) ≤ 2 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            rw [Real.rpow_one] at h2
            exact mul_le_mul_of_nonneg_right h2 (by positivity)
    have hsexp : s ^ ((11 : ℝ) / 48 + ε) = s ^ ((1 : ℝ) / 58 + ε) * s ^ ((295 : ℝ) / 1392) := by
      rw [← Real.rpow_add hs0]
      congr 1
      ring
    have hTexp : T ^ ((3 : ℝ) / 8) * T ^ ((25 : ℝ) / 232) = T ^ ((14 : ℝ) / 29) := by
      rw [← Real.rpow_add hT0]
      norm_num
    have hYZ : T ^ ((3 : ℝ) / 8) * s ^ ((11 : ℝ) / 48 + ε) ≤
        2 * (T ^ ((14 : ℝ) / 29) * s ^ ((1 : ℝ) / 58 + ε)) := by
      rw [hsexp]
      calc T ^ ((3 : ℝ) / 8) * (s ^ ((1 : ℝ) / 58 + ε) * s ^ ((295 : ℝ) / 1392))
          ≤ T ^ ((3 : ℝ) / 8) * (s ^ ((1 : ℝ) / 58 + ε) * (2 * T ^ ((25 : ℝ) / 232))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = 2 * (T ^ ((3 : ℝ) / 8) * T ^ ((25 : ℝ) / 232) * s ^ ((1 : ℝ) / 58 + ε)) := by ring
        _ = 2 * (T ^ ((14 : ℝ) / 29) * s ^ ((1 : ℝ) / 58 + ε)) := by rw [hTexp]
    have hC1K : 0 ≤ C1 * (A1 * A2 * (T ^ ((14 : ℝ) / 29) * s ^ ((1 : ℝ) / 58 + ε))) :=
      mul_nonneg hC1.le hK
    calc x ≤ C2 * A1 * A2 * T ^ ((3 : ℝ) / 8) * s ^ ((11 : ℝ) / 48 + ε) := e2
      _ = C2 * A1 * A2 * (T ^ ((3 : ℝ) / 8) * s ^ ((11 : ℝ) / 48 + ε)) := by ring
      _ ≤ C2 * A1 * A2 * (2 * (T ^ ((14 : ℝ) / 29) * s ^ ((1 : ℝ) / 58 + ε))) :=
          mul_le_mul_of_nonneg_left hYZ (by positivity)
      _ ≤ (2 * C1 + 2 * C2) * A1 * A2 * T ^ ((14 : ℝ) / 29) * s ^ ((1 : ℝ) / 58 + ε) := by
          linarith

theorem three_of_one_two
    (h1 : letI := Classical.propDecidable;
    ∀ (ε : ℝ), 0 < ε →
      ∃ (C : ℝ), 0 < C ∧
        ∀ (a M N : ℕ) (α β : ℕ → ℂ),
          1 ≤ a → 1 ≤ M → 1 ≤ N →
          ‖∑ m ∈ Finset.Ioc M (2 * M),
              ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => Nat.Coprime m n),
                α m * β n *
                  Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                    (((a * (m : ZMod n)⁻¹.val : ℕ) : ℝ) : ℂ) / (n : ℂ))‖ ≤
            C * Real.sqrt (∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ^ 2) *
              Real.sqrt (∑ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ^ 2) *
              (Real.sqrt ((M : ℝ) + (N : ℝ)) +
                Real.sqrt (1 + (a : ℝ) / ((M : ℝ) * (N : ℝ))) * (min (M : ℝ) (N : ℝ))) *
              (((M * N : ℕ) : ℝ) ^ ε))
    (h2 : letI := Classical.propDecidable;
    ∀ (ε : ℝ), 0 < ε →
      ∃ (C : ℝ), 0 < C ∧
        ∀ (a M N : ℕ) (α β : ℕ → ℂ),
          1 ≤ a → 1 ≤ M → 1 ≤ N →
          ‖∑ m ∈ Finset.Ioc M (2 * M),
              ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => Nat.Coprime m n),
                α m * β n *
                  Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                    (((a * (m : ZMod n)⁻¹.val : ℕ) : ℝ) : ℂ) / (n : ℂ))‖ ≤
            C * Real.sqrt (∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ^ 2) *
              Real.sqrt (∑ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ^ 2) *
              (((a : ℝ) + (M : ℝ) * (N : ℝ)) ^ ((3 : ℝ) / 8)) *
              (((M : ℝ) + (N : ℝ)) ^ (((11 : ℝ) / 48) + ε))) :
    (letI := Classical.propDecidable;
    ∀ (ε : ℝ), 0 < ε →
      ∃ (C : ℝ), 0 < C ∧
        ∀ (a M N : ℕ) (α β : ℕ → ℂ),
          1 ≤ a → 1 ≤ M → 1 ≤ N →
          ‖∑ m ∈ Finset.Ioc M (2 * M),
              ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => Nat.Coprime m n),
                α m * β n *
                  Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                    (((a * (m : ZMod n)⁻¹.val : ℕ) : ℝ) : ℂ) / (n : ℂ))‖ ≤
            C * Real.sqrt (∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ^ 2) *
              Real.sqrt (∑ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ^ 2) *
              (((a : ℝ) + (M : ℝ) * (N : ℝ)) ^ ((14 : ℝ) / 29)) *
              (((M : ℝ) + (N : ℝ)) ^ (((1 : ℝ) / 58) + ε))) := by
  intro ε hε
  obtain ⟨C1, hC1, H1⟩ := h1 (ε / 2) (by positivity)
  obtain ⟨C2, hC2, H2⟩ := h2 ε hε
  refine ⟨2 * C1 + 2 * C2, by positivity, ?_⟩
  intro a M N α β ha hM hN
  have e1 := H1 a M N α β ha hM hN
  have e2 := H2 a M N α β ha hM hN
  rw [Nat.cast_mul] at e1
  have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hMR : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact three_core _ _ _ (a : ℝ) (M : ℝ) (N : ℝ) ε C1 C2 (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) haR hMR hNR hε hC1 hC2 e1 e2

end DFIThree

theorem Conjectures.Goldbach.Dfi1997BilinearKloostermanFractionTheoremThree : (letI := Classical.propDecidable;
∀ (ε : ℝ), 0 < ε →
  ∃ (C : ℝ), 0 < C ∧
    ∀ (a M N : ℕ) (α β : ℕ → ℂ),
      1 ≤ a → 1 ≤ M → 1 ≤ N →
      ‖∑ m ∈ Finset.Ioc M (2 * M),
          ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => Nat.Coprime m n),
            α m * β n *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                (((a * (m : ZMod n)⁻¹.val : ℕ) : ℝ) : ℂ) / (n : ℂ))‖ ≤
        C * Real.sqrt (∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ^ 2) *
          Real.sqrt (∑ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ^ 2) *
          (((a : ℝ) + (M : ℝ) * (N : ℝ)) ^ ((14 : ℝ) / 29)) *
          (((M : ℝ) + (N : ℝ)) ^ (((1 : ℝ) / 58) + ε))) :=
  DFIThree.three_of_one_two
    Conjectures.Goldbach.Dfi1997BilinearKloostermanFractionTheoremOne
    Conjectures.Goldbach.Dfi1997BilinearKloostermanFractionTheoremTwo
