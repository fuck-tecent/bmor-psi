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

/-
Smooth-weighted corollary: a weight F on the dyadic box with bounded first and mixed
second differences is removed by two-dimensional Abel summation.  For (m, n) in the box
  F m n = F(2M, 2N) - sum over j of [n <= j] D2 j - sum over i of [m <= i] D1 i
            + sum over i, j of [m <= i] [n <= j] D12 i j,
so the weighted form is a combination of unweighted forms with truncated coefficient
sequences, each bounded by the unweighted estimate, with total weight
1 + eta + eta + eta^2 <= 4 eta^2.
-/

namespace DFISmooth

theorem tele0 (g : ℕ → ℂ) (n b : ℕ) (hn : n ≤ b) :
    ∑ j ∈ Finset.Ico n b, (g (j + 1) - g j) = g b - g n := by
  induction b, hn using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [Finset.sum_Ico_succ_top hb, ih]
    ring

theorem tele (g : ℕ → ℂ) (L n b : ℕ) (hL : L < n) (hn : n ≤ b) :
    ∑ j ∈ Finset.Ico (L + 1) b, (if n ≤ j then g (j + 1) - g j else 0) = g b - g n := by
  rw [← Finset.sum_filter]
  have hf : (Finset.Ico (L + 1) b).filter (fun j => n ≤ j) = Finset.Ico n b := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  rw [hf, tele0 g n b hn]

theorem swap3 (Ix I : Finset ℕ) (J : ℕ → Finset ℕ) (f : ℕ → ℕ → ℕ → ℂ) :
    ∑ j ∈ Ix, ∑ m ∈ I, ∑ n ∈ J m, f j m n = ∑ m ∈ I, ∑ n ∈ J m, ∑ j ∈ Ix, f j m n := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_comm]

theorem smooth_core (M N : ℕ) (hM : 1 ≤ M) (hN : 1 ≤ N) (J : ℕ → Finset ℕ)
    (hJ : ∀ m, J m ⊆ Finset.Ioc N (2 * N)) (E : ℕ → ℕ → ℂ) (α β : ℕ → ℂ)
    (F : ℕ → ℕ → ℂ) (η B : ℝ) (hη : 1 ≤ η) (hB : 0 ≤ B)
    (hF0 : ∀ m ∈ Finset.Ioc M (2 * M), ∀ n ∈ Finset.Ioc N (2 * N), ‖F m n‖ ≤ 1)
    (hF1 : ∀ m ∈ Finset.Ioc M (2 * M), ∀ n ∈ Finset.Ioc N (2 * N),
      ‖F (m + 1) n - F m n‖ ≤ η / (M : ℝ))
    (hF2 : ∀ m ∈ Finset.Ioc M (2 * M), ∀ n ∈ Finset.Ioc N (2 * N),
      ‖F m (n + 1) - F m n‖ ≤ η / (N : ℝ))
    (hF12 : ∀ m ∈ Finset.Ioc M (2 * M), ∀ n ∈ Finset.Ioc N (2 * N),
      ‖F (m + 1) (n + 1) - F (m + 1) n - F m (n + 1) + F m n‖ ≤
        (η ^ 2) / ((M : ℝ) * (N : ℝ)))
    (hbound : ∀ (α' β' : ℕ → ℂ), (∀ m, ‖α' m‖ ≤ ‖α m‖) → (∀ n, ‖β' n‖ ≤ ‖β n‖) →
      ‖∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ J m, α' m * β' n * E m n‖ ≤ B) :
    ‖∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ J m, α m * β n * F m n * E m n‖ ≤
      4 * η ^ 2 * B := by
  classical
  have hMR : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hη0 : 0 ≤ η := by linarith
  -- truncated coefficient sequences and the differences of F
  let a : ℕ → ℕ → ℂ := fun i m => if m ≤ i then α m else 0
  let b : ℕ → ℕ → ℂ := fun j n => if n ≤ j then β n else 0
  let S : (ℕ → ℂ) → (ℕ → ℂ) → ℂ := fun α' β' =>
    ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ J m, α' m * β' n * E m n
  let D2 : ℕ → ℂ := fun j => F (2 * M) (j + 1) - F (2 * M) j
  let D1 : ℕ → ℂ := fun i => F (i + 1) (2 * N) - F i (2 * N)
  let D12 : ℕ → ℕ → ℂ := fun i j => F (i + 1) (j + 1) - F (i + 1) j - F i (j + 1) + F i j
  have hdec : ∀ m ∈ Finset.Ioc M (2 * M), ∀ n ∈ Finset.Ioc N (2 * N),
      F m n = F (2 * M) (2 * N) -
        ∑ j ∈ Finset.Ico (N + 1) (2 * N), (if n ≤ j then D2 j else 0) -
        ∑ i ∈ Finset.Ico (M + 1) (2 * M), (if m ≤ i then D1 i else 0) +
        ∑ i ∈ Finset.Ico (M + 1) (2 * M),
          (if m ≤ i then ∑ j ∈ Finset.Ico (N + 1) (2 * N), (if n ≤ j then D12 i j else 0)
            else 0) := by
    intro m hm n hn
    rw [Finset.mem_Ioc] at hm hn
    have t2 : ∑ j ∈ Finset.Ico (N + 1) (2 * N), (if n ≤ j then D2 j else 0) =
        F (2 * M) (2 * N) - F (2 * M) n :=
      tele (fun j => F (2 * M) j) N n (2 * N) hn.1 hn.2
    have t1 : ∑ i ∈ Finset.Ico (M + 1) (2 * M), (if m ≤ i then D1 i else 0) =
        F (2 * M) (2 * N) - F m (2 * N) :=
      tele (fun i => F i (2 * N)) M m (2 * M) hm.1 hm.2
    have t12 : ∀ i, ∑ j ∈ Finset.Ico (N + 1) (2 * N), (if n ≤ j then D12 i j else 0) =
        (F (i + 1) (2 * N) - F i (2 * N)) - (F (i + 1) n - F i n) := by
      intro i
      have h := tele (fun j => F (i + 1) j - F i j) N n (2 * N) hn.1 hn.2
      rw [← h]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hnj : n ≤ j
      · rw [if_pos hnj, if_pos hnj]
        simp only [D12]
        ring
      · rw [if_neg hnj, if_neg hnj]
    have t3 : ∑ i ∈ Finset.Ico (M + 1) (2 * M),
        (if m ≤ i then ∑ j ∈ Finset.Ico (N + 1) (2 * N), (if n ≤ j then D12 i j else 0)
          else 0) =
        (F (2 * M) (2 * N) - F (2 * M) n) - (F m (2 * N) - F m n) := by
      have h := tele (fun i => F i (2 * N) - F i n) M m (2 * M) hm.1 hm.2
      rw [← h]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hmi : m ≤ i
      · rw [if_pos hmi, if_pos hmi, t12 i]
        ring
      · rw [if_neg hmi, if_neg hmi]
    rw [t2, t1, t3]
    ring
  have e0 : F (2 * M) (2 * N) * S α β =
      ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ J m, F (2 * M) (2 * N) * (α m * β n * E m n) := by
    simp only [S, Finset.mul_sum]
  have e2 : ∑ j ∈ Finset.Ico (N + 1) (2 * N), D2 j * S α (b j) =
      ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ J m, ∑ j ∈ Finset.Ico (N + 1) (2 * N),
        D2 j * (α m * b j n * E m n) := by
    simp only [S, Finset.mul_sum]
    exact swap3 _ _ J (fun j m n => D2 j * (α m * b j n * E m n))
  have e1 : ∑ i ∈ Finset.Ico (M + 1) (2 * M), D1 i * S (a i) β =
      ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ J m, ∑ i ∈ Finset.Ico (M + 1) (2 * M),
        D1 i * (a i m * β n * E m n) := by
    simp only [S, Finset.mul_sum]
    exact swap3 _ _ J (fun i m n => D1 i * (a i m * β n * E m n))
  have e12 : ∑ i ∈ Finset.Ico (M + 1) (2 * M), ∑ j ∈ Finset.Ico (N + 1) (2 * N),
        D12 i j * S (a i) (b j) =
      ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ J m, ∑ i ∈ Finset.Ico (M + 1) (2 * M),
        ∑ j ∈ Finset.Ico (N + 1) (2 * N), D12 i j * (a i m * b j n * E m n) := by
    simp only [S, Finset.mul_sum]
    rw [← swap3 _ _ J (fun i m n => ∑ j ∈ Finset.Ico (N + 1) (2 * N),
      D12 i j * (a i m * b j n * E m n))]
    apply Finset.sum_congr rfl
    intro i _
    exact swap3 _ _ J (fun j m n => D12 i j * (a i m * b j n * E m n))
  have hmain : ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ J m, α m * β n * F m n * E m n =
      F (2 * M) (2 * N) * S α β -
        ∑ j ∈ Finset.Ico (N + 1) (2 * N), D2 j * S α (b j) -
        ∑ i ∈ Finset.Ico (M + 1) (2 * M), D1 i * S (a i) β +
        ∑ i ∈ Finset.Ico (M + 1) (2 * M), ∑ j ∈ Finset.Ico (N + 1) (2 * N),
          D12 i j * S (a i) (b j) := by
    rw [e0, e2, e1, e12]
    calc ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ J m, α m * β n * F m n * E m n
        = ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ J m,
            (F (2 * M) (2 * N) * (α m * β n * E m n) -
              ∑ j ∈ Finset.Ico (N + 1) (2 * N), D2 j * (α m * b j n * E m n) -
              ∑ i ∈ Finset.Ico (M + 1) (2 * M), D1 i * (a i m * β n * E m n) +
              ∑ i ∈ Finset.Ico (M + 1) (2 * M), ∑ j ∈ Finset.Ico (N + 1) (2 * N),
                D12 i j * (a i m * b j n * E m n)) := by
          apply Finset.sum_congr rfl
          intro m hm
          apply Finset.sum_congr rfl
          intro n hn
          have p2 : ∑ j ∈ Finset.Ico (N + 1) (2 * N), D2 j * (α m * b j n * E m n) =
              (α m * β n * E m n) *
                ∑ j ∈ Finset.Ico (N + 1) (2 * N), (if n ≤ j then D2 j else 0) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            by_cases hnj : n ≤ j
            · simp only [b, if_pos hnj]
              ring
            · simp only [b, if_neg hnj]
              ring
          have p1 : ∑ i ∈ Finset.Ico (M + 1) (2 * M), D1 i * (a i m * β n * E m n) =
              (α m * β n * E m n) *
                ∑ i ∈ Finset.Ico (M + 1) (2 * M), (if m ≤ i then D1 i else 0) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            by_cases hmi : m ≤ i
            · simp only [a, if_pos hmi]
              ring
            · simp only [a, if_neg hmi]
              ring
          have p12 : ∑ i ∈ Finset.Ico (M + 1) (2 * M), ∑ j ∈ Finset.Ico (N + 1) (2 * N),
                D12 i j * (a i m * b j n * E m n) =
              (α m * β n * E m n) *
                ∑ i ∈ Finset.Ico (M + 1) (2 * M),
                  (if m ≤ i then
                    ∑ j ∈ Finset.Ico (N + 1) (2 * N), (if n ≤ j then D12 i j else 0)
                  else 0) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            by_cases hmi : m ≤ i
            · rw [if_pos hmi, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              by_cases hnj : n ≤ j
              · simp only [a, b, if_pos hmi, if_pos hnj]
                ring
              · simp only [a, b, if_pos hmi, if_neg hnj]
                ring
            · rw [if_neg hmi, mul_zero]
              apply Finset.sum_eq_zero
              intro j _
              simp only [a, if_neg hmi]
              ring
          rw [p2, p1, p12]
          have hd := hdec m hm n (hJ m hn)
          calc α m * β n * F m n * E m n = (α m * β n * E m n) * F m n := by ring
            _ = _ := by
                rw [hd]
                ring
      _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hmain]
  have ha_le : ∀ i m, ‖a i m‖ ≤ ‖α m‖ := by
    intro i m
    by_cases hmi : m ≤ i
    · simp only [a, if_pos hmi]
      exact le_rfl
    · simp only [a, if_neg hmi, norm_zero]
      exact norm_nonneg _
  have hb_le : ∀ j n, ‖b j n‖ ≤ ‖β n‖ := by
    intro j n
    by_cases hnj : n ≤ j
    · simp only [b, if_pos hnj]
      exact le_rfl
    · simp only [b, if_neg hnj, norm_zero]
      exact norm_nonneg _
  have hmem2M : 2 * M ∈ Finset.Ioc M (2 * M) := Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩
  have hmem2N : 2 * N ∈ Finset.Ioc N (2 * N) := Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩
  have hmemI : ∀ i ∈ Finset.Ico (M + 1) (2 * M), i ∈ Finset.Ioc M (2 * M) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    rw [Finset.mem_Ioc]
    omega
  have hmemJ : ∀ j ∈ Finset.Ico (N + 1) (2 * N), j ∈ Finset.Ioc N (2 * N) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    rw [Finset.mem_Ioc]
    omega
  have hS0 : ‖S α β‖ ≤ B := hbound α β (fun _ => le_rfl) (fun _ => le_rfl)
  have hF0' : ‖F (2 * M) (2 * N)‖ ≤ 1 := hF0 _ hmem2M _ hmem2N
  have cJ : ((Finset.Ico (N + 1) (2 * N)).card : ℝ) ≤ (N : ℝ) := by
    rw [Nat.card_Ico]
    exact_mod_cast (by omega : 2 * N - (N + 1) ≤ N)
  have cI : ((Finset.Ico (M + 1) (2 * M)).card : ℝ) ≤ (M : ℝ) := by
    rw [Nat.card_Ico]
    exact_mod_cast (by omega : 2 * M - (M + 1) ≤ M)
  have b0 : ‖F (2 * M) (2 * N) * S α β‖ ≤ B := by
    rw [norm_mul]
    calc ‖F (2 * M) (2 * N)‖ * ‖S α β‖ ≤ 1 * B :=
          mul_le_mul hF0' hS0 (norm_nonneg _) zero_le_one
      _ = B := one_mul B
  have b2 : ‖∑ j ∈ Finset.Ico (N + 1) (2 * N), D2 j * S α (b j)‖ ≤ η * B := by
    calc ‖∑ j ∈ Finset.Ico (N + 1) (2 * N), D2 j * S α (b j)‖
        ≤ ∑ j ∈ Finset.Ico (N + 1) (2 * N), ‖D2 j * S α (b j)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.Ico (N + 1) (2 * N), (η / (N : ℝ)) * B := by
          apply Finset.sum_le_sum
          intro j hj
          rw [norm_mul]
          exact mul_le_mul (hF2 _ hmem2M j (hmemJ j hj))
            (hbound α (b j) (fun _ => le_rfl) (hb_le j)) (norm_nonneg _) (by positivity)
      _ = ((Finset.Ico (N + 1) (2 * N)).card : ℝ) * ((η / (N : ℝ)) * B) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * ((η / (N : ℝ)) * B) := mul_le_mul_of_nonneg_right cJ (by positivity)
      _ = η * B := by
          field_simp
  have b1 : ‖∑ i ∈ Finset.Ico (M + 1) (2 * M), D1 i * S (a i) β‖ ≤ η * B := by
    calc ‖∑ i ∈ Finset.Ico (M + 1) (2 * M), D1 i * S (a i) β‖
        ≤ ∑ i ∈ Finset.Ico (M + 1) (2 * M), ‖D1 i * S (a i) β‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.Ico (M + 1) (2 * M), (η / (M : ℝ)) * B := by
          apply Finset.sum_le_sum
          intro i hi
          rw [norm_mul]
          exact mul_le_mul (hF1 i (hmemI i hi) _ hmem2N)
            (hbound (a i) β (ha_le i) (fun _ => le_rfl)) (norm_nonneg _) (by positivity)
      _ = ((Finset.Ico (M + 1) (2 * M)).card : ℝ) * ((η / (M : ℝ)) * B) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * ((η / (M : ℝ)) * B) := mul_le_mul_of_nonneg_right cI (by positivity)
      _ = η * B := by
          field_simp
  have b12 : ‖∑ i ∈ Finset.Ico (M + 1) (2 * M), ∑ j ∈ Finset.Ico (N + 1) (2 * N),
      D12 i j * S (a i) (b j)‖ ≤ η ^ 2 * B := by
    have hinner : ∀ i ∈ Finset.Ico (M + 1) (2 * M),
        ‖∑ j ∈ Finset.Ico (N + 1) (2 * N), D12 i j * S (a i) (b j)‖ ≤
          (N : ℝ) * ((η ^ 2 / ((M : ℝ) * (N : ℝ))) * B) := by
      intro i hi
      calc ‖∑ j ∈ Finset.Ico (N + 1) (2 * N), D12 i j * S (a i) (b j)‖
          ≤ ∑ j ∈ Finset.Ico (N + 1) (2 * N), ‖D12 i j * S (a i) (b j)‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.Ico (N + 1) (2 * N), (η ^ 2 / ((M : ℝ) * (N : ℝ))) * B := by
            apply Finset.sum_le_sum
            intro j hj
            rw [norm_mul]
            exact mul_le_mul (hF12 i (hmemI i hi) j (hmemJ j hj))
              (hbound (a i) (b j) (ha_le i) (hb_le j)) (norm_nonneg _) (by positivity)
        _ = ((Finset.Ico (N + 1) (2 * N)).card : ℝ) *
              ((η ^ 2 / ((M : ℝ) * (N : ℝ))) * B) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) * ((η ^ 2 / ((M : ℝ) * (N : ℝ))) * B) :=
            mul_le_mul_of_nonneg_right cJ (by positivity)
    calc ‖∑ i ∈ Finset.Ico (M + 1) (2 * M), ∑ j ∈ Finset.Ico (N + 1) (2 * N),
          D12 i j * S (a i) (b j)‖
        ≤ ∑ i ∈ Finset.Ico (M + 1) (2 * M),
            ‖∑ j ∈ Finset.Ico (N + 1) (2 * N), D12 i j * S (a i) (b j)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.Ico (M + 1) (2 * M),
            (N : ℝ) * ((η ^ 2 / ((M : ℝ) * (N : ℝ))) * B) := Finset.sum_le_sum hinner
      _ = ((Finset.Ico (M + 1) (2 * M)).card : ℝ) *
            ((N : ℝ) * ((η ^ 2 / ((M : ℝ) * (N : ℝ))) * B)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * ((N : ℝ) * ((η ^ 2 / ((M : ℝ) * (N : ℝ))) * B)) :=
          mul_le_mul_of_nonneg_right cI (by positivity)
      _ = η ^ 2 * B := by
          field_simp
  have hη2 : η ≤ η ^ 2 := by nlinarith
  have hηB : η * B ≤ η ^ 2 * B := mul_le_mul_of_nonneg_right hη2 hB
  have hB1 : B ≤ η ^ 2 * B := by
    have h1 : (1 : ℝ) ≤ η ^ 2 := by nlinarith
    calc B = 1 * B := (one_mul B).symm
      _ ≤ η ^ 2 * B := mul_le_mul_of_nonneg_right h1 hB
  calc ‖F (2 * M) (2 * N) * S α β -
        ∑ j ∈ Finset.Ico (N + 1) (2 * N), D2 j * S α (b j) -
        ∑ i ∈ Finset.Ico (M + 1) (2 * M), D1 i * S (a i) β +
        ∑ i ∈ Finset.Ico (M + 1) (2 * M), ∑ j ∈ Finset.Ico (N + 1) (2 * N),
          D12 i j * S (a i) (b j)‖
      ≤ ‖F (2 * M) (2 * N) * S α β‖ +
        ‖∑ j ∈ Finset.Ico (N + 1) (2 * N), D2 j * S α (b j)‖ +
        ‖∑ i ∈ Finset.Ico (M + 1) (2 * M), D1 i * S (a i) β‖ +
        ‖∑ i ∈ Finset.Ico (M + 1) (2 * M), ∑ j ∈ Finset.Ico (N + 1) (2 * N),
          D12 i j * S (a i) (b j)‖ := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_sub_le _ _
    _ ≤ B + η * B + η * B + η ^ 2 * B := by linarith
    _ ≤ 4 * η ^ 2 * B := by linarith

theorem smooth_of_three
    (h3 : letI := Classical.propDecidable;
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
              (((M : ℝ) + (N : ℝ)) ^ (((1 : ℝ) / 58) + ε))) :
    (letI := Classical.propDecidable;
    ∀ (ε : ℝ), 0 < ε →
      ∃ (C : ℝ), 0 < C ∧
        ∀ (a M N : ℕ) (η : ℝ) (α β : ℕ → ℂ) (F : ℕ → ℕ → ℂ),
          1 ≤ a → 1 ≤ M → 1 ≤ N → 1 ≤ η →
          (∀ m ∈ Finset.Ioc M (2 * M), ∀ n ∈ Finset.Ioc N (2 * N), ‖F m n‖ ≤ 1) →
          (∀ m ∈ Finset.Ioc M (2 * M), ∀ n ∈ Finset.Ioc N (2 * N),
            ‖F (m + 1) n - F m n‖ ≤ η / (M : ℝ)) →
          (∀ m ∈ Finset.Ioc M (2 * M), ∀ n ∈ Finset.Ioc N (2 * N),
            ‖F m (n + 1) - F m n‖ ≤ η / (N : ℝ)) →
          (∀ m ∈ Finset.Ioc M (2 * M), ∀ n ∈ Finset.Ioc N (2 * N),
            ‖F (m + 1) (n + 1) - F (m + 1) n - F m (n + 1) + F m n‖ ≤
              (η ^ 2) / ((M : ℝ) * (N : ℝ))) →
          ‖∑ m ∈ Finset.Ioc M (2 * M),
              ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => Nat.Coprime m n),
                α m * β n * F m n *
                  Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                    (((a * (m : ZMod n)⁻¹.val : ℕ) : ℝ) : ℂ) / (n : ℂ))‖ ≤
            C * (η ^ 2) * Real.sqrt (∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ^ 2) *
              Real.sqrt (∑ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ^ 2) *
              (((a : ℝ) + (M : ℝ) * (N : ℝ)) ^ ((14 : ℝ) / 29)) *
              (((M : ℝ) + (N : ℝ)) ^ (((1 : ℝ) / 58) + ε))) := by
  intro ε hε
  obtain ⟨C, hC, H⟩ := h3 ε hε
  refine ⟨4 * C, by positivity, ?_⟩
  intro a M N η α β F ha hM hN hη hF0 hF1 hF2 hF12
  have hbound := fun (α' β' : ℕ → ℂ) (hα' : ∀ m, ‖α' m‖ ≤ ‖α m‖)
      (hβ' : ∀ n, ‖β' n‖ ≤ ‖β n‖) =>
    (H a M N α' β' ha hM hN).trans
      (show C * Real.sqrt (∑ m ∈ Finset.Ioc M (2 * M), ‖α' m‖ ^ 2) *
          Real.sqrt (∑ n ∈ Finset.Ioc N (2 * N), ‖β' n‖ ^ 2) *
          (((a : ℝ) + (M : ℝ) * (N : ℝ)) ^ ((14 : ℝ) / 29)) *
          (((M : ℝ) + (N : ℝ)) ^ (((1 : ℝ) / 58) + ε)) ≤
        C * Real.sqrt (∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ^ 2) *
          Real.sqrt (∑ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ^ 2) *
          (((a : ℝ) + (M : ℝ) * (N : ℝ)) ^ ((14 : ℝ) / 29)) *
          (((M : ℝ) + (N : ℝ)) ^ (((1 : ℝ) / 58) + ε)) from by
        have h1 : Real.sqrt (∑ m ∈ Finset.Ioc M (2 * M), ‖α' m‖ ^ 2) ≤
            Real.sqrt (∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum (fun m _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hα' m) 2))
        have h2 : Real.sqrt (∑ n ∈ Finset.Ioc N (2 * N), ‖β' n‖ ^ 2) ≤
            Real.sqrt (∑ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum (fun n _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hβ' n) 2))
        have hpos1 : 0 ≤ ((a : ℝ) + (M : ℝ) * (N : ℝ)) ^ ((14 : ℝ) / 29) := by positivity
        have hpos2 : 0 ≤ ((M : ℝ) + (N : ℝ)) ^ (((1 : ℝ) / 58) + ε) := by positivity
        apply mul_le_mul_of_nonneg_right _ hpos2
        apply mul_le_mul_of_nonneg_right _ hpos1
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hC.le) h2 (Real.sqrt_nonneg _)
          (mul_nonneg hC.le (Real.sqrt_nonneg _)))
  have hB : 0 ≤ C * Real.sqrt (∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ^ 2) *
      Real.sqrt (∑ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ^ 2) *
      (((a : ℝ) + (M : ℝ) * (N : ℝ)) ^ ((14 : ℝ) / 29)) *
      (((M : ℝ) + (N : ℝ)) ^ (((1 : ℝ) / 58) + ε)) := by positivity
  have hfin := smooth_core M N hM hN _ (fun m => by
      intro n hn
      simp only [Finset.mem_filter] at hn
      exact hn.1) _ α β F η _ hη hB
    hF0 hF1 hF2 hF12 hbound
  refine hfin.trans (le_of_eq ?_)
  ring

end DFISmooth

theorem Conjectures.Goldbach.Dfi1997SmoothWeightedKloostermanFractionBound : (letI := Classical.propDecidable;
∀ (ε : ℝ), 0 < ε →
  ∃ (C : ℝ), 0 < C ∧
    ∀ (a M N : ℕ) (η : ℝ) (α β : ℕ → ℂ) (F : ℕ → ℕ → ℂ),
      1 ≤ a → 1 ≤ M → 1 ≤ N → 1 ≤ η →
      (∀ m ∈ Finset.Ioc M (2 * M), ∀ n ∈ Finset.Ioc N (2 * N), ‖F m n‖ ≤ 1) →
      (∀ m ∈ Finset.Ioc M (2 * M), ∀ n ∈ Finset.Ioc N (2 * N),
        ‖F (m + 1) n - F m n‖ ≤ η / (M : ℝ)) →
      (∀ m ∈ Finset.Ioc M (2 * M), ∀ n ∈ Finset.Ioc N (2 * N),
        ‖F m (n + 1) - F m n‖ ≤ η / (N : ℝ)) →
      (∀ m ∈ Finset.Ioc M (2 * M), ∀ n ∈ Finset.Ioc N (2 * N),
        ‖F (m + 1) (n + 1) - F (m + 1) n - F m (n + 1) + F m n‖ ≤
          (η ^ 2) / ((M : ℝ) * (N : ℝ))) →
      ‖∑ m ∈ Finset.Ioc M (2 * M),
          ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => Nat.Coprime m n),
            α m * β n * F m n *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                (((a * (m : ZMod n)⁻¹.val : ℕ) : ℝ) : ℂ) / (n : ℂ))‖ ≤
        C * (η ^ 2) * Real.sqrt (∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ^ 2) *
          Real.sqrt (∑ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ^ 2) *
          (((a : ℝ) + (M : ℝ) * (N : ℝ)) ^ ((14 : ℝ) / 29)) *
          (((M : ℝ) + (N : ℝ)) ^ (((1 : ℝ) / 58) + ε))) :=
  DFISmooth.smooth_of_three
    (DFIThree.three_of_one_two
      Conjectures.Goldbach.Dfi1997BilinearKloostermanFractionTheoremOne
      Conjectures.Goldbach.Dfi1997BilinearKloostermanFractionTheoremTwo)
