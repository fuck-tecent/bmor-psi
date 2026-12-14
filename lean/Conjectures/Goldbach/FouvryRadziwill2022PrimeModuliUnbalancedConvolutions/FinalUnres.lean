import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Common
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.Defs
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.DivisorMoments

open Finset BigOperators

namespace FouvryRadziwill

abbrev DispersionBoundProp : Prop :=
  ∀ (k r : ℕ), 1 ≤ k → 2 ≤ r →
    ∃ (C : ℝ) (κ : ℕ), 0 < C ∧
    ∀ (M N x Q D B_err1 : ℝ) (H : ℕ) (a : ℤ) (α β : ℕ → ℂ),
      2 ≤ N → N ≤ M → M * N / 2 ≤ x → x ≤ 4 * M * N →
      N ≤ Q → Q ≤ M →
      1 ≤ D → D < N →
      1 ≤ H → 0 ≤ B_err1 →
      1 ≤ a.natAbs → (a.natAbs : ℝ) ≤ x / 12 →
      (∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖ ≤ ((m.divisors.card : ℝ) ^ k)) →
      (∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖β n‖ ≤ ((n.divisors.card : ℝ) ^ k)) →
      (∀ (c : ℕ → ℂ) (t : ℝ), (∀ p : ℕ, ‖c p‖ ≤ 1) → 1 / 2 ≤ t → t ≤ 5 / 2 →
        ‖wErr1Core M N Q D H a t c β‖ ≤ B_err1) →
      (deltaPrime α β M N Q a) ^ 2 ≤
        (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖ ^ 2) *
        (C * (M * N * (Real.log (2 * x)) ^ κ +
              M * N ^ 2 * (Real.log (2 * x)) ^ κ / Q +
              Q * N ^ 2 * (Real.log (2 * x)) ^ κ +
              M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D +
              N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ *
                ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1))) +
         2 * M * B_err1)

abbrev DispersionNoErr1Prop : Prop :=
  ∀ (k r : ℕ), 1 ≤ k → 2 ≤ r →
    ∃ (C : ℝ) (κ : ℕ), 0 < C ∧
    ∀ (M N x Q D : ℝ) (a : ℤ) (α β : ℕ → ℂ),
      2 ≤ N → N ≤ M → M * N / 2 ≤ x → x ≤ 4 * M * N →
      N ≤ Q → Q ≤ M →
      1 ≤ D → D < N →
      1 ≤ a.natAbs → (a.natAbs : ℝ) ≤ x / 12 →
      (∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖ ≤ ((m.divisors.card : ℝ) ^ k)) →
      (∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖β n‖ ≤ ((n.divisors.card : ℝ) ^ k)) →
      (deltaPrime α β M N Q a) ^ 2 ≤
        (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖ ^ 2) *
        (C * (M * N * (Real.log (2 * x)) ^ κ +
              M * N ^ 2 * (Real.log (2 * x)) ^ κ / Q +
              Q * N ^ 2 * (Real.log (2 * x)) ^ κ +
              M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D +
              N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ *
                ((4 * Q ^ 2 / M) ^ (r - 1))))

abbrev Branch1BoundProp : Prop :=
  ∀ (k : ℕ) (η : ℝ), 1 ≤ k → 0 < η →
    ∃ (C : ℝ) (E_D : ℕ), 0 < C ∧
    ∀ (M N x Q D : ℝ) (H : ℕ) (a : ℤ) (t : ℝ) (c β : ℕ → ℂ),
      2 ≤ N → N ≤ M → M * N / 2 ≤ x → x ≤ 4 * M * N →
      N ≤ Q → Q ≤ x →
      1 ≤ D → D < N →
      1 ≤ H → (H : ℝ) ≤ x ^ (2 : ℕ) →
      1 ≤ a.natAbs → (a.natAbs : ℝ) ≤ x / 12 →
      1 / 2 ≤ t → t ≤ 5 / 2 →
      (∀ p : ℕ, ‖c p‖ ≤ 1) →
      (∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖β n‖ ≤ ((n.divisors.card : ℝ) ^ k)) →
      ‖wErr1Core M N Q D H a t c β‖ ≤
        C * (D ^ E_D) * (x ^ η) * (1 + (H : ℝ) * M / Q ^ 2) ^ ((7 : ℝ) / 2) *
        (N ^ 2 / Q) * Real.sqrt (H : ℝ) *
        ((((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((7 : ℝ) / 20)) * ((N * Q) ^ ((1 : ℝ) / 4)) +
         (((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((3 : ℝ) / 8)) * (((H : ℝ) * N * Q) ^ ((1 : ℝ) / 8)))

abbrev Branch2BoundProp : Prop :=
  ∀ (k : ℕ) (η : ℝ), 1 ≤ k → 0 < η →
    ∃ (C : ℝ) (E_D : ℕ), 0 < C ∧
    ∀ (M N x Q D : ℝ) (H : ℕ) (a : ℤ) (t : ℝ) (c β : ℕ → ℂ),
      2 ≤ N → N ≤ M → M * N / 2 ≤ x → x ≤ 4 * M * N →
      2 * N < Q → Q ≤ x →
      1 ≤ D → D < N →
      1 ≤ H → 16 * (H : ℝ) * (2 * N) ^ 3 < Q →
      1 ≤ a.natAbs → (a.natAbs : ℝ) ≤ x / 12 →
      1 / 2 ≤ t → t ≤ 5 / 2 →
      (∀ p : ℕ, ‖c p‖ ≤ 1) →
      (∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖β n‖ ≤ ((n.divisors.card : ℝ) ^ k)) →
      ‖wErr1Core M N Q D H a t c β‖ ≤
        C * (D ^ E_D) * (x ^ η) * (1 + (H : ℝ) * M / Q ^ 2) ^ ((1 : ℝ) / 2) *
        (N * Real.sqrt (H : ℝ) + (H : ℝ) * N ^ ((5 : ℝ) / 2) / Q ^ ((1 : ℝ) / 4))

private lemma log_le_rpow_const {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → Real.log x ≤ C * x ^ δ := by
  refine ⟨1 / δ, by positivity, fun x hx => ?_⟩
  have hx_pos : 0 < x := by linarith only [hx]
  have h1 := Real.add_one_le_exp (δ * Real.log x)
  have h2 : Real.exp (δ * Real.log x) = x ^ δ := by
    rw [Real.rpow_def_of_pos hx_pos, mul_comm]
  rw [h2] at h1
  have h3 : δ * Real.log x ≤ x ^ δ := by linarith only [h1]
  calc Real.log x = (1 / δ) * (δ * Real.log x) := by field_simp [hδ.ne']
    _ ≤ (1 / δ) * x ^ δ := mul_le_mul_of_nonneg_left h3 (by positivity)

private lemma log_pow_le_rpow_const {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → (Real.log x) ^ B ≤ C * x ^ δ := by
  by_cases hB0 : B = 0
  · subst hB0
    refine ⟨1, one_pos, fun x hx => ?_⟩
    rw [Real.rpow_zero, one_mul]
    exact Real.one_le_rpow (by linarith only [hx]) hδ.le
  · have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    obtain ⟨C0, hC0, hlog⟩ := log_le_rpow_const (δ := δ / B) (div_pos hδ hB_pos)
    refine ⟨C0 ^ B, Real.rpow_pos_of_pos hC0 B, fun x hx => ?_⟩
    have hx_pos : 0 < x := by linarith only [hx]
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith only [hx])
    calc (Real.log x) ^ B
        ≤ (C0 * x ^ (δ / B)) ^ B := Real.rpow_le_rpow hlog_nn (hlog x hx) hB
      _ = C0 ^ B * (x ^ (δ / B)) ^ B := Real.mul_rpow hC0.le (Real.rpow_nonneg hx_pos.le _)
      _ = C0 ^ B * x ^ δ := by
          rw [← Real.rpow_mul hx_pos.le, div_mul_cancel₀ δ hB_pos.ne']

private lemma regime_basic_bounds {M N x Q ε : ℝ}
    (hreg : UnresRegime M N x Q ε) (hε0 : 0 < ε) (_hε1 : ε < (1 : ℝ) / 10)
    (hx12 : 12 ≤ x) :
    Real.exp ((Real.log x) ^ ε) ≤ N ∧
    Q ≤ x ^ ((17 : ℝ) / 33) ∧
    Q ≤ x ∧
    M ≤ x ∧
    N ≤ x ∧
    Real.sqrt x / 2 ≤ M ∧
    Q ≤ 4 * M * x ^ (-((2 : ℝ) / 5)) := by
  rcases hreg with ⟨hN2, hNM, hMNx, hxMN, hNQ, hbr⟩
  have hx_pos : 0 < x := by linarith only [hx12]
  have hx1 : 1 ≤ x := by linarith only [hx12]
  have hN_pos : 0 < N := by linarith only [hN2]
  have hM_pos : 0 < M := by linarith only [hN2, hNM]
  have hQ_pos : 0 < Q := by linarith only [hN2, hNQ]
  have hM_le_x : M ≤ x := by nlinarith only [hN2, hMNx, hM_pos]
  have hN_le_x : N ≤ x := hNM.trans hM_le_x
  have hsqrt_le_M : Real.sqrt x / 2 ≤ M := by
    have h4 : x ≤ 4 * M ^ 2 := by nlinarith only [hxMN, hNM, hM_pos]
    have hs : Real.sqrt x ≤ Real.sqrt (4 * M ^ 2) := Real.sqrt_le_sqrt h4
    have hr : Real.sqrt (4 * M ^ 2) = 2 * M := by
      rw [show (4 : ℝ) * M ^ 2 = (2 * M) ^ 2 by ring, Real.sqrt_sq (by linarith only [hM_pos])]
    linarith only [hs, hr]
  rcases hbr with ⟨hexp, hN_br1⟩ | ⟨hexp, hN_br2, hQ_br2⟩
  · have hQ11 : Q ^ ((11 : ℝ) / 12) ≤ x ^ ((17 : ℝ) / 36) := by
      have h1 : N * Q ^ ((11 : ℝ) / 12) ≤ x ^ (((17 : ℝ) / 36) - ε) := by
        have hqp := Real.rpow_pos_of_pos hQ_pos ((11 : ℝ) / 12)
        have hneg : Q ^ (-((11 : ℝ) / 12)) * Q ^ ((11 : ℝ) / 12) = 1 := by
          rw [← Real.rpow_add hQ_pos]; norm_num
        calc N * Q ^ ((11 : ℝ) / 12)
            ≤ (Q ^ (-((11 : ℝ) / 12)) * x ^ (((17 : ℝ) / 36) - ε)) * Q ^ ((11 : ℝ) / 12) :=
              mul_le_mul_of_nonneg_right hN_br1 hqp.le
          _ = (Q ^ (-((11 : ℝ) / 12)) * Q ^ ((11 : ℝ) / 12)) * x ^ (((17 : ℝ) / 36) - ε) := by ring
          _ = x ^ (((17 : ℝ) / 36) - ε) := by rw [hneg, one_mul]
      have h2 : x ^ (((17 : ℝ) / 36) - ε) ≤ x ^ ((17 : ℝ) / 36) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε0])
      have h3 : (1 : ℝ) * Q ^ ((11 : ℝ) / 12) ≤ N * Q ^ ((11 : ℝ) / 12) :=
        mul_le_mul_of_nonneg_right (by linarith only [hN2]) (Real.rpow_nonneg hQ_pos.le _)
      linarith only [h1, h2, h3]
    have hQ17 : Q ≤ x ^ ((17 : ℝ) / 33) := by
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hQ_pos.le _) hQ11 (by norm_num : (0 : ℝ) ≤ 12 / 11)
      rw [← Real.rpow_mul hQ_pos.le, ← Real.rpow_mul hx_pos.le] at hpow
      have e1 : ((11 : ℝ) / 12) * ((12 : ℝ) / 11) = 1 := by norm_num
      have e2 : ((17 : ℝ) / 36) * ((12 : ℝ) / 11) = 17 / 33 := by norm_num
      rw [e1, e2, Real.rpow_one] at hpow
      exact hpow
    have hQ_le_x : Q ≤ x := hQ17.trans (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (17 : ℝ) / 33 ≤ 1))
    have hNQ_le : N * Q ≤ x ^ ((17 : ℝ) / 33) := by
      have h1 : N * Q ^ ((11 : ℝ) / 12) ≤ x ^ ((17 : ℝ) / 36) := by
        have hqp := Real.rpow_pos_of_pos hQ_pos ((11 : ℝ) / 12)
        have hneg : Q ^ (-((11 : ℝ) / 12)) * Q ^ ((11 : ℝ) / 12) = 1 := by
          rw [← Real.rpow_add hQ_pos]; norm_num
        calc N * Q ^ ((11 : ℝ) / 12)
            ≤ (Q ^ (-((11 : ℝ) / 12)) * x ^ (((17 : ℝ) / 36) - ε)) * Q ^ ((11 : ℝ) / 12) :=
              mul_le_mul_of_nonneg_right hN_br1 hqp.le
          _ = x ^ (((17 : ℝ) / 36) - ε) := by
              rw [show (Q ^ (-((11 : ℝ) / 12)) * x ^ (((17 : ℝ) / 36) - ε)) * Q ^ ((11 : ℝ) / 12) =
                (Q ^ (-((11 : ℝ) / 12)) * Q ^ ((11 : ℝ) / 12)) * x ^ (((17 : ℝ) / 36) - ε) by ring,
                hneg, one_mul]
          _ ≤ x ^ ((17 : ℝ) / 36) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε0])
      have h2 : Q ^ ((1 : ℝ) / 12) ≤ x ^ ((17 : ℝ) / 396) := by
        calc Q ^ ((1 : ℝ) / 12) ≤ (x ^ ((17 : ℝ) / 33)) ^ ((1 : ℝ) / 12) :=
              Real.rpow_le_rpow hQ_pos.le hQ17 (by norm_num)
          _ = x ^ ((17 : ℝ) / 396) := by rw [← Real.rpow_mul hx_pos.le]; norm_num
      have hsplit : N * Q = (N * Q ^ ((11 : ℝ) / 12)) * Q ^ ((1 : ℝ) / 12) := by
        rw [mul_assoc, ← Real.rpow_add hQ_pos]; norm_num
      rw [hsplit]
      calc (N * Q ^ ((11 : ℝ) / 12)) * Q ^ ((1 : ℝ) / 12)
          ≤ x ^ ((17 : ℝ) / 36) * x ^ ((17 : ℝ) / 396) :=
            mul_le_mul h1 h2 (Real.rpow_nonneg hQ_pos.le _) (Real.rpow_nonneg hx_pos.le _)
        _ = x ^ ((17 : ℝ) / 33) := by rw [← Real.rpow_add hx_pos]; norm_num
    have hQM : Q ≤ 4 * M * x ^ (-((2 : ℝ) / 5)) := by
      have hx_eq : x ^ ((17 : ℝ) / 33) ≤ x * x ^ (-((2 : ℝ) / 5)) := by
        have hmul_x : x * x ^ (-((2 : ℝ) / 5)) = x ^ ((3 : ℝ) / 5) := by
          calc x * x ^ (-((2 : ℝ) / 5)) = x ^ (1 : ℝ) * x ^ (-((2 : ℝ) / 5)) := by rw [Real.rpow_one]
            _ = x ^ ((3 : ℝ) / 5) := by rw [← Real.rpow_add hx_pos]; norm_num
        rw [hmul_x]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      have h1 : N * Q ≤ (4 * M * N) * x ^ (-((2 : ℝ) / 5)) := by
        calc N * Q ≤ x ^ ((17 : ℝ) / 33) := hNQ_le
          _ ≤ x * x ^ (-((2 : ℝ) / 5)) := hx_eq
          _ ≤ (4 * M * N) * x ^ (-((2 : ℝ) / 5)) :=
              mul_le_mul_of_nonneg_right hxMN (Real.rpow_nonneg hx_pos.le _)
      have h2 : N * Q ≤ N * (4 * M * x ^ (-((2 : ℝ) / 5))) := by linarith only [h1]
      exact le_of_mul_le_mul_left h2 hN_pos
    exact ⟨hexp, hQ17, hQ_le_x, hM_le_x, hN_le_x, hsqrt_le_M, hQM⟩
  · have hQ17 : Q ≤ x ^ ((17 : ℝ) / 33) := hQ_br2.trans
      (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε0]))
    have hQ_le_x : Q ≤ x := hQ17.trans (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (17 : ℝ) / 33 ≤ 1))
    have hNQ_le : N * Q ≤ x ^ ((367 : ℝ) / 630) := by
      have hN1 : N ≤ x ^ ((7 : ℝ) / 90) := hN_br2.trans
        (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε0]))
      have hQ1 : Q ≤ x ^ ((53 : ℝ) / 105) := hQ_br2.trans
        (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε0]))
      calc N * Q ≤ x ^ ((7 : ℝ) / 90) * x ^ ((53 : ℝ) / 105) :=
            mul_le_mul hN1 hQ1 hQ_pos.le (Real.rpow_nonneg hx_pos.le _)
        _ = x ^ ((367 : ℝ) / 630) := by rw [← Real.rpow_add hx_pos]; norm_num
    have hQM : Q ≤ 4 * M * x ^ (-((2 : ℝ) / 5)) := by
      have hx_eq : x ^ ((367 : ℝ) / 630) ≤ x * x ^ (-((2 : ℝ) / 5)) := by
        have hmul_x : x * x ^ (-((2 : ℝ) / 5)) = x ^ ((3 : ℝ) / 5) := by
          calc x * x ^ (-((2 : ℝ) / 5)) = x ^ (1 : ℝ) * x ^ (-((2 : ℝ) / 5)) := by rw [Real.rpow_one]
            _ = x ^ ((3 : ℝ) / 5) := by rw [← Real.rpow_add hx_pos]; norm_num
        rw [hmul_x]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      have h1 : N * Q ≤ (4 * M * N) * x ^ (-((2 : ℝ) / 5)) := by
        calc N * Q ≤ x ^ ((367 : ℝ) / 630) := hNQ_le
          _ ≤ x * x ^ (-((2 : ℝ) / 5)) := hx_eq
          _ ≤ (4 * M * N) * x ^ (-((2 : ℝ) / 5)) :=
              mul_le_mul_of_nonneg_right hxMN (Real.rpow_nonneg hx_pos.le _)
      have h2 : N * Q ≤ N * (4 * M * x ^ (-((2 : ℝ) / 5))) := by linarith only [h1]
      exact le_of_mul_le_mul_left h2 hN_pos
    exact ⟨hexp, hQ17, hQ_le_x, hM_le_x, hN_le_x, hsqrt_le_M, hQM⟩

private lemma deltaPrime_small_x {k : ℕ} {M N Q X0 : ℝ} {a : ℤ} {α β : ℕ → ℂ}
    (hM_nn : 0 ≤ M) (hN_nn : 0 ≤ N)
    (hM_le : M ≤ X0) (hN_le : N ≤ X0) (hQ_le : Q ≤ X0) (hX0 : 12 ≤ X0)
    (hα : ∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖ ≤ ((m.divisors.card : ℝ) ^ k))
    (hβ : ∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖β n‖ ≤ ((n.divisors.card : ℝ) ^ k)) :
    deltaPrime α β M N Q a ≤ 2 * (2 * X0 + 1) ^ (2 * k + 3) := by
  have hX0_pos : 0 < X0 := by linarith only [hX0]
  have hcard_p : ((primeSet Q a).card : ℝ) ≤ 2 * X0 + 1 := by
    have hsub : primeSet Q a ⊆ Finset.Icc 0 ⌊2 * X0⌋₊ := fun p hp => by
      have hp1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le p, hp1.trans (Nat.floor_mono (by linarith only [hQ_le]))⟩
    have hc : (primeSet Q a).card ≤ ⌊2 * X0⌋₊ + 1 := by
      simpa using Finset.card_le_card hsub
    have hf : (⌊2 * X0⌋₊ : ℝ) ≤ 2 * X0 := Nat.floor_le (by positivity)
    exact (by exact_mod_cast hc : ((primeSet Q a).card : ℝ) ≤ (⌊2 * X0⌋₊ : ℝ) + 1).trans (by linarith only [hf])
  have hcard_m : ((Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊).card : ℝ) ≤ 2 * X0 + 1 := by
    have hsub : Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊ ⊆ Finset.Icc 0 ⌊2 * X0⌋₊ := fun m hm => by
      have hm1 := (Finset.mem_Ioc.mp hm).2
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le m, hm1.trans (Nat.floor_mono (by linarith only [hM_le]))⟩
    have hc : (Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊).card ≤ ⌊2 * X0⌋₊ + 1 := by
      simpa using Finset.card_le_card hsub
    have hf : (⌊2 * X0⌋₊ : ℝ) ≤ 2 * X0 := Nat.floor_le (by positivity)
    exact (by exact_mod_cast hc : ((Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊).card : ℝ) ≤ (⌊2 * X0⌋₊ : ℝ) + 1).trans (by linarith only [hf])
  have hcard_n : ((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).card : ℝ) ≤ 2 * X0 + 1 := by
    have hsub : Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ ⊆ Finset.Icc 0 ⌊2 * X0⌋₊ := fun n hn => by
      have hn1 := (Finset.mem_Ioc.mp hn).2
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le n, hn1.trans (Nat.floor_mono (by linarith only [hN_le]))⟩
    have hc : (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).card ≤ ⌊2 * X0⌋₊ + 1 := by
      simpa using Finset.card_le_card hsub
    have hf : (⌊2 * X0⌋₊ : ℝ) ≤ 2 * X0 := Nat.floor_le (by positivity)
    exact (by exact_mod_cast hc : ((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).card : ℝ) ≤ (⌊2 * X0⌋₊ : ℝ) + 1).trans (by linarith only [hf])
  have hα_le : ∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖ ≤ (2 * X0 + 1) ^ k := fun m hm => by
    have h1 := hα m hm
    have hdiv : (m.divisors.card : ℝ) ≤ 2 * X0 + 1 := by
      have hm_le : (m : ℝ) ≤ 2 * X0 := by
        have := (Finset.mem_Ioc.mp hm).2
        exact (by exact_mod_cast this : (m : ℝ) ≤ (⌊2 * M⌋₊ : ℝ)).trans
          ((Nat.floor_le (by linarith only [hM_nn])).trans (by linarith only [hM_le]))
      have hcard_d : m.divisors.card ≤ m := by
        rcases eq_or_ne m 0 with rfl | hm0
        · simp
        · exact (Finset.card_le_card (fun d hd => Finset.mem_Icc.mpr
            ⟨Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (Nat.pos_of_ne_zero hm0),
             Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.dvd_of_mem_divisors hd)⟩)).trans (by simp)
      exact (by exact_mod_cast hcard_d : (m.divisors.card : ℝ) ≤ (m : ℝ)).trans (by linarith only [hm_le])
    exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv k)
  have hβ_le : ∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖β n‖ ≤ (2 * X0 + 1) ^ k := fun n hn => by
    have h1 := hβ n hn
    have hdiv : (n.divisors.card : ℝ) ≤ 2 * X0 + 1 := by
      have hn_le : (n : ℝ) ≤ 2 * X0 := by
        have := (Finset.mem_Ioc.mp hn).2
        exact (by exact_mod_cast this : (n : ℝ) ≤ (⌊2 * N⌋₊ : ℝ)).trans
          ((Nat.floor_le (by linarith only [hN_nn])).trans (by linarith only [hN_le]))
      have hcard_d : n.divisors.card ≤ n := by
        rcases eq_or_ne n 0 with rfl | hn0
        · simp
        · exact (Finset.card_le_card (fun d hd => Finset.mem_Icc.mpr
            ⟨Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (Nat.pos_of_ne_zero hn0),
             Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_divisors hd)⟩)).trans (by simp)
      exact (by exact_mod_cast hcard_d : (n.divisors.card : ℝ) ≤ (n : ℝ)).trans (by linarith only [hn_le])
    exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv k)
  unfold deltaPrime
  have hp_bound : ∀ p ∈ primeSet Q a, ‖errUnres α β M N p a‖ ≤ 2 * (2 * X0 + 1) ^ (2 * k + 2) := fun p hp => by
    have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2.1
    have hφ_ge1 : (1 : ℝ) ≤ (Nat.totient p : ℝ) := by
      have : 1 ≤ Nat.totient p := by rw [Nat.totient_prime hp_pr]; have := hp_pr.two_le; omega
      exact_mod_cast this
    unfold errUnres
    have hsum_bound : ∀ (P : ℕ → ℕ → Prop) [∀ m, DecidablePred (P m)],
        ‖∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
          ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n => P m n), α m * β n‖ ≤
          (2 * X0 + 1) ^ (2 * k + 2) := by
      intro P _
      refine (norm_sum_le _ _).trans ?_
      have hm_each : ∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
          ‖∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n => P m n), α m * β n‖ ≤
            (2 * X0 + 1) ^ (2 * k + 1) := fun m hm => by
        refine (norm_sum_le _ _).trans ?_
        have hn_each : ∀ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n => P m n),
            ‖α m * β n‖ ≤ (2 * X0 + 1) ^ (2 * k) := fun n hn => by
          rw [norm_mul, show (2 * X0 + 1) ^ (2 * k) = (2 * X0 + 1) ^ k * (2 * X0 + 1) ^ k by ring]
          exact mul_le_mul (hα_le m hm) (hβ_le n (Finset.mem_filter.mp hn).1) (norm_nonneg _) (by positivity)
        refine (Finset.sum_le_sum hn_each).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hc : (((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n => P m n)).card : ℝ) ≤ 2 * X0 + 1 :=
          (by exact_mod_cast Finset.card_filter_le _ _ : _ ≤ ((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).card : ℝ)).trans hcard_n
        calc (((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n => P m n)).card : ℝ) * (2 * X0 + 1) ^ (2 * k)
            ≤ (2 * X0 + 1) * (2 * X0 + 1) ^ (2 * k) := mul_le_mul_of_nonneg_right hc (by positivity)
          _ = (2 * X0 + 1) ^ (2 * k + 1) := by ring
      refine (Finset.sum_le_sum hm_each).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      calc ((Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊).card : ℝ) * (2 * X0 + 1) ^ (2 * k + 1)
          ≤ (2 * X0 + 1) * (2 * X0 + 1) ^ (2 * k + 1) := mul_le_mul_of_nonneg_right hcard_m (by positivity)
        _ = (2 * X0 + 1) ^ (2 * k + 2) := by ring
    have h1 := hsum_bound (fun m n => (p : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))
    have h2 := hsum_bound (fun m n => Nat.Coprime (m * n) p)
    have hφ_inv : ‖(((1 / (Nat.totient p : ℝ)) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ hφ_ge1 (by positivity)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have h2' : ‖(((1 / (Nat.totient p : ℝ)) : ℝ) : ℂ)‖ *
        ‖∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
          ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n => Nat.Coprime (m * n) p), α m * β n‖ ≤
        (2 * X0 + 1) ^ (2 * k + 2) := by
      calc _ ≤ 1 * (2 * X0 + 1) ^ (2 * k + 2) := mul_le_mul hφ_inv h2 (norm_nonneg _) zero_le_one
        _ = (2 * X0 + 1) ^ (2 * k + 2) := one_mul _
    linarith only [h1, h2']
  refine (Finset.sum_le_sum hp_bound).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  calc ((primeSet Q a).card : ℝ) * (2 * (2 * X0 + 1) ^ (2 * k + 2))
      ≤ (2 * X0 + 1) * (2 * (2 * X0 + 1) ^ (2 * k + 2)) := mul_le_mul_of_nonneg_right hcard_p (by positivity)
    _ = 2 * (2 * X0 + 1) ^ (2 * k + 3) := by ring

private lemma subcase2a_alg {M N x Q ε δ₀ : ℝ} {H : ℕ}
    (hN2 : 2 ≤ N) (hNM : N ≤ M) (_hMNx : M * N / 2 ≤ x) (hxMN : x ≤ 4 * M * N)
    (hNQ : N ≤ Q) (hx12 : 12 ≤ x) (hε0 : 0 < ε) (hε1 : ε < (1 : ℝ) / 10)
    (hδ₀ : δ₀ = ε / 40)
    (hH_le : (H : ℝ) ≤ 8 * Q ^ 2 * x ^ δ₀ / M) (hH_pos : 1 ≤ H)
    (hN_br1 : N ≤ Q ^ (-((11 : ℝ) / 12)) * x ^ (((17 : ℝ) / 36) - ε / 2)) :
    2 * M * ((1 + (H : ℝ) * M / Q ^ 2) ^ ((7 : ℝ) / 2) *
      (N ^ 2 / Q) * Real.sqrt (H : ℝ) *
      ((((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((7 : ℝ) / 20)) * ((N * Q) ^ ((1 : ℝ) / 4)) +
       (((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((3 : ℝ) / 8)) * (((H : ℝ) * N * Q) ^ ((1 : ℝ) / 8)))) ≤
      300000 * (M * N ^ 2) * x ^ (-((1 : ℝ) / 10) * ε) := by
  have hx_pos : 0 < x := by linarith only [hx12]
  have hx1 : 1 ≤ x := by linarith only [hx12]
  have hN_pos : 0 < N := by linarith only [hN2]
  have hM_pos : 0 < M := by linarith only [hN2, hNM]
  have hQ_pos : 0 < Q := by linarith only [hN2, hNQ]
  have hH_rpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH_pos
  have hδ₀_pos : 0 < δ₀ := by rw [hδ₀]; positivity
  have hHM_Q2 : (H : ℝ) * M / Q ^ 2 ≤ 8 * x ^ δ₀ := by
    have h1 := mul_le_mul_of_nonneg_right hH_le hM_pos.le
    have h2 : 8 * Q ^ 2 * x ^ δ₀ / M * M = 8 * Q ^ 2 * x ^ δ₀ := div_mul_cancel₀ _ hM_pos.ne'
    rw [h2] at h1
    rw [div_le_iff₀ (sq_pos_of_pos hQ_pos)]
    linarith only [h1]
  have h1HM : 1 + (H : ℝ) * M / Q ^ 2 ≤ 9 * x ^ δ₀ := by
    have hxδ1 : 1 ≤ x ^ δ₀ := Real.one_le_rpow hx1 hδ₀_pos.le
    linarith only [hHM_Q2, hxδ1]
  have h1HM_pow : (1 + (H : ℝ) * M / Q ^ 2) ^ ((7 : ℝ) / 2) ≤ 2187 * x ^ ((7 : ℝ) / 2 * δ₀) := by
    calc (1 + (H : ℝ) * M / Q ^ 2) ^ ((7 : ℝ) / 2)
        ≤ (9 * x ^ δ₀) ^ ((7 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) h1HM (by norm_num)
      _ = (9 : ℝ) ^ ((7 : ℝ) / 2) * (x ^ δ₀) ^ ((7 : ℝ) / 2) :=
          Real.mul_rpow (by norm_num) (Real.rpow_nonneg hx_pos.le _)
      _ = 2187 * x ^ ((7 : ℝ) / 2 * δ₀) := by
          rw [← Real.rpow_mul hx_pos.le, mul_comm δ₀]
          congr 1
          have h9 : (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) := by norm_num
          rw [h9, ← Real.rpow_natCast (3 : ℝ) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
          norm_num
  have hQ17 : Q ≤ x ^ ((17 : ℝ) / 33) := by
    have hQ11 : Q ^ ((11 : ℝ) / 12) ≤ x ^ ((17 : ℝ) / 36) := by
      have hneg : Q ^ (-((11 : ℝ) / 12)) * Q ^ ((11 : ℝ) / 12) = 1 := by
        rw [← Real.rpow_add hQ_pos]; norm_num
      have h1 : N * Q ^ ((11 : ℝ) / 12) ≤ x ^ (((17 : ℝ) / 36) - ε / 2) := by
        calc N * Q ^ ((11 : ℝ) / 12)
            ≤ (Q ^ (-((11 : ℝ) / 12)) * x ^ (((17 : ℝ) / 36) - ε / 2)) * Q ^ ((11 : ℝ) / 12) :=
              mul_le_mul_of_nonneg_right hN_br1 (Real.rpow_nonneg hQ_pos.le _)
          _ = (Q ^ (-((11 : ℝ) / 12)) * Q ^ ((11 : ℝ) / 12)) * x ^ (((17 : ℝ) / 36) - ε / 2) := by ring
          _ = x ^ (((17 : ℝ) / 36) - ε / 2) := by rw [hneg, one_mul]
      have h2 : x ^ (((17 : ℝ) / 36) - ε / 2) ≤ x ^ ((17 : ℝ) / 36) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε0])
      have h3 : (1 : ℝ) * Q ^ ((11 : ℝ) / 12) ≤ N * Q ^ ((11 : ℝ) / 12) :=
        mul_le_mul_of_nonneg_right (by linarith only [hN2]) (Real.rpow_nonneg hQ_pos.le _)
      linarith only [h1, h2, h3]
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hQ_pos.le _) hQ11 (by norm_num : (0 : ℝ) ≤ 12 / 11)
    rw [← Real.rpow_mul hQ_pos.le, ← Real.rpow_mul hx_pos.le] at hpow
    have e1 : ((11 : ℝ) / 12) * ((12 : ℝ) / 11) = 1 := by norm_num
    have e2 : ((17 : ℝ) / 36) * ((12 : ℝ) / 11) = 17 / 33 := by norm_num
    rw [e1, e2, Real.rpow_one] at hpow
    exact hpow
  have hNQ_le : N * Q ≤ x ^ ((17 : ℝ) / 33) := by
    have hneg : Q ^ (-((11 : ℝ) / 12)) * Q ^ ((11 : ℝ) / 12) = 1 := by
      rw [← Real.rpow_add hQ_pos]; norm_num
    have h1 : N * Q ^ ((11 : ℝ) / 12) ≤ x ^ ((17 : ℝ) / 36) := by
      calc N * Q ^ ((11 : ℝ) / 12)
          ≤ (Q ^ (-((11 : ℝ) / 12)) * x ^ (((17 : ℝ) / 36) - ε / 2)) * Q ^ ((11 : ℝ) / 12) :=
            mul_le_mul_of_nonneg_right hN_br1 (Real.rpow_nonneg hQ_pos.le _)
        _ = (Q ^ (-((11 : ℝ) / 12)) * Q ^ ((11 : ℝ) / 12)) * x ^ (((17 : ℝ) / 36) - ε / 2) := by ring
        _ = x ^ (((17 : ℝ) / 36) - ε / 2) := by rw [hneg, one_mul]
        _ ≤ x ^ ((17 : ℝ) / 36) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε0])
    have h2 : Q ^ ((1 : ℝ) / 12) ≤ x ^ ((17 : ℝ) / 396) := by
      calc Q ^ ((1 : ℝ) / 12) ≤ (x ^ ((17 : ℝ) / 33)) ^ ((1 : ℝ) / 12) :=
            Real.rpow_le_rpow hQ_pos.le hQ17 (by norm_num)
        _ = x ^ ((17 : ℝ) / 396) := by rw [← Real.rpow_mul hx_pos.le]; norm_num
    have hsplit : N * Q = (N * Q ^ ((11 : ℝ) / 12)) * Q ^ ((1 : ℝ) / 12) := by
      rw [mul_assoc, ← Real.rpow_add hQ_pos]; norm_num
    rw [hsplit]
    calc (N * Q ^ ((11 : ℝ) / 12)) * Q ^ ((1 : ℝ) / 12)
        ≤ x ^ ((17 : ℝ) / 36) * x ^ ((17 : ℝ) / 396) :=
          mul_le_mul h1 h2 (Real.rpow_nonneg hQ_pos.le _) (Real.rpow_nonneg hx_pos.le _)
      _ = x ^ ((17 : ℝ) / 33) := by rw [← Real.rpow_add hx_pos]; norm_num
  -- Bound Term 1: M * (N^2 / Q) * sqrt H * (H N^2 Q^2)^(7/20) * (N Q)^(1/4)
  have hT1 : M * (N ^ 2 / Q) * Real.sqrt (H : ℝ) *
      (((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((7 : ℝ) / 20)) * ((N * Q) ^ ((1 : ℝ) / 4)) ≤
      32 * (M * N ^ 2) * x ^ ((17 : ℝ) / 20 * δ₀ - (9 : ℝ) / 10 * ε) := by
    have hsimp : M * (N ^ 2 / Q) * Real.sqrt (H : ℝ) *
        (((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((7 : ℝ) / 20)) * ((N * Q) ^ ((1 : ℝ) / 4)) =
        M * (H : ℝ) ^ ((17 : ℝ) / 20) * N ^ ((59 : ℝ) / 20) * Q ^ (-((1 : ℝ) / 20)) := by
      rw [Real.sqrt_eq_rpow,
        Real.mul_rpow (by positivity) (sq_nonneg Q),
        Real.mul_rpow hH_rpos.le (sq_nonneg N),
        Real.mul_rpow hN_pos.le hQ_pos.le,
        ← Real.rpow_natCast N 2, ← Real.rpow_mul hN_pos.le,
        ← Real.rpow_natCast Q 2, ← Real.rpow_mul hQ_pos.le]
      have hN_c : N ^ (2 : ℝ) * N ^ ((2 : ℕ) * ((7 : ℝ) / 20)) * N ^ ((1 : ℝ) / 4) =
          N ^ ((59 : ℝ) / 20) := by
        rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; push_cast; norm_num
      have hH_c : (H : ℝ) ^ ((1 : ℝ) / 2) * (H : ℝ) ^ ((7 : ℝ) / 20) = (H : ℝ) ^ ((17 : ℝ) / 20) := by
        rw [← Real.rpow_add hH_rpos]; norm_num
      have hQ_c : Q⁻¹ * Q ^ ((2 : ℕ) * ((7 : ℝ) / 20)) * Q ^ ((1 : ℝ) / 4) = Q ^ (-((1 : ℝ) / 20)) := by
        rw [← Real.rpow_neg_one Q, ← Real.rpow_add hQ_pos, ← Real.rpow_add hQ_pos]; push_cast; norm_num
      calc M * (N ^ ((2 : ℕ) : ℝ) / Q) * (H : ℝ) ^ (1 / 2 : ℝ) *
            ((H : ℝ) ^ (7 / 20 : ℝ) * N ^ ((2 : ℕ) * (7 / 20 : ℝ)) * Q ^ ((2 : ℕ) * (7 / 20 : ℝ))) *
            (N ^ (1 / 4 : ℝ) * Q ^ (1 / 4 : ℝ))
          = M * ((H : ℝ) ^ (1 / 2 : ℝ) * (H : ℝ) ^ (7 / 20 : ℝ)) *
            (N ^ (2 : ℝ) * N ^ ((2 : ℕ) * (7 / 20 : ℝ)) * N ^ (1 / 4 : ℝ)) *
            (Q⁻¹ * Q ^ ((2 : ℕ) * (7 / 20 : ℝ)) * Q ^ (1 / 4 : ℝ)) := by
              push_cast; rw [div_eq_mul_inv]; ring
        _ = _ := by rw [hH_c, hN_c, hQ_c]
    rw [hsimp]
    have hH17 : (H : ℝ) ^ ((17 : ℝ) / 20) ≤ 8 * Q ^ ((17 : ℝ) / 10) * x ^ ((17 : ℝ) / 20 * δ₀) * M ^ (-((17 : ℝ) / 20)) := by
      calc (H : ℝ) ^ ((17 : ℝ) / 20)
          ≤ (8 * Q ^ 2 * x ^ δ₀ / M) ^ ((17 : ℝ) / 20) :=
            Real.rpow_le_rpow hH_rpos.le hH_le (by norm_num)
        _ = (8 : ℝ) ^ ((17 : ℝ) / 20) * (Q ^ 2) ^ ((17 : ℝ) / 20) *
              (x ^ δ₀) ^ ((17 : ℝ) / 20) * M ^ (-((17 : ℝ) / 20)) := by
            rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hM_pos.le),
              Real.mul_rpow (by positivity) (Real.rpow_nonneg hx_pos.le _),
              Real.mul_rpow (by norm_num) (sq_nonneg Q),
              Real.inv_rpow hM_pos.le, ← Real.rpow_neg hM_pos.le]
        _ ≤ 8 * Q ^ ((17 : ℝ) / 10) * x ^ ((17 : ℝ) / 20 * δ₀) * M ^ (-((17 : ℝ) / 20)) := by
            have h8 : (8 : ℝ) ^ ((17 : ℝ) / 20) ≤ 8 := by
              simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8) (by norm_num : (17 : ℝ) / 20 ≤ 1)
            have hQ2 : (Q ^ 2) ^ ((17 : ℝ) / 20) = Q ^ ((17 : ℝ) / 10) := by
              rw [← Real.rpow_natCast Q 2, ← Real.rpow_mul hQ_pos.le]; push_cast; norm_num
            have hx2 : (x ^ δ₀) ^ ((17 : ℝ) / 20) = x ^ ((17 : ℝ) / 20 * δ₀) := by
              rw [← Real.rpow_mul hx_pos.le, mul_comm]
            rw [hQ2, hx2]
            gcongr
    have hMN_lb : (x / 4) ^ ((17 : ℝ) / 20) ≤ (M * N) ^ ((17 : ℝ) / 20) :=
      Real.rpow_le_rpow (by positivity) (by linarith only [hxMN]) (by norm_num)
    have hMN_inv : (M * N) ^ (-((17 : ℝ) / 20)) ≤ 4 * x ^ (-((17 : ℝ) / 20)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hx_pos.le]
      have h4p : (4 : ℝ) ^ ((17 : ℝ) / 20) ≤ 4 := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) (by norm_num : (17 : ℝ) / 20 ≤ 1)
      have hdiv : (x / 4) ^ ((17 : ℝ) / 20) = x ^ ((17 : ℝ) / 20) / (4 : ℝ) ^ ((17 : ℝ) / 20) :=
        Real.div_rpow hx_pos.le (by norm_num) _
      rw [hdiv] at hMN_lb
      have h1 : ((M * N) ^ ((17 : ℝ) / 20))⁻¹ ≤ (4 : ℝ) ^ ((17 : ℝ) / 20) * (x ^ ((17 : ℝ) / 20))⁻¹ := by
        rw [inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos (by positivity) _)]
        have := mul_le_mul_of_nonneg_left hMN_lb (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) ((17 : ℝ) / 20))
        have hcancel : (4 : ℝ) ^ ((17 : ℝ) / 20) * (x ^ ((17 : ℝ) / 20) / (4 : ℝ) ^ ((17 : ℝ) / 20)) = x ^ ((17 : ℝ) / 20) :=
          mul_div_cancel₀ _ (Real.rpow_pos_of_pos (by norm_num) _).ne'
        rw [hcancel] at this
        have hinv := mul_le_mul_of_nonneg_left this
          (inv_nonneg.mpr (Real.rpow_nonneg hx_pos.le ((17 : ℝ) / 20)))
        rw [inv_mul_cancel₀ (Real.rpow_pos_of_pos hx_pos ((17 : ℝ) / 20)).ne'] at hinv
        linarith only [hinv]
      exact h1.trans (mul_le_mul_of_nonneg_right h4p (inv_nonneg.mpr (Real.rpow_nonneg hx_pos.le _)))
    have hNQ_br1 : (N * Q ^ ((11 : ℝ) / 12)) ^ ((9 : ℝ) / 5) ≤ x ^ ((17 : ℝ) / 20 - (9 : ℝ) / 10 * ε) := by
      have hneg : Q ^ (-((11 : ℝ) / 12)) * Q ^ ((11 : ℝ) / 12) = 1 := by
        rw [← Real.rpow_add hQ_pos]; norm_num
      have h1 : N * Q ^ ((11 : ℝ) / 12) ≤ x ^ (((17 : ℝ) / 36) - ε / 2) := by
        calc N * Q ^ ((11 : ℝ) / 12)
            ≤ (Q ^ (-((11 : ℝ) / 12)) * x ^ (((17 : ℝ) / 36) - ε / 2)) * Q ^ ((11 : ℝ) / 12) :=
              mul_le_mul_of_nonneg_right hN_br1 (Real.rpow_nonneg hQ_pos.le _)
          _ = (Q ^ (-((11 : ℝ) / 12)) * Q ^ ((11 : ℝ) / 12)) * x ^ (((17 : ℝ) / 36) - ε / 2) := by ring
          _ = x ^ (((17 : ℝ) / 36) - ε / 2) := by rw [hneg, one_mul]
      calc (N * Q ^ ((11 : ℝ) / 12)) ^ ((9 : ℝ) / 5)
          ≤ (x ^ (((17 : ℝ) / 36) - ε / 2)) ^ ((9 : ℝ) / 5) :=
            Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ = x ^ ((17 : ℝ) / 20 - (9 : ℝ) / 10 * ε) := by
            rw [← Real.rpow_mul hx_pos.le]; congr 1; ring
    have hstep1 : M * (H : ℝ) ^ ((17 : ℝ) / 20) * N ^ ((59 : ℝ) / 20) * Q ^ (-((1 : ℝ) / 20)) ≤
        8 * (M * N ^ 2) * x ^ ((17 : ℝ) / 20 * δ₀) *
          (M * N) ^ (-((17 : ℝ) / 20)) * (N * Q ^ ((11 : ℝ) / 12)) ^ ((9 : ℝ) / 5) := by
      have hfac : M * (8 * Q ^ ((17 : ℝ) / 10) * x ^ ((17 : ℝ) / 20 * δ₀) * M ^ (-((17 : ℝ) / 20))) *
            N ^ ((59 : ℝ) / 20) * Q ^ (-((1 : ℝ) / 20)) =
          8 * (M * N ^ 2) * x ^ ((17 : ℝ) / 20 * δ₀) *
            (M * N) ^ (-((17 : ℝ) / 20)) * (N * Q ^ ((11 : ℝ) / 12)) ^ ((9 : ℝ) / 5) := by
        rw [Real.mul_rpow hM_pos.le hN_pos.le, Real.mul_rpow hN_pos.le (Real.rpow_nonneg hQ_pos.le _),
          ← Real.rpow_mul hQ_pos.le]
        have hN_id : N ^ (2 : ℕ) * N ^ (-((17 : ℝ) / 20)) * N ^ ((9 : ℝ) / 5) = N ^ ((59 : ℝ) / 20) := by
          rw [← Real.rpow_natCast N 2, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; push_cast; norm_num
        have hQ_id : Q ^ ((17 : ℝ) / 10) * Q ^ (-((1 : ℝ) / 20)) = Q ^ (((11 : ℝ) / 12) * ((9 : ℝ) / 5)) := by
          rw [← Real.rpow_add hQ_pos]; norm_num
        calc M * (8 * Q ^ ((17 : ℝ) / 10) * x ^ ((17 : ℝ) / 20 * δ₀) * M ^ (-((17 : ℝ) / 20))) *
              N ^ ((59 : ℝ) / 20) * Q ^ (-((1 : ℝ) / 20))
            = 8 * M * x ^ ((17 : ℝ) / 20 * δ₀) * M ^ (-((17 : ℝ) / 20)) *
              N ^ ((59 : ℝ) / 20) * (Q ^ ((17 : ℝ) / 10) * Q ^ (-((1 : ℝ) / 20))) := by ring
          _ = 8 * M * x ^ ((17 : ℝ) / 20 * δ₀) * M ^ (-((17 : ℝ) / 20)) *
              (N ^ (2 : ℕ) * N ^ (-((17 : ℝ) / 20)) * N ^ ((9 : ℝ) / 5)) *
              Q ^ (((11 : ℝ) / 12) * ((9 : ℝ) / 5)) := by rw [hN_id, hQ_id]
          _ = _ := by ring
      rw [← hfac]
      have hnn1 : 0 ≤ M := hM_pos.le
      have hnn2 : 0 ≤ N ^ ((59 : ℝ) / 20) * Q ^ (-((1 : ℝ) / 20)) := by positivity
      calc M * (H : ℝ) ^ ((17 : ℝ) / 20) * N ^ ((59 : ℝ) / 20) * Q ^ (-((1 : ℝ) / 20))
          = M * (H : ℝ) ^ ((17 : ℝ) / 20) * (N ^ ((59 : ℝ) / 20) * Q ^ (-((1 : ℝ) / 20))) := by ring
        _ ≤ M * (8 * Q ^ ((17 : ℝ) / 10) * x ^ ((17 : ℝ) / 20 * δ₀) * M ^ (-((17 : ℝ) / 20))) *
            (N ^ ((59 : ℝ) / 20) * Q ^ (-((1 : ℝ) / 20))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH17 hnn1) hnn2
        _ = _ := by ring
    refine hstep1.trans ?_
    have hprod : (M * N) ^ (-((17 : ℝ) / 20)) * (N * Q ^ ((11 : ℝ) / 12)) ^ ((9 : ℝ) / 5) ≤
        4 * x ^ (-((9 : ℝ) / 10) * ε) := by
      calc _ ≤ (4 * x ^ (-((17 : ℝ) / 20))) * x ^ ((17 : ℝ) / 20 - (9 : ℝ) / 10 * ε) :=
            mul_le_mul hMN_inv hNQ_br1 (by positivity) (by positivity)
        _ = 4 * (x ^ (-((17 : ℝ) / 20)) * x ^ ((17 : ℝ) / 20 - (9 : ℝ) / 10 * ε)) := by ring
        _ = 4 * x ^ (-((9 : ℝ) / 10) * ε) := by rw [← Real.rpow_add hx_pos]; congr 2; ring
    calc 8 * (M * N ^ 2) * x ^ ((17 : ℝ) / 20 * δ₀) *
          (M * N) ^ (-((17 : ℝ) / 20)) * (N * Q ^ ((11 : ℝ) / 12)) ^ ((9 : ℝ) / 5)
        = 8 * (M * N ^ 2) * x ^ ((17 : ℝ) / 20 * δ₀) *
          ((M * N) ^ (-((17 : ℝ) / 20)) * (N * Q ^ ((11 : ℝ) / 12)) ^ ((9 : ℝ) / 5)) := by ring
      _ ≤ 8 * (M * N ^ 2) * x ^ ((17 : ℝ) / 20 * δ₀) * (4 * x ^ (-((9 : ℝ) / 10) * ε)) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = 32 * (M * N ^ 2) * (x ^ ((17 : ℝ) / 20 * δ₀) * x ^ (-((9 : ℝ) / 10) * ε)) := by ring
      _ = 32 * (M * N ^ 2) * x ^ ((17 : ℝ) / 20 * δ₀ - (9 : ℝ) / 10 * ε) := by
          rw [← Real.rpow_add hx_pos]; congr 2; ring
  -- Bound Term 2: M * (N^2 / Q) * sqrt H * (H N^2 Q^2)^(3/8) * (H N Q)^(1/8)
  have hT2 : M * (N ^ 2 / Q) * Real.sqrt (H : ℝ) *
      (((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((3 : ℝ) / 8)) * (((H : ℝ) * N * Q) ^ ((1 : ℝ) / 8)) ≤
      32 * (M * N ^ 2) * x ^ (δ₀ - (3 : ℝ) / 88) := by
    have hsimp : M * (N ^ 2 / Q) * Real.sqrt (H : ℝ) *
        (((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((3 : ℝ) / 8)) * (((H : ℝ) * N * Q) ^ ((1 : ℝ) / 8)) =
        M * (H : ℝ) * N ^ ((23 : ℝ) / 8) * Q ^ (-((1 : ℝ) / 8)) := by
      rw [Real.sqrt_eq_rpow,
        Real.mul_rpow (by positivity) (sq_nonneg Q),
        Real.mul_rpow hH_rpos.le (sq_nonneg N),
        Real.mul_rpow (by positivity) hQ_pos.le,
        Real.mul_rpow hH_rpos.le hN_pos.le,
        ← Real.rpow_natCast N 2, ← Real.rpow_mul hN_pos.le,
        ← Real.rpow_natCast Q 2, ← Real.rpow_mul hQ_pos.le]
      have hH_c : (H : ℝ) ^ ((1 : ℝ) / 2) * (H : ℝ) ^ ((3 : ℝ) / 8) * (H : ℝ) ^ ((1 : ℝ) / 8) = (H : ℝ) := by
        rw [← Real.rpow_add hH_rpos, ← Real.rpow_add hH_rpos]; norm_num
      have hN_c : N ^ (2 : ℝ) * N ^ ((2 : ℕ) * ((3 : ℝ) / 8)) * N ^ ((1 : ℝ) / 8) = N ^ ((23 : ℝ) / 8) := by
        rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; push_cast; norm_num
      have hQ_c : Q⁻¹ * Q ^ ((2 : ℕ) * ((3 : ℝ) / 8)) * Q ^ ((1 : ℝ) / 8) = Q ^ (-((1 : ℝ) / 8)) := by
        rw [← Real.rpow_neg_one Q, ← Real.rpow_add hQ_pos, ← Real.rpow_add hQ_pos]; push_cast; norm_num
      calc M * (N ^ ((2 : ℕ) : ℝ) / Q) * (H : ℝ) ^ (1 / 2 : ℝ) *
            ((H : ℝ) ^ (3 / 8 : ℝ) * N ^ ((2 : ℕ) * (3 / 8 : ℝ)) * Q ^ ((2 : ℕ) * (3 / 8 : ℝ))) *
            ((H : ℝ) ^ (1 / 8 : ℝ) * N ^ (1 / 8 : ℝ) * Q ^ (1 / 8 : ℝ))
          = M * ((H : ℝ) ^ (1 / 2 : ℝ) * (H : ℝ) ^ (3 / 8 : ℝ) * (H : ℝ) ^ (1 / 8 : ℝ)) *
            (N ^ (2 : ℝ) * N ^ ((2 : ℕ) * (3 / 8 : ℝ)) * N ^ (1 / 8 : ℝ)) *
            (Q⁻¹ * Q ^ ((2 : ℕ) * (3 / 8 : ℝ)) * Q ^ (1 / 8 : ℝ)) := by
              push_cast; rw [div_eq_mul_inv]; ring
        _ = _ := by rw [hH_c, hN_c, hQ_c]
    rw [hsimp]
    have hMH : M * (H : ℝ) ≤ 8 * Q ^ 2 * x ^ δ₀ := by
      have h1 := mul_le_mul_of_nonneg_left hH_le hM_pos.le
      rw [mul_div_cancel₀ _ hM_pos.ne'] at h1
      exact h1
    have hstep : M * (H : ℝ) * N ^ ((23 : ℝ) / 8) * Q ^ (-((1 : ℝ) / 8)) ≤
        8 * (M * N ^ 2) * x ^ δ₀ * ((N * Q) ^ ((15 : ℝ) / 8) / (M * N)) := by
      have hfac : (8 * Q ^ 2 * x ^ δ₀) * N ^ ((23 : ℝ) / 8) * Q ^ (-((1 : ℝ) / 8)) =
          8 * (M * N ^ 2) * x ^ δ₀ * ((N * Q) ^ ((15 : ℝ) / 8) / (M * N)) := by
        rw [Real.mul_rpow hN_pos.le hQ_pos.le]
        have hQ_id : Q ^ (2 : ℕ) * Q ^ (-((1 : ℝ) / 8)) = Q ^ ((15 : ℝ) / 8) := by
          rw [← Real.rpow_natCast Q 2, ← Real.rpow_add hQ_pos]; push_cast; norm_num
        have hN_id : N ^ (2 : ℕ) * N ^ ((15 : ℝ) / 8) / N = N ^ ((23 : ℝ) / 8) := by
          rw [div_eq_mul_inv, ← Real.rpow_natCast N 2, ← Real.rpow_neg_one N,
            ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; push_cast; norm_num
        calc (8 * Q ^ 2 * x ^ δ₀) * N ^ ((23 : ℝ) / 8) * Q ^ (-((1 : ℝ) / 8))
            = 8 * x ^ δ₀ * (Q ^ (2 : ℕ) * Q ^ (-((1 : ℝ) / 8))) * N ^ ((23 : ℝ) / 8) := by ring
          _ = 8 * x ^ δ₀ * Q ^ ((15 : ℝ) / 8) * (N ^ (2 : ℕ) * N ^ ((15 : ℝ) / 8) / N) := by
              rw [hQ_id, hN_id]
          _ = 8 * (M * N ^ 2) * x ^ δ₀ * (N ^ ((15 : ℝ) / 8) * Q ^ ((15 : ℝ) / 8) / (M * N)) := by
              field_simp [hM_pos.ne', hN_pos.ne']
      rw [← hfac]
      have hnn : 0 ≤ N ^ ((23 : ℝ) / 8) * Q ^ (-((1 : ℝ) / 8)) := by positivity
      calc M * (H : ℝ) * N ^ ((23 : ℝ) / 8) * Q ^ (-((1 : ℝ) / 8))
          = (M * (H : ℝ)) * (N ^ ((23 : ℝ) / 8) * Q ^ (-((1 : ℝ) / 8))) := by ring
        _ ≤ (8 * Q ^ 2 * x ^ δ₀) * (N ^ ((23 : ℝ) / 8) * Q ^ (-((1 : ℝ) / 8))) :=
            mul_le_mul_of_nonneg_right hMH hnn
        _ = _ := by ring
    refine hstep.trans ?_
    have hNQ15 : (N * Q) ^ ((15 : ℝ) / 8) / (M * N) ≤ 4 * x ^ (-((3 : ℝ) / 88)) := by
      have h1 : (N * Q) ^ ((15 : ℝ) / 8) ≤ x ^ ((255 : ℝ) / 264) := by
        calc (N * Q) ^ ((15 : ℝ) / 8) ≤ (x ^ ((17 : ℝ) / 33)) ^ ((15 : ℝ) / 8) :=
              Real.rpow_le_rpow (by positivity) hNQ_le (by norm_num)
          _ = x ^ ((255 : ℝ) / 264) := by rw [← Real.rpow_mul hx_pos.le]; norm_num
      have h2 : x / 4 ≤ M * N := by linarith only [hxMN]
      calc (N * Q) ^ ((15 : ℝ) / 8) / (M * N)
          ≤ x ^ ((255 : ℝ) / 264) / (x / 4) :=
            div_le_div₀ (Real.rpow_nonneg hx_pos.le _) h1 (by positivity) h2
        _ = 4 * (x ^ ((255 : ℝ) / 264) / x ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 4 * x ^ (-((3 : ℝ) / 88)) := by rw [← Real.rpow_sub hx_pos]; norm_num
    calc 8 * (M * N ^ 2) * x ^ δ₀ * ((N * Q) ^ ((15 : ℝ) / 8) / (M * N))
        ≤ 8 * (M * N ^ 2) * x ^ δ₀ * (4 * x ^ (-((3 : ℝ) / 88))) :=
          mul_le_mul_of_nonneg_left hNQ15 (by positivity)
      _ = 32 * (M * N ^ 2) * (x ^ δ₀ * x ^ (-((3 : ℝ) / 88))) := by ring
      _ = 32 * (M * N ^ 2) * x ^ (δ₀ - (3 : ℝ) / 88) := by
          rw [← Real.rpow_add hx_pos, ← sub_eq_add_neg]
  -- Combine h1HM_pow with hT1 + hT2
  have hexp1 : ((7 : ℝ) / 2 * δ₀) + ((17 : ℝ) / 20 * δ₀ - (9 : ℝ) / 10 * ε) ≤ -((1 : ℝ) / 10) * ε := by
    rw [hδ₀]; linarith only [hε0]
  have hexp2 : ((7 : ℝ) / 2 * δ₀) + (δ₀ - (3 : ℝ) / 88) ≤ -((1 : ℝ) / 10) * ε := by
    rw [hδ₀]; linarith only [hε0, hε1]
  have hcomb : 2 * M * ((1 + (H : ℝ) * M / Q ^ 2) ^ ((7 : ℝ) / 2) *
      (N ^ 2 / Q) * Real.sqrt (H : ℝ) *
      ((((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((7 : ℝ) / 20)) * ((N * Q) ^ ((1 : ℝ) / 4)) +
       (((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((3 : ℝ) / 8)) * (((H : ℝ) * N * Q) ^ ((1 : ℝ) / 8)))) =
      2 * (1 + (H : ℝ) * M / Q ^ 2) ^ ((7 : ℝ) / 2) *
      (M * (N ^ 2 / Q) * Real.sqrt (H : ℝ) *
        (((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((7 : ℝ) / 20)) * ((N * Q) ^ ((1 : ℝ) / 4)) +
       M * (N ^ 2 / Q) * Real.sqrt (H : ℝ) *
        (((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((3 : ℝ) / 8)) * (((H : ℝ) * N * Q) ^ ((1 : ℝ) / 8))) := by ring
  rw [hcomb]
  have hsum_le :
      M * (N ^ 2 / Q) * Real.sqrt (H : ℝ) *
        (((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((7 : ℝ) / 20)) * ((N * Q) ^ ((1 : ℝ) / 4)) +
      M * (N ^ 2 / Q) * Real.sqrt (H : ℝ) *
        (((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((3 : ℝ) / 8)) * (((H : ℝ) * N * Q) ^ ((1 : ℝ) / 8)) ≤
      32 * (M * N ^ 2) * (x ^ ((17 : ℝ) / 20 * δ₀ - (9 : ℝ) / 10 * ε) + x ^ (δ₀ - (3 : ℝ) / 88)) := by
    linarith only [hT1, hT2]
  calc 2 * (1 + (H : ℝ) * M / Q ^ 2) ^ ((7 : ℝ) / 2) * _
      ≤ 2 * (2187 * x ^ ((7 : ℝ) / 2 * δ₀)) *
          (32 * (M * N ^ 2) * (x ^ ((17 : ℝ) / 20 * δ₀ - (9 : ℝ) / 10 * ε) + x ^ (δ₀ - (3 : ℝ) / 88))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1HM_pow (by norm_num)) hsum_le (by positivity) (by positivity)
    _ = 139968 * (M * N ^ 2) *
          (x ^ ((7 : ℝ) / 2 * δ₀) * x ^ ((17 : ℝ) / 20 * δ₀ - (9 : ℝ) / 10 * ε) +
           x ^ ((7 : ℝ) / 2 * δ₀) * x ^ (δ₀ - (3 : ℝ) / 88)) := by ring
    _ = 139968 * (M * N ^ 2) *
          (x ^ (((7 : ℝ) / 2 * δ₀) + ((17 : ℝ) / 20 * δ₀ - (9 : ℝ) / 10 * ε)) +
           x ^ (((7 : ℝ) / 2 * δ₀) + (δ₀ - (3 : ℝ) / 88))) := by
        rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
    _ ≤ 139968 * (M * N ^ 2) * (x ^ (-((1 : ℝ) / 10) * ε) + x ^ (-((1 : ℝ) / 10) * ε)) := by
        have ha := Real.rpow_le_rpow_of_exponent_le hx1 hexp1
        have hb := Real.rpow_le_rpow_of_exponent_le hx1 hexp2
        exact mul_le_mul_of_nonneg_left (by linarith only [ha, hb]) (by positivity)
    _ = 279936 * (M * N ^ 2) * x ^ (-((1 : ℝ) / 10) * ε) := by ring
    _ ≤ 300000 * (M * N ^ 2) * x ^ (-((1 : ℝ) / 10) * ε) := by
        have hnn : 0 ≤ (M * N ^ 2) * x ^ (-((1 : ℝ) / 10) * ε) := by positivity
        nlinarith only [hnn]

private lemma subcase2b_alg {M N x Q ε δ₀ : ℝ} {H : ℕ}
    (hN2 : 2 ≤ N) (hNM : N ≤ M) (hxMN : x ≤ 4 * M * N)
    (hNQ : N ≤ Q) (hx12 : 12 ≤ x) (hε0 : 0 < ε) (hδ₀ : δ₀ = ε / 40)
    (hH_le : (H : ℝ) ≤ 8 * Q ^ 2 * x ^ δ₀ / M) (hH_pos : 1 ≤ H)
    (hN_br2 : N ≤ x ^ (((7 : ℝ) / 90) - ε))
    (hQ_br2 : Q ≤ x ^ (((53 : ℝ) / 105) - ε))
    (hN_gt : Q ^ (-((11 : ℝ) / 12)) * x ^ (((17 : ℝ) / 36) - ε / 2) < N) :
    x ^ (((1 : ℝ) / 105) + (5 : ℝ) / 12 * ε) ≤ N ∧
    x ^ ((71 : ℝ) / 165) ≤ Q ∧
    2 * M * ((1 + (H : ℝ) * M / Q ^ 2) ^ ((1 : ℝ) / 2) *
      (N * Real.sqrt (H : ℝ) + (H : ℝ) * N ^ ((5 : ℝ) / 2) / Q ^ ((1 : ℝ) / 4))) ≤
      400 * (M * N ^ 2) * x ^ (-ε) := by
  have hx_pos : 0 < x := by linarith only [hx12]
  have hx1 : 1 ≤ x := by linarith only [hx12]
  have hN_pos : 0 < N := by linarith only [hN2]
  have hM_pos : 0 < M := by linarith only [hN2, hNM]
  have hQ_pos : 0 < Q := by linarith only [hN2, hNQ]
  have hH_rpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH_pos
  have hδ₀_pos : 0 < δ₀ := by rw [hδ₀]; positivity
  have hN_lb : x ^ (((1 : ℝ) / 105) + (5 : ℝ) / 12 * ε) ≤ N := by
    have hQneg : (x ^ (((53 : ℝ) / 105) - ε)) ^ (-((11 : ℝ) / 12)) ≤ Q ^ (-((11 : ℝ) / 12)) := by
      rw [Real.rpow_neg (Real.rpow_nonneg hx_pos.le _), Real.rpow_neg hQ_pos.le]
      have hpos_r : 0 < Q ^ ((11 : ℝ) / 12) := Real.rpow_pos_of_pos hQ_pos _
      have hle_r : Q ^ ((11 : ℝ) / 12) ≤ (x ^ (((53 : ℝ) / 105) - ε)) ^ ((11 : ℝ) / 12) :=
        Real.rpow_le_rpow hQ_pos.le hQ_br2 (by norm_num)
      exact inv_anti₀ hpos_r hle_r
    have h1 : x ^ (((1 : ℝ) / 105) + (5 : ℝ) / 12 * ε) =
        (x ^ (((53 : ℝ) / 105) - ε)) ^ (-((11 : ℝ) / 12)) * x ^ (((17 : ℝ) / 36) - ε / 2) := by
      rw [← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]; congr 1; ring
    rw [h1]
    exact (mul_le_mul_of_nonneg_right hQneg (Real.rpow_nonneg hx_pos.le _)).trans hN_gt.le
  have hQ_lb : x ^ ((71 : ℝ) / 165) ≤ Q := by
    have hQ11 : x ^ ((71 : ℝ) / 180) ≤ Q ^ ((11 : ℝ) / 12) := by
      have hneg : Q ^ (-((11 : ℝ) / 12)) * Q ^ ((11 : ℝ) / 12) = 1 := by
        rw [← Real.rpow_add hQ_pos]; norm_num
      have h1 : x ^ (((17 : ℝ) / 36) - ε / 2) ≤ N * Q ^ ((11 : ℝ) / 12) := by
        have := mul_le_mul_of_nonneg_right hN_gt.le (Real.rpow_nonneg hQ_pos.le ((11 : ℝ) / 12))
        rw [show (Q ^ (-((11 : ℝ) / 12)) * x ^ (((17 : ℝ) / 36) - ε / 2)) * Q ^ ((11 : ℝ) / 12) =
          (Q ^ (-((11 : ℝ) / 12)) * Q ^ ((11 : ℝ) / 12)) * x ^ (((17 : ℝ) / 36) - ε / 2) by ring,
          hneg, one_mul] at this
        exact this
      have h2 : N * Q ^ ((11 : ℝ) / 12) ≤ x ^ (((7 : ℝ) / 90) - ε) * Q ^ ((11 : ℝ) / 12) :=
        mul_le_mul_of_nonneg_right hN_br2 (Real.rpow_nonneg hQ_pos.le _)
      have h3 : x ^ (((17 : ℝ) / 36) - ε / 2) ≤ x ^ (((7 : ℝ) / 90) - ε) * Q ^ ((11 : ℝ) / 12) := h1.trans h2
      have h4 := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hx_pos.le (-(((7 : ℝ) / 90) - ε)))
      rw [← Real.rpow_add hx_pos, ← mul_assoc, ← Real.rpow_add hx_pos] at h4
      have he0 : -(((7 : ℝ) / 90) - ε) + (((7 : ℝ) / 90) - ε) = 0 := by ring
      rw [he0, Real.rpow_zero, one_mul] at h4
      have he1 : (71 : ℝ) / 180 ≤ -(((7 : ℝ) / 90) - ε) + (((17 : ℝ) / 36) - ε / 2) := by linarith only [hε0]
      exact (Real.rpow_le_rpow_of_exponent_le hx1 he1).trans h4
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hx_pos.le _) hQ11 (by norm_num : (0 : ℝ) ≤ 12 / 11)
    rw [← Real.rpow_mul hx_pos.le, ← Real.rpow_mul hQ_pos.le] at hpow
    have e1 : ((71 : ℝ) / 180) * ((12 : ℝ) / 11) = 71 / 165 := by norm_num
    have e2 : ((11 : ℝ) / 12) * ((12 : ℝ) / 11) = 1 := by norm_num
    rw [e1, e2, Real.rpow_one] at hpow
    exact hpow
  refine ⟨hN_lb, hQ_lb, ?_⟩
  have hHM_Q2 : (H : ℝ) * M / Q ^ 2 ≤ 8 * x ^ δ₀ := by
    have h1 := mul_le_mul_of_nonneg_right hH_le hM_pos.le
    rw [div_mul_cancel₀ _ hM_pos.ne'] at h1
    rw [div_le_iff₀ (sq_pos_of_pos hQ_pos)]
    linarith only [h1]
  have h1HM_sqrt : (1 + (H : ℝ) * M / Q ^ 2) ^ ((1 : ℝ) / 2) ≤ 3 * x ^ (δ₀ / 2) := by
    have hxδ1 : 1 ≤ x ^ δ₀ := Real.one_le_rpow hx1 hδ₀_pos.le
    have h9 : 1 + (H : ℝ) * M / Q ^ 2 ≤ 9 * x ^ δ₀ := by linarith only [hHM_Q2, hxδ1]
    calc (1 + (H : ℝ) * M / Q ^ 2) ^ ((1 : ℝ) / 2)
        ≤ (9 * x ^ δ₀) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) h9 (by norm_num)
      _ = (9 : ℝ) ^ ((1 : ℝ) / 2) * (x ^ δ₀) ^ ((1 : ℝ) / 2) :=
          Real.mul_rpow (by norm_num) (Real.rpow_nonneg hx_pos.le _)
      _ = 3 * x ^ (δ₀ / 2) := by
          rw [← Real.rpow_mul hx_pos.le, show δ₀ * ((1 : ℝ) / 2) = δ₀ / 2 by ring]
          congr 1
          rw [← Real.sqrt_eq_rpow, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  -- Term 1: M * N * sqrt H <= 6 * (M * N^2) * x^(δ₀/2 - 29/24 * ε)
  have hT1 : M * N * Real.sqrt (H : ℝ) ≤ 6 * (M * N ^ 2) * x ^ (δ₀ / 2 - (29 : ℝ) / 24 * ε) := by
    have hsqrtH : Real.sqrt (H : ℝ) ≤ 3 * Q * x ^ (δ₀ / 2) / Real.sqrt M := by
      calc Real.sqrt (H : ℝ)
          ≤ Real.sqrt (8 * Q ^ 2 * x ^ δ₀ / M) := Real.sqrt_le_sqrt hH_le
        _ ≤ Real.sqrt (9 * Q ^ 2 * x ^ δ₀ / M) := Real.sqrt_le_sqrt (by gcongr; norm_num)
        _ = 3 * Q * x ^ (δ₀ / 2) / Real.sqrt M := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
              Real.sqrt_mul (by norm_num),
              show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
              Real.sqrt_sq hQ_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le,
              show δ₀ * ((1 : ℝ) / 2) = δ₀ / 2 by ring]
    have hsqrtMN : Real.sqrt (N * x) / 2 ≤ N * Real.sqrt M := by
      have h4 : N * x ≤ (2 * N * Real.sqrt M) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hM_pos.le]
        nlinarith only [hxMN, hN_pos]
      have hs := Real.sqrt_le_sqrt h4
      rw [Real.sqrt_sq (by positivity)] at hs
      linarith only [hs]
    have hQ_div : Q / (N * Real.sqrt M) ≤ 2 * x ^ (-((29 : ℝ) / 24) * ε) := by
      have hNx_lb : x ^ (((106 : ℝ) / 105) + (5 : ℝ) / 12 * ε) ≤ N * x := by
        have h1 := mul_le_mul_of_nonneg_right hN_lb hx_pos.le
        have hmul_x : x ^ (((1 : ℝ) / 105) + (5 : ℝ) / 12 * ε) * x =
            x ^ (((106 : ℝ) / 105) + (5 : ℝ) / 12 * ε) := by
          calc x ^ (((1 : ℝ) / 105) + (5 : ℝ) / 12 * ε) * x
              = x ^ (((1 : ℝ) / 105) + (5 : ℝ) / 12 * ε) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = x ^ (((106 : ℝ) / 105) + (5 : ℝ) / 12 * ε) := by rw [← Real.rpow_add hx_pos]; congr 1; ring
        rw [hmul_x] at h1
        exact h1
      have hsqrtNx_lb : x ^ (((53 : ℝ) / 105) + (5 : ℝ) / 24 * ε) ≤ Real.sqrt (N * x) := by
        calc x ^ (((53 : ℝ) / 105) + (5 : ℝ) / 24 * ε)
            = (x ^ (((106 : ℝ) / 105) + (5 : ℝ) / 12 * ε)) ^ ((1 : ℝ) / 2) := by
              rw [← Real.rpow_mul hx_pos.le]; congr 1; ring
          _ ≤ (N * x) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hNx_lb (by norm_num)
          _ = Real.sqrt (N * x) := (Real.sqrt_eq_rpow _).symm
      calc Q / (N * Real.sqrt M)
          ≤ Q / (Real.sqrt (N * x) / 2) :=
            div_le_div_of_nonneg_left hQ_pos.le (by positivity) hsqrtMN
        _ = 2 * (Q / Real.sqrt (N * x)) := by ring
        _ ≤ 2 * (x ^ (((53 : ℝ) / 105) - ε) / x ^ (((53 : ℝ) / 105) + (5 : ℝ) / 24 * ε)) := by
            gcongr
        _ = 2 * x ^ (-((29 : ℝ) / 24) * ε) := by
            rw [← Real.rpow_sub hx_pos]; congr 2; ring
    have hstep : M * N * Real.sqrt (H : ℝ) ≤ 3 * (M * N ^ 2) * x ^ (δ₀ / 2) * (Q / (N * Real.sqrt M)) := by
      calc M * N * Real.sqrt (H : ℝ)
          ≤ M * N * (3 * Q * x ^ (δ₀ / 2) / Real.sqrt M) :=
            mul_le_mul_of_nonneg_left hsqrtH (by positivity)
        _ = 3 * (M * N ^ 2) * x ^ (δ₀ / 2) * (Q / (N * Real.sqrt M)) := by
            field_simp [hN_pos.ne', (Real.sqrt_pos.mpr hM_pos).ne']
    calc M * N * Real.sqrt (H : ℝ)
        ≤ 3 * (M * N ^ 2) * x ^ (δ₀ / 2) * (Q / (N * Real.sqrt M)) := hstep
      _ ≤ 3 * (M * N ^ 2) * x ^ (δ₀ / 2) * (2 * x ^ (-((29 : ℝ) / 24) * ε)) :=
          mul_le_mul_of_nonneg_left hQ_div (by positivity)
      _ = 6 * (M * N ^ 2) * (x ^ (δ₀ / 2) * x ^ (-((29 : ℝ) / 24) * ε)) := by ring
      _ = 6 * (M * N ^ 2) * x ^ (δ₀ / 2 - (29 : ℝ) / 24 * ε) := by
          rw [← Real.rpow_add hx_pos]; congr 2; ring
  -- Term 2: M * H * N^(5/2) / Q^(1/4) <= 32 * (M * N^2) * x^(δ₀ - 13/4 * ε)
  have hT2 : M * (H : ℝ) * N ^ ((5 : ℝ) / 2) / Q ^ ((1 : ℝ) / 4) ≤
      32 * (M * N ^ 2) * x ^ (δ₀ - (13 : ℝ) / 4 * ε) := by
    have hMH : M * (H : ℝ) ≤ 8 * Q ^ 2 * x ^ δ₀ := by
      have h1 := mul_le_mul_of_nonneg_left hH_le hM_pos.le
      rw [mul_div_cancel₀ _ hM_pos.ne'] at h1
      exact h1
    have hQN : Q ^ ((7 : ℝ) / 4) * N ^ ((3 : ℝ) / 2) / (M * N) ≤ 4 * x ^ (-((13 : ℝ) / 4) * ε) := by
      have hQ74 : Q ^ ((7 : ℝ) / 4) ≤ x ^ (((7 : ℝ) / 4) * (((53 : ℝ) / 105) - ε)) := by
        calc Q ^ ((7 : ℝ) / 4) ≤ (x ^ (((53 : ℝ) / 105) - ε)) ^ ((7 : ℝ) / 4) :=
              Real.rpow_le_rpow hQ_pos.le hQ_br2 (by norm_num)
          _ = x ^ (((7 : ℝ) / 4) * (((53 : ℝ) / 105) - ε)) := by rw [← Real.rpow_mul hx_pos.le, mul_comm]
      have hN32 : N ^ ((3 : ℝ) / 2) ≤ x ^ (((3 : ℝ) / 2) * (((7 : ℝ) / 90) - ε)) := by
        calc N ^ ((3 : ℝ) / 2) ≤ (x ^ (((7 : ℝ) / 90) - ε)) ^ ((3 : ℝ) / 2) :=
              Real.rpow_le_rpow hN_pos.le hN_br2 (by norm_num)
          _ = x ^ (((3 : ℝ) / 2) * (((7 : ℝ) / 90) - ε)) := by rw [← Real.rpow_mul hx_pos.le, mul_comm]
      have hprod : Q ^ ((7 : ℝ) / 4) * N ^ ((3 : ℝ) / 2) ≤ x ^ (1 - (13 : ℝ) / 4 * ε) := by
        calc Q ^ ((7 : ℝ) / 4) * N ^ ((3 : ℝ) / 2)
            ≤ x ^ (((7 : ℝ) / 4) * (((53 : ℝ) / 105) - ε)) * x ^ (((3 : ℝ) / 2) * (((7 : ℝ) / 90) - ε)) :=
              mul_le_mul hQ74 hN32 (Real.rpow_nonneg hN_pos.le _) (Real.rpow_nonneg hx_pos.le _)
          _ = x ^ (1 - (13 : ℝ) / 4 * ε) := by rw [← Real.rpow_add hx_pos]; congr 1; ring
      have h2 : x / 4 ≤ M * N := by linarith only [hxMN]
      calc Q ^ ((7 : ℝ) / 4) * N ^ ((3 : ℝ) / 2) / (M * N)
          ≤ x ^ (1 - (13 : ℝ) / 4 * ε) / (x / 4) :=
            div_le_div₀ (Real.rpow_nonneg hx_pos.le _) hprod (by positivity) h2
        _ = 4 * (x ^ (1 - (13 : ℝ) / 4 * ε) / x ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 4 * x ^ (-((13 : ℝ) / 4) * ε) := by rw [← Real.rpow_sub hx_pos]; congr 2; ring
    have hstep : M * (H : ℝ) * N ^ ((5 : ℝ) / 2) / Q ^ ((1 : ℝ) / 4) ≤
        8 * (M * N ^ 2) * x ^ δ₀ * (Q ^ ((7 : ℝ) / 4) * N ^ ((3 : ℝ) / 2) / (M * N)) := by
      have hfac : (8 * Q ^ 2 * x ^ δ₀) * N ^ ((5 : ℝ) / 2) / Q ^ ((1 : ℝ) / 4) =
          8 * (M * N ^ 2) * x ^ δ₀ * (Q ^ ((7 : ℝ) / 4) * N ^ ((3 : ℝ) / 2) / (M * N)) := by
        have hQ_id : Q ^ (2 : ℕ) / Q ^ ((1 : ℝ) / 4) = Q ^ ((7 : ℝ) / 4) := by
          rw [← Real.rpow_natCast Q 2, ← Real.rpow_sub hQ_pos]; push_cast; norm_num
        have hN_id : N ^ (2 : ℕ) * N ^ ((3 : ℝ) / 2) / N = N ^ ((5 : ℝ) / 2) := by
          rw [div_eq_mul_inv, ← Real.rpow_natCast N 2, ← Real.rpow_neg_one N,
            ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; push_cast; norm_num
        calc (8 * Q ^ 2 * x ^ δ₀) * N ^ ((5 : ℝ) / 2) / Q ^ ((1 : ℝ) / 4)
            = 8 * x ^ δ₀ * (Q ^ (2 : ℕ) / Q ^ ((1 : ℝ) / 4)) * N ^ ((5 : ℝ) / 2) := by ring
          _ = 8 * x ^ δ₀ * Q ^ ((7 : ℝ) / 4) * (N ^ (2 : ℕ) * N ^ ((3 : ℝ) / 2) / N) := by
              rw [hQ_id, hN_id]
          _ = 8 * (M * N ^ 2) * x ^ δ₀ * (Q ^ ((7 : ℝ) / 4) * N ^ ((3 : ℝ) / 2) / (M * N)) := by
              field_simp [hM_pos.ne', hN_pos.ne']
      rw [← hfac]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hMH (Real.rpow_nonneg hN_pos.le _))
        (Real.rpow_nonneg hQ_pos.le _)
    calc M * (H : ℝ) * N ^ ((5 : ℝ) / 2) / Q ^ ((1 : ℝ) / 4)
        ≤ 8 * (M * N ^ 2) * x ^ δ₀ * (Q ^ ((7 : ℝ) / 4) * N ^ ((3 : ℝ) / 2) / (M * N)) := hstep
      _ ≤ 8 * (M * N ^ 2) * x ^ δ₀ * (4 * x ^ (-((13 : ℝ) / 4) * ε)) :=
          mul_le_mul_of_nonneg_left hQN (by positivity)
      _ = 32 * (M * N ^ 2) * (x ^ δ₀ * x ^ (-((13 : ℝ) / 4) * ε)) := by ring
      _ = 32 * (M * N ^ 2) * x ^ (δ₀ - (13 : ℝ) / 4 * ε) := by
          rw [← Real.rpow_add hx_pos]; congr 2; ring
  have hexp1 : δ₀ / 2 + (δ₀ / 2 - (29 : ℝ) / 24 * ε) ≤ -ε := by rw [hδ₀]; linarith only [hε0]
  have hexp2 : δ₀ / 2 + (δ₀ - (13 : ℝ) / 4 * ε) ≤ -ε := by rw [hδ₀]; linarith only [hε0]
  have hcomb : 2 * M * ((1 + (H : ℝ) * M / Q ^ 2) ^ ((1 : ℝ) / 2) *
      (N * Real.sqrt (H : ℝ) + (H : ℝ) * N ^ ((5 : ℝ) / 2) / Q ^ ((1 : ℝ) / 4))) =
      2 * (1 + (H : ℝ) * M / Q ^ 2) ^ ((1 : ℝ) / 2) *
      (M * N * Real.sqrt (H : ℝ) + M * (H : ℝ) * N ^ ((5 : ℝ) / 2) / Q ^ ((1 : ℝ) / 4)) := by ring
  rw [hcomb]
  have hsum : M * N * Real.sqrt (H : ℝ) + M * (H : ℝ) * N ^ ((5 : ℝ) / 2) / Q ^ ((1 : ℝ) / 4) ≤
      32 * (M * N ^ 2) * (x ^ (δ₀ / 2 - (29 : ℝ) / 24 * ε) + x ^ (δ₀ - (13 : ℝ) / 4 * ε)) := by
    have hnn1 : 0 ≤ (M * N ^ 2) * x ^ (δ₀ / 2 - (29 : ℝ) / 24 * ε) := by positivity
    linarith only [hT1, hT2, hnn1]
  calc 2 * (1 + (H : ℝ) * M / Q ^ 2) ^ ((1 : ℝ) / 2) * _
      ≤ 2 * (3 * x ^ (δ₀ / 2)) *
          (32 * (M * N ^ 2) * (x ^ (δ₀ / 2 - (29 : ℝ) / 24 * ε) + x ^ (δ₀ - (13 : ℝ) / 4 * ε))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1HM_sqrt (by norm_num)) hsum (by positivity) (by positivity)
    _ = 192 * (M * N ^ 2) *
          (x ^ (δ₀ / 2) * x ^ (δ₀ / 2 - (29 : ℝ) / 24 * ε) +
           x ^ (δ₀ / 2) * x ^ (δ₀ - (13 : ℝ) / 4 * ε)) := by ring
    _ = 192 * (M * N ^ 2) *
          (x ^ (δ₀ / 2 + (δ₀ / 2 - (29 : ℝ) / 24 * ε)) +
           x ^ (δ₀ / 2 + (δ₀ - (13 : ℝ) / 4 * ε))) := by
        rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
    _ ≤ 192 * (M * N ^ 2) * (x ^ (-ε) + x ^ (-ε)) := by
        have ha := Real.rpow_le_rpow_of_exponent_le hx1 hexp1
        have hb := Real.rpow_le_rpow_of_exponent_le hx1 hexp2
        exact mul_le_mul_of_nonneg_left (by linarith only [ha, hb]) (by positivity)
    _ = 384 * (M * N ^ 2) * x ^ (-ε) := by ring
    _ ≤ 400 * (M * N ^ 2) * x ^ (-ε) := by
        have hnn : 0 ≤ (M * N ^ 2) * x ^ (-ε) := by positivity
        nlinarith only [hnn]

private lemma subcase2b_guards {M N x Q ε δ₀ : ℝ} {H : ℕ}
    (hN2 : 2 ≤ N) (hNM : N ≤ M) (hxMN : x ≤ 4 * M * N) (hNQ : N ≤ Q)
    (hx_small : (4096 : ℝ) ^ (6 : ℕ) < x) (hε0 : 0 < ε) (hε1 : ε < (1 : ℝ) / 10)
    (hδ₀ : δ₀ = ε / 40)
    (hH_ub : (H : ℝ) ≤ 8 * Q ^ 2 * x ^ δ₀ / M)
    (hN_br2 : N ≤ x ^ (((7 : ℝ) / 90) - ε))
    (hQ_br2 : Q ≤ x ^ (((53 : ℝ) / 105) - ε))
    (hQ_lb : x ^ ((71 : ℝ) / 165) ≤ Q) :
    2 * N < Q ∧ 16 * (H : ℝ) * (2 * N) ^ 3 < Q := by
  have hx12 : 12 ≤ x := by
    have : (12 : ℝ) ≤ (4096 : ℝ) ^ (6 : ℕ) := by norm_num
    linarith only [this, hx_small]
  have hx_pos : 0 < x := by linarith only [hx12]
  have hx1 : 1 ≤ x := by linarith only [hx12]
  have hN_pos : 0 < N := by linarith only [hN2]
  have hM_pos : 0 < M := by linarith only [hN2, hNM]
  have hQ_pos : 0 < Q := by linarith only [hN2, hNQ]
  have hN7 : N ≤ x ^ ((7 : ℝ) / 90) := hN_br2.trans
    (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε0]))
  have hQ53 : Q ≤ x ^ ((53 : ℝ) / 105) := hQ_br2.trans
    (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε0]))
  have h2N_lt_Q : 2 * N < Q := by
    have h1 : 2 * N ≤ 2 * x ^ ((7 : ℝ) / 90) := by linarith only [hN7]
    have h2 : 2 * x ^ ((7 : ℝ) / 90) < x ^ ((71 : ℝ) / 165) := by
      have hdif : x ^ ((71 : ℝ) / 165) = x ^ ((7 : ℝ) / 90) * x ^ ((349 : ℝ) / 990) := by
        rw [← Real.rpow_add hx_pos]; norm_num
      rw [hdif]
      have h2lt : (2 : ℝ) < x ^ ((349 : ℝ) / 990) := by
        have h2p : (2 : ℝ) = (8 : ℝ) ^ ((1 : ℝ) / 3) := by
          have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
          rw [h8, ← Real.rpow_natCast (2 : ℝ) 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        have h8x : (8 : ℝ) < x := by linarith only [hx12]
        calc (2 : ℝ) = (8 : ℝ) ^ ((1 : ℝ) / 3) := h2p
          _ < x ^ ((1 : ℝ) / 3) := Real.rpow_lt_rpow (by norm_num) h8x (by norm_num)
          _ ≤ x ^ ((349 : ℝ) / 990) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      have hx7_pos : 0 < x ^ ((7 : ℝ) / 90) := Real.rpow_pos_of_pos hx_pos _
      nlinarith only [h2lt, hx7_pos]
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 hQ_lb)
  have h16H_lt_Q : 16 * (H : ℝ) * (2 * N) ^ 3 < Q := by
    have hstep1 : 16 * (H : ℝ) * (2 * N) ^ 3 ≤ Q * (4096 * Q * N ^ 4 * x ^ δ₀ / x) := by
      have h1 : 16 * (H : ℝ) * (2 * N) ^ 3 ≤ 16 * (8 * Q ^ 2 * x ^ δ₀ / M) * (8 * N ^ 3) := by
        have h2N3 : (2 * N) ^ 3 = 8 * N ^ 3 := by ring
        rw [h2N3]; gcongr
      have h2 : 16 * (8 * Q ^ 2 * x ^ δ₀ / M) * (8 * N ^ 3) =
          Q * (1024 * Q * N ^ 4 * x ^ δ₀ / (M * N)) := by
        field_simp [hM_pos.ne', hN_pos.ne']; ring
      have h3 : 1024 * Q * N ^ 4 * x ^ δ₀ / (M * N) ≤ 4096 * Q * N ^ 4 * x ^ δ₀ / x := by
        calc 1024 * Q * N ^ 4 * x ^ δ₀ / (M * N)
            ≤ 1024 * Q * N ^ 4 * x ^ δ₀ / (x / 4) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hxMN])
          _ = 4096 * Q * N ^ 4 * x ^ δ₀ / x := by ring
      exact h1.trans (by rw [h2]; exact mul_le_mul_of_nonneg_left h3 hQ_pos.le)
    have hstep2 : 4096 * Q * N ^ 4 * x ^ δ₀ / x < 1 := by
      have hN4 : N ^ 4 ≤ x ^ ((28 : ℝ) / 90) := by
        calc N ^ 4 ≤ (x ^ ((7 : ℝ) / 90)) ^ 4 := pow_le_pow_left₀ hN_pos.le hN7 4
          _ = x ^ ((28 : ℝ) / 90) := by rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hx_pos.le]; push_cast; norm_num
      have hnum : Q * N ^ 4 * x ^ δ₀ / x ≤ x ^ (-((1 : ℝ) / 6)) := by
        calc Q * N ^ 4 * x ^ δ₀ / x
            ≤ x ^ ((53 : ℝ) / 105) * x ^ ((28 : ℝ) / 90) * x ^ δ₀ / x ^ (1 : ℝ) := by
              rw [Real.rpow_one]; gcongr
          _ = x ^ ((53 : ℝ) / 105 + (28 : ℝ) / 90 + δ₀ - 1) := by
              rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_sub hx_pos]
          _ ≤ x ^ (-((1 : ℝ) / 6)) :=
              Real.rpow_le_rpow_of_exponent_le hx1 (by rw [hδ₀]; linarith only [hε1])
      have h4096 : (4096 : ℝ) < x ^ ((1 : ℝ) / 6) := by
        have hX0_eq : (4096 : ℝ) = ((4096 : ℝ) ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) := by
          rw [← Real.rpow_natCast (4096 : ℝ) 6, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4096)]
          norm_num
        rw [hX0_eq]
        exact Real.rpow_lt_rpow (by positivity) hx_small (by norm_num)
      have hlt : 4096 * x ^ (-((1 : ℝ) / 6)) < 1 := by
        rw [Real.rpow_neg hx_pos.le]
        have hxp := Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 6)
        calc 4096 * (x ^ ((1 : ℝ) / 6))⁻¹ < x ^ ((1 : ℝ) / 6) * (x ^ ((1 : ℝ) / 6))⁻¹ :=
              mul_lt_mul_of_pos_right h4096 (inv_pos.mpr hxp)
          _ = 1 := mul_inv_cancel₀ hxp.ne'
      calc 4096 * Q * N ^ 4 * x ^ δ₀ / x
          = 4096 * (Q * N ^ 4 * x ^ δ₀ / x) := by ring
        _ ≤ 4096 * x ^ (-((1 : ℝ) / 6)) := mul_le_mul_of_nonneg_left hnum (by norm_num)
        _ < 1 := hlt
    calc 16 * (H : ℝ) * (2 * N) ^ 3
        ≤ Q * (4096 * Q * N ^ 4 * x ^ δ₀ / x) := hstep1
      _ < Q * 1 := mul_lt_mul_of_pos_left hstep2 hQ_pos
      _ = Q := mul_one Q
  exact ⟨h2N_lt_Q, h16H_lt_Q⟩

private lemma disp_sum_mono {C1 C2 M N x Q D tail : ℝ} {κ1 κ2 : ℕ}
    (hC1 : C1 ≤ C2) (hC2 : 0 ≤ C2) (hM : 0 ≤ M) (hN : 0 ≤ N) (hQ : 0 ≤ Q) (_hD : 0 ≤ D) (ht : 0 ≤ tail)
    (hlog : 1 ≤ Real.log (2 * x)) (hκ : κ1 ≤ κ2) :
    C1 * (M * N * (Real.log (2 * x)) ^ κ1 +
          M * N ^ 2 * (Real.log (2 * x)) ^ κ1 / Q +
          Q * N ^ 2 * (Real.log (2 * x)) ^ κ1 +
          M * N ^ 2 * (Real.log (2 * x)) ^ κ1 / Real.sqrt D +
          N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ1 * tail) ≤
    C2 * (M * N * (Real.log (2 * x)) ^ κ2 +
          M * N ^ 2 * (Real.log (2 * x)) ^ κ2 / Q +
          Q * N ^ 2 * (Real.log (2 * x)) ^ κ2 +
          M * N ^ 2 * (Real.log (2 * x)) ^ κ2 / Real.sqrt D +
          N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ2 * tail) := by
  have hl : (Real.log (2 * x)) ^ κ1 ≤ (Real.log (2 * x)) ^ κ2 := pow_le_pow_right₀ hlog hκ
  apply mul_le_mul hC1 _ (by positivity) hC2
  gcongr

theorem unres_bound_of_parts
    (hDisp : DispersionBoundProp)
    (hDisp0 : DispersionNoErr1Prop)
    (hBr1 : Branch1BoundProp)
    (hBr2 : Branch2BoundProp) :
    UnresBoundProp := by
  intro k ε A hk hε0 hε1 hA
  set δ₀ : ℝ := ε / 40
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; positivity
  set r : ℕ := Nat.ceil (5 / δ₀) + 2
  have hr2 : 2 ≤ r := by dsimp [r]; omega
  have hr_δ₀ : 5 ≤ ((r - 1 : ℕ) : ℝ) * δ₀ := by
    have h1 : (5 / δ₀ : ℝ) ≤ (Nat.ceil (5 / δ₀) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (5 / δ₀) : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by
      dsimp [r]; exact_mod_cast (by omega : Nat.ceil (5 / δ₀) ≤ Nat.ceil (5 / δ₀) + 2 - 1)
    have h3 : 5 / δ₀ ≤ ((r - 1 : ℕ) : ℝ) := h1.trans h2
    calc (5 : ℝ) = (5 / δ₀) * δ₀ := (div_mul_cancel₀ 5 hδ₀_pos.ne').symm
      _ ≤ ((r - 1 : ℕ) : ℝ) * δ₀ := mul_le_mul_of_nonneg_right h3 hδ₀_pos.le
  obtain ⟨C_d1, κ₁, hCd1_pos, hD1⟩ := hDisp k r hk hr2
  obtain ⟨C_d0, κ₀, hCd0_pos, hD0⟩ := hDisp0 k r hk hr2
  obtain ⟨C_b1, E₁, hCb1_pos, hB1⟩ := hBr1 k δ₀ hk hδ₀_pos
  obtain ⟨C_b2, E₂, hCb2_pos, hB2⟩ := hBr2 k δ₀ hk hδ₀_pos
  obtain ⟨C_tau, hCtau_pos, hTau⟩ := sum_tau_pow_le (2 * k)
  -- Exponential vs power and log bounds
  have hε_lt1 : ε < 1 := by linarith only [hε1]
  obtain ⟨C_E1, hCE1_pos, hE1⟩ := exp_log_rpow_le_const_mul_rpow hε0 hε_lt1
    (show (0 : ℝ) ≤ (E₁ : ℝ) / 2 by positivity) hδ₀_pos
  obtain ⟨C_E2, hCE2_pos, hE2⟩ := exp_log_rpow_le_const_mul_rpow hε0 hε_lt1
    (show (0 : ℝ) ≤ (E₂ : ℝ) / 2 by positivity) hδ₀_pos
  set κ : ℕ := max κ₁ κ₀
  set B_tot : ℝ := 2 * A + ((κ + 2 ^ (2 * k) : ℕ) : ℝ)
  have hBtot_nn : 0 ≤ B_tot := by dsimp [B_tot]; positivity
  obtain ⟨C_exp, hCexp_pos, hExp_log⟩ := log_pow_le_const_mul_exp_log_rpow hε0
    (show (0 : ℝ) < (1 : ℝ) / 4 by norm_num) hBtot_nn
  obtain ⟨C_pow, hCpow_pos, hPow_log⟩ := log_pow_le_rpow_const hBtot_nn
    (show (0 : ℝ) < (1 : ℝ) / 20 * ε by positivity)
  -- Fixed numeric threshold X0 >= 4096^6 (so Q <= M, H <= x^2, 2*N < Q, 16*H*(2N)^3 < Q)
  set X0 : ℝ := (4096 : ℝ) ^ (6 : ℕ)
  have hX0_ge12 : (12 : ℝ) ≤ X0 := by dsimp [X0]; norm_num
  set C_d : ℝ := max C_d1 C_d0
  have hCd_pos : 0 < C_d := lt_of_lt_of_le hCd1_pos (le_max_left _ _)
  set C_log : ℝ := (2 : ℝ) ^ (κ + 2 ^ (2 * k))
  set C_base : ℝ := C_d * (7 * C_exp + 8 * C_pow) +
      300000 * C_b1 * C_E1 * C_pow + 400 * C_b2 * C_E2 * C_pow
  set C_big : ℝ := Real.sqrt (8 * C_tau * C_log * C_base)
  set C_small : ℝ := 2 * (2 * X0 + 1) ^ (2 * k + 3) * (Real.log X0) ^ A / 12
  refine ⟨max (max C_big C_small) 1, by positivity, ?_⟩
  intro M N x Q a α β hreg ha1 hax hα hβ
  have hx12 : 12 ≤ x := by
    have ha_r : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast ha1
    linarith only [ha_r, hax]
  have hx_pos : 0 < x := by linarith only [hx12]
  have hx1 : 1 ≤ x := by linarith only [hx12]
  have hx2 : 2 ≤ x := by linarith only [hx12]
  have hlogx_gt2 : 1 ≤ Real.log x := by
    have h2 : Real.exp 1 ≤ 12 := by
      have := Real.exp_one_lt_d9
      linarith only [this]
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (h2.trans hx12)
  have hlogx_pos : 0 < Real.log x := by linarith only [hlogx_gt2]
  obtain ⟨hexp_N, hQ17, hQ_le_x, hM_le_x, hN_le_x, hsqrt_M, hQM_rpow⟩ :=
    regime_basic_bounds hreg hε0 hε1 hx12
  by_cases hx_small : x ≤ X0
  · have htriv := deltaPrime_small_x (a := a) (by linarith only [hreg.1, hreg.2.1]) (by linarith only [hreg.1])
      (hM_le_x.trans hx_small) (hN_le_x.trans hx_small)
      (hQ_le_x.trans hx_small) hX0_ge12 hα hβ
    have hlog_le : (Real.log x) ^ A ≤ (Real.log X0) ^ A :=
      Real.rpow_le_rpow hlogx_pos.le (Real.log_le_log hx_pos hx_small) hA.le
    have hlogX0_pos : 0 < Real.log X0 := lt_of_lt_of_le hlogx_pos (Real.log_le_log hx_pos hx_small)
    have hC_ge : C_small ≤ max (max C_big C_small) 1 := (le_max_right _ _).trans (le_max_left _ _)
    calc deltaPrime α β M N Q a
        ≤ 2 * (2 * X0 + 1) ^ (2 * k + 3) := htriv
      _ = C_small * 12 / (Real.log X0) ^ A := by
          dsimp [C_small]; field_simp [(Real.rpow_pos_of_pos hlogX0_pos A).ne']
      _ ≤ C_small * x / (Real.log x) ^ A := by
          have h1 : C_small * 12 ≤ C_small * x :=
            mul_le_mul_of_nonneg_left hx12 (by dsimp [C_small]; positivity)
          exact div_le_div₀ (by dsimp [C_small]; positivity) h1
            (Real.rpow_pos_of_pos hlogx_pos A) hlog_le
      _ ≤ max (max C_big C_small) 1 * x / (Real.log x) ^ A :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge hx_pos.le)
            (Real.rpow_nonneg hlogx_pos.le A)
  · push Not at hx_small
    rcases hreg with ⟨hN2, hNM, hMNx, hxMN, hNQ, hbr⟩
    have hN_pos : 0 < N := by linarith only [hN2]
    have hM_pos : 0 < M := by linarith only [hN2, hNM]
    have hQ_pos : 0 < Q := by linarith only [hN2, hNQ]
    -- Q <= M since x >= X0 >= 32
    have hQM : Q ≤ M := by
      have hx32 : (32 : ℝ) ≤ x := by
        have : (32 : ℝ) ≤ X0 := by dsimp [X0]; norm_num
        linarith only [this, hx_small]
      have h4x : 4 * x ^ (-((2 : ℝ) / 5)) ≤ 1 := by
        have h1 : (32 : ℝ) ^ ((2 : ℝ) / 5) = 4 := by
          have h32 : (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
          rw [h32, ← Real.rpow_natCast (2 : ℝ) 5, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        have h2 : (4 : ℝ) ≤ x ^ ((2 : ℝ) / 5) := by
          rw [← h1]; exact Real.rpow_le_rpow (by norm_num) hx32 (by norm_num)
        rw [Real.rpow_neg hx_pos.le]
        have hxp := Real.rpow_pos_of_pos hx_pos ((2 : ℝ) / 5)
        calc 4 * (x ^ ((2 : ℝ) / 5))⁻¹ ≤ x ^ ((2 : ℝ) / 5) * (x ^ ((2 : ℝ) / 5))⁻¹ :=
              mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hxp.le)
          _ = 1 := mul_inv_cancel₀ hxp.ne'
      calc Q ≤ 4 * M * x ^ (-((2 : ℝ) / 5)) := hQM_rpow
        _ = M * (4 * x ^ (-((2 : ℝ) / 5))) := by ring
        _ ≤ M * 1 := mul_le_mul_of_nonneg_left h4x hM_pos.le
        _ = M := mul_one M
    -- Set D = exp ((log x)^ε / 2)
    set D : ℝ := Real.exp ((Real.log x) ^ ε / 2)
    have hD_ge1 : 1 ≤ D := Real.one_le_exp (by positivity)
    have hD_lt_N : D < N := by
      have hl_pos : 0 < (Real.log x) ^ ε := Real.rpow_pos_of_pos hlogx_pos ε
      have h1 : D < Real.exp ((Real.log x) ^ ε) := Real.exp_lt_exp.mpr (by linarith only [hl_pos])
      exact lt_of_lt_of_le h1 hexp_N
    have hsqrtD : Real.sqrt D = Real.exp ((Real.log x) ^ ε / 4) := by
      dsimp [D]
      rw [← Real.exp_half]
      congr 1; ring
    have hD_pow1 : D ^ E₁ ≤ C_E1 * x ^ δ₀ := by
      have hEq : D ^ E₁ = Real.exp (((E₁ : ℝ) / 2) * (Real.log x) ^ ε) := by
        dsimp [D]; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hEq]
      exact hE1 x hx2
    have hD_pow2 : D ^ E₂ ≤ C_E2 * x ^ δ₀ := by
      have hEq : D ^ E₂ = Real.exp (((E₂ : ℝ) / 2) * (Real.log x) ^ ε) := by
        dsimp [D]; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hEq]
      exact hE2 x hx2
    -- Bound log(2*x) <= 2 * log x and L2 norm of α
    have hlog2x_le : Real.log (2 * x) ≤ 2 * Real.log x := by
      rw [Real.log_mul (by norm_num) hx_pos.ne']
      have hlog2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
      linarith only [hlog2]
    have hlog2x_ge1 : 1 ≤ Real.log (2 * x) :=
      hlogx_gt2.trans (Real.log_le_log hx_pos (by linarith only [hx12]))
    have hα_l2 : ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖ ^ 2 ≤
        2 * C_tau * (2 : ℝ) ^ (2 ^ (2 * k)) * M * (Real.log x) ^ (2 ^ (2 * k)) := by
      have hsub : Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊ ⊆ Finset.Icc 1 ⌊2 * M⌋₊ := dyadic2_subset_Icc (by linarith only [hN2, hNM])
      have hstep1 : ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖ ^ 2 ≤
          ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, tau m ^ (2 * k) := by
        refine (Finset.sum_le_sum fun m hm => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => pow_nonneg (tau_nonneg m) _)
        have h1 := hα m hm
        have h2 : ‖α m‖ ^ 2 ≤ ((m.divisors.card : ℝ) ^ k) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        rw [← pow_mul, mul_comm k 2] at h2
        exact h2
      have hstep2 := hTau (2 * M) (by linarith only [hN2, hNM])
      have hlog4M : Real.log (2 * (2 * M)) ≤ 2 * Real.log x := by
        have h4Mx : 2 * (2 * M) ≤ x ^ 2 := by nlinarith only [hM_le_x, hx12]
        calc Real.log (2 * (2 * M)) ≤ Real.log (x ^ 2) := Real.log_le_log (by positivity) h4Mx
          _ = 2 * Real.log x := by rw [Real.log_pow]; norm_num
      have hlog_pow : (Real.log (2 * (2 * M))) ^ (2 ^ (2 * k)) ≤
          (2 : ℝ) ^ (2 ^ (2 * k)) * (Real.log x) ^ (2 ^ (2 * k)) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (Real.log_nonneg (by linarith only [hN2, hNM])) hlog4M _
      refine hstep1.trans (hstep2.trans ?_)
      calc C_tau * (2 * M) * (Real.log (2 * (2 * M))) ^ (2 ^ (2 * k))
          ≤ C_tau * (2 * M) * ((2 : ℝ) ^ (2 ^ (2 * k)) * (Real.log x) ^ (2 ^ (2 * k))) :=
            mul_le_mul_of_nonneg_left hlog_pow (by positivity)
        _ = 2 * C_tau * (2 : ℝ) ^ (2 ^ (2 * k)) * M * (Real.log x) ^ (2 ^ (2 * k)) := by ring
    -- Common log-vs-decay factors
    have hlog_exp_inv : (Real.log x) ^ (κ + 2 ^ (2 * k)) * Real.exp (-((Real.log x) ^ ε / 4)) ≤
        C_exp / (Real.log x) ^ (2 * A) := by
      have h1 := hExp_log x hx2
      have hsplit : (Real.log x) ^ B_tot =
          (Real.log x) ^ (2 * A) * (Real.log x) ^ (κ + 2 ^ (2 * k)) := by
        dsimp [B_tot]
        rw [Real.rpow_add hlogx_pos, Real.rpow_natCast]
      rw [hsplit] at h1
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos (2 * A))]
      have hexp_mul := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-((Real.log x) ^ ε / 4)))
      have hcancel : Real.exp ((1 : ℝ) / 4 * (Real.log x) ^ ε) * Real.exp (-((Real.log x) ^ ε / 4)) = 1 := by
        rw [← Real.exp_add]; convert Real.exp_zero; ring
      have hrhs : C_exp * Real.exp ((1 : ℝ) / 4 * (Real.log x) ^ ε) * Real.exp (-((Real.log x) ^ ε / 4)) = C_exp := by
        rw [mul_assoc, hcancel, mul_one]
      rw [hrhs] at hexp_mul
      linarith only [hexp_mul]
    have hlog_pow_inv : (Real.log x) ^ (κ + 2 ^ (2 * k)) * x ^ (-((1 : ℝ) / 20) * ε) ≤
        C_pow / (Real.log x) ^ (2 * A) := by
      have h1 := hPow_log x hx2
      have hsplit : (Real.log x) ^ B_tot =
          (Real.log x) ^ (2 * A) * (Real.log x) ^ (κ + 2 ^ (2 * k)) := by
        dsimp [B_tot]
        rw [Real.rpow_add hlogx_pos, Real.rpow_natCast]
      rw [hsplit] at h1
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos (2 * A))]
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hx_pos.le (-((1 : ℝ) / 20) * ε))
      have hcancel : x ^ ((1 : ℝ) / 20 * ε) * x ^ (-((1 : ℝ) / 20) * ε) = 1 := by
        rw [← Real.rpow_add hx_pos]; convert Real.rpow_zero x; ring
      have hrhs : C_pow * x ^ ((1 : ℝ) / 20 * ε) * x ^ (-((1 : ℝ) / 20) * ε) = C_pow := by
        rw [mul_assoc, hcancel, mul_one]
      rw [hrhs] at hmul
      linarith only [hmul]
    -- Helper to bound the 5 dispersion error terms given the tail bound <= x^(-5)
    have hdisp_terms : ∀ (tail : ℝ), 0 ≤ tail → tail ≤ x ^ (-(5 : ℝ)) →
        M * N * (Real.log (2 * x)) ^ κ +
        M * N ^ 2 * (Real.log (2 * x)) ^ κ / Q +
        Q * N ^ 2 * (Real.log (2 * x)) ^ κ +
        M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D +
        N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ * tail ≤
        (M * N ^ 2) * (2 : ℝ) ^ κ * (Real.log x) ^ κ *
          (3 * Real.exp (-((Real.log x) ^ ε / 4)) + 8 * x ^ (-((1 : ℝ) / 20) * ε)) := by
      intro tail htail_nn htail_le
      have hlogκ : (Real.log (2 * x)) ^ κ ≤ (2 : ℝ) ^ κ * (Real.log x) ^ κ := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hlog2x_le κ
      have h1_N : 1 / N ≤ Real.exp (-((Real.log x) ^ ε / 4)) := by
        have h1 : Real.exp ((Real.log x) ^ ε / 4) ≤ Real.exp ((Real.log x) ^ ε) := by
          have hl_nn : 0 ≤ (Real.log x) ^ ε := by positivity
          exact Real.exp_le_exp.mpr (by linarith only [hl_nn])
        have h2 : Real.exp ((Real.log x) ^ ε / 4) ≤ N := h1.trans hexp_N
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos _) h2
      have h1_Q : 1 / Q ≤ Real.exp (-((Real.log x) ^ ε / 4)) :=
        (div_le_div_of_nonneg_left zero_le_one hN_pos hNQ).trans h1_N
      have h1_D : 1 / Real.sqrt D = Real.exp (-((Real.log x) ^ ε / 4)) := by
        rw [hsqrtD, Real.exp_neg, one_div]
      have hQM_le : Q / M ≤ 4 * x ^ (-((1 : ℝ) / 20) * ε) := by
        have h1 : Q / M ≤ 4 * x ^ (-((2 : ℝ) / 5)) := by
          rw [div_le_iff₀ hM_pos]; linarith only [hQM_rpow]
        have h2 : x ^ (-((2 : ℝ) / 5)) ≤ x ^ (-((1 : ℝ) / 20) * ε) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε1])
        linarith only [h1, mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 4)]
      have htail_ratio : Q ^ 2 / M * tail ≤ 4 * x ^ (-((1 : ℝ) / 20) * ε) := by
        have hQ2M : Q ^ 2 / M ≤ 4 * x ^ (2 : ℝ) := by
          have h1 : Q ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hQ_pos.le hQ_le_x 2
          have h2 : (1 : ℝ) ≤ M := by linarith only [hN2, hNM]
          calc Q ^ 2 / M ≤ x ^ 2 / 1 := div_le_div₀ (by positivity) h1 zero_lt_one h2
            _ = x ^ (2 : ℝ) := by rw [div_one]; exact_mod_cast (Real.rpow_natCast x 2).symm
            _ ≤ 4 * x ^ (2 : ℝ) := by
                have hx2_nn : 0 ≤ x ^ (2 : ℝ) := by positivity
                linarith only [hx2_nn]
        calc Q ^ 2 / M * tail
            ≤ (4 * x ^ (2 : ℝ)) * x ^ (-(5 : ℝ)) :=
              mul_le_mul hQ2M htail_le htail_nn (by positivity)
          _ = 4 * x ^ (-(3 : ℝ)) := by rw [mul_assoc, ← Real.rpow_add hx_pos]; norm_num
          _ ≤ 4 * x ^ (-((1 : ℝ) / 20) * ε) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε1])) (by norm_num)
      have hsum_fac :
          M * N + M * N ^ 2 / Q + Q * N ^ 2 + M * N ^ 2 / Real.sqrt D + N ^ 2 * Q ^ 2 * tail =
          (M * N ^ 2) * (1 / N + 1 / Q + Q / M + 1 / Real.sqrt D + Q ^ 2 / M * tail) := by
        field_simp [hM_pos.ne', hN_pos.ne', hQ_pos.ne', (Real.sqrt_pos.mpr (by linarith only [hD_ge1])).ne']
      have hfactor :
          M * N * (Real.log (2 * x)) ^ κ +
          M * N ^ 2 * (Real.log (2 * x)) ^ κ / Q +
          Q * N ^ 2 * (Real.log (2 * x)) ^ κ +
          M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D +
          N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ * tail =
          (M * N + M * N ^ 2 / Q + Q * N ^ 2 + M * N ^ 2 / Real.sqrt D + N ^ 2 * Q ^ 2 * tail) *
            (Real.log (2 * x)) ^ κ := by ring
      rw [hfactor, hsum_fac]
      have hinner : 1 / N + 1 / Q + Q / M + 1 / Real.sqrt D + Q ^ 2 / M * tail ≤
          3 * Real.exp (-((Real.log x) ^ ε / 4)) + 8 * x ^ (-((1 : ℝ) / 20) * ε) := by
        linarith only [h1_N, h1_Q, h1_D, hQM_le, htail_ratio]
      calc (M * N ^ 2) * (1 / N + 1 / Q + Q / M + 1 / Real.sqrt D + Q ^ 2 / M * tail) * (Real.log (2 * x)) ^ κ
          ≤ (M * N ^ 2) * (3 * Real.exp (-((Real.log x) ^ ε / 4)) + 8 * x ^ (-((1 : ℝ) / 20) * ε)) *
              ((2 : ℝ) ^ κ * (Real.log x) ^ κ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hinner (by positivity)) hlogκ (by positivity) (by positivity)
        _ = (M * N ^ 2) * (2 : ℝ) ^ κ * (Real.log x) ^ κ *
              (3 * Real.exp (-((Real.log x) ^ ε / 4)) + 8 * x ^ (-((1 : ℝ) / 20) * ε)) := by ring
    -- Prove the unified square bound:
    -- (deltaPrime)^2 <= (C_big * x / (log x)^A)^2
    suffices hsq_goal : (deltaPrime α β M N Q a) ^ 2 ≤
        (8 * C_tau * C_log * C_base) * (x ^ 2 / (Real.log x) ^ (2 * A)) by
      have hdp_nn : 0 ≤ deltaPrime α β M N Q a := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have hrhs_eq : (8 * C_tau * C_log * C_base) * (x ^ 2 / (Real.log x) ^ (2 * A)) =
          (C_big * x / (Real.log x) ^ A) ^ 2 := by
        have hCbase_nn : 0 ≤ C_base := by dsimp [C_base]; positivity
        have hClog_nn : 0 ≤ C_log := by dsimp [C_log]; positivity
        rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast ((Real.log x) ^ A) 2,
          ← Real.rpow_mul hlogx_pos.le, show A * ((2 : ℕ) : ℝ) = 2 * A by push_cast; ring]
        ring
      rw [hrhs_eq] at hsq_goal
      have hle_big : deltaPrime α β M N Q a ≤ C_big * x / (Real.log x) ^ A := by
        have := Real.sqrt_le_sqrt hsq_goal
        rwa [Real.sqrt_sq hdp_nn, Real.sqrt_sq (by dsimp [C_big]; positivity)] at this
      have hC_ge : C_big ≤ max (max C_big C_small) 1 := (le_max_left _ _).trans (le_max_left _ _)
      exact hle_big.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge hx_pos.le)
        (Real.rpow_nonneg hlogx_pos.le A))
    -- Helper: from (deltaPrime)^2 <= (∑ ‖α‖^2) * (M*N^2 * (2^κ * (log x)^κ * (C_d*(3*exp + 8*x^(-ε/20))) + extra*x^(-ε/20)))
    have hfinish : ∀ (E_extra : ℝ), 0 ≤ E_extra →
        E_extra ≤ 300000 * C_b1 * C_E1 + 400 * C_b2 * C_E2 →
        (deltaPrime α β M N Q a) ^ 2 ≤
          (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖ ^ 2) *
          (C_d * ((M * N ^ 2) * (2 : ℝ) ^ κ * (Real.log x) ^ κ *
            (3 * Real.exp (-((Real.log x) ^ ε / 4)) + 8 * x ^ (-((1 : ℝ) / 20) * ε))) +
           E_extra * (M * N ^ 2) * x ^ (-((1 : ℝ) / 20) * ε)) →
        (deltaPrime α β M N Q a) ^ 2 ≤
          (8 * C_tau * C_log * C_base) * (x ^ 2 / (Real.log x) ^ (2 * A)) := by
      intro E_extra hE_nn hE_le hmain
      have hMN2 : M * (M * N ^ 2) ≤ 4 * x ^ 2 := by
        have h1 : M * N ≤ 2 * x := by linarith only [hMNx]
        calc M * (M * N ^ 2) = (M * N) ^ 2 := by ring
          _ ≤ (2 * x) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
          _ = 4 * x ^ 2 := by ring
      have h2κ : (1 : ℝ) ≤ (2 : ℝ) ^ κ := one_le_pow₀ (by norm_num)
      have hlogκ1 : (1 : ℝ) ≤ (Real.log x) ^ κ := one_le_pow₀ hlogx_gt2
      have hinner_le :
          C_d * ((M * N ^ 2) * (2 : ℝ) ^ κ * (Real.log x) ^ κ *
            (3 * Real.exp (-((Real.log x) ^ ε / 4)) + 8 * x ^ (-((1 : ℝ) / 20) * ε))) +
          E_extra * (M * N ^ 2) * x ^ (-((1 : ℝ) / 20) * ε) ≤
          (M * N ^ 2) * (2 : ℝ) ^ κ * (Real.log x) ^ κ *
            (C_d * 3 * Real.exp (-((Real.log x) ^ ε / 4)) +
             (C_d * 8 + (300000 * C_b1 * C_E1 + 400 * C_b2 * C_E2)) * x ^ (-((1 : ℝ) / 20) * ε)) := by
        have h1 : E_extra * (M * N ^ 2) * x ^ (-((1 : ℝ) / 20) * ε) ≤
            (300000 * C_b1 * C_E1 + 400 * C_b2 * C_E2) * (M * N ^ 2) * (2 : ℝ) ^ κ * (Real.log x) ^ κ *
              x ^ (-((1 : ℝ) / 20) * ε) := by
          have hmul1 : (1 : ℝ) ≤ (2 : ℝ) ^ κ * (Real.log x) ^ κ := one_le_mul_of_one_le_of_one_le h2κ hlogκ1
          calc E_extra * (M * N ^ 2) * x ^ (-((1 : ℝ) / 20) * ε)
              ≤ (300000 * C_b1 * C_E1 + 400 * C_b2 * C_E2) * (M * N ^ 2) * x ^ (-((1 : ℝ) / 20) * ε) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE_le (by positivity)) (by positivity)
            _ = (300000 * C_b1 * C_E1 + 400 * C_b2 * C_E2) * (M * N ^ 2) * 1 * x ^ (-((1 : ℝ) / 20) * ε) := by ring
            _ ≤ (300000 * C_b1 * C_E1 + 400 * C_b2 * C_E2) * (M * N ^ 2) * ((2 : ℝ) ^ κ * (Real.log x) ^ κ) *
                  x ^ (-((1 : ℝ) / 20) * ε) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul1 (by positivity)) (by positivity)
            _ = _ := by ring
        linarith only [h1]
      refine hmain.trans ?_
      have hprod := mul_le_mul hα_l2 hinner_le (by positivity) (by positivity)
      refine hprod.trans ?_
      have hpow_comb : (Real.log x) ^ (2 ^ (2 * k)) * (Real.log x) ^ κ = (Real.log x) ^ (κ + 2 ^ (2 * k)) := by
        rw [← pow_add, add_comm]
      have h2_comb : (2 : ℝ) ^ (2 ^ (2 * k)) * (2 : ℝ) ^ κ = C_log := by
        dsimp [C_log]; rw [← pow_add, add_comm]
      have hrearr :
          2 * C_tau * (2 : ℝ) ^ (2 ^ (2 * k)) * M * (Real.log x) ^ (2 ^ (2 * k)) *
            ((M * N ^ 2) * (2 : ℝ) ^ κ * (Real.log x) ^ κ *
              (C_d * 3 * Real.exp (-((Real.log x) ^ ε / 4)) +
               (C_d * 8 + (300000 * C_b1 * C_E1 + 400 * C_b2 * C_E2)) * x ^ (-((1 : ℝ) / 20) * ε))) =
          2 * C_tau * C_log * (M * (M * N ^ 2)) *
            (C_d * 3 * ((Real.log x) ^ (κ + 2 ^ (2 * k)) * Real.exp (-((Real.log x) ^ ε / 4))) +
             (C_d * 8 + (300000 * C_b1 * C_E1 + 400 * C_b2 * C_E2)) *
               ((Real.log x) ^ (κ + 2 ^ (2 * k)) * x ^ (-((1 : ℝ) / 20) * ε))) := by
        rw [← h2_comb, ← hpow_comb]; ring
      rw [hrearr]
      have hbr_le :
          C_d * 3 * ((Real.log x) ^ (κ + 2 ^ (2 * k)) * Real.exp (-((Real.log x) ^ ε / 4))) +
          (C_d * 8 + (300000 * C_b1 * C_E1 + 400 * C_b2 * C_E2)) *
            ((Real.log x) ^ (κ + 2 ^ (2 * k)) * x ^ (-((1 : ℝ) / 20) * ε)) ≤
          C_base / (Real.log x) ^ (2 * A) := by
        have h1 := mul_le_mul_of_nonneg_left hlog_exp_inv (show 0 ≤ C_d * 3 by positivity)
        have h2 := mul_le_mul_of_nonneg_left hlog_pow_inv
          (show 0 ≤ C_d * 8 + (300000 * C_b1 * C_E1 + 400 * C_b2 * C_E2) by positivity)
        have hsum := add_le_add h1 h2
        have hC_sub : C_d * 3 * C_exp + (C_d * 8 + (300000 * C_b1 * C_E1 + 400 * C_b2 * C_E2)) * C_pow ≤ C_base := by
          dsimp [C_base]
          have hnn : 0 ≤ C_d * C_exp := by positivity
          linarith only [hnn]
        calc _ ≤ C_d * 3 * (C_exp / (Real.log x) ^ (2 * A)) +
                (C_d * 8 + (300000 * C_b1 * C_E1 + 400 * C_b2 * C_E2)) * (C_pow / (Real.log x) ^ (2 * A)) := hsum
          _ = (C_d * 3 * C_exp + (C_d * 8 + (300000 * C_b1 * C_E1 + 400 * C_b2 * C_E2)) * C_pow) /
                (Real.log x) ^ (2 * A) := by ring
          _ ≤ C_base / (Real.log x) ^ (2 * A) :=
              div_le_div_of_nonneg_right hC_sub (Real.rpow_nonneg hlogx_pos.le _)
      calc 2 * C_tau * C_log * (M * (M * N ^ 2)) * _
          ≤ 2 * C_tau * C_log * (4 * x ^ 2) * (C_base / (Real.log x) ^ (2 * A)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hMN2 (by dsimp [C_log]; positivity)) hbr_le
              (by positivity) (by dsimp [C_log]; positivity)
        _ = (8 * C_tau * C_log * C_base) * (x ^ 2 / (Real.log x) ^ (2 * A)) := by ring
    -- Case split on small Q (4 * Q^2 * x^δ₀ < M) vs large Q (M <= 4 * Q^2 * x^δ₀)
    by_cases hQ_small : 4 * Q ^ 2 * x ^ δ₀ < M
    · have h0 := hD0 M N x Q D a α β hN2 hNM hMNx hxMN hNQ hQM hD_ge1 hD_lt_N ha1 hax hα hβ
      have htail0 : (4 * Q ^ 2 / M) ^ (r - 1) ≤ x ^ (-(5 : ℝ)) := by
        have hbase : 4 * Q ^ 2 / M ≤ x ^ (-δ₀) := by
          rw [div_le_iff₀ hM_pos, Real.rpow_neg hx_pos.le]
          have h1 := mul_le_mul_of_nonneg_right hQ_small.le (inv_nonneg.mpr (Real.rpow_nonneg hx_pos.le δ₀))
          rw [mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hx_pos δ₀).ne', mul_one] at h1
          linarith only [h1]
        calc (4 * Q ^ 2 / M) ^ (r - 1)
            ≤ (x ^ (-δ₀)) ^ (r - 1) := pow_le_pow_left₀ (by positivity) hbase (r - 1)
          _ = x ^ (-(((r - 1 : ℕ) : ℝ) * δ₀)) := by
              rw [← Real.rpow_natCast (x ^ (-δ₀)), ← Real.rpow_mul hx_pos.le]; congr 1; ring
          _ ≤ x ^ (-(5 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hr_δ₀])
      have hdt := hdisp_terms ((4 * Q ^ 2 / M) ^ (r - 1)) (by positivity) htail0
      refine hfinish 0 le_rfl (by positivity) (h0.trans ?_)
      rw [zero_mul, zero_mul, add_zero]
      refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hstep := disp_sum_mono (le_max_right C_d1 C_d0) hCd_pos.le hM_pos.le hN_pos.le hQ_pos.le
        (by linarith only [hD_ge1]) (by positivity : 0 ≤ (4 * Q ^ 2 / M) ^ (r - 1))
        hlog2x_ge1 (le_max_right κ₁ κ₀)
      exact hstep.trans (mul_le_mul_of_nonneg_left hdt hCd_pos.le)
    · push Not at hQ_small
      set H : ℕ := Nat.ceil (4 * Q ^ 2 * x ^ δ₀ / M)
      have hH_lb : 4 * Q ^ 2 * x ^ δ₀ / M ≤ (H : ℝ) := Nat.le_ceil _
      have hH_ge1_r : (1 : ℝ) ≤ 4 * Q ^ 2 * x ^ δ₀ / M := (one_le_div hM_pos).mpr hQ_small
      have hH_pos : 1 ≤ H := by
        have : (1 : ℝ) ≤ (H : ℝ) := hH_ge1_r.trans hH_lb
        exact_mod_cast this
      have hH_ub : (H : ℝ) ≤ 8 * Q ^ 2 * x ^ δ₀ / M := by
        have h1 : (H : ℝ) < 4 * Q ^ 2 * x ^ δ₀ / M + 1 := Nat.ceil_lt_add_one (by positivity)
        have h2 : 4 * Q ^ 2 * x ^ δ₀ / M + 4 * Q ^ 2 * x ^ δ₀ / M = 8 * Q ^ 2 * x ^ δ₀ / M := by ring
        linarith only [h1, hH_ge1_r, h2]
      have htailH : (4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1) ≤ x ^ (-(5 : ℝ)) := by
        have hbase : 4 * Q ^ 2 / (M * (H : ℝ)) ≤ x ^ (-δ₀) := by
          have hMH : 4 * Q ^ 2 * x ^ δ₀ ≤ M * (H : ℝ) := by
            have := mul_le_mul_of_nonneg_left hH_lb hM_pos.le
            rwa [mul_div_cancel₀ _ hM_pos.ne'] at this
          rw [div_le_iff₀ (mul_pos hM_pos (by exact_mod_cast hH_pos)), Real.rpow_neg hx_pos.le]
          have h1 := mul_le_mul_of_nonneg_right hMH (inv_nonneg.mpr (Real.rpow_nonneg hx_pos.le δ₀))
          rw [mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hx_pos δ₀).ne', mul_one] at h1
          linarith only [h1]
        calc (4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1)
            ≤ (x ^ (-δ₀)) ^ (r - 1) := pow_le_pow_left₀ (by positivity) hbase (r - 1)
          _ = x ^ (-(((r - 1 : ℕ) : ℝ) * δ₀)) := by
              rw [← Real.rpow_natCast (x ^ (-δ₀)), ← Real.rpow_mul hx_pos.le]; congr 1; ring
          _ ≤ x ^ (-(5 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hr_δ₀])
      have hH_le_x2 : (H : ℝ) ≤ x ^ (2 : ℕ) := by
        have hQ2 : Q ^ 2 ≤ x ^ ((34 : ℝ) / 33) := by
          calc Q ^ 2 ≤ (x ^ ((17 : ℝ) / 33)) ^ 2 := pow_le_pow_left₀ hQ_pos.le hQ17 2
            _ = x ^ ((34 : ℝ) / 33) := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx_pos.le]; push_cast; norm_num
        have h1 : 8 * Q ^ 2 * x ^ δ₀ / M ≤ 16 * x ^ ((34 : ℝ) / 33 + δ₀ - (1 : ℝ) / 2) := by
          calc 8 * Q ^ 2 * x ^ δ₀ / M
              ≤ 8 * x ^ ((34 : ℝ) / 33) * x ^ δ₀ / (Real.sqrt x / 2) :=
                div_le_div₀ (by positivity)
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ2 (by norm_num)) (by positivity))
                  (by positivity) hsqrt_M
            _ = 16 * (x ^ ((34 : ℝ) / 33) * x ^ δ₀ / x ^ ((1 : ℝ) / 2)) := by
                rw [Real.sqrt_eq_rpow]; ring
            _ = 16 * x ^ ((34 : ℝ) / 33 + δ₀ - (1 : ℝ) / 2) := by
                rw [← Real.rpow_add hx_pos, ← Real.rpow_sub hx_pos]
        have h2 : 16 * x ^ ((34 : ℝ) / 33 + δ₀ - (1 : ℝ) / 2) ≤ x ^ (2 : ℕ) := by
          have hexp : (34 : ℝ) / 33 + δ₀ - (1 : ℝ) / 2 ≤ 1 := by dsimp [δ₀]; linarith only [hε1]
          have h16x : 16 ≤ x := by
            have : (16 : ℝ) ≤ X0 := by dsimp [X0]; norm_num
            linarith only [this, hx_small]
          calc 16 * x ^ ((34 : ℝ) / 33 + δ₀ - (1 : ℝ) / 2)
              ≤ x * x ^ (1 : ℝ) := mul_le_mul h16x (Real.rpow_le_rpow_of_exponent_le hx1 hexp)
                (by positivity) hx_pos.le
            _ = x ^ (2 : ℕ) := by rw [Real.rpow_one]; ring
        exact hH_ub.trans (h1.trans h2)
      -- Subcase split: Branch 1 (with ε/2) vs Branch 2 (Weil)
      by_cases hSub2a : N ≤ Q ^ (-((11 : ℝ) / 12)) * x ^ (((17 : ℝ) / 36) - ε / 2)
      · set B1 : ℝ := C_b1 * (D ^ E₁) * (x ^ δ₀) * (1 + (H : ℝ) * M / Q ^ 2) ^ ((7 : ℝ) / 2) *
            (N ^ 2 / Q) * Real.sqrt (H : ℝ) *
            ((((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((7 : ℝ) / 20)) * ((N * Q) ^ ((1 : ℝ) / 4)) +
             (((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((3 : ℝ) / 8)) * (((H : ℝ) * N * Q) ^ ((1 : ℝ) / 8)))
        have hdisp := hD1 M N x Q D B1 H a α β hN2 hNM hMNx hxMN hNQ hQM hD_ge1 hD_lt_N
          hH_pos (by dsimp [B1]; positivity) ha1 hax hα hβ
          (fun c t hc ht1 ht2 => hB1 M N x Q D H a t c β hN2 hNM hMNx hxMN hNQ hQ_le_x
            hD_ge1 hD_lt_N hH_pos hH_le_x2 ha1 hax ht1 ht2 hc hβ)
        have halg := subcase2a_alg hN2 hNM hMNx hxMN hNQ hx12 hε0 hε1 rfl hH_ub hH_pos hSub2a
        have h2MB1 : 2 * M * B1 ≤ (300000 * C_b1 * C_E1) * (M * N ^ 2) * x ^ (-((1 : ℝ) / 20) * ε) := by
          have hre : 2 * M * B1 = (C_b1 * D ^ E₁ * x ^ δ₀) *
              (2 * M * ((1 + (H : ℝ) * M / Q ^ 2) ^ ((7 : ℝ) / 2) *
                (N ^ 2 / Q) * Real.sqrt (H : ℝ) *
                ((((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((7 : ℝ) / 20)) * ((N * Q) ^ ((1 : ℝ) / 4)) +
                 (((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((3 : ℝ) / 8)) * (((H : ℝ) * N * Q) ^ ((1 : ℝ) / 8))))) := by
            dsimp [B1]; ring
          rw [hre]
          have hpre : C_b1 * D ^ E₁ * x ^ δ₀ ≤ C_b1 * C_E1 * x ^ (2 * δ₀) := by
            calc C_b1 * D ^ E₁ * x ^ δ₀
                ≤ C_b1 * (C_E1 * x ^ δ₀) * x ^ δ₀ :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD_pow1 hCb1_pos.le) (by positivity)
              _ = C_b1 * C_E1 * (x ^ δ₀ * x ^ δ₀) := by ring
              _ = C_b1 * C_E1 * x ^ (2 * δ₀) := by rw [← Real.rpow_add hx_pos]; congr 2; ring
          calc _ ≤ (C_b1 * C_E1 * x ^ (2 * δ₀)) * (300000 * (M * N ^ 2) * x ^ (-((1 : ℝ) / 10) * ε)) :=
                mul_le_mul hpre halg (by positivity) (by positivity)
            _ = (300000 * C_b1 * C_E1) * (M * N ^ 2) * (x ^ (2 * δ₀) * x ^ (-((1 : ℝ) / 10) * ε)) := by ring
            _ = (300000 * C_b1 * C_E1) * (M * N ^ 2) * x ^ (2 * δ₀ - (1 : ℝ) / 10 * ε) := by
                rw [← Real.rpow_add hx_pos]; congr 2; ring
            _ ≤ (300000 * C_b1 * C_E1) * (M * N ^ 2) * x ^ (-((1 : ℝ) / 20) * ε) := by
                have hexp : 2 * δ₀ - (1 : ℝ) / 10 * ε ≤ -((1 : ℝ) / 20) * ε := by dsimp [δ₀]; linarith only [hε0]
                exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 hexp) (by positivity)
        have hdt := hdisp_terms ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1)) (by positivity) htailH
        refine hfinish (300000 * C_b1 * C_E1) (by positivity) (by linarith only [show 0 ≤ 400 * C_b2 * C_E2 by positivity])
          (hdisp.trans ?_)
        refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hstep := (disp_sum_mono (le_max_left C_d1 C_d0) hCd_pos.le hM_pos.le hN_pos.le hQ_pos.le
          (by linarith only [hD_ge1]) (by positivity : 0 ≤ (4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1))
          hlog2x_ge1 (le_max_left κ₁ κ₀)).trans (mul_le_mul_of_nonneg_left hdt hCd_pos.le)
        linarith only [hstep, h2MB1]
      · -- Subcase 2B: Branch 2 (Weil bound)
        push Not at hSub2a
        have hbr2 : N ≤ x ^ (((7 : ℝ) / 90) - ε) ∧ Q ≤ x ^ (((53 : ℝ) / 105) - ε) := by
          rcases hbr with ⟨_, hN_br1⟩ | ⟨_, hN_br2, hQ_br2⟩
          · exfalso
            have h1 : Q ^ (-((11 : ℝ) / 12)) * x ^ (((17 : ℝ) / 36) - ε) ≤
                Q ^ (-((11 : ℝ) / 12)) * x ^ (((17 : ℝ) / 36) - ε / 2) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε0]))
                (Real.rpow_nonneg hQ_pos.le _)
            linarith only [hN_br1, h1, hSub2a]
          · exact ⟨hN_br2, hQ_br2⟩
        obtain ⟨_, hQ_lb, halg2⟩ :=
          subcase2b_alg hN2 hNM hxMN hNQ hx12 hε0 rfl hH_ub hH_pos hbr2.1 hbr2.2 hSub2a
        obtain ⟨h2N_lt_Q, h16H_lt_Q⟩ :=
          subcase2b_guards hN2 hNM hxMN hNQ hx_small hε0 hε1 rfl hH_ub hbr2.1 hbr2.2 hQ_lb
        set B2 : ℝ := C_b2 * (D ^ E₂) * (x ^ δ₀) * (1 + (H : ℝ) * M / Q ^ 2) ^ ((1 : ℝ) / 2) *
            (N * Real.sqrt (H : ℝ) + (H : ℝ) * N ^ ((5 : ℝ) / 2) / Q ^ ((1 : ℝ) / 4))
        have hdisp := hD1 M N x Q D B2 H a α β hN2 hNM hMNx hxMN hNQ hQM hD_ge1 hD_lt_N
          hH_pos (by dsimp [B2]; positivity) ha1 hax hα hβ
          (fun c t hc ht1 ht2 => hB2 M N x Q D H a t c β hN2 hNM hMNx hxMN h2N_lt_Q hQ_le_x
            hD_ge1 hD_lt_N hH_pos h16H_lt_Q ha1 hax ht1 ht2 hc hβ)
        have h2MB2 : 2 * M * B2 ≤ (400 * C_b2 * C_E2) * (M * N ^ 2) * x ^ (-((1 : ℝ) / 20) * ε) := by
          have hre : 2 * M * B2 = (C_b2 * D ^ E₂ * x ^ δ₀) *
              (2 * M * ((1 + (H : ℝ) * M / Q ^ 2) ^ ((1 : ℝ) / 2) *
                (N * Real.sqrt (H : ℝ) + (H : ℝ) * N ^ ((5 : ℝ) / 2) / Q ^ ((1 : ℝ) / 4)))) := by
            dsimp [B2]; ring
          rw [hre]
          have hpre : C_b2 * D ^ E₂ * x ^ δ₀ ≤ C_b2 * C_E2 * x ^ (2 * δ₀) := by
            calc C_b2 * D ^ E₂ * x ^ δ₀
                ≤ C_b2 * (C_E2 * x ^ δ₀) * x ^ δ₀ :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD_pow2 hCb2_pos.le) (by positivity)
              _ = C_b2 * C_E2 * (x ^ δ₀ * x ^ δ₀) := by ring
              _ = C_b2 * C_E2 * x ^ (2 * δ₀) := by rw [← Real.rpow_add hx_pos]; congr 2; ring
          calc _ ≤ (C_b2 * C_E2 * x ^ (2 * δ₀)) * (400 * (M * N ^ 2) * x ^ (-ε)) :=
                mul_le_mul hpre halg2 (by positivity) (by positivity)
            _ = (400 * C_b2 * C_E2) * (M * N ^ 2) * (x ^ (2 * δ₀) * x ^ (-ε)) := by ring
            _ = (400 * C_b2 * C_E2) * (M * N ^ 2) * x ^ (2 * δ₀ - ε) := by
                rw [← Real.rpow_add hx_pos, ← sub_eq_add_neg]
            _ ≤ (400 * C_b2 * C_E2) * (M * N ^ 2) * x ^ (-((1 : ℝ) / 20) * ε) := by
                have hexp : 2 * δ₀ - ε ≤ -((1 : ℝ) / 20) * ε := by dsimp [δ₀]; linarith only [hε0]
                exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 hexp) (by positivity)
        have hdt := hdisp_terms ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1)) (by positivity) htailH
        refine hfinish (400 * C_b2 * C_E2) (by positivity) (by linarith only [show 0 ≤ 300000 * C_b1 * C_E1 by positivity])
          (hdisp.trans ?_)
        refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hstep := (disp_sum_mono (le_max_left C_d1 C_d0) hCd_pos.le hM_pos.le hN_pos.le hQ_pos.le
          (by linarith only [hD_ge1]) (by positivity : 0 ≤ (4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1))
          hlog2x_ge1 (le_max_left κ₁ κ₀)).trans (mul_le_mul_of_nonneg_left hdt hCd_pos.le)
        linarith only [hstep, h2MB2]

end FouvryRadziwill
