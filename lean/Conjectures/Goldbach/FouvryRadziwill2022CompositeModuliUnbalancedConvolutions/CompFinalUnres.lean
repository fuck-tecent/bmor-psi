import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Common
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.DivisorMoments
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.Defs

open Finset BigOperators

namespace FouvryRadziwillComp

abbrev SmallQBoundProp : Prop :=
  ∀ (k : ℕ), 1 ≤ k →
    ∃ (C : ℝ) (κ : ℕ), 0 < C ∧
    ∀ (M N x Q : ℝ) (a : ℤ) (α β : ℕ → ℂ),
      2 ≤ N → N ≤ M → M * N / 2 ≤ x → x ≤ 4 * M * N →
      1 ≤ Q → Q ≤ N ^ ((1 : ℝ) / 2) →
      1 ≤ a.natAbs →
      (∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖ ≤ ((m.divisors.card : ℝ) ^ k)) →
      IsAdmissibleBeta N β →
      deltaComp α β M N Q a ≤ C * M * Q * Real.sqrt N * (Real.log (4 * x)) ^ κ

abbrev CalEStarBoundProp : Prop :=
  ∃ (C : ℝ) (κ : ℕ), 0 < C ∧
  ∀ (N Q : ℝ) (β : ℕ → ℂ),
    2 ≤ N → 1 ≤ Q → IsAdmissibleBeta N β →
    calEStar β N Q ≤ C * Q * N ^ ((3 : ℝ) / 2) * (Real.log (4 * Q * N)) ^ κ

abbrev CompDispersionBoundProp : Prop :=
  ∀ (k r : ℕ), 1 ≤ k → 2 ≤ r →
    ∃ (C : ℝ) (κ : ℕ), 0 < C ∧
    ∀ (M N x Q D B_err1 : ℝ) (H : ℕ) (a : ℤ) (α β : ℕ → ℂ),
      2 ≤ N → N ≤ M → M * N / 2 ≤ x → x ≤ 4 * M * N →
      1 ≤ Q → Q * x ^ ((1 : ℝ) / 10) ≤ M →
      1 ≤ D → D ^ (10 : ℕ) < N → D ^ (3 : ℕ) < Q →
      1 ≤ H → 0 ≤ B_err1 →
      1 ≤ a.natAbs → (a.natAbs : ℝ) ≤ x / 12 →
      (∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖ ≤ ((m.divisors.card : ℝ) ^ k)) →
      (∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖β n‖ ≤ ((n.divisors.card : ℝ) ^ k)) →
      (∀ (c : ℕ → ℂ) (t : ℝ), (∀ q : ℕ, ‖c q‖ ≤ 1) → 1 / 2 ≤ t → t ≤ 5 / 2 →
        ‖compWErr1Core M N Q D H a t c β‖ ≤ B_err1) →
      (deltaComp α β M N Q a) ^ 2 ≤
        (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖ ^ 2) *
        (C * ((M / Q) * calEStar β N Q +
              Q * N ^ 2 * (Real.log (2 * x)) ^ κ +
              M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D +
              N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ *
                ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1))) +
         2 * M * B_err1)

abbrev CompDispersionNoErr1Prop : Prop :=
  ∀ (k r : ℕ), 1 ≤ k → 2 ≤ r →
    ∃ (C : ℝ) (κ : ℕ), 0 < C ∧
    ∀ (M N x Q D : ℝ) (a : ℤ) (α β : ℕ → ℂ),
      2 ≤ N → N ≤ M → M * N / 2 ≤ x → x ≤ 4 * M * N →
      1 ≤ Q → Q * x ^ ((1 : ℝ) / 10) ≤ M →
      1 ≤ D → D ^ (10 : ℕ) < N → D ^ (3 : ℕ) < Q →
      1 ≤ a.natAbs → (a.natAbs : ℝ) ≤ x / 12 →
      (∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖ ≤ ((m.divisors.card : ℝ) ^ k)) →
      (∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖β n‖ ≤ ((n.divisors.card : ℝ) ^ k)) →
      (deltaComp α β M N Q a) ^ 2 ≤
        (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖ ^ 2) *
        (C * ((M / Q) * calEStar β N Q +
              Q * N ^ 2 * (Real.log (2 * x)) ^ κ +
              M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D +
              N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ *
                ((4 * Q ^ 2 / M) ^ (r - 1))))

abbrev CompBranch1BoundProp : Prop :=
  ∀ (k : ℕ) (η : ℝ), 1 ≤ k → 0 < η →
    ∃ (C : ℝ) (E_D : ℕ), 0 < C ∧
    ∀ (M N x Q D : ℝ) (H : ℕ) (a : ℤ) (t : ℝ) (c β : ℕ → ℂ),
      2 ≤ N → N ≤ M → M * N / 2 ≤ x → x ≤ 4 * M * N →
      1 ≤ Q → Q ≤ x →
      1 ≤ D → D < N → D ^ (3 : ℕ) < Q →
      1 ≤ H → (H : ℝ) ≤ x ^ (2 : ℕ) →
      1 ≤ a.natAbs → (a.natAbs : ℝ) ≤ x / 12 →
      1 / 2 ≤ t → t ≤ 5 / 2 →
      (∀ q : ℕ, ‖c q‖ ≤ 1) →
      (∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖β n‖ ≤ ((n.divisors.card : ℝ) ^ k)) →
      ‖compWErr1Core M N Q D H a t c β‖ ≤
        C * (D ^ E_D) * (x ^ η) * (1 + (H : ℝ) * M / Q ^ 2) ^ ((7 : ℝ) / 2) *
        (N ^ 2 / Q) * Real.sqrt (H : ℝ) *
        ((((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((7 : ℝ) / 20)) * ((N * Q) ^ ((1 : ℝ) / 4)) +
         (((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((3 : ℝ) / 8)) * (((H : ℝ) * N * Q) ^ ((1 : ℝ) / 8)))

abbrev CompBranch2BoundProp : Prop :=
  ∀ (k : ℕ) (η : ℝ), 1 ≤ k → 0 < η →
    ∃ (C : ℝ) (E_D : ℕ), 0 < C ∧
    ∀ (M N x Q D : ℝ) (H : ℕ) (a : ℤ) (t : ℝ) (c β : ℕ → ℂ),
      2 ≤ N → N ≤ M → M * N / 2 ≤ x → x ≤ 4 * M * N →
      2 * N < Q → Q ≤ x →
      1 ≤ D → D < N → D ^ (3 : ℕ) < Q →
      1 ≤ H → 64 * D ^ (3 : ℕ) * (H : ℝ) * (2 * N) ^ 3 < Q →
      1 ≤ a.natAbs → (a.natAbs : ℝ) ≤ x / 12 →
      1 / 2 ≤ t → t ≤ 5 / 2 →
      (∀ q : ℕ, ‖c q‖ ≤ 1) →
      (∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖β n‖ ≤ ((n.divisors.card : ℝ) ^ k)) →
      ‖compWErr1Core M N Q D H a t c β‖ ≤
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

private lemma one_le_log_two_mul {N : ℝ} (hN2 : 2 ≤ N) : 1 ≤ Real.log (2 * N) := by
  have he : Real.exp 1 ≤ 2 * N := by
    have h := Real.exp_one_lt_d9
    linarith only [h, hN2]
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) he

private lemma beta_norm_le_log {N : ℝ} {β : ℕ → ℂ} (hN2 : 2 ≤ N)
    (hβ : IsAdmissibleBeta N β) :
    ∀ n : ℕ, ‖β n‖ ≤ Real.log (2 * N) := by
  have hlog1 : 1 ≤ Real.log (2 * N) := one_le_log_two_mul hN2
  intro n
  rcases hβ with ⟨N₁, N₂, hlo, h12, hhi, hval⟩ | ⟨N₁, N₂, hlo, h12, hhi, hval⟩
  · rw [hval n]
    split_ifs with hn
    · rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hn_le : (n : ℝ) ≤ 2 * N := by
        have h1 : n ≤ ⌊2 * N⌋₊ := (Finset.mem_Ioc.mp hn).2.trans hhi
        exact (by exact_mod_cast h1 : (n : ℝ) ≤ (⌊2 * N⌋₊ : ℝ)).trans
          (Nat.floor_le (by linarith only [hN2]))
      have hn_pos : 0 < (n : ℝ) := by
        have hfl : 2 ≤ ⌊N⌋₊ := Nat.le_floor (by exact_mod_cast hN2)
        have hgt : N₁ < n := (Finset.mem_Ioc.mp hn).1
        have : 1 ≤ n := by omega
        exact_mod_cast this
      exact (ArithmeticFunction.vonMangoldt_le_log).trans (Real.log_le_log hn_pos hn_le)
    · rw [norm_zero]; linarith only [hlog1]
  · rw [hval n]
    split_ifs
    · rw [norm_one]; exact hlog1
    · rw [norm_zero]; linarith only [hlog1]

private lemma beta_scaled_norm_le_tau_pow {k : ℕ} {N : ℝ} {β : ℕ → ℂ}
    (hN2 : 2 ≤ N) (hβ : IsAdmissibleBeta N β) :
    ∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
      ‖((1 / Real.log (2 * N) : ℝ) : ℂ) * β n‖ ≤ ((n.divisors.card : ℝ) ^ k) := by
  have hlog1 : 1 ≤ Real.log (2 * N) := one_le_log_two_mul hN2
  have hlog_pos : 0 < Real.log (2 * N) := by linarith only [hlog1]
  intro n hn
  have hnorm : ‖((1 / Real.log (2 * N) : ℝ) : ℂ) * β n‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc (1 / Real.log (2 * N)) * ‖β n‖
        ≤ (1 / Real.log (2 * N)) * Real.log (2 * N) :=
          mul_le_mul_of_nonneg_left (beta_norm_le_log hN2 hβ n) (by positivity)
      _ = 1 := one_div_mul_cancel hlog_pos.ne'
  have hn1 : 1 ≤ n := FouvryRadziwill.dyadic2_pos (by linarith only [hN2]) hn
  have htau1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := FouvryRadziwill.tau_pos hn1
  exact hnorm.trans (one_le_pow₀ htau1)

private lemma calEStar_nonneg (β : ℕ → ℂ) (N Q : ℝ) : 0 ≤ calEStar β N Q := by
  unfold calEStar
  refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
  exact sq_nonneg _

private lemma deltaComp_smul_beta {c : ℝ} (hc : 0 ≤ c) (α β : ℕ → ℂ) (M N Q : ℝ) (a : ℤ) :
    deltaComp α (fun n => ((c : ℝ) : ℂ) * β n) M N Q a = c * deltaComp α β M N Q a := by
  unfold deltaComp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have herr : errCompUnres α (fun n => ((c : ℝ) : ℂ) * β n) M N q a =
      ((c : ℝ) : ℂ) * errCompUnres α β M N q a := by
    unfold errCompUnres
    have hsum : ∀ (P : ℕ → ℕ → Prop) [∀ m, DecidablePred (P m)],
        (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
          ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n => P m n),
            α m * (((c : ℝ) : ℂ) * β n)) =
        ((c : ℝ) : ℂ) *
          (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
            ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n => P m n),
              α m * β n) := by
      intro P _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    rw [hsum (fun m n => (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)),
      hsum (fun m n => Nat.Coprime (m * n) q)]
    ring
  rw [herr, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]

private lemma calEStar_smul_beta_le {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (β : ℕ → ℂ) (N Q : ℝ) :
    calEStar (fun n => ((c : ℝ) : ℂ) * β n) N Q ≤ calEStar β N Q := by
  unfold calEStar
  refine Finset.sum_le_sum fun δ _ => Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun δ' _ => ?_
  have he : eStar (fun n => ((c : ℝ) : ℂ) * β n) N δ δ' v = ((c : ℝ) : ℂ) * eStar β N δ δ' v := by
    unfold eStar
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0, mul_pow]
  have hc2 : c ^ 2 ≤ 1 := by nlinarith only [hc0, hc1]
  calc c ^ 2 * ‖eStar β N δ δ' v‖ ^ 2
      ≤ 1 * ‖eStar β N δ δ' v‖ ^ 2 := mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)
    _ = ‖eStar β N δ δ' v‖ ^ 2 := one_mul _

private lemma comp_regime_basic_bounds {M N x Q ε : ℝ}
    (hreg : CompRegime M N x Q ε) (hε0 : 0 < ε) (_hε1 : ε < (1 : ℝ) / 10)
    (hx12 : 12 ≤ x) :
    Real.exp ((Real.log x) ^ ε) ≤ N ∧
    Q ≤ x ^ ((17 : ℝ) / 33) ∧
    Q ≤ x ∧
    M ≤ x ∧
    N ≤ x ∧
    Real.sqrt x / 2 ≤ M ∧
    Q ≤ 4 * M * x ^ (-((2 : ℝ) / 5)) := by
  rcases hreg with ⟨hN2, hNM, hMNx, hxMN, hQ1, hbr⟩
  have hx_pos : 0 < x := by linarith only [hx12]
  have hx1 : 1 ≤ x := by linarith only [hx12]
  have hN_pos : 0 < N := by linarith only [hN2]
  have hM_pos : 0 < M := by linarith only [hN2, hNM]
  have hQ_pos : 0 < Q := by linarith only [hQ1]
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

private lemma deltaComp_small_x {k : ℕ} {M N Q X0 : ℝ} {a : ℤ} {α β : ℕ → ℂ}
    (hN2 : 2 ≤ N) (hNM : N ≤ M)
    (hM_le : M ≤ X0) (hN_le : N ≤ X0) (hQ_le : Q ≤ X0) (hX0 : 12 ≤ X0)
    (hα : ∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖ ≤ ((m.divisors.card : ℝ) ^ k))
    (hβ : IsAdmissibleBeta N β) :
    deltaComp α β M N Q a ≤ 2 * (2 * X0 + 1) ^ (k + 4) := by
  have hM_nn : 0 ≤ M := by linarith only [hN2, hNM]
  have hX0_pos : 0 < X0 := by linarith only [hX0]
  have hcard_q : ((compSet Q a).card : ℝ) ≤ 2 * X0 + 1 := by
    have hsub : compSet Q a ⊆ Finset.Icc 0 ⌊2 * X0⌋₊ := fun q hq => by
      have hq1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le q, hq1.trans (Nat.floor_mono (by linarith only [hQ_le]))⟩
    have hc : (compSet Q a).card ≤ ⌊2 * X0⌋₊ + 1 := by
      simpa using Finset.card_le_card hsub
    have hf : (⌊2 * X0⌋₊ : ℝ) ≤ 2 * X0 := Nat.floor_le (by positivity)
    exact (by exact_mod_cast hc : ((compSet Q a).card : ℝ) ≤ (⌊2 * X0⌋₊ : ℝ) + 1).trans (by linarith only [hf])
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
  have hβ_le : ∀ n : ℕ, ‖β n‖ ≤ 2 * X0 + 1 := fun n => by
    have h1 := beta_norm_le_log hN2 hβ n
    have h2 : Real.log (2 * N) ≤ Real.log (2 * X0) :=
      Real.log_le_log (by linarith only [hN2]) (by linarith only [hN_le])
    have h3 : Real.log (2 * X0) ≤ 2 * X0 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    linarith only [h1, h2, h3]
  unfold deltaComp
  have hq_bound : ∀ q ∈ compSet Q a, ‖errCompUnres α β M N q a‖ ≤ 2 * (2 * X0 + 1) ^ (k + 3) := fun q hq => by
    have hq1 : 1 ≤ q := (Finset.mem_filter.mp hq).2.1
    have hφ_ge1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by
      have : 1 ≤ Nat.totient q := Nat.totient_pos.mpr (by omega)
      exact_mod_cast this
    unfold errCompUnres
    have hsum_bound : ∀ (P : ℕ → ℕ → Prop) [∀ m, DecidablePred (P m)],
        ‖∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
          ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n => P m n), α m * β n‖ ≤
          (2 * X0 + 1) ^ (k + 3) := by
      intro P _
      refine (norm_sum_le _ _).trans ?_
      have hm_each : ∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
          ‖∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n => P m n), α m * β n‖ ≤
            (2 * X0 + 1) ^ (k + 2) := fun m hm => by
        refine (norm_sum_le _ _).trans ?_
        have hn_each : ∀ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n => P m n),
            ‖α m * β n‖ ≤ (2 * X0 + 1) ^ (k + 1) := fun n _ => by
          rw [norm_mul, pow_succ]
          exact mul_le_mul (hα_le m hm) (hβ_le n) (norm_nonneg _) (by positivity)
        refine (Finset.sum_le_sum hn_each).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hc : (((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n => P m n)).card : ℝ) ≤ 2 * X0 + 1 :=
          (by exact_mod_cast Finset.card_filter_le _ _ : _ ≤ ((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).card : ℝ)).trans hcard_n
        calc (((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n => P m n)).card : ℝ) * (2 * X0 + 1) ^ (k + 1)
            ≤ (2 * X0 + 1) * (2 * X0 + 1) ^ (k + 1) := mul_le_mul_of_nonneg_right hc (by positivity)
          _ = (2 * X0 + 1) ^ (k + 2) := by ring
      refine (Finset.sum_le_sum hm_each).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      calc ((Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊).card : ℝ) * (2 * X0 + 1) ^ (k + 2)
          ≤ (2 * X0 + 1) * (2 * X0 + 1) ^ (k + 2) := mul_le_mul_of_nonneg_right hcard_m (by positivity)
        _ = (2 * X0 + 1) ^ (k + 3) := by ring
    have h1 := hsum_bound (fun m n => (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))
    have h2 := hsum_bound (fun m n => Nat.Coprime (m * n) q)
    have hφ_inv : ‖(((1 / (Nat.totient q : ℝ)) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ hφ_ge1 (by positivity)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have h2' : ‖(((1 / (Nat.totient q : ℝ)) : ℝ) : ℂ)‖ *
        ‖∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
          ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n => Nat.Coprime (m * n) q), α m * β n‖ ≤
        (2 * X0 + 1) ^ (k + 3) := by
      calc _ ≤ 1 * (2 * X0 + 1) ^ (k + 3) := mul_le_mul hφ_inv h2 (norm_nonneg _) zero_le_one
        _ = (2 * X0 + 1) ^ (k + 3) := one_mul _
    linarith only [h1, h2']
  refine (Finset.sum_le_sum hq_bound).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  calc ((compSet Q a).card : ℝ) * (2 * (2 * X0 + 1) ^ (k + 3))
      ≤ (2 * X0 + 1) * (2 * (2 * X0 + 1) ^ (k + 3)) := mul_le_mul_of_nonneg_right hcard_q (by positivity)
    _ = 2 * (2 * X0 + 1) ^ (k + 4) := by ring

private lemma comp_subcase2a_alg {M N x Q ε δ₀ : ℝ} {H : ℕ}
    (hN2 : 2 ≤ N) (hNM : N ≤ M) (_hMNx : M * N / 2 ≤ x) (hxMN : x ≤ 4 * M * N)
    (hQ1 : 1 ≤ Q) (hx12 : 12 ≤ x) (hε0 : 0 < ε) (hε1 : ε < (1 : ℝ) / 10)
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
  have hQ_pos : 0 < Q := by linarith only [hQ1]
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

private lemma comp_subcase2b_alg {M N x Q ε δ₀ : ℝ} {H : ℕ}
    (hN2 : 2 ≤ N) (hNM : N ≤ M) (hxMN : x ≤ 4 * M * N)
    (hQ1 : 1 ≤ Q) (hx12 : 12 ≤ x) (hε0 : 0 < ε) (hδ₀ : δ₀ = ε / 40)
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
  have hQ_pos : 0 < Q := by linarith only [hQ1]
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

private lemma comp_subcase2b_guards {M N x Q D C_D3 ε δ₀ : ℝ} {H : ℕ}
    (hN2 : 2 ≤ N) (hNM : N ≤ M) (hxMN : x ≤ 4 * M * N) (hQ1 : 1 ≤ Q)
    (hD1 : 1 ≤ D) (hCD3 : 0 < C_D3) (hD3_le : D ^ (3 : ℕ) ≤ C_D3 * x ^ ((1 : ℝ) / 24))
    (hx_num : (4096 : ℝ) ^ (6 : ℕ) < x) (hx_D : (16384 * C_D3) ^ (8 : ℕ) < x)
    (hε0 : 0 < ε) (hε1 : ε < (1 : ℝ) / 10) (hδ₀ : δ₀ = ε / 40)
    (hH_ub : (H : ℝ) ≤ 8 * Q ^ 2 * x ^ δ₀ / M)
    (hN_br2 : N ≤ x ^ (((7 : ℝ) / 90) - ε))
    (hQ_br2 : Q ≤ x ^ (((53 : ℝ) / 105) - ε))
    (hQ_lb : x ^ ((71 : ℝ) / 165) ≤ Q) :
    2 * N < Q ∧ 64 * D ^ (3 : ℕ) * (H : ℝ) * (2 * N) ^ 3 < Q := by
  have hx12 : 12 ≤ x := by
    have : (12 : ℝ) ≤ (4096 : ℝ) ^ (6 : ℕ) := by norm_num
    linarith only [this, hx_num]
  have hx_pos : 0 < x := by linarith only [hx12]
  have hx1 : 1 ≤ x := by linarith only [hx12]
  have hN_pos : 0 < N := by linarith only [hN2]
  have hM_pos : 0 < M := by linarith only [hN2, hNM]
  have hQ_pos : 0 < Q := by linarith only [hQ1]
  have hD_pos : 0 < D := by linarith only [hD1]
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
  have h64_lt_Q : 64 * D ^ (3 : ℕ) * (H : ℝ) * (2 * N) ^ 3 < Q := by
    have hstep1 : 64 * D ^ (3 : ℕ) * (H : ℝ) * (2 * N) ^ 3 ≤
        Q * (16384 * D ^ (3 : ℕ) * Q * N ^ 4 * x ^ δ₀ / x) := by
      have h1 : 64 * D ^ (3 : ℕ) * (H : ℝ) * (2 * N) ^ 3 ≤
          64 * D ^ (3 : ℕ) * (8 * Q ^ 2 * x ^ δ₀ / M) * (8 * N ^ 3) := by
        have h2N3 : (2 * N) ^ 3 = 8 * N ^ 3 := by ring
        rw [h2N3]; gcongr
      have h2 : 64 * D ^ (3 : ℕ) * (8 * Q ^ 2 * x ^ δ₀ / M) * (8 * N ^ 3) =
          Q * (4096 * D ^ (3 : ℕ) * Q * N ^ 4 * x ^ δ₀ / (M * N)) := by
        field_simp [hM_pos.ne', hN_pos.ne']; ring
      have h3 : 4096 * D ^ (3 : ℕ) * Q * N ^ 4 * x ^ δ₀ / (M * N) ≤
          16384 * D ^ (3 : ℕ) * Q * N ^ 4 * x ^ δ₀ / x := by
        calc 4096 * D ^ (3 : ℕ) * Q * N ^ 4 * x ^ δ₀ / (M * N)
            ≤ 4096 * D ^ (3 : ℕ) * Q * N ^ 4 * x ^ δ₀ / (x / 4) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hxMN])
          _ = 16384 * D ^ (3 : ℕ) * Q * N ^ 4 * x ^ δ₀ / x := by ring
      exact h1.trans (by rw [h2]; exact mul_le_mul_of_nonneg_left h3 hQ_pos.le)
    have hstep2 : 16384 * D ^ (3 : ℕ) * Q * N ^ 4 * x ^ δ₀ / x < 1 := by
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
      have h16384 : 16384 * C_D3 < x ^ ((1 : ℝ) / 8) := by
        have heq : 16384 * C_D3 = ((16384 * C_D3) ^ (8 : ℕ)) ^ ((1 : ℝ) / 8) := by
          rw [← Real.rpow_natCast (16384 * C_D3) 8, ← Real.rpow_mul (by positivity)]
          norm_num
        rw [heq]
        exact Real.rpow_lt_rpow (by positivity) hx_D (by norm_num)
      have hlt : (16384 * C_D3) * x ^ (-((1 : ℝ) / 8)) < 1 := by
        rw [Real.rpow_neg hx_pos.le]
        have hxp := Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 8)
        calc (16384 * C_D3) * (x ^ ((1 : ℝ) / 8))⁻¹ < x ^ ((1 : ℝ) / 8) * (x ^ ((1 : ℝ) / 8))⁻¹ :=
              mul_lt_mul_of_pos_right h16384 (inv_pos.mpr hxp)
          _ = 1 := mul_inv_cancel₀ hxp.ne'
      calc 16384 * D ^ (3 : ℕ) * Q * N ^ 4 * x ^ δ₀ / x
          = 16384 * D ^ (3 : ℕ) * (Q * N ^ 4 * x ^ δ₀ / x) := by ring
        _ ≤ 16384 * (C_D3 * x ^ ((1 : ℝ) / 24)) * x ^ (-((1 : ℝ) / 6)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hD3_le (by norm_num)) hnum (by positivity) (by positivity)
        _ = (16384 * C_D3) * (x ^ ((1 : ℝ) / 24) * x ^ (-((1 : ℝ) / 6))) := by ring
        _ = (16384 * C_D3) * x ^ (-((1 : ℝ) / 8)) := by rw [← Real.rpow_add hx_pos]; norm_num
        _ < 1 := hlt
    calc 64 * D ^ (3 : ℕ) * (H : ℝ) * (2 * N) ^ 3
        ≤ Q * (16384 * D ^ (3 : ℕ) * Q * N ^ 4 * x ^ δ₀ / x) := hstep1
      _ < Q * 1 := mul_lt_mul_of_pos_left hstep2 hQ_pos
      _ = Q := mul_one Q
  exact ⟨h2N_lt_Q, h64_lt_Q⟩

private lemma comp_disp_sum_mono {C1 C2 M N x Q D calE tail : ℝ} {κ1 κ2 : ℕ}
    (hC1 : C1 ≤ C2) (hC2 : 0 ≤ C2) (hM : 0 ≤ M) (_hN : 0 ≤ N) (hQ : 0 ≤ Q)
    (hcalE : 0 ≤ calE) (ht : 0 ≤ tail)
    (hlog : 1 ≤ Real.log (2 * x)) (hκ : κ1 ≤ κ2) :
    C1 * ((M / Q) * calE +
          Q * N ^ 2 * (Real.log (2 * x)) ^ κ1 +
          M * N ^ 2 * (Real.log (2 * x)) ^ κ1 / Real.sqrt D +
          N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ1 * tail) ≤
    C2 * ((M / Q) * calE +
          Q * N ^ 2 * (Real.log (2 * x)) ^ κ2 +
          M * N ^ 2 * (Real.log (2 * x)) ^ κ2 / Real.sqrt D +
          N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ2 * tail) := by
  have hl : (Real.log (2 * x)) ^ κ1 ≤ (Real.log (2 * x)) ^ κ2 := pow_le_pow_right₀ hlog hκ
  apply mul_le_mul hC1 _ (by positivity) hC2
  gcongr

private lemma comp_Q_x10_le_M {M x Q : ℝ}
    (hM_pos : 0 < M) (hx1024 : 1024 ≤ x) (hQM_rpow : Q ≤ 4 * M * x ^ (-((2 : ℝ) / 5))) :
    Q * x ^ ((1 : ℝ) / 10) ≤ M := by
  have hx_pos : 0 < x := by linarith only [hx1024]
  have h4x : 4 * x ^ (-((3 : ℝ) / 10)) ≤ 1 := by
    have h1 : (1024 : ℝ) ^ ((3 : ℝ) / 10) = 8 := by
      have h1024 : (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) := by norm_num
      rw [h1024, ← Real.rpow_natCast (2 : ℝ) 10, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have h2 : (4 : ℝ) ≤ x ^ ((3 : ℝ) / 10) := by
      have h8 : (8 : ℝ) ≤ x ^ ((3 : ℝ) / 10) := by
        rw [← h1]; exact Real.rpow_le_rpow (by norm_num) hx1024 (by norm_num)
      linarith only [h8]
    rw [Real.rpow_neg hx_pos.le]
    have hxp := Real.rpow_pos_of_pos hx_pos ((3 : ℝ) / 10)
    calc 4 * (x ^ ((3 : ℝ) / 10))⁻¹ ≤ x ^ ((3 : ℝ) / 10) * (x ^ ((3 : ℝ) / 10))⁻¹ :=
          mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hxp.le)
      _ = 1 := mul_inv_cancel₀ hxp.ne'
  calc Q * x ^ ((1 : ℝ) / 10)
      ≤ (4 * M * x ^ (-((2 : ℝ) / 5))) * x ^ ((1 : ℝ) / 10) :=
        mul_le_mul_of_nonneg_right hQM_rpow (Real.rpow_nonneg hx_pos.le _)
    _ = M * (4 * (x ^ (-((2 : ℝ) / 5)) * x ^ ((1 : ℝ) / 10))) := by ring
    _ = M * (4 * x ^ (-((3 : ℝ) / 10))) := by rw [← Real.rpow_add hx_pos]; norm_num
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left h4x hM_pos.le
    _ = M := mul_one M

private lemma comp_D3_lt_Q {N x Q ε B C_q : ℝ}
    (hN2 : 2 ≤ N) (hx12 : 12 ≤ x) (hε0 : 0 < ε) (hB : 0 ≤ B) (hCq : 0 < C_q)
    (hexp_N : Real.exp ((Real.log x) ^ ε) ≤ N)
    (hQ_gt : N ^ ((1 : ℝ) / 2) / (Real.log (4 * x)) ^ B < Q)
    (hCq_bound : (Real.log x) ^ B ≤ C_q * Real.exp ((1 : ℝ) / 5 * (Real.log x) ^ ε))
    (hx_Tq : Real.exp (max 1 (((20 : ℝ) / 3 * max 0 (Real.log (2 ^ B * C_q))) ^ (1 / ε))) < x) :
    (Real.exp ((Real.log x) ^ ε / 20)) ^ (3 : ℕ) < Q := by
  have hx_pos : 0 < x := by linarith only [hx12]
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith only [hx12])
  have hlog4x_pos : 0 < Real.log (4 * x) := Real.log_pos (by linarith only [hx12])
  set K_q : ℝ := 2 ^ B * C_q
  have hKq_pos : 0 < K_q := by dsimp [K_q]; positivity
  set T_q : ℝ := max 1 (((20 : ℝ) / 3 * max 0 (Real.log K_q)) ^ (1 / ε))
  have hTq_le : T_q ≤ Real.log x := by
    have h1 := Real.log_lt_log (Real.exp_pos T_q) hx_Tq
    rw [Real.log_exp] at h1
    exact h1.le
  have hKq_exp : K_q ≤ Real.exp ((3 : ℝ) / 20 * (Real.log x) ^ ε) := by
    have hpow : (20 : ℝ) / 3 * max 0 (Real.log K_q) ≤ (Real.log x) ^ ε := by
      have hbase_nn : 0 ≤ (20 : ℝ) / 3 * max 0 (Real.log K_q) := by positivity
      have h1 : ((20 : ℝ) / 3 * max 0 (Real.log K_q)) ^ (1 / ε) ≤ T_q := le_max_right _ _
      have h2 : ((20 : ℝ) / 3 * max 0 (Real.log K_q)) ^ (1 / ε) ≤ Real.log x := h1.trans hTq_le
      have h3 := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) h2 hε0.le
      rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel hε0.ne', Real.rpow_one] at h3
      exact h3
    have hlogK : Real.log K_q ≤ (3 : ℝ) / 20 * (Real.log x) ^ ε := by
      have hm : Real.log K_q ≤ max 0 (Real.log K_q) := le_max_right _ _
      linarith only [hm, hpow]
    calc K_q = Real.exp (Real.log K_q) := (Real.exp_log hKq_pos).symm
      _ ≤ Real.exp ((3 : ℝ) / 20 * (Real.log x) ^ ε) := Real.exp_le_exp.mpr hlogK
  have hlog4x_pow : (Real.log (4 * x)) ^ B ≤ Real.exp ((7 : ℝ) / 20 * (Real.log x) ^ ε) := by
    have h4x_le : Real.log (4 * x) ≤ 2 * Real.log x := by
      have h1 : 4 * x ≤ x ^ 2 := by nlinarith only [hx12]
      calc Real.log (4 * x) ≤ Real.log (x ^ 2) := Real.log_le_log (by positivity) h1
        _ = 2 * Real.log x := by rw [Real.log_pow]; norm_num
    calc (Real.log (4 * x)) ^ B
        ≤ (2 * Real.log x) ^ B := Real.rpow_le_rpow hlog4x_pos.le h4x_le hB
      _ = 2 ^ B * (Real.log x) ^ B := Real.mul_rpow (by norm_num) hlogx_pos.le
      _ ≤ 2 ^ B * (C_q * Real.exp ((1 : ℝ) / 5 * (Real.log x) ^ ε)) :=
          mul_le_mul_of_nonneg_left hCq_bound (by positivity)
      _ = K_q * Real.exp ((1 : ℝ) / 5 * (Real.log x) ^ ε) := by dsimp [K_q]; ring
      _ ≤ Real.exp ((3 : ℝ) / 20 * (Real.log x) ^ ε) * Real.exp ((1 : ℝ) / 5 * (Real.log x) ^ ε) :=
          mul_le_mul_of_nonneg_right hKq_exp (Real.exp_nonneg _)
      _ = Real.exp ((7 : ℝ) / 20 * (Real.log x) ^ ε) := by
          rw [← Real.exp_add]; congr 1; ring
  have hN_half : Real.exp ((1 : ℝ) / 2 * (Real.log x) ^ ε) ≤ N ^ ((1 : ℝ) / 2) := by
    have h1 := Real.rpow_le_rpow (Real.exp_nonneg _) hexp_N (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h2 : (Real.exp ((Real.log x) ^ ε)) ^ ((1 : ℝ) / 2) =
        Real.exp ((1 : ℝ) / 2 * (Real.log x) ^ ε) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; ring
    rwa [h2] at h1
  have hD3_le : (Real.exp ((Real.log x) ^ ε / 20)) ^ (3 : ℕ) ≤
      N ^ ((1 : ℝ) / 2) / (Real.log (4 * x)) ^ B := by
    have hD3_eq : (Real.exp ((Real.log x) ^ ε / 20)) ^ (3 : ℕ) =
        Real.exp ((1 : ℝ) / 2 * (Real.log x) ^ ε) / Real.exp ((7 : ℝ) / 20 * (Real.log x) ^ ε) := by
      rw [← Real.exp_nat_mul, ← Real.exp_sub]; congr 1; push_cast; ring
    rw [hD3_eq]
    exact div_le_div₀ (Real.rpow_nonneg (by linarith only [hN2]) _) hN_half
      (Real.rpow_pos_of_pos hlog4x_pos B) hlog4x_pow
  exact lt_of_le_of_lt hD3_le hQ_gt

private lemma comp_H_le_x2 {M x Q δ₀ : ℝ} {H : ℕ}
    (hQ1 : 1 ≤ Q) (hx16 : 16 ≤ x) (hε1 : δ₀ < (1 : ℝ) / 400)
    (hQ17 : Q ≤ x ^ ((17 : ℝ) / 33)) (hsqrt_M : Real.sqrt x / 2 ≤ M)
    (hH_ub : (H : ℝ) ≤ 8 * Q ^ 2 * x ^ δ₀ / M) :
    (H : ℝ) ≤ x ^ (2 : ℕ) := by
  have hx_pos : 0 < x := by linarith only [hx16]
  have hx1 : 1 ≤ x := by linarith only [hx16]
  have hQ_pos : 0 < Q := by linarith only [hQ1]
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
    have hexp : (34 : ℝ) / 33 + δ₀ - (1 : ℝ) / 2 ≤ 1 := by linarith only [hε1]
    calc 16 * x ^ ((34 : ℝ) / 33 + δ₀ - (1 : ℝ) / 2)
        ≤ x * x ^ (1 : ℝ) := mul_le_mul hx16 (Real.rpow_le_rpow_of_exponent_le hx1 hexp)
          (by positivity) hx_pos.le
      _ = x ^ (2 : ℕ) := by rw [Real.rpow_one]; ring
  exact hH_ub.trans (h1.trans h2)

private lemma comp_disp_terms_bound {M N x Q D C_E calE tail ε : ℝ} {κ κ_E : ℕ}
    (hN2 : 2 ≤ N) (hNM : N ≤ M) (hQ1 : 1 ≤ Q) (hx12 : 12 ≤ x)
    (hε1 : ε < (1 : ℝ) / 10) (hCE_pos : 0 < C_E)
    (hQ_le_x : Q ≤ x) (hN_le_x : N ≤ x)
    (hexp_N : Real.exp ((Real.log x) ^ ε) ≤ N)
    (hQM_rpow : Q ≤ 4 * M * x ^ (-((2 : ℝ) / 5)))
    (hD_eq : D = Real.exp ((Real.log x) ^ ε / 20))
    (hκE_le : κ_E ≤ κ)
    (hcalE_le : calE ≤ C_E * Q * N ^ ((3 : ℝ) / 2) * (Real.log (4 * Q * N)) ^ κ_E)
    (htail_nn : 0 ≤ tail) (htail_le : tail ≤ x ^ (-(5 : ℝ))) :
    (M / Q) * calE +
    Q * N ^ 2 * (Real.log (2 * x)) ^ κ +
    M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D +
    N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ * tail ≤
    (M * N ^ 2) * (3 : ℝ) ^ κ * (Real.log x) ^ κ *
      ((C_E + 1) * Real.exp (-((Real.log x) ^ ε / 40)) + 8 * x ^ (-((1 : ℝ) / 20) * ε)) := by
  have hx_pos : 0 < x := by linarith only [hx12]
  have hx1 : 1 ≤ x := by linarith only [hx12]
  have hx2 : 2 ≤ x := by linarith only [hx12]
  have hN_pos : 0 < N := by linarith only [hN2]
  have hM_pos : 0 < M := by linarith only [hN2, hNM]
  have hQ_pos : 0 < Q := by linarith only [hQ1]
  have hlogx_ge1 : 1 ≤ Real.log x := by
    have h2 : Real.exp 1 ≤ 12 := by have := Real.exp_one_lt_d9; linarith only [this]
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (h2.trans hx12)
  have hlog2x_le : Real.log (2 * x) ≤ 3 * Real.log x := by
    rw [Real.log_mul (by norm_num) hx_pos.ne']
    have hlog2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
    linarith only [hlog2, hlogx_ge1]
  have hlog4QN_le : Real.log (4 * Q * N) ≤ 3 * Real.log x := by
    have h4QN : 4 * Q * N ≤ x ^ 3 := by
      have h1 : Q * N ≤ x * x := mul_le_mul hQ_le_x hN_le_x hN_pos.le hx_pos.le
      nlinarith only [h1, hx12, hx_pos]
    calc Real.log (4 * Q * N) ≤ Real.log (x ^ 3) := Real.log_le_log (by positivity) h4QN
      _ = 3 * Real.log x := by rw [Real.log_pow]; norm_num
  have hlog2x_nn : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith only [hx12])
  have hlog4QN_nn : 0 ≤ Real.log (4 * Q * N) := Real.log_nonneg (by nlinarith only [hQ1, hN2])
  have hlog2x_pow : (Real.log (2 * x)) ^ κ ≤ (3 : ℝ) ^ κ * (Real.log x) ^ κ := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hlog2x_nn hlog2x_le κ
  have hlog4QN_pow : (Real.log (4 * Q * N)) ^ κ_E ≤ (3 : ℝ) ^ κ * (Real.log x) ^ κ := by
    have h1 : (Real.log (4 * Q * N)) ^ κ_E ≤ (3 * Real.log x) ^ κ_E :=
      pow_le_pow_left₀ hlog4QN_nn hlog4QN_le κ_E
    have h2 : (3 * Real.log x) ^ κ_E ≤ (3 * Real.log x) ^ κ :=
      pow_le_pow_right₀ (by linarith only [hlogx_ge1]) hκE_le
    calc (Real.log (4 * Q * N)) ^ κ_E
        ≤ (3 * Real.log x) ^ κ_E := h1
      _ ≤ (3 * Real.log x) ^ κ := h2
      _ = (3 : ℝ) ^ κ * (Real.log x) ^ κ := mul_pow _ _ _
  have hsqrtN_inv : 1 / Real.sqrt N ≤ Real.exp (-((Real.log x) ^ ε / 40)) := by
    have h1 : Real.exp ((Real.log x) ^ ε / 40) ≤ Real.exp ((Real.log x) ^ ε / 2) := by
      have hl_nn : 0 ≤ (Real.log x) ^ ε := by positivity
      exact Real.exp_le_exp.mpr (by linarith only [hl_nn])
    have h2 : Real.exp ((Real.log x) ^ ε / 2) ≤ Real.sqrt N := by
      rw [Real.exp_half]
      exact Real.sqrt_le_sqrt hexp_N
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) (h1.trans h2)
  have hsqrtD_inv : 1 / Real.sqrt D = Real.exp (-((Real.log x) ^ ε / 40)) := by
    rw [hD_eq, ← Real.exp_half, Real.exp_neg, one_div]
    congr 2; ring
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
  have hT1 : (M / Q) * calE ≤
      (M * N ^ 2) * (3 : ℝ) ^ κ * (Real.log x) ^ κ * (C_E * Real.exp (-((Real.log x) ^ ε / 40))) := by
    have hN32 : N ^ ((3 : ℝ) / 2) = N ^ 2 * (1 / Real.sqrt N) := by
      rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hN_pos.le,
        ← Real.rpow_natCast N 2, ← Real.rpow_add hN_pos]
      push_cast; norm_num
    calc (M / Q) * calE
        ≤ (M / Q) * (C_E * Q * N ^ ((3 : ℝ) / 2) * (Real.log (4 * Q * N)) ^ κ_E) :=
          mul_le_mul_of_nonneg_left hcalE_le (by positivity)
      _ = C_E * (M * N ^ 2) * (1 / Real.sqrt N) * (Real.log (4 * Q * N)) ^ κ_E := by
          rw [hN32]; field_simp [hQ_pos.ne']
      _ ≤ C_E * (M * N ^ 2) * Real.exp (-((Real.log x) ^ ε / 40)) * ((3 : ℝ) ^ κ * (Real.log x) ^ κ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsqrtN_inv (by positivity))
            hlog4QN_pow (pow_nonneg hlog4QN_nn _) (by positivity)
      _ = (M * N ^ 2) * (3 : ℝ) ^ κ * (Real.log x) ^ κ * (C_E * Real.exp (-((Real.log x) ^ ε / 40))) := by ring
  have hT234 :
      Q * N ^ 2 * (Real.log (2 * x)) ^ κ +
      M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D +
      N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ * tail ≤
      (M * N ^ 2) * (3 : ℝ) ^ κ * (Real.log x) ^ κ *
        (Real.exp (-((Real.log x) ^ ε / 40)) + 8 * x ^ (-((1 : ℝ) / 20) * ε)) := by
    have hfac :
        Q * N ^ 2 * (Real.log (2 * x)) ^ κ +
        M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D +
        N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ * tail =
        (M * N ^ 2) * (Q / M + 1 / Real.sqrt D + Q ^ 2 / M * tail) * (Real.log (2 * x)) ^ κ := by
      have hD_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr (by rw [hD_eq]; exact Real.exp_pos _)
      field_simp [hM_pos.ne', hD_pos.ne']
    rw [hfac]
    have hinner : Q / M + 1 / Real.sqrt D + Q ^ 2 / M * tail ≤
        Real.exp (-((Real.log x) ^ ε / 40)) + 8 * x ^ (-((1 : ℝ) / 20) * ε) := by
      linarith only [hQM_le, hsqrtD_inv, htail_ratio]
    calc (M * N ^ 2) * (Q / M + 1 / Real.sqrt D + Q ^ 2 / M * tail) * (Real.log (2 * x)) ^ κ
        ≤ (M * N ^ 2) * (Real.exp (-((Real.log x) ^ ε / 40)) + 8 * x ^ (-((1 : ℝ) / 20) * ε)) *
            ((3 : ℝ) ^ κ * (Real.log x) ^ κ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hinner (by positivity)) hlog2x_pow (pow_nonneg hlog2x_nn _) (by positivity)
      _ = (M * N ^ 2) * (3 : ℝ) ^ κ * (Real.log x) ^ κ *
            (Real.exp (-((Real.log x) ^ ε / 40)) + 8 * x ^ (-((1 : ℝ) / 20) * ε)) := by ring
  linarith only [hT1, hT234]

private lemma comp_finish_sq {k κ : ℕ} {M N x ε A C_tau C_d C_E C_exp C_pow E_max E_extra S_α val : ℝ}
    (hx12 : 12 ≤ x) (hM_pos : 0 < M) (hN_pos : 0 < N) (hMNx : M * N / 2 ≤ x)
    (hCtau : 0 < C_tau) (hCd : 0 < C_d) (hCE : 0 < C_E)
    (hEmax : 0 ≤ E_max) (hE_nn : 0 ≤ E_extra) (hE_le : E_extra ≤ E_max)
    (hα_l2 : S_α ≤ 2 * C_tau * (2 : ℝ) ^ (2 ^ (2 * k)) * M * (Real.log x) ^ (2 ^ (2 * k)))
    (hlog_exp_inv : (Real.log x) ^ (κ + 2 ^ (2 * k)) * Real.exp (-((Real.log x) ^ ε / 40)) ≤
      C_exp / (Real.log x) ^ (2 * (A + 1)))
    (hlog_pow_inv : (Real.log x) ^ (κ + 2 ^ (2 * k)) * x ^ (-((1 : ℝ) / 20) * ε) ≤
      C_pow / (Real.log x) ^ (2 * (A + 1)))
    (hmain : val ≤ S_α *
      (C_d * ((M * N ^ 2) * (3 : ℝ) ^ κ * (Real.log x) ^ κ *
        ((C_E + 1) * Real.exp (-((Real.log x) ^ ε / 40)) + 8 * x ^ (-((1 : ℝ) / 20) * ε))) +
       E_extra * (M * N ^ 2) * x ^ (-((1 : ℝ) / 20) * ε))) :
    val ≤ (8 * C_tau * ((2 : ℝ) ^ (2 ^ (2 * k)) * (3 : ℝ) ^ κ) *
      (C_d * ((C_E + 1) * C_exp + 8 * C_pow) + E_max * C_pow)) *
      (x ^ 2 / (Real.log x) ^ (2 * (A + 1))) := by
  have hx_pos : 0 < x := by linarith only [hx12]
  have hlogx_ge1 : 1 ≤ Real.log x := by
    have h2 : Real.exp 1 ≤ 12 := by have := Real.exp_one_lt_d9; linarith only [this]
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (h2.trans hx12)
  have hMN2 : M * (M * N ^ 2) ≤ 4 * x ^ 2 := by
    have h1 : M * N ≤ 2 * x := by linarith only [hMNx]
    calc M * (M * N ^ 2) = (M * N) ^ 2 := by ring
      _ ≤ (2 * x) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = 4 * x ^ 2 := by ring
  have h3κ : (1 : ℝ) ≤ (3 : ℝ) ^ κ := one_le_pow₀ (by norm_num)
  have hlogκ1 : (1 : ℝ) ≤ (Real.log x) ^ κ := one_le_pow₀ hlogx_ge1
  have hinner_le :
      C_d * ((M * N ^ 2) * (3 : ℝ) ^ κ * (Real.log x) ^ κ *
        ((C_E + 1) * Real.exp (-((Real.log x) ^ ε / 40)) + 8 * x ^ (-((1 : ℝ) / 20) * ε))) +
      E_extra * (M * N ^ 2) * x ^ (-((1 : ℝ) / 20) * ε) ≤
      (M * N ^ 2) * (3 : ℝ) ^ κ * (Real.log x) ^ κ *
        (C_d * (C_E + 1) * Real.exp (-((Real.log x) ^ ε / 40)) +
         (C_d * 8 + E_max) * x ^ (-((1 : ℝ) / 20) * ε)) := by
    have h1 : E_extra * (M * N ^ 2) * x ^ (-((1 : ℝ) / 20) * ε) ≤
        E_max * (M * N ^ 2) * (3 : ℝ) ^ κ * (Real.log x) ^ κ * x ^ (-((1 : ℝ) / 20) * ε) := by
      have hmul1 : (1 : ℝ) ≤ (3 : ℝ) ^ κ * (Real.log x) ^ κ := one_le_mul_of_one_le_of_one_le h3κ hlogκ1
      calc E_extra * (M * N ^ 2) * x ^ (-((1 : ℝ) / 20) * ε)
          ≤ E_max * (M * N ^ 2) * x ^ (-((1 : ℝ) / 20) * ε) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE_le (by positivity)) (by positivity)
        _ = E_max * (M * N ^ 2) * 1 * x ^ (-((1 : ℝ) / 20) * ε) := by ring
        _ ≤ E_max * (M * N ^ 2) * ((3 : ℝ) ^ κ * (Real.log x) ^ κ) * x ^ (-((1 : ℝ) / 20) * ε) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul1 (by positivity)) (by positivity)
        _ = _ := by ring
    linarith only [h1]
  refine hmain.trans ?_
  have hprod := mul_le_mul hα_l2 hinner_le (by positivity) (by positivity)
  refine hprod.trans ?_
  have hpow_comb : (Real.log x) ^ (2 ^ (2 * k)) * (Real.log x) ^ κ = (Real.log x) ^ (κ + 2 ^ (2 * k)) := by
    rw [← pow_add, add_comm]
  have hrearr :
      2 * C_tau * (2 : ℝ) ^ (2 ^ (2 * k)) * M * (Real.log x) ^ (2 ^ (2 * k)) *
        ((M * N ^ 2) * (3 : ℝ) ^ κ * (Real.log x) ^ κ *
          (C_d * (C_E + 1) * Real.exp (-((Real.log x) ^ ε / 40)) +
           (C_d * 8 + E_max) * x ^ (-((1 : ℝ) / 20) * ε))) =
      2 * C_tau * ((2 : ℝ) ^ (2 ^ (2 * k)) * (3 : ℝ) ^ κ) * (M * (M * N ^ 2)) *
        (C_d * (C_E + 1) * ((Real.log x) ^ (κ + 2 ^ (2 * k)) * Real.exp (-((Real.log x) ^ ε / 40))) +
         (C_d * 8 + E_max) * ((Real.log x) ^ (κ + 2 ^ (2 * k)) * x ^ (-((1 : ℝ) / 20) * ε))) := by
    rw [← hpow_comb]; ring
  rw [hrearr]
  have hbr_le :
      C_d * (C_E + 1) * ((Real.log x) ^ (κ + 2 ^ (2 * k)) * Real.exp (-((Real.log x) ^ ε / 40))) +
      (C_d * 8 + E_max) * ((Real.log x) ^ (κ + 2 ^ (2 * k)) * x ^ (-((1 : ℝ) / 20) * ε)) ≤
      (C_d * ((C_E + 1) * C_exp + 8 * C_pow) + E_max * C_pow) / (Real.log x) ^ (2 * (A + 1)) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_exp_inv (show 0 ≤ C_d * (C_E + 1) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hlog_pow_inv (show 0 ≤ C_d * 8 + E_max by positivity)
    have hsum := add_le_add h1 h2
    calc _ ≤ C_d * (C_E + 1) * (C_exp / (Real.log x) ^ (2 * (A + 1))) +
            (C_d * 8 + E_max) * (C_pow / (Real.log x) ^ (2 * (A + 1))) := hsum
      _ = (C_d * ((C_E + 1) * C_exp + 8 * C_pow) + E_max * C_pow) / (Real.log x) ^ (2 * (A + 1)) := by ring
  calc 2 * C_tau * ((2 : ℝ) ^ (2 ^ (2 * k)) * (3 : ℝ) ^ κ) * (M * (M * N ^ 2)) * _
      ≤ 2 * C_tau * ((2 : ℝ) ^ (2 ^ (2 * k)) * (3 : ℝ) ^ κ) * (4 * x ^ 2) *
          ((C_d * ((C_E + 1) * C_exp + 8 * C_pow) + E_max * C_pow) / (Real.log x) ^ (2 * (A + 1))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hMN2 (by positivity)) hbr_le (by positivity) (by positivity)
    _ = (8 * C_tau * ((2 : ℝ) ^ (2 ^ (2 * k)) * (3 : ℝ) ^ κ) *
          (C_d * ((C_E + 1) * C_exp + 8 * C_pow) + E_max * C_pow)) *
          (x ^ 2 / (Real.log x) ^ (2 * (A + 1))) := by ring

theorem comp_unres_bound_of_parts
    (hSmallQ : SmallQBoundProp)
    (hCalE : CalEStarBoundProp)
    (hDisp : CompDispersionBoundProp)
    (hDispNoErr1 : CompDispersionNoErr1Prop)
    (hB1 : CompBranch1BoundProp)
    (hB2 : CompBranch2BoundProp) :
    CompUnresBoundProp := by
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
  obtain ⟨C_s, κ_s, hCs_pos, hSQ⟩ := hSmallQ k hk
  obtain ⟨C_E, κ_E, hCE_pos, hCE⟩ := hCalE
  obtain ⟨C_d1, κ₁, hCd1_pos, hD1⟩ := hDisp k r hk hr2
  obtain ⟨C_d0, κ₀, hCd0_pos, hD0⟩ := hDispNoErr1 k r hk hr2
  obtain ⟨C_b1, E₁, hCb1_pos, hBr1⟩ := hB1 k δ₀ hk hδ₀_pos
  obtain ⟨C_b2, E₂, hCb2_pos, hBr2⟩ := hB2 k δ₀ hk hδ₀_pos
  obtain ⟨C_tau, hCtau_pos, hTau⟩ := FouvryRadziwill.sum_tau_pow_le (2 * k)
  have hε_lt1 : ε < 1 := by linarith only [hε1]
  obtain ⟨C_E1, hCE1_pos, hE1⟩ := FouvryRadziwill.exp_log_rpow_le_const_mul_rpow hε0 hε_lt1
    (show (0 : ℝ) ≤ (E₁ : ℝ) / 20 by positivity) hδ₀_pos
  obtain ⟨C_E2, hCE2_pos, hE2⟩ := FouvryRadziwill.exp_log_rpow_le_const_mul_rpow hε0 hε_lt1
    (show (0 : ℝ) ≤ (E₂ : ℝ) / 20 by positivity) hδ₀_pos
  obtain ⟨C_D3, hCD3_pos, hD3_exp⟩ := FouvryRadziwill.exp_log_rpow_le_const_mul_rpow hε0 hε_lt1
    (show (0 : ℝ) ≤ (3 : ℝ) / 20 by norm_num) (show (0 : ℝ) < (1 : ℝ) / 24 by norm_num)
  set B_s : ℝ := A + (κ_s : ℝ)
  have hBs_nn : 0 ≤ B_s := by dsimp [B_s]; positivity
  obtain ⟨C_q, hCq_pos, hQ_log⟩ := FouvryRadziwill.log_pow_le_const_mul_exp_log_rpow hε0
    (show (0 : ℝ) < (1 : ℝ) / 5 by norm_num) hBs_nn
  set κ : ℕ := max (max κ₁ κ₀) κ_E
  set B_tot : ℝ := 2 * (A + 1) + ((κ + 2 ^ (2 * k) : ℕ) : ℝ)
  have hBtot_nn : 0 ≤ B_tot := by dsimp [B_tot]; positivity
  obtain ⟨C_exp, hCexp_pos, hExp_log⟩ := FouvryRadziwill.log_pow_le_const_mul_exp_log_rpow hε0
    (show (0 : ℝ) < (1 : ℝ) / 40 by norm_num) hBtot_nn
  obtain ⟨C_pow, hCpow_pos, hPow_log⟩ := log_pow_le_rpow_const hBtot_nn
    (show (0 : ℝ) < (1 : ℝ) / 20 * ε by positivity)
  set T_q : ℝ := max 1 (((20 : ℝ) / 3 * max 0 (Real.log (2 ^ B_s * C_q))) ^ (1 / ε))
  set X0 : ℝ := max ((4096 : ℝ) ^ (6 : ℕ)) (max (Real.exp T_q) ((16384 * C_D3) ^ (8 : ℕ)))
  have hX0_ge_num : (4096 : ℝ) ^ (6 : ℕ) ≤ X0 := le_max_left _ _
  have hX0_ge12 : (12 : ℝ) ≤ X0 := by
    have : (12 : ℝ) ≤ (4096 : ℝ) ^ (6 : ℕ) := by norm_num
    exact this.trans hX0_ge_num
  set C_d : ℝ := max C_d1 C_d0
  have hCd_pos : 0 < C_d := lt_of_lt_of_le hCd1_pos (le_max_left _ _)
  set E_max : ℝ := 300000 * C_b1 * C_E1 + 400 * C_b2 * C_E2
  set C_log : ℝ := (2 : ℝ) ^ (2 ^ (2 * k)) * (3 : ℝ) ^ κ
  set C_base : ℝ := C_d * ((C_E + 1) * C_exp + 8 * C_pow) + E_max * C_pow
  set C_big' : ℝ := Real.sqrt (8 * C_tau * C_log * C_base)
  set C_small : ℝ := 2 * (2 * X0 + 1) ^ (k + 4) * (Real.log X0) ^ A / 12
  set C_fin : ℝ := max (max (2 * C_big') (2 * C_s)) (max C_small 1)
  refine ⟨C_fin, by dsimp [C_fin]; positivity, ?_⟩
  intro M N x Q a α β hreg ha1 hax hα hβ
  have hx12 : 12 ≤ x := by
    have ha_r : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast ha1
    linarith only [ha_r, hax]
  have hx_pos : 0 < x := by linarith only [hx12]
  have hx1 : 1 ≤ x := by linarith only [hx12]
  have hx2 : 2 ≤ x := by linarith only [hx12]
  have hlogx_ge1 : 1 ≤ Real.log x := by
    have h2 : Real.exp 1 ≤ 12 := by have := Real.exp_one_lt_d9; linarith only [this]
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (h2.trans hx12)
  have hlogx_pos : 0 < Real.log x := by linarith only [hlogx_ge1]
  obtain ⟨hexp_N, hQ17, hQ_le_x, hM_le_x, hN_le_x, hsqrt_M, hQM_rpow⟩ :=
    comp_regime_basic_bounds hreg hε0 hε1 hx12
  by_cases hx_small : x ≤ X0
  · have htriv := deltaComp_small_x (a := a) hreg.1 hreg.2.1
      (hM_le_x.trans hx_small) (hN_le_x.trans hx_small)
      (hQ_le_x.trans hx_small) hX0_ge12 hα hβ
    have hlog_le : (Real.log x) ^ A ≤ (Real.log X0) ^ A :=
      Real.rpow_le_rpow hlogx_pos.le (Real.log_le_log hx_pos hx_small) hA.le
    have hlogX0_pos : 0 < Real.log X0 := lt_of_lt_of_le hlogx_pos (Real.log_le_log hx_pos hx_small)
    have hC_ge : C_small ≤ C_fin := (le_max_left _ _).trans (le_max_right _ _)
    calc deltaComp α β M N Q a
        ≤ 2 * (2 * X0 + 1) ^ (k + 4) := htriv
      _ = C_small * 12 / (Real.log X0) ^ A := by
          dsimp [C_small]; field_simp [(Real.rpow_pos_of_pos hlogX0_pos A).ne']
      _ ≤ C_small * x / (Real.log x) ^ A := by
          have h1 : C_small * 12 ≤ C_small * x :=
            mul_le_mul_of_nonneg_left hx12 (by dsimp [C_small]; positivity)
          exact div_le_div₀ (by dsimp [C_small]; positivity) h1
            (Real.rpow_pos_of_pos hlogx_pos A) hlog_le
      _ ≤ C_fin * x / (Real.log x) ^ A :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge hx_pos.le)
            (Real.rpow_nonneg hlogx_pos.le A)
  · push Not at hx_small
    rcases hreg with ⟨hN2, hNM, hMNx, hxMN, hQ1, hbr⟩
    have hN_pos : 0 < N := by linarith only [hN2]
    have hM_pos : 0 < M := by linarith only [hN2, hNM]
    have hQ_pos : 0 < Q := by linarith only [hQ1]
    have hlog4x_ge1 : 1 ≤ Real.log (4 * x) :=
      hlogx_ge1.trans (Real.log_le_log hx_pos (by linarith only [hx12]))
    have hlog4x_pos : 0 < Real.log (4 * x) := by linarith only [hlog4x_ge1]
    by_cases hQ_tiny : Q ≤ N ^ ((1 : ℝ) / 2) / (Real.log (4 * x)) ^ B_s
    · have hQ_le_sqrtN : Q ≤ N ^ ((1 : ℝ) / 2) := by
        have hden : 1 ≤ (Real.log (4 * x)) ^ B_s := Real.one_le_rpow hlog4x_ge1 hBs_nn
        exact hQ_tiny.trans (div_le_self (Real.rpow_nonneg hN_pos.le _) hden)
      have hsq := hSQ M N x Q a α β hN2 hNM hMNx hxMN hQ1 hQ_le_sqrtN ha1 hα hβ
      have hN_eq : N ^ ((1 : ℝ) / 2) * Real.sqrt N = N := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN_pos]; norm_num
      have hlog_cancel : (Real.log (4 * x)) ^ κ_s / (Real.log (4 * x)) ^ B_s =
          1 / (Real.log (4 * x)) ^ A := by
        dsimp [B_s]
        rw [Real.rpow_add hlog4x_pos, Real.rpow_natCast]
        field_simp [(Real.rpow_pos_of_pos hlog4x_pos A).ne', (pow_pos hlog4x_pos κ_s).ne']
      have hlog_mono : (Real.log x) ^ A ≤ (Real.log (4 * x)) ^ A :=
        Real.rpow_le_rpow hlogx_pos.le (Real.log_le_log hx_pos (by linarith only [hx12])) hA.le
      have hC_ge : 2 * C_s ≤ C_fin := (le_max_right _ _).trans (le_max_left _ _)
      calc deltaComp α β M N Q a
          ≤ C_s * M * Q * Real.sqrt N * (Real.log (4 * x)) ^ κ_s := hsq
        _ ≤ C_s * M * (N ^ ((1 : ℝ) / 2) / (Real.log (4 * x)) ^ B_s) *
              Real.sqrt N * (Real.log (4 * x)) ^ κ_s := by gcongr
        _ = C_s * (M * (N ^ ((1 : ℝ) / 2) * Real.sqrt N)) *
              ((Real.log (4 * x)) ^ κ_s / (Real.log (4 * x)) ^ B_s) := by ring
        _ = C_s * (M * N) / (Real.log (4 * x)) ^ A := by rw [hN_eq, hlog_cancel]; ring
        _ ≤ C_s * (2 * x) / (Real.log x) ^ A :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left (by linarith only [hMNx]) hCs_pos.le)
              (Real.rpow_pos_of_pos hlogx_pos A) hlog_mono
        _ = (2 * C_s) * x / (Real.log x) ^ A := by ring
        _ ≤ C_fin * x / (Real.log x) ^ A :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge hx_pos.le)
              (Real.rpow_nonneg hlogx_pos.le A)
    · push Not at hQ_tiny
      have hx_num : (4096 : ℝ) ^ (6 : ℕ) < x := lt_of_le_of_lt hX0_ge_num hx_small
      have hx_Tq : Real.exp T_q < x :=
        lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hx_small
      have hx_D : (16384 * C_D3) ^ (8 : ℕ) < x :=
        lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hx_small
      have hx1024 : (1024 : ℝ) ≤ x := by
        have : (1024 : ℝ) ≤ (4096 : ℝ) ^ (6 : ℕ) := by norm_num
        linarith only [this, hx_num]
      have hx16 : (16 : ℝ) ≤ x := by linarith only [hx1024]
      have hQ_x10_M : Q * x ^ ((1 : ℝ) / 10) ≤ M := comp_Q_x10_le_M hM_pos hx1024 hQM_rpow
      -- Set D = exp((log x)^ε / 20)
      set D : ℝ := Real.exp ((Real.log x) ^ ε / 20)
      have hD_ge1 : 1 ≤ D := Real.one_le_exp (by positivity)
      have hD10_lt_N : D ^ (10 : ℕ) < N := by
        have hl_pos : 0 < (Real.log x) ^ ε := Real.rpow_pos_of_pos hlogx_pos ε
        have h1 : D ^ (10 : ℕ) = Real.exp ((Real.log x) ^ ε / 2) := by
          dsimp [D]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [h1]
        exact lt_of_lt_of_le (Real.exp_lt_exp.mpr (by linarith only [hl_pos])) hexp_N
      have hD_lt_N : D < N := by
        have h1 : D ≤ D ^ (10 : ℕ) := le_self_pow₀ hD_ge1 (by norm_num)
        exact lt_of_le_of_lt h1 hD10_lt_N
      have hD3_lt_Q : D ^ (3 : ℕ) < Q :=
        comp_D3_lt_Q hN2 hx12 hε0 hBs_nn hCq_pos hexp_N hQ_tiny (hQ_log x hx2) hx_Tq
      have hD_pow1 : D ^ E₁ ≤ C_E1 * x ^ δ₀ := by
        have hEq : D ^ E₁ = Real.exp (((E₁ : ℝ) / 20) * (Real.log x) ^ ε) := by
          dsimp [D]; rw [← Real.exp_nat_mul]; congr 1; ring
        rw [hEq]; exact hE1 x hx2
      have hD_pow2 : D ^ E₂ ≤ C_E2 * x ^ δ₀ := by
        have hEq : D ^ E₂ = Real.exp (((E₂ : ℝ) / 20) * (Real.log x) ^ ε) := by
          dsimp [D]; rw [← Real.exp_nat_mul]; congr 1; ring
        rw [hEq]; exact hE2 x hx2
      have hD3_rpow : D ^ (3 : ℕ) ≤ C_D3 * x ^ ((1 : ℝ) / 24) := by
        have hEq : D ^ (3 : ℕ) = Real.exp (((3 : ℝ) / 20) * (Real.log x) ^ ε) := by
          dsimp [D]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [hEq]; exact hD3_exp x hx2
      -- Scale β to β' so ‖β' n‖ ≤ 1 ≤ τ(n)^k
      set L_N : ℝ := Real.log (2 * N)
      have hLN_ge1 : 1 ≤ L_N := one_le_log_two_mul hN2
      have hLN_pos : 0 < L_N := by linarith only [hLN_ge1]
      set β' : ℕ → ℂ := fun n => ((1 / L_N : ℝ) : ℂ) * β n
      have hβ'_tau : ∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖β' n‖ ≤ ((n.divisors.card : ℝ) ^ k) :=
        beta_scaled_norm_le_tau_pow hN2 hβ
      have hcalE' : calEStar β' N Q ≤ C_E * Q * N ^ ((3 : ℝ) / 2) * (Real.log (4 * Q * N)) ^ κ_E := by
        have hle : calEStar β' N Q ≤ calEStar β N Q :=
          calEStar_smul_beta_le (by positivity) (div_le_one_of_le₀ hLN_ge1 hLN_pos.le) β N Q
        exact hle.trans (hCE N Q β hN2 hQ1 hβ)
      have hdelta_scale : deltaComp α β M N Q a = L_N * deltaComp α β' M N Q a := by
        have h1 := deltaComp_smul_beta (show 0 ≤ 1 / L_N by positivity) α β M N Q a
        change deltaComp α β' M N Q a = (1 / L_N) * deltaComp α β M N Q a at h1
        rw [h1]; field_simp [hLN_pos.ne']
      have hLN_le_2logx : L_N ≤ 2 * Real.log x := by
        have h1 : Real.log (2 * N) ≤ Real.log (2 * x) :=
          Real.log_le_log (by linarith only [hN2]) (by linarith only [hN_le_x])
        have h2 : Real.log (2 * x) ≤ 2 * Real.log x := by
          rw [Real.log_mul (by norm_num) hx_pos.ne']
          have hlog2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
          linarith only [hlog2]
        exact h1.trans h2
      have hlog2x_ge1 : 1 ≤ Real.log (2 * x) :=
        hlogx_ge1.trans (Real.log_le_log hx_pos (by linarith only [hx12]))
      -- L2 bound for α
      have hα_l2 : ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖ ^ 2 ≤
          2 * C_tau * (2 : ℝ) ^ (2 ^ (2 * k)) * M * (Real.log x) ^ (2 ^ (2 * k)) := by
        have hsub : Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊ ⊆ Finset.Icc 1 ⌊2 * M⌋₊ :=
          FouvryRadziwill.dyadic2_subset_Icc (by linarith only [hN2, hNM])
        have hstep1 : ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖ ^ 2 ≤
            ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, FouvryRadziwill.tau m ^ (2 * k) := by
          refine (Finset.sum_le_sum fun m hm => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => pow_nonneg (FouvryRadziwill.tau_nonneg m) _)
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
      -- Log-vs-decay factors for A + 1
      have hlog_exp_inv : (Real.log x) ^ (κ + 2 ^ (2 * k)) * Real.exp (-((Real.log x) ^ ε / 40)) ≤
          C_exp / (Real.log x) ^ (2 * (A + 1)) := by
        have h1 := hExp_log x hx2
        have hsplit : (Real.log x) ^ B_tot =
            (Real.log x) ^ (2 * (A + 1)) * (Real.log x) ^ (κ + 2 ^ (2 * k)) := by
          dsimp [B_tot]
          rw [Real.rpow_add hlogx_pos, Real.rpow_natCast]
        rw [hsplit] at h1
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos (2 * (A + 1)))]
        have hexp_mul := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-((Real.log x) ^ ε / 40)))
        have hcancel : Real.exp ((1 : ℝ) / 40 * (Real.log x) ^ ε) * Real.exp (-((Real.log x) ^ ε / 40)) = 1 := by
          rw [← Real.exp_add]; convert Real.exp_zero; ring
        have hrhs : C_exp * Real.exp ((1 : ℝ) / 40 * (Real.log x) ^ ε) * Real.exp (-((Real.log x) ^ ε / 40)) = C_exp := by
          rw [mul_assoc, hcancel, mul_one]
        rw [hrhs] at hexp_mul
        linarith only [hexp_mul]
      have hlog_pow_inv : (Real.log x) ^ (κ + 2 ^ (2 * k)) * x ^ (-((1 : ℝ) / 20) * ε) ≤
          C_pow / (Real.log x) ^ (2 * (A + 1)) := by
        have h1 := hPow_log x hx2
        have hsplit : (Real.log x) ^ B_tot =
            (Real.log x) ^ (2 * (A + 1)) * (Real.log x) ^ (κ + 2 ^ (2 * k)) := by
          dsimp [B_tot]
          rw [Real.rpow_add hlogx_pos, Real.rpow_natCast]
        rw [hsplit] at h1
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos (2 * (A + 1)))]
        have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hx_pos.le (-((1 : ℝ) / 20) * ε))
        have hcancel : x ^ ((1 : ℝ) / 20 * ε) * x ^ (-((1 : ℝ) / 20) * ε) = 1 := by
          rw [← Real.rpow_add hx_pos]; convert Real.rpow_zero x; ring
        have hrhs : C_pow * x ^ ((1 : ℝ) / 20 * ε) * x ^ (-((1 : ℝ) / 20) * ε) = C_pow := by
          rw [mul_assoc, hcancel, mul_one]
        rw [hrhs] at hmul
        linarith only [hmul]
      -- Reduce to the unified square bound on deltaComp α β'
      suffices hsq_goal : (deltaComp α β' M N Q a) ^ 2 ≤
          (8 * C_tau * C_log * C_base) * (x ^ 2 / (Real.log x) ^ (2 * (A + 1))) by
        have hdp_nn : 0 ≤ deltaComp α β' M N Q a := Finset.sum_nonneg fun _ _ => norm_nonneg _
        have hrhs_eq : (8 * C_tau * C_log * C_base) * (x ^ 2 / (Real.log x) ^ (2 * (A + 1))) =
            (C_big' * x / (Real.log x) ^ (A + 1)) ^ 2 := by
          have hCbase_nn : 0 ≤ C_base := by dsimp [C_base, E_max]; positivity
          have hClog_nn : 0 ≤ C_log := by dsimp [C_log]; positivity
          rw [div_pow, mul_pow, Real.sq_sqrt (by positivity),
            ← Real.rpow_natCast ((Real.log x) ^ (A + 1)) 2,
            ← Real.rpow_mul hlogx_pos.le, show (A + 1) * ((2 : ℕ) : ℝ) = 2 * (A + 1) by push_cast; ring]
          ring
        rw [hrhs_eq] at hsq_goal
        have hle_big' : deltaComp α β' M N Q a ≤ C_big' * x / (Real.log x) ^ (A + 1) := by
          have := Real.sqrt_le_sqrt hsq_goal
          rwa [Real.sqrt_sq hdp_nn, Real.sqrt_sq (by dsimp [C_big']; positivity)] at this
        have hC_ge : 2 * C_big' ≤ C_fin := (le_max_left _ _).trans (le_max_left _ _)
        have hlog_add1 : (Real.log x) ^ (A + 1) = (Real.log x) ^ A * Real.log x := by
          rw [Real.rpow_add hlogx_pos, Real.rpow_one]
        rw [hdelta_scale]
        calc L_N * deltaComp α β' M N Q a
            ≤ (2 * Real.log x) * (C_big' * x / (Real.log x) ^ (A + 1)) :=
              mul_le_mul hLN_le_2logx hle_big' hdp_nn (by positivity)
          _ = (2 * C_big') * x / (Real.log x) ^ A := by
              rw [hlog_add1]; field_simp [hlogx_pos.ne', (Real.rpow_pos_of_pos hlogx_pos A).ne']
          _ ≤ C_fin * x / (Real.log x) ^ A :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge hx_pos.le)
                (Real.rpow_nonneg hlogx_pos.le A)
      -- Split on 4 * Q^2 * x^δ₀ < M (no err1) vs M ≤ 4 * Q^2 * x^δ₀ (err1 via Branch 1 / Branch 2)
      by_cases hQ_small : 4 * Q ^ 2 * x ^ δ₀ < M
      · have h0 := hD0 M N x Q D a α β' hN2 hNM hMNx hxMN hQ1 hQ_x10_M
          hD_ge1 hD10_lt_N hD3_lt_Q ha1 hax hα hβ'_tau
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
        have hdt := comp_disp_terms_bound (κ := κ) hN2 hNM hQ1 hx12 hε1 hCE_pos hQ_le_x hN_le_x
          hexp_N hQM_rpow rfl (le_max_right (max κ₁ κ₀) κ_E) hcalE' (by positivity) htail0
        refine comp_finish_sq (E_extra := 0) hx12 hM_pos hN_pos hMNx hCtau_pos hCd_pos hCE_pos
          (by dsimp [E_max]; positivity) le_rfl (by dsimp [E_max]; positivity)
          hα_l2 hlog_exp_inv hlog_pow_inv (h0.trans ?_)
        rw [zero_mul, zero_mul, add_zero]
        refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hstep := comp_disp_sum_mono (D := D) (κ2 := κ) (le_max_right C_d1 C_d0) hCd_pos.le
          hM_pos.le hN_pos.le hQ_pos.le (calEStar_nonneg β' N Q)
          (by positivity : 0 ≤ (4 * Q ^ 2 / M) ^ (r - 1))
          hlog2x_ge1 ((le_max_right κ₁ κ₀).trans (le_max_left (max κ₁ κ₀) κ_E))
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
        have hH_le_x2 : (H : ℝ) ≤ x ^ (2 : ℕ) :=
          comp_H_le_x2 hQ1 hx16 (by dsimp [δ₀]; linarith only [hε1]) hQ17 hsqrt_M hH_ub
        have hdt := comp_disp_terms_bound (κ := κ) hN2 hNM hQ1 hx12 hε1 hCE_pos hQ_le_x hN_le_x
          hexp_N hQM_rpow rfl (le_max_right (max κ₁ κ₀) κ_E) hcalE' (by positivity) htailH
        have hdisp_mono :
            C_d1 * ((M / Q) * calEStar β' N Q +
              Q * N ^ 2 * (Real.log (2 * x)) ^ κ₁ +
              M * N ^ 2 * (Real.log (2 * x)) ^ κ₁ / Real.sqrt D +
              N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ₁ * ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1))) ≤
            C_d * ((M * N ^ 2) * (3 : ℝ) ^ κ * (Real.log x) ^ κ *
              ((C_E + 1) * Real.exp (-((Real.log x) ^ ε / 40)) + 8 * x ^ (-((1 : ℝ) / 20) * ε))) :=
          (comp_disp_sum_mono (le_max_left C_d1 C_d0) hCd_pos.le
            hM_pos.le hN_pos.le hQ_pos.le (calEStar_nonneg β' N Q)
            (by positivity : 0 ≤ (4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1))
            hlog2x_ge1 ((le_max_left κ₁ κ₀).trans (le_max_left _ _))).trans
            (mul_le_mul_of_nonneg_left hdt hCd_pos.le)
        -- Subcase split: Branch 1 (with ε/2) vs Branch 2 (Weil)
        by_cases hSub2a : N ≤ Q ^ (-((11 : ℝ) / 12)) * x ^ (((17 : ℝ) / 36) - ε / 2)
        · set B1 : ℝ := C_b1 * (D ^ E₁) * (x ^ δ₀) * (1 + (H : ℝ) * M / Q ^ 2) ^ ((7 : ℝ) / 2) *
              (N ^ 2 / Q) * Real.sqrt (H : ℝ) *
              ((((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((7 : ℝ) / 20)) * ((N * Q) ^ ((1 : ℝ) / 4)) +
               (((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((3 : ℝ) / 8)) * (((H : ℝ) * N * Q) ^ ((1 : ℝ) / 8)))
          have hdisp := hD1 M N x Q D B1 H a α β' hN2 hNM hMNx hxMN hQ1 hQ_x10_M
            hD_ge1 hD10_lt_N hD3_lt_Q hH_pos (by dsimp [B1]; positivity) ha1 hax hα hβ'_tau
            (fun c t hc ht1 ht2 => hBr1 M N x Q D H a t c β' hN2 hNM hMNx hxMN hQ1 hQ_le_x
              hD_ge1 hD_lt_N hD3_lt_Q hH_pos hH_le_x2 ha1 hax ht1 ht2 hc hβ'_tau)
          have halg := comp_subcase2a_alg hN2 hNM hMNx hxMN hQ1 hx12 hε0 hε1 rfl hH_ub hH_pos hSub2a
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
          refine comp_finish_sq (E_extra := 300000 * C_b1 * C_E1) hx12 hM_pos hN_pos hMNx hCtau_pos hCd_pos hCE_pos
            (by dsimp [E_max]; positivity) (by positivity)
            (by dsimp [E_max]; linarith only [show 0 ≤ 400 * C_b2 * C_E2 by positivity])
            hα_l2 hlog_exp_inv hlog_pow_inv (hdisp.trans ?_)
          refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          linarith only [hdisp_mono, h2MB1]
        · push Not at hSub2a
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
            comp_subcase2b_alg hN2 hNM hxMN hQ1 hx12 hε0 rfl hH_ub hH_pos hbr2.1 hbr2.2 hSub2a
          obtain ⟨h2N_lt_Q, h64_lt_Q⟩ :=
            comp_subcase2b_guards hN2 hNM hxMN hQ1 hD_ge1 hCD3_pos hD3_rpow
              hx_num hx_D hε0 hε1 rfl hH_ub hbr2.1 hbr2.2 hQ_lb
          set B2 : ℝ := C_b2 * (D ^ E₂) * (x ^ δ₀) * (1 + (H : ℝ) * M / Q ^ 2) ^ ((1 : ℝ) / 2) *
              (N * Real.sqrt (H : ℝ) + (H : ℝ) * N ^ ((5 : ℝ) / 2) / Q ^ ((1 : ℝ) / 4))
          have hdisp := hD1 M N x Q D B2 H a α β' hN2 hNM hMNx hxMN hQ1 hQ_x10_M
            hD_ge1 hD10_lt_N hD3_lt_Q hH_pos (by dsimp [B2]; positivity) ha1 hax hα hβ'_tau
            (fun c t hc ht1 ht2 => hBr2 M N x Q D H a t c β' hN2 hNM hMNx hxMN h2N_lt_Q hQ_le_x
              hD_ge1 hD_lt_N hD3_lt_Q hH_pos h64_lt_Q ha1 hax ht1 ht2 hc hβ'_tau)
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
          refine comp_finish_sq (E_extra := 400 * C_b2 * C_E2) hx12 hM_pos hN_pos hMNx hCtau_pos hCd_pos hCE_pos
            (by dsimp [E_max]; positivity) (by positivity)
            (by dsimp [E_max]; linarith only [show 0 ≤ 300000 * C_b1 * C_E1 by positivity])
            hα_l2 hlog_exp_inv hlog_pow_inv (hdisp.trans ?_)
          refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          linarith only [hdisp_mono, h2MB2]

end FouvryRadziwillComp
