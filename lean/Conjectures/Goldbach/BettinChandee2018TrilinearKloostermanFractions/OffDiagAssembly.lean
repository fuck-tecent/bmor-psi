import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Common
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.OffDiagDefs
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.OffDiagSetup
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.OffDiagVZero
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.OffDiagVStar
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Section5Opt

open Finset BigOperators

namespace BettinChandee

abbrev VNonzeroBoundProp : Prop :=
  ∀ (ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 < C ∧
    ∀ (b η L : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ) (lam : ℝ)
      (ν : ℕ → ℂ) (p₁ p₂ q₁ q₂ : ℕ),
      1 ≤ b → 1 ≤ η → 1 ≤ M → 1 ≤ N → 1 ≤ A → ϑ ≠ 0 → |lam| ≤ 1 →
      IsAmpSet L Lset →
      (p₁, p₂, q₁, q₂) ∈ quadSet b Lset ϑ →
      ‖sumVNonzero b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂‖ ≤
        C * ((2 * (b : ℝ) * (L : ℝ) * M * N * A) ^ ε) *
          (1 + (|ϑ| : ℝ) * A / ((b : ℝ) * M * N)) *
          (l2Norm (dyadic A) ν) ^ 2 *
          (A ^ 2 * (3 * (L : ℝ) * N / M) ^ 2 * (L : ℝ) ^ 5 * Real.sqrt N * N) /
            ((q₁ : ℝ) * (p₂ : ℝ) * ((p₁ + q₁ : ℕ) : ℝ) * ((p₂ + q₂ : ℕ) : ℝ))

abbrev UStarBoundProp : Prop :=
  ∀ (ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 < C ∧
    ∀ (b η L : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ) (lam : ℝ)
      (ν : ℕ → ℂ) (p₁ p₂ q₁ q₂ : ℕ),
      1 ≤ b → 1 ≤ η → 1 ≤ M → 1 ≤ N → 1 ≤ A → ϑ ≠ 0 → |lam| ≤ 1 →
      IsAmpSet L Lset →
      (p₁, p₂, q₁, q₂) ∈ quadSet b Lset ϑ →
      ‖sumUStar b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂‖ ≤
        C * ((2 * (b : ℝ) * (L : ℝ) * M * N * A) ^ ε) *
          (1 + (|ϑ| : ℝ) * A / ((b : ℝ) * M * N)) *
          (l2Norm (dyadic A) ν) ^ 2 *
          (A ^ 2 * (3 * (L : ℝ) * N / M) ^ 2 * (L : ℝ) ^ 5 * Real.sqrt N * N +
           A * (L : ℝ) ^ 2 * N ^ 2) /
            ((q₁ : ℝ) * (p₂ : ℝ) * ((p₁ + q₁ : ℕ) : ℝ) * ((p₂ + q₂ : ℕ) : ℝ))

private lemma sqrt_offdiag_inner_le {b L M N A : ℝ} (hb : 0 < b) (hL : 0 < L)
    (hM : 0 < M) (hN : 0 < N) (hA : 0 < A) :
    Real.sqrt (b * (Real.sqrt b * L ^ 2 * N ^ ((3 : ℝ) / 2) * (3 * L * N / M) * A ^ 2 +
        A ^ 2 * (3 * L * N / M) ^ 2 * L ^ 5 * Real.sqrt N * N +
        A * L ^ 2 * N ^ 2)) ≤
      3 * L * (b ^ (3 / 4 : ℝ) * A * N ^ (5 / 4 : ℝ) * L ^ (1 / 2 : ℝ) / M ^ (1 / 2 : ℝ) +
               b ^ (1 / 2 : ℝ) * A * L ^ (5 / 2 : ℝ) * N ^ (7 / 4 : ℝ) / M +
               b ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ) * N) := by
  set T₁ : ℝ := b ^ (3 / 4 : ℝ) * A * N ^ (5 / 4 : ℝ) * L ^ (1 / 2 : ℝ) / M ^ (1 / 2 : ℝ)
  set T₂ : ℝ := b ^ (1 / 2 : ℝ) * A * L ^ (5 / 2 : ℝ) * N ^ (7 / 4 : ℝ) / M
  set T₃ : ℝ := b ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ) * N
  have hT₁_nn : 0 ≤ T₁ := by dsimp [T₁]; positivity
  have hT₂_nn : 0 ≤ T₂ := by dsimp [T₂]; positivity
  have hT₃_nn : 0 ≤ T₃ := by dsimp [T₃]; positivity
  have h1 : b * (Real.sqrt b * L ^ 2 * N ^ ((3 : ℝ) / 2) * (3 * L * N / M) * A ^ 2) =
      3 * (L * T₁) ^ 2 := by
    dsimp [T₁]
    rw [mul_pow, div_pow, mul_pow, mul_pow, mul_pow,
      ← Real.rpow_natCast (b ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul hb.le,
      ← Real.rpow_natCast (N ^ (5 / 4 : ℝ)) 2, ← Real.rpow_mul hN.le,
      ← Real.rpow_natCast (L ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hL.le,
      ← Real.rpow_natCast (M ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hM.le]
    have e1 : (3 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 3 / 2 := by push_cast; norm_num
    have e2 : (5 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 5 / 2 := by push_cast; norm_num
    have e3 : (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 := by push_cast; norm_num
    rw [e1, e2, e3, Real.rpow_one, Real.rpow_one]
    have hb32 : b * Real.sqrt b = b ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hb, Real.rpow_one]
    have hN52 : N ^ (3 / 2 : ℝ) * N = N ^ (5 / 2 : ℝ) := by
      rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.rpow_add hN, Real.rpow_one]
    rw [show b * (Real.sqrt b * L ^ 2 * N ^ (3 / 2 : ℝ) * (3 * L * N / M) * A ^ 2) =
        3 * ((b * Real.sqrt b) * (N ^ (3 / 2 : ℝ) * N) * L ^ 3 * A ^ 2 / M) by ring, hb32, hN52]
    ring
  have h2 : b * (A ^ 2 * (3 * L * N / M) ^ 2 * L ^ 5 * Real.sqrt N * N) =
      9 * (L * T₂) ^ 2 := by
    dsimp [T₂]
    conv_rhs => rw [mul_pow, div_pow, mul_pow, mul_pow, mul_pow]
    rw [← Real.rpow_natCast (b ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hb.le,
      ← Real.rpow_natCast (L ^ (5 / 2 : ℝ)) 2, ← Real.rpow_mul hL.le,
      ← Real.rpow_natCast (N ^ (7 / 4 : ℝ)) 2, ← Real.rpow_mul hN.le]
    have e1 : (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 := by push_cast; norm_num
    have e2 : (5 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 5 := by push_cast; norm_num
    have e3 : (7 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 7 / 2 := by push_cast; norm_num
    rw [e1, e2, e3, Real.rpow_one, show L ^ (5 : ℝ) = L ^ (5 : ℕ) by exact_mod_cast Real.rpow_natCast L 5]
    have hN72 : N ^ 2 * Real.sqrt N * N = N ^ (7 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, show N ^ 2 * N ^ (1 / 2 : ℝ) * N = N ^ (3 : ℕ) * N ^ (1 / 2 : ℝ) by ring,
        ← Real.rpow_natCast N 3, ← Real.rpow_add hN]
      norm_num
    rw [show b * (A ^ 2 * (3 * L * N / M) ^ 2 * L ^ 5 * Real.sqrt N * N) =
        9 * (b * A ^ 2 * L ^ 7 * (N ^ 2 * Real.sqrt N * N) / M ^ 2) by ring, hN72]
    ring
  have h3 : b * (A * L ^ 2 * N ^ 2) = (L * T₃) ^ 2 := by
    dsimp [T₃]
    rw [mul_pow, mul_pow, mul_pow,
      ← Real.rpow_natCast (b ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hb.le,
      ← Real.rpow_natCast (A ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hA.le]
    have e1 : (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 := by push_cast; norm_num
    rw [e1, Real.rpow_one, Real.rpow_one]
    ring
  rw [Real.sqrt_le_left (by positivity)]
  have hdist : b * (Real.sqrt b * L ^ 2 * N ^ ((3 : ℝ) / 2) * (3 * L * N / M) * A ^ 2 +
        A ^ 2 * (3 * L * N / M) ^ 2 * L ^ 5 * Real.sqrt N * N + A * L ^ 2 * N ^ 2) =
      b * (Real.sqrt b * L ^ 2 * N ^ ((3 : ℝ) / 2) * (3 * L * N / M) * A ^ 2) +
      b * (A ^ 2 * (3 * L * N / M) ^ 2 * L ^ 5 * Real.sqrt N * N) +
      b * (A * L ^ 2 * N ^ 2) := by ring
  rw [hdist, h1, h2, h3]
  have hLT1 : 0 ≤ L * T₁ := mul_nonneg hL.le hT₁_nn
  have hLT2 : 0 ≤ L * T₂ := mul_nonneg hL.le hT₂_nn
  have hLT3 : 0 ≤ L * T₃ := mul_nonneg hL.le hT₃_nn
  have hrhs : (3 * L * (T₁ + T₂ + T₃)) ^ 2 = 9 * (L * T₁ + L * T₂ + L * T₃) ^ 2 := by ring
  rw [hrhs]
  nlinarith only [hLT1, hLT2, hLT3]

theorem sumSb_bound (hVnz : VNonzeroBoundProp) (hUs : UStarBoundProp) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (b η L : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ) (lam : ℝ) (β ν : ℕ → ℂ),
      1 ≤ b → 1 ≤ η → 1 ≤ M → 1 ≤ N → 1 ≤ A → ϑ ≠ 0 → |lam| ≤ 1 →
      IsAmpSet L Lset →
      Nat.Coprime b ϑ.natAbs →
      Nat.Coprime η b →
      (∀ ℓ ∈ Lset, Nat.Coprime η ℓ) →
      IsSquarefreeSupport b ϑ β →
      ‖sumSb b η M N A Lset ϑ lam β ν‖ ≤
        C * ((2 * (b : ℝ) * (L : ℝ) * M * N * A) ^ ε) *
          Real.sqrt (1 + ((Int.natAbs ϑ : ℝ) * A) / ((b : ℝ) * M * N)) *
          (l2Norm (dyadic N) β) ^ 2 * (l2Norm (dyadic A) ν) ^ 2 * (L : ℝ) *
          (((b : ℝ) ^ (3 / 4 : ℝ) * A * N ^ (5 / 4 : ℝ) * (L : ℝ) ^ (1 / 2 : ℝ)) / M ^ (1 / 2 : ℝ) +
           ((b : ℝ) ^ (1 / 2 : ℝ) * A * (L : ℝ) ^ (5 / 2 : ℝ) * N ^ (7 / 4 : ℝ)) / M +
           (b : ℝ) ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ) * N) := by
  obtain ⟨C_d, hCd_pos, hDiv⟩ := divisor_bound (ε / 4) (by positivity)
  obtain ⟨C_vs, hCvs_pos, hVS⟩ := sumVStar_bound ε hε
  obtain ⟨C_vz, hCvz_pos, hVZ⟩ := sumVZero_bound ε hε
  obtain ⟨C_vnz, hCvnz_pos, hVNZ⟩ := hVnz ε hε
  obtain ⟨C_us, hCus_pos, hUS⟩ := hUs ε hε
  set C_sum : ℝ := C_vs + C_vz + C_vnz + C_us
  set C_all : ℝ := 18 * C_d ^ 2 * Real.sqrt C_sum
  refine ⟨C_all, by positivity, ?_⟩
  intro b η L M N A Lset ϑ lam β ν hb hη hM hN hA hϑ hlam hAmp hcop_bϑ hcop_ηb hcop_ηL hsupp
  have hb_R : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hL_R : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hAmp.1
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith only [hb_R]
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith only [hL_R]
  have hM_pos : 0 < M := by linarith only [hM]
  have hN_pos : 0 < N := by linarith only [hN]
  have hA_pos : 0 < A := by linarith only [hA]
  set Base : ℝ := 2 * (b : ℝ) * (L : ℝ) * M * N * A
  have hBase_ge2 : 2 ≤ Base := by
    dsimp [Base]
    have h1 : 1 ≤ (b : ℝ) * (L : ℝ) * M * N * A :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hb_R hL_R) hM) hN) hA
    linarith only [h1]
  have hBase_pos : 0 < Base := by linarith only [hBase_ge2]
  set F_ϑ : ℝ := 1 + ((Int.natAbs ϑ : ℝ) * A) / ((b : ℝ) * M * N)
  have hF_ge1 : 1 ≤ F_ϑ := by
    dsimp [F_ϑ]; linarith [show (0 : ℝ) ≤ ((Int.natAbs ϑ : ℝ) * A) / ((b : ℝ) * M * N) by positivity]
  have habs_ϑ : (|ϑ| : ℝ) = (Int.natAbs ϑ : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  set Core : ℝ := Real.sqrt (b : ℝ) * (L : ℝ) ^ 2 * N ^ ((3 : ℝ) / 2) * (3 * (L : ℝ) * N / M) * A ^ 2 +
    A ^ 2 * (3 * (L : ℝ) * N / M) ^ 2 * (L : ℝ) ^ 5 * Real.sqrt N * N +
    A * (L : ℝ) ^ 2 * N ^ 2
  have hCore_nn : 0 ≤ Core := by dsimp [Core]; positivity
  have hD_max : ∀ n ∈ dyadic N, ((Nat.divisors n).card : ℝ) ≤ C_d * N ^ (ε / 4) := by
    intro n hn
    calc
      ((Nat.divisors n).card : ℝ) ≤ C_d * (n : ℝ) ^ (ε / 4) := hDiv n (dyadic_pos hn)
      _ ≤ C_d * N ^ (ε / 4) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) (dyadic_le hN_pos.le hn) (by positivity)) hCd_pos.le
  have hSb_sq := sumSb_sq_le_sum_sumTb b η L M N A Lset ϑ lam β ν hb hM_pos hN_pos.le hAmp hsupp
    (C_d * N ^ (ε / 4)) hD_max (by positivity)
  have hpq_term : ∀ pq ∈ quadSet b Lset ϑ,
      ((b * pq.2.2.1 * pq.2.1 : ℕ) : ℝ) *
        ‖sumTb b η L M N A Lset ϑ lam ν pq.1 pq.2.1 pq.2.2.1 pq.2.2.2‖ ≤
      C_sum * Base ^ ε * F_ϑ * (l2Norm (dyadic A) ν) ^ 2 * ((b : ℝ) * Core) *
        ((1 : ℝ) / (((pq.1 + pq.2.2.1 : ℕ) : ℝ) * ((pq.2.1 + pq.2.2.2 : ℕ) : ℝ))) := by
    intro pq hpq
    rcases pq with ⟨p₁, p₂, q₁, q₂⟩
    have hpq_pos := quadSet_pos hAmp hpq
    dsimp only at hpq_pos
    have hp1_ge1 : (1 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hpq_pos.1
    have hp2_pos : (0 : ℝ) < (p₂ : ℝ) := by exact_mod_cast hpq_pos.2.1
    have hq1_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hpq_pos.2.2.1
    have hq2_ge1 : (1 : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hpq_pos.2.2.2
    have hpq1_pos : (0 : ℝ) < ((p₁ + q₁ : ℕ) : ℝ) := by
      exact_mod_cast (by have := hpq_pos.1; omega : 0 < p₁ + q₁)
    have hpq2_pos : (0 : ℝ) < ((p₂ + q₂ : ℕ) : ℝ) := by
      exact_mod_cast (by have := hpq_pos.2.1; omega : 0 < p₂ + q₂)
    have hden_pos : (0 : ℝ) < (((p₁ + q₁ : ℕ) : ℝ) * ((p₂ + q₂ : ℕ) : ℝ)) := mul_pos hpq1_pos hpq2_pos
    have hF_nn : 0 ≤ F_ϑ := by linarith only [hF_ge1]
    rw [sumTb_eq_split]
    have htri : ‖sumVStar b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂ +
          sumVZero b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂ +
          sumVNonzero b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂ +
          sumUStar b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂‖ ≤
        ‖sumVStar b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂‖ +
        ‖sumVZero b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂‖ +
        ‖sumVNonzero b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂‖ +
        ‖sumUStar b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂‖ := by
      have h1 := norm_add_le
        (sumVStar b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂ +
         sumVZero b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂ +
         sumVNonzero b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂)
        (sumUStar b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂)
      have h2 := norm_add_le
        (sumVStar b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂ +
         sumVZero b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂)
        (sumVNonzero b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂)
      have h3 := norm_add_le
        (sumVStar b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂)
        (sumVZero b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂)
      linarith only [h1, h2, h3]
    set Den : ℝ := (q₁ : ℝ) * (p₂ : ℝ) * ((p₁ + q₁ : ℕ) : ℝ) * ((p₂ + q₂ : ℕ) : ℝ)
    have hDen_pos : 0 < Den := by dsimp [Den]; positivity
    have hvs := hVS b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂ hb hη hM hN hA hϑ hlam hAmp
      hcop_bϑ hcop_ηb hcop_ηL hpq
    rw [show 2 * (b : ℝ) * (L : ℝ) * N * M * A = Base by dsimp [Base]; ring] at hvs
    have hvs_le : ‖sumVStar b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂‖ ≤
        C_vs * Base ^ ε * F_ϑ * (l2Norm (dyadic A) ν) ^ 2 * Core / Den := by
      refine hvs.trans ?_
      refine div_le_div_of_nonneg_right ?_ hDen_pos.le
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have p2 : 0 ≤ A ^ 2 * (3 * (L : ℝ) * N / M) ^ 2 * (L : ℝ) ^ 5 * Real.sqrt N * N := by positivity
      have p3 : 0 ≤ A * (L : ℝ) ^ 2 * N ^ 2 := by positivity
      dsimp [Core]; linarith only [p2, p3]
    have hvz := hVZ b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂ hb hη hM hN hA hϑ hAmp hpq
    have hvz_le : ‖sumVZero b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂‖ ≤
        C_vz * Base ^ ε * F_ϑ * (l2Norm (dyadic A) ν) ^ 2 * Core / Den := by
      have hB_le : (2 * (L : ℝ) * N * A) ^ ε ≤ Base ^ ε := by
        refine Real.rpow_le_rpow (by positivity) ?_ hε.le
        dsimp [Base]
        have h1 : 1 ≤ (b : ℝ) * M := one_le_mul_of_one_le_of_one_le hb_R hM
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (L : ℝ) * N * A)
        linarith only [h2]
      have hden_le : Den ≤ (p₁ : ℝ) * (p₂ : ℝ) * (q₁ : ℝ) * (q₂ : ℝ) *
          ((p₁ + q₁ : ℕ) : ℝ) * ((p₂ + q₂ : ℕ) : ℝ) := by
        dsimp [Den]
        have h1 : 1 ≤ (p₁ : ℝ) * (q₂ : ℝ) := one_le_mul_of_one_le_of_one_le hp1_ge1 hq2_ge1
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (q₁ : ℝ) * (p₂ : ℝ) *
          ((p₁ + q₁ : ℕ) : ℝ) * ((p₂ + q₂ : ℕ) : ℝ))
        linarith only [h2]
      have hcore3 : A * (L : ℝ) ^ 2 * N ^ 2 ≤ Core := by
        have p1 : 0 ≤ Real.sqrt (b : ℝ) * (L : ℝ) ^ 2 * N ^ ((3 : ℝ) / 2) * (3 * (L : ℝ) * N / M) * A ^ 2 := by
          positivity
        have p2 : 0 ≤ A ^ 2 * (3 * (L : ℝ) * N / M) ^ 2 * (L : ℝ) ^ 5 * Real.sqrt N * N := by positivity
        dsimp [Core]; linarith only [p1, p2]
      calc
        ‖sumVZero b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂‖
          ≤ C_vz * (2 * (L : ℝ) * N * A) ^ ε * (l2Norm (dyadic A) ν) ^ 2 * (A * (L : ℝ) ^ 2 * N ^ 2) / Den :=
            hvz.trans (div_le_div_of_nonneg_left (by positivity) hDen_pos hden_le)
        _ ≤ C_vz * Base ^ ε * F_ϑ * (l2Norm (dyadic A) ν) ^ 2 * Core / Den := by
            refine div_le_div_of_nonneg_right ?_ hDen_pos.le
            have h1 : C_vz * (2 * (L : ℝ) * N * A) ^ ε ≤ C_vz * Base ^ ε * F_ϑ := by
              have ha : C_vz * (2 * (L : ℝ) * N * A) ^ ε ≤ C_vz * Base ^ ε :=
                mul_le_mul_of_nonneg_left hB_le hCvz_pos.le
              have hb' : C_vz * Base ^ ε ≤ C_vz * Base ^ ε * F_ϑ :=
                le_mul_of_one_le_right (by positivity) hF_ge1
              exact ha.trans hb'
            have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (l2Norm (dyadic A) ν))
            exact mul_le_mul h2 hcore3 (by positivity) (by dsimp [F_ϑ]; positivity)
    have hvnz := hVNZ b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂ hb hη hM hN hA hϑ hlam hAmp hpq
    rw [habs_ϑ] at hvnz
    have hvnz_le : ‖sumVNonzero b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂‖ ≤
        C_vnz * Base ^ ε * F_ϑ * (l2Norm (dyadic A) ν) ^ 2 * Core / Den := by
      refine hvnz.trans (div_le_div_of_nonneg_right ?_ hDen_pos.le)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have p1 : 0 ≤ Real.sqrt (b : ℝ) * (L : ℝ) ^ 2 * N ^ ((3 : ℝ) / 2) * (3 * (L : ℝ) * N / M) * A ^ 2 := by
        positivity
      have p3 : 0 ≤ A * (L : ℝ) ^ 2 * N ^ 2 := by positivity
      dsimp [Core]; linarith only [p1, p3]
    have hus := hUS b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂ hb hη hM hN hA hϑ hlam hAmp hpq
    rw [habs_ϑ] at hus
    have hus_le : ‖sumUStar b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂‖ ≤
        C_us * Base ^ ε * F_ϑ * (l2Norm (dyadic A) ν) ^ 2 * Core / Den := by
      refine hus.trans (div_le_div_of_nonneg_right ?_ hDen_pos.le)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have p1 : 0 ≤ Real.sqrt (b : ℝ) * (L : ℝ) ^ 2 * N ^ ((3 : ℝ) / 2) * (3 * (L : ℝ) * N / M) * A ^ 2 := by
        positivity
      dsimp [Core]; linarith only [p1]
    have hsum4 : ‖sumVStar b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂ +
          sumVZero b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂ +
          sumVNonzero b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂ +
          sumUStar b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂‖ ≤
        C_sum * Base ^ ε * F_ϑ * (l2Norm (dyadic A) ν) ^ 2 * Core / Den := by
      have hadd : C_vs * Base ^ ε * F_ϑ * (l2Norm (dyadic A) ν) ^ 2 * Core / Den +
          C_vz * Base ^ ε * F_ϑ * (l2Norm (dyadic A) ν) ^ 2 * Core / Den +
          C_vnz * Base ^ ε * F_ϑ * (l2Norm (dyadic A) ν) ^ 2 * Core / Den +
          C_us * Base ^ ε * F_ϑ * (l2Norm (dyadic A) ν) ^ 2 * Core / Den =
          C_sum * Base ^ ε * F_ϑ * (l2Norm (dyadic A) ν) ^ 2 * Core / Den := by
        dsimp [C_sum]; ring
      linarith only [htri, hvs_le, hvz_le, hvnz_le, hus_le, hadd]
    have hcancel : ((b * q₁ * p₂ : ℕ) : ℝ) *
        (C_sum * Base ^ ε * F_ϑ * (l2Norm (dyadic A) ν) ^ 2 * Core / Den) =
        C_sum * Base ^ ε * F_ϑ * (l2Norm (dyadic A) ν) ^ 2 * ((b : ℝ) * Core) *
          ((1 : ℝ) / (((p₁ + q₁ : ℕ) : ℝ) * ((p₂ + q₂ : ℕ) : ℝ))) := by
      dsimp [Den]
      push_cast
      field_simp [hq1_pos.ne', hp2_pos.ne', hden_pos.ne']
    exact (mul_le_mul_of_nonneg_left hsum4 (Nat.cast_nonneg _)).trans (le_of_eq hcancel)
  have hsum_quad :
      ∑ pq ∈ quadSet b Lset ϑ, ((b * pq.2.2.1 * pq.2.1 : ℕ) : ℝ) *
        ‖sumTb b η L M N A Lset ϑ lam ν pq.1 pq.2.1 pq.2.2.1 pq.2.2.2‖ ≤
      36 * C_sum * Base ^ ε * F_ϑ * (l2Norm (dyadic A) ν) ^ 2 * ((b : ℝ) * Core) := by
    calc
      _ ≤ ∑ pq ∈ quadSet b Lset ϑ,
            (C_sum * Base ^ ε * F_ϑ * (l2Norm (dyadic A) ν) ^ 2 * ((b : ℝ) * Core)) *
              ((1 : ℝ) / (((pq.1 + pq.2.2.1 : ℕ) : ℝ) * ((pq.2.1 + pq.2.2.2 : ℕ) : ℝ))) :=
          Finset.sum_le_sum hpq_term
      _ = (C_sum * Base ^ ε * F_ϑ * (l2Norm (dyadic A) ν) ^ 2 * ((b : ℝ) * Core)) *
            ∑ pq ∈ quadSet b Lset ϑ,
              (1 : ℝ) / (((pq.1 + pq.2.2.1 : ℕ) : ℝ) * ((pq.2.1 + pq.2.2.2 : ℕ) : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (C_sum * Base ^ ε * F_ϑ * (l2Norm (dyadic A) ν) ^ 2 * ((b : ℝ) * Core)) * 36 :=
          mul_le_mul_of_nonneg_left (sum_quadSet_inv_le b L Lset ϑ hAmp) (by dsimp [F_ϑ]; positivity)
      _ = _ := by ring
  have hsq_all : ‖sumSb b η M N A Lset ϑ lam β ν‖ ^ 2 ≤
      ((6 * C_d ^ 2 * Real.sqrt C_sum) * Base ^ ε * Real.sqrt F_ϑ *
        (l2Norm (dyadic N) β) ^ 2 * (l2Norm (dyadic A) ν) ^ 2 * Real.sqrt ((b : ℝ) * Core)) ^ 2 := by
    have hN_le_Base : N ≤ Base := by
      dsimp [Base]
      have h1 : 1 ≤ 2 * (b : ℝ) * (L : ℝ) * M * A := by
        have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hb_R hL_R)
          (one_le_mul_of_one_le_of_one_le hM hA)
        linarith only [this]
      have h2 := mul_le_mul_of_nonneg_left h1 hN_pos.le
      linarith only [h2]
    have hNpow : (N ^ (ε / 4)) ^ 4 ≤ Base ^ ε := by
      rw [← Real.rpow_natCast (N ^ (ε / 4)) 4, ← Real.rpow_mul hN_pos.le]
      have he : ε / 4 * ((4 : ℕ) : ℝ) = ε := by push_cast; ring
      rw [he]
      exact Real.rpow_le_rpow hN_pos.le hN_le_Base hε.le
    have hpow_comb : (C_d * N ^ (ε / 4)) ^ 4 * Base ^ ε ≤ C_d ^ 4 * (Base ^ ε) ^ 2 := by
      rw [mul_pow, sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hNpow (pow_nonneg hCd_pos.le 4))
        (Real.rpow_nonneg hBase_pos.le ε)
    have hrhs_sq : ((6 * C_d ^ 2 * Real.sqrt C_sum) * Base ^ ε * Real.sqrt F_ϑ *
          (l2Norm (dyadic N) β) ^ 2 * (l2Norm (dyadic A) ν) ^ 2 * Real.sqrt ((b : ℝ) * Core)) ^ 2 =
        36 * C_d ^ 4 * C_sum * (Base ^ ε) ^ 2 * F_ϑ *
          (l2Norm (dyadic N) β) ^ 4 * (l2Norm (dyadic A) ν) ^ 4 * ((b : ℝ) * Core) := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (by dsimp [C_sum]; positivity), Real.sq_sqrt (by linarith only [hF_ge1]),
        Real.sq_sqrt (by positivity)]
      ring
    rw [hrhs_sq]
    calc
      ‖sumSb b η M N A Lset ϑ lam β ν‖ ^ 2
        ≤ (C_d * N ^ (ε / 4)) ^ 4 * (l2Norm (dyadic N) β) ^ 4 * (l2Norm (dyadic A) ν) ^ 2 *
            (36 * C_sum * Base ^ ε * F_ϑ * (l2Norm (dyadic A) ν) ^ 2 * ((b : ℝ) * Core)) :=
          hSb_sq.trans (mul_le_mul_of_nonneg_left hsum_quad (by positivity))
      _ = ((C_d * N ^ (ε / 4)) ^ 4 * Base ^ ε) *
            (36 * C_sum * F_ϑ * (l2Norm (dyadic N) β) ^ 4 * (l2Norm (dyadic A) ν) ^ 4 * ((b : ℝ) * Core)) := by
          ring
      _ ≤ (C_d ^ 4 * (Base ^ ε) ^ 2) *
            (36 * C_sum * F_ϑ * (l2Norm (dyadic N) β) ^ 4 * (l2Norm (dyadic A) ν) ^ 4 * ((b : ℝ) * Core)) :=
          mul_le_mul_of_nonneg_right hpow_comb (by dsimp [F_ϑ]; positivity)
      _ = _ := by ring
  have hnorm_le : ‖sumSb b η M N A Lset ϑ lam β ν‖ ≤
      (6 * C_d ^ 2 * Real.sqrt C_sum) * Base ^ ε * Real.sqrt F_ϑ *
        (l2Norm (dyadic N) β) ^ 2 * (l2Norm (dyadic A) ν) ^ 2 * Real.sqrt ((b : ℝ) * Core) := by
    have h1 := Real.sqrt_le_sqrt hsq_all
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1
    exact h1
  have hcore_sq := sqrt_offdiag_inner_le hb_pos hL_pos hM_pos hN_pos hA_pos
  calc
    ‖sumSb b η M N A Lset ϑ lam β ν‖
      ≤ (6 * C_d ^ 2 * Real.sqrt C_sum) * Base ^ ε * Real.sqrt F_ϑ *
          (l2Norm (dyadic N) β) ^ 2 * (l2Norm (dyadic A) ν) ^ 2 *
          (3 * (L : ℝ) *
            (((b : ℝ) ^ (3 / 4 : ℝ) * A * N ^ (5 / 4 : ℝ) * (L : ℝ) ^ (1 / 2 : ℝ)) / M ^ (1 / 2 : ℝ) +
             ((b : ℝ) ^ (1 / 2 : ℝ) * A * (L : ℝ) ^ (5 / 2 : ℝ) * N ^ (7 / 4 : ℝ)) / M +
             (b : ℝ) ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ) * N)) :=
        hnorm_le.trans (mul_le_mul_of_nonneg_left hcore_sq (by positivity))
    _ = C_all * Base ^ ε * Real.sqrt F_ϑ *
          (l2Norm (dyadic N) β) ^ 2 * (l2Norm (dyadic A) ν) ^ 2 * (L : ℝ) *
          (((b : ℝ) ^ (3 / 4 : ℝ) * A * N ^ (5 / 4 : ℝ) * (L : ℝ) ^ (1 / 2 : ℝ)) / M ^ (1 / 2 : ℝ) +
           ((b : ℝ) ^ (1 / 2 : ℝ) * A * (L : ℝ) ^ (5 / 2 : ℝ) * N ^ (7 / 4 : ℝ)) / M +
           (b : ℝ) ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ) * N) := by
        dsimp [C_all]; ring

private lemma sumSb_eq_zero_of_not_coprime {b η : ℕ} {M N A : ℝ} {Lset : Finset ℕ} {ϑ : ℤ}
    {lam : ℝ} {β ν : ℕ → ℂ} (hnc : ¬ Nat.Coprime η b) :
    sumSb b η M N A Lset ϑ lam β ν = 0 := by
  unfold sumSb
  refine Finset.sum_eq_zero fun m hm => ?_
  obtain ⟨_, hmb, hηm⟩ := Finset.mem_filter.mp hm
  exfalso
  exact hnc (hmb.coprime_dvd_left hηm)

private lemma sum_l2Norm_div_mu_le {N ε C_d : ℝ} (hN : 1 ≤ N) (hε : 0 < ε) (hCd_pos : 0 < C_d)
    (hDiv : ∀ n : ℕ, 1 ≤ n → ((Nat.divisors n).card : ℝ) ≤ C_d * (n : ℝ) ^ ε)
    (β : ℕ → ℂ) :
    ∑ μ ∈ Finset.Icc 2 ⌊N⌋₊, (l2Norm (dyadic (N / (μ : ℝ))) (fun h => β (μ * h))) ^ 2 ≤
      C_d * N ^ ε * (l2Norm (dyadic N) β) ^ 2 := by
  have hN_pos : 0 < N := by linarith only [hN]
  have heq : ∑ μ ∈ Finset.Icc 2 ⌊N⌋₊, (l2Norm (dyadic (N / (μ : ℝ))) (fun h => β (μ * h))) ^ 2 =
      ∑ μ ∈ Finset.Icc 2 ⌊N⌋₊, ∑ n ∈ dyadic N, if μ ∣ n then ‖β n‖ ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun μ hμ => ?_
    have hμ_pos : 1 ≤ μ := by have := (Finset.mem_Icc.mp hμ).1; omega
    rw [l2Norm_sq, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun h => μ * h) (fun n => n / μ) ?_ ?_ ?_ ?_ ?_
    · intro h hh
      exact Finset.mem_filter.mpr ⟨(mul_mem_dyadic_iff hN_pos.le hμ_pos).mpr hh, dvd_mul_right μ h⟩
    · intro n hn
      obtain ⟨hnd, hμn⟩ := Finset.mem_filter.mp hn
      rw [← mul_mem_dyadic_iff hN_pos.le hμ_pos, Nat.mul_div_cancel' hμn]; exact hnd
    · intro h _; exact Nat.mul_div_cancel_left h hμ_pos
    · intro n hn; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
    · intro _ _; rfl
  rw [heq, Finset.sum_comm, l2Norm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  have hn_pos : 1 ≤ n := dyadic_pos hn
  have hn_le : (n : ℝ) ≤ N := dyadic_le hN_pos.le hn
  have hsub : (Finset.Icc 2 ⌊N⌋₊).filter (fun μ => μ ∣ n) ⊆ n.divisors := by
    intro μ hμ
    exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hμ).2, by omega⟩
  have hcard : (((Finset.Icc 2 ⌊N⌋₊).filter (fun μ => μ ∣ n)).card : ℝ) ≤ C_d * N ^ ε := by
    have h1 : (((Finset.Icc 2 ⌊N⌋₊).filter (fun μ => μ ∣ n)).card : ℝ) ≤ (n.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have h2 := hDiv n hn_pos
    have h3 : (n : ℝ) ^ ε ≤ N ^ ε := Real.rpow_le_rpow (Nat.cast_nonneg _) hn_le hε.le
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hCd_pos.le))
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)

private lemma mu_scale_terms_le {b L M N A μ : ℝ} (hb : 1 ≤ b) (hL : 1 ≤ L)
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hA : 1 ≤ A) (hμ : 1 ≤ μ) :
    (((b * μ) ^ (3 / 4 : ℝ) * A * (N / μ) ^ (5 / 4 : ℝ) * L ^ (1 / 2 : ℝ)) / M ^ (1 / 2 : ℝ) +
     ((b * μ) ^ (1 / 2 : ℝ) * A * L ^ (5 / 2 : ℝ) * (N / μ) ^ (7 / 4 : ℝ)) / M +
     (b * μ) ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ) * (N / μ)) ≤
    (b ^ (3 / 4 : ℝ) * A * N ^ (5 / 4 : ℝ) * L ^ (1 / 2 : ℝ) / M ^ (1 / 2 : ℝ) +
     b ^ (1 / 2 : ℝ) * A * L ^ (5 / 2 : ℝ) * N ^ (7 / 4 : ℝ) / M +
     b ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ) * N) := by
  have hb_pos : 0 < b := by linarith only [hb]
  have hN_pos : 0 < N := by linarith only [hN]
  have hμ_pos : 0 < μ := by linarith only [hμ]
  have h1 : (b * μ) ^ (3 / 4 : ℝ) * A * (N / μ) ^ (5 / 4 : ℝ) * L ^ (1 / 2 : ℝ) / M ^ (1 / 2 : ℝ) ≤
      b ^ (3 / 4 : ℝ) * A * N ^ (5 / 4 : ℝ) * L ^ (1 / 2 : ℝ) / M ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow hb_pos.le hμ_pos.le, Real.div_rpow hN_pos.le hμ_pos.le]
    have hμle : μ ^ (3 / 4 : ℝ) / μ ^ (5 / 4 : ℝ) ≤ 1 :=
      (div_le_one (Real.rpow_pos_of_pos hμ_pos _)).mpr
        (Real.rpow_le_rpow_of_exponent_le hμ (by norm_num))
    calc
      _ = (μ ^ (3 / 4 : ℝ) / μ ^ (5 / 4 : ℝ)) *
            (b ^ (3 / 4 : ℝ) * A * N ^ (5 / 4 : ℝ) * L ^ (1 / 2 : ℝ) / M ^ (1 / 2 : ℝ)) := by ring
      _ ≤ 1 * (b ^ (3 / 4 : ℝ) * A * N ^ (5 / 4 : ℝ) * L ^ (1 / 2 : ℝ) / M ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hμle (by positivity)
      _ = _ := one_mul _
  have h2 : (b * μ) ^ (1 / 2 : ℝ) * A * L ^ (5 / 2 : ℝ) * (N / μ) ^ (7 / 4 : ℝ) / M ≤
      b ^ (1 / 2 : ℝ) * A * L ^ (5 / 2 : ℝ) * N ^ (7 / 4 : ℝ) / M := by
    rw [Real.mul_rpow hb_pos.le hμ_pos.le, Real.div_rpow hN_pos.le hμ_pos.le]
    have hμle : μ ^ (1 / 2 : ℝ) / μ ^ (7 / 4 : ℝ) ≤ 1 :=
      (div_le_one (Real.rpow_pos_of_pos hμ_pos _)).mpr
        (Real.rpow_le_rpow_of_exponent_le hμ (by norm_num))
    calc
      _ = (μ ^ (1 / 2 : ℝ) / μ ^ (7 / 4 : ℝ)) *
            (b ^ (1 / 2 : ℝ) * A * L ^ (5 / 2 : ℝ) * N ^ (7 / 4 : ℝ) / M) := by ring
      _ ≤ 1 * (b ^ (1 / 2 : ℝ) * A * L ^ (5 / 2 : ℝ) * N ^ (7 / 4 : ℝ) / M) :=
          mul_le_mul_of_nonneg_right hμle (by positivity)
      _ = _ := one_mul _
  have h3 : (b * μ) ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ) * (N / μ) ≤
      b ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ) * N := by
    rw [Real.mul_rpow hb_pos.le hμ_pos.le]
    have hμle : μ ^ (1 / 2 : ℝ) / μ ≤ 1 := by
      refine (div_le_one hμ_pos).mpr ?_
      calc μ ^ (1 / 2 : ℝ) ≤ μ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hμ (by norm_num)
        _ = μ := Real.rpow_one μ
    calc
      _ = (μ ^ (1 / 2 : ℝ) / μ) * (b ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ) * N) := by ring
      _ ≤ 1 * (b ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ) * N) := mul_le_mul_of_nonneg_right hμle (by positivity)
      _ = _ := one_mul _
  linarith only [h1, h2, h3]

theorem sumEb_bound (hVnz : VNonzeroBoundProp) (hUs : UStarBoundProp) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (b η L : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ) (lam : ℝ) (β ν : ℕ → ℂ),
      1 ≤ b → 1 ≤ η → 1 ≤ M → 1 ≤ N → 1 ≤ A → ϑ ≠ 0 → |lam| ≤ 1 →
      IsAmpSet L Lset →
      Nat.Coprime b ϑ.natAbs →
      Nat.Coprime η b →
      (∀ ℓ ∈ Lset, Nat.Coprime η ℓ) →
      IsSquarefreeSupport b ϑ β →
      ‖sumEb b η M N A Lset ϑ lam β ν‖ ≤
        C * ((2 * (b : ℝ) * (L : ℝ) * M * N * A) ^ ε) *
          Real.sqrt (1 + ((Int.natAbs ϑ : ℝ) * A) / ((b : ℝ) * M * N)) *
          (l2Norm (dyadic N) β) ^ 2 * (l2Norm (dyadic A) ν) ^ 2 * (L : ℝ) *
          (((b : ℝ) ^ (3 / 4 : ℝ) * A * N ^ (5 / 4 : ℝ) * (L : ℝ) ^ (1 / 2 : ℝ)) / M ^ (1 / 2 : ℝ) +
           ((b : ℝ) ^ (1 / 2 : ℝ) * A * (L : ℝ) ^ (5 / 2 : ℝ) * N ^ (7 / 4 : ℝ)) / M +
           (b : ℝ) ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ) * N) := by
  obtain ⟨C_s, hCs_pos, hSb⟩ := sumSb_bound hVnz hUs (ε / 2) (by positivity)
  obtain ⟨C_d, hCd_pos, hDiv⟩ := divisor_bound (ε / 2) (by positivity)
  set C_all : ℝ := C_s * (1 + C_d)
  refine ⟨C_all, by positivity, ?_⟩
  intro b η L M N A Lset ϑ lam β ν hb hη hM hN hA hϑ hlam hAmp hcop_bϑ hcop_ηb hcop_ηL hsupp
  have hb_R : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hL_R : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hAmp.1
  have hN_pos : 0 < N := by linarith only [hN]
  have hM_pos : 0 < M := by linarith only [hM]
  set Base : ℝ := 2 * (b : ℝ) * (L : ℝ) * M * N * A
  have hBase_ge2 : 2 ≤ Base := by
    dsimp [Base]
    have h1 : 1 ≤ (b : ℝ) * (L : ℝ) * M * N * A :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hb_R hL_R) hM) hN) hA
    linarith only [h1]
  have hBase_pos : 0 < Base := by linarith only [hBase_ge2]
  have hN_le_Base : N ≤ Base := by
    dsimp [Base]
    have h1 : 1 ≤ 2 * (b : ℝ) * (L : ℝ) * M * A := by
      have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hb_R hL_R)
        (one_le_mul_of_one_le_of_one_le hM hA)
      linarith only [this]
    have h2 := mul_le_mul_of_nonneg_left h1 hN_pos.le
    linarith only [h2]
  set F_ϑ : ℝ := 1 + ((Int.natAbs ϑ : ℝ) * A) / ((b : ℝ) * M * N)
  set MainO : ℝ := ((b : ℝ) ^ (3 / 4 : ℝ) * A * N ^ (5 / 4 : ℝ) * (L : ℝ) ^ (1 / 2 : ℝ)) / M ^ (1 / 2 : ℝ) +
    ((b : ℝ) ^ (1 / 2 : ℝ) * A * (L : ℝ) ^ (5 / 2 : ℝ) * N ^ (7 / 4 : ℝ)) / M +
    (b : ℝ) ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ) * N
  have hMainO_nn : 0 ≤ MainO := by dsimp [MainO]; positivity
  rw [sumEb_eq_sumSb_add_sumSStar, sumSStar_eq_sum_sumSb b η M N A Lset ϑ lam β ν hN_pos.le hsupp]
  have htri := norm_add_le (sumSb b η M N A Lset ϑ lam β ν)
    (∑ μ ∈ (Finset.Icc 2 ⌊N⌋₊).filter (fun μ => Nat.Coprime μ (b * ϑ.natAbs)),
      sumSb (b * μ) η M (N / (μ : ℝ)) A Lset ϑ lam (fun h => β (μ * h)) ν)
  have hSb0 := hSb b η L M N A Lset ϑ lam β ν hb hη hM hN hA hϑ hlam hAmp hcop_bϑ hcop_ηb hcop_ηL hsupp
  have hSb0_le : ‖sumSb b η M N A Lset ϑ lam β ν‖ ≤
      C_s * Base ^ ε * Real.sqrt F_ϑ * (l2Norm (dyadic N) β) ^ 2 * (l2Norm (dyadic A) ν) ^ 2 *
        (L : ℝ) * MainO := by
    refine hSb0.trans ?_
    have hpow : Base ^ (ε / 2) ≤ Base ^ ε :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hBase_ge2]) (by linarith only [hε])
    have h1 := mul_le_mul_of_nonneg_left hpow hCs_pos.le
    have h2 : 0 ≤ Real.sqrt F_ϑ * (l2Norm (dyadic N) β) ^ 2 * (l2Norm (dyadic A) ν) ^ 2 * (L : ℝ) * MainO := by
      positivity
    have h3 := mul_le_mul_of_nonneg_right h1 h2
    linarith only [h3]
  have hμ_term : ∀ μ ∈ (Finset.Icc 2 ⌊N⌋₊).filter (fun μ => Nat.Coprime μ (b * ϑ.natAbs)),
      ‖sumSb (b * μ) η M (N / (μ : ℝ)) A Lset ϑ lam (fun h => β (μ * h)) ν‖ ≤
      (C_s * Base ^ (ε / 2) * Real.sqrt F_ϑ * (l2Norm (dyadic A) ν) ^ 2 * (L : ℝ) * MainO) *
        (l2Norm (dyadic (N / (μ : ℝ))) (fun h => β (μ * h))) ^ 2 := by
    intro μ hμ
    obtain ⟨hμI, hμ_cop⟩ := Finset.mem_filter.mp hμ
    have hμ_ge2 : 2 ≤ μ := (Finset.mem_Icc.mp hμI).1
    have hμ_le_fl : μ ≤ ⌊N⌋₊ := (Finset.mem_Icc.mp hμI).2
    have hμ_R : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast (by omega : 1 ≤ μ)
    have hμ_pos : (0 : ℝ) < (μ : ℝ) := by linarith only [hμ_R]
    have hμ_le_N : (μ : ℝ) ≤ N := le_trans (by exact_mod_cast hμ_le_fl) (Nat.floor_le hN_pos.le)
    by_cases hcop_ημ : Nat.Coprime η (b * μ)
    · have hNμ_ge1 : 1 ≤ N / (μ : ℝ) := (one_le_div hμ_pos).mpr hμ_le_N
      have hcop_bμϑ : Nat.Coprime (b * μ) ϑ.natAbs := hcop_bϑ.mul_left hμ_cop.coprime_mul_left_right
      have hsupp_μ : IsSquarefreeSupport (b * μ) ϑ (fun h => β (μ * h)) := by
        intro h hne
        obtain ⟨hsq, hcb, hcϑ⟩ := hsupp (μ * h) hne
        exact ⟨hsq.squarefree_of_dvd (dvd_mul_left h μ),
          (hcb.coprime_dvd_left (dvd_mul_left h μ)).mul_right (squarefree_coprime_of_mul hsq).symm,
          hcϑ.coprime_dvd_left (dvd_mul_left h μ)⟩
      have hSbm := hSb (b * μ) η L M (N / (μ : ℝ)) A Lset ϑ lam (fun h => β (μ * h)) ν
        (Nat.mul_pos hb (by omega)) hη hM hNμ_ge1 hA hϑ hlam hAmp hcop_bμϑ hcop_ημ hcop_ηL hsupp_μ
      have hBase_eq : 2 * ((b * μ : ℕ) : ℝ) * (L : ℝ) * M * (N / (μ : ℝ)) * A = Base := by
        dsimp [Base]; push_cast; field_simp [hμ_pos.ne']
      have hF_eq : 1 + ((Int.natAbs ϑ : ℝ) * A) / (((b * μ : ℕ) : ℝ) * M * (N / (μ : ℝ))) = F_ϑ := by
        dsimp [F_ϑ]; push_cast; congr 1; field_simp [hμ_pos.ne', hM_pos.ne', hN_pos.ne']
      rw [hBase_eq, hF_eq] at hSbm
      have hmu_le := mu_scale_terms_le hb_R hL_R hM hN hA hμ_R
      have hcast_bm : ((b * μ : ℕ) : ℝ) = (b : ℝ) * (μ : ℝ) := by push_cast; rfl
      rw [hcast_bm] at hSbm
      have hstep := hSbm.trans (mul_le_mul_of_nonneg_left hmu_le (by positivity))
      linarith only [hstep]
    · rw [sumSb_eq_zero_of_not_coprime hcop_ημ, norm_zero]
      positivity
  have hSstar_le :
      ‖∑ μ ∈ (Finset.Icc 2 ⌊N⌋₊).filter (fun μ => Nat.Coprime μ (b * ϑ.natAbs)),
        sumSb (b * μ) η M (N / (μ : ℝ)) A Lset ϑ lam (fun h => β (μ * h)) ν‖ ≤
      C_s * C_d * Base ^ ε * Real.sqrt F_ϑ * (l2Norm (dyadic N) β) ^ 2 *
        (l2Norm (dyadic A) ν) ^ 2 * (L : ℝ) * MainO := by
    have hsum_l2 := sum_l2Norm_div_mu_le hN (by positivity : 0 < ε / 2) hCd_pos hDiv β
    have hsub : ∑ μ ∈ (Finset.Icc 2 ⌊N⌋₊).filter (fun μ => Nat.Coprime μ (b * ϑ.natAbs)),
          (l2Norm (dyadic (N / (μ : ℝ))) (fun h => β (μ * h))) ^ 2 ≤
        ∑ μ ∈ Finset.Icc 2 ⌊N⌋₊, (l2Norm (dyadic (N / (μ : ℝ))) (fun h => β (μ * h))) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    have hNpow : N ^ (ε / 2) ≤ Base ^ (ε / 2) := Real.rpow_le_rpow hN_pos.le hN_le_Base (by positivity)
    have hBpow : Base ^ (ε / 2) * Base ^ (ε / 2) = Base ^ ε := by rw [← Real.rpow_add hBase_pos, add_halves]
    calc
      _ ≤ ∑ μ ∈ (Finset.Icc 2 ⌊N⌋₊).filter (fun μ => Nat.Coprime μ (b * ϑ.natAbs)),
            ‖sumSb (b * μ) η M (N / (μ : ℝ)) A Lset ϑ lam (fun h => β (μ * h)) ν‖ := norm_sum_le _ _
      _ ≤ ∑ μ ∈ (Finset.Icc 2 ⌊N⌋₊).filter (fun μ => Nat.Coprime μ (b * ϑ.natAbs)),
            (C_s * Base ^ (ε / 2) * Real.sqrt F_ϑ * (l2Norm (dyadic A) ν) ^ 2 * (L : ℝ) * MainO) *
              (l2Norm (dyadic (N / (μ : ℝ))) (fun h => β (μ * h))) ^ 2 := Finset.sum_le_sum hμ_term
      _ = (C_s * Base ^ (ε / 2) * Real.sqrt F_ϑ * (l2Norm (dyadic A) ν) ^ 2 * (L : ℝ) * MainO) *
            ∑ μ ∈ (Finset.Icc 2 ⌊N⌋₊).filter (fun μ => Nat.Coprime μ (b * ϑ.natAbs)),
              (l2Norm (dyadic (N / (μ : ℝ))) (fun h => β (μ * h))) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (C_s * Base ^ (ε / 2) * Real.sqrt F_ϑ * (l2Norm (dyadic A) ν) ^ 2 * (L : ℝ) * MainO) *
            (C_d * Base ^ (ε / 2) * (l2Norm (dyadic N) β) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (hsub.trans (hsum_l2.trans ?_)) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNpow hCd_pos.le) (sq_nonneg _)
      _ = C_s * C_d * (Base ^ (ε / 2) * Base ^ (ε / 2)) * Real.sqrt F_ϑ *
            (l2Norm (dyadic N) β) ^ 2 * (l2Norm (dyadic A) ν) ^ 2 * (L : ℝ) * MainO := by ring
      _ = _ := by rw [hBpow]
  have hadd_eq :
      C_s * Base ^ ε * Real.sqrt F_ϑ * (l2Norm (dyadic N) β) ^ 2 * (l2Norm (dyadic A) ν) ^ 2 *
        (L : ℝ) * MainO +
      C_s * C_d * Base ^ ε * Real.sqrt F_ϑ * (l2Norm (dyadic N) β) ^ 2 * (l2Norm (dyadic A) ν) ^ 2 *
        (L : ℝ) * MainO =
      C_all * Base ^ ε * Real.sqrt F_ϑ * (l2Norm (dyadic N) β) ^ 2 * (l2Norm (dyadic A) ν) ^ 2 *
        (L : ℝ) * MainO := by dsimp [C_all]; ring
  linarith only [htri, hSb0_le, hSstar_le, hadd_eq]

theorem sumOb_bound_of_parts (hVnz : VNonzeroBoundProp) (hUs : UStarBoundProp) : OffDiagBoundProp := by
  intro ε hε
  obtain ⟨C_e, hCe_pos, hEb⟩ := sumEb_bound hVnz hUs ε hε
  refine ⟨5 * C_e, by positivity, ?_⟩
  intro b L M N A ϑ lam β ν hb hL hM hN hA hϑ hlam hcop_bϑ hsupp
  have hb_R : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hL_R : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  set Base : ℝ := 2 * (b : ℝ) * (L : ℝ) * M * N * A
  set F_ϑ : ℝ := 1 + ((Int.natAbs ϑ : ℝ) * A) / ((b : ℝ) * M * N)
  set MainO : ℝ := ((b : ℝ) ^ (3 / 4 : ℝ) * A * N ^ (5 / 4 : ℝ) * (L : ℝ) ^ (1 / 2 : ℝ)) / M ^ (1 / 2 : ℝ) +
    ((b : ℝ) ^ (1 / 2 : ℝ) * A * (L : ℝ) ^ (5 / 2 : ℝ) * N ^ (7 / 4 : ℝ)) / M +
    (b : ℝ) ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ) * N
  have hMainO_nn : 0 ≤ MainO := by dsimp [MainO]; positivity
  rw [sumOb_eq_sumEb_add_sumEStar,
    sumEStar_eq_sum_sub b M N A (primeDyadic L) ϑ lam β ν (fun ℓ hℓ => (Finset.mem_filter.mp hℓ).2)]
  have htri := norm_add_le (sumEb b 1 M N A (primeDyadic L) ϑ lam β ν)
    (∑ ℓ ∈ (primeDyadic L).filter (fun ℓ => Nat.Coprime ℓ (b * ϑ.natAbs)),
      (sumEb b 1 M N A {1} ϑ lam β ν - sumEb b ℓ M N A {1} ϑ lam β ν))
  have hEb1 := hEb b 1 L M N A (primeDyadic L) ϑ lam β ν hb le_rfl hM hN hA hϑ hlam
    (isAmpSet_primeDyadic hL) hcop_bϑ (Nat.coprime_one_left b) (fun _ _ => Nat.coprime_one_left _) hsupp
  have hE1_le : ∀ η : ℕ, 1 ≤ η → Nat.Coprime η b →
      ‖sumEb b η M N A {1} ϑ lam β ν‖ ≤
      C_e * Base ^ ε * Real.sqrt F_ϑ * (l2Norm (dyadic N) β) ^ 2 * (l2Norm (dyadic A) ν) ^ 2 * MainO := by
    intro η hη hcop_ηb
    have hE := hEb b η 1 M N A {1} ϑ lam β ν hb hη hM hN hA hϑ hlam
      isAmpSet_singleton_one hcop_bϑ hcop_ηb (fun x hx => by
        rw [Finset.mem_singleton.mp hx]; exact Nat.coprime_one_right _) hsupp
    have hBase1 : (2 * (b : ℝ) * ((1 : ℕ) : ℝ) * M * N * A) ^ ε ≤ Base ^ ε := by
      refine Real.rpow_le_rpow (by positivity) ?_ hε.le
      dsimp [Base]; push_cast
      have := mul_le_mul_of_nonneg_left hL_R (by positivity : 0 ≤ 2 * (b : ℝ) * M * N * A)
      linarith only [this]
    have hMain1 :
        (((b : ℝ) ^ (3 / 4 : ℝ) * A * N ^ (5 / 4 : ℝ) * ((1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) / M ^ (1 / 2 : ℝ) +
         ((b : ℝ) ^ (1 / 2 : ℝ) * A * ((1 : ℕ) : ℝ) ^ (5 / 2 : ℝ) * N ^ (7 / 4 : ℝ)) / M +
         (b : ℝ) ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ) * N) ≤ MainO := by
      dsimp [MainO]; push_cast
      rw [Real.one_rpow, Real.one_rpow]
      have hL12 : (1 : ℝ) ≤ (L : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hL_R (by norm_num)
      have hL52 : (1 : ℝ) ≤ (L : ℝ) ^ (5 / 2 : ℝ) := Real.one_le_rpow hL_R (by norm_num)
      have ha : (b : ℝ) ^ (3 / 4 : ℝ) * A * N ^ (5 / 4 : ℝ) * 1 / M ^ (1 / 2 : ℝ) ≤
          (b : ℝ) ^ (3 / 4 : ℝ) * A * N ^ (5 / 4 : ℝ) * (L : ℝ) ^ (1 / 2 : ℝ) / M ^ (1 / 2 : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hL12 (by positivity)
      have hb' : (b : ℝ) ^ (1 / 2 : ℝ) * A * 1 * N ^ (7 / 4 : ℝ) / M ≤
          (b : ℝ) ^ (1 / 2 : ℝ) * A * (L : ℝ) ^ (5 / 2 : ℝ) * N ^ (7 / 4 : ℝ) / M := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL52 (by positivity : 0 ≤ (b : ℝ) ^ (1 / 2 : ℝ) * A))
          (by positivity : 0 ≤ N ^ (7 / 4 : ℝ))
        linarith only [this]
      linarith only [ha, hb']
    refine hE.trans ?_
    have hcast1 : ((1 : ℕ) : ℝ) = 1 := by norm_num
    rw [hcast1, mul_one]
    rw [hcast1] at hBase1
    have h1 := mul_le_mul_of_nonneg_left hBase1 hCe_pos.le
    have h2 := mul_le_mul_of_nonneg_right h1
      (by positivity : 0 ≤ Real.sqrt F_ϑ * (l2Norm (dyadic N) β) ^ 2 * (l2Norm (dyadic A) ν) ^ 2)
    have h3 : C_e * (2 * (b : ℝ) * 1 * M * N * A) ^ ε * Real.sqrt F_ϑ *
          (l2Norm (dyadic N) β) ^ 2 * (l2Norm (dyadic A) ν) ^ 2 ≤
        C_e * Base ^ ε * Real.sqrt F_ϑ * (l2Norm (dyadic N) β) ^ 2 * (l2Norm (dyadic A) ν) ^ 2 := by
      linarith only [h2]
    exact mul_le_mul h3 hMain1 (by positivity) (by positivity)
  have hEstar_le :
      ‖∑ ℓ ∈ (primeDyadic L).filter (fun ℓ => Nat.Coprime ℓ (b * ϑ.natAbs)),
        (sumEb b 1 M N A {1} ϑ lam β ν - sumEb b ℓ M N A {1} ϑ lam β ν)‖ ≤
      4 * C_e * Base ^ ε * Real.sqrt F_ϑ * (l2Norm (dyadic N) β) ^ 2 *
        (l2Norm (dyadic A) ν) ^ 2 * (L : ℝ) * MainO := by
    have hcard : (((primeDyadic L).filter (fun ℓ => Nat.Coprime ℓ (b * ϑ.natAbs))).card : ℝ) ≤ 2 * (L : ℝ) := by
      have h1 : ((primeDyadic L).filter (fun ℓ => Nat.Coprime ℓ (b * ϑ.natAbs))).card ≤
          (primeDyadic L).card := Finset.card_filter_le _ _
      have h2 := isAmpSet_card_le (isAmpSet_primeDyadic hL)
      exact_mod_cast h1.trans h2
    calc
      _ ≤ ∑ ℓ ∈ (primeDyadic L).filter (fun ℓ => Nat.Coprime ℓ (b * ϑ.natAbs)),
            ‖sumEb b 1 M N A {1} ϑ lam β ν - sumEb b ℓ M N A {1} ϑ lam β ν‖ := norm_sum_le _ _
      _ ≤ ∑ _ℓ ∈ (primeDyadic L).filter (fun ℓ => Nat.Coprime ℓ (b * ϑ.natAbs)),
            (2 * C_e * Base ^ ε * Real.sqrt F_ϑ * (l2Norm (dyadic N) β) ^ 2 *
              (l2Norm (dyadic A) ν) ^ 2 * MainO) := by
          refine Finset.sum_le_sum fun ℓ hℓ => ?_
          obtain ⟨hℓp, hcop_ℓ⟩ := Finset.mem_filter.mp hℓ
          have hℓ_pos : 1 ≤ ℓ := (Finset.mem_filter.mp hℓp).2.one_le
          have hℓ_b : Nat.Coprime ℓ b := hcop_ℓ.coprime_mul_right_right
          have h1 := norm_sub_le (sumEb b 1 M N A {1} ϑ lam β ν) (sumEb b ℓ M N A {1} ϑ lam β ν)
          have h2 := hE1_le 1 le_rfl (Nat.coprime_one_left b)
          have h3 := hE1_le ℓ hℓ_pos hℓ_b
          linarith only [h1, h2, h3]
      _ = (((primeDyadic L).filter (fun ℓ => Nat.Coprime ℓ (b * ϑ.natAbs))).card : ℝ) *
            (2 * C_e * Base ^ ε * Real.sqrt F_ϑ * (l2Norm (dyadic N) β) ^ 2 *
              (l2Norm (dyadic A) ν) ^ 2 * MainO) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (L : ℝ)) *
            (2 * C_e * Base ^ ε * Real.sqrt F_ϑ * (l2Norm (dyadic N) β) ^ 2 *
              (l2Norm (dyadic A) ν) ^ 2 * MainO) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring
  linarith only [htri, hEb1, hEstar_le]

end BettinChandee
