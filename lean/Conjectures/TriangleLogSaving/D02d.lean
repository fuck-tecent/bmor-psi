import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Finset
open scoped BigOperators

namespace D02dAux

private lemma sum_inv_two_pow_le (K : ℕ) :
    ∑ i ∈ Finset.range K, (1 : ℝ) / (2 : ℝ) ^ i ≤ 2 := by
  have heq : ∑ i ∈ Finset.range K, (1 : ℝ) / (2 : ℝ) ^ i = 2 - 2 / (2 : ℝ) ^ K := by
    induction K with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp [hne]; ring
  rw [heq]
  have hnn : (0 : ℝ) ≤ 2 / (2 : ℝ) ^ K := by positivity
  linarith

private lemma sum_mul_inv_two_pow_le (K : ℕ) :
    ∑ i ∈ Finset.range K, (i : ℝ) / (2 : ℝ) ^ i ≤ 2 := by
  have heq : ∑ i ∈ Finset.range K, (i : ℝ) / (2 : ℝ) ^ i = 2 - (2 * (K : ℝ) + 2) / (2 : ℝ) ^ K := by
    induction K with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ, Nat.cast_add, Nat.cast_one]
      have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp [hne]; ring
  rw [heq]
  have hnn : (0 : ℝ) ≤ (2 * (K : ℝ) + 2) / (2 : ℝ) ^ K := by positivity
  linarith

private lemma sum_two_pow_le (K : ℕ) :
    ∑ i ∈ Finset.range K, (2 : ℝ) ^ i ≤ (2 : ℝ) ^ K := by
  have heq : ∑ i ∈ Finset.range K, (2 : ℝ) ^ i = (2 : ℝ) ^ K - 1 := by
    induction K with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  linarith

private lemma sum_inv_four_pow_le (M : ℕ) :
    ∑ r ∈ Finset.range M, ((1 : ℝ) / 4) ^ r ≤ 4 / 3 := by
  have heq : ∑ r ∈ Finset.range M, ((1 : ℝ) / 4) ^ r = 4 / 3 - (4 / 3 : ℝ) * ((1 : ℝ) / 4) ^ M := by
    induction M with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  rw [heq]
  have hnn : (0 : ℝ) ≤ ((1 : ℝ) / 4) ^ M := by positivity
  linarith

private lemma sum_four_neg_Icc_le (i : ℕ) :
    ∑ k ∈ Finset.Icc (-1 : ℤ) ((i : ℤ) - 2), (4 : ℝ) ^ (-k) ≤ 16 / 3 := by
  cases i with
  | zero =>
    have hempty : Finset.Icc (-1 : ℤ) (((0 : ℕ) : ℤ) - 2) = ∅ := by
      ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty]; norm_num
  | succ m =>
    have hbij : Finset.Icc (-1 : ℤ) (((m + 1 : ℕ) : ℤ) - 2) =
        (Finset.range (m + 1)).image (fun r : ℕ => (r : ℤ) - 1) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨(k + 1).toNat, ?_, ?_⟩
        · omega
        · have : 0 ≤ k + 1 := by omega
          have hto := Int.toNat_of_nonneg this
          omega
      · rintro ⟨r, hr, rfl⟩; omega
    rw [hbij, Finset.sum_image (fun a _ b _ hab => by omega)]
    have hrew : ∀ r ∈ Finset.range (m + 1), (4 : ℝ) ^ (-((r : ℤ) - 1)) = 4 * ((1 : ℝ) / 4) ^ r := by
      intro r _
      rw [show -((r : ℤ) - 1) = (1 : ℤ) + (-(r : ℤ)) by ring, zpow_add₀ (by norm_num : (4 : ℝ) ≠ 0),
        zpow_one, zpow_neg, zpow_natCast, one_div_pow, one_div]
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
    have h1 := sum_inv_four_pow_le (m + 1)
    linarith

private lemma card_Icc_int (i : ℕ) :
    ((Finset.Icc (-1 : ℤ) ((i : ℤ) - 2)).card : ℝ) = (i : ℝ) := by
  cases i with
  | zero =>
    have hempty : Finset.Icc (-1 : ℤ) (((0 : ℕ) : ℤ) - 2) = ∅ := by
      ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.card_empty, Nat.cast_zero]
  | succ m =>
    have hbij : Finset.Icc (-1 : ℤ) (((m + 1 : ℕ) : ℤ) - 2) =
        (Finset.range (m + 1)).image (fun r : ℕ => (r : ℤ) - 1) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨(k + 1).toNat, ?_, ?_⟩
        · omega
        · have : 0 ≤ k + 1 := by omega
          have hto := Int.toNat_of_nonneg this
          omega
      · rintro ⟨r, hr, rfl⟩; omega
    rw [hbij, Finset.card_image_of_injective _ (fun a b hab => by omega), Finset.card_range]

end D02dAux

theorem Conjectures.TriangleLogSaving.D02d : (∀ (N K : ℕ) (c1 c2 c4 : ℝ),
  4 ≤ N →
  (2 : ℝ) ^ K ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2 →
  0 ≤ c1 → 0 ≤ c2 → 0 ≤ c4 →
  let Hk : ℕ → ℤ → ℝ := fun i k => (2 : ℝ) ^ ((i : ℤ) - k - 2)
  let errShell : ℝ :=
    ∑ i ∈ Finset.range K,
      ∑ k ∈ (Finset.Icc (-1 : ℤ) ((i : ℤ) - 2)),
        (2 : ℝ) ^ (-k) *
          (16 * (N : ℝ) / Hk i k +
           c2 * Hk i k * (Real.log (N : ℝ)) ^ 4 +
           c4 * (Real.log (N : ℝ)) ^ 3 / Hk i k)
  let errTail : ℝ :=
    ∑ i ∈ Finset.range K, c1 * (N : ℝ) * Real.log (N : ℝ) / (2 : ℝ) ^ i
  errShell + errTail ≤ (128 + 2 * c1 + 2 * c2 + 8 * c4) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
  intro N K c1 c2 c4 hN h2K hc1 hc2 hc4 Hk errShell errTail
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h1; linarith
  have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) := by
    have h4 : (2 : ℝ) ^ 2 ≤ (N : ℝ) := by
      have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      norm_num; linarith
    have h1 : Real.log ((2 : ℝ) ^ 2) ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) h4
    rw [Real.log_pow] at h1; push_cast at h1; linarith
  have hlogN_le_N : Real.log (N : ℝ) ≤ (N : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hN_pos]
  have hlogN_sq_ge1 : 1 ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
  -- Bound errTail ≤ 2 * c1 * N * (log N)^2
  have herrTail : errTail ≤ 2 * c1 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    dsimp only [errTail]
    have hfac : ∑ i ∈ Finset.range K, c1 * (N : ℝ) * Real.log (N : ℝ) / (2 : ℝ) ^ i =
        (c1 * (N : ℝ) * Real.log (N : ℝ)) * ∑ i ∈ Finset.range K, (1 : ℝ) / (2 : ℝ) ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hfac]
    have h1 := mul_le_mul_of_nonneg_left (D02dAux.sum_inv_two_pow_le K)
      (by positivity : 0 ≤ c1 * (N : ℝ) * Real.log (N : ℝ))
    have h2 : 2 * c1 * (N : ℝ) * Real.log (N : ℝ) ≤ 2 * c1 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
      have hnn : 0 ≤ 2 * c1 * (N : ℝ) := by positivity
      have hsq : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
      nlinarith
    linarith
  -- Simplify each summand in errShell
  have hshell_eq : errShell =
      (∑ i ∈ Finset.range K, (64 * (N : ℝ)) * ((i : ℝ) / (2 : ℝ) ^ i)) +
      (∑ i ∈ Finset.range K, (c2 * (Real.log (N : ℝ)) ^ 4 / 4) * (2 : ℝ) ^ i *
        ∑ k ∈ Finset.Icc (-1 : ℤ) ((i : ℤ) - 2), (4 : ℝ) ^ (-k)) +
      (∑ i ∈ Finset.range K, (4 * c4 * (Real.log (N : ℝ)) ^ 3) * ((i : ℝ) / (2 : ℝ) ^ i)) := by
    dsimp only [errShell]
    have hinner : ∀ i ∈ Finset.range K,
        (∑ k ∈ Finset.Icc (-1 : ℤ) ((i : ℤ) - 2),
          (2 : ℝ) ^ (-k) *
            (16 * (N : ℝ) / Hk i k + c2 * Hk i k * (Real.log (N : ℝ)) ^ 4 +
             c4 * (Real.log (N : ℝ)) ^ 3 / Hk i k)) =
        (64 * (N : ℝ)) * ((i : ℝ) / (2 : ℝ) ^ i) +
        (c2 * (Real.log (N : ℝ)) ^ 4 / 4) * (2 : ℝ) ^ i *
          (∑ k ∈ Finset.Icc (-1 : ℤ) ((i : ℤ) - 2), (4 : ℝ) ^ (-k)) +
        (4 * c4 * (Real.log (N : ℝ)) ^ 3) * ((i : ℝ) / (2 : ℝ) ^ i) := by
      intro i _
      have hpt : ∀ k ∈ Finset.Icc (-1 : ℤ) ((i : ℤ) - 2),
          (2 : ℝ) ^ (-k) *
            (16 * (N : ℝ) / Hk i k + c2 * Hk i k * (Real.log (N : ℝ)) ^ 4 +
             c4 * (Real.log (N : ℝ)) ^ 3 / Hk i k) =
          (64 * (N : ℝ) / (2 : ℝ) ^ i) +
          ((c2 * (Real.log (N : ℝ)) ^ 4 / 4) * (2 : ℝ) ^ i) * (4 : ℝ) ^ (-k) +
          (4 * c4 * (Real.log (N : ℝ)) ^ 3 / (2 : ℝ) ^ i) := by
        intro k _
        have h2ne : (2 : ℝ) ≠ 0 := by norm_num
        have hH : Hk i k = (2 : ℝ) ^ i * (2 : ℝ) ^ (-k) / 4 := by
          dsimp only [Hk]
          rw [show (i : ℤ) - k - 2 = (i : ℤ) + (-k) + (-2 : ℤ) by ring,
            zpow_add₀ h2ne, zpow_add₀ h2ne, zpow_natCast]
          norm_num; ring
        have h4k : (4 : ℝ) ^ (-k) = ((2 : ℝ) ^ (-k)) ^ 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← zpow_natCast,
            ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
        have h2i_ne : (2 : ℝ) ^ i ≠ 0 := by positivity
        have h2k_ne : (2 : ℝ) ^ (-k) ≠ 0 := zpow_ne_zero (-k) h2ne
        rw [hH, h4k]
        field_simp [h2i_ne, h2k_ne]
        ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
        D02dAux.card_Icc_int i, ← Finset.mul_sum]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [hshell_eq]
  -- Bound the 3 shell sums
  have hs1 : ∑ i ∈ Finset.range K, (64 * (N : ℝ)) * ((i : ℝ) / (2 : ℝ) ^ i) ≤
      128 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    rw [← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (D02dAux.sum_mul_inv_two_pow_le K) (by positivity : 0 ≤ 64 * (N : ℝ))
    have h2 : 128 * (N : ℝ) ≤ 128 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by nlinarith
    linarith
  have hs2 : ∑ i ∈ Finset.range K, (c2 * (Real.log (N : ℝ)) ^ 4 / 4) * (2 : ℝ) ^ i *
      (∑ k ∈ Finset.Icc (-1 : ℤ) ((i : ℤ) - 2), (4 : ℝ) ^ (-k)) ≤
      2 * c2 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    have hpt : ∀ i ∈ Finset.range K,
        (c2 * (Real.log (N : ℝ)) ^ 4 / 4) * (2 : ℝ) ^ i *
          (∑ k ∈ Finset.Icc (-1 : ℤ) ((i : ℤ) - 2), (4 : ℝ) ^ (-k)) ≤
        (2 * c2 * (Real.log (N : ℝ)) ^ 4) * (2 : ℝ) ^ i := by
      intro i _
      have h1 := mul_le_mul_of_nonneg_left (D02dAux.sum_four_neg_Icc_le i)
        (by positivity : 0 ≤ (c2 * (Real.log (N : ℝ)) ^ 4 / 4) * (2 : ℝ) ^ i)
      have hnn : 0 ≤ c2 * (Real.log (N : ℝ)) ^ 4 * (2 : ℝ) ^ i := by positivity
      linarith
    have h1 := Finset.sum_le_sum hpt
    rw [← Finset.mul_sum] at h1
    have h2 := mul_le_mul_of_nonneg_left (le_trans (D02dAux.sum_two_pow_le K) h2K)
      (by positivity : 0 ≤ 2 * c2 * (Real.log (N : ℝ)) ^ 4)
    have hsimp : 2 * c2 * (Real.log (N : ℝ)) ^ 4 * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) =
        2 * c2 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
      have hne : (Real.log (N : ℝ)) ^ 2 ≠ 0 := by positivity
      field_simp [hne]
    linarith
  have hs3 : ∑ i ∈ Finset.range K, (4 * c4 * (Real.log (N : ℝ)) ^ 3) * ((i : ℝ) / (2 : ℝ) ^ i) ≤
      8 * c4 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    rw [← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (D02dAux.sum_mul_inv_two_pow_le K)
      (by positivity : 0 ≤ 4 * c4 * (Real.log (N : ℝ)) ^ 3)
    have h2 : 8 * c4 * (Real.log (N : ℝ)) ^ 3 ≤ 8 * c4 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
      have hnn : 0 ≤ 8 * c4 * (Real.log (N : ℝ)) ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hlogN_le_N hnn
      linarith
    linarith
  linarith
