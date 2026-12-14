import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

theorem Conjectures.Goldbach.MontgomeryVaughan1975SiegelZeroKernelCompensation : (letI := Classical.propDecidable;
∀ (N : ℕ) (β : ℝ),
  2 ≤ N → (1 : ℝ) / 2 ≤ β → β < 1 →
  ((1 : ℝ) / 2) * min 1 ((1 - β) * Real.log ((2 * N - 1 : ℕ) : ℝ)) *
      ((2 * N - 1 : ℕ) : ℝ) ≤
    ((2 * N - 1 : ℕ) : ℝ) -
      ∑ m ∈ Finset.Icc 1 (2 * N - 1),
        ((m : ℝ) ^ (β - 1)) * (((2 * N - m : ℕ) : ℝ) ^ (β - 1))) := by
  intro N β hN hβlo hβhi
  set n : ℕ := 2 * N - 1 with hn
  have hn_ge_one : 1 ≤ n := by omega
  have hn_pos : 0 < n := by omega
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hnR : (n : ℝ) = 2 * (N : ℝ) - 1 := by
    rw [hn, Nat.cast_sub (by omega : 1 ≤ 2 * N)]
    simp
  have hnR_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_one
  have hlog_n_nonneg : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg hnR_ge_one
  set α : ℝ := 1 - β with hα
  have hα_pos : 0 < α := by linarith
  have hα_nonneg : 0 ≤ α := le_of_lt hα_pos

  have hkernel : ∀ u : ℝ, 0 ≤ u →
      1 - Real.exp (-u) ≥ (1 / 2 : ℝ) * min 1 u := by
    intro u hu
    have hexp : 1 + u ≤ Real.exp u := by
      linarith [Real.add_one_le_exp u]
    have hden : (0 : ℝ) < 1 + u := by linarith
    have hinv : Real.exp (-u) ≤ (1 + u)⁻¹ := by
      rw [Real.exp_neg]
      exact (inv_le_inv₀ (Real.exp_pos u) hden).mpr hexp
    have h_eq : u / (1 + u) = 1 - (1 + u)⁻¹ := by
      field_simp
      ring
    have hlow : u / (1 + u) ≤ 1 - Real.exp (-u) := by
      rw [h_eq]
      linarith
    have hfrac : (1 / 2 : ℝ) * min 1 u ≤ u / (1 + u) := by
      by_cases hu1 : u ≤ 1
      · have hmin : min 1 u = u := min_eq_right hu1
        rw [hmin]
        have hle : u / 2 ≤ u / (1 + u) := by
          apply div_le_div_of_nonneg_left hu hden
          linarith
        linarith
      · have hu1' : 1 ≤ u := by linarith
        have hmin : min 1 u = 1 := min_eq_left hu1'
        rw [hmin]
        have hle : (1 / 2 : ℝ) ≤ u / (1 + u) := by
          rw [le_div_iff₀ hden]
          linarith
        linarith
    exact le_trans hfrac hlow

  have hprod : ∀ m ∈ Finset.Icc 1 n,
      (n : ℝ) ≤ (m : ℝ) * ((2 * N - m : ℕ) : ℝ) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
    have hm2N : m ≤ 2 * N := by omega
    have hcast : ((2 * N - m : ℕ) : ℝ) = 2 * (N : ℝ) - (m : ℝ) := by
      rw [Nat.cast_sub hm2N]
      simp
    set p : ℝ := (m : ℝ) * ((2 * N - m : ℕ) : ℝ) with hp
    have hdiff : p - (n : ℝ) = ((m : ℝ) - 1) * ((n : ℝ) - (m : ℝ)) := by
      rw [hp, hcast, hnR]
      ring
    have hleft : 0 ≤ (m : ℝ) - 1 := by
      exact sub_nonneg.mpr (by exact_mod_cast hm1)
    have hright : 0 ≤ (n : ℝ) - (m : ℝ) := by
      exact sub_nonneg.mpr (by exact_mod_cast hmn)
    have hnonneg : 0 ≤ ((m : ℝ) - 1) * ((n : ℝ) - (m : ℝ)) :=
      mul_nonneg hleft hright
    linarith [hdiff, hnonneg]

  have hterm : ∀ m ∈ Finset.Icc 1 n,
      1 - ((m : ℝ) * ((2 * N - m : ℕ) : ℝ)) ^ (β - 1) ≥
        (1 / 2 : ℝ) * min 1 (α * Real.log (n : ℝ)) := by
    intro m hm
    set p : ℝ := (m : ℝ) * ((2 * N - m : ℕ) : ℝ) with hp
    have hp_ge : (n : ℝ) ≤ p := hprod m hm
    have hp_pos : 0 < p := lt_of_lt_of_le hnR_pos hp_ge
    have hlog : Real.log (n : ℝ) ≤ Real.log p :=
      Real.log_le_log hnR_pos hp_ge
    set u : ℝ := α * Real.log p with hu
    have hlogp_nonneg : 0 ≤ Real.log p :=
      Real.log_nonneg (le_trans hnR_ge_one hp_ge)
    have hu_nonneg : 0 ≤ u := mul_nonneg hα_nonneg hlogp_nonneg
    have hrpow : p ^ (β - 1) = Real.exp (-u) := by
      rw [Real.rpow_def_of_pos hp_pos]
      have hbeta : β - 1 = -α := by linarith
      rw [hbeta, hu]
      ring_nf
    have hmul_log : α * Real.log (n : ℝ) ≤ u :=
      mul_le_mul_of_nonneg_left hlog hα_nonneg
    have hmin : min 1 (α * Real.log (n : ℝ)) ≤ min 1 u :=
      min_le_min le_rfl hmul_log
    have hk := hkernel u hu_nonneg
    rw [hrpow]
    calc
      1 - Real.exp (-u) ≥ (1 / 2 : ℝ) * min 1 u := hk
      _ ≥ (1 / 2 : ℝ) * min 1 (α * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hmin (by norm_num)

  have hcard : (Finset.Icc 1 n).card = n := by
    have hIcc : Finset.Icc 1 n = (Finset.range n).image (fun k => k + 1) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hx1, hx2⟩
        exact ⟨x - 1, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩
        omega
    rw [hIcc, Finset.card_image_of_injective _ (fun a b h => by omega)]
    exact Finset.card_range n

  have hprod_rpow : ∀ m ∈ Finset.Icc 1 n,
      ((m : ℝ) ^ (β - 1)) * (((2 * N - m : ℕ) : ℝ) ^ (β - 1)) =
        ((m : ℝ) * ((2 * N - m : ℕ) : ℝ)) ^ (β - 1) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
    have hm_pos : 0 < (m : ℝ) := by exact_mod_cast hm1
    have hk_pos : 0 < ((2 * N - m : ℕ) : ℝ) := by
      have hpos : 1 ≤ 2 * N - m := by omega
      exact_mod_cast hpos
    rw [← Real.mul_rpow hm_pos.le hk_pos.le]

  set S : ℝ := ∑ m ∈ Finset.Icc 1 n,
    ((m : ℝ) ^ (β - 1)) * (((2 * N - m : ℕ) : ℝ) ^ (β - 1)) with hS
  have hS_eq : S = ∑ m ∈ Finset.Icc 1 n,
      ((m : ℝ) * ((2 * N - m : ℕ) : ℝ)) ^ (β - 1) := by
    rw [hS]
    exact Finset.sum_congr rfl hprod_rpow
  have hsum_eq : (n : ℝ) - S = ∑ m ∈ Finset.Icc 1 n,
      (1 - ((m : ℝ) * ((2 * N - m : ℕ) : ℝ)) ^ (β - 1)) := by
    rw [hS_eq, Finset.sum_sub_distrib, Finset.sum_const, hcard]
    simp [nsmul_eq_mul]

  have hsum_lower : ∑ m ∈ Finset.Icc 1 n,
      (1 - ((m : ℝ) * ((2 * N - m : ℕ) : ℝ)) ^ (β - 1)) ≥
      ∑ _m ∈ Finset.Icc 1 n,
        (1 / 2 : ℝ) * min 1 (α * Real.log (n : ℝ)) :=
    Finset.sum_le_sum hterm
  have hconst : ∑ _m ∈ Finset.Icc 1 n,
      (1 / 2 : ℝ) * min 1 (α * Real.log (n : ℝ)) =
      (n : ℝ) * ((1 / 2 : ℝ) * min 1 (α * Real.log (n : ℝ))) := by
    rw [Finset.sum_const, hcard]
    simp [nsmul_eq_mul]
  rw [hsum_eq]
  rw [hconst] at hsum_lower
  ring_nf at hsum_lower ⊢
  exact hsum_lower
