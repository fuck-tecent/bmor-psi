import Mathlib
import Main
import Conjectures.Goldbach.GrhGoldbachExceptionDensity

namespace Conjectures.Goldbach.Shnirelmann1930PositiveDensitySumOfTwoPrimesAux

theorem main (hE : ∃ (C : ℝ) (X₀ : ℕ), 0 < C ∧ ∀ X : ℕ, X₀ ≤ X →
      ((((Finset.range (X + 1)).filter (fun n =>
        4 ≤ n ∧ n % 2 = 0 ∧ ((Finset.range (n + 1)).filter (fun p =>
          Nat.Prime p ∧ Nat.Prime (n - p))).card = 0)).card : ℕ) : ℝ) ≤
        C * (X : ℝ) ^ ((1 / 2 : ℝ) + 1 / 4))
    (inst : DecidablePred (fun n : ℕ => ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n)) :
    ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, 4 ≤ N0 ∧
      ∀ N : ℕ, N0 ≤ N →
        c * (N : ℝ) ≤
          ((@Finset.filter ℕ (fun n : ℕ =>
            ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n) inst (Finset.Icc 4 N)).card : ℝ) := by
  obtain ⟨C, X₀, hC, hb⟩ := hE
  refine ⟨1 / 8, by norm_num, max (max X₀ 12) ⌈(4 * C) ^ 4⌉₊,
    le_trans (by norm_num : 4 ≤ 12) (le_trans (le_max_right X₀ 12) (le_max_left _ _)), ?_⟩
  intro N hN
  have hX : X₀ ≤ N := le_trans (le_trans (le_max_left X₀ 12) (le_max_left _ _)) hN
  have h12 : 12 ≤ N := le_trans (le_trans (le_max_right X₀ 12) (le_max_left _ _)) hN
  have hceil : ⌈(4 * C) ^ 4⌉₊ ≤ N := le_trans (le_max_right _ _) hN
  have hNr : (4 * C) ^ 4 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have h12r : (12 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h12
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have h4C : 4 * C ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hNr (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have e : ((4 * C) ^ 4) ^ (1 / 4 : ℝ) = 4 * C := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rwa [e] at h
  have hsplit : (N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = N := by
    rw [← Real.rpow_add hN0]
    norm_num
  have h34 : 0 ≤ (N : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_nonneg hN0.le _
  have hCN : C * (N : ℝ) ^ (3 / 4 : ℝ) ≤ (N : ℝ) / 4 := by
    have h := mul_le_mul_of_nonneg_left h4C h34
    rw [hsplit] at h
    linarith
  obtain ⟨G, hG⟩ : ∃ G : Finset ℕ, G = @Finset.filter ℕ (fun n : ℕ =>
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n) inst (Finset.Icc 4 N) := ⟨_, rfl⟩
  rw [← hG]
  have hbad := hb N hX
  have e34 : (1 / 2 : ℝ) + 1 / 4 = 3 / 4 := by norm_num
  rw [e34] at hbad
  obtain ⟨Bad, hBad⟩ : ∃ Bad : Finset ℕ, Bad = (Finset.range (N + 1)).filter (fun n =>
      4 ≤ n ∧ n % 2 = 0 ∧ ((Finset.range (n + 1)).filter (fun p =>
        Nat.Prime p ∧ Nat.Prime (n - p))).card = 0) := ⟨_, rfl⟩
  rw [← hBad] at hbad
  have himg : (Finset.Icc 2 (N / 2)).image (fun k => 2 * k) ⊆ G ∪ Bad := by
    intro n hn
    rw [Finset.mem_image] at hn
    obtain ⟨k, hk, rfl⟩ := hn
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_union]
    by_cases hrep : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k
    · left
      rw [hG, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, hrep⟩
    · right
      rw [hBad, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, by omega, by omega, ?_⟩
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp hpp
      rw [Finset.mem_range] at hp
      exact hrep ⟨p, 2 * k - p, hpp.1, hpp.2, by omega⟩
  have hcard_img : ((Finset.Icc 2 (N / 2)).image (fun k => 2 * k)).card = N / 2 - 1 := by
    rw [Finset.card_image_of_injective _
      (fun a b h => Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) h), Nat.card_Icc]
    omega
  have hle := (Finset.card_le_card himg).trans (Finset.card_union_le G Bad)
  rw [hcard_img] at hle
  have hle' : ((N / 2 - 1 : ℕ) : ℝ) ≤ (G.card : ℝ) + (Bad.card : ℝ) := by exact_mod_cast hle
  have hhalf : (N : ℝ) ≤ 2 * ((N / 2 - 1 : ℕ) : ℝ) + 3 := by
    exact_mod_cast (by omega : N ≤ 2 * (N / 2 - 1) + 3)
  linarith

end Conjectures.Goldbach.Shnirelmann1930PositiveDensitySumOfTwoPrimesAux

theorem Conjectures.Goldbach.Shnirelmann1930PositiveDensitySumOfTwoPrimes : (letI := Classical.propDecidable;
∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, 4 ≤ N0 ∧
  ∀ N : ℕ, N0 ≤ N →
    c * (N : ℝ) ≤
      (((Finset.Icc 4 N).filter (fun n : ℕ =>
        ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n)).card : ℝ)) := by
  exact Conjectures.Goldbach.Shnirelmann1930PositiveDensitySumOfTwoPrimesAux.main
    (Conjectures.Goldbach.GrhGoldbachExceptionDensity LFunction_eq_zero_re (1 / 4) (by norm_num)) _
