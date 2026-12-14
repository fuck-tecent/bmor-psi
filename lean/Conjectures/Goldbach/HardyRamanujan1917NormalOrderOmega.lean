import Mathlib
import Conjectures.Goldbach.Turan1934HardyRamanujanNormalOrderOmega

theorem Conjectures.Goldbach.HardyRamanujan1917NormalOrderOmega : (letI := Classical.propDecidable;
∀ ε : ℝ, ε > 0 → ∀ δ : ℝ, δ > 0 → ∃ N₀ : ℕ, N₀ ≥ 3 ∧ ∀ N : ℕ, N ≥ N₀ →
  ((((Finset.Icc 3 N).filter (fun n : ℕ =>
    |(n.primeFactors.card : ℝ) - Real.log (Real.log (n : ℝ))| >
      ε * Real.log (Real.log (n : ℝ)))).card : ℝ) ≤ δ * (N : ℝ))) := by
  classical
  intro ε hε δ hδ
  obtain ⟨N₁, hN₁16, hTuran⟩ :=
    Conjectures.Goldbach.Turan1934HardyRamanujanNormalOrderOmega.2 (1 / 4 : ℝ) (δ / 2)
      (by norm_num) (by positivity)
  -- Choose N₂ ≥ 16 such that for all n ≥ N₂, (log log n)^(3/4) ≤ ε * log log n
  let M_real : ℝ := max 2 ((1 / ε) ^ (4 : ℕ))
  obtain ⟨N₂, hN₂_gt⟩ := exists_nat_gt (Real.exp (Real.exp M_real))
  let N₂' : ℕ := max N₂ 16
  obtain ⟨N₃, hN₃_gt⟩ := exists_nat_gt ((2 * (N₂' : ℝ)) / δ)
  let N₀ : ℕ := max (max N₁ N₂') N₃
  refine ⟨N₀, by omega, fun N hN => ?_⟩
  let bad := (Finset.Icc 3 N).filter (fun n : ℕ =>
    |(n.primeFactors.card : ℝ) - Real.log (Real.log (n : ℝ))| >
      ε * Real.log (Real.log (n : ℝ)))
  let badLo := bad.filter (fun n : ℕ => n < N₂')
  let badHi := bad.filter (fun n : ℕ => ¬ n < N₂')
  have hcard_split : bad.card = badLo.card + badHi.card := by
    have hunion : bad = badLo ∪ badHi := by
      ext n; simp only [badLo, badHi, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint badLo badHi := by
      rw [Finset.disjoint_left]; intro n h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hlo_sub : badLo ⊆ Finset.range N₂' := by
    intro n hn
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
  have hlo_card : (badLo.card : ℝ) ≤ (N₂' : ℝ) := by
    have := (Finset.card_le_card hlo_sub).trans (by rw [Finset.card_range])
    exact_mod_cast this
  have hlo_bound : (badLo.card : ℝ) ≤ (δ / 2) * (N : ℝ) := by
    have hN3 : (N₃ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hN)
    have hmul : 2 * (N₂' : ℝ) < δ * (N : ℝ) := by
      have h1 := (div_lt_iff₀ hδ).mp hN₃_gt
      have h2 : δ * (N₃ : ℝ) ≤ δ * (N : ℝ) := mul_le_mul_of_nonneg_left hN3 hδ.le
      linarith
    linarith
  let turanSet := (Finset.Icc 16 N).filter (fun n : ℕ =>
    ((Real.log (Real.log (n : ℝ))) ^ ((1 : ℝ) / 2 + 1 / 4)) <
      |(n.primeFactors.card : ℝ) - Real.log (Real.log (n : ℝ))|)
  have hhi_sub : badHi ⊆ turanSet := by
    intro n hn
    obtain ⟨hbad_n, hge_n⟩ := Finset.mem_filter.mp hn
    have hn_ge : N₂' ≤ n := Nat.le_of_not_lt hge_n
    obtain ⟨hIcc_n, hgt_n⟩ := Finset.mem_filter.mp hbad_n
    have hn_le : n ≤ N := (Finset.mem_Icc.mp hIcc_n).2
    have hn16 : 16 ≤ n := le_trans (le_max_right N₂ 16) hn_ge
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn16, hn_le⟩, ?_⟩
    have hn_gt_exp : Real.exp (Real.exp M_real) < (n : ℝ) :=
      lt_of_lt_of_le hN₂_gt (by exact_mod_cast le_trans (le_max_left N₂ 16) hn_ge)
    have hlog_gt : Real.exp M_real < Real.log (n : ℝ) := by
      have h := Real.log_lt_log (Real.exp_pos _) hn_gt_exp
      simpa [Real.log_exp] using h
    have hll_gt : M_real < Real.log (Real.log (n : ℝ)) := by
      have h := Real.log_lt_log (Real.exp_pos _) hlog_gt
      simpa [Real.log_exp] using h
    set L : ℝ := Real.log (Real.log (n : ℝ))
    have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) (le_trans (le_max_left _ _) hll_gt.le)
    have hL_ge : (1 / ε) ^ (4 : ℕ) ≤ L := le_trans (le_max_right _ _) hll_gt.le
    have hpow_le : L ^ ((1 : ℝ) / 2 + 1 / 4) ≤ ε * L := by
      have h1 : (1 / ε) ≤ L ^ ((1 : ℝ) / 4) := by
        have h4 : ((1 / ε) : ℝ) ^ (4 : ℕ) ≤ (L ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) := by
          rw [← Real.rpow_natCast (L ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul hL_pos.le]
          norm_num
          simpa [one_div, inv_pow] using hL_ge
        exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (Real.rpow_nonneg hL_pos.le _) h4
      have h2 : 1 ≤ ε * L ^ ((1 : ℝ) / 4) := by
        have := (div_le_iff₀ hε).mp h1
        linarith
      have h3 : L ^ ((3 : ℝ) / 4) ≤ ε * L := by
        have hsplit : L = L ^ ((1 : ℝ) / 4) * L ^ ((3 : ℝ) / 4) := by
          rw [← Real.rpow_add hL_pos]; norm_num
        calc L ^ ((3 : ℝ) / 4) = 1 * L ^ ((3 : ℝ) / 4) := (one_mul _).symm
          _ ≤ (ε * L ^ ((1 : ℝ) / 4)) * L ^ ((3 : ℝ) / 4) :=
              mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hL_pos.le _)
          _ = ε * (L ^ ((1 : ℝ) / 4) * L ^ ((3 : ℝ) / 4)) := by ring
          _ = ε * L := by rw [← hsplit]
      have hexp : (1 : ℝ) / 2 + 1 / 4 = (3 : ℝ) / 4 := by norm_num
      rwa [hexp]
    exact lt_of_le_of_lt hpow_le hgt_n
  have hhi_bound : (badHi.card : ℝ) ≤ (δ / 2) * (N : ℝ) := by
    have h1 : (badHi.card : ℝ) ≤ (turanSet.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hhi_sub
    have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left N₁ N₂') (le_max_left _ _)) hN
    exact h1.trans (hTuran N hN1)
  have hcast : (bad.card : ℝ) = (badLo.card : ℝ) + (badHi.card : ℝ) := by exact_mod_cast hcard_split
  linarith
