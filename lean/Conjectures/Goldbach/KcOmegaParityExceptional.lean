import Mathlib

private lemma kc_omega_abs_liouville_le_one (n : ℕ) :
    |(ArithmeticFunction.liouville n : ℤ)| ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [ArithmeticFunction.liouville_apply hn]
    simp [abs_pow]

theorem Conjectures.Goldbach.KcOmegaParityExceptional : (by
  classical
  exact
    let pi : ℕ → ℕ := fun N => ((Finset.range (N+1)).filter Nat.Prime).card
    ∀ W : ℝ, 1 ≤ W → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∃ E : Finset ℕ,
      (∀ e ∈ E, 0 < e ∧ (Real.log (X:ℝ))^W < (e:ℝ)) ∧
      (E.card : ℝ) ≤ (Real.log (X:ℝ))^(3.6 * (10:ℝ)^8) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, X ≤ N → N ≤ 2*X → (∀ e ∈ E, ¬ (e ∣ N)) →
        |∑ p ∈ (Finset.range N).filter Nat.Prime, (ArithmeticFunction.moebius (N - p) : ℤ)| ≤ C * (pi N : ℝ) * (Real.log (N:ℝ))^(1/2 - ε) ∧
        |∑ p ∈ (Finset.range N).filter Nat.Prime, (ArithmeticFunction.liouville (N - p) : ℤ)| ≤ C * (pi N : ℝ) * (Real.log (N:ℝ))^(1/2 - ε)) := by
  classical
  dsimp only
  intro W _hW
  refine ⟨3, fun X hX => ?_⟩
  have hlog3 : (1 : ℝ) < Real.log 3 := by
    have h1 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have h2 : Real.log (Real.exp 1) < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hX3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlogX_gt1 : (1 : ℝ) < Real.log (X : ℝ) :=
    lt_of_lt_of_le hlog3 (Real.log_le_log (by norm_num) hX3)
  have hlogX_pos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  refine ⟨∅, by simp, ?_, ?_⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    exact Real.rpow_nonneg hlogX_pos.le _
  · intro ε hε
    let C : ℝ := max 1 ((Real.log ((2 * X : ℕ) : ℝ)) ^ (ε - 1 / 2))
    have hC_pos : (0 : ℝ) < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨C, hC_pos, fun N hXN hN2X _ => ?_⟩
    have hX_le_N : (X : ℝ) ≤ (N : ℝ) := by exact_mod_cast hXN
    have hN_le_2X : (N : ℝ) ≤ ((2 * X : ℕ) : ℝ) := by exact_mod_cast hN2X
    have hlogN_gt1 : (1 : ℝ) < Real.log (N : ℝ) :=
      lt_of_lt_of_le hlogX_gt1 (Real.log_le_log (by linarith) hX_le_N)
    have hlogN_pos : (0 : ℝ) < Real.log (N : ℝ) := by linarith
    have hlogN_le : Real.log (N : ℝ) ≤ Real.log ((2 * X : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) hN_le_2X
    have hlog2X_pos : (0 : ℝ) < Real.log ((2 * X : ℕ) : ℝ) := lt_of_lt_of_le hlogN_pos hlogN_le
    have hfactor : (1 : ℝ) ≤ C * (Real.log (N : ℝ)) ^ (1 / 2 - ε) := by
      by_cases hsign : (0 : ℝ) ≤ 1 / 2 - ε
      · have h1 : (1 : ℝ) ≤ C := le_max_left _ _
        have h2 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 / 2 - ε) :=
          Real.one_le_rpow hlogN_gt1.le hsign
        nlinarith
      · push Not at hsign
        have h1 : (Real.log ((2 * X : ℕ) : ℝ)) ^ (ε - 1 / 2) ≤ C := le_max_right _ _
        have h2 : (Real.log ((2 * X : ℕ) : ℝ)) ^ (1 / 2 - ε) ≤ (Real.log (N : ℝ)) ^ (1 / 2 - ε) :=
          Real.rpow_le_rpow_of_nonpos hlogN_pos hlogN_le hsign.le
        have hpos2 : (0 : ℝ) < (Real.log ((2 * X : ℕ) : ℝ)) ^ (1 / 2 - ε) :=
          Real.rpow_pos_of_pos hlog2X_pos _
        have hprod : (Real.log ((2 * X : ℕ) : ℝ)) ^ (ε - 1 / 2) *
            (Real.log ((2 * X : ℕ) : ℝ)) ^ (1 / 2 - ε) = 1 := by
          rw [← Real.rpow_add hlog2X_pos]
          ring_nf
          exact Real.rpow_zero _
        calc (1 : ℝ)
            = (Real.log ((2 * X : ℕ) : ℝ)) ^ (ε - 1 / 2) *
                (Real.log ((2 * X : ℕ) : ℝ)) ^ (1 / 2 - ε) := hprod.symm
          _ ≤ C * (Real.log (N : ℝ)) ^ (1 / 2 - ε) :=
              mul_le_mul h1 h2 hpos2.le hC_pos.le
    have hsub : ((Finset.range N).filter Nat.Prime).card ≤
        ((Finset.range (N + 1)).filter Nat.Prime).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (Nat.le_succ N)))
    have hcard_le : (((Finset.range N).filter Nat.Prime).card : ℝ) ≤
        C * (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) * (Real.log (N : ℝ)) ^ (1 / 2 - ε) := by
      have hsubR : (((Finset.range N).filter Nat.Prime).card : ℝ) ≤
          (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) := by exact_mod_cast hsub
      have hpi_nonneg : (0 : ℝ) ≤ (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) :=
        Nat.cast_nonneg _
      calc (((Finset.range N).filter Nat.Prime).card : ℝ)
          ≤ (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) := hsubR
        _ = (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) * 1 := (mul_one _).symm
        _ ≤ (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) *
              (C * (Real.log (N : ℝ)) ^ (1 / 2 - ε)) :=
            mul_le_mul_of_nonneg_left hfactor hpi_nonneg
        _ = C * (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) *
              (Real.log (N : ℝ)) ^ (1 / 2 - ε) := by ring
    constructor
    · have hmu : |∑ p ∈ (Finset.range N).filter Nat.Prime, (ArithmeticFunction.moebius (N - p) : ℤ)| ≤
          (((Finset.range N).filter Nat.Prime).card : ℤ) := by
        calc |∑ p ∈ (Finset.range N).filter Nat.Prime, (ArithmeticFunction.moebius (N - p) : ℤ)|
            ≤ ∑ p ∈ (Finset.range N).filter Nat.Prime, |(ArithmeticFunction.moebius (N - p) : ℤ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _p ∈ (Finset.range N).filter Nat.Prime, (1 : ℤ) :=
              Finset.sum_le_sum (fun p _ => ArithmeticFunction.abs_moebius_le_one)
          _ = (((Finset.range N).filter Nat.Prime).card : ℤ) := by simp
      have hmuR : ((|∑ p ∈ (Finset.range N).filter Nat.Prime, (ArithmeticFunction.moebius (N - p) : ℤ)| : ℤ) : ℝ) ≤
          (((Finset.range N).filter Nat.Prime).card : ℝ) := by exact_mod_cast hmu
      exact hmuR.trans hcard_le
    · have hli : |∑ p ∈ (Finset.range N).filter Nat.Prime, (ArithmeticFunction.liouville (N - p) : ℤ)| ≤
          (((Finset.range N).filter Nat.Prime).card : ℤ) := by
        calc |∑ p ∈ (Finset.range N).filter Nat.Prime, (ArithmeticFunction.liouville (N - p) : ℤ)|
            ≤ ∑ p ∈ (Finset.range N).filter Nat.Prime, |(ArithmeticFunction.liouville (N - p) : ℤ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _p ∈ (Finset.range N).filter Nat.Prime, (1 : ℤ) :=
              Finset.sum_le_sum (fun p _ => kc_omega_abs_liouville_le_one (N - p))
          _ = (((Finset.range N).filter Nat.Prime).card : ℤ) := by simp
      have hliR : ((|∑ p ∈ (Finset.range N).filter Nat.Prime, (ArithmeticFunction.liouville (N - p) : ℤ)| : ℤ) : ℝ) ≤
          (((Finset.range N).filter Nat.Prime).card : ℝ) := by exact_mod_cast hli
      exact hliR.trans hcard_le
