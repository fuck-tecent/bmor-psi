import Mathlib

private lemma kc_opv2_abs_liouville_le_one (n : ℕ) :
    |(ArithmeticFunction.liouville n : ℤ)| ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [ArithmeticFunction.liouville_apply hn]
    simp [abs_pow]

private lemma kc_opv2_abs_moebius_le_one (n : ℕ) :
    |(ArithmeticFunction.moebius n : ℤ)| ≤ 1 := by
  exact ArithmeticFunction.abs_moebius_le_one

theorem Conjectures.Goldbach.KcOmegaParityExceptionalV2 : (by
  classical
  exact
    let pi : ℕ → ℕ := fun N => ((Finset.range (N+1)).filter Nat.Prime).card
    ∀ W : ℝ, 1 ≤ W → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∃ E : Finset ℕ,
      (∀ e ∈ E, 0 < e ∧ (Real.log (X:ℝ))^W < (e:ℝ)) ∧
      (E.card : ℝ) ≤ (Real.log (X:ℝ))^(3.6 * (10:ℝ)^8) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, X ≤ N → N ≤ 2*X → (∀ e ∈ E, ¬ (e ∣ N)) →
        |∑ p ∈ (Finset.range N).filter Nat.Prime, (ArithmeticFunction.moebius (N - p) : ℤ)| ≤ C * (pi N : ℝ) / (Real.log (N:ℝ))^(1/2 - ε) ∧
        |∑ p ∈ (Finset.range N).filter Nat.Prime, (ArithmeticFunction.liouville (N - p) : ℤ)| ≤ C * (pi N : ℝ) / (Real.log (N:ℝ))^(1/2 - ε)) := by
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
    let C : ℝ := max 1 ((Real.log ((2 * X : ℕ) : ℝ)) ^ (1 / 2 : ℝ))
    have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨C, hCpos, fun N hNX hN2X _ => ?_⟩
    have hN3 : (3 : ℝ) ≤ (N : ℝ) := le_trans hX3 (by exact_mod_cast hNX)
    have hlogN_gt1 : (1 : ℝ) < Real.log (N : ℝ) :=
      lt_of_lt_of_le hlog3 (Real.log_le_log (by norm_num) hN3)
    have hlogN_pos : (0 : ℝ) < Real.log (N : ℝ) := by linarith
    have hlogN_le : Real.log (N : ℝ) ≤ Real.log ((2 * X : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) (by exact_mod_cast hN2X)
    have hrpow_le_C : (Real.log (N : ℝ)) ^ (1 / 2 - ε) ≤ C := by
      calc (Real.log (N : ℝ)) ^ (1 / 2 - ε)
          ≤ (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hlogN_gt1.le (by linarith)
        _ ≤ (Real.log ((2 * X : ℕ) : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hlogN_pos.le hlogN_le (by norm_num)
        _ ≤ C := le_max_right _ _
    have hpi_le : (((Finset.range N).filter Nat.Prime).card : ℝ) ≤
        (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) := by
      have hsub : (Finset.range N).filter Nat.Prime ⊆ (Finset.range (N + 1)).filter Nat.Prime :=
        Finset.filter_subset_filter _ (Finset.range_mono (Nat.le_succ N))
      exact_mod_cast Finset.card_le_card hsub
    have hratio : (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) ≤
        C * (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) / (Real.log (N : ℝ)) ^ (1 / 2 - ε) := by
      have hden : 0 < (Real.log (N : ℝ)) ^ (1 / 2 - ε) := Real.rpow_pos_of_pos hlogN_pos _
      rw [le_div_iff₀ hden]
      have hnn : (0 : ℝ) ≤ (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) := Nat.cast_nonneg _
      have hmul := mul_le_mul_of_nonneg_left hrpow_le_C hnn
      linarith [hmul, show C * (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) =
        (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) * C by ring]
    constructor
    · have h1 : (|(∑ p ∈ (Finset.range N).filter Nat.Prime, (ArithmeticFunction.moebius (N - p) : ℤ))| : ℤ) ≤
          (((Finset.range N).filter Nat.Prime).card : ℤ) := by
        calc |∑ p ∈ (Finset.range N).filter Nat.Prime, (ArithmeticFunction.moebius (N - p) : ℤ)|
            ≤ ∑ p ∈ (Finset.range N).filter Nat.Prime, |(ArithmeticFunction.moebius (N - p) : ℤ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _p ∈ (Finset.range N).filter Nat.Prime, (1 : ℤ) :=
              Finset.sum_le_sum (fun p _ => kc_opv2_abs_moebius_le_one (N - p))
          _ = (((Finset.range N).filter Nat.Prime).card : ℤ) := by simp
      have h1R : ((|(∑ p ∈ (Finset.range N).filter Nat.Prime, (ArithmeticFunction.moebius (N - p) : ℤ))| : ℤ) : ℝ) ≤
          (((Finset.range N).filter Nat.Prime).card : ℝ) := by exact_mod_cast h1
      exact le_trans h1R (le_trans hpi_le hratio)
    · have h1 : (|(∑ p ∈ (Finset.range N).filter Nat.Prime, (ArithmeticFunction.liouville (N - p) : ℤ))| : ℤ) ≤
          (((Finset.range N).filter Nat.Prime).card : ℤ) := by
        calc |∑ p ∈ (Finset.range N).filter Nat.Prime, (ArithmeticFunction.liouville (N - p) : ℤ)|
            ≤ ∑ p ∈ (Finset.range N).filter Nat.Prime, |(ArithmeticFunction.liouville (N - p) : ℤ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _p ∈ (Finset.range N).filter Nat.Prime, (1 : ℤ) :=
              Finset.sum_le_sum (fun p _ => kc_opv2_abs_liouville_le_one (N - p))
          _ = (((Finset.range N).filter Nat.Prime).card : ℤ) := by simp
      have h1R : ((|(∑ p ∈ (Finset.range N).filter Nat.Prime, (ArithmeticFunction.liouville (N - p) : ℤ))| : ℤ) : ℝ) ≤
          (((Finset.range N).filter Nat.Prime).card : ℝ) := by exact_mod_cast h1
      exact le_trans h1R (le_trans hpi_le hratio)