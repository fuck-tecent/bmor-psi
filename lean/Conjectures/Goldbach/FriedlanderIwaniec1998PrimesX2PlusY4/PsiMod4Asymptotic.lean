import Mathlib
import Main
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.GRHPrimeAP
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.ComparisonSequenceWeighted

/-!
# Unconditional Prime-Weighted Asymptotic for the Friedlander-Iwaniec Comparison Sequence

Combines `LFunction_eq_zero_re` from `Main` with `psiAP_grh_bound` from
`Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.GRHPrimeAP` at modulus `q = 4, a = 1`
to discharge the `psi(x; 4, 1) = (1/2 + o(1)) * x` hypothesis in
`fiCompWeight_vonMangoldt_asymptotic_of_psi_mod4`, establishing unconditionally that
`∑_{n ≤ x} fiCompWeight n * Λ(n) = (cFI + o(1)) * x^(3/4)`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators

/-- Explicit `O(x^(25/32))` error bound for `ψ(x; 4, 1)` from the precompiled GRH library. -/
theorem psi_mod4_one_bound :
    ∃ C_psi : ℝ, 0 < C_psi ∧ ∀ x : ℝ, 1 ≤ x →
      |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % 4 = 1),
          ArithmeticFunction.vonMangoldt n - x / 2| ≤
        C_psi * x ^ ((25 : ℝ) / 32) := by
  obtain ⟨C_ap, hCap_pos, hbound⟩ :=
    Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.psiAP_grh_bound
      LFunction_eq_zero_re
  refine ⟨C_ap * (Real.log 4 + 1), ?_, ?_⟩
  · have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  · intro x hx
    have h4 : 1 ≤ (4 : ℕ) := by norm_num
    have hcop : Nat.Coprime 1 4 := Nat.coprime_one_left 4
    have h := hbound 4 1 h4 hcop x hx
    have htot : (Nat.totient 4 : ℝ) = 2 := by
      have : Nat.totient 4 = 2 := by decide
      exact_mod_cast this
    have hpsi_eq :
        Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.psiAP 4 1 x =
          ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % 4 = 1),
            ArithmeticFunction.vonMangoldt n := by
      unfold Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.psiAP
      rfl
    rw [hpsi_eq, htot] at h
    simpa [Nat.cast_ofNat] using h

/-- Little-o form `|ψ(x; 4, 1) - x / 2| ≤ ε * x` for sufficiently large `x`. -/
theorem psi_mod4_one_asymptotic :
    ∀ ε > 0, ∃ X₀ : ℝ, ∀ x ≥ X₀,
      |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % 4 = 1),
          ArithmeticFunction.vonMangoldt n - x / 2| ≤ ε * x := by
  obtain ⟨C_psi, hC_pos, hbound⟩ := psi_mod4_one_bound
  intro ε hε
  set B : ℝ := max 1 ((C_psi / ε) ^ ((32 : ℝ) / 7))
  refine ⟨B, fun x hx => ?_⟩
  have hB_ge1 : 1 ≤ B := le_max_left _ _
  have hx_ge1 : 1 ≤ x := hB_ge1.trans hx
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx_ge1
  have h1 := hbound x hx_ge1
  have hratio_le : C_psi / ε ≤ x ^ ((7 : ℝ) / 32) := by
    have hleB : (C_psi / ε) ^ ((32 : ℝ) / 7) ≤ x := (le_max_right _ _).trans hx
    have hpow := Real.rpow_le_rpow (by positivity) hleB (by norm_num : (0 : ℝ) ≤ 7 / 32)
    rw [← Real.rpow_mul (by positivity)] at hpow
    norm_num at hpow
    exact hpow
  have hC_le : C_psi ≤ ε * x ^ ((7 : ℝ) / 32) := by
    have := (div_le_iff₀ hε).mp hratio_le
    linarith
  have hx_split : x ^ ((7 : ℝ) / 32) * x ^ ((25 : ℝ) / 32) = x := by
    rw [← Real.rpow_add hx_pos]
    norm_num
  calc |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % 4 = 1),
          ArithmeticFunction.vonMangoldt n - x / 2|
      ≤ C_psi * x ^ ((25 : ℝ) / 32) := h1
    _ ≤ (ε * x ^ ((7 : ℝ) / 32)) * x ^ ((25 : ℝ) / 32) :=
        mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hx_pos.le _)
    _ = ε * (x ^ ((7 : ℝ) / 32) * x ^ ((25 : ℝ) / 32)) := by ring
    _ = ε * x := by rw [hx_split]

/-- Unconditional prime-weighted asymptotic for `fiCompWeight`:
`(∑_{n ≤ x} fiCompWeight n * Λ(n)) / x^(3/4) → cFI`. -/
theorem fiCompWeight_vonMangoldt_tendsto :
    Filter.Tendsto
      (fun x : ℝ =>
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, fiCompWeight n * ArithmeticFunction.vonMangoldt n) /
          x ^ ((3 : ℝ) / 4))
      Filter.atTop (nhds cFI) :=
  fiCompWeight_vonMangoldt_asymptotic_of_psi_mod4 psi_mod4_one_asymptotic

/-- Epsilon-threshold form of `fiCompWeight_vonMangoldt_tendsto` matching
`frozen_parts_B_and_C_of_odd_vonMangoldt_asymptotic`. -/
theorem fiCompWeight_vonMangoldt_eps_bound :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 4 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, fiCompWeight n * ArithmeticFunction.vonMangoldt n) -
        cFI * (x ^ ((3 : ℝ) / 4))| ≤ ε * (x ^ ((3 : ℝ) / 4)) := by
  intro ε hε
  have ht := Metric.tendsto_atTop.mp fiCompWeight_vonMangoldt_tendsto ε hε
  rcases ht with ⟨X₁, hX₁⟩
  refine ⟨max 4 X₁, le_max_left 4 X₁, fun x hx => ?_⟩
  have hx4 : 4 ≤ x := (le_max_left 4 X₁).trans hx
  have hx_pos : 0 < x := by linarith
  have hx34_pos : 0 < x ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hx_pos _
  have hdist := hX₁ x ((le_max_right 4 X₁).trans hx)
  rw [Real.dist_eq] at hdist
  have hrew :
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, fiCompWeight n * ArithmeticFunction.vonMangoldt n) /
        x ^ ((3 : ℝ) / 4) - cFI =
      ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, fiCompWeight n * ArithmeticFunction.vonMangoldt n) -
        cFI * (x ^ ((3 : ℝ) / 4))) / x ^ ((3 : ℝ) / 4) := by
    field_simp [hx34_pos.ne']
  rw [hrew, abs_div, abs_of_pos hx34_pos, div_lt_iff₀ hx34_pos] at hdist
  exact hdist.le

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
