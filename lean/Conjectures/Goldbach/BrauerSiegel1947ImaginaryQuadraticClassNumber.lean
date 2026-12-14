import Mathlib
import Conjectures.Goldbach.Siegel1935L1ChiLowerBound
import Conjectures.Goldbach.BrauerSiegel1947ImaginaryQuadraticClassNumber.LSeriesAndForms
import Conjectures.Goldbach.BrauerSiegel1947ImaginaryQuadraticClassNumber.ClassNumberFormula

theorem Conjectures.Goldbach.BrauerSiegel1947ImaginaryQuadraticClassNumber : (letI := Classical.propDecidable;
∀ (ε : ℝ), 0 < ε →
  ∃ (D₀ : ℕ), ∀ (d : ℕ), D₀ ≤ d → Squarefree d → d % 4 = 3 →
    let h : ℕ := ((Finset.Icc (1 : ℤ) (d : ℤ) ×ˢ
      (Finset.Icc (-(d : ℤ)) (d : ℤ) ×ˢ Finset.Icc (1 : ℤ) (d : ℤ))).filter
      (fun t =>
        let a := t.1; let b := t.2.1; let c := t.2.2;
        b ^ 2 - 4 * a * c = -(d : ℤ) ∧
        |b| ≤ a ∧ a ≤ c ∧
        ((|b| = a ∨ a = c) → 0 ≤ b) ∧
        Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1)).card;
    (d : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (h : ℝ) ∧
    (h : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / 2 + ε)) := by
  intro ε hε
  obtain ⟨C, hC_pos, hSiegel⟩ :=
    Conjectures.Goldbach.Siegel1935L1ChiLowerBound (ε / 2) (by linarith)
  let D₁ : ℕ := ⌈(Real.pi / C) ^ (2 / ε)⌉₊ + 1
  let D₂ : ℕ := ⌈((2 + 2 / ε) / Real.pi) ^ (2 / ε)⌉₊ + 1
  refine ⟨max 5 (max D₁ D₂), fun d hd hsq hd4 => ?_⟩
  have hd5 : 5 ≤ d := le_trans (le_max_left _ _) hd
  have hd3 : 3 < d := by omega
  have hdD1 : D₁ ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd
  have hdD2 : D₂ ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  obtain ⟨L, hL_tend, hL_ub, hh_eq⟩ :=
    BrauerSiegel1947.dirichlet_class_number_formula hd3 hsq hd4
  suffices hsuff : (d : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ ((BrauerSiegel1947.ReducedFormSet d).card : ℝ) ∧
      ((BrauerSiegel1947.ReducedFormSet d).card : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / 2 + ε) by
    dsimp only
    convert hsuff using 2 <;> congr 1
  rw [hh_eq]
  have hsqrt_eq : Real.sqrt (d : ℝ) = (d : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow (d : ℝ)
  have hL_lb : C * (d : ℝ) ^ (-(ε / 2)) ≤ L :=
    hSiegel d (by omega) (BrauerSiegel1947.chi d)
      (BrauerSiegel1947.chi_one d)
      (BrauerSiegel1947.chi_mul d)
      (BrauerSiegel1947.chi_add_period d)
      (fun _ h => BrauerSiegel1947.chi_coprime_pm1 h)
      (fun _ h => BrauerSiegel1947.chi_not_coprime_zero (by omega) h)
      (BrauerSiegel1947.chi_neg_one_exists hd4)
      L hL_tend
  constructor
  · -- Lower bound: d^(1/2 - ε) ≤ (√d / π) * L
    have hD1_r : (Real.pi / C) ^ (2 / ε) ≤ (d : ℝ) := by
      have h1 : (Real.pi / C) ^ (2 / ε) ≤ (⌈(Real.pi / C) ^ (2 / ε)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈(Real.pi / C) ^ (2 / ε)⌉₊ : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast (show ⌈(Real.pi / C) ^ (2 / ε)⌉₊ ≤ d by omega)
      linarith
    have hpow_ge : Real.pi / C ≤ (d : ℝ) ^ (ε / 2) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hD1_r (by linarith : (0 : ℝ) ≤ ε / 2)
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ Real.pi / C),
        show (2 / ε) * (ε / 2) = 1 by field_simp [hε.ne'], Real.rpow_one] at h1
      exact h1
    have hC_pi : (d : ℝ) ^ (-(ε / 2)) ≤ C / Real.pi := by
      rw [Real.rpow_neg hd_pos.le, inv_le_comm₀ (Real.rpow_pos_of_pos hd_pos _) (by positivity), inv_div]
      exact hpow_ge
    calc (d : ℝ) ^ ((1 : ℝ) / 2 - ε)
        = (d : ℝ) ^ ((1 : ℝ) / 2) * ((d : ℝ) ^ (-(ε / 2)) * (d : ℝ) ^ (-(ε / 2))) := by
          rw [← Real.rpow_add hd_pos, ← Real.rpow_add hd_pos]
          congr 1; ring
      _ ≤ (d : ℝ) ^ ((1 : ℝ) / 2) * ((C / Real.pi) * (d : ℝ) ^ (-(ε / 2))) := by
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hd_pos.le _)
          exact mul_le_mul_of_nonneg_right hC_pi (Real.rpow_nonneg hd_pos.le _)
      _ = (Real.sqrt (d : ℝ) / Real.pi) * (C * (d : ℝ) ^ (-(ε / 2))) := by
          rw [hsqrt_eq]; ring
      _ ≤ Real.sqrt (d : ℝ) / Real.pi * L :=
          mul_le_mul_of_nonneg_left hL_lb (div_nonneg (Real.sqrt_nonneg _) Real.pi_pos.le)
  · -- Upper bound: (√d / π) * L ≤ d^(1/2 + ε)
    have hlog_le : Real.log (d : ℝ) ≤ (2 / ε) * (d : ℝ) ^ (ε / 2) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hd_pos (ε / 2))
      rw [Real.log_rpow hd_pos] at h1
      have h2 : (ε / 2) * Real.log (d : ℝ) ≤ (d : ℝ) ^ (ε / 2) := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 / ε by positivity)
      have h4 : (2 / ε) * ((ε / 2) * Real.log (d : ℝ)) = Real.log (d : ℝ) := by
        field_simp [hε.ne']
      linarith
    have h1le_rpow : (1 : ℝ) ≤ (d : ℝ) ^ (ε / 2) := Real.one_le_rpow hd_ge1 (by linarith)
    have hL_le_rpow : L ≤ (2 + 2 / ε) * (d : ℝ) ^ (ε / 2) := by
      calc L ≤ 2 + Real.log (d : ℝ) := hL_ub
        _ ≤ 2 * (d : ℝ) ^ (ε / 2) + (2 / ε) * (d : ℝ) ^ (ε / 2) := by linarith
        _ = (2 + 2 / ε) * (d : ℝ) ^ (ε / 2) := by ring
    have hD2_r : ((2 + 2 / ε) / Real.pi) ^ (2 / ε) ≤ (d : ℝ) := by
      have h1 : ((2 + 2 / ε) / Real.pi) ^ (2 / ε) ≤
          (⌈((2 + 2 / ε) / Real.pi) ^ (2 / ε)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈((2 + 2 / ε) / Real.pi) ^ (2 / ε)⌉₊ : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast (show ⌈((2 + 2 / ε) / Real.pi) ^ (2 / ε)⌉₊ ≤ d by omega)
      linarith
    have hpow_ge2 : (2 + 2 / ε) / Real.pi ≤ (d : ℝ) ^ (ε / 2) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hD2_r (by linarith : (0 : ℝ) ≤ ε / 2)
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (2 + 2 / ε) / Real.pi),
        show (2 / ε) * (ε / 2) = 1 by field_simp [hε.ne'], Real.rpow_one] at h1
      exact h1
    calc Real.sqrt (d : ℝ) / Real.pi * L
        ≤ Real.sqrt (d : ℝ) / Real.pi * ((2 + 2 / ε) * (d : ℝ) ^ (ε / 2)) :=
          mul_le_mul_of_nonneg_left hL_le_rpow (div_nonneg (Real.sqrt_nonneg _) Real.pi_pos.le)
      _ = (d : ℝ) ^ ((1 : ℝ) / 2) * (((2 + 2 / ε) / Real.pi) * (d : ℝ) ^ (ε / 2)) := by
          rw [hsqrt_eq]; ring
      _ ≤ (d : ℝ) ^ ((1 : ℝ) / 2) * ((d : ℝ) ^ (ε / 2) * (d : ℝ) ^ (ε / 2)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hd_pos.le _)
          exact mul_le_mul_of_nonneg_right hpow_ge2 (Real.rpow_nonneg hd_pos.le _)
      _ = (d : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
          rw [← Real.rpow_add hd_pos, ← Real.rpow_add hd_pos]
          congr 1; ring
