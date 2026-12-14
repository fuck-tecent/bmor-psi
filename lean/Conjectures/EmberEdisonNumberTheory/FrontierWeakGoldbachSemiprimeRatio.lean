import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeRatio :
    (by
  classical
  exact (∀ γ : ℝ, 0 < γ → γ < 1 / 2 → ∀ θ : ℝ, γ < θ →
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      (((Finset.Icc X (2 * X)).filter fun n =>
        Even n ∧ ¬ ∃ p r q : ℕ, p.Prime ∧ r.Prime ∧ q.Prime ∧ n = p + r*q ∧
          ⌈(X : ℝ) ^ γ⌉₊ ≤ r ∧ r < 2 * ⌈(X : ℝ) ^ γ⌉₊ ∧
          r*q ∈ Finset.Ioc (X / 4) (X / 2)).card : ℝ) ≤ C * (X : ℝ) ^ θ) →
    ∀ a ε : ℝ, 1 < a → 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
        (((Finset.Icc X (2 * X)).filter fun n =>
        Even n ∧ ¬ ∃ p r q : ℕ, p.Prime ∧ r.Prime ∧ q.Prime ∧ n = p + r*q ∧
          (r : ℝ) ≤ (q : ℝ) ^ (a - 1) ∧ r*q ∈ Finset.Ioc (X / 4) (X / 2)).card : ℝ) ≤ C * (X : ℝ) ^ ε) := by
  classical
  intro hInterval a ε ha hε
  let γ := min (ε / 2) (min (1 / 4) ((a - 1) / (2 * a)))
  have ha₀ : 0 < a := by linarith
  have hγ : 0 < γ := lt_min (by linarith) (lt_min (by norm_num) (div_pos (by linarith) (by positivity)))
  have hγ₁ : γ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hγε : γ < ε := (min_le_left _ _).trans_lt (by linarith)
  have hγa : γ * a ≤ (a - 1) / 2 := by
    have h := (min_le_right (ε / 2) (min (1 / 4) ((a - 1) / (2 * a)))).trans (min_le_right _ _)
    have h' := (le_div_iff₀ (show 0 < 2 * a by positivity)).mp h
    linarith only [h']
  have hδ : 0 < (1 - γ) * (a - 1) - γ := by nlinarith only [hγa, ha]
  obtain ⟨C, hC, hcount⟩ := hInterval γ hγ (by linarith) ε hγε
  let δ := (1 - γ) * (a - 1) - γ
  have hδ₀ : 0 < δ := hδ
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop hδ₀).eventually_ge_atTop (4 * (16 : ℝ) ^ (a - 1)))
  let X₀ : ℕ := max 3 ⌈Y⌉₊
  refine ⟨C + 2 * (X₀ : ℝ) + 1, by positivity, ?_⟩
  intro X hX
  have hx₁ : 1 ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hx : 0 < (X : ℝ) := by linarith
  have hfactor : 1 ≤ (X : ℝ) ^ ε := Real.one_le_rpow hx₁ hε.le
  by_cases hx₀ : X₀ ≤ X
  · have hlarge : 4 * (16 : ℝ) ^ (a - 1) ≤ (X : ℝ) ^ δ :=
      hY _ ((Nat.le_ceil Y).trans (Nat.cast_le.mpr ((le_max_right 3 ⌈Y⌉₊).trans hx₀)))
    have hratio (r q : ℕ) (hr : r.Prime)
        (hrUpper : r < 2 * ⌈(X : ℝ)^γ⌉₊) (hprod : r * q ∈ Finset.Ioc (X / 4) (X / 2)) :
        (r : ℝ) ≤ (q : ℝ) ^ (a - 1) := by
      have hpow : 1 ≤ (X : ℝ)^γ := Real.one_le_rpow hx₁ hγ.le
      have hr₁ : (r : ℝ) ≤ 4 * (X : ℝ)^γ := by
        have hc := Nat.ceil_lt_add_one (show 0 ≤ (X : ℝ)^γ by positivity)
        have hu : (r : ℝ) < 2 * (⌈(X : ℝ)^γ⌉₊ : ℝ) := by exact_mod_cast hrUpper
        linarith only [hpow, hc, hu]
      have hXmul : X ≤ 4 * (r*q) := by
        have hlo := (Finset.mem_Ioc.mp hprod).1
        omega
      have hre : (X : ℝ) ≤ 4 * ((r : ℝ) * (q : ℝ)) := by exact_mod_cast hXmul
      have hq : (X : ℝ) ^ (1 - γ) / 16 ≤ (q : ℝ) := by
        rw [Real.rpow_sub hx, Real.rpow_one]
        have hnon : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
        have hp : 0 < (X : ℝ)^γ := Real.rpow_pos_of_pos hx _
        rw [div_div, div_le_iff₀ (mul_pos hp (by norm_num))]
        have hmul := mul_le_mul_of_nonneg_right hr₁ hnon
        nlinarith only [hre, hmul]
      have hden : 0 < (16 : ℝ) ^ (a - 1) := by positivity
      calc
        (r : ℝ) ≤ 4 * (X : ℝ)^γ := hr₁
        _ ≤ ((X : ℝ) ^ (1 - γ) / 16) ^ (a - 1) := by
          rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hx.le]
          apply (le_div_iff₀ hden).2
          rw [show (1 - γ) * (a - 1) = δ + γ by dsimp [δ]; ring, Real.rpow_add hx]
          have h := mul_le_mul_of_nonneg_right hlarge (show 0 ≤ (X : ℝ)^γ by positivity)
          nlinarith only [h]
        _ ≤ (q : ℝ) ^ (a - 1) := Real.rpow_le_rpow (by positivity) hq (by linarith)
    refine (Nat.cast_le.mpr (Finset.card_le_card ?_)).trans
      ((hcount X hX).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
    intro n hn
    obtain ⟨hi, he, hf⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_filter.mpr ⟨hi, he, ?_⟩
    rintro ⟨p, r, q, hp, hr, hq, heq, -, hrUpper, hprod⟩
    exact hf ⟨p, r, q, hp, hr, hq, heq, hratio r q hr hrUpper hprod, hprod⟩
  · refine (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans ?_
    have hc : ((Finset.Icc X (2 * X)).card : ℝ) ≤ 2 * (X₀ : ℝ) + 1 := by
      exact_mod_cast (show (Finset.Icc X (2 * X)).card ≤ 2 * X₀ + 1 by rw [Nat.card_Icc]; omega)
    exact hc.trans ((show 2 * (X₀ : ℝ) + 1 ≤ C + 2 * X₀ + 1 by linarith).trans
      (le_mul_of_one_le_right (by positivity) hfactor))
