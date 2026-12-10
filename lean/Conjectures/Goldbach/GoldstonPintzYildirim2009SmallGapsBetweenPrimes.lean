import Mathlib
import Conjectures.Goldbach.Polymath8bZhang2014BoundedPrimeGaps246

theorem Conjectures.Goldbach.GoldstonPintzYildirim2009SmallGapsBetweenPrimes : (letI := Classical.propDecidable;
∀ ε : ℝ, 0 < ε →
  ∀ X0 : ℕ, ∃ p q : ℕ,
    X0 ≤ p ∧ 3 ≤ p ∧ Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧
    (∀ r : ℕ, p < r → r < q → ¬Nat.Prime r) ∧
    ((q - p : ℕ) : ℝ) < ε * Real.log (p : ℝ)) := by
  classical
  intro ε hε X0
  let N₁ : ℕ := max (max X0 3) (Nat.ceil (Real.exp (246 / ε)) + 1)
  obtain ⟨p, q', hpN₁, hpq', hgap', hpPrime, hq'Prime⟩ :=
    Conjectures.Goldbach.Polymath8bZhang2014BoundedPrimeGaps246.2.2 N₁
  have hex : ∃ r : ℕ, p < r ∧ Nat.Prime r := ⟨q', hpq', hq'Prime⟩
  let q : ℕ := Nat.find hex
  have hqspec : p < q ∧ Nat.Prime q := Nat.find_spec hex
  have hqle : q ≤ q' := Nat.find_min' hex ⟨hpq', hq'Prime⟩
  have hgap : q - p ≤ 246 := le_trans (Nat.sub_le_sub_right hqle p) hgap'
  have hpX0 : X0 ≤ p := le_trans (le_trans (le_max_left X0 3) (le_max_left _ _)) hpN₁
  have hp3 : 3 ≤ p := le_trans (le_trans (le_max_right X0 3) (le_max_left _ _)) hpN₁
  have hpExp : Real.exp (246 / ε) < (p : ℝ) := by
    have h1 : Nat.ceil (Real.exp (246 / ε)) + 1 ≤ p :=
      le_trans (le_max_right _ _) hpN₁
    have h2 : Real.exp (246 / ε) ≤ (Nat.ceil (Real.exp (246 / ε)) : ℝ) := Nat.le_ceil _
    have h3 : ((Nat.ceil (Real.exp (246 / ε)) : ℝ) + 1) ≤ (p : ℝ) := by
      exact_mod_cast h1
    linarith
  have hlog : 246 / ε < Real.log (p : ℝ) := by
    rw [← Real.log_exp (246 / ε)]
    exact Real.log_lt_log (Real.exp_pos _) hpExp
  have hmul : (246 : ℝ) < ε * Real.log (p : ℝ) := by
    have h := mul_lt_mul_of_pos_left hlog hε
    rwa [mul_div_cancel₀ _ (ne_of_gt hε)] at h
  have hqpgap : ((q - p : ℕ) : ℝ) < ε * Real.log (p : ℝ) := by
    have hle : ((q - p : ℕ) : ℝ) ≤ (246 : ℝ) := by exact_mod_cast hgap
    exact lt_of_le_of_lt hle hmul
  refine ⟨p, q, hpX0, hp3, hpPrime, hqspec.2, hqspec.1, ?_, hqpgap⟩
  intro r hpr hrq hrPrime
  exact Nat.find_min hex hrq ⟨hpr, hrPrime⟩
