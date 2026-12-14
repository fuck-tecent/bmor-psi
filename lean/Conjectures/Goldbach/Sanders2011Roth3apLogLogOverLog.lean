import Mathlib
import Conjectures.Goldbach.KelleyMeka2023Roth3apPowerExpBound

private theorem exp_decay_bound {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    Real.exp (-c * x ^ ((1 : ℝ) / 12)) * x ≤ (Nat.factorial 12 : ℝ) / c ^ 12 := by
  let t := x ^ ((1 : ℝ) / 12)
  have ht : 0 ≤ t := Real.rpow_nonneg hx _
  have hpow : t ^ 12 = x := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast hx]
    norm_num
  have hfac : 0 < (Nat.factorial 12 : ℝ) := by positivity
  have hTaylor := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp (c * t) (mul_nonneg hc.le ht) 12)
  rw [mul_pow, hpow] at hTaylor
  change Real.exp (-c * t) * x ≤ _
  rw [neg_mul, Real.exp_neg, ← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos _),
      div_mul_eq_mul_div, le_div_iff₀ (pow_pos hc 12)]
  linarith only [hTaylor]

theorem Conjectures.Goldbach.Sanders2011Roth3apLogLogOverLog : (letI := Classical.propDecidable;
∀ ε : ℝ, ε > 0 → ∃ C : ℝ, C > 0 ∧ ∀ N : ℕ, N ≥ 3 → ∀ A : Finset ℕ,
  (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) →
  (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = 2 * y → x = y) →
  (A.card : ℝ) ≤ C * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 - ε)) := by
  classical
  intro ε hε
  obtain ⟨D, c, hD, hc, N₀, _, hKM⟩ := Conjectures.Goldbach.KelleyMeka2023Roth3apPowerExpBound
  let K : ℝ := (Nat.factorial 12 : ℝ) / c ^ 12
  have hK : 0 < K := by dsimp [K]; positivity
  let C : ℝ := max (N₀ : ℝ) (D * K)
  refine ⟨C, (mul_pos hD hK).trans_le (le_max_right _ _), ?_⟩
  intro N hN A hA hfree
  have hsub : A ⊆ Finset.Icc 1 N := fun a ha => Finset.mem_Icc.mpr (hA a ha)
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog : 1 ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hNreal]
    exact (by linarith only [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3).trans (by exact_mod_cast hN)
  have hlogpos : 0 < Real.log (N : ℝ) := by linarith
  have hweight : (Real.log (N : ℝ)) ^ (1 - ε) ≤ Real.log (N : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hlog (show 1 - ε ≤ 1 by linarith)
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hlogpos _)).mpr
  refine (mul_le_mul_of_nonneg_left hweight (by positivity : 0 ≤ (A.card : ℝ))).trans ?_
  by_cases hlarge : N₀ ≤ N
  · have hcard := hKM N hlarge A hsub (by
      intro a ha b hb d hd hab _ he
      exact hab.ne (hfree a ha b hb d hd he))
    calc
      (A.card : ℝ) * Real.log N ≤ _ := mul_le_mul_of_nonneg_right hcard hlogpos.le
      _ = (D * N) * (Real.exp (-c * (Real.log N) ^ ((1 : ℝ) / 12)) * Real.log N) := by ring
      _ ≤ (D * N) * K := mul_le_mul_of_nonneg_left (exp_decay_bound hc hlogpos.le) (by positivity)
      _ = (D * K) * N := by ring
      _ ≤ C * N := mul_le_mul_of_nonneg_right (le_max_right _ _) hNreal.le
  · have hcard : (A.card : ℝ) ≤ N := by
      exact_mod_cast (show A.card ≤ N by simpa using Finset.card_le_card hsub)
    have hlogN₀ : Real.log (N : ℝ) ≤ N₀ := by
      have hNN₀ : (N : ℝ) ≤ N₀ := by exact_mod_cast (show N ≤ N₀ by omega)
      linarith only [Real.log_le_sub_one_of_pos hNreal, hNN₀]
    calc
      (A.card : ℝ) * Real.log N ≤ (N : ℝ) * N₀ := mul_le_mul hcard hlogN₀ hlogpos.le hNreal.le
      _ = (N₀ : ℝ) * N := mul_comm _ _
      _ ≤ C * N := mul_le_mul_of_nonneg_right (le_max_left _ _) hNreal.le
