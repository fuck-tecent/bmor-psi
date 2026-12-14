import Mathlib

/-!
# Permissible Exponents and Wooley's 1992 Recurrence

Pure real-analytic bounds for Wooley's repeated efficient differencing recurrence:
if `Δ (s + 1) ≤ Δ s * (1 - 2 * c / (k + Δ s))`, then
`Δ s * exp (Δ s / k) ≤ k * exp (1 - 2 * c * s / k)`.
-/

namespace Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound

/-- Exact Wooley recurrence for permissible exponents `Δ_s` with decay factor `c ∈ (0, 1]`. -/
noncomputable def wooleyDelta (k : ℕ) (c : ℝ) : ℕ → ℝ
  | 0 => (k : ℝ)
  | s + 1 =>
    let d := wooleyDelta k c s
    d * (1 - 2 * c / ((k : ℝ) + d))

theorem wooleyDelta_pos {k : ℕ} (hk : 3 ≤ k) {c : ℝ} (_hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∀ s : ℕ, 0 < wooleyDelta k c s := by
  intro s
  induction s with
  | zero =>
    simp only [wooleyDelta]
    exact_mod_cast (by omega : 0 < k)
  | succ s ih =>
    simp only [wooleyDelta]
    have hk_pos : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hden : 0 < (k : ℝ) + wooleyDelta k c s := by linarith
    have hfrac : 2 * c / ((k : ℝ) + wooleyDelta k c s) < 1 := by
      rw [div_lt_one hden]
      linarith
    exact mul_pos ih (by linarith)

theorem wooleyDelta_le_k {k : ℕ} (hk : 3 ≤ k) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∀ s : ℕ, wooleyDelta k c s ≤ (k : ℝ) := by
  intro s
  induction s with
  | zero => simp [wooleyDelta]
  | succ s ih =>
    simp only [wooleyDelta]
    have hpos := wooleyDelta_pos hk hc0 hc1 s
    have hden : 0 < (k : ℝ) + wooleyDelta k c s := by
      have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hfrac : 0 ≤ 2 * c / ((k : ℝ) + wooleyDelta k c s) := div_nonneg (by linarith) hden.le
    calc
      wooleyDelta k c s * (1 - 2 * c / ((k : ℝ) + wooleyDelta k c s))
          ≤ wooleyDelta k c s * 1 := mul_le_mul_of_nonneg_left (by linarith) hpos.le
      _ = wooleyDelta k c s := mul_one _
      _ ≤ (k : ℝ) := ih

/-- Algebraic identity relating Wooley's recurrence to `Δ_s * (1 - φ) + k * φ - 1` at
`φ = 1 / (k + Δ_s)`. -/
theorem wooleyDelta_step_identity {k : ℕ} (hk : 3 ≤ k) {d : ℝ} (hd : 0 < d) :
    let φ := (1 : ℝ) / ((k : ℝ) + d)
    d * (1 - φ) + (k : ℝ) * φ - 1 = d * (1 - 2 / ((k : ℝ) + d)) := by
  have hk' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hden : (k : ℝ) + d ≠ 0 := by linarith
  dsimp only
  field_simp [hden]
  ring

/-- Single-step exponential decay inequality:
if `0 < y ≤ x * (1 - 2 * c / (k + x))` with `x > 0`, `k > 0`, `c > 0`, then
`y * exp (y / k) ≤ x * exp (x / k) * exp (- 2 * c / k)`. -/
theorem exp_step_le {k : ℝ} (hk : 0 < k) {c x y : ℝ}
    (_hc : 0 < c) (hx : 0 < x) (_hy0 : 0 ≤ y)
    (hy : y ≤ x * (1 - 2 * c / (k + x))) :
    y * Real.exp (y / k) ≤ x * Real.exp (x / k) * Real.exp (-(2 * c / k)) := by
  have hden : 0 < k + x := by linarith
  set u : ℝ := 2 * c / (k + x)
  have hu_le : 1 - u ≤ Real.exp (-u) := by
    have h := Real.add_one_le_exp (-u)
    linarith
  have hstep1 : y ≤ x * Real.exp (-u) := by
    calc
      y ≤ x * (1 - u) := hy
      _ ≤ x * Real.exp (-u) := mul_le_mul_of_nonneg_left hu_le hx.le
  have hy_le_x : y / k ≤ x * (1 - u) / k := div_le_div_of_nonneg_right hy hk.le
  have hexp_le : Real.exp (y / k) ≤ Real.exp (x * (1 - u) / k) :=
    Real.exp_le_exp.mpr hy_le_x
  have hcomb : -u + x * (1 - u) / k = x / k + -(2 * c / k) := by
    dsimp only [u]
    field_simp [hk.ne', hden.ne']
    ring
  calc
    y * Real.exp (y / k)
        ≤ (x * Real.exp (-u)) * Real.exp (x * (1 - u) / k) :=
          mul_le_mul hstep1 hexp_le (Real.exp_pos _).le (mul_nonneg hx.le (Real.exp_pos _).le)
    _ = x * (Real.exp (-u) * Real.exp (x * (1 - u) / k)) := by ring
    _ = x * Real.exp (-u + x * (1 - u) / k) := by rw [← Real.exp_add]
    _ = x * Real.exp (x / k + -(2 * c / k)) := by rw [hcomb]
    _ = x * (Real.exp (x / k) * Real.exp (-(2 * c / k))) := by rw [Real.exp_add]
    _ = x * Real.exp (x / k) * Real.exp (-(2 * c / k)) := by ring

/-- Exact exponential bound for any sequence satisfying the Wooley decay inequality. -/
theorem seq_exp_le {k : ℕ} (hk : 3 ≤ k) {c : ℝ} (hc : 0 < c)
    (Δ : ℕ → ℝ) (h0 : Δ 0 ≤ (k : ℝ))
    (hpos : ∀ s, 0 < Δ s)
    (hstep : ∀ s, Δ (s + 1) ≤ Δ s * (1 - 2 * c / ((k : ℝ) + Δ s))) :
    ∀ s : ℕ, Δ s * Real.exp (Δ s / (k : ℝ)) ≤
      (k : ℝ) * Real.exp (1 - 2 * c * (s : ℝ) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  intro s
  induction s with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_div, sub_zero]
    have hdiv : Δ 0 / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr h0
    exact mul_le_mul h0 (Real.exp_le_exp.mpr hdiv) (Real.exp_pos _).le hk_pos.le
  | succ s ih =>
    have h1 := exp_step_le hk_pos hc (hpos s) (hpos (s + 1)).le (hstep s)
    calc
      Δ (s + 1) * Real.exp (Δ (s + 1) / (k : ℝ))
          ≤ Δ s * Real.exp (Δ s / (k : ℝ)) * Real.exp (-(2 * c / (k : ℝ))) := h1
      _ ≤ (k : ℝ) * Real.exp (1 - 2 * c * (s : ℝ) / (k : ℝ)) *
            Real.exp (-(2 * c / (k : ℝ))) :=
          mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
      _ = (k : ℝ) * (Real.exp (1 - 2 * c * (s : ℝ) / (k : ℝ)) *
            Real.exp (-(2 * c / (k : ℝ)))) := by ring
      _ = (k : ℝ) * Real.exp ((1 - 2 * c * (s : ℝ) / (k : ℝ)) + -(2 * c / (k : ℝ))) := by
          rw [← Real.exp_add]
      _ = (k : ℝ) * Real.exp (1 - 2 * c * ((s + 1 : ℕ) : ℝ) / (k : ℝ)) := by
          congr 2
          push_cast
          field_simp [hk_pos.ne']
          ring

/-- Direct upper bound `Δ s ≤ k * exp (1 - 2 * c * s / k)`. -/
theorem seq_le_exp {k : ℕ} (hk : 3 ≤ k) {c : ℝ} (hc : 0 < c)
    (Δ : ℕ → ℝ) (h0 : Δ 0 ≤ (k : ℝ))
    (hpos : ∀ s, 0 < Δ s)
    (hstep : ∀ s, Δ (s + 1) ≤ Δ s * (1 - 2 * c / ((k : ℝ) + Δ s))) (s : ℕ) :
    Δ s ≤ (k : ℝ) * Real.exp (1 - 2 * c * (s : ℝ) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hexp : (1 : ℝ) ≤ Real.exp (Δ s / (k : ℝ)) :=
    Real.one_le_exp (div_nonneg (hpos s).le hk_pos.le)
  calc
    Δ s = Δ s * 1 := (mul_one _).symm
    _ ≤ Δ s * Real.exp (Δ s / (k : ℝ)) := mul_le_mul_of_nonneg_left hexp (hpos s).le
    _ ≤ (k : ℝ) * Real.exp (1 - 2 * c * (s : ℝ) / (k : ℝ)) :=
      seq_exp_le hk hc Δ h0 hpos hstep s

/-- Specialization to the exact Wooley sequence `wooleyDelta`. -/
theorem wooleyDelta_le_exp {k : ℕ} (hk : 3 ≤ k) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (s : ℕ) :
    wooleyDelta k c s ≤ (k : ℝ) * Real.exp (1 - 2 * c * (s : ℝ) / (k : ℝ)) :=
  seq_le_exp hk hc0 (wooleyDelta k c) le_rfl (wooleyDelta_pos hk hc0 hc1) (fun _ => le_rfl) s

/-- For `k ≥ 3`, `Real.log k > 1` and `Real.log (Real.log k) > 0`. -/
theorem one_lt_log_of_three_le {k : ℕ} (hk : 3 ≤ k) : (1 : ℝ) < Real.log (k : ℝ) := by
  have hk' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hexp : Real.exp 1 < (k : ℝ) := lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith)
  have h := Real.log_lt_log (Real.exp_pos 1) hexp
  rwa [Real.log_exp] at h

theorem log_log_pos_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    (0 : ℝ) < Real.log (Real.log (k : ℝ)) :=
  Real.log_pos (one_lt_log_of_three_le hk)

/-- Main threshold: when `2 * s ≥ k * (log k + log (log k) + 1)`, we have
`k * exp (1 - 2 * s / k) ≤ 1 / log k`. -/
theorem exp_bound_inv_log {k s : ℕ} (hk : 3 ≤ k)
    (hs : (k : ℝ) * (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) + 1) ≤ 2 * (s : ℝ)) :
    (k : ℝ) * Real.exp (1 - 2 * (s : ℝ) / (k : ℝ)) ≤ 1 / Real.log (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith [one_lt_log_of_three_le hk]
  have hdiv : Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) + 1 ≤ 2 * (s : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    linarith
  have hexp_arg : 1 - 2 * (s : ℝ) / (k : ℝ) ≤ -(Real.log (k : ℝ) + Real.log (Real.log (k : ℝ))) := by
    linarith
  calc
    (k : ℝ) * Real.exp (1 - 2 * (s : ℝ) / (k : ℝ))
        ≤ (k : ℝ) * Real.exp (-(Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) hk_pos.le
    _ = (k : ℝ) * (Real.exp (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ))))⁻¹ := by
          rw [Real.exp_neg]
    _ = (k : ℝ) * (Real.exp (Real.log (k : ℝ)) * Real.exp (Real.log (Real.log (k : ℝ))))⁻¹ := by
          rw [Real.exp_add]
    _ = (k : ℝ) * ((k : ℝ) * Real.log (k : ℝ))⁻¹ := by
          rw [Real.exp_log hk_pos, Real.exp_log hlog_pos]
    _ = 1 / Real.log (k : ℝ) := by
          field_simp [hk_pos.ne', hlog_pos.ne']

/-- Minor-arc threshold: when `2 * t ≥ k * (log k + 5)`, we have
`k * exp (1 - 2 * t / k) ≤ 1 / 40`. -/
theorem exp_bound_fortieth {k t : ℕ} (hk : 3 ≤ k)
    (ht : (k : ℝ) * (Real.log (k : ℝ) + 5) ≤ 2 * (t : ℝ)) :
    (k : ℝ) * Real.exp (1 - 2 * (t : ℝ) / (k : ℝ)) ≤ 1 / 40 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hdiv : Real.log (k : ℝ) + 5 ≤ 2 * (t : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    linarith
  have hexp_arg : 1 - 2 * (t : ℝ) / (k : ℝ) ≤ -(Real.log (k : ℝ) + 4) := by linarith
  have he4 : (40 : ℝ) ≤ Real.exp 4 := by
    have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h4 : (2.7 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
    have h4eq : (Real.exp 1) ^ 4 = Real.exp 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h4eq] at h4
    linarith [show (40 : ℝ) ≤ (2.7 : ℝ) ^ 4 by norm_num]
  calc
    (k : ℝ) * Real.exp (1 - 2 * (t : ℝ) / (k : ℝ))
        ≤ (k : ℝ) * Real.exp (-(Real.log (k : ℝ) + 4)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) hk_pos.le
    _ = (k : ℝ) * ((k : ℝ) * Real.exp 4)⁻¹ := by
          rw [Real.exp_neg, Real.exp_add, Real.exp_log hk_pos]
    _ = 1 / Real.exp 4 := by
          field_simp [hk_pos.ne', (Real.exp_pos 4).ne']
    _ ≤ 1 / 40 := one_div_le_one_div_of_le (by norm_num) he4

end Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound
