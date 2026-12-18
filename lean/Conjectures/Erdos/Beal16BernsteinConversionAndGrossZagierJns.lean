import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

private lemma bernstein_basis (d j : ℕ) (h : j ≤ d) (u : ℚ) :
    u ^ j = (univ : Finset (Fin (d + 1))).sum fun r =>
      ((Nat.choose r.1 j : ℚ) / (Nat.choose d j : ℚ)) *
        ((Nat.choose d r.1 : ℚ) * u ^ r.1 * (1 - u) ^ (d - r.1)) := by
  let F (r : ℕ) := ((r.choose j : ℚ) / d.choose j) *
    ((d.choose r : ℚ) * u ^ r * (1-u) ^ (d-r))
  have h0 : ∑ r ∈ range j, F r = 0 := by
    apply sum_eq_zero
    intro r hr
    simp [F, Nat.choose_eq_zero_of_lt (mem_range.mp hr)]
  have hc : (d.choose j : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos h).ne'
  change u ^ j = ∑ r : Fin (d+1), F r.val
  rw [Fin.sum_univ_eq_sum_range F, ← sum_range_add_sum_Ico F (by omega : j ≤ d + 1),
    h0, zero_add, sum_Ico_eq_sum_range, show d+1-j=d-j+1 by omega]
  calc
    u ^ j = u ^ j * (u + (1-u)) ^ (d-j) := by rw [show u + (1-u) = 1 by ring,one_pow,mul_one]
    _ = _ := by
      rw [add_pow,mul_sum]
      apply sum_congr rfl
      intro i _
      have he := Nat.choose_mul (n := d) (show j ≤ j + i by omega)
      rw [Nat.add_sub_cancel_left] at he
      have ht : (d.choose (j+i) : ℚ) * (j+i).choose j =
          (d.choose j : ℚ) * (d-j).choose i := by exact_mod_cast he
      unfold F
      rw [pow_add, Nat.sub_add_eq]
      field_simp
      linear_combination -u ^ j * u ^ i * (1 - u) ^ (d - j - i) * ht

theorem Conjectures.Erdos.Beal16BernsteinConversionAndGrossZagierJns : (
let evalBernstein2D : (m n : ℕ) → (Fin (m + 1) → Fin (n + 1) → ℚ) → ℚ → ℚ → ℚ :=
  fun m n c u v =>
    (Finset.univ : Finset (Fin (m + 1))).sum fun i =>
      (Finset.univ : Finset (Fin (n + 1))).sum fun j =>
        c i j *
          ((Nat.choose m i.1 : ℚ) * u ^ i.1 * (1 - u) ^ (m - i.1)) *
          ((Nat.choose n j.1 : ℚ) * v ^ j.1 * (1 - v) ^ (n - j.1))
let genusXnsPlus : ℕ → ℕ := fun p =>
  let chiM1 : ℤ := if p % 4 = 1 then 1 else -1
  let chiM3 : ℤ := if p % 3 = 1 then 1 else -1
  (((p : ℤ) ^ 2 - 10 * (p : ℤ) + 23 + 6 * chiM1 + 4 * chiM3) / 24).toNat
∀ (mwRankJnsPlus : ℕ → ℕ) (bernCoeff : ℕ → Fin 7 → Fin 4 → ℚ) (bernCost : ℕ → ℚ),
  let GZBridge : Prop :=
    ∀ p : ℕ, Nat.Prime p → 19 ≤ p →
      (∀ u v : ℚ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
        bernCost p < evalBernstein2D 6 3 (bernCoeff p) u v) →
      mwRankJnsPlus p = genusXnsPlus p
  (((3141592 : ℝ) / 1000000 < Real.pi ∧ Real.pi < (3141593 : ℝ) / 1000000) →
   (∀ (d j : ℕ), j ≤ d → ∀ u : ℚ,
      u ^ j = (Finset.univ : Finset (Fin (d + 1))).sum fun r =>
        ((Nat.choose r.1 j : ℚ) / (Nat.choose d j : ℚ)) *
          ((Nat.choose d r.1 : ℚ) * u ^ r.1 * (1 - u) ^ (d - r.1))) → GZBridge) →
  ((3141592 : ℝ) / 1000000 < Real.pi ∧ Real.pi < (3141593 : ℝ) / 1000000) ∧
  (∀ (d j : ℕ), j ≤ d → ∀ u : ℚ,
    u ^ j = (Finset.univ : Finset (Fin (d + 1))).sum fun r =>
      ((Nat.choose r.1 j : ℚ) / (Nat.choose d j : ℚ)) *
        ((Nat.choose d r.1 : ℚ) * u ^ r.1 * (1 - u) ^ (d - r.1))) ∧
  GZBridge) := by
  dsimp only
  intro rank coeff cost bridge
  have hb : (3141592 : ℝ) / 1000000 < Real.pi ∧ Real.pi < (3141593 : ℝ) / 1000000 := by
    exact ⟨by linarith [Real.pi_gt_d6], by linarith [Real.pi_lt_d6]⟩
  exact ⟨hb, bernstein_basis, bridge hb bernstein_basis⟩
