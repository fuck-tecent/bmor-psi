import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace K052Aux

private lemma sum_tele_le (T0 M : ℕ) :
    (∑ k ∈ (Finset.range M).filter (fun k => T0 ≤ k), (1 : ℝ) / (((k : ℝ) + 2) ^ 2))
      ≤ (1 : ℝ) / ((T0 : ℝ) + 1) := by
  by_cases hTM : M ≤ T0
  · have hempty : (Finset.range M).filter (fun k => T0 ≤ k) = ∅ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty]
    positivity
  · push Not at hTM
    have hbij : (Finset.range M).filter (fun k => T0 ≤ k) =
        (Finset.range (M - T0)).image (fun r => T0 + r) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨k - T0, by omega, by omega⟩
      · rintro ⟨r, hr, rfl⟩; omega
    rw [hbij, Finset.sum_image (fun a _ b _ h => by omega)]
    have hstep : ∀ r : ℕ,
        (1 : ℝ) / ((((T0 + r : ℕ) : ℝ) + 2) ^ 2) ≤
          (1 : ℝ) / (((T0 + r : ℕ) : ℝ) + 1) - (1 : ℝ) / (((T0 + (r + 1) : ℕ) : ℝ) + 1) := by
      intro r
      have hpos1 : (0 : ℝ) < ((T0 + r : ℕ) : ℝ) + 1 := by positivity
      have hpos2 : (0 : ℝ) < ((T0 + r : ℕ) : ℝ) + 2 := by positivity
      have hcast : ((T0 + (r + 1) : ℕ) : ℝ) + 1 = ((T0 + r : ℕ) : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      have hsub : (1 : ℝ) / (((T0 + r : ℕ) : ℝ) + 1) - (1 : ℝ) / (((T0 + r : ℕ) : ℝ) + 2) =
          1 / ((((T0 + r : ℕ) : ℝ) + 1) * (((T0 + r : ℕ) : ℝ) + 2)) := by
        field_simp [hpos1.ne', hpos2.ne']
        ring
      rw [hsub, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have htele : ∀ n : ℕ,
        (∑ r ∈ Finset.range n,
          ((1 : ℝ) / (((T0 + r : ℕ) : ℝ) + 1) - (1 : ℝ) / (((T0 + (r + 1) : ℕ) : ℝ) + 1))) =
        (1 : ℝ) / ((T0 : ℝ) + 1) - (1 : ℝ) / (((T0 + n : ℕ) : ℝ) + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    calc ∑ r ∈ Finset.range (M - T0), (1 : ℝ) / ((((T0 + r : ℕ) : ℝ) + 2) ^ 2)
        ≤ ∑ r ∈ Finset.range (M - T0),
            ((1 : ℝ) / (((T0 + r : ℕ) : ℝ) + 1) - (1 : ℝ) / (((T0 + (r + 1) : ℕ) : ℝ) + 1)) :=
          Finset.sum_le_sum fun r _ => hstep r
      _ = (1 : ℝ) / ((T0 : ℝ) + 1) - (1 : ℝ) / (((T0 + (M - T0) : ℕ) : ℝ) + 1) := htele (M - T0)
      _ ≤ (1 : ℝ) / ((T0 : ℝ) + 1) := by
          have hnn : (0 : ℝ) ≤ (1 : ℝ) / (((T0 + (M - T0) : ℕ) : ℝ) + 1) := by positivity
          linarith

end K052Aux

theorem Conjectures.TriangleLogSaving.K052 : (∀ (C0 : ℝ), 0 ≤ C0 →
  (∀ t : ℝ, ∃ k : ℤ,
    (t - 1 ∈ Set.Icc ((k : ℝ) - 1) ((k : ℝ) + 2)) ∧
    (t + 1 ∈ Set.Icc ((k : ℝ) - 1) ((k : ℝ) + 2)) ∧
    |(k : ℝ)| ≤ |t| + 1) ∧
  (∀ ε : ℝ, 0 < ε →
    ∃ T0 : ℕ, 2 ≤ T0 ∧
      ∀ M : ℕ,
        (∑ k ∈ (Finset.range M).filter (fun k => T0 ≤ k),
          2 * (C0 / (((k : ℝ) + 2) ^ 2))) ≤ ε)) := by
  intro C0 hC0
  constructor
  · intro t
    refine ⟨⌊t⌋, ?_, ?_, ?_⟩
    · have h1 : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
      have h2 : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
      exact ⟨by linarith, by linarith⟩
    · have h1 : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
      have h2 : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
      exact ⟨by linarith, by linarith⟩
    · have h1 : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
      have h2 : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
      rw [abs_le]
      have hta : -|t| ≤ t ∧ t ≤ |t| := ⟨neg_abs_le t, le_abs_self t⟩
      constructor <;> linarith
  · intro ε hε
    refine ⟨max 2 ⌈2 * C0 / ε⌉₊, le_max_left _ _, ?_⟩
    intro M
    set T0 : ℕ := max 2 ⌈2 * C0 / ε⌉₊
    have hrew : ∀ k : ℕ, 2 * (C0 / (((k : ℝ) + 2) ^ 2)) = (2 * C0) * ((1 : ℝ) / (((k : ℝ) + 2) ^ 2)) := by
      intro k; ring
    simp_rw [hrew, ← Finset.mul_sum]
    have htele := K052Aux.sum_tele_le T0 M
    have hT0_ge : 2 * C0 / ε ≤ (T0 : ℝ) := by
      have h1 : 2 * C0 / ε ≤ (⌈2 * C0 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈2 * C0 / ε⌉₊ : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast le_max_right 2 ⌈2 * C0 / ε⌉₊
      linarith
    have hbound : (2 * C0) * ((1 : ℝ) / ((T0 : ℝ) + 1)) ≤ ε := by
      have hpos : (0 : ℝ) < (T0 : ℝ) + 1 := by positivity
      rw [show (2 * C0) * ((1 : ℝ) / ((T0 : ℝ) + 1)) = (2 * C0) / ((T0 : ℝ) + 1) by ring,
        div_le_iff₀ hpos]
      have hmul : 2 * C0 ≤ ε * (T0 : ℝ) := by
        have := (div_le_iff₀ hε).mp hT0_ge
        linarith
      linarith
    have hmul2 := mul_le_mul_of_nonneg_left htele (by linarith : 0 ≤ 2 * C0)
    linarith
