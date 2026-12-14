import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset intervalIntegral

private theorem bound_cells (M n : ℕ) (f : ℝ → ℝ) (b : ℕ → ℝ)
    (hm : 0 < (M : ℝ)) (hint : ∀ a c, IntervalIntegrable f MeasureTheory.volume a c)
    (hpos : ∀ t, 0 ≤ f t)
    (h : ∀ k : ℕ, ∀ t : ℝ, (k : ℝ)/M ≤ t → t ≤ (k+1 : ℕ)/(M : ℝ) → f t ≤ b k)
    (y : ℝ) (h0 : 0 ≤ y) (hy : y ≤ (n : ℝ)/M) :
    (∫ t in (0:ℝ)..y, f t) ≤ (∑ k ∈ range n, b k) / M := by
  let a (k : ℕ) := (k : ℝ)/M
  calc
    _ ≤ ∫ t in (0:ℝ)..(a n), f t := integral_mono_interval le_rfl h0 hy
      (Filter.Eventually.of_forall hpos) (hint _ _)
    _ = ∑ k ∈ range n, ∫ t in a k..a (k+1), f t := by
      rw [sum_integral_adjacent_intervals (fun k _ => hint _ _)]
      simp [a]
    _ ≤ _ := by
      rw [sum_div]
      refine sum_le_sum fun k _ => ?_
      have ha : a k ≤ a (k+1) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hm.le
      calc
        _ ≤ ∫ _ in a k..a (k+1), b k :=
          integral_mono_on ha (hint _ _) intervalIntegrable_const
            (fun t ht => h k t ht.1 ht.2)
        _ = b k / M := by
          rw [integral_const, smul_eq_mul]
          unfold a
          push_cast
          ring

theorem Conjectures.Goldbach.FixedEvenLargeFactorDensityCellMajorant : (by
  classical
  exact ∀ (M : ℕ) (L b : ℕ → ℝ → ℝ), 0 < M →
    (∀ j : ℕ, ∀ r : ℝ, 0 ≤ L (j+1) r) →
    (∀ j : ℕ, ∀ a c : ℝ, IntervalIntegrable (L (j+1)) MeasureTheory.volume a c) →
    (∀ r : ℝ, L 1 r = if 1 < r then 1/r else 0) →
    (∀ j : ℕ, ∀ r : ℝ, L (j+2) r = if 1 < r then
      (∫ t in (0 : ℝ)..r-1, L (j+1) t) / r else 0) →
    (∀ j i : ℕ, 0 ≤ b (j+1) i) →
    (∀ i : ℕ, M ≤ i → (M : ℝ)/i ≤ b 1 i) →
    (∀ j i : ℕ, M ≤ i →
      (∑ k ∈ Finset.range (i-M+1), b (j+1) k) / (i : ℝ) ≤ b (j+2) i) →
    ∀ j i : ℕ, ∀ r : ℝ, (i : ℝ)/M ≤ r → r ≤ (i+1 : ℕ)/(M : ℝ) →
      L (j+1) r ≤ b (j+1) i) := by
  intro M L b hM hp hint h1 h2 hb hb1 hb2
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have idx (i : ℕ) (r : ℝ) (h : 1 < r) (hi : r ≤ (i+1 : ℕ)/(M : ℝ)) : M ≤ i := by
    have t := (lt_div_iff₀ hm).mp (h.trans_le hi)
    rw [one_mul] at t
    exact Nat.le_of_lt_succ (by exact_mod_cast t)
  intro j
  induction j with
  | zero =>
    intro i r hlo hhi
    rw [h1]
    split_ifs with h
    · have hi := idx i r h hhi
      have hip : 0 < (i : ℝ) := by exact_mod_cast hM.trans_le hi
      have hr : 0 < r := by linarith
      apply le_trans _ (hb1 i hi)
      rw [div_le_div_iff₀ hr hip, one_mul, mul_comm (M:ℝ)]
      exact (div_le_iff₀ hm).mp hlo
    · exact hb 0 i
  | succ j ih =>
    intro i r hlo hhi
    rw [h2]
    split_ifs with h
    · have hi := idx i r h hhi
      have hip : 0 < (i : ℝ) := by exact_mod_cast hM.trans_le hi
      have hr : 0 < r := by linarith
      have hu : r-1 ≤ ((i-M+1 : ℕ) : ℝ)/M := by
        apply (le_div_iff₀ hm).mpr
        rw [Nat.cast_add, Nat.cast_sub hi, Nat.cast_one]
        have ht := (le_div_iff₀ hm).mp hhi
        push_cast at ht
        linarith only [ht]
      have hi' := bound_cells M (i-M+1) _ _ hm (hint j) (hp j) ih (r-1) (by linarith) hu
      apply le_trans _ (hb2 j i hi)
      apply (div_le_iff₀ hr).mpr
      apply hi'.trans
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hm hip, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hm).mp hlo)
        (sum_nonneg fun k _ => hb j k)
    · exact hb (j+1) i
