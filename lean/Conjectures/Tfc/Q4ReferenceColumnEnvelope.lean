import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith

open scoped BigOperators

theorem Conjectures.Tfc.Q4ReferenceColumnEnvelope : (by
  classical
  exact
    let J : Fin 5 → ℕ := ![767, 640, 513, 386, 259]
    let bound : Fin 5 → ℝ := ![85802/1000000, 29944/1000, 69085/1000, 46088/1000, 12360/1000]
    ∀ (A : Fin 5 → ℕ → ℕ → ℝ) (d : Fin 5 → ℕ) (a b : Fin 5 → ℝ),
      (∀ i, d i ≤ J i ∧ 0 ≤ b i) →
      (∀ i, a i + b i / ((J i : ℝ) - d i + 1) ≤ bound i) →
      (∀ i j, Summable (fun k => |A i k j|)) →
      (∀ i j, j < J i → (∑' k, |A i k j|) ≤ bound i) →
      (∀ i j, J i ≤ j → (∑' k, |A i k j|) ≤ a i + b i / ((j : ℝ) - d i + 1)) →
      ∀ (i : Fin 5) (u : ℕ →₀ ℝ),
        (∑' k, |u.sum (fun j c => A i k j * c)|) ≤
          bound i * u.sum (fun _ c => |c|)) := by
  classical
  intro J bound A d a b hd hb hs hfirst htail i u
  have hcol (j : ℕ) : (∑' k, |A i k j|) ≤ bound i := by
    by_cases h : j < J i
    · exact hfirst i j h
    · have hj : J i ≤ j := Nat.le_of_not_gt h
      have hD : (d i : ℝ) ≤ (J i : ℝ) := Nat.cast_le.mpr (hd i).1
      have hJ : (J i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
      have hp : 0 < (J i : ℝ) - d i + 1 := by linarith
      have hle : (J i : ℝ) - d i + 1 ≤ (j : ℝ) - d i + 1 := by linarith
      have hfrac := div_le_div_of_nonneg_left (hd i).2 hp hle
      exact (htail i j hj).trans ((add_le_add_right hfrac (a i)).trans (hb i))
  have hseries (j : ℕ) : Summable (fun k : ℕ => |A i k j| * |u j|) :=
    Summable.mul_right _ (hs i j)
  have hsum : Summable (fun k : ℕ => ∑ j ∈ u.support, |A i k j| * |u j|) :=
    summable_sum (fun j _ => hseries j)
  have hterm (k : ℕ) : |∑ j ∈ u.support, A i k j * u j| ≤
      ∑ j ∈ u.support, |A i k j| * |u j| := by
    simpa only [abs_mul] using Finset.abs_sum_le_sum_abs
      (fun j => A i k j * u j) u.support
  change (∑' k, |∑ j ∈ u.support, A i k j * u j|) ≤
    bound i * ∑ j ∈ u.support, |u j|
  calc
    _ ≤ ∑' k, ∑ j ∈ u.support, |A i k j| * |u j| :=
      Summable.tsum_le_tsum hterm
        (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm hsum) hsum
    _ = ∑ j ∈ u.support, (∑' k, |A i k j|) * |u j| := by
      rw [Summable.tsum_finsetSum (fun j _ => hseries j)]
      simp only [tsum_mul_right]
    _ ≤ ∑ j ∈ u.support, bound i * |u j| :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hcol j) (abs_nonneg _))
    _ = _ := (Finset.mul_sum _ _ _).symm

