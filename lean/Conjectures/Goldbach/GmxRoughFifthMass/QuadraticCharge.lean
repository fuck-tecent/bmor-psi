import Conjectures.Goldbach.GmxRoughFifthMass.PairEstimate
import Conjectures.Goldbach.GmxRoughFifthMass.SieveCore

/-!
From a pair estimate to a quadratic charge

The coefficient of the principal character contributes only on the
diagonal. In the error term we average the two endpoint logarithms and
then separate both double sums. No maximum over the supports is needed.
-/

noncomputable section
namespace Conjectures.Goldbach.GmxRoughFifthMass.Sieve
open Finset Real Rows

/-- A row may use any finite collection of admissible supports. -/
def vectorRow (n : ℕ) (S : Finset (Finset ℕ)) (u : Finset ℕ → ℝ) (b : ℕ) : ℝ :=
  ∑ s ∈ S, u s * basis n s b

variable {n q : ℕ} {s t : Finset ℕ} {S : Finset (Finset ℕ)} {u : Finset ℕ → ℝ}

lemma log_pair (hq : 0 < q) (hs : s ∈ supports q) (ht : t ∈ supports q) :
    log ((q : ℝ) * d s * d t) =
      (log ((q : ℝ) * (d s : ℝ) ^ 2) + log ((q : ℝ) * (d t : ℝ) ^ 2)) / 2 := by
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hd : (d s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (d_pos hs).ne'
  have he : (d t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (d_pos ht).ne'
  rw [log_qd_sq hq hs, log_qd_sq hq ht,
    Real.log_mul (mul_ne_zero hq' hd) he, Real.log_mul hq' hd]
  ring

/-- The two terms from the average give the same product in opposite orders. -/
theorem sum_pair_logs (hq : 0 < q) (hS : S ⊆ supports q) (w : Finset ℕ → ℝ) :
    (∑ s ∈ S, ∑ t ∈ S, w s * w t * log ((q : ℝ) * d s * d t)) =
      (∑ s ∈ S, w s) * (∑ s ∈ S, w s * log ((q : ℝ) * (d s : ℝ) ^ 2)) := by
  let F := fun s => w s * log ((q : ℝ) * (d s : ℝ) ^ 2)
  calc
    _ = (∑ s ∈ S, ∑ t ∈ S, (w s * F t + F s * w t)) / 2 := by
      rw [sum_div]
      apply sum_congr rfl
      intro s hs
      rw [sum_div]
      apply sum_congr rfl
      intro t ht
      rw [log_pair hq (hS hs) (hS ht)]
      unfold F
      ring
    _ = _ := by
      simp only [sum_add_distrib, ← sum_mul_sum]
      unfold F
      ring

private lemma sum_diagonal (S : Finset (Finset ℕ)) (u : Finset ℕ → ℝ) :
    (∑ s ∈ S, c s * u s ^ 2) =
      ∑ s ∈ S, ∑ t ∈ S, u s * u t * (if s = t then c s else 0) := by
  apply sum_congr rfl
  intro s hs
  simp only [mul_ite, mul_zero, sum_ite_eq, ite_eq_left hs]
  ring

/-- Exact algebraic form of the sum of the pair bounds. -/
theorem vectorCost_eq_pair_sum (L : ℝ) (hq : 0 < q) (hS : S ⊆ supports q)
    (u : Finset ℕ → ℝ) :
    vectorCost L q S u =
      ∑ s ∈ S, ∑ t ∈ S, u s * u t *
        (1 / ((q : ℝ) - 1) * (if s = t then c s else 0) +
          Tail.principal L * (c s * c t) * log ((q : ℝ) * d s * d t)) := by
  rw [vectorCost, sum_diagonal, mul_assoc (Tail.principal L),
    ← sum_pair_logs hq hS (fun s => c s * u s)]
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro t _
  ring

private lemma expand_charge (n q : ℕ) (S : Finset (Finset ℕ)) (u : Finset ℕ → ℝ) :
    (∑ b ∈ bases n, weight n b * (hit n q b * vectorRow n S u b ^ 2)) =
      ∑ s ∈ S, ∑ t ∈ S, u s * u t *
        ∑ b ∈ bases n, weight n b * (hit n q b * (basis n s b * basis n t b)) := by
  calc
    _ = ∑ b ∈ bases n, ∑ s ∈ S, ∑ t ∈ S, u s * u t *
        (weight n b * (hit n q b * (basis n s b * basis n t b))) := by
      apply sum_congr rfl
      intro b _
      rw [vectorRow, pow_two, sum_mul_sum]
      simp only [mul_sum]
      apply sum_congr rfl
      intro s _
      apply sum_congr rfl
      intro t _
      ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro s _
      rw [sum_comm]
      simp only [mul_sum]

/-- Nonnegativity of the vector permits termwise application of `pair_upper`.
Normalization will be used only in the first-forbidden-prime argument. -/
theorem quadratic_upper (hn : 442414 < n) (hq : q ∈ moduli n)
    (hS : S ⊆ supports q) (hu : ∀ s ∈ S, 0 ≤ u s) :
    (∑ b ∈ bases n, weight n b * (hit n q b * vectorRow n S u b ^ 2)) ≤
      (n : ℝ) * vectorCost (log n) q S u := by
  have hp := (mem_moduli_iff.mp hq).2.1.pos
  rw [expand_charge, vectorCost_eq_pair_sum _ hp hS, mul_sum]
  apply sum_le_sum
  intro s hs
  rw [mul_sum]
  apply sum_le_sum
  intro t ht
  rw [mul_left_comm (n : ℝ)]
  exact mul_le_mul_of_nonneg_left (pair_upper hn hq (hS hs) (hS ht))
    (mul_nonneg (hu s hs) (hu t ht))

end Conjectures.Goldbach.GmxRoughFifthMass.Sieve
