import Conjectures.Goldbach.Anon03Single.AsIKern
import Conjectures.Goldbach.Anon03Single.AsITau

open Finset
open scoped Classical

namespace ASingle.TI

private lemma diag_row {X R r : ℕ} (hr : 0 < r) (P : Finset ℕ) (a : ℕ → ℕ → ℝ)
    (ha : ∀ p ∈ P, |a p r| ≤ (r.divisors.card:ℝ)^3 * Lg X ^ 8 / (r:ℝ))
    (hk : (∑ p ∈ P, ∑ q ∈ P, kern r p q / ((p:ℝ)*q)) ≤
      6 * Lg X ^ 2 * (r.divisors.card:ℝ) * (r:ℝ) / (R:ℝ)) :
    (∑ p ∈ P, ∑ q ∈ P, |a p r| * |a q r| * ((X:ℝ)^2 / ((p:ℝ)*q) * kern r p q)) ≤
      6 * Lg X ^ 18 * ((X:ℝ)^2 / R) * ((r.divisors.card:ℝ)^7 / (r:ℝ)) := by
  let w := (r.divisors.card:ℝ)^3 * Lg X ^ 8 / (r:ℝ)
  have hw : 0 ≤ w := by unfold w; positivity
  calc
    _ ≤ w * w * (X:ℝ)^2 * (∑ p ∈ P, ∑ q ∈ P, kern r p q / ((p:ℝ)*q)) := by
      simp only [mul_sum]
      refine sum_le_sum fun p hp => sum_le_sum fun q hq => ?_
      have hk0 : 0 ≤ kern r p q := by
        unfold kern
        exact sum_nonneg fun d _ => by split <;> positivity
      calc
        _ ≤ w * w * ((X:ℝ)^2 / ((p:ℝ)*q) * kern r p q) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (ha p hp) (ha q hq) (abs_nonneg _) hw)
            (by positivity)
        _ = _ := by ring
    _ ≤ w * w * (X:ℝ)^2 * (6 * Lg X ^ 2 * (r.divisors.card:ℝ) * (r:ℝ) / (R:ℝ)) :=
      mul_le_mul_of_nonneg_left hk (by positivity)
    _ = _ := by
      unfold w
      have hr' : (r:ℝ) ≠ 0 := by positivity
      field_simp

/-- Contribution of matching Ramanujan moduli to the weighted covariance. -/
lemma bil_big_diag {X R Q : ℕ} (hX : 1 ≤ X) (hR : 1 ≤ R) (hQ : Q ≤ X)
    (P : Finset ℕ) (hP : P ⊆ Ioc R Q) (a : ℕ → ℕ → ℝ)
    (ha1 : ∀ p ∈ P, ∀ r ∈ Ioc R Q, |a p r| ≤ (r.divisors.card:ℝ)^3 * Lg X ^ 8 / (r:ℝ)) :
    (∑ p ∈ P, ∑ q ∈ P, ∑ r ∈ Ioc R Q,
      |a p r| * |a q r| * ((X:ℝ)^2 / ((p:ℝ)*q) * kern r p q)) ≤
      6 * Lg X ^ 146 * ((X:ℝ)^2 / R) := by
  have hPX : P ⊆ Ioc R X := fun p hp =>
    mem_Ioc.mpr ⟨(mem_Ioc.mp (hP hp)).1, (mem_Ioc.mp (hP hp)).2.trans hQ⟩
  have hsub : Ioc R Q ⊆ Icc 1 X := fun r hr =>
    mem_Icc.mpr ⟨hR.trans (mem_Ioc.mp hr).1.le, (mem_Ioc.mp hr).2.trans hQ⟩
  let K := 6 * Lg X ^ 18 * ((X:ℝ)^2 / R)
  have hK : 0 ≤ K := by unfold K; positivity
  calc
    _ = ∑ r ∈ Ioc R Q, ∑ p ∈ P, ∑ q ∈ P,
        |a p r| * |a q r| * ((X:ℝ)^2 / ((p:ℝ)*q) * kern r p q) := by
      rw [sum_comm (s := Ioc R Q) (t := P)]
      exact sum_congr rfl fun p _ => sum_comm
    _ ≤ ∑ r ∈ Ioc R Q, K * ((r.divisors.card:ℝ)^7 / (r:ℝ)) := by
      refine sum_le_sum fun r hr => ?_
      have hrR := (mem_Ioc.mp hr).1
      exact diag_row (lt_of_le_of_lt (Nat.zero_le R) hrR) P a (fun p hp => ha1 p hp r hr)
        (kern_bound hX hR P hPX hrR)
    _ ≤ K * (∑ r ∈ Icc 1 X, (r.divisors.card:ℝ)^7 / (r:ℝ)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => by positivity) hK
    _ ≤ K * Lg X ^ (2^7 : ℕ) := mul_le_mul_of_nonneg_left (tau_harm 7 hX) hK
    _ = _ := by unfold K; ring

end ASingle.TI
