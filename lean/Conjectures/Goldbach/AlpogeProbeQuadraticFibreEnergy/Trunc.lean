import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.Defs

noncomputable section
open Finset
namespace ProbeSieve

private theorem full_weight (P : Finset ℕ) (k : ℕ) (a : ℝ)
    (ha : ∀ p ∈ P, 0 ≤ a * ((k:ℝ) / p) + 1) :
    (∑ D ∈ P.powerset, a^D.card * ∏ p ∈ D, (k:ℝ) / p) ≤
      Real.exp (a * k * ∑ p ∈ P, 1 / (p:ℝ)) := by
  have h := Finset.prod_le_prod₀ ha (fun p _ => Real.add_one_le_exp (a * ((k:ℝ) / p)))
  rw [Finset.prod_add_one, ← Real.exp_sum] at h
  simp only [Finset.prod_mul_distrib, prod_const] at h
  refine h.trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  congr 1
  exact sum_congr rfl fun p _ => by ring

theorem trunc (P : Finset ℕ) (k m : ℕ) (hp : ∀ p ∈ P, k ≤ p ∧ 0 < p) :
    (∑ D ∈ P.powerset.filter (fun D => D.card ≤ m), (-1:ℝ)^D.card * ∏ p ∈ D, (k:ℝ) / p) ≤
      Real.exp (-(k:ℝ) * ∑ p ∈ P, 1 / (p:ℝ)) +
      Real.exp (2 * (k:ℝ) * (∑ p ∈ P, 1 / (p:ℝ)) - m * Real.log 2) := by
  have hneg := full_weight P k (-1) (by
    intro p h
    have h1 : (k:ℝ)/p ≤ 1 := (div_le_one (by exact_mod_cast (hp p h).2)).2
      (by exact_mod_cast (hp p h).1)
    linarith)
  rw [neg_one_mul] at hneg
  have hpos := full_weight P k 2 (fun p _ => by positivity)
  rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  refine le_trans ?_ (add_le_add hneg (div_le_div_of_nonneg_right hpos (by positivity)))
  rw [sum_filter, Finset.sum_div, ← Finset.sum_add_distrib]
  refine sum_le_sum fun D _ => ?_
  have hw : 0 ≤ ∏ p ∈ D, (k:ℝ) / p := prod_nonneg fun p _ => by positivity
  by_cases h : D.card ≤ m
  · rw [ite_eq_left h]
    exact le_add_of_nonneg_right (by positivity)
  rw [ite_eq_right h, mul_div_right_comm, ← add_mul]
  refine mul_nonneg ?_ hw
  have h1 : 1 ≤ (2:ℝ)^D.card / 2^m :=
    (one_le_div (by positivity)).2 (pow_le_pow_right₀ (by norm_num) (le_of_not_ge h))
  have h2 : -1 ≤ (-1:ℝ)^D.card := by
    have : |(-1:ℝ)^D.card| ≤ 1 := by simp [abs_pow]
    exact (abs_le.mp this).1
  linarith

end ProbeSieve
