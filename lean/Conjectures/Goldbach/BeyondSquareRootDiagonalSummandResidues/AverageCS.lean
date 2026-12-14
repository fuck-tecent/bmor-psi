import Mathlib

/- Pointwise and weighted Cauchy-Schwarz inequalities for finite sums and averages. -/
namespace GBDiag

open Finset
open scoped BigOperators

theorem sum_cs_of_pointwise {ι : Type} (S : Finset ι) (a b c : ι → ℝ)
    (hb : ∀ i ∈ S, 0 ≤ b i) (hc : ∀ i ∈ S, 0 ≤ c i)
    (h : ∀ i ∈ S, (a i)^2 ≤ b i * c i) :
    (∑ i ∈ S, a i)^2 ≤ (∑ i ∈ S, b i) * (∑ i ∈ S, c i) := by
  have hpair : ∀ i ∈ S, ∀ j ∈ S, 2 * (a i * a j) ≤ b i * c j + b j * c i := by
    intro i hi j hj
    have hprod : (a i)^2 * (a j)^2 ≤ (b i * c i) * (b j * c j) :=
      mul_le_mul (h i hi) (h j hj) (sq_nonneg _) (mul_nonneg (hb i hi) (hc i hi))
    nlinarith [sq_nonneg (b i * c j - b j * c i),
      mul_nonneg (hb i hi) (hc j hj), mul_nonneg (hb j hj) (hc i hi)]
  have hsum : ∑ i ∈ S, ∑ j ∈ S, 2 * (a i * a j) ≤
      ∑ i ∈ S, ∑ j ∈ S, (b i * c j + b j * c i) :=
    sum_le_sum fun i hi => sum_le_sum fun j hj => hpair i hi j hj
  have hlhs : ∑ i ∈ S, ∑ j ∈ S, 2 * (a i * a j) = 2 * (∑ i ∈ S, a i)^2 := by
    rw [sq, sum_mul_sum]
    simp_rw [mul_sum]
  have hrhs : ∑ i ∈ S, ∑ j ∈ S, (b i * c j + b j * c i) =
      2 * ((∑ i ∈ S, b i) * (∑ i ∈ S, c i)) := by
    simp_rw [sum_add_distrib]
    rw [← sum_mul_sum, sum_comm, ← sum_mul_sum, two_mul]
  linarith

theorem avg_cs_of_pointwise {ι : Type} (S : Finset ι) (a b c : ι → ℝ)
    (hb : ∀ i ∈ S, 0 ≤ b i) (hc : ∀ i ∈ S, 0 ≤ c i)
    (h : ∀ i ∈ S, (a i)^2 ≤ b i * c i) :
    (𝔼 i ∈ S, a i)^2 ≤ (𝔼 i ∈ S, b i) * (𝔼 i ∈ S, c i) := by
  simp only [expect_eq_sum_div_card, div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (sum_cs_of_pointwise S a b c hb hc h) (sq_nonneg _)

theorem avg_weight_cs {ι : Type} (S : Finset ι) (a b : ι → ℝ)
    (hb : ∀ i ∈ S, 0 ≤ b i) :
    (𝔼 i ∈ S, b i * a i)^2 ≤ (𝔼 i ∈ S, b i) * (𝔼 i ∈ S, b i * (a i)^2) :=
  avg_cs_of_pointwise S (fun i => b i * a i) b (fun i => b i * (a i)^2) hb
    (fun i hi => mul_nonneg (hb i hi) (sq_nonneg (a i)))
    (fun _ _ => le_of_eq (by ring))

end GBDiag
