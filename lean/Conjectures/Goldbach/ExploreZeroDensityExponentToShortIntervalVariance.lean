import Mathlib
open Finset
namespace BdhMarkovCount
lemma finite_markov {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ)
    (t : ℝ) (ht : 0 ≤ t) :
    ((s.filter (fun a => t ≤ |f a|)).card:ℝ)*t^2 ≤ ∑ a ∈ s, (f a)^2 := by
  classical
  calc
    _ = ∑ a ∈ s.filter (fun a => t ≤ |f a|), t^2 := by simp
    _ ≤ ∑ a ∈ s.filter (fun a => t ≤ |f a|), (f a)^2 := by
      apply sum_le_sum
      intro a ha
      have h := pow_le_pow_left₀ ht (mem_filter.mp ha).2 2
      simpa only [sq_abs] using h
    _ ≤ ∑ a ∈ s, (f a)^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a _ _ => sq_nonneg _)
end BdhMarkovCount

theorem Conjectures.Goldbach.ExploreZeroDensityExponentToShortIntervalVariance : (letI := Classical.propDecidable;
∀ (X : ℕ) (B ε A C η : ℝ),
  16 ≤ X → 2 < B → 0 < ε → 0 < A → 0 ≤ C → 0 < η →
  let H : ℕ := Nat.floor ((X : ℝ) ^ (1 - 2 / B + ε));
  1 ≤ H →
  let psi_diff : ℕ → ℝ := fun n =>
    ∑ m ∈ Finset.Ioc n (n + H), ArithmeticFunction.vonMangoldt m;
  (∑ n ∈ Finset.Ioc X (2 * X), (psi_diff n - (H : ℝ)) ^ 2) ≤
    C * (X : ℝ) * ((H : ℝ) ^ 2) * ((Real.log (X : ℝ)) ^ (-A)) →
  (((Finset.Ioc X (2 * X)).filter (fun n : ℕ =>
    η * (H : ℝ) ≤ |psi_diff n - (H : ℝ)|)).card : ℝ) ≤
    (C / (η ^ 2)) * (X : ℝ) * ((Real.log (X : ℝ)) ^ (-A))) := by
  classical
  intro X B ε A C η hX hB he hA hC heta H hH psi hv
  have hHp : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have ht : 0 < η * (H:ℝ) := mul_pos heta hHp
  have hm := BdhMarkovCount.finite_markov (Ioc X (2*X)) (fun n => psi n - (H:ℝ)) (η*(H:ℝ)) ht.le
  have hb := (le_div_iff₀ (sq_pos_of_pos ht)).mpr (hm.trans hv)
  calc
    _ ≤ (C*(X:ℝ)*(H:ℝ)^2*(Real.log (X:ℝ))^(-A))/(η*(H:ℝ))^2 := by
      convert hb using 1
    _ = _ := by field_simp [hHp.ne', heta.ne'] <;> ring


