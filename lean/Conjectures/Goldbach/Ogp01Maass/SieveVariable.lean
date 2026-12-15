import Conjectures.Goldbach.Ogp01Maass.SieveInput

open Finset Filter
noncomputable section
namespace MaassReduction.Sift

-- The probability of belonging to a reduced class varies with the index n.
-- Keep this dependence inside the elementary symmetric sums.
lemma variable_sieve {P T : Finset ℕ} {W : ℕ → ℝ} {ρ : ℕ → ℕ → ℝ}
    {m : ℕ} {A E : ℝ} {h : ℤ} (hW : ∀ n ∈ T, 0 ≤ W n)
    (hρ : ∀ n ∈ T, ∀ p ∈ P, 0 ≤ ρ n p ∧ ρ n p ≤ 1)
    (hmain : ∀ n ∈ T, (∏ p ∈ P, (1 - ρ n p)) +
      ((P.sum (ρ n)) ^ (2*m+1)) / (Nat.factorial (2*m+1) : ℝ) ≤ A)
    (hAP : ∀ J ⊆ P, J.card ≤ 2*m →
      |(∑ n ∈ T, W n * ∏ p ∈ J, hit h n p) - (∑ n ∈ T, W n * ∏ p ∈ J, ρ n p)| ≤ E) :
    ∑ n ∈ T, W n * ∏ p ∈ P, (1 - hit h n p) ≤
      (T.sum W) * A + ∑ k ∈ Icc 0 (2*m), (Nat.choose P.card k : ℝ) * E := by
  let e := fun (x : ℕ → ℝ) (k : ℕ) => ∑ J ∈ P.powersetCard k, ∏ p ∈ J, x p
  let b := fun x => ∑ k ∈ Icc 0 (2*m), (-1:ℝ)^k * e x k
  have layer (k : ℕ) (hk : k ≤ 2*m) :
      |(∑ n ∈ T, W n * e (hit h n) k) - (∑ n ∈ T, W n * e (ρ n) k)| ≤ Nat.choose P.card k * E := by
    simp only [e, Finset.mul_sum]
    rw [sum_comm, sum_comm (s := T), ← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _J ∈ P.powersetCard k, E := by
        refine sum_le_sum fun J hJ => hAP J (mem_powersetCard.mp hJ).1 ?_
        exact (mem_powersetCard.mp hJ).2.trans_le hk
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_powersetCard]
  have signed (k : ℕ) (hk : k ≤ 2*m) :
      (∑ n ∈ T, W n * ((-1:ℝ)^k * e (hit h n) k)) ≤
        (∑ n ∈ T, W n * ((-1:ℝ)^k * e (ρ n) k)) + Nat.choose P.card k * E := by
    simp only [mul_left_comm _ ((-1:ℝ)^k), ← Finset.mul_sum]
    rw [← sub_le_iff_le_add', ← mul_sub]
    apply (le_abs_self _).trans
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact layer k hk
  have main (n) (hn : n ∈ T) : b (ρ n) ≤ A := by
    have hb := (MS789.bon P (ρ n) (2*m) (hρ n hn)).2.2
    exact le_trans (sub_le_iff_le_add'.mp ((le_abs_self _).trans (hb.1.trans hb.2))) (hmain n hn)
  calc
    _ ≤ ∑ n ∈ T, W n * b (hit h n) := sum_le_sum fun n hn =>
        mul_le_mul_of_nonneg_left (MS789.bon P (hit h n) m (fun p _ => hit_range h n p)).1 (hW n hn)
    _ = ∑ k ∈ Icc 0 (2*m), ∑ n ∈ T, W n * ((-1:ℝ)^k * e (hit h n) k) := by
      unfold b
      simp only [Finset.mul_sum]
      rw [sum_comm]
    _ ≤ ∑ k ∈ Icc 0 (2*m), ((∑ n ∈ T, W n * ((-1:ℝ)^k * e (ρ n) k)) + Nat.choose P.card k * E) :=
      sum_le_sum fun k hk => signed k (mem_Icc.mp hk).2
    _ = (∑ n ∈ T, W n * b (ρ n)) + ∑ k ∈ Icc 0 (2*m), (Nat.choose P.card k : ℝ) * E := by
      rw [sum_add_distrib,sum_comm]
      simp only [b,Finset.mul_sum]
    _ ≤ _ := by
      rw [sum_mul]
      exact add_le_add_left (sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (main n hn) (hW n hn)) _

end MaassReduction.Sift
end
