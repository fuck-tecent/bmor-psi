import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.Defs

/-!
Expand a product over subsets of prime factors, then count the multiples of
the product of the selected primes.  Each extra factor has mean cost bounded
by a constant depending on the moment times the inverse square of the prime.
-/
noncomputable section
namespace PreGcd
open Finset

theorem loss_one_le (n : ℕ) : 1 ≤ loss n := by
  refine one_le_prod₀ fun p _ => le_add_of_nonneg_right ?_
  positivity

theorem loss_nonneg (n : ℕ) : 0 ≤ loss n := zero_le_one.trans (loss_one_le n)

theorem loss_mul_le (a b : ℕ) : loss (a*b) ≤ loss a * loss b := by
  have he : loss (a.gcd b) * loss (a*b) = loss a * loss b :=
    Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul a b (fun p => 1 + 16 / (p:ℝ))
  rw [← he]
  exact le_mul_of_one_le_left (loss_nonneg _) (loss_one_le _)

private lemma factor_pow (k : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    (1 + 16 / (p:ℝ)) ^ k ≤ 1 + 33 ^ k / (p:ℝ) := by
  have ht : (p:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp)
  have ht0 : 0 ≤ (p:ℝ)⁻¹ := by positivity
  simp only [div_eq_mul_inv]
  induction k with
  | zero => simp [ht0]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    refine (mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1 + 16 * (p:ℝ)⁻¹)).trans ?_
    have hA : 1 ≤ (33:ℝ)^k := one_le_pow₀ (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_right hA ht0,
      mul_le_mul_of_nonneg_left ht (show 0 ≤ (33:ℝ)^k * (p:ℝ)⁻¹ by positivity)]

private lemma expand_loss (k : ℕ) {n X : ℕ} (hn : n ∈ Icc 1 X) :
    loss n ^ k ≤ ∑ t ∈ (Icc 1 X).powerset,
      if (∏ p ∈ t, p) ∣ n then ∏ p ∈ t, (33:ℝ)^k / p else 0 := by
  have hs : n.primeFactors ⊆ Icc 1 X := by
    intro p hp
    obtain ⟨h,h',_⟩ := Nat.mem_primeFactors.mp hp
    exact mem_Icc.mpr ⟨h.pos,(Nat.le_of_dvd (mem_Icc.mp hn).1 h').trans (mem_Icc.mp hn).2⟩
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (1 + (33:ℝ)^k / p) := by
      rw [loss, ← prod_pow]
      exact prod_le_prod₀ (fun _ _ => by positivity)
        (fun p hp => factor_pow k (Nat.prime_of_mem_primeFactors hp).pos)
    _ = ∑ t ∈ n.primeFactors.powerset,
        if (∏ p ∈ t, p) ∣ n then ∏ p ∈ t, (33:ℝ)^k / p else 0 := by
      rw [prod_one_add]
      refine sum_congr rfl fun t ht => ?_
      exact (ite_eq_left ((prod_dvd_prod_of_subset t n.primeFactors (fun i => i)
        (mem_powerset.mp ht)).trans n.prod_primeFactors_dvd)).symm
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr hs) fun t _ _ => ?_
      split
      · exact prod_nonneg fun _ _ => by positivity
      · exact le_rfl

private lemma sum_multiples (k X : ℕ) (t : Finset ℕ) :
    (∑ n ∈ Icc 1 X, if (∏ p ∈ t, p) ∣ n then ∏ p ∈ t, (33:ℝ)^k / p else 0) ≤
    X * ∏ p ∈ t, (33:ℝ)^k / (p:ℝ)^2 := by
  have he : Icc 1 X = Ioc 0 X := by ext n; simp; omega
  rw [← sum_filter, he, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right Nat.cast_div_le
    (prod_nonneg fun _ _ => by positivity)).trans_eq ?_
  rw [Nat.cast_prod, div_mul_eq_mul_div, mul_div_assoc, ← prod_div_distrib]
  congr 1
  exact prod_congr rfl fun p _ => by rw [sq, div_mul_eq_div_div]

theorem loss_moment (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ,
    (∑ n ∈ Icc 1 X, loss n ^ k) ≤ C * X := by
  let f (n : ℕ) := (33:ℝ)^k / (n:ℝ)^2
  have hs : Summable f := by
    simp only [f, div_eq_mul_inv]
    exact (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left _
  have hn (n : ℕ) : 0 ≤ f n := by unfold f; positivity
  refine ⟨Real.exp (∑' n, f n), Real.exp_pos _, fun X => ?_⟩
  refine (sum_le_sum (fun _ h => expand_loss k h)).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (fun t _ => sum_multiples k X t)).trans ?_
  rw [← mul_sum, mul_comm (Real.exp _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  change (∑ t ∈ (Icc 1 X).powerset, ∏ p ∈ t, f p) ≤ _
  rw [← prod_one_add]
  exact (Real.prod_one_add_le_exp_sum _ hn).trans
    (Real.exp_le_exp.mpr (hs.sum_le_tsum _ (fun n _ => hn n)))

end PreGcd
