import Mathlib

namespace ConcAnchorDivisors
open Finset
noncomputable section

private def C (p : ℕ) : ℝ :=
  if p=2 then 41 else if p=3 then 10 else if p=5 then 4 else
  if p=7 then 3 else if p=11 then 2 else if p=13 then 4/3 else 1

private lemma one_le_C (p : ℕ) : 1 ≤ C p := by unfold C; split_ifs <;> norm_num

private lemma small {p j : ℕ} (hp : p.Prime) (hj : j ≤ 5) :
    ((j:ℝ)+1)^4 ≤ C p*(p:ℝ)^j := by
  by_cases h : 16 ≤ p
  · have hc : C p=1 := by unfold C; split_ifs <;> first | rfl | omega
    rw [hc,one_mul]
    have h16 : ((j:ℝ)+1)^4 ≤ (16:ℝ)^j := by interval_cases j <;> norm_num
    exact h16.trans (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast h) j)
  · have hp15 : p ≤ 15 := by omega
    interval_cases p <;> first | (exfalso; exact (by decide : ¬ Nat.Prime _) hp) | (interval_cases j <;> norm_num [C])

private lemma local_bound (p j : ℕ) (hp : p.Prime) :
    ((j:ℝ)+1)^4 ≤ C p*(p:ℝ)^j := by
  induction j with
  | zero => exact small hp (by decide)
  | succ j ih =>
    by_cases h : j+1 ≤ 5
    · exact small hp h
    have hj : (5:ℝ) ≤ j := by exact_mod_cast (by omega : 5 ≤ j)
    have hr : ((j+1:ℕ):ℝ)+1 ≤ (7/6:ℝ)*((j:ℝ)+1) := by push_cast; linarith
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    calc
      _ ≤ ((7/6:ℝ)*((j:ℝ)+1))^4 := pow_le_pow_left₀ (by positivity) hr _
      _ = (7/6:ℝ)^4*((j:ℝ)+1)^4 := mul_pow _ _ _
      _ ≤ (p:ℝ)*(C p*(p:ℝ)^j) :=
        mul_le_mul ((by norm_num : (7/6:ℝ)^4 ≤ 2).trans hp2) ih (by positivity) (by positivity)
      _ = _ := by rw [pow_succ]; ring

private lemma prod_cap (S : Finset ℕ) : ∏ p ∈ S, C p ≤ 11^4 := by
  let T : Finset ℕ := {2,3,5,7,11,13}
  have he : ∏ p ∈ S ∩ T,C p = ∏ p ∈ S,C p := by
    apply prod_subset inter_subset_left
    intro p hp h
    have hn : p ∉ T := fun hT => h (mem_inter.mpr ⟨hp,hT⟩)
    simp only [T,mem_insert,mem_singleton] at hn
    unfold C
    split_ifs <;> tauto
  rw [← he]
  calc
    _ ≤ ∏ p ∈ T,C p := prod_le_prod_of_subset_of_one_le₀ inter_subset_right
      (fun p _ => (one_le_C p).trans' zero_le_one) (fun p _ _ => one_le_C p)
    _ ≤ _ := by norm_num [T,C,Finset.prod_insert]

theorem tau_bound {N : ℕ} (hN : 0 < N) :
    (N.divisors.card:ℝ) ≤ 11*(N:ℝ)^(1/4:ℝ) := by
  have hpr : (N:ℝ) = ∏ p ∈ N.primeFactors,(p:ℝ)^N.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hN.ne'
  have heq : (N.divisors.card:ℝ) = ∏ p ∈ N.primeFactors, ((N.factorization p:ℝ)+1) := by
    exact_mod_cast Nat.card_divisors hN.ne'
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
  calc
    _ = ∏ p ∈ N.primeFactors, ((N.factorization p:ℝ)+1)^4 := by rw [heq,Finset.prod_pow]
    _ ≤ ∏ p ∈ N.primeFactors,C p*(p:ℝ)^N.factorization p :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun p hp => local_bound _ _ (Nat.prime_of_mem_primeFactors hp))
    _ ≤ 11^4 * (N:ℝ) := by rw [Finset.prod_mul_distrib,←hpr]; exact mul_le_mul_of_nonneg_right (prod_cap _) (by positivity)
    _ = _ := by rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg N)]; norm_num

end
end ConcAnchorDivisors
