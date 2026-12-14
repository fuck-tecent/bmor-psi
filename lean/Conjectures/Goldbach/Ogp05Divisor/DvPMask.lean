import Conjectures.Goldbach.Ogp05Divisor.DvPBasic
import Conjectures.Goldbach.Ogp05Divisor.AdPTail
import Conjectures.Goldbach.Anon05Conditional.AcShell
import Conjectures.Goldbach.Ogp05Divisor.DvSq

open Finset GaussDisk GaussianChen Dv05Aux
open scoped Classical
noncomputable section
namespace Dv05

def p_debit (M k : ℕ) (z : G) :=
  (∑ p ∈ primes k, p_hit (p^k) z) +
    ∑ p ∈ gPrimaryPrimes M \ gPrimaryPrimes k, p_hit (p^2) z

theorem p_hit_nn (q z : G) : 0 ≤ p_hit q z := by
  unfold p_hit
  split <;> simp

theorem p_debit_nn (M k : ℕ) (z : G) : 0 ≤ p_debit M k z := by
  exact add_nonneg (sum_nonneg fun _ _ => p_hit_nn _ _) (sum_nonneg fun _ _ => p_hit_nn _ _)

theorem p_no_debit {z : G} {M k : ℕ} (hz : z ∈ p_ball M) (hl : p_debit M k z < 1) :
    approxOdd k z = oddPart z := by
  obtain ⟨hz₀,hz'⟩ := mem_erase.mp hz
  rw [mem_disk,N_nat,Nat.cast_le] at hz'
  let A := primes k ∪ gPrimeFactors z
  have hs : (∑ p ∈ primes k, p_hit (p^k) z) < 1 := by
    refine lt_of_le_of_lt (le_add_of_nonneg_right ?_) hl
    exact sum_nonneg fun _ _ => p_hit_nn _ _
  have hh : (∑ p ∈ gPrimaryPrimes M \ gPrimaryPrimes k, p_hit (p^2) z) < 1 := by
    refine lt_of_le_of_lt (le_add_of_nonneg_left ?_) hl
    exact sum_nonneg fun _ _ => p_hit_nn _ _
  calc
    _ = ∏ p ∈ primes k, o (gVal z p) := by
      refine prod_congr rfl fun p hp => ?_
      have hnot : ¬ p^k ∣ z := by
        intro hd
        have h₁ := lt_of_le_of_lt (single_le_sum (f := fun p => p_hit (p^k) z)
          (fun _ _ => p_hit_nn _ _) hp) hs
        simp [p_hit,hd] at h₁
      rw [ite_eq_right hnot]
    _ = ∏ p ∈ A, o (gVal z p) := by
      refine prod_subset subset_union_left ?_
      intro p hp hnot
      obtain ⟨_,hp',hd⟩ := mem_gPrimeFactors.mp ((mem_union.mp hp).resolve_left hnot)
      have hpM : p ∈ gPrimaryPrimes M \ gPrimaryPrimes k :=
        mem_sdiff.mpr ⟨mem_gPrimaryPrimes.mpr ⟨hp',(gnorm_le_of_dvd hz₀ hd).trans hz'⟩,hnot⟩
      have hnot' : ¬p^2 ∣ z := by
        intro hd'
        have h₂ := lt_of_le_of_lt (single_le_sum (f := fun p => p_hit (p^2) z)
          (fun _ _ => p_hit_nn _ _) hpM) hh
        simp [p_hit,hd'] at h₂
      rw [pow_dvd_iff_le_gVal hz₀ hp'.2,not_le] at hnot'
      have hv := (gVal_pos_iff hz₀ hp'.2).mpr hd
      rw [show gVal z p = 1 by omega,o_one]
    _ = oddPart z := by
      symm
      refine prod_subset subset_union_right ?_
      intro p hp hnot
      have hp' := (mem_gPrimaryPrimes.mp ((mem_union.mp hp).resolve_right hnot)).1
      rw [gVal_eq_zero_of_not_mem hz₀ hp' hnot,o_zero]

theorem p_debit_le {z : G} {M k : ℕ} (hz : z ∈ p_ball M) (hw : z+1 ∈ p_ball M) :
    |good z - mask k z| ≤ p_debit M k z + p_debit M k (z+1) := by
  have h₁ := p_debit_nn M k z
  have h₂ := p_debit_nn M k (z+1)
  by_cases h : 1 ≤ p_debit M k z + p_debit M k (z+1)
  · refine le_trans ?_ h
    unfold good mask
    split_ifs <;> norm_num
  rw [good,mask,p_no_debit hz (by linarith : p_debit M k z < 1),
    p_no_debit hw (by linarith : p_debit M k (z+1) < 1),sub_self,abs_zero]
  exact add_nonneg h₁ h₂

theorem p_k_bound {r : ℝ} (hr : 2 ≤ r) {k : ℕ} (hk : 2 ≤ k) :
    1/r^k ≤ 4/k * (1/r^2) := by
  have hr' : 0 < r := by linarith
  have hkp : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h₂ : (k:ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n:=k)).le
  rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_one]
  refine (mul_le_mul_of_nonneg_right h₂ (sq_nonneg r)).trans ?_
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add,pow_add]
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hr j
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg r)]

theorem p_small_pows {k : ℕ} (hk : 2 ≤ k) :
    (∑ p ∈ primes k, 1 / N p ^ k) ≤ 4/(k:ℝ) := by
  refine le_trans (b:=∑ p ∈ primes k, 4/(k:ℝ) * (1/N p^2)) (sum_le_sum ?_) ?_
  · intro p hp
    apply p_k_bound _ hk
    rw [N_nat]
    exact_mod_cast gnorm_prime_ge_two (mem_gPrimaryPrimes.mp hp).1.2
  rw [← mul_sum]
  exact mul_le_of_le_one_right (by positivity) ((Ac05.shell k).trans (by norm_num))

end Dv05

namespace Dv05

theorem p_bound_cost (M k : ℕ) (hk : 2 ≤ k) :
    (∑ z ∈ p_ball M, p_debit M k z) ≤ 9024*(M:ℝ)/k := by
  have hcnt (S : Finset G) (hS : ∀ p ∈ S, p ≠ 0) (a : ℕ) :
      (∑ z ∈ p_ball M, ∑ p ∈ S, p_hit (p^a) z) ≤
        47 * M * (∑ p ∈ S, 1/(N p)^a) := by
    rw [sum_comm,mul_sum]
    exact sum_le_sum fun p hp => (p_hit_sum M (pow_ne_zero a (hS p hp))).trans_eq
      (by rw [N_pow])
  unfold p_debit
  rw [sum_add_distrib]
  refine (add_le_add
    (hcnt (primes k) (fun _ hp => (mem_gPrimaryPrimes.mp hp).1.2.ne_zero) k)
    (hcnt (gPrimaryPrimes M \ gPrimaryPrimes k)
      (fun _ hp => (mem_gPrimaryPrimes.mp (mem_sdiff.mp hp).1).1.2.ne_zero) 2)).trans ?_
  rw [← mul_add]
  exact (mul_le_mul_of_nonneg_left (add_le_add (p_small_pows hk)
    (sq_tail M k (by omega))) (by positivity : 0 ≤ 47*(M:ℝ))).trans_eq (by ring)

theorem p_pull_cost (X k : ℕ) (hx : 10000 ≤ X) (hk : 2 ≤ k)
    (f : ℤ × ℤ → G) (hf : Function.Injective f)
    (hg : ∀ w ∈ As05.S X, f w ∈ p_ball (4*X)) :
    (∑ w ∈ As05.S X, p_debit (4*X) k (f w)) ≤ 36096 * (As05.S X).card / (k:ℝ) := by
  rw [← sum_image (f:=p_debit (4*X) k) hf.injOn]
  refine (sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hg)
    (fun _ _ _ => p_debit_nn (4*X) k _)).trans ((p_bound_cost _ _ hk).trans ?_)
  push_cast
  exact div_le_div_of_nonneg_right (by linarith [As05.S_lower hx]) (by positivity)

theorem mask_cost : ∃ C : ℝ, 0 < C ∧ ∀ X k : ℕ, 10000 ≤ X → 2 ≤ k →
    (∑ w ∈ As05.S X, |good (As05.Z w) - mask k (As05.Z w)|) ≤
      C * ((As05.S X).card:ℝ) / k := by
  refine ⟨72192,by norm_num,?_⟩
  intro X k hx hk
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have h (w : ℤ × ℤ) (hw : w ∈ As05.S X) := p_in X hx' hw
  refine (sum_le_sum (fun w hw => p_debit_le (k:=k) (h w hw).1 (h w hw).2)).trans ?_
  rw [sum_add_distrib]
  exact (add_le_add
    (p_pull_cost X k hx hk As05.Z As05.Z_inj (fun w hw => (h w hw).1))
    (p_pull_cost X k hx hk (fun w => As05.Z w+1)
      (fun _ _ he => As05.Z_inj (add_right_cancel he)) (fun w hw => (h w hw).2))).trans_eq
    (by ring)

end Dv05
