import Conjectures.Goldbach.Ogp05Divisor.AdBase
import Conjectures.Goldbach.Anon05Conditional.AcShell

open Finset Real Filter GaussianChen GaussDisk UniqueFactorizationMonoid
open scoped Classical
noncomputable section
namespace Dv05Aux

theorem p_omega_mul {z w : G} (hz : z ≠ 0) (hw : w ≠ 0) :
    omega (z*w) = omega z + omega w := by
  unfold omega
  rw [Multiset.card_eq_card_of_rel (factors_mul hz hw),Multiset.card_add]

theorem p_omega_prod (z : G) (A : Finset G) (hA : ∀ p ∈ A, Prime p) :
    omega (∏ p ∈ A, p ^ gVal z p) = ∑ p ∈ A, gVal z p := by
  induction A using Finset.induction_on with
  | empty =>
    simp only [prod_empty,sum_empty,omega,(factors_eq_zero one_ne_zero).mpr isUnit_one,
      Multiset.card_zero]
  | @insert p A hp ih =>
    have hp' := hA p (mem_insert_self ..)
    have ht (r : G) (hr : r ∈ A) := hA r (mem_insert_of_mem hr)
    have ht' : (∏ r ∈ A, r ^ gVal z r) ≠ 0 :=
      prod_ne_zero_iff.mpr (fun r hr => pow_ne_zero _ (ht r hr).ne_zero)
    rw [prod_insert hp,sum_insert hp,p_omega_mul (pow_ne_zero _ hp'.ne_zero) ht',ih ht]
    unfold omega
    rw [Multiset.card_eq_card_of_rel (factors_pow _),Multiset.card_nsmul,
      card_factors_of_irreducible hp'.irreducible,mul_one]

theorem p_omega_eq {z : G} (hz : z ≠ 0) {M : ℕ} (hM : gnorm z ≤ M) :
    omega z = ∑ p ∈ gPrimaryPrimes M, gVal z p := by
  have hs : gPrimeFactors z ⊆ gPrimaryPrimes M := by
    intro p hp
    obtain ⟨_,hp,hd⟩ := mem_gPrimeFactors.mp hp
    exact mem_gPrimaryPrimes.mpr ⟨hp,(gnorm_le_of_dvd hz hd).trans hM⟩
  obtain ⟨u,hu⟩ := associated_prod_gPrimeFactors z hz
  have hu' : omega u = 0 := by
    rw [omega,(factors_eq_zero u.ne_zero).mpr u.isUnit,Multiset.card_zero]
  rw [← sum_subset hs (f:=gVal z) (fun p hp hnot =>
    gVal_eq_zero_of_not_mem hz (mem_gPrimaryPrimes.mp hp).1 hnot)]
  rw [← p_omega_prod z _ (fun p h => (mem_gPrimeFactors.mp h).2.1.2),
    ← hu,p_omega_mul hz u.ne_zero,hu',add_zero]

def p_hit (q z : G) : ℝ := if q ∣ z then 1 else 0

theorem p_val {p z : G} (hz : z ≠ 0) {M : ℕ} (hM : gnorm z ≤ M) (hp : Prime p) :
    (gVal z p:ℝ) = p_hit p z + ∑ k ∈ range M, p_hit (p^(k+2)) z := by
  have hb := gnorm_le_of_dvd hz (pow_gVal_dvd hz hp)
  rw [gnorm_pow] at hb
  have hk : gVal z p ≤ M := (Nat.lt_two_pow_self (n:=gVal z p)).le.trans
    ((Nat.pow_le_pow_left (gnorm_prime_ge_two hp) _).trans (hb.trans hM))
  have he : (range M).filter (fun k => p^(k+2) ∣ z) = range (gVal z p-1) := by
    ext k
    rw [mem_filter,mem_range,mem_range,pow_dvd_iff_le_gVal hz hp]
    omega
  have hs : (∑ k ∈ range M, p_hit (p^(k+2)) z) = ((gVal z p-1:ℕ):ℝ) := by
    simp only [p_hit,← sum_filter,he,sum_const,nsmul_eq_mul,mul_one,card_range]
  rw [hs,p_hit,← gVal_pos_iff hz hp]
  split
  · rw [Nat.cast_sub (by omega : 1 ≤ gVal z p),Nat.cast_one]
    ring
  · simp [show gVal z p = 0 by omega]

def p_rest (X : ℕ) (z : G) : ℝ := (omega z:ℝ) - small X z
def p_ball (M : ℕ) := (disk M).erase 0

theorem p_rest_eq (X : ℕ) (hP : P X ⊆ gPrimaryPrimes (4*X))
    {z : G} (hz : z ∈ p_ball (4*X)) :
    p_rest X z = (∑ p ∈ gPrimaryPrimes (4*X) \ P X, p_hit p z) +
      ∑ p ∈ gPrimaryPrimes (4*X), ∑ k ∈ range (4*X), p_hit (p^(k+2)) z := by
  obtain ⟨hz₀,hz'⟩ := mem_erase.mp hz
  rw [mem_disk,N_nat,Nat.cast_le] at hz'
  have hs : (small X z : ℝ) = ∑ p ∈ P X, p_hit p z := by
    simp only [small,p_hit,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [p_rest,hs,p_omega_eq hz₀ hz',Nat.cast_sum,
    sum_congr rfl (fun p hp => p_val hz₀ hz' (mem_gPrimaryPrimes.mp hp).1.2),
    sum_add_distrib,sum_sdiff_eq_sub hP]
  ring

theorem p_rest_nn (X : ℕ) (hP : P X ⊆ gPrimaryPrimes (4*X))
    {z : G} (hz : z ∈ p_ball (4*X)) : 0 ≤ p_rest X z := by
  have hp (q : G) : 0 ≤ p_hit q z := by unfold p_hit; split <;> simp
  rw [p_rest_eq _ hP hz]
  exact add_nonneg (sum_nonneg fun _ _ => hp _) (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => hp _)

theorem p_hit_sum (M : ℕ) {q : G} (hq : q ≠ 0) :
    (∑ z ∈ p_ball M, p_hit q z) ≤ 47 * M * (1 / N q) := by
  let S := (p_ball M).filter (fun z => q ∣ z)
  have he : (∑ z ∈ p_ball M, p_hit q z) = (S.card:ℝ) := by
    simp only [p_hit,S,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [he]
  have hp := N_pos hq
  by_cases hs : S.Nonempty
  · obtain ⟨z,hz⟩ := hs
    obtain ⟨hz,hd⟩ := mem_filter.mp hz
    obtain ⟨hz₀,hz⟩ := mem_erase.mp hz
    have hM := (N_dvd hz₀ hd).trans (mem_disk.mp hz)
    have hsub : S ⊆ coset M q 0 := by
      intro w hw
      obtain ⟨hw,hw'⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨(mem_erase.mp hw).2,by simpa using hw'⟩
    have h₁ : 1 ≤ (M:ℝ) / N q := (le_div_iff₀ hp).mpr (by simpa)
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
    exact (coset_le (Nat.cast_nonneg M) hq 0 h₁ le_rfl).trans_eq (by ring)
  rw [not_nonempty_iff_eq_empty.mp hs,card_empty,Nat.cast_zero]
  positivity

theorem p_geo {r : ℝ} (hr : 2 ≤ r) (M : ℕ) :
    (∑ k ∈ range M, 1 / r^(k+2)) ≤ 2 * (1 / r^2) := by
  have hr' : 0 < r := by linarith
  induction M with
  | zero => rw [sum_range_zero]; positivity
  | succ M ih =>
    rw [sum_range_succ']
    have he : (∑ k ∈ range M, 1 / r^(k+1+2)) =
        (∑ k ∈ range M, 1 / r^(k+2)) / r := by
      rw [sum_div]
      refine sum_congr rfl fun k _ => ?_
      rw [show k+1+2 = (k+2)+1 by omega,pow_succ,div_div]
    rw [he]
    have hi : (∑ k ∈ range M, 1 / r^(k+2)) / r ≤ 1 / r^2 := by
      rw [div_le_iff₀ hr']
      exact ih.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hr (by positivity))
    linarith

theorem p_power_sum (M : ℕ) :
    (∑ p ∈ gPrimaryPrimes M, ∑ k ∈ range M, ∑ z ∈ p_ball M, p_hit (p^(k+2)) z) ≤
      47 * (M:ℝ) := by
  have h (p : G) (hp : p ∈ gPrimaryPrimes M) :
      (∑ k ∈ range M, ∑ z ∈ p_ball M, p_hit (p^(k+2)) z) ≤
        (47 * M) * (2 * (1 / (N p)^2)) := by
    have hp' := (mem_gPrimaryPrimes.mp hp).1.2
    have h₂ : 2 ≤ N p := by rw [N_nat]; exact_mod_cast gnorm_prime_ge_two hp'
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (p_geo h₂ M) (by positivity))
    rw [mul_sum]
    exact sum_le_sum fun k _ => (p_hit_sum M (pow_ne_zero (k+2) hp'.ne_zero)).trans_eq
      (by rw [N_pow])
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum,← mul_sum]
  exact mul_le_of_le_one_right (by positivity) (by linarith [Ac05.shell M])

end Dv05Aux
