import Mathlib

open Finset
noncomputable section
namespace SpherePC

def bin (n : ℕ) (p : ℝ) (k : ℕ) := p^k * (1-p)^(n-k) * n.choose k

variable {n s k : ℕ} {p : ℝ}

theorem bin_nn (n : ℕ) (hp : 0 < p) (hq : p < 1) (k : ℕ) : 0 ≤ bin n p k := by
  unfold bin; have := sub_pos.mpr hq; positivity

theorem bin_step (p : ℝ) (hk : k < n) :
    bin n p (k+1) * ((k+1:ℝ)*(1-p)) = bin n p k * ((n-(k:ℝ))*p) := by
  have hc : (n.choose (k+1):ℝ) * ((k:ℝ)+1) = n.choose k * ((n:ℝ)-k) := by
    rw [← Nat.cast_sub hk.le]
    exact_mod_cast Nat.choose_succ_right_eq n k
  unfold bin
  rw [pow_succ,show n-k = n-(k+1)+1 by omega,pow_succ (1-p)]
  linear_combination p^k*p*(1-p)^(n-(k+1))*(1-p) * hc

theorem bin_low (hp : 0 < p) (hq : p < 1) (he : (n:ℝ)*p = s)
    (hs : s ≤ n) (hk : k ≤ s) : bin n p k ≤ bin n p s := by
  have ha : MonotoneOn (bin n p) (Set.Iic s) := by
    intro i hi j hj hij
    change j ≤ s at hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih =>
      refine (ih (by omega)).trans ?_
      have h1 : (j:ℝ)+1 ≤ s := by exact_mod_cast hj
      have h2 : ((j:ℝ)+1)*(1-p) ≤ (n-(j:ℝ))*p := by linarith
      apply le_of_mul_le_mul_right _ (mul_pos (by positivity : 0 < (j:ℝ)+1) (sub_pos.mpr hq))
      rw [bin_step p (by omega : j < n)]
      exact mul_le_mul_of_nonneg_left h2 (bin_nn n hp hq _)
  exact ha hk (le_refl s) hk

theorem bin_high (hp : 0 < p) (hq : p < 1) (he : (n:ℝ)*p = s)
    (hs : s ≤ k) (hk : k < n) :
    ((s:ℝ)+1)*bin n p (k+1) ≤ s*bin n p k := by
  have h1 : (s:ℝ) ≤ k := by exact_mod_cast hs
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hq)
  calc
    _ ≤ bin n p (k+1) * ((k+1:ℝ)*(1-p)) := by
      rw [mul_comm (_+1) _,mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (bin_nn n hp hq _)
    _ = _ := bin_step p hk
    _ ≤ _ := by
      rw [mul_comm (s:ℝ) _,mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (bin_nn n hp hq _)

theorem mode (hp : 0 < p) (hq : p < 1) (he : (n:ℝ)*p = s)
    (hs : s ≤ n) : 1 ≤ (2*(s:ℝ)+1)*bin n p s := by
  have hb (k) (hk : s ≤ k) (hn : k ≤ n) :
      (∑ i ∈ range (k+1), bin n p i) + s * bin n p k ≤ (2*(s:ℝ)+1)*bin n p s := by
    induction k, hk using Nat.le_induction with
    | base =>
      have h1 : (∑ i ∈ range (s+1), bin n p i) ≤ ∑ _i ∈ range (s+1), bin n p s :=
        sum_le_sum fun i hi => bin_low hp hq he hs (Nat.le_of_lt_succ (mem_range.mp hi))
      rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one] at h1
      linarith only [h1]
    | succ k hk ih =>
      rw [sum_range_succ]
      linarith only [ih (by omega),bin_high hp hq he hk (by omega)]
  have htotal : (∑ i ∈ range (n+1), bin n p i) = 1 := by
    rw [show (∑ i ∈ range (n+1), bin n p i) = (p+(1-p))^n from
      (add_pow p (1-p) n).symm,show p+(1-p)=1 by ring,one_pow]
  have hu := hb n hs le_rfl
  rw [htotal] at hu
  exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (bin_nn n hp hq n))).trans hu

end SpherePC
