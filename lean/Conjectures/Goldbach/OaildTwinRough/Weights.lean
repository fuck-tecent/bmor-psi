import Conjectures.Goldbach.OaildTwinRough.Combine

namespace Conjectures.Goldbach.OaildTwinRough_aux

open Finset Filter Topology
open scoped Classical
noncomputable section

open MathlibNt.SieveTheory.LinearSieve

def W (N : ℕ) : ℝ :=
  ∑ q ∈ moduli N, wt N q * (ap (2*N) q - ap N q)

lemma lower_one (N q : ℕ) :
    (N:ℝ) * (wt N q * (q.totient:ℝ)⁻¹) -
      |ap (2*N) q - ((2*N:ℕ):ℝ)/q.totient| - |ap N q - (N:ℝ)/q.totient| ≤
      wt N q * (ap (2*N) q - ap N q) := by
  have hb (X : ℕ) : |wt N q * (ap X q - (X:ℝ)/q.totient)| ≤
      |ap X q - (X:ℝ)/q.totient| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (wt_abs _ _)
  have h₂ := (abs_le.mp (hb (2*N))).1
  have h₁ := (abs_le.mp (hb N)).2
  push_cast at h₂ ⊢
  simp only [div_eq_mul_inv] at h₂ h₁ ⊢
  linarith only [h₂,h₁]

lemma lower_W (N : ℕ) :
    (N:ℝ) * (∑ q ∈ moduli N, wt N q * (q.totient:ℝ)⁻¹) -
      cost N (2*N) - cost N N ≤ W N := by
  unfold cost W
  rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_le_sum (fun q _ => lower_one N q)

def sft (N n : ℕ) : ℝ :=
  ∑ q ∈ (moduli N).filter (fun q => q ∣ n+2), wt N q

lemma sft_le {N : ℕ} (hD : cut N < level N) (n : ℕ) :
    sft N n ≤ if (P N).Coprime (n+2) then 1 else 0 := by
  let g := (P N).gcd (n+2)
  have hg : g ∣ P N := Nat.gcd_dvd_left _ _
  have hg0 : g ≠ 0 := ne_zero_of_dvd_ne_zero (P_squarefree N).ne_zero hg
  have hcert := lowerRosserWeight_certificate (P_squarefree N) (P_squarefree N).ne_zero
    (D:=level N) (fun p hp => (P_bound hp).trans_lt hD)
  have he : sft N n = ∑ q ∈ g.divisors, wt N q := by
    apply sum_subset
    · intro q hq
      obtain ⟨hm,hd⟩ := mem_filter.mp hq
      exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd
        (Nat.mem_divisors.mp (mem_filter.mp hm).1).1 hd, hg0⟩
    · intro q hq hn
      apply wt_support
      intro hm
      exact hn (mem_filter.mpr ⟨hm,dvd_trans (Nat.mem_divisors.mp hq).1 (Nat.gcd_dvd_right _ _)⟩)
  simp only [he, Nat.coprime_iff_gcd_eq_one]
  exact lowerRosserWeight_divisor_sum hcert hg

lemma ap_sub (N q : ℕ) :
    ap (2*N) q - ap N q = ∑ n ∈ Ioc N (2*N),
      if q ∣ n+2 then (ArithmeticFunction.vonMangoldt n : ℝ) else 0 := by
  unfold ap
  rw [sum_filter, sum_filter, ← Ioc_union_Ioc_eq_Ioc (Nat.zero_le N) (show N ≤ 2*N by omega),
    sum_union (Ioc_disjoint_Ioc_of_le le_rfl), add_sub_cancel_left]

lemma W_eq (N : ℕ) :
    W N = ∑ n ∈ Ioc N (2*N), ArithmeticFunction.vonMangoldt n * sft N n := by
  unfold W sft
  simp only [ap_sub, sum_filter, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro q _
  split_ifs <;> ring

lemma prime_hit {N : ℕ} (hD : cut N < level N)
    (hw : Chebyshev.psi (2*N:ℕ) - Chebyshev.theta (2*N:ℕ) < W N) :
    ∃ n ∈ Ioc N (2*N), n.Prime ∧ (P N).Coprime (n+2) := by
  by_contra! h
  apply (not_le.mpr hw)
  rw [W_eq, Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  refine le_trans (b := ∑ n ∈ (Ioc N (2*N)).filter (fun n => ¬n.Prime),
    ArithmeticFunction.vonMangoldt n) ?_ ?_
  · rw [sum_filter]
    apply sum_le_sum
    intro n hn
    have hs := sft_le hD n
    have hnneg : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    by_cases hp : n.Prime
    · rw [ite_eq_right (not_not.mpr hp)]
      rw [ite_eq_right (h n hn hp)] at hs
      exact mul_nonpos_of_nonneg_of_nonpos hnneg hs
    · rw [ite_eq_left hp]
      exact mul_le_of_le_one_right hnneg (hs.trans (by split <;> norm_num))
  · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    intro n hn
    obtain ⟨hi,hp⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hi).1,
      (mem_Ioc.mp hi).2⟩,hp⟩

end
end Conjectures.Goldbach.OaildTwinRough_aux
