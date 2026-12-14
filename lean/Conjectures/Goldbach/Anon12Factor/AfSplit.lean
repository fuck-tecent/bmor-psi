import Conjectures.Goldbach.Anon12Factor.AfDefs
import Conjectures.Goldbach.Ogp12SieveShift.SsSPrimeSum

namespace Conjectures.Goldbach.Anon12Factor_aux

open Finset Filter Topology Ogp12ErdosTotal_aux Ogp12SieveShift_aux
open scoped Classical
noncomputable section

def afGood (a : ℕ) (c : ℝ) (p : ℕ) :=
  ∃ q ∈ (p+a).primeFactors, (p:ℝ)^c < q

def afLogDiv (P : Finset ℕ) (n : ℕ) :=
  ∑ q ∈ P with q ∣ n, Real.log q

def afMass (a : ℕ) (I P : Finset ℕ) :=
  ∑ q ∈ P, Real.log q * (afFiber a I q).card

lemma afPow_nn {n : ℕ} (hn : 0 < n) : 0 ≤ afPow n := by
  apply sub_nonneg.mpr
  have hx : ∀ p ∈ n.primeFactors, 0 < (p:ℝ) :=
    fun _ hp => Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
  rw [← Real.log_prod (fun p hp => (hx p hp).ne')]
  refine Real.log_le_log (prod_pos hx) ?_
  rw [← Nat.cast_prod]
  exact Nat.cast_le.mpr (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))

lemma afSwap (a : ℕ) (I P : Finset ℕ) :
    (∑ p ∈ I, afLogDiv P (p+a)) = afMass a I P := by
  unfold afLogDiv afMass afFiber
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

lemma afMass_mono {I J : Finset ℕ} (h : I ⊆ J) (a : ℕ) (P : Finset ℕ) :
    afMass a I P ≤ afMass a J P := by
  exact sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ h))) (Real.log_natCast_nonneg _)

lemma afLog_le {a p X : ℕ} (ha : a ≤ X) (hx : 1 < X) (hp : p ≤ X) :
    Real.log (p+a:ℕ) ≤ 2 * Real.log X := by
  by_cases h : p+a = 0
  · rw [h,Nat.cast_zero,Real.log_zero]
    exact mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)
  have hle : ((p+a:ℕ):ℝ) ≤ (X:ℝ)^2 := by
    exact_mod_cast (show p+a ≤ X^2 by nlinarith)
  have hh := Real.log_le_log (by positivity) hle
  rw [Real.log_pow] at hh
  norm_num at hh
  simpa only [Nat.cast_add] using hh

lemma afLog_split {a X p : ℕ} {η b c : ℝ} (ha : a ≤ X) (hx : 1 < X)
    (hp : p ∈ afS X) (hc : 0 < c) (hcb : c < b) (heb : η ≤ b) :
    Real.log (p+a:ℕ) ≤ afPow (p+a) +
      afLogDiv (ssPr ((X:ℝ)^η)) (p+a) +
      afLogDiv (ssBlock X η b) (p+a) +
      (if afGood a c p then 2*Real.log X else 0) := by
  obtain ⟨hpX,hp',_⟩ := afS_mem.mp hp
  have hn : 0 < p+a := Nat.add_pos_left hp'.pos _
  split
  next =>
    exact le_add_of_nonneg_of_le
      (add_nonneg (add_nonneg (afPow_nn hn)
        (sum_nonneg fun _ _ => Real.log_natCast_nonneg _))
        (sum_nonneg fun _ _ => Real.log_natCast_nonneg _)) (afLog_le ha hx hpX)
  next h =>
    have hs := ss_pr_mono (Nat.one_lt_cast.mpr hx) heb
    have hEq : (ssPr ((X:ℝ)^b)).filter (fun q => q ∣ p+a) = (p+a).primeFactors := by
      ext q
      rw [mem_filter,mem_ssPr,Nat.mem_primeFactors]
      constructor
      · exact fun hh => ⟨hh.1.1,hh.2,hn.ne'⟩
      · intro hq
        have hl : (q:ℝ) ≤ (p:ℝ)^c := le_of_not_gt fun hu =>
          h ⟨q,Nat.mem_primeFactors.mpr hq,hu⟩
        exact ⟨⟨hq.1, (hl.trans (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hpX)
          hc.le)).trans_lt (Real.rpow_lt_rpow_of_exponent_lt (Nat.one_lt_cast.mpr hx) hcb)⟩,hq.2.1⟩
    have hsum : afLogDiv (ssBlock X η b) (p+a) + afLogDiv (ssPr ((X:ℝ)^η)) (p+a) =
        ∑ q ∈ (p+a).primeFactors, Real.log q := by
      rw [← hEq]
      simp only [afLogDiv,ssBlock,sum_filter]
      exact sum_sdiff hs
    unfold afPow
    linarith only [hsum]

end
end Conjectures.Goldbach.Anon12Factor_aux
