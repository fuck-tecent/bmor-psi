import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Base023
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Sieve034
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.SieveGh012

-- Fixed-residue adaptation of ZeroCompare.
noncomputable section
open Finset SwitchSqrt TwinSwitch.ETwo TwinSwitch.Disp
open Goldbach.Dyadic2k.HighModulus
open scoped Classical ComplexConjugate

namespace Pascal.Zero

def goodZero (M N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (q : ℕ) : ℂ :=
  weightedPairs N T β F q (fun q t u _ _ => jointZero M q t u)

theorem full_sub_mean {q : ℕ} (hq : 0 < q) (M N : ℕ) (T : Finset ℕ)
    (β : ℕ → ℂ) (F : ℕ → ℝ) :
    fullZero M N T β F q - mean M N T β F q =
      ((M:ℂ)/q*bumpHat 0)*r4ZeroPair q 1 (Ioc N (2*N)) (link T β F) := by
  rw [DistributionSieve.BD.zeroPair_sub hq (by decide : 0 < (1:ℕ))]
  simp only [mul_one,Nat.mod_one,true_and,range_one,sum_singleton,filter_true,
    Complex.star_def]
  simp only [fullZero,mean,expected,mul_sub,mul_assoc]

theorem full_sub_mean_le {q : ℕ} (hq : 0 < q) (M N : ℕ) (T : Finset ℕ)
    (β : ℕ → ℂ) (F : ℕ → ℝ) :
    (fullZero M N T β F q - mean M N T β F q).re ≤
      (2*(M:ℝ)/q) * hbClassVar q (Ioc N (2*N)) (link T β F) := by
  obtain ⟨b,hb₁,hb₂,hb⟩ := bumpHat_zero_real
  have hb₀ : 0 ≤ b := by linarith
  have hV := DistributionSieve.BD.hbClassVar_nonneg q (Ioc N (2*N)) (link T β F)
  have hpair := r4_zero_pair_le hq (by decide : 0 < (1:ℕ)) (Nat.coprime_one_right q)
    (Ioc N (2*N)) (link T β F)
  rw [mul_one] at hpair
  rw [full_sub_mean hq,hb]
  simp only [← Complex.ofReal_natCast,← Complex.ofReal_div,← Complex.ofReal_mul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  refine (mul_le_mul_of_nonneg_left hpair (by positivity)).trans ?_
  apply mul_le_mul_of_nonneg_right _ hV
  calc
    _ ≤ (M:ℝ)/q*2 := mul_le_mul_of_nonneg_left hb₂ (by positivity)
    _ = _ := by ring

open DistributionSieve.High.Zero in
theorem full_expand (M N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (q : ℕ) :
    fullZero M N T β F q = ∑ i ∈ Ioc N (2*N), ∑ j ∈ Ioc N (2*N),
      ∑ t ∈ T, ∑ u ∈ T, atom false M q 1 β F i j t u := by
  unfold fullZero Pascal.link
  simp only [sum_filter,map_sum,sum_mul,mul_sum,if_sum]
  have hswap (i j : ℕ) : (∑ t ∈ T,∑ u ∈ T,atom false M q 1 β F i j t u) =
      ∑ t ∈ T,∑ u ∈ T,atom false M q 1 β F i j u t := sum_comm
  simp_rw [hswap]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun t _ =>
    sum_congr rfl fun u _ => ?_
  have hc : (M:ℂ)/q * bumpHat 0 *
      (β u/(u:ℂ)*(F i:ℂ)*conj (β t/(t:ℂ)*(F j:ℂ))) =
      DistributionSieve.High.Zero.coeff M q β F i j u t := by simp [DistributionSieve.High.Zero.coeff,jointZero]; ring
  simp only [atom,related,mul_one,Nat.ModEq,Bool.false_eq_true,false_implies,and_true,
    ite_and,mul_ite,mul_zero,apply_ite (starRingEnd ℂ),map_zero,ite_mul,zero_mul,hc]
  split_ifs <;> rfl

open DistributionSieve.High.Zero in
theorem good_expand {N : ℕ} (hN : 0 < N) (M : ℕ) (T : Finset ℕ)
    (β : ℕ → ℂ) (F : ℕ → ℝ) (q : ℕ) (hOdd : ∀ t ∈ T, β t ≠ 0 → Odd t) :
    goodZero M N T β F q = ∑ i ∈ Ioc N (2*N), ∑ j ∈ Ioc N (2*N),
      ∑ t ∈ T, ∑ u ∈ T, atom true M q 1 β F i j t u := by
  unfold goodZero weightedPairs
  refine sum_congr rfl fun i hi => sum_congr rfl fun j _ => ?_
  have hi' : 1 < i := lt_of_le_of_lt hN (mem_Ioc.mp hi).1
  have hcond : pairCond q i j ↔ related (q*1) false i j ∧ i.Coprime j := by
    simpa [Nat.mod_one] using good_iff (i:=i) (j:=j) (Nat.coprime_one_right q) hi'
  simp only [hcond,mul_sum,if_sum]
  refine sum_congr rfl fun t ht => sum_congr rfl fun u hu => ?_
  by_cases hbt : β t = 0
  · simp [atom,DistributionSieve.High.Zero.coeff,hbt]
  by_cases hbu : β u = 0
  · simp [atom,DistributionSieve.High.Zero.coeff,hbu]
  simp only [atom,DistributionSieve.High.Zero.coeff,modCond,forall_const,mul_ite,mul_zero,
    hOdd t ht hbt,hOdd u hu hbu,true_and]
  split_ifs <;> first | rfl | tauto

open DistributionSieve.High.Zero in
theorem trim_le {N : ℕ} (hN : 0 < N) (M : ℕ) (T : Finset ℕ)
    (β : ℕ → ℂ) (F : ℕ → ℝ) (q : ℕ) (hOdd : ∀ t ∈ T, β t ≠ 0 → Odd t) :
    ‖fullZero M N T β F q - goodZero M N T β F q‖ ≤
    2*M/q * (rowMass (Ioc N (2*N)) (left F) q true * rowMass T (right β) 1 false +
      rowMass (Ioc N (2*N)) (left F) q false * rowMass T (right β) 1 true) := by
  rw [full_expand,good_expand hN M T β F q hOdd]
  simp only [← sum_sub_distrib,rowMass,sum_mul]
  simp only [mul_sum,← sum_add_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun t _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun u _ => ?_)
  simpa only [mul_one,pair] using atom_bound M q 1 β F i j t u

end Pascal.Zero
end
