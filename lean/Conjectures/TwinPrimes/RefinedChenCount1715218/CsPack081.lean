import Conjectures.TwinPrimes.RefinedChenCount1715218.HighPack058
import Conjectures.TwinPrimes.RefinedChenCount1715218.VariancePack080
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedChars
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower

open TwinSwitch.Disp

noncomputable section
open Finset Real SwitchSqrt TwinSwitch.RChenETwo TwinSwitch.RChenDisp
open scoped Classical ComplexConjugate

namespace Chen1715.High

private theorem bump_dyadic {d k : ℕ} (hd : 0 < d) (h₁ : d ≤ k) (h₂ : k ≤ 2*d) :
    bumpFun ((k:ℝ)/d) = 1 := by
  have h : (0:ℝ) < d := by exact_mod_cast hd
  apply bumpFun_eq_one
  · apply (le_div_iff₀ h).mpr
    rw [one_mul]
    exact_mod_cast h₁
  · exact (div_le_iff₀ h).mpr (by exact_mod_cast h₂)

set_option maxHeartbeats 1000000 in
 
theorem rowColumn_sq {M N Q e : ℕ} (hM : 0 < M) (hQ : 0 < Q) (he : 0 < e)
    (T : Finset ℕ) (α β : ℕ → ℂ) (B F : ℕ → ℝ) :
    ‖rowColumn M N (sharpMods Q) T α β B F e‖^2 ≤
      ((e:ℝ) * (∑ q ∈ sharpMods Q, ‖α q‖^2) * (∑ m ∈ longRow M, |B m|^2)) *
        smoothVariance M N Q T β F e := by
  let Qs := (sharpMods Q).filter (fun q => q.Coprime e)
  let W := longRow M ×ˢ range e
  let S := Qs ×ˢ W
  let a (p : ℕ × ℕ × ℕ) := α p.1 * (B p.2.1:ℂ)
  let D (q m v : ℕ) := count N T β F e q v m - center N T β F e q v m
  let d (p : ℕ × ℕ × ℕ) := D p.1 p.2.1 p.2.2
  have hqSharp (q : ℕ) (hq : q ∈ Qs) : Q ≤ q ∧ q ≤ 2*Q ∧ Odd q := by
    obtain ⟨hq', -⟩ := mem_filter.mp hq
    obtain ⟨hqi,hqo⟩ := mem_filter.mp hq'
    exact ⟨(mem_Icc.mp hqi).1,(mem_Icc.mp hqi).2,hqo⟩
  have hmSharp (m : ℕ) (hm : m ∈ longRow M) : M ≤ m ∧ m ≤ 2*M := by
    obtain ⟨hml,hmu⟩ := mem_Ioc.mp (mem_filter.mp hm).1
    exact ⟨hml.le,hmu⟩
  have hqSub : Qs ⊆ outer Q e := by
    intro q hq
    obtain ⟨hql,hqu,hqo⟩ := hqSharp q hq
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega,hqo⟩,
      (mem_filter.mp hq).2⟩
  have hmSub : longRow M ⊆ Icc 1 (3*M) := by
    intro m hm
    obtain ⟨hml,hmu⟩ := hmSharp m hm
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hrow : rowColumn M N (sharpMods Q) T α β B F e = ∑ p ∈ S, a p*d p := by
    rw [rowColumn_eq _ _ _ _ _ _ he]
    simp only [S, W, a, d, D, sum_product, Qs, Finset.sum_filter]
    refine sum_congr rfl fun q _ => ?_
    by_cases h : q.Coprime e <;> simp [h]
  rw [hrow]
  refine (norm_sum_mul_sq_le S a d).trans ?_
  have ha : (∑ p ∈ S, ‖a p‖^2) ≤
      (e:ℝ) * (∑ q ∈ sharpMods Q, ‖α q‖^2) * (∑ m ∈ longRow M, |B m|^2) := by
    simp only [S,W,a,sum_product,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sum_const,
      nsmul_eq_mul,Finset.card_range]
    calc
      _ = (e:ℝ)*(∑ q ∈ Qs, ‖α q‖^2)*(∑ m ∈ longRow M, |B m|^2) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [sum_comm (s := Qs) (t := longRow M)]
        apply sum_congr rfl
        intro m _
        apply sum_congr rfl
        intro q _
        ring
      _ ≤ _ := by gcongr; exact filter_subset _ _
  have hd : (∑ p ∈ S, ‖d p‖^2) ≤ smoothVariance M N Q T β F e := by
    simp only [S,W,d,sum_product]
    calc
      _ = ∑ q ∈ Qs, ∑ v ∈ range e, ∑ m ∈ longRow M, ‖D q m v‖^2 :=
        sum_congr rfl fun _ _ => sum_comm
      _ = ∑ q ∈ Qs, bumpFun ((q:ℝ)/Q) * ∑ v ∈ range e, ∑ m ∈ longRow M,
          bumpFun ((m:ℝ)/M)*‖D q m v‖^2 := by
        refine sum_congr rfl fun q hq => ?_
        rw [bump_dyadic hQ (hqSharp q hq).1 (hqSharp q hq).2.1,one_mul]
        refine sum_congr rfl fun v _ => sum_congr rfl fun m hm => ?_
        rw [bump_dyadic hM (hmSharp m hm).1 (hmSharp m hm).2,one_mul]
      _ ≤ _ := by
        unfold smoothVariance
        refine (sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
          (sum_le_sum fun v _ => sum_le_sum_of_subset_of_nonneg hmSub (fun m _ _ =>
            mul_nonneg (bumpFun_nonneg _) (sq_nonneg _))) (bumpFun_nonneg _)).trans ?_
        exact sum_le_sum_of_subset_of_nonneg hqSub (fun _ _ _ => mul_nonneg (bumpFun_nonneg _)
          (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (bumpFun_nonneg _) (sq_nonneg _)))
  exact mul_le_mul ha hd (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

end Chen1715.High
end
