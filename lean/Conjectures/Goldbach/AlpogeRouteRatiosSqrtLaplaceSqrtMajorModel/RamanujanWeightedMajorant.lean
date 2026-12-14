import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtMajorModel.PrincipalEndpoint.Totient

/-! Local copy of Conjectures.Goldbach.AlpogeRouteRatiosSqrtRamanujanWeightedMajorant from Goldbach-Proofs/goldbach-proofs at commit 7ba6228076419572c41843f9324be0c75834ab02. Original proof and attributions retained. Only packaging and module names differ. -/

namespace LaplaceMajorModelPackage

open Real Finset
set_option maxHeartbeats 600000 in
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtRamanujanWeightedMajorant : (by
  classical
  exact
    let sigma := fun q : ℕ => ∑ d ∈ q.divisors, (d : ℝ)
    let majorant := fun q : ℕ =>
      if Squarefree q then
        (q : ℝ)^(1/4 : ℝ)*Real.sqrt (sigma q)/(q.totient : ℝ)^2
      else (0 : ℝ)
    Summable (fun k : ℕ => majorant (k+1))) := by
  classical
  intro sigma majorant
  let D := fun n:ℕ=>(n:ℝ)^(-(5/4):ℝ)
  let K := ∑' n,D n
  have hD : Summable D := summable_nat_rpow.mpr (by norm_num)
  have hD0 n : 0 ≤ D n := rpow_nonneg (Nat.cast_nonneg _) _
  have hK : 0 ≤ K := tsum_nonneg hD0
  have hs (n:ℕ) (hn:0 < n) : sigma n ≤ (n:ℝ)^(5/4:ℝ)*K := by
    calc
      _ = ∑ d ∈ n.divisors, ((n/d:ℕ):ℝ) := (Nat.sum_div_divisors n (fun d=>(d:ℝ))).symm
      _ ≤ ∑ d ∈ n.divisors, (n:ℝ)^(5/4:ℝ)*D d := by
        apply sum_le_sum
        intro d hd
        have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
        have hd' : d ∣ n := Nat.dvd_of_mem_divisors hd
        have hp : 1 ≤ n/d := Nat.div_pos (Nat.le_of_dvd hn hd') hd0
        have hr : (1:ℝ) ≤ ((n/d:ℕ):ℝ) := by exact_mod_cast hp
        calc
          _ ≤ ((n/d:ℕ):ℝ)^(5/4:ℝ) := by
            simpa using rpow_le_rpow_of_exponent_le hr (by norm_num : (1:ℝ) ≤ 5/4)
          _ = _ := by
            rw [Nat.cast_div_charZero hd',div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
            dsimp only [D];rw [rpow_neg (Nat.cast_nonneg _),div_eq_mul_inv]
      _ ≤ _ := by
        rw [←mul_sum];exact mul_le_mul_of_nonneg_left (hD.sum_le_tsum _ (fun d _=>hD0 d)) (by positivity)
  have summ : Summable (fun n:ℕ => (n:ℝ)^(-(89/80):ℝ)) := summable_nat_rpow.mpr (by norm_num)
  apply ((summable_nat_add_iff 1).mpr (summ.mul_left (64*sqrt K))).of_nonneg_of_le
  · intro k
    dsimp only [majorant];split_ifs <;> positivity
  intro k
  let n := k+1
  change majorant n ≤ (64*sqrt K)*(n:ℝ)^(-(89/80):ℝ)
  have hn : 0 < n := Nat.succ_pos _
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have ht : 0 < (n.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  by_cases hf:Squarefree n
  · simp only [majorant,if_pos hf]
    have hroot : sqrt (sigma n) ≤ (n:ℝ)^(5/8:ℝ)*sqrt K := by
      refine (sqrt_le_sqrt (hs n hn)).trans_eq ?_
      rw [sqrt_mul (by positivity),sqrt_eq_rpow,←rpow_mul hnR.le];norm_num
    have hh := SqrtPrincipalEndpoint.totient_bound hn
    have ht2 := pow_le_pow_left₀ (div_nonneg hnR.le ht.le) hh 2
    calc
      _ = (n:ℝ)^(1/4:ℝ)*sqrt (sigma n)*((n:ℝ)/n.totient)^2/(n:ℝ)^2 := by field_simp
      _ ≤ (n:ℝ)^(1/4:ℝ)*((n:ℝ)^(5/8:ℝ)*sqrt K)*(8*(n:ℝ)^(1/160:ℝ))^2/(n:ℝ)^2 := by gcongr
      _ = (64*sqrt K)*(n:ℝ)^(-(89/80):ℝ) := by
        rw [mul_pow,←rpow_mul_natCast hnR.le]
        have H : (n:ℝ)^(1/4:ℝ)*(n:ℝ)^(5/8:ℝ)*(n:ℝ)^((1/160:ℝ)*(2:ℕ))/(n:ℝ)^2 = (n:ℝ)^(-(89/80):ℝ) := by
          rw [←rpow_add hnR,←rpow_add hnR,←rpow_two (n:ℝ),←rpow_sub hnR];norm_num
        linear_combination (64*sqrt K)*H
  · simp only [majorant,if_neg hf];positivity

end LaplaceMajorModelPackage
