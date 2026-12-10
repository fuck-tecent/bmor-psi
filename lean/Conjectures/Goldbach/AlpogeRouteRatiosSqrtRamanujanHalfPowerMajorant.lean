import Conjectures.Goldbach.GrhGoldbachExceptionDensity
open Real Finset
set_option maxHeartbeats 600000 in
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtRamanujanHalfPowerMajorant : (by
  classical
  exact
    let sigma := fun q : ℕ => ∑ d ∈ q.divisors, (d : ℝ)
    ∀ ε : ℝ, 0 < ε → ε < 1/2 →
      Summable (fun k : ℕ =>
        if Squarefree (k+1) then
          ((k+1 : ℕ) : ℝ)^(1/2-ε)*Real.sqrt (sigma (k+1))/((k+1).totient : ℝ)^2
        else (0 : ℝ))) := by
  classical
  intro sigma ε hε hε'
  let majorant := fun n:ℕ=>if Squarefree n then (n:ℝ)^(1/2-ε)*sqrt (sigma n)/(n.totient:ℝ)^2 else 0
  change Summable (fun k:ℕ=>majorant (k+1))
  obtain ⟨C,hC,htot⟩ := GoldbachDensity.totient_ratio_bound (show 0<ε/8 by linarith)
  let D := fun n:ℕ=>(n:ℝ)^(-((1+ε/2)):ℝ)
  let K := ∑' n,D n
  have hD : Summable D := summable_nat_rpow.mpr (by linarith)
  have hD0 n : 0 ≤ D n := rpow_nonneg (Nat.cast_nonneg _) _
  have hK : 0 ≤ K := tsum_nonneg hD0
  have hs (n:ℕ) (hn:0 < n) : sigma n ≤ (n:ℝ)^((1+ε/2):ℝ)*K := by
    calc
      _ = ∑ d ∈ n.divisors, ((n/d:ℕ):ℝ) := (Nat.sum_div_divisors n (fun d=>(d:ℝ))).symm
      _ ≤ ∑ d ∈ n.divisors, (n:ℝ)^((1+ε/2):ℝ)*D d := by
        apply sum_le_sum
        intro d hd
        have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
        have hd' : d ∣ n := Nat.dvd_of_mem_divisors hd
        have hp : 1 ≤ n/d := Nat.div_pos (Nat.le_of_dvd hn hd') hd0
        have hr : (1:ℝ) ≤ ((n/d:ℕ):ℝ) := by exact_mod_cast hp
        calc
          _ ≤ ((n/d:ℕ):ℝ)^((1+ε/2):ℝ) := by
            simpa using rpow_le_rpow_of_exponent_le hr (by linarith : (1:ℝ) ≤ (1+ε/2))
          _ = _ := by
            rw [Nat.cast_div_charZero hd',div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
            dsimp only [D];rw [rpow_neg (Nat.cast_nonneg _),div_eq_mul_inv]
      _ ≤ _ := by
        rw [←mul_sum];exact mul_le_mul_of_nonneg_left (hD.sum_le_tsum _ (fun d _=>hD0 d)) (by positivity)
  have summ : Summable (fun n:ℕ => (n:ℝ)^((-1-ε/2):ℝ)) := summable_nat_rpow.mpr (by linarith)
  apply ((summable_nat_add_iff 1).mpr (summ.mul_left (C^2*sqrt K))).of_nonneg_of_le
  · intro k
    dsimp only [majorant];split_ifs <;> positivity
  intro k
  let n := k+1
  change majorant n ≤ (C^2*sqrt K)*(n:ℝ)^((-1-ε/2):ℝ)
  have hn : 0 < n := Nat.succ_pos _
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have ht : 0 < (n.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  by_cases hf:Squarefree n
  · simp only [majorant,if_pos hf]
    have hroot : sqrt (sigma n) ≤ (n:ℝ)^(((1+ε/2)/2):ℝ)*sqrt K := by
      refine (sqrt_le_sqrt (hs n hn)).trans_eq ?_
      rw [sqrt_mul (by positivity),sqrt_eq_rpow,←rpow_mul hnR.le];congr 2 <;> ring
    have hh := htot n hn
    have ht2 := pow_le_pow_left₀ (div_nonneg hnR.le ht.le) hh 2
    calc
      _ = (n:ℝ)^(1/2-ε:ℝ)*sqrt (sigma n)*((n:ℝ)/n.totient)^2/(n:ℝ)^2 := by field_simp
      _ ≤ (n:ℝ)^(1/2-ε:ℝ)*((n:ℝ)^(((1+ε/2)/2):ℝ)*sqrt K)*(C*(n:ℝ)^(ε/8:ℝ))^2/(n:ℝ)^2 := by gcongr
      _ = (C^2*sqrt K)*(n:ℝ)^((-1-ε/2):ℝ) := by
        rw [mul_pow,←rpow_mul_natCast hnR.le]
        have H : (n:ℝ)^(1/2-ε:ℝ)*(n:ℝ)^(((1+ε/2)/2):ℝ)*(n:ℝ)^((ε/8:ℝ)*(2:ℕ))/(n:ℝ)^2 = (n:ℝ)^((-1-ε/2):ℝ) := by
          rw [←rpow_add hnR,←rpow_add hnR,←rpow_two (n:ℝ),←rpow_sub hnR];congr 1 <;> ring
        linear_combination (C^2*sqrt K)*H
  · simp only [majorant,if_neg hf];positivity