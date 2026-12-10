import Conjectures.Goldbach.AlpogeRouteRieszEndpointWindowUpper
import Conjectures.Goldbach.AlpogeRouteRieszWeightedPrimePowerTail
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMainErrorToCentralPrimes.Wallis

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtMainErrorToCentralPrimes : (by
  classical
  exact
    let C₀ : ℝ := ∏' p : ℕ,
      if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let SS := fun N : ℕ => 2*C₀*∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      ((p : ℝ)-1)/((p : ℝ)-2)
    let mass := fun N : ℕ =>
      (∑ m ∈ Finset.range (N+1),
        (Real.sqrt (m : ℝ)*ArithmeticFunction.vonMangoldt m)*
        (Real.sqrt ((N-m : ℕ) : ℝ)*ArithmeticFunction.vonMangoldt (N-m)))/(N : ℝ)^2
    ∀ N : ℕ, 4000000000000000000 ≤ N → Even N →
      SS N*(Real.pi/8)-mass N ≤ 3/8 →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N ∧
        (N : ℝ)^(3/5 : ℝ) < (p : ℝ) ∧ (N : ℝ)^(3/5 : ℝ) < (q : ℝ)) := by
  classical
  dsimp only
  intro N hN heven hmass
  have hN' : 2 ≤ N := by omega
  have hx : (4000000000000000000:ℝ) ≤ N := by exact_mod_cast hN
  have hx0 : (0:ℝ)<N := by linarith
  have hx1 : (1:ℝ)≤N := by linarith
  let W (m : ℕ) := ((m:ℝ)*((N-m:ℕ):ℝ))^(1/2:ℝ)/(N:ℝ)^2
  let Λ := ArithmeticFunction.vonMangoldt
  let θ (m : ℕ) : ℝ := if m.Prime then Real.log m else 0
  let A := ∑ m ∈ Finset.range (N+1), W m * Λ m * Λ (N-m)
  let P := ∑ m ∈ Finset.range (N+1), W m * θ m * θ (N-m)
  let edge (m : ℕ) := (m:ℝ) ≤ (N:ℝ)^(3/5:ℝ) ∨ ((N-m:ℕ):ℝ) ≤ (N:ℝ)^(3/5:ℝ)
  let T := ∑ m ∈ (Finset.range (N+1)).filter edge, W m*Λ m*Λ (N-m)
  have ha : (∑ m ∈ Finset.range (N+1), (Real.sqrt (m:ℝ)*Λ m)*(Real.sqrt ((N-m:ℕ):ℝ)*Λ (N-m)))/(N:ℝ)^2 = A := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro m _
    dsimp only [W]
    rw [← Real.sqrt_eq_rpow,Real.sqrt_mul (Nat.cast_nonneg _)]
    ring
  have hn := (SingularWallisFloor.normalized.2 N hN' heven)
  rw [ha] at hmass
  have hm : 1/8 ≤ A := by linarith
  have hpow := (Conjectures.Goldbach.AlpogeRouteRieszWeightedPrimePowerTail N hN 0 (by norm_num) (by norm_num)).2
  have hend := (Conjectures.Goldbach.AlpogeRouteRieszEndpointWindowUpper N hN' 0 (by norm_num) (by norm_num)).2
  simp only [mul_zero,sub_zero] at hpow hend
  change A-P ≤ (5/3)*(N:ℝ)^(-(1:ℝ)/2)*Real.log N at hpow
  change T ≤ 11*(N:ℝ)^(-(3:ℝ)/5)*Real.log N at hend
  have hlog := Real.log_le_rpow_div hx0.le (by norm_num : (0:ℝ)<1/4)
  have hroot : 1000 ≤ (N:ℝ)^(1/4:ℝ) := by
    rw [one_div, Real.le_rpow_inv_iff_of_pos (by norm_num) hx0.le (by norm_num)]
    norm_num; linarith
  have hdec : (N:ℝ)^(-(1:ℝ)/4) ≤ 1/1000 := by
    rw [show -(1:ℝ)/4=-(1/4:ℝ) by ring, Real.rpow_neg hx0.le,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hroot
  have hhalf : (N:ℝ)^(-(1:ℝ)/2)*Real.log N ≤ 4/1000 := by
    calc _ ≤ (N:ℝ)^(-(1:ℝ)/2)*((N:ℝ)^(1/4:ℝ)/(1/4:ℝ)) :=
           mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hx0.le _)
         _ = 4*(N:ℝ)^(-(1:ℝ)/4) := by rw [← mul_div_assoc,← Real.rpow_add hx0]; norm_num; ring
         _ ≤ _ := by linarith
  have hedge : (N:ℝ)^(-(3:ℝ)/5)*Real.log N ≤ 4/1000 :=
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)) (Real.log_nonneg hx1)).trans hhalf
  by_contra hnone
  have hPT : P ≤ T := by
    dsimp only [P,T]
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro m hm
    have hmN : m ≤ N := by simpa using Finset.mem_range.mp hm
    have hW : 0 ≤ W m := by dsimp [W]; positivity
    change W m*θ m*θ (N-m) ≤ if edge m then W m*Λ m*Λ (N-m) else 0
    by_cases hp : m.Prime <;> by_cases hq : (N-m).Prime
    · have he : edge m := by
        by_contra hh
        have h' : (N:ℝ)^(3/5:ℝ) < (m:ℝ) ∧ (N:ℝ)^(3/5:ℝ) < ((N-m:ℕ):ℝ) := by simpa [edge,not_or] using hh
        exact hnone ⟨m,N-m,hp,hq,by omega,h'.1,h'.2⟩
      simp [he,θ,hp,hq,Λ,ArithmeticFunction.vonMangoldt_apply_prime hp,ArithmeticFunction.vonMangoldt_apply_prime hq]
    all_goals
      simp only [θ,hp,hq,if_true,if_false,zero_mul,mul_zero]
      split_ifs <;> first | exact le_rfl | exact mul_nonneg (mul_nonneg hW ArithmeticFunction.vonMangoldt_nonneg) ArithmeticFunction.vonMangoldt_nonneg
  linarith
