import Conjectures.Goldbach.AlpogeRouteRieszEndpointWindowUpper
import Conjectures.Goldbach.AlpogeRouteRieszWeightedPrimePowerTail

/- 素数幂与端点窗口的分离沿用 1de772c3 的 AlpogeRouteRatiosSqrtMainErrorToCentralPrimes。
这里另外控制锚权，并在冻结的阈值处给出更小的对数余项。 -/

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtStretchedAnchorMassToPrimes : (by
  classical
  exact
    let Λ := ArithmeticFunction.vonMangoldt
    let anchor := fun (η : ℝ) (n : ℕ) => if n = 0 then (0 : ℝ) else 1-(n : ℝ)^(η-5/2)
    ∀ (N : ℕ), 4000000000000000000 ≤ N → Even N →
      ∀ η : ℝ, 0 < η → η ≤ 1/16 →
        let mass := ∑ n ∈ Finset.range (N+1),
          if N.Coprime n then
            Real.sqrt ((n : ℝ)*((N-n : ℕ) : ℝ))/(N : ℝ)^2*
              Λ n*Λ (N-n)*anchor η n*anchor η (N-n)
          else 0
        1/4096 < mass →
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N ∧
          (N : ℝ)^(3/5 : ℝ) < (p : ℝ) ∧ (N : ℝ)^(3/5 : ℝ) < (q : ℝ)) := by
  classical
  intro Λ anchor N hN _ η he he' mass hmass
  have hN' : 2 ≤ N := by omega
  have hx : (4000000000000000000:ℝ) ≤ N := by exact_mod_cast hN
  have hx0 : (0:ℝ)<N := by linarith
  have hx1 : (1:ℝ)≤N := by linarith
  let W (m : ℕ) := ((m:ℝ)*((N-m:ℕ):ℝ))^(1/2:ℝ)/(N:ℝ)^2
  let θ (m : ℕ) : ℝ := if m.Prime then Real.log m else 0
  let A := ∑ m ∈ Finset.range (N+1), W m * Λ m * Λ (N-m)
  let P := ∑ m ∈ Finset.range (N+1), W m * θ m * θ (N-m)
  let edge (m : ℕ) := (m:ℝ) ≤ (N:ℝ)^(3/5:ℝ) ∨ ((N-m:ℕ):ℝ) ≤ (N:ℝ)^(3/5:ℝ)
  let T := ∑ m ∈ (Finset.range (N+1)).filter edge, W m*Λ m*Λ (N-m)
  have anchor_bounds (n : ℕ) : 0≤anchor η n ∧ anchor η n≤1 := by
    by_cases h : n=0
    · simp [anchor,h]
    · have hn : (1:ℝ)≤n := by exact_mod_cast (by omega : 1≤n)
      have hp := Real.rpow_le_one_of_one_le_of_nonpos hn (show η-5/2 ≤ 0 by linarith)
      have hz : 0≤(n:ℝ)^(η-5/2) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      simp only [anchor,ite_eq_right h]
      constructor <;> linarith
  have hm : 1/4096 < A := by
    apply hmass.trans_le
    apply Finset.sum_le_sum
    intro n _
    let x := W n*Λ n*Λ (N-n)
    have hxpos : 0≤x := by
      dsimp only [x,W,Λ]
      exact mul_nonneg (mul_nonneg (by positivity) ArithmeticFunction.vonMangoldt_nonneg) ArithmeticFunction.vonMangoldt_nonneg
    change (if N.Coprime n then _ else 0) ≤ x
    by_cases hc : N.Coprime n
    · rw [ite_eq_left hc]
      change (Real.sqrt ((n:ℝ)*((N-n:ℕ):ℝ))/(N:ℝ)^2*Λ n*Λ (N-n))*anchor η n*anchor η (N-n) ≤ x
      rw [Real.sqrt_eq_rpow]
      exact (mul_le_of_le_one_right (mul_nonneg hxpos (anchor_bounds n).1) (anchor_bounds (N-n)).2).trans
        (mul_le_of_le_one_right hxpos (anchor_bounds n).2)
    · simpa only [ite_eq_right hc] using hxpos
  have hpow := (Conjectures.Goldbach.AlpogeRouteRieszWeightedPrimePowerTail N hN 0 (by norm_num) (by norm_num)).2
  have hend := (Conjectures.Goldbach.AlpogeRouteRieszEndpointWindowUpper N hN' 0 (by norm_num) (by norm_num)).2
  simp only [mul_zero,sub_zero] at hpow hend
  change A-P ≤ (5/3)*(N:ℝ)^(-(1:ℝ)/2)*Real.log N at hpow
  change T ≤ 11*(N:ℝ)^(-(3:ℝ)/5)*Real.log N at hend
  have hlog := Real.log_le_rpow_div hx0.le (by norm_num : (0:ℝ)<1/8)
  have hroot : (100:ℝ) ≤ (N:ℝ)^(1/8:ℝ) := by
    rw [one_div,Real.le_rpow_inv_iff_of_pos (by norm_num) hx0.le (by norm_num)]
    norm_num
    linarith
  have hneg : (N:ℝ)^(-(3:ℝ)/8) ≤ 1/1000000 := by
    rw [show -(3:ℝ)/8 = -((1/8:ℝ)*(3:ℕ)) by norm_num,
      Real.rpow_neg hx0.le,Real.rpow_mul_natCast hx0.le,inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    calc (1000000:ℝ) = 100^3 := by norm_num
         _ ≤ _ := pow_le_pow_left₀ (by norm_num) hroot _
  have hhalf : (N:ℝ)^(-(1:ℝ)/2)*Real.log N ≤ 8/1000000 := by
    calc _ ≤ (N:ℝ)^(-(1:ℝ)/2)*((N:ℝ)^(1/8:ℝ)/(1/8:ℝ)) :=
           mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hx0.le _)
         _ = 8*(N:ℝ)^(-(3:ℝ)/8) := by rw [← mul_div_assoc,← Real.rpow_add hx0];norm_num;ring
         _ ≤ _ := by linarith
  have hedge : (N:ℝ)^(-(3:ℝ)/5)*Real.log N ≤ 8/1000000 :=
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
      simp only [θ,hp,hq,ite_true,ite_false,zero_mul,mul_zero]
      split_ifs <;> first | exact le_rfl | exact mul_nonneg (mul_nonneg hW ArithmeticFunction.vonMangoldt_nonneg) ArithmeticFunction.vonMangoldt_nonneg
  linarith only [hm,hpow,hend,hPT,hhalf,hedge]
