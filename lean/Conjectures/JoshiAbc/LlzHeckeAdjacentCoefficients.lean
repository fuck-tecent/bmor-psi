import Mathlib

set_option maxHeartbeats 1000000 in
theorem Conjectures.JoshiAbc.LlzHeckeAdjacentCoefficients : (∀ (α β : ℂ), α * β = 1 →
  let v : PowerSeries ℂ := PowerSeries.X
  let C : ℂ →+* PowerSeries ℂ := PowerSeries.C
  let lam : ℕ → ℂ := fun r => ∑ i ∈ Finset.range (r + 1), α^(r-i)*β^i
  let D := (1-v)*(1-C (α^2)*v)*(1-C (β^2)*v)
  let prev : ℕ → ℂ := fun r => if r=0 then 0 else lam (r-1)
  D * (PowerSeries.mk (fun r => lam r * prev r)) = C (α+β)*v) := by
  intro α β hαβ
  intro v C lam D prev
  change D * (PowerSeries.mk (fun r => lam r * prev r))
    = PowerSeries.C (α+β) * PowerSeries.X
  have hAB : PowerSeries.C (α^2) * PowerSeries.C (β^2) = 1 := by
    rw [← map_mul, show α^2 * β^2 = 1 from by
      rw [← mul_pow, hαβ, one_pow], map_one]
  have hD : D = 1 - PowerSeries.C (1 + α^2 + β^2) * PowerSeries.X
      + PowerSeries.C (1 + α^2 + β^2) * PowerSeries.X^2 - PowerSeries.X^3 := by
    change (1-PowerSeries.X)*(1-PowerSeries.C (α^2)*PowerSeries.X)
        *(1-PowerSeries.C (β^2)*PowerSeries.X)
      = 1 - PowerSeries.C (1 + α^2 + β^2) * PowerSeries.X
        + PowerSeries.C (1 + α^2 + β^2) * PowerSeries.X^2 - PowerSeries.X^3
    rw [show PowerSeries.C (1 + α^2 + β^2)
        = 1 + PowerSeries.C (α^2) + PowerSeries.C (β^2) from by
      rw [map_add, map_add, map_one]]
    rw [show (1-PowerSeries.X)*(1-PowerSeries.C (α^2)*PowerSeries.X)
          *(1-PowerSeries.C (β^2)*PowerSeries.X)
        = 1 - (1 + PowerSeries.C (α^2) + PowerSeries.C (β^2))*PowerSeries.X
          + (1 + PowerSeries.C (α^2) + PowerSeries.C (β^2))*PowerSeries.X^2
          - PowerSeries.X^3
          + (PowerSeries.C (α^2)*PowerSeries.C (β^2) - 1)*(PowerSeries.X^2 - PowerSeries.X^3)
        from by ring_nf]
    rw [hAB]
    ring
  have hcs : (1:ℂ) + α^2 + β^2 = (α + β)^2 - 1 := by
    linear_combination (-2:ℂ) * hαβ
  -- values of lam
  have hlam0 : lam 0 = 1 := by
    change (∑ i ∈ Finset.range 1, α^(0-i)*β^i) = 1
    simp
  have hlam1 : lam 1 = α + β := by
    change (∑ i ∈ Finset.range 2, α^(1-i)*β^i) = α + β
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp
  have hlam2 : lam 2 = 1 + α^2 + β^2 := by
    change (∑ i ∈ Finset.range 3, α^(2-i)*β^i) = 1 + α^2 + β^2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp
    linear_combination hαβ
  -- prev values
  have hprev0 : prev 0 = 0 := by
    change (if (0:ℕ) = 0 then (0:ℂ) else lam (0-1)) = 0
    simp
  have hprev1 : prev 1 = lam 0 := by
    change (if (1:ℕ) = 0 then (0:ℂ) else lam (1-1)) = lam 0
    rw [if_neg (by norm_num)]
  -- recurrence for lam
  have hstep : ∀ n : ℕ, 1 ≤ n → lam n = α^n + β * lam (n-1) := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hn)
    change (∑ i ∈ Finset.range (m+1+1), α^(m+1-i)*β^i)
      = α^(m+1) + β * (∑ j ∈ Finset.range (m+1), α^(m-j)*β^j)
    rw [Finset.sum_range_succ']
    have h2 : (∑ i ∈ Finset.range (m+1), α^(m+1-(i+1))*β^(i+1))
        = β * (∑ j ∈ Finset.range (m+1), α^(m-j)*β^j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [show m+1-(i+1) = m-i by omega]
      ring
    rw [h2]
    simp
    ring
  have hrec : ∀ n : ℕ, 2 ≤ n → lam n = (α + β) * lam (n-1) - lam (n-2) := by
    intro n hn
    have h1 := hstep n (by omega)
    have h2 := hstep (n-1) (by omega)
    have h2' : lam (n-1) = α^(n-1) + β * lam (n-2) := by
      rw [show (n-1)-1 = n-2 by omega] at h2
      exact h2
    have hpow : α^n = α * lam (n-1) - lam (n-2) := by
      have hn1 : n = (n-1) + 1 := by omega
      have hαn : α^(n-1) = lam (n-1) - β * lam (n-2) := by
        rw [h2']; ring
      have hpow1 : α^n = α^(n-1) * α := by
        nth_rewrite 1 [hn1]
        rw [pow_succ]
      calc α^n = α^(n-1) * α := hpow1
        _ = (lam (n-1) - β * lam (n-2)) * α := by rw [hαn]
        _ = α * lam (n-1) - lam (n-2) := by
            linear_combination (-(lam (n-2))) * hαβ
    rw [h1, hpow]
    ring
  -- coefficient lemmas
  have hF : ∀ k : ℕ, PowerSeries.coeff k (PowerSeries.mk (fun r => lam r * prev r))
      = lam k * prev k := fun k => PowerSeries.coeff_mk k _
  have hv1 : ∀ k : ℕ, PowerSeries.coeff (k+1) (PowerSeries.X * PowerSeries.mk (fun r => lam r * prev r))
      = lam k * prev k := by
    intro k
    rw [PowerSeries.coeff_succ_X_mul, hF]
  have hv2 : ∀ k : ℕ, PowerSeries.coeff (k+2) (PowerSeries.X^2 * PowerSeries.mk (fun r => lam r * prev r))
      = lam k * prev k := by
    intro k
    rw [show PowerSeries.X^2 = PowerSeries.X * PowerSeries.X by ring,
      show PowerSeries.X * PowerSeries.X * PowerSeries.mk (fun r => lam r * prev r)
        = PowerSeries.X * (PowerSeries.X * PowerSeries.mk (fun r => lam r * prev r)) by ring,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, hF]
  have hv3 : ∀ k : ℕ, PowerSeries.coeff (k+3) (PowerSeries.X^3 * PowerSeries.mk (fun r => lam r * prev r))
      = lam k * prev k := by
    intro k
    rw [show PowerSeries.X^3 = PowerSeries.X * (PowerSeries.X * PowerSeries.X) by ring,
      show PowerSeries.X * (PowerSeries.X * PowerSeries.X) * PowerSeries.mk (fun r => lam r * prev r)
        = PowerSeries.X * (PowerSeries.X * (PowerSeries.X * PowerSeries.mk (fun r => lam r * prev r)))
        by ring,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, hF]
  have hmulC : ∀ (φ : PowerSeries ℂ) (n : ℕ),
      PowerSeries.coeff n ((PowerSeries.C 1 + PowerSeries.C (α^2) + PowerSeries.C (β^2)) * φ)
        = (1 + α^2 + β^2) * PowerSeries.coeff n φ := by
    intro φ n
    rw [add_mul, add_mul, map_add, map_add, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
    ring
  have hz1 : PowerSeries.coeff 0 (PowerSeries.X * PowerSeries.mk (fun r => lam r * prev r)) = 0 :=
    PowerSeries.coeff_zero_X_mul _
  have hz0' : PowerSeries.coeff 0 (PowerSeries.X^2 * PowerSeries.mk (fun r => lam r * prev r)) = 0 := by
    rw [show PowerSeries.X^2 * PowerSeries.mk (fun r => lam r * prev r)
        = PowerSeries.X * (PowerSeries.X * PowerSeries.mk (fun r => lam r * prev r)) by ring]
    exact PowerSeries.coeff_zero_X_mul _
  have hz3' : PowerSeries.coeff 0 (PowerSeries.X^3 * PowerSeries.mk (fun r => lam r * prev r)) = 0 := by
    rw [show PowerSeries.X^3 * PowerSeries.mk (fun r => lam r * prev r)
        = PowerSeries.X * (PowerSeries.X * (PowerSeries.X * PowerSeries.mk (fun r => lam r * prev r)))
        by ring]
    exact PowerSeries.coeff_zero_X_mul _
  have hz2 : PowerSeries.coeff 1 (PowerSeries.X^2 * PowerSeries.mk (fun r => lam r * prev r)) = 0 := by
    rw [show PowerSeries.X^2 * PowerSeries.mk (fun r => lam r * prev r)
        = PowerSeries.X * (PowerSeries.X * PowerSeries.mk (fun r => lam r * prev r)) by ring,
      show (1:ℕ) = 0+1 by norm_num, PowerSeries.coeff_succ_X_mul]
    exact PowerSeries.coeff_zero_X_mul _
  have hz3 : PowerSeries.coeff 2 (PowerSeries.X^3 * PowerSeries.mk (fun r => lam r * prev r)) = 0 := by
    rw [show PowerSeries.X^3 * PowerSeries.mk (fun r => lam r * prev r)
        = PowerSeries.X * (PowerSeries.X * (PowerSeries.X * PowerSeries.mk (fun r => lam r * prev r)))
        by ring,
      show (2:ℕ) = 0+2 by norm_num,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
    exact PowerSeries.coeff_zero_X_mul _
  have hz3_one : PowerSeries.coeff 1 (PowerSeries.X^3 * PowerSeries.mk (fun r => lam r * prev r)) = 0 := by
    rw [show PowerSeries.X^3 * PowerSeries.mk (fun r => lam r * prev r)
        = PowerSeries.X * (PowerSeries.X * (PowerSeries.X * PowerSeries.mk (fun r => lam r * prev r)))
        by ring,
      show (1:ℕ) = 0+1 by norm_num, PowerSeries.coeff_succ_X_mul]
    exact PowerSeries.coeff_zero_X_mul _
  have hDF : D * PowerSeries.mk (fun r => lam r * prev r)
      = PowerSeries.mk (fun r => lam r * prev r)
        - PowerSeries.C (1 + α^2 + β^2) * (PowerSeries.X * PowerSeries.mk (fun r => lam r * prev r))
        + PowerSeries.C (1 + α^2 + β^2) * (PowerSeries.X^2 * PowerSeries.mk (fun r => lam r * prev r))
        - PowerSeries.X^3 * PowerSeries.mk (fun r => lam r * prev r) := by
    rw [hD]
    ring
  -- target coefficients
  have ht0 : PowerSeries.coeff 0 (PowerSeries.C (α+β) * PowerSeries.X : PowerSeries ℂ) = 0 := by
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X]
    ring
  have ht1 : PowerSeries.coeff 1 (PowerSeries.C (α+β) * PowerSeries.X : PowerSeries ℂ) = α + β := by
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X]
    ring
  have htn : ∀ k : ℕ, k ≠ 0 → k ≠ 1 →
      PowerSeries.coeff k (PowerSeries.C (α+β) * PowerSeries.X : PowerSeries ℂ) = 0 := by
    intro k h0 h1
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    simp [h0, h1]
  refine PowerSeries.ext (fun n => ?_)
  rw [hDF]
  rcases n with _ | _ | _ | m
  · -- n = 0
    have e1 : PowerSeries.coeff 0 (PowerSeries.X * PowerSeries.mk (fun r => lam r * prev r)) = 0 := hz1
    have e2 : PowerSeries.coeff 0 (PowerSeries.X^2 * PowerSeries.mk (fun r => lam r * prev r)) = 0 := hz0'
    have e3 : PowerSeries.coeff 0 (PowerSeries.X^3 * PowerSeries.mk (fun r => lam r * prev r)) = 0 := hz3'
    rw [ht0]
    simp only [map_sub, map_add, hmulC, hF, e1, e2, e3, mul_zero, sub_zero, add_zero]
    rw [hprev0]
    ring
  · -- n = 1
    have e0 : PowerSeries.coeff 1 (PowerSeries.mk (fun r => lam r * prev r)) = lam 1 * prev 1 := hF 1
    have e1 : PowerSeries.coeff 1 (PowerSeries.X * PowerSeries.mk (fun r => lam r * prev r))
        = lam 0 * prev 0 := by
      rw [show (1:ℕ) = 0+1 by norm_num]
      exact hv1 0
    have e2 : PowerSeries.coeff 1 (PowerSeries.X^2 * PowerSeries.mk (fun r => lam r * prev r)) = 0 := hz2
    have e3 : PowerSeries.coeff 1 (PowerSeries.X^3 * PowerSeries.mk (fun r => lam r * prev r)) = 0 := hz3_one
    rw [ht1]
    simp only [map_sub, map_add, hmulC, e0, e1, e2, e3, mul_zero, sub_zero, add_zero]
    rw [hprev0, hprev1, hlam0, hlam1]
    ring
  · -- n = 2
    have e0 : PowerSeries.coeff 2 (PowerSeries.mk (fun r => lam r * prev r)) = lam 2 * prev 2 := hF 2
    have e1 : PowerSeries.coeff 2 (PowerSeries.X * PowerSeries.mk (fun r => lam r * prev r))
        = lam 1 * prev 1 := by
      rw [show (2:ℕ) = 1+1 by norm_num]
      exact hv1 1
    have e2 : PowerSeries.coeff 2 (PowerSeries.X^2 * PowerSeries.mk (fun r => lam r * prev r))
        = lam 0 * prev 0 := by
      rw [show (2:ℕ) = 0+2 by norm_num]
      exact hv2 0
    have e3 : PowerSeries.coeff 2 (PowerSeries.X^3 * PowerSeries.mk (fun r => lam r * prev r)) = 0 := hz3
    have hprev2 : prev 2 = lam 1 := by
      change (if (2:ℕ) = 0 then (0:ℂ) else lam (2-1)) = lam 1
      rw [if_neg (by norm_num)]
    rw [htn 2 (by norm_num) (by norm_num)]
    simp only [map_sub, map_add, hmulC, e0, e1, e2, e3, mul_zero, sub_zero, add_zero]
    rw [hprev0, hprev1, hprev2, hlam0, hlam1, hlam2]
    ring
  · -- n = m+3
    by_cases hm0 : m = 0
    · -- n = 3
      subst hm0
      have e0 : PowerSeries.coeff 3 (PowerSeries.mk (fun r => lam r * prev r)) = lam 3 * prev 3 := hF 3
      have e1 : PowerSeries.coeff 3 (PowerSeries.X * PowerSeries.mk (fun r => lam r * prev r))
          = lam 2 * prev 2 := by
        rw [show (3:ℕ) = 2+1 by norm_num]
        exact hv1 2
      have e2 : PowerSeries.coeff 3 (PowerSeries.X^2 * PowerSeries.mk (fun r => lam r * prev r))
          = lam 1 * prev 1 := by
        rw [show (3:ℕ) = 1+2 by norm_num]
        exact hv2 1
      have e3 : PowerSeries.coeff 3 (PowerSeries.X^3 * PowerSeries.mk (fun r => lam r * prev r))
          = lam 0 * prev 0 := by
        rw [show (3:ℕ) = 0+3 by norm_num]
        exact hv3 0
      have hprev2 : prev 2 = lam 1 := by
        change (if (2:ℕ) = 0 then (0:ℂ) else lam (2-1)) = lam 1
        rw [if_neg (by norm_num)]
      have hprev3 : prev 3 = lam 2 := by
        change (if (3:ℕ) = 0 then (0:ℂ) else lam (3-1)) = lam 2
        rw [if_neg (by norm_num)]
      have hlam3 : lam 3 = (α + β) * lam 2 - lam 1 := by
        have h := hrec 3 (by norm_num)
        rw [show 3-1 = 2 by norm_num, show 3-2 = 1 by norm_num] at h
        exact h
      rw [htn 3 (by norm_num) (by norm_num)]
      simp only [map_sub, map_add, hmulC, e0, e1, e2, e3, mul_zero, sub_zero, add_zero]
      rw [hprev0, hprev1, hprev2, hprev3, hlam3, ← hlam2, hlam1, hlam0]
      ring
    · -- n = m+3 with m >= 1
      have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 hm0
      have hprevm : prev m = lam (m-1) := by
        change (if m = 0 then (0:ℂ) else lam (m-1)) = lam (m-1)
        rw [if_neg hm0]
      have hprevm1 : prev (m+1) = lam m := by
        change (if m+1 = 0 then (0:ℂ) else lam (m+1-1)) = lam m
        rw [if_neg (by omega), show m+1-1 = m by omega]
      have hprevm2 : prev (m+2) = lam (m+1) := by
        change (if m+2 = 0 then (0:ℂ) else lam (m+2-1)) = lam (m+1)
        rw [if_neg (by omega), show m+2-1 = m+1 by omega]
      have hprevm3 : prev (m+3) = lam (m+2) := by
        change (if m+3 = 0 then (0:ℂ) else lam (m+3-1)) = lam (m+2)
        rw [if_neg (by omega), show m+3-1 = m+2 by omega]
      have e0 : PowerSeries.coeff (m+3) (PowerSeries.mk (fun r => lam r * prev r))
          = lam (m+3) * prev (m+3) := hF (m+3)
      have e1 : PowerSeries.coeff (m+3) (PowerSeries.X * PowerSeries.mk (fun r => lam r * prev r))
          = lam (m+2) * prev (m+2) := by
        rw [show m+3 = (m+2)+1 by omega]
        exact hv1 (m+2)
      have e2 : PowerSeries.coeff (m+3) (PowerSeries.X^2 * PowerSeries.mk (fun r => lam r * prev r))
          = lam (m+1) * prev (m+1) := by
        rw [show m+3 = (m+1)+2 by omega]
        exact hv2 (m+1)
      have e3 : PowerSeries.coeff (m+3) (PowerSeries.X^3 * PowerSeries.mk (fun r => lam r * prev r))
          = lam m * prev m := by
        rw [show m+3 = m+3 by rfl]
        exact hv3 m
      rw [htn (m+3) (by omega) (by omega)]
      simp only [map_sub, map_add, hmulC, e0, e1, e2, e3, mul_zero, sub_zero, add_zero]
      rw [hprevm, hprevm1, hprevm2, hprevm3]
      have h3 := hrec (m+3) (by omega)
      rw [show m+3-1 = m+2 by omega, show m+3-2 = m+1 by omega] at h3
      have h2 := hrec (m+2) (by omega)
      rw [show m+2-1 = m+1 by omega, show m+2-2 = m by omega] at h2
      have h1 := hrec (m+1) (by omega)
      rw [show m+1-1 = m by omega, show m+1-2 = m-1 by omega] at h1
      have hm1' : lam (m-1) = (α + β) * lam m - lam (m+1) := by
        rw [h1]; ring
      rw [h3, h2, hm1', hcs]
      ring
