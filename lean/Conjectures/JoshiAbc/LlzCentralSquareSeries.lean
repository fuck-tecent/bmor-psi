import Mathlib

set_option maxHeartbeats 1000000 in
theorem Conjectures.JoshiAbc.LlzCentralSquareSeries : (∀ (α β g : ℂ), α * β = 1 →
  let v : PowerSeries ℂ := PowerSeries.X
  let C : ℂ →+* PowerSeries ℂ := PowerSeries.C
  let lam : ℕ → ℂ := fun r => ∑ i ∈ Finset.range (r + 1), α ^ (r - i) * β ^ i
  let prev : ℕ → ℂ := fun r => if r = 0 then 0 else lam (r - 1)
  let S : PowerSeries ℂ := PowerSeries.mk fun j =>
    ∑ r ∈ Finset.range (j + 1), (lam r - g * prev r) ^ 2
  ((1 - v)^2 * (1 - C (α^2) * v) * (1 - C (β^2) * v)) * S =
    (1 + v) * (1 + C (g^2) * v) - C (2 * g * (α + β)) * v) := by
  intro α β g hαβ
  intro v C lam prev S
  change ((1 - PowerSeries.X)^2 * (1 - PowerSeries.C (α^2) * PowerSeries.X)
      * (1 - PowerSeries.C (β^2) * PowerSeries.X)) * S
    = (1 + PowerSeries.X) * (1 + PowerSeries.C (g^2) * PowerSeries.X)
      - PowerSeries.C (2 * g * (α + β)) * PowerSeries.X
  have hAB : PowerSeries.C (α^2) * PowerSeries.C (β^2) = 1 := by
    rw [← map_mul, show α^2 * β^2 = 1 from by
      rw [← mul_pow, hαβ, one_pow], map_one]
  have hcs : (1:ℂ) + α^2 + β^2 = (α + β)^2 - 1 := by
    linear_combination (-2:ℂ) * hαβ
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
  have hlam2' : lam 2 = (α + β)^2 - 1 := by
    rw [hlam2, hcs]
  have hprev0 : prev 0 = 0 := by
    change (if (0:ℕ) = 0 then (0:ℂ) else lam (0-1)) = 0
    simp
  have hprev1 : prev 1 = lam 0 := by
    change (if (1:ℕ) = 0 then (0:ℂ) else lam (1-1)) = lam 0
    rw [if_neg (by norm_num)]
  have hprev2 : prev 2 = lam 1 := by
    change (if (2:ℕ) = 0 then (0:ℂ) else lam (2-1)) = lam 1
    rw [if_neg (by norm_num)]
  have hprev3 : prev 3 = lam 2 := by
    change (if (3:ℕ) = 0 then (0:ℂ) else lam (3-1)) = lam 2
    rw [if_neg (by norm_num)]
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
  have hw : ∀ k : ℕ, 3 ≤ k →
      (lam k - g*prev k)
        = (α + β) * (lam (k-1) - g*prev (k-1)) - (lam (k-2) - g*prev (k-2)) := by
    intro k hk
    have hp1 : prev k = lam (k-1) := by
      change (if k = 0 then (0:ℂ) else lam (k-1)) = lam (k-1)
      rw [if_neg (by omega)]
    have hp2 : prev (k-1) = lam (k-2) := by
      change (if k-1 = 0 then (0:ℂ) else lam (k-1-1)) = lam (k-2)
      rw [if_neg (by omega), show k-1-1 = k-2 by omega]
    have hp3 : prev (k-2) = lam (k-3) := by
      change (if k-2 = 0 then (0:ℂ) else lam (k-2-1)) = lam (k-3)
      rw [if_neg (by omega), show k-2-1 = k-3 by omega]
    rw [hp1, hp2, hp3]
    have h1 := hrec k (by omega)
    have h2 := hrec (k-1) (by omega)
    rw [show k-1-1 = k-2 by omega, show k-1-2 = k-3 by omega] at h2
    rw [h1, h2]
    ring
  -- (1 - X) * S = mk u with u n = (lam n - g prev n)^2
  have hS : (1 - PowerSeries.X) * S
      = PowerSeries.mk (fun n => (lam n - g*prev n)^2) := by
    change (1 - PowerSeries.X) * (PowerSeries.mk fun j =>
        ∑ r ∈ Finset.range (j + 1), (lam r - g * prev r) ^ 2)
      = PowerSeries.mk (fun n => (lam n - g*prev n)^2)
    refine PowerSeries.ext (fun n => ?_)
    have eXS : ∀ k : ℕ,
        PowerSeries.coeff k (PowerSeries.X * PowerSeries.mk (fun j =>
          ∑ r ∈ Finset.range (j + 1), (lam r - g * prev r) ^ 2))
        = if k = 0 then 0 else ∑ r ∈ Finset.range k, (lam r - g*prev r)^2 := by
      intro k
      rcases k with _ | j
      · rw [if_pos rfl]
        exact PowerSeries.coeff_zero_X_mul _
      · rw [if_neg (Nat.succ_ne_zero j), PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk, eXS n]
    rcases n with _ | k
    · simp
    · rw [if_neg (Nat.succ_ne_zero k)]
      rw [Finset.sum_range_succ]
      ring
  -- D expansion
  have hD : (1 - PowerSeries.X) * (1 - PowerSeries.C (α^2) * PowerSeries.X)
        * (1 - PowerSeries.C (β^2) * PowerSeries.X)
      = 1 - PowerSeries.C (1 + α^2 + β^2) * PowerSeries.X
        + PowerSeries.C (1 + α^2 + β^2) * PowerSeries.X^2 - PowerSeries.X^3 := by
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
  -- target
  have hT : (1 + PowerSeries.X) * (1 + PowerSeries.C (g^2) * PowerSeries.X)
        - PowerSeries.C (2 * g * (α + β)) * PowerSeries.X
      = 1 + PowerSeries.C (1 + g^2 - 2 * g * (α + β)) * PowerSeries.X
        + PowerSeries.C (g^2) * PowerSeries.X^2 := by
    rw [show PowerSeries.C (1 + g^2 - 2 * g * (α + β))
        = 1 + PowerSeries.C (g^2) - PowerSeries.C (2 * g * (α + β)) from by
      rw [map_sub, map_add, map_one]]
    ring
  -- rewrite LHS
  have hL : ((1 - PowerSeries.X)^2 * (1 - PowerSeries.C (α^2) * PowerSeries.X)
        * (1 - PowerSeries.C (β^2) * PowerSeries.X)) * S
      = ((1 - PowerSeries.X) * (1 - PowerSeries.C (α^2) * PowerSeries.X)
          * (1 - PowerSeries.C (β^2) * PowerSeries.X))
        * PowerSeries.mk (fun n => (lam n - g*prev n)^2) := by
    rw [← hS]
    ring
  rw [hL, hT]
  set u : ℕ → ℂ := fun n => (lam n - g*prev n)^2 with hu
  -- target coefficients
  have hTcoeff : ∀ k : ℕ,
      PowerSeries.coeff k (1 + PowerSeries.C (1 + g^2 - 2 * g * (α + β)) * PowerSeries.X
        + PowerSeries.C (g^2) * PowerSeries.X^2 : PowerSeries ℂ)
      = if k = 0 then 1 else if k = 1 then (1 + g^2 - 2 * g * (α + β)) else if k = 2 then g^2 else 0 := by
    intro k
    rw [map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    rcases k with _ | _ | _ | k
    · simp
    · simp
    · simp
    · have h1 : k+3 ≠ 0 := by omega
      have h2 : k+3 ≠ 1 := by omega
      have h3 : k+3 ≠ 2 := by omega
      simp [h1, h2, h3]
  have hu0 : u 0 = 1 := by
    simp only [hu, hprev0, mul_zero, sub_zero, hlam0]
    norm_num
  have hF : ∀ k : ℕ, PowerSeries.coeff k (PowerSeries.mk u) = u k := fun k => PowerSeries.coeff_mk k u
  have hv1 : ∀ k : ℕ, PowerSeries.coeff (k+1) (PowerSeries.X * PowerSeries.mk u) = u k := by
    intro k
    rw [PowerSeries.coeff_succ_X_mul, hF]
  have hv2 : ∀ k : ℕ, PowerSeries.coeff (k+2) (PowerSeries.X^2 * PowerSeries.mk u) = u k := by
    intro k
    rw [show PowerSeries.X^2 = PowerSeries.X * PowerSeries.X by ring,
      show PowerSeries.X * PowerSeries.X * PowerSeries.mk u
        = PowerSeries.X * (PowerSeries.X * PowerSeries.mk u) by ring,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, hF]
  have hv3 : ∀ k : ℕ, PowerSeries.coeff (k+3) (PowerSeries.X^3 * PowerSeries.mk u) = u k := by
    intro k
    rw [show PowerSeries.X^3 = PowerSeries.X * (PowerSeries.X * PowerSeries.X) by ring,
      show PowerSeries.X * (PowerSeries.X * PowerSeries.X) * PowerSeries.mk u
        = PowerSeries.X * (PowerSeries.X * (PowerSeries.X * PowerSeries.mk u)) by ring,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, hF]
  have hmulC : ∀ (φ : PowerSeries ℂ) (n : ℕ),
      PowerSeries.coeff n ((PowerSeries.C 1 + PowerSeries.C (α^2) + PowerSeries.C (β^2)) * φ)
        = (1 + α^2 + β^2) * PowerSeries.coeff n φ := by
    intro φ n
    rw [add_mul, add_mul, map_add, map_add, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
    ring
  have hz1 : PowerSeries.coeff 0 (PowerSeries.X * PowerSeries.mk u) = 0 :=
    PowerSeries.coeff_zero_X_mul _
  have hz0' : PowerSeries.coeff 0 (PowerSeries.X^2 * PowerSeries.mk u) = 0 := by
    rw [show PowerSeries.X^2 * PowerSeries.mk u
        = PowerSeries.X * (PowerSeries.X * PowerSeries.mk u) by ring]
    exact PowerSeries.coeff_zero_X_mul _
  have hz3' : PowerSeries.coeff 0 (PowerSeries.X^3 * PowerSeries.mk u) = 0 := by
    rw [show PowerSeries.X^3 * PowerSeries.mk u
        = PowerSeries.X * (PowerSeries.X * (PowerSeries.X * PowerSeries.mk u)) by ring]
    exact PowerSeries.coeff_zero_X_mul _
  have hz2 : PowerSeries.coeff 1 (PowerSeries.X^2 * PowerSeries.mk u) = 0 := by
    rw [show PowerSeries.X^2 * PowerSeries.mk u
        = PowerSeries.X * (PowerSeries.X * PowerSeries.mk u) by ring,
      show (1:ℕ) = 0+1 by norm_num, PowerSeries.coeff_succ_X_mul]
    exact PowerSeries.coeff_zero_X_mul _
  have hz3 : PowerSeries.coeff 2 (PowerSeries.X^3 * PowerSeries.mk u) = 0 := by
    rw [show PowerSeries.X^3 * PowerSeries.mk u
        = PowerSeries.X * (PowerSeries.X * (PowerSeries.X * PowerSeries.mk u)) by ring,
      show (2:ℕ) = 0+2 by norm_num,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
    exact PowerSeries.coeff_zero_X_mul _
  have hz3_one : PowerSeries.coeff 1 (PowerSeries.X^3 * PowerSeries.mk u) = 0 := by
    rw [show PowerSeries.X^3 * PowerSeries.mk u
        = PowerSeries.X * (PowerSeries.X * (PowerSeries.X * PowerSeries.mk u)) by ring,
      show (1:ℕ) = 0+1 by norm_num, PowerSeries.coeff_succ_X_mul]
    exact PowerSeries.coeff_zero_X_mul _
  have hDF : ((1 - PowerSeries.X) * (1 - PowerSeries.C (α^2) * PowerSeries.X)
        * (1 - PowerSeries.C (β^2) * PowerSeries.X)) * PowerSeries.mk u
      = PowerSeries.mk u
        - PowerSeries.C (1 + α^2 + β^2) * (PowerSeries.X * PowerSeries.mk u)
        + PowerSeries.C (1 + α^2 + β^2) * (PowerSeries.X^2 * PowerSeries.mk u)
        - PowerSeries.X^3 * PowerSeries.mk u := by
    rw [hD]
    ring
  rw [hDF]
  refine PowerSeries.ext (fun n => ?_)
  rcases n with _ | _ | _ | m
  · -- n = 0
    have e1 : PowerSeries.coeff 0 (PowerSeries.X * PowerSeries.mk u) = 0 := hz1
    have e2 : PowerSeries.coeff 0 (PowerSeries.X^2 * PowerSeries.mk u) = 0 := hz0'
    have e3 : PowerSeries.coeff 0 (PowerSeries.X^3 * PowerSeries.mk u) = 0 := hz3'
    rw [hTcoeff 0]
    simp only [map_sub, map_add, hmulC, hF, e1, e2, e3, mul_zero, sub_zero, add_zero]
    simp
    exact hu0
  · -- n = 1
    have e0 : PowerSeries.coeff 1 (PowerSeries.mk u) = u 1 := hF 1
    have e1 : PowerSeries.coeff 1 (PowerSeries.X * PowerSeries.mk u) = u 0 := by
      rw [show (1:ℕ) = 0+1 by norm_num]
      exact hv1 0
    have e2 : PowerSeries.coeff 1 (PowerSeries.X^2 * PowerSeries.mk u) = 0 := hz2
    have e3 : PowerSeries.coeff 1 (PowerSeries.X^3 * PowerSeries.mk u) = 0 := hz3_one
    rw [hTcoeff 1]
    simp only [map_sub, map_add, hmulC, e0, e1, e2, e3, mul_zero, sub_zero, add_zero]
    simp
    simp only [hu, hlam0, hlam1, hprev0, hprev1, hcs]
    ring
  · -- n = 2
    have e0 : PowerSeries.coeff 2 (PowerSeries.mk u) = u 2 := hF 2
    have e1 : PowerSeries.coeff 2 (PowerSeries.X * PowerSeries.mk u) = u 1 := by
      rw [show (2:ℕ) = 1+1 by norm_num]
      exact hv1 1
    have e2 : PowerSeries.coeff 2 (PowerSeries.X^2 * PowerSeries.mk u) = u 0 := by
      rw [show (2:ℕ) = 0+2 by norm_num]
      exact hv2 0
    have e3 : PowerSeries.coeff 2 (PowerSeries.X^3 * PowerSeries.mk u) = 0 := hz3
    rw [hTcoeff 2]
    simp only [map_sub, map_add, hmulC, e0, e1, e2, e3, mul_zero, sub_zero, add_zero]
    simp
    simp only [hu, hlam0, hlam1, hlam2, hprev0, hprev1, hprev2, hcs]
    ring
  · -- n = m+3
    have hTz : (if m+3 = 0 then 1 else if m+3 = 1 then (1 + g^2 - 2 * g * (α + β)) else if m+3 = 2 then g^2 else 0) = 0 := by
      have h1 : m+3 ≠ 0 := by omega
      have h2 : m+3 ≠ 1 := by omega
      have h3 : m+3 ≠ 2 := by omega
      simp [h1, h2, h3]
    by_cases hm0 : m = 0
    · -- n = 3
      subst hm0
      have e0 : PowerSeries.coeff 3 (PowerSeries.mk u) = u 3 := hF 3
      have e1 : PowerSeries.coeff 3 (PowerSeries.X * PowerSeries.mk u) = u 2 := by
        rw [show (3:ℕ) = 2+1 by norm_num]
        exact hv1 2
      have e2 : PowerSeries.coeff 3 (PowerSeries.X^2 * PowerSeries.mk u) = u 1 := by
        rw [show (3:ℕ) = 1+2 by norm_num]
        exact hv2 1
      have e3 : PowerSeries.coeff 3 (PowerSeries.X^3 * PowerSeries.mk u) = u 0 := by
        rw [show (3:ℕ) = 0+3 by norm_num]
        exact hv3 0
      have hlam3 : lam 3 = (α + β) * lam 2 - lam 1 := by
        have h := hrec 3 (by norm_num)
        rw [show 3-1 = 2 by norm_num, show 3-2 = 1 by norm_num] at h
        exact h
      rw [hTcoeff 3, hTz]
      simp only [map_sub, map_add, hmulC, e0, e1, e2, e3, mul_zero, sub_zero, add_zero]
      simp only [hu]
      rw [hw 3 (by norm_num)]
      simp only [hprev0, hprev1, hprev2, hprev3, hcs, hlam3, hlam2', hlam1, hlam0]
      ring
    · -- n >= 4
      have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 hm0
      have e0 : PowerSeries.coeff (m+3) (PowerSeries.mk u) = u (m+3) := hF (m+3)
      have e1 : PowerSeries.coeff (m+3) (PowerSeries.X * PowerSeries.mk u) = u (m+2) := by
        rw [show m+3 = (m+2)+1 by omega]
        exact hv1 (m+2)
      have e2 : PowerSeries.coeff (m+3) (PowerSeries.X^2 * PowerSeries.mk u) = u (m+1) := by
        rw [show m+3 = (m+1)+2 by omega]
        exact hv2 (m+1)
      have e3 : PowerSeries.coeff (m+3) (PowerSeries.X^3 * PowerSeries.mk u) = u m := by
        rw [show m+3 = m+3 by rfl]
        exact hv3 m
      rw [hTcoeff (m+3), hTz]
      simp only [map_sub, map_add, hmulC, e0, e1, e2, e3, mul_zero, sub_zero, add_zero]
      simp only [hu]
      have hA := hw (m+3) (by omega)
      rw [show m+3-1 = m+2 by omega, show m+3-2 = m+1 by omega] at hA
      have hB := hw (m+2) (by omega)
      rw [show m+2-1 = m+1 by omega, show m+2-2 = m by omega] at hB
      rw [hA, hB, hcs]
      ring
