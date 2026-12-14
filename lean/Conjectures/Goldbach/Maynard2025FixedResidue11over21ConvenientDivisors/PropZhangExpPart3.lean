import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PropZhangExpPart2
open scoped BigOperators Classical
open Real
namespace Conjectures.Goldbach.Maynard11over21
section PropZhangExp
theorem zhang_exp2 {η : ℝ} (hη : 0 < η) :
    ∃ C_z2 : ℝ, 0 < C_z2 ∧
      ∀ (a : ℤ), a ≠ 0 →
      ∀ (x Q R M N : ℝ) (H₁ : ℕ) (lam : ℕ → ℕ → ℂ) (α : ℕ → ℂ),
        16 ≤ x → (1 : ℝ) / 2 ≤ Q → (1 : ℝ) / 2 ≤ R → 1 ≤ M → 1 ≤ N →
        Q ≤ x → R ≤ x → M ≤ x → N ≤ x → (H₁ : ℝ) ≤ x ^ 3 →
        (∀ q r : ℕ, 1 ≤ q → 1 ≤ r → ‖lam q r‖ ≤ 1) →
        (∀ n : ℕ, 1 ≤ n → ‖α n‖ ≤ 1) →
        ‖dispersionE1 a Q R M N H₁ lam α‖ ≤
          C_z2 * (a.natAbs : ℝ) ^ (1 + η) * x ^ η * (N ^ 2 / Q) *
            (Real.sqrt ((H₁ : ℝ) / R) +
             (H₁ : ℝ) / Real.sqrt (Q * R) +
             Q ^ ((1 : ℝ) / 4) * R ^ ((1 : ℝ) / 2) * (H₁ : ℝ) / Real.sqrt N) := by
  obtain ⟨C_w, hCw, hweil⟩ := weil_bump_bound
  obtain ⟨C_τ, hCτ, hτ_bd⟩ := divisors_rpow_le_rpow (B := 1) (ε := η / 12) zero_le_one (by positivity)
  set K_τ : ℝ := max 1 (C_τ * (20 : ℝ) ^ (η / 12))
  set C_z2 : ℝ := 8 * (Real.sqrt 12800 + Real.sqrt (51200 * C_w) + Real.sqrt (64000 * C_w)) * K_τ ^ 3
  have hKτ1 : 1 ≤ K_τ := le_max_left _ _
  have hCz2_pos : 0 < C_z2 := by positivity
  refine ⟨C_z2, hCz2_pos, fun a ha x Q R M N H₁ lam α hx hQ hR _hM hN hQx hRx _hMx hNx hH₁_le hlam hα => ?_⟩
  have hx_pos : 0 < x := by linarith only [hx]
  have hx1 : 1 ≤ x := by linarith only [hx]
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hR_pos : 0 < R := by linarith only [hR]
  have hN_pos : 0 < N := by linarith only [hN]
  have ha1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr ha
  have ha_pos : (0 : ℝ) < (a.natAbs : ℝ) := by linarith only [ha1]
  by_cases hH0 : H₁ = 0
  · subst hH0
    have hE0 : dispersionE1 a Q R M N 0 lam α = 0 := by
      unfold dispersionE1
      apply Finset.sum_eq_zero; intro q _
      rw [mul_eq_zero]; right
      apply Finset.sum_eq_zero; intro r₁ _
      apply Finset.sum_eq_zero; intro r₂ _
      rw [mul_eq_zero]; right
      apply Finset.sum_eq_zero; intro n₁ _
      apply Finset.sum_eq_zero; intro n₂ _
      rw [mul_eq_zero]; right; simp
    rw [hE0, norm_zero]; positivity
  have hH₁ : 1 ≤ H₁ := Nat.one_le_iff_ne_zero.mpr hH0
  have hH₁_pos : (0 : ℝ) < (H₁ : ℝ) := by exact_mod_cast hH₁
  set T_div : ℝ := K_τ * x ^ (η / 3)
  have hT1 : 1 ≤ T_div := by
    have hx_ge1 : (1 : ℝ) ≤ x ^ (η / 3) := Real.one_le_rpow hx1 (by positivity)
    nlinarith only [hKτ1, hx_ge1]
  have hT_unif : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ max (20 * Q * R ^ 2) (4 * (H₁ : ℝ) * R) →
      (m.divisors.card : ℝ) ≤ T_div := by
    intro m hm1 hmle
    have hm_x4 : (m : ℝ) ≤ 20 * x ^ 4 := by
      refine hmle.trans (max_le ?_ ?_)
      · have h1 : Q * R ^ 2 ≤ x * x ^ 2 := mul_le_mul hQx (pow_le_pow_left₀ hR_pos.le hRx 2) (sq_nonneg R) hx_pos.le
        have h2 : x * x ^ 2 ≤ x ^ 4 := by
          have hx3 : 0 < x ^ 3 := pow_pos hx_pos 3
          have h34 : x ^ 3 ≤ x ^ 4 := by nlinarith only [hx, hx3, show x ^ 4 = x ^ 3 * x by ring]
          linarith only [h34, show x * x ^ 2 = x ^ 3 by ring]
        linarith only [h1, h2]
      · have h1 : (H₁ : ℝ) * R ≤ x ^ 3 * x := mul_le_mul hH₁_le hRx hR_pos.le (by positivity)
        linarith only [h1, show x ^ 3 * x = x ^ 4 by ring, show (0 : ℝ) ≤ x ^ 4 by positivity]
    have hτ1 : (m.divisors.card : ℝ) ≤ C_τ * (m : ℝ) ^ (η / 12) := by simpa using hτ_bd m hm1
    have h2 : (m : ℝ) ^ (η / 12) ≤ (20 * x ^ 4) ^ (η / 12) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hm_x4 (by positivity)
    have h3 : (20 * x ^ 4) ^ (η / 12) = (20 : ℝ) ^ (η / 12) * x ^ (η / 3) := by
      rw [Real.mul_rpow (by norm_num) (pow_nonneg hx_pos.le 4), ← Real.rpow_natCast x 4,
        ← Real.rpow_mul hx_pos.le]
      congr 2; push_cast; ring
    have h4 : C_τ * ((20 : ℝ) ^ (η / 12) * x ^ (η / 3)) ≤ K_τ * x ^ (η / 3) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx_pos.le _)
    exact hτ1.trans ((mul_le_mul_of_nonneg_left (h2.trans_eq h3) hCτ.le).trans h4)

  set Qset := (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q => Nat.Coprime q a.natAbs ∧ Q / 2 < (q : ℝ))
  set Rset := (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs)
  set Hset := (Finset.Icc (-(H₁ : ℤ)) (H₁ : ℤ)).erase 0
  let Inner₁ (q n₁ : ℕ) : ℂ :=
    ∑ r₁ ∈ Rset, ∑ h ∈ Hset,
      if Nat.Coprime n₁ (q * r₁) then
        (lam q r₁ / ((q * r₁ : ℕ) : ℂ)) * SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ : ℕ) : ℝ)) *
          SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * (((n₁ : ZMod (q * r₁))⁻¹).val : ℝ)) / ((q * r₁ : ℕ) : ℝ))
      else 0
  have hE1_le : ‖dispersionE1 a Q R M N H₁ lam α‖ ≤
      (8 * N * T_div / Q) * ∑ q ∈ Qset, ∑ n₁ ∈ dyadicIoc N, ‖Inner₁ q n₁‖ := by
    unfold dispersionE1
    let Body : ℕ → ℂ := fun q =>
      ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
        (lam q r₁ * starRingEnd ℂ (lam q r₂) / ((((q * r₂).totient : ℕ) : ℂ) * ((q * r₁ : ℕ) : ℂ))) *
        ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (q * r₁)),
          ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ (q * r₂)),
            α n₁ * starRingEnd ℂ (α n₂) *
            ∑ h ∈ Hset, SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ : ℕ) : ℝ)) *
              SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * (((n₁ : ZMod (q * r₁))⁻¹).val : ℝ)) / ((q * r₁ : ℕ) : ℝ))
    have hrestrict :
        (∑ q ∈ (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q => Nat.Coprime q a.natAbs),
          ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) * Body q) =
        ∑ q ∈ Qset, ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) * Body q := by
      rw [show Qset = ((Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q : ℕ => Nat.Coprime q a.natAbs)).filter (fun q : ℕ => Q / 2 < (q : ℝ)) by
        ext q; simp only [Qset, Finset.mem_filter]; tauto]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot => ?_
      have hle : (q : ℝ) ≤ Q / 2 := by
        by_contra hgt; push Not at hgt; exact hnot (Finset.mem_filter.mpr ⟨hq, hgt⟩)
      have hbf0 : SwitchSqrt.bumpFun ((q : ℝ) / Q) = 0 := by
        apply SwitchSqrt.bumpFun_eq_zero_of_le
        rw [div_le_iff₀ hQ_pos]; linarith only [hle]
      rw [hbf0]; simp
    change ‖∑ q ∈ (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q => Nat.Coprime q a.natAbs),
        ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) * Body q‖ ≤ _
    rw [hrestrict]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    dsimp only [Body]
    have hq_I := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
    have hq1 : 1 ≤ q := hq_I.1
    have hq_gt : Q / 2 < (q : ℝ) := (Finset.mem_filter.mp hq).2.2
    have hq_le : (q : ℝ) ≤ 5 * Q := by
      exact (Nat.cast_le.mpr hq_I.2).trans (by push_cast; linarith only [Nat.floor_le (by positivity : (0 : ℝ) ≤ 3 * Q), hQ])
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (SwitchSqrt.bumpFun_nonneg _)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (SwitchSqrt.bumpFun_le_one _)).trans ?_

    set F₂ : ℂ := ∑ r₂ ∈ Rset, (starRingEnd ℂ (lam q r₂) / (((q * r₂).totient : ℕ) : ℂ)) *
      ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ (q * r₂)), starRingEnd ℂ (α n₂)
    have hfactor :
        (∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
          (lam q r₁ * starRingEnd ℂ (lam q r₂) / ((((q * r₂).totient : ℕ) : ℂ) * ((q * r₁ : ℕ) : ℂ))) *
          ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (q * r₁)),
            ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ (q * r₂)),
              α n₁ * starRingEnd ℂ (α n₂) *
              ∑ h ∈ Hset, SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ : ℕ) : ℝ)) *
                SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * (((n₁ : ZMod (q * r₁))⁻¹).val : ℝ)) / ((q * r₁ : ℕ) : ℝ))) =
        F₂ * ∑ n₁ ∈ dyadicIoc N, α n₁ * Inner₁ q n₁ := by
      have hinner : ∀ r₁ ∈ Rset,
          (∑ r₂ ∈ Rset,
            (lam q r₁ * starRingEnd ℂ (lam q r₂) / ((((q * r₂).totient : ℕ) : ℂ) * ((q * r₁ : ℕ) : ℂ))) *
            ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (q * r₁)),
              ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ (q * r₂)),
                α n₁ * starRingEnd ℂ (α n₂) *
                ∑ h ∈ Hset, SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ : ℕ) : ℝ)) *
                  SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * (((n₁ : ZMod (q * r₁))⁻¹).val : ℝ)) / ((q * r₁ : ℕ) : ℝ))) =
          F₂ * ∑ n₁ ∈ dyadicIoc N, α n₁ *
            ∑ h ∈ Hset, if Nat.Coprime n₁ (q * r₁) then
              (lam q r₁ / ((q * r₁ : ℕ) : ℂ)) * SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ : ℕ) : ℝ)) *
                SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * (((n₁ : ZMod (q * r₁))⁻¹).val : ℝ)) / ((q * r₁ : ℕ) : ℝ))
            else 0 := by
        intro r₁ _
        dsimp only [F₂]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro r₂ _
        rw [Finset.sum_filter]
        have hl : ∀ n₁ ∈ dyadicIoc N,
            (if Nat.Coprime n₁ (q * r₁) then
              ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ (q * r₂)),
                α n₁ * starRingEnd ℂ (α n₂) *
                ∑ h ∈ Hset, SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ : ℕ) : ℝ)) *
                  SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * (((n₁ : ZMod (q * r₁))⁻¹).val : ℝ)) / ((q * r₁ : ℕ) : ℝ))
            else 0) =
            (∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ (q * r₂)), starRingEnd ℂ (α n₂)) *
            (α n₁ * if Nat.Coprime n₁ (q * r₁) then
              ∑ h ∈ Hset, SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ : ℕ) : ℝ)) *
                SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * (((n₁ : ZMod (q * r₁))⁻¹).val : ℝ)) / ((q * r₁ : ℕ) : ℝ))
            else 0) := by
          intro n₁ _
          by_cases hc : Nat.Coprime n₁ (q * r₁)
          · rw [ite_eq_left hc, ite_eq_left hc, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro n₂ _; ring
          · rw [ite_eq_right hc, ite_eq_right hc, mul_zero, mul_zero]
        rw [Finset.sum_congr rfl hl, ← Finset.mul_sum, ← mul_assoc]
        rw [Finset.mul_sum (s := dyadicIoc N), Finset.mul_sum (s := dyadicIoc N)]
        apply Finset.sum_congr rfl; intro n₁ _
        by_cases hc : Nat.Coprime n₁ (q * r₁)
        · rw [ite_eq_left hc]
          have hite : (∑ h ∈ Hset, if Nat.Coprime n₁ (q * r₁) then
                (lam q r₁ / ((q * r₁ : ℕ) : ℂ)) * SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ : ℕ) : ℝ)) *
                  SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * (((n₁ : ZMod (q * r₁))⁻¹).val : ℝ)) / ((q * r₁ : ℕ) : ℝ))
              else 0) =
              (lam q r₁ / ((q * r₁ : ℕ) : ℂ)) * ∑ h ∈ Hset,
                SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ : ℕ) : ℝ)) *
                  SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * (((n₁ : ZMod (q * r₁))⁻¹).val : ℝ)) / ((q * r₁ : ℕ) : ℝ)) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro h _; rw [ite_eq_left hc]; ring
          rw [hite]; ring
        · rw [ite_eq_right hc]
          have hz : (∑ h ∈ Hset, if Nat.Coprime n₁ (q * r₁) then
                (lam q r₁ / ((q * r₁ : ℕ) : ℂ)) * SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ : ℕ) : ℝ)) *
                  SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * (((n₁ : ZMod (q * r₁))⁻¹).val : ℝ)) / ((q * r₁ : ℕ) : ℝ))
              else 0) = 0 := Finset.sum_eq_zero fun _ _ => ite_eq_right hc
          rw [hz]; simp
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
      apply congrArg (F₂ * ·)
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro n₁ _
      dsimp only [Inner₁]; rw [Finset.mul_sum]
    rw [hfactor, norm_mul]
    have hF₂_bd : ‖F₂‖ ≤ 8 * N * T_div / Q := by
      dsimp only [F₂]
      refine (norm_sum_le _ _).trans ?_
      have hr2_bd : ∀ r₂ ∈ Rset,
          ‖(starRingEnd ℂ (lam q r₂) / (((q * r₂).totient : ℕ) : ℂ)) *
            ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ (q * r₂)), starRingEnd ℂ (α n₂)‖ ≤
          4 * N * T_div / (Q * R) := by
        intro r₂ hr₂
        have hr₂_dy := (Finset.mem_filter.mp hr₂).1
        have hr₂1 : 1 ≤ r₂ := by have := (Finset.mem_Ioc.mp hr₂_dy).1; omega
        have hr₂_gt : R < (r₂ : ℝ) := by
          have h1 : (⌊R⌋₊ : ℝ) + 1 ≤ (r₂ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hr₂_dy).1
          linarith [Nat.lt_floor_add_one R]
        have hr₂_le : (r₂ : ℝ) ≤ 2 * R := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hr₂_dy).2).trans (Nat.floor_le (by positivity))
        rw [norm_mul, norm_div, Complex.norm_conj, Complex.norm_natCast]
        have hqr_pos : 1 ≤ q * r₂ := Nat.mul_pos hq1 hr₂1
        have hqr_le : ((q * r₂ : ℕ) : ℝ) ≤ 20 * Q * R ^ 2 := by
          push_cast
          have hm := mul_le_mul hq_le hr₂_le (Nat.cast_nonneg _) (by positivity)
          have hR2 : 10 * Q * R ≤ 20 * Q * R ^ 2 := by
            have hQR_nn : 0 ≤ Q * R := by positivity
            nlinarith only [hQR_nn, hR]
          linarith only [hm, hR2]
        have hqr_div : ((q * r₂).divisors.card : ℝ) ≤ T_div := hT_unif (q * r₂) hqr_pos (hqr_le.trans (le_max_left _ _))
        have htot_ge : Q * R / (2 * T_div) ≤ ((q * r₂).totient : ℝ) := by
          have hnat : ((q * r₂ : ℕ) : ℝ) ≤ ((q * r₂).totient : ℝ) * ((q * r₂).divisors.card : ℝ) := by
            exact_mod_cast h5PropZhangExp_nat_le_totient_mul_divisors_card (q * r₂) hqr_pos
          have hqr_gt : Q * R / 2 ≤ ((q * r₂ : ℕ) : ℝ) := by push_cast; nlinarith only [hq_gt, hr₂_gt, hQ_pos, hR_pos]
          have hmul : ((q * r₂).totient : ℝ) * ((q * r₂).divisors.card : ℝ) ≤ ((q * r₂).totient : ℝ) * T_div :=
            mul_le_mul_of_nonneg_left hqr_div (Nat.cast_nonneg _)
          rw [div_le_iff₀ (by positivity)]
          linarith only [hqr_gt, hnat, hmul]
        have hinv : ‖lam q r₂‖ / ((q * r₂).totient : ℝ) ≤ 2 * T_div / (Q * R) := by
          have h1 : ‖lam q r₂‖ / ((q * r₂).totient : ℝ) ≤ 1 / (Q * R / (2 * T_div)) :=
            (div_le_div_of_nonneg_right (hlam q r₂ hq1 hr₂1) (Nat.cast_nonneg _)).trans
              (div_le_div_of_nonneg_left zero_le_one (by positivity) htot_ge)
          refine h1.trans_eq ?_; field_simp [hQ_pos.ne', hR_pos.ne', (by linarith only [hT1] : T_div ≠ 0)]
        have hn2_bd : ‖∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ (q * r₂)), starRingEnd ℂ (α n₂)‖ ≤ 2 * N := by
          refine (norm_sum_le _ _).trans ?_
          have h1 : ∀ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ (q * r₂)), ‖starRingEnd ℂ (α n₂)‖ ≤ (1 : ℝ) := by
            intro n₂ hn₂; rw [Complex.norm_conj]
            exact hα n₂ (by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn₂).1).1; omega)
          refine (Finset.sum_le_sum h1).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          have hsub := Finset.card_le_card (Finset.filter_subset (fun n₂ => Nat.Coprime n₂ (q * r₂)) (dyadicIoc N))
          have hcard_N : ((dyadicIoc N).card : ℝ) ≤ 2 * N := by
            unfold dyadicIoc; rw [Nat.card_Ioc]
            exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
          exact (Nat.cast_le.mpr hsub).trans hcard_N
        exact (mul_le_mul hinv hn2_bd (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have hcard_R : (Rset.card : ℝ) ≤ 2 * R := by
        have h1 := Finset.card_le_card (Finset.filter_subset (fun r => Nat.Coprime r a.natAbs) (dyadicIoc R))
        have h2 : ((dyadicIoc R).card : ℝ) ≤ 2 * R := by
          unfold dyadicIoc; rw [Nat.card_Ioc]
          exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
        exact (Nat.cast_le.mpr h1).trans h2
      calc ∑ r₂ ∈ Rset, ‖_‖
          ≤ ∑ _r₂ ∈ Rset, (4 * N * T_div / (Q * R)) := Finset.sum_le_sum hr2_bd
        _ = (Rset.card : ℝ) * (4 * N * T_div / (Q * R)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * R) * (4 * N * T_div / (Q * R)) := mul_le_mul_of_nonneg_right hcard_R (by positivity)
        _ = 8 * N * T_div / Q := by field_simp [hQ_pos.ne', hR_pos.ne']; ring
    have hn1_bd : ‖∑ n₁ ∈ dyadicIoc N, α n₁ * Inner₁ q n₁‖ ≤ ∑ n₁ ∈ dyadicIoc N, ‖Inner₁ q n₁‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₁ hn₁ => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hα n₁ (by have := (Finset.mem_Ioc.mp hn₁).1; omega))
    exact mul_le_mul hF₂_bd hn1_bd (norm_nonneg _) (by positivity)

  have hCS : (∑ q ∈ Qset, ∑ n₁ ∈ dyadicIoc N, ‖Inner₁ q n₁‖) ≤
      Real.sqrt (10 * Q * N) * Real.sqrt (∑ q ∈ Qset, ∑ n₁ ∈ dyadicIoc N, ‖Inner₁ q n₁‖ ^ 2) := by
    have hcs0 : (∑ p ∈ Qset ×ˢ dyadicIoc N, (1 : ℝ) * ‖Inner₁ p.1 p.2‖) ^ 2 ≤
        (∑ _p ∈ Qset ×ˢ dyadicIoc N, (1 : ℝ) ^ 2) * (∑ p ∈ Qset ×ˢ dyadicIoc N, ‖Inner₁ p.1 p.2‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hcard_QN : ((Qset ×ˢ dyadicIoc N).card : ℝ) ≤ 10 * Q * N := by
      rw [Finset.card_product, Nat.cast_mul]
      have hQ_c : (Qset.card : ℝ) ≤ 5 * Q := by
        have h1 : (Qset.card : ℝ) ≤ ((Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        have h2 : ((Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).card : ℝ) ≤ 3 * Q + 1 := by
          simp; linarith only [Nat.floor_le (by positivity : (0 : ℝ) ≤ 3 * Q)]
        linarith only [h1, h2, hQ]
      have hN_c : ((dyadicIoc N).card : ℝ) ≤ 2 * N := by
        unfold dyadicIoc; rw [Nat.card_Ioc]
        exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
      exact (mul_le_mul hQ_c hN_c (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
    have h1 : (∑ p ∈ Qset ×ˢ dyadicIoc N, ‖Inner₁ p.1 p.2‖) ^ 2 ≤
        (10 * Q * N) * (∑ p ∈ Qset ×ˢ dyadicIoc N, ‖Inner₁ p.1 p.2‖ ^ 2) := by
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs0
      exact hcs0.trans (mul_le_mul_of_nonneg_right hcard_QN (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hsq := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => norm_nonneg _), Real.sqrt_mul (by positivity)] at hsq
    simpa only [Finset.sum_product] using hsq
  have hsq_bd := h5PropZhangExp_zhang_exp2_inner_sq_bound (M := M) ha hCw hweil hQ hR hN hH₁ hT1 hT_unif hlam
  dsimp only at hsq_bd
  have hsqrt_split :
      Real.sqrt (∑ q ∈ Qset, ∑ n₁ ∈ dyadicIoc N, ‖Inner₁ q n₁‖ ^ 2) ≤
        Real.sqrt (1280 * N * (H₁ : ℝ) * T_div ^ 2 / (Q * R)) +
        Real.sqrt (5120 * C_w * (a.natAbs : ℝ) * T_div ^ 4 * N * (H₁ : ℝ) ^ 2 / (Q ^ 2 * R)) +
        Real.sqrt (6400 * C_w * Real.sqrt (a.natAbs : ℝ) * T_div ^ 4 * Real.sqrt Q * R * (H₁ : ℝ) ^ 2 / Q) := by
    refine (Real.sqrt_le_sqrt hsq_bd).trans ?_
    exact h5PropZhangExp_sqrt_add3_le (by positivity) (by positivity) (by positivity)
  have hstep := hE1_le.trans (mul_le_mul_of_nonneg_left
    (hCS.trans (mul_le_mul_of_nonneg_left hsqrt_split (Real.sqrt_nonneg _))) (by positivity))

  have hT3_le : T_div ^ 3 ≤ K_τ ^ 3 * x ^ η := by
    dsimp only [T_div]
    rw [mul_pow, ← Real.rpow_natCast (x ^ (η / 3)) 3, ← Real.rpow_mul hx_pos.le]
    have h1 : η / 3 * ((3 : ℕ) : ℝ) = η := by push_cast; ring
    rw [h1]
  have hT2_le : T_div ^ 2 ≤ K_τ ^ 3 * x ^ η := by
    have h23 : T_div ^ 2 ≤ T_div ^ 3 := by nlinarith only [hT1]
    exact h23.trans hT3_le
  have ha_pow : ∀ p : ℝ, p ≤ 1 + η → (a.natAbs : ℝ) ^ p ≤ (a.natAbs : ℝ) ^ (1 + η) := fun p hp =>
    Real.rpow_le_rpow_of_exponent_le ha1 hp
  have h1_le_a : (1 : ℝ) ≤ (a.natAbs : ℝ) ^ (1 + η) := Real.one_le_rpow ha1 (by positivity)
  have hsq_a : Real.sqrt (a.natAbs : ℝ) ≤ (a.natAbs : ℝ) ^ (1 + η) := by
    rw [Real.sqrt_eq_rpow]; exact ha_pow _ (by linarith only [hη])
  have hq4_a : Real.sqrt (Real.sqrt (a.natAbs : ℝ)) ≤ (a.natAbs : ℝ) ^ (1 + η) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ha_pos.le]
    exact ha_pow _ (by linarith only [hη])
  have hterm1 : (8 * N * T_div / Q) * (Real.sqrt (10 * Q * N) * Real.sqrt (1280 * N * (H₁ : ℝ) * T_div ^ 2 / (Q * R))) ≤
      8 * Real.sqrt 12800 * (a.natAbs : ℝ) ^ (1 + η) * (K_τ ^ 3 * x ^ η) * (N ^ 2 / Q) * Real.sqrt ((H₁ : ℝ) / R) := by
    have heq : (8 * N * T_div / Q) * (Real.sqrt (10 * Q * N) * Real.sqrt (1280 * N * (H₁ : ℝ) * T_div ^ 2 / (Q * R))) =
        8 * Real.sqrt 12800 * T_div ^ 2 * (N ^ 2 / Q) * Real.sqrt ((H₁ : ℝ) / R) := by
      rw [← Real.sqrt_mul (by positivity)]
      have hrad : 10 * Q * N * (1280 * N * (H₁ : ℝ) * T_div ^ 2 / (Q * R)) =
          12800 * (N * T_div) ^ 2 * ((H₁ : ℝ) / R) := by
        field_simp [hQ_pos.ne', hR_pos.ne']; ring
      rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      ring
    rw [heq]
    have hm := mul_le_mul h1_le_a hT2_le (by positivity) (by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hm (show (0 : ℝ) ≤ 8 * Real.sqrt 12800 by positivity)
    have hm3 := mul_le_mul_of_nonneg_right hm2 (show (0 : ℝ) ≤ (N ^ 2 / Q) * Real.sqrt ((H₁ : ℝ) / R) by positivity)
    linarith only [hm3]
  have hterm2 : (8 * N * T_div / Q) * (Real.sqrt (10 * Q * N) *
        Real.sqrt (5120 * C_w * (a.natAbs : ℝ) * T_div ^ 4 * N * (H₁ : ℝ) ^ 2 / (Q ^ 2 * R))) ≤
      8 * Real.sqrt (51200 * C_w) * (a.natAbs : ℝ) ^ (1 + η) * (K_τ ^ 3 * x ^ η) *
        (N ^ 2 / Q) * ((H₁ : ℝ) / Real.sqrt (Q * R)) := by
    have heq : (8 * N * T_div / Q) * (Real.sqrt (10 * Q * N) *
          Real.sqrt (5120 * C_w * (a.natAbs : ℝ) * T_div ^ 4 * N * (H₁ : ℝ) ^ 2 / (Q ^ 2 * R))) =
        8 * Real.sqrt (51200 * C_w) * Real.sqrt (a.natAbs : ℝ) * T_div ^ 3 * (N ^ 2 / Q) *
          ((H₁ : ℝ) / Real.sqrt (Q * R)) := by
      rw [← Real.sqrt_mul (by positivity)]
      have hrad : 10 * Q * N * (5120 * C_w * (a.natAbs : ℝ) * T_div ^ 4 * N * (H₁ : ℝ) ^ 2 / (Q ^ 2 * R)) =
          (51200 * C_w) * (a.natAbs : ℝ) * (T_div ^ 2 * N * (H₁ : ℝ)) ^ 2 / (Q * R) := by
        field_simp [hQ_pos.ne', hR_pos.ne']; ring
      rw [hrad, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
      ring
    rw [heq]
    have hm := mul_le_mul hsq_a hT3_le (by positivity) (by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hm (show (0 : ℝ) ≤ 8 * Real.sqrt (51200 * C_w) by positivity)
    have hm3 := mul_le_mul_of_nonneg_right hm2 (show (0 : ℝ) ≤ (N ^ 2 / Q) * ((H₁ : ℝ) / Real.sqrt (Q * R)) by positivity)
    linarith only [hm3]
  have hterm3 : (8 * N * T_div / Q) * (Real.sqrt (10 * Q * N) *
        Real.sqrt (6400 * C_w * Real.sqrt (a.natAbs : ℝ) * T_div ^ 4 * Real.sqrt Q * R * (H₁ : ℝ) ^ 2 / Q)) ≤
      8 * Real.sqrt (64000 * C_w) * (a.natAbs : ℝ) ^ (1 + η) * (K_τ ^ 3 * x ^ η) *
        (N ^ 2 / Q) * (Q ^ ((1 : ℝ) / 4) * R ^ ((1 : ℝ) / 2) * (H₁ : ℝ) / Real.sqrt N) := by
    have heq : (8 * N * T_div / Q) * (Real.sqrt (10 * Q * N) *
          Real.sqrt (6400 * C_w * Real.sqrt (a.natAbs : ℝ) * T_div ^ 4 * Real.sqrt Q * R * (H₁ : ℝ) ^ 2 / Q)) =
        8 * Real.sqrt (64000 * C_w) * Real.sqrt (Real.sqrt (a.natAbs : ℝ)) * T_div ^ 3 *
          (N ^ 2 / Q) * (Q ^ ((1 : ℝ) / 4) * R ^ ((1 : ℝ) / 2) * (H₁ : ℝ) / Real.sqrt N) := by
      rw [← Real.sqrt_mul (by positivity)]
      have hrad : 10 * Q * N * (6400 * C_w * Real.sqrt (a.natAbs : ℝ) * T_div ^ 4 * Real.sqrt Q * R * (H₁ : ℝ) ^ 2 / Q) =
          (64000 * C_w) * Real.sqrt (a.natAbs : ℝ) * Real.sqrt Q * R * N * (T_div ^ 2 * (H₁ : ℝ)) ^ 2 := by
        field_simp [hQ_pos.ne']; ring
      rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      have hQ14 : Real.sqrt (Real.sqrt Q) = Q ^ ((1 : ℝ) / 4) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hQ_pos.le]; congr 1; norm_num
      have hR12 : Real.sqrt R = R ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow R
      have hNsq : N * Real.sqrt N = N ^ 2 / Real.sqrt N := by
        rw [eq_div_iff (Real.sqrt_pos.mpr hN_pos).ne', mul_assoc, Real.mul_self_sqrt hN_pos.le, sq]
      rw [hQ14, hR12]
      calc 8 * N * T_div / Q *
            (Real.sqrt (64000 * C_w) * Real.sqrt (Real.sqrt (a.natAbs : ℝ)) * Q ^ ((1 : ℝ) / 4) *
              R ^ ((1 : ℝ) / 2) * Real.sqrt N * (T_div ^ 2 * (H₁ : ℝ)))
          = 8 * Real.sqrt (64000 * C_w) * Real.sqrt (Real.sqrt (a.natAbs : ℝ)) * T_div ^ 3 *
              (N * Real.sqrt N) / Q * (Q ^ ((1 : ℝ) / 4) * R ^ ((1 : ℝ) / 2) * (H₁ : ℝ)) := by ring
        _ = 8 * Real.sqrt (64000 * C_w) * Real.sqrt (Real.sqrt (a.natAbs : ℝ)) * T_div ^ 3 *
              (N ^ 2 / Real.sqrt N) / Q * (Q ^ ((1 : ℝ) / 4) * R ^ ((1 : ℝ) / 2) * (H₁ : ℝ)) := by rw [hNsq]
        _ = _ := by ring
    rw [heq]
    have hm := mul_le_mul hq4_a hT3_le (by positivity) (by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hm (show (0 : ℝ) ≤ 8 * Real.sqrt (64000 * C_w) by positivity)
    have hm3 := mul_le_mul_of_nonneg_right hm2
      (show (0 : ℝ) ≤ (N ^ 2 / Q) * (Q ^ ((1 : ℝ) / 4) * R ^ ((1 : ℝ) / 2) * (H₁ : ℝ) / Real.sqrt N) by positivity)
    linarith only [hm3]
  refine hstep.trans ?_
  have hdist : (8 * N * T_div / Q) * (Real.sqrt (10 * Q * N) *
        (Real.sqrt (1280 * N * (H₁ : ℝ) * T_div ^ 2 / (Q * R)) +
         Real.sqrt (5120 * C_w * (a.natAbs : ℝ) * T_div ^ 4 * N * (H₁ : ℝ) ^ 2 / (Q ^ 2 * R)) +
         Real.sqrt (6400 * C_w * Real.sqrt (a.natAbs : ℝ) * T_div ^ 4 * Real.sqrt Q * R * (H₁ : ℝ) ^ 2 / Q))) =
      (8 * N * T_div / Q) * (Real.sqrt (10 * Q * N) * Real.sqrt (1280 * N * (H₁ : ℝ) * T_div ^ 2 / (Q * R))) +
      (8 * N * T_div / Q) * (Real.sqrt (10 * Q * N) * Real.sqrt (5120 * C_w * (a.natAbs : ℝ) * T_div ^ 4 * N * (H₁ : ℝ) ^ 2 / (Q ^ 2 * R))) +
      (8 * N * T_div / Q) * (Real.sqrt (10 * Q * N) * Real.sqrt (6400 * C_w * Real.sqrt (a.natAbs : ℝ) * T_div ^ 4 * Real.sqrt Q * R * (H₁ : ℝ) ^ 2 / Q)) := by
    ring
  rw [hdist]
  have htot := add_le_add (add_le_add hterm1 hterm2) hterm3
  have ha_x_nn : 0 ≤ (a.natAbs : ℝ) ^ (1 + η) * (K_τ ^ 3 * x ^ η) * (N ^ 2 / Q) := by positivity
  have hle1 : 8 * Real.sqrt 12800 ≤ 8 * (Real.sqrt 12800 + Real.sqrt (51200 * C_w) + Real.sqrt (64000 * C_w)) := by
    have : 0 ≤ Real.sqrt (51200 * C_w) + Real.sqrt (64000 * C_w) := by positivity
    linarith only [this]
  have hle2 : 8 * Real.sqrt (51200 * C_w) ≤ 8 * (Real.sqrt 12800 + Real.sqrt (51200 * C_w) + Real.sqrt (64000 * C_w)) := by
    have : 0 ≤ Real.sqrt 12800 + Real.sqrt (64000 * C_w) := by positivity
    linarith only [this]
  have hle3 : 8 * Real.sqrt (64000 * C_w) ≤ 8 * (Real.sqrt 12800 + Real.sqrt (51200 * C_w) + Real.sqrt (64000 * C_w)) := by
    have : 0 ≤ Real.sqrt 12800 + Real.sqrt (51200 * C_w) := by positivity
    linarith only [this]
  refine htot.trans ?_
  have hs1 := mul_le_mul_of_nonneg_right hle1 (show (0 : ℝ) ≤ (a.natAbs : ℝ) ^ (1 + η) * (K_τ ^ 3 * x ^ η) * (N ^ 2 / Q) * Real.sqrt ((H₁ : ℝ) / R) by positivity)
  have hs2 := mul_le_mul_of_nonneg_right hle2 (show (0 : ℝ) ≤ (a.natAbs : ℝ) ^ (1 + η) * (K_τ ^ 3 * x ^ η) * (N ^ 2 / Q) * ((H₁ : ℝ) / Real.sqrt (Q * R)) by positivity)
  have hs3 := mul_le_mul_of_nonneg_right hle3 (show (0 : ℝ) ≤ (a.natAbs : ℝ) ^ (1 + η) * (K_τ ^ 3 * x ^ η) * (N ^ 2 / Q) * (Q ^ ((1 : ℝ) / 4) * R ^ ((1 : ℝ) / 2) * (H₁ : ℝ) / Real.sqrt N) by positivity)
  dsimp only [C_z2]
  linarith only [hs1, hs2, hs3]



lemma h5PropZhangExp_gcd_mul_of_coprime_eq {h u₁ u₂ : ℕ} (hcop : Nat.Coprime u₁ u₂) :
    Nat.gcd h u₁ * Nat.gcd h u₂ = Nat.gcd h (u₁ * u₂) := by
  have hd1 : Nat.gcd h u₁ * Nat.gcd h u₂ ∣ Nat.gcd h (u₁ * u₂) := by
    refine Nat.dvd_gcd ?_ (Nat.mul_dvd_mul (Nat.gcd_dvd_right h u₁) (Nat.gcd_dvd_right h u₂))
    have hc : Nat.Coprime (Nat.gcd h u₁) (Nat.gcd h u₂) :=
      (hcop.coprime_dvd_left (Nat.gcd_dvd_right h u₁)).coprime_dvd_right (Nat.gcd_dvd_right h u₂)
    exact hc.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left h u₁) (Nat.gcd_dvd_left h u₂)
  have hd2 : Nat.gcd h (u₁ * u₂) ∣ Nat.gcd h u₁ * Nat.gcd h u₂ := by
    by_cases hh : h = 0
    · subst hh; simp
    by_cases hu1 : u₁ = 0
    · subst hu1; simp
    by_cases hu2 : u₂ = 0
    · subst hu2; simp
    have h2 : Nat.gcd h u₁ * Nat.gcd h u₂ = Nat.gcd (Nat.gcd (h * h) (u₁ * h)) (Nat.gcd (h * u₂) (u₁ * u₂)) := by
      rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_right, ← Nat.gcd_mul_right]
    rw [h2]
    refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.dvd_gcd ?_ (Nat.gcd_dvd_right h (u₁ * u₂)))
    · exact (Nat.gcd_dvd_left h (u₁ * u₂)).trans (dvd_mul_right h h)
    · exact (Nat.gcd_dvd_left h (u₁ * u₂)).trans (dvd_mul_left h u₁)
    · exact (Nat.gcd_dvd_left h (u₁ * u₂)).trans (dvd_mul_right h u₂)
  exact Nat.dvd_antisymm hd1 hd2

lemma h5PropZhangExp_sum_gcd_sq_pairs_dyadic_le {R : ℝ} (hR : (1 : ℝ) / 2 ≤ R) :
    (∑ r₁ ∈ dyadicIoc R, ∑ r₂ ∈ dyadicIoc R, (Nat.gcd r₁ r₂ : ℝ) ^ 2) ≤ 32 * R ^ 3 := by
  have hR_pos : 0 < R := by linarith only [hR]
  have hle : (∑ r₁ ∈ dyadicIoc R, ∑ r₂ ∈ dyadicIoc R, (Nat.gcd r₁ r₂ : ℝ) ^ 2) ≤
      (4 * R ^ 2) * ∑ r₁ ∈ dyadicIoc R, ∑ r₂ ∈ dyadicIoc R,
        ((Nat.gcd r₁ r₂ : ℝ) ^ 2 / ((r₁ : ℝ) * (r₂ : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r₁ hr₁ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r₂ hr₂ => ?_
    have hr₁1 : 1 ≤ r₁ := by have := (Finset.mem_Ioc.mp hr₁).1; omega
    have hr₂1 : 1 ≤ r₂ := by have := (Finset.mem_Ioc.mp hr₂).1; omega
    have hr₁_le : (r₁ : ℝ) ≤ 2 * R := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hr₁).2).trans (Nat.floor_le (by positivity))
    have hr₂_le : (r₂ : ℝ) ≤ 2 * R := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hr₂).2).trans (Nat.floor_le (by positivity))
    have hprod_pos : (0 : ℝ) < (r₁ : ℝ) * (r₂ : ℝ) := by positivity
    have hprod_le : (r₁ : ℝ) * (r₂ : ℝ) ≤ 4 * R ^ 2 := by
      have := mul_le_mul hr₁_le hr₂_le (Nat.cast_nonneg _) (by positivity)
      linarith only [this, show 2 * R * (2 * R) = 4 * R ^ 2 by ring]
    rw [mul_div_assoc', le_div_iff₀ hprod_pos]
    exact (mul_le_mul_of_nonneg_left hprod_le (sq_nonneg _)).trans_eq (by ring)
  exact hle.trans ((mul_le_mul_of_nonneg_left (h5PropZhangExp_sum_gcd_sq_div_pairs_dyadic_le hR) (by positivity)).trans_eq (by ring))

lemma h5PropZhangExp_zhang_exp1_outer_card {a : ℤ} {Q N Δ : ℝ}
    (hQ : (1 : ℝ) / 2 ≤ Q) (hN : 1 ≤ N) (hΔ : 0 < Δ) :
    let Qset := (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q : ℕ => Nat.Coprime q a.natAbs ∧ Q / 2 < (q : ℝ))
    let Oset := (Qset ×ˢ (dyadicIoc N ×ˢ dyadicIoc N)).filter
      (fun t => Nat.Coprime t.2.1 t.2.2 ∧ (t.1 : ℤ) ∣ ((t.2.1 : ℤ) - (t.2.2 : ℤ)) ∧ Δ ≤ |(t.2.1 : ℝ) - (t.2.2 : ℝ)|)
    (Oset.card : ℝ) ≤ 40 * N ^ 2 := by
  dsimp only
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hN_pos : 0 < N := by linarith only [hN]
  set Qset := (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q : ℕ => Nat.Coprime q a.natAbs ∧ Q / 2 < (q : ℝ))
  set Oset := (Qset ×ˢ (dyadicIoc N ×ˢ dyadicIoc N)).filter
    (fun t => Nat.Coprime t.2.1 t.2.2 ∧ (t.1 : ℤ) ∣ ((t.2.1 : ℤ) - (t.2.2 : ℤ)) ∧ Δ ≤ |(t.2.1 : ℝ) - (t.2.2 : ℝ)|)
  have hfib_eq : (Oset.card : ℝ) = ∑ q ∈ Qset, ∑ n₁ ∈ dyadicIoc N,
      (((dyadicIoc N).filter (fun n₂ => Nat.Coprime n₁ n₂ ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
        Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|)).card : ℝ) := by
    have hnat : Oset.card = ∑ q ∈ Qset, ∑ n₁ ∈ dyadicIoc N,
        ((dyadicIoc N).filter (fun n₂ => Nat.Coprime n₁ n₂ ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
          Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|)).card := by
      have h1 : Oset.card = ∑ t ∈ Qset ×ˢ (dyadicIoc N ×ˢ dyadicIoc N),
          if Nat.Coprime t.2.1 t.2.2 ∧ (t.1 : ℤ) ∣ ((t.2.1 : ℤ) - (t.2.2 : ℤ)) ∧ Δ ≤ |(t.2.1 : ℝ) - (t.2.2 : ℝ)|
          then 1 else 0 := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [h1, Finset.sum_product]
      apply Finset.sum_congr rfl; intro q _
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl; intro n₁ _
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact_mod_cast hnat
  have hfib_le : ∀ q ∈ Qset, ∀ n₁ ∈ dyadicIoc N,
      (((dyadicIoc N).filter (fun n₂ => Nat.Coprime n₁ n₂ ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
        Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|)).card : ℝ) ≤ 4 * N / Q := by
    intro q hq n₁ hn₁
    have hq_gt : Q / 2 < (q : ℝ) := (Finset.mem_filter.mp hq).2.2
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have hn₁_gt : N < (n₁ : ℝ) := by
      have h1 : (⌊N⌋₊ : ℝ) + 1 ≤ (n₁ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn₁).1
      linarith [Nat.lt_floor_add_one N]
    have hn₁_le : (n₁ : ℝ) ≤ 2 * N := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn₁).2).trans (Nat.floor_le (by positivity))
    set K : ℕ := ⌊2 * N / Q⌋₊
    set F := (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₁ n₂ ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
      Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|)
    have hto : ∀ n₂ ∈ F, ((n₁ : ℤ) - (n₂ : ℤ)) / (q : ℤ) ∈ (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0 := by
      intro n₂ hn₂
      obtain ⟨hn₂_dy, _, hdvd, hgap⟩ := Finset.mem_filter.mp hn₂
      have hn₂_gt : N < (n₂ : ℝ) := by
        have h1 : (⌊N⌋₊ : ℝ) + 1 ≤ (n₂ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn₂_dy).1
        linarith [Nat.lt_floor_add_one N]
      have hn₂_le : (n₂ : ℝ) ≤ 2 * N := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn₂_dy).2).trans (Nat.floor_le (by positivity))
      obtain ⟨k, hk⟩ := hdvd
      have hk_eq : ((n₁ : ℤ) - (n₂ : ℤ)) / (q : ℤ) = k := by
        rw [hk, Int.mul_ediv_cancel_left k (by exact_mod_cast (by omega : q ≠ 0))]
      rw [hk_eq]
      have hk_ne : k ≠ 0 := by
        intro hk0; subst hk0; rw [mul_zero] at hk
        have heq : (n₁ : ℝ) - (n₂ : ℝ) = 0 := by exact_mod_cast hk
        rw [heq, abs_zero] at hgap; linarith only [hΔ, hgap]
      have hdiff_lt : |(n₁ : ℝ) - (n₂ : ℝ)| < N := by
        rw [abs_lt]; constructor <;> linarith only [hn₁_gt, hn₁_le, hn₂_gt, hn₂_le]
      have hkR : |(k : ℝ)| * (q : ℝ) = |(n₁ : ℝ) - (n₂ : ℝ)| := by
        have h1 : (n₁ : ℝ) - (n₂ : ℝ) = (q : ℝ) * (k : ℝ) := by exact_mod_cast hk
        rw [h1, abs_mul, abs_of_pos (by exact_mod_cast hq1 : (0 : ℝ) < (q : ℝ)), mul_comm]
      have hk_lt : (k.natAbs : ℝ) < 2 * N / Q := by
        have habs : (k.natAbs : ℝ) = |(k : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
        rw [habs, lt_div_iff₀ hQ_pos]
        have h1 : |(k : ℝ)| * (Q / 2) ≤ |(k : ℝ)| * (q : ℝ) := mul_le_mul_of_nonneg_left hq_gt.le (abs_nonneg _)
        linarith only [h1, hkR, hdiff_lt]
      have hk_le_K : k.natAbs ≤ K := Nat.le_floor hk_lt.le
      refine Finset.mem_erase.mpr ⟨hk_ne, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩ <;> omega
    have hinj : Set.InjOn (fun n₂ : ℕ => ((n₁ : ℤ) - (n₂ : ℤ)) / (q : ℤ)) F := by
      intro x hx y hy hxy
      obtain ⟨_, _, hdx, _⟩ := Finset.mem_filter.mp hx
      obtain ⟨_, _, hdy, _⟩ := Finset.mem_filter.mp hy
      have hx_eq := Int.mul_ediv_cancel' hdx
      have hy_eq := Int.mul_ediv_cancel' hdy
      dsimp only at hxy
      have hsub : (n₁ : ℤ) - (x : ℤ) = (n₁ : ℤ) - (y : ℤ) := by rw [← hx_eq, ← hy_eq, hxy]
      omega
    have hcard_le : F.card ≤ ((Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0).card :=
      Finset.card_le_card_of_injOn _ hto hinj
    have hcard_K : (((Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0).card : ℝ) ≤ 2 * (K : ℝ) := by
      have h0 : (0 : ℤ) ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [Finset.card_erase_of_mem h0, Int.card_Icc]
      have hnat : ((K : ℤ) + 1 - -(K : ℤ)).toNat - 1 = 2 * K := by omega
      rw [hnat]; push_cast; rfl
    have hK_le : (K : ℝ) ≤ 2 * N / Q := Nat.floor_le (by positivity)
    have h2K_le : 2 * (K : ℝ) ≤ 4 * N / Q :=
      (mul_le_mul_of_nonneg_left hK_le (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
    exact (Nat.cast_le.mpr hcard_le).trans (hcard_K.trans h2K_le)
  have hQ_card : (Qset.card : ℝ) ≤ 5 * Q := by
    have h1 : (Qset.card : ℝ) ≤ ((Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : ((Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).card : ℝ) ≤ 3 * Q + 1 := by
      simp; linarith only [Nat.floor_le (by positivity : (0 : ℝ) ≤ 3 * Q)]
    linarith only [h1, h2, hQ]
  have hN_card : ((dyadicIoc N).card : ℝ) ≤ 2 * N := by
    unfold dyadicIoc; rw [Nat.card_Ioc]
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
  rw [hfib_eq]
  calc ∑ q ∈ Qset, ∑ n₁ ∈ dyadicIoc N, (((dyadicIoc N).filter _).card : ℝ)
      ≤ ∑ _q ∈ Qset, ∑ _n₁ ∈ dyadicIoc N, (4 * N / Q) :=
        Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun n₁ hn₁ => hfib_le q hq n₁ hn₁
    _ = (Qset.card : ℝ) * (((dyadicIoc N).card : ℝ) * (4 * N / Q)) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (5 * Q) * ((2 * N) * (4 * N / Q)) :=
        mul_le_mul hQ_card (mul_le_mul_of_nonneg_right hN_card (by positivity)) (by positivity) (by positivity)
    _ = 40 * N ^ 2 := by field_simp [hQ_pos.ne']; ring

noncomputable def h5PropZhangExp_zhangE2DoubleSum (a : ℤ) (N : ℝ) (N_cut q : ℕ)
    (p : ((ℕ × ℕ) × ℤ) × ((ℕ × ℕ) × ℤ)) : ℂ :=
  let r₁ := p.1.1.1; let r₂ := p.1.1.2; let h := p.1.2
  let r₁' := p.2.1.1; let r₂' := p.2.1.2; let h' := p.2.2
  let g₁ := Nat.gcd r₁ r₁'; let u₁ := r₁ / g₁; let u₁' := r₁' / g₁
  let M₁ := q * g₁ * u₁ * u₁'
  let g₂ := Nat.gcd r₂ r₂'; let u₂ := r₂ / g₂; let u₂' := r₂' / g₂
  let M₂ := g₂ * u₂ * u₂'
  let b₁ : ℤ := a * (h * (u₁' : ℤ) * (((r₂ : ZMod (q * r₁))⁻¹).val : ℤ) -
      h' * (u₁ : ℤ) * (((r₂' : ZMod (q * r₁'))⁻¹).val : ℤ))
  let b₂ : ℤ := a * (h * (u₂' : ℤ) * ((((q * r₁ : ℕ) : ZMod r₂)⁻¹).val : ℤ) -
      h' * (u₂ : ℤ) * ((((q * r₁' : ℕ) : ZMod r₂')⁻¹).val : ℤ))
  ∑ n₁ ∈ (Finset.Icc 1 N_cut).filter (fun n₁ : ℕ => Nat.Coprime n₁ M₁),
    SwitchSqrt.bumpC ((n₁ : ℝ) / N) *
      SwitchSqrt.eC (((b₁ : ℝ) * ((((n₁ : ZMod M₁)⁻¹).val : ℕ) : ℝ)) / (M₁ : ℝ)) *
    ∑ n₂ ∈ (Finset.Icc 1 N_cut).filter (fun n₂ : ℕ => Nat.Coprime n₂ M₂ ∧ (q : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ))),
      SwitchSqrt.bumpC ((n₂ : ℝ) / N) *
        SwitchSqrt.eC (((b₂ : ℝ) * ((((n₂ : ZMod M₂)⁻¹).val : ℕ) : ℝ)) / (M₂ : ℝ))

lemma h5PropZhangExp_zhang_exp1_per_q_expand {a : ℤ} {Q R M N : ℝ} {H₂ : ℕ} {lam : ℕ → ℕ → ℂ}
    (hQ : (1 : ℝ) / 2 ≤ Q) (hR : (1 : ℝ) / 2 ≤ R) (hN : 1 ≤ N)
    (hlam : ∀ q r : ℕ, 1 ≤ q → 1 ≤ r → ‖lam q r‖ ≤ 1)
    {q : ℕ} (hq1 : 1 ≤ q) (hq_gt : Q / 2 < (q : ℝ)) :
    let Rset := (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs)
    let Hset := (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0
    let RRset := (Rset ×ˢ Rset).filter (fun rr => Nat.Coprime rr.1 rr.2)
    let Tset := RRset ×ˢ Hset
    let N_cut : ℕ := ⌊3 * N⌋₊ + 1
    let Inner₂ (n₁ n₂ : ℕ) : ℂ :=
      ∑ rr ∈ RRset,
        if Nat.Coprime rr.2 q ∧ Nat.Coprime n₁ (q * rr.1) ∧ Nat.Coprime n₂ (q * rr.2) then
          (lam q rr.1 * starRingEnd ℂ (lam q rr.2) / ((q * rr.1 * rr.2 : ℕ) : ℂ)) *
          ∑ h ∈ Hset, SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * rr.1 * rr.2 : ℕ) : ℝ)) *
            SwitchSqrt.eC (
              ((a : ℝ) * (h : ℝ) * ((((n₁ * rr.2 : ℕ) : ZMod (q * rr.1))⁻¹).val : ℝ)) / ((q * rr.1 : ℕ) : ℝ) +
              ((a : ℝ) * (h : ℝ) * ((((n₂ * q * rr.1 : ℕ) : ZMod rr.2)⁻¹).val : ℝ)) / (rr.2 : ℝ))
        else 0
    (∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))),
        ‖Inner₂ n₁ n₂‖ ^ 2) ≤
      (16 / (Q ^ 2 * R ^ 4)) * ∑ p ∈ Tset ×ˢ Tset,
        if Nat.Coprime p.1.1.2 q ∧ Nat.Coprime p.2.1.2 q then
          ‖h5PropZhangExp_zhangE2DoubleSum a N N_cut q p‖
        else 0 := by
  dsimp only
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hR_pos : 0 < R := by linarith only [hR]
  have hN_pos : 0 < N := by linarith only [hN]
  set Rset := (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs)
  set Hset := (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0
  set RRset := (Rset ×ˢ Rset).filter (fun rr => Nat.Coprime rr.1 rr.2)
  set Tset := RRset ×ˢ Hset
  set N_cut : ℕ := ⌊3 * N⌋₊ + 1
  let coeff₂ (t : (ℕ × ℕ) × ℤ) : ℂ :=
    (lam q t.1.1 * starRingEnd ℂ (lam q t.1.2) / ((q * t.1.1 * t.1.2 : ℕ) : ℂ)) *
      SwitchSqrt.bumpHat ((t.2 : ℝ) * M / ((q * t.1.1 * t.1.2 : ℕ) : ℝ))
  let ph₂ (t : (ℕ × ℕ) × ℤ) (n₁ n₂ : ℕ) : ℂ :=
    SwitchSqrt.eC (
      ((a : ℝ) * (t.2 : ℝ) * ((((n₁ * t.1.2 : ℕ) : ZMod (q * t.1.1))⁻¹).val : ℝ)) / ((q * t.1.1 : ℕ) : ℝ) +
      ((a : ℝ) * (t.2 : ℝ) * ((((n₂ * q * t.1.1 : ℕ) : ZMod t.1.2)⁻¹).val : ℝ)) / (t.1.2 : ℝ))
  let cond₂ (t : (ℕ × ℕ) × ℤ) (n₁ n₂ : ℕ) : Prop :=
    Nat.Coprime t.1.2 q ∧ Nat.Coprime n₁ (q * t.1.1) ∧ Nat.Coprime n₂ (q * t.1.2)
  let InnerT (n₁ n₂ : ℕ) : ℂ :=
    ∑ t ∈ Tset, if cond₂ t n₁ n₂ then coeff₂ t * ph₂ t n₁ n₂ else 0
  have hInner_eq : ∀ n₁ n₂ : ℕ,
      (∑ rr ∈ RRset,
        if Nat.Coprime rr.2 q ∧ Nat.Coprime n₁ (q * rr.1) ∧ Nat.Coprime n₂ (q * rr.2) then
          (lam q rr.1 * starRingEnd ℂ (lam q rr.2) / ((q * rr.1 * rr.2 : ℕ) : ℂ)) *
          ∑ h ∈ Hset, SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * rr.1 * rr.2 : ℕ) : ℝ)) *
            SwitchSqrt.eC (
              ((a : ℝ) * (h : ℝ) * ((((n₁ * rr.2 : ℕ) : ZMod (q * rr.1))⁻¹).val : ℝ)) / ((q * rr.1 : ℕ) : ℝ) +
              ((a : ℝ) * (h : ℝ) * ((((n₂ * q * rr.1 : ℕ) : ZMod rr.2)⁻¹).val : ℝ)) / (rr.2 : ℝ))
        else 0) = InnerT n₁ n₂ := by
    intro n₁ n₂
    dsimp only [InnerT, Tset]
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl; intro rr _
    by_cases hc : Nat.Coprime rr.2 q ∧ Nat.Coprime n₁ (q * rr.1) ∧ Nat.Coprime n₂ (q * rr.2)
    · rw [ite_eq_left hc, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro h _
      dsimp only [cond₂, coeff₂, ph₂]
      rw [ite_eq_left hc]; ring
    · rw [ite_eq_right hc]
      symm; apply Finset.sum_eq_zero; intro h _
      exact ite_eq_right hc
  simp_rw [hInner_eq]

  have hsub_N : dyadicIoc N ⊆ Finset.Icc 1 N_cut := by
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hn
    have hle : n ≤ ⌊3 * N⌋₊ := h2.trans (Nat.floor_mono (by linarith only [hN]))
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hbump_one : ∀ n ∈ dyadicIoc N, SwitchSqrt.bumpFun ((n : ℝ) / N) = 1 := fun n hn => by
    apply SwitchSqrt.bumpFun_eq_one
    · rw [one_le_div hN_pos]
      have : (⌊N⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).1
      linarith [Nat.lt_floor_add_one N]
    · rw [div_le_iff₀ hN_pos]
      exact (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).2).trans (Nat.floor_le (by positivity))
  have hstep1 :
      (∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))),
          ‖InnerT n₁ n₂‖ ^ 2) ≤
      ∑ n₁ ∈ Finset.Icc 1 N_cut,
        ∑ n₂ ∈ (Finset.Icc 1 N_cut).filter (fun n₂ : ℕ => (q : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ))),
          SwitchSqrt.bumpFun ((n₁ : ℝ) / N) * SwitchSqrt.bumpFun ((n₂ : ℝ) / N) * ‖InnerT n₁ n₂‖ ^ 2 := by
    refine (Finset.sum_le_sum fun n₁ hn₁ => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_N fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (SwitchSqrt.bumpFun_nonneg _) (SwitchSqrt.bumpFun_nonneg _)) (sq_nonneg _))
    have hsub2 : (dyadicIoc N).filter (fun n₂ : ℕ => (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))) ⊆
        (Finset.Icc 1 N_cut).filter (fun n₂ : ℕ => (q : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ))) := by
      intro n₂ hn₂
      obtain ⟨hdy, hdvd⟩ := Finset.mem_filter.mp hn₂
      exact Finset.mem_filter.mpr ⟨hsub_N hdy, dvd_sub_comm.mp hdvd⟩
    refine (Finset.sum_le_sum fun n₂ hn₂ => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ =>
        mul_nonneg (mul_nonneg (SwitchSqrt.bumpFun_nonneg _) (SwitchSqrt.bumpFun_nonneg _)) (sq_nonneg _))
    rw [hbump_one n₁ hn₁, hbump_one n₂ (Finset.mem_filter.mp hn₂).1, mul_one, one_mul]

  have hexp_C :
      ((∑ n₁ ∈ Finset.Icc 1 N_cut,
          ∑ n₂ ∈ (Finset.Icc 1 N_cut).filter (fun n₂ : ℕ => (q : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ))),
            SwitchSqrt.bumpFun ((n₁ : ℝ) / N) * SwitchSqrt.bumpFun ((n₂ : ℝ) / N) * ‖InnerT n₁ n₂‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ Tset ×ˢ Tset,
        if Nat.Coprime p.1.1.2 q ∧ Nat.Coprime p.2.1.2 q then
          coeff₂ p.1 * starRingEnd ℂ (coeff₂ p.2) * h5PropZhangExp_zhangE2DoubleSum a N N_cut q p
        else 0 := by
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
    have hpt : ∀ n₁ ∈ Finset.Icc 1 N_cut,
        ∀ n₂ ∈ (Finset.Icc 1 N_cut).filter (fun n₂ : ℕ => (q : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ))),
        ((SwitchSqrt.bumpFun ((n₁ : ℝ) / N) : ℝ) : ℂ) * ((SwitchSqrt.bumpFun ((n₂ : ℝ) / N) : ℝ) : ℂ) *
          ((‖InnerT n₁ n₂‖ : ℂ) ^ 2) =
        ∑ p ∈ Tset ×ˢ Tset,
          if cond₂ p.1 n₁ n₂ ∧ cond₂ p.2 n₁ n₂ then
            coeff₂ p.1 * starRingEnd ℂ (coeff₂ p.2) *
              (SwitchSqrt.bumpC ((n₁ : ℝ) / N) * SwitchSqrt.bumpC ((n₂ : ℝ) / N) *
                (ph₂ p.1 n₁ n₂ * starRingEnd ℂ (ph₂ p.2 n₁ n₂)))
          else 0 := by
      intro n₁ _ n₂ _
      have hsq : ((‖InnerT n₁ n₂‖ : ℂ) ^ 2) = InnerT n₁ n₂ * starRingEnd ℂ (InnerT n₁ n₂) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hsq]
      dsimp only [InnerT]
      rw [map_sum, Finset.sum_mul, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_product]
      apply Finset.sum_congr rfl; intro t₁ _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro t₂ _
      dsimp only [SwitchSqrt.bumpC]
      by_cases h1 : cond₂ t₁ n₁ n₂ <;> by_cases h2 : cond₂ t₂ n₁ n₂
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩, map_mul]; ring
      · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h => h2 h.2), map_zero, mul_zero, mul_zero]
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (fun h => h1 h.1), zero_mul, mul_zero]
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (fun h => h1 h.1), zero_mul, mul_zero]
    have hsw1 : (∑ n₁ ∈ Finset.Icc 1 N_cut,
          ∑ n₂ ∈ (Finset.Icc 1 N_cut).filter (fun n₂ : ℕ => (q : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ))),
            ((SwitchSqrt.bumpFun ((n₁ : ℝ) / N) : ℝ) : ℂ) * ((SwitchSqrt.bumpFun ((n₂ : ℝ) / N) : ℝ) : ℂ) *
              ((‖InnerT n₁ n₂‖ : ℂ) ^ 2)) =
        ∑ p ∈ Tset ×ˢ Tset, ∑ n₁ ∈ Finset.Icc 1 N_cut,
          ∑ n₂ ∈ (Finset.Icc 1 N_cut).filter (fun n₂ : ℕ => (q : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ))),
            if cond₂ p.1 n₁ n₂ ∧ cond₂ p.2 n₁ n₂ then
              coeff₂ p.1 * starRingEnd ℂ (coeff₂ p.2) *
                (SwitchSqrt.bumpC ((n₁ : ℝ) / N) * SwitchSqrt.bumpC ((n₂ : ℝ) / N) *
                  (ph₂ p.1 n₁ n₂ * starRingEnd ℂ (ph₂ p.2 n₁ n₂)))
            else 0 := by
      calc _ = ∑ n₁ ∈ Finset.Icc 1 N_cut,
            ∑ n₂ ∈ (Finset.Icc 1 N_cut).filter (fun n₂ : ℕ => (q : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ))),
              ∑ p ∈ Tset ×ˢ Tset,
                if cond₂ p.1 n₁ n₂ ∧ cond₂ p.2 n₁ n₂ then
                  coeff₂ p.1 * starRingEnd ℂ (coeff₂ p.2) *
                    (SwitchSqrt.bumpC ((n₁ : ℝ) / N) * SwitchSqrt.bumpC ((n₂ : ℝ) / N) *
                      (ph₂ p.1 n₁ n₂ * starRingEnd ℂ (ph₂ p.2 n₁ n₂)))
                else 0 := Finset.sum_congr rfl fun n₁ hn₁ => Finset.sum_congr rfl fun n₂ hn₂ => hpt n₁ hn₁ n₂ hn₂
        _ = ∑ n₁ ∈ Finset.Icc 1 N_cut, ∑ p ∈ Tset ×ˢ Tset,
              ∑ n₂ ∈ (Finset.Icc 1 N_cut).filter (fun n₂ : ℕ => (q : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ))), _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hsw1]
    apply Finset.sum_congr rfl; intro p hp
    by_cases hcq : Nat.Coprime p.1.1.2 q ∧ Nat.Coprime p.2.1.2 q
    · rw [ite_eq_left hcq]
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      obtain ⟨hrr1, _⟩ := Finset.mem_product.mp hp1
      obtain ⟨hrr2, _⟩ := Finset.mem_product.mp hp2
      obtain ⟨hr12_1, hcop12_1⟩ := Finset.mem_filter.mp hrr1
      obtain ⟨hr12_2, hcop12_2⟩ := Finset.mem_filter.mp hrr2
      obtain ⟨hr₁, hr₂⟩ := Finset.mem_product.mp hr12_1
      obtain ⟨hr₁', hr₂'⟩ := Finset.mem_product.mp hr12_2
      have hr₁1 : 1 ≤ p.1.1.1 := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr₁).1).1; omega
      have hr₂1 : 1 ≤ p.1.1.2 := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr₂).1).1; omega
      have hr₁'1 : 1 ≤ p.2.1.1 := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr₁').1).1; omega
      have hr₂'1 : 1 ≤ p.2.1.2 := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr₂').1).1; omega
      set g₁ := Nat.gcd p.1.1.1 p.2.1.1
      set u₁ := p.1.1.1 / g₁
      set u₁' := p.2.1.1 / g₁
      set M₁ := q * g₁ * u₁ * u₁'
      set g₂ := Nat.gcd p.1.1.2 p.2.1.2
      set u₂ := p.1.1.2 / g₂
      set u₂' := p.2.1.2 / g₂
      set M₂ := g₂ * u₂ * u₂'
      have hg₁1 : 1 ≤ g₁ := Nat.gcd_pos_of_pos_left _ hr₁1
      have hg₂1 : 1 ≤ g₂ := Nat.gcd_pos_of_pos_left _ hr₂1
      have hr1_eq : p.1.1.1 = g₁ * u₁ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
      have hr1'_eq : p.2.1.1 = g₁ * u₁' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
      have hr2_eq : p.1.1.2 = g₂ * u₂ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
      have hr2'_eq : p.2.1.2 = g₂ * u₂' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
      have hu₁1 : 1 ≤ u₁ := by
        by_contra h0; push Not at h0; have hz : u₁ = 0 := Nat.lt_one_iff.mp h0
        rw [hz, mul_zero] at hr1_eq; omega
      have hu₁'1 : 1 ≤ u₁' := by
        by_contra h0; push Not at h0; have hz : u₁' = 0 := Nat.lt_one_iff.mp h0
        rw [hz, mul_zero] at hr1'_eq; omega
      have hu₂1 : 1 ≤ u₂ := by
        by_contra h0; push Not at h0; have hz : u₂ = 0 := Nat.lt_one_iff.mp h0
        rw [hz, mul_zero] at hr2_eq; omega
      have hu₂'1 : 1 ≤ u₂' := by
        by_contra h0; push Not at h0; have hz : u₂' = 0 := Nat.lt_one_iff.mp h0
        rw [hz, mul_zero] at hr2'_eq; omega
      have hM₁1 : 1 ≤ M₁ := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq1 hg₁1) hu₁1) hu₁'1
      have hM₂1 : 1 ≤ M₂ := Nat.mul_pos (Nat.mul_pos hg₂1 hu₂1) hu₂'1
      have hD1_dvd : q * p.1.1.1 ∣ M₁ := ⟨u₁', by dsimp only [M₁]; rw [hr1_eq]; ring⟩
      have hD1'_dvd : q * p.2.1.1 ∣ M₁ := ⟨u₁, by dsimp only [M₁]; rw [hr1'_eq]; ring⟩
      have hD2_dvd : p.1.1.2 ∣ M₂ := ⟨u₂', by dsimp only [M₂]; rw [hr2_eq]⟩
      have hD2'_dvd : p.2.1.2 ∣ M₂ := ⟨u₂, by dsimp only [M₂]; rw [hr2'_eq]; ring⟩
      have hM1_div1 : M₁ / (q * p.1.1.1) = u₁' := by
        have : M₁ = (q * p.1.1.1) * u₁' := by dsimp only [M₁]; rw [hr1_eq]; ring
        rw [this, Nat.mul_div_cancel_left _ (Nat.mul_pos hq1 hr₁1)]
      have hM1_div2 : M₁ / (q * p.2.1.1) = u₁ := by
        have : M₁ = (q * p.2.1.1) * u₁ := by dsimp only [M₁]; rw [hr1'_eq]; ring
        rw [this, Nat.mul_div_cancel_left _ (Nat.mul_pos hq1 hr₁'1)]
      have hM2_div1 : M₂ / p.1.1.2 = u₂' := by
        have : M₂ = p.1.1.2 * u₂' := by dsimp only [M₂]; rw [hr2_eq]
        rw [this, Nat.mul_div_cancel_left _ hr₂1]
      have hM2_div2 : M₂ / p.2.1.2 = u₂ := by
        have : M₂ = p.2.1.2 * u₂ := by dsimp only [M₂]; rw [hr2'_eq]; ring
        rw [this, Nat.mul_div_cancel_left _ hr₂'1]
      have hcop_n1 : ∀ n₁ : ℕ, (Nat.Coprime n₁ (q * p.1.1.1) ∧ Nat.Coprime n₁ (q * p.2.1.1)) ↔ Nat.Coprime n₁ M₁ := by
        intro n₁; constructor
        · rintro ⟨c1, c2⟩
          have cq := c1.coprime_dvd_right (dvd_mul_right q p.1.1.1)
          have cg := (c1.coprime_dvd_right (dvd_mul_left p.1.1.1 q)).coprime_dvd_right (Nat.gcd_dvd_left p.1.1.1 p.2.1.1)
          have cu : Nat.Coprime n₁ u₁ := (c1.coprime_dvd_right (dvd_mul_left p.1.1.1 q)).coprime_dvd_right ⟨g₁, by rw [hr1_eq]; ring⟩
          have cu' : Nat.Coprime n₁ u₁' := (c2.coprime_dvd_right (dvd_mul_left p.2.1.1 q)).coprime_dvd_right ⟨g₁, by rw [hr1'_eq]; ring⟩
          exact ((cq.mul_right cg).mul_right cu).mul_right cu'
        · intro c; exact ⟨c.coprime_dvd_right hD1_dvd, c.coprime_dvd_right hD1'_dvd⟩
      have hcop_n2 : ∀ n₁ n₂ : ℕ, (q : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ)) → Nat.Coprime n₁ M₁ →
          ((Nat.Coprime n₂ (q * p.1.1.2) ∧ Nat.Coprime n₂ (q * p.2.1.2)) ↔ Nat.Coprime n₂ M₂) := by
        intro n₁ n₂ hdvd hc1
        have hcn2_q : Nat.Coprime n₂ q :=
          h5PropZhangExp_coprime_of_dvd_sub (dvd_sub_comm.mp hdvd) (hc1.coprime_dvd_right (dvd_trans (dvd_mul_right q p.1.1.1) hD1_dvd))
        constructor
        · rintro ⟨c1, c2⟩
          have cg := (c1.coprime_dvd_right (dvd_mul_left p.1.1.2 q)).coprime_dvd_right (Nat.gcd_dvd_left p.1.1.2 p.2.1.2)
          have cu : Nat.Coprime n₂ u₂ := (c1.coprime_dvd_right (dvd_mul_left p.1.1.2 q)).coprime_dvd_right ⟨g₂, by rw [hr2_eq]; ring⟩
          have cu' : Nat.Coprime n₂ u₂' := (c2.coprime_dvd_right (dvd_mul_left p.2.1.2 q)).coprime_dvd_right ⟨g₂, by rw [hr2'_eq]; ring⟩
          exact (cg.mul_right cu).mul_right cu'
        · intro c
          exact ⟨hcn2_q.mul_right (c.coprime_dvd_right hD2_dvd), hcn2_q.mul_right (c.coprime_dvd_right hD2'_dvd)⟩
      unfold h5PropZhangExp_zhangE2DoubleSum
      dsimp only
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro n₁ _
      by_cases hc1 : Nat.Coprime n₁ M₁
      · rw [ite_eq_left hc1]
        have hfilter2 :
            (Finset.Icc 1 N_cut).filter (fun n₂ : ℕ => Nat.Coprime n₂ M₂ ∧ (q : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ))) =
            ((Finset.Icc 1 N_cut).filter (fun n₂ : ℕ => (q : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ)))).filter (fun n₂ : ℕ => Nat.Coprime n₂ M₂) := by
          ext n₂; simp only [Finset.mem_filter]; tauto
        rw [hfilter2, ← mul_assoc, Finset.mul_sum]
        conv_rhs => rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro n₂ hn₂
        have hdvd : (q : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ)) := (Finset.mem_filter.mp hn₂).2
        have hcond_iff : (cond₂ p.1 n₁ n₂ ∧ cond₂ p.2 n₁ n₂) ↔ Nat.Coprime n₂ M₂ := by
          dsimp only [cond₂]
          have h1 := (hcop_n1 n₁).mpr hc1
          have h2 := hcop_n2 n₁ n₂ hdvd hc1
          tauto
        by_cases hc2 : Nat.Coprime n₂ M₂
        · rw [ite_eq_left (hcond_iff.mpr hc2), ite_eq_left hc2]

          have hcop_r2 : Nat.Coprime p.1.1.2 (q * p.1.1.1) := hcq.1.mul_right hcop12_1.symm
          have hcop_r2' : Nat.Coprime p.2.1.2 (q * p.2.1.1) := hcq.2.mul_right hcop12_2.symm
          have hp1 := h5PropZhangExp_eC_inv_factor_div (Nat.mul_pos hq1 hr₁1) hM₁1 hD1_dvd hc1 hcop_r2 (a * p.1.2)
          have hp1' := h5PropZhangExp_eC_inv_factor_div (Nat.mul_pos hq1 hr₁'1) hM₁1 hD1'_dvd hc1 hcop_r2' (a * p.2.2)
          have hp2 := h5PropZhangExp_eC_inv_factor_div hr₂1 hM₂1 hD2_dvd hc2 hcop_r2.symm (a * p.1.2)
          have hp2' := h5PropZhangExp_eC_inv_factor_div hr₂'1 hM₂1 hD2'_dvd hc2 hcop_r2'.symm (a * p.2.2)
          rw [hM1_div1] at hp1; rw [hM1_div2] at hp1'
          rw [hM2_div1] at hp2; rw [hM2_div2] at hp2'
          have hph_merge : ph₂ p.1 n₁ n₂ * starRingEnd ℂ (ph₂ p.2 n₁ n₂) =
              SwitchSqrt.eC (((((a * (p.1.2 * (u₁' : ℤ) * (((p.1.1.2 : ZMod (q * p.1.1.1))⁻¹).val : ℤ) -
                  p.2.2 * (u₁ : ℤ) * (((p.2.1.2 : ZMod (q * p.2.1.1))⁻¹).val : ℤ)) : ℤ) : ℝ)) *
                ((((n₁ : ZMod M₁)⁻¹).val : ℕ) : ℝ)) / (M₁ : ℝ)) *
              SwitchSqrt.eC (((((a * (p.1.2 * (u₂' : ℤ) * ((((q * p.1.1.1 : ℕ) : ZMod p.1.1.2)⁻¹).val : ℤ) -
                  p.2.2 * (u₂ : ℤ) * ((((q * p.2.1.1 : ℕ) : ZMod p.2.1.2)⁻¹).val : ℤ)) : ℤ) : ℝ)) *
                ((((n₂ : ZMod M₂)⁻¹).val : ℕ) : ℝ)) / (M₂ : ℝ)) := by
            dsimp only [ph₂]
            rw [SwitchSqrt.eC_add, SwitchSqrt.eC_add, map_mul]
            have ha1 : ((a : ℝ) * (p.1.2 : ℝ) * ((((n₁ * p.1.1.2 : ℕ) : ZMod (q * p.1.1.1))⁻¹).val : ℝ)) / ((q * p.1.1.1 : ℕ) : ℝ) =
                (((a * p.1.2 : ℤ) : ℝ) * ((((n₁ * p.1.1.2 : ℕ) : ZMod (q * p.1.1.1))⁻¹).val : ℝ)) / ((q * p.1.1.1 : ℕ) : ℝ) := by
              push_cast; ring
            have ha1' : ((a : ℝ) * (p.2.2 : ℝ) * ((((n₁ * p.2.1.2 : ℕ) : ZMod (q * p.2.1.1))⁻¹).val : ℝ)) / ((q * p.2.1.1 : ℕ) : ℝ) =
                (((a * p.2.2 : ℤ) : ℝ) * ((((n₁ * p.2.1.2 : ℕ) : ZMod (q * p.2.1.1))⁻¹).val : ℝ)) / ((q * p.2.1.1 : ℕ) : ℝ) := by
              push_cast; ring
            have ha2 : ((a : ℝ) * (p.1.2 : ℝ) * ((((n₂ * q * p.1.1.1 : ℕ) : ZMod p.1.1.2)⁻¹).val : ℝ)) / (p.1.1.2 : ℝ) =
                (((a * p.1.2 : ℤ) : ℝ) * ((((n₂ * (q * p.1.1.1) : ℕ) : ZMod p.1.1.2)⁻¹).val : ℝ)) / (p.1.1.2 : ℝ) := by
              rw [mul_assoc]; push_cast; ring
            have ha2' : ((a : ℝ) * (p.2.2 : ℝ) * ((((n₂ * q * p.2.1.1 : ℕ) : ZMod p.2.1.2)⁻¹).val : ℝ)) / (p.2.1.2 : ℝ) =
                (((a * p.2.2 : ℤ) : ℝ) * ((((n₂ * (q * p.2.1.1) : ℕ) : ZMod p.2.1.2)⁻¹).val : ℝ)) / (p.2.1.2 : ℝ) := by
              rw [mul_assoc]; push_cast; ring
            rw [ha1, ha1', ha2, ha2', hp1, hp1', hp2, hp2', h5PropZhangExp_eC_conj, h5PropZhangExp_eC_conj]
            have hre : ∀ z1 z2 w1 w2 : ℂ, (z1 * z2) * (w1 * w2) = (z1 * w1) * (z2 * w2) := fun _ _ _ _ => by ring
            rw [hre, ← SwitchSqrt.eC_add, ← SwitchSqrt.eC_add]
            refine congrArg₂ (· * ·) ?_ ?_
            · apply congrArg SwitchSqrt.eC
              simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast]; ring
            · apply congrArg SwitchSqrt.eC
              simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast]; ring
          rw [hph_merge]
          have hmul4 : ∀ c x1 x2 y1 y2 : ℂ, c * (x1 * x2 * (y1 * y2)) = c * (x1 * y1) * (x2 * y2) :=
            fun _ _ _ _ _ => by ring
          exact hmul4 _ _ _ _ _
        · rw [ite_eq_right (fun h => hc2 (hcond_iff.mp h)), ite_eq_right hc2]
      · rw [ite_eq_right hc1]
        apply Finset.sum_eq_zero; intro n₂ _
        exact ite_eq_right (fun h => hc1 ((hcop_n1 n₁).mp ⟨h.1.2.1, h.2.2.1⟩))
    · rw [ite_eq_right hcq]
      apply Finset.sum_eq_zero; intro n₁ _
      apply Finset.sum_eq_zero; intro n₂ _
      exact ite_eq_right (fun h => hcq ⟨h.1.1, h.2.1⟩)

  refine hstep1.trans ?_
  have hnn : 0 ≤ ∑ n₁ ∈ Finset.Icc 1 N_cut,
      ∑ n₂ ∈ (Finset.Icc 1 N_cut).filter (fun n₂ : ℕ => (q : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ))),
        SwitchSqrt.bumpFun ((n₁ : ℝ) / N) * SwitchSqrt.bumpFun ((n₂ : ℝ) / N) * ‖InnerT n₁ n₂‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (SwitchSqrt.bumpFun_nonneg _) (SwitchSqrt.bumpFun_nonneg _)) (sq_nonneg _)
  rw [← Real.norm_of_nonneg hnn, ← Complex.norm_real, hexp_C]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  by_cases hcq : Nat.Coprime p.1.1.2 q ∧ Nat.Coprime p.2.1.2 q
  · rw [ite_eq_left hcq, ite_eq_left hcq, norm_mul, norm_mul, Complex.norm_conj]
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    have hcoeff_bd : ∀ t ∈ Tset, ‖coeff₂ t‖ ≤ 4 / (Q * R ^ 2) := by
      intro t ht
      obtain ⟨hrr, _⟩ := Finset.mem_product.mp ht
      obtain ⟨hr1, hr2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hrr).1
      have hr1_dy := (Finset.mem_filter.mp hr1).1
      have hr2_dy := (Finset.mem_filter.mp hr2).1
      have hr1_1 : 1 ≤ t.1.1 := by have := (Finset.mem_Ioc.mp hr1_dy).1; omega
      have hr2_1 : 1 ≤ t.1.2 := by have := (Finset.mem_Ioc.mp hr2_dy).1; omega
      have hr1_gt : R < (t.1.1 : ℝ) := by
        have h1 : (⌊R⌋₊ : ℝ) + 1 ≤ (t.1.1 : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hr1_dy).1
        linarith [Nat.lt_floor_add_one R]
      have hr2_gt : R < (t.1.2 : ℝ) := by
        have h1 : (⌊R⌋₊ : ℝ) + 1 ≤ (t.1.2 : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hr2_dy).1
        linarith [Nat.lt_floor_add_one R]
      dsimp only [coeff₂]
      rw [norm_mul, norm_div, norm_mul, Complex.norm_conj, Complex.norm_natCast]
      have hden : Q * R ^ 2 / 2 ≤ ((q * t.1.1 * t.1.2 : ℕ) : ℝ) := by
        push_cast
        have h1 : R ^ 2 ≤ (t.1.1 : ℝ) * (t.1.2 : ℝ) := by rw [sq]; exact (mul_lt_mul'' hr1_gt hr2_gt hR_pos.le hR_pos.le).le
        have h2 := mul_le_mul hq_gt.le h1 (by positivity) (by positivity)
        linarith only [h2]
      have hlam12 : ‖lam q t.1.1‖ * ‖lam q t.1.2‖ ≤ 1 := by
        have := mul_le_mul (hlam q t.1.1 hq1 hr1_1) (hlam q t.1.2 hq1 hr2_1) (norm_nonneg _) zero_le_one
        linarith only [this]
      have hfrac : ‖lam q t.1.1‖ * ‖lam q t.1.2‖ / ((q * t.1.1 * t.1.2 : ℕ) : ℝ) ≤ 2 / (Q * R ^ 2) := by
        have h1 : ‖lam q t.1.1‖ * ‖lam q t.1.2‖ / ((q * t.1.1 * t.1.2 : ℕ) : ℝ) ≤ 1 / (Q * R ^ 2 / 2) :=
          (div_le_div_of_nonneg_right hlam12 (Nat.cast_nonneg _)).trans
            (div_le_div_of_nonneg_left zero_le_one (by positivity) hden)
        refine h1.trans_eq ?_; field_simp [hQ_pos.ne', hR_pos.ne']
      exact (mul_le_mul hfrac (norm_bumpHat_le_two _) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hprod_bd : ‖coeff₂ p.1‖ * ‖coeff₂ p.2‖ ≤ 16 / (Q ^ 2 * R ^ 4) := by
      exact (mul_le_mul (hcoeff_bd p.1 hp1) (hcoeff_bd p.2 hp2) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    exact mul_le_mul_of_nonneg_right hprod_bd (norm_nonneg _)
  · rw [ite_eq_right hcq, ite_eq_right hcq, norm_zero, mul_zero]

end PropZhangExp
end Conjectures.Goldbach.Maynard11over21
