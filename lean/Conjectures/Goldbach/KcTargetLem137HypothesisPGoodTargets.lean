import Mathlib


set_option maxHeartbeats 4000000 in
theorem Conjectures.Goldbach.KcTargetLem137HypothesisPGoodTargets : (∀ (ε B A₀ A₁ Υ K : ℝ), 0 < ε → ε < 1 → 2 ≤ B → 0 < A₀ → 0 < A₁ → 0 < Υ → 1 ≤ K →
  A₁ + 2 ≤ B →
  ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → 3 ≤ X →
    let ℓ := Real.log X;
    let Kc := Nat.ceil (ℓ ^ K);
    let Υ' := 8 * (K + 1) / ε;
    ∀ (N : ℕ), X ≤ (N : ℝ) → (N : ℝ) ≤ 2 * X →
      let L := Real.log (N : ℝ);
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
        ∀ κ : ℕ, 1 ≤ κ → (κ : ℝ) ≤ (ℓ + 1) ^ A₀ → q ∣ N * κ →
          ¬ ((ℓ ^ Υ < (q : ℝ) ∧
              ∃ n₁ n₂ : ℕ, n₁ ≤ n₂ ∧ n₂ < 2 * n₁ ∧ (1 / 4 : ℝ) * ℓ ^ B ≤ (n₁ : ℝ) ∧
                (n₂ : ℝ) ≤ 2 * (ℓ + 1) ^ (2 * B) ∧
                (1 / 2 : ℝ) * (n₁ : ℝ) * (ℓ + 1) ^ (-A₁ - 1) <
                  ‖∑ p ∈ (Finset.Icc n₁ n₂).filter (fun p : ℕ => p.Prime), χ (p : ZMod q)‖) ∨
            (ℓ ^ Υ' < (q : ℝ) ∧
              ∃ (i : ℤ) (k₁ k₂ : ℕ) (j : ℤ),
                (1 / 2 : ℝ) * Real.exp (ℓ ^ ((4 : ℝ) / 5)) < (2 : ℝ) ^ i ∧ (2 : ℝ) ^ i ≤ 4 * X ∧
                k₁ < k₂ ∧ k₂ ≤ Kc ∧ |(j : ℝ)| ≤ ℓ ^ (2 * K + 1) + 1 ∧
                (2 : ℝ) ^ i * ℓ ^ (-K) <
                  ‖∑ p ∈ (Finset.Icc 1 (Nat.ceil (8 * X))).filter (fun p : ℕ => p.Prime ∧
                      (2 : ℝ) ^ i * (1 + (k₁ : ℝ) / (Kc : ℝ)) < (p : ℝ) ∧
                      (p : ℝ) ≤ (2 : ℝ) ^ i * (1 + (k₂ : ℝ) / (Kc : ℝ))),
                    χ (p : ZMod q) *
                      (p : ℂ) ^ ((((j : ℝ) * ℓ ^ (-K - 1) : ℝ) : ℂ) * Complex.I)‖))) →
      ∀ κ : ℕ, 1 ≤ κ → (κ : ℝ) ≤ L ^ A₀ → ∀ [NeZero (N * κ)] (χ : DirichletCharacter ℂ (N * κ)),
        L ^ Υ < (χ.conductor : ℝ) →
        ∀ P : ℝ, (1 / 2 : ℝ) * Real.exp (B * Real.log L) ≤ P → P ≤ Real.exp (2 * B * Real.log L) →
          ∀ a b : ℕ, a ≤ b → P ≤ (a : ℝ) → (b : ℝ) < 2 * P →
            ‖∑ p ∈ (Finset.Icc a b).filter (fun p : ℕ => p.Prime), χ (p : ZMod (N * κ))‖ ≤
              P * L ^ (-A₁)) := by
  intro ε B A₀ A₁ Υ K hε hε1 hB hA₀ hA₁ hΥ hK hBA
  refine ⟨Real.exp (max 100 (8 * (A₀ + 1)) + 1), ?_⟩
  intro X hX hX3 ℓ Kc Υ' N hXN hN2X L hgood
  have hℓ : ℓ = Real.log X := rfl
  have hL : L = Real.log (N : ℝ) := rfl
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := le_trans hX3 hXN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hℓ100 : 100 ≤ ℓ := by
    have h1 : Real.log (Real.exp (max 100 (8 * (A₀ + 1)) + 1)) ≤ Real.log X :=
      Real.log_le_log (Real.exp_pos _) hX
    rw [Real.log_exp] at h1
    have h2 : (100 : ℝ) ≤ max 100 (8 * (A₀ + 1)) + 1 := by
      have h3 := le_max_left (100 : ℝ) (8 * (A₀ + 1))
      linarith
    rw [hℓ]
    linarith
  have hℓA : 8 * (A₀ + 1) ≤ ℓ := by
    have h1 : Real.log (Real.exp (max 100 (8 * (A₀ + 1)) + 1)) ≤ Real.log X :=
      Real.log_le_log (Real.exp_pos _) hX
    rw [Real.log_exp] at h1
    have h2 : 8 * (A₀ + 1) ≤ max 100 (8 * (A₀ + 1)) + 1 := by
      have h3 := le_max_right (100 : ℝ) (8 * (A₀ + 1))
      linarith
    rw [hℓ]
    linarith
  have hℓpos : 0 < ℓ := by linarith
  have hℓL : ℓ ≤ L := by
    rw [hℓ, hL]
    exact Real.log_le_log (by linarith) hXN
  have hL100 : 100 ≤ L := le_trans hℓ100 hℓL
  have hLA : 8 * (A₀ + 1) ≤ L := le_trans hℓA hℓL
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hLℓ1 : L ≤ ℓ + 1 := by
    have h2 : Real.log (N : ℝ) ≤ Real.log (2 * X) := by
      exact Real.log_le_log hNpos hN2X
    have h3 : Real.log (2 * X) = Real.log 2 + Real.log X := by
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : X ≠ 0)]
    have h4 : Real.log 2 ≤ 1 := by
      have h5 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    rw [hℓ, hL]
    linarith
  have hℓB : (0 : ℝ) ≤ ℓ ^ B := Real.rpow_nonneg (by linarith) B
  intro κ hκ1 hκA hNk χ hcond P hPlo hPhi a b hab ha hb
  have hPpos : (0 : ℝ) < P := by
    have h1 : (0 : ℝ) < Real.exp (B * Real.log L) := Real.exp_pos _
    linarith
  have hκA' : (κ : ℝ) ≤ (ℓ + 1) ^ A₀ := by
    refine le_trans hκA (Real.rpow_le_rpow (by linarith) ?_ hA₀.le)
    linarith
  have hdvd : χ.conductor ∣ N * κ := χ.conductor_dvd_level
  have hcdposR : (0 : ℝ) < (χ.conductor : ℝ) := by
    have h0 : (0 : ℝ) < L ^ Υ := Real.rpow_pos_of_pos hLpos Υ
    linarith
  have hcdpos : 0 < χ.conductor := by exact_mod_cast hcdposR
  have hdNZ : NeZero χ.conductor := ⟨ne_of_gt hcdpos⟩
  have hℓΥ : ℓ ^ Υ < (χ.conductor : ℝ) := by
    refine lt_of_le_of_lt ?_ hcond
    exact Real.rpow_le_rpow (by linarith) hℓL hΥ.le
  have hnot := @hgood (χ.conductor) hdNZ χ.primitiveCharacter
    χ.primitiveCharacter_isPrimitive κ hκ1 hκA' hdvd
  have hmark : ∀ n₁ n₂ : ℕ, n₁ ≤ n₂ → n₂ < 2 * n₁ → (1 / 4 : ℝ) * ℓ ^ B ≤ (n₁ : ℝ) →
      (n₂ : ℝ) ≤ 2 * (ℓ + 1) ^ (2 * B) →
        ‖∑ p ∈ (Finset.Icc n₁ n₂).filter (fun p : ℕ => p.Prime),
            χ.primitiveCharacter (p : ZMod χ.conductor)‖ ≤
          (1 / 2 : ℝ) * (n₁ : ℝ) * (ℓ + 1) ^ (-A₁ - 1) := by
    intro n₁ n₂ h1 h2 h3 h4
    by_contra hcon
    exact hnot (Or.inl ⟨hℓΥ, n₁, n₂, h1, h2, h3, h4, lt_of_not_ge hcon⟩)
  have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have hb2aNat : b < 2 * a := by
    have h1 : (b : ℝ) < 2 * (a : ℝ) := by linarith
    have h2 : (2 * (a : ℝ)) = ((2 * a : ℕ) : ℝ) := by push_cast; ring
    rw [h2] at h1
    exact_mod_cast h1
  have ha4 : (1 / 4 : ℝ) * ℓ ^ B ≤ (a : ℝ) := by
    have hLP : ℓ ^ B ≤ L ^ B := Real.rpow_le_rpow (by linarith) hℓL (by linarith)
    have hexp : Real.exp (B * Real.log L) = L ^ B := by
      rw [Real.rpow_def_of_pos hLpos B, mul_comm]
    have h1 : (1 / 2 : ℝ) * L ^ B ≤ P := by rw [← hexp]; exact hPlo
    nlinarith
  have hb2B : (b : ℝ) ≤ 2 * (ℓ + 1) ^ (2 * B) := by
    have hexp : Real.exp (2 * B * Real.log L) = L ^ (2 * B) := by
      rw [Real.rpow_def_of_pos hLpos (2 * B), mul_comm]
    have h1 : P ≤ L ^ (2 * B) := by rw [← hexp]; exact hPhi
    have h2 : L ^ (2 * B) ≤ (ℓ + 1) ^ (2 * B) :=
      Real.rpow_le_rpow (by linarith) hLℓ1 (by linarith)
    linarith
  have hmarkab := hmark a b hab hb2aNat ha4 hb2B
  let F : Finset ℕ := (Finset.Icc a b).filter (fun p : ℕ => p.Prime)
  have hmarkF : ‖∑ p ∈ F, χ.primitiveCharacter (p : ZMod χ.conductor)‖ ≤
      (1 / 2 : ℝ) * (a : ℝ) * (ℓ + 1) ^ (-A₁ - 1) := hmarkab
  have hN1 : 0 < N := by
    have h : (0 : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast h
  have hMpos : 0 < N * κ := Nat.mul_pos hN1 (by omega)
  have hMne : N * κ ≠ 0 := Nat.pos_iff_ne_zero.mp hMpos
  have hterm : ∀ p ∈ F, ‖χ (p : ZMod (N * κ)) -
      χ.primitiveCharacter (p : ZMod χ.conductor)‖ ≤ (if p ∣ N * κ then (1 : ℝ) else 0) := by
    intro p hp
    have hpprime : p.Prime := (Finset.mem_filter.mp hp).2
    split_ifs with hpd
    · have hzero : χ (p : ZMod (N * κ)) = 0 := by
        refine MulChar.map_nonunit χ ?_
        rw [ZMod.isUnit_iff_coprime]
        exact fun hcop => hpprime.coprime_iff_not_dvd.mp hcop hpd
      have h1 : ‖χ.primitiveCharacter (p : ZMod χ.conductor)‖ ≤ 1 :=
        χ.primitiveCharacter.norm_le_one (p : ZMod χ.conductor)
      rw [hzero, zero_sub, norm_neg]
      exact h1
    · have hcop : p.Coprime (N * κ) := hpprime.coprime_iff_not_dvd.mpr hpd
      have hsame : χ.primitiveCharacter (p : ZMod χ.conductor) = χ (p : ZMod (N * κ)) := by
        have h := χ.primitiveCharacter_apply_of_isCoprime (a := (p : ℤ))
          (Nat.isCoprime_iff_coprime.mpr hcop)
        simpa only [Int.cast_natCast] using h
      have hzero : χ (p : ZMod (N * κ)) - χ.primitiveCharacter (p : ZMod χ.conductor) = 0 := by
        rw [hsame, sub_self]
      simp [hzero]
  have hdiff : ‖∑ p ∈ F, (χ (p : ZMod (N * κ)) -
        χ.primitiveCharacter (p : ZMod χ.conductor))‖ ≤
      ((F.filter (fun p : ℕ => p ∣ N * κ)).card : ℝ) := by
    refine le_trans (norm_sum_le F _) ?_
    calc ∑ p ∈ F, ‖χ (p : ZMod (N * κ)) - χ.primitiveCharacter (p : ZMod χ.conductor)‖
        ≤ ∑ p ∈ F, (if p ∣ N * κ then (1 : ℝ) else 0) := Finset.sum_le_sum hterm
      _ = ((F.filter (fun p : ℕ => p ∣ N * κ)).card : ℝ) := Finset.sum_boole _ _
  have hfilt : ((F.filter (fun p : ℕ => p ∣ N * κ)).card : ℝ) ≤
      (((N * κ).primeFactors.card : ℕ) : ℝ) := by
    have hsub : F.filter (fun p : ℕ => p ∣ N * κ) ⊆ (N * κ).primeFactors := by
      intro p hp
      obtain ⟨hpF, hpd⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hpF).2, hpd, hMne⟩
    exact_mod_cast Finset.card_le_card hsub
  have hpow : (2 : ℕ) ^ (N * κ).primeFactors.card ≤ N * κ := by
    have hdvd2 := Nat.prod_primeFactors_dvd (N * κ)
    have hle : (2 : ℕ) ^ (N * κ).primeFactors.card ≤ ∏ p ∈ (N * κ).primeFactors, p := by
      calc (2 : ℕ) ^ (N * κ).primeFactors.card
          = ∏ _p ∈ (N * κ).primeFactors, (2 : ℕ) := (Finset.prod_const 2).symm
        _ ≤ ∏ p ∈ (N * κ).primeFactors, p :=
            Finset.prod_le_prod (fun p hp => Nat.Prime.two_le (Nat.prime_of_mem_primeFactors hp))
    exact le_trans hle (Nat.le_of_dvd hMpos hdvd2)
  have h2powR : (2 : ℝ) ^ ((N * κ).primeFactors.card) ≤ ((N * κ : ℕ) : ℝ) := by
    exact_mod_cast hpow
  have hlogineq : ((N * κ).primeFactors.card : ℝ) * Real.log 2 ≤
      Real.log ((N * κ : ℕ) : ℝ) := by
    have h1 : (0 : ℝ) < (2 : ℝ) ^ ((N * κ).primeFactors.card) := by positivity
    have h2 := Real.log_le_log h1 h2powR
    rwa [Real.log_pow] at h2
  have hlogM : Real.log ((N * κ : ℕ) : ℝ) ≤ L + A₀ * Real.log L := by
    have hcast : ((N * κ : ℕ) : ℝ) = (N : ℝ) * (κ : ℝ) := by push_cast; ring
    rw [hcast, Real.log_mul (by linarith) (by positivity)]
    have hlogκ : Real.log (κ : ℝ) ≤ A₀ * Real.log L := by
      have h1 : Real.log (κ : ℝ) ≤ Real.log (L ^ A₀) :=
        Real.log_le_log (by positivity) hκA
      rwa [Real.log_rpow hLpos] at h1
    have hLN : Real.log (N : ℝ) = L := hL.symm
    linarith
  have homega : (((N * κ).primeFactors.card : ℕ) : ℝ) ≤ L ^ 2 / 4 := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_two_gt_d9
      linarith
    have hlogL : Real.log L ≤ L := Real.log_le_self (by linarith)
    have hA0L : A₀ * Real.log L ≤ A₀ * L := mul_le_mul_of_nonneg_left hlogL hA₀.le
    have hcard : (((N * κ).primeFactors.card : ℕ) : ℝ) * (1 / 2) ≤ L + A₀ * Real.log L := by
      nlinarith [hlogineq, hlogM]
    have h1 : (((N * κ).primeFactors.card : ℕ) : ℝ) ≤ 2 * (L + A₀ * Real.log L) := by
      linarith
    have h2 : 2 * (L + A₀ * Real.log L) ≤ 2 * (L + A₀ * L) := by linarith
    have h3 : 2 * (L + A₀ * L) ≤ L ^ 2 / 4 := by
      have h8 : 8 * (1 + A₀) ≤ L := by linarith
      nlinarith [h8, hLpos]
    linarith
  have hsq : L ^ 2 / 4 ≤ P * L ^ (-A₁) / 2 := by
    have hpowadd : L ^ B * L ^ (-A₁) = L ^ (B - A₁) := by
      rw [← Real.rpow_add hLpos]
      ring_nf
    have hLneg : (0 : ℝ) ≤ L ^ (-A₁) := Real.rpow_nonneg (by linarith) _
    have hexp : Real.exp (B * Real.log L) = L ^ B := by
      rw [Real.rpow_def_of_pos hLpos B, mul_comm]
    have hP1 : (1 / 2 : ℝ) * L ^ B ≤ P := by rw [← hexp]; exact hPlo
    have hB1 : (1 / 2 : ℝ) * L ^ (B - A₁) ≤ P * L ^ (-A₁) := by
      calc (1 / 2 : ℝ) * L ^ (B - A₁) = ((1 / 2 : ℝ) * L ^ B) * L ^ (-A₁) := by
            rw [mul_assoc, hpowadd]
        _ ≤ P * L ^ (-A₁) := mul_le_mul_of_nonneg_right hP1 hLneg
    have hexpB : L ^ 2 ≤ L ^ (B - A₁) := by
      have h2 : ((2 : ℕ) : ℝ) ≤ B - A₁ := by
        have h3 : (2 : ℝ) ≤ B - A₁ := by linarith
        simpa using h3
      exact le_of_eq_of_le (Real.rpow_natCast L 2).symm
        (Real.rpow_le_rpow_of_exponent_le hL1 h2)
    nlinarith [hB1, hexpB]
  have hcardfin : ((F.filter (fun p : ℕ => p ∣ N * κ)).card : ℝ) ≤ P * L ^ (-A₁) / 2 :=
    le_trans hfilt (le_trans homega hsq)
  have hA1 : ‖∑ p ∈ F, χ.primitiveCharacter (p : ZMod χ.conductor)‖ ≤ P * L ^ (-A₁) / 2 := by
    refine le_trans hmarkF ?_
    have hexp1 : (ℓ + 1) ^ (-A₁ - 1) ≤ L ^ (-A₁ - 1) := by
      refine Real.rpow_le_rpow_of_nonpos hLpos hLℓ1 ?_
      linarith
    have hexp2 : L ^ (-A₁ - 1) = L ^ (-A₁) * L ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hLpos]
      ring_nf
    have hLinv : L ^ (-1 : ℝ) ≤ (1 / 2 : ℝ) := by
      rw [Real.rpow_neg_one, ← one_div]
      have h2 : (2 : ℝ) ≤ L := by linarith
      have h3 := one_div_le_one_div_of_le (show (0 : ℝ) < 2 by norm_num) h2
      simpa using h3
    have hnn : (0 : ℝ) ≤ (ℓ + 1) ^ (-A₁ - 1) := Real.rpow_nonneg (by linarith) _
    have hPnn : (0 : ℝ) ≤ P := by linarith
    have hstep1 : (1 / 2 : ℝ) * (a : ℝ) * (ℓ + 1) ^ (-A₁ - 1) ≤ P * (ℓ + 1) ^ (-A₁ - 1) := by
      have h1 : (1 / 2 : ℝ) * (a : ℝ) ≤ P := by linarith
      exact mul_le_mul_of_nonneg_right h1 hnn
    have hstep2 : P * (ℓ + 1) ^ (-A₁ - 1) ≤ P * L ^ (-A₁ - 1) :=
      mul_le_mul_of_nonneg_left hexp1 hPnn
    have hstep3 : P * L ^ (-A₁ - 1) ≤ P * L ^ (-A₁) / 2 := by
      have h5 : P * (L ^ (-A₁) * L ^ (-1 : ℝ)) ≤ P * L ^ (-A₁) * (1 / 2 : ℝ) := by
        have h5' : P * (L ^ (-A₁) * L ^ (-1 : ℝ)) = P * L ^ (-A₁) * L ^ (-1 : ℝ) := by ring
        rw [h5']
        exact mul_le_mul_of_nonneg_left hLinv
          (mul_nonneg hPnn (Real.rpow_nonneg (by linarith) _))
      calc P * L ^ (-A₁ - 1) = P * (L ^ (-A₁) * L ^ (-1 : ℝ)) := by rw [hexp2]
        _ ≤ P * L ^ (-A₁) * (1 / 2 : ℝ) := h5
        _ = P * L ^ (-A₁) / 2 := by ring
    linarith
  have hsplit : ∑ p ∈ F, χ (p : ZMod (N * κ)) =
      ∑ p ∈ F, χ.primitiveCharacter (p : ZMod χ.conductor) +
        ∑ p ∈ F, (χ (p : ZMod (N * κ)) - χ.primitiveCharacter (p : ZMod χ.conductor)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun p hp => by ring)
  calc ‖∑ p ∈ F, χ (p : ZMod (N * κ))‖
      = ‖∑ p ∈ F, χ.primitiveCharacter (p : ZMod χ.conductor) +
          ∑ p ∈ F, (χ (p : ZMod (N * κ)) - χ.primitiveCharacter (p : ZMod χ.conductor))‖ := by
        rw [hsplit]
    _ ≤ ‖∑ p ∈ F, χ.primitiveCharacter (p : ZMod χ.conductor)‖ +
          ‖∑ p ∈ F, (χ (p : ZMod (N * κ)) - χ.primitiveCharacter (p : ZMod χ.conductor))‖ :=
        norm_add_le _ _
    _ ≤ P * L ^ (-A₁) / 2 + P * L ^ (-A₁) / 2 := by
        apply add_le_add
        · exact hA1
        · exact le_trans hdiff hcardfin
    _ = P * L ^ (-A₁) := by ring
