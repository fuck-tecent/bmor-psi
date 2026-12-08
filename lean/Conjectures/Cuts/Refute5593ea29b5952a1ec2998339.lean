import Mathlib

private lemma exists_prime_in_interval (i : ℕ) (hi : 1 ≤ i) :
    ∃ p : ℕ, Nat.Prime p ∧
      Real.exp (((2 : ℕ) ^ (i - 1) : ℝ) * 1) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (((2 : ℕ) ^ i : ℝ) * 1) := by
  have hexp1_gt2 : (2 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have hexp1_lt3 : Real.exp 1 < (3 : ℝ) := by
    have := Real.exp_one_lt_d9
    linarith
  have hexp2_gt4 : (4 : ℝ) < Real.exp 2 := by
    have h1 : (4 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
    rw [← Real.exp_add] at h1
    norm_num at h1
    exact h1
  by_cases hi1 : i = 1
  · subst hi1
    refine ⟨3, Nat.prime_three, ?_, ?_⟩
    · norm_num; exact hexp1_lt3
    · norm_num; linarith
  · have hi2 : 2 ≤ i := by omega
    let y : ℝ := ((2 : ℕ) ^ (i - 1) : ℝ)
    have hy_ge2 : (2 : ℝ) ≤ y := by
      have hnat : 2 ≤ (2 : ℕ) ^ (i - 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (i - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      dsimp [y]
      exact_mod_cast hnat
    have hexpy_gt4 : (4 : ℝ) < Real.exp y :=
      lt_of_lt_of_le hexp2_gt4 (Real.exp_le_exp.mpr hy_ge2)
    let M : ℕ := Nat.floor (Real.exp (y * 1)) + 1
    obtain ⟨p, hp, hMp, hp2M⟩ := Nat.exists_prime_lt_and_le_two_mul M (by dsimp [M]; omega)
    refine ⟨p, hp, ?_, ?_⟩
    · have h1 : Real.exp (y * 1) < (M : ℝ) := by
        dsimp [M]; push_cast; exact Nat.lt_floor_add_one (Real.exp (y * 1))
      have h2 : (M : ℝ) < (p : ℝ) := by exact_mod_cast hMp
      linarith
    · have h1 : (M : ℝ) ≤ Real.exp (y * 1) + 1 := by
        dsimp [M]; push_cast
        linarith [Nat.floor_le (Real.exp_pos (y * 1)).le]
      have h2 : (p : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hp2M
      have h3 : (2 : ℝ) * (Real.exp y + 1) ≤ Real.exp y * Real.exp y := by nlinarith
      rw [← Real.exp_add] at h3
      have hy2 : y + y = ((2 : ℕ) ^ i : ℝ) * 1 := by
        dsimp [y]
        rw [mul_one]
        have hnat : (2 : ℕ) ^ (i - 1) + (2 : ℕ) ^ (i - 1) = (2 : ℕ) ^ i := by
          have : i = (i - 1) + 1 := by omega
          conv_rhs => rw [this, pow_succ]
          ring
        exact_mod_cast hnat
      rw [hy2] at h3
      have hy1 : y * 1 = y := mul_one y
      rw [hy1] at h1
      linarith

theorem Conjectures.Cuts.Refute5593ea29b5952a1ec2998339 : ¬ (by
  classical
  exact
    ∀ (b : ℤ) (x lam : ℝ) (K : ℕ) (Bk : ℕ → ℕ) (j : ℕ), b ≠ 0 → (Int.natAbs b : ℝ) ≤ x → 1 ≤ lam → 7 ≤ K → 1 ≤ j → 0 < x →
      (∀ k ∈ Finset.Icc 7 K, k ≤ Bk k) → (∀ k ∈ Finset.Icc 7 (K - 1), Bk k ≤ Bk (k + 1)) →
      Real.exp (((2:ℕ)^(Bk K) : ℝ) * lam) ≤ Real.exp ((Real.log x)^(1/2:ℝ)) →
      Real.exp (2 * (Real.log x)^(1/2:ℝ)) * x^(1/5:ℝ) < x^(1/2:ℝ) →
      let P : ℕ → Finset ℕ := fun i => (Finset.range (Nat.floor (Real.exp (((2:ℕ)^i : ℝ) * lam)) + 1)).filter (fun p => Nat.Prime p ∧ Real.exp (((2:ℕ)^(i-1) : ℝ) * lam) < (p:ℝ) ∧ (p:ℝ) ≤ Real.exp (((2:ℕ)^i : ℝ) * lam) ∧ ¬ ((p:ℤ) ∣ b))
      let omega : ℕ → ℕ → ℕ := fun i n => ((Finset.range (n+1)).filter (fun p => Nat.Prime p ∧ Real.exp (((2:ℕ)^(i-1) : ℝ) * lam) < (p:ℝ) ∧ (p:ℝ) ≤ Real.exp (((2:ℕ)^i : ℝ) * lam) ∧ ¬ ((p:ℤ) ∣ b) ∧ p ∣ n)).card
      let Hn : ℕ → Finset ℕ := fun n => (Finset.Icc 1 (Bk K)).filter (fun i => 1 ≤ omega i n)
      let gs : Finset ℕ → ℕ → ℕ := fun H t => Nat.rec (motive := fun _ => ℕ) (sInf {h : ℕ | h ∈ H}) (fun t' gt => sInf {h : ℕ | h ∈ H ∧ gt + 3 ≤ h}) t
      let typ : Finset ℕ → ℕ → Prop := fun H k => (∀ t ∈ Finset.range k, gs H t ∈ H) ∧ gs H (k - 1) ≤ Bk k
      let typfam : Finset ℕ → Prop := fun H => ∃ k ∈ Finset.Icc 7 K, typ H k
      let chains : ℕ → Finset (Finset ℕ) := fun k => ((Finset.Icc 1 (Bk k)).powersetCard k).filter (fun J => ∀ i ∈ J, ∀ j ∈ J, i ≠ j → 3 ≤ i - j ∨ 3 ≤ j - i)
      let AJ : ℕ → Finset ℕ → Finset ℕ := fun k J => (Fintype.piFinset (fun i : J => P i)).image (fun f => ∏ i : J, f i)
      let ZJ : ℕ → Finset ℕ → Finset ℕ := fun k J => (Finset.Icc 1 (Bk k)).filter (fun i => (∀ j ∈ J, i < j ∨ j + 3 ≤ i) ∧ ∃ j ∈ J, i < j)
      let cstar : ℕ → Finset ℕ → ℕ → ℝ := fun k J d => if Squarefree d ∧ d.primeFactors.card = j - 1 - k ∧ Nat.Coprime d (Int.natAbs b) ∧ (d:ℝ) ≤ x^(1/5:ℝ) ∧ (∀ i ∈ J ∪ ZJ k J, omega i d = 0) ∧ (∀ k' ∈ Finset.Icc 7 (k - 1), ¬ typ (J ∪ Hn d) k') then 1 else 0
      let cJ : ℕ → Finset ℕ → ℕ → ℝ := fun k J m => ∑ d ∈ Finset.range (m + 1), if 1 ≤ d ∧ (d:ℝ) ≤ x^(1/5:ℝ) ∧ d ∣ m ∧ Nat.Prime (m / d) ∧ x^(1/2:ℝ) < ((m / d : ℕ) : ℝ) then cstar k J d else 0
      let W : ℕ → ℝ := fun n => ∑ k ∈ Finset.Icc 7 K, ∑ J ∈ chains k, ∑ a ∈ (AJ k J).filter (fun a => a ∣ n), cJ k J (n / a)
      ∀ n : ℕ, 1 ≤ n → (n:ℝ) ≤ 3 * x →
        ((W n = 0 ∨ W n = 1) ∧ (W n ≠ 0 → Squarefree n ∧ n.primeFactors.card = j)) ∧
        (∀ d0 q : ℕ, n = d0 * q → Nat.Prime q → x^(1/2:ℝ) < (q:ℝ) → (d0:ℝ) ≤ x^(1/5:ℝ) → Nat.Coprime d0 (Int.natAbs b) → Squarefree d0 → d0.primeFactors.card = j - 1 → typfam (Hn d0) → (∀ i ∈ Finset.Icc 1 (Bk K), omega i d0 ≤ 1) → W n = 1)) := by
  classical
  intro h
  let L : ℝ := (2 : ℝ) ^ 40
  let x0 : ℝ := Real.exp L
  have hlog : Real.log x0 = L := Real.log_exp L
  have hL_half : L ^ (1 / 2 : ℝ) = (2 : ℝ) ^ 20 := by
    dsimp [L]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hx_half : x0 ^ (1 / 2 : ℝ) = Real.exp ((2 : ℝ) ^ 39) := by
    dsimp [x0, L]
    rw [← Real.exp_mul]
    exact congrArg Real.exp (by norm_num)
  have hx_fifth : x0 ^ (1 / 5 : ℝ) = Real.exp (L / 5) := by
    dsimp [x0]
    rw [← Real.exp_mul]
    exact congrArg Real.exp (by ring)
  have hspec := h 1 x0 1 7 (fun _ => 19) 1
    (by norm_num)
    (by simp [x0, L])
    (by norm_num) (by norm_num) (by norm_num)
    (Real.exp_pos L)
    (by intro k hk; simp only [Finset.mem_Icc] at hk; omega)
    (by intro _ _; exact le_refl 19)
    (by
      rw [hlog, hL_half]
      apply Real.exp_le_exp.mpr
      norm_num)
    (by
      rw [hlog, hL_half, hx_fifth, hx_half]
      rw [← Real.exp_add]
      apply Real.exp_lt_exp.mpr
      dsimp [L]
      norm_num)
  let J0 : Finset ℕ := {1, 4, 7, 10, 13, 16, 19}
  let pFn : ℕ → ℕ := fun i =>
    if hi : 1 ≤ i then Classical.choose (exists_prime_in_interval i hi) else 2
  have hpFn_prime : ∀ i, 1 ≤ i → Nat.Prime (pFn i) := by
    intro i hi
    dsimp [pFn]
    rw [dif_pos hi]
    exact (Classical.choose_spec (exists_prime_in_interval i hi)).1
  have hpFn_gt : ∀ i, 1 ≤ i → Real.exp (((2 : ℕ) ^ (i - 1) : ℝ) * 1) < (pFn i : ℝ) := by
    intro i hi
    dsimp [pFn]
    rw [dif_pos hi]
    exact (Classical.choose_spec (exists_prime_in_interval i hi)).2.1
  have hpFn_le : ∀ i, 1 ≤ i → (pFn i : ℝ) ≤ Real.exp (((2 : ℕ) ^ i : ℝ) * 1) := by
    intro i hi
    dsimp [pFn]
    rw [dif_pos hi]
    exact (Classical.choose_spec (exists_prime_in_interval i hi)).2.2
  let a0 : ℕ := ∏ i : J0, pFn i.1
  have ha0_pos : 0 < a0 := by
    dsimp [a0]
    apply Finset.prod_pos
    intro ⟨i, hi⟩ _
    have hi1 : 1 ≤ i := by
      simp only [J0, Finset.mem_insert, Finset.mem_singleton] at hi
      omega
    exact (hpFn_prime i hi1).pos
  have ha0_le : (a0 : ℝ) ≤ Real.exp (7 * (2 : ℝ) ^ 19) := by
    have h1 : (a0 : ℝ) = ∏ i : J0, (pFn i.1 : ℝ) := by
      dsimp [a0]; push_cast; rfl
    rw [h1]
    have h2 : ∏ i : J0, (pFn i.1 : ℝ) ≤ ∏ _i : J0, Real.exp ((2 : ℝ) ^ 19) := by
      apply Finset.prod_le_prod₀
      · intro i _; exact Nat.cast_nonneg _
      · intro ⟨i, hi⟩ _
        have hi_bounds : 1 ≤ i ∧ i ≤ 19 := by
          simp only [J0, Finset.mem_insert, Finset.mem_singleton] at hi
          omega
        refine le_trans (hpFn_le i hi_bounds.1) (Real.exp_le_exp.mpr ?_)
        rw [mul_one]
        have hpow : (2 : ℕ) ^ i ≤ (2 : ℕ) ^ 19 := Nat.pow_le_pow_right (by norm_num) hi_bounds.2
        exact_mod_cast hpow
    refine le_trans h2 ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    have hcardJ0 : J0.card = 7 := by decide
    rw [hcardJ0, ← Real.exp_nat_mul]
    norm_num
  let Mq : ℕ := Nat.floor (Real.exp ((2 : ℝ) ^ 39)) + 1
  obtain ⟨q, hq_prime, hMq_lt_q, hq_le_2Mq⟩ := Nat.exists_prime_lt_and_le_two_mul Mq (by dsimp [Mq]; omega)
  have hq_gt_half : Real.exp ((2 : ℝ) ^ 39) < (q : ℝ) := by
    have h1 : Real.exp ((2 : ℝ) ^ 39) < (Mq : ℝ) := by
      dsimp [Mq]; push_cast; exact Nat.lt_floor_add_one _
    have h2 : (Mq : ℝ) < (q : ℝ) := by exact_mod_cast hMq_lt_q
    linarith
  have hq_le : (q : ℝ) ≤ 3 * Real.exp ((2 : ℝ) ^ 39) := by
    have h1 : (Mq : ℝ) ≤ Real.exp ((2 : ℝ) ^ 39) + 1 := by
      dsimp [Mq]; push_cast; linarith [Nat.floor_le (Real.exp_pos ((2 : ℝ) ^ 39)).le]
    have h2 : (q : ℝ) ≤ 2 * (Mq : ℝ) := by exact_mod_cast hq_le_2Mq
    have h3 : (2 : ℝ) ≤ Real.exp ((2 : ℝ) ^ 39) := by
      have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      exact le_trans hexp1.le (Real.exp_le_exp.mpr (by norm_num))
    linarith
  have hn1 : 1 ≤ a0 * q := by
    have := hq_prime.two_le
    nlinarith
  have hn3x : ((a0 * q : ℕ) : ℝ) ≤ 3 * x0 := by
    push_cast
    have hprod : (a0 : ℝ) * (q : ℝ) ≤ Real.exp (7 * (2 : ℝ) ^ 19) * (3 * Real.exp ((2 : ℝ) ^ 39)) :=
      mul_le_mul ha0_le hq_le (Nat.cast_nonneg q) (Real.exp_pos _).le
    refine le_trans hprod ?_
    have hcomb : Real.exp (7 * (2 : ℝ) ^ 19) * (3 * Real.exp ((2 : ℝ) ^ 39)) =
        3 * Real.exp (7 * (2 : ℝ) ^ 19 + (2 : ℝ) ^ 39) := by
      rw [mul_left_comm, ← Real.exp_add]
    rw [hcomb]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    dsimp [L]
    norm_num
  have hmain := (hspec (a0 * q) hn1 hn3x).1.2
  have hcard1 : (a0 * q).primeFactors.card = 1 := by
    refine (hmain ?_).2
    have hge1_ne0 : ∀ y : ℝ, (1 : ℝ) ≤ y → y ≠ 0 := fun y hy => by linarith
    refine hge1_ne0 _ ?_
    dsimp only
    refine le_trans ?_ (Finset.single_le_sum (a := 7) ?_ ?_)
    · refine le_trans ?_ (Finset.single_le_sum (a := J0) ?_ ?_)
      · refine le_trans ?_ (Finset.single_le_sum (a := a0) ?_ ?_)
        · refine le_trans ?_ (Finset.single_le_sum (a := 1) ?_ ?_)
          · have hdiv : a0 * q / a0 = q := Nat.mul_div_right q ha0_pos
            rw [hdiv, Nat.div_one]
            have hcond_cJ : 1 ≤ (1 : ℕ) ∧ ((1 : ℕ) : ℝ) ≤ x0 ^ (1 / 5 : ℝ) ∧
                1 ∣ q ∧ Nat.Prime q ∧ x0 ^ (1 / 2 : ℝ) < (q : ℝ) := by
              refine ⟨le_refl 1, ?_, one_dvd q, hq_prime, ?_⟩
              · rw [hx_fifth]; norm_num
              · rw [hx_half]; exact hq_gt_half
            rw [if_pos hcond_cJ]
            have hcond_cstar : Squarefree (1 : ℕ) ∧ (1 : ℕ).primeFactors.card = 1 - 1 - 7 ∧
                Nat.Coprime 1 (Int.natAbs 1) ∧ ((1 : ℕ) : ℝ) ≤ x0 ^ (1 / 5 : ℝ) ∧
                (∀ i ∈ J0 ∪
                  (Finset.Icc 1 19).filter (fun i => (∀ j ∈ J0, i < j ∨ j + 3 ≤ i) ∧ ∃ j ∈ J0, i < j),
                  ((Finset.range (1 + 1)).filter (fun p => Nat.Prime p ∧
                    Real.exp (((2 : ℕ) ^ (i - 1) : ℝ) * 1) < (p : ℝ) ∧
                    (p : ℝ) ≤ Real.exp (((2 : ℕ) ^ i : ℝ) * 1) ∧ ¬ ((p : ℤ) ∣ 1) ∧ p ∣ 1)).card = 0) ∧
                (∀ k' ∈ Finset.Icc 7 (7 - 1), ¬ ((∀ t ∈ Finset.range k',
                  Nat.rec (motive := fun _ => ℕ)
                    (sInf {h : ℕ | h ∈ J0 ∪ (Finset.Icc 1 19).filter (fun i => 1 ≤
                      ((Finset.range (1 + 1)).filter (fun p => Nat.Prime p ∧
                        Real.exp (((2 : ℕ) ^ (i - 1) : ℝ) * 1) < (p : ℝ) ∧
                        (p : ℝ) ≤ Real.exp (((2 : ℕ) ^ i : ℝ) * 1) ∧ ¬ ((p : ℤ) ∣ 1) ∧ p ∣ 1)).card)})
                    (fun _ gt => sInf {h : ℕ | h ∈ J0 ∪ (Finset.Icc 1 19).filter (fun i => 1 ≤
                      ((Finset.range (1 + 1)).filter (fun p => Nat.Prime p ∧
                        Real.exp (((2 : ℕ) ^ (i - 1) : ℝ) * 1) < (p : ℝ) ∧
                        (p : ℝ) ≤ Real.exp (((2 : ℕ) ^ i : ℝ) * 1) ∧ ¬ ((p : ℤ) ∣ 1) ∧ p ∣ 1)).card) ∧ gt + 3 ≤ h})
                    t ∈ J0 ∪ (Finset.Icc 1 19).filter (fun i => 1 ≤
                      ((Finset.range (1 + 1)).filter (fun p => Nat.Prime p ∧
                        Real.exp (((2 : ℕ) ^ (i - 1) : ℝ) * 1) < (p : ℝ) ∧
                        (p : ℝ) ≤ Real.exp (((2 : ℕ) ^ i : ℝ) * 1) ∧ ¬ ((p : ℤ) ∣ 1) ∧ p ∣ 1)).card)) ∧
                  Nat.rec (motive := fun _ => ℕ)
                    (sInf {h : ℕ | h ∈ J0 ∪ (Finset.Icc 1 19).filter (fun i => 1 ≤
                      ((Finset.range (1 + 1)).filter (fun p => Nat.Prime p ∧
                        Real.exp (((2 : ℕ) ^ (i - 1) : ℝ) * 1) < (p : ℝ) ∧
                        (p : ℝ) ≤ Real.exp (((2 : ℕ) ^ i : ℝ) * 1) ∧ ¬ ((p : ℤ) ∣ 1) ∧ p ∣ 1)).card)})
                    (fun _ gt => sInf {h : ℕ | h ∈ J0 ∪ (Finset.Icc 1 19).filter (fun i => 1 ≤
                      ((Finset.range (1 + 1)).filter (fun p => Nat.Prime p ∧
                        Real.exp (((2 : ℕ) ^ (i - 1) : ℝ) * 1) < (p : ℝ) ∧
                        (p : ℝ) ≤ Real.exp (((2 : ℕ) ^ i : ℝ) * 1) ∧ ¬ ((p : ℤ) ∣ 1) ∧ p ∣ 1)).card) ∧ gt + 3 ≤ h})
                    (k' - 1) ≤ 19)) := by
              refine ⟨squarefree_one, by simp, by decide, ?_, ?_, ?_⟩
              · rw [hx_fifth]; norm_num
              · intro i _
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro p _ hpp
                exact hpp.1.not_dvd_one hpp.2.2.2.2
              · intro k' hk'
                simp only [Finset.mem_Icc] at hk'
                omega
            rw [if_pos hcond_cstar]
          · intro d _
            split_ifs <;> norm_num
          · exact Finset.mem_range.mpr (by rw [Nat.mul_div_right q ha0_pos]; have := hq_prime.two_le; omega)
        · intro a _
          apply Finset.sum_nonneg
          intro d _
          split_ifs <;> norm_num
        · rw [Finset.mem_filter]
          refine ⟨?_, dvd_mul_right a0 q⟩
          rw [Finset.mem_image]
          refine ⟨fun i => pFn i.1, ?_, rfl⟩
          rw [Fintype.mem_piFinset]
          intro ⟨i, hi⟩
          have hi1 : 1 ≤ i := by
            simp only [J0, Finset.mem_insert, Finset.mem_singleton] at hi
            omega
          rw [Finset.mem_filter, Finset.mem_range]
          refine ⟨?_, hpFn_prime i hi1, hpFn_gt i hi1, hpFn_le i hi1, ?_⟩
          · dsimp only
            have hfl : pFn i ≤ Nat.floor (Real.exp (((2 : ℕ) ^ i : ℝ) * 1)) :=
              Nat.le_floor (hpFn_le i hi1)
            omega
          · intro hdvd
            have h1 : pFn i ∣ 1 := by exact_mod_cast hdvd
            exact (hpFn_prime i hi1).not_dvd_one h1
      · intro J _
        apply Finset.sum_nonneg
        intro a _
        apply Finset.sum_nonneg
        intro d _
        split_ifs <;> norm_num
      · rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨by decide, by decide⟩, by decide⟩
    · intro k _
      apply Finset.sum_nonneg
      intro J _
      apply Finset.sum_nonneg
      intro a _
      apply Finset.sum_nonneg
      intro d _
      split_ifs <;> norm_num
    · decide
  have h1_mem : (1 : ℕ) ∈ J0 := by decide
  have hp1_dvd : pFn 1 ∣ a0 := by
    dsimp [a0]
    exact Finset.dvd_prod_of_mem (fun i : J0 => pFn i.1) (Finset.mem_univ ⟨1, h1_mem⟩)
  have hp1_ne_q : pFn 1 ≠ q := by
    intro heq
    have hle : (pFn 1 : ℝ) ≤ Real.exp 2 := by
      have := hpFn_le 1 (le_refl 1)
      norm_num at this
      exact this
    have hlt : Real.exp 2 < Real.exp ((2 : ℝ) ^ 39) := Real.exp_lt_exp.mpr (by norm_num)
    rw [heq] at hle
    linarith
  have hsub : ({pFn 1, q} : Finset ℕ) ⊆ (a0 * q).primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | hEq
    · exact Nat.mem_primeFactors.mpr ⟨hpFn_prime 1 (le_refl 1), dvd_mul_of_dvd_left hp1_dvd q, by omega⟩
    · rw [hEq]; exact Nat.mem_primeFactors.mpr ⟨hq_prime, dvd_mul_left q a0, by omega⟩
  have hge2 : 2 ≤ (a0 * q).primeFactors.card := by
    calc 2 = ({pFn 1, q} : Finset ℕ).card := (Finset.card_pair hp1_ne_q).symm
      _ ≤ (a0 * q).primeFactors.card := Finset.card_le_card hsub
  omega
