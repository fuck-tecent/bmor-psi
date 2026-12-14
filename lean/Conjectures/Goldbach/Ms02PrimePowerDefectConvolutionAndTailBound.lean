import Mathlib

theorem Conjectures.Goldbach.Ms02PrimePowerDefectConvolutionAndTailBound : (letI := Classical.propDecidable;
∃ C_h : ℝ, 0 < C_h ∧
  ∀ (g b : ℕ → ℂ),
    g 1 = 1 → b 1 = 1 →
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → g (m * n) = g m * g n) →
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → b (m * n) = b m * b n) →
    (∀ p : ℕ, p.Prime → b p = g p) →
    (∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1 ∧ ‖b n‖ ≤ 1) →
    let h : ℕ → ℂ := fun n =>
      if 1 ≤ n then
        n.primeFactors.prod (fun p =>
          let j : ℕ := n.factorization p
          g (p ^ j) - b p * g (p ^ (j - 1)))
      else 0
    (∀ p : ℕ, p.Prime → h p = 0) ∧
    (∀ n : ℕ, 1 ≤ n → (Nat.divisors n).sum (fun d => b (n / d) * h d) = g n) ∧
    (∀ N : ℕ, 1 ≤ N →
      (Finset.Icc 1 N).sum (fun n => ‖h n‖ * (n : ℝ) ^ (- (3 / 4 : ℝ))) ≤ C_h) ∧
    (∀ (N : ℕ) (W : ℝ), 1 ≤ N → 1 ≤ W →
      (((Finset.Icc (1 : ℕ) N).filter (fun d : ℕ => W < (d : ℝ))).sum
        (fun d : ℕ => ‖h d‖ / (d : ℝ))) ≤
        C_h * W ^ (- (1 / 4 : ℝ)))) := by
  set c0 : ℝ := 1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)) with hc0
  have hc0pos : 0 < c0 := by
    have : (2 : ℝ) ^ (-(3 / 4 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    linarith
  set Z : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ)) with hZ
  have hZs : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) := Real.summable_nat_rpow.mpr (by norm_num)
  refine ⟨Real.exp ((2 / c0) * Z), Real.exp_pos _, ?_⟩
  intro g b hg1 hb1 hgm hbm hbp hbd h
  have hdef : h = (letI := Classical.propDecidable; fun n =>
      if 1 ≤ n then
        n.primeFactors.prod (fun p =>
          let j : ℕ := n.factorization p
          g (p ^ j) - b p * g (p ^ (j - 1)))
      else 0) := rfl
  clear_value h
  have hfac : ∀ n, 1 ≤ n → h n = n.factorization.prod
      (fun p j => g (p ^ j) - b p * g (p ^ (j - 1))) := by
    intro n hn
    rw [hdef]; dsimp only; rw [if_pos hn]
    exact (Nat.prod_factorization_eq_prod_primeFactors (fun p j => g (p ^ j) - b p * g (p ^ (j - 1)))).symm
  have hpp : ∀ p j, p.Prime → 1 ≤ j → h (p ^ j) = g (p ^ j) - b p * g (p ^ (j - 1)) := by
    intro p j hp hj
    rw [hdef]; dsimp only
    rw [if_pos (Nat.one_le_pow _ _ hp.pos), Nat.primeFactors_prime_pow (by omega) hp,
      Finset.prod_singleton, hp.factorization_pow, Finsupp.single_eq_same]
  have h1 : h 1 = 1 := by
    rw [hfac 1 le_rfl, Nat.factorization_one, Finsupp.prod_zero_index]
  have hmulh : ∀ m n, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → h (m * n) = h m * h n := by
    intro m n hm hn hmn
    rw [hfac _ (Nat.one_le_iff_ne_zero.mpr (by positivity)), hfac m hm, hfac n hn,
      Nat.factorization_mul (by omega) (by omega)]
    apply Finsupp.prod_add_index_of_disjoint
    rw [Nat.support_factorization, Nat.support_factorization]
    exact hmn.disjoint_primeFactors
  have hbpow : ∀ p k, 1 ≤ p → b (p ^ k) = b p ^ k := by
    intro p k hp
    induction k with
    | zero => simp [hb1]
    | succ k ih => rw [pow_succ, hbm _ _ (Nat.one_le_pow _ _ hp) hp, ih, pow_succ]
  have A : (∀ p : ℕ, p.Prime → h p = 0) ∧
      (∀ n : ℕ, 1 ≤ n → (Nat.divisors n).sum (fun d => b (n / d) * h d) = g n) := by
    refine ⟨?_, ?_⟩
    · intro p hp
      have := hpp p 1 hp le_rfl
      simp only [pow_one, Nat.sub_self, pow_zero, hg1, mul_one, hbp p hp, sub_self] at this
      exact this
    · let B : ArithmeticFunction ℂ := ⟨fun n => if n = 0 then 0 else b n, by simp⟩
      let H : ArithmeticFunction ℂ := ⟨fun n => if n = 0 then 0 else h n, by simp⟩
      let G : ArithmeticFunction ℂ := ⟨fun n => if n = 0 then 0 else g n, by simp⟩
      have hB : ∀ n, B n = if n = 0 then 0 else b n := fun n => rfl
      have hH : ∀ n, H n = if n = 0 then 0 else h n := fun n => rfl
      have hG : ∀ n, G n = if n = 0 then 0 else g n := fun n => rfl
      have mB : B.IsMultiplicative := by
        refine ⟨by simp [hB, hb1], ?_⟩
        intro m n hmn
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp [hB]
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [hB]
        simp only [hB, Nat.mul_eq_zero, (Nat.pos_iff_ne_zero.mp hm), (Nat.pos_iff_ne_zero.mp hn),
          or_self, if_false]
        exact hbm m n hm hn
      have mH : H.IsMultiplicative := by
        refine ⟨by simp [hH, h1], ?_⟩
        intro m n hmn
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp [hH]
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [hH]
        simp only [hH, Nat.mul_eq_zero, (Nat.pos_iff_ne_zero.mp hm), (Nat.pos_iff_ne_zero.mp hn),
          or_self, if_false]
        exact hmulh m n hm hn hmn
      have mG : G.IsMultiplicative := by
        refine ⟨by simp [hG, hg1], ?_⟩
        intro m n hmn
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp [hG]
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [hG]
        simp only [hG, Nat.mul_eq_zero, (Nat.pos_iff_ne_zero.mp hm), (Nat.pos_iff_ne_zero.mp hn),
          or_self, if_false]
        exact hgm m n hm hn hmn
      have hconv : ∀ n, (B * H) n = ∑ d ∈ n.divisors, B (n / d) * H d := by
        intro n
        rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (fun x y => B x * H y)]
      have key : B * H = G := by
        rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ (mB.mul mH) _ mG]
        intro p k hp
        rw [hconv, Nat.sum_divisors_prime_pow hp]
        have hp1 : 1 ≤ p := hp.one_lt.le
        have term : ∀ i ∈ Finset.range (k + 1), B (p ^ k / p ^ i) * H (p ^ i) =
            b p ^ (k - i) * (if i = 0 then 1 else g (p ^ i) - b p * g (p ^ (i - 1))) := by
          intro i hi
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [hB, hH, Nat.pow_div hik hp.pos, if_neg (by positivity), if_neg (by positivity),
            hbpow p _ hp1]
          split_ifs with h0
          · subst h0; simp [h1]
          · rw [hpp p i hp (by omega)]
        rw [Finset.sum_congr rfl term, hG, if_neg (by positivity)]
        clear term
        induction k with
        | zero => simp [hg1]
        | succ k ih =>
          rw [Finset.sum_range_succ, if_neg (by omega), Nat.sub_self, pow_zero, one_mul,
            Nat.add_sub_cancel]
          have e : ∑ x ∈ Finset.range (k + 1), b p ^ (k + 1 - x) *
              (if x = 0 then 1 else g (p ^ x) - b p * g (p ^ (x - 1))) =
              b p * ∑ x ∈ Finset.range (k + 1), b p ^ (k - x) *
              (if x = 0 then 1 else g (p ^ x) - b p * g (p ^ (x - 1))) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [show k + 1 - i = (k - i) + 1 by omega, pow_succ]
            ring
          rw [e, ih]
          ring
      intro n hn
      have this : (B * H) n = G n := by rw [key]
      rw [hconv, hG, if_neg (by omega)] at this
      rw [← this]
      apply Finset.sum_congr rfl
      intro d hd
      have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
      have hnd : n / d ≠ 0 := by
        have := Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd); omega
      rw [hB, hH, if_neg hd0, if_neg hnd]
  have h0 : h 0 = 0 := by rw [hdef]; simp
  have hp1 := A.1
  have hbd2 : ∀ p k, p.Prime → ‖h (p ^ k)‖ ≤ 2 := by
    intro p k hp
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [h1]
    rw [hpp p k hp hk]
    have e1 := (hbd (p ^ k) (Nat.one_le_pow _ _ hp.pos)).1
    have e2 := (hbd (p ^ (k - 1)) (Nat.one_le_pow _ _ hp.pos)).1
    have e3 := (hbd p hp.one_lt.le).2
    calc ‖g (p ^ k) - b p * g (p ^ (k - 1))‖ ≤ ‖g (p ^ k)‖ + ‖b p‖ * ‖g (p ^ (k - 1))‖ := by
          rw [← norm_mul]; exact norm_sub_le _ _
      _ ≤ 1 + 1 * 1 := by gcongr
      _ = 2 := by norm_num
  have hbd := hbd2
  set F : ℕ → ℝ := fun n => ‖h n‖ * (n : ℝ) ^ (-(3 / 4 : ℝ)) with hF
  have F0 : ∀ n, 0 ≤ F n := fun n => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have F1 : F 1 = 1 := by simp [hF, h1]
  have Fmul : ∀ {m n : ℕ}, Nat.Coprime m n → F (m * n) = F m * F n := by
    intro m n hmn
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [Nat.coprime_zero_left] at hmn; subst hmn; simp [F1]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.coprime_zero_right] at hmn; subst hmn; simp [F1]
    simp only [hF]
    rw [hmulh m n hm hn hmn, norm_mul, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    ring
  have Fpow : ∀ p k, p.Prime → F (p ^ k) ≤ 2 * ((p : ℝ) ^ (-(3 / 4 : ℝ))) ^ k := by
    intro p k hp
    simp only [hF]
    rw [Nat.cast_pow, ← Real.rpow_pow_comm (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hbd p k hp) (by positivity)
  have hr : ∀ p : ℕ, p.Prime → (p : ℝ) ^ (-(3 / 4 : ℝ)) ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
    intro p hp
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp.two_le) (by norm_num)
  have hr1 : ∀ p : ℕ, p.Prime → (p : ℝ) ^ (-(3 / 4 : ℝ)) < 1 := by
    intro p hp
    have := hr p hp
    linarith
  have hgeo : ∀ p : ℕ, p.Prime → Summable (fun k : ℕ => 2 * ((p : ℝ) ^ (-(3 / 4 : ℝ))) ^ k) := by
    intro p hp
    exact (summable_geometric_of_lt_one (by positivity) (hr1 p hp)).mul_left 2
  have hsum : ∀ {p : ℕ}, p.Prime → Summable (fun k : ℕ => ‖F (p ^ k)‖) := by
    intro p hp
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (hgeo p hp)
    rw [Real.norm_of_nonneg (F0 _)]
    exact Fpow p k hp
  have hloc : ∀ p : ℕ, p.Prime → ∑' k : ℕ, F (p ^ k) ≤ 1 + (2 / c0) * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro p hp
    have hs : Summable (fun k : ℕ => F (p ^ k)) := (hsum hp).of_norm
    set r : ℝ := (p : ℝ) ^ (-(3 / 4 : ℝ)) with hrdef
    have r0 : 0 ≤ r := by positivity
    have r1 := hr1 p hp
    have hs1 : Summable (fun k : ℕ => F (p ^ (k + 1))) := hs.comp_injective (add_left_injective 1)
    rw [hs.tsum_eq_zero_add, hs1.tsum_eq_zero_add]
    have hFp : F p = 0 := by simp [hF, hp1 p hp]
    simp only [pow_zero, F1, zero_add, pow_one, hFp]
    have hs2 : Summable (fun k : ℕ => F (p ^ (k + 1 + 1))) :=
      hs1.comp_injective (add_left_injective 1)
    have hg2 : Summable (fun k : ℕ => 2 * r ^ 2 * r ^ k) :=
      (summable_geometric_of_lt_one r0 r1).mul_left _
    have hle : ∑' k : ℕ, F (p ^ (k + 1 + 1)) ≤ ∑' k : ℕ, 2 * r ^ 2 * r ^ k := by
      refine hs2.tsum_le_tsum (fun k => ?_) hg2
      calc F (p ^ (k + 1 + 1)) ≤ 2 * r ^ (k + 1 + 1) := Fpow p _ hp
        _ = 2 * r ^ 2 * r ^ k := by ring
    rw [tsum_mul_left, tsum_geometric_of_lt_one r0 r1] at hle
    have hr2 : r ^ 2 = (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [hrdef, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    have hcr : c0 ≤ 1 - r := by have := hr p hp; linarith
    have hq : (1 - r)⁻¹ * c0 ≤ 1 := by
      rw [inv_mul_le_iff₀ (by linarith)]; linarith
    have key : 2 * r ^ 2 * (1 - r)⁻¹ ≤ (2 / c0) * r ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc0pos]
      calc 2 * r ^ 2 * (1 - r)⁻¹ * c0 = 2 * r ^ 2 * ((1 - r)⁻¹ * c0) := by ring
        _ ≤ 2 * r ^ 2 * 1 := mul_le_mul_of_nonneg_left hq (by positivity)
        _ = 2 * r ^ 2 := by ring
    rw [← hr2]
    linarith
  have hsumm : ∀ N : ℕ, Summable (fun m : N.smoothNumbers => F m) := fun N =>
    (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum F1 Fmul hsum N).1.of_norm
  have hprod : ∀ N : ℕ, ∑' m : N.smoothNumbers, F m = ∏ p ∈ N.primesBelow, ∑' k : ℕ, F (p ^ k) :=
    fun N => (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum F1 Fmul hsum N).2.tsum_eq
  have hbound : ∀ N : ℕ, ∏ p ∈ N.primesBelow, ∑' k : ℕ, F (p ^ k) ≤ Real.exp ((2 / c0) * Z) := by
    intro N
    calc ∏ p ∈ N.primesBelow, ∑' k : ℕ, F (p ^ k)
        ≤ ∏ p ∈ N.primesBelow, (1 + (2 / c0) * (p : ℝ) ^ (-(3 / 2 : ℝ))) :=
          Finset.prod_le_prod₀ (fun p _ => tsum_nonneg (fun k => F0 _))
            (fun p hp => hloc p (Nat.prime_of_mem_primesBelow hp))
      _ ≤ ∏ p ∈ N.primesBelow, Real.exp ((2 / c0) * (p : ℝ) ^ (-(3 / 2 : ℝ))) :=
          Finset.prod_le_prod₀ (fun p _ => by positivity)
            (fun p _ => by linarith [Real.add_one_le_exp ((2 / c0) * (p : ℝ) ^ (-(3 / 2 : ℝ)))])
      _ = Real.exp (∑ p ∈ N.primesBelow, (2 / c0) * (p : ℝ) ^ (-(3 / 2 : ℝ))) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp ((2 / c0) * Z) := by
          rw [Real.exp_le_exp, ← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hZs.sum_le_tsum _ (fun _ _ => by positivity)) (by positivity)
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, F n ≤ Real.exp ((2 / c0) * Z) := by
    intro N
    have hind : Summable ((N + 1).smoothNumbers.indicator F) :=
      summable_subtype_iff_indicator.mp (hsumm (N + 1))
    calc ∑ n ∈ Finset.Icc 1 N, F n = ∑ n ∈ Finset.Icc 1 N, (N + 1).smoothNumbers.indicator F n := by
          apply Finset.sum_congr rfl
          intro n hn
          rw [Set.indicator_of_mem]
          obtain ⟨h1n, hnN⟩ := Finset.mem_Icc.mp hn
          exact Nat.mem_smoothNumbers_of_lt (by omega) (by omega)
      _ ≤ ∑' n, (N + 1).smoothNumbers.indicator F n :=
          hind.sum_le_tsum _ (fun n _ => Set.indicator_nonneg (fun m _ => F0 m) n)
      _ = ∑' m : (N + 1).smoothNumbers, F m := (tsum_subtype _ _).symm
      _ = _ := hprod _
      _ ≤ _ := hbound _
  have P4 : ∀ (N : ℕ) (W : ℝ), 1 ≤ N → 1 ≤ W →
      (((Finset.Icc (1 : ℕ) N).filter (fun d : ℕ => W < (d : ℝ))).sum
        (fun d : ℕ => ‖h d‖ / (d : ℝ))) ≤
        Real.exp ((2 / c0) * Z) * W ^ (- (1 / 4 : ℝ)) := by
    intro N W hN hW
    have hW0 : 0 < W := by linarith
    calc (((Finset.Icc (1 : ℕ) N).filter (fun d : ℕ => W < (d : ℝ))).sum (fun d : ℕ => ‖h d‖ / (d : ℝ)))
        ≤ ((Finset.Icc (1 : ℕ) N).filter (fun d : ℕ => W < (d : ℝ))).sum (fun d => F d * W ^ (-(1 / 4 : ℝ))) := by
          apply Finset.sum_le_sum
          intro d hd
          have hWd : W < (d : ℝ) := (Finset.mem_filter.mp hd).2
          have hd0 : (0 : ℝ) < d := by linarith
          have hinv : (d : ℝ)⁻¹ = (d : ℝ) ^ (-(3 / 4 : ℝ)) * (d : ℝ) ^ (-(1 / 4 : ℝ)) := by
            rw [← Real.rpow_add hd0]; norm_num; rw [Real.rpow_neg_one]
          have hle : (d : ℝ) ^ (-(1 / 4 : ℝ)) ≤ W ^ (-(1 / 4 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hW0 hWd.le (by norm_num)
          rw [div_eq_mul_inv, hinv, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left hle (F0 d)
      _ = (((Finset.Icc (1 : ℕ) N).filter (fun d : ℕ => W < (d : ℝ))).sum F) * W ^ (-(1 / 4 : ℝ)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ n ∈ Finset.Icc 1 N, F n) * W ^ (-(1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun i _ _ => F0 i)) (by positivity)
      _ ≤ Real.exp ((2 / c0) * Z) * W ^ (-(1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right (hpart N) (by positivity)

  refine ⟨A.1, A.2, fun N _ => hpart N, ?_⟩
  intro N W hN hW
  convert P4 N W hN hW using 2
