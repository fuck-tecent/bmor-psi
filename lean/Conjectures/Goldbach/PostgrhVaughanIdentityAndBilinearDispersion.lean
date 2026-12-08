import Mathlib

theorem vauA_mu_sum (k : ℕ) :
    ∑ d ∈ k.divisors, ArithmeticFunction.moebius d = if k = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f k) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  exact h

theorem vauA_part1 : ∀ (U V n : ℕ), 1 ≤ U → 1 ≤ V → 1 ≤ n → ArithmeticFunction.vonMangoldt n = (if n ≤ U then ArithmeticFunction.vonMangoldt n else 0) + Finset.sum ((Nat.divisors n).filter (fun d => d ≤ V)) (fun d => ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log (((n / d : ℕ) : ℝ))) - Finset.sum ((Nat.divisors n).filter (fun k => k ≤ U)) (fun k => Finset.sum ((Nat.divisors (n / k)).filter (fun d => d ≤ V)) (fun d => ArithmeticFunction.vonMangoldt k * ((ArithmeticFunction.moebius d : ℤ) : ℝ))) - Finset.sum ((Nat.divisors n).filter (fun k => U < k ∧ V < n / k)) (fun k => ArithmeticFunction.vonMangoldt k * Finset.sum ((Nat.divisors (n / k)).filter (fun d => d ≤ V)) (fun d => ((ArithmeticFunction.moebius d : ℤ) : ℝ))) := by
  intro U V n hU hV hn
  have hn0 : n ≠ 0 := by omega
  set F : ℕ → ℝ := fun j => Finset.sum ((Nat.divisors j).filter (fun d => d ≤ V))
    (fun d => ((ArithmeticFunction.moebius d : ℤ) : ℝ)) with hF
  set g : ℕ → ℝ := fun k => ArithmeticFunction.vonMangoldt k * F (n / k) with hg
  have hFs : ∀ j, 1 ≤ j → j ≤ V → F j = if j = 1 then 1 else 0 := by
    intro j hj1 hjV
    have hset : (Nat.divisors j).filter (fun d => d ≤ V) = j.divisors := by
      apply Finset.filter_true_of_mem
      intro d hd
      have := Nat.divisor_le hd
      omega
    simp only [hF, hset]
    have hc : ((∑ d ∈ j.divisors, ArithmeticFunction.moebius d : ℤ) : ℝ) =
        ((if j = 1 then 1 else 0 : ℤ) : ℝ) := by rw [vauA_mu_sum]
    push_cast at hc
    rw [hc]
  have hA : Finset.sum ((Nat.divisors n).filter (fun d => d ≤ V)) (fun d => ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log (((n / d : ℕ) : ℝ))) = ∑ k ∈ n.divisors, g k := by
    calc _ = ∑ d ∈ (Nat.divisors n).filter (fun d => d ≤ V), ∑ k ∈ (n / d).divisors,
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt k := by
          refine Finset.sum_congr rfl (fun d _ => ?_)
          rw [← Finset.mul_sum, ArithmeticFunction.vonMangoldt_sum]
      _ = ∑ k ∈ n.divisors, ∑ d ∈ (Nat.divisors (n / k)).filter (fun d => d ≤ V),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt k := by
          refine Finset.sum_comm' (fun d k => ?_)
          simp only [Finset.mem_filter, Nat.mem_divisors]
          constructor
          · rintro ⟨⟨⟨hdn, _⟩, hdV⟩, hkd, _⟩
            have h := (Nat.dvd_div_iff_mul_dvd hdn).mp hkd
            have h' : k * d ∣ n := by rwa [mul_comm]
            have hkn : k ∣ n := Dvd.dvd.trans (Dvd.intro d rfl) h'
            have hk0 : 0 < k := Nat.pos_of_dvd_of_pos hkn (by omega)
            have hnk : 0 < n / k := Nat.div_pos (Nat.le_of_dvd (by omega) hkn) hk0
            exact ⟨⟨⟨Nat.dvd_div_of_mul_dvd h', by omega⟩, hdV⟩, ⟨hkn, hn0⟩⟩
          · rintro ⟨⟨⟨hdk, _⟩, hdV⟩, hkn, _⟩
            have h := (Nat.dvd_div_iff_mul_dvd hkn).mp hdk
            have h' : d * k ∣ n := by rwa [mul_comm]
            have hdn : d ∣ n := Dvd.dvd.trans (Dvd.intro k rfl) h'
            have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
            have hnd : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hd0
            exact ⟨⟨⟨hdn, hn0⟩, hdV⟩, ⟨Nat.dvd_div_of_mul_dvd h', by omega⟩⟩
      _ = ∑ k ∈ n.divisors, g k := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          simp only [hg, hF, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun d _ => by ring)
  have hT3 : Finset.sum ((Nat.divisors n).filter (fun k => k ≤ U)) (fun k => Finset.sum ((Nat.divisors (n / k)).filter (fun d => d ≤ V)) (fun d => ArithmeticFunction.vonMangoldt k * ((ArithmeticFunction.moebius d : ℤ) : ℝ))) = ∑ k ∈ n.divisors, if k ≤ U then g k else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [hg, hF, Finset.mul_sum]
  have hT4 : Finset.sum ((Nat.divisors n).filter (fun k => U < k ∧ V < n / k)) (fun k => ArithmeticFunction.vonMangoldt k * Finset.sum ((Nat.divisors (n / k)).filter (fun d => d ≤ V)) (fun d => ((ArithmeticFunction.moebius d : ℤ) : ℝ))) = ∑ k ∈ n.divisors, if U < k ∧ V < n / k then g k else 0 := by
    simp only [Finset.sum_filter, hg, hF]
  have hR : ∑ k ∈ n.divisors, (if U < k ∧ n / k ≤ V then g k else 0) = if n ≤ U then 0 else ArithmeticFunction.vonMangoldt n := by
    split_ifs with hnU
    · refine Finset.sum_eq_zero (fun k hk => ?_)
      have := Nat.divisor_le hk
      rw [if_neg (by omega)]
    · rw [Finset.sum_eq_single n]
      · rw [if_pos ⟨by omega, by rw [Nat.div_self (by omega)]; omega⟩]
        simp only [hg]
        rw [Nat.div_self (by omega), hFs 1 le_rfl hV]
        simp
      · intro k hk hkn
        split_ifs with h
        · have hkd := Nat.dvd_of_mem_divisors hk
          have hk0 : 0 < k := Nat.pos_of_mem_divisors hk
          have hq1 : 1 ≤ n / k := Nat.div_pos (Nat.divisor_le hk) hk0
          simp only [hg]
          rw [hFs (n / k) hq1 h.2]
          have hne : n / k ≠ 1 := by
            intro h1
            apply hkn
            have := Nat.div_mul_cancel hkd
            rw [h1, one_mul] at this
            exact this
          simp [hne]
        · rfl
      · intro h; exact absurd (Nat.mem_divisors_self n hn0) h
  have hsplit : ∑ k ∈ n.divisors, g k = (∑ k ∈ n.divisors, if k ≤ U then g k else 0) + (∑ k ∈ n.divisors, if U < k ∧ V < n / k then g k else 0) + ∑ k ∈ n.divisors, (if U < k ∧ n / k ≤ V then g k else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    split_ifs <;> first | (exfalso; omega) | ring
  rw [hA, hT3, hT4, hsplit, hR]
  split_ifs <;> ring

theorem vauA_orth (q m N : ℕ) (b : ℕ → ℂ) (hq : 1 ≤ q) (hNq : N < q) (hm : Nat.Coprime m q) :
    ∑ r ∈ Finset.range q, ‖∑ n ∈ Finset.Icc 1 N, b n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((r * m * n : ℕ) : ℂ) / (q : ℂ)))‖ ^ 2 = (q : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 := by
  have hq0 : q ≠ 0 := by omega
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / q) with hζ
  have hprim : IsPrimitiveRoot ζ q := Complex.isPrimitiveRoot_exp q hq0
  have hnorm : ‖ζ‖ = 1 := hprim.norm'_eq_one hq0
  have hexp : ∀ r n : ℕ, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((r * m * n : ℕ) : ℂ) / (q : ℂ))) = (ζ ^ (m * n)) ^ r := by
    intro r n
    rw [← pow_mul, hζ, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  set z : ℕ → ℂ := fun n => ζ ^ (m * n) with hz
  have hzn : ∀ n, ‖z n‖ = 1 := by intro n; simp [hz, norm_pow, hnorm]
  have hzc : ∀ n, z n * (starRingEnd ℂ) (z n) = 1 := by
    intro n; rw [Complex.mul_conj', hzn]; simp
  have hzq : ∀ n, z n ^ q = 1 := by
    intro n; simp only [hz]; rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
  have hmod : ∀ k, ζ ^ k = ζ ^ (k % q) := by
    intro k
    conv_lhs => rw [← Nat.mod_add_div k q]
    rw [pow_add, pow_mul, hprim.pow_eq_one, one_pow, mul_one]
  have hzinj : ∀ n ∈ Finset.Icc 1 N, ∀ n' ∈ Finset.Icc 1 N, z n = z n' → n = n' := by
    intro n hn n' hn' h
    simp only [hz] at h
    rw [hmod (m * n), hmod (m * n')] at h
    have h1 := hprim.pow_inj (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h
    have h2 : n ≡ n' [MOD q] := Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.symm hm) h1
    have hn1 := (Finset.mem_Icc.mp hn).2
    have hn2 := (Finset.mem_Icc.mp hn').2
    unfold Nat.ModEq at h2
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
  have horth : ∀ n ∈ Finset.Icc 1 N, ∀ n' ∈ Finset.Icc 1 N, ∑ r ∈ Finset.range q, (z n * (starRingEnd ℂ) (z n')) ^ r = if n = n' then (q : ℂ) else 0 := by
    intro n hn n' hn'
    split_ifs with h
    · subst h
      simp [hzc n]
    · have hw1 : (z n * (starRingEnd ℂ) (z n')) ^ q = 1 := by
        rw [mul_pow, ← map_pow, hzq, hzq, map_one, one_mul]
      have hwne : z n * (starRingEnd ℂ) (z n') ≠ 1 := by
        intro hw
        apply h
        apply hzinj n hn n' hn'
        calc z n = z n * (z n' * (starRingEnd ℂ) (z n')) := by rw [hzc, mul_one]
          _ = (z n * (starRingEnd ℂ) (z n')) * z n' := by ring
          _ = z n' := by rw [hw, one_mul]
      have := geom_sum_mul (z n * (starRingEnd ℂ) (z n')) q
      rw [hw1, sub_self] at this
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hwne)
  have hB : ∀ r : ℕ, (∑ n ∈ Finset.Icc 1 N, b n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((r * m * n : ℕ) : ℂ) / (q : ℂ)))) = ∑ n ∈ Finset.Icc 1 N, b n * z n ^ r := by
    intro r; refine Finset.sum_congr rfl (fun n _ => ?_); rw [hexp]
  simp only [hB]
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj']
  calc ∑ r ∈ Finset.range q, (∑ n ∈ Finset.Icc 1 N, b n * z n ^ r) * (starRingEnd ℂ) (∑ n ∈ Finset.Icc 1 N, b n * z n ^ r)
      = ∑ r ∈ Finset.range q, ∑ n ∈ Finset.Icc 1 N, ∑ n' ∈ Finset.Icc 1 N, (b n * (starRingEnd ℂ) (b n')) * (z n * (starRingEnd ℂ) (z n')) ^ r := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [map_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl (fun n' _ => ?_))
        rw [map_mul, map_pow, mul_pow]; ring
    _ = ∑ n ∈ Finset.Icc 1 N, ∑ n' ∈ Finset.Icc 1 N, (b n * (starRingEnd ℂ) (b n')) * ∑ r ∈ Finset.range q, (z n * (starRingEnd ℂ) (z n')) ^ r := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun n' _ => ?_)
        rw [Finset.mul_sum]
    _ = ∑ n ∈ Finset.Icc 1 N, ∑ n' ∈ Finset.Icc 1 N, (b n * (starRingEnd ℂ) (b n')) * (if n = n' then (q : ℂ) else 0) := by
        refine Finset.sum_congr rfl (fun n hn => Finset.sum_congr rfl (fun n' hn' => ?_))
        rw [horth n hn n' hn']
    _ = (q : ℂ) * ∑ n ∈ Finset.Icc 1 N, b n * (starRingEnd ℂ) (b n) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun n hn => ?_)
        simp only [mul_ite, mul_zero]
        rw [Finset.sum_ite_eq, if_pos hn]
        ring

theorem vauA_part2 : ∀ (q M N : ℕ) (a b : ℕ → ℂ), 1 ≤ q → N < q → let Mcop : Finset ℕ := (Finset.Icc 1 M).filter (fun m => Nat.Coprime m q); Finset.sum (Finset.range q) (fun r => ‖Finset.sum Mcop (fun m => Finset.sum (Finset.Icc 1 N) (fun n => a m * b n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((r * m * n : ℕ) : ℂ) / (q : ℂ)))))‖ ^ 2) ≤ (q : ℝ) * (M : ℝ) * (Finset.sum Mcop (fun m => ‖a m‖ ^ 2)) * (Finset.sum (Finset.Icc 1 N) (fun n => ‖b n‖ ^ 2)) := by
  intro q M N a b hq hNq Mcop
  set B : ℕ → ℕ → ℂ := fun r m => ∑ n ∈ Finset.Icc 1 N, b n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((r * m * n : ℕ) : ℂ) / (q : ℂ))) with hBdef
  have hS : ∀ r : ℕ, (Finset.sum Mcop (fun m => Finset.sum (Finset.Icc 1 N) (fun n => a m * b n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((r * m * n : ℕ) : ℂ) / (q : ℂ)))))) = ∑ m ∈ Mcop, a m * B r m := by
    intro r
    refine Finset.sum_congr rfl (fun m _ => ?_)
    simp only [hBdef, Finset.mul_sum, mul_assoc]
  have hCS : ∀ r : ℕ, ‖∑ m ∈ Mcop, a m * B r m‖ ^ 2 ≤ (∑ m ∈ Mcop, ‖a m‖ ^ 2) * ∑ m ∈ Mcop, ‖B r m‖ ^ 2 := by
    intro r
    have h1 : ‖∑ m ∈ Mcop, a m * B r m‖ ≤ ∑ m ∈ Mcop, ‖a m‖ * ‖B r m‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      exact Finset.sum_congr rfl (fun m _ => norm_mul _ _)
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Mcop (fun m => ‖a m‖) (fun m => ‖B r m‖)
    calc ‖∑ m ∈ Mcop, a m * B r m‖ ^ 2 ≤ (∑ m ∈ Mcop, ‖a m‖ * ‖B r m‖) ^ 2 := by
          gcongr
      _ ≤ _ := h2
  have hBsum : ∀ m ∈ Mcop, ∑ r ∈ Finset.range q, ‖B r m‖ ^ 2 = (q : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 := by
    intro m hm
    have hcop : Nat.Coprime m q := (Finset.mem_filter.mp hm).2
    exact vauA_orth q m N b hq hNq hcop
  have hcard : (Mcop.card : ℝ) ≤ M := by
    have : Mcop.card ≤ M := (Finset.card_filter_le _ _).trans (by simp)
    exact_mod_cast this
  have hA0 : 0 ≤ ∑ m ∈ Mcop, ‖a m‖ ^ 2 := Finset.sum_nonneg (fun m _ => by positivity)
  have hB0 : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 := Finset.sum_nonneg (fun n _ => by positivity)
  calc Finset.sum (Finset.range q) (fun r => ‖Finset.sum Mcop (fun m => Finset.sum (Finset.Icc 1 N) (fun n => a m * b n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((r * m * n : ℕ) : ℂ) / (q : ℂ)))))‖ ^ 2) = ∑ r ∈ Finset.range q, ‖∑ m ∈ Mcop, a m * B r m‖ ^ 2 := by
        refine Finset.sum_congr rfl (fun r _ => by rw [hS r])
    _ ≤ ∑ r ∈ Finset.range q, (∑ m ∈ Mcop, ‖a m‖ ^ 2) * ∑ m ∈ Mcop, ‖B r m‖ ^ 2 := Finset.sum_le_sum (fun r _ => hCS r)
    _ = (∑ m ∈ Mcop, ‖a m‖ ^ 2) * ∑ m ∈ Mcop, ∑ r ∈ Finset.range q, ‖B r m‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (∑ m ∈ Mcop, ‖a m‖ ^ 2) * (Mcop.card * ((q : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2)) := by
        rw [Finset.sum_congr rfl hBsum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (∑ m ∈ Mcop, ‖a m‖ ^ 2) * (M * ((q : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2)) := by
        gcongr
    _ = (q : ℝ) * (M : ℝ) * (Finset.sum Mcop (fun m => ‖a m‖ ^ 2)) * (Finset.sum (Finset.Icc 1 N) (fun n => ‖b n‖ ^ 2)) := by
        ring


theorem Conjectures.Goldbach.PostgrhVaughanIdentityAndBilinearDispersion : ((∀ (U V n : ℕ), 1 ≤ U → 1 ≤ V → 1 ≤ n → ArithmeticFunction.vonMangoldt n = (if n ≤ U then ArithmeticFunction.vonMangoldt n else 0) + Finset.sum ((Nat.divisors n).filter (fun d => d ≤ V)) (fun d => ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log (((n / d : ℕ) : ℝ))) - Finset.sum ((Nat.divisors n).filter (fun k => k ≤ U)) (fun k => Finset.sum ((Nat.divisors (n / k)).filter (fun d => d ≤ V)) (fun d => ArithmeticFunction.vonMangoldt k * ((ArithmeticFunction.moebius d : ℤ) : ℝ))) - Finset.sum ((Nat.divisors n).filter (fun k => U < k ∧ V < n / k)) (fun k => ArithmeticFunction.vonMangoldt k * Finset.sum ((Nat.divisors (n / k)).filter (fun d => d ≤ V)) (fun d => ((ArithmeticFunction.moebius d : ℤ) : ℝ)))) ∧ (∀ (q M N : ℕ) (a b : ℕ → ℂ), 1 ≤ q → N < q → let Mcop : Finset ℕ := (Finset.Icc 1 M).filter (fun m => Nat.Coprime m q); Finset.sum (Finset.range q) (fun r => ‖Finset.sum Mcop (fun m => Finset.sum (Finset.Icc 1 N) (fun n => a m * b n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((r * m * n : ℕ) : ℂ) / (q : ℂ)))))‖ ^ 2) ≤ (q : ℝ) * (M : ℝ) * (Finset.sum Mcop (fun m => ‖a m‖ ^ 2)) * (Finset.sum (Finset.Icc 1 N) (fun n => ‖b n‖ ^ 2)))) := by
  exact ⟨vauA_part1, vauA_part2⟩
