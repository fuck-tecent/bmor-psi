import Mathlib

theorem Conjectures.Goldbach.Ms06SmoothMobiusInversionAndLocalTotientRatio : (letI := Classical.propDecidable;
(∀ (F : ℕ → ℝ) (u n : ℕ),
  1 ≤ n →
  let b : ℕ → ℝ := fun d =>
    (Nat.divisors d).sum (fun k => F k * (ArithmeticFunction.moebius (d / k) : ℝ))
  let s_u : ℕ := (n.primeFactors.filter (fun p => p ≤ u)).prod (fun p => p ^ (n.factorization p))
  (((Nat.divisors n).filter (fun d => ∀ p ∈ d.primeFactors, p ≤ u)).sum b) = F s_u) ∧
(∀ (p : ℕ) (F_pow : ℕ → ℝ),
  p.Prime →
  F_pow 0 = 1 →
  (∀ j : ℕ, 0 ≤ F_pow j ∧ F_pow j ≤ (((j + 1 : ℕ) : ℝ) ^ 2)) →
  let D_p : ℝ :=
    (1 - 1 / (p : ℝ)) * (∑' j : ℕ, F_pow j * ((p : ℝ) ^ (- (j : ℤ))))
  let B_p : ℝ :=
    ∑' i : ℕ,
      if 1 ≤ i then (F_pow i - F_pow (i - 1)) / (Nat.totient (p ^ i) : ℝ) else 0
  0 < D_p ∧
  B_p = (D_p - 1) / (1 - 1 / (p : ℝ)) ∧
  |(1 + B_p) / D_p - 1| ≤ 24 / ((p : ℝ) ^ 2))) := by
  refine ⟨fun F u n hn => ?_, fun p F hp hF0 hFb => ?_⟩
  · intro b s
    have hn0 : n ≠ 0 := by omega
    obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = n.primeFactors.filter (fun p => p ≤ u) := ⟨_, rfl⟩
    have hSm : ∀ q, q ∈ S ↔ q ∈ n.primeFactors ∧ q ≤ u := fun q => by rw [hS, Finset.mem_filter]
    have hmem : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors ((hSm p).1 hp).1
    have hsdef : s = ∏ p ∈ S, p ^ n.factorization p := by
      simp only [s, hS]
      congr
    have hs0 : s ≠ 0 := by
      rw [hsdef]
      exact Finset.prod_ne_zero_iff.mpr (fun p hp => pow_ne_zero _ (hmem p hp).ne_zero)
    have hsfac : ∀ q, s.factorization q = if q ∈ S then n.factorization q else 0 := by
      intro q
      rw [hsdef, Nat.factorization_prod (fun p hp => pow_ne_zero _ (hmem p hp).ne_zero),
        Finset.sum_apply']
      rw [Finset.sum_congr rfl (g := fun p => if p = q then n.factorization p else 0) (fun p hp => ?_)]
      · rw [Finset.sum_ite_eq']
      · rw [Nat.factorization_pow, (hmem p hp).factorization]
        simp only [Finsupp.smul_apply, Finsupp.single_apply]
        split_ifs <;> simp_all
    have hset : n.divisors.filter (fun d => ∀ p ∈ d.primeFactors, p ≤ u) = s.divisors := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hdn, -⟩, hsm⟩
        have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn0 hdn
        refine ⟨(Nat.factorization_le_iff_dvd hd0 hs0).1 (fun q => ?_), hs0⟩
        rw [hsfac]
        by_cases hq : q ∈ d.primeFactors
        · have hqn : q ∈ n.primeFactors := Nat.primeFactors_mono hdn hn0 hq
          rw [if_pos ((hSm q).2 ⟨hqn, hsm q hq⟩)]
          exact (Nat.factorization_le_iff_dvd hd0 hn0).2 hdn q
        · rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hq
          rw [hq]
          exact Nat.zero_le _
      · rintro ⟨hds, -⟩
        have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hs0 hds
        have hle := (Nat.factorization_le_iff_dvd hd0 hs0).2 hds
        refine ⟨⟨(Nat.factorization_le_iff_dvd hd0 hn0).1 (fun q => ?_), hn0⟩, fun q hq => ?_⟩
        · have := hle q
          rw [hsfac] at this
          split_ifs at this <;> omega
        · rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hq
          have := hle q
          rw [hsfac] at this
          split_ifs at this with h
          · exact ((hSm q).1 h).2
          · omega
    have hmain : (s.divisors).sum b = F s := by
      refine (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := b) (g := F)).2 (fun m _ => ?_) s
        (Nat.pos_of_ne_zero hs0)
      simp only [b]
      rw [Nat.sum_divisorsAntidiagonal' (fun i j => ((ArithmeticFunction.moebius i : ℤ) : ℝ) * F j)]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [← hset] at hmain
    convert hmain using 2
    exact Finset.filter_congr_decidable _ _ _
  · intro D B
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 1 / (p:ℝ) := ⟨_, rfl⟩
    have hx0 : 0 < x := by rw [hx]; positivity
    have hx1 : x ≤ 1/2 := by rw [hx]; exact one_div_le_one_div_of_le (by norm_num) hp2
    have hp0 : (p:ℝ) ≠ 0 := by positivity
    have hpm : (p:ℝ) - 1 ≠ 0 := by intro h; linarith
    have hzp : ∀ j : ℕ, (p:ℝ) ^ (-(j:ℤ)) = x ^ j := by
      intro j; rw [zpow_neg, zpow_natCast, hx, one_div, inv_pow]
    have hsumm : Summable (fun j : ℕ => ((j:ℝ) + 1) ^ 2 * x ^ j) := by
      have hn : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hx0]; linarith
      have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hn
      have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hn
      have h0 := summable_geometric_of_lt_one hx0.le (by linarith)
      have := (h2.add (h1.mul_left 2)).add h0
      convert this using 1
      ext j
      ring
    have ha0 : ∀ j, 0 ≤ F j * x ^ j := fun j => mul_nonneg (hFb j).1 (pow_nonneg hx0.le j)
    have hale : ∀ j : ℕ, F j * x ^ j ≤ ((j:ℝ) + 1) ^ 2 * x ^ j := by
      intro j
      have := (hFb j).2
      push_cast at this
      exact mul_le_mul_of_nonneg_right this (pow_nonneg hx0.le j)
    have ha : Summable (fun j => F j * x ^ j) := Summable.of_nonneg_of_le ha0 hale hsumm
    obtain ⟨S, hS⟩ : ∃ S, HasSum (fun j => F j * x ^ j) S := ⟨_, ha.hasSum⟩
    have hD : D = (1 - x) * S := by
      simp only [D, hzp, ← hx]
      rw [hS.tsum_eq]
    have hS1 : 1 ≤ S := by
      have := le_hasSum hS 0 (fun j _ => ha0 j)
      simpa [hF0] using this
    have hg : HasSum (fun i : ℕ => F i * x ^ i - if i = 0 then 1 else 0) (S - 1) :=
      hS.sub (hasSum_ite_eq 0 1)
    have hh : HasSum (fun i : ℕ => if i = 0 then 0 else F (i - 1) * x ^ (i - 1)) S := by
      rw [← hasSum_nat_add_iff' 1]
      simpa using hS
    have hc : HasSum (fun i : ℕ => if 1 ≤ i then (F i - F (i - 1)) / (Nat.totient (p ^ i) : ℝ) else 0)
        ((p:ℝ) / ((p:ℝ) - 1) * ((S - 1) - x * S)) := by
      convert (hg.sub (hh.mul_left x)).mul_left ((p:ℝ) / ((p:ℝ) - 1)) using 1
      ext i
      rcases i with _ | k
      · simp [hF0]
      · simp only [le_add_iff_nonneg_left, zero_le, ite_true, Nat.add_sub_cancel,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, sub_zero]
        rw [Nat.totient_prime_pow_succ hp k, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le,
          Nat.cast_one, hx, div_pow, div_pow, one_pow, one_pow]
        field_simp
        ring
    have hB : B = (p:ℝ) / ((p:ℝ) - 1) * ((S - 1) - x * S) := by
      simp only [B]
      rw [← hc.tsum_eq]
      congr 1
      ext i
      split_ifs <;> rfl
    have hS0 : S ≠ 0 := by intro h; linarith
    have hDpos : 0 < D := by rw [hD]; exact mul_pos (by linarith) (by linarith)
    refine ⟨hDpos, ?_, ?_⟩
    · rw [hB, hD, hx]
      field_simp
      ring
    · have hkey : (1 + B) / D - 1 = x * (D - 1) / (D * (1 - x)) := by
        rw [hB, hD, hx]
        field_simp
        ring
      have h24 : 24 / (p:ℝ) ^ 2 = 24 * x ^ 2 := by rw [hx]; field_simp
      have hDlow : 1 - x ≤ D := by rw [hD]; nlinarith
      have hDx : 0 < D * (1 - x) := mul_pos hDpos (by linarith)
      rw [hkey, h24, abs_div, abs_mul, abs_of_pos hx0, abs_of_pos hDx, div_le_iff₀ hDx]
      suffices hsuf : |D - 1| ≤ 24 * x * (1 - x) * D by nlinarith
      rcases lt_or_ge D 1 with hlt | hge
      · rw [abs_of_neg (by linarith)]
        have : 24 * x * (1 - x) * (1 - x) ≤ 24 * x * (1 - x) * D :=
          mul_le_mul_of_nonneg_left hDlow (by nlinarith)
        nlinarith
      · rw [abs_of_nonneg (by linarith)]
        rcases le_or_gt p 5 with hp5 | hp6
        · have hx5 : 1/5 ≤ x := by
            rw [hx]; exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hp5)
          have : 1 ≤ 24 * x * (1 - x) := by nlinarith
          nlinarith
        · have hx6 : x ≤ 1/6 := by
            rw [hx]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp6)
          have h4 : ∀ j : ℕ, (j + 1) ^ 2 ≤ 4 ^ j := by
            intro j
            induction j with
            | zero => norm_num
            | succ k ih =>
              rw [pow_succ 4 k]
              have h' : (k + 1 + 1) ^ 2 ≤ 4 * (k + 1) ^ 2 := by ring_nf; nlinarith
              linarith
          have hgeo := hasSum_geometric_of_lt_one (r := 4 * x) (by linarith) (by linarith)
          have hSle : S ≤ (1 - 4 * x)⁻¹ := by
            refine hasSum_le (fun j => ?_) hS hgeo
            have h4r : ((j:ℝ) + 1) ^ 2 ≤ 4 ^ j := by exact_mod_cast h4 j
            calc F j * x ^ j ≤ ((j:ℝ) + 1) ^ 2 * x ^ j := hale j
              _ ≤ 4 ^ j * x ^ j := mul_le_mul_of_nonneg_right h4r (pow_nonneg hx0.le j)
              _ = (4 * x) ^ j := (mul_pow 4 x j).symm
          have hS4 : S * (1 - 4 * x) ≤ 1 := by
            rw [← le_div_iff₀ (by linarith), one_div]; exact hSle
          have hDS : D ≤ S := by rw [hD]; nlinarith
          have : D * (1 - 4 * x) ≤ 1 := by nlinarith
          nlinarith
