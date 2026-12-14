import Conjectures.Goldbach.Merikoski2020NormalizedPrimeGapLimitPoints4tuple.PairLoss
import Conjectures.Goldbach.Merikoski2020NormalizedPrimeGapLimitPoints4tuple.RankinAsymp

open Finset BigOperators
open scoped Classical

namespace Merikoski4

/-!
Pointwise Selberg-leftover + `r ∈ {4, 5}` decomposition and assembly of the sub-4 pair upper bound
`S3_pair_upper_bound` (`coeff = 3999978 / 1000000 < 4`).
-/

/-- Prime-factor count `4` box (`r = 4`: `q1 ∈ (X^{1/25}, X^{9/200}]`, `p1, p2 ∈ (X^{11/50}, R0]`, `p3 > ⌊X^{91/200}⌋₊ - 1`). -/
noncomputable def A_b4 (X : ℕ) : Fin 3 → ℕ :=
  ![Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 25)), Nat.floor ((X : ℝ) ^ ((11 : ℝ) / 50)), Nat.floor ((X : ℝ) ^ ((11 : ℝ) / 50))]

noncomputable def B_b4 (X R0 : ℕ) : Fin 3 → ℕ :=
  ![Nat.floor ((X : ℝ) ^ ((9 : ℝ) / 200)), R0, R0]

noncomputable def A_last4 (X : ℕ) : ℕ :=
  Nat.floor ((X : ℝ) ^ ((91 : ℝ) / 200)) - 1

noncomputable def FullBox4 (X R0 : ℕ) : Finset (Fin 4 → ℕ) :=
  Fintype.piFinset (Fin.snoc (α := fun _ => Finset ℕ) (fun t : Fin 3 => (Finset.Ioc (A_b4 X t) (B_b4 X R0 t)).filter Nat.Prime)
    ((Finset.Ioc (A_last4 X) (3 * X)).filter Nat.Prime))

/-- Prime-factor count `5` box (`r = 5`: `q1`, `p1, p2 ∈ (X^{11/50}, R0]`, `p3 ∈ (X^{11/50}, X^{53/200}]`, `p4 > X^{11/50}`). -/
noncomputable def A_b5 (X : ℕ) : Fin 4 → ℕ :=
  ![Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 25)), Nat.floor ((X : ℝ) ^ ((11 : ℝ) / 50)),
    Nat.floor ((X : ℝ) ^ ((11 : ℝ) / 50)), Nat.floor ((X : ℝ) ^ ((11 : ℝ) / 50))]

noncomputable def B_b5 (X R0 : ℕ) : Fin 4 → ℕ :=
  ![Nat.floor ((X : ℝ) ^ ((9 : ℝ) / 200)), R0, R0, Nat.floor ((X : ℝ) ^ ((53 : ℝ) / 200))]

noncomputable def A_last5 (X : ℕ) : ℕ :=
  Nat.floor ((X : ℝ) ^ ((11 : ℝ) / 50))

noncomputable def FullBox5 (X R0 : ℕ) : Finset (Fin 5 → ℕ) :=
  Fintype.piFinset (Fin.snoc (α := fun _ => Finset ℕ) (fun t : Fin 4 => (Finset.Ioc (A_b5 X t) (B_b5 X R0 t)).filter Nat.Prime)
    ((Finset.Ioc (A_last5 X) (3 * X)).filter Nat.Prime))

set_option maxHeartbeats 800000 in
/-- Pointwise decomposition of `1_{m.Prime}` for `m ∈ [X, 3 X]` coprime to `W'`. -/
lemma pointwise_pair_decomp {W' R0 X m : ℕ}
    (hW1 : 1 ≤ W') (hW2 : 2 ∣ W') (hR0 : 1 ≤ R0) (hX : 10 ^ 6 ≤ X)
    (hX_3 : (3 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100))
    (hR0_hi : (R0 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4))
    (hR0_lt_X : R0 < X)
    (hH2_lo : (24999 / 100000 : ℝ) * ((W'.totient : ℝ) / (W' : ℝ)) * Real.log (X : ℝ) ≤ H2 W' R0)
    (hH2_hi : ∀ u : ℕ, 1 ≤ u → u ≤ R0 →
      H2 W' u ≤ (1 + 1 / (10 ^ 4 : ℝ)) * ((W'.totient : ℝ) / (W' : ℝ)) * (Real.log (u : ℝ) + Real.log (X : ℝ) / (10 ^ 5 : ℝ) + 1))
    (hX25_big : (20000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 25))
    (hX9200_le_R0 : (X : ℝ) ^ ((9 : ℝ) / 200) ≤ (R0 : ℝ))
    (hlogX_big : (10 ^ 6 : ℝ) ≤ Real.log (X : ℝ))
    (hm_lo : X ≤ m) (hm_hi : m ≤ 3 * X) (hm_cop : Nat.Coprime m W') :
    let c0 : ℝ := ((39 : ℝ) / 1000) ^ 2
    let ind_pos : ℝ := ∑ q1 ∈ Q1Set X W', if q1 ∣ m ∧ ∀ p ∈ P_sift X W' q1, ¬ p ∣ m / q1 then (1 : ℝ) else 0
    let ind_nonsqf : ℝ := if ∃ p : ℕ, p.Prime ∧ (X : ℝ) ^ ((1 : ℝ) / 25) < (p : ℝ) ∧ p ^ 2 ∣ m then (1 : ℝ) else 0
    (if m.Prime then (1 : ℝ) else 0) ≤
      selbergSq W' R0 m - c0 * ind_pos +
        c0 * (ind_nonsqf +
          (1 / 2 : ℝ) * (((FullBox4 X R0).filter (fun q => ∏ t : Fin 4, q t = m)).card : ℝ) +
          (1 / 2 : ℝ) * (((FullBox5 X R0).filter (fun q => ∏ t : Fin 5, q t = m)).card : ℝ)) := by
  intro c0 ind_pos ind_nonsqf
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hXgt1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hc0_nn : 0 ≤ c0 := sq_nonneg _
  have hnsq_nn : 0 ≤ ind_nonsqf := by dsimp only [ind_nonsqf]; split_ifs <;> norm_num
  have h4_nn : 0 ≤ (1 / 2 : ℝ) * (((FullBox4 X R0).filter (fun q => ∏ t : Fin 4, q t = m)).card : ℝ) := by positivity
  have h5_nn : 0 ≤ (1 / 2 : ℝ) * (((FullBox5 X R0).filter (fun q => ∏ t : Fin 5, q t = m)).card : ℝ) := by positivity
  have hXb_big : (20000 : ℝ) ≤ (X : ℝ) ^ ((11 : ℝ) / 50) :=
    hX25_big.trans (Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num))
  -- Case 1: `m.Prime`
  by_cases hmP : m.Prime
  · rw [if_pos hmP, selbergSq_eq_one_of_prime hW2 hR0 hmP (lt_of_lt_of_le hR0_lt_X hm_lo)]
    have hip0 : ind_pos = 0 := Finset.sum_eq_zero fun q1 hq1 => by
      obtain ⟨hq1_I, hq1_pr, _, _⟩ := Finset.mem_filter.mp hq1
      have hq1_le : (q1 : ℝ) ≤ (X : ℝ) ^ ((9 : ℝ) / 200) :=
        (Nat.le_floor_iff (Real.rpow_nonneg hXpos.le _)).mp (Finset.mem_Icc.mp hq1_I).2
      have hq1_lt_X : (q1 : ℝ) < (X : ℝ) :=
        lt_of_le_of_lt hq1_le (by simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hXgt1 (by norm_num : (9 : ℝ) / 200 < 1))
      have hndvd : ¬ q1 ∣ m := fun hd => by
        rcases (Nat.dvd_prime hmP).mp hd with h1 | h2
        · exact hq1_pr.ne_one h1
        · have : (X : ℝ) ≤ (q1 : ℝ) := by exact_mod_cast (h2 ▸ hm_lo)
          linarith
      simp [hndvd]
    rw [hip0, mul_zero, sub_zero]
    have hrest_nn : 0 ≤ c0 * (ind_nonsqf +
        (1 / 2 : ℝ) * (((FullBox4 X R0).filter (fun q => ∏ t : Fin 4, q t = m)).card : ℝ) +
        (1 / 2 : ℝ) * (((FullBox5 X R0).filter (fun q => ∏ t : Fin 5, q t = m)).card : ℝ)) := by positivity
    linarith
  -- Case 2: `¬ m.Prime`
  rw [if_neg hmP]
  by_cases hex : ∃ q1 ∈ Q1Set X W', q1 ∣ m ∧ ∀ p ∈ P_sift X W' q1, ¬ p ∣ m / q1
  · obtain ⟨q1, hq1_mem, hq1_dvd, hq1_sift⟩ := hex
    obtain ⟨hq1_I, hq1_pr, hq1_lo, hq1_ndvd⟩ := Finset.mem_filter.mp hq1_mem
    have hq1_hi : (q1 : ℝ) ≤ (X : ℝ) ^ ((9 : ℝ) / 200) :=
      (Nat.le_floor_iff (Real.rpow_nonneg hXpos.le _)).mp (Finset.mem_Icc.mp hq1_I).2
    -- Show `ind_pos = 1` (uniqueness of `q1`)
    have hip1 : ind_pos = 1 := by
      dsimp only [ind_pos]
      rw [Finset.sum_eq_single q1]
      · rw [if_pos ⟨hq1_dvd, hq1_sift⟩]
      · intro q2 hq2 hne
        obtain ⟨hq2_I, hq2_pr, _, hq2_ndvd⟩ := Finset.mem_filter.mp hq2
        have hq2_hi : (q2 : ℝ) ≤ (X : ℝ) ^ ((9 : ℝ) / 200) :=
          (Nat.le_floor_iff (Real.rpow_nonneg hXpos.le _)).mp (Finset.mem_Icc.mp hq2_I).2
        have hq2_lt : (q2 : ℝ) < (X : ℝ) ^ ((11 : ℝ) / 50) :=
          lt_of_le_of_lt hq2_hi (Real.rpow_lt_rpow_of_exponent_lt hXgt1 (by norm_num))
        have hq2_inP : q2 ∈ P_sift X W' q1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr hq2_lt), hq2_pr, hq2_ndvd, hne⟩
        have hnd : ¬ q2 ∣ m := fun hd => by
          have hcop := (Nat.coprime_primes hq2_pr hq1_pr).mpr hne
          exact hq1_sift q2 hq2_inP (hcop.dvd_of_dvd_mul_left ((Nat.mul_div_cancel' hq1_dvd).symm ▸ hd))
        simp [hnd]
      · intro hnot; exact absurd hq1_mem hnot
    rw [hip1, mul_one]
    -- Subcase 2a: `¬ Squarefree m`
    by_cases hsqf : Squarefree m
    · -- Every prime factor `p` of `m / q1` satisfies `X^{11/50} < p`
      have hmq_pos : 0 < m / q1 := Nat.div_pos (Nat.le_of_dvd (by omega) hq1_dvd) hq1_pr.pos
      have hrough : ∀ p ∈ (m / q1).primeFactors, (X : ℝ) ^ ((11 : ℝ) / 50) < (p : ℝ) := fun p hp => by
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpd := Nat.dvd_of_mem_primeFactors hp
        have hp_ne_q1 : p ≠ q1 := fun heq => by
          subst heq
          have hq2 : p * p ∣ m := by
            obtain ⟨c, hc⟩ := hpd
            exact ⟨c, by rw [mul_assoc, ← hc, Nat.mul_div_cancel' hq1_dvd]⟩
          exact hpp.ne_one (Nat.isUnit_iff.mp (hsqf p hq2))
        have hp_ndvdW' : ¬ p ∣ W' := fun hW => hpp.not_dvd_one
          (hm_cop.gcd_eq_one ▸ Nat.dvd_gcd (hpd.trans ⟨q1, by rw [mul_comm, Nat.mul_div_cancel' hq1_dvd]⟩) hW)
        have hp_ge : (X : ℝ) ^ ((11 : ℝ) / 50) ≤ (p : ℝ) := by
          by_contra hlt; push Not at hlt
          exact hq1_sift p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr hlt), hpp, hp_ndvdW', hp_ne_q1⟩) hpd
        exact rpow_11_50_lt_of_le_prime hpp hp_ge
      -- Subcase 2b: `((m / q1).primeFactors.filter (· ≤ R0)).card ≤ 1` -> `selberg_leftover_lower`!
      by_cases hsmall : ((m / q1).primeFactors.filter (fun p => p ≤ R0)).card ≤ 1
      · have hq1_le_R0 : q1 ≤ R0 := by exact_mod_cast hq1_hi.trans hX9200_le_R0
        have hq1_big : 20000 ≤ q1 := by exact_mod_cast (hX25_big.trans hq1_lo.le)
        have hsel := selberg_leftover_lower hW1 hW2 hR0 hX hR0_hi hH2_lo hH2_hi hq1_pr hq1_lo hq1_le_R0 hq1_big
          hXb_big hlogX_big hsqf hm_cop hq1_dvd hrough hsmall
        have hrest_nn : 0 ≤ c0 * (ind_nonsqf +
            (1 / 2 : ℝ) * (((FullBox4 X R0).filter (fun q => ∏ t : Fin 4, q t = m)).card : ℝ) +
            (1 / 2 : ℝ) * (((FullBox5 X R0).filter (fun q => ∏ t : Fin 5, q t = m)).card : ℝ)) := by positivity
        dsimp only [c0] at hrest_nn ⊢; linarith
      · -- Subcase 2c: `2 ≤ ((m / q1).primeFactors.filter (· ≤ R0)).card` -> `r = 4` or `r = 5`!
        set F := (m / q1).primeFactors
        set Fs := F.filter (fun p => p ≤ R0)
        have hFs2 : 2 ≤ Fs.card := by omega
        have hsqf_mq : Squarefree (m / q1) :=
          TZPS.squarefree_of_dvd hsqf ⟨q1, by rw [mul_comm, Nat.mul_div_cancel' hq1_dvd]⟩
        have hmq_eq : m / q1 = ∏ p ∈ F, p := (Nat.prod_primeFactors_of_squarefree hsqf_mq).symm
        have hm_eq : m = q1 * ∏ p ∈ F, p := by rw [← hmq_eq, Nat.mul_div_cancel' hq1_dvd]
        -- `F.card ≤ 4` (since 5 primes `> X^{11/50}` exceed `3 X / X^{1/25}`)
        have hF_le4 : F.card ≤ 4 := by
          by_contra h5; push Not at h5
          have hpow5 : ((X : ℝ) ^ ((11 : ℝ) / 50)) ^ F.card ≤ (∏ p ∈ F, (p : ℝ)) := by
            rw [← Finset.prod_const]
            exact TZPS.prod_le_prod_nonneg (fun _ _ => Real.rpow_nonneg hXpos.le _) fun p hp => (hrough p hp).le
          have hge5 : (X : ℝ) ^ ((11 : ℝ) / 10) ≤ ((X : ℝ) ^ ((11 : ℝ) / 50)) ^ F.card := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
            exact Real.rpow_le_rpow_of_exponent_le hXgt1.le (by
              have : (5 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast (show 5 ≤ F.card by omega)
              linarith)
          have hmq_lt : (∏ p ∈ F, (p : ℝ)) < 3 * (X : ℝ) ^ ((24 : ℝ) / 25) := by
            have h1 : (q1 : ℝ) * (∏ p ∈ F, (p : ℝ)) ≤ 3 * (X : ℝ) := by
              rw [← Nat.cast_prod, ← Nat.cast_mul, ← hm_eq]; exact_mod_cast hm_hi
            have h2 : (X : ℝ) ^ ((1 : ℝ) / 25) * (∏ p ∈ F, (p : ℝ)) < (q1 : ℝ) * (∏ p ∈ F, (p : ℝ)) :=
              mul_lt_mul_of_pos_right hq1_lo (by rw [← Nat.cast_prod]; exact_mod_cast (hmq_eq ▸ hmq_pos))
            have h3 : (X : ℝ) ^ ((1 : ℝ) / 25) * (3 * (X : ℝ) ^ ((24 : ℝ) / 25)) = 3 * (X : ℝ) := by
              rw [mul_comm _ (3 * _), mul_assoc, ← Real.rpow_add hXpos]; norm_num
            nlinarith [Real.rpow_pos_of_pos hXpos ((1 : ℝ) / 25)]
          have hX14 : 3 * (X : ℝ) ^ ((24 : ℝ) / 25) ≤ (X : ℝ) ^ ((11 : ℝ) / 10) := by
            have h3le : (3 : ℝ) ≤ (X : ℝ) ^ ((7 : ℝ) / 50) :=
              hX_3.trans (Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num))
            have hm := mul_le_mul_of_nonneg_right h3le (Real.rpow_nonneg hXpos.le ((24 : ℝ) / 25))
            rwa [← Real.rpow_add hXpos, show (7 : ℝ) / 50 + 24 / 25 = 11 / 10 by norm_num] at hm
          linarith
        -- `F.card ≥ 3` (since if `F.card = 2`, then `F = Fs`, so `m ≤ X^{9/200} * R0^2 < X`)
        have hF_ge3 : 3 ≤ F.card := by
          have hsub : Fs ⊆ F := Finset.filter_subset _ _
          have hc := Finset.card_le_card hsub
          by_contra hlt3; push Not at hlt3
          have hFeq : Fs = F := Finset.eq_of_subset_of_card_le hsub (by omega)
          have hF2 : F.card = 2 := by omega
          have hm_le : (m : ℝ) ≤ (X : ℝ) ^ ((109 : ℝ) / 200) := by
            rw [hm_eq, Nat.cast_mul, Nat.cast_prod]
            have hprod_le : (∏ p ∈ F, (p : ℝ)) ≤ (R0 : ℝ) ^ 2 := by
              calc (∏ p ∈ F, (p : ℝ)) ≤ ∏ _p ∈ F, (R0 : ℝ) :=
                    TZPS.prod_le_prod_nonneg (fun _ _ => Nat.cast_nonneg _) fun p hp => by
                      have := (Finset.mem_filter.mp (hFeq.symm ▸ hp)).2; exact_mod_cast this
                _ = (R0 : ℝ) ^ 2 := by rw [Finset.prod_const, hF2]
            have hR0_sq : (R0 : ℝ) ^ 2 ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
              have hsq := pow_le_pow_left₀ (Nat.cast_nonneg R0) hR0_hi 2
              rwa [← Real.rpow_natCast ((X : ℝ) ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hXpos.le,
                show ((1 : ℝ) / 4) * (2 : ℕ) = 1 / 2 by push_cast; ring] at hsq
            calc (q1 : ℝ) * ∏ p ∈ F, (p : ℝ) ≤ (X : ℝ) ^ ((9 : ℝ) / 200) * (X : ℝ) ^ ((1 : ℝ) / 2) :=
                  mul_le_mul hq1_hi (hprod_le.trans hR0_sq) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (Real.rpow_nonneg hXpos.le _)
              _ = (X : ℝ) ^ ((109 : ℝ) / 200) := by rw [← Real.rpow_add hXpos]; norm_num
          have hltX : (X : ℝ) ^ ((109 : ℝ) / 200) < (X : ℝ) := by
            simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hXgt1 (by norm_num : (109 : ℝ) / 200 < 1)
          have hm_geX : (X : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_lo
          linarith
        -- Extract two distinct primes `p1, p2 ∈ Fs`
        obtain ⟨p1, hp1s, p2, hp2s, hp12_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < Fs.card)
        have hp1F : p1 ∈ F := (Finset.mem_filter.mp hp1s).1
        have hp2F : p2 ∈ F := (Finset.mem_filter.mp hp2s).1
        have hp1_le : p1 ≤ R0 := (Finset.mem_filter.mp hp1s).2
        have hp2_le : p2 ≤ R0 := (Finset.mem_filter.mp hp2s).2
        have hp1_pr : p1.Prime := Nat.prime_of_mem_primeFactors hp1F
        have hp2_pr : p2.Prime := Nat.prime_of_mem_primeFactors hp2F
        have hq1_Ioc : q1 ∈ (Finset.Ioc (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 25))) (Nat.floor ((X : ℝ) ^ ((9 : ℝ) / 200)))).filter Nat.Prime :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Nat.floor_lt (Real.rpow_nonneg hXpos.le _)).mpr hq1_lo, (Finset.mem_Icc.mp hq1_I).2⟩, hq1_pr⟩
        have hp1_Ioc : p1 ∈ (Finset.Ioc (Nat.floor ((X : ℝ) ^ ((11 : ℝ) / 50))) R0).filter Nat.Prime :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Nat.floor_lt (Real.rpow_nonneg hXpos.le _)).mpr (hrough p1 hp1F), hp1_le⟩, hp1_pr⟩
        have hp2_Ioc : p2 ∈ (Finset.Ioc (Nat.floor ((X : ℝ) ^ ((11 : ℝ) / 50))) R0).filter Nat.Prime :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Nat.floor_lt (Real.rpow_nonneg hXpos.le _)).mpr (hrough p2 hp2F), hp2_le⟩, hp2_pr⟩
        have hpair_sub : ({p1, p2} : Finset ℕ) ⊆ F := fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hx2; exact hp1F; rw [Finset.mem_singleton.mp hx2]; exact hp2F
        have hF_rem_card : (F \ {p1, p2}).card = F.card - 2 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hpair_sub, Finset.card_pair hp12_ne]
        have hF_eq_union : F = {p1, p2} ∪ (F \ {p1, p2}) := (Finset.union_sdiff_of_subset hpair_sub).symm
        rcases (show F.card = 3 ∨ F.card = 4 by omega) with hF3 | hF4
        · -- `F.card = 3`: two distinct tuples in `FullBox4`
          obtain ⟨p3, hp3_eq⟩ := Finset.card_eq_one.mp (by omega : (F \ {p1, p2}).card = 1)
          have hp3F : p3 ∈ F := (Finset.mem_sdiff.mp (by rw [hp3_eq]; exact Finset.mem_singleton_self p3)).1
          have hp3_pr : p3.Prime := Nat.prime_of_mem_primeFactors hp3F
          have hm_prod4 : m = q1 * p1 * p2 * p3 := by
            rw [hm_eq, hF_eq_union, Finset.prod_union Finset.disjoint_sdiff, Finset.prod_pair hp12_ne, hp3_eq, Finset.prod_singleton]; ring
          have hp3_lo : (X : ℝ) ^ ((91 : ℝ) / 200) ≤ (p3 : ℝ) := by
            have hm_ge : (X : ℝ) ≤ (q1 : ℝ) * (p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ) := by
              have : X ≤ q1 * p1 * p2 * p3 := hm_prod4 ▸ hm_lo; exact_mod_cast this
            have hq12_le : (q1 : ℝ) * (p1 : ℝ) * (p2 : ℝ) ≤ (X : ℝ) ^ ((109 : ℝ) / 200) := by
              have h1 : (p1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := (by exact_mod_cast hp1_le : (p1 : ℝ) ≤ (R0 : ℝ)).trans hR0_hi
              have h2 : (p2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := (by exact_mod_cast hp2_le : (p2 : ℝ) ≤ (R0 : ℝ)).trans hR0_hi
              calc (q1 : ℝ) * (p1 : ℝ) * (p2 : ℝ) ≤ (X : ℝ) ^ ((9 : ℝ) / 200) * (X : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 4) :=
                    mul_le_mul (mul_le_mul hq1_hi h1 (Nat.cast_nonneg _) (Real.rpow_nonneg hXpos.le _)) h2 (Nat.cast_nonneg _) (by positivity)
                _ = (X : ℝ) ^ ((109 : ℝ) / 200) := by rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; norm_num
            have hmul := mul_le_mul_of_nonneg_right hq12_le (Nat.cast_nonneg (α := ℝ) p3)
            have hX_split : (X : ℝ) = (X : ℝ) ^ ((109 : ℝ) / 200) * (X : ℝ) ^ ((91 : ℝ) / 200) := by
              rw [← Real.rpow_add hXpos]; norm_num
            nlinarith [Real.rpow_pos_of_pos hXpos ((109 : ℝ) / 200)]
          have hp3_gt_Alast : A_last4 X < p3 := by
            unfold A_last4
            have hfl_le : Nat.floor ((X : ℝ) ^ ((91 : ℝ) / 200)) ≤ p3 := Nat.floor_le_of_le hp3_lo
            have hp3_pos := hp3_pr.pos
            omega
          have hp3_le_3X : p3 ≤ 3 * X :=
            (Nat.le_of_dvd (by omega) ⟨q1 * p1 * p2, by rw [hm_prod4]; ring⟩).trans hm_hi
          have hp3_Ioc : p3 ∈ (Finset.Ioc (A_last4 X) (3 * X)).filter Nat.Prime :=
            Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp3_gt_Alast, hp3_le_3X⟩, hp3_pr⟩
          let tA : Fin 4 → ℕ := ![q1, p1, p2, p3]
          let tB : Fin 4 → ℕ := ![q1, p2, p1, p3]
          have htA_ne_tB : tA ≠ tB := fun heq => hp12_ne (congrFun heq 1)
          have htA_in : tA ∈ (FullBox4 X R0).filter (fun q => ∏ t : Fin 4, q t = m) := by
            refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun t => ?_, ?_⟩
            · fin_cases t
              · exact hq1_Ioc
              · exact hp1_Ioc
              · exact hp2_Ioc
              · exact hp3_Ioc
            · simp only [tA, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hm_prod4]
          have htB_in : tB ∈ (FullBox4 X R0).filter (fun q => ∏ t : Fin 4, q t = m) := by
            refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun t => ?_, ?_⟩
            · fin_cases t
              · exact hq1_Ioc
              · exact hp2_Ioc
              · exact hp1_Ioc
              · exact hp3_Ioc
            · simp only [tB, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hm_prod4]; ring
          have hcard2 : (2 : ℝ) ≤ (((FullBox4 X R0).filter (fun q => ∏ t : Fin 4, q t = m)).card : ℝ) := by
            have hsub2 : ({tA, tB} : Finset (Fin 4 → ℕ)) ⊆ (FullBox4 X R0).filter (fun q => ∏ t : Fin 4, q t = m) := by
              intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx2; exact htA_in; rw [Finset.mem_singleton.mp hx2]; exact htB_in
            have hc := Finset.card_le_card hsub2; rw [Finset.card_pair htA_ne_tB] at hc
            exact_mod_cast hc
          have hsel_nn := selbergSq_nonneg W' R0 m
          nlinarith
        · -- `F.card = 4`: two distinct tuples in `FullBox5`
          obtain ⟨r1, r2, hr12_ne, hrem_eq⟩ := Finset.card_eq_two.mp (by omega : (F \ {p1, p2}).card = 2)
          have hr1F : r1 ∈ F := (Finset.mem_sdiff.mp (by rw [hrem_eq]; simp)).1
          have hr2F : r2 ∈ F := (Finset.mem_sdiff.mp (by rw [hrem_eq]; simp)).1
          set p3 := min r1 r2; set p4 := max r1 r2
          have hp3F : p3 ∈ F := by rcases le_total r1 r2 with h | h <;> simp [p3, h, hr1F, hr2F]
          have hp4F : p4 ∈ F := by rcases le_total r1 r2 with h | h <;> simp [p4, h, hr1F, hr2F]
          have hp3_pr : p3.Prime := Nat.prime_of_mem_primeFactors hp3F
          have hp4_pr : p4.Prime := Nat.prime_of_mem_primeFactors hp4F
          have hp34_mul : p3 * p4 = r1 * r2 := by
            rcases le_total r1 r2 with h | h <;> simp [p3, p4, h, mul_comm]
          have hm_prod5 : m = q1 * p1 * p2 * p3 * p4 := by
            rw [hm_eq, hF_eq_union, Finset.prod_union Finset.disjoint_sdiff, Finset.prod_pair hp12_ne, hrem_eq, Finset.prod_pair hr12_ne, ← hp34_mul]; ring
          have hp3_le_p4 : p3 ≤ p4 := min_le_max
          have hp3_hi : p3 ≤ Nat.floor ((X : ℝ) ^ ((53 : ℝ) / 200)) := by
            refine Nat.le_floor ?_
            have hsq : (p3 : ℝ) ^ 2 ≤ (X : ℝ) ^ ((53 : ℝ) / 100) := by
              have hq12_lo : (X : ℝ) ^ ((12 : ℝ) / 25) < (q1 : ℝ) * (p1 : ℝ) * (p2 : ℝ) := by
                have h1 := mul_lt_mul'' hq1_lo (hrough p1 hp1F) (Real.rpow_nonneg hXpos.le _) (Real.rpow_nonneg hXpos.le _)
                have h2 := mul_lt_mul'' h1 (hrough p2 hp2F) (by positivity) (Real.rpow_nonneg hXpos.le _)
                rwa [← Real.rpow_add hXpos, ← Real.rpow_add hXpos, show (1 : ℝ) / 25 + 11 / 50 + 11 / 50 = 12 / 25 by norm_num] at h2
              have hm_R : (q1 : ℝ) * (p1 : ℝ) * (p2 : ℝ) * ((p3 : ℝ) * (p4 : ℝ)) ≤ 3 * (X : ℝ) := by
                have : q1 * p1 * p2 * (p3 * p4) ≤ 3 * X := by rw [← mul_assoc, ← hm_prod5]; exact hm_hi
                exact_mod_cast this
              have hp34_le : (p3 : ℝ) * (p4 : ℝ) ≤ 3 * (X : ℝ) ^ ((13 : ℝ) / 25) := by
                have hX12 : (X : ℝ) ^ ((12 : ℝ) / 25) * (3 * (X : ℝ) ^ ((13 : ℝ) / 25)) = 3 * (X : ℝ) := by
                  rw [mul_comm _ (3 * _), mul_assoc, ← Real.rpow_add hXpos]; norm_num
                have hp34_pos : (0 : ℝ) < (p3 : ℝ) * (p4 : ℝ) := by exact_mod_cast Nat.mul_pos hp3_pr.pos hp4_pr.pos
                nlinarith [mul_lt_mul_of_pos_right hq12_lo hp34_pos, Real.rpow_pos_of_pos hXpos ((12 : ℝ) / 25)]
              have hp3_sq : (p3 : ℝ) ^ 2 ≤ (p3 : ℝ) * (p4 : ℝ) := by
                rw [sq]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hp3_le_p4) (Nat.cast_nonneg _)
              have h3X : 3 * (X : ℝ) ^ ((13 : ℝ) / 25) ≤ (X : ℝ) ^ ((53 : ℝ) / 100) := by
                have hm := mul_le_mul_of_nonneg_right hX_3 (Real.rpow_nonneg hXpos.le ((13 : ℝ) / 25))
                rwa [← Real.rpow_add hXpos, show (1 : ℝ) / 100 + 13 / 25 = 53 / 100 by norm_num] at hm
              linarith
            have hrt := Real.sqrt_le_sqrt hsq
            rw [Real.sqrt_sq (Nat.cast_nonneg p3), Real.sqrt_eq_rpow, ← Real.rpow_mul hXpos.le] at hrt
            simpa [show ((53 : ℝ) / 100) * (2 : ℝ)⁻¹ = 53 / 200 by norm_num] using hrt
          have hp3_Ioc : p3 ∈ (Finset.Ioc (Nat.floor ((X : ℝ) ^ ((11 : ℝ) / 50))) (Nat.floor ((X : ℝ) ^ ((53 : ℝ) / 200)))).filter Nat.Prime :=
            Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Nat.floor_lt (Real.rpow_nonneg hXpos.le _)).mpr (hrough p3 hp3F), hp3_hi⟩, hp3_pr⟩
          have hp4_le_3X : p4 ≤ 3 * X :=
            (Nat.le_of_dvd (by omega) ⟨q1 * p1 * p2 * p3, by rw [hm_prod5]; ring⟩).trans hm_hi
          have hp4_Ioc : p4 ∈ (Finset.Ioc (A_last5 X) (3 * X)).filter Nat.Prime :=
            Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Nat.floor_lt (Real.rpow_nonneg hXpos.le _)).mpr (hrough p4 hp4F), hp4_le_3X⟩, hp4_pr⟩
          let tA : Fin 5 → ℕ := ![q1, p1, p2, p3, p4]
          let tB : Fin 5 → ℕ := ![q1, p2, p1, p3, p4]
          have htA_ne_tB : tA ≠ tB := fun heq => hp12_ne (congrFun heq 1)
          have htA_in : tA ∈ (FullBox5 X R0).filter (fun q => ∏ t : Fin 5, q t = m) := by
            refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun t => ?_, ?_⟩
            · fin_cases t
              · exact hq1_Ioc
              · exact hp1_Ioc
              · exact hp2_Ioc
              · exact hp3_Ioc
              · exact hp4_Ioc
            · simp only [tA, Fin.prod_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hm_prod5]
          have htB_in : tB ∈ (FullBox5 X R0).filter (fun q => ∏ t : Fin 5, q t = m) := by
            refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun t => ?_, ?_⟩
            · fin_cases t
              · exact hq1_Ioc
              · exact hp2_Ioc
              · exact hp1_Ioc
              · exact hp3_Ioc
              · exact hp4_Ioc
            · simp only [tB, Fin.prod_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hm_prod5]; ring
          have hcard2 : (2 : ℝ) ≤ (((FullBox5 X R0).filter (fun q => ∏ t : Fin 5, q t = m)).card : ℝ) := by
            have hsub2 : ({tA, tB} : Finset (Fin 5 → ℕ)) ⊆ (FullBox5 X R0).filter (fun q => ∏ t : Fin 5, q t = m) := by
              intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx2; exact htA_in; rw [Finset.mem_singleton.mp hx2]; exact htB_in
            have hc := Finset.card_le_card hsub2; rw [Finset.card_pair htA_ne_tB] at hc
            exact_mod_cast hc
          have hsel_nn := selbergSq_nonneg W' R0 m
          nlinarith
    · -- `¬ Squarefree m`: show `ind_nonsqf = 1`
      have hnsq1 : ind_nonsqf = 1 := by
        dsimp only [ind_nonsqf]; rw [if_pos]
        have hexp : ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ m := by
          by_contra hall; push Not at hall
          apply hsqf
          rw [Nat.squarefree_iff_prime_squarefree]
          intro p hpp hp2; exact hall p hpp (by rwa [sq])
        obtain ⟨p, hpp, hp2⟩ := hexp
        refine ⟨p, hpp, ?_, hp2⟩
        by_cases hpq : p = q1
        · exact hpq ▸ hq1_lo
        · have hp_m : p ∣ m := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hp2
          have hp_ndvdW' : ¬ p ∣ W' := fun hW => hpp.not_dvd_one (hm_cop.gcd_eq_one ▸ Nat.dvd_gcd hp_m hW)
          have hcop := (Nat.coprime_primes hpp hq1_pr).mpr hpq
          have hp_mq : p ∣ m / q1 := hcop.dvd_of_dvd_mul_left ((Nat.mul_div_cancel' hq1_dvd).symm ▸ hp_m)
          have hp_ge : (X : ℝ) ^ ((11 : ℝ) / 50) ≤ (p : ℝ) := by
            by_contra hlt; push Not at hlt
            exact hq1_sift p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr hlt), hpp, hp_ndvdW', hpq⟩) hp_mq
          exact lt_of_lt_of_le (Real.rpow_lt_rpow_of_exponent_lt hXgt1 (by norm_num)) hp_ge
      rw [hnsq1]
      have hsel_nn := selbergSq_nonneg W' R0 m
      nlinarith
  · push Not at hex
    have hip0 : ind_pos = 0 := Finset.sum_eq_zero fun q1 hq1 => by
      have h := hex q1 hq1
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      rintro ⟨hd, hs⟩; obtain ⟨p, hp, hpd⟩ := h hd; exact hs p hp hpd
    rw [hip0, mul_zero, sub_zero]
    have hsel_nn := selbergSq_nonneg W' R0 m
    have hrest_nn : 0 ≤ c0 * (ind_nonsqf +
        (1 / 2 : ℝ) * (((FullBox4 X R0).filter (fun q => ∏ t : Fin 4, q t = m)).card : ℝ) +
        (1 / 2 : ℝ) * (((FullBox5 X R0).filter (fun q => ∏ t : Fin 5, q t = m)).card : ℝ)) := by positivity
    linarith

/-! ### Main sub-4 pair upper bound `S3_pair_upper_bound` -/

set_option maxHeartbeats 800000 in
private lemma S3_decomp_step {K R zStar Wbad W' R0 X v0 : ℕ} {h : Fin K → ℕ} {i j : Fin K}
    (hR : 1 ≤ R) (hX6 : 10 ^ 6 ≤ X) (hhi : h i ≤ X) (hhj : (h j : ℝ) ≤ (X : ℝ) / 1000)
    (hW1 : 1 ≤ W') (hW2 : 2 ∣ W') (hR0 : 2 ≤ R0) (hR_lt_X : R < X) (hR0_hi : (R0 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4))
    (hR0_lt_X : R0 < X)
    (hX_3 : (3 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100))
    (hX25_big : (20000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 25))
    (hX9200_le_R0 : (X : ℝ) ^ ((9 : ℝ) / 200) ≤ (R0 : ℝ))
    (hlogX_big : (10 ^ 6 : ℝ) ≤ Real.log (X : ℝ))
    (hH2_lo : (24999 / 100000 : ℝ) * ((W'.totient : ℝ) / (W' : ℝ)) * Real.log (X : ℝ) ≤ H2 W' R0)
    (hH2_hi : ∀ u : ℕ, 1 ≤ u → u ≤ R0 →
      H2 W' u ≤ (1 + 1 / (10 ^ 4 : ℝ)) * ((W'.totient : ℝ) / (W' : ℝ)) * (Real.log (u : ℝ) + Real.log (X : ℝ) / (10 ^ 5 : ℝ) + 1))
    (hv0_copj : Nat.Coprime (v0 + h j) W')
    (y : (Fin K → ℕ) → ℝ)
    (hy_supp : ∀ u, u ∉ TZPS.TupleBox K R (Wz zStar Wbad) → y u = 0) :
    let W := Wz zStar Wbad
    let lam := TZPS.lambdaOfY K R W y
    let N0 := (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W')
    let c0 : ℝ := ((39 : ℝ) / 1000) ^ 2
    (∑ n ∈ N0.filter (fun n => (n + h i).Prime ∧ (n + h j).Prime),
        (∑ d ∈ TZPS.SqfTupleBox K R W, if ∀ ℓ : Fin K, d ℓ ∣ n + h ℓ then lam d else 0) ^ 2) ≤
      (1 / Real.log (X : ℝ)) * (∑ n ∈ N0, ArithmeticFunction.vonMangoldt (n + h i) * wPair R W h i j lam n * selbergSq W' R0 (n + h j)) -
      (c0 / Real.log (3 * (X : ℝ))) * (∑ q1 ∈ Q1Set X W',
        ∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧ q1 ∣ n + h j ∧ ∀ p ∈ P_sift X W' q1, ¬ p ∣ (n + h j) / q1),
          ArithmeticFunction.vonMangoldt (n + h i) * wPair R W h i j lam n) +
      (c0 / Real.log (3 * (X : ℝ))) * (∑ n ∈ N0.filter (fun n => ¬ (n + h i).Prime),
          ArithmeticFunction.vonMangoldt (n + h i) * wPair R W h i j lam n) +
      c0 * (∑ n ∈ N0.filter (fun n => ∃ p : ℕ, p.Prime ∧ (X : ℝ) ^ ((1 : ℝ) / 25) < (p : ℝ) ∧ p ^ 2 ∣ n + h j), wPair R W h i j lam n) +
      (c0 / 2) * (∑ n ∈ N0.filter (fun n => (n + h i).Prime),
          wPair R W h i j lam n * (((FullBox4 X R0).filter (fun q => ∏ t : Fin 4, q t = n + h j)).card : ℝ)) +
      (c0 / 2) * (∑ n ∈ N0.filter (fun n => (n + h i).Prime),
          wPair R W h i j lam n * (((FullBox5 X R0).filter (fun q => ∏ t : Fin 5, q t = n + h j)).card : ℝ)) := by
  dsimp only
  set W := Wz zStar Wbad
  set lam := TZPS.lambdaOfY K R W y
  set N0 := (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W')
  set c0 : ℝ := ((39 : ℝ) / 1000) ^ 2
  have hc0_nn : 0 ≤ c0 := by dsimp only [c0]; positivity
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hXgt1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hhjn : h j ≤ X := by
    have : (h j : ℝ) ≤ (X : ℝ) := by linarith
    exact_mod_cast this
  -- Rewrite LHS as `∑ n ∈ N0.filter (fun n => (n+h i).Prime), wPair n * (if (n+h j).Prime then 1 else 0)`
  have hlhs : (∑ n ∈ N0.filter (fun n => (n + h i).Prime ∧ (n + h j).Prime),
        (∑ d ∈ TZPS.SqfTupleBox K R W, if ∀ ℓ : Fin K, d ℓ ∣ n + h ℓ then lam d else 0) ^ 2) =
      ∑ n ∈ N0.filter (fun n => (n + h i).Prime), wPair R W h i j lam n * (if (n + h j).Prime then (1 : ℝ) else 0) := by
    have hmul_ite : ∀ n, wPair R W h i j lam n * (if (n + h j).Prime then (1 : ℝ) else 0) =
        if (n + h j).Prime then wPair R W h i j lam n else 0 := fun n => by split_ifs <;> ring
    simp_rw [hmul_ite]
    rw [← Finset.sum_filter]
    have hfeq : (N0.filter (fun n => (n + h i).Prime)).filter (fun n => (n + h j).Prime) =
        N0.filter (fun n => (n + h i).Prime ∧ (n + h j).Prime) := by ext n; simp only [Finset.mem_filter]; tauto
    rw [hfeq]
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hn0, hpi, hpj⟩ := Finset.mem_filter.mp hn
    have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn0).1
    exact wPair_eq_full_of_primes hR_lt_X y hy_supp hnI.1 hpi hpj
  rw [hlhs]
  -- Apply `pointwise_pair_decomp` to each `n ∈ N0.filter (fun n => (n+h i).Prime)`
  have hpt : ∀ n ∈ N0.filter (fun n => (n + h i).Prime),
      wPair R W h i j lam n * (if (n + h j).Prime then (1 : ℝ) else 0) ≤
      wPair R W h i j lam n * selbergSq W' R0 (n + h j) -
      c0 * (wPair R W h i j lam n * (∑ q1 ∈ Q1Set X W', if q1 ∣ n + h j ∧ ∀ p ∈ P_sift X W' q1, ¬ p ∣ (n + h j) / q1 then (1 : ℝ) else 0)) +
      c0 * (wPair R W h i j lam n * (if ∃ p : ℕ, p.Prime ∧ (X : ℝ) ^ ((1 : ℝ) / 25) < (p : ℝ) ∧ p ^ 2 ∣ n + h j then (1 : ℝ) else 0)) +
      (c0 / 2) * (wPair R W h i j lam n * (((FullBox4 X R0).filter (fun q => ∏ t : Fin 4, q t = n + h j)).card : ℝ)) +
      (c0 / 2) * (wPair R W h i j lam n * (((FullBox5 X R0).filter (fun q => ∏ t : Fin 5, q t = n + h j)).card : ℝ)) := fun n hn => by
    have hn0 := (Finset.mem_filter.mp hn).1
    obtain ⟨hnI, hnW⟩ := Finset.mem_filter.mp hn0
    have hcop_mj : Nat.Coprime (n + h j) W' := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, Nat.add_mod, hnW, ← Nat.add_mod, ← Nat.gcd_rec, Nat.gcd_comm]
      exact hv0_copj.gcd_eq_one
    have hd := pointwise_pair_decomp hW1 hW2 (by omega) hX6 hX_3 hR0_hi hR0_lt_X hH2_lo hH2_hi hX25_big hX9200_le_R0 hlogX_big
      (by have := (Finset.mem_Icc.mp hnI).1; omega) (by have := (Finset.mem_Icc.mp hnI).2; omega) hcop_mj
    have hm := mul_le_mul_of_nonneg_left hd (wPair_nonneg (R := R) (W := W) h i j lam n)
    exact hm.trans_eq (by ring)
  have hsum_pt := Finset.sum_le_sum hpt
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_pt
  -- Convert `T_main` sum from prime `n + h i` to `Λ(n + h i) / log X` over all `N0`
  have hmain_conv : (∑ n ∈ N0.filter (fun n => (n + h i).Prime), wPair R W h i j lam n * selbergSq W' R0 (n + h j)) ≤
      (1 / Real.log (X : ℝ)) * ∑ n ∈ N0, ArithmeticFunction.vonMangoldt (n + h i) * wPair R W h i j lam n * selbergSq W' R0 (n + h j) := by
    have h1 : (∑ n ∈ N0.filter (fun n => (n + h i).Prime), wPair R W h i j lam n * selbergSq W' R0 (n + h j)) ≤
        ∑ n ∈ N0.filter (fun n => (n + h i).Prime),
          (1 / Real.log (X : ℝ)) * (ArithmeticFunction.vonMangoldt (n + h i) * wPair R W h i j lam n * selbergSq W' R0 (n + h j)) := by
      refine Finset.sum_le_sum fun n hn => ?_
      obtain ⟨hn0, hnp⟩ := Finset.mem_filter.mp hn
      rw [ArithmeticFunction.vonMangoldt_apply_prime hnp]
      have hlog_ge : Real.log (X : ℝ) ≤ Real.log ((n + h i : ℕ) : ℝ) :=
        Real.log_le_log hXpos (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn0).1).1; exact_mod_cast (show X ≤ n + h i by omega))
      have h1ge : 1 ≤ (1 / Real.log (X : ℝ)) * Real.log ((n + h i : ℕ) : ℝ) := by
        rw [one_div_mul_eq_div]; exact (one_le_div hlogX_pos).mpr hlog_ge
      have hnn : 0 ≤ wPair R W h i j lam n * selbergSq W' R0 (n + h j) :=
        mul_nonneg (wPair_nonneg h i j lam n) (selbergSq_nonneg _ _ _)
      simpa [mul_assoc, one_mul] using mul_le_mul_of_nonneg_right h1ge hnn
    rw [← Finset.mul_sum] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ N0)
      fun _ _ _ => mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (wPair_nonneg h i j lam _)) (selbergSq_nonneg _ _ _)) (by positivity))
  -- Convert `T_pos` sum from prime `n + h i` to `(Λ - Λ_{nonprime}) / log(3 X)`
  have hlog3X_pos : 0 < Real.log (3 * (X : ℝ)) := Real.log_pos (by linarith)
  have hpos_conv : (1 / Real.log (3 * (X : ℝ))) * (∑ q1 ∈ Q1Set X W',
        ∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧ q1 ∣ n + h j ∧ ∀ p ∈ P_sift X W' q1, ¬ p ∣ (n + h j) / q1),
          ArithmeticFunction.vonMangoldt (n + h i) * wPair R W h i j lam n) -
      (1 / Real.log (3 * (X : ℝ))) * (∑ n ∈ N0.filter (fun n => ¬ (n + h i).Prime),
        ArithmeticFunction.vonMangoldt (n + h i) * wPair R W h i j lam n) ≤
      ∑ n ∈ N0.filter (fun n => (n + h i).Prime),
        wPair R W h i j lam n * (∑ q1 ∈ Q1Set X W', if q1 ∣ n + h j ∧ ∀ p ∈ P_sift X W' q1, ¬ p ∣ (n + h j) / q1 then (1 : ℝ) else 0) := by
    -- Swap `q1` and `n` in the first sum
    have hswap_q1 : (∑ q1 ∈ Q1Set X W',
          ∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧ q1 ∣ n + h j ∧ ∀ p ∈ P_sift X W' q1, ¬ p ∣ (n + h j) / q1),
            ArithmeticFunction.vonMangoldt (n + h i) * wPair R W h i j lam n) =
        ∑ n ∈ N0, ArithmeticFunction.vonMangoldt (n + h i) * wPair R W h i j lam n *
          (∑ q1 ∈ Q1Set X W', if q1 ∣ n + h j ∧ ∀ p ∈ P_sift X W' q1, ¬ p ∣ (n + h j) / q1 then (1 : ℝ) else 0) := by
      have h1 : ∀ q1 ∈ Q1Set X W',
          (∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧ q1 ∣ n + h j ∧ ∀ p ∈ P_sift X W' q1, ¬ p ∣ (n + h j) / q1),
            ArithmeticFunction.vonMangoldt (n + h i) * wPair R W h i j lam n) =
          ∑ n ∈ N0, if q1 ∣ n + h j ∧ ∀ p ∈ P_sift X W' q1, ¬ p ∣ (n + h j) / q1 then
            ArithmeticFunction.vonMangoldt (n + h i) * wPair R W h i j lam n else 0 := fun q1 _ => by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext n; simp only [N0, Finset.mem_filter]; tauto
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    rw [hswap_q1, ← Finset.sum_filter_add_sum_filter_not N0 (fun n => (n + h i).Prime)]
    -- On `n ∈ N0` with `¬ (n + h i).Prime`, `ind_pos ≤ 1`!
    have hind_le1 : ∀ n ∈ N0, (∑ q1 ∈ Q1Set X W', if q1 ∣ n + h j ∧ ∀ p ∈ P_sift X W' q1, ¬ p ∣ (n + h j) / q1 then (1 : ℝ) else 0) ≤ 1 := fun n _ => by
      by_cases hex : ∃ q1 ∈ Q1Set X W', q1 ∣ n + h j ∧ ∀ p ∈ P_sift X W' q1, ¬ p ∣ (n + h j) / q1
      · obtain ⟨q1, hq1_mem, hq1_dvd, hq1_sift⟩ := hex
        obtain ⟨_, hq1_pr, _, _⟩ := Finset.mem_filter.mp hq1_mem
        rw [Finset.sum_eq_single q1]
        · rw [if_pos ⟨hq1_dvd, hq1_sift⟩]
        · intro q2 hq2 hne
          obtain ⟨hq2_I, hq2_pr, _, hq2_ndvd⟩ := Finset.mem_filter.mp hq2
          have hq2_hi : (q2 : ℝ) ≤ (X : ℝ) ^ ((9 : ℝ) / 200) :=
            (Nat.le_floor_iff (Real.rpow_nonneg hXpos.le _)).mp (Finset.mem_Icc.mp hq2_I).2
          have hq2_lt : (q2 : ℝ) < (X : ℝ) ^ ((11 : ℝ) / 50) :=
            lt_of_le_of_lt hq2_hi (Real.rpow_lt_rpow_of_exponent_lt hXgt1 (by norm_num))
          have hq2_inP : q2 ∈ P_sift X W' q1 :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr hq2_lt), hq2_pr, hq2_ndvd, hne⟩
          have hnd : ¬ q2 ∣ n + h j := fun hd =>
            hq1_sift q2 hq2_inP (((Nat.coprime_primes hq2_pr hq1_pr).mpr hne).dvd_of_dvd_mul_left ((Nat.mul_div_cancel' hq1_dvd).symm ▸ hd))
          simp [hnd]
        · intro hnot; exact absurd hq1_mem hnot
      · push Not at hex
        have h0 : (∑ q1 ∈ Q1Set X W', if q1 ∣ n + h j ∧ ∀ p ∈ P_sift X W' q1, ¬ p ∣ (n + h j) / q1 then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun q1 hq1 => by
            simp only [ite_eq_right_iff, one_ne_zero, imp_false]
            rintro ⟨h1, h2⟩; obtain ⟨p, hp, hpd⟩ := hex q1 hq1 h1; exact h2 p hp hpd
        linarith
    have hnp_le : (∑ n ∈ N0.filter (fun n => ¬ (n + h i).Prime),
          ArithmeticFunction.vonMangoldt (n + h i) * wPair R W h i j lam n *
            (∑ q1 ∈ Q1Set X W', if q1 ∣ n + h j ∧ ∀ p ∈ P_sift X W' q1, ¬ p ∣ (n + h j) / q1 then (1 : ℝ) else 0)) ≤
        ∑ n ∈ N0.filter (fun n => ¬ (n + h i).Prime),
          ArithmeticFunction.vonMangoldt (n + h i) * wPair R W h i j lam n :=
      Finset.sum_le_sum fun n hn => by
        simpa [mul_one] using mul_le_mul_of_nonneg_left (hind_le1 n (Finset.mem_filter.mp hn).1)
          (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (wPair_nonneg h i j lam n))
    have hp_le : (1 / Real.log (3 * (X : ℝ))) * (∑ n ∈ N0.filter (fun n => (n + h i).Prime),
          ArithmeticFunction.vonMangoldt (n + h i) * wPair R W h i j lam n *
            (∑ q1 ∈ Q1Set X W', if q1 ∣ n + h j ∧ ∀ p ∈ P_sift X W' q1, ¬ p ∣ (n + h j) / q1 then (1 : ℝ) else 0)) ≤
        ∑ n ∈ N0.filter (fun n => (n + h i).Prime),
          wPair R W h i j lam n * (∑ q1 ∈ Q1Set X W', if q1 ∣ n + h j ∧ ∀ p ∈ P_sift X W' q1, ¬ p ∣ (n + h j) / q1 then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      obtain ⟨hn0, hnp⟩ := Finset.mem_filter.mp hn
      rw [ArithmeticFunction.vonMangoldt_apply_prime hnp]
      have hlog_le : Real.log ((n + h i : ℕ) : ℝ) ≤ Real.log (3 * (X : ℝ)) :=
        Real.log_le_log (by exact_mod_cast hnp.pos) (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn0).1).2; exact_mod_cast (show n + h i ≤ 3 * X by omega))
      have hrat : (1 / Real.log (3 * (X : ℝ))) * Real.log ((n + h i : ℕ) : ℝ) ≤ 1 := by
        rw [one_div_mul_eq_div]; exact (div_le_one hlog3X_pos).mpr hlog_le
      have hnn : 0 ≤ wPair R W h i j lam n *
          (∑ q1 ∈ Q1Set X W', if q1 ∣ n + h j ∧ ∀ p ∈ P_sift X W' q1, ¬ p ∣ (n + h j) / q1 then (1 : ℝ) else 0) :=
        mul_nonneg (wPair_nonneg h i j lam n) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
      simpa [mul_assoc, one_mul] using mul_le_mul_of_nonneg_right hrat hnn
    have hmul_np := mul_le_mul_of_nonneg_left hnp_le (by positivity : 0 ≤ 1 / Real.log (3 * (X : ℝ)))
    linarith [mul_add (1 / Real.log (3 * (X : ℝ)))
      (∑ n ∈ N0.filter (fun n => (n + h i).Prime), ArithmeticFunction.vonMangoldt (n + h i) * wPair R W h i j lam n *
        (∑ q1 ∈ Q1Set X W', if q1 ∣ n + h j ∧ ∀ p ∈ P_sift X W' q1, ¬ p ∣ (n + h j) / q1 then (1 : ℝ) else 0))
      (∑ n ∈ N0.filter (fun n => ¬ (n + h i).Prime), ArithmeticFunction.vonMangoldt (n + h i) * wPair R W h i j lam n *
        (∑ q1 ∈ Q1Set X W', if q1 ∣ n + h j ∧ ∀ p ∈ P_sift X W' q1, ¬ p ∣ (n + h j) / q1 then (1 : ℝ) else 0))]
  -- Non-squarefree indicator sum over `N0.filter (prime)` ≤ over `N0.filter (nsq)`
  have hnsq_conv : (∑ n ∈ N0.filter (fun n => (n + h i).Prime),
        wPair R W h i j lam n * (if ∃ p : ℕ, p.Prime ∧ (X : ℝ) ^ ((1 : ℝ) / 25) < (p : ℝ) ∧ p ^ 2 ∣ n + h j then (1 : ℝ) else 0)) ≤
      ∑ n ∈ N0.filter (fun n => ∃ p : ℕ, p.Prime ∧ (X : ℝ) ^ ((1 : ℝ) / 25) < (p : ℝ) ∧ p ^ 2 ∣ n + h j),
        wPair R W h i j lam n := by
    have h1 : ∀ n ∈ N0.filter (fun n => (n + h i).Prime),
        wPair R W h i j lam n * (if ∃ p : ℕ, p.Prime ∧ (X : ℝ) ^ ((1 : ℝ) / 25) < (p : ℝ) ∧ p ^ 2 ∣ n + h j then (1 : ℝ) else 0) =
        if ∃ p : ℕ, p.Prime ∧ (X : ℝ) ^ ((1 : ℝ) / 25) < (p : ℝ) ∧ p ^ 2 ∣ n + h j then wPair R W h i j lam n else 0 :=
      fun n _ => by split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => by
      obtain ⟨hn1, h2⟩ := Finset.mem_filter.mp hn; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn1).1, h2⟩)
      fun _ _ _ => wPair_nonneg h i j lam _
  have hc0_pos : 0 ≤ c0 := hc0_nn
  have hm_pos := mul_le_mul_of_nonneg_left hpos_conv hc0_pos
  have hm_nsq := mul_le_mul_of_nonneg_left hnsq_conv hc0_pos
  linarith only [hsum_pt, hmain_conv, hm_pos, hm_nsq,
    show c0 * ((1 / Real.log (3 * (X : ℝ))) * (∑ q1 ∈ Q1Set X W',
          ∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧ q1 ∣ n + h j ∧ ∀ p ∈ P_sift X W' q1, ¬ p ∣ (n + h j) / q1),
            ArithmeticFunction.vonMangoldt (n + h i) * wPair R W h i j lam n) -
        (1 / Real.log (3 * (X : ℝ))) * (∑ n ∈ N0.filter (fun n => ¬ (n + h i).Prime),
          ArithmeticFunction.vonMangoldt (n + h i) * wPair R W h i j lam n)) =
      (c0 / Real.log (3 * (X : ℝ))) * (∑ q1 ∈ Q1Set X W',
          ∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧ q1 ∣ n + h j ∧ ∀ p ∈ P_sift X W' q1, ¬ p ∣ (n + h j) / q1),
            ArithmeticFunction.vonMangoldt (n + h i) * wPair R W h i j lam n) -
      (c0 / Real.log (3 * (X : ℝ))) * (∑ n ∈ N0.filter (fun n => ¬ (n + h i).Prime),
          ArithmeticFunction.vonMangoldt (n + h i) * wPair R W h i j lam n) by ring]

set_option maxHeartbeats 800000 in
private lemma S3_loss_combine_step {K R zStar Wbad W' R0 X : ℕ} {h : Fin K → ℕ} {i j : Fin K}
    {C_p B : ℝ} (hC_p : 1 ≤ C_p) (hB_nn : 0 ≤ B)
    (hR : 1 ≤ R) (hX6 : 10 ^ 6 ≤ X) (hW1 : 1 ≤ W') (hR0 : 2 ≤ R0)
    (hX_3 : (3 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100))
    (hX25_big : (20000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 25))
    (hlogX_big : (10 ^ 6 : ℝ) ≤ Real.log (X : ℝ))
    (hH2_tight : ((1 : ℝ) / 4 - 2 / (10 ^ 7 : ℝ)) * ((W'.totient : ℝ) / (W' : ℝ)) * Real.log (X : ℝ) ≤ H2 W' R0)
    (hlogR0_le_X : Real.log (R0 : ℝ) ≤ Real.log (X : ℝ))
    (hlogR0_nn : 0 ≤ Real.log (R0 : ℝ))
    (hNatLog2R0_le : ((Nat.log 2 (R0 ^ 2) : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ))
    (hz_big : (10 ^ 20 : ℝ) * ((K * K + 1 : ℕ) : ℝ) * (Real.log (X : ℝ) + 1) ^ 14 ≤ (zStar : ℝ))
    (y : (Fin K → ℕ) → ℝ)
    (hD2_nn : 0 ≤ D2_pair R (Wz zStar Wbad) i j y)
    (hQpair_nn : 0 ≤ Q2Gen R (Wz zStar Wbad) ({i, j} : Finset (Fin K)) 1 (TZPS.lambdaOfY K R (Wz zStar Wbad) y))
    (hQ_hi : Q2Gen R (Wz zStar Wbad) ({i, j} : Finset (Fin K)) 1 (TZPS.lambdaOfY K R (Wz zStar Wbad) y) ≤
      (1 + 1 / (10 ^ 7 : ℝ)) * D2_pair R (Wz zStar Wbad) i j y)
    (hrec1 : (∑ p ∈ (Finset.Ioc (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 25))) (Nat.floor ((X : ℝ) ^ ((9 : ℝ) / 200)))).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ)) ≤ 1192 / 10000)
    (hrec2 : (∑ p ∈ (Finset.Ioc (Nat.floor ((X : ℝ) ^ ((11 : ℝ) / 50))) R0).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ)) ≤ 1292 / 10000)
    (hrec3 : (∑ p ∈ (Finset.Ioc (Nat.floor ((X : ℝ) ^ ((11 : ℝ) / 50))) (Nat.floor ((X : ℝ) ^ ((53 : ℝ) / 200)))).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ)) ≤ 1882 / 10000)
    (T4 T5 : ℝ)
    (hloss4 : T4 ≤ (106 / 100 : ℝ) * (1012 / 1000 : ℝ) ^ 3 *
        ((X : ℝ) / ((W'.totient : ℝ) * H2 W' R0 * Real.log (A_last4 X : ℝ))) *
        Q2Gen R (Wz zStar Wbad) ({i, j} : Finset (Fin K)) 1 (TZPS.lambdaOfY K R (Wz zStar Wbad) y) *
        (∏ t : Fin 3, ∑ p ∈ (Finset.Ioc (A_b4 X t) (B_b4 X R0 t)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
      (102 * Real.log (X : ℝ) + 2) ^ 3 *
        (((3 * (X : ℝ)) / (W'.totient : ℝ)) *
          (663552 * ((K * K + 1 : ℕ) : ℝ) * ((Nat.log 2 (R0 ^ 2) + 1 : ℕ) : ℝ) * (Real.log (R0 : ℝ) + 1) ^ 7 / (zStar : ℝ)) *
          D2_pair R (Wz zStar Wbad) i j y +
        (648 * (Real.log (R0 : ℝ) + 1) ^ 7 / (W'.totient : ℝ)) * ((TZPS.TupleBox K R (Wz zStar Wbad)).card : ℝ) ^ 2 * B ^ 2 *
          ((Nat.log 2 (W' * R0 ^ 2 * R ^ 2) + 1 : ℕ) : ℝ) * (((3 + 1 : ℕ) : ℝ) * (3 * (X : ℝ) ^ ((24 : ℝ) / 25))) +
        81 * (R0 : ℝ) ^ 2 * (Real.log (R0 : ℝ) + 1) ^ 4 * ((TZPS.TupleBox K R (Wz zStar Wbad)).card : ℝ) ^ 2 * B ^ 2 *
          (C_p ^ (3 + 1) * Real.sqrt (3 * (X : ℝ)) *
            (Real.log (2 * ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) * (3 * (X : ℝ)))) ^ (2 * (3 + 1)))))
    (hloss5 : T5 ≤ (106 / 100 : ℝ) * (1012 / 1000 : ℝ) ^ 4 *
        ((X : ℝ) / ((W'.totient : ℝ) * H2 W' R0 * Real.log (A_last5 X : ℝ))) *
        Q2Gen R (Wz zStar Wbad) ({i, j} : Finset (Fin K)) 1 (TZPS.lambdaOfY K R (Wz zStar Wbad) y) *
        (∏ t : Fin 4, ∑ p ∈ (Finset.Ioc (A_b5 X t) (B_b5 X R0 t)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
      (102 * Real.log (X : ℝ) + 2) ^ 4 *
        (((3 * (X : ℝ)) / (W'.totient : ℝ)) *
          (663552 * ((K * K + 1 : ℕ) : ℝ) * ((Nat.log 2 (R0 ^ 2) + 1 : ℕ) : ℝ) * (Real.log (R0 : ℝ) + 1) ^ 7 / (zStar : ℝ)) *
          D2_pair R (Wz zStar Wbad) i j y +
        (648 * (Real.log (R0 : ℝ) + 1) ^ 7 / (W'.totient : ℝ)) * ((TZPS.TupleBox K R (Wz zStar Wbad)).card : ℝ) ^ 2 * B ^ 2 *
          ((Nat.log 2 (W' * R0 ^ 2 * R ^ 2) + 1 : ℕ) : ℝ) * (((4 + 1 : ℕ) : ℝ) * (3 * (X : ℝ) ^ ((24 : ℝ) / 25))) +
        81 * (R0 : ℝ) ^ 2 * (Real.log (R0 : ℝ) + 1) ^ 4 * ((TZPS.TupleBox K R (Wz zStar Wbad)).card : ℝ) ^ 2 * B ^ 2 *
          (C_p ^ (4 + 1) * Real.sqrt (3 * (X : ℝ)) *
            (Real.log (2 * ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) * (3 * (X : ℝ)))) ^ (2 * (4 + 1))))) :
    let W := Wz zStar Wbad
    let c0 : ℝ := ((39 : ℝ) / 1000) ^ 2
    let scale : ℝ := ((W' : ℝ) / (W'.totient : ℝ)) * ((X : ℝ) / ((W'.totient : ℝ) * (Real.log (X : ℝ)) ^ 2))
    (c0 / 2) * T4 + (c0 / 2) * T5 ≤
      (c0 * (98 / 10000 : ℝ) + c0 * (40 / 10000 : ℝ) + 1 / (10 ^ 8 : ℝ)) * scale * D2_pair R W i j y +
      ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
        ((102 * Real.log (X : ℝ) + 2) ^ 4 *
          ((648 * (Real.log (R0 : ℝ) + 1) ^ 7 / (W'.totient : ℝ)) *
            ((Nat.log 2 (W' * R0 ^ 2 * R ^ 2) + 1 : ℕ) : ℝ) * (15 * (X : ℝ) ^ ((24 : ℝ) / 25)) +
          81 * (R0 : ℝ) ^ 2 * (Real.log (R0 : ℝ) + 1) ^ 4 *
            (C_p ^ 5 * Real.sqrt (3 * (X : ℝ)) *
              (Real.log (2 * ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) * (3 * (X : ℝ)))) ^ 10))) := by
  dsimp only
  set W := Wz zStar Wbad
  set lam := TZPS.lambdaOfY K R W y
  set Qpair := Q2Gen R W ({i, j} : Finset (Fin K)) 1 lam
  set c0 : ℝ := ((39 : ℝ) / 1000) ^ 2
  set scale : ℝ := ((W' : ℝ) / (W'.totient : ℝ)) * ((X : ℝ) / ((W'.totient : ℝ) * (Real.log (X : ℝ)) ^ 2))
  have hc0_nn : 0 ≤ c0 := by dsimp only [c0]; positivity
  have hc0_le1 : c0 ≤ 1 := by dsimp only [c0]; norm_num
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hXgt1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hW_pos : (0 : ℝ) < (W' : ℝ) := by exact_mod_cast hW1
  have hphi_pos : (0 : ℝ) < (W'.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW1
  have hW_div_phi_ge1 : (1 : ℝ) ≤ (W' : ℝ) / (W'.totient : ℝ) :=
    (one_le_div hphi_pos).mpr (by exact_mod_cast Nat.totient_le W')
  have hscale_nn : 0 ≤ scale := by dsimp only [scale]; positivity
  have hX_div_phi_le : (X : ℝ) / (W'.totient : ℝ) ≤ scale * (Real.log (X : ℝ)) ^ 2 := by
    dsimp only [scale]
    have h1 := mul_le_mul_of_nonneg_right hW_div_phi_ge1 (by positivity : 0 ≤ (X : ℝ) / (W'.totient : ℝ))
    refine le_trans (by linarith) (h1.trans_eq ?_)
    field_simp [hphi_pos.ne', hlogX_pos.ne']
  have hz_pos : (0 : ℝ) < (zStar : ℝ) := lt_of_lt_of_le (by positivity) hz_big
  have hH2_pos : 0 < H2 W' R0 := lt_of_lt_of_le (by positivity) hH2_tight
  have hinv_H2 : 1 / H2 W' R0 ≤ (1 / ((1 : ℝ) / 4 - 2 / (10 ^ 7 : ℝ))) * ((W' : ℝ) / (W'.totient : ℝ)) / Real.log (X : ℝ) := by
    have h1 := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < ((1 : ℝ) / 4 - 2 / (10 ^ 7 : ℝ)) * ((W'.totient : ℝ) / (W' : ℝ)) * Real.log (X : ℝ)) hH2_tight
    refine h1.trans_eq ?_
    field_simp [hW_pos.ne', hphi_pos.ne', hlogX_pos.ne']
  have hpert_box : c0 * (102 * Real.log (X : ℝ) + 2) ^ 4 * (((3 * (X : ℝ)) / (W'.totient : ℝ)) *
        (663552 * ((K * K + 1 : ℕ) : ℝ) * ((Nat.log 2 (R0 ^ 2) + 1 : ℕ) : ℝ) * (Real.log (R0 : ℝ) + 1) ^ 7 / (zStar : ℝ)) *
        D2_pair R W i j y) ≤ (1 / (10 ^ 8 : ℝ)) * scale * D2_pair R W i j y := by
    have h102 : (102 * Real.log (X : ℝ) + 2) ^ 4 ≤ (104 : ℝ) ^ 4 * (Real.log (X : ℝ) + 1) ^ 4 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) 4
    have hnl : ((Nat.log 2 (R0 ^ 2) + 1 : ℕ) : ℝ) ≤ 2 * (Real.log (X : ℝ) + 1) := by push_cast; linarith
    have hl7 : (Real.log (R0 : ℝ) + 1) ^ 7 ≤ (Real.log (X : ℝ) + 1) ^ 7 := pow_le_pow_left₀ (by linarith) (by linarith) 7
    have hl2 : (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (X : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hlogX_pos.le (by linarith) 2
    have hX3_le : (3 * (X : ℝ)) / (W'.totient : ℝ) ≤ 3 * scale * (Real.log (X : ℝ) + 1) ^ 2 := by
      rw [mul_div_assoc]
      have h1 := mul_le_mul_of_nonneg_left (hX_div_phi_le.trans (mul_le_mul_of_nonneg_left hl2 hscale_nn)) (by norm_num : (0 : ℝ) ≤ 3)
      linarith only [h1, show (3 : ℝ) * (scale * (Real.log (X : ℝ) + 1) ^ 2) = 3 * scale * (Real.log (X : ℝ) + 1) ^ 2 by ring]
    have hnum_le : c0 * (104 : ℝ) ^ 4 * 3 * 663552 * 2 * ((K * K + 1 : ℕ) : ℝ) * (Real.log (X : ℝ) + 1) ^ 14 ≤
        (1 / (10 ^ 8 : ℝ)) * (zStar : ℝ) := by
      have hc_num : c0 * (104 : ℝ) ^ 4 * 3 * 663552 * 2 ≤ (1 / (10 ^ 8 : ℝ)) * (10 ^ 20 : ℝ) := by dsimp only [c0]; norm_num
      have h1 := mul_le_mul_of_nonneg_right hc_num (by positivity : 0 ≤ ((K * K + 1 : ℕ) : ℝ) * (Real.log (X : ℝ) + 1) ^ 14)
      have h2 := mul_le_mul_of_nonneg_left hz_big (by norm_num : (0 : ℝ) ≤ 1 / (10 ^ 8 : ℝ))
      linarith only [h1, h2,
        show c0 * (104 : ℝ) ^ 4 * 3 * 663552 * 2 * (((K * K + 1 : ℕ) : ℝ) * (Real.log (X : ℝ) + 1) ^ 14) =
          c0 * (104 : ℝ) ^ 4 * 3 * 663552 * 2 * ((K * K + 1 : ℕ) : ℝ) * (Real.log (X : ℝ) + 1) ^ 14 by ring,
        show (1 / (10 ^ 8 : ℝ)) * (10 ^ 20 : ℝ) * (((K * K + 1 : ℕ) : ℝ) * (Real.log (X : ℝ) + 1) ^ 14) =
          (1 / (10 ^ 8 : ℝ)) * ((10 ^ 20 : ℝ) * ((K * K + 1 : ℕ) : ℝ) * (Real.log (X : ℝ) + 1) ^ 14) by ring]
    have hLHS_le : c0 * (102 * Real.log (X : ℝ) + 2) ^ 4 * (((3 * (X : ℝ)) / (W'.totient : ℝ)) *
          (663552 * ((K * K + 1 : ℕ) : ℝ) * ((Nat.log 2 (R0 ^ 2) + 1 : ℕ) : ℝ) * (Real.log (R0 : ℝ) + 1) ^ 7 / (zStar : ℝ)) *
          D2_pair R W i j y) ≤
        ((c0 * (104 : ℝ) ^ 4 * 3 * 663552 * 2 * ((K * K + 1 : ℕ) : ℝ) * (Real.log (X : ℝ) + 1) ^ 14) / (zStar : ℝ)) *
          scale * D2_pair R W i j y := by
      have ha := mul_le_mul h102 hX3_le (by positivity) (by positivity)
      have hb := mul_le_mul hnl hl7 (by positivity) (by positivity)
      have hc := mul_le_mul ha (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 663552 * ((K * K + 1 : ℕ) : ℝ))) hz_pos.le) (by positivity) (by positivity)
      have hd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hc0_nn) hD2_nn
      exact (le_of_eq (by ring)).trans (hd.trans_eq (by ring))
    have hdiv : (c0 * (104 : ℝ) ^ 4 * 3 * 663552 * 2 * ((K * K + 1 : ℕ) : ℝ) * (Real.log (X : ℝ) + 1) ^ 14) / (zStar : ℝ) ≤
        1 / (10 ^ 8 : ℝ) := (div_le_iff₀ hz_pos).mpr hnum_le
    exact hLHS_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv hscale_nn) hD2_nn)
  -- Bound main terms of `(c0 / 2) * hloss4` and `(c0 / 2) * hloss5`
  have hlogAl4 : (909 / 2000 : ℝ) * Real.log (X : ℝ) ≤ Real.log (A_last4 X : ℝ) := by
    dsimp only [A_last4]
    have hge : (X : ℝ) ^ ((91 : ℝ) / 200) / 2 ≤ ((Nat.floor ((X : ℝ) ^ ((91 : ℝ) / 200)) - 1 : ℕ) : ℝ) := by
      have hge20k : (20000 : ℝ) ≤ (X : ℝ) ^ ((91 : ℝ) / 200) :=
        hX25_big.trans (Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num))
      have hfl1 : 1 ≤ Nat.floor ((X : ℝ) ^ ((91 : ℝ) / 200)) := Nat.le_floor (by linarith only [hge20k])
      rw [Nat.cast_sub hfl1, Nat.cast_one]
      linarith only [hge20k, Nat.lt_floor_add_one ((X : ℝ) ^ ((91 : ℝ) / 200))]
    have hl := Real.log_le_log (by positivity) hge
    rw [Real.log_div (Real.rpow_pos_of_pos hXpos _).ne' (by norm_num), Real.log_rpow hXpos] at hl
    have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    linarith only [hl, hlog2, hlogX_big]
  have hlogAl5 : (219 / 1000 : ℝ) * Real.log (X : ℝ) ≤ Real.log (A_last5 X : ℝ) := by
    dsimp only [A_last5]
    have hge : (X : ℝ) ^ ((11 : ℝ) / 50) / 2 ≤ (Nat.floor ((X : ℝ) ^ ((11 : ℝ) / 50)) : ℝ) := by
      have hge20k : (20000 : ℝ) ≤ (X : ℝ) ^ ((11 : ℝ) / 50) :=
        hX25_big.trans (Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num))
      linarith only [hge20k, Nat.lt_floor_add_one ((X : ℝ) ^ ((11 : ℝ) / 50))]
    have hl := Real.log_le_log (by positivity) hge
    rw [Real.log_div (Real.rpow_pos_of_pos hXpos _).ne' (by norm_num), Real.log_rpow hXpos] at hl
    have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    linarith only [hl, hlog2, hlogX_big]
  have hmain4_le : (c0 / 2) * ((106 / 100 : ℝ) * (1012 / 1000 : ℝ) ^ 3 *
        ((X : ℝ) / ((W'.totient : ℝ) * H2 W' R0 * Real.log (A_last4 X : ℝ))) * Qpair *
        ∏ t : Fin 3, ∑ p ∈ (Finset.Ioc (A_b4 X t) (B_b4 X R0 t)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      c0 * (98 / 10000 : ℝ) * scale * D2_pair R W i j y := by
    have hprod4 : (∏ t : Fin 3, ∑ p ∈ (Finset.Ioc (A_b4 X t) (B_b4 X R0 t)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
        (1192 / 10000 : ℝ) * (1292 / 10000 : ℝ) * (1292 / 10000 : ℝ) := by
      rw [Fin.prod_univ_three]; dsimp only [A_b4, B_b4]
      exact mul_le_mul (mul_le_mul hrec1 hrec2 (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num))
        hrec2 (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
    have hinv_Al4 : 1 / Real.log (A_last4 X : ℝ) ≤ (1 / (909 / 2000 : ℝ)) / Real.log (X : ℝ) := by
      have h1 := one_div_le_one_div_of_le (by positivity : 0 < (909 / 2000 : ℝ) * Real.log (X : ℝ)) hlogAl4
      refine h1.trans_eq ?_; field_simp [hlogX_pos.ne']
    have hfrac : (X : ℝ) / ((W'.totient : ℝ) * H2 W' R0 * Real.log (A_last4 X : ℝ)) ≤
        (1 / (((1 : ℝ) / 4 - 2 / (10 ^ 7 : ℝ)) * (909 / 2000 : ℝ))) * scale := by
      have hrew : (X : ℝ) / ((W'.totient : ℝ) * H2 W' R0 * Real.log (A_last4 X : ℝ)) =
          ((X : ℝ) / (W'.totient : ℝ)) * (1 / H2 W' R0) * (1 / Real.log (A_last4 X : ℝ)) := by ring
      rw [hrew]
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hinv_H2 (by positivity : 0 ≤ (X : ℝ) / (W'.totient : ℝ)))
        hinv_Al4 (by positivity) (by positivity)
      refine h1.trans_eq ?_; dsimp only [scale]; field_simp [hW_pos.ne', hphi_pos.ne', hlogX_pos.ne']
    have hcomb := mul_le_mul (mul_le_mul hfrac hQ_hi hQpair_nn (by positivity)) hprod4
      (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    have hcomb2 := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ (c0 / 2) * ((106 / 100 : ℝ) * (1012 / 1000 : ℝ) ^ 3))
    have hnum : (1 / 2 : ℝ) * (106 / 100 : ℝ) * (1012 / 1000 : ℝ) ^ 3 *
        (1 / (((1 : ℝ) / 4 - 2 / (10 ^ 7 : ℝ)) * (909 / 2000 : ℝ))) * (1 + 1 / (10 ^ 7 : ℝ)) *
        ((1192 / 10000 : ℝ) * (1292 / 10000 : ℝ) * (1292 / 10000 : ℝ)) ≤ 98 / 10000 := by norm_num
    have hnum2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hc0_nn) (mul_nonneg hscale_nn hD2_nn)
    linarith only [hcomb2, hnum2,
      show (c0 / 2) * ((106 / 100 : ℝ) * (1012 / 1000 : ℝ) ^ 3 *
            ((X : ℝ) / ((W'.totient : ℝ) * H2 W' R0 * Real.log (A_last4 X : ℝ))) * Qpair *
            ∏ t : Fin 3, ∑ p ∈ (Finset.Ioc (A_b4 X t) (B_b4 X R0 t)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
          (c0 / 2) * ((106 / 100 : ℝ) * (1012 / 1000 : ℝ) ^ 3) *
            (((X : ℝ) / ((W'.totient : ℝ) * H2 W' R0 * Real.log (A_last4 X : ℝ))) * Qpair *
              ∏ t : Fin 3, ∑ p ∈ (Finset.Ioc (A_b4 X t) (B_b4 X R0 t)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) by ring,
      show (c0 / 2) * ((106 / 100 : ℝ) * (1012 / 1000 : ℝ) ^ 3) *
            ((1 / (((1 : ℝ) / 4 - 2 / (10 ^ 7 : ℝ)) * (909 / 2000 : ℝ))) * scale * ((1 + 1 / (10 ^ 7 : ℝ)) * D2_pair R W i j y) *
              ((1192 / 10000 : ℝ) * (1292 / 10000 : ℝ) * (1292 / 10000 : ℝ))) =
          c0 * ((1 / 2 : ℝ) * (106 / 100 : ℝ) * (1012 / 1000 : ℝ) ^ 3 *
            (1 / (((1 : ℝ) / 4 - 2 / (10 ^ 7 : ℝ)) * (909 / 2000 : ℝ))) * (1 + 1 / (10 ^ 7 : ℝ)) *
            ((1192 / 10000 : ℝ) * (1292 / 10000 : ℝ) * (1292 / 10000 : ℝ))) * (scale * D2_pair R W i j y) by ring,
      show c0 * (98 / 10000 : ℝ) * (scale * D2_pair R W i j y) = c0 * (98 / 10000 : ℝ) * scale * D2_pair R W i j y by ring]
  have hmain5_le : (c0 / 2) * ((106 / 100 : ℝ) * (1012 / 1000 : ℝ) ^ 4 *
        ((X : ℝ) / ((W'.totient : ℝ) * H2 W' R0 * Real.log (A_last5 X : ℝ))) * Qpair *
        ∏ t : Fin 4, ∑ p ∈ (Finset.Ioc (A_b5 X t) (B_b5 X R0 t)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      c0 * (40 / 10000 : ℝ) * scale * D2_pair R W i j y := by
    have hprod5 : (∏ t : Fin 4, ∑ p ∈ (Finset.Ioc (A_b5 X t) (B_b5 X R0 t)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
        (1192 / 10000 : ℝ) * (1292 / 10000 : ℝ) * (1292 / 10000 : ℝ) * (1882 / 10000 : ℝ) := by
      rw [Fin.prod_univ_four]; dsimp only [A_b5, B_b5]
      exact mul_le_mul (mul_le_mul (mul_le_mul hrec1 hrec2 (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num))
        hrec2 (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num))
        hrec3 (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
    have hinv_Al5 : 1 / Real.log (A_last5 X : ℝ) ≤ (1 / (219 / 1000 : ℝ)) / Real.log (X : ℝ) := by
      have h1 := one_div_le_one_div_of_le (by positivity : 0 < (219 / 1000 : ℝ) * Real.log (X : ℝ)) hlogAl5
      refine h1.trans_eq ?_; field_simp [hlogX_pos.ne']
    have hfrac : (X : ℝ) / ((W'.totient : ℝ) * H2 W' R0 * Real.log (A_last5 X : ℝ)) ≤
        (1 / (((1 : ℝ) / 4 - 2 / (10 ^ 7 : ℝ)) * (219 / 1000 : ℝ))) * scale := by
      have hrew : (X : ℝ) / ((W'.totient : ℝ) * H2 W' R0 * Real.log (A_last5 X : ℝ)) =
          ((X : ℝ) / (W'.totient : ℝ)) * (1 / H2 W' R0) * (1 / Real.log (A_last5 X : ℝ)) := by ring
      rw [hrew]
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hinv_H2 (by positivity : 0 ≤ (X : ℝ) / (W'.totient : ℝ)))
        hinv_Al5 (by positivity) (by positivity)
      refine h1.trans_eq ?_; dsimp only [scale]; field_simp [hW_pos.ne', hphi_pos.ne', hlogX_pos.ne']
    have hcomb := mul_le_mul (mul_le_mul hfrac hQ_hi hQpair_nn (by positivity)) hprod5
      (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    have hcomb2 := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ (c0 / 2) * ((106 / 100 : ℝ) * (1012 / 1000 : ℝ) ^ 4))
    have hnum : (1 / 2 : ℝ) * (106 / 100 : ℝ) * (1012 / 1000 : ℝ) ^ 4 *
        (1 / (((1 : ℝ) / 4 - 2 / (10 ^ 7 : ℝ)) * (219 / 1000 : ℝ))) * (1 + 1 / (10 ^ 7 : ℝ)) *
        ((1192 / 10000 : ℝ) * (1292 / 10000 : ℝ) * (1292 / 10000 : ℝ) * (1882 / 10000 : ℝ)) ≤ 40 / 10000 := by norm_num
    have hnum2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hc0_nn) (mul_nonneg hscale_nn hD2_nn)
    linarith only [hcomb2, hnum2,
      show (c0 / 2) * ((106 / 100 : ℝ) * (1012 / 1000 : ℝ) ^ 4 *
            ((X : ℝ) / ((W'.totient : ℝ) * H2 W' R0 * Real.log (A_last5 X : ℝ))) * Qpair *
            ∏ t : Fin 4, ∑ p ∈ (Finset.Ioc (A_b5 X t) (B_b5 X R0 t)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
          (c0 / 2) * ((106 / 100 : ℝ) * (1012 / 1000 : ℝ) ^ 4) *
            (((X : ℝ) / ((W'.totient : ℝ) * H2 W' R0 * Real.log (A_last5 X : ℝ))) * Qpair *
              ∏ t : Fin 4, ∑ p ∈ (Finset.Ioc (A_b5 X t) (B_b5 X R0 t)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) by ring,
      show (c0 / 2) * ((106 / 100 : ℝ) * (1012 / 1000 : ℝ) ^ 4) *
            ((1 / (((1 : ℝ) / 4 - 2 / (10 ^ 7 : ℝ)) * (219 / 1000 : ℝ))) * scale * ((1 + 1 / (10 ^ 7 : ℝ)) * D2_pair R W i j y) *
              ((1192 / 10000 : ℝ) * (1292 / 10000 : ℝ) * (1292 / 10000 : ℝ) * (1882 / 10000 : ℝ))) =
          c0 * ((1 / 2 : ℝ) * (106 / 100 : ℝ) * (1012 / 1000 : ℝ) ^ 4 *
            (1 / (((1 : ℝ) / 4 - 2 / (10 ^ 7 : ℝ)) * (219 / 1000 : ℝ))) * (1 + 1 / (10 ^ 7 : ℝ)) *
            ((1192 / 10000 : ℝ) * (1292 / 10000 : ℝ) * (1292 / 10000 : ℝ) * (1882 / 10000 : ℝ))) * (scale * D2_pair R W i j y) by ring,
      show c0 * (40 / 10000 : ℝ) * (scale * D2_pair R W i j y) = c0 * (40 / 10000 : ℝ) * scale * D2_pair R W i j y by ring]
  -- Combine error terms of `(c0 / 2) * hloss4` and `(c0 / 2) * hloss5`
  have hbox_pow : (102 * Real.log (X : ℝ) + 2) ^ 3 ≤ (102 * Real.log (X : ℝ) + 2) ^ 4 :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have hLbig_ge1 : (1 : ℝ) ≤ Real.log (2 * ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) * (3 * (X : ℝ))) := by
    have h1 : (1 : ℕ) ≤ W' * R0 ^ 2 * R ^ 2 := Nat.mul_pos (Nat.mul_pos hW1 (pow_pos (by omega) 2)) (pow_pos hR 2)
    have h6 : Real.exp 1 ≤ 2 * ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) * (3 * (X : ℝ)) := by
      have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h1R : (1 : ℝ) ≤ ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1
      nlinarith
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h6
  have hCp4_le5 : C_p ^ 4 ≤ C_p ^ 5 := pow_le_pow_right₀ hC_p (by omega)
  have hL8_le10 : (Real.log (2 * ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) * (3 * (X : ℝ)))) ^ 8 ≤
      (Real.log (2 * ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) * (3 * (X : ℝ)))) ^ 10 :=
    pow_le_pow_right₀ hLbig_ge1 (by omega)
  have herr_loss_comb : (c0 / 2) * ((102 * Real.log (X : ℝ) + 2) ^ 3 *
        (((3 * (X : ℝ)) / (W'.totient : ℝ)) *
          (663552 * ((K * K + 1 : ℕ) : ℝ) * ((Nat.log 2 (R0 ^ 2) + 1 : ℕ) : ℝ) * (Real.log (R0 : ℝ) + 1) ^ 7 / (zStar : ℝ)) *
          D2_pair R W i j y +
        (648 * (Real.log (R0 : ℝ) + 1) ^ 7 / (W'.totient : ℝ)) * ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
          ((Nat.log 2 (W' * R0 ^ 2 * R ^ 2) + 1 : ℕ) : ℝ) * (((3 + 1 : ℕ) : ℝ) * (3 * (X : ℝ) ^ ((24 : ℝ) / 25))) +
        81 * (R0 : ℝ) ^ 2 * (Real.log (R0 : ℝ) + 1) ^ 4 * ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
          (C_p ^ (3 + 1) * Real.sqrt (3 * (X : ℝ)) *
            (Real.log (2 * ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) * (3 * (X : ℝ)))) ^ (2 * (3 + 1))))) +
      (c0 / 2) * ((102 * Real.log (X : ℝ) + 2) ^ 4 *
        (((3 * (X : ℝ)) / (W'.totient : ℝ)) *
          (663552 * ((K * K + 1 : ℕ) : ℝ) * ((Nat.log 2 (R0 ^ 2) + 1 : ℕ) : ℝ) * (Real.log (R0 : ℝ) + 1) ^ 7 / (zStar : ℝ)) *
          D2_pair R W i j y +
        (648 * (Real.log (R0 : ℝ) + 1) ^ 7 / (W'.totient : ℝ)) * ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
          ((Nat.log 2 (W' * R0 ^ 2 * R ^ 2) + 1 : ℕ) : ℝ) * (((4 + 1 : ℕ) : ℝ) * (3 * (X : ℝ) ^ ((24 : ℝ) / 25))) +
        81 * (R0 : ℝ) ^ 2 * (Real.log (R0 : ℝ) + 1) ^ 4 * ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
          (C_p ^ (4 + 1) * Real.sqrt (3 * (X : ℝ)) *
            (Real.log (2 * ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) * (3 * (X : ℝ)))) ^ (2 * (4 + 1))))) ≤
      (1 / (10 ^ 8 : ℝ)) * scale * D2_pair R W i j y +
      ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
        ((102 * Real.log (X : ℝ) + 2) ^ 4 *
          ((648 * (Real.log (R0 : ℝ) + 1) ^ 7 / (W'.totient : ℝ)) *
            ((Nat.log 2 (W' * R0 ^ 2 * R ^ 2) + 1 : ℕ) : ℝ) * (15 * (X : ℝ) ^ ((24 : ℝ) / 25)) +
          81 * (R0 : ℝ) ^ 2 * (Real.log (R0 : ℝ) + 1) ^ 4 *
            (C_p ^ 5 * Real.sqrt (3 * (X : ℝ)) *
              (Real.log (2 * ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) * (3 * (X : ℝ)))) ^ 10))) := by
    set E1 := ((3 * (X : ℝ)) / (W'.totient : ℝ)) *
      (663552 * ((K * K + 1 : ℕ) : ℝ) * ((Nat.log 2 (R0 ^ 2) + 1 : ℕ) : ℝ) * (Real.log (R0 : ℝ) + 1) ^ 7 / (zStar : ℝ)) *
      D2_pair R W i j y
    set E2 := (648 * (Real.log (R0 : ℝ) + 1) ^ 7 / (W'.totient : ℝ)) * ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
      ((Nat.log 2 (W' * R0 ^ 2 * R ^ 2) + 1 : ℕ) : ℝ) * (15 * (X : ℝ) ^ ((24 : ℝ) / 25))
    set E3 := 81 * (R0 : ℝ) ^ 2 * (Real.log (R0 : ℝ) + 1) ^ 4 * ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
      (C_p ^ 5 * Real.sqrt (3 * (X : ℝ)) *
        (Real.log (2 * ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) * (3 * (X : ℝ)))) ^ 10)
    have hE1_nn : 0 ≤ E1 := by dsimp only [E1]; positivity
    have hE2_nn : 0 ≤ E2 := by dsimp only [E2]; positivity
    have hE3_nn : 0 ≤ E3 := by dsimp only [E3]; positivity
    have h4_le : (((3 + 1 : ℕ) : ℝ) * (3 * (X : ℝ) ^ ((24 : ℝ) / 25))) ≤ 15 * (X : ℝ) ^ ((24 : ℝ) / 25) := by
      push_cast; linarith [Real.rpow_nonneg hXpos.le ((24 : ℝ) / 25)]
    have h5_eq : (((4 + 1 : ℕ) : ℝ) * (3 * (X : ℝ) ^ ((24 : ℝ) / 25))) = 15 * (X : ℝ) ^ ((24 : ℝ) / 25) := by
      push_cast; ring
    have hE2_4 : (648 * (Real.log (R0 : ℝ) + 1) ^ 7 / (W'.totient : ℝ)) * ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
          ((Nat.log 2 (W' * R0 ^ 2 * R ^ 2) + 1 : ℕ) : ℝ) * (((3 + 1 : ℕ) : ℝ) * (3 * (X : ℝ) ^ ((24 : ℝ) / 25))) ≤ E2 :=
      mul_le_mul_of_nonneg_left h4_le (by positivity)
    have hE3_4 : 81 * (R0 : ℝ) ^ 2 * (Real.log (R0 : ℝ) + 1) ^ 4 * ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
          (C_p ^ (3 + 1) * Real.sqrt (3 * (X : ℝ)) *
            (Real.log (2 * ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) * (3 * (X : ℝ)))) ^ (2 * (3 + 1))) ≤ E3 :=
      mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right hCp4_le5 (Real.sqrt_nonneg _))
        hL8_le10 (by positivity) (by positivity)) (by positivity)
    have hup4 := mul_le_mul_of_nonneg_left (mul_le_mul hbox_pow (add_le_add (add_le_add (le_refl E1) hE2_4) hE3_4) (by positivity) (by positivity)) (by positivity : 0 ≤ c0 / 2)
    have hup5 : (c0 / 2) * ((102 * Real.log (X : ℝ) + 2) ^ 4 * (E1 +
          (648 * (Real.log (R0 : ℝ) + 1) ^ 7 / (W'.totient : ℝ)) * ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
            ((Nat.log 2 (W' * R0 ^ 2 * R ^ 2) + 1 : ℕ) : ℝ) * (((4 + 1 : ℕ) : ℝ) * (3 * (X : ℝ) ^ ((24 : ℝ) / 25))) +
          E3)) =
        (c0 / 2) * ((102 * Real.log (X : ℝ) + 2) ^ 4 * (E1 + E2 + E3)) := by
      rw [h5_eq]
    have hc0_E23 : c0 * ((102 * Real.log (X : ℝ) + 2) ^ 4 * (E2 + E3)) ≤ (102 * Real.log (X : ℝ) + 2) ^ 4 * (E2 + E3) :=
      mul_le_of_le_one_left (by positivity) hc0_le1
    have hrhs_eq : (102 * Real.log (X : ℝ) + 2) ^ 4 * (E2 + E3) =
        ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
          ((102 * Real.log (X : ℝ) + 2) ^ 4 *
            ((648 * (Real.log (R0 : ℝ) + 1) ^ 7 / (W'.totient : ℝ)) *
              ((Nat.log 2 (W' * R0 ^ 2 * R ^ 2) + 1 : ℕ) : ℝ) * (15 * (X : ℝ) ^ ((24 : ℝ) / 25)) +
            81 * (R0 : ℝ) ^ 2 * (Real.log (R0 : ℝ) + 1) ^ 4 *
              (C_p ^ 5 * Real.sqrt (3 * (X : ℝ)) *
                (Real.log (2 * ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) * (3 * (X : ℝ)))) ^ 10))) := by
      dsimp only [E2, E3]; ring
    calc _ ≤ (c0 / 2) * ((102 * Real.log (X : ℝ) + 2) ^ 4 * (E1 + E2 + E3)) +
              (c0 / 2) * ((102 * Real.log (X : ℝ) + 2) ^ 4 * (E1 + E2 + E3)) := add_le_add hup4 hup5.le
      _ = c0 * (102 * Real.log (X : ℝ) + 2) ^ 4 * E1 + c0 * ((102 * Real.log (X : ℝ) + 2) ^ 4 * (E2 + E3)) := by ring
      _ ≤ (1 / (10 ^ 8 : ℝ)) * scale * D2_pair R W i j y + (102 * Real.log (X : ℝ) + 2) ^ 4 * (E2 + E3) := add_le_add hpert_box hc0_E23
      _ = _ := by rw [hrhs_eq]
  have hloss4_m := mul_le_mul_of_nonneg_left hloss4 (by positivity : 0 ≤ c0 / 2)
  have hloss5_m := mul_le_mul_of_nonneg_left hloss5 (by positivity : 0 ≤ c0 / 2)
  rw [mul_add] at hloss4_m hloss5_m
  linarith only [hloss4_m, hloss5_m, hmain4_le, hmain5_le, herr_loss_comb,
    show (c0 * (98 / 10000 : ℝ) + c0 * (40 / 10000 : ℝ) + 1 / (10 ^ 8 : ℝ)) * scale * D2_pair R W i j y =
      c0 * (98 / 10000 : ℝ) * scale * D2_pair R W i j y + c0 * (40 / 10000 : ℝ) * scale * D2_pair R W i j y +
      (1 / (10 ^ 8 : ℝ)) * scale * D2_pair R W i j y by ring]

set_option maxHeartbeats 1600000 in
/-- Sub-4 pair upper bound: for sufficiently large `X`,
`S3^{(i,j)} ≤ (3999978 / 1000000) * (W'/φ(W')) * (X / (φ(W') (log X)^2)) * D2_pair + Err_add`. -/
theorem S3_pair_upper_bound :
    ∃ (X_up0 : ℕ) (u0_up C_p : ℝ), 10 ^ 6 ≤ X_up0 ∧ Real.exp 10.1 ≤ u0_up ∧ 1 ≤ C_p ∧
    ∀ {K R zStar Wbad W' R0 D X v0 : ℕ} {h : Fin K → ℕ} {i j : Fin K}
      (hij : i ≠ j) (hWb : 1 ≤ Wbad) (hR : 1 ≤ R) (hX : X_up0 ≤ X)
      (hhi : h i ≤ X) (hhj : (h j : ℝ) ≤ (X : ℝ) / 1000)
      (hW1 : 1 ≤ W') (hW2 : 2 ∣ W') (hW3 : 3 ∣ W') (hW'_dvd : W' ∣ Wz zStar Wbad)
      (hR0 : 2 ≤ R0) (hR_lt_X : R < X) (hR0_lt_X : R0 < X)
      (hR0_lo : (X : ℝ) ^ ((1 : ℝ) / 4 - 1 / (10 ^ 7 : ℝ)) - 1 ≤ (R0 : ℝ))
      (hR0_hi : (R0 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4))
      (hD : 20000 ≤ D)
      (hWle : (W' : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100))
      (hWlo : ∀ p : ℕ, p.Prime → p ≤ D → p ∣ W')
      (hWu0 : ∀ p : ℕ, p.Prime → (p : ℝ) < u0_up → p ∣ W')
      (hlog_sm : Real.log (X : ℝ) / ((D : ℝ) * Real.log (D : ℝ)) ≤ 1 / 2)
      (hH2_hi : ∀ u : ℕ, 1 ≤ u → u ≤ R0 →
        H2 W' u ≤ (1 + 1 / (10 ^ 4 : ℝ)) * ((W'.totient : ℝ) / (W' : ℝ)) * (Real.log (u : ℝ) + Real.log (X : ℝ) / (10 ^ 5 : ℝ) + 1))
      (hz : 10 ^ 10 * (K * K + 1) ≤ zStar)
      (hzR : (10 ^ 9 : ℝ) * Real.log (R : ℝ) ≤ (zStar : ℝ))
      (hz_big : (10 ^ 20 : ℝ) * ((K * K + 1 : ℕ) : ℝ) * (Real.log (X : ℝ) + 1) ^ 14 ≤ (zStar : ℝ))
      (hPqX : 100 * (K + 1) * (Nat.log 2 X + 1) ≤ zStar)
      (hv0_copi : Nat.Coprime (v0 + h i) W')
      (hv0_copj : Nat.Coprime (v0 + h j) W')
      (hdiff : ∀ u v : Fin K, u ≠ v → ∀ p : ℕ, p.Prime → p ∣ Int.natAbs ((h u : ℤ) - (h v : ℤ)) → p ∣ W')
      {C_grh : ℝ} (hC_grh : 0 < C_grh)
      (hgrh : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
        |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = a % q))
          (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
          C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
      (y : (Fin K → ℕ) → ℝ)
      (hy_supp : ∀ u, u ∉ TZPS.TupleBox K R (Wz zStar Wbad) → y u = 0)
      (hy_nn : ∀ u, 0 ≤ y u)
      (hy_dec : ∀ u c : Fin K → ℕ, (∀ ℓ, 1 ≤ c ℓ) → y (fun ℓ => u ℓ * c ℓ) ≤ y u)
      {B : ℝ} (hB_nn : 0 ≤ B)
      (hB : ∀ d ∈ TZPS.TupleBox K R (Wz zStar Wbad), |TZPS.lambdaOfY K R (Wz zStar Wbad) y d| ≤ B),
      let W := Wz zStar Wbad
      let lam := TZPS.lambdaOfY K R W y
      (∑ n ∈ ((Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W')).filter
          (fun n => (n + h i).Prime ∧ (n + h j).Prime),
        (∑ d ∈ TZPS.SqfTupleBox K R W, if ∀ ℓ : Fin K, d ℓ ∣ n + h ℓ then lam d else 0) ^ 2) ≤
        (3999978 / 1000000 : ℝ) * ((W' : ℝ) / (W'.totient : ℝ)) *
          ((X : ℝ) / ((W'.totient : ℝ) * (Real.log (X : ℝ)) ^ 2)) * D2_pair R W i j y +
        ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
          (81 * (R0 : ℝ) ^ 2 * (Real.log (R0 : ℝ) + 1) ^ 4 *
              (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (R0 : ℝ) ^ 2 * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2) +
            (Real.log (X : ℝ) + 1) * (X : ℝ) ^ ((1 : ℝ) / 2 - 2 / (10 ^ 7 : ℝ)) *
              (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (X : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2) +
            2 * Real.sqrt (3 * (X : ℝ)) * (Real.log (3 * (X : ℝ))) ^ 2 +
            10 * (X : ℝ) ^ ((24 : ℝ) / 25) +
            (102 * Real.log (X : ℝ) + 2) ^ 4 *
              ((648 * (Real.log (R0 : ℝ) + 1) ^ 7 / (W'.totient : ℝ)) *
                  ((Nat.log 2 (W' * R0 ^ 2 * R ^ 2) + 1 : ℕ) : ℝ) * (15 * (X : ℝ) ^ ((24 : ℝ) / 25)) +
                81 * (R0 : ℝ) ^ 2 * (Real.log (R0 : ℝ) + 1) ^ 4 *
                  (C_p ^ 5 * Real.sqrt (3 * (X : ℝ)) *
                    (Real.log (2 * ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) * (3 * (X : ℝ)))) ^ 10))) := by
  obtain ⟨X_pos0, u0_pos, hXpos0_6, hu0_exp, hTpos⟩ := T_pos_Lambda_lower_bound
  obtain ⟨C_p, hC_p, hTrect⟩ := T_loss_rect_upper
  obtain ⟨X_m1, _, hm1⟩ := sum_prime_recip_Ioc_le (α := 1 / 25) (β := 9 / 200) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨X_m2, _, hm2⟩ := sum_prime_recip_Ioc_le (α := 11 / 50) (β := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨X_m3, _, hm3⟩ := sum_prime_recip_Ioc_le (α := 11 / 50) (β := 53 / 200) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨T_log, _, hTlog⟩ := eventually_log_pow_le_rpow (C := 1 / 16000) (α := 15 / 200) (by norm_num) (by norm_num) 2
  set X_log : ℕ := Nat.ceil T_log
  set X_c : ℕ := max (Nat.ceil (Real.exp (10 ^ 8 : ℝ))) (max X_pos0 (max X_m1 (max X_m2 (max X_m3 X_log))))
  refine ⟨X_c, u0_pos, C_p, ?_, hu0_exp, hC_p, ?_⟩
  · exact hXpos0_6.trans ((le_max_left _ _).trans (le_max_right _ _))
  intro K R zStar Wbad W' R0 D X v0 h i j hij hWb hR hX hhi hhj hW1 hW2 hW3 hW'_dvd hR0 hR_lt_X hR0_lt_X
    hR0_lo hR0_hi hD hWle hWlo hWu0 hlog_sm hH2_hi hz hzR hz_big hPqX hv0_copi hv0_copj hdiff C_grh hC_grh hgrh
    y hy_supp hy_nn hy_dec B hB_nn hB
  dsimp only
  set W := Wz zStar Wbad
  set lam := TZPS.lambdaOfY K R W y
  set Qpair := Q2Gen R W ({i, j} : Finset (Fin K)) 1 lam
  set N0 := (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W')
  set c0 : ℝ := ((39 : ℝ) / 1000) ^ 2
  have hc0_nn : 0 ≤ c0 := by dsimp only [c0]; positivity
  have hX6 : 10 ^ 6 ≤ X := (hXpos0_6.trans ((le_max_left _ _).trans (le_max_right _ _))).trans hX
  have hX_pos0 : X_pos0 ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hX_m1 : X_m1 ≤ X := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hX
  have hX_m2 : X_m2 ≤ X := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hX
  have hX_m3 : X_m3 ≤ X := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hX
  have hX_log : X_log ≤ X := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hXgt1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hlogX_8 : (10 ^ 8 : ℝ) ≤ Real.log (X : ℝ) :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _)
      ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hX)))
  have hlogX_big : (10 ^ 6 : ℝ) ≤ Real.log (X : ℝ) := by linarith only [hlogX_8]
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlogX_big]
  have hX_3 : (3 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100) :=
    calc (3 : ℝ) ≤ (10 ^ 4 : ℝ) + 1 := by norm_num
      _ ≤ Real.exp (10 ^ 4 : ℝ) := Real.add_one_le_exp _
      _ ≤ Real.exp (((1 : ℝ) / 100) * Real.log (X : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hlogX_big])
      _ = (X : ℝ) ^ ((1 : ℝ) / 100) := by rw [← Real.log_rpow hXpos, Real.exp_log (Real.rpow_pos_of_pos hXpos _)]
  have hX25_big : (20000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 25) :=
    calc (20000 : ℝ) ≤ (4 * 10 ^ 4 : ℝ) + 1 := by norm_num
      _ ≤ Real.exp (4 * 10 ^ 4 : ℝ) := Real.add_one_le_exp _
      _ ≤ Real.exp (((1 : ℝ) / 25) * Real.log (X : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hlogX_big])
      _ = (X : ℝ) ^ ((1 : ℝ) / 25) := by rw [← Real.log_rpow hXpos, Real.exp_log (Real.rpow_pos_of_pos hXpos _)]
  have hX9200_le_R0 : (X : ℝ) ^ ((9 : ℝ) / 200) ≤ (R0 : ℝ) := by
    have h1 : (2 : ℝ) * (X : ℝ) ^ ((9 : ℝ) / 200) ≤ (X : ℝ) ^ ((1 : ℝ) / 4 - 1 / (10 ^ 7 : ℝ)) := by
      have h2 : (2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4 - 1 / (10 ^ 7 : ℝ) - 9 / 200) :=
        (by linarith : (2 : ℝ) ≤ 3).trans (hX_3.trans (Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num)))
      have hm := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hXpos.le ((9 : ℝ) / 200))
      rwa [← Real.rpow_add hXpos, show ((1 : ℝ) / 4 - 1 / (10 ^ 7 : ℝ) - 9 / 200) + 9 / 200 = 1 / 4 - 1 / (10 ^ 7 : ℝ) by ring] at hm
    have h2 : (1 : ℝ) ≤ (X : ℝ) ^ ((9 : ℝ) / 200) := Real.one_le_rpow hXgt1.le (by norm_num)
    linarith
  -- `H2 W' R0 ≥ (1/4 - 2/10^7) * (φ(W')/W') * log X`
  have hH2_tight : ((1 : ℝ) / 4 - 2 / (10 ^ 7 : ℝ)) * ((W'.totient : ℝ) / (W' : ℝ)) * Real.log (X : ℝ) ≤ H2 W' R0 := by
    have h1 := H2_ge_totient_div_mul_log hW1 hW2 (by omega : 1 ≤ R0)
    have hR0_half : (X : ℝ) ^ ((1 : ℝ) / 4 - 1 / (10 ^ 7 : ℝ)) / 2 ≤ (R0 : ℝ) := by
      have h2 : (2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4 - 1 / (10 ^ 7 : ℝ)) :=
        (by linarith : (2 : ℝ) ≤ 3).trans (hX_3.trans (Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num)))
      linarith
    have hlogR0 : ((1 : ℝ) / 4 - 2 / (10 ^ 7 : ℝ)) * Real.log (X : ℝ) ≤ Real.log (R0 : ℝ) := by
      have hl := Real.log_le_log (by positivity) hR0_half
      rw [Real.log_div (Real.rpow_pos_of_pos hXpos _).ne' (by norm_num), Real.log_rpow hXpos] at hl
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      linarith only [hl, hlog2, hlogX_8]
    have hmul := mul_le_mul_of_nonneg_left hlogR0 (by positivity : 0 ≤ (W'.totient : ℝ) / (W' : ℝ))
    linarith only [h1, hmul,
      show (W'.totient : ℝ) / (W' : ℝ) * (((1 : ℝ) / 4 - 2 / (10 ^ 7 : ℝ)) * Real.log (X : ℝ)) =
        ((1 : ℝ) / 4 - 2 / (10 ^ 7 : ℝ)) * ((W'.totient : ℝ) / (W' : ℝ)) * Real.log (X : ℝ) by ring]
  have hH2_lo : (24999 / 100000 : ℝ) * ((W'.totient : ℝ) / (W' : ℝ)) * Real.log (X : ℝ) ≤ H2 W' R0 := by
    have hnum : (24999 / 100000 : ℝ) ≤ (1 : ℝ) / 4 - 2 / (10 ^ 7 : ℝ) := by norm_num
    have hmul := mul_le_mul_of_nonneg_right hnum (by positivity : 0 ≤ ((W'.totient : ℝ) / (W' : ℝ)) * Real.log (X : ℝ))
    linarith only [hH2_tight, hmul,
      show (24999 / 100000 : ℝ) * ((W'.totient : ℝ) / (W' : ℝ)) * Real.log (X : ℝ) =
        (24999 / 100000 : ℝ) * (((W'.totient : ℝ) / (W' : ℝ)) * Real.log (X : ℝ)) by ring,
      show ((1 : ℝ) / 4 - 2 / (10 ^ 7 : ℝ)) * ((W'.totient : ℝ) / (W' : ℝ)) * Real.log (X : ℝ) =
        ((1 : ℝ) / 4 - 2 / (10 ^ 7 : ℝ)) * (((W'.totient : ℝ) / (W' : ℝ)) * Real.log (X : ℝ)) by ring]
  -- `Q2Gen_one_tight_bounds`: `(1 - 10⁻⁷) * D2_pair ≤ Qpair ≤ (1 + 10⁻⁷) * D2_pair`
  have hQ_tb := Q2Gen_one_tight_bounds hWb hR hz hzR ({i, j} : Finset (Fin K)) y hy_supp hy_nn hy_dec
  rw [D2Gen_pair hij] at hQ_tb
  have hD2_nn : 0 ≤ D2_pair R W i j y := by
    rw [← D2Gen_pair hij]; exact Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  have hQpair_nn : 0 ≤ Qpair := by
    have := hQ_tb.1; nlinarith
  have hS3_decomp := S3_decomp_step hR hX6 hhi hhj hW1 hW2 hR0 hR_lt_X hR0_hi hR0_lt_X
    hX_3 hX25_big hX9200_le_R0 hlogX_big hH2_lo hH2_hi hv0_copj y hy_supp
  dsimp only at hS3_decomp
  -- Step 2: Plug in `T_main_upper_bound`, `T_pos_Lambda_lower_bound`, non-prime `Λ`, `T_loss_nonsqf_upper`, `T_loss_rect_upper` (`k = 3, 4`)
  set scale : ℝ := ((W' : ℝ) / (W'.totient : ℝ)) * ((X : ℝ) / ((W'.totient : ℝ) * (Real.log (X : ℝ)) ^ 2))
  have hW_pos : (0 : ℝ) < (W' : ℝ) := by exact_mod_cast hW1
  have hphi_pos : (0 : ℝ) < (W'.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW1
  have hW_div_phi_ge1 : (1 : ℝ) ≤ (W' : ℝ) / (W'.totient : ℝ) :=
    (one_le_div hphi_pos).mpr (by exact_mod_cast Nat.totient_le W')
  have hscale_nn : 0 ≤ scale := by dsimp only [scale]; positivity
  have hX_div_phi_le : (X : ℝ) / (W'.totient : ℝ) ≤ scale * (Real.log (X : ℝ)) ^ 2 := by
    dsimp only [scale]
    have h1 := mul_le_mul_of_nonneg_right hW_div_phi_ge1 (by positivity : 0 ≤ (X : ℝ) / (W'.totient : ℝ))
    refine le_trans (by linarith) (h1.trans_eq ?_)
    field_simp [hphi_pos.ne', hlogX_pos.ne']
  have hR0_sq_le_X : R0 ^ 2 ≤ X := by
    have hsq : ((R0 ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) := by
      rw [Nat.cast_pow]
      calc (R0 : ℝ) ^ 2 ≤ ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hR0_hi 2
        _ = (X : ℝ) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
        _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _
    exact_mod_cast hsq
  have hPq_R0 : 100 * (K + 1) * (Nat.log 2 (R0 ^ 2) + 1) ≤ zStar :=
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right hR0_sq_le_X) 1)).trans hPqX
  have hlogR0_le_X : Real.log (R0 : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < R0 by omega)) (by exact_mod_cast hR0_lt_X.le)
  have hlogR0_nn : 0 ≤ Real.log (R0 : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ R0 by omega))
  have hlog_sm_R0 : Real.log (R0 : ℝ) / ((D : ℝ) * Real.log (D : ℝ)) ≤ 1 / 2 :=
    (div_le_div_of_nonneg_right hlogR0_le_X (by positivity)).trans hlog_sm
  have hNatLog2X_le : ((Nat.log 2 X : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 X) ≤ (X : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hl := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hl
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith
  have hNatLog2R0_le : ((Nat.log 2 (R0 ^ 2) : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) :=
    (by exact_mod_cast Nat.log_mono_right hR0_sq_le_X : ((Nat.log 2 (R0 ^ 2) : ℕ) : ℝ) ≤ ((Nat.log 2 X : ℕ) : ℝ)).trans hNatLog2X_le
  have hz_pos : (0 : ℝ) < (zStar : ℝ) := lt_of_lt_of_le (by positivity) hz_big
  have hlogX1_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) + 1 := by linarith
  have hH2_pos : 0 < H2 W' R0 := lt_of_lt_of_le (by positivity) hH2_tight
  have hinv_H2 : 1 / H2 W' R0 ≤ (1 / ((1 : ℝ) / 4 - 2 / (10 ^ 7 : ℝ))) * ((W' : ℝ) / (W'.totient : ℝ)) / Real.log (X : ℝ) := by
    have h1 := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < ((1 : ℝ) / 4 - 2 / (10 ^ 7 : ℝ)) * ((W'.totient : ℝ) / (W' : ℝ)) * Real.log (X : ℝ)) hH2_tight
    refine h1.trans_eq ?_
    field_simp [hW_pos.ne', hphi_pos.ne', hlogX_pos.ne']
  have hlog3X_pos : 0 < Real.log (3 * (X : ℝ)) := Real.log_pos (by linarith)
  have hlogX_div_3X : (999 / 1000 : ℝ) ≤ Real.log (X : ℝ) / Real.log (3 * (X : ℝ)) := by
    rw [le_div_iff₀ hlog3X_pos]
    have hlog3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
    rw [Real.log_mul (by norm_num) hXpos.ne']
    linarith
  have hinv_logX_le1 : 1 / Real.log (X : ℝ) ≤ 1 := by rw [div_le_one hlogX_pos]; linarith
  have hc0_le1 : c0 ≤ 1 := by dsimp only [c0]; norm_num
  have hhjn : h j ≤ X := by
    have h1 : (h j : ℝ) ≤ (X : ℝ) := by linarith only [hhj, hXpos]
    exact_mod_cast h1
  -- (2a) `T_main` upper bound divided by `Real.log X`
  have hB_main : (1 / Real.log (X : ℝ)) * (∑ n ∈ N0, ArithmeticFunction.vonMangoldt (n + h i) * wPair R W h i j lam n * selbergSq W' R0 (n + h j)) ≤
      (4000004 / 1000000 + 1 / (10 ^ 8 : ℝ)) * scale * D2_pair R W i j y +
      ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
        (81 * (R0 : ℝ) ^ 2 * (Real.log (R0 : ℝ) + 1) ^ 4 *
          (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (R0 : ℝ) ^ 2 * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2)) := by
    have htm := T_main_upper_bound hij hWb hR (by omega : 3 ≤ X) hhi hW1 hW2 hW3 hW'_dvd hR0 (by omega : 4 ≤ D)
      hWlo hlog_sm_R0 hz hzR hPq_R0 hv0_copi hdiff hC_grh hgrh y hy_supp hy_nn hy_dec hB_nn hB
    have hmul := mul_le_mul_of_nonneg_left htm (by positivity : 0 ≤ 1 / Real.log (X : ℝ))
    rw [mul_add, mul_add] at hmul
    have hm1 : (1 / Real.log (X : ℝ)) * (((X : ℝ) / ((W'.totient : ℝ) * H2 W' R0)) * Qpair) ≤
        (4000004 / 1000000 : ℝ) * scale * D2_pair R W i j y := by
      have h1 : (1 / Real.log (X : ℝ)) * (((X : ℝ) / ((W'.totient : ℝ) * H2 W' R0)) * Qpair) =
          ((X : ℝ) / ((W'.totient : ℝ) * Real.log (X : ℝ))) * (1 / H2 W' R0) * Qpair := by ring
      rw [h1]
      have h2 : ((X : ℝ) / ((W'.totient : ℝ) * Real.log (X : ℝ))) * (1 / H2 W' R0) * Qpair ≤
          ((X : ℝ) / ((W'.totient : ℝ) * Real.log (X : ℝ))) *
            ((1 / ((1 : ℝ) / 4 - 2 / (10 ^ 7 : ℝ))) * ((W' : ℝ) / (W'.totient : ℝ)) / Real.log (X : ℝ)) *
            ((1 + 1 / (10 ^ 7 : ℝ)) * D2_pair R W i j y) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hinv_H2 (by positivity)) hQ_tb.2 hQpair_nn (by positivity)
      refine h2.trans ?_
      have hre : ((X : ℝ) / ((W'.totient : ℝ) * Real.log (X : ℝ))) *
            ((1 / ((1 : ℝ) / 4 - 2 / (10 ^ 7 : ℝ))) * ((W' : ℝ) / (W'.totient : ℝ)) / Real.log (X : ℝ)) *
            ((1 + 1 / (10 ^ 7 : ℝ)) * D2_pair R W i j y) =
          ((1 + 1 / (10 ^ 7 : ℝ)) / ((1 : ℝ) / 4 - 2 / (10 ^ 7 : ℝ))) * (scale * D2_pair R W i j y) := by
        dsimp only [scale]; field_simp [hphi_pos.ne', hlogX_pos.ne']
      rw [hre]
      have hnum : (1 + 1 / (10 ^ 7 : ℝ)) / ((1 : ℝ) / 4 - 2 / (10 ^ 7 : ℝ)) ≤ 4000004 / 1000000 := by norm_num
      have := mul_le_mul_of_nonneg_right hnum (mul_nonneg hscale_nn hD2_nn)
      linarith only [this, show (4000004 / 1000000 : ℝ) * (scale * D2_pair R W i j y) =
        (4000004 / 1000000 : ℝ) * scale * D2_pair R W i j y by ring]
    have hm2 : (1 / Real.log (X : ℝ)) * (((X : ℝ) / (W'.totient : ℝ)) *
          (663552 * ((K * K + 1 : ℕ) : ℝ) * ((Nat.log 2 (R0 ^ 2) + 1 : ℕ) : ℝ) * (Real.log (R0 : ℝ) + 1) ^ 7 / (zStar : ℝ)) *
          D2_pair R W i j y) ≤ (1 / (10 ^ 8 : ℝ)) * scale * D2_pair R W i j y := by
      have hfac1 : (1 / Real.log (X : ℝ)) * ((X : ℝ) / (W'.totient : ℝ)) ≤ scale * (Real.log (X : ℝ) + 1) := by
        have h1 := mul_le_mul_of_nonneg_left hX_div_phi_le (by positivity : 0 ≤ 1 / Real.log (X : ℝ))
        have h2 : (1 / Real.log (X : ℝ)) * (scale * (Real.log (X : ℝ)) ^ 2) = scale * Real.log (X : ℝ) := by
          field_simp [hlogX_pos.ne']
        have h3 : scale * Real.log (X : ℝ) ≤ scale * (Real.log (X : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hscale_nn
        linarith only [h1, h2, h3]
      have hnum_le : 663552 * ((K * K + 1 : ℕ) : ℝ) * ((Nat.log 2 (R0 ^ 2) + 1 : ℕ) : ℝ) * (Real.log (R0 : ℝ) + 1) ^ 7 *
            (Real.log (X : ℝ) + 1) ≤ (1 / (10 ^ 8 : ℝ)) * (zStar : ℝ) := by
        have h1 : ((Nat.log 2 (R0 ^ 2) + 1 : ℕ) : ℝ) ≤ 2 * (Real.log (X : ℝ) + 1) := by push_cast; linarith
        have h2 : (Real.log (R0 : ℝ) + 1) ^ 7 ≤ (Real.log (X : ℝ) + 1) ^ 7 := pow_le_pow_left₀ (by linarith) (by linarith) 7
        have h3 : (Real.log (X : ℝ) + 1) ^ 9 ≤ (Real.log (X : ℝ) + 1) ^ 14 := pow_le_pow_right₀ hlogX1_ge1 (by omega)
        have h4 : 663552 * ((K * K + 1 : ℕ) : ℝ) * ((Nat.log 2 (R0 ^ 2) + 1 : ℕ) : ℝ) * (Real.log (R0 : ℝ) + 1) ^ 7 *
              (Real.log (X : ℝ) + 1) ≤
            (2 * 663552 : ℝ) * ((K * K + 1 : ℕ) : ℝ) * (Real.log (X : ℝ) + 1) ^ 9 := by
          have ha := mul_le_mul h1 h2 (by positivity) (by positivity)
          have hb := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 663552 * ((K * K + 1 : ℕ) : ℝ))
          have hc := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ Real.log (X : ℝ) + 1)
          exact (le_of_eq (by ring)).trans (hc.trans_eq (by ring))
        have h5 : (2 * 663552 : ℝ) * ((K * K + 1 : ℕ) : ℝ) * (Real.log (X : ℝ) + 1) ^ 9 ≤
            (1 / (10 ^ 8 : ℝ)) * ((10 ^ 20 : ℝ) * ((K * K + 1 : ℕ) : ℝ) * (Real.log (X : ℝ) + 1) ^ 14) := by
          have ha := mul_le_mul (by norm_num : (2 * 663552 : ℝ) ≤ (1 / (10 ^ 8 : ℝ)) * (10 ^ 20 : ℝ)) h3 (by positivity) (by positivity)
          have hb := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ ((K * K + 1 : ℕ) : ℝ))
          linarith only [hb,
            show (2 * 663552 : ℝ) * (Real.log (X : ℝ) + 1) ^ 9 * ((K * K + 1 : ℕ) : ℝ) =
              (2 * 663552 : ℝ) * ((K * K + 1 : ℕ) : ℝ) * (Real.log (X : ℝ) + 1) ^ 9 by ring,
            show (1 / (10 ^ 8 : ℝ)) * (10 ^ 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 14 * ((K * K + 1 : ℕ) : ℝ) =
              (1 / (10 ^ 8 : ℝ)) * ((10 ^ 20 : ℝ) * ((K * K + 1 : ℕ) : ℝ) * (Real.log (X : ℝ) + 1) ^ 14) by ring]
        exact (h4.trans h5).trans (mul_le_mul_of_nonneg_left hz_big (by norm_num))
      have hdiv_le : 663552 * ((K * K + 1 : ℕ) : ℝ) * ((Nat.log 2 (R0 ^ 2) + 1 : ℕ) : ℝ) * (Real.log (R0 : ℝ) + 1) ^ 7 / (zStar : ℝ) *
            (Real.log (X : ℝ) + 1) ≤ 1 / (10 ^ 8 : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hz_pos]; exact hnum_le
      have hstep := mul_le_mul_of_nonneg_right hfac1 (by positivity : 0 ≤
        663552 * ((K * K + 1 : ℕ) : ℝ) * ((Nat.log 2 (R0 ^ 2) + 1 : ℕ) : ℝ) * (Real.log (R0 : ℝ) + 1) ^ 7 / (zStar : ℝ) * D2_pair R W i j y)
      have hstep2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv_le hscale_nn) hD2_nn
      linarith only [hstep, hstep2,
        show (1 / Real.log (X : ℝ)) * (((X : ℝ) / (W'.totient : ℝ)) *
              (663552 * ((K * K + 1 : ℕ) : ℝ) * ((Nat.log 2 (R0 ^ 2) + 1 : ℕ) : ℝ) * (Real.log (R0 : ℝ) + 1) ^ 7 / (zStar : ℝ)) *
              D2_pair R W i j y) =
            (1 / Real.log (X : ℝ)) * ((X : ℝ) / (W'.totient : ℝ)) *
              (663552 * ((K * K + 1 : ℕ) : ℝ) * ((Nat.log 2 (R0 ^ 2) + 1 : ℕ) : ℝ) * (Real.log (R0 : ℝ) + 1) ^ 7 / (zStar : ℝ) * D2_pair R W i j y) by ring,
        show scale * (Real.log (X : ℝ) + 1) *
              (663552 * ((K * K + 1 : ℕ) : ℝ) * ((Nat.log 2 (R0 ^ 2) + 1 : ℕ) : ℝ) * (Real.log (R0 : ℝ) + 1) ^ 7 / (zStar : ℝ) * D2_pair R W i j y) =
            scale * (663552 * ((K * K + 1 : ℕ) : ℝ) * ((Nat.log 2 (R0 ^ 2) + 1 : ℕ) : ℝ) * (Real.log (R0 : ℝ) + 1) ^ 7 / (zStar : ℝ) * (Real.log (X : ℝ) + 1)) * D2_pair R W i j y by ring,
        show scale * (1 / (10 ^ 8 : ℝ)) * D2_pair R W i j y = (1 / (10 ^ 8 : ℝ)) * scale * D2_pair R W i j y by ring]
    have hm3 : (1 / Real.log (X : ℝ)) * (81 * (R0 : ℝ) ^ 2 * (Real.log (R0 : ℝ) + 1) ^ 4 * ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
          (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (R0 : ℝ) ^ 2 * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2)) ≤
        ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
          (81 * (R0 : ℝ) ^ 2 * (Real.log (R0 : ℝ) + 1) ^ 4 *
            (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (R0 : ℝ) ^ 2 * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2)) := by
      have hnn : 0 ≤ 81 * (R0 : ℝ) ^ 2 * (Real.log (R0 : ℝ) + 1) ^ 4 * ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
          (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (R0 : ℝ) ^ 2 * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2) := by positivity
      exact (mul_le_of_le_one_left hnn hinv_logX_le1).trans_eq (by ring)
    linarith only [hmul, hm1, hm2, hm3,
      show (4000004 / 1000000 : ℝ) * scale * D2_pair R W i j y + (1 / (10 ^ 8 : ℝ)) * scale * D2_pair R W i j y =
        (4000004 / 1000000 + 1 / (10 ^ 8 : ℝ)) * scale * D2_pair R W i j y by ring]
  -- (2b) `T_pos` lower bound multiplied by `c0 / Real.log (3 * X)`
  have hB_pos : (c0 * (329 / 10000 : ℝ) - 1 / (10 ^ 8 : ℝ)) * scale * D2_pair R W i j y -
      ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
        ((Real.log (X : ℝ) + 1) * (X : ℝ) ^ ((1 : ℝ) / 2 - 2 / (10 ^ 7 : ℝ)) *
          (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (X : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2)) ≤
      (c0 / Real.log (3 * (X : ℝ))) * (∑ q1 ∈ Q1Set X W',
        ∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧ q1 ∣ n + h j ∧ ∀ p ∈ P_sift X W' q1, ¬ p ∣ (n + h j) / q1),
          ArithmeticFunction.vonMangoldt (n + h i) * wPair R W h i j lam n) := by
    have htp := hTpos hij hWb hR hX_pos0 hhi hhjn hW1 hW2 hW'_dvd hD hWle hWlo hWu0 hlog_sm hz hzR hPqX hv0_copi hdiff
      hC_grh hgrh y hy_supp hy_nn hy_dec hQpair_nn hB_nn hB
    have hmul := mul_le_mul_of_nonneg_left htp (by positivity : 0 ≤ c0 / Real.log (3 * (X : ℝ)))
    rw [mul_sub, mul_sub] at hmul
    have hc0_div_le : c0 / Real.log (3 * (X : ℝ)) ≤ 1 := by
      rw [div_le_one hlog3X_pos]; linarith [Real.log_le_log hXpos (by linarith : (X : ℝ) ≤ 3 * (X : ℝ))]
    have hm1 : c0 * (329 / 10000 : ℝ) * scale * D2_pair R W i j y ≤
        (c0 / Real.log (3 * (X : ℝ))) * ((33 / 1000 : ℝ) * ((W' : ℝ) / (W'.totient : ℝ)) *
          ((X : ℝ) / ((W'.totient : ℝ) * Real.log (X : ℝ))) * Qpair) := by
      have hre : (c0 / Real.log (3 * (X : ℝ))) * ((33 / 1000 : ℝ) * ((W' : ℝ) / (W'.totient : ℝ)) *
            ((X : ℝ) / ((W'.totient : ℝ) * Real.log (X : ℝ))) * Qpair) =
          c0 * (33 / 1000 : ℝ) * (Real.log (X : ℝ) / Real.log (3 * (X : ℝ))) * scale * Qpair := by
        dsimp only [scale]; field_simp [hphi_pos.ne', hlogX_pos.ne', hlog3X_pos.ne']
      rw [hre]
      have h1 : c0 * (33 / 1000 : ℝ) * (999 / 1000 : ℝ) * scale * ((1 - 1 / (10 ^ 7 : ℝ)) * D2_pair R W i j y) ≤
          c0 * (33 / 1000 : ℝ) * (Real.log (X : ℝ) / Real.log (3 * (X : ℝ))) * scale * Qpair :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogX_div_3X (by positivity)) hscale_nn)
          hQ_tb.1 (by positivity) (by positivity)
      have hnum : (329 / 10000 : ℝ) ≤ (33 / 1000 : ℝ) * (999 / 1000 : ℝ) * (1 - 1 / (10 ^ 7 : ℝ)) := by norm_num
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hc0_nn) (mul_nonneg hscale_nn hD2_nn)
      linarith only [h1, h2,
        show c0 * ((33 / 1000 : ℝ) * (999 / 1000 : ℝ) * (1 - 1 / (10 ^ 7 : ℝ))) * (scale * D2_pair R W i j y) =
          c0 * (33 / 1000 : ℝ) * (999 / 1000 : ℝ) * scale * ((1 - 1 / (10 ^ 7 : ℝ)) * D2_pair R W i j y) by ring,
        show c0 * (329 / 10000 : ℝ) * (scale * D2_pair R W i j y) = c0 * (329 / 10000 : ℝ) * scale * D2_pair R W i j y by ring]
    have hm2 : (c0 / Real.log (3 * (X : ℝ))) * (((X : ℝ) / (W'.totient : ℝ)) *
          (4096 * ((K * K + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * (Real.log (X : ℝ) + 1) ^ 2 / (zStar : ℝ)) *
          D2_pair R W i j y) ≤ (1 / (10 ^ 8 : ℝ)) * scale * D2_pair R W i j y := by
      have h1 : (c0 / Real.log (3 * (X : ℝ))) * ((X : ℝ) / (W'.totient : ℝ)) ≤ scale * (Real.log (X : ℝ) + 1) ^ 2 := by
        have hle := mul_le_mul_of_nonneg_right hc0_div_le (by positivity : 0 ≤ (X : ℝ) / (W'.totient : ℝ))
        have hsq : (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (X : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hlogX_pos.le (by linarith) 2
        have hsc := mul_le_mul_of_nonneg_left hsq hscale_nn
        linarith only [hle, hX_div_phi_le, hsc]
      have hnum_le : 4096 * ((K * K + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * (Real.log (X : ℝ) + 1) ^ 2 *
            (Real.log (X : ℝ) + 1) ^ 2 ≤ (1 / (10 ^ 8 : ℝ)) * (zStar : ℝ) := by
        have ha : ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ 2 * (Real.log (X : ℝ) + 1) := by push_cast; linarith
        have hb : (Real.log (X : ℝ) + 1) ^ 5 ≤ (Real.log (X : ℝ) + 1) ^ 14 := pow_le_pow_right₀ hlogX1_ge1 (by omega)
        have hc : 4096 * ((K * K + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * (Real.log (X : ℝ) + 1) ^ 2 * (Real.log (X : ℝ) + 1) ^ 2 ≤
            (2 * 4096 : ℝ) * ((K * K + 1 : ℕ) : ℝ) * (Real.log (X : ℝ) + 1) ^ 5 := by
          have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 4096 * ((K * K + 1 : ℕ) : ℝ)))
            (by positivity : 0 ≤ (Real.log (X : ℝ) + 1) ^ 2 * (Real.log (X : ℝ) + 1) ^ 2)
          linarith only [hm,
            show 4096 * ((K * K + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * ((Real.log (X : ℝ) + 1) ^ 2 * (Real.log (X : ℝ) + 1) ^ 2) =
              4096 * ((K * K + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * (Real.log (X : ℝ) + 1) ^ 2 * (Real.log (X : ℝ) + 1) ^ 2 by ring,
            show 4096 * ((K * K + 1 : ℕ) : ℝ) * (2 * (Real.log (X : ℝ) + 1)) * ((Real.log (X : ℝ) + 1) ^ 2 * (Real.log (X : ℝ) + 1) ^ 2) =
              (2 * 4096 : ℝ) * ((K * K + 1 : ℕ) : ℝ) * (Real.log (X : ℝ) + 1) ^ 5 by ring]
        have hd : (2 * 4096 : ℝ) * ((K * K + 1 : ℕ) : ℝ) * (Real.log (X : ℝ) + 1) ^ 5 ≤
            (1 / (10 ^ 8 : ℝ)) * ((10 ^ 20 : ℝ) * ((K * K + 1 : ℕ) : ℝ) * (Real.log (X : ℝ) + 1) ^ 14) := by
          have hm := mul_le_mul_of_nonneg_right
            (mul_le_mul (by norm_num : (2 * 4096 : ℝ) ≤ (1 / (10 ^ 8 : ℝ)) * (10 ^ 20 : ℝ)) hb (by positivity) (by positivity))
            (by positivity : 0 ≤ ((K * K + 1 : ℕ) : ℝ))
          linarith only [hm,
            show (2 * 4096 : ℝ) * (Real.log (X : ℝ) + 1) ^ 5 * ((K * K + 1 : ℕ) : ℝ) =
              (2 * 4096 : ℝ) * ((K * K + 1 : ℕ) : ℝ) * (Real.log (X : ℝ) + 1) ^ 5 by ring,
            show (1 / (10 ^ 8 : ℝ)) * (10 ^ 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 14 * ((K * K + 1 : ℕ) : ℝ) =
              (1 / (10 ^ 8 : ℝ)) * ((10 ^ 20 : ℝ) * ((K * K + 1 : ℕ) : ℝ) * (Real.log (X : ℝ) + 1) ^ 14) by ring]
        exact (hc.trans hd).trans (mul_le_mul_of_nonneg_left hz_big (by norm_num))
      have hdiv_le : 4096 * ((K * K + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * (Real.log (X : ℝ) + 1) ^ 2 / (zStar : ℝ) *
            (Real.log (X : ℝ) + 1) ^ 2 ≤ 1 / (10 ^ 8 : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hz_pos]; exact hnum_le
      have hstep := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤
        4096 * ((K * K + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * (Real.log (X : ℝ) + 1) ^ 2 / (zStar : ℝ) * D2_pair R W i j y)
      have hstep2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv_le hscale_nn) hD2_nn
      linarith only [hstep, hstep2,
        show (c0 / Real.log (3 * (X : ℝ))) * (((X : ℝ) / (W'.totient : ℝ)) *
              (4096 * ((K * K + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * (Real.log (X : ℝ) + 1) ^ 2 / (zStar : ℝ)) *
              D2_pair R W i j y) =
            (c0 / Real.log (3 * (X : ℝ))) * ((X : ℝ) / (W'.totient : ℝ)) *
              (4096 * ((K * K + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * (Real.log (X : ℝ) + 1) ^ 2 / (zStar : ℝ) * D2_pair R W i j y) by ring,
        show scale * (Real.log (X : ℝ) + 1) ^ 2 *
              (4096 * ((K * K + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * (Real.log (X : ℝ) + 1) ^ 2 / (zStar : ℝ) * D2_pair R W i j y) =
            scale * (4096 * ((K * K + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * (Real.log (X : ℝ) + 1) ^ 2 / (zStar : ℝ) * (Real.log (X : ℝ) + 1) ^ 2) * D2_pair R W i j y by ring,
        show scale * (1 / (10 ^ 8 : ℝ)) * D2_pair R W i j y = (1 / (10 ^ 8 : ℝ)) * scale * D2_pair R W i j y by ring]
    have hm3 : (c0 / Real.log (3 * (X : ℝ))) * ((Real.log (X : ℝ) + 1) * (X : ℝ) ^ ((1 : ℝ) / 2 - 2 / (10 ^ 7 : ℝ)) *
          ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
          (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (X : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2)) ≤
        ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
          ((Real.log (X : ℝ) + 1) * (X : ℝ) ^ ((1 : ℝ) / 2 - 2 / (10 ^ 7 : ℝ)) *
            (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (X : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2)) := by
      have hnn : 0 ≤ (Real.log (X : ℝ) + 1) * (X : ℝ) ^ ((1 : ℝ) / 2 - 2 / (10 ^ 7 : ℝ)) *
          ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
          (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (X : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2) := by positivity
      exact (mul_le_of_le_one_left hnn hc0_div_le).trans_eq (by ring)
    linarith only [hmul, hm1, hm2, hm3,
      show c0 * (329 / 10000 : ℝ) * scale * D2_pair R W i j y - (1 / (10 ^ 8 : ℝ)) * scale * D2_pair R W i j y =
        (c0 * (329 / 10000 : ℝ) - 1 / (10 ^ 8 : ℝ)) * scale * D2_pair R W i j y by ring]
  -- (2c) Non-prime `Λ(n + h i)` term
  clear hTpos
  have hB_np : (c0 / Real.log (3 * (X : ℝ))) * (∑ n ∈ N0.filter (fun n => ¬ (n + h i).Prime),
        ArithmeticFunction.vonMangoldt (n + h i) * wPair R W h i j lam n) ≤
      ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 * (2 * Real.sqrt (3 * (X : ℝ)) * (Real.log (3 * (X : ℝ))) ^ 2) := by
    have hc0_div_le : c0 / Real.log (3 * (X : ℝ)) ≤ 1 := by
      rw [div_le_one hlog3X_pos]; linarith [Real.log_le_log hXpos (by linarith : (X : ℝ) ≤ 3 * (X : ℝ))]
    have hw_bd : ∀ n, wPair R W h i j lam n ≤ ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 := fun n => by
      unfold wPair
      have h1 : |∑ d ∈ (TZPS.TupleBox K R W).filter (fun d => d i = 1 ∧ d j = 1),
          if ∀ ℓ : Fin K, d ℓ ∣ n + h ℓ then lam d else 0| ≤ ((TZPS.TupleBox K R W).card : ℝ) * B := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc _ ≤ ∑ _d ∈ (TZPS.TupleBox K R W).filter (fun d => d i = 1 ∧ d j = 1), B :=
              Finset.sum_le_sum fun d hd => by split_ifs; exact hB d (Finset.mem_filter.mp hd).1; simp [hB_nn]
          _ = (((TZPS.TupleBox K R W).filter (fun d => d i = 1 ∧ d j = 1)).card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((TZPS.TupleBox K R W).card : ℝ) * B :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hB_nn
      have hsq := sq_le_sq.mpr (h1.trans_eq (abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hB_nn)).symm)
      rwa [mul_pow] at hsq
    have hsum1 : (∑ n ∈ N0.filter (fun n => ¬ (n + h i).Prime),
          ArithmeticFunction.vonMangoldt (n + h i) * wPair R W h i j lam n) ≤
        ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
          (∑ n ∈ N0.filter (fun n => ¬ (n + h i).Prime), ArithmeticFunction.vonMangoldt (n + h i)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun n _ => by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hw_bd n) ArithmeticFunction.vonMangoldt_nonneg
    have hsum2 : (∑ n ∈ N0.filter (fun n => ¬ (n + h i).Prime), ArithmeticFunction.vonMangoldt (n + h i)) ≤
        ∑ m ∈ (Finset.Icc 1 (3 * X)).filter (fun m => ¬ m.Prime), ArithmeticFunction.vonMangoldt m := by
      have himg : (N0.filter (fun n => ¬ (n + h i).Prime)).image (fun n => n + h i) ⊆
          (Finset.Icc 1 (3 * X)).filter (fun m => ¬ m.Prime) := by
        intro m hm; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
        obtain ⟨hn0, hnp⟩ := Finset.mem_filter.mp hn
        have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn0).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hnp⟩
      have hinj : Set.InjOn (fun n => n + h i) ((N0.filter (fun n => ¬ (n + h i).Prime)) : Set ℕ) :=
        fun _ _ _ _ heq => by dsimp only at heq; omega
      rw [← Finset.sum_image (f := fun m => ArithmeticFunction.vonMangoldt m) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have hnp3 := sum_vonMangoldt_nonprime_le (3 * X) (by omega)
    have hcast3 : ((3 * X : ℕ) : ℝ) = 3 * (X : ℝ) := by push_cast; ring
    rw [hcast3] at hnp3
    have hcomb := hsum1.trans (mul_le_mul_of_nonneg_left (hsum2.trans hnp3) (by positivity))
    exact (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (wPair_nonneg h i j lam _)) hc0_div_le).trans hcomb
  -- (2d) Non-squarefree term
  have hB_nsq : c0 * (∑ n ∈ N0.filter (fun n => ∃ p : ℕ, p.Prime ∧ (X : ℝ) ^ ((1 : ℝ) / 25) < (p : ℝ) ∧ p ^ 2 ∣ n + h j),
        wPair R W h i j lam n) ≤ ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 * (10 * (X : ℝ) ^ ((24 : ℝ) / 25)) := by
    have hsub : N0.filter (fun n => ∃ p : ℕ, p.Prime ∧ (X : ℝ) ^ ((1 : ℝ) / 25) < (p : ℝ) ∧ p ^ 2 ∣ n + h j) ⊆
        ((Finset.Icc X (2 * X)).filter (fun n => n % W = v0 % W ∨ True)).filter
          (fun n => ∃ p : ℕ, p.Prime ∧ (X : ℝ) ^ ((1 : ℝ) / 25) < (p : ℝ) ∧ p ^ 2 ∣ n + h j) :=
      fun n hn => by
        obtain ⟨hn0, hp⟩ := Finset.mem_filter.mp hn
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn0).1, Or.inr trivial⟩, hp⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun n => wPair R W h i j lam n) fun _ _ _ => wPair_nonneg h i j lam _
    have h2 := T_loss_nonsqf_upper (R := R) (W := W) (v0 := v0) (i := i) (j := j) hX6 hhjn (by linarith) lam hB_nn hB
    exact (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => wPair_nonneg h i j lam _) hc0_le1).trans
      ((h1.trans h2).trans_eq (by ring))
  -- (2e) Common helpers for `T_loss_rect_upper` (`k = 3` and `k = 4`)
  have hlog_small_last : (Real.log (3 * (X : ℝ))) ^ 2 ≤ (X : ℝ) ^ ((15 : ℝ) / 200) / 4000 := by
    have h1 := hTlog (X : ℝ) ((Nat.le_ceil T_log).trans (by exact_mod_cast hX_log))
    have hlog3 : Real.log (3 * (X : ℝ)) ≤ 2 * Real.log (X : ℝ) := by
      rw [Real.log_mul (by norm_num) hXpos.ne']
      have : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
      linarith
    have hsq : (Real.log (3 * (X : ℝ))) ^ 2 ≤ 4 * (Real.log (X : ℝ)) ^ 2 := by nlinarith
    linarith
  have hrec1 : (∑ p ∈ (Finset.Ioc (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 25))) (Nat.floor ((X : ℝ) ^ ((9 : ℝ) / 200)))).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ)) ≤ 1192 / 10000 := by
    have h1 := hm1 X hX_m1
    have h2 : Real.log ((9 / 200 : ℝ) / (1 / 25 : ℝ)) < 119 / 1000 :=
      log_lt_of_lt_pow16 (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hrec2 : (∑ p ∈ (Finset.Ioc (Nat.floor ((X : ℝ) ^ ((11 : ℝ) / 50))) R0).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ)) ≤ 1292 / 10000 := by
    have hsub : (Finset.Ioc (Nat.floor ((X : ℝ) ^ ((11 : ℝ) / 50))) R0).filter Nat.Prime ⊆
        (Finset.Ioc (Nat.floor ((X : ℝ) ^ ((11 : ℝ) / 50))) (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)))).filter Nat.Prime :=
      Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right (Nat.le_floor hR0_hi))
    have h0 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun p : ℕ => (1 : ℝ) / (p : ℝ)) fun _ _ _ => by positivity
    have h1 := hm2 X hX_m2
    have h2 : Real.log ((1 / 4 : ℝ) / (11 / 50 : ℝ)) < 129 / 1000 :=
      log_lt_of_lt_pow16 (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hrec3 : (∑ p ∈ (Finset.Ioc (Nat.floor ((X : ℝ) ^ ((11 : ℝ) / 50))) (Nat.floor ((X : ℝ) ^ ((53 : ℝ) / 200)))).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ)) ≤ 1882 / 10000 := by
    have h1 := hm3 X hX_m3
    have h2 : Real.log ((53 / 200 : ℝ) / (11 / 50 : ℝ)) < 188 / 1000 :=
      log_lt_of_lt_pow16 (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hX1150_le_R0 : Nat.floor ((X : ℝ) ^ ((11 : ℝ) / 50)) ≤ R0 := by
    have h1 : (X : ℝ) ^ ((11 : ℝ) / 50) + 1 ≤ (X : ℝ) ^ ((1 : ℝ) / 4 - 1 / (10 ^ 7 : ℝ)) := by
      have h2 : (2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4 - 1 / (10 ^ 7 : ℝ) - 11 / 50) :=
        (by linarith : (2 : ℝ) ≤ 3).trans (hX_3.trans (Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num)))
      have hm := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hXpos.le ((11 : ℝ) / 50))
      rw [← Real.rpow_add hXpos, show ((1 : ℝ) / 4 - 1 / (10 ^ 7 : ℝ) - 11 / 50) + 11 / 50 = 1 / 4 - 1 / (10 ^ 7 : ℝ) by ring] at hm
      have hge1 : (1 : ℝ) ≤ (X : ℝ) ^ ((11 : ℝ) / 50) := Real.one_le_rpow hXgt1.le (by norm_num)
      linarith
    have h2 : (Nat.floor ((X : ℝ) ^ ((11 : ℝ) / 50)) : ℝ) ≤ (R0 : ℝ) := (Nat.floor_le (by positivity)).trans (by linarith)
    exact_mod_cast h2
  -- (2f) `T_loss_rect_upper` for `k = 3` (`FullBox4`)
  have hloss4 := hTrect (k := 3) hij (by decide) (by decide) hWb hR hW1 hW2 hW3 hW'_dvd hR0 (by omega) hWlo hlog_sm_R0
    hz hzR hPq_R0 hv0_copj hdiff y hy_supp hy_nn hy_dec hB_nn hB hX6 hhj hR0_lt_X (A_b4 X) (B_b4 X R0)
    (fun t => by
      fin_cases t
      · exact Nat.le_floor ((by norm_num : (1000 : ℝ) ≤ 20000).trans hX25_big)
      · exact Nat.le_floor ((by norm_num : (1000 : ℝ) ≤ 20000).trans (hX25_big.trans (Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num))))
      · exact Nat.le_floor ((by norm_num : (1000 : ℝ) ≤ 20000).trans (hX25_big.trans (Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num)))))
    (fun t => by
      fin_cases t
      · exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num))
      · exact hX1150_le_R0
      · exact hX1150_le_R0)
    (fun t => by
      fin_cases t
      · exact Nat.floor_le_of_le (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hXgt1.le (show (9 : ℝ) / 200 ≤ 1 by norm_num))
      · exact hR0_lt_X.le
      · exact hR0_lt_X.le)
    (by
      rw [Fin.prod_univ_three, Nat.cast_mul, Nat.cast_mul]
      dsimp only [B_b4]
      have h1 : (Nat.floor ((X : ℝ) ^ ((9 : ℝ) / 200)) : ℝ) ≤ (X : ℝ) ^ ((9 : ℝ) / 200) := Nat.floor_le (by positivity)
      calc (Nat.floor ((X : ℝ) ^ ((9 : ℝ) / 200)) : ℝ) * (R0 : ℝ) * (R0 : ℝ)
          ≤ (X : ℝ) ^ ((9 : ℝ) / 200) * (X : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 4) :=
            mul_le_mul (mul_le_mul h1 hR0_hi (Nat.cast_nonneg _) (by positivity)) hR0_hi (Nat.cast_nonneg _) (by positivity)
        _ = (X : ℝ) ^ ((109 : ℝ) / 200) := by rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; norm_num
        _ ≤ (X : ℝ) ^ ((85 : ℝ) / 100) := Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num))
    (A_last4 X)
    (by
      dsimp only [A_last4]
      have : 20000 ≤ Nat.floor ((X : ℝ) ^ ((91 : ℝ) / 200)) :=
        Nat.le_floor (hX25_big.trans (Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num)))
      omega)
    (fun t => by
      fin_cases t
      · exact (Nat.lt_floor_add_one _).le
      · exact (Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num)).trans (Nat.lt_floor_add_one _).le
      · exact (Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num)).trans (Nat.lt_floor_add_one _).le)
    (by
      dsimp only [A_last4]
      have hfl : (X : ℝ) ^ ((91 : ℝ) / 200) ≤ (Nat.floor ((X : ℝ) ^ ((91 : ℝ) / 200)) : ℝ) + 1 := (Nat.lt_floor_add_one _).le
      have hge2 : (2 : ℝ) ≤ (X : ℝ) ^ ((91 : ℝ) / 200) :=
        (by norm_num : (2 : ℝ) ≤ 20000).trans (hX25_big.trans (Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num)))
      have hfl1 : 1 ≤ Nat.floor ((X : ℝ) ^ ((91 : ℝ) / 200)) := Nat.le_floor (by linarith only [hge2])
      rw [Nat.cast_sub hfl1, Nat.cast_one]
      have hhalf : (X : ℝ) ^ ((1 : ℝ) / 25) ≤ (X : ℝ) ^ ((91 : ℝ) / 200) - 2 := by
        have h2 : (2 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 25) ≤ (X : ℝ) ^ ((91 : ℝ) / 200) := by
          have ha : (2 : ℝ) ≤ (X : ℝ) ^ ((91 : ℝ) / 200 - 1 / 25) :=
            (by norm_num : (2 : ℝ) ≤ 3).trans (hX_3.trans (Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num)))
          have hm := mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hXpos.le ((1 : ℝ) / 25))
          rwa [← Real.rpow_add hXpos, show ((91 : ℝ) / 200 - 1 / 25) + 1 / 25 = 91 / 200 by norm_num] at hm
        linarith only [h2, hX25_big]
      linarith only [hfl, hhalf])
    hlog_small_last hQpair_nn
  -- (2g) `T_loss_rect_upper` for `k = 4` (`FullBox5`)
  have hloss5 := hTrect (k := 4) hij (by decide) (by decide) hWb hR hW1 hW2 hW3 hW'_dvd hR0 (by omega) hWlo hlog_sm_R0
    hz hzR hPq_R0 hv0_copj hdiff y hy_supp hy_nn hy_dec hB_nn hB hX6 hhj hR0_lt_X (A_b5 X) (B_b5 X R0)
    (fun t => by
      fin_cases t
      · exact Nat.le_floor ((by norm_num : (1000 : ℝ) ≤ 20000).trans hX25_big)
      · exact Nat.le_floor ((by norm_num : (1000 : ℝ) ≤ 20000).trans (hX25_big.trans (Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num))))
      · exact Nat.le_floor ((by norm_num : (1000 : ℝ) ≤ 20000).trans (hX25_big.trans (Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num))))
      · exact Nat.le_floor ((by norm_num : (1000 : ℝ) ≤ 20000).trans (hX25_big.trans (Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num)))))
    (fun t => by
      fin_cases t
      · exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num))
      · exact hX1150_le_R0
      · exact hX1150_le_R0
      · exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num)))
    (fun t => by
      fin_cases t
      · exact Nat.floor_le_of_le (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hXgt1.le (show (9 : ℝ) / 200 ≤ 1 by norm_num))
      · exact hR0_lt_X.le
      · exact hR0_lt_X.le
      · exact Nat.floor_le_of_le (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hXgt1.le (show (53 : ℝ) / 200 ≤ 1 by norm_num)))
    (by
      rw [Fin.prod_univ_four, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
      dsimp only [B_b5]
      have h1 : (Nat.floor ((X : ℝ) ^ ((9 : ℝ) / 200)) : ℝ) ≤ (X : ℝ) ^ ((9 : ℝ) / 200) := Nat.floor_le (by positivity)
      have h4 : (Nat.floor ((X : ℝ) ^ ((53 : ℝ) / 200)) : ℝ) ≤ (X : ℝ) ^ ((53 : ℝ) / 200) := Nat.floor_le (by positivity)
      calc (Nat.floor ((X : ℝ) ^ ((9 : ℝ) / 200)) : ℝ) * (R0 : ℝ) * (R0 : ℝ) * (Nat.floor ((X : ℝ) ^ ((53 : ℝ) / 200)) : ℝ)
          ≤ (X : ℝ) ^ ((9 : ℝ) / 200) * (X : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((53 : ℝ) / 200) :=
            mul_le_mul (mul_le_mul (mul_le_mul h1 hR0_hi (Nat.cast_nonneg _) (by positivity)) hR0_hi (Nat.cast_nonneg _) (by positivity)) h4 (Nat.cast_nonneg _) (by positivity)
        _ = (X : ℝ) ^ ((162 : ℝ) / 200) := by rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; norm_num
        _ ≤ (X : ℝ) ^ ((85 : ℝ) / 100) := Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num))
    (A_last5 X)
    (by
      dsimp only [A_last5]
      exact Nat.le_floor ((by norm_num : (1000 : ℝ) ≤ 20000).trans (hX25_big.trans (Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num)))))
    (fun t => by
      fin_cases t
      · exact (Nat.lt_floor_add_one _).le
      · exact (Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num)).trans (Nat.lt_floor_add_one _).le
      · exact (Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num)).trans (Nat.lt_floor_add_one _).le
      · exact (Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num)).trans (Nat.lt_floor_add_one _).le)
    (by
      dsimp only [A_last5]
      exact (Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num)).trans (Nat.lt_floor_add_one _).le)
    hlog_small_last hQpair_nn
  have hloss45 := S3_loss_combine_step (h := h) (i := i) (j := j) hC_p hB_nn hR hX6 hW1 hR0 hX_3 hX25_big
    hlogX_big hH2_tight hlogR0_le_X hlogR0_nn hNatLog2R0_le hz_big y hD2_nn hQpair_nn hQ_tb.2 hrec1 hrec2 hrec3
    (∑ n ∈ N0.filter (fun n => (n + h i).Prime), wPair R W h i j lam n * (((FullBox4 X R0).filter (fun q => ∏ t : Fin 4, q t = n + h j)).card : ℝ))
    (∑ n ∈ N0.filter (fun n => (n + h i).Prime), wPair R W h i j lam n * (((FullBox5 X R0).filter (fun q => ∏ t : Fin 5, q t = n + h j)).card : ℝ))
    hloss4 hloss5
  dsimp only at hloss45
  -- Fast atomic final assembly using short `set` names
  set T_lhs := ∑ n ∈ N0.filter (fun n => (n + h i).Prime ∧ (n + h j).Prime),
    (∑ d ∈ TZPS.SqfTupleBox K R W, if ∀ ℓ : Fin K, d ℓ ∣ n + h ℓ then lam d else 0) ^ 2
  set T_main := (1 / Real.log (X : ℝ)) * (∑ n ∈ N0, ArithmeticFunction.vonMangoldt (n + h i) * wPair R W h i j lam n * selbergSq W' R0 (n + h j))
  set T_pos := (c0 / Real.log (3 * (X : ℝ))) * (∑ q1 ∈ Q1Set X W',
    ∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧ q1 ∣ n + h j ∧ ∀ p ∈ P_sift X W' q1, ¬ p ∣ (n + h j) / q1),
      ArithmeticFunction.vonMangoldt (n + h i) * wPair R W h i j lam n)
  set T_np := (c0 / Real.log (3 * (X : ℝ))) * (∑ n ∈ N0.filter (fun n => ¬ (n + h i).Prime),
      ArithmeticFunction.vonMangoldt (n + h i) * wPair R W h i j lam n)
  set T_nsq := c0 * (∑ n ∈ N0.filter (fun n => ∃ p : ℕ, p.Prime ∧ (X : ℝ) ^ ((1 : ℝ) / 25) < (p : ℝ) ∧ p ^ 2 ∣ n + h j), wPair R W h i j lam n)
  set T_4 := ∑ n ∈ N0.filter (fun n => (n + h i).Prime),
      wPair R W h i j lam n * (((FullBox4 X R0).filter (fun q => ∏ t : Fin 4, q t = n + h j)).card : ℝ)
  set T_5 := ∑ n ∈ N0.filter (fun n => (n + h i).Prime),
      wPair R W h i j lam n * (((FullBox5 X R0).filter (fun q => ∏ t : Fin 5, q t = n + h j)).card : ℝ)
  set P_box := ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2
  set E1 := 81 * (R0 : ℝ) ^ 2 * (Real.log (R0 : ℝ) + 1) ^ 4 *
    (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (R0 : ℝ) ^ 2 * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2)
  set E2 := (Real.log (X : ℝ) + 1) * (X : ℝ) ^ ((1 : ℝ) / 2 - 2 / (10 ^ 7 : ℝ)) *
    (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (X : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2)
  set E3 := 2 * Real.sqrt (3 * (X : ℝ)) * (Real.log (3 * (X : ℝ))) ^ 2
  set E4 := 10 * (X : ℝ) ^ ((24 : ℝ) / 25)
  set E5 := (102 * Real.log (X : ℝ) + 2) ^ 4 *
    ((648 * (Real.log (R0 : ℝ) + 1) ^ 7 / (W'.totient : ℝ)) *
      ((Nat.log 2 (W' * R0 ^ 2 * R ^ 2) + 1 : ℕ) : ℝ) * (15 * (X : ℝ) ^ ((24 : ℝ) / 25)) +
    81 * (R0 : ℝ) ^ 2 * (Real.log (R0 : ℝ) + 1) ^ 4 *
      (C_p ^ 5 * Real.sqrt (3 * (X : ℝ)) *
        (Real.log (2 * ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) * (3 * (X : ℝ)))) ^ 10))
  set M_sc := scale * D2_pair R W i j y
  have hM_nn : 0 ≤ M_sc := mul_nonneg hscale_nn hD2_nn
  have h1 : T_lhs ≤ T_main - T_pos + T_np + T_nsq + (c0 / 2) * T_4 + (c0 / 2) * T_5 := hS3_decomp
  have h2 : T_main ≤ (4000004 / 1000000 + 1 / (10 ^ 8 : ℝ)) * M_sc + P_box * E1 := by
    simpa [M_sc, mul_assoc] using hB_main
  have h3 : (c0 * (329 / 10000 : ℝ) - 1 / (10 ^ 8 : ℝ)) * M_sc - P_box * E2 ≤ T_pos := by
    simpa [M_sc, mul_assoc] using hB_pos
  have h4 : T_np ≤ P_box * E3 := hB_np
  have h5 : T_nsq ≤ P_box * E4 := hB_nsq
  have h6 : (c0 / 2) * T_4 + (c0 / 2) * T_5 ≤ (c0 * (98 / 10000 : ℝ) + c0 * (40 / 10000 : ℝ) + 1 / (10 ^ 8 : ℝ)) * M_sc + P_box * E5 := by
    simpa [c0, scale, M_sc, W, mul_assoc] using hloss45
  have hcoeff_fin : (4000004 / 1000000 + 1 / (10 ^ 8 : ℝ)) - (c0 * (329 / 10000 : ℝ) - 1 / (10 ^ 8 : ℝ)) +
      (c0 * (98 / 10000 : ℝ) + c0 * (40 / 10000 : ℝ) + 1 / (10 ^ 8 : ℝ)) ≤ 3999978 / 1000000 := by
    dsimp only [c0]; norm_num
  have hmain_fin := mul_le_mul_of_nonneg_right hcoeff_fin hM_nn
  have hgoal_eq : (3999978 / 1000000 : ℝ) * ((W' : ℝ) / (W'.totient : ℝ)) *
        ((X : ℝ) / ((W'.totient : ℝ) * (Real.log (X : ℝ)) ^ 2)) * D2_pair R W i j y +
      P_box * (E1 + E2 + E3 + E4 + E5) =
      (3999978 / 1000000 : ℝ) * M_sc + (P_box * E1 + P_box * E2 + P_box * E3 + P_box * E4 + P_box * E5) := by
    dsimp only [M_sc, scale]; ring
  change T_lhs ≤ (3999978 / 1000000 : ℝ) * ((W' : ℝ) / (W'.totient : ℝ)) *
      ((X : ℝ) / ((W'.totient : ℝ) * (Real.log (X : ℝ)) ^ 2)) * D2_pair R W i j y +
    P_box * (E1 + E2 + E3 + E4 + E5)
  rw [hgoal_eq]
  linarith only [h1, h2, h3, h4, h5, h6, hmain_fin,
    show ((4000004 / 1000000 + 1 / (10 ^ 8 : ℝ)) - (c0 * (329 / 10000 : ℝ) - 1 / (10 ^ 8 : ℝ)) +
        (c0 * (98 / 10000 : ℝ) + c0 * (40 / 10000 : ℝ) + 1 / (10 ^ 8 : ℝ))) * M_sc =
      (4000004 / 1000000 + 1 / (10 ^ 8 : ℝ)) * M_sc - (c0 * (329 / 10000 : ℝ) - 1 / (10 ^ 8 : ℝ)) * M_sc +
      (c0 * (98 / 10000 : ℝ) + c0 * (40 / 10000 : ℝ) + 1 / (10 ^ 8 : ℝ)) * M_sc by ring]

end Merikoski4
