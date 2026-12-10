import Conjectures.Goldbach.KcOmegaShift2SatheLimit.TailsRankinCore

namespace KcOmegaShift2SatheLimit

open Real Filter Finset ArithmeticFunction
open scoped BigOperators Classical

noncomputable section

/-! ### 3. Unified reductions to `Yl` and `atypical_primes_and_ints_dyadic_bound` -/

private lemma prime_filter_le_Yl
    {X0 Xlo X1 : ℝ} (hX0_le : X0 ≤ Xlo) (hXlo4 : 4 ≤ Xlo) (hXlo_le : Xlo ≤ X1)
    (hSieve : ∀ X : ℝ, X0 ≤ X → ∀ e : ℕ, 1 ≤ e → Odd e →
      (((Finset.range (Nat.floor X + 1)).filter
        (fun q : ℕ => Nat.Prime q ∧ Nat.Prime (Int.toNat ((-2 : ℤ) + (e : ℤ) * (q : ℤ))))).card : ℝ) ≤
        10 * C2 * rho e * X / (Real.log X) ^ 2)
    {j : ℕ} (hj : 2 ≤ j) (S : ℕ → Prop) (P_sub : Finset ℕ)
    (hP : ∀ p ∈ P_sub, Nat.Prime p ∧ 2 < p ∧ ((p + 2 : ℕ) : ℝ) ≤ X1 ∧
      ArithmeticFunction.cardFactors (p + 2) = j ∧
      S ((p + 2) / ((p + 2).primeFactors.sup id)) ∧
      Xlo ≤ (((p + 2).primeFactors.sup id : ℕ) : ℝ)) :
    (P_sub.card : ℝ) ≤ 10 * C2 * (X1 / (Real.log X1) ^ 2) *
      ∑ d ∈ Finset.range (Nat.floor X1 + 1),
        if 1 ≤ d ∧ S d ∧ ArithmeticFunction.cardFactors d = j - 1 ∧
            (d : ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) ≤ X1 ∧
            1 ≤ Real.log X1 / Real.log (X1 / (d : ℝ))
          then rfun2 d * (Real.log X1 / Real.log (X1 / (d : ℝ))) ^ 2 / (d : ℝ) else 0 := by
  let L1 : ℝ := Real.log X1
  let v : ℕ → ℝ := fun d => L1 / Real.log (X1 / (d : ℝ))
  change (P_sub.card : ℝ) ≤ 10 * C2 * (X1 / L1 ^ 2) *
    ∑ d ∈ Finset.range (Nat.floor X1 + 1),
      if 1 ≤ d ∧ S d ∧ ArithmeticFunction.cardFactors d = j - 1 ∧
          (d : ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) ≤ X1 ∧ 1 ≤ v d
        then rfun2 d * (v d) ^ 2 / (d : ℝ) else 0
  have hX1_pos : 0 < X1 := by linarith
  have hL1_pos : 0 < L1 := Real.log_pos (by linarith)
  let dfn : ℕ → ℕ := fun p => (p + 2) / ((p + 2).primeFactors.sup id)
  let qfn : ℕ → ℕ := fun p => (p + 2).primeFactors.sup id
  set D_valid : Finset ℕ := (Finset.range (Nat.floor X1 + 1)).filter
    (fun d : ℕ => 1 ≤ d ∧ Odd d ∧ S d ∧ ArithmeticFunction.cardFactors d = j - 1 ∧
      (d : ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) ≤ X1 ∧ Xlo ≤ X1 / (d : ℝ))
  have hmaps : ∀ p ∈ P_sub, dfn p ∈ D_valid := fun p hp => by
    rcases hP p hp with ⟨hpr, hp2, hpX1, hcf, hSd, hqlo⟩
    obtain ⟨_, _, hdq, hd1, hdcf, _, hdmul⟩ := maxPrime_factor_props hj hcf
    change dfn p * qfn p = p + 2 at hdq
    have hp2_odd : Odd (p + 2) := by
      rcases hpr.odd_of_ne_two (by omega) with ⟨m, rfl⟩; exact ⟨m + 1, by ring⟩
    have hd_odd : Odd (dfn p) := by
      by_contra hne; rw [Nat.not_odd_iff_even] at hne
      exact Nat.not_even_iff_odd.mpr hp2_odd (hne.trans_dvd ⟨qfn p, by rw [hdq]⟩)
    have hd_pos : (0 : ℝ) < (dfn p : ℝ) := by exact_mod_cast hd1
    have hX1_div : Xlo ≤ X1 / (dfn p : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      have hprod : (dfn p : ℝ) * (qfn p : ℝ) ≤ X1 := by
        have hcast : ((dfn p * qfn p : ℕ) : ℝ) = (dfn p : ℝ) * (qfn p : ℝ) := by push_cast; rfl
        rw [← hcast, hdq]; exact hpX1
      nlinarith
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor
        (le_trans (by exact_mod_cast Nat.div_le_self (p + 2) _) hpX1))),
       hd1, hd_odd, hSd, hdcf, le_trans (by exact_mod_cast hdmul) hpX1, hX1_div⟩
  have hfib : P_sub.card = ∑ d ∈ D_valid, (P_sub.filter (fun p => dfn p = d)).card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter P_sub D_valid dfn,
      Finset.filter_true_of_mem hmaps]
  have hper_d : ∀ d ∈ D_valid,
      ((P_sub.filter (fun p => dfn p = d)).card : ℝ) ≤
        10 * C2 * (X1 / L1 ^ 2) * (rfun2 d * (v d) ^ 2 / (d : ℝ)) := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨_, hd1, hd_odd, _, _, _, hd_Xlo⟩
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hlog_pos : 0 < Real.log (X1 / (d : ℝ)) := Real.log_pos (by linarith)
    have hcard_inj :
        (P_sub.filter (fun p => dfn p = d)).card ≤
          ((Finset.range (Nat.floor (X1 / (d : ℝ)) + 1)).filter
            (fun q : ℕ => Nat.Prime q ∧ Nat.Prime (Int.toNat ((-2 : ℤ) + (d : ℤ) * (q : ℤ))))).card := by
      refine Finset.card_le_card_of_injOn qfn (fun p hp => ?_) (fun p1 hp1 p2 hp2 heq => ?_)
      · have hpP := (Finset.mem_filter.mp hp).1
        have hp_d : dfn p = d := (Finset.mem_filter.mp hp).2
        rcases hP p hpP with ⟨hpr, _, hpX1, hcf, _, _⟩
        obtain ⟨hq_pr, _, hdq, _, _, _, _⟩ := maxPrime_factor_props hj hcf
        change dfn p * qfn p = p + 2 at hdq; rw [hp_d] at hdq
        have hq_le : (qfn p : ℝ) ≤ X1 / (d : ℝ) := by
          rw [le_div_iff₀ hd_pos]
          have : (qfn p : ℝ) * (d : ℝ) = ((p + 2 : ℕ) : ℝ) := by
            have h1 : qfn p * d = p + 2 := by rw [mul_comm, hdq]
            exact_mod_cast h1
          linarith only [hpX1, this]
        have htonat : Int.toNat ((-2 : ℤ) + (d : ℤ) * (qfn p : ℤ)) = p := by
          have h1 : (-2 : ℤ) + (d : ℤ) * (qfn p : ℤ) = (p : ℤ) := by
            have h2 : (d : ℤ) * (qfn p : ℤ) = (p : ℤ) + 2 := by exact_mod_cast hdq
            linarith only [h2]
          rw [h1, Int.toNat_natCast]
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hq_le)), hq_pr, by rw [htonat]; exact hpr⟩)
      · have h1 := (maxPrime_factor_props hj (hP p1 (Finset.mem_filter.mp hp1).1).2.2.2.1).2.2.1
        have h2 := (maxPrime_factor_props hj (hP p2 (Finset.mem_filter.mp hp2).1).2.2.2.1).2.2.1
        change dfn p1 * qfn p1 = p1 + 2 at h1; change dfn p2 * qfn p2 = p2 + 2 at h2
        rw [(Finset.mem_filter.mp hp1).2, heq] at h1
        rw [(Finset.mem_filter.mp hp2).2] at h2
        omega
    have hs := hSieve (X1 / (d : ℝ)) (le_trans hX0_le hd_Xlo) d hd1 hd_odd
    have hrfun_d : rfun2 d = rho d := by unfold rfun2; exact ite_t hd_odd
    have halg : 10 * C2 * rho d * (X1 / (d : ℝ)) / (Real.log (X1 / (d : ℝ))) ^ 2 =
        10 * C2 * (X1 / L1 ^ 2) * (rfun2 d * (v d) ^ 2 / (d : ℝ)) := by
      rw [hrfun_d]; dsimp only [v]; field_simp [hL1_pos.ne', hlog_pos.ne', hd_pos.ne']
    exact le_trans (by exact_mod_cast hcard_inj) (hs.trans_eq halg)
  have hsub_Yl :
      (∑ d ∈ D_valid, rfun2 d * (v d) ^ 2 / (d : ℝ)) ≤
        ∑ d ∈ Finset.range (Nat.floor X1 + 1),
          if 1 ≤ d ∧ S d ∧ ArithmeticFunction.cardFactors d = j - 1 ∧
              (d : ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) ≤ X1 ∧ 1 ≤ v d
            then rfun2 d * (v d) ^ 2 / (d : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => ?_)
      (fun d _ _ => div_nonneg (mul_nonneg (rfun2_nonneg d) (sq_nonneg _)) (Nat.cast_nonneg d))
    rcases Finset.mem_filter.mp hd with ⟨hR, hd1, _, hSd, hcf, hdmul, hd_Xlo⟩
    have hlog_pos : 0 < Real.log (X1 / (d : ℝ)) := Real.log_pos (by linarith)
    have hv1 : 1 ≤ v d := (one_le_div hlog_pos).mpr
      (Real.log_le_log (by linarith) (div_le_self hX1_pos.le (by exact_mod_cast hd1)))
    exact Finset.mem_filter.mpr ⟨hR, hd1, hSd, hcf, hdmul, hv1⟩
  calc
    (P_sub.card : ℝ) = ∑ d ∈ D_valid, ((P_sub.filter (fun p => dfn p = d)).card : ℝ) := by
        rw [hfib, Nat.cast_sum]
    _ ≤ 10 * C2 * (X1 / L1 ^ 2) * ∑ d ∈ D_valid, rfun2 d * (v d) ^ 2 / (d : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hper_d
    _ ≤ _ := mul_le_mul_of_nonneg_left hsub_Yl (by have := C2_pos; positivity)

private lemma int_filter_le_Yl
    {X1 : ℝ} (hX1_ge4 : 4 ≤ X1) {j : ℕ} (hj : 2 ≤ j) (S : ℕ → Prop) (M_sub : Finset ℕ)
    (hM : ∀ m ∈ M_sub, Odd m ∧ (m : ℝ) ≤ X1 ∧ ArithmeticFunction.cardFactors m = j ∧
      S (m / (m.primeFactors.sup id)) ∧ (4 : ℝ) ≤ ((m.primeFactors.sup id : ℕ) : ℝ)) :
    (∑ m ∈ M_sub, rfun2 m) ≤ 10 * (X1 / Real.log X1) *
      ∑ d ∈ Finset.range (Nat.floor X1 + 1),
        if 1 ≤ d ∧ S d ∧ ArithmeticFunction.cardFactors d = j - 1 ∧
            (d : ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) ≤ X1 ∧
            1 ≤ Real.log X1 / Real.log (X1 / (d : ℝ))
          then rfun2 d * (Real.log X1 / Real.log (X1 / (d : ℝ))) ^ 1 / (d : ℝ) else 0 := by
  let L1 : ℝ := Real.log X1
  let v : ℕ → ℝ := fun d => L1 / Real.log (X1 / (d : ℝ))
  change (∑ m ∈ M_sub, rfun2 m) ≤ 10 * (X1 / L1) *
    ∑ d ∈ Finset.range (Nat.floor X1 + 1),
      if 1 ≤ d ∧ S d ∧ ArithmeticFunction.cardFactors d = j - 1 ∧
          (d : ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) ≤ X1 ∧ 1 ≤ v d
        then rfun2 d * (v d) ^ 1 / (d : ℝ) else 0
  have hX1_pos : 0 < X1 := by linarith
  have hL1_pos : 0 < L1 := Real.log_pos (by linarith)
  let dfn : ℕ → ℕ := fun m => m / (m.primeFactors.sup id)
  let qfn : ℕ → ℕ := fun m => m.primeFactors.sup id
  set D_valid : Finset ℕ := (Finset.range (Nat.floor X1 + 1)).filter
    (fun d : ℕ => 1 ≤ d ∧ Odd d ∧ S d ∧ ArithmeticFunction.cardFactors d = j - 1 ∧
      (d : ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) ≤ X1 ∧ (4 : ℝ) ≤ X1 / (d : ℝ))
  have hmaps : ∀ m ∈ M_sub, dfn m ∈ D_valid := fun m hm => by
    rcases hM m hm with ⟨hm_odd, hmX1, hcf, hSd, hq4⟩
    obtain ⟨_, _, hdq, hd1, hdcf, _, hdmul⟩ := maxPrime_factor_props hj hcf
    change dfn m * qfn m = m at hdq
    have hd_odd : Odd (dfn m) := by
      by_contra hne; rw [Nat.not_odd_iff_even] at hne
      exact Nat.not_even_iff_odd.mpr hm_odd (hne.trans_dvd ⟨qfn m, by rw [hdq]⟩)
    have hd_pos : (0 : ℝ) < (dfn m : ℝ) := by exact_mod_cast hd1
    have hX1_div : (4 : ℝ) ≤ X1 / (dfn m : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      have hprod : (dfn m : ℝ) * (qfn m : ℝ) ≤ X1 := by
        have hcast : ((dfn m * qfn m : ℕ) : ℝ) = (dfn m : ℝ) * (qfn m : ℝ) := by push_cast; rfl
        rw [← hcast, hdq]; exact hmX1
      nlinarith
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor
        (le_trans (by exact_mod_cast Nat.div_le_self m _) hmX1))),
       hd1, hd_odd, hSd, hdcf, le_trans (by exact_mod_cast hdmul) hmX1, hX1_div⟩
  have hper_d : ∀ d ∈ D_valid,
      (∑ m ∈ M_sub.filter (fun m => dfn m = d), rfun2 m) ≤
        10 * (X1 / L1) * (rfun2 d * (v d) ^ 1 / (d : ℝ)) := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨_, hd1, hd_odd, _, _, _, hd4⟩
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hlog_pos : 0 < Real.log (X1 / (d : ℝ)) := Real.log_pos (by linarith)
    have hrfun_d : rfun2 d = rho d := by unfold rfun2; exact ite_t hd_odd
    have hterm_le : ∀ m ∈ M_sub.filter (fun m => dfn m = d), rfun2 m ≤ 2 * rho d := fun m hm => by
      rcases hM m (Finset.mem_filter.mp hm).1 with ⟨hm_odd, _, hcf, _, hq4⟩
      obtain ⟨hq_pr, _, hdq, _, _, _, _⟩ := maxPrime_factor_props hj hcf
      change dfn m * qfn m = m at hdq; rw [(Finset.mem_filter.mp hm).2] at hdq
      have hq2 : 2 < qfn m := by exact_mod_cast (show (2 : ℝ) < (qfn m : ℝ) by linarith)
      unfold rfun2; rw [ite_t hm_odd, ← hdq, mul_comm]
      simpa only [pow_one] using rho_mul_prime_pow_le hd1 hq_pr hq2 le_rfl
    have hcard_le : (M_sub.filter (fun m => dfn m = d)).card ≤
        (Nat.primesLE (Nat.floor (X1 / (d : ℝ)))).card := by
      refine Finset.card_le_card_of_injOn qfn (fun m hm => ?_) (fun m1 hm1 m2 hm2 heq => ?_)
      · rcases hM m (Finset.mem_filter.mp hm).1 with ⟨_, hmX1, hcf, _, _⟩
        obtain ⟨hq_pr, _, hdq, _, _, _, _⟩ := maxPrime_factor_props hj hcf
        change dfn m * qfn m = m at hdq; rw [(Finset.mem_filter.mp hm).2] at hdq
        have hq_le : (qfn m : ℝ) ≤ X1 / (d : ℝ) := by
          rw [le_div_iff₀ hd_pos]
          have : (qfn m : ℝ) * (d : ℝ) = (m : ℝ) := by
            have h1 : qfn m * d = m := by rw [mul_comm, hdq]
            exact_mod_cast h1
          linarith only [hmX1, this]
        exact Finset.mem_coe.mpr (Nat.mem_primesLE.mpr ⟨Nat.le_floor hq_le, hq_pr⟩)
      · have h1 := (maxPrime_factor_props hj (hM m1 (Finset.mem_filter.mp hm1).1).2.2.1).2.2.1
        have h2 := (maxPrime_factor_props hj (hM m2 (Finset.mem_filter.mp hm2).1).2.2.1).2.2.1
        change dfn m1 * qfn m1 = m1 at h1; change dfn m2 * qfn m2 = m2 at h2
        rw [(Finset.mem_filter.mp hm1).2] at h1; rw [(Finset.mem_filter.mp hm2).2] at h2
        rw [← h1, ← h2, heq]
    have halg : (5 * (X1 / (d : ℝ)) / Real.log (X1 / (d : ℝ))) * (2 * rho d) =
        10 * (X1 / L1) * (rfun2 d * (v d) ^ 1 / (d : ℝ)) := by
      rw [hrfun_d, pow_one]; dsimp only [v]; field_simp [hL1_pos.ne', hlog_pos.ne', hd_pos.ne']; ring
    calc
      ∑ m ∈ M_sub.filter (fun m => dfn m = d), rfun2 m
        ≤ ((M_sub.filter (fun m => dfn m = d)).card : ℝ) * (2 * rho d) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hterm_le
      _ ≤ (5 * (X1 / (d : ℝ)) / Real.log (X1 / (d : ℝ))) * (2 * rho d) :=
          mul_le_mul_of_nonneg_right
            (le_trans (by exact_mod_cast hcard_le) (chebyshev_primesLE_card_le (by linarith)))
            (by linarith [rho_nonneg d])
      _ = _ := halg
  have hsub_Yl :
      (∑ d ∈ D_valid, rfun2 d * (v d) ^ 1 / (d : ℝ)) ≤
        ∑ d ∈ Finset.range (Nat.floor X1 + 1),
          if 1 ≤ d ∧ S d ∧ ArithmeticFunction.cardFactors d = j - 1 ∧
              (d : ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) ≤ X1 ∧ 1 ≤ v d
            then rfun2 d * (v d) ^ 1 / (d : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) (fun d hd _ => ?_)
    · rcases Finset.mem_filter.mp hd with ⟨hR, hd1, _, hSd, hcf, hdmul, hd4⟩
      have hlog_pos : 0 < Real.log (X1 / (d : ℝ)) := Real.log_pos (by linarith)
      exact Finset.mem_filter.mpr ⟨hR, hd1, hSd, hcf, hdmul,
        (one_le_div hlog_pos).mpr (Real.log_le_log (by linarith) (div_le_self hX1_pos.le (by exact_mod_cast hd1)))⟩
    · have hv1 : 1 ≤ v d := (Finset.mem_filter.mp hd).2.2.2.2.2
      exact div_nonneg (mul_nonneg (rfun2_nonneg d) (pow_nonneg (by linarith) 1)) (Nat.cast_nonneg d)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps _]
  calc
    ∑ d ∈ D_valid, ∑ m ∈ M_sub.filter (fun m => dfn m = d), rfun2 m
      ≤ 10 * (X1 / L1) * ∑ d ∈ D_valid, rfun2 d * (v d) ^ 1 / (d : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hper_d
    _ ≤ _ := mul_le_mul_of_nonneg_left hsub_Yl (by positivity)

private lemma exists_u0_exp_decay (C : ℝ) :
    ∃ u0 : ℝ, 2 ≤ u0 ∧ C * u0 ^ 2 * Real.exp (-u0) ≤ 1 := by
  have hlim : Filter.Tendsto (fun t : ℝ => C * (t ^ 2 * Real.exp (-t))) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul C
  obtain ⟨t0, ht0⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨max 2 t0, le_max_left 2 t0, ?_⟩
  linarith [(ht0 (max 2 t0) (le_max_right 2 t0)).le]

private lemma exists_r0_exp_decay (C c : ℝ) (hc : 0 < c) :
    ∃ r0 : ℕ, 1 ≤ r0 ∧ ∀ r : ℕ, r0 ≤ r → C * (r : ℝ) * Real.exp (-(c * (r : ℝ))) ≤ 1 := by
  have hlim : Filter.Tendsto (fun r : ℕ => (C / c) * ((c * (r : ℝ)) ^ 1 * Real.exp (-(c * (r : ℝ)))))
      Filter.atTop (nhds 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (Filter.Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop)
    simpa [mul_zero] using h1.const_mul (C / c)
  obtain ⟨r1, hr1⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨max 1 r1, le_max_left 1 r1, fun r hr => ?_⟩
  have h1 := (hr1 r (le_trans (le_max_right 1 r1) hr)).le
  have heq : (C / c) * ((c * (r : ℝ)) ^ 1 * Real.exp (-(c * (r : ℝ)))) =
      C * (r : ℝ) * Real.exp (-(c * (r : ℝ))) := by rw [pow_one]; field_simp [hc.ne']
  linarith only [h1, heq]

private lemma poly_log_le_self_of_large {A : ℝ} (hA : 0 ≤ A) {x : ℝ}
    (hx_pos : 0 < x) (hL_ge : (4 * A + 1) ^ 2 ≤ Real.log x) :
    Real.exp (A * Real.log (Real.log x)) ≤ x := by
  set L : ℝ := Real.log x
  have hL1 : 1 ≤ L := by nlinarith
  have hL_pos : 0 < L := by linarith
  have hL2_le : Real.log L ≤ 4 * L ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos (1 / 4 : ℝ))
    rw [Real.log_rpow hL_pos] at h1; linarith
  have h14_le_12 : L ^ (1 / 4 : ℝ) ≤ L ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hL12_ge : 4 * A + 1 ≤ L ^ (1 / 2 : ℝ) := by
    have hsq : (L ^ (1 / 2 : ℝ)) ^ 2 = L := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
    exact le_of_sq_le_sq (by rw [hsq]; exact hL_ge) (Real.rpow_nonneg hL_pos.le _)
  have hAL2 : A * Real.log L ≤ L := by
    calc
      A * Real.log L ≤ (4 * A) * L ^ (1 / 4 : ℝ) := by
        have := mul_le_mul_of_nonneg_left hL2_le hA; linarith only [this]
      _ ≤ (4 * A + 1) * L ^ (1 / 2 : ℝ) :=
          mul_le_mul (by linarith) h14_le_12 (Real.rpow_nonneg hL_pos.le _) (by linarith)
      _ ≤ L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hL12_ge (Real.rpow_nonneg hL_pos.le _)
      _ = L := by rw [← Real.rpow_add hL_pos]; norm_num
  exact le_trans (Real.exp_le_exp.mpr hAL2) (Real.exp_log hx_pos).le

theorem atypical_primes_and_ints_dyadic_bound (k : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ J0 U0 : ℕ, 2 ≤ J0 ∧ 16 ≤ U0 ∧
      ∀ u j : ℕ, U0 ≤ u → J0 ≤ j →
        ((j - 1 : ℕ) : ℝ) ≤ (1 / 24 : ℝ) * Real.log (Real.log (u : ℝ)) →
        let T : ℝ := (Real.log (Real.log (u : ℝ))) ^ (j - 1) / (Nat.factorial (j - 1) : ℝ)
        ((((Finset.Ioc u (2 * u)).filter
            (fun p : ℕ => Nat.Prime p ∧ ArithmeticFunction.cardFactors (p + 2) = j ∧
              ¬ GoldbachTypeI.qhl u 2 k (p + 2))).card : ℝ) ≤
          η * (u : ℝ) / (Real.log (u : ℝ)) ^ 2 * T) ∧
        ((∑ n ∈ Finset.Ioc u (2 * u),
            if ArithmeticFunction.cardFactors (n + 2) = j ∧
                ¬ GoldbachTypeI.qhl u 2 k (n + 2)
              then ArithmeticFunction.vonMangoldt n else 0) ≤
          η * (u : ℝ) / Real.log (u : ℝ) * T) ∧
        ((∑ m ∈ Finset.Ioc (u + 2) (2 * u + 2),
            if ArithmeticFunction.cardFactors m = j ∧ ¬ GoldbachTypeI.qhl u 2 k m
              then rfun2 m else 0) ≤
          η * (u : ℝ) / Real.log (u : ℝ) * T) := by
  obtain ⟨X0_sieve, hSieve⟩ := twoLinearSieve_shift2
  obtain ⟨K4, hK4_ge1, x0_wt, hWT⟩ := weightTail_rfun2
  obtain ⟨u0_mx, _, hMx⟩ := mx_atypical_bound k
  have hC2_pos : 0 < C2 := C2_pos
  let C_fac : ℝ := max (30 * C2) 30
  have hCfac_pos : 0 < C_fac := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  obtain ⟨u0_p, hu0_p2, hu0_p_bd⟩ := exists_u0_exp_decay (8 * C_fac * K4 / η)
  obtain ⟨r0_p, _, hr0_p_bd⟩ := exists_r0_exp_decay
    (8 * C_fac * u0_p ^ 2 * (2 : ℝ) ^ (3 * k) * Real.exp 2 / η) (1 / 256) (by norm_num)
  let Xlo : ℝ := max X0_sieve 4
  have hXlo4 : 4 ≤ Xlo := le_max_right _ _
  have hlogXlo_nn : 0 ≤ Real.log Xlo := Real.log_nonneg (by linarith)
  let L_req : ℝ := max (max (u0_p ^ 2) (Real.exp 2)) ((4 * Real.log Xlo + 1) ^ 2)
  let U_pp : ℝ := (221184 / η) ^ 4
  let U0 : ℕ := max (max (max 16 u0_mx) (Nat.ceil (max x0_wt U_pp) + 1))
    (Nat.ceil (Real.exp L_req) + 1)
  let J0 : ℕ := max 2 (r0_p + 1)
  refine ⟨J0, U0, le_max_left 2 _,
    le_trans (le_max_left 16 _) (le_trans (le_max_left _ _) (le_max_left _ _)), fun u j hu hj hr_le => ?_⟩
  dsimp only
  set r : ℕ := j - 1
  have hj2 : 2 ≤ j := le_trans (le_max_left 2 _) hj
  have hr1 : 1 ≤ r := by omega
  have hr_ge_r0 : r0_p ≤ r := by have := le_trans (le_max_right 2 _) hj; omega
  have hu16 : 16 ≤ u := le_trans (le_trans (le_max_left 16 _) (le_trans (le_max_left _ _) (le_max_left _ _))) hu
  have hu_mx : u0_mx ≤ u := le_trans (le_trans (le_max_right 16 _) (le_trans (le_max_left _ _) (le_max_left _ _))) hu
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  have hu_max : max x0_wt U_pp ≤ (u : ℝ) := le_trans (Nat.le_ceil _) (by
    have := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu
    exact_mod_cast (show Nat.ceil (max x0_wt U_pp) ≤ u by omega))
  set L : ℝ := Real.log (u : ℝ)
  set L2 : ℝ := Real.log L
  have hL_ge : L_req ≤ L := by
    have h1 : Real.exp L_req ≤ (u : ℝ) := le_trans (Nat.le_ceil _) (by
      have := le_trans (le_max_right _ _) hu
      exact_mod_cast (show Nat.ceil (Real.exp L_req) ≤ u by omega))
    calc L_req = Real.log (Real.exp L_req) := (Real.log_exp L_req).symm
      _ ≤ L := Real.log_le_log (Real.exp_pos L_req) h1
  have hL_ge_e2 : Real.exp 2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL_ge
  have hL_pos : 0 < L := lt_of_lt_of_le (Real.exp_pos 2) hL_ge_e2
  have hL2_ge2 : 2 ≤ L2 := by
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ L2 := Real.log_le_log (Real.exp_pos 2) hL_ge_e2
  have hu0_le_sqrtL : u0_p ≤ L ^ (1 / 2 : ℝ) := by
    have hsq : (L ^ (1 / 2 : ℝ)) ^ 2 = L := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
    have h1 : u0_p ^ 2 ≤ (L ^ (1 / 2 : ℝ)) ^ 2 := by
      rw [hsq]; exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL_ge
    exact le_of_sq_le_sq h1 (Real.rpow_nonneg hL_pos.le _)
  set T : ℝ := L2 ^ r / (Nat.factorial r : ℝ)
  have hT_ge1 : 1 ≤ T := T_ge_one_of_le (by linarith) (by linarith)
  have hT_nn : 0 ≤ T := by linarith
  set X1 : ℝ := ((2 * u + 2 : ℕ) : ℝ)
  have hX1_lo : (u : ℝ) ^ (1 / 2 : ℝ) ≤ X1 := by
    have h1 : (u : ℝ) ^ (1 / 2 : ℝ) ≤ (u : ℝ) := by
      calc (u : ℝ) ^ (1 / 2 : ℝ) ≤ (u : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ u by omega)) (by norm_num)
        _ = (u : ℝ) := Real.rpow_one _
    dsimp only [X1]; push_cast; linarith
  have hX1_hi : X1 ≤ 3 * (u : ℝ) := by
    have : (16 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu16
    dsimp only [X1]; push_cast; linarith
  have hMx_bd := hMx u r hu_mx hr1 hr_le
  have hdecay :
      u0_p ^ 2 * ((2 : ℝ) ^ (3 * k) * Real.exp 2 * (r : ℝ) * Real.exp (-((r : ℝ) / 256)) * T) +
        K4 * u0_p ^ 2 * Real.exp (-u0_p) * T ≤ (η / (4 * C_fac)) * T := by
    have hpart1 :
        u0_p ^ 2 * ((2 : ℝ) ^ (3 * k) * Real.exp 2 * (r : ℝ) * Real.exp (-((r : ℝ) / 256))) ≤
          η / (8 * C_fac) := by
      have h1 := hr0_p_bd r hr_ge_r0
      have h2 : (8 * C_fac * u0_p ^ 2 * (2 : ℝ) ^ (3 * k) * Real.exp 2 / η) * (r : ℝ) *
          Real.exp (-((1 / 256 : ℝ) * (r : ℝ))) =
          (8 * C_fac / η) *
            (u0_p ^ 2 * ((2 : ℝ) ^ (3 * k) * Real.exp 2 * (r : ℝ) * Real.exp (-((r : ℝ) / 256)))) := by
        have harg : -((1 / 256 : ℝ) * (r : ℝ)) = -((r : ℝ) / 256) := by ring
        rw [harg]; ring
      rw [h2] at h1
      have h3 := (le_div_iff₀' (by positivity : 0 < 8 * C_fac / η)).mpr h1
      have heq : 1 / (8 * C_fac / η) = η / (8 * C_fac) := by field_simp [hCfac_pos.ne', hη.ne']
      linarith only [h3, heq]
    have hpart2 : K4 * u0_p ^ 2 * Real.exp (-u0_p) ≤ η / (8 * C_fac) := by
      have h1 := hu0_p_bd
      rw [show (8 * C_fac * K4 / η) * u0_p ^ 2 * Real.exp (-u0_p) =
        (8 * C_fac / η) * (K4 * u0_p ^ 2 * Real.exp (-u0_p)) by ring] at h1
      have h3 := (le_div_iff₀' (by positivity : 0 < 8 * C_fac / η)).mpr h1
      have heq : 1 / (8 * C_fac / η) = η / (8 * C_fac) := by field_simp [hCfac_pos.ne', hη.ne']
      linarith only [h3, heq]
    calc
      _ = (u0_p ^ 2 * ((2 : ℝ) ^ (3 * k) * Real.exp 2 * (r : ℝ) * Real.exp (-((r : ℝ) / 256))) +
            K4 * u0_p ^ 2 * Real.exp (-u0_p)) * T := by ring
      _ ≤ (η / (8 * C_fac) + η / (8 * C_fac)) * T := mul_le_mul_of_nonneg_right (by linarith only [hpart1, hpart2]) hT_nn
      _ = (η / (4 * C_fac)) * T := by ring
  have hYl2_bd :
      (∑ d ∈ Finset.range (Nat.floor X1 + 1),
        if 1 ≤ d ∧ ¬ GoldbachTypeI.qhl u 2 k d ∧ ArithmeticFunction.cardFactors d = r ∧
            (d : ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) ≤ X1 ∧
            1 ≤ Real.log X1 / Real.log (X1 / (d : ℝ))
          then rfun2 d * (Real.log X1 / Real.log (X1 / (d : ℝ))) ^ 2 / (d : ℝ) else 0) ≤
        (η / (4 * C_fac)) * T := by
    have hraw := hWT (u : ℝ) (le_trans (le_max_left _ _) hu_max) r (by linarith)
      X1 u0_p hX1_lo hX1_hi hu0_p2 hu0_le_sqrtL (fun d => ¬ GoldbachTypeI.qhl u 2 k d) 2 (Or.inr rfl)
    have hraw' :
        (∑ d ∈ Finset.range (Nat.floor X1 + 1),
          if 1 ≤ d ∧ ¬ GoldbachTypeI.qhl u 2 k d ∧ ArithmeticFunction.cardFactors d = r ∧
              (d : ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) ≤ X1 ∧
              1 ≤ Real.log X1 / Real.log (X1 / (d : ℝ))
            then rfun2 d * (Real.log X1 / Real.log (X1 / (d : ℝ))) ^ 2 / (d : ℝ) else 0) ≤
          u0_p ^ 2 *
            (∑ d ∈ Finset.range (Nat.floor ((u : ℝ) ^ (r : ℝ)) + 1),
              if 1 ≤ d ∧ ¬ GoldbachTypeI.qhl u 2 k d ∧ ArithmeticFunction.cardFactors d = r ∧
                  (∀ p ∈ d.primeFactors, (p : ℝ) ≤ (u : ℝ))
                then rfun2 d / (d : ℝ) else 0) +
          K4 * u0_p ^ 2 * Real.exp (-u0_p) * T := by
      convert hraw using 1
      · exact Finset.sum_congr rfl fun _ _ => by congr 1
      · congr 2; exact Finset.sum_congr rfl fun _ _ => by congr 1
    have hmul := mul_le_mul_of_nonneg_left hMx_bd (sq_nonneg u0_p)
    have hT_eq : Real.log (Real.log (u : ℝ)) ^ r / (Nat.factorial r : ℝ) = T := rfl
    rw [hT_eq] at hmul
    linarith only [hraw', hmul, hdecay]
  have hYl1_bd :
      (∑ d ∈ Finset.range (Nat.floor X1 + 1),
        if 1 ≤ d ∧ ¬ GoldbachTypeI.qhl u 2 k d ∧ ArithmeticFunction.cardFactors d = r ∧
            (d : ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) ≤ X1 ∧
            1 ≤ Real.log X1 / Real.log (X1 / (d : ℝ))
          then rfun2 d * (Real.log X1 / Real.log (X1 / (d : ℝ))) ^ 1 / (d : ℝ) else 0) ≤
        (η / (4 * C_fac)) * T := by
    have hraw := hWT (u : ℝ) (le_trans (le_max_left _ _) hu_max) r (by linarith)
      X1 u0_p hX1_lo hX1_hi hu0_p2 hu0_le_sqrtL (fun d => ¬ GoldbachTypeI.qhl u 2 k d) 1 (Or.inl rfl)
    have hraw' :
        (∑ d ∈ Finset.range (Nat.floor X1 + 1),
          if 1 ≤ d ∧ ¬ GoldbachTypeI.qhl u 2 k d ∧ ArithmeticFunction.cardFactors d = r ∧
              (d : ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) ≤ X1 ∧
              1 ≤ Real.log X1 / Real.log (X1 / (d : ℝ))
            then rfun2 d * (Real.log X1 / Real.log (X1 / (d : ℝ))) ^ 1 / (d : ℝ) else 0) ≤
          u0_p ^ 1 *
            (∑ d ∈ Finset.range (Nat.floor ((u : ℝ) ^ (r : ℝ)) + 1),
              if 1 ≤ d ∧ ¬ GoldbachTypeI.qhl u 2 k d ∧ ArithmeticFunction.cardFactors d = r ∧
                  (∀ p ∈ d.primeFactors, (p : ℝ) ≤ (u : ℝ))
                then rfun2 d / (d : ℝ) else 0) +
          K4 * u0_p ^ 1 * Real.exp (-u0_p) * T := by
      convert hraw using 1
      · exact Finset.sum_congr rfl fun _ _ => by congr 1
      · congr 2; exact Finset.sum_congr rfl fun _ _ => by congr 1
    have hu0_sq : u0_p ^ 1 ≤ u0_p ^ 2 := by rw [pow_one]; nlinarith
    have hmul := mul_le_mul_of_nonneg_left hMx_bd (by positivity : 0 ≤ u0_p ^ 1)
    have hT_eq : Real.log (Real.log (u : ℝ)) ^ r / (Nat.factorial r : ℝ) = T := rfl
    rw [hT_eq] at hmul
    have h1 := mul_le_mul_of_nonneg_right hu0_sq (by positivity :
      0 ≤ (2 : ℝ) ^ (3 * k) * Real.exp 2 * (r : ℝ) * Real.exp (-((r : ℝ) / 256)) * T)
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu0_sq (by linarith : 0 ≤ K4)) (Real.exp_nonneg (-u0_p))) hT_nn
    linarith only [hraw', hmul, h1, h2, hdecay]
  have hq_ge_Xlo : ∀ n : ℕ, u < n → ArithmeticFunction.cardFactors n = j →
      Xlo ≤ ((n.primeFactors.sup id : ℕ) : ℝ) := by
    intro n hnu hcf; by_contra hlt; push Not at hlt
    have h1 : (n : ℝ) ≤ Xlo ^ j := le_trans (by rw [← hcf]; exact_mod_cast le_maxPrime_pow_cardFactors (by omega))
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hlt.le j)
    have hj_le_L2 : (j : ℝ) ≤ L2 := by
      have : (j : ℝ) = (r : ℝ) + 1 := by dsimp only [r]; rw [Nat.cast_sub (by omega : 1 ≤ j)]; ring
      linarith
    have h3 : Xlo ^ j ≤ Real.exp (Real.log Xlo * L2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith : 0 < Xlo)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hj_le_L2 hlogXlo_nn)
    have h4 := poly_log_le_self_of_large hlogXlo_nn hu_pos (le_trans (le_max_right _ _) hL_ge)
    have hnuR : (u : ℝ) < (n : ℝ) := by exact_mod_cast hnu
    linarith only [h1, h3, h4, hnuR]
  have hlogX1_ge : L ≤ Real.log X1 := Real.log_le_log hu_pos (by dsimp only [X1]; push_cast; linarith)
  have hXlo_le_X1 : Xlo ≤ X1 := by
    have h1 : Real.exp (Real.log Xlo * 1) ≤ Real.exp (Real.log Xlo * L2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hlogXlo_nn)
    rw [mul_one, Real.exp_log (by linarith : 0 < Xlo)] at h1
    have h2 := le_trans h1 (poly_log_le_self_of_large hlogXlo_nn hu_pos (le_trans (le_max_right _ _) hL_ge))
    dsimp only [X1]; push_cast; linarith
  set P_atyp : Finset ℕ := (Finset.Ioc u (2 * u)).filter
    (fun p : ℕ => Nat.Prime p ∧ ArithmeticFunction.cardFactors (p + 2) = j ∧
      ¬ GoldbachTypeI.qhl u 2 k (p + 2))
  have hprime_quarter : (P_atyp.card : ℝ) ≤ (η / 4) * (u : ℝ) / L ^ 2 * T := by
    have hred := prime_filter_le_Yl (le_max_left X0_sieve 4) hXlo4 hXlo_le_X1 hSieve hj2
      (fun d => ¬ GoldbachTypeI.qhl u 2 k d) P_atyp (fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨hI, hpr, hcf, hnq⟩
        rcases Finset.mem_Ioc.mp hI with ⟨hpu, hp2u⟩
        exact ⟨hpr, by omega, by dsimp only [X1]; exact_mod_cast (show p + 2 ≤ 2 * u + 2 by omega),
          hcf, not_qhl_of_dvd (Nat.div_dvd_of_dvd (maxPrime_factor_props hj2 hcf).2.1) hnq,
          hq_ge_Xlo (p + 2) (by omega) hcf⟩)
    have hX1_div_L2 : X1 / (Real.log X1) ^ 2 ≤ 3 * (u : ℝ) / L ^ 2 :=
      le_trans (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hL_pos)
        (pow_le_pow_left₀ hL_pos.le hlogX1_ge 2)) (div_le_div_of_nonneg_right hX1_hi (sq_nonneg L))
    have hratio : 30 * C2 / C_fac ≤ 1 := (div_le_one hCfac_pos).mpr (le_max_left _ _)
    calc
      (P_atyp.card : ℝ) ≤ 10 * C2 * (3 * (u : ℝ) / L ^ 2) * (η / (4 * C_fac) * T) :=
        le_trans (le_trans hred (mul_le_mul_of_nonneg_left
          (by convert hYl2_bd using 1; exact Finset.sum_congr rfl fun _ _ => by congr 1) (by positivity)))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX1_div_L2 (by positivity)) (by positivity))
      _ = (30 * C2 / C_fac) * ((η / 4) * (u : ℝ) / L ^ 2 * T) := by
          field_simp [hCfac_pos.ne', hL_pos.ne']; ring
      _ ≤ (η / 4) * (u : ℝ) / L ^ 2 * T := mul_le_of_le_one_left (by positivity) hratio
  have hvm_bd :
      (∑ n ∈ Finset.Ioc u (2 * u),
        if ArithmeticFunction.cardFactors (n + 2) = j ∧ ¬ GoldbachTypeI.qhl u 2 k (n + 2)
          then ArithmeticFunction.vonMangoldt n else 0) ≤ η * (u : ℝ) / L * T := by
    rw [(Finset.sum_filter_add_sum_filter_not (Finset.Ioc u (2 * u)) Nat.Prime _).symm]
    have hlog2u_le : Real.log (2 * (u : ℝ)) ≤ 2 * L := by
      rw [Real.log_mul (by norm_num) hu_pos.ne']
      linarith [Real.log_two_lt_d9, Real.add_one_le_exp (2 : ℝ)]
    have hpart_pr :
        (∑ n ∈ (Finset.Ioc u (2 * u)).filter Nat.Prime,
          if ArithmeticFunction.cardFactors (n + 2) = j ∧ ¬ GoldbachTypeI.qhl u 2 k (n + 2)
            then ArithmeticFunction.vonMangoldt n else 0) ≤ (η / 2) * (u : ℝ) / L * T := by
      rw [← Finset.sum_filter]
      have hfilt_eq : ((Finset.Ioc u (2 * u)).filter Nat.Prime).filter
          (fun n : ℕ => ArithmeticFunction.cardFactors (n + 2) = j ∧ ¬ GoldbachTypeI.qhl u 2 k (n + 2)) =
          P_atyp := by ext n; simp only [P_atyp, Finset.mem_filter]; tauto
      rw [hfilt_eq]
      calc
        ∑ p ∈ P_atyp, ArithmeticFunction.vonMangoldt p ≤ (P_atyp.card : ℝ) * (2 * L) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_le_sum fun p hp => ?_
          have hI := (Finset.mem_filter.mp hp).1
          exact le_trans ArithmeticFunction.vonMangoldt_le_log (le_trans
            (Real.log_le_log (by have := (Finset.mem_Ioc.mp hI).1; exact_mod_cast (by omega : 0 < p))
              (by exact_mod_cast (Finset.mem_Ioc.mp hI).2)) hlog2u_le)
        _ ≤ ((η / 4) * (u : ℝ) / L ^ 2 * T) * (2 * L) :=
            mul_le_mul_of_nonneg_right hprime_quarter (by positivity)
        _ = (η / 2) * (u : ℝ) / L * T := by field_simp [hL_pos.ne']; ring
    have hpart_pp :
        (∑ n ∈ (Finset.Ioc u (2 * u)).filter (fun n : ℕ => ¬ Nat.Prime n),
          if ArithmeticFunction.cardFactors (n + 2) = j ∧ ¬ GoldbachTypeI.qhl u 2 k (n + 2)
            then ArithmeticFunction.vonMangoldt n else 0) ≤ (η / 2) * (u : ℝ) / L * T := by
      have h1 :
          (∑ n ∈ (Finset.Ioc u (2 * u)).filter (fun n : ℕ => ¬ Nat.Prime n),
            if ArithmeticFunction.cardFactors (n + 2) = j ∧ ¬ GoldbachTypeI.qhl u 2 k (n + 2)
              then ArithmeticFunction.vonMangoldt n else 0) ≤
            4 * Real.sqrt (2 * (u : ℝ)) * (Real.log (2 * (u : ℝ))) ^ 2 :=
        le_trans (Finset.sum_le_sum fun n _ => by split_ifs; exact le_rfl; exact ArithmeticFunction.vonMangoldt_nonneg)
          (nonprime_vonMangoldt_sum_le (by omega))
      have hL3 : L ^ 3 ≤ 1728 * (u : ℝ) ^ (1 / 4 : ℝ) := by
        have hL_rpow : L ≤ 12 * (u : ℝ) ^ (1 / 12 : ℝ) := by
          have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos (1 / 12 : ℝ))
          rw [Real.log_rpow hu_pos] at h; dsimp only [L]; linarith
        calc L ^ 3 ≤ (12 * (u : ℝ) ^ (1 / 12 : ℝ)) ^ 3 := pow_le_pow_left₀ hL_pos.le hL_rpow 3
          _ = 1728 * ((u : ℝ) ^ (1 / 12 : ℝ)) ^ 3 := by ring
          _ = 1728 * (u : ℝ) ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]; norm_num
      have hu14_ge : 221184 / η ≤ (u : ℝ) ^ (1 / 4 : ℝ) := by
        have hpow := Real.rpow_le_rpow (by positivity) (le_trans (le_max_right _ _) hu_max)
          (by norm_num : (0 : ℝ) ≤ 1 / 4)
        dsimp only [U_pp] at hpow
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hpow; norm_num at hpow; exact hpow
      have hsqrt2 : Real.sqrt (2 * (u : ℝ)) ≤ 2 * (u : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (u : ℝ)]
        have hs2 : Real.sqrt 2 ≤ 2 := by
          calc Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
            _ = 2 := Real.sqrt_sq (by norm_num)
        exact mul_le_mul_of_nonneg_right hs2 (Real.rpow_nonneg hu_pos.le _)
      have hpp_le : 4 * Real.sqrt (2 * (u : ℝ)) * (Real.log (2 * (u : ℝ))) ^ 2 ≤ (η / 2) * (u : ℝ) / L := by
        rw [le_div_iff₀ hL_pos]
        have hlog2u_sq : (Real.log (2 * (u : ℝ))) ^ 2 ≤ 4 * L ^ 2 := by
          have hlog2u_nn : 0 ≤ Real.log (2 * (u : ℝ)) := Real.log_nonneg (by
            have h16u : (16 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu16
            linarith)
          have hsq := pow_le_pow_left₀ hlog2u_nn hlog2u_le 2
          have heq : (2 * L) ^ 2 = 4 * L ^ 2 := by ring
          linarith only [hsq, heq]
        have hu_split : (u : ℝ) = (u : ℝ) ^ (1 / 2 : ℝ) * ((u : ℝ) ^ (1 / 4 : ℝ) * (u : ℝ) ^ (1 / 4 : ℝ)) := by
          rw [← Real.rpow_add hu_pos, ← Real.rpow_add hu_pos]; norm_num
        have h110_le : 110592 / η ≤ (u : ℝ) ^ (1 / 4 : ℝ) :=
          le_trans (div_le_div_of_nonneg_right (by norm_num) hη.le) hu14_ge
        calc
          4 * Real.sqrt (2 * (u : ℝ)) * (Real.log (2 * (u : ℝ))) ^ 2 * L
            ≤ (4 * (2 * (u : ℝ) ^ (1 / 2 : ℝ))) * (4 * L ^ 2) * L :=
              mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hsqrt2 (by norm_num))
                hlog2u_sq (sq_nonneg _) (by positivity)) hL_pos.le
          _ = 32 * (u : ℝ) ^ (1 / 2 : ℝ) * L ^ 3 := by ring
          _ ≤ 32 * (u : ℝ) ^ (1 / 2 : ℝ) * (1728 * (u : ℝ) ^ (1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left hL3 (by positivity)
          _ = (η / 2) * ((u : ℝ) ^ (1 / 2 : ℝ) * ((110592 / η) * (u : ℝ) ^ (1 / 4 : ℝ))) := by
              field_simp [hη.ne']; ring
          _ ≤ (η / 2) * ((u : ℝ) ^ (1 / 2 : ℝ) * ((u : ℝ) ^ (1 / 4 : ℝ) * (u : ℝ) ^ (1 / 4 : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right h110_le (Real.rpow_nonneg hu_pos.le _))
                (by positivity)) (by positivity)
          _ = (η / 2) * (u : ℝ) := by rw [← hu_split]
      exact le_trans h1 (le_trans hpp_le
        (by simpa [mul_one] using mul_le_mul_of_nonneg_left hT_ge1 (by positivity : 0 ≤ (η / 2) * (u : ℝ) / L)))
    have hadd_eq : (η / 2) * (u : ℝ) / L * T + (η / 2) * (u : ℝ) / L * T = η * (u : ℝ) / L * T := by ring
    linarith only [hpart_pr, hpart_pp, hadd_eq]
  have hint_bd :
      (∑ m ∈ Finset.Ioc (u + 2) (2 * u + 2),
        if ArithmeticFunction.cardFactors m = j ∧ ¬ GoldbachTypeI.qhl u 2 k m
          then rfun2 m else 0) ≤ η * (u : ℝ) / L * T := by
    set M_atyp : Finset ℕ := (Finset.Ioc (u + 2) (2 * u + 2)).filter
      (fun m : ℕ => Odd m ∧ ArithmeticFunction.cardFactors m = j ∧ ¬ GoldbachTypeI.qhl u 2 k m)
    have hsum_eq :
        (∑ m ∈ Finset.Ioc (u + 2) (2 * u + 2),
          if ArithmeticFunction.cardFactors m = j ∧ ¬ GoldbachTypeI.qhl u 2 k m
            then rfun2 m else 0) = ∑ m ∈ M_atyp, rfun2 m := by
      rw [← Finset.sum_filter]; symm
      refine Finset.sum_subset (fun m hm => ?_) (fun m hm hnot => ?_)
      · rcases Finset.mem_filter.mp hm with ⟨hI, _, hcf, hnq⟩; exact Finset.mem_filter.mpr ⟨hI, hcf, hnq⟩
      · have hne_odd : ¬ Odd m := fun hodd => by
          rcases Finset.mem_filter.mp hm with ⟨hI, hcf, hnq⟩
          exact hnot (Finset.mem_filter.mpr ⟨hI, hodd, hcf, hnq⟩)
        unfold rfun2; exact ite_f hne_odd
    rw [hsum_eq]
    have hred := int_filter_le_Yl (by dsimp only [X1]; push_cast; linarith : (4 : ℝ) ≤ X1) hj2
      (fun d => ¬ GoldbachTypeI.qhl u 2 k d) M_atyp (fun m hm => by
        rcases Finset.mem_filter.mp hm with ⟨hI, hm_odd, hcf, hnq⟩
        rcases Finset.mem_Ioc.mp hI with ⟨hmlo, hmhi⟩
        exact ⟨hm_odd, by dsimp only [X1]; exact_mod_cast hmhi, hcf,
          not_qhl_of_dvd (Nat.div_dvd_of_dvd (maxPrime_factor_props hj2 hcf).2.1) hnq,
          le_trans hXlo4 (hq_ge_Xlo m (by omega) hcf)⟩)
    have hX1_div_L : X1 / Real.log X1 ≤ 3 * (u : ℝ) / L :=
      le_trans (div_le_div_of_nonneg_left (by positivity) hL_pos hlogX1_ge)
        (div_le_div_of_nonneg_right hX1_hi hL_pos.le)
    have hratio : 30 / C_fac ≤ 1 := (div_le_one hCfac_pos).mpr (le_max_right _ _)
    calc
      ∑ m ∈ M_atyp, rfun2 m ≤ 10 * (3 * (u : ℝ) / L) * ((η / (4 * C_fac)) * T) :=
        le_trans (le_trans hred (mul_le_mul_of_nonneg_left
          (by convert hYl1_bd using 1; exact Finset.sum_congr rfl fun _ _ => by congr 1) (by positivity)))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX1_div_L (by norm_num)) (by positivity))
      _ = (30 / C_fac) * ((η / 4) * (u : ℝ) / L * T) := by field_simp [hCfac_pos.ne', hL_pos.ne']; ring
      _ ≤ (η / 4) * (u : ℝ) / L * T := mul_le_of_le_one_left (by positivity) hratio
      _ ≤ η * (u : ℝ) / L * T := by
          rw [show (η / 4) * (u : ℝ) / L * T = (η / 4) * ((u : ℝ) / L * T) by ring,
            show η * (u : ℝ) / L * T = η * ((u : ℝ) / L * T) by ring]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine ⟨?_, hvm_bd, hint_bd⟩
  refine le_trans hprime_quarter ?_
  rw [show (η / 4) * (u : ℝ) / L ^ 2 * T = (η / 4) * ((u : ℝ) / L ^ 2 * T) by ring,
    show η * (u : ℝ) / L ^ 2 * T = η * ((u : ℝ) / L ^ 2 * T) by ring]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-! ### 4. Non-squarefree difference `pi2 - pi2b` via strong induction on `cardFactors` -/

private lemma factorial_div_le_pow_self {k s : ℕ} (hs : s ≤ k) :
    (Nat.factorial k : ℝ) / (Nat.factorial (k - s) : ℝ) ≤ (k : ℝ) ^ s := by
  have hnat : Nat.factorial k ≤ k ^ s * Nat.factorial (k - s) := by
    induction s with
    | zero => simp
    | succ m ih =>
      have hm : m ≤ k := by omega
      have hfac : Nat.factorial (k - m) = (k - m) * Nat.factorial (k - (m + 1)) := by
        have hstep : k - m = (k - (m + 1)) + 1 := by omega
        conv_lhs => rw [hstep]
        rw [Nat.factorial_succ, ← hstep]
      calc Nat.factorial k ≤ k ^ m * Nat.factorial (k - m) := ih hm
        _ = k ^ m * (k - m) * Nat.factorial (k - (m + 1)) := by rw [hfac]; ring
        _ ≤ k ^ m * k * Nat.factorial (k - (m + 1)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le k m))
        _ = k ^ (m + 1) * Nat.factorial (k - (m + 1)) := by rw [pow_succ]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial (k - s) : ℝ))]
  exact_mod_cast hnat

private lemma sum_odd_cardFactors_le {x : ℝ} (hx : 16 ≤ x) (N : ℕ) :
    ∀ k : ℕ, (k : ℝ) ≤ Real.log (Real.log x) + 17 →
      (∑ d ∈ (Finset.range N).filter (fun d : ℕ => 1 ≤ d ∧ Odd d ∧
          ArithmeticFunction.cardFactors d = k ∧ ∀ p ∈ d.primeFactors, (p : ℝ) ≤ x),
        rho d / (d : ℝ)) ≤
        (Real.log (Real.log x) + 17) ^ k / (Nat.factorial k : ℝ) := by
  set L : ℝ := Real.log x
  set L2 : ℝ := Real.log L
  have hL_ge2 : 2 ≤ L := by
    have h2 : (Real.exp 1) ^ 2 ≤ (3 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 2
    rw [← Real.exp_nat_mul] at h2; norm_num at h2
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ L := Real.log_le_log (Real.exp_pos 2) (by linarith)
  have hL2_nn : 0 ≤ L2 := Real.log_nonneg (by linarith)
  set P : Finset ℕ := (Nat.primesLE (Nat.floor x)).filter (fun p : ℕ => 2 < p)
  have hP : ∀ p ∈ P, Nat.Prime p ∧ 2 < p := fun p hp =>
    ⟨Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
  set Mval : ℝ := L2 + 17
  have hM_pos : 0 < Mval := by dsimp only [Mval]; linarith
  have hsum1 : (∑ p ∈ P, ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 2))) ≤ L2 + 5 := by
    have hdecomp : (∑ p ∈ P, ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 2))) =
        (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) + (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := (hP p hp).2; omega)
      field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 2 ≠ 0 by linarith]; ring
    rw [hdecomp]
    have h1 : (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ≤ L2 + 4 := by
      have hfl2 : 2 ≤ Nat.floor x := Nat.le_floor (by push_cast; linarith)
      have hfl_gt1 : (1 : ℝ) < (Nat.floor x : ℝ) := by exact_mod_cast (show 1 < Nat.floor x by omega)
      have hloglog : Real.log (Real.log (Nat.floor x : ℝ)) ≤ L2 :=
        Real.log_le_log (Real.log_pos hfl_gt1) (Real.log_le_log (by linarith) (Nat.floor_le (by linarith)))
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
        (le_trans (mertens_second_upper (Nat.floor x) hfl2) (by linarith))
    have h2 : (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2))) ≤ 1 :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg
        (fun p hp => Finset.mem_Icc.mpr ⟨by have := (hP p hp).2; omega,
          Nat.le_of_mem_primesLE (Finset.mem_filter.mp hp).1⟩)
        (fun p hp _ => by
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hp).1
          have hp_sub : 0 < (p : ℝ) - 2 := by linarith
          positivity))
        (sum_inv_mul_sub_two_le (Nat.floor x))
    linarith only [h1, h2]
  have hsum2 : ∀ m : ℕ,
      (∑ p ∈ P, ∑ a ∈ Finset.Icc 2 (m + 1), (a : ℝ) * (((p : ℝ) - 1) / ((p : ℝ) - 2)) / (p : ℝ) ^ a) ≤ 12 := by
    intro m
    have hper_p : ∀ p ∈ P,
        (∑ a ∈ Finset.Icc 2 (m + 1), (a : ℝ) * (((p : ℝ) - 1) / ((p : ℝ) - 2)) / (p : ℝ) ^ a) ≤
          12 / (p : ℝ) ^ 2 := by
      intro p hp
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := (hP p hp).2; omega)
      have hterm : ∀ a ∈ Finset.Icc 2 (m + 1),
          (a : ℝ) * (((p : ℝ) - 1) / ((p : ℝ) - 2)) / (p : ℝ) ^ a ≤ (2 / (p : ℝ)) ^ a := fun a ha => by
        have ha2 : 2 ≤ a := (Finset.mem_Icc.mp ha).1
        have ha_pow : (a : ℝ) * 2 ≤ (2 : ℝ) ^ a := by
          have hnat : a ≤ 2 ^ (a - 1) := by
            have h1 : ∀ t : ℕ, t + 1 ≤ 2 ^ t := by
              intro t; induction t with
              | zero => norm_num
              | succ s ih => rw [pow_succ]; omega
            simpa [Nat.sub_add_cancel (show 1 ≤ a by omega)] using h1 (a - 1)
          have h2 : a * 2 ≤ 2 ^ a := by
            calc a * 2 ≤ 2 ^ (a - 1) * 2 := Nat.mul_le_mul_right 2 hnat
              _ = 2 ^ a := by rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ a by omega)]
          exact_mod_cast h2
        have hfac2 : ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
        rw [div_pow]
        exact div_le_div_of_nonneg_right
          (le_trans (mul_le_mul_of_nonneg_left hfac2 (Nat.cast_nonneg a)) ha_pow) (by positivity)
      have hshift : (∑ a ∈ Finset.Icc 2 (m + 1), (2 / (p : ℝ)) ^ a) ≤ 12 / (p : ℝ) ^ 2 := by
        rcases eq_or_ne m 0 with rfl | hm0
        · have hemp : Finset.Icc 2 1 = ∅ := by ext a; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
          rw [hemp, Finset.sum_empty]; positivity
        · have hbij : (∑ a ∈ Finset.Icc 2 (m + 1), (2 / (p : ℝ)) ^ a) =
              (2 / (p : ℝ)) ^ 2 * ∑ j ∈ Finset.range m, (2 / (p : ℝ)) ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_nbij' (fun a => a - 2) (fun j => j + 2)
              (fun a ha => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp ha; omega))
              (fun j hj => Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hj; omega))
              (fun a ha => by have := Finset.mem_Icc.mp ha; omega) (fun _ _ => by omega)
              (fun a ha => by have := Finset.mem_Icc.mp ha; rw [← pow_add, show 2 + (a - 2) = a by omega])
          rw [hbij]
          have hq_le : 2 / (p : ℝ) ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp3
          have hq_lt1 : 2 / (p : ℝ) < 1 := by linarith
          rw [geom_sum_eq hq_lt1.ne]
          have h1mq : 0 < 1 - 2 / (p : ℝ) := by linarith
          rw [show ((2 / (p : ℝ)) ^ m - 1) / (2 / (p : ℝ) - 1) = (1 - (2 / (p : ℝ)) ^ m) / (1 - 2 / (p : ℝ)) by
            rw [← neg_div_neg_eq, neg_sub, neg_sub]]
          have hle3 : (1 - (2 / (p : ℝ)) ^ m) / (1 - 2 / (p : ℝ)) ≤ 3 :=
            le_trans (div_le_div_of_nonneg_right
              (sub_le_self 1 (pow_nonneg (by positivity : (0 : ℝ) ≤ 2 / (p : ℝ)) m)) h1mq.le)
              ((div_le_iff₀ h1mq).mpr (by linarith only [hq_le]))
          calc (2 / (p : ℝ)) ^ 2 * ((1 - (2 / (p : ℝ)) ^ m) / (1 - 2 / (p : ℝ)))
              ≤ (2 / (p : ℝ)) ^ 2 * 3 := mul_le_mul_of_nonneg_left hle3 (by positivity)
            _ = 12 / (p : ℝ) ^ 2 := by rw [div_pow]; ring
      exact le_trans (Finset.sum_le_sum hterm) hshift
    have hsq1 : (∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 1 :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp =>
        Finset.mem_Icc.mpr ⟨(hP p hp).1.two_le, Nat.le_of_mem_primesLE (Finset.mem_filter.mp hp).1⟩)
        fun _ _ _ => by positivity) (sum_inv_sq_Icc_le (Nat.floor x))
    calc ∑ p ∈ P, ∑ a ∈ Finset.Icc 2 (m + 1), (a : ℝ) * (((p : ℝ) - 1) / ((p : ℝ) - 2)) / (p : ℝ) ^ a
        ≤ ∑ p ∈ P, 12 / (p : ℝ) ^ 2 := Finset.sum_le_sum hper_p
      _ = 12 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 12 := by linarith only [hsq1]
  let D : ℕ → Finset ℕ := fun k => (Finset.range N).filter (fun d : ℕ => 1 ≤ d ∧ Odd d ∧
    ArithmeticFunction.cardFactors d = k ∧ ∀ p ∈ d.primeFactors, (p : ℝ) ≤ x)
  intro k
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    intro hn_le
    cases n with
    | zero =>
      have hsub : D 0 ⊆ {1} := fun d hd => by
        rcases Finset.mem_filter.mp hd with ⟨_, hd1, _, hcf, _⟩
        rw [ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one] at hcf
        exact Finset.mem_singleton.mpr (by omega)
      calc ∑ d ∈ D 0, rho d / (d : ℝ) ≤ ∑ d ∈ ({1} : Finset ℕ), rho d / (d : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => div_nonneg (rho_nonneg d) (Nat.cast_nonneg d)
        _ = 1 := by simp [rho]
        _ = Mval ^ 0 / (Nat.factorial 0 : ℝ) := by simp
    | succ m =>
      have hm_le_M : (m : ℝ) ≤ Mval := by
        have : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
        linarith
      have hpf_sub : ∀ d ∈ D (m + 1), d.primeFactors ⊆ P := fun d hd p hp => by
        rcases Finset.mem_filter.mp hd with ⟨_, _, hodd, _, hple⟩
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hp_gt2 : 2 < p := by
          have := hpr.two_le; by_contra hlt; have hp2 : p = 2 := by omega
          subst hp2; exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
        exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor (hple p hp), hpr⟩, hp_gt2⟩
      have hlhs : ((m + 1 : ℕ) : ℝ) * ∑ d ∈ D (m + 1), rho d / (d : ℝ) =
          ∑ a ∈ Finset.Icc 1 (m + 1), ∑ p ∈ P,
            (a : ℝ) * (((p : ℝ) - 1) / ((p : ℝ) - 2)) / (p : ℝ) ^ a *
              ∑ d ∈ (D (m + 1)).filter (fun d => d.factorization p = a),
                rho (d / p ^ a) / ((d / p ^ a : ℕ) : ℝ) := by
        rw [Finset.mul_sum]
        have hstep1 : ∀ d ∈ D (m + 1),
            ((m + 1 : ℕ) : ℝ) * (rho d / (d : ℝ)) =
              ∑ a ∈ Finset.Icc 1 (m + 1), ∑ p ∈ P,
                if d.factorization p = a then
                  (a : ℝ) * (((p : ℝ) - 1) / ((p : ℝ) - 2)) / (p : ℝ) ^ a *
                    (rho (d / p ^ a) / ((d / p ^ a : ℕ) : ℝ)) else 0 := by
          intro d hd
          rcases Finset.mem_filter.mp hd with ⟨_, hd1, _, hcf, _⟩
          have hsum_fac : ((m + 1 : ℕ) : ℝ) = ∑ p ∈ P, (d.factorization p : ℝ) := by
            have h1 : m + 1 = ∑ p ∈ d.primeFactors, d.factorization p := by
              rw [← hcf, ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
            have h2 : ∑ p ∈ d.primeFactors, d.factorization p = ∑ p ∈ P, d.factorization p :=
              Finset.sum_subset (hpf_sub d hd) fun p _ hnot => by
                by_contra hne
                exact hnot (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne)
            rw [h1, h2, Nat.cast_sum]
          rw [hsum_fac, Finset.sum_mul, Finset.sum_comm]
          refine Finset.sum_congr rfl fun p hp => ?_
          by_cases hfp0 : d.factorization p = 0
          · rw [hfp0, Nat.cast_zero, zero_mul]
            symm; refine Finset.sum_eq_zero fun a ha => ite_f (by have := (Finset.mem_Icc.mp ha).1; omega)
          · have hfp_mem : d.factorization p ∈ Finset.Icc 1 (m + 1) := by
              have hle : d.factorization p ≤ m + 1 := by
                rw [← hcf, ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
                exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                  (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hfp0)
              exact Finset.mem_Icc.mpr ⟨by omega, hle⟩
            rw [Finset.sum_ite_eq (Finset.Icc 1 (m + 1)) (d.factorization p), ite_t hfp_mem]
            set a := d.factorization p
            have hpa_dvd : p ^ a ∣ d := Nat.ordProj_dvd d p
            have hmul : p ^ a * (d / p ^ a) = d := Nat.mul_div_cancel' hpa_dvd
            have hd'_ne0 : d / p ^ a ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmul; omega
            have hp_ndvd : ¬ p ∣ (d / p ^ a) := by
              intro hpd
              have hle : a + 1 ≤ d.factorization p := by
                have hdvd1 : p ^ (a + 1) ∣ d := by
                  rw [pow_succ, ← hmul]; exact mul_dvd_mul_left (p ^ a) hpd
                exact (Nat.Prime.pow_dvd_iff_le_factorization (hP p hp).1 (by omega)).mp hdvd1
              omega
            have hrho_eq : rho d = ((p : ℝ) - 1) / ((p : ℝ) - 2) * rho (d / p ^ a) := by
              conv_lhs => rw [← hmul]
              exact rho_mul_prime_pow_eq_of_not_dvd (Nat.one_le_iff_ne_zero.mpr hd'_ne0)
                (hP p hp).1 (hP p hp).2 (by omega) hp_ndvd
            have hcast : (d : ℝ) = (p : ℝ) ^ a * ((d / p ^ a : ℕ) : ℝ) := by exact_mod_cast hmul.symm
            rw [hrho_eq, hcast]; ring
        rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        conv_rhs => rw [Finset.sum_filter, Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ => by simp only [mul_ite, mul_zero]
      have hinner_le : ∀ a ∈ Finset.Icc 1 (m + 1), ∀ p ∈ P,
          (∑ d ∈ (D (m + 1)).filter (fun d => d.factorization p = a),
            rho (d / p ^ a) / ((d / p ^ a : ℕ) : ℝ)) ≤ Mval ^ (m + 1 - a) / (Nat.factorial (m + 1 - a) : ℝ) := by
        intro a ha p hp
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        have ha_le : a ≤ m + 1 := (Finset.mem_Icc.mp ha).2
        have hmaps : ∀ d ∈ (D (m + 1)).filter (fun d => d.factorization p = a), d / p ^ a ∈ D (m + 1 - a) := by
          intro d hd
          rcases Finset.mem_filter.mp (Finset.mem_filter.mp hd).1 with ⟨hdN, hd1, hodd, hcf, hple⟩
          have hfa : d.factorization p = a := (Finset.mem_filter.mp hd).2
          have hpa_dvd : p ^ a ∣ d := hfa ▸ Nat.ordProj_dvd d p
          have hmul : p ^ a * (d / p ^ a) = d := Nat.mul_div_cancel' hpa_dvd
          have hd'_ne0 : d / p ^ a ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmul; omega
          have hd'_odd : Odd (d / p ^ a) := by
            by_contra hev; rw [Nat.not_odd_iff_even] at hev
            exact Nat.not_even_iff_odd.mpr hodd (hev.trans_dvd ⟨p ^ a, by rw [mul_comm, hmul]⟩)
          have hd'_cf : ArithmeticFunction.cardFactors (d / p ^ a) = m + 1 - a := by
            have h1 := hcf
            rw [← hmul, ArithmeticFunction.cardFactors_mul (pow_ne_zero a (hP p hp).1.ne_zero) hd'_ne0,
              ArithmeticFunction.cardFactors_pow, ArithmeticFunction.cardFactors_apply_prime (hP p hp).1] at h1
            omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_lt (Nat.div_le_self d _)
            (Finset.mem_range.mp hdN)), Nat.one_le_iff_ne_zero.mpr hd'_ne0, hd'_odd, hd'_cf,
            fun q hq => hple q (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hpa_dvd) (by omega) hq)⟩
        have hinj : Set.InjOn (fun d => d / p ^ a) ((D (m + 1)).filter (fun d => d.factorization p = a)) :=
          fun d1 hd1 d2 hd2 heq => by
            have h1 := Nat.mul_div_cancel' ((Finset.mem_filter.mp hd1).2 ▸ Nat.ordProj_dvd d1 p)
            have h2 := Nat.mul_div_cancel' ((Finset.mem_filter.mp hd2).2 ▸ Nat.ordProj_dvd d2 p)
            dsimp only at heq; rw [← h1, ← h2, heq]
        have hsub_le : (∑ d ∈ (D (m + 1)).filter (fun d => d.factorization p = a),
            rho (d / p ^ a) / ((d / p ^ a : ℕ) : ℝ)) ≤ ∑ d' ∈ D (m + 1 - a), rho d' / (d' : ℝ) := by
          rw [← Finset.sum_image (f := fun d' => rho d' / (d' : ℝ)) (fun x hx y hy hxy => hinj hx hy hxy)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
            fun d' _ _ => div_nonneg (rho_nonneg d') (Nat.cast_nonneg d')
        have hsub_lt : m + 1 - a < m + 1 := by omega
        have hsub_M : ((m + 1 - a : ℕ) : ℝ) ≤ Mval := le_trans (by exact_mod_cast Nat.sub_le (m + 1) a) hn_le
        exact le_trans hsub_le (ih (m + 1 - a) hsub_lt hsub_M)
      have hterm_ge2 : ∀ a ∈ Finset.Icc 2 (m + 1),
          Mval ^ (m + 1 - a) / (Nat.factorial (m + 1 - a) : ℝ) ≤ Mval ^ m / (Nat.factorial m : ℝ) := by
        intro a ha
        have ha2 : 2 ≤ a := (Finset.mem_Icc.mp ha).1
        have ha_le : a ≤ m + 1 := (Finset.mem_Icc.mp ha).2
        set s := a - 1
        have hs_le : s ≤ m := by omega
        have hsub_eq : m + 1 - a = m - s := by omega
        rw [hsub_eq]
        have h5 : (Nat.factorial m : ℝ) ≤ Mval ^ s * (Nat.factorial (m - s) : ℝ) :=
          (div_le_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial (m - s) : ℝ))).mp
            (le_trans (factorial_div_le_pow_self hs_le) (pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_M s))
        rw [div_le_div_iff₀ (by positivity) (by positivity),
          show Mval ^ m = Mval ^ (m - s) * Mval ^ s by rw [← pow_add, Nat.sub_add_cancel hs_le]]
        calc Mval ^ (m - s) * (Nat.factorial m : ℝ)
            ≤ Mval ^ (m - s) * (Mval ^ s * (Nat.factorial (m - s) : ℝ)) :=
              mul_le_mul_of_nonneg_left h5 (by positivity)
          _ = Mval ^ (m - s) * Mval ^ s * (Nat.factorial (m - s) : ℝ) := by ring
      have hsplit_a : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h1_nmem : 1 ∉ Finset.Icc 2 (m + 1) := by simp only [Finset.mem_Icc]; omega
      have hcomb : ((m + 1 : ℕ) : ℝ) * ∑ d ∈ D (m + 1), rho d / (d : ℝ) ≤
          Mval * (Mval ^ m / (Nat.factorial m : ℝ)) := by
        rw [hlhs, hsplit_a, Finset.sum_insert h1_nmem]
        have h_a1 :
            (∑ p ∈ P, (1 : ℝ) * (((p : ℝ) - 1) / ((p : ℝ) - 2)) / (p : ℝ) ^ 1 *
              ∑ d ∈ (D (m + 1)).filter (fun d => d.factorization p = 1),
                rho (d / p ^ 1) / ((d / p ^ 1 : ℕ) : ℝ)) ≤
              (L2 + 5) * (Mval ^ m / (Nat.factorial m : ℝ)) := by
          calc
            _ ≤ ∑ p ∈ P, ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 2)) * (Mval ^ m / (Nat.factorial m : ℝ)) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := (hP p hp).2; omega)
              have hc : (1 : ℝ) * (((p : ℝ) - 1) / ((p : ℝ) - 2)) / (p : ℝ) ^ 1 =
                  ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 2)) := by rw [pow_one, one_mul, div_div, mul_comm]
              rw [hc]
              exact mul_le_mul_of_nonneg_left
                (by simpa using hinner_le 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) p hp)
                (div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith)))
            _ = (∑ p ∈ P, ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 2))) * (Mval ^ m / (Nat.factorial m : ℝ)) :=
                (Finset.sum_mul _ _ _).symm
            _ ≤ (L2 + 5) * (Mval ^ m / (Nat.factorial m : ℝ)) :=
                mul_le_mul_of_nonneg_right hsum1 (by positivity)
        have h_a2 :
            (∑ a ∈ Finset.Icc 2 (m + 1), ∑ p ∈ P,
              (a : ℝ) * (((p : ℝ) - 1) / ((p : ℝ) - 2)) / (p : ℝ) ^ a *
                ∑ d ∈ (D (m + 1)).filter (fun d => d.factorization p = a),
                  rho (d / p ^ a) / ((d / p ^ a : ℕ) : ℝ)) ≤
              12 * (Mval ^ m / (Nat.factorial m : ℝ)) := by
          calc
            _ ≤ ∑ a ∈ Finset.Icc 2 (m + 1), ∑ p ∈ P,
                (a : ℝ) * (((p : ℝ) - 1) / ((p : ℝ) - 2)) / (p : ℝ) ^ a * (Mval ^ m / (Nat.factorial m : ℝ)) := by
              refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun p hp => ?_
              have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := (hP p hp).2; omega)
              have hnn : 0 ≤ (a : ℝ) * (((p : ℝ) - 1) / ((p : ℝ) - 2)) / (p : ℝ) ^ a := by
                have hp1 : 0 ≤ (p : ℝ) - 1 := by linarith
                have hp2 : 0 < (p : ℝ) - 2 := by linarith
                positivity
              exact mul_le_mul_of_nonneg_left
                (le_trans (hinner_le a (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp ha).1; omega,
                  (Finset.mem_Icc.mp ha).2⟩) p hp) (hterm_ge2 a ha)) hnn
            _ = (∑ p ∈ P, ∑ a ∈ Finset.Icc 2 (m + 1),
                  (a : ℝ) * (((p : ℝ) - 1) / ((p : ℝ) - 2)) / (p : ℝ) ^ a) * (Mval ^ m / (Nat.factorial m : ℝ)) := by
                rw [Finset.sum_comm, Finset.sum_mul]
                refine Finset.sum_congr rfl fun p _ => by rw [Finset.sum_mul]
            _ ≤ 12 * (Mval ^ m / (Nat.factorial m : ℝ)) :=
                mul_le_mul_of_nonneg_right (hsum2 m) (by positivity)
        have hM_eq : (L2 + 5) * (Mval ^ m / (Nat.factorial m : ℝ)) + 12 * (Mval ^ m / (Nat.factorial m : ℝ)) =
            Mval * (Mval ^ m / (Nat.factorial m : ℝ)) := by dsimp only [Mval]; ring
        have h_a1' :
            (∑ p ∈ P, ((1 : ℕ) : ℝ) * (((p : ℝ) - 1) / ((p : ℝ) - 2)) / (p : ℝ) ^ 1 *
              ∑ d ∈ (D (m + 1)).filter (fun d => d.factorization p = 1),
                rho (d / p ^ 1) / ((d / p ^ 1 : ℕ) : ℝ)) ≤
              (L2 + 5) * (Mval ^ m / (Nat.factorial m : ℝ)) := by simpa only [Nat.cast_one] using h_a1
        linarith only [h_a1', h_a2, hM_eq]
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hrhs_eq : Mval ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) =
          (Mval * (Mval ^ m / (Nat.factorial m : ℝ))) / ((m + 1 : ℕ) : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']; ring
      rw [hrhs_eq, le_div_iff₀ hm1_pos, mul_comm]
      exact hcomb

private lemma mx_not_squarefree_bound {x : ℝ} (hx : 16 ≤ x)
    {r : ℕ} (hr_le : (r : ℝ) ≤ Real.log (Real.log x)) :
    (∑ d ∈ Finset.range (Nat.floor (x ^ (r : ℝ)) + 1),
      if 1 ≤ d ∧ ¬ Squarefree d ∧ ArithmeticFunction.cardFactors d = r ∧
          (∀ p ∈ d.primeFactors, (p : ℝ) ≤ x)
        then rfun2 d / (d : ℝ) else 0) ≤
      2 * Real.exp 17 * ((r : ℝ) / Real.log (Real.log x)) ^ 2 *
        ((Real.log (Real.log x)) ^ r / (Nat.factorial r : ℝ)) := by
  set L : ℝ := Real.log x
  set L2 : ℝ := Real.log L
  have hL_ge2 : 2 ≤ L := by
    have h2 : (Real.exp 1) ^ 2 ≤ (3 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 2
    rw [← Real.exp_nat_mul] at h2; norm_num at h2
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ L := Real.log_le_log (Real.exp_pos 2) (by linarith)
  have hL2_pos : 0 < L2 := Real.log_pos (by linarith)
  by_cases hr2 : r < 2
  · have hzero :
        (∑ d ∈ Finset.range (Nat.floor (x ^ (r : ℝ)) + 1),
          if 1 ≤ d ∧ ¬ Squarefree d ∧ ArithmeticFunction.cardFactors d = r ∧
              (∀ p ∈ d.primeFactors, (p : ℝ) ≤ x)
            then rfun2 d / (d : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun d _ => ite_f fun ⟨hd1, hnsq, hcf, _⟩ => hnsq
        ((Nat.squarefree_iff_factorization_le_one (by omega)).mpr fun p => by
          by_cases hp : p ∈ d.primeFactors
          · have hle : d.factorization p ≤ r := by
              rw [← hcf, ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
              exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp
            omega
          · have h0 : d.factorization p = 0 := by
              by_contra hne
              exact hp (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne)
            omega)
    rw [hzero]; positivity
  · have hr_ge2 : 2 ≤ r := by omega
    set N := Nat.floor (x ^ (r : ℝ)) + 1
    set D_ns := (Finset.range N).filter (fun d : ℕ => 1 ≤ d ∧ Odd d ∧ ¬ Squarefree d ∧
      ArithmeticFunction.cardFactors d = r ∧ ∀ p ∈ d.primeFactors, (p : ℝ) ≤ x)
    have hlhs_eq :
        (∑ d ∈ Finset.range N,
          if 1 ≤ d ∧ ¬ Squarefree d ∧ ArithmeticFunction.cardFactors d = r ∧
              (∀ p ∈ d.primeFactors, (p : ℝ) ≤ x)
            then rfun2 d / (d : ℝ) else 0) = ∑ d ∈ D_ns, rho d / (d : ℝ) := by
      rw [← Finset.sum_filter]
      have h1 :
          (∑ d ∈ (Finset.range N).filter (fun d : ℕ => 1 ≤ d ∧ ¬ Squarefree d ∧
              ArithmeticFunction.cardFactors d = r ∧ ∀ p ∈ d.primeFactors, (p : ℝ) ≤ x),
            rfun2 d / (d : ℝ)) = ∑ d ∈ D_ns, rfun2 d / (d : ℝ) := by
        symm
        refine Finset.sum_subset (fun d hd => ?_) (fun d hd hnot => ?_)
        · rcases Finset.mem_filter.mp hd with ⟨hR, hd1, _, hnsq, hcf, hpf⟩
          exact Finset.mem_filter.mpr ⟨hR, hd1, hnsq, hcf, hpf⟩
        · have hne_odd : ¬ Odd d := fun hodd => by
            rcases Finset.mem_filter.mp hd with ⟨hR, hd1, hnsq, hcf, hpf⟩
            exact hnot (Finset.mem_filter.mpr ⟨hR, hd1, hodd, hnsq, hcf, hpf⟩)
          unfold rfun2; rw [ite_f hne_odd, zero_div]
      rw [h1]
      exact Finset.sum_congr rfl fun d hd => by unfold rfun2; rw [ite_t (Finset.mem_filter.mp hd).2.2.1]
    rw [hlhs_eq]
    set P : Finset ℕ := (Nat.primesLE (Nat.floor x)).filter (fun p : ℕ => 2 < p)
    set D_sub : Finset ℕ := (Finset.range N).filter (fun d' : ℕ => 1 ≤ d' ∧ Odd d' ∧
      ArithmeticFunction.cardFactors d' = r - 2 ∧ ∀ p ∈ d'.primeFactors, (p : ℝ) ≤ x)
    have hex_sq : ∀ d ∈ D_ns, ∃ q0 ∈ P, q0 ^ 2 ∣ d := fun d hd => by
      rcases Finset.mem_filter.mp hd with ⟨_, hd1, hodd, hnsq, _, hple⟩
      rw [Nat.squarefree_iff_factorization_le_one (by omega)] at hnsq; push Not at hnsq
      rcases hnsq with ⟨q0, hq0_gt1⟩
      have hq0_mem : q0 ∈ d.primeFactors := by
        rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr (by omega)
      have hq0_pr := Nat.prime_of_mem_primeFactors hq0_mem
      have hq0_gt2 : 2 < q0 := by
        have := hq0_pr.two_le; by_contra hlt; have hq2 : q0 = 2 := by omega
        subst hq2; exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hq0_mem))
      exact ⟨q0, Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor (hple q0 hq0_mem), hq0_pr⟩, hq0_gt2⟩,
        dvd_trans (pow_dvd_pow q0 hq0_gt1) (Nat.ordProj_dvd d q0)⟩
    let q0_of : ℕ → ℕ := fun d => if h : d ∈ D_ns then (hex_sq d h).choose else 3
    have hq0_spec : ∀ d ∈ D_ns, q0_of d ∈ P ∧ (q0_of d) ^ 2 ∣ d := fun d hd => by
      have heq : q0_of d = (hex_sq d hd).choose := by
        dsimp only [q0_of]; split_ifs; rfl
      rw [heq]; exact (hex_sq d hd).choose_spec
    let ψ : ℕ → ℕ × ℕ := fun d => (q0_of d, d / (q0_of d) ^ 2)
    have hmaps : ∀ d ∈ D_ns, ψ d ∈ P ×ˢ D_sub := fun d hd => by
      rcases Finset.mem_filter.mp hd with ⟨hdN, hd1, hodd, _, hcf, hple⟩
      rcases hq0_spec d hd with ⟨hq0_P, hq0_sq⟩
      have hq0_pr := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hq0_P).1
      set d' := d / (q0_of d) ^ 2
      have hmul : (q0_of d) ^ 2 * d' = d := Nat.mul_div_cancel' hq0_sq
      have hd'_ne0 : d' ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmul; omega
      have hd'_odd : Odd d' := by
        by_contra hev; rw [Nat.not_odd_iff_even] at hev
        exact Nat.not_even_iff_odd.mpr hodd (hev.trans_dvd ⟨(q0_of d) ^ 2, by rw [mul_comm, hmul]⟩)
      have hd'_cf : ArithmeticFunction.cardFactors d' = r - 2 := by
        have h1 := hcf
        rw [← hmul, ArithmeticFunction.cardFactors_mul (pow_ne_zero 2 hq0_pr.ne_zero) hd'_ne0,
          ArithmeticFunction.cardFactors_pow, ArithmeticFunction.cardFactors_apply_prime hq0_pr] at h1
        omega
      exact Finset.mem_product.mpr ⟨hq0_P, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (lt_of_le_of_lt (Nat.div_le_self d _) (Finset.mem_range.mp hdN)),
         Nat.one_le_iff_ne_zero.mpr hd'_ne0, hd'_odd, hd'_cf,
         fun p hp => hple p (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hq0_sq) (by omega) hp)⟩⟩
    have hinj : Set.InjOn ψ D_ns := fun d1 hd1 d2 hd2 heq => by
      have h1 := Nat.mul_div_cancel' (hq0_spec d1 hd1).2
      have h2 := Nat.mul_div_cancel' (hq0_spec d2 hd2).2
      have hfst : q0_of d1 = q0_of d2 := (Prod.mk.inj heq).1
      have hsnd : d1 / (q0_of d1) ^ 2 = d2 / (q0_of d2) ^ 2 := (Prod.mk.inj heq).2
      rw [← h1, ← h2, hsnd, hfst]
    have hterm_le : ∀ d ∈ D_ns,
        rho d / (d : ℝ) ≤ (2 / ((ψ d).1 : ℝ) ^ 2) * (rho (ψ d).2 / ((ψ d).2 : ℝ)) := fun d hd => by
      rcases hq0_spec d hd with ⟨hq0_P, hq0_sq⟩
      have hq0_pr := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hq0_P).1
      have hq0_gt2 := (Finset.mem_filter.mp hq0_P).2
      set d' := d / (q0_of d) ^ 2
      have hmul : (q0_of d) ^ 2 * d' = d := Nat.mul_div_cancel' hq0_sq
      have hd1 : 1 ≤ d := (Finset.mem_filter.mp hd).2.1
      have hd'_ne0 : d' ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmul; omega
      have hrho_le : rho d ≤ 2 * rho d' := by
        rw [← hmul]
        exact rho_mul_prime_pow_le (Nat.one_le_iff_ne_zero.mpr hd'_ne0) hq0_pr hq0_gt2 (by norm_num)
      have hcast : (d : ℝ) = ((q0_of d : ℝ) ^ 2) * (d' : ℝ) := by exact_mod_cast hmul.symm
      dsimp only [ψ]; rw [hcast]
      calc rho d / ((q0_of d : ℝ) ^ 2 * (d' : ℝ))
          ≤ (2 * rho d') / ((q0_of d : ℝ) ^ 2 * (d' : ℝ)) := div_le_div_of_nonneg_right hrho_le (by positivity)
        _ = (2 / (q0_of d : ℝ) ^ 2) * (rho d' / (d' : ℝ)) := by ring
    have hsplit_sum :
        (∑ d ∈ D_ns, rho d / (d : ℝ)) ≤
          (∑ q0 ∈ P, (2 : ℝ) / (q0 : ℝ) ^ 2) * (∑ d' ∈ D_sub, rho d' / (d' : ℝ)) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      calc
        ∑ d ∈ D_ns, rho d / (d : ℝ) ≤ ∑ d ∈ D_ns, (2 / ((ψ d).1 : ℝ) ^ 2) * (rho (ψ d).2 / ((ψ d).2 : ℝ)) :=
          Finset.sum_le_sum hterm_le
        _ = ∑ x ∈ D_ns.image ψ, (2 / (x.1 : ℝ) ^ 2) * (rho x.2 / (x.2 : ℝ)) :=
          (Finset.sum_image (f := fun x : ℕ × ℕ => (2 / (x.1 : ℝ) ^ 2) * (rho x.2 / (x.2 : ℝ)))
            (fun a ha b hb hab => hinj ha hb hab)).symm
        _ ≤ ∑ x ∈ P ×ˢ D_sub, (2 / (x.1 : ℝ) ^ 2) * (rho x.2 / (x.2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
            (fun x _ _ => mul_nonneg (by positivity) (div_nonneg (rho_nonneg x.2) (Nat.cast_nonneg x.2)))
    have hq_sum_le : (∑ q0 ∈ P, (2 : ℝ) / (q0 : ℝ) ^ 2) ≤ 2 := by
      rw [show (∑ q0 ∈ P, (2 : ℝ) / (q0 : ℝ) ^ 2) = 2 * ∑ q0 ∈ P, (1 : ℝ) / (q0 : ℝ) ^ 2 by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring]
      have hsubP : P ⊆ Finset.Icc 2 (Nat.floor x) := fun p hp =>
        Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).two_le,
          Nat.le_of_mem_primesLE (Finset.mem_filter.mp hp).1⟩
      have h2 := le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsubP fun _ _ _ => by positivity)
        (sum_inv_sq_Icc_le (Nat.floor x))
      linarith only [h2]
    have hr2_le : ((r - 2 : ℕ) : ℝ) ≤ L2 := by
      have : ((r - 2 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 2
      linarith only [this, hr_le]
    have hshift_pow : (L2 + 17) ^ (r - 2) / (Nat.factorial (r - 2) : ℝ) ≤
        Real.exp 17 * ((r : ℝ) / L2) ^ 2 * (L2 ^ r / (Nat.factorial r : ℝ)) := by
      have h1 : (L2 + 17) ^ (r - 2) ≤ Real.exp 17 * L2 ^ (r - 2) := by
        have hpow := pow_le_pow_left₀ (by positivity)
          (by linarith [Real.add_one_le_exp (17 / L2)] : 1 + 17 / L2 ≤ Real.exp (17 / L2)) (r - 2)
        rw [← Real.exp_nat_mul] at hpow
        have hexp_le : ((r - 2 : ℕ) : ℝ) * (17 / L2) ≤ 17 := by
          calc ((r - 2 : ℕ) : ℝ) * (17 / L2) = (((r - 2 : ℕ) : ℝ) * 17) / L2 := by ring
            _ ≤ (L2 * 17) / L2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hr2_le (by norm_num)) hL2_pos.le
            _ = 17 := by field_simp [hL2_pos.ne']
        rw [show (L2 + 17) ^ (r - 2) = (1 + 17 / L2) ^ (r - 2) * L2 ^ (r - 2) by
          rw [← mul_pow]; congr 1; field_simp [hL2_pos.ne']]
        exact mul_le_mul_of_nonneg_right (le_trans hpow (Real.exp_le_exp.mpr hexp_le)) (pow_nonneg hL2_pos.le _)
      have hfac_mul : (Nat.factorial r : ℝ) ≤ (r : ℝ) ^ 2 * (Nat.factorial (r - 2) : ℝ) :=
        (div_le_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial (r - 2) : ℝ))).mp
          (factorial_div_le_pow_self hr_ge2)
      have hL2_split : L2 ^ r = L2 ^ (r - 2) * L2 ^ 2 := by rw [← pow_add, Nat.sub_add_cancel hr_ge2]
      calc (L2 + 17) ^ (r - 2) / (Nat.factorial (r - 2) : ℝ)
          ≤ (Real.exp 17 * L2 ^ (r - 2)) / (Nat.factorial (r - 2) : ℝ) :=
            div_le_div_of_nonneg_right h1 (by positivity)
        _ ≤ Real.exp 17 * ((r : ℝ) / L2) ^ 2 * (L2 ^ r / (Nat.factorial r : ℝ)) := by
            rw [hL2_split, div_pow, show Real.exp 17 * ((r : ℝ) ^ 2 / L2 ^ 2) *
                (L2 ^ (r - 2) * L2 ^ 2 / (Nat.factorial r : ℝ)) =
                (Real.exp 17 * L2 ^ (r - 2)) * ((r : ℝ) ^ 2 / (Nat.factorial r : ℝ)) by
                  field_simp [show (Nat.factorial r : ℝ) ≠ 0 by positivity,
                    show L2 ^ 2 ≠ 0 by positivity],
              div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
            exact hfac_mul
    calc
      ∑ d ∈ D_ns, rho d / (d : ℝ) ≤ 2 * ((L2 + 17) ^ (r - 2) / (Nat.factorial (r - 2) : ℝ)) :=
        le_trans hsplit_sum (mul_le_mul hq_sum_le (sum_odd_cardFactors_le hx N (r - 2) (by linarith only [hr2_le]))
          (Finset.sum_nonneg fun d' _ => div_nonneg (rho_nonneg d') (Nat.cast_nonneg d')) (by norm_num))
      _ ≤ 2 * (Real.exp 17 * ((r : ℝ) / L2) ^ 2 * (L2 ^ r / (Nat.factorial r : ℝ))) :=
          mul_le_mul_of_nonneg_left hshift_pow (by norm_num)
      _ = 2 * Real.exp 17 * ((r : ℝ) / L2) ^ 2 * (L2 ^ r / (Nat.factorial r : ℝ)) := by ring

private lemma pi2_sub_pi2b_eq_nsqf_card (j x : ℕ) :
    (pi2 j x : ℝ) - (pi2b j x : ℝ) =
      (((Finset.range (x + 1)).filter
        (fun p : ℕ => Nat.Prime p ∧ ¬ Squarefree (p + 2) ∧ ArithmeticFunction.cardFactors (p + 2) = j)).card : ℝ) := by
  set S_all : Finset ℕ := (Finset.range (x + 1)).filter
    (fun p : ℕ => Nat.Prime p ∧ ArithmeticFunction.cardFactors (p + 2) = j)
  set S_sqf : Finset ℕ := (Finset.range (x + 1)).filter
    (fun p : ℕ => Nat.Prime p ∧ Squarefree (p + 2) ∧ (p + 2).primeFactors.card = j)
  set S_nsqf : Finset ℕ := (Finset.range (x + 1)).filter
    (fun p : ℕ => Nat.Prime p ∧ ¬ Squarefree (p + 2) ∧ ArithmeticFunction.cardFactors (p + 2) = j)
  have hsqf_eq : S_sqf = S_all.filter (fun p => Squarefree (p + 2)) := by
    ext p; simp only [S_sqf, S_all, Finset.mem_filter]
    exact ⟨fun ⟨hR, hpr, hsq, hcard⟩ => ⟨⟨hR, hpr, (cardFactors_eq_primeFactors_card_of_sqf hsq).trans hcard⟩, hsq⟩,
      fun ⟨⟨hR, hpr, hcf⟩, hsq⟩ => ⟨hR, hpr, hsq, (cardFactors_eq_primeFactors_card_of_sqf hsq).symm.trans hcf⟩⟩
  have hnsqf_eq : S_nsqf = S_all.filter (fun p => ¬ Squarefree (p + 2)) := by
    ext p; simp only [S_nsqf, S_all, Finset.mem_filter]; tauto
  have hcard : S_all.card = S_sqf.card + S_nsqf.card := by
    rw [hsqf_eq, hnsqf_eq]
    exact (Finset.card_filter_add_card_filter_not (s := S_all) (p := fun p => Squarefree (p + 2))).symm
  change (S_all.card : ℝ) - (S_sqf.card : ℝ) = (S_nsqf.card : ℝ)
  have hcast : (S_all.card : ℝ) = (S_sqf.card : ℝ) + (S_nsqf.card : ℝ) := by exact_mod_cast hcard
  linarith only [hcast]

private lemma nsqf_maxPrime_sq_card_le {x j : ℕ} {L : ℝ} (hL_eq : L = Real.log (x : ℝ))
    (hL6000 : 6000 ≤ L) (hj_le : (j : ℝ) ≤ Real.log L) (hx16 : 16 ≤ x) :
    let S_C : Finset ℕ := ((Finset.range (x + 1)).filter
      (fun p : ℕ => Nat.Prime p ∧ ¬ Squarefree (p + 2) ∧ ArithmeticFunction.cardFactors (p + 2) = j)).filter
      (fun p : ℕ => ¬ ((p : ℝ) ≤ (x : ℝ) / L ^ 3 ∨ p ≤ 2) ∧ ((p + 2).primeFactors.sup id) ^ 2 ∣ (p + 2))
    (S_C.card : ℝ) ≤ 4 * (x : ℝ) / L ^ 4 := by
  intro S_C
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hL_pos : 0 < L := by linarith
  set L2 : ℝ := Real.log L
  have hL2_ge2 : 2 ≤ L2 := by
    have h1 : (Real.exp 1) ^ 2 ≤ (3 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 2
    rw [← Real.exp_nat_mul] at h1; norm_num at h1
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ L2 := Real.log_le_log (Real.exp_pos 2) (by linarith)
  have hq_gt_L4 : ∀ p ∈ S_C, L ^ 4 < (((p + 2).primeFactors.sup id : ℕ) : ℝ) := fun p hp => by
    rcases Finset.mem_filter.mp hp with ⟨hp_ns, hnotA, _⟩
    have hcf : ArithmeticFunction.cardFactors (p + 2) = j := (Finset.mem_filter.mp hp_ns).2.2.2
    have hpgt : (x : ℝ) / L ^ 3 < (p : ℝ) := not_le.mp fun h => hnotA (Or.inl h)
    by_contra hle; push Not at hle
    have h1 : ((p + 2 : ℕ) : ℝ) ≤ (L ^ 4) ^ j :=
      le_trans (by rw [← hcf]; exact_mod_cast le_maxPrime_pow_cardFactors (by omega))
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hle j)
    have h3 : (L ^ 4) ^ j ≤ Real.exp (4 * L2 ^ 2) := by
      calc (L ^ 4) ^ j = Real.exp ((j : ℝ) * (4 * L2)) := by
            rw [← pow_mul, ← Real.rpow_natCast, Real.rpow_def_of_pos hL_pos]; congr 1; push_cast; ring
        _ ≤ Real.exp (L2 * (4 * L2)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hj_le (by positivity))
        _ = Real.exp (4 * L2 ^ 2) := by congr 1; ring
    have h4 : L ^ 3 * Real.exp (4 * L2 ^ 2) ≤ (x : ℝ) := by
      have hL2_le : L2 ≤ 4 * L ^ (1 / 4 : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos (1 / 4 : ℝ))
        rw [Real.log_rpow hL_pos] at h; dsimp only [L2]; linarith
      have h14_12 : L ^ (1 / 4 : ℝ) ≤ L ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hL2_sq : L2 ^ 2 ≤ 16 * L ^ (1 / 2 : ℝ) := by
        calc L2 ^ 2 ≤ (4 * L ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (by linarith) hL2_le 2
          _ = 16 * (L ^ (1 / 4 : ℝ)) ^ 2 := by ring
          _ = 16 * L ^ (1 / 2 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
      have hsq : (L ^ (1 / 2 : ℝ)) ^ 2 = L := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
      have hL12_ge : (76 : ℝ) ≤ L ^ (1 / 2 : ℝ) :=
        le_of_sq_le_sq (by rw [hsq]; linarith only [hL6000]) (Real.rpow_nonneg hL_pos.le _)
      have hprod : L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) = L := by rw [← sq, hsq]
      calc L ^ 3 * Real.exp (4 * L2 ^ 2) = Real.exp (3 * L2 + 4 * L2 ^ 2) := by
            rw [Real.exp_add, show 3 * L2 = ((3 : ℕ) : ℝ) * L2 by norm_num,
              Real.exp_nat_mul, Real.exp_log hL_pos]
        _ ≤ Real.exp L := Real.exp_le_exp.mpr (by nlinarith only [hL2_le, h14_12, hL2_sq, hL12_ge, hprod])
        _ = (x : ℝ) := by rw [hL_eq, Real.exp_log hx_pos]
    have h6 : (x : ℝ) / L ^ 3 < Real.exp (4 * L2 ^ 2) := by
      have hcast : ((p + 2 : ℕ) : ℝ) = (p : ℝ) + 2 := by push_cast; rfl
      linarith only [hpgt, h1, h3, hcast]
    have h7 := (div_lt_iff₀ (pow_pos hL_pos 3)).mp h6
    linarith only [h4, h7]
  set M := Nat.floor (L ^ 4)
  have hM_ge1 : 1 ≤ M := Nat.le_floor (by push_cast; exact one_le_pow₀ (by linarith only [hL6000]))
  have hsub_C : S_C ⊆ (Finset.Icc (M + 1) (x + 2)).biUnion
      (fun q => (Finset.range (x + 1)).filter (fun p : ℕ => q ^ 2 ∣ p + 2)) := fun p hp => by
    have hpR := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    have hq_sq := (Finset.mem_filter.mp hp).2.2
    set q := (p + 2).primeFactors.sup id
    have hq_gt : L ^ 4 < (q : ℝ) := hq_gt_L4 p hp
    have hq_lo : M + 1 ≤ q := by
      have hMlt : M < q := by
        by_contra hle
        have h2 : (q : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show q ≤ M by omega)
        have h3 := Nat.floor_le (by positivity : 0 ≤ L ^ 4)
        linarith only [hq_gt, h2, h3]
      omega
    have hq_hi : q ≤ x + 2 := le_trans (le_trans (Nat.le_self_pow (by norm_num) q)
      (Nat.le_of_dvd (by omega) hq_sq)) (by have := Finset.mem_range.mp hpR; omega)
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_Icc.mpr ⟨hq_lo, hq_hi⟩, Finset.mem_filter.mpr ⟨hpR, hq_sq⟩⟩
  have hper_q : ∀ q ∈ Finset.Icc (M + 1) (x + 2),
      (((Finset.range (x + 1)).filter (fun p : ℕ => q ^ 2 ∣ p + 2)).card : ℝ) ≤
        ((x + 2 : ℕ) : ℝ) / (q : ℝ) ^ 2 := fun q hq => by
    have hq_pos : 0 < q := by have := (Finset.mem_Icc.mp hq).1; omega
    have hcard_q : ((Finset.range (x + 1)).filter (fun p : ℕ => q ^ 2 ∣ p + 2)).card ≤ (x + 2) / q ^ 2 := by
      have h1 := Finset.card_le_card_of_injOn (fun p => (p + 2) / q ^ 2)
        (s := (Finset.range (x + 1)).filter (fun p : ℕ => q ^ 2 ∣ p + 2))
        (t := Finset.Icc 1 ((x + 2) / q ^ 2))
        (fun p hp => by
          rcases Finset.mem_filter.mp hp with ⟨hpR, hdvd⟩
          have hmul := Nat.mul_div_cancel' hdvd
          have hne : (p + 2) / q ^ 2 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmul; omega
          exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr
            ⟨Nat.one_le_iff_ne_zero.mpr hne, Nat.div_le_div_right (by have := Finset.mem_range.mp hpR; omega)⟩))
        (fun p1 hp1 p2 hp2 heq => by
          have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hp1).2
          have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hp2).2
          dsimp only at heq; rw [heq] at h1; omega)
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h1; exact h1
    have hdiv_le : (((x + 2) / q ^ 2 : ℕ) : ℝ) ≤ ((x + 2 : ℕ) : ℝ) / (q : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self (x + 2) (q ^ 2)
    exact le_trans (by exact_mod_cast hcard_q) hdiv_le
  have hSC_bound : (S_C.card : ℝ) ≤ ((x + 2 : ℕ) : ℝ) / (M : ℝ) := by
    have h1 := le_trans (Finset.card_le_card hsub_C) Finset.card_biUnion_le
    calc
      (S_C.card : ℝ) ≤ ∑ q ∈ Finset.Icc (M + 1) (x + 2),
          (((Finset.range (x + 1)).filter (fun p : ℕ => q ^ 2 ∣ p + 2)).card : ℝ) := by
        rw [← Nat.cast_sum]; exact_mod_cast h1
      _ ≤ ((x + 2 : ℕ) : ℝ) * ∑ q ∈ Finset.Icc (M + 1) (x + 2), (1 : ℝ) / (q : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        exact le_trans (Finset.sum_le_sum hper_q) (Finset.sum_le_sum fun _ _ => by ring_nf; exact le_rfl)
      _ ≤ ((x + 2 : ℕ) : ℝ) * (1 / (M : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le M (x + 2) hM_ge1) (by positivity)
      _ = ((x + 2 : ℕ) : ℝ) / (M : ℝ) := by ring
  have hM_ge_half : L ^ 4 / 2 ≤ (M : ℝ) := by
    have hfl : L ^ 4 < (M : ℝ) + 1 := Nat.lt_floor_add_one (L ^ 4)
    have hL4 : (2 : ℝ) ≤ L ^ 4 := by
      have hL2 : (4 : ℝ) ≤ L ^ 2 := by nlinarith only [hL6000]
      nlinarith only [hL2]
    linarith only [hfl, hL4]
  have hx2_le : ((x + 2 : ℕ) : ℝ) ≤ 2 * (x : ℝ) := by
    have : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 2 ≤ x by omega)
    push_cast; linarith only [this]
  calc (S_C.card : ℝ) ≤ ((x + 2 : ℕ) : ℝ) / (M : ℝ) := hSC_bound
    _ ≤ (2 * (x : ℝ)) / (L ^ 4 / 2) := div_le_div₀ (by positivity) hx2_le (by positivity) hM_ge_half
    _ = 4 * (x : ℝ) / L ^ 4 := by ring

theorem pi2_sub_pi2b_bound
    (j : ℕ → ℕ)
    (hj_inf : ∀ M : ℕ, ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x → M ≤ j x)
    (hj_small : ∀ δ : ℝ, 0 < δ → ∃ X₁ : ℕ, ∀ x : ℕ, X₁ ≤ x →
      (j x : ℝ) ≤ δ * Real.log (Real.log (x : ℝ)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ X₂ : ℕ, ∀ x : ℕ, X₂ ≤ x →
      0 ≤ (pi2 (j x) x : ℝ) - (pi2b (j x) x : ℝ) ∧
      (pi2 (j x) x : ℝ) - (pi2b (j x) x : ℝ) ≤ (ε / 2) * H2 (j x) x := by
  obtain ⟨X0_sieve, hSieve⟩ := twoLinearSieve_shift2
  obtain ⟨K4, hK4_ge1, x0_wt, hWT⟩ := weightTail_rfun2
  have hC2_pos : 0 < C2 := C2_pos
  obtain ⟨u0_p, hu0_p2, hu0_p_bd⟩ := exists_u0_exp_decay (80 * K4 / ε)
  let δ_req : ℝ := min (1 / 2) (Real.sqrt (ε / (160 * u0_p ^ 2 * Real.exp 17)))
  have hδ_pos : 0 < δ_req := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨X_inf, hX_inf⟩ := hj_inf 2
  obtain ⟨X_sm, hX_sm⟩ := hj_small δ_req hδ_pos
  let Xlo : ℝ := max X0_sieve 4
  have hXlo4 : 4 ≤ Xlo := le_max_right _ _
  have hlogXlo_nn : 0 ≤ Real.log Xlo := Real.log_nonneg (by linarith)
  let L_req : ℝ := max (max (max 6000 (u0_p ^ 2)) (32 / (ε * C2))) ((4 * (Real.log Xlo + 3) + 1) ^ 2)
  let X2 : ℕ := max (max (max X_inf X_sm) (max 16 (Nat.ceil x0_wt + 1)))
    (Nat.ceil (Real.exp L_req) + 1)
  refine ⟨X2, fun x hx => ?_⟩
  have hx_inf : X_inf ≤ x := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hx
  have hx_sm : X_sm ≤ x := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hx
  have hx16 : 16 ≤ x := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hx
  have hx_wt : x0_wt ≤ (x : ℝ) := le_trans (Nat.le_ceil _) (by
    have := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hx
    exact_mod_cast (show Nat.ceil x0_wt ≤ x by omega))
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  set L : ℝ := Real.log (x : ℝ)
  set L2 : ℝ := Real.log L
  have hL_ge : L_req ≤ L := by
    have h1 : Real.exp L_req ≤ (x : ℝ) := le_trans (Nat.le_ceil _) (by
      have := le_trans (le_max_right _ _) hx
      exact_mod_cast (show Nat.ceil (Real.exp L_req) ≤ x by omega))
    calc L_req = Real.log (Real.exp L_req) := (Real.log_exp L_req).symm
      _ ≤ L := Real.log_le_log (Real.exp_pos L_req) h1
  have hL6000 : 6000 ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hL_ge
  have hL_pos : 0 < L := by linarith
  have hL2_ge2 : 2 ≤ L2 := by
    have h1 : (Real.exp 1) ^ 2 ≤ (3 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 2
    rw [← Real.exp_nat_mul] at h1; norm_num at h1
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ L2 := Real.log_le_log (Real.exp_pos 2) (by linarith)
  have hj2 : 2 ≤ j x := hX_inf x hx_inf
  have hj_le : (j x : ℝ) ≤ δ_req * L2 := hX_sm x hx_sm
  set r : ℕ := j x - 1
  have hr_le_δ : (r : ℝ) ≤ δ_req * L2 := le_trans (by exact_mod_cast Nat.sub_le (j x) 1) hj_le
  have hr_le_L2 : (r : ℝ) ≤ L2 := by have : δ_req ≤ 1 / 2 := min_le_left _ _; nlinarith only [this, hr_le_δ, hL2_ge2]
  have hj_le_L2 : (j x : ℝ) ≤ L2 := by have : δ_req ≤ 1 / 2 := min_le_left _ _; nlinarith only [this, hj_le, hL2_ge2]
  set T : ℝ := L2 ^ r / (Nat.factorial r : ℝ)
  have hT_ge1 : 1 ≤ T := T_ge_one_of_le (by linarith) hr_le_L2
  have hdiff_eq := pi2_sub_pi2b_eq_nsqf_card (j x) x
  set S_nsqf : Finset ℕ := (Finset.range (x + 1)).filter
    (fun p : ℕ => Nat.Prime p ∧ ¬ Squarefree (p + 2) ∧ ArithmeticFunction.cardFactors (p + 2) = j x)
  refine ⟨by rw [hdiff_eq]; exact Nat.cast_nonneg _, ?_⟩
  rw [hdiff_eq]
  set S_A : Finset ℕ := S_nsqf.filter (fun p : ℕ => (p : ℝ) ≤ (x : ℝ) / L ^ 3 ∨ p ≤ 2)
  set S_C : Finset ℕ := S_nsqf.filter (fun p : ℕ => ¬ ((p : ℝ) ≤ (x : ℝ) / L ^ 3 ∨ p ≤ 2) ∧
    ((p + 2).primeFactors.sup id) ^ 2 ∣ (p + 2))
  set S_D : Finset ℕ := S_nsqf.filter (fun p : ℕ => ¬ ((p : ℝ) ≤ (x : ℝ) / L ^ 3 ∨ p ≤ 2) ∧
    ¬ (((p + 2).primeFactors.sup id) ^ 2 ∣ (p + 2)))
  have hcard_part : (S_nsqf.card : ℝ) ≤ (S_A.card : ℝ) + (S_C.card : ℝ) + (S_D.card : ℝ) := by
    have hsub : S_nsqf ⊆ S_A ∪ (S_C ∪ S_D) := fun p hp => by
      by_cases h1 : (p : ℝ) ≤ (x : ℝ) / L ^ 3 ∨ p ≤ 2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1⟩)
      · by_cases h2 : ((p + 2).primeFactors.sup id) ^ 2 ∣ (p + 2)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1, h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h1, h2⟩))
    have h1 := le_trans (Finset.card_le_card hsub)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    have h1R : (S_nsqf.card : ℝ) ≤ (S_A.card : ℝ) + ((S_C.card : ℝ) + (S_D.card : ℝ)) := by exact_mod_cast h1
    linarith only [h1R]
  have hHx_eq : H2 (j x) x = 2 * C2 * ((x : ℝ) / L ^ 2) * T := by
    unfold H2; dsimp only [T, r, L, L2]; ring
  have h32_le : 32 / (ε * C2) ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL_ge
  have hSA_le : (S_A.card : ℝ) ≤ (ε / 8) * H2 (j x) x := by
    have hsubA : S_A ⊆ Finset.range (Nat.floor ((x : ℝ) / L ^ 3) + 3) := fun p hp => by
      rcases (Finset.mem_filter.mp hp).2 with hle | hp2
      · exact Finset.mem_range.mpr (by have := Nat.le_floor hle; omega)
      · exact Finset.mem_range.mpr (by omega)
    have hcardA : (S_A.card : ℝ) ≤ (x : ℝ) / L ^ 3 + 3 := by
      have h1 := le_trans (Finset.card_le_card hsubA) (by rw [Finset.card_range])
      have h1R : (S_A.card : ℝ) ≤ (Nat.floor ((x : ℝ) / L ^ 3) : ℝ) + 3 := by exact_mod_cast h1
      have hfl := Nat.floor_le (by positivity : 0 ≤ (x : ℝ) / L ^ 3)
      linarith only [h1R, hfl]
    have h3_le : (3 : ℝ) ≤ (x : ℝ) / L ^ 3 := by
      rw [le_div_iff₀ (pow_pos hL_pos 3)]
      have h1 : Real.exp (4 * L2) ≤ (x : ℝ) :=
        poly_log_le_self_of_large (by norm_num : (0 : ℝ) ≤ 4) hx_pos (by linarith only [hL6000])
      have h2 : 3 * L ^ 3 ≤ L ^ 4 := by
        calc 3 * L ^ 3 ≤ L * L ^ 3 := mul_le_mul_of_nonneg_right (by linarith only [hL6000]) (by positivity)
          _ = L ^ 4 := by ring
      have h3 : L ^ 4 = Real.exp (4 * L2) := by
        rw [show 4 * L2 = ((4 : ℕ) : ℝ) * L2 by norm_num, Real.exp_nat_mul, Real.exp_log hL_pos]
      linarith only [h1, h2, h3]
    have hL_inv : 2 / L ≤ (ε / 8) * (2 * C2) := by
      rw [div_le_iff₀ hL_pos]
      have h1 := (div_le_iff₀ (by positivity : 0 < ε * C2)).mp h32_le
      linarith only [h1]
    rw [hHx_eq]
    calc (S_A.card : ℝ) ≤ (2 / L) * ((x : ℝ) / L ^ 2) := by
          have h2 : (S_A.card : ℝ) ≤ 2 * ((x : ℝ) / L ^ 3) := by linarith only [hcardA, h3_le]
          linarith only [h2, show 2 * ((x : ℝ) / L ^ 3) = (2 / L) * ((x : ℝ) / L ^ 2) by ring]
      _ ≤ ((ε / 8) * (2 * C2)) * ((x : ℝ) / L ^ 2) := mul_le_mul_of_nonneg_right hL_inv (by positivity)
      _ ≤ ((ε / 8) * (2 * C2) * ((x : ℝ) / L ^ 2)) * T := by
          simpa [mul_one] using mul_le_mul_of_nonneg_left hT_ge1 (by positivity)
      _ = (ε / 8) * (2 * C2 * ((x : ℝ) / L ^ 2) * T) := by ring
  have hSC_le : (S_C.card : ℝ) ≤ (ε / 8) * H2 (j x) x := by
    have hSC_4 : (S_C.card : ℝ) ≤ 4 * (x : ℝ) / L ^ 4 :=
      nsqf_maxPrime_sq_card_le rfl hL6000 hj_le_L2 hx16
    have h4_div : 4 / L ^ 2 ≤ (ε / 8) * (2 * C2) := by
      have h1 : 4 / L ^ 2 ≤ 4 / L := div_le_div_of_nonneg_left (by norm_num) hL_pos (by nlinarith only [hL6000])
      have h2 : 4 / L ≤ (ε / 8) * (2 * C2) := by
        rw [div_le_iff₀ hL_pos]
        have h3 := (div_le_iff₀ (by positivity : 0 < ε * C2)).mp h32_le
        linarith only [h3]
      exact le_trans h1 h2
    rw [hHx_eq]
    calc (S_C.card : ℝ) ≤ (4 / L ^ 2) * ((x : ℝ) / L ^ 2) := by
          linarith only [hSC_4, show 4 * (x : ℝ) / L ^ 4 = (4 / L ^ 2) * ((x : ℝ) / L ^ 2) by ring]
      _ ≤ ((ε / 8) * (2 * C2)) * ((x : ℝ) / L ^ 2) := mul_le_mul_of_nonneg_right h4_div (by positivity)
      _ ≤ ((ε / 8) * (2 * C2) * ((x : ℝ) / L ^ 2)) * T := by
          simpa [mul_one] using mul_le_mul_of_nonneg_left hT_ge1 (by positivity)
      _ = (ε / 8) * (2 * C2 * ((x : ℝ) / L ^ 2) * T) := by ring
  have hSD_le : (S_D.card : ℝ) ≤ (ε / 4) * H2 (j x) x := by
    set X1 : ℝ := ((x + 2 : ℕ) : ℝ)
    have hX1_lo : (x : ℝ) ^ (1 / 2 : ℝ) ≤ X1 := by
      have h1 : (x : ℝ) ^ (1 / 2 : ℝ) ≤ (x : ℝ) := by
        calc (x : ℝ) ^ (1 / 2 : ℝ) ≤ (x : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ x by omega)) (by norm_num)
          _ = (x : ℝ) := Real.rpow_one _
      dsimp only [X1]; push_cast; linarith only [h1]
    have hX1_hi : X1 ≤ 3 * (x : ℝ) := by
      have : (16 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx16
      dsimp only [X1]; push_cast; linarith only [this]
    have hpoly_x := poly_log_le_self_of_large (by linarith : 0 ≤ Real.log Xlo + 3) hx_pos
      (le_trans (le_max_right _ _) hL_ge)
    have hXlo_le_X1 : Xlo ≤ X1 := by
      have h1 : Real.exp (Real.log Xlo * 1) ≤ Real.exp ((Real.log Xlo + 3) * L2) :=
        Real.exp_le_exp.mpr (by nlinarith only [hlogXlo_nn, hL2_ge2])
      rw [mul_one, Real.exp_log (by linarith : 0 < Xlo)] at h1
      dsimp only [X1]; push_cast; linarith only [h1, hpoly_x]
    have hq_ge_Xlo : ∀ p ∈ S_D, Xlo ≤ (((p + 2).primeFactors.sup id : ℕ) : ℝ) := fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨hp_ns, hnotA, _⟩
      have hcf := (Finset.mem_filter.mp hp_ns).2.2.2
      have hpgt : (x : ℝ) / L ^ 3 < (p : ℝ) := not_le.mp fun h => hnotA (Or.inl h)
      by_contra hlt; push Not at hlt
      have h1 : ((p + 2 : ℕ) : ℝ) ≤ Xlo ^ (j x) :=
        le_trans (by rw [← hcf]; exact_mod_cast le_maxPrime_pow_cardFactors (by omega))
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hlt.le (j x))
      have h3 : L ^ 3 * Xlo ^ (j x) ≤ Real.exp ((Real.log Xlo + 3) * L2) := by
        have hXlo_pow : Xlo ^ (j x) ≤ Real.exp (Real.log Xlo * L2) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith : 0 < Xlo)]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hj_le_L2 hlogXlo_nn)
        have hL3_exp : L ^ 3 = Real.exp (((3 : ℕ) : ℝ) * L2) := by
          rw [Real.exp_nat_mul, Real.exp_log hL_pos]
        calc L ^ 3 * Xlo ^ (j x) ≤ L ^ 3 * Real.exp (Real.log Xlo * L2) :=
              mul_le_mul_of_nonneg_left hXlo_pow (by positivity)
          _ = Real.exp (((3 : ℕ) : ℝ) * L2) * Real.exp (Real.log Xlo * L2) := by rw [hL3_exp]
          _ = Real.exp ((Real.log Xlo + 3) * L2) := by rw [← Real.exp_add]; congr 1; push_cast; ring
      have h5 : (x : ℝ) < L ^ 3 * ((p + 2 : ℕ) : ℝ) := by
        have hcast : ((p + 2 : ℕ) : ℝ) = (p : ℝ) + 2 := by push_cast; rfl
        exact (div_lt_iff₀' (pow_pos hL_pos 3)).mp (by linarith only [hpgt, hcast])
      have h7 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ L ^ 3)
      linarith only [h5, h7, h3, hpoly_x]
    have hred := prime_filter_le_Yl (le_max_left X0_sieve 4) hXlo4 hXlo_le_X1 hSieve
      hj2 (fun d => ¬ Squarefree d) S_D (fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨hp_ns, hnotA, hnq2⟩
        rcases Finset.mem_filter.mp hp_ns with ⟨hpR, hpr, hnsq, hcf⟩
        have hp_gt2 : 2 < p := by have : ¬ p ≤ 2 := fun h => hnotA (Or.inr h); omega
        obtain ⟨hq_pr, _, hdq, _, _, _, _⟩ := maxPrime_factor_props hj2 hcf
        have hd_nsq : ¬ Squarefree ((p + 2) / ((p + 2).primeFactors.sup id)) := fun hd_sq => by
          apply hnsq
          have hq_ndvd : ¬ ((p + 2).primeFactors.sup id) ∣ ((p + 2) / ((p + 2).primeFactors.sup id)) :=
            fun hqd => hnq2 (by
              have h1 : ((p + 2).primeFactors.sup id) * ((p + 2).primeFactors.sup id) ∣
                  ((p + 2) / ((p + 2).primeFactors.sup id)) * ((p + 2).primeFactors.sup id) :=
                mul_dvd_mul_right hqd ((p + 2).primeFactors.sup id)
              rwa [← sq, hdq] at h1)
          rw [← hdq]
          exact (Nat.squarefree_mul (hq_pr.coprime_iff_not_dvd.mpr hq_ndvd).symm).mpr ⟨hd_sq, hq_pr.squarefree⟩
        exact ⟨hpr, hp_gt2, by dsimp only [X1]; exact_mod_cast (show p + 2 ≤ x + 2 by
          have := Finset.mem_range.mp hpR; omega), hcf, hd_nsq, hq_ge_Xlo p hp⟩)
    have hu0_le_sqrtL : u0_p ≤ L ^ (1 / 2 : ℝ) := by
      have hsq : (L ^ (1 / 2 : ℝ)) ^ 2 = L := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
      have h1 : u0_p ^ 2 ≤ (L ^ (1 / 2 : ℝ)) ^ 2 := by
        rw [hsq]
        exact le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hL_ge
      exact le_of_sq_le_sq h1 (Real.rpow_nonneg hL_pos.le _)
    have hWT_raw := hWT (x : ℝ) hx_wt r hr_le_L2 X1 u0_p hX1_lo hX1_hi hu0_p2 hu0_le_sqrtL
      (fun d => ¬ Squarefree d) 2 (Or.inr rfl)
    have hMx_bd := mx_not_squarefree_bound (by exact_mod_cast hx16 : (16 : ℝ) ≤ (x : ℝ)) hr_le_L2
    have hpart1 : 10 * (u0_p ^ 2 * (2 * Real.exp 17 * ((r : ℝ) / L2) ^ 2)) ≤ ε / 8 := by
      have hratio : (r : ℝ) / L2 ≤ δ_req := (div_le_iff₀ (by linarith)).mpr hr_le_δ
      have hδ_sq : δ_req ^ 2 ≤ ε / (160 * u0_p ^ 2 * Real.exp 17) := by
        have h1 := pow_le_pow_left₀ hδ_pos.le (min_le_right _ _) 2
        rwa [Real.sq_sqrt (by positivity)] at h1
      calc 10 * (u0_p ^ 2 * (2 * Real.exp 17 * ((r : ℝ) / L2) ^ 2))
          = (20 * u0_p ^ 2 * Real.exp 17) * ((r : ℝ) / L2) ^ 2 := by ring
        _ ≤ (20 * u0_p ^ 2 * Real.exp 17) * (ε / (160 * u0_p ^ 2 * Real.exp 17)) :=
            mul_le_mul_of_nonneg_left (le_trans (pow_le_pow_left₀ (by positivity) hratio 2) hδ_sq) (by positivity)
        _ = ε / 8 := by field_simp [show u0_p ^ 2 * Real.exp 17 ≠ 0 by positivity]; ring
    have hpart2 : 10 * (K4 * u0_p ^ 2 * Real.exp (-u0_p)) ≤ ε / 8 := by
      have h1 := hu0_p_bd
      rw [show (80 * K4 / ε) * u0_p ^ 2 * Real.exp (-u0_p) =
        (8 / ε) * (10 * (K4 * u0_p ^ 2 * Real.exp (-u0_p))) by ring] at h1
      have h3 := (le_div_iff₀' (by positivity : 0 < 8 / ε)).mpr h1
      have heq : 1 / (8 / ε) = ε / 8 := by field_simp [hε.ne']
      linarith only [h3, heq]
    have hX1_div : X1 / (Real.log X1) ^ 2 ≤ 2 * (x : ℝ) / L ^ 2 := by
      have hlogX1 : L ≤ Real.log X1 := Real.log_le_log hx_pos (by dsimp only [X1]; push_cast; linarith)
      have hx2 : X1 ≤ 2 * (x : ℝ) := by
        have : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 2 ≤ x by omega)
        dsimp only [X1]; push_cast; linarith only [this]
      exact le_trans (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hL_pos)
        (pow_le_pow_left₀ hL_pos.le hlogX1 2)) (div_le_div_of_nonneg_right hx2 (sq_nonneg L))
    have hYl_comb :
        (∑ d ∈ Finset.range (Nat.floor X1 + 1),
          if 1 ≤ d ∧ ¬ Squarefree d ∧ ArithmeticFunction.cardFactors d = r ∧
              (d : ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) ≤ X1 ∧
              1 ≤ Real.log X1 / Real.log (X1 / (d : ℝ))
            then rfun2 d * (Real.log X1 / Real.log (X1 / (d : ℝ))) ^ 2 / (d : ℝ) else 0) ≤
          (u0_p ^ 2 * (2 * Real.exp 17 * ((r : ℝ) / L2) ^ 2) + K4 * u0_p ^ 2 * Real.exp (-u0_p)) * T := by
      have hWT_raw' :
          (∑ d ∈ Finset.range (Nat.floor X1 + 1),
            if 1 ≤ d ∧ ¬ Squarefree d ∧ ArithmeticFunction.cardFactors d = r ∧
                (d : ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) ≤ X1 ∧
                1 ≤ Real.log X1 / Real.log (X1 / (d : ℝ))
              then rfun2 d * (Real.log X1 / Real.log (X1 / (d : ℝ))) ^ 2 / (d : ℝ) else 0) ≤
            u0_p ^ 2 *
              (∑ d ∈ Finset.range (Nat.floor ((x : ℝ) ^ (r : ℝ)) + 1),
                if 1 ≤ d ∧ ¬ Squarefree d ∧ ArithmeticFunction.cardFactors d = r ∧
                    (∀ p ∈ d.primeFactors, (p : ℝ) ≤ (x : ℝ))
                  then rfun2 d / (d : ℝ) else 0) +
            K4 * u0_p ^ 2 * Real.exp (-u0_p) * T := by
        convert hWT_raw using 1
        · exact Finset.sum_congr rfl fun _ _ => by congr 1
        · congr 2; exact Finset.sum_congr rfl fun _ _ => by congr 1
      have hmul := mul_le_mul_of_nonneg_left hMx_bd (sq_nonneg u0_p)
      have hL2_eq : Real.log (Real.log (x : ℝ)) = L2 := rfl
      have hT_eq : L2 ^ r / (Nat.factorial r : ℝ) = T := rfl
      rw [hL2_eq, hT_eq] at hmul
      have heq : u0_p ^ 2 * (2 * Real.exp 17 * ((r : ℝ) / L2) ^ 2 * T) +
          K4 * u0_p ^ 2 * Real.exp (-u0_p) * T =
        (u0_p ^ 2 * (2 * Real.exp 17 * ((r : ℝ) / L2) ^ 2) + K4 * u0_p ^ 2 * Real.exp (-u0_p)) * T := by ring
      linarith only [hWT_raw', hmul, heq]
    rw [hHx_eq]
    calc (S_D.card : ℝ)
        ≤ 10 * C2 * (2 * (x : ℝ) / L ^ 2) *
            ((u0_p ^ 2 * (2 * Real.exp 17 * ((r : ℝ) / L2) ^ 2) + K4 * u0_p ^ 2 * Real.exp (-u0_p)) * T) :=
          le_trans (le_trans hred (mul_le_mul_of_nonneg_left
            (by convert hYl_comb using 1; exact Finset.sum_congr rfl fun _ _ => by congr 1) (by positivity)))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX1_div (by positivity)) (by positivity))
      _ = (10 * (u0_p ^ 2 * (2 * Real.exp 17 * ((r : ℝ) / L2) ^ 2)) +
            10 * (K4 * u0_p ^ 2 * Real.exp (-u0_p))) * (2 * C2 * ((x : ℝ) / L ^ 2) * T) := by ring
      _ ≤ (ε / 8 + ε / 8) * (2 * C2 * ((x : ℝ) / L ^ 2) * T) :=
          mul_le_mul_of_nonneg_right (by linarith only [hpart1, hpart2]) (by positivity)
      _ = (ε / 4) * (2 * C2 * ((x : ℝ) / L ^ 2) * T) := by ring
  linarith only [hcard_part, hSA_le, hSC_le, hSD_le]

end

end KcOmegaShift2SatheLimit
