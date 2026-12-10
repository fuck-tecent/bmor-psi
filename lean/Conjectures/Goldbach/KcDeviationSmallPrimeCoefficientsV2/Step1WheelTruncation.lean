import Mathlib
import Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2.WheelSingular

namespace KcDeviationSpcV2

open scoped BigOperators
open Finset KcDev.SingularWheel

noncomputable section

set_option maxHeartbeats 800000 in
/-- Selberg upper bound for coprime integers in `[1, M]`:
for `3 ≤ N`, `1 ≤ K ≤ √N`, `1 ≤ M` with `N^3 ≤ M^4`,
`#{m ∈ [1, M] : gcd(m, K) = 1} ≤ 2^21 * M / (K / φ(K))`. -/
theorem card_Icc_coprime_le {N : ℝ} {K M : ℕ} (hN : 3 ≤ N)
    (hK1 : 1 ≤ K) (hK_le : (K : ℝ) ≤ Real.sqrt N) (hM1 : 1 ≤ M)
    (hM_ge : N ^ 3 ≤ (M : ℝ) ^ 4) :
    (((Finset.Icc 1 M).filter (fun m => Nat.Coprime m K)).card : ℝ) ≤
      (2 : ℝ) ^ 21 * (M : ℝ) / ((K : ℝ) / (K.totient : ℝ)) := by
  have hN0 : 0 < N := by linarith
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
  have hKtot0 : (0 : ℝ) < K.totient := by exact_mod_cast Nat.totient_pos.mpr hK1
  have hrat_pos : 0 < (K : ℝ) / (K.totient : ℝ) := div_pos hK0 hKtot0
  by_cases hNsmall : N < (2 : ℝ) ^ 40
  · -- Small N: K ≤ √N < 2^20, so K / φ(K) ≤ K < 2^20
    have hK_lt : (K : ℝ) < (2 : ℝ) ^ 20 := by
      have hsq : Real.sqrt N < (2 : ℝ) ^ 20 := by
        calc Real.sqrt N < Real.sqrt (((2 : ℝ) ^ 20) ^ 2) :=
              Real.sqrt_lt_sqrt hN0.le (by linarith [show ((2 : ℝ) ^ 20) ^ 2 = (2 : ℝ) ^ 40 by norm_num])
          _ = (2 : ℝ) ^ 20 := Real.sqrt_sq (by positivity)
      linarith
    have hrat_le : (K : ℝ) / (K.totient : ℝ) ≤ (2 : ℝ) ^ 20 := by
      have h1 : (1 : ℝ) ≤ (K.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hK1
      calc (K : ℝ) / (K.totient : ℝ) ≤ (K : ℝ) / 1 := div_le_div_of_nonneg_left hK0.le zero_lt_one h1
        _ = (K : ℝ) := div_one _
        _ ≤ (2 : ℝ) ^ 20 := hK_lt.le
    have hcard_le : (((Finset.Icc 1 M).filter (fun m => Nat.Coprime m K)).card : ℝ) ≤ (M : ℝ) := by
      have h := Finset.card_filter_le (Finset.Icc 1 M) (fun m => Nat.Coprime m K)
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h
      exact_mod_cast h
    rw [le_div_iff₀ hrat_pos]
    have h1 := mul_le_mul_of_nonneg_left hrat_le (Nat.cast_nonneg (α := ℝ) M)
    have h2 : (((Finset.Icc 1 M).filter (fun m => Nat.Coprime m K)).card : ℝ) *
        ((K : ℝ) / (K.totient : ℝ)) ≤ (M : ℝ) * ((K : ℝ) / (K.totient : ℝ)) :=
      mul_le_mul_of_nonneg_right hcard_le hrat_pos.le
    linarith [show (2 : ℝ) ^ 21 * (M : ℝ) = 2 * ((M : ℝ) * (2 : ℝ) ^ 20) by ring,
      show (0 : ℝ) ≤ (M : ℝ) * (2 : ℝ) ^ 20 by positivity]
  · push Not at hNsmall
    -- Large N ≥ 2^40: y = ⌊N^{1/32}⌋ ≥ 2, z = y^8
    set r32 : ℝ := sqrt5 N
    have hr32_pos : 0 < r32 := by
      unfold r32 sqrt5 sqrt4; positivity
    have hr32_ge2 : (2 : ℝ) ≤ r32 := by
      have hpow : (2 : ℝ) ^ 32 ≤ r32 ^ 32 := by
        rw [sqrt5_pow_32 hN0.le]
        have : (2 : ℝ) ^ 32 ≤ (2 : ℝ) ^ 40 := by norm_num
        linarith
      by_contra hlt; push Not at hlt
      have : r32 ^ 32 < (2 : ℝ) ^ 32 := pow_lt_pow_left₀ hlt hr32_pos.le (by norm_num)
      linarith
    set y : ℕ := Nat.floor r32
    have hy2 : 2 ≤ y := Nat.le_floor hr32_ge2
    have hy_le : (y : ℝ) ≤ r32 := Nat.floor_le hr32_pos.le
    have hr32_lt : r32 < (y : ℝ) + 1 := Nat.lt_floor_add_one r32
    set Q : ℕ := ∏ p ∈ K.primeFactors.filter (fun p => p ≤ y), p
    have hQ_sq : Squarefree Q := by
      have hpr : ∀ p ∈ K.primeFactors.filter (fun p => p ≤ y), Nat.Prime p :=
        fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hpp
      have hQpos : 0 < Q := Finset.prod_pos fun q hq => (hpr q hq).pos
      have hmem : p ∈ Q.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, (dvd_mul_left p p).trans hpp, hQpos.ne'⟩
      rw [Nat.primeFactors_prod hpr] at hmem
      have hsplit : p * ∏ q ∈ (K.primeFactors.filter (fun q => q ≤ y)).erase p, q = Q :=
        Finset.mul_prod_erase _ (fun q => q) hmem
      rw [← hsplit] at hpp
      have hdvd_rest : p ∣ ∏ q ∈ (K.primeFactors.filter (fun q => q ≤ y)).erase p, q :=
        (Nat.mul_dvd_mul_iff_left hp.pos).mp (by simpa [mul_comm] using hpp)
      have hcop : Nat.Coprime p (∏ q ∈ (K.primeFactors.filter (fun q => q ≤ y)).erase p, q) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        obtain ⟨hne, hqt⟩ := Finset.mem_erase.mp hq
        exact (Nat.coprime_primes hp (hpr q hqt)).mpr (Ne.symm hne)
      exact hp.ne_one (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hdvd_rest))
    have hQ_pos : 0 < Q := Nat.pos_of_ne_zero hQ_sq.ne_zero
    have hQ_dvd_K : Q ∣ K :=
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
        (Nat.prod_primeFactors_dvd K)
    -- Bound K/φ(K) ≤ 2^15 * (Q/φ(Q))
    have hK_vs_Q : (K : ℝ) / (K.totient : ℝ) ≤ (2 : ℝ) ^ 15 * ((Q : ℝ) / (Q.totient : ℝ)) := by
      rw [nat_div_totient_eq_prod hK1, nat_div_totient_eq_prod hQ_pos]
      have hQpf : Q.primeFactors = K.primeFactors.filter (fun p => p ≤ y) :=
        Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      rw [hQpf]
      have hsplit : K.primeFactors =
          K.primeFactors.filter (fun p => p ≤ y) ∪ K.primeFactors.filter (fun p => y < p) := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter]; constructor
        · intro hp; by_cases h : p ≤ y
          · left; exact ⟨hp, h⟩
          · right; exact ⟨hp, by omega⟩
        · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      have hdisj : Disjoint (K.primeFactors.filter (fun p => p ≤ y))
          (K.primeFactors.filter (fun p => y < p)) := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        have h1 := (Finset.mem_filter.mp hp1).2
        have h2 := (Finset.mem_filter.mp hp2).2
        omega
      conv_lhs => rw [hsplit, Finset.prod_union hdisj, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun p hp => by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
        exact div_nonneg (by linarith) (by linarith))
      -- At most 15 primes > y divide K ≤ √N = r32^16
      have hcard15 : (K.primeFactors.filter (fun p => y < p)).card ≤ 15 := by
        by_contra hgt; push Not at hgt
        have h16 : 16 ≤ (K.primeFactors.filter (fun p => y < p)).card := hgt
        have hprod_gt : r32 ^ 16 < ((∏ p ∈ K.primeFactors.filter (fun p => y < p), p : ℕ) : ℝ) := by
          rw [Nat.cast_prod]
          have h1 : r32 ^ (K.primeFactors.filter (fun p => y < p)).card <
              ∏ p ∈ K.primeFactors.filter (fun p => y < p), (p : ℝ) := by
            rw [← Finset.prod_const]
            have hne : (K.primeFactors.filter (fun p => y < p)).Nonempty :=
              Finset.card_pos.mp (by omega)
            obtain ⟨p0, hp0⟩ := hne
            rw [← Finset.mul_prod_erase _ _ hp0, ← Finset.mul_prod_erase _ _ hp0]
            have hp0_lt : r32 < (p0 : ℝ) := by
              have hp_gt : (y : ℝ) + 1 ≤ (p0 : ℝ) := by
                exact_mod_cast (show y + 1 ≤ p0 by have := (Finset.mem_filter.mp hp0).2; omega)
              linarith
            have hrest_le : ∏ _x ∈ (K.primeFactors.filter (fun p => y < p)).erase p0, r32 ≤
                ∏ p ∈ (K.primeFactors.filter (fun p => y < p)).erase p0, (p : ℝ) := by
              refine Finset.prod_le_prod₀ (fun _ _ => hr32_pos.le) fun p hp => ?_
              have hp_gt : (y : ℝ) + 1 ≤ (p : ℝ) := by
                exact_mod_cast (show y + 1 ≤ p by
                  have := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2; omega)
              linarith
            have hrest_pos : 0 < ∏ p ∈ (K.primeFactors.filter (fun p => y < p)).erase p0, (p : ℝ) :=
              Finset.prod_pos fun p hp => by
                exact_mod_cast (Nat.prime_of_mem_primeFactors
                  (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).1).pos
            have hr_prod_pos : 0 < ∏ _x ∈ (K.primeFactors.filter (fun p => y < p)).erase p0, r32 :=
              Finset.prod_pos fun _ _ => hr32_pos
            have h1a := mul_lt_mul_of_pos_right hp0_lt hr_prod_pos
            have h1b := mul_le_mul_of_nonneg_left hrest_le (by linarith : (0 : ℝ) ≤ (p0 : ℝ))
            linarith
          have h2 : r32 ^ 16 ≤ r32 ^ (K.primeFactors.filter (fun p => y < p)).card :=
            pow_le_pow_right₀ (by linarith) h16
          linarith
        have hprod_le_K : ((∏ p ∈ K.primeFactors.filter (fun p => y < p), p : ℕ) : ℝ) ≤ (K : ℝ) := by
          exact_mod_cast Nat.le_of_dvd hK1
            ((Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
              (Nat.prod_primeFactors_dvd K))
        have hr32_16 : r32 ^ 16 = Real.sqrt N := by
          have hsq : (r32 ^ 16) ^ 2 = N := by
            rw [← pow_mul]; exact sqrt5_pow_32 hN0.le
          rw [← hsq, Real.sqrt_sq (by positivity)]
        linarith
      calc ∏ p ∈ K.primeFactors.filter (fun p => y < p), (p : ℝ) / ((p : ℝ) - 1)
          ≤ ∏ _p ∈ K.primeFactors.filter (fun p => y < p), (2 : ℝ) := by
            refine Finset.prod_le_prod₀ (fun p hp => by
              have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
                exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
              exact div_nonneg (by linarith) (by linarith)) fun p hp => ?_
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
              exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
            rw [div_le_iff₀ (by linarith)]; linarith
        _ = (2 : ℝ) ^ (K.primeFactors.filter (fun p => y < p)).card := Finset.prod_const _
        _ ≤ (2 : ℝ) ^ 15 := pow_le_pow_right₀ (by norm_num) hcard15
    -- Apply Selberg upper sieve to (Icc 1 M, id, Q, invDensity) at level z = y^8
    set z : ℕ := y ^ 8
    have hz1 : 1 ≤ z := Nat.one_le_pow _ _ (by omega)
    let s : BoundingSieve :=
      OAI.Problem337.PrimePairSieve.imageSieve (Finset.Icc 1 M) id Q hQ_sq
        invDensity invDensity_isMultiplicative
        (fun p hp _ => by simp [invDensity, hp.ne_zero, hp.pos])
        (fun p hp _ => by
          simp only [invDensity, ArithmeticFunction.coe_mk, hp.ne_zero, ↓reduceIte]
          exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
    have hs_sift : (((Finset.Icc 1 M).filter (fun m => Nat.Coprime m K)).card : ℝ) ≤ s.siftedSum := by
      have hsub : (Finset.Icc 1 M).filter (fun m => Nat.Coprime m K) ⊆
          (Finset.Icc 1 M).filter (fun m => Q.Coprime (id m)) := by
        intro m hm
        rw [Finset.mem_filter] at hm ⊢
        exact ⟨hm.1, (hm.2.coprime_dvd_right hQ_dvd_K).symm⟩
      have hs_eq : s.siftedSum = (((Finset.Icc 1 M).filter (fun m => Q.Coprime (id m))).card : ℝ) :=
        OAI.Problem337.PrimePairSieve.imageSieve_siftedSum _ _ _ _ _ _ _ _
      rw [hs_eq]
      exact_mod_cast Finset.card_le_card hsub
    have hs_mass : s.totalMass = (M : ℝ) := by
      simp [s, OAI.Problem337.PrimePairSieve.imageSieve, Nat.card_Icc]
    have hs_rem : ∀ d ∈ Q.divisors, |s.rem d| ≤ 1 := by
      intro d hd
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hd0 : d ≠ 0 := hd_pos.ne'
      have hrem_eq : s.rem d =
          ((((Finset.Icc 1 M).filter (fun m => d ∣ m)).card : ℝ) - (M : ℝ) / (d : ℝ)) := by
        dsimp only [s]
        rw [OAI.Problem337.PrimePairSieve.imageSieve_rem]
        simp [id_eq, Nat.card_Icc, invDensity, hd0, div_eq_mul_inv]
        ring
      rw [hrem_eq]
      have hcnt : ((Finset.Icc 1 M).filter (fun m => d ∣ m)).card = M / d := by
        have hI : Finset.Icc 1 M = Finset.Ioc 0 M := by ext x; simp; omega
        rw [hI]; exact Nat.Ioc_filter_dvd_card_eq_div M d
      rw [hcnt]
      have h1 : ((M / d : ℕ) : ℝ) ≤ (M : ℝ) / (d : ℝ) := Nat.cast_div_le
      have h2 : (M : ℝ) / (d : ℝ) - 1 < ((M / d : ℕ) : ℝ) := by
        have hdm := Nat.div_add_mod M d
        have hlt := Nat.mod_lt M hd_pos
        have hdR : (0 : ℝ) < d := by exact_mod_cast hd_pos
        have hMR : (M : ℝ) = (d : ℝ) * ((M / d : ℕ) : ℝ) + ((M % d : ℕ) : ℝ) := by exact_mod_cast hdm.symm
        have hmodR : ((M % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast hlt
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hdR]
        nlinarith
      rw [abs_le]; constructor <;> linarith
    have hs_err : s.errSum (BoundingSieve.lambdaSquared
        (OAI.Problem337.SelbergOptimal.optimalWeight s z)) ≤ (z : ℝ) ^ 2 := by
      have h1 := OAI.Problem337.SelbergError.errSum_lambdaSquared_le_sq s
        (OAI.Problem337.SelbergOptimal.optimalWeight s z) (fun _ => 1)
        (fun a ha b hb => by
          have hlcm : Nat.lcm a b ∈ Q.divisors := by
            rw [Nat.mem_divisors] at ha hb ⊢
            exact ⟨Nat.lcm_dvd ha.1 hb.1, hQ_sq.ne_zero⟩
          simpa using hs_rem (Nat.lcm a b) hlcm)
      refine h1.trans ?_
      have hsum_le : ∑ d ∈ Q.divisors, |OAI.Problem337.SelbergOptimal.optimalWeight s z d| * 1 ≤ (z : ℝ) := by
        have hterm (d : ℕ) (hd : d ∈ Q.divisors) :
            |OAI.Problem337.SelbergOptimal.optimalWeight s z d| * 1 ≤ if d ≤ z then (1 : ℝ) else 0 := by
          rw [mul_one]
          by_cases hdz : d ≤ z
          · rw [if_pos hdz]
            rw [OAI.Problem337.SelbergOptimal.optimalWeight_formula s z d (Nat.dvd_of_mem_divisors hd)]
            convert OAI.Problem337.SelbergOptimal.abs_normalized_complement_le_one s hz1 (Nat.dvd_of_mem_divisors hd) using 1
            unfold OAI.Problem337.SelbergOptimal.complementNormalizer
            congr 1; ring
          · rw [if_neg hdz, OAI.Problem337.SelbergOptimal.optimalWeight_eq_zero_of_lt s (by omega), abs_zero]
        calc ∑ d ∈ Q.divisors, |OAI.Problem337.SelbergOptimal.optimalWeight s z d| * 1
            ≤ ∑ d ∈ Q.divisors, if d ≤ z then (1 : ℝ) else 0 := Finset.sum_le_sum hterm
          _ = ((Q.divisors.filter (fun d => d ≤ z)).card : ℝ) := by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ (z : ℝ) := by
              have hsub : Q.divisors.filter (fun d => d ≤ z) ⊆ Finset.Icc 1 z := fun d hd => by
                rw [Finset.mem_filter] at hd
                exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd.1, hd.2⟩
              have hc := Finset.card_le_card hsub
              rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
              exact_mod_cast hc
      have hnn : 0 ≤ ∑ d ∈ Q.divisors, |OAI.Problem337.SelbergOptimal.optimalWeight s z d| * 1 :=
        Finset.sum_nonneg fun _ _ => by positivity
      exact pow_le_pow_left₀ hnn hsum_le 2
    -- Compute normalizer s z ≥ (1 / 2) * (Q / φ(Q))
    have hselb_eq : ∀ d ∈ Q.divisors, s.selbergTerms d = ((d.totient : ℝ))⁻¹ := by
      intro d hd
      rw [BoundingSieve.selbergTerms_apply]
      have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hdsq : Squarefree d := hQ_sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
      change invDensity d * ∏ p ∈ d.primeFactors, (1 - invDensity p)⁻¹ = ((d.totient : ℝ))⁻¹
      simp only [invDensity, ArithmeticFunction.coe_mk, hd0, ↓reduceIte]
      have hprod_p : ∏ p ∈ d.primeFactors, (1 - if p = 0 then (0 : ℝ) else ((p : ℝ))⁻¹)⁻¹ =
          (d : ℝ) / (d.totient : ℝ) := by
        rw [nat_div_totient_eq_prod hd_pos]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
        rw [if_neg hpr.ne_zero]
        field_simp [(show (p : ℝ) ≠ 0 by linarith), (show (p : ℝ) - 1 ≠ 0 by linarith)]
      rw [hprod_p]
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
      field_simp [hdR]
    have hnorm_ge : ((Q : ℝ) / (Q.totient : ℝ)) / 2 ≤ OAI.Problem337.SelbergOptimal.normalizer s z := by
      have hnorm_eq : OAI.Problem337.SelbergOptimal.normalizer s z =
          ∑ d ∈ Q.divisors, if d ≤ z then ((d.totient : ℝ))⁻¹ else 0 := by
        unfold OAI.Problem337.SelbergOptimal.normalizer
        refine Finset.sum_congr rfl fun d hd => ?_
        split_ifs
        · exact hselb_eq d hd
        · rfl
      rw [hnorm_eq]
      have hfull := sum_divisors_inv_totient hQ_sq
      have hsplit : (∑ d ∈ Q.divisors, ((d.totient : ℝ))⁻¹) =
          (∑ d ∈ Q.divisors, if d ≤ z then ((d.totient : ℝ))⁻¹ else 0) +
          (∑ d ∈ Q.divisors, if z < d then ((d.totient : ℝ))⁻¹ else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d _ => by
          by_cases h : d ≤ z
          · rw [if_pos h, if_neg (by omega), add_zero]
          · rw [if_neg h, if_pos (by omega), zero_add]
      -- Tail bound via log d ≥ log z = 8 * log y
      have hlogy_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
      have hlogz : Real.log (z : ℝ) = 8 * Real.log (y : ℝ) := by
        dsimp only [z]; rw [Nat.cast_pow, Real.log_pow]; ring
      have htail_le : (∑ d ∈ Q.divisors, if z < d then ((d.totient : ℝ))⁻¹ else 0) ≤
          ((Q : ℝ) / (Q.totient : ℝ)) / 2 := by
        have h1 : (8 * Real.log (y : ℝ)) * (∑ d ∈ Q.divisors, if z < d then ((d.totient : ℝ))⁻¹ else 0) ≤
            ∑ d ∈ Q.divisors, Real.log (d : ℝ) / (d.totient : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun d hd => ?_
          have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
          by_cases hzd : z < d
          · rw [if_pos hzd, ← hlogz, div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact Real.log_le_log (by exact_mod_cast hz1) (by exact_mod_cast hzd.le)
          · rw [if_neg hzd, mul_zero]
            exact div_nonneg (Real.log_nonneg (by exact_mod_cast hd_pos)) (Nat.cast_nonneg _)
        have h2 : ∑ d ∈ Q.divisors, Real.log (d : ℝ) / (d.totient : ℝ) ≤
            (∑ p ∈ Q.primeFactors, Real.log (p : ℝ) / ((p : ℝ) - 1)) *
              ((Q : ℝ) / (Q.totient : ℝ)) := by
          -- For squarefree d, log d = ∑_{p | d} log p
          have hlog_d (d : ℕ) (hd : d ∈ Q.divisors) :
              Real.log (d : ℝ) = ∑ p ∈ d.primeFactors, Real.log (p : ℝ) := by
            have hdsq : Squarefree d := hQ_sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
            conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hdsq]
            rw [Nat.cast_prod, Real.log_prod fun p hp => by
              exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero]
          have hexp : ∑ d ∈ Q.divisors, Real.log (d : ℝ) / (d.totient : ℝ) =
              ∑ p ∈ Q.primeFactors, ∑ d ∈ Q.divisors,
                if p ∣ d then Real.log (p : ℝ) / (d.totient : ℝ) else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d hd => ?_
            rw [hlog_d d hd, Finset.sum_div, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext p; simp only [Finset.mem_filter, Nat.mem_primeFactors]
            have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
            have hdQ : d ∣ Q := Nat.dvd_of_mem_divisors hd
            constructor
            · rintro ⟨hpr, hpd, _⟩
              exact ⟨⟨hpr, hpd.trans hdQ, hQ_sq.ne_zero⟩, hpd⟩
            · rintro ⟨⟨hpr, _, _⟩, hpd⟩
              exact ⟨hpr, hpd, hd_pos.ne'⟩
          rw [hexp, Finset.sum_mul]
          refine Finset.sum_le_sum fun p hp => ?_
          have hpr := Nat.prime_of_mem_primeFactors hp
          have hpQ := Nat.dvd_of_mem_primeFactors hp
          -- Bijection d = p * d' with d' | Q/p
          have hinner : ∑ d ∈ Q.divisors, (if p ∣ d then Real.log (p : ℝ) / (d.totient : ℝ) else 0) ≤
              (Real.log (p : ℝ) / ((p : ℝ) - 1)) * (∑ d' ∈ Q.divisors, ((d'.totient : ℝ))⁻¹) := by
            rw [← Finset.sum_filter, Finset.mul_sum]
            have hsub : (Q.divisors.filter (fun d => p ∣ d)).image (· / p) ⊆ Q.divisors := by
              intro d' hd'
              obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hd'
              rw [Finset.mem_filter] at hd
              exact Nat.mem_divisors.mpr ⟨(Nat.div_dvd_of_dvd hd.2).trans (Nat.dvd_of_mem_divisors hd.1),
                hQ_sq.ne_zero⟩
            have hinj : Set.InjOn (· / p) ((Q.divisors.filter (fun d => p ∣ d)) : Set ℕ) := by
              intro d1 hd1 d2 hd2 heq
              dsimp only at heq
              have h1 := (Finset.mem_filter.mp hd1).2
              have h2 := (Finset.mem_filter.mp hd2).2
              calc d1 = d1 / p * p := (Nat.div_mul_cancel h1).symm
                _ = d2 / p * p := by rw [heq]
                _ = d2 := Nat.div_mul_cancel h2
            calc ∑ d ∈ Q.divisors.filter (fun d => p ∣ d), Real.log (p : ℝ) / (d.totient : ℝ)
                = ∑ d ∈ Q.divisors.filter (fun d => p ∣ d),
                    Real.log (p : ℝ) / ((p : ℝ) - 1) * (((d / p).totient : ℝ))⁻¹ := by
                  refine Finset.sum_congr rfl fun d hd => ?_
                  have hpd := (Finset.mem_filter.mp hd).2
                  have hdsq : Squarefree d := hQ_sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)
                  have hcop : Nat.Coprime p (d / p) := by
                    refine hpr.coprime_iff_not_dvd.mpr fun hdiv => ?_
                    have hpp : p * p ∣ d := by
                      obtain ⟨k, hk⟩ := hdiv
                      refine ⟨k, ?_⟩
                      calc d = d / p * p := (Nat.div_mul_cancel hpd).symm
                        _ = (p * k) * p := by rw [hk]
                        _ = p * p * k := by ring
                    exact hpr.not_isUnit (hdsq p hpp)
                  have htot_eq : d.totient = (p - 1) * (d / p).totient := by
                    conv_lhs => rw [← Nat.mul_div_cancel' hpd]
                    rw [Nat.totient_mul hcop, Nat.totient_prime hpr]
                  rw [htot_eq, Nat.cast_mul, Nat.cast_sub hpr.one_le, Nat.cast_one,
                    div_eq_mul_inv, mul_inv]
                  ring
              _ = ∑ d' ∈ (Q.divisors.filter (fun d => p ∣ d)).image (· / p),
                    Real.log (p : ℝ) / ((p : ℝ) - 1) * ((d'.totient : ℝ))⁻¹ :=
                  (Finset.sum_image (f := fun d' => Real.log (p : ℝ) / ((p : ℝ) - 1) * ((d'.totient : ℝ))⁻¹)
                    hinj).symm
              _ ≤ ∑ d' ∈ Q.divisors, Real.log (p : ℝ) / ((p : ℝ) - 1) * ((d'.totient : ℝ))⁻¹ :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by
                    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
                    have hlog0 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
                    exact mul_nonneg (div_nonneg hlog0 (by linarith)) (by positivity)
          rwa [hfull] at hinner
        have h3 : ∑ p ∈ Q.primeFactors, Real.log (p : ℝ) / ((p : ℝ) - 1) ≤ 4 * Real.log (y : ℝ) := by
          have hQsub : Q.primeFactors ⊆ y.primesLE := by
            have hQpf : Q.primeFactors = K.primeFactors.filter (fun p => p ≤ y) :=
              Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
            rw [hQpf]
            intro p hp
            exact Nat.mem_primesLE.mpr ⟨(Finset.mem_filter.mp hp).2,
              Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1⟩
          calc ∑ p ∈ Q.primeFactors, Real.log (p : ℝ) / ((p : ℝ) - 1)
              ≤ ∑ p ∈ Q.primeFactors, (2 * (Real.log (p : ℝ) / (p : ℝ))) := by
                refine Finset.sum_le_sum fun p hp => ?_
                have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
                have hlog0 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
                rw [show 2 * (Real.log (p : ℝ) / (p : ℝ)) = (2 * Real.log (p : ℝ)) / (p : ℝ) by ring,
                  div_le_div_iff₀ (by linarith) (by linarith)]
                nlinarith
            _ ≤ ∑ p ∈ y.primesLE, (2 * (Real.log (p : ℝ) / (p : ℝ))) :=
                Finset.sum_le_sum_of_subset_of_nonneg hQsub fun p hp _ => by
                  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
                  have hlog0 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
                  positivity
            _ = 2 * ∑ p ∈ y.primesLE, Real.log (p : ℝ) / (p : ℝ) := (Finset.mul_sum ..).symm
            _ ≤ 2 * (2 * Real.log (y : ℝ)) := by
                gcongr; exact CentralSelberg.weighted_harmonic y (by omega)
            _ = 4 * Real.log (y : ℝ) := by ring
        have h4 : (8 * Real.log (y : ℝ)) * (∑ d ∈ Q.divisors, if z < d then ((d.totient : ℝ))⁻¹ else 0) ≤
            (4 * Real.log (y : ℝ)) * ((Q : ℝ) / (Q.totient : ℝ)) :=
          h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 (by positivity)))
        have h8pos : 0 < 8 * Real.log (y : ℝ) := by positivity
        nlinarith
      linarith
    -- Combine Selberg bound with hK_vs_Q and bound z^2 ≤ √N
    have hs_selb := OAI.Problem337.SelbergOptimal.siftedSum_le s hz1
    rw [hs_mass] at hs_selb
    have hmain_le : (M : ℝ) / OAI.Problem337.SelbergOptimal.normalizer s z ≤
        (2 : ℝ) ^ 16 * (M : ℝ) / ((K : ℝ) / (K.totient : ℝ)) := by
      have hQrat_pos : 0 < (Q : ℝ) / (Q.totient : ℝ) :=
        div_pos (by exact_mod_cast hQ_pos) (by exact_mod_cast Nat.totient_pos.mpr hQ_pos)
      calc (M : ℝ) / OAI.Problem337.SelbergOptimal.normalizer s z
          ≤ (M : ℝ) / (((Q : ℝ) / (Q.totient : ℝ)) / 2) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity) hnorm_ge
        _ = 2 * (M : ℝ) / ((Q : ℝ) / (Q.totient : ℝ)) := by ring
        _ ≤ 2 * (M : ℝ) / (((K : ℝ) / (K.totient : ℝ)) / (2 : ℝ) ^ 15) := by
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            rw [div_le_iff₀ (by positivity)]; linarith
        _ = (2 : ℝ) ^ 16 * (M : ℝ) / ((K : ℝ) / (K.totient : ℝ)) := by ring
    have hz2_le_sqrtN : (z : ℝ) ^ 2 ≤ Real.sqrt N := by
      have h1 : (z : ℝ) ^ 2 = (y : ℝ) ^ 16 := by dsimp only [z]; rw [Nat.cast_pow]; ring
      rw [h1]
      have h2 : (y : ℝ) ^ 16 ≤ r32 ^ 16 := pow_le_pow_left₀ (Nat.cast_nonneg y) hy_le 16
      have h3 : r32 ^ 16 = Real.sqrt N := by
        have hsq : (r32 ^ 16) ^ 2 = N := by rw [← pow_mul]; exact sqrt5_pow_32 hN0.le
        rw [← hsq, Real.sqrt_sq (by positivity)]
      linarith
    have hsqrtN_le : Real.sqrt N ≤ (2 : ℝ) ^ 18 * (M : ℝ) / ((K : ℝ) / (K.totient : ℝ)) := by
      -- Since N^3 ≤ M^4, √N / M ≤ N^{-1/4}, and (K/φ(K))^16 ≤ 2^256 * √N ≤ 2^256 * N, so K/φ(K) ≤ 2^16 * N^{1/16} ≤ 2^16 * N^{1/4}
      rw [le_div_iff₀ hrat_pos]
      have h16 := totient_ratio_pow_16_le hK1
      have hrat_le : (K : ℝ) / (K.totient : ℝ) ≤ (2 : ℝ) ^ 16 * sqrt2 N := by
        have hpow : ((K : ℝ) / (K.totient : ℝ)) ^ 16 ≤ ((2 : ℝ) ^ 16 * sqrt2 N) ^ 16 := by
          rw [mul_pow, show (sqrt2 N) ^ 16 = ((sqrt2 N) ^ 4) ^ 4 by ring, sqrt2_pow_four hN0.le]
          have hK_le_N4 : (K : ℝ) ≤ N ^ 4 := by
            have hsqN : Real.sqrt N ≤ N := by
              calc Real.sqrt N ≤ Real.sqrt (N ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
                _ = N := Real.sqrt_sq hN0.le
            have hN2 : N ≤ N ^ 2 := by nlinarith
            have hN4 : N ^ 2 ≤ N ^ 4 := by nlinarith [show N ^ 4 = (N ^ 2) ^ 2 by ring]
            linarith
          exact h16.trans (mul_le_mul_of_nonneg_left hK_le_N4 (by positivity))
        by_contra hgt; push Not at hgt
        have := pow_lt_pow_left₀ hgt (by unfold sqrt2; positivity) (by norm_num : 16 ≠ 0)
        linarith
      have hprod_pow : (Real.sqrt N * sqrt2 N) ^ 4 ≤ (M : ℝ) ^ 4 := by
        rw [mul_pow, sqrt2_pow_four hN0.le, show (Real.sqrt N) ^ 4 = ((Real.sqrt N) ^ 2) ^ 2 by ring,
          Real.sq_sqrt hN0.le]
        linarith [show N ^ 2 * N = N ^ 3 by ring]
      have hprod_le_M : Real.sqrt N * sqrt2 N ≤ (M : ℝ) := by
        by_contra hgt; push Not at hgt
        have := pow_lt_pow_left₀ hgt (Nat.cast_nonneg M) (by norm_num : 4 ≠ 0)
        linarith
      calc Real.sqrt N * ((K : ℝ) / (K.totient : ℝ))
          ≤ Real.sqrt N * ((2 : ℝ) ^ 16 * sqrt2 N) := mul_le_mul_of_nonneg_left hrat_le (Real.sqrt_nonneg N)
        _ = (2 : ℝ) ^ 16 * (Real.sqrt N * sqrt2 N) := by ring
        _ ≤ (2 : ℝ) ^ 16 * (M : ℝ) := mul_le_mul_of_nonneg_left hprod_le_M (by positivity)
        _ ≤ (2 : ℝ) ^ 18 * (M : ℝ) := by
            have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
            nlinarith [show (2 : ℝ) ^ 16 ≤ (2 : ℝ) ^ 18 by norm_num]
    have htot := hs_sift.trans (hs_selb.trans (add_le_add hmain_le (hs_err.trans (hz2_le_sqrtN.trans hsqrtN_le))))
    have hcoeff : (2 : ℝ) ^ 16 * (M : ℝ) / ((K : ℝ) / (K.totient : ℝ)) +
        (2 : ℝ) ^ 18 * (M : ℝ) / ((K : ℝ) / (K.totient : ℝ)) ≤
        (2 : ℝ) ^ 21 * (M : ℝ) / ((K : ℝ) / (K.totient : ℝ)) := by
      have hnn : 0 ≤ (M : ℝ) / ((K : ℝ) / (K.totient : ℝ)) := by positivity
      linarith [show (2 : ℝ) ^ 16 * (M : ℝ) / ((K : ℝ) / (K.totient : ℝ)) +
          (2 : ℝ) ^ 18 * (M : ℝ) / ((K : ℝ) / (K.totient : ℝ)) =
          ((2 : ℝ) ^ 16 + (2 : ℝ) ^ 18) * ((M : ℝ) / ((K : ℝ) / (K.totient : ℝ))) by ring,
        show (2 : ℝ) ^ 21 * (M : ℝ) / ((K : ℝ) / (K.totient : ℝ)) =
          (2 : ℝ) ^ 21 * ((M : ℝ) / ((K : ℝ) / (K.totient : ℝ))) by ring,
        show ((2 : ℝ) ^ 16 + (2 : ℝ) ^ 18 : ℝ) ≤ (2 : ℝ) ^ 21 by norm_num]
    exact htot.trans hcoeff

/-- Weighted count of integers `n ∈ [1, B]` divisible by `d` and coprime to `K`:
for `3 ≤ N`, `1 ≤ K ≤ √N`, `B = ⌊2 N⌋`, `1 ≤ d`, `gcd(d, K) = 1`:
- if `d^4 ≤ N`, at most `2^22 * (N / d) / (K / φ(K))`
- always at most `2 * N / d`. -/
private lemma card_Icc_dvd_coprime_le {N : ℝ} {K B d : ℕ} (hN : 3 ≤ N)
    (hK1 : 1 ≤ K) (hK_le : (K : ℝ) ≤ Real.sqrt N) (hB : (B : ℝ) ≤ 2 * N)
    (hd1 : 1 ≤ d) (hcop : Nat.Coprime d K) :
    (((Finset.Icc 1 B).filter (fun n => d ∣ n ∧ Nat.Coprime n K)).card : ℝ) ≤
      if (d : ℝ) ^ 4 ≤ N then (2 : ℝ) ^ 23 * (N / (d : ℝ)) / ((K : ℝ) / (K.totient : ℝ))
      else 2 * N / (d : ℝ) := by
  have hN0 : 0 < N := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hbij : ((Finset.Icc 1 B).filter (fun n => d ∣ n ∧ Nat.Coprime n K)).card =
      ((Finset.Icc 1 (B / d)).filter (fun m => Nat.Coprime m K)).card := by
    refine Finset.card_nbij' (· / d) (· * d) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      refine ⟨⟨Nat.div_pos (Nat.le_of_dvd hn.1.1 hn.2.1) hd1, Nat.div_le_div_right hn.1.2⟩, ?_⟩
      have heq : n / d * d = n := Nat.div_mul_cancel hn.2.1
      rw [← heq] at hn
      exact (Nat.coprime_mul_iff_left.mp hn.2.2).1
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      refine ⟨⟨Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega)),
        (Nat.mul_le_mul_right d hm.1.2).trans (Nat.div_mul_le_self B d)⟩,
        dvd_mul_left d m, hm.2.mul_left hcop⟩
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter] at hn
      exact Nat.div_mul_cancel hn.2.1
    · intro m _; exact Nat.mul_div_cancel m hd1
  rw [hbij]
  split_ifs with hd4
  · by_cases hM0 : B / d = 0
    · simp [hM0]; positivity
    · set M' : ℕ := Nat.floor (2 * N / (d : ℝ)) + 1
      have hM'1 : 1 ≤ M' := by omega
      have hBd_le_M' : B / d ≤ M' := by
        have h1 : ((B / d : ℕ) : ℝ) ≤ 2 * N / (d : ℝ) :=
          (Nat.cast_div_le).trans (div_le_div_of_nonneg_right hB hd0.le)
        have h2 : B / d ≤ Nat.floor (2 * N / (d : ℝ)) :=
          (Nat.le_floor_iff (by positivity)).mpr h1
        omega
      have hM'_ge : N ^ 3 ≤ (M' : ℝ) ^ 4 := by
        have hgt : 2 * N / (d : ℝ) ≤ (M' : ℝ) := by
          dsimp only [M']; push_cast; exact (Nat.lt_floor_add_one _).le
        have hNd : N / (d : ℝ) ≤ (M' : ℝ) := by
          linarith [show 2 * N / (d : ℝ) = 2 * (N / (d : ℝ)) by ring, show 0 ≤ N / (d : ℝ) by positivity]
        calc N ^ 3 = N ^ 4 / N := by field_simp [hN0.ne']
          _ ≤ N ^ 4 / ((d : ℝ) ^ 4) := div_le_div_of_nonneg_left (by positivity) (by positivity) hd4
          _ = (N / (d : ℝ)) ^ 4 := (div_pow N (d : ℝ) 4).symm
          _ ≤ (M' : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hNd 4
      have hsub : (Finset.Icc 1 (B / d)).filter (fun m => Nat.Coprime m K) ⊆
          (Finset.Icc 1 M').filter (fun m => Nat.Coprime m K) :=
        Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hBd_le_M')
      have hc := (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
        (card_Icc_coprime_le hN hK1 hK_le hM'1 hM'_ge)
      have hM'_le : (M' : ℝ) ≤ 4 * (N / (d : ℝ)) := by
        have hd_le_N : (d : ℝ) ≤ N := by
          have hN2 : N ≤ N ^ 2 := by nlinarith
          have hN4 : N ≤ N ^ 4 := by nlinarith [pow_nonneg hN0.le 2]
          have : (d : ℝ) ^ 4 ≤ N ^ 4 := hd4.trans hN4
          by_contra hgt; push Not at hgt
          have := pow_lt_pow_left₀ hgt hN0.le (by norm_num : 4 ≠ 0)
          linarith
        have h2Nd_ge : (1 : ℝ) ≤ 2 * N / (d : ℝ) := by
          rw [one_le_div hd0]; linarith
        have hfl : ((Nat.floor (2 * N / (d : ℝ)) : ℕ) : ℝ) ≤ 2 * N / (d : ℝ) :=
          Nat.floor_le (by positivity)
        dsimp only [M']; push_cast; linarith [show 4 * (N / (d : ℝ)) = 2 * (2 * N / (d : ℝ)) by ring]
      have hrat_pos : 0 < (K : ℝ) / (K.totient : ℝ) :=
        div_pos (by exact_mod_cast hK1) (by exact_mod_cast Nat.totient_pos.mpr hK1)
      calc (((Finset.Icc 1 (B / d)).filter (fun m => Nat.Coprime m K)).card : ℝ)
          ≤ (2 : ℝ) ^ 21 * (M' : ℝ) / ((K : ℝ) / (K.totient : ℝ)) := hc
        _ ≤ (2 : ℝ) ^ 21 * (4 * (N / (d : ℝ))) / ((K : ℝ) / (K.totient : ℝ)) := by gcongr
        _ = (2 : ℝ) ^ 23 * (N / (d : ℝ)) / ((K : ℝ) / (K.totient : ℝ)) := by ring
  · have hcard : ((Finset.Icc 1 (B / d)).filter (fun m => Nat.Coprime m K)).card ≤ B / d := by
      have h := Finset.card_filter_le (Finset.Icc 1 (B / d)) (fun m => Nat.Coprime m K)
      rwa [Nat.card_Icc, Nat.add_sub_cancel] at h
    calc (((Finset.Icc 1 (B / d)).filter (fun m => Nat.Coprime m K)).card : ℝ)
        ≤ ((B / d : ℕ) : ℝ) := by exact_mod_cast hcard
      _ ≤ (B : ℝ) / (d : ℝ) := Nat.cast_div_le
      _ ≤ 2 * N / (d : ℝ) := div_le_div_of_nonneg_right hB hd0.le

/-- Helper bound: `K / φ(K) * (log(3 N))^2 ≤ 2^28 * (N^{1/8})` (i.e., `≤ 2^28 * Real.sqrt (sqrt2 N)`). -/
private lemma u_mul_log_sq_le_eighth {N : ℝ} {K : ℕ} (hN : 3 ≤ N)
    (hK1 : 1 ≤ K) (hK_le : (K : ℝ) ≤ Real.sqrt N) :
    ((K : ℝ) / (K.totient : ℝ)) * (Real.log (3 * N)) ^ 2 ≤
      (2 : ℝ) ^ 28 * Real.sqrt (sqrt2 N) := by
  have hN0 : 0 < N := by linarith
  have hKrat : (K : ℝ) / (K.totient : ℝ) ≤ (2 : ℝ) ^ 16 * sqrt5 N := by
    have h16 := totient_ratio_pow_16_le hK1
    have hpow : ((K : ℝ) / (K.totient : ℝ)) ^ 16 ≤ ((2 : ℝ) ^ 16 * sqrt5 N) ^ 16 := by
      rw [mul_pow]
      have hr : (sqrt5 N) ^ 16 = Real.sqrt N := by
        have hsq : ((sqrt5 N) ^ 16) ^ 2 = N := by rw [← pow_mul]; exact sqrt5_pow_32 hN0.le
        conv_rhs => rw [← hsq]
        exact (Real.sqrt_sq (by unfold sqrt5 sqrt4; positivity)).symm
      rw [hr]
      exact h16.trans (mul_le_mul_of_nonneg_left hK_le (by positivity))
    by_contra hgt; push Not at hgt
    have := pow_lt_pow_left₀ hgt (by unfold sqrt5 sqrt4; positivity) (by norm_num : 16 ≠ 0)
    linarith
  have hlog : Real.log (3 * N) ≤ 64 * sqrt5 N := by
    have h32 := log_three_mul_pow_32_le hN
    have hpow : (Real.log (3 * N)) ^ 32 ≤ (64 * sqrt5 N) ^ 32 := by
      rw [mul_pow, sqrt5_pow_32 hN0.le]
      have h3 : (32 : ℝ) ^ 32 * 3 ≤ (64 : ℝ) ^ 32 := by
        have : (64 : ℝ) ^ 32 = (2 : ℝ) ^ 32 * (32 : ℝ) ^ 32 := by rw [← mul_pow]; norm_num
        rw [this]
        have : (3 : ℝ) ≤ (2 : ℝ) ^ 32 := by norm_num
        nlinarith [show (0 : ℝ) < (32 : ℝ) ^ 32 by positivity]
      nlinarith
    by_contra hgt; push Not at hgt
    have := pow_lt_pow_left₀ hgt (by unfold sqrt5 sqrt4; positivity) (by norm_num : 32 ≠ 0)
    linarith
  have hsq : (sqrt5 N) ^ 3 ≤ Real.sqrt (sqrt2 N) := by
    -- (sqrt5 N)^3 ≤ (sqrt5 N)^4 = Real.sqrt (sqrt2 N) since N ≥ 3 ⇒ sqrt5 N ≥ 1
    have hr1 : 1 ≤ sqrt5 N := by
      unfold sqrt5 sqrt4
      have : (1 : ℝ) ≤ N := by linarith
      exact Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr
        (Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr this))))
    have hr4 : (sqrt5 N) ^ 4 = Real.sqrt (sqrt2 N) := by
      have h1 : ((sqrt5 N) ^ 4) ^ 8 = N := by rw [← pow_mul]; exact sqrt5_pow_32 hN0.le
      have h2 : (Real.sqrt (sqrt2 N)) ^ 8 = N := by
        rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, Real.sq_sqrt (by unfold sqrt2; positivity),
          sqrt2_pow_four hN0.le]
      have hpos1 : 0 ≤ (sqrt5 N) ^ 4 := by unfold sqrt5 sqrt4; positivity
      have hpos2 : 0 ≤ Real.sqrt (sqrt2 N) := Real.sqrt_nonneg _
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := pow_lt_pow_left₀ hlt hpos1 (by norm_num : 8 ≠ 0); linarith
      · have := pow_lt_pow_left₀ hgt hpos2 (by norm_num : 8 ≠ 0); linarith
    rw [← hr4]
    have : (sqrt5 N) ^ 3 * 1 ≤ (sqrt5 N) ^ 3 * sqrt5 N :=
      mul_le_mul_of_nonneg_left hr1 (by unfold sqrt5 sqrt4; positivity)
    linarith [show (sqrt5 N) ^ 3 * sqrt5 N = (sqrt5 N) ^ 4 by ring]
  have hlog_nn : 0 ≤ Real.log (3 * N) := Real.log_nonneg (by linarith)
  have hlog_sq : (Real.log (3 * N)) ^ 2 ≤ (64 * sqrt5 N) ^ 2 :=
    pow_le_pow_left₀ hlog_nn hlog 2
  calc ((K : ℝ) / (K.totient : ℝ)) * (Real.log (3 * N)) ^ 2
      ≤ ((2 : ℝ) ^ 16 * sqrt5 N) * (64 * sqrt5 N) ^ 2 :=
        mul_le_mul hKrat hlog_sq (sq_nonneg _) (by unfold sqrt5 sqrt4; positivity)
    _ = (2 : ℝ) ^ 28 * (sqrt5 N) ^ 3 := by ring
    _ ≤ (2 : ℝ) ^ 28 * Real.sqrt (sqrt2 N) := mul_le_mul_of_nonneg_left hsq (by positivity)

set_option maxHeartbeats 600000 in
private lemma sum_Icc_dvd_coprime_singular_sq_le {N : ℝ} {K B m0 : ℕ} (hN : 3 ≤ N)
    (hK1 : 1 ≤ K) (hK_le : (K : ℝ) ≤ Real.sqrt N) (hB : (B : ℝ) ≤ 2 * N)
    (hm0 : 1 ≤ m0) (hcop0 : Nat.Coprime m0 K) :
    (∑ n ∈ (Finset.Icc 1 B).filter (fun n => m0 ∣ n ∧ Nat.Coprime n K),
      (CentralSelberg.singular n) ^ 2) ≤
      (CentralSelberg.singular m0) ^ 2 *
        ((2 : ℝ) ^ 23 * Real.exp 18 * (N / (m0 : ℝ)) / ((K : ℝ) / (K.totient : ℝ)) +
         2 * Real.exp 27 * N / (Real.sqrt (m0 : ℝ) * Real.sqrt (sqrt2 N))) := by
  have hN0 : 0 < N := by linarith
  have hm0R : (0 : ℝ) < m0 := by exact_mod_cast hm0
  have hsing_mul (t : ℕ) :
      CentralSelberg.singular (m0 * t) ≤ CentralSelberg.singular m0 * CentralSelberg.singular t := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · have h0 : CentralSelberg.singular 0 = 1 := by simp [CentralSelberg.singular]
      rw [mul_zero, h0, mul_one]
      exact CentralSelberg.singular_one_le m0
    · unfold CentralSelberg.singular
      have hsub : (m0 * t).primeFactors.filter (fun p => 2 < p) ⊆
          m0.primeFactors.filter (fun p => 2 < p) ∪ t.primeFactors.filter (fun p => 2 < p) := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_union, Nat.mem_primeFactors] at hp ⊢
        rcases hp.1.1.dvd_mul.mp hp.1.2.1 with h1 | h2
        · left; exact ⟨⟨hp.1.1, h1, (by omega : m0 ≠ 0)⟩, hp.2⟩
        · right; exact ⟨⟨hp.1.1, h2, ht.ne'⟩, hp.2⟩
      have hge1 : ∀ p : ℕ, 2 < p → (1 : ℝ) ≤ 1 + 1 / ((p : ℝ) - 2) := fun p hp => by
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
        linarith [div_nonneg zero_le_one (show (0 : ℝ) ≤ (p : ℝ) - 2 by linarith)]
      have h1 : ∏ p ∈ (m0 * t).primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2)) ≤
          ∏ p ∈ m0.primeFactors.filter (fun p => 2 < p) ∪ t.primeFactors.filter (fun p => 2 < p),
            (1 + 1 / ((p : ℝ) - 2)) := by
        rw [← Finset.prod_sdiff hsub]
        have hge : 1 ≤ ∏ p ∈ (m0.primeFactors.filter (fun p => 2 < p) ∪
            t.primeFactors.filter (fun p => 2 < p)) \ (m0 * t).primeFactors.filter (fun p => 2 < p),
            (1 + 1 / ((p : ℝ) - 2)) := by
          refine one_le_prod_real _ _ fun p hp => ?_
          rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hp).1 with h | h <;>
            exact hge1 p (Finset.mem_filter.mp h).2
        have hnn : 0 ≤ ∏ p ∈ (m0 * t).primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2)) :=
          Finset.prod_nonneg fun p hp => by linarith [hge1 p (Finset.mem_filter.mp hp).2]
        nlinarith
      have h2 := Finset.prod_union_inter (s₁ := m0.primeFactors.filter (fun p => 2 < p))
        (s₂ := t.primeFactors.filter (fun p => 2 < p)) (f := fun p => 1 + 1 / ((p : ℝ) - 2))
      have hinter : 1 ≤ ∏ p ∈ m0.primeFactors.filter (fun p => 2 < p) ∩
          t.primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2)) :=
        one_le_prod_real _ _ fun p hp => hge1 p (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).2
      have hnn : 0 ≤ ∏ p ∈ m0.primeFactors.filter (fun p => 2 < p) ∪
          t.primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2)) :=
        Finset.prod_nonneg fun p hp => by
          rcases Finset.mem_union.mp hp with h | h <;> linarith [hge1 p (Finset.mem_filter.mp h).2]
      nlinarith
  have hsum_t :
      ∑ n ∈ (Finset.Icc 1 B).filter (fun n => m0 ∣ n ∧ Nat.Coprime n K),
        (CentralSelberg.singular n) ^ 2 ≤
      (CentralSelberg.singular m0) ^ 2 *
        ∑ t ∈ (Finset.Icc 1 (B / m0)).filter (fun t => Nat.Coprime t K),
          (CentralSelberg.singular t) ^ 2 := by
    have hbij : ∑ n ∈ (Finset.Icc 1 B).filter (fun n => m0 ∣ n ∧ Nat.Coprime n K),
          (CentralSelberg.singular n) ^ 2 =
        ∑ t ∈ (Finset.Icc 1 (B / m0)).filter (fun t => Nat.Coprime t K),
          (CentralSelberg.singular (m0 * t)) ^ 2 := by
      refine Finset.sum_nbij' (· / m0) (m0 * ·) ?_ ?_ ?_ ?_ ?_
      · intro n hn
        rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        refine ⟨⟨Nat.div_pos (Nat.le_of_dvd hn.1.1 hn.2.1) hm0, Nat.div_le_div_right hn.1.2⟩, ?_⟩
        have heq : m0 * (n / m0) = n := Nat.mul_div_cancel' hn.2.1
        rw [← heq] at hn
        exact (Nat.coprime_mul_iff_left.mp hn.2.2).2
      · intro t ht
        rw [Finset.mem_filter, Finset.mem_Icc] at ht ⊢
        refine ⟨⟨Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega)),
          (Nat.mul_le_mul_left m0 ht.1.2).trans (Nat.mul_div_le B m0)⟩,
          dvd_mul_right m0 t, hcop0.mul_left ht.2⟩
      · intro n hn; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2.1
      · intro t _; exact Nat.mul_div_cancel_left t hm0
      · intro n hn; rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2.1]
    rw [hbij, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    have h1 := hsing_mul t
    have hnn : 0 ≤ CentralSelberg.singular (m0 * t) := by linarith [CentralSelberg.singular_one_le (m0 * t)]
    have hsq := pow_le_pow_left₀ hnn h1 2
    rwa [mul_pow] at hsq
  refine hsum_t.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  set L := B / m0
  have hswap : ∑ t ∈ (Finset.Icc 1 L).filter (fun t => Nat.Coprime t K), (CentralSelberg.singular t) ^ 2 ≤
      ∑ e ∈ (Finset.Icc 1 L).filter (fun e => Squarefree e ∧ Nat.Coprime e K),
        ((9 : ℝ) ^ e.primeFactors.card / (e : ℝ)) *
          (((Finset.Icc 1 B).filter (fun n => (m0 * e) ∣ n ∧ Nat.Coprime n K)).card : ℝ) := by
    calc ∑ t ∈ (Finset.Icc 1 L).filter (fun t => Nat.Coprime t K), (CentralSelberg.singular t) ^ 2
        ≤ ∑ t ∈ (Finset.Icc 1 L).filter (fun t => Nat.Coprime t K),
            ∑ e ∈ t.divisors.filter Squarefree, (9 : ℝ) ^ e.primeFactors.card / (e : ℝ) :=
          Finset.sum_le_sum fun t ht =>
            singular_sq_le_sum_divisors (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1
      _ = ∑ t ∈ (Finset.Icc 1 L).filter (fun t => Nat.Coprime t K),
            ∑ e ∈ (Finset.Icc 1 L).filter (fun e => Squarefree e ∧ Nat.Coprime e K),
              if e ∣ t then (9 : ℝ) ^ e.primeFactors.card / (e : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun t ht => ?_
          obtain ⟨htI, htcop⟩ := Finset.mem_filter.mp ht
          obtain ⟨ht1, htL⟩ := Finset.mem_Icc.mp htI
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext e; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨het, _⟩, hsq⟩
            exact ⟨⟨⟨Nat.pos_of_dvd_of_pos het ht1, (Nat.le_of_dvd ht1 het).trans htL⟩,
              hsq, htcop.coprime_dvd_left het⟩, het⟩
          · rintro ⟨⟨⟨_, _⟩, hsq, _⟩, het⟩
            exact ⟨⟨het, by omega⟩, hsq⟩
      _ = ∑ e ∈ (Finset.Icc 1 L).filter (fun e => Squarefree e ∧ Nat.Coprime e K),
            ((9 : ℝ) ^ e.primeFactors.card / (e : ℝ)) *
              ((((Finset.Icc 1 L).filter (fun t => Nat.Coprime t K)).filter (fun t => e ∣ t)).card : ℝ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ (Finset.Icc 1 L).filter (fun e => Squarefree e ∧ Nat.Coprime e K),
            ((9 : ℝ) ^ e.primeFactors.card / (e : ℝ)) *
              (((Finset.Icc 1 B).filter (fun n => (m0 * e) ∣ n ∧ Nat.Coprime n K)).card : ℝ) := by
          refine Finset.sum_le_sum fun e he => ?_
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hcard : (((Finset.Icc 1 L).filter (fun t => Nat.Coprime t K)).filter (fun t => e ∣ t)).card ≤
              ((Finset.Icc 1 B).filter (fun n => (m0 * e) ∣ n ∧ Nat.Coprime n K)).card := by
            refine Finset.card_le_card_of_injOn (m0 * ·) ?_ (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hm0 h)
            intro t ht
            simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_coe] at ht ⊢
            refine ⟨⟨Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega)),
              (Nat.mul_le_mul_left m0 ht.1.1.2).trans (Nat.mul_div_le B m0)⟩,
              Nat.mul_dvd_mul_left m0 ht.2, hcop0.mul_left ht.1.2⟩
          exact_mod_cast hcard
  refine hswap.trans ?_
  have hterm (e : ℕ) (he : e ∈ (Finset.Icc 1 L).filter (fun e => Squarefree e ∧ Nat.Coprime e K)) :
      ((9 : ℝ) ^ e.primeFactors.card / (e : ℝ)) *
        (((Finset.Icc 1 B).filter (fun n => (m0 * e) ∣ n ∧ Nat.Coprime n K)).card : ℝ) ≤
      (2 : ℝ) ^ 23 * (N / (m0 : ℝ)) / ((K : ℝ) / (K.totient : ℝ)) *
        ((9 : ℝ) ^ e.primeFactors.card / ((e : ℝ) ^ 2)) +
      (2 * N / (Real.sqrt (m0 : ℝ) * Real.sqrt (sqrt2 N))) *
        ((9 : ℝ) ^ e.primeFactors.card / ((e : ℝ) * Real.sqrt (e : ℝ))) := by
    obtain ⟨heI, _, hecop⟩ := Finset.mem_filter.mp he
    have he1 : 1 ≤ e := (Finset.mem_Icc.mp heI).1
    have heR : (0 : ℝ) < e := by exact_mod_cast he1
    have hme1 : 1 ≤ m0 * e := Nat.mul_pos hm0 he1
    have hme_cop : Nat.Coprime (m0 * e) K := hcop0.mul_left hecop
    have hcnt := card_Icc_dvd_coprime_le hN hK1 hK_le hB hme1 hme_cop
    by_cases hd4 : ((m0 * e : ℕ) : ℝ) ^ 4 ≤ N
    · rw [if_pos hd4] at hcnt
      have h1 : ((9 : ℝ) ^ e.primeFactors.card / (e : ℝ)) *
          ((2 : ℝ) ^ 23 * (N / ((m0 * e : ℕ) : ℝ)) / ((K : ℝ) / (K.totient : ℝ))) =
          (2 : ℝ) ^ 23 * (N / (m0 : ℝ)) / ((K : ℝ) / (K.totient : ℝ)) *
            ((9 : ℝ) ^ e.primeFactors.card / ((e : ℝ) ^ 2)) := by
        rw [Nat.cast_mul]; ring
      have h2 := mul_le_mul_of_nonneg_left hcnt (by positivity : 0 ≤ (9 : ℝ) ^ e.primeFactors.card / (e : ℝ))
      have hnn : 0 ≤ (2 * N / (Real.sqrt (m0 : ℝ) * Real.sqrt (sqrt2 N))) *
          ((9 : ℝ) ^ e.primeFactors.card / ((e : ℝ) * Real.sqrt (e : ℝ))) := by unfold sqrt2; positivity
      linarith
    · rw [if_neg hd4] at hcnt
      push Not at hd4
      have hme_gt : sqrt2 N < ((m0 * e : ℕ) : ℝ) := by
        by_contra hle; push Not at hle
        have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ ((m0 * e : ℕ) : ℝ)) hle 4
        rw [sqrt2_pow_four hN0.le] at hpow
        linarith
      have hsqrt_gt : Real.sqrt (sqrt2 N) ≤ Real.sqrt (m0 : ℝ) * Real.sqrt (e : ℝ) := by
        rw [← Real.sqrt_mul hm0R.le, ← Nat.cast_mul]
        exact Real.sqrt_le_sqrt hme_gt.le
      have hsqrt_pos : 0 < Real.sqrt (sqrt2 N) := Real.sqrt_pos.mpr (by unfold sqrt2; positivity)
      have hsm : 0 < Real.sqrt (m0 : ℝ) := Real.sqrt_pos.mpr hm0R
      have hse : 0 < Real.sqrt (e : ℝ) := Real.sqrt_pos.mpr heR
      have hden_ge : Real.sqrt (m0 : ℝ) * Real.sqrt (sqrt2 N) * ((e : ℝ) * Real.sqrt (e : ℝ)) ≤
          (e : ℝ) * ((m0 * e : ℕ) : ℝ) := by
        rw [Nat.cast_mul]
        have hmsq : Real.sqrt (m0 : ℝ) * Real.sqrt (m0 : ℝ) = (m0 : ℝ) := Real.mul_self_sqrt hm0R.le
        have hesq : Real.sqrt (e : ℝ) * Real.sqrt (e : ℝ) = (e : ℝ) := Real.mul_self_sqrt heR.le
        have hmul := mul_le_mul_of_nonneg_left hsqrt_gt (by positivity : 0 ≤ Real.sqrt (m0 : ℝ) * (e : ℝ) * Real.sqrt (e : ℝ))
        have hL_eq : Real.sqrt (m0 : ℝ) * (e : ℝ) * Real.sqrt (e : ℝ) * Real.sqrt (sqrt2 N) =
            Real.sqrt (m0 : ℝ) * Real.sqrt (sqrt2 N) * ((e : ℝ) * Real.sqrt (e : ℝ)) := by ring
        have hR_eq : Real.sqrt (m0 : ℝ) * (e : ℝ) * Real.sqrt (e : ℝ) * (Real.sqrt (m0 : ℝ) * Real.sqrt (e : ℝ)) =
            (e : ℝ) * ((m0 : ℝ) * (e : ℝ)) := by
          calc Real.sqrt (m0 : ℝ) * (e : ℝ) * Real.sqrt (e : ℝ) * (Real.sqrt (m0 : ℝ) * Real.sqrt (e : ℝ))
              = (e : ℝ) * ((Real.sqrt (m0 : ℝ) * Real.sqrt (m0 : ℝ)) * (Real.sqrt (e : ℝ) * Real.sqrt (e : ℝ))) := by ring
            _ = (e : ℝ) * ((m0 : ℝ) * (e : ℝ)) := by rw [hmsq, hesq]
        linarith
      have hstep : ((9 : ℝ) ^ e.primeFactors.card / (e : ℝ)) * (2 * N / ((m0 * e : ℕ) : ℝ)) ≤
          (2 * N / (Real.sqrt (m0 : ℝ) * Real.sqrt (sqrt2 N))) *
            ((9 : ℝ) ^ e.primeFactors.card / ((e : ℝ) * Real.sqrt (e : ℝ))) := by
        have hrewL : ((9 : ℝ) ^ e.primeFactors.card / (e : ℝ)) * (2 * N / ((m0 * e : ℕ) : ℝ)) =
            (2 * N * (9 : ℝ) ^ e.primeFactors.card) / ((e : ℝ) * ((m0 * e : ℕ) : ℝ)) := by ring
        have hrewR : (2 * N / (Real.sqrt (m0 : ℝ) * Real.sqrt (sqrt2 N))) *
            ((9 : ℝ) ^ e.primeFactors.card / ((e : ℝ) * Real.sqrt (e : ℝ))) =
            (2 * N * (9 : ℝ) ^ e.primeFactors.card) /
              (Real.sqrt (m0 : ℝ) * Real.sqrt (sqrt2 N) * ((e : ℝ) * Real.sqrt (e : ℝ))) := by ring
        rw [hrewL, hrewR]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      have h2 := mul_le_mul_of_nonneg_left hcnt (by positivity : 0 ≤ (9 : ℝ) ^ e.primeFactors.card / (e : ℝ))
      have hnn : 0 ≤ (2 : ℝ) ^ 23 * (N / (m0 : ℝ)) / ((K : ℝ) / (K.totient : ℝ)) *
          ((9 : ℝ) ^ e.primeFactors.card / ((e : ℝ) ^ 2)) := by positivity
      linarith
  have hsub_sq : (Finset.Icc 1 L).filter (fun e => Squarefree e ∧ Nat.Coprime e K) ⊆
      (Finset.Icc 1 L).filter Squarefree := fun e he => by
    rw [Finset.mem_filter] at he ⊢; exact ⟨he.1, he.2.1⟩
  calc ∑ e ∈ (Finset.Icc 1 L).filter (fun e => Squarefree e ∧ Nat.Coprime e K),
        ((9 : ℝ) ^ e.primeFactors.card / (e : ℝ)) *
          (((Finset.Icc 1 B).filter (fun n => (m0 * e) ∣ n ∧ Nat.Coprime n K)).card : ℝ)
      ≤ ∑ e ∈ (Finset.Icc 1 L).filter (fun e => Squarefree e ∧ Nat.Coprime e K),
          ((2 : ℝ) ^ 23 * (N / (m0 : ℝ)) / ((K : ℝ) / (K.totient : ℝ)) *
            ((9 : ℝ) ^ e.primeFactors.card / ((e : ℝ) ^ 2)) +
          (2 * N / (Real.sqrt (m0 : ℝ) * Real.sqrt (sqrt2 N))) *
            ((9 : ℝ) ^ e.primeFactors.card / ((e : ℝ) * Real.sqrt (e : ℝ)))) :=
        Finset.sum_le_sum hterm
    _ = (2 : ℝ) ^ 23 * (N / (m0 : ℝ)) / ((K : ℝ) / (K.totient : ℝ)) *
          (∑ e ∈ (Finset.Icc 1 L).filter (fun e => Squarefree e ∧ Nat.Coprime e K),
            (9 : ℝ) ^ e.primeFactors.card / ((e : ℝ) ^ 2)) +
        (2 * N / (Real.sqrt (m0 : ℝ) * Real.sqrt (sqrt2 N))) *
          (∑ e ∈ (Finset.Icc 1 L).filter (fun e => Squarefree e ∧ Nat.Coprime e K),
            (9 : ℝ) ^ e.primeFactors.card / ((e : ℝ) * Real.sqrt (e : ℝ))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (2 : ℝ) ^ 23 * (N / (m0 : ℝ)) / ((K : ℝ) / (K.totient : ℝ)) *
          (∑ e ∈ (Finset.Icc 1 L).filter Squarefree, (9 : ℝ) ^ e.primeFactors.card / ((e : ℝ) ^ 2)) +
        (2 * N / (Real.sqrt (m0 : ℝ) * Real.sqrt (sqrt2 N))) *
          (∑ e ∈ (Finset.Icc 1 L).filter Squarefree, (9 : ℝ) ^ e.primeFactors.card / ((e : ℝ) * Real.sqrt (e : ℝ))) := by
        refine add_le_add
          (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_sq (fun _ _ _ => by positivity)) (by positivity))
          (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_sq (fun _ _ _ => by positivity)) (by positivity))
    _ ≤ (2 : ℝ) ^ 23 * (N / (m0 : ℝ)) / ((K : ℝ) / (K.totient : ℝ)) * Real.exp (2 * 9) +
        (2 * N / (Real.sqrt (m0 : ℝ) * Real.sqrt (sqrt2 N))) * Real.exp (3 * 9) := by
        refine add_le_add
          (mul_le_mul_of_nonneg_left (sum_sqfree_pow_div_sq_le 9 (by norm_num) L) (by positivity))
          (mul_le_mul_of_nonneg_left (sum_sqfree_pow_div_mul_sqrt_le 9 (by norm_num) L) (by positivity))
    _ = (2 : ℝ) ^ 23 * Real.exp 18 * (N / (m0 : ℝ)) / ((K : ℝ) / (K.totient : ℝ)) +
        2 * Real.exp 27 * N / (Real.sqrt (m0 : ℝ) * Real.sqrt (sqrt2 N)) := by ring_nf

set_option maxHeartbeats 800000 in
/-- Second moment of `CentralSelberg.singular n` over `NSset A B N`: `≤ C * N / uAB A B`. -/
theorem sum_NS_singular_sq_le {A B : ℕ} {N : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hN : 3 ≤ N) (hAB_le : ((A * B : ℕ) : ℝ) ≤ Real.sqrt N) :
    (∑ n ∈ NSset A B N, (CentralSelberg.singular n) ^ 2) ≤
      ((2 : ℝ) ^ 23 * Real.exp 18 + (2 : ℝ) ^ 29 * Real.exp 27) * N / uAB A B := by
  have hN0 : 0 < N := by linarith
  have hAB1 : 1 ≤ A * B := Nat.mul_pos hA hB
  set M := Nat.floor (2 * N)
  have hM_le : (M : ℝ) ≤ 2 * N := Nat.floor_le (by linarith)
  have hsub : NSset A B N ⊆ (Finset.Icc 1 M).filter (fun n => 1 ∣ n ∧ Nat.Coprime n (A * B)) := by
    intro n hn
    simp only [NSset, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact ⟨⟨by omega, hn.1.2⟩, one_dvd n, hn.2.2⟩
  have hbound := sum_Icc_dvd_coprime_singular_sq_le (m0 := 1) hN hAB1 hAB_le hM_le le_rfl (Nat.coprime_one_left _)
  have hsing1 : CentralSelberg.singular 1 = 1 := by simp [CentralSelberg.singular]
  rw [hsing1, one_pow, one_mul, Nat.cast_one, div_one, Real.sqrt_one, one_mul] at hbound
  -- Bound N / √(sqrt2 N) ≤ 2^28 * N / uAB A B (since log(3N) ≥ 1 ⇒ u ≤ u * (log 3N)^2 ≤ 2^28 * √(sqrt2 N))
  have hu_le : uAB A B ≤ (2 : ℝ) ^ 28 * Real.sqrt (sqrt2 N) := by
    have h1 := u_mul_log_sq_le_eighth hN hAB1 hAB_le
    have hlog1 : 1 ≤ Real.log (3 * N) := by
      have h9 : Real.exp 1 ≤ 3 * N := by linarith [Real.exp_one_lt_d9]
      have := Real.log_le_log (Real.exp_pos 1) h9
      rwa [Real.log_exp] at this
    have hlog_sq : 1 ≤ (Real.log (3 * N)) ^ 2 := by nlinarith
    have hu_nn : 0 ≤ uAB A B := (uAB_pos hA hB).le
    unfold uAB at hu_nn ⊢
    nlinarith
  have htail : 2 * Real.exp 27 * N / Real.sqrt (sqrt2 N) ≤
      (2 : ℝ) ^ 29 * Real.exp 27 * N / uAB A B := by
    have hs_pos : 0 < Real.sqrt (sqrt2 N) := Real.sqrt_pos.mpr (by unfold sqrt2; positivity)
    have hu_pos := uAB_pos hA hB
    rw [div_le_div_iff₀ hs_pos hu_pos]
    calc 2 * Real.exp 27 * N * uAB A B
        ≤ 2 * Real.exp 27 * N * ((2 : ℝ) ^ 28 * Real.sqrt (sqrt2 N)) :=
          mul_le_mul_of_nonneg_left hu_le (by positivity)
      _ = (2 : ℝ) ^ 29 * Real.exp 27 * N * Real.sqrt (sqrt2 N) := by ring
  calc ∑ n ∈ NSset A B N, (CentralSelberg.singular n) ^ 2
      ≤ ∑ n ∈ (Finset.Icc 1 M).filter (fun n => 1 ∣ n ∧ Nat.Coprime n (A * B)),
          (CentralSelberg.singular n) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    _ ≤ (2 : ℝ) ^ 23 * Real.exp 18 * N / uAB A B + 2 * Real.exp 27 * N / Real.sqrt (sqrt2 N) := hbound
    _ ≤ (2 : ℝ) ^ 23 * Real.exp 18 * N / uAB A B + (2 : ℝ) ^ 29 * Real.exp 27 * N / uAB A B :=
        (add_le_add) le_rfl htail
    _ = ((2 : ℝ) ^ 23 * Real.exp 18 + (2 : ℝ) ^ 29 * Real.exp 27) * N / uAB A B := by ring

/-- Second moment of `S (A * B * n)` over `NSset A B N`: `≤ C * N * uAB A B`. -/
theorem sum_NS_S_sq_le {A B : ℕ} {N : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hAodd : Odd A) (hBodd : Odd B) (hN : 3 ≤ N) (hAB_le : ((A * B : ℕ) : ℝ) ≤ Real.sqrt N) :
    (∑ n ∈ NSset A B N, (S (A * B * n)) ^ 2) ≤
      4 * ((2 : ℝ) ^ 23 * Real.exp 18 + (2 : ℝ) ^ 29 * Real.exp 27) * N * uAB A B := by
  have hu_pos := uAB_pos hA hB
  have hterm (n : ℕ) (hn : n ∈ NSset A B N) :
      (S (A * B * n)) ^ 2 ≤ 4 * (uAB A B) ^ 2 * (CentralSelberg.singular n) ^ 2 := by
    have hn_pos : 0 < n := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega
    have hcop := (Finset.mem_filter.mp hn).2.2
    have hle := SAB_le_two_singular hA hB hAodd hBodd hn_pos hcop
    have hEq : S (A * B * n) = uAB A B * SAB A B n := by
      unfold SAB; field_simp [hu_pos.ne']
    rw [hEq]
    have hSAB_nn : 0 ≤ SAB A B n := by
      unfold SAB; rw [S_mul_coprime_eq hA hB hAodd hBodd hn_pos hcop, mul_div_cancel_left₀ _ hu_pos.ne']
      have hsing_nn : 0 ≤ CentralSelberg.singular n := by linarith [CentralSelberg.singular_one_le n]
      have hC2 := C2_pos
      have hpr : 0 < ∏ p ∈ (A * B).primeFactors, twin p := Finset.prod_pos fun p _ => twin_pos p
      positivity
    have hsq := pow_le_pow_left₀ hSAB_nn hle 2
    rw [mul_pow]
    nlinarith [sq_nonneg (uAB A B)]
  calc ∑ n ∈ NSset A B N, (S (A * B * n)) ^ 2
      ≤ ∑ n ∈ NSset A B N, (4 * (uAB A B) ^ 2 * (CentralSelberg.singular n) ^ 2) :=
        Finset.sum_le_sum hterm
    _ = 4 * (uAB A B) ^ 2 * ∑ n ∈ NSset A B N, (CentralSelberg.singular n) ^ 2 := by
        rw [← Finset.mul_sum]
    _ ≤ 4 * (uAB A B) ^ 2 * (((2 : ℝ) ^ 23 * Real.exp 18 + (2 : ℝ) ^ 29 * Real.exp 27) * N / uAB A B) :=
        mul_le_mul_of_nonneg_left (sum_NS_singular_sq_le hA hB hN hAB_le) (by positivity)
    _ = 4 * ((2 : ℝ) ^ 23 * Real.exp 18 + (2 : ℝ) ^ 29 * Real.exp 27) * N * uAB A B := by
        field_simp [hu_pos.ne']

set_option maxHeartbeats 800000 in
/-- Step 1 (Singular wheel truncation over `NSset A B N`):
for `8 ≤ z`, `(z : ℝ) ≤ Real.log (3 * N)`, odd coprime `A, B > 0`, `A * B ≤ √N`, `3 ≤ N`:
`∑ n ∈ NSset A B N, (S (A * B * n) - uAB A B * Sq (VAB z A B) n)^2 ≤ C_step1 * N * uAB A B / z^2`. -/
theorem sum_NS_S_sub_uSq_sq_le {z A B : ℕ} {N : ℝ} (hz : 8 ≤ z) (hz_le : (z : ℝ) ≤ Real.log (3 * N))
    (hA : 0 < A) (hB : 0 < B) (hAodd : Odd A) (hBodd : Odd B)
    (hN : 3 ≤ N) (hAB_le : ((A * B : ℕ) : ℝ) ≤ Real.sqrt N) :
    (∑ n ∈ NSset A B N, (S (A * B * n) - uAB A B * Sq (VAB z A B) n) ^ 2) ≤
      (2 : ℝ) ^ 46 * Real.exp 27 * N * uAB A B / ((z : ℝ) ^ 2) := by
  have hu_pos := uAB_pos hA hB
  have hN0 : 0 < N := by linarith
  have hAB1 : 1 ≤ A * B := Nat.mul_pos hA hB
  have hz2 : 2 ≤ z := by omega
  have hzR : (0 : ℝ) < z := by exact_mod_cast (by omega : 0 < z)
  set M := Nat.floor (2 * N)
  have hM_le : (M : ℝ) ≤ 2 * N := Nat.floor_le (by linarith)
  -- Pointwise reduction via abs_SAB_sub_SqVAB_le and SAB ≤ 2 * singular
  have hpt (n : ℕ) (hn : n ∈ NSset A B N) :
      (S (A * B * n) - uAB A B * Sq (VAB z A B) n) ^ 2 ≤
      (uAB A B) ^ 2 *
        (128 * (CentralSelberg.singular n) ^ 2 * (sigmaZ z n) ^ 2 +
         512 * (CentralSelberg.singular n) ^ 2 / ((z : ℝ) ^ 2)) := by
    have hmem := Finset.mem_filter.mp hn
    have hn_pos : 0 < n := by have := (Finset.mem_Icc.mp hmem.1).1; omega
    have hEq : S (A * B * n) - uAB A B * Sq (VAB z A B) n = uAB A B * (SAB A B n - Sq (VAB z A B) n) := by
      unfold SAB; field_simp [hu_pos.ne']
    rw [hEq, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have habs := abs_SAB_sub_SqVAB_le hz hA hB hAodd hBodd hmem.2.1 hn_pos hmem.2.2
    have hSAB_le := SAB_le_two_singular hA hB hAodd hBodd hn_pos hmem.2.2
    have hSAB_nn : 0 ≤ SAB A B n := by
      unfold SAB; rw [S_mul_coprime_eq hA hB hAodd hBodd hn_pos hmem.2.2, mul_div_cancel_left₀ _ hu_pos.ne']
      have : 0 ≤ CentralSelberg.singular n := by linarith [CentralSelberg.singular_one_le n]
      have := C2_pos
      have : 0 < ∏ p ∈ (A * B).primeFactors, twin p := Finset.prod_pos fun p _ => twin_pos p
      positivity
    have hsq1 : (SAB A B n - Sq (VAB z A B) n) ^ 2 ≤ (SAB A B n) ^ 2 * (4 * sigmaZ z n + 8 / (z : ℝ)) ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs, mul_pow] at h1; exact h1
    have hcs : (4 * sigmaZ z n + 8 / (z : ℝ)) ^ 2 ≤ 32 * (sigmaZ z n) ^ 2 + 128 / ((z : ℝ) ^ 2) := by
      have hid : (4 * sigmaZ z n + 8 / (z : ℝ)) ^ 2 + (4 * sigmaZ z n - 8 / (z : ℝ)) ^ 2 =
          32 * (sigmaZ z n) ^ 2 + 128 / ((z : ℝ) ^ 2) := by ring
      linarith [sq_nonneg (4 * sigmaZ z n - 8 / (z : ℝ))]
    have hS2 : (SAB A B n) ^ 2 ≤ 4 * (CentralSelberg.singular n) ^ 2 := by
      have := pow_le_pow_left₀ hSAB_nn hSAB_le 2; linarith
    calc (SAB A B n - Sq (VAB z A B) n) ^ 2
        ≤ (SAB A B n) ^ 2 * (32 * (sigmaZ z n) ^ 2 + 128 / ((z : ℝ) ^ 2)) :=
          hsq1.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg _))
      _ ≤ (4 * (CentralSelberg.singular n) ^ 2) * (32 * (sigmaZ z n) ^ 2 + 128 / ((z : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hS2 (by positivity)
      _ = 128 * (CentralSelberg.singular n) ^ 2 * (sigmaZ z n) ^ 2 +
          512 * (CentralSelberg.singular n) ^ 2 / ((z : ℝ) ^ 2) := by ring
  -- Bound ∑_{n ∈ NS} (singular n)^2 * (sigmaZ z n)^2
  set Pz := M.primesLE.filter (fun p => z < p ∧ ¬ p ∣ A * B)
  have hsig_sum :
      (∑ n ∈ NSset A B N, (CentralSelberg.singular n) ^ 2 * (sigmaZ z n) ^ 2) ≤
      ((2 : ℝ) ^ 30 * Real.exp 18 + (2 : ℝ) ^ 37 * Real.exp 27) * N / (uAB A B * (z : ℝ) ^ 2) := by
    have hsig_eq (n : ℕ) (hn : n ∈ NSset A B N) :
        sigmaZ z n = ∑ p ∈ Pz, if p ∣ n then (1 : ℝ) / (p : ℝ) else 0 := by
      have hmem := Finset.mem_filter.mp hn
      have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hmem.1).1; omega
      have hnM : n ≤ M := (Finset.mem_Icc.mp hmem.1).2
      unfold sigmaZ
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p; simp only [Pz, Finset.mem_filter, Nat.mem_primeFactors, Nat.mem_primesLE]
      constructor
      · rintro ⟨⟨hpr, hpn, _⟩, hpz⟩
        refine ⟨⟨⟨(Nat.le_of_dvd hn1 hpn).trans hnM, hpr⟩, hpz, ?_⟩, hpn⟩
        intro hpAB
        exact hpr.ne_one (Nat.dvd_one.mp (hmem.2.2.gcd_eq_one ▸ Nat.dvd_gcd hpn hpAB))
      · rintro ⟨⟨⟨_, hpr⟩, hpz, _⟩, hpn⟩
        exact ⟨⟨hpr, hpn, by omega⟩, hpz⟩
    -- Expand (sigmaZ z n)^2 = ∑_{p ∈ Pz} 1_{p|n}/p^2 + ∑_{p ∈ Pz} ∑_{q ∈ Pz.erase p} 1_{p*q|n}/(p*q)
    have hexp (n : ℕ) (hn : n ∈ NSset A B N) :
        (CentralSelberg.singular n) ^ 2 * (sigmaZ z n) ^ 2 =
        (∑ p ∈ Pz, if p ∣ n then (1 : ℝ) / ((p : ℝ) ^ 2) * (CentralSelberg.singular n) ^ 2 else 0) +
        (∑ p ∈ Pz, ∑ q ∈ Pz.erase p,
          if p * q ∣ n then (1 : ℝ) / ((p : ℝ) * (q : ℝ)) * (CentralSelberg.singular n) ^ 2 else 0) := by
      rw [hsig_eq n hn, pow_two (∑ p ∈ Pz, if p ∣ n then (1 : ℝ) / (p : ℝ) else 0), Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      have hinner (p : ℕ) (hp : p ∈ Pz) :
          (∑ q ∈ Pz, (CentralSelberg.singular n) ^ 2 *
            ((if p ∣ n then (1 : ℝ) / (p : ℝ) else 0) * (if q ∣ n then (1 : ℝ) / (q : ℝ) else 0))) =
          (if p ∣ n then (1 : ℝ) / ((p : ℝ) ^ 2) * (CentralSelberg.singular n) ^ 2 else 0) +
          ∑ q ∈ Pz.erase p,
            if p * q ∣ n then (1 : ℝ) / ((p : ℝ) * (q : ℝ)) * (CentralSelberg.singular n) ^ 2 else 0 := by
        rw [← Finset.add_sum_erase _ _ hp]
        congr 1
        · split_ifs <;> ring
        · refine Finset.sum_congr rfl fun q hq => ?_
          obtain ⟨hne, hqP⟩ := Finset.mem_erase.mp hq
          have hpr_p := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
          have hpr_q := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hqP).1
          have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hpr_p hpr_q).mpr (Ne.symm hne)
          have hdvd_iff : p * q ∣ n ↔ p ∣ n ∧ q ∣ n :=
            ⟨fun h => ⟨(dvd_mul_right p q).trans h, (dvd_mul_left q p).trans h⟩,
             fun ⟨h1, h2⟩ => hcop_pq.mul_dvd_of_dvd_of_dvd h1 h2⟩
          by_cases h1 : p ∣ n <;> by_cases h2 : q ∣ n
          · have h12 : p * q ∣ n := hdvd_iff.mpr ⟨h1, h2⟩
            simp only [h1, h2, h12, ↓reduceIte]; ring
          · have h12 : ¬ p * q ∣ n := fun h => h2 (hdvd_iff.mp h).2
            simp [h1, h2, h12]
          · have h12 : ¬ p * q ∣ n := fun h => h1 (hdvd_iff.mp h).1
            simp [h1, h2, h12]
          · have h12 : ¬ p * q ∣ n := fun h => h1 (hdvd_iff.mp h).1
            simp [h1, h2, h12]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hinner
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib]
    have hNS_sub : NSset A B N ⊆ (Finset.Icc 1 M).filter (fun n => Nat.Coprime n (A * B)) := by
      intro n hn
      simp only [NSset, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      exact ⟨⟨by omega, hn.1.2⟩, hn.2.2⟩
    -- Helper: u * z^2 ≤ 2^28 * √(sqrt2 N)
    have huz2_le : uAB A B * (z : ℝ) ^ 2 ≤ (2 : ℝ) ^ 28 * Real.sqrt (sqrt2 N) := by
      have h1 := u_mul_log_sq_le_eighth hN hAB1 hAB_le
      have hzsq : (z : ℝ) ^ 2 ≤ (Real.log (3 * N)) ^ 2 := pow_le_pow_left₀ hzR.le hz_le 2
      have h2 := mul_le_mul_of_nonneg_left hzsq hu_pos.le
      unfold uAB at h2 ⊢; linarith
    have htail_conv : N / Real.sqrt (sqrt2 N) ≤ (2 : ℝ) ^ 28 * N / (uAB A B * (z : ℝ) ^ 2) := by
      have hs_pos : 0 < Real.sqrt (sqrt2 N) := Real.sqrt_pos.mpr (by unfold sqrt2; positivity)
      rw [div_le_div_iff₀ hs_pos (by positivity)]
      calc N * (uAB A B * (z : ℝ) ^ 2) ≤ N * ((2 : ℝ) ^ 28 * Real.sqrt (sqrt2 N)) :=
            mul_le_mul_of_nonneg_left huz2_le hN0.le
        _ = (2 : ℝ) ^ 28 * N * Real.sqrt (sqrt2 N) := by ring
    have hdiag_le :
        (∑ n ∈ NSset A B N, ∑ p ∈ Pz,
          if p ∣ n then (1 : ℝ) / ((p : ℝ) ^ 2) * (CentralSelberg.singular n) ^ 2 else 0) ≤
        ((2 : ℝ) ^ 26 * Real.exp 18 + 24 * (2 : ℝ) ^ 28 * Real.exp 27) * N / (uAB A B * (z : ℝ) ^ 2) := by
      rw [Finset.sum_comm]
      have hterm_p (p : ℕ) (hp : p ∈ Pz) :
          (∑ n ∈ NSset A B N, if p ∣ n then (1 : ℝ) / ((p : ℝ) ^ 2) * (CentralSelberg.singular n) ^ 2 else 0) ≤
          4 * (2 : ℝ) ^ 23 * Real.exp 18 * (N / uAB A B) * (1 / ((p : ℝ) ^ 2 * (z : ℝ))) +
          8 * Real.exp 27 * (N / Real.sqrt (sqrt2 N)) * (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
        have hpr := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
        have hpz := (Finset.mem_filter.mp hp).2.1
        have hp_ndvd := (Finset.mem_filter.mp hp).2.2
        have hcop_p : Nat.Coprime p (A * B) := hpr.coprime_iff_not_dvd.mpr hp_ndvd
        have hsub_p : (NSset A B N).filter (fun n => p ∣ n) ⊆
            (Finset.Icc 1 M).filter (fun n => p ∣ n ∧ Nat.Coprime n (A * B)) := by
          intro n hn
          have h1 := Finset.mem_filter.mp hn
          have h2 := Finset.mem_filter.mp (hNS_sub h1.1)
          exact Finset.mem_filter.mpr ⟨h2.1, h1.2, h2.2⟩
        have hsing_p : CentralSelberg.singular p ≤ 2 := by
          unfold CentralSelberg.singular
          rw [hpr.primeFactors]
          have hp2 : 2 < p := by omega
          rw [Finset.filter_singleton, if_pos hp2, Finset.prod_singleton]
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
          have : 1 / ((p : ℝ) - 2) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          linarith
        have hbd := sum_Icc_dvd_coprime_singular_sq_le hN hAB1 hAB_le hM_le hpr.one_le hcop_p
        have hsp2 : (CentralSelberg.singular p) ^ 2 ≤ 4 := by
          have : 0 ≤ CentralSelberg.singular p := by linarith [CentralSelberg.singular_one_le p]
          nlinarith
        have hsum_p : (∑ n ∈ NSset A B N, if p ∣ n then (1 : ℝ) / ((p : ℝ) ^ 2) * (CentralSelberg.singular n) ^ 2 else 0) ≤
            (1 / ((p : ℝ) ^ 2)) * (4 * ((2 : ℝ) ^ 23 * Real.exp 18 * (N / (p : ℝ)) / uAB A B +
              2 * Real.exp 27 * N / (Real.sqrt (p : ℝ) * Real.sqrt (sqrt2 N)))) := by
          rw [← Finset.sum_filter, ← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsub_le : ∑ n ∈ (NSset A B N).filter (fun n => p ∣ n), (CentralSelberg.singular n) ^ 2 ≤
              ∑ n ∈ (Finset.Icc 1 M).filter (fun n => p ∣ n ∧ Nat.Coprime n (A * B)),
                (CentralSelberg.singular n) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_p (fun n _ _ => sq_nonneg (CentralSelberg.singular n))
          refine hsub_le.trans (hbd.trans ?_)
          exact mul_le_mul_of_nonneg_right hsp2 (by unfold sqrt2; positivity)
        have hp_ge_z : (z : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpz.le
        have hpR : (0 : ℝ) < p := by exact_mod_cast hpr.pos
        have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.one_le
        have h1 : (1 / ((p : ℝ) ^ 2)) * (4 * ((2 : ℝ) ^ 23 * Real.exp 18 * (N / (p : ℝ)) / uAB A B)) ≤
            4 * (2 : ℝ) ^ 23 * Real.exp 18 * (N / uAB A B) * (1 / ((p : ℝ) ^ 2 * (z : ℝ))) := by
          have hrew : (1 / ((p : ℝ) ^ 2)) * (4 * ((2 : ℝ) ^ 23 * Real.exp 18 * (N / (p : ℝ)) / uAB A B)) =
              4 * (2 : ℝ) ^ 23 * Real.exp 18 * (N / uAB A B) * (1 / ((p : ℝ) ^ 2 * (p : ℝ))) := by ring
          rw [hrew]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hp_ge_z (sq_nonneg _))
        have h2 : (1 / ((p : ℝ) ^ 2)) * (4 * (2 * Real.exp 27 * N / (Real.sqrt (p : ℝ) * Real.sqrt (sqrt2 N)))) ≤
            8 * Real.exp 27 * (N / Real.sqrt (sqrt2 N)) * (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
          have hrew : (1 / ((p : ℝ) ^ 2)) * (4 * (2 * Real.exp 27 * N / (Real.sqrt (p : ℝ) * Real.sqrt (sqrt2 N)))) =
              8 * Real.exp 27 * (N / Real.sqrt (sqrt2 N)) * (1 / ((p : ℝ) ^ 2 * Real.sqrt (p : ℝ))) := by ring
          rw [hrew]
          refine mul_le_mul_of_nonneg_left ?_ (by unfold sqrt2; positivity)
          exact one_div_le_one_div_of_le (by positivity)
            (mul_le_mul_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg _))
        linarith [show (1 / ((p : ℝ) ^ 2)) * (4 * ((2 : ℝ) ^ 23 * Real.exp 18 * (N / (p : ℝ)) / uAB A B +
            2 * Real.exp 27 * N / (Real.sqrt (p : ℝ) * Real.sqrt (sqrt2 N)))) =
            (1 / ((p : ℝ) ^ 2)) * (4 * ((2 : ℝ) ^ 23 * Real.exp 18 * (N / (p : ℝ)) / uAB A B)) +
            (1 / ((p : ℝ) ^ 2)) * (4 * (2 * Real.exp 27 * N / (Real.sqrt (p : ℝ) * Real.sqrt (sqrt2 N)))) by ring]
      have hPz_sub_Ioc : Pz ⊆ Finset.Ioc z M := fun p hp => by
        obtain ⟨hpm, hpz, _⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_Ioc.mpr ⟨hpz, (Nat.mem_primesLE.mp hpm).1⟩
      have hPz_sub_Icc : Pz ⊆ Finset.Icc 1 M := fun p hp => by
        obtain ⟨hpm, _, _⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hpm).2.one_le, (Nat.mem_primesLE.mp hpm).1⟩
      have hsum_inv_sq : ∑ p ∈ Pz, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 2 / (z : ℝ) := by
        calc ∑ p ∈ Pz, (1 : ℝ) / ((p : ℝ) ^ 2)
            ≤ ∑ p ∈ Pz, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2.two_le
              exact one_div_le_one_div_of_le (sq_pos_of_pos (by linarith : (0 : ℝ) < (p : ℝ) - 1)) (by nlinarith)
          _ ≤ ∑ k ∈ Finset.Ioc z M, (1 : ℝ) / (((k : ℝ) - 1) ^ 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg hPz_sub_Ioc (fun _ _ _ => by positivity)
          _ ≤ 2 / (z : ℝ) := sum_inv_sub_one_sq_Ioc_le hz2
      have hsum_32 : ∑ p ∈ Pz, (1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤ 3 :=
        (Finset.sum_le_sum_of_subset_of_nonneg hPz_sub_Icc (fun _ _ _ => by positivity)).trans
          (sum_inv_mul_sqrt_Icc_le M)
      calc (∑ p ∈ Pz, ∑ n ∈ NSset A B N, if p ∣ n then (1 : ℝ) / ((p : ℝ) ^ 2) * (CentralSelberg.singular n) ^ 2 else 0)
          ≤ ∑ p ∈ Pz, (4 * (2 : ℝ) ^ 23 * Real.exp 18 * (N / uAB A B) * (1 / ((p : ℝ) ^ 2 * (z : ℝ))) +
              8 * Real.exp 27 * (N / Real.sqrt (sqrt2 N)) * (1 / ((p : ℝ) * Real.sqrt (p : ℝ)))) :=
            Finset.sum_le_sum hterm_p
        _ = 4 * (2 : ℝ) ^ 23 * Real.exp 18 * (N / (uAB A B * (z : ℝ))) * (∑ p ∈ Pz, (1 : ℝ) / ((p : ℝ) ^ 2)) +
            8 * Real.exp 27 * (N / Real.sqrt (sqrt2 N)) * (∑ p ∈ Pz, (1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            congr 1
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => by ring
        _ ≤ 4 * (2 : ℝ) ^ 23 * Real.exp 18 * (N / (uAB A B * (z : ℝ))) * (2 / (z : ℝ)) +
            8 * Real.exp 27 * (N / Real.sqrt (sqrt2 N)) * 3 := by gcongr
        _ ≤ 4 * (2 : ℝ) ^ 23 * Real.exp 18 * (N / (uAB A B * (z : ℝ))) * (2 / (z : ℝ)) +
            24 * Real.exp 27 * ((2 : ℝ) ^ 28 * N / (uAB A B * (z : ℝ) ^ 2)) := by
            have := mul_le_mul_of_nonneg_left htail_conv (show 0 ≤ 24 * Real.exp 27 by positivity)
            linarith
        _ = ((2 : ℝ) ^ 26 * Real.exp 18 + 24 * (2 : ℝ) ^ 28 * Real.exp 27) * N / (uAB A B * (z : ℝ) ^ 2) := by ring
    -- Off-diagonal sum over p ∈ Pz, q ∈ Pz.erase p
    have hoff_le :
        (∑ n ∈ NSset A B N, ∑ p ∈ Pz, ∑ q ∈ Pz.erase p,
          if p * q ∣ n then (1 : ℝ) / ((p : ℝ) * (q : ℝ)) * (CentralSelberg.singular n) ^ 2 else 0) ≤
        ((2 : ℝ) ^ 29 * Real.exp 18 + 288 * (2 : ℝ) ^ 28 * Real.exp 27) * N / (uAB A B * (z : ℝ) ^ 2) := by
      have hPz_sub_Ioc : Pz ⊆ Finset.Ioc z M := fun p hp => by
        obtain ⟨hpm, hpz, _⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_Ioc.mpr ⟨hpz, (Nat.mem_primesLE.mp hpm).1⟩
      have hPz_sub_Icc : Pz ⊆ Finset.Icc 1 M := fun p hp => by
        obtain ⟨hpm, _, _⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hpm).2.one_le, (Nat.mem_primesLE.mp hpm).1⟩
      have hsum_inv_sq : ∑ p ∈ Pz, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 2 / (z : ℝ) := by
        calc ∑ p ∈ Pz, (1 : ℝ) / ((p : ℝ) ^ 2)
            ≤ ∑ p ∈ Pz, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2.two_le
              exact one_div_le_one_div_of_le (sq_pos_of_pos (by linarith : (0 : ℝ) < (p : ℝ) - 1)) (by nlinarith)
          _ ≤ ∑ k ∈ Finset.Ioc z M, (1 : ℝ) / (((k : ℝ) - 1) ^ 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg hPz_sub_Ioc (fun _ _ _ => by positivity)
          _ ≤ 2 / (z : ℝ) := sum_inv_sub_one_sq_Ioc_le hz2
      have hsum_32 : ∑ p ∈ Pz, (1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤ 3 :=
        (Finset.sum_le_sum_of_subset_of_nonneg hPz_sub_Icc (fun _ _ _ => by positivity)).trans
          (sum_inv_mul_sqrt_Icc_le M)
      rw [Finset.sum_comm]
      have hterm_pq (p : ℕ) (hp : p ∈ Pz) :
          (∑ n ∈ NSset A B N, ∑ q ∈ Pz.erase p,
            if p * q ∣ n then (1 : ℝ) / ((p : ℝ) * (q : ℝ)) * (CentralSelberg.singular n) ^ 2 else 0) ≤
          16 * (2 : ℝ) ^ 23 * Real.exp 18 * (N / uAB A B) * (1 / ((p : ℝ) ^ 2)) *
            (∑ q ∈ Pz, (1 : ℝ) / ((q : ℝ) ^ 2)) +
          32 * Real.exp 27 * (N / Real.sqrt (sqrt2 N)) * (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) *
            (∑ q ∈ Pz, (1 : ℝ) / ((q : ℝ) * Real.sqrt (q : ℝ))) := by
        rw [Finset.sum_comm]
        have hpr_p := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
        have hpz := (Finset.mem_filter.mp hp).2.1
        have hp_ndvd := (Finset.mem_filter.mp hp).2.2
        have hcop_p : Nat.Coprime p (A * B) := hpr_p.coprime_iff_not_dvd.mpr hp_ndvd
        have hinner_q (q : ℕ) (hq : q ∈ Pz.erase p) :
            (∑ n ∈ NSset A B N, if p * q ∣ n then (1 : ℝ) / ((p : ℝ) * (q : ℝ)) * (CentralSelberg.singular n) ^ 2 else 0) ≤
            16 * (2 : ℝ) ^ 23 * Real.exp 18 * (N / uAB A B) * (1 / ((p : ℝ) ^ 2)) * (1 / ((q : ℝ) ^ 2)) +
            32 * Real.exp 27 * (N / Real.sqrt (sqrt2 N)) *
              (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) * (1 / ((q : ℝ) * Real.sqrt (q : ℝ))) := by
          obtain ⟨hne, hqP⟩ := Finset.mem_erase.mp hq
          have hpr_q := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hqP).1
          have hqz := (Finset.mem_filter.mp hqP).2.1
          have hq_ndvd := (Finset.mem_filter.mp hqP).2.2
          have hcop_q : Nat.Coprime q (A * B) := hpr_q.coprime_iff_not_dvd.mpr hq_ndvd
          have hcop_pq : Nat.Coprime (p * q) (A * B) := hcop_p.mul_left hcop_q
          have hsub_pq : (NSset A B N).filter (fun n => p * q ∣ n) ⊆
              (Finset.Icc 1 M).filter (fun n => p * q ∣ n ∧ Nat.Coprime n (A * B)) := by
            intro n hn
            have h1 := Finset.mem_filter.mp hn
            have h2 := Finset.mem_filter.mp (hNS_sub h1.1)
            exact Finset.mem_filter.mpr ⟨h2.1, h1.2, h2.2⟩
          have hsing_pq : CentralSelberg.singular (p * q) ≤ 4 := by
            unfold CentralSelberg.singular
            have hpf : (p * q).primeFactors = {p, q} := by
              rw [Nat.primeFactors_mul hpr_p.ne_zero hpr_q.ne_zero, hpr_p.primeFactors, hpr_q.primeFactors]
              ext x; simp
            rw [hpf]
            have hfilt : ({p, q} : Finset ℕ).filter (fun r => 2 < r) = {p, q} := by
              rw [Finset.filter_eq_self]; intro r hr
              rcases Finset.mem_insert.mp hr with rfl | hmem
              · omega
              · rw [Finset.mem_singleton.mp hmem]; omega
            rw [hfilt, Finset.prod_pair (Ne.symm hne)]
            have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
            have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 3 ≤ q by omega)
            have hp_le : 1 + 1 / ((p : ℝ) - 2) ≤ 2 := by
              have : 1 / ((p : ℝ) - 2) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
              linarith
            have hq_le : 1 + 1 / ((q : ℝ) - 2) ≤ 2 := by
              have : 1 / ((q : ℝ) - 2) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
              linarith
            have hp_nn : 0 ≤ 1 + 1 / ((p : ℝ) - 2) := by linarith [div_nonneg zero_le_one (show (0 : ℝ) ≤ (p : ℝ) - 2 by linarith)]
            have hq_nn : 0 ≤ 1 + 1 / ((q : ℝ) - 2) := by linarith [div_nonneg zero_le_one (show (0 : ℝ) ≤ (q : ℝ) - 2 by linarith)]
            nlinarith
          have hspq2 : (CentralSelberg.singular (p * q)) ^ 2 ≤ 16 := by
            have : 0 ≤ CentralSelberg.singular (p * q) := by linarith [CentralSelberg.singular_one_le (p * q)]
            nlinarith
          have hbd := sum_Icc_dvd_coprime_singular_sq_le hN hAB1 hAB_le hM_le
            (Nat.mul_pos hpr_p.pos hpr_q.pos) hcop_pq
          rw [← Finset.sum_filter, ← Finset.mul_sum]
          have hsub_le : ∑ n ∈ (NSset A B N).filter (fun n => p * q ∣ n), (CentralSelberg.singular n) ^ 2 ≤
              ∑ n ∈ (Finset.Icc 1 M).filter (fun n => p * q ∣ n ∧ Nat.Coprime n (A * B)),
                (CentralSelberg.singular n) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_pq (fun n _ _ => sq_nonneg (CentralSelberg.singular n))
          have h1 := mul_le_mul_of_nonneg_left (hsub_le.trans (hbd.trans
            (mul_le_mul_of_nonneg_right hspq2 (by unfold sqrt2; positivity))))
            (by positivity : 0 ≤ (1 : ℝ) / ((p : ℝ) * (q : ℝ)))
          have hrew : (1 : ℝ) / ((p : ℝ) * (q : ℝ)) *
              (16 * ((2 : ℝ) ^ 23 * Real.exp 18 * (N / ((p * q : ℕ) : ℝ)) / (((A * B : ℕ) : ℝ) / ((A * B).totient : ℝ)) +
                2 * Real.exp 27 * N / (Real.sqrt ((p * q : ℕ) : ℝ) * Real.sqrt (sqrt2 N)))) =
              16 * (2 : ℝ) ^ 23 * Real.exp 18 * (N / uAB A B) * (1 / ((p : ℝ) ^ 2)) * (1 / ((q : ℝ) ^ 2)) +
              32 * Real.exp 27 * (N / Real.sqrt (sqrt2 N)) *
                (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) * (1 / ((q : ℝ) * Real.sqrt (q : ℝ))) := by
            unfold uAB
            rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg p)]
            ring
          linarith
        calc (∑ q ∈ Pz.erase p, ∑ n ∈ NSset A B N,
              if p * q ∣ n then (1 : ℝ) / ((p : ℝ) * (q : ℝ)) * (CentralSelberg.singular n) ^ 2 else 0)
            ≤ ∑ q ∈ Pz.erase p,
                (16 * (2 : ℝ) ^ 23 * Real.exp 18 * (N / uAB A B) * (1 / ((p : ℝ) ^ 2)) * (1 / ((q : ℝ) ^ 2)) +
                 32 * Real.exp 27 * (N / Real.sqrt (sqrt2 N)) *
                   (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) * (1 / ((q : ℝ) * Real.sqrt (q : ℝ)))) :=
              Finset.sum_le_sum hinner_q
          _ ≤ ∑ q ∈ Pz,
                (16 * (2 : ℝ) ^ 23 * Real.exp 18 * (N / uAB A B) * (1 / ((p : ℝ) ^ 2)) * (1 / ((q : ℝ) ^ 2)) +
                 32 * Real.exp 27 * (N / Real.sqrt (sqrt2 N)) *
                   (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) * (1 / ((q : ℝ) * Real.sqrt (q : ℝ)))) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset p Pz) (fun _ _ _ => by unfold sqrt2; positivity)
          _ = 16 * (2 : ℝ) ^ 23 * Real.exp 18 * (N / uAB A B) * (1 / ((p : ℝ) ^ 2)) *
                (∑ q ∈ Pz, (1 : ℝ) / ((q : ℝ) ^ 2)) +
              32 * Real.exp 27 * (N / Real.sqrt (sqrt2 N)) * (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) *
                (∑ q ∈ Pz, (1 : ℝ) / ((q : ℝ) * Real.sqrt (q : ℝ))) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      calc (∑ p ∈ Pz, ∑ n ∈ NSset A B N, ∑ q ∈ Pz.erase p,
            if p * q ∣ n then (1 : ℝ) / ((p : ℝ) * (q : ℝ)) * (CentralSelberg.singular n) ^ 2 else 0)
          ≤ ∑ p ∈ Pz,
              (16 * (2 : ℝ) ^ 23 * Real.exp 18 * (N / uAB A B) * (1 / ((p : ℝ) ^ 2)) *
                (∑ q ∈ Pz, (1 : ℝ) / ((q : ℝ) ^ 2)) +
               32 * Real.exp 27 * (N / Real.sqrt (sqrt2 N)) * (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) *
                (∑ q ∈ Pz, (1 : ℝ) / ((q : ℝ) * Real.sqrt (q : ℝ)))) :=
            Finset.sum_le_sum hterm_pq
        _ = 16 * (2 : ℝ) ^ 23 * Real.exp 18 * (N / uAB A B) * (∑ p ∈ Pz, (1 : ℝ) / ((p : ℝ) ^ 2)) *
              (∑ q ∈ Pz, (1 : ℝ) / ((q : ℝ) ^ 2)) +
            32 * Real.exp 27 * (N / Real.sqrt (sqrt2 N)) * (∑ p ∈ Pz, (1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ))) *
              (∑ q ∈ Pz, (1 : ℝ) / ((q : ℝ) * Real.sqrt (q : ℝ))) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ 16 * (2 : ℝ) ^ 23 * Real.exp 18 * (N / uAB A B) * (2 / (z : ℝ)) * (2 / (z : ℝ)) +
            32 * Real.exp 27 * (N / Real.sqrt (sqrt2 N)) * 3 * 3 := by gcongr
        _ ≤ 16 * (2 : ℝ) ^ 23 * Real.exp 18 * (N / uAB A B) * (2 / (z : ℝ)) * (2 / (z : ℝ)) +
            288 * Real.exp 27 * ((2 : ℝ) ^ 28 * N / (uAB A B * (z : ℝ) ^ 2)) := by
            have := mul_le_mul_of_nonneg_left htail_conv (show 0 ≤ 288 * Real.exp 27 by positivity)
            linarith
        _ = ((2 : ℝ) ^ 29 * Real.exp 18 + 288 * (2 : ℝ) ^ 28 * Real.exp 27) * N / (uAB A B * (z : ℝ) ^ 2) := by ring
    -- Combine hdiag_le and hoff_le
    have hcomb := add_le_add hdiag_le hoff_le
    have hcoef : ((2 : ℝ) ^ 26 * Real.exp 18 + 24 * (2 : ℝ) ^ 28 * Real.exp 27) +
        ((2 : ℝ) ^ 29 * Real.exp 18 + 288 * (2 : ℝ) ^ 28 * Real.exp 27) ≤
        ((2 : ℝ) ^ 30 * Real.exp 18 + (2 : ℝ) ^ 37 * Real.exp 27) := by
      have he18 : 0 ≤ Real.exp 18 := (Real.exp_pos 18).le
      have he27 : 0 ≤ Real.exp 27 := (Real.exp_pos 27).le
      have h1 : (2 : ℝ) ^ 26 + (2 : ℝ) ^ 29 ≤ (2 : ℝ) ^ 30 := by norm_num
      have h2 : 24 * (2 : ℝ) ^ 28 + 288 * (2 : ℝ) ^ 28 ≤ (2 : ℝ) ^ 37 := by norm_num
      nlinarith
    have hnn : 0 ≤ N / (uAB A B * (z : ℝ) ^ 2) := by positivity
    calc (∑ n ∈ NSset A B N, ∑ p ∈ Pz,
            if p ∣ n then (1 : ℝ) / ((p : ℝ) ^ 2) * (CentralSelberg.singular n) ^ 2 else 0) +
          (∑ n ∈ NSset A B N, ∑ p ∈ Pz, ∑ q ∈ Pz.erase p,
            if p * q ∣ n then (1 : ℝ) / ((p : ℝ) * (q : ℝ)) * (CentralSelberg.singular n) ^ 2 else 0)
        ≤ (((2 : ℝ) ^ 26 * Real.exp 18 + 24 * (2 : ℝ) ^ 28 * Real.exp 27) +
            ((2 : ℝ) ^ 29 * Real.exp 18 + 288 * (2 : ℝ) ^ 28 * Real.exp 27)) *
            (N / (uAB A B * (z : ℝ) ^ 2)) := by
          linarith [show ((2 : ℝ) ^ 26 * Real.exp 18 + 24 * (2 : ℝ) ^ 28 * Real.exp 27) * N / (uAB A B * (z : ℝ) ^ 2) +
              ((2 : ℝ) ^ 29 * Real.exp 18 + 288 * (2 : ℝ) ^ 28 * Real.exp 27) * N / (uAB A B * (z : ℝ) ^ 2) =
              (((2 : ℝ) ^ 26 * Real.exp 18 + 24 * (2 : ℝ) ^ 28 * Real.exp 27) +
              ((2 : ℝ) ^ 29 * Real.exp 18 + 288 * (2 : ℝ) ^ 28 * Real.exp 27)) *
              (N / (uAB A B * (z : ℝ) ^ 2)) by ring]
      _ ≤ ((2 : ℝ) ^ 30 * Real.exp 18 + (2 : ℝ) ^ 37 * Real.exp 27) * (N / (uAB A B * (z : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hcoef hnn
      _ = ((2 : ℝ) ^ 30 * Real.exp 18 + (2 : ℝ) ^ 37 * Real.exp 27) * N / (uAB A B * (z : ℝ) ^ 2) := by ring
  -- Now combine hpt, hsig_sum, and sum_NS_singular_sq_le
  have hsing_sum := sum_NS_singular_sq_le hA hB hN hAB_le
  have hexp18_le : Real.exp 18 ≤ Real.exp 27 := Real.exp_le_exp.mpr (by norm_num)
  calc ∑ n ∈ NSset A B N, (S (A * B * n) - uAB A B * Sq (VAB z A B) n) ^ 2
      ≤ ∑ n ∈ NSset A B N, ((uAB A B) ^ 2 *
          (128 * (CentralSelberg.singular n) ^ 2 * (sigmaZ z n) ^ 2 +
           512 * (CentralSelberg.singular n) ^ 2 / ((z : ℝ) ^ 2))) :=
        Finset.sum_le_sum hpt
    _ = (uAB A B) ^ 2 * (128 * (∑ n ∈ NSset A B N, (CentralSelberg.singular n) ^ 2 * (sigmaZ z n) ^ 2) +
          512 / ((z : ℝ) ^ 2) * (∑ n ∈ NSset A B N, (CentralSelberg.singular n) ^ 2)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        congr 1; congr 1
        · refine Finset.sum_congr rfl fun _ _ => by ring
        · refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (uAB A B) ^ 2 * (128 * (((2 : ℝ) ^ 30 * Real.exp 18 + (2 : ℝ) ^ 37 * Real.exp 27) * N / (uAB A B * (z : ℝ) ^ 2)) +
          512 / ((z : ℝ) ^ 2) * (((2 : ℝ) ^ 23 * Real.exp 18 + (2 : ℝ) ^ 29 * Real.exp 27) * N / uAB A B)) := by gcongr
    _ = (128 * ((2 : ℝ) ^ 30 * Real.exp 18 + (2 : ℝ) ^ 37 * Real.exp 27) +
          512 * ((2 : ℝ) ^ 23 * Real.exp 18 + (2 : ℝ) ^ 29 * Real.exp 27)) *
          (N * uAB A B / ((z : ℝ) ^ 2)) := by
        field_simp [hu_pos.ne', hzR.ne']
    _ ≤ (2 : ℝ) ^ 46 * Real.exp 27 * (N * uAB A B / ((z : ℝ) ^ 2)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hpos : 0 ≤ Real.exp 27 := (Real.exp_pos 27).le
        have h1 : 128 * ((2 : ℝ) ^ 30 * Real.exp 18 + (2 : ℝ) ^ 37 * Real.exp 27) +
            512 * ((2 : ℝ) ^ 23 * Real.exp 18 + (2 : ℝ) ^ 29 * Real.exp 27) ≤
            (128 * ((2 : ℝ) ^ 30 + (2 : ℝ) ^ 37) + 512 * ((2 : ℝ) ^ 23 + (2 : ℝ) ^ 29)) * Real.exp 27 := by
          nlinarith
        have h2 : (128 * ((2 : ℝ) ^ 30 + (2 : ℝ) ^ 37) + 512 * ((2 : ℝ) ^ 23 + (2 : ℝ) ^ 29) : ℝ) ≤
            (2 : ℝ) ^ 46 := by norm_num
        nlinarith
    _ = (2 : ℝ) ^ 46 * Real.exp 27 * N * uAB A B / ((z : ℝ) ^ 2) := by ring

end
end KcDeviationSpcV2
