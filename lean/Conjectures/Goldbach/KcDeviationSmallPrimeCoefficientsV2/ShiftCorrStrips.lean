import Mathlib
import Conjectures.Goldbach.DynShiftSieve
import Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2.ShiftCorrCore

/-!
# Uniform Interval Selberg Bounds and Prime / Wheel Strip L2 Estimates

Provides:
1. Uniform 1-dim Selberg prime upper bound `card_prime_Ioc_le` and `sum_Ioc_wPrime_sq_le` on any `Ioc a (a + L)`.
2. Uniform 2-dim Selberg shifted-prime-pair upper bound `card_prime_pair_Ioc_le` and `sum_Ioc_wPrime_shift_le`.
3. `q`-sum bounds `sum_q_wPrime_sq_le`, `sum_q_wPrime_shift_le`.
4. Unified prime-strip L2 bound `sum_NS_Rw_prime_strip_l2` (covers full interval, ramps, and ultra-short intervals).
5. Unified wheel-strip L2 bound `sum_NS_Rw_wheel_strip_l2` (via `card_Ioc_coprime_le_blocks`).
-/

namespace KcDeviationSpcV2

open scoped BigOperators
open Finset KcDev.SingularWheel

noncomputable section

/-- Every positive integer `n` factors as `d * s^2` with `Squarefree d` and `1 ≤ d, s ≤ n`. -/
private lemma exists_sqfree_mul_sq (n : ℕ) (hn : 1 ≤ n) :
    ∃ d s : ℕ, Squarefree d ∧ 1 ≤ d ∧ 1 ≤ s ∧ n = d * s ^ 2 := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hsq : Squarefree m
    · exact ⟨m, 1, hsq, hn, le_rfl, by ring⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at hsq
      push Not at hsq
      obtain ⟨p, hpr, hpp⟩ := hsq
      have hp2 : 4 ≤ p * p := by have := hpr.two_le; nlinarith
      have hm'_pos : 1 ≤ m / (p * p) := Nat.div_pos (Nat.le_of_dvd hn hpp) (by omega)
      have hm'_lt : m / (p * p) < m := Nat.div_lt_self hn (by omega)
      obtain ⟨d, s, hd_sq, hd1, hs1, hdeq⟩ := ih (m / (p * p)) hm'_lt hm'_pos
      refine ⟨d, p * s, hd_sq, hd1, Nat.mul_pos hpr.pos hs1, ?_⟩
      calc m = p * p * (m / (p * p)) := (Nat.mul_div_cancel' hpp).symm
        _ = p * p * (d * s ^ 2) := by rw [hdeq]
        _ = d * (p * s) ^ 2 := by ring

/-- Elementary harmonic lower bound `Real.log (z + 1) ≤ ∑_{n=1}^z 1 / n`. -/
private lemma log_add_one_le_sum_inv (z : ℕ) :
    Real.log ((z : ℝ) + 1) ≤ ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ) := by
  induction z with
  | zero => simp
  | succ k ih =>
    have hI : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hI, Finset.sum_insert hnot]
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hstep : Real.log (((k + 1 : ℕ) : ℝ) + 1) - Real.log ((k : ℝ) + 1) ≤
        (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      rw [← Real.log_div (by positivity) hk1.ne']
      have hdiv : (((k + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) = 1 + 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hk1.ne']
      rw [hdiv]
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / ((k + 1 : ℕ) : ℝ) by positivity)
      linarith
    linarith

/-- Elementary telescoping bound `∑_{k=1}^z 1 / k^2 ≤ 2`. -/
private lemma sum_Icc_inv_sq_le_two (z : ℕ) :
    (∑ k ∈ Finset.Icc 1 z, (1 : ℝ) / ((k : ℝ) ^ 2)) ≤ 2 := by
  induction z with
  | zero => simp
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      have : Finset.Icc 1 1 = {1} := by decide
      rw [this, Finset.sum_singleton]; norm_num
    · have htel (K : ℕ) (hK : 1 ≤ K) :
          (∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / ((k : ℝ) ^ 2)) ≤ 2 - 1 / (K : ℝ) := by
        induction K, hK using Nat.le_induction with
        | base =>
          have : Finset.Icc 1 1 = {1} := by decide
          rw [this, Finset.sum_singleton]; norm_num
        | succ j hj ihj =>
          have hI : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : j + 1 ∉ Finset.Icc 1 j := by simp
          rw [hI, Finset.sum_insert hnot]
          have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
          have hterm : (1 : ℝ) / (((j + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) := by
            have h1 : 1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) = 1 / ((j : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
              push_cast; field_simp [hj0.ne', (show (j : ℝ) + 1 ≠ 0 by linarith)]; ring
            rw [h1, one_div_le_one_div (by positivity) (by positivity)]
            push_cast; nlinarith
          linarith
      have h := htel (m + 1) (by omega)
      linarith [show (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) by positivity]

/-- `primorial z` is squarefree for every `z : ℕ`. -/
private lemma squarefree_primorial_local (z : ℕ) : Squarefree (primorial z) := by
  have hpr : ∀ p ∈ (Finset.range (z + 1)).filter Nat.Prime, Nat.Prime p :=
    fun _ hp => (Finset.mem_filter.mp hp).2
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hpos : 0 < primorial z := primorial_pos z
  have hmem : p ∈ (primorial z).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, (dvd_mul_left p p).trans hpp, hpos.ne'⟩
  unfold primorial at hmem hpp
  rw [Nat.primeFactors_prod hpr] at hmem
  have hsplit : p * ∏ q ∈ ((Finset.range (z + 1)).filter Nat.Prime).erase p, q =
      ∏ q ∈ (Finset.range (z + 1)).filter Nat.Prime, q :=
    Finset.mul_prod_erase _ (fun q => q) hmem
  rw [← hsplit] at hpp
  have hdvd_rest : p ∣ ∏ q ∈ ((Finset.range (z + 1)).filter Nat.Prime).erase p, q :=
    (Nat.mul_dvd_mul_iff_left hp.pos).mp (by simpa [mul_comm] using hpp)
  have hcop : Nat.Coprime p (∏ q ∈ ((Finset.range (z + 1)).filter Nat.Prime).erase p, q) := by
    refine Nat.Coprime.prod_right fun q hq => ?_
    obtain ⟨hne, hqt⟩ := Finset.mem_erase.mp hq
    exact (Nat.coprime_primes hp (hpr q hqt)).mpr (Ne.symm hne)
  exact hp.ne_one (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hdvd_rest))

set_option maxHeartbeats 800000 in
/-- Uniform 1-dim Selberg prime upper bound on any interval `Ioc a (a + L)`:
`#{p ∈ Ioc a (a + L) : Nat.Prime p} ≤ 200 * L / Real.log L` for ALL `a : ℕ` and `2 ≤ L`. -/
theorem card_prime_Ioc_le (a L : ℕ) (hL : 2 ≤ L) :
    (((Finset.Ioc a (a + L)).filter Nat.Prime).card : ℝ) ≤ 200 * (L : ℝ) / Real.log (L : ℝ) := by
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hlogL_pos : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  by_cases hsmall : L < 2 ^ 18
  · have hcard : ((Finset.Ioc a (a + L)).filter Nat.Prime).card ≤ L := by
      have h := Finset.card_filter_le (Finset.Ioc a (a + L)) Nat.Prime
      rwa [Nat.card_Ioc, Nat.add_sub_cancel_left] at h
    have hlog_le : Real.log (L : ℝ) ≤ 200 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hL_le : (L : ℝ) ≤ Real.exp 200 := by
        calc (L : ℝ) ≤ (2 : ℝ) ^ 18 := by exact_mod_cast hsmall.le
          _ ≤ (Real.exp 1) ^ 18 := pow_le_pow_left₀ (by norm_num) h2e 18
          _ = Real.exp 18 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ Real.exp 200 := Real.exp_le_exp.mpr (by norm_num)
      have := Real.log_le_log hL_pos hL_le
      rwa [Real.log_exp] at this
    rw [le_div_iff₀ hlogL_pos]
    have hcR : (((Finset.Ioc a (a + L)).filter Nat.Prime).card : ℝ) ≤ (L : ℝ) := by exact_mod_cast hcard
    nlinarith
  · push Not at hsmall
    set r3 : ℝ := (L : ℝ) ^ ((1 : ℝ) / 3)
    have hr3_pos : 0 < r3 := Real.rpow_pos_of_pos hL_pos _
    have hr3_cube : r3 ^ 3 = (L : ℝ) := by
      dsimp only [r3]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]
      norm_num
    have hr3_ge : (64 : ℝ) ≤ r3 := by
      by_contra hlt; push Not at hlt
      have h1 := pow_lt_pow_left₀ hlt hr3_pos.le (by norm_num : 3 ≠ 0)
      rw [hr3_cube] at h1
      have h2 : (2 : ℝ) ^ 18 ≤ (L : ℝ) := by exact_mod_cast hsmall
      norm_num at h1 h2; linarith
    set z : ℕ := Nat.floor r3
    have hz64 : 64 ≤ z := Nat.le_floor hr3_ge
    have hz1 : 1 ≤ z := by omega
    have hz_le_r3 : (z : ℝ) ≤ r3 := Nat.floor_le hr3_pos.le
    have hr3_lt_z1 : r3 < (z : ℝ) + 1 := Nat.lt_floor_add_one r3
    set P : ℕ := primorial z
    have hP_sq : Squarefree P := squarefree_primorial_local z
    let s : BoundingSieve :=
      OAI.Problem337.PrimePairSieve.imageSieve (Finset.Ioc a (a + L)) id P hP_sq
        invDensity invDensity_isMultiplicative
        (fun p hp _ => by simp [invDensity, hp.ne_zero, hp.pos])
        (fun p hp _ => by
          simp only [invDensity, ArithmeticFunction.coe_mk, hp.ne_zero, ↓reduceIte]
          exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
    have hmass : s.totalMass = (L : ℝ) := by
      simp [s, OAI.Problem337.PrimePairSieve.imageSieve, Nat.card_Ioc]
    have hcard_le_sift :
        (((Finset.Ioc a (a + L)).filter Nat.Prime).card : ℝ) ≤ s.siftedSum + (z : ℝ) := by
      have hs_eq : s.siftedSum = (((Finset.Ioc a (a + L)).filter (fun m => P.Coprime (id m))).card : ℝ) :=
        OAI.Problem337.PrimePairSieve.imageSieve_siftedSum _ _ _ _ _ _ _ _
      rw [hs_eq]
      have hsplit : ((Finset.Ioc a (a + L)).filter Nat.Prime).card ≤
          ((Finset.Ioc a (a + L)).filter (fun m => P.Coprime m)).card + z := by
        have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.Ioc a (a + L)).filter Nat.Prime)
          (fun p => p ≤ z)
        have hle1 : (((Finset.Ioc a (a + L)).filter Nat.Prime).filter (fun p => p ≤ z)).card ≤ z := by
          have hsub : ((Finset.Ioc a (a + L)).filter Nat.Prime).filter (fun p => p ≤ z) ⊆ Finset.Icc 1 z := by
            intro p hp
            have hmem := Finset.mem_filter.mp hp
            exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hmem.1).2.one_le, hmem.2⟩
          have hc := Finset.card_le_card hsub
          rwa [Nat.card_Icc, Nat.add_sub_cancel] at hc
        have hle2 : (((Finset.Ioc a (a + L)).filter Nat.Prime).filter (fun p => ¬ p ≤ z)).card ≤
            ((Finset.Ioc a (a + L)).filter (fun m => P.Coprime m)).card := by
          refine Finset.card_le_card fun p hp => ?_
          have hmem := Finset.mem_filter.mp hp
          have hpI := (Finset.mem_filter.mp hmem.1).1
          have hpr := (Finset.mem_filter.mp hmem.1).2
          have hpgt : z < p := by omega
          refine Finset.mem_filter.mpr ⟨hpI, ?_⟩
          refine (hpr.coprime_iff_not_dvd.mpr fun hdvd => ?_).symm
          have := hpr.dvd_primorial_iff.mp hdvd
          omega
        omega
      exact_mod_cast hsplit
    have hs_rem : ∀ d ∈ P.divisors, |s.rem d| ≤ 1 := by
      intro d hd
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hd0 : d ≠ 0 := hd_pos.ne'
      have hrem_eq : s.rem d =
          ((((Finset.Ioc a (a + L)).filter (fun m => d ∣ m)).card : ℝ) - (L : ℝ) / (d : ℝ)) := by
        dsimp only [s]
        rw [OAI.Problem337.PrimePairSieve.imageSieve_rem]
        simp [id_eq, Nat.card_Ioc, invDensity, hd0, div_eq_mul_inv]
        ring
      rw [hrem_eq]
      have hcnt : ((Finset.Ioc a (a + L)).filter (fun m => d ∣ m)).card = (a + L) / d - a / d := by
        have hsub : (Finset.Ioc 0 a).filter (fun m => d ∣ m) ⊆
            (Finset.Ioc 0 (a + L)).filter (fun m => d ∣ m) :=
          Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right (Nat.le_add_right a L))
        have hsdiff : (Finset.Ioc 0 (a + L)).filter (fun m => d ∣ m) \
            (Finset.Ioc 0 a).filter (fun m => d ∣ m) = (Finset.Ioc a (a + L)).filter (fun m => d ∣ m) := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc]; omega
        have hadd := Finset.card_sdiff_add_card_eq_card hsub
        rw [hsdiff, Nat.Ioc_filter_dvd_card_eq_div (a + L) d, Nat.Ioc_filter_dvd_card_eq_div a d] at hadd
        omega
      rw [hcnt, Nat.cast_sub (Nat.div_le_div_right (Nat.le_add_right a L))]
      have hdR : (0 : ℝ) < d := by exact_mod_cast hd_pos
      have hbound (x : ℕ) : (x : ℝ) / (d : ℝ) - 1 < ((x / d : ℕ) : ℝ) ∧ ((x / d : ℕ) : ℝ) ≤ (x : ℝ) / (d : ℝ) := by
        refine ⟨?_, Nat.cast_div_le⟩
        have hdm := Nat.div_add_mod x d
        have hlt := Nat.mod_lt x hd_pos
        have hxR : (x : ℝ) = (d : ℝ) * ((x / d : ℕ) : ℝ) + ((x % d : ℕ) : ℝ) := by exact_mod_cast hdm.symm
        have hmodR : ((x % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast hlt
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hdR]; nlinarith
      have hb1 := hbound (a + L)
      have hb2 := hbound a
      have hcast : ((a + L : ℕ) : ℝ) / (d : ℝ) - (a : ℝ) / (d : ℝ) = (L : ℝ) / (d : ℝ) := by
        rw [Nat.cast_add]; ring
      rw [abs_le]; constructor <;> linarith
    have hs_err : s.errSum (BoundingSieve.lambdaSquared
        (OAI.Problem337.SelbergOptimal.optimalWeight s z)) ≤ (z : ℝ) ^ 2 := by
      have h1 := OAI.Problem337.SelbergError.errSum_lambdaSquared_le_sq s
        (OAI.Problem337.SelbergOptimal.optimalWeight s z) (fun _ => 1)
        (fun a1 ha1 b1 hb1 => by
          have hlcm : Nat.lcm a1 b1 ∈ P.divisors := by
            rw [Nat.mem_divisors] at ha1 hb1 ⊢
            exact ⟨Nat.lcm_dvd ha1.1 hb1.1, hP_sq.ne_zero⟩
          simpa using hs_rem (Nat.lcm a1 b1) hlcm)
      refine h1.trans ?_
      have hsum_le : ∑ d ∈ P.divisors, |OAI.Problem337.SelbergOptimal.optimalWeight s z d| * 1 ≤ (z : ℝ) := by
        have hterm (d : ℕ) (hd : d ∈ P.divisors) :
            |OAI.Problem337.SelbergOptimal.optimalWeight s z d| * 1 ≤ if d ≤ z then (1 : ℝ) else 0 := by
          rw [mul_one]
          by_cases hdz : d ≤ z
          · rw [ite_eq_left hdz]
            rw [OAI.Problem337.SelbergOptimal.optimalWeight_formula s z d (Nat.dvd_of_mem_divisors hd)]
            convert OAI.Problem337.SelbergOptimal.abs_normalized_complement_le_one s hz1 (Nat.dvd_of_mem_divisors hd) using 1
            unfold OAI.Problem337.SelbergOptimal.complementNormalizer
            congr 1; ring
          · rw [ite_eq_right hdz, OAI.Problem337.SelbergOptimal.optimalWeight_eq_zero_of_lt s (by omega), abs_zero]
        calc ∑ d ∈ P.divisors, |OAI.Problem337.SelbergOptimal.optimalWeight s z d| * 1
            ≤ ∑ d ∈ P.divisors, if d ≤ z then (1 : ℝ) else 0 := Finset.sum_le_sum hterm
          _ = ((P.divisors.filter (fun d => d ≤ z)).card : ℝ) := by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ (z : ℝ) := by
              have hsub : P.divisors.filter (fun d => d ≤ z) ⊆ Finset.Icc 1 z := fun d hd => by
                rw [Finset.mem_filter] at hd
                exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd.1, hd.2⟩
              have hc := Finset.card_le_card hsub
              rw [Nat.card_Icc, Nat.add_sub_cancel] at hc; exact_mod_cast hc
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hsum_le 2
    have hnorm_ge : Real.log (L : ℝ) / 6 ≤ OAI.Problem337.SelbergOptimal.normalizer s z := by
      have hselb_eq : ∀ d ∈ P.divisors, s.selbergTerms d = ((d.totient : ℝ))⁻¹ := by
        intro d hd
        rw [BoundingSieve.selbergTerms_apply]
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        have hd0 : d ≠ 0 := hd_pos.ne'
        change invDensity d * ∏ p ∈ d.primeFactors, (1 - invDensity p)⁻¹ = ((d.totient : ℝ))⁻¹
        simp only [invDensity, ArithmeticFunction.coe_mk, hd0, ↓reduceIte]
        have hprod_p : ∏ p ∈ d.primeFactors, (1 - if p = 0 then (0 : ℝ) else ((p : ℝ))⁻¹)⁻¹ =
            (d : ℝ) / (d.totient : ℝ) := by
          rw [nat_div_totient_eq_prod hd_pos]
          refine Finset.prod_congr rfl fun p hp => ?_
          have hpr := Nat.prime_of_mem_primeFactors hp
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
          rw [ite_eq_right hpr.ne_zero]
          field_simp [(show (p : ℝ) ≠ 0 by linarith), (show (p : ℝ) - 1 ≠ 0 by linarith)]
        rw [hprod_p]
        have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
        field_simp [hdR]
      have hsq_dvd_P : ∀ d ∈ (Finset.Icc 1 z).filter Squarefree, d ∈ P.divisors ∧ d ≤ z := by
        intro d hd
        obtain ⟨hdI, hdsq⟩ := Finset.mem_filter.mp hd
        obtain ⟨hd1, hdz⟩ := Finset.mem_Icc.mp hdI
        refine ⟨Nat.mem_divisors.mpr ⟨?_, hP_sq.ne_zero⟩, hdz⟩
        rw [← Nat.prod_primeFactors_of_squarefree hdsq]
        unfold P primorial
        refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hpd := Nat.le_of_dvd hd1 (Nat.dvd_of_mem_primeFactors hp)
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr⟩
      have hnorm_ge_sq :
          (∑ d ∈ (Finset.Icc 1 z).filter Squarefree, (1 : ℝ) / (d : ℝ)) ≤
          OAI.Problem337.SelbergOptimal.normalizer s z := by
        unfold OAI.Problem337.SelbergOptimal.normalizer
        have hsub : (Finset.Icc 1 z).filter Squarefree ⊆ P.divisors := fun d hd => (hsq_dvd_P d hd).1
        calc ∑ d ∈ (Finset.Icc 1 z).filter Squarefree, (1 : ℝ) / (d : ℝ)
            ≤ ∑ d ∈ (Finset.Icc 1 z).filter Squarefree,
                if d ≤ z then s.selbergTerms d else 0 := by
              refine Finset.sum_le_sum fun d hd => ?_
              have hmem := hsq_dvd_P d hd
              rw [ite_eq_left hmem.2, hselb_eq d hmem.1, one_div]
              have hd_pos : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
              exact inv_anti₀ (by exact_mod_cast Nat.totient_pos.mpr hd_pos)
                (by exact_mod_cast Nat.totient_le d)
          _ ≤ ∑ d ∈ P.divisors, if d ≤ z then s.selbergTerms d else 0 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun d hd _ => by
                split_ifs
                · rw [hselb_eq d hd]; positivity
                · exact le_rfl
      have hharm_le :
          (∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ)) ≤
          2 * (∑ d ∈ (Finset.Icc 1 z).filter Squarefree, (1 : ℝ) / (d : ℝ)) := by
        have hsq_sum : (∑ k ∈ Finset.Icc 1 z, (1 : ℝ) / ((k : ℝ) ^ 2)) ≤ 2 :=
          sum_Icc_inv_sq_le_two z
        have hmul :
            (∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ)) ≤
            (∑ d ∈ (Finset.Icc 1 z).filter Squarefree, (1 : ℝ) / (d : ℝ)) *
              (∑ k ∈ Finset.Icc 1 z, (1 : ℝ) / ((k : ℝ) ^ 2)) := by
          rw [Finset.sum_mul_sum, ← Finset.sum_product']
          have hf_ex : ∀ n ∈ Finset.Icc 1 z,
              ∃ x ∈ ((Finset.Icc 1 z).filter Squarefree) ×ˢ (Finset.Icc 1 z), n = x.1 * x.2 ^ 2 := by
            intro n hn
            obtain ⟨hn1, hnz⟩ := Finset.mem_Icc.mp hn
            obtain ⟨d, k, hdsq, hd1, hk1, hneq⟩ := exists_sqfree_mul_sq n hn1
            have hdz : d ≤ z := by nlinarith [show 1 ≤ k ^ 2 by nlinarith]
            have hkz : k ≤ z := by nlinarith [show k ≤ k ^ 2 by nlinarith]
            exact ⟨(d, k), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hdz⟩, hdsq⟩,
              Finset.mem_Icc.mpr ⟨hk1, hkz⟩⟩, hneq⟩
          choose g hg_mem hg_eq using hf_ex
          let F : ℕ → ℕ × ℕ := fun n => if h : n ∈ Finset.Icc 1 z then g n h else (1, 1)
          have hF_inj : Set.InjOn F (Finset.Icc 1 z : Set ℕ) := by
            intro n1 hn1 n2 hn2 heq
            have h1 : n1 ∈ Finset.Icc 1 z := hn1
            have h2 : n2 ∈ Finset.Icc 1 z := hn2
            dsimp only [F] at heq
            rw [dite_eq_left h1, dite_eq_left h2] at heq
            rw [hg_eq n1 h1, hg_eq n2 h2, heq]
          have hF_sub : (Finset.Icc 1 z).image F ⊆ ((Finset.Icc 1 z).filter Squarefree) ×ˢ (Finset.Icc 1 z) := by
            intro x hx
            obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
            dsimp only [F]; rw [dite_eq_left hn]; exact hg_mem n hn
          calc ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ)
              = ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / ((F n).1 : ℝ) * ((1 : ℝ) / (((F n).2 : ℝ) ^ 2)) := by
                refine Finset.sum_congr rfl fun n hn => ?_
                dsimp only [F]; rw [dite_eq_left hn]
                have h := hg_eq n hn
                have hcast : (n : ℝ) = ((g n hn).1 : ℝ) * ((g n hn).2 : ℝ) ^ 2 := by exact_mod_cast h
                rw [hcast]; ring
            _ = ∑ x ∈ (Finset.Icc 1 z).image F, (1 : ℝ) / (x.1 : ℝ) * ((1 : ℝ) / ((x.2 : ℝ) ^ 2)) :=
                (Finset.sum_image (f := fun x : ℕ × ℕ => (1 : ℝ) / (x.1 : ℝ) * ((1 : ℝ) / ((x.2 : ℝ) ^ 2)))
                  hF_inj).symm
            _ ≤ ∑ x ∈ ((Finset.Icc 1 z).filter Squarefree) ×ˢ (Finset.Icc 1 z),
                  (1 : ℝ) / (x.1 : ℝ) * ((1 : ℝ) / ((x.2 : ℝ) ^ 2)) :=
                Finset.sum_le_sum_of_subset_of_nonneg hF_sub (fun _ _ _ => by positivity)
        have hnn : 0 ≤ ∑ d ∈ (Finset.Icc 1 z).filter Squarefree, (1 : ℝ) / (d : ℝ) :=
          Finset.sum_nonneg fun _ _ => by positivity
        nlinarith
      have hlog_ge : Real.log (L : ℝ) / 3 ≤ Real.log ((z : ℝ) + 1) := by
        have h1 : Real.log r3 < Real.log ((z : ℝ) + 1) := Real.log_lt_log hr3_pos hr3_lt_z1
        have h2 : Real.log (L : ℝ) = 3 * Real.log r3 := by
          rw [← hr3_cube, Real.log_pow]; ring
        linarith
      have h3 := log_add_one_le_sum_inv z
      linarith
    have hs_selb := OAI.Problem337.SelbergOptimal.siftedSum_le s hz1
    rw [hmass] at hs_selb
    have hmain_le : (L : ℝ) / OAI.Problem337.SelbergOptimal.normalizer s z ≤ 6 * (L : ℝ) / Real.log (L : ℝ) := by
      calc (L : ℝ) / OAI.Problem337.SelbergOptimal.normalizer s z
          ≤ (L : ℝ) / (Real.log (L : ℝ) / 6) :=
            div_le_div_of_nonneg_left hL_pos.le (by positivity) hnorm_ge
        _ = 6 * (L : ℝ) / Real.log (L : ℝ) := by ring
    have herr_le : (z : ℝ) ^ 2 + (z : ℝ) ≤ 194 * (L : ℝ) / Real.log (L : ℝ) := by
      have hz2_le : (z : ℝ) ^ 2 + (z : ℝ) ≤ 2 * r3 ^ 2 := by
        have hz1' : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
        have h1 : (z : ℝ) ^ 2 ≤ r3 ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg z) hz_le_r3 2
        nlinarith
      have hlog_r3 : Real.log (L : ℝ) ≤ 3 * r3 := by
        have h1 : Real.log (L : ℝ) = 3 * Real.log r3 := by rw [← hr3_cube, Real.log_pow]; ring
        have h2 : Real.log r3 ≤ r3 := by linarith [Real.log_le_sub_one_of_pos hr3_pos]
        linarith
      rw [le_div_iff₀ hlogL_pos]
      calc ((z : ℝ) ^ 2 + (z : ℝ)) * Real.log (L : ℝ)
          ≤ (2 * r3 ^ 2) * (3 * r3) :=
            mul_le_mul hz2_le hlog_r3 hlogL_pos.le (by positivity)
        _ = 6 * r3 ^ 3 := by ring
        _ = 6 * (L : ℝ) := by rw [hr3_cube]
        _ ≤ 194 * (L : ℝ) := by linarith
    have hsum_eq : 6 * (L : ℝ) / Real.log (L : ℝ) + 194 * (L : ℝ) / Real.log (L : ℝ) =
        200 * (L : ℝ) / Real.log (L : ℝ) := by ring
    linarith [hcard_le_sift, hs_selb, hs_err, hmain_le, herr_le, hsum_eq]

/-- Weighted 1-dim prime diagonal sum on `Ioc a (a + L)`. -/
lemma sum_Ioc_wPrime_sq_le {a L b : ℕ} (hL : 2 ≤ L) (hb : 2 ≤ b) (hab : a + L ≤ b) :
    (∑ p ∈ Finset.Ioc a (a + L), (wPrime p) ^ 2) ≤
      200 * (L : ℝ) * (Real.log (b : ℝ)) ^ 2 / Real.log (L : ℝ) := by
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
  calc ∑ p ∈ Finset.Ioc a (a + L), (wPrime p) ^ 2
      ≤ ∑ p ∈ (Finset.Ioc a (a + L)).filter Nat.Prime, (Real.log (b : ℝ)) ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun p hp => ?_
        have hpb : (p : ℝ) ≤ (b : ℝ) := by
          exact_mod_cast (Finset.mem_Ioc.mp hp).2.trans hab
        by_cases hpr : Nat.Prime p
        · rw [ite_eq_left hpr]
          exact pow_le_pow_left₀ (wPrime_nonneg p) (wPrime_le_log hb1 hpb) 2
        · rw [ite_eq_right hpr]; unfold wPrime; simp [hpr]
    _ = (((Finset.Ioc a (a + L)).filter Nat.Prime).card : ℝ) * (Real.log (b : ℝ)) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (200 * (L : ℝ) / Real.log (L : ℝ)) * (Real.log (b : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right (card_prime_Ioc_le a L hL) (sq_nonneg _)
    _ = 200 * (L : ℝ) * (Real.log (b : ℝ)) ^ 2 / Real.log (L : ℝ) := by ring

/-! ### Uniform 2-dim Selberg Shifted-Prime-Pair Bound on Any `Ioc a (a + L)` -/

private def shiftSieveOn (a d T P : ℕ) (he : 2 ∣ d) (hP : Squarefree P) : BoundingSieve :=
  Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337.PrimePairSieve.imageSieve
    (Finset.Ico (a + d) (a + d + T)) (fun t => t * (t - d)) P hP
    (Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337.goldbachSieveDensity d)
    (Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337.goldbachSieveDensity_isMultiplicative d)
    (fun p hp _ => Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337.goldbachSieveDensity_prime_pos d p hp)
    (fun p hp _ => Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337.goldbachSieveDensity_prime_lt_one d p hp (fun _ => he))

private lemma shiftSieveOn_remainder (a d T P j : ℕ) (he : 2 ∣ d) (hP : Squarefree P) [NeZero j] :
    |(shiftSieveOn a d T P he hP).rem j| ≤
      Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337.goldbachSieveRootCount d j := by
  classical
  have hf : (Finset.Ico (a + d) (a + d + T)).filter (fun t => j ∣ t * (t - d)) =
      (Finset.Ico (a + d) (a + d + T)).filter (fun t : ℕ => (t : ZMod j) * ((d : ZMod j) - t) = 0) := by
    apply Finset.filter_congr
    intro t ht
    have hd : d ≤ t := by have := (Finset.mem_Ico.mp ht).1; omega
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_sub hd]
    constructor <;> intro h <;> linear_combination -h
  unfold shiftSieveOn
  rw [Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337.PrimePairSieve.imageSieve_rem,
    hf, Nat.card_Ico, Nat.add_sub_cancel_left]
  have h := Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337.zmod_predicate_Ico_discrepancy
    j (fun x : ZMod j => x * ((d : ZMod j) - x) = 0) (a + d) T
  rw [← Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337.goldbachSieveRootCount_eq_filter_card] at h
  simpa only [Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337.goldbachSieveDensity_apply,
    div_mul_eq_mul_div, ← mul_div_assoc, mul_comm] using h

private lemma shiftSieveOn_sifted_bound (a d T P z : ℕ) (he : 2 ∣ d) (hP : Squarefree P) (hz : 1 ≤ z) :
    (((Finset.Ico (a + d) (a + d + T)).filter (fun t => P.Coprime (t * (t - d)))).card : ℝ) ≤
      (T : ℝ) / Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337.GoldbachSelberg.denominator d P z +
      (z : ℝ) ^ 2 * (1 + Real.log z) ^ 4 := by
  let s := shiftSieveOn a d T P he hP
  have hnorm :
      Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337.SelbergOptimal.normalizer s z =
      Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337.GoldbachSelberg.denominator d P z := by
    unfold Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337.SelbergOptimal.normalizer
      Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337.GoldbachSelberg.denominator
    apply Finset.sum_congr rfl
    intro l _
    rw [BoundingSieve.selbergTerms_apply]
    rfl
  have h := Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337.SelbergOptimal.siftedSum_le_log_error s hz (by
    intro a1 ha1 b1 hb1
    change a1 ∈ P.divisors at ha1
    change b1 ∈ P.divisors at hb1
    let : NeZero a1 := ⟨(Nat.pos_of_mem_divisors ha1).ne'⟩
    let : NeZero b1 := ⟨(Nat.pos_of_mem_divisors hb1).ne'⟩
    let : NeZero (a1.lcm b1) := ⟨Nat.lcm_ne_zero (NeZero.ne a1) (NeZero.ne b1)⟩
    have ha' := Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337.goldbachSieveRootCount_le_two_pow
      d a1 (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha1))
    have hb' := Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337.goldbachSieveRootCount_le_two_pow
      d b1 (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hb1))
    calc _ ≤ (Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337.goldbachSieveRootCount d (a1.lcm b1) : ℝ) :=
          shiftSieveOn_remainder a d T P _ he hP
      _ ≤ _ := by
          exact_mod_cast (Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337.goldbachSieveRootCount_lcm_le
            d a1 b1).trans (Nat.mul_le_mul ha' hb'))
  rw [hnorm] at h
  have hs : s.siftedSum = _ :=
    Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337.PrimePairSieve.imageSieve_siftedSum _ _ _ _ _ _ _ _
  rw [hs] at h
  have hm : s.totalMass = (T : ℝ) := by
    change ((Finset.Ico (a + d) (a + d + T)).card : ℝ) = (T : ℝ); simp
  rwa [hm] at h

private lemma dyn_singular_eq (d : ℕ) :
    Conjectures.Goldbach.ShiftPairSieve.Foundation.CentralSelberg.singular d = CentralSelberg.singular d := rfl

/-- Uniform 2-dim Selberg upper bound for shifted prime pairs `(p, p + d)` in ANY interval `Ioc a (a + L)`. -/
theorem card_prime_pair_Ioc_le :
    ∃ C_pair : ℝ, 0 < C_pair ∧ ∀ (a L d : ℕ), 2 ≤ L → 0 < d → 2 ∣ d →
      (((Finset.Ioc a (a + L)).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + d))).card : ℝ) ≤
        C_pair * (L : ℝ) * CentralSelberg.singular d / (Real.log (L : ℝ)) ^ 2 := by
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.mp
    Conjectures.Goldbach.ShiftPairSieve.Foundation.CentralSelberg.scales
  let C_pair : ℝ := max 12306 ((Real.log (max L0 2 : ℕ)) ^ 2 + 1)
  refine ⟨C_pair, by positivity, fun a L d hL hd he => ?_⟩
  have hlogL_pos : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  by_cases hbig : L0 ≤ L
  · obtain ⟨y, hy, hlog, herr⟩ := hL0 L hbig
    set P := primorial y
    have hP_sq : Squarefree P := squarefree_primorial_local y
    have hz : 1 ≤ y ^ 8 := Nat.one_le_pow _ _ (by omega)
    let D := Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337.GoldbachSelberg.denominator d P (y ^ 8)
    have hD : 0 < D :=
      Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337.GoldbachSelberg.denominator_pos d P he hP_sq hz
    have hsing := CentralSelberg.singular_one_le d
    have hDen : (Real.log (L : ℝ)) ^ 2 ≤ 4096 * CentralSelberg.singular d * D := by
      have hsq := pow_le_pow_left₀ hlogL_pos.le hlog 2
      have hEu := Conjectures.Goldbach.ShiftPairSieve.Foundation.CentralSelberg.euler_mass d y he hd
      have hcut := Conjectures.Goldbach.ShiftPairSieve.Foundation.CentralSelberg.retained d y he hy
      rw [dyn_singular_eq] at hEu
      change _ ≤ 2 * CentralSelberg.singular d *
        Conjectures.Goldbach.ShiftPairSieve.Foundation.CentralSelberg.mass d y at hEu
      change Conjectures.Goldbach.ShiftPairSieve.Foundation.CentralSelberg.mass d y ≤ 2 * D at hcut
      nlinarith only [hsq, hEu, mul_le_mul_of_nonneg_left hcut (a := CentralSelberg.singular d) (by linarith)]
    have hcard_le_sift :
        (((Finset.Ioc a (a + L)).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + d))).card : ℝ) ≤
        (((Finset.Ico ((a + 1) + d) ((a + 1) + d + L)).filter
          (fun t => P.Coprime (t * (t - d)))).card : ℝ) + (y : ℝ) := by
      have h1 := Finset.card_filter_add_card_filter_not
        (s := (Finset.Ioc a (a + L)).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + d))) (fun p => p ≤ y)
      have hsmall : (((Finset.Ioc a (a + L)).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + d))).filter
          (fun p => p ≤ y)).card ≤ y := by
        have hsub : ((Finset.Ioc a (a + L)).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + d))).filter
            (fun p => p ≤ y) ⊆ Finset.Icc 1 y := by
          intro p hp
          have hm := Finset.mem_filter.mp hp
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hm.1).2.1.one_le, hm.2⟩
        have hc := Finset.card_le_card hsub
        rwa [Nat.card_Icc, Nat.add_sub_cancel] at hc
      have hlarge : (((Finset.Ioc a (a + L)).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + d))).filter
          (fun p => ¬ p ≤ y)).card ≤
          ((Finset.Ico ((a + 1) + d) ((a + 1) + d + L)).filter (fun t => P.Coprime (t * (t - d)))).card := by
        refine Finset.card_le_card_of_injOn (fun p => p + d) ?_ ?_
        · intro p hp
          have hm := Finset.mem_filter.mp hp
          have h1' := Finset.mem_filter.mp hm.1
          obtain ⟨hp1, hp2⟩ := Finset.mem_Ioc.mp h1'.1
          obtain ⟨hpr1, hpr2⟩ := h1'.2
          have hpgt : y < p := by omega
          dsimp only
          refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
          rw [Nat.add_sub_cancel]
          have hc1 : Nat.Coprime P (p + d) :=
            (hpr2.coprime_iff_not_dvd.mpr fun hdv => by
              have := hpr2.dvd_primorial_iff.mp hdv; omega).symm
          have hc2 : Nat.Coprime P p :=
            (hpr1.coprime_iff_not_dvd.mpr fun hdv => by
              have := hpr1.dvd_primorial_iff.mp hdv; omega).symm
          exact hc1.mul_right hc2
        · intro p1 _ p2 _ heq; dsimp only at heq; omega
      exact_mod_cast (show ((Finset.Ioc a (a + L)).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + d))).card ≤
        ((Finset.Ico ((a + 1) + d) ((a + 1) + d + L)).filter (fun t => P.Coprime (t * (t - d)))).card + y by omega)
    have hs := shiftSieveOn_sifted_bound (a + 1) d L P (y ^ 8) he hP_sq hz
    have hK : (((Finset.Ioc a (a + L)).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + d))).card : ℝ) ≤
        (L : ℝ) / D + (((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + (y : ℝ)) := by
      linarith
    have hmain : ((L : ℝ) / D) * (Real.log (L : ℝ)) ^ 2 ≤ 4096 * (L : ℝ) * CentralSelberg.singular d := by
      calc ((L : ℝ) / D) * (Real.log (L : ℝ)) ^ 2
          ≤ ((L : ℝ) / D) * (4096 * CentralSelberg.singular d * D) :=
            mul_le_mul_of_nonneg_left hDen (by positivity)
        _ = 4096 * (L : ℝ) * CentralSelberg.singular d := by field_simp [hD.ne']
    have hC1 : (12306 : ℝ) ≤ C_pair := le_max_left _ _
    rw [le_div_iff₀ (sq_pos_of_pos hlogL_pos)]
    have hK' := mul_le_mul_of_nonneg_right hK (sq_nonneg (Real.log (L : ℝ)))
    have hLsing := mul_le_mul_of_nonneg_left hsing (Nat.cast_nonneg (α := ℝ) L)
    nlinarith only [hmain, hK', herr, hLsing, hC1,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) y) (sq_nonneg (Real.log (L : ℝ))),
      show (0 : ℝ) ≤ (L : ℝ) * CentralSelberg.singular d by positivity]
  · have hcard : ((Finset.Ioc a (a + L)).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + d))).card ≤ L := by
      have h := Finset.card_filter_le (Finset.Ioc a (a + L)) (fun p => Nat.Prime p ∧ Nat.Prime (p + d))
      rwa [Nat.card_Ioc, Nat.add_sub_cancel_left] at h
    have hlog_le : Real.log (L : ℝ) ≤ Real.log ((max L0 2 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < L)) (by exact_mod_cast (by omega : L ≤ max L0 2))
    have hlog_sq : (Real.log (L : ℝ)) ^ 2 ≤ C_pair := by
      have h1 := pow_le_pow_left₀ hlogL_pos.le hlog_le 2
      have h2 : (Real.log ((max L0 2 : ℕ) : ℝ)) ^ 2 + 1 ≤ C_pair := le_max_right _ _
      linarith
    have hsing := CentralSelberg.singular_one_le d
    rw [le_div_iff₀ (sq_pos_of_pos hlogL_pos)]
    have hcR : (((Finset.Ioc a (a + L)).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + d))).card : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast hcard
    have hLsing : (L : ℝ) ≤ (L : ℝ) * CentralSelberg.singular d := by
      nlinarith [Nat.cast_nonneg (α := ℝ) L]
    nlinarith [sq_nonneg (Real.log (L : ℝ)), show (0 : ℝ) ≤ C_pair by positivity]

/-- Weighted shifted-prime-pair upper bound on `Ioc a (a + L)`. -/
lemma sum_Ioc_wPrime_shift_le {C_pair : ℝ}
    (hC : ∀ (a L d : ℕ), 2 ≤ L → 0 < d → 2 ∣ d →
      (((Finset.Ioc a (a + L)).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + d))).card : ℝ) ≤
        C_pair * (L : ℝ) * CentralSelberg.singular d / (Real.log (L : ℝ)) ^ 2)
    {a L d b : ℕ} (hL : 2 ≤ L) (hd : 0 < d) (he : 2 ∣ d) (hb : 2 ≤ b) (hab : a + L + d ≤ b) :
    (∑ p ∈ Finset.Ioc a (a + L), wPrime p * wPrime (p + d)) ≤
      C_pair * (L : ℝ) * CentralSelberg.singular d * (Real.log (b : ℝ)) ^ 2 / (Real.log (L : ℝ)) ^ 2 := by
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
  calc ∑ p ∈ Finset.Ioc a (a + L), wPrime p * wPrime (p + d)
      ≤ ∑ p ∈ (Finset.Ioc a (a + L)).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + d)),
          (Real.log (b : ℝ)) ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun p hp => ?_
        have hp_le : p ≤ a + L := (Finset.mem_Ioc.mp hp).2
        by_cases hpr : Nat.Prime p ∧ Nat.Prime (p + d)
        · rw [ite_eq_left hpr]
          have h1 : wPrime p ≤ Real.log (b : ℝ) := wPrime_le_log hb1 (by exact_mod_cast (by omega : p ≤ b))
          have h2 : wPrime (p + d) ≤ Real.log (b : ℝ) := wPrime_le_log hb1 (by exact_mod_cast (by omega : p + d ≤ b))
          rw [pow_two]
          exact mul_le_mul h1 h2 (wPrime_nonneg _) (Real.log_nonneg hb1)
        · rw [ite_eq_right hpr]
          by_cases h1 : Nat.Prime p
          · have h2 : ¬ Nat.Prime (p + d) := fun h => hpr ⟨h1, h⟩
            unfold wPrime; simp [h2]
          · unfold wPrime; simp [h1]
    _ = (((Finset.Ioc a (a + L)).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + d))).card : ℝ) *
          (Real.log (b : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C_pair * (L : ℝ) * CentralSelberg.singular d / (Real.log (L : ℝ)) ^ 2) *
          (Real.log (b : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right (hC a L d hL hd he) (sq_nonneg _)
    _ = C_pair * (L : ℝ) * CentralSelberg.singular d * (Real.log (b : ℝ)) ^ 2 / (Real.log (L : ℝ)) ^ 2 := by ring

/-! ### `q`-sum Bounds and Strip / Trivial L2 Bounds for `R^∓` and `W^∓` -/

/-- Upper bound for the `q`-diagonal sum `∑_{q=1}^{Qmax} (wPrime q)^2 ≤ 1000 * (N / B) * log(3 N)`. -/
lemma sum_q_wPrime_sq_le {B : ℕ} {N : ℝ} (hB : 0 < B) (hN : 3 ≤ N) (hB_le : (B : ℝ) ≤ Real.sqrt N) :
    let Qmax : ℕ := Nat.floor (3 * N / (B : ℝ)) + 1
    (∑ q ∈ Finset.Icc 1 Qmax, (wPrime q) ^ 2) ≤ 1000 * (N / (B : ℝ)) * Real.log (3 * N) := by
  intro Qmax
  have hN0 : 0 < N := by linarith
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hQ_ge_sqrt : 3 * Real.sqrt N ≤ (Qmax : ℝ) := by
    have h1 : 3 * Real.sqrt N ≤ 3 * N / (B : ℝ) := by
      rw [le_div_iff₀ hBR]
      have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
      nlinarith [mul_le_mul_of_nonneg_left hB_le (Real.sqrt_nonneg N)]
    have h2 : 3 * N / (B : ℝ) < (Qmax : ℝ) := by dsimp only [Qmax]; push_cast; exact Nat.lt_floor_add_one _
    linarith
  have hQ2 : 2 ≤ Qmax := by
    have hsq : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by linarith)
    exact_mod_cast (by linarith : (2 : ℝ) ≤ (Qmax : ℝ))
  have hQ_le : (Qmax : ℝ) ≤ 4 * (N / (B : ℝ)) := by
    have h1 : 1 ≤ N / (B : ℝ) := by
      rw [one_le_div hBR]
      have : Real.sqrt N ≤ N := by
        calc Real.sqrt N ≤ Real.sqrt (N ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = N := Real.sqrt_sq hN0.le
      linarith
    have h2 : ((Nat.floor (3 * N / (B : ℝ)) : ℕ) : ℝ) ≤ 3 * N / (B : ℝ) := Nat.floor_le (by positivity)
    dsimp only [Qmax]; push_cast; linarith [show 3 * N / (B : ℝ) = 3 * (N / (B : ℝ)) by ring]
  have hlogQ_le : Real.log (Qmax : ℝ) ≤ 5 / 4 * Real.log (3 * N) := by
    have hQ_le_4N : (Qmax : ℝ) ≤ 4 * N := by
      have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
      have : N / (B : ℝ) ≤ N := div_le_self hN0.le hB1
      linarith
    have h4N : 4 * N ≤ (3 * N) ^ (5 / 4 : ℝ) := by
      have h3N : (9 : ℝ) ≤ 3 * N := by linarith
      have h14 : (4 / 3 : ℝ) ≤ (3 * N) ^ ((1 : ℝ) / 4) := by
        by_contra hlt; push Not at hlt
        have hpow := pow_lt_pow_left₀ hlt (Real.rpow_nonneg (by linarith) _) (by norm_num : 4 ≠ 0)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)] at hpow
        norm_num at hpow; linarith
      calc 4 * N = (4 / 3) * (3 * N) := by ring
        _ ≤ (3 * N) ^ ((1 : ℝ) / 4) * (3 * N) ^ (1 : ℝ) := by
            rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right h14 (by linarith)
        _ = (3 * N) ^ (5 / 4 : ℝ) := by rw [← Real.rpow_add (by linarith)]; norm_num
    have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < Qmax)) (hQ_le_4N.trans h4N)
    rwa [Real.log_rpow (by linarith)] at h1
  have hI : Finset.Icc 1 Qmax = Finset.Ioc 0 Qmax := by ext x; simp; omega
  rw [hI]
  have hbound := sum_Ioc_wPrime_sq_le (a := 0) (L := Qmax) (b := Qmax) hQ2 hQ2 (by omega)
  simp only [zero_add] at hbound
  have hlogQ_pos : 0 < Real.log (Qmax : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Qmax by omega))
  have hsimp : 200 * (Qmax : ℝ) * (Real.log (Qmax : ℝ)) ^ 2 / Real.log (Qmax : ℝ) =
      200 * (Qmax : ℝ) * Real.log (Qmax : ℝ) := by field_simp [hlogQ_pos.ne']
  rw [hsimp] at hbound
  calc ∑ q ∈ Finset.Ioc 0 Qmax, (wPrime q) ^ 2
      ≤ 200 * (Qmax : ℝ) * Real.log (Qmax : ℝ) := hbound
    _ ≤ 200 * (4 * (N / (B : ℝ))) * (5 / 4 * Real.log (3 * N)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hQ_le (by norm_num)) hlogQ_le hlogQ_pos.le (by positivity)
    _ = 1000 * (N / (B : ℝ)) * Real.log (3 * N) := by ring

/-- Submultiplicativity of `CentralSelberg.singular`. -/
private lemma singular_mul_le_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    CentralSelberg.singular (a * b) ≤ CentralSelberg.singular a * CentralSelberg.singular b := by
  unfold CentralSelberg.singular
  have hsub : (a * b).primeFactors.filter (fun p => 2 < p) ⊆
      a.primeFactors.filter (fun p => 2 < p) ∪ b.primeFactors.filter (fun p => 2 < p) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_union, Nat.mem_primeFactors] at hp ⊢
    rcases hp.1.1.dvd_mul.mp hp.1.2.1 with h1 | h2
    · left; exact ⟨⟨hp.1.1, h1, ha.ne'⟩, hp.2⟩
    · right; exact ⟨⟨hp.1.1, h2, hb.ne'⟩, hp.2⟩
  have hge1 : ∀ p : ℕ, 2 < p → (1 : ℝ) ≤ 1 + 1 / ((p : ℝ) - 2) := fun p hp => by
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    linarith [div_nonneg zero_le_one (show (0 : ℝ) ≤ (p : ℝ) - 2 by linarith)]
  have h1 : ∏ p ∈ (a * b).primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2)) ≤
      ∏ p ∈ a.primeFactors.filter (fun p => 2 < p) ∪ b.primeFactors.filter (fun p => 2 < p),
        (1 + 1 / ((p : ℝ) - 2)) := by
    rw [← Finset.prod_sdiff hsub]
    have hge : 1 ≤ ∏ p ∈ (a.primeFactors.filter (fun p => 2 < p) ∪
        b.primeFactors.filter (fun p => 2 < p)) \ (a * b).primeFactors.filter (fun p => 2 < p),
        (1 + 1 / ((p : ℝ) - 2)) := by
      refine one_le_prod_real _ _ fun p hp => ?_
      rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hp).1 with h | h <;>
        exact hge1 p (Finset.mem_filter.mp h).2
    have hnn : 0 ≤ ∏ p ∈ (a * b).primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2)) :=
      Finset.prod_nonneg fun p hp => by linarith [hge1 p (Finset.mem_filter.mp hp).2]
    nlinarith
  have h2 := Finset.prod_union_inter (s₁ := a.primeFactors.filter (fun p => 2 < p))
    (s₂ := b.primeFactors.filter (fun p => 2 < p)) (f := fun p => 1 + 1 / ((p : ℝ) - 2))
  have hinter : 1 ≤ ∏ p ∈ a.primeFactors.filter (fun p => 2 < p) ∩
      b.primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2)) :=
    one_le_prod_real _ _ fun p hp => hge1 p (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).2
  have hnn : 0 ≤ ∏ p ∈ a.primeFactors.filter (fun p => 2 < p) ∪
      b.primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2)) :=
    Finset.prod_nonneg fun p hp => by
      rcases Finset.mem_union.mp hp with h | h <;> linarith [hge1 p (Finset.mem_filter.mp h).2]
  nlinarith

/-- Upper bound for the `q`-shift sum `∑_{q=1}^{Qmax - A*k} wPrime q * wPrime (q + A*k)`. -/
lemma sum_q_wPrime_shift_le {C_pair : ℝ} (hC0 : 0 < C_pair)
    (hC : ∀ (a L d : ℕ), 2 ≤ L → 0 < d → 2 ∣ d →
      (((Finset.Ioc a (a + L)).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + d))).card : ℝ) ≤
        C_pair * (L : ℝ) * CentralSelberg.singular d / (Real.log (L : ℝ)) ^ 2)
    {A B k : ℕ} {N : ℝ} (hA : 0 < A) (hB : 0 < B) (hN : 3 ≤ N)
    (hB_le : (B : ℝ) ≤ Real.sqrt N) (hk : 1 ≤ k) (hkeven : 2 ∣ k) :
    let Qmax : ℕ := Nat.floor (3 * N / (B : ℝ)) + 1
    (∑ q ∈ Finset.Icc 1 (Qmax - A * k), wPrime q * wPrime (q + A * k)) ≤
      4 * C_pair * Real.exp 2 * (N / (B : ℝ)) * ((A : ℝ) / (A.totient : ℝ)) *
        CentralSelberg.singular k := by
  intro Qmax
  have hN0 : 0 < N := by linarith
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  by_cases hAk_gt : Qmax < A * k
  · have hsub0 : Qmax - A * k = 0 := Nat.sub_eq_zero_of_le hAk_gt.le
    rw [hsub0]
    have hemp : Finset.Icc 1 0 = ∅ := by decide
    rw [hemp, Finset.sum_empty]
    have : 0 ≤ CentralSelberg.singular k := by linarith [CentralSelberg.singular_one_le k]
    positivity
  · push Not at hAk_gt
    have hQ_ge_sqrt : 3 * Real.sqrt N ≤ (Qmax : ℝ) := by
      have h1 : 3 * Real.sqrt N ≤ 3 * N / (B : ℝ) := by
        rw [le_div_iff₀ hBR]
        have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
        nlinarith [mul_le_mul_of_nonneg_left hB_le (Real.sqrt_nonneg N)]
      have h2 : 3 * N / (B : ℝ) < (Qmax : ℝ) := by dsimp only [Qmax]; push_cast; exact Nat.lt_floor_add_one _
      linarith
    have hQ2 : 2 ≤ Qmax := by
      have hsq : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by linarith)
      exact_mod_cast (by linarith : (2 : ℝ) ≤ (Qmax : ℝ))
    have hQ_le : (Qmax : ℝ) ≤ 4 * (N / (B : ℝ)) := by
      have h1 : 1 ≤ N / (B : ℝ) := by
        rw [one_le_div hBR]
        have : Real.sqrt N ≤ N := by
          calc Real.sqrt N ≤ Real.sqrt (N ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            _ = N := Real.sqrt_sq hN0.le
        linarith
      have h2 : ((Nat.floor (3 * N / (B : ℝ)) : ℕ) : ℝ) ≤ 3 * N / (B : ℝ) := Nat.floor_le (by positivity)
      dsimp only [Qmax]; push_cast; linarith [show 3 * N / (B : ℝ) = 3 * (N / (B : ℝ)) by ring]
    have hlogQ_pos : 0 < Real.log (Qmax : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Qmax by omega))
    have hsub : Finset.Icc 1 (Qmax - A * k) ⊆ Finset.Ioc 0 Qmax := by
      intro q hq; rw [Finset.mem_Icc] at hq; rw [Finset.mem_Ioc]; omega
    have h1 : (∑ q ∈ Finset.Icc 1 (Qmax - A * k), wPrime q * wPrime (q + A * k)) ≤
        (((Finset.Ioc 0 Qmax).filter (fun q => Nat.Prime q ∧ Nat.Prime (q + A * k))).card : ℝ) *
          (Real.log (Qmax : ℝ)) ^ 2 := by
      have hQ1 : (1 : ℝ) ≤ (Qmax : ℝ) := by exact_mod_cast (by omega : 1 ≤ Qmax)
      calc ∑ q ∈ Finset.Icc 1 (Qmax - A * k), wPrime q * wPrime (q + A * k)
          ≤ ∑ q ∈ (Finset.Icc 1 (Qmax - A * k)).filter (fun q => Nat.Prime q ∧ Nat.Prime (q + A * k)),
              (Real.log (Qmax : ℝ)) ^ 2 := by
            rw [Finset.sum_filter]
            refine Finset.sum_le_sum fun q hq => ?_
            have hqle := (Finset.mem_Icc.mp hq).2
            by_cases hpr : Nat.Prime q ∧ Nat.Prime (q + A * k)
            · rw [ite_eq_left hpr, pow_two]
              exact mul_le_mul
                (wPrime_le_log hQ1 (by exact_mod_cast (by omega : q ≤ Qmax)))
                (wPrime_le_log hQ1 (by exact_mod_cast (by omega : q + A * k ≤ Qmax)))
                (wPrime_nonneg _) (Real.log_nonneg hQ1)
            · rw [ite_eq_right hpr]
              by_cases h1' : Nat.Prime q
              · have h2' : ¬ Nat.Prime (q + A * k) := fun h => hpr ⟨h1', h⟩
                unfold wPrime; simp [h2']
              · unfold wPrime; simp [h1']
        _ ≤ ∑ _q ∈ (Finset.Ioc 0 Qmax).filter (fun q => Nat.Prime q ∧ Nat.Prime (q + A * k)),
              (Real.log (Qmax : ℝ)) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hsub) (fun _ _ _ => sq_nonneg _)
        _ = (((Finset.Ioc 0 Qmax).filter (fun q => Nat.Prime q ∧ Nat.Prime (q + A * k))).card : ℝ) *
              (Real.log (Qmax : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 := hC 0 Qmax (A * k) hQ2 (Nat.mul_pos hA (by omega)) (dvd_mul_of_dvd_right hkeven A)
    simp only [zero_add] at h2
    have h3 : (((Finset.Ioc 0 Qmax).filter (fun q => Nat.Prime q ∧ Nat.Prime (q + A * k))).card : ℝ) *
        (Real.log (Qmax : ℝ)) ^ 2 ≤ C_pair * (Qmax : ℝ) * CentralSelberg.singular (A * k) := by
      have := mul_le_mul_of_nonneg_right h2 (sq_nonneg (Real.log (Qmax : ℝ)))
      rwa [div_mul_cancel₀ _ (sq_pos_of_pos hlogQ_pos).ne'] at this
    have hsing_Ak : CentralSelberg.singular (A * k) ≤
        Real.exp 2 * ((A : ℝ) / (A.totient : ℝ)) * CentralSelberg.singular k := by
      have hmul := singular_mul_le_mul hA (by omega : 0 < k)
      have hA_le := singular_le_exp_two_mul_totient_ratio hA
      have hsk_nn : 0 ≤ CentralSelberg.singular k := by linarith [CentralSelberg.singular_one_le k]
      exact hmul.trans (mul_le_mul_of_nonneg_right hA_le hsk_nn)
    calc ∑ q ∈ Finset.Icc 1 (Qmax - A * k), wPrime q * wPrime (q + A * k)
        ≤ C_pair * (Qmax : ℝ) * CentralSelberg.singular (A * k) := h1.trans h3
      _ ≤ C_pair * (4 * (N / (B : ℝ))) *
            (Real.exp 2 * ((A : ℝ) / (A.totient : ℝ)) * CentralSelberg.singular k) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hQ_le hC0.le) hsing_Ak
            (by linarith [CentralSelberg.singular_one_le (A * k)]) (by positivity)
      _ = 4 * C_pair * Real.exp 2 * (N / (B : ℝ)) * ((A : ℝ) / (A.totient : ℝ)) *
            CentralSelberg.singular k := by ring

set_option maxHeartbeats 800000 in
/-- Unified strip / trivial L2 bound for `Rw sgn A B P (fun p => g p * wOdd p)` where
`0 ≤ g p ≤ 1` is supported on `Ioc a (a + L)`. -/
theorem sum_NS_Rw_prime_strip_l2 :
    ∃ C_strip : ℝ, 0 < C_strip ∧
      ∀ (sgn : Bool) (A B P a L : ℕ) (N h : ℝ) (g : ℕ → ℝ),
        0 < A → 0 < B → Odd A → Odd B → Nat.Coprime A B →
        3 ≤ N → (Real.log (3 * N)) ^ 2 ≤ h / (B : ℝ) → (A : ℝ) * h ≤ Real.sqrt N →
        P = Nat.floor h → a + L ≤ P →
        (∀ p, 0 ≤ g p ∧ g p ≤ 1) → (∀ p, p ∉ Finset.Ioc a (a + L) → g p = 0) →
        (∑ n ∈ NSset A B N, (Rw sgn A B P (fun p => g p * wOdd p) n) ^ 2) ≤
          C_strip * N * uAB A B *
            (if L ≤ Nat.sqrt P then
               (((L : ℝ) + 1) / (B : ℝ)) * (Real.log (3 * N)) ^ 3 +
               ((L : ℝ) / (B : ℝ)) ^ 2 * (Real.log (3 * N)) ^ 2
             else
               ((L : ℝ) / (B : ℝ)) * (Real.log (3 * N)) ^ 2 + ((L : ℝ) / (B : ℝ)) ^ 2) := by
  obtain ⟨C_pair, hC0, hC⟩ := card_prime_pair_Ioc_le
  refine ⟨1000000 + 400000 * C_pair * Real.exp 95 + 1000000 * C_pair ^ 2 * Real.exp 95, by positivity, ?_⟩
  intro sgn A B P a L N h g hA hB hAodd hBodd hcopAB hN hT hAh hP haL hg hgsupp
  have hN0 : 0 < N := by linarith
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hAR : (0 : ℝ) < A := by exact_mod_cast hA
  have hlog3N_ge1 : 1 ≤ Real.log (3 * N) := by
    have h9 : Real.exp 1 ≤ 3 * N := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h9; rwa [Real.log_exp] at this
  have hB_le_h : (B : ℝ) ≤ h := (one_le_div hBR).mp (by nlinarith)
  have hB_le_sqrtN : (B : ℝ) ≤ Real.sqrt N := by
    have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    nlinarith [mul_le_mul_of_nonneg_left hB_le_h hAR.le]
  have hP_le_h : (P : ℝ) ≤ h := hP ▸ Nat.floor_le (by linarith)
  have hAP : (A : ℝ) * (P : ℝ) ≤ Real.sqrt N := (mul_le_mul_of_nonneg_left hP_le_h hAR.le).trans hAh
  have hP_le_3N : (P : ℝ) ≤ 3 * N := by
    have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    have hsq : Real.sqrt N ≤ N := by
      calc Real.sqrt N ≤ Real.sqrt (N ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = N := Real.sqrt_sq hN0.le
    nlinarith
  have hu_eq : uAB A B = ((A : ℝ) / (A.totient : ℝ)) * ((B : ℝ) / (B.totient : ℝ)) := by
    unfold uAB; rw [Nat.cast_mul, Nat.totient_mul hcopAB, Nat.cast_mul]; ring
  have hA_rat_ge1 : (1 : ℝ) ≤ (A : ℝ) / (A.totient : ℝ) := by
    rw [one_le_div (by exact_mod_cast Nat.totient_pos.mpr hA)]; exact_mod_cast Nat.totient_le A
  have hB_rat_ge1 : (1 : ℝ) ≤ (B : ℝ) / (B.totient : ℝ) := by
    rw [one_le_div (by exact_mod_cast Nat.totient_pos.mpr hB)]; exact_mod_cast Nat.totient_le B
  have hu_ge_A : (A : ℝ) / (A.totient : ℝ) ≤ uAB A B := by rw [hu_eq]; nlinarith
  have hu_ge1 : (1 : ℝ) ≤ uAB A B := by linarith
  let f : ℕ → ℝ := fun p => g p * wOdd p
  have hf_odd : ∀ p, Even p → f p = 0 := fun p hp => by simp [f, wOdd_even_eq_zero hp]
  have hext := sum_NS_Rw_sq_le_even_shifts (sgn := sgn) hA hB hBodd hcopAB hN hAP hf_odd
  dsimp only at hext
  set Qmax : ℕ := Nat.floor (3 * N / (B : ℝ)) + 1
  have hq_diag := sum_q_wPrime_sq_le hB hN hB_le_sqrtN
  dsimp only at hq_diag
  have hdiag_triv :
      (∑ p ∈ (Finset.Icc 0 P).filter (fun p => Nat.Coprime p B), (f p) ^ 2) ≤
      (L : ℝ) * (Real.log (3 * N)) ^ 2 := by
    have hsub : ((Finset.Icc 0 P).filter (fun p => Nat.Coprime p B)).filter (fun p => p ∈ Finset.Ioc a (a + L)) ⊆
        Finset.Ioc a (a + L) := fun _ hp => (Finset.mem_filter.mp hp).2
    have heq : ∑ p ∈ (Finset.Icc 0 P).filter (fun p => Nat.Coprime p B), (f p) ^ 2 =
        ∑ p ∈ ((Finset.Icc 0 P).filter (fun p => Nat.Coprime p B)).filter (fun p => p ∈ Finset.Ioc a (a + L)),
          (f p) ^ 2 := by
      symm; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs with hp
      · rfl
      · simp [f, hgsupp p hp]
    rw [heq]
    calc ∑ p ∈ ((Finset.Icc 0 P).filter (fun p => Nat.Coprime p B)).filter (fun p => p ∈ Finset.Ioc a (a + L)),
            (f p) ^ 2
        ≤ ∑ _p ∈ ((Finset.Icc 0 P).filter (fun p => Nat.Coprime p B)).filter (fun p => p ∈ Finset.Ioc a (a + L)),
            (Real.log (3 * N)) ^ 2 := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpP : p ≤ P := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
          have hf_nn : 0 ≤ f p := mul_nonneg (hg p).1 (wOdd_nonneg p)
          have hf_le : f p ≤ Real.log (3 * N) := by
            calc f p ≤ 1 * wPrime p := mul_le_mul (hg p).2 (wOdd_le_wPrime p) (wOdd_nonneg p) zero_le_one
              _ = wPrime p := one_mul _
              _ ≤ Real.log (3 * N) := wPrime_le_log (by linarith) ((Nat.cast_le.mpr hpP).trans hP_le_3N)
          exact pow_le_pow_left₀ hf_nn hf_le 2
      _ ≤ ∑ _p ∈ Finset.Ioc a (a + L), (Real.log (3 * N)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
      _ = (L : ℝ) * (Real.log (3 * N)) ^ 2 := by
          rw [Finset.sum_const, Nat.card_Ioc, Nat.add_sub_cancel_left, nsmul_eq_mul]
  have hoff_zero : ∀ k ∈ (Finset.Icc 1 (P / B)).filter Even, k ∉ (Finset.Icc 1 (L / B)).filter Even →
      (∑ p ∈ (Finset.Icc 0 (P - B * k)).filter (fun p => Nat.Coprime p B), f p * f (p + B * k)) *
      (∑ q ∈ Finset.Icc 1 (Qmax - A * k), wPrime q * wPrime (q + A * k)) = 0 := by
    intro k hk hnot
    have hk_gt : L / B < k := by
      by_contra hle; push Not at hle
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1, hle⟩,
        (Finset.mem_filter.mp hk).2⟩)
    have hBk_gt : L < B * k := by
      have : L < B * (L / B + 1) := by have := Nat.div_add_mod L B; have := Nat.mod_lt L hB; nlinarith
      nlinarith
    have hsum0 : ∑ p ∈ (Finset.Icc 0 (P - B * k)).filter (fun p => Nat.Coprime p B), f p * f (p + B * k) = 0 := by
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases hp1 : p ∈ Finset.Ioc a (a + L)
      · have hp2 : p + B * k ∉ Finset.Ioc a (a + L) := by
          rw [Finset.mem_Ioc] at hp1 ⊢; omega
        simp [f, hgsupp (p + B * k) hp2]
      · simp [f, hgsupp p hp1]
    rw [hsum0, zero_mul]
  have hoff_sub : (Finset.Icc 1 (L / B)).filter Even ⊆ (Finset.Icc 1 (P / B)).filter Even :=
    Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.div_le_div_right (by omega : L ≤ P)))
  rw [← Finset.sum_subset hoff_sub hoff_zero] at hext
  by_cases hshort : L ≤ Nat.sqrt P
  · rw [ite_eq_left hshort]
    have hshift_triv (k : ℕ) (hk : k ∈ (Finset.Icc 1 (L / B)).filter Even) :
        (∑ p ∈ (Finset.Icc 0 (P - B * k)).filter (fun p => Nat.Coprime p B), f p * f (p + B * k)) *
        (∑ q ∈ Finset.Icc 1 (Qmax - A * k), wPrime q * wPrime (q + A * k)) ≤
        ((L : ℝ) * (Real.log (3 * N)) ^ 2) *
          (4 * C_pair * Real.exp 2 * (N / (B : ℝ)) * ((A : ℝ) / (A.totient : ℝ)) * CentralSelberg.singular k) := by
      have h1 : (∑ p ∈ (Finset.Icc 0 (P - B * k)).filter (fun p => Nat.Coprime p B), f p * f (p + B * k)) ≤
          (L : ℝ) * (Real.log (3 * N)) ^ 2 := by
        have hsub : ((Finset.Icc 0 (P - B * k)).filter (fun p => Nat.Coprime p B)).filter
            (fun p => p ∈ Finset.Ioc a (a + L)) ⊆ Finset.Ioc a (a + L) :=
          fun _ hp => (Finset.mem_filter.mp hp).2
        have heq : ∑ p ∈ (Finset.Icc 0 (P - B * k)).filter (fun p => Nat.Coprime p B), f p * f (p + B * k) =
            ∑ p ∈ ((Finset.Icc 0 (P - B * k)).filter (fun p => Nat.Coprime p B)).filter
              (fun p => p ∈ Finset.Ioc a (a + L)), f p * f (p + B * k) := by
          symm; rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ => ?_
          split_ifs with hp
          · rfl
          · simp [f, hgsupp p hp]
        rw [heq]
        calc ∑ p ∈ ((Finset.Icc 0 (P - B * k)).filter (fun p => Nat.Coprime p B)).filter
                (fun p => p ∈ Finset.Ioc a (a + L)), f p * f (p + B * k)
            ≤ ∑ _p ∈ ((Finset.Icc 0 (P - B * k)).filter (fun p => Nat.Coprime p B)).filter
                (fun p => p ∈ Finset.Ioc a (a + L)), (Real.log (3 * N)) ^ 2 := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hpP : p ≤ P - B * k := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
              have hBk_le_P : B * k ≤ P := by
                have hk_le := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
                exact (Nat.mul_le_mul_left B hk_le).trans ((Nat.mul_div_le L B).trans (by omega))
              have h1' : f p ≤ Real.log (3 * N) :=
                (mul_le_mul (hg p).2 (wOdd_le_wPrime p) (wOdd_nonneg p) zero_le_one).trans
                  (by rw [one_mul]; exact wPrime_le_log (by linarith) ((Nat.cast_le.mpr (by omega : p ≤ P)).trans hP_le_3N))
              have h2' : f (p + B * k) ≤ Real.log (3 * N) :=
                (mul_le_mul (hg _).2 (wOdd_le_wPrime _) (wOdd_nonneg _) zero_le_one).trans
                  (by rw [one_mul]; exact wPrime_le_log (by linarith) ((Nat.cast_le.mpr (by omega : p + B * k ≤ P)).trans hP_le_3N))
              rw [pow_two]
              exact mul_le_mul h1' h2' (mul_nonneg (hg _).1 (wOdd_nonneg _)) (by linarith)
          _ ≤ ∑ _p ∈ Finset.Ioc a (a + L), (Real.log (3 * N)) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
          _ = (L : ℝ) * (Real.log (3 * N)) ^ 2 := by
              rw [Finset.sum_const, Nat.card_Ioc, Nat.add_sub_cancel_left, nsmul_eq_mul]
      have hkeven : 2 ∣ k := even_iff_two_dvd.mp (Finset.mem_filter.mp hk).2
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
      have hq := sum_q_wPrime_shift_le hC0 hC hA hB hN hB_le_sqrtN hk1 hkeven
      dsimp only at hq
      have hnn_q : 0 ≤ ∑ q ∈ Finset.Icc 1 (Qmax - A * k), wPrime q * wPrime (q + A * k) :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (wPrime_nonneg _) (wPrime_nonneg _)
      exact mul_le_mul h1 hq hnn_q (by positivity)
    have hoff_sum :
        (∑ k ∈ (Finset.Icc 1 (L / B)).filter Even,
          (∑ p ∈ (Finset.Icc 0 (P - B * k)).filter (fun p => Nat.Coprime p B), f p * f (p + B * k)) *
          (∑ q ∈ Finset.Icc 1 (Qmax - A * k), wPrime q * wPrime (q + A * k))) ≤
        4 * C_pair * Real.exp 92 * N * uAB A B * ((L : ℝ) / (B : ℝ)) ^ 2 * (Real.log (3 * N)) ^ 2 := by
      calc _ ≤ ∑ k ∈ (Finset.Icc 1 (L / B)).filter Even,
              ((L : ℝ) * (Real.log (3 * N)) ^ 2) *
                (4 * C_pair * Real.exp 2 * (N / (B : ℝ)) * ((A : ℝ) / (A.totient : ℝ)) * CentralSelberg.singular k) :=
            Finset.sum_le_sum hshift_triv
        _ ≤ ∑ k ∈ Finset.Icc 1 (L / B),
              ((L : ℝ) * (Real.log (3 * N)) ^ 2) *
                (4 * C_pair * Real.exp 2 * (N / (B : ℝ)) * ((A : ℝ) / (A.totient : ℝ)) * CentralSelberg.singular k) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun k _ _ => by
              have : 0 ≤ CentralSelberg.singular k := by linarith [CentralSelberg.singular_one_le k]
              positivity)
        _ = (4 * C_pair * Real.exp 2 * N * ((L : ℝ) / (B : ℝ)) * ((A : ℝ) / (A.totient : ℝ)) *
              (Real.log (3 * N)) ^ 2) * (∑ k ∈ Finset.Icc 1 (L / B), CentralSelberg.singular k) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ (4 * C_pair * Real.exp 2 * N * ((L : ℝ) / (B : ℝ)) * uAB A B *
              (Real.log (3 * N)) ^ 2) * (Real.exp 90 * ((L / B : ℕ) : ℝ)) := by
            refine mul_le_mul ?_ (sum_Icc_singular_le (L / B))
              (Finset.sum_nonneg fun k _ => by linarith [CentralSelberg.singular_one_le k]) (by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_ge_A (by positivity)) (sq_nonneg _)
        _ ≤ (4 * C_pair * Real.exp 2 * N * ((L : ℝ) / (B : ℝ)) * uAB A B *
              (Real.log (3 * N)) ^ 2) * (Real.exp 90 * ((L : ℝ) / (B : ℝ))) := by
            gcongr; exact Nat.cast_div_le
        _ = 4 * C_pair * Real.exp 92 * N * uAB A B * ((L : ℝ) / (B : ℝ)) ^ 2 * (Real.log (3 * N)) ^ 2 := by
            have hexp : Real.exp 2 * Real.exp 90 = Real.exp 92 := by rw [← Real.exp_add]; norm_num
            calc _ = 4 * C_pair * (Real.exp 2 * Real.exp 90) * N * uAB A B * ((L : ℝ) / (B : ℝ)) ^ 2 *
                    (Real.log (3 * N)) ^ 2 := by ring
              _ = _ := by rw [hexp]
    have hdiag_bd :
        (∑ p ∈ (Finset.Icc 0 P).filter (fun p => Nat.Coprime p B), (f p) ^ 2) *
          (∑ q ∈ Finset.Icc 1 Qmax, (wPrime q) ^ 2) ≤
        1000 * N * uAB A B * (((L : ℝ) + 1) / (B : ℝ)) * (Real.log (3 * N)) ^ 3 := by
      have h1 := mul_le_mul hdiag_triv hq_diag (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      have h2 : (L : ℝ) * (Real.log (3 * N)) ^ 2 * (1000 * (N / (B : ℝ)) * Real.log (3 * N)) =
          1000 * N * ((L : ℝ) / (B : ℝ)) * (Real.log (3 * N)) ^ 3 := by ring
      rw [h2] at h1
      have h3 : (L : ℝ) / (B : ℝ) ≤ ((L : ℝ) + 1) / (B : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hBR.le
      calc _ ≤ 1000 * N * ((L : ℝ) / (B : ℝ)) * (Real.log (3 * N)) ^ 3 := h1
        _ ≤ 1000 * N * (((L : ℝ) + 1) / (B : ℝ)) * (Real.log (3 * N)) ^ 3 := by gcongr
        _ ≤ 1000 * N * uAB A B * (((L : ℝ) + 1) / (B : ℝ)) * (Real.log (3 * N)) ^ 3 := by
            have : 0 ≤ 1000 * N * (((L : ℝ) + 1) / (B : ℝ)) * (Real.log (3 * N)) ^ 3 := by positivity
            nlinarith
    set C_strip : ℝ := 1000000 + 400000 * C_pair * Real.exp 95 + 1000000 * C_pair ^ 2 * Real.exp 95
    have h1 : (1000 : ℝ) ≤ C_strip := by
      dsimp only [C_strip]
      linarith [show (0 : ℝ) ≤ 400000 * C_pair * Real.exp 95 + 1000000 * C_pair ^ 2 * Real.exp 95 by positivity]
    have h2 : 8 * C_pair * Real.exp 92 ≤ C_strip := by
      have hexp : Real.exp 92 ≤ Real.exp 95 := Real.exp_le_exp.mpr (by norm_num)
      dsimp only [C_strip]
      nlinarith [Real.exp_pos 95, mul_nonneg hC0.le (Real.exp_pos 95).le,
        show (0 : ℝ) ≤ 1000000 * C_pair ^ 2 * Real.exp 95 by positivity]
    have hterm1 : 1000 * N * uAB A B * (((L : ℝ) + 1) / (B : ℝ)) * (Real.log (3 * N)) ^ 3 ≤
        C_strip * N * uAB A B * ((((L : ℝ) + 1) / (B : ℝ)) * (Real.log (3 * N)) ^ 3) := by
      have hnn : 0 ≤ N * uAB A B * ((((L : ℝ) + 1) / (B : ℝ)) * (Real.log (3 * N)) ^ 3) := by
        have := uAB_pos hA hB; positivity
      nlinarith
    have hterm2 : 2 * (4 * C_pair * Real.exp 92 * N * uAB A B * ((L : ℝ) / (B : ℝ)) ^ 2 * (Real.log (3 * N)) ^ 2) ≤
        C_strip * N * uAB A B * (((L : ℝ) / (B : ℝ)) ^ 2 * (Real.log (3 * N)) ^ 2) := by
      have hnn : 0 ≤ N * uAB A B * (((L : ℝ) / (B : ℝ)) ^ 2 * (Real.log (3 * N)) ^ 2) := by
        have := uAB_pos hA hB; positivity
      have hlhs : 2 * (4 * C_pair * Real.exp 92 * N * uAB A B * ((L : ℝ) / (B : ℝ)) ^ 2 * (Real.log (3 * N)) ^ 2) =
          (8 * C_pair * Real.exp 92) * (N * uAB A B * (((L : ℝ) / (B : ℝ)) ^ 2 * (Real.log (3 * N)) ^ 2)) := by ring
      rw [hlhs]
      calc _ ≤ C_strip * (N * uAB A B * (((L : ℝ) / (B : ℝ)) ^ 2 * (Real.log (3 * N)) ^ 2)) :=
            mul_le_mul_of_nonneg_right h2 hnn
        _ = _ := by ring
    have htot := hext.trans (add_le_add hdiag_bd (mul_le_mul_of_nonneg_left hoff_sum (by norm_num)))
    linarith [show C_strip * N * uAB A B *
      ((((L : ℝ) + 1) / (B : ℝ)) * (Real.log (3 * N)) ^ 3 +
       ((L : ℝ) / (B : ℝ)) ^ 2 * (Real.log (3 * N)) ^ 2) =
      C_strip * N * uAB A B * ((((L : ℝ) + 1) / (B : ℝ)) * (Real.log (3 * N)) ^ 3) +
      C_strip * N * uAB A B * (((L : ℝ) / (B : ℝ)) ^ 2 * (Real.log (3 * N)) ^ 2) by ring]
  · rw [ite_eq_right hshort]
    have hL_gt_sq : Nat.sqrt P < L := by omega
    have hL2 : 2 ≤ L := by
      by_contra hlt; push Not at hlt
      have : L ≤ 1 := by omega
      have hP0 : Nat.sqrt P = 0 := by omega
      have : P = 0 := by
        by_contra hPne
        have : 1 ≤ Nat.sqrt P := Nat.le_sqrt.mpr (by omega)
        omega
      omega
    have hP2 : 2 ≤ P := by omega
    have hP_le_L2 : P ≤ L ^ 2 := by
      have h1 : P < (Nat.sqrt P + 1) ^ 2 := by simpa [pow_two] using Nat.lt_succ_sqrt P
      have h2 : (Nat.sqrt P + 1) ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hlogL_pos : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
    have hlogP_le_2logL : Real.log (P : ℝ) ≤ 2 * Real.log (L : ℝ) := by
      have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < P))
        (by exact_mod_cast hP_le_L2 : (P : ℝ) ≤ ((L ^ 2 : ℕ) : ℝ))
      rw [Nat.cast_pow, Real.log_pow] at h1
      simpa using h1
    have hdiag_sieve :
        (∑ p ∈ (Finset.Icc 0 P).filter (fun p => Nat.Coprime p B), (f p) ^ 2) ≤
        800 * (L : ℝ) * Real.log (3 * N) := by
      have hsub : ((Finset.Icc 0 P).filter (fun p => Nat.Coprime p B)).filter (fun p => p ∈ Finset.Ioc a (a + L)) ⊆
          Finset.Ioc a (a + L) := fun _ hp => (Finset.mem_filter.mp hp).2
      have heq : ∑ p ∈ (Finset.Icc 0 P).filter (fun p => Nat.Coprime p B), (f p) ^ 2 =
          ∑ p ∈ ((Finset.Icc 0 P).filter (fun p => Nat.Coprime p B)).filter (fun p => p ∈ Finset.Ioc a (a + L)),
            (f p) ^ 2 := by
        symm; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        split_ifs with hp
        · rfl
        · simp [f, hgsupp p hp]
      rw [heq]
      have h1 : (∑ p ∈ ((Finset.Icc 0 P).filter (fun p => Nat.Coprime p B)).filter (fun p => p ∈ Finset.Ioc a (a + L)),
            (f p) ^ 2) ≤ ∑ p ∈ Finset.Ioc a (a + L), (wPrime p) ^ 2 := by
        refine (Finset.sum_le_sum fun p _ => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _)
        have hfp_le : f p ≤ wPrime p :=
          (mul_le_mul (hg p).2 (wOdd_le_wPrime p) (wOdd_nonneg p) zero_le_one).trans (by rw [one_mul])
        exact pow_le_pow_left₀ (mul_nonneg (hg p).1 (wOdd_nonneg p)) hfp_le 2
      have h2 := sum_Ioc_wPrime_sq_le hL2 hP2 haL
      have h3 : (Real.log (P : ℝ)) ^ 2 / Real.log (L : ℝ) ≤ 4 * Real.log (3 * N) := by
        rw [div_le_iff₀ hlogL_pos]
        have hlogP_nn : 0 ≤ Real.log (P : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ P))
        have hlogL_le_3N : Real.log (L : ℝ) ≤ Real.log (3 * N) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < L)) ((Nat.cast_le.mpr (by omega : L ≤ P)).trans hP_le_3N)
        calc (Real.log (P : ℝ)) ^ 2 ≤ (2 * Real.log (L : ℝ)) ^ 2 := pow_le_pow_left₀ hlogP_nn hlogP_le_2logL 2
          _ = 4 * Real.log (L : ℝ) * Real.log (L : ℝ) := by ring
          _ ≤ 4 * Real.log (3 * N) * Real.log (L : ℝ) := by nlinarith
      calc _ ≤ 200 * (L : ℝ) * (Real.log (P : ℝ)) ^ 2 / Real.log (L : ℝ) := h1.trans h2
        _ = 200 * (L : ℝ) * ((Real.log (P : ℝ)) ^ 2 / Real.log (L : ℝ)) := by ring
        _ ≤ 200 * (L : ℝ) * (4 * Real.log (3 * N)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 800 * (L : ℝ) * Real.log (3 * N) := by ring
    have hshift_sieve (k : ℕ) (hk : k ∈ (Finset.Icc 1 (L / B)).filter Even) :
        (∑ p ∈ (Finset.Icc 0 (P - B * k)).filter (fun p => Nat.Coprime p B), f p * f (p + B * k)) *
        (∑ q ∈ Finset.Icc 1 (Qmax - A * k), wPrime q * wPrime (q + A * k)) ≤
        (4 * C_pair * Real.exp 2 * (L : ℝ) * ((B : ℝ) / (B.totient : ℝ)) * CentralSelberg.singular k) *
        (4 * C_pair * Real.exp 2 * (N / (B : ℝ)) * ((A : ℝ) / (A.totient : ℝ)) * CentralSelberg.singular k) := by
      have hkeven : 2 ∣ k := even_iff_two_dvd.mp (Finset.mem_filter.mp hk).2
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
      have hBk_pos : 0 < B * k := Nat.mul_pos hB (by omega)
      have hBk_even : 2 ∣ B * k := dvd_mul_of_dvd_right hkeven B
      have hBk_le_P : B * k ≤ P := by
        have hk_le := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
        exact (Nat.mul_le_mul_left B hk_le).trans ((Nat.mul_div_le L B).trans (by omega))
      have hp_bd :
          (∑ p ∈ (Finset.Icc 0 (P - B * k)).filter (fun p => Nat.Coprime p B), f p * f (p + B * k)) ≤
          4 * C_pair * Real.exp 2 * (L : ℝ) * ((B : ℝ) / (B.totient : ℝ)) * CentralSelberg.singular k := by
        have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by omega : 1 ≤ P)
        have hsub : ((Finset.Icc 0 (P - B * k)).filter (fun p => Nat.Coprime p B)).filter
            (fun p => p ∈ Finset.Ioc a (a + L) ∧ Nat.Prime p ∧ Nat.Prime (p + B * k)) ⊆
            (Finset.Ioc a (a + L)).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + B * k)) := by
          intro p hp
          obtain ⟨_, hI, hpr1, hpr2⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨hI, hpr1, hpr2⟩
        have hsum_eq :
            (∑ p ∈ (Finset.Icc 0 (P - B * k)).filter (fun p => Nat.Coprime p B), f p * f (p + B * k)) =
            ∑ p ∈ ((Finset.Icc 0 (P - B * k)).filter (fun p => Nat.Coprime p B)).filter
              (fun p => p ∈ Finset.Ioc a (a + L) ∧ Nat.Prime p ∧ Nat.Prime (p + B * k)), f p * f (p + B * k) := by
          symm; rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ => ?_
          split_ifs with hp
          · rfl
          · by_cases hI : p ∈ Finset.Ioc a (a + L)
            · by_cases hpr1 : Nat.Prime p
              · have hpr2 : ¬ Nat.Prime (p + B * k) := fun h => hp ⟨hI, hpr1, h⟩
                unfold f wOdd wPrime; simp [hpr2]
              · unfold f wOdd wPrime; simp [hpr1]
            · simp [f, hgsupp p hI]
        rw [hsum_eq]
        have hstep1 :
            (∑ p ∈ ((Finset.Icc 0 (P - B * k)).filter (fun p => Nat.Coprime p B)).filter
              (fun p => p ∈ Finset.Ioc a (a + L) ∧ Nat.Prime p ∧ Nat.Prime (p + B * k)), f p * f (p + B * k)) ≤
            (((Finset.Ioc a (a + L)).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + B * k))).card : ℝ) *
              (Real.log (P : ℝ)) ^ 2 := by
          calc _ ≤ ∑ _p ∈ ((Finset.Icc 0 (P - B * k)).filter (fun p => Nat.Coprime p B)).filter
                (fun p => p ∈ Finset.Ioc a (a + L) ∧ Nat.Prime p ∧ Nat.Prime (p + B * k)), (Real.log (P : ℝ)) ^ 2 := by
                refine Finset.sum_le_sum fun p hp => ?_
                have hpP : p ≤ P - B * k :=
                  (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
                have h1' : f p ≤ Real.log (P : ℝ) :=
                  (mul_le_mul (hg p).2 (wOdd_le_wPrime p) (wOdd_nonneg p) zero_le_one).trans
                    (by rw [one_mul]; exact wPrime_le_log hP1 (by exact_mod_cast (by omega : p ≤ P)))
                have h2' : f (p + B * k) ≤ Real.log (P : ℝ) :=
                  (mul_le_mul (hg _).2 (wOdd_le_wPrime _) (wOdd_nonneg _) zero_le_one).trans
                    (by rw [one_mul]; exact wPrime_le_log hP1 (by exact_mod_cast (by omega : p + B * k ≤ P)))
                rw [pow_two]
                exact mul_le_mul h1' h2' (mul_nonneg (hg _).1 (wOdd_nonneg _)) (Real.log_nonneg hP1)
            _ ≤ ∑ _p ∈ (Finset.Ioc a (a + L)).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + B * k)),
                (Real.log (P : ℝ)) ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        have hstep2 := mul_le_mul_of_nonneg_right (hC a L (B * k) hL2 hBk_pos hBk_even) (sq_nonneg (Real.log (P : ℝ)))
        have hrat : (Real.log (P : ℝ)) ^ 2 / (Real.log (L : ℝ)) ^ 2 ≤ 4 := by
          rw [div_le_iff₀ (sq_pos_of_pos hlogL_pos)]
          have hlogP_nn : 0 ≤ Real.log (P : ℝ) := Real.log_nonneg hP1
          have := pow_le_pow_left₀ hlogP_nn hlogP_le_2logL 2
          linarith
        have hsing_Bk : CentralSelberg.singular (B * k) ≤
            Real.exp 2 * ((B : ℝ) / (B.totient : ℝ)) * CentralSelberg.singular k :=
          (singular_mul_le_mul hB (by omega : 0 < k)).trans
            (mul_le_mul_of_nonneg_right (singular_le_exp_two_mul_totient_ratio hB)
              (by linarith [CentralSelberg.singular_one_le k]))
        have hsing_nn : 0 ≤ CentralSelberg.singular (B * k) := by
          linarith [CentralSelberg.singular_one_le (B * k)]
        calc _ ≤ (C_pair * (L : ℝ) * CentralSelberg.singular (B * k) / (Real.log (L : ℝ)) ^ 2) *
              (Real.log (P : ℝ)) ^ 2 := hstep1.trans hstep2
          _ = C_pair * (L : ℝ) * CentralSelberg.singular (B * k) *
              ((Real.log (P : ℝ)) ^ 2 / (Real.log (L : ℝ)) ^ 2) := by ring
          _ ≤ C_pair * (L : ℝ) * CentralSelberg.singular (B * k) * 4 :=
              mul_le_mul_of_nonneg_left hrat (by positivity)
          _ ≤ C_pair * (L : ℝ) * (Real.exp 2 * ((B : ℝ) / (B.totient : ℝ)) * CentralSelberg.singular k) * 4 := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsing_Bk (by positivity)) (by norm_num)
          _ = 4 * C_pair * Real.exp 2 * (L : ℝ) * ((B : ℝ) / (B.totient : ℝ)) * CentralSelberg.singular k := by ring
      have hq := sum_q_wPrime_shift_le hC0 hC hA hB hN hB_le_sqrtN hk1 hkeven
      dsimp only at hq
      have hnn_q : 0 ≤ ∑ q ∈ Finset.Icc 1 (Qmax - A * k), wPrime q * wPrime (q + A * k) :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (wPrime_nonneg _) (wPrime_nonneg _)
      have hsk_nn : 0 ≤ CentralSelberg.singular k := by linarith [CentralSelberg.singular_one_le k]
      exact mul_le_mul hp_bd hq hnn_q (by positivity)
    have hoff_sum :
        (∑ k ∈ (Finset.Icc 1 (L / B)).filter Even,
          (∑ p ∈ (Finset.Icc 0 (P - B * k)).filter (fun p => Nat.Coprime p B), f p * f (p + B * k)) *
          (∑ q ∈ Finset.Icc 1 (Qmax - A * k), wPrime q * wPrime (q + A * k))) ≤
        16 * C_pair ^ 2 * Real.exp 94 * N * uAB A B * ((L : ℝ) / (B : ℝ)) ^ 2 := by
      calc _ ≤ ∑ k ∈ (Finset.Icc 1 (L / B)).filter Even,
              (4 * C_pair * Real.exp 2 * (L : ℝ) * ((B : ℝ) / (B.totient : ℝ)) * CentralSelberg.singular k) *
              (4 * C_pair * Real.exp 2 * (N / (B : ℝ)) * ((A : ℝ) / (A.totient : ℝ)) * CentralSelberg.singular k) :=
            Finset.sum_le_sum hshift_sieve
        _ ≤ ∑ k ∈ Finset.Icc 1 (L / B),
              (16 * C_pair ^ 2 * Real.exp 4 * N * uAB A B * ((L : ℝ) / (B : ℝ))) * (CentralSelberg.singular k) ^ 2 := by
            refine (Finset.sum_le_sum fun k _ => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
                have := uAB_pos hA hB; positivity)
            have hexp4 : Real.exp 2 * Real.exp 2 = Real.exp 4 := by rw [← Real.exp_add]; norm_num
            rw [hu_eq]
            refine le_of_eq ?_
            calc _ = 16 * C_pair ^ 2 * (Real.exp 2 * Real.exp 2) * N *
                    (((A : ℝ) / (A.totient : ℝ)) * ((B : ℝ) / (B.totient : ℝ))) * ((L : ℝ) / (B : ℝ)) *
                    (CentralSelberg.singular k) ^ 2 := by ring
              _ = _ := by rw [hexp4]
        _ = (16 * C_pair ^ 2 * Real.exp 4 * N * uAB A B * ((L : ℝ) / (B : ℝ))) *
              ∑ k ∈ Finset.Icc 1 (L / B), (CentralSelberg.singular k) ^ 2 := (Finset.mul_sum ..).symm
        _ ≤ (16 * C_pair ^ 2 * Real.exp 4 * N * uAB A B * ((L : ℝ) / (B : ℝ))) *
              (Real.exp 90 * ((L / B : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_Icc_singular_sq_le (L / B)) (by have := uAB_pos hA hB; positivity)
        _ ≤ (16 * C_pair ^ 2 * Real.exp 4 * N * uAB A B * ((L : ℝ) / (B : ℝ))) *
              (Real.exp 90 * ((L : ℝ) / (B : ℝ))) := by gcongr; exact Nat.cast_div_le
        _ = 16 * C_pair ^ 2 * Real.exp 94 * N * uAB A B * ((L : ℝ) / (B : ℝ)) ^ 2 := by
            have hexp : Real.exp 4 * Real.exp 90 = Real.exp 94 := by rw [← Real.exp_add]; norm_num
            calc _ = 16 * C_pair ^ 2 * (Real.exp 4 * Real.exp 90) * N * uAB A B * ((L : ℝ) / (B : ℝ)) ^ 2 := by ring
              _ = _ := by rw [hexp]
    have hdiag_bd :
        (∑ p ∈ (Finset.Icc 0 P).filter (fun p => Nat.Coprime p B), (f p) ^ 2) *
          (∑ q ∈ Finset.Icc 1 Qmax, (wPrime q) ^ 2) ≤
        800000 * N * uAB A B * (((L : ℝ) / (B : ℝ)) * (Real.log (3 * N)) ^ 2) := by
      have h1 := mul_le_mul hdiag_sieve hq_diag (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      have h2 : 800 * (L : ℝ) * Real.log (3 * N) * (1000 * (N / (B : ℝ)) * Real.log (3 * N)) =
          800000 * N * (((L : ℝ) / (B : ℝ)) * (Real.log (3 * N)) ^ 2) := by ring
      rw [h2] at h1
      have hnn : 0 ≤ 800000 * N * (((L : ℝ) / (B : ℝ)) * (Real.log (3 * N)) ^ 2) := by positivity
      calc _ ≤ 800000 * N * (((L : ℝ) / (B : ℝ)) * (Real.log (3 * N)) ^ 2) := h1
        _ ≤ 800000 * N * uAB A B * (((L : ℝ) / (B : ℝ)) * (Real.log (3 * N)) ^ 2) := by nlinarith
    set C_strip : ℝ := 1000000 + 400000 * C_pair * Real.exp 95 + 1000000 * C_pair ^ 2 * Real.exp 95
    have h1 : (800000 : ℝ) ≤ C_strip := by
      dsimp only [C_strip]
      linarith [show (0 : ℝ) ≤ 400000 * C_pair * Real.exp 95 + 1000000 * C_pair ^ 2 * Real.exp 95 by positivity]
    have h2 : 32 * C_pair ^ 2 * Real.exp 94 ≤ C_strip := by
      have hexp : Real.exp 94 ≤ Real.exp 95 := Real.exp_le_exp.mpr (by norm_num)
      dsimp only [C_strip]
      nlinarith [Real.exp_pos 95, show (0 : ℝ) ≤ C_pair ^ 2 * Real.exp 95 by positivity,
        show (0 : ℝ) ≤ 400000 * C_pair * Real.exp 95 by positivity]
    have htot := hext.trans (add_le_add hdiag_bd (mul_le_mul_of_nonneg_left hoff_sum (by norm_num)))
    have hnn1 : 0 ≤ N * uAB A B * (((L : ℝ) / (B : ℝ)) * (Real.log (3 * N)) ^ 2) := by
      have := uAB_pos hA hB; positivity
    have hnn2 : 0 ≤ N * uAB A B * ((L : ℝ) / (B : ℝ)) ^ 2 := by
      have := uAB_pos hA hB; positivity
    have ha : 800000 * N * uAB A B * (((L : ℝ) / (B : ℝ)) * (Real.log (3 * N)) ^ 2) ≤
        C_strip * N * uAB A B * (((L : ℝ) / (B : ℝ)) * (Real.log (3 * N)) ^ 2) := by nlinarith
    have hb : 2 * (16 * C_pair ^ 2 * Real.exp 94 * N * uAB A B * ((L : ℝ) / (B : ℝ)) ^ 2) ≤
        C_strip * N * uAB A B * ((L : ℝ) / (B : ℝ)) ^ 2 := by
      have hlhs : 2 * (16 * C_pair ^ 2 * Real.exp 94 * N * uAB A B * ((L : ℝ) / (B : ℝ)) ^ 2) =
          (32 * C_pair ^ 2 * Real.exp 94) * (N * uAB A B * ((L : ℝ) / (B : ℝ)) ^ 2) := by ring
      rw [hlhs]
      calc _ ≤ C_strip * (N * uAB A B * ((L : ℝ) / (B : ℝ)) ^ 2) := mul_le_mul_of_nonneg_right h2 hnn2
        _ = _ := by ring
    linarith [show C_strip * N * uAB A B *
      (((L : ℝ) / (B : ℝ)) * (Real.log (3 * N)) ^ 2 + ((L : ℝ) / (B : ℝ)) ^ 2) =
      C_strip * N * uAB A B * (((L : ℝ) / (B : ℝ)) * (Real.log (3 * N)) ^ 2) +
      C_strip * N * uAB A B * ((L : ℝ) / (B : ℝ)) ^ 2 by ring]

/-- Counting integers coprime to `B` in any interval `Ioc a (a + L)`:
`#{p ∈ Ioc a (a + L) : Nat.Coprime p B} ≤ (L / B + 1) * B.totient`. -/
lemma card_Ioc_coprime_le_blocks {a L B : ℕ} (hB : 0 < B) :
    ((Finset.Ioc a (a + L)).filter (fun p => Nat.Coprime p B)).card ≤ (L / B + 1) * B.totient := by
  have hcover : (Finset.Ioc a (a + L)).filter (fun p => Nat.Coprime p B) ⊆
      (Finset.range (L / B + 1)).biUnion fun j =>
        (Finset.Ioc (a + j * B) (a + (j + 1) * B)).filter (fun p => Nat.Coprime p B) := by
    intro p hp
    obtain ⟨hpI, hcop⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpa, hpaL⟩ := Finset.mem_Ioc.mp hpI
    refine Finset.mem_biUnion.mpr ⟨(p - (a + 1)) / B, Finset.mem_range.mpr ?_,
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hcop⟩⟩
    · have : (p - (a + 1)) / B ≤ L / B := Nat.div_le_div_right (by omega)
      omega
    · have := Nat.div_mul_le_self (p - (a + 1)) B
      omega
    · have h1 := Nat.div_add_mod (p - (a + 1)) B
      have h2 := Nat.mod_lt (p - (a + 1)) hB
      have hmul : ((p - (a + 1)) / B + 1) * B = B * ((p - (a + 1)) / B) + B := by ring
      omega
  have hblock (j : ℕ) :
      ((Finset.Ioc (a + j * B) (a + (j + 1) * B)).filter (fun p => Nat.Coprime p B)).card ≤ B.totient := by
    have htot : B.totient = ((Finset.range B).filter (fun r => Nat.Coprime B r)).card := by
      rw [Nat.totient_eq_card_coprime]
    rw [htot]
    refine Finset.card_le_card_of_injOn (· % B) ?_ ?_
    · intro p hp
      have hcop := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt p hB), ?_⟩
      change Nat.Coprime B (p % B)
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, ← Nat.gcd_rec B p]
      exact Nat.coprime_iff_gcd_eq_one.mp hcop.symm
    · intro p1 hp1 p2 hp2 heq
      dsimp only at heq
      obtain ⟨h1a, h1b⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1
      obtain ⟨h2a, h2b⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1
      have hd1 := Nat.div_add_mod p1 B
      have hd2 := Nat.div_add_mod p2 B
      have hBexp : (j + 1) * B = j * B + B := by ring
      have hsub : p1 - p2 < B ∧ p2 - p1 < B := ⟨by omega, by omega⟩
      have hq : p1 / B = p2 / B := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : p1 / B + 1 ≤ p2 / B := hlt
          nlinarith
        · have : p2 / B + 1 ≤ p1 / B := hgt
          nlinarith
      rw [← hd1, ← hd2, heq, hq]
  calc ((Finset.Ioc a (a + L)).filter (fun p => Nat.Coprime p B)).card
      ≤ ((Finset.range (L / B + 1)).biUnion fun j =>
          (Finset.Ioc (a + j * B) (a + (j + 1) * B)).filter (fun p => Nat.Coprime p B)).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ j ∈ Finset.range (L / B + 1),
          ((Finset.Ioc (a + j * B) (a + (j + 1) * B)).filter (fun p => Nat.Coprime p B)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.range (L / B + 1), B.totient := Finset.sum_le_sum fun j _ => hblock j
    _ = (L / B + 1) * B.totient := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

set_option maxHeartbeats 600000 in
/-- Unified strip L2 bound for `Rw sgn A B P (fun p => g p * wheelWeight z B p)` where
`0 ≤ g p ≤ 1` is supported on `Ioc a (a + L)` (NO sieve on `p` needed!). -/
theorem sum_NS_Rw_wheel_strip_l2 :
    ∃ C_wstrip : ℝ, 0 < C_wstrip ∧
      ∀ (sgn : Bool) (z A B P a L : ℕ) (N h : ℝ) (g : ℕ → ℝ),
        2 ≤ z → 0 < A → 0 < B → Odd A → Odd B → Nat.Coprime A B →
        3 ≤ N → (Real.log (3 * N)) ^ 2 ≤ h / (B : ℝ) → (A : ℝ) * h ≤ Real.sqrt N →
        P = Nat.floor h → a + L ≤ P →
        (∀ p, 0 ≤ g p ∧ g p ≤ 1) → (∀ p, p ∉ Finset.Ioc a (a + L) → g p = 0) →
        (∑ n ∈ NSset A B N, (Rw sgn A B P (fun p => g p * wheelWeight z B p) n) ^ 2) ≤
          C_wstrip * N * uAB A B * (z : ℝ) ^ 2 *
            (((L : ℝ) / (B : ℝ) + 1) * Real.log (3 * N) + ((L : ℝ) / (B : ℝ)) ^ 2) := by
  obtain ⟨C_pair, hC0, hC⟩ := card_prime_pair_Ioc_le
  refine ⟨10000 + 32 * C_pair * Real.exp 95, by positivity, ?_⟩
  intro sgn z A B P a L N h g hz hA hB hAodd hBodd hcopAB hN hT hAh hP haL hg hgsupp
  have hN0 : 0 < N := by linarith
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hAR : (0 : ℝ) < A := by exact_mod_cast hA
  have hBtot : (0 : ℝ) < B.totient := by exact_mod_cast Nat.totient_pos.mpr hB
  have hlog3N_ge1 : 1 ≤ Real.log (3 * N) := by
    have h9 : Real.exp 1 ≤ 3 * N := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h9; rwa [Real.log_exp] at this
  have hB_le_h : (B : ℝ) ≤ h := (one_le_div hBR).mp (by nlinarith)
  have hB_le_sqrtN : (B : ℝ) ≤ Real.sqrt N := by
    have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    nlinarith [mul_le_mul_of_nonneg_left hB_le_h hAR.le]
  have hAP : (A : ℝ) * (P : ℝ) ≤ Real.sqrt N :=
    (mul_le_mul_of_nonneg_left (hP ▸ Nat.floor_le (by linarith)) hAR.le).trans hAh
  have hu_eq : uAB A B = ((A : ℝ) / (A.totient : ℝ)) * ((B : ℝ) / (B.totient : ℝ)) := by
    unfold uAB; rw [Nat.cast_mul, Nat.totient_mul hcopAB, Nat.cast_mul]; ring
  have hA_rat_ge1 : (1 : ℝ) ≤ (A : ℝ) / (A.totient : ℝ) := by
    rw [one_le_div (by exact_mod_cast Nat.totient_pos.mpr hA)]; exact_mod_cast Nat.totient_le A
  have hB_rat_ge1 : (1 : ℝ) ≤ (B : ℝ) / (B.totient : ℝ) := by
    rw [one_le_div hBtot]; exact_mod_cast Nat.totient_le B
  have hcoeff_le : wheelCoeff z B ≤ ((B : ℝ) / (B.totient : ℝ)) * (z : ℝ) := by
    unfold wheelCoeff
    exact mul_le_mul_of_nonneg_left (VMod_div_totient_le hz) (by positivity)
  have hcard_cop : (((Finset.Ioc a (a + L)).filter (fun p => Nat.Coprime p B)).card : ℝ) ≤
      ((L : ℝ) / (B : ℝ) + 1) * (B.totient : ℝ) := by
    have h1 : (((Finset.Ioc a (a + L)).filter (fun p => Nat.Coprime p B)).card : ℝ) ≤
        (((L / B : ℕ) : ℝ) + 1) * (B.totient : ℝ) := by
      exact_mod_cast card_Ioc_coprime_le_blocks hB
    have h2 : ((L / B : ℕ) : ℝ) ≤ (L : ℝ) / (B : ℝ) := Nat.cast_div_le
    nlinarith
  let f : ℕ → ℝ := fun p => g p * wheelWeight z B p
  have hf_odd : ∀ p, Even p → f p = 0 := fun p hp => by simp [f, wheelWeight_even_eq_zero hz hBodd hp]
  have hf_le (p : ℕ) : f p ≤ wheelCoeff z B := by
    have hw : wheelWeight z B p ≤ wheelCoeff z B := by
      unfold wheelWeight; split_ifs
      · exact le_rfl
      · exact (wheelCoeff_pos hB).le
    calc f p ≤ 1 * wheelCoeff z B := mul_le_mul (hg p).2 hw (wheelWeight_nonneg hB p) zero_le_one
      _ = wheelCoeff z B := one_mul _
  have hf_nn (p : ℕ) : 0 ≤ f p := mul_nonneg (hg p).1 (wheelWeight_nonneg hB p)
  have hpsq_bound (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Coprime p B) :
      (∑ p ∈ S, f p * f p) ≤ ((B : ℝ) / (B.totient : ℝ)) * (z : ℝ) ^ 2 * ((L : ℝ) + (B : ℝ)) := by
    have hsub : S.filter (fun p => p ∈ Finset.Ioc a (a + L)) ⊆
        (Finset.Ioc a (a + L)).filter (fun p => Nat.Coprime p B) := by
      intro p hp
      obtain ⟨hpS, hpI⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hpI, hS p hpS⟩
    have heq : ∑ p ∈ S, f p * f p = ∑ p ∈ S.filter (fun p => p ∈ Finset.Ioc a (a + L)), f p * f p := by
      symm; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs with hp
      · rfl
      · simp [f, hgsupp p hp]
    rw [heq]
    calc _ ≤ ∑ _p ∈ S.filter (fun p => p ∈ Finset.Ioc a (a + L)), (wheelCoeff z B) ^ 2 :=
          Finset.sum_le_sum fun p _ => by
            rw [pow_two]; exact mul_le_mul (hf_le p) (hf_le p) (hf_nn p) (wheelCoeff_pos hB).le
      _ ≤ ∑ _p ∈ (Finset.Ioc a (a + L)).filter (fun p => Nat.Coprime p B), (wheelCoeff z B) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
      _ = (((Finset.Ioc a (a + L)).filter (fun p => Nat.Coprime p B)).card : ℝ) * (wheelCoeff z B) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((L : ℝ) / (B : ℝ) + 1) * (B.totient : ℝ)) * (((B : ℝ) / (B.totient : ℝ)) * (z : ℝ)) ^ 2 :=
          mul_le_mul hcard_cop (pow_le_pow_left₀ (wheelCoeff_pos hB).le hcoeff_le 2) (sq_nonneg _) (by positivity)
      _ = ((B : ℝ) / (B.totient : ℝ)) * (z : ℝ) ^ 2 * ((L : ℝ) + (B : ℝ)) := by
          field_simp [hBR.ne', hBtot.ne']
  have hext := sum_NS_Rw_sq_le_even_shifts (sgn := sgn) hA hB hBodd hcopAB hN hAP hf_odd
  dsimp only at hext
  set Qmax : ℕ := Nat.floor (3 * N / (B : ℝ)) + 1
  have hoff_zero : ∀ k ∈ (Finset.Icc 1 (P / B)).filter Even, k ∉ (Finset.Icc 1 (L / B)).filter Even →
      (∑ p ∈ (Finset.Icc 0 (P - B * k)).filter (fun p => Nat.Coprime p B), f p * f (p + B * k)) *
      (∑ q ∈ Finset.Icc 1 (Qmax - A * k), wPrime q * wPrime (q + A * k)) = 0 := by
    intro k hk hnot
    have hk_gt : L / B < k := by
      by_contra hle; push Not at hle
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1, hle⟩,
        (Finset.mem_filter.mp hk).2⟩)
    have hBk_gt : L < B * k := by
      have := Nat.div_add_mod L B; have := Nat.mod_lt L hB; nlinarith
    have hsum0 : ∑ p ∈ (Finset.Icc 0 (P - B * k)).filter (fun p => Nat.Coprime p B), f p * f (p + B * k) = 0 := by
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases hp1 : p ∈ Finset.Ioc a (a + L)
      · have hp2 : p + B * k ∉ Finset.Ioc a (a + L) := by rw [Finset.mem_Ioc] at hp1 ⊢; omega
        simp [f, hgsupp (p + B * k) hp2]
      · simp [f, hgsupp p hp1]
    rw [hsum0, zero_mul]
  have hoff_sub : (Finset.Icc 1 (L / B)).filter Even ⊆ (Finset.Icc 1 (P / B)).filter Even :=
    Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.div_le_div_right (by omega : L ≤ P)))
  rw [← Finset.sum_subset hoff_sub hoff_zero] at hext
  have hdiag_bd :
      (∑ p ∈ (Finset.Icc 0 P).filter (fun p => Nat.Coprime p B), (f p) ^ 2) *
        (∑ q ∈ Finset.Icc 1 Qmax, (wPrime q) ^ 2) ≤
      1000 * N * uAB A B * (z : ℝ) ^ 2 * (((L : ℝ) / (B : ℝ) + 1) * Real.log (3 * N)) := by
    have hp := hpsq_bound ((Finset.Icc 0 P).filter (fun p => Nat.Coprime p B))
      (fun _ hp => (Finset.mem_filter.mp hp).2)
    simp_rw [← pow_two] at hp
    have hq := sum_q_wPrime_sq_le hB hN hB_le_sqrtN
    dsimp only at hq
    have h1 := mul_le_mul hp hq (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have h2 : ((B : ℝ) / (B.totient : ℝ)) * (z : ℝ) ^ 2 * ((L : ℝ) + (B : ℝ)) *
        (1000 * (N / (B : ℝ)) * Real.log (3 * N)) =
        1000 * N * ((B : ℝ) / (B.totient : ℝ)) * (z : ℝ) ^ 2 *
          (((L : ℝ) / (B : ℝ) + 1) * Real.log (3 * N)) := by
      field_simp [hBR.ne', hBtot.ne']
    rw [h2] at h1
    have hu_ge_B : (B : ℝ) / (B.totient : ℝ) ≤ uAB A B := by rw [hu_eq]; nlinarith
    have hnn : 0 ≤ 1000 * N * (z : ℝ) ^ 2 * (((L : ℝ) / (B : ℝ) + 1) * Real.log (3 * N)) := by positivity
    calc _ ≤ 1000 * N * ((B : ℝ) / (B.totient : ℝ)) * (z : ℝ) ^ 2 *
            (((L : ℝ) / (B : ℝ) + 1) * Real.log (3 * N)) := h1
      _ ≤ 1000 * N * uAB A B * (z : ℝ) ^ 2 * (((L : ℝ) / (B : ℝ) + 1) * Real.log (3 * N)) := by nlinarith
  have hoff_bd :
      (∑ k ∈ (Finset.Icc 1 (L / B)).filter Even,
        (∑ p ∈ (Finset.Icc 0 (P - B * k)).filter (fun p => Nat.Coprime p B), f p * f (p + B * k)) *
        (∑ q ∈ Finset.Icc 1 (Qmax - A * k), wPrime q * wPrime (q + A * k))) ≤
      4 * C_pair * Real.exp 92 * N * uAB A B * (z : ℝ) ^ 2 *
        (((L : ℝ) / (B : ℝ)) ^ 2 + (L : ℝ) / (B : ℝ)) := by
    have hterm (k : ℕ) (hk : k ∈ (Finset.Icc 1 (L / B)).filter Even) :
        (∑ p ∈ (Finset.Icc 0 (P - B * k)).filter (fun p => Nat.Coprime p B), f p * f (p + B * k)) *
        (∑ q ∈ Finset.Icc 1 (Qmax - A * k), wPrime q * wPrime (q + A * k)) ≤
        (((B : ℝ) / (B.totient : ℝ)) * (z : ℝ) ^ 2 * ((L : ℝ) + (B : ℝ))) *
          (4 * C_pair * Real.exp 2 * (N / (B : ℝ)) * ((A : ℝ) / (A.totient : ℝ)) * CentralSelberg.singular k) := by
      have hp_le :
          (∑ p ∈ (Finset.Icc 0 (P - B * k)).filter (fun p => Nat.Coprime p B), f p * f (p + B * k)) ≤
          ((B : ℝ) / (B.totient : ℝ)) * (z : ℝ) ^ 2 * ((L : ℝ) + (B : ℝ)) := by
        have hsub : ((Finset.Icc 0 (P - B * k)).filter (fun p => Nat.Coprime p B)).filter
            (fun p => p ∈ Finset.Ioc a (a + L)) ⊆
            (Finset.Ioc a (a + L)).filter (fun p => Nat.Coprime p B) := by
          intro p hp
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).2,
            (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2⟩
        have heq : ∑ p ∈ (Finset.Icc 0 (P - B * k)).filter (fun p => Nat.Coprime p B), f p * f (p + B * k) =
            ∑ p ∈ ((Finset.Icc 0 (P - B * k)).filter (fun p => Nat.Coprime p B)).filter
              (fun p => p ∈ Finset.Ioc a (a + L)), f p * f (p + B * k) := by
          symm; rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ => ?_
          split_ifs with hp
          · rfl
          · simp [f, hgsupp p hp]
        rw [heq]
        calc _ ≤ ∑ _p ∈ ((Finset.Icc 0 (P - B * k)).filter (fun p => Nat.Coprime p B)).filter
                (fun p => p ∈ Finset.Ioc a (a + L)), (wheelCoeff z B) ^ 2 :=
              Finset.sum_le_sum fun p _ => by
                rw [pow_two]; exact mul_le_mul (hf_le p) (hf_le _) (hf_nn _) (wheelCoeff_pos hB).le
          _ ≤ ∑ _p ∈ (Finset.Ioc a (a + L)).filter (fun p => Nat.Coprime p B), (wheelCoeff z B) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
          _ = (((Finset.Ioc a (a + L)).filter (fun p => Nat.Coprime p B)).card : ℝ) * (wheelCoeff z B) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (((L : ℝ) / (B : ℝ) + 1) * (B.totient : ℝ)) * (((B : ℝ) / (B.totient : ℝ)) * (z : ℝ)) ^ 2 :=
              mul_le_mul hcard_cop (pow_le_pow_left₀ (wheelCoeff_pos hB).le hcoeff_le 2) (sq_nonneg _) (by positivity)
          _ = ((B : ℝ) / (B.totient : ℝ)) * (z : ℝ) ^ 2 * ((L : ℝ) + (B : ℝ)) := by
              field_simp [hBR.ne', hBtot.ne']
      have hkeven : 2 ∣ k := even_iff_two_dvd.mp (Finset.mem_filter.mp hk).2
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
      have hq := sum_q_wPrime_shift_le hC0 hC hA hB hN hB_le_sqrtN hk1 hkeven
      dsimp only at hq
      exact mul_le_mul hp_le hq
        (Finset.sum_nonneg fun _ _ => mul_nonneg (wPrime_nonneg _) (wPrime_nonneg _)) (by positivity)
    calc _ ≤ ∑ k ∈ (Finset.Icc 1 (L / B)).filter Even,
            (4 * C_pair * Real.exp 2 * N * uAB A B * (z : ℝ) ^ 2 * ((L : ℝ) / (B : ℝ) + 1)) *
              CentralSelberg.singular k := by
          refine (Finset.sum_le_sum hterm).trans (Finset.sum_le_sum fun k _ => le_of_eq ?_)
          rw [hu_eq]
          field_simp [hBR.ne', hBtot.ne', (show (A.totient : ℝ) ≠ 0 by exact_mod_cast (Nat.totient_pos.mpr hA).ne')]
      _ ≤ ∑ k ∈ Finset.Icc 1 (L / B),
            (4 * C_pair * Real.exp 2 * N * uAB A B * (z : ℝ) ^ 2 * ((L : ℝ) / (B : ℝ) + 1)) *
              CentralSelberg.singular k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ => by
            have := uAB_pos hA hB
            have : 0 ≤ CentralSelberg.singular k := by linarith [CentralSelberg.singular_one_le k]
            positivity
      _ = (4 * C_pair * Real.exp 2 * N * uAB A B * (z : ℝ) ^ 2 * ((L : ℝ) / (B : ℝ) + 1)) *
            ∑ k ∈ Finset.Icc 1 (L / B), CentralSelberg.singular k := (Finset.mul_sum ..).symm
      _ ≤ (4 * C_pair * Real.exp 2 * N * uAB A B * (z : ℝ) ^ 2 * ((L : ℝ) / (B : ℝ) + 1)) *
            (Real.exp 90 * ((L / B : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_singular_le (L / B)) (by have := uAB_pos hA hB; positivity)
      _ ≤ (4 * C_pair * Real.exp 2 * N * uAB A B * (z : ℝ) ^ 2 * ((L : ℝ) / (B : ℝ) + 1)) *
            (Real.exp 90 * ((L : ℝ) / (B : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Nat.cast_div_le (Real.exp_pos 90).le)
            (by have := uAB_pos hA hB; positivity)
      _ = 4 * C_pair * Real.exp 92 * N * uAB A B * (z : ℝ) ^ 2 *
            (((L : ℝ) / (B : ℝ)) ^ 2 + (L : ℝ) / (B : ℝ)) := by
          have hexp : Real.exp 2 * Real.exp 90 = Real.exp 92 := by rw [← Real.exp_add]; norm_num
          calc _ = 4 * C_pair * (Real.exp 2 * Real.exp 90) * N * uAB A B * (z : ℝ) ^ 2 *
                  (((L : ℝ) / (B : ℝ)) ^ 2 + (L : ℝ) / (B : ℝ)) := by ring
            _ = _ := by rw [hexp]
  have hLB_le : (L : ℝ) / (B : ℝ) ≤ ((L : ℝ) / (B : ℝ) + 1) * Real.log (3 * N) := by
    have : 0 ≤ (L : ℝ) / (B : ℝ) := by positivity
    nlinarith
  have htot := hext.trans (add_le_add hdiag_bd (mul_le_mul_of_nonneg_left hoff_bd (by norm_num)))
  set C_w : ℝ := 10000 + 32 * C_pair * Real.exp 95
  have hexp92 : Real.exp 92 ≤ Real.exp 95 := Real.exp_le_exp.mpr (by norm_num)
  have hC1 : (1000 : ℝ) + 8 * C_pair * Real.exp 92 ≤ C_w := by
    dsimp only [C_w]; nlinarith [Real.exp_pos 95]
  have hC2 : 8 * C_pair * Real.exp 92 ≤ C_w := by
    dsimp only [C_w]; nlinarith [Real.exp_pos 95]
  have hu_pos := uAB_pos hA hB
  have hfac_nn : 0 ≤ N * uAB A B * (z : ℝ) ^ 2 := by positivity
  have hoff_split :
      2 * (4 * C_pair * Real.exp 92 * N * uAB A B * (z : ℝ) ^ 2 *
        (((L : ℝ) / (B : ℝ)) ^ 2 + (L : ℝ) / (B : ℝ))) ≤
      8 * C_pair * Real.exp 92 * (N * uAB A B * (z : ℝ) ^ 2) *
        (((L : ℝ) / (B : ℝ)) ^ 2 + ((L : ℝ) / (B : ℝ) + 1) * Real.log (3 * N)) := by
    have hlhs : 2 * (4 * C_pair * Real.exp 92 * N * uAB A B * (z : ℝ) ^ 2 *
        (((L : ℝ) / (B : ℝ)) ^ 2 + (L : ℝ) / (B : ℝ))) =
        8 * C_pair * Real.exp 92 * (N * uAB A B * (z : ℝ) ^ 2) *
          (((L : ℝ) / (B : ℝ)) ^ 2 + (L : ℝ) / (B : ℝ)) := by ring
    rw [hlhs]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hLB_le) (by positivity)
  have hcomb :
      1000 * N * uAB A B * (z : ℝ) ^ 2 * (((L : ℝ) / (B : ℝ) + 1) * Real.log (3 * N)) +
      8 * C_pair * Real.exp 92 * (N * uAB A B * (z : ℝ) ^ 2) *
        (((L : ℝ) / (B : ℝ)) ^ 2 + ((L : ℝ) / (B : ℝ) + 1) * Real.log (3 * N)) ≤
      C_w * N * uAB A B * (z : ℝ) ^ 2 *
        (((L : ℝ) / (B : ℝ) + 1) * Real.log (3 * N) + ((L : ℝ) / (B : ℝ)) ^ 2) := by
    have hnn1 : 0 ≤ N * uAB A B * (z : ℝ) ^ 2 * (((L : ℝ) / (B : ℝ) + 1) * Real.log (3 * N)) := by positivity
    have hnn2 : 0 ≤ N * uAB A B * (z : ℝ) ^ 2 * ((L : ℝ) / (B : ℝ)) ^ 2 := by positivity
    nlinarith
  linarith

end
end KcDeviationSpcV2
