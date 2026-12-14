import Mathlib
import Conjectures.Goldbach.ExploreCentralWindowType2ParityBreakingGoldbach.GrhPrimeAp
import Conjectures.Goldbach.ExploreCentralWindowType2ParityBreakingGoldbach.GoldbachDensity
import Conjectures.Goldbach.ExploreCentralWindowType2ParityBreakingGoldbach.AmplitudeEq
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.RosserSource

/-! Lower bound on the rough Goldbach sum `S_rough` via Rosser-Iwaniec linear
sieve (`Dyadic2k.RI.rosser_lower_density`) and GRH in arithmetic progressions. -/

namespace Conjectures.Goldbach.ExploreCentralWindowType2

open Finset Filter
open scoped BigOperators Topology Classical

noncomputable section

private lemma log_1939_div_1000_ge : (66206 : ℝ) / 100000 ≤ Real.log ((1939 : ℝ) / 1000) := by
  let y : ℝ := (939 : ℝ) / 2939
  have hy1 : |y| < 1 := by dsimp [y]; norm_num
  let c : ℕ → ℝ := fun n => 2 * (1 / (2 * (n : ℝ) + 1)) * y ^ (2 * n + 1)
  have hSum : HasSum c (Real.log (1 + y) - Real.log (1 - y)) :=
    Real.hasSum_log_sub_log_of_abs_lt_one hy1
  have hLogEq : Real.log (1 + y) - Real.log (1 - y) = Real.log ((1939 : ℝ) / 1000) := by
    rw [← Real.log_div (by dsimp [y]; norm_num) (by dsimp [y]; norm_num)]
    congr 1
    dsimp [y]
    norm_num
  have hPart : (∑ n ∈ Finset.range 3, c n) ≤ Real.log ((1939 : ℝ) / 1000) := by
    rw [← hLogEq, ← hSum.tsum_eq]
    exact hSum.summable.sum_le_tsum (Finset.range 3) (fun n _ => by dsimp [c]; positivity)
  have hEval : (66206 : ℝ) / 100000 ≤ ∑ n ∈ Finset.range 3, c n := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, c, y]
    norm_num
  exact hEval.trans hPart

private lemma prime_rough_of_sieveSetIndicator {N zB q : ℕ} (hN : 16 ≤ N) (hzB : 3 ≤ zB)
    (hBceil : zB + 1 = ⌈(N : ℝ) ^ ((17 : ℝ) / 100)⌉₊)
    (hq : q ∈ Dyadic2k.P3star.primeInterval zB N)
    (hsift : ∀ p ∈ (Finset.Icc 3 zB).filter (fun p => p.Prime ∧ ¬ p ∣ (2 * N)),
      ¬ p ∣ (2 * N - q)) :
    2 * N - q ∈ (Finset.Icc N (2 * N - 2)).filter
      (fun n : ℕ => ∀ r : ℕ, Nat.Prime r → r ∣ n → (N : ℝ) ^ ((17 : ℝ) / 100) ≤ (r : ℝ)) := by
  obtain ⟨hqI, hqPr⟩ := Finset.mem_filter.mp hq
  obtain ⟨hzBq, hqN⟩ := Finset.mem_Ioc.mp hqI
  have hq3 : 3 < q := by omega
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  intro r hrPr hrdvd
  by_contra! hrLtB
  have hrLtCeil : r < ⌈(N : ℝ) ^ ((17 : ℝ) / 100)⌉₊ := Nat.lt_ceil.mpr hrLtB
  have hrLezB : r ≤ zB := by omega
  by_cases hr2 : r = 2
  · subst hr2
    have h2dvdQ : 2 ∣ q := by
      have hsum : (2 * N - q) + q = 2 * N := Nat.sub_add_cancel (by omega)
      have h2N : 2 ∣ 2 * N := dvd_mul_right 2 N
      rw [← hsum] at h2N
      exact (Nat.dvd_add_right hrdvd).mp h2N
    have hq2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hqPr).mp h2dvdQ
    omega
  · have hr3 : 3 ≤ r := by have := hrPr.two_le; omega
    by_cases hr2N : r ∣ 2 * N
    · have hrdvdQ : r ∣ q := by
        have hsum : (2 * N - q) + q = 2 * N := Nat.sub_add_cancel (by omega)
        rw [← hsum] at hr2N
        exact (Nat.dvd_add_right hrdvd).mp hr2N
      have hrEqQ := (Nat.prime_dvd_prime_iff_eq hrPr hqPr).mp hrdvdQ
      omega
    · have hrMem : r ∈ (Finset.Icc 3 zB).filter (fun p => p.Prime ∧ ¬ p ∣ (2 * N)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr3, hrLezB⟩, hrPr, hr2N⟩
      exact hsift r hrMem hrdvd

private lemma rough_tail_B : ∀ᶠ N : ℕ in atTop,
    (N : ℝ) ^ ((17 : ℝ) / 100) + 1 ≤ ((1 : ℝ) / 20000) * ((N : ℝ) / Real.log (N : ℝ)) := by
  have ho := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 83 / 100 by norm_num)).bound
    (show (0 : ℝ) < 1 / 40000 by norm_num)
  have hPowB := ((tendsto_rpow_atTop (show (0 : ℝ) < 17 / 100 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 10
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually ho,
    hPowB, eventually_ge_atTop (16 : ℕ)] with N hlo hB10 hN16
  change (10 : ℝ) ≤ (N : ℝ) ^ ((17 : ℝ) / 100) at hB10
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogPos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlo' : Real.log (N : ℝ) ≤ ((1 : ℝ) / 40000) * (N : ℝ) ^ ((83 : ℝ) / 100) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hlogPos.le,
      abs_of_nonneg (Real.rpow_nonneg hN0.le _)] using hlo
  have h1 : 2 * (N : ℝ) ^ ((17 : ℝ) / 100) * Real.log (N : ℝ) ≤ ((1 : ℝ) / 20000) * (N : ℝ) := by
    calc
      2 * (N : ℝ) ^ ((17 : ℝ) / 100) * Real.log (N : ℝ)
          ≤ 2 * (N : ℝ) ^ ((17 : ℝ) / 100) * (((1 : ℝ) / 40000) * (N : ℝ) ^ ((83 : ℝ) / 100)) :=
        mul_le_mul_of_nonneg_left hlo' (by positivity)
      _ = ((1 : ℝ) / 20000) * ((N : ℝ) ^ ((17 : ℝ) / 100) * (N : ℝ) ^ ((83 : ℝ) / 100)) := by ring
      _ = ((1 : ℝ) / 20000) * (N : ℝ) := by
        rw [← Real.rpow_add hN0, show (17 : ℝ) / 100 + 83 / 100 = 1 by norm_num, Real.rpow_one]
  have h2 : (N : ℝ) ^ ((17 : ℝ) / 100) + 1 ≤ 2 * (N : ℝ) ^ ((17 : ℝ) / 100) := by linarith only [hB10]
  rw [mul_div_assoc', le_div_iff₀ hlogPos]
  nlinarith only [h1, h2, hlogPos]

private lemma rough_tail_grh (C_ap : ℝ) (hC_ap : 0 < C_ap) : ∀ᶠ N : ℕ in atTop,
    (N : ℝ) ^ ((4998 : ℝ) / 10000) * C_ap * Real.sqrt (N : ℝ) *
      (Real.log (2 * (N : ℝ) * (N : ℝ))) ^ 2 ≤
      ((5 : ℝ) / 10000) * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) := by
  have hEps : 0 < ((5 : ℝ) / 10000) / (9 * C_ap) := by positivity
  have ho := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) (show (0 : ℝ) < 2 / 10000 by norm_num)).bound hEps
  have hLog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 4
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually ho,
    hLog, eventually_ge_atTop (16 : ℕ)] with N hlo hL4 hN16
  change 4 ≤ Real.log (N : ℝ) at hL4
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogPos : 0 < Real.log (N : ℝ) := by linarith only [hL4]
  have hlo' : (Real.log (N : ℝ)) ^ 4 ≤
      (((5 : ℝ) / 10000) / (9 * C_ap)) * (N : ℝ) ^ ((2 : ℝ) / 10000) := by
    have h4 : (Real.log (N : ℝ)) ^ (4 : ℝ) = (Real.log (N : ℝ)) ^ (4 : ℕ) := by
      exact_mod_cast Real.rpow_natCast (Real.log (N : ℝ)) 4
    simpa only [Real.norm_eq_abs, h4, abs_of_nonneg (pow_nonneg hlogPos.le 4),
      abs_of_nonneg (Real.rpow_nonneg hN0.le _)] using hlo
  have hlog2N2 : Real.log (2 * (N : ℝ) * (N : ℝ)) ≤ 3 * Real.log (N : ℝ) := by
    rw [mul_assoc, Real.log_mul (by norm_num) (mul_pos hN0 hN0).ne',
      Real.log_mul hN0.ne' hN0.ne']
    have hlog2 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith only [h]
    linarith only [hlog2, hL4]
  have hsq : (Real.log (2 * (N : ℝ) * (N : ℝ))) ^ 2 ≤ 9 * (Real.log (N : ℝ)) ^ 2 := by
    have h0 : 0 ≤ Real.log (2 * (N : ℝ) * (N : ℝ)) := Real.log_nonneg (by nlinarith only [hN1])
    have := pow_le_pow_left₀ h0 hlog2N2 2
    linarith only [this]
  have hpow : (N : ℝ) ^ ((4998 : ℝ) / 10000) * Real.sqrt (N : ℝ) =
      (N : ℝ) ^ ((9998 : ℝ) / 10000) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN0]; norm_num
  rw [le_div_iff₀ (sq_pos_of_pos hlogPos)]
  calc
    (N : ℝ) ^ ((4998 : ℝ) / 10000) * C_ap * Real.sqrt (N : ℝ) *
        (Real.log (2 * (N : ℝ) * (N : ℝ))) ^ 2 * (Real.log (N : ℝ)) ^ 2
        = C_ap * ((N : ℝ) ^ ((4998 : ℝ) / 10000) * Real.sqrt (N : ℝ)) *
          (Real.log (2 * (N : ℝ) * (N : ℝ))) ^ 2 * (Real.log (N : ℝ)) ^ 2 := by ring
    _ ≤ C_ap * (N : ℝ) ^ ((9998 : ℝ) / 10000) *
          (9 * (Real.log (N : ℝ)) ^ 2) * (Real.log (N : ℝ)) ^ 2 := by
      rw [hpow]; gcongr
    _ = (9 * C_ap) * (N : ℝ) ^ ((9998 : ℝ) / 10000) * (Real.log (N : ℝ)) ^ 4 := by ring
    _ ≤ (9 * C_ap) * (N : ℝ) ^ ((9998 : ℝ) / 10000) *
          ((((5 : ℝ) / 10000) / (9 * C_ap)) * (N : ℝ) ^ ((2 : ℝ) / 10000)) := by gcongr
    _ = ((5 : ℝ) / 10000) * ((N : ℝ) ^ ((9998 : ℝ) / 10000) * (N : ℝ) ^ ((2 : ℝ) / 10000)) := by
      field_simp [(by positivity : (9 * C_ap) ≠ 0)]
    _ = ((5 : ℝ) / 10000) * (N : ℝ) := by
      rw [← Real.rpow_add hN0,
        show (9998 : ℝ) / 10000 + 2 / 10000 = 1 by norm_num, Real.rpow_one]

private lemma rough_sieve_exchange_and_error {C_ap : ℝ} (hC_ap : 0 < C_ap)
    (hAp : ∀ q a L U : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ L → L ≤ U →
      |(((Dyadic2k.P3star.primeInterval L U).filter (fun p => p % q = a % q)).card : ℝ) -
        ((Dyadic2k.P3star.primeInterval L U).card : ℝ) / (q.totient : ℝ)| ≤
        C_ap * Real.sqrt (U : ℝ) * (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2)
    {N zB D : ℕ} (hN : 16 ≤ N) (hzB3 : 3 ≤ zB) (hzB_le_N : zB ≤ N)
    (hD1 : 1 < D) (hDleN : D ≤ N)
    (hP_lt_D : ∀ p ∈ (Finset.Icc 3 zB).filter (fun p => p.Prime ∧ ¬ p ∣ (2 * N)), p < D) :
    let P_N := (Finset.Icc 3 zB).filter (fun p => p.Prime ∧ ¬ p ∣ (2 * N))
    let Q_set := Dyadic2k.P3star.primeInterval zB N
    let w := Dyadic2k.RI.rosserArithmeticWeight P_N D false
    (Q_set.card : ℝ) * Dyadic2k.RI.oddTotientMass D w -
      (D : ℝ) * (C_ap * Real.sqrt (N : ℝ) * (Real.log (2 * (N : ℝ) * (N : ℝ))) ^ 2) ≤
      ∑ q ∈ Q_set, Dyadic2k.RI.sieveSetIndicator P_N (2 * N - q) := by
  let P_N : Finset ℕ := (Finset.Icc 3 zB).filter (fun p => p.Prime ∧ ¬ p ∣ (2 * N))
  let Q_set : Finset ℕ := Dyadic2k.P3star.primeInterval zB N
  let w := Dyadic2k.RI.rosserArithmeticWeight P_N D false
  have hP_odd : ∀ p ∈ P_N, p.Prime ∧ Odd p := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hp3 := (Finset.mem_Icc.mp hp'.1).1
    exact ⟨hp'.2.1, Nat.odd_iff.mpr (hp'.2.1.eq_two_or_odd.resolve_left (by omega))⟩
  have hPoint : (∑ q ∈ Q_set, Dyadic2k.RI.divisorSum w (2 * N - q)) ≤
      ∑ q ∈ Q_set, Dyadic2k.RI.sieveSetIndicator P_N (2 * N - q) := by
    apply Finset.sum_le_sum
    intro q hq
    have hqN := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2
    exact (Dyadic2k.RI.rosser_divisor_sum_sandwich P_N D (by omega : 2 * N - q ≠ 0)
      (fun p hp => (hP_odd p hp).1) hP_lt_D hD1).1
  have hSwap :
      (∑ q ∈ Q_set, Dyadic2k.RI.divisorSum w (2 * N - q)) =
      ∑ d ∈ Dyadic2k.RI.oddModuli D,
        w d * ((Q_set.filter (fun q => d ∣ 2 * N - q)).card : ℝ) := by
    have hEachQ : ∀ q ∈ Q_set,
        Dyadic2k.RI.divisorSum w (2 * N - q) =
        ∑ d ∈ Dyadic2k.RI.oddModuli D, if d ∣ 2 * N - q then w d else 0 := by
      intro q hq
      have hqN := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2
      have hm0 : 2 * N - q ≠ 0 := by omega
      unfold Dyadic2k.RI.divisorSum
      rw [← Finset.sum_filter]
      have hInter1 : (∑ d ∈ (2 * N - q).divisors ∩ Dyadic2k.RI.oddModuli D, w d) =
          ∑ d ∈ (2 * N - q).divisors, w d := by
        apply Finset.sum_subset Finset.inter_subset_left
        intro d hd hnot
        by_contra! hw
        have hs := Dyadic2k.RI.rosserArithmeticWeight_support P_N D false hP_odd hw
        have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
        exact hnot (Finset.mem_inter.mpr ⟨hd,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hs.2.2.1.le⟩, hs.2.1⟩⟩)
      have hInter2 : (2 * N - q).divisors ∩ Dyadic2k.RI.oddModuli D =
          (Dyadic2k.RI.oddModuli D).filter (fun d => d ∣ 2 * N - q) := by
        ext d
        simp only [Finset.mem_inter, Nat.mem_divisors, Finset.mem_filter]
        exact ⟨fun ⟨⟨hd, _⟩, ho⟩ => ⟨ho, hd⟩, fun ⟨ho, hd⟩ => ⟨⟨hd, hm0⟩, ho⟩⟩
      rw [← hInter1, hInter2]
    rw [Finset.sum_congr rfl hEachQ, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    rw [← Finset.sum_filter]
    simp [mul_comm]
  let err (d : ℕ) : ℝ :=
    ((Q_set.filter (fun q => d ∣ 2 * N - q)).card : ℝ) - (Q_set.card : ℝ) / (d.totient : ℝ)
  have hDecomp :
      (∑ d ∈ Dyadic2k.RI.oddModuli D,
        w d * ((Q_set.filter (fun q => d ∣ 2 * N - q)).card : ℝ)) =
      (Q_set.card : ℝ) * Dyadic2k.RI.oddTotientMass D w +
        ∑ d ∈ Dyadic2k.RI.oddModuli D, w d * err d := by
    unfold Dyadic2k.RI.oddTotientMass
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    dsimp [err]
    ring
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hErrAbs : |∑ d ∈ Dyadic2k.RI.oddModuli D, w d * err d| ≤
      (D : ℝ) * (C_ap * Real.sqrt (N : ℝ) * (Real.log (2 * (N : ℝ) * (N : ℝ))) ^ 2) := by
    calc
      |∑ d ∈ Dyadic2k.RI.oddModuli D, w d * err d|
          ≤ ∑ d ∈ Dyadic2k.RI.oddModuli D, |w d * err d| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ Dyadic2k.RI.oddModuli D,
            (C_ap * Real.sqrt (N : ℝ) * (Real.log (2 * (N : ℝ) * (N : ℝ))) ^ 2) := by
        apply Finset.sum_le_sum
        intro d hd
        by_cases hw0 : w d = 0
        · rw [hw0, zero_mul, abs_zero]
          have : 0 ≤ Real.log (2 * (N : ℝ) * (N : ℝ)) := Real.log_nonneg (by nlinarith only [hN1])
          positivity
        · have hs := Dyadic2k.RI.rosserArithmeticWeight_support P_N D false hP_odd hw0
          have hdPos : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdPos
          have hdLeN : (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast hs.2.2.1.le.trans hDleN
          have hcop : (2 * N).Coprime d := by
            apply Nat.coprime_of_dvd
            intro p hp hp2N hpd
            have hpmem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hdPos.ne'⟩
            exact (Finset.mem_filter.mp (hs.2.2.2 hpmem)).2.2 hp2N
          have hFilt : Q_set.filter (fun q => d ∣ 2 * N - q) =
              Q_set.filter (fun q => q % d = (2 * N) % d) := by
            ext q
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hq, hdvd⟩
              have hqN := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2
              exact ⟨hq, (Nat.modEq_iff_dvd' (by omega : q ≤ 2 * N)).mpr hdvd⟩
            · rintro ⟨hq, hmod⟩
              have hqN := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2
              exact ⟨hq, (Nat.modEq_iff_dvd' (by omega : q ≤ 2 * N)).mp hmod⟩
          have herrBound : |err d| ≤
              C_ap * Real.sqrt (N : ℝ) * (Real.log (2 * (N : ℝ) * (N : ℝ))) ^ 2 := by
            dsimp [err]
            rw [hFilt]
            refine (hAp d (2 * N) zB N hdPos hcop (by omega : 2 ≤ zB) hzB_le_N).trans ?_
            have h2dNpos : 0 < 2 * (d : ℝ) * (N : ℝ) := by positivity
            have hlog0 : 0 ≤ Real.log (2 * (d : ℝ) * (N : ℝ)) :=
              Real.log_nonneg (by nlinarith only [hd1, hN1])
            have hlogLe : Real.log (2 * (d : ℝ) * (N : ℝ)) ≤ Real.log (2 * (N : ℝ) * (N : ℝ)) :=
              Real.log_le_log h2dNpos (by nlinarith only [hdLeN, hN1])
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog0 hlogLe 2) (by positivity)
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _)
            (Dyadic2k.RI.rosserArithmeticWeight_abs_le_one P_N D false d)).trans herrBound
      _ = ((Dyadic2k.RI.oddModuli D).card : ℝ) *
            (C_ap * Real.sqrt (N : ℝ) * (Real.log (2 * (N : ℝ) * (N : ℝ))) ^ 2) := by simp
      _ ≤ (D : ℝ) * (C_ap * Real.sqrt (N : ℝ) * (Real.log (2 * (N : ℝ) * (N : ℝ))) ^ 2) := by
        have hcard : (Dyadic2k.RI.oddModuli D).card ≤ D := by
          unfold Dyadic2k.RI.oddModuli
          simpa using Finset.card_le_card (Finset.filter_subset (fun d : ℕ => Odd d) (Finset.Icc 1 D))
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hNeg := neg_le_of_abs_le hErrAbs
  linarith only [hPoint, hSwap, hDecomp, hNeg]

private lemma rough_mass_lower {N zB D : ℕ} (hN16 : 16 ≤ N)
    (hDensN : (1 - (1 : ℝ) / 10000) *
      (Real.exp (-Real.eulerMascheroniConstant) / (((17 : ℝ) / 100) * Real.log (N : ℝ))) *
      singVal N ≤
      Dyadic2k.RI.rosserDensityProduct ((Finset.Icc 3 zB).filter (fun p => p.Prime ∧ ¬ p ∣ (2 * N))))
    (hRlow : Dyadic2k.RI.rosserDensityProduct
        ((Finset.Icc 3 zB).filter (fun p => p.Prime ∧ ¬ p ∣ (2 * N))) *
      (MathlibNt.SieveTheory.suzukiContinuousLowerFactor ((2939 : ℝ) / 1000) -
        Real.exp Real.eulerMascheroniConstant * ((1 : ℝ) / 10000)) ≤
      Dyadic2k.RI.oddTotientMass D
        (Dyadic2k.RI.rosserArithmeticWeight
          ((Finset.Icc 3 zB).filter (fun p => p.Prime ∧ ¬ p ∣ (2 * N))) D false)) :
    ((26493 : ℝ) / 10000) * singVal N / Real.log (N : ℝ) ≤
      Dyadic2k.RI.oddTotientMass D
        (Dyadic2k.RI.rosserArithmeticWeight
          ((Finset.Icc 3 zB).filter (fun p => p.Prime ∧ ¬ p ∣ (2 * N))) D false) := by
  have hlogNpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hSing1 : (1 : ℝ) ≤ singVal N := singVal_ge_one N
  have hFactorEq : MathlibNt.SieveTheory.suzukiContinuousLowerFactor ((2939 : ℝ) / 1000) -
      Real.exp Real.eulerMascheroniConstant * ((1 : ℝ) / 10000) =
      Real.exp Real.eulerMascheroniConstant *
        (2 * Real.log ((1939 : ℝ) / 1000) / ((2939 : ℝ) / 1000) - (1 : ℝ) / 10000) := by
    rw [suzukiContinuousLowerFactor_eq_two_exp_log (by norm_num) (by norm_num)]
    rw [show (2939 : ℝ) / 1000 - 1 = (1939 : ℝ) / 1000 by norm_num]
    ring
  have hFactorGe : Real.exp Real.eulerMascheroniConstant *
      (2 * ((66206 : ℝ) / 100000) / ((2939 : ℝ) / 1000) - (1 : ℝ) / 10000) ≤
      MathlibNt.SieveTheory.suzukiContinuousLowerFactor ((2939 : ℝ) / 1000) -
        Real.exp Real.eulerMascheroniConstant * ((1 : ℝ) / 10000) := by
    rw [hFactorEq]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have hlogGe := log_1939_div_1000_ge
    linarith only [hlogGe]
  have hFactorNN : 0 ≤ Real.exp Real.eulerMascheroniConstant *
      (2 * ((66206 : ℝ) / 100000) / ((2939 : ℝ) / 1000) - (1 : ℝ) / 10000) := by
    apply mul_nonneg (Real.exp_pos _).le; norm_num
  have hDensNN : 0 ≤ (1 - (1 : ℝ) / 10000) *
      (Real.exp (-Real.eulerMascheroniConstant) / (((17 : ℝ) / 100) * Real.log (N : ℝ))) *
      singVal N := by positivity
  have hCancel : Real.exp (-Real.eulerMascheroniConstant) * Real.exp Real.eulerMascheroniConstant = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hNum : (26493 : ℝ) / 10000 ≤
      (1 - (1 : ℝ) / 10000) *
        ((2 * ((66206 : ℝ) / 100000) / ((2939 : ℝ) / 1000) - (1 : ℝ) / 10000) / ((17 : ℝ) / 100)) := by
    norm_num
  calc
    ((26493 : ℝ) / 10000) * singVal N / Real.log (N : ℝ)
        = ((26493 : ℝ) / 10000) * (singVal N / Real.log (N : ℝ)) := by ring
    _ ≤ ((1 - (1 : ℝ) / 10000) *
          ((2 * ((66206 : ℝ) / 100000) / ((2939 : ℝ) / 1000) - (1 : ℝ) / 10000) / ((17 : ℝ) / 100))) *
          (singVal N / Real.log (N : ℝ)) :=
      mul_le_mul_of_nonneg_right hNum (by positivity)
    _ = ((1 - (1 : ℝ) / 10000) *
          (Real.exp (-Real.eulerMascheroniConstant) / (((17 : ℝ) / 100) * Real.log (N : ℝ))) *
          singVal N) *
        (Real.exp Real.eulerMascheroniConstant *
          (2 * ((66206 : ℝ) / 100000) / ((2939 : ℝ) / 1000) - (1 : ℝ) / 10000)) := by
      calc
        _ = ((1 - (1 : ℝ) / 10000) *
            ((2 * ((66206 : ℝ) / 100000) / ((2939 : ℝ) / 1000) - (1 : ℝ) / 10000) / ((17 : ℝ) / 100)) *
            (singVal N / Real.log (N : ℝ))) * 1 := by ring
        _ = ((1 - (1 : ℝ) / 10000) *
            ((2 * ((66206 : ℝ) / 100000) / ((2939 : ℝ) / 1000) - (1 : ℝ) / 10000) / ((17 : ℝ) / 100)) *
            (singVal N / Real.log (N : ℝ))) *
            (Real.exp (-Real.eulerMascheroniConstant) * Real.exp Real.eulerMascheroniConstant) := by
          rw [hCancel]
        _ = _ := by ring
    _ ≤ Dyadic2k.RI.rosserDensityProduct ((Finset.Icc 3 zB).filter (fun p => p.Prime ∧ ¬ p ∣ (2 * N))) *
        (MathlibNt.SieveTheory.suzukiContinuousLowerFactor ((2939 : ℝ) / 1000) -
          Real.exp Real.eulerMascheroniConstant * ((1 : ℝ) / 10000)) :=
      mul_le_mul hDensN hFactorGe hFactorNN (hDensNN.trans hDensN)
    _ ≤ _ := hRlow

/-- Lower bound on the rough Goldbach sum `S_rough` from Rosser's lower sieve under GRH. -/
theorem rough_goldbach_count_eventually_ge (hGRH : GrhHyp) :
    ∀ᶠ N : ℕ in atTop,
      let B : ℝ := (N : ℝ) ^ ((17 : ℝ) / 100)
      let I_rough : Finset ℕ := (Finset.Icc N (2 * N - 2)).filter
        (fun n : ℕ => ∀ r : ℕ, Nat.Prime r → r ∣ n → B ≤ (r : ℝ))
      ((26485 : ℝ) / 10000) * singVal N * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) ≤
        ∑ n ∈ I_rough, (if Nat.Prime (2 * N - n) then (1 : ℝ) else 0) := by
  obtain ⟨C_ap, hC_ap, hAp⟩ := grh_primeInterval_ap_error hGRH
  let s_lo : ℝ := (2939 : ℝ) / 1000
  let ε_rosser : ℝ := Real.exp Real.eulerMascheroniConstant * ((1 : ℝ) / 10000)
  have hD_tend : Tendsto (fun N : ℕ => ⌊(N : ℝ) ^ ((4998 : ℝ) / 10000)⌋₊) atTop atTop := by
    have hpow := (tendsto_rpow_atTop (show (0 : ℝ) < 4998 / 10000 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine tendsto_atTop.mpr (fun M => ?_)
    filter_upwards [hpow.eventually_ge_atTop (M : ℝ)] with N hN
    exact Nat.le_floor hN
  have hRosser := hD_tend.eventually
    (Dyadic2k.RI.rosser_lower_density (s := s_lo) (ε := ε_rosser) (by dsimp [s_lo]; norm_num) (by positivity))
  have hPowGap := ((tendsto_rpow_atTop (show (0 : ℝ) < 17 / 100000 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2
  have hPowB := ((tendsto_rpow_atTop (show (0 : ℝ) < 17 / 100 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 10
  filter_upwards [
    hRosser,
    rosserDensityProduct_roughPrimes_eventually_ge ((1 : ℝ) / 10000) (by norm_num),
    primeCounting_eventually_ge ((1 : ℝ) / 20000) (by norm_num),
    hD_tend.eventually_ge_atTop (10 : ℕ),
    hPowGap, hPowB, rough_tail_B, rough_tail_grh C_ap hC_ap,
    eventually_ge_atTop (16 : ℕ)] with
      N hRosN hDensN hPntN hD10 hGap hB10 hTB hTGrh hN16
  dsimp only
  change (2 : ℝ) ≤ (N : ℝ) ^ ((17 : ℝ) / 100000) at hGap
  change (10 : ℝ) ≤ (N : ℝ) ^ ((17 : ℝ) / 100) at hB10
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlogNpos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  let B : ℝ := (N : ℝ) ^ ((17 : ℝ) / 100)
  let zB : ℕ := ⌈B⌉₊ - 1
  let D : ℕ := ⌊(N : ℝ) ^ ((4998 : ℝ) / 10000)⌋₊
  let P_N : Finset ℕ := (Finset.Icc 3 zB).filter (fun p => p.Prime ∧ ¬ p ∣ (2 * N))
  let I_rough : Finset ℕ := (Finset.Icc N (2 * N - 2)).filter
    (fun n : ℕ => ∀ r : ℕ, Nat.Prime r → r ∣ n → B ≤ (r : ℝ))
  have hBceil1 : 10 ≤ ⌈B⌉₊ := by
    have h1 : (10 : ℝ) ≤ (⌈B⌉₊ : ℝ) := hB10.trans (Nat.le_ceil B)
    exact_mod_cast h1
  have hzB3 : 3 ≤ zB := by dsimp [zB]; omega
  have hBceilEq : zB + 1 = ⌈B⌉₊ := by dsimp [zB]; omega
  have hzB_lt_B : (zB : ℝ) < B := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ B by dsimp [B]; positivity)
    have hcast : (zB : ℝ) = (⌈B⌉₊ : ℝ) - 1 := by
      dsimp [zB]; rw [Nat.cast_sub (by omega : 1 ≤ ⌈B⌉₊), Nat.cast_one]
    linarith only [hlt, hcast]
  have hzB_le_N : zB ≤ N := by
    have hBN : B ≤ (N : ℝ) := Real.rpow_le_self_of_one_le hN1.le (by norm_num)
    exact_mod_cast hzB_lt_B.le.trans hBN
  have hDleN : D ≤ N := by
    have h1 : (D : ℝ) ≤ (N : ℝ) :=
      (Nat.floor_le (Real.rpow_nonneg hNpos.le _)).trans
        (Real.rpow_le_self_of_one_le hN1.le (by norm_num))
    exact_mod_cast h1
  have hB_le_Droot : B ≤ (D : ℝ) ^ (1 / s_lo) := by
    have hPow2 : 2 * (N : ℝ) ^ ((49963 : ℝ) / 100000) ≤ (N : ℝ) ^ ((4998 : ℝ) / 10000) := by
      calc
        2 * (N : ℝ) ^ ((49963 : ℝ) / 100000)
            ≤ (N : ℝ) ^ ((17 : ℝ) / 100000) * (N : ℝ) ^ ((49963 : ℝ) / 100000) :=
          mul_le_mul_of_nonneg_right hGap (Real.rpow_nonneg hNpos.le _)
        _ = (N : ℝ) ^ ((4998 : ℝ) / 10000) := by
          rw [← Real.rpow_add hNpos]; norm_num
    have hDhalf : (N : ℝ) ^ ((4998 : ℝ) / 10000) / 2 ≤ (D : ℝ) := by
      have hlt : (N : ℝ) ^ ((4998 : ℝ) / 10000) < (D : ℝ) + 1 :=
        Nat.lt_floor_add_one ((N : ℝ) ^ ((4998 : ℝ) / 10000))
      have h10 : (10 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD10
      linarith only [hlt, h10]
    have hPowD : (N : ℝ) ^ ((49963 : ℝ) / 100000) ≤ (D : ℝ) := by linarith only [hPow2, hDhalf]
    have hR := Real.rpow_le_rpow (Real.rpow_nonneg hNpos.le _) hPowD
      (show 0 ≤ 1 / s_lo by dsimp [s_lo]; positivity)
    rw [← Real.rpow_mul hNpos.le] at hR
    convert hR using 2
    dsimp [s_lo]; norm_num
  have hP_prime : ∀ p ∈ P_N, p.Prime ∧ 2 < p := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hp3 := (Finset.mem_Icc.mp hp'.1).1
    exact ⟨hp'.2.1, by omega⟩
  have hP_cut : ∀ p ∈ P_N, p < ⌈(D : ℝ) ^ (1 / s_lo)⌉₊ := by
    intro p hp
    have hpzB : (p : ℝ) ≤ (zB : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    exact Nat.lt_ceil.mpr ((hpzB.trans_lt hzB_lt_B).trans_le hB_le_Droot)
  have hP_lt_D : ∀ p ∈ P_N, p < D := by
    intro p hp
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
    have hrootLe : (D : ℝ) ^ (1 / s_lo) ≤ (D : ℝ) :=
      Real.rpow_le_self_of_one_le hD1 (by dsimp [s_lo]; norm_num)
    have hpzB : (p : ℝ) ≤ (zB : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    exact_mod_cast (hpzB.trans_lt hzB_lt_B).trans_le (hB_le_Droot.trans hrootLe)
  let Q_set : Finset ℕ := Dyadic2k.P3star.primeInterval zB N
  have hSroughGeSift :
      (∑ q ∈ Q_set, Dyadic2k.RI.sieveSetIndicator P_N (2 * N - q)) ≤
      ∑ n ∈ I_rough, (if Nat.Prime (2 * N - n) then (1 : ℝ) else 0) := by
    let Q_sift := Q_set.filter (fun q => ∀ p ∈ P_N, ¬ p ∣ (2 * N - q))
    have hLeft : (∑ q ∈ Q_set, Dyadic2k.RI.sieveSetIndicator P_N (2 * N - q)) = (Q_sift.card : ℝ) := by
      unfold Dyadic2k.RI.sieveSetIndicator
      rw [← Finset.sum_filter]; simp [Q_sift]
    have hRight : (∑ n ∈ I_rough, (if Nat.Prime (2 * N - n) then (1 : ℝ) else 0)) =
        ((I_rough.filter (fun n => Nat.Prime (2 * N - n))).card : ℝ) := by
      rw [← Finset.sum_filter]; simp
    rw [hLeft, hRight]
    have hInj : Set.InjOn (fun q => 2 * N - q) Q_sift := by
      intro a ha b hb hab
      have haN := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2
      have hbN := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1).2
      dsimp only at hab; omega
    have hSub : Q_sift.image (fun q => 2 * N - q) ⊆ I_rough.filter (fun n => Nat.Prime (2 * N - n)) := by
      intro n hn
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hqQ, hqSift⟩ := Finset.mem_filter.mp hq
      have hqPr := (Finset.mem_filter.mp hqQ).2
      have hqN := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hqQ).1).2
      refine Finset.mem_filter.mpr ⟨prime_rough_of_sieveSetIndicator hN16 hzB3 hBceilEq hqQ hqSift, ?_⟩
      rwa [Nat.sub_sub_self (by omega)]
    have hc := Finset.card_le_card hSub
    rw [Finset.card_image_of_injOn hInj] at hc
    exact_mod_cast hc
  have hExch := rough_sieve_exchange_and_error hC_ap hAp hN16 hzB3 hzB_le_N (by omega) hDleN hP_lt_D
  have hQcard : (1 - (1 : ℝ) / 10000) * ((N : ℝ) / Real.log (N : ℝ)) ≤ (Q_set.card : ℝ) := by
    have hEq : (Nat.primeCounting N : ℝ) ≤ (Q_set.card : ℝ) + (zB : ℝ) := by
      have hSub : (Finset.range (N + 1)).filter Nat.Prime ⊆ Q_set ∪ Finset.Icc 1 zB := by
        intro p hp
        obtain ⟨hpR, hpPr⟩ := Finset.mem_filter.mp hp
        have hpN : p ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hpR)
        by_cases hpz : p ≤ zB
        · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hpPr.one_le, hpz⟩)
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hpN⟩, hpPr⟩)
      have hc := (Finset.card_le_card hSub).trans (Finset.card_union_le _ _)
      have hpc : Nat.primeCounting N = ((Finset.range (N + 1)).filter Nat.Prime).card := by
        rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
      rw [← hpc, Nat.card_Icc] at hc
      have hc' : Nat.primeCounting N ≤ Q_set.card + zB := by omega
      exact_mod_cast hc'
    have hzBle : (zB : ℝ) ≤ ((1 : ℝ) / 20000) * ((N : ℝ) / Real.log (N : ℝ)) :=
      (by linarith only [hzB_lt_B] : (zB : ℝ) ≤ B + 1).trans hTB
    linarith only [hPntN, hEq, hzBle]
  have hMass := rough_mass_lower hN16 hDensN (hRosN P_N hP_prime hP_cut)
  have hMainProd :
      ((26493 : ℝ) / 10000) * (1 - (1 : ℝ) / 10000) * singVal N * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) ≤
        (Q_set.card : ℝ) * Dyadic2k.RI.oddTotientMass D (Dyadic2k.RI.rosserArithmeticWeight P_N D false) := by
    have hSing1 := singVal_ge_one N
    have h1 := mul_le_mul hQcard hMass (by positivity) (by positivity)
    refine le_trans ?_ h1
    apply le_of_eq; ring
  have hErrBound :
      (D : ℝ) * (C_ap * Real.sqrt (N : ℝ) * (Real.log (2 * (N : ℝ) * (N : ℝ))) ^ 2) ≤
        ((5 : ℝ) / 10000) * singVal N * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) := by
    have hSing1 := singVal_ge_one N
    have hDle : (D : ℝ) ≤ (N : ℝ) ^ ((4998 : ℝ) / 10000) := Nat.floor_le (Real.rpow_nonneg hNpos.le _)
    have hStep1 : (D : ℝ) * (C_ap * Real.sqrt (N : ℝ) * (Real.log (2 * (N : ℝ) * (N : ℝ))) ^ 2) ≤
        ((5 : ℝ) / 10000) * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) := by
      calc
        _ ≤ (N : ℝ) ^ ((4998 : ℝ) / 10000) *
              (C_ap * Real.sqrt (N : ℝ) * (Real.log (2 * (N : ℝ) * (N : ℝ))) ^ 2) :=
          mul_le_mul_of_nonneg_right hDle (by positivity)
        _ = (N : ℝ) ^ ((4998 : ℝ) / 10000) * C_ap * Real.sqrt (N : ℝ) *
              (Real.log (2 * (N : ℝ) * (N : ℝ))) ^ 2 := by ring
        _ ≤ _ := hTGrh
    have hNN : 0 ≤ ((5 : ℝ) / 10000) * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) := by positivity
    calc
      _ ≤ ((5 : ℝ) / 10000) * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) := hStep1
      _ ≤ singVal N * (((5 : ℝ) / 10000) * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2)) := by
        nlinarith only [hSing1, hNN]
      _ = _ := by ring
  have hFinalConst : (26485 : ℝ) / 10000 ≤
      (26493 : ℝ) / 10000 * (1 - (1 : ℝ) / 10000) - (5 : ℝ) / 10000 := by norm_num
  have hBaseNN : 0 ≤ singVal N * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) := by
    have := singVal_ge_one N; positivity
  have hFinal :
      ((26485 : ℝ) / 10000) * singVal N * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) ≤
        ((26493 : ℝ) / 10000) * (1 - (1 : ℝ) / 10000) * singVal N * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) -
        ((5 : ℝ) / 10000) * singVal N * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) := by
    calc
      ((26485 : ℝ) / 10000) * singVal N * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2)
          = ((26485 : ℝ) / 10000) * (singVal N * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2)) := by ring
      _ ≤ ((26493 : ℝ) / 10000 * (1 - (1 : ℝ) / 10000) - (5 : ℝ) / 10000) *
            (singVal N * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2)) :=
        mul_le_mul_of_nonneg_right hFinalConst hBaseNN
      _ = _ := by ring
  dsimp only at hExch
  have hExch' : (Q_set.card : ℝ) *
      Dyadic2k.RI.oddTotientMass D (Dyadic2k.RI.rosserArithmeticWeight P_N D false) -
      (D : ℝ) * (C_ap * Real.sqrt (N : ℝ) * (Real.log (2 * (N : ℝ) * (N : ℝ))) ^ 2) ≤
      ∑ q ∈ Q_set, Dyadic2k.RI.sieveSetIndicator P_N (2 * N - q) := hExch
  linarith only [hFinal, hMainProd, hErrBound, hExch', hSroughGeSift]

end
end Conjectures.Goldbach.ExploreCentralWindowType2
