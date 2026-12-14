import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SiegelWalfiszGrhPart1
namespace Conjectures.Goldbach.Maynard11over21
open Finset Filter
open scoped BigOperators Classical
noncomputable section
lemma nat_le_two_mul_totient_sq : ∀ q : ℕ, 1 ≤ q → q ≤ 2 * q.totient ^ 2 := by

  have hOdd : ∀ m : ℕ, 1 ≤ m → Odd m → m ≤ m.totient ^ 2 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm1 hodd
      rcases eq_or_lt_of_le hm1 with rfl | hmGt1
      · norm_num
      · let p := m.minFac
        have hpPr : p.Prime := Nat.minFac_prime (by omega)
        have hp3 : 3 ≤ p := by
          have hp2 : 2 ≤ p := hpPr.two_le
          have hne2 : p ≠ 2 := by
            intro heq
            have h2dvd : 2 ∣ m := heq ▸ Nat.minFac_dvd m
            obtain ⟨k, hk⟩ := hodd
            omega
          omega
        let k := m.factorization p
        have hk1 : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hpPr (by omega) (Nat.minFac_dvd m)
        have hpkDvd : p ^ k ∣ m := Nat.ordProj_dvd m p
        let r := m / p ^ k
        have hmEq : m = p ^ k * r := (Nat.mul_div_cancel' hpkDvd).symm
        have hcop : Nat.Coprime (p ^ k) r :=
          (Nat.coprime_ordCompl (n := m) hpPr (by omega)).pow_left k
        have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hmEq; omega)
        have hrOdd : Odd r := by
          obtain ⟨t, ht⟩ := hodd
          by_contra hnot
          rw [Nat.not_odd_iff_even] at hnot
          obtain ⟨u, hu⟩ := hnot
          have : 2 ∣ r := ⟨u, by omega⟩
          have : 2 ∣ m := hmEq ▸ dvd_mul_of_dvd_right this (p ^ k)
          omega
        have hrLt : r < m := by
          have hpkGt1 : 1 < p ^ k := one_lt_pow₀ hpPr.one_lt (by omega)
          nlinarith
        have hih : r ≤ r.totient ^ 2 := ih r hrLt hr1 hrOdd
        have hPhiPk : (p ^ k).totient = p ^ (k - 1) * (p - 1) := Nat.totient_prime_pow hpPr (by omega)
        have hPkLe : p ^ k ≤ (p ^ k).totient ^ 2 := by
          rw [hPhiPk, mul_pow, ← pow_mul]
          have hSub : p ≤ (p - 1) ^ 2 := by zify [show 1 ≤ p by omega]; nlinarith [hp3]
          have hExp : k - 1 ≤ (k - 1) * 2 := by omega
          have hPow : p ^ (k - 1) ≤ p ^ ((k - 1) * 2) := Nat.pow_le_pow_right hpPr.pos hExp
          have hEqPk : p ^ k = p ^ (k - 1) * p := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
          rw [hEqPk]
          exact Nat.mul_le_mul hPow hSub
        have hPhiMul : m.totient = (p ^ k).totient * r.totient := by
          rw [hmEq, Nat.totient_mul hcop]
        rw [hPhiMul, mul_pow, hmEq]
        exact Nat.mul_le_mul hPkLe hih

  intro q hq1
  let a := q.factorization 2
  let m := q / 2 ^ a
  have h2aDvd : 2 ^ a ∣ q := Nat.ordProj_dvd q 2
  have hqEq : q = 2 ^ a * m := (Nat.mul_div_cancel' h2aDvd).symm
  have hcop : Nat.Coprime (2 ^ a) m :=
    (Nat.coprime_ordCompl (n := q) Nat.prime_two (by omega)).pow_left a
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hqEq; omega)
  have hmOdd : Odd m := by
    have hnot2 : ¬ (2 ∣ m) := by
      intro h2
      have hmul : 2 ^ (a + 1) ∣ q := by
        rw [pow_succ, hqEq]; exact mul_dvd_mul_left (2 ^ a) h2
      have hle := Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega) |>.mp hmul
      dsimp [a] at hle; omega
    exact Nat.odd_iff.mpr (by omega)
  have h2aLe : 2 ^ a ≤ 2 * (2 ^ a).totient ^ 2 := by
    rcases eq_or_ne a 0 with ha0 | ha0
    · rw [ha0]; norm_num
    · rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
      simp only [show 2 - 1 = 1 by norm_num, mul_one, ← pow_mul]
      have h1 : 2 * 2 ^ ((a - 1) * 2) = 2 ^ ((a - 1) * 2 + 1) := by rw [pow_succ, mul_comm]
      rw [h1]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmLe : m ≤ m.totient ^ 2 := hOdd m hm1 hmOdd
  have hPhiMul : q.totient = (2 ^ a).totient * m.totient := by
    rw [hqEq, Nat.totient_mul hcop]
  rw [hPhiMul, mul_pow, hqEq]
  exact (Nat.mul_le_mul h2aLe hmLe).trans_eq (mul_assoc 2 _ _)




lemma norm_apWeightC_sum_large_q_le {B₀ N : ℝ} {α : ℕ → ℂ} {L' U' d q : ℕ} {b : ℤ}
    (hN3 : 3 ≤ N) (hL' : ⌊N⌋₊ < L') (hU' : U' ≤ ⌊2 * N⌋₊) (hq1 : 1 ≤ q)
    (hDiv : DivisorBounded B₀ α) :
    let k₀ : ℕ := ⌈max B₀ 0⌉₊
    ‖∑ n ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d), α n * apWeightC b q n‖ ≤
      (6 * N / Real.sqrt (q : ℝ) + 4 * Real.sqrt N) *
        (Real.log (2 * N) + 1) ^ (2 ^ (2 * k₀)) := by
  intro k₀
  have hFl2N1 : 1 ≤ ⌊2 * N⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hFl2Nle : (⌊2 * N⌋₊ : ℝ) ≤ 2 * N := Nat.floor_le (by linarith)
  have hLogLe : Real.log (⌊2 * N⌋₊ : ℝ) + 1 ≤ Real.log (2 * N) + 1 := by
    have := Real.log_le_log (by exact_mod_cast hFl2N1) hFl2Nle; linarith
  have hLogGe1 : (1 : ℝ) ≤ Real.log (2 * N) + 1 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * N by linarith); linarith
  have hLogPos : 0 < Real.log (2 * N) + 1 := by linarith
  have hSub : (Finset.Icc L' U').filter (fun n => Nat.Coprime n d) ⊆ Finset.Icc 1 ⌊2 * N⌋₊ := by
    intro n hn
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    have hflN : 1 ≤ ⌊N⌋₊ := Nat.le_floor (by norm_num; linarith)
    exact Finset.mem_Icc.mpr ⟨by omega, hhi.trans hU'⟩
  have hTauLe : ∀ n ∈ Finset.Icc 1 ⌊2 * N⌋₊, ‖α n‖ ≤ ((n.divisors.card : ℝ) ^ k₀) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hdiv1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩⟩)
    calc ‖α n‖ ≤ (n.divisors.card : ℝ) ^ B₀ := hDiv n hn1
      _ ≤ (n.divisors.card : ℝ) ^ (k₀ : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hdiv1 ((le_max_left B₀ 0).trans (Nat.le_ceil _))
      _ = (n.divisors.card : ℝ) ^ k₀ := Real.rpow_natCast _ k₀
  have hDivSum : ∀ k : ℕ, (∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊, ((n.divisors.card : ℝ) ^ k)) ≤
      2 * N * (Real.log (2 * N) + 1) ^ (2 ^ k) := by
    intro k
    have h1 := sum_divisors_pow_le_log k hFl2N1
    have hnn : 0 ≤ Real.log (⌊2 * N⌋₊ : ℝ) + 1 := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ (⌊2 * N⌋₊ : ℝ) by exact_mod_cast hFl2N1); linarith
    exact h1.trans (mul_le_mul hFl2Nle (pow_le_pow_left₀ hnn hLogLe (2 ^ k)) (by positivity) (by linarith))

  have hTri :
      ‖∑ n ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d), α n * apWeightC b q n‖ ≤
      (∑ n ∈ (Finset.Icc 1 ⌊2 * N⌋₊).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - b)), ((n.divisors.card : ℝ) ^ k₀)) +
      ((1 : ℝ) / (q.totient : ℝ)) * (∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊, ((n.divisors.card : ℝ) ^ k₀)) := by
    calc
      ‖∑ n ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d), α n * apWeightC b q n‖
          ≤ ∑ n ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d), ‖α n * apWeightC b q n‖ :=
        norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊, ‖α n‖ * ‖apWeightC b q n‖ := by
        simp_rw [norm_mul]
        exact Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊,
            (((n.divisors.card : ℝ) ^ k₀) * (if (q : ℤ) ∣ ((n : ℤ) - b) then (1 : ℝ) else 0) +
             ((1 : ℝ) / (q.totient : ℝ)) * ((n.divisors.card : ℝ) ^ k₀)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have h1 := mul_le_mul (hTauLe n hn) (norm_apWeightC_le b q n) (norm_nonneg _) (by positivity)
        linarith [show ((n.divisors.card : ℝ) ^ k₀) *
            ((if (q : ℤ) ∣ ((n : ℤ) - b) then (1 : ℝ) else 0) + (1 : ℝ) / (q.totient : ℝ)) =
          ((n.divisors.card : ℝ) ^ k₀) * (if (q : ℤ) ∣ ((n : ℤ) - b) then (1 : ℝ) else 0) +
            ((1 : ℝ) / (q.totient : ℝ)) * ((n.divisors.card : ℝ) ^ k₀) by ring]
      _ = _ := by
        simp_rw [mul_ite, mul_one, mul_zero]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter]

  have hTerm1 :
      (∑ n ∈ (Finset.Icc 1 ⌊2 * N⌋₊).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - b)), ((n.divisors.card : ℝ) ^ k₀)) ≤
      (2 * N / Real.sqrt (q : ℝ) + 4 * Real.sqrt N) * (Real.log (2 * N) + 1) ^ (2 ^ (2 * k₀)) := by
    let S := (Finset.Icc 1 ⌊2 * N⌋₊).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - b))
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun n => ((n.divisors.card : ℝ) ^ k₀))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hCS
    have hScard : (S.card : ℝ) ≤ 2 * N / (q : ℝ) + 2 :=
      (card_ap_Icc_le ⌊2 * N⌋₊ q b hq1).trans
        (add_le_add (div_le_div_of_nonneg_right hFl2Nle (Nat.cast_nonneg q)) le_rfl)
    have hSum2 : (∑ n ∈ S, (((n.divisors.card : ℝ) ^ k₀) ^ 2)) ≤
        2 * N * (Real.log (2 * N) + 1) ^ (2 ^ (2 * k₀)) := by
      have hEq : (∑ n ∈ S, (((n.divisors.card : ℝ) ^ k₀) ^ 2)) =
          ∑ n ∈ S, ((n.divisors.card : ℝ) ^ (2 * k₀)) :=
        Finset.sum_congr rfl fun _ _ => by rw [← pow_mul, mul_comm]
      rw [hEq]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)).trans
        (hDivSum (2 * k₀))
    have hSq : (∑ n ∈ S, ((n.divisors.card : ℝ) ^ k₀)) ^ 2 ≤
        (2 * N / (q : ℝ) + 2) * (2 * N * (Real.log (2 * N) + 1) ^ (2 ^ (2 * k₀))) :=
      hCS.trans (mul_le_mul hScard hSum2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    have hRt := Real.le_sqrt_of_sq_le hSq
    have hExpLe : Real.sqrt ((Real.log (2 * N) + 1) ^ (2 ^ (2 * k₀))) ≤ (Real.log (2 * N) + 1) ^ (2 ^ (2 * k₀)) := by
      have h1 : (1 : ℝ) ≤ (Real.log (2 * N) + 1) ^ (2 ^ (2 * k₀)) := one_le_pow₀ hLogGe1
      exact Real.sqrt_le_iff.mpr ⟨by linarith only [h1], by nlinarith only [h1]⟩
    have hSqrtAdd : Real.sqrt ((2 * N / (q : ℝ) + 2) * (2 * N)) ≤ 2 * N / Real.sqrt (q : ℝ) + 4 * Real.sqrt N := by
      have hExpand : (2 * N / (q : ℝ) + 2) * (2 * N) = (2 * N / Real.sqrt (q : ℝ)) ^ 2 + (2 * Real.sqrt N) ^ 2 := by
        have hqPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hqPos.le, Real.sq_sqrt (by linarith : 0 ≤ N)]; ring
      rw [hExpand]
      have hSqLe : (2 * N / Real.sqrt (q : ℝ)) ^ 2 + (2 * Real.sqrt N) ^ 2 ≤
          (2 * N / Real.sqrt (q : ℝ) + 4 * Real.sqrt N) ^ 2 := by
        have hnn1 : 0 ≤ 2 * N / Real.sqrt (q : ℝ) := by positivity
        have hnn2 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg N
        nlinarith only [hnn1, hnn2]
      exact (Real.sqrt_le_sqrt hSqLe).trans_eq (Real.sqrt_sq (by positivity))
    have hEqProd : (2 * N / (q : ℝ) + 2) * (2 * N * (Real.log (2 * N) + 1) ^ (2 ^ (2 * k₀))) =
        ((2 * N / (q : ℝ) + 2) * (2 * N)) * (Real.log (2 * N) + 1) ^ (2 ^ (2 * k₀)) := by ring
    rw [hEqProd, Real.sqrt_mul (by positivity)] at hRt
    exact hRt.trans (mul_le_mul hSqrtAdd hExpLe (Real.sqrt_nonneg _) (by positivity))

  have hTerm2 :
      ((1 : ℝ) / (q.totient : ℝ)) * (∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊, ((n.divisors.card : ℝ) ^ k₀)) ≤
      (4 * N / Real.sqrt (q : ℝ)) * (Real.log (2 * N) + 1) ^ (2 ^ (2 * k₀)) := by
    have hPhiGe : Real.sqrt (q : ℝ) ≤ Real.sqrt 2 * (q.totient : ℝ) := by
      have h1 : (q : ℝ) ≤ 2 * (q.totient : ℝ) ^ 2 := by exact_mod_cast nat_le_two_mul_totient_sq q hq1
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq (Nat.cast_nonneg _)] at h2
    have hInvPhi : (1 : ℝ) / (q.totient : ℝ) ≤ 2 / Real.sqrt (q : ℝ) := by
      have hqPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      have hpPos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
      have hRt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      rw [div_le_div_iff₀ hpPos (Real.sqrt_pos.mpr hqPos), one_mul]
      nlinarith only [hPhiGe, hRt2, hpPos]
    have hPowLe : (Real.log (2 * N) + 1) ^ (2 ^ k₀) ≤ (Real.log (2 * N) + 1) ^ (2 ^ (2 * k₀)) :=
      pow_le_pow_right₀ hLogGe1 (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hSumLe : (∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊, ((n.divisors.card : ℝ) ^ k₀)) ≤
        2 * N * (Real.log (2 * N) + 1) ^ (2 ^ (2 * k₀)) :=
      (hDivSum k₀).trans (mul_le_mul_of_nonneg_left hPowLe (by linarith))
    calc
      ((1 : ℝ) / (q.totient : ℝ)) * (∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊, ((n.divisors.card : ℝ) ^ k₀))
          ≤ (2 / Real.sqrt (q : ℝ)) * (2 * N * (Real.log (2 * N) + 1) ^ (2 ^ (2 * k₀))) :=
        mul_le_mul hInvPhi hSumLe (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = (4 * N / Real.sqrt (q : ℝ)) * (Real.log (2 * N) + 1) ^ (2 ^ (2 * k₀)) := by ring
  linarith only [hTri, hTerm1, hTerm2, show
    (2 * N / Real.sqrt (q : ℝ) + 4 * Real.sqrt N) * (Real.log (2 * N) + 1) ^ (2 ^ (2 * k₀)) +
    (4 * N / Real.sqrt (q : ℝ)) * (Real.log (2 * N) + 1) ^ (2 ^ (2 * k₀)) =
    (6 * N / Real.sqrt (q : ℝ) + 4 * Real.sqrt N) * (Real.log (2 * N) + 1) ^ (2 ^ (2 * k₀)) by ring]




lemma card_not_squarefree_rough_le {U : ℕ} {z : ℝ} (hz2 : 2 ≤ z) :
    (((Finset.Icc 1 U).filter (fun n => IsRoughGt z n ∧ ¬ Squarefree n)).card : ℝ) ≤
      2 * (U : ℝ) / z := by
  let K₀ : ℕ := ⌊z⌋₊
  have hK0ge2 : 2 ≤ K₀ := Nat.le_floor hz2
  have hSub : (Finset.Icc 1 U).filter (fun n => IsRoughGt z n ∧ ¬ Squarefree n) ⊆
      (Finset.Icc (K₀ + 1) U).biUnion (fun k => (Finset.Icc 1 U).filter (fun n => k * k ∣ n)) := by
    intro n hn
    obtain ⟨hnI, hrough, hnsq⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnU⟩ := Finset.mem_Icc.mp hnI
    rw [Squarefree] at hnsq
    push Not at hnsq
    obtain ⟨x, hxDvd, hxNotUnit⟩ := hnsq
    have hx2 : 2 ≤ x := by
      have hx0 : x ≠ 0 := by intro h0; rw [h0, zero_mul, zero_dvd_iff] at hxDvd; omega
      have hx1 : x ≠ 1 := by intro h1; exact hxNotUnit (h1 ▸ isUnit_one)
      omega
    let p := x.minFac
    have hpPr : p.Prime := Nat.minFac_prime (by omega)
    have hpDvdX : p ∣ x := Nat.minFac_dvd x
    have hppDvdN : p * p ∣ n := (mul_dvd_mul hpDvdX hpDvdX).trans hxDvd
    have hpDvdN : p ∣ n := (dvd_mul_right p p).trans hppDvdN
    have hpGtZ : z < (p : ℝ) := hrough p hpPr hpDvdN
    have hpLo : K₀ + 1 ≤ p := by
      have h1 : (K₀ : ℝ) < (p : ℝ) := (Nat.floor_le (by linarith)).trans_lt hpGtZ
      have h2 : K₀ < p := by exact_mod_cast h1
      omega
    have hpHi : p ≤ U := by
      have h1 : p ≤ p * p := Nat.le_mul_self p
      have h2 : p * p ≤ n := Nat.le_of_dvd (by omega) hppDvdN
      omega
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_Icc.mpr ⟨hpLo, hpHi⟩,
      Finset.mem_filter.mpr ⟨hnI, hppDvdN⟩⟩
  have hCardEach : ∀ k ∈ Finset.Icc (K₀ + 1) U,
      (((Finset.Icc 1 U).filter (fun n => k * k ∣ n)).card : ℝ) ≤
        (U : ℝ) * ((1 : ℝ) / ((k : ℝ) - 1) - (1 : ℝ) / (k : ℝ)) := by
    intro k hk
    have hk2 : 2 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
    have hInj : ((Finset.Icc 1 U).filter (fun n => k * k ∣ n)).card ≤ U / (k * k) := by
      have hMap : ((Finset.Icc 1 U).filter (fun n => k * k ∣ n)).image (fun n => n / (k * k)) ⊆
          Finset.Icc 1 (U / (k * k)) := by
        intro m hm
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
        obtain ⟨hnI, hdvd⟩ := Finset.mem_filter.mp hn
        obtain ⟨hn1, hnU⟩ := Finset.mem_Icc.mp hnI
        have hkkPos : 0 < k * k := by positivity
        have hpos : 1 ≤ n / (k * k) := by
          obtain ⟨q, rfl⟩ := hdvd
          rw [Nat.mul_div_cancel_left q hkkPos]
          exact Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hn1; omega)
        exact Finset.mem_Icc.mpr ⟨hpos, Nat.div_le_div_right hnU⟩
      have hInjOn : Set.InjOn (fun n => n / (k * k)) (((Finset.Icc 1 U).filter (fun n => k * k ∣ n)) : Set ℕ) := by
        intro n₁ h1 n₂ h2 heq
        dsimp only at heq
        have d1 := (Finset.mem_filter.mp h1).2
        have d2 := (Finset.mem_filter.mp h2).2
        rw [← Nat.mul_div_cancel' d1, ← Nat.mul_div_cancel' d2, heq]
      calc _ = (((Finset.Icc 1 U).filter (fun n => k * k ∣ n)).image (fun n => n / (k * k))).card :=
            (Finset.card_image_of_injOn hInjOn).symm
        _ ≤ (Finset.Icc 1 (U / (k * k))).card := Finset.card_le_card hMap
        _ = U / (k * k) := by simp [Nat.card_Icc]
    have hDivLe : ((U / (k * k) : ℕ) : ℝ) ≤ (U : ℝ) / ((k : ℝ) * (k : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : U / (k * k) * (k * k) ≤ U := Nat.div_mul_le_self U (k * k)
      exact_mod_cast h1
    have hStep : (1 : ℝ) / ((k : ℝ) * (k : ℝ)) ≤ (1 : ℝ) / ((k : ℝ) - 1) - (1 : ℝ) / (k : ℝ) := by
      have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hk1Pos : (0 : ℝ) < (k : ℝ) - 1 := by
        have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        linarith
      have hEq : (1 : ℝ) / ((k : ℝ) - 1) - (1 : ℝ) / (k : ℝ) = (1 : ℝ) / (((k : ℝ) - 1) * (k : ℝ)) := by
        field_simp [hkPos.ne', hk1Pos.ne']; ring
      rw [hEq]
      exact one_div_le_one_div_of_le (mul_pos hk1Pos hkPos) (by nlinarith only [hkPos])
    calc
      (((Finset.Icc 1 U).filter (fun n => k * k ∣ n)).card : ℝ)
          ≤ ((U / (k * k) : ℕ) : ℝ) := Nat.cast_le.mpr hInj
      _ ≤ (U : ℝ) / ((k : ℝ) * (k : ℝ)) := hDivLe
      _ = (U : ℝ) * ((1 : ℝ) / ((k : ℝ) * (k : ℝ))) := by rw [mul_one_div]
      _ ≤ (U : ℝ) * ((1 : ℝ) / ((k : ℝ) - 1) - (1 : ℝ) / (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hStep (Nat.cast_nonneg U)
  have hTel : (∑ k ∈ Finset.Icc (K₀ + 1) U, ((1 : ℝ) / ((k : ℝ) - 1) - (1 : ℝ) / (k : ℝ))) ≤ 1 / (K₀ : ℝ) := by
    by_cases hKU : K₀ + 1 ≤ U
    · have hRec : ∀ m : ℕ, K₀ ≤ m →
          (∑ k ∈ Finset.Icc (K₀ + 1) m, ((1 : ℝ) / ((k : ℝ) - 1) - (1 : ℝ) / (k : ℝ))) =
          1 / (K₀ : ℝ) - 1 / (m : ℝ) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          have hIns : Finset.Icc (K₀ + 1) (m + 1) = insert (m + 1) (Finset.Icc (K₀ + 1) m) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIns, Finset.sum_insert (by simp), ih]
          push_cast; ring
      rw [hRec U (by omega)]
      have : (0 : ℝ) ≤ 1 / (U : ℝ) := by positivity
      linarith
    · have hEmpty : Finset.Icc (K₀ + 1) U = ∅ := Finset.Icc_eq_empty hKU
      rw [hEmpty, Finset.sum_empty]; positivity
  have hInvK0 : (1 : ℝ) / (K₀ : ℝ) ≤ 2 / z := by
    have hK0Pos : (0 : ℝ) < (K₀ : ℝ) := by exact_mod_cast (show 0 < K₀ by omega)
    have hlt : z < (K₀ : ℝ) + 1 := Nat.lt_floor_add_one z
    have h2 : (2 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK0ge2
    rw [div_le_div_iff₀ hK0Pos (by linarith), one_mul]
    linarith
  calc
    (((Finset.Icc 1 U).filter (fun n => IsRoughGt z n ∧ ¬ Squarefree n)).card : ℝ)
        ≤ (((Finset.Icc (K₀ + 1) U).biUnion (fun k => (Finset.Icc 1 U).filter (fun n => k * k ∣ n))).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hSub)
    _ ≤ ∑ k ∈ Finset.Icc (K₀ + 1) U, (((Finset.Icc 1 U).filter (fun n => k * k ∣ n)).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ k ∈ Finset.Icc (K₀ + 1) U, (U : ℝ) * ((1 : ℝ) / ((k : ℝ) - 1) - (1 : ℝ) / (k : ℝ)) :=
      Finset.sum_le_sum hCardEach
    _ = (U : ℝ) * ∑ k ∈ Finset.Icc (K₀ + 1) U, ((1 : ℝ) / ((k : ℝ) - 1) - (1 : ℝ) / (k : ℝ)) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (U : ℝ) * (1 / (K₀ : ℝ)) := mul_le_mul_of_nonneg_left hTel (Nat.cast_nonneg U)
    _ ≤ (U : ℝ) * (2 / z) := mul_le_mul_of_nonneg_left hInvK0 (Nat.cast_nonneg U)
    _ = 2 * (U : ℝ) / z := by ring


def maxPrimeOrZero (n : ℕ) : ℕ :=
  if h : n.primeFactors.Nonempty then n.primeFactors.max' h else 0

lemma maxPrimeOrZero_pos_props {n : ℕ} (hn2 : 2 ≤ n) :
    (maxPrimeOrZero n).Prime ∧
    maxPrimeOrZero n ∣ n ∧
    ∀ q ∈ n.primeFactors, q ≤ maxPrimeOrZero n := by
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hEq : maxPrimeOrZero n = n.primeFactors.max' hne := by simp only [maxPrimeOrZero, hne, ↓reduceDIte]
  rw [hEq]
  have hmem := Finset.max'_mem n.primeFactors hne
  exact ⟨(Nat.mem_primeFactors.mp hmem).1, (Nat.mem_primeFactors.mp hmem).2.1,
    fun q hq => Finset.le_max' n.primeFactors q hq⟩

lemma maxPrimeOrZero_lt_of_squarefree {n : ℕ} (hn2 : 2 ≤ n) (hsq : Squarefree n) :
    maxPrimeOrZero (n / maxPrimeOrZero n) < maxPrimeOrZero n := by
  obtain ⟨hpPr, hpDvd, hmax⟩ := maxPrimeOrZero_pos_props hn2
  let p := maxPrimeOrZero n
  let m := n / p
  have hnotDvd : ¬ (p ∣ m) := by
    intro hdvd
    have hpp : p * p ∣ n := by
      have : p * p ∣ p * m := mul_dvd_mul_left p hdvd
      rwa [Nat.mul_div_cancel' hpDvd] at this
    exact hpPr.not_isUnit (hsq p hpp)
  by_cases hne : m.primeFactors.Nonempty
  · have hEq : maxPrimeOrZero m = m.primeFactors.max' hne := by simp only [maxPrimeOrZero, hne, ↓reduceDIte]
    rw [hEq]
    have hmem := Finset.max'_mem m.primeFactors hne
    have hqPr := (Nat.mem_primeFactors.mp hmem).1
    have hqDvdM := (Nat.mem_primeFactors.mp hmem).2.1
    have hqDvdN : m.primeFactors.max' hne ∣ n := hqDvdM.trans (Nat.div_dvd_of_dvd hpDvd)
    have hle : m.primeFactors.max' hne ≤ p :=
      hmax _ (Nat.mem_primeFactors.mpr ⟨hqPr, hqDvdN, by omega⟩)
    have hneP : m.primeFactors.max' hne ≠ p := fun heq => hnotDvd (heq ▸ hqDvdM)
    omega
  · have hEq : maxPrimeOrZero m = 0 := by simp only [maxPrimeOrZero, hne, ↓reduceDIte]
    rw [hEq]; exact hpPr.pos

lemma maxPrimeOrZero_mul_prime {m p : ℕ} (hm1 : 1 ≤ m) (hpPr : p.Prime)
    (hgt : maxPrimeOrZero m < p) :
    maxPrimeOrZero (p * m) = p := by
  have hpm2 : 2 ≤ p * m := by nlinarith [hpPr.two_le, hm1]
  have hne : (p * m).primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  simp only [maxPrimeOrZero, hne, ↓reduceDIte]
  refine le_antisymm ?_ (Finset.le_max' _ p (Nat.mem_primeFactors.mpr ⟨hpPr, dvd_mul_right p m, by omega⟩))
  refine Finset.max'_le _ _ _ fun q hq => ?_
  obtain ⟨hqPr, hqDvd, _⟩ := Nat.mem_primeFactors.mp hq
  rcases hqPr.dvd_mul.mp hqDvd with hqp | hqm
  · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hqPr hpPr).mp hqp)
  · have hneM : m.primeFactors.Nonempty := ⟨q, Nat.mem_primeFactors.mpr ⟨hqPr, hqm, by omega⟩⟩
    have hqLe : q ≤ maxPrimeOrZero m := by
      simp only [maxPrimeOrZero, hneM, ↓reduceDIte]
      exact Finset.le_max' _ q (Nat.mem_primeFactors.mpr ⟨hqPr, hqm, by omega⟩)
    omega


lemma apWeightC_mul_coprime (b : ℤ) {q m : ℕ} (_hq1 : 1 ≤ q)
    (hcopQ : Nat.Coprime q b.natAbs) (hcopM : Nat.Coprime m q) :
    ∃ b' : ℤ, Nat.Coprime q b'.natAbs ∧ ∀ p : ℕ, apWeightC b q (p * m) = apWeightC b' q p := by
  let invM : ℤ := Nat.gcdA m q
  have hBez : (m : ℤ) * invM + (q : ℤ) * Nat.gcdB m q = 1 := by
    have h := Nat.gcd_eq_gcd_ab m q
    rw [hcopM.gcd_eq_one] at h
    simpa [invM] using h.symm
  have hcopInv : Nat.Coprime q invM.natAbs := by
    refine Nat.coprime_iff_gcd_eq_one.mpr ?_
    let g := Nat.gcd q invM.natAbs
    have hgq : (g : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
    have hgi : (g : ℤ) ∣ invM := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
    have hg1 : (g : ℤ) ∣ 1 := by
      rw [← hBez]
      exact dvd_add (dvd_mul_of_dvd_right hgi _) (dvd_mul_of_dvd_left hgq _)
    exact Int.natCast_dvd_natCast.mp hg1 |> Nat.eq_one_of_dvd_one
  refine ⟨b * invM, ?_, ?_⟩
  · rw [Int.natAbs_mul]; exact hcopQ.mul_right hcopInv
  · intro p
    dsimp [apWeightC, apWeightR]
    have hDvdIff : ((q : ℤ) ∣ (((p * m : ℕ) : ℤ) - b)) ↔ ((q : ℤ) ∣ ((p : ℤ) - b * invM)) := by
      constructor
      · intro h
        have h1 : (q : ℤ) ∣ (((p * m : ℕ) : ℤ) - b) * invM := dvd_mul_of_dvd_left h invM
        have hEq : (p : ℤ) - b * invM =
            (((p * m : ℕ) : ℤ) - b) * invM + (q : ℤ) * ((p : ℤ) * Nat.gcdB m q) := by
          push_cast
          linear_combination -(p : ℤ) * hBez
        rw [hEq]; exact dvd_add h1 (dvd_mul_right _ _)
      · intro h
        have h1 : (q : ℤ) ∣ ((p : ℤ) - b * invM) * (m : ℤ) := dvd_mul_of_dvd_left h (m : ℤ)
        have hEq : (((p * m : ℕ) : ℤ) - b) =
            ((p : ℤ) - b * invM) * (m : ℤ) - (q : ℤ) * (b * Nat.gcdB m q) := by
          push_cast
          linear_combination b * hBez
        rw [hEq]; exact dvd_sub h1 (dvd_mul_right _ _)
    have hCopIff : Nat.Coprime (p * m) q ↔ Nat.Coprime p q := by
      rw [Nat.coprime_mul_iff_left]; exact and_iff_left hcopM
    push_cast at hDvdIff
    simp only [hDvdIff, hCopIff]


lemma sum_squarefree_rough_maxPrime_split
    {L' U' d q : ℕ} {z U_p : ℝ} {b : ℤ} {c_sgn : ℂ} {g α : ℕ → ℂ}
    (hL2 : 2 ≤ L') (hz2 : 2 ≤ z)
    (hAlpha : ∀ n ∈ Finset.Icc L' U', IsRoughGt z n → Squarefree n →
      α n = if (maxPrimeOrZero n : ℝ) ≤ U_p then c_sgn * g (n / maxPrimeOrZero n) else 0) :
    (∑ n ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d ∧ IsRoughGt z n ∧ Squarefree n),
        α n * apWeightC b q n) =
      ∑ m ∈ (Finset.Icc 1 ⌊(U' : ℝ) / z⌋₊).filter (fun m => Nat.Coprime m d ∧ IsRoughGt z m ∧ Squarefree m),
        c_sgn * g m *
          ∑ p ∈ (Finset.Icc (max 3 (max (⌊z⌋₊ + 1) (max (maxPrimeOrZero m + 1) ((L' - 1) / m + 1))))
                            (min ⌊U_p⌋₊ (U' / m))).filter (fun p => p.Prime ∧ ¬ (p ∣ d)),
            apWeightC b q (p * m) := by
  let S_n := ((Finset.Icc L' U').filter (fun n => Nat.Coprime n d ∧ IsRoughGt z n ∧ Squarefree n)).filter
    (fun n => (maxPrimeOrZero n : ℝ) ≤ U_p)
  let Mset := (Finset.Icc 1 ⌊(U' : ℝ) / z⌋₊).filter (fun m => Nat.Coprime m d ∧ IsRoughGt z m ∧ Squarefree m)
  let Pset : ℕ → Finset ℕ := fun m =>
    (Finset.Icc (max 3 (max (⌊z⌋₊ + 1) (max (maxPrimeOrZero m + 1) ((L' - 1) / m + 1))))
                (min ⌊U_p⌋₊ (U' / m))).filter (fun p => p.Prime ∧ ¬ (p ∣ d))
  have hLhsEq :
      (∑ n ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d ∧ IsRoughGt z n ∧ Squarefree n),
        α n * apWeightC b q n) =
      ∑ n ∈ S_n, c_sgn * g (n / maxPrimeOrZero n) * apWeightC b q n := by
    symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hnI, _, hrough, hsq⟩ := Finset.mem_filter.mp hn
    rw [hAlpha n hnI hrough hsq]
    split_ifs <;> ring
  have hRhsEq :
      (∑ m ∈ Mset, c_sgn * g m * ∑ p ∈ Pset m, apWeightC b q (p * m)) =
      ∑ mp ∈ Mset.sigma Pset, c_sgn * g mp.1 * apWeightC b q (mp.2 * mp.1) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma']
  rw [hLhsEq, hRhsEq]
  refine Finset.sum_bij (fun n _ => ⟨n / maxPrimeOrZero n, maxPrimeOrZero n⟩) ?_ ?_ ?_ ?_
  ·
    intro n hn
    obtain ⟨hn1, hpUp⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnI, hcop, hrough, hsq⟩ := Finset.mem_filter.mp hn1
    obtain ⟨hnLo, hnHi⟩ := Finset.mem_Icc.mp hnI
    have hn2 : 2 ≤ n := hL2.trans hnLo
    obtain ⟨hpPr, hpDvd, _⟩ := maxPrimeOrZero_pos_props hn2
    let p := maxPrimeOrZero n
    let m := n / p
    have hpm : p * m = n := Nat.mul_div_cancel' hpDvd
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hpm; omega)
    have hpGtZ : z < (p : ℝ) := hrough p hpPr hpDvd
    have hmHi : m ≤ ⌊(U' : ℝ) / z⌋₊ := by
      apply Nat.le_floor
      rw [le_div_iff₀ (by linarith)]
      have h1 : (m : ℝ) * z < (m : ℝ) * (p : ℝ) := mul_lt_mul_of_pos_left hpGtZ (by exact_mod_cast hm1)
      have h2 : (m : ℝ) * (p : ℝ) ≤ (U' : ℝ) := by
        have : m * p ≤ U' := by rw [mul_comm, hpm]; exact hnHi
        exact_mod_cast this
      linarith
    have hmCop : Nat.Coprime m d := by
      rw [← hpm] at hcop; exact (Nat.coprime_mul_iff_left.mp hcop).2
    have hmRough : IsRoughGt z m := fun r hr hrd => hrough r hr (hrd.trans (Nat.div_dvd_of_dvd hpDvd))
    have hmSq : Squarefree m := hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hpDvd)
    have hUp0 : 0 ≤ U_p := le_trans (Nat.cast_nonneg p) hpUp
    have hpLeUp : p ≤ ⌊U_p⌋₊ := Nat.le_floor hpUp
    have hpLeUm : p ≤ U' / m := by
      rw [Nat.le_div_iff_mul_le (by omega), hpm]; exact hnHi
    have hpGe3 : 3 ≤ p := by
      have : (2 : ℝ) < (p : ℝ) := lt_of_le_of_lt hz2 hpGtZ
      have : 2 < p := by exact_mod_cast this
      omega
    have hpGeZ : ⌊z⌋₊ + 1 ≤ p := by
      have : (⌊z⌋₊ : ℝ) < (p : ℝ) := (Nat.floor_le (by linarith)).trans_lt hpGtZ
      have : ⌊z⌋₊ < p := by exact_mod_cast this
      omega
    have hpGeM : maxPrimeOrZero m + 1 ≤ p := maxPrimeOrZero_lt_of_squarefree hn2 hsq
    have hpGeL : (L' - 1) / m + 1 ≤ p := by
      have hlt : (L' - 1) / m < p := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [hpm]; omega)
      omega
    have hpNotDvd : ¬ (p ∣ d) := by
      rw [← hpm] at hcop
      exact (Nat.Prime.coprime_iff_not_dvd hpPr).mp (Nat.coprime_mul_iff_left.mp hcop).1
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmHi⟩, hmCop, hmRough, hmSq⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨max_le hpGe3 (max_le hpGeZ (max_le hpGeM hpGeL)),
        le_min hpLeUp hpLeUm⟩, hpPr, hpNotDvd⟩⟩
  ·
    intro n₁ h1 n₂ h2 heq
    have h1n : 2 ≤ n₁ := hL2.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).1
    have h2n : 2 ≤ n₂ := hL2.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).1
    have hp1 := (maxPrimeOrZero_pos_props h1n).2.1
    have hp2 := (maxPrimeOrZero_pos_props h2n).2.1
    have hfst : n₁ / maxPrimeOrZero n₁ = n₂ / maxPrimeOrZero n₂ := congrArg Sigma.fst heq
    have hsnd : maxPrimeOrZero n₁ = maxPrimeOrZero n₂ := congrArg Sigma.snd heq
    rw [← Nat.mul_div_cancel' hp1, ← Nat.mul_div_cancel' hp2, hfst, hsnd]
  ·
    intro mp hmp
    obtain ⟨hmMem, hpMem⟩ := Finset.mem_sigma.mp hmp
    obtain ⟨hmI, hmCop, hmRough, hmSq⟩ := Finset.mem_filter.mp hmMem
    obtain ⟨hpI, hpPr, hpNotDvd⟩ := Finset.mem_filter.mp hpMem
    obtain ⟨hm1, _⟩ := Finset.mem_Icc.mp hmI
    obtain ⟨hpLo, hpHi⟩ := Finset.mem_Icc.mp hpI
    have hpGeZ : ⌊z⌋₊ + 1 ≤ mp.2 := (le_max_left _ _).trans ((le_max_right _ _).trans hpLo)
    have hpGeM : maxPrimeOrZero mp.1 + 1 ≤ mp.2 :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpLo))
    have hpGeL : (L' - 1) / mp.1 + 1 ≤ mp.2 :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpLo))
    have hpLeUp : mp.2 ≤ ⌊U_p⌋₊ := hpHi.trans (min_le_left _ _)
    have hpLeUm : mp.2 ≤ U' / mp.1 := hpHi.trans (min_le_right _ _)
    have hMaxEq : maxPrimeOrZero (mp.2 * mp.1) = mp.2 :=
      maxPrimeOrZero_mul_prime hm1 hpPr (by omega)
    have hDivEq : (mp.2 * mp.1) / maxPrimeOrZero (mp.2 * mp.1) = mp.1 := by
      rw [hMaxEq, Nat.mul_div_cancel_left _ hpPr.pos]
    have hLo : L' ≤ mp.2 * mp.1 := by
      have hlt : (L' - 1) / mp.1 < mp.2 := by omega
      have hmul := (Nat.div_lt_iff_lt_mul (by omega : 0 < mp.1)).mp hlt
      omega
    have hHi : mp.2 * mp.1 ≤ U' := (Nat.le_div_iff_mul_le (by omega)).mp hpLeUm
    have hCopPM : Nat.Coprime (mp.2 * mp.1) d :=
      Nat.coprime_mul_iff_left.mpr ⟨(Nat.Prime.coprime_iff_not_dvd hpPr).mpr hpNotDvd, hmCop⟩
    have hGtZ : z < (mp.2 : ℝ) := by
      have h1 : (⌊z⌋₊ : ℝ) + 1 ≤ (mp.2 : ℝ) := by exact_mod_cast hpGeZ
      linarith [Nat.lt_floor_add_one z]
    have hRoughPM : IsRoughGt z (mp.2 * mp.1) := fun r hr hrd => by
      rcases hr.dvd_mul.mp hrd with hrp | hrm
      · rwa [(Nat.prime_dvd_prime_iff_eq hr hpPr).mp hrp]
      · exact hmRough r hr hrm
    have hNotDvdM : ¬ (mp.2 ∣ mp.1) := by
      intro hdvd
      have hneM : mp.1.primeFactors.Nonempty := ⟨mp.2, Nat.mem_primeFactors.mpr ⟨hpPr, hdvd, by omega⟩⟩
      have hle : mp.2 ≤ maxPrimeOrZero mp.1 := by
        simp only [maxPrimeOrZero, hneM, ↓reduceDIte]
        exact Finset.le_max' _ mp.2 (Nat.mem_primeFactors.mpr ⟨hpPr, hdvd, by omega⟩)
      omega
    have hSqPM : Squarefree (mp.2 * mp.1) :=
      (Nat.squarefree_mul ((Nat.Prime.coprime_iff_not_dvd hpPr).mpr hNotDvdM)).mpr ⟨hpPr.squarefree, hmSq⟩
    have hUpLe : (maxPrimeOrZero (mp.2 * mp.1) : ℝ) ≤ U_p := by
      rw [hMaxEq]
      have hUpNn : 0 ≤ U_p := by
        by_contra hlt; push Not at hlt
        have h0 : ⌊U_p⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
        have : 3 ≤ mp.2 := (le_max_left _ _).trans hpLo
        omega
      exact (Nat.cast_le.mpr hpLeUp).trans (Nat.floor_le hUpNn)
    refine ⟨mp.2 * mp.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hLo, hHi⟩, hCopPM, hRoughPM, hSqPM⟩, hUpLe⟩, ?_⟩
    exact Sigma.ext hDivEq (by simpa [hDivEq] using hMaxEq)
  ·
    intro n hn
    have hn2 : 2 ≤ n := hL2.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).1
    have hpDvd := (maxPrimeOrZero_pos_props hn2).2.1
    rw [Nat.mul_div_cancel' hpDvd]


lemma sum_inv_sqrt_Icc_le (M : ℕ) :
    (∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / Real.sqrt (m : ℝ)) ≤ 2 * Real.sqrt (M : ℝ) := by
  induction M with
  | zero => simp
  | succ k ih =>
    have hIns : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIns, Finset.sum_insert (by simp)]
    have hStep : (1 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt (k : ℝ) := by
      have hk1Pos : (0 : ℝ) < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      rw [div_le_iff₀ hk1Pos]
      have hMul : (2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt (k : ℝ)) * Real.sqrt ((k + 1 : ℕ) : ℝ) =
          2 * ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
        rw [sub_mul, mul_assoc, Real.mul_self_sqrt (by positivity), mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg k)]
      rw [hMul]
      have hRt : 2 * Real.sqrt ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) ≤ 2 * (k : ℝ) + 1 := by
        have hSq : (2 * Real.sqrt ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) ^ 2 ≤ (2 * (k : ℝ) + 1) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; push_cast; ring_nf; linarith
        have h1 := Real.sqrt_le_sqrt hSq
        rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h1
      push_cast at hRt ⊢; linarith
    linarith





private lemma norm_apWeightC_sum_small_q_maxPrime_le
    {C_grh x N U_p : ℝ} {L' U' d q : ℕ} {b : ℤ} {c_sgn : ℂ} {g α : ℕ → ℂ}
    (hCgrhPos : 0 < C_grh)
    (hGrh : ∀ (a : ℤ) (q L U : ℕ), 1 ≤ q → Nat.Coprime q a.natAbs → 3 ≤ L → L ≤ U →
      |∑ p ∈ (Finset.Icc L U).filter Nat.Prime, apWeightR a q p| ≤
        C_grh * Real.sqrt (U : ℝ) * (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2 + 16 * (q : ℝ) ^ ((1 : ℝ) / 3))
    (hx16 : 16 ≤ x) (hN3 : 3 ≤ N) (hN2x : N ≤ 2 * x)
    (hz2 : 2 ≤ z0Param x) (hzLeX : z0Param x ≤ x)
    (hL' : ⌊N⌋₊ < L') (hU' : U' ≤ ⌊2 * N⌋₊)
    (hd1 : 1 ≤ d) (hq1 : 1 ≤ q) (hqLeZ : (q : ℝ) ≤ z0Param x) (hcopQ : Nat.Coprime q b.natAbs)
    (hAlpha1 : ∀ n, ‖α n‖ ≤ 1) (hG1 : ∀ m, ‖g m‖ ≤ 1) (hCsgn : ‖c_sgn‖ ≤ 1)
    (hRough : RoughSupported (z0Param x) α)
    (hAlphaSplit : ∀ n ∈ Finset.Icc L' U', IsRoughGt (z0Param x) n → Squarefree n →
      α n = if (maxPrimeOrZero n : ℝ) ≤ U_p then c_sgn * g (n / maxPrimeOrZero n) else 0) :
    ‖∑ n ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d), α n * apWeightC b q n‖ ≤
      (400 * C_grh + 80) * N * (d.divisors.card : ℝ) * (Real.log (2 * x)) ^ 2 / Real.sqrt (z0Param x) := by
  let z := z0Param x
  have hzPos : 0 < z := by linarith
  have hlog2xGe1 : 1 ≤ Real.log (2 * x) := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 16) (show (16 : ℝ) ≤ 2 * x by linarith)
    have h2 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hdiv1 : (1 : ℝ) ≤ (d.divisors.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd d, by omega⟩⟩)
  have hL2 : 2 ≤ L' := by have : 3 ≤ ⌊N⌋₊ := Nat.le_floor (by norm_num; linarith); omega
  have hUle2N : (U' : ℝ) ≤ 2 * N := (Nat.cast_le.mpr hU').trans (Nat.floor_le (by linarith))

  let S_all := (Finset.Icc L' U').filter (fun n => Nat.Coprime n d ∧ IsRoughGt z n)
  let S_sq := (Finset.Icc L' U').filter (fun n => Nat.Coprime n d ∧ IsRoughGt z n ∧ Squarefree n)
  let S_nsq := S_all.filter (fun n => ¬ Squarefree n)
  have hDropRough :
      (∑ n ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d), α n * apWeightC b q n) =
      ∑ n ∈ S_all, α n * apWeightC b q n := by
    symm
    refine Finset.sum_subset (fun n hn => ?_) (fun n hn hnot => ?_)
    · obtain ⟨h1, h2, _⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨h1, h2⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hn
      have h0 : α n = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨h1, h2, hRough n hne⟩)
      rw [h0, zero_mul]
  have hSplitSq :
      (∑ n ∈ S_all, α n * apWeightC b q n) =
      (∑ n ∈ S_sq, α n * apWeightC b q n) + ∑ n ∈ S_nsq, α n * apWeightC b q n := by
    have h1 := (Finset.sum_filter_add_sum_filter_not S_all Squarefree (fun n => α n * apWeightC b q n)).symm
    rw [h1]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext n; simp only [S_all, S_sq, Finset.mem_filter]; tauto

  have hNonSq : ‖∑ n ∈ S_nsq, α n * apWeightC b q n‖ ≤ 8 * N / Real.sqrt z := by
    have hSub : S_nsq ⊆ (Finset.Icc 1 U').filter (fun n => IsRoughGt z n ∧ ¬ Squarefree n) := by
      intro n hn
      obtain ⟨hA, hnsq⟩ := Finset.mem_filter.mp hn
      obtain ⟨hI, _, hrg⟩ := Finset.mem_filter.mp hA
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hI
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hhi⟩, hrg, hnsq⟩
    have hAp2 : ∀ n, ‖α n * apWeightC b q n‖ ≤ 2 := fun n => by
      rw [norm_mul]
      have hphi1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
      have h1 : ‖apWeightC b q n‖ ≤ 2 := by
        have hle := norm_apWeightC_le b q n
        have h2 : (1 : ℝ) / (q.totient : ℝ) ≤ 1 := div_le_one_of_le₀ hphi1 (by positivity)
        have h3 : (if (q : ℤ) ∣ ((n : ℤ) - b) then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
        linarith
      calc ‖α n‖ * ‖apWeightC b q n‖ ≤ 1 * 2 := mul_le_mul (hAlpha1 n) h1 (norm_nonneg _) (by norm_num)
        _ = 2 := one_mul 2
    have hRtLe : Real.sqrt z ≤ z := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith only [hz2]⟩
    calc
      ‖∑ n ∈ S_nsq, α n * apWeightC b q n‖
          ≤ ∑ n ∈ S_nsq, ‖α n * apWeightC b q n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ S_nsq, (2 : ℝ) := Finset.sum_le_sum fun n _ => hAp2 n
      _ = (S_nsq.card : ℝ) * 2 := by simp
      _ ≤ (2 * (U' : ℝ) / z) * 2 :=
        mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_le_card hSub)).trans (card_not_squarefree_rough_le hz2))
          (by norm_num)
      _ ≤ (2 * (2 * N) / z) * 2 := by
        have h1 : 2 * (U' : ℝ) / z ≤ 2 * (2 * N) / z :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hUle2N (by norm_num : (0 : ℝ) ≤ 2)) hzPos.le
        linarith only [h1]
      _ = 8 * N / z := by ring
      _ ≤ 8 * N / Real.sqrt z := div_le_div_of_nonneg_left (by linarith) (Real.sqrt_pos.mpr hzPos) hRtLe

  have hSqBound : ‖∑ n ∈ S_sq, α n * apWeightC b q n‖ ≤
      (400 * C_grh + 72) * N * (d.divisors.card : ℝ) * (Real.log (2 * x)) ^ 2 / Real.sqrt z := by
    rw [sum_squarefree_rough_maxPrime_split hL2 hz2 hAlphaSplit]
    let Mset := (Finset.Icc 1 ⌊(U' : ℝ) / z⌋₊).filter (fun m => Nat.Coprime m d ∧ IsRoughGt z m ∧ Squarefree m)
    have hEachM : ∀ m ∈ Mset,
        ‖c_sgn * g m *
          ∑ p ∈ (Finset.Icc (max 3 (max (⌊z⌋₊ + 1) (max (maxPrimeOrZero m + 1) ((L' - 1) / m + 1))))
                            (min ⌊U_p⌋₊ (U' / m))).filter (fun p => p.Prime ∧ ¬ (p ∣ d)),
            apWeightC b q (p * m)‖ ≤
        (100 * C_grh * Real.sqrt (2 * N) / Real.sqrt (m : ℝ)) * (Real.log (2 * x)) ^ 2 +
        16 * z ^ ((1 : ℝ) / 3) + 2 * (d.divisors.card : ℝ) := by
      intro m hm
      obtain ⟨hmI, _, hmRough, _⟩ := Finset.mem_filter.mp hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmI).1

      have hcopMQ : Nat.Coprime m q := by
        refine Nat.coprime_iff_gcd_eq_one.mpr ?_
        by_contra hne1
        let r := (Nat.gcd m q).minFac
        have hrPr : r.Prime := Nat.minFac_prime hne1
        have hrDvdM : r ∣ m := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left m q)
        have hrDvdQ : r ∣ q := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right m q)
        have hrGtZ : z < (r : ℝ) := hmRough r hrPr hrDvdM
        have hrLeQ : (r : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (Nat.le_of_dvd (by omega) hrDvdQ)
        linarith
      obtain ⟨b', hcopB', hApEq⟩ := apWeightC_mul_coprime b hq1 hcopQ hcopMQ
      let Lm := max 3 (max (⌊z⌋₊ + 1) (max (maxPrimeOrZero m + 1) ((L' - 1) / m + 1)))
      let Um := min ⌊U_p⌋₊ (U' / m)
      have hCoeff1 : ‖c_sgn * g m‖ ≤ 1 := by
        rw [norm_mul]
        calc ‖c_sgn‖ * ‖g m‖ ≤ 1 * 1 := mul_le_mul hCsgn (hG1 m) (norm_nonneg _) (by norm_num)
          _ = 1 := one_mul 1
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_right hCoeff1 (norm_nonneg _)).trans ?_
      rw [one_mul]
      have hSumEq :
          (∑ p ∈ (Finset.Icc Lm Um).filter (fun p => p.Prime ∧ ¬ (p ∣ d)), apWeightC b q (p * m)) =
          (∑ p ∈ (Finset.Icc Lm Um).filter Nat.Prime, apWeightC b' q p) -
          (∑ p ∈ ((Finset.Icc Lm Um).filter Nat.Prime).filter (fun p => p ∣ d), apWeightC b' q p) := by
        have h1 : (∑ p ∈ (Finset.Icc Lm Um).filter (fun p => p.Prime ∧ ¬ (p ∣ d)), apWeightC b q (p * m)) =
            ∑ p ∈ ((Finset.Icc Lm Um).filter Nat.Prime).filter (fun p => ¬ (p ∣ d)), apWeightC b' q p := by
          refine Finset.sum_congr ?_ fun p _ => hApEq p
          ext p; simp only [Finset.mem_filter]; tauto
        rw [h1]
        have hSp := Finset.sum_filter_add_sum_filter_not ((Finset.Icc Lm Um).filter Nat.Prime)
          (fun p => p ∣ d) (fun p => apWeightC b' q p)
        exact eq_sub_of_add_eq' hSp
      rw [hSumEq]

      have hDivSub : ‖∑ p ∈ ((Finset.Icc Lm Um).filter Nat.Prime).filter (fun p => p ∣ d), apWeightC b' q p‖ ≤
          2 * (d.divisors.card : ℝ) := by
        have hSubD : ((Finset.Icc Lm Um).filter Nat.Prime).filter (fun p => p ∣ d) ⊆ d.divisors := fun p hp =>
          Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hp).2, by omega⟩
        have hAp2 : ∀ p, ‖apWeightC b' q p‖ ≤ 2 := fun p => by
          have hphi1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
          have h1 := norm_apWeightC_le b' q p
          have h2 : (1 : ℝ) / (q.totient : ℝ) ≤ 1 := div_le_one_of_le₀ hphi1 (by positivity)
          have h3 : (if (q : ℤ) ∣ ((p : ℤ) - b') then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
          linarith
        calc
          _ ≤ ∑ p ∈ ((Finset.Icc Lm Um).filter Nat.Prime).filter (fun p => p ∣ d), ‖apWeightC b' q p‖ := norm_sum_le _ _
          _ ≤ ∑ _p ∈ ((Finset.Icc Lm Um).filter Nat.Prime).filter (fun p => p ∣ d), (2 : ℝ) :=
            Finset.sum_le_sum fun p _ => hAp2 p
          _ = ((((Finset.Icc Lm Um).filter Nat.Prime).filter (fun p => p ∣ d)).card : ℝ) * 2 := by simp
          _ ≤ (d.divisors.card : ℝ) * 2 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hSubD)) (by norm_num)
          _ = 2 * (d.divisors.card : ℝ) := mul_comm _ _

      have hPrSum : ‖∑ p ∈ (Finset.Icc Lm Um).filter Nat.Prime, apWeightC b' q p‖ ≤
          (100 * C_grh * Real.sqrt (2 * N) / Real.sqrt (m : ℝ)) * (Real.log (2 * x)) ^ 2 +
          16 * z ^ ((1 : ℝ) / 3) := by
        have hCast : ‖∑ p ∈ (Finset.Icc Lm Um).filter Nat.Prime, apWeightC b' q p‖ =
            |∑ p ∈ (Finset.Icc Lm Um).filter Nat.Prime, apWeightR b' q p| := by
          dsimp [apWeightC]; rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
        rw [hCast]
        by_cases hLU : Lm ≤ Um
        · have hLm3 : 3 ≤ Lm := le_max_left _ _
          have h1 := hGrh b' q Lm Um hq1 hcopB' hLm3 hLU
          have hUmLe : (Um : ℝ) ≤ 2 * N / (m : ℝ) := by
            have hUmDiv : Um ≤ U' / m := min_le_right _ _
            have h1' : ((U' / m : ℕ) : ℝ) ≤ (U' : ℝ) / (m : ℝ) := by
              rw [le_div_iff₀ (by exact_mod_cast hm1)]
              exact_mod_cast Nat.div_mul_le_self U' m
            exact ((Nat.cast_le.mpr hUmDiv).trans h1').trans (div_le_div_of_nonneg_right hUle2N (Nat.cast_nonneg m))
          have hSqrtUm : Real.sqrt (Um : ℝ) ≤ Real.sqrt (2 * N) / Real.sqrt (m : ℝ) := by
            have := Real.sqrt_le_sqrt hUmLe
            rwa [Real.sqrt_div (by linarith)] at this
          have hLogBd : Real.log (2 * (q : ℝ) * (Um : ℝ)) ≤ 10 * Real.log (2 * x) := by
            have hUmLe2x : (Um : ℝ) ≤ 4 * x := by
              have hmGe1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
              calc (Um : ℝ) ≤ 2 * N / (m : ℝ) := hUmLe
                _ ≤ 2 * N / 1 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hmGe1
                _ ≤ 4 * x := by linarith
            have hProd : 2 * (q : ℝ) * (Um : ℝ) ≤ (2 * x) ^ 10 := by
              have hqLeX : (q : ℝ) ≤ x := hqLeZ.trans hzLeX
              have h2 : 2 * (q : ℝ) * (Um : ℝ) ≤ 2 * x * (4 * x) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hqLeX (by norm_num)) hUmLe2x (Nat.cast_nonneg Um) (by linarith)
              have h2xGe2 : (2 : ℝ) ≤ 2 * x := by linarith
              have h8 : 2 * x * (4 * x) = 2 * (2 * x) ^ 2 := by ring
              have hPow : (2 : ℝ) * (2 * x) ^ 2 ≤ (2 * x) ^ 10 := by
                have h3 : (2 : ℝ) ≤ (2 * x) ^ 8 := by
                  calc (2 : ℝ) ≤ 2 * x := h2xGe2
                    _ = (2 * x) ^ 1 := (pow_one _).symm
                    _ ≤ (2 * x) ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
                calc 2 * (2 * x) ^ 2 ≤ (2 * x) ^ 8 * (2 * x) ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
                  _ = (2 * x) ^ 10 := by ring
              linarith
            have hpos : (0 : ℝ) < 2 * (q : ℝ) * (Um : ℝ) := by
              have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
              have : (3 : ℝ) ≤ (Um : ℝ) := by exact_mod_cast (hLm3.trans hLU)
              positivity
            calc Real.log (2 * (q : ℝ) * (Um : ℝ)) ≤ Real.log ((2 * x) ^ 10) := Real.log_le_log hpos hProd
              _ = 10 * Real.log (2 * x) := by rw [Real.log_pow]; ring
          have hLogSq : (Real.log (2 * (q : ℝ) * (Um : ℝ))) ^ 2 ≤ 100 * (Real.log (2 * x)) ^ 2 := by
            have hnn : 0 ≤ Real.log (2 * (q : ℝ) * (Um : ℝ)) := by
              have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
              have : (3 : ℝ) ≤ (Um : ℝ) := by exact_mod_cast (hLm3.trans hLU)
              exact Real.log_nonneg (by nlinarith only [‹(1 : ℝ) ≤ (q : ℝ)›, ‹(3 : ℝ) ≤ (Um : ℝ)›])
            have := pow_le_pow_left₀ hnn hLogBd 2
            nlinarith only [this]
          have hq13 : (q : ℝ) ^ ((1 : ℝ) / 3) ≤ z ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow (Nat.cast_nonneg q) hqLeZ (by norm_num)
          have hT1 : C_grh * Real.sqrt (Um : ℝ) * (Real.log (2 * (q : ℝ) * (Um : ℝ))) ^ 2 ≤
              (100 * C_grh * Real.sqrt (2 * N) / Real.sqrt (m : ℝ)) * (Real.log (2 * x)) ^ 2 := by
            calc _ ≤ (C_grh * (Real.sqrt (2 * N) / Real.sqrt (m : ℝ))) * (100 * (Real.log (2 * x)) ^ 2) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hSqrtUm hCgrhPos.le) hLogSq (sq_nonneg _) (by positivity)
              _ = _ := by ring
          linarith [h1, hT1, hq13]
        · have hEmpty : Finset.Icc Lm Um = ∅ := Finset.Icc_eq_empty hLU
          rw [hEmpty]; simp; positivity
      exact (norm_sub_le _ _).trans (add_le_add hPrSum hDivSub)

    let Mmax : ℕ := ⌊(U' : ℝ) / z⌋₊
    have hMsub : Mset ⊆ Finset.Icc 1 Mmax := Finset.filter_subset _ _
    have hMmaxLe : (Mmax : ℝ) ≤ 2 * N / z :=
      (Nat.floor_le (by positivity)).trans (div_le_div_of_nonneg_right hUle2N hzPos.le)
    have hMcard : (Mset.card : ℝ) ≤ 2 * N / z :=
      (Nat.cast_le.mpr ((Finset.card_le_card hMsub).trans_eq (by simp [Nat.card_Icc]))).trans hMmaxLe
    have hSumRt : (∑ m ∈ Mset, (1 : ℝ) / Real.sqrt (m : ℝ)) ≤ 2 * Real.sqrt (2 * N) / Real.sqrt z := by
      calc
        (∑ m ∈ Mset, (1 : ℝ) / Real.sqrt (m : ℝ))
            ≤ ∑ m ∈ Finset.Icc 1 Mmax, (1 : ℝ) / Real.sqrt (m : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hMsub (fun _ _ _ => by positivity)
        _ ≤ 2 * Real.sqrt (Mmax : ℝ) := sum_inv_sqrt_Icc_le Mmax
        _ ≤ 2 * Real.sqrt (2 * N / z) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hMmaxLe) (by norm_num)
        _ = 2 * Real.sqrt (2 * N) / Real.sqrt z := by rw [Real.sqrt_div (by linarith)]; ring
    have hSumAll := (norm_sum_le _ _).trans (Finset.sum_le_sum hEachM)
    simp_rw [Finset.sum_add_distrib] at hSumAll

    have hA : (∑ m ∈ Mset, (100 * C_grh * Real.sqrt (2 * N) / Real.sqrt (m : ℝ)) * (Real.log (2 * x)) ^ 2) ≤
        400 * C_grh * N * (d.divisors.card : ℝ) * (Real.log (2 * x)) ^ 2 / Real.sqrt z := by
      have hEq : (∑ m ∈ Mset, (100 * C_grh * Real.sqrt (2 * N) / Real.sqrt (m : ℝ)) * (Real.log (2 * x)) ^ 2) =
          (100 * C_grh * Real.sqrt (2 * N) * (Real.log (2 * x)) ^ 2) *
            (∑ m ∈ Mset, (1 : ℝ) / Real.sqrt (m : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hEq]
      have hMul : (100 * C_grh * Real.sqrt (2 * N) * (Real.log (2 * x)) ^ 2) *
            (2 * Real.sqrt (2 * N) / Real.sqrt z) =
          400 * C_grh * N * (Real.log (2 * x)) ^ 2 / Real.sqrt z := by
        have hSq : Real.sqrt (2 * N) * Real.sqrt (2 * N) = 2 * N := Real.mul_self_sqrt (by linarith)
        calc _ = 200 * C_grh * (Real.sqrt (2 * N) * Real.sqrt (2 * N)) * (Real.log (2 * x)) ^ 2 / Real.sqrt z := by ring
          _ = 200 * C_grh * (2 * N) * (Real.log (2 * x)) ^ 2 / Real.sqrt z := by rw [hSq]
          _ = _ := by ring
      have h1 := (mul_le_mul_of_nonneg_left hSumRt (by positivity)).trans_eq hMul
      have h2 : 400 * C_grh * N * (Real.log (2 * x)) ^ 2 / Real.sqrt z ≤
          400 * C_grh * N * (d.divisors.card : ℝ) * (Real.log (2 * x)) ^ 2 / Real.sqrt z := by
        refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg z)
        have hCN : 0 ≤ 400 * C_grh * N := by positivity
        have : 400 * C_grh * N ≤ 400 * C_grh * N * (d.divisors.card : ℝ) := by
          nlinarith only [hdiv1, hCN]
        exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
      exact h1.trans h2

    have hB : (∑ _m ∈ Mset, 16 * z ^ ((1 : ℝ) / 3)) ≤
        32 * N * (d.divisors.card : ℝ) * (Real.log (2 * x)) ^ 2 / Real.sqrt z := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hzPow : z ^ ((1 : ℝ) / 3) / z ≤ 1 / Real.sqrt z := by
        rw [Real.sqrt_eq_rpow, div_le_div_iff₀ hzPos (Real.rpow_pos_of_pos hzPos _), one_mul,
          ← Real.rpow_add hzPos]
        simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) (show (1 : ℝ) / 3 + 1 / 2 ≤ 1 by norm_num)
      have h1 : (Mset.card : ℝ) * (16 * z ^ ((1 : ℝ) / 3)) ≤ 32 * N / Real.sqrt z := by
        calc _ ≤ (2 * N / z) * (16 * z ^ ((1 : ℝ) / 3)) := mul_le_mul_of_nonneg_right hMcard (by positivity)
          _ = 32 * N * (z ^ ((1 : ℝ) / 3) / z) := by ring
          _ ≤ 32 * N * (1 / Real.sqrt z) := mul_le_mul_of_nonneg_left hzPow (by linarith)
          _ = 32 * N / Real.sqrt z := by ring
      have h2 : 32 * N / Real.sqrt z ≤ 32 * N * (d.divisors.card : ℝ) * (Real.log (2 * x)) ^ 2 / Real.sqrt z := by
        refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg z)
        have hlog2 : (1 : ℝ) ≤ (Real.log (2 * x)) ^ 2 := one_le_pow₀ hlog2xGe1
        have hmul1 : (1 : ℝ) ≤ (d.divisors.card : ℝ) * (Real.log (2 * x)) ^ 2 := by nlinarith only [hdiv1, hlog2]
        nlinarith only [hmul1, hN3]
      exact h1.trans h2

    have hC : (∑ _m ∈ Mset, 2 * (d.divisors.card : ℝ)) ≤
        40 * N * (d.divisors.card : ℝ) * (Real.log (2 * x)) ^ 2 / Real.sqrt z := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hRtLe : Real.sqrt z ≤ z := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith only [hz2]⟩
      have hlog2 : (1 : ℝ) ≤ (Real.log (2 * x)) ^ 2 := one_le_pow₀ hlog2xGe1
      calc
        (Mset.card : ℝ) * (2 * (d.divisors.card : ℝ))
            ≤ (2 * N / z) * (2 * (d.divisors.card : ℝ)) := mul_le_mul_of_nonneg_right hMcard (by positivity)
        _ = 4 * N * (d.divisors.card : ℝ) / z := by ring
        _ ≤ 4 * N * (d.divisors.card : ℝ) / Real.sqrt z :=
          div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hzPos) hRtLe
        _ ≤ 40 * N * (d.divisors.card : ℝ) * (Real.log (2 * x)) ^ 2 / Real.sqrt z := by
          refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg z)
          have : 0 ≤ N * (d.divisors.card : ℝ) := by positivity
          nlinarith only [hlog2, this]
    have hComb :
        400 * C_grh * N * (d.divisors.card : ℝ) * (Real.log (2 * x)) ^ 2 / Real.sqrt z +
        32 * N * (d.divisors.card : ℝ) * (Real.log (2 * x)) ^ 2 / Real.sqrt z +
        40 * N * (d.divisors.card : ℝ) * (Real.log (2 * x)) ^ 2 / Real.sqrt z =
        (400 * C_grh + 72) * N * (d.divisors.card : ℝ) * (Real.log (2 * x)) ^ 2 / Real.sqrt z := by ring
    linarith [hSumAll, hA, hB, hC, hComb]

  rw [hDropRough, hSplitSq]
  have hNS2 : 8 * N / Real.sqrt z ≤ 8 * N * (d.divisors.card : ℝ) * (Real.log (2 * x)) ^ 2 / Real.sqrt z := by
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg z)
    have hlog2 : (1 : ℝ) ≤ (Real.log (2 * x)) ^ 2 := one_le_pow₀ hlog2xGe1
    have hmul1 : (1 : ℝ) ≤ (d.divisors.card : ℝ) * (Real.log (2 * x)) ^ 2 := by nlinarith only [hdiv1, hlog2]
    nlinarith only [hmul1, hN3]
  have hFinEq :
      (400 * C_grh + 72) * N * (d.divisors.card : ℝ) * (Real.log (2 * x)) ^ 2 / Real.sqrt z +
      8 * N * (d.divisors.card : ℝ) * (Real.log (2 * x)) ^ 2 / Real.sqrt z =
      (400 * C_grh + 80) * N * (d.divisors.card : ℝ) * (Real.log (2 * x)) ^ 2 / Real.sqrt z := by ring
  linarith [norm_add_le (∑ n ∈ S_sq, α n * apWeightC b q n) (∑ n ∈ S_nsq, α n * apWeightC b q n),
    hSqBound, hNonSq, hNS2, hFinEq]





theorem siegelWalfiszSubinterval_of_maxPrime_split
    (hGRH : ExploreCentralWindowType2.GrhHyp) {ε : ℝ} (hε : 0 < ε) :
    ∃ C_SW : ℝ → ℝ, (∀ A, 0 < C_SW A) ∧
      ∀ (x N U_p : ℝ) (c_sgn : ℂ) (g α : ℕ → ℂ),
        16 ≤ x → 3 ≤ N → x ^ ε ≤ N → N ≤ 2 * x →
        (∀ n, ‖α n‖ ≤ 1) → (∀ m, ‖g m‖ ≤ 1) → ‖c_sgn‖ ≤ 1 →
        RoughSupported (z0Param x) α →
        (∀ n ∈ dyadicIoc N, IsRoughGt (z0Param x) n → Squarefree n →
          α n = if (maxPrimeOrZero n : ℝ) ≤ U_p then c_sgn * g (n / maxPrimeOrZero n) else 0) →
        SiegelWalfiszSubintervalAt 1 C_SW N α := by
  obtain ⟨C_grh, hCgrhPos, hGrh⟩ := grh_apWeightR_prime_Icc_le hGRH

  have hThresh : ∀ A : ℝ, ∃ X₀ : ℝ, 16 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        2 ≤ z0Param x ∧ z0Param x ≤ x ∧
        (Real.log (4 * x)) ^ (2 * max A 1 + 40) ≤ z0Param x ∧
        (Real.log (4 * x)) ^ (2 * max A 1 + 40) ≤ x ^ ε := by
    intro A
    let E : ℝ := 2 * max A 1 + 40
    have h1 := z0Param_eventually_ge_log_rpow (2 * E)
    have h2 : ∀ᶠ x : ℝ in atTop, (Real.log (4 * x)) ^ E ≤ x ^ ε := by
      have ho := (isLittleO_log_rpow_rpow_atTop E hε).bound (show (0 : ℝ) < (1 / 2) ^ E by positivity)
      filter_upwards [ho, eventually_ge_atTop (16 : ℝ)] with x hx hx16
      have hlog4x : Real.log (4 * x) ≤ 2 * Real.log x := by
        have hle : 4 * x ≤ x ^ 2 := by nlinarith only [hx16]
        calc Real.log (4 * x) ≤ Real.log (x ^ 2) := Real.log_le_log (by linarith) hle
          _ = 2 * Real.log x := by rw [Real.log_pow]; ring
      have hlogXpos : 0 < Real.log x := Real.log_pos (by linarith)
      have h1' : (Real.log (4 * x)) ^ E ≤ (2 : ℝ) ^ E * (Real.log x) ^ E := by
        rw [← Real.mul_rpow (by norm_num) hlogXpos.le]
        exact Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlog4x (by positivity)
      have h2' : (Real.log x) ^ E ≤ (1 / 2) ^ E * x ^ ε := by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlogXpos.le E),
          abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) ε)] using hx
      calc
        (Real.log (4 * x)) ^ E ≤ (2 : ℝ) ^ E * (Real.log x) ^ E := h1'
        _ ≤ (2 : ℝ) ^ E * ((1 / 2) ^ E * x ^ ε) := mul_le_mul_of_nonneg_left h2' (by positivity)
        _ = ((2 : ℝ) * (1 / 2)) ^ E * x ^ ε := by rw [← mul_assoc, ← Real.mul_rpow (by norm_num) (by norm_num)]
        _ = x ^ ε := by norm_num
    have h3 : ∀ᶠ x : ℝ in atTop, Real.exp 2 ≤ Real.log x :=
      Real.tendsto_log_atTop.eventually_ge_atTop (Real.exp 2)
    have hEv : ∀ᶠ x : ℝ in atTop,
        2 ≤ z0Param x ∧ z0Param x ≤ x ∧
        (Real.log (4 * x)) ^ E ≤ z0Param x ∧
        (Real.log (4 * x)) ^ E ≤ x ^ ε := by
      filter_upwards [h1, h2, h3, eventually_ge_atTop (16 : ℝ)] with x hz hxE hLog2 hx16
      have hLog2x : 2 ≤ Real.log (2 * x) := by
        have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) (show (16 : ℝ) ≤ 2 * x by linarith)
        have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
        linarith [Real.log_two_gt_d9]
      have hLog4x : Real.log (4 * x) ≤ (Real.log (2 * x)) ^ 2 := by
        have hle : 4 * x ≤ (2 * x) ^ 2 := by nlinarith only [hx16]
        have h1' : Real.log (4 * x) ≤ 2 * Real.log (2 * x) := by
          calc Real.log (4 * x) ≤ Real.log ((2 * x) ^ 2) := Real.log_le_log (by linarith) hle
            _ = 2 * Real.log (2 * x) := by rw [Real.log_pow]; ring
        nlinarith only [h1', hLog2x]
      have hLog4xLe : Real.log (4 * x) ≤ 2 * Real.log (2 * x) := by
        have hle : 4 * x ≤ (2 * x) ^ 2 := by nlinarith only [hx16]
        calc Real.log (4 * x) ≤ Real.log ((2 * x) ^ 2) := Real.log_le_log (by linarith) hle
          _ = 2 * Real.log (2 * x) := by rw [Real.log_pow]; ring
      have hZpow : (Real.log (4 * x)) ^ E ≤ z0Param x := by
        have hStep : (Real.log (4 * x)) ^ E ≤ ((Real.log (2 * x)) ^ (2 : ℝ)) ^ E := by
          rw [Real.rpow_two]
          exact Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hLog4x (by positivity)
        rw [← Real.rpow_mul (by linarith)] at hStep
        exact hStep.trans (by simpa [mul_comm] using hz)
      have hz2 : 2 ≤ z0Param x := by
        have h1' : (2 : ℝ) ≤ (Real.log (4 * x)) ^ E := by
          have h4ge2 : (2 : ℝ) ≤ Real.log (4 * x) := hLog2x.trans (Real.log_le_log (by linarith) (by linarith))
          have hE1 : (1 : ℝ) ≤ E := by dsimp [E]; linarith [le_max_right A 1]
          exact h4ge2.trans (by simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) hE1)
        linarith
      have hzLeX : z0Param x ≤ x := by
        have hllGt1 : 1 < Real.log (Real.log x) := by
          have := Real.log_le_log (Real.exp_pos 2) hLog2
          rw [Real.log_exp] at this; linarith
        have hExpLe1 : (1 : ℝ) / (Real.log (Real.log x)) ^ 3 ≤ 1 :=
          div_le_one_of_le₀ (one_le_pow₀ hllGt1.le) (by positivity)
        simpa [z0Param] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ x) hExpLe1
      exact ⟨hz2, hzLeX, hZpow, hxE⟩
    obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hEv
    exact ⟨max 16 x₁, le_max_left _ _, fun x hx => hx₁ x ((le_max_right _ _).trans hx)⟩

  obtain ⟨X₀, hX₀16, hX₀Spec⟩ : ∃ X₀ : ℝ → ℝ, (∀ A, 16 ≤ X₀ A) ∧
      ∀ A x, X₀ A ≤ x →
        2 ≤ z0Param x ∧ z0Param x ≤ x ∧
        (Real.log (4 * x)) ^ (2 * max A 1 + 40) ≤ z0Param x ∧
        (Real.log (4 * x)) ^ (2 * max A 1 + 40) ≤ x ^ ε :=
    ⟨fun A => (hThresh A).choose, fun A => (hThresh A).choose_spec.1, fun A => (hThresh A).choose_spec.2⟩
  let C_SW : ℝ → ℝ := fun A =>
    max (400 * C_grh + 100) (4 * (Real.log (2 * X₀ A)) ^ (max A 1) + 1)
  have hCSWpos : ∀ A, 0 < C_SW A := fun A => lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_SW, hCSWpos, ?_⟩
  intro x N U_p c_sgn g α hx16 hN3 hNxEps hN2x hAlpha1 hG1 hCsgn hRough hSplit
    A hA1 L' U' hL' hU' d q hd1 hq1 b hcopQ
  have hmaxA : max A 1 = A := max_eq_left hA1.le
  have hdiv1 : (1 : ℝ) ≤ (d.divisors.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd d, by omega⟩⟩)
  have hlogNpos : 0 < Real.log N := Real.log_pos (by linarith)
  have hlogNge1 : 1 ≤ Real.log N := by
    have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h2 := Real.log_le_log (Real.exp_pos 1) (h1.trans hN3)
    rwa [Real.log_exp] at h2
  by_cases hxBig : X₀ A ≤ x
  · obtain ⟨hz2, hzLeX, hPowZ, hPowEps⟩ := hX₀Spec A x hxBig
    rw [hmaxA] at hPowZ hPowEps
    have hlog4xGe1 : 1 ≤ Real.log (4 * x) :=
      hlogNge1.trans (Real.log_le_log (by linarith) (by linarith))
    have hRtZ : (Real.log (4 * x)) ^ (A + 20) ≤ Real.sqrt (z0Param x) := by
      have h1 := Real.sqrt_le_sqrt hPowZ
      have h2 : (Real.log (4 * x)) ^ (A + 20) = Real.sqrt ((Real.log (4 * x)) ^ (2 * A + 40)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]; congr 1; ring
      linarith
    have hRtN : (Real.log (4 * x)) ^ (A + 20) ≤ Real.sqrt N := by
      have h1 := Real.sqrt_le_sqrt (hPowEps.trans hNxEps)
      have h2 : (Real.log (4 * x)) ^ (A + 20) = Real.sqrt ((Real.log (4 * x)) ^ (2 * A + 40)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]; congr 1; ring
      linarith
    have hLogNle4x : Real.log N ≤ Real.log (4 * x) := Real.log_le_log (by linarith) (by linarith)
    have hLog2xLe4x : Real.log (2 * x) ≤ Real.log (4 * x) := Real.log_le_log (by linarith) (by linarith)
    by_cases hqSmall : (q : ℝ) ≤ z0Param x
    · have hSplitIcc : ∀ n ∈ Finset.Icc L' U', IsRoughGt (z0Param x) n → Squarefree n →
          α n = if (maxPrimeOrZero n : ℝ) ≤ U_p then c_sgn * g (n / maxPrimeOrZero n) else 0 := fun n hn =>
        hSplit n (Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hL' (Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2.trans hU'⟩)
      have h1 := norm_apWeightC_sum_small_q_maxPrime_le hCgrhPos hGrh hx16 hN3 hN2x hz2 hzLeX
        hL' hU' hd1 hq1 hqSmall hcopQ hAlpha1 hG1 hCsgn hRough hSplitIcc
      have hRatio : (Real.log (2 * x)) ^ 2 / Real.sqrt (z0Param x) ≤ 1 / (Real.log N) ^ A := by
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by linarith)) (Real.rpow_pos_of_pos hlogNpos A), one_mul]
        calc
          (Real.log (2 * x)) ^ 2 * (Real.log N) ^ A
              ≤ (Real.log (4 * x)) ^ (2 : ℝ) * (Real.log (4 * x)) ^ A := by
            rw [Real.rpow_two]
            exact mul_le_mul (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hLog2xLe4x 2)
              (Real.rpow_le_rpow hlogNpos.le hLogNle4x (by linarith)) (by positivity) (by positivity)
          _ = (Real.log (4 * x)) ^ (A + 2) := by rw [← Real.rpow_add (by linarith)]; congr 1; ring
          _ ≤ (Real.log (4 * x)) ^ (A + 20) := Real.rpow_le_rpow_of_exponent_le hlog4xGe1 (by linarith)
          _ ≤ Real.sqrt (z0Param x) := hRtZ
      have h2 : (400 * C_grh + 80) * N * (d.divisors.card : ℝ) * (Real.log (2 * x)) ^ 2 / Real.sqrt (z0Param x) ≤
          (400 * C_grh + 100) * N * (d.divisors.card : ℝ) ^ (max (1 : ℝ) 1) / (Real.log N) ^ A := by
        rw [max_self, Real.rpow_one]
        have hNd : 0 ≤ N * (d.divisors.card : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
        have hCoeff : (400 * C_grh + 80) * N * (d.divisors.card : ℝ) ≤ (400 * C_grh + 100) * N * (d.divisors.card : ℝ) := by
          nlinarith only [hNd]
        have hCnn : 0 ≤ (400 * C_grh + 100) * N * (d.divisors.card : ℝ) :=
          mul_nonneg (mul_nonneg (by linarith only [hCgrhPos]) (by linarith only [hN3])) (Nat.cast_nonneg _)
        have hRatNn : 0 ≤ (Real.log (2 * x)) ^ 2 / Real.sqrt (z0Param x) :=
          div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
        calc
          _ = ((400 * C_grh + 80) * N * (d.divisors.card : ℝ)) * ((Real.log (2 * x)) ^ 2 / Real.sqrt (z0Param x)) := by ring
          _ ≤ ((400 * C_grh + 100) * N * (d.divisors.card : ℝ)) * (1 / (Real.log N) ^ A) :=
            mul_le_mul hCoeff hRatio hRatNn hCnn
          _ = _ := by ring
      exact (h1.trans h2).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (Real.rpow_nonneg hlogNpos.le A))
    ·
      have hqGtZ : z0Param x < (q : ℝ) := lt_of_not_ge hqSmall
      have hDiv0 : DivisorBounded 0 α := fun n _ => by simp only [Real.rpow_zero]; exact hAlpha1 n
      have h1 := norm_apWeightC_sum_large_q_le (B₀ := 0) (d := d) (b := b) hN3 hL' hU' hq1 hDiv0
      simp only [max_self, Nat.ceil_zero, mul_zero, pow_zero, pow_one] at h1
      have hLogAdd : Real.log (2 * N) + 1 ≤ 2 * Real.log (4 * x) := by
        have hle : Real.log (2 * N) ≤ Real.log (4 * x) := Real.log_le_log (by linarith) (by linarith)
        linarith
      have hRtQ : (Real.log (4 * x)) ^ (A + 20) ≤ Real.sqrt (q : ℝ) :=
        hRtZ.trans (Real.sqrt_le_sqrt hqGtZ.le)
      have hMain : (6 * N / Real.sqrt (q : ℝ) + 4 * Real.sqrt N) * (Real.log (2 * N) + 1) ≤
          20 * N / (Real.log N) ^ A := by
        have hT1 : 6 * N / Real.sqrt (q : ℝ) ≤ 6 * N / (Real.log (4 * x)) ^ (A + 20) :=
          div_le_div_of_nonneg_left (by linarith) (by positivity) hRtQ
        have hT2 : 4 * Real.sqrt N ≤ 4 * N / (Real.log (4 * x)) ^ (A + 20) := by
          rw [le_div_iff₀ (by positivity)]
          have hSq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (by linarith)
          calc 4 * Real.sqrt N * (Real.log (4 * x)) ^ (A + 20)
              ≤ 4 * Real.sqrt N * Real.sqrt N := mul_le_mul_of_nonneg_left hRtN (by positivity)
            _ = 4 * N := by rw [mul_assoc, hSq]
        have hSum : 6 * N / Real.sqrt (q : ℝ) + 4 * Real.sqrt N ≤ 10 * N / (Real.log (4 * x)) ^ (A + 20) := by
          linarith [show 6 * N / (Real.log (4 * x)) ^ (A + 20) + 4 * N / (Real.log (4 * x)) ^ (A + 20) =
            10 * N / (Real.log (4 * x)) ^ (A + 20) by ring]
        have hLogRatio : 2 * Real.log (4 * x) / (Real.log (4 * x)) ^ (A + 20) ≤ 2 / (Real.log N) ^ A := by
          rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hlogNpos A)]
          calc
            2 * Real.log (4 * x) * (Real.log N) ^ A
                ≤ 2 * (Real.log (4 * x)) ^ (1 : ℝ) * (Real.log (4 * x)) ^ A := by
              rw [Real.rpow_one]
              exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlogNpos.le hLogNle4x (by linarith)) (by positivity)
            _ = 2 * (Real.log (4 * x)) ^ (A + 1) := by rw [mul_assoc, ← Real.rpow_add (by linarith)]; congr 2; ring
            _ ≤ 2 * (Real.log (4 * x)) ^ (A + 20) := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hlog4xGe1 (by linarith)) (by norm_num)
        calc
          _ ≤ (10 * N / (Real.log (4 * x)) ^ (A + 20)) * (2 * Real.log (4 * x)) :=
            mul_le_mul hSum hLogAdd (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * N by linarith)]) (by positivity)
          _ = 10 * N * (2 * Real.log (4 * x) / (Real.log (4 * x)) ^ (A + 20)) := by ring
          _ ≤ 10 * N * (2 / (Real.log N) ^ A) := mul_le_mul_of_nonneg_left hLogRatio (by linarith)
          _ = 20 * N / (Real.log N) ^ A := by ring
      have h2 : 20 * N / (Real.log N) ^ A ≤
          (400 * C_grh + 100) * N * (d.divisors.card : ℝ) ^ (max (1 : ℝ) 1) / (Real.log N) ^ A := by
        simp only [max_self, Real.rpow_one]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have : 20 * N ≤ (400 * C_grh + 100) * N := by nlinarith only [hCgrhPos, hN3]
        nlinarith only [this, hdiv1, hN3, hCgrhPos]
      exact (h1.trans (hMain.trans h2)).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) (by positivity))
        (by positivity))
  ·
    have hxLt : x < X₀ A := lt_of_not_ge hxBig
    have hLogLe : Real.log N ≤ Real.log (2 * X₀ A) := Real.log_le_log (by linarith) (by linarith)
    have hPowLe : (Real.log N) ^ A ≤ (Real.log (2 * X₀ A)) ^ A :=
      Real.rpow_le_rpow hlogNpos.le hLogLe (by linarith)
    have hAp2 : ∀ n, ‖α n * apWeightC b q n‖ ≤ 2 := fun n => by
      rw [norm_mul]
      have hphi1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
      have h1 : ‖apWeightC b q n‖ ≤ 2 := by
        have hle := norm_apWeightC_le b q n
        have h2 : (1 : ℝ) / (q.totient : ℝ) ≤ 1 := div_le_one_of_le₀ hphi1 (by positivity)
        have h3 : (if (q : ℤ) ∣ ((n : ℤ) - b) then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
        linarith
      calc ‖α n‖ * ‖apWeightC b q n‖ ≤ 1 * 2 := mul_le_mul (hAlpha1 n) h1 (norm_nonneg _) (by norm_num)
        _ = 2 := one_mul 2
    have hCard : (((Finset.Icc L' U').filter (fun n => Nat.Coprime n d)).card : ℝ) ≤ 2 * N := by
      have hSub : (Finset.Icc L' U').filter (fun n => Nat.Coprime n d) ⊆ Finset.Icc 1 ⌊2 * N⌋₊ := by
        intro n hn
        obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
        have hfl : 1 ≤ ⌊N⌋₊ := Nat.le_floor (by norm_num; linarith)
        exact Finset.mem_Icc.mpr ⟨by omega, hhi.trans hU'⟩
      exact (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans
        (Nat.floor_le (by linarith))
    have hTriv : ‖∑ n ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d), α n * apWeightC b q n‖ ≤ 4 * N := by
      calc
        _ ≤ ∑ n ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d), ‖α n * apWeightC b q n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d), (2 : ℝ) := Finset.sum_le_sum fun n _ => hAp2 n
        _ = (((Finset.Icc L' U').filter (fun n => Nat.Coprime n d)).card : ℝ) * 2 := by simp
        _ ≤ (2 * N) * 2 := mul_le_mul_of_nonneg_right hCard (by norm_num)
        _ = 4 * N := by ring
    refine hTriv.trans ?_
    simp only [max_self, Real.rpow_one]
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogNpos A)]
    have hCRhs : 4 * (Real.log (2 * X₀ A)) ^ A ≤ C_SW A := by
      have : 4 * (Real.log (2 * X₀ A)) ^ (max A 1) + 1 ≤ C_SW A := le_max_right _ _
      rw [hmaxA] at this; linarith
    calc
      4 * N * (Real.log N) ^ A
          ≤ 4 * N * (Real.log (2 * X₀ A)) ^ A := mul_le_mul_of_nonneg_left hPowLe (by linarith)
      _ = (4 * (Real.log (2 * X₀ A)) ^ A) * N := by ring
      _ ≤ C_SW A * N := mul_le_mul_of_nonneg_right hCRhs (by linarith)
      _ ≤ C_SW A * N * (d.divisors.card : ℝ) := by
        have : 0 ≤ C_SW A * N := mul_nonneg (hCSWpos A).le (by linarith)
        nlinarith only [hdiv1, this]




theorem siegelWalfiszSubinterval_prime
    (hGRH : ExploreCentralWindowType2.GrhHyp) {ε : ℝ} (hε : 0 < ε) :
    ∃ C_SW : ℝ → ℝ, (∀ A, 0 < C_SW A) ∧
      ∀ (x N : ℝ), 16 ≤ x → 3 ≤ N → x ^ ε ≤ N → N ≤ 2 * x →
        SiegelWalfiszSubintervalAt 1 C_SW N (fun n => if n.Prime ∧ z0Param x < (n : ℝ) then (1 : ℂ) else 0) := by
  obtain ⟨C_SW, hPos, hMain⟩ := siegelWalfiszSubinterval_of_maxPrime_split hGRH hε
  refine ⟨C_SW, hPos, fun x N hx hN3 hNxEps hN2x => ?_⟩
  refine hMain x N (2 * N) 1 (fun m => if m = 1 then (1 : ℂ) else 0)
    (fun n => if n.Prime ∧ z0Param x < (n : ℝ) then (1 : ℂ) else 0)
    hx hN3 hNxEps hN2x
    (fun n => by split_ifs <;> simp)
    (fun m => by split_ifs <;> simp)
    (by simp)
    (fun n hn => by
      have hcond : n.Prime ∧ z0Param x < (n : ℝ) := by by_contra h; exact hn (by simp [h])
      intro p hp hdvd; rw [(Nat.prime_dvd_prime_iff_eq hp hcond.1).mp hdvd]; exact hcond.2)
    ?_
  intro n hn hrough _
  have hn2 : 2 ≤ n := by have : 3 ≤ ⌊N⌋₊ := Nat.le_floor (by norm_num; linarith); have := (Finset.mem_Ioc.mp hn).1; omega
  obtain ⟨hpPr, hpDvd, _⟩ := maxPrimeOrZero_pos_props hn2
  have hpLe2N : (maxPrimeOrZero n : ℝ) ≤ 2 * N := by
    have h1 : maxPrimeOrZero n ≤ n := Nat.le_of_dvd (by omega) hpDvd
    exact (Nat.cast_le.mpr (h1.trans (Finset.mem_Ioc.mp hn).2)).trans (Nat.floor_le (by linarith))
  simp only [hpLe2N, ite_true, one_mul]
  by_cases hnPr : n.Prime
  · have hEqP : maxPrimeOrZero n = n := (Nat.prime_dvd_prime_iff_eq hpPr hnPr).mp hpDvd
    have hgtZ : z0Param x < (n : ℝ) := hrough n hnPr dvd_rfl
    simp [hnPr, hgtZ, hEqP, Nat.div_self (by omega : 0 < n)]
  · have hDivNe1 : n / maxPrimeOrZero n ≠ 1 := by
      intro h1
      have hEq : maxPrimeOrZero n = n := by
        have := Nat.mul_div_cancel' hpDvd; rw [h1, mul_one] at this; exact this
      exact hnPr (hEq ▸ hpPr)
    simp [hnPr, hDivNe1]



theorem siegelWalfiszSubinterval_rough_ge
    (hGRH : ExploreCentralWindowType2.GrhHyp) {ε : ℝ} (hε : 0 < ε) :
    ∃ C_SW : ℝ → ℝ, (∀ A, 0 < C_SW A) ∧
      ∀ (x N P' : ℝ), 16 ≤ x → 3 ≤ N → x ^ ε ≤ N → N ≤ 2 * x → P' ≤ N →
        SiegelWalfiszSubintervalAt 1 C_SW N
          (fun n => if IsRoughGt (z0Param x) n ∧ IsRoughGe P' n then (1 : ℂ) else 0) := by
  obtain ⟨C_SW, hPos, hMain⟩ := siegelWalfiszSubinterval_of_maxPrime_split hGRH hε
  refine ⟨C_SW, hPos, fun x N P' hx hN3 hNxEps hN2x hP'leN => ?_⟩
  refine hMain x N (2 * N) 1 (fun m => if IsRoughGt (z0Param x) m ∧ IsRoughGe P' m then (1 : ℂ) else 0)
    (fun n => if IsRoughGt (z0Param x) n ∧ IsRoughGe P' n then (1 : ℂ) else 0)
    hx hN3 hNxEps hN2x
    (fun n => by split_ifs <;> simp)
    (fun m => by split_ifs <;> simp)
    (by simp)
    (fun n hn => by
      have hcond : IsRoughGt (z0Param x) n ∧ IsRoughGe P' n := by by_contra h; exact hn (by simp [h])
      exact hcond.1)
    ?_
  intro n hn hrough _
  have hn2 : 2 ≤ n := by have : 3 ≤ ⌊N⌋₊ := Nat.le_floor (by norm_num; linarith); have := (Finset.mem_Ioc.mp hn).1; omega
  obtain ⟨hpPr, hpDvd, hmax⟩ := maxPrimeOrZero_pos_props hn2
  let p := maxPrimeOrZero n
  let m := n / p
  have hpm : p * m = n := Nat.mul_div_cancel' hpDvd
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hpm; omega)
  have hpLe2N : (p : ℝ) ≤ 2 * N := by
    have h1 : p ≤ n := Nat.le_of_dvd (by omega) hpDvd
    exact (Nat.cast_le.mpr (h1.trans (Finset.mem_Ioc.mp hn).2)).trans (Nat.floor_le (by linarith))
  have hRoughM : IsRoughGt (z0Param x) m := fun r hr hrd => hrough r hr (hrd.trans (Nat.div_dvd_of_dvd hpDvd))
  have hRoughP'Iff : IsRoughGe P' n ↔ IsRoughGe P' m := by
    constructor
    · exact fun h r hr hrd => h r hr (hrd.trans (Nat.div_dvd_of_dvd hpDvd))
    · intro hM r hr hrd
      rw [← hpm] at hrd
      rcases hr.dvd_mul.mp hrd with hrp | hrm
      · have heq : r = p := (Nat.prime_dvd_prime_iff_eq hr hpPr).mp hrp
        rw [heq]
        by_cases hmEq1 : m = 1
        · have hpn : p = n := by rw [← hpm, hmEq1, mul_one]
          rw [hpn]
          have h1 : (⌊N⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).1
          linarith [Nat.lt_floor_add_one N]
        · have hm2 : 2 ≤ m := by omega
          let q := m.minFac
          have hqPr : q.Prime := Nat.minFac_prime (by omega)
          have hqDvdM : q ∣ m := Nat.minFac_dvd m
          have hqGeP' : P' ≤ (q : ℝ) := hM q hqPr hqDvdM
          have hqLeP : q ≤ p := hmax q (Nat.mem_primeFactors.mpr ⟨hqPr, hqDvdM.trans (Nat.div_dvd_of_dvd hpDvd), by omega⟩)
          exact hqGeP'.trans (Nat.cast_le.mpr hqLeP)
      · exact hM r hr hrm
  change (if IsRoughGt (z0Param x) n ∧ IsRoughGe P' n then (1 : ℂ) else 0) =
    if (p : ℝ) ≤ 2 * N then 1 * (if IsRoughGt (z0Param x) m ∧ IsRoughGe P' m then (1 : ℂ) else 0) else 0
  simp only [hpLe2N, ↓reduceIte, one_mul]
  by_cases hMP' : IsRoughGe P' m
  · simp only [hrough, hRoughP'Iff.mpr hMP', hRoughM, hMP', and_self, ↓reduceIte]
  · have hNP' : ¬ IsRoughGe P' n := fun h => hMP' (hRoughP'Iff.mp h)
    simp only [hNP', hMP', and_false, ↓reduceIte]


theorem siegelWalfiszSubinterval_rough_gt
    (hGRH : ExploreCentralWindowType2.GrhHyp) {ε : ℝ} (hε : 0 < ε) :
    ∃ C_SW : ℝ → ℝ, (∀ A, 0 < C_SW A) ∧
      ∀ (x N : ℝ), 16 ≤ x → 3 ≤ N → x ^ ε ≤ N → N ≤ 2 * x →
        SiegelWalfiszSubintervalAt 1 C_SW N
          (fun n => if IsRoughGt (z0Param x) n then (1 : ℂ) else 0) := by
  obtain ⟨C_SW, hPos, hGe⟩ := siegelWalfiszSubinterval_rough_ge hGRH hε
  refine ⟨C_SW, hPos, fun x N hx hN3 hNxEps hN2x => ?_⟩
  have h := hGe x N 0 hx hN3 hNxEps hN2x (by linarith)
  have hFun : (fun n : ℕ => if IsRoughGt (z0Param x) n ∧ IsRoughGe 0 n then (1 : ℂ) else 0) =
      (fun n : ℕ => if IsRoughGt (z0Param x) n then (1 : ℂ) else 0) := by
    funext n; simp [IsRoughGe]
  rwa [hFun] at h



theorem siegelWalfiszSubinterval_buchstabAlpha
    (hGRH : ExploreCentralWindowType2.GrhHyp) {ε : ℝ} (hε : 0 < ε) :
    ∃ C_SW : ℝ → ℝ, (∀ A, 0 < C_SW A) ∧
      ∀ (x N z₁ P' : ℝ), 16 ≤ x → 3 ≤ N → x ^ ε ≤ N → N ≤ 2 * x → P' ≤ N →
        SiegelWalfiszSubintervalAt 1 C_SW N
          (fun n => if IsRoughGt (z0Param x) n ∧ IsRoughGe P' n then
            (buchstabAlpha (z0Param x) z₁ n : ℂ) else 0) := by
  obtain ⟨C_SW, hPos, hMain⟩ := siegelWalfiszSubinterval_of_maxPrime_split hGRH hε
  refine ⟨C_SW, hPos, fun x N z₁ P' hx hN3 hNxEps hN2x hP'leN => ?_⟩
  refine hMain x N z₁ (-1)
    (fun m => if IsRoughGt (z0Param x) m ∧ IsRoughGe P' m then (buchstabAlpha (z0Param x) z₁ m : ℂ) else 0)
    (fun n => if IsRoughGt (z0Param x) n ∧ IsRoughGe P' n then (buchstabAlpha (z0Param x) z₁ n : ℂ) else 0)
    hx hN3 hNxEps hN2x
    (fun n => by
      split_ifs
      · simpa [Complex.norm_real] using abs_buchstabAlpha_le_one (z0Param x) z₁ n
      · simp)
    (fun m => by
      split_ifs
      · simpa [Complex.norm_real] using abs_buchstabAlpha_le_one (z0Param x) z₁ m
      · simp)
    (by simp)
    (fun n hn => by
      have hcond : IsRoughGt (z0Param x) n ∧ IsRoughGe P' n := by by_contra h; exact hn (by simp [h])
      exact hcond.1)
    ?_
  intro n hn hrough hsq
  have hn2 : 2 ≤ n := by have : 3 ≤ ⌊N⌋₊ := Nat.le_floor (by norm_num; linarith); have := (Finset.mem_Ioc.mp hn).1; omega
  obtain ⟨hpPr, hpDvd, hmax⟩ := maxPrimeOrZero_pos_props hn2
  let p := maxPrimeOrZero n
  let m := n / p
  have hpm : p * m = n := Nat.mul_div_cancel' hpDvd
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hpm; omega)
  have hRoughM : IsRoughGt (z0Param x) m := fun r hr hrd => hrough r hr (hrd.trans (Nat.div_dvd_of_dvd hpDvd))
  have hSqM : Squarefree m := hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hpDvd)
  have hRoughP'Iff : IsRoughGe P' n ↔ IsRoughGe P' m := by
    constructor
    · exact fun h r hr hrd => h r hr (hrd.trans (Nat.div_dvd_of_dvd hpDvd))
    · intro hM r hr hrd
      rw [← hpm] at hrd
      rcases hr.dvd_mul.mp hrd with hrp | hrm
      · have heq : r = p := (Nat.prime_dvd_prime_iff_eq hr hpPr).mp hrp
        rw [heq]
        by_cases hmEq1 : m = 1
        · have hpn : p = n := by rw [← hpm, hmEq1, mul_one]
          rw [hpn]
          have h1 : (⌊N⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).1
          linarith [Nat.lt_floor_add_one N]
        · have hm2 : 2 ≤ m := by omega
          let q := m.minFac
          have hqPr : q.Prime := Nat.minFac_prime (by omega)
          have hqDvdM : q ∣ m := Nat.minFac_dvd m
          have hqGeP' : P' ≤ (q : ℝ) := hM q hqPr hqDvdM
          have hqLeP : q ≤ p := hmax q (Nat.mem_primeFactors.mpr ⟨hqPr, hqDvdM.trans (Nat.div_dvd_of_dvd hpDvd), by omega⟩)
          exact hqGeP'.trans (Nat.cast_le.mpr hqLeP)
      · exact hM r hr hrm

  have hAlphaEq : (buchstabAlpha (z0Param x) z₁ n : ℂ) =
      if (p : ℝ) ≤ z₁ then (-1 : ℂ) * (buchstabAlpha (z0Param x) z₁ m : ℂ) else 0 := by
    have hAllIff : (1 ≤ n ∧ ∀ r ∈ n.primeFactors, z0Param x < (r : ℝ) ∧ (r : ℝ) ≤ z₁) ↔
        ((p : ℝ) ≤ z₁ ∧ (1 ≤ m ∧ ∀ r ∈ m.primeFactors, z0Param x < (r : ℝ) ∧ (r : ℝ) ≤ z₁)) := by
      constructor
      · rintro ⟨_, h⟩
        refine ⟨(h p (Nat.mem_primeFactors.mpr ⟨hpPr, hpDvd, by omega⟩)).2, hm1, fun r hr => ?_⟩
        obtain ⟨hrPr, hrDvd, _⟩ := Nat.mem_primeFactors.mp hr
        exact h r (Nat.mem_primeFactors.mpr ⟨hrPr, hrDvd.trans (Nat.div_dvd_of_dvd hpDvd), by omega⟩)
      · rintro ⟨hpZ1, _, _⟩
        refine ⟨by omega, fun r hr => ?_⟩
        obtain ⟨hrPr, hrDvd, _⟩ := Nat.mem_primeFactors.mp hr
        exact ⟨hrough r hrPr hrDvd, (Nat.cast_le.mpr (hmax r hr)).trans hpZ1⟩
    have hOmega : ArithmeticFunction.cardFactors n = ArithmeticFunction.cardFactors m + 1 := by
      rw [← hpm, ArithmeticFunction.cardFactors_mul hpPr.ne_zero (by omega : m ≠ 0),
        ArithmeticFunction.cardFactors_apply_prime hpPr, add_comm]
    dsimp [buchstabAlpha]
    by_cases hpZ1 : (p : ℝ) ≤ z₁
    · simp only [hpZ1, ↓reduceIte]
      by_cases hM : 1 ≤ m ∧ ∀ r ∈ m.primeFactors, z0Param x < (r : ℝ) ∧ (r : ℝ) ≤ z₁
      · have hN := hAllIff.mpr ⟨hpZ1, hM⟩
        split_ifs
        rw [ArithmeticFunction.moebius_apply_of_squarefree hsq,
          ArithmeticFunction.moebius_apply_of_squarefree hSqM, hOmega, pow_succ]
        push_cast; ring
      · have hN : ¬ (1 ≤ n ∧ ∀ r ∈ n.primeFactors, z0Param x < (r : ℝ) ∧ (r : ℝ) ≤ z₁) :=
          fun h => hM (hAllIff.mp h).2
        simp only [hN, hM, ↓reduceIte]; simp
    · have hN : ¬ (1 ≤ n ∧ ∀ r ∈ n.primeFactors, z0Param x < (r : ℝ) ∧ (r : ℝ) ≤ z₁) :=
        fun h => hpZ1 (hAllIff.mp h).1
      simp only [hpZ1, hN, ↓reduceIte]; simp
  change (if IsRoughGt (z0Param x) n ∧ IsRoughGe P' n then (buchstabAlpha (z0Param x) z₁ n : ℂ) else 0) =
    if (p : ℝ) ≤ z₁ then (-1 : ℂ) * (if IsRoughGt (z0Param x) m ∧ IsRoughGe P' m then
      (buchstabAlpha (z0Param x) z₁ m : ℂ) else 0) else 0
  by_cases hMP' : IsRoughGe P' m
  · have hNP' : IsRoughGe P' n := hRoughP'Iff.mpr hMP'
    simp only [hrough, hNP', hRoughM, hMP', and_self, ↓reduceIte]
    exact hAlphaEq
  · have hNP' : ¬ IsRoughGe P' n := fun h => hMP' (hRoughP'Iff.mp h)
    simp only [hNP', hMP', and_false, ↓reduceIte, mul_zero, ite_self]


theorem siegelWalfiszSubinterval_moebius_rough
    (hGRH : ExploreCentralWindowType2.GrhHyp) {ε : ℝ} (hε : 0 < ε) :
    ∃ C_SW : ℝ → ℝ, (∀ A, 0 < C_SW A) ∧
      ∀ (x N : ℝ), 16 ≤ x → 3 ≤ N → x ^ ε ≤ N → N ≤ 2 * x →
        SiegelWalfiszSubintervalAt 1 C_SW N
          (fun n => if IsRoughGt (z0Param x) n then ((ArithmeticFunction.moebius n : ℤ) : ℂ) else 0) := by
  obtain ⟨C_SW, hPos, hMain⟩ := siegelWalfiszSubinterval_of_maxPrime_split hGRH hε
  refine ⟨C_SW, hPos, fun x N hx hN3 hNxEps hN2x => ?_⟩
  refine hMain x N (2 * N) (-1)
    (fun m => if IsRoughGt (z0Param x) m then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0)
    (fun n => if IsRoughGt (z0Param x) n then ((ArithmeticFunction.moebius n : ℤ) : ℂ) else 0)
    hx hN3 hNxEps hN2x
    (fun n => by
      split_ifs
      · rw [Complex.norm_intCast]
        rcases eq_or_ne (ArithmeticFunction.moebius n) 0 with h0 | hne
        · simp [h0]
        · have hsq : Squarefree n := by
            by_contra hnsq; exact hne (ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq)
          rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
      · simp)
    (fun m => by
      split_ifs
      · rw [Complex.norm_intCast]
        rcases eq_or_ne (ArithmeticFunction.moebius m) 0 with h0 | hne
        · simp [h0]
        · have hsq : Squarefree m := by
            by_contra hnsq; exact hne (ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq)
          rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
      · simp)
    (by simp)
    (fun n hn => by by_contra h; exact hn (by simp [h]))
    ?_
  intro n hn hrough hsq
  have hn2 : 2 ≤ n := by have : 3 ≤ ⌊N⌋₊ := Nat.le_floor (by norm_num; linarith); have := (Finset.mem_Ioc.mp hn).1; omega
  obtain ⟨hpPr, hpDvd, _⟩ := maxPrimeOrZero_pos_props hn2
  let p := maxPrimeOrZero n
  let m := n / p
  have hpm : p * m = n := Nat.mul_div_cancel' hpDvd
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hpm; omega)
  have hpLe2N : (p : ℝ) ≤ 2 * N := by
    have h1 : p ≤ n := Nat.le_of_dvd (by omega) hpDvd
    exact (Nat.cast_le.mpr (h1.trans (Finset.mem_Ioc.mp hn).2)).trans (Nat.floor_le (by linarith))
  have hRoughM : IsRoughGt (z0Param x) m := fun r hr hrd => hrough r hr (hrd.trans (Nat.div_dvd_of_dvd hpDvd))
  have hSqM : Squarefree m := hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hpDvd)
  have hOmega : ArithmeticFunction.cardFactors n = ArithmeticFunction.cardFactors m + 1 := by
    rw [← hpm, ArithmeticFunction.cardFactors_mul hpPr.ne_zero (by omega : m ≠ 0),
      ArithmeticFunction.cardFactors_apply_prime hpPr, add_comm]
  change (if IsRoughGt (z0Param x) n then ((ArithmeticFunction.moebius n : ℤ) : ℂ) else 0) =
    if (p : ℝ) ≤ 2 * N then (-1 : ℂ) * (if IsRoughGt (z0Param x) m then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) else 0
  simp only [hrough, hpLe2N, hRoughM, ↓reduceIte]
  rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, ArithmeticFunction.moebius_apply_of_squarefree hSqM,
    hOmega, pow_succ]
  push_cast; ring


def restrictedConv (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ I₁, ∑ m ∈ I₂, if k * m = n then α k * β m else 0



lemma divisorBounded_restrictedConv {B₁ B₂ : ℝ} (hB1 : 0 ≤ B₁) (hB2 : 0 ≤ B₂)
    {I₁ I₂ : Finset ℕ} (hI1 : ∀ k ∈ I₁, 1 ≤ k) (hI2 : ∀ m ∈ I₂, 1 ≤ m)
    {α β : ℕ → ℂ} (hα : DivisorBounded B₁ α) (hβ : DivisorBounded B₂ β) :
    DivisorBounded (B₁ + B₂ + 1) (restrictedConv I₁ I₂ α β) := by
  intro n hn1
  dsimp [restrictedConv]
  have hPairEq :
      (∑ k ∈ I₁, ∑ m ∈ I₂, if k * m = n then α k * β m else 0) =
      ∑ k ∈ I₁.filter (fun k => k ∣ n ∧ n / k ∈ I₂), α k * β (n / k) := by
    calc
      (∑ k ∈ I₁, ∑ m ∈ I₂, if k * m = n then α k * β m else 0)
          = ∑ k ∈ I₁, (if k ∣ n ∧ n / k ∈ I₂ then α k * β (n / k) else 0) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk1 : 1 ≤ k := hI1 k hk
        by_cases hcond : k ∣ n ∧ n / k ∈ I₂
        · simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
          rw [Finset.sum_eq_single (n / k)]
          · simp only [Nat.mul_div_cancel' hcond.1, ↓reduceIte]
          · intro m _ hne
            have : k * m ≠ n := fun hkm => hne (by rw [← hkm, Nat.mul_div_cancel_left m (by omega)])
            simp [this]
          · intro hnot; exact (hnot hcond.2).elim
        · split_ifs
          refine Finset.sum_eq_zero fun m hm => ?_
          have : k * m ≠ n := fun hkm => hcond ⟨⟨m, hkm.symm⟩, by rwa [← hkm, Nat.mul_div_cancel_left m (by omega)]⟩
          simp [this]
      _ = _ := (Finset.sum_filter _ _).symm
  rw [hPairEq]
  have hSub : I₁.filter (fun k => k ∣ n ∧ n / k ∈ I₂) ⊆ n.divisors := fun k hk =>
    Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hk).2.1, by omega⟩
  have hEach : ∀ k ∈ I₁.filter (fun k => k ∣ n ∧ n / k ∈ I₂),
      ‖α k * β (n / k)‖ ≤ (n.divisors.card : ℝ) ^ B₁ * (n.divisors.card : ℝ) ^ B₂ := by
    intro k hk
    obtain ⟨hkI1, hkDvd, hnkI2⟩ := Finset.mem_filter.mp hk
    have hk1 : 1 ≤ k := hI1 k hkI1
    have hnk1 : 1 ≤ n / k := hI2 (n / k) hnkI2
    have hdivK : (k.divisors.card : ℝ) ≤ (n.divisors.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) hkDvd))
    have hdivNK : ((n / k).divisors.card : ℝ) ≤ (n.divisors.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) (Nat.div_dvd_of_dvd hkDvd)))
    rw [norm_mul]
    exact mul_le_mul ((hα k hk1).trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hdivK hB1))
      ((hβ (n / k) hnk1).trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hdivNK hB2))
      (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hdivPos : (0 : ℝ) < (n.divisors.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩⟩)
  calc
    ‖∑ k ∈ I₁.filter (fun k => k ∣ n ∧ n / k ∈ I₂), α k * β (n / k)‖
        ≤ ∑ k ∈ I₁.filter (fun k => k ∣ n ∧ n / k ∈ I₂), ‖α k * β (n / k)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ I₁.filter (fun k => k ∣ n ∧ n / k ∈ I₂), ((n.divisors.card : ℝ) ^ B₁ * (n.divisors.card : ℝ) ^ B₂) :=
      Finset.sum_le_sum hEach
    _ = ((I₁.filter (fun k => k ∣ n ∧ n / k ∈ I₂)).card : ℝ) * ((n.divisors.card : ℝ) ^ B₁ * (n.divisors.card : ℝ) ^ B₂) := by
      simp
    _ ≤ (n.divisors.card : ℝ) * ((n.divisors.card : ℝ) ^ B₁ * (n.divisors.card : ℝ) ^ B₂) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hSub)) (by positivity)
    _ = (n.divisors.card : ℝ) ^ (B₁ + B₂ + 1) := by
      rw [Real.rpow_add hdivPos, Real.rpow_add hdivPos, Real.rpow_one]; ring


lemma roughSupported_restrictedConv {z : ℝ} {I₁ I₂ : Finset ℕ} {α β : ℕ → ℂ}
    (hα : RoughSupported z α) (hβ : RoughSupported z β) :
    RoughSupported z (restrictedConv I₁ I₂ α β) := by
  intro n hne
  have hex : ∃ k ∈ I₁, ∃ m ∈ I₂, k * m = n ∧ α k * β m ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    dsimp [restrictedConv]
    refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun m hm => ?_
    split_ifs with hkm
    · exact hall k hk m hm hkm
    · rfl
  obtain ⟨k, _, m, _, rfl, hkmNe⟩ := hex
  have hαNe : α k ≠ 0 := left_ne_zero_of_mul hkmNe
  have hβNe : β m ≠ 0 := right_ne_zero_of_mul hkmNe
  intro p hp hdvd
  rcases hp.dvd_mul.mp hdvd with hpk | hpm
  · exact hα k hαNe p hp hpk
  · exact hβ m hβNe p hp hpm






theorem siegelWalfiszSubinterval_convolve
    {ε B₁ B₂ c₂ : ℝ} {C_SW₁ : ℝ → ℝ}
    (hε : 0 < ε) (hB1 : 0 ≤ B₁) (hB2 : 0 ≤ B₂) (hc2 : 0 < c₂)
    (hCSW1 : ∀ A, 1 < A → 0 < C_SW₁ A) :
    ∃ C_SW₂ : ℝ → ℝ, (∀ A, 0 < C_SW₂ A) ∧
      ∀ (x K M N : ℝ) (L₁ U₁ L₂ U₂ : ℕ) (α β : ℕ → ℂ),
        16 ≤ x → 3 ≤ K → 1 ≤ M → 3 ≤ N →
        x ^ ε ≤ K → K ≤ 2 * x → M ≤ 2 * x → x ^ ε ≤ N → N ≤ 2 * x → K * M ≤ c₂ * N →
        ⌊K⌋₊ < L₁ → U₁ ≤ ⌊2 * K⌋₊ → 1 ≤ L₂ → U₂ ≤ ⌊2 * M⌋₊ →
        DivisorBounded B₁ α → DivisorBounded B₂ β →
        RoughSupported (z0Param x) α → RoughSupported (z0Param x) β →
        SiegelWalfiszSubintervalAt B₁ C_SW₁ K α →
        SiegelWalfiszSubintervalAt (B₁ + B₂ + 1) C_SW₂ N
          (restrictedConv (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) α β) := by
  let k₂ : ℕ := ⌈B₂⌉₊
  let Btot : ℝ := B₁ + B₂ + 1
  let ktot : ℕ := ⌈max Btot 0⌉₊
  have hThresh : ∀ A : ℝ, ∃ X₀ : ℝ, 16 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        2 ≤ z0Param x ∧
        (Real.log (4 * x)) ^ (2 * (max A 1 + (2 ^ (2 * ktot) : ℝ) + 4)) ≤ z0Param x ∧
        (Real.log (4 * x)) ^ (2 * (max A 1 + (2 ^ (2 * ktot) : ℝ) + 4)) ≤ x ^ ε := by
    intro A
    let E : ℝ := 2 * (max A 1 + (2 ^ (2 * ktot) : ℝ) + 4)
    have h1 := z0Param_eventually_ge_log_rpow (2 * E)
    have h2 : ∀ᶠ x : ℝ in atTop, (Real.log (4 * x)) ^ E ≤ x ^ ε := by
      have ho := (isLittleO_log_rpow_rpow_atTop E hε).bound (show (0 : ℝ) < (1 / 2) ^ E by positivity)
      filter_upwards [ho, eventually_ge_atTop (16 : ℝ)] with x hx hx16
      have hlog4x : Real.log (4 * x) ≤ 2 * Real.log x := by
        calc Real.log (4 * x) ≤ Real.log (x ^ 2) := Real.log_le_log (by linarith) (by nlinarith only [hx16])
          _ = 2 * Real.log x := by rw [Real.log_pow]; ring
      have hlogXpos : 0 < Real.log x := Real.log_pos (by linarith)
      have h1' : (Real.log (4 * x)) ^ E ≤ (2 : ℝ) ^ E * (Real.log x) ^ E := by
        rw [← Real.mul_rpow (by norm_num) hlogXpos.le]
        exact Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlog4x (by positivity)
      have h2' : (Real.log x) ^ E ≤ (1 / 2) ^ E * x ^ ε := by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlogXpos.le E),
          abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) ε)] using hx
      calc
        (Real.log (4 * x)) ^ E ≤ (2 : ℝ) ^ E * (Real.log x) ^ E := h1'
        _ ≤ (2 : ℝ) ^ E * ((1 / 2) ^ E * x ^ ε) := mul_le_mul_of_nonneg_left h2' (by positivity)
        _ = ((2 : ℝ) * (1 / 2)) ^ E * x ^ ε := by rw [← mul_assoc, ← Real.mul_rpow (by norm_num) (by norm_num)]
        _ = x ^ ε := by norm_num
    have hEv : ∀ᶠ x : ℝ in atTop,
        2 ≤ z0Param x ∧ (Real.log (4 * x)) ^ E ≤ z0Param x ∧ (Real.log (4 * x)) ^ E ≤ x ^ ε := by
      filter_upwards [h1, h2, eventually_ge_atTop (16 : ℝ)] with x hz hxE hx16
      have hLog2x : 2 ≤ Real.log (2 * x) := by
        have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) (show (16 : ℝ) ≤ 2 * x by linarith)
        have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
        linarith [Real.log_two_gt_d9]
      have hLog4x : Real.log (4 * x) ≤ (Real.log (2 * x)) ^ 2 := by
        have h1' : Real.log (4 * x) ≤ 2 * Real.log (2 * x) := by
          calc Real.log (4 * x) ≤ Real.log ((2 * x) ^ 2) := Real.log_le_log (by linarith) (by nlinarith only [hx16])
            _ = 2 * Real.log (2 * x) := by rw [Real.log_pow]; ring
        nlinarith only [h1', hLog2x]
      have hZpow : (Real.log (4 * x)) ^ E ≤ z0Param x := by
        have hStep : (Real.log (4 * x)) ^ E ≤ ((Real.log (2 * x)) ^ (2 : ℝ)) ^ E := by
          rw [Real.rpow_two]
          exact Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hLog4x (by positivity)
        rw [← Real.rpow_mul (by linarith)] at hStep
        exact hStep.trans (by simpa [mul_comm] using hz)
      have hz2 : 2 ≤ z0Param x := by
        have h4ge2 : (2 : ℝ) ≤ Real.log (4 * x) := hLog2x.trans (Real.log_le_log (by linarith) (by linarith))
        have hE1 : (1 : ℝ) ≤ E := by
          dsimp [E]; linarith [le_max_right A 1, show (0 : ℝ) ≤ (2 ^ (2 * ktot) : ℝ) by positivity]
        have h1' : (2 : ℝ) ≤ (Real.log (4 * x)) ^ E :=
          h4ge2.trans (by simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) hE1)
        linarith
      exact ⟨hz2, hZpow, hxE⟩
    obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hEv
    exact ⟨max 16 x₁, le_max_left _ _, fun x hx => hx₁ x ((le_max_right _ _).trans hx)⟩
  obtain ⟨X₀, hX₀16, hX₀Spec⟩ : ∃ X₀ : ℝ → ℝ, (∀ A, 16 ≤ X₀ A) ∧
      ∀ A x, X₀ A ≤ x →
        2 ≤ z0Param x ∧
        (Real.log (4 * x)) ^ (2 * (max A 1 + (2 ^ (2 * ktot) : ℝ) + 4)) ≤ z0Param x ∧
        (Real.log (4 * x)) ^ (2 * (max A 1 + (2 ^ (2 * ktot) : ℝ) + 4)) ≤ x ^ ε :=
    ⟨fun A => (hThresh A).choose, fun A => (hThresh A).choose_spec.1, fun A => (hThresh A).choose_spec.2⟩
  let A_up : ℝ → ℝ := fun A => max A 1 + (2 ^ k₂ : ℝ) + 2
  let C_big : ℝ → ℝ := fun A =>
    2 * c₂ * C_SW₁ (A_up A) * (2 / ε) ^ (A_up A) * (2 : ℝ) ^ (2 ^ k₂) +
    10 * (2 : ℝ) ^ (2 ^ (2 * ktot)) + 1
  let C_small : ℝ → ℝ := fun A =>
    4 * (Real.log (4 * X₀ A) + 1) ^ (2 ^ ktot) * (Real.log (2 * X₀ A)) ^ (max A 1) + 1
  let C_SW₂ : ℝ → ℝ := fun A => max (C_big A) (C_small A)
  have hCSW2pos : ∀ A, 0 < C_SW₂ A := fun A =>
    lt_of_lt_of_le (by
      have hA1 : 1 < A_up A := by dsimp [A_up]; linarith [le_max_right A 1, show (0 : ℝ) ≤ (2 ^ k₂ : ℝ) by positivity]
      have h1 := hCSW1 (A_up A) hA1
      dsimp [C_big]; positivity) (le_max_left _ _)
  refine ⟨C_SW₂, hCSW2pos, ?_⟩
  intro x K M N L₁ U₁ L₂ U₂ α β hx16 hK3 hM1 hN3 hKxEps hK2x hM2x hNxEps hN2x hKMc2 hL1 hU1 hL2 hU2 hDivα hDivβ hRα hRβ hSWα
    A hA1 L' U' hL' hU' d q hd1 hq1 b hcopQ
  have hmaxA : max A 1 = A := max_eq_left hA1.le
  have hdiv1 : (1 : ℝ) ≤ (d.divisors.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd d, by omega⟩⟩)
  have hlogNpos : 0 < Real.log N := Real.log_pos (by linarith)
  have hlogNge1 : 1 ≤ Real.log N := by
    have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h2 := Real.log_le_log (Real.exp_pos 1) (h1.trans hN3)
    rwa [Real.log_exp] at h2
  have hDivConv : DivisorBounded Btot (restrictedConv (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) α β) :=
    divisorBounded_restrictedConv hB1 hB2
      (fun k hk => by have : 1 ≤ ⌊K⌋₊ := Nat.le_floor (by norm_num; linarith); have := (Finset.mem_Icc.mp hk).1; omega)
      (fun m hm => by have := (Finset.mem_Icc.mp hm).1; omega) hDivα hDivβ
  by_cases hxBig : X₀ A ≤ x
  · obtain ⟨hz2, hPowZ, hPowEps⟩ := hX₀Spec A x hxBig
    rw [hmaxA] at hPowZ hPowEps
    have hlog4xGe1 : 1 ≤ Real.log (4 * x) :=
      hlogNge1.trans (Real.log_le_log (by linarith) (by linarith))
    have hLogNle4x : Real.log N ≤ Real.log (4 * x) := Real.log_le_log (by linarith) (by linarith)
    by_cases hqSmall : (q : ℝ) ≤ z0Param x
    ·
      let Mset := (Finset.Icc L₂ U₂).filter (fun m => Nat.Coprime m d ∧ IsRoughGt (z0Param x) m)
      have hSwapEq :
          (∑ n ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d),
            restrictedConv (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) α β n * apWeightC b q n) =
          ∑ m ∈ Mset, β m *
            ∑ k ∈ (Finset.Icc (max L₁ ((L' - 1) / m + 1)) (min U₁ (U' / m))).filter (fun k => Nat.Coprime k d),
              α k * apWeightC b q (k * m) := by

        have h1 :
            (∑ n ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d),
              restrictedConv (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) α β n * apWeightC b q n) =
            ∑ m ∈ Finset.Icc L₂ U₂, ∑ k ∈ Finset.Icc L₁ U₁,
              if k * m ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d) then
                α k * β m * apWeightC b q (k * m)
              else 0 := by
          dsimp [restrictedConv]
          simp_rw [Finset.sum_mul, ite_mul, zero_mul]
          rw [Finset.sum_comm]
          have hSw2 : (∑ k ∈ Finset.Icc L₁ U₁, ∑ n ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d),
                ∑ m ∈ Finset.Icc L₂ U₂, if k * m = n then α k * β m * apWeightC b q n else 0) =
              ∑ k ∈ Finset.Icc L₁ U₁, ∑ m ∈ Finset.Icc L₂ U₂,
                ∑ n ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d),
                  if k * m = n then α k * β m * apWeightC b q n else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          rw [hSw2, Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
          simp only [Finset.sum_ite_eq]
        rw [h1]
        have hFilterM :
            (∑ m ∈ Finset.Icc L₂ U₂, ∑ k ∈ Finset.Icc L₁ U₁,
              if k * m ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d) then
                α k * β m * apWeightC b q (k * m)
              else 0) =
            ∑ m ∈ Mset, ∑ k ∈ Finset.Icc L₁ U₁,
              if k * m ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d) then
                α k * β m * apWeightC b q (k * m)
              else 0 := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot => ?_
          refine Finset.sum_eq_zero fun k _ => ?_
          split_ifs with hmem
          · have hcop : Nat.Coprime m d := (Nat.coprime_mul_iff_left.mp (Finset.mem_filter.mp hmem).2).2
            have hβ0 : β m = 0 := by
              by_contra hne
              exact hnot (Finset.mem_filter.mpr ⟨hm, hcop, hRβ m hne⟩)
            rw [hβ0, mul_zero, zero_mul]
          · rfl
        rw [hFilterM]
        refine Finset.sum_congr rfl fun m hm => ?_
        obtain ⟨hmI, hmCop, _⟩ := Finset.mem_filter.mp hm
        have hm1 : 1 ≤ m := hL2.trans (Finset.mem_Icc.mp hmI).1
        have hL'1 : 1 ≤ L' := by have : 1 ≤ ⌊N⌋₊ := Nat.le_floor (by norm_num; linarith); omega
        rw [Finset.mul_sum, ← Finset.sum_filter]
        have hSetEq : (Finset.Icc L₁ U₁).filter (fun k => k * m ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d)) =
            (Finset.Icc (max L₁ ((L' - 1) / m + 1)) (min U₁ (U' / m))).filter (fun k => Nat.Coprime k d) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_Icc, max_le_iff, le_min_iff, Nat.coprime_mul_iff_left]
          constructor
          · rintro ⟨⟨hk1, hk2⟩, ⟨hkmLo, hkmHi⟩, hkCop, _⟩
            have hlo : (L' - 1) / m + 1 ≤ k := by
              have hlt : (L' - 1) / m < k := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
              omega
            have hhi : k ≤ U' / m := (Nat.le_div_iff_mul_le (by omega)).mpr hkmHi
            exact ⟨⟨⟨hk1, hlo⟩, ⟨hk2, hhi⟩⟩, hkCop⟩
          · rintro ⟨⟨⟨hk1, hlo⟩, ⟨hk2, hhi⟩⟩, hkCop⟩
            have hkmLo : L' ≤ k * m := by
              have hlt : (L' - 1) / m < k := by omega
              have := (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mp hlt
              omega
            have hkmHi : k * m ≤ U' := (Nat.le_div_iff_mul_le (by omega)).mp hhi
            exact ⟨⟨hk1, hk2⟩, ⟨hkmLo, hkmHi⟩, hkCop, hmCop⟩
        rw [hSetEq]
        refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hSwapEq]
      have hAupGt1 : 1 < A_up A := by
        dsimp [A_up]; linarith [le_max_right A 1, show (0 : ℝ) ≤ (2 ^ k₂ : ℝ) by positivity]
      have hEachM : ∀ m ∈ Mset,
          ‖β m * ∑ k ∈ (Finset.Icc (max L₁ ((L' - 1) / m + 1)) (min U₁ (U' / m))).filter (fun k => Nat.Coprime k d),
              α k * apWeightC b q (k * m)‖ ≤
          ((m.divisors.card : ℝ) ^ k₂) *
            (C_SW₁ (A_up A) * K * (d.divisors.card : ℝ) ^ (max B₁ 1) / (Real.log K) ^ (A_up A)) := by
        intro m hm
        obtain ⟨hmI, _, hmRough⟩ := Finset.mem_filter.mp hm
        have hm1 : 1 ≤ m := hL2.trans (Finset.mem_Icc.mp hmI).1
        have hcopMQ : Nat.Coprime m q := by
          refine Nat.coprime_iff_gcd_eq_one.mpr ?_
          by_contra hne1
          let r := (Nat.gcd m q).minFac
          have hrPr : r.Prime := Nat.minFac_prime hne1
          have hrGtZ : z0Param x < (r : ℝ) := hmRough r hrPr ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_left m q))
          have hrLeQ : (r : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (Nat.le_of_dvd (by omega) ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_right m q)))
          linarith
        obtain ⟨b', hcopB', hApEq⟩ := apWeightC_mul_coprime b hq1 hcopQ hcopMQ
        have hβBd : ‖β m‖ ≤ ((m.divisors.card : ℝ) ^ k₂) := by
          have hd1' : (1 : ℝ) ≤ (m.divisors.card : ℝ) := by
            exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, by omega⟩⟩)
          calc ‖β m‖ ≤ (m.divisors.card : ℝ) ^ B₂ := hDivβ m hm1
            _ ≤ (m.divisors.card : ℝ) ^ (k₂ : ℝ) := Real.rpow_le_rpow_of_exponent_le hd1' (Nat.le_ceil B₂)
            _ = (m.divisors.card : ℝ) ^ k₂ := Real.rpow_natCast _ k₂
        have hInBd : ‖∑ k ∈ (Finset.Icc (max L₁ ((L' - 1) / m + 1)) (min U₁ (U' / m))).filter (fun k => Nat.Coprime k d),
              α k * apWeightC b q (k * m)‖ ≤
            C_SW₁ (A_up A) * K * (d.divisors.card : ℝ) ^ (max B₁ 1) / (Real.log K) ^ (A_up A) := by
          have hEq : (∑ k ∈ (Finset.Icc (max L₁ ((L' - 1) / m + 1)) (min U₁ (U' / m))).filter (fun k => Nat.Coprime k d),
                α k * apWeightC b q (k * m)) =
              ∑ k ∈ (Finset.Icc (max L₁ ((L' - 1) / m + 1)) (min U₁ (U' / m))).filter (fun k => Nat.Coprime k d),
                α k * apWeightC b' q k := Finset.sum_congr rfl fun k _ => by rw [hApEq k]
          rw [hEq]
          exact hSWα (A_up A) hAupGt1 _ _ (lt_of_lt_of_le hL1 (le_max_left _ _)) ((min_le_left _ _).trans hU1)
            d q hd1 hq1 b' hcopB'
        rw [norm_mul]
        exact mul_le_mul hβBd hInBd (norm_nonneg _) (pow_nonneg (Nat.cast_nonneg _) k₂)

      have hMsum : (∑ m ∈ Mset, ((m.divisors.card : ℝ) ^ k₂)) ≤
          2 * M * (2 : ℝ) ^ (2 ^ k₂) * (Real.log (4 * x)) ^ (2 ^ k₂) := by
        have hFl1 : 1 ≤ ⌊2 * M⌋₊ := Nat.le_floor (by norm_num; linarith)
        have hSub : Mset ⊆ Finset.Icc 1 ⌊2 * M⌋₊ := fun m hm => by
          obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
          exact Finset.mem_Icc.mpr ⟨hL2.trans hlo, hhi.trans hU2⟩
        have hbd := sum_divisors_pow_le_log k₂ hFl1
        have hFlLe : (⌊2 * M⌋₊ : ℝ) ≤ 2 * M := Nat.floor_le (by linarith)
        have hLogM : Real.log (⌊2 * M⌋₊ : ℝ) + 1 ≤ 2 * Real.log (4 * x) := by
          have h1 : Real.log (⌊2 * M⌋₊ : ℝ) ≤ Real.log (4 * x) :=
            Real.log_le_log (by exact_mod_cast hFl1) (hFlLe.trans (by linarith))
          linarith
        have hLogNn : 0 ≤ Real.log (⌊2 * M⌋₊ : ℝ) + 1 := by
          have := Real.log_nonneg (show (1 : ℝ) ≤ (⌊2 * M⌋₊ : ℝ) by exact_mod_cast hFl1); linarith
        have hPow := pow_le_pow_left₀ hLogNn hLogM (2 ^ k₂)
        rw [mul_pow] at hPow
        calc
          (∑ m ∈ Mset, ((m.divisors.card : ℝ) ^ k₂))
              ≤ ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, ((m.divisors.card : ℝ) ^ k₂) :=
            Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)
          _ ≤ (⌊2 * M⌋₊ : ℝ) * (Real.log (⌊2 * M⌋₊ : ℝ) + 1) ^ (2 ^ k₂) := hbd
          _ ≤ (2 * M) * ((2 : ℝ) ^ (2 ^ k₂) * (Real.log (4 * x)) ^ (2 ^ k₂)) :=
            mul_le_mul hFlLe hPow (by positivity) (by linarith)
          _ = 2 * M * (2 : ℝ) ^ (2 ^ k₂) * (Real.log (4 * x)) ^ (2 ^ k₂) := by ring
      have hLogKge : (ε / 2) * Real.log (4 * x) ≤ Real.log K := by
        have h1 : ε * Real.log x ≤ Real.log K := by
          have := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) ε) hKxEps
          rwa [Real.log_rpow (by linarith)] at this
        have h2 : Real.log (4 * x) ≤ 2 * Real.log x := by
          calc Real.log (4 * x) ≤ Real.log (x ^ 2) := Real.log_le_log (by linarith) (by nlinarith only [hx16])
            _ = 2 * Real.log x := by rw [Real.log_pow]; ring
        nlinarith only [h1, h2, hε]
      have hLogKpos : 0 < Real.log K := Real.log_pos (by linarith)
      have hLogKpow : (ε / 2) ^ (A_up A) * (Real.log (4 * x)) ^ (A_up A) ≤ (Real.log K) ^ (A_up A) := by
        rw [← Real.mul_rpow (by positivity) (by linarith)]
        exact Real.rpow_le_rpow (by positivity) hLogKge (by linarith)
      have hInvLogK : (1 : ℝ) / (Real.log K) ^ (A_up A) ≤ (2 / ε) ^ (A_up A) / (Real.log (4 * x)) ^ (A_up A) := by
        have h1 : (1 : ℝ) / (Real.log K) ^ (A_up A) ≤
            1 / ((ε / 2) ^ (A_up A) * (Real.log (4 * x)) ^ (A_up A)) :=
          one_div_le_one_div_of_le (by positivity) hLogKpow
        have hInv : ((ε / 2) ^ (A_up A))⁻¹ = (2 / ε) ^ (A_up A) := by
          rw [← Real.inv_rpow (by positivity), inv_div]
        calc
          _ ≤ 1 / ((ε / 2) ^ (A_up A) * (Real.log (4 * x)) ^ (A_up A)) := h1
          _ = ((ε / 2) ^ (A_up A))⁻¹ / (Real.log (4 * x)) ^ (A_up A) := by
            rw [one_div, mul_inv, ← div_eq_mul_inv]
          _ = (2 / ε) ^ (A_up A) / (Real.log (4 * x)) ^ (A_up A) := by rw [hInv]
      have hLogRatio : (Real.log (4 * x)) ^ (2 ^ k₂) / (Real.log (4 * x)) ^ (A_up A) ≤ 1 / (Real.log N) ^ A := by
        rw [← Real.rpow_natCast (Real.log (4 * x)) (2 ^ k₂),
          div_le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos hlogNpos A), one_mul]
        calc
          (Real.log (4 * x)) ^ ((2 ^ k₂ : ℕ) : ℝ) * (Real.log N) ^ A
              ≤ (Real.log (4 * x)) ^ ((2 ^ k₂ : ℕ) : ℝ) * (Real.log (4 * x)) ^ A :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlogNpos.le hLogNle4x (by linarith)) (by positivity)
          _ = (Real.log (4 * x)) ^ (((2 ^ k₂ : ℕ) : ℝ) + A) := (Real.rpow_add (by linarith) _ _).symm
          _ ≤ (Real.log (4 * x)) ^ (A_up A) := by
            refine Real.rpow_le_rpow_of_exponent_le hlog4xGe1 ?_
            dsimp [A_up]; push_cast; linarith [le_max_left A 1]
      have hDivMono : (d.divisors.card : ℝ) ^ (max B₁ 1) ≤ (d.divisors.card : ℝ) ^ (max Btot 1) :=
        Real.rpow_le_rpow_of_exponent_le hdiv1 (max_le_max_right 1 (by dsimp [Btot]; linarith))
      have hCSW1pos : 0 < C_SW₁ (A_up A) := hCSW1 (A_up A) hAupGt1
      have hSumNorm := (norm_sum_le _ _).trans (Finset.sum_le_sum hEachM)
      rw [← Finset.sum_mul] at hSumNorm
      have hMain :
          (∑ m ∈ Mset, ((m.divisors.card : ℝ) ^ k₂)) *
            (C_SW₁ (A_up A) * K * (d.divisors.card : ℝ) ^ (max B₁ 1) / (Real.log K) ^ (A_up A)) ≤
          C_big A * N * (d.divisors.card : ℝ) ^ (max Btot 1) / (Real.log N) ^ A := by
        have hStep1 :
            (∑ m ∈ Mset, ((m.divisors.card : ℝ) ^ k₂)) *
              (C_SW₁ (A_up A) * K * (d.divisors.card : ℝ) ^ (max B₁ 1) / (Real.log K) ^ (A_up A)) ≤
            (2 * M * (2 : ℝ) ^ (2 ^ k₂) * (Real.log (4 * x)) ^ (2 ^ k₂)) *
              (C_SW₁ (A_up A) * K * (d.divisors.card : ℝ) ^ (max Btot 1) *
                ((2 / ε) ^ (A_up A) / (Real.log (4 * x)) ^ (A_up A))) := by
          refine mul_le_mul hMsum ?_ (by positivity) (by positivity)
          rw [div_eq_mul_one_div]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hDivMono (by positivity)) hInvLogK (by positivity) (by positivity)
        have hEq1 :
            (2 * M * (2 : ℝ) ^ (2 ^ k₂) * (Real.log (4 * x)) ^ (2 ^ k₂)) *
              (C_SW₁ (A_up A) * K * (d.divisors.card : ℝ) ^ (max Btot 1) *
                ((2 / ε) ^ (A_up A) / (Real.log (4 * x)) ^ (A_up A))) =
            (2 * C_SW₁ (A_up A) * (2 / ε) ^ (A_up A) * (2 : ℝ) ^ (2 ^ k₂)) * (K * M) *
              (d.divisors.card : ℝ) ^ (max Btot 1) *
              ((Real.log (4 * x)) ^ (2 ^ k₂) / (Real.log (4 * x)) ^ (A_up A)) := by ring
        rw [hEq1] at hStep1
        have hKMsub : (2 * C_SW₁ (A_up A) * (2 / ε) ^ (A_up A) * (2 : ℝ) ^ (2 ^ k₂)) * (K * M) ≤
            (2 * c₂ * C_SW₁ (A_up A) * (2 / ε) ^ (A_up A) * (2 : ℝ) ^ (2 ^ k₂)) * N := by
          have := mul_le_mul_of_nonneg_left hKMc2
            (show 0 ≤ 2 * C_SW₁ (A_up A) * (2 / ε) ^ (A_up A) * (2 : ℝ) ^ (2 ^ k₂) by positivity)
          linarith [show 2 * C_SW₁ (A_up A) * (2 / ε) ^ (A_up A) * (2 : ℝ) ^ (2 ^ k₂) * (c₂ * N) =
            2 * c₂ * C_SW₁ (A_up A) * (2 / ε) ^ (A_up A) * (2 : ℝ) ^ (2 ^ k₂) * N by ring]
        have hCbigLe : 2 * c₂ * C_SW₁ (A_up A) * (2 / ε) ^ (A_up A) * (2 : ℝ) ^ (2 ^ k₂) ≤ C_big A := by
          dsimp [C_big]; linarith [show (0 : ℝ) ≤ 10 * (2 : ℝ) ^ (2 ^ (2 * ktot)) + 1 by positivity]
        calc
          _ ≤ (2 * c₂ * C_SW₁ (A_up A) * (2 / ε) ^ (A_up A) * (2 : ℝ) ^ (2 ^ k₂)) * N *
                (d.divisors.card : ℝ) ^ (max Btot 1) *
                ((Real.log (4 * x)) ^ (2 ^ k₂) / (Real.log (4 * x)) ^ (A_up A)) :=
            hStep1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKMsub (by positivity)) (by positivity))
          _ ≤ C_big A * N * (d.divisors.card : ℝ) ^ (max Btot 1) * (1 / (Real.log N) ^ A) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCbigLe (by linarith)) (by positivity))
              hLogRatio (by positivity) (by positivity)
          _ = C_big A * N * (d.divisors.card : ℝ) ^ (max Btot 1) / (Real.log N) ^ A := by ring
      exact (hSumNorm.trans hMain).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) (by positivity))
        (by positivity))
    ·
      have hqGtZ : z0Param x < (q : ℝ) := lt_of_not_ge hqSmall
      have h1 := norm_apWeightC_sum_large_q_le (B₀ := Btot) (d := d) (b := b) hN3 hL' hU' hq1 hDivConv
      have hRtZ : (Real.log (4 * x)) ^ (A + (2 ^ (2 * ktot) : ℝ) + 4) ≤ Real.sqrt (z0Param x) := by
        have h1' := Real.sqrt_le_sqrt hPowZ
        have h2' : (Real.log (4 * x)) ^ (A + (2 ^ (2 * ktot) : ℝ) + 4) =
            Real.sqrt ((Real.log (4 * x)) ^ (2 * (A + (2 ^ (2 * ktot) : ℝ) + 4))) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]; congr 1; ring
        linarith
      have hRtQ : (Real.log (4 * x)) ^ (A + (2 ^ (2 * ktot) : ℝ) + 4) ≤ Real.sqrt (q : ℝ) :=
        hRtZ.trans (Real.sqrt_le_sqrt hqGtZ.le)
      have hRtN : (Real.log (4 * x)) ^ (A + (2 ^ (2 * ktot) : ℝ) + 4) ≤ Real.sqrt N := by
        have h1' := Real.sqrt_le_sqrt (hPowEps.trans hNxEps)
        have h2' : (Real.log (4 * x)) ^ (A + (2 ^ (2 * ktot) : ℝ) + 4) =
            Real.sqrt ((Real.log (4 * x)) ^ (2 * (A + (2 ^ (2 * ktot) : ℝ) + 4))) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]; congr 1; ring
        linarith
      have hLogAdd : Real.log (2 * N) + 1 ≤ 2 * Real.log (4 * x) := by
        have hle : Real.log (2 * N) ≤ Real.log (4 * x) := Real.log_le_log (by linarith) (by linarith)
        linarith
      have hLogPow : (Real.log (2 * N) + 1) ^ (2 ^ (2 * ktot)) ≤
          (2 : ℝ) ^ (2 ^ (2 * ktot)) * (Real.log (4 * x)) ^ (2 ^ (2 * ktot)) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * N by linarith)]) hLogAdd _
      have hT1 : 6 * N / Real.sqrt (q : ℝ) ≤ 6 * N / (Real.log (4 * x)) ^ (A + (2 ^ (2 * ktot) : ℝ) + 4) :=
        div_le_div_of_nonneg_left (by linarith) (by positivity) hRtQ
      have hT2 : 4 * Real.sqrt N ≤ 4 * N / (Real.log (4 * x)) ^ (A + (2 ^ (2 * ktot) : ℝ) + 4) := by
        rw [le_div_iff₀ (by positivity)]
        have hSq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (by linarith)
        calc 4 * Real.sqrt N * (Real.log (4 * x)) ^ (A + (2 ^ (2 * ktot) : ℝ) + 4)
            ≤ 4 * Real.sqrt N * Real.sqrt N := mul_le_mul_of_nonneg_left hRtN (by positivity)
          _ = 4 * N := by rw [mul_assoc, hSq]
      have hSum10 : 6 * N / Real.sqrt (q : ℝ) + 4 * Real.sqrt N ≤
          10 * N / (Real.log (4 * x)) ^ (A + (2 ^ (2 * ktot) : ℝ) + 4) := by
        linarith [show 6 * N / (Real.log (4 * x)) ^ (A + (2 ^ (2 * ktot) : ℝ) + 4) +
            4 * N / (Real.log (4 * x)) ^ (A + (2 ^ (2 * ktot) : ℝ) + 4) =
          10 * N / (Real.log (4 * x)) ^ (A + (2 ^ (2 * ktot) : ℝ) + 4) by ring]
      have hLogRatio : (Real.log (4 * x)) ^ (2 ^ (2 * ktot)) /
          (Real.log (4 * x)) ^ (A + (2 ^ (2 * ktot) : ℝ) + 4) ≤ 1 / (Real.log N) ^ A := by
        rw [← Real.rpow_natCast (Real.log (4 * x)) (2 ^ (2 * ktot)),
          div_le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos hlogNpos A), one_mul]
        calc
          (Real.log (4 * x)) ^ ((2 ^ (2 * ktot) : ℕ) : ℝ) * (Real.log N) ^ A
              ≤ (Real.log (4 * x)) ^ ((2 ^ (2 * ktot) : ℕ) : ℝ) * (Real.log (4 * x)) ^ A :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlogNpos.le hLogNle4x (by linarith)) (by positivity)
          _ = (Real.log (4 * x)) ^ (((2 ^ (2 * ktot) : ℕ) : ℝ) + A) := (Real.rpow_add (by linarith) _ _).symm
          _ ≤ (Real.log (4 * x)) ^ (A + (2 ^ (2 * ktot) : ℝ) + 4) := by
            refine Real.rpow_le_rpow_of_exponent_le hlog4xGe1 ?_
            push_cast; linarith
      have hCbigLe : 10 * (2 : ℝ) ^ (2 ^ (2 * ktot)) ≤ C_big A := by
        have hA1 : 1 < A_up A := by dsimp [A_up]; linarith [le_max_right A 1, show (0 : ℝ) ≤ (2 ^ k₂ : ℝ) by positivity]
        have h1' := hCSW1 (A_up A) hA1
        dsimp [C_big]; linarith [show (0 : ℝ) ≤ 2 * c₂ * C_SW₁ (A_up A) * (2 / ε) ^ (A_up A) * (2 : ℝ) ^ (2 ^ k₂) by positivity]
      have hDivGe1 : (1 : ℝ) ≤ (d.divisors.card : ℝ) ^ (max Btot 1) :=
        Real.one_le_rpow hdiv1 (by positivity)
      have hLog2Nnn : 0 ≤ Real.log (2 * N) + 1 := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * N by linarith only [hN3]); linarith only [this]
      have hCbigNn : 0 ≤ C_big A * N := mul_nonneg (lt_of_lt_of_le (by positivity) hCbigLe).le (by linarith only [hN3])
      calc
        _ ≤ (6 * N / Real.sqrt (q : ℝ) + 4 * Real.sqrt N) * (Real.log (2 * N) + 1) ^ (2 ^ (2 * ktot)) := h1
        _ ≤ (10 * N / (Real.log (4 * x)) ^ (A + (2 ^ (2 * ktot) : ℝ) + 4)) *
              ((2 : ℝ) ^ (2 ^ (2 * ktot)) * (Real.log (4 * x)) ^ (2 ^ (2 * ktot))) :=
          mul_le_mul hSum10 hLogPow (pow_nonneg hLog2Nnn _)
            (div_nonneg (by linarith only [hN3]) (Real.rpow_nonneg (by linarith only [hlog4xGe1]) _))
        _ = (10 * (2 : ℝ) ^ (2 ^ (2 * ktot))) * N *
              ((Real.log (4 * x)) ^ (2 ^ (2 * ktot)) / (Real.log (4 * x)) ^ (A + (2 ^ (2 * ktot) : ℝ) + 4)) := by ring
        _ ≤ C_big A * N * (1 / (Real.log N) ^ A) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hCbigLe (by linarith only [hN3])) hLogRatio
            (div_nonneg (pow_nonneg (by linarith only [hlog4xGe1]) _) (Real.rpow_nonneg (by linarith only [hlog4xGe1]) _))
            hCbigNn
        _ = C_big A * N / (Real.log N) ^ A := by ring
        _ ≤ C_big A * N * (d.divisors.card : ℝ) ^ (max Btot 1) / (Real.log N) ^ A := by
          refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hlogNpos.le A)
          nlinarith only [hDivGe1, hCbigNn]
        _ ≤ C_SW₂ A * N * (d.divisors.card : ℝ) ^ (max Btot 1) / (Real.log N) ^ A :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith only [hN3]))
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (Real.rpow_nonneg hlogNpos.le A)
  ·
    have hxLt : x < X₀ A := lt_of_not_ge hxBig
    have hFl2N1 : 1 ≤ ⌊2 * N⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hFl2Nle : (⌊2 * N⌋₊ : ℝ) ≤ 2 * N := Nat.floor_le (by linarith)
    have hSub : (Finset.Icc L' U').filter (fun n => Nat.Coprime n d) ⊆ Finset.Icc 1 ⌊2 * N⌋₊ := by
      intro n hn
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      have hfl : 1 ≤ ⌊N⌋₊ := Nat.le_floor (by norm_num; linarith)
      exact Finset.mem_Icc.mpr ⟨by omega, hhi.trans hU'⟩
    have hAp2 : ∀ n, ‖apWeightC b q n‖ ≤ 2 := fun n => by
      have hphi1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
      have h1 := norm_apWeightC_le b q n
      have h2 : (1 : ℝ) / (q.totient : ℝ) ≤ 1 := div_le_one_of_le₀ hphi1 (by positivity)
      have h3 : (if (q : ℤ) ∣ ((n : ℤ) - b) then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      linarith
    have hEach : ∀ n ∈ Finset.Icc 1 ⌊2 * N⌋₊,
        ‖restrictedConv (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) α β n * apWeightC b q n‖ ≤
        2 * ((n.divisors.card : ℝ) ^ ktot) := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hd1' : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
        exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩⟩)
      have hConv : ‖restrictedConv (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) α β n‖ ≤ ((n.divisors.card : ℝ) ^ ktot) := by
        calc _ ≤ (n.divisors.card : ℝ) ^ Btot := hDivConv n hn1
          _ ≤ (n.divisors.card : ℝ) ^ (ktot : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hd1' ((le_max_left Btot 0).trans (Nat.le_ceil _))
          _ = (n.divisors.card : ℝ) ^ ktot := Real.rpow_natCast _ ktot
      rw [norm_mul]
      calc _ ≤ ((n.divisors.card : ℝ) ^ ktot) * 2 := mul_le_mul hConv (hAp2 n) (norm_nonneg _) (pow_nonneg (Nat.cast_nonneg _) ktot)
        _ = 2 * ((n.divisors.card : ℝ) ^ ktot) := mul_comm _ _
    have hLogLe1 : Real.log (⌊2 * N⌋₊ : ℝ) + 1 ≤ Real.log (4 * X₀ A) + 1 := by
      have h1 := Real.log_le_log (by exact_mod_cast hFl2N1) (show (⌊2 * N⌋₊ : ℝ) ≤ 4 * X₀ A by linarith only [hFl2Nle, hN2x, hxLt])
      linarith only [h1]
    have hLogNn : 0 ≤ Real.log (⌊2 * N⌋₊ : ℝ) + 1 := by
      have h1 := Real.log_nonneg (show (1 : ℝ) ≤ (⌊2 * N⌋₊ : ℝ) by exact_mod_cast hFl2N1)
      linarith only [h1]
    have hTriv : ‖∑ n ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d),
          restrictedConv (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) α β n * apWeightC b q n‖ ≤
        4 * N * (Real.log (4 * X₀ A) + 1) ^ (2 ^ ktot) := by
      calc
        _ ≤ ∑ n ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d),
              ‖restrictedConv (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) α β n * apWeightC b q n‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊, 2 * ((n.divisors.card : ℝ) ^ ktot) :=
          (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => norm_nonneg _)).trans (Finset.sum_le_sum hEach)
        _ = 2 * ∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊, ((n.divisors.card : ℝ) ^ ktot) := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * ((⌊2 * N⌋₊ : ℝ) * (Real.log (⌊2 * N⌋₊ : ℝ) + 1) ^ (2 ^ ktot)) :=
          mul_le_mul_of_nonneg_left (sum_divisors_pow_le_log ktot hFl2N1) (by norm_num)
        _ ≤ 2 * ((2 * N) * (Real.log (4 * X₀ A) + 1) ^ (2 ^ ktot)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hFl2Nle (pow_le_pow_left₀ hLogNn hLogLe1 _) (pow_nonneg hLogNn _) (by linarith only [hN3])) (by norm_num)
        _ = 4 * N * (Real.log (4 * X₀ A) + 1) ^ (2 ^ ktot) := by ring
    refine hTriv.trans ?_
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogNpos A)]
    have hLogNle : Real.log N ≤ Real.log (2 * X₀ A) := Real.log_le_log (by linarith only [hN3]) (by linarith only [hN2x, hxLt])
    have hPowN : (Real.log N) ^ A ≤ (Real.log (2 * X₀ A)) ^ A :=
      Real.rpow_le_rpow hlogNpos.le hLogNle (by linarith only [hA1])
    have hCsm : 4 * (Real.log (4 * X₀ A) + 1) ^ (2 ^ ktot) * (Real.log (2 * X₀ A)) ^ A ≤ C_SW₂ A := by
      have h1 : C_small A ≤ C_SW₂ A := le_max_right _ _
      dsimp [C_small] at h1; rw [hmaxA] at h1; linarith only [h1]
    have hDivGe1 : (1 : ℝ) ≤ (d.divisors.card : ℝ) ^ (max Btot 1) :=
      Real.one_le_rpow hdiv1 (le_trans zero_le_one (le_max_right Btot 1))
    have hLogX0nn : 0 ≤ Real.log (4 * X₀ A) + 1 := by
      have h1 := Real.log_nonneg (show (1 : ℝ) ≤ 4 * X₀ A by linarith only [hX₀16 A])
      linarith only [h1]
    calc
      4 * N * (Real.log (4 * X₀ A) + 1) ^ (2 ^ ktot) * (Real.log N) ^ A
          ≤ 4 * N * (Real.log (4 * X₀ A) + 1) ^ (2 ^ ktot) * (Real.log (2 * X₀ A)) ^ A :=
        mul_le_mul_of_nonneg_left hPowN (mul_nonneg (by linarith only [hN3]) (pow_nonneg hLogX0nn _))
      _ = (4 * (Real.log (4 * X₀ A) + 1) ^ (2 ^ ktot) * (Real.log (2 * X₀ A)) ^ A) * N := by ring
      _ ≤ C_SW₂ A * N := mul_le_mul_of_nonneg_right hCsm (by linarith only [hN3])
      _ ≤ C_SW₂ A * N * (d.divisors.card : ℝ) ^ (max Btot 1) := by
        have hnn : 0 ≤ C_SW₂ A * N := mul_nonneg (hCSW2pos A).le (by linarith only [hN3])
        nlinarith only [hDivGe1, hnn]

end

end Conjectures.Goldbach.Maynard11over21
