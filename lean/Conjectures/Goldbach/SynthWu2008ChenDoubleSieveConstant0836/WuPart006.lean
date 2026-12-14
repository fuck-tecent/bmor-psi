import Mathlib

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryPrimeSupport

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open scoped BigOperators

def supportedPart (n d : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => p ∣ d), p ^ n.factorization p

def coprimePart (n d : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => ¬p ∣ d), p ^ n.factorization p

theorem supportedPart_pos (n d : ℕ) : 0 < supportedPart n d := by
  apply Nat.pos_of_ne_zero
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero

theorem coprimePart_pos (n d : ℕ) : 0 < coprimePart n d := by
  apply Nat.pos_of_ne_zero
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero

theorem supportedPart_mul_coprimePart {n : ℕ} (hn : 0 < n) (d : ℕ) :
    supportedPart n d * coprimePart n d = n := by
  rw [supportedPart, coprimePart, Finset.prod_filter_mul_prod_filter_not]
  exact (Nat.prod_primeFactors_pow_factorization (Nat.ne_of_gt hn)).symm

theorem supportedPart_dvd {n : ℕ} (hn : 0 < n) (d : ℕ) :
    supportedPart n d ∣ n :=
  ⟨coprimePart n d, (supportedPart_mul_coprimePart hn d).symm⟩

theorem prime_dvd_supportedPart {n d p : ℕ} (hp : p.Prime)
    (hps : p ∣ supportedPart n d) : p ∣ d := by
  obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hps
  obtain ⟨hqn, hqd⟩ := Finset.mem_filter.mp hq
  have heq : p = q :=
    (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hqn)).mp
      (hp.dvd_of_dvd_pow hpq)
  exact heq ▸ hqd

theorem prime_dvd_coprimePart_not_dvd {n d p : ℕ} (hp : p.Prime)
    (hpt : p ∣ coprimePart n d) : ¬p ∣ d := by
  obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpt
  obtain ⟨hqn, hqd⟩ := Finset.mem_filter.mp hq
  have heq : p = q :=
    (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hqn)).mp
      (hp.dvd_of_dvd_pow hpq)
  exact heq ▸ hqd

theorem coprimePart_coprime (n d : ℕ) : (coprimePart n d).Coprime d := by
  by_contra h
  obtain ⟨p, hp, hpt, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact prime_dvd_coprimePart_not_dvd hp hpt hpd

theorem coprime_of_prime_support {u d s : ℕ} (hu : u.Coprime d)
    (hs : ∀ p : ℕ, p.Prime → p ∣ s → p ∣ d) : u.Coprime s := by
  by_contra h
  obtain ⟨p, hp, hpu, hps⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpu, hs p hp hps⟩) hu

theorem dvd_supportedPart_of_prime_support {n d s : ℕ} (hn : 0 < n)
    (hsn : s ∣ n) (hs : ∀ p : ℕ, p.Prime → p ∣ s → p ∣ d) :
    s ∣ supportedPart n d := by
  have hst : s.Coprime (coprimePart n d) :=
    (coprime_of_prime_support (coprimePart_coprime n d) hs).symm
  apply hst.dvd_mul_right.mp
  rwa [supportedPart_mul_coprimePart hn d]

theorem prime_support_split_unique {n d s t : ℕ} (hn : 0 < n)
    (hst : s * t = n) (hs : ∀ p : ℕ, p.Prime → p ∣ s → p ∣ d)
    (ht : t.Coprime d) : s = supportedPart n d ∧ t = coprimePart n d := by
  have hs_le : s ∣ supportedPart n d :=
    dvd_supportedPart_of_prime_support hn ⟨t, hst.symm⟩ hs
  have hsc : (supportedPart n d).Coprime t :=
    (coprime_of_prime_support ht
      (fun _ hp hps => prime_dvd_supportedPart hp hps)).symm
  have hs_ge : supportedPart n d ∣ s := by
    apply hsc.dvd_mul_right.mp
    rw [hst]
    exact supportedPart_dvd hn d
  have hs_eq : s = supportedPart n d := Nat.dvd_antisymm hs_le hs_ge
  refine ⟨hs_eq, ?_⟩
  apply Nat.mul_left_cancel (supportedPart_pos n d)
  rw [supportedPart_mul_coprimePart hn d, ← hs_eq]
  exact hst

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDivisorMean

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open Finset

def fouvryTau (k : ℕ) : ArithmeticFunction ℕ := ArithmeticFunction.zeta ^ k

@[simp] theorem fouvryTau_zero (k : ℕ) : fouvryTau k 0 = 0 :=
  ArithmeticFunction.map_zero

theorem fouvryTau_multiplicative (k : ℕ) : (fouvryTau k).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.pow

@[simp] theorem fouvryTau_one (k : ℕ) : fouvryTau k 1 = 1 :=
  (fouvryTau_multiplicative k).map_one

theorem fouvryTau_order_one {n : ℕ} (hn : n ≠ 0) : fouvryTau 1 n = 1 := by
  simp [fouvryTau, ArithmeticFunction.zeta_apply, hn]

theorem fouvryTau_succ (k n : ℕ) :
    fouvryTau (k + 1) n = ∑ d ∈ n.divisors, fouvryTau k d := by
  exact ArithmeticFunction.coe_mul_zeta_apply (f := fouvryTau k)

theorem fouvryTau_two (n : ℕ) : fouvryTau 2 n = n.divisors.card := by
  rw [show 2 = 1 + 1 from rfl, fouvryTau_succ]
  trans ∑ _d ∈ n.divisors, 1
  · exact sum_congr rfl (fun d hd => fouvryTau_order_one (Nat.pos_of_mem_divisors hd).ne')
  · simp

theorem fouvryTau_prime_pow {p : ℕ} (hp : p.Prime) (k a : ℕ) :
    fouvryTau k (p ^ a) = k.multichoose a := by
  induction k generalizing a with
  | zero =>
    cases a with
    | zero => simp
    | succ a =>
      simp [fouvryTau, hp.ne_one]
  | succ k ih =>
    rw [fouvryTau_succ, Nat.sum_divisors_prime_pow hp]
    simp_rw [ih]
    rw [Nat.sum_range_multichoose, Nat.multichoose_eq]
    rw [show k + 1 + a - 1 = a + k by omega]
    exact Nat.choose_symm_of_eq_add (by omega)

private theorem wu1448_multichoose_step (k a : ℕ) :
    k.multichoose (a + 1) * (a + 1) = k.multichoose a * (k + a) := by
  cases k with
  | zero => cases a <;> simp
  | succ k =>
    simp only [Nat.multichoose_eq]
    rw [show k + 1 + (a + 1) - 1 = k + a + 1 by omega,
      show k + 1 + a - 1 = k + a by omega,
      show k + 1 + a = k + a + 1 by omega]
    exact (Nat.add_one_mul_choose_eq (k + a) a).symm.trans (Nat.mul_comm _ _)

private theorem wu1448_multichoose_mul_le (k l a : ℕ) :
    k.multichoose a * l.multichoose a ≤ (k * l).multichoose a := by
  cases k with
  | zero => cases a <;> simp
  | succ k =>
    cases l with
    | zero => cases a <;> simp
    | succ l =>
    induction a with
    | zero => simp
    | succ a ih =>
      have hstep := wu1448_multichoose_step (k + 1) a
      have hstep' := wu1448_multichoose_step (l + 1) a
      have hstep'' := wu1448_multichoose_step ((k + 1) * (l + 1)) a
      have hratio : (k + 1 + a) * (l + 1 + a) ≤
          ((k + 1) * (l + 1) + a) * (a + 1) := by
        nlinarith [Nat.zero_le (a * k * l)]
      apply le_of_mul_le_mul_right (a := (a + 1) ^ 2) _ (by positivity)
      calc
        (k + 1).multichoose (a + 1) * (l + 1).multichoose (a + 1) * (a + 1) ^ 2 =
            ((k + 1).multichoose a * (l + 1).multichoose a) *
              ((k + 1 + a) * (l + 1 + a)) := by
              calc
                _ = ((k + 1).multichoose (a + 1) * (a + 1)) *
                    ((l + 1).multichoose (a + 1) * (a + 1)) := by ring
                _ = _ := by rw [hstep, hstep']; ring
        _ ≤ ((k + 1) * (l + 1)).multichoose a *
            (((k + 1) * (l + 1) + a) * (a + 1)) := Nat.mul_le_mul ih hratio
        _ = ((k + 1) * (l + 1)).multichoose (a + 1) * (a + 1) ^ 2 := by
              rw [← mul_assoc, ← hstep'']
              ring
        _ ≤ _ := le_rfl

theorem fouvryTau_mul_le (k l n : ℕ) :
    fouvryTau k n * fouvryTau l n ≤ fouvryTau (k * l) n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  rw [(fouvryTau_multiplicative k).multiplicative_factorization _ hn,
    (fouvryTau_multiplicative l).multiplicative_factorization _ hn,
    (fouvryTau_multiplicative (k * l)).multiplicative_factorization _ hn]
  simp only [Finsupp.prod, Nat.support_factorization]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  intro p hp
  simp only [fouvryTau_prime_pow (Nat.prime_of_mem_primeFactors hp)]
  exact wu1448_multichoose_mul_le _ _ _

theorem fouvryTau_sq_le (k n : ℕ) : fouvryTau k n ^ 2 ≤ fouvryTau (k ^ 2) n := by
  simpa only [pow_two] using fouvryTau_mul_le k k n

theorem fouvryTau_pow_le (k r : ℕ) {n : ℕ} (hn : n ≠ 0) :
    fouvryTau k n ^ r ≤ fouvryTau (k ^ r) n := by
  induction r with
  | zero => simp [fouvryTau_order_one hn]
  | succ r ih =>
    calc
      _ = fouvryTau k n ^ r * fouvryTau k n := pow_succ _ _
      _ ≤ fouvryTau (k ^ r) n * fouvryTau k n := Nat.mul_le_mul_right _ ih
      _ ≤ fouvryTau (k ^ r * k) n := fouvryTau_mul_le _ _ _
      _ = _ := by rw [pow_succ]

theorem le_totient_mul_fouvryTau_two (n : ℕ) :
    n ≤ n.totient * fouvryTau 2 n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  calc
    n = ∑ d ∈ n.divisors, d.totient := (Nat.sum_totient n).symm
    _ ≤ ∑ _d ∈ n.divisors, n.totient := by
      apply sum_le_sum
      intro d hd
      exact Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn))
        (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    _ = n.totient * fouvryTau 2 n := by simp [fouvryTau_two, Nat.mul_comm]

theorem fouvryTau_div_totient_le (k n : ℕ) :
    (fouvryTau k n : ℝ) / n.totient ≤ (fouvryTau (2 * k) n : ℝ) / n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hφpos : (0 : ℝ) < n.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  have hbound : (n : ℝ) ≤ (n.totient : ℝ) * fouvryTau 2 n := by
    exact_mod_cast le_totient_mul_fouvryTau_two n
  have hprod : (fouvryTau 2 n : ℝ) * fouvryTau k n ≤ fouvryTau (2 * k) n := by
    exact_mod_cast fouvryTau_mul_le 2 k n
  apply (div_le_div_iff₀ hφpos hnpos).mpr
  calc
    (fouvryTau k n : ℝ) * n ≤
        (fouvryTau k n : ℝ) * (n.totient * (fouvryTau 2 n : ℝ)) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = ((fouvryTau 2 n : ℝ) * fouvryTau k n) * n.totient := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hprod hφpos.le

private noncomputable def wu1448_reciprocalSum (N : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 N, (d : ℝ)⁻¹

private theorem wu1448_reciprocalSum_nonneg (N : ℕ) : 0 ≤ wu1448_reciprocalSum N :=
  Finset.sum_nonneg (fun _ _ => by positivity)

private theorem wu1448_reciprocalSum_mono {M N : ℕ} (h : M ≤ N) :
    wu1448_reciprocalSum M ≤ wu1448_reciprocalSum N :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right h)
    (fun _ _ _ => by positivity)

private theorem wu1448_reciprocalSum_le_log (N : ℕ) :
    wu1448_reciprocalSum N ≤ 1 + Real.log N := by
  convert harmonic_le_one_add_log N using 1
  have heq : Ioc 0 N = Icc 1 N := by ext; simp only [mem_Ioc, mem_Icc]; omega
  simp [wu1448_reciprocalSum, harmonic_eq_sum_Icc, heq]

private noncomputable def wu1448_reciprocalTau (k : ℕ) : ArithmeticFunction ℝ where
  toFun n := (fouvryTau k n : ℝ) / n
  map_zero' := by simp

private theorem wu1448_reciprocalTau_succ (k : ℕ) :
    wu1448_reciprocalTau (k + 1) = wu1448_reciprocalTau k * wu1448_reciprocalTau 1 := by
  ext n
  change (fouvryTau (k + 1) n : ℝ) / n = _
  rw [show fouvryTau (k + 1) = fouvryTau k * fouvryTau 1 by
    change ArithmeticFunction.zeta ^ (k + 1) =
      ArithmeticFunction.zeta ^ k * ArithmeticFunction.zeta ^ 1
    rw [pow_one, pow_succ]]
  rw [ArithmeticFunction.mul_apply, Nat.cast_sum, sum_div, ArithmeticFunction.mul_apply]
  apply sum_congr rfl
  intro d hd
  have heq : (n : ℝ) = (d.1 : ℝ) * d.2 := by
    exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hd).1.symm
  change ((fouvryTau k d.1 * fouvryTau 1 d.2 : ℕ) : ℝ) / n =
    ((fouvryTau k d.1 : ℝ) / d.1) * ((fouvryTau 1 d.2 : ℝ) / d.2)
  rw [heq, Nat.cast_mul, div_mul_div_comm]

private theorem wu1448_sum_reciprocalTau_le (k N : ℕ) :
    (∑ n ∈ Ioc 0 N, wu1448_reciprocalTau k n) ≤ wu1448_reciprocalSum N ^ k := by
  induction k with
  | zero =>
    simp only [wu1448_reciprocalTau, fouvryTau, pow_zero, ArithmeticFunction.one_apply]
    simp [ite_div]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [wu1448_reciprocalTau_succ, ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter]
    calc
      _ ≤ ∑ d ∈ Ioc 0 N ×ˢ Ioc 0 N, wu1448_reciprocalTau k d.1 * wu1448_reciprocalTau 1 d.2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun d _ _ => by
            change 0 ≤ ((fouvryTau k d.1 : ℝ) / d.1) *
              ((fouvryTau 1 d.2 : ℝ) / d.2)
            positivity)
      _ = (∑ d ∈ Ioc 0 N, wu1448_reciprocalTau k d) * wu1448_reciprocalSum N := by
        rw [sum_product, wu1448_reciprocalSum, sum_mul_sum]
        apply sum_congr rfl
        intro d _
        apply sum_congr rfl
        intro e he
        change _ * ((fouvryTau 1 e : ℝ) / e) = _ * (e : ℝ)⁻¹
        rw [fouvryTau_order_one (mem_Ioc.mp he).1.ne', Nat.cast_one, one_div]
      _ ≤ wu1448_reciprocalSum N ^ (k + 1) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right ih (wu1448_reciprocalSum_nonneg _)

theorem sum_fouvryTau_div_le_real (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ) / n) ≤ (1 + Real.log x) ^ k := by
  have heq : wu1448_reciprocalSum ⌊x⌋₊ = (harmonic ⌊x⌋₊ : ℝ) := by
    have hI : Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ := by
      ext; simp only [mem_Ioc, mem_Icc]; omega
    simp [wu1448_reciprocalSum, harmonic_eq_sum_Icc, hI]
  exact (wu1448_sum_reciprocalTau_le k ⌊x⌋₊).trans
    (pow_le_pow_left₀ (wu1448_reciprocalSum_nonneg _)
      (heq ▸ harmonic_floor_le_one_add_log x hx) _)

theorem sum_fouvryTau_div_totient_le_real (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ) / n.totient) ≤
      (1 + Real.log x) ^ (2 * k) := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau (2 * k) n : ℝ) / n :=
      sum_le_sum (fun n _ => fouvryTau_div_totient_le k n)
    _ ≤ _ := sum_fouvryTau_div_le_real _ hx

private theorem wu1448_sum_fouvryTau_le_harmonic (k N : ℕ) :
    (∑ n ∈ Ioc 0 N, (fouvryTau (k + 1) n : ℝ)) ≤
      N * wu1448_reciprocalSum N ^ k := by
  induction k generalizing N with
  | zero =>
    simp only [zero_add, pow_zero, mul_one]
    have : ∑ n ∈ Ioc 0 N, fouvryTau 1 n = N := by
      simpa [fouvryTau] using ArithmeticFunction.sum_Ioc_zeta N
    exact_mod_cast this.le
  | succ k ih =>
    have hrec : ∑ n ∈ Ioc 0 N, fouvryTau (k + 1 + 1) n =
        ∑ d ∈ Ioc 0 N, ∑ n ∈ Ioc 0 (N / d), fouvryTau (k + 1) n := by
      change (∑ n ∈ Ioc 0 N,
        (ArithmeticFunction.zeta ^ (k + 1 + 1)) n) = _
      rw [pow_succ', ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
      apply sum_congr rfl
      intro d hd
      rw [ArithmeticFunction.zeta_apply_ne (mem_Ioc.mp hd).1.ne', one_mul]
      rfl
    rw [show (∑ n ∈ Ioc 0 N, (fouvryTau (k + 1 + 1) n : ℝ)) =
        ∑ d ∈ Ioc 0 N, ∑ n ∈ Ioc 0 (N / d), (fouvryTau (k + 1) n : ℝ) by
          exact_mod_cast hrec]
    calc
      _ ≤ ∑ d ∈ Ioc 0 N, (N / d : ℕ) * wu1448_reciprocalSum (N / d) ^ k :=
        sum_le_sum (fun d _ => ih (N / d))
      _ ≤ ∑ d ∈ Ioc 0 N, ((N : ℝ) / d) * wu1448_reciprocalSum N ^ k := by
        apply sum_le_sum
        intro d hd
        apply mul_le_mul
        · exact Nat.cast_div_le
        · exact pow_le_pow_left₀ (wu1448_reciprocalSum_nonneg _) (wu1448_reciprocalSum_mono (Nat.div_le_self _ _)) _
        · exact pow_nonneg (wu1448_reciprocalSum_nonneg _) _
        · positivity
      _ = N * wu1448_reciprocalSum N ^ (k + 1) := by
        simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum, wu1448_reciprocalSum, pow_succ]
        ring

theorem sum_fouvryTau_le (k N : ℕ) :
    (∑ n ∈ Ioc 0 N, (fouvryTau (k + 1) n : ℝ)) ≤
      N * (1 + Real.log N) ^ k := by
  refine (wu1448_sum_fouvryTau_le_harmonic k N).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (wu1448_reciprocalSum_nonneg _) (wu1448_reciprocalSum_le_log _) _) (by positivity)

theorem sum_fouvryTau_le_real {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ)) ≤
      x * (1 + Real.log x) ^ (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hfloor : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hlog : 1 + Real.log (⌊x⌋₊ : ℝ) ≤ 1 + Real.log x := by
    have := Real.log_le_log (by exact_mod_cast (show 0 < ⌊x⌋₊ by omega))
      (Nat.floor_le (by linarith : 0 ≤ x))
    linarith
  have hnonneg : 0 ≤ 1 + Real.log (⌊x⌋₊ : ℝ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ ⌊x⌋₊ by exact_mod_cast hfloor)
    linarith
  simpa only [Nat.succ_sub_one] using
    (sum_fouvryTau_le j ⌊x⌋₊).trans
      (mul_le_mul (Nat.floor_le (by linarith)) (pow_le_pow_left₀ hnonneg hlog j)
        (pow_nonneg hnonneg j) (by linarith : 0 ≤ x))

theorem sum_fouvryTau_pow_le_real {k : ℕ} (hk : 1 ≤ k) (r : ℕ)
    {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ) ^ r) ≤
      x * (1 + Real.log x) ^ (k ^ r - 1) := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau (k ^ r) n : ℝ) := by
      apply sum_le_sum
      intro n hn
      exact_mod_cast fouvryTau_pow_le k r (mem_Ioc.mp hn).1.ne'
    _ ≤ _ := sum_fouvryTau_le_real (Nat.one_le_pow r k hk) hx

theorem sum_fouvryTau_sq_le_real {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ) ^ 2) ≤
      x * (1 + Real.log x) ^ (k ^ 2 - 1) := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau (k ^ 2) n : ℝ) := by
      apply sum_le_sum
      intro n _
      exact_mod_cast fouvryTau_sq_le k n
    _ ≤ _ := sum_fouvryTau_le_real (by nlinarith) hx

theorem sum_alpha_sq_le_fouvryTau {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 1 ≤ x)
    (S : Finset ℕ) (hS : S ⊆ Ioc 0 ⌊x⌋₊) (α : ℕ → ℝ)
    (hα : ∀ n ∈ S, |α n| ≤ (fouvryTau k n : ℝ)) :
    (∑ n ∈ S, α n ^ 2) ≤ x * (1 + Real.log x) ^ (k ^ 2 - 1) := by
  calc
    _ ≤ ∑ n ∈ S, (fouvryTau k n : ℝ) ^ 2 := by
      apply sum_le_sum
      intro n hn
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (α n)) (hα n hn) 2
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := sum_fouvryTau_sq_le_real hk hx

theorem sum_alpha_sq_dyadic_le {k : ℕ} (hk : 1 ≤ k) {M : ℝ} (hM : 1 ≤ M)
    (S : Finset ℕ) (hS : ∀ n ∈ S, M ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * M)
    (α : ℕ → ℝ) (hα : ∀ n ∈ S, |α n| ≤ (fouvryTau k n : ℝ)) :
    (∑ n ∈ S, α n ^ 2) ≤ 2 * M * (1 + Real.log (2 * M)) ^ (k ^ 2 - 1) := by
  apply sum_alpha_sq_le_fouvryTau hk (by linarith : 1 ≤ 2 * M) S _ α hα
  intro n hn
  have h := hS n hn
  apply mem_Ioc.mpr
  constructor
  · have : (0 : ℝ) < n := by linarith
    exact_mod_cast this
  · exact Nat.le_floor h.2

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LcmWeightBounds

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LcmWeightBounds

open Finset

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

noncomputable section

theorem sum_div_multiples_le_log {L : ℝ} (hL : 1 ≤ L)
    {d : ℕ} (hd : 0 < d) :
    (∑ r ∈ Ioc 0 ⌊L⌋₊, if d ∣ r then (d : ℝ) / r else 0) ≤ 1 + Real.log L := by
  classical
  let S := (Ioc 0 ⌊L⌋₊).filter (fun r => d ∣ r)
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hi : Set.InjOn (fun r => r / d) (↑S : Set ℕ) := by
    intro r hr s hs he
    change r / d = s / d at he
    have hr' := (mem_filter.mp hr).2
    have hs' := (mem_filter.mp hs).2
    calc
      r = d * (r / d) := (Nat.mul_div_cancel' hr').symm
      _ = d * (s / d) := by rw [he]
      _ = s := Nat.mul_div_cancel' hs'
  have hsub : S.image (fun r => r / d) ⊆ Ioc 0 ⌊L⌋₊ := by
    intro m hm
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hm
    obtain ⟨hr, hdr⟩ := mem_filter.mp hr
    obtain ⟨hr0, hrL⟩ := mem_Ioc.mp hr
    exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hr0 hdr) hd,
      (Nat.div_le_self _ _).trans hrL⟩
  calc
    _ = ∑ r ∈ S, (d : ℝ) / r := (sum_filter _ _).symm
    _ = ∑ m ∈ S.image (fun r => r / d), (1 : ℝ) / m := by
      rw [sum_image hi]
      apply sum_congr rfl
      intro r hr
      rw [Nat.cast_div (mem_filter.mp hr).2 hd0]
      field_simp
    _ ≤ ∑ m ∈ Ioc 0 ⌊L⌋₊, (1 : ℝ) / m :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ m ∈ Ioc 0 ⌊L⌋₊, (fouvryTau 1 m : ℝ) / m := by
      apply sum_congr rfl
      intro m hm
      rw [fouvryTau_order_one (mem_Ioc.mp hm).1.ne', Nat.cast_one]
    _ ≤ _ := by simpa using sum_fouvryTau_div_le_real 1 hL

theorem sum_gcd_div_le_tau_log {L : ℝ} (hL : 1 ≤ L)
    (Q : Finset ℕ) (hQ : Q ⊆ Ioc 0 ⌊L⌋₊) {q : ℕ} (hq : 0 < q) :
    (∑ r ∈ Q, (q.gcd r : ℝ) / r) ≤
      (fouvryTau 2 q : ℝ) * (1 + Real.log L) := by
  classical
  calc
    _ ≤ ∑ r ∈ Q, ∑ d ∈ q.divisors, if d ∣ r then (d : ℝ) / r else 0 := by
      apply sum_le_sum
      intro r _
      calc
        _ = (if q.gcd r ∣ r then (q.gcd r : ℝ) / r else 0) := by
          rw [ite_eq_left (Nat.gcd_dvd_right q r)]
        _ ≤ _ := single_le_sum
          (f := fun d => if d ∣ r then (d : ℝ) / r else 0)
          (fun d _ => by split_ifs <;> positivity)
          (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left q r, hq.ne'⟩)
    _ = ∑ d ∈ q.divisors, ∑ r ∈ Q, if d ∣ r then (d : ℝ) / r else 0 := sum_comm
    _ ≤ ∑ _d ∈ q.divisors, (1 + Real.log L) := by
      apply sum_le_sum
      intro d hd
      apply le_trans (sum_le_sum_of_subset_of_nonneg hQ
        (fun r _ _ => by split_ifs <;> positivity))
      exact sum_div_multiples_le_log hL (Nat.pos_of_mem_divisors hd)
    _ = _ := by simp only [sum_const, nsmul_eq_mul, fouvryTau_two]

theorem one_div_lcm_eq_gcd_div {q r : ℕ} (hq : q ≠ 0) (hr : r ≠ 0) :
    (1 : ℝ) / (q.lcm r : ℝ) = (q.gcd r : ℝ) / ((q : ℝ) * r) := by
  have he : (q.gcd r : ℝ) * (q.lcm r : ℝ) = (q : ℝ) * r := by
    exact_mod_cast Nat.gcd_mul_lcm q r
  apply (div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.lcm_ne_zero hq hr))
    (mul_ne_zero (Nat.cast_ne_zero.mpr hq) (Nat.cast_ne_zero.mpr hr))).mpr
  simpa only [one_mul] using he.symm

theorem sum_one_div_lcm_le_tau_log {L : ℝ} (hL : 1 ≤ L)
    (Q : Finset ℕ) (hQ : Q ⊆ Ioc 0 ⌊L⌋₊) {q : ℕ} (hq : 0 < q) :
    (∑ r ∈ Q, (1 : ℝ) / (q.lcm r : ℝ)) ≤
      (fouvryTau 2 q : ℝ) / q * (1 + Real.log L) := by
  calc
    _ = (1 : ℝ) / q * ∑ r ∈ Q, (q.gcd r : ℝ) / r := by
      rw [mul_sum]
      apply sum_congr rfl
      intro r hr
      rw [one_div_lcm_eq_gcd_div hq.ne' (mem_Ioc.mp (hQ hr)).1.ne']
      ring
    _ ≤ (1 : ℝ) / q * ((fouvryTau 2 q : ℝ) * (1 + Real.log L)) :=
      mul_le_mul_of_nonneg_left (sum_gcd_div_le_tau_log hL Q hQ hq) (by positivity)
    _ = _ := by ring

theorem sum_abs_lcm_weight_le_log (j : ℕ) {L : ℝ} (hL : 1 ≤ L)
    (Q : Finset ℕ) (hQ : Q ⊆ Ioc 0 ⌊L⌋₊) (c : ℕ → ℝ)
    (hc : ∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) :
    (∑ q ∈ Q, ∑ r ∈ Q, |c q * c r / (q.lcm r : ℝ)|) ≤
      (1 + Real.log L) ^ (2 * j ^ 2 + 1) := by
  let E := ∑ q ∈ Q, c q ^ 2 * ∑ r ∈ Q, (1 : ℝ) / (q.lcm r : ℝ)
  have hsym :
      (∑ q ∈ Q, ∑ r ∈ Q, c r ^ 2 / (q.lcm r : ℝ)) = E := by
    rw [sum_comm]
    simp only [E, mul_sum, div_eq_mul_inv, one_mul, Nat.lcm_comm]
  have hbound :
      (∑ q ∈ Q, ∑ r ∈ Q, |c q * c r / (q.lcm r : ℝ)|) ≤ E := by
    calc
      _ ≤ ∑ q ∈ Q, ∑ r ∈ Q,
          (c q ^ 2 / (q.lcm r : ℝ) + c r ^ 2 / (q.lcm r : ℝ)) / 2 := by
        apply sum_le_sum
        intro q _
        apply sum_le_sum
        intro r _
        rw [abs_div, abs_mul, Nat.abs_cast, ← add_div, div_right_comm]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        nlinarith [sq_nonneg (|c q| - |c r|), sq_abs (c q), sq_abs (c r)]
      _ = E := by
        simp only [← sum_div, sum_add_distrib]
        rw [hsym]
        have he : (∑ q ∈ Q, ∑ r ∈ Q, c q ^ 2 / (q.lcm r : ℝ)) = E := by
          simp only [E, mul_sum, div_eq_mul_inv, one_mul]
        rw [he]
        ring
  apply hbound.trans
  calc
    E ≤ ∑ q ∈ Q, c q ^ 2 * ((fouvryTau 2 q : ℝ) / q * (1 + Real.log L)) := by
      apply sum_le_sum
      intro q hq
      exact mul_le_mul_of_nonneg_left
        (sum_one_div_lcm_le_tau_log hL Q hQ (mem_Ioc.mp (hQ hq)).1) (sq_nonneg _)
    _ = (∑ q ∈ Q, c q ^ 2 * (fouvryTau 2 q : ℝ) / q) * (1 + Real.log L) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro q _
      ring
    _ ≤ (1 + Real.log L) ^ (2 * j ^ 2) * (1 + Real.log L) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith [Real.log_nonneg hL])
      calc
        _ ≤ ∑ q ∈ Q, (fouvryTau (2 * j ^ 2) q : ℝ) / q := by
          apply sum_le_sum
          intro q hq
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
          have hs : c q ^ 2 ≤ (fouvryTau (j ^ 2) q : ℝ) := by
            calc
              _ ≤ (fouvryTau j q : ℝ) ^ 2 := by
                simpa only [sq_abs] using
                  pow_le_pow_left₀ (abs_nonneg (c q)) (hc q hq) 2
              _ ≤ _ := by exact_mod_cast fouvryTau_sq_le j q
          calc
            _ ≤ (fouvryTau (j ^ 2) q : ℝ) * fouvryTau 2 q :=
              mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)
            _ ≤ _ := by
              rw [mul_comm]
              exact_mod_cast fouvryTau_mul_le 2 (j ^ 2) q
        _ ≤ ∑ q ∈ Ioc 0 ⌊L⌋₊, (fouvryTau (2 * j ^ 2) q : ℝ) / q :=
          sum_le_sum_of_subset_of_nonneg hQ (fun _ _ _ => by positivity)
        _ ≤ _ := sum_fouvryTau_div_le_real _ hL
    _ = _ := (pow_succ _ _).symm

end

end MathlibNt.AnalyticNumberTheory.LargeSieve.LcmWeightBounds

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryCompletion

noncomputable section

open Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

variable {q : ℕ} [NeZero q]

def reciprocalPhase (q : ℕ) [NeZero q] (d : ℤ) (u : ZMod q) : ℂ :=
  if IsUnit u then ZMod.stdAddChar ((d : ZMod q) * u⁻¹) else 0

def completeKloosterman (q : ℕ) [NeZero q] (m : ZMod q) (d : ℤ) : ℂ :=
  ∑ u : ZMod q, ZMod.stdAddChar (m * u) * reciprocalPhase q d u

def incompleteReciprocal (q : ℕ) [NeZero q] (d A : ℤ) (L : ℕ) : ℂ :=
  ∑ j ∈ range L, reciprocalPhase q d ((A : ZMod q) + (j : ZMod q))

def intervalFourier (q : ℕ) [NeZero q] (A : ℤ) (L : ℕ) (m : ZMod q) : ℂ :=
  ∑ j ∈ range L, ZMod.stdAddChar (m * ((A : ZMod q) + (j : ZMod q)))

theorem completeKloosterman_eq (m : ZMod q) (d : ℤ) :
    completeKloosterman q m d =
      ∑ u : ZMod q, if IsUnit u then
        ZMod.stdAddChar (m * u + (d : ZMod q) * u⁻¹) else 0 := by
  classical
  simp only [completeKloosterman, reciprocalPhase, AddChar.map_add_eq_mul]
  apply sum_congr rfl
  intro u _
  split_ifs <;> simp

theorem dft_reciprocalPhase (d : ℤ) (m : ZMod q) :
    ZMod.dft (reciprocalPhase q d) m = completeKloosterman q (-m) d := by
  simp only [ZMod.dft_apply, completeKloosterman, smul_eq_mul, neg_mul]
  congr 1 with u
  rw [mul_comm u m]

theorem reciprocalPhase_fourier (d : ℤ) (u : ZMod q) :
    reciprocalPhase q d u = (q : ℂ)⁻¹ *
      ∑ m : ZMod q, ZMod.stdAddChar (m * u) * completeKloosterman q (-m) d := by
  have h := congrFun (ZMod.dft.symm_apply_apply (reciprocalPhase q d)) u
  simpa only [ZMod.invDFT_apply, smul_eq_mul, dft_reciprocalPhase] using h.symm

theorem incompleteReciprocal_completion (d A : ℤ) (L : ℕ) :
    incompleteReciprocal q d A L = (q : ℂ)⁻¹ *
      ∑ m : ZMod q, intervalFourier q A L m * completeKloosterman q (-m) d := by
  unfold incompleteReciprocal
  simp_rw [reciprocalPhase_fourier]
  rw [← mul_sum, sum_comm]
  simp_rw [← sum_mul]
  rfl

theorem stdAddChar_norm (u : ZMod q) : ‖ZMod.stdAddChar u‖ = 1 := by
  exact Circle.norm_coe (ZMod.toCircle u)

theorem intervalFourier_norm_le_length (A : ℤ) (L : ℕ) (m : ZMod q) :
    ‖intervalFourier q A L m‖ ≤ L := by
  unfold intervalFourier
  simpa only [stdAddChar_norm, sum_const, card_range, nsmul_eq_mul, mul_one] using
    norm_sum_le (range L) (fun j ↦ ZMod.stdAddChar
      (m * ((A : ZMod q) + (j : ZMod q))))

theorem intervalFourier_eq_geom (A : ℤ) (L : ℕ) (m : ZMod q) :
    intervalFourier q A L m =
      ZMod.stdAddChar (m * (A : ZMod q)) *
        ∑ j ∈ range L, (ZMod.stdAddChar m) ^ j := by
  simp only [intervalFourier, mul_add, AddChar.map_add_eq_mul, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_comm m (j : ZMod q), ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]

theorem intervalFourier_norm_mul (A : ℤ) (L : ℕ) (m : ZMod q) :
    ‖intervalFourier q A L m‖ * ‖ZMod.stdAddChar m - 1‖ ≤ 2 := by
  rw [intervalFourier_eq_geom, norm_mul, stdAddChar_norm, one_mul, ← norm_mul,
    geom_sum_mul]
  calc
    ‖ZMod.stdAddChar m ^ L - 1‖ ≤ ‖ZMod.stdAddChar m ^ L‖ + ‖(1 : ℂ)‖ :=
      norm_sub_le _ _
    _ = 2 := by rw [norm_pow, stdAddChar_norm]; norm_num

theorem incompleteReciprocal_norm_le_completion (d A : ℤ) (L : ℕ) (B : ℝ)
    (hB : ∀ m : ZMod q, ‖completeKloosterman q m d‖ ≤ B) :
    ‖incompleteReciprocal q d A L‖ ≤
      (q : ℝ)⁻¹ * (∑ m : ZMod q, ‖intervalFourier q A L m‖) * B := by
  rw [incompleteReciprocal_completion, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    (q : ℝ)⁻¹ * ‖∑ m : ZMod q,
        intervalFourier q A L m * completeKloosterman q (-m) d‖
      ≤ (q : ℝ)⁻¹ * ∑ m : ZMod q,
        ‖intervalFourier q A L m‖ * B := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine (norm_sum_le _ _).trans (sum_le_sum fun m _ ↦ ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hB (-m)) (norm_nonneg _)
    _ = _ := by rw [← sum_mul]; ring

theorem completeKloosterman_modulus_one (m : ZMod 1) (d : ℤ) :
    completeKloosterman 1 m d = 1 := by
  have hu (u : ZMod 1) : IsUnit u := by
    rw [Subsingleton.elim u 1]; exact isUnit_one
  have he (u : ZMod 1) : ZMod.stdAddChar u = 1 := by
    rw [Subsingleton.elim u 0]; simp
  rw [completeKloosterman_eq]
  simp only [hu, ite_true, he, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
    Nat.cast_one, one_mul]

private theorem wu1447_sin_pi_mul_lower {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    2 * min t (1 - t) ≤ Real.sin (Real.pi * t) := by
  have half (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
      2 * s ≤ Real.sin (Real.pi * s) := by
    have h := Real.mul_le_sin (mul_nonneg Real.pi_pos.le hs0)
      (show Real.pi * s ≤ Real.pi / 2 by nlinarith [Real.pi_pos])
    convert h using 1
    field_simp
  by_cases ht : t ≤ 1 / 2
  · rw [min_eq_left (by linarith)]
    exact half t h0 ht
  · rw [min_eq_right (by linarith)]
    have h := half (1 - t) (by linarith) (by linarith)
    simpa only [mul_sub, mul_one, Real.sin_pi_sub] using h

theorem stdAddChar_sub_one_lower (k : ℕ) (hk : k ≤ q) :
    4 * min (k : ℝ) ((q : ℝ) - k) ≤
      (q : ℝ) * ‖ZMod.stdAddChar (k : ZMod q) - 1‖ := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hkR : (k : ℝ) ≤ q := by exact_mod_cast hk
  have ht0 : 0 ≤ (k : ℝ) / q := by positivity
  have ht1 : (k : ℝ) / q ≤ 1 := (div_le_one hq).2 hkR
  have hs := wu1447_sin_pi_mul_lower ht0 ht1
  have hs0 : 0 ≤ Real.sin (Real.pi * ((k : ℝ) / q)) :=
    (mul_nonneg (by norm_num) (le_min ht0 (by linarith))).trans hs
  have he : ZMod.stdAddChar (k : ZMod q) =
      Complex.exp (Complex.I * ((2 * Real.pi * ((k : ℝ) / q) : ℝ) : ℂ)) := by
    rw [← Int.cast_natCast k, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show 2 * Real.pi * ((k : ℝ) / q) / 2 =
    Real.pi * ((k : ℝ) / q) by ring]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) hs0)]
  have hmin : min ((k : ℝ) / q) (1 - (k : ℝ) / q) =
      min (k : ℝ) ((q : ℝ) - k) / q := by
    rw [← min_div_div_right hq.le, sub_div, div_self hq.ne']
  rw [hmin] at hs
  have hh := mul_le_mul_of_nonneg_left hs hq.le
  field_simp at hh
  rw [show Real.pi * ((k : ℝ) / q) = (k : ℝ) * Real.pi / q by ring]
  nlinarith

theorem intervalFourier_norm_le_reciprocals (A : ℤ) (L k : ℕ)
    (hk0 : 0 < k) (hkq : k < q) :
    ‖intervalFourier q A L (k : ZMod q)‖ ≤
      (q : ℝ) * ((k : ℝ)⁻¹ + ((q - k : ℕ) : ℝ)⁻¹) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hk : (0 : ℝ) < k := by exact_mod_cast hk0
  have hqk : (0 : ℝ) < (q : ℝ) - k := sub_pos.mpr (by exact_mod_cast hkq)
  have hlow := stdAddChar_sub_one_lower k hkq.le
  have hu := intervalFourier_norm_mul A L (k : ZMod q)
  have hm := mul_le_mul_of_nonneg_left hlow
    (norm_nonneg (intervalFourier q A L (k : ZMod q)))
  have huq := mul_le_mul_of_nonneg_left hu hq.le
  rw [Nat.cast_sub hkq.le]
  by_cases hhalf : (k : ℝ) ≤ (q : ℝ) - k
  · rw [min_eq_left hhalf] at hm
    have hb : ‖intervalFourier q A L (k : ZMod q)‖ ≤ (q : ℝ) / k := by
      apply (le_div_iff₀ hk).2
      nlinarith
    exact hb.trans (by
      rw [div_eq_mul_inv, mul_add]
      exact le_add_of_nonneg_right (by positivity))
  · rw [min_eq_right (le_of_not_ge hhalf)] at hm
    have hb : ‖intervalFourier q A L (k : ZMod q)‖ ≤ (q : ℝ) / ((q : ℝ) - k) := by
      apply (le_div_iff₀ hqk).2
      nlinarith
    exact hb.trans (by
      rw [div_eq_mul_inv, mul_add]
      exact le_add_of_nonneg_left (by positivity))

private theorem wu1447_sum_zmod_eq_range (f : ZMod q → ℝ) :
    ∑ u : ZMod q, f u = ∑ k ∈ range q, f (k : ZMod q) := by
  symm
  refine sum_bij (fun k _ ↦ (k : ZMod q)) (by simp) ?_ ?_ (by simp)
  · intro a ha b hb hab
    have h := congrArg ZMod.val hab
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp ha),
      ZMod.val_natCast_of_lt (mem_range.mp hb)] using h
  · intro u _
    exact ⟨u.val, mem_range.mpr (ZMod.val_lt u), ZMod.natCast_zmod_val u⟩

theorem intervalFourier_lone (A : ℤ) (L : ℕ) (hL : L ≤ q) :
    ∑ m : ZMod q, ‖intervalFourier q A L m‖ ≤
      (q : ℝ) * (3 + 2 * Real.log q) := by
  have hq : 0 < q := NeZero.pos q
  rw [wu1447_sum_zmod_eq_range, sum_range_eq_add_Ico _ hq]
  have hs : ∑ k ∈ Ico 1 q, ‖intervalFourier q A L (k : ZMod q)‖ ≤
      (q : ℝ) * (2 * (harmonic q : ℝ)) := by
    calc
      _ ≤ ∑ k ∈ Ico 1 q,
          (q : ℝ) * ((k : ℝ)⁻¹ + ((q - k : ℕ) : ℝ)⁻¹) :=
        sum_le_sum fun k hk ↦ intervalFourier_norm_le_reciprocals A L k
          (mem_Ico.mp hk).1 (mem_Ico.mp hk).2
      _ = (q : ℝ) * (2 * ∑ k ∈ Ico 1 q, (k : ℝ)⁻¹) := by
        rw [← mul_sum, sum_add_distrib,
          sum_Ico_reflect (fun n : ℕ ↦ (n : ℝ)⁻¹) 1 (m := q) (n := q) (by omega)]
        simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel_right]
        ring
      _ ≤ _ := by
        gcongr
        rw [harmonic_eq_sum_Icc, Rat.cast_sum]
        simp only [Rat.cast_inv, Rat.cast_natCast]
        exact sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ mem_Icc.mpr ⟨(mem_Ico.mp hk).1, (mem_Ico.mp hk).2.le⟩)
          (fun _ _ _ ↦ by positivity)
  have hzero : ‖intervalFourier q A L (0 : ZMod q)‖ ≤ (q : ℝ) :=
    (intervalFourier_norm_le_length A L 0).trans (by exact_mod_cast hL)
  have hh := harmonic_le_one_add_log q
  have hp := mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ q by positivity)
  simp only [Nat.cast_zero]
  nlinarith

theorem incompleteReciprocal_norm_le_log (d A : ℤ) (L : ℕ) (hL : L ≤ q)
    (B : ℝ) (hB : ∀ m : ZMod q, ‖completeKloosterman q m d‖ ≤ B) :
    ‖incompleteReciprocal q d A L‖ ≤ (3 + 2 * Real.log q) * B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  refine (incompleteReciprocal_norm_le_completion d A L B hB).trans ?_
  calc
    _ ≤ (q : ℝ)⁻¹ * ((q : ℝ) * (3 + 2 * Real.log q)) * B := by
      gcongr
      exact intervalFourier_lone A L hL
    _ = _ := by field_simp

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWeilBridge

noncomputable section

open Finset Filter

open scoped Topology

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

variable {q : ℕ} [NeZero q]

def reciprocalInterval (q : ℕ) [NeZero q] (d : ℤ) (X Y : ℝ) : ℂ :=
  ∑ c ∈ Ioc ⌊X⌋ ⌊Y⌋, reciprocalPhase q d (c : ZMod q)

theorem reciprocalInterval_eq_incomplete (d : ℤ) {X Y : ℝ} (hXY : X ≤ Y) :
    reciprocalInterval q d X Y =
      incompleteReciprocal q d (⌊X⌋ + 1) (⌊Y⌋ - ⌊X⌋).toNat := by
  have hfloor : ⌊X⌋ ≤ ⌊Y⌋ := Int.floor_mono hXY
  unfold reciprocalInterval incompleteReciprocal
  symm
  refine sum_bij (fun j _ ↦ ⌊X⌋ + 1 + (j : ℤ)) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_range] at hj
    simp only [mem_Ioc]
    omega
  · intro a _ b _ hab
    omega
  · intro c hc
    simp only [mem_Ioc] at hc
    refine ⟨(c - (⌊X⌋ + 1)).toNat, ?_, ?_⟩
    · simp only [mem_range]
      omega
    · omega
  · intro j _
    congr 1
    push_cast
    rfl

omit [NeZero q] in

theorem reciprocalInterval_length_le {X Y : ℝ} (h : Y - X ≤ q) :
    (⌊Y⌋ - ⌊X⌋).toNat ≤ q := by
  have hf := Int.floor_mono (show Y ≤ X + (q : ℝ) by linarith)
  rw [Int.floor_add_natCast] at hf
  omega

theorem fouvryTau_pow_pointwise (k r : ℕ) (hk : 1 ≤ k) {n : ℕ} (hn : 0 < n) :
    (fouvryTau k n : ℝ) ^ r ≤
      (n : ℝ) * (1 + Real.log n) ^ (k ^ r - 1) := by
  calc
    _ ≤ ∑ m ∈ Ioc 0 n, (fouvryTau k m : ℝ) ^ r :=
      single_le_sum (fun _ _ ↦ by positivity) (mem_Ioc.mpr ⟨hn, le_rfl⟩)
    _ ≤ _ := by
      simpa only [Nat.floor_natCast] using
        sum_fouvryTau_pow_le_real (r := r) hk (show (1 : ℝ) ≤ n by exact_mod_cast hn)

theorem eventually_divisors_completion_loss {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (n.divisors.card : ℝ) * (3 + 2 * Real.log n) ≤ (n : ℝ) ^ ε := by
  obtain ⟨r, hr⟩ := exists_nat_gt (1 / ε)
  have hr0 : r ≠ 0 := by
    intro h
    subst r
    simp only [Nat.cast_zero] at hr
    have := one_div_pos.mpr hε
    linarith
  have hgap : 0 < ε * r - 1 := by
    have := (div_lt_iff₀ hε).mp hr
    nlinarith
  let K := 2 ^ r - 1
  have hs : (fun x : ℝ ↦ Real.log x ^ (K + r)) =o[atTop]
      (fun x ↦ x ^ (ε * r - 1)) := by
    simpa only [Real.rpow_natCast] using
      isLittleO_log_rpow_rpow_atTop (K + r : ℕ) hgap
  have hb := (hs.const_mul_left ((2 : ℝ) ^ K * 5 ^ r)).bound
    (by norm_num : (0 : ℝ) < 1)
  have hevent : ∀ᶠ x : ℝ in atTop,
      1 ≤ Real.log x ∧ 1 ≤ x ∧
      2 ^ K * 5 ^ r * Real.log x ^ (K + r) ≤ x ^ (ε * r - 1) := by
    filter_upwards [hb, Real.tendsto_log_atTop.eventually_ge_atTop 1,
      eventually_ge_atTop (1 : ℝ)] with x hx hl hx1
    refine ⟨hl, hx1, ?_⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ (2 : ℝ) ^ K * 5 ^ r * Real.log x ^ (K + r)),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _), one_mul] using hx
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hevent,
    eventually_ge_atTop (1 : ℕ)] with n hn hn1
  rcases hn with ⟨hlog, hnR, hpay⟩
  have hn0 : (0 : ℝ) < n := by positivity
  have hm := fouvryTau_pow_pointwise 2 r (by norm_num) (by omega : 0 < n)
  rw [fouvryTau_two] at hm
  apply le_of_pow_le_pow_left₀ hr0 (Real.rpow_nonneg hn0.le ε)
  calc
    ((n.divisors.card : ℝ) * (3 + 2 * Real.log n)) ^ r
      ≤ ((n : ℝ) * (1 + Real.log n) ^ K) * (3 + 2 * Real.log n) ^ r := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hm (by positivity)
    _ ≤ ((n : ℝ) * (2 * Real.log n) ^ K) * (5 * Real.log n) ^ r := by
      gcongr <;> linarith
    _ = (n : ℝ) * (2 ^ K * 5 ^ r * Real.log n ^ (K + r)) := by
      rw [pow_add, mul_pow, mul_pow]
      ring
    _ ≤ (n : ℝ) * (n : ℝ) ^ (ε * r - 1) :=
      mul_le_mul_of_nonneg_left hpay hn0.le
    _ = ((n : ℝ) ^ ε) ^ r := by
      rw [← Real.rpow_mul_natCast hn0.le, mul_comm (n : ℝ),
        ← Real.rpow_add_one hn0.ne', sub_add_cancel]

theorem divisors_completion_loss {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (n.divisors.card : ℝ) * (3 + 2 * Real.log n) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨N, hN⟩ := (eventually_atTop.mp (eventually_divisors_completion_loss hε))
  let C : ℝ := 1 + (N : ℝ) * (3 + 2 * N)
  have hC : 1 ≤ C := by
    dsimp [C]
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨C, lt_of_lt_of_le zero_lt_one hC, ?_⟩
  intro n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 1 ≤ (n : ℝ) ^ ε := Real.one_le_rpow hn1 hε.le
  by_cases hlarge : N ≤ n
  · exact (hN n hlarge).trans (le_mul_of_one_le_left (by positivity) hC)
  · have hnN : (n : ℝ) ≤ N := by exact_mod_cast (le_of_lt (lt_of_not_ge hlarge))
    have hdiv : (n.divisors.card : ℝ) ≤ N :=
      (by exact_mod_cast Nat.card_divisors_le_self n : (n.divisors.card : ℝ) ≤ n).trans hnN
    have hlog : Real.log n ≤ N := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)
      linarith
    calc
      _ ≤ (N : ℝ) * (3 + 2 * N) := by
        gcongr
      _ ≤ C := by dsimp [C]; linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hp

theorem completeKloosterman_gcd_envelope (d : ℤ)
    (hWeil : ∀ m : ZMod q, ‖completeKloosterman q m d‖ ≤
      (q.divisors.card : ℝ) *
        Real.sqrt (q.gcd (m.val.gcd d.natAbs)) * Real.sqrt q) :
    ∀ m : ZMod q, ‖completeKloosterman q m d‖ ≤
      (q.divisors.card : ℝ) * Real.sqrt (q.gcd d.natAbs) * Real.sqrt q := by
  intro m
  apply (hWeil m).trans
  gcongr
  exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (NeZero.pos q))
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)))

theorem reciprocalInterval_weil_to_fouvry
    (hWeil : ∀ (q : ℕ) (_ : NeZero q) (m : ZMod q) (d : ℤ),
      ‖completeKloosterman q m d‖ ≤ (q.divisors.card : ℝ) *
        Real.sqrt (q.gcd (m.val.gcd d.natAbs)) * Real.sqrt q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (_ : NeZero q) (d : ℤ) (X Y : ℝ),
      X ≤ Y → Y - X ≤ q →
      ‖reciprocalInterval q d X Y‖ ≤
        C * Real.sqrt (q.gcd d.natAbs) * (q : ℝ) ^ (1 / 2 + ε : ℝ) := by
  obtain ⟨C, hC, hpay⟩ := divisors_completion_loss hε
  refine ⟨C, hC, ?_⟩
  intro q hq d X Y hXY hlen
  have hqR : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  rw [reciprocalInterval_eq_incomplete d hXY]
  calc
    _ ≤ (3 + 2 * Real.log q) *
        ((q.divisors.card : ℝ) * Real.sqrt (q.gcd d.natAbs) * Real.sqrt q) :=
      incompleteReciprocal_norm_le_log d (⌊X⌋ + 1) _ (reciprocalInterval_length_le hlen) _
        (completeKloosterman_gcd_envelope d (hWeil q hq · d))
    _ = ((q.divisors.card : ℝ) * (3 + 2 * Real.log q)) *
        Real.sqrt (q.gcd d.natAbs) * Real.sqrt q := by ring
    _ ≤ (C * (q : ℝ) ^ ε) * Real.sqrt (q.gcd d.natAbs) * Real.sqrt q :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hpay q (NeZero.pos q)) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)
    _ = _ := by
      simp only [Real.sqrt_eq_rpow]
      rw [Real.rpow_add hqR]
      ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryTauPointwise

noncomputable section

open Finset Filter

open scoped Topology

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem eventually_fouvryTau_le_rpow {k : ℕ} (hk : 1 ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (fouvryTau k n : ℝ) ≤ (n : ℝ) ^ ε := by
  obtain ⟨r, hr⟩ := exists_nat_gt (1 / ε)
  have hr0 : r ≠ 0 := by
    intro h
    subst r
    simp only [Nat.cast_zero] at hr
    have := one_div_pos.mpr hε
    linarith
  have hgap : 0 < ε * r - 1 := by
    have := (div_lt_iff₀ hε).mp hr
    nlinarith
  let K := k ^ r - 1
  have hs : (fun x : ℝ ↦ Real.log x ^ K) =o[atTop]
      (fun x ↦ x ^ (ε * r - 1)) := by
    simpa only [Real.rpow_natCast] using isLittleO_log_rpow_rpow_atTop (K : ℕ) hgap
  have hb := (hs.const_mul_left ((2 : ℝ) ^ K)).bound (by norm_num : (0 : ℝ) < 1)
  have hevent : ∀ᶠ x : ℝ in atTop,
      1 ≤ Real.log x ∧ 1 ≤ x ∧ 2 ^ K * Real.log x ^ K ≤ x ^ (ε * r - 1) := by
    filter_upwards [hb, Real.tendsto_log_atTop.eventually_ge_atTop 1,
      eventually_ge_atTop (1 : ℝ)] with x hx hl hx1
    refine ⟨hl, hx1, ?_⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ (2 : ℝ) ^ K * Real.log x ^ K),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _), one_mul] using hx
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hevent,
    eventually_ge_atTop (1 : ℕ)] with n hn hn1
  rcases hn with ⟨hlog, hnR, hpay⟩
  have hn0 : (0 : ℝ) < n := by positivity
  apply le_of_pow_le_pow_left₀ hr0 (Real.rpow_nonneg hn0.le ε)
  calc
    (fouvryTau k n : ℝ) ^ r ≤ (n : ℝ) * (1 + Real.log n) ^ K :=
      fouvryTau_pow_pointwise k r hk (by omega)
    _ ≤ (n : ℝ) * (2 * Real.log n) ^ K := by gcongr; linarith
    _ = (n : ℝ) * (2 ^ K * Real.log n ^ K) := by rw [mul_pow]
    _ ≤ (n : ℝ) * (n : ℝ) ^ (ε * r - 1) :=
      mul_le_mul_of_nonneg_left hpay hn0.le
    _ = ((n : ℝ) ^ ε) ^ r := by
      rw [← Real.rpow_mul_natCast hn0.le, mul_comm (n : ℝ),
        ← Real.rpow_add_one hn0.ne', sub_add_cancel]

theorem fouvryTau_le_const_rpow {k : ℕ} (hk : 1 ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (fouvryTau k n : ℝ) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_fouvryTau_le_rpow hk hε)
  let C : ℝ := 1 + ∑ n ∈ range N, (fouvryTau k n : ℝ)
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C, zero_lt_one.trans_le hC, fun n hn ↦ ?_⟩
  by_cases hlarge : N ≤ n
  · exact (hN n hlarge).trans (le_mul_of_one_le_left (by positivity) hC)
  · have hsmall : (fouvryTau k n : ℝ) ≤ C := by
      have := single_le_sum (f := fun n ↦ (fouvryTau k n : ℝ))
        (s := range N) (fun _ _ ↦ by positivity) (mem_range.mpr (by omega : n < N))
      dsimp [C]
      linarith
    exact hsmall.trans (le_mul_of_one_le_right (by linarith)
      (Real.one_le_rpow (by exact_mod_cast hn : (1 : ℝ) ≤ n) hε.le))

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryBetaClean

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open Finset

noncomputable section

def betaClean (β : ℕ → ℝ) (a : ℤ) (n : ℕ) : ℝ :=
  if (n : ℤ) ∣ a then 0 else β n

def betaDivisorPart (β : ℕ → ℝ) (a : ℤ) (n : ℕ) : ℝ :=
  if (n : ℤ) ∣ a then β n else 0

theorem beta_eq_clean_add_divisorPart (β : ℕ → ℝ) (a : ℤ) (n : ℕ) :
    β n = betaClean β a n + betaDivisorPart β a n := by
  unfold betaClean betaDivisorPart
  split_ifs <;> simp

theorem abs_betaClean_le (β : ℕ → ℝ) (a : ℤ) (n : ℕ) :
    |betaClean β a n| ≤ |β n| := by
  unfold betaClean
  split_ifs <;> simp

theorem betaClean_nonzero_not_dvd {β : ℕ → ℝ} {a : ℤ} {n : ℕ}
    (hn : betaClean β a n ≠ 0) : ¬(n : ℤ) ∣ a := by
  intro hd
  exact hn (ite_eq_left hd)

theorem betaClean_abs_le_fouvryTau {k : ℕ} {N : Finset ℕ}
    {β : ℕ → ℝ} (hβ : ∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) (a : ℤ) :
    ∀ n ∈ N, |betaClean β a n| ≤ (fouvryTau k n : ℝ) :=
  fun n hn => (abs_betaClean_le β a n).trans (hβ n hn)

theorem fouvryTau_le_succ (k n : ℕ) :
    fouvryTau k n ≤ fouvryTau (k + 1) n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  rw [fouvryTau_succ]
  exact single_le_sum (fun d _ => Nat.zero_le (fouvryTau k d))
    (Nat.mem_divisors_self n hn)

theorem sum_abs_betaDivisorPart_le (k : ℕ) (N : Finset ℕ) (β : ℕ → ℝ)
    {a : ℤ} (ha : a ≠ 0)
    (hβ : ∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) :
    (∑ n ∈ N, |betaDivisorPart β a n|) ≤
      (fouvryTau (k + 1) a.natAbs : ℝ) := by
  classical
  have ha' : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha
  calc
    _ = ∑ n ∈ N.filter (fun n : ℕ => (n : ℤ) ∣ a), |β n| := by
      rw [sum_filter]
      apply sum_congr rfl
      intro n _
      simp only [betaDivisorPart]
      split_ifs <;> simp
    _ ≤ ∑ n ∈ N.filter (fun n : ℕ => (n : ℤ) ∣ a), (fouvryTau k n : ℝ) :=
      sum_le_sum (fun n hn => hβ n (mem_filter.mp hn).1)
    _ ≤ ∑ n ∈ a.natAbs.divisors, (fouvryTau k n : ℝ) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp (mem_filter.mp hn).2, ha'⟩
      · intro n _ _
        positivity
    _ = _ := by rw [fouvryTau_succ, Nat.cast_sum]

theorem sum_abs_betaDivisorPart_uniform_rpow (k : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      ∀ a : ℤ, a ≠ 0 → (a.natAbs : ℝ) ≤ x →
      ∀ N : Finset ℕ, ∀ β : ℕ → ℝ,
      (∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) →
      (∑ n ∈ N, |betaDivisorPart β a n|) ≤ C * x ^ δ := by
  obtain ⟨C, hC, hbound⟩ := fouvryTau_le_const_rpow (k := k + 1) (by omega) hδ
  refine ⟨C, hC, fun x _ a ha hax N β hβ => ?_⟩
  apply (sum_abs_betaDivisorPart_le k N β ha hβ).trans
  apply (hbound a.natAbs (Int.natAbs_pos.mpr ha)).trans
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hax hδ.le) hC.le

end

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryHarcosEta

noncomputable section

open Finset Polynomial

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

variable {p : ℕ} [Fact p.Prime]

def harcosEta (a b : ZMod p) (f : (ZMod p)[X]) : ℂ :=
  if f.coeff 0 = 0 then 0 else
    ZMod.stdAddChar (-a * (f.nextCoeff / f.leadingCoeff) -
      b * (f.coeff 1 / f.coeff 0))

theorem harcosEta_zero (a b : ZMod p) : harcosEta a b 0 = 0 := by
  simp [harcosEta]

theorem harcosEta_C (a b c : ZMod p) :
    harcosEta a b (C c) = if c = 0 then 0 else 1 := by
  simp [harcosEta, nextCoeff_C_eq_zero]

theorem harcosEta_one (a b : ZMod p) : harcosEta a b 1 = 1 := by
  simpa using harcosEta_C a b 1

private theorem wu1551_nextCoeff_div_leadingCoeff_mul (f g : (ZMod p)[X])
    (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).nextCoeff / (f * g).leadingCoeff =
      f.nextCoeff / f.leadingCoeff + g.nextCoeff / g.leadingCoeff := by
  have h := (monic_mul_leadingCoeff_inv hf).nextCoeff_mul
    (monic_mul_leadingCoeff_inv hg)
  rw [show (f * C f.leadingCoeff⁻¹) * (g * C g.leadingCoeff⁻¹) =
      (f * g) * C (f.leadingCoeff⁻¹ * g.leadingCoeff⁻¹) by
        rw [map_mul]; ring] at h
  simpa only [nextCoeff_mul_C, leadingCoeff_mul, mul_inv_rev, div_eq_mul_inv,
    mul_comm g.leadingCoeff⁻¹ f.leadingCoeff⁻¹] using h

theorem harcosEta_mul (a b : ZMod p) (f g : (ZMod p)[X]) :
    harcosEta a b (f * g) = harcosEta a b f * harcosEta a b g := by
  by_cases hf : f.coeff 0 = 0
  · simp [harcosEta, mul_coeff_zero, hf]
  by_cases hg : g.coeff 0 = 0
  · simp [harcosEta, mul_coeff_zero, hg]
  have hf' : f ≠ 0 := by intro h; apply hf; simp [h]
  have hg' : g ≠ 0 := by intro h; apply hg; simp [h]
  have hc : (f * g).coeff 1 / (f * g).coeff 0 =
      f.coeff 1 / f.coeff 0 + g.coeff 1 / g.coeff 0 := by
    rw [mul_coeff_one, mul_coeff_zero]
    field_simp
    ring
  rw [mul_coeff_zero] at hc
  simp only [harcosEta, mul_coeff_zero, mul_ne_zero hf hg, hf, hg, ite_false]
  rw [wu1551_nextCoeff_div_leadingCoeff_mul f g hf' hg', hc,
    ← AddChar.map_add_eq_mul]
  congr 1
  ring

def harcosEtaHom (a b : ZMod p) : (ZMod p)[X] →*₀ ℂ where
  toFun := harcosEta a b
  map_zero' := harcosEta_zero a b
  map_one' := harcosEta_one a b
  map_mul' := harcosEta_mul a b

theorem harcosEta_X_add_C (a b c : ZMod p) :
    harcosEta a b (X + C c) =
      if c = 0 then 0 else ZMod.stdAddChar (-a * c - b * c⁻¹) := by
  simp [harcosEta, nextCoeff_X_add_C]

theorem harcosEta_X_sub_C (a b t : ZMod p) :
    harcosEta a b (X - C t) =
      if t = 0 then 0 else ZMod.stdAddChar (a * t + b * t⁻¹) := by
  simpa [sub_eq_add_neg] using harcosEta_X_add_C a b (-t)

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryHarcosLPolynomial

noncomputable section

open Finset Polynomial

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

variable {p : ℕ} [Fact p.Prime]

def harcosMonic (n : ℕ) (v : Fin n → ZMod p) : (ZMod p)[X] :=
  X ^ n + Polynomial.ofFn n v

theorem harcosMonic_monic (n : ℕ) (v : Fin n → ZMod p) :
    (harcosMonic n v).Monic := by
  apply (monic_X_pow n).add_of_left
  simpa using Polynomial.ofFn_degree_lt v

theorem harcosMonic_natDegree (n : ℕ) (v : Fin n → ZMod p) :
    (harcosMonic n v).natDegree = n := by
  unfold harcosMonic
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  simpa using Polynomial.ofFn_degree_lt v

theorem harcosMonic_coeff_lt (n : ℕ) (v : Fin n → ZMod p) (i : ℕ)
    (hi : i < n) : (harcosMonic n v).coeff i = v ⟨i, hi⟩ := by
  simp [harcosMonic, Polynomial.ofFn_coeff_eq_val_of_lt v hi, ne_of_lt hi]

theorem harcosMonic_unique (n : ℕ) (f : (ZMod p)[X])
    (hm : f.Monic) (hd : f.natDegree = n) :
    ∃! v : Fin n → ZMod p, harcosMonic n v = f := by
  refine ⟨fun i ↦ f.coeff i, ?_, ?_⟩
  · ext i
    rcases lt_trichotomy i n with hi | hi | hi
    · exact harcosMonic_coeff_lt n _ i hi
    · subst i
      have he : (harcosMonic n (fun i ↦ f.coeff i)).coeff n = 1 := by
        simpa only [Polynomial.leadingCoeff, harcosMonic_natDegree] using
          (harcosMonic_monic n (fun i ↦ f.coeff i)).leadingCoeff
      rw [he, ← hd, coeff_natDegree, hm.leadingCoeff]
    · rw [coeff_eq_zero_of_natDegree_lt (by rwa [harcosMonic_natDegree]),
        coeff_eq_zero_of_natDegree_lt (by rwa [hd])]
  · intro v hv
    funext i
    have h := congrArg (fun g : (ZMod p)[X] ↦ g.coeff i) hv
    simpa only [harcosMonic_coeff_lt n v i i.isLt] using h

theorem harcosMonic_injective (n : ℕ) :
    Function.Injective (harcosMonic (p := p) n) := by
  intro v w h
  funext i
  have hc := congrArg (fun f : (ZMod p)[X] ↦ f.coeff i) h
  simpa only [harcosMonic_coeff_lt n v i i.isLt,
    harcosMonic_coeff_lt n w i i.isLt] using hc

def harcosMonicPolynomials (p n : ℕ) [Fact p.Prime] : Finset (ZMod p)[X] :=
  Finset.univ.image (harcosMonic n)

theorem mem_harcosMonicPolynomials (n : ℕ) (f : (ZMod p)[X]) :
    f ∈ harcosMonicPolynomials p n ↔ f.Monic ∧ f.natDegree = n := by
  classical
  constructor
  · intro hf
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hf
    exact ⟨harcosMonic_monic n v, harcosMonic_natDegree n v⟩
  · rintro ⟨hm, hd⟩
    obtain ⟨v, hv, _⟩ := harcosMonic_unique n f hm hd
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, hv⟩

theorem harcosMonic_zero (v : Fin 0 → ZMod p) : harcosMonic 0 v = 1 := by
  simp [harcosMonic]

theorem harcosMonic_one (v : Fin 1 → ZMod p) :
    harcosMonic 1 v = X + C (v 0) := by
  unfold harcosMonic
  rw [pow_one]
  congr 1
  ext i
  cases i with
  | zero => simp [Polynomial.ofFn_coeff_eq_val_of_lt]
  | succ i =>
    simp [Polynomial.ofFn_coeff_eq_zero_of_ge v (by omega : 1 ≤ i + 1)]

def harcosCoefficient (a b : ZMod p) (n : ℕ) : ℂ :=
  ∑ v : Fin n → ZMod p, harcosEta a b (harcosMonic n v)

theorem harcosCoefficient_eq_sum_monic (a b : ZMod p) (n : ℕ) :
    harcosCoefficient a b n =
      ∑ f ∈ harcosMonicPolynomials p n, harcosEta a b f := by
  classical
  rw [harcosMonicPolynomials, Finset.sum_image]
  · rfl
  · intro v _ w _ h
    exact harcosMonic_injective n h

theorem harcosCoefficient_zero (a b : ZMod p) : harcosCoefficient a b 0 = 1 := by
  simp [harcosCoefficient, harcosMonic_zero, harcosEta_one]

theorem harcosCoefficient_one (a : ZMod p) (b : ℤ) :
    harcosCoefficient a (b : ZMod p) 1 = completeKloosterman p a b := by
  classical
  rw [harcosCoefficient, completeKloosterman_eq]
  calc
    ∑ v : Fin 1 → ZMod p, harcosEta a (b : ZMod p) (harcosMonic 1 v) =
        ∑ t : ZMod p, harcosEta a (b : ZMod p) (X - C t) := by
      apply Fintype.sum_bijective (fun v : Fin 1 → ZMod p ↦ -v 0)
      · constructor
        · intro v w h
          funext i
          have hi : i = 0 := Subsingleton.elim _ _
          simpa only [hi] using neg_injective h
        · intro t
          exact ⟨fun _ ↦ -t, neg_neg t⟩
      · intro v
        simp [harcosMonic_one, sub_eq_add_neg]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      rw [harcosEta_X_sub_C]
      by_cases ht : t = 0 <;> simp [ht, isUnit_iff_ne_zero]

theorem harcosEta_monic_coefficients (a b : ZMod p) (n : ℕ)
    (hn : 2 ≤ n) (v : Fin n → ZMod p) :
    harcosEta a b (harcosMonic n v) =
      if v ⟨0, by omega⟩ = 0 then 0 else
        ZMod.stdAddChar (-a * v ⟨n - 1, by omega⟩ -
          b * (v ⟨1, by omega⟩ / v ⟨0, by omega⟩)) := by
  have hn' : 0 < (harcosMonic n v).natDegree := by
    rw [harcosMonic_natDegree]; omega
  simp only [harcosEta, nextCoeff_of_natDegree_pos hn', harcosMonic_natDegree,
    (harcosMonic_monic n v).leadingCoeff, div_one,
    harcosMonic_coeff_lt n v 0 (by omega),
    harcosMonic_coeff_lt n v 1 (by omega),
    harcosMonic_coeff_lt n v (n - 1) (by omega)]

private theorem wu1561_sum_snoc (n : ℕ) (f : (Fin (n + 1) → ZMod p) → ℂ) :
    ∑ v, f v = ∑ t : ZMod p, ∑ w : Fin n → ZMod p, f (Fin.snoc w t) := by
  calc
    _ = ∑ z : ZMod p × (Fin n → ZMod p), f (Fin.snoc z.2 z.1) :=
      Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ ZMod p)).symm
        _ _ (fun _ ↦ by simp [Fin.snocEquiv])
    _ = _ := Fintype.sum_prod_type _

private theorem wu1561_sum_char_mul (c : ZMod p) :
    ∑ t : ZMod p, ZMod.stdAddChar (c * t) = if c = 0 then (p : ℂ) else 0 := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [ite_eq_right hc]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p hc)

theorem harcosCoefficient_ge_three (a b : ZMod p) (ha : a ≠ 0)
    (n : ℕ) (hn : 3 ≤ n) : harcosCoefficient a b n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 3 + m = (m + 2) + 1 by omega, harcosCoefficient, wu1561_sum_snoc, sum_comm]
  apply Finset.sum_eq_zero
  intro w _
  have he (t : ZMod p) :
      harcosEta a b (harcosMonic (m + 2 + 1) (Fin.snoc w t)) =
        if w ⟨0, by omega⟩ = 0 then 0 else
          ZMod.stdAddChar (-a * t) *
            ZMod.stdAddChar (-b * (w ⟨1, by omega⟩ / w ⟨0, by omega⟩)) := by
    rw [harcosEta_monic_coefficients a b _ (by omega)]
    simp [Fin.snoc, Fin.castLT, sub_eq_add_neg, AddChar.map_add_eq_mul]
  simp_rw [he]
  by_cases hw : w ⟨0, by omega⟩ = 0
  · simp only [hw, ite_true, sum_const_zero]
  · simp only [hw, ite_false, ← Finset.sum_mul, wu1561_sum_char_mul, neg_ne_zero.mpr ha,
      ite_false, zero_mul]

private theorem wu1561_sum_fin_one (f : ZMod p → ℂ) :
    ∑ v : Fin 1 → ZMod p, f (v 0) = ∑ c : ZMod p, f c := by
  refine Fintype.sum_bijective (fun v : Fin 1 → ZMod p ↦ v 0) ?_ _ _ (fun _ ↦ rfl)
  constructor
  · intro v w h
    funext i
    simpa only [show i = 0 from Subsingleton.elim _ _] using h
  · intro c
    exact ⟨fun _ ↦ c, rfl⟩

theorem harcosCoefficient_two_sum (a b : ZMod p) :
    harcosCoefficient a b 2 =
      ∑ c : ZMod p, if c = 0 then 0 else
        ∑ t : ZMod p, ZMod.stdAddChar ((-a - b / c) * t) := by
  rw [harcosCoefficient, show 2 = 1 + 1 from rfl, wu1561_sum_snoc]
  have he (t : ZMod p) (w : Fin 1 → ZMod p) :
      harcosEta a b (harcosMonic 2 (Fin.snoc w t)) =
        if w 0 = 0 then 0 else ZMod.stdAddChar ((-a - b / w 0) * t) := by
    rw [harcosEta_monic_coefficients a b 2 (by omega)]
    simp only [Fin.snoc, Fin.castLT, Fin.val_mk]
    simp
    congr 2
    ring
  simp_rw [he]
  conv_lhs =>
    arg 2
    ext t
    rw [wu1561_sum_fin_one (fun c ↦ if c = 0 then 0 else
      ZMod.stdAddChar ((-a - b / c) * t))]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  by_cases hc : c = 0 <;> simp [hc]

theorem harcosCoefficient_two (a b : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) :
    harcosCoefficient a b 2 = (p : ℂ) := by
  classical
  rw [harcosCoefficient_two_sum]
  simp_rw [wu1561_sum_char_mul]
  have hroot : -b / a ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) ha
  have hz (c : ZMod p) (hc : c ≠ 0) : -a - b / c = 0 ↔ c = -b / a := by
    field_simp
    constructor <;> intro h <;> linear_combination -h
  rw [Finset.sum_eq_single (-b / a)]
  · rw [ite_eq_right hroot, ite_eq_left ((hz _ hroot).2 rfl)]
  · intro c _ hc
    by_cases hc0 : c = 0
    · simp [hc0]
    · rw [ite_eq_right hc0, ite_eq_right (fun h ↦ hc ((hz c hc0).1 h))]
  · simp

def harcosLSeries (a b : ZMod p) : PowerSeries ℂ :=
  PowerSeries.mk (harcosCoefficient a b)

def harcosLPolynomial (a b : ZMod p) : ℂ[X] :=
  ∑ n ∈ Finset.range 3, Polynomial.monomial n (harcosCoefficient a b n)

theorem harcosLPolynomial_coeff (a b : ZMod p) (ha : a ≠ 0) (n : ℕ) :
    (harcosLPolynomial a b).coeff n = harcosCoefficient a b n := by
  classical
  simp only [harcosLPolynomial, finsetSum_coeff, coeff_monomial, Finsupp.single_apply]
  by_cases hn : n < 3
  · simp [hn]
  · rw [harcosCoefficient_ge_three a b ha n (by omega)]
    apply Finset.sum_eq_zero
    intro i hi
    rw [ite_eq_right (by have := Finset.mem_range.mp hi; omega)]

theorem harcosLSeries_eq_polynomial (a b : ZMod p) (ha : a ≠ 0) :
    harcosLSeries a b = (harcosLPolynomial a b : PowerSeries ℂ) := by
  ext n
  simp [harcosLSeries, harcosLPolynomial_coeff a b ha]

theorem harcosLPolynomial_eq_coefficients (a b : ZMod p) :
    harcosLPolynomial a b =
      1 + C (harcosCoefficient a b 1) * X + C (harcosCoefficient a b 2) * X ^ 2 := by
  simp [harcosLPolynomial, Finset.sum_range_succ, harcosCoefficient_zero,
    ← C_mul_X_pow_eq_monomial]

def harcosReciprocalRootPlus (a b : ZMod p) : ℂ :=
  (-harcosCoefficient a b 1 +
    Complex.sqrt ((harcosCoefficient a b 1) ^ 2 - 4 * harcosCoefficient a b 2)) / 2

def harcosReciprocalRootMinus (a b : ZMod p) : ℂ :=
  (-harcosCoefficient a b 1 -
    Complex.sqrt ((harcosCoefficient a b 1) ^ 2 - 4 * harcosCoefficient a b 2)) / 2

theorem harcosReciprocalRoots_add (a b : ZMod p) :
    harcosReciprocalRootPlus a b + harcosReciprocalRootMinus a b =
      -harcosCoefficient a b 1 := by
  unfold harcosReciprocalRootPlus harcosReciprocalRootMinus
  ring

theorem harcosReciprocalRoots_mul (a b : ZMod p) :
    harcosReciprocalRootPlus a b * harcosReciprocalRootMinus a b =
      harcosCoefficient a b 2 := by
  have hs : Complex.sqrt ((harcosCoefficient a b 1) ^ 2 -
      4 * harcosCoefficient a b 2) ^ 2 =
        (harcosCoefficient a b 1) ^ 2 - 4 * harcosCoefficient a b 2 := by
    exact Complex.cpow_nat_inv_pow _ (by norm_num : (2 : ℕ) ≠ 0)
  unfold harcosReciprocalRootPlus harcosReciprocalRootMinus
  linear_combination -hs / 4

theorem harcosLPolynomial_factorization (a b : ZMod p) :
    harcosLPolynomial a b =
      (1 - C (harcosReciprocalRootPlus a b) * X) *
        (1 - C (harcosReciprocalRootMinus a b) * X) := by
  rw [harcosLPolynomial_eq_coefficients, ← harcosReciprocalRoots_mul,
    show harcosCoefficient a b 1 =
      -(harcosReciprocalRootPlus a b + harcosReciprocalRootMinus a b) by
        rw [harcosReciprocalRoots_add, neg_neg],
    map_neg, map_add, map_mul]
  ring

theorem harcosLSeries_factorization (a b : ZMod p) (ha : a ≠ 0) :
    harcosLSeries a b =
      (1 - PowerSeries.C (harcosReciprocalRootPlus a b) * PowerSeries.X) *
        (1 - PowerSeries.C (harcosReciprocalRootMinus a b) * PowerSeries.X) := by
  rw [harcosLSeries_eq_polynomial a b ha, harcosLPolynomial_factorization]
  simp

theorem harcosReciprocalRoots_mul_prime (a b : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) :
    harcosReciprocalRootPlus a b * harcosReciprocalRootMinus a b = (p : ℂ) := by
  rw [harcosReciprocalRoots_mul, harcosCoefficient_two a b ha hb]

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryHarcosEuler

noncomputable section

open Finset Polynomial UniqueFactorizationMonoid

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

variable {p : ℕ} [Fact p.Prime]

def harcosEulerCoefficient (η : (ZMod p)[X] →* ℂ) (n : ℕ) : ℂ :=
  ∑ f ∈ harcosMonicPolynomials p n, η f

def harcosEulerMarked (η : (ZMod p)[X] →* ℂ) (k : (ZMod p)[X]) (n : ℕ) : ℂ :=
  ∑ f ∈ harcosMonicPolynomials p n, ((normalizedFactors f).count k : ℂ) * η f

def harcosEulerPrimes (p n : ℕ) [Fact p.Prime] : Finset (ZMod p)[X] := by
  classical
  exact (range (n + 1)).biUnion fun d ↦
    (harcosMonicPolynomials p d).filter Irreducible

theorem mem_harcosEulerPrimes (n : ℕ) (k : (ZMod p)[X]) :
    k ∈ harcosEulerPrimes p n ↔ k.Monic ∧ Irreducible k ∧ k.natDegree ≤ n := by
  classical
  simp only [harcosEulerPrimes, mem_biUnion, mem_range, mem_filter,
    mem_harcosMonicPolynomials]
  constructor
  · rintro ⟨d, hd, ⟨hm, he⟩, hi⟩
    exact ⟨hm, hi, by omega⟩
  · rintro ⟨hm, hi, hd⟩
    exact ⟨k.natDegree, by omega, ⟨hm, rfl⟩, hi⟩

private theorem wu1562_euler_count_eq_zero_of_not_dvd (k f : (ZMod p)[X]) (h : ¬ k ∣ f) :
    (normalizedFactors f).count k = 0 := by
  classical
  apply Multiset.count_eq_zero.mpr
  intro hm
  exact h (dvd_of_mem_normalizedFactors hm)

private theorem wu1562_euler_count_mul (k f : (ZMod p)[X]) (hk : k.Monic)
    (hi : Irreducible k) (hf : f.Monic) :
    (normalizedFactors (k * f)).count k = 1 + (normalizedFactors f).count k := by
  classical
  rw [normalizedFactors_mul hk.ne_zero hf.ne_zero,
    normalizedFactors_irreducible hi, hk.normalize_eq_self, Multiset.count_add]
  simp

theorem harcosEulerMarked_eq_zero (η : (ZMod p)[X] →* ℂ)
    (k : (ZMod p)[X]) (n : ℕ) (hn : n < k.natDegree) :
    harcosEulerMarked η k n = 0 := by
  classical
  apply sum_eq_zero
  intro f hf
  obtain ⟨hm, hd⟩ := (mem_harcosMonicPolynomials n f).mp hf
  have hnd : ¬ k ∣ f := by
    intro h
    have := natDegree_le_of_dvd h hm.ne_zero
    omega
  simp [wu1562_euler_count_eq_zero_of_not_dvd k f hnd]

theorem harcosEulerMarked_add_degree (η : (ZMod p)[X] →* ℂ)
    (k : (ZMod p)[X]) (hk : k.Monic) (hi : Irreducible k) (n : ℕ) :
    harcosEulerMarked η k (k.natDegree + n) =
      η k * (harcosEulerCoefficient η n + harcosEulerMarked η k n) := by
  classical
  unfold harcosEulerMarked harcosEulerCoefficient
  rw [← sum_add_distrib, mul_sum]
  have hfilter :
      (∑ f ∈ harcosMonicPolynomials p (k.natDegree + n),
          ((normalizedFactors f).count k : ℂ) * η f) =
        ∑ f ∈ (harcosMonicPolynomials p (k.natDegree + n)).filter (k ∣ ·),
          ((normalizedFactors f).count k : ℂ) * η f := by
    symm
    apply sum_subset (filter_subset _ _)
    intro f hf hnf
    have hnd : ¬ k ∣ f := by simpa [hf] using hnf
    simp [wu1562_euler_count_eq_zero_of_not_dvd k f hnd]
  rw [hfilter]
  symm
  apply sum_bij (fun f _ ↦ k * f)
  · intro f hf
    obtain ⟨hm, hd⟩ := (mem_harcosMonicPolynomials n f).mp hf
    exact mem_filter.mpr ⟨(mem_harcosMonicPolynomials _ _).mpr
      ⟨hk.mul hm, by rw [hk.natDegree_mul hm, hd]⟩, dvd_mul_right k f⟩
  · intro f _ g _ he
    exact mul_left_cancel₀ hk.ne_zero he
  · intro f hf
    obtain ⟨hfm, hd⟩ := (mem_harcosMonicPolynomials _ _).mp (mem_filter.mp hf).1
    obtain ⟨g, rfl⟩ := (mem_filter.mp hf).2
    have hg := hk.of_mul_monic_left hfm
    refine ⟨g, (mem_harcosMonicPolynomials _ _).mpr ⟨hg, ?_⟩, rfl⟩
    rw [hk.natDegree_mul hg] at hd
    omega
  · intro f hf
    have hm := ((mem_harcosMonicPolynomials n f).mp hf).1
    rw [wu1562_euler_count_mul k f hk hi hm, map_mul, Nat.cast_add, Nat.cast_one]
    ring

private theorem wu1562_euler_degree_sum (f : (ZMod p)[X]) (hf : f.Monic) :
    ((normalizedFactors f).map natDegree).sum = f.natDegree := by
  have hprod : (normalizedFactors f).prod = f := by
    simpa [hf.leadingCoeff] using leadingCoeff_mul_prod_normalizedFactors f
  rw [← natDegree_multiset_prod _ (zero_notMem_normalizedFactors f), hprod]

theorem harcosEuler_degree_marked (η : (ZMod p)[X] →* ℂ) (n : ℕ) :
    (n : ℂ) * harcosEulerCoefficient η n =
      ∑ k ∈ harcosEulerPrimes p n, (k.natDegree : ℂ) * harcosEulerMarked η k n := by
  classical
  unfold harcosEulerCoefficient harcosEulerMarked
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro f hf
  obtain ⟨hm, hd⟩ := (mem_harcosMonicPolynomials n f).mp hf
  have hsub : (normalizedFactors f).toFinset ⊆ harcosEulerPrimes p n := by
    intro k hk
    obtain ⟨hi, hkm, hkd⟩ :=
      (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp (Multiset.mem_toFinset.mp hk)
    exact (mem_harcosEulerPrimes n k).mpr
      ⟨hkm, hi, hd ▸ natDegree_le_of_dvd hkd hm.ne_zero⟩
  have hs : ∑ k ∈ harcosEulerPrimes p n,
      k.natDegree * (normalizedFactors f).count k = n := by
    have hdeg := wu1562_euler_degree_sum f hm
    rw [sum_multiset_map_count, hd] at hdeg
    calc
      _ = ∑ k ∈ (normalizedFactors f).toFinset,
          (normalizedFactors f).count k • k.natDegree := by
        simp only [nsmul_eq_mul, mul_comm]
        symm
        apply sum_subset hsub
        intro k _ hk
        have hmem : k ∉ normalizedFactors f := fun h ↦ hk (Multiset.mem_toFinset.mpr h)
        simp [Multiset.count_eq_zero.mpr hmem]
      _ = n := hdeg
  have hsc := congrArg (fun x : ℕ ↦ (x : ℂ)) hs
  push_cast at hsc
  rw [← hsc, sum_mul]
  apply sum_congr rfl
  intro k _
  ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryKloostermanCRT

noncomputable section

open Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem stdAddChar_mul_modulus (q r : ℕ) [NeZero q] [NeZero r] (z : ℤ) :
    ZMod.stdAddChar ((r : ZMod (q * r)) * (z : ZMod (q * r))) =
      ZMod.stdAddChar (z : ZMod q) := by
  rw [← Int.cast_natCast r, ← Int.cast_mul, ZMod.stdAddChar_coe,
    ZMod.stdAddChar_coe]
  congr 1
  push_cast
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne r
  field_simp

theorem zmod_map_inv_of_isUnit {q r : ℕ} (f : ZMod q →+* ZMod r)
    {u : ZMod q} (hu : IsUnit u) : f u⁻¹ = (f u)⁻¹ := by
  obtain ⟨v, rfl⟩ := hu
  rw [ZMod.inv_coe_unit]
  exact (Units.coe_map_inv f.toMonoidHom v).symm.trans
    (ZMod.inv_coe_unit (Units.map f.toMonoidHom v)).symm

theorem stdAddChar_crt (m n : ℕ) [NeZero m] [NeZero n] (h : m.Coprime n)
    (z : ZMod (m * n)) :
    ZMod.stdAddChar z =
      ZMod.stdAddChar ((m.gcdB n : ZMod m) * (ZMod.chineseRemainder h z).1) *
      ZMod.stdAddChar ((m.gcdA n : ZMod n) * (ZMod.chineseRemainder h z).2) := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective z
  have hab : (n : ℤ) * m.gcdB n + (m : ℤ) * m.gcdA n = 1 := by
    have hh := Nat.gcd_eq_gcd_ab m n
    rw [h.gcd_eq_one] at hh
    simpa only [Nat.cast_one, add_comm] using hh.symm
  have he : (a : ZMod (m * n)) =
      (n : ZMod (m * n)) * ((m.gcdB n * a : ℤ) : ZMod (m * n)) +
      (m : ZMod (m * n)) * ((m.gcdA n * a : ℤ) : ZMod (m * n)) := by
    have hh := congrArg (fun t : ℤ ↦ (t : ZMod (m * n))) (congrArg (· * a) hab)
    push_cast at hh
    push_cast
    linear_combination -hh
  have hn : ZMod.stdAddChar
      ((m : ZMod (m * n)) * ((m.gcdA n * a : ℤ) : ZMod (m * n))) =
      ZMod.stdAddChar ((m.gcdA n * a : ℤ) : ZMod n) := by
    rw [← Int.cast_natCast m, ← Int.cast_mul, ZMod.stdAddChar_coe,
      ZMod.stdAddChar_coe]
    congr 1
    push_cast
    have hm : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
    field_simp
  calc
    _ = ZMod.stdAddChar
        ((n : ZMod (m * n)) * ((m.gcdB n * a : ℤ) : ZMod (m * n))) *
        ZMod.stdAddChar
        ((m : ZMod (m * n)) * ((m.gcdA n * a : ℤ) : ZMod (m * n))) := by
      rw [← AddChar.map_add_eq_mul, ← he]
    _ = _ := by
      rw [stdAddChar_mul_modulus, hn]
      simp only [map_intCast, Int.cast_mul, Prod.fst_intCast, Prod.snd_intCast]

theorem completeKloosterman_crt (m n : ℕ) [NeZero m] [NeZero n]
    (h : m.Coprime n) (a d : ℤ) :
    completeKloosterman (m * n) (a : ZMod (m * n)) d =
      completeKloosterman m ((a * m.gcdB n : ℤ) : ZMod m) (d * m.gcdB n) *
      completeKloosterman n ((a * m.gcdA n : ℤ) : ZMod n) (d * m.gcdA n) := by
  classical
  let e := ZMod.chineseRemainder h
  let f : ZMod (m * n) →+* ZMod m := (RingHom.fst _ _).comp e.toRingHom
  let g : ZMod (m * n) →+* ZMod n := (RingHom.snd _ _).comp e.toRingHom
  have hu (u : ZMod (m * n)) : IsUnit u ↔ IsUnit (f u) ∧ IsUnit (g u) := by
    constructor
    · intro hh
      exact ⟨hh.map f, hh.map g⟩
    · intro hh
      have he : IsUnit (e u) := Prod.isUnit_iff.mpr hh
      simpa using he.map e.symm.toRingHom
  simp_rw [completeKloosterman_eq]
  rw [sum_mul]
  simp_rw [mul_sum]
  let F := fun p : ZMod m × ZMod n ↦
      (if IsUnit p.1 then ZMod.stdAddChar
        (((a * m.gcdB n : ℤ) : ZMod m) * p.1 +
          ((d * m.gcdB n : ℤ) : ZMod m) * p.1⁻¹) else 0) *
      (if IsUnit p.2 then ZMod.stdAddChar
        (((a * m.gcdA n : ℤ) : ZMod n) * p.2 +
          ((d * m.gcdA n : ℤ) : ZMod n) * p.2⁻¹) else 0)
  change _ = ∑ x : ZMod m, ∑ y : ZMod n, F (x, y)
  rw [← Fintype.sum_prod_type F]
  apply Fintype.sum_equiv e.toEquiv
  intro u
  change (if IsUnit u then _ else _) =
    (if IsUnit (f u) then _ else _) * (if IsUnit (g u) then _ else _)
  by_cases hunit : IsUnit u
  · have hfg := (hu u).mp hunit
    simp only [hunit, hfg.1, hfg.2, ite_true]
    rw [stdAddChar_crt m n h]
    change ZMod.stdAddChar ((m.gcdB n : ZMod m) *
        f ((a : ZMod (m * n)) * u + (d : ZMod (m * n)) * u⁻¹)) *
      ZMod.stdAddChar ((m.gcdA n : ZMod n) *
        g ((a : ZMod (m * n)) * u + (d : ZMod (m * n)) * u⁻¹)) = _
    simp only [map_add, map_mul, map_intCast, zmod_map_inv_of_isUnit _ hunit,
      Int.cast_mul]
    rw [show f u = (e.toEquiv u).1 from rfl, show g u = (e.toEquiv u).2 from rfl]
    congr 2 <;> ring
  · have hfg := not_and_or.mp (mt (hu u).mpr hunit)
    rcases hfg with hf | hg
    · simp [hunit, hf]
    · simp [hunit, hg]

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryKloostermanDescent

noncomputable section

open Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem completeKloosterman_eq_sum_units (q : ℕ) [NeZero q] (a : ZMod q) (d : ℤ) :
    completeKloosterman q a d =
      ∑ u : (ZMod q)ˣ, ZMod.stdAddChar (a * (u : ZMod q) +
        (d : ZMod q) * (↑u⁻¹ : ZMod q)) := by
  classical
  rw [completeKloosterman_eq]
  symm
  apply Fintype.sum_of_injective Units.val Units.val_injective
  · intro u hu
    have hn : ¬ IsUnit u := by
      rintro ⟨v, rfl⟩
      exact hu ⟨v, rfl⟩
    simp [hn]
  · intro u
    simp [u.isUnit, ZMod.inv_coe_unit]

private theorem wu1543_sum_comp_surjective_mul_card {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H] (f : G →* H) (hf : Function.Surjective f) (F : H → ℂ) :
    (Fintype.card H : ℂ) * (∑ x : G, F (f x)) =
      (Fintype.card G : ℂ) * ∑ y : H, F y := by
  have shift (y : H) : ∑ x : G, F (y * f x) = ∑ x : G, F (f x) := by
    obtain ⟨v, rfl⟩ := hf y
    have ht := Equiv.sum_comp (Equiv.mulLeft v) (fun x : G ↦ F (f x))
    change ∑ x : G, F (f (v * x)) = _ at ht
    simpa only [map_mul] using ht
  have shiftR (x : H) : ∑ y : H, F (y * x) = ∑ y : H, F y :=
    Equiv.sum_comp (Equiv.mulRight x) F
  calc
    _ = ∑ y : H, ∑ x : G, F (y * f x) := by simp only [shift, sum_const,
      card_univ, nsmul_eq_mul]
    _ = ∑ x : G, ∑ y : H, F (y * f x) := sum_comm
    _ = _ := by
      simp_rw [shiftR]
      simp

theorem stdAddChar_mul_modulus_cast (q r : ℕ) [NeZero q] [NeZero r]
    (z : ZMod (q * r)) :
    ZMod.stdAddChar ((r : ZMod (q * r)) * z) =
      ZMod.stdAddChar (ZMod.castHom (Nat.dvd_mul_right q r) (ZMod q) z) := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective z
  simpa only [map_intCast] using stdAddChar_mul_modulus q r z

theorem completeKloosterman_common_factor_mul (q r : ℕ) [NeZero q] [NeZero r]
    (a d : ℤ) :
    (q.totient : ℂ) *
        completeKloosterman (q * r) ((r * a : ℤ) : ZMod (q * r)) (r * d) =
      ((q * r).totient : ℂ) * completeKloosterman q (a : ZMod q) d := by
  let h : q ∣ q * r := Nat.dvd_mul_right q r
  let f := ZMod.unitsMap h
  let F : (ZMod q)ˣ → ℂ := fun u ↦
    ZMod.stdAddChar ((a : ZMod q) * (↑u : ZMod q) + (d : ZMod q) * (↑u⁻¹ : ZMod q))
  have phase (u : (ZMod (q * r))ˣ) :
      ZMod.stdAddChar (((r * a : ℤ) : ZMod (q * r)) * (↑u : ZMod (q * r)) +
        ((r * d : ℤ) : ZMod (q * r)) * (↑u⁻¹ : ZMod (q * r))) = F (f u) := by
    rw [show ((r * a : ℤ) : ZMod (q * r)) * (↑u : ZMod (q * r)) +
        ((r * d : ℤ) : ZMod (q * r)) * (↑u⁻¹ : ZMod (q * r)) =
        (r : ZMod (q * r)) * ((a : ZMod (q * r)) * (↑u : ZMod (q * r)) +
          (d : ZMod (q * r)) * (↑u⁻¹ : ZMod (q * r))) by push_cast; ring]
    rw [stdAddChar_mul_modulus_cast]
    simp only [map_add, map_mul, map_intCast]
    rfl
  simp_rw [completeKloosterman_eq_sum_units, phase]
  simpa only [ZMod.card_units_eq_totient] using
    wu1543_sum_comp_surjective_mul_card f (ZMod.unitsMap_surjective h) F

theorem completeKloosterman_common_factor (q r : ℕ) [NeZero q] [NeZero r]
    (a d : ℤ) :
    completeKloosterman (q * r) ((r * a : ℤ) : ZMod (q * r)) (r * d) =
      (((q * r).totient : ℂ) / (q.totient : ℂ)) *
        completeKloosterman q (a : ZMod q) d := by
  have hq : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  apply (mul_left_cancel₀ hq)
  rw [completeKloosterman_common_factor_mul]
  field_simp

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryKloostermanPrimePower

noncomputable section

open Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem completeKloosterman_symm (q : ℕ) [NeZero q] (a d : ℤ) :
    completeKloosterman q (a : ZMod q) d =
      completeKloosterman q (d : ZMod q) a := by
  simp_rw [completeKloosterman_eq_sum_units]
  apply Fintype.sum_equiv (Equiv.inv (ZMod q)ˣ)
  intro u
  change ZMod.stdAddChar ((a : ZMod q) * (↑u : ZMod q) +
      (d : ZMod q) * (↑u⁻¹ : ZMod q)) =
    ZMod.stdAddChar ((d : ZMod q) * (↑u⁻¹ : ZMod q) +
      (a : ZMod q) * (↑(u⁻¹)⁻¹ : ZMod q))
  rw [inv_inv, add_comm]

private theorem wu1544_shifted_inverse_product {q : ℕ} (u t : ZMod q) (hu : IsUnit u)
    (ht : t ^ 2 = 0) :
    (u + t) * (u⁻¹ - t * (u⁻¹) ^ 2) = 1 := by
  have hi := ZMod.mul_inv_of_unit u hu
  linear_combination (1 - t * u⁻¹) * hi - (u⁻¹) ^ 2 * ht

theorem zmod_isUnit_add_square_zero {q : ℕ} (u t : ZMod q) (ht : t ^ 2 = 0) :
    IsUnit (u + t) ↔ IsUnit u := by
  have step (v s : ZMod q) (hv : IsUnit v) (hs : s ^ 2 = 0) : IsUnit (v + s) :=
    isUnit_iff_exists_inv.mpr ⟨_, wu1544_shifted_inverse_product v s hv hs⟩
  constructor
  · intro hu
    simpa only [add_neg_cancel_right] using step (u + t) (-t) hu (by simpa using ht)
  · intro hu
    exact step u t hu ht

theorem zmod_inv_add_square_zero {q : ℕ} (u t : ZMod q)
    (hu : IsUnit u) (ht : t ^ 2 = 0) :
    (u + t)⁻¹ = u⁻¹ - t * (u⁻¹) ^ 2 := by
  have hs := wu1544_shifted_inverse_product u t hu ht
  have hi := ZMod.inv_mul_of_unit (u + t) ((zmod_isUnit_add_square_zero u t ht).mpr hu)
  calc
    _ = (u + t)⁻¹ * ((u + t) * (u⁻¹ - t * (u⁻¹) ^ 2)) := by rw [hs, mul_one]
    _ = _ := by rw [← mul_assoc, hi, one_mul]

theorem completeKloosterman_vanish_of_square_zero_shift (q : ℕ) [NeZero q]
    (a t : ZMod q) (d : ℤ) (ht : t ^ 2 = 0) (hdt : (d : ZMod q) * t = 0)
    (hat : ZMod.stdAddChar (a * t) ≠ 1) :
    completeKloosterman q a d = 0 := by
  classical
  let F : ZMod q → ℂ := fun u ↦
    if IsUnit u then ZMod.stdAddChar (a * u + (d : ZMod q) * u⁻¹) else 0
  have shift (u : ZMod q) : F (u + t) = ZMod.stdAddChar (a * t) * F u := by
    dsimp only [F]
    simp only [zmod_isUnit_add_square_zero u t ht]
    by_cases hu : IsUnit u
    · simp only [hu, ite_true]
      rw [zmod_inv_add_square_zero u t hu ht]
      have he : a * (u + t) + (d : ZMod q) * (u⁻¹ - t * (u⁻¹) ^ 2) =
          a * t + (a * u + (d : ZMod q) * u⁻¹) := by
        linear_combination -(u⁻¹) ^ 2 * hdt
      rw [he, AddChar.map_add_eq_mul]
    · simp [hu]
  have hs : ∑ u : ZMod q, F (u + t) = ∑ u : ZMod q, F u :=
    Equiv.sum_comp (Equiv.addRight t) F
  simp_rw [shift, ← mul_sum] at hs
  have hz : (ZMod.stdAddChar (a * t) - 1) * (∑ u : ZMod q, F u) = 0 := by
    linear_combination hs
  rw [completeKloosterman_eq]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hat)

theorem completeKloosterman_prime_power_vanish (p k : ℕ) [Fact p.Prime]
    (a d : ℤ) (ha : ¬ (p : ℤ) ∣ a) (hd : (p : ℤ) ∣ d) :
    completeKloosterman (p * p ^ (k + 1)) (a : ZMod (p * p ^ (k + 1))) d = 0 := by
  let t : ZMod (p * p ^ (k + 1)) := (p ^ (k + 1) : ℕ)
  have ht : t ^ 2 = 0 := by
    change ((p ^ (k + 1) : ℕ) : ZMod (p * p ^ (k + 1))) ^ 2 = 0
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    refine ⟨p ^ k, ?_⟩
    rw [pow_succ]
    ring
  have hdt : (d : ZMod (p * p ^ (k + 1))) * t = 0 := by
    obtain ⟨b, rfl⟩ := hd
    change ((p * b : ℤ) : ZMod (p * p ^ (k + 1))) * (p ^ (k + 1) : ℕ) = 0
    push_cast
    have hq : (p : ZMod (p * p ^ (k + 1))) * (p : ZMod (p * p ^ (k + 1))) ^ (k + 1) = 0 := by
      rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_self]
    linear_combination (b : ZMod (p * p ^ (k + 1))) * hq
  apply completeKloosterman_vanish_of_square_zero_shift _ _ t d ht hdt
  change ZMod.stdAddChar ((a : ZMod (p * p ^ (k + 1))) *
    ((p ^ (k + 1) : ℕ) : ZMod (p * p ^ (k + 1)))) ≠ 1
  rw [mul_comm (a : ZMod (p * p ^ (k + 1))), stdAddChar_mul_modulus]
  intro hh
  have hz : (a : ZMod p) = 0 :=
    ZMod.injective_stdAddChar (hh.trans (AddChar.map_zero_eq_one ZMod.stdAddChar).symm)
  exact ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hz)

theorem completeKloosterman_prime_power_vanish_left (p k : ℕ) [Fact p.Prime]
    (a d : ℤ) (ha : (p : ℤ) ∣ a) (hd : ¬ (p : ℤ) ∣ d) :
    completeKloosterman (p * p ^ (k + 1)) (a : ZMod (p * p ^ (k + 1))) d = 0 := by
  rw [completeKloosterman_symm]
  exact completeKloosterman_prime_power_vanish p k d a hd ha

theorem completeKloosterman_prime_zero_frequency (p : ℕ) [Fact p.Prime]
    (a : ZMod p) (ha : a ≠ 0) :
    completeKloosterman p a 0 = -1 := by
  classical
  have hs : ∑ u : ZMod p, ZMod.stdAddChar (a * u) = 0 :=
    AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p ha)
  rw [completeKloosterman_eq]
  simp only [Int.cast_zero, zero_mul, add_zero]
  calc
    _ = ∑ u : ZMod p, (ZMod.stdAddChar (a * u) - if u = 0 then 1 else 0) := by
      apply sum_congr rfl
      intro u _
      by_cases hu : u = 0 <;> simp [hu, isUnit_iff_ne_zero]
    _ = -1 := by rw [sum_sub_distrib, hs]; simp

theorem completeKloosterman_prime_zero_left (p : ℕ) [Fact p.Prime]
    (d : ℤ) (hd : ¬ (p : ℤ) ∣ d) :
    completeKloosterman p 0 d = -1 := by
  have he := completeKloosterman_symm p 0 d
  simp only [Int.cast_zero] at he
  rw [he]
  exact completeKloosterman_prime_zero_frequency p _ (fun hz ↦
    hd ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hz))

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryKloostermanStationary

noncomputable section

open Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

private theorem wu1545_sum_localize_eigenvalue {ι : Type*} [Fintype ι]
    (e : ι ≃ ι) (F c : ι → ℂ) (hc : ∀ x, c (e x) = c x)
    (hF : ∀ x, F (e x) = c x * F x) :
    ∑ x, F x = ∑ x, if c x = 1 then F x else 0 := by
  classical
  let G : ι → ℂ := fun x ↦ if c x = 1 then 0 else F x / (c x - 1)
  have hg (x : ι) : G (e x) - G x = if c x = 1 then 0 else F x := by
    simp only [G, hc, hF]
    by_cases hx : c x = 1
    · simp [hx]
    · simp only [hx, ite_false]
      field_simp
  have hz : (∑ x, if c x = 1 then 0 else F x) = 0 := by
    simp_rw [← hg]
    rw [sum_sub_distrib, Equiv.sum_comp, sub_self]
  calc
    _ = (∑ x, if c x = 1 then F x else 0) +
        (∑ x, if c x = 1 then 0 else F x) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      split_ifs <;> simp
    _ = _ := by rw [hz, add_zero]

theorem completeKloosterman_square_zero_localization (q : ℕ) [NeZero q]
    (a t : ZMod q) (d : ℤ) (ht : t ^ 2 = 0) :
    completeKloosterman q a d =
      ∑ u : ZMod q, if IsUnit u ∧ t * (a * u ^ 2 - (d : ZMod q)) = 0 then
        ZMod.stdAddChar (a * u + (d : ZMod q) * u⁻¹) else 0 := by
  classical
  let F : ZMod q → ℂ := fun u ↦
    if IsUnit u then ZMod.stdAddChar (a * u + (d : ZMod q) * u⁻¹) else 0
  let c : ZMod q → ℂ := fun u ↦
    if IsUnit u then ZMod.stdAddChar (t * (a - (d : ZMod q) * (u⁻¹) ^ 2)) else 1
  have hc (u : ZMod q) : c (u + t) = c u := by
    simp only [c, zmod_isUnit_add_square_zero u t ht]
    by_cases hu : IsUnit u
    · simp only [hu, ite_true]
      rw [zmod_inv_add_square_zero u t hu ht]
      congr 1
      linear_combination (d : ZMod q) * (2 * (u⁻¹) ^ 3 - t * (u⁻¹) ^ 4) * ht
    · simp [hu]
  have hF (u : ZMod q) : F (u + t) = c u * F u := by
    simp only [F, c, zmod_isUnit_add_square_zero u t ht]
    by_cases hu : IsUnit u
    · simp only [hu, ite_true]
      rw [zmod_inv_add_square_zero u t hu ht, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    · simp [hu]
  have hchar (u : ZMod q) (hu : IsUnit u) :
      c u = 1 ↔ t * (a * u ^ 2 - (d : ZMod q)) = 0 := by
    simp only [c, hu, ite_true]
    have hi := ZMod.mul_inv_of_unit u hu
    have hzero : ZMod.stdAddChar (t * (a - (d : ZMod q) * (u⁻¹) ^ 2)) = 1 ↔
        t * (a - (d : ZMod q) * (u⁻¹) ^ 2) = 0 := by
      rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := q)),
        ZMod.injective_stdAddChar.eq_iff]
    rw [hzero]
    constructor
    · intro hh
      calc
        _ = (t * (a - (d : ZMod q) * (u⁻¹) ^ 2)) * u ^ 2 := by
          calc
            _ = t * (a * u ^ 2 - (d : ZMod q) * (u * u⁻¹) ^ 2) := by rw [hi]; ring
            _ = _ := by ring
        _ = 0 := by rw [hh, zero_mul]
    · intro hh
      calc
        _ = (t * (a * u ^ 2 - (d : ZMod q))) * (u⁻¹) ^ 2 := by
          calc
            _ = t * (a * (u * u⁻¹) ^ 2 - (d : ZMod q) * (u⁻¹) ^ 2) := by rw [hi]; ring
            _ = _ := by ring
        _ = 0 := by rw [hh, zero_mul]
  rw [completeKloosterman_eq]
  change (∑ u, F u) = _
  rw [wu1545_sum_localize_eigenvalue (Equiv.addRight t) F c hc hF]
  apply sum_congr rfl
  intro u _
  by_cases hu : IsUnit u
  · simp only [hchar u hu, F, hu, ite_true, true_and]
  · simp [F, hu]

theorem zmod_mul_modulus_eq_zero_iff (q r : ℕ) [NeZero q] [NeZero r]
    (z : ZMod (q * r)) :
    (r : ZMod (q * r)) * z = 0 ↔
      ZMod.castHom (Nat.dvd_mul_right q r) (ZMod q) z = 0 := by
  have hq (x : ZMod q) : ZMod.stdAddChar x = 1 ↔ x = 0 := by
    rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := q)),
      ZMod.injective_stdAddChar.eq_iff]
  have hqr (x : ZMod (q * r)) : ZMod.stdAddChar x = 1 ↔ x = 0 := by
    rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := q * r)),
      ZMod.injective_stdAddChar.eq_iff]
  rw [← hqr, stdAddChar_mul_modulus_cast, hq]

theorem completeKloosterman_square_modulus_localization (m : ℕ) [NeZero m]
    (a d : ℤ) :
    completeKloosterman (m * m) (a : ZMod (m * m)) d =
      ∑ u : ZMod (m * m),
        if IsUnit u ∧ (a : ZMod m) *
            (ZMod.castHom (Nat.dvd_mul_right m m) (ZMod m) u) ^ 2 = (d : ZMod m)
        then ZMod.stdAddChar ((a : ZMod (m * m)) * u + (d : ZMod (m * m)) * u⁻¹)
        else 0 := by
  have ht : (m : ZMod (m * m)) ^ 2 = 0 := by
    rw [pow_two, ← Nat.cast_mul, ZMod.natCast_self]
  rw [completeKloosterman_square_zero_localization _ _ (m : ZMod (m * m)) _ ht]
  simp only [zmod_mul_modulus_eq_zero_iff, map_sub, map_mul, map_pow, map_intCast,
    sub_eq_zero]

theorem completeKloosterman_square_modulus_norm_le (m : ℕ) [NeZero m] (a d : ℤ) :
    ‖completeKloosterman (m * m) (a : ZMod (m * m)) d‖ ≤
      ((univ.filter fun u : ZMod (m * m) ↦ IsUnit u ∧
        (a : ZMod m) * (ZMod.castHom (Nat.dvd_mul_right m m) (ZMod m) u) ^ 2 =
          (d : ZMod m)).card : ℝ) := by
  classical
  rw [completeKloosterman_square_modulus_localization]
  convert norm_sum_le univ (fun u : ZMod (m * m) ↦
    if IsUnit u ∧ (a : ZMod m) *
        (ZMod.castHom (Nat.dvd_mul_right m m) (ZMod m) u) ^ 2 = (d : ZMod m)
    then ZMod.stdAddChar ((a : ZMod (m * m)) * u + (d : ZMod (m * m)) * u⁻¹)
    else 0) using 1
  simp only [apply_ite norm, stdAddChar_norm, norm_zero, sum_boole]

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryKloostermanPrimeSquare

noncomputable section

open Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem zmod_reduction_fiber_card (q r : ℕ) [NeZero q] [NeZero r] (v : ZMod q) :
    (univ.filter fun u : ZMod (q * r) ↦
      ZMod.castHom (Nat.dvd_mul_right q r) (ZMod q) u = v).card = r := by
  classical
  let f := ZMod.castHom (Nat.dvd_mul_right q r) (ZMod q)
  have hf := ZMod.castHom_surjective (Nat.dvd_mul_right q r)
  have hc (w : ZMod q) :
      (univ.filter fun u : ZMod (q * r) ↦ f u = w).card =
        (univ.filter fun u : ZMod (q * r) ↦ f u = v).card :=
    AddMonoidHom.card_fiber_eq_of_mem_range f.toAddMonoidHom (hf w) (hf v)
  have hsum := sum_card_fiberwise_eq_card_filter
    (univ : Finset (ZMod (q * r))) (univ : Finset (ZMod q)) f
  simp only [hc, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mem_univ,
    filter_true] at hsum
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos q) hsum

theorem zmod_reduction_preimage_card (q r : ℕ) [NeZero q] [NeZero r]
    (s : Finset (ZMod q)) :
    (univ.filter fun u : ZMod (q * r) ↦
      ZMod.castHom (Nat.dvd_mul_right q r) (ZMod q) u ∈ s).card = s.card * r := by
  classical
  rw [← sum_card_fiberwise_eq_card_filter, sum_congr rfl (fun v _ ↦
    zmod_reduction_fiber_card q r v), sum_const, nsmul_eq_mul]
  rfl

theorem completeKloosterman_square_modulus_norm_le_roots (m : ℕ) [NeZero m]
    (a d : ℤ) :
    ‖completeKloosterman (m * m) (a : ZMod (m * m)) d‖ ≤
      (m : ℝ) * ((univ.filter fun v : ZMod m ↦ (a : ZMod m) * v ^ 2 =
        (d : ZMod m)).card : ℝ) := by
  classical
  refine (completeKloosterman_square_modulus_norm_le m a d).trans ?_
  let s := univ.filter fun v : ZMod m ↦ (a : ZMod m) * v ^ 2 = (d : ZMod m)
  have hle : (univ.filter fun u : ZMod (m * m) ↦ IsUnit u ∧
      (a : ZMod m) * (ZMod.castHom (Nat.dvd_mul_right m m) (ZMod m) u) ^ 2 =
        (d : ZMod m)).card ≤
      (univ.filter fun u : ZMod (m * m) ↦
        ZMod.castHom (Nat.dvd_mul_right m m) (ZMod m) u ∈ s).card := by
    apply card_le_card
    intro u hu
    simp only [mem_filter, mem_univ, true_and, s] at hu ⊢
    exact hu.2
  rw [zmod_reduction_preimage_card] at hle
  exact_mod_cast (hle.trans_eq (Nat.mul_comm s.card m))

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryTwoPowerRoots

noncomputable section

open Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

private theorem wu1570_two_power_dvd_factor (n : ℕ) (x y : ℤ)
    (hx : ¬ 4 ∣ x) (hxy : (2 : ℤ) ^ (n + 1) ∣ x * y) :
    (2 : ℤ) ^ n ∣ y := by
  by_cases hx2 : (2 : ℤ) ∣ x
  · obtain ⟨z, rfl⟩ := hx2
    have hz : ¬ (2 : ℤ) ∣ z := by
      rintro ⟨w, rfl⟩
      apply hx
      exact ⟨w, by ring⟩
    have hh : (2 : ℤ) ^ n ∣ z * y := by
      apply (mul_dvd_mul_iff_left (show (2 : ℤ) ≠ 0 by norm_num)).mp
      simpa only [pow_succ', mul_assoc] using hxy
    exact Int.prime_two.pow_dvd_of_dvd_mul_left n hz hh
  · exact (pow_dvd_pow 2 (Nat.le_succ n)).trans
      (Int.prime_two.pow_dvd_of_dvd_mul_left (n + 1) hx2 hxy)

private theorem wu1570_two_power_square_congruence (n : ℕ) (x y : ℤ)
    (hy : ¬ (2 : ℤ) ∣ y) (hxy : (2 : ℤ) ^ (n + 1) ∣ x ^ 2 - y ^ 2) :
    (2 : ℤ) ^ n ∣ x - y ∨ (2 : ℤ) ^ n ∣ x + y := by
  have hp : (2 : ℤ) ^ (n + 1) ∣ (x - y) * (x + y) := by
    convert hxy using 1
    ring
  by_cases hm : (4 : ℤ) ∣ x - y
  · have hn : ¬ (4 : ℤ) ∣ x + y := by
      intro hn
      obtain ⟨u, hu⟩ := hm
      obtain ⟨v, hv⟩ := hn
      exact hy ⟨v - u, by omega⟩
    exact Or.inl (wu1570_two_power_dvd_factor n (x + y) (x - y) hn
      (by simpa only [mul_comm] using hp))
  · exact Or.inr (wu1570_two_power_dvd_factor n (x - y) (x + y) hm hp)

theorem two_power_unit_quadratic_root_card_le_four (n : ℕ) (a d : ℤ)
    (ha : ¬ (2 : ℤ) ∣ a) :
    (univ.filter fun v : ZMod (2 ^ n * 2) ↦
      IsUnit v ∧ (a : ZMod (2 ^ n * 2)) * v ^ 2 = (d : ZMod (2 ^ n * 2))).card ≤
      4 := by
  classical
  let s := univ.filter fun v : ZMod (2 ^ n * 2) ↦
    IsUnit v ∧ (a : ZMod (2 ^ n * 2)) * v ^ 2 = (d : ZMod (2 ^ n * 2))
  let f := ZMod.castHom (Nat.dvd_mul_right (2 ^ n) 2) (ZMod (2 ^ n))
  by_cases hs : s.Nonempty
  · obtain ⟨v, hv⟩ := hs
    obtain ⟨y, rfl⟩ := ZMod.intCast_surjective v
    have hv' := (mem_filter.mp hv).2
    have hy : ¬ (2 : ℤ) ∣ y := by
      intro hy
      have hunit := hv'.1.map
        (ZMod.castHom (show 2 ∣ 2 ^ n * 2 from dvd_mul_left 2 _) (ZMod 2))
      have hz : (y : ZMod 2) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd y 2).mpr hy
      exact hunit.ne_zero (by simpa only [map_intCast] using hz)
    have hsub : s ⊆ univ.filter fun u ↦ f u ∈ ({f (y : ZMod (2 ^ n * 2)),
        -f (y : ZMod (2 ^ n * 2))} : Finset (ZMod (2 ^ n))) := by
      intro u hu
      obtain ⟨x, rfl⟩ := ZMod.intCast_surjective u
      have hu' := (mem_filter.mp hu).2
      have hz : ((a * (x ^ 2 - y ^ 2) : ℤ) : ZMod (2 ^ n * 2)) = 0 := by
        push_cast
        linear_combination hu'.2 - hv'.2
      have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
      have hsq : (2 : ℤ) ^ (n + 1) ∣ x ^ 2 - y ^ 2 := by
        apply Int.prime_two.pow_dvd_of_dvd_mul_left (n + 1) ha
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ] using hdvd
      have he := wu1570_two_power_square_congruence n x y hy hsq
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
        f, map_intCast]
      rcases he with hm | hp
      · left
        apply sub_eq_zero.mp
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd (x - y) (2 ^ n)).mpr
          (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hm)
        simpa only [Int.cast_sub] using this
      · right
        apply eq_neg_iff_add_eq_zero.mpr
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd (x + y) (2 ^ n)).mpr
          (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hp)
        simpa only [Int.cast_add] using this
    have hc := card_le_card hsub
    rw [zmod_reduction_preimage_card] at hc
    have hcard : ({f (y : ZMod (2 ^ n * 2)),
        -f (y : ZMod (2 ^ n * 2))} : Finset (ZMod (2 ^ n))).card ≤ 2 :=
      (card_insert_le _ _).trans (by simp)
    exact hc.trans (Nat.mul_le_mul_right 2 hcard)
  · change s.card ≤ 4
    rw [not_nonempty_iff_eq_empty.mp hs]
    simp

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryOddPrimePowerRoots

noncomputable section

open Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem oddPrimePower_isUnit_of_reduction_ne_zero (p k : ℕ) [Fact p.Prime]
    (hk : 1 ≤ k) (x : ZMod (p ^ k))
    (hx : ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p) x ≠ 0) :
    IsUnit x := by
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  apply (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mpr
  intro hd
  apply hx
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff]
  exact hd

theorem oddPrimePower_intCast_isUnit (p k : ℕ) [Fact p.Prime] (a : ℤ)
    (ha : ¬ (p : ℤ) ∣ a) : IsUnit (a : ZMod (p ^ k)) := by
  rcases k with _ | k
  · change IsUnit (a : ZMod 1)
    rw [Subsingleton.elim (a : ZMod 1) 1]
    exact isUnit_one
  apply oddPrimePower_isUnit_of_reduction_ne_zero p (k + 1) (by omega)
  intro hz
  exact ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp (by
    simpa only [map_intCast] using hz))

theorem oddPrimePower_sq_eq_sq (p k : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hk : 1 ≤ k) (u v : ZMod (p ^ k)) (hu : IsUnit u)
    (he : u ^ 2 = v ^ 2) : u = v ∨ u = -v := by
  let f := ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p)
  have hu0 : f u ≠ 0 := (hu.map f).ne_zero
  have hp0 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact ((Nat.dvd_prime Nat.prime_two).mp hd).elim (Fact.out : p.Prime).ne_one hp2
  have hprod : (u - v) * (u + v) = 0 := by linear_combination he
  by_cases hs : f (u + v) = 0
  · have ht : f (u - v) ≠ 0 := by
      intro ht
      have hh : (2 : ZMod p) * f u = 0 := by
        simp only [map_add] at hs
        simp only [map_sub] at ht
        linear_combination hs + ht
      exact (mul_ne_zero hp0 hu0) hh
    have hv := oddPrimePower_isUnit_of_reduction_ne_zero p k hk (u - v) ht
    right
    exact eq_neg_of_add_eq_zero_left ((hv.mul_right_eq_zero).mp hprod)
  · have hv := oddPrimePower_isUnit_of_reduction_ne_zero p k hk (u + v) hs
    left
    exact sub_eq_zero.mp ((hv.mul_left_eq_zero).mp hprod)

theorem oddPrimePower_quadratic_root_card_le_two (p k : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (hk : 1 ≤ k) (a d : ZMod (p ^ k))
    (ha : IsUnit a) (hd : IsUnit d) :
    (univ.filter fun u : ZMod (p ^ k) ↦ a * u ^ 2 = d).card ≤ 2 := by
  classical
  let s := univ.filter fun u : ZMod (p ^ k) ↦ a * u ^ 2 = d
  by_cases hs : s.Nonempty
  · obtain ⟨v, hv⟩ := hs
    have hv' : a * v ^ 2 = d := (mem_filter.mp hv).2
    have hsub : s ⊆ {v, -v} := by
      intro u hu
      have hu' := (mem_filter.mp hu).2
      have huunit : IsUnit u := by
        have : IsUnit (a * u ^ 2) := hu'.symm ▸ hd
        exact (isUnit_pow_iff (by omega : 2 ≠ 0)).mp (isUnit_of_mul_isUnit_right this)
      have he : u ^ 2 = v ^ 2 := ha.mul_left_cancel (hu'.trans hv'.symm)
      simpa only [mem_insert, mem_singleton] using
        oddPrimePower_sq_eq_sq p k hp2 hk u v huunit he
    exact (card_le_card hsub).trans (card_insert_le _ _ |>.trans (by simp))
  · change s.card ≤ 2
    rw [not_nonempty_iff_eq_empty.mp hs]
    simp

theorem completeKloosterman_odd_even_power_norm_le (p r : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (hr : 1 ≤ r) (a d : ℤ)
    (ha : ¬ (p : ℤ) ∣ a) (hd : ¬ (p : ℤ) ∣ d) :
    ‖completeKloosterman (p ^ r * p ^ r) (a : ZMod (p ^ r * p ^ r)) d‖ ≤
      2 * (p : ℝ) ^ r := by
  have hroot := oddPrimePower_quadratic_root_card_le_two p r hp2 hr
    (a : ZMod (p ^ r)) (d : ZMod (p ^ r))
    (oddPrimePower_intCast_isUnit p r a ha) (oddPrimePower_intCast_isUnit p r d hd)
  have hR : ((univ.filter fun u : ZMod (p ^ r) ↦ (a : ZMod (p ^ r)) * u ^ 2 =
      (d : ZMod (p ^ r))).card : ℝ) ≤ 2 := by exact_mod_cast hroot
  refine (completeKloosterman_square_modulus_norm_le_roots (p ^ r) a d).trans ?_
  simpa only [Nat.cast_pow, mul_comm] using
    mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg (p ^ r) : (0 : ℝ) ≤ (p ^ r : ℕ))

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryOddPrimePowerGauss

noncomputable section

open Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem oddPrimePower_quadratic_gauss_norm (p : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (A B : ZMod p) (hA : A ≠ 0) :
    ‖∑ x : ZMod p, ZMod.stdAddChar (A * x ^ 2 + B * x)‖ = Real.sqrt (p : ℝ) := by
  classical
  let ψ : AddChar (ZMod p) ℂ := ZMod.stdAddChar
  let S := ∑ x : ZMod p, ψ (A * x ^ 2 + B * x)
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact ((Nat.dvd_prime Nat.prime_two).mp hd).elim (Fact.out : p.Prime).ne_one hp2
  have hs : S * starRingEnd ℂ S = (p : ℂ) := by
    calc
      _ = ∑ x : ZMod p, ∑ y : ZMod p,
          ψ (A * x ^ 2 + B * x - (A * y ^ 2 + B * y)) := by
        simp only [S, map_sum, sum_mul, mul_sum, sub_eq_add_neg,
          AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
        exact sum_comm
      _ = ∑ y : ZMod p, ∑ x : ZMod p,
          ψ (A * (x + y) ^ 2 + B * (x + y) - (A * y ^ 2 + B * y)) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro y _
        exact (Equiv.sum_comp (Equiv.addRight y)
          (fun x ↦ ψ (A * x ^ 2 + B * x - (A * y ^ 2 + B * y)))).symm
      _ = ∑ x : ZMod p, ψ (A * x ^ 2 + B * x) *
          ∑ y : ZMod p, ψ ((2 * A * x) * y) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro x _
        rw [mul_sum]
        apply sum_congr rfl
        intro y _
        rw [← AddChar.map_add_eq_mul]
        congr 1
        ring
      _ = (p : ℂ) := by
        rw [sum_eq_single 0]
        · simp only [mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero,
            AddChar.map_zero_eq_one, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
            mul_one, one_mul]
        · intro x _ hx
          have hzero : ∑ y : ZMod p, ψ ((2 * A * x) * y) = 0 :=
            AddChar.sum_eq_zero_of_ne_one
              (ZMod.isPrimitive_stdAddChar p (mul_ne_zero (mul_ne_zero htwo hA) hx))
          rw [hzero, mul_zero]
        · simp
  have hsq : ‖S‖ ^ 2 = (p : ℝ) := by
    have he := (Complex.mul_conj S).symm.trans hs
    rw [Complex.normSq_eq_norm_sq] at he
    exact_mod_cast he
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (Nat.cast_nonneg p)]
  exact hsq

theorem oddPrimePower_sum_reduction (q r : ℕ) [NeZero q] [NeZero r]
    (F : ZMod q → ℂ) :
    (∑ x : ZMod (q * r), F (ZMod.castHom (Nat.dvd_mul_right q r) (ZMod q) x)) =
      (r : ℂ) * ∑ y : ZMod q, F y := by
  classical
  let f := ZMod.castHom (Nat.dvd_mul_right q r) (ZMod q)
  calc
    _ = ∑ y : ZMod q, ∑ x ∈ univ.filter (fun x ↦ f x = y), F (f x) :=
      (sum_fiberwise univ f (fun x ↦ F (f x))).symm
    _ = ∑ y : ZMod q, (r : ℂ) * F y := by
      apply sum_congr rfl
      intro y _
      rw [sum_congr rfl (fun x hx ↦ congrArg F (mem_filter.mp hx).2)]
      simp only [sum_const, nsmul_eq_mul, f, zmod_reduction_fiber_card]
    _ = _ := (mul_sum _ _ _).symm

private theorem wu1548_oddPrimePower_shifted_inverse_product {q : ℕ} (u t : ZMod q)
    (hu : IsUnit u) (ht : t ^ 3 = 0) :
    (u + t) * (u⁻¹ - t * (u⁻¹) ^ 2 + t ^ 2 * (u⁻¹) ^ 3) = 1 := by
  have hi := ZMod.mul_inv_of_unit u hu
  linear_combination (1 - t * u⁻¹ + t ^ 2 * (u⁻¹) ^ 2) * hi + (u⁻¹) ^ 3 * ht

theorem oddPrimePower_isUnit_add_cube_zero {q : ℕ} (u t : ZMod q)
    (ht : t ^ 3 = 0) : IsUnit (u + t) ↔ IsUnit u := by
  have step (v s : ZMod q) (hv : IsUnit v) (hs : s ^ 3 = 0) : IsUnit (v + s) :=
    isUnit_iff_exists_inv.mpr ⟨_, wu1548_oddPrimePower_shifted_inverse_product v s hv hs⟩
  constructor
  · intro hu
    simpa only [add_neg_cancel_right] using step (u + t) (-t) hu (by
      rw [neg_pow, ht, mul_zero])
  · exact fun hu ↦ step u t hu ht

theorem oddPrimePower_inv_add_cube_zero {q : ℕ} (u t : ZMod q)
    (hu : IsUnit u) (ht : t ^ 3 = 0) :
    (u + t)⁻¹ = u⁻¹ - t * (u⁻¹) ^ 2 + t ^ 2 * (u⁻¹) ^ 3 := by
  have hs := wu1548_oddPrimePower_shifted_inverse_product u t hu ht
  have hi := ZMod.inv_mul_of_unit (u + t)
    ((oddPrimePower_isUnit_add_cube_zero u t ht).mpr hu)
  calc
    _ = (u + t)⁻¹ * ((u + t) * (u⁻¹ - t * (u⁻¹) ^ 2 + t ^ 2 * (u⁻¹) ^ 3)) := by
      rw [hs, mul_one]
    _ = _ := by rw [← mul_assoc, hi, one_mul]

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryLocalGlobalPrimePower

noncomputable section

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem localGlobal_completeKloosterman_congr_modulus (q r : ℕ) [NeZero q] [NeZero r]
    (h : q = r) (a d : ℤ) :
    completeKloosterman q (a : ZMod q) d = completeKloosterman r (a : ZMod r) d := by
  subst r
  rfl

theorem localGlobal_completeKloosterman_one (a d : ℤ) :
    completeKloosterman 1 (a : ZMod 1) d = 1 := by
  rw [completeKloosterman_eq_sum_units]
  have hz (z : ZMod 1) : z = 0 := Subsingleton.elim _ _
  simp [hz]

theorem localGlobal_prime_power_descent_norm (p k : ℕ) [Fact p.Prime] (a d : ℤ) :
    ‖completeKloosterman (p ^ (k + 1)) ((p * a : ℤ) : ZMod (p ^ (k + 1)))
        (p * d)‖ ≤
      (p : ℝ) * ‖completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d‖ := by
  have hp : p.Prime := Fact.out
  have hφ : (p ^ (k + 1)).totient ≤ p * (p ^ k).totient := by
    cases k with
    | zero => simpa using Nat.totient_le p
    | succ k =>
      rw [Nat.totient_prime_pow_succ hp, Nat.totient_prime_pow_succ hp, pow_succ]
      exact le_of_eq (by ring)
  have hpos : (0 : ℝ) < (p ^ k).totient := by
    exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos k)
  have hs : completeKloosterman (p ^ (k + 1)) ((p * a : ℤ) : ZMod (p ^ (k + 1)))
      (p * d) = ((p ^ (k + 1)).totient : ℂ) / ((p ^ k).totient : ℂ) *
        completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d := by
    rw [localGlobal_completeKloosterman_congr_modulus _ _ (pow_succ p k),
      completeKloosterman_common_factor]
    rw [pow_succ]
  rw [hs, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (div_le_iff₀ hpos).mpr
  exact_mod_cast hφ

theorem localGlobal_gcd_scale (p n : ℕ) (a d : ℤ) :
    (p * n).gcd ((p * a : ℤ).natAbs.gcd (p * d : ℤ).natAbs) =
      p * n.gcd (a.natAbs.gcd d.natAbs) := by
  simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left]

theorem localGlobal_sqrt_scale (p n g : ℕ) :
    Real.sqrt (p * g : ℕ) * Real.sqrt (p * n : ℕ) =
      (p : ℝ) * Real.sqrt g * Real.sqrt n := by
  simp only [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg p)]
  calc
    _ = (Real.sqrt p * Real.sqrt p) * (Real.sqrt g * Real.sqrt n) := by ring
    _ = _ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg p)]; ring

theorem completeKloosterman_prime_power_weil_of_primitive
    (p : ℕ) [Fact p.Prime]
    (hlocal : ∀ (k : ℕ) (a d : ℤ), (¬ (p : ℤ) ∣ a ∨ ¬ (p : ℤ) ∣ d) →
      ‖completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d‖ ≤
        ((k + 1 : ℕ) : ℝ) * Real.sqrt (p ^ k : ℕ))
    (k : ℕ) (a d : ℤ) :
    ‖completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d‖ ≤
      ((k + 1 : ℕ) : ℝ) * Real.sqrt ((p ^ k).gcd (a.natAbs.gcd d.natAbs)) *
        Real.sqrt (p ^ k : ℕ) := by
  induction k generalizing a d with
  | zero =>
    rw [localGlobal_completeKloosterman_congr_modulus _ _ (pow_zero p),
      localGlobal_completeKloosterman_one]
    simp
  | succ k ih =>
    by_cases hprimitive : ¬ (p : ℤ) ∣ a ∨ ¬ (p : ℤ) ∣ d
    · apply (hlocal (k + 1) a d hprimitive).trans
      have hg : (1 : ℝ) ≤ Real.sqrt ((p ^ (k + 1)).gcd (a.natAbs.gcd d.natAbs)) :=
        Real.one_le_sqrt.mpr (by
          exact_mod_cast Nat.gcd_pos_of_pos_left (a.natAbs.gcd d.natAbs)
            (pow_pos (Fact.out : p.Prime).pos (k + 1)))
      have hs := mul_le_mul_of_nonneg_left hg
        (show (0 : ℝ) ≤ ((k + 1 + 1 : ℕ) : ℝ) by positivity)
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (p ^ (k + 1) : ℕ))
    · obtain ⟨a', rfl⟩ := (not_or.mp hprimitive).1 |> not_not.mp
      obtain ⟨d', rfl⟩ := (not_or.mp hprimitive).2 |> not_not.mp
      calc
        _ ≤ (p : ℝ) * ‖completeKloosterman (p ^ k) (a' : ZMod (p ^ k)) d'‖ :=
          localGlobal_prime_power_descent_norm p k a' d'
        _ ≤ (p : ℝ) * (((k + 1 : ℕ) : ℝ) *
            Real.sqrt ((p ^ k).gcd (a'.natAbs.gcd d'.natAbs)) *
            Real.sqrt (p ^ k : ℕ)) :=
          mul_le_mul_of_nonneg_left (ih a' d') (Nat.cast_nonneg p)
        _ = ((k + 1 : ℕ) : ℝ) *
            (Real.sqrt ((p ^ (k + 1)).gcd
              ((p * a' : ℤ).natAbs.gcd (p * d' : ℤ).natAbs)) *
              Real.sqrt (p ^ (k + 1) : ℕ)) := by
          rw [pow_succ', localGlobal_gcd_scale, localGlobal_sqrt_scale]
          ring
        _ ≤ _ := by
          rw [mul_assoc]
          gcongr
          exact_mod_cast Nat.le_succ k

theorem localGlobal_card_divisors_prime_power (p k : ℕ) [Fact p.Prime] :
    (p ^ k).divisors.card = k + 1 := by
  simp [Nat.divisors_prime_pow (Fact.out : p.Prime)]

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end
