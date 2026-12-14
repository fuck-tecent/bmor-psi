import Mathlib
import Main
import Conjectures.Goldbach.Miech1968PrimePlusSquareExceptionalSet.CircleMethod
import Conjectures.Goldbach.DivisorCountSubpower

namespace PpsPower

open Finset Filter ArithmeticFunction
open scoped BigOperators Classical Topology zeta
open Conjectures.Goldbach.Miech1968

noncomputable section

private def ppsA (n : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun q => singTerm q n, by simp [singTerm]⟩

private theorem ppsA_mul (n : ℕ) : (ppsA n).IsMultiplicative := by
  apply IsMultiplicative.iff_ne_zero.mpr
  refine ⟨by simp [ppsA, singTerm, psi_one], ?_⟩
  intro a b ha hb hab
  change singTerm (a * b) n = singTerm a n * singTerm b n
  unfold singTerm
  rw [isMultiplicative_moebius.map_mul_of_coprime hab, Nat.totient_mul hab,
    psi_mul_coprime ha hb hab]
  push_cast
  rw [mul_div_mul_comm]
  ring

private def ppsNegChar (n : ℕ) : ArithmeticFunction ℝ :=
  prodPrimeFactors fun p => -(quadChar p n : ℝ)

private def ppsU (n : ℕ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.pmul (ArithmeticFunction.moebius : ArithmeticFunction ℝ) (ppsNegChar n)

private theorem ppsU_mul (n : ℕ) : (ppsU n).IsMultiplicative :=
  isMultiplicative_moebius.intCast.pmul (IsMultiplicative.prodPrimeFactors _)

private theorem ppsU_apply (n q : ℕ) :
    ppsU n q = (|ArithmeticFunction.moebius q| : ℤ) * (psi q n : ℝ) := by
  by_cases hq : Squarefree q
  · rw [abs_moebius_eq_one_of_squarefree hq, Int.cast_one, one_mul,
      ← (ppsU_mul n).prod_primeFactors hq]
    unfold psi
    push_cast
    refine prod_congr rfl fun p hp => ?_
    have hpr := Nat.prime_of_mem_primeFactors hp
    simp [ppsU, ppsNegChar, hpr.ne_zero, hpr.primeFactors, moebius_apply_prime hpr]
  · simp [ppsU, moebius_eq_zero_of_not_squarefree hq]

private def ppsB (n : ℕ) : ArithmeticFunction ℝ :=
  (ppsU n).pdiv (ArithmeticFunction.id : ArithmeticFunction ℝ)

private theorem ppsB_apply (n q : ℕ) : ppsB n q = ppsU n q / (q : ℝ) := by
  simp [ppsB, ArithmeticFunction.pdiv_apply, ArithmeticFunction.id_apply]

private theorem ppsB_mul (n : ℕ) : (ppsB n).IsMultiplicative :=
  (ppsU_mul n).pdiv isMultiplicative_id.natCast

private def ppsD (n : ℕ) : ArithmeticFunction ℝ := ppsA n * ppsB n

private theorem ppsD_mul (n : ℕ) : (ppsD n).IsMultiplicative :=
  (ppsA_mul n).mul (ppsB_mul n)

private theorem ppsU_abs_le (n q : ℕ) : |ppsU n q| ≤ 1 := by
  rw [ppsU_apply, abs_mul]
  have hv : |((|ArithmeticFunction.moebius q| : ℤ) : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by exact_mod_cast abs_nonneg (ArithmeticFunction.moebius q))]
    exact_mod_cast abs_moebius_le_one (n := q)
  simpa using mul_le_mul hv (psi_abs_le_one_real q n) (abs_nonneg _) zero_le_one

private def ppsT (Q n : ℕ) : ℝ :=
  (∑ q ∈ Ioc 0 Q, ppsU n q * ((Q / q : ℕ) : ℝ)) / (Q : ℝ)

private theorem ppsT_nonneg (Q n : ℕ) : 0 ≤ ppsT Q n := by
  unfold ppsT
  rw [← sum_Ioc_mul_zeta_eq_sum]
  apply div_nonneg _ (Nat.cast_nonneg _)
  refine sum_nonneg fun m hm => ?_
  have hm0 := (mem_Ioc.mp hm).1.ne'
  rw [coe_mul_zeta_apply]
  have h := IsMultiplicative.prodPrimeFactors_one_sub (ppsNegChar n)
    (IsMultiplicative.prodPrimeFactors _) hm0
  have hEq : (∑ d ∈ m.divisors, ppsU n d) = ∏ p ∈ m.primeFactors, (1 + (quadChar p n : ℝ)) := by
    change (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) * ppsNegChar n d) = _
    rw [← h]
    apply prod_congr rfl
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    simp [ppsNegChar, hpr.ne_zero, hpr.primeFactors]
  rw [hEq]
  refine prod_nonneg fun p hp => ?_
  have hq : |(quadChar p n : ℝ)| ≤ 1 := by
    exact_mod_cast quadChar_abs_le_one (Nat.prime_of_mem_primeFactors hp) n
  linarith [(abs_le.mp hq).1]

private theorem pps_div_cast_bound {Q q : ℕ} :
    ((Q / q : ℕ) : ℝ) * (q : ℝ) ≤ (Q : ℝ) := by
  exact_mod_cast Nat.div_mul_le_self Q q

private theorem ppsT_le (Q n : ℕ) (hQ : 1 ≤ Q) : ppsT Q n ≤ 1 + Real.log Q := by
  have hQ' : 0 < (Q : ℝ) := by exact_mod_cast hQ
  unfold ppsT
  rw [sum_div]
  calc
    _ ≤ ∑ q ∈ Ioc 0 Q, (1 : ℝ) / q := by
      refine sum_le_sum fun q hq => ?_
      have hq0 := (mem_Ioc.mp hq).1
      have hq' : 0 < (q : ℝ) := by exact_mod_cast hq0
      calc
        _ ≤ 1 * ((Q / q : ℕ) : ℝ) / (Q : ℝ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (ppsU_abs_le n q))
              (Nat.cast_nonneg _)) hQ'.le
        _ ≤ _ := by
          rw [one_mul, div_le_div_iff₀ hQ' hq', one_mul]
          exact pps_div_cast_bound
    _ ≤ _ := by
      have hsum : (∑ q ∈ Ioc 0 Q, (1 : ℝ) / q) = (harmonic Q : ℝ) := by
        have hS : Ioc 0 Q = Ico 1 (Q + 1) := by
          ext i
          simp [Nat.succ_le_iff]
        rw [hS, sum_Ico_eq_sum_range]
        simp [harmonic, one_div, Nat.add_comm]
      rw [hsum]
      exact harmonic_le_one_add_log Q

private theorem ppsA_prime (n p : ℕ) (hp : p.Prime) :
    ppsA n p = -(quadChar p n : ℝ) / ((p : ℝ) - 1) := by
  change singTerm p n = _
  rw [singTerm, moebius_apply_prime hp, psi_prime hp n, Nat.totient_prime hp, Nat.cast_sub hp.one_le]
  push_cast
  ring

private theorem ppsB_prime (n p : ℕ) (hp : p.Prime) :
    ppsB n p = (quadChar p n : ℝ) / p := by
  simp [ppsB_apply, ppsU_apply, moebius_apply_prime hp, psi_prime hp n]

private theorem ppsA_B_prime_pow (n p k : ℕ) (hp : p.Prime) (hk : 2 ≤ k) :
    ppsA n (p ^ k) = 0 ∧ ppsB n (p ^ k) = 0 := by
  have hm : ArithmeticFunction.moebius (p ^ k) = 0 := by
    rw [moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega)]
  exact ⟨by simp [ppsA, singTerm, hm], by simp [ppsB_apply, ppsU_apply, hm]⟩

private theorem ppsD_prime_pow (n p k : ℕ) (hp : p.Prime) :
    ppsD n (p ^ k) = ∑ i ∈ range (k + 1), ppsA n (p ^ i) * ppsB n (p ^ (k - i)) := by
  unfold ppsD
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun d e => ppsA n d * ppsB n e),
    Nat.sum_divisors_prime_pow hp]
  refine sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
  have hdiv : p ^ k / p ^ i = p ^ (k - i) := by
    have h : p ^ k = p ^ (k - i) * p ^ i := by rw [← pow_add, Nat.sub_add_cancel hik]
    exact Nat.div_eq_of_eq_mul_right (pow_pos hp.pos _) (h.trans (mul_comm _ _))
  rw [hdiv]

private theorem ppsD_local (n p : ℕ) (hp : p.Prime) :
    ppsD n 1 = 1 ∧
    ppsD n p = -(quadChar p n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ∧
    ppsD n (p ^ 2) = -(quadChar p n : ℝ) ^ 2 / ((p : ℝ) * ((p : ℝ) - 1)) ∧
    ∀ k : ℕ, 3 ≤ k → ppsD n (p ^ k) = 0 := by
  have ha := (ppsA_mul n).map_one
  have hb := (ppsB_mul n).map_one
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp10 : (p : ℝ) - 1 ≠ 0 := by linarith
  refine ⟨(ppsD_mul n).map_one, ?_, ?_, ?_⟩
  · rw [← pow_one p, ppsD_prime_pow n p 1 hp]
    norm_num [Finset.sum_range_succ, ha, hb, ppsA_prime n p hp, ppsB_prime n p hp]
    field_simp
    ring
  · rw [ppsD_prime_pow n p 2 hp]
    norm_num [Finset.sum_range_succ, ha, hb, ppsA_prime n p hp, ppsB_prime n p hp,
      (ppsA_B_prime_pow n p 2 hp le_rfl).1, (ppsA_B_prime_pow n p 2 hp le_rfl).2]
    field_simp
  · intro k hk
    rw [ppsD_prime_pow n p k hp]
    apply sum_eq_zero
    intro i hi
    by_cases h : 2 ≤ i
    · rw [(ppsA_B_prime_pow n p i hp h).1, zero_mul]
    · rw [(ppsA_B_prime_pow n p (k-i) hp (by omega)).2, mul_zero]

private def ppsPrimes (Q : ℕ) : Finset ℕ := (Icc 2 Q).filter Nat.Prime

private def ppsModulus (Q : ℕ) : ℕ := ∏ p ∈ ppsPrimes Q, p ^ 2

private theorem ppsPrime_mem {p Q : ℕ} : p ∈ ppsPrimes Q ↔ p.Prime ∧ p ≤ Q := by
  simp only [ppsPrimes, mem_filter, mem_Icc]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.two_le, h.2⟩, h.1⟩⟩

private theorem ppsModulus_pos (Q : ℕ) : 0 < ppsModulus Q :=
  Finset.prod_pos fun _ hp => pow_pos (ppsPrime_mem.mp hp).1.pos _

private theorem ppsModulus_factors (Q : ℕ) :
    (ppsModulus Q).factorization = ∑ p ∈ ppsPrimes Q, Finsupp.single p 2 := by
  unfold ppsModulus
  rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (ppsPrime_mem.mp hp).1.ne_zero)]
  apply sum_congr rfl
  intro p hp
  rw [Nat.factorization_pow, (ppsPrime_mem.mp hp).1.factorization, Finsupp.smul_single]
  simp

private theorem ppsD_supported {Q q : ℕ} (n : ℕ) (hq : q ∈ Ioc 0 Q)
    (h : ppsD n q ≠ 0) : q ∈ (ppsModulus Q).divisors := by
  have hq0 := (mem_Ioc.mp hq).1
  refine Nat.mem_divisors.mpr ⟨?_, (ppsModulus_pos Q).ne'⟩
  rw [← Nat.factorization_le_iff_dvd hq0.ne' (ppsModulus_pos Q).ne', ppsModulus_factors]
  intro p
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, sum_ite_eq']
  by_cases hp : p ∈ q.primeFactors
  · have hmem : p ∈ ppsPrimes Q := ppsPrime_mem.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      (Nat.le_of_dvd hq0 (Nat.dvd_of_mem_primeFactors hp)).trans (mem_Ioc.mp hq).2⟩
    rw [ite_eq_left hmem]
    by_contra! hk
    apply h
    rw [(ppsD_mul n).multiplicative_factorization _ hq0.ne']
    exact prod_eq_zero hp ((ppsD_local n p (Nat.prime_of_mem_primeFactors hp)).2.2.2 _ (by omega))
  · have hz : q.factorization p = 0 := by
      exact Finsupp.notMem_support_iff.mp hp
    simp [hz]


private theorem ppsEulerFinite (Q : ℕ) (f : ArithmeticFunction ℝ) (hf : f.IsMultiplicative) :
    (∑ q ∈ (ppsModulus Q).divisors, f q) =
      ∏ p ∈ ppsPrimes Q, (f 1 + f p + f (p ^ 2)) := by
  have hcop : (ppsPrimes Q : Set ℕ).Pairwise
      (fun x y => (x ^ 2).Coprime (y ^ 2)) := by
    intro p hp r hr hne
    have hpr := ppsPrime_mem.mp hp
    have hrr := ppsPrime_mem.mp hr
    exact ((Nat.coprime_primes hpr.1 hrr.1).mpr hne).pow 2 2
  rw [← coe_mul_zeta_apply, ppsModulus,
    (hf.mul isMultiplicative_zeta.natCast).map_prod _ _ hcop]
  refine prod_congr rfl fun p hp => ?_
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow (ppsPrime_mem.mp hp).1]
  simp [sum_range_succ]

private def ppsWeightedD (n : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun q => |ppsD n q| * (q : ℝ) ^ (1 / 8 : ℝ), by simp⟩

private theorem ppsWeightedD_mul (n : ℕ) : (ppsWeightedD n).IsMultiplicative := by
  apply IsMultiplicative.iff_ne_zero.mpr
  refine ⟨by simp [ppsWeightedD, (ppsD_mul n).map_one], ?_⟩
  intro d e _ _ hcop
  change |ppsD n (d * e)| * ((d * e : ℕ) : ℝ) ^ (1 / 8 : ℝ) = _
  simp only [ppsWeightedD, ArithmeticFunction.coe_mk, (ppsD_mul n).map_mul_of_coprime hcop,
    abs_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  ring

private theorem ppsLocal_weight_le (n p : ℕ) (hp : p.Prime) :
    ppsWeightedD n p + ppsWeightedD n (p ^ 2) ≤ 4 * (p : ℝ) ^ (-(3 / 2) : ℝ) := by
  set t : ℝ := (p : ℝ)
  have ht2 : 2 ≤ t := by dsimp [t]; exact_mod_cast hp.two_le
  have ht : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hden : 0 < t * (t - 1) := mul_pos ht (by linarith)
  have hu : |(quadChar p n : ℝ)| ≤ 1 := by exact_mod_cast quadChar_abs_le_one hp n
  have hbase : 1 / (t * (t - 1)) ≤ 2 / t ^ 2 := by
    rw [div_le_div_iff₀ hden (by positivity)]
    nlinarith only [mul_nonneg ht.le (show 0 ≤ t - 2 by linarith)]
  have hD1 : |ppsD n p| ≤ 2 / t ^ 2 := by
    rw [(ppsD_local n p hp).2.1, abs_div, abs_neg, abs_of_pos hden]
    exact (div_le_div_of_nonneg_right hu hden.le).trans hbase
  have hD2 : |ppsD n (p ^ 2)| ≤ 2 / t ^ 2 := by
    rw [(ppsD_local n p hp).2.2.1, abs_div, abs_neg, abs_pow, abs_of_pos hden]
    exact (div_le_div_of_nonneg_right
      (by simpa using pow_le_pow_left₀ (abs_nonneg (quadChar p n : ℝ)) hu 2) hden.le).trans hbase
  have hW1 : t ^ (1 / 8 : ℝ) ≤ t ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
  have hW2 : (((p ^ 2 : ℕ) : ℝ) ^ (1 / 8 : ℝ)) ≤ t ^ (1 / 2 : ℝ) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]
    apply Real.rpow_le_rpow_of_exponent_le ht1
    norm_num
  have heq : (2 / t ^ 2) * t ^ (1 / 2 : ℝ) = 2 * t ^ (-(3 / 2) : ℝ) := by
    rw [div_mul_eq_mul_div, mul_div_assoc, ← Real.rpow_natCast t 2, ← Real.rpow_sub ht]
    norm_num
  change |ppsD n p| * t ^ (1 / 8 : ℝ) + |ppsD n (p ^ 2)| * _ ≤ _
  linarith only [mul_le_mul hD1 hW1 (Real.rpow_nonneg ht.le _) (by positivity),
    mul_le_mul hD2 hW2 (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity), heq]

private theorem ppsTail_weight_sum (Q n : ℕ) :
    (∑ q ∈ (ppsModulus Q).divisors, ppsWeightedD n q) ≤
      Real.exp (4 * ∑' j : ℕ, (j : ℝ) ^ (-(3 / 2) : ℝ)) := by
  rw [ppsEulerFinite Q _ (ppsWeightedD_mul n), (ppsWeightedD_mul n).map_one]
  have hSum : ∑ p ∈ ppsPrimes Q, (p : ℝ) ^ (-(3 / 2) : ℝ) ≤
      ∑' j : ℕ, (j : ℝ) ^ (-(3 / 2) : ℝ) :=
    Summable.sum_le_tsum _ (fun _ _ => by positivity) (Real.summable_nat_rpow.mpr (by norm_num))
  calc
    _ ≤ ∏ p ∈ ppsPrimes Q, Real.exp (4 * (p : ℝ) ^ (-(3 / 2) : ℝ)) := by
      refine prod_le_prod₀ (fun p hp => ?_) fun p hp => ?_
      · change 0 ≤ 1 + |ppsD n p| * (p : ℝ) ^ (1 / 8 : ℝ) + |ppsD n (p ^ 2)| * _
        positivity
      · linarith only [ppsLocal_weight_le n p (ppsPrime_mem.mp hp).1,
          Real.add_one_le_exp (4 * (p : ℝ) ^ (-(3 / 2) : ℝ))]
    _ ≤ _ := by
      rw [← Real.exp_sum, ← mul_sum]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hSum (by norm_num))

private theorem pps_reciprocal_telescope (Q : ℕ) (hQ : 2 ≤ Q) :
    (∑ p ∈ Icc 3 Q, 2 / ((p : ℝ) * ((p : ℝ) - 1))) = 1 - 2 / (Q : ℝ) := by
  induction Q, hQ using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 3 ≤ q + 1),
      Finset.sum_insert (by simp), ih, Nat.cast_succ]
    push_cast
    simp only [add_sub_cancel_right]
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

private theorem ppsModel_positive (Q n : ℕ) (hQ : 2 ≤ Q) :
    Real.exp (-2) ≤ ∑ q ∈ (ppsModulus Q).divisors, ppsD n q := by
  rw [ppsEulerFinite Q _ (ppsD_mul n), (ppsD_mul n).map_one]
  let v (p : ℕ) : ℝ := if p = 2 then 0 else 2 / ((p : ℝ) * ((p : ℝ) - 1))
  have hv : (∑ p ∈ ppsPrimes Q, v p) ≤ 1 := by
    have hfs : (ppsPrimes Q).erase 2 ⊆ Icc 3 Q := by
      intro p hp
      obtain ⟨hp2, hp⟩ := mem_erase.mp hp
      exact mem_Icc.mpr ⟨by have := (ppsPrime_mem.mp hp).1.two_le; omega, (ppsPrime_mem.mp hp).2⟩
    have h2mem := ppsPrime_mem.mpr ⟨Nat.prime_two, hQ⟩
    rw [← sum_erase_add _ _ h2mem, show v 2 = 0 by simp [v], add_zero]
    calc
      _ = ∑ p ∈ (ppsPrimes Q).erase 2, 2 / ((p : ℝ) * ((p : ℝ) - 1)) :=
        sum_congr rfl fun p hp => by simp [v, (mem_erase.mp hp).1]
      _ ≤ ∑ p ∈ Icc 3 Q, 2 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        refine sum_le_sum_of_subset_of_nonneg hfs fun p hp _ => ?_
        have : (3 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
        exact div_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg p) (by linarith))
      _ ≤ 1 := by rw [pps_reciprocal_telescope Q hQ]; exact sub_le_self _ (by positivity)
  calc
    _ ≤ Real.exp (-2 * ∑ p ∈ ppsPrimes Q, v p) :=
      Real.exp_le_exp.mpr (by linarith only [hv])
    _ = ∏ p ∈ ppsPrimes Q, Real.exp (-2 * v p) := by rw [mul_sum, Real.exp_sum]
    _ ≤ _ := by
      refine prod_le_prod₀ (fun p hp => (Real.exp_pos _).le) fun p hp => ?_
      have hpP := (ppsPrime_mem.mp hp).1
      have hLoc := ppsD_local n p hpP
      rw [hLoc.2.1, hLoc.2.2.1]
      by_cases hp2 : p = 2
      · subst p
        simp [v, quadChar_two]
      · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hpP.two_le; omega)
        have hden : 0 < (p : ℝ) * ((p : ℝ) - 1) := mul_pos (by linarith) (by linarith)
        have h2 : 2 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 / 2 := by
          rw [div_le_iff₀ hden]
          nlinarith only [hp3, sq_nonneg ((p : ℝ) - 3)]
        have hQ1 : |(quadChar p n : ℝ)| ≤ 1 := by exact_mod_cast quadChar_abs_le_one hpP n
        have hQ2 : (quadChar p n : ℝ) ^ 2 ≤ 1 := by
          simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg (quadChar p n : ℝ)) hQ1 2
        rw [show v p = 2 / ((p : ℝ) * ((p : ℝ) - 1)) by simp [v, hp2]]
        refine (exp_neg_two_le_one_sub (by positivity) h2).trans ?_
        have ht : (quadChar p n : ℝ) + (quadChar p n : ℝ) ^ 2 ≤ 2 := by
          linarith only [(abs_le.mp hQ1).2, hQ2]
        have hh := div_le_div_of_nonneg_right ht hden.le
        rw [add_div] at hh
        rw [neg_div, neg_div]
        linarith only [hh]

private theorem ppsModel_tail (Q n : ℕ) (hQ : 1 ≤ Q) :
    |(∑ q ∈ (ppsModulus Q).divisors, ppsD n q) - (∑ q ∈ Ioc 0 Q, ppsD n q)| ≤
      Real.exp (4 * ∑' j : ℕ, (j : ℝ) ^ (-(3 / 2) : ℝ)) / (Q : ℝ) ^ (1 / 8 : ℝ) := by
  let s := (ppsModulus Q).divisors
  let t := s.filter (fun q => q ≤ Q)
  have hT : (∑ q ∈ t, ppsD n q) = ∑ q ∈ Ioc 0 Q, ppsD n q := by
    refine sum_subset (fun q hq => ?_) fun q hq hnot => ?_
    · exact mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩
    · by_contra hn
      exact hnot (mem_filter.mpr ⟨ppsD_supported n hq hn, (mem_Ioc.mp hq).2⟩)
  change |(∑ q ∈ s, ppsD n q) - _| ≤ _
  have hts : t ⊆ s := filter_subset (fun q : ℕ => q ≤ Q) s
  rw [← hT, ← sum_sdiff hts, add_sub_cancel_right]
  have hQp : 0 < (Q : ℝ) := by exact_mod_cast hQ
  calc
    _ ≤ ∑ q ∈ s \ t, |ppsD n q| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ s \ t, ppsWeightedD n q / (Q : ℝ) ^ (1 / 8 : ℝ) := by
      refine sum_le_sum fun q hq => ?_
      have hqQ : Q ≤ q := by
        by_contra! hh
        exact (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨(mem_sdiff.mp hq).1, hh.le⟩)
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hQp _)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hQp.le (by exact_mod_cast hqQ) (by norm_num)) (abs_nonneg _)
    _ ≤ _ := by
      rw [← sum_div]
      exact div_le_div_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg sdiff_subset
        (fun j _ _ => show 0 ≤ |ppsD n j| * _ by positivity)).trans
        (ppsTail_weight_sum Q n)) (by positivity)

private def ppsChar (n q : ℕ) : ℝ :=
  q.factorization.prod (fun p k => (quadChar p n : ℝ) ^ k)

private theorem ppsChar_mul (n : ℕ) {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) :
    ppsChar n (d * e) = ppsChar n d * ppsChar n e := by
  unfold ppsChar
  rw [Nat.factorization_mul hd he, Finsupp.prod_add_index']
  · simp
  · exact fun p i j => pow_add _ _ _

private theorem ppsChar_squarefree (n q : ℕ) (hq : Squarefree q) :
    ppsChar n q = (psi q n : ℝ) := by
  simp only [ppsChar, Finsupp.prod, psi, Int.cast_prod]
  refine prod_congr rfl fun p hp => ?_
  rw [Nat.factorization_eq_one_of_squarefree hq (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp), pow_one]

private theorem ppsChar_le (n q : ℕ) : |ppsChar n q| ≤ 1 := by
  unfold ppsChar Finsupp.prod
  rw [Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun p hp => ?_
  have h := quadChar_abs_le_one (Nat.prime_of_mem_primeFactors hp) n
  rw [abs_pow]
  exact (pow_le_pow_left₀ (abs_nonneg _) (by exact_mod_cast h) _).trans_eq (one_pow _)

private def ppsIsSquare (k : ℕ) : Prop := ∃ r : ℕ, r ^ 2 = k

private theorem ppsChar_sum (N k : ℕ) (hk : 0 < k) :
    |∑ n ∈ Icc 1 N, ppsChar n k| ≤
      if ppsIsSquare k then (N : ℝ) else (k : ℝ) ^ 2 := by
  by_cases hsq : ppsIsSquare k
  · rw [ite_eq_left hsq]
    exact (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum (fun n _ => ppsChar_le n k)).trans_eq (by simp))
  · rw [ite_eq_right hsq]
    let S := k.primeFactors
    let T := S.filter (fun p => Even (k.factorization p))
    let a := ∏ p ∈ S, p
    let b := ∏ p ∈ T, p
    have hS (p : ℕ) (hp : p ∈ S) : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hT (p : ℕ) (hp : p ∈ T) : p.Prime := hS p (mem_filter.mp hp).1
    have ha : Squarefree a := Conjectures.Goldbach.SingleNMajorMainAndSieveL2Aux.squarefree_prod_primes hS
    have hb : Squarefree b := Conjectures.Goldbach.SingleNMajorMainAndSieveL2Aux.squarefree_prod_primes hT
    have hab : a ≠ b := by
      intro he
      apply hsq
      have hST : S = T := by
        rw [← Conjectures.Goldbach.SingleNMajorMainAndSieveL2Aux.primeFactors_prod_primes hS,
          ← Conjectures.Goldbach.SingleNMajorMainAndSieveL2Aux.primeFactors_prod_primes hT]
        exact congrArg Nat.primeFactors he
      refine ⟨Nat.floorRoot 2 k, ?_⟩
      apply Nat.eq_of_factorization_eq (pow_ne_zero _ (Nat.floorRoot_ne_zero.mpr ⟨by decide, hk.ne'⟩)) hk.ne'
      intro p
      rw [Nat.factorization_pow, Nat.factorization_floorRoot, Finsupp.smul_apply,
        Finsupp.floorDiv_apply]
      change 2 * (k.factorization p / 2) = k.factorization p
      by_cases hp : p ∈ S
      · obtain ⟨d, hd⟩ := (mem_filter.mp (hST ▸ hp : p ∈ T)).2
        omega
      · have hz : k.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
        omega
    have hpEq (n : ℕ) : ppsChar n k = (psi a n : ℝ) * (psi b n : ℝ) := by
      dsimp only [a, b]
      rw [psi_prod_primes hS n, psi_prod_primes hT n, Int.cast_prod, Int.cast_prod]
      dsimp only [T]
      rw [prod_filter, ← prod_mul_distrib]
      unfold ppsChar Finsupp.prod
      refine prod_congr rfl fun p hp => ?_
      have hvpos : 0 < k.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
      have hq := abs_le.mp (quadChar_abs_le_one (hS p hp) n)
      have hx : quadChar p n = -1 ∨ quadChar p n = 0 ∨ quadChar p n = 1 := by omega
      rcases hx with hx | hx | hx
      · by_cases he : Even (k.factorization p)
        · simp [hx, he, he.neg_one_pow]
        · have ho : Odd (k.factorization p) := Nat.not_even_iff_odd.mp he
          simp [hx, he, ho.neg_one_pow]
      · simp [hx, zero_pow hvpos.ne']
      · simp [hx]
    have haK : a ≤ k := Nat.le_of_dvd hk k.prod_primeFactors_dvd
    have hbK : b ≤ k := Nat.le_of_dvd hk
      ((Finset.prod_dvd_prod_of_subset _ _ _ (show T ⊆ S from filter_subset _ _)).trans
        k.prod_primeFactors_dvd)
    simp_rw [hpEq]
    refine (abs_sum_Icc_psi_prod_le (Nat.pos_of_ne_zero ha.ne_zero)
      (Nat.pos_of_ne_zero hb.ne_zero) ha hb hab N).trans ?_
    rw [pow_two]
    exact mul_le_mul (by exact_mod_cast haK) (by exact_mod_cast hbK) (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private def ppsPairs (Q : ℕ) : Finset (ℕ × ℕ) := Ioc 0 Q ×ˢ Ioc 0 Q

private def ppsPairProduct (x : ℕ × ℕ) : ℕ := x.1 * x.2

private def ppsFourProduct (x : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ :=
  ppsPairProduct x.1 * ppsPairProduct x.2

private theorem ppsPairProduct_bounds {Q : ℕ} {x : ℕ × ℕ} (hx : x ∈ ppsPairs Q) :
    0 < ppsPairProduct x ∧ ppsPairProduct x ≤ Q ^ 2 := by
  obtain ⟨h1, h2⟩ := mem_product.mp hx
  have h1 := mem_Ioc.mp h1
  have h2 := mem_Ioc.mp h2
  exact ⟨Nat.mul_pos h1.1 h2.1, by simpa [ppsPairProduct, pow_two] using Nat.mul_le_mul h1.2 h2.2⟩

private theorem ppsFourProduct_bounds {Q : ℕ} {x : (ℕ × ℕ) × (ℕ × ℕ)}
    (hx : x ∈ ppsPairs Q ×ˢ ppsPairs Q) :
    0 < ppsFourProduct x ∧ ppsFourProduct x ≤ Q ^ 4 := by
  obtain ⟨h1, h2⟩ := mem_product.mp hx
  obtain ⟨h1p, h1Q⟩ := ppsPairProduct_bounds h1
  obtain ⟨h2p, h2Q⟩ := ppsPairProduct_bounds h2
  refine ⟨Nat.mul_pos h1p h2p, ?_⟩
  change ppsPairProduct x.1 * ppsPairProduct x.2 ≤ Q ^ 4
  exact (Nat.mul_le_mul h1Q h2Q).trans_eq (by ring)

private theorem ppsFourProduct_card (Q m : ℕ) (hm : 0 < m) :
    ((ppsPairs Q ×ˢ ppsPairs Q).filter (fun x => ppsFourProduct x = m)).card ≤
      m.divisors.card ^ 3 := by
  let s := (ppsPairs Q ×ˢ ppsPairs Q).filter (fun x => ppsFourProduct x = m)
  let t := m.divisors ×ˢ (m.divisors ×ˢ m.divisors)
  have ht : t.card = m.divisors.card ^ 3 := by simp [t, pow_succ, Nat.mul_assoc]
  rw [← ht]
  apply card_le_card_of_injOn (fun x => (x.1.1, x.1.2, x.2.1))
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ hx
    have hmprod : a * b * (c * d) = m := (mem_filter.mp hx).2
    simp only [t, mem_coe, mem_product, Nat.mem_divisors]
    refine ⟨⟨?_, hm.ne'⟩, ⟨?_, hm.ne'⟩, ⟨?_, hm.ne'⟩⟩
    · exact ⟨b * (c * d), by rw [← hmprod, Nat.mul_assoc]⟩
    · exact ⟨a * (c * d), by rw [← hmprod]; ring⟩
    · exact ⟨a * b * d, by rw [← hmprod]; ring⟩
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ hx ⟨⟨a',b'⟩,⟨c',d'⟩⟩ hy hxy
    obtain ⟨rfl, rfl, rfl⟩ : a = a' ∧ b = b' ∧ c = c' := by simpa using hxy
    have hp1 := (ppsPairProduct_bounds (mem_product.mp (mem_filter.mp hx).1).1).1
    have hp2 := (ppsPairProduct_bounds (mem_product.mp (mem_filter.mp hx).1).2).1
    have hd : d = d' := Nat.eq_of_mul_eq_mul_left (n := a * b * c) (by
      change 0 < a * b at hp1
      change 0 < c * d at hp2
      exact Nat.mul_pos hp1 (Nat.pos_of_mul_pos_right hp2)) (by
        simpa only [ppsFourProduct, ppsPairProduct, Prod.fst, Prod.snd, Nat.mul_assoc] using
          ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))
    rw [hd]

private theorem ppsSquareProduct_sum :
    ∃ H : ℝ, 0 < H ∧ ∀ Q : ℕ,
      (∑ x ∈ (ppsPairs Q ×ˢ ppsPairs Q).filter (fun x => ppsIsSquare (ppsFourProduct x)),
        (ppsFourProduct x : ℝ) ^ (-(5 / 8) : ℝ)) ≤ H := by
  obtain ⟨C, hC, hCb⟩ := Conjectures.Goldbach.DivisorCountSubpower (1 / 48) (by norm_num)
  let Z : ℝ := ∑' j : ℕ, (j : ℝ) ^ (-(9 / 8) : ℝ)
  have hZ : 0 ≤ Z := tsum_nonneg fun _ => by positivity
  refine ⟨C ^ 3 * Z + 1, by positivity, fun Q => ?_⟩
  let s := (ppsPairs Q ×ˢ ppsPairs Q).filter (fun x => ppsIsSquare (ppsFourProduct x))
  let root (x : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ := Nat.floorRoot 2 (ppsFourProduct x)
  have hroot (x) (hx : x ∈ s) : (root x) ^ 2 = ppsFourProduct x := by
    obtain ⟨r, hr⟩ := (mem_filter.mp hx).2
    dsimp only [root]
    rw [← hr, Nat.floorRoot_pow_self (by decide)]
  have hMaps (x) (hx : x ∈ s) : root x ∈ Ioc 0 (Q ^ 2) := by
    obtain ⟨hp, hle⟩ := ppsFourProduct_bounds (mem_filter.mp hx).1
    rw [← hroot x hx, show Q ^ 4 = (Q ^ 2) ^ 2 by ring] at hle
    have hpos : 0 < root x := by
      by_contra! hn
      have ho : root x = 0 := by omega
      rw [← hroot x hx, ho] at hp
      norm_num at hp
    exact mem_Ioc.mpr ⟨hpos, (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp hle⟩
  change (∑ x ∈ s, (ppsFourProduct x : ℝ) ^ (-(5 / 8) : ℝ)) ≤ _
  rw [← sum_fiberwise_of_maps_to hMaps (fun x => (ppsFourProduct x : ℝ) ^ (-(5 / 8) : ℝ))]
  calc
    _ ≤ ∑ r ∈ Ioc 0 (Q ^ 2), C ^ 3 * (r : ℝ) ^ (-(9 / 8) : ℝ) := by
      refine sum_le_sum fun r hr => ?_
      have hrp := (mem_Ioc.mp hr).1
      have hr0 : 0 < (r : ℝ) := by exact_mod_cast hrp
      let fiber := s.filter (fun x => root x = r)
      have hprod (x) (hx : x ∈ fiber) : ppsFourProduct x = r ^ 2 := by
        rw [← hroot x (mem_filter.mp hx).1, (mem_filter.mp hx).2]
      have hcard : fiber.card ≤ (r ^ 2).divisors.card ^ 3 :=
        (card_le_card (show fiber ⊆ (ppsPairs Q ×ˢ ppsPairs Q).filter
          (fun x => ppsFourProduct x = r ^ 2) from fun x hx =>
            mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1, hprod x hx⟩)).trans
          (ppsFourProduct_card Q _ (pow_pos hrp _))
      have hs : (∑ x ∈ fiber, (ppsFourProduct x : ℝ) ^ (-(5 / 8) : ℝ)) =
          (fiber.card : ℝ) * (((r ^ 2 : ℕ) : ℝ) ^ (-(5 / 8) : ℝ)) := by
        simp only [← nsmul_eq_mul, ← sum_const]
        exact sum_congr rfl fun x hx => by rw [hprod x hx]
      rw [hs]
      have hcnt : (fiber.card : ℝ) ≤ (C * ((r ^ 2 : ℕ) : ℝ) ^ (1 / 48 : ℝ)) ^ 3 := by
        refine (by exact_mod_cast hcard :
          (fiber.card : ℝ) ≤ ((r ^ 2).divisors.card : ℝ) ^ 3).trans ?_
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hCb _ (pow_pos hrp _)) 3
      refine (mul_le_mul_of_nonneg_right hcnt (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_eq ?_
      rw [Nat.cast_pow, mul_pow,
        ← Real.rpow_natCast (((r : ℝ) ^ 2) ^ (1 / 48 : ℝ)) 3,
        ← Real.rpow_mul (pow_nonneg hr0.le 2),
        mul_assoc, ← Real.rpow_add (pow_pos hr0 2), ← Real.rpow_natCast (r : ℝ) 2,
        ← Real.rpow_mul hr0.le]
      norm_num
    _ = C ^ 3 * (∑ r ∈ Ioc 0 (Q ^ 2), (r : ℝ) ^ (-(9 / 8) : ℝ)) := by rw [mul_sum]
    _ ≤ C ^ 3 * Z + 1 := by
      have hh := Summable.sum_le_tsum (Ioc 0 (Q ^ 2)) (fun _ _ => by positivity)
        (Real.summable_nat_rpow.mpr (by norm_num : (-(9 / 8) : ℝ) < -1))
      exact (mul_le_mul_of_nonneg_left hh (pow_nonneg hC.le 3)).trans
        (le_add_of_nonneg_right zero_le_one)

private theorem ppsMoment :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q N : ℕ), 1 ≤ Q → ∀ A : ℕ × ℕ → ℝ,
      (∀ x ∈ ppsPairs Q, |A x| ≤ 1 ∧ |A x| ≤
        2 * (Q : ℝ) ^ (-(1 / 8) : ℝ) * (ppsPairProduct x : ℝ) ^ (-(5 / 8) : ℝ)) →
      (∑ n ∈ Icc 1 N, (∑ x ∈ ppsPairs Q, A x * ppsChar n (ppsPairProduct x)) ^ 2) ≤
        C * (N : ℝ) * (Q : ℝ) ^ (-(1 / 4) : ℝ) + (Q : ℝ) ^ 12 := by
  obtain ⟨H, hH, hHbound⟩ := ppsSquareProduct_sum
  refine ⟨4 * H, by positivity, ?_⟩
  intro Q N hQ A hA
  have hQp : 0 < (Q : ℝ) := by exact_mod_cast hQ
  let grid := ppsPairs Q ×ˢ ppsPairs Q
  let S (x : (ℕ × ℕ) × (ℕ × ℕ)) : Prop := ppsIsSquare (ppsFourProduct x)
  let B (x : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ :=
    4 * (N : ℝ) * (Q : ℝ) ^ (-(1 / 4) : ℝ) * (ppsFourProduct x : ℝ) ^ (-(5 / 8) : ℝ)
  have hquad :
      (∑ n ∈ Icc 1 N, (∑ x ∈ ppsPairs Q, A x * ppsChar n (ppsPairProduct x)) ^ 2) =
        ∑ x ∈ grid, (A x.1 * A x.2) * (∑ n ∈ Icc 1 N, ppsChar n (ppsFourProduct x)) := by
    calc
      _ = ∑ n ∈ Icc 1 N, ∑ x ∈ grid, (A x.1 * A x.2) * ppsChar n (ppsFourProduct x) := by
        refine sum_congr rfl fun n _ => ?_
        dsimp only [grid]
        rw [pow_two, sum_mul_sum, sum_product]
        refine sum_congr rfl fun xy hxy => sum_congr rfl fun uv huv => ?_
        rw [ppsFourProduct, ppsChar_mul n (ppsPairProduct_bounds hxy).1.ne'
          (ppsPairProduct_bounds huv).1.ne']
        ring
      _ = _ := by rw [sum_comm]; simp only [mul_sum]
  have hpoint (x) (hx : x ∈ grid) :
      (A x.1 * A x.2) * (∑ n ∈ Icc 1 N, ppsChar n (ppsFourProduct x)) ≤
        (if S x then B x else 0) + (Q : ℝ) ^ 8 := by
    obtain ⟨hx1, hx2⟩ := mem_product.mp hx
    have hbound := ppsChar_sum N _ (ppsFourProduct_bounds hx).1
    change |∑ n ∈ Icc 1 N, ppsChar n (ppsFourProduct x)| ≤
      (if S x then (N : ℝ) else (ppsFourProduct x : ℝ) ^ 2) at hbound
    have habs := le_abs_self ((A x.1 * A x.2) * (∑ n ∈ Icc 1 N, ppsChar n (ppsFourProduct x)))
    rw [abs_mul, abs_mul] at habs
    by_cases h : S x
    · rw [ite_eq_left h] at hbound ⊢
      have hm := mul_le_mul (hA x.1 hx1).2 (hA x.2 hx2).2
        (abs_nonneg (A x.2)) (by positivity)
      have hm2 := mul_le_mul hm hbound (abs_nonneg _) (by positivity)
      refine habs.trans (hm2.trans ?_)
      unfold B ppsFourProduct
      rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      have he : (Q : ℝ) ^ (-(1 / 8) : ℝ) * (Q : ℝ) ^ (-(1 / 8) : ℝ) =
          (Q : ℝ) ^ (-(1 / 4) : ℝ) := by rw [← Real.rpow_add hQp]; norm_num
      calc
        _ = 4 * (N : ℝ) * ((Q : ℝ) ^ (-(1 / 8) : ℝ) * (Q : ℝ) ^ (-(1 / 8) : ℝ)) *
            ((ppsPairProduct x.1 : ℝ) ^ (-(5 / 8) : ℝ) * (ppsPairProduct x.2 : ℝ) ^ (-(5 / 8) : ℝ)) := by ring
        _ ≤ _ := by rw [he]; exact le_add_of_nonneg_right (by positivity)
    · rw [ite_eq_right h, zero_add] at ⊢
      rw [ite_eq_right h] at hbound
      have hp : (ppsFourProduct x : ℝ) ≤ (Q : ℝ) ^ 4 := by
        exact_mod_cast (ppsFourProduct_bounds hx).2
      have hpow : (ppsFourProduct x : ℝ) ^ 2 ≤ (Q : ℝ) ^ 8 := by
        exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hp 2).trans_eq (by ring)
      have hm : |A x.1| * |A x.2| ≤ 1 := by
        simpa using mul_le_mul (hA x.1 hx1).1 (hA x.2 hx2).1 (abs_nonneg _) zero_le_one
      exact habs.trans (by simpa using mul_le_mul hm (hbound.trans hpow) (abs_nonneg _) zero_le_one)
  rw [hquad]
  refine (sum_le_sum hpoint).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter]
  have hs : (∑ x ∈ grid.filter S, B x) ≤ 4 * H * (N : ℝ) * (Q : ℝ) ^ (-(1 / 4) : ℝ) := by
    dsimp only [B]
    rw [← mul_sum]
    have hh : (∑ x ∈ grid.filter S, (ppsFourProduct x : ℝ) ^ (-(5 / 8) : ℝ)) ≤ H := hHbound Q
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring)
  have hgc : (grid.card : ℝ) * (Q : ℝ) ^ 8 = (Q : ℝ) ^ 12 := by
    simp [grid, ppsPairs, Finset.card_product, Nat.card_Ioc]
    ring
  rw [hgc]
  exact add_le_add hs le_rfl

private def ppsV (Q d e : ℕ) : ℝ :=
  ((Q / e : ℕ) : ℝ) / (Q : ℝ) - if d * e ≤ Q then 1 / (e : ℝ) else 0

private theorem ppsV_bound {Q d e : ℕ} (hQ : 0 < Q) (hd : 0 < d) (he : 0 < e)
    (heQ : e ≤ Q) :
    |ppsV Q d e| ≤ 1 / (e : ℝ) ∧
      |ppsV Q d e| ≤ (Q : ℝ) ^ (-(1 / 8) : ℝ) * ((d * e : ℕ) : ℝ) ^ (1 / 8 : ℝ) / (e : ℝ) := by
  have hQr : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have her : 0 < (e : ℝ) := by exact_mod_cast he
  have hfloor : ((Q / e : ℕ) : ℝ) / (Q : ℝ) ≤ 1 / (e : ℝ) := by
    rw [div_le_div_iff₀ hQr her, one_mul]
    exact pps_div_cast_bound
  have hf0 : 0 ≤ ((Q / e : ℕ) : ℝ) / (Q : ℝ) := by positivity
  unfold ppsV
  by_cases h : d * e ≤ Q
  · rw [ite_eq_left h, abs_of_nonpos (sub_nonpos.mpr hfloor), neg_sub]
    refine ⟨sub_le_self _ hf0, ?_⟩
    have hE : (Q : ℝ) ≤ (((Q / e : ℕ) : ℝ) + 1) * (e : ℝ) := by
      have hN : Q ≤ (Q / e + 1) * e := by
        have hd0 := Nat.mod_add_div Q e
        have hd1 := Nat.mod_lt Q he
        rw [Nat.add_mul, one_mul, Nat.mul_comm (Q / e) e]
        omega
      exact_mod_cast hN
    have hfirst : 1 / (e : ℝ) - ((Q / e : ℕ) : ℝ) / (Q : ℝ) ≤ 1 / (Q : ℝ) := by
      rw [sub_le_iff_le_add', ← add_div, div_le_div_iff₀ her hQr, one_mul]
      exact hE
    have herQ : (e : ℝ) ≤ (Q : ℝ) := by exact_mod_cast heQ
    have hsecond : 1 / (Q : ℝ) ≤ (Q : ℝ) ^ (-(1 / 8) : ℝ) * (e : ℝ) ^ (1 / 8 : ℝ) / (e : ℝ) := by
      have hx : (e : ℝ) ^ (1 / 8 : ℝ) / (e : ℝ) = (e : ℝ) ^ (-(7 / 8) : ℝ) := by
        have hh := Real.rpow_sub her (1 / 8) 1
        norm_num [Real.rpow_one] at hh
        exact hh.symm
      rw [mul_div_assoc, hx]
      have heq : (Q : ℝ) ^ (-(1 / 8) : ℝ) * (Q : ℝ) ^ (-(7 / 8) : ℝ) = 1 / (Q : ℝ) := by
        rw [← Real.rpow_add hQr]
        norm_num [Real.rpow_neg_one, one_div]
      rw [← heq]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow_of_nonpos her herQ (by norm_num)
    refine hfirst.trans (hsecond.trans ?_)
    apply div_le_div_of_nonneg_right _ her.le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow her.le _ (by norm_num)
    exact_mod_cast (show e ≤ d * e from by
      simpa using Nat.mul_le_mul_right e (show 1 ≤ d by omega))
  · rw [ite_eq_right h, sub_zero, abs_of_nonneg hf0]
    refine ⟨hfloor, hfloor.trans ?_⟩
    apply div_le_div_of_nonneg_right _ her.le
    rw [Real.rpow_neg hQr.le, ← div_eq_inv_mul]
    apply (one_le_div (Real.rpow_pos_of_pos hQr _)).mpr
    exact Real.rpow_le_rpow hQr.le (by exact_mod_cast (le_of_lt (lt_of_not_ge h))) (by norm_num)

private theorem pps_inv_totient {d : ℕ} (hd : 1 ≤ d) :
    1 / (d.totient : ℝ) ≤ 2 * (d : ℝ) ^ (-(3 / 4) : ℝ) := by
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
  have hφ : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have h := pow_three_le_sixteen_mul_totient_pow_four d hd
  have hR : (d : ℝ) ^ 3 ≤ (2 * (d.totient : ℝ)) ^ 4 := by
    have hh : (d : ℝ) ^ 3 ≤ 16 * (d.totient : ℝ) ^ 4 := by exact_mod_cast h
    exact hh.trans_eq (by ring)
  have hh := Real.rpow_le_rpow (by positivity) hR (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [← Real.rpow_natCast (d : ℝ) 3, ← Real.rpow_natCast (2 * (d.totient : ℝ)) 4,
    ← Real.rpow_mul hd0.le, ← Real.rpow_mul (by positivity : 0 ≤ 2 * (d.totient : ℝ))] at hh
  norm_num at hh
  rw [Real.rpow_neg hd0.le, ← div_eq_mul_inv,
    div_le_div_iff₀ hφ (Real.rpow_pos_of_pos hd0 _), one_mul]
  exact hh

private def ppsCoeff (Q : ℕ) (x : ℕ × ℕ) : ℝ :=
  (ArithmeticFunction.moebius x.1 : ℝ) / (x.1.totient : ℝ) *
    ((|ArithmeticFunction.moebius x.2| : ℤ) : ℝ) * ppsV Q x.1 x.2

private theorem ppsCoeff_bound (Q : ℕ) (hQ : 1 ≤ Q) (x : ℕ × ℕ) (hx : x ∈ ppsPairs Q) :
    |ppsCoeff Q x| ≤ 1 ∧ |ppsCoeff Q x| ≤
      2 * (Q : ℝ) ^ (-(1 / 8) : ℝ) * (ppsPairProduct x : ℝ) ^ (-(5 / 8) : ℝ) := by
  obtain ⟨hd, he⟩ := mem_product.mp hx
  have hd1 : 1 ≤ x.1 := (mem_Ioc.mp hd).1
  have he1 : 1 ≤ x.2 := (mem_Ioc.mp he).1
  have hd0 : 0 < (x.1 : ℝ) := by exact_mod_cast hd1
  have he0 : 0 < (x.2 : ℝ) := by exact_mod_cast he1
  have hφ1 : 1 ≤ (x.1.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd1
  have hφ0 : 0 < (x.1.totient : ℝ) := by linarith
  have h1 : |(ArithmeticFunction.moebius x.1 : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := x.1)
  have h2 : |((|ArithmeticFunction.moebius x.2| : ℤ) : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by exact_mod_cast abs_nonneg (ArithmeticFunction.moebius x.2))]
    exact_mod_cast abs_moebius_le_one (n := x.2)
  obtain ⟨hV, hVpow⟩ := ppsV_bound (show 0 < Q from hQ) hd1 he1 (mem_Ioc.mp he).2
  unfold ppsCoeff
  simp only [abs_mul, abs_div, abs_of_nonneg hφ0.le]
  have hfac : |(ArithmeticFunction.moebius x.1 : ℝ)| / (x.1.totient : ℝ) *
      |((|ArithmeticFunction.moebius x.2| : ℤ) : ℝ)| ≤ 1 / (x.1.totient : ℝ) := by
    simpa using mul_le_mul (div_le_div_of_nonneg_right h1 hφ0.le) h2 (abs_nonneg _)
      (by positivity)
  constructor
  · have hφ' : 1 / (x.1.totient : ℝ) ≤ 1 := (div_le_iff₀ hφ0).mpr (by simpa using hφ1)
    have he' : 1 / (x.2 : ℝ) ≤ 1 := (div_le_iff₀ he0).mpr (by simpa using (show 1 ≤ (x.2 : ℝ) by exact_mod_cast he1))
    simpa using mul_le_mul (hfac.trans hφ') (hV.trans he') (abs_nonneg _) zero_le_one
  · refine (mul_le_mul (hfac.trans (pps_inv_totient hd1)) hVpow (abs_nonneg _) (by positivity)).trans ?_
    have hepow : 1 / (x.2 : ℝ) ≤ (x.2 : ℝ) ^ (-(3 / 4) : ℝ) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast he1) (by norm_num)
    rw [ppsPairProduct, show (Q : ℝ) ^ (-(1 / 8) : ℝ) * ((x.1 * x.2 : ℕ) : ℝ) ^ (1 / 8 : ℝ) /
      (x.2 : ℝ) = (Q : ℝ) ^ (-(1 / 8) : ℝ) * ((x.1 * x.2 : ℕ) : ℝ) ^ (1 / 8 : ℝ) *
        (1 / (x.2 : ℝ)) by ring]
    have hL : 2 * (x.1 : ℝ) ^ (-(3 / 4) : ℝ) *
        ((Q : ℝ) ^ (-(1 / 8) : ℝ) * ((x.1 * x.2 : ℕ) : ℝ) ^ (1 / 8 : ℝ) *
          (1 / (x.2 : ℝ))) ≤
        2 * (x.1 : ℝ) ^ (-(3 / 4) : ℝ) *
        ((Q : ℝ) ^ (-(1 / 8) : ℝ) * ((x.1 * x.2 : ℕ) : ℝ) ^ (1 / 8 : ℝ) *
          (x.2 : ℝ) ^ (-(3 / 4) : ℝ)) := by gcongr
    refine hL.trans_eq ?_
    rw [Nat.cast_mul, Real.mul_rpow hd0.le he0.le, Real.mul_rpow hd0.le he0.le]
    have hd' : (x.1 : ℝ) ^ (-(3 / 4) : ℝ) * (x.1 : ℝ) ^ (1 / 8 : ℝ) =
        (x.1 : ℝ) ^ (-(5 / 8) : ℝ) := by rw [← Real.rpow_add hd0]; norm_num
    have he' : (x.2 : ℝ) ^ (-(3 / 4) : ℝ) * (x.2 : ℝ) ^ (1 / 8 : ℝ) =
        (x.2 : ℝ) ^ (-(5 / 8) : ℝ) := by rw [← Real.rpow_add he0]; norm_num
    rw [← hd', ← he']
    ring

private theorem ppsError_identity (Q n : ℕ) :
    singSeries Q n * ppsT Q n - (∑ q ∈ Ioc 0 Q, ppsD n q) =
      ∑ x ∈ ppsPairs Q, ppsCoeff Q x * ppsChar n (ppsPairProduct x) := by
  have hs : singSeries Q n = ∑ q ∈ Ioc 0 Q, ppsA n q := by
    have hI : Ioc 0 Q = Icc 1 Q := by ext i; simp [Nat.succ_le_iff]
    rw [hI]
    rfl
  have ht : ppsT Q n = ∑ q ∈ Ioc 0 Q, ppsU n q * (((Q / q : ℕ) : ℝ) / (Q : ℝ)) := by
    unfold ppsT
    rw [sum_div]
    refine sum_congr rfl fun q _ => ?_
    rw [mul_div_assoc]
  rw [hs, ht, ppsD, sum_Ioc_mul_eq_sum_prod_filter]
  rw [show (∑ q ∈ Ioc 0 Q, ppsA n q) *
      (∑ q ∈ Ioc 0 Q, ppsU n q * (((Q / q : ℕ) : ℝ) / (Q : ℝ))) =
      ∑ x ∈ ppsPairs Q, ppsA n x.1 * (ppsU n x.2 * (((Q / x.2 : ℕ) : ℝ) / (Q : ℝ))) by
        rw [ppsPairs, sum_product, sum_mul_sum]]
  rw [← ppsPairs, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hd, he⟩ := mem_product.mp hx
  have hd0 := (mem_Ioc.mp hd).1.ne'
  have he0 := (mem_Ioc.mp he).1.ne'
  by_cases hds : Squarefree x.1
  · by_cases hes : Squarefree x.2
    · rw [ppsPairProduct, ppsChar_mul n hd0 he0, ppsChar_squarefree n _ hds,
        ppsChar_squarefree n _ hes]
      simp only [ppsCoeff, ppsV, ppsA, ArithmeticFunction.coe_mk, singTerm, ppsB_apply, ppsU_apply]
      split_ifs <;> ring
    · simp [ppsA, singTerm, ppsB_apply, ppsU_apply, ppsCoeff,
        moebius_eq_zero_of_not_squarefree hes]
  · simp [ppsA, singTerm, ppsCoeff, moebius_eq_zero_of_not_squarefree hds]

private def ppsExponent : ℝ := 127 / 128

-- A nonnegative divisor average times the truncated singular series is close to a positive Euler product.
private theorem ppsSmallSeries_count :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ 100 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N →
        let Q : ℕ := Nat.floor ((N : ℝ) ^ (1 / 16 : ℝ))
        (((Finset.Icc 1 N).filter (fun n =>
          singSeries Q n < Real.exp (-19) / (2 * (Real.log (N : ℝ)) ^ 3))).card : ℝ) ≤
          C * (N : ℝ) ^ ppsExponent := by
  obtain ⟨K, hK, hMoment⟩ := ppsMoment
  let D : ℝ := Real.exp (4 * ∑' j : ℕ, (j : ℝ) ^ (-(3 / 2) : ℝ))
  let c : ℝ := Real.exp (-2)
  let M : ℕ := Nat.ceil ((2 * D / c) ^ 8) + 1
  let N₀ : ℕ := max (4 ^ 16) (M ^ 16)
  have hc : 0 < c := Real.exp_pos _
  have hD : 0 < D := Real.exp_pos _
  refine ⟨(2 * K + 1) / (c / 4) ^ 2, N₀, by positivity,
    (show 100 ≤ 4 ^ 16 by decide).trans (le_max_left _ _), fun N hN => ?_⟩
  dsimp only
  let Q : ℕ := Nat.floor ((N : ℝ) ^ (1 / 16 : ℝ))
  let L : ℝ := Real.log (N : ℝ)
  have hNbig : 4 ^ 16 ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hNp : 0 < (N : ℝ) := by linarith
  have h4root : (4 : ℝ) ≤ (N : ℝ) ^ (1 / 16 : ℝ) := by
    have h : (4 : ℝ) ^ 16 ≤ N := by exact_mod_cast hNbig
    have hh := Real.rpow_le_rpow (by positivity) h (by norm_num : (0 : ℝ) ≤ 1 / 16)
    rw [← Real.rpow_natCast (4 : ℝ) 16, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)] at hh
    norm_num at hh
    exact hh
  have hQ4 : 4 ≤ Q := Nat.le_floor h4root
  have hQ1 : 1 ≤ Q := by omega
  have hQp : 0 < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hQlo : (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 16 : ℝ) ≤ (Q : ℝ) := by
    linarith only [Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 16 : ℝ)), h4root]
  have hQhi : (Q : ℝ) ≤ (N : ℝ) ^ (1 / 16 : ℝ) := Nat.floor_le (by positivity)
  have hQleN : (Q : ℝ) ≤ N := hQhi.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1
      (by norm_num : (1 / 16 : ℝ) ≤ 1))
  have hL1 : 1 ≤ L := by
    have hb : (4 : ℝ) ≤ N := by exact_mod_cast (show 4 ≤ N by omega)
    have h := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ (N : ℝ) by
      linarith [Real.exp_one_lt_d9])
    rwa [Real.log_exp] at h
  have hLp : 0 < L := by linarith
  have hMleQ : M ≤ Q := by
    have hMle : M ^ 16 ≤ N := (le_max_right _ _).trans hN
    have hMc : (M : ℝ) ^ 16 ≤ (N : ℝ) := by exact_mod_cast hMle
    have hR := Real.rpow_le_rpow (by positivity) hMc (by norm_num : (0 : ℝ) ≤ 1 / 16)
    rw [← Real.rpow_natCast (M : ℝ) 16, ← Real.rpow_mul (Nat.cast_nonneg M)] at hR
    norm_num at hR
    exact Nat.le_floor hR
  have hQroot : 2 * D / c ≤ (Q : ℝ) ^ (1 / 8 : ℝ) := by
    have hm : (2 * D / c) ^ 8 ≤ (Q : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil ((2 * D / c) ^ 8) ≤ Q by omega))
    have hr := Real.rpow_le_rpow (by positivity) hm (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rw [← Real.rpow_natCast (2 * D / c) 8, ← Real.rpow_mul (by positivity)] at hr
    norm_num at hr
    exact hr
  have htailBound : D / (Q : ℝ) ^ (1 / 8 : ℝ) ≤ c / 2 := by
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hQp _)]
    have ht := (div_le_iff₀ hc).mp hQroot
    nlinarith only [ht]
  have hMain (n : ℕ) : c / 2 ≤ ∑ q ∈ Ioc 0 Q, ppsD n q := by
    have h1 := ppsModel_positive Q n (by omega)
    have h2 := (ppsModel_tail Q n hQ1).trans htailBound
    linarith only [h1, (le_abs_self _).trans h2]
  have hc19 : Real.exp (-19) ≤ c / 4 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    have he : (4 : ℝ) ≤ Real.exp 17 := by linarith only [Real.add_one_le_exp 17]
    exact (mul_le_mul_of_nonneg_left he (Real.exp_pos (-19)).le).trans_eq (by
      rw [← Real.exp_add]; norm_num [c])
  let bad := (Icc 1 N).filter (fun n => singSeries Q n < Real.exp (-19) / (2 * L ^ 3))
  have hbad (n : ℕ) (hn : n ∈ bad) :
      (c / 4) ^ 2 ≤ (singSeries Q n * ppsT Q n - (∑ q ∈ Ioc 0 Q, ppsD n q)) ^ 2 := by
    have ht : ppsT Q n ≤ 2 * L := by
      linarith only [ppsT_le Q n hQ1, Real.log_le_log hQp hQleN, hL1]
    have hLtwo : 1 ≤ L ^ 2 := one_le_pow₀ hL1
    have hsmall : singSeries Q n * ppsT Q n ≤ c / 4 := by
      calc
        _ ≤ (Real.exp (-19) / (2 * L ^ 3)) * (2 * L) :=
          mul_le_mul (mem_filter.mp hn).2.le ht (ppsT_nonneg Q n) (by positivity)
        _ = Real.exp (-19) / L ^ 2 := by field_simp [hLp.ne']
        _ ≤ Real.exp (-19) := div_le_self (Real.exp_pos _).le hLtwo
        _ ≤ _ := hc19
    have hAbs : c / 4 ≤ |singSeries Q n * ppsT Q n - (∑ q ∈ Ioc 0 Q, ppsD n q)| := by
      have hm := hMain n
      have hl := neg_le_abs (singSeries Q n * ppsT Q n - (∑ q ∈ Ioc 0 Q, ppsD n q))
      linarith only [hm, hl, hsmall]
    exact (pow_le_pow_left₀ (by positivity) hAbs 2).trans_eq (sq_abs _)
  have hMark : (bad.card : ℝ) * (c / 4) ^ 2 ≤
      ∑ n ∈ Icc 1 N, (singSeries Q n * ppsT Q n - (∑ q ∈ Ioc 0 Q, ppsD n q)) ^ 2 := by
    calc
      _ = ∑ _ ∈ bad, (c / 4) ^ 2 := by simp
      _ ≤ ∑ n ∈ bad, (singSeries Q n * ppsT Q n - (∑ q ∈ Ioc 0 Q, ppsD n q)) ^ 2 :=
        sum_le_sum hbad
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have hB := hMoment Q N hQ1 (ppsCoeff Q) (ppsCoeff_bound Q hQ1)
  simp_rw [← ppsError_identity] at hB
  have hnegpow : (Q : ℝ) ^ (-(1 / 4) : ℝ) ≤ 2 * (N : ℝ) ^ (-(1 / 64) : ℝ) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hQlo (by norm_num)).trans ?_
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (by positivity), ← Real.rpow_mul hNp.le]
    norm_num
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num)]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : -(-(1 / 4) : ℝ) ≤ 1)
  have hQpow : (Q : ℝ) ^ 12 ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg Q) hQhi 12).trans_eq ?_
    rw [← Real.rpow_natCast _ 12, ← Real.rpow_mul hNp.le]
    norm_num
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity : 0 < (c / 4) ^ 2)).mpr
  calc
    _ ≤ K * (N : ℝ) * (Q : ℝ) ^ (-(1 / 4) : ℝ) + (Q : ℝ) ^ 12 := hMark.trans hB
    _ ≤ K * (N : ℝ) * (2 * (N : ℝ) ^ (-(1 / 64) : ℝ)) + (N : ℝ) ^ (3 / 4 : ℝ) :=
      (add_le_add (mul_le_mul_of_nonneg_left hnegpow (by positivity)) hQpow)
    _ = 2 * K * (N : ℝ) ^ (63 / 64 : ℝ) + (N : ℝ) ^ (3 / 4 : ℝ) := by
      have h := Real.rpow_add hNp (1 : ℝ) (-(1 / 64) : ℝ)
      norm_num [Real.rpow_one] at h
      rw [h]
      ring
    _ ≤ _ := by
      have h1 := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [ppsExponent] :
        (63 / 64 : ℝ) ≤ ppsExponent)
      have h2 := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [ppsExponent] :
        (3 / 4 : ℝ) ≤ ppsExponent)
      linarith only [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * K), h2]

-- The circle integral identities below are adapted from the Miech formalization
-- in goldbach-proofs, revision 46ee6d1ac, Apache-2.0.
section Circle

open Complex MeasureTheory
open Conjectures.Goldbach.SingleNSquareShiftFiveHalvesGrhAux
open Conjectures.Goldbach.SingleNMajorMainAndSieveL2Aux hiding
  e e_zero e_add norm_e e_int integral_e_int

private lemma integrableOn_finset_sum' {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → ℝ → E} {t : Set ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) t volume) :
    IntegrableOn (fun α => ∑ i ∈ s, f i α) t volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun α => ∑ i ∈ insert a s, f i α) = fun α => f a α + ∑ i ∈ s, f i α := by
      funext α; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → ℝ → E} {t : Set ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) t volume) :
    (∫ α in t, ∑ i ∈ s, f i α) = ∑ i ∈ s, ∫ α in t, f i α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun α => ∑ i ∈ insert a s, f i α) = fun α => f a α + ∑ i ∈ s, f i α := by
      funext α; exact Finset.sum_insert ha
    rw [h1, integral_add (hf a (Finset.mem_insert_self a s))
      (integrableOn_finset_sum' s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private def majU_set (Q : ℕ) (Δ : ℝ) : Set ℝ :=
  ⋃ x ∈ majIdx Q, arcIoc Δ x

private def minS_set (Q : ℕ) (Δ : ℝ) : Set ℝ :=
  Set.Ioc Δ (Δ + 1) \ majU_set Q Δ

private def g_min_fn (N M Q : ℕ) (Δ : ℝ) : ℝ → ℂ :=
  Set.indicator (minS_set Q Δ) (fun α => P_sum W_fn N α * S_phi_fn phi_fn M α)

private def g_repl_fn (N M Q : ℕ) (Δ : ℝ) : ℝ → ℂ := fun α =>
  ∑ x ∈ majIdx Q, Set.indicator (arcIoc Δ x)
    (fun α => (P_sum W_fn N α - M_arc_fn W_fn N x.1 (α - (x.2 : ℝ) / (x.1 : ℝ))) * S_phi_fn phi_fn M α) α

private def g_maj_fn (N M Q : ℕ) (Δ : ℝ) : ℝ → ℂ := fun α =>
  ∑ x ∈ majIdx Q, Set.indicator (arcIoc Δ x)
    (fun α => M_arc_fn W_fn N x.1 (α - (x.2 : ℝ) / (x.1 : ℝ)) * S_phi_fn phi_fn M α) α

private def E_min_fn (N M Q : ℕ) (Δ : ℝ) (n : ℕ) : ℂ :=
  ∫ α in Set.Ioc Δ (Δ + 1), g_min_fn N M Q Δ α * e (-(n : ℝ) * α)

private def E_repl_fn (N M Q : ℕ) (Δ : ℝ) (n : ℕ) : ℂ :=
  ∫ α in Set.Ioc Δ (Δ + 1), g_repl_fn N M Q Δ α * e (-(n : ℝ) * α)

private lemma majU_measurableSet (Q : ℕ) (Δ : ℝ) : MeasurableSet (majU_set Q Δ) :=
  Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ioc

private lemma minS_measurableSet (Q : ℕ) (Δ : ℝ) : MeasurableSet (minS_set Q Δ) :=
  measurableSet_Ioc.diff (majU_measurableSet Q Δ)

private lemma g_decomp_on_Ioc {N M Q : ℕ} {Δ : ℝ} (h2Δ_lt_Q2 : 2 * Δ < 1 / ((Q : ℝ) ^ 2))
    {α : ℝ} (hα : α ∈ Set.Ioc Δ (Δ + 1)) :
    P_sum W_fn N α * S_phi_fn phi_fn M α =
      g_min_fn N M Q Δ α + g_repl_fn N M Q Δ α + g_maj_fn N M Q Δ α := by
  by_cases hmem : α ∈ majU_set Q Δ
  · obtain ⟨x₀, hx₀, hαx₀⟩ := Set.mem_iUnion₂.mp hmem
    have hnot_min : α ∉ minS_set Q Δ := fun h => h.2 hmem
    have hmin0 : g_min_fn N M Q Δ α = 0 := Set.indicator_of_notMem hnot_min _
    have hrepl_eq : g_repl_fn N M Q Δ α =
        (P_sum W_fn N α - M_arc_fn W_fn N x₀.1 (α - (x₀.2 : ℝ) / (x₀.1 : ℝ))) * S_phi_fn phi_fn M α := by
      unfold g_repl_fn
      rw [Finset.sum_eq_single x₀]
      · exact Set.indicator_of_mem hαx₀ _
      · intro y hy hne
        exact Set.indicator_of_notMem
          (fun hαy => Set.disjoint_left.mp (arcIoc_disjoint h2Δ_lt_Q2 hy hx₀ hne) hαy hαx₀) _
      · intro h; exact absurd hx₀ h
    have hmaj_eq : g_maj_fn N M Q Δ α =
        M_arc_fn W_fn N x₀.1 (α - (x₀.2 : ℝ) / (x₀.1 : ℝ)) * S_phi_fn phi_fn M α := by
      unfold g_maj_fn
      rw [Finset.sum_eq_single x₀]
      · exact Set.indicator_of_mem hαx₀ _
      · intro y hy hne
        exact Set.indicator_of_notMem
          (fun hαy => Set.disjoint_left.mp (arcIoc_disjoint h2Δ_lt_Q2 hy hx₀ hne) hαy hαx₀) _
      · intro h; exact absurd hx₀ h
    rw [hmin0, hrepl_eq, hmaj_eq]; ring
  · have hmin1 : g_min_fn N M Q Δ α = P_sum W_fn N α * S_phi_fn phi_fn M α :=
      Set.indicator_of_mem (show α ∈ minS_set Q Δ from ⟨hα, hmem⟩) _
    have hrepl0 : g_repl_fn N M Q Δ α = 0 :=
      Finset.sum_eq_zero fun x hx =>
        Set.indicator_of_notMem (fun hαx => hmem (Set.mem_biUnion hx hαx)) _
    have hmaj0 : g_maj_fn N M Q Δ α = 0 :=
      Finset.sum_eq_zero fun x hx =>
        Set.indicator_of_notMem (fun hαx => hmem (Set.mem_biUnion hx hαx)) _
    rw [hmin1, hrepl0, hmaj0, add_zero, add_zero]

private lemma g_repl_norm_sq_eq {N M Q : ℕ} {Δ : ℝ} (h2Δ_lt_Q2 : 2 * Δ < 1 / ((Q : ℝ) ^ 2)) (α : ℝ) :
    ‖g_repl_fn N M Q Δ α‖ ^ 2 =
      ∑ x ∈ majIdx Q, Set.indicator (arcIoc Δ x)
        (fun α => ‖(P_sum W_fn N α - M_arc_fn W_fn N x.1 (α - (x.2 : ℝ) / (x.1 : ℝ))) * S_phi_fn phi_fn M α‖ ^ 2) α := by
  by_cases hmem : α ∈ majU_set Q Δ
  · obtain ⟨x₀, hx₀, hαx₀⟩ := Set.mem_iUnion₂.mp hmem
    have hL : g_repl_fn N M Q Δ α =
        (P_sum W_fn N α - M_arc_fn W_fn N x₀.1 (α - (x₀.2 : ℝ) / (x₀.1 : ℝ))) * S_phi_fn phi_fn M α := by
      unfold g_repl_fn
      rw [Finset.sum_eq_single x₀]
      · exact Set.indicator_of_mem hαx₀ _
      · intro y hy hne
        exact Set.indicator_of_notMem
          (fun hαy => Set.disjoint_left.mp (arcIoc_disjoint h2Δ_lt_Q2 hy hx₀ hne) hαy hαx₀) _
      · intro h; exact absurd hx₀ h
    rw [hL, Finset.sum_eq_single x₀]
    · rw [Set.indicator_of_mem hαx₀]
    · intro y hy hne
      rw [Set.indicator_of_notMem
        (fun hαy => Set.disjoint_left.mp (arcIoc_disjoint h2Δ_lt_Q2 hy hx₀ hne) hαy hαx₀)]
    · intro h; exact absurd hx₀ h
  · have hL : g_repl_fn N M Q Δ α = 0 := Finset.sum_eq_zero fun x hx =>
      Set.indicator_of_notMem (fun hαx => hmem (Set.mem_biUnion hx hαx)) _
    rw [hL, norm_zero, zero_pow (by norm_num)]
    symm
    exact Finset.sum_eq_zero fun x hx =>
      Set.indicator_of_notMem (fun hαx => hmem (Set.mem_biUnion hx hαx)) _

private lemma g_min_integrable (N M Q : ℕ) (Δ : ℝ) :
    IntegrableOn (g_min_fn N M Q Δ) (Set.Ioc Δ (Δ + 1)) volume ∧
    IntegrableOn (fun α => ‖g_min_fn N M Q Δ α‖ ^ 2) (Set.Ioc Δ (Δ + 1)) volume := by
  have hPS_cont : Continuous (fun α => P_sum W_fn N α * S_phi_fn phi_fn M α) :=
    (P_sum_continuous W_fn N).mul (S_phi_continuous phi_fn M)
  refine ⟨(hPS_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator (minS_measurableSet Q Δ), ?_⟩
  have hpt : ∀ α, ‖g_min_fn N M Q Δ α‖ ^ 2 =
      Set.indicator (minS_set Q Δ) (fun α => ‖P_sum W_fn N α * S_phi_fn phi_fn M α‖ ^ 2) α := by
    intro α; unfold g_min_fn; by_cases h : α ∈ minS_set Q Δ <;> simp [h]
  simp_rw [hpt]
  exact (((hPS_cont.norm).pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator (minS_measurableSet Q Δ)

private lemma g_repl_integrable {N M Q : ℕ} {Δ : ℝ} (h2Δ_lt_Q2 : 2 * Δ < 1 / ((Q : ℝ) ^ 2)) :
    IntegrableOn (g_repl_fn N M Q Δ) (Set.Ioc Δ (Δ + 1)) volume ∧
    IntegrableOn (fun α => ‖g_repl_fn N M Q Δ α‖ ^ 2) (Set.Ioc Δ (Δ + 1)) volume := by
  have hrepl_term_cont : ∀ x : ℕ × ℕ, Continuous (fun α =>
      (P_sum W_fn N α - M_arc_fn W_fn N x.1 (α - (x.2 : ℝ) / (x.1 : ℝ))) * S_phi_fn phi_fn M α) := fun x =>
    ((P_sum_continuous W_fn N).sub
      ((M_arc_continuous W_fn N x.1).comp (continuous_id.sub continuous_const))).mul (S_phi_continuous phi_fn M)
  constructor
  · exact integrableOn_finset_sum' _ fun x _ =>
      ((hrepl_term_cont x).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator measurableSet_Ioc
  · simp_rw [g_repl_norm_sq_eq h2Δ_lt_Q2]
    exact integrableOn_finset_sum' _ fun x _ =>
      (((hrepl_term_cont x).norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator measurableSet_Ioc

private lemma E_min_L2_bound {C_pois : ℝ} (hC_pois_pos : 0 < C_pois)
    (hPois : ∀ (M q : ℕ) (a : ℤ) (θ : ℝ), 2 ≤ M → 1 ≤ q → q ≤ M → Int.gcd a q = 1 →
      let β : ℝ := θ - (a : ℝ) / (q : ℝ)
      (|β| ≤ 1 / ((q : ℝ) * (M : ℝ)) →
        ‖S_phi_fn phi_fn M θ‖ ≤
          C_pois * ((M : ℝ) / Real.sqrt ((q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|)) + Real.sqrt (M : ℝ))))
    {N M Q : ℕ} {Δ : ℝ} (hN4 : 4 ≤ N) (hQ_pos : 1 ≤ Q) (h8Q2_le_M : 8 * Q ^ 2 ≤ M)
    (hΔ_eq : Δ = 1 / (8 * (Q : ℝ) * (M : ℝ))) :
    ∑ n ∈ Finset.Icc 1 N, ‖E_min_fn N M Q Δ n‖ ^ 2 ≤
      8 * C_pois ^ 2 * ((M : ℝ) ^ 2 / (Q : ℝ)) * (N : ℝ) * Real.log (N : ℝ) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
  obtain ⟨hg_min_int, hg_min2_int⟩ := g_min_integrable N M Q Δ
  have hbes := bessel_Ioc_shift Δ N hg_min_int hg_min2_int
  have hP_int : ∫ α in Set.Ioc Δ (Δ + 1), ‖P_sum W_fn N α‖ ^ 2 ≤ 2 * (N : ℝ) * Real.log (N : ℝ) := by
    rw [← intervalIntegral.integral_of_le (by linarith : Δ ≤ Δ + 1)]
    have hper : Function.Periodic (fun α => ‖P_sum W_fn N α‖ ^ 2) 1 := fun α => by
      dsimp only; rw [P_sum_periodic]
    have heq := hper.intervalIntegral_add_eq Δ 0
    rw [zero_add] at heq
    rw [heq]
    exact parseval_P_le N (by omega)
  have hpt_min : ∀ α ∈ Set.Ioc Δ (Δ + 1),
      ‖g_min_fn N M Q Δ α‖ ^ 2 ≤ (2 * C_pois * ((M : ℝ) / Real.sqrt (Q : ℝ))) ^ 2 * ‖P_sum W_fn N α‖ ^ 2 := by
    intro α hα
    by_cases hm : α ∈ minS_set Q Δ
    · have hnot : α ∉ ⋃ x ∈ majIdx Q, arcIoc Δ x := hm.2
      have hS := minor_S_phi_sup hC_pois_pos hPois hQ_pos h8Q2_le_M hΔ_eq hα hnot
      have hval : g_min_fn N M Q Δ α = P_sum W_fn N α * S_phi_fn phi_fn M α := Set.indicator_of_mem hm _
      rw [hval, norm_mul, mul_pow, mul_comm (‖P_sum W_fn N α‖ ^ 2)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hS 2) (sq_nonneg _)
    · have h0 : g_min_fn N M Q Δ α = 0 := Set.indicator_of_notMem hm _
      rw [h0, norm_zero, zero_pow (by norm_num)]
      positivity
  have hP2_int : IntegrableOn (fun α => ‖P_sum W_fn N α‖ ^ 2) (Set.Ioc Δ (Δ + 1)) volume :=
    (((P_sum_continuous W_fn N).norm).pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  calc ∑ n ∈ Finset.Icc 1 N, ‖E_min_fn N M Q Δ n‖ ^ 2
      ≤ ∫ α in Set.Ioc Δ (Δ + 1), ‖g_min_fn N M Q Δ α‖ ^ 2 := hbes
    _ ≤ ∫ α in Set.Ioc Δ (Δ + 1),
          (2 * C_pois * ((M : ℝ) / Real.sqrt (Q : ℝ))) ^ 2 * ‖P_sum W_fn N α‖ ^ 2 :=
        setIntegral_mono_on hg_min2_int (hP2_int.const_mul _) measurableSet_Ioc hpt_min
    _ = (2 * C_pois * ((M : ℝ) / Real.sqrt (Q : ℝ))) ^ 2 *
          ∫ α in Set.Ioc Δ (Δ + 1), ‖P_sum W_fn N α‖ ^ 2 := integral_const_mul _ _
    _ ≤ (2 * C_pois * ((M : ℝ) / Real.sqrt (Q : ℝ))) ^ 2 * (2 * (N : ℝ) * Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hP_int (sq_nonneg _)
    _ = 8 * C_pois ^ 2 * ((M : ℝ) ^ 2 / (Q : ℝ)) * (N : ℝ) * Real.log (N : ℝ) := by
        rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hQpos.le]; ring

private lemma E_repl_L2_bound {C_gal : ℝ} (hC_gal_pos : 0 < C_gal) {N_gal : ℕ}
    (hGal : ∀ (N q : ℕ) (Δ : ℝ), N_gal ≤ N → 1 ≤ q → q ^ 4 ≤ N →
      1 / (N : ℝ) ≤ Δ → Δ ≤ 1 / (2 * (q : ℝ)) →
      ∫ β in (-Δ)..Δ,
        ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2 ≤
        C_gal * (q : ℝ) * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2)
    {N M Q : ℕ} {Δ : ℝ} (hN_gal : N_gal ≤ N) (hQ_pos : 1 ≤ Q) (hM_pos : 1 ≤ M)
    (hQ_pow4_le : Q ^ 4 ≤ N) (hΔ_eq : Δ = 1 / (8 * (Q : ℝ) * (M : ℝ)))
    (h2Δ_lt_Q2 : 2 * Δ < 1 / ((Q : ℝ) ^ 2)) (h2Δ_lt_Q : 2 * Δ < 1 / (Q : ℝ))
    (hΔ_ge_invN : 1 / (N : ℝ) ≤ Δ) (hΔ_le_half : ∀ q : ℕ, 1 ≤ q → q ≤ Q → Δ ≤ 1 / (2 * (q : ℝ))) :
    ∑ n ∈ Finset.Icc 1 N, ‖E_repl_fn N M Q Δ n‖ ^ 2 ≤
      C_gal * (Q : ℝ) * (M : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hΔ_pos : 0 < Δ := by rw [hΔ_eq]; positivity
  obtain ⟨hg_repl_int, hg_repl2_int⟩ := g_repl_integrable (N := N) (M := M) h2Δ_lt_Q2
  have hbes := bessel_Ioc_shift Δ N hg_repl_int hg_repl2_int
  have hrepl_term_cont : ∀ x : ℕ × ℕ, Continuous (fun α =>
      (P_sum W_fn N α - M_arc_fn W_fn N x.1 (α - (x.2 : ℝ) / (x.1 : ℝ))) * S_phi_fn phi_fn M α) := fun x =>
    ((P_sum_continuous W_fn N).sub
      ((M_arc_continuous W_fn N x.1).comp (continuous_id.sub continuous_const))).mul (S_phi_continuous phi_fn M)
  have hint_eq : (∫ α in Set.Ioc Δ (Δ + 1), ‖g_repl_fn N M Q Δ α‖ ^ 2) =
      ∑ q ∈ Finset.Icc 1 Q,
        ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          ∫ β in Set.Ioc (-Δ) Δ,
            ‖(P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β) *
              S_phi_fn phi_fn M ((a : ℝ) / (q : ℝ) + β)‖ ^ 2 := by
    simp_rw [g_repl_norm_sq_eq h2Δ_lt_Q2]
    have hint_sq : ∀ x ∈ majIdx Q, IntegrableOn (fun α => Set.indicator (arcIoc Δ x)
        (fun α => ‖(P_sum W_fn N α - M_arc_fn W_fn N x.1 (α - (x.2 : ℝ) / (x.1 : ℝ))) *
          S_phi_fn phi_fn M α‖ ^ 2) α) (Set.Ioc Δ (Δ + 1)) volume := fun x _ =>
      (((hrepl_term_cont x).norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator measurableSet_Ioc
    rw [integral_finset_sum' _ hint_sq]
    rw [sum_majIdx]
    refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun a ha => ?_
    have hx : (q, a) ∈ majIdx Q := by
      rw [Finset.mem_Icc] at hq
      rw [Finset.mem_filter, Finset.mem_Icc] at ha
      exact mem_majIdx.mpr ⟨hq.1, hq.2, ha.1.1, ha.1.2, ha.2⟩
    have hmeas_arc : MeasurableSet (arcIoc Δ (q, a)) := measurableSet_Ioc
    rw [setIntegral_indicator hmeas_arc,
      Set.inter_eq_right.mpr (arcIoc_subset hΔ_pos h2Δ_lt_Q hx)]
    unfold arcIoc
    rw [← intervalIntegral.integral_of_le (by linarith : (a : ℝ) / (q : ℝ) - Δ ≤ (a : ℝ) / (q : ℝ) + Δ),
      ← intervalIntegral.integral_of_le (by linarith : -Δ ≤ Δ)]
    have hshift := intervalIntegral.integral_comp_add_left
      (fun α => ‖(P_sum W_fn N α - M_arc_fn W_fn N q (α - (a : ℝ) / (q : ℝ))) * S_phi_fn phi_fn M α‖ ^ 2)
      ((a : ℝ) / (q : ℝ)) (a := -Δ) (b := Δ)
    simpa [add_sub_cancel_left, sub_eq_add_neg] using hshift.symm
  have hper_q : ∀ q ∈ Finset.Icc 1 Q,
      (∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        ∫ β in Set.Ioc (-Δ) Δ,
          ‖(P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β) *
            S_phi_fn phi_fn M ((a : ℝ) / (q : ℝ) + β)‖ ^ 2) ≤
      (M : ℝ) ^ 2 * (C_gal * (q : ℝ) * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
    have hq4N : q ^ 4 ≤ N := (Nat.pow_le_pow_left hqQ 4).trans hQ_pow4_le
    have hgal_q := hGal N q Δ hN_gal hq1 hq4N hΔ_ge_invN (hΔ_le_half q hq1 hqQ)
    have hpt_a : ∀ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        (∫ β in Set.Ioc (-Δ) Δ,
          ‖(P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β) *
            S_phi_fn phi_fn M ((a : ℝ) / (q : ℝ) + β)‖ ^ 2) ≤
        (M : ℝ) ^ 2 * intervalIntegral (fun β => ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2)
          (-Δ) Δ volume := by
      intro a _
      rw [← intervalIntegral.integral_of_le (by linarith : -Δ ≤ Δ), ← intervalIntegral.integral_const_mul]
      have hcontL : Continuous (fun β => ‖(P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β) *
          S_phi_fn phi_fn M ((a : ℝ) / (q : ℝ) + β)‖ ^ 2) :=
        (((P_sum_continuous W_fn N).comp (continuous_const.add continuous_id) |>.sub
          (M_arc_continuous W_fn N q)).mul
          ((S_phi_continuous phi_fn M).comp (continuous_const.add continuous_id))).norm.pow 2
      have hcontR : Continuous (fun β => (M : ℝ) ^ 2 * ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2) :=
        continuous_const.mul ((((P_sum_continuous W_fn N).comp (continuous_const.add continuous_id)).sub
          (M_arc_continuous W_fn N q)).norm.pow 2)
      refine intervalIntegral.integral_mono_on (by linarith) (hcontL.intervalIntegrable _ _)
        (hcontR.intervalIntegrable _ _) fun β _ => ?_
      rw [norm_mul, mul_pow, mul_comm ((M : ℝ) ^ 2)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_S_phi_le M _) 2) (sq_nonneg _)
    calc ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q), _
        ≤ ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
            (M : ℝ) ^ 2 * intervalIntegral (fun β => ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2)
              (-Δ) Δ volume := Finset.sum_le_sum hpt_a
      _ = (M : ℝ) ^ 2 * intervalIntegral (fun β =>
            ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
              ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2) (-Δ) Δ volume := by
          rw [← Finset.mul_sum]
          congr 1
          rw [intervalIntegral.integral_of_le (by linarith : -Δ ≤ Δ)]
          have hint_a : ∀ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
              IntegrableOn (fun β => ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2)
                (Set.Ioc (-Δ) Δ) volume := fun a _ =>
            ((((P_sum_continuous W_fn N).comp (continuous_const.add continuous_id)).sub
              (M_arc_continuous W_fn N q)).norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
          rw [integral_finset_sum' _ hint_a]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [intervalIntegral.integral_of_le (by linarith : -Δ ≤ Δ)]
      _ ≤ (M : ℝ) ^ 2 * (C_gal * (q : ℝ) * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hgal_q (sq_nonneg _)
  calc ∑ n ∈ Finset.Icc 1 N, ‖E_repl_fn N M Q Δ n‖ ^ 2
      ≤ ∫ α in Set.Ioc Δ (Δ + 1), ‖g_repl_fn N M Q Δ α‖ ^ 2 := hbes
    _ = ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q), _ := hint_eq
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, ((M : ℝ) ^ 2 * (C_gal * (q : ℝ) * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2)) :=
        Finset.sum_le_sum hper_q
    _ ≤ ∑ _q ∈ Finset.Icc 1 Q, ((M : ℝ) ^ 2 * (C_gal * (Q : ℝ) * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2)) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hqQ : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq).2
        have hnn : 0 ≤ (M : ℝ) ^ 2 * (C_gal * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by positivity
        have heq1 : (M : ℝ) ^ 2 * (C_gal * (q : ℝ) * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) =
            (q : ℝ) * ((M : ℝ) ^ 2 * (C_gal * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2)) := by ring
        have heq2 : (M : ℝ) ^ 2 * (C_gal * (Q : ℝ) * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) =
            (Q : ℝ) * ((M : ℝ) ^ 2 * (C_gal * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2)) := by ring
        rw [heq1, heq2]
        exact mul_le_mul_of_nonneg_right hqQ hnn
    _ = (Q : ℝ) * ((M : ℝ) ^ 2 * (C_gal * (Q : ℝ) * (1 / (8 * (Q : ℝ) * (M : ℝ))) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2)) := by
        simp [hΔ_eq]
    _ = (1 / 8 : ℝ) * (C_gal * (Q : ℝ) * (M : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
        field_simp [hQpos.ne', hMpos.ne']
    _ ≤ C_gal * (Q : ℝ) * (M : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
        have : 0 ≤ C_gal * (Q : ℝ) * (M : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by positivity
        linarith

private lemma repCount_decomp_bound {Kφ0 Kφ1 KW2 : ℝ}
    (hKφ0 : 0 ≤ Kφ0) (hKφ1 : 0 ≤ Kφ1) (hKW2 : 0 ≤ KW2)
    (hφbdd : ∀ x, |phi_fn x| ≤ Kφ0)
    (hφlip : ∀ x y, |phi_fn x - phi_fn y| ≤ Kφ1 * |x - y|)
    (hW2nd : ∀ x h : ℝ, |W_fn (x + 2 * h) - 2 * W_fn (x + h) + W_fn x| ≤ KW2 * h ^ 2)
    {N M Q n : ℕ} {Δ : ℝ} (hN20 : 20 ≤ N) (hM1 : 1 ≤ M) (hQ1 : 1 ≤ Q)
    (hM_sq_le : M ^ 2 ≤ N / 10) (hΔ_eq : Δ = 1 / (8 * (Q : ℝ) * (M : ℝ)))
    (h2Δ_lt_Q2 : 2 * Δ < 1 / ((Q : ℝ) ^ 2)) (h2Δ_lt_Q : 2 * Δ < 1 / (Q : ℝ))
    (hΔ_le_half : Δ ≤ 1 / 2)
    (hn_lo : N / 2 + 1 ≤ n) (hn_hi : n ≤ 11 * N / 20) :
    ‖(repCount N M n : ℂ) -
        (((∑ m ∈ Finset.Icc 1 M, phi_fn ((m : ℝ) / (M : ℝ))) * singSeries Q n : ℝ) : ℂ) -
        E_min_fn N M Q Δ n - E_repl_fn N M Q Δ n‖ ≤
      (Kφ1 + 2 * Kφ0 + KW2) * (Q : ℝ) ^ 2 := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hΔ_pos : 0 < Δ := by rw [hΔ_eq]; positivity
  have hM_sq_le_N : M ^ 2 ≤ N := hM_sq_le.trans (Nat.div_le_self N 10)
  obtain ⟨hg_min_int, _⟩ := g_min_integrable N M Q Δ
  obtain ⟨hg_repl_int, _⟩ := g_repl_integrable (N := N) (M := M) h2Δ_lt_Q2
  have hmaj_term_cont : ∀ x : ℕ × ℕ, Continuous (fun α =>
      M_arc_fn W_fn N x.1 (α - (x.2 : ℝ) / (x.1 : ℝ)) * S_phi_fn phi_fn M α) := fun x =>
    ((M_arc_continuous W_fn N x.1).comp (continuous_id.sub continuous_const)).mul (S_phi_continuous phi_fn M)
  have hrc := repCount_eq_circle_integral N M n Δ
  have hint_gmin_e : IntegrableOn (fun α => g_min_fn N M Q Δ α * e (-(n : ℝ) * α))
      (Set.Ioc Δ (Δ + 1)) volume := by
    refine hg_min_int.norm.mono' ?_ ?_
    · exact hg_min_int.aestronglyMeasurable.mul
        (e_continuous.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    · filter_upwards with α; rw [norm_mul, norm_e, mul_one]
  have hint_grepl_e : IntegrableOn (fun α => g_repl_fn N M Q Δ α * e (-(n : ℝ) * α))
      (Set.Ioc Δ (Δ + 1)) volume := by
    refine hg_repl_int.norm.mono' ?_ ?_
    · exact hg_repl_int.aestronglyMeasurable.mul
        (e_continuous.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    · filter_upwards with α; rw [norm_mul, norm_e, mul_one]
  have hint_gmaj_term : ∀ x : ℕ × ℕ, IntegrableOn (fun α =>
      Set.indicator (arcIoc Δ x) (fun α =>
        M_arc_fn W_fn N x.1 (α - (x.2 : ℝ) / (x.1 : ℝ)) * S_phi_fn phi_fn M α) α * e (-(n : ℝ) * α))
      (Set.Ioc Δ (Δ + 1)) volume := by
    intro x
    have heq : (fun α => Set.indicator (arcIoc Δ x) (fun α =>
        M_arc_fn W_fn N x.1 (α - (x.2 : ℝ) / (x.1 : ℝ)) * S_phi_fn phi_fn M α) α * e (-(n : ℝ) * α)) =
        Set.indicator (arcIoc Δ x) (fun α =>
          M_arc_fn W_fn N x.1 (α - (x.2 : ℝ) / (x.1 : ℝ)) * S_phi_fn phi_fn M α * e (-(n : ℝ) * α)) := by
      funext α; by_cases h : α ∈ arcIoc Δ x <;> simp [h]
    rw [heq]
    exact (((hmaj_term_cont x).mul (e_continuous.comp (continuous_const.mul continuous_id))).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self).indicator measurableSet_Ioc
  have hint_gmaj_e : IntegrableOn (fun α => g_maj_fn N M Q Δ α * e (-(n : ℝ) * α))
      (Set.Ioc Δ (Δ + 1)) volume := by
    have : (fun α => g_maj_fn N M Q Δ α * e (-(n : ℝ) * α)) = fun α =>
        ∑ x ∈ majIdx Q, Set.indicator (arcIoc Δ x)
          (fun α => M_arc_fn W_fn N x.1 (α - (x.2 : ℝ) / (x.1 : ℝ)) * S_phi_fn phi_fn M α) α * e (-(n : ℝ) * α) := by
      funext α; unfold g_maj_fn; rw [Finset.sum_mul]
    rw [this]
    exact integrableOn_finset_sum' _ fun x _ => hint_gmaj_term x
  have hsplit_int : (repCount N M n : ℂ) =
      E_min_fn N M Q Δ n + E_repl_fn N M Q Δ n +
        ∫ α in Set.Ioc Δ (Δ + 1), g_maj_fn N M Q Δ α * e (-(n : ℝ) * α) := by
    rw [hrc]
    have hpt : ∀ α ∈ Set.Ioc Δ (Δ + 1),
        P_sum W_fn N α * S_phi_fn phi_fn M α * e (-(n : ℝ) * α) =
        g_min_fn N M Q Δ α * e (-(n : ℝ) * α) +
        g_repl_fn N M Q Δ α * e (-(n : ℝ) * α) +
        g_maj_fn N M Q Δ α * e (-(n : ℝ) * α) := by
      intro α hα; rw [g_decomp_on_Ioc h2Δ_lt_Q2 hα]; ring
    have hsum12 : IntegrableOn (fun α =>
        g_min_fn N M Q Δ α * e (-(n : ℝ) * α) + g_repl_fn N M Q Δ α * e (-(n : ℝ) * α))
        (Set.Ioc Δ (Δ + 1)) volume := hint_gmin_e.add hint_grepl_e
    rw [setIntegral_congr_fun measurableSet_Ioc hpt,
      integral_add hsum12 hint_gmaj_e, integral_add hint_gmin_e hint_grepl_e]
    rfl
  have hmaj_eval : (∫ α in Set.Ioc Δ (Δ + 1), g_maj_fn N M Q Δ α * e (-(n : ℝ) * α)) =
      (∑ q ∈ Finset.Icc 1 Q,
        ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc 1 M, (phi_fn ((m : ℝ) / (M : ℝ)) : ℂ) * ramanujanSum q ((m : ℤ) ^ 2 - (n : ℤ))) -
      (∑ q ∈ Finset.Icc 1 Q,
        ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          ((∫ β in Set.Ioc (-1 / 2 : ℝ) (-Δ),
              M_arc_fn W_fn N q β * S_phi_fn phi_fn M ((a : ℝ) / (q : ℝ) + β) *
                e (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β))) +
           (∫ β in Set.Ioc Δ (1 / 2 : ℝ),
              M_arc_fn W_fn N q β * S_phi_fn phi_fn M ((a : ℝ) / (q : ℝ) + β) *
                e (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β))))) := by
    rw [← major_full_eval hN20 hM_sq_le hn_lo hn_hi]
    have h1 : (∫ α in Set.Ioc Δ (Δ + 1), g_maj_fn N M Q Δ α * e (-(n : ℝ) * α)) =
        ∑ q ∈ Finset.Icc 1 Q,
          ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
            ∫ β in Set.Ioc (-Δ) Δ,
              M_arc_fn W_fn N q β * S_phi_fn phi_fn M ((a : ℝ) / (q : ℝ) + β) *
                e (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β)) := by
      have hfun : (fun α => g_maj_fn N M Q Δ α * e (-(n : ℝ) * α)) = fun α =>
          ∑ x ∈ majIdx Q, Set.indicator (arcIoc Δ x)
            (fun α => M_arc_fn W_fn N x.1 (α - (x.2 : ℝ) / (x.1 : ℝ)) * S_phi_fn phi_fn M α) α *
              e (-(n : ℝ) * α) := by
        funext α; unfold g_maj_fn; rw [Finset.sum_mul]
      rw [hfun, integral_finset_sum' _ fun x _ => hint_gmaj_term x, sum_majIdx]
      refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun a ha => ?_
      have hx : (q, a) ∈ majIdx Q := by
        rw [Finset.mem_Icc] at hq; rw [Finset.mem_filter, Finset.mem_Icc] at ha
        exact mem_majIdx.mpr ⟨hq.1, hq.2, ha.1.1, ha.1.2, ha.2⟩
      have hind : (fun α => Set.indicator (arcIoc Δ (q, a))
          (fun α => M_arc_fn W_fn N q (α - (a : ℝ) / (q : ℝ)) * S_phi_fn phi_fn M α) α * e (-(n : ℝ) * α)) =
          Set.indicator (arcIoc Δ (q, a))
            (fun α => M_arc_fn W_fn N q (α - (a : ℝ) / (q : ℝ)) * S_phi_fn phi_fn M α * e (-(n : ℝ) * α)) := by
        funext α; by_cases h : α ∈ arcIoc Δ (q, a) <;> simp [h]
      have hmeas_arc : MeasurableSet (arcIoc Δ (q, a)) := measurableSet_Ioc
      rw [hind, setIntegral_indicator hmeas_arc,
        Set.inter_eq_right.mpr (arcIoc_subset hΔ_pos h2Δ_lt_Q hx)]
      unfold arcIoc
      rw [← intervalIntegral.integral_of_le (by linarith : (a : ℝ) / (q : ℝ) - Δ ≤ (a : ℝ) / (q : ℝ) + Δ),
        ← intervalIntegral.integral_of_le (by linarith : -Δ ≤ Δ)]
      have hshift := intervalIntegral.integral_comp_add_left
        (fun α => M_arc_fn W_fn N q (α - (a : ℝ) / (q : ℝ)) * S_phi_fn phi_fn M α * e (-(n : ℝ) * α))
        ((a : ℝ) / (q : ℝ)) (a := -Δ) (b := Δ)
      simpa [add_sub_cancel_left, sub_eq_add_neg] using hshift.symm
    rw [h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hcont_β : Continuous (fun β : ℝ =>
        M_arc_fn W_fn N q β * S_phi_fn phi_fn M ((a : ℝ) / (q : ℝ) + β) *
          e (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β))) :=
      ((M_arc_continuous W_fn N q).mul
        ((S_phi_continuous phi_fn M).comp (continuous_const.add continuous_id))).mul
        (e_continuous.comp (continuous_const.mul (continuous_const.add continuous_id)))
    rw [← intervalIntegral.integral_of_le (by linarith : -Δ ≤ Δ),
      ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
      ← intervalIntegral.integral_of_le (by linarith : (-1 / 2 : ℝ) ≤ -Δ),
      ← intervalIntegral.integral_of_le hΔ_le_half]
    have hs1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_β.intervalIntegrable (μ := volume) (-1 / 2) (-Δ)) (hcont_β.intervalIntegrable (μ := volume) (-Δ) Δ)
    have hs2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_β.intervalIntegrable (μ := volume) (-1 / 2) Δ) (hcont_β.intervalIntegrable (μ := volume) Δ (1 / 2))
    rw [← hs2, ← hs1]; ring
  have hmain_b := major_main_sub_singSeries_le hKφ0 hKφ1 hφbdd hφlip (M := M) (Q := Q) (n := n) hM1
  have htail_b := major_tail_bound hKW2 hW2nd hN20 hM1 hQ1 hM_sq_le_N (n := n) (Δ := Δ) hΔ_eq
  have heq : (repCount N M n : ℂ) -
      (((∑ m ∈ Finset.Icc 1 M, phi_fn ((m : ℝ) / (M : ℝ))) * singSeries Q n : ℝ) : ℂ) -
      E_min_fn N M Q Δ n - E_repl_fn N M Q Δ n =
      ((∑ q ∈ Finset.Icc 1 Q,
          ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) *
            ∑ m ∈ Finset.Icc 1 M, (phi_fn ((m : ℝ) / (M : ℝ)) : ℂ) * ramanujanSum q ((m : ℤ) ^ 2 - (n : ℤ))) -
        (((∑ m ∈ Finset.Icc 1 M, phi_fn ((m : ℝ) / (M : ℝ))) * singSeries Q n : ℝ) : ℂ)) -
      (∑ q ∈ Finset.Icc 1 Q,
        ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          ((∫ β in Set.Ioc (-1 / 2 : ℝ) (-Δ),
              M_arc_fn W_fn N q β * S_phi_fn phi_fn M ((a : ℝ) / (q : ℝ) + β) *
                e (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β))) +
           (∫ β in Set.Ioc Δ (1 / 2 : ℝ),
              M_arc_fn W_fn N q β * S_phi_fn phi_fn M ((a : ℝ) / (q : ℝ) + β) *
                e (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β))))) := by
    rw [hsplit_int, hmaj_eval]; ring
  rw [heq]
  calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
    _ ≤ (Kφ1 + 2 * Kφ0) * (Q : ℝ) ^ 2 + KW2 * (Q : ℝ) ^ 2 := add_le_add hmain_b htail_b
    _ = (Kφ1 + 2 * Kφ0 + KW2) * (Q : ℝ) ^ 2 := by ring


private theorem ppsLogFraction {X U C a b : ℝ} (hX : 0 < X) (hab : a - b = -(1 / 32))
    (h : U ≤ C * X ^ a) : U / X ^ b ≤ C * X ^ (-(1 / 32) : ℝ) := by
  refine (div_le_div_of_nonneg_right h (Real.rpow_nonneg hX.le _)).trans_eq ?_
  rw [mul_div_assoc, ← Real.rpow_sub hX, hab]

private theorem ppsArcPower {X : ℝ} (hX : 0 < X) (hX1 : 1 ≤ X) :
    X * X ^ (-(1 / 32) : ℝ) ≤ X ^ ppsExponent := by
  have hh := Real.rpow_add hX (1 : ℝ) (-(1 / 32) : ℝ)
  norm_num [Real.rpow_one] at hh
  rw [← hh]
  exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num [ppsExponent])

private theorem ppsBlock_count
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ 100 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N →
        (((Finset.Icc (N / 2 + 1) (11 * N / 20)).filter (fun n =>
          ¬∃ p m : ℕ, Nat.Prime p ∧ p + m ^ 2 = n)).card : ℝ) ≤
          C * (N : ℝ) ^ ppsExponent := by
  obtain ⟨C_gal, hC_gal_pos, N_gal, _, hGal⟩ :=
    Conjectures.Goldbach.SingleNGallagherMajorArcGrh hGRH W_fn W_fn_contDiff W_fn_nonneg W_fn_support
  obtain ⟨C_pois, hC_pois_pos, hPois_full⟩ :=
    Conjectures.Goldbach.SingleNSmoothQuadraticPoisson phi_fn phi_fn_contDiff phi_fn_nonneg phi_fn_support
  have hPois : ∀ (M q : ℕ) (a : ℤ) (θ : ℝ), 2 ≤ M → 1 ≤ q → q ≤ M → Int.gcd a q = 1 →
      let β : ℝ := θ - (a : ℝ) / (q : ℝ)
      (|β| ≤ 1 / ((q : ℝ) * (M : ℝ)) →
        ‖S_phi_fn phi_fn M θ‖ ≤
          C_pois * ((M : ℝ) / Real.sqrt ((q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|)) + Real.sqrt (M : ℝ))) :=
    fun M q a θ hM hq hqM hcop => (hPois_full M q a θ hM hq hqM hcop).1
  have hW_supp01 : Function.support W_fn ⊆ Set.Icc (0 : ℝ) 1 := fun x hx =>
    ⟨by linarith [(W_fn_support hx).1], by linarith [(W_fn_support hx).2]⟩
  have hphi_supp01 : Function.support phi_fn ⊆ Set.Icc (0 : ℝ) 1 := fun x hx =>
    ⟨by linarith [(phi_fn_support hx).1], by linarith [(phi_fn_support hx).2]⟩
  obtain ⟨_, _, KW2, _, _, hKW2, _, _, hW2nd⟩ := bump_bounds W_fn_contDiff hW_supp01
  obtain ⟨Kφ0, Kφ1, _, hKφ0, hKφ1, _, hφbdd, hφlip, _⟩ := bump_bounds phi_fn_contDiff hphi_supp01
  obtain ⟨C_ss, N_ss, hC_ss_pos, _, hSS⟩ := ppsSmallSeries_count
  obtain ⟨C_log1, hC_log1_pos, hLog1⟩ := rpow_log_le_rpow_mul 7 (1 / 32 : ℝ) (by norm_num) (by norm_num)
  obtain ⟨C_log2, hC_log2_pos, hLog2⟩ := rpow_log_le_rpow_mul 8 (13 / 32 : ℝ) (by norm_num) (by norm_num)
  obtain ⟨C_log3, hC_log3_pos, hLog3⟩ := rpow_log_le_rpow_mul 3 (1 / 4 : ℝ) (by norm_num) (by norm_num)
  let c0 : ℝ := Real.exp (-19) / 20
  have hc0_pos : 0 < c0 := by positivity
  let K_pt : ℝ := Kφ1 + 2 * Kφ0 + KW2 + 1
  have hK_pt_pos : 0 < K_pt := by positivity
  let N_pt : ℕ := Nat.ceil ((10 * K_pt * C_log3 / c0) ^ 8) + 1
  let N₀ : ℕ := max (max N_gal N_ss) (max (10 ^ 8) N_pt)
  have hN₀_ge : 100 ≤ N₀ := le_trans (by norm_num) ((le_max_left _ _).trans (le_max_right _ _))
  let C_min : ℝ := (16 / c0 ^ 2) * (16 * C_pois ^ 2 * C_log1)
  let C_rep : ℝ := (16 / c0 ^ 2) * (5 * C_gal * C_log2)
  refine ⟨C_ss + C_min + C_rep, N₀, by positivity, hN₀_ge, fun N hN => ?_⟩
  have hN_gal : N_gal ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN_ss : N_ss ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN_big : 10 ^ 8 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_pt : N_pt ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
  let L : ℝ := Real.log (N : ℝ)
  have hL_ge1 : 1 ≤ L := by
    have : Real.exp 1 ≤ (N : ℝ) := by
      have : (10 ^ 8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_big
      linarith [Real.exp_one_lt_d9]
    have h := Real.log_le_log (Real.exp_pos 1) this
    rwa [Real.log_exp] at h
  have hL_pos : 0 < L := by linarith
  let M : ℕ := Nat.sqrt (N / 10)
  let Q : ℕ := Nat.floor ((N : ℝ) ^ (1 / 16 : ℝ))
  let Δ : ℝ := 1 / (8 * (Q : ℝ) * (M : ℝ))
  have hM_sq_le : M ^ 2 ≤ N / 10 := by simpa [sq] using Nat.sqrt_le (N / 10)
  have hM_sq_le_N : M ^ 2 ≤ N := hM_sq_le.trans (Nat.div_le_self N 10)
  have hM_ge40 : 40 ≤ M := by
    have : 40 ^ 2 ≤ N / 10 := by omega
    exact Nat.le_sqrt.mpr this
  have hM_ge_sq : (N : ℝ) / 20 ≤ (M : ℝ) ^ 2 := by
    have hlt : N / 10 < (M + 1) ^ 2 := by simpa [sq, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt (N / 10)
    have h1 : (N : ℝ) / 10 - 1 ≤ ((N / 10 : ℕ) : ℝ) := by
      have : N ≤ 10 * (N / 10) + 9 := by omega
      have : (N : ℝ) ≤ 10 * ((N / 10 : ℕ) : ℝ) + 9 := by exact_mod_cast this
      linarith
    have h2 : ((M + 1 : ℕ) : ℝ) ^ 2 ≤ (3 / 2 : ℝ) * (M : ℝ) ^ 2 := by
      have hM40 : (40 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge40
      push_cast; nlinarith only [hM40]
    have h3 : ((N / 10 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hlt.le
    have hNbig : (10 ^ 8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_big
    nlinarith only [h1, h2, h3, hNbig]
  have hM_ge_quarter_sqrt : Real.sqrt (N : ℝ) / 5 ≤ (M : ℝ) := by
    have hsq : (Real.sqrt (N : ℝ) / 5) ^ 2 ≤ (M : ℝ) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hNpos.le]; linarith
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (Nat.cast_nonneg M)] at h1
  have hN16_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 16 : ℝ) := by
    have h216 : (2 : ℝ) ^ (16 : ℝ) ≤ (N : ℝ) := by
      have hnat : (65536 : ℕ) ≤ N := by omega
      norm_num; exact hnat
    have h := Real.rpow_le_rpow (by positivity) h216 (by norm_num : (0 : ℝ) ≤ 1 / 16)
    rw [← Real.rpow_mul (by norm_num)] at h
    norm_num at h
    exact h
  have hQ_pos : 1 ≤ Q := by have : 2 ≤ Q := Nat.le_floor hN16_ge2; omega
  have hQ_le : (Q : ℝ) ≤ (N : ℝ) ^ (1 / 16 : ℝ) := Nat.floor_le (by positivity)
  have hQ_ge_half : (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 16 : ℝ) ≤ (Q : ℝ) := by
    linarith [Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 16 : ℝ))]
  have hQ_pow4_le : Q ^ 4 ≤ N := by
    have hreal : (Q : ℝ) ^ 4 ≤ (N : ℝ) := by
      calc (Q : ℝ) ^ 4 ≤ ((N : ℝ) ^ (1 / 16 : ℝ)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ_le 4
        _ = (N : ℝ) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]; norm_num
        _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = (N : ℝ) := Real.rpow_one _
    exact_mod_cast hreal
  have h8Q2_le_M : 8 * Q ^ 2 ≤ M := by
    have hreal : (8 * (Q : ℝ) ^ 2) ^ 2 ≤ (M : ℝ) ^ 2 := by
      have hQ4 : (Q : ℝ) ^ 4 ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
        calc (Q : ℝ) ^ 4 ≤ ((N : ℝ) ^ (1 / 16 : ℝ)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ_le 4
          _ = (N : ℝ) ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]; norm_num
      have hN34 : (64 * 20 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
        have h108 : (10 ^ 8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_big
        have h106 : (10 ^ 6 : ℝ) = ((10 ^ 8 : ℝ)) ^ (3 / 4 : ℝ) := by
          rw [show (10 ^ 8 : ℝ) = (10 ^ 2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by positivity)]
          norm_num
        have hle := Real.rpow_le_rpow (by positivity) h108 (by norm_num : (0 : ℝ) ≤ 3 / 4)
        linarith
      have h64 : 64 * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) / 20 := by
        have hmul := mul_le_mul_of_nonneg_left hN34 (Real.rpow_nonneg hNpos.le (1 / 4 : ℝ))
        rw [← Real.rpow_add hNpos] at hmul
        norm_num at hmul
        linarith
      calc (8 * (Q : ℝ) ^ 2) ^ 2 = 64 * (Q : ℝ) ^ 4 := by ring
        _ ≤ 64 * (N : ℝ) ^ (1 / 4 : ℝ) := by linarith
        _ ≤ (N : ℝ) / 20 := h64
        _ ≤ (M : ℝ) ^ 2 := hM_ge_sq
    have h1 := Real.sqrt_le_sqrt hreal
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (Nat.cast_nonneg M)] at h1
    exact_mod_cast h1
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have h2Δ_lt_Q2 : 2 * Δ < 1 / ((Q : ℝ) ^ 2) := by
    dsimp only [Δ]
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    have h8 : (8 : ℝ) * (Q : ℝ) ^ 2 ≤ (M : ℝ) := by exact_mod_cast h8Q2_le_M
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_pos
    nlinarith only [h8, hQ1]
  have h2Δ_lt_Q : 2 * Δ < 1 / (Q : ℝ) :=
    h2Δ_lt_Q2.trans_le (one_div_le_one_div_of_le hQpos
      (by nlinarith only [show (1 : ℝ) ≤ (Q : ℝ) by exact_mod_cast hQ_pos]))
  have hΔ_ge_invN : 1 / (N : ℝ) ≤ Δ := by
    dsimp only [Δ]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h1 : 8 * (Q : ℝ) * (M : ℝ) ≤ (M : ℝ) ^ 2 := by
      have h8 : (8 : ℝ) * (Q : ℝ) ^ 2 ≤ (M : ℝ) := by exact_mod_cast h8Q2_le_M
      have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_pos
      nlinarith only [h8, hQ1, hMpos]
    have h2 : (M : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hM_sq_le_N
    linarith
  have hΔ_le_half : ∀ q : ℕ, 1 ≤ q → q ≤ Q → Δ ≤ 1 / (2 * (q : ℝ)) := by
    intro q hq1 hqQ
    dsimp only [Δ]
    refine one_div_le_one_div_of_le (by exact_mod_cast (show 0 < 2 * q by omega)) ?_
    have hqQ' : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
    have hM40 : (40 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge40
    nlinarith only [hqQ', hM40, hQpos]
  -- Apply L2 bounds for E_min and E_repl
  have hE_min_L2 : ∑ n ∈ Finset.Icc 1 N, ‖E_min_fn N M Q Δ n‖ ^ 2 ≤
      8 * C_pois ^ 2 * ((M : ℝ) ^ 2 / (Q : ℝ)) * (N : ℝ) * L :=
    E_min_L2_bound hC_pois_pos hPois (by omega) hQ_pos h8Q2_le_M rfl
  have hE_repl_L2 : ∑ n ∈ Finset.Icc 1 N, ‖E_repl_fn N M Q Δ n‖ ^ 2 ≤
      C_gal * (Q : ℝ) * (M : ℝ) * (N : ℝ) * L ^ 2 :=
    E_repl_L2_bound hC_gal_pos hGal hN_gal hQ_pos (by omega) hQ_pow4_le rfl
      h2Δ_lt_Q2 h2Δ_lt_Q hΔ_ge_invN hΔ_le_half
  -- Pointwise lower bound on main term vs pointwise errors
  let ΦM : ℝ := ∑ m ∈ Finset.Icc 1 M, phi_fn ((m : ℝ) / (M : ℝ))
  have hΦM_ge : (M : ℝ) / 10 ≤ ΦM := phi_sum_ge_tenth hM_ge40
  have hpt_err_small : (Kφ1 + 2 * Kφ0 + KW2) * (Q : ℝ) ^ 2 ≤ c0 * (M : ℝ) / (2 * L ^ 3) := by
    have hL3 : L ^ 3 ≤ C_log3 * (N : ℝ) ^ (1 / 4 : ℝ) := by
      simpa using hLog3 (N : ℝ) hN2
    have hN_pt_r : (10 * K_pt * C_log3 / c0) ^ 8 ≤ (N : ℝ) := by
      have h1 : (Nat.ceil ((10 * K_pt * C_log3 / c0) ^ 8) : ℝ) ≤ (N : ℝ) := by
        have : Nat.ceil ((10 * K_pt * C_log3 / c0) ^ 8) ≤ N := le_trans (by omega) hN_pt
        exact_mod_cast this
      exact (Nat.le_ceil _).trans h1
    have hN18 : 10 * K_pt * C_log3 / c0 ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) hN_pt_r (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h
      norm_num at h
      exact h
    have hQ2_le : (Q : ℝ) ^ 2 ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
      calc (Q : ℝ) ^ 2 ≤ ((N : ℝ) ^ (1 / 16 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ_le 2
        _ = (N : ℝ) ^ (1 / 8 : ℝ) := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]; norm_num
    have hprod_le : (Kφ1 + 2 * Kφ0 + KW2) * (Q : ℝ) ^ 2 * (2 * L ^ 3) ≤ c0 * (M : ℝ) := by
      have hsqrt_eq : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (N : ℝ)
      have hsplit : (N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) = Real.sqrt (N : ℝ) := by
        rw [hsqrt_eq, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; norm_num
      have h1 : 2 * K_pt * C_log3 ≤ c0 / 5 * (N : ℝ) ^ (1 / 8 : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hN18 hc0_pos.le
        rw [div_mul_cancel₀ _ hc0_pos.ne'] at hmul
        linarith
      calc (Kφ1 + 2 * Kφ0 + KW2) * (Q : ℝ) ^ 2 * (2 * L ^ 3)
          ≤ K_pt * (N : ℝ) ^ (1 / 8 : ℝ) * (2 * (C_log3 * (N : ℝ) ^ (1 / 4 : ℝ))) := by
            refine mul_le_mul (mul_le_mul (by dsimp [K_pt]; linarith) hQ2_le (sq_nonneg _) (by positivity))
              (by linarith) (by positivity) (by positivity)
        _ = (2 * K_pt * C_log3) * ((N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ ≤ (c0 / 5 * (N : ℝ) ^ (1 / 8 : ℝ)) * ((N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = c0 * (Real.sqrt (N : ℝ) / 5) := by
            rw [← hsplit]; ring
        _ ≤ c0 * (M : ℝ) := mul_le_mul_of_nonneg_left hM_ge_quarter_sqrt hc0_pos.le
    exact (le_div_iff₀ (by positivity)).mpr hprod_le
  -- Partition exceptional integers in the block into 3 bad sets
  let E_blk := (Finset.Icc (N / 2 + 1) (11 * N / 20)).filter (fun n =>
    ¬∃ p m : ℕ, Nat.Prime p ∧ p + m ^ 2 = n)
  let B_ss := (Finset.Icc 1 N).filter (fun n => singSeries Q n < Real.exp (-19) / (2 * L ^ 3))
  let B_min := (Finset.Icc 1 N).filter (fun n => c0 * (M : ℝ) / (4 * L ^ 3) ≤ ‖E_min_fn N M Q Δ n‖)
  let B_rep := (Finset.Icc 1 N).filter (fun n => c0 * (M : ℝ) / (4 * L ^ 3) ≤ ‖E_repl_fn N M Q Δ n‖)
  have hΔ_le_half' : Δ ≤ 1 / 2 := (hΔ_le_half 1 le_rfl hQ_pos).trans (by norm_num)
  have hsub_bad : E_blk ⊆ B_ss ∪ (B_min ∪ B_rep) := by
    intro n hn
    have hblk := (Finset.mem_filter.mp hn).1
    have hno := (Finset.mem_filter.mp hn).2
    have hn_Icc : n ∈ Finset.Icc 1 N := by
      rw [Finset.mem_Icc] at hblk ⊢; omega
    by_cases hss_bad : singSeries Q n < Real.exp (-19) / (2 * L ^ 3)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn_Icc, hss_bad⟩)
    · have hss_ge : Real.exp (-19) / (2 * L ^ 3) ≤ singSeries Q n := le_of_not_gt hss_bad
      have hrep0 : repCount N M n = 0 := by
        by_contra hne
        have hnn : 0 ≤ repCount N M n := by
          unfold repCount
          refine Finset.sum_nonneg fun m _ => ?_
          split_ifs
          · refine mul_nonneg (mul_nonneg (W_fn_nonneg _) ?_) (phi_fn_nonneg _)
            unfold θw; split_ifs with hp
            · exact Real.log_nonneg (by exact_mod_cast hp.one_le)
            · exact le_rfl
          · exact le_rfl
        exact hno (exists_prime_plus_square_of_repCount_pos (lt_of_le_of_ne hnn (Ne.symm hne)))
      have hmain_ge : c0 * (M : ℝ) / L ^ 3 ≤ ΦM * singSeries Q n := by
        calc c0 * (M : ℝ) / L ^ 3
            = ((M : ℝ) / 10) * (Real.exp (-19) / (2 * L ^ 3)) := by dsimp only [c0]; ring
          _ ≤ ΦM * singSeries Q n :=
              mul_le_mul hΦM_ge hss_ge (by positivity) (by linarith [hMpos])
      have hdec := repCount_decomp_bound hKφ0 hKφ1 hKW2 hφbdd hφlip hW2nd
        (by omega) (by omega) hQ_pos hM_sq_le rfl h2Δ_lt_Q2 h2Δ_lt_Q hΔ_le_half'
        (Finset.mem_Icc.mp hblk).1 (Finset.mem_Icc.mp hblk).2
      change ‖(repCount N M n : ℂ) - ((ΦM * singSeries Q n : ℝ) : ℂ) -
        E_min_fn N M Q Δ n - E_repl_fn N M Q Δ n‖ ≤ _ at hdec
      rw [hrep0, Complex.ofReal_zero, zero_sub] at hdec
      have htri : ΦM * singSeries Q n - ‖E_min_fn N M Q Δ n‖ - ‖E_repl_fn N M Q Δ n‖ ≤
          ‖-((ΦM * singSeries Q n : ℝ) : ℂ) - E_min_fn N M Q Δ n - E_repl_fn N M Q Δ n‖ := by
        have h1 : ‖((ΦM * singSeries Q n : ℝ) : ℂ)‖ = ΦM * singSeries Q n := by
          rw [Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by linarith [show 0 < c0 * (M : ℝ) / L ^ 3 by positivity])]
        have h2 : ‖((ΦM * singSeries Q n : ℝ) : ℂ)‖ - ‖E_min_fn N M Q Δ n + E_repl_fn N M Q Δ n‖ ≤
            ‖-((ΦM * singSeries Q n : ℝ) : ℂ) - E_min_fn N M Q Δ n - E_repl_fn N M Q Δ n‖ := by
          have heq : -((ΦM * singSeries Q n : ℝ) : ℂ) - E_min_fn N M Q Δ n - E_repl_fn N M Q Δ n =
              -(((ΦM * singSeries Q n : ℝ) : ℂ) + (E_min_fn N M Q Δ n + E_repl_fn N M Q Δ n)) := by ring
          rw [heq, norm_neg]
          have hrev := norm_add_le (((ΦM * singSeries Q n : ℝ) : ℂ) +
            (E_min_fn N M Q Δ n + E_repl_fn N M Q Δ n)) (-(E_min_fn N M Q Δ n + E_repl_fn N M Q Δ n))
          rw [add_neg_cancel_right, norm_neg] at hrev
          linarith
        linarith [norm_add_le (E_min_fn N M Q Δ n) (E_repl_fn N M Q Δ n)]
      have hdiv2 : c0 * (M : ℝ) / (2 * L ^ 3) = (1 / 2 : ℝ) * (c0 * (M : ℝ) / L ^ 3) := by ring
      have hdiv4 : c0 * (M : ℝ) / (4 * L ^ 3) = (1 / 2 : ℝ) * (c0 * (M : ℝ) / (2 * L ^ 3)) := by ring
      have hsum_ge : c0 * (M : ℝ) / (2 * L ^ 3) ≤ ‖E_min_fn N M Q Δ n‖ + ‖E_repl_fn N M Q Δ n‖ := by linarith
      by_cases h1 : c0 * (M : ℝ) / (4 * L ^ 3) ≤ ‖E_min_fn N M Q Δ n‖
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn_Icc, h1⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn_Icc, by linarith⟩))
  -- Bound the 3 bad set cardinalities
  have hB_ss : (B_ss.card : ℝ) ≤ C_ss * (N : ℝ) ^ ppsExponent := hSS N hN_ss
  have hthr_pos : 0 < c0 * (M : ℝ) / (4 * L ^ 3) := by positivity
  have hB_min : (B_min.card : ℝ) ≤ C_min * (N : ℝ) ^ ppsExponent := by
    have hmark : (B_min.card : ℝ) * (c0 * (M : ℝ) / (4 * L ^ 3)) ^ 2 ≤
        8 * C_pois ^ 2 * ((M : ℝ) ^ 2 / (Q : ℝ)) * (N : ℝ) * L := by
      calc (B_min.card : ℝ) * (c0 * (M : ℝ) / (4 * L ^ 3)) ^ 2
          = ∑ _n ∈ B_min, (c0 * (M : ℝ) / (4 * L ^ 3)) ^ 2 := by simp
        _ ≤ ∑ n ∈ B_min, ‖E_min_fn N M Q Δ n‖ ^ 2 :=
            Finset.sum_le_sum fun n hn => pow_le_pow_left₀ hthr_pos.le (Finset.mem_filter.mp hn).2 2
        _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖E_min_fn N M Q Δ n‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
        _ ≤ 8 * C_pois ^ 2 * ((M : ℝ) ^ 2 / (Q : ℝ)) * (N : ℝ) * L := hE_min_L2
    have hQinv : 1 / (Q : ℝ) ≤ 2 / (N : ℝ) ^ (1 / 16 : ℝ) := by
      rw [div_le_div_iff₀ hQpos (Real.rpow_pos_of_pos hNpos _)]
      linarith
    have hstep1 : (B_min.card : ℝ) ≤
        (16 / c0 ^ 2) * (16 * C_pois ^ 2 * (N : ℝ) * (L ^ 7 / (N : ℝ) ^ (1 / 16 : ℝ))) := by
      have hdiv := (le_div_iff₀ (pow_pos hthr_pos 2)).mpr hmark
      calc (B_min.card : ℝ)
          ≤ (8 * C_pois ^ 2 * ((M : ℝ) ^ 2 / (Q : ℝ)) * (N : ℝ) * L) / (c0 * (M : ℝ) / (4 * L ^ 3)) ^ 2 := hdiv
        _ = (16 / c0 ^ 2) * (8 * C_pois ^ 2 * (N : ℝ) * L ^ 7 * (1 / (Q : ℝ))) := by
            field_simp [hc0_pos.ne', hMpos.ne', hL_pos.ne', hQpos.ne']; ring
        _ ≤ (16 / c0 ^ 2) * (8 * C_pois ^ 2 * (N : ℝ) * L ^ 7 * (2 / (N : ℝ) ^ (1 / 16 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQinv (by positivity)) (by positivity)
        _ = (16 / c0 ^ 2) * (16 * C_pois ^ 2 * (N : ℝ) * (L ^ 7 / (N : ℝ) ^ (1 / 16 : ℝ))) := by ring
    have hlog : L ^ 7 ≤ C_log1 * (N : ℝ) ^ (1 / 32 : ℝ) := by
      simpa using hLog1 (N : ℝ) hN2
    have hstep := ppsLogFraction hNpos (by norm_num : (1 / 32 : ℝ) - 1 / 16 = -(1 / 32)) hlog
    calc
      (B_min.card : ℝ) ≤ _ := hstep1
      _ ≤ (16 / c0 ^ 2) * (16 * C_pois ^ 2 * (N : ℝ) * (C_log1 * (N : ℝ) ^ (-(1 / 32) : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep (by positivity)) (by positivity)
      _ = C_min * ((N : ℝ) * (N : ℝ) ^ (-(1 / 32) : ℝ)) := by
        dsimp only [C_min]
        ring
      _ ≤ C_min * (N : ℝ) ^ ppsExponent := mul_le_mul_of_nonneg_left (ppsArcPower hNpos
        (by linarith)) (by positivity)
  have hB_rep : (B_rep.card : ℝ) ≤ C_rep * (N : ℝ) ^ ppsExponent := by
    have hmark : (B_rep.card : ℝ) * (c0 * (M : ℝ) / (4 * L ^ 3)) ^ 2 ≤
        C_gal * (Q : ℝ) * (M : ℝ) * (N : ℝ) * L ^ 2 := by
      calc (B_rep.card : ℝ) * (c0 * (M : ℝ) / (4 * L ^ 3)) ^ 2
          = ∑ _n ∈ B_rep, (c0 * (M : ℝ) / (4 * L ^ 3)) ^ 2 := by simp
        _ ≤ ∑ n ∈ B_rep, ‖E_repl_fn N M Q Δ n‖ ^ 2 :=
            Finset.sum_le_sum fun n hn => pow_le_pow_left₀ hthr_pos.le (Finset.mem_filter.mp hn).2 2
        _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖E_repl_fn N M Q Δ n‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
        _ ≤ C_gal * (Q : ℝ) * (M : ℝ) * (N : ℝ) * L ^ 2 := hE_repl_L2
    have hdiv := (le_div_iff₀ (pow_pos hthr_pos 2)).mpr hmark
    have hQM_div : (Q : ℝ) / (M : ℝ) ≤ 5 / (N : ℝ) ^ (7 / 16 : ℝ) := by
      rw [div_le_div_iff₀ hMpos (Real.rpow_pos_of_pos hNpos _)]
      calc (Q : ℝ) * (N : ℝ) ^ (7 / 16 : ℝ)
          ≤ (N : ℝ) ^ (1 / 16 : ℝ) * (N : ℝ) ^ (7 / 16 : ℝ) :=
            mul_le_mul_of_nonneg_right hQ_le (Real.rpow_nonneg hNpos.le _)
        _ = (N : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
        _ = Real.sqrt (N : ℝ) := (Real.sqrt_eq_rpow _).symm
        _ ≤ 5 * (M : ℝ) := by linarith
    have hlog : L ^ 8 ≤ C_log2 * (N : ℝ) ^ (13 / 32 : ℝ) := by
      simpa using hLog2 (N : ℝ) hN2
    have hstep := ppsLogFraction hNpos (by norm_num : (13 / 32 : ℝ) - 7 / 16 = -(1 / 32)) hlog
    calc
      (B_rep.card : ℝ)
          ≤ (C_gal * (Q : ℝ) * (M : ℝ) * (N : ℝ) * L ^ 2) / (c0 * (M : ℝ) / (4 * L ^ 3)) ^ 2 := hdiv
      _ = (16 / c0 ^ 2) * (C_gal * (N : ℝ) * ((Q : ℝ) / (M : ℝ)) * L ^ 8) := by
        field_simp [hc0_pos.ne', hMpos.ne', hL_pos.ne']; ring
      _ ≤ (16 / c0 ^ 2) * (C_gal * (N : ℝ) * (5 / (N : ℝ) ^ (7 / 16 : ℝ)) * L ^ 8) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hQM_div (by positivity)) (by positivity)) (by positivity)
      _ = (16 / c0 ^ 2) * (5 * C_gal * (N : ℝ) * (L ^ 8 / (N : ℝ) ^ (7 / 16 : ℝ))) := by ring
      _ ≤ (16 / c0 ^ 2) * (5 * C_gal * (N : ℝ) * (C_log2 * (N : ℝ) ^ (-(1 / 32) : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep (by positivity)) (by positivity)
      _ = C_rep * ((N : ℝ) * (N : ℝ) ^ (-(1 / 32) : ℝ)) := by
        dsimp only [C_rep]
        ring
      _ ≤ C_rep * (N : ℝ) ^ ppsExponent := mul_le_mul_of_nonneg_left (ppsArcPower hNpos
        (by linarith)) (by positivity)
  -- Final union bound
  have hcard_union : (E_blk.card : ℝ) ≤ (B_ss.card : ℝ) + (B_min.card : ℝ) + (B_rep.card : ℝ) := by
    have h1 : E_blk.card ≤ (B_ss ∪ (B_min ∪ B_rep)).card := Finset.card_le_card hsub_bad
    have h2 : (B_ss ∪ (B_min ∪ B_rep)).card ≤ B_ss.card + (B_min ∪ B_rep).card := Finset.card_union_le _ _
    have h3 : (B_min ∪ B_rep).card ≤ B_min.card + B_rep.card := Finset.card_union_le _ _
    have hnat : E_blk.card ≤ B_ss.card + B_min.card + B_rep.card := by omega
    exact_mod_cast hnat
  calc (E_blk.card : ℝ)
      ≤ (B_ss.card : ℝ) + (B_min.card : ℝ) + (B_rep.card : ℝ) := hcard_union
    _ ≤ C_ss * (N : ℝ) ^ ppsExponent + C_min * (N : ℝ) ^ ppsExponent + C_rep * (N : ℝ) ^ ppsExponent := by linarith
    _ = (C_ss + C_min + C_rep) * (N : ℝ) ^ ppsExponent := by ring


end Circle

private def ppsBad (n : ℕ) : Prop := ¬∃ p m : ℕ, Nat.Prime p ∧ p + m ^ 2 = n

private theorem ppsGlobal_count :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ,
      (((Icc 1 X).filter ppsBad).card : ℝ) ≤ C * (X : ℝ) ^ ppsExponent := by
  obtain ⟨C₀, N₀, hC₀, _, hblock⟩ := ppsBlock_count LFunction_eq_zero_re
  let Y₀ : ℕ := max 1000 N₀
  have hθp : 0 < ppsExponent := by norm_num [ppsExponent]
  let r : ℝ := (20 / 21 : ℝ) ^ ppsExponent
  let B : ℝ := C₀ * (2 : ℝ) ^ ppsExponent
  have hr1 : r < 1 := by
    exact Real.rpow_lt_one (by norm_num) (by norm_num) hθp
  let C : ℝ := (Y₀ : ℝ) + B / (1 - r)
  have hC0 : 0 < C := by
    have hY : 0 < (Y₀ : ℝ) := by exact_mod_cast (show 0 < Y₀ by omega)
    have hBr : 0 ≤ B / (1 - r) := by positivity
    exact add_pos_of_pos_of_nonneg hY hBr
  have hCY : (Y₀ : ℝ) ≤ C := le_add_of_nonneg_right (by positivity)
  have hCB : B ≤ C * (1 - r) := (div_le_iff₀ (by linarith)).1 (le_add_of_nonneg_left (by positivity))
  refine ⟨C, hC0, ?_⟩
  intro X
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    by_cases hX0 : X = 0
    · subst X
      simp [ppsExponent]
    · have hXpositive : 0 < X := Nat.pos_of_ne_zero hX0
      have hX1 : 1 ≤ (X : ℝ) := by exact_mod_cast hXpositive
      have hXr : 0 ≤ (X : ℝ) := Nat.cast_nonneg _
      by_cases hsmall : X < Y₀
      · have hc : ((Icc 1 X).filter ppsBad).card ≤ X := by
          simpa using card_filter_le (s := Icc 1 X) ppsBad
        calc
          _ ≤ (X : ℝ) := by exact_mod_cast hc
          _ ≤ (Y₀ : ℝ) := by exact_mod_cast hsmall.le
          _ ≤ C := hCY
          _ ≤ _ := le_mul_of_one_le_right hC0.le (Real.one_le_rpow hX1 hθp.le)
      · let Y : ℕ := 20 * X / 21
        let W : ℕ := 20 * X / 11 + 2
        have hXbig : Y₀ ≤ X := le_of_not_gt hsmall
        have hX1000 : 1000 ≤ X := (le_max_left _ _).trans hXbig
        have hYX : Y < X := by dsimp only [Y]; omega
        have hXW : X ≤ W := by dsimp only [W]; omega
        have hWle : W ≤ 2 * X := by dsimp only [W]; omega
        have hNW : N₀ ≤ W := ((le_max_right _ _).trans hXbig).trans hXW
        have hsmallInterval : (Ioc Y X).filter ppsBad ⊆
            (Icc (W / 2 + 1) (11 * W / 20)).filter ppsBad := by
          intro n hn
          obtain ⟨hmem, hbad⟩ := mem_filter.mp hn
          obtain ⟨hn1, hn2⟩ := mem_Ioc.mp hmem
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp only [Y, W] at *; omega,
            by dsimp only [W]; omega⟩, hbad⟩
        have hlast : (((Ioc Y X).filter ppsBad).card : ℝ) ≤ B * (X : ℝ) ^ ppsExponent := by
          calc
            _ ≤ (((Icc (W / 2 + 1) (11 * W / 20)).filter ppsBad).card : ℝ) := by
              exact_mod_cast card_le_card hsmallInterval
            _ ≤ C₀ * (W : ℝ) ^ ppsExponent := by
              have hs : (Icc (W / 2 + 1) (11 * W / 20)).filter ppsBad =
                  (Icc (W / 2 + 1) (11 * W / 20)).filter
                    (fun n => ¬∃ p m : ℕ, Nat.Prime p ∧ p + m ^ 2 = n) := by
                ext n
                simp [ppsBad]
              rw [hs]
              exact hblock W hNW
            _ ≤ C₀ * (2 * (X : ℝ)) ^ ppsExponent := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hWle) hθp.le) hC₀.le
            _ = _ := by
              rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hXr]
              dsimp only [B]
              ring
        have hYcast : (Y : ℝ) ≤ (20 / 21 : ℝ) * (X : ℝ) := by
          have hY' : 21 * Y ≤ 20 * X := by dsimp only [Y]; omega
          have hy : 21 * (Y : ℝ) ≤ 20 * (X : ℝ) := by exact_mod_cast hY'
          linarith only [hy]
        have hfirst : (((Icc 1 Y).filter ppsBad).card : ℝ) ≤ C * r * (X : ℝ) ^ ppsExponent := by
          have h := Real.rpow_le_rpow (Nat.cast_nonneg Y) hYcast hθp.le
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 20 / 21) hXr] at h
          exact (ih Y hYX).trans ((mul_le_mul_of_nonneg_left h hC0.le).trans_eq (by
            dsimp only [r]; ring))
        have hcover : (Icc 1 X).filter ppsBad ⊆
            ((Icc 1 Y).filter ppsBad) ∪ ((Ioc Y X).filter ppsBad) := by
          intro n hn
          obtain ⟨hmem, hbad⟩ := mem_filter.mp hn
          obtain ⟨hn1, hn2⟩ := mem_Icc.mp hmem
          by_cases h : n ≤ Y
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hn1, h⟩, hbad⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨not_le.mp h, hn2⟩, hbad⟩)
        have hc : (((Icc 1 X).filter ppsBad).card : ℝ) ≤
            (((Icc 1 Y).filter ppsBad).card : ℝ) + (((Ioc Y X).filter ppsBad).card : ℝ) := by
          exact_mod_cast (card_le_card hcover).trans (card_union_le _ _)
        calc
          _ ≤ _ := hc.trans (add_le_add hfirst hlast)
          _ ≤ C * r * (X : ℝ) ^ ppsExponent + (C * (1 - r)) * (X : ℝ) ^ ppsExponent :=
            (add_le_add le_rfl (mul_le_mul_of_nonneg_right hCB (by positivity)))
          _ = _ := by ring

end

end PpsPower

theorem Conjectures.Goldbach.AnfHlpowerBrunnerPerelliPintzPowerSaving : (by
  classical
  exact
    ∃ θ C : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < C ∧
      ∀ X : ℕ, 2 ≤ X →
        (((Finset.Icc 1 X).filter (fun n =>
          ¬ ∃ p m : ℕ, p.Prime ∧ n = p + m ^ 2)).card : ℝ) ≤
            C * (X : ℝ) ^ θ) := by
  classical
  obtain ⟨C, hC, hcount⟩ := PpsPower.ppsGlobal_count
  refine ⟨PpsPower.ppsExponent, C, by norm_num [PpsPower.ppsExponent],
    by norm_num [PpsPower.ppsExponent], hC, fun X _ => ?_⟩
  have hs : (Finset.Icc 1 X).filter PpsPower.ppsBad =
      (Finset.Icc 1 X).filter (fun n => ¬∃ p m : ℕ, p.Prime ∧ n = p + m ^ 2) := by
    ext n
    simp [PpsPower.ppsBad, eq_comm]
  rw [← hs]
  exact hcount X
