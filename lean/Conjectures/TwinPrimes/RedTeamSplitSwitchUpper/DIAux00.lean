import Mathlib
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack04
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack05
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack07
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack10
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack38
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack62
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack63
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIBasic00

/-
Adapted for version 4.36 from github.com/Galuisss/erdos-287-lean,
revision 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef.
Copyright the Erdos287 contributors. Apache-2.0, see LICENSE.
Selected declarations, adjusted proofs and imports.
-/

-- Adapted from Erdos287.CuspNormalizer.Matrix
section
namespace Erdos287.CuspNormalizer

open scoped MatrixGroups

namespace Data

variable {u v : ℕ}

end Data

set_option maxHeartbeats 2600000 in
def cuspData (u v : ℕ) (hcoprime : u.Coprime v) : Data u v where
  a := 1
  b := -Nat.gcdB u v
  c := 1
  d := Nat.gcdA u v
  bezout := by
    have h := Nat.gcd_eq_gcd_ab u v
    rw [hcoprime.gcd_eq_one] at h
    simpa using h.symm

end Erdos287.CuspNormalizer
end

-- Adapted from Erdos287.WeightedBV.DivisorMean
section
-- Adapted in turn from goldbach-lean LiLiuPrereqFouvryDivisorMean, Apache-2.0.
namespace Erdos287.WeightedBV

open Finset

set_option maxHeartbeats 2600000 in
def orderedDivisor (k : ℕ) : ArithmeticFunction ℕ := ArithmeticFunction.zeta ^ k

set_option maxHeartbeats 2600000 in
@[simp] theorem orderedDivisor_zero (k : ℕ) : orderedDivisor k 0 = 0 :=
  ArithmeticFunction.map_zero

set_option maxHeartbeats 2600000 in
theorem orderedDivisor_multiplicative (k : ℕ) : (orderedDivisor k).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.pow

set_option maxHeartbeats 2600000 in
@[simp] theorem orderedDivisor_one (k : ℕ) : orderedDivisor k 1 = 1 :=
  (orderedDivisor_multiplicative k).map_one

set_option maxHeartbeats 2600000 in
theorem orderedDivisor_order_one {n : ℕ} (hn : n ≠ 0) : orderedDivisor 1 n = 1 := by
  simp [orderedDivisor, ArithmeticFunction.zeta_apply, hn]

set_option maxHeartbeats 2600000 in
theorem orderedDivisor_succ (k n : ℕ) :
    orderedDivisor (k + 1) n = ∑ d ∈ n.divisors, orderedDivisor k d := by
  exact ArithmeticFunction.coe_mul_zeta_apply (f := orderedDivisor k)

set_option maxHeartbeats 2600000 in
theorem orderedDivisor_two (n : ℕ) : orderedDivisor 2 n = n.divisors.card := by
  rw [show 2 = 1 + 1 from rfl, orderedDivisor_succ]
  trans ∑ _d ∈ n.divisors, 1
  · exact sum_congr rfl (fun d hd => orderedDivisor_order_one (Nat.pos_of_mem_divisors hd).ne')
  · simp

set_option maxHeartbeats 2600000 in
theorem orderedDivisor_prime_pow {p : ℕ} (hp : p.Prime) (k a : ℕ) :
    orderedDivisor k (p ^ a) = k.multichoose a := by
  induction k generalizing a with
  | zero =>
    cases a with
    | zero => simp
    | succ a =>
      simp [orderedDivisor, hp.ne_one]
  | succ k ih =>
    rw [orderedDivisor_succ, Nat.sum_divisors_prime_pow hp]
    simp_rw [ih]
    rw [Nat.sum_range_multichoose, Nat.multichoose_eq]
    rw [show k + 1 + a - 1 = a + k by omega]
    exact Nat.choose_symm_of_eq_add (by omega)

set_option maxHeartbeats 2600000 in
private theorem multichoose_step (k a : ℕ) :
    k.multichoose (a + 1) * (a + 1) = k.multichoose a * (k + a) := by
  cases k with
  | zero => cases a <;> simp
  | succ k =>
    simp only [Nat.multichoose_eq]
    rw [show k + 1 + (a + 1) - 1 = k + a + 1 by omega,
      show k + 1 + a - 1 = k + a by omega,
      show k + 1 + a = k + a + 1 by omega]
    exact (Nat.add_one_mul_choose_eq (k + a) a).symm.trans (Nat.mul_comm _ _)

set_option maxHeartbeats 2600000 in
private theorem multichoose_mul_le (k l a : ℕ) :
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
      have hstep := multichoose_step (k + 1) a
      have hstep' := multichoose_step (l + 1) a
      have hstep'' := multichoose_step ((k + 1) * (l + 1)) a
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

set_option maxHeartbeats 2600000 in
theorem orderedDivisor_mul_le (k l n : ℕ) :
    orderedDivisor k n * orderedDivisor l n ≤ orderedDivisor (k * l) n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  rw [(orderedDivisor_multiplicative k).multiplicative_factorization _ hn,
    (orderedDivisor_multiplicative l).multiplicative_factorization _ hn,
    (orderedDivisor_multiplicative (k * l)).multiplicative_factorization _ hn]
  simp only [Finsupp.prod, Nat.support_factorization]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  intro p hp
  simp only [orderedDivisor_prime_pow (Nat.prime_of_mem_primeFactors hp)]
  exact multichoose_mul_le _ _ _

set_option maxHeartbeats 2600000 in
theorem orderedDivisor_pow_le (k r : ℕ) {n : ℕ} (hn : n ≠ 0) :
    orderedDivisor k n ^ r ≤ orderedDivisor (k ^ r) n := by
  induction r with
  | zero => simp [orderedDivisor_order_one hn]
  | succ r ih =>
    calc
      _ = orderedDivisor k n ^ r * orderedDivisor k n := pow_succ _ _
      _ ≤ orderedDivisor (k ^ r) n * orderedDivisor k n := Nat.mul_le_mul_right _ ih
      _ ≤ orderedDivisor (k ^ r * k) n := orderedDivisor_mul_le _ _ _
      _ = _ := by rw [pow_succ]

set_option maxHeartbeats 2600000 in
private noncomputable def reciprocalSum (N : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 N, (d : ℝ)⁻¹

set_option maxHeartbeats 2600000 in
private theorem reciprocalSum_nonneg (N : ℕ) : 0 ≤ reciprocalSum N :=
  Finset.sum_nonneg (fun _ _ => by positivity)

set_option maxHeartbeats 2600000 in
private noncomputable def reciprocalTau (k : ℕ) : ArithmeticFunction ℝ where
  toFun n := (orderedDivisor k n : ℝ) / n
  map_zero' := by simp

set_option maxHeartbeats 2600000 in
private theorem reciprocalTau_succ (k : ℕ) :
    reciprocalTau (k + 1) = reciprocalTau k * reciprocalTau 1 := by
  ext n
  change (orderedDivisor (k + 1) n : ℝ) / n = _
  rw [show orderedDivisor (k + 1) = orderedDivisor k * orderedDivisor 1 by
    change ArithmeticFunction.zeta ^ (k + 1) =
      ArithmeticFunction.zeta ^ k * ArithmeticFunction.zeta ^ 1
    rw [pow_one, pow_succ]]
  rw [ArithmeticFunction.mul_apply, Nat.cast_sum, sum_div, ArithmeticFunction.mul_apply]
  apply sum_congr rfl
  intro d hd
  have heq : (n : ℝ) = (d.1 : ℝ) * d.2 := by
    exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hd).1.symm
  change ((orderedDivisor k d.1 * orderedDivisor 1 d.2 : ℕ) : ℝ) / n =
    ((orderedDivisor k d.1 : ℝ) / d.1) * ((orderedDivisor 1 d.2 : ℝ) / d.2)
  rw [heq, Nat.cast_mul, div_mul_div_comm]

set_option maxHeartbeats 2600000 in
private theorem sum_reciprocalTau_le (k N : ℕ) :
    (∑ n ∈ Ioc 0 N, reciprocalTau k n) ≤ reciprocalSum N ^ k := by
  induction k with
  | zero =>
    simp only [reciprocalTau, orderedDivisor, pow_zero, ArithmeticFunction.one_apply]
    simp [ite_div]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [reciprocalTau_succ, ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter]
    calc
      _ ≤ ∑ d ∈ Ioc 0 N ×ˢ Ioc 0 N, reciprocalTau k d.1 * reciprocalTau 1 d.2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun d _ _ => by
            change 0 ≤ ((orderedDivisor k d.1 : ℝ) / d.1) *
              ((orderedDivisor 1 d.2 : ℝ) / d.2)
            positivity)
      _ = (∑ d ∈ Ioc 0 N, reciprocalTau k d) * reciprocalSum N := by
        rw [sum_product, reciprocalSum, sum_mul_sum]
        apply sum_congr rfl
        intro d _
        apply sum_congr rfl
        intro e he
        change _ * ((orderedDivisor 1 e : ℝ) / e) = _ * (e : ℝ)⁻¹
        rw [orderedDivisor_order_one (mem_Ioc.mp he).1.ne', Nat.cast_one, one_div]
      _ ≤ reciprocalSum N ^ (k + 1) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right ih (reciprocalSum_nonneg _)

set_option maxHeartbeats 2600000 in
theorem sum_orderedDivisor_div_le_real (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (orderedDivisor k n : ℝ) / n) ≤ (1 + Real.log x) ^ k := by
  have heq : reciprocalSum ⌊x⌋₊ = (harmonic ⌊x⌋₊ : ℝ) := by
    have hI : Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ := by
      ext; simp only [mem_Ioc, mem_Icc]; omega
    simp [reciprocalSum, harmonic_eq_sum_Icc, hI]
  exact (sum_reciprocalTau_le k ⌊x⌋₊).trans
    (pow_le_pow_left₀ (reciprocalSum_nonneg _)
      (heq ▸ harmonic_floor_le_one_add_log x hx) _)

set_option maxHeartbeats 2600000 in
theorem divisor_pow_le_ordered (r : ℕ) {n : ℕ} (hn : 0 < n) :
    n.divisors.card ^ r ≤ orderedDivisor (2 ^ r) n := by
  rw [← orderedDivisor_two n]
  exact orderedDivisor_pow_le 2 r hn.ne'

end Erdos287.WeightedBV
end

-- Adapted from Erdos287.CommonScale
section
namespace Erdos287

set_option maxHeartbeats 2600000 in
theorem log_two_add_le_small_rpow {v : ℝ} (hv : 1 ≤ v) :
    Real.log (2 + v) ≤ 3000000 * v ^ (1 / 1000000 : ℝ) := by
  have hvpos : 0 < v := by linarith
  have hP : 1 ≤ v ^ (1 / 1000000 : ℝ) := Real.one_le_rpow hv (by norm_num)
  have hlogv := Real.log_le_rpow_div hvpos.le (by norm_num : (0 : ℝ) < 1 / 1000000)
  have hlog3 : Real.log 3 ≤ 2 := by
    simpa only [show (3 : ℝ) - 1 = 2 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
  have hlog := Real.log_le_log (by linarith : (0 : ℝ) < 2 + v)
    (show 2 + v ≤ 3 * v by linarith)
  rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hvpos.ne'] at hlog
  norm_num only [div_div, div_one, one_div, inv_inv] at hlogv
  linarith

set_option maxHeartbeats 2600000 in
private theorem common_scale_constant_bound (k : ℕ) (hk : 26 ≤ k) :
    (3000000 : ℝ) ≤ (2 : ℝ) ^ (3 * k ^ 6) := by
  have hk6 : 8 ≤ k ^ 6 := by
    calc
      8 ≤ 2 ^ 6 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_left (by omega) 6
  calc
    (3000000 : ℝ) ≤ 2 ^ 24 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

set_option maxHeartbeats 2600000 in
theorem common_scale_exponent_budget (k : ℕ) (hk : 26 ≤ k) :
    1000000 * (k ^ 8 + 3 * k ^ 6 + 6) ≤ 999 * (1024 * k ^ 8 - 3) := by
  have hk2 : 400 ≤ k ^ 2 := by
    calc
      400 ≤ 26 ^ 2 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_left hk 2
  have hk6 : 1 ≤ k ^ 6 := Nat.succ_le_of_lt (pow_pos (show 0 < k by omega) 6)
  have hk8 : 400 * k ^ 6 ≤ k ^ 8 := by
    calc
      400 * k ^ 6 ≤ k ^ 2 * k ^ 6 := Nat.mul_le_mul_right _ hk2
      _ = k ^ 8 := by rw [← pow_add]
  have hbudget (q r : ℕ) (hqr : 400 * r ≤ q) (hr : 1 ≤ r) :
      1000000 * (q + 3 * r + 6) ≤ 999 * (1024 * q - 3) := by omega
  exact hbudget _ _ hk8 hk6

set_option maxHeartbeats 2600000 in
private theorem dyadic_le_rpow_of_exponent_budget {e f : ℕ} {v : ℝ}
    (he : 1000000 * e ≤ 999 * f) (hv : (2 : ℝ) ^ f ≤ v) :
    (2 : ℝ) ^ e ≤ v ^ (999 / 1000000 : ℝ) := by
  have hvpos : 0 < v := (pow_pos (by norm_num : (0 : ℝ) < 2) f).trans_le hv
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ f) hv
  rw [Real.log_pow] at hlog
  have he' : (1000000 : ℝ) * e ≤ 999 * f := by exact_mod_cast he
  have hmul := mul_le_mul_of_nonneg_right he' (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  apply Real.le_rpow_of_log_le hvpos
  rw [Real.log_pow]
  nlinarith only [hlog, hmul]

set_option maxHeartbeats 2600000 in
theorem common_scale_bound_of_dyadic_lower (k : ℕ) (hk : 26 ≤ k) {v C : ℝ}
    (hv : (2 : ℝ) ^ (1024 * k ^ 8 - 3) ≤ v)
    (hC : C ≤ (2 : ℝ) ^ (3 * k ^ 6)) :
    (2 : ℝ) ^ (k ^ 8 + 4) * (C + Real.log (2 + v)) ≤ v ^ (1 / 1000 : ℝ) := by
  have hvone : 1 ≤ v := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hv
  have hvpos : 0 < v := by linarith
  have hP : 1 ≤ v ^ (1 / 1000000 : ℝ) := Real.one_le_rpow hvone (by norm_num)
  have hPnonneg : 0 ≤ v ^ (1 / 1000000 : ℝ) := hP.trans' (by norm_num)
  have hB := common_scale_constant_bound k hk
  have hlog := log_two_add_le_small_rpow hvone
  have hbracket : C + Real.log (2 + v) ≤
      (2 : ℝ) ^ (3 * k ^ 6 + 2) * v ^ (1 / 1000000 : ℝ) := by
    rw [pow_add, show (2 : ℝ) ^ 2 = 4 by norm_num]
    have hlogB := (mul_le_mul_of_nonneg_right hB hPnonneg).trans' hlog
    have hCB : C ≤ (2 : ℝ) ^ (3 * k ^ 6) * v ^ (1 / 1000000 : ℝ) := by
      exact hC.trans (le_mul_of_one_le_right (by positivity) hP)
    have hprod : 0 ≤ (2 : ℝ) ^ (3 * k ^ 6) * v ^ (1 / 1000000 : ℝ) := by positivity
    nlinarith only [hlogB, hCB, hprod]
  have hdyadic := dyadic_le_rpow_of_exponent_budget (common_scale_exponent_budget k hk) hv
  calc
    (2 : ℝ) ^ (k ^ 8 + 4) * (C + Real.log (2 + v)) ≤
        (2 : ℝ) ^ (k ^ 8 + 4) *
          ((2 : ℝ) ^ (3 * k ^ 6 + 2) * v ^ (1 / 1000000 : ℝ)) :=
      mul_le_mul_of_nonneg_left hbracket (by positivity)
    _ = (2 : ℝ) ^ (k ^ 8 + 3 * k ^ 6 + 6) * v ^ (1 / 1000000 : ℝ) := by
      rw [← mul_assoc, ← pow_add]
      congr 2
      omega
    _ ≤ v ^ (999 / 1000000 : ℝ) * v ^ (1 / 1000000 : ℝ) :=
      mul_le_mul_of_nonneg_right hdyadic hPnonneg
    _ = v ^ (1 / 1000 : ℝ) := by
      rw [← Real.rpow_add hvpos]
      norm_num

set_option maxHeartbeats 2600000 in
theorem common_scale_bound {t C : ℝ} (ht : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ t)
    (hC : C ≤ (2 : ℝ) ^ (3 * sieveDimension ^ 6)) :
    (2 : ℝ) ^ (sieveDimension ^ 8 + 4) * (C + Real.log (2 + Real.log t)) ≤
      (Real.log t) ^ (1 / 1000 : ℝ) := by
  apply common_scale_bound_of_dyadic_lower sieveDimension sieveDimension_ge_26 _ hC
  apply two_pow_le_log_of_M26_quarter_le _ ht
  have := threshold_exponent_ge_1024
  omega

end Erdos287
end

-- Adapted from Erdos287.DivisorPointwise
section
namespace Erdos287

noncomputable section

open Finset

set_option maxHeartbeats 2600000 in
theorem divisor_power_pointwise (r : ℕ) {n : ℕ} (hn : 0 < n) :
    (n.divisors.card : ℝ) ^ r ≤ (n : ℝ) * (1 + Real.log (n : ℝ)) ^ (2 ^ r) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmean := WeightedBV.sum_orderedDivisor_div_le_real (2 ^ r) hn1
  have hmem : n ∈ Ioc 0 ⌊(n : ℝ)⌋₊ := by simp [hn]
  have hsingle : (WeightedBV.orderedDivisor (2 ^ r) n : ℝ) / n ≤
      ∑ a ∈ Ioc 0 ⌊(n : ℝ)⌋₊, (WeightedBV.orderedDivisor (2 ^ r) a : ℝ) / a :=
    single_le_sum (f := fun a : ℕ => (WeightedBV.orderedDivisor (2 ^ r) a : ℝ) / a)
      (fun a ha => by positivity) hmem
  have hpow : (n.divisors.card : ℝ) ^ r ≤ WeightedBV.orderedDivisor (2 ^ r) n := by
    exact_mod_cast WeightedBV.divisor_pow_le_ordered r hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  exact hpow.trans ((div_le_iff₀ hn0).mp (hsingle.trans hmean) |>.trans_eq (mul_comm _ _))

set_option maxHeartbeats 2600000 in
theorem divisor_log_moment_loss_M26 {X : ℝ} (hX : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ X)
    {n r : ℕ} (hn : 0 < n) (hnX : (n : ℝ) ≤ X ^ 3) (hr : r ≤ sieveDimension ^ 8) :
    (2 : ℝ) ^ r * Real.log (1 + Real.log (n : ℝ)) ≤ Real.log X := by
  let v := Real.log X
  have hv : 1 ≤ v := one_le_log_of_M26_quarter_le hX
  have hX0 := pos_of_M26_quarter_le hX
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn0 := Real.log_nonneg hn1
  have hlogn : Real.log (n : ℝ) ≤ 3 * v := by
    have h := Real.log_le_log hn0 hnX
    rw [Real.log_pow] at h
    simpa only [Nat.cast_ofNat] using h
  have hbase : 0 < 1 + Real.log (n : ℝ) := by linarith
  have hpoly : 1 + Real.log (n : ℝ) ≤ (2 + v) ^ 2 := by nlinarith only [hlogn, hv, sq_nonneg v]
  have hlog : Real.log (1 + Real.log (n : ℝ)) ≤ 2 * Real.log (2 + v) := by
    have h := Real.log_le_log hbase hpoly
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hlog0 : 0 ≤ Real.log (1 + Real.log (n : ℝ)) := Real.log_nonneg (by linarith)
  have hK : (2 : ℝ) ^ r ≤ 2 ^ (sieveDimension ^ 8 + 3) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hmul := mul_le_mul hK hlog hlog0 (by positivity : (0 : ℝ) ≤ 2 ^ (sieveDimension ^ 8 + 3))
  have hcommon := common_scale_bound hX (C := 0) (by positivity)
  simp only [zero_add] at hcommon
  have heq : (2 : ℝ) ^ (sieveDimension ^ 8 + 3) * (2 * Real.log (2 + v)) =
      2 ^ (sieveDimension ^ 8 + 4) * Real.log (2 + v) := by
    rw [show sieveDimension ^ 8 + 4 = (sieveDimension ^ 8 + 3) + 1 by omega, pow_succ]
    ring
  rw [heq] at hmul
  exact (hmul.trans hcommon).trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hv (by norm_num : (1 / 1000 : ℝ) ≤ 1))

set_option maxHeartbeats 2600000 in
theorem divisor_card_le_scale_rpow_M26 {X : ℝ} (hX : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ X)
    {n : ℕ} (hn : 0 < n) (hnX : (n : ℝ) ≤ X ^ 3) {r : ℕ}
    (hr0 : 0 < r) (hr : r ≤ sieveDimension ^ 8) :
    (n.divisors.card : ℝ) ≤ X ^ (4 / (r : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hτ : 0 < n.divisors.card := card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩
  have hτR : (0 : ℝ) < n.divisors.card := by exact_mod_cast hτ
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr0
  have hbase0 : 0 < 1 + Real.log (n : ℝ) := by
    have hnonneg := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)
    linarith
  have hlog := Real.log_le_log (pow_pos hτR r) (divisor_power_pointwise r hn)
  rw [Real.log_mul hn0.ne' (pow_ne_zero _ hbase0.ne'), Real.log_pow, Real.log_pow] at hlog
  have hlogn := Real.log_le_log hn0 hnX
  rw [Real.log_pow] at hlogn
  have hloss := divisor_log_moment_loss_M26 hX hn hnX hr
  have hcast : ((2 ^ r : ℕ) : ℝ) = (2 : ℝ) ^ r := by rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [hcast] at hlog
  apply Real.le_rpow_of_log_le (pos_of_M26_quarter_le hX)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hrR).mpr
  have hh : (r : ℝ) * Real.log (n.divisors.card : ℝ) ≤ 4 * Real.log X := by
    norm_num only [Nat.cast_ofNat] at hlogn
    linarith only [hlog, hlogn, hloss]
  simpa only [div_mul_eq_mul_div, mul_comm] using hh

end

end Erdos287
end

-- Adapted from Erdos287.DivisorPointwise.Powers
section
namespace Erdos287

noncomputable section

set_option maxHeartbeats 2600000 in
theorem divisor_pow_le_tiny_rpow_of_budget_M26 {X : ℝ}
    (hX : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ X) {n : ℕ} (hn : 0 < n)
    (hnX : (n : ℝ) ≤ X ^ 3) {J : ℕ} (hbudget : 4 * J * 10 ^ 18 ≤ sieveDimension ^ 8) :
    (n.divisors.card : ℝ) ^ J ≤ X ^ (1 / (10 : ℝ) ^ 18) := by
  by_cases hJ : J = 0
  · subst J
    exact (show 1 ≤ X ^ (1 / (10 : ℝ) ^ 18) from Real.one_le_rpow
      ((one_le_log_of_M26_quarter_le hX).trans (Real.log_le_self (pos_of_M26_quarter_le hX).le))
      (by positivity))
  · let r := 4 * J * 10 ^ 18
    have hr0 : 0 < r := by dsimp [r]; positivity
    have hcard := divisor_card_le_scale_rpow_M26 hX hn hnX hr0 hbudget
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg n.divisors.card) hcard J
    have hJ0 : (J : ℝ) ≠ 0 := by exact_mod_cast hJ
    have heq : (4 / (r : ℝ)) * (J : ℝ) = 1 / (10 : ℝ) ^ 18 := by
      dsimp [r]
      push_cast
      field_simp
      ring
    rw [← Real.rpow_mul_natCast (pos_of_M26_quarter_le hX).le, heq] at hp
    exact hp

set_option maxHeartbeats 2600000 in
theorem divisor_pow_le_tiny_rpow_M26 {X : ℝ} (hX : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ X)
    {n : ℕ} (hn : 0 < n) (hnX : (n : ℝ) ≤ X ^ 3) {J : ℕ} (hJ : J ≤ sieveDimension) :
    (n.divisors.card : ℝ) ^ J ≤ X ^ (1 / (10 : ℝ) ^ 18) := by
  apply divisor_pow_le_tiny_rpow_of_budget_M26 hX hn hnX
  have hk : 1000 ≤ sieveDimension := by
    have hgeneric (e : ℕ) (he : 10 ≤ e) : 1000 ≤ 26 * 2 ^ e :=
      (by norm_num : 1000 ≤ 26 * (2 : ℕ) ^ 10).trans
        (Nat.mul_le_mul_left 26 (Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) he))
    unfold sieveDimension
    exact hgeneric 16000000 (by decide)
  have hseven : 4 * 10 ^ 18 ≤ sieveDimension ^ 7 :=
    (by norm_num : 4 * 10 ^ 18 ≤ (1000 : ℕ) ^ 7).trans (Nat.pow_le_pow_left hk 7)
  calc
    4 * J * 10 ^ 18 = J * (4 * 10 ^ 18) := by ring
    _ ≤ sieveDimension * sieveDimension ^ 7 := Nat.mul_le_mul hJ hseven
    _ = _ := by rw [← pow_succ']

end

end Erdos287
end

-- Adapted from Erdos287.ClassicalDI.Tests.Density
section
namespace Erdos287.ClassicalDI.Tests

noncomputable section

open MeasureTheory Set KernelIntegrals

open scoped ContDiff Convolution

set_option maxHeartbeats 2600000 in
def uniformWidth : ℝ := 1 / 50

set_option maxHeartbeats 2600000 in
def seed (x : ℝ) : ℝ := 50 * BesselOrder.logDensity (50 * x + 1 / 2)

set_option maxHeartbeats 2600000 in
theorem uniformWidth_pos : 0 < uniformWidth := by norm_num [uniformWidth]

set_option maxHeartbeats 2600000 in
theorem seed_contDiff : ContDiff ℝ ∞ seed :=
  contDiff_const.mul (BesselOrder.logDensity_contDiff.comp
    ((contDiff_const.mul contDiff_id).add contDiff_const))

set_option maxHeartbeats 2600000 in
theorem seed_nonneg (x : ℝ) : 0 ≤ seed x :=
  mul_nonneg (by norm_num) (BesselOrder.logDensity_nonneg _)

set_option maxHeartbeats 2600000 in
theorem seed_support : Function.support seed ⊆ Icc (-(1 / 100 : ℝ)) (1 / 100) := by
  intro x hx
  have h : BesselOrder.logDensity (50 * x + 1 / 2) ≠ 0 := by
    intro hz
    apply hx
    change 50 * BesselOrder.logDensity (50 * x + 1 / 2) = 0
    rw [hz, mul_zero]
  obtain ⟨hlo, hhi⟩ := BesselOrder.support_logDensity h
  constructor <;> linarith

set_option maxHeartbeats 2600000 in
theorem seed_hasCompactSupport : HasCompactSupport seed :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc seed_support

set_option maxHeartbeats 2600000 in
theorem seed_integrable : Integrable seed :=
  seed_contDiff.continuous.integrable_of_hasCompactSupport seed_hasCompactSupport

set_option maxHeartbeats 2600000 in
theorem integral_seed : (∫ x : ℝ, seed x) = 1 := by
  unfold seed
  rw [integral_const_mul]
  have h := Measure.integral_comp_mul_left
    (fun x : ℝ => BesselOrder.logDensity (x + 1 / 2)) (50 : ℝ)
  rw [h, integral_add_right_eq_self, BesselOrder.integral_logDensity]
  norm_num

set_option maxHeartbeats 2600000 in
def uniformDensity (a t : ℝ) : ℝ := (Ioc (0 : ℝ) a).indicator (fun _ => a⁻¹) t

set_option maxHeartbeats 2600000 in
theorem uniformDensity_integrable {a : ℝ} (ha : 0 < a) : Integrable (uniformDensity a) := by
  apply IntegrableOn.integrable_indicator
  · exact integrableOn_const (by simp)
  · exact measurableSet_Ioc

set_option maxHeartbeats 2600000 in
theorem integral_uniformDensity {a : ℝ} (ha : 0 < a) :
    (∫ t : ℝ, uniformDensity a t) = 1 := by
  change (∫ t : ℝ, (Ioc (0 : ℝ) a).indicator (fun _ => a⁻¹) t) = 1
  rw [integral_indicator measurableSet_Ioc]
  simp [Real.volume_Ioc, ha.le, ha.ne', Measure.real]

set_option maxHeartbeats 2600000 in
theorem uniformAverage_eq_convolution {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) :
    uniformAverage a f = uniformDensity a ⋆[ContinuousLinearMap.mul ℝ ℝ] f := by
  funext x
  rw [uniformAverage_fixed_interval, convolution_mul]
  have he : (fun t : ℝ => uniformDensity a t * f (x - t)) =
      (Ioc (0 : ℝ) a).indicator (fun t => a⁻¹ * f (x - t)) := by
    funext t
    by_cases ht : t ∈ Ioc (0 : ℝ) a <;> simp [uniformDensity, ht]
  rw [he, integral_indicator measurableSet_Ioc, integral_const_mul,
    ← intervalIntegral.integral_of_le ha.le]
  ring

set_option maxHeartbeats 2600000 in
theorem uniformAverage_integrable {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : Integrable f) : Integrable (uniformAverage a f) := by
  rw [uniformAverage_eq_convolution ha]
  exact (uniformDensity_integrable ha).integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hf

set_option maxHeartbeats 2600000 in
theorem integral_uniformAverage {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : Integrable f) : (∫ x, uniformAverage a f x) = ∫ x, f x := by
  rw [uniformAverage_eq_convolution ha,
    integral_convolution (ContinuousLinearMap.mul ℝ ℝ) (uniformDensity_integrable ha) hf,
    integral_uniformDensity ha, ContinuousLinearMap.mul_apply', one_mul]

set_option maxHeartbeats 2600000 in
theorem averageIterate_integrable {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : Integrable f) (n : ℕ) : Integrable (averageIterate a f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact uniformAverage_integrable ha ih

set_option maxHeartbeats 2600000 in
theorem integral_averageIterate {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : Integrable f) (n : ℕ) : (∫ x, averageIterate a f n x) = ∫ x, f x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (integral_uniformAverage ha (averageIterate_integrable ha hf n)).trans ih

set_option maxHeartbeats 2600000 in
theorem uniformAverage_nonneg {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : ∀ x, 0 ≤ f x) (x : ℝ) : 0 ≤ uniformAverage a f x := by
  exact div_nonneg (intervalIntegral.integral_nonneg (by linarith) (fun t _ => hf t)) ha.le

set_option maxHeartbeats 2600000 in
theorem averageIterate_nonneg {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : ∀ x, 0 ≤ f x) (n : ℕ) (x : ℝ) : 0 ≤ averageIterate a f n x := by
  induction n generalizing x with
  | zero => exact hf x
  | succ n ih => exact uniformAverage_nonneg ha ih x

set_option maxHeartbeats 2600000 in
theorem uniformAverage_support {a l u : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : Function.support f ⊆ Icc l u) :
    Function.support (uniformAverage a f) ⊆ Icc l (u + a) := by
  intro x hx
  have hzero (h : x < l ∨ u + a < x) : uniformAverage a f x = 0 := by
    unfold uniformAverage
    have he : (∫ t in x - a..x, f t) = ∫ _t in x - a..x, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by linarith : x - a ≤ x)] at ht
      by_contra hn
      have hs := hf hn
      rcases h with h | h <;> linarith [hs.1, hs.2, ht.1, ht.2]
    rw [he]
    simp
  constructor
  · by_contra h
    exact hx (hzero (Or.inl (lt_of_not_ge h)))
  · by_contra h
    exact hx (hzero (Or.inr (lt_of_not_ge h)))

set_option maxHeartbeats 2600000 in
theorem averageIterate_support {a l u : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : Function.support f ⊆ Icc l u) (n : ℕ) :
    Function.support (averageIterate a f n) ⊆ Icc l (u + n * a) := by
  induction n with
  | zero => simpa only [averageIterate, Nat.cast_zero, zero_mul, add_zero] using hf
  | succ n ih =>
    have h := uniformAverage_support ha ih
    intro x hx
    have hs := h hx
    refine ⟨hs.1, ?_⟩
    push_cast
    linarith [hs.2]

set_option maxHeartbeats 2600000 in
theorem uniformAverage_le_mass {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : Integrable f) (hn : ∀ x, 0 ≤ f x) (x : ℝ) :
    uniformAverage a f x ≤ (∫ t, f t) / a := by
  unfold uniformAverage
  apply div_le_div_of_nonneg_right _ ha.le
  rw [intervalIntegral.integral_of_le (by linarith : x - a ≤ x)]
  exact setIntegral_le_integral hf (Filter.Eventually.of_forall hn)

set_option maxHeartbeats 2600000 in
def density (x : ℝ) : ℝ := averageIterate uniformWidth seed 16 (x + 4 / 25)

set_option maxHeartbeats 2600000 in
theorem density_contDiff : ContDiff ℝ ∞ density :=
  (averageIterate_contDiff seed_contDiff uniformWidth 16).comp (contDiff_id.add contDiff_const)

set_option maxHeartbeats 2600000 in
theorem density_nonneg (x : ℝ) : 0 ≤ density x :=
  averageIterate_nonneg uniformWidth_pos seed_nonneg _ _

set_option maxHeartbeats 2600000 in
theorem density_support : Function.support density ⊆ Icc (-(17 / 100 : ℝ)) (17 / 100) := by
  intro x hx
  obtain ⟨hl, hu⟩ := averageIterate_support uniformWidth_pos seed_support 16 hx
  norm_num [uniformWidth] at hl hu
  constructor <;> linarith

set_option maxHeartbeats 2600000 in
theorem density_hasCompactSupport : HasCompactSupport density :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc density_support

set_option maxHeartbeats 2600000 in
theorem density_integrable : Integrable density :=
  density_contDiff.continuous.integrable_of_hasCompactSupport density_hasCompactSupport

set_option maxHeartbeats 2600000 in
theorem integral_density : (∫ x : ℝ, density x) = 1 := by
  unfold density
  rw [integral_add_right_eq_self, integral_averageIterate uniformWidth_pos seed_integrable,
    integral_seed]

end

end Erdos287.ClassicalDI.Tests
end

-- Adapted from Erdos287.SpectralResolution.ComplexQuadratic
section
namespace Erdos287.SpectralResolution

open MeasureTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

set_option maxHeartbeats 2600000 in
lemma complexContinuousCalculus_re_inner (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : C(spectrum ℝ R, ℂ)) (u : H) :
    (inner ℂ u (complexContinuousCalculus R hR f u)).re = ∫ r, (f r).re ∂scalarMeasure R hR u := by
  have him := (real_cfcHom_isSelfAdjoint R hR (continuousImaginaryPart f)).isSymmetric.im_inner_self_apply u
  have hre := integral_scalarMeasure R hR u (continuousRealPart f)
  simp only [complexContinuousCalculus, add_apply, smul_apply, inner_add_right, inner_smul_right,
    Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, him, sub_zero]
  have himRight : (inner ℂ u (cfcHom hR (continuousImaginaryPart f) u)).im = 0 := him
  rw [himRight, sub_self, add_zero]
  exact hre.symm

end Erdos287.SpectralResolution
end

-- Adapted from Erdos287.BesselTransform.MellinTwist
section
namespace Erdos287.BesselTransform

noncomputable section

open MeasureTheory Set

open scoped ContDiff Topology

set_option maxHeartbeats 2600000 in
lemma LogTest.integral_iteratedDeriv_norm_le_budget {Y : ℝ} (g : LogTest Y) {j : ℕ} (hj : j ≤ 6) :
    (∫ u : ℝ, ‖iteratedDeriv j g.profile u‖) ≤ derivativeBudget g := by
  exact Finset.single_le_sum (s := Finset.range 7) (a := j)
    (f := fun i : ℕ => ∫ u : ℝ, ‖iteratedDeriv i g.profile u‖)
    (fun i _ => integral_nonneg (fun _ => norm_nonneg _))
    (by simp only [Finset.mem_range]; omega)

set_option maxHeartbeats 2600000 in
def logMellinPhase (t b u : ℝ) : ℂ := Complex.exp (-Complex.I * (t : ℂ) * ((u + b : ℝ) : ℂ))

set_option maxHeartbeats 2600000 in
lemma contDiff_logMellinPhase (t b : ℝ) : ContDiff ℝ ∞ (logMellinPhase t b) := by
  unfold logMellinPhase
  have hadd : ContDiff ℝ ∞ (fun u : ℝ => u + b) := contDiff_id.add contDiff_const
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hadd)).cexp

set_option maxHeartbeats 2600000 in
lemma logMellinPhase_norm (t b u : ℝ) : ‖logMellinPhase t b u‖ = 1 := by
  rw [logMellinPhase, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

set_option maxHeartbeats 2600000 in
lemma hasDerivAt_logMellinPhase (t b u : ℝ) :
    HasDerivAt (logMellinPhase t b) ((-Complex.I * (t : ℂ)) * logMellinPhase t b u) u := by
  convert! (((hasDerivAt_id u).add_const b).ofReal_comp.const_mul (-Complex.I * (t : ℂ))).cexp using 1
  simp only [id_eq, Complex.ofReal_one, mul_one, logMellinPhase, add_comm]
  ring

set_option maxHeartbeats 2600000 in
lemma iteratedDeriv_logMellinPhase (t b : ℝ) (j : ℕ) :
    iteratedDeriv j (logMellinPhase t b) = fun u => (-Complex.I * (t : ℂ)) ^ j * logMellinPhase t b u := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext u
    rw [((hasDerivAt_logMellinPhase t b u).const_mul ((-Complex.I * (t : ℂ)) ^ j)).deriv]
    ring

set_option maxHeartbeats 2600000 in
lemma norm_iteratedDeriv_logMellinPhase (t b : ℝ) (j : ℕ) (u : ℝ) :
    ‖iteratedDeriv j (logMellinPhase t b) u‖ = |t| ^ j := by
  rw [iteratedDeriv_logMellinPhase, norm_mul, norm_pow, norm_mul, norm_neg,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, logMellinPhase_norm, mul_one]

set_option maxHeartbeats 2600000 in
def LogTest.mellinTwist {Y : ℝ} (g : LogTest Y) (t : ℝ) : LogTest Y where
  profile u := logMellinPhase t (Real.log Y) u * g.profile u
  smooth := by
    have hc : ContDiff ℝ ∞ (logMellinPhase t (Real.log Y)) := contDiff_logMellinPhase t (Real.log Y)
    exact hc.mul g.smooth
  compact := g.compact.mul_left
  window u hu := g.window u (by intro hg; exact hu (by simp only [hg, mul_zero]))

set_option maxHeartbeats 2600000 in
lemma LogTest.mellinTwist_physical {Y : ℝ} (g : LogTest Y) (t : ℝ) (hY : 0 < Y) {x : ℝ} (hx : 0 < x) :
    (g.mellinTwist t).physical x =
      Complex.exp (-Complex.I * (t : ℂ) * (Real.log (Y * x) : ℂ)) * g.physical x := by
  simp only [LogTest.physical, ite_eq_left hx, LogTest.mellinTwist, logMellinPhase,
    Real.log_mul hY.ne' hx.ne']
  congr 2
  push_cast
  ring

set_option maxHeartbeats 2600000 in
lemma mellinTwist_derivative_integral_bound {Y : ℝ} (g : LogTest Y) (t : ℝ) {j : ℕ} (hj : j ≤ 6) :
    (∫ u : ℝ, ‖iteratedDeriv j (g.mellinTwist t).profile u‖) ≤
      64 * (1 + |t|) ^ 6 * derivativeBudget g := by
  let H := logMellinPhase t (Real.log Y)
  have hcH : ContDiff ℝ ∞ H := contDiff_logMellinPhase t (Real.log Y)
  have hform (u : ℝ) : iteratedDeriv j (g.mellinTwist t).profile u =
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℂ) * iteratedDeriv i H u * iteratedDeriv (j - i) g.profile u :=
    iteratedDeriv_mul (hcH.of_le (by simp)).contDiffAt (g.smooth.of_le (by simp)).contDiffAt
  let B : ℝ → ℝ := fun u => ∑ i ∈ Finset.range (j + 1),
    (j.choose i : ℝ) * |t| ^ i * ‖iteratedDeriv (j - i) g.profile u‖
  have hBi (i : ℕ) : Integrable (fun u : ℝ =>
      (j.choose i : ℝ) * |t| ^ i * ‖iteratedDeriv (j - i) g.profile u‖) :=
    (g.iteratedDeriv_integrable (j - i)).norm.const_mul _
  have hB : Integrable B := integrable_finsetSum _ (fun i _ => hBi i)
  have hpoint (u : ℝ) : ‖iteratedDeriv j (g.mellinTwist t).profile u‖ ≤ B u := by
    rw [hform]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i hi
    simp only [norm_mul, Complex.norm_natCast, H, norm_iteratedDeriv_logMellinPhase]
    exact le_rfl
  calc
    _ ≤ ∫ u : ℝ, B u := integral_mono_ae ((g.mellinTwist t).iteratedDeriv_integrable j).norm hB
      (Filter.Eventually.of_forall hpoint)
    _ = ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * |t| ^ i * (∫ u : ℝ, ‖iteratedDeriv (j - i) g.profile u‖) := by
      rw [integral_finsetSum _ (fun i _ => hBi i)]
      simp_rw [integral_const_mul]
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ((1 + |t|) ^ 6 * derivativeBudget g) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi6 : i ≤ 6 := by simp only [Finset.mem_range] at hi; omega
      have hp : |t| ^ i ≤ (1 + |t|) ^ 6 :=
        (pow_le_pow_left₀ (abs_nonneg t) (by linarith [abs_nonneg t]) i).trans
          (pow_le_pow_right₀ (by linarith [abs_nonneg t] : (1 : ℝ) ≤ 1 + |t|) hi6)
      have hd := g.integral_iteratedDeriv_norm_le_budget (by omega : j - i ≤ 6)
      have hh := mul_le_mul hp hd (integral_nonneg (fun _ => norm_nonneg _)) (by positivity)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (j.choose i) : (0 : ℝ) ≤ j.choose i)
    _ = (2 : ℝ) ^ j * ((1 + |t|) ^ 6 * derivativeBudget g) := by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast Nat.sum_range_choose j
    _ ≤ _ := by
      have hp : (2 : ℝ) ^ j ≤ 64 := by
        convert pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj using 1 <;> norm_num
      have hweight : 0 ≤ (1 + |t|) ^ 6 * derivativeBudget g :=
        mul_nonneg (by positivity) (derivativeBudget_nonneg g)
      have hh := mul_le_mul_of_nonneg_right hp hweight
      simpa only [mul_assoc] using hh

set_option maxHeartbeats 2600000 in
theorem derivativeBudget_mellinTwist {Y : ℝ} (g : LogTest Y) (t : ℝ) :
    derivativeBudget (g.mellinTwist t) ≤ 448 * (1 + |t|) ^ 6 * derivativeBudget g := by
  change (∑ j ∈ Finset.range 7, ∫ u : ℝ, ‖iteratedDeriv j (g.mellinTwist t).profile u‖) ≤
    448 * (1 + |t|) ^ 6 * derivativeBudget g
  calc
    _ ≤ ∑ j ∈ Finset.range 7, 64 * (1 + |t|) ^ 6 * derivativeBudget g :=
      Finset.sum_le_sum (fun j hj => mellinTwist_derivative_integral_bound g t (by simp only [Finset.mem_range] at hj; omega))
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

end

end Erdos287.BesselTransform
end

-- Adapted from Erdos287.ClassicalDI.Tests.LogTest
section
namespace Erdos287.ClassicalDI.Tests

noncomputable section

open MeasureTheory Set BesselTransform

open scoped ContDiff

set_option maxHeartbeats 2600000 in
def phi (Y x : ℝ) : ℝ :=
  if 0 < x then density (Real.log x + Real.log (1000 * Y)) else 0

set_option maxHeartbeats 2600000 in
theorem exp_ten_ge_ten_thousand : (10000 : ℝ) ≤ Real.exp 10 := by
  have he : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc
    10000 ≤ (27 / 10 : ℝ) ^ (10 : ℕ) := by norm_num
    _ ≤ (Real.exp 1) ^ (10 : ℕ) := pow_le_pow_left₀ (by norm_num) he _
    _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num

set_option maxHeartbeats 2600000 in
theorem phi_support_bounds {Y x : ℝ} (hY : 1 ≤ Y) (hx : phi Y x ≠ 0) :
    0 < x ∧ x ≤ 1 / 100 ∧ Real.exp (-10) ≤ Y * x ∧ Y * x ≤ Real.exp 10 := by
  have hx0 : 0 < x := by
    by_contra h
    exact hx (by simp only [phi, if_neg h])
  have hp : density (Real.log x + Real.log (1000 * Y)) ≠ 0 := by
    simpa only [phi, if_pos hx0] using hx
  obtain ⟨hl, hu⟩ := density_support hp
  have hY0 : 0 < Y := by linarith
  have heq : Real.exp (Real.log x + Real.log (1000 * Y)) = 1000 * (Y * x) := by
    rw [Real.exp_add, Real.exp_log hx0, Real.exp_log (by positivity : 0 < 1000 * Y)]
    ring
  have hupper : Real.exp (Real.log x + Real.log (1000 * Y)) ≤ 3 :=
    (Real.exp_le_exp.mpr (show Real.log x + Real.log (1000 * Y) ≤ 1 by linarith)).trans
      Real.exp_one_lt_three.le
  have hlower : (1 / 3 : ℝ) ≤ Real.exp (Real.log x + Real.log (1000 * Y)) := by
    have h := Real.exp_le_exp.mpr (show -(1 : ℝ) ≤ Real.log x + Real.log (1000 * Y) by linarith)
    have hi : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg]
      simpa only [one_div] using one_div_le_one_div_of_le (Real.exp_pos _) Real.exp_one_lt_three.le
    exact hi.trans h
  rw [heq] at hupper hlower
  have he10 := exp_ten_ge_ten_thousand
  have heneg : Real.exp (-10) ≤ (1 / 10000 : ℝ) := by
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) he10
  refine ⟨hx0, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

set_option maxHeartbeats 2600000 in
def logTest (Y : ℝ) (hY : 1 ≤ Y) : LogTest Y where
  profile u := (density (u + Real.log (1000 * Y)) : ℂ)
  smooth := Complex.ofRealCLM.contDiff.comp (density_contDiff.comp (contDiff_id.add contDiff_const))
  compact := by
    apply HasCompactSupport.intro
      (K := Icc (-(17 / 100) - Real.log (1000 * Y)) (17 / 100 - Real.log (1000 * Y))) isCompact_Icc
    intro u hu
    have hz : density (u + Real.log (1000 * Y)) = 0 := by
      by_contra hn
      have hs := density_support hn
      exact hu ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simp only [hz, Complex.ofReal_zero]
  window u hu := by
    have hp : phi Y (Real.exp u) ≠ 0 := by
      simp only [phi, Real.exp_pos, if_pos, Real.log_exp]
      intro hz
      exact hu (by simp only [hz, Complex.ofReal_zero])
    have hb := phi_support_bounds hY hp
    exact ⟨hb.2.2.1, hb.2.2.2, hb.2.1⟩

set_option maxHeartbeats 2600000 in
theorem logTest_physical (Y : ℝ) (hY : 1 ≤ Y) (x : ℝ) :
    (logTest Y hY).physical x = (phi Y x : ℂ) := by
  by_cases hx : 0 < x <;> simp only [LogTest.physical, logTest, phi, hx, ↓reduceIte, Complex.ofReal_zero]

end

end Erdos287.ClassicalDI.Tests
end

-- Adapted from Erdos287.ClassicalDI.Tests.DerivativeBudget
section
namespace Erdos287.ClassicalDI.Tests

noncomputable section

open MeasureTheory Set KernelIntegrals BesselTransform

open scoped ContDiff Convolution

set_option maxHeartbeats 2600000 in
theorem uniformDensity_hasCompactSupport {a : ℝ} (ha : 0 < a) :
    HasCompactSupport (uniformDensity a) := by
  apply HasCompactSupport.of_support_subset_isCompact (K := Icc (0 : ℝ) a) isCompact_Icc
  intro t ht
  by_contra h
  have hz : uniformDensity a t = 0 := by
    apply Set.indicator_of_notMem
    intro hs
    exact h ⟨hs.1.le, hs.2⟩
  exact ht hz

set_option maxHeartbeats 2600000 in
theorem uniformAverage_hasCompactSupport {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (uniformAverage a f) := by
  rw [uniformAverage_eq_convolution ha]
  exact (uniformDensity_hasCompactSupport ha).convolution (ContinuousLinearMap.mul ℝ ℝ) hf

set_option maxHeartbeats 2600000 in
theorem averageIterate_hasCompactSupport {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : HasCompactSupport f) (n : ℕ) : HasCompactSupport (averageIterate a f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact uniformAverage_hasCompactSupport ha ih

set_option maxHeartbeats 2600000 in
theorem iteratedDeriv_hasCompactSupport {f : ℝ → ℝ} (hf : HasCompactSupport f) (j : ℕ) :
    HasCompactSupport (iteratedDeriv j f) := by
  induction j with
  | zero => exact hf
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv

set_option maxHeartbeats 2600000 in
theorem averageIterate_deriv_integrable {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (n j : ℕ) :
    Integrable (iteratedDeriv j (averageIterate a f n)) :=
  (ContDiff.continuous_iteratedDeriv j (averageIterate_contDiff hf a n) (by simp)).integrable_of_hasCompactSupport
    (iteratedDeriv_hasCompactSupport (averageIterate_hasCompactSupport ha hc n) j)

set_option maxHeartbeats 2600000 in
theorem averageIterate_integral_abs_deriv_le {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hn : ∀ x, 0 ≤ f x)
    (hm : (∫ x, f x) = 1) (n j : ℕ) (hj : j ≤ n) :
    (∫ x, |iteratedDeriv j (averageIterate a f n) x|) ≤ (2 / a) ^ j := by
  have hi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hc
  induction n generalizing j with
  | zero =>
    have : j = 0 := by omega
    subst j
    simp only [averageIterate, iteratedDeriv_zero, abs_of_nonneg (hn _), pow_zero, hm, le_refl]
  | succ n ih =>
    cases j with
    | zero =>
      simp_rw [iteratedDeriv_zero, abs_of_nonneg (averageIterate_nonneg ha hn (n + 1) _)]
      rw [integral_averageIterate ha hi, hm, pow_zero]
    | succ j =>
      let F : ℝ → ℝ := iteratedDeriv j (averageIterate a f n)
      have hFi : Integrable F := averageIterate_deriv_integrable ha hf hc n j
      have hFa : Integrable (fun x => |F x|) := by simpa only [Real.norm_eq_abs] using hFi.norm
      have hFs : Integrable (fun x => |F (x - a)|) := hFa.comp_sub_right a
      have hD : Integrable (fun x => |iteratedDeriv (j + 1) (averageIterate a f (n + 1)) x|) := by
        simpa only [Real.norm_eq_abs] using (averageIterate_deriv_integrable ha hf hc (n + 1) (j + 1)).norm
      calc
        _ ≤ ∫ x, (|F x| + |F (x - a)|) / a := by
          apply integral_mono hD ((hFa.add hFs).div_const a)
          intro x
          change |iteratedDeriv (j + 1) (averageIterate a f (n + 1)) x| ≤ (|F x| + |F (x - a)|) / a
          rw [averageIterate_iteratedDeriv_succ hf, abs_div, abs_of_pos ha]
          exact div_le_div_of_nonneg_right (abs_sub _ _) ha.le
        _ = ((∫ x, |F x|) + ∫ x, |F x|) / a := by
          rw [integral_div, integral_add hFa hFs,
            integral_sub_right_eq_self (fun x => |F x|)]
        _ ≤ ((2 / a) ^ j + (2 / a) ^ j) / a :=
          div_le_div_of_nonneg_right (add_le_add (ih j (by omega)) (ih j (by omega))) ha.le
        _ = (2 / a) ^ (j + 1) := by rw [pow_succ]; ring

set_option maxHeartbeats 2600000 in
theorem density_deriv_integrable (j : ℕ) : Integrable (iteratedDeriv j density) :=
  (ContDiff.continuous_iteratedDeriv j density_contDiff (by simp)).integrable_of_hasCompactSupport
    (iteratedDeriv_hasCompactSupport density_hasCompactSupport j)

set_option maxHeartbeats 2600000 in
theorem integral_abs_density_deriv (j : ℕ) (hj : j ≤ 12) :
    (∫ x, |iteratedDeriv j density x|) ≤ (100 : ℝ) ^ j := by
  change (∫ x, |iteratedDeriv j (fun x => averageIterate uniformWidth seed 16 (x + 4 / 25)) x|) ≤ _
  rw [iteratedDeriv_comp_add_const,
    integral_add_right_eq_self (fun x => |iteratedDeriv j (averageIterate uniformWidth seed 16) x|)]
  simpa only [uniformWidth, show (2 : ℝ) / (1 / 50) = 100 by norm_num] using
    averageIterate_integral_abs_deriv_le uniformWidth_pos seed_contDiff seed_hasCompactSupport
      seed_nonneg integral_seed 16 j (by omega)

set_option maxHeartbeats 2600000 in
theorem logTest_iteratedDeriv (Y : ℝ) (hY : 1 ≤ Y) (j : ℕ) :
    iteratedDeriv j (logTest Y hY).profile =
      fun u => ((iteratedDeriv j density (u + Real.log (1000 * Y)) : ℝ) : ℂ) := by
  change iteratedDeriv j (fun u => (density (u + Real.log (1000 * Y)) : ℂ)) = _
  have hf : ContDiff ℝ ∞ (fun u : ℝ => density (u + Real.log (1000 * Y))) :=
    density_contDiff.comp (contDiff_id.add contDiff_const)
  simpa only [iteratedDeriv_comp_add_const] using iteratedDeriv_ofReal_smooth hf j

set_option maxHeartbeats 2600000 in
theorem logTest_derivativeBudget (Y : ℝ) (hY : 1 ≤ Y) :
    derivativeBudget (logTest Y hY) ≤ 10000000000000 := by
  have hi (j : ℕ) (hj : j ∈ Finset.range 7) :
      (∫ u : ℝ, ‖iteratedDeriv j (logTest Y hY).profile u‖) ≤ (100 : ℝ) ^ j := by
    rw [logTest_iteratedDeriv]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    rw [integral_add_right_eq_self (fun u => |iteratedDeriv j density u|)]
    exact integral_abs_density_deriv j (by have := Finset.mem_range.mp hj; omega)
  unfold derivativeBudget
  apply (Finset.sum_le_sum hi).trans
  norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 2600000 in
theorem logTest_twist_budget (Y : ℝ) (hY : 1 ≤ Y) (t : ℝ) :
    derivativeBudget ((logTest Y hY).mellinTwist t) ≤ 10000000000000000 * (1 + |t|) ^ 6 := by
  have h := derivativeBudget_mellinTwist (logTest Y hY) t
  have hm := mul_le_mul_of_nonneg_left (logTest_derivativeBudget Y hY)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 448) (by positivity : 0 ≤ (1 + |t|) ^ 6))
  have hp : 0 ≤ (1 + |t|) ^ 6 := by positivity
  apply h.trans
  nlinarith

end

end Erdos287.ClassicalDI.Tests
end

-- Adapted from Erdos287.ClassicalDI.Tests.LevelWindow
section
namespace Erdos287.ClassicalDI.Tests

noncomputable section

open MeasureTheory Set KernelIntegrals BesselTransform

open scoped ContDiff

set_option maxHeartbeats 2600000 in
def levelWeightReal (u : ℝ) : ℝ := 2 * uniformAverage 2 density (u + 1 / 2)

set_option maxHeartbeats 2600000 in
def levelWeight (u : ℝ) : ℂ := levelWeightReal u

set_option maxHeartbeats 2600000 in
theorem levelWeightReal_eq_integral (u : ℝ) :
    levelWeightReal u = ∫ t in u - 3 / 2..u + 1 / 2, density t := by
  unfold levelWeightReal uniformAverage
  rw [show u + 1 / 2 - 2 = u - 3 / 2 by ring]
  ring

set_option maxHeartbeats 2600000 in
theorem levelWeightReal_contDiff : ContDiff ℝ ∞ levelWeightReal :=
  contDiff_const.mul ((uniformAverage_contDiff density_contDiff 2).comp
    (contDiff_id.add contDiff_const))

set_option maxHeartbeats 2600000 in
theorem levelWeight_contDiff : ContDiff ℝ ∞ levelWeight :=
  Complex.ofRealCLM.contDiff.comp levelWeightReal_contDiff

set_option maxHeartbeats 2600000 in
theorem levelWeightReal_bounds (u : ℝ) : 0 ≤ levelWeightReal u ∧ levelWeightReal u ≤ 1 := by
  constructor
  · exact mul_nonneg (by norm_num) (uniformAverage_nonneg (by norm_num) density_nonneg _)
  · have h := uniformAverage_le_mass (by norm_num : (0 : ℝ) < 2) density_integrable density_nonneg (u + 1 / 2)
    rw [integral_density] at h
    unfold levelWeightReal
    linarith

set_option maxHeartbeats 2600000 in
theorem levelWeightReal_eq_one {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) : levelWeightReal u = 1 := by
  rw [levelWeightReal_eq_integral]
  have hs : Function.support density ⊆ Ioc (u - 3 / 2) (u + 1 / 2) := by
    intro t ht
    have hh := density_support ht
    constructor <;> linarith [hh.1, hh.2]
  rw [intervalIntegral.integral_eq_integral_of_support_subset hs, integral_density]

set_option maxHeartbeats 2600000 in
theorem levelWeight_eq_one {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) : levelWeight u = 1 := by
  simp only [levelWeight, levelWeightReal_eq_one hu hu', Complex.ofReal_one]

set_option maxHeartbeats 2600000 in
theorem levelWeightReal_support : Function.support levelWeightReal ⊆ Icc (-(1 : ℝ)) 2 := by
  intro u hu
  have h : uniformAverage 2 density (u + 1 / 2) ≠ 0 := by
    intro hz
    exact hu (by simp only [levelWeightReal, hz, mul_zero])
  obtain ⟨hl, hh⟩ := uniformAverage_support (by norm_num : (0 : ℝ) < 2) density_support h
  constructor <;> linarith

set_option maxHeartbeats 2600000 in
theorem levelWeight_support : Function.support levelWeight ⊆ Icc (-(1 : ℝ)) 2 := by
  intro u hu
  exact levelWeightReal_support (fun hz => hu (by simp only [levelWeight, hz, Complex.ofReal_zero]))

set_option maxHeartbeats 2600000 in
theorem levelWeightReal_hasCompactSupport : HasCompactSupport levelWeightReal :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc levelWeightReal_support

set_option maxHeartbeats 2600000 in
theorem levelWeight_hasCompactSupport : HasCompactSupport levelWeight :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc levelWeight_support

set_option maxHeartbeats 2600000 in
theorem integral_levelWeightReal : (∫ u : ℝ, levelWeightReal u) = 2 := by
  unfold levelWeightReal
  rw [integral_const_mul, integral_add_right_eq_self,
    integral_uniformAverage (by norm_num : (0 : ℝ) < 2) density_integrable, integral_density, mul_one]

set_option maxHeartbeats 2600000 in
theorem levelWeightReal_deriv (u : ℝ) :
    deriv levelWeightReal u = density (u + 1 / 2) - density (u - 3 / 2) := by
  have hd := ((uniformAverage_contDiff density_contDiff 2).differentiable (by simp) (u + 1 / 2)).hasDerivAt
  have hc := (hd.comp u ((hasDerivAt_id u).add_const (1 / 2))).const_mul 2
  have he : deriv levelWeightReal u = 2 * (deriv (uniformAverage 2 density) (u + 1 / 2) * 1) := by
    change deriv (fun y => 2 * uniformAverage 2 density (y + 1 / 2)) u = _
    simpa only [Function.comp_apply, id_eq] using hc.deriv
  rw [he]
  rw [uniformAverage_deriv density_contDiff.continuous]
  simp only [mul_one]
  rw [show u + 1 / 2 - 2 = u - 3 / 2 by ring]
  ring

set_option maxHeartbeats 2600000 in
theorem levelWeightReal_iteratedDeriv_succ (j : ℕ) (u : ℝ) :
    iteratedDeriv (j + 1) levelWeightReal u =
      iteratedDeriv j density (u + 1 / 2) - iteratedDeriv j density (u - 3 / 2) := by
  rw [iteratedDeriv_succ', show deriv levelWeightReal =
    (fun u => density (u + 1 / 2) - density (u - 3 / 2)) from funext levelWeightReal_deriv]
  have ha : ContDiffAt ℝ j (fun u : ℝ => density (u + 1 / 2)) u :=
    ((density_contDiff.comp (contDiff_id.add contDiff_const)).of_le (by simp)).contDiffAt
  have hb : ContDiffAt ℝ j (fun u : ℝ => density (u - 3 / 2)) u :=
    ((density_contDiff.comp (contDiff_id.sub contDiff_const)).of_le (by simp)).contDiffAt
  rw [iteratedDeriv_fun_sub ha hb, iteratedDeriv_comp_add_const, iteratedDeriv_comp_sub_const]

set_option maxHeartbeats 2600000 in
theorem levelWeightReal_deriv_integrable (j : ℕ) : Integrable (iteratedDeriv j levelWeightReal) :=
  (ContDiff.continuous_iteratedDeriv j levelWeightReal_contDiff (by simp)).integrable_of_hasCompactSupport
    (iteratedDeriv_hasCompactSupport levelWeightReal_hasCompactSupport j)

set_option maxHeartbeats 2600000 in
theorem levelWeightReal_deriv_l1_bound (j : ℕ) (hj : j ≤ 12) :
    (∫ u : ℝ, |iteratedDeriv j levelWeightReal u|) ≤ 2 * (100 : ℝ) ^ j := by
  cases j with
  | zero =>
    simp_rw [iteratedDeriv_zero, abs_of_nonneg (levelWeightReal_bounds _).1]
    rw [integral_levelWeightReal]
    norm_num
  | succ j =>
    have hi : Integrable (fun u => |iteratedDeriv j density u|) := by
      simpa only [Real.norm_eq_abs] using (density_deriv_integrable j).norm
    have ha := hi.comp_add_right (1 / 2 : ℝ)
    have hb := hi.comp_sub_right (3 / 2 : ℝ)
    have hd : Integrable (fun u => |iteratedDeriv (j + 1) levelWeightReal u|) := by
      simpa only [Real.norm_eq_abs] using (levelWeightReal_deriv_integrable (j + 1)).norm
    calc
      _ ≤ ∫ u : ℝ, |iteratedDeriv j density (u + 1 / 2)| + |iteratedDeriv j density (u - 3 / 2)| := by
        apply integral_mono hd (ha.add hb)
        intro u
        change |iteratedDeriv (j + 1) levelWeightReal u| ≤
          |iteratedDeriv j density (u + 1 / 2)| + |iteratedDeriv j density (u - 3 / 2)|
        rw [levelWeightReal_iteratedDeriv_succ]
        exact abs_sub _ _
      _ = (∫ u, |iteratedDeriv j density u|) + ∫ u, |iteratedDeriv j density u| := by
        rw [integral_add ha hb,
          integral_add_right_eq_self (fun u => |iteratedDeriv j density u|),
          integral_sub_right_eq_self (fun u => |iteratedDeriv j density u|)]
      _ ≤ (100 : ℝ) ^ j + (100 : ℝ) ^ j := add_le_add (integral_abs_density_deriv j (by omega)) (integral_abs_density_deriv j (by omega))
      _ ≤ 2 * (100 : ℝ) ^ (j + 1) := by rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 100) j]

set_option maxHeartbeats 2600000 in
theorem levelWeight_deriv_l1_bound (j : ℕ) (hj : j ≤ 12) :
    (∫ u : ℝ, ‖iteratedDeriv j levelWeight u‖) ≤ 2 * (100 : ℝ) ^ j := by
  have he := iteratedDeriv_ofReal_smooth levelWeightReal_contDiff j
  change iteratedDeriv j levelWeight = _ at he
  rw [he]
  simpa only [Complex.norm_real, Real.norm_eq_abs] using levelWeightReal_deriv_l1_bound j hj

end

end Erdos287.ClassicalDI.Tests
end

-- Adapted from Erdos287.ClassicalDI.Tests.DensityFourier
section
namespace Erdos287.ClassicalDI.Tests

noncomputable section

open MeasureTheory Set Filter KuznetsovRadial BesselTransform

open scoped Topology ContDiff FourierTransform

set_option maxHeartbeats 1600000 in
def densityComplex (x : ℝ) : ℂ := density x

set_option maxHeartbeats 1600000 in
theorem densityComplex_contDiff : ContDiff ℝ ∞ densityComplex :=
  Complex.ofRealCLM.contDiff.comp density_contDiff

set_option maxHeartbeats 1600000 in
theorem densityComplex_hasCompactSupport : HasCompactSupport densityComplex := by
  apply HasCompactSupport.of_support_subset_isCompact (K := Icc (-(17/100 : ℝ)) (17/100)) isCompact_Icc
  intro x hx
  exact density_support (fun hz => hx (by simp only [densityComplex, hz, Complex.ofReal_zero]))

set_option maxHeartbeats 1600000 in
theorem densityComplex_deriv_l1_bound (j : ℕ) (hj : j ≤ 12) :
    (∫ x : ℝ, ‖iteratedDeriv j densityComplex x‖) ≤ (100 : ℝ) ^ j := by
  have he := iteratedDeriv_ofReal_smooth density_contDiff j
  change iteratedDeriv j densityComplex = _ at he
  rw [he]
  simpa only [Complex.norm_real, Real.norm_eq_abs] using integral_abs_density_deriv j hj

set_option maxHeartbeats 1600000 in
lemma densityComplex_iteratedDeriv_compact (j : ℕ) : HasCompactSupport (iteratedDeriv j densityComplex) := by
  induction j with
  | zero => exact densityComplex_hasCompactSupport
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv

set_option maxHeartbeats 1600000 in
lemma densityComplex_iteratedDeriv_integrable (j : ℕ) : Integrable (iteratedDeriv j densityComplex) :=
  (ContDiff.continuous_iteratedDeriv j densityComplex_contDiff (by simp)).integrable_of_hasCompactSupport
    (densityComplex_iteratedDeriv_compact j)

set_option maxHeartbeats 1600000 in
lemma densityComplex_integrable : Integrable densityComplex := densityComplex_iteratedDeriv_integrable 0

set_option maxHeartbeats 1600000 in
lemma densityComplex_fourier_integrable : Integrable (𝓕 densityComplex) := by
  let W := densityComplex_hasCompactSupport.toSchwartzMap densityComplex_contDiff
  simpa only [SchwartzMap.fourier_coe] using (𝓕 W).integrable

set_option maxHeartbeats 1600000 in
def densityFourierDensity (s : ℝ) : ℂ := angularFourierDensity densityComplex s

set_option maxHeartbeats 1600000 in
theorem densityFourierDensity_integrable : Integrable densityFourierDensity :=
  angularFourierDensity_integrable densityComplex_fourier_integrable

set_option maxHeartbeats 1600000 in
theorem densityFourierDensity_continuous : Continuous densityFourierDensity :=
  continuous_angularFourierDensity densityComplex_integrable

set_option maxHeartbeats 1600000 in
def densityFourierBudget (n : ℕ) : ℝ :=
  (1 / (2 * Real.pi)) * (1 + (2 * Real.pi) ^ n) *
    ((∫ d : ℝ, ‖densityComplex d‖) + ((2 * Real.pi) ^ n)⁻¹ *
      ∫ d : ℝ, ‖iteratedDeriv n densityComplex d‖)

set_option maxHeartbeats 1600000 in
theorem densityFourierDensity_weighted_bound (n : ℕ) (s : ℝ) :
    (1 + |s| ^ n) * ‖densityFourierDensity s‖ ≤ densityFourierBudget n := by
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := by unfold c; positivity
  have hfreq := Real.one_add_pow_mul_norm_fourier_le
    (densityComplex_contDiff.of_le (by simp : (n : WithTop ℕ∞) ≤ ∞))
    (fun j _ => densityComplex_iteratedDeriv_integrable j) (s / c)
  have habs : |s| ^ n = c ^ n * |s / c| ^ n := by
    rw [abs_div, abs_of_pos hc, div_pow]
    field_simp
  have hpoly : 1 + |s| ^ n ≤ (1 + c ^ n) * (1 + |s / c| ^ n) := by
    rw [habs]
    nlinarith [pow_nonneg hc.le n, pow_nonneg (abs_nonneg (s / c)) n]
  change (1 + |s| ^ n) * ‖(1 / c : ℝ) • 𝓕 densityComplex (s / c)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hc)]
  calc
    _ ≤ ((1 + c ^ n) * (1 + |s / c| ^ n)) * ((1 / c) * ‖𝓕 densityComplex (s / c)‖) :=
      mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ = ((1 / c) * (1 + c ^ n)) * ((1 + |s / c| ^ n) * ‖𝓕 densityComplex (s / c)‖) := by ring
    _ ≤ ((1 / c) * (1 + c ^ n)) *
        ((∫ d : ℝ, ‖densityComplex d‖) + (c ^ n)⁻¹ * ∫ d : ℝ, ‖iteratedDeriv n densityComplex d‖) :=
      mul_le_mul_of_nonneg_left hfreq (by positivity)
    _ = _ := rfl

set_option maxHeartbeats 1600000 in
theorem densityFourierBudget_four_le : densityFourierBudget 4 ≤ (10 : ℝ) ^ (12 : ℕ) := by
  have hc : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hc0 : 0 < 2 * Real.pi := by positivity
  have hi : 1 / (2 * Real.pi) ≤ 1 := (div_le_one hc0).mpr hc
  have hp : (2 * Real.pi) ^ 4 ≤ (8 : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_lt_four]) _
  have hinv : ((2 * Real.pi) ^ 4)⁻¹ ≤ 1 := by
    exact (inv_le_one₀ (pow_pos hc0 4)).mpr (one_le_pow₀ hc)
  have h0 := densityComplex_deriv_l1_bound 0 (by norm_num : 0 ≤ 12)
  have h8 := densityComplex_deriv_l1_bound 4 (by norm_num : 4 ≤ 12)
  norm_num only [pow_zero, mul_one, iteratedDeriv_zero] at h0
  unfold densityFourierBudget
  calc
    _ ≤ 1 * (1 + (8 : ℝ) ^ 4) * (1 + 1 * (100 : ℝ) ^ 4) := by gcongr
    _ ≤ _ := by norm_num

set_option maxHeartbeats 1600000 in
theorem densityFourierDensity_second_integrable :
    Integrable (fun s : ℝ => (1 + |s|) ^ 2 * ‖densityFourierDensity s‖) := by
  have hm : Continuous (fun s : ℝ => (1 + |s|) ^ 2 * ‖densityFourierDensity s‖) :=
    ((continuous_const.add continuous_abs).pow 2).mul densityFourierDensity_continuous.norm
  apply (integrable_inv_one_add_sq.const_mul ((2 : ℝ) ^ 3 * densityFourierBudget 4)).mono' hm.aestronglyMeasurable
  apply Eventually.of_forall
  intro s
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply (le_mul_inv_iff₀ (by positivity : 0 < 1 + s ^ 2)).mpr
  have hsq : 1 + s ^ 2 ≤ (1 + |s|) ^ 2 := by nlinarith [abs_nonneg s, sq_abs s]
  have hpow : (1 + |s|) ^ 4 ≤ (2 : ℝ) ^ 3 * (1 + |s| ^ 4) := by
    simpa only [one_pow] using add_pow_le zero_le_one (abs_nonneg s) 4
  calc
    _ ≤ (1 + |s|) ^ 4 * ‖densityFourierDensity s‖ := by
      rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add]
      nlinarith [mul_le_mul_of_nonneg_right hsq
        (mul_nonneg (pow_nonneg (by positivity : 0 ≤ 1 + |s|) 2) (norm_nonneg (densityFourierDensity s)))]
    _ ≤ ((2 : ℝ) ^ 3 * (1 + |s| ^ 4)) * ‖densityFourierDensity s‖ :=
      mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (densityFourierDensity_weighted_bound 4 s) (by positivity)

set_option maxHeartbeats 1600000 in
theorem densityFourierDensity_second_moment_le :
    (∫ s : ℝ, (1 + |s|) ^ 2 * ‖densityFourierDensity s‖) ≤ (10 : ℝ) ^ (15 : ℕ) := by
  have hpoint (s : ℝ) : (1 + |s|) ^ 2 * ‖densityFourierDensity s‖ ≤
      ((2 : ℝ) ^ 3 * (10 : ℝ) ^ (12 : ℕ)) * (1 + s ^ 2)⁻¹ := by
    apply (le_mul_inv_iff₀ (by positivity : 0 < 1 + s ^ 2)).mpr
    have hsq : 1 + s ^ 2 ≤ (1 + |s|) ^ 2 := by nlinarith [abs_nonneg s, sq_abs s]
    have hpow : (1 + |s|) ^ 4 ≤ (2 : ℝ) ^ 3 * (1 + |s| ^ 4) := by
      simpa only [one_pow] using add_pow_le zero_le_one (abs_nonneg s) 4
    have hh := (densityFourierDensity_weighted_bound 4 s).trans densityFourierBudget_four_le
    calc
      _ ≤ (1 + |s|) ^ 4 * ‖densityFourierDensity s‖ := by
        rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add]
        nlinarith [mul_le_mul_of_nonneg_right hsq
          (mul_nonneg (pow_nonneg (by positivity : 0 ≤ 1 + |s|) 2) (norm_nonneg (densityFourierDensity s)))]
      _ ≤ ((2 : ℝ) ^ 3 * (1 + |s| ^ 4)) * ‖densityFourierDensity s‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh (by positivity)
  calc
    _ ≤ ∫ s : ℝ, ((2 : ℝ) ^ 3 * (10 : ℝ) ^ (12 : ℕ)) * (1 + s ^ 2)⁻¹ :=
      integral_mono densityFourierDensity_second_integrable (integrable_inv_one_add_sq.const_mul _) hpoint
    _ = ((2 : ℝ) ^ 3 * (10 : ℝ) ^ (12 : ℕ)) * Real.pi := by
      rw [integral_const_mul, integral_univ_inv_one_add_sq]
    _ ≤ _ := by nlinarith [Real.pi_lt_four]

end

end Erdos287.ClassicalDI.Tests
end
