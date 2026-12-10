import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.DualBuchstab
import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.UpperMean

open Finset
open scoped ArithmeticFunction.Moebius
namespace IwaniecShift

private theorem cutoff_squarefree (z : ℕ) : Squarefree (modulus z) := by
  induction z with
  | zero => simp [modulus,inertPrimes]
  | succ p ih =>
    by_cases h : p.Prime ∧ p % 4 = 3
    · rw [modulus_step h.1 h.2,Nat.squarefree_mul_iff]
      exact ⟨coprime_cutoff_modulus h.1,h.1.squarefree,ih⟩
    · rwa [modulus_step_skip h]

private theorem divisor_product (z : ℕ) (f : ℕ → ℝ) (hf : f 1 = 1)
    (hm : ∀ {p d : ℕ}, p.Prime → p.Coprime d → f (p*d) = f p * f d) :
    ∑ d ∈ (modulus z).divisors, f d = ∏ p ∈ inertPrimes z, (1 + f p) := by
  induction z with
  | zero => simp [modulus,inertPrimes,hf]
  | succ p ih =>
    by_cases h : p.Prime ∧ p % 4 = 3
    · have hc := coprime_cutoff_modulus h.1
      rw [modulus_step h.1 h.2,sum_divisors_prime_mul h.1 hc]
      have hS : (∑ d ∈ (modulus p).divisors, f (p*d)) =
          f p * ∑ d ∈ (modulus p).divisors, f d := by
        rw [mul_sum]
        exact sum_congr rfl fun d hd => hm h.1 (hc.coprime_dvd_right (Nat.mem_divisors.mp hd).1)
      rw [hS,ih]
      simp [inertPrimes,range_add_one,filter_insert,h,add_mul]
    · rw [modulus_step_skip h,ih]
      simp [inertPrimes,range_add_one,filter_insert,h]

private theorem euler_eq_full (z : ℕ) :
    sieveEuler z = ∑ d ∈ (modulus z).divisors, (μ d : ℝ)/(d.totient:ℝ) := by
  rw [divisor_product z _ (by simp) (fun hp hc => by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc,Nat.totient_mul hc]
    push_cast
    ring)]
  apply prod_congr rfl
  intro p hp
  have h := (mem_filter.mp hp).2.1
  rw [ArithmeticFunction.moebius_apply_prime h,Nat.totient_prime h,Nat.cast_sub h.one_le]
  push_cast
  ring

private theorem prefix_small {y : ℝ} {d z : ℕ} (hz : 1 ≤ z) (hd : d ∈ (modulus z).divisors)
    (hy : (d:ℝ)*z < y) (j : ℕ) :
    Rosser.rosserTruncationFactor 1 ((Rosser.descPrimeList d).take j) < y := by
  let L := Rosser.descPrimeList d
  have hd0 := Nat.pos_of_mem_divisors hd
  have hdf := (cutoff_squarefree z).squarefree_of_dvd (Nat.mem_divisors.mp hd).1
  have hprod : (L.take j).prod ≤ d := Nat.le_of_dvd hd0
    ((Rosser.prod_descPrimeList_of_squarefree hdf) ▸ (List.take_sublist j L).prod_dvd_prod)
  have hlast : (L.take j).getLastD 1 ≤ z := by
    generalize hh : L.take j = l
    cases l with
    | nil => simpa using hz
    | cons a t =>
      have hmem' : (a :: t).getLastD 1 ∈ L.take j := by
        rw [hh]
        cases t with
        | nil => simp
        | cons b t => exact List.mem_cons_of_mem _ (by simp [List.getLastD])
      have hmem := List.take_subset j L hmem'
      have hq := Rosser.mem_descPrimeList_iff.mp hmem
      exact ((prime_dvd_modulus (Nat.prime_of_mem_primeFactors hq)).mp
        ((Nat.dvd_of_mem_primeFactors hq).trans (Nat.mem_divisors.mp hd).1)).1.le
  unfold Rosser.rosserTruncationFactor
  rw [Real.rpow_one]
  exact lt_of_le_of_lt (by exact_mod_cast Nat.mul_le_mul hprod hlast) hy

private theorem rankin_local {z d : ℕ} {y a : ℝ} (hz : 1 ≤ z) (hy : 0 < y) (ha : 0 ≤ a)
    (hd : d ∈ (modulus z).divisors) :
    |Rosser.betaSieveLower 1 y d - (μ d : ℝ)| ≤ (d * (z / y) : ℝ) ^ a ∧
    |Rosser.betaSieveUpper 1 y d - (μ d : ℝ)| ≤ (d * (z / y) : ℝ) ^ a := by
  have hdf := (cutoff_squarefree z).squarefree_of_dvd (Nat.mem_divisors.mp hd).1
  have hd0 := (Nat.pos_of_mem_divisors hd).ne'
  unfold Rosser.betaSieveLower Rosser.betaSieveUpper Rosser.rosserWeightsMinus Rosser.rosserWeightsPlus
  by_cases hs : (d:ℝ)*z < y
  · have h := prefix_small hz hd hs
    have hc := Rosser.rosserCond_iff_prefixes (Rosser.descPrimeList d) (fun l => Rosser.rosserTruncationFactor 1 l < y)
    rw [ite_eq_left ⟨hdf,hd0,hc.2.mpr (fun j _ _ _ => h j)⟩,
      ite_eq_left ⟨hdf,hd0,hc.1.mpr (fun j _ _ => h j)⟩]
    simp only [sub_self,abs_zero,and_self]
    positivity
  · have h1 : 1 ≤ (d * (z / y) : ℝ) ^ a := Real.one_le_rpow (by
      rw [← mul_div_assoc,le_div_iff₀ hy,one_mul]; exact le_of_not_gt hs) ha
    have hμ : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d)
    constructor <;> split_ifs <;> simp only [sub_self,abs_zero,zero_sub,abs_neg] <;> linarith

/-- A common Rankin bound for both truncation errors in the finite Euler product. -/
theorem rankin_errors {y a : ℝ} {z : ℕ} (hy : 0 < y) (hz : 1 ≤ z) (ha : 0 ≤ a) :
    let E := ((z:ℝ)/y)^a * ∏ p ∈ inertPrimes z, (1+(p:ℝ)^a/((p:ℝ)-1))
    |lowerReal y z - sieveEuler z| ≤ E ∧ |upperMain y z - sieveEuler z| ≤ E := by
  have hp : ∑ d ∈ (modulus z).divisors, (d:ℝ)^a / d.totient =
      ∏ p ∈ inertPrimes z, (1+(p:ℝ)^a/((p:ℝ)-1)) := by
    rw [divisor_product z _ (by simp) (fun hp hc => by
      rw [Nat.totient_mul hc,Nat.cast_mul,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]
      ring)]
    apply prod_congr rfl
    intro p h
    have hq := (mem_filter.mp h).2.1
    rw [Nat.totient_prime hq,Nat.cast_sub hq.one_le,Nat.cast_one]
  have bound (f : ℕ → ℝ) (hf : ∀ d ∈ (modulus z).divisors,
      |f d - (μ d:ℝ)| ≤ (d * (z/y) : ℝ)^a) :
      |(∑ d ∈ (modulus z).divisors, f d / d.totient) - sieveEuler z| ≤
        ((z:ℝ)/y)^a * ∏ p ∈ inertPrimes z, (1+(p:ℝ)^a/((p:ℝ)-1)) := by
    rw [euler_eq_full,← sum_sub_distrib,← hp,mul_sum]
    apply (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
    intro d hd
    rw [←sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg d.totient : 0 ≤ (d.totient:ℝ))]
    have h := div_le_div_of_nonneg_right (hf d hd) (Nat.cast_nonneg d.totient)
    rw [Real.mul_rpow (Nat.cast_nonneg _) (by positivity)] at h
    exact h.trans_eq (by ring)
  exact ⟨bound _ (fun d hd => (rankin_local hz hy ha hd).1),
    bound _ (fun d hd => (rankin_local hz hy ha hd).2)⟩

end IwaniecShift
