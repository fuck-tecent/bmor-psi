import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Interval
import Mathlib.Data.List.Induction
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.AlmostPrime
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Adapted from the Apache-2.0 subfish-zhou Goldbach migration at cd42eb24a2db.
   Original sources include Copyright (c) 2026. Authors: Nous Research.
   Local changes group source modules and scope resource limits. -/

/- Source module AnalyticNumberTheory.Sieve.LinearSieve. -/
section
namespace AnalyticNumberTheory.Sieve

open Real BoundingSieve

open scoped Classical

noncomputable def sieveProductPrimeFactors (S : BoundingSieve) : ℝ :=
  ∏ p ∈ S.prodPrimes.primeFactors, (1 - S.nu p)

end AnalyticNumberTheory.Sieve
end

/- Source module MathlibNt.Analysis.RealLogPowerThreshold. -/
section
open Filter

namespace MathlibNt.Analysis

theorem eventually_const_mul_log_rpow_le_rpow (C b : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, C * Real.log x ^ b ≤ x ^ a := by
  filter_upwards [((isLittleO_log_rpow_rpow_atTop b ha).const_mul_left C).eventuallyLE,
    eventually_ge_atTop (0 : ℝ)] with x h hx
  exact (le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx a)] using h)

end MathlibNt.Analysis
end

/- Source module MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation. -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation

variable {α : Type*}

inductive BoxPartition : List α → List α → List α → Prop
  | nil : BoxPartition [] [] []
  | left {left right input : List α} (a : α) :
      BoxPartition left right input →
      BoxPartition (left ++ [a]) right (input ++ [a])
  | right {left right input : List α} (a : α) :
      BoxPartition left right input →
      BoxPartition left (right ++ [a]) (input ++ [a])

theorem BoxPartition.sublists {left right input : List α}
    (h : BoxPartition left right input) : left.Sublist input ∧ right.Sublist input := by
  induction h with
  | nil => exact ⟨List.Sublist.refl [], List.Sublist.refl []⟩
  | @left left right input a h ih =>
      exact ⟨ih.1.append_right [a],
        ih.2.trans (List.sublist_append_left input [a])⟩
  | @right left right input a h ih =>
      exact ⟨ih.1.trans (List.sublist_append_left input [a]),
        ih.2.append_right [a]⟩

theorem BoxPartition.perm {left right input : List α}
    (h : BoxPartition left right input) : (left ++ right).Perm input := by
  induction h with
  | nil => exact List.Perm.refl []
  | @left left right input a h ih =>
      have hswap := (List.perm_append_comm (l₁ := [a]) (l₂ := right)).append_left left
      have htail := ih.append_right [a]
      have hswap' : ((left ++ [a]) ++ right).Perm ((left ++ right) ++ [a]) := by
        simpa only [List.append_assoc] using hswap
      exact hswap'.trans htail
  | @right left right input a h ih =>
      simpa only [List.append_assoc] using ih.append_right [a]

theorem BoxPartition.prod_eq {left right input : List α}
    (h : BoxPartition left right input) (weight : α → ℝ) :
    (left.map weight).prod * (right.map weight).prod = (input.map weight).prod := by
  induction h with
  | nil => simp
  | left a h ih =>
      simpa only [List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton, mul_assoc, mul_comm, mul_left_comm] using
        congrArg (fun p : ℝ => p * weight a) ih
  | right a h ih =>
      simpa only [List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton, mul_assoc] using
        congrArg (fun p : ℝ => p * weight a) ih

theorem append_fits_one_box {A B x M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hbudget : (A * B) * x ^ 2 ≤ M * N) : A * x ≤ M ∨ B * x ≤ N := by
  by_contra h
  push Not at h
  have hstrict : M * N < (A * x) * (B * x) := calc
    M * N ≤ M * (B * x) := mul_le_mul_of_nonneg_left h.2.le hM
    _ < (A * x) * (B * x) :=
      mul_lt_mul_of_pos_right h.1 (lt_of_le_of_lt hN h.2)
  have heq : (A * x) * (B * x) = (A * B) * x ^ 2 := by ring
  rw [heq] at hstrict
  exact (not_lt_of_ge hbudget) hstrict

def PrefixSquareBound (weight : α → ℝ) (D : ℝ) (input : List α) : Prop :=
  ∀ (i : ℕ) (hi : i < input.length),
    ((input.take i).map weight).prod * weight input[i] ^ 2 ≤ D

theorem prefixSquareBound_append_singleton_iff (weight : α → ℝ) (D : ℝ)
    (input : List α) (a : α) :
    PrefixSquareBound weight D (input ++ [a]) ↔
      PrefixSquareBound weight D input ∧
        (input.map weight).prod * weight a ^ 2 ≤ D := by
  constructor
  · intro h
    constructor
    · intro i hi
      have h' := h i (by simpa using Nat.lt_succ_of_lt hi)
      simpa only [List.take_append_of_le_length hi.le, List.getElem_append_left hi] using h'
    · have h' := h input.length (by simp)
      simpa [List.getElem_append_right] using h'
  · rintro ⟨hprefix, hlast⟩ i hi
    by_cases hlt : i < input.length
    · simpa only [List.take_append_of_le_length hlt.le, List.getElem_append_left hlt] using
        hprefix i hlt
    · have heq : i = input.length := by
        simp only [List.length_append, List.length_singleton] at hi
        omega
      subst i
      simpa [List.getElem_append_right] using hlast

theorem exists_boxPartition_of_prefixSquareBound (weight : α → ℝ) {M N : ℝ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (input : List α)
    (hprefix : PrefixSquareBound weight (M * N) input) :
    ∃ left right : List α, BoxPartition left right input ∧
      (left.map weight).prod ≤ M ∧ (right.map weight).prod ≤ N := by
  induction input using List.reverseRecOn with
  | nil => exact ⟨[], [], BoxPartition.nil, by simpa using hM, by simpa using hN⟩
  | append_singleton input a ih =>
      obtain ⟨hprefix, hlast⟩ :=
        (prefixSquareBound_append_singleton_iff weight (M * N) input a).mp hprefix
      obtain ⟨left, right, hpart, hleft, hright⟩ := ih hprefix
      rw [← hpart.prod_eq weight] at hlast
      rcases append_fits_one_box (by linarith : 0 ≤ M) (by linarith : 0 ≤ N) hlast with
        hfits | hfits
      · exact ⟨left ++ [a], right, hpart.left a,
          by simpa using hfits, hright⟩
      · exact ⟨left, right ++ [a], hpart.right a,
          hleft, by simpa using hfits⟩

end MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation
end

/- Source module MathlibNt.SieveTheory.LiLiuPrereqWFDividedPowers. -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open ArithmeticFunction Finset

def primeBox (B : Finset ℕ) : ArithmeticFunction ℕ :=
  ⟨fun n => if n ∈ B ∧ n.Prime then 1 else 0, by simp [Nat.not_prime_zero]⟩

@[simp]
theorem primeBox_apply (B : Finset ℕ) (n : ℕ) :
    primeBox B n = if n ∈ B ∧ n.Prime then 1 else 0 := rfl

theorem primeBox_mul_apply (B : Finset ℕ) (g : ArithmeticFunction ℕ) (n : ℕ) :
    (primeBox B * g) n =
      ∑ p ∈ n.primeFactors, if p ∈ B then g (n / p) else 0 := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun p q => primeBox B p * g q)]
  calc
    ∑ p ∈ n.divisors, primeBox B p * g (n / p) =
        ∑ p ∈ n.primeFactors, primeBox B p * g (n / p) := by
      symm
      apply Finset.sum_subset
      · intro p hp
        obtain ⟨_, hd, hn⟩ := Nat.mem_primeFactors.mp hp
        exact Nat.mem_divisors.mpr ⟨hd, hn⟩
      · intro p hp hnot
        have hnp : ¬ p.Prime := by
          intro hprime
          exact hnot (Nat.mem_primeFactors.mpr
            ⟨hprime, (Nat.mem_divisors.mp hp).1, (Nat.mem_divisors.mp hp).2⟩)
        simp [hnp]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      simp [Nat.prime_of_mem_primeFactors hp, ite_mul]

theorem cardFactors_div_prime_add_one {n p : ℕ} (hp : p ∈ n.primeFactors) :
    cardFactors n = 1 + cardFactors (n / p) := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hquot : n / p ≠ 0 :=
    (Nat.div_pos (Nat.le_of_mem_primeFactors hp) hprime.pos).ne'
  calc
    cardFactors n = cardFactors (p * (n / p)) :=
      congrArg cardFactors (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)).symm
    _ = _ := by rw [cardFactors_mul hprime.ne_zero hquot, cardFactors_apply_prime hprime]

theorem primeBox_pow_eq_zero_of_cardFactors_ne (B : Finset ℕ) (k n : ℕ)
    (h : cardFactors n ≠ k) : (primeBox B ^ k) n = 0 := by
  induction k generalizing n with
  | zero =>
      have hn : n ≠ 1 := by
        rintro rfl
        exact h cardFactors_one
      simp [hn]
  | succ k ih =>
      rw [pow_succ', primeBox_mul_apply]
      apply Finset.sum_eq_zero
      intro p hp
      have hne : cardFactors (n / p) ≠ k := by
        intro heq
        apply h
        rw [cardFactors_div_prime_add_one hp, heq]
        omega
      simp [ih (n / p) hne]

theorem primeBox_pow_le_factorial (B : Finset ℕ) (k n : ℕ) :
    (primeBox B ^ k) n ≤ k.factorial := by
  induction k generalizing n with
  | zero =>
      by_cases hn : n = 1 <;> simp [hn]
  | succ k ih =>
      by_cases h : cardFactors n = k + 1
      · rw [pow_succ', primeBox_mul_apply]
        calc
          ∑ p ∈ n.primeFactors, (if p ∈ B then (primeBox B ^ k) (n / p) else 0) ≤
              ∑ _p ∈ n.primeFactors, k.factorial := by
            apply Finset.sum_le_sum
            intro p _
            split_ifs
            · exact ih (n / p)
            · exact Nat.zero_le _
          _ = n.primeFactors.card * k.factorial := by simp
          _ ≤ (k + 1) * k.factorial := by
            apply Nat.mul_le_mul_right
            calc
              n.primeFactors.card ≤ cardFactors n := List.toFinset_card_le _
              _ = k + 1 := h
          _ = (k + 1).factorial := (Nat.factorial_succ k).symm
      · rw [primeBox_pow_eq_zero_of_cardFactors_ne B (k + 1) n h]
        exact Nat.zero_le _

noncomputable def dividedPower (f : ArithmeticFunction ℝ) (k : ℕ) :
    ArithmeticFunction ℝ :=
  (k.factorial : ℝ)⁻¹ • f ^ k

@[simp]
theorem dividedPower_apply (f : ArithmeticFunction ℝ) (k n : ℕ) :
    dividedPower f k n = (f ^ k) n / k.factorial := by
  simp [dividedPower, div_eq_mul_inv, mul_comm]

theorem smul_convolution (r s : ℝ) (f g : ArithmeticFunction ℝ) :
    (r • f) * (s • g) = (r * s) • (f * g) := by
  ext n
  simp only [ArithmeticFunction.mul_apply, smul_map, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  ring

theorem dividedPower_split (f : ArithmeticFunction ℝ) (a b : ℕ) :
    dividedPower f (a + b) =
      (((a.factorial : ℝ) * b.factorial / (a + b).factorial) • dividedPower f a) *
        dividedPower f b := by
  unfold dividedPower
  rw [smul_smul, smul_convolution, ← pow_add]
  congr 1
  have ha : (a.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
  have hb : (b.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero b
  field_simp

theorem factorial_ratio_pos (a b : ℕ) :
    0 < (a.factorial : ℝ) * b.factorial / (a + b).factorial := by
  positivity

theorem factorial_ratio_le_one (a b : ℕ) :
    (a.factorial : ℝ) * b.factorial / (a + b).factorial ≤ 1 := by
  have h : a.factorial * b.factorial ≤ (a + b).factorial :=
    Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add a b)
  apply (div_le_one (by positivity : (0 : ℝ) < (a + b).factorial)).mpr
  exact_mod_cast h

theorem real_natCast_pow (f : ArithmeticFunction ℕ) (k : ℕ) :
    (f : ArithmeticFunction ℝ) ^ k = (f ^ k : ArithmeticFunction ℕ) := by
  induction k with
  | zero => simp
  | succ k ih => simp only [pow_succ, ih, natCoe_mul]

noncomputable def boxWeight (B : Finset ℕ) (k : ℕ) : ArithmeticFunction ℝ :=
  dividedPower (primeBox B : ArithmeticFunction ℝ) k

theorem boxWeight_apply (B : Finset ℕ) (k n : ℕ) :
    boxWeight B k n = ((primeBox B ^ k) n : ℝ) / k.factorial := by
  simp [boxWeight, dividedPower_apply, real_natCast_pow]

theorem boxWeight_nonneg (B : Finset ℕ) (k n : ℕ) : 0 ≤ boxWeight B k n := by
  rw [boxWeight_apply]
  positivity

theorem boxWeight_le_one (B : Finset ℕ) (k n : ℕ) : boxWeight B k n ≤ 1 := by
  rw [boxWeight_apply]
  apply (div_le_one (by positivity : (0 : ℝ) < k.factorial)).mpr
  exact_mod_cast primeBox_pow_le_factorial B k n

theorem boxWeight_abs_le_one (B : Finset ℕ) (k n : ℕ) : |boxWeight B k n| ≤ 1 := by
  rw [abs_of_nonneg (boxWeight_nonneg B k n)]
  exact boxWeight_le_one B k n

theorem boxWeight_bounded_split (B : Finset ℕ) (a b : ℕ) :
    let left := ((a.factorial : ℝ) * b.factorial / (a + b).factorial) • boxWeight B a
    let right := boxWeight B b
    boxWeight B (a + b) = left * right ∧
      (∀ n, |left n| ≤ 1) ∧ (∀ n, |right n| ≤ 1) := by
  dsimp
  refine ⟨dividedPower_split _ a b, ?_, boxWeight_abs_le_one B b⟩
  intro n
  rw [smul_map, smul_eq_mul, abs_mul, abs_of_pos (factorial_ratio_pos a b)]
  exact mul_le_one₀ (factorial_ratio_le_one a b)
    (abs_nonneg _) (boxWeight_abs_le_one B a n)

end MathlibNt.SieveTheory.LiLiuPrereqWF
end

/- Source module MathlibNt.SieveTheory.LiLiuPrereqWFPrimeSquareMass. -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.PrimeSquareMass

open Finset
open scoped BigOperators

noncomputable def harmonicSum (T : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 T, (n : ℝ)⁻¹

def badModuli (T : ℕ) (R : Finset ℕ) : Finset ℕ :=
  (Icc 1 T).filter fun n => ∃ p ∈ R, p ^ 2 ∣ n

theorem sum_multiples_le (T d : ℕ) (hd : 0 < d)
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    ∑ n ∈ (Icc 1 T).filter (d ∣ ·), f n ≤
      ∑ m ∈ Icc 1 T, f (d * m) := by
  have hsub : (Icc 1 T).filter (d ∣ ·) ⊆ (Icc 1 T).image (d * ·) := by
    intro n hn
    rcases mem_filter.mp hn with ⟨hn, m, rfl⟩
    rcases mem_Icc.mp hn with ⟨hn1, hnT⟩
    apply mem_image.mpr
    refine ⟨m, mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · by_contra hm
      have : m = 0 := by omega
      simp [this] at hn1
    · exact (Nat.le_mul_of_pos_left m hd).trans hnT
  calc
    _ ≤ ∑ n ∈ (Icc 1 T).image (d * ·), f n :=
      sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hf n)
    _ = _ := sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd h)

theorem inv_totient_le_divisor_sum (n : ℕ) (hn : 0 < n) :
    (n.totient : ℝ)⁻¹ ≤ ∑ _d ∈ n.divisors, (n : ℝ)⁻¹ := by
  have hφ : 0 < n.totient := Nat.totient_pos.mpr hn
  have h : n ≤ n.divisors.card * n.totient := by
    calc
      n = ∑ d ∈ n.divisors, d.totient := (Nat.sum_totient n).symm
      _ ≤ ∑ _d ∈ n.divisors, n.totient :=
        sum_le_sum fun d hd =>
          Nat.le_of_dvd hφ (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
      _ = _ := by simp
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hφR : 0 < (n.totient : ℝ) := by exact_mod_cast hφ
  have hR : (n : ℝ) ≤ (n.divisors.card : ℝ) * n.totient := by exact_mod_cast h
  simp only [sum_const, nsmul_eq_mul]
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hφR hnR]
  simpa using hR

theorem sum_inv_totient_le_harmonic_sq (T : ℕ) :
    ∑ n ∈ Icc 1 T, (n.totient : ℝ)⁻¹ ≤ harmonicSum T ^ 2 := by
  have hdiv (n : ℕ) (hn : n ∈ Icc 1 T) :
      n.divisors = (Icc 1 T).filter (· ∣ n) := by
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    rcases mem_Icc.mp hn with ⟨hn1, hnT⟩
    constructor
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega),
        (Nat.le_of_dvd (by omega) hd).trans hnT⟩, hd⟩
    · rintro ⟨_, hd⟩
      exact ⟨hd, by omega⟩
  calc
    _ ≤ ∑ n ∈ Icc 1 T, ∑ _d ∈ n.divisors, (n : ℝ)⁻¹ :=
      sum_le_sum fun n hn => inv_totient_le_divisor_sum n (mem_Icc.mp hn).1
    _ = ∑ d ∈ Icc 1 T, ∑ n ∈ (Icc 1 T).filter (d ∣ ·), (n : ℝ)⁻¹ := by
      simp_rw [sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro n hn
      rw [hdiv n hn, sum_filter]
    _ ≤ ∑ d ∈ Icc 1 T, ∑ m ∈ Icc 1 T, ((d * m : ℕ) : ℝ)⁻¹ :=
      sum_le_sum fun d hd => sum_multiples_le T d (mem_Icc.mp hd).1
        (fun n => (n : ℝ)⁻¹) (fun n => by positivity)
    _ = harmonicSum T ^ 2 := by
      simp_rw [Nat.cast_mul, mul_inv, ← mul_sum]
      rw [← sum_mul, ← pow_two]
      rfl

theorem sum_inv_totient_multiples_le (T d : ℕ) (hd : 0 < d) :
    ∑ n ∈ (Icc 1 T).filter (d ∣ ·), (n.totient : ℝ)⁻¹ ≤
      (d.totient : ℝ)⁻¹ * harmonicSum T ^ 2 := by
  calc
    _ ≤ ∑ m ∈ Icc 1 T, ((d * m).totient : ℝ)⁻¹ :=
      sum_multiples_le T d hd (fun n => (n.totient : ℝ)⁻¹)
        (fun n => by positivity)
    _ ≤ ∑ m ∈ Icc 1 T, (d.totient : ℝ)⁻¹ * (m.totient : ℝ)⁻¹ := by
      apply sum_le_sum
      intro m hm
      have hdφ : (0 : ℝ) < d.totient := by
        exact_mod_cast Nat.totient_pos.mpr hd
      have hmφ : (0 : ℝ) < m.totient := by
        exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp hm).1
      have hmul : (d.totient : ℝ) * m.totient ≤ (d * m).totient := by
        exact_mod_cast Nat.totient_super_multiplicative d m
      simpa only [one_div, mul_inv] using
        one_div_le_one_div_of_le (mul_pos hdφ hmφ) hmul
    _ = (d.totient : ℝ)⁻¹ * ∑ m ∈ Icc 1 T, (m.totient : ℝ)⁻¹ :=
      (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_inv_totient_le_harmonic_sq T)
      (by positivity)

theorem badModuli_mass_le_totient_tail (T : ℕ) (R : Finset ℕ)
    (hR : ∀ p ∈ R, p.Prime) :
    ∑ n ∈ badModuli T R, (n.totient : ℝ)⁻¹ ≤
      (∑ p ∈ R, ((p ^ 2).totient : ℝ)⁻¹) * harmonicSum T ^ 2 := by
  calc
    _ = ∑ n ∈ Icc 1 T, if ∃ p ∈ R, p ^ 2 ∣ n then (n.totient : ℝ)⁻¹ else 0 :=
      sum_filter ..
    _ ≤ ∑ n ∈ Icc 1 T, ∑ p ∈ R, if p ^ 2 ∣ n then (n.totient : ℝ)⁻¹ else 0 := by
      apply sum_le_sum
      intro n _
      split_ifs with hn
      · obtain ⟨p, hp, hpn⟩ := hn
        have hsingle := single_le_sum (s := R) (a := p)
            (f := fun p => if p ^ 2 ∣ n then (n.totient : ℝ)⁻¹ else 0)
            (fun q _ => by split_ifs <;> positivity) hp
        rw [if_pos hpn] at hsingle
        exact hsingle
      · exact sum_nonneg fun p _ => by split_ifs <;> positivity
    _ = ∑ p ∈ R, ∑ n ∈ (Icc 1 T).filter (p ^ 2 ∣ ·), (n.totient : ℝ)⁻¹ := by
      rw [sum_comm]
      simp only [sum_filter]
    _ ≤ ∑ p ∈ R, ((p ^ 2).totient : ℝ)⁻¹ * harmonicSum T ^ 2 :=
      sum_le_sum fun p hp => sum_inv_totient_multiples_le T (p ^ 2)
        (pow_pos (hR p hp).pos _)
    _ = _ := (sum_mul ..).symm

theorem inv_totient_prime_sq_le {p : ℕ} (hp : p.Prime) :
    ((p ^ 2).totient : ℝ)⁻¹ ≤ 2 * ((p : ℝ) ^ 2)⁻¹ := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hφ : ((p ^ 2).totient : ℝ) = (p : ℝ) * (p - 1) := by
    rw [show p ^ 2 = p ^ (1 + 1) from rfl, Nat.totient_prime_pow_succ hp]
    simp only [pow_one, Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one]
  have hφpos : (0 : ℝ) < (p ^ 2).totient := by
    exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos 2)
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hφpos (by positivity)]
  rw [hφ]
  nlinarith

theorem badModuli_mass_le_prime_sq_tail (T : ℕ) (R : Finset ℕ)
    (hR : ∀ p ∈ R, p.Prime) :
    ∑ n ∈ badModuli T R, (n.totient : ℝ)⁻¹ ≤
      2 * (∑ p ∈ R, ((p : ℝ) ^ 2)⁻¹) * harmonicSum T ^ 2 := by
  refine (badModuli_mass_le_totient_tail T R hR).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [mul_sum]
  exact sum_le_sum fun p hp => inv_totient_prime_sq_le (hR p hp)

theorem sum_inv_sq_le_of_lower_bound (R : Finset ℕ) (u : ℝ) (hu : 0 < u)
    (hR : ∀ p ∈ R, u ≤ p) :
    ∑ p ∈ R, ((p : ℝ) ^ 2)⁻¹ ≤ 2 / u := by
  have hc : 1 ≤ ⌈u⌉₊ := Nat.one_le_ceil_iff.mpr hu
  have hsub : R ⊆ Ioo (⌈u⌉₊ - 1) (R.sup id + 1) := by
    intro p hp
    have hlo : ⌈u⌉₊ ≤ p := Nat.ceil_le.mpr (hR p hp)
    have hhi : p ≤ R.sup id := le_sup (f := id) hp
    exact mem_Ioo.mpr ⟨by omega, by omega⟩
  have hcut : ((⌈u⌉₊ - 1 : ℕ) : ℝ) + 1 = (⌈u⌉₊ : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hc
  calc
    _ ≤ ∑ p ∈ Ioo (⌈u⌉₊ - 1) (R.sup id + 1), ((p : ℝ) ^ 2)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
    _ ≤ 2 / (((⌈u⌉₊ - 1 : ℕ) : ℝ) + 1) := sum_Ioo_inv_sq_le _ _
    _ = 2 / (⌈u⌉₊ : ℝ) := by rw [hcut]
    _ ≤ 2 / u := div_le_div_of_nonneg_left (by norm_num) hu (Nat.le_ceil u)

theorem badModuli_mass_le_harmonic (T : ℕ) (R : Finset ℕ) (u : ℝ)
    (hu : 0 < u) (hprime : ∀ p ∈ R, p.Prime) (hlower : ∀ p ∈ R, u ≤ p) :
    ∑ n ∈ badModuli T R, (n.totient : ℝ)⁻¹ ≤
      (4 / u) * harmonicSum T ^ 2 := by
  calc
    _ ≤ 2 * (∑ p ∈ R, ((p : ℝ) ^ 2)⁻¹) * harmonicSum T ^ 2 :=
      badModuli_mass_le_prime_sq_tail T R hprime
    _ ≤ 2 * (2 / u) * harmonicSum T ^ 2 := by
      gcongr
      exact sum_inv_sq_le_of_lower_bound R u hu hlower
    _ = _ := by ring

theorem harmonicSum_nonneg (T : ℕ) : 0 ≤ harmonicSum T :=
  sum_nonneg fun n _ => by positivity

theorem harmonicSum_le_one_add_log (T : ℕ) :
    harmonicSum T ≤ 1 + Real.log T := by
  simpa only [harmonicSum, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
    Rat.cast_natCast] using harmonic_le_one_add_log T

theorem badModuli_mass_le_log (T : ℕ) (R : Finset ℕ) (u : ℝ)
    (hu : 0 < u) (hprime : ∀ p ∈ R, p.Prime) (hlower : ∀ p ∈ R, u ≤ p) :
    ∑ n ∈ badModuli T R, (n.totient : ℝ)⁻¹ ≤
      (4 / u) * (1 + Real.log T) ^ 2 := by
  refine (badModuli_mass_le_harmonic T R u hu hprime hlower).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (harmonicSum_nonneg T) (harmonicSum_le_one_add_log T) 2

end MathlibNt.SieveTheory.LiLiuPrereqWF.PrimeSquareMass
end

/- Source module MathlibNt.SieveTheory.LinearSieve.DimensionOneLowerFactor. -/
section
noncomputable section
namespace MathlibNt.SieveTheory.SwitchingPrinciple
open MeasureTheory intervalIntegral

noncomputable def jurkatRichertInnerIntegral (u : ℝ) : ℝ :=
  ∫ t in (2 : ℝ)..u - 1, Real.log (t - 1) / t

noncomputable def dimensionOneLowerLinearSieveFactor (s : ℝ) : ℝ :=
  (2 * Real.exp Real.eulerMascheroniConstant / s) *
    (Real.log (s - 1) +
      ∫ u in (3 : ℝ)..s - 1, jurkatRichertInnerIntegral u / u)

lemma continuousOn_jurkatRichertInnerIntegral_three_five :
    ContinuousOn jurkatRichertInnerIntegral (Set.Icc (3 : ℝ) 5) := by
  let f : ℝ → ℝ := fun t => Real.log (t - 1) / t
  have hf : IntervalIntegrable f volume 2 4 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div
    · apply ContinuousOn.log (continuousOn_id.sub continuousOn_const)
      intro t ht
      change t - 1 ≠ 0
      rw [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 4)] at ht
      linarith [ht.1]
    · exact continuousOn_id
    · intro t ht
      change t ≠ 0
      rw [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 4)] at ht
      linarith [ht.1]
  have hp : ContinuousOn (fun b => ∫ t in (2 : ℝ)..b, f t) (Set.Icc 2 4) := by
    have h := intervalIntegral.continuousOn_primitive_interval' (a := (2 : ℝ)) hf
      (by
        rw [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 4)]
        constructor <;> norm_num)
    simpa [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 4)] using h
  unfold jurkatRichertInnerIntegral
  change ContinuousOn (fun u => (∫ t in (2 : ℝ)..u - 1, f t)) (Set.Icc 3 5)
  apply hp.comp (continuousOn_id.sub continuousOn_const)
  intro u hu
  change 2 ≤ u - 1 ∧ u - 1 ≤ 4
  constructor <;> linarith [hu.1, hu.2]

theorem dimensionOneLowerLinearSieveFactor_continuousOn_four_six :
    ContinuousOn dimensionOneLowerLinearSieveFactor (Set.Icc (4 : ℝ) 6) := by
  have hinnerDiv : ContinuousOn
      (fun u : ℝ => jurkatRichertInnerIntegral u / u) (Set.Icc (3 : ℝ) 5) := by
    apply ContinuousOn.div continuousOn_jurkatRichertInnerIntegral_three_five
      continuousOn_id
    intro u hu
    change u ≠ 0
    linarith [hu.1]
  have hinnerInt : IntervalIntegrable
      (fun u : ℝ => jurkatRichertInnerIntegral u / u) volume 3 5 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (3 : ℝ) ≤ 5)]
    exact hinnerDiv
  have hprimitive : ContinuousOn
      (fun b : ℝ => ∫ u in (3 : ℝ)..b, jurkatRichertInnerIntegral u / u)
      (Set.Icc (3 : ℝ) 5) := by
    have h := intervalIntegral.continuousOn_primitive_interval' (a := (3 : ℝ))
      hinnerInt
      (by
        rw [Set.uIcc_of_le (by norm_num : (3 : ℝ) ≤ 5)]
        constructor <;> norm_num)
    simpa [Set.uIcc_of_le (by norm_num : (3 : ℝ) ≤ 5)] using h
  have houter : ContinuousOn
      (fun s : ℝ => ∫ u in (3 : ℝ)..s - 1, jurkatRichertInnerIntegral u / u)
      (Set.Icc (4 : ℝ) 6) := by
    apply hprimitive.comp (continuousOn_id.sub continuousOn_const)
    intro s hs
    change 3 ≤ s - 1 ∧ s - 1 ≤ 5
    constructor <;> linarith [hs.1, hs.2]
  have hlog : ContinuousOn (fun s : ℝ => Real.log (s - 1))
      (Set.Icc (4 : ℝ) 6) := by
    apply ContinuousOn.log (continuousOn_id.sub continuousOn_const)
    intro s hs
    change s - 1 ≠ 0
    linarith [hs.1]
  have hfactor : ContinuousOn dimensionOneLowerLinearSieveFactor
      (Set.Icc (4 : ℝ) 6) := by
    unfold dimensionOneLowerLinearSieveFactor
    apply (continuousOn_const.div continuousOn_id ?_).mul (hlog.add houter)
    intro s hs
    change s ≠ 0
    linarith [hs.1]
  exact hfactor

theorem dimensionOneLowerLinearSieveFactor_continuousAt_five :
    ContinuousAt dimensionOneLowerLinearSieveFactor 5 :=
  dimensionOneLowerLinearSieveFactor_continuousOn_four_six.continuousAt
    (Icc_mem_nhds (by norm_num) (by norm_num))

end MathlibNt.SieveTheory.SwitchingPrinciple
end

/- Source module MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiMainTermNormalization. -/
section
open MeasureTheory Set
open scoped Interval

namespace MathlibNt.SieveTheory.SuzukiMainTermNormalization

theorem hasDerivAt_log_div_log {D x : ℝ} (hx : x ≠ 0) (hlogx : Real.log x ≠ 0) :
    HasDerivAt (fun y : ℝ => Real.log D / Real.log y)
      (- Real.log D / (x * (Real.log x) ^ 2)) x := by
  convert ((hasDerivAt_const x (Real.log D)).div
    (Real.hasDerivAt_log hx) hlogx) using 1 <;> try rfl
  ring

theorem stieltjesMainTerm_changeOfVariables
    {D w z s σ : ℝ} {H : ℝ → ℝ}
    (hD : 1 < D) (hs : 0 < s) (hsσ : s ≤ σ)
    (hz : z = D ^ (1 / s)) (hw : w = D ^ (1 / σ))
    (hH : Continuous H) :
    (∫ x in w..z,
      H (Real.log D / Real.log x) *
        (Real.log z / (x * (Real.log x) ^ 2))) =
      (1 / s) * ∫ t in s..σ, H t := by
  have hσ : 0 < σ := hs.trans_le hsσ
  have hD0 : 0 < D := lt_trans (by norm_num) hD
  have hlogD : Real.log D ≠ 0 := ne_of_gt (Real.log_pos hD)
  have hzpos : 0 < z := by rw [hz]; positivity
  have hwpos : 0 < w := by rw [hw]; positivity
  have hlogz : Real.log z = Real.log D / s := by
    rw [hz, Real.log_rpow hD0]
    ring
  have hlogw : Real.log w = Real.log D / σ := by
    rw [hw, Real.log_rpow hD0]
    ring
  have hz1 : 1 < z := by
    rw [hz]
    exact Real.one_lt_rpow hD (by positivity)
  have hw1 : 1 < w := by
    rw [hw]
    exact Real.one_lt_rpow hD (by positivity)
  have hwz : w ≤ z := by
    rw [hw, hz]
    exact Real.rpow_le_rpow_of_exponent_le hD.le
      (one_div_le_one_div_of_le hs hsσ)
  let f : ℝ → ℝ := fun x => Real.log D / Real.log x
  let f' : ℝ → ℝ := fun x => - Real.log D / (x * (Real.log x) ^ 2)
  have hf : ∀ x ∈ [[w, z]], HasDerivAt f (f' x) x := by
    intro x hx
    have hxIcc : x ∈ Icc w z := by simpa [uIcc_of_le hwz] using hx
    have hx1 : 1 < x := hw1.trans_le hxIcc.1
    exact hasDerivAt_log_div_log (ne_of_gt (lt_trans (by norm_num) hx1))
      (ne_of_gt (Real.log_pos hx1))
  have hf' : ContinuousOn f' [[w, z]] := by
    intro x hx
    have hxIcc : x ∈ Icc w z := by simpa [uIcc_of_le hwz] using hx
    have hx1 : 1 < x := hw1.trans_le hxIcc.1
    have hx0 : x ≠ 0 := ne_of_gt (lt_trans (by norm_num) hx1)
    have hlogx : Real.log x ≠ 0 := ne_of_gt (Real.log_pos hx1)
    apply ContinuousAt.continuousWithinAt
    dsimp [f']
    exact continuousAt_const.div
      (continuousAt_id.mul ((Real.continuousAt_log hx0).pow 2))
      (mul_ne_zero hx0 (pow_ne_zero 2 hlogx))
  have hsubst := intervalIntegral.integral_comp_mul_deriv hf hf' hH
  have hfw : f w = σ := by
    dsimp [f]
    rw [hlogw]
    field_simp
  have hfz : f z = s := by
    dsimp [f]
    rw [hlogz]
    field_simp
  rw [hfw, hfz] at hsubst
  calc
    (∫ x in w..z,
        H (Real.log D / Real.log x) *
          (Real.log z / (x * (Real.log x) ^ 2))) =
        (-1 / s) * ∫ x in w..z, (H ∘ f) x * f' x := by
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro x hx
          dsimp [f, f']
          rw [hlogz]
          field_simp
    _ = (-1 / s) * ∫ t in σ..s, H t := by rw [hsubst]
    _ = (1 / s) * ∫ t in s..σ, H t := by
      rw [intervalIntegral.integral_symm]
      ring

end MathlibNt.SieveTheory.SuzukiMainTermNormalization
end

/- Source module MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiPowerCoordinates. -/
section
open Set

namespace MathlibNt.SieveTheory.SuzukiPowerCoordinates

theorem log_upper_endpoint
    {D s z : ℝ} (hD : 1 < D) (_hs : 0 < s)
    (hz : z = D ^ (1 / s)) :
    Real.log z = Real.log D / s := by
  have hD0 : 0 < D := zero_lt_one.trans hD
  rw [hz, Real.log_rpow hD0]
  ring

theorem log_lower_endpoint
    {D σ w : ℝ} (hD : 1 < D) (_hσ : 0 < σ)
    (hw : w = D ^ (1 / σ)) :
    Real.log w = Real.log D / σ := by
  exact log_upper_endpoint hD _hσ hw

theorem endpoints_order
    {D s σ w z : ℝ} (hD : 1 < D) (hs : 0 < s) (hsσ : s ≤ σ)
    (hz : z = D ^ (1 / s)) (hw : w = D ^ (1 / σ)) :
    1 < w ∧ w ≤ z := by
  have hσ : 0 < σ := hs.trans_le hsσ
  constructor
  · rw [hw]
    exact Real.one_lt_rpow hD (by positivity)
  · rw [hw, hz]
    exact Real.rpow_le_rpow_of_exponent_le hD.le
      (one_div_le_one_div_of_le hs hsσ)

theorem log_div_log_mem_Icc
    {D s σ w z x : ℝ} (hD : 1 < D) (hs : 0 < s) (hsσ : s ≤ σ)
    (hz : z = D ^ (1 / s)) (hw : w = D ^ (1 / σ))
    (hx : x ∈ Set.Icc w z) :
    Real.log D / Real.log x ∈ Set.Icc s σ := by
  have hσ : 0 < σ := hs.trans_le hsσ
  have hord := endpoints_order hD hs hsσ hz hw
  have hx1 : 1 < x := hord.1.trans_le hx.1
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hlogw : Real.log w = Real.log D / σ :=
    log_lower_endpoint hD hσ hw
  have hlogz : Real.log z = Real.log D / s :=
    log_upper_endpoint hD hs hz
  have hlogwx : Real.log w ≤ Real.log x :=
    Real.strictMonoOn_log.monotoneOn
      (zero_lt_one.trans hord.1) (zero_lt_one.trans hx1) hx.1
  have hlogxz : Real.log x ≤ Real.log z :=
    Real.strictMonoOn_log.monotoneOn
      (zero_lt_one.trans hx1)
      (zero_lt_one.trans (lt_of_lt_of_le hord.1 hord.2)) hx.2
  constructor
  · rw [le_div_iff₀ hlogx]
    rw [hlogz] at hlogxz
    simpa [mul_comm] using (le_div_iff₀ hs).mp hlogxz
  · rw [div_le_iff₀ hlogx]
    rw [hlogw] at hlogwx
    simpa [mul_comm] using (div_le_iff₀ hσ).mp hlogwx

theorem coordinate_at_upper
    {D s z : ℝ} (hD : 1 < D) (hs : 0 < s)
    (hz : z = D ^ (1 / s)) :
    Real.log D / Real.log z = s := by
  rw [log_upper_endpoint hD hs hz]
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hlogD0 : Real.log D ≠ 0 := ne_of_gt (Real.log_pos hD)
  field_simp

theorem coordinate_at_lower
    {D σ w : ℝ} (hD : 1 < D) (hσ : 0 < σ)
    (hw : w = D ^ (1 / σ)) :
    Real.log D / Real.log w = σ := by
  exact coordinate_at_upper hD hσ hw

end MathlibNt.SieveTheory.SuzukiPowerCoordinates
end

/- Source module MathlibNt.SieveTheory.LinearSieve.JurkatRichert.JurkatRichert1965ChenDelayFunctions. -/
section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

def delayInitial (A : ℝ) (b : Bool) : ℝ := if b then 0 else A

def delayStep (A : ℝ) : ℕ → Bool → ℝ → ℝ
  | 0, b, _ => delayInitial A b
  | n + 1, b, u => delayInitial A b +
      ∫ t in (2 : ℝ)..max 2 u, delayStep A n (!b) (t - 1) / max 1 (t - 1)

theorem delayStep_initial (A : ℝ) (n : ℕ) (b : Bool) {u : ℝ} (hu : u ≤ 2) :
    delayStep A n b u = delayInitial A b := by
  cases n <;> simp [delayStep, max_eq_left hu]

theorem continuous_delayStep (A : ℝ) (n : ℕ) (b : Bool) :
    Continuous (delayStep A n b) := by
  induction n generalizing b with
  | zero => exact continuous_const
  | succ n ih =>
    have hc : Continuous (fun t : ℝ =>
        delayStep A n (!b) (t - 1) / max 1 (t - 1)) :=
      ((ih (!b)).comp (continuous_id.sub continuous_const)).div
        (continuous_const.max (continuous_id.sub continuous_const))
        (fun t => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
    exact continuous_const.add
      ((intervalIntegral.continuous_primitive (fun a c => hc.intervalIntegrable a c) 2).comp
        (continuous_const.max continuous_id))

theorem delayStep_succ_eq (A : ℝ) (n : ℕ) (b : Bool) {u : ℝ}
    (hu : u ≤ (n : ℝ) + 2) :
    delayStep A (n + 1) b u = delayStep A n b u := by
  induction n generalizing b u with
  | zero =>
    rw [delayStep_initial A 1 b (by simpa using hu), delayStep_initial A 0 b (by simpa using hu)]
  | succ n ih =>
    simp only [delayStep]
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ≤ max 2 u := (uIcc_of_le (le_max_left 2 u) ▸ ht).2
    have hb : t - 1 ≤ (n : ℝ) + 2 := by
      have : max 2 u ≤ (n : ℝ) + 3 := max_le (by have := Nat.cast_nonneg (α := ℝ) n; linarith) (by
        push_cast at hu
        linarith)
      linarith
    change delayStep A (n + 1) (!b) (t - 1) / max 1 (t - 1) =
      delayStep A n (!b) (t - 1) / max 1 (t - 1)
    rw [ih (!b) hb]

theorem delayStep_eq_of_le (A : ℝ) {n m : ℕ} (hnm : n ≤ m)
    (b : Bool) {u : ℝ} (hu : u ≤ (n : ℝ) + 2) :
    delayStep A m b u = delayStep A n b u := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    rw [delayStep_succ_eq A m b (le_trans hu (by exact_mod_cast Nat.add_le_add_right hnm 2))]
    exact ih

def delayWeight (A : ℝ) (b : Bool) (u : ℝ) : ℝ :=
  delayStep A ⌈u⌉₊ b u

theorem delayWeight_eq_step (A : ℝ) (n : ℕ) (b : Bool) {u : ℝ}
    (hu : u ≤ (n : ℝ) + 2) :
    delayWeight A b u = delayStep A n b u := by
  unfold delayWeight
  rcases le_total n ⌈u⌉₊ with h | h
  · exact delayStep_eq_of_le A h b hu
  · exact (delayStep_eq_of_le A h b (by linarith [Nat.le_ceil u])).symm

theorem delayWeight_initial (A : ℝ) (b : Bool) {u : ℝ} (hu : u ≤ 2) :
    delayWeight A b u = delayInitial A b := by
  rw [delayWeight_eq_step A 0 b (by simpa using hu)]
  rfl

theorem continuous_delayWeight (A : ℝ) (b : Bool) :
    Continuous (delayWeight A b) := by
  rw [continuous_iff_continuousAt]
  intro u
  apply (continuous_delayStep A ⌈u⌉₊ b).continuousAt.congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds (by linarith [Nat.le_ceil u] :
    u < (⌈u⌉₊ : ℝ) + 2)] with v hv
  exact delayWeight_eq_step A ⌈u⌉₊ b hv.le

def delayIntegrand (A : ℝ) (b : Bool) (t : ℝ) : ℝ :=
  delayWeight A (!b) (t - 1) / max 1 (t - 1)

theorem continuous_delayIntegrand (A : ℝ) (b : Bool) :
    Continuous (delayIntegrand A b) :=
  ((continuous_delayWeight A (!b)).comp (continuous_id.sub continuous_const)).div
    (continuous_const.max (continuous_id.sub continuous_const))
    (fun _t => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))

theorem delayWeight_integral (A : ℝ) (b : Bool) {u : ℝ} (hu : 2 ≤ u) :
    delayWeight A b u = delayInitial A b + ∫ t in (2 : ℝ)..u, delayIntegrand A b t := by
  rw [delayWeight_eq_step A (⌈u⌉₊ + 1) b (by
    have := Nat.le_ceil u
    push_cast
    linarith), delayStep, max_eq_right hu]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ≤ u := (uIcc_of_le hu ▸ ht).2
  unfold delayIntegrand
  rw [delayWeight_eq_step A ⌈u⌉₊ (!b) (by linarith [Nat.le_ceil u])]

def delayFunction (A : ℝ) (b : Bool) (u : ℝ) : ℝ := delayWeight A b u / u

theorem mul_delayFunction (A : ℝ) (b : Bool) {u : ℝ} (hu : u ≠ 0) :
    u * delayFunction A b u = delayWeight A b u := by
  unfold delayFunction
  field_simp

theorem delayFunction_initial (A : ℝ) (b : Bool) {u : ℝ} (hu : u ≤ 2) :
    delayFunction A b u = delayInitial A b / u := by
  rw [delayFunction, delayWeight_initial A b hu]

theorem continuousOn_delayFunction (A : ℝ) (b : Bool) :
    ContinuousOn (delayFunction A b) (Ioi 0) :=
  (continuous_delayWeight A b).continuousOn.div continuousOn_id
    (fun _ hu => ne_of_gt hu)

theorem delayIntegrand_eq (A : ℝ) (b : Bool) {t : ℝ} (ht : 2 ≤ t) :
    delayIntegrand A b t = delayFunction A (!b) (t - 1) := by
  simp only [delayIntegrand, delayFunction, max_eq_right (by linarith : 1 ≤ t - 1)]

theorem delayFunction_integral_recurrence (A : ℝ) (b : Bool) {v u : ℝ}
    (hv : 2 ≤ v) (hvu : v ≤ u) :
    u * delayFunction A b u =
      v * delayFunction A b v + ∫ t in v..u, delayFunction A (!b) (t - 1) := by
  have hu : 2 ≤ u := hv.trans hvu
  rw [mul_delayFunction A b (by linarith), mul_delayFunction A b (by linarith),
    delayWeight_integral A b hu, delayWeight_integral A b hv]
  have hc := continuous_delayIntegrand A b
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 2 v) (hc.intervalIntegrable v u)
  have heq : (∫ t in v..u, delayIntegrand A b t) =
      ∫ t in v..u, delayFunction A (!b) (t - 1) := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact delayIntegrand_eq A b (hv.trans (uIcc_of_le hvu ▸ ht).1)
  rw [heq] at hadd
  linarith

theorem hasDerivAt_delayWeight (A : ℝ) (b : Bool) {u : ℝ} (hu : 2 < u) :
    HasDerivAt (delayWeight A b) (delayFunction A (!b) (u - 1)) u := by
  have hd := ((continuous_delayIntegrand A b).integral_hasStrictDerivAt 2 u).hasDerivAt
  rw [delayIntegrand_eq A b hu.le] at hd
  apply (hd.const_add (delayInitial A b)).congr_of_eventuallyEq
  filter_upwards [eventually_ge_nhds hu] with v hv
  exact delayWeight_integral A b hv

theorem hasDerivAt_mul_delayFunction (A : ℝ) (b : Bool) {u : ℝ} (hu : 2 < u) :
    HasDerivAt (fun x => x * delayFunction A b x)
      (delayFunction A (!b) (u - 1)) u := by
  apply (hasDerivAt_delayWeight A b hu).congr_of_eventuallyEq
  filter_upwards [eventually_ge_nhds hu] with v hv
  exact mul_delayFunction A b (by linarith)

theorem delayStep_nonneg {A : ℝ} (hA : 0 ≤ A) (n : ℕ) (b : Bool) (u : ℝ) :
    0 ≤ delayStep A n b u := by
  have hi : ∀ b, 0 ≤ delayInitial A b := by
    intro b
    cases b
    · exact hA
    · exact le_rfl
  induction n generalizing b u with
  | zero => exact hi b
  | succ n ih =>
    apply add_nonneg (hi b)
    apply intervalIntegral.integral_nonneg (le_max_left 2 u)
    intro t _
    exact div_nonneg (ih (!b) (t - 1)) (le_trans zero_le_one (le_max_left _ _))

theorem delayInitial_le_delayWeight {A : ℝ} (hA : 0 ≤ A) (b : Bool) (u : ℝ) :
    delayInitial A b ≤ delayWeight A b u := by
  rw [delayWeight_eq_step A (⌈u⌉₊ + 1) b (by
    push_cast
    linarith [Nat.le_ceil u])]
  change delayInitial A b ≤ delayInitial A b + _
  apply le_add_of_nonneg_right
  apply intervalIntegral.integral_nonneg (le_max_left 2 u)
  intro t _
  exact div_nonneg (delayStep_nonneg hA _ (!b) (t - 1))
    (le_trans zero_le_one (le_max_left _ _))

def jr1965DelayConstant : ℝ := 2 * Real.exp Real.eulerMascheroniConstant

def jr1965F : ℝ → ℝ := delayFunction jr1965DelayConstant false

def jr1965f : ℝ → ℝ := delayFunction jr1965DelayConstant true

theorem jr1965F_initial {u : ℝ} (hu : u ≤ 2) :
    jr1965F u = 2 * Real.exp Real.eulerMascheroniConstant / u := by
  simpa [jr1965F, jr1965DelayConstant, delayInitial] using
    delayFunction_initial jr1965DelayConstant false hu

theorem jr1965f_initial {u : ℝ} (hu : u ≤ 2) : jr1965f u = 0 := by
  simpa [jr1965f, delayInitial] using delayFunction_initial jr1965DelayConstant true hu

theorem continuousOn_jr1965F : ContinuousOn jr1965F (Ioi 0) :=
  continuousOn_delayFunction jr1965DelayConstant false

theorem continuousOn_jr1965f : ContinuousOn jr1965f (Ioi 0) :=
  continuousOn_delayFunction jr1965DelayConstant true

theorem jr1965F_integral_recurrence {v u : ℝ} (hv : 2 ≤ v) (hvu : v ≤ u) :
    u * jr1965F u = v * jr1965F v + ∫ t in v..u, jr1965f (t - 1) :=
  delayFunction_integral_recurrence jr1965DelayConstant false hv hvu

theorem jr1965f_integral_recurrence {v u : ℝ} (hv : 2 ≤ v) (hvu : v ≤ u) :
    u * jr1965f u = v * jr1965f v + ∫ t in v..u, jr1965F (t - 1) :=
  delayFunction_integral_recurrence jr1965DelayConstant true hv hvu

theorem hasDerivAt_mul_jr1965F {u : ℝ} (hu : 2 < u) :
    HasDerivAt (fun x => x * jr1965F x) (jr1965f (u - 1)) u :=
  hasDerivAt_mul_delayFunction jr1965DelayConstant false hu

theorem hasDerivAt_mul_jr1965f {u : ℝ} (hu : 2 < u) :
    HasDerivAt (fun x => x * jr1965f x) (jr1965F (u - 1)) u :=
  hasDerivAt_mul_delayFunction jr1965DelayConstant true hu

theorem jr1965F_pos {u : ℝ} (hu : 0 < u) : 0 < jr1965F u := by
  have hA : 0 < jr1965DelayConstant := by
    unfold jr1965DelayConstant
    positivity
  exact div_pos (lt_of_lt_of_le hA (delayInitial_le_delayWeight hA.le false u)) hu

theorem jr1965f_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ jr1965f u :=
  div_nonneg (delayStep_nonneg (by unfold jr1965DelayConstant; positivity) _ true u) hu.le

theorem jr1965F_eq_of_le_three {u : ℝ} (hu : u ≤ 3) :
    jr1965F u = 2 * Real.exp Real.eulerMascheroniConstant / u := by
  by_cases hsmall : u ≤ 2
  · exact jr1965F_initial hsmall
  have hlarge : 2 ≤ u := le_of_lt (lt_of_not_ge hsmall)
  have h := jr1965F_integral_recurrence le_rfl hlarge
  have hz : (∫ t in (2 : ℝ)..u, jr1965f (t - 1)) = 0 := by
    calc
      _ = ∫ _t in (2 : ℝ)..u, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        exact jr1965f_initial (by have := (uIcc_of_le hlarge ▸ ht).2; linarith)
      _ = 0 := by simp
  rw [hz, jr1965F_initial le_rfl] at h
  apply (eq_div_iff (by linarith : u ≠ 0)).2
  nlinarith

end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
end

/- Source module MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma1028CommonMajorant. -/
section
open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval

namespace Section10Lemma1028

set_option maxHeartbeats 800000 in
structure Proposition1020Xi (ξ : ℝ → ℝ) : Prop where
  continuous : Continuous ξ
  positive : ∀ s, 1 < s → 0 < ξ s
  equation : ∀ s, 1 < s → Real.exp (ξ s) - 1 = s * ξ s
  differentiableAt : ∀ s, 1 < s → DifferentiableAt ℝ ξ s
  etaSlopeLower : ∀ s, 1 < s → (1 / 2 : ℝ) < s - (s - 1) / ξ s

set_option maxHeartbeats 800000 in
theorem Proposition1020Xi.hasDerivAt
    {ξ : ℝ → ℝ} (hξ : Proposition1020Xi ξ) {s : ℝ} (hs : 1 < s) :
    HasDerivAt ξ (1 / (s - (s - 1) / ξ s)) s := by
  have hpos : 0 < ξ s := hξ.positive s hs
  have hne : ξ s ≠ 0 := ne_of_gt hpos
  have hqpos : 0 < s - (s - 1) / ξ s :=
    lt_trans (by norm_num : (0 : ℝ) < 1 / 2) (hξ.etaSlopeLower s hs)
  have hqne : s - (s - 1) / ξ s ≠ 0 := ne_of_gt hqpos
  have hd : HasDerivAt ξ (deriv ξ s) s := (hξ.differentiableAt s hs).hasDerivAt
  have heq :
      (fun u : ℝ => Real.exp (ξ u) - 1) =ᶠ[𝓝 s]
        (fun u : ℝ => u * ξ u) := by
    filter_upwards [Ioi_mem_nhds hs] with u hu
    exact hξ.equation u hu
  have hleft : HasDerivAt (fun u : ℝ => Real.exp (ξ u) - 1)
      (Real.exp (ξ s) * deriv ξ s) s :=
    hd.exp.sub_const 1
  have hright : HasDerivAt (fun u : ℝ => u * ξ u)
      (ξ s + s * deriv ξ s) s := by
    simpa only [Pi.mul_def, id_eq, one_mul] using
      (hasDerivAt_id s).mul hd
  have hderivEq : Real.exp (ξ s) * deriv ξ s = ξ s + s * deriv ξ s := by
    exact hleft.unique (hright.congr_of_eventuallyEq heq)
  have hsourceEq := hξ.equation s hs
  have hexp : Real.exp (ξ s) = s * ξ s + 1 := by linarith
  have hmul : (deriv ξ s) * (s * ξ s - (s - 1)) = ξ s := by
    rw [hexp] at hderivEq
    linear_combination hderivEq
  have hdenEq : s * ξ s - (s - 1) = ξ s * (s - (s - 1) / ξ s) := by
    field_simp [hne]
  have hdenNe : s * ξ s - (s - 1) ≠ 0 := by
    rw [hdenEq]
    exact mul_ne_zero hne hqne
  have hdform : deriv ξ s = ξ s / (s * ξ s - (s - 1)) := by
    apply (eq_div_iff hdenNe).2
    simpa only [mul_comm] using hmul
  apply hd.congr_deriv
  rw [hdform]
  field_simp [hne, hqne, hdenNe]

set_option maxHeartbeats 800000 in
theorem Proposition1020Xi.deriv_pos
    {ξ : ℝ → ℝ} (hξ : Proposition1020Xi ξ) {s : ℝ} (hs : 1 < s) :
    0 < deriv ξ s := by
  rw [(hξ.hasDerivAt hs).deriv]
  exact one_div_pos.mpr
    (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) (hξ.etaSlopeLower s hs))

set_option maxHeartbeats 800000 in
theorem proposition1020_secant_nonneg
    {ξ : ℝ → ℝ} (hξ : Proposition1020Xi ξ) {t s : ℝ}
    (ht : 2 ≤ t) (hts : t ≤ s) :
    0 ≤ ξ s - ξ t := by
  rcases hts.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨c, hc, hcderiv⟩ := exists_hasDerivAt_eq_slope
      ξ (deriv ξ) hlt hξ.continuous.continuousOn
      (fun u hu => (hξ.differentiableAt u (by linarith [hu.1, ht])).hasDerivAt)
    have hcPos : 0 < deriv ξ c := hξ.deriv_pos (by linarith [hc.1, ht])
    rw [hcderiv] at hcPos
    exact ((div_pos_iff_of_pos_right (sub_pos.mpr hlt)).mp hcPos).le

set_option maxHeartbeats 800000 in
noncomputable def xiPhase (ξ : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in (1 : ℝ)..s, ξ t

set_option maxHeartbeats 800000 in
theorem xiPhase_hasDerivAt
    {ξ : ℝ → ℝ} (hξ : Proposition1020Xi ξ) (s : ℝ) :
    HasDerivAt (xiPhase ξ) (ξ s) s := by
  exact (hξ.continuous.integral_hasStrictDerivAt 1 s).hasDerivAt

set_option maxHeartbeats 800000 in
noncomputable def logEnvelopeMinus
    (R ξ : ℝ → ℝ) (c : ℝ) (s : ℝ) : ℝ :=
  Real.log (R s) + xiPhase ξ s - c * s

set_option maxHeartbeats 800000 in
theorem lemma1028_logEnvelopeMinus_hasDerivAt
    {R ξ : ℝ → ℝ} (hξ : Proposition1020Xi ξ) {c s : ℝ}
    (hs : 0 < s) (hR : 0 < R s)
    (hDDE : HasDerivAt R (-(2 * R s + R (s - 1)) / s) s) :
    HasDerivAt (logEnvelopeMinus R ξ c)
      (-R (s - 1) / (s * R s) + ξ s - c - 2 / s) s := by
  have hlog := hDDE.log (ne_of_gt hR)
  have hphase := xiPhase_hasDerivAt hξ s
  have hlin : HasDerivAt (fun u : ℝ => c * u) c s :=
    by simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul c
  have hsum := hlog.add hphase |>.sub hlin
  have hcoeff :
      (-(2 * R s + R (s - 1)) / s) / R s + ξ s - c =
        -R (s - 1) / (s * R s) + ξ s - c - 2 / s := by
    field_simp [ne_of_gt hs, ne_of_gt hR]
    ring
  exact hsum.congr_deriv hcoeff

end Section10Lemma1028
end

/- Source module MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiEndpointScalarBounds. -/
section
namespace MathlibNt.SieveTheory

lemma caseI_endpoint_sigma11_normalization
    (K σ logσ logD logLog Δ : ℝ)
    (hlog : 0 < logD) (hll : 0 < logLog) (hσ : 0 < σ)
    (hscalar : K ^ 2 * σ ^ 3 * logσ * logLog ≤ logD ^ (1 - Δ))
    (hpowe : logD ^ (-Δ) * logD = logD ^ (1 - Δ)) :
    K ^ 2 * σ ^ 2 * logσ / logD ≤
      logD ^ (-Δ) / (logLog * σ) := by
  apply (div_le_div_iff₀ hlog (mul_pos hll hσ)).2
  calc
    K ^ 2 * σ ^ 2 * logσ * (logLog * σ) =
      K ^ 2 * σ ^ 3 * logσ * logLog := by ring
    _ ≤ logD ^ (1 - Δ) := hscalar
    _ = logD ^ (-Δ) * logD := hpowe.symm

end MathlibNt.SieveTheory
end

/- Source module MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma1028FirstCrossing. -/
section
open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval

namespace Section10Lemma1028FirstCrossing

set_option maxHeartbeats 800000 in
noncomputable def normalizedMinusBase
    (R ξ : ℝ → ℝ) (s : ℝ) : ℝ :=
  -R (s - 1) / (s * R s) + ξ s - 2 / s

set_option maxHeartbeats 800000 in
structure FirstCrossingDDEApparatus (R : ℝ → ℝ) (β : ℝ) where
  adjoint : ℝ → ℝ
  beta_ge_one : 1 ≤ β
  continuous : ContinuousOn R (Ioi (β - 1))
  positive : ∀ s, β - 1 < s → 0 < R s
  original_dde : ∀ s, β < s →
    HasDerivAt R (-(2 * R s + R (s - 1)) / s) s
  adjoint_positive : ∀ s, β ≤ s → 0 < adjoint s
  adjoint_dde : ∀ s, 0 < s →
    HasDerivAt (fun u => u * adjoint u)
      (2 * adjoint s + adjoint (s + 1)) s
  pairing_zero : ∀ s, β < s →
    s * adjoint s * R s = ∫ t in s - 1..s, adjoint (t + 1) * R t

set_option maxHeartbeats 800000 in
structure Section10CommonMajorant (R : ℝ → ℝ) where
  xi : ℝ → ℝ
  cMinus : ℝ
  cutoff : ℝ
  A : ℝ
  four_le_cutoff : 4 ≤ cutoff
  one_le_A : 1 ≤ A
  majorizes_log : ∀ s, cutoff ≤ s →
    (1 / A) * Real.log (Real.exp 1 * s) ≤ xi s - cMinus - 2 / s
  envelope_slope_nonpos : ∀ s, cutoff ≤ s →
    -(R (s - 1)) + s * (xi s - cMinus - 2 / s) * R s ≤ 0

end Section10Lemma1028FirstCrossing
end

/- Source module MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiFiniteAbel. -/
section
namespace MathlibNt.SieveTheory.LinearSieve

open scoped BigOperators

def finiteNodeAtomSum {α A : Type*} [CommRing A]
    (R g : α → A) : List α → A
  | x :: y :: xs => (R x - R y) * g x + finiteNodeAtomSum R g (y :: xs)
  | _ => 0

def finiteNodeVariationSum {α A : Type*} [CommRing A]
    (R g : α → A) : List α → A
  | x :: y :: xs => R y * (g y - g x) + finiteNodeVariationSum R g (y :: xs)
  | _ => 0

theorem finiteNodeAbel {α A : Type*} [CommRing A]
    (R g : α → A) (w z : α) (interior : List α) :
    finiteNodeAtomSum R g (w :: interior ++ [z]) =
      R w * g w - R z * g z +
        finiteNodeVariationSum R g (w :: interior ++ [z]) := by
  induction interior generalizing w with
  | nil =>
      simp [finiteNodeAtomSum, finiteNodeVariationSum]
      ring
  | cons x xs ih =>
      simp only [List.cons_append]
      rw [finiteNodeAtomSum, finiteNodeVariationSum]
      have htail := ih x
      simp only [List.cons_append] at htail
      rw [htail]
      ring

def finiteNodeStieltjesSum {α A : Type*} [CommRing A]
    (F g : α → A) : List α → A
  | x :: y :: xs => g x * (F x - F y) + finiteNodeStieltjesSum F g (y :: xs)
  | _ => 0

theorem finiteNodeStieltjesSum_eq_atomSum {α A : Type*} [CommRing A]
    (F g : α → A) (nodes : List α) :
    finiteNodeStieltjesSum F g nodes = finiteNodeAtomSum F g nodes := by
  induction nodes with
  | nil => rfl
  | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys =>
          rw [finiteNodeStieltjesSum, finiteNodeAtomSum, ih]
          ring

theorem finiteNodeVariationSum_add {α A : Type*} [CommRing A]
    (F E g : α → A) (nodes : List α) :
    finiteNodeVariationSum (fun x => F x + E x) g nodes =
      finiteNodeVariationSum F g nodes + finiteNodeVariationSum E g nodes := by
  induction nodes with
  | nil => simp [finiteNodeVariationSum]
  | cons x xs ih =>
      cases xs with
      | nil => simp [finiteNodeVariationSum]
      | cons y ys =>
          rw [finiteNodeVariationSum, finiteNodeVariationSum,
            finiteNodeVariationSum, ih]
          ring

noncomputable def finiteNodeLogRatio (z x : ℝ) : ℝ :=
  Real.log z / Real.log x

noncomputable def finiteNodeMainRatioSum
    (z : ℝ) (g : ℝ → ℝ) (nodes : List ℝ) : ℝ :=
  finiteNodeStieltjesSum (finiteNodeLogRatio z) g nodes

theorem finiteNodeMainRatio_boundary_variation
    (w u z : ℝ) (interior : List ℝ) (g : ℝ → ℝ) :
    finiteNodeLogRatio z w * g w - finiteNodeLogRatio z u * g u +
        finiteNodeVariationSum (finiteNodeLogRatio z) g
          (w :: interior ++ [u]) =
      finiteNodeMainRatioSum z g (w :: interior ++ [u]) := by
  rw [finiteNodeMainRatioSum, finiteNodeStieltjesSum_eq_atomSum,
    finiteNodeAbel]

theorem finiteNodeAbel_mainRatio_errorVariation
    (R E g : ℝ → ℝ) (w u z : ℝ) (interior : List ℝ)
    (hR : ∀ x, R x = finiteNodeLogRatio z x + E x) :
    finiteNodeAtomSum R g (w :: interior ++ [u]) =
      finiteNodeMainRatioSum z g (w :: interior ++ [u]) +
        (E w * g w - E u * g u +
          finiteNodeVariationSum E g (w :: interior ++ [u])) := by
  let M : ℝ → ℝ := finiteNodeLogRatio z
  have hfun : R = fun x => M x + E x := by
    funext x
    exact hR x
  calc
    finiteNodeAtomSum R g (w :: interior ++ [u]) =
        R w * g w - R u * g u +
          finiteNodeVariationSum R g (w :: interior ++ [u]) :=
      finiteNodeAbel R g w u interior
    _ = (M w * g w - M u * g u +
          finiteNodeVariationSum M g (w :: interior ++ [u])) +
        (E w * g w - E u * g u +
          finiteNodeVariationSum E g (w :: interior ++ [u])) := by
      rw [hfun, finiteNodeVariationSum_add]
      ring
    _ = finiteNodeMainRatioSum z g (w :: interior ++ [u]) +
        (E w * g w - E u * g u +
          finiteNodeVariationSum E g (w :: interior ++ [u])) := by
      rw [finiteNodeMainRatio_boundary_variation]

theorem finiteNodeVariationSum_mono_of_pairwise
    {α : Type*} (E B g : α → ℝ) (nodes : List α)
    (h : nodes.Pairwise (fun x y => E y * (g y - g x) ≤ B y * (g y - g x))) :
    finiteNodeVariationSum E g nodes ≤ finiteNodeVariationSum B g nodes := by
  induction nodes with
  | nil => rfl
  | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys =>
          rw [finiteNodeVariationSum, finiteNodeVariationSum]
          exact add_le_add ((List.pairwise_cons.mp h).1 y (by simp))
            (ih (List.pairwise_cons.mp h).2)

theorem finiteNodeVariationSum_smul_left
    {α : Type*} (C : ℝ) (B g : α → ℝ) (nodes : List α) :
    finiteNodeVariationSum (fun x => C * B x) g nodes =
      C * finiteNodeVariationSum B g nodes := by
  induction nodes with
  | nil => simp [finiteNodeVariationSum]
  | cons x xs ih =>
      cases xs with
      | nil => simp [finiteNodeVariationSum]
      | cons y ys =>
          rw [finiteNodeVariationSum, finiteNodeVariationSum, ih]
          ring

theorem finiteNodeAtomSum_le_telescope
    {α : Type*} (R g t : α → ℝ) (C : ℝ) (w z : α) (interior : List α)
    (h : (w :: interior ++ [z]).Pairwise
      (fun x y => (R x - R y) * g x ≤ C * (t x - t y))) :
    finiteNodeAtomSum R g (w :: interior ++ [z]) ≤ C * (t w - t z) := by
  induction interior generalizing w with
  | nil => simpa [finiteNodeAtomSum] using h
  | cons x xs ih =>
      simp only [List.cons_append] at h ⊢
      have hfirst := (List.pairwise_cons.mp h).1 x (by simp)
      have htail := ih x (List.pairwise_cons.mp h).2
      change (R w - R x) * g w + finiteNodeAtomSum R g (x :: xs ++ [z]) ≤
        C * (t w - t z)
      calc
        (R w - R x) * g w + finiteNodeAtomSum R g (x :: xs ++ [z]) ≤
            C * (t w - t x) + C * (t x - t z) := add_le_add hfirst htail
        _ = C * (t w - t z) := by ring

end MathlibNt.SieveTheory.LinearSieve
end

/- Source module MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiFiniteContinuousLayers. -/
section
namespace MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers

open MeasureTheory intervalIntegral
open scoped Interval

def sourceEpsilon (n : ℕ) : ℕ := n % 2

@[simp] theorem sourceEpsilon_even {n : ℕ} (h : Even n) : sourceEpsilon n = 0 := by
  exact Nat.even_iff.mp h

noncomputable def dPowDensity (κ t : ℝ) : ℝ := κ * t ^ (κ - 1)

def baseLower (β s : ℝ) : ℝ := min s (β + 1)

def recursionLower (β s : ℝ) (n : ℕ) : ℝ :=
  min (max s (β + sourceEpsilon n)) (β + n)

noncomputable def suzukiLayer (κ β : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, s => (s ^ κ)⁻¹ *
      ∫ t in baseLower β s..(β + 1), dPowDensity κ t
  | n + 2, s => (s ^ κ)⁻¹ *
      ∫ t in recursionLower β s (n + 2)..(β + (n + 2)),
        suzukiLayer κ β (n + 1) (t - 1) * dPowDensity κ t

noncomputable def suzukiLayerNumerator (κ β : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, s => ∫ t in baseLower β s..(β + 1), dPowDensity κ t
  | n + 2, s =>
      ∫ t in recursionLower β s (n + 2)..(β + (n + 2)),
        suzukiLayer κ β (n + 1) (t - 1) * dPowDensity κ t

noncomputable def finiteSourceLayer (κ β : ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N,
    if n % 2 = N % 2 then suzukiLayer κ β n s else 0

theorem suzukiLayer_one (κ β s : ℝ) :
    suzukiLayer κ β 1 s = (s ^ κ)⁻¹ *
      ∫ t in baseLower β s..(β + 1), dPowDensity κ t := rfl

theorem suzukiLayer_succ_succ (κ β s : ℝ) (n : ℕ) :
    suzukiLayer κ β (n + 2) s = (s ^ κ)⁻¹ *
      ∫ t in recursionLower β s (n + 2)..(β + (n + 2)),
        suzukiLayer κ β (n + 1) (t - 1) * dPowDensity κ t := rfl

theorem suzukiLayerNumerator_one (κ β s : ℝ) :
    suzukiLayerNumerator κ β 1 s =
      ∫ t in baseLower β s..(β + 1), dPowDensity κ t := rfl

theorem suzukiLayerNumerator_succ_succ (κ β s : ℝ) (n : ℕ) :
    suzukiLayerNumerator κ β (n + 2) s =
      ∫ t in recursionLower β s (n + 2)..(β + (n + 2)),
        suzukiLayer κ β (n + 1) (t - 1) * dPowDensity κ t := rfl

theorem suzukiLayer_eq_inv_rpow_mul_numerator (κ β : ℝ) (n : ℕ) (s : ℝ) :
    suzukiLayer κ β n s =
      (s ^ κ)⁻¹ * suzukiLayerNumerator κ β n s := by
  cases n with
  | zero => simp [suzukiLayer, suzukiLayerNumerator]
  | succ n =>
      cases n with
      | zero => rfl
      | succ n => rfl

theorem rpow_mul_suzukiLayer_of_ne (κ β : ℝ) (n : ℕ) (s : ℝ)
    (hs : s ^ κ ≠ 0) :
    s ^ κ * suzukiLayer κ β n s = suzukiLayerNumerator κ β n s := by
  rw [suzukiLayer_eq_inv_rpow_mul_numerator]
  field_simp

theorem rpow_mul_suzukiLayer (κ β : ℝ) (n : ℕ) {s : ℝ} (hs : 0 < s) :
    s ^ κ * suzukiLayer κ β n s = suzukiLayerNumerator κ β n s := by
  exact rpow_mul_suzukiLayer_of_ne κ β n s
    (ne_of_gt (Real.rpow_pos_of_pos hs κ))

@[simp] theorem baseLower_eq_upper {β s : ℝ} (hs : β + 1 ≤ s) :
    baseLower β s = β + 1 := by simp [baseLower, hs]

@[simp] theorem recursionLower_eq_upper {β s : ℝ} {n : ℕ}
    (hs : β + n ≤ s) : recursionLower β s n = β + n := by
  simp [recursionLower, hs]

theorem suzukiLayerNumerator_eq_zero_of_le (κ β : ℝ) (n : ℕ) {s : ℝ}
    (hs : β + n ≤ s) : suzukiLayerNumerator κ β n s = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
      cases n with
      | zero =>
          have hs' : β + 1 ≤ s := by norm_num at hs ⊢; exact hs
          rw [suzukiLayerNumerator_one, baseLower_eq_upper hs']
          exact intervalIntegral.integral_same
      | succ n =>
          have hlower : recursionLower β s (n + 2) = β + ((n : ℝ) + 2) := by
            simpa only [Nat.cast_add, Nat.cast_ofNat] using
              (recursionLower_eq_upper (β := β) (s := s) (n := n + 2) hs)
          rw [suzukiLayerNumerator_succ_succ, hlower]
          exact intervalIntegral.integral_same

theorem suzukiLayer_eq_zero_of_le (κ β : ℝ) (n : ℕ) {s : ℝ}
    (hs : β + n ≤ s) : suzukiLayer κ β n s = 0 := by
  rw [suzukiLayer_eq_inv_rpow_mul_numerator,
    suzukiLayerNumerator_eq_zero_of_le κ β n hs, mul_zero]

end MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
end

/- Source module MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiFixedGapRpowMargin. -/
section
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

lemma fixedGap_rpow_margin
    {gap M : ℝ} (hgap0 : 0 < gap) (hgap1 : gap < 1) (hM : 4 ≤ M) :
    (1 - 1 / (M + 2)) ^ (gap / 2) < 1 - gap / (4 * M) := by
  let base : ℝ := 1 - 1 / (M + 2)
  let exponent : ℝ := gap / 2
  have hMpos : 0 < M := by linarith
  have hMp2 : 0 < M + 2 := by linarith
  have hbase0 : 0 < base := by
    dsimp [base]
    exact sub_pos.mpr ((div_lt_one hMp2).mpr (by linarith))
  have hexponent0 : 0 ≤ exponent := by dsimp [exponent]; positivity
  have hexponent1 : exponent ≤ 1 := by dsimp [exponent]; linarith
  have hamgm := Real.geom_mean_le_arith_mean2_weighted
    hexponent0 (sub_nonneg.mpr hexponent1) hbase0.le (by norm_num : (0 : ℝ) ≤ 1)
    (show exponent + (1 - exponent) = 1 by ring)
  have hlinear : base ^ exponent ≤ 1 - gap / (2 * (M + 2)) := by
    simp only [Real.one_rpow, mul_one] at hamgm
    dsimp [base, exponent] at hamgm ⊢
    convert hamgm using 1; field_simp [ne_of_gt hMp2]; ring
  have hstrict : 1 - gap / (2 * (M + 2)) < 1 - gap / (4 * M) := by
    rw [sub_lt_sub_iff_left]
    rw [div_lt_div_iff₀ (mul_pos (by norm_num) hMpos) (mul_pos (by norm_num) hMp2)]
    nlinarith
  simpa [base, exponent] using hlinear.trans_lt hstrict

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end

/- Source module MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma1017Comparison. -/
section
open Set MeasureTheory intervalIntegral
open scoped Interval

namespace Section10Lemma1017Comparison

set_option maxHeartbeats 800000 in
noncomputable def adjointPlus (s : ℝ) : ℝ := s ^ 2 - 2 * s + 1 / 2

set_option maxHeartbeats 800000 in
def adjointMinus (_s : ℝ) : ℝ := 1

set_option maxHeartbeats 800000 in
theorem adjointPlus_pos {s : ℝ} (hs : 2 ≤ s) : 0 < adjointPlus s := by
  dsimp [adjointPlus]
  nlinarith [sq_nonneg (s - 1)]

set_option maxHeartbeats 800000 in
structure SignedPQData (P Q : ℝ → ℝ) : Prop where
  continuousP : Continuous P
  continuousQ : Continuous Q
  positiveQ : ∀ s, 0 < s → 0 < Q s
  ddeP : ∀ s, 3 < s →
    HasDerivAt P (-(2 * P s - P (s - 1)) / s) s
  ddeQ : ∀ s, 3 < s →
    HasDerivAt Q (-(2 * Q s + Q (s - 1)) / s) s
  pairingP_zero : ∀ s, 3 ≤ s →
    s * adjointMinus s * P s +
      (∫ t in s - 1..s, adjointMinus (t + 1) * P t) = 0
  pairingQ_zero : ∀ s, 3 ≤ s →
    s * adjointPlus s * Q s -
      (∫ t in s - 1..s, adjointPlus (t + 1) * Q t) = 0

set_option maxHeartbeats 800000 in
theorem strict_adjoint_window
    {Q : ℝ → ℝ} (hQ : Continuous Q) (hQpos : ∀ t, 0 < t → 0 < Q t)
    {s : ℝ} (hs : 3 ≤ s) :
    adjointPlus s * (∫ t in s - 1..s, Q t) <
      ∫ t in s - 1..s, adjointPlus (t + 1) * Q t := by
  let g : ℝ → ℝ := fun t => (adjointPlus (t + 1) - adjointPlus s) * Q t
  have hcont : ContinuousOn g (Icc (s - 1) s) := by
    dsimp [g, adjointPlus]
    fun_prop
  have hnonneg : ∀ t ∈ Ioc (s - 1) s, 0 ≤ g t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hdiff : 0 ≤ adjointPlus (t + 1) - adjointPlus s := by
      have h₁ : 0 ≤ t - (s - 1) := by linarith [ht.1]
      have h₂ : 0 ≤ t + (s - 1) := by linarith [ht.1]
      dsimp [adjointPlus]
      nlinarith [mul_nonneg h₁ h₂]
    exact mul_nonneg hdiff (hQpos t ht0).le
  have hc_mem : s - 1 / 2 ∈ Icc (s - 1) s := by constructor <;> linarith
  have hc_pos : 0 < g (s - 1 / 2) := by
    apply mul_pos
    · dsimp [adjointPlus]
      nlinarith
    · apply hQpos
      linarith
  have hgap : 0 < ∫ t in s - 1..s, g t :=
    intervalIntegral.integral_pos (by linarith) hcont hnonneg
      ⟨s - 1 / 2, hc_mem, hc_pos⟩
  have hQint : IntervalIntegrable Q volume (s - 1) s := hQ.intervalIntegrable _ _
  have hWint : IntervalIntegrable (fun t => adjointPlus (t + 1) * Q t)
      volume (s - 1) s := by
    apply Continuous.intervalIntegrable
    dsimp [adjointPlus]
    fun_prop
  have heq :
      (∫ t in s - 1..s, g t) =
        (∫ t in s - 1..s, adjointPlus (t + 1) * Q t) -
          adjointPlus s * (∫ t in s - 1..s, Q t) := by
    rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_sub hWint (hQint.const_mul (adjointPlus s))]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [g]
    ring
  rw [heq] at hgap
  linarith

set_option maxHeartbeats 800000 in
theorem claim10_18_one_step_strict
    {P Q : ℝ → ℝ} (h : SignedPQData P Q) {ρ s : ℝ}
    (hρ : 0 < ρ) (hs : 3 ≤ s)
    (hwindow : ∀ t ∈ Icc (s - 1) s, |P t| ≤ ρ * Q t) :
    |P s| < ρ * Q s := by
  have hs0 : 0 < s := by linarith
  have hq : 0 < adjointPlus s := adjointPlus_pos (by linarith)
  have hQint : IntervalIntegrable Q volume (s - 1) s := h.continuousQ.intervalIntegrable _ _
  have hPint : IntervalIntegrable P volume (s - 1) s := h.continuousP.intervalIntegrable _ _
  have habsint : IntervalIntegrable (fun t => |P t|) volume (s - 1) s := hPint.norm
  have hrQint : IntervalIntegrable (fun t => ρ * Q t) volume (s - 1) s := hQint.const_mul ρ
  have hmono : (∫ t in s - 1..s, |P t|) ≤ ρ * (∫ t in s - 1..s, Q t) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by linarith) habsint hrQint hwindow
  have habs : |∫ t in s - 1..s, P t| ≤ ∫ t in s - 1..s, |P t| :=
    intervalIntegral.abs_integral_le_integral_abs (by linarith)
  have hQstrict := strict_adjoint_window h.continuousQ h.positiveQ hs
  have hQpair := h.pairingQ_zero s hs
  have hQwindow : (∫ t in s - 1..s, Q t) < s * Q s := by
    have hw : (∫ t in s - 1..s, adjointPlus (t + 1) * Q t) =
        s * adjointPlus s * Q s := by linarith
    rw [hw] at hQstrict
    nlinarith
  have hPpair := h.pairingP_zero s hs
  simp only [adjointMinus, one_mul, mul_one] at hPpair
  have hPeq : s * |P s| = |∫ t in s - 1..s, P t| := by
    have heq : s * P s = -(∫ t in s - 1..s, P t) := by linarith
    calc
      s * |P s| = |s * P s| := by rw [abs_mul, abs_of_pos hs0]
      _ = |∫ t in s - 1..s, P t| := by rw [heq, abs_neg]
  have hchain : s * |P s| < ρ * (s * Q s) := by
    rw [hPeq]
    calc
      |∫ t in s - 1..s, P t| ≤ ∫ t in s - 1..s, |P t| := habs
      _ ≤ ρ * (∫ t in s - 1..s, Q t) := hmono
      _ < ρ * (s * Q s) := mul_lt_mul_of_pos_left hQwindow hρ
  exact (mul_lt_mul_iff_right₀ hs0).mp (by simpa only [mul_left_comm ρ s] using hchain)

set_option maxHeartbeats 800000 in
theorem compact_eta_extraction
    {P Q : ℝ → ℝ} (hP : Continuous P) (hQ : Continuous Q)
    {a b : ℝ} (hab : a ≤ b) (hQpos : ∀ s ∈ Icc a b, 0 < Q s)
    (hpoint : ∀ s ∈ Icc a b, |P s| < Q s) :
    ∃ η : ℝ, 0 ≤ η ∧ η < 1 ∧
      ∀ s ∈ Icc a b, |P s| ≤ η * Q s := by
  let r : ℝ → ℝ := fun s => |P s| / Q s
  have hrcont : ContinuousOn r (Icc a b) := by
    apply ContinuousOn.div hP.abs.continuousOn hQ.continuousOn
    intro s hs
    exact ne_of_gt (hQpos s hs)
  have hne : (Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
  obtain ⟨x, hx, hxmax⟩ := isCompact_Icc.exists_isMaxOn hne hrcont
  refine ⟨r x, ?_, ?_, ?_⟩
  · exact div_nonneg (abs_nonneg _) (hQpos x hx).le
  · exact (div_lt_one (hQpos x hx)).mpr (hpoint x hx)
  · intro s hs
    have hrs : r s ≤ r x := hxmax hs
    exact (div_le_iff₀ (hQpos s hs)).mp hrs

set_option maxHeartbeats 800000 in
theorem compact_eta_and_one_step
    {P Q : ℝ → ℝ} (h : SignedPQData P Q) {a : ℝ} (ha : 4 ≤ a)
    (hpoint : ∀ t ∈ Icc (a - 1) a, |P t| < Q t) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      (∀ t ∈ Icc (a - 1) a, |P t| ≤ η * Q t) ∧
      |P a| < η * Q a := by
  obtain ⟨η₀, hη₀, hη₀1, hseed₀⟩ := compact_eta_extraction
    h.continuousP h.continuousQ (by linarith)
    (fun t ht => h.positiveQ t (by linarith [ht.1])) hpoint
  let η : ℝ := (η₀ + 1) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  have hη1 : η < 1 := by dsimp [η]; linarith
  have hseed : ∀ t ∈ Icc (a - 1) a, |P t| ≤ η * Q t := by
    intro t ht
    have hQt := h.positiveQ t (by linarith [ht.1])
    have hη₀η : η₀ ≤ η := by dsimp [η]; linarith
    exact (hseed₀ t ht).trans (mul_le_mul_of_nonneg_right hη₀η hQt.le)
  exact ⟨η, hη, hη1, hseed, claim10_18_one_step_strict h hη (by linarith) hseed⟩

end Section10Lemma1017Comparison
end

/- Source module MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma142InfiniteTail. -/
section
open scoped BigOperators

namespace MathlibNt.SieveTheory

theorem suzuki_lemma14_2_infinite_tail
    (x : ℝ) (M : ℕ) (hx : 0 ≤ x) :
    x ^ M / M.factorial ≤
        (∑' n : ℕ, if M ≤ n then x ^ n / n.factorial else 0) ∧
      (∑' n : ℕ, if M ≤ n then x ^ n / n.factorial else 0) ≤
        x ^ M / M.factorial * Real.exp x := by
  let term : ℕ → ℝ := fun n => x ^ n / n.factorial
  let s : Set ℕ := {n | M ≤ n}
  let e : ℕ ≃ s :=
    { toFun := fun k => ⟨M + k, Nat.le_add_right M k⟩
      invFun := fun n => n.1 - M
      left_inv := by
        intro k
        simp
      right_inv := by
        intro n
        apply Subtype.ext
        exact Nat.add_sub_of_le n.2 }
  have htail :
      (∑' n : ℕ, if M ≤ n then term n else 0) =
        ∑' k : ℕ, term (M + k) := by
    calc
      (∑' n : ℕ, if M ≤ n then term n else 0) =
          ∑' n : ℕ, s.indicator term n := by
            congr 1
            funext n
            classical
            by_cases h : M ≤ n <;> simp [s, h]
      _ = ∑' n : s, term n := (tsum_subtype s term).symm
      _ = ∑' k : ℕ, term (e k) :=
        (e.tsum_eq (fun n : s => term n.1)).symm
      _ = ∑' k : ℕ, term (M + k) := by
        congr 1
  have hterm : Summable term := Real.summable_pow_div_factorial x
  have hshift : Summable (fun k : ℕ => term (M + k)) :=
    hterm.comp_injective (fun _ _ h => Nat.add_left_cancel h)
  have hfactorial (k : ℕ) :
      (M.factorial : ℝ) * k.factorial ≤ (M + k).factorial := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos (M + k))
      (Nat.factorial_mul_factorial_dvd_factorial_add M k)
  have hpoint (k : ℕ) :
      term (M + k) ≤ (x ^ M / M.factorial) * (x ^ k / k.factorial) := by
    change x ^ (M + k) / (M + k).factorial ≤
      (x ^ M / M.factorial) * (x ^ k / k.factorial)
    rw [pow_add, div_mul_div_comm]
    apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < (M + k).factorial)
      (by positivity : (0 : ℝ) < M.factorial * k.factorial)).2
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_left (hfactorial k)
        (mul_nonneg (pow_nonneg hx M) (pow_nonneg hx k))
  have hexp : HasSum (fun k : ℕ => x ^ k / k.factorial) (Real.exp x) := by
    simpa [Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp x)
  have hscaled :
      HasSum (fun k : ℕ => (x ^ M / M.factorial) * (x ^ k / k.factorial))
        (x ^ M / M.factorial * Real.exp x) :=
    hexp.mul_left (x ^ M / M.factorial)
  constructor
  · rw [show (∑' n : ℕ, if M ≤ n then x ^ n / n.factorial else 0) =
        ∑' k : ℕ, term (M + k) by simpa [term] using htail]
    simpa [term] using
      hshift.le_tsum 0 (fun k hk => by positivity)
  · rw [show (∑' n : ℕ, if M ≤ n then x ^ n / n.factorial else 0) =
        ∑' k : ℕ, term (M + k) by simpa [term] using htail]
    calc
      (∑' k : ℕ, term (M + k)) ≤
          ∑' k : ℕ, (x ^ M / M.factorial) * (x ^ k / k.factorial) :=
        hshift.tsum_le_tsum hpoint hscaled.summable
      _ = x ^ M / M.factorial * Real.exp x := hscaled.tsum_eq

end MathlibNt.SieveTheory
end

/- Source module MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility. -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility

open LiLiuPrereqWFBoxAllocation

variable {ι : Type*}

def CubicPrefixBound (upper : Bool) (b : ι → ℝ) (D : ℝ) (input : List ι) : Prop :=
  ∀ (i : ℕ) (hi : i < input.length),
    i % 2 = (if upper then 0 else 1) →
      ((input.take i).map b).prod * b input[i] ^ 3 < D

structure Admissible (upper : Bool) (b : ι → ℝ) (D : ℝ) (input : List ι) : Prop where
  one_le : ∀ a ∈ input, 1 ≤ b a
  decreasing : ∀ (i j : ℕ) (hi : i < input.length) (hj : j < input.length),
    i ≤ j → b input[j] ≤ b input[i]
  head_lt_sqrt : ∀ (h : 0 < input.length), b input[0] < Real.sqrt D
  cubic : CubicPrefixBound upper b D input

variable {upper : Bool} {b : ι → ℝ} {D : ℝ} {input : List ι}

theorem head_lt_sqrt_iff_sq_lt (hone : ∀ a ∈ input, 1 ≤ b a)
    (h : 0 < input.length) :
    b input[0] < Real.sqrt D ↔ b input[0] ^ 2 < D :=
  Real.lt_sqrt (le_trans (by norm_num) (hone _ (List.getElem_mem h)))

theorem Admissible.head_sq_lt (h : Admissible upper b D input)
    (hinput : 0 < input.length) : b input[0] ^ 2 < D :=
  (head_lt_sqrt_iff_sq_lt h.one_le hinput).mp (h.head_lt_sqrt hinput)

theorem Admissible.prefix_prod_nonneg (h : Admissible upper b D input) (i : ℕ) :
    0 ≤ ((input.take i).map b).prod := by
  apply List.prod_nonneg
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact le_trans (by norm_num) (h.one_le a (List.mem_of_mem_take ha))

theorem Admissible.prefix_square_lt (h : Admissible upper b D input)
    (i : ℕ) (hi : i < input.length) :
    ((input.take i).map b).prod * b input[i] ^ 2 < D := by
  by_cases hpar : i % 2 = (if upper then 0 else 1)
  · have hone := h.one_le _ (List.getElem_mem hi)
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hone (by omega))
        (h.prefix_prod_nonneg i))
      (h.cubic i hi hpar)
  · cases i with
    | zero => simpa using h.head_sq_lt hi
    | succ j =>
        have hj : j < input.length := by omega
        have hprev : j % 2 = (if upper then 0 else 1) := by
          cases upper <;> simp_all <;> omega
        have hcur0 : 0 ≤ b input[j + 1] :=
          le_trans (by norm_num) (h.one_le _ (List.getElem_mem hi))
        have hprev0 : 0 ≤ b input[j] :=
          le_trans (by norm_num) (h.one_le _ (List.getElem_mem hj))
        have hsq : b input[j + 1] ^ 2 ≤ b input[j] ^ 2 :=
          (sq_le_sq₀ hcur0 hprev0).mpr (h.decreasing j (j + 1) hj hi (by omega))
        calc
          ((input.take (j + 1)).map b).prod * b input[j + 1] ^ 2 =
              (((input.take j).map b).prod * b input[j]) * b input[j + 1] ^ 2 := by
            rw [List.take_succ_eq_append_getElem hj]
            simp only [List.map_append, List.map_singleton, List.prod_append,
              List.prod_singleton]
          _ ≤ (((input.take j).map b).prod * b input[j]) * b input[j] ^ 2 :=
            mul_le_mul_of_nonneg_left hsq
              (mul_nonneg (h.prefix_prod_nonneg j) hprev0)
          _ = ((input.take j).map b).prod * b input[j] ^ 3 := by ring
          _ < D := h.cubic j hj hprev

theorem Admissible.prefixSquareBound (h : Admissible upper b D input) :
    PrefixSquareBound b D input :=
  fun i hi => (h.prefix_square_lt i hi).le

end MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility
end

/- Source module MathlibNt.SieveTheory.LiLiuPrereqWFBoxSquarefree. -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open ArithmeticFunction Finset

theorem primeBox_pow_squarefree (B : Finset ℕ) (k : ℕ) {n : ℕ}
    (hn : Squarefree n) (hB : n.primeFactors ⊆ B)
    (hk : cardFactors n = k) :
    (primeBox B ^ k) n = k.factorial := by
  induction k generalizing n with
  | zero =>
      have hn1 : n = 1 :=
        (cardFactors_eq_zero_iff_eq_zero_or_one.mp hk).resolve_left hn.ne_zero
      simp [hn1]
  | succ k ih =>
      have hcard : n.primeFactors.card = k + 1 := by
        calc
          n.primeFactors.card = n.primeFactorsList.length :=
            List.toFinset_card_of_nodup
              ((Nat.squarefree_iff_nodup_primeFactorsList hn.ne_zero).mp hn)
          _ = k + 1 := hk
      rw [pow_succ', primeBox_mul_apply]
      calc
        (∑ p ∈ n.primeFactors,
            if p ∈ B then (primeBox B ^ k) (n / p) else 0) =
          ∑ _p ∈ n.primeFactors, k.factorial := by
            apply Finset.sum_congr rfl
            intro p hp
            rw [if_pos (hB hp)]
            have hd : n / p ∣ n :=
              ⟨p, (Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp)).symm⟩
            apply ih (fun x hx => hn x (dvd_trans hx hd))
              ((Nat.primeFactors_mono hd hn.ne_zero).trans hB)
            have hcount := cardFactors_div_prime_add_one hp
            omega
        _ = (k + 1) * k.factorial := by simp [hcard]
        _ = (k + 1).factorial := (Nat.factorial_succ k).symm

theorem boxWeight_squarefree_eq_one (B : Finset ℕ) (k : ℕ) {n : ℕ}
    (hn : Squarefree n) (hB : n.primeFactors ⊆ B)
    (hk : cardFactors n = k) :
    boxWeight B k n = 1 := by
  rw [boxWeight_apply, primeBox_pow_squarefree B k hn hB hk]
  exact div_self (by exact_mod_cast Nat.factorial_ne_zero k)

end MathlibNt.SieveTheory.LiLiuPrereqWF
end

/- Source module MathlibNt.SieveTheory.LiLiuPrereqWFCommon. -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open ArithmeticFunction Finset
open LiLiuPrereqWFBoxAllocation

def SupportedAt (f : ArithmeticFunction ℝ) (Q : ℝ) : Prop :=
  ∀ n : ℕ, f n ≠ 0 → (n : ℝ) ≤ Q

def BoundedOne (f : ArithmeticFunction ℝ) : Prop :=
  ∀ n : ℕ, |f n| ≤ 1

def WellFactorable (f : ArithmeticFunction ℝ) (Q : ℝ) : Prop :=
  1 ≤ Q ∧ BoundedOne f ∧ SupportedAt f Q ∧
    ∀ Q₁ Q₂ : ℝ, 1 ≤ Q₁ → 1 ≤ Q₂ → Q₁ * Q₂ = Q →
      ∃ a b : ArithmeticFunction ℝ,
        BoundedOne a ∧ SupportedAt a Q₁ ∧
        BoundedOne b ∧ SupportedAt b Q₂ ∧ f = a * b

theorem supportedAt_mono {f : ArithmeticFunction ℝ} {Q R : ℝ}
    (hf : SupportedAt f Q) (hQR : Q ≤ R) : SupportedAt f R :=
  fun n hn => (hf n hn).trans hQR

theorem supportedAt_smul (r : ℝ) {f : ArithmeticFunction ℝ} {Q : ℝ}
    (hf : SupportedAt f Q) : SupportedAt (r • f) Q := by
  intro n hn
  apply hf n
  intro hz
  exact hn (by simp [hz])

theorem supportedAt_mul {f g : ArithmeticFunction ℝ} {Q R : ℝ}
    (hf : SupportedAt f Q) (hg : SupportedAt g R) (hQ : 0 ≤ Q) :
    SupportedAt (f * g) (Q * R) := by
  intro n hn
  by_contra h
  apply hn
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro d hd
  by_cases hfz : f d.1 = 0
  · simp [hfz]
  by_cases hgz : g d.2 = 0
  · simp [hgz]
  have heq : d.1 * d.2 = n := (Nat.mem_divisorsAntidiagonal.mp hd).1
  have hle : (n : ℝ) ≤ Q * R := by
    rw [← heq, Nat.cast_mul]
    exact mul_le_mul (hf d.1 hfz) (hg d.2 hgz) (Nat.cast_nonneg _) hQ
  exact (h hle).elim

theorem supportedAt_one : SupportedAt (1 : ArithmeticFunction ℝ) 1 := by
  intro n hn
  by_cases h : n = 1
  · simp [h]
  · simp [h] at hn

theorem supportedAt_pow {f : ArithmeticFunction ℝ} {U : ℝ}
    (hf : SupportedAt f U) (hU : 0 ≤ U) (k : ℕ) :
    SupportedAt (f ^ k) (U ^ k) := by
  induction k with
  | zero => simpa using supportedAt_one
  | succ k ih =>
      simpa only [pow_succ] using supportedAt_mul ih hf (pow_nonneg hU k)

theorem primeBox_supportedAt (B : Finset ℕ) {U : ℝ}
    (hB : ∀ p ∈ B, p.Prime → (p : ℝ) ≤ U) :
    SupportedAt (primeBox B : ArithmeticFunction ℝ) U := by
  intro n hn
  by_cases h : n ∈ B ∧ n.Prime
  · exact hB n h.1 h.2
  · simp [primeBox_apply, h] at hn

theorem boxWeight_supportedAt (B : Finset ℕ) {U : ℝ} (hU : 0 ≤ U)
    (hB : ∀ p ∈ B, p.Prime → (p : ℝ) ≤ U) (k : ℕ) :
    SupportedAt (boxWeight B k) (U ^ k) :=
  supportedAt_smul _ (supportedAt_pow (primeBox_supportedAt B hB) hU k)

end MathlibNt.SieveTheory.LiLiuPrereqWF
end
