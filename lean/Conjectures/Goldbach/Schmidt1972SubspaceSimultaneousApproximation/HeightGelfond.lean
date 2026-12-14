import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.HeightGaussLemma
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Order.Interval.Finset.Nat

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from ArithmeticHeights.Gelfond
section

namespace Nat

private lemma centralBinom_sq_mul_le (n : ℕ) : n.centralBinom ^ 2 * (3 * n + 1) ≤ 16 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hkey : (n + 1) ^ 2 * Nat.centralBinom (n + 1) ^ 2
        = 4 * (2 * n + 1) ^ 2 * n.centralBinom ^ 2 := by
      have h := Nat.succ_mul_centralBinom_succ n
      calc (n + 1) ^ 2 * Nat.centralBinom (n + 1) ^ 2
          = ((n + 1) * Nat.centralBinom (n + 1)) ^ 2 := by ring
        _ = (2 * (2 * n + 1) * n.centralBinom) ^ 2 := by rw [h]
        _ = 4 * (2 * n + 1) ^ 2 * n.centralBinom ^ 2 := by ring
    have h4 : 4 * (2 * n + 1) ^ 2 * (3 * n + 4) ≤ 16 * ((n + 1) ^ 2 * (3 * n + 1)) := by nlinarith
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < (n + 1) ^ 2 * (3 * n + 1) by positivity)
    calc (n + 1) ^ 2 * (3 * n + 1) * (Nat.centralBinom (n + 1) ^ 2 * (3 * (n + 1) + 1))
        = ((n + 1) ^ 2 * Nat.centralBinom (n + 1) ^ 2) * ((3 * n + 1) * (3 * n + 4)) := by ring
      _ = 4 * (2 * n + 1) ^ 2 * (3 * n + 4) * (n.centralBinom ^ 2 * (3 * n + 1)) := by
          rw [hkey]; ring
      _ ≤ 4 * (2 * n + 1) ^ 2 * (3 * n + 4) * 16 ^ n := Nat.mul_le_mul_left _ ih
      _ ≤ 16 * ((n + 1) ^ 2 * (3 * n + 1)) * 16 ^ n := Nat.mul_le_mul_right _ h4
      _ = (n + 1) ^ 2 * (3 * n + 1) * 16 ^ (n + 1) := by ring

private lemma two_mul_choose_eq_centralBinom (m : ℕ) :
    2 * (2 * m + 1).choose m = Nat.centralBinom (m + 1) := by
  have hsymm : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
    rw [← Nat.choose_symm (by omega)]
    congr 1
    omega
  rw [Nat.centralBinom, show 2 * (m + 1) = 2 * m + 2 by ring,
    Nat.choose_succ_succ (2 * m + 1) m, hsymm]
  ring

theorem choose_middle_sq_mul_le (n : ℕ) : n.choose (n / 2) ^ 2 * (n + 1) ≤ 4 ^ n := by
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · subst hm
    rw [show (m + m) / 2 = m by omega, show m + m = 2 * m by ring, ← Nat.centralBinom]
    calc Nat.centralBinom m ^ 2 * (2 * m + 1)
        ≤ Nat.centralBinom m ^ 2 * (3 * m + 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 16 ^ m := centralBinom_sq_mul_le m
      _ = 4 ^ (2 * m) := by rw [pow_mul]; norm_num
  · subst hm
    rw [show (2 * m + 1) / 2 = m by omega]
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 4 by norm_num)
    calc 4 * ((2 * m + 1).choose m ^ 2 * (2 * m + 1 + 1))
        = Nat.centralBinom (m + 1) ^ 2 * (2 * m + 2) := by
          rw [← two_mul_choose_eq_centralBinom m]; ring
      _ ≤ Nat.centralBinom (m + 1) ^ 2 * (3 * (m + 1) + 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 16 ^ (m + 1) := centralBinom_sq_mul_le (m + 1)
      _ = 4 * 4 ^ (2 * m + 1) := by
          have h16 : (16 : ℕ) ^ (m + 1) = 4 ^ (2 * (m + 1)) := by rw [pow_mul]; norm_num
          rw [h16, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, pow_succ]
          ring

theorem choose_middle_mul_sqrt_le_two_pow (n : ℕ) :
    (n.choose (n / 2) : ℝ) * Real.sqrt (n + 1) ≤ 2 ^ n := by
  have hnn : (0 : ℝ) ≤ (n.choose (n / 2) : ℝ) * Real.sqrt (n + 1) := by positivity
  have hsq : ((n.choose (n / 2) : ℝ) * Real.sqrt (n + 1)) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm n 2, pow_mul,
      show ((2 : ℝ) ^ 2) = 4 by norm_num]
    exact_mod_cast choose_middle_sq_mul_le n
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hnn, Real.sqrt_sq (by positivity)] at h

end Nat

namespace Finsupp

open Finset

variable {K : Type*} [Field K]

private lemma sum_antidiagonal_le {α : Type*} [AddCommMonoid α] [IsCancelAdd α]
    [HasAntidiagonal α] (v : AbsoluteValue K ℝ) (x y : α →₀ K) (m : α) :
    v (∑ a ∈ antidiagonal m, x a.1 * y a.2)
      ≤ x.support.card * ((⨆ i : α, v (x i)) * ⨆ i : α, v (y i)) := by
  classical
  calc v (∑ a ∈ antidiagonal m, x a.1 * y a.2)
      ≤ ∑ a ∈ antidiagonal m, v (x a.1 * y a.2) := v.sum_le _ _
    _ = ∑ a ∈ (antidiagonal m).filter (fun a ↦ a.1 ∈ x.support), v (x a.1 * y a.2) :=
        (Finset.sum_filter_of_ne fun a _ ha ↦ by
          refine Finsupp.mem_support_iff.mpr fun hc ↦ ha ?_
          rw [hc, zero_mul, map_zero]).symm
    _ ≤ ∑ _a ∈ (antidiagonal m).filter (fun a ↦ a.1 ∈ x.support),
          (⨆ i : α, v (x i)) * ⨆ i : α, v (y i) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [map_mul]
        exact mul_le_mul (le_ciSup (bddAbove_range_apply x v) a.1)
          (le_ciSup (bddAbove_range_apply y v) a.2) (v.nonneg _)
          (Real.iSup_nonneg fun _ ↦ v.nonneg _)
    _ ≤ x.support.card * ((⨆ i : α, v (x i)) * ⨆ i : α, v (y i)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        · exact mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _)
            (Real.iSup_nonneg fun _ ↦ v.nonneg _)
        · exact_mod_cast Finset.card_le_card_of_injOn Prod.fst
            (fun a ha ↦ (Finset.mem_filter.mp ha).2)
            (fun a ha b hb hab ↦ Prod.ext hab (by
              have ha' := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp ha).1
              have hb' := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hb).1
              rw [← hab] at hb'
              exact add_left_cancel (ha'.trans hb'.symm)))

private lemma sum_antidiagonal_card_le {α : Type*} [AddCommMonoid α] [HasAntidiagonal α]
    (v : AbsoluteValue K ℝ) (x y : α →₀ K) (m : α) :
    v (∑ a ∈ antidiagonal m, x a.1 * y a.2)
      ≤ (antidiagonal m).card * ((⨆ i : α, v (x i)) * ⨆ i : α, v (y i)) := by
  refine (v.sum_le _ _).trans ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun a _ ↦ ?_
  rw [map_mul]
  exact mul_le_mul (le_ciSup (bddAbove_range_apply x v) a.1)
    (le_ciSup (bddAbove_range_apply y v) a.2) (v.nonneg _)
    (Real.iSup_nonneg fun _ ↦ v.nonneg _)

end Finsupp

namespace Polynomial

open Height AdmissibleAbsValues Finset

section LocalFactor

variable {K : Type*} [Field K]

theorem iSup_coeff_mul_le_card_support (v : AbsoluteValue K ℝ) (p q : K[X]) :
    (⨆ n : ℕ, v ((p * q).coeff n))
      ≤ (min #p.support #q.support : ℕ)
        * ((⨆ n : ℕ, v (p.coeff n)) * ⨆ n : ℕ, v (q.coeff n)) := by
  have hnn : (0 : ℝ) ≤ (⨆ n : ℕ, v (p.coeff n)) * ⨆ n : ℕ, v (q.coeff n) :=
    mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _) (Real.iSup_nonneg fun _ ↦ v.nonneg _)
  refine Real.iSup_le (fun n ↦ ?_) (by positivity)
  rw [Nat.cast_min, min_mul_of_nonneg _ _ hnn]
  refine le_min ?_ ?_
  · rw [coeff_mul]
    exact Finsupp.sum_antidiagonal_le v p.coeff q.coeff n
  · rw [mul_comm p q, coeff_mul, mul_comm (⨆ n : ℕ, v (p.coeff n))]
    exact Finsupp.sum_antidiagonal_le v q.coeff p.coeff n

theorem iSup_coeff_mul_le_min_natDegree (v : AbsoluteValue K ℝ) (p q : K[X]) :
    (⨆ n : ℕ, v ((p * q).coeff n))
      ≤ (min p.natDegree q.natDegree + 1 : ℕ)
        * ((⨆ n : ℕ, v (p.coeff n)) * ⨆ n : ℕ, v (q.coeff n)) := by
  refine (iSup_coeff_mul_le_card_support v p q).trans ?_
  gcongr
  · exact mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _) (Real.iSup_nonneg fun _ ↦ v.nonneg _)
  · have hp := p.card_supp_le_succ_natDegree
    have hq := q.card_supp_le_succ_natDegree
    have h : min #p.support #q.support ≤ min p.natDegree q.natDegree + 1 := by omega
    exact_mod_cast h

theorem iSup_coeff_mul_le_two_pow (v : AbsoluteValue K ℝ) (p q : K[X]) :
    (⨆ n : ℕ, v ((p * q).coeff n))
      ≤ 2 ^ (p.natDegree + q.natDegree)
        * ((⨆ n : ℕ, v (p.coeff n)) * ⨆ n : ℕ, v (q.coeff n)) := by
  refine (iSup_coeff_mul_le_min_natDegree v p q).trans ?_
  gcongr
  · exact mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _) (Real.iSup_nonneg fun _ ↦ v.nonneg _)
  · have h : min p.natDegree q.natDegree + 1 ≤ 2 ^ (p.natDegree + q.natDegree) :=
      Nat.succ_le_of_lt (lt_of_le_of_lt ((Nat.min_le_left _ _).trans (Nat.le_add_right _ _))
        Nat.lt_two_pow_self)
    exact_mod_cast h

end LocalFactor

section Complex

theorem supNorm_mul_supNorm_le (p q : ℂ[X]) :
    p.supNorm * q.supNorm
      ≤ (p.natDegree.choose (p.natDegree / 2) * q.natDegree.choose (q.natDegree / 2)
          * Real.sqrt ((p * q).natDegree + 1)) * (p * q).supNorm := by
  calc p.supNorm * q.supNorm
      ≤ (p.natDegree.choose (p.natDegree / 2) * p.mahlerMeasure)
          * (q.natDegree.choose (q.natDegree / 2) * q.mahlerMeasure) :=
        mul_le_mul p.supNorm_le_choose_natDegree_div_two_mul_mahlerMeasure
          q.supNorm_le_choose_natDegree_div_two_mul_mahlerMeasure q.supNorm_nonneg
          (mul_nonneg (by positivity) p.mahlerMeasure_nonneg)
    _ = (p.natDegree.choose (p.natDegree / 2) * q.natDegree.choose (q.natDegree / 2))
          * (p * q).mahlerMeasure := by rw [mahlerMeasure_mul]; ring
    _ ≤ (p.natDegree.choose (p.natDegree / 2) * q.natDegree.choose (q.natDegree / 2))
          * (Real.sqrt ((p * q).natDegree + 1) * (p * q).supNorm) := by
        gcongr
        exact mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm _
    _ = _ := by ring

theorem supNorm_mul_supNorm_le_two_pow (p q : ℂ[X]) :
    p.supNorm * q.supNorm ≤ 2 ^ (p.natDegree + q.natDegree) * (p * q).supNorm := by
  refine (supNorm_mul_supNorm_le p q).trans (mul_le_mul_of_nonneg_right ?_ (supNorm_nonneg _))
  have hs : Real.sqrt ((p * q).natDegree + 1)
      ≤ Real.sqrt (p.natDegree + 1) * Real.sqrt (q.natDegree + 1) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have hd : ((p * q).natDegree : ℝ) ≤ p.natDegree + q.natDegree := by
      exact_mod_cast natDegree_mul_le (p := p) (q := q)
    nlinarith [Nat.cast_nonneg (α := ℝ) p.natDegree, Nat.cast_nonneg (α := ℝ) q.natDegree]
  calc (p.natDegree.choose (p.natDegree / 2) : ℝ) * q.natDegree.choose (q.natDegree / 2)
        * Real.sqrt ((p * q).natDegree + 1)
      ≤ (p.natDegree.choose (p.natDegree / 2) : ℝ) * q.natDegree.choose (q.natDegree / 2)
        * (Real.sqrt (p.natDegree + 1) * Real.sqrt (q.natDegree + 1)) := by gcongr
    _ = ((p.natDegree.choose (p.natDegree / 2) : ℝ) * Real.sqrt (p.natDegree + 1))
        * ((q.natDegree.choose (q.natDegree / 2) : ℝ) * Real.sqrt (q.natDegree + 1)) := by ring
    _ ≤ 2 ^ p.natDegree * 2 ^ q.natDegree :=
        mul_le_mul (Nat.choose_middle_mul_sqrt_le_two_pow _)
          (Nat.choose_middle_mul_sqrt_le_two_pow _) (by positivity) (by positivity)
    _ = 2 ^ (p.natDegree + q.natDegree) := (pow_add 2 _ _).symm

end Complex

section Heights

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

theorem mulHeight_mul_le_min_natDegree (p q : K[X]) :
    (p * q).mulHeight
      ≤ ((min p.natDegree q.natDegree + 1 : ℕ) : ℝ) ^ totalWeight K
        * (p.mulHeight * q.mulHeight) :=
  mulHeight_mul_le_of_forall_iSup_le (by exact_mod_cast Nat.le_add_left 1 _)
    fun v _ ↦ iSup_coeff_mul_le_min_natDegree v p q

theorem logHeight_mul_le_min_natDegree (p q : K[X]) :
    (p * q).logHeight
      ≤ totalWeight K * Real.log ((min p.natDegree q.natDegree + 1 : ℕ) : ℝ)
        + (p.logHeight + q.logHeight) :=
  logHeight_mul_le_of_forall_iSup_le (by exact_mod_cast Nat.le_add_left 1 _)
    fun v _ ↦ iSup_coeff_mul_le_min_natDegree v p q

theorem mulHeight_mul_le (p q : K[X]) :
    (p * q).mulHeight
      ≤ 2 ^ ((p.natDegree + q.natDegree) * totalWeight K) * (p.mulHeight * q.mulHeight) := by
  rw [pow_mul]
  exact mulHeight_mul_le_of_forall_iSup_le (one_le_pow₀ one_le_two)
    fun v _ ↦ iSup_coeff_mul_le_two_pow v p q

theorem logHeight_mul_le (p q : K[X]) :
    (p * q).logHeight
      ≤ (p.natDegree + q.natDegree) * totalWeight K * Real.log 2
        + (p.logHeight + q.logHeight) := by
  refine (logHeight_mul_le_of_forall_iSup_le (one_le_pow₀ one_le_two)
    fun v _ ↦ iSup_coeff_mul_le_two_pow v p q).trans_eq ?_
  rw [Real.log_pow]
  push_cast
  ring

end Heights

section NumberField

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in

theorem iSup_coeff_place_eq_supNorm (φ : K →+* ℂ) (p : K[X]) :
    (⨆ n : ℕ, NumberField.place φ (p.coeff n)) = (p.map φ).supNorm := by
  rw [supNorm_eq_iSup]
  exact iSup_congr fun n ↦ by rw [NumberField.place_apply, coeff_map]

theorem mulHeight_mul_mulHeight_le {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    p.mulHeight * q.mulHeight
      ≤ 2 ^ ((p.natDegree + q.natDegree) * totalWeight K) * (p * q).mulHeight := by
  rw [pow_mul]
  refine mulHeight_mul_mulHeight_le_of_forall_le_iSup hp hq fun v hv ↦ ?_
  obtain ⟨φ, rfl⟩ := NumberField.mem_multisetInfinitePlace.mp hv
  have hdp : (p.map φ).natDegree = p.natDegree := natDegree_map_eq_of_injective φ.injective p
  have hdq : (q.map φ).natDegree = q.natDegree := natDegree_map_eq_of_injective φ.injective q
  rw [iSup_coeff_place_eq_supNorm, iSup_coeff_place_eq_supNorm, iSup_coeff_place_eq_supNorm,
    Polynomial.map_mul]
  have h := supNorm_mul_supNorm_le_two_pow (p.map φ) (q.map φ)
  rwa [hdp, hdq] at h

theorem logHeight_add_logHeight_le {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    p.logHeight + q.logHeight
      ≤ (p.natDegree + q.natDegree) * totalWeight K * Real.log 2 + (p * q).logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight,
    ← Real.log_mul (mulHeight_ne_zero p) (mulHeight_ne_zero q)]
  have hlog : (p.natDegree + q.natDegree : ℝ) * totalWeight K * Real.log 2
      = Real.log (2 ^ ((p.natDegree + q.natDegree) * totalWeight K)) := by
    rw [Real.log_pow]
    push_cast
    ring
  rw [hlog, ← Real.log_mul (by positivity) (mulHeight_ne_zero (p * q))]
  exact Real.log_le_log (mul_pos (mulHeight_pos p) (mulHeight_pos q))
    (mulHeight_mul_mulHeight_le hp hq)

end NumberField

end Polynomial

namespace MvPolynomial

open Height AdmissibleAbsValues Finset

section LocalFactor

variable {K : Type*} [Field K] {σ : Type*}

theorem iSup_coeff_mul_le_card_support (v : AbsoluteValue K ℝ) (p q : MvPolynomial σ K) :
    (⨆ m : σ →₀ ℕ, v ((p * q).coeff m))
      ≤ (min #p.support #q.support : ℕ)
        * ((⨆ m : σ →₀ ℕ, v (p.coeff m)) * ⨆ m : σ →₀ ℕ, v (q.coeff m)) := by
  classical
  have hnn : (0 : ℝ) ≤ (⨆ m : σ →₀ ℕ, v (p.coeff m)) * ⨆ m : σ →₀ ℕ, v (q.coeff m) :=
    mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _) (Real.iSup_nonneg fun _ ↦ v.nonneg _)
  refine Real.iSup_le (fun m ↦ ?_) (by positivity)
  rw [Nat.cast_min, min_mul_of_nonneg _ _ hnn]
  refine le_min ?_ ?_
  · rw [coeff_mul]
    exact Finsupp.sum_antidiagonal_le v p.coeff q.coeff m
  · rw [mul_comm p q, coeff_mul, mul_comm (⨆ m : σ →₀ ℕ, v (p.coeff m))]
    exact Finsupp.sum_antidiagonal_le v q.coeff p.coeff m

theorem iSup_coeff_mul_le_two_pow (v : AbsoluteValue K ℝ) (p q : MvPolynomial σ K) :
    (⨆ m : σ →₀ ℕ, v ((p * q).coeff m))
      ≤ 2 ^ (p.totalDegree + q.totalDegree)
        * ((⨆ m : σ →₀ ℕ, v (p.coeff m)) * ⨆ m : σ →₀ ℕ, v (q.coeff m)) := by
  classical
  have hnn : (0 : ℝ) ≤ (⨆ m : σ →₀ ℕ, v (p.coeff m)) * ⨆ m : σ →₀ ℕ, v (q.coeff m) :=
    mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _) (Real.iSup_nonneg fun _ ↦ v.nonneg _)
  refine Real.iSup_le (fun m ↦ ?_) (by positivity)
  rcases eq_or_ne ((p * q).coeff m) 0 with h | h
  · rw [h, map_zero]
    positivity
  have hdeg : (∑ i ∈ m.support, m i) ≤ p.totalDegree + q.totalDegree :=
    (MvPolynomial.le_totalDegree (Finsupp.mem_support_iff.mpr h)).trans
      (MvPolynomial.totalDegree_mul p q)
  rw [coeff_mul]
  refine (Finsupp.sum_antidiagonal_card_le v p.coeff q.coeff m).trans ?_
  gcongr
  · have hcard : #(antidiagonal m) ≤ 2 ^ (p.totalDegree + q.totalDegree) := by
      refine le_trans (Finset.card_le_card_of_injOn (t := Finset.Iic m) Prod.fst
        (fun a ha ↦ Finset.mem_Iic.mpr ?_) (fun a ha b hb hab ↦ Prod.ext hab ?_)) ?_
      · rw [← Finset.mem_antidiagonal.mp ha]
        exact le_self_add
      · have ha' := Finset.mem_antidiagonal.mp ha
        have hb' := Finset.mem_antidiagonal.mp hb
        rw [← hab] at hb'
        exact add_left_cancel (ha'.trans hb'.symm)
      · rw [Finsupp.card_Iic]
        calc ∏ i ∈ m.support, #(Finset.Iic (m i))
            = ∏ i ∈ m.support, (m i + 1) := by simp
          _ ≤ ∏ i ∈ m.support, 2 ^ (m i) := by
              gcongr with i hi
              exact Nat.lt_two_pow_self
          _ = 2 ^ (∑ i ∈ m.support, m i) := Finset.prod_pow_eq_pow_sum _ _ _
          _ ≤ 2 ^ (p.totalDegree + q.totalDegree) := Nat.pow_le_pow_right (by norm_num) hdeg
    exact_mod_cast hcard

end LocalFactor

section Heights

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {σ : Type*}

theorem mulHeight_mul_le (p q : MvPolynomial σ K) :
    (p * q).mulHeight
      ≤ 2 ^ ((p.totalDegree + q.totalDegree) * totalWeight K) * (p.mulHeight * q.mulHeight) := by
  rw [pow_mul]
  exact mulHeight_mul_le_of_forall_iSup_le (one_le_pow₀ one_le_two)
    fun v _ ↦ iSup_coeff_mul_le_two_pow v p q

theorem logHeight_mul_le (p q : MvPolynomial σ K) :
    (p * q).logHeight
      ≤ (p.totalDegree + q.totalDegree) * totalWeight K * Real.log 2
        + (p.logHeight + q.logHeight) := by
  refine (logHeight_mul_le_of_forall_iSup_le (one_le_pow₀ one_le_two)
    fun v _ ↦ iSup_coeff_mul_le_two_pow v p q).trans_eq ?_
  rw [Real.log_pow]
  push_cast
  ring

end Heights

end MvPolynomial

section Examples

open Height Polynomial

example : ((X : ℚ[X]) + 1).mulHeight = 1
    ∧ (((X : ℚ[X]) + 1) * ((X : ℚ[X]) + 1)).mulHeight = 2
    ∧ ((min ((X : ℚ[X]) + 1).natDegree ((X : ℚ[X]) + 1).natDegree + 1 : ℕ) : ℝ)
        ^ totalWeight ℚ = 2 := by
  have hexp : ((X : ℚ[X]) + 1) * ((X : ℚ[X]) + 1) = X ^ 2 + C 2 * X + C 1 := by
    rw [map_ofNat, map_one]; ring
  have hdeg : (((X : ℚ[X]) + 1) * ((X : ℚ[X]) + 1)).natDegree = 2 := by
    rw [← C_1, natDegree_mul (X_add_C_ne_zero 1) (X_add_C_ne_zero 1), natDegree_X_add_C]
  have hcoeff : (fun i : Fin 3 ↦ (((X : ℚ[X]) + 1) * ((X : ℚ[X]) + 1)).coeff i.val)
      = (Int.cast : ℤ → ℚ) ∘ (![1, 2, 1] : Fin 3 → ℤ) := by
    funext i
    fin_cases i <;> simp [hexp, coeff_one]
  have hcov : ∀ m ∈ (((X : ℚ[X]) + 1) * ((X : ℚ[X]) + 1)).coeff.support,
      m ∈ Set.range (Fin.val : Fin 3 → ℕ) := by
    intro m hm
    have hm2 : m ∈ (((X : ℚ[X]) + 1) * ((X : ℚ[X]) + 1)).support := hm
    have h1 := le_natDegree_of_mem_supp m hm2
    rw [hdeg] at h1
    exact ⟨⟨m, by omega⟩, rfl⟩
  have hsup : (⨆ i : Fin 3, |(![1, 2, 1] : Fin 3 → ℤ) i|) = 2 := by
    refine le_antisymm (ciSup_le fun i ↦ ?_) (Finite.le_ciSup_of_le 1 (by decide))
    fin_cases i <;> decide
  refine ⟨by rw [show ((X : ℚ[X]) + 1) = X - C (-1) by simp, mulHeight_X_sub_C,
    Height.mulHeight₁_neg, Height.mulHeight₁_one], ?_, ?_⟩
  · rw [Polynomial.mulHeight, Finsupp.mulHeight_eq_mulHeight_comp _ _ Fin.val_injective hcov,
      hcoeff, Rat.mulHeight_eq_max_abs_of_gcd_eq_one (by decide), hsup]
    norm_num
  · have hd1 : ((X : ℚ[X]) + 1).natDegree = 1 := by rw [← C_1, natDegree_X_add_C]
    rw [hd1, NumberField.totalWeight_eq_finrank, Module.finrank_self]
    norm_num

example {p q : ℚ[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).mulHeight ≤ 2 ^ (p.natDegree + q.natDegree) * (p.mulHeight * q.mulHeight)
      ∧ p.mulHeight * q.mulHeight
          ≤ 2 ^ (p.natDegree + q.natDegree) * (p * q).mulHeight := by
  have hw : totalWeight ℚ = 1 := by
    rw [NumberField.totalWeight_eq_finrank, Module.finrank_self]
  exact ⟨by simpa [hw] using Polynomial.mulHeight_mul_le p q,
    by simpa [hw] using Polynomial.mulHeight_mul_mulHeight_le hp hq⟩

end Examples
