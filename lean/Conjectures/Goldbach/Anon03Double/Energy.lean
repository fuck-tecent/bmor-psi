import Conjectures.Goldbach.Anon03Double.Divisor
import New.Main

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, ChowlaTypicalLiouvilleCancellation.
The determinant here is b(mn+h) minus a(rs+h). We identify the positive
energy with the plus-sign operator in MoebiusShiftedPrimesLargeShift.
-/

open Finset Complex
open scoped BigOperators Classical
noncomputable section
namespace ADouble.Min

lemma nat_prime_dvd_finset_prod_minor {ι : Type*} {p : ℕ} (hp : p.Prime)
    {s : Finset ι} {f : ι → ℕ} (h : p ∣ ∏ i ∈ s, f i) :
    ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty] at h; exact absurd h hp.not_dvd_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with hpa | hps
    · exact ⟨a, mem_insert_self a s, hpa⟩
    · rcases ih hps with ⟨i, hi, hpi⟩
      exact ⟨i, mem_insert_of_mem hi, hpi⟩

lemma primeFactors_card_le_log2 {W : ℕ} (hW : 1 ≤ W) :
    W.primeFactors.card ≤ Nat.log 2 W := by
  have hpow : 2 ^ W.primeFactors.card ≤ W := by
    have hprod_le : ∏ p ∈ W.primeFactors, p ≤ W :=
      Nat.le_of_dvd hW (Nat.prod_primeFactors_dvd W)
    have h2_le : 2 ^ W.primeFactors.card ≤ ∏ p ∈ W.primeFactors, p := by
      calc 2 ^ W.primeFactors.card = ∏ _p ∈ W.primeFactors, 2 := by simp
        _ ≤ ∏ p ∈ W.primeFactors, p :=
          Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    exact h2_le.trans hprod_le
  exact Nat.le_log_of_pow_le (by norm_num) hpow

lemma prod_finset_sum_piFinset_minor {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → Finset α) (f : ι → α → ℝ) :
    ∏ i : ι, ∑ x ∈ s i, f i x = ∑ g ∈ Fintype.piFinset s, ∏ i : ι, f i (g i) := by
  calc ∏ i : ι, ∑ x ∈ s i, f i x
      = ∏ i : ι, ∑ x : {a // a ∈ s i}, f i x.1 := prod_congr rfl fun i _ => (Finset.sum_coe_sort (s i) (f i)).symm
    _ = ∑ g : (i : ι) → {a // a ∈ s i}, ∏ i : ι, f i (g i).1 := Fintype.prod_sum _
    _ = ∑ g ∈ Fintype.piFinset s, ∏ i : ι, f i (g i) :=
        Finset.sum_bij (fun g _ => fun i => (g i).1)
          (fun g _ => Fintype.mem_piFinset.mpr fun i => (g i).2)
          (fun g₁ _ g₂ _ h => by funext i; exact Subtype.ext (congrFun h i))
          (fun g hg => ⟨fun i => ⟨g i, Fintype.mem_piFinset.mp hg i⟩, mem_univ _, rfl⟩)
          (fun _ _ => rfl)

/-- Product set of `k`-tuples of pool primes. -/
def prodSet {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k) : Finset ℕ :=
  (Fintype.piFinset P.pool).image fun f => ∏ i : Fin k, f i

lemma prodSet_eq_image_q01 {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k) :
    prodSet P = (univ : Finset ((i : Fin k) → GoldbachQuasiRh.q01 P i)).image
      (fun ta => ∏ i : Fin k, (ta i).1) := by
  ext a
  simp only [prodSet, mem_image, Fintype.mem_piFinset, mem_univ, true_and]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨fun i => ⟨f i, hf i⟩, rfl⟩
  · rintro ⟨ta, rfl⟩
    exact ⟨fun i => (ta i).1, fun i => (ta i).2, rfl⟩

lemma prodSet_mem_coprime {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k) {h : ℕ}
    (hcop : ∀ i : Fin k, ∀ p ∈ P.pool i, p.Coprime h) {a : ℕ} (ha : a ∈ prodSet P) :
    1 ≤ a ∧ a.Coprime h := by
  rw [prodSet_eq_image_q01] at ha
  obtain ⟨ta, _, rfl⟩ := mem_image.mp ha
  refine ⟨Finset.one_le_prod fun i _ => (P.prime_mem i _ (ta i).2).one_le, ?_⟩
  exact Nat.Coprime.prod_left fun i _ => hcop i _ (ta i).2

lemma sum_prodSet_inv {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    (hV_eq : ∀ i : Fin k, P.V i = ∑ p ∈ P.pool i, (1 : ℝ) / (p : ℝ)) :
    ∑ a ∈ prodSet P, (1 : ℝ) / (a : ℝ) = ∏ i : Fin k, P.V i := by
  rw [prodSet_eq_image_q01, Finset.sum_image (fun x _ y _ h => GoldbachMod8b.q8a P h)]
  simp_rw [hV_eq]
  have hpi : ∏ i : Fin k, ∑ p ∈ P.pool i, (1 : ℝ) / (p : ℝ) =
      ∑ ta : (i : Fin k) → GoldbachQuasiRh.q01 P i, ∏ i : Fin k, (1 : ℝ) / ((ta i).1 : ℝ) := by
    have h1 : ∀ i : Fin k, ∑ p ∈ P.pool i, (1 : ℝ) / (p : ℝ) =
        ∑ p : GoldbachQuasiRh.q01 P i, (1 : ℝ) / (p.1 : ℝ) := fun i =>
      (Finset.sum_coe_sort (P.pool i) (fun p => (1 : ℝ) / (p : ℝ))).symm
    simp_rw [h1]
    exact Fintype.prod_sum (fun i (p : GoldbachQuasiRh.q01 P i) => (1 : ℝ) / (p.1 : ℝ))
  rw [hpi]
  refine sum_congr rfl fun ta _ => ?_
  rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
  refine prod_congr rfl fun i _ => (one_div _).symm

lemma sum_prodSet_jv_ne_zero {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    (hV_eq : ∀ i : Fin k, P.V i = ∑ p ∈ P.pool i, (1 : ℝ) / (p : ℝ)) (j : ℤ) :
    (∑ a ∈ prodSet P, if GoldbachVaughan.jv j a ≠ 0 then (1 : ℝ) else 0) ≤
      4 * (2 : ℝ) ^ j * (∏ i : Fin k, P.V i) := by
  have hY : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  calc (∑ a ∈ prodSet P, if GoldbachVaughan.jv j a ≠ 0 then (1 : ℝ) else 0)
      ≤ ∑ a ∈ prodSet P, (4 * (2 : ℝ) ^ j) * (1 / (a : ℝ)) := by
        refine sum_le_sum fun a _ => ?_
        by_cases h : GoldbachVaughan.jv j a ≠ 0
        · rw [if_pos h]
          have hv := GoldbachVaughan.q0v h
          have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr hv.1
          rw [mul_one_div, one_le_div ha_pos]
          exact hv.2.2.le
        · rw [if_neg h]; positivity
    _ = 4 * (2 : ℝ) ^ j * ∑ a ∈ prodSet P, (1 : ℝ) / (a : ℝ) := (Finset.mul_sum _ _ _).symm
    _ = 4 * (2 : ℝ) ^ j * (∏ i : Fin k, P.V i) := by rw [sum_prodSet_inv P hV_eq]

/-! ### Part 1: Ramare energy, major/minor sums, coprime split, and non-rough excision -/

/-- Exact Ramare second-moment energy for general pool `P` and weights `α, β`. -/
def ramareEnergy {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    (h M N : ℕ) (α β : ℕ → ℂ) (j : ℤ) : ℂ :=
  let Y : ℝ := (2 : ℝ) ^ j
  let V : ℝ := ∏ i : Fin k, P.V i
  let Qtop : ℕ := ⌊((4 * M * N + h : ℕ) : ℝ) / Y⌋₊ + 1
  (((V ^ (-2 : ℝ) : ℝ) : ℂ)) *
    ∑ a ∈ prodSet P, ∑ b ∈ prodSet P,
      (GoldbachVaughan.jv j a : ℂ) * (GoldbachVaughan.jv j b : ℂ) *
      ∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ),
        ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
        ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
          if (h : ℤ) + (m * n : ℤ) = (a : ℤ) * q ∧ (h : ℤ) + (r * s : ℤ) = (b : ℤ) * q then
            α m * star (α r) * β n * star (β s)
          else 0

/-- Major-arc sum for general pool `P`, weights `α, β`, and parameter `L`. -/
def majSumGen {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    (h M N : ℕ) (α β : ℕ → ℂ) (j : ℤ) (A0 L : ℝ) : ℂ :=
  let Y : ℝ := (2 : ℝ) ^ j
  let V : ℝ := ∏ i : Fin k, P.V i
  (((V ^ (-2 : ℝ) : ℝ) : ℂ)) *
    ∑ a ∈ prodSet P, ∑ b ∈ prodSet P,
      ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
      ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
        (GoldbachVaughan.jv j a : ℂ) * (GoldbachVaughan.jv j b : ℂ) *
        α m * star (α r) * β n * star (β s) *
        GoldbachMod8a.q5f h A0 L Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ)

/-- Minor-arc sum `ramareEnergy - majSumGen`. -/
def minorSum {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    (h M N : ℕ) (α β : ℕ → ℂ) (j : ℤ) (A0 L : ℝ) : ℂ :=
  ramareEnergy P h M N α β j - majSumGen P h M N α β j A0 L

/-- Coprime minor-arc part with `a.Coprime b`. -/
def copMinor {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    (h M N : ℕ) (α β : ℕ → ℂ) (j : ℤ) (A0 L : ℝ) : ℂ :=
  let Y : ℝ := (2 : ℝ) ^ j
  let V : ℝ := ∏ i : Fin k, P.V i
  (((V ^ (-2 : ℝ) : ℝ) : ℂ)) *
    ∑ a ∈ prodSet P, ∑ b ∈ prodSet P,
      if a.Coprime b then
        ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
        ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
          (GoldbachVaughan.jv j a : ℂ) * (GoldbachVaughan.jv j b : ℂ) *
          α m * star (α r) * β n * star (β s) *
          GoldbachMod8a.q4z h A0 L Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ)
      else 0

/-- Coprime minor-arc part further filtered by `b.Coprime s ∧ a.Coprime n`. -/
def copMinorGood {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    (h M N : ℕ) (α β : ℕ → ℂ) (j : ℤ) (A0 L : ℝ) : ℂ :=
  let Y : ℝ := (2 : ℝ) ^ j
  let V : ℝ := ∏ i : Fin k, P.V i
  (((V ^ (-2 : ℝ) : ℝ) : ℂ)) *
    ∑ a ∈ prodSet P, ∑ b ∈ prodSet P,
      if a.Coprime b then
        ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
        ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
          if b.Coprime s ∧ a.Coprime n then
            (GoldbachVaughan.jv j a : ℂ) * (GoldbachVaughan.jv j b : ℂ) *
            α m * star (α r) * β n * star (β s) *
            GoldbachMod8a.q4z h A0 L Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ)
          else 0
      else 0

/-- Non-coprime exact energy part (`¬ a.Coprime b`). -/
def noncopEnergy {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    (h M N : ℕ) (α β : ℕ → ℂ) (j : ℤ) : ℂ :=
  let Y : ℝ := (2 : ℝ) ^ j
  let V : ℝ := ∏ i : Fin k, P.V i
  let Qtop : ℕ := ⌊((4 * M * N + h : ℕ) : ℝ) / Y⌋₊ + 1
  (((V ^ (-2 : ℝ) : ℝ) : ℂ)) *
    ∑ a ∈ prodSet P, ∑ b ∈ prodSet P,
      if ¬ a.Coprime b then
        (GoldbachVaughan.jv j a : ℂ) * (GoldbachVaughan.jv j b : ℂ) *
        ∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ),
          ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
          ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
            if (h : ℤ) + (m * n : ℤ) = (a : ℤ) * q ∧ (h : ℤ) + (r * s : ℤ) = (b : ℤ) * q then
              α m * star (α r) * β n * star (β s)
            else 0
      else 0

/-- Non-coprime major-arc part (`¬ a.Coprime b`). -/
def noncopMaj {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    (h M N : ℕ) (α β : ℕ → ℂ) (j : ℤ) (A0 L : ℝ) : ℂ :=
  let Y : ℝ := (2 : ℝ) ^ j
  let V : ℝ := ∏ i : Fin k, P.V i
  (((V ^ (-2 : ℝ) : ℝ) : ℂ)) *
    ∑ a ∈ prodSet P, ∑ b ∈ prodSet P,
      if ¬ a.Coprime b then
        ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
        ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
          (GoldbachVaughan.jv j a : ℂ) * (GoldbachVaughan.jv j b : ℂ) *
          α m * star (α r) * β n * star (β s) *
          GoldbachMod8a.q5f h A0 L Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ)
      else 0

lemma minorSum_split_cop {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    {h M N : ℕ} (hh : 1 ≤ h) (α β : ℕ → ℂ) (j : ℤ) (A0 L : ℝ) :
    minorSum P h M N α β j A0 L =
      copMinor P h M N α β j A0 L + noncopEnergy P h M N α β j - noncopMaj P h M N α β j A0 L := by
  set Y : ℝ := (2 : ℝ) ^ j
  set V : ℝ := ∏ i : Fin k, P.V i
  set Qtop : ℕ := ⌊((4 * M * N + h : ℕ) : ℝ) / Y⌋₊ + 1
  have hY : 0 < Y := by dsimp [Y]; positivity
  unfold minorSum ramareEnergy majSumGen copMinor noncopEnergy noncopMaj
  dsimp only
  rw [← mul_add, ← mul_sub, ← mul_sub]
  congr 1
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  by_cases hab : a.Coprime b
  · rw [if_pos hab, if_neg (not_not.mpr hab), if_neg (not_not.mpr hab), add_zero, sub_zero]
    by_cases hnz : GoldbachVaughan.jv j a ≠ 0 ∧ GoldbachVaughan.jv j b ≠ 0
    · have ha_v := GoldbachVaughan.q0v hnz.1
      have hb_v := GoldbachVaughan.q0v hnz.2
      have hswap : ∀ (F : ℤ → ℕ → ℕ → ℕ → ℕ → ℂ),
          (∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
            ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N), F q m n r s) =
          ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
            ∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ), F q m n r s := fun F => by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun n _ => ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun r _ => Finset.sum_comm
      rw [hswap, Finset.mul_sum]
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine sum_congr rfl fun m hm => sum_congr rfl fun n hn =>
        sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
      have hq89 := GoldbachMod8a.q89 hh hY (A0 := A0) (L := L)
        (t := (b * m * n : ℤ) - (a * r * s : ℤ)) (a := (a : ℤ)) (b := (b : ℤ))
        (by exact_mod_cast ha_v.2.1.le) (by exact_mod_cast ha_v.2.2.le)
        (by exact_mod_cast hb_v.2.1.le) (by exact_mod_cast hb_v.2.2.le)
      have hqsum :
          (∑ q ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ),
            if (h : ℤ) + (m * n : ℤ) = (a : ℤ) * q ∧ (h : ℤ) + (r * s : ℤ) = (b : ℤ) * q then
              α m * star (α r) * β n * star (β s)
            else 0) =
          α m * star (α r) * β n * star (β s) *
            (if (b * m * n : ℤ) - (a * r * s : ℤ) = (h : ℤ) * ((a : ℤ) - (b : ℤ)) then (1 : ℂ) else 0) := by
        by_cases hdet : (b * m * n : ℤ) - (a * r * s : ℤ) = (h : ℤ) * ((a : ℤ) - (b : ℤ))
        · rw [if_pos hdet, mul_one]
          have heq : (a : ℤ) * ((h : ℤ) + (r * s : ℤ)) = (b : ℤ) * ((h : ℤ) + (m * n : ℤ)) := by
            linear_combination -hdet
          have hcopz : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
          obtain ⟨q0, hq0⟩ := hcopz.dvd_of_dvd_mul_left ⟨(h : ℤ) + (r * s : ℤ), heq.symm⟩
          have hq0_b : (h : ℤ) + (r * s : ℤ) = (b : ℤ) * q0 :=
            mul_left_cancel₀ (by have := ha_v.1; omega : (a : ℤ) ≠ 0) (by rw [heq, hq0]; ring)
          have hq0_mem : q0 ∈ Icc (-(Qtop : ℤ)) (Qtop : ℤ) := by
            have hmn : m * n ≤ 4 * M * N := by
              have h1 := (mem_Ioc.mp hm).2; have h2 := (mem_Ioc.mp hn).2; nlinarith
            have habs : |(q0 : ℝ)| ≤ ((4 * M * N + h : ℕ) : ℝ) / Y := by
              rw [le_div_iff₀ hY]
              have h1 : Y * |(q0 : ℝ)| ≤ (a : ℝ) * |(q0 : ℝ)| :=
                mul_le_mul_of_nonneg_right ha_v.2.1.le (abs_nonneg _)
              have h2 : (a : ℝ) * |(q0 : ℝ)| = |(h : ℝ) + (m : ℝ) * (n : ℝ)| := by
                have hc : (h : ℝ) + (m : ℝ) * (n : ℝ) = (a : ℝ) * (q0 : ℝ) := by exact_mod_cast hq0
                rw [hc, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (a : ℝ) by positivity)]
              have h3 : |(h : ℝ) + (m : ℝ) * (n : ℝ)| ≤ ((4 * M * N + h : ℕ) : ℝ) := by
                have hmnR : (m : ℝ) * (n : ℝ) ≤ ((4 * M * N : ℕ) : ℝ) := by exact_mod_cast hmn
                push_cast at hmnR ⊢
                rw [abs_le]; constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) h, Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
              linarith
            have htop : ((4 * M * N + h : ℕ) : ℝ) / Y ≤ (Qtop : ℝ) := by
              dsimp [Qtop]; push_cast; exact (Nat.lt_floor_add_one _).le
            have hle := abs_le.mp (habs.trans htop)
            exact mem_Icc.mpr ⟨by exact_mod_cast hle.1, by exact_mod_cast hle.2⟩
          rw [Finset.sum_eq_single q0]
          · rw [if_pos ⟨hq0, hq0_b⟩]
          · intro q _ hne
            rw [if_neg]; rintro ⟨hq1, _⟩
            exact hne (mul_left_cancel₀ (by have := ha_v.1; omega : (a : ℤ) ≠ 0) (hq1.symm.trans hq0))
          · intro hnm; exact absurd hq0_mem hnm
        · rw [if_neg hdet, mul_zero]
          refine sum_eq_zero fun q _ => if_neg ?_
          rintro ⟨hq1, hq2⟩
          exact hdet (by linear_combination (b : ℤ) * hq1 - (a : ℤ) * hq2)
      rw [← Finset.mul_sum, hqsum, hq89]; ring
    · have h0 : GoldbachVaughan.jv j a = 0 ∨ GoldbachVaughan.jv j b = 0 := by tauto
      rcases h0 with h0 | h0 <;> simp [h0]
  · rw [if_neg hab, if_pos hab, if_pos hab, zero_add]

end ADouble.Min
end
