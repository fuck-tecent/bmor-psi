import Mathlib
import Conjectures.Goldbach.KcDeviationSmallPrimeExistence
import Conjectures.Goldbach.KcDeviationSmallPrimeMoments.A
import Conjectures.Goldbach.KcDeviationSmallPrimeMoments.B

namespace KcSpm

open Real Finset Filter Topology
open scoped BigOperators Classical

private lemma ratio_sq_le (p : ℕ) (hp : 2 < p) :
    (((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 2 ≤ 1 + 9 / (p : ℝ) := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
  have h1 : (p : ℝ) - 2 ≠ 0 := by linarith only [hp3]
  have h2 : (p : ℝ) ≠ 0 := by linarith only [hp3]
  rw [div_pow, show 1 + 9 / (p : ℝ) = ((p : ℝ) + 9) / (p : ℝ) by field_simp [h2]]
  rw [div_le_div_iff₀ (by positivity) (by linarith only [hp3])]
  have hfac : ((p : ℝ) + 9) * ((p : ℝ) - 2) ^ 2 - ((p : ℝ) - 1) ^ 2 * (p : ℝ) =
      ((p : ℝ) - 3) * (7 * (p : ℝ) - 12) := by ring
  have hnn : 0 ≤ ((p : ℝ) - 3) * (7 * (p : ℝ) - 12) := by nlinarith only [hp3]
  linarith only [hfac, hnn]

private lemma inv_sq_le_tele (p : ℕ) (hp : 2 ≤ p) :
    (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  apply one_div_le_one_div_of_le (by nlinarith only [hp2]) (by nlinarith only [hp2])

private lemma sum_nine_div_sq_le (S : Finset ℕ) (a M : ℕ) (ha : 1 ≤ a) (hS : S ⊆ Finset.Ioc a M)
    (h2 : ∀ p ∈ S, 2 ≤ p) :
    ∑ p ∈ S, (9 : ℝ) / (p : ℝ) ^ 2 ≤ 9 / (a : ℝ) := by
  have h1 : ∑ p ∈ S, (9 : ℝ) / (p : ℝ) ^ 2 ≤ 9 * ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hmul := mul_le_mul_of_nonneg_left (inv_sq_le_tele p (h2 p hp)) (by norm_num : (0 : ℝ) ≤ 9)
    have heq : (9 : ℝ) / (p : ℝ) ^ 2 = 9 * (1 / (p : ℝ) ^ 2) := by ring
    linarith only [hmul, heq]
  have hnn : ∀ k ∈ Finset.Ioc a M, k ∉ S → 0 ≤ (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := fun k hk _ => by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by have := (Finset.mem_Ioc.mp hk).1; omega)
    apply div_nonneg zero_le_one; nlinarith only [hk1]
  have h2' := (Finset.sum_le_sum_of_subset_of_nonneg hS hnn).trans (KcSpe.singular_tele a M ha)
  have h3 := mul_le_mul_of_nonneg_left h2' (by norm_num : (0 : ℝ) ≤ 9)
  have heqa : (9 : ℝ) / (a : ℝ) = 9 * (1 / (a : ℝ)) := by ring
  linarith only [h1, h3, heqa]

private lemma avg_prod_nine_div_p (N : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    ∑ n ∈ Finset.Icc (N + 1) (2 * N + 1),
      (if ∀ p ∈ s, p ∣ n then ∏ p ∈ s, (9 : ℝ) / (p : ℝ) else 0) ≤
    2 * ((N : ℝ) + 1) * ∏ p ∈ s, (9 : ℝ) / (p : ℝ) ^ 2 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  let q : ℕ := ∏ p ∈ s, p
  have hq1 : 1 ≤ q := by
    apply Nat.one_le_iff_ne_zero.mpr
    exact Finset.prod_ne_zero_iff.mpr fun p hp => (hs p hp).ne_zero
  have hsub : (Finset.Icc (N + 1) (2 * N + 1)).filter (fun n => ∀ p ∈ s, p ∣ n) ⊆
      (Finset.Icc (N + 1) (2 * N + 1)).filter (fun n => q ∣ n) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hdvd⟩
    exact Finset.mem_filter.mpr ⟨hnI, Finset.prod_primes_dvd n (fun p hp => (hs p hp).prime) hdvd⟩
  have hc : (((Finset.Icc (N + 1) (2 * N + 1)).filter (fun n => ∀ p ∈ s, p ∣ n)).card : ℝ) ≤
      2 * ((N : ℝ) + 1) / (q : ℝ) :=
    (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsub)).trans (KcSpe.singular_mult_count N q hq1)
  have hprod_nn : 0 ≤ ∏ p ∈ s, (9 : ℝ) / (p : ℝ) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hmul := mul_le_mul_of_nonneg_right hc hprod_nn
  refine hmul.trans_eq ?_
  have hqR : (q : ℝ) = ∏ p ∈ s, (p : ℝ) := by dsimp [q]; rw [Nat.cast_prod]
  have hq_pos : (0 : ℝ) < ∏ p ∈ s, (p : ℝ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (hs p hp).pos
  rw [hqR, show (∏ p ∈ s, (9 : ℝ) / (p : ℝ) ^ 2) = (∏ p ∈ s, (9 : ℝ) / (p : ℝ)) / ∏ p ∈ s, (p : ℝ) by
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun p _ => by ring]
  field_simp [hq_pos.ne']

private lemma sum_sq_kS (N : ℕ) :
    ∑ n ∈ Finset.Icc (N + 1) (2 * N + 1), (KcSq.kS n) ^ 2 ≤
      8 * KcSq.kC2 ^ 2 * Real.exp 9 * ((N : ℝ) + 1) := by
  let SP := (GoldbachDensity.primesThrough (2 * N + 1)).filter (fun p => 2 < p)
  have hpr : ∀ p ∈ SP, Nat.Prime p := fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  have hstep1 : ∀ n ∈ Finset.Icc (N + 1) (2 * N + 1),
      (KcSq.kS n) ^ 2 ≤ 4 * KcSq.kC2 ^ 2 *
        ∑ s ∈ SP.powerset, (if ∀ p ∈ s, p ∣ n then ∏ p ∈ s, (9 : ℝ) / (p : ℝ) else 0) := by
    intro n hn
    have hnI := Finset.mem_Icc.mp hn
    unfold KcSq.kS
    rw [mul_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, ← Finset.prod_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    let Fn := n.primeFactors.filter (fun p => 2 < p)
    have hprod_le : (∏ p ∈ Fn, (((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 2) ≤
        ∏ p ∈ Fn, (1 + 9 / (p : ℝ)) := by
      apply Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _)
      intro p hp
      exact ratio_sq_le p (Finset.mem_filter.mp hp).2
    refine hprod_le.trans ?_
    rw [Finset.prod_one_add, ← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro s hs
      have hsFn : s ⊆ Fn := Finset.mem_powerset.mp hs
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
      · intro p hp
        rcases Finset.mem_filter.mp (hsFn hp) with ⟨hpf, hp2⟩
        rcases Nat.mem_primeFactors.mp hpf with ⟨hpr', hpd, _⟩
        have hple : p ≤ 2 * N + 1 := (Nat.le_of_dvd (by omega) hpd).trans hnI.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr'⟩, hp2⟩
      · intro p hp
        exact Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (hsFn hp)).1
    · intro s _ _; exact Finset.prod_nonneg fun _ _ => by positivity
  refine (Finset.sum_le_sum hstep1).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hstep2 : ∑ s ∈ SP.powerset, ∑ n ∈ Finset.Icc (N + 1) (2 * N + 1),
        (if ∀ p ∈ s, p ∣ n then ∏ p ∈ s, (9 : ℝ) / (p : ℝ) else 0) ≤
      2 * ((N : ℝ) + 1) * ∏ p ∈ SP, (1 + 9 / (p : ℝ) ^ 2) := by
    have h1 := Finset.sum_le_sum fun s hs =>
      avg_prod_nine_div_p N s fun p hp => hpr p (Finset.mem_powerset.mp hs hp)
    refine h1.trans_eq ?_
    rw [← Finset.mul_sum, Finset.prod_one_add]
  have hSP_exp : (∏ p ∈ SP, (1 + 9 / (p : ℝ) ^ 2)) ≤ Real.exp 9 := by
    refine (KcSpe.singular_prod_le_exp SP _ fun _ _ => by positivity).trans (Real.exp_le_exp.mpr ?_)
    have hsub : SP ⊆ Finset.Ioc 1 (2 * N + 1) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpP, hp2⟩
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hpP).1
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    have hsum := sum_nine_div_sq_le SP 1 (2 * N + 1) le_rfl hsub fun p hp => (hpr p hp).two_le
    simpa using hsum
  have h2 := hstep2.trans (mul_le_mul_of_nonneg_left hSP_exp (by positivity))
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * KcSq.kC2 ^ 2)
  linarith only [h3]

private lemma big_prime_sq_avg (N z : ℕ) (hz : 3 ≤ z) :
    ∑ n ∈ Finset.Icc (N + 1) (2 * N + 1),
      (∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ≤ z),
        ((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 2 *
      ((∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => z < p),
        ((p : ℝ) - 1) / ((p : ℝ) - 2)) - 1) ^ 2 ≤
    18 * Real.exp 18 * ((N : ℝ) + 1) / (z : ℝ) := by
  let M : ℕ := max z (2 * N + 1)
  let SP := (GoldbachDensity.primesThrough M).filter (fun p => 2 < p)
  let Sz := (GoldbachDensity.primesThrough z).filter (fun p => 2 < p)
  have hSz_sub : Sz ⊆ SP :=
    Finset.filter_subset_filter _ (KcSpe.singular_primesThrough_mono (le_max_left z (2 * N + 1)))
  have hpr : ∀ p ∈ SP, Nat.Prime p := fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  have hstep1 : ∀ n ∈ Finset.Icc (N + 1) (2 * N + 1),
      (∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ≤ z),
        ((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 2 *
      ((∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => z < p),
        ((p : ℝ) - 1) / ((p : ℝ) - 2)) - 1) ^ 2 ≤
      ∑ s ∈ SP.powerset \ Sz.powerset,
        (if ∀ p ∈ s, p ∣ n then ∏ p ∈ s, (9 : ℝ) / (p : ℝ) else 0) := by
    intro n hn
    have hnI := Finset.mem_Icc.mp hn
    let Fn := n.primeFactors.filter (fun p => 2 < p)
    let F1 := Fn.filter (fun p => p ≤ z)
    let F2 := Fn.filter (fun p => z < p)
    have hB1 : 1 ≤ ∏ p ∈ F2, ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
      KcSpe.singular_ratio_ge_one F2 fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hBsq : ((∏ p ∈ F2, ((p : ℝ) - 1) / ((p : ℝ) - 2)) - 1) ^ 2 ≤
        (∏ p ∈ F2, ((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 2 - 1 := by nlinarith only [hB1]
    have hA_le : (∏ p ∈ F1, ((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 2 ≤ ∏ p ∈ F1, (1 + 9 / (p : ℝ)) := by
      rw [← Finset.prod_pow]
      exact Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun p hp =>
        ratio_sq_le p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hB_le : (∏ p ∈ F2, ((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 2 ≤ ∏ p ∈ F2, (1 + 9 / (p : ℝ)) := by
      rw [← Finset.prod_pow]
      exact Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun p hp =>
        ratio_sq_le p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hmul : (∏ p ∈ F1, ((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 2 *
        ((∏ p ∈ F2, ((p : ℝ) - 1) / ((p : ℝ) - 2)) - 1) ^ 2 ≤
        (∏ p ∈ F1, (1 + 9 / (p : ℝ))) * ((∏ p ∈ F2, (1 + 9 / (p : ℝ))) - 1) :=
      mul_le_mul hA_le (hBsq.trans (by linarith only [hB_le])) (sq_nonneg _)
        (Finset.prod_nonneg fun _ _ => by positivity)
    have hF_prod : (∏ p ∈ F1, (1 + 9 / (p : ℝ))) * (∏ p ∈ F2, (1 + 9 / (p : ℝ))) =
        ∏ p ∈ Fn, (1 + 9 / (p : ℝ)) := by
      have hnot : Fn.filter (fun p => ¬ p ≤ z) = F2 :=
        Finset.filter_congr fun p _ => not_le
      rw [← hnot, Finset.prod_filter_mul_prod_filter_not]
    have hdiff_eq : (∏ p ∈ F1, (1 + 9 / (p : ℝ))) * ((∏ p ∈ F2, (1 + 9 / (p : ℝ))) - 1) =
        ∑ s ∈ Fn.powerset \ F1.powerset, ∏ p ∈ s, (9 : ℝ) / (p : ℝ) := by
      rw [mul_sub, mul_one, hF_prod, KcSpe.singular_diff_eq Fn F1 (Finset.filter_subset _ _)]
    refine hmul.trans ?_
    rw [hdiff_eq, ← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro s hs
      rcases Finset.mem_sdiff.mp hs with ⟨hsFn, hsnF1⟩
      have hsFn' : s ⊆ Fn := Finset.mem_powerset.mp hsFn
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩, ?_⟩
      · intro p hp
        rcases Finset.mem_filter.mp (hsFn' hp) with ⟨hpf, hp2⟩
        rcases Nat.mem_primeFactors.mp hpf with ⟨hpr', hpd, _⟩
        have hple : p ≤ M := (Nat.le_of_dvd (by omega) hpd).trans (hnI.2.trans (le_max_right _ _))
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr'⟩, hp2⟩
      · intro hsSz
        apply hsnF1
        rw [Finset.mem_powerset] at hsSz ⊢
        intro p hp
        have hpz : p ≤ z := by
          have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hsSz hp)).1).1
          omega
        exact Finset.mem_filter.mpr ⟨hsFn' hp, hpz⟩
      · intro p hp; exact Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (hsFn' hp)).1
    · intro s _ _; exact Finset.prod_nonneg fun _ _ => by positivity
  refine (Finset.sum_le_sum hstep1).trans ?_
  rw [Finset.sum_comm]
  have hstep2 : ∑ s ∈ SP.powerset \ Sz.powerset, ∑ n ∈ Finset.Icc (N + 1) (2 * N + 1),
        (if ∀ p ∈ s, p ∣ n then ∏ p ∈ s, (9 : ℝ) / (p : ℝ) else 0) ≤
      2 * ((N : ℝ) + 1) * (∏ p ∈ SP, (1 + 9 / (p : ℝ) ^ 2) - ∏ p ∈ Sz, (1 + 9 / (p : ℝ) ^ 2)) := by
    have h1 : ∑ s ∈ SP.powerset \ Sz.powerset, ∑ n ∈ Finset.Icc (N + 1) (2 * N + 1),
        (if ∀ p ∈ s, p ∣ n then ∏ p ∈ s, (9 : ℝ) / (p : ℝ) else 0) ≤
        ∑ s ∈ SP.powerset \ Sz.powerset, (2 * ((N : ℝ) + 1) * ∏ p ∈ s, (9 : ℝ) / (p : ℝ) ^ 2) :=
      Finset.sum_le_sum fun s hs =>
        avg_prod_nine_div_p N s fun p hp => hpr p (Finset.mem_powerset.mp (Finset.mem_sdiff.mp hs).1 hp)
    refine h1.trans_eq ?_
    rw [← Finset.mul_sum, KcSpe.singular_diff_eq SP Sz hSz_sub]
  refine hstep2.trans ?_
  have hsplit := Finset.prod_sdiff (s₁ := Sz) (s₂ := SP) (f := fun p : ℕ => 1 + (9 : ℝ) / (p : ℝ) ^ 2) hSz_sub
  have hEz : ∏ p ∈ Sz, (1 + (9 : ℝ) / (p : ℝ) ^ 2) ≤ Real.exp 9 := by
    refine (KcSpe.singular_prod_le_exp Sz _ fun _ _ => by positivity).trans (Real.exp_le_exp.mpr ?_)
    have hsub : Sz ⊆ Finset.Ioc 1 z := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpz, hp2⟩
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hpz).1
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    simpa using sum_nine_div_sq_le Sz 1 z le_rfl hsub fun p hp => (hpr p (hSz_sub hp)).two_le
  have hy : ∑ p ∈ SP \ Sz, (9 : ℝ) / (p : ℝ) ^ 2 ≤ 9 / (z : ℝ) := by
    apply sum_nine_div_sq_le (SP \ Sz) z M (by omega)
    · intro p hp
      rcases Finset.mem_sdiff.mp hp with ⟨hpSP, hpnSz⟩
      rcases Finset.mem_filter.mp hpSP with ⟨hpM, hp2⟩
      rcases Finset.mem_filter.mp hpM with ⟨hltM, hpr'⟩
      have hgt : z < p := by
        by_contra hle
        exact hpnSz (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr'⟩, hp2⟩)
      exact Finset.mem_Ioc.mpr ⟨hgt, by have := Finset.mem_range.mp hltM; omega⟩
    · intro p hp; exact (hpr p (Finset.mem_sdiff.mp hp).1).two_le
  set y := ∑ p ∈ SP \ Sz, (9 : ℝ) / (p : ℝ) ^ 2
  have hy0 : 0 ≤ y := Finset.sum_nonneg fun _ _ => by positivity
  have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show 1 ≤ z by omega)
  have hy9 : y ≤ 9 := hy.trans (by rw [div_le_iff₀ (by linarith only [hz1])]; linarith only [hz1])
  have hexp : Real.exp y - 1 ≤ y * Real.exp 9 := by
    have h1 : 1 - y ≤ Real.exp (-y) := by linarith only [Real.add_one_le_exp (-y)]
    have h2 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
    have h3 : Real.exp y ≤ Real.exp 9 := Real.exp_le_exp.mpr hy9
    have h4 : 0 < Real.exp y := Real.exp_pos y
    nlinarith [mul_le_mul_of_nonneg_left h1 h4.le, mul_le_mul_of_nonneg_left h3 hy0]
  have hT := KcSpe.singular_prod_le_exp (SP \ Sz) (fun p => (9 : ℝ) / (p : ℝ) ^ 2) fun _ _ => by positivity
  have hT1 : (∏ p ∈ SP \ Sz, (1 + (9 : ℝ) / (p : ℝ) ^ 2)) - 1 ≤ 9 / (z : ℝ) * Real.exp 9 := by
    have := mul_le_mul_of_nonneg_right hy (Real.exp_pos 9).le
    linarith only [hT, hexp, this]
  have hdiff : ∏ p ∈ SP, (1 + (9 : ℝ) / (p : ℝ) ^ 2) - ∏ p ∈ Sz, (1 + (9 : ℝ) / (p : ℝ) ^ 2) ≤
      Real.exp 9 * (9 / (z : ℝ) * Real.exp 9) := by
    rw [← hsplit]
    have e : (∏ p ∈ SP \ Sz, (1 + (9 : ℝ) / (p : ℝ) ^ 2)) * (∏ p ∈ Sz, (1 + (9 : ℝ) / (p : ℝ) ^ 2)) -
        ∏ p ∈ Sz, (1 + (9 : ℝ) / (p : ℝ) ^ 2) =
        (∏ p ∈ Sz, (1 + (9 : ℝ) / (p : ℝ) ^ 2)) * ((∏ p ∈ SP \ Sz, (1 + (9 : ℝ) / (p : ℝ) ^ 2)) - 1) := by ring
    rw [e]
    exact mul_le_mul hEz hT1 (by
      have h1 : (1 : ℝ) ≤ ∏ p ∈ SP \ Sz, (1 + (9 : ℝ) / (p : ℝ) ^ 2) := by
        have h2 : (∏ _p ∈ SP \ Sz, (1 : ℝ)) ≤ ∏ p ∈ SP \ Sz, (1 + (9 : ℝ) / (p : ℝ) ^ 2) :=
          Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun p _ => by
            have hnn : (0 : ℝ) ≤ (9 : ℝ) / (p : ℝ) ^ 2 := by positivity
            linarith only [hnn])
        simpa using h2
      linarith only [h1]) (Real.exp_pos 9).le
  have hmul := mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ 2 * ((N : ℝ) + 1))
  refine hmul.trans_eq ?_
  rw [show (18 : ℝ) = 9 + 9 by norm_num, Real.exp_add]; ring

private lemma abs_localTerm_le_one (n p : ℕ) (hp : 2 ≤ p) :
    |GoldbachDensity.localTerm n p| ≤ 1 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by linarith only [hp2]
  unfold GoldbachDensity.localTerm
  split_ifs
  · rw [abs_of_nonneg (by positivity)]; exact div_le_one_of_le₀ h1 (by positivity)
  · rw [abs_div, abs_neg, abs_one, abs_of_nonneg (sq_nonneg ((p : ℝ) - 1))]
    exact div_le_one_of_le₀ (by nlinarith only [h1]) (by positivity)

private lemma trunc_tail_sq_avg (N P z : ℕ) (hz : 3 ≤ z) (hzP : z ≤ P) :
    ∑ n ∈ Finset.Icc (N + 1) (2 * N + 1),
      (∏ p ∈ GoldbachDensity.primesThrough P, (1 + |GoldbachDensity.localTerm n p|) -
        ∏ p ∈ GoldbachDensity.primesThrough z, (1 + |GoldbachDensity.localTerm n p|)) ^ 2 ≤
    24 * Real.exp 24 * ((N : ℝ) + 1) / (z : ℝ) := by
  let SP := GoldbachDensity.primesThrough P
  let Sz := GoldbachDensity.primesThrough z
  have hsub : Sz ⊆ SP := KcSpe.singular_primesThrough_mono hzP
  have hpr : ∀ p ∈ SP, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2
  let g : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1) / (p : ℝ) + 1 / ((p : ℝ) - 1) ^ 2
  have hgnn : ∀ p ∈ SP, 0 ≤ g p := fun p hp => by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hpr p hp).two_le
    dsimp [g]
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith only [hp2]
    positivity
  have hsq_pt : ∀ n : ℕ,
      (∏ p ∈ SP, (1 + |GoldbachDensity.localTerm n p|) -
        ∏ p ∈ Sz, (1 + |GoldbachDensity.localTerm n p|)) ^ 2 ≤
      ∏ p ∈ SP, (1 + 3 * |GoldbachDensity.localTerm n p|) -
        ∏ p ∈ Sz, (1 + 3 * |GoldbachDensity.localTerm n p|) := by
    intro n
    have hsp := Finset.prod_sdiff (f := fun p => 1 + |GoldbachDensity.localTerm n p|) hsub
    have hsp3 := Finset.prod_sdiff (f := fun p => 1 + 3 * |GoldbachDensity.localTerm n p|) hsub
    rw [← hsp, ← hsp3]
    set A := ∏ p ∈ Sz, (1 + |GoldbachDensity.localTerm n p|)
    set B := ∏ p ∈ SP \ Sz, (1 + |GoldbachDensity.localTerm n p|)
    set A3 := ∏ p ∈ Sz, (1 + 3 * |GoldbachDensity.localTerm n p|)
    set B3 := ∏ p ∈ SP \ Sz, (1 + 3 * |GoldbachDensity.localTerm n p|)
    have hsq1 : ∀ p ∈ SP, (1 + |GoldbachDensity.localTerm n p|) ^ 2 ≤ 1 + 3 * |GoldbachDensity.localTerm n p| := by
      intro p hp
      have hle1 := abs_localTerm_le_one n p (hpr p hp).two_le
      have hnn := abs_nonneg (GoldbachDensity.localTerm n p)
      nlinarith only [hle1, hnn]
    have hA_le : A ^ 2 ≤ A3 := by
      dsimp [A, A3]; rw [← Finset.prod_pow]
      exact Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun p hp => hsq1 p (hsub hp)
    have hB_le : B ^ 2 ≤ B3 := by
      dsimp [B, B3]; rw [← Finset.prod_pow]
      exact Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun p hp => hsq1 p (Finset.mem_sdiff.mp hp).1
    have hB1 : 1 ≤ B := by
      have h1 : (∏ _p ∈ SP \ Sz, (1 : ℝ)) ≤ ∏ p ∈ SP \ Sz, (1 + |GoldbachDensity.localTerm n p|) :=
        Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun p _ => by
          have hnn : 0 ≤ |GoldbachDensity.localTerm n p| := abs_nonneg _
          linarith only [hnn])
      simpa [B] using h1
    have hBsq : (B - 1) ^ 2 ≤ B ^ 2 - 1 := by nlinarith only [hB1]
    have hA3_nn : 0 ≤ A3 := Finset.prod_nonneg fun _ _ => by positivity
    have heqL : (B * A - A) ^ 2 = A ^ 2 * (B - 1) ^ 2 := by ring
    have heqR : B3 * A3 - A3 = A3 * (B3 - 1) := by ring
    rw [heqL, heqR]
    exact mul_le_mul hA_le (hBsq.trans (by linarith only [hB_le])) (sq_nonneg _) hA3_nn
  have hstep1 : ∑ n ∈ Finset.Icc (N + 1) (2 * N + 1),
      (∏ p ∈ SP, (1 + |GoldbachDensity.localTerm n p|) -
        ∏ p ∈ Sz, (1 + |GoldbachDensity.localTerm n p|)) ^ 2 ≤
      2 * ((N : ℝ) + 1) * (∏ p ∈ SP, (1 + 3 * g p) - ∏ p ∈ Sz, (1 + 3 * g p)) := by
    refine (Finset.sum_le_sum fun n _ => hsq_pt n).trans ?_
    simp_rw [KcSpe.singular_diff_eq SP Sz hsub]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s hs
    have hsSP : s ⊆ SP := Finset.mem_powerset.mp (Finset.mem_sdiff.mp hs).1
    have h3 : ∀ n, ∏ p ∈ s, (3 * |GoldbachDensity.localTerm n p|) =
        (3 : ℝ) ^ s.card * ∏ p ∈ s, |GoldbachDensity.localTerm n p| := fun n => by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    have h3g : ∏ p ∈ s, (3 * g p) = (3 : ℝ) ^ s.card * ∏ p ∈ s, g p := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    simp_rw [h3]
    rw [← Finset.mul_sum, h3g]
    have havg := KcSpe.singular_avg_subset N s fun p hp => hpr p (hsSP hp)
    have hmul := mul_le_mul_of_nonneg_left havg (by positivity : 0 ≤ (3 : ℝ) ^ s.card)
    linarith only [hmul]
  refine hstep1.trans ?_
  have hsplit := Finset.prod_sdiff (f := fun p => 1 + 3 * g p) hsub
  have hEz : ∏ p ∈ Sz, (1 + 3 * g p) ≤ Real.exp 12 := by
    refine (KcSpe.singular_prod_le_exp Sz _ fun p hp => by
      have := hgnn p (hsub hp); linarith only [this]).trans (Real.exp_le_exp.mpr ?_)
    rw [← Finset.mul_sum]
    have hs := KcSpe.singular_g_sum Sz 1 z le_rfl (by
      intro p hp
      simp only [Sz, GoldbachDensity.primesThrough, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hp ⊢
      have := hp.2.two_le; omega) (fun p hp => (hpr p (hsub hp)).two_le)
    have h41 : (4 : ℝ) / ((1 : ℕ) : ℝ) = 4 := by norm_num
    rw [h41] at hs; linarith only [hs]
  have hy : ∑ p ∈ SP \ Sz, (3 * g p) ≤ 12 / (z : ℝ) := by
    rw [← Finset.mul_sum]
    have hs := KcSpe.singular_g_sum (SP \ Sz) z P (by omega) (by
      intro p hp
      simp only [Sz, SP, GoldbachDensity.primesThrough, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_range, Finset.mem_Ioc] at hp ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := hp
      have : ¬ p < z + 1 := fun h => h3 ⟨h, h2⟩
      omega) (fun p hp => (hpr p (Finset.mem_sdiff.mp hp).1).two_le)
    have hmul := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 3)
    have heq : 3 * (4 / (z : ℝ)) = 12 / (z : ℝ) := by ring
    linarith only [hmul, heq]
  set y := ∑ p ∈ SP \ Sz, (3 * g p)
  have hy0 : 0 ≤ y := Finset.sum_nonneg fun p hp => by have := hgnn p (Finset.mem_sdiff.mp hp).1; linarith only [this]
  have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show 1 ≤ z by omega)
  have hy12 : y ≤ 12 := hy.trans (by rw [div_le_iff₀ (by linarith only [hz1])]; linarith only [hz1])
  have hexp : Real.exp y - 1 ≤ y * Real.exp 12 := by
    have h1 : 1 - y ≤ Real.exp (-y) := by linarith only [Real.add_one_le_exp (-y)]
    have h2 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
    have h3 : Real.exp y ≤ Real.exp 12 := Real.exp_le_exp.mpr hy12
    have h4 : 0 < Real.exp y := Real.exp_pos y
    nlinarith [mul_le_mul_of_nonneg_left h1 h4.le, mul_le_mul_of_nonneg_left h3 hy0]
  have hT := KcSpe.singular_prod_le_exp (SP \ Sz) (fun p => 3 * g p)
    fun p hp => by have := hgnn p (Finset.mem_sdiff.mp hp).1; linarith only [this]
  have hT1 : (∏ p ∈ SP \ Sz, (1 + 3 * g p)) - 1 ≤ 12 / (z : ℝ) * Real.exp 12 := by
    have := mul_le_mul_of_nonneg_right hy (Real.exp_pos 12).le
    linarith only [hT, hexp, this]
  have hdiff : ∏ p ∈ SP, (1 + 3 * g p) - ∏ p ∈ Sz, (1 + 3 * g p) ≤
      Real.exp 12 * (12 / (z : ℝ) * Real.exp 12) := by
    rw [← hsplit]
    have e : (∏ p ∈ SP \ Sz, (1 + 3 * g p)) * (∏ p ∈ Sz, (1 + 3 * g p)) - ∏ p ∈ Sz, (1 + 3 * g p) =
        (∏ p ∈ Sz, (1 + 3 * g p)) * ((∏ p ∈ SP \ Sz, (1 + 3 * g p)) - 1) := by ring
    rw [e]
    exact mul_le_mul hEz hT1 (by
      have h1 : (1 : ℝ) ≤ ∏ p ∈ SP \ Sz, (1 + 3 * g p) := by
        have h2 : (∏ _p ∈ SP \ Sz, (1 : ℝ)) ≤ ∏ p ∈ SP \ Sz, (1 + 3 * g p) :=
          Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun p hp => by
            have := hgnn p (Finset.mem_sdiff.mp hp).1; linarith only [this])
        simpa using h2
      linarith only [h1]) (Real.exp_pos 12).le
  have hmul := mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ 2 * ((N : ℝ) + 1))
  refine hmul.trans_eq ?_
  rw [show (24 : ℝ) = 12 + 12 by norm_num, Real.exp_add]; ring

private lemma trunc_diff_sq_avg (N P z : ℕ) (hz : 3 ≤ z) (hzP : 4 ^ z ≤ P) :
    ∑ n ∈ (Finset.Icc (N + 1) (2 * N + 1)).filter Even,
      (GoldbachDensity.truncatedSingular n P - KcSq.kS n) ^ 2 ≤
    (72 * Real.exp 24 + 864 * KcSq.kC2 ^ 2 * Real.exp 9 + 216 * KcSq.kC2 ^ 2 * Real.exp 18) *
      ((N : ℝ) + 1) / (z : ℝ) := by
  have hzP' : z ≤ P := (Nat.lt_pow_self (by norm_num : 1 < 4)).le.trans hzP
  have hz3R : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hC2_diff : 0 ≤ KcSq.kC2P z - KcSq.kC2 ∧ KcSq.kC2P z - KcSq.kC2 ≤ (6 / (z : ℝ)) * KcSq.kC2 := by
    have hle := KcSq.kC2_le_kC2P z
    have hmul := KcSq.kC2P_mul_le_kC2 z (by omega)
    have hpos := KcSq.kC2P_pos z
    have h2z : 2 / (z : ℝ) ≤ 2 / 3 := by
      rw [div_le_div_iff₀ (by linarith only [hz3R]) (by norm_num)]; linarith only [hz3R]
    have h3C : KcSq.kC2P z ≤ 3 * KcSq.kC2 := by nlinarith only [hmul, hpos, h2z]
    have hdist : KcSq.kC2P z * (1 - 2 / (z : ℝ)) = KcSq.kC2P z - (2 / (z : ℝ)) * KcSq.kC2P z := by ring
    have hsub : KcSq.kC2P z - KcSq.kC2 ≤ (2 / (z : ℝ)) * KcSq.kC2P z := by linarith only [hmul, hdist]
    have hsub2 := mul_le_mul_of_nonneg_left h3C (by positivity : 0 ≤ 2 / (z : ℝ))
    have h6 : (2 / (z : ℝ)) * (3 * KcSq.kC2) = (6 / (z : ℝ)) * KcSq.kC2 := by ring
    exact ⟨by linarith only [hle], hsub.trans (by linarith only [hsub2, h6])⟩
  have hpt : ∀ n ∈ (Finset.Icc (N + 1) (2 * N + 1)).filter Even,
      (GoldbachDensity.truncatedSingular n P - KcSq.kS n) ^ 2 ≤
        3 * (∏ p ∈ GoldbachDensity.primesThrough P, (1 + |GoldbachDensity.localTerm n p|) -
          ∏ p ∈ GoldbachDensity.primesThrough z, (1 + |GoldbachDensity.localTerm n p|)) ^ 2 +
        (108 / (z : ℝ)) * (KcSq.kS n) ^ 2 +
        12 * KcSq.kC2 ^ 2 *
          (∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ≤ z),
            ((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 2 *
          ((∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => z < p),
            ((p : ℝ) - 1) / ((p : ℝ) - 2)) - 1) ^ 2 := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, heven⟩
    have hn_pos : 0 < n := by have := (Finset.mem_Icc.mp hnI).1; omega
    have hclose := KcSpe.singular_trunc_close n P z ((primorial_le_four_pow z).trans hzP) hzP'
    have hE := KcSq.finite_singular_identity n z hn_pos heven (by omega)
    set E := ∏ p ∈ GoldbachDensity.primesThrough z, (1 + GoldbachDensity.localTerm n p)
    set D := ∏ p ∈ GoldbachDensity.primesThrough P, (1 + |GoldbachDensity.localTerm n p|) -
      ∏ p ∈ GoldbachDensity.primesThrough z, (1 + |GoldbachDensity.localTerm n p|)
    set F := n.primeFactors.filter (fun p => 2 < p)
    set A := ∏ p ∈ F.filter (fun p => p ≤ z), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    set B := ∏ p ∈ F.filter (fun p => z < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    have hA1 : 1 ≤ A := KcSpe.singular_ratio_ge_one _ fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hB1 : 1 ≤ B := KcSpe.singular_ratio_ge_one _ fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hS_eq : KcSq.kS n = 2 * KcSq.kC2 * (B * A) := by
      unfold KcSq.kS
      rw [← Finset.prod_filter_mul_prod_filter_not F (fun p => z < p)]
      have hc : F.filter (fun p => ¬ z < p) = F.filter (fun p => p ≤ z) :=
        Finset.filter_congr fun _ _ => not_lt
      rw [hc]
    have hsplit : GoldbachDensity.truncatedSingular n P - KcSq.kS n =
        (GoldbachDensity.truncatedSingular n P - E) +
        (2 * (KcSq.kC2P z - KcSq.kC2) * A) -
        (2 * KcSq.kC2 * A * (B - 1)) := by
      rw [hE, hS_eq]; ring
    have h3sq : (GoldbachDensity.truncatedSingular n P - KcSq.kS n) ^ 2 ≤
        3 * (GoldbachDensity.truncatedSingular n P - E) ^ 2 +
        3 * (2 * (KcSq.kC2P z - KcSq.kC2) * A) ^ 2 +
        3 * (2 * KcSq.kC2 * A * (B - 1)) ^ 2 := by
      rw [hsplit]
      set u := GoldbachDensity.truncatedSingular n P - E
      set v := 2 * (KcSq.kC2P z - KcSq.kC2) * A
      set w := 2 * KcSq.kC2 * A * (B - 1)
      nlinarith [sq_nonneg (u - v), sq_nonneg (u + w), sq_nonneg (v + w)]
    have hDsq : (GoldbachDensity.truncatedSingular n P - E) ^ 2 ≤ D ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hclose 2
    have h2C2_pos : 0 < 2 * KcSq.kC2 := by linarith only [KcSpe.singular_two_kC2]
    have hA_le_S : 2 * KcSq.kC2 * A ≤ KcSq.kS n := by
      rw [hS_eq]
      have h1 : A ≤ B * A := le_mul_of_one_le_left (by linarith only [hA1]) hB1
      have := mul_le_mul_of_nonneg_left h1 h2C2_pos.le
      linarith only [this]
    have hmid : (2 * (KcSq.kC2P z - KcSq.kC2) * A) ^ 2 ≤ (36 / (z : ℝ)) * (KcSq.kS n) ^ 2 := by
      have h1 : 0 ≤ 2 * (KcSq.kC2P z - KcSq.kC2) * A := by nlinarith only [hC2_diff.1, hA1]
      have h2 : 2 * (KcSq.kC2P z - KcSq.kC2) * A ≤ (6 / (z : ℝ)) * KcSq.kS n := by
        have ha : 2 * (KcSq.kC2P z - KcSq.kC2) * A ≤ (6 / (z : ℝ)) * (2 * KcSq.kC2 * A) := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC2_diff.2 (by norm_num : (0 : ℝ) ≤ 2))
            (by linarith only [hA1])
          linarith only [this]
        have hb := mul_le_mul_of_nonneg_left hA_le_S (by positivity : 0 ≤ 6 / (z : ℝ))
        exact ha.trans hb
      have h3 : (2 * (KcSq.kC2P z - KcSq.kC2) * A) ^ 2 ≤ ((6 / (z : ℝ)) * KcSq.kS n) ^ 2 :=
        pow_le_pow_left₀ h1 h2 2
      have h4 : (6 / (z : ℝ)) ^ 2 ≤ 36 / (z : ℝ) := by
        rw [div_pow, show (6 : ℝ) ^ 2 = 36 by norm_num, div_le_div_iff₀ (by positivity) (by linarith only [hz3R])]
        nlinarith only [hz3R]
      rw [mul_pow (6 / (z : ℝ)) (KcSq.kS n) 2] at h3
      exact h3.trans (mul_le_mul_of_nonneg_right h4 (sq_nonneg (KcSq.kS n)))
    have h3eq : 3 * (2 * KcSq.kC2 * A * (B - 1)) ^ 2 = 12 * KcSq.kC2 ^ 2 * A ^ 2 * (B - 1) ^ 2 := by ring
    have h108eq : 3 * ((36 / (z : ℝ)) * (KcSq.kS n) ^ 2) = (108 / (z : ℝ)) * (KcSq.kS n) ^ 2 := by ring
    linarith only [h3sq, hDsq, hmid, h3eq, h108eq]
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsub : (Finset.Icc (N + 1) (2 * N + 1)).filter Even ⊆ Finset.Icc (N + 1) (2 * N + 1) :=
    Finset.filter_subset _ _
  have hS1 : ∑ n ∈ (Finset.Icc (N + 1) (2 * N + 1)).filter Even,
      (∏ p ∈ GoldbachDensity.primesThrough P, (1 + |GoldbachDensity.localTerm n p|) -
        ∏ p ∈ GoldbachDensity.primesThrough z, (1 + |GoldbachDensity.localTerm n p|)) ^ 2 ≤
      24 * Real.exp 24 * ((N : ℝ) + 1) / (z : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _).trans (trunc_tail_sq_avg N P z hz hzP')
  have hS2 : ∑ n ∈ (Finset.Icc (N + 1) (2 * N + 1)).filter Even, (KcSq.kS n) ^ 2 ≤
      8 * KcSq.kC2 ^ 2 * Real.exp 9 * ((N : ℝ) + 1) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _).trans (sum_sq_kS N)
  have hS3 : ∑ n ∈ (Finset.Icc (N + 1) (2 * N + 1)).filter Even,
      12 * KcSq.kC2 ^ 2 *
        (∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ≤ z),
          ((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 2 *
        ((∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => z < p),
          ((p : ℝ) - 1) / ((p : ℝ) - 2)) - 1) ^ 2 ≤
      216 * KcSq.kC2 ^ 2 * Real.exp 18 * ((N : ℝ) + 1) / (z : ℝ) := by
    have hfac : ∀ n : ℕ, 12 * KcSq.kC2 ^ 2 *
        (∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ≤ z),
          ((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 2 *
        ((∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => z < p),
          ((p : ℝ) - 1) / ((p : ℝ) - 2)) - 1) ^ 2 =
        (12 * KcSq.kC2 ^ 2) *
        ((∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ≤ z),
          ((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 2 *
        ((∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => z < p),
          ((p : ℝ) - 1) / ((p : ℝ) - 2)) - 1) ^ 2) := fun _ => by ring
    simp_rw [hfac]
    rw [← Finset.mul_sum]
    have hle := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
      mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans (big_prime_sq_avg N z hz)
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 12 * KcSq.kC2 ^ 2)
    refine hmul.trans_eq ?_; ring
  have hT1 := mul_le_mul_of_nonneg_left hS1 (by norm_num : (0 : ℝ) ≤ 3)
  have hT2 := mul_le_mul_of_nonneg_left hS2 (by positivity : 0 ≤ 108 / (z : ℝ))
  have hsum_eq : (72 * Real.exp 24 + 864 * KcSq.kC2 ^ 2 * Real.exp 9 + 216 * KcSq.kC2 ^ 2 * Real.exp 18) *
      ((N : ℝ) + 1) / (z : ℝ) =
      3 * (24 * Real.exp 24 * ((N : ℝ) + 1) / (z : ℝ)) +
      (108 / (z : ℝ)) * (8 * KcSq.kC2 ^ 2 * Real.exp 9 * ((N : ℝ) + 1)) +
      216 * KcSq.kC2 ^ 2 * Real.exp 18 * ((N : ℝ) + 1) / (z : ℝ) := by ring
  linarith only [hT1, hT2, hS3, hsum_eq]

private lemma variance_band_at_one (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ (Mexp : ℕ) (Cv N0 : ℝ), 0 < Cv ∧ 16 ≤ N0 ∧
      ∀ N : ℝ, N0 ≤ N → 1 ≤ Real.log N → ∀ H : ℕ, N ^ (θ / 2) ≤ (H : ℝ) → (H : ℝ) ≤ 3 * N ^ θ →
        let P : ℕ := (Nat.log 2 (H + 2)) ^ Mexp
        1 ≤ P ∧ 2 ≤ H ∧ 10 * H ≤ Nat.floor N ∧ 3 ≤ Nat.log 4 P ∧
        Real.log (Real.log N) ≤ (Nat.log 4 P : ℝ) ∧
        (∫ α in (0 : ℝ)..1, ‖KcSpe.kA H α‖ ^ 2 *
            ‖KcSpe.kY (KcSpe.kX N) α - KcSpe.kYr P (KcSpe.kX N) α‖ ^ 2) ≤
          Cv * (KcSpe.kX N : ℝ) * (H : ℝ) ^ 2 / Real.log (KcSpe.kX N : ℝ) := by
  obtain ⟨Cv, N0, hCv, hN0, hvar⟩ := KcSpmP.variance_band_AP 1 θ le_rfl hθ0 hθ1
  refine ⟨2 * (Nat.ceil (1 : ℝ) + 3) + 16, Cv, N0, hCv, hN0, fun N hN hL1 H hHlo hHhi => ?_⟩
  have h1 : ((1 : ℕ) : ℝ) ≤ (Real.log N) ^ (1 : ℝ) := by simpa using hL1
  obtain ⟨hP1, hH2, h10, _, _, hz3, hzll, hv⟩ := hvar N 1 hN le_rfl h1 H hHlo hHhi
  refine ⟨hP1, hH2, h10, ?_, ?_, ?_⟩
  · simpa only [Nat.div_one] using hz3
  · simpa only [Nat.div_one] using hzll
  · simpa only [Nat.cast_one, div_one] using hv

private lemma model_band_err_1 (Mexp : ℕ) (θ Cm : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hCm : 0 ≤ Cm) :
    let PB : ℕ → ℕ := fun H => (Nat.log 2 (H + 2)) ^ Mexp
    ∃ N0 : ℝ, 16 ≤ N0 ∧ ∀ (N : ℝ) (H : ℕ), N0 ≤ N → N ^ (θ / 2) ≤ (H : ℝ) → (H : ℝ) ≤ 3 * N ^ θ →
      Cm * (PB H : ℝ) ^ 2 * Real.sqrt (H : ℝ) * (Real.log (2 * (PB H : ℝ) * (H : ℝ))) ^ 2 *
        Real.log (Real.log N) ≤ (H : ℝ) := by
  intro PB
  have hev : ∀ᶠ N : ℝ in atTop,
      16 ≤ N ∧
      2 * (3 * Real.log N) ^ Mexp * (3 * N ^ θ) ≤ N ^ 4 ∧
      Cm * (3 * Real.log N) ^ (2 * Mexp) * (4 * Real.log N) ^ 2 * Real.log N ≤ N ^ (θ / 4) := by
    have hpoly1 := KcSpe.params_poly Mexp (6 * 3 ^ Mexp) (4 - θ) (by linarith only [hθ1])
    have hpoly2 := KcSpe.params_poly (2 * Mexp + 3) ((Cm + 1) * 3 ^ (2 * Mexp) * 16) (θ / 4) (by positivity)
    filter_upwards [Filter.eventually_ge_atTop (16 : ℝ), hpoly1, hpoly2] with N h16 hp1 hp2
    have hNpos : 0 < N := by linarith only [h16]
    have hLpos : 0 < Real.log N := Real.log_pos (by linarith only [h16])
    refine ⟨h16, ?_, ?_⟩
    · have h1 : 2 * (3 * Real.log N) ^ Mexp * (3 * N ^ θ) =
          ((6 * 3 ^ Mexp) * (Real.log N) ^ Mexp) * N ^ θ := by rw [mul_pow]; ring
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_right hp1 (Real.rpow_nonneg hNpos.le θ)
      refine h2.trans_eq ?_
      rw [← Real.rpow_add hNpos, show (4 - θ) + θ = (4 : ℕ) by norm_num, Real.rpow_natCast]
    · have h1 : Cm * (3 * Real.log N) ^ (2 * Mexp) * (4 * Real.log N) ^ 2 * Real.log N ≤
          ((Cm + 1) * 3 ^ (2 * Mexp) * 16) * (Real.log N) ^ (2 * Mexp + 3) := by
        have hpow : (3 * Real.log N) ^ (2 * Mexp) * (4 * Real.log N) ^ 2 * Real.log N =
            (3 ^ (2 * Mexp) * 16) * (Real.log N) ^ (2 * Mexp + 3) := by
          rw [mul_pow, mul_pow, pow_add]; ring
        have hnn : 0 ≤ (3 * Real.log N) ^ (2 * Mexp) * (4 * Real.log N) ^ 2 * Real.log N := by positivity
        have hmul := mul_le_mul_of_nonneg_right (show Cm ≤ Cm + 1 by linarith) hnn
        calc
          Cm * (3 * Real.log N) ^ (2 * Mexp) * (4 * Real.log N) ^ 2 * Real.log N
              = Cm * ((3 * Real.log N) ^ (2 * Mexp) * (4 * Real.log N) ^ 2 * Real.log N) := by ring
          _ ≤ (Cm + 1) * ((3 * Real.log N) ^ (2 * Mexp) * (4 * Real.log N) ^ 2 * Real.log N) := hmul
          _ = ((Cm + 1) * 3 ^ (2 * Mexp) * 16) * (Real.log N) ^ (2 * Mexp + 3) := by rw [hpow]; ring
      exact h1.trans hp2
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  refine ⟨max N0 16, le_max_right _ _, fun N H hN hH_lo hH_hi => ?_⟩
  obtain ⟨h16, hprod4, hmain⟩ := hN0 N (le_trans (le_max_left _ _) hN)
  have hNpos : 0 < N := by linarith only [h16]
  have hLpos : 0 < Real.log N := Real.log_pos (by linarith only [h16])
  have hHpos : (0 : ℝ) < (H : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hH_lo
  have hP_up : (PB H : ℝ) ≤ (3 * Real.log N) ^ Mexp := by
    let m : ℕ := Nat.log 2 (H + 2)
    have h1 : (2 : ℝ) ^ m ≤ (H : ℝ) + 2 := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : H + 2 ≠ 0)
    have h2 : (H : ℝ) + 2 ≤ N ^ 2 := by
      have : N ^ θ ≤ N := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by linarith only [h16]) hθ1.le
      nlinarith only [hH_hi, this, h16]
    have h3 : (m : ℝ) * Real.log 2 ≤ 2 * Real.log N := by
      calc (m : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ m) := by rw [Real.log_pow]
        _ ≤ Real.log (N ^ 2) := Real.log_le_log (by positivity) (h1.trans h2)
        _ = 2 * Real.log N := by rw [Real.log_pow]; push_cast; ring
    have hl2 := Real.log_two_gt_d9
    have hm : (m : ℝ) ≤ 3 * Real.log N := by nlinarith only [h3, hl2, Nat.cast_nonneg (α := ℝ) m]
    dsimp [PB]; push_cast; exact pow_le_pow_left₀ (Nat.cast_nonneg m) hm Mexp
  have hP1 : 1 ≤ PB H := by
    have hH2 : 2 ≤ H := by
      by_cases hH1 : 2 ≤ H
      · exact hH1
      · exfalso
        have h1 : (1 : ℝ) ≤ N ^ (θ / 2) := Real.one_le_rpow (by linarith only [h16]) (by positivity)
        have hH_le1 : (H : ℝ) ≤ 1 := by exact_mod_cast (show H ≤ 1 by omega)
        have hgt1 : 1 < N ^ (θ / 2) := Real.one_lt_rpow (by linarith only [h16]) (by positivity)
        linarith only [hH_lo, hH_le1, hgt1]
    dsimp [PB]; exact Nat.one_le_pow _ _ (Nat.log_pos (by norm_num) (by omega))
  have hPpos : (0 : ℝ) < (PB H : ℝ) := by exact_mod_cast (show 0 < PB H by omega)
  have h2PH_ge1 : 1 ≤ 2 * (PB H : ℝ) * (H : ℝ) := by
    have hP1r : (1 : ℝ) ≤ (PB H : ℝ) := by exact_mod_cast hP1
    have hH1r : (1 : ℝ) ≤ (H : ℝ) := (Real.one_le_rpow (by linarith only [h16]) (by positivity)).trans hH_lo
    nlinarith only [hP1r, hH1r]
  have hlog_2PH : Real.log (2 * (PB H : ℝ) * (H : ℝ)) ≤ 4 * Real.log N := by
    have h1 : 2 * (PB H : ℝ) * (H : ℝ) ≤ 2 * (3 * Real.log N) ^ Mexp * (3 * N ^ θ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hP_up (by norm_num)) hH_hi hHpos.le (by positivity)
    calc Real.log (2 * (PB H : ℝ) * (H : ℝ))
        ≤ Real.log (N ^ 4) := Real.log_le_log (by positivity) (h1.trans hprod4)
      _ = 4 * Real.log N := by rw [Real.log_pow]; push_cast; ring
  have hll_pos : 0 < Real.log (Real.log N) := KcSpe.loglog_pos h16
  have hll_le : Real.log (Real.log N) ≤ Real.log N := by linarith only [Real.log_le_sub_one_of_pos hLpos]
  have hP2 : (PB H : ℝ) ^ 2 ≤ (3 * Real.log N) ^ (2 * Mexp) := by
    have := pow_le_pow_left₀ hPpos.le hP_up 2
    rwa [← pow_mul, mul_comm Mexp 2] at this
  have hL2 : (Real.log (2 * (PB H : ℝ) * (H : ℝ))) ^ 2 ≤ (4 * Real.log N) ^ 2 :=
    pow_le_pow_left₀ (Real.log_nonneg h2PH_ge1) hlog_2PH 2
  have hsqrtH : N ^ (θ / 4) ≤ Real.sqrt (H : ℝ) := by
    rw [Real.le_sqrt (Real.rpow_nonneg hNpos.le _) hHpos.le]
    refine le_trans (le_of_eq ?_) hH_lo
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; push_cast; ring
  have hfac : Cm * (PB H : ℝ) ^ 2 * (Real.log (2 * (PB H : ℝ) * (H : ℝ))) ^ 2 *
      Real.log (Real.log N) ≤ Real.sqrt (H : ℝ) := by
    have h1 : (PB H : ℝ) ^ 2 * (Real.log (2 * (PB H : ℝ) * (H : ℝ))) ^ 2 * Real.log (Real.log N) ≤
        (3 * Real.log N) ^ (2 * Mexp) * (4 * Real.log N) ^ 2 * Real.log N :=
      mul_le_mul (mul_le_mul hP2 hL2 (sq_nonneg _) (by positivity)) hll_le hll_pos.le (by positivity)
    have h2 : Cm * (PB H : ℝ) ^ 2 * (Real.log (2 * (PB H : ℝ) * (H : ℝ))) ^ 2 * Real.log (Real.log N) ≤
        Cm * (3 * Real.log N) ^ (2 * Mexp) * (4 * Real.log N) ^ 2 * Real.log N := by
      have := mul_le_mul_of_nonneg_left h1 hCm
      linarith only [this]
    exact h2.trans (hmain.trans hsqrtH)
  have hmul := mul_le_mul_of_nonneg_right hfac (Real.sqrt_nonneg (H : ℝ))
  rw [Real.mul_self_sqrt hHpos.le] at hmul
  linarith only [hmul]

private lemma kw_le_log {m M : ℕ} (hm : m ≤ M) (hM : 1 ≤ M) :
    KcSpe.kw m ≤ Real.log (M : ℝ) := by
  unfold KcSpe.kw
  split_ifs with hp
  · exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hm)
  · exact Real.log_nonneg (by exact_mod_cast hM)

private lemma endpoint_second_moment (Mexp : ℕ) (θ Cv Cm N h : ℝ)
    (_hθ0 : 0 < θ) (hCv : 0 < Cv) (hN16 : 16 ≤ N) (hh_lo : N ^ θ ≤ h) (hh_hi : h ≤ 2 * N ^ θ)
    (hll1 : 1 ≤ Real.log (Real.log N))
    (h2Nth_le : 2 * N ^ θ ≤ N / 2)
    (hlog4_Nth : (Real.log (4 * N)) ^ 4 * Real.log (Real.log N) ≤ N ^ θ)
    (hll_Nth : Real.log (Real.log N) ≤ N ^ θ)
    (hvar : ∀ H : ℕ, N ^ (θ / 2) ≤ (H : ℝ) → (H : ℝ) ≤ 3 * N ^ θ →
      let P : ℕ := (Nat.log 2 (H + 2)) ^ Mexp
      1 ≤ P ∧ 2 ≤ H ∧ 10 * H ≤ Nat.floor N ∧ 3 ≤ Nat.log 4 P ∧
      Real.log (Real.log N) ≤ (Nat.log 4 P : ℝ) ∧
      (∫ α in (0 : ℝ)..1, ‖KcSpe.kA H α‖ ^ 2 *
          ‖KcSpe.kY (KcSpe.kX N) α - KcSpe.kYr P (KcSpe.kX N) α‖ ^ 2) ≤
        Cv * (KcSpe.kX N : ℝ) * (H : ℝ) ^ 2 / Real.log (KcSpe.kX N : ℝ))
    (hmod : ∀ (P H n : ℕ), 1 ≤ P → 2 ≤ H → H < n →
      ‖KcSpe.kMm P H n - (H : ℂ) * KcSpe.kSp P n‖ ≤
        Cm * (P : ℝ) ^ 2 * Real.sqrt (H : ℝ) * (Real.log (2 * (P : ℝ) * (H : ℝ))) ^ 2 ∧
      ‖KcSpe.kMp P H n - (H : ℂ) * KcSpe.kSp P n‖ ≤
        Cm * (P : ℝ) ^ 2 * Real.sqrt (H : ℝ) * (Real.log (2 * (P : ℝ) * (H : ℝ))) ^ 2)
    (hmod_err : ∀ H : ℕ, N ^ (θ / 2) ≤ (H : ℝ) → (H : ℝ) ≤ 3 * N ^ θ →
      let P : ℕ := (Nat.log 2 (H + 2)) ^ Mexp
      Cm * (P : ℝ) ^ 2 * Real.sqrt (H : ℝ) * (Real.log (2 * (P : ℝ) * (H : ℝ))) ^ 2 *
        Real.log (Real.log N) ≤ (H : ℝ)) :
    let CS2 : ℝ := 8 * KcSq.kC2 ^ 2 * Real.exp 9
    let Ctr : ℝ := 72 * Real.exp 24 + 864 * KcSq.kC2 ^ 2 * Real.exp 9 + 216 * KcSq.kC2 ^ 2 * Real.exp 18
    let Cep : ℝ := max (4 + 4 * CS2) (12 * Cv + 6 + 6 * Ctr)
    let E : ℝ := 1 / Real.log (Real.log N)
    let NS : Finset ℕ := (Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter Even
    ∀ x ≤ Nat.floor h,
      (∑ n ∈ NS, (KcSpe.kRm x n - (x : ℝ) * KcSq.kS n) ^ 2) ≤ Cep * N * h ^ 2 * E ∧
      (∑ n ∈ NS, (KcSpe.kRp x n - (x : ℝ) * KcSq.kS n) ^ 2) ≤ Cep * N * h ^ 2 * E := by
  intro CS2 Ctr Cep E NS x hx
  have hCS2_nn : 0 ≤ CS2 := by dsimp [CS2]; positivity
  have hCtr_pos : 0 < Ctr := by dsimp [Ctr]; positivity
  have hNpos : 0 < N := by linarith only [hN16]
  have hLpos : 0 < Real.log N := Real.log_pos (by linarith only [hN16])
  have hll_pos : 0 < Real.log (Real.log N) := KcSpe.loglog_pos hN16
  have hE_eq : E = 1 / Real.log (Real.log N) := rfl
  have hNth_pos : 0 < N ^ θ := Real.rpow_pos_of_pos hNpos θ
  have hh_pos : 0 < h := lt_of_lt_of_le hNth_pos hh_lo
  let Nn : ℕ := Nat.floor N
  have hNn_le : (Nn : ℝ) ≤ N := Nat.floor_le hNpos.le
  have hNn_gt : N - 1 < (Nn : ℝ) := Nat.sub_one_lt_floor N
  have hNn1 : 1 ≤ Nn := by
    have : (1 : ℝ) ≤ (Nn : ℝ) := by linarith only [hNn_gt, hN16]
    exact_mod_cast this
  have hfl2N_le : Nat.floor (2 * N) ≤ 2 * Nn + 1 := by
    have a1 : (Nat.floor (2 * N) : ℝ) ≤ 2 * N := Nat.floor_le (by positivity)
    have a2 : (Nat.floor (2 * N) : ℝ) < 2 * (Nn : ℝ) + 2 := by linarith only [a1, hNn_gt]
    have a3 : Nat.floor (2 * N) < 2 * Nn + 2 := by exact_mod_cast a2
    omega
  have hNS_sub_ev : NS ⊆ (Finset.Icc (Nn + 1) (2 * Nn + 1)).filter Even := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, he⟩
    rcases Finset.mem_Icc.mp hnI with ⟨h1, h2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2.trans hfl2N_le⟩, he⟩
  have hNS_sub_I : NS ⊆ Finset.Icc (Nn + 1) (2 * Nn + 1) := hNS_sub_ev.trans (Finset.filter_subset _ _)
  have hNS_card : (NS.card : ℝ) ≤ 2 * N := by
    have h1 : NS.card ≤ (Finset.Icc (Nn + 1) (Nat.floor (2 * N))).card := Finset.card_filter_le _ _
    have h2 : (Finset.Icc (Nn + 1) (Nat.floor (2 * N))).card ≤ Nat.floor (2 * N) := by
      rw [Nat.card_Icc]; omega
    exact (Nat.cast_le (α := ℝ).mpr (h1.trans h2)).trans (Nat.floor_le (by positivity))
  have hsum_S2_NS : ∑ n ∈ NS, (KcSq.kS n) ^ 2 ≤ 2 * CS2 * N := by
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hNS_sub_I fun _ _ _ => sq_nonneg _).trans (sum_sq_kS Nn)
    have hNn1_2N : (Nn : ℝ) + 1 ≤ 2 * N := by linarith only [hNn_le, hN16]
    have h2 := mul_le_mul_of_nonneg_left hNn1_2N hCS2_nn
    linarith only [h1, h2]
  have hx_le_h : (x : ℝ) ≤ h := (Nat.cast_le (α := ℝ).mpr hx).trans (Nat.floor_le hh_pos.le)
  by_cases hx_small : (x : ℝ) < N ^ (θ / 2)
  · have hsq_th : (N ^ (θ / 2)) ^ 2 = N ^ θ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; push_cast; ring
    have hx2_le_Nth : (x : ℝ) ^ 2 ≤ N ^ θ := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg x) hx_small.le 2
      rwa [hsq_th] at this
    have htriv_x : ∀ (f : ℕ → ℕ → ℕ),
        (∀ n ∈ NS, ∀ t ∈ Finset.Icc 1 x, f n t ≤ Nat.floor (4 * N)) →
        ∑ n ∈ NS, ((∑ t ∈ Finset.Icc 1 x, KcSpe.kw t * KcSpe.kw (f n t)) - (x : ℝ) * KcSq.kS n) ^ 2 ≤
          Cep * N * h ^ 2 * E := by
      intro f hf
      have hfl4_ge1 : 1 ≤ Nat.floor (4 * N) := by
        have : (1 : ℝ) ≤ (Nat.floor (4 * N) : ℝ) := by linarith only [Nat.sub_one_lt_floor (4 * N), hN16]
        exact_mod_cast this
      have hlog4_le : Real.log ((Nat.floor (4 * N) : ℕ) : ℝ) ≤ Real.log (4 * N) :=
        Real.log_le_log (by exact_mod_cast (show 0 < Nat.floor (4 * N) by omega)) (Nat.floor_le (by positivity))
      have hlog4_nn : 0 ≤ Real.log (4 * N) := Real.log_nonneg (by linarith only [hN16])
      have hpt : ∀ n ∈ NS,
          ((∑ t ∈ Finset.Icc 1 x, KcSpe.kw t * KcSpe.kw (f n t)) - (x : ℝ) * KcSq.kS n) ^ 2 ≤
            2 * (x : ℝ) ^ 2 * (Real.log (4 * N)) ^ 4 + 2 * (x : ℝ) ^ 2 * (KcSq.kS n) ^ 2 := by
        intro n hn
        have hsum_nn : 0 ≤ ∑ t ∈ Finset.Icc 1 x, KcSpe.kw t * KcSpe.kw (f n t) :=
          Finset.sum_nonneg fun t _ => mul_nonneg (KcSpmP.kw_nonneg t) (KcSpmP.kw_nonneg (f n t))
        have hsum_ub : ∑ t ∈ Finset.Icc 1 x, KcSpe.kw t * KcSpe.kw (f n t) ≤ (x : ℝ) * (Real.log (4 * N)) ^ 2 := by
          have ht_le : ∀ t ∈ Finset.Icc 1 x, KcSpe.kw t * KcSpe.kw (f n t) ≤ (Real.log (4 * N)) ^ 2 := by
            intro t ht
            have ht_le_4N : t ≤ Nat.floor (4 * N) := by
              have h1 : (t : ℝ) ≤ (x : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ht).2
              have h2 : (t : ℝ) ≤ (Nat.floor (4 * N) : ℝ) := by
                linarith only [h1, hx_le_h, hh_hi, h2Nth_le, Nat.sub_one_lt_floor (4 * N), hN16]
              exact_mod_cast h2
            have h1 : KcSpe.kw t ≤ Real.log (4 * N) := (kw_le_log ht_le_4N hfl4_ge1).trans hlog4_le
            have h2 : KcSpe.kw (f n t) ≤ Real.log (4 * N) := (kw_le_log (hf n hn t ht) hfl4_ge1).trans hlog4_le
            have hmul := mul_le_mul h1 h2 (KcSpmP.kw_nonneg _) hlog4_nn
            rwa [← sq] at hmul
          have h1 := (Finset.sum_le_sum ht_le).trans (by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul])
          simpa using h1
        have h1 : (∑ t ∈ Finset.Icc 1 x, KcSpe.kw t * KcSpe.kw (f n t)) ^ 2 ≤
            (x : ℝ) ^ 2 * (Real.log (4 * N)) ^ 4 := by
          have := pow_le_pow_left₀ hsum_nn hsum_ub 2
          refine this.trans_eq ?_; ring
        have h2 : ((x : ℝ) * KcSq.kS n) ^ 2 = (x : ℝ) ^ 2 * (KcSq.kS n) ^ 2 := by ring
        nlinarith only [sq_nonneg ((∑ t ∈ Finset.Icc 1 x, KcSpe.kw t * KcSpe.kw (f n t)) + (x : ℝ) * KcSq.kS n), h1, h2]
      refine (Finset.sum_le_sum hpt).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      have hx2_log4 : (x : ℝ) ^ 2 * (Real.log (4 * N)) ^ 4 ≤ h ^ 2 * E := by
        have h1 : (x : ℝ) ^ 2 * (Real.log (4 * N)) ^ 4 * Real.log (Real.log N) ≤ N ^ θ * N ^ θ := by
          have ha := mul_le_mul_of_nonneg_left hlog4_Nth (sq_nonneg (x : ℝ))
          have hb := mul_le_mul_of_nonneg_right hx2_le_Nth hNth_pos.le
          linarith only [ha, hb]
        have h2 : N ^ θ * N ^ θ ≤ h ^ 2 := by nlinarith only [hh_lo, hNth_pos]
        rw [hE_eq, mul_one_div, le_div_iff₀ hll_pos]
        exact h1.trans h2
      have hA : (NS.card : ℝ) * (2 * (x : ℝ) ^ 2 * (Real.log (4 * N)) ^ 4) ≤ 4 * N * h ^ 2 * E := by
        have h1 := mul_le_mul_of_nonneg_right hNS_card (by positivity : 0 ≤ 2 * (x : ℝ) ^ 2 * (Real.log (4 * N)) ^ 4)
        have h2 : 2 * N * (2 * (x : ℝ) ^ 2 * (Real.log (4 * N)) ^ 4) ≤ 4 * N * (h ^ 2 * E) := by
          have := mul_le_mul_of_nonneg_left hx2_log4 (by positivity : 0 ≤ 4 * N)
          linarith only [this]
        linarith only [h1, h2]
      have hx2_E : (x : ℝ) ^ 2 ≤ h ^ 2 * E := by
        have h1 : (x : ℝ) ^ 2 * Real.log (Real.log N) ≤ N ^ θ * N ^ θ :=
          mul_le_mul hx2_le_Nth hll_Nth hll_pos.le hNth_pos.le
        have h2 : N ^ θ * N ^ θ ≤ h ^ 2 := by nlinarith only [hh_lo, hNth_pos]
        rw [hE_eq, mul_one_div, le_div_iff₀ hll_pos]
        exact h1.trans h2
      have hB : 2 * (x : ℝ) ^ 2 * ∑ n ∈ NS, (KcSq.kS n) ^ 2 ≤ 4 * CS2 * N * h ^ 2 * E := by
        have h1 := mul_le_mul_of_nonneg_left hsum_S2_NS (by positivity : 0 ≤ 2 * (x : ℝ) ^ 2)
        have h2 := mul_le_mul_of_nonneg_left hx2_E (by positivity : 0 ≤ 4 * CS2 * N)
        linarith only [h1, h2]
      have hCep_ge : 4 + 4 * CS2 ≤ Cep := le_max_left _ _
      have hCmul := mul_le_mul_of_nonneg_right hCep_ge (by positivity : 0 ≤ N * h ^ 2 * E)
      have hsum_eq : (4 + 4 * CS2) * (N * h ^ 2 * E) = 4 * N * h ^ 2 * E + 4 * CS2 * N * h ^ 2 * E := by ring
      linarith only [hA, hB, hCmul, hsum_eq]
    have hbound_nt : ∀ n ∈ NS, ∀ t ∈ Finset.Icc 1 x,
        n - t ≤ Nat.floor (4 * N) ∧ n + t ≤ Nat.floor (4 * N) := by
      intro n hn t ht
      have hn2 : (n : ℝ) ≤ 2 * N := (Nat.cast_le (α := ℝ).mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2).trans
        (Nat.floor_le (by positivity))
      have ht2 : (t : ℝ) ≤ h := (Nat.cast_le (α := ℝ).mpr (Finset.mem_Icc.mp ht).2).trans hx_le_h
      have hfl4 : 4 * N - 1 < (Nat.floor (4 * N) : ℝ) := Nat.sub_one_lt_floor (4 * N)
      have hnt : ((n + t : ℕ) : ℝ) ≤ (Nat.floor (4 * N) : ℝ) := by
        push_cast; linarith only [hn2, ht2, hh_hi, h2Nth_le, hfl4, hN16]
      have h1 : n + t ≤ Nat.floor (4 * N) := by exact_mod_cast hnt
      exact ⟨Nat.sub_le_of_le_add (by omega), h1⟩
    exact ⟨htriv_x (fun n t => n - t) (fun n hn t ht => (hbound_nt n hn t ht).1),
      htriv_x (fun n t => n + t) (fun n hn t ht => (hbound_nt n hn t ht).2)⟩
  · push Not at hx_small
    have hx_hi : (x : ℝ) ≤ 3 * N ^ θ := hx_le_h.trans (by linarith only [hh_hi, hNth_pos])
    obtain ⟨hPx1, hx2, h10x, hzx3, hzx_ll, hvar_x⟩ := hvar x hx_small hx_hi
    let Px : ℕ := (Nat.log 2 (x + 2)) ^ Mexp
    let zx : ℕ := Nat.log 4 Px
    have hPx_ne : Px ≠ 0 := Nat.ne_of_gt hPx1
    have h4z_le_P : 4 ^ zx ≤ Px := Nat.pow_log_le_self 4 hPx_ne
    let X : ℕ := KcSpe.kX N
    have hXeq : X = 4 * Nn := rfl
    have hX_le_4N : (X : ℝ) ≤ 4 * N := by
      have : (X : ℝ) = 4 * (Nn : ℝ) := by dsimp [X, KcSpe.kX, Nn]; push_cast; ring
      linarith only [this, hNn_le]
    have hX_ge_N : N ≤ (X : ℝ) := by
      have : (X : ℝ) = 4 * (Nn : ℝ) := by dsimp [X, KcSpe.kX, Nn]; push_cast; ring
      linarith only [this, hNn_gt, hN16]
    have hlX_ge_ll : Real.log (Real.log N) ≤ Real.log (X : ℝ) :=
      (show Real.log (Real.log N) ≤ Real.log N by linarith only [Real.log_le_sub_one_of_pos hLpos]).trans
        (Real.log_le_log hNpos hX_ge_N)
    have hvar_bd : Cv * (X : ℝ) * (x : ℝ) ^ 2 / Real.log (X : ℝ) ≤
        4 * Cv * N * h ^ 2 * E := by
      have hnum : Cv * (X : ℝ) * (x : ℝ) ^ 2 ≤ Cv * (4 * N) * h ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hX_le_4N hCv.le)
          (pow_le_pow_left₀ (Nat.cast_nonneg x) hx_le_h 2) (sq_nonneg _) (by positivity)
      have h1 := (div_le_div_of_nonneg_right hnum (lt_of_lt_of_le hll_pos hlX_ge_ll).le).trans
        (div_le_div_of_nonneg_left (by positivity) hll_pos hlX_ge_ll)
      refine h1.trans_eq ?_; rw [hE_eq]; ring
    have herr_mod := hmod_err x hx_small hx_hi
    have htrunc_sum : ∑ n ∈ NS, (GoldbachDensity.truncatedSingular n Px - KcSq.kS n) ^ 2 ≤
        2 * Ctr * N * E := by
      have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hNS_sub_ev fun _ _ _ => sq_nonneg _).trans
        (trunc_diff_sq_avg Nn Px zx hzx3 h4z_le_P)
      have hNn1_2N : (Nn : ℝ) + 1 ≤ 2 * N := by linarith only [hNn_le, hN16]
      have hzx_ll' : Real.log (Real.log N) ≤ (zx : ℝ) := hzx_ll
      have hzx_pos : (0 : ℝ) < (zx : ℝ) := lt_of_lt_of_le hll_pos hzx_ll'
      have h2 : Ctr * ((Nn : ℝ) + 1) / (zx : ℝ) ≤ Ctr * (2 * N) / Real.log (Real.log N) :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNn1_2N hCtr_pos.le) hzx_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) hll_pos hzx_ll')
      exact h1.trans (h2.trans_eq (by rw [hE_eq]; ring))
    have hassemble : ∀ (Rfun : ℕ → ℝ) (Mfun : ℕ → ℂ),
        (∑ n ∈ Finset.Icc (Nn + 1) (2 * Nn + 1), ‖(Rfun n : ℂ) - Mfun n‖ ^ 2 ≤
          4 * Cv * N * h ^ 2 * E) →
        (∀ n ∈ NS, ‖Mfun n - (x : ℂ) * KcSpe.kSp Px n‖ ≤
          Cm * (Px : ℝ) ^ 2 * Real.sqrt (x : ℝ) * (Real.log (2 * (Px : ℝ) * (x : ℝ))) ^ 2) →
        ∑ n ∈ NS, (Rfun n - (x : ℝ) * KcSq.kS n) ^ 2 ≤ Cep * N * h ^ 2 * E := by
      intro Rfun Mfun hRsum hMpt
      have hpt3 : ∀ n ∈ NS, (Rfun n - (x : ℝ) * KcSq.kS n) ^ 2 ≤
          3 * ‖(Rfun n : ℂ) - Mfun n‖ ^ 2 +
          3 * ((x : ℝ) / Real.log (Real.log N)) ^ 2 +
          3 * (x : ℝ) ^ 2 * (GoldbachDensity.truncatedSingular n Px - KcSq.kS n) ^ 2 := by
        intro n hn
        have hn_pos : 0 < n := Nat.lt_of_lt_of_le (Nat.succ_pos Nn) (Finset.mem_Icc.mp (hNS_sub_I hn)).1
        set u : ℝ := Rfun n - (Mfun n).re
        set v : ℝ := (Mfun n).re - (x : ℝ) * (KcSpe.kSp Px n).re
        set w : ℝ := (x : ℝ) * ((KcSpe.kSp Px n).re - KcSq.kS n)
        have heq : Rfun n - (x : ℝ) * KcSq.kS n = u + v + w := by dsimp [u, v, w]; ring
        have h3 : (Rfun n - (x : ℝ) * KcSq.kS n) ^ 2 ≤ 3 * u ^ 2 + 3 * v ^ 2 + 3 * w ^ 2 := by
          rw [heq]; nlinarith only [sq_nonneg (u - v), sq_nonneg (u - w), sq_nonneg (v - w)]
        have hu : u ^ 2 ≤ ‖(Rfun n : ℂ) - Mfun n‖ ^ 2 := by
          have hre : u = ((Rfun n : ℂ) - Mfun n).re := by simp [u]
          rw [hre, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
        have hv : v ^ 2 ≤ ((x : ℝ) / Real.log (Real.log N)) ^ 2 := by
          have hre : v = (Mfun n - (x : ℂ) * KcSpe.kSp Px n).re := by simp [v]
          have hv_le : |v| ≤ (x : ℝ) / Real.log (Real.log N) := by
            rw [hre]
            refine (Complex.abs_re_le_norm _).trans ((hMpt n hn).trans ?_)
            rw [le_div_iff₀ hll_pos]; exact herr_mod
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hv_le 2
        have hw : w ^ 2 = (x : ℝ) ^ 2 * (GoldbachDensity.truncatedSingular n Px - KcSq.kS n) ^ 2 := by
          dsimp [w]; rw [KcSpe.sp_eq_truncated Px n hn_pos]; ring
        linarith only [h3, hu, hv, hw]
      refine (Finset.sum_le_sum hpt3).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum]
      have hT1 : 3 * ∑ n ∈ NS, ‖(Rfun n : ℂ) - Mfun n‖ ^ 2 ≤ 12 * Cv * N * h ^ 2 * E := by
        have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hNS_sub_I fun _ _ _ => sq_nonneg _).trans hRsum
        linarith only [h1]
      have hT2 : (NS.card : ℝ) * (3 * ((x : ℝ) / Real.log (Real.log N)) ^ 2) ≤ 6 * N * h ^ 2 * E := by
        have h1 : ((x : ℝ) / Real.log (Real.log N)) ^ 2 ≤ h ^ 2 * E := by
          rw [div_pow, hE_eq, mul_one_div, div_le_div_iff₀ (by positivity) hll_pos]
          have hx2 : (x : ℝ) ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg x) hx_le_h 2
          have hll2 : Real.log (Real.log N) ≤ (Real.log (Real.log N)) ^ 2 := le_self_pow₀ hll1 (by norm_num)
          exact mul_le_mul hx2 hll2 hll_pos.le (sq_nonneg h)
        have h2 := mul_le_mul hNS_card (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 3))
          (by positivity) (by positivity)
        linarith only [h2]
      have hT3 : 3 * (x : ℝ) ^ 2 * ∑ n ∈ NS, (GoldbachDensity.truncatedSingular n Px - KcSq.kS n) ^ 2 ≤
          6 * Ctr * N * h ^ 2 * E := by
        have h1 := mul_le_mul_of_nonneg_left htrunc_sum (by positivity : 0 ≤ 3 * (x : ℝ) ^ 2)
        have hx2 : (x : ℝ) ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg x) hx_le_h 2
        have h2 : 3 * (x : ℝ) ^ 2 * (2 * Ctr * N * E) ≤ 6 * Ctr * N * h ^ 2 * E := by
          have := mul_le_mul_of_nonneg_right hx2 (by positivity : 0 ≤ 6 * Ctr * N * E)
          linarith only [this]
        exact h1.trans h2
      have hCep_ge : 12 * Cv + 6 + 6 * Ctr ≤ Cep := le_max_right _ _
      have hCmul := mul_le_mul_of_nonneg_right hCep_ge (by positivity : 0 ≤ N * h ^ 2 * E)
      have hsum_eq : (12 * Cv + 6 + 6 * Ctr) * (N * h ^ 2 * E) =
          12 * Cv * N * h ^ 2 * E + 6 * N * h ^ 2 * E + 6 * Ctr * N * h ^ 2 * E := by ring
      linarith only [hT1, hT2, hT3, hCmul, hsum_eq]
    have hx_lt_n : ∀ n ∈ NS, x < n := fun n hn =>
      lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_left x (by norm_num : 0 < 10)) h10x)
        (Nat.lt_of_succ_le (Finset.mem_Icc.mp (hNS_sub_I hn)).1)
    exact ⟨hassemble (KcSpe.kRm x) (KcSpe.kMm Px x)
        ((KcSpe.final_sum_minus x X Px Nn hXeq h10x hNn1).trans (hvar_x.trans hvar_bd))
        (fun n hn => (hmod Px x n hPx1 hx2 (hx_lt_n n hn)).1),
      hassemble (KcSpe.kRp x) (KcSpe.kMp Px x)
        ((KcSpe.final_sum_plus x X Px Nn hXeq h10x hNn1).trans (hvar_x.trans hvar_bd))
        (fun n hn => (hmod Px x n hPx1 hx2 (hx_lt_n n hn)).2)⟩

theorem main_theorem : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∀ θ : ℝ, 1/6 < θ → θ < 1 → ∃ C : ℝ, 0 < C ∧ ∀ (N h : ℝ), 16 ≤ N → N ^ θ ≤ h → h ≤ 2 * N ^ θ → let E := 1 / Real.log (Real.log N); let NS := ((Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => Even n)); (∀ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo → lo ≤ hi → hi ≤ h → let TS := ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ => ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)))); (∑ n ∈ NS, ((∑ t ∈ TS, w t * w (n - t)) - (hi - lo) * S n) ^ 2) ≤ C * N * h ^ 2 * E ∧ (∑ n ∈ NS, ((∑ t ∈ TS, w t * w (n + t)) - (hi - lo) * S n) ^ 2) ≤ C * N * h ^ 2 * E) ∧ (∀ ϑ : ℝ, 0 < ϑ → ϑ ≤ 1 → ((NS.filter (fun n : ℕ => ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h ∧ (let TS := ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ => ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)))); (|(∑ t ∈ TS, w t * w (n - t)) - (hi - lo) * S n| > ϑ * h * S n ∨ |(∑ t ∈ TS, w t * w (n + t)) - (hi - lo) * S n| > ϑ * h * S n)))).card : ℝ) ≤ C * (1 / ϑ ^ 3) * N * E)) := by
  classical
  dsimp only
  intro θ hθ1 hθ2
  have hθ0 : 0 < θ := by linarith only [hθ1]
  -- Part (ii) directly from KcSpmP.prog_main_theorem at A = 1, d = 1, a = 0
  have hprog := KcSpmP.prog_main_theorem
  dsimp only at hprog
  obtain ⟨Cprog, hCprog, hprog_bound⟩ := hprog 1 le_rfl θ hθ1 hθ2
  -- Setup for Part (i)
  obtain ⟨Mexp, Cv, Nv, hCv, _, hvar⟩ := variance_band_at_one θ hθ0 hθ2
  let PB : ℕ → ℕ := fun H => (Nat.log 2 (H + 2)) ^ Mexp
  obtain ⟨Cm, hCm, hmod⟩ := KcSpe.model_pointwise
  obtain ⟨Nm, _, hmod_err⟩ := model_band_err_1 Mexp θ Cm hθ0 hθ2 hCm.le
  let CS2 : ℝ := 8 * KcSq.kC2 ^ 2 * Real.exp 9
  let Ctr : ℝ := 72 * Real.exp 24 + 864 * KcSq.kC2 ^ 2 * Real.exp 9 + 216 * KcSq.kC2 ^ 2 * Real.exp 18
  have hCS2_nn : 0 ≤ CS2 := by dsimp [CS2]; positivity
  have hCtr_pos : 0 < Ctr := by dsimp [Ctr]; positivity
  have hev : ∀ᶠ N : ℝ in atTop,
      16 ≤ N ∧ Nv ≤ N ∧ Nm ≤ N ∧
      1 ≤ Real.log (Real.log N) ∧
      2 * N ^ θ ≤ N / 2 ∧
      (Real.log (4 * N)) ^ 4 * Real.log (Real.log N) ≤ N ^ θ ∧
      Real.log (Real.log N) ≤ N ^ θ := by
    have hp1 := KcSpe.params_poly 5 256 θ hθ0
    have hp2 := (tendsto_rpow_atTop (show 0 < 1 - θ by linarith only [hθ2])).eventually_ge_atTop 4
    filter_upwards [Filter.eventually_ge_atTop (max 16 (max Nv Nm)),
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1,
      Real.tendsto_log_atTop.eventually_ge_atTop 4,
      hp1, hp2] with N hN hll1 hL4 h1 h2
    have h16 : 16 ≤ N := le_trans (le_max_left _ _) hN
    have hNv : Nv ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    have hNm : Nm ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
    have hNpos : 0 < N := by linarith only [h16]
    have hLpos : 0 < Real.log N := Real.log_pos (by linarith only [h16])
    have hll_le : Real.log (Real.log N) ≤ Real.log N := by linarith only [Real.log_le_sub_one_of_pos hLpos]
    have hlog4N : Real.log (4 * N) ≤ 2 * Real.log N := by
      have hle : 4 * N ≤ N ^ 2 := by nlinarith only [h16]
      calc Real.log (4 * N) ≤ Real.log (N ^ 2) := Real.log_le_log (by positivity) hle
        _ = 2 * Real.log N := by rw [Real.log_pow]; push_cast; ring
    change 1 ≤ Real.log (Real.log N) at hll1
    refine ⟨h16, hNv, hNm, hll1, ?_, ?_, ?_⟩
    · have hmul := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hNpos.le θ)
      rw [← Real.rpow_add hNpos, show (1 - θ) + θ = 1 by ring, Real.rpow_one] at hmul
      linarith only [hmul]
    · have ha : (Real.log (4 * N)) ^ 4 ≤ (2 * Real.log N) ^ 4 :=
        pow_le_pow_left₀ (Real.log_nonneg (by linarith only [h16])) hlog4N 4
      have hb : (Real.log (4 * N)) ^ 4 * Real.log (Real.log N) ≤ (2 * Real.log N) ^ 4 * Real.log N :=
        mul_le_mul ha hll_le (by linarith only [hll1]) (by positivity)
      have hc : (2 * Real.log N) ^ 4 * Real.log N ≤ 256 * (Real.log N) ^ 5 := by
        have : (2 * Real.log N) ^ 4 * Real.log N = 16 * (Real.log N) ^ 5 := by ring
        have : 0 ≤ (Real.log N) ^ 5 := by positivity
        linarith only [‹(2 * Real.log N) ^ 4 * Real.log N = 16 * (Real.log N) ^ 5›, this]
      exact hb.trans (hc.trans h1)
    · have ha : Real.log N ≤ (Real.log N) ^ 5 := le_self_pow₀ (by linarith only [hL4]) (by norm_num)
      have h5nn : 0 ≤ (Real.log N) ^ 5 := by positivity
      linarith only [hll_le, ha, h1, h5nn]
  obtain ⟨N0_raw, hN0_raw⟩ := eventually_atTop.mp hev
  let N0 : ℝ := max N0_raw 16
  have hN0_16 : 16 ≤ N0 := le_max_right _ _
  have hN0_props : ∀ N : ℝ, N0 ≤ N →
      16 ≤ N ∧ Nv ≤ N ∧ Nm ≤ N ∧
      1 ≤ Real.log (Real.log N) ∧
      2 * N ^ θ ≤ N / 2 ∧
      (Real.log (4 * N)) ^ 4 * Real.log (Real.log N) ≤ N ^ θ ∧
      Real.log (Real.log N) ≤ N ^ θ :=
    fun N hN => hN0_raw N (le_trans (le_max_left _ _) hN)
  let Cep : ℝ := max (4 + 4 * CS2) (12 * Cv + 6 + 6 * Ctr)
  let Cbig : ℝ := 6 * Cep + 6 * CS2
  let Csmall : ℝ := (4 * (Real.log (6 * N0)) ^ 4 + 4 * CS2) * Real.log (Real.log N0)
  let C : ℝ := max (max Cprog Cbig) Csmall
  have hC_pos : 0 < C := lt_of_lt_of_le hCprog (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨C, hC_pos, ?_⟩
  intro N h hN16 hh_lo hh_hi
  let E : ℝ := 1 / Real.log (Real.log N)
  let NS : Finset ℕ := (Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => Even n)
  have hNpos : 0 < N := by linarith only [hN16]
  have hLpos : 0 < Real.log N := Real.log_pos (by linarith only [hN16])
  have hll_pos : 0 < Real.log (Real.log N) := KcSpe.loglog_pos hN16
  have hE_eq : E = 1 / Real.log (Real.log N) := rfl
  have hNth_pos : 0 < N ^ θ := Real.rpow_pos_of_pos hNpos θ
  have hh_pos : 0 < h := lt_of_lt_of_le hNth_pos hh_lo
  let Nn : ℕ := Nat.floor N
  have hNn_le : (Nn : ℝ) ≤ N := Nat.floor_le hNpos.le
  have hNn_gt : N - 1 < (Nn : ℝ) := Nat.sub_one_lt_floor N
  have hNn1 : 1 ≤ Nn := by
    have : (1 : ℝ) ≤ (Nn : ℝ) := by linarith only [hNn_gt, hN16]
    exact_mod_cast this
  have hfl2N_le : Nat.floor (2 * N) ≤ 2 * Nn + 1 := by
    have a1 : (Nat.floor (2 * N) : ℝ) ≤ 2 * N := Nat.floor_le (by positivity)
    have a2 : (Nat.floor (2 * N) : ℝ) < 2 * (Nn : ℝ) + 2 := by linarith only [a1, hNn_gt]
    have a3 : Nat.floor (2 * N) < 2 * Nn + 2 := by exact_mod_cast a2
    omega
  have hNS_sub_ev : NS ⊆ (Finset.Icc (Nn + 1) (2 * Nn + 1)).filter Even := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, he⟩
    rcases Finset.mem_Icc.mp hnI with ⟨h1, h2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2.trans hfl2N_le⟩, he⟩
  have hNS_sub_I : NS ⊆ Finset.Icc (Nn + 1) (2 * Nn + 1) := hNS_sub_ev.trans (Finset.filter_subset _ _)
  have hNS_card : (NS.card : ℝ) ≤ 2 * N := by
    have h1 : NS.card ≤ (Finset.Icc (Nn + 1) (Nat.floor (2 * N))).card := Finset.card_filter_le _ _
    have h2 : (Finset.Icc (Nn + 1) (Nat.floor (2 * N))).card ≤ Nat.floor (2 * N) := by
      rw [Nat.card_Icc]; omega
    exact (Nat.cast_le (α := ℝ).mpr (h1.trans h2)).trans (Nat.floor_le (by positivity))
  have hsum_S2_NS : ∑ n ∈ NS, (KcSq.kS n) ^ 2 ≤ 2 * CS2 * N := by
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hNS_sub_I fun _ _ _ => sq_nonneg _).trans (sum_sq_kS Nn)
    have hNn1_2N : (Nn : ℝ) + 1 ≤ 2 * N := by linarith only [hNn_le, hN16]
    have h2 := mul_le_mul_of_nonneg_left hNn1_2N hCS2_nn
    linarith only [h1, h2]
  constructor
  · -- Part (i): second moment for every interval I ⊆ (0, h]
    intro lo hi lc rc hlo0 hlohi hhi_le
    let TS : Finset ℕ := (Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ =>
      (if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
      (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))
    -- Small N < N0
    by_cases hN_small : N < N0
    · have hll_le_N0 : Real.log (Real.log N) ≤ Real.log (Real.log N0) :=
        Real.log_le_log hLpos (Real.log_le_log hNpos hN_small.le)
      have hM_bound : ∀ n ∈ NS, ∀ t ∈ TS,
          n - t ≤ Nat.floor (6 * N0) ∧ n + t ≤ Nat.floor (6 * N0) ∧ 1 ≤ Nat.floor (6 * N0) := by
        intro n hn t ht
        have hn2 : (n : ℝ) ≤ 2 * N := (Nat.cast_le (α := ℝ).mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2).trans
          (Nat.floor_le (by positivity))
        have ht2 : (t : ℝ) ≤ h := (Nat.cast_le (α := ℝ).mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).2).trans
          (Nat.floor_le hh_pos.le)
        have hh2N : h ≤ 2 * N := by
          have : N ^ θ ≤ N := by
            simpa using Real.rpow_le_rpow_of_exponent_le (by linarith only [hN16]) hθ2.le
          linarith only [hh_hi, this]
        have hnt_le : ((n + t : ℕ) : ℝ) ≤ 6 * N0 - 1 := by push_cast; linarith only [hn2, ht2, hh2N, hN_small, hN0_16]
        have hfl6 : 6 * N0 - 1 < (Nat.floor (6 * N0) : ℝ) := Nat.sub_one_lt_floor (6 * N0)
        have h1 : n + t ≤ Nat.floor (6 * N0) := by
          have : ((n + t : ℕ) : ℝ) ≤ (Nat.floor (6 * N0) : ℝ) := by linarith only [hnt_le, hfl6]
          exact_mod_cast this
        have h2 : 1 ≤ Nat.floor (6 * N0) := by
          have : (1 : ℝ) ≤ (Nat.floor (6 * N0) : ℝ) := by linarith only [hfl6, hN0_16]
          exact_mod_cast this
        exact ⟨by omega, h1, h2⟩
      have hTS_card : (TS.card : ℝ) ≤ h := by
        have h1 : TS.card ≤ Nat.floor h := by
          have hle : TS.card ≤ (Finset.Icc 1 (Nat.floor h)).card := Finset.card_filter_le _ _
          rw [Nat.card_Icc] at hle; omega
        exact (Nat.cast_le (α := ℝ).mpr h1).trans (Nat.floor_le hh_pos.le)
      have hlog6 : Real.log ((Nat.floor (6 * N0) : ℕ) : ℝ) ≤ Real.log (6 * N0) :=
        Real.log_le_log (by
          have : 6 * N0 - 1 < (Nat.floor (6 * N0) : ℝ) := Nat.sub_one_lt_floor (6 * N0)
          linarith only [this, hN0_16]) (Nat.floor_le (by positivity))
      have hlog6_nn : 0 ≤ Real.log (6 * N0) := Real.log_nonneg (by linarith only [hN0_16])
      have htriv : ∀ (f : ℕ → ℕ → ℕ), (∀ n ∈ NS, ∀ t ∈ TS, f n t ≤ Nat.floor (6 * N0)) →
          ∑ n ∈ NS, ((∑ t ∈ TS, KcSpe.kw t * KcSpe.kw (f n t)) - (hi - lo) * KcSq.kS n) ^ 2 ≤
            C * N * h ^ 2 * E := by
        intro f hf
        have hpt : ∀ n ∈ NS, ((∑ t ∈ TS, KcSpe.kw t * KcSpe.kw (f n t)) - (hi - lo) * KcSq.kS n) ^ 2 ≤
            2 * (h * (Real.log (6 * N0)) ^ 2) ^ 2 + 2 * h ^ 2 * (KcSq.kS n) ^ 2 := by
          intro n hn
          have hsum_nn : 0 ≤ ∑ t ∈ TS, KcSpe.kw t * KcSpe.kw (f n t) :=
            Finset.sum_nonneg fun t _ => mul_nonneg (KcSpmP.kw_nonneg t) (KcSpmP.kw_nonneg (f n t))
          have hsum_ub : ∑ t ∈ TS, KcSpe.kw t * KcSpe.kw (f n t) ≤ h * (Real.log (6 * N0)) ^ 2 := by
            have ht_le : ∀ t ∈ TS, KcSpe.kw t * KcSpe.kw (f n t) ≤ (Real.log (6 * N0)) ^ 2 := by
              intro t ht
              obtain ⟨_, hnt, hfl1⟩ := hM_bound n hn t ht
              have ht1 : KcSpe.kw t ≤ Real.log (6 * N0) :=
                (kw_le_log (by omega : t ≤ Nat.floor (6 * N0)) hfl1).trans hlog6
              have ht2 : KcSpe.kw (f n t) ≤ Real.log (6 * N0) :=
                (kw_le_log (hf n hn t ht) hfl1).trans hlog6
              have hmul := mul_le_mul ht1 ht2 (KcSpmP.kw_nonneg _) hlog6_nn
              rwa [← sq] at hmul
            have h1 := (Finset.sum_le_sum ht_le).trans (by rw [Finset.sum_const, nsmul_eq_mul])
            exact h1.trans (mul_le_mul_of_nonneg_right hTS_card (sq_nonneg _))
          have h1 : (∑ t ∈ TS, KcSpe.kw t * KcSpe.kw (f n t)) ^ 2 ≤ (h * (Real.log (6 * N0)) ^ 2) ^ 2 :=
            pow_le_pow_left₀ hsum_nn hsum_ub 2
          have h2 : ((hi - lo) * KcSq.kS n) ^ 2 ≤ h ^ 2 * (KcSq.kS n) ^ 2 := by
            rw [mul_pow]
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
            exact pow_le_pow_left₀ (by linarith only [hlohi]) (by linarith only [hlo0, hhi_le]) 2
          nlinarith only [sq_nonneg ((∑ t ∈ TS, KcSpe.kw t * KcSpe.kw (f n t)) + (hi - lo) * KcSq.kS n), h1, h2]
        refine (Finset.sum_le_sum hpt).trans ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        have hA : (NS.card : ℝ) * (2 * (h * (Real.log (6 * N0)) ^ 2) ^ 2) ≤
            4 * (Real.log (6 * N0)) ^ 4 * N * h ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_right hNS_card (by positivity : 0 ≤ 2 * (h * (Real.log (6 * N0)) ^ 2) ^ 2)
          refine h1.trans_eq ?_; ring
        have hB : 2 * h ^ 2 * ∑ n ∈ NS, (KcSq.kS n) ^ 2 ≤ 4 * CS2 * N * h ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left hsum_S2_NS (by positivity : 0 ≤ 2 * h ^ 2)
          refine h1.trans_eq ?_; ring
        have hAB : (4 * (Real.log (6 * N0)) ^ 4 + 4 * CS2) * N * h ^ 2 ≤ Csmall * N * h ^ 2 * E := by
          have h1 : (1 : ℝ) ≤ Real.log (Real.log N0) * E := by
            rw [hE_eq, mul_one_div]; exact (one_le_div hll_pos).mpr hll_le_N0
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (4 * (Real.log (6 * N0)) ^ 4 + 4 * CS2) * N * h ^ 2)
          rw [mul_one] at h2
          refine h2.trans_eq ?_; dsimp [Csmall]; ring
        have hCsm : Csmall ≤ C := le_max_right _ _
        have hCmul := mul_le_mul_of_nonneg_right hCsm (by positivity : 0 ≤ N * h ^ 2 * E)
        have hsum_eq : (4 * (Real.log (6 * N0)) ^ 4 + 4 * CS2) * N * h ^ 2 =
            4 * (Real.log (6 * N0)) ^ 4 * N * h ^ 2 + 4 * CS2 * N * h ^ 2 := by ring
        linarith only [hA, hB, hAB, hCmul, hsum_eq]
      exact ⟨htriv (fun n t => n - t) (fun n hn t ht => (hM_bound n hn t ht).1),
        htriv (fun n t => n + t) (fun n hn t ht => (hM_bound n hn t ht).2.1)⟩
    -- Main regime: N0 ≤ N
    push Not at hN_small
    obtain ⟨_, hNvN, hNmN, hll1, h2Nth_le, hlog4_Nth, hll_Nth⟩ := hN0_props N hN_small
    have h1_le_h2E : (1 : ℝ) ≤ h ^ 2 * E := by
      have h1 : Real.log (Real.log N) ≤ h ^ 2 := by
        have h2 : N ^ θ ≤ h ^ 2 := by
          have hN1 : (1 : ℝ) ≤ N ^ θ := Real.one_le_rpow (by linarith only [hN16]) hθ0.le
          nlinarith only [hh_lo, hN1]
        exact hll_Nth.trans h2
      rw [hE_eq, mul_one_div]; exact (one_le_div hll_pos).mpr h1
    -- Endpoint second moment helper for ANY x ≤ Nat.floor h
    have hendpoint : ∀ x ≤ Nat.floor h,
        (∑ n ∈ NS, (KcSpe.kRm x n - (x : ℝ) * KcSq.kS n) ^ 2) ≤ Cep * N * h ^ 2 * E ∧
        (∑ n ∈ NS, (KcSpe.kRp x n - (x : ℝ) * KcSq.kS n) ^ 2) ≤ Cep * N * h ^ 2 * E :=
      endpoint_second_moment Mexp θ Cv Cm N h hθ0 hCv hN16 hh_lo hh_hi hll1 h2Nth_le hlog4_Nth hll_Nth
        (fun H hlo hhi => hvar N hNvN (by linarith only [hll1, Real.log_le_sub_one_of_pos hLpos]) H hlo hhi)
        hmod (fun H hlo hhi => hmod_err N H hNmN hlo hhi)
    -- Combine interval_to_Ioc + hendpoint
    obtain ⟨a0, b0, hb0_le, hTS_eq, hab_le, hab_lt⟩ := KcSpmP.interval_to_Ioc h lo hi lc rc hlo0 hlohi hhi_le
    rw [hTS_eq]
    have hCbig_le : Cbig ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
    by_cases hab : a0 ≤ b0
    · obtain ⟨hma, hpa⟩ := hendpoint a0 (hab.trans hb0_le)
      obtain ⟨hmb, hpb⟩ := hendpoint b0 hb0_le
      have hdiff_1 : ((hi - lo) - ((b0 : ℝ) - (a0 : ℝ))) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        have := pow_le_pow_left₀ (abs_nonneg _) (hab_le hab) 2
        simpa using this
      have hcomb : ∀ (Rfn : ℕ → ℕ → ℝ),
          (∑ n ∈ NS, (Rfn a0 n - (a0 : ℝ) * KcSq.kS n) ^ 2 ≤ Cep * N * h ^ 2 * E) →
          (∑ n ∈ NS, (Rfn b0 n - (b0 : ℝ) * KcSq.kS n) ^ 2 ≤ Cep * N * h ^ 2 * E) →
          ∑ n ∈ NS, ((Rfn b0 n - Rfn a0 n) - (hi - lo) * KcSq.kS n) ^ 2 ≤ C * N * h ^ 2 * E := by
        intro Rfn hA' hB'
        have hpt : ∀ n ∈ NS, ((Rfn b0 n - Rfn a0 n) - (hi - lo) * KcSq.kS n) ^ 2 ≤
            3 * (Rfn b0 n - (b0 : ℝ) * KcSq.kS n) ^ 2 +
            3 * (Rfn a0 n - (a0 : ℝ) * KcSq.kS n) ^ 2 +
            3 * (KcSq.kS n) ^ 2 := by
          intro n _
          set u := Rfn b0 n - (b0 : ℝ) * KcSq.kS n
          set v := Rfn a0 n - (a0 : ℝ) * KcSq.kS n
          set w := ((hi - lo) - ((b0 : ℝ) - (a0 : ℝ))) * KcSq.kS n
          have heq : (Rfn b0 n - Rfn a0 n) - (hi - lo) * KcSq.kS n = u - v - w := by dsimp [u, v, w]; ring
          have h3 : ((Rfn b0 n - Rfn a0 n) - (hi - lo) * KcSq.kS n) ^ 2 ≤ 3 * u ^ 2 + 3 * v ^ 2 + 3 * w ^ 2 := by
            rw [heq]; nlinarith only [sq_nonneg (u + v), sq_nonneg (u + w), sq_nonneg (v - w)]
          have hw : w ^ 2 ≤ (KcSq.kS n) ^ 2 := by
            dsimp [w]; rw [mul_pow]
            exact mul_le_of_le_one_left (sq_nonneg _) hdiff_1
          linarith only [h3, hw]
        refine (Finset.sum_le_sum hpt).trans ?_
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        have hS3 : 3 * ∑ n ∈ NS, (KcSq.kS n) ^ 2 ≤ 6 * CS2 * N * h ^ 2 * E := by
          have h1 : 3 * ∑ n ∈ NS, (KcSq.kS n) ^ 2 ≤ 6 * CS2 * N := by linarith only [hsum_S2_NS]
          have h2 := mul_le_mul_of_nonneg_left h1_le_h2E (by positivity : 0 ≤ 6 * CS2 * N)
          linarith only [h1, h2]
        have hCmul := mul_le_mul_of_nonneg_right hCbig_le (by positivity : 0 ≤ N * h ^ 2 * E)
        have hCeq : Cbig * (N * h ^ 2 * E) =
            3 * (Cep * N * h ^ 2 * E) + 3 * (Cep * N * h ^ 2 * E) + 6 * CS2 * N * h ^ 2 * E := by
          dsimp [Cbig]; ring
        linarith only [hA', hB', hS3, hCmul, hCeq]
      constructor
      · have hrew : (∑ n ∈ NS, ((∑ t ∈ Finset.Ioc a0 b0, KcSpe.kw t * KcSpe.kw (n - t)) - (hi - lo) * KcSq.kS n) ^ 2) =
            ∑ n ∈ NS, ((KcSpe.kRm b0 n - KcSpe.kRm a0 n) - (hi - lo) * KcSq.kS n) ^ 2 :=
          Finset.sum_congr rfl fun n _ => by rw [KcSpmP.sum_Ioc_eq_sub_kRm a0 b0 n hab]
        exact hrew.le.trans (hcomb KcSpe.kRm hma hmb)
      · have hrew : (∑ n ∈ NS, ((∑ t ∈ Finset.Ioc a0 b0, KcSpe.kw t * KcSpe.kw (n + t)) - (hi - lo) * KcSq.kS n) ^ 2) =
            ∑ n ∈ NS, ((KcSpe.kRp b0 n - KcSpe.kRp a0 n) - (hi - lo) * KcSq.kS n) ^ 2 :=
          Finset.sum_congr rfl fun n _ => by rw [KcSpmP.sum_Ioc_eq_sub_kRp a0 b0 n hab]
        exact hrew.le.trans (hcomb KcSpe.kRp hpa hpb)
    · have hlt : b0 < a0 := not_le.mp hab
      have hemp : Finset.Ioc a0 b0 = ∅ := Finset.Ioc_eq_empty (not_lt.mpr hlt.le)
      rw [hemp]
      simp only [Finset.sum_empty, zero_sub, neg_sq]
      have hbound_emp : ∑ n ∈ NS, ((hi - lo) * KcSq.kS n) ^ 2 ≤ C * N * h ^ 2 * E := by
        have h1 : (hi - lo) ^ 2 ≤ 1 := by
          have := pow_le_pow_left₀ (sub_nonneg.mpr hlohi) (hab_lt hlt) 2
          simpa using this
        have h2 : ∑ n ∈ NS, ((hi - lo) * KcSq.kS n) ^ 2 ≤ ∑ n ∈ NS, (KcSq.kS n) ^ 2 :=
          Finset.sum_le_sum fun n _ => by rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) h1
        have h3 : ∑ n ∈ NS, (KcSq.kS n) ^ 2 ≤ 6 * CS2 * N * h ^ 2 * E := by
          have ha : ∑ n ∈ NS, (KcSq.kS n) ^ 2 ≤ 6 * CS2 * N := by
            have hnn : 0 ≤ CS2 * N := mul_nonneg hCS2_nn hNpos.le
            linarith only [hsum_S2_NS, hnn]
          have hb := mul_le_mul_of_nonneg_left h1_le_h2E (by positivity : 0 ≤ 6 * CS2 * N)
          linarith only [ha, hb]
        have h4 : 6 * CS2 ≤ Cbig := by
          have hCep_nn : 0 ≤ Cep := le_trans (by positivity : 0 ≤ 4 + 4 * CS2) (le_max_left _ _)
          dsimp [Cbig]; linarith only [hCep_nn]
        have h5 := mul_le_mul_of_nonneg_right (h4.trans hCbig_le) (by positivity : 0 ≤ N * h ^ 2 * E)
        linarith only [h2, h3, h5]
      exact ⟨hbound_emp, hbound_emp⟩
  · -- Part (ii): direct specialization of KcSpmP.prog_main_theorem at d = 1, a = 0
    intro ϑ hϑ0 hϑ1
    have h1_le_logN : ((1 : ℕ) : ℝ) ≤ (Real.log N) ^ (1 : ℝ) := by
      rw [Nat.cast_one, Real.rpow_one]
      have h16 : (Real.exp 1) ≤ 16 := Real.exp_one_lt_d9.le.trans (by norm_num)
      have := Real.log_le_log (Real.exp_pos 1) (h16.trans hN16)
      rwa [Real.log_exp] at this
    have hp := hprog_bound N h hN16 hh_lo hh_hi 1 0 le_rfl h1_le_logN ϑ hϑ0 hϑ1
    have hNS_eq : (Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter
        (fun n : ℕ => Even n ∧ ((1 : ℕ) : ℤ) ∣ (n : ℤ) - 0) = NS := by
      ext n; simp [NS]
    rw [hNS_eq, Nat.cast_one, div_one] at hp
    have hCprog_le : Cprog ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
    have hmul := mul_le_mul_of_nonneg_right hCprog_le (by positivity : 0 ≤ (1 / ϑ ^ 3) * N * E)
    linarith only [hp, hmul]

end KcSpm

theorem Conjectures.Goldbach.KcDeviationSmallPrimeMoments : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∀ θ : ℝ, 1/6 < θ → θ < 1 → ∃ C : ℝ, 0 < C ∧ ∀ (N h : ℝ), 16 ≤ N → N ^ θ ≤ h → h ≤ 2 * N ^ θ → let E := 1 / Real.log (Real.log N); let NS := ((Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => Even n)); (∀ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo → lo ≤ hi → hi ≤ h → let TS := ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ => ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)))); (∑ n ∈ NS, ((∑ t ∈ TS, w t * w (n - t)) - (hi - lo) * S n) ^ 2) ≤ C * N * h ^ 2 * E ∧ (∑ n ∈ NS, ((∑ t ∈ TS, w t * w (n + t)) - (hi - lo) * S n) ^ 2) ≤ C * N * h ^ 2 * E) ∧ (∀ ϑ : ℝ, 0 < ϑ → ϑ ≤ 1 → ((NS.filter (fun n : ℕ => ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h ∧ (let TS := ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ => ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)))); (|(∑ t ∈ TS, w t * w (n - t)) - (hi - lo) * S n| > ϑ * h * S n ∨ |(∑ t ∈ TS, w t * w (n + t)) - (hi - lo) * S n| > ϑ * h * S n)))).card : ℝ) ≤ C * (1 / ϑ ^ 3) * N * E)) :=
  KcSpm.main_theorem
