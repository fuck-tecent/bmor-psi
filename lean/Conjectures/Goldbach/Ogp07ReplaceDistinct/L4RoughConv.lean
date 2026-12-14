import Mathlib
import Conjectures.Goldbach.Ogp07ReplaceDistinct.L1Interface
import Conjectures.Goldbach.Ogp07ReplaceDistinct.L4Base
import Conjectures.Goldbach.Ogp07ReplaceDistinct.L4Model
import Conjectures.Goldbach.Ogp07ReplaceDistinct.L4EulerA

/-!
# PROB-L4 Module 4: Elementary Chebyshev and Rough Dirichlet Convolution (`L4RoughConv`)

Implements Astra's elementary rough-convolution engine for `PROB-L4`:
1. Self-contained elementary Chebyshev bound `chebyshev_theta_le`
   (`∑_{p ≤ N} log p ≤ (2 log 2) N ≤ 2 N`) and prime-power log bound
   `sum_prime_pow_log_le` (`∑_{p^a ≤ N, a ≥ 1} a log p ≤ 34 N`).
2. Rough indicator `roughInd`, twisted function `calH`, Dirichlet rough convolution
   `roughConvK = calH * (μ * roughInd)`, and nonneg multiplicative `roughG = ‖roughConvK‖`,
   with exact support on `4Y`-rough integers, exact inversion `calH = roughConvK * roughInd`,
   multiplicativity, and prime-power formulas (`roughG p ≤ √(2(1 - Re h(p)))`, `roughG (p^a) ≤ 2`).
3. Harmonic upper bound `sum_roughG_div_le` (`≪ (log X)^(1/60)`), Chebyshev mean value
   `sum_roughG_le` (`≪ u (log X)^(-59/60)` for `√X ≤ u ≤ X`), and Abel tail
   `sum_roughG_div_tail_le`.
-/

namespace Conjectures.Goldbach.Ogp07.L4

open Finset
open Conjectures.Goldbach.Ogp07.Common
open scoped BigOperators Classical

noncomputable section

/-! ### Section 1: Elementary Chebyshev Theta and Prime-Power Log Bounds -/

private lemma prod_primes_dvd_of_dvd {S : Finset ℕ} {K : ℕ}
    (hpr : ∀ p ∈ S, p.Prime) (hdvd : ∀ p ∈ S, p ∣ K) :
    (∏ p ∈ S, p) ∣ K := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    rw [Finset.prod_insert hps]
    have hp : p.Prime := hpr p (Finset.mem_insert_self p s)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hqpr : q.Prime := hpr q (Finset.mem_insert_of_mem hq)
      have hne : p ≠ q := fun h => hps (h ▸ hq)
      exact (Nat.coprime_primes hp hqpr).mpr hne
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (Finset.mem_insert_self p s))
      (ih (fun q hq => hpr q (Finset.mem_insert_of_mem hq))
          (fun q hq => hdvd q (Finset.mem_insert_of_mem hq)))

private lemma choose_two_mul_le (m : ℕ) : Nat.choose (2 * m) m ≤ 2 ^ (2 * m) := by
  have hsum := Nat.sum_range_choose (2 * m)
  rw [← hsum]
  exact Finset.single_le_sum (f := fun k => Nat.choose (2 * m) k) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (by omega))

private lemma choose_two_mul_succ_le (m : ℕ) : Nat.choose (2 * m + 1) m ≤ 2 ^ (2 * m) := by
  have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
    have h1 := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
    have hsub : 2 * m + 1 - m = m + 1 := by omega
    rwa [hsub] at h1
  have hpair_sub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 1 + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hne : m ≠ m + 1 := by omega
  have hsum_pair : 2 * Nat.choose (2 * m + 1) m ≤ 2 ^ (2 * m + 1) := by
    calc 2 * Nat.choose (2 * m + 1) m
        = Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) := by rw [hsym]; omega
      _ = ∑ k ∈ ({m, m + 1} : Finset ℕ), Nat.choose (2 * m + 1) k := by
          rw [Finset.sum_pair hne]
      _ ≤ ∑ k ∈ Finset.range (2 * m + 1 + 1), Nat.choose (2 * m + 1) k :=
          Finset.sum_le_sum_of_subset_of_nonneg hpair_sub fun _ _ _ => Nat.zero_le _
      _ = 2 ^ (2 * m + 1) := Nat.sum_range_choose (2 * m + 1)
  have hpow : 2 ^ (2 * m + 1) = 2 * 2 ^ (2 * m) := by rw [pow_succ]; ring
  omega

/-- Elementary Chebyshev bound `θ(N) = ∑_{p ≤ N} log p ≤ (2 log 2) N` for all `N : ℕ`. -/
lemma chebyshev_theta_le (N : ℕ) :
    ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ) ≤ (2 * Real.log 2) * (N : ℝ) := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    by_cases hN2 : N ≤ 2
    · interval_cases N
      · simp
      · simp; linarith
      · have h2 : (Finset.Icc 2 2).filter Nat.Prime = {2} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨h1, h2⟩, _⟩; omega
          · rintro rfl; exact ⟨⟨le_rfl, le_rfl⟩, Nat.prime_two⟩
        rw [h2, Finset.sum_singleton]; push_cast; linarith
    · push Not at hN2
      rcases Nat.even_or_odd N with ⟨m, hm⟩ | ⟨m, hm⟩
      · -- Even case: N = m + m = 2 * m with m ≥ 2
        have hm2 : 2 ≤ m := by omega
        have hNeq : N = 2 * m := by omega
        subst hNeq
        have hsplit : (Finset.Icc 2 (2 * m)).filter Nat.Prime =
            (Finset.Icc 2 m).filter Nat.Prime ∪ (Finset.Ioc m (2 * m)).filter Nat.Prime := by
          ext p; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
          constructor
          · rintro ⟨⟨h2, hle⟩, hpr⟩
            by_cases hpm : p ≤ m
            · exact Or.inl ⟨⟨h2, hpm⟩, hpr⟩
            · exact Or.inr ⟨⟨by omega, hle⟩, hpr⟩
          · rintro (⟨⟨h2, hpm⟩, hpr⟩ | ⟨⟨hgt, hle⟩, hpr⟩)
            · exact ⟨⟨h2, by omega⟩, hpr⟩
            · exact ⟨⟨by omega, hle⟩, hpr⟩
        have hdisj : Disjoint ((Finset.Icc 2 m).filter Nat.Prime) ((Finset.Ioc m (2 * m)).filter Nat.Prime) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          have a1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
          have a2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega
        have hdvd_ch : ∀ p ∈ (Finset.Ioc m (2 * m)).filter Nat.Prime, p ∣ Nat.choose (2 * m) m := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hIoc, hpr⟩
          rcases Finset.mem_Ioc.mp hIoc with ⟨hgt, hle⟩
          have hfac := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
          have hsub : 2 * m - m = m := by omega
          rw [hsub] at hfac
          have hpdvd_num : p ∣ (2 * m).factorial := hpr.dvd_factorial.mpr hle
          have hpndvd_m : ¬ p ∣ m.factorial := by
            rw [hpr.dvd_factorial]; omega
          rw [← hfac] at hpdvd_num
          rcases hpr.dvd_mul.mp hpdvd_num with h1 | h2
          · exact (hpr.dvd_mul.mp h1).resolve_right hpndvd_m
          · exact absurd h2 hpndvd_m
        have hprod_le : (∏ p ∈ (Finset.Ioc m (2 * m)).filter Nat.Prime, p) ≤ 2 ^ (2 * m) := by
          have hdvd := prod_primes_dvd_of_dvd (fun p hp => (Finset.mem_filter.mp hp).2) hdvd_ch
          have hch_pos : 0 < Nat.choose (2 * m) m := Nat.choose_pos (by omega)
          exact (Nat.le_of_dvd hch_pos hdvd).trans (choose_two_mul_le m)
        have hIoc_log : ∑ p ∈ (Finset.Ioc m (2 * m)).filter Nat.Prime, Real.log (p : ℝ) ≤
            (2 * Real.log 2) * (m : ℝ) := by
          have hprod_pos : (0 : ℝ) < ((∏ p ∈ (Finset.Ioc m (2 * m)).filter Nat.Prime, p : ℕ) : ℝ) := by
            have hnat : 0 < ∏ p ∈ (Finset.Ioc m (2 * m)).filter Nat.Prime, p :=
              Finset.prod_pos fun _ hp => (Finset.mem_filter.mp hp).2.pos
            exact_mod_cast hnat
          have hlog_eq : ∑ p ∈ (Finset.Ioc m (2 * m)).filter Nat.Prime, Real.log (p : ℝ) =
              Real.log ((∏ p ∈ (Finset.Ioc m (2 * m)).filter Nat.Prime, p : ℕ) : ℝ) := by
            rw [Nat.cast_prod, Real.log_prod]
            intro p hp; exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero
          rw [hlog_eq]
          calc Real.log ((∏ p ∈ (Finset.Ioc m (2 * m)).filter Nat.Prime, p : ℕ) : ℝ)
              ≤ Real.log ((2 ^ (2 * m) : ℕ) : ℝ) := Real.log_le_log hprod_pos (by exact_mod_cast hprod_le)
            _ = (2 * Real.log 2) * (m : ℝ) := by
                rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
        have hih := ih m (by omega)
        rw [hsplit, Finset.sum_union hdisj]
        push_cast; linarith
      · -- Odd case: N = 2 * m + 1 with m ≥ 1
        have hm1 : 1 ≤ m := by omega
        subst hm
        have hsplit : (Finset.Icc 2 (2 * m + 1)).filter Nat.Prime =
            (Finset.Icc 2 (m + 1)).filter Nat.Prime ∪ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime := by
          ext p; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
          constructor
          · rintro ⟨⟨h2, hle⟩, hpr⟩
            by_cases hpm : p ≤ m + 1
            · exact Or.inl ⟨⟨h2, hpm⟩, hpr⟩
            · exact Or.inr ⟨⟨by omega, hle⟩, hpr⟩
          · rintro (⟨⟨h2, hpm⟩, hpr⟩ | ⟨⟨hgt, hle⟩, hpr⟩)
            · exact ⟨⟨h2, by omega⟩, hpr⟩
            · exact ⟨⟨by omega, hle⟩, hpr⟩
        have hdisj : Disjoint ((Finset.Icc 2 (m + 1)).filter Nat.Prime)
            ((Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          have a1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
          have a2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega
        have hdvd_ch : ∀ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime,
            p ∣ Nat.choose (2 * m + 1) m := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hIoc, hpr⟩
          rcases Finset.mem_Ioc.mp hIoc with ⟨hgt, hle⟩
          have hfac := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m + 1 by omega)
          have hsub : 2 * m + 1 - m = m + 1 := by omega
          rw [hsub] at hfac
          have hpdvd_num : p ∣ (2 * m + 1).factorial := hpr.dvd_factorial.mpr hle
          have hpndvd_m : ¬ p ∣ m.factorial := by rw [hpr.dvd_factorial]; omega
          have hpndvd_m1 : ¬ p ∣ (m + 1).factorial := by rw [hpr.dvd_factorial]; omega
          rw [← hfac] at hpdvd_num
          rcases hpr.dvd_mul.mp hpdvd_num with h1 | h2
          · exact (hpr.dvd_mul.mp h1).resolve_right hpndvd_m
          · exact absurd h2 hpndvd_m1
        have hprod_le : (∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p) ≤ 2 ^ (2 * m) := by
          have hdvd := prod_primes_dvd_of_dvd (fun p hp => (Finset.mem_filter.mp hp).2) hdvd_ch
          have hch_pos : 0 < Nat.choose (2 * m + 1) m := Nat.choose_pos (by omega)
          exact (Nat.le_of_dvd hch_pos hdvd).trans (choose_two_mul_succ_le m)
        have hIoc_log : ∑ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, Real.log (p : ℝ) ≤
            (2 * Real.log 2) * (m : ℝ) := by
          have hprod_pos : (0 : ℝ) <
              ((∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p : ℕ) : ℝ) := by
            have hnat : 0 < ∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p :=
              Finset.prod_pos fun _ hp => (Finset.mem_filter.mp hp).2.pos
            exact_mod_cast hnat
          have hlog_eq : ∑ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, Real.log (p : ℝ) =
              Real.log ((∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p : ℕ) : ℝ) := by
            rw [Nat.cast_prod, Real.log_prod]
            intro p hp; exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero
          rw [hlog_eq]
          calc Real.log ((∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p : ℕ) : ℝ)
              ≤ Real.log ((2 ^ (2 * m) : ℕ) : ℝ) := Real.log_le_log hprod_pos (by exact_mod_cast hprod_le)
            _ = (2 * Real.log 2) * (m : ℝ) := by
                rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
        have hih := ih (m + 1) (by omega)
        rw [hsplit, Finset.sum_union hdisj]
        push_cast at hih ⊢; linarith

lemma chebyshev_theta_le_two (N : ℕ) :
    ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ) ≤ 2 * (N : ℝ) := by
  have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  exact (chebyshev_theta_le N).trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg N))

/-- Prime-power log sum bound: `∑_{p^a ≤ N, a ≥ 1} a * log p ≤ 34 * N`. -/
lemma sum_prime_pow_log_le (N : ℕ) :
    ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
      ∑ a ∈ Finset.Icc 1 N, (if p ^ a ≤ N then (a : ℝ) * Real.log (p : ℝ) else 0) ≤
      34 * (N : ℝ) := by
  by_cases hN0 : N ≤ 1
  · interval_cases N <;> simp
  push Not at hN0
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  -- Split a ∈ Icc 1 N into a = 1 and a ∈ Icc 2 N
  have hsplit_a : ∀ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
      ∑ a ∈ Finset.Icc 1 N, (if p ^ a ≤ N then (a : ℝ) * Real.log (p : ℝ) else 0) =
        Real.log (p : ℝ) +
          ∑ a ∈ Finset.Icc 2 N, (if p ^ a ≤ N then (a : ℝ) * Real.log (p : ℝ) else 0) := by
    intro p hp
    have hple : p ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have hIcc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : 1 ∉ Finset.Icc 2 N := by simp
    rw [hIcc, Finset.sum_insert hnot]
    simp [hple]
  rw [Finset.sum_congr rfl hsplit_a, Finset.sum_add_distrib]
  have hpart1 : ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ) ≤ 2 * (N : ℝ) :=
    chebyshev_theta_le_two N
  -- Bound a ≥ 2: only p ≤ ⌊√N⌋₊ and a ≤ ⌊2 log N⌋₊ contribute, each ≤ log N
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hexp_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have := Real.exp_one_lt_d9
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact (Real.le_log_iff_exp_le (by norm_num)).mpr hexp_le
  have hpart2 :
      ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
        ∑ a ∈ Finset.Icc 2 N, (if p ^ a ≤ N then (a : ℝ) * Real.log (p : ℝ) else 0) ≤
        32 * (N : ℝ) := by
    let P2 : Finset ℕ := (Finset.Icc 2 ⌊Real.sqrt (N : ℝ)⌋₊).filter Nat.Prime
    have hzero_out : ∀ p ∈ (Finset.Icc 2 N).filter Nat.Prime, p ∉ P2 →
        ∑ a ∈ Finset.Icc 2 N, (if p ^ a ≤ N then (a : ℝ) * Real.log (p : ℝ) else 0) = 0 := by
      intro p hp hnot
      refine Finset.sum_eq_zero fun a ha => ?_
      have ha2 : 2 ≤ a := (Finset.mem_Icc.mp ha).1
      have hpr := (Finset.mem_filter.mp hp).2
      have hgt : Real.sqrt (N : ℝ) < (p : ℝ) := by
        by_contra hle
        push Not at hle
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, Nat.le_floor hle⟩, hpr⟩)
      have hpa_gt : N < p ^ a := by
        have hsq : (N : ℝ) < (p : ℝ) ^ 2 := by
          have := Real.sq_sqrt hN_pos.le
          nlinarith [Real.sqrt_nonneg (N : ℝ)]
        have hsq_nat : N < p ^ 2 := by exact_mod_cast hsq
        exact lt_of_lt_of_le hsq_nat (Nat.pow_le_pow_right hpr.pos ha2)
      have hnotle : ¬ p ^ a ≤ N := by omega
      simp [hnotle]
    have hsub : P2 ⊆ (Finset.Icc 2 N).filter Nat.Prime := fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨hI, hpr⟩
      have hple : (p : ℝ) ≤ Real.sqrt (N : ℝ) :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hI).2).trans (Nat.floor_le (Real.sqrt_nonneg _))
      have hsqrt_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
        rw [Real.sqrt_le_left hN_pos.le]; nlinarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast (by omega : 1 ≤ N)]
      have hpN : p ≤ N := by exact_mod_cast (hple.trans hsqrt_le)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, hpN⟩, hpr⟩
    have hred : ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
          ∑ a ∈ Finset.Icc 2 N, (if p ^ a ≤ N then (a : ℝ) * Real.log (p : ℝ) else 0) =
        ∑ p ∈ P2, ∑ a ∈ Finset.Icc 2 N, (if p ^ a ≤ N then (a : ℝ) * Real.log (p : ℝ) else 0) :=
      (Finset.sum_subset hsub hzero_out).symm
    rw [hred]
    have hinner : ∀ p ∈ P2,
        ∑ a ∈ Finset.Icc 2 N, (if p ^ a ≤ N then (a : ℝ) * Real.log (p : ℝ) else 0) ≤
          2 * (Real.log (N : ℝ)) ^ 2 := by
      intro p hp
      have hpr := (Finset.mem_filter.mp hp).2
      let A : Finset ℕ := (Finset.Icc 2 N).filter (fun a : ℕ => p ^ a ≤ N)
      rw [← Finset.sum_filter]
      have hA_sub : A ⊆ Finset.Icc 1 ⌊2 * Real.log (N : ℝ)⌋₊ := fun a ha => by
        rcases Finset.mem_filter.mp ha with ⟨hI, hpa⟩
        have hpaR : ((p : ℝ) ^ a) ≤ (N : ℝ) := by exact_mod_cast hpa
        have h2a : (2 : ℝ) ^ a ≤ (N : ℝ) :=
          (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hpr.two_le) a).trans hpaR
        have hlog := Real.log_le_log (by positivity) h2a
        rw [Real.log_pow] at hlog
        have ha_le : (a : ℝ) ≤ 2 * Real.log (N : ℝ) := by nlinarith
        exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hI).1; omega, Nat.le_floor ha_le⟩
      have hterm : ∀ a ∈ A, (a : ℝ) * Real.log (p : ℝ) ≤ Real.log (N : ℝ) := fun a ha => by
        have hpa : ((p : ℝ) ^ a) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_filter.mp ha).2
        have hlog := Real.log_le_log (pow_pos (by exact_mod_cast hpr.pos) a) hpa
        rwa [Real.log_pow] at hlog
      calc ∑ a ∈ A, (a : ℝ) * Real.log (p : ℝ)
          ≤ ∑ _a ∈ A, Real.log (N : ℝ) := Finset.sum_le_sum hterm
        _ = (A.card : ℝ) * Real.log (N : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (⌊2 * Real.log (N : ℝ)⌋₊ : ℝ) * Real.log (N : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ hlogN_nn
            have hc := Finset.card_le_card hA_sub
            rw [Nat.card_Icc] at hc
            exact_mod_cast hc
        _ ≤ (2 * Real.log (N : ℝ)) * Real.log (N : ℝ) :=
            mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hlogN_nn
        _ = 2 * (Real.log (N : ℝ)) ^ 2 := by ring
    have hP2_card : (P2.card : ℝ) ≤ Real.sqrt (N : ℝ) := by
      have h1 : P2.card ≤ (Finset.Icc 2 ⌊Real.sqrt (N : ℝ)⌋₊).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have h2 : (Finset.Icc 2 ⌊Real.sqrt (N : ℝ)⌋₊).card ≤ ⌊Real.sqrt (N : ℝ)⌋₊ := by
        rw [Nat.card_Icc]; omega
      exact (Nat.cast_le.mpr (h1.trans h2)).trans (Nat.floor_le (Real.sqrt_nonneg _))
    have hlog_sq_le : (Real.log (N : ℝ)) ^ 2 ≤ 16 * Real.sqrt (N : ℝ) := by
      have h1 : Real.log (N : ℝ) ≤ 4 * (N : ℝ) ^ (1 / 4 : ℝ) := by
        have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN_pos (1 / 4 : ℝ))
        rw [Real.log_rpow hN_pos] at this; linarith
      have hsq : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (N : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
      calc (Real.log (N : ℝ)) ^ 2 ≤ (4 * (N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ hlogN_nn h1 2
        _ = 16 * ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by ring
        _ = 16 * Real.sqrt (N : ℝ) := by rw [hsq]
    calc ∑ p ∈ P2, ∑ a ∈ Finset.Icc 2 N, (if p ^ a ≤ N then (a : ℝ) * Real.log (p : ℝ) else 0)
        ≤ ∑ _p ∈ P2, (2 * (Real.log (N : ℝ)) ^ 2) := Finset.sum_le_sum hinner
      _ = (P2.card : ℝ) * (2 * (Real.log (N : ℝ)) ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.sqrt (N : ℝ) * (2 * (16 * Real.sqrt (N : ℝ))) :=
          mul_le_mul hP2_card (by linarith) (by positivity) (Real.sqrt_nonneg _)
      _ = 32 * (Real.sqrt (N : ℝ) ^ 2) := by ring
      _ = 32 * (N : ℝ) := by rw [Real.sq_sqrt hN_pos.le]
  linarith

/-! ### Section 2: Rough Dirichlet Convolution `k = h * (μ R)` and `g = ‖k‖` -/

/-- `4Y`-rough indicator function `R(n) = 1_{n > 0 ∧ P⁻(n) > 4Y}`. -/
def roughInd (X n : ℕ) : ℂ :=
  if 0 < n ∧ calRough X n then 1 else 0

/-- Twisted rough function `h(n) = R(n) * f(n) * star(χ(n)) * n^(-i t)`. -/
def calH (X : ℕ) (f : ℕ → ℂ) (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) : ℂ :=
  roughInd X n * f n * star (χ (n : ZMod q)) * Complex.exp (-Complex.I * t * Real.log (n : ℝ))

/-- Dirichlet rough convolution `k = h * (μ R)`. -/
def roughConvK (X : ℕ) (f : ℕ → ℂ) (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors,
    calH X f q χ t d * ((ArithmeticFunction.moebius (n / d) : ℤ) : ℂ) * roughInd X (n / d)

/-- Non-negative multiplicative majorant `g(n) = ‖k(n)‖`. -/
def roughG (X : ℕ) (f : ℕ → ℂ) (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) : ℝ :=
  ‖roughConvK X f q χ t n‖

lemma roughInd_zero (X : ℕ) : roughInd X 0 = 0 := by simp [roughInd]

lemma roughInd_one (X : ℕ) : roughInd X 1 = 1 := by
  have h1 : 0 < 1 ∧ calRough X 1 := ⟨by omega, fun p hp => by simp at hp⟩
  simp [roughInd, h1]

lemma roughInd_eq_one {X n : ℕ} (hn : 0 < n) (hr : calRough X n) : roughInd X n = 1 := by
  simp [roughInd, hn, hr]

lemma roughInd_eq_zero_of_not_rough {X n : ℕ} (hnr : ¬ calRough X n) : roughInd X n = 0 := by
  simp [roughInd, hnr]

lemma roughInd_mul_pos (X : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    roughInd X (a * b) = roughInd X a * roughInd X b := by
  have hiff : calRough X (a * b) ↔ calRough X a ∧ calRough X b := by
    unfold calRough
    rw [Nat.primeFactors_mul ha.ne' hb.ne']
    constructor
    · intro h; exact ⟨fun p hp => h p (Finset.mem_union_left _ hp),
        fun p hp => h p (Finset.mem_union_right _ hp)⟩
    · rintro ⟨h1, h2⟩ p hp
      exact (Finset.mem_union.mp hp).elim (h1 p) (h2 p)
  have hab : 0 < a * b := Nat.mul_pos ha hb
  unfold roughInd
  by_cases hra : calRough X a <;> by_cases hrb : calRough X b
  · have hrab : calRough X (a * b) := hiff.mpr ⟨hra, hrb⟩
    simp [ha, hb, hab, hra, hrb, hrab]
  · have hnr : ¬ calRough X (a * b) := fun h => hrb (hiff.mp h).2
    simp [ha, hb, hab, hra, hrb, hnr]
  · have hnr : ¬ calRough X (a * b) := fun h => hra (hiff.mp h).1
    simp [ha, hb, hab, hra, hrb, hnr]
  · have hnr : ¬ calRough X (a * b) := fun h => hra (hiff.mp h).1
    simp [ha, hb, hab, hra, hrb, hnr]

lemma calH_zero (X : ℕ) (f : ℕ → ℂ) (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) :
    calH X f q χ t 0 = 0 := by simp [calH, roughInd_zero]

lemma calH_one (X : ℕ) {f : ℕ → ℂ} (hf1 : f 1 = 1) (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) :
    calH X f q χ t 1 = 1 := by
  simp [calH, roughInd_one, hf1]

lemma calH_eq_zero_of_not_rough (X : ℕ) (f : ℕ → ℂ) (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ)
    {n : ℕ} (hnr : ¬ calRough X n) : calH X f q χ t n = 0 := by
  simp [calH, roughInd_eq_zero_of_not_rough hnr]

lemma norm_calH_le_one (X : ℕ) {f : ℕ → ℂ} (hf : IsBoundedMult f)
    (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) :
    ‖calH X f q χ t n‖ ≤ 1 := by
  by_cases hn : 0 < n ∧ calRough X n
  · unfold calH
    rw [roughInd_eq_one hn.1 hn.2, one_mul, norm_mul, norm_mul, norm_star]
    have hexp : ‖Complex.exp (-Complex.I * (t : ℂ) * Real.log (n : ℝ))‖ = 1 := by
      have hrew : -Complex.I * (t : ℂ) * Real.log (n : ℝ) =
          ((-(t * Real.log (n : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hrew, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, mul_one]
    exact (mul_le_mul (hf.1 n hn.1) (norm_dirichletChar_le_one χ n) (norm_nonneg _)
      zero_le_one).trans (by norm_num)
  · have hr0 : roughInd X n = 0 := by unfold roughInd; simp [hn]
    simp [calH, hr0]

lemma calH_mul_of_coprime (X : ℕ) {f : ℕ → ℂ} (hf : IsBoundedMult f)
    (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    calH X f q χ t (a * b) = calH X f q χ t a * calH X f q χ t b := by
  unfold calH
  rw [roughInd_mul_pos X ha hb, hf.2 a b ha hb hcop, Nat.cast_mul, map_mul, star_mul']
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [Nat.cast_mul, Real.log_mul ha_pos.ne' hb_pos.ne']
  have hexp : Complex.exp (-Complex.I * (t : ℂ) * ((Real.log (a : ℝ) + Real.log (b : ℝ) : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (t : ℂ) * Real.log (a : ℝ)) *
      Complex.exp (-Complex.I * (t : ℂ) * Real.log (b : ℝ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]; ring

lemma roughConvK_zero (X : ℕ) (f : ℕ → ℂ) (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) :
    roughConvK X f q χ t 0 = 0 := by simp [roughConvK]

lemma roughConvK_one (X : ℕ) {f : ℕ → ℂ} (hf1 : f 1 = 1) (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) :
    roughConvK X f q χ t 1 = 1 := by
  simp [roughConvK, calH_one X hf1, roughInd_one]

/-- `k` is automatically supported on `4Y`-rough integers. -/
lemma roughConvK_eq_zero_of_not_rough (X : ℕ) (f : ℕ → ℂ) (q : ℕ) (χ : DirichletCharacter ℂ q)
    (t : ℝ) {n : ℕ} (hnr : ¬ calRough X n) :
    roughConvK X f q χ t n = 0 := by
  unfold roughConvK
  refine Finset.sum_eq_zero fun d hd => ?_
  have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hn0 : n ≠ 0 := Nat.ne_zero_of_mem_divisors hd
  have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd) hd_pos
  by_cases hrd : calRough X d
  · have hnrq : ¬ calRough X (n / d) := by
      intro hrq
      apply hnr
      intro p hp
      rw [← hmul, Nat.primeFactors_mul hd_pos.ne' hq_pos.ne', Finset.mem_union] at hp
      exact hp.elim (hrd p) (hrq p)
    rw [roughInd_eq_zero_of_not_rough hnrq, mul_zero]
  · rw [calH_eq_zero_of_not_rough X f q χ t hrd, zero_mul, zero_mul]

/-- Exact Möbius inversion `h = k * R` on `n ≥ 1`. -/
lemma calH_eq_sum_divisors_roughConvK (X : ℕ) (f : ℕ → ℂ) (q : ℕ) (χ : DirichletCharacter ℂ q)
    (t : ℝ) {n : ℕ} (hn : 0 < n) :
    calH X f q χ t n =
      ∑ d ∈ n.divisors, roughConvK X f q χ t d * roughInd X (n / d) := by
  -- Expand roughConvK d and interchange sums: ∑_{d ∣ n} ∑_{a ∣ d} = ∑_{a ∣ n} ∑_{b ∣ (n / a)}
  have hstep : ∑ d ∈ n.divisors, roughConvK X f q χ t d * roughInd X (n / d) =
      ∑ a ∈ n.divisors, calH X f q χ t a * roughInd X (n / a) *
        ∑ b ∈ (n / a).divisors, ((ArithmeticFunction.moebius b : ℤ) : ℂ) := by
    unfold roughConvK
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_sigma']
    -- Biject {(d, a) | d ∣ n, a ∣ d} with {(a, b) | a ∣ n, b ∣ (n / a)} via (d, a) ↦ (a, d / a)
    have hbij : ∑ x ∈ n.divisors.sigma (fun d => d.divisors),
          calH X f q χ t x.2 * ((ArithmeticFunction.moebius (x.1 / x.2) : ℤ) : ℂ) *
            roughInd X (x.1 / x.2) * roughInd X (n / x.1) =
        ∑ y ∈ n.divisors.sigma (fun a => (n / a).divisors),
          calH X f q χ t y.1 * roughInd X (n / y.1) * ((ArithmeticFunction.moebius y.2 : ℤ) : ℂ) := by
      refine Finset.sum_bij (fun x _ => ⟨x.2, x.1 / x.2⟩) ?_ ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_sigma.mp hx with ⟨hd, ha⟩
        have hd_dvd : x.1 ∣ n := Nat.dvd_of_mem_divisors hd
        have ha_dvd : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors ha
        have ha_n : x.2 ∣ n := ha_dvd.trans hd_dvd
        have ha_pos : 0 < x.2 := Nat.pos_of_mem_divisors ha
        have hna_ne : n / x.2 ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn ha_n) ha_pos).ne'
        have hq_dvd : x.1 / x.2 ∣ n / x.2 := by
          obtain ⟨c, hc⟩ := hd_dvd
          obtain ⟨e, he⟩ := ha_dvd
          refine ⟨c, ?_⟩
          have h1 : x.1 / x.2 = e := by rw [he, Nat.mul_div_cancel_left _ ha_pos]
          have h2 : n / x.2 = e * c := by
            rw [hc, he, mul_assoc, Nat.mul_div_cancel_left _ ha_pos]
          rw [h1, h2]
        exact Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨ha_n, hn.ne'⟩,
          Nat.mem_divisors.mpr ⟨hq_dvd, hna_ne⟩⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        rcases Finset.mem_sigma.mp hx₁ with ⟨_, ha₁⟩
        rcases Finset.mem_sigma.mp hx₂ with ⟨_, ha₂⟩
        have h1 : x₁.2 = x₂.2 := congrArg Sigma.fst heq
        have h2 : x₁.1 / x₁.2 = x₂.1 / x₂.2 := by
          have := congrArg Sigma.snd heq; simpa using this
        have hmul1 : x₁.2 * (x₁.1 / x₁.2) = x₁.1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha₁)
        have hmul2 : x₂.2 * (x₂.1 / x₂.2) = x₂.1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha₂)
        have hd_eq : x₁.1 = x₂.1 := by rw [← hmul1, ← hmul2, h2, h1]
        exact Sigma.ext hd_eq (by rw [h1])
      · intro y hy
        rcases Finset.mem_sigma.mp hy with ⟨ha, hb⟩
        have ha_dvd : y.1 ∣ n := Nat.dvd_of_mem_divisors ha
        have ha_pos : 0 < y.1 := Nat.pos_of_mem_divisors ha
        have hb_dvd : y.2 ∣ n / y.1 := Nat.dvd_of_mem_divisors hb
        have hab_dvd : y.1 * y.2 ∣ n := by
          obtain ⟨c, hc⟩ := hb_dvd
          refine ⟨c, ?_⟩
          have hmul : y.1 * (n / y.1) = n := Nat.mul_div_cancel' ha_dvd
          rw [← hmul, hc, mul_assoc]
        have hab_ne : y.1 * y.2 ≠ 0 := (Nat.mul_pos ha_pos (Nat.pos_of_mem_divisors hb)).ne'
        refine ⟨⟨y.1 * y.2, y.1⟩, Finset.mem_sigma.mpr
          ⟨Nat.mem_divisors.mpr ⟨hab_dvd, hn.ne'⟩,
           Nat.mem_divisors.mpr ⟨dvd_mul_right y.1 y.2, hab_ne⟩⟩, ?_⟩
        ext
        · rfl
        · simp [Nat.mul_div_cancel_left _ ha_pos]
      · intro x hx
        rcases Finset.mem_sigma.mp hx with ⟨hd, ha⟩
        have hd_dvd : x.1 ∣ n := Nat.dvd_of_mem_divisors hd
        have ha_dvd : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors ha
        have hd_pos : 0 < x.1 := Nat.pos_of_mem_divisors hd
        have ha_pos : 0 < x.2 := Nat.pos_of_mem_divisors ha
        have h1_pos : 0 < x.1 / x.2 := Nat.div_pos (Nat.le_of_dvd hd_pos ha_dvd) ha_pos
        have h2_pos : 0 < n / x.1 := Nat.div_pos (Nat.le_of_dvd hn hd_dvd) hd_pos
        have hprod : (x.1 / x.2) * (n / x.1) = n / x.2 := by
          obtain ⟨c, hc⟩ := hd_dvd
          obtain ⟨e, he⟩ := ha_dvd
          have hq1 : x.1 / x.2 = e := by rw [he, Nat.mul_div_cancel_left _ ha_pos]
          have hq2 : n / x.1 = c := by rw [hc, Nat.mul_div_cancel_left _ hd_pos]
          have hq3 : n / x.2 = e * c := by rw [hc, he, mul_assoc, Nat.mul_div_cancel_left _ ha_pos]
          rw [hq1, hq2, hq3]
        have hr_mul : roughInd X (x.1 / x.2) * roughInd X (n / x.1) = roughInd X (n / x.2) := by
          rw [← roughInd_mul_pos X h1_pos h2_pos, hprod]
        calc calH X f q χ t x.2 * ((ArithmeticFunction.moebius (x.1 / x.2) : ℤ) : ℂ) *
              roughInd X (x.1 / x.2) * roughInd X (n / x.1)
            = calH X f q χ t x.2 * (roughInd X (x.1 / x.2) * roughInd X (n / x.1)) *
                ((ArithmeticFunction.moebius (x.1 / x.2) : ℤ) : ℂ) := by ring
          _ = calH X f q χ t x.2 * roughInd X (n / x.2) *
                ((ArithmeticFunction.moebius (x.1 / x.2) : ℤ) : ℂ) := by rw [hr_mul]
    rw [hbij, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only
    rw [Finset.mul_sum]
  rw [hstep]
  have hmoeb : ∀ m : ℕ, 0 < m →
      (∑ b ∈ m.divisors, ((ArithmeticFunction.moebius b : ℤ) : ℂ)) = if m = 1 then 1 else 0 := by
    intro m hm
    have hZ : ∑ b ∈ m.divisors, ArithmeticFunction.moebius b = if m = 1 then 1 else 0 := by
      have h1 := congrArg (fun F : ArithmeticFunction ℤ => F m) ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.mul_apply] at h1
      have hlhs : ∑ x ∈ m.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
          ∑ b ∈ m.divisors, ArithmeticFunction.moebius b := by
        rw [Nat.sum_divisorsAntidiagonal (f := fun x y => ArithmeticFunction.moebius x * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) y)]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hq_pos : 0 < m / b := Nat.div_pos (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hb)) (Nat.pos_of_mem_divisors hb)
        simp [ArithmeticFunction.zeta_apply, hq_pos.ne']
      rw [hlhs] at h1
      simpa [ArithmeticFunction.one_apply] using h1
    have hC := congrArg (Int.cast (R := ℂ)) hZ
    push_cast at hC
    split_ifs at hC ⊢ <;> simpa using hC
  have hterm : ∀ a ∈ n.divisors,
      calH X f q χ t a * roughInd X (n / a) *
        ∑ b ∈ (n / a).divisors, ((ArithmeticFunction.moebius b : ℤ) : ℂ) =
      if a = n then calH X f q χ t n else 0 := by
    intro a ha
    have ha_dvd : a ∣ n := Nat.dvd_of_mem_divisors ha
    have ha_pos : 0 < a := Nat.pos_of_mem_divisors ha
    have hq_pos : 0 < n / a := Nat.div_pos (Nat.le_of_dvd hn ha_dvd) ha_pos
    rw [hmoeb (n / a) hq_pos]
    have hiff : n / a = 1 ↔ a = n := by
      constructor
      · intro h1; have hmul := Nat.mul_div_cancel' ha_dvd; rw [h1, mul_one] at hmul; exact hmul
      · rintro rfl; exact Nat.div_self hn
    by_cases heq : a = n
    · subst heq
      rw [Nat.div_self hn, roughInd_one]
      simp
    · have hqne : n / a ≠ 1 := fun h => heq (hiff.mp h)
      simp only [hqne, heq, ↓reduceIte, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  have hn_mem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hn.ne'⟩
  simp [hn_mem]

/-- `roughConvK` is multiplicative on coprime positive integers. -/
lemma roughConvK_mul_of_coprime (X : ℕ) {f : ℕ → ℂ} (hf : IsBoundedMult f)
    (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    roughConvK X f q χ t (a * b) = roughConvK X f q χ t a * roughConvK X f q χ t b := by
  unfold roughConvK
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  let φ : ℕ × ℕ → ℕ := fun pair => pair.1 * pair.2
  have hbij : ∑ d ∈ (a * b).divisors,
        calH X f q χ t d * ((ArithmeticFunction.moebius (a * b / d) : ℤ) : ℂ) * roughInd X (a * b / d) =
      ∑ pair ∈ a.divisors ×ˢ b.divisors,
        (calH X f q χ t pair.1 * ((ArithmeticFunction.moebius (a / pair.1) : ℤ) : ℂ) * roughInd X (a / pair.1)) *
        (calH X f q χ t pair.2 * ((ArithmeticFunction.moebius (b / pair.2) : ℤ) : ℂ) * roughInd X (b / pair.2)) := by
    symm
    refine Finset.sum_bij (fun pair _ => pair.1 * pair.2) ?_ ?_ ?_ ?_
    · intro pair hp
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors h1) (Nat.dvd_of_mem_divisors h2),
        (Nat.mul_pos ha hb).ne'⟩
    · intro x hx y hy hxy
      rcases Finset.mem_product.mp hx with ⟨hx1, hx2⟩
      rcases Finset.mem_product.mp hy with ⟨hy1, hy2⟩
      have hdx1 : x.1 ∣ a := Nat.dvd_of_mem_divisors hx1
      have hdx2 : x.2 ∣ b := Nat.dvd_of_mem_divisors hx2
      have hdy1 : y.1 ∣ a := Nat.dvd_of_mem_divisors hy1
      have hdy2 : y.2 ∣ b := Nat.dvd_of_mem_divisors hy2
      have h1_dvd : x.1 ∣ y.1 :=
        (hcop.coprime_dvd_left hdx1 |>.coprime_dvd_right hdy2).dvd_of_dvd_mul_right ⟨x.2, hxy.symm⟩
      have h1_dvd' : y.1 ∣ x.1 :=
        (hcop.coprime_dvd_left hdy1 |>.coprime_dvd_right hdx2).dvd_of_dvd_mul_right ⟨y.2, hxy⟩
      have heq1 : x.1 = y.1 := Nat.dvd_antisymm h1_dvd h1_dvd'
      have heq2 : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors hx1) (by rwa [← heq1] at hxy)
      exact Prod.ext heq1 heq2
    · intro d hd
      have hd_dvd : d ∣ a * b := Nat.dvd_of_mem_divisors hd
      refine ⟨(Nat.gcd d a, Nat.gcd d b), Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ha.ne'⟩,
         Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, hb.ne'⟩⟩, ?_⟩
      exact (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop).mpr hd_dvd
    · intro pair hp
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      have hd1 : pair.1 ∣ a := Nat.dvd_of_mem_divisors h1
      have hd2 : pair.2 ∣ b := Nat.dvd_of_mem_divisors h2
      have hp1 : 0 < pair.1 := Nat.pos_of_mem_divisors h1
      have hp2 : 0 < pair.2 := Nat.pos_of_mem_divisors h2
      have hq1 : 0 < a / pair.1 := Nat.div_pos (Nat.le_of_dvd ha hd1) hp1
      have hq2 : 0 < b / pair.2 := Nat.div_pos (Nat.le_of_dvd hb hd2) hp2
      have hcop_d : Nat.Coprime pair.1 pair.2 := (hcop.coprime_dvd_left hd1).coprime_dvd_right hd2
      have hcop_q : Nat.Coprime (a / pair.1) (b / pair.2) :=
        (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hd1)).coprime_dvd_right (Nat.div_dvd_of_dvd hd2)
      have hdiv_eq : a * b / (pair.1 * pair.2) = (a / pair.1) * (b / pair.2) := by
        have hmul : (pair.1 * pair.2) * ((a / pair.1) * (b / pair.2)) = a * b := by
          calc (pair.1 * pair.2) * ((a / pair.1) * (b / pair.2))
              = (pair.1 * (a / pair.1)) * (pair.2 * (b / pair.2)) := by ring
            _ = a * b := by rw [Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' hd2]
        rw [← hmul, Nat.mul_div_cancel_left _ (Nat.mul_pos hp1 hp2)]
      rw [hdiv_eq, calH_mul_of_coprime X hf q χ t hp1 hp2 hcop_d,
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_q,
        roughInd_mul_pos X hq1 hq2]
      push_cast; ring
  exact hbij

lemma roughG_mul_of_coprime (X : ℕ) {f : ℕ → ℂ} (hf : IsBoundedMult f)
    (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    roughG X f q χ t (a * b) = roughG X f q χ t a * roughG X f q χ t b := by
  unfold roughG
  rw [roughConvK_mul_of_coprime X hf q χ t ha hb hcop, norm_mul]

/-- Exact prime-power value `k(p^a) = h(p^a) - h(p^(a-1))` for `4Y`-rough primes `p` and `a ≥ 1`. -/
lemma roughConvK_prime_pow (X : ℕ) (f : ℕ → ℂ) (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ)
    {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hrp : 4 * calY X < (p : ℝ)) :
    roughConvK X f q χ t (p ^ a) = calH X f q χ t (p ^ a) - calH X f q χ t (p ^ (a - 1)) := by
  unfold roughConvK
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  have hrough_pow : ∀ j : ℕ, calRough X (p ^ j) := fun j q' hq' => by
    have hqpr := Nat.prime_of_mem_primeFactors hq'
    have hdvd := hqpr.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hq')
    have heq : q' = p := (hp.eq_one_or_self_of_dvd q' hdvd).resolve_left hqpr.ne_one
    rw [heq]; exact hrp
  have hterm : ∀ j ∈ Finset.range (a + 1),
      calH X f q χ t (p ^ j) * ((ArithmeticFunction.moebius (p ^ a / p ^ j) : ℤ) : ℂ) *
        roughInd X (p ^ a / p ^ j) =
      if j = a then calH X f q χ t (p ^ a)
      else if j = a - 1 then -calH X f q χ t (p ^ (a - 1)) else 0 := by
    intro j hj
    have hja : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hdiv : p ^ a / p ^ j = p ^ (a - j) := Nat.pow_div hja hp.pos
    rw [hdiv, roughInd_eq_one (pow_pos hp.pos _) (hrough_pow (a - j)), mul_one]
    by_cases h1 : j = a
    · subst h1; simp
    · by_cases h2 : j = a - 1
      · have hsub : a - j = 1 := by omega
        have hne : a - 1 ≠ a := by omega
        rw [hsub, pow_one, ArithmeticFunction.moebius_apply_prime hp]
        subst h2
        simp [hne]
      · have hge2 : 2 ≤ a - j := by omega
        have hnsq : ¬ Squarefree (p ^ (a - j)) := by
          intro hsq
          have hdvd : p * p ∣ p ^ (a - j) := by
            rw [← sq]; exact Nat.pow_dvd_pow p hge2
          exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hdvd))
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
        simp [h1, h2]
  have hrew : ∑ x ∈ Finset.range (a + 1),
        calH X f q χ t ((Function.Embedding.mk (fun k => p ^ k) (Nat.pow_right_injective hp.two_le)) x) *
        ((ArithmeticFunction.moebius (p ^ a / (Function.Embedding.mk (fun k => p ^ k) (Nat.pow_right_injective hp.two_le)) x) : ℤ) : ℂ) *
        roughInd X (p ^ a / (Function.Embedding.mk (fun k => p ^ k) (Nat.pow_right_injective hp.two_le)) x) =
      ∑ j ∈ Finset.range (a + 1),
        (if j = a then calH X f q χ t (p ^ a)
         else if j = a - 1 then -calH X f q χ t (p ^ (a - 1)) else 0) :=
    Finset.sum_congr rfl fun j hj => hterm j hj
  rw [hrew]
  have hsplit : Finset.range (a + 1) = insert a (insert (a - 1) ((Finset.range (a + 1)).erase a |>.erase (a - 1))) := by
    ext j; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_range]; omega
  have ha_ne : a ≠ a - 1 := by omega
  rw [hsplit, Finset.sum_insert (by simp [ha_ne]), Finset.sum_insert (by simp)]
  have hrest : ∑ j ∈ ((Finset.range (a + 1)).erase a).erase (a - 1),
      (if j = a then calH X f q χ t (p ^ a)
       else if j = a - 1 then -calH X f q χ t (p ^ (a - 1)) else 0) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have h1 : j ≠ a - 1 := (Finset.mem_erase.mp hj).1
    have h2 : j ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    simp [h1, h2]
  rw [hrest]
  simp only [↓reduceIte, ha_ne.symm, add_zero]
  ring

lemma roughG_prime_pow_le_two (X : ℕ) {f : ℕ → ℂ} (hf : IsBoundedMult f)
    (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    roughG X f q χ t (p ^ a) ≤ 2 := by
  unfold roughG
  by_cases hrp : 4 * calY X < (p : ℝ)
  · rw [roughConvK_prime_pow X f q χ t hp ha hrp]
    have h1 := norm_calH_le_one X hf q χ t (p ^ a)
    have h2 := norm_calH_le_one X hf q χ t (p ^ (a - 1))
    exact (norm_sub_le _ _).trans (by linarith)
  · have hnr : ¬ calRough X (p ^ a) := fun hr => hrp (hr p
      (Nat.mem_primeFactors.mpr ⟨hp, dvd_pow_self p (by omega), (pow_pos hp.pos a).ne'⟩))
    rw [roughConvK_eq_zero_of_not_rough X f q χ t hnr, norm_zero]
    norm_num

lemma roughG_prime_sq_le (X : ℕ) {f : ℕ → ℂ} (hf : IsBoundedMult f) (hf1 : f 1 = 1)
    (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) {p : ℕ} (hp : p.Prime) (hrp : 4 * calY X < (p : ℝ)) :
    roughG X f q χ t p ^ 2 ≤
      2 * (1 - (f p * star (χ (p : ZMod q)) * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) := by
  have hk := roughConvK_prime_pow X f q χ t hp (a := 1) le_rfl hrp
  simp only [pow_one, Nat.sub_self, pow_zero, calH_one X hf1] at hk
  unfold roughG
  rw [hk, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one, Complex.normSq_eq_norm_sq]
  simp only [map_one, mul_one]
  have hnorm : ‖calH X f q χ t p‖ ≤ 1 := norm_calH_le_one X hf q χ t p
  have hsq : ‖calH X f q χ t p‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (calH X f q χ t p)]
  have hcalH_eq : calH X f q χ t p =
      f p * star (χ (p : ZMod q)) * Complex.exp (-Complex.I * t * Real.log (p : ℝ)) := by
    unfold calH
    have hrp' : calRough X p := fun q' hq' => by
      rw [hp.primeFactors, Finset.mem_singleton] at hq'; rw [hq']; exact hrp
    rw [roughInd_eq_one hp.pos hrp', one_mul]
  rw [hcalH_eq] at hsq ⊢
  linarith

/-- For `4 ≤ calY X` (so every prime `p > 4Y` exceeds `16 = 2^4`), `roughG n ≤ n^(1/4)`. -/
lemma roughG_le_rpow_quarter {X : ℕ} (hY4 : 4 ≤ calY X) {f : ℕ → ℂ} (hf : IsBoundedMult f)
    (hf1 : f 1 = 1) (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    roughG X f q χ t n ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
  by_cases hr : calRough X n
  · -- Write n = ∏ p^e and use multiplicativity of roughG
    have hprod_g : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 4 * calY X < (p : ℝ)) →
        ∀ e : ℕ → ℕ, (∀ p ∈ S, 1 ≤ e p) →
          roughG X f q χ t (∏ p ∈ S, p ^ (e p)) ≤
            ((∏ p ∈ S, p ^ (e p) : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _ _ _
        simp [roughG, roughConvK_one X hf1]
      | @insert p s hps ih =>
        intro hS e he
        have hp := hS p (Finset.mem_insert_self p s)
        have hpe := he p (Finset.mem_insert_self p s)
        have hcop : Nat.Coprime (p ^ (e p)) (∏ r ∈ s, r ^ (e r)) := by
          refine Nat.Coprime.prod_right fun r hr => ?_
          have hne : p ≠ r := fun h => hps (h ▸ hr)
          exact ((Nat.coprime_primes hp.1 (hS r (Finset.mem_insert_of_mem hr)).1).mpr hne).pow _ _
        have hs_pos : 0 < ∏ r ∈ s, r ^ (e r) :=
          Finset.prod_pos fun r hr => pow_pos (hS r (Finset.mem_insert_of_mem hr)).1.pos _
        rw [Finset.prod_insert hps,
          roughG_mul_of_coprime X hf q χ t (pow_pos hp.1.pos _) hs_pos hcop,
          Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
        have hp_bd : roughG X f q χ t (p ^ (e p)) ≤ ((p ^ (e p) : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
          have h1 : roughG X f q χ t (p ^ (e p)) ≤ 2 := roughG_prime_pow_le_two X hf q χ t hp.1 hpe
          have h2 : (16 : ℝ) ≤ ((p ^ (e p) : ℕ) : ℝ) := by
            have h16p : (16 : ℝ) ≤ (p : ℝ) := by linarith [hp.2]
            have hp_le : p ≤ p ^ (e p) := Nat.le_self_pow (by omega) p
            exact h16p.trans (by exact_mod_cast hp_le)
          have h3 : (2 : ℝ) ≤ ((p ^ (e p) : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
            have h := Real.rpow_le_rpow (by norm_num) h2 (by norm_num : (0 : ℝ) ≤ 1 / 4)
            have h16 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
              rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
            linarith
          linarith
        have hih := ih (fun r hr => hS r (Finset.mem_insert_of_mem hr)) e
          (fun r hr => he r (Finset.mem_insert_of_mem hr))
        exact mul_le_mul hp_bd hih (norm_nonneg _) (by positivity)
    have hfac := Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
    rw [Finsupp.prod, Nat.support_factorization] at hfac
    have h1 := hprod_g n.primeFactors
      (fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, hr p hp⟩)
      (fun p => n.factorization p)
      (fun p hp => by
        have hne : n.factorization p ≠ 0 :=
          Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp)
        omega)
    rwa [hfac] at h1
  · unfold roughG
    rw [roughConvK_eq_zero_of_not_rough X f q χ t hr, norm_zero]
    positivity

/-! ### Section 3: Harmonic Sum, Chebyshev Mean Value, and Abel Tail for `roughG` -/

/-- General finite Euler-product upper bound for any nonneg multiplicative `g` supported on `P`-smooth integers. -/
private lemma sum_mult_div_le_euler (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {g : ℕ → ℝ} (hg_nn : ∀ n, 0 ≤ g n) (hg1 : g 1 = 1)
    (hg_mul : ∀ a b, 0 < a → 0 < b → Nat.Coprime a b → g (a * b) = g a * g b)
    (N : ℕ) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, p ∈ P), g n / (n : ℝ) ≤
      ∏ p ∈ P, (1 + ∑ a ∈ Finset.Icc 1 N, g (p ^ a) / ((p : ℝ) ^ a)) := by
  induction P using Finset.induction_on generalizing N with
  | empty =>
    simp only [Finset.prod_empty]
    have hsub : (Finset.Icc 1 N).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, p ∈ (∅ : Finset ℕ)) ⊆ {1} := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hI, hpf⟩
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hI).1
      rw [Finset.mem_singleton]
      by_contra hne
      have hpr := Nat.minFac_prime hne
      exact Finset.notMem_empty _ (hpf _ (Nat.mem_primeFactors.mpr ⟨hpr, Nat.minFac_dvd n, by omega⟩))
    calc ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, p ∈ (∅ : Finset ℕ)), g n / (n : ℝ)
        ≤ ∑ n ∈ ({1} : Finset ℕ), g n / (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => div_nonneg (hg_nn n) (Nat.cast_nonneg n)
      _ = 1 := by simp [hg1]
  | @insert p₀ S hp0S ih =>
    have hp0 : p₀.Prime := hP p₀ (Finset.mem_insert_self p₀ S)
    have hS : ∀ p ∈ S, p.Prime := fun p hp => hP p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hp0S]
    let A := (Finset.Icc 1 N).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, p ∈ insert p₀ S)
    let B := (Finset.Icc 1 N).filter (fun m : ℕ => ∀ p ∈ m.primeFactors, p ∈ S)
    let φ : ℕ → ℕ × ℕ := fun n => (n.factorization p₀, n / p₀ ^ (n.factorization p₀))
    have hφ_maps : ∀ n ∈ A, φ n ∈ (Finset.range (N + 1)) ×ˢ B := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hI, hpf⟩
      rcases Finset.mem_Icc.mp hI with ⟨hn1, hnN⟩
      set e := n.factorization p₀
      have hpdvd : p₀ ^ e ∣ n := Nat.ordProj_dvd n p₀
      set m := n / p₀ ^ e
      have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hpdvd) (pow_pos hp0.pos e)
      have hmN : m ≤ N := (Nat.div_le_self n _).trans hnN
      have heN : e ≤ N := by
        have h1 : e < 2 ^ e := Nat.lt_two_pow_self
        have h2 : 2 ^ e ≤ p₀ ^ e := Nat.pow_le_pow_left hp0.two_le e
        have h3 : p₀ ^ e ≤ n := Nat.le_of_dvd (by omega) hpdvd
        omega
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (show (φ n).1 < N + 1 by dsimp only [φ]; omega),
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmN⟩, fun p hp => ?_⟩⟩
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpm := Nat.dvd_of_mem_primeFactors hp
      have hpn : p ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hpr, hpm.trans (Nat.div_dvd_of_dvd hpdvd), by omega⟩
      rcases Finset.mem_insert.mp (hpf p hpn) with hpeq | hpS
      · exfalso; rw [hpeq] at hpm
        exact Nat.not_dvd_ordCompl hp0 (by omega) hpm
      · exact hpS
    have hφ_inj : Set.InjOn φ (A : Set ℕ) := by
      intro n₁ _ n₂ _ heq
      have hmul1 := Nat.mul_div_cancel' (Nat.ordProj_dvd n₁ p₀)
      have hmul2 := Nat.mul_div_cancel' (Nat.ordProj_dvd n₂ p₀)
      have he := congrArg Prod.fst heq
      have hm := congrArg Prod.snd heq
      dsimp only [φ] at he hm
      rw [← hmul1, ← hmul2, hm, he]
    have hsum_le : ∑ n ∈ A, g n / (n : ℝ) ≤
        (∑ e ∈ Finset.range (N + 1), g (p₀ ^ e) / ((p₀ : ℝ) ^ e)) * (∑ m ∈ B, g m / (m : ℝ)) := by
      calc ∑ n ∈ A, g n / (n : ℝ)
          = ∑ n ∈ A, (g (p₀ ^ (φ n).1) / ((p₀ : ℝ) ^ (φ n).1)) * (g (φ n).2 / ((φ n).2 : ℝ)) := by
            refine Finset.sum_congr rfl fun n hn => ?_
            have hn1 : 0 < n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
            have hpdvd : p₀ ^ (n.factorization p₀) ∣ n := Nat.ordProj_dvd n p₀
            have hmul : p₀ ^ (n.factorization p₀) * (n / p₀ ^ (n.factorization p₀)) = n :=
              Nat.mul_div_cancel' hpdvd
            have hm_pos : 0 < n / p₀ ^ (n.factorization p₀) :=
              Nat.div_pos (Nat.le_of_dvd hn1 hpdvd) (pow_pos hp0.pos _)
            have hcop : Nat.Coprime (p₀ ^ (n.factorization p₀)) (n / p₀ ^ (n.factorization p₀)) :=
              Nat.Coprime.pow_left _ (hp0.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp0 hn1.ne'))
            have hgn : g n = g (p₀ ^ (n.factorization p₀)) * g (n / p₀ ^ (n.factorization p₀)) := by
              conv_lhs => rw [← hmul]
              exact hg_mul _ _ (pow_pos hp0.pos _) hm_pos hcop
            have hnR : (n : ℝ) = ((p₀ : ℝ) ^ (n.factorization p₀)) * ((n / p₀ ^ (n.factorization p₀) : ℕ) : ℝ) := by
              exact_mod_cast hmul.symm
            dsimp only [φ]
            rw [hgn, hnR, mul_div_mul_comm]
        _ = ∑ pair ∈ A.image φ, (g (p₀ ^ pair.1) / ((p₀ : ℝ) ^ pair.1)) * (g pair.2 / (pair.2 : ℝ)) :=
            (Finset.sum_image (f := fun pair : ℕ × ℕ =>
              (g (p₀ ^ pair.1) / ((p₀ : ℝ) ^ pair.1)) * (g pair.2 / (pair.2 : ℝ))) hφ_inj).symm
        _ ≤ ∑ pair ∈ (Finset.range (N + 1)) ×ˢ B,
              (g (p₀ ^ pair.1) / ((p₀ : ℝ) ^ pair.1)) * (g pair.2 / (pair.2 : ℝ)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun pair _ _ =>
              mul_nonneg (div_nonneg (hg_nn _) (by positivity)) (div_nonneg (hg_nn _) (Nat.cast_nonneg _))
            intro pair hp; rcases Finset.mem_image.mp hp with ⟨n, hn, rfl⟩; exact hφ_maps n hn
        _ = (∑ e ∈ Finset.range (N + 1), g (p₀ ^ e) / ((p₀ : ℝ) ^ e)) * (∑ m ∈ B, g m / (m : ℝ)) := by
            rw [Finset.sum_product]
            simpa using (Finset.sum_mul_sum (Finset.range (N + 1)) B
              (fun e => g (p₀ ^ e) / ((p₀ : ℝ) ^ e)) (fun m => g m / (m : ℝ))).symm
    have hrange_eq : ∑ e ∈ Finset.range (N + 1), g (p₀ ^ e) / ((p₀ : ℝ) ^ e) =
        1 + ∑ a ∈ Finset.Icc 1 N, g (p₀ ^ a) / ((p₀ : ℝ) ^ a) := by
      have hsplit : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext e; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp), pow_zero, pow_zero, hg1, div_one]
    rw [hrange_eq] at hsum_le
    have hfac_nn : 0 ≤ 1 + ∑ a ∈ Finset.Icc 1 N, g (p₀ ^ a) / ((p₀ : ℝ) ^ a) := by
      have : 0 ≤ ∑ a ∈ Finset.Icc 1 N, g (p₀ ^ a) / ((p₀ : ℝ) ^ a) :=
        Finset.sum_nonneg fun a _ => div_nonneg (hg_nn _) (by positivity)
      linarith
    exact hsum_le.trans (mul_le_mul_of_nonneg_left (ih hS N) hfac_nn)

/-- Harmonic bound `∑_{n ≤ X} g(n) / n ≤ exp(2) * (log X)^(1/60)` from `calDistRough ≤ 48 log Y`. -/
lemma sum_roughG_div_le :
    ∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      ∀ (f : ℕ → ℂ) (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ),
        IsBoundedMult f → f 1 = 1 → calDistRough X f q χ t ≤ 48 * Real.log (calY X) →
        ∑ n ∈ Finset.Icc 1 X, roughG X f q χ t n / (n : ℝ) ≤
          Real.exp 2 * (Real.log (X : ℝ)) ^ (1 / 60 : ℝ) := by
  obtain ⟨M_mm, C_mert, hCm_pos, hMert⟩ := mertens_bounds
  let L₀ : ℝ := max (|M_mm| + C_mert + 100) (Real.exp 100)
  let X₀ : ℕ := ⌈Real.exp (Real.exp L₀)⌉₊ + ⌈Real.exp (Real.exp 20000000)⌉₊ + 100
  refine ⟨X₀, by omega, fun X hX f q χ t hf hf1 hDR => ?_⟩
  have hX_big1 : Real.exp (Real.exp L₀) ≤ (X : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp (Real.exp L₀)⌉₊ ≤ X by omega))
  have hX_big2 : Real.exp (Real.exp 20000000) ≤ (X : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp (Real.exp 20000000)⌉₊ ≤ X by omega))
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hX_big2
  have hlogX_ge1 : Real.exp L₀ ≤ Real.log (X : ℝ) := (Real.le_log_iff_exp_le hX_pos).mpr hX_big1
  have hlogX_ge2 : Real.exp 20000000 ≤ Real.log (X : ℝ) := (Real.le_log_iff_exp_le hX_pos).mpr hX_big2
  have hlogX_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hlogX_ge2
  have hloglogX_ge : L₀ ≤ Real.log (Real.log (X : ℝ)) :=
    (Real.le_log_iff_exp_le hlogX_pos).mpr hlogX_ge1
  have hloglogX_pos : 0 < Real.log (Real.log (X : ℝ)) := by
    have : (100 : ℝ) ≤ L₀ := (by norm_num : (100 : ℝ) ≤ 100 + 1).trans
      ((Real.add_one_le_exp 100).trans (le_max_right _ _))
    linarith
  have hY4 : 4 ≤ calY X := by
    unfold calY
    have h1 := Real.rpow_le_rpow (Real.exp_pos _).le hlogX_ge2 (by norm_num : (0 : ℝ) ≤ 1 / 1000000)
    rw [← Real.exp_mul] at h1; norm_num at h1
    have h2 : (4 : ℝ) ≤ Real.exp 20 := (by norm_num : (4 : ℝ) ≤ 20 + 1).trans (Real.add_one_le_exp 20)
    linarith
  let P : Finset ℕ := (Finset.Icc 2 X).filter (fun p : ℕ => p.Prime ∧ 4 * calY X < (p : ℝ))
  let g : ℕ → ℝ := roughG X f q χ t
  -- Reduce Icc 1 X to P-smooth numbers (since g n = 0 whenever ¬ calRough X n)
  have hred : ∑ n ∈ Finset.Icc 1 X, g n / (n : ℝ) =
      ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, p ∈ P), g n / (n : ℝ) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot => ?_
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnX⟩
    have hnr : ¬ calRough X n := by
      intro hr
      apply hnot
      refine Finset.mem_filter.mpr ⟨hn, fun p hp => ?_⟩
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hple : p ≤ n := Nat.le_of_dvd hn1 (Nat.dvd_of_mem_primeFactors hp)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, hple.trans hnX⟩, hpr, hr p hp⟩
    dsimp only [g, roughG]
    rw [roughConvK_eq_zero_of_not_rough X f q χ t hnr, norm_zero, zero_div]
  rw [hred]
  have heuler := sum_mult_div_le_euler P (fun p hp => (Finset.mem_filter.mp hp).2.1)
    (fun _ => norm_nonneg _) (by rw [roughConvK_one X hf1, norm_one])
    (fun a b ha hb hcop => roughG_mul_of_coprime X hf q χ t ha hb hcop) X
  -- Bound each Euler factor by exp(g(p)/p + 2 / (p*(p-1)))
  have hfac_exp : ∀ p ∈ P,
      1 + ∑ a ∈ Finset.Icc 1 X, g (p ^ a) / ((p : ℝ) ^ a) ≤
        Real.exp (g p / (p : ℝ) + 4 / ((p : ℝ) ^ 2)) := by
    intro p hp
    have hpr := (Finset.mem_filter.mp hp).2.1
    have hp_gt16 : (16 : ℝ) < (p : ℝ) := by linarith [(Finset.mem_filter.mp hp).2.2]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hX2 : 2 ≤ X := by omega
    have hsplit : Finset.Icc 1 X = insert 1 (Finset.Icc 2 X) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), pow_one, pow_one]
    have htail : ∑ a ∈ Finset.Icc 2 X, g (p ^ a) / ((p : ℝ) ^ a) ≤ 4 / ((p : ℝ) ^ 2) := by
      have hle_geom : ∑ a ∈ Finset.Icc 2 X, g (p ^ a) / ((p : ℝ) ^ a) ≤
          (2 / ((p : ℝ) ^ 2)) * ∑ j ∈ Finset.range X, ((p : ℝ)⁻¹) ^ j := by
        calc ∑ a ∈ Finset.Icc 2 X, g (p ^ a) / ((p : ℝ) ^ a)
            ≤ ∑ a ∈ Finset.Icc 2 X, (2 : ℝ) / ((p : ℝ) ^ a) :=
              Finset.sum_le_sum fun a ha => div_le_div_of_nonneg_right
                (roughG_prime_pow_le_two X hf q χ t hpr (by have := (Finset.mem_Icc.mp ha).1; omega))
                (by positivity)
          _ ≤ (2 / ((p : ℝ) ^ 2)) * ∑ j ∈ Finset.range X, ((p : ℝ)⁻¹) ^ j := by
              have hsub : (Finset.Icc 2 X).image (fun a => a - 2) ⊆ Finset.range X := by
                intro j hj; rcases Finset.mem_image.mp hj with ⟨a, ha, rfl⟩
                have := Finset.mem_Icc.mp ha; exact Finset.mem_range.mpr (by omega)
              have hinj : Set.InjOn (fun a : ℕ => a - 2) ((Finset.Icc 2 X : Finset ℕ) : Set ℕ) := by
                intro a₁ ha₁ a₂ ha₂ heq
                dsimp only at heq
                have h1 := (Finset.mem_Icc.mp ha₁).1; have h2 := (Finset.mem_Icc.mp ha₂).1; omega
              have hrew : ∑ a ∈ Finset.Icc 2 X, (2 : ℝ) / ((p : ℝ) ^ a) =
                  (2 / ((p : ℝ) ^ 2)) * ∑ j ∈ (Finset.Icc 2 X).image (fun a => a - 2), ((p : ℝ)⁻¹) ^ j := by
                rw [Finset.sum_image (f := fun j => ((p : ℝ)⁻¹) ^ j) hinj, Finset.mul_sum]
                refine Finset.sum_congr rfl fun a ha => ?_
                have ha2 : 2 ≤ a := (Finset.mem_Icc.mp ha).1
                have hexp : (p : ℝ) ^ a = (p : ℝ) ^ 2 * (p : ℝ) ^ (a - 2) := by
                  rw [← pow_add, Nat.add_sub_of_le ha2]
                rw [hexp, inv_pow]; field_simp [hp_pos.ne']
              rw [hrew]
              exact mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by positivity)
      have hgeom : ∑ j ∈ Finset.range X, ((p : ℝ)⁻¹) ^ j ≤ 2 := by
        have hlt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        rw [geom_sum_eq hlt1.ne]
        have hrew : (((p : ℝ)⁻¹) ^ X - 1) / ((p : ℝ)⁻¹ - 1) =
            (1 - ((p : ℝ)⁻¹) ^ X) / (1 - (p : ℝ)⁻¹) := by
          rw [← neg_sub (1 : ℝ), ← neg_sub (1 : ℝ) ((p : ℝ)⁻¹), neg_div_neg_eq]
        rw [hrew]
        have hden : (1 / 2 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := by
          have : (p : ℝ)⁻¹ ≤ 1 / 2 := by
            rw [inv_le_comm₀ hp_pos (by norm_num)]; linarith
          linarith
        calc (1 - ((p : ℝ)⁻¹) ^ X) / (1 - (p : ℝ)⁻¹)
            ≤ 1 / (1 / 2 : ℝ) := div_le_div₀ zero_le_one (by linarith [pow_nonneg (inv_nonneg.mpr hp_pos.le) X])
                (by norm_num) hden
          _ = 2 := by norm_num
      calc ∑ a ∈ Finset.Icc 2 X, g (p ^ a) / ((p : ℝ) ^ a)
          ≤ (2 / ((p : ℝ) ^ 2)) * 2 := hle_geom.trans (mul_le_mul_of_nonneg_left hgeom (by positivity))
        _ = 4 / ((p : ℝ) ^ 2) := by ring
    have h1 := Real.add_one_le_exp (g p / (p : ℝ) + 4 / ((p : ℝ) ^ 2))
    linarith
  have hprod_le : ∏ p ∈ P, (1 + ∑ a ∈ Finset.Icc 1 X, g (p ^ a) / ((p : ℝ) ^ a)) ≤
      Real.exp (∑ p ∈ P, g p / (p : ℝ) + ∑ p ∈ P, 4 / ((p : ℝ) ^ 2)) := by
    rw [← Finset.sum_add_distrib, Real.exp_sum]
    have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, p ∈ P) →
        ∏ p ∈ S, (1 + ∑ a ∈ Finset.Icc 1 X, g (p ^ a) / ((p : ℝ) ^ a)) ≤
          ∏ p ∈ S, Real.exp (g p / (p : ℝ) + 4 / ((p : ℝ) ^ 2)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert p s hps ihs =>
        intro hS
        rw [Finset.prod_insert hps, Finset.prod_insert hps]
        have hs_nn : 0 ≤ ∏ r ∈ s, (1 + ∑ a ∈ Finset.Icc 1 X, g (r ^ a) / ((r : ℝ) ^ a)) :=
          Finset.prod_nonneg fun r _ => by
            have : 0 ≤ ∑ a ∈ Finset.Icc 1 X, g (r ^ a) / ((r : ℝ) ^ a) :=
              Finset.sum_nonneg fun _ _ => div_nonneg (norm_nonneg _) (by positivity)
            linarith
        exact mul_le_mul (hfac_exp p (hS p (Finset.mem_insert_self p s)))
          (ihs fun r hr => hS r (Finset.mem_insert_of_mem hr)) hs_nn (Real.exp_pos _).le
    exact hgen P fun _ hp => hp
  -- Bound ∑_{p ∈ P} 4 / p^2 ≤ 2 (since every p ∈ P exceeds 16)
  have hsq_sum : ∑ p ∈ P, 4 / ((p : ℝ) ^ 2) ≤ 2 := by
    have hsub : P ⊆ Finset.Icc 16 (max X 16) := fun p hp => by
      have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      have h16 : (16 : ℝ) < (p : ℝ) := by linarith [(Finset.mem_filter.mp hp).2.2]
      have h16n : 16 ≤ p := by exact_mod_cast h16.le
      exact Finset.mem_Icc.mpr ⟨h16n, hI.2.trans (le_max_left X 16)⟩
    have htele : ∀ M : ℕ, 16 ≤ M → ∑ n ∈ Finset.Icc 16 M, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 / 15 := by
      intro M hM
      have hle : ∀ n ∈ Finset.Icc 16 M, (1 : ℝ) / ((n : ℝ) ^ 2) ≤
          (1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ) := by
        intro n hn
        have hn16 : 16 ≤ n := (Finset.mem_Icc.mp hn).1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
        have hsub_eq : (1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ) =
            1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ)) := by
          have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ n)
          field_simp [hn_pos.ne', hn1_pos.ne']; linarith
        rw [hsub_eq, sq]
        exact one_div_le_one_div_of_le (mul_pos hn1_pos hn_pos)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) hn_pos.le)
      have hsum_t : ∀ k : ℕ, ∑ n ∈ Finset.Icc 16 (16 + k),
          ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ)) = 1 / 15 - 1 / ((16 + k : ℕ) : ℝ) := by
        intro k
        induction k with
        | zero => norm_num
        | succ k ih =>
          have hIcc : Finset.Icc 16 (16 + (k + 1)) = insert (16 + (k + 1)) (Finset.Icc 16 (16 + k)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : 16 + (k + 1) ∉ Finset.Icc 16 (16 + k) := by simp
          rw [hIcc, Finset.sum_insert hnot, ih]
          have hsub : 16 + (k + 1) - 1 = 16 + k := by omega
          rw [hsub]; ring
      have hMeq : M = 16 + (M - 16) := by omega
      calc ∑ n ∈ Finset.Icc 16 M, (1 : ℝ) / ((n : ℝ) ^ 2)
          ≤ ∑ n ∈ Finset.Icc 16 M, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ)) :=
            Finset.sum_le_sum hle
        _ = 1 / 15 - 1 / (M : ℝ) := by
            conv_lhs => rw [hMeq]
            rw [hsum_t (M - 16), ← hMeq]
        _ ≤ 1 / 15 := by
            have hnn : 0 ≤ (1 : ℝ) / (M : ℝ) := by positivity
            linarith
    calc ∑ p ∈ P, 4 / ((p : ℝ) ^ 2)
        = 4 * ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 4 * ∑ n ∈ Finset.Icc 16 (max X 16), (1 : ℝ) / ((n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by norm_num)
      _ ≤ 4 * (1 / 15 : ℝ) := mul_le_mul_of_nonneg_left (htele (max X 16) (le_max_right X 16)) (by norm_num)
      _ ≤ 2 := by norm_num
  -- Cauchy-Schwarz bound on ∑_{p ∈ P} g(p) / p ≤ (1 / 60) * log (log X)
  have hprime_sum : ∑ p ∈ P, g p / (p : ℝ) ≤ (1 / 60 : ℝ) * Real.log (Real.log (X : ℝ)) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq P
      (fun p => g p / Real.sqrt (p : ℝ)) (fun p => 1 / Real.sqrt (p : ℝ))
    have hlhs_eq : ∑ p ∈ P, (g p / Real.sqrt (p : ℝ)) * (1 / Real.sqrt (p : ℝ)) =
        ∑ p ∈ P, g p / (p : ℝ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.1.pos
      rw [div_mul_div_comm, mul_one, Real.mul_self_sqrt hp_pos.le]
    have hrhs1 : ∑ p ∈ P, (g p / Real.sqrt (p : ℝ)) ^ 2 ≤ 2 * calDistRough X f q χ t := by
      unfold calDistRough
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hps := (Finset.mem_filter.mp hp).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hps.1.pos
      rw [div_pow, Real.sq_sqrt hp_pos.le]
      have hsq := roughG_prime_sq_le X hf hf1 q χ t hps.1 hps.2
      calc g p ^ 2 / (p : ℝ)
          ≤ (2 * (1 - (f p * star (χ (p : ZMod q)) * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re)) / (p : ℝ) :=
            div_le_div_of_nonneg_right hsq hp_pos.le
        _ = 2 * ((1 - (f p * star (χ (p : ZMod q)) * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)) := by
            ring
    have hrhs2 : ∑ p ∈ P, (1 / Real.sqrt (p : ℝ)) ^ 2 ≤ 2 * Real.log (Real.log (X : ℝ)) := by
      have hrew : ∑ p ∈ P, (1 / Real.sqrt (p : ℝ)) ^ 2 = ∑ p ∈ P, (1 : ℝ) / (p : ℝ) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.1.pos
        rw [div_pow, one_pow, Real.sq_sqrt hp_pos.le]
      rw [hrew]
      have hsub : P ⊆ (Finset.Icc 2 X).filter Nat.Prime := fun p hp =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
      have hm := (hMert X (by omega)).2
      have hlogX_gt1 : 1 < Real.log (X : ℝ) := by linarith [Real.add_one_le_exp 20000000]
      have hCm_div : C_mert / Real.log (X : ℝ) ≤ C_mert := div_le_self hCm_pos.le hlogX_gt1.le
      have hM_le : M_mm + C_mert ≤ Real.log (Real.log (X : ℝ)) := by
        have h1 : |M_mm| + C_mert + 100 ≤ L₀ := le_max_left _ _
        linarith [le_abs_self M_mm]
      calc ∑ p ∈ P, (1 : ℝ) / (p : ℝ)
          ≤ ∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ Real.log (Real.log (X : ℝ)) + M_mm + C_mert / Real.log (X : ℝ) := by
            linarith [(le_abs_self _).trans hm]
        _ ≤ 2 * Real.log (Real.log (X : ℝ)) := by linarith
    have hDR_le : 2 * calDistRough X f q χ t ≤ (96 / 1000000 : ℝ) * Real.log (Real.log (X : ℝ)) := by
      have hlogY : Real.log (calY X) = (1 / 1000000 : ℝ) * Real.log (Real.log (X : ℝ)) := by
        unfold calY; rw [Real.log_rpow hlogX_pos]
      linarith
    have hsq_le : (∑ p ∈ P, g p / (p : ℝ)) ^ 2 ≤
        ((1 / 60 : ℝ) * Real.log (Real.log (X : ℝ))) ^ 2 := by
      rw [hlhs_eq] at hcs
      have h1 : (∑ p ∈ P, g p / (p : ℝ)) ^ 2 ≤
          ((96 / 1000000 : ℝ) * Real.log (Real.log (X : ℝ))) * (2 * Real.log (Real.log (X : ℝ))) :=
        hcs.trans (mul_le_mul (hrhs1.trans hDR_le) hrhs2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (by positivity))
      have hconst : (96 / 1000000 : ℝ) * 2 ≤ (1 / 60 : ℝ) ^ 2 := by norm_num
      have hrew1 : ((96 / 1000000 : ℝ) * Real.log (Real.log (X : ℝ))) * (2 * Real.log (Real.log (X : ℝ))) =
          ((96 / 1000000 : ℝ) * 2) * (Real.log (Real.log (X : ℝ))) ^ 2 := by ring
      have hrew2 : ((1 / 60 : ℝ) * Real.log (Real.log (X : ℝ))) ^ 2 =
          (1 / 60 : ℝ) ^ 2 * (Real.log (Real.log (X : ℝ))) ^ 2 := by ring
      rw [hrew1] at h1; rw [hrew2]
      exact h1.trans (mul_le_mul_of_nonneg_right hconst (sq_nonneg _))
    have hsum_nn : 0 ≤ ∑ p ∈ P, g p / (p : ℝ) :=
      Finset.sum_nonneg fun _ _ => div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)
    nlinarith [hloglogX_pos]
  calc ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, p ∈ P), g n / (n : ℝ)
      ≤ ∏ p ∈ P, (1 + ∑ a ∈ Finset.Icc 1 X, g (p ^ a) / ((p : ℝ) ^ a)) := heuler
    _ ≤ Real.exp (∑ p ∈ P, g p / (p : ℝ) + ∑ p ∈ P, 4 / ((p : ℝ) ^ 2)) := hprod_le
    _ ≤ Real.exp ((1 / 60 : ℝ) * Real.log (Real.log (X : ℝ)) + 2) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp 2 * (Real.log (X : ℝ)) ^ (1 / 60 : ℝ) := by
        rw [Real.exp_add, mul_comm, Real.rpow_def_of_pos hlogX_pos, mul_comm (Real.log (Real.log (X : ℝ)))]

/-- Astra's Chebyshev mean-value bound: `∑_{n ≤ u} g(n) ≤ 300 * exp(2) * u * (log X)^(-59/60)`
for all `X^(1/2) ≤ u ≤ X`. -/
lemma sum_roughG_le :
    ∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      ∀ (f : ℕ → ℂ) (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ),
        IsBoundedMult f → f 1 = 1 → calDistRough X f q χ t ≤ 48 * Real.log (calY X) →
        ∀ u : ℕ, (X : ℝ) ^ (1 / 2 : ℝ) ≤ (u : ℝ) → u ≤ X →
          ∑ n ∈ Finset.Icc 1 u, roughG X f q χ t n ≤
            300 * Real.exp 2 * (u : ℝ) * (Real.log (X : ℝ)) ^ (-(59 / 60 : ℝ)) := by
  obtain ⟨X₁, hX1_16, hHarm⟩ := sum_roughG_div_le
  let X₀ : ℕ := max X₁ (⌈Real.exp (Real.exp 20000000)⌉₊ + 100)
  refine ⟨X₀, by omega, fun X hX f q χ t hf hf1 hDR u hu_lo hu_hi => ?_⟩
  have hXX1 : X₁ ≤ X := (le_max_left _ _).trans hX
  have hX_big : Real.exp (Real.exp 20000000) ≤ (X : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp (Real.exp 20000000)⌉₊ ≤ X by
      have := (le_max_right _ _).trans hX; omega))
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hX_big
  have hlogX_ge : Real.exp 20000000 ≤ Real.log (X : ℝ) := (Real.le_log_iff_exp_le hX_pos).mpr hX_big
  have hlogX_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hlogX_ge
  have hY4 : 4 ≤ calY X := by
    unfold calY
    have h1 := Real.rpow_le_rpow (Real.exp_pos _).le hlogX_ge (by norm_num : (0 : ℝ) ≤ 1 / 1000000)
    rw [← Real.exp_mul] at h1; norm_num at h1
    linarith [(by norm_num : (4 : ℝ) ≤ 20 + 1).trans (Real.add_one_le_exp 20)]
  have hu_pos : (0 : ℝ) < (u : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hX_pos _) hu_lo
  have hharm := hHarm X hXX1 f q χ t hf hf1 hDR
  let g : ℕ → ℝ := roughG X f q χ t
  -- Step 1: Bound ∑_{n ∈ Icc 1 u} g n * log n ≤ 68 * exp(2) * u * (log X)^(1/60)
  have hweighted : ∑ n ∈ Finset.Icc 1 u, g n * Real.log (n : ℝ) ≤
      68 * Real.exp 2 * (u : ℝ) * (Real.log (X : ℝ)) ^ (1 / 60 : ℝ) := by
    have hlog_dec : ∀ n ∈ Finset.Icc 1 u,
        g n * Real.log (n : ℝ) =
          ∑ p ∈ n.primeFactors, g (n / p ^ (n.factorization p)) *
            g (p ^ (n.factorization p)) * ((n.factorization p : ℝ) * Real.log (p : ℝ)) := by
      intro n hn
      have hn1 : 0 < n := (Finset.mem_Icc.mp hn).1
      have hprod := Nat.prod_factorization_pow_eq_self hn1.ne'
      rw [Finsupp.prod, Nat.support_factorization] at hprod
      have hprodR : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
        have := congrArg (Nat.cast (R := ℝ)) hprod
        simpa [Nat.cast_prod, Nat.cast_pow] using this.symm
      have hlog : Real.log (n : ℝ) = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
        rw [hprodR, Real.log_prod]
        · refine Finset.sum_congr rfl fun p _ => Real.log_pow (p : ℝ) (n.factorization p)
        · intro p hp; exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)
      rw [hlog, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpdvd : p ^ (n.factorization p) ∣ n := Nat.ordProj_dvd n p
      have hmul : (n / p ^ (n.factorization p)) * p ^ (n.factorization p) = n :=
        Nat.div_mul_cancel hpdvd
      have hm_pos : 0 < n / p ^ (n.factorization p) :=
        Nat.div_pos (Nat.le_of_dvd hn1 hpdvd) (pow_pos hpr.pos _)
      have hcop : Nat.Coprime (n / p ^ (n.factorization p)) (p ^ (n.factorization p)) :=
        (Nat.Coprime.pow_left _ (hpr.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hpr hn1.ne'))).symm
      have hgn : g n = g (n / p ^ (n.factorization p)) * g (p ^ (n.factorization p)) := by
        conv_lhs => rw [← hmul]
        exact roughG_mul_of_coprime X hf q χ t hm_pos (pow_pos hpr.pos _) hcop
      rw [hgn]
    rw [Finset.sum_congr rfl hlog_dec]
    -- Map (n, p) injectively into (m, p, a) with m ∈ Icc 1 u, p prime ≤ u/m, 1 ≤ a ≤ u/m, p^a ≤ u/m
    have hstep1 :
        ∑ n ∈ Finset.Icc 1 u, ∑ p ∈ n.primeFactors,
          g (n / p ^ (n.factorization p)) * g (p ^ (n.factorization p)) *
            ((n.factorization p : ℝ) * Real.log (p : ℝ)) ≤
        ∑ m ∈ Finset.Icc 1 u, g m *
          ∑ p ∈ (Finset.Icc 2 (u / m)).filter Nat.Prime,
            ∑ a ∈ Finset.Icc 1 (u / m),
              (if p ^ a ≤ u / m then 2 * ((a : ℝ) * Real.log (p : ℝ)) else 0) := by
      let S_lhs := (Finset.Icc 1 u).sigma (fun n => n.primeFactors)
      let S_rhs := (Finset.Icc 1 u).sigma (fun m =>
        ((Finset.Icc 2 (u / m)).filter Nat.Prime).sigma (fun _ => Finset.Icc 1 (u / m)))
      let ψ : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
        fun x => ⟨x.1 / x.2 ^ (x.1.factorization x.2), ⟨x.2, x.1.factorization x.2⟩⟩
      have hψ_maps : ∀ x ∈ S_lhs, ψ x ∈ S_rhs := by
        intro x hx
        rcases Finset.mem_sigma.mp hx with ⟨hn, hp⟩
        rcases Finset.mem_Icc.mp hn with ⟨hn1, hnu⟩
        have hpr := Nat.prime_of_mem_primeFactors hp
        set e := x.1.factorization x.2
        have he1 : 1 ≤ e := by
          have hne : e ≠ 0 := Finsupp.mem_support_iff.mp (Nat.support_factorization x.1 ▸ hp)
          omega
        have hpdvd : x.2 ^ e ∣ x.1 := Nat.ordProj_dvd x.1 x.2
        set m := x.1 / x.2 ^ e
        have hmul : m * x.2 ^ e = x.1 := Nat.div_mul_cancel hpdvd
        have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hn1 hpdvd) (pow_pos hpr.pos e)
        have hmu : m ≤ u := (Nat.div_le_self x.1 _).trans hnu
        have hpe_le : x.2 ^ e ≤ u / m :=
          (Nat.le_div_iff_mul_le hm1).mpr (by rw [mul_comm, hmul]; exact hnu)
        have hp_le : x.2 ≤ u / m := (Nat.le_self_pow (by omega) x.2).trans hpe_le
        have he_le : e ≤ u / m := by
          have h1 : e < 2 ^ e := Nat.lt_two_pow_self
          have h2 : 2 ^ e ≤ x.2 ^ e := Nat.pow_le_pow_left hpr.two_le e
          omega
        exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmu⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, hp_le⟩, hpr⟩,
            Finset.mem_Icc.mpr ⟨he1, he_le⟩⟩⟩
      have hψ_inj : Set.InjOn ψ (S_lhs : Set (Σ _ : ℕ, ℕ)) := by
        intro x hx y hy hxy
        have h1 : x.1 / x.2 ^ (x.1.factorization x.2) = y.1 / y.2 ^ (y.1.factorization y.2) :=
          congrArg Sigma.fst hxy
        have h2 : x.2 = y.2 := by
          have := congrArg (fun z => z.2.1) hxy; exact this
        have h3 : x.1.factorization x.2 = y.1.factorization y.2 := by
          have := congrArg (fun z => z.2.2) hxy; exact this
        have hmx := Nat.div_mul_cancel (Nat.ordProj_dvd x.1 x.2)
        have hmy := Nat.div_mul_cancel (Nat.ordProj_dvd y.1 y.2)
        have hn_eq : x.1 = y.1 := by rw [← hmx, ← hmy, h1, h3, h2]
        exact Sigma.ext hn_eq (by rw [h2])
      let F : (Σ _ : ℕ, Σ _ : ℕ, ℕ) → ℝ := fun z =>
        g z.1 * (if z.2.1 ^ z.2.2 ≤ u / z.1 then 2 * ((z.2.2 : ℝ) * Real.log (z.2.1 : ℝ)) else 0)
      have hterm_le : ∀ x ∈ S_lhs,
          g (x.1 / x.2 ^ (x.1.factorization x.2)) * g (x.2 ^ (x.1.factorization x.2)) *
            ((x.1.factorization x.2 : ℝ) * Real.log (x.2 : ℝ)) ≤ F (ψ x) := by
        intro x hx
        rcases Finset.mem_sigma.mp hx with ⟨hn, hp⟩
        rcases Finset.mem_Icc.mp hn with ⟨hn1, hnu⟩
        have hpr := Nat.prime_of_mem_primeFactors hp
        set e := x.1.factorization x.2
        have he1 : 1 ≤ e := by
          have hne : e ≠ 0 := Finsupp.mem_support_iff.mp (Nat.support_factorization x.1 ▸ hp)
          omega
        have hpdvd : x.2 ^ e ∣ x.1 := Nat.ordProj_dvd x.1 x.2
        set m := x.1 / x.2 ^ e
        have hmul : m * x.2 ^ e = x.1 := Nat.div_mul_cancel hpdvd
        have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hn1 hpdvd) (pow_pos hpr.pos e)
        have hpe_le : x.2 ^ e ≤ u / m :=
          (Nat.le_div_iff_mul_le hm1).mpr (by rw [mul_comm, hmul]; exact hnu)
        dsimp only [F, ψ]
        have hpe_le' : x.2 ^ x.1.factorization x.2 ≤ u / (x.1 / x.2 ^ x.1.factorization x.2) := hpe_le
        simp only [hpe_le', ↓reduceIte]
        have hg2 : g (x.2 ^ e) ≤ 2 := roughG_prime_pow_le_two X hf q χ t hpr he1
        have hlogp_nn : 0 ≤ (e : ℝ) * Real.log (x.2 : ℝ) :=
          mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hpr.one_lt.le))
        calc g m * g (x.2 ^ e) * ((e : ℝ) * Real.log (x.2 : ℝ))
            ≤ g m * 2 * ((e : ℝ) * Real.log (x.2 : ℝ)) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hg2 (norm_nonneg _)) hlogp_nn
          _ = g m * (2 * ((e : ℝ) * Real.log (x.2 : ℝ))) := by ring
      have hF_nn : ∀ z ∈ S_rhs, 0 ≤ F z := fun z hz => by
        rcases Finset.mem_sigma.mp hz with ⟨_, h2⟩
        rcases Finset.mem_sigma.mp h2 with ⟨hp, _⟩
        have hpr := (Finset.mem_filter.mp hp).2
        dsimp only [F]
        refine mul_nonneg (norm_nonneg _) ?_
        split_ifs
        · exact mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _)
            (Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)))
        · exact le_rfl
      calc ∑ n ∈ Finset.Icc 1 u, ∑ p ∈ n.primeFactors,
            g (n / p ^ (n.factorization p)) * g (p ^ (n.factorization p)) *
              ((n.factorization p : ℝ) * Real.log (p : ℝ))
          = ∑ x ∈ S_lhs,
              g (x.1 / x.2 ^ (x.1.factorization x.2)) * g (x.2 ^ (x.1.factorization x.2)) *
                ((x.1.factorization x.2 : ℝ) * Real.log (x.2 : ℝ)) := Finset.sum_sigma' _ _ _
        _ ≤ ∑ x ∈ S_lhs, F (ψ x) := Finset.sum_le_sum hterm_le
        _ = ∑ z ∈ S_lhs.image ψ, F z := (Finset.sum_image (f := F) hψ_inj).symm
        _ ≤ ∑ z ∈ S_rhs, F z := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun z hz _ => hF_nn z hz
            intro z hz; rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩; exact hψ_maps x hx
        _ = ∑ m ∈ Finset.Icc 1 u, g m *
              ∑ p ∈ (Finset.Icc 2 (u / m)).filter Nat.Prime,
                ∑ a ∈ Finset.Icc 1 (u / m),
                  (if p ^ a ≤ u / m then 2 * ((a : ℝ) * Real.log (p : ℝ)) else 0) := by
            dsimp only [S_rhs, F]
            rw [Finset.sum_sigma]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.sum_sigma, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
    have hinner_bd : ∀ m ∈ Finset.Icc 1 u,
        ∑ p ∈ (Finset.Icc 2 (u / m)).filter Nat.Prime,
          ∑ a ∈ Finset.Icc 1 (u / m),
            (if p ^ a ≤ u / m then 2 * ((a : ℝ) * Real.log (p : ℝ)) else 0) ≤
          68 * ((u : ℝ) / (m : ℝ)) := by
      intro m _
      have hfactor :
          ∑ p ∈ (Finset.Icc 2 (u / m)).filter Nat.Prime,
            ∑ a ∈ Finset.Icc 1 (u / m),
              (if p ^ a ≤ u / m then 2 * ((a : ℝ) * Real.log (p : ℝ)) else 0) =
          2 * ∑ p ∈ (Finset.Icc 2 (u / m)).filter Nat.Prime,
            ∑ a ∈ Finset.Icc 1 (u / m),
              (if p ^ a ≤ u / m then (a : ℝ) * Real.log (p : ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
      rw [hfactor]
      calc 2 * ∑ p ∈ (Finset.Icc 2 (u / m)).filter Nat.Prime,
              ∑ a ∈ Finset.Icc 1 (u / m),
                (if p ^ a ≤ u / m then (a : ℝ) * Real.log (p : ℝ) else 0)
          ≤ 2 * (34 * ((u / m : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_prime_pow_log_le (u / m)) (by norm_num)
        _ ≤ 2 * (34 * ((u : ℝ) / (m : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Nat.cast_div_le (by norm_num)) (by norm_num)
        _ = 68 * ((u : ℝ) / (m : ℝ)) := by ring
    have hsub_uX : Finset.Icc 1 u ⊆ Finset.Icc 1 X := Finset.Icc_subset_Icc_right hu_hi
    calc ∑ n ∈ Finset.Icc 1 u, ∑ p ∈ n.primeFactors,
          g (n / p ^ (n.factorization p)) * g (p ^ (n.factorization p)) *
            ((n.factorization p : ℝ) * Real.log (p : ℝ))
        ≤ ∑ m ∈ Finset.Icc 1 u, g m * (68 * ((u : ℝ) / (m : ℝ))) :=
          hstep1.trans (Finset.sum_le_sum fun m hm =>
            mul_le_mul_of_nonneg_left (hinner_bd m hm) (norm_nonneg _))
      _ = 68 * (u : ℝ) * ∑ m ∈ Finset.Icc 1 u, g m / (m : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      _ ≤ 68 * (u : ℝ) * ∑ m ∈ Finset.Icc 1 X, g m / (m : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_uX fun _ _ _ =>
              div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)) (by positivity)
      _ ≤ 68 * (u : ℝ) * (Real.exp 2 * (Real.log (X : ℝ)) ^ (1 / 60 : ℝ)) :=
          mul_le_mul_of_nonneg_left hharm (by positivity)
      _ = 68 * Real.exp 2 * (u : ℝ) * (Real.log (X : ℝ)) ^ (1 / 60 : ℝ) := by ring
  -- Step 2: Split Icc 1 u into n ≤ ⌊√u⌋₊ and ⌊√u⌋₊ < n ≤ u
  set S : ℕ := ⌊Real.sqrt (u : ℝ)⌋₊
  have hS_le_u : S ≤ u := by
    have h1 : (S : ℝ) ≤ Real.sqrt (u : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
    have h2 : Real.sqrt (u : ℝ) ≤ (u : ℝ) := by
      have hu1 : (1 : ℝ) ≤ (u : ℝ) := by
        have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
        exact (Real.one_le_rpow hX1 (by norm_num)).trans hu_lo
      rw [Real.sqrt_le_left hu_pos.le]; nlinarith
    exact_mod_cast (h1.trans h2)
  have hsplit_u : Finset.Icc 1 u = Finset.Icc 1 S ∪ Finset.Ioc S u := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj_u : Disjoint (Finset.Icc 1 S) (Finset.Ioc S u) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    have a1 := (Finset.mem_Icc.mp h1).2; have a2 := (Finset.mem_Ioc.mp h2).1; omega
  rw [hsplit_u, Finset.sum_union hdisj_u]
  -- Small part: n ≤ √u ⇒ g n ≤ n^(1/4) ≤ u^(1/8), sum ≤ u^(5/8) ≤ u * (log X)^(-1)
  have hsmall_u : ∑ n ∈ Finset.Icc 1 S, g n ≤
      28 * Real.exp 2 * (u : ℝ) * (Real.log (X : ℝ)) ^ (-(59 / 60 : ℝ)) := by
    have hterm : ∀ n ∈ Finset.Icc 1 S, g n ≤ (u : ℝ) ^ (1 / 8 : ℝ) := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnS : (n : ℝ) ≤ (u : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 : (n : ℝ) ≤ (S : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
        exact h1.trans ((Nat.floor_le (Real.sqrt_nonneg _)).trans (Real.sqrt_eq_rpow _).le)
      calc g n ≤ (n : ℝ) ^ (1 / 4 : ℝ) := roughG_le_rpow_quarter hY4 hf hf1 q χ t hn1
        _ ≤ ((u : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg n) hnS (by norm_num)
        _ = (u : ℝ) ^ (1 / 8 : ℝ) := by rw [← Real.rpow_mul hu_pos.le]; norm_num
    have hsum_le : ∑ n ∈ Finset.Icc 1 S, g n ≤ (u : ℝ) ^ (5 / 8 : ℝ) := by
      calc ∑ n ∈ Finset.Icc 1 S, g n
          ≤ ∑ _n ∈ Finset.Icc 1 S, (u : ℝ) ^ (1 / 8 : ℝ) := Finset.sum_le_sum hterm
        _ = (S : ℝ) * (u : ℝ) ^ (1 / 8 : ℝ) := by simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        _ ≤ (u : ℝ) ^ (1 / 2 : ℝ) * (u : ℝ) ^ (1 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_right
              ((Nat.floor_le (Real.sqrt_nonneg _)).trans (Real.sqrt_eq_rpow _).le) (by positivity)
        _ = (u : ℝ) ^ (5 / 8 : ℝ) := by rw [← Real.rpow_add hu_pos]; norm_num
    have hpow_cmp : (u : ℝ) ^ (5 / 8 : ℝ) ≤ (u : ℝ) * (Real.log (X : ℝ)) ^ (-(59 / 60 : ℝ)) := by
      have h1 : (Real.log (X : ℝ)) ^ (59 / 60 : ℝ) ≤ (u : ℝ) ^ (3 / 8 : ℝ) := by
        have hlog_le : Real.log (X : ℝ) ≤ 16 * (X : ℝ) ^ (1 / 16 : ℝ) := by
          have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos (1 / 16 : ℝ))
          rw [Real.log_rpow hX_pos] at this; linarith
        have h16_le : (16 : ℝ) ≤ (X : ℝ) ^ (1 / 8 : ℝ) := by
          have hX16 : (16 : ℝ) ^ (8 : ℝ) ≤ (X : ℝ) := by
            have h1' : (16 : ℝ) ^ (8 : ℝ) ≤ Real.exp 20000000 := by
              have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 20000000) 4
              simp [Finset.sum_range_succ, Nat.factorial] at this
              norm_num at this ⊢; linarith
            linarith [(by linarith : Real.exp 20000000 ≤ Real.exp 20000000 + 1).trans (Real.add_one_le_exp _)]
          have h2' := Real.rpow_le_rpow (by positivity) hX16 (by norm_num : (0 : ℝ) ≤ 1 / 8)
          rw [← Real.rpow_mul (by norm_num)] at h2'; norm_num at h2'; exact h2'
        have hlog_X316 : Real.log (X : ℝ) ≤ (X : ℝ) ^ (3 / 16 : ℝ) := by
          have hmul : (X : ℝ) ^ (1 / 8 : ℝ) * (X : ℝ) ^ (1 / 16 : ℝ) = (X : ℝ) ^ (3 / 16 : ℝ) := by
            rw [← Real.rpow_add hX_pos]; norm_num
          calc Real.log (X : ℝ) ≤ 16 * (X : ℝ) ^ (1 / 16 : ℝ) := hlog_le
            _ ≤ (X : ℝ) ^ (1 / 8 : ℝ) * (X : ℝ) ^ (1 / 16 : ℝ) :=
                mul_le_mul_of_nonneg_right h16_le (by positivity)
            _ = (X : ℝ) ^ (3 / 16 : ℝ) := hmul
        have hX316_u38 : (X : ℝ) ^ (3 / 16 : ℝ) ≤ (u : ℝ) ^ (3 / 8 : ℝ) := by
          have h1' := Real.rpow_le_rpow (by positivity) hu_lo (by norm_num : (0 : ℝ) ≤ 3 / 8)
          rw [← Real.rpow_mul hX_pos.le] at h1'; norm_num at h1'; exact h1'
        have hlog_pow : (Real.log (X : ℝ)) ^ (59 / 60 : ℝ) ≤ Real.log (X : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp 20000000])
            (by norm_num : (59 / 60 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one])
        exact hlog_pow.trans (hlog_X316.trans hX316_u38)
      have hmul : (u : ℝ) ^ (5 / 8 : ℝ) * (u : ℝ) ^ (3 / 8 : ℝ) = (u : ℝ) := by
        rw [← Real.rpow_add hu_pos]; norm_num
      rw [Real.rpow_neg hlogX_pos.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      calc (u : ℝ) ^ (5 / 8 : ℝ) * (Real.log (X : ℝ)) ^ (59 / 60 : ℝ)
          ≤ (u : ℝ) ^ (5 / 8 : ℝ) * (u : ℝ) ^ (3 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (u : ℝ) := hmul
    have hcoeff : (1 : ℝ) ≤ 28 * Real.exp 2 := by
      have : (1 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      linarith
    calc ∑ n ∈ Finset.Icc 1 S, g n
        ≤ (u : ℝ) * (Real.log (X : ℝ)) ^ (-(59 / 60 : ℝ)) := hsum_le.trans hpow_cmp
      _ = 1 * ((u : ℝ) * (Real.log (X : ℝ)) ^ (-(59 / 60 : ℝ))) := (one_mul _).symm
      _ ≤ (28 * Real.exp 2) * ((u : ℝ) * (Real.log (X : ℝ)) ^ (-(59 / 60 : ℝ))) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = 28 * Real.exp 2 * (u : ℝ) * (Real.log (X : ℝ)) ^ (-(59 / 60 : ℝ)) := by ring
  -- Large part: n > √u ≥ X^(1/4) ⇒ log n ≥ (1/4) log X
  have hlarge_u : ∑ n ∈ Finset.Ioc S u, g n ≤
      272 * Real.exp 2 * (u : ℝ) * (Real.log (X : ℝ)) ^ (-(59 / 60 : ℝ)) := by
    have hlog_lb : ∀ n ∈ Finset.Ioc S u, (1 / 4 : ℝ) * Real.log (X : ℝ) ≤ Real.log (n : ℝ) := by
      intro n hn
      have hS_lt : S < n := (Finset.mem_Ioc.mp hn).1
      have hsqrt_lt : Real.sqrt (u : ℝ) < (n : ℝ) :=
        (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hS_lt)
      have hX14_le : (X : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) := by
        have h1 : (X : ℝ) ^ (1 / 4 : ℝ) ≤ (u : ℝ) ^ (1 / 2 : ℝ) := by
          have h := Real.rpow_le_rpow (by positivity) hu_lo (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rw [← Real.rpow_mul hX_pos.le] at h; norm_num at h; exact h
        rw [Real.sqrt_eq_rpow] at hsqrt_lt
        linarith
      have h2 := Real.log_le_log (Real.rpow_pos_of_pos hX_pos _) hX14_le
      rw [Real.log_rpow hX_pos] at h2; exact h2
    have hmul_le : ((1 / 4 : ℝ) * Real.log (X : ℝ)) * ∑ n ∈ Finset.Ioc S u, g n ≤
        ∑ n ∈ Finset.Icc 1 u, g n * Real.log (n : ℝ) := by
      rw [Finset.mul_sum]
      calc ∑ n ∈ Finset.Ioc S u, (1 / 4 : ℝ) * Real.log (X : ℝ) * g n
          ≤ ∑ n ∈ Finset.Ioc S u, g n * Real.log (n : ℝ) :=
            Finset.sum_le_sum fun n hn => by
              rw [mul_comm (g n)]
              exact mul_le_mul_of_nonneg_right (hlog_lb n hn) (norm_nonneg _)
        _ ≤ ∑ n ∈ Finset.Icc 1 u, g n * Real.log (n : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun n hn => by have := Finset.mem_Ioc.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩)
              (fun n hn _ => mul_nonneg (norm_nonneg _)
                (Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp hn).1)))
    have hdiv : ∑ n ∈ Finset.Ioc S u, g n ≤
        (68 * Real.exp 2 * (u : ℝ) * (Real.log (X : ℝ)) ^ (1 / 60 : ℝ)) / ((1 / 4 : ℝ) * Real.log (X : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      calc (∑ n ∈ Finset.Ioc S u, g n) * ((1 / 4 : ℝ) * Real.log (X : ℝ))
          = ((1 / 4 : ℝ) * Real.log (X : ℝ)) * ∑ n ∈ Finset.Ioc S u, g n := by ring
        _ ≤ ∑ n ∈ Finset.Icc 1 u, g n * Real.log (n : ℝ) := hmul_le
        _ ≤ 68 * Real.exp 2 * (u : ℝ) * (Real.log (X : ℝ)) ^ (1 / 60 : ℝ) := hweighted
    have hrew : (68 * Real.exp 2 * (u : ℝ) * (Real.log (X : ℝ)) ^ (1 / 60 : ℝ)) / ((1 / 4 : ℝ) * Real.log (X : ℝ)) =
        272 * Real.exp 2 * (u : ℝ) * (Real.log (X : ℝ)) ^ (-(59 / 60 : ℝ)) := by
      have hpow : (Real.log (X : ℝ)) ^ (1 / 60 : ℝ) / Real.log (X : ℝ) =
          (Real.log (X : ℝ)) ^ (-(59 / 60 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hlogX_pos]
        congr 1; norm_num
      calc (68 * Real.exp 2 * (u : ℝ) * (Real.log (X : ℝ)) ^ (1 / 60 : ℝ)) / ((1 / 4 : ℝ) * Real.log (X : ℝ))
          = 272 * Real.exp 2 * (u : ℝ) * ((Real.log (X : ℝ)) ^ (1 / 60 : ℝ) / Real.log (X : ℝ)) := by ring
        _ = 272 * Real.exp 2 * (u : ℝ) * (Real.log (X : ℝ)) ^ (-(59 / 60 : ℝ)) := by rw [hpow]
    linarith
  linarith

/-- Abel harmonic tail for `roughG`: `∑_{D* < d ≤ u} g(d) / d ≪ (log X)^(-59/60) * (3 + log (u / D*))`. -/
lemma sum_roughG_div_tail_le :
    ∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      ∀ (f : ℕ → ℂ) (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ),
        IsBoundedMult f → f 1 = 1 → calDistRough X f q χ t ≤ 48 * Real.log (calY X) →
        ∀ D u : ℕ, (X : ℝ) ^ (1 / 2 : ℝ) ≤ (D : ℝ) → D ≤ u → u ≤ X →
          ∑ d ∈ Finset.Ioc D u, roughG X f q χ t d / (d : ℝ) ≤
            300 * Real.exp 2 * (Real.log (X : ℝ)) ^ (-(59 / 60 : ℝ)) *
              (3 + Real.log ((u : ℝ) / (D : ℝ))) := by
  obtain ⟨X₁, hX1_16, hMean⟩ := sum_roughG_le
  refine ⟨X₁, hX1_16, fun X hX f q χ t hf hf1 hDR D u hD_lo hDu huX => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hD_pos : (0 : ℝ) < (D : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hX_pos _) hD_lo
  have hu_pos : (0 : ℝ) < (u : ℝ) := lt_of_lt_of_le hD_pos (by exact_mod_cast hDu)
  have hlog_nn : 0 ≤ Real.log ((u : ℝ) / (D : ℝ)) :=
    Real.log_nonneg ((one_le_div hD_pos).mpr (by exact_mod_cast hDu))
  by_cases hEq : D = u
  · subst hEq; simp; positivity
  have hlt : D < u := lt_of_le_of_ne hDu hEq
  let g : ℕ → ℝ := roughG X f q χ t
  let G : ℕ → ℝ := fun m => ∑ n ∈ Finset.Icc 1 m, g n
  let w : ℕ → ℝ := fun m => (1 : ℝ) / (m : ℝ)
  set K : ℝ := 300 * Real.exp 2 * (Real.log (X : ℝ)) ^ (-(59 / 60 : ℝ))
  have hK_nn : 0 ≤ K := by positivity
  have hG_bd : ∀ m : ℕ, D ≤ m → m ≤ u → G m ≤ K * (m : ℝ) := fun m hmD hmu => by
    have hm_lo : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (m : ℝ) := hD_lo.trans (by exact_mod_cast hmD)
    have h1 := hMean X hX f q χ t hf hf1 hDR m hm_lo (hmu.trans huX)
    dsimp only [G, K, g] at h1 ⊢
    linarith [show 300 * Real.exp 2 * (m : ℝ) * (Real.log (X : ℝ)) ^ (-(59 / 60 : ℝ)) =
      300 * Real.exp 2 * (Real.log (X : ℝ)) ^ (-(59 / 60 : ℝ)) * (m : ℝ) by ring]
  have hstep : ∀ d ∈ Finset.Ioc D u, g d / (d : ℝ) = (G d - G (d - 1)) * w d := by
    intro d hd
    have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
    dsimp only [G, w]
    have hIcc : Finset.Icc 1 d = insert d (Finset.Icc 1 (d - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : d ∉ Finset.Icc 1 (d - 1) := by simp; omega
    rw [hIcc, Finset.sum_insert hnot]; ring
  have habel : ∑ d ∈ Finset.Ioc D u, (G d - G (d - 1)) * w d =
      G u * w u - G D * w (D + 1) + ∑ m ∈ Finset.Ico (D + 1) u, G m * (w m - w (m + 1)) := by
    -- Local induction identical to real Abel summation
    have hid : ∀ k : ℕ,
        ∑ d ∈ Finset.Ioc D (D + 1 + k), (G d - G (d - 1)) * w d =
          G (D + 1 + k) * w (D + 1 + k) - G D * w (D + 1) +
            ∑ m ∈ Finset.Ico (D + 1) (D + 1 + k), G m * (w m - w (m + 1)) := by
      intro k
      induction k with
      | zero =>
        have h1 : Finset.Ioc D (D + 1) = {D + 1} := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
        simp only [h1, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, Nat.add_sub_cancel]
        ring
      | succ k ih =>
        have hIoc : Finset.Ioc D (D + 1 + (k + 1)) = insert (D + 1 + (k + 1)) (Finset.Ioc D (D + 1 + k)) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hIco : Finset.Ico (D + 1) (D + 1 + (k + 1)) =
            insert (D + 1 + k) (Finset.Ico (D + 1) (D + 1 + k)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIoc, Finset.sum_insert (by simp), ih, hIco, Finset.sum_insert (by simp)]
        have hsub : D + 1 + (k + 1) - 1 = D + 1 + k := by omega
        rw [hsub]; ring
    have hueq : u = D + 1 + (u - D - 1) := by omega
    have hmain := hid (u - D - 1)
    rwa [← hueq] at hmain
  rw [Finset.sum_congr rfl hstep, habel]
  have hterm1 : G u * w u ≤ K := by
    dsimp only [w]
    calc G u * (1 / (u : ℝ)) ≤ (K * (u : ℝ)) * (1 / (u : ℝ)) :=
          mul_le_mul_of_nonneg_right (hG_bd u hDu le_rfl) (by positivity)
      _ = K := by field_simp [hu_pos.ne']
  have hterm2 : 0 ≤ G D * w (D + 1) :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
  have hterm3 : ∑ m ∈ Finset.Ico (D + 1) u, G m * (w m - w (m + 1)) ≤
      K * (2 + Real.log ((u : ℝ) / (D : ℝ))) := by
    have hstep_m : ∀ m ∈ Finset.Ico (D + 1) u,
        G m * (w m - w (m + 1)) ≤ K * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) := by
      intro m hm
      rcases Finset.mem_Ico.mp hm with ⟨hmD1, hmu⟩
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hdiff : w m - w (m + 1) = 1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
        dsimp only [w]; push_cast; field_simp [hm_pos.ne', hm1_pos.ne']; ring
      have hlog_ge : 1 / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        rw [← Real.log_div hm1_pos.ne' hm_pos.ne']
        have hinv := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
        have hneg : Real.log ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) = -Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
          rw [Real.log_div hm_pos.ne' hm1_pos.ne', Real.log_div hm1_pos.ne' hm_pos.ne']; ring
        have h1m : 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [hm1_pos.ne']; ring
        linarith
      calc G m * (w m - w (m + 1))
          ≤ (K * (m : ℝ)) * (1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ))) := by
            rw [hdiff]; exact mul_le_mul_of_nonneg_right (hG_bd m (by omega) hmu.le) (by positivity)
        _ = K * (1 / ((m + 1 : ℕ) : ℝ)) := by field_simp [hm_pos.ne', hm1_pos.ne']
        _ ≤ K * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_ge hK_nn
    have htele_log : ∑ m ∈ Finset.Ico (D + 1) u, (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) =
        Real.log (u : ℝ) - Real.log ((D + 1 : ℕ) : ℝ) := by
      have hid : ∀ k : ℕ, ∑ m ∈ Finset.Ico (D + 1) (D + 1 + k),
          (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) =
            Real.log ((D + 1 + k : ℕ) : ℝ) - Real.log ((D + 1 : ℕ) : ℝ) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hIco : Finset.Ico (D + 1) (D + 1 + (k + 1)) =
              insert (D + 1 + k) (Finset.Ico (D + 1) (D + 1 + k)) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIco, Finset.sum_insert (by simp), ih]
          have heq : D + 1 + (k + 1) = D + 1 + k + 1 := by omega
          rw [heq]; ring
      have hueq : u = D + 1 + (u - (D + 1)) := by omega
      conv_lhs => rw [hueq]
      rw [hid (u - (D + 1)), ← hueq]
    calc ∑ m ∈ Finset.Ico (D + 1) u, G m * (w m - w (m + 1))
        ≤ ∑ m ∈ Finset.Ico (D + 1) u, K * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) :=
          Finset.sum_le_sum hstep_m
      _ = K * (Real.log (u : ℝ) - Real.log ((D + 1 : ℕ) : ℝ)) := by
          rw [← Finset.mul_sum, htele_log]
      _ ≤ K * (2 + Real.log ((u : ℝ) / (D : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ hK_nn
          rw [Real.log_div hu_pos.ne' hD_pos.ne']
          have hle : Real.log (D : ℝ) ≤ Real.log ((D + 1 : ℕ) : ℝ) :=
            Real.log_le_log hD_pos (by exact_mod_cast Nat.le_succ D)
          linarith
  linarith

end

end Conjectures.Goldbach.Ogp07.L4
