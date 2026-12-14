import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError

namespace Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness

open Finset Filter
open scoped BigOperators Topology

noncomputable section

/-- Von Mangoldt sum in an arithmetic progression. -/
def psiAP (q a X : ℕ) : ℝ :=
  ∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % q = a % q),
    ArithmeticFunction.vonMangoldt k

/-- Chebyshev theta sum in an arithmetic progression. -/
def thetaAP (q a X : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 X).filter (fun p => p.Prime ∧ p % q = a % q),
    Real.log (p : ℝ)

/-- Prime counting function in an arithmetic progression. -/
def piAP (q a X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter (fun p => p.Prime ∧ p % q = a % q)).card

/-- Total prime counting function on [1, X]. -/
def piTotal (X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter (fun p => p.Prime)).card

/-- Unconditional GRH progression bound from Main and GrhProgressionError. -/
theorem grh_psiAP_error :
    ∃ C : ℝ, 0 < C ∧ ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |psiAP q a X - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 := by
  exact Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re

private lemma prime_pow_not_prime_count_le (X : ℕ) :
    (((Finset.range (X + 1)).filter (fun k => IsPrimePow k ∧ ¬k.Prime)).card : ℝ) ≤
      ((Nat.sqrt X + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) := by
  classical
  let S := (Finset.range (X + 1)).filter (fun k => IsPrimePow k ∧ ¬k.Prime)
  let T := (Finset.range (Nat.sqrt X + 1)) ×ˢ (Finset.range (Nat.log 2 X + 1))
  have hsub : S ⊆ T.image (fun pe : ℕ × ℕ => pe.1 ^ pe.2) := by
    intro k hk
    simp only [S, Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨hkX, hpp, hnp⟩
    rw [isPrimePow_nat_iff] at hpp
    rcases hpp with ⟨p, e, hp, he, rfl⟩
    have he2 : 2 ≤ e := by
      rcases Nat.lt_or_ge e 2 with hlt | hge
      · have he1 : e = 1 := by omega
        subst he1
        simp only [pow_one] at hnp
        exact absurd hp hnp
      · exact hge
    have hp2 : 2 ≤ p := hp.two_le
    have hpsq : p * p ≤ X := by
      have h1 : p ^ 2 ≤ p ^ e := Nat.pow_le_pow_right (by omega) he2
      have h2 : p * p = p ^ 2 := by ring
      omega
    have hp_le : p ≤ Nat.sqrt X := Nat.le_sqrt.mpr hpsq
    have h2e : 2 ^ e ≤ X := by
      have h1 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp2 e
      omega
    have he_le : e ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide : 1 < 2) h2e
    refine Finset.mem_image.mpr ⟨(p, e), ?_, rfl⟩
    simp only [T, Finset.mem_product, Finset.mem_range]
    exact ⟨by omega, by omega⟩
  have hcard : S.card ≤ T.card := (Finset.card_le_card hsub).trans Finset.card_image_le
  have hT : T.card = (Nat.sqrt X + 1) * (Nat.log 2 X + 1) := by
    simp only [T, Finset.card_product, Finset.card_range]
  rw [hT] at hcard
  exact_mod_cast hcard

/-- Bound the difference between psiAP and thetaAP via prime powers with exponent at least 2. -/
theorem psiAP_sub_thetaAP_bounds (q a X : ℕ) (hX : 2 ≤ X) :
    0 ≤ psiAP q a X - thetaAP q a X ∧
      psiAP q a X - thetaAP q a X ≤
        ((Nat.sqrt X + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) := by
  classical
  let R := (Finset.range (X + 1)).filter (fun k => k % q = a % q)
  let P := (Finset.Icc 1 X).filter (fun p => p.Prime ∧ p % q = a % q)
  have hPsub : P ⊆ R := by
    intro p hp
    simp only [P, R, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hp ⊢
    exact ⟨by omega, hp.2.2⟩
  have htheta : thetaAP q a X = ∑ k ∈ P, ArithmeticFunction.vonMangoldt k := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2.1
    rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
  have hsplit : psiAP q a X - thetaAP q a X =
      ∑ k ∈ R \ P, ArithmeticFunction.vonMangoldt k := by
    rw [psiAP, htheta, ← Finset.sum_sdiff hPsub]
    ring
  rw [hsplit]
  constructor
  · exact Finset.sum_nonneg fun k _ => ArithmeticFunction.vonMangoldt_nonneg
  · let Q := (Finset.range (X + 1)).filter (fun k => IsPrimePow k ∧ ¬k.Prime)
    have hsum_le : ∑ k ∈ R \ P, ArithmeticFunction.vonMangoldt k ≤
        ∑ k ∈ Q, ArithmeticFunction.vonMangoldt k := by
      have h1 : ∑ k ∈ R \ P, ArithmeticFunction.vonMangoldt k =
          ∑ k ∈ (R \ P).filter (fun k => IsPrimePow k), ArithmeticFunction.vonMangoldt k := by
        symm
        refine Finset.sum_filter_of_ne fun k _ hk => ?_
        by_contra hnot
        exact hk (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnot)
      rw [h1]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_sdiff, R, P, Q, Finset.mem_range,
        Finset.mem_Icc] at hk ⊢
      refine ⟨hk.1.1.1, hk.2, ?_⟩
      intro hpr
      apply hk.1.2
      exact ⟨⟨hpr.one_le, by omega⟩, hpr, hk.1.1.2⟩
    have hterm_le : ∀ k ∈ Q, ArithmeticFunction.vonMangoldt k ≤ Real.log (X : ℝ) := by
      intro k hk
      have hkX : k ≤ X := by
        have := (Finset.mem_filter.mp hk).1
        rw [Finset.mem_range] at this
        omega
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp hk).2.1.ne_zero
      calc ArithmeticFunction.vonMangoldt k
          ≤ Real.log (k : ℝ) := ArithmeticFunction.vonMangoldt_le_log
        _ ≤ Real.log (X : ℝ) := Real.log_le_log (by exact_mod_cast hk1) (by exact_mod_cast hkX)
    calc ∑ k ∈ R \ P, ArithmeticFunction.vonMangoldt k
        ≤ ∑ k ∈ Q, ArithmeticFunction.vonMangoldt k := hsum_le
      _ ≤ ∑ _k ∈ Q, Real.log (X : ℝ) := Finset.sum_le_sum hterm_le
      _ = (Q.card : ℝ) * Real.log (X : ℝ) := by simp
      _ ≤ ((Nat.sqrt X + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) := by
        have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
        exact mul_le_mul_of_nonneg_right (prime_pow_not_prime_count_le X) hlog_nn

/-- thetaAP is bounded above by piAP * log X. -/
lemma thetaAP_le_piAP_mul_log (q a X : ℕ) :
    thetaAP q a X ≤ (piAP q a X : ℝ) * Real.log (X : ℝ) := by
  rw [thetaAP, piAP]
  calc ∑ p ∈ (Finset.Icc 1 X).filter (fun p => p.Prime ∧ p % q = a % q), Real.log (p : ℝ)
      ≤ ∑ _p ∈ (Finset.Icc 1 X).filter (fun p => p.Prime ∧ p % q = a % q), Real.log (X : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        simp only [Finset.mem_filter, Finset.mem_Icc] at hp
        exact Real.log_le_log (by exact_mod_cast hp.1.1) (by exact_mod_cast hp.1.2)
    _ = (((Finset.Icc 1 X).filter (fun p => p.Prime ∧ p % q = a % q)).card : ℝ) *
          Real.log (X : ℝ) := by simp

/-- Upper bound on piAP using a cutoff Y in [2, X]. -/
lemma piAP_le_cutoff_add_thetaAP_div_log (q a X Y : ℕ) (hY : 2 ≤ Y) :
    (piAP q a X : ℝ) ≤ (Y : ℝ) + thetaAP q a X / Real.log (Y : ℝ) := by
  classical
  have hlogY : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
  let S := (Finset.Icc 1 X).filter (fun p => p.Prime ∧ p % q = a % q)
  let S1 := S.filter (fun p => p ≤ Y)
  let S2 := S.filter (fun p => ¬(p ≤ Y))
  have hcard : S.card = S1.card + S2.card := by
    simpa only [S1, S2] using (Finset.card_filter_add_card_filter_not (s := S) (p := fun p => p ≤ Y)).symm
  have hS1_le : S1.card ≤ Y := by
    have hsub : S1 ⊆ Finset.Icc 1 Y := by
      intro p hp
      simp only [S1, S, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨hp.1.1.1, hp.2⟩
    simpa [Nat.card_Icc] using Finset.card_le_card hsub
  have hS2_mul : (S2.card : ℝ) * Real.log (Y : ℝ) ≤ thetaAP q a X := by
    calc (S2.card : ℝ) * Real.log (Y : ℝ)
        = ∑ _p ∈ S2, Real.log (Y : ℝ) := by simp
      _ ≤ ∑ p ∈ S2, Real.log (p : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          simp only [S2, Finset.mem_filter] at hp
          exact Real.log_le_log (by exact_mod_cast (by omega : 0 < Y)) (by exact_mod_cast (by omega : Y ≤ p))
      _ ≤ ∑ p ∈ S, Real.log (p : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ => ?_
          simp only [S, Finset.mem_filter, Finset.mem_Icc] at hp
          exact Real.log_nonneg (by exact_mod_cast hp.1.1)
  have hS2_le : (S2.card : ℝ) ≤ thetaAP q a X / Real.log (Y : ℝ) :=
    (le_div_iff₀ hlogY).mpr hS2_mul
  have hS1_leR : (S1.card : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hS1_le
  have hcardR : (piAP q a X : ℝ) = (S1.card : ℝ) + (S2.card : ℝ) := by
    change (S.card : ℝ) = _
    exact_mod_cast hcard
  linarith

/-- piAP 1 1 X equals piTotal X. -/
lemma piAP_one_eq_piTotal (X : ℕ) : piAP 1 1 X = piTotal X := by
  simp only [piAP, piTotal, Nat.mod_one, and_true]

/-- Asymptotic prime counting in arithmetic progressions under GRH:
    piAP q a X / (X / log X) tends to 1 / phi(q). -/
theorem tendsto_piAP_div_x_div_log (q a : ℕ) (hq : 0 < q) (hcop : Nat.Coprime a q) :
    Tendsto (fun X : ℕ => (piAP q a X : ℝ) / ((X : ℝ) / Real.log (X : ℝ)))
      atTop (nhds (1 / (Nat.totient q : ℝ))) := by
  obtain ⟨C, hC, hgrh⟩ := grh_psiAP_error
  have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hq
  -- First show thetaAP q a X / X tends to 1 / phi(q).
  have htheta_lim : Tendsto (fun X : ℕ => thetaAP q a X / (X : ℝ))
      atTop (nhds (1 / (Nat.totient q : ℝ))) := by
    have hlog_pow : Tendsto (fun X : ℕ => (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 / Real.sqrt (X : ℝ))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ (2 : ℝ) / x ^ ((1 : ℝ) / 2)) atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
          |>.tendsto_div_nhds_zero
      have h2 : Tendsto (fun X : ℕ => 2 * (q : ℝ) * (X : ℝ)) atTop atTop :=
        Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
      have h3 := h1.comp h2
      have h4 : Tendsto (fun X : ℕ =>
          Real.sqrt (2 * (q : ℝ)) * ((Real.log (2 * (q : ℝ) * (X : ℝ))) ^ (2 : ℝ) /
            (2 * (q : ℝ) * (X : ℝ)) ^ ((1 : ℝ) / 2))) atTop (nhds 0) := by
        simpa using h3.const_mul (Real.sqrt (2 * (q : ℝ)))
      refine h4.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with X hX
      have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
      have hqpos : (0 : ℝ) < 2 * (q : ℝ) := by positivity
      have hsq : (2 * (q : ℝ) * (X : ℝ)) ^ ((1 : ℝ) / 2) =
          Real.sqrt (2 * (q : ℝ)) * Real.sqrt (X : ℝ) := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_mul hqpos.le]
      rw [hsq, Real.rpow_two]
      have hsq_ne : Real.sqrt (2 * (q : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hqpos).ne'
      field_simp [hsq_ne]
    have hlog_pow2 : Tendsto (fun X : ℕ =>
        ((Nat.sqrt X + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) / (X : ℝ))
        atTop (nhds 0) := by
      have hbase : Tendsto (fun X : ℕ => (6 : ℝ) * ((Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 / Real.sqrt (X : ℝ)))
          atTop (nhds 0) := by simpa using hlog_pow.const_mul (6 : ℝ)
      refine squeeze_zero' ?_ ?_ hbase
      · filter_upwards [eventually_ge_atTop 2] with X hX
        have hlognn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
        positivity
      · filter_upwards [eventually_ge_atTop 16] with X hX
        have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
        have hsqX_pos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hXpos
        have hsqrt_le : ((Nat.sqrt X + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := by
          have h1 : (Nat.sqrt X : ℝ) ≤ Real.sqrt (X : ℝ) := by
            rw [Real.le_sqrt (Nat.cast_nonneg _) hXpos.le, sq]
            exact_mod_cast Nat.sqrt_le X
          have h2 : (1 : ℝ) ≤ Real.sqrt (X : ℝ) := by
            rw [Real.le_sqrt zero_le_one hXpos.le]
            exact_mod_cast (by omega : 1 ≤ X)
          push_cast
          linarith
        have hlog2_le : ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ 3 * Real.log (X : ℝ) := by
          have hpow : (2 : ℝ) ^ (Nat.log 2 X) ≤ (X : ℝ) := by
            exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
          have hlogp : (Nat.log 2 X : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
            have := Real.log_le_log (by positivity) hpow
            rwa [Real.log_pow] at this
          have hlog2_gt : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
          have hlogX_ge : (1 : ℝ) ≤ Real.log (X : ℝ) := by
            have h16 : Real.exp 1 ≤ (X : ℝ) := by
              have : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
              linarith [Real.exp_one_lt_d9]
            simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h16
          have hnl : (Nat.log 2 X : ℝ) ≤ 2 * Real.log (X : ℝ) := by nlinarith
          push_cast
          linarith
        have hlog_mono : Real.log (X : ℝ) ≤ Real.log (2 * (q : ℝ) * (X : ℝ)) := by
          refine Real.log_le_log hXpos ?_
          have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
          nlinarith
        have hlognn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
        have hnum : ((Nat.sqrt X + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) ≤
            6 * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 := by
          calc ((Nat.sqrt X + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ)
              ≤ (2 * Real.sqrt (X : ℝ)) * (3 * Real.log (X : ℝ)) * Real.log (X : ℝ) := by
                gcongr
            _ = 6 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by ring
            _ ≤ 6 * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 := by
                gcongr
        have hdiv : (6 * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2) / (X : ℝ) =
            6 * ((Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 / Real.sqrt (X : ℝ)) := by
          have hsq2 : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hXpos.le
          rw [div_eq_iff hXpos.ne']
          calc 6 * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2
              = 6 * ((Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 / Real.sqrt (X : ℝ)) *
                  (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) := by
                field_simp [hsqX_pos.ne']
            _ = 6 * ((Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 / Real.sqrt (X : ℝ)) * (X : ℝ) := by
                rw [hsq2]
        rw [← hdiv]
        exact div_le_div_of_nonneg_right hnum hXpos.le
    -- Combine GRH error and prime-power error
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 := Metric.tendsto_nhds.mp (hlog_pow.const_mul C) (ε / 2) (by linarith)
    have h2 := Metric.tendsto_nhds.mp hlog_pow2 (ε / 2) (by linarith)
    filter_upwards [h1, h2, eventually_ge_atTop 2] with X hX1 hX2 hXge
    rw [Real.dist_eq] at hX1 hX2 ⊢
    simp only [mul_zero, sub_zero] at hX1 hX2
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hsqX_pos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hXpos
    have hgrhX := hgrh q a X hq hcop hXge
    have hdiff := psiAP_sub_thetaAP_bounds q a X hXge
    have htri : |thetaAP q a X - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        |psiAP q a X - (X : ℝ) / (Nat.totient q : ℝ)| + |psiAP q a X - thetaAP q a X| := by
      have heq : thetaAP q a X - (X : ℝ) / (Nat.totient q : ℝ) =
          (psiAP q a X - (X : ℝ) / (Nat.totient q : ℝ)) - (psiAP q a X - thetaAP q a X) := by ring
      rw [heq]
      exact abs_sub _ _
    have hdiv_eq : thetaAP q a X / (X : ℝ) - 1 / (Nat.totient q : ℝ) =
        (thetaAP q a X - (X : ℝ) / (Nat.totient q : ℝ)) / (X : ℝ) := by
      field_simp [hXpos.ne', hphi_pos.ne']
    rw [hdiv_eq, abs_div, abs_of_pos hXpos]
    have hgrh_div : |psiAP q a X - (X : ℝ) / (Nat.totient q : ℝ)| / (X : ℝ) ≤
        C * ((Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 / Real.sqrt (X : ℝ)) := by
      have hsq2 : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hXpos.le
      calc |psiAP q a X - (X : ℝ) / (Nat.totient q : ℝ)| / (X : ℝ)
          ≤ (C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2) / (X : ℝ) :=
            div_le_div_of_nonneg_right hgrhX hXpos.le
        _ = C * ((Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 / Real.sqrt (X : ℝ)) := by
            rw [div_eq_iff hXpos.ne']
            calc C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2
                = C * ((Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 / Real.sqrt (X : ℝ)) *
                    (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) := by
                  field_simp [hsqX_pos.ne']
              _ = C * ((Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 / Real.sqrt (X : ℝ)) * (X : ℝ) := by
                  rw [hsq2]
    have hpp_div : |psiAP q a X - thetaAP q a X| / (X : ℝ) ≤
        ((Nat.sqrt X + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) / (X : ℝ) := by
      rw [abs_of_nonneg hdiff.1]
      exact div_le_div_of_nonneg_right hdiff.2 hXpos.le
    have h1' : C * ((Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 / Real.sqrt (X : ℝ)) < ε / 2 :=
      lt_of_le_of_lt (le_abs_self _) hX1
    have h2' : ((Nat.sqrt X + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) / (X : ℝ) < ε / 2 :=
      lt_of_le_of_lt (le_abs_self _) hX2
    have hsum : |thetaAP q a X - (X : ℝ) / (Nat.totient q : ℝ)| / (X : ℝ) ≤
        |psiAP q a X - (X : ℝ) / (Nat.totient q : ℝ)| / (X : ℝ) +
          |psiAP q a X - thetaAP q a X| / (X : ℝ) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right htri hXpos.le
    linarith
  -- Now sandwich piAP q a X / (X / log X) between thetaAP / X and an upper bound with cutoff Y = X / (Nat.log 2 X + 1)^2.
  let Y : ℕ → ℕ := fun X => X / (Nat.log 2 X + 1) ^ 2
  have hupper : Tendsto (fun X : ℕ =>
      ((Y X : ℝ) + thetaAP q a X / Real.log (Y X : ℝ)) / ((X : ℝ) / Real.log (X : ℝ)))
      atTop (nhds (1 / (Nat.totient q : ℝ))) := by
    have hY_term : Tendsto (fun X : ℕ => (Y X : ℝ) * Real.log (X : ℝ) / (X : ℝ)) atTop (nhds 0) := by
      have hinv : Tendsto (fun X : ℕ => (4 : ℝ) / Real.log (X : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      refine squeeze_zero' ?_ ?_ hinv
      · filter_upwards [eventually_ge_atTop 2] with X hX
        have hlognn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
        positivity
      · filter_upwards [eventually_ge_atTop 4] with X hX
        have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
        have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
        have hYle : (Y X : ℝ) ≤ (X : ℝ) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 := by
          dsimp only [Y]
          rw [le_div_iff₀ (by positivity)]
          exact_mod_cast Nat.div_mul_le_self X ((Nat.log 2 X + 1) ^ 2)
        have hlog_le : Real.log (X : ℝ) / 2 ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) := by
          have hlt : X < 2 ^ (Nat.log 2 X + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
          have hXle : (X : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 X + 1) := by exact_mod_cast hlt.le
          have hlp := Real.log_le_log hXpos hXle
          rw [Real.log_pow] at hlp
          have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
          have hnn : (0 : ℝ) ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) := by positivity
          have h1 : ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hlog2_le hnn
          push_cast at hlp h1 ⊢
          linarith
        have hsq_ge : (Real.log (X : ℝ)) ^ 2 / 4 ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 := by
          nlinarith
        have hYle2 : (Y X : ℝ) ≤ (X : ℝ) / ((Real.log (X : ℝ)) ^ 2 / 4) := by
          refine hYle.trans (div_le_div_of_nonneg_left hXpos.le (by positivity) hsq_ge)
        calc (Y X : ℝ) * Real.log (X : ℝ) / (X : ℝ)
            ≤ ((X : ℝ) / ((Real.log (X : ℝ)) ^ 2 / 4)) * Real.log (X : ℝ) / (X : ℝ) := by
              gcongr
          _ = 4 / Real.log (X : ℝ) := by field_simp [hXpos.ne', hlogX.ne']
    have hlog_ratio : Tendsto (fun X : ℕ => Real.log (X : ℝ) / Real.log (Y X : ℝ)) atTop (nhds 1) := by
      have hlogY_diff : Tendsto (fun X : ℕ => Real.log (Y X : ℝ) / Real.log (X : ℝ)) atTop (nhds 1) := by
        have hlow : Tendsto (fun X : ℕ => 1 - Real.log (2 * (3 * Real.log (X : ℝ)) ^ 2) / Real.log (X : ℝ))
            atTop (nhds 1) := by
          have hzero : Tendsto (fun X : ℕ => Real.log (2 * (3 * Real.log (X : ℝ)) ^ 2) / Real.log (X : ℝ))
              atTop (nhds 0) := by
            have h1 : Tendsto (fun t : ℝ => Real.log (18 * t ^ 2) / t) atTop (nhds 0) := by
              have ha : Tendsto (fun t : ℝ => Real.log 18 / t) atTop (nhds 0) :=
                tendsto_const_nhds.div_atTop tendsto_id
              have hb : Tendsto (fun t : ℝ => 2 * (Real.log t / t)) atTop (nhds 0) := by
                simpa using (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.const_mul 2
              have hsum := ha.add hb
              simp only [add_zero] at hsum
              refine hsum.congr' ?_
              filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
              rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
              ring
            refine (h1.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).congr fun X => ?_
            dsimp only [Function.comp_apply]
            have h18 : (18 : ℝ) * Real.log (X : ℝ) ^ 2 = 2 * (3 * Real.log (X : ℝ)) ^ 2 := by ring
            rw [h18]
          simpa using tendsto_const_nhds.sub hzero
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
        · filter_upwards [eventually_ge_atTop 1000] with X hX
          have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
          have hlogX : 1 ≤ Real.log (X : ℝ) := by
            have : Real.exp 1 ≤ (X : ℝ) := by
              have h1000 : (1000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
              linarith [Real.exp_one_lt_d9]
            simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
          have hlog2_le : ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ 3 * Real.log (X : ℝ) := by
            have hpow : (2 : ℝ) ^ (Nat.log 2 X) ≤ (X : ℝ) := by
              exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
            have hlp : (Nat.log 2 X : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
              have := Real.log_le_log (by positivity) hpow
              rwa [Real.log_pow] at this
            have hlog2_gt : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
            have hnl : (Nat.log 2 X : ℝ) ≤ 2 * Real.log (X : ℝ) := by nlinarith
            push_cast
            linarith
          have hdenom_le : (((Nat.log 2 X + 1) ^ 2 : ℕ) : ℝ) ≤ (3 * Real.log (X : ℝ)) ^ 2 := by
            push_cast at hlog2_le ⊢
            nlinarith
          -- Also show 2 * (3 * log X)^2 <= X for X >= 1000? Wait: check using log X <= 2 * X^(1/4)
          -- Actually use X / (2 * (3 log X)^2) <= Y X when 2 * (Nat.log 2 X + 1)^2 <= X.
          have h2d_le : 2 * (Nat.log 2 X + 1) ^ 2 ≤ X := by
            -- For X >= 1000, log2 X <= X^(1/3), actually prove via 2^(k) <= X => 2*(k+1)^2 <= 2^k for k >= 9
            have hk9 : 9 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ 9 ≤ X)
            have h2k_le : 2 ^ (Nat.log 2 X) ≤ X := Nat.pow_log_le_self 2 (by omega)
            have hind : ∀ k : ℕ, 9 ≤ k → 2 * (k + 1) ^ 2 ≤ 2 ^ k := by
              intro k hk
              induction k, hk using Nat.le_induction with
              | base => decide
              | succ m hm ih =>
                have hsq : 2 * (m + 1 + 1) ^ 2 ≤ 2 * (2 * (m + 1) ^ 2) := by nlinarith
                calc 2 * (m + 1 + 1) ^ 2 ≤ 2 * (2 * (m + 1) ^ 2) := hsq
                  _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
                  _ = 2 ^ (m + 1) := by ring
            exact (hind (Nat.log 2 X) hk9).trans h2k_le
          have hY_ge : (X : ℝ) / (2 * (3 * Real.log (X : ℝ)) ^ 2) ≤ (Y X : ℝ) := by
            have h1 : (X : ℝ) / (2 * (((Nat.log 2 X + 1) ^ 2 : ℕ) : ℝ)) ≤ (Y X : ℝ) := by
              dsimp only [Y]
              have hd_pos : 0 < (Nat.log 2 X + 1) ^ 2 := by positivity
              have hdiv_ge : X ≤ (X / (Nat.log 2 X + 1) ^ 2 + 1) * (Nat.log 2 X + 1) ^ 2 := by
                have := Nat.div_add_mod X ((Nat.log 2 X + 1) ^ 2)
                have hmod := Nat.mod_lt X hd_pos
                nlinarith
              have hdiv_pos : 1 ≤ X / (Nat.log 2 X + 1) ^ 2 := by
                rw [Nat.le_div_iff_mul_le hd_pos]
                omega
              have h2Y : X ≤ 2 * (X / (Nat.log 2 X + 1) ^ 2) * (Nat.log 2 X + 1) ^ 2 := by nlinarith
              rw [div_le_iff₀ (by positivity)]
              have h2YR : (X : ℝ) ≤ (X / (Nat.log 2 X + 1) ^ 2 : ℕ) * (2 * (((Nat.log 2 X + 1) ^ 2 : ℕ) : ℝ)) := by
                have : (X : ℝ) ≤ ((2 * (X / (Nat.log 2 X + 1) ^ 2) * (Nat.log 2 X + 1) ^ 2 : ℕ) : ℝ) := by
                  exact_mod_cast h2Y
                push_cast at this ⊢
                linarith
              exact h2YR
            refine le_trans ?_ h1
            exact div_le_div_of_nonneg_left hXpos.le (by positivity) (by nlinarith)
          have hlog_ge : Real.log (X : ℝ) - Real.log (2 * (3 * Real.log (X : ℝ)) ^ 2) ≤ Real.log (Y X : ℝ) := by
            rw [← Real.log_div hXpos.ne' (by positivity)]
            exact Real.log_le_log (by positivity) hY_ge
          have hlogXpos : 0 < Real.log (X : ℝ) := by linarith
          rw [← div_self hlogXpos.ne', ← sub_div]
          exact div_le_div_of_nonneg_right hlog_ge hlogXpos.le
        · filter_upwards [eventually_ge_atTop 1000] with X hX
          have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
          have hlogXpos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
          have hYleX : Y X ≤ X := Nat.div_le_self X _
          have hYpos : 0 < Y X := by
            dsimp only [Y]
            have hd_pos : 0 < (Nat.log 2 X + 1) ^ 2 := by positivity
            have hk9 : 9 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ 9 ≤ X)
            have h2k_le : 2 ^ (Nat.log 2 X) ≤ X := Nat.pow_log_le_self 2 (by omega)
            have hind : ∀ k : ℕ, 9 ≤ k → (k + 1) ^ 2 ≤ 2 ^ k := by
              intro k hk
              induction k, hk using Nat.le_induction with
              | base => decide
              | succ m hm ih =>
                have hsq : (m + 1 + 1) ^ 2 ≤ 2 * (m + 1) ^ 2 := by nlinarith
                calc (m + 1 + 1) ^ 2 ≤ 2 * (m + 1) ^ 2 := hsq
                  _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
                  _ = 2 ^ (m + 1) := by ring
            exact Nat.div_pos ((hind _ hk9).trans h2k_le) hd_pos
          rw [div_le_one hlogXpos]
          exact Real.log_le_log (by exact_mod_cast hYpos) (by exact_mod_cast hYleX)
      have hinv := hlogY_diff.inv₀ one_ne_zero
      simpa only [inv_one, inv_div] using hinv
    have hcomb := hY_term.add (htheta_lim.mul hlog_ratio)
    simp only [zero_add, mul_one] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 1000] with X hX
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hlogXpos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    field_simp [hXpos.ne', hlogXpos.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htheta_lim hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with X hX
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hlogXpos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hle := thetaAP_le_piAP_mul_log q a X
    rw [div_div_eq_mul_div, div_le_div_iff_of_pos_right hXpos]
    exact hle
  · filter_upwards [eventually_ge_atTop 1000] with X hX
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hlogXpos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hYge2 : 2 ≤ Y X := by
      dsimp only [Y]
      have hd_pos : 0 < (Nat.log 2 X + 1) ^ 2 := by positivity
      rw [Nat.le_div_iff_mul_le hd_pos]
      have hk9 : 9 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ 9 ≤ X)
      have h2k_le : 2 ^ (Nat.log 2 X) ≤ X := Nat.pow_log_le_self 2 (by omega)
      have hind : ∀ k : ℕ, 9 ≤ k → 2 * (k + 1) ^ 2 ≤ 2 ^ k := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => decide
        | succ m hm ih =>
          have hsq : 2 * (m + 1 + 1) ^ 2 ≤ 2 * (2 * (m + 1) ^ 2) := by nlinarith
          calc 2 * (m + 1 + 1) ^ 2 ≤ 2 * (2 * (m + 1) ^ 2) := hsq
            _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
            _ = 2 ^ (m + 1) := by ring
      exact (hind _ hk9).trans h2k_le
    exact div_le_div_of_nonneg_right (piAP_le_cutoff_add_thetaAP_div_log q a X (Y X) hYge2)
      (div_pos hXpos hlogXpos).le

/-- Relative prime density in a reduced residue class mod q tends to 1 / phi(q). -/
theorem tendsto_piAP_div_piTotal (q a : ℕ) (hq : 0 < q) (hcop : Nat.Coprime a q) :
    Tendsto (fun X : ℕ => (piAP q a X : ℝ) / (piTotal X : ℝ))
      atTop (nhds (1 / (Nat.totient q : ℝ))) := by
  have hnum := tendsto_piAP_div_x_div_log q a hq hcop
  have hden : Tendsto (fun X : ℕ => (piTotal X : ℝ) / ((X : ℝ) / Real.log (X : ℝ)))
      atTop (nhds 1) := by
    have h1 := tendsto_piAP_div_x_div_log 1 1 (by decide) (by decide)
    simp only [piAP_one_eq_piTotal, Nat.totient_one, Nat.cast_one, div_one] at h1
    exact h1
  have hq_lim := hnum.div hden one_ne_zero
  simp only [div_one] at hq_lim
  refine hq_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with X hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogXpos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hne : (X : ℝ) / Real.log (X : ℝ) ≠ 0 := (div_pos hXpos hlogXpos).ne'
  simp only [Pi.div_apply]
  field_simp [hne]

/-- The sharpness prime subset A0: primes congruent to 1, 2, 4, 7, or 13 mod 15. -/
def A0 (n : ℕ) : Prop :=
  n.Prime ∧ (n % 15 = 1 ∨ n % 15 = 2 ∨ n % 15 = 4 ∨ n % 15 = 7 ∨ n % 15 = 13)

private lemma mod15_three_sum_ne_14 (a b c : ℕ)
    (ha : a % 15 = 1 ∨ a % 15 = 2 ∨ a % 15 = 4 ∨ a % 15 = 7 ∨ a % 15 = 13)
    (hb : b % 15 = 1 ∨ b % 15 = 2 ∨ b % 15 = 4 ∨ b % 15 = 7 ∨ b % 15 = 13)
    (hc : c % 15 = 1 ∨ c % 15 = 2 ∨ c % 15 = 4 ∨ c % 15 = 7 ∨ c % 15 = 13) :
    (a + b + c) % 15 ≠ 14 := by
  omega

private lemma card_A0_eq (X : ℕ) [DecidablePred A0] :
    ((Finset.Icc 1 X).filter (fun p : ℕ => A0 p)).card =
      piAP 15 1 X + piAP 15 2 X + piAP 15 4 X + piAP 15 7 X + piAP 15 13 X := by
  let S (a : ℕ) := (Finset.Icc 1 X).filter (fun p => p.Prime ∧ p % 15 = a % 15)
  have hdisj : ∀ a b : ℕ, a % 15 ≠ b % 15 → Disjoint (S a) (S b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro p hpa hpb
    simp only [S, Finset.mem_filter] at hpa hpb
    exact hab (hpa.2.2.symm.trans hpb.2.2)
  have hunion : (Finset.Icc 1 X).filter (fun p : ℕ => A0 p) =
      (((S 1 ∪ S 2) ∪ S 4) ∪ S 7) ∪ S 13 := by
    ext p
    simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    simp only [A0]
    constructor
    · rintro ⟨h1, h2, h3 | h3 | h3 | h3 | h3⟩
      · left; left; left; left; exact ⟨h1, h2, by omega⟩
      · left; left; left; right; exact ⟨h1, h2, by omega⟩
      · left; left; right; exact ⟨h1, h2, by omega⟩
      · left; right; exact ⟨h1, h2, by omega⟩
      · right; exact ⟨h1, h2, by omega⟩
    · rintro ((((⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩) <;>
        exact ⟨h1, h2, by omega⟩
  rw [hunion]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [S, Finset.mem_union, Finset.mem_filter] at hp1 hp2; omega)]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [S, Finset.mem_union, Finset.mem_filter] at hp1 hp2; omega)]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [S, Finset.mem_union, Finset.mem_filter] at hp1 hp2; omega)]
  rw [Finset.card_union_of_disjoint (hdisj 1 2 (by decide))]
  rfl

private lemma part3_unrep (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ N % 2 = 1 ∧
      ¬∃ p₁ ∈ Finset.Icc 2 N, ∃ p₂ ∈ Finset.Icc 2 N, ∃ p₃ ∈ Finset.Icc 2 N,
        A0 p₁ ∧ A0 p₂ ∧ A0 p₃ ∧ p₁ + p₂ + p₃ = N := by
  refine ⟨30 * (N₀ + 1) + 29, by omega, by omega, ?_⟩
  rintro ⟨p₁, _, p₂, _, p₃, _, h1, h2, h3, hsum⟩
  have hne := mod15_three_sum_ne_14 p₁ p₂ p₃ h1.2 h2.2 h3.2
  omega

/-- Part 3 of Shao 2014: Sharpness of the 5/8 density threshold. -/
theorem part3_sharpness :
    letI := Classical.propDecidable;
    ∃ (A₀ : ℕ → Prop),
      (∀ n : ℕ, A₀ n → n.Prime) ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ X₀ : ℕ, 2 ≤ X₀ ∧
          ∀ X : ℕ, X₀ ≤ X →
            (((5 : ℝ) / 8) - ε) *
              (((Finset.Icc 1 X).filter (fun p : ℕ => p.Prime)).card : ℝ) ≤
              (((Finset.Icc 1 X).filter (fun p : ℕ => A₀ p)).card : ℝ)) ∧
      (∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ N % 2 = 1 ∧
        ¬∃ p₁ ∈ Finset.Icc 2 N, ∃ p₂ ∈ Finset.Icc 2 N, ∃ p₃ ∈ Finset.Icc 2 N,
          A₀ p₁ ∧ A₀ p₂ ∧ A₀ p₃ ∧ p₁ + p₂ + p₃ = N) := by
  refine ⟨A0, fun _ h => h.1, ?_, part3_unrep⟩
  intro ε hε
  have htot15 : (Nat.totient 15 : ℝ) = 8 := by
    have : Nat.totient 15 = 8 := by decide
    exact_mod_cast this
  have hlim (a : ℕ) (hcop : Nat.Coprime a 15) :
      Tendsto (fun X : ℕ => (piAP 15 a X : ℝ) / (piTotal X : ℝ)) atTop (nhds ((1 : ℝ) / 8)) := by
    simpa [htot15] using tendsto_piAP_div_piTotal 15 a (by decide) hcop
  have h1 := hlim 1 (by decide)
  have h2 := hlim 2 (by decide)
  have h4 := hlim 4 (by decide)
  have h7 := hlim 7 (by decide)
  have h13 := hlim 13 (by decide)
  have hsum_lim : Tendsto (fun X : ℕ =>
      (((piAP 15 1 X + piAP 15 2 X + piAP 15 4 X + piAP 15 7 X + piAP 15 13 X : ℕ) : ℝ) /
        (piTotal X : ℝ))) atTop (nhds ((5 : ℝ) / 8)) := by
    have hs := (((h1.add h2).add h4).add h7).add h13
    have h58 : (1 : ℝ) / 8 + 1 / 8 + 1 / 8 + 1 / 8 + 1 / 8 = 5 / 8 := by norm_num
    rw [h58] at hs
    refine hs.congr fun X => ?_
    push_cast
    ring
  have hev := (Metric.tendsto_nhds.mp hsum_lim ε hε)
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max 2 X₁, le_max_left _ _, fun X hX => ?_⟩
  have hX2 : 2 ≤ X := le_trans (le_max_left _ _) hX
  have hX1 : X₁ ≤ X := le_trans (le_max_right _ _) hX
  have hdist := hX₁ X hX1
  rw [Real.dist_eq] at hdist
  have hpi_pos : (0 : ℝ) < (piTotal X : ℝ) := by
    have h2mem : 2 ∈ (Finset.Icc 1 X).filter (fun p : ℕ => p.Prime) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, hX2⟩, Nat.prime_two⟩
    exact_mod_cast Finset.card_pos.mpr ⟨2, h2mem⟩
  have hratio : (5 : ℝ) / 8 - ε ≤
      ((piAP 15 1 X + piAP 15 2 X + piAP 15 4 X + piAP 15 7 X + piAP 15 13 X : ℕ) : ℝ) /
        (piTotal X : ℝ) := by
    linarith [(abs_lt.mp hdist).1]
  have hmul := (le_div_iff₀ hpi_pos).mp hratio
  have hpi_eq : @Finset.filter ℕ (fun p : ℕ => p.Prime) (fun _ => Classical.propDecidable _) (Finset.Icc 1 X) =
      (Finset.Icc 1 X).filter (fun p : ℕ => p.Prime) := by
    ext p; simp
  have hA0_eq : (@Finset.filter ℕ (fun p : ℕ => A0 p) (fun _ => Classical.propDecidable _) (Finset.Icc 1 X)).card =
      piAP 15 1 X + piAP 15 2 X + piAP 15 4 X + piAP 15 7 X + piAP 15 13 X := by
    exact @card_A0_eq X (fun _ => Classical.propDecidable _)
  rw [hpi_eq, hA0_eq]
  exact hmul

end

end Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness
