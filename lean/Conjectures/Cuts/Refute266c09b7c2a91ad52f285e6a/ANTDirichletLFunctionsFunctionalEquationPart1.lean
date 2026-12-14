import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTAnalyticToolsComplexAnalysisPhragmenLindelof
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTAnalyticToolsGammaStirling
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTAnalyticToolsSummationAbel
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTAnalyticToolsSummationEulerMaclaurin

-- Adapted from the analytic number theory library maintained by lixiang90.
-- Apache-2.0: https://www.apache.org/licenses/LICENSE-2.0
-- Copyright (c) 2026, the original library contributors; see the accompanying source ledger.
-- Changes: local module layout and explicit expressions.

noncomputable section

open Complex MeasureTheory Filter
open AnalyticNumberTheory.AnalyticTools.Summation
open AnalyticNumberTheory.AnalyticTools.Gamma
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
open scoped Topology BigOperators Classical

namespace AnalyticNumberTheory.DirichletLFunctions

section Helpers

lemma replayedFunctionalEquationNorm_cpow_ofReal_exponent {z : ℂ} (hz : z ≠ 0) (c : ℝ) :
    ‖z ^ (c : ℂ)‖ = ‖z‖ ^ c := by
  rw [Complex.cpow_def_of_ne_zero hz, Complex.norm_exp]
  have hre : (Complex.log z * (c : ℂ)).re = (Complex.log z).re * c := by simp
  rw [hre, Complex.log_re, Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]

private lemma norm_natCast_cpow_of_pos {n : ℕ} (hn : 0 < n) (s : ℂ) :
    ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnR]

private lemma ofReal_cpow_hasDerivAt {t : ℝ} (ht : 0 < t) (w : ℂ) :
    HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ w) (w * (t : ℂ) ^ (w - 1)) t := by
  have hmem : (t : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [ht]))
  simpa [mul_comm] using (HasDerivAt.cpow_const (hasDerivAt_id (t : ℂ)) hmem).comp_ofReal

private lemma log_le_rpow_div (t : ℝ) (ht : 1 ≤ t) {η : ℝ} (hη : 0 < η) :
    Real.log t ≤ t ^ η / η := by
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have h1 : η * Real.log t = Real.log (t ^ η) := (Real.log_rpow ht_pos η).symm
  have h2 : Real.log (t ^ η) ≤ t ^ η - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht_pos η)
  rw [le_div_iff₀' hη]
  linarith

lemma replayedFunctionalEquationRpow_le_exp_of_nonneg {x B : ℝ} (hx : 1 ≤ x) (hB : 0 ≤ B) :
    x ^ B ≤ Real.exp (B * x) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  rw [Real.rpow_def_of_pos hx_pos]
  apply Real.exp_le_exp.mpr
  have hlog : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx_pos).trans (by linarith)
  linarith [mul_le_mul_of_nonneg_left hlog hB]

private lemma finset_prod_rpow (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ p ∈ s, 0 ≤ f p) (r : ℝ) :
    (∏ p ∈ s, f p) ^ r = ∏ p ∈ s, (f p) ^ r := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun p hp ↦ hf p (Finset.mem_insert_of_mem hp)),
      ih fun p hp ↦ hf p (Finset.mem_insert_of_mem hp)]

lemma replayedFunctionalEquationProd_euler_factor_norm_le (q : ℕ) (c : ℕ → ℂ) (hc : ∀ p, ‖c p‖ ≤ 1)
    {σ t : ℝ} (hσ : 0 ≤ σ) :
    ‖∏ p ∈ q.primeFactors, (1 - c p * (p : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)))‖ ≤
      (2 : ℝ) ^ q.primeFactors.card := by
  let f : ℕ → ℂ := fun p ↦ 1 - c p * (p : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))
  have hind : ∀ s : Finset ℕ, (∀ p ∈ s, ‖f p‖ ≤ 2) → ‖∏ p ∈ s, f p‖ ≤ (2 : ℝ) ^ s.card := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      exact (norm_mul_le _ _).trans
        (mul_le_mul (hs a (Finset.mem_insert_self a s))
          (ih fun p hp ↦ hs p (Finset.mem_insert_of_mem hp))
          (norm_nonneg _) (by norm_num))
  refine hind q.primeFactors fun p hp ↦ ?_
  have hp_pos := (Nat.prime_of_mem_primeFactors hp).pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
  have hp_pow : ‖(p : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖ ≤ 1 := by
    rw [norm_natCast_cpow_of_pos hp_pos]
    have hre : (-((σ : ℂ) + (t : ℂ) * I)).re = -σ := by simp
    rw [hre]
    exact Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)
  dsimp only [f]
  calc
    ‖1 - c p * (p : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖
        ≤ ‖(1 : ℂ)‖ + ‖c p * (p : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖ := norm_sub_le _ _
    _ ≤ 1 + 1 * 1 := by
        rw [norm_one, norm_mul]
        exact add_le_add le_rfl (mul_le_mul (hc p) hp_pow (norm_nonneg _) zero_le_one)
    _ = 2 := by norm_num

lemma replayedFunctionalEquationProd_two_le_rpow {η : ℝ} (hη : 0 < η) (q : ℕ) (hq : 0 < q) :
    (2 : ℝ) ^ q.primeFactors.card ≤
      (2 : ℝ) ^ (Nat.ceil ((2 : ℝ) ^ (1 / η))) * (q : ℝ) ^ η := by
  let B : ℝ := (2 : ℝ) ^ (1 / η)
  let s₁ : Finset ℕ := q.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) < B)
  let s₂ : Finset ℕ := q.primeFactors.filter (fun p : ℕ ↦ B ≤ (p : ℝ))
  have hpart : q.primeFactors = s₁ ∪ s₂ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, s₁, s₂]
    by_cases h : (p : ℝ) < B
    · simp [h]
    · simp [h, not_lt.mp h]
  have hdisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter, s₁, s₂] at h1 h2
    linarith
  have hs₁_card : s₁.card ≤ Nat.ceil B := by
    have hsub : s₁ ⊆ Finset.range (Nat.ceil B) := by
      intro p hp
      simp only [Finset.mem_filter, s₁] at hp
      simp only [Finset.mem_range]
      have hp_lt_ceil : (p : ℝ) < (Nat.ceil B : ℝ) := lt_of_lt_of_le hp.2 (Nat.le_ceil B)
      exact_mod_cast hp_lt_ceil
    exact (Finset.card_le_card hsub).trans (by simp)
  have hs₂_le : ∏ p ∈ s₂, ((2 : ℝ) / (p : ℝ) ^ η) ≤ 1 := by
    have hprod_le_one : ∀ s : Finset ℕ,
        (∀ p ∈ s, 0 ≤ (2 : ℝ) / (p : ℝ) ^ η ∧ (2 : ℝ) / (p : ℝ) ^ η ≤ 1) →
          ∏ p ∈ s, ((2 : ℝ) / (p : ℝ) ^ η) ≤ 1 := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have h1 := hs a (Finset.mem_insert_self a s)
        have h2 := ih fun p hp ↦ hs p (Finset.mem_insert_of_mem hp)
        nlinarith
    refine hprod_le_one s₂ fun p hp ↦ ?_
    simp only [Finset.mem_filter, s₂] at hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp.1
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
    have hp_rpow_pos : 0 < (p : ℝ) ^ η := Real.rpow_pos_of_pos hp_pos η
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hp_rpow_pos]
    calc
      (2 : ℝ) = ((2 : ℝ) ^ (1 / η)) ^ η := by
        rw [← Real.rpow_mul two_pos.le, one_div_mul_cancel hη.ne', Real.rpow_one]
      _ ≤ (p : ℝ) ^ η := Real.rpow_le_rpow (by positivity) hp.2 hη.le
  have hs₁_le : ∏ p ∈ s₁, ((2 : ℝ) / (p : ℝ) ^ η) ≤ (2 : ℝ) ^ (Nat.ceil B) := by
    calc
      ∏ p ∈ s₁, ((2 : ℝ) / (p : ℝ) ^ η) ≤ ∏ _p ∈ s₁, (2 : ℝ) := by
        have hle_prod : ∀ s : Finset ℕ, (∀ p ∈ s, 0 ≤ (2 : ℝ) / (p : ℝ) ^ η ∧
            (2 : ℝ) / (p : ℝ) ^ η ≤ 2) →
            ∏ p ∈ s, ((2 : ℝ) / (p : ℝ) ^ η) ≤ ∏ _p ∈ s, (2 : ℝ) := by
          intro s hs
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            have h1 := hs a (Finset.mem_insert_self a s)
            have h2 := ih fun p hp ↦ hs p (Finset.mem_insert_of_mem hp)
            exact mul_le_mul h1.2 h2
              (Finset.prod_nonneg fun p hp ↦ (hs p (Finset.mem_insert_of_mem hp)).1)
              (by norm_num)
        refine hle_prod s₁ fun p hp ↦ ?_
        simp only [Finset.mem_filter, s₁] at hp
        have hp_prime := Nat.prime_of_mem_primeFactors hp.1
        have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp_prime.one_lt.le
        have hrpow1 : (1 : ℝ) ≤ (p : ℝ) ^ η := Real.one_le_rpow hp1 hη.le
        exact ⟨by positivity, div_le_self (by norm_num) hrpow1⟩
      _ = (2 : ℝ) ^ s₁.card := by simp
      _ ≤ (2 : ℝ) ^ Nat.ceil B := pow_le_pow_right₀ (by norm_num) hs₁_card
  have hprod_p : (∏ p ∈ q.primeFactors, (p : ℝ)) ^ η ≤ (q : ℝ) ^ η := by
    have hnat : ∏ p ∈ q.primeFactors, p ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
    have hreal : ∏ p ∈ q.primeFactors, (p : ℝ) ≤ (q : ℝ) := by
      rw [← Nat.cast_prod]
      exact_mod_cast hnat
    exact Real.rpow_le_rpow (Finset.prod_nonneg fun p _ ↦ Nat.cast_nonneg p) hreal hη.le
  have hratio : ∏ p ∈ q.primeFactors, ((2 : ℝ) / (p : ℝ) ^ η) ≤ (2 : ℝ) ^ Nat.ceil B := by
    rw [hpart, Finset.prod_union hdisj]
    calc
      (∏ p ∈ s₁, ((2 : ℝ) / (p : ℝ) ^ η)) * (∏ p ∈ s₂, ((2 : ℝ) / (p : ℝ) ^ η))
          ≤ (2 : ℝ) ^ Nat.ceil B * 1 :=
            mul_le_mul hs₁_le hs₂_le (Finset.prod_nonneg fun p _ ↦ by positivity) (by positivity)
      _ = (2 : ℝ) ^ Nat.ceil B := mul_one _
  have hfactor : (2 : ℝ) ^ q.primeFactors.card =
      (∏ p ∈ q.primeFactors, ((2 : ℝ) / (p : ℝ) ^ η)) * (∏ p ∈ q.primeFactors, (p : ℝ)) ^ η := by
    rw [finset_prod_rpow q.primeFactors (fun p ↦ (p : ℝ)) (fun p _ ↦ Nat.cast_nonneg p) η,
      ← Finset.prod_mul_distrib]
    calc
      (2 : ℝ) ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, (2 : ℝ) := by simp
      _ = ∏ p ∈ q.primeFactors, ((2 : ℝ) / (p : ℝ) ^ η * (p : ℝ) ^ η) := by
          refine Finset.prod_congr rfl fun p hp ↦ ?_
          have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
          have hp_rpow : (p : ℝ) ^ η ≠ 0 := (Real.rpow_pos_of_pos hp_pos η).ne'
          field_simp [hp_rpow]
  rw [hfactor]
  exact mul_le_mul hratio hprod_p (Real.rpow_nonneg (Finset.prod_nonneg fun p _ ↦ Nat.cast_nonneg p) _)
    (by positivity)

private lemma sum_Ico_succ_sub_eq {E : Type*} [AddCommGroup E] (f : ℕ → E) {M N : ℕ}
    (hMN : M ≤ N) :
    ∑ k ∈ Finset.Ico M N, (f (k + 1) - f k) = f N - f M := by
  induction N, hMN using Nat.le_induction with
  | base => simp
  | succ K hMK ih =>
    rw [Finset.sum_Ico_succ_top hMK, ih]
    abel

private lemma ae_ne_real (a : ℝ) : ∀ᵐ t ∂volume, t ≠ a := by
  rw [ae_iff]
  simp

private lemma sum_intervalIntegrable_adjacent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    ∀ N : ℕ, 1 ≤ N →
      (∀ n ∈ Finset.Ico 1 N, IntervalIntegrable g volume (n : ℝ) ((n + 1 : ℕ) : ℝ)) →
        ∑ n ∈ Finset.Ico 1 N, ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), g t =
          ∫ t in (1 : ℝ)..(N : ℝ), g t := by
  intro N hN hg
  have hint := intervalIntegral.sum_integral_adjacent_intervals
    (μ := volume) (a := fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)) (f := g) (n := N - 1)
  have heq_sum : ∑ k ∈ Finset.range (N - 1),
      ∫ t in ((k + 1 : ℕ) : ℝ)..(((k + 1) + 1 : ℕ) : ℝ), g t =
      ∑ n ∈ Finset.Ico 1 N, ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), g t := by
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Ico]; omega
    · intro k₁ _ k₂ _ h; omega
    · intro n hn; simp only [Finset.mem_Ico] at hn
      refine ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _; rfl
  rw [← heq_sum]
  have hint' := hint fun k hk ↦
    hg (k + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  simpa [Nat.sub_add_cancel hN] using hint'

private lemma sum_Icc_one_rpow_neg_le_one_add_inv {σ : ℝ} (hσ : 0 < σ) :
    ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(1 + σ)) ≤ 1 + 1 / σ := by
  intro N
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp; positivity
  · have hsum_le : ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(1 + σ)) ≤
        1 + ∫ t in (1 : ℝ)..(N : ℝ), t ^ (-(1 + σ)) := by
      have hsplit : Finset.Icc 1 N = insert 1 (Finset.Ioc 1 N) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
      rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
      gcongr
      have hstep : ∑ n ∈ Finset.Ioc 1 N, (n : ℝ) ^ (-(1 + σ)) ≤
          ∑ n ∈ Finset.Ico 1 N, ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ (-(1 + σ)) := by
        have hbij : ∑ n ∈ Finset.Ioc 1 N, (n : ℝ) ^ (-(1 + σ)) =
            ∑ n ∈ Finset.Ico 1 N, ((n + 1 : ℕ) : ℝ) ^ (-(1 + σ)) := by
          refine Finset.sum_bij (fun n _ ↦ n - 1) ?_ ?_ ?_ ?_
          · intro n hn; simp only [Finset.mem_Ioc] at hn; simp only [Finset.mem_Ico]; omega
          · intro n₁ hn₁ n₂ hn₂ h; simp only [Finset.mem_Ioc] at hn₁ hn₂; omega
          · intro k hk; simp only [Finset.mem_Ico] at hk
            refine ⟨k + 1, by simp only [Finset.mem_Ioc]; omega, by omega⟩
          · intro n hn; simp only [Finset.mem_Ioc] at hn; congr 2; omega
        rw [hbij]
        refine Finset.sum_le_sum fun n hn ↦ ?_
        simp only [Finset.mem_Ico] at hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn.1
        have hle : (n : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.le_succ n
        have hconst : ((n + 1 : ℕ) : ℝ) ^ (-(1 + σ)) =
            ∫ _t in (n : ℝ)..((n + 1 : ℕ) : ℝ), ((n + 1 : ℕ) : ℝ) ^ (-(1 + σ)) := by
          rw [intervalIntegral.integral_const, Nat.cast_add, Nat.cast_one, add_sub_cancel_left,
            smul_eq_mul, one_mul]
        rw [hconst]
        refine intervalIntegral.integral_mono_on hle intervalIntegrable_const ?_ fun t ht ↦ ?_
        · exact ContinuousOn.intervalIntegrable (fun t ht ↦ by
            refine (Real.continuousAt_rpow_const t (-(1 + σ)) (Or.inl ?_)).continuousWithinAt
            rw [Set.uIcc_of_le hle] at ht
            linarith [ht.1])
        · exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hn_pos ht.1) ht.2 (by linarith)
      have hcomb := sum_intervalIntegrable_adjacent (fun t : ℝ ↦ t ^ (-(1 + σ))) N hN fun n hn ↦ by
        simp only [Finset.mem_Ico] at hn
        have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
        refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
        rw [Set.uIcc_of_le hle] at ht
        refine (Real.continuousAt_rpow_const t (-(1 + σ)) (Or.inl ?_)).continuousWithinAt
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn.1
        linarith [ht.1]
      exact hstep.trans hcomb.le
    have hint_val : ∫ t in (1 : ℝ)..(N : ℝ), t ^ (-(1 + σ)) ≤ 1 / σ := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hint := integral_rpow (a := (1 : ℝ)) (b := (N : ℝ)) (r := -(1 + σ))
        (Or.inr ⟨by linarith, fun hx ↦ by rw [Set.uIcc_of_le hN1] at hx; linarith [hx.1]⟩)
      rw [hint, show -(1 + σ) + 1 = -σ by ring, Real.one_rpow]
      have hN_nonneg : 0 ≤ (N : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg N) (-σ)
      rw [show ((N : ℝ) ^ (-σ) - 1) / (-σ) = (1 - (N : ℝ) ^ (-σ)) / σ by ring]
      exact div_le_div_of_nonneg_right (by linarith) hσ.le
    linarith

lemma replayedFunctionalEquationNorm_LSeries_le_one_add_inv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 1 + 1 / (s.re - 1) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have hsumm : LSeriesSummable (fun n : ℕ ↦ χ n) s :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have hnorm_summ : Summable (fun n : ℕ ↦ ‖LSeries.term (fun k ↦ χ k) s n‖) := hsumm.norm
  have hle_tsum : ‖LSeries (fun n ↦ χ n) s‖ ≤ ∑' n : ℕ, ‖LSeries.term (fun k ↦ χ k) s n‖ :=
    norm_tsum_le_tsum_norm hnorm_summ
  have hσ_pos : 0 < s.re - 1 := sub_pos.mpr hs
  have hbound : ∑' n : ℕ, ‖LSeries.term (fun k ↦ χ k) s n‖ ≤ 1 + 1 / (s.re - 1) := by
    have hterm : ∀ n : ℕ, ‖LSeries.term (fun k ↦ χ k) s n‖ ≤
        if n = 0 then 0 else (n : ℝ) ^ (-s.re) := by
      intro n
      by_cases hn : n = 0
      · simp [hn, LSeries.term]
      · simp only [hn, ite_false, LSeries.term_of_ne_zero hn]
        rw [norm_div, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
          Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
        exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)
    have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), ‖LSeries.term (fun k ↦ χ k) s n‖ ≤
        1 + 1 / (s.re - 1) := by
      intro N
      calc
        ∑ n ∈ Finset.range (N + 1), ‖LSeries.term (fun k ↦ χ k) s n‖
            ≤ ∑ n ∈ Finset.range (N + 1), (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-s.re)) :=
              Finset.sum_le_sum fun n _ ↦ hterm n
        _ = ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-s.re) := by
              rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N + 1)]
              simp only [ite_true, zero_add]
              have hico : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := by
                ext n; simp [Finset.mem_Ico, Finset.mem_Icc]
              rw [hico]
              refine Finset.sum_congr rfl fun n hn ↦ ?_
              have hnz : n ≠ 0 := by simp only [Finset.mem_Icc] at hn; omega
              simp [hnz]
        _ = ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(1 + (s.re - 1))) := by
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              ring_nf
        _ ≤ 1 + 1 / (s.re - 1) := sum_Icc_one_rpow_neg_le_one_add_inv hσ_pos N
    refine Real.tsum_le_of_sum_range_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    cases k with
    | zero => simp; positivity
    | succ N => exact hpart N
  exact hle_tsum.trans hbound

lemma replayedFunctionalEquationNorm_riemannZeta_le_one_add_inv {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s‖ ≤ 1 + 1 / (s.re - 1) := by
  have h := replayedFunctionalEquationNorm_LSeries_le_one_add_inv (1 : DirichletCharacter ℂ 1) hs
  rwa [DirichletCharacter.LFunction_modOne_eq] at h

private lemma integral_Ioi_bounded_log_cpow_differentiableOn
    {V : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M) (hV_bound : ∀ t : ℝ, ‖V t‖ ≤ M)
    (hV_meas : Measurable V) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ ∫ t in Set.Ioi (1 : ℝ), V t * (t : ℂ) ^ (-z - 2))
      {z : ℂ | -1 < z.re} := by
  let F : ℂ → ℝ → ℂ := fun z t ↦ V t * (t : ℂ) ^ (-z - 2)
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) (volume.restrict (Set.Ioi (1 : ℝ))) := by
    intro z
    have hpow : Measurable (fun t : ℝ ↦ (t : ℂ) ^ (-z - 2)) :=
      Complex.continuous_ofReal.measurable.pow_const (-z - 2)
    exact (hV_meas.mul hpow).aestronglyMeasurable
  have hF_int : ∀ z : ℂ, -1 < z.re → IntegrableOn (F z) (Set.Ioi (1 : ℝ)) := by
    intro z hz
    have hint_bound : IntegrableOn (fun t : ℝ ↦ M * t ^ (-z.re - 2)) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (a := -z.re - 2) (by linarith) zero_lt_one).const_mul M
    refine hint_bound.mono' (hF_meas z) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre : (-z - 2).re = -z.re - 2 := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_right (hV_bound t) (Real.rpow_nonneg ht0.le _)
  intro z₀ hz₀
  have hz₀' : -1 < z₀.re := hz₀
  let r := (z₀.re + 1) / 2
  have hr : 0 < r := half_pos (by linarith)
  have hball_mem : Metric.ball z₀ r ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hr
  let σ₀ := z₀.re - r
  have hσ₀ : -1 < σ₀ := by dsimp only [σ₀, r]; linarith
  let F' : ℂ → ℝ → ℂ := fun z t ↦ V t * (-(Complex.log (t : ℂ)) * (t : ℂ) ^ (-z - 2))
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Set.Ioi (1 : ℝ))) := by
    have hlog : Measurable (fun t : ℝ ↦ -Complex.log (t : ℂ)) :=
      (Complex.measurable_log.comp Complex.continuous_ofReal.measurable).neg
    have hpow : Measurable (fun t : ℝ ↦ (t : ℂ) ^ (-z₀ - 2)) :=
      Complex.continuous_ofReal.measurable.pow_const (-z₀ - 2)
    exact (hV_meas.mul (hlog.mul hpow)).aestronglyMeasurable
  let η := (σ₀ + 1) / 2
  have hη : 0 < η := half_pos (by linarith)
  let bound : ℝ → ℝ := fun t ↦ M / η * t ^ (-σ₀ + η - 2)
  have hbound_int : IntegrableOn bound (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (a := -σ₀ + η - 2) (by dsimp only [η]; linarith)
      zero_lt_one).const_mul _
  have hF_meas_nhds : ∀ᶠ z in 𝓝 z₀,
      AEStronglyMeasurable (F z) (volume.restrict (Set.Ioi (1 : ℝ))) :=
    Filter.Eventually.of_forall hF_meas
  have hbound_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioi (1 : ℝ))),
      ∀ z ∈ Metric.ball z₀ r, ‖F' z t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    have ht1 : (1 : ℝ) < t := ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht1
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht1.le
    have hzr : σ₀ ≤ z.re := by
      have hd : ‖z - z₀‖ < r := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hz
      have hre_diff : |z.re - z₀.re| ≤ ‖z - z₀‖ := Complex.abs_re_le_norm (z - z₀)
      dsimp only [σ₀]
      linarith [(abs_le.mp (hre_diff.trans hd.le)).1]
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, norm_neg, ← Complex.ofReal_log ht0.le, Complex.norm_real,
      Real.norm_of_nonneg hlog_nn, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre : (-z - 2).re = -z.re - 2 := by simp
    rw [hre]
    have hrpow_le : t ^ (-z.re - 2) ≤ t ^ (-σ₀ - 2) :=
      Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
    have hlog_le : Real.log t ≤ t ^ η / η := log_le_rpow_div t ht1.le hη
    calc
      ‖V t‖ * (Real.log t * t ^ (-z.re - 2))
          ≤ M * ((t ^ η / η) * t ^ (-σ₀ - 2)) :=
            mul_le_mul (hV_bound t)
              (mul_le_mul hlog_le hrpow_le (by positivity) (by positivity))
              (by positivity) hM
      _ = M / η * (t ^ η * t ^ (-σ₀ - 2)) := by ring
      _ = M / η * t ^ (-σ₀ + η - 2) := by
            rw [← Real.rpow_add ht0]
            ring_nf
  have hdiff_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioi (1 : ℝ))),
      ∀ z ∈ Metric.ball z₀ r, HasDerivAt (F · t) (F' z t) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z _
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    have hinner_d : HasDerivAt (fun w : ℂ ↦ -w - 2) (-1) z :=
      ((hasDerivAt_id z).neg).sub_const 2
    have hcpow := HasDerivAt.const_cpow (c := (t : ℂ)) hinner_d (Or.inl htc)
    convert hcpow.const_mul (V t) using 1
    dsimp only [F']
    ring
  have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℂ) (μ := volume.restrict (Set.Ioi (1 : ℝ)))
    hball_mem hF_meas_nhds (hF_int z₀ hz₀') hF'_meas hbound_ae hbound_int hdiff_ae).2
  exact hderiv_int.differentiableAt.differentiableWithinAt

end Helpers

section ContinuationAndEulerMaclaurin

theorem differentiableAt_LFunction {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (s : ℂ) (hs : s ≠ 1 ∨ χ ≠ 1) :
    DifferentiableAt ℂ (DirichletCharacter.LFunction χ) s :=
  DirichletCharacter.differentiableAt_LFunction χ s hs

theorem differentiable_LFunction_of_ne_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
  DirichletCharacter.differentiable_LFunction hχ

theorem LFunction_eq_LSeries_of_one_lt_re {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    DirichletCharacter.LFunction χ s = LSeries (fun n ↦ χ n) s :=
  DirichletCharacter.LFunction_eq_LSeries χ hs

theorem LFunction_changeLevel_eq {d q : ℕ} [NeZero d] [NeZero q] (hdq : d ∣ q)
    (χ : DirichletCharacter ℂ d) {s : ℂ} (h : χ ≠ 1 ∨ s ≠ 1) :
    DirichletCharacter.LFunction (DirichletCharacter.changeLevel hdq χ) s =
      DirichletCharacter.LFunction χ s * ∏ p ∈ q.primeFactors, (1 - χ p * (p : ℂ) ^ (-s)) :=
  DirichletCharacter.LFunction_changeLevel hdq χ h

theorem LFunction_one_eq_mul_riemannZeta {q : ℕ} [NeZero q] {s : ℂ} (hs : s ≠ 1) :
    DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s =
      (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))) * riemannZeta s :=
  DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs

private theorem sum_Ioc_period_eq_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (M : ℕ) :
    ∑ n ∈ Finset.Ioc M (M + q), χ n = 0 := by
  have hshift : ∑ n ∈ Finset.Ioc M (M + q), χ n = ∑ a ∈ Finset.range q, χ (M + 1 + a : ℕ) := by
    refine Finset.sum_bij (fun n _ ↦ n - (M + 1)) ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_Ioc] at hn; simp only [Finset.mem_range]; omega
    · intro n₁ hn₁ n₂ hn₂ h; simp only [Finset.mem_Ioc] at hn₁ hn₂; omega
    · intro a ha; simp only [Finset.mem_range] at ha
      refine ⟨M + 1 + a, by simp only [Finset.mem_Ioc]; omega, by omega⟩
    · intro n hn; simp only [Finset.mem_Ioc] at hn; congr 2; omega
  rw [hshift]
  have hz : ∑ a ∈ Finset.range q, χ (M + 1 + a : ℕ) =
      ∑ a : ZMod q, χ (((M + 1 : ℕ) : ZMod q) + a) := by
    symm
    have hbij : ∑ a : ZMod q, χ (((M + 1 : ℕ) : ZMod q) + a) =
        ∑ a ∈ Finset.range q, χ (((M + 1 : ℕ) : ZMod q) + (a : ZMod q)) := by
      refine Finset.sum_bij (fun a _ ↦ a.val) ?_ ?_ ?_ ?_
      · intro a _; exact Finset.mem_range.mpr (ZMod.val_lt a)
      · intro a₁ _ a₂ _ h; exact ZMod.val_injective q h
      · intro b hb
        exact ⟨(b : ZMod q), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)⟩
      · intro a _; simp
    rw [hbij]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    push_cast
    rfl
  rw [hz]
  exact (Equiv.sum_comp (Equiv.addLeft ((M + 1 : ℕ) : ZMod q)) χ).trans
    (χ.sum_eq_zero_of_ne_one hχ)

def replayedFunctionalEquationPartialCharSum {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 n, χ k

private lemma partialCharSum_add_period {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (n : ℕ) :
    replayedFunctionalEquationPartialCharSum χ (n + q) = replayedFunctionalEquationPartialCharSum χ n := by
  have hsplit : Finset.Icc 1 (n + q) = Finset.Icc 1 n ∪ Finset.Ioc n (n + q) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 n) (Finset.Ioc n (n + q)) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  rw [replayedFunctionalEquationPartialCharSum, hsplit, Finset.sum_union hdisj, sum_Ioc_period_eq_zero hχ n, add_zero]
  rfl

private lemma partialCharSum_mod_period {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (n : ℕ) :
    replayedFunctionalEquationPartialCharSum χ n = replayedFunctionalEquationPartialCharSum χ (n % q) := by
  have hdiv : ∀ k : ℕ, replayedFunctionalEquationPartialCharSum χ (n % q + q * k) = replayedFunctionalEquationPartialCharSum χ (n % q) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← add_assoc, partialCharSum_add_period hχ, ih]
  have hn : n = n % q + q * (n / q) := (Nat.mod_add_div n q).symm
  conv_lhs => rw [hn]
  exact hdiv (n / q)

lemma replayedFunctionalEquationNorm_partialCharSum_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (n : ℕ) :
    ‖replayedFunctionalEquationPartialCharSum χ n‖ ≤ q := by
  rw [partialCharSum_mod_period hχ n, replayedFunctionalEquationPartialCharSum]
  have hle_q : n % q ≤ q := (Nat.mod_lt n (NeZero.pos q)).le
  calc
    ‖∑ k ∈ Finset.Icc 1 (n % q), χ k‖
        ≤ ∑ k ∈ Finset.Icc 1 (n % q), ‖χ k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.Icc 1 (n % q), (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ χ.norm_le_one _
    _ = ((n % q : ℕ) : ℝ) := by simp [Nat.card_Icc]
    _ ≤ (q : ℝ) := Nat.cast_le.mpr hle_q

theorem norm_sum_Icc_char_le_modulus {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (n : ℕ) : ‖∑ m ∈ Finset.Icc 1 n, χ m‖ ≤ q :=
  replayedFunctionalEquationNorm_partialCharSum_le hχ n

lemma replayedFunctionalEquationNorm_partialCharSum_le_real {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖replayedFunctionalEquationPartialCharSum χ ⌊t⌋₊‖ ≤ t := by
  calc
    ‖replayedFunctionalEquationPartialCharSum χ ⌊t⌋₊‖ ≤ ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ‖χ k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ χ.norm_le_one _
    _ = (⌊t⌋₊ : ℝ) := by simp [Nat.card_Icc]
    _ ≤ t := Nat.floor_le ht

theorem LFunction_eq_mul_integral_of_zero_lt_re {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunction χ s =
      s * ∫ t in Set.Ioi (1 : ℝ), (replayedFunctionalEquationPartialCharSum χ ⌊t⌋₊) * (t : ℂ) ^ (-s - 1) := by
  let S : ℝ → ℂ := fun t ↦ replayedFunctionalEquationPartialCharSum χ ⌊t⌋₊
  let F : ℂ → ℝ → ℂ := fun z t ↦ S t * (t : ℂ) ^ (-z - 1)
  have hS_meas : Measurable S :=
    (measurable_from_top (f := fun n : ℕ ↦ replayedFunctionalEquationPartialCharSum χ n)).comp Nat.measurable_floor
  have hS_bound : ∀ t : ℝ, ‖S t‖ ≤ (q : ℝ) := fun t ↦ replayedFunctionalEquationNorm_partialCharSum_le hχ ⌊t⌋₊
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) (volume.restrict (Set.Ioi (1 : ℝ))) := by
    intro z
    have hpow : Measurable (fun t : ℝ ↦ (t : ℂ) ^ (-z - 1)) :=
      Complex.continuous_ofReal.measurable.pow_const (-z - 1)
    exact (hS_meas.mul hpow).aestronglyMeasurable
  have hF_int : ∀ z : ℂ, 0 < z.re → IntegrableOn (F z) (Set.Ioi (1 : ℝ)) := by
    intro z hz
    have hint_bound : IntegrableOn (fun t : ℝ ↦ (q : ℝ) * t ^ (-z.re - 1)) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (a := -z.re - 1) (by linarith) zero_lt_one).const_mul (q : ℝ)
    refine hint_bound.mono' (hF_meas z) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre : (-z - 1).re = -z.re - 1 := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_right (hS_bound t) (Real.rpow_nonneg ht0.le _)
  let I : ℂ → ℂ := fun z ↦ z * ∫ t in Set.Ioi (1 : ℝ), F z t
  have hI_diff : DifferentiableOn ℂ I {z : ℂ | 0 < z.re} := by
    intro z₀ hz₀
    have hz₀' : 0 < z₀.re := hz₀
    let r := z₀.re / 2
    have hr : 0 < r := half_pos hz₀'
    have hball_mem : Metric.ball z₀ r ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hr
    let F' : ℂ → ℝ → ℂ := fun z t ↦ S t * (-(Complex.log (t : ℂ)) * (t : ℂ) ^ (-z - 1))
    have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Set.Ioi (1 : ℝ))) := by
      have hlog : Measurable (fun t : ℝ ↦ -Complex.log (t : ℂ)) :=
        (Complex.measurable_log.comp Complex.continuous_ofReal.measurable).neg
      have hpow : Measurable (fun t : ℝ ↦ (t : ℂ) ^ (-z₀ - 1)) :=
        Complex.continuous_ofReal.measurable.pow_const (-z₀ - 1)
      exact (hS_meas.mul (hlog.mul hpow)).aestronglyMeasurable
    let η := r / 2
    have hη : 0 < η := half_pos hr
    let bound : ℝ → ℝ := fun t ↦ (q : ℝ) / η * t ^ (-r + η - 1)
    have hbound_int : IntegrableOn bound (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (a := -r + η - 1) (by dsimp only [η]; linarith)
        zero_lt_one).const_mul _
    have hF_meas_nhds : ∀ᶠ z in 𝓝 z₀,
        AEStronglyMeasurable (F z) (volume.restrict (Set.Ioi (1 : ℝ))) :=
      Filter.Eventually.of_forall hF_meas
    have hbound_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioi (1 : ℝ))),
        ∀ z ∈ Metric.ball z₀ r, ‖F' z t‖ ≤ bound t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
      have ht1 : (1 : ℝ) < t := ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht1
      have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht1.le
      have hzr : r ≤ z.re := by
        have hd : ‖z - z₀‖ < r := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hz
        have hre_diff : |z.re - z₀.re| ≤ ‖z - z₀‖ := Complex.abs_re_le_norm (z - z₀)
        dsimp only [r] at *
        linarith [(abs_le.mp (hre_diff.trans hd.le)).1]
      dsimp only [F', bound]
      rw [norm_mul, norm_mul, norm_neg, ← Complex.ofReal_log ht0.le, Complex.norm_real,
        Real.norm_of_nonneg hlog_nn, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      have hre : (-z - 1).re = -z.re - 1 := by simp
      rw [hre]
      have hrpow_le : t ^ (-z.re - 1) ≤ t ^ (-r - 1) :=
        Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
      have hlog_le : Real.log t ≤ t ^ η / η := log_le_rpow_div t ht1.le hη
      calc
        ‖S t‖ * (Real.log t * t ^ (-z.re - 1))
            ≤ (q : ℝ) * ((t ^ η / η) * t ^ (-r - 1)) :=
              mul_le_mul (hS_bound t)
                (mul_le_mul hlog_le hrpow_le (by positivity) (by positivity))
                (by positivity) (by positivity)
        _ = (q : ℝ) / η * (t ^ η * t ^ (-r - 1)) := by ring
        _ = (q : ℝ) / η * t ^ (-r + η - 1) := by
              rw [← Real.rpow_add ht0]
              ring_nf
    have hdiff_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioi (1 : ℝ))),
        ∀ z ∈ Metric.ball z₀ r, HasDerivAt (F · t) (F' z t) z := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z _
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
      have hinner_d : HasDerivAt (fun w : ℂ ↦ -w - 1) (-1) z :=
        ((hasDerivAt_id z).neg).sub_const 1
      have hcpow := HasDerivAt.const_cpow (c := (t : ℂ)) hinner_d (Or.inl htc)
      convert hcpow.const_mul (S t) using 1
      dsimp only [F']
      ring
    have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (𝕜 := ℂ) (μ := volume.restrict (Set.Ioi (1 : ℝ)))
      hball_mem hF_meas_nhds (hF_int z₀ hz₀') hF'_meas hbound_ae hbound_int hdiff_ae).2
    exact ((hasDerivAt_id z₀).mul hderiv_int).differentiableAt.differentiableWithinAt
  have heq_on_right : ∀ z : ℂ, 1 < z.re → DirichletCharacter.LFunction χ z = I z := by
    intro z hz
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz]
    have hsumm : LSeriesSummable (fun k ↦ χ k) z :=
      DirichletCharacter.LSeriesSummable_of_one_lt_re χ hz
    have htend_series : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, χ k * (k : ℂ) ^ (-z))
        atTop (𝓝 (LSeries (fun k ↦ χ k) z)) := by
      have ht := hsumm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      refine ht.congr fun N ↦ ?_
      rw [Function.comp_apply, Finset.range_eq_Ico,
        Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N + 1), LSeries.term_zero, zero_add]
      have hico : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := by
        ext k; simp [Finset.mem_Ico, Finset.mem_Icc]
      rw [hico]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hknz : k ≠ 0 := by simp only [Finset.mem_Icc] at hk; omega
      rw [LSeries.term_of_ne_zero hknz, div_eq_mul_inv, Complex.cpow_neg]
    have hsum_abel : ∀ N : ℕ, 1 ≤ N →
        ∑ k ∈ Finset.Icc 1 N, χ k * (k : ℂ) ^ (-z) =
          replayedFunctionalEquationPartialCharSum χ N * (N : ℂ) ^ (-z) +
            z * ∫ t in (1 : ℝ)..(N : ℝ), S t * (t : ℂ) ^ (-z - 1) := by
      intro N hN
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have hab := abel_summation_Icc_one_hasDerivAt (fun k ↦ χ k)
        (f := fun t : ℝ ↦ (t : ℂ) ^ (-z))
        (f' := fun t : ℝ ↦ -z * (t : ℂ) ^ (-z - 1)) hN1
        (fun t ht ↦ ofReal_cpow_hasDerivAt (lt_of_lt_of_le zero_lt_one ht.1) (-z))
        (ContinuousOn.mul continuousOn_const
          (Complex.continuous_ofReal.continuousOn.cpow_const fun t ht ↦
            Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith [ht.1]))))
      have hfloor : (⌊(N : ℝ)⌋₊) = N := Nat.floor_natCast N
      rw [hfloor] at hab
      simp only [Complex.ofReal_natCast] at hab
      rw [hab, sub_eq_add_neg, ← intervalIntegral.integral_neg]
      congr 1
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      change -(replayedFunctionalEquationPartialCharSum χ ⌊t⌋₊ * (-z * (t : ℂ) ^ (-z - 1))) =
        z * (S t * (t : ℂ) ^ (-z - 1))
      dsimp only [S]
      ring
    have htend_rhs : Tendsto
        (fun N : ℕ ↦ replayedFunctionalEquationPartialCharSum χ N * (N : ℂ) ^ (-z) +
          z * ∫ t in (1 : ℝ)..(N : ℝ), S t * (t : ℂ) ^ (-z - 1))
        atTop (𝓝 (I z)) := by
      have hz_pos : 0 < z.re := by linarith
      have hbd_tend : Tendsto (fun N : ℕ ↦ replayedFunctionalEquationPartialCharSum χ N * (N : ℂ) ^ (-z))
          atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (g := fun N : ℕ ↦ (q : ℝ) * (N : ℝ) ^ (-z.re))
          (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_
        · rw [norm_mul]
          by_cases hN0 : N = 0
          · subst hN0; simp [replayedFunctionalEquationPartialCharSum]; positivity
          · rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hN0)]
            simp only [neg_re]
            exact mul_le_mul_of_nonneg_right (replayedFunctionalEquationNorm_partialCharSum_le hχ N) (by positivity)
        · have hr : Tendsto (fun N : ℕ ↦ (q : ℝ) * (N : ℝ) ^ (-z.re)) atTop (𝓝 ((q : ℝ) * 0)) :=
            tendsto_const_nhds.mul
              ((tendsto_rpow_neg_atTop hz_pos).comp tendsto_natCast_atTop_atTop)
          simpa using hr
      have hint_tend : Tendsto (fun N : ℕ ↦ z * ∫ t in (1 : ℝ)..(N : ℝ), S t * (t : ℂ) ^ (-z - 1))
          atTop (𝓝 (I z)) :=
        tendsto_const_nhds.mul
          (intervalIntegral_tendsto_integral_Ioi 1 (hF_int z hz_pos) tendsto_natCast_atTop_atTop)
      simpa using hbd_tend.add hint_tend
    have htend_abel : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, χ k * (k : ℂ) ^ (-z))
        atTop (𝓝 (I z)) := by
      refine htend_rhs.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact (hsum_abel N hN).symm
    exact tendsto_nhds_unique htend_series htend_abel
  have hopen : IsOpen {z : ℂ | 0 < z.re} := (isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ))).preimage Complex.continuous_re
  have hconn : IsPreconnected {z : ℂ | 0 < z.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have hL_an : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) {z : ℂ | 0 < z.re} :=
    (differentiable_LFunction_of_ne_one hχ).differentiableOn.analyticOnNhd hopen
  have hI_an : AnalyticOnNhd ℂ I {z : ℂ | 0 < z.re} := hI_diff.analyticOnNhd hopen
  have hev : DirichletCharacter.LFunction χ =ᶠ[𝓝 (2 : ℂ)] I := by
    have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      ((isOpen_Ioi : IsOpen (Set.Ioi (1 : ℝ))).preimage Complex.continuous_re).mem_nhds
        (by norm_num)
    exact Filter.eventually_of_mem hmem heq_on_right
  exact hL_an.eqOn_of_preconnected_of_eventuallyEq hI_an hconn (by norm_num) hev hs

private theorem LFunction_eq_second_order_integral {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    ∃ (cχ : ℂ) (V : ℝ → ℂ),
      ‖cχ‖ ≤ (q : ℝ) ∧
      (∀ t : ℝ, ‖V t‖ ≤ 4 * (q : ℝ) ^ 2) ∧
      ∀ {s : ℂ}, -1 < s.re →
        DirichletCharacter.LFunction χ s =
          cχ + s * (s + 1) * ∫ t in Set.Ioi (1 : ℝ), V t * (t : ℂ) ^ (-s - 2) := by
  let cχ : ℂ := (∑ j ∈ Finset.range q, replayedFunctionalEquationPartialCharSum χ j) / (q : ℂ)
  let T₀ : ℕ → ℂ := fun n ↦ replayedFunctionalEquationPartialCharSum χ n - cχ
  let V : ℝ → ℂ := fun t ↦
    (∑ j ∈ Finset.Ico 1 ⌊t⌋₊, T₀ j) + ((Int.fract t : ℝ) : ℂ) * T₀ ⌊t⌋₊
  have hcχ_norm : ‖cχ‖ ≤ (q : ℝ) := by
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
    dsimp only [cχ]
    rw [norm_div, Complex.norm_natCast]
    refine div_le_of_le_mul₀ hq_pos.le (by positivity) ?_
    calc
      ‖∑ j ∈ Finset.range q, replayedFunctionalEquationPartialCharSum χ j‖
          ≤ ∑ j ∈ Finset.range q, ‖replayedFunctionalEquationPartialCharSum χ j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range q, (q : ℝ) := Finset.sum_le_sum fun j _ ↦ replayedFunctionalEquationNorm_partialCharSum_le hχ j
      _ = (q : ℝ) * (q : ℝ) := by simp
  have hT₀_norm : ∀ n : ℕ, ‖T₀ n‖ ≤ 2 * (q : ℝ) := by
    intro n
    calc
      ‖replayedFunctionalEquationPartialCharSum χ n - cχ‖ ≤ ‖replayedFunctionalEquationPartialCharSum χ n‖ + ‖cχ‖ := norm_sub_le _ _
      _ ≤ (q : ℝ) + (q : ℝ) := add_le_add (replayedFunctionalEquationNorm_partialCharSum_le hχ n) hcχ_norm
      _ = 2 * (q : ℝ) := by ring
  have hT₀_mod : ∀ n : ℕ, T₀ n = T₀ (n % q) := fun n ↦ by
    simp only [T₀, partialCharSum_mod_period hχ n]
  have hT₀_period_sum : ∀ a : ℕ, ∑ j ∈ Finset.Ico a (a + q), T₀ j = 0 := by
    intro a
    have hshift : ∑ j ∈ Finset.Ico a (a + q), T₀ j = ∑ r ∈ Finset.range q, T₀ (a + r) := by
      refine Finset.sum_bij (fun j _ ↦ j - a) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_range]; omega
      · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Ico] at hj₁ hj₂; omega
      · intro r hr; simp only [Finset.mem_range] at hr
        exact ⟨a + r, by simp only [Finset.mem_Ico]; omega, by omega⟩
      · intro j hj; simp only [Finset.mem_Ico] at hj; congr 1; omega
    have hbij : ∑ r ∈ Finset.range q, T₀ (a + r) = ∑ r ∈ Finset.range q, T₀ r := by
      have hmod_z : ∑ r ∈ Finset.range q, T₀ (a + r) =
          ∑ r : ZMod q, T₀ ((a : ZMod q) + r).val := by
        symm
        refine Finset.sum_bij (fun r _ ↦ r.val) ?_ ?_ ?_ ?_
        · intro r _; exact Finset.mem_range.mpr (ZMod.val_lt r)
        · intro r₁ _ r₂ _ h; exact ZMod.val_injective q h
        · intro r hr
          exact ⟨(r : ZMod q), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)⟩
        · intro r _
          rw [hT₀_mod (a + r.val)]
          congr 1
          have hz : ((a : ZMod q) + r).val = (a + r.val) % q := by
            rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_add_mod]
          exact hz
      have hcomp := Equiv.sum_comp (Equiv.addLeft (a : ZMod q)) (fun x : ZMod q ↦ T₀ x.val)
      simp only [Equiv.coe_addLeft] at hcomp
      rw [hmod_z, hcomp]
      refine Finset.sum_bij (fun r _ ↦ r.val) ?_ ?_ ?_ ?_
      · intro r _; exact Finset.mem_range.mpr (ZMod.val_lt r)
      · intro r₁ _ r₂ _ h; exact ZMod.val_injective q h
      · intro r hr
        exact ⟨(r : ZMod q), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)⟩
      · intro _ _; rfl
    rw [hshift, hbij]
    simp only [T₀, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.pos q).ne'
    simp only [cχ]
    field_simp [hqC]
    ring
  have hsum_T₀_bound : ∀ m : ℕ, ‖∑ j ∈ Finset.Ico 1 m, T₀ j‖ ≤ 2 * (q : ℝ) ^ 2 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hm : m ≤ q + 1
      · calc
          ‖∑ j ∈ Finset.Ico 1 m, T₀ j‖ ≤ ∑ j ∈ Finset.Ico 1 m, ‖T₀ j‖ := norm_sum_le _ _
          _ ≤ ∑ _j ∈ Finset.Ico 1 m, (2 * (q : ℝ)) := Finset.sum_le_sum fun j _ ↦ hT₀_norm j
          _ = ((m - 1 : ℕ) : ℝ) * (2 * (q : ℝ)) := by simp [Nat.card_Ico]
          _ ≤ (q : ℝ) * (2 * (q : ℝ)) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)
          _ = 2 * (q : ℝ) ^ 2 := by ring
      · have hm_gt : q + 1 < m := not_le.mp hm
        have hsplit : Finset.Ico 1 m = Finset.Ico 1 (m - q) ∪ Finset.Ico (m - q) m := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Ico 1 (m - q)) (Finset.Ico (m - q) m) := by
          rw [Finset.disjoint_left]; intro j h1 h2
          simp only [Finset.mem_Ico] at h1 h2; omega
        have hq_pos : 0 < q := NeZero.pos q
        have hper : ∑ j ∈ Finset.Ico (m - q) m, T₀ j = 0 := by
          simpa [show m - q + q = m by omega] using hT₀_period_sum (m - q)
        rw [hsplit, Finset.sum_union hdisj, hper, add_zero]
        exact ih (m - q) (by omega)
  have hV_bound : ∀ t : ℝ, ‖V t‖ ≤ 4 * (q : ℝ) ^ 2 := by
    intro t
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
    have hfr_le : |Int.fract t| ≤ 1 := by
      rw [abs_of_nonneg (Int.fract_nonneg t)]
      exact (Int.fract_lt_one t).le
    calc
      ‖V t‖ ≤ ‖∑ j ∈ Finset.Ico 1 ⌊t⌋₊, T₀ j‖ + ‖((Int.fract t : ℝ) : ℂ) * T₀ ⌊t⌋₊‖ :=
          norm_add_le _ _
      _ ≤ 2 * (q : ℝ) ^ 2 + |Int.fract t| * ‖T₀ ⌊t⌋₊‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact add_le_add (hsum_T₀_bound _) le_rfl
      _ ≤ 2 * (q : ℝ) ^ 2 + 1 * (2 * (q : ℝ)) := add_le_add le_rfl (mul_le_mul hfr_le (hT₀_norm _) (norm_nonneg _) zero_le_one)
      _ ≤ 4 * (q : ℝ) ^ 2 := by nlinarith [hq1]
  have hV_meas : Measurable V :=
    ((measurable_from_top (f := fun m : ℕ ↦ ∑ j ∈ Finset.Ico 1 m, T₀ j)).comp
      Nat.measurable_floor).add
      ((Complex.continuous_ofReal.measurable.comp measurable_fract).mul
        ((measurable_from_top (f := T₀)).comp Nat.measurable_floor))
  let J : ℂ → ℂ := fun z ↦
    cχ + z * (z + 1) * ∫ t in Set.Ioi (1 : ℝ), V t * (t : ℂ) ^ (-z - 2)
  have hJ_diff : DifferentiableOn ℂ J {z : ℂ | -1 < z.re} := by
    have hint_diff := integral_Ioi_bounded_log_cpow_differentiableOn
      (by positivity : (0 : ℝ) ≤ 4 * (q : ℝ) ^ 2) hV_bound hV_meas
    intro z hz
    have h1 : DifferentiableWithinAt ℂ (fun w : ℂ ↦ w * (w + 1)) {w : ℂ | -1 < w.re} z :=
      ((differentiableAt_id (𝕜 := ℂ)).mul
        ((differentiableAt_id (𝕜 := ℂ)).add_const (1 : ℂ))).differentiableWithinAt
    have h2 := hint_diff z hz
    exact (differentiableWithinAt_const cχ).add (h1.mul h2)
  have heq_on_right : ∀ z : ℂ, 1 < z.re → DirichletCharacter.LFunction χ z = J z := by
    intro z hz
    have hz_pos : 0 < z.re := by linarith
    rw [LFunction_eq_mul_integral_of_zero_lt_re hχ hz_pos]
    have hF₁_int : IntegrableOn (fun t : ℝ ↦ replayedFunctionalEquationPartialCharSum χ ⌊t⌋₊ * (t : ℂ) ^ (-z - 1))
        (Set.Ioi (1 : ℝ)) := by
      refine (integrableOn_Ioi_rpow_of_lt (a := -z.re - 1) (by linarith) zero_lt_one).const_mul (q : ℝ)
        |>.mono' ?_ ?_
      · exact (((measurable_from_top (f := fun n : ℕ ↦ replayedFunctionalEquationPartialCharSum χ n)).comp
          Nat.measurable_floor).mul (Complex.continuous_ofReal.measurable.pow_const (-z - 1))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := lt_trans zero_lt_one ht
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
        simp only [sub_re, neg_re, one_re]
        exact mul_le_mul_of_nonneg_right (replayedFunctionalEquationNorm_partialCharSum_le hχ _) (Real.rpow_nonneg ht0.le _)
    have hF₂_int : IntegrableOn (fun t : ℝ ↦ V t * (t : ℂ) ^ (-z - 2)) (Set.Ioi (1 : ℝ)) := by
      refine (integrableOn_Ioi_rpow_of_lt (a := -z.re - 2) (by linarith) zero_lt_one).const_mul
        (4 * (q : ℝ) ^ 2) |>.mono' ?_ ?_
      · exact (hV_meas.mul (Complex.continuous_ofReal.measurable.pow_const (-z - 2))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := lt_trans zero_lt_one ht
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
        simp only [sub_re, neg_re, re_ofNat]
        exact mul_le_mul_of_nonneg_right (hV_bound t) (Real.rpow_nonneg ht0.le _)
    have hT₀_int_Ioi : IntegrableOn (fun t : ℝ ↦ T₀ ⌊t⌋₊ * (t : ℂ) ^ (-z - 1))
        (Set.Ioi (1 : ℝ)) := by
      refine (integrableOn_Ioi_rpow_of_lt (a := -z.re - 1) (by linarith) zero_lt_one).const_mul
        (2 * (q : ℝ)) |>.mono' ?_ ?_
      · exact (((measurable_from_top (f := T₀)).comp Nat.measurable_floor).mul
          (Complex.continuous_ofReal.measurable.pow_const (-z - 1))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := lt_trans zero_lt_one ht
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
        simp only [sub_re, neg_re, one_re]
        exact mul_le_mul_of_nonneg_right (hT₀_norm _) (Real.rpow_nonneg ht0.le _)
    have hseg : ∀ n : ℕ, 1 ≤ n →
        ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), T₀ ⌊t⌋₊ * (t : ℂ) ^ (-z - 1) =
          V ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℂ) ^ (-z - 1) -
            V (n : ℝ) * (n : ℂ) ^ (-z - 1) +
            (z + 1) * ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), V t * (t : ℂ) ^ (-z - 2) := by
      intro n hn
      let u : ℝ → ℂ := fun t ↦ (∑ j ∈ Finset.Ico 1 n, T₀ j) + ((t - (n : ℝ) : ℝ) : ℂ) * T₀ n
      let v : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (-z - 1)
      have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      have hmin : min (n : ℝ) ((n + 1 : ℕ) : ℝ) = n := min_eq_left hle
      have hu_cont : ContinuousOn u (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
        (continuous_const.add ((Complex.continuous_ofReal.comp
          (continuous_id.sub continuous_const)).mul continuous_const)).continuousOn
      have hv_cont : ContinuousOn v (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
        rw [Set.uIcc_of_le hle]
        refine Complex.continuous_ofReal.continuousOn.cpow_const fun t ht ↦ ?_
        exact Complex.mem_slitPlane_iff.mpr
          (Or.inl (by simp; linarith [ht.1, show (0 : ℝ) < n by positivity]))
      have hu_deriv : ∀ t ∈ Set.Ioo (min (n : ℝ) ((n + 1 : ℕ) : ℝ)) (max (n : ℝ) ((n + 1 : ℕ) : ℝ)),
          HasDerivAt u (T₀ n) t := by
        intro t _
        have h1 : HasDerivAt (fun x : ℝ ↦ ((x - (n : ℝ) : ℝ) : ℂ)) 1 t := by
          simpa using ((hasDerivAt_id t).sub_const (n : ℝ)).ofReal_comp
        convert (hasDerivAt_const t (∑ j ∈ Finset.Ico 1 n, T₀ j)).add (h1.mul_const (T₀ n))
          using 1
        simp
      have hv_deriv : ∀ t ∈ Set.Ioo (min (n : ℝ) ((n + 1 : ℕ) : ℝ)) (max (n : ℝ) ((n + 1 : ℕ) : ℝ)),
          HasDerivAt v ((-z - 1) * (t : ℂ) ^ (-z - 2)) t := by
        intro t ht
        rw [hmin] at ht
        have ht0 : 0 < t := lt_of_le_of_lt (Nat.cast_nonneg n) ht.1
        convert ofReal_cpow_hasDerivAt ht0 (-z - 1) using 1
        ring_nf
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        hu_cont hv_cont hu_deriv hv_deriv
        intervalIntegrable_const
        ((ContinuousOn.mul continuousOn_const
          (Complex.continuous_ofReal.continuousOn.cpow_const fun t ht ↦ by
            rw [Set.uIcc_of_le hle] at ht
            exact Complex.mem_slitPlane_iff.mpr
              (Or.inl (by simp; linarith [ht.1, show (0 : ℝ) < n by positivity])))).intervalIntegrable)
      have huv_lhs :
          ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), T₀ ⌊t⌋₊ * (t : ℂ) ^ (-z - 1) =
            ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), T₀ n * v t := by
        refine intervalIntegral.integral_congr_ae ?_
        have hne : ∀ᵐ t ∂volume, t ≠ ((n + 1 : ℕ) : ℝ) := ae_ne_real _
        filter_upwards [hne] with t htne htmem
        rw [Set.uIoc_of_le hle] at htmem
        have ht_ico : t ∈ Set.Ico (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
          ⟨htmem.1.le, lt_of_le_of_ne htmem.2 htne⟩
        have hfl : ⌊t⌋₊ = n := Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) ht_ico.1) |>.mpr
          ⟨ht_ico.1, by exact_mod_cast ht_ico.2⟩
        rw [hfl]
      have huv_rhs :
          ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), u t * ((-z - 1) * (t : ℂ) ^ (-z - 2)) =
            (-z - 1) * ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), V t * (t : ℂ) ^ (-z - 2) := by
        have hcon :
            ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), u t * ((-z - 1) * (t : ℂ) ^ (-z - 2)) =
              ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (-z - 1) * (V t * (t : ℂ) ^ (-z - 2)) := by
          refine intervalIntegral.integral_congr_ae ?_
          have hne : ∀ᵐ t ∂volume, t ≠ ((n + 1 : ℕ) : ℝ) := ae_ne_real _
          filter_upwards [hne] with t htne htmem
          rw [Set.uIoc_of_le hle] at htmem
          have ht_ico : t ∈ Set.Ico (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
            ⟨htmem.1.le, lt_of_le_of_ne htmem.2 htne⟩
          have hflN : ⌊t⌋₊ = n := Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) ht_ico.1) |>.mpr
            ⟨ht_ico.1, by exact_mod_cast ht_ico.2⟩
          have hflZ : ⌊t⌋ = (n : ℤ) := Int.floor_eq_iff.mpr
            ⟨by exact_mod_cast ht_ico.1, by exact_mod_cast ht_ico.2⟩
          have hVt : V t = u t := by
            dsimp only [V, u]
            rw [hflN, Int.fract, hflZ]
            rfl
          rw [hVt]
          ring
        rw [hcon, intervalIntegral.integral_const_mul]
      have hVn : V (n : ℝ) = u (n : ℝ) := by
        simp [V, u]
      have hVn1 : V ((n + 1 : ℕ) : ℝ) = u ((n + 1 : ℕ) : ℝ) := by
        dsimp only [V, u]
        rw [Nat.floor_natCast, Int.fract_natCast]
        simp only [Complex.ofReal_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, Complex.ofReal_one, one_mul]
        rw [← Finset.sum_Ico_succ_top hn]
      rw [huv_lhs]
      have hibp' : ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), T₀ n * v t =
          u ((n + 1 : ℕ) : ℝ) * v ((n + 1 : ℕ) : ℝ) - u (n : ℝ) * v (n : ℝ) -
            ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), u t * ((-z - 1) * (t : ℂ) ^ (-z - 2)) := by
        conv_lhs =>
          rw [← sub_sub_cancel
            (u ((n + 1 : ℕ) : ℝ) * v ((n + 1 : ℕ) : ℝ) - u (n : ℝ) * v (n : ℝ))
            (∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), T₀ n * v t)]
        rw [← hibp]
      rw [hibp', huv_rhs, ← hVn, ← hVn1]
      dsimp only [v]
      simp only [Complex.ofReal_natCast]
      ring
    have hfinite_eq : ∀ N : ℕ, 1 ≤ N →
        z * ∫ t in (1 : ℝ)..(N : ℝ), replayedFunctionalEquationPartialCharSum χ ⌊t⌋₊ * (t : ℂ) ^ (-z - 1) =
          cχ * (1 - (N : ℂ) ^ (-z)) +
            z * (V (N : ℝ) * (N : ℂ) ^ (-z - 1)) +
            z * (z + 1) * ∫ t in (1 : ℝ)..(N : ℝ), V t * (t : ℂ) ^ (-z - 2) := by
      intro N hN
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have hint_pow : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ (-z - 1)) volume 1 N := by
        refine (Complex.continuous_ofReal.continuousOn.cpow_const fun x hx ↦ ?_).intervalIntegrable
        rw [Set.uIcc_of_le hN1] at hx
        exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith [hx.1]))
      have hint_T₀ : IntervalIntegrable (fun t : ℝ ↦ T₀ ⌊t⌋₊ * (t : ℂ) ^ (-z - 1)) volume 1 N :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hN1).mpr
          (hT₀_int_Ioi.mono_set Set.Ioc_subset_Ioi_self)
      have hsplit_S :
          ∫ t in (1 : ℝ)..(N : ℝ), replayedFunctionalEquationPartialCharSum χ ⌊t⌋₊ * (t : ℂ) ^ (-z - 1) =
            cχ * (∫ t in (1 : ℝ)..(N : ℝ), (t : ℂ) ^ (-z - 1)) +
              ∫ t in (1 : ℝ)..(N : ℝ), T₀ ⌊t⌋₊ * (t : ℂ) ^ (-z - 1) := by
        have hsub_eq : ∀ t : ℝ, replayedFunctionalEquationPartialCharSum χ ⌊t⌋₊ * (t : ℂ) ^ (-z - 1) =
            cχ * (t : ℂ) ^ (-z - 1) + T₀ ⌊t⌋₊ * (t : ℂ) ^ (-z - 1) := fun t ↦ by
          dsimp only [T₀]; ring
        rw [intervalIntegral.integral_congr (fun t _ ↦ hsub_eq t),
          intervalIntegral.integral_add (hint_pow.const_mul cχ) hint_T₀,
          intervalIntegral.integral_const_mul]
      have hint_pow_val : z * (cχ * ∫ t in (1 : ℝ)..(N : ℝ), (t : ℂ) ^ (-z - 1)) =
          cχ * (1 - (N : ℂ) ^ (-z)) := by
        have hftc : ∫ t in (1 : ℝ)..(N : ℝ), (-z) * (t : ℂ) ^ (-z - 1) =
            (N : ℂ) ^ (-z) - (1 : ℂ) ^ (-z) := by
          convert intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun t : ℝ ↦ (t : ℂ) ^ (-z))
            (fun t ht ↦ by
              rw [Set.uIcc_of_le hN1] at ht
              exact ofReal_cpow_hasDerivAt (lt_of_lt_of_le zero_lt_one ht.1) (-z))
            (hint_pow.const_mul (-z)) using 1
        rw [intervalIntegral.integral_const_mul, Complex.one_cpow] at hftc
        have hi : z * ∫ t in (1 : ℝ)..(N : ℝ), (t : ℂ) ^ (-z - 1) = 1 - (N : ℂ) ^ (-z) := by
          linear_combination -hftc
        calc
          z * (cχ * ∫ t in (1 : ℝ)..(N : ℝ), (t : ℂ) ^ (-z - 1))
              = cχ * (z * ∫ t in (1 : ℝ)..(N : ℝ), (t : ℂ) ^ (-z - 1)) := by ring
          _ = cχ * (1 - (N : ℂ) ^ (-z)) := by rw [hi]
      have hsum_T₀_int :
          ∫ t in (1 : ℝ)..(N : ℝ), T₀ ⌊t⌋₊ * (t : ℂ) ^ (-z - 1) =
            V (N : ℝ) * (N : ℂ) ^ (-z - 1) +
              (z + 1) * ∫ t in (1 : ℝ)..(N : ℝ), V t * (t : ℂ) ^ (-z - 2) := by
        have hL1 := sum_intervalIntegrable_adjacent
          (fun t : ℝ ↦ T₀ ⌊t⌋₊ * (t : ℂ) ^ (-z - 1)) N hN fun n hn ↦ by
            simp only [Finset.mem_Ico] at hn
            have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
            have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
            exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hn_le).mpr
              (hT₀_int_Ioi.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hn1)))
        have hR1 := sum_intervalIntegrable_adjacent
          (fun t : ℝ ↦ V t * (t : ℂ) ^ (-z - 2)) N hN fun n hn ↦ by
            simp only [Finset.mem_Ico] at hn
            have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
            have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
            exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hn_le).mpr
              (hF₂_int.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hn1)))
        have hV1 : V (1 : ℝ) = 0 := by
          dsimp only [V]
          rw [Nat.floor_one, Finset.Ico_self, Finset.sum_empty, zero_add, Int.fract_one]
          simp
        rw [← hL1, ← hR1]
        have hseg_sum :
            ∑ n ∈ Finset.Ico 1 N, ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), T₀ ⌊t⌋₊ * (t : ℂ) ^ (-z - 1) =
              (∑ n ∈ Finset.Ico 1 N,
                (V ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℂ) ^ (-z - 1) -
                  V (n : ℝ) * (n : ℂ) ^ (-z - 1))) +
              (z + 1) * ∑ n ∈ Finset.Ico 1 N,
                ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), V t * (t : ℂ) ^ (-z - 2) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          simp only [Finset.mem_Ico] at hn
          exact hseg n hn.1
        rw [hseg_sum, sum_Ico_succ_sub_eq (fun n ↦ V (n : ℝ) * (n : ℂ) ^ (-z - 1)) hN]
        simp only [Nat.cast_one, hV1, zero_mul, sub_zero]
      rw [hsplit_S]
      rw [mul_add z]
      rw [hint_pow_val, hsum_T₀_int]
      ring
    have htend_lhs : Tendsto
        (fun N : ℕ ↦ z * ∫ t in (1 : ℝ)..(N : ℝ), replayedFunctionalEquationPartialCharSum χ ⌊t⌋₊ * (t : ℂ) ^ (-z - 1))
        atTop (𝓝 (z * ∫ t in Set.Ioi (1 : ℝ), replayedFunctionalEquationPartialCharSum χ ⌊t⌋₊ * (t : ℂ) ^ (-z - 1))) :=
      tendsto_const_nhds.mul
        (intervalIntegral_tendsto_integral_Ioi 1 hF₁_int tendsto_natCast_atTop_atTop)
    have htend_rhs : Tendsto
        (fun N : ℕ ↦ cχ * (1 - (N : ℂ) ^ (-z)) +
          z * (V (N : ℝ) * (N : ℂ) ^ (-z - 1)) +
          z * (z + 1) * ∫ t in (1 : ℝ)..(N : ℝ), V t * (t : ℂ) ^ (-z - 2))
        atTop (𝓝 (J z)) := by
      have htend_N1 : Tendsto (fun N : ℕ ↦ (N : ℂ) ^ (-z)) atTop (𝓝 0) := by
        have hnz : -z ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp at this; linarith
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (g := fun N : ℕ ↦ (N : ℝ) ^ (-z.re))
          (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_
        · by_cases hN0 : N = 0
          · subst hN0; simp [Complex.zero_cpow hnz]; positivity
          · rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hN0)]; simp
        · exact (tendsto_rpow_neg_atTop hz_pos).comp tendsto_natCast_atTop_atTop
      have htend_cχ : Tendsto (fun N : ℕ ↦ cχ * (1 - (N : ℂ) ^ (-z))) atTop (𝓝 cχ) := by
        simpa using (tendsto_const_nhds (x := cχ)).mul
          ((tendsto_const_nhds (x := (1 : ℂ))).sub htend_N1)
      have htend_Vbd : Tendsto (fun N : ℕ ↦ z * (V (N : ℝ) * (N : ℂ) ^ (-z - 1))) atTop (𝓝 0) := by
        have hnz1 : -z - 1 ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp at this; linarith
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (g := fun N : ℕ ↦ ‖z‖ * (4 * (q : ℝ) ^ 2 * (N : ℝ) ^ (-(z.re + 1))))
          (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_
        · rw [norm_mul, norm_mul]
          by_cases hN0 : N = 0
          · subst hN0
            simp [Complex.zero_cpow hnz1]
            positivity
          · rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hN0)]
            have hre_eq : (-z - 1).re = -(z.re + 1) := by simp; ring
            rw [hre_eq]
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hV_bound _) (by positivity)) (norm_nonneg _)
        · have hre_pos : 0 < z.re + 1 := by linarith
          have hr : Tendsto (fun N : ℕ ↦ ‖z‖ * (4 * (q : ℝ) ^ 2 * (N : ℝ) ^ (-(z.re + 1))))
              atTop (𝓝 (‖z‖ * (4 * (q : ℝ) ^ 2 * 0))) :=
            tendsto_const_nhds.mul (tendsto_const_nhds.mul
              ((tendsto_rpow_neg_atTop hre_pos).comp tendsto_natCast_atTop_atTop))
          simpa using hr
      have htend_Vint : Tendsto
          (fun N : ℕ ↦ z * (z + 1) * ∫ t in (1 : ℝ)..(N : ℝ), V t * (t : ℂ) ^ (-z - 2))
          atTop (𝓝 (z * (z + 1) * ∫ t in Set.Ioi (1 : ℝ), V t * (t : ℂ) ^ (-z - 2))) :=
        tendsto_const_nhds.mul
          (intervalIntegral_tendsto_integral_Ioi 1 hF₂_int tendsto_natCast_atTop_atTop)
      have hcomb := (htend_cχ.add htend_Vbd).add htend_Vint
      have hlim : cχ + 0 + z * (z + 1) * ∫ t in Set.Ioi (1 : ℝ), V t * (t : ℂ) ^ (-z - 2) = J z := by
        dsimp only [J]; ring
      exact hlim ▸ hcomb
    have htend_rhs' : Tendsto
        (fun N : ℕ ↦ z * ∫ t in (1 : ℝ)..(N : ℝ), replayedFunctionalEquationPartialCharSum χ ⌊t⌋₊ * (t : ℂ) ^ (-z - 1))
        atTop (𝓝 (J z)) := by
      refine htend_rhs.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact (hfinite_eq N hN).symm
    exact tendsto_nhds_unique htend_lhs htend_rhs'
  have hopen : IsOpen {z : ℂ | -1 < z.re} :=
    (isOpen_Ioi : IsOpen (Set.Ioi (-1 : ℝ))).preimage Complex.continuous_re
  have hconn : IsPreconnected {z : ℂ | -1 < z.re} := (convex_halfSpace_re_gt (-1)).isPreconnected
  have hL_an : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) {z : ℂ | -1 < z.re} :=
    (differentiable_LFunction_of_ne_one hχ).differentiableOn.analyticOnNhd hopen
  have hJ_an : AnalyticOnNhd ℂ J {z : ℂ | -1 < z.re} := hJ_diff.analyticOnNhd hopen
  have hev : DirichletCharacter.LFunction χ =ᶠ[𝓝 (2 : ℂ)] J := by
    have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      ((isOpen_Ioi : IsOpen (Set.Ioi (1 : ℝ))).preimage Complex.continuous_re).mem_nhds
        (by norm_num)
    exact Filter.eventually_of_mem hmem heq_on_right
  refine ⟨cχ, V, hcχ_norm, hV_bound, fun {s} hs ↦ ?_⟩
  exact hL_an.eqOn_of_preconnected_of_eventuallyEq hJ_an hconn (by norm_num) hev hs

theorem norm_LFunction_strip_poly_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs_lo : -(1 / 2 : ℝ) ≤ s.re) (hs_hi : s.re ≤ 2) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ (q + 48 * (q : ℝ) ^ 2) * (|s.im| + 2) ^ 2 := by
  obtain ⟨cχ, V, hcχ, hV, heq⟩ := LFunction_eq_second_order_integral hχ
  have hs_gt : -1 < s.re := by linarith
  rw [heq hs_gt]
  have hint_le : ‖∫ t in Set.Ioi (1 : ℝ), V t * (t : ℂ) ^ (-s - 2)‖ ≤ 8 * (q : ℝ) ^ 2 := by
    have hint_real : IntegrableOn (fun t : ℝ ↦ (4 * (q : ℝ) ^ 2) * t ^ (-s.re - 2))
        (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (a := -s.re - 2) (by linarith) zero_lt_one).const_mul _
    calc
      ‖∫ t in Set.Ioi (1 : ℝ), V t * (t : ℂ) ^ (-s - 2)‖
          ≤ ∫ t in Set.Ioi (1 : ℝ), ‖V t * (t : ℂ) ^ (-s - 2)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioi (1 : ℝ), (4 * (q : ℝ) ^ 2) * t ^ (-s.re - 2) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            hint_real ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 < t := lt_trans zero_lt_one ht
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
          simp only [sub_re, neg_re, re_ofNat]
          exact mul_le_mul_of_nonneg_right (hV t) (Real.rpow_nonneg ht0.le _)
      _ = (4 * (q : ℝ) ^ 2) * ∫ t in Set.Ioi (1 : ℝ), t ^ (-s.re - 2) := integral_const_mul _ _
      _ = (4 * (q : ℝ) ^ 2) * (-(1 : ℝ) ^ (-s.re - 2 + 1) / (-s.re - 2 + 1)) := by
          rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one]
      _ = (4 * (q : ℝ) ^ 2) / (s.re + 1) := by
          rw [Real.one_rpow, show -s.re - 2 + 1 = -(s.re + 1) by ring]
          have hne : s.re + 1 ≠ 0 := by linarith
          field_simp [hne]
      _ ≤ (4 * (q : ℝ) ^ 2) / (1 / 2) := div_le_div_of_nonneg_left (by positivity) (by norm_num)
          (by linarith)
      _ = 8 * (q : ℝ) ^ 2 := by ring
  have hs_norm : ‖s‖ ≤ 2 * (|s.im| + 2) := by
    calc
      ‖s‖ ≤ |s.re| + |s.im| := norm_le_abs_re_add_abs_im s
      _ ≤ 2 + |s.im| := add_le_add (abs_le.mpr ⟨by linarith, hs_hi⟩) le_rfl
      _ ≤ 2 * (|s.im| + 2) := by linarith [abs_nonneg s.im]
  have hs1_norm : ‖s + 1‖ ≤ 3 * (|s.im| + 2) := by
    calc
      ‖s + 1‖ ≤ |s.re + 1| + |s.im| := by simpa using norm_le_abs_re_add_abs_im (s + 1)
      _ ≤ 3 + |s.im| := add_le_add (abs_le.mpr ⟨by linarith, by linarith⟩) le_rfl
      _ ≤ 3 * (|s.im| + 2) := by linarith [abs_nonneg s.im]
  have h1_le_sq : 1 ≤ (|s.im| + 2) ^ 2 := by nlinarith [abs_nonneg s.im]
  calc
    ‖cχ + s * (s + 1) * ∫ t in Set.Ioi (1 : ℝ), V t * (t : ℂ) ^ (-s - 2)‖
        ≤ ‖cχ‖ + ‖s * (s + 1) * ∫ t in Set.Ioi (1 : ℝ), V t * (t : ℂ) ^ (-s - 2)‖ :=
          norm_add_le _ _
    _ = ‖cχ‖ + ‖s‖ * ‖s + 1‖ * ‖∫ t in Set.Ioi (1 : ℝ), V t * (t : ℂ) ^ (-s - 2)‖ := by
          simp only [norm_mul, mul_assoc]
    _ ≤ q + (2 * (|s.im| + 2)) * (3 * (|s.im| + 2)) * (8 * (q : ℝ) ^ 2) := by
          refine add_le_add hcχ ?_
          exact mul_le_mul (mul_le_mul hs_norm hs1_norm (norm_nonneg _) (by positivity))
            hint_le (norm_nonneg _) (by positivity)
    _ = q + 48 * (q : ℝ) ^ 2 * (|s.im| + 2) ^ 2 := by ring
    _ ≤ q * (|s.im| + 2) ^ 2 + 48 * (q : ℝ) ^ 2 * (|s.im| + 2) ^ 2 := by
          nlinarith [h1_le_sq, show (0 : ℝ) ≤ q by positivity]
    _ = (q + 48 * (q : ℝ) ^ 2) * (|s.im| + 2) ^ 2 := by ring

private theorem riemannZeta₁_eq_second_order_integral {s : ℂ} (hs : -1 < s.re) :
    riemannZeta₁ s =
      s - (s - 1) / 2 -
        (s - 1) * s * (s + 1) *
          ∫ t in Set.Ioi (1 : ℝ), ((bernoulliKernel 2 t - 1 / 12 : ℝ) : ℂ) * (t : ℂ) ^ (-s - 2) := by
  let B : ℝ → ℂ := fun t ↦ ((bernoulliKernel 2 t - 1 / 12 : ℝ) : ℂ)
  have hB_bound : ∀ t : ℝ, ‖B t‖ ≤ 1 / 6 := by
    intro t
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hb := bernoulliKernel_two_abs_le t
    calc
      |bernoulliKernel 2 t - 1 / 12| ≤ |bernoulliKernel 2 t| + |-(1 / 12 : ℝ)| := by
          simpa [sub_eq_add_neg] using abs_add_le (bernoulliKernel 2 t) (-(1 / 12 : ℝ))
      _ ≤ 1 / 12 + 1 / 12 := by norm_num at *; linarith
      _ = 1 / 6 := by norm_num
  have hB_meas : Measurable B :=
    Complex.continuous_ofReal.measurable.comp
      ((continuous_bernoulliKernel (by norm_num : (2 : ℕ) ≠ 1)).measurable.sub_const _)
  let J : ℂ → ℂ := fun z ↦
    z - (z - 1) / 2 -
      (z - 1) * z * (z + 1) * ∫ t in Set.Ioi (1 : ℝ), B t * (t : ℂ) ^ (-z - 2)
  have hJ_diff : DifferentiableOn ℂ J {z : ℂ | -1 < z.re} := by
    have hint_diff := integral_Ioi_bounded_log_cpow_differentiableOn
      (by norm_num : (0 : ℝ) ≤ 1 / 6) hB_bound hB_meas
    intro z hz
    have hpoly₁ : DifferentiableAt ℂ (fun w : ℂ ↦ w - (w - 1) / 2) z := by fun_prop
    have hpoly₂ : DifferentiableAt ℂ (fun w : ℂ ↦ (w - 1) * w * (w + 1)) z := by fun_prop
    exact (hpoly₁.differentiableWithinAt).sub
      ((hpoly₂.differentiableWithinAt).mul (hint_diff z hz))
  have heq_on_right : ∀ z : ℂ, 1 < z.re → riemannZeta₁ z = J z := by
    intro z hz
    have hz_ne1 : z ≠ 1 := by
      intro h; rw [h] at hz; simp at hz
    have hz_pos : 0 < z.re := by linarith
    have hzeta1 : riemannZeta₁ z = (z - 1) * riemannZeta z := by
      rw [riemannZeta_eq_inv_sub_mul hz_ne1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hz_ne1),
        one_mul]
    rw [hzeta1]
    have hz0 : z ≠ 0 := by
      intro h0; rw [h0, Complex.zero_re] at hz; linarith
    have hsumm : Summable (fun n : ℕ ↦ 1 / (n : ℂ) ^ z) := by
      have h := Real.summable_nat_rpow_inv.mpr hz
      refine Summable.of_norm_bounded h fun n ↦ ?_
      by_cases hn0 : n = 0
      · subst hn0
        simp [Complex.zero_cpow hz0, Real.zero_rpow hz_pos.ne']
      · rw [norm_div, norm_one, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0), one_div,
          ← Real.rpow_neg (Nat.cast_nonneg n)]
    have htend_series : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-z))
        atTop (𝓝 (riemannZeta z)) := by
      rw [zeta_eq_tsum_one_div_nat_cpow hz]
      have ht := hsumm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      refine ht.congr fun N ↦ ?_
      rw [Function.comp_apply, Finset.range_eq_Ico,
        Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N + 1)]
      have h0 : 1 / ((0 : ℕ) : ℂ) ^ z = 0 := by
        simp [Complex.zero_cpow hz0]
      rw [h0, zero_add]
      have hico : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := by
        ext k; simp [Finset.mem_Ico, Finset.mem_Icc]
      rw [hico]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [one_div, Complex.cpow_neg]
    have hB_int_Ioi : IntegrableOn (fun t : ℝ ↦ B t * (t : ℂ) ^ (-z - 2)) (Set.Ioi (1 : ℝ)) := by
      refine (integrableOn_Ioi_rpow_of_lt (a := -z.re - 2) (by linarith) zero_lt_one).const_mul
        (1 / 6 : ℝ) |>.mono' ?_ ?_
      · exact (hB_meas.mul (Complex.continuous_ofReal.measurable.pow_const (-z - 2))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := lt_trans zero_lt_one ht
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
        simp only [sub_re, neg_re, re_ofNat]
        exact mul_le_mul_of_nonneg_right (hB_bound t) (Real.rpow_nonneg ht0.le _)
    have hsaw_int_Ioi : IntegrableOn (fun t : ℝ ↦ (sawtooth t : ℂ) * (t : ℂ) ^ (-z - 1))
        (Set.Ioi (1 : ℝ)) := by
      have hsaw_meas : Measurable (fun t : ℝ ↦ (sawtooth t : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp (measurable_fract.sub_const _)
      refine (integrableOn_Ioi_rpow_of_lt (a := -z.re - 1) (by linarith) zero_lt_one).const_mul
        (1 : ℝ) |>.mono' ?_ ?_
      · exact (hsaw_meas.mul (Complex.continuous_ofReal.measurable.pow_const (-z - 1))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := lt_trans zero_lt_one ht
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos ht0]
        have hsaw_le : |sawtooth t| ≤ 1 := by
          rw [sawtooth, abs_le]
          constructor <;> linarith [Int.fract_nonneg t, Int.fract_lt_one t]
        simp only [sub_re, neg_re, one_re]
        exact mul_le_mul_of_nonneg_right hsaw_le (Real.rpow_nonneg ht0.le _)
    have hseg : ∀ n : ℕ, 1 ≤ n →
        ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (sawtooth t : ℂ) * (t : ℂ) ^ (-z - 1) =
          (z + 1) * ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), B t * (t : ℂ) ^ (-z - 2) := by
      intro n hn
      let u : ℝ → ℂ := fun t ↦ ((((t - (n : ℝ)) ^ 2 - (t - (n : ℝ))) / 2 : ℝ) : ℂ)
      let v : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (-z - 1)
      have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      have hmin : min (n : ℝ) ((n + 1 : ℕ) : ℝ) = n := min_eq_left hle
      have hu_cont : ContinuousOn u (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
        refine (Complex.continuous_ofReal.comp ?_).continuousOn
        fun_prop
      have hv_cont : ContinuousOn v (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
        rw [Set.uIcc_of_le hle]
        refine Complex.continuous_ofReal.continuousOn.cpow_const fun t ht ↦ ?_
        exact Complex.mem_slitPlane_iff.mpr
          (Or.inl (by simp; linarith [ht.1, show (0 : ℝ) < n by positivity]))
      have hu_deriv : ∀ t ∈ Set.Ioo (min (n : ℝ) ((n + 1 : ℕ) : ℝ)) (max (n : ℝ) ((n + 1 : ℕ) : ℝ)),
          HasDerivAt u (((t - (n : ℝ) - 1 / 2 : ℝ) : ℂ)) t := by
        intro t _
        have hlin : HasDerivAt (fun x : ℝ ↦ x - (n : ℝ)) 1 t := (hasDerivAt_id t).sub_const _
        have hsq : HasDerivAt (fun x : ℝ ↦ (x - (n : ℝ)) ^ 2) (2 * (t - (n : ℝ)) ^ (2 - 1) * 1) t :=
          hlin.pow 2
        have hreal : HasDerivAt (fun x : ℝ ↦ ((x - (n : ℝ)) ^ 2 - (x - (n : ℝ))) / 2)
            (t - (n : ℝ) - 1 / 2) t := by
          convert ((hsq.sub hlin).div_const 2) using 1
          ring
        exact hreal.ofReal_comp
      have hv_deriv : ∀ t ∈ Set.Ioo (min (n : ℝ) ((n + 1 : ℕ) : ℝ)) (max (n : ℝ) ((n + 1 : ℕ) : ℝ)),
          HasDerivAt v ((-z - 1) * (t : ℂ) ^ (-z - 2)) t := by
        intro t ht
        rw [hmin] at ht
        have ht0 : 0 < t := lt_of_le_of_lt (Nat.cast_nonneg n) ht.1
        convert ofReal_cpow_hasDerivAt ht0 (-z - 1) using 1
        ring_nf
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        hu_cont hv_cont hu_deriv hv_deriv
        (ContinuousOn.intervalIntegrable (by fun_prop))
        ((ContinuousOn.mul continuousOn_const
          (Complex.continuous_ofReal.continuousOn.cpow_const fun t ht ↦ by
            rw [Set.uIcc_of_le hle] at ht
            exact Complex.mem_slitPlane_iff.mpr
              (Or.inl (by simp; linarith [ht.1, show (0 : ℝ) < n by positivity])))).intervalIntegrable)
      have hlhs_eq :
          ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (sawtooth t : ℂ) * (t : ℂ) ^ (-z - 1) =
            ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), ((t - (n : ℝ) - 1 / 2 : ℝ) : ℂ) * v t := by
        refine intervalIntegral.integral_congr_ae ?_
        have hne : ∀ᵐ t ∂volume, t ≠ ((n + 1 : ℕ) : ℝ) := ae_ne_real _
        filter_upwards [hne] with t htne htmem
        rw [Set.uIoc_of_le hle] at htmem
        have ht_ico : t ∈ Set.Ico (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
          ⟨htmem.1.le, lt_of_le_of_ne htmem.2 htne⟩
        have hflZ : ⌊t⌋ = (n : ℤ) := Int.floor_eq_iff.mpr
          ⟨by exact_mod_cast ht_ico.1, by exact_mod_cast ht_ico.2⟩
        have hsaw : sawtooth t = t - (n : ℝ) - 1 / 2 := by
          rw [sawtooth, Int.fract, hflZ, Int.cast_natCast]
        rw [hsaw]
      have hrhs_eq :
          ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), u t * ((-z - 1) * (t : ℂ) ^ (-z - 2)) =
            (-z - 1) * ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), B t * (t : ℂ) ^ (-z - 2) := by
        have hcon :
            ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), u t * ((-z - 1) * (t : ℂ) ^ (-z - 2)) =
              ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (-z - 1) * (B t * (t : ℂ) ^ (-z - 2)) := by
          refine intervalIntegral.integral_congr_ae ?_
          have hne : ∀ᵐ t ∂volume, t ≠ ((n + 1 : ℕ) : ℝ) := ae_ne_real _
          filter_upwards [hne] with t htne htmem
          rw [Set.uIoc_of_le hle] at htmem
          have ht_ico : t ∈ Set.Ico (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
            ⟨htmem.1.le, lt_of_le_of_ne htmem.2 htne⟩
          have hflZ : ⌊t⌋ = (n : ℤ) := Int.floor_eq_iff.mpr
            ⟨by exact_mod_cast ht_ico.1, by exact_mod_cast ht_ico.2⟩
          have hBt : B t = u t := by
            dsimp only [B, u]
            rw [bernoulliKernel_two, Int.fract, hflZ, Int.cast_natCast]
            congr 1
            ring
          rw [hBt]
          ring
        rw [hcon, intervalIntegral.integral_const_mul]
      have hun : u (n : ℝ) = 0 := by simp [u]
      have hun1 : u ((n + 1 : ℕ) : ℝ) = 0 := by simp [u]
      rw [hlhs_eq]
      have hibp' : ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), ((t - (n : ℝ) - 1 / 2 : ℝ) : ℂ) * v t =
          u ((n + 1 : ℕ) : ℝ) * v ((n + 1 : ℕ) : ℝ) - u (n : ℝ) * v (n : ℝ) -
            ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), u t * ((-z - 1) * (t : ℂ) ^ (-z - 2)) := by
        conv_lhs =>
          rw [← sub_sub_cancel
            (u ((n + 1 : ℕ) : ℝ) * v ((n + 1 : ℕ) : ℝ) - u (n : ℝ) * v (n : ℝ))
            (∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), ((t - (n : ℝ) - 1 / 2 : ℝ) : ℂ) * v t)]
        rw [← hibp]
      rw [hibp', hun, hun1, zero_mul, zero_mul, sub_self, zero_sub, hrhs_eq]
      ring
    have hsum_abel : ∀ N : ℕ, 1 ≤ N →
        (z - 1) * ∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-z) =
          (z - 1) * ((N : ℂ) ^ (1 - z) / (1 - z)) + z - (z - 1) * (1 - (N : ℂ) ^ (-z)) / 2 -
            (z - 1) * z * (z + 1) * ∫ t in (1 : ℝ)..(N : ℝ), B t * (t : ℂ) ^ (-z - 2) := by
      intro N hN
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have hab := abel_summation_Icc_one_hasDerivAt (fun _ : ℕ ↦ (1 : ℂ))
        (f := fun t : ℝ ↦ (t : ℂ) ^ (-z))
        (f' := fun t : ℝ ↦ -z * (t : ℂ) ^ (-z - 1)) hN1
        (fun t ht ↦ ofReal_cpow_hasDerivAt (lt_of_lt_of_le zero_lt_one ht.1) (-z))
        (ContinuousOn.mul continuousOn_const
          (Complex.continuous_ofReal.continuousOn.cpow_const fun t ht ↦
            Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith [ht.1]))))
      simp only [one_mul] at hab
      have hsum1 : ∑ _k ∈ Finset.Icc 1 N, (1 : ℂ) = (N : ℂ) := by
        simp [Nat.card_Icc]
      rw [Nat.floor_natCast, hsum1] at hab
      have hint_pow0 : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ (-z - 1)) volume 1 N := by
        refine (Complex.continuous_ofReal.continuousOn.cpow_const fun x hx ↦ ?_).intervalIntegrable
        rw [Set.uIcc_of_le hN1] at hx
        exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith [hx.1]))
      have hint_pow1 : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ (-z)) volume 1 N := by
        refine (Complex.continuous_ofReal.continuousOn.cpow_const fun x hx ↦ ?_).intervalIntegrable
        rw [Set.uIcc_of_le hN1] at hx
        exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith [hx.1]))
      have hint_saw : IntervalIntegrable (fun t : ℝ ↦ (sawtooth t : ℂ) * (t : ℂ) ^ (-z - 1)) volume 1 N :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hN1).mpr
          (hsaw_int_Ioi.mono_set Set.Ioc_subset_Ioi_self)
      have hfloor_split :
          ∫ t in (1 : ℝ)..(N : ℝ), (∑ _k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℂ)) * (-z * (t : ℂ) ^ (-z - 1)) =
            (-z) * ((∫ t in (1 : ℝ)..(N : ℝ), (t : ℂ) ^ (-z)) -
              (1 / 2 : ℂ) * (∫ t in (1 : ℝ)..(N : ℝ), (t : ℂ) ^ (-z - 1)) -
              ∫ t in (1 : ℝ)..(N : ℝ), (sawtooth t : ℂ) * (t : ℂ) ^ (-z - 1)) := by
        have hcon1 :
            ∫ t in (1 : ℝ)..(N : ℝ), (∑ _k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℂ)) * (-z * (t : ℂ) ^ (-z - 1)) =
              (-z) * ∫ t in (1 : ℝ)..(N : ℝ), ((t : ℂ) ^ (-z) -
                ((1 / 2 : ℂ) * (t : ℂ) ^ (-z - 1) + (sawtooth t : ℂ) * (t : ℂ) ^ (-z - 1))) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [Set.uIcc_of_le hN1] at ht
          have ht0 : 0 ≤ t := by linarith [ht.1]
          have ht_pos : 0 < t := by linarith [ht.1]
          have hcard : ∑ _k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℂ) = ((⌊t⌋₊ : ℝ) : ℂ) := by
            simp [Nat.card_Icc]
          have hfl_eq : (⌊t⌋₊ : ℝ) = t - sawtooth t - 1 / 2 := by
            have hflZ : (⌊t⌋₊ : ℤ) = ⌊t⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr ht0)
            rw [sawtooth, Int.fract, ← hflZ, Int.cast_natCast]
            ring
          have hcpow_mul : (t : ℂ) * (t : ℂ) ^ (-z - 1) = (t : ℂ) ^ (-z) := by
            have h1 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
            conv_lhs => lhs; rw [← Complex.cpow_one (t : ℂ)]
            rw [← Complex.cpow_add _ _ h1]
            congr 1
            ring
          rw [hcard, hfl_eq]
          push_cast
          calc
            ((t : ℂ) - ((sawtooth t : ℝ) : ℂ) - 1 / 2) * (-z * (t : ℂ) ^ (-z - 1))
                = (-z) * ((t : ℂ) * (t : ℂ) ^ (-z - 1) -
                    ((1 / 2 : ℂ) * (t : ℂ) ^ (-z - 1) + ((sawtooth t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1))) := by
                  ring
            _ = (-z) * ((t : ℂ) ^ (-z) -
                  ((1 / 2 : ℂ) * (t : ℂ) ^ (-z - 1) + ((sawtooth t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1))) := by
                  rw [hcpow_mul]
        rw [hcon1, intervalIntegral.integral_sub hint_pow1 ((hint_pow0.const_mul (1 / 2 : ℂ)).add hint_saw),
          intervalIntegral.integral_add (hint_pow0.const_mul (1 / 2 : ℂ)) hint_saw,
          intervalIntegral.integral_const_mul]
        ring
      have hftc_z : ∫ t in (1 : ℝ)..(N : ℝ), (1 - z) * (t : ℂ) ^ (-z) = (N : ℂ) ^ (1 - z) - 1 := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht ↦ by
            rw [Set.uIcc_of_le hN1] at ht
            convert ofReal_cpow_hasDerivAt (lt_of_lt_of_le zero_lt_one ht.1) (1 - z) using 2
            ring)
          (hint_pow1.const_mul (1 - z))
        simpa [Complex.one_cpow] using h
      rw [intervalIntegral.integral_const_mul] at hftc_z
      have hftc_0 : ∫ t in (1 : ℝ)..(N : ℝ), (-z) * (t : ℂ) ^ (-z - 1) = (N : ℂ) ^ (-z) - 1 := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht ↦ by
            rw [Set.uIcc_of_le hN1] at ht
            exact ofReal_cpow_hasDerivAt (lt_of_lt_of_le zero_lt_one ht.1) (-z))
          (hint_pow0.const_mul (-z))
        simpa [Complex.one_cpow] using h
      rw [intervalIntegral.integral_const_mul] at hftc_0
      have hB_sum :
          ∫ t in (1 : ℝ)..(N : ℝ), (sawtooth t : ℂ) * (t : ℂ) ^ (-z - 1) =
            (z + 1) * ∫ t in (1 : ℝ)..(N : ℝ), B t * (t : ℂ) ^ (-z - 2) := by
        have hL1 := sum_intervalIntegrable_adjacent
          (fun t : ℝ ↦ (sawtooth t : ℂ) * (t : ℂ) ^ (-z - 1)) N hN fun n hn ↦ by
            simp only [Finset.mem_Ico] at hn
            have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
            have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
            exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hn_le).mpr
              (hsaw_int_Ioi.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hn1)))
        have hR1 := sum_intervalIntegrable_adjacent
          (fun t : ℝ ↦ B t * (t : ℂ) ^ (-z - 2)) N hN fun n hn ↦ by
            simp only [Finset.mem_Ico] at hn
            have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
            have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
            exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hn_le).mpr
              (hB_int_Ioi.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hn1)))
        rw [← hL1, ← hR1, Finset.mul_sum]
        exact Finset.sum_congr rfl fun n hn ↦ hseg n (Finset.mem_Ico.mp hn).1
      have hN_pow : (N : ℂ) * (N : ℂ) ^ (-z) = (N : ℂ) ^ (1 - z) := by
        have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        conv_lhs => lhs; rw [← Complex.cpow_one (N : ℂ)]
        rw [← Complex.cpow_add _ _ hN0]
        congr 1
      have h1z_ne : 1 - z ≠ 0 := sub_ne_zero.mpr hz_ne1.symm
      have hi1 : ∫ t in (1 : ℝ)..(N : ℝ), (t : ℂ) ^ (-z) = ((N : ℂ) ^ (1 - z) - 1) / (1 - z) := by
        rw [eq_div_iff h1z_ne, mul_comm]; exact hftc_z
      have hi0 : z * ∫ t in (1 : ℝ)..(N : ℝ), (t : ℂ) ^ (-z - 1) = 1 - (N : ℂ) ^ (-z) := by
        linear_combination -hftc_0
      simp only [Complex.ofReal_natCast] at hab
      rw [hab, hfloor_split, hN_pow, hi1, hB_sum]
      calc
        (z - 1) * ((N : ℂ) ^ (1 - z) - -z * (((N : ℂ) ^ (1 - z) - 1) / (1 - z) -
            1 / 2 * (∫ t in (1 : ℝ)..(N : ℝ), (t : ℂ) ^ (-z - 1)) -
            (z + 1) * ∫ t in (1 : ℝ)..(N : ℝ), B t * (t : ℂ) ^ (-z - 2)))
            = (z - 1) * ((N : ℂ) ^ (1 - z) + z * (((N : ℂ) ^ (1 - z) - 1) / (1 - z))) -
                (z - 1) * (z * ∫ t in (1 : ℝ)..(N : ℝ), (t : ℂ) ^ (-z - 1)) / 2 -
                (z - 1) * z * (z + 1) * ∫ t in (1 : ℝ)..(N : ℝ), B t * (t : ℂ) ^ (-z - 2) := by
              ring
        _ = (z - 1) * ((N : ℂ) ^ (1 - z) / (1 - z)) + z - (z - 1) * (1 - (N : ℂ) ^ (-z)) / 2 -
              (z - 1) * z * (z + 1) * ∫ t in (1 : ℝ)..(N : ℝ), B t * (t : ℂ) ^ (-z - 2) := by
            rw [hi0]
            field_simp [h1z_ne]
            ring
    have htend_lhs : Tendsto (fun N : ℕ ↦ (z - 1) * ∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-z))
        atTop (𝓝 ((z - 1) * riemannZeta z)) :=
      tendsto_const_nhds.mul htend_series
    have htend_rhs : Tendsto
        (fun N : ℕ ↦ (z - 1) * ((N : ℂ) ^ (1 - z) / (1 - z)) + z -
          (z - 1) * (1 - (N : ℂ) ^ (-z)) / 2 -
          (z - 1) * z * (z + 1) * ∫ t in (1 : ℝ)..(N : ℝ), B t * (t : ℂ) ^ (-z - 2))
        atTop (𝓝 (J z)) := by
      have htend_N1z : Tendsto (fun N : ℕ ↦ (N : ℂ) ^ (1 - z)) atTop (𝓝 0) := by
        have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz_ne1.symm
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (g := fun N : ℕ ↦ (N : ℝ) ^ (-(z.re - 1)))
          (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_
        · by_cases hN0 : N = 0
          · subst hN0
            simp [Complex.zero_cpow h1z]
            positivity
          · rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hN0)]
            have hre_eq : (1 - z).re = -(z.re - 1) := by simp
            rw [hre_eq]
        · have hre_neg : 0 < z.re - 1 := sub_pos.mpr hz
          exact (tendsto_rpow_neg_atTop hre_neg).comp tendsto_natCast_atTop_atTop
      have htend_Nz : Tendsto (fun N : ℕ ↦ (N : ℂ) ^ (-z)) atTop (𝓝 0) := by
        have hnz : -z ≠ 0 := neg_ne_zero.mpr hz0
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (g := fun N : ℕ ↦ (N : ℝ) ^ (-z.re))
          (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_
        · by_cases hN0 : N = 0
          · subst hN0; simp [Complex.zero_cpow hnz]; positivity
          · rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hN0)]; simp
        · exact (tendsto_rpow_neg_atTop hz_pos).comp tendsto_natCast_atTop_atTop
      have htend_int : Tendsto (fun N : ℕ ↦ ∫ t in (1 : ℝ)..(N : ℝ), B t * (t : ℂ) ^ (-z - 2))
          atTop (𝓝 (∫ t in Set.Ioi (1 : ℝ), B t * (t : ℂ) ^ (-z - 2))) :=
        intervalIntegral_tendsto_integral_Ioi 1 hB_int_Ioi tendsto_natCast_atTop_atTop
      have hcomb := (((tendsto_const_nhds (x := z - 1)).mul (htend_N1z.div_const (1 - z))).add
        (tendsto_const_nhds (x := z))).sub
        (((tendsto_const_nhds (x := z - 1)).mul ((tendsto_const_nhds (x := (1 : ℂ))).sub htend_Nz)).div_const
          2) |>.sub
        ((tendsto_const_nhds (x := (z - 1) * z * (z + 1))).mul htend_int)
      simpa [J] using hcomb
    have htend_rhs' : Tendsto (fun N : ℕ ↦ (z - 1) * ∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-z))
        atTop (𝓝 (J z)) := by
      refine htend_rhs.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact (hsum_abel N hN).symm
    exact tendsto_nhds_unique htend_lhs htend_rhs'
  have hopen : IsOpen {z : ℂ | -1 < z.re} :=
    (isOpen_Ioi : IsOpen (Set.Ioi (-1 : ℝ))).preimage Complex.continuous_re
  have hconn : IsPreconnected {z : ℂ | -1 < z.re} := (convex_halfSpace_re_gt (-1)).isPreconnected
  have hZ_an : AnalyticOnNhd ℂ riemannZeta₁ {z : ℂ | -1 < z.re} :=
    differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hopen
  have hJ_an : AnalyticOnNhd ℂ J {z : ℂ | -1 < z.re} := hJ_diff.analyticOnNhd hopen
  have hev : riemannZeta₁ =ᶠ[𝓝 (2 : ℂ)] J := by
    have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      ((isOpen_Ioi : IsOpen (Set.Ioi (1 : ℝ))).preimage Complex.continuous_re).mem_nhds
        (by norm_num)
    exact Filter.eventually_of_mem hmem heq_on_right
  exact hZ_an.eqOn_of_preconnected_of_eventuallyEq hJ_an hconn (by norm_num) hev hs

theorem norm_riemannZeta₁_strip_poly_le {s : ℂ}
    (hs_lo : -(1 / 2 : ℝ) ≤ s.re) (hs_hi : s.re ≤ 2) :
    ‖riemannZeta₁ s‖ ≤ 10 * (|s.im| + 2) ^ 3 := by
  have hs_gt : -1 < s.re := by linarith
  rw [riemannZeta₁_eq_second_order_integral hs_gt]
  have hint_le :
      ‖∫ t in Set.Ioi (1 : ℝ), ((bernoulliKernel 2 t - 1 / 12 : ℝ) : ℂ) * (t : ℂ) ^ (-s - 2)‖ ≤
        1 / 3 := by
    have hint_real : IntegrableOn (fun t : ℝ ↦ (1 / 6 : ℝ) * t ^ (-s.re - 2)) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (a := -s.re - 2) (by linarith) zero_lt_one).const_mul _
    calc
      ‖∫ t in Set.Ioi (1 : ℝ), ((bernoulliKernel 2 t - 1 / 12 : ℝ) : ℂ) * (t : ℂ) ^ (-s - 2)‖
          ≤ ∫ t in Set.Ioi (1 : ℝ), ‖((bernoulliKernel 2 t - 1 / 12 : ℝ) : ℂ) * (t : ℂ) ^ (-s - 2)‖ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioi (1 : ℝ), (1 / 6 : ℝ) * t ^ (-s.re - 2) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            hint_real ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 < t := lt_trans zero_lt_one ht
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_cpow_eq_rpow_re_of_pos ht0]
          simp only [sub_re, neg_re, re_ofNat]
          have hB_le : |bernoulliKernel 2 t - 1 / 12| ≤ 1 / 6 := by
            have hb := bernoulliKernel_two_abs_le t
            calc
              |bernoulliKernel 2 t - 1 / 12| ≤ |bernoulliKernel 2 t| + |-(1 / 12 : ℝ)| := by
                  simpa [sub_eq_add_neg] using abs_add_le (bernoulliKernel 2 t) (-(1 / 12 : ℝ))
              _ ≤ 1 / 6 := by norm_num at *; linarith
          exact mul_le_mul_of_nonneg_right hB_le (Real.rpow_nonneg ht0.le _)
      _ = (1 / 6 : ℝ) * ∫ t in Set.Ioi (1 : ℝ), t ^ (-s.re - 2) := integral_const_mul _ _
      _ = (1 / 6 : ℝ) * (-(1 : ℝ) ^ (-s.re - 2 + 1) / (-s.re - 2 + 1)) := by
          rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one]
      _ = (1 / 6 : ℝ) / (s.re + 1) := by
          rw [Real.one_rpow, show -s.re - 2 + 1 = -(s.re + 1) by ring]
          have hne : s.re + 1 ≠ 0 := by linarith
          field_simp [hne]
      _ ≤ (1 / 6 : ℝ) / (1 / 2) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      _ = 1 / 3 := by norm_num
  have hs_norm : ‖s‖ ≤ 2 * (|s.im| + 2) := by
    calc
      ‖s‖ ≤ |s.re| + |s.im| := norm_le_abs_re_add_abs_im s
      _ ≤ 2 + |s.im| := add_le_add (abs_le.mpr ⟨by linarith, hs_hi⟩) le_rfl
      _ ≤ 2 * (|s.im| + 2) := by linarith [abs_nonneg s.im]
  have hsm1_norm : ‖s - 1‖ ≤ 2 * (|s.im| + 2) := by
    calc
      ‖s - 1‖ ≤ |s.re - 1| + |s.im| := by simpa using norm_le_abs_re_add_abs_im (s - 1)
      _ ≤ 2 + |s.im| := add_le_add (abs_le.mpr ⟨by linarith, by linarith⟩) le_rfl
      _ ≤ 2 * (|s.im| + 2) := by linarith [abs_nonneg s.im]
  have hsp1_norm : ‖s + 1‖ ≤ 3 * (|s.im| + 2) := by
    calc
      ‖s + 1‖ ≤ |s.re + 1| + |s.im| := by simpa using norm_le_abs_re_add_abs_im (s + 1)
      _ ≤ 3 + |s.im| := add_le_add (abs_le.mpr ⟨by linarith, by linarith⟩) le_rfl
      _ ≤ 3 * (|s.im| + 2) := by linarith [abs_nonneg s.im]
  have h1_le_sq : 1 ≤ (|s.im| + 2) ^ 2 := by nlinarith [abs_nonneg s.im]
  calc
    ‖s - (s - 1) / 2 - (s - 1) * s * (s + 1) *
        ∫ t in Set.Ioi (1 : ℝ), ((bernoulliKernel 2 t - 1 / 12 : ℝ) : ℂ) * (t : ℂ) ^ (-s - 2)‖
        ≤ ‖s - (s - 1) / 2‖ + ‖(s - 1) * s * (s + 1) *
            ∫ t in Set.Ioi (1 : ℝ), ((bernoulliKernel 2 t - 1 / 12 : ℝ) : ℂ) * (t : ℂ) ^ (-s - 2)‖ :=
          norm_sub_le _ _
    _ ≤ (‖s‖ + ‖s - 1‖ / 2) +
          (‖s - 1‖ * ‖s‖ * ‖s + 1‖) *
            ‖∫ t in Set.Ioi (1 : ℝ), ((bernoulliKernel 2 t - 1 / 12 : ℝ) : ℂ) * (t : ℂ) ^ (-s - 2)‖ := by
          refine add_le_add ?_ ?_
          · exact (norm_sub_le _ _).trans (by rw [norm_div, Complex.norm_ofNat])
          · simp only [norm_mul, mul_assoc]
            exact le_rfl
    _ ≤ (2 * (|s.im| + 2) + (|s.im| + 2)) +
          (2 * (|s.im| + 2)) * (2 * (|s.im| + 2)) * (3 * (|s.im| + 2)) * (1 / 3) := by
          refine add_le_add (by linarith) ?_
          exact mul_le_mul
            (mul_le_mul (mul_le_mul hsm1_norm hs_norm (norm_nonneg _) (by positivity))
              hsp1_norm (norm_nonneg _) (by positivity))
            hint_le (norm_nonneg _) (by positivity)
    _ = 3 * (|s.im| + 2) + 4 * (|s.im| + 2) ^ 3 := by ring
    _ ≤ 3 * (|s.im| + 2) ^ 3 + 4 * (|s.im| + 2) ^ 3 := by
          nlinarith [h1_le_sq, show (0 : ℝ) ≤ |s.im| + 2 by positivity]
    _ ≤ 10 * (|s.im| + 2) ^ 3 := by nlinarith [h1_le_sq, show (0 : ℝ) ≤ |s.im| + 2 by positivity]

end ContinuationAndEulerMaclaurin

end AnalyticNumberTheory.DirichletLFunctions
