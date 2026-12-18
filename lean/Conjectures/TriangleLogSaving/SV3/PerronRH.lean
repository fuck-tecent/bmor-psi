import Conjectures.TriangleLogSaving.SV3.Reduce
import Conjectures.EmberEdisonNumberTheory.LixiangZetaMoments.AnalyticNumberTheory.RiemannZeta.RiemannHypothesis
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

open Complex Real Filter Finset Set MeasureTheory
open scoped Topology Classical ComplexConjugate
open LixiangAnalyticNumberTheory.RiemannZeta
open LixiangAnalyticNumberTheory.AnalyticTools
open LixiangAnalyticNumberTheory.AnalyticTools.Gamma
open LixiangAnalyticNumberTheory.DirichletSeries

namespace Conjectures.TriangleLogSaving.SV3Aux

noncomputable section

/-! ### Dirichlet series identity `LSeries svSq s = ζ(s) / ζ(2s)` -/

def svSqC (k : ℕ) : ℂ := if Squarefree k then 1 else 0

lemma LSeriesSummable_svSqC {s : ℂ} (hs : 1 < s.re) : LSeriesSummable svSqC s := by
  refine Summable.of_norm_bounded (g := fun n => ‖LSeries.term 1 s n‖)
    (LSeriesSummable_one_iff.mpr hs).norm fun n => ?_
  cases n with
  | zero => simp [LSeries.term]
  | succ k =>
    simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte, Pi.one_apply, norm_div, norm_one]
    have h1 : ‖svSqC (k + 1)‖ ≤ 1 := by unfold svSqC; split_ifs <;> simp
    exact div_le_div_of_nonneg_right h1 (norm_nonneg _)

lemma LSeries_svSqC_eq {s : ℂ} (hs : 1 < s.re) :
    LSeries svSqC s = riemannZeta s * riemannZetaInv (2 * s) := by
  have h2s_re : 1 < (2 * s).re := by simp; linarith
  have h2s_ne1 : 2 * s ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hz2s_ne : riemannZeta (2 * s) ≠ 0 :=
    LixiangAnalyticNumberTheory.RiemannZeta.riemannZeta_ne_zero_of_one_lt_re h2s_re
  rw [riemannZetaInv_eq_inv_of_ne_one h2s_ne1]
  suffices hmul : LSeries svSqC s * riemannZeta (2 * s) = riemannZeta s by
    calc LSeries svSqC s = (LSeries svSqC s * riemannZeta (2 * s)) * (riemannZeta (2 * s))⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hz2s_ne, mul_one]
      _ = riemannZeta s * (riemannZeta (2 * s))⁻¹ := by rw [hmul]
  let isSqC : ℕ → ℂ := fun n => if IsSquare n then 1 else 0
  have hsum_sq : LSeriesSummable isSqC s := by
    refine Summable.of_norm_bounded (g := fun n => ‖LSeries.term 1 s n‖)
      (LSeriesSummable_one_iff.mpr hs).norm fun n => ?_
    cases n with
    | zero => simp [LSeries.term]
    | succ k =>
      simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte, Pi.one_apply, norm_div, norm_one]
      have h1 : ‖isSqC (k + 1)‖ ≤ 1 := by dsimp only [isSqC]; split_ifs <;> simp
      exact div_le_div_of_nonneg_right h1 (norm_nonneg _)
  have hL_sq : LSeries isSqC s = riemannZeta (2 * s) := by
    rw [← LSeries_one_eq_riemannZeta h2s_re]
    unfold LSeries
    have hinj : Function.Injective (fun m : ℕ => m * m) := fun a b hab => by
      have : a ^ 2 = b ^ 2 := by simpa [sq] using hab
      exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) this
    have hsupp : Function.support (LSeries.term isSqC s) ⊆ Set.range (fun m : ℕ => m * m) := by
      intro n hn
      have hsq : IsSquare n := by
        by_contra hnsq
        apply hn
        simp [LSeries.term, isSqC, hnsq]
      obtain ⟨m, rfl⟩ := hsq
      exact ⟨m, rfl⟩
    have htsum := hinj.tsum_eq hsupp
    rw [← htsum]
    refine tsum_congr fun m => ?_
    cases m with
    | zero => simp [LSeries.term]
    | succ k =>
      have hm0 : (k + 1) * (k + 1) ≠ 0 := by positivity
      have his : IsSquare ((k + 1) * (k + 1)) := ⟨k + 1, rfl⟩
      simp only [LSeries.term, hm0, Nat.succ_ne_zero, ↓reduceIte, isSqC, his]
      congr 1
      have hcast : (((k + 1) * (k + 1) : ℕ) : ℂ) = ((k + 1 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) := by push_cast; rfl
      rw [hcast, ← sq]
      have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hcastR : ((k + 1 : ℕ) : ℂ) = (((k + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcastR, Complex.cpow_def_of_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hpos.ne')),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
        ← Complex.ofReal_pow, ← Complex.ofReal_log (pow_nonneg hpos.le 2),
        ← Complex.ofReal_log hpos.le, Real.log_pow]
      push_cast
      congr 1
      ring
  have hconv : LSeries.convolution svSqC isSqC = fun n => if n = 0 then 0 else (1 : ℂ) := by
    funext n
    cases n with
    | zero => simp [LSeries.convolution]
    | succ k =>
      have hn : 0 < k + 1 := Nat.succ_pos k
      -- Every positive integer n = k + 1 has a unique factorization n = a * b with Squarefree a ∧ IsSquare b
      let m : ℕ := ∏ p ∈ (k + 1).primeFactors, p ^ ((k + 1).factorization p / 2)
      have hm_pos : 0 < m := Finset.prod_pos fun p hp => pow_pos (Nat.mem_primeFactors.mp hp).1.pos _
      have hfac_m_all : ∀ p : ℕ, m.factorization p = (k + 1).factorization p / 2 := by
        intro p
        have hsum_apply : ∀ (s : Finset ℕ) (f : ℕ → ℕ →₀ ℕ) (x : ℕ), (∑ q ∈ s, f q) x = ∑ q ∈ s, f q x := by
          intro s f x; induction s using Finset.induction_on with
          | empty => simp
          | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
        dsimp only [m]
        rw [Nat.factorization_prod fun q hq => (pow_pos (Nat.mem_primeFactors.mp hq).1.pos _).ne', hsum_apply]
        simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        by_cases hp : p ∈ (k + 1).primeFactors
        · rw [Finset.sum_eq_single p]
          · rw [Nat.Prime.factorization_self (Nat.mem_primeFactors.mp hp).1, mul_one]
          · intro q hq hqp
            rw [(Nat.mem_primeFactors.mp hq).1.factorization, Finsupp.single_eq_of_ne hqp.symm, mul_zero]
          · intro h; exact (h hp).elim
        · rw [Finset.sum_eq_zero]
          · have h0 : (k + 1).factorization p = 0 := by
              by_contra hne
              exact hp (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (by
                rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne),
                Nat.dvd_of_factorization_pos hne, hn.ne'⟩)
            rw [h0]; simp
          · intro q hq
            have hqp : q ≠ p := fun h => hp (h ▸ hq)
            rw [(Nat.mem_primeFactors.mp hq).1.factorization, Finsupp.single_eq_of_ne hqp.symm, mul_zero]
      have hm2_dvd : m ^ 2 ∣ k + 1 := by
        rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hm_pos.ne') hn.ne']
        intro p
        simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hfac_m_all]
        omega
      let a₀ : ℕ := (k + 1) / m ^ 2
      have ha₀_mul : a₀ * m ^ 2 = k + 1 := Nat.div_mul_cancel hm2_dvd
      have ha₀_pos : 0 < a₀ := by
        by_contra h0
        have ha0 : a₀ = 0 := Nat.eq_zero_of_not_pos h0
        rw [ha0, zero_mul] at ha₀_mul
        exact Nat.succ_ne_zero k ha₀_mul.symm
      have ha₀_sqf : Squarefree a₀ := by
        rw [Nat.squarefree_iff_factorization_le_one ha₀_pos.ne']
        intro p
        have hfac_n : (k + 1).factorization p = a₀.factorization p + 2 * m.factorization p := by
          rw [← ha₀_mul, Nat.factorization_mul ha₀_pos.ne' (pow_ne_zero 2 hm_pos.ne'),
            Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        have hfac_m := hfac_m_all p
        omega
      rw [LSeries.convolution_def]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [Finset.sum_eq_single (a₀, m ^ 2)]
      · simp [svSqC, isSqC, ha₀_sqf, show IsSquare (m ^ 2) from ⟨m, sq m⟩]
      · intro ab hab hne
        rcases ab with ⟨a, b⟩
        rw [Nat.mem_divisorsAntidiagonal] at hab
        by_cases hcond : Squarefree a ∧ IsSquare b
        · exfalso
          apply hne
          obtain ⟨r, rfl⟩ := hcond.2
          have ha_pos : 0 < a := by
            by_contra h0
            have ha0 : a = 0 := by omega
            rw [ha0, zero_mul] at hab; omega
          have hr_pos : 0 < r := by
            by_contra h0
            have hr0 : r = 0 := by omega
            rw [hr0, mul_zero] at hab; omega
          have hr_eq : r = m := by
            apply Nat.eq_of_factorization_eq hr_pos.ne' hm_pos.ne'
            intro p
            have hfac_n : (k + 1).factorization p = a.factorization p + 2 * r.factorization p := by
              rw [← hab.1, Nat.factorization_mul ha_pos.ne' (mul_ne_zero hr_pos.ne' hr_pos.ne'),
                Nat.factorization_mul hr_pos.ne' hr_pos.ne', Finsupp.add_apply, Finsupp.add_apply]
              ring
            have hfac_a : a.factorization p ≤ 1 :=
              (Nat.squarefree_iff_factorization_le_one ha_pos.ne').mp hcond.1 p
            have hfac_m := hfac_m_all p
            omega
          have hb_eq : r * r = m ^ 2 := by rw [hr_eq, sq]
          have ha_eq : a = a₀ := by
            have hmul_eq : a * m ^ 2 = a₀ * m ^ 2 := by
              calc a * m ^ 2 = a * (r * r) := by rw [hb_eq]
                _ = k + 1 := hab.1
                _ = a₀ * m ^ 2 := ha₀_mul.symm
            exact Nat.eq_of_mul_eq_mul_right (pow_pos hm_pos 2) hmul_eq
          exact Prod.ext ha_eq hb_eq
        · unfold svSqC isSqC
          by_cases h1 : Squarefree a
          · have h2 : ¬ IsSquare b := fun hb => hcond ⟨h1, hb⟩
            simp [h1, h2]
          · simp [h1]
      · intro hnot
        exfalso
        exact hnot (Nat.mem_divisorsAntidiagonal.mpr ⟨ha₀_mul, hn.ne'⟩)
  rw [← hL_sq, ← LSeries_convolution' (LSeriesSummable_svSqC hs) hsum_sq, hconv,
    ← LSeries_one_eq_riemannZeta hs]
  unfold LSeries
  refine tsum_congr fun n => ?_
  cases n <;> simp [LSeries.term]

/-! ### Growth bounds on `ζ(s) / ζ(2s)` under RH -/

def svF (s : ℂ) : ℂ := riemannZeta s * riemannZetaInv (2 * s)

lemma norm_svF_vertical (hRH : RiemannHypothesisProp) {η κ : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 8) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖svF (((1 / 4 + η : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
        C * (|t| + 2) ^ ((1 / 4 : ℝ) - η + 2 * κ) := by
  let σ₁ : ℝ := 1 / 4 + η
  let σ₂ : ℝ := 1 - σ₁
  have hσ₁_pos : 0 < σ₁ := by dsimp only [σ₁]; linarith
  have hσ₂_gt : 1 / 2 < σ₂ := by dsimp only [σ₁, σ₂]; linarith
  have h2σ₁_gt : 1 / 2 < 2 * σ₁ := by dsimp only [σ₁]; linarith
  obtain ⟨C_z, hCz, H_z⟩ := riemannZeta_and_inv_bounds_of_riemannHypothesisProp hRH hσ₂_gt hκ
  obtain ⟨C_inv, hCinv, H_inv⟩ := riemannZetaInv_bound_of_riemannHypothesisProp hRH h2σ₁_gt hκ
  obtain ⟨c_γ, C_γ, hc_γ_pos, hcC_γ, hbd_γ⟩ := norm_complex_gamma_strip_bounds (1 / 8) (1 / 2)
  have hC_γ_pos : 0 < C_γ := lt_of_lt_of_le hc_γ_pos hcC_γ
  -- Compact bound on |t| ≤ 4
  have hcont : ContinuousOn (fun t : ℝ => ‖svF ((σ₁ : ℂ) + (t : ℂ) * I)‖) (Set.Icc (-4 : ℝ) 4) := by
    have h1 : ContinuousOn (fun t : ℝ => riemannZeta ((σ₁ : ℂ) + (t : ℂ) * I)) (Set.Icc (-4 : ℝ) 4) := by
      intro t _
      have hs1 : (σ₁ : ℂ) + (t : ℂ) * I ≠ 1 := by
        intro h; have := congrArg Complex.re h; simp [σ₁] at this; linarith
      have hc : Continuous (fun u : ℝ => (σ₁ : ℂ) + (u : ℂ) * I) := by fun_prop
      have hca : ContinuousAt (fun u : ℝ => riemannZeta ((σ₁ : ℂ) + (u : ℂ) * I)) t :=
        ContinuousAt.comp (g := riemannZeta) (f := fun u : ℝ => (σ₁ : ℂ) + (u : ℂ) * I)
          (differentiableAt_riemannZeta hs1).continuousAt hc.continuousAt
      exact hca.continuousWithinAt
    have h2 : ContinuousOn (fun t : ℝ => riemannZetaInv (2 * ((σ₁ : ℂ) + (t : ℂ) * I))) (Set.Icc (-4 : ℝ) 4) := by
      intro t _
      have hre : 1 / 2 < (2 * ((σ₁ : ℂ) + (t : ℂ) * I)).re := by simp [σ₁]; linarith
      have han := (riemannHypothesisProp_iff_analyticOnNhd_riemannZetaInv.mp hRH) _ hre
      have hc : Continuous (fun u : ℝ => 2 * ((σ₁ : ℂ) + (u : ℂ) * I)) := by fun_prop
      have hca : ContinuousAt (fun u : ℝ => riemannZetaInv (2 * ((σ₁ : ℂ) + (u : ℂ) * I))) t :=
        ContinuousAt.comp (g := riemannZetaInv) (f := fun u : ℝ => 2 * ((σ₁ : ℂ) + (u : ℂ) * I))
          han.continuousAt hc.continuousAt
      exact hca.continuousWithinAt
    exact (h1.mul h2).norm
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), by norm_num, by norm_num⟩ hcont
  let C_sm : ℝ := max 1 ‖svF ((σ₁ : ℂ) + (t₀ : ℂ) * I)‖
  let C_lg : ℝ := (Real.pi ^ (σ₁ - 1 / 2)) * (C_γ / c_γ) * C_z * (2 ^ κ * C_inv)
  let C : ℝ := max C_sm C_lg
  refine ⟨C, lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (le_max_left _ _), ?_⟩
  intro t
  have hexp_nn : 0 ≤ (1 / 4 : ℝ) - η + 2 * κ := by linarith
  by_cases ht : |t| ≤ 4
  · have hmem : t ∈ Set.Icc (-4 : ℝ) 4 := abs_le.mp ht
    have h1 : ‖svF ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤ C_sm :=
      (isMaxOn_iff.mp ht₀ t hmem).trans (le_max_right _ _)
    have hpow : 1 ≤ (|t| + 2) ^ ((1 / 4 : ℝ) - η + 2 * κ) :=
      Real.one_le_rpow (by linarith [abs_nonneg t]) hexp_nn
    calc ‖svF ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤ C_sm := h1
      _ ≤ C := le_max_left _ _
      _ ≤ C * (|t| + 2) ^ ((1 / 4 : ℝ) - η + 2 * κ) :=
          le_mul_of_one_le_right (lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (le_max_left _ _)).le hpow
  · have ht4 : 4 ≤ |t| := (not_le.mp ht).le
    let s : ℂ := (σ₁ : ℂ) + (t : ℂ) * I
    have hs_re : 0 < s.re := by simp [s, σ₁]; linarith
    have h1s_re : 0 < (1 - s).re := by simp [s, σ₁]; linarith
    have hs1 : s ≠ 1 := by intro h; have := congrArg Complex.re h; simp [s, σ₁] at this; linarith
    have h1s1 : 1 - s ≠ 1 := by intro h; have := congrArg Complex.re h; simp [s, σ₁] at this; linarith
    have hxi1 := xi_eq_formula_of_re_pos hs_re hs1
    have hxi2 := xi_eq_formula_of_re_pos h1s_re h1s1
    rw [← xi_one_sub s] at hxi1
    rw [hxi2] at hxi1
    have hpoly : (1 / 2 : ℂ) * s * (s - 1) = (1 / 2 : ℂ) * (1 - s) * (1 - s - 1) := by ring
    have hpoly_ne : (1 / 2 : ℂ) * s * (s - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (fun h => by simp [h] at hs_re)) (sub_ne_zero.mpr hs1)
    have hpi_ne : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    have hG_ne : Complex.Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [hs_re])
    have hzeta_eq : riemannZeta s =
        ((Real.pi : ℂ) ^ (-(1 - s) / 2) / (Real.pi : ℂ) ^ (-s / 2)) *
        (Complex.Gamma ((1 - s) / 2) / Complex.Gamma (s / 2)) * riemannZeta (1 - s) := by
      rw [← hpoly] at hxi1
      set A := (1 / 2 : ℂ) * s * (s - 1)
      set P₁ := (Real.pi : ℂ) ^ (-s / 2)
      set P₂ := (Real.pi : ℂ) ^ (-(1 - s) / 2)
      set G₁ := Complex.Gamma (s / 2)
      set G₂ := Complex.Gamma ((1 - s) / 2)
      have hmul : A * (P₂ * G₂ * riemannZeta (1 - s)) = A * (P₁ * G₁ * riemannZeta s) := by
        linear_combination hxi1
      have hcanc := mul_left_cancel₀ hpoly_ne hmul
      field_simp [hpi_ne, hG_ne]
      linear_combination -hcanc
    have hnorm_pi : ‖(Real.pi : ℂ) ^ (-(1 - s) / 2) / (Real.pi : ℂ) ^ (-s / 2)‖ = Real.pi ^ (σ₁ - 1 / 2) := by
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
        Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, ← Real.rpow_sub Real.pi_pos]
      congr 1; simp [s]; ring
    have hhalf_ge : 1 ≤ |t / 2| := by rw [abs_div, abs_two]; linarith
    have hG_num : ‖Complex.Gamma ((1 - s) / 2)‖ ≤
        C_γ * Real.exp (-(Real.pi / 2) * |t / 2|) * |t / 2| ^ (σ₂ / 2 - 1 / 2) := by
      have heq : (1 - s) / 2 = ((σ₂ / 2 : ℝ) : ℂ) + ((-t / 2 : ℝ) : ℂ) * I := by
        dsimp only [s, σ₂]; push_cast; ring
      rw [heq]
      have h := (hbd_γ (σ := σ₂ / 2) (t := -t / 2) ⟨by dsimp only [σ₂, σ₁]; linarith, by dsimp only [σ₂, σ₁]; linarith⟩
        (by simpa [neg_div, abs_neg] using hhalf_ge)).2
      simpa [neg_div, abs_neg] using h
    have hG_den : c_γ * Real.exp (-(Real.pi / 2) * |t / 2|) * |t / 2| ^ (σ₁ / 2 - 1 / 2) ≤
        ‖Complex.Gamma (s / 2)‖ := by
      have heq : s / 2 = ((σ₁ / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I := by
        dsimp only [s]; push_cast; ring
      rw [heq]
      exact (hbd_γ (σ := σ₁ / 2) (t := t / 2) ⟨by dsimp only [σ₁]; linarith, by dsimp only [σ₁]; linarith⟩ hhalf_ge).1
    have hG_ratio : ‖Complex.Gamma ((1 - s) / 2) / Complex.Gamma (s / 2)‖ ≤
        (C_γ / c_γ) * (|t| + 2) ^ ((1 / 4 : ℝ) - η) := by
      rw [norm_div]
      have hden_pos : 0 < c_γ * Real.exp (-(Real.pi / 2) * |t / 2|) * |t / 2| ^ (σ₁ / 2 - 1 / 2) := by
        have : 0 < |t / 2| := by linarith
        positivity
      have h1 : ‖Complex.Gamma ((1 - s) / 2)‖ / ‖Complex.Gamma (s / 2)‖ ≤
          (C_γ * Real.exp (-(Real.pi / 2) * |t / 2|) * |t / 2| ^ (σ₂ / 2 - 1 / 2)) /
          (c_γ * Real.exp (-(Real.pi / 2) * |t / 2|) * |t / 2| ^ (σ₁ / 2 - 1 / 2)) :=
        (div_le_div_of_nonneg_right hG_num (norm_nonneg _)).trans
          (div_le_div_of_nonneg_left (by positivity) hden_pos hG_den)
      have hhalf_pos : 0 < |t / 2| := by linarith
      have hsub_pow : |t / 2| ^ (σ₂ / 2 - 1 / 2) / |t / 2| ^ (σ₁ / 2 - 1 / 2) = |t / 2| ^ ((1 / 4 : ℝ) - η) := by
        rw [← Real.rpow_sub hhalf_pos]; congr 1; dsimp only [σ₁, σ₂]; ring
      have hsimp : (C_γ * Real.exp (-(Real.pi / 2) * |t / 2|) * |t / 2| ^ (σ₂ / 2 - 1 / 2)) /
          (c_γ * Real.exp (-(Real.pi / 2) * |t / 2|) * |t / 2| ^ (σ₁ / 2 - 1 / 2)) =
          (C_γ / c_γ) * |t / 2| ^ ((1 / 4 : ℝ) - η) := by
        rw [← hsub_pow]
        have hexp0 : Real.exp (-(Real.pi / 2) * |t / 2|) ≠ 0 := (Real.exp_pos _).ne'
        field_simp [hc_γ_pos.ne', hexp0]
      have hpow_le : |t / 2| ^ ((1 / 4 : ℝ) - η) ≤ (|t| + 2) ^ ((1 / 4 : ℝ) - η) := by
        refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith)
        rw [abs_div, abs_two]; linarith
      exact h1.trans (hsimp.le.trans (mul_le_mul_of_nonneg_left hpow_le (div_nonneg hC_γ_pos.le hc_γ_pos.le)))
    have hz1s : ‖riemannZeta (1 - s)‖ ≤ C_z * (|t| + 2) ^ κ := by
      have heq : 1 - s = (σ₂ : ℂ) + ((-t : ℝ) : ℂ) * I := by dsimp only [s, σ₂]; push_cast; ring
      rw [heq]
      have h := (H_z (σ := σ₂) (t := -t) le_rfl (by simpa [abs_neg] using ht4)).1
      simpa [abs_neg] using h
    have hinv2s : ‖riemannZetaInv (2 * s)‖ ≤ (2 ^ κ * C_inv) * (|t| + 2) ^ κ := by
      have heq : 2 * s = ((2 * σ₁ : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * I := by dsimp only [s]; push_cast; ring
      rw [heq]
      have h := H_inv (σ := 2 * σ₁) (t := 2 * t) le_rfl
      have h2t : |2 * t| + 2 ≤ 2 * (|t| + 2) := by rw [abs_mul, abs_two]; linarith
      have hpow : (|2 * t| + 2) ^ κ ≤ (2 : ℝ) ^ κ * (|t| + 2) ^ κ := by
        calc (|2 * t| + 2) ^ κ ≤ (2 * (|t| + 2)) ^ κ := Real.rpow_le_rpow (by positivity) h2t hκ.le
          _ = (2 : ℝ) ^ κ * (|t| + 2) ^ κ := Real.mul_rpow (by norm_num) (by positivity)
      calc ‖riemannZetaInv _‖ ≤ C_inv * (|2 * t| + 2) ^ κ := h
        _ ≤ C_inv * ((2 : ℝ) ^ κ * (|t| + 2) ^ κ) := mul_le_mul_of_nonneg_left hpow hCinv.le
        _ = (2 ^ κ * C_inv) * (|t| + 2) ^ κ := by ring
    have hpow_comb : (|t| + 2) ^ ((1 / 4 : ℝ) - η) * (|t| + 2) ^ κ * (|t| + 2) ^ κ =
        (|t| + 2) ^ ((1 / 4 : ℝ) - η + 2 * κ) := by
      have hp : 0 < |t| + 2 := by positivity
      rw [← Real.rpow_add hp, ← Real.rpow_add hp]
      congr 1; ring
    have hzeta_bd : ‖riemannZeta s‖ ≤
        (Real.pi ^ (σ₁ - 1 / 2)) * (C_γ / c_γ) * C_z * ((|t| + 2) ^ ((1 / 4 : ℝ) - η) * (|t| + 2) ^ κ) := by
      rw [hzeta_eq, norm_mul, norm_mul, hnorm_pi]
      have hpi_nn : 0 ≤ Real.pi ^ (σ₁ - 1 / 2) := Real.rpow_nonneg Real.pi_pos.le _
      calc Real.pi ^ (σ₁ - 1 / 2) * ‖Complex.Gamma ((1 - s) / 2) / Complex.Gamma (s / 2)‖ * ‖riemannZeta (1 - s)‖
          ≤ Real.pi ^ (σ₁ - 1 / 2) * ((C_γ / c_γ) * (|t| + 2) ^ ((1 / 4 : ℝ) - η)) * (C_z * (|t| + 2) ^ κ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hG_ratio hpi_nn) hz1s (norm_nonneg _) (by positivity)
        _ = _ := by ring
    unfold svF
    rw [norm_mul]
    calc ‖riemannZeta s‖ * ‖riemannZetaInv (2 * s)‖
        ≤ ((Real.pi ^ (σ₁ - 1 / 2)) * (C_γ / c_γ) * C_z * ((|t| + 2) ^ ((1 / 4 : ℝ) - η) * (|t| + 2) ^ κ)) *
            ((2 ^ κ * C_inv) * (|t| + 2) ^ κ) :=
          mul_le_mul hzeta_bd hinv2s (norm_nonneg _) (by positivity)
      _ = C_lg * ((|t| + 2) ^ ((1 / 4 : ℝ) - η) * (|t| + 2) ^ κ * (|t| + 2) ^ κ) := by dsimp only [C_lg]; ring
      _ = C_lg * (|t| + 2) ^ ((1 / 4 : ℝ) - η + 2 * κ) := by rw [hpow_comb]
      _ ≤ C * (|t| + 2) ^ ((1 / 4 : ℝ) - η + 2 * κ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

lemma norm_svF_horiz (hRH : RiemannHypothesisProp) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ x t : ℝ, 1 / 4 + η ≤ x → x ≤ 2 → 4 ≤ |t| →
      ‖svF ((x : ℂ) + (t : ℂ) * I)‖ ≤ C * (|t| + 2) ^ (1 / 2 : ℝ) := by
  have h2σ_gt : 1 / 2 < 2 * (1 / 4 + η) := by linarith
  obtain ⟨C_inv, hCinv, H_inv⟩ := riemannZetaInv_bound_of_riemannHypothesisProp hRH h2σ_gt (by norm_num : (0 : ℝ) < 1 / 16)
  obtain ⟨C_cs, hCcs, H_cs⟩ := norm_riemannZeta_critical_strip_le (ε := 1 / 16) (by norm_num)
  obtain ⟨C_ge, hCge, H_ge⟩ := norm_riemannZeta_re_ge_one_le
  let C_z : ℝ := max C_cs (4 * C_ge)
  let C : ℝ := C_z * ((2 : ℝ) ^ (1 / 16 : ℝ) * C_inv)
  refine ⟨C, by positivity, ?_⟩
  intro x t hx1 hx2 ht4
  have h2x : 2 * (1 / 4 + η) ≤ 2 * x := by linarith
  have hinv_bd : ‖riemannZetaInv (2 * ((x : ℂ) + (t : ℂ) * I))‖ ≤
      ((2 : ℝ) ^ (1 / 16 : ℝ) * C_inv) * (|t| + 2) ^ (1 / 16 : ℝ) := by
    have heq : 2 * ((x : ℂ) + (t : ℂ) * I) = ((2 * x : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * I := by push_cast; ring
    rw [heq]
    have h := H_inv (σ := 2 * x) (t := 2 * t) h2x
    have h2t : |2 * t| + 2 ≤ 2 * (|t| + 2) := by rw [abs_mul, abs_two]; linarith
    have hpow : (|2 * t| + 2) ^ (1 / 16 : ℝ) ≤ (2 : ℝ) ^ (1 / 16 : ℝ) * (|t| + 2) ^ (1 / 16 : ℝ) := by
      calc (|2 * t| + 2) ^ (1 / 16 : ℝ) ≤ (2 * (|t| + 2)) ^ (1 / 16 : ℝ) :=
            Real.rpow_le_rpow (by positivity) h2t (by norm_num)
        _ = (2 : ℝ) ^ (1 / 16 : ℝ) * (|t| + 2) ^ (1 / 16 : ℝ) := Real.mul_rpow (by norm_num) (by positivity)
    calc ‖riemannZetaInv _‖ ≤ C_inv * (|2 * t| + 2) ^ (1 / 16 : ℝ) := h
      _ ≤ C_inv * ((2 : ℝ) ^ (1 / 16 : ℝ) * (|t| + 2) ^ (1 / 16 : ℝ)) := mul_le_mul_of_nonneg_left hpow hCinv.le
      _ = _ := by ring
  have hz_bd : ‖riemannZeta ((x : ℂ) + (t : ℂ) * I)‖ ≤ C_z * (|t| + 2) ^ (7 / 16 : ℝ) := by
    by_cases hx_le1 : x ≤ 1
    · have h1 := H_cs (σ := x) (t := t) ⟨by linarith, hx_le1⟩ (by linarith)
      have hexp : (1 - x) / 2 + 1 / 16 ≤ 7 / 16 := by linarith
      have hpow : (|t| + 2) ^ ((1 - x) / 2 + 1 / 16) ≤ (|t| + 2) ^ (7 / 16 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) hexp
      calc ‖riemannZeta _‖ ≤ C_cs * (|t| + 2) ^ ((1 - x) / 2 + 1 / 16) := h1
        _ ≤ C_z * (|t| + 2) ^ (7 / 16 : ℝ) :=
            mul_le_mul (le_max_left _ _) hpow (by positivity) (by positivity)
    · have hx_ge1 : 1 ≤ x := (not_le.mp hx_le1).le
      have h1 := H_ge (σ := x) (t := t) hx_ge1 (by linarith)
      have hlog : Real.log (|t| + 2) ≤ 4 * (|t| + 2) ^ (7 / 16 : ℝ) := by
        have hr := Real.log_le_rpow_div (by positivity : 0 ≤ |t| + 2) (by norm_num : (0 : ℝ) < 7 / 16)
        have : (|t| + 2) ^ (7 / 16 : ℝ) / (7 / 16) ≤ 4 * (|t| + 2) ^ (7 / 16 : ℝ) := by
          have : 0 ≤ (|t| + 2) ^ (7 / 16 : ℝ) := by positivity
          linarith
        linarith
      calc ‖riemannZeta _‖ ≤ C_ge * Real.log (|t| + 2) := h1
        _ ≤ C_ge * (4 * (|t| + 2) ^ (7 / 16 : ℝ)) := mul_le_mul_of_nonneg_left hlog hCge.le
        _ = (4 * C_ge) * (|t| + 2) ^ (7 / 16 : ℝ) := by ring
        _ ≤ C_z * (|t| + 2) ^ (7 / 16 : ℝ) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hpow_add : (|t| + 2) ^ (7 / 16 : ℝ) * (|t| + 2) ^ (1 / 16 : ℝ) = (|t| + 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add (by positivity)]; norm_num
  unfold svF
  rw [norm_mul]
  calc ‖riemannZeta _‖ * ‖riemannZetaInv _‖
      ≤ (C_z * (|t| + 2) ^ (7 / 16 : ℝ)) * (((2 : ℝ) ^ (1 / 16 : ℝ) * C_inv) * (|t| + 2) ^ (1 / 16 : ℝ)) :=
        mul_le_mul hz_bd hinv_bd (norm_nonneg _) (by positivity)
    _ = C * ((|t| + 2) ^ (7 / 16 : ℝ) * (|t| + 2) ^ (1 / 16 : ℝ)) := by dsimp only [C]; ring
    _ = C * (|t| + 2) ^ (1 / 2 : ℝ) := by rw [hpow_add]

/-! ### Exact rectangle integral of `(s - 1)⁻¹` via `arctan` -/

lemma integral_inv_add_I_symm {a U : ℝ} (ha : a ≠ 0) (_hU : 0 < U) :
    (∫ t in (-U)..U, ((a : ℂ) + (t : ℂ) * I)⁻¹) =
      ((2 * Real.arctan (U / a) : ℝ) : ℂ) := by
  have hrew : ∀ t : ℝ, ((a : ℂ) + (t : ℂ) * I)⁻¹ =
      (((a / (a ^ 2 + t ^ 2) : ℝ) : ℂ) + (((-t / (a ^ 2 + t ^ 2) : ℝ) : ℂ) * I)) := by
    intro t
    have hden_pos : 0 < a ^ 2 + t ^ 2 := by positivity
    have hden_ne : ((a ^ 2 + t ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
    have hne : (a : ℂ) + (t : ℂ) * I ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; exact ha this
    apply inv_eq_of_mul_eq_one_right
    have hprod : ((a : ℂ) + (t : ℂ) * I) *
        (((a / (a ^ 2 + t ^ 2) : ℝ) : ℂ) + (((-t / (a ^ 2 + t ^ 2) : ℝ) : ℂ) * I)) =
        (((a ^ 2 + t ^ 2) / (a ^ 2 + t ^ 2) : ℝ) : ℂ) := by
      push_cast
      have hden_ne' : (a : ℂ) ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden_pos.ne'
      field_simp [hden_ne']
      linear_combination -((t : ℂ) ^ 2) * Complex.I_sq
    rw [hprod, div_self hden_pos.ne', Complex.ofReal_one]
  simp_rw [hrew]
  have hc1 : Continuous (fun t : ℝ => (((a / (a ^ 2 + t ^ 2) : ℝ) : ℂ))) := by
    refine Complex.continuous_ofReal.comp (continuous_const.div (continuous_const.add (continuous_pow 2)) fun t => ?_)
    exact (by positivity : 0 < a ^ 2 + t ^ 2).ne'
  have hc2 : Continuous (fun t : ℝ => (((-t / (a ^ 2 + t ^ 2) : ℝ) : ℂ) * I)) := by
    refine (Complex.continuous_ofReal.comp (continuous_neg.div (continuous_const.add (continuous_pow 2)) fun t => ?_)).mul continuous_const
    exact (by positivity : 0 < a ^ 2 + t ^ 2).ne'
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  have hodd : (∫ t in (-U)..U, (((-t / (a ^ 2 + t ^ 2) : ℝ) : ℂ) * I)) = 0 := by
    have hcomp := intervalIntegral.integral_comp_neg (fun t : ℝ => (((-t / (a ^ 2 + t ^ 2) : ℝ) : ℂ) * I)) (a := -U) (b := U)
    simp only [neg_neg, even_two.neg_pow] at hcomp
    have hneg : (∫ t in (-U)..U, (((t / (a ^ 2 + t ^ 2) : ℝ) : ℂ) * I)) =
        -(∫ t in (-U)..U, (((-t / (a ^ 2 + t ^ 2) : ℝ) : ℂ) * I)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ => by push_cast; ring
    have heq : (∫ t in (-U)..U, (((-t / (a ^ 2 + t ^ 2) : ℝ) : ℂ) * I)) =
        -(∫ t in (-U)..U, (((-t / (a ^ 2 + t ^ 2) : ℝ) : ℂ) * I)) :=
      hcomp.symm.trans hneg
    have h2 : (2 : ℂ) * (∫ t in (-U)..U, (((-t / (a ^ 2 + t ^ 2) : ℝ) : ℂ) * I)) = 0 := by
      linear_combination heq
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  rw [hodd, add_zero, intervalIntegral.integral_ofReal]
  congr 1
  have hd : ∀ t ∈ Set.uIcc (-U) U,
      HasDerivAt (fun x : ℝ => Real.arctan (x / a)) (a / (a ^ 2 + t ^ 2)) t := by
    intro t _
    have h1 := ((Real.hasDerivAt_arctan (t / a)).comp t ((hasDerivAt_id' t).div_const a))
    refine h1.congr_deriv ?_
    have hden_ne : a ^ 2 + t ^ 2 ≠ 0 := (by positivity : 0 < a ^ 2 + t ^ 2).ne'
    field_simp [ha, hden_ne]
  have hcont_r : Continuous (fun t : ℝ => a / (a ^ 2 + t ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_pow 2)) fun t => (by positivity : 0 < a ^ 2 + t ^ 2).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont_r.intervalIntegrable _ _),
    neg_div, Real.arctan_neg]
  ring

lemma rect_boundary_inv_sub_one {σ U : ℝ} (_hσ0 : 0 < σ) (hσ1 : σ < 1) (hU : 0 < U) :
    (∫ x in σ..2, ((x : ℂ) + ((-U : ℝ) : ℂ) * I - 1)⁻¹) -
    (∫ x in σ..2, ((x : ℂ) + (U : ℂ) * I - 1)⁻¹) +
    I * (∫ t in (-U)..U, ((2 : ℂ) + (t : ℂ) * I - 1)⁻¹) -
    I * (∫ t in (-U)..U, ((σ : ℂ) + (t : ℂ) * I - 1)⁻¹) =
      2 * (Real.pi : ℂ) * I := by
  -- Vertical right: 2 - 1 = 1
  have hvr : (∫ t in (-U)..U, ((2 : ℂ) + (t : ℂ) * I - 1)⁻¹) = ((2 * Real.arctan U : ℝ) : ℂ) := by
    have heq : ∀ t : ℝ, ((2 : ℂ) + (t : ℂ) * I - 1)⁻¹ = (((1 : ℝ) : ℂ) + (t : ℂ) * I)⁻¹ := fun t => by
      congr 1; push_cast; ring
    simp_rw [heq, integral_inv_add_I_symm one_ne_zero hU, div_one]
  -- Vertical left: σ - 1 = -(1 - σ)
  have hvl : (∫ t in (-U)..U, ((σ : ℂ) + (t : ℂ) * I - 1)⁻¹) =
      ((-2 * Real.arctan (U / (1 - σ)) : ℝ) : ℂ) := by
    have heq : ∀ t : ℝ, ((σ : ℂ) + (t : ℂ) * I - 1)⁻¹ = (((σ - 1 : ℝ) : ℂ) + (t : ℂ) * I)⁻¹ := fun t => by
      congr 1; push_cast; ring
    simp_rw [heq, integral_inv_add_I_symm (by linarith : σ - 1 ≠ 0) hU]
    congr 1
    have hdiv : U / (σ - 1) = -(U / (1 - σ)) := by field_simp [(by linarith : σ - 1 ≠ 0), (by linarith : 1 - σ ≠ 0)]; ring
    rw [hdiv, Real.arctan_neg]; ring
  -- Horizontal difference: bot - top = 2 * I * ∫_{σ-1}^1 U / (u^2 + U^2) du
  have hhoriz : (∫ x in σ..2, ((x : ℂ) + ((-U : ℝ) : ℂ) * I - 1)⁻¹) -
      (∫ x in σ..2, ((x : ℂ) + (U : ℂ) * I - 1)⁻¹) =
      ((2 * (Real.arctan (1 / U) + Real.arctan ((1 - σ) / U)) : ℝ) : ℂ) * I := by
    have hc_bot : ContinuousOn (fun x : ℝ => ((x : ℂ) + ((-U : ℝ) : ℂ) * I - 1)⁻¹) (Set.uIcc σ 2) := by
      refine ContinuousOn.inv₀ (by fun_prop) fun x _ h => ?_
      have := congrArg Complex.im h; simp at this; linarith
    have hc_top : ContinuousOn (fun x : ℝ => ((x : ℂ) + (U : ℂ) * I - 1)⁻¹) (Set.uIcc σ 2) := by
      refine ContinuousOn.inv₀ (by fun_prop) fun x _ h => ?_
      have := congrArg Complex.im h; simp at this; linarith
    rw [← intervalIntegral.integral_sub hc_bot.intervalIntegrable hc_top.intervalIntegrable]
    have hsub : ∀ x : ℝ, ((x : ℂ) + ((-U : ℝ) : ℂ) * I - 1)⁻¹ - ((x : ℂ) + (U : ℂ) * I - 1)⁻¹ =
        (((2 * U / ((x - 1) ^ 2 + U ^ 2) : ℝ) : ℂ) * I) := by
      intro x
      have h1 : (x : ℂ) + ((-U : ℝ) : ℂ) * I - 1 ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp at this; linarith
      have h2 : (x : ℂ) + (U : ℂ) * I - 1 ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp at this; linarith
      have hden : (x - 1) ^ 2 + U ^ 2 ≠ 0 := (by positivity : 0 < (x - 1) ^ 2 + U ^ 2).ne'
      have hdenC : (((x - 1) ^ 2 + U ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden
      have hprod : ((x : ℂ) + ((-U : ℝ) : ℂ) * I - 1) * ((x : ℂ) + (U : ℂ) * I - 1) =
          (((x - 1) ^ 2 + U ^ 2 : ℝ) : ℂ) := by
        push_cast
        linear_combination -((U : ℂ) ^ 2) * Complex.I_sq
      rw [inv_sub_inv h1 h2, hprod]
      push_cast
      field_simp [hdenC]
      ring
    simp_rw [hsub]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
    congr 1
    congr 1
    have hd : ∀ x ∈ Set.uIcc σ 2,
        HasDerivAt (fun y : ℝ => 2 * Real.arctan ((y - 1) / U)) (2 * U / ((x - 1) ^ 2 + U ^ 2)) x := by
      intro x _
      have h1 := ((Real.hasDerivAt_arctan ((x - 1) / U)).comp x
        (((hasDerivAt_id' x).sub_const 1).div_const U)).const_mul 2
      refine h1.congr_deriv ?_
      have hden : (x - 1) ^ 2 + U ^ 2 ≠ 0 := (by positivity : 0 < (x - 1) ^ 2 + U ^ 2).ne'
      field_simp [hU.ne', hden]
      ring
    have hc_r : Continuous (fun x : ℝ => 2 * U / ((x - 1) ^ 2 + U ^ 2)) :=
      continuous_const.div (((continuous_id.sub continuous_const).pow 2).add continuous_const)
        fun x => (by positivity : 0 < (x - 1) ^ 2 + U ^ 2).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc_r.intervalIntegrable _ _)]
    have h1 : (2 - 1 : ℝ) / U = 1 / U := by ring
    have h2 : (σ - 1 : ℝ) / U = -((1 - σ) / U) := by ring
    rw [h1, h2, Real.arctan_neg]
    ring
  rw [hhoriz, hvr, hvl]
  have h1 : Real.arctan U + Real.arctan (1 / U) = Real.pi / 2 := by
    rw [one_div, Real.arctan_inv_of_pos hU]; ring
  have h2 : Real.arctan (U / (1 - σ)) + Real.arctan ((1 - σ) / U) = Real.pi / 2 := by
    have hpos : 0 < U / (1 - σ) := div_pos hU (by linarith)
    have hinv : (U / (1 - σ))⁻¹ = (1 - σ) / U := by field_simp [hU.ne', (by linarith : 1 - σ ≠ 0)]
    rw [← hinv, Real.arctan_inv_of_pos hpos]; ring
  have hr : 2 * (Real.arctan (1 / U) + Real.arctan ((1 - σ) / U)) +
      2 * Real.arctan U - (-2 * Real.arctan (U / (1 - σ))) = 2 * Real.pi := by linarith
  calc ((2 * (Real.arctan (1 / U) + Real.arctan ((1 - σ) / U)) : ℝ) : ℂ) * I +
        I * ((2 * Real.arctan U : ℝ) : ℂ) -
        I * ((-2 * Real.arctan (U / (1 - σ)) : ℝ) : ℂ)
      = (((2 * (Real.arctan (1 / U) + Real.arctan ((1 - σ) / U)) +
          2 * Real.arctan U - (-2 * Real.arctan (U / (1 - σ))) : ℝ) : ℂ)) * I := by
        simp only [Complex.ofReal_add, Complex.ofReal_sub]; ring
    _ = ((2 * Real.pi : ℝ) : ℂ) * I := by rw [hr]
    _ = 2 * (Real.pi : ℂ) * I := by push_cast; ring

/-! ### Elementary Fejér-Plancherel L2 inequality (zero Gaussians, pure compact Fubini!) -/

lemma norm_integral_cexp_le {L s : ℝ} (hL : 0 < L) :
    ‖∫ y in (-L)..L, Complex.exp (((s * y : ℝ) : ℂ) * I)‖ ≤ 2 * L ∧
    (s ≠ 0 → ‖∫ y in (-L)..L, Complex.exp (((s * y : ℝ) : ℂ) * I)‖ ≤ 2 / |s|) := by
  have h1 : ‖∫ y in (-L)..L, Complex.exp (((s * y : ℝ) : ℂ) * I)‖ ≤ 2 * L := by
    have hc : Continuous (fun y : ℝ => Complex.exp (((s * y : ℝ) : ℂ) * I)) := by fun_prop
    calc ‖∫ y in (-L)..L, Complex.exp (((s * y : ℝ) : ℂ) * I)‖
        ≤ ∫ y in (-L)..L, ‖Complex.exp (((s * y : ℝ) : ℂ) * I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ = ∫ _y in (-L)..L, (1 : ℝ) :=
          intervalIntegral.integral_congr fun y _ => Complex.norm_exp_ofReal_mul_I (s * y)
      _ = 2 * L := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  refine ⟨h1, fun hs => ?_⟩
  have hsC : ((s : ℂ) * I) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hs) Complex.I_ne_zero
  have hd : ∀ y ∈ Set.uIcc (-L) L,
      HasDerivAt (fun x : ℝ => Complex.exp (((s * x : ℝ) : ℂ) * I) / ((s : ℂ) * I))
        (Complex.exp (((s * y : ℝ) : ℂ) * I)) y := by
    intro y _
    have harg : HasDerivAt (fun x : ℝ => (((s * x : ℝ) : ℂ) * I)) ((s : ℂ) * I) y := by
      have h1 : HasDerivAt (fun x : ℝ => s * x) s y := by simpa using (hasDerivAt_id' y).const_mul s
      simpa using h1.ofReal_comp.mul_const I
    have hexp := (harg.cexp).div_const ((s : ℂ) * I)
    refine hexp.congr_deriv ?_
    exact mul_div_cancel_right₀ _ hsC
  have hc : Continuous (fun y : ℝ => Complex.exp (((s * y : ℝ) : ℂ) * I)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _),
    ← sub_div, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  apply div_le_div_of_nonneg_right _ (abs_nonneg s)
  calc ‖Complex.exp (((s * L : ℝ) : ℂ) * I) - Complex.exp (((s * (-L) : ℝ) : ℂ) * I)‖
      ≤ ‖Complex.exp (((s * L : ℝ) : ℂ) * I)‖ + ‖Complex.exp (((s * (-L) : ℝ) : ℂ) * I)‖ :=
        norm_sub_le _ _
    _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]; norm_num

private lemma fejer_plancherel_rhs_bound {g : ℝ → ℂ} {U : ℝ} (hU : 0 < U)
    (hg : ContinuousOn g (Set.Icc (-U) U)) (Kker : ℝ → ℂ)
    (hK_cont : Continuous Kker) (hKker_bd : ∀ s : ℝ, ‖Kker s‖ ≤ 16 / (1 + s ^ 2)) :
    ‖∫ t₁ in (-U)..U, ∫ t₂ in (-U)..U, g t₁ * conj (g t₂) * Kker (t₁ - t₂)‖ ≤
      16 * Real.pi * ∫ t in (-U)..U, ‖g t‖ ^ 2 := by
  have hker_int : ∀ a : ℝ, (∫ b in (-U)..U, 16 / (1 + (a - b) ^ 2)) ≤ 16 * Real.pi := by
    intro a
    have hd : ∀ b ∈ Set.uIcc (-U) U,
        HasDerivAt (fun x : ℝ => -16 * Real.arctan (a - x)) (16 / (1 + (a - b) ^ 2)) b := by
      intro b _
      have h1 := ((Real.hasDerivAt_arctan (a - b)).comp b ((hasDerivAt_const b a).sub (hasDerivAt_id' b))).const_mul (-16)
      refine h1.congr_deriv ?_; ring
    have hc : Continuous (fun b : ℝ => 16 / (1 + (a - b) ^ 2)) :=
      continuous_const.div (continuous_const.add ((continuous_const.sub continuous_id).pow 2))
        fun b => (by positivity : 0 < 1 + (a - b) ^ 2).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    have h1 := Real.arctan_lt_pi_div_two (a - (-U))
    have h2 := Real.neg_pi_div_two_lt_arctan (a - U)
    linarith
  have hnorm_in : ∀ t₁ ∈ Set.Icc (-U) U,
      ‖∫ t₂ in (-U)..U, g t₁ * conj (g t₂) * Kker (t₁ - t₂)‖ ≤
        8 * (‖g t₁‖ ^ 2 * (∫ t₂ in (-U)..U, 1 / (1 + (t₁ - t₂) ^ 2)) +
          ∫ t₂ in (-U)..U, ‖g t₂‖ ^ 2 / (1 + (t₁ - t₂) ^ 2)) := by
    intro t₁ _
    have h1 : ‖∫ t₂ in (-U)..U, g t₁ * conj (g t₂) * Kker (t₁ - t₂)‖ ≤
        ∫ t₂ in (-U)..U, ‖g t₁ * conj (g t₂) * Kker (t₁ - t₂)‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by linarith)
    have hc_l : IntervalIntegrable (fun t₂ => ‖g t₁ * conj (g t₂) * Kker (t₁ - t₂)‖) volume (-U) U := by
      have hc : ContinuousOn (fun t₂ => ‖g t₁ * conj (g t₂) * Kker (t₁ - t₂)‖) (Set.uIcc (-U) U) := by
        rw [Set.uIcc_of_le (by linarith)]
        exact ((continuousOn_const.mul (Complex.continuous_conj.comp_continuousOn hg)).mul
          (hK_cont.comp (continuous_const.sub continuous_id)).continuousOn).norm
      exact hc.intervalIntegrable
    have hc_r1 : IntervalIntegrable (fun t₂ : ℝ => 1 / (1 + (t₁ - t₂) ^ 2)) volume (-U) U :=
      (continuous_const.div (continuous_const.add ((continuous_const.sub continuous_id).pow 2))
        fun t₂ => (by positivity : 0 < 1 + (t₁ - t₂) ^ 2).ne').intervalIntegrable _ _
    have hc_r2 : IntervalIntegrable (fun t₂ : ℝ => ‖g t₂‖ ^ 2 / (1 + (t₁ - t₂) ^ 2)) volume (-U) U := by
      have hc : ContinuousOn (fun t₂ : ℝ => ‖g t₂‖ ^ 2 / (1 + (t₁ - t₂) ^ 2)) (Set.uIcc (-U) U) := by
        rw [Set.uIcc_of_le (by linarith)]
        exact (hg.norm.pow 2).div (continuousOn_const.add ((continuousOn_const.sub continuousOn_id).pow 2))
          fun t₂ _ => (by positivity : 0 < 1 + (t₁ - t₂) ^ 2).ne'
      exact hc.intervalIntegrable
    have hpt : ∀ t₂ ∈ Set.Icc (-U) U,
        ‖g t₁ * conj (g t₂) * Kker (t₁ - t₂)‖ ≤
          8 * (‖g t₁‖ ^ 2 * (1 / (1 + (t₁ - t₂) ^ 2)) + ‖g t₂‖ ^ 2 / (1 + (t₁ - t₂) ^ 2)) := by
      intro t₂ _
      rw [norm_mul, norm_mul, RCLike.norm_conj]
      have hK := hKker_bd (t₁ - t₂)
      have hY' : ‖g t₁‖ * ‖g t₂‖ ≤ (‖g t₁‖ ^ 2 + ‖g t₂‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖g t₁‖ - ‖g t₂‖)]
      calc ‖g t₁‖ * ‖g t₂‖ * ‖Kker (t₁ - t₂)‖
          ≤ ((‖g t₁‖ ^ 2 + ‖g t₂‖ ^ 2) / 2) * (16 / (1 + (t₁ - t₂) ^ 2)) :=
            mul_le_mul hY' hK (norm_nonneg _) (by positivity)
        _ = 8 * (‖g t₁‖ ^ 2 * (1 / (1 + (t₁ - t₂) ^ 2)) + ‖g t₂‖ ^ 2 / (1 + (t₁ - t₂) ^ 2)) := by ring
    refine h1.trans ?_
    calc (∫ t₂ in (-U)..U, ‖g t₁ * conj (g t₂) * Kker (t₁ - t₂)‖)
        ≤ ∫ t₂ in (-U)..U, 8 * (‖g t₁‖ ^ 2 * (1 / (1 + (t₁ - t₂) ^ 2)) + ‖g t₂‖ ^ 2 / (1 + (t₁ - t₂) ^ 2)) :=
          intervalIntegral.integral_mono_on (by linarith) hc_l (((hc_r1.const_mul _).add hc_r2).const_mul 8) hpt
      _ = 8 * (‖g t₁‖ ^ 2 * (∫ t₂ in (-U)..U, 1 / (1 + (t₁ - t₂) ^ 2)) +
            ∫ t₂ in (-U)..U, ‖g t₂‖ ^ 2 / (1 + (t₁ - t₂) ^ 2)) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hc_r1.const_mul _) hc_r2,
            intervalIntegral.integral_const_mul]
  have hnorm_out : ‖∫ t₁ in (-U)..U, ∫ t₂ in (-U)..U, g t₁ * conj (g t₂) * Kker (t₁ - t₂)‖ ≤
      ∫ t₁ in (-U)..U, ‖∫ t₂ in (-U)..U, g t₁ * conj (g t₂) * Kker (t₁ - t₂)‖ :=
    intervalIntegral.norm_integral_le_integral_norm (by linarith)
  -- Integrate over t₁ using Fubini on the symmetric second term
  have h1_int : IntervalIntegrable (fun t₁ => ‖g t₁‖ ^ 2 * (∫ t₂ in (-U)..U, 1 / (1 + (t₁ - t₂) ^ 2))) volume (-U) U := by
    have hc1 : ContinuousOn (fun t₁ => ‖g t₁‖ ^ 2) (Set.uIcc (-U) U) := by
      rw [Set.uIcc_of_le (by linarith)]; exact hg.norm.pow 2
    have hc2 : Continuous (fun t₁ : ℝ => ∫ t₂ in (-U)..U, 1 / (1 + (t₁ - t₂) ^ 2)) := by
      have heq : (fun t₁ : ℝ => ∫ t₂ in (-U)..U, 1 / (1 + (t₁ - t₂) ^ 2)) =
          fun t₁ : ℝ => ∫ t₂ in Set.Ioc (-U) U, 1 / (1 + (t₁ - t₂) ^ 2) := by
        funext t₁; exact intervalIntegral.integral_of_le (by linarith)
      rw [heq, continuous_iff_continuousAt]; intro t₀
      exact MeasureTheory.continuousAt_of_dominated (bound := fun _ => (1 : ℝ))
        (Eventually.of_forall fun t₁ => (continuous_const.div (continuous_const.add ((continuous_const.sub continuous_id).pow 2))
          fun t₂ => (by positivity : 0 < 1 + (t₁ - t₂) ^ 2).ne').aestronglyMeasurable)
        (Eventually.of_forall fun t₁ => Eventually.of_forall fun t₂ => by
          rw [Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]; linarith [sq_nonneg (t₁ - t₂)])
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (Eventually.of_forall fun t₂ => (continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
          fun t₁ => (by positivity : 0 < 1 + (t₁ - t₂) ^ 2).ne').continuousAt)
    exact (hc1.mul hc2.continuousOn).intervalIntegrable
  have h2_int : IntervalIntegrable (fun t₁ => ∫ t₂ in (-U)..U, ‖g t₂‖ ^ 2 / (1 + (t₁ - t₂) ^ 2)) volume (-U) U := by
    have hc2 : Continuous (fun t₁ : ℝ => ∫ t₂ in (-U)..U, ‖g t₂‖ ^ 2 / (1 + (t₁ - t₂) ^ 2)) := by
      obtain ⟨t_m, _, ht_m⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by linarith, by linarith⟩ (hg.norm.pow 2)
      have heq : (fun t₁ : ℝ => ∫ t₂ in (-U)..U, ‖g t₂‖ ^ 2 / (1 + (t₁ - t₂) ^ 2)) =
          fun t₁ : ℝ => ∫ t₂ in Set.Ioc (-U) U, ‖g t₂‖ ^ 2 / (1 + (t₁ - t₂) ^ 2) := by
        funext t₁; exact intervalIntegral.integral_of_le (by linarith)
      rw [heq, continuous_iff_continuousAt]; intro t₀
      refine MeasureTheory.continuousAt_of_dominated (bound := fun _ => ‖g t_m‖ ^ 2)
        (Eventually.of_forall fun t₁ => ?_) (Eventually.of_forall fun t₁ => ?_)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (Eventually.of_forall fun t₂ => (continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
          fun t₁ => (by positivity : 0 < 1 + (t₁ - t₂) ^ 2).ne').continuousAt)
      · have hc : ContinuousOn (fun t₂ => ‖g t₂‖ ^ 2 / (1 + (t₁ - t₂) ^ 2)) (Set.Icc (-U) U) :=
          (hg.norm.pow 2).div (continuousOn_const.add ((continuousOn_const.sub continuousOn_id).pow 2))
            fun t₂ _ => (by positivity : 0 < 1 + (t₁ - t₂) ^ 2).ne'
        exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t₂ ht₂
        rw [Real.norm_of_nonneg (by positivity)]
        calc ‖g t₂‖ ^ 2 / (1 + (t₁ - t₂) ^ 2) ≤ ‖g t₂‖ ^ 2 :=
              div_le_self (sq_nonneg _) (by linarith [sq_nonneg (t₁ - t₂)])
          _ ≤ ‖g t_m‖ ^ 2 := isMaxOn_iff.mp ht_m t₂ (Set.Ioc_subset_Icc_self ht₂)
    exact hc2.intervalIntegrable _ _
  have hlhs_int : IntervalIntegrable (fun t₁ => ‖∫ t₂ in (-U)..U, g t₁ * conj (g t₂) * Kker (t₁ - t₂)‖) volume (-U) U := by
    have hc : ContinuousOn (fun t₁ => ∫ t₂ in (-U)..U, g t₁ * conj (g t₂) * Kker (t₁ - t₂)) (Set.Icc (-U) U) := by
      have hfactor : ∀ t₁ : ℝ, (∫ t₂ in (-U)..U, g t₁ * conj (g t₂) * Kker (t₁ - t₂)) =
          g t₁ * ∫ t₂ in (-U)..U, conj (g t₂) * Kker (t₁ - t₂) := fun t₁ => by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t₂ _ => by ring
      refine ContinuousOn.congr (f := fun t₁ => g t₁ * ∫ t₂ in (-U)..U, conj (g t₂) * Kker (t₁ - t₂)) ?_ (fun t₁ _ => hfactor t₁)
      refine hg.mul ?_
      have hc_in : Continuous (fun t₁ : ℝ => ∫ t₂ in (-U)..U, conj (g t₂) * Kker (t₁ - t₂)) := by
        obtain ⟨t_m, _, ht_m⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by linarith, by linarith⟩ hg.norm
        have heq : (fun t₁ : ℝ => ∫ t₂ in (-U)..U, conj (g t₂) * Kker (t₁ - t₂)) =
            fun t₁ : ℝ => ∫ t₂ in Set.Ioc (-U) U, conj (g t₂) * Kker (t₁ - t₂) := by
          funext t₁; exact intervalIntegral.integral_of_le (by linarith)
        rw [heq, continuous_iff_continuousAt]; intro t₀
        refine MeasureTheory.continuousAt_of_dominated (bound := fun _ => ‖g t_m‖ * 16)
          (Eventually.of_forall fun t₁ => ?_) (Eventually.of_forall fun t₁ => ?_)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (Eventually.of_forall fun t₂ => continuousAt_const.mul (hK_cont.comp (continuous_id.sub continuous_const)).continuousAt)
        · have hc' : ContinuousOn (fun t₂ => conj (g t₂) * Kker (t₁ - t₂)) (Set.Icc (-U) U) :=
            (Complex.continuous_conj.comp_continuousOn hg).mul (hK_cont.comp (continuous_const.sub continuous_id)).continuousOn
          exact (hc'.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t₂ ht₂
          rw [norm_mul, RCLike.norm_conj]
          exact mul_le_mul (isMaxOn_iff.mp ht_m t₂ (Set.Ioc_subset_Icc_self ht₂))
            ((hKker_bd (t₁ - t₂)).trans (div_le_self (by norm_num) (by linarith [sq_nonneg (t₁ - t₂)])))
            (norm_nonneg _) (norm_nonneg _)
      exact hc_in.continuousOn
    rw [← Set.uIcc_of_le (by linarith : -U ≤ U)] at hc
    exact hc.norm.intervalIntegrable
  have hterm1 : (∫ t₁ in (-U)..U, ‖g t₁‖ ^ 2 * (∫ t₂ in (-U)..U, 1 / (1 + (t₁ - t₂) ^ 2))) ≤
      Real.pi * ∫ t in (-U)..U, ‖g t‖ ^ 2 := by
    have hg_sq_int : IntervalIntegrable (fun t => ‖g t‖ ^ 2) volume (-U) U := by
      have hc : ContinuousOn (fun t => ‖g t‖ ^ 2) (Set.uIcc (-U) U) := by
        rw [Set.uIcc_of_le (by linarith)]; exact hg.norm.pow 2
      exact hc.intervalIntegrable
    calc _ ≤ ∫ t₁ in (-U)..U, ‖g t₁‖ ^ 2 * Real.pi := by
          refine intervalIntegral.integral_mono_on (by linarith) h1_int (hg_sq_int.mul_const _) fun t₁ _ => ?_
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          have hk := hker_int t₁
          have h16 : (∫ b in (-U)..U, 16 / (1 + (t₁ - b) ^ 2)) = 16 * ∫ b in (-U)..U, 1 / (1 + (t₁ - b) ^ 2) := by
            rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun b _ => by ring
          linarith
      _ = Real.pi * ∫ t in (-U)..U, ‖g t‖ ^ 2 := by
          rw [intervalIntegral.integral_mul_const, mul_comm]
  have hterm2 : (∫ t₁ in (-U)..U, ∫ t₂ in (-U)..U, ‖g t₂‖ ^ 2 / (1 + (t₁ - t₂) ^ 2)) ≤
      Real.pi * ∫ t in (-U)..U, ‖g t‖ ^ 2 := by
    have hswap2 : (∫ t₁ in (-U)..U, ∫ t₂ in (-U)..U, ‖g t₂‖ ^ 2 / (1 + (t₁ - t₂) ^ 2)) =
        ∫ t₂ in (-U)..U, ‖g t₂‖ ^ 2 * ∫ t₁ in (-U)..U, 1 / (1 + (t₂ - t₁) ^ 2) := by
      let ν := volume.restrict (Set.Icc (-U) U)
      have hprod : Integrable (Function.uncurry fun t₁ t₂ : ℝ => ‖g t₂‖ ^ 2 / (1 + (t₁ - t₂) ^ 2)) (ν.prod ν) := by
        rw [MeasureTheory.Measure.prod_restrict]
        have h1 : ContinuousOn (fun p : ℝ × ℝ => ‖g p.2‖ ^ 2) (Set.Icc (-U) U ×ˢ Set.Icc (-U) U) :=
          (hg.comp (s := Set.Icc (-U) U ×ˢ Set.Icc (-U) U) continuous_snd.continuousOn fun _ hp => hp.2).norm.pow 2
        have hc : ContinuousOn (Function.uncurry fun t₁ t₂ : ℝ => ‖g t₂‖ ^ 2 / (1 + (t₁ - t₂) ^ 2))
            (Set.Icc (-U) U ×ˢ Set.Icc (-U) U) :=
          h1.div (continuousOn_const.add ((continuousOn_fst.sub continuousOn_snd).pow 2))
            fun p _ => (by positivity : 0 < 1 + (p.1 - p.2) ^ 2).ne'
        exact hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      have hsw := MeasureTheory.integral_integral_swap hprod
      have heq_l : (∫ t₁ in (-U)..U, ∫ t₂ in (-U)..U, ‖g t₂‖ ^ 2 / (1 + (t₁ - t₂) ^ 2)) =
          ∫ t₁, ∫ t₂, ‖g t₂‖ ^ 2 / (1 + (t₁ - t₂) ^ 2) ∂ν ∂ν := by
        rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t₁ _ => ?_
        rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      rw [heq_l, hsw, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
      refine intervalIntegral.integral_congr fun t₂ _ => ?_
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t₁ _ => by
        rw [show (t₁ - t₂) ^ 2 = (t₂ - t₁) ^ 2 by ring]; ring
    rw [hswap2]
    exact hterm1
  calc ‖∫ t₁ in (-U)..U, ∫ t₂ in (-U)..U, g t₁ * conj (g t₂) * Kker (t₁ - t₂)‖
      ≤ ∫ t₁ in (-U)..U, ‖∫ t₂ in (-U)..U, g t₁ * conj (g t₂) * Kker (t₁ - t₂)‖ := hnorm_out
    _ ≤ ∫ t₁ in (-U)..U, 8 * (‖g t₁‖ ^ 2 * (∫ t₂ in (-U)..U, 1 / (1 + (t₁ - t₂) ^ 2)) +
          ∫ t₂ in (-U)..U, ‖g t₂‖ ^ 2 / (1 + (t₁ - t₂) ^ 2)) :=
        intervalIntegral.integral_mono_on (by linarith) hlhs_int ((h1_int.add h2_int).const_mul 8) hnorm_in
    _ = 8 * ((∫ t₁ in (-U)..U, ‖g t₁‖ ^ 2 * (∫ t₂ in (-U)..U, 1 / (1 + (t₁ - t₂) ^ 2))) +
          (∫ t₁ in (-U)..U, ∫ t₂ in (-U)..U, ‖g t₂‖ ^ 2 / (1 + (t₁ - t₂) ^ 2))) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add h1_int h2_int]
    _ ≤ 8 * (Real.pi * (∫ t in (-U)..U, ‖g t‖ ^ 2) + Real.pi * (∫ t in (-U)..U, ‖g t‖ ^ 2)) := by
        linarith [hterm1, hterm2]
    _ = 16 * Real.pi * ∫ t in (-U)..U, ‖g t‖ ^ 2 := by ring

private lemma continuous_fejer_int {L c : ℝ} (hL : 0 < L) :
    Continuous (fun s : ℝ => ∫ y in (-L)..L, Complex.exp (((c * s * y : ℝ) : ℂ) * I)) := by
  rw [continuous_iff_continuousAt]; intro s₀
  have heq : (fun s : ℝ => ∫ y in (-L)..L, Complex.exp (((c * s * y : ℝ) : ℂ) * I)) =
      fun s : ℝ => ∫ y in Set.Ioc (-L) L, Complex.exp (((c * s * y : ℝ) : ℂ) * I) := by
    funext s; exact intervalIntegral.integral_of_le (by linarith)
  rw [heq]
  exact MeasureTheory.continuousAt_of_dominated (bound := fun _ => (1 : ℝ))
    (Eventually.of_forall fun s => (by fun_prop : Continuous fun y : ℝ => Complex.exp (((c * s * y : ℝ) : ℂ) * I)).aestronglyMeasurable)
    (Eventually.of_forall fun s => Eventually.of_forall fun y => by rw [Complex.norm_exp_ofReal_mul_I])
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (Eventually.of_forall fun y => by fun_prop)

lemma fejer_plancherel_L2 {g : ℝ → ℂ} {U Y : ℝ} (hU : 0 < U) (hY : 0 < Y)
    (hg : ContinuousOn g (Set.Icc (-U) U)) :
    (∫ u in Set.Icc Y (3 * Y),
      ‖∫ t in (-U)..U, g t * Complex.exp (((t * Real.log u : ℝ) : ℂ) * I)‖ ^ 2 / u) ≤
      8 * Real.pi * ∫ t in (-U)..U, ‖g t‖ ^ 2 := by
  let P : ℝ → ℂ := fun v => ∫ t in (-U)..U, g t * Complex.exp (((t * v : ℝ) : ℂ) * I)
  have hP_cont : Continuous P := by
    rw [continuous_iff_continuousAt]
    intro v₀
    let K_g : ℝ := sSup ((fun t => ‖g t‖) '' Set.Icc (-U) U)
    obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by linarith, by linarith⟩ hg.norm
    have hP_eq : P = fun v => ∫ t in Set.Ioc (-U) U, g t * Complex.exp (((t * v : ℝ) : ℂ) * I) := by
      funext v; exact intervalIntegral.integral_of_le (by linarith)
    rw [hP_eq]
    refine MeasureTheory.continuousAt_of_dominated (bound := fun _ => ‖g t_max‖)
      (Eventually.of_forall fun v => ?_) (Eventually.of_forall fun v => ?_)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    · have hc : ContinuousOn (fun t : ℝ => g t * Complex.exp (((t * v : ℝ) : ℂ) * I)) (Set.Icc (-U) U) :=
        hg.mul (by fun_prop)
      exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact isMaxOn_iff.mp ht_max t (Set.Ioc_subset_Icc_self ht)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
      exact continuousAt_const.mul (by fun_prop)
  -- Step 1: change of variables u -> log u on [Y, 3*Y]
  have hsub : (∫ u in Set.Icc Y (3 * Y), ‖P (Real.log u)‖ ^ 2 / u) =
      ∫ v in Real.log Y..Real.log (3 * Y), ‖P v‖ ^ 2 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : Y ≤ 3 * Y)]
    have hpos : ∀ u ∈ Set.uIcc Y (3 * Y), 0 < u := fun u hu => by
      rw [Set.uIcc_of_le (by linarith : Y ≤ 3 * Y)] at hu; linarith [hu.1]
    have hinv : ContinuousOn (fun u : ℝ => u⁻¹) (Set.uIcc Y (3 * Y)) :=
      continuousOn_id.inv₀ fun u hu => (hpos u hu).ne'
    have hPc : Continuous (fun v : ℝ => ‖P v‖ ^ 2) := by fun_prop
    have hcomp := intervalIntegral.integral_comp_mul_deriv (f := Real.log) (f' := fun u : ℝ => u⁻¹)
      (a := Y) (b := 3 * Y) (fun u hu => Real.hasDerivAt_log (hpos u hu).ne') hinv hPc
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u _ => by simp [div_eq_mul_inv, mul_comm]
  rw [hsub]
  -- Step 2: [log Y, log(3*Y)] ⊆ [v0 - 1, v0 + 1] where v0 = log Y + 1
  let v0 : ℝ := Real.log Y + 1
  have hlog3 : Real.log (3 * Y) ≤ v0 + 1 := by
    dsimp only [v0]
    rw [Real.log_mul (by norm_num) hY.ne']
    have h3 : Real.log 3 ≤ 2 := by
      have : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      calc Real.log 3 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) this
        _ = 2 := Real.log_exp 2
    linarith
  have hstep_v : (∫ v in Real.log Y..Real.log (3 * Y), ‖P v‖ ^ 2) ≤
      (1 / 2 : ℝ) * ∫ y₂ in (-1 : ℝ)..1, ∫ y₁ in (-2 : ℝ)..2, ‖P (v0 + y₁ - y₂)‖ ^ 2 := by
    have h1 : (∫ v in Real.log Y..Real.log (3 * Y), ‖P v‖ ^ 2) ≤
        ∫ v in (v0 - 1)..(v0 + 1), ‖P v‖ ^ 2 := by
      refine intervalIntegral.integral_mono_interval (by dsimp only [v0]; linarith)
        (Real.log_le_log hY (by linarith)) hlog3 (Eventually.of_forall fun _ => sq_nonneg _)
        ((hP_cont.norm.pow 2).intervalIntegrable _ _)
    have h2 : (∫ v in (v0 - 1)..(v0 + 1), ‖P v‖ ^ 2) = ∫ v in (-1 : ℝ)..1, ‖P (v0 + v)‖ ^ 2 := by
      have h := intervalIntegral.integral_comp_add_left (fun v => ‖P v‖ ^ 2) v0 (a := (-1 : ℝ)) (b := 1)
      have ha : v0 + (-1) = v0 - 1 := by ring
      rw [ha] at h; exact h.symm
    have h3 : ∀ y₂ ∈ Set.Icc (-1 : ℝ) 1,
        (∫ v in (-1 : ℝ)..1, ‖P (v0 + v)‖ ^ 2) ≤ ∫ y₁ in (-2 : ℝ)..2, ‖P (v0 + y₁ - y₂)‖ ^ 2 := by
      intro y₂ hy₂
      have hsh : (∫ v in (-1 : ℝ)..1, ‖P (v0 + v)‖ ^ 2) =
          ∫ y₁ in (y₂ - 1)..(y₂ + 1), ‖P (v0 + y₁ - y₂)‖ ^ 2 := by
        have hc := intervalIntegral.integral_comp_sub_right (fun v => ‖P (v0 + v)‖ ^ 2) y₂
          (a := y₂ - 1) (b := y₂ + 1)
        have hlo : y₂ - 1 - y₂ = -1 := by ring
        have hhi : y₂ + 1 - y₂ = 1 := by ring
        rw [hlo, hhi] at hc
        rw [← hc]
        refine intervalIntegral.integral_congr fun y₁ _ => ?_
        have harg : v0 + (y₁ - y₂) = v0 + y₁ - y₂ := by ring
        rw [harg]
      rw [hsh]
      exact intervalIntegral.integral_mono_interval (by linarith [hy₂.1]) (by linarith)
        (by linarith [hy₂.2]) (Eventually.of_forall fun _ => sq_nonneg _)
        ((by fun_prop : Continuous fun y₁ => ‖P (v0 + y₁ - y₂)‖ ^ 2).intervalIntegrable _ _)
    have h4 : 2 * (∫ v in (-1 : ℝ)..1, ‖P (v0 + v)‖ ^ 2) ≤
        ∫ y₂ in (-1 : ℝ)..1, ∫ y₁ in (-2 : ℝ)..2, ‖P (v0 + y₁ - y₂)‖ ^ 2 := by
      have hc_outer : Continuous (fun y₂ : ℝ => ∫ y₁ in (-2 : ℝ)..2, ‖P (v0 + y₁ - y₂)‖ ^ 2) := by
        have hjoint : Continuous (fun p : ℝ × ℝ => ‖P (v0 + p.2 - p.1)‖ ^ 2) := by fun_prop
        rw [continuous_iff_continuousAt]
        intro y₀
        obtain ⟨p_max, _, hp_max⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc (y₀ - 1) (y₀ + 1) ×ˢ Set.Icc (-2 : ℝ) 2)).exists_isMaxOn
          ⟨(y₀, 0), ⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩ hjoint.continuousOn
        have heq : (fun y₂ : ℝ => ∫ y₁ in (-2 : ℝ)..2, ‖P (v0 + y₁ - y₂)‖ ^ 2) =
            fun y₂ : ℝ => ∫ y₁ in Set.Ioc (-2 : ℝ) 2, ‖P (v0 + y₁ - y₂)‖ ^ 2 := by
          funext y₂; exact intervalIntegral.integral_of_le (by norm_num)
        rw [heq]
        refine MeasureTheory.continuousAt_of_dominated (bound := fun _ => ‖P (v0 + p_max.2 - p_max.1)‖ ^ 2)
          (Eventually.of_forall fun y₂ => (by fun_prop : Continuous fun y₁ => ‖P (v0 + y₁ - y₂)‖ ^ 2).aestronglyMeasurable)
          ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (Eventually.of_forall fun y₁ => by fun_prop)
        filter_upwards [Icc_mem_nhds (by linarith : y₀ - 1 < y₀) (by linarith : y₀ < y₀ + 1)] with y₂ hy₂
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y₁ hy₁
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact isMaxOn_iff.mp hp_max (y₂, y₁) ⟨hy₂, Set.Ioc_subset_Icc_self hy₁⟩
      calc 2 * (∫ v in (-1 : ℝ)..1, ‖P (v0 + v)‖ ^ 2)
          = ∫ _y₂ in (-1 : ℝ)..1, (∫ v in (-1 : ℝ)..1, ‖P (v0 + v)‖ ^ 2) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ∫ y₂ in (-1 : ℝ)..1, ∫ y₁ in (-2 : ℝ)..2, ‖P (v0 + y₁ - y₂)‖ ^ 2 :=
            intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
              (hc_outer.intervalIntegrable _ _) h3
    linarith
  -- Step 3: Expand ‖P(v0 + y1 - y2)‖^2 = (P(v0+y1-y2) * conj(P(v0+y1-y2))).re and swap integrals
  let Kker : ℝ → ℂ := fun s =>
    Complex.exp (((s * v0 : ℝ) : ℂ) * I) *
    (∫ y₁ in (-2 : ℝ)..2, Complex.exp (((s * y₁ : ℝ) : ℂ) * I)) *
    (∫ y₂ in (-1 : ℝ)..1, Complex.exp (((-s * y₂ : ℝ) : ℂ) * I))
  have hKker_bd : ∀ s : ℝ, ‖Kker s‖ ≤ 16 / (1 + s ^ 2) := by
    intro s
    dsimp only [Kker]
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have h1 := norm_integral_cexp_le (L := 2) (s := s) (by norm_num)
    have h2 := norm_integral_cexp_le (L := 1) (s := -s) (by norm_num)
    by_cases hs1 : |s| ≤ 1
    · have h1' : ‖∫ y₁ in (-2 : ℝ)..2, Complex.exp (((s * y₁ : ℝ) : ℂ) * I)‖ ≤ 4 :=
        h1.1.trans (by norm_num)
      have h2' : ‖∫ y₂ in (-1 : ℝ)..1, Complex.exp (((-s * y₂ : ℝ) : ℂ) * I)‖ ≤ 2 :=
        h2.1.trans (by norm_num)
      have hs2 : 1 + s ^ 2 ≤ 2 := by
        have := sq_le_sq.mpr (by rw [abs_one]; exact hs1 : |s| ≤ |(1 : ℝ)|)
        linarith
      calc _ ≤ 4 * 2 := mul_le_mul h1' h2' (norm_nonneg _) (by norm_num)
        _ ≤ 16 / (1 + s ^ 2) := by rw [le_div_iff₀ (by positivity)]; linarith
    · have hs_gt : 1 < |s| := not_le.mp hs1
      have hs_ne : s ≠ 0 := fun h => by rw [h, abs_zero] at hs_gt; linarith
      have h1' : ‖∫ y₁ in (-2 : ℝ)..2, Complex.exp (((s * y₁ : ℝ) : ℂ) * I)‖ ≤ 2 / |s| :=
        h1.2 hs_ne
      have h2' : ‖∫ y₂ in (-1 : ℝ)..1, Complex.exp (((-s * y₂ : ℝ) : ℂ) * I)‖ ≤ 2 / |s| := by
        simpa [abs_neg] using h2.2 (neg_ne_zero.mpr hs_ne)
      have hs2 : 1 + s ^ 2 ≤ 2 * s ^ 2 := by
        have : 1 ≤ s ^ 2 := by nlinarith [sq_abs s]
        linarith
      calc _ ≤ (2 / |s|) * (2 / |s|) := mul_le_mul h1' h2' (norm_nonneg _) (by positivity)
        _ = 4 / s ^ 2 := by rw [div_mul_div_comm, ← sq, ← sq, sq_abs]; norm_num
        _ ≤ 16 / (1 + s ^ 2) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
  have hswap_eq :
      (((∫ y₂ in (-1 : ℝ)..1, ∫ y₁ in (-2 : ℝ)..2, ‖P (v0 + y₁ - y₂)‖ ^ 2 : ℝ) : ℂ)) =
        ∫ t₁ in (-U)..U, ∫ t₂ in (-U)..U, g t₁ * conj (g t₂) * Kker (t₁ - t₂) := by
    -- Express every interval integral as setIntegral over Icc and apply Fubini on compact sets
    have hPsq : ∀ v : ℝ, ((‖P v‖ ^ 2 : ℝ) : ℂ) =
        ∫ t₁ in Set.Icc (-U) U, ∫ t₂ in Set.Icc (-U) U,
          g t₁ * conj (g t₂) * Complex.exp ((((t₁ - t₂) * v : ℝ) : ℂ) * I) := by
      intro v
      have h1 : ((‖P v‖ ^ 2 : ℝ) : ℂ) = P v * conj (P v) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [h1]
      have hPv : P v = ∫ t in Set.Icc (-U) U, g t * Complex.exp (((t * v : ℝ) : ℂ) * I) := by
        dsimp only [P]
        rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Icc_eq_integral_Ioc]
      have hcPv : conj (P v) = ∫ t in Set.Icc (-U) U, conj (g t) * Complex.exp (((-t * v : ℝ) : ℂ) * I) := by
        rw [hPv, ← integral_conj]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
        rw [map_mul, ← Complex.exp_conj]
        congr 1; congr 1
        simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
      rw [hcPv, hPv, ← MeasureTheory.integral_mul_const]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t₁ _ => ?_
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t₂ _ => ?_
      have hexp : Complex.exp (((t₁ * v : ℝ) : ℂ) * I) * Complex.exp (((-t₂ * v : ℝ) : ℂ) * I) =
          Complex.exp ((((t₁ - t₂) * v : ℝ) : ℂ) * I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc g t₁ * Complex.exp (((t₁ * v : ℝ) : ℂ) * I) *
            (conj (g t₂) * Complex.exp (((-t₂ * v : ℝ) : ℂ) * I))
          = g t₁ * conj (g t₂) * (Complex.exp (((t₁ * v : ℝ) : ℂ) * I) *
              Complex.exp (((-t₂ * v : ℝ) : ℂ) * I)) := by ring
        _ = g t₁ * conj (g t₂) * Complex.exp ((((t₁ - t₂) * v : ℝ) : ℂ) * I) := by rw [hexp]
    -- Rewrite both sides with setIntegral over Icc and apply Fubini twice
    let μ1 := volume.restrict (Set.Icc (-2 : ℝ) 2)
    let μ2 := volume.restrict (Set.Icc (-1 : ℝ) 1)
    let ν := volume.restrict (Set.Icc (-U) U)
    let F4 : (ℝ × ℝ) → (ℝ × ℝ) → ℂ := fun y t =>
      g t.1 * conj (g t.2) * Complex.exp ((((t.1 - t.2) * (v0 + y.1 - y.2) : ℝ) : ℂ) * I)
    have hF4_int : Integrable (Function.uncurry F4) ((μ1.prod μ2).prod (ν.prod ν)) := by
      rw [MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.prod_restrict,
        MeasureTheory.Measure.prod_restrict]
      have hcont : ContinuousOn (Function.uncurry F4)
          ((Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-1 : ℝ) 1) ×ˢ (Set.Icc (-U) U ×ˢ Set.Icc (-U) U)) := by
        have h1 : ContinuousOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => g p.2.1)
            ((Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-1 : ℝ) 1) ×ˢ (Set.Icc (-U) U ×ˢ Set.Icc (-U) U)) :=
          hg.comp (continuous_fst.comp continuous_snd).continuousOn fun p hp => hp.2.1
        have h2 : ContinuousOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => conj (g p.2.2))
            ((Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-1 : ℝ) 1) ×ˢ (Set.Icc (-U) U ×ˢ Set.Icc (-U) U)) :=
          Complex.continuous_conj.comp_continuousOn
            (hg.comp (continuous_snd.comp continuous_snd).continuousOn fun p hp => hp.2.2)
        have h3 : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
            Complex.exp ((((p.2.1 - p.2.2) * (v0 + p.1.1 - p.1.2) : ℝ) : ℂ) * I)) := by fun_prop
        exact (h1.mul h2).mul h3.continuousOn
      exact hcont.integrableOn_compact
        ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc))
    have hLHS : (((∫ y₂ in (-1 : ℝ)..1, ∫ y₁ in (-2 : ℝ)..2, ‖P (v0 + y₁ - y₂)‖ ^ 2 : ℝ) : ℂ)) =
        ∫ y, ∫ t, F4 y t ∂(ν.prod ν) ∂(μ1.prod μ2) := by
      have hstep : (((∫ y₂ in (-1 : ℝ)..1, ∫ y₁ in (-2 : ℝ)..2, ‖P (v0 + y₁ - y₂)‖ ^ 2 : ℝ) : ℂ)) =
          ∫ y₂, ∫ y₁, ∫ t, F4 (y₁, y₂) t ∂(ν.prod ν) ∂μ1 ∂μ2 := by
        rw [← intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le (by norm_num),
          ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y₂ _ => ?_
        rw [← intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le (by norm_num),
          ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y₁ _ => ?_
        rw [hPsq (v0 + y₁ - y₂)]
        have hint_t : Integrable (F4 (y₁, y₂)) (ν.prod ν) := by
          rw [MeasureTheory.Measure.prod_restrict]
          have h1 : ContinuousOn (fun t : ℝ × ℝ => g t.1) (Set.Icc (-U) U ×ˢ Set.Icc (-U) U) :=
            hg.comp continuous_fst.continuousOn fun t ht => ht.1
          have h2 : ContinuousOn (fun t : ℝ × ℝ => conj (g t.2)) (Set.Icc (-U) U ×ˢ Set.Icc (-U) U) :=
            Complex.continuous_conj.comp_continuousOn (hg.comp continuous_snd.continuousOn fun t ht => ht.2)
          have h3 : Continuous (fun t : ℝ × ℝ => Complex.exp ((((t.1 - t.2) * (v0 + y₁ - y₂) : ℝ) : ℂ) * I)) := by fun_prop
          exact ((h1.mul h2).mul h3.continuousOn).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
        exact (MeasureTheory.integral_prod (F4 (y₁, y₂)) hint_t).symm
      have hint_y : Integrable (fun y : ℝ × ℝ => ∫ t, F4 y t ∂(ν.prod ν)) (μ1.prod μ2) :=
        hF4_int.integral_prod_left
      exact hstep.trans (MeasureTheory.integral_prod_symm (fun y : ℝ × ℝ => ∫ t, F4 y t ∂(ν.prod ν)) hint_y).symm
    have hRHS : (∫ t₁ in (-U)..U, ∫ t₂ in (-U)..U, g t₁ * conj (g t₂) * Kker (t₁ - t₂)) =
        ∫ t, ∫ y, F4 y t ∂(μ1.prod μ2) ∂(ν.prod ν) := by
      have hK_eq : ∀ t : ℝ × ℝ, (∫ y, F4 y t ∂(μ1.prod μ2)) = g t.1 * conj (g t.2) * Kker (t.1 - t.2) := by
        intro t
        have hint_y : Integrable (fun y => F4 y t) (μ1.prod μ2) := by
          rw [MeasureTheory.Measure.prod_restrict]
          exact (by fun_prop : Continuous fun y : ℝ × ℝ => F4 y t).continuousOn.integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc)
        rw [MeasureTheory.integral_prod _ hint_y]
        have hfactor : ∀ y₁ y₂ : ℝ, F4 (y₁, y₂) t =
            (g t.1 * conj (g t.2) * Complex.exp ((((t.1 - t.2) * v0 : ℝ) : ℂ) * I)) *
            (Complex.exp ((((t.1 - t.2) * y₁ : ℝ) : ℂ) * I) *
             Complex.exp (((-(t.1 - t.2) * y₂ : ℝ) : ℂ) * I)) := by
          intro y₁ y₂
          dsimp only [F4]
          rw [mul_assoc (g t.1 * conj (g t.2)), ← Complex.exp_add, ← Complex.exp_add]
          congr 2; push_cast; ring
        simp_rw [hfactor, MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const]
        dsimp only [Kker, μ1, μ2]
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2),
          ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        ring
      have hint_RHS : Integrable (fun t => ∫ y, F4 y t ∂(μ1.prod μ2)) (ν.prod ν) :=
        hF4_int.integral_prod_right
      rw [MeasureTheory.integral_prod _ hint_RHS]
      simp_rw [hK_eq]
      rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t₁ _ => ?_
      rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    -- Fix clean LHS without unused rw
    rw [hLHS, hRHS, MeasureTheory.integral_integral_swap hF4_int]
  -- Step 4: Bound norm of RHS via Young's inequality + ∫ 1/(1+(t1-t2)^2) ≤ π
  have hRHS_bd : ‖∫ t₁ in (-U)..U, ∫ t₂ in (-U)..U, g t₁ * conj (g t₂) * Kker (t₁ - t₂)‖ ≤
      16 * Real.pi * ∫ t in (-U)..U, ‖g t‖ ^ 2 := by
    have hK_cont : Continuous Kker := by
      have hc1 : Continuous (fun s : ℝ => ∫ y₁ in (-2 : ℝ)..2, Complex.exp (((s * y₁ : ℝ) : ℂ) * I)) := by
        simpa [one_mul] using continuous_fejer_int (L := 2) (c := 1) (by norm_num)
      have hc2 : Continuous (fun s : ℝ => ∫ y₂ in (-1 : ℝ)..1, Complex.exp (((-s * y₂ : ℝ) : ℂ) * I)) := by
        simpa [neg_one_mul] using continuous_fejer_int (L := 1) (c := -1) (by norm_num)
      have hc0 : Continuous (fun s : ℝ => Complex.exp (((s * v0 : ℝ) : ℂ) * I)) := by fun_prop
      exact Continuous.mul (Continuous.mul hc0 hc1) hc2
    exact fejer_plancherel_rhs_bound hU hg Kker hK_cont hKker_bd
  -- Combine Step 2 + Step 3 + Step 4
  have hreal_bd : (∫ y₂ in (-1 : ℝ)..1, ∫ y₁ in (-2 : ℝ)..2, ‖P (v0 + y₁ - y₂)‖ ^ 2) ≤
      16 * Real.pi * ∫ t in (-U)..U, ‖g t‖ ^ 2 := by
    have hnn : 0 ≤ ∫ y₂ in (-1 : ℝ)..1, ∫ y₁ in (-2 : ℝ)..2, ‖P (v0 + y₁ - y₂)‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun y₂ _ =>
        intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
    calc (∫ y₂ in (-1 : ℝ)..1, ∫ y₁ in (-2 : ℝ)..2, ‖P (v0 + y₁ - y₂)‖ ^ 2)
        = ‖(((∫ y₂ in (-1 : ℝ)..1, ∫ y₁ in (-2 : ℝ)..2, ‖P (v0 + y₁ - y₂)‖ ^ 2 : ℝ) : ℂ))‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      _ = ‖∫ t₁ in (-U)..U, ∫ t₂ in (-U)..U, g t₁ * conj (g t₂) * Kker (t₁ - t₂)‖ := by rw [hswap_eq]
      _ ≤ 16 * Real.pi * ∫ t in (-U)..U, ‖g t‖ ^ 2 := hRHS_bd
  linarith

end

end Conjectures.TriangleLogSaving.SV3Aux
