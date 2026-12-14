import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.PrimeGridSoundness_P02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.PrimeGridTailCheck
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.TailPureGRH.MertensAndEulerFromCesaro

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.PrimeGridSharedValid (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators

open BuchstabSwitchingK2.SmoothExplicitFormula

open BuchstabSwitchingK2.TailPureGRH

theorem sum_pow_div_fact_le_exp {x : ℝ} (hx : 0 ≤ x) :
    ∀ N : ℕ, ∑ k ∈ Finset.range N, x ^ k / (Nat.factorial k : ℝ) ≤ Real.exp x
  | 0 => by simp [(Real.exp_pos x).le]
  | N + 1 => by
    let F : ℝ → ℝ := fun t => Real.exp t - ∑ k ∈ Finset.range (N + 1), t ^ k / (Nat.factorial k : ℝ)
    have hderiv : ∀ t : ℝ, HasDerivAt F
        (Real.exp t - ∑ k ∈ Finset.range N, t ^ k / (Nat.factorial k : ℝ)) t := by
      intro t
      have hsum : HasDerivAt (fun u : ℝ => ∑ k ∈ Finset.range (N + 1), u ^ k / (Nat.factorial k : ℝ))
          (∑ k ∈ Finset.range N, t ^ k / (Nat.factorial k : ℝ)) t := by
        have h1 : HasDerivAt (fun u : ℝ => ∑ k ∈ Finset.range (N + 1), u ^ k / (Nat.factorial k : ℝ))
            (∑ k ∈ Finset.range (N + 1), ((k : ℝ) * t ^ (k - 1)) / (Nat.factorial k : ℝ)) t := by
          simpa using HasDerivAt.fun_sum (u := Finset.range (N + 1)) fun k _ =>
            (hasDerivAt_pow k t).div_const (Nat.factorial k : ℝ)
        refine h1.congr_deriv ?_
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        field_simp [hk1]
      exact (Real.hasDerivAt_exp t).sub hsum
    have hmono : MonotoneOn F (Set.Icc 0 x) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
        (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
        (fun t _ => (hderiv t).hasDerivWithinAt)
        (fun t ht => ?_)
      have ht0 : 0 ≤ t := (interior_subset ht).1
      linarith [sum_pow_div_fact_le_exp ht0 N]
    have h0 : F 0 ≤ F x := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
    have hF0 : F 0 = 0 := by
      dsimp [F]
      rw [Real.exp_zero, Finset.sum_range_succ']
      simp
    dsimp [F] at h0 hF0
    linarith

theorem exp_le_sum_pow_div_fact_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ N : ℕ, Real.exp x ≤
      (∑ k ∈ Finset.range N, x ^ k / (Nat.factorial k : ℝ)) + 3 * x ^ N / (Nat.factorial N : ℝ)
  | 0 => by
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, mul_one,
      Nat.factorial_zero, Nat.cast_one, div_one]
    exact (Real.exp_le_exp.mpr hx1).trans (by linarith [Real.exp_one_lt_d9])
  | N + 1 => by
    let G : ℝ → ℝ := fun t =>
      (∑ k ∈ Finset.range (N + 1), t ^ k / (Nat.factorial k : ℝ)) +
        3 * t ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) - Real.exp t
    have hderiv : ∀ t : ℝ, HasDerivAt G
        ((∑ k ∈ Finset.range N, t ^ k / (Nat.factorial k : ℝ)) +
          3 * t ^ N / (Nat.factorial N : ℝ) - Real.exp t) t := by
      intro t
      have hsum : HasDerivAt (fun u : ℝ => ∑ k ∈ Finset.range (N + 1), u ^ k / (Nat.factorial k : ℝ))
          (∑ k ∈ Finset.range N, t ^ k / (Nat.factorial k : ℝ)) t := by
        have h1 : HasDerivAt (fun u : ℝ => ∑ k ∈ Finset.range (N + 1), u ^ k / (Nat.factorial k : ℝ))
            (∑ k ∈ Finset.range (N + 1), ((k : ℝ) * t ^ (k - 1)) / (Nat.factorial k : ℝ)) t := by
          simpa using HasDerivAt.fun_sum (u := Finset.range (N + 1)) fun k _ =>
            (hasDerivAt_pow k t).div_const (Nat.factorial k : ℝ)
        refine h1.congr_deriv ?_
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        field_simp [hk1]
      have hrem : HasDerivAt (fun u : ℝ => 3 * u ^ (N + 1) / (Nat.factorial (N + 1) : ℝ))
          (3 * t ^ N / (Nat.factorial N : ℝ)) t := by
        have h1 := ((hasDerivAt_pow (N + 1) t).const_mul (3 : ℝ)).div_const (Nat.factorial (N + 1) : ℝ)
        refine h1.congr_deriv ?_
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
        have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
        field_simp [hN1]
      exact (hsum.add hrem).sub (Real.hasDerivAt_exp t)
    have hmono : MonotoneOn G (Set.Icc 0 x) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
        (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
        (fun t _ => (hderiv t).hasDerivWithinAt)
        (fun t ht => ?_)
      have ht' := interior_subset ht
      linarith [exp_le_sum_pow_div_fact_add ht'.1 (ht'.2.trans hx1) N]
    have h0 : G 0 ≤ G x := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    have hG0 : G 0 = 0 := by
      dsimp [G]
      rw [Real.exp_zero, Finset.sum_range_succ']
      simp
    dsimp [G] at h0 hG0
    linarith

theorem log_one_add_le_deg5 {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 + t ^ 5 / 5 := by
  let g : ℝ → ℝ := fun u => (u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4 + u ^ 5 / 5) - Real.log (1 + u)
  have hderiv : ∀ u ∈ Set.Icc 0 t, HasDerivAt g (u ^ 5 / (1 + u)) u := by
    intro u hu
    have hu1 : 0 < 1 + u := by linarith [hu.1]
    have hpoly : HasDerivAt (fun v : ℝ => v - v ^ 2 / 2 + v ^ 3 / 3 - v ^ 4 / 4 + v ^ 5 / 5)
        (1 - u + u ^ 2 - u ^ 3 + u ^ 4) u := by
      have d1 := hasDerivAt_id u
      have d2 := (hasDerivAt_pow 2 u).div_const (2 : ℝ)
      have d3 := (hasDerivAt_pow 3 u).div_const (3 : ℝ)
      have d4 := (hasDerivAt_pow 4 u).div_const (4 : ℝ)
      have d5 := (hasDerivAt_pow 5 u).div_const (5 : ℝ)
      refine ((((d1.sub d2).add d3).sub d4).add d5).congr_deriv ?_
      ring
    have hlog : HasDerivAt (fun v : ℝ => Real.log (1 + v)) (1 / (1 + u)) u := by
      have h1 := ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).log hu1.ne'
      refine h1.congr_deriv ?_
      simp [one_div]
    refine (hpoly.sub hlog).congr_deriv ?_
    field_simp [hu1.ne']
    ring
  have hmono : MonotoneOn g (Set.Icc 0 t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
      (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hderiv u (interior_subset hu)).hasDerivWithinAt)
      (fun u hu => ?_)
    have hu' := interior_subset hu
    exact div_nonneg (pow_nonneg hu'.1 5) (by linarith [hu'.1])
  have h0 : g 0 ≤ g t := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hg0 : g 0 = 0 := by simp [g]
  dsimp [g] at h0 hg0
  linarith

private lemma exp_eighth_bounds :
    (113314845306682631680 : ℝ) / (M20 : ℝ) ≤ Real.exp (1 / 8 : ℝ) ∧
      Real.exp (1 / 8 : ℝ) ≤ (113314845306682631684 : ℝ) / (M20 : ℝ) := by
  have hlo := sum_pow_div_fact_le_exp (x := (1 / 8 : ℝ)) (by norm_num) 15
  have hhi := exp_le_sum_pow_div_fact_add (x := (1 / 8 : ℝ)) (by norm_num) (by norm_num) 15
  have hlo_num : (113314845306682631680 : ℝ) / (M20 : ℝ) ≤
      ∑ k ∈ Finset.range 15, (1 / 8 : ℝ) ^ k / (Nat.factorial k : ℝ) := by
    unfold M20; norm_num [Finset.sum_range_succ, Nat.factorial]
  have hhi_num : (∑ k ∈ Finset.range 15, (1 / 8 : ℝ) ^ k / (Nat.factorial k : ℝ)) +
      3 * (1 / 8 : ℝ) ^ 15 / (Nat.factorial 15 : ℝ) ≤
      (113314845306682631684 : ℝ) / (M20 : ℝ) := by
    unfold M20; norm_num [Finset.sum_range_succ, Nat.factorial]
  exact ⟨hlo_num.trans hlo, hhi.trans hhi_num⟩

private lemma exp_quarter_bounds :
    (128402541668774148400 : ℝ) / (M20 : ℝ) ≤ Real.exp (1 / 4 : ℝ) ∧
      Real.exp (1 / 4 : ℝ) ≤ (128402541668774148410 : ℝ) / (M20 : ℝ) := by
  rcases exp_eighth_bounds with ⟨hlo, hhi⟩
  have hsq : Real.exp (1 / 4 : ℝ) = Real.exp (1 / 8 : ℝ) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; norm_num
  rw [hsq]
  constructor
  · exact le_trans (by unfold M20; norm_num) (pow_le_pow_left₀ (by unfold M20; positivity) hlo 2)
  · exact le_trans (pow_le_pow_left₀ (Real.exp_pos _).le hhi 2) (by unfold M20; norm_num)

lemma exp_half_bounds :
    (164872127070012814666 : ℝ) / (M20 : ℝ) ≤ Real.exp (1 / 2 : ℝ) ∧
      Real.exp (1 / 2 : ℝ) ≤ (E2_HI : ℝ) / (M20 : ℝ) := by
  rcases exp_quarter_bounds with ⟨hlo, hhi⟩
  have hsq : Real.exp (1 / 2 : ℝ) = Real.exp (1 / 4 : ℝ) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; norm_num
  rw [hsq]
  constructor
  · exact le_trans (by unfold M20; norm_num) (pow_le_pow_left₀ (by unfold M20; positivity) hlo 2)
  · exact le_trans (pow_le_pow_left₀ (Real.exp_pos _).le hhi 2) (by unfold E2_HI M20; norm_num)

private lemma exp_one_bounds :
    (271828182845904523473 : ℝ) / (M20 : ℝ) ≤ Real.exp 1 ∧
      Real.exp 1 ≤ (E1_HI : ℝ) / (M20 : ℝ) := by
  rcases exp_half_bounds with ⟨hlo, hhi⟩
  have hsq : Real.exp (1 : ℝ) = Real.exp (1 / 2 : ℝ) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; norm_num
  rw [hsq]
  constructor
  · exact le_trans (by unfold M20; norm_num) (pow_le_pow_left₀ (by unfold M20; positivity) hlo 2)
  · exact le_trans (pow_le_pow_left₀ (Real.exp_pos _).le hhi 2) (by unfold E1_HI E2_HI M20; norm_num)

theorem exp_one_le_E1_HI : Real.exp (1 : ℝ) ≤ (E1_HI : ℝ) / (M20 : ℝ) := exp_one_bounds.2

theorem exp_half_le_E2_HI : Real.exp (1 / 2 : ℝ) ≤ (E2_HI : ℝ) / (M20 : ℝ) := exp_half_bounds.2

theorem one_sub_exp_neg_one_le :
    1 - Real.exp (-1 : ℝ) ≤ (ONE_M_EM1_HI : ℝ) / (M20 : ℝ) := by
  have hhi := exp_one_bounds.2
  rw [Real.exp_neg]
  have hinv : ((E1_HI : ℝ) / (M20 : ℝ))⁻¹ ≤ (Real.exp 1)⁻¹ :=
    inv_anti₀ (Real.exp_pos 1) hhi
  have hnum : 1 - ((E1_HI : ℝ) / (M20 : ℝ))⁻¹ ≤ (ONE_M_EM1_HI : ℝ) / (M20 : ℝ) := by
    unfold E1_HI ONE_M_EM1_HI M20; norm_num
  linarith

theorem one_sub_exp_neg_half_le :
    1 - Real.exp (-(1 / 2 : ℝ)) ≤ (ONE_M_EM2_HI : ℝ) / (M20 : ℝ) := by
  have hhi := exp_half_bounds.2
  rw [Real.exp_neg]
  have hinv : ((E2_HI : ℝ) / (M20 : ℝ))⁻¹ ≤ (Real.exp (1 / 2 : ℝ))⁻¹ :=
    inv_anti₀ (Real.exp_pos _) hhi
  have hnum : 1 - ((E2_HI : ℝ) / (M20 : ℝ))⁻¹ ≤ (ONE_M_EM2_HI : ℝ) / (M20 : ℝ) := by
    unfold E2_HI ONE_M_EM2_HI M20; norm_num
  linarith

theorem exp_neg_quarter_le :
    Real.exp (-(1 / 4 : ℝ)) ≤ (EM4_1_HI : ℝ) / (M20 : ℝ) := by
  have hlo := exp_quarter_bounds.1
  rw [Real.exp_neg]
  have hinv : (Real.exp (1 / 4 : ℝ))⁻¹ ≤ ((128402541668774148400 : ℝ) / (M20 : ℝ))⁻¹ :=
    inv_anti₀ (by unfold M20; positivity) hlo
  exact hinv.trans (by unfold EM4_1_HI M20; norm_num)

theorem exp_neg_eighth_le :
    Real.exp (-(1 / 8 : ℝ)) ≤ (EM4_2_HI : ℝ) / (M20 : ℝ) := by
  have hlo := exp_eighth_bounds.1
  rw [Real.exp_neg]
  have hinv : (Real.exp (1 / 8 : ℝ))⁻¹ ≤ ((113314845306682631680 : ℝ) / (M20 : ℝ))⁻¹ :=
    inv_anti₀ (by unfold M20; positivity) hlo
  exact hinv.trans (by unfold EM4_2_HI M20; norm_num)

lemma rpow_le_of_pow_le_sh {a b : ℝ} {n : ℕ} (hb : 0 ≤ b) (hn : n ≠ 0)
    (hpow : a ^ n ≤ b ^ n) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  exact not_lt_of_ge hpow (pow_lt_pow_left₀ hlt hb hn)

theorem exp_19_gt_178482300 : (178482300 : ℝ) < Real.exp (19 : ℝ) := by
  have he1 : (271828182845 / 100000000000 : ℝ) ≤ Real.exp 1 :=
    le_trans (by unfold M20; norm_num) exp_one_bounds.1
  have he2 : (738905609888 / 100000000000 : ℝ) ≤ Real.exp 2 := by
    have h : Real.exp 2 = Real.exp 1 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
    rw [h]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he1 2)
  have he4 : (5459815003239 / 100000000000 : ℝ) ≤ Real.exp 4 := by
    have h : Real.exp 4 = Real.exp 2 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
    rw [h]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he2 2)
  have he8 : (29809579869593 / 10000000000 : ℝ) ≤ Real.exp 8 := by
    have h : Real.exp 8 = Real.exp 4 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
    rw [h]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he4 2)
  have he16 : (88861105200 / 10000 : ℝ) ≤ Real.exp 16 := by
    have h : Real.exp 16 = Real.exp 8 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
    rw [h]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he8 2)
  have he18 : (65659969 : ℝ) ≤ Real.exp 18 := by
    have h : Real.exp 18 = Real.exp 16 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    rw [h]; exact le_trans (by norm_num) (mul_le_mul he16 he2 (by norm_num) (Real.exp_pos _).le)
  have he19 : Real.exp 19 = Real.exp 18 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [he19]
  exact lt_of_lt_of_le (by norm_num) (mul_le_mul he18 he1 (by norm_num) (Real.exp_pos _).le)

lemma exp_11_le_60000 : Real.exp 11 ≤ (60000 : ℝ) := by
  have he1 : Real.exp 1 ≤ 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
  have he2 : Real.exp 2 ≤ 739 / 100 := by
    have h : Real.exp 2 = Real.exp 1 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
    rw [h]; exact (pow_le_pow_left₀ (Real.exp_pos _).le he1 2).trans (by norm_num)
  have he4 : Real.exp 4 ≤ 5462 / 100 := by
    have h : Real.exp 4 = Real.exp 2 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
    rw [h]; exact (pow_le_pow_left₀ (Real.exp_pos _).le he2 2).trans (by norm_num)
  have he8 : Real.exp 8 ≤ 2984 := by
    have h : Real.exp 8 = Real.exp 4 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
    rw [h]; exact (pow_le_pow_left₀ (Real.exp_pos _).le he4 2).trans (by norm_num)
  have he10 : Real.exp 10 ≤ 22052 := by
    have h : Real.exp 10 = Real.exp 8 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    rw [h]; exact (mul_le_mul he8 he2 (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  have h11 : Real.exp 11 = Real.exp 10 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [h11]
  exact (mul_le_mul he10 he1 (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

lemma exp_18_le_178000000 : Real.exp 18 ≤ (178000000 : ℝ) := by
  have he1 : Real.exp 1 ≤ 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
  have he2 : Real.exp 2 ≤ 739 / 100 := by
    have h : Real.exp 2 = Real.exp 1 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
    rw [h]; exact (pow_le_pow_left₀ (Real.exp_pos _).le he1 2).trans (by norm_num)
  have he4 : Real.exp 4 ≤ 5462 / 100 := by
    have h : Real.exp 4 = Real.exp 2 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
    rw [h]; exact (pow_le_pow_left₀ (Real.exp_pos _).le he2 2).trans (by norm_num)
  have he8 : Real.exp 8 ≤ 2984 := by
    have h : Real.exp 8 = Real.exp 4 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
    rw [h]; exact (pow_le_pow_left₀ (Real.exp_pos _).le he4 2).trans (by norm_num)
  have he16 : Real.exp 16 ≤ 8905000 := by
    have h : Real.exp 16 = Real.exp 8 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
    rw [h]; exact (pow_le_pow_left₀ (Real.exp_pos _).le he8 2).trans (by norm_num)
  have h18 : Real.exp 18 = Real.exp 16 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
  rw [h18]
  exact (mul_le_mul he16 he2 (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

theorem abs_cesaroPsi1_sub_half_sq_sharp_17e7
    (hGRH : CitedPremises.UpstreamGRHPremise) {x : ℝ} (hx : (170000000 : ℝ) ≤ x) :
    |cesaroPsi1 x - (1 / 2) * x ^ 2| ≤ (302 / 1000 : ℝ) * x ^ (3 / 2 : ℝ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hbase := abs_cesaroPsi1_sub_half_sq_sharp_of_grh hGRH hx_pos
  have hsqrt_ge : (13000 : ℝ) ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) hx_pos.le]; norm_num; linarith
  have hx32 : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx_pos.le (by norm_num)]; norm_num
  rw [hx32] at hbase ⊢
  have h1 : 25 * x ≤ (193 / 100000 : ℝ) * (x * Real.sqrt x) := by nlinarith
  have h2 : 24 * Real.sqrt x ≤ (7 / 100000 : ℝ) * (x * Real.sqrt x) := by
    have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    nlinarith
  linarith

theorem abs_chebyshev_psi_sub_le_sharp_of_grh
    (hGRH : CitedPremises.UpstreamGRHPremise) {x : ℝ} (hx : Real.exp (19 : ℝ) ≤ x) :
    |Chebyshev.psi x - x| ≤ (112 / 100 : ℝ) * x ^ (3 / 4 : ℝ) := by
  have hx178 : (178482300 : ℝ) ≤ x := le_trans exp_19_gt_178482300.le hx
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx178
  set r : ℝ := x ^ (3 / 4 : ℝ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hx_pos _
  set h : ℝ := (11 / 10 : ℝ) * r
  have hh_pos : 0 < h := by positivity
  have hr_le : r ≤ (1 / 115 : ℝ) * x := by
    refine rpow_le_of_pow_le_sh (n := 4) (by positivity) (by norm_num) ?_
    have hl : r ^ (4 : ℕ) = x ^ (3 : ℕ) := by
      dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    have hr4 : ((1 / 115 : ℝ) * x) ^ (4 : ℕ) = (1 / 115 : ℝ) ^ (4 : ℕ) * x ^ (4 : ℕ) := by ring
    rw [hl, hr4]
    have h1 : (1 : ℝ) ≤ (1 / 115 : ℝ) ^ (4 : ℕ) * x := by nlinarith
    have hx3 : 0 ≤ x ^ (3 : ℕ) := pow_nonneg hx_pos.le 3
    calc x ^ (3 : ℕ) = 1 * x ^ (3 : ℕ) := (one_mul _).symm
      _ ≤ ((1 / 115 : ℝ) ^ (4 : ℕ) * x) * x ^ (3 : ℕ) := mul_le_mul_of_nonneg_right h1 hx3
      _ = (1 / 115 : ℝ) ^ (4 : ℕ) * x ^ (4 : ℕ) := by ring
  have hh_le : h ≤ (1 / 100 : ℝ) * x := by dsimp [h]; linarith
  have hhx : h ≤ x := by linarith
  have hxm_ge : (170000000 : ℝ) ≤ x - h := by linarith
  have hxp_ge : (170000000 : ℝ) ≤ x + h := by linarith
  have hx_ge : (170000000 : ℝ) ≤ x := by linarith
  rcases cesaroPsi1_diff_bounds hh_pos.le hhx with ⟨hd_lo, hd_hi⟩
  have hb_x := abs_le.mp (abs_cesaroPsi1_sub_half_sq_sharp_17e7 hGRH hx_ge)
  have hb_xm := abs_le.mp (abs_cesaroPsi1_sub_half_sq_sharp_17e7 hGRH hxm_ge)
  have hb_xp := abs_le.mp (abs_cesaroPsi1_sub_half_sq_sharp_17e7 hGRH hxp_ge)
  have hr_sq : r * r = x ^ (3 / 2 : ℝ) := by
    dsimp [r]; rw [← Real.rpow_add hx_pos]; congr 1; norm_num
  have hxm_32 : (x - h) ^ (3 / 2 : ℝ) ≤ x ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have hxp_32 : (x + h) ^ (3 / 2 : ℝ) ≤ (1016 / 1000 : ℝ) * x ^ (3 / 2 : ℝ) := by
    have hc : (101 / 100 : ℝ) ^ (3 / 2 : ℝ) ≤ 1016 / 1000 := by
      refine rpow_le_of_pow_le_sh (n := 2) (by norm_num) (by norm_num) ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    calc (x + h) ^ (3 / 2 : ℝ)
        ≤ ((101 / 100 : ℝ) * x) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = (101 / 100 : ℝ) ^ (3 / 2 : ℝ) * x ^ (3 / 2 : ℝ) := Real.mul_rpow (by norm_num) hx_pos.le
      _ ≤ (1016 / 1000 : ℝ) * x ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hx_pos.le _)
  have hub_mul : h * (Chebyshev.psi x - x) ≤ h * ((112 / 100 : ℝ) * r) := by
    have h1 : h * Chebyshev.psi x ≤
        ((1 / 2) * (x + h) ^ 2 + (302 / 1000 : ℝ) * (x + h) ^ (3 / 2 : ℝ)) -
          ((1 / 2) * x ^ 2 - (302 / 1000 : ℝ) * x ^ (3 / 2 : ℝ)) := by linarith [hb_xp.2, hb_x.1]
    have h2 : ((1 / 2) * (x + h) ^ 2 + (302 / 1000 : ℝ) * (x + h) ^ (3 / 2 : ℝ)) -
        ((1 / 2) * x ^ 2 - (302 / 1000 : ℝ) * x ^ (3 / 2 : ℝ)) ≤
        h * x + (1 / 2) * h ^ 2 + (302 / 1000 : ℝ) * ((2016 / 1000 : ℝ) * (r * r)) := by
      rw [← hr_sq] at hxp_32 ⊢; linarith
    dsimp [h] at h1 h2 ⊢; nlinarith
  have hlb_mul : h * (-(112 / 100 : ℝ) * r) ≤ h * (Chebyshev.psi x - x) := by
    have h1 : ((1 / 2) * x ^ 2 - (302 / 1000 : ℝ) * x ^ (3 / 2 : ℝ)) -
        ((1 / 2) * (x - h) ^ 2 + (302 / 1000 : ℝ) * (x - h) ^ (3 / 2 : ℝ)) ≤
        h * Chebyshev.psi x := by linarith [hb_x.1, hb_xm.2]
    have h2 : h * x - (1 / 2) * h ^ 2 - (604 / 1000 : ℝ) * (r * r) ≤
        ((1 / 2) * x ^ 2 - (302 / 1000 : ℝ) * x ^ (3 / 2 : ℝ)) -
          ((1 / 2) * (x - h) ^ 2 + (302 / 1000 : ℝ) * (x - h) ^ (3 / 2 : ℝ)) := by
      rw [← hr_sq] at hxm_32 ⊢; linarith
    dsimp [h] at h1 h2 ⊢; nlinarith
  rw [abs_le]
  exact ⟨by simpa [neg_mul] using le_of_mul_le_mul_left hlb_mul hh_pos,
    le_of_mul_le_mul_left hub_mul hh_pos⟩

private lemma abs_theta_sub_psi_le_18_sqrt (x : ℝ) :
    |Chebyshev.theta x - Chebyshev.psi x| ≤ 18 * Real.sqrt x := by
  have htheta_eq : CitedPremises.smoothedThetaAll (fun _ => (1 : ℝ)) x = Chebyshev.theta x := by
    unfold CitedPremises.smoothedThetaAll Chebyshev.theta
    have hfilt : (Finset.range (Nat.floor x + 1)).filter Nat.Prime =
        (Finset.Ioc 0 (Nat.floor x)).filter Nat.Prime := by
      ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      exact ⟨fun ⟨hlt, hpr⟩ => ⟨⟨hpr.pos, Nat.lt_succ_iff.mp hlt⟩, hpr⟩,
        fun ⟨⟨_, hle⟩, hpr⟩ => ⟨Nat.lt_succ_iff.mpr hle, hpr⟩⟩
    rw [hfilt]; exact Finset.sum_congr rfl fun _ _ => mul_one _
  have hpsi_eq : smoothedPsiAll (fun _ => (1 : ℝ)) x = Chebyshev.psi x := by
    unfold smoothedPsiAll Chebyshev.psi
    refine Finset.sum_congr ?_ fun _ _ => mul_one _
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; lia
  have hdiff := abs_smoothedThetaAll_sub_psi_le (Φ := fun _ => (1 : ℝ)) (Φ_max := 1)
    (fun _ => zero_le_one) (fun _ => le_rfl) zero_le_one x
  simpa [htheta_eq, hpsi_eq, mul_one] using hdiff

theorem abs_chebyshev_theta_sub_le_sharp_of_grh
    (hGRH : CitedPremises.UpstreamGRHPremise) {x : ℝ} (hx : Real.exp (19 : ℝ) ≤ x) :
    |Chebyshev.theta x - x| ≤ (32 / 25 : ℝ) * x ^ (3 / 4 : ℝ) := by
  have hx178 : (178482300 : ℝ) ≤ x := le_trans exp_19_gt_178482300.le hx
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx178
  have hsqrt_le : Real.sqrt x ≤ (1 / 115 : ℝ) * x ^ (3 / 4 : ℝ) := by
    refine rpow_le_of_pow_le_sh (n := 4) (by positivity) (by norm_num) ?_
    have hl : (Real.sqrt x) ^ (4 : ℕ) = x ^ (2 : ℕ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    have hr : ((1 / 115 : ℝ) * x ^ (3 / 4 : ℝ)) ^ (4 : ℕ) =
        (1 / 115 : ℝ) ^ (4 : ℕ) * x ^ (3 : ℕ) := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx_pos.le]; norm_num
    rw [hl, hr]
    have h1 : (1 : ℝ) ≤ (1 / 115 : ℝ) ^ (4 : ℕ) * x := by nlinarith
    have hx2 : 0 ≤ x ^ (2 : ℕ) := sq_nonneg x
    calc x ^ (2 : ℕ) = 1 * x ^ (2 : ℕ) := (one_mul _).symm
      _ ≤ ((1 / 115 : ℝ) ^ (4 : ℕ) * x) * x ^ (2 : ℕ) := mul_le_mul_of_nonneg_right h1 hx2
      _ = (1 / 115 : ℝ) ^ (4 : ℕ) * x ^ (3 : ℕ) := by ring
  have hpsi := abs_chebyshev_psi_sub_le_sharp_of_grh hGRH hx
  have hdiff := abs_theta_sub_psi_le_18_sqrt x
  have htri : |Chebyshev.theta x - x| ≤
      |Chebyshev.theta x - Chebyshev.psi x| + |Chebyshev.psi x - x| := abs_sub_le _ _ _
  linarith [Real.rpow_nonneg hx_pos.le (3 / 4 : ℝ)]

theorem abs_chebyshev_theta_sub_le_sharp_110_of_grh
    (hGRH : CitedPremises.UpstreamGRHPremise) {x : ℝ} (hx : Real.exp (110 : ℝ) ≤ x) :
    |Chebyshev.theta x - x| ≤ (6 / 5 : ℝ) * x ^ (3 / 4 : ℝ) := by
  have hx19 : Real.exp (19 : ℝ) ≤ x := (Real.exp_le_exp.mpr (by norm_num)).trans hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 110) hx
  have h1000 : (1000 : ℝ) ^ (4 : ℕ) ≤ x := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (1000 : ℝ) ^ (4 : ℕ) ≤ (2 : ℝ) ^ (110 : ℕ) := by norm_num
    have he110 : (Real.exp 1) ^ (110 : ℕ) = Real.exp (110 : ℝ) := by rw [← Real.exp_nat_mul]; norm_num
    exact hpow.trans (((pow_le_pow_left₀ (by norm_num) he 110).trans_eq he110).trans hx)
  have hsqrt_le : Real.sqrt x ≤ (1 / 1000 : ℝ) * x ^ (3 / 4 : ℝ) := by
    refine rpow_le_of_pow_le_sh (n := 4) (by positivity) (by norm_num) ?_
    have hl : (Real.sqrt x) ^ (4 : ℕ) = x ^ (2 : ℕ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    have hr : ((1 / 1000 : ℝ) * x ^ (3 / 4 : ℝ)) ^ (4 : ℕ) =
        (1 / 1000 : ℝ) ^ (4 : ℕ) * x ^ (3 : ℕ) := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx_pos.le]; norm_num
    rw [hl, hr]
    have h1 : (1 : ℝ) ≤ (1 / 1000 : ℝ) ^ (4 : ℕ) * x := by nlinarith
    have hx2 : 0 ≤ x ^ (2 : ℕ) := sq_nonneg x
    calc x ^ (2 : ℕ) = 1 * x ^ (2 : ℕ) := (one_mul _).symm
      _ ≤ ((1 / 1000 : ℝ) ^ (4 : ℕ) * x) * x ^ (2 : ℕ) := mul_le_mul_of_nonneg_right h1 hx2
      _ = (1 / 1000 : ℝ) ^ (4 : ℕ) * x ^ (3 : ℕ) := by ring
  have hpsi := abs_chebyshev_psi_sub_le_sharp_of_grh hGRH hx19
  have hdiff := abs_theta_sub_psi_le_18_sqrt x
  have htri : |Chebyshev.theta x - x| ≤
      |Chebyshev.theta x - Chebyshev.psi x| + |Chebyshev.psi x - x| := abs_sub_le _ _ _
  linarith [Real.rpow_nonneg hx_pos.le (3 / 4 : ℝ)]

theorem oddPrimeBinCount_bounds_sharp_of_grh
    (hGRH : CitedPremises.UpstreamGRHPremise) {lo hi : ℝ}
    (hlo : 19 ≤ lo) (hle : lo ≤ hi) :
    (Real.exp hi - Real.exp lo - (32 / 25 : ℝ) * Real.exp ((3 / 4 : ℝ) * hi) -
        (32 / 25 : ℝ) * Real.exp ((3 / 4 : ℝ) * lo)) / hi ≤ (oddPrimeBinCount lo hi : ℝ) ∧
      (oddPrimeBinCount lo hi : ℝ) ≤
        (Real.exp hi - Real.exp lo + (32 / 25 : ℝ) * Real.exp ((3 / 4 : ℝ) * hi) +
          (32 / 25 : ℝ) * Real.exp ((3 / 4 : ℝ) * lo)) / lo := by
  have hb_lo := abs_chebyshev_theta_sub_le_sharp_of_grh hGRH (Real.exp_le_exp.mpr hlo)
  have hb_hi := abs_chebyshev_theta_sub_le_sharp_of_grh hGRH (Real.exp_le_exp.mpr (hlo.trans hle))
  rw [← Real.exp_mul, mul_comm lo] at hb_lo
  rw [← Real.exp_mul, mul_comm hi] at hb_hi
  exact oddPrimeBinCount_bounds_of_theta (by linarith) hle hb_lo hb_hi

theorem oddPrimeBinCount_le_sharp_110_of_grh
    (hGRH : CitedPremises.UpstreamGRHPremise) {lo hi : ℝ}
    (hlo : 110 ≤ lo) (hle : lo ≤ hi) :
    (oddPrimeBinCount lo hi : ℝ) ≤
      (Real.exp hi - Real.exp lo + (6 / 5 : ℝ) * Real.exp ((3 / 4 : ℝ) * hi) +
        (6 / 5 : ℝ) * Real.exp ((3 / 4 : ℝ) * lo)) / lo := by
  have hb_lo := abs_chebyshev_theta_sub_le_sharp_110_of_grh hGRH (Real.exp_le_exp.mpr hlo)
  have hb_hi := abs_chebyshev_theta_sub_le_sharp_110_of_grh hGRH (Real.exp_le_exp.mpr (hlo.trans hle))
  rw [← Real.exp_mul, mul_comm lo] at hb_lo
  rw [← Real.exp_mul, mul_comm hi] at hb_hi
  exact (oddPrimeBinCount_bounds_of_theta (by linarith) hle hb_lo hb_hi).2

private noncomputable def R_psi1_sh (m : ℕ) : ℝ :=
  cesaroPsi1 (m : ℝ) - (1 / 2 : ℝ) * (m : ℝ) ^ 2

private lemma cesaroPsi1_nat_succ_sub_sh (k : ℕ) :
    cesaroPsi1 ((k + 1 : ℕ) : ℝ) - cesaroPsi1 (k : ℝ) =
      ∑ n ∈ Finset.Icc 1 k, ArithmeticFunction.vonMangoldt n := by
  unfold cesaroPsi1
  rw [Nat.floor_natCast, Nat.floor_natCast, Finset.sum_Icc_succ_top (by lia : 1 ≤ k + 1)]
  have htop : ArithmeticFunction.vonMangoldt (k + 1) * (((k + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) = 0 := by ring
  rw [htop, add_zero, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  push_cast; ring

private lemma R_psi1_sh_second_diff {m : ℕ} (hm : 1 ≤ m) :
    R_psi1_sh (m + 1) - 2 * R_psi1_sh m + R_psi1_sh (m - 1) =
      ArithmeticFunction.vonMangoldt m - 1 := by
  have hd1 := cesaroPsi1_nat_succ_sub_sh m
  have hd2 := cesaroPsi1_nat_succ_sub_sh (m - 1)
  rw [show m - 1 + 1 = m by lia] at hd2
  have hpsi : cesaroPsi1 ((m + 1 : ℕ) : ℝ) - 2 * cesaroPsi1 (m : ℝ) +
      cesaroPsi1 ((m - 1 : ℕ) : ℝ) = ArithmeticFunction.vonMangoldt m := by
    have hdiff : (∑ n ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt n) -
        (∑ n ∈ Finset.Icc 1 (m - 1), ArithmeticFunction.vonMangoldt n) =
        ArithmeticFunction.vonMangoldt m := by
      have hm_eq : m = (m - 1) + 1 := by lia
      conv_lhs => arg 1; rw [hm_eq, Finset.sum_Icc_succ_top (by lia)]
      rw [← hm_eq, add_sub_cancel_left]
    linarith
  dsimp [R_psi1_sh]
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
  have hquad : (1 / 2 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 - 2 * ((1 / 2 : ℝ) * (m : ℝ) ^ 2) +
      (1 / 2 : ℝ) * ((m - 1 : ℕ) : ℝ) ^ 2 = 1 := by rw [hcast]; push_cast; ring
  linarith

theorem discrete_wronskian_sum_gen {A₀ B₁ : ℕ} (hA₀ : 1 ≤ A₀) (hAB : A₀ ≤ B₁)
    (ϕ : ℕ → ℝ) (h0_prev : ϕ (A₀ - 1) = 0) (h0_lo : ϕ A₀ = 0)
    (h0_hi : ϕ B₁ = 0) (h0_next : ϕ (B₁ + 1) = 0) :
    ∑ m ∈ Finset.Icc A₀ B₁, ϕ m * ArithmeticFunction.vonMangoldt m =
      ∑ m ∈ Finset.Icc A₀ B₁, ϕ m +
        ∑ m ∈ Finset.Icc A₀ B₁, R_psi1_sh m * (ϕ (m + 1) - 2 * ϕ m + ϕ (m - 1)) := by
  let W : ℕ → ℝ := fun k => ϕ k * R_psi1_sh (k + 1) - ϕ (k + 1) * R_psi1_sh k
  have hstep : ∀ m ∈ Finset.Icc A₀ B₁,
      W m - W (m - 1) =
        ϕ m * (R_psi1_sh (m + 1) - 2 * R_psi1_sh m + R_psi1_sh (m - 1)) -
          R_psi1_sh m * (ϕ (m + 1) - 2 * ϕ m + ϕ (m - 1)) := by
    intro m hm
    have hm1 : 1 ≤ m := le_trans hA₀ (Finset.mem_Icc.mp hm).1
    dsimp [W]; rw [show m - 1 + 1 = m by lia]; ring
  have htel : ∑ m ∈ Finset.Icc A₀ B₁, (W m - W (m - 1)) = W B₁ - W (A₀ - 1) := by
    have hbij : ∑ m ∈ Finset.Icc A₀ B₁, (W m - W (m - 1)) =
        ∑ k ∈ Finset.Ico (A₀ - 1) B₁, (W (k + 1) - W k) := by
      refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_Ico]; lia
      · intro m₁ hm₁ m₂ hm₂ heq; rw [Finset.mem_Icc] at hm₁ hm₂; lia
      · intro k hk; rw [Finset.mem_Ico] at hk; exact ⟨k + 1, Finset.mem_Icc.mpr (by lia), by lia⟩
      · intro m hm; rw [Finset.mem_Icc] at hm; rw [show m - 1 + 1 = m by lia]
    rw [hbij, Finset.sum_Ico_eq_sub _ (by lia), Finset.sum_range_sub, Finset.sum_range_sub]; ring
  have hWB : W B₁ = 0 := by dsimp [W]; rw [h0_hi, h0_next]; ring
  have hWA : W (A₀ - 1) = 0 := by dsimp [W]; rw [h0_prev, show A₀ - 1 + 1 = A₀ by lia, h0_lo]; ring
  have hzero : ∑ m ∈ Finset.Icc A₀ B₁,
      (ϕ m * (ArithmeticFunction.vonMangoldt m - 1) -
        R_psi1_sh m * (ϕ (m + 1) - 2 * ϕ m + ϕ (m - 1))) = 0 := by
    calc ∑ m ∈ Finset.Icc A₀ B₁,
          (ϕ m * (ArithmeticFunction.vonMangoldt m - 1) -
            R_psi1_sh m * (ϕ (m + 1) - 2 * ϕ m + ϕ (m - 1)))
        = ∑ m ∈ Finset.Icc A₀ B₁, (W m - W (m - 1)) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [hstep m hm, R_psi1_sh_second_diff (le_trans hA₀ (Finset.mem_Icc.mp hm).1)]
      _ = 0 := by rw [htel, hWB, hWA, sub_zero]
  rw [Finset.sum_sub_distrib] at hzero
  have hsub : ∑ m ∈ Finset.Icc A₀ B₁, ϕ m * (ArithmeticFunction.vonMangoldt m - 1) =
      (∑ m ∈ Finset.Icc A₀ B₁, ϕ m * ArithmeticFunction.vonMangoldt m) -
        ∑ m ∈ Finset.Icc A₀ B₁, ϕ m := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  linarith

noncomputable def trapezoidWeight (A₀ A B B₁ : ℕ) (m : ℕ) : ℝ :=
  if m ≤ A₀ then 0
  else if m < A then ((m - A₀ : ℕ) : ℝ) / ((A - A₀ : ℕ) : ℝ)
  else if m ≤ B then 1
  else if m < B₁ then ((B₁ - m : ℕ) : ℝ) / ((B₁ - B : ℕ) : ℝ)
  else 0

lemma trapezoidWeight_bounds {A₀ A B B₁ : ℕ} (h1 : A₀ < A) (_h2 : A ≤ B) (h3 : B < B₁)
    (m : ℕ) : 0 ≤ trapezoidWeight A₀ A B B₁ m ∧ trapezoidWeight A₀ A B B₁ m ≤ 1 := by
  unfold trapezoidWeight
  split_ifs with c1 c2 c3 c4
  · exact ⟨le_rfl, zero_le_one⟩
  · refine ⟨by positivity, (div_le_one (by exact_mod_cast (show 0 < A - A₀ by lia))).mpr ?_⟩
    exact_mod_cast (show m - A₀ ≤ A - A₀ by lia)
  · exact ⟨zero_le_one, le_rfl⟩
  · refine ⟨by positivity, (div_le_one (by exact_mod_cast (show 0 < B₁ - B by lia))).mpr ?_⟩
    exact_mod_cast (show B₁ - m ≤ B₁ - B by lia)
  · exact ⟨le_rfl, zero_le_one⟩

lemma trapezoidWeight_eq_one {A₀ A B B₁ m : ℕ} (h1 : A₀ < A) (hmA : A ≤ m) (hmB : m ≤ B) :
    trapezoidWeight A₀ A B B₁ m = 1 := by
  unfold trapezoidWeight
  have c1 : ¬ m ≤ A₀ := by lia
  have c2 : ¬ m < A := by lia
  simp only [c1, c2, hmB, ↓reduceIte]

lemma trapezoidWeight_zero_of_le {A₀ A B B₁ m : ℕ} (hm : m ≤ A₀) :
    trapezoidWeight A₀ A B B₁ m = 0 := by
  unfold trapezoidWeight; simp only [hm, ↓reduceIte]

lemma trapezoidWeight_zero_of_ge {A₀ A B B₁ m : ℕ} (h1 : A₀ < A) (h2 : A ≤ B) (h3 : B < B₁)
    (hm : B₁ ≤ m) : trapezoidWeight A₀ A B B₁ m = 0 := by
  unfold trapezoidWeight
  have c1 : ¬ m ≤ A₀ := by lia
  have c2 : ¬ m < A := by lia
  have c3 : ¬ m ≤ B := by lia
  have c4 : ¬ m < B₁ := by lia
  simp only [c1, c2, c3, c4, ↓reduceIte]

private lemma trapezoidWeight_succ_sub {A₀ A B B₁ : ℕ} (h1 : A₀ < A) (h2 : A ≤ B) (h3 : B < B₁)
    (k : ℕ) :
    trapezoidWeight A₀ A B B₁ (k + 1) - trapezoidWeight A₀ A B B₁ k =
      (if A₀ ≤ k ∧ k < A then 1 / ((A - A₀ : ℕ) : ℝ) else 0) -
        (if B ≤ k ∧ k < B₁ then 1 / ((B₁ - B : ℕ) : ℝ) else 0) := by
  have hH1 : ((A - A₀ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
  have hH2 : ((B₁ - B : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
  unfold trapezoidWeight
  by_cases cL : k < A₀
  · have h1' : k + 1 ≤ A₀ := by lia
    have h2' : k ≤ A₀ := by lia
    have h3' : ¬ (A₀ ≤ k ∧ k < A) := by lia
    have h4' : ¬ (B ≤ k ∧ k < B₁) := by lia
    simp only [h1', h2', h3', h4', ↓reduceIte, sub_self]
  · by_cases cR1 : k < A
    · have h1' : A₀ ≤ k ∧ k < A := ⟨by lia, cR1⟩
      have h2' : ¬ (B ≤ k ∧ k < B₁) := by lia
      have h3' : ¬ k + 1 ≤ A₀ := by lia
      simp only [h1', h2', h3', and_true, ↓reduceIte, sub_zero]
      by_cases cend : k + 1 = A
      · have h4' : ¬ k + 1 < A := by lia
        have h5' : k + 1 ≤ B := by lia
        simp only [h4', h5', ↓reduceIte]
        by_cases c0 : k = A₀
        · subst c0
          simp only [le_rfl, ↓reduceIte, sub_zero, show A - k = 1 by lia]; norm_num
        · have h6' : ¬ k ≤ A₀ := by lia
          simp only [h6', ↓reduceIte]
          have hnum : ((A - A₀ : ℕ) : ℝ) - ((k - A₀ : ℕ) : ℝ) = 1 := by
            have : (A - A₀ : ℕ) = (k - A₀) + 1 := by lia
            rw [this]; push_cast; ring
          rw [one_sub_div hH1, hnum]
      · have h4' : k + 1 < A := by lia
        simp only [h4', ↓reduceIte]
        by_cases c0 : k = A₀
        · subst c0
          simp only [le_rfl, ↓reduceIte, sub_zero, show k + 1 - k = 1 by lia]; norm_num
        · have h6' : ¬ k ≤ A₀ := by lia
          simp only [h6', ↓reduceIte]
          have hnum : ((k + 1 - A₀ : ℕ) : ℝ) - ((k - A₀ : ℕ) : ℝ) = 1 := by
            have : k + 1 - A₀ = (k - A₀) + 1 := by lia
            rw [this]; push_cast; ring
          rw [← sub_div, hnum]
    · by_cases cMid : k < B
      · have h1' : ¬ k + 1 ≤ A₀ := by lia
        have h2' : ¬ k + 1 < A := by lia
        have h3' : k + 1 ≤ B := by lia
        have h4' : ¬ k ≤ A₀ := by lia
        have h5' : k ≤ B := by lia
        have h7' : ¬ (B ≤ k ∧ k < B₁) := by lia
        simp only [h1', h2', h3', h4', cR1, h5', h7', and_false, ↓reduceIte, sub_self]
      · by_cases cR2 : k < B₁
        · have h2' : B ≤ k ∧ k < B₁ := ⟨by lia, cR2⟩
          have h3' : ¬ k + 1 ≤ A₀ := by lia
          have h4' : ¬ k + 1 < A := by lia
          have h5' : ¬ k + 1 ≤ B := by lia
          have h6' : ¬ k ≤ A₀ := by lia
          simp only [h2', h3', h4', h5', h6', cR1, and_true, and_false, ↓reduceIte, zero_sub]
          by_cases cend : k + 1 = B₁
          · have h7' : ¬ k + 1 < B₁ := by lia
            simp only [h7', ↓reduceIte]
            by_cases cb : k = B
            · subst cb
              simp only [le_rfl, ↓reduceIte, show B₁ - k = 1 by lia]; norm_num
            · have h8' : ¬ k ≤ B := by lia
              simp only [h8', ↓reduceIte, zero_sub]
              have hnum : ((B₁ - k : ℕ) : ℝ) = 1 := by
                have : B₁ - k = 1 := by lia
                rw [this]; simp
              rw [hnum]
          · have h7' : k + 1 < B₁ := by lia
            simp only [h7', ↓reduceIte]
            have hnum : ((B₁ - (k + 1) : ℕ) : ℝ) - ((B₁ - k : ℕ) : ℝ) = -1 := by
              have : B₁ - k = (B₁ - (k + 1)) + 1 := by lia
              rw [this]; push_cast; ring
            by_cases cb : k = B
            · subst cb
              simp only [le_rfl, ↓reduceIte]
              rw [div_sub_one hH2, hnum, neg_div]
            · have h8' : ¬ k ≤ B := by lia
              simp only [h8', ↓reduceIte]
              rw [← sub_div, hnum, neg_div]
        · have h1' : ¬ k + 1 ≤ A₀ := by lia
          have h2' : ¬ k + 1 < A := by lia
          have h3' : ¬ k + 1 ≤ B := by lia
          have h4' : ¬ k + 1 < B₁ := by lia
          have h5' : ¬ k ≤ A₀ := by lia
          have h6' : ¬ k ≤ B := by lia
          simp only [h1', h2', h3', h4', h5', cR1, h6', cR2, and_false, ↓reduceIte, sub_self]

private noncomputable def invNLogSh (t : ℝ) : ℝ := 1 / (t * Real.log t)

private lemma invNLogSh_antitoneOn : AntitoneOn invNLogSh (Set.Ioi 1) := by
  intro a ha b hb hab
  have ha0 : 0 < a := by linarith [Set.mem_Ioi.mp ha]
  have hlogA : 0 < Real.log a := Real.log_pos (Set.mem_Ioi.mp ha)
  have hmul : a * Real.log a ≤ b * Real.log b :=
    mul_le_mul hab (Real.log_le_log ha0 hab) hlogA.le (by linarith)
  exact one_div_le_one_div_of_le (mul_pos ha0 hlogA) hmul

private lemma invNLogSh_sub_le {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a ≤ b) :
    invNLogSh a - invNLogSh b ≤ 2 * (b - a) / (a * b * Real.log a) := by
  have he1 : (1 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hlogA_ge1 : 1 ≤ Real.log a := by simpa using Real.log_le_log (Real.exp_pos 1) ha
  have hlogB_ge1 : 1 ≤ Real.log b := hlogA_ge1.trans (Real.log_le_log ha0 hab)
  have hl_diff : Real.log b - Real.log a ≤ (b - a) / a := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    rw [Real.log_div hb0.ne' ha0.ne'] at h1
    have h2 : b / a - 1 = (b - a) / a := by field_simp [ha0.ne']
    linarith
  unfold invNLogSh
  rw [div_sub_div _ _ (mul_ne_zero ha0.ne' (by linarith)) (mul_ne_zero hb0.ne' (by linarith)),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hnum : 1 * (b * Real.log b) - a * Real.log a * 1 =
      (b - a) * Real.log b + a * (Real.log b - Real.log a) := by ring
  have hal : a * (Real.log b - Real.log a) ≤ b - a := by
    have hm := mul_le_mul_of_nonneg_left hl_diff ha0.le
    rwa [mul_div_cancel₀ _ ha0.ne'] at hm
  rw [hnum]
  have hstep : (b - a) * Real.log b + a * (Real.log b - Real.log a) ≤ 2 * (b - a) * Real.log b := by
    nlinarith
  have hpos : 0 < a * b * Real.log a := mul_pos (mul_pos ha0 hb0) (by linarith)
  nlinarith

private lemma invNLogSh_second_diff_le {m : ℕ} (hm : Real.exp 11 ≤ ((m - 1 : ℕ) : ℝ)) :
    |invNLogSh ((m + 1 : ℕ) : ℝ) - 2 * invNLogSh (m : ℝ) + invNLogSh ((m - 1 : ℕ) : ℝ)| ≤
      (5 / 2 : ℝ) / (((m - 1 : ℕ) : ℝ) ^ 3 * Real.log ((m - 1 : ℕ) : ℝ)) := by
  have he11 : (50000 : ℝ) < Real.exp 11 := by
    have he : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h1 : (50000 : ℝ) < (2718 / 1000 : ℝ) ^ (11 : ℕ) := by norm_num
    have h2 : (Real.exp 1) ^ (11 : ℕ) = Real.exp 11 := by rw [← Real.exp_nat_mul]; norm_num
    exact lt_of_lt_of_le h1 ((pow_le_pow_left₀ (by norm_num) he 11).trans_eq h2)
  have hm1_ge : (50000 : ℝ) < ((m - 1 : ℕ) : ℝ) := lt_of_lt_of_le he11 hm
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have : ((m - 1 : ℕ) : ℝ) ≤ 0 := by exact_mod_cast (show m - 1 ≤ 0 by lia)
    linarith
  set x : ℝ := ((m - 1 : ℕ) : ℝ)
  have hx_pos : 0 < x := by linarith
  have hm_eq : (m : ℝ) = x + 1 := by dsimp [x]; rw [Nat.cast_sub (by lia)]; push_cast; ring
  have hm1_eq : ((m + 1 : ℕ) : ℝ) = x + 2 := by rw [Nat.cast_add, Nat.cast_one, hm_eq]; ring
  rw [hm_eq, hm1_eq]
  have hlogx_ge11 : 11 ≤ Real.log x := by simpa using Real.log_le_log (Real.exp_pos 11) hm
  have hd : ∀ t : ℝ, x ≤ t →
      HasDerivAt invNLogSh (-(Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)) t := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have hlt : 0 < Real.log t := lt_of_lt_of_le (by norm_num) (hlogx_ge11.trans (Real.log_le_log hx_pos ht))
    have h1 : HasDerivAt (fun u : ℝ => u * Real.log u) (1 * Real.log t + t * t⁻¹) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_log ht0.ne')
    refine ((h1.inv (mul_ne_zero ht0.ne' hlt.ne')).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u => one_div _)).congr_deriv ?_
    field_simp [ht0.ne', hlt.ne']
  let g1 : ℝ → ℝ := fun t => -(Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)
  have hd2 : ∀ t : ℝ, x ≤ t →
      HasDerivAt g1 ((2 * (Real.log t) ^ 2 + 3 * Real.log t + 2) / (t ^ 3 * (Real.log t) ^ 3)) t := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have hlt : 0 < Real.log t := lt_of_lt_of_le (by norm_num) (hlogx_ge11.trans (Real.log_le_log hx_pos ht))
    have hn : HasDerivAt (fun u : ℝ => -(Real.log u + 1)) (-(t⁻¹)) t :=
      ((Real.hasDerivAt_log ht0.ne').add_const 1).neg
    have hd_den : HasDerivAt (fun u : ℝ => u ^ 2 * (Real.log u) ^ 2)
        (2 * t * (Real.log t) ^ 2 + t ^ 2 * (2 * Real.log t * t⁻¹)) t := by
      have ha : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have hb : HasDerivAt (fun u : ℝ => (Real.log u) ^ 2) (2 * Real.log t * t⁻¹) t := by
        simpa [Function.comp_def] using (hasDerivAt_pow 2 (Real.log t)).comp t (Real.hasDerivAt_log ht0.ne')
      exact ha.mul hb
    refine (hn.div hd_den (mul_ne_zero (pow_ne_zero 2 ht0.ne') (pow_ne_zero 2 hlt.ne'))).congr_deriv ?_
    field_simp [ht0.ne', hlt.ne']; ring
  have hH_diff : ∀ t ∈ Set.Icc x (x + 1),
      HasDerivAt (fun u : ℝ => invNLogSh (u + 1) - invNLogSh u) (g1 (t + 1) - g1 t) t := by
    intro t ht
    have h1 : HasDerivAt (fun u : ℝ => invNLogSh (u + 1)) (g1 (t + 1)) t := by
      simpa [Function.comp_def, g1] using (hd (t + 1) (by linarith [ht.1])).comp t ((hasDerivAt_id t).add_const 1)
    have h2 : HasDerivAt invNLogSh (g1 t) t := hd t ht.1
    exact h1.sub h2
  obtain ⟨c, hc, hmc⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ => invNLogSh (u + 1) - invNLogSh u)
    (fun t => g1 (t + 1) - g1 t) (by linarith : x < x + 1)
    (fun t ht => (hH_diff t ht).continuousAt.continuousWithinAt)
    (fun t ht => hH_diff t (Set.Ioo_subset_Icc_self ht))
  have h2_eq : invNLogSh (x + 2) - 2 * invNLogSh (x + 1) + invNLogSh x = g1 (c + 1) - g1 c := by
    have h1 : (invNLogSh (x + 1 + 1) - invNLogSh (x + 1) - (invNLogSh (x + 1) - invNLogSh x)) /
        (x + 1 - x) = g1 (c + 1) - g1 c := hmc.symm
    have hden : x + 1 - x = 1 := by ring
    have hx2 : x + 1 + 1 = x + 2 := by ring
    rw [hden, div_one, hx2] at h1
    linarith
  obtain ⟨ξ, hξ, hmξ⟩ := exists_hasDerivAt_eq_slope g1
    (fun t => (2 * (Real.log t) ^ 2 + 3 * Real.log t + 2) / (t ^ 3 * (Real.log t) ^ 3))
    (by linarith : c < c + 1)
    (fun t ht => (hd2 t (by linarith [hc.1, ht.1])).continuousAt.continuousWithinAt)
    (fun t ht => hd2 t (by linarith [hc.1, ht.1]))
  have hξ_eq : g1 (c + 1) - g1 c =
      (2 * (Real.log ξ) ^ 2 + 3 * Real.log ξ + 2) / (ξ ^ 3 * (Real.log ξ) ^ 3) := by
    have hden : c + 1 - c = 1 := by ring
    rw [hden, div_one] at hmξ
    exact hmξ.symm
  rw [h2_eq, hξ_eq]
  have hξ_ge : x ≤ ξ := by linarith [hc.1, hξ.1]
  have hξ_pos : 0 < ξ := by linarith
  have hlogξ : 11 ≤ Real.log ξ := hlogx_ge11.trans (Real.log_le_log hx_pos hξ_ge)
  rw [abs_of_nonneg (by positivity)]
  have hnum : 2 * (Real.log ξ) ^ 2 + 3 * Real.log ξ + 2 ≤ (5 / 2 : ℝ) * (Real.log ξ) ^ 2 := by nlinarith
  calc (2 * (Real.log ξ) ^ 2 + 3 * Real.log ξ + 2) / (ξ ^ 3 * (Real.log ξ) ^ 3)
      ≤ ((5 / 2 : ℝ) * (Real.log ξ) ^ 2) / (ξ ^ 3 * (Real.log ξ) ^ 3) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = (5 / 2 : ℝ) / (ξ ^ 3 * Real.log ξ) := by
        have hlt0 : Real.log ξ ≠ 0 := by linarith
        field_simp [hξ_pos.ne', hlt0]
    _ ≤ (5 / 2 : ℝ) / (x ^ 3 * Real.log x) := by
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
        exact mul_le_mul (pow_le_pow_left₀ hx_pos.le hξ_ge 3)
          (Real.log_le_log hx_pos hξ_ge) (by linarith) (by positivity)

private lemma abs_ind_step_le {a b m : ℕ} {c : ℝ} (hc : 0 ≤ c) (hab : a < b) (hm : 1 ≤ m) :
    |(if a ≤ m ∧ m < b then c else 0) - (if a ≤ m - 1 ∧ m - 1 < b then c else 0)| ≤
      (if m = a then c else 0) + (if m = b then c else 0) := by
  by_cases h1 : a ≤ m ∧ m < b <;> by_cases h2 : a ≤ m - 1 ∧ m - 1 < b
  · simp only [h1, h2, sub_self, abs_zero]
    exact add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith)
  · have hma : m = a := by lia
    simp only [h1, h2, and_true, ↓reduceIte]
    rw [hma]
    simp only [hab.ne, ↓reduceIte, sub_zero, add_zero, abs_of_nonneg hc, le_refl]
  · have hmb : m = b := by lia
    simp only [h1, h2, and_true, ↓reduceIte]
    rw [hmb]
    simp only [hab.ne', ↓reduceIte, zero_sub, zero_add, abs_neg, abs_of_nonneg hc, le_refl]
  · simp only [h1, h2, ↓reduceIte, sub_self, abs_zero]
    exact add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith)

private lemma trapezoid_cross_term_le
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {A₀ A B B₁ : ℕ} (h1 : A₀ < A) (h2 : A ≤ B) (h3 : B < B₁)
    (hA0_ge10 : 10 ≤ A₀) (hexp11 : Real.exp 11 ≤ ((A₀ - 1 : ℕ) : ℝ))
    (sh : ℕ) (hsh : sh ≤ 1) :
    let τ := trapezoidWeight A₀ A B B₁
    let Δτ : ℕ → ℝ := fun k => τ (k + 1) - τ k
    let Δg : ℕ → ℝ := fun k => invNLogSh ((k + 1 : ℕ) : ℝ) - invNLogSh (k : ℝ)
    let E₀ : ℝ := (3 / 10 : ℝ) / Real.sqrt (A₀ : ℝ) + 25 / (A₀ : ℝ) +
        24 / ((A₀ : ℝ) * Real.sqrt (A₀ : ℝ))
    let E_B : ℝ := (3 / 10 : ℝ) / Real.sqrt (B : ℝ) + 25 / (B : ℝ) +
        24 / ((B : ℝ) * Real.sqrt (B : ℝ))
    ∑ m ∈ Finset.Icc A₀ B₁, |R_psi1_sh m| * |Δτ (m - sh) * Δg (m - sh)| ≤
      (2 * ((A : ℝ) / (A₀ : ℝ)) * E₀) / Real.log ((A₀ - 1 : ℕ) : ℝ) +
        (2 * ((B₁ : ℝ) / (B : ℝ)) * E_B) / Real.log (B : ℝ) := by
  intro τ Δτ Δg E₀ E_B
  have hA0_pos : (0 : ℝ) < (A₀ : ℝ) := Nat.cast_pos.mpr (by lia)
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by lia)
  have hH1_pos : (0 : ℝ) < ((A - A₀ : ℕ) : ℝ) := Nat.cast_pos.mpr (by lia)
  have hH2_pos : (0 : ℝ) < ((B₁ - B : ℕ) : ℝ) := Nat.cast_pos.mpr (by lia)
  set L₀ : ℝ := Real.log ((A₀ - 1 : ℕ) : ℝ)
  have hL0_ge11 : 11 ≤ L₀ := by simpa [L₀] using Real.log_le_log (Real.exp_pos 11) hexp11
  have hL0_pos : 0 < L₀ := by linarith
  have hlogB_pos : 0 < Real.log (B : ℝ) :=
    lt_of_lt_of_le hL0_pos (Real.log_le_log (by exact_mod_cast (show 0 < A₀ - 1 by lia))
      (by exact_mod_cast (show A₀ - 1 ≤ B by lia)))
  have hR_bound : ∀ {c m : ℕ}, 1 ≤ c → c ≤ m →
      |R_psi1_sh m| ≤ ((3 / 10 : ℝ) / Real.sqrt (c : ℝ) + 25 / (c : ℝ) +
        24 / ((c : ℝ) * Real.sqrt (c : ℝ))) * (m : ℝ) ^ 2 := by
    intro c m hc hcm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by lia)
    have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
    have hcmR : (c : ℝ) ≤ (m : ℝ) := by exact_mod_cast hcm
    have hsc : Real.sqrt (c : ℝ) ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt hcmR
    have hsh' := abs_cesaroPsi1_sub_half_sq_sharp_of_grh hGRH hm_pos
    have hm32 : (m : ℝ) ^ (3 / 2 : ℝ) = (m : ℝ) * Real.sqrt (m : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hm_pos.le (by norm_num)]; norm_num
    have hsq_m : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
    dsimp [R_psi1_sh]
    refine hsh'.trans ?_
    rw [hm32]
    have t1 : (3 / 10 : ℝ) * ((m : ℝ) * Real.sqrt (m : ℝ)) ≤
        ((3 / 10 : ℝ) / Real.sqrt (c : ℝ)) * (m : ℝ) ^ 2 := by
      have hr : ((3 / 10 : ℝ) / Real.sqrt (c : ℝ)) * (m : ℝ) ^ 2 =
          ((3 / 10 : ℝ) * (m : ℝ) ^ 2) / Real.sqrt (c : ℝ) := by ring
      rw [hr, le_div_iff₀ (Real.sqrt_pos.mpr hc_pos)]
      have hsc_m : (m : ℝ) * Real.sqrt (m : ℝ) * Real.sqrt (c : ℝ) ≤ (m : ℝ) ^ 2 := by
        calc (m : ℝ) * Real.sqrt (m : ℝ) * Real.sqrt (c : ℝ)
            ≤ (m : ℝ) * Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
              mul_le_mul_of_nonneg_left hsc (mul_nonneg hm_pos.le (Real.sqrt_nonneg _))
          _ = (m : ℝ) * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by ring
          _ = (m : ℝ) ^ 2 := by rw [hsq_m, sq]
      linarith only [hsc_m]
    have t2 : 25 * (m : ℝ) ≤ (25 / (c : ℝ)) * (m : ℝ) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos]; nlinarith
    have t3 : 24 * Real.sqrt (m : ℝ) ≤ (24 / ((c : ℝ) * Real.sqrt (c : ℝ))) * (m : ℝ) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hc_pos (Real.sqrt_pos.mpr hc_pos))]
      have h1' : (c : ℝ) * Real.sqrt (c : ℝ) ≤ (m : ℝ) * Real.sqrt (m : ℝ) :=
        mul_le_mul hcmR hsc (Real.sqrt_nonneg _) hm_pos.le
      nlinarith [hsq_m, Real.sqrt_pos.mpr hm_pos]
    linarith
  have htel_sub : ∀ (L U : ℕ), A₀ ≤ L → L < U → U ≤ B₁ →
      ∑ m ∈ Finset.Icc A₀ B₁,
        (if L ≤ m - sh ∧ m - sh < U then
          invNLogSh ((m - sh : ℕ) : ℝ) - invNLogSh ((m - sh + 1 : ℕ) : ℝ) else 0) ≤
        invNLogSh (L : ℝ) - invNLogSh (U : ℝ) := by
    intro L U hL hLU hU
    rw [← Finset.sum_filter]
    have hbij : ∑ m ∈ (Finset.Icc A₀ B₁).filter (fun m => L ≤ m - sh ∧ m - sh < U),
          (invNLogSh ((m - sh : ℕ) : ℝ) - invNLogSh ((m - sh + 1 : ℕ) : ℝ)) ≤
        ∑ k ∈ Finset.Ico L U, (invNLogSh (k : ℝ) - invNLogSh ((k + 1 : ℕ) : ℝ)) := by
      have hsub : ((Finset.Icc A₀ B₁).filter (fun m => L ≤ m - sh ∧ m - sh < U)).image (fun m => m - sh) ⊆
          Finset.Ico L U := by
        intro k hk; rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
        exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hm).2
      have hinj : Set.InjOn (fun m : ℕ => m - sh)
          ((Finset.Icc A₀ B₁).filter (fun m => L ≤ m - sh ∧ m - sh < U)) := by
        intro m₁ hm₁ m₂ hm₂ heq
        have h1m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₁).1).1
        have h2m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₂).1).1
        lia
      rw [← Finset.sum_image (f := fun k : ℕ => invNLogSh (k : ℝ) - invNLogSh ((k + 1 : ℕ) : ℝ)) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => ?_
      have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by have := (Finset.mem_Ico.mp hk).1; lia)
      exact sub_nonneg.mpr (invNLogSh_antitoneOn (Set.mem_Ioi.mpr hk1)
        (Set.mem_Ioi.mpr (lt_trans hk1 (by exact_mod_cast Nat.lt_succ_self k)))
        (by exact_mod_cast Nat.le_succ k))
    refine hbij.trans_eq ?_
    rw [Finset.sum_Ico_eq_sum_range]
    have htele := Finset.sum_range_sub' (fun j : ℕ => invNLogSh ((L + j : ℕ) : ℝ)) (U - L)
    simp only [Nat.add_zero, Nat.add_sub_cancel' hLU.le, Nat.add_assoc] at htele ⊢
    exact htele
  have hhe1 : Real.exp 1 ≤ (A₀ : ℝ) := by
    have h1' : Real.exp 1 ≤ Real.exp 11 := Real.exp_le_exp.mpr (by norm_num)
    have h2' : ((A₀ - 1 : ℕ) : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast Nat.sub_le A₀ 1
    linarith
  have hd_L : invNLogSh (A₀ : ℝ) - invNLogSh (A : ℝ) ≤
      2 * ((A - A₀ : ℕ) : ℝ) / ((A₀ : ℝ) * (A : ℝ) * L₀) := by
    have h1' := invNLogSh_sub_le (b := (A : ℝ)) hhe1 (by exact_mod_cast h1.le)
    have hsub : (A : ℝ) - (A₀ : ℝ) = ((A - A₀ : ℕ) : ℝ) := by rw [Nat.cast_sub h1.le]
    rw [hsub] at h1'
    exact h1'.trans (div_le_div_of_nonneg_left (by positivity)
      (mul_pos (mul_pos hA0_pos (Nat.cast_pos.mpr (by lia))) hL0_pos)
      (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by exact_mod_cast (show 0 < A₀ - 1 by lia))
          (by exact_mod_cast Nat.sub_le A₀ 1)) (by positivity)))
  have hd_R : invNLogSh (B : ℝ) - invNLogSh (B₁ : ℝ) ≤
      2 * ((B₁ - B : ℕ) : ℝ) / ((B : ℝ) * (B₁ : ℝ) * Real.log (B : ℝ)) := by
    have h1' := invNLogSh_sub_le (a := (B : ℝ)) (b := (B₁ : ℝ))
      (hhe1.trans (by exact_mod_cast (show A₀ ≤ B by lia))) (by exact_mod_cast h3.le)
    have hsub : (B₁ : ℝ) - (B : ℝ) = ((B₁ - B : ℕ) : ℝ) := by rw [Nat.cast_sub h3.le]
    rwa [hsub] at h1'
  have hterm_le : ∀ m ∈ Finset.Icc A₀ B₁,
      |R_psi1_sh m| * |Δτ (m - sh) * Δg (m - sh)| ≤
        (if A₀ ≤ m - sh ∧ m - sh < A then
          (E₀ * (A : ℝ) ^ 2 / ((A - A₀ : ℕ) : ℝ)) *
            (invNLogSh ((m - sh : ℕ) : ℝ) - invNLogSh ((m - sh + 1 : ℕ) : ℝ)) else 0) +
        (if B ≤ m - sh ∧ m - sh < B₁ then
          (E_B * (B₁ : ℝ) ^ 2 / ((B₁ - B : ℕ) : ℝ)) *
            (invNLogSh ((m - sh : ℕ) : ℝ) - invNLogSh ((m - sh + 1 : ℕ) : ℝ)) else 0) := by
    intro m hm; rw [Finset.mem_Icc] at hm
    set k : ℕ := m - sh
    have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by dsimp [k]; lia)
    have hdg_nn : 0 ≤ invNLogSh (k : ℝ) - invNLogSh ((k + 1 : ℕ) : ℝ) :=
      sub_nonneg.mpr (invNLogSh_antitoneOn (Set.mem_Ioi.mpr hk1)
        (Set.mem_Ioi.mpr (lt_trans hk1 (by exact_mod_cast Nat.lt_succ_self k)))
        (by exact_mod_cast Nat.le_succ k))
    have hdτ : Δτ k = (if A₀ ≤ k ∧ k < A then 1 / ((A - A₀ : ℕ) : ℝ) else 0) -
        (if B ≤ k ∧ k < B₁ then 1 / ((B₁ - B : ℕ) : ℝ) else 0) :=
      trapezoidWeight_succ_sub h1 h2 h3 k
    by_cases hkL : A₀ ≤ k ∧ k < A
    · have hkR : ¬ (B ≤ k ∧ k < B₁) := by lia
      simp only [hkL, hkR, ↓reduceIte, add_zero, hdτ, sub_zero]
      have hm_le_A : m ≤ A := by dsimp [k] at hkL; lia
      have hR_bd : |R_psi1_sh m| ≤ E₀ * (A : ℝ) ^ 2 :=
        (hR_bound (by lia) hm.1).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm_le_A) 2) (by positivity))
      dsimp [Δg]
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((A - A₀ : ℕ) : ℝ)),
        abs_sub_comm, abs_of_nonneg hdg_nn]
      calc |R_psi1_sh m| * (1 / ((A - A₀ : ℕ) : ℝ) * (invNLogSh (k : ℝ) - invNLogSh ((k + 1 : ℕ) : ℝ)))
          ≤ (E₀ * (A : ℝ) ^ 2) * (1 / ((A - A₀ : ℕ) : ℝ) * (invNLogSh (k : ℝ) - invNLogSh ((k + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right hR_bd (by positivity)
        _ = _ := by ring
    · by_cases hkR : B ≤ k ∧ k < B₁
      · simp only [hkL, hkR, ↓reduceIte, zero_add, hdτ, zero_sub]
        have hm_ge_B : B ≤ m := by dsimp [k] at hkR; lia
        have hR_bd : |R_psi1_sh m| ≤ E_B * (B₁ : ℝ) ^ 2 :=
          (hR_bound (by lia) hm_ge_B).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm.2) 2) (by positivity))
        dsimp [Δg]
        rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((B₁ - B : ℕ) : ℝ)),
          abs_sub_comm, abs_of_nonneg hdg_nn]
        calc |R_psi1_sh m| * (1 / ((B₁ - B : ℕ) : ℝ) * (invNLogSh (k : ℝ) - invNLogSh ((k + 1 : ℕ) : ℝ)))
            ≤ (E_B * (B₁ : ℝ) ^ 2) * (1 / ((B₁ - B : ℕ) : ℝ) * (invNLogSh (k : ℝ) - invNLogSh ((k + 1 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_right hR_bd (by positivity)
          _ = _ := by ring
      · simp only [hkL, hkR, ↓reduceIte, add_zero, hdτ, sub_self, zero_mul, abs_zero, mul_zero, le_refl]
  have hsum1 := (Finset.sum_le_sum hterm_le).trans_eq Finset.sum_add_distrib
  have hpartL : ∑ m ∈ Finset.Icc A₀ B₁,
      (if A₀ ≤ m - sh ∧ m - sh < A then
        (E₀ * (A : ℝ) ^ 2 / ((A - A₀ : ℕ) : ℝ)) *
          (invNLogSh ((m - sh : ℕ) : ℝ) - invNLogSh ((m - sh + 1 : ℕ) : ℝ)) else 0) ≤
      (2 * ((A : ℝ) / (A₀ : ℝ)) * E₀) / L₀ := by
    have hfac : ∑ m ∈ Finset.Icc A₀ B₁,
        (if A₀ ≤ m - sh ∧ m - sh < A then
          (E₀ * (A : ℝ) ^ 2 / ((A - A₀ : ℕ) : ℝ)) *
            (invNLogSh ((m - sh : ℕ) : ℝ) - invNLogSh ((m - sh + 1 : ℕ) : ℝ)) else 0) =
        (E₀ * (A : ℝ) ^ 2 / ((A - A₀ : ℕ) : ℝ)) *
          ∑ m ∈ Finset.Icc A₀ B₁,
            (if A₀ ≤ m - sh ∧ m - sh < A then
              invNLogSh ((m - sh : ℕ) : ℝ) - invNLogSh ((m - sh + 1 : ℕ) : ℝ) else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    rw [hfac]
    refine (mul_le_mul_of_nonneg_left ((htel_sub A₀ A le_rfl h1 (by lia)).trans hd_L) (by positivity)).trans_eq ?_
    have hA_ne : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
    field_simp [hH1_pos.ne', hA0_pos.ne', hA_ne, hL0_pos.ne']
  have hpartR : ∑ m ∈ Finset.Icc A₀ B₁,
      (if B ≤ m - sh ∧ m - sh < B₁ then
        (E_B * (B₁ : ℝ) ^ 2 / ((B₁ - B : ℕ) : ℝ)) *
          (invNLogSh ((m - sh : ℕ) : ℝ) - invNLogSh ((m - sh + 1 : ℕ) : ℝ)) else 0) ≤
      (2 * ((B₁ : ℝ) / (B : ℝ)) * E_B) / Real.log (B : ℝ) := by
    have hfac : ∑ m ∈ Finset.Icc A₀ B₁,
        (if B ≤ m - sh ∧ m - sh < B₁ then
          (E_B * (B₁ : ℝ) ^ 2 / ((B₁ - B : ℕ) : ℝ)) *
            (invNLogSh ((m - sh : ℕ) : ℝ) - invNLogSh ((m - sh + 1 : ℕ) : ℝ)) else 0) =
        (E_B * (B₁ : ℝ) ^ 2 / ((B₁ - B : ℕ) : ℝ)) *
          ∑ m ∈ Finset.Icc A₀ B₁,
            (if B ≤ m - sh ∧ m - sh < B₁ then
              invNLogSh ((m - sh : ℕ) : ℝ) - invNLogSh ((m - sh + 1 : ℕ) : ℝ) else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    rw [hfac]
    refine (mul_le_mul_of_nonneg_left ((htel_sub B B₁ (by lia) h3 le_rfl).trans hd_R) (by positivity)).trans_eq ?_
    have hB1_ne : (B₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
    field_simp [hH2_pos.ne', hB_pos.ne', hB1_ne, hlogB_pos.ne']
  linarith

private lemma trapezoid_second_diff_term_le
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {A₀ A B B₁ : ℕ} (h1 : A₀ < A) (h2 : A ≤ B) (h3 : B < B₁)
    (hA0_ge10 : 10 ≤ A₀) (hexp11 : Real.exp 11 ≤ ((A₀ - 1 : ℕ) : ℝ)) :
    let τ := trapezoidWeight A₀ A B B₁
    ∑ m ∈ Finset.Icc A₀ B₁, |R_psi1_sh m| * τ m *
        |invNLogSh ((m + 1 : ℕ) : ℝ) - 2 * invNLogSh (m : ℝ) + invNLogSh ((m - 1 : ℕ) : ℝ)| ≤
      (6 * ((3 / 10 : ℝ) + 25 / Real.sqrt (A₀ : ℝ) + 24 / (A₀ : ℝ))) /
        (Real.sqrt ((A₀ - 2 : ℕ) : ℝ) * Real.log ((A₀ - 1 : ℕ) : ℝ)) := by
  intro τ
  have hA0_pos : (0 : ℝ) < (A₀ : ℝ) := Nat.cast_pos.mpr (by lia)
  set L₀ : ℝ := Real.log ((A₀ - 1 : ℕ) : ℝ)
  have hL0_ge11 : 11 ≤ L₀ := by simpa [L₀] using Real.log_le_log (Real.exp_pos 11) hexp11
  have hL0_pos : 0 < L₀ := by linarith
  set C0 : ℝ := (3 / 10 : ℝ) + 25 / Real.sqrt (A₀ : ℝ) + 24 / (A₀ : ℝ)
  have hC0_pos : 0 < C0 := by dsimp [C0]; positivity
  have hstep : ∀ m ∈ Finset.Icc A₀ B₁,
      |R_psi1_sh m| * τ m *
        |invNLogSh ((m + 1 : ℕ) : ℝ) - 2 * invNLogSh (m : ℝ) + invNLogSh ((m - 1 : ℕ) : ℝ)| ≤
      (3 * C0 / L₀) * (2 / Real.sqrt ((m - 2 : ℕ) : ℝ) - 2 / Real.sqrt ((m - 1 : ℕ) : ℝ)) := by
    intro m hm
    have hmA0 : A₀ ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by lia)
    have hm1_ge : Real.exp 11 ≤ ((m - 1 : ℕ) : ℝ) :=
      hexp11.trans (by exact_mod_cast (show A₀ - 1 ≤ m - 1 by lia))
    have hd2 := invNLogSh_second_diff_le hm1_ge
    have hτ_le1 : τ m ≤ 1 := (trapezoidWeight_bounds h1 h2 h3 m).2
    have hR_m : |R_psi1_sh m| ≤ C0 * (m : ℝ) ^ (3 / 2 : ℝ) := by
      have hsh := abs_cesaroPsi1_sub_half_sq_sharp_of_grh hGRH hm_pos
      have hm32 : (m : ℝ) ^ (3 / 2 : ℝ) = (m : ℝ) * Real.sqrt (m : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hm_pos.le (by norm_num)]; norm_num
      dsimp [R_psi1_sh]
      refine hsh.trans ?_
      rw [hm32]; dsimp [C0]
      have hsA : Real.sqrt (A₀ : ℝ) ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hmA0)
      have h25 : 25 * (m : ℝ) ≤ (25 / Real.sqrt (A₀ : ℝ)) * ((m : ℝ) * Real.sqrt (m : ℝ)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr hA0_pos)]; nlinarith
      have h24 : 24 * Real.sqrt (m : ℝ) ≤ (24 / (A₀ : ℝ)) * ((m : ℝ) * Real.sqrt (m : ℝ)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hA0_pos]
        have hA0m : (A₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmA0
        nlinarith [Real.sqrt_pos.mpr hm_pos]
      linarith
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by lia)
    have hm2_pos : (0 : ℝ) < ((m - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by lia)
    have hlog_ge : L₀ ≤ Real.log ((m - 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < A₀ - 1 by lia))
        (by exact_mod_cast (show A₀ - 1 ≤ m - 1 by lia))
    have hsq_diff : (1 : ℝ) / (((m - 1 : ℕ) : ℝ) * Real.sqrt ((m - 1 : ℕ) : ℝ)) ≤
        2 / Real.sqrt ((m - 2 : ℕ) : ℝ) - 2 / Real.sqrt ((m - 1 : ℕ) : ℝ) := by
      set s1 := Real.sqrt ((m - 1 : ℕ) : ℝ)
      set s2 := Real.sqrt ((m - 2 : ℕ) : ℝ)
      have hs1 : 0 < s1 := Real.sqrt_pos.mpr hm1_pos
      have hs2 : 0 < s2 := Real.sqrt_pos.mpr hm2_pos
      have hle_s : s2 ≤ s1 := Real.sqrt_le_sqrt (by exact_mod_cast (show m - 2 ≤ m - 1 by lia))
      have hsq1 : s1 ^ 2 = ((m - 1 : ℕ) : ℝ) := Real.sq_sqrt hm1_pos.le
      have hsq2 : s2 ^ 2 = ((m - 2 : ℕ) : ℝ) := Real.sq_sqrt hm2_pos.le
      have hdiff_sq : s1 ^ 2 - s2 ^ 2 = 1 := by
        rw [hsq1, hsq2, Nat.cast_sub (by lia), Nat.cast_sub (by lia)]; push_cast; ring
      have hrat : 2 / s2 - 2 / s1 = 2 / (s2 * s1 * (s1 + s2)) := by
        field_simp [hs1.ne', hs2.ne', (show s1 + s2 ≠ 0 by linarith)]
        nlinarith [hdiff_sq]
      rw [hrat]
      have hden : s2 * s1 * (s1 + s2) ≤ 2 * (((m - 1 : ℕ) : ℝ) * s1) := by
        have h12 : s1 * s2 ≤ s1 ^ 2 := by nlinarith
        rw [← hsq1]; nlinarith [mul_nonneg hs1.le (sub_nonneg.mpr h12)]
      have h1' : 2 / (2 * (((m - 1 : ℕ) : ℝ) * s1)) ≤ 2 / (s2 * s1 * (s1 + s2)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
      have h2' : 2 / (2 * (((m - 1 : ℕ) : ℝ) * s1)) = 1 / (((m - 1 : ℕ) : ℝ) * s1) := by ring
      linarith
    have hratio : (5 / 2 : ℝ) * (m : ℝ) ^ (3 / 2 : ℝ) / ((m - 1 : ℕ) : ℝ) ^ 3 ≤
        3 / (((m - 1 : ℕ) : ℝ) * Real.sqrt ((m - 1 : ℕ) : ℝ)) := by
      have hm32 : (m : ℝ) ^ (3 / 2 : ℝ) = (m : ℝ) * Real.sqrt (m : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hm_pos.le (by norm_num)]; norm_num
      rw [hm32, div_le_div_iff₀ (by positivity) (by positivity)]
      have hm10 : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 10 ≤ m by lia)
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by lia), Nat.cast_one]
      have hcore : 5 * ((m : ℝ) * Real.sqrt (m : ℝ)) ≤ 6 * (((m - 1 : ℕ) : ℝ) * Real.sqrt ((m - 1 : ℕ) : ℝ)) := by
        refine rpow_le_of_pow_le_sh (n := 2) (by positivity) (by norm_num) ?_
        have h1s : (5 * ((m : ℝ) * Real.sqrt (m : ℝ))) ^ 2 = 25 * (m : ℝ) ^ 3 := by
          ring_nf; rw [Real.sq_sqrt hm_pos.le]; ring
        have h2s : (6 * (((m - 1 : ℕ) : ℝ) * Real.sqrt ((m - 1 : ℕ) : ℝ))) ^ 2 =
            36 * ((m - 1 : ℕ) : ℝ) ^ 3 := by
          ring_nf; rw [Real.sq_sqrt hm1_pos.le]; ring
        rw [h1s, h2s, hcast]
        nlinarith [sq_nonneg ((m : ℝ) - 10)]
      have hsq1 : Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt ((m - 1 : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) :=
        Real.mul_self_sqrt hm1_pos.le
      have hmul := mul_le_mul_of_nonneg_right hcore
        (mul_nonneg hm1_pos.le (Real.sqrt_nonneg ((m - 1 : ℕ) : ℝ)))
      have hlhs : 5 * ((m : ℝ) * Real.sqrt (m : ℝ)) * (((m - 1 : ℕ) : ℝ) * Real.sqrt ((m - 1 : ℕ) : ℝ)) =
          2 * ((5 / 2 : ℝ) * ((m : ℝ) * Real.sqrt (m : ℝ)) * (((m - 1 : ℕ) : ℝ) * Real.sqrt ((m - 1 : ℕ) : ℝ))) := by ring
      have hrhs : 6 * (((m - 1 : ℕ) : ℝ) * Real.sqrt ((m - 1 : ℕ) : ℝ)) *
          (((m - 1 : ℕ) : ℝ) * Real.sqrt ((m - 1 : ℕ) : ℝ)) = 2 * (3 * ((m - 1 : ℕ) : ℝ) ^ 3) := by
        calc 6 * (((m - 1 : ℕ) : ℝ) * Real.sqrt ((m - 1 : ℕ) : ℝ)) *
              (((m - 1 : ℕ) : ℝ) * Real.sqrt ((m - 1 : ℕ) : ℝ))
            = 6 * ((m - 1 : ℕ) : ℝ) ^ 2 *
              (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt ((m - 1 : ℕ) : ℝ)) := by ring
          _ = 6 * ((m - 1 : ℕ) : ℝ) ^ 2 * ((m - 1 : ℕ) : ℝ) := by rw [hsq1]
          _ = 2 * (3 * ((m - 1 : ℕ) : ℝ) ^ 3) := by ring
      linarith
    calc |R_psi1_sh m| * τ m *
          |invNLogSh ((m + 1 : ℕ) : ℝ) - 2 * invNLogSh (m : ℝ) + invNLogSh ((m - 1 : ℕ) : ℝ)|
        ≤ (C0 * (m : ℝ) ^ (3 / 2 : ℝ)) * 1 *
            ((5 / 2 : ℝ) / (((m - 1 : ℕ) : ℝ) ^ 3 * Real.log ((m - 1 : ℕ) : ℝ))) := by
          have h12 : |R_psi1_sh m| * τ m ≤ C0 * (m : ℝ) ^ (3 / 2 : ℝ) * 1 :=
            mul_le_mul hR_m hτ_le1 (trapezoidWeight_bounds h1 h2 h3 m).1 (by positivity)
          exact mul_le_mul h12 hd2 (abs_nonneg _) (by positivity)
      _ ≤ (C0 / L₀) * ((5 / 2 : ℝ) * (m : ℝ) ^ (3 / 2 : ℝ) / ((m - 1 : ℕ) : ℝ) ^ 3) := by
          have heq1 : (C0 * (m : ℝ) ^ (3 / 2 : ℝ)) * 1 *
              ((5 / 2 : ℝ) / (((m - 1 : ℕ) : ℝ) ^ 3 * Real.log ((m - 1 : ℕ) : ℝ))) =
              (C0 / Real.log ((m - 1 : ℕ) : ℝ)) *
                ((5 / 2 : ℝ) * (m : ℝ) ^ (3 / 2 : ℝ) / ((m - 1 : ℕ) : ℝ) ^ 3) := by ring
          rw [heq1]
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left hC0_pos.le hL0_pos hlog_ge) (by positivity)
      _ ≤ (C0 / L₀) * (3 / (((m - 1 : ℕ) : ℝ) * Real.sqrt ((m - 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = (3 * C0 / L₀) * (1 / (((m - 1 : ℕ) : ℝ) * Real.sqrt ((m - 1 : ℕ) : ℝ))) := by ring
      _ ≤ (3 * C0 / L₀) * (2 / Real.sqrt ((m - 2 : ℕ) : ℝ) - 2 / Real.sqrt ((m - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hsq_diff (by positivity)
  calc ∑ m ∈ Finset.Icc A₀ B₁, |R_psi1_sh m| * τ m *
          |invNLogSh ((m + 1 : ℕ) : ℝ) - 2 * invNLogSh (m : ℝ) + invNLogSh ((m - 1 : ℕ) : ℝ)|
      ≤ ∑ m ∈ Finset.Icc A₀ B₁,
          (3 * C0 / L₀) * (2 / Real.sqrt ((m - 2 : ℕ) : ℝ) - 2 / Real.sqrt ((m - 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum hstep
    _ = (3 * C0 / L₀) * ∑ m ∈ Finset.Icc A₀ B₁,
          (2 / Real.sqrt ((m - 2 : ℕ) : ℝ) - 2 / Real.sqrt ((m - 1 : ℕ) : ℝ)) := by
        rw [← Finset.mul_sum]
    _ = (3 * C0 / L₀) * (2 / Real.sqrt ((A₀ - 2 : ℕ) : ℝ) - 2 / Real.sqrt ((B₁ - 1 : ℕ) : ℝ)) := by
        congr 1
        have hbij : ∑ m ∈ Finset.Icc A₀ B₁,
              (2 / Real.sqrt ((m - 2 : ℕ) : ℝ) - 2 / Real.sqrt ((m - 1 : ℕ) : ℝ)) =
            ∑ k ∈ Finset.Ico (A₀ - 2) (B₁ - 1),
              (2 / Real.sqrt (k : ℝ) - 2 / Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_bij (fun m _ => m - 2) ?_ ?_ ?_ ?_
          · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_Ico]; lia
          · intro m₁ hm₁ m₂ hm₂ heq; rw [Finset.mem_Icc] at hm₁ hm₂; lia
          · intro k hk; rw [Finset.mem_Ico] at hk; exact ⟨k + 2, Finset.mem_Icc.mpr (by lia), by lia⟩
          · intro m hm; rw [Finset.mem_Icc] at hm; rw [show m - 2 + 1 = m - 1 by lia]
        rw [hbij, Finset.sum_Ico_eq_sum_range]
        have htele := Finset.sum_range_sub' (fun j : ℕ => 2 / Real.sqrt ((A₀ - 2 + j : ℕ) : ℝ))
          ((B₁ - 1) - (A₀ - 2))
        simp only [Nat.add_zero, Nat.add_sub_cancel' (show A₀ - 2 ≤ B₁ - 1 by lia), Nat.add_assoc] at htele ⊢
        exact htele
    _ ≤ (3 * C0 / L₀) * (2 / Real.sqrt ((A₀ - 2 : ℕ) : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : 0 ≤ 2 / Real.sqrt ((B₁ - 1 : ℕ) : ℝ) := by positivity
        linarith
    _ = (6 * C0) / (Real.sqrt ((A₀ - 2 : ℕ) : ℝ) * L₀) := by ring

theorem abs_sum_trapezoid_vonMangoldt_sub_main_le_of_grh
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {A₀ A B B₁ : ℕ} (h1 : A₀ < A) (h2 : A ≤ B) (h3 : B < B₁)
    (hexp11 : Real.exp 11 ≤ ((A₀ - 1 : ℕ) : ℝ)) :
    let τ := trapezoidWeight A₀ A B B₁
    let E₀ : ℝ := (3 / 10 : ℝ) / Real.sqrt (A₀ : ℝ) + 25 / (A₀ : ℝ) +
        24 / ((A₀ : ℝ) * Real.sqrt (A₀ : ℝ))
    let E_B : ℝ := (3 / 10 : ℝ) / Real.sqrt (B : ℝ) + 25 / (B : ℝ) +
        24 / ((B : ℝ) * Real.sqrt (B : ℝ))
    |∑ m ∈ Finset.Icc A₀ B₁, τ m * (ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ))) -
        ∑ m ∈ Finset.Icc A₀ B₁, τ m / ((m : ℝ) * Real.log (m : ℝ))| ≤
      E₀ * (((A₀ : ℝ) + (A : ℝ)) / (((A - A₀ : ℕ) : ℝ) * Real.log ((A₀ - 1 : ℕ) : ℝ))) +
      E_B * (((B : ℝ) + (B₁ : ℝ)) / (((B₁ - B : ℕ) : ℝ) * Real.log (B : ℝ))) +
      (4 * ((A : ℝ) / (A₀ : ℝ)) * E₀) / Real.log ((A₀ - 1 : ℕ) : ℝ) +
      (4 * ((B₁ : ℝ) / (B : ℝ)) * E_B) / Real.log (B : ℝ) +
      (6 * ((3 / 10 : ℝ) + 25 / Real.sqrt (A₀ : ℝ) + 24 / (A₀ : ℝ))) /
        (Real.sqrt ((A₀ - 2 : ℕ) : ℝ) * Real.log ((A₀ - 1 : ℕ) : ℝ)) := by
  intro τ E₀ E_B
  have he11 : (50000 : ℝ) < Real.exp 11 := by
    have he : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h1' : (50000 : ℝ) < (2718 / 1000 : ℝ) ^ (11 : ℕ) := by norm_num
    have h2' : (Real.exp 1) ^ (11 : ℕ) = Real.exp 11 := by rw [← Real.exp_nat_mul]; norm_num
    exact lt_of_lt_of_le h1' ((pow_le_pow_left₀ (by norm_num) he 11).trans_eq h2')
  have hA0_ge10 : 10 ≤ A₀ := by
    by_contra hlt
    have : ((A₀ - 1 : ℕ) : ℝ) ≤ 9 := by exact_mod_cast (show A₀ - 1 ≤ 9 by lia)
    linarith
  have hA0_pos : (0 : ℝ) < (A₀ : ℝ) := Nat.cast_pos.mpr (by lia)
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by lia)
  have hH1_pos : (0 : ℝ) < ((A - A₀ : ℕ) : ℝ) := Nat.cast_pos.mpr (by lia)
  have hH2_pos : (0 : ℝ) < ((B₁ - B : ℕ) : ℝ) := Nat.cast_pos.mpr (by lia)
  set L₀ : ℝ := Real.log ((A₀ - 1 : ℕ) : ℝ)
  have hL0_ge11 : 11 ≤ L₀ := by dsimp [L₀]; simpa using Real.log_le_log (Real.exp_pos 11) hexp11
  have hL0_pos : 0 < L₀ := by linarith
  have hlogB_pos : 0 < Real.log (B : ℝ) := by
    have hle : ((A₀ - 1 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show A₀ - 1 ≤ B by lia)
    exact lt_of_lt_of_le hL0_pos (Real.log_le_log (by exact_mod_cast (show 0 < A₀ - 1 by lia)) hle)
  let ϕ : ℕ → ℝ := fun m => τ m * invNLogSh (m : ℝ)
  have h0_prev : ϕ (A₀ - 1) = 0 := by dsimp [ϕ, τ]; rw [trapezoidWeight_zero_of_le (by lia), zero_mul]
  have h0_lo : ϕ A₀ = 0 := by dsimp [ϕ, τ]; rw [trapezoidWeight_zero_of_le le_rfl, zero_mul]
  have h0_hi : ϕ B₁ = 0 := by dsimp [ϕ, τ]; rw [trapezoidWeight_zero_of_ge h1 h2 h3 le_rfl, zero_mul]
  have h0_next : ϕ (B₁ + 1) = 0 := by dsimp [ϕ, τ]; rw [trapezoidWeight_zero_of_ge h1 h2 h3 (by lia), zero_mul]
  have hwron := discrete_wronskian_sum_gen (by lia) (by lia) ϕ h0_prev h0_lo h0_hi h0_next
  have hdiff_eq :
      (∑ m ∈ Finset.Icc A₀ B₁, τ m * (ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ)))) -
        (∑ m ∈ Finset.Icc A₀ B₁, τ m / ((m : ℝ) * Real.log (m : ℝ))) =
      ∑ m ∈ Finset.Icc A₀ B₁, R_psi1_sh m * (ϕ (m + 1) - 2 * ϕ m + ϕ (m - 1)) := by
    have h1' : ∑ m ∈ Finset.Icc A₀ B₁, τ m * (ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ))) =
        ∑ m ∈ Finset.Icc A₀ B₁, ϕ m * ArithmeticFunction.vonMangoldt m := by
      refine Finset.sum_congr rfl fun m _ => ?_; dsimp [ϕ, invNLogSh]; ring
    have h2' : ∑ m ∈ Finset.Icc A₀ B₁, τ m / ((m : ℝ) * Real.log (m : ℝ)) =
        ∑ m ∈ Finset.Icc A₀ B₁, ϕ m := by
      refine Finset.sum_congr rfl fun m _ => ?_; dsimp [ϕ, invNLogSh]; ring
    rw [h1', h2', hwron]; ring
  rw [hdiff_eq]
  have hR_bound : ∀ {c m : ℕ}, 1 ≤ c → c ≤ m →
      |R_psi1_sh m| ≤
        ((3 / 10 : ℝ) / Real.sqrt (c : ℝ) + 25 / (c : ℝ) + 24 / ((c : ℝ) * Real.sqrt (c : ℝ))) *
          (m : ℝ) ^ 2 := by
    intro c m hc hcm
    have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by lia)
    have hcmR : (c : ℝ) ≤ (m : ℝ) := by exact_mod_cast hcm
    have hsharp := abs_cesaroPsi1_sub_half_sq_sharp_of_grh hGRH hm_pos
    have hm32 : (m : ℝ) ^ (3 / 2 : ℝ) = (m : ℝ) ^ 2 / Real.sqrt (m : ℝ) := by
      rw [eq_div_iff (Real.sqrt_pos.mpr hm_pos).ne', Real.sqrt_eq_rpow, ← Real.rpow_add hm_pos]
      norm_num
    have hbase : |R_psi1_sh m| ≤
        ((3 / 10 : ℝ) / Real.sqrt (m : ℝ) + 25 / (m : ℝ) + 24 / ((m : ℝ) * Real.sqrt (m : ℝ))) *
          (m : ℝ) ^ 2 := by
      dsimp [R_psi1_sh]
      refine hsharp.trans_eq ?_
      rw [hm32]
      have hsq_m : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
      field_simp [hm_pos.ne', (Real.sqrt_pos.mpr hm_pos).ne']
      nlinarith [hsq_m]
    refine hbase.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    have hs1 := Real.sqrt_le_sqrt hcmR
    have h1' : (3 / 10 : ℝ) / Real.sqrt (m : ℝ) ≤ (3 / 10 : ℝ) / Real.sqrt (c : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hc_pos) hs1
    have h2' : 25 / (m : ℝ) ≤ 25 / (c : ℝ) := div_le_div_of_nonneg_left (by norm_num) hc_pos hcmR
    have h3' : 24 / ((m : ℝ) * Real.sqrt (m : ℝ)) ≤ 24 / ((c : ℝ) * Real.sqrt (c : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (mul_pos hc_pos (Real.sqrt_pos.mpr hc_pos))
        (mul_le_mul hcmR hs1 (Real.sqrt_nonneg _) hm_pos.le)
    linarith
  let Δτ : ℕ → ℝ := fun k => τ (k + 1) - τ k
  let Δg : ℕ → ℝ := fun k => invNLogSh ((k + 1 : ℕ) : ℝ) - invNLogSh (k : ℝ)
  have hleib : ∀ m ∈ Finset.Icc A₀ B₁,
      ϕ (m + 1) - 2 * ϕ m + ϕ (m - 1) =
        (Δτ m - Δτ (m - 1)) * invNLogSh (m : ℝ) +
          Δτ m * Δg m + Δτ (m - 1) * Δg (m - 1) +
          τ m * (invNLogSh ((m + 1 : ℕ) : ℝ) - 2 * invNLogSh (m : ℝ) + invNLogSh ((m - 1 : ℕ) : ℝ)) := by
    intro m hm
    have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; lia
    dsimp [ϕ, Δτ, Δg]; rw [show m - 1 + 1 = m by lia]; ring
  have hsplit : |∑ m ∈ Finset.Icc A₀ B₁, R_psi1_sh m * (ϕ (m + 1) - 2 * ϕ m + ϕ (m - 1))| ≤
      (∑ m ∈ Finset.Icc A₀ B₁, |R_psi1_sh m| * |Δτ m - Δτ (m - 1)| * invNLogSh (m : ℝ)) +
      (∑ m ∈ Finset.Icc A₀ B₁, |R_psi1_sh m| * |Δτ m * Δg m|) +
      (∑ m ∈ Finset.Icc A₀ B₁, |R_psi1_sh m| * |Δτ (m - 1) * Δg (m - 1)|) +
      (∑ m ∈ Finset.Icc A₀ B₁, |R_psi1_sh m| * τ m *
        |invNLogSh ((m + 1 : ℕ) : ℝ) - 2 * invNLogSh (m : ℝ) + invNLogSh ((m - 1 : ℕ) : ℝ)|) := by
    calc |∑ m ∈ Finset.Icc A₀ B₁, R_psi1_sh m * (ϕ (m + 1) - 2 * ϕ m + ϕ (m - 1))|
        ≤ ∑ m ∈ Finset.Icc A₀ B₁, |R_psi1_sh m * (ϕ (m + 1) - 2 * ϕ m + ϕ (m - 1))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Icc A₀ B₁,
            (|R_psi1_sh m| * |Δτ m - Δτ (m - 1)| * invNLogSh (m : ℝ) +
              |R_psi1_sh m| * |Δτ m * Δg m| +
              |R_psi1_sh m| * |Δτ (m - 1) * Δg (m - 1)| +
              |R_psi1_sh m| * τ m *
                |invNLogSh ((m + 1 : ℕ) : ℝ) - 2 * invNLogSh (m : ℝ) + invNLogSh ((m - 1 : ℕ) : ℝ)|) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [hleib m hm, abs_mul]
          have hτ_nn : 0 ≤ τ m := (trapezoidWeight_bounds h1 h2 h3 m).1
          have hg_nn : 0 ≤ invNLogSh (m : ℝ) := by
            unfold invNLogSh
            have hm_ge : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by have := (Finset.mem_Icc.mp hm).1; lia)
            exact div_nonneg zero_le_one (mul_nonneg (by linarith) (Real.log_nonneg (by linarith)))
          have htri : |(Δτ m - Δτ (m - 1)) * invNLogSh (m : ℝ) +
              Δτ m * Δg m + Δτ (m - 1) * Δg (m - 1) +
              τ m * (invNLogSh ((m + 1 : ℕ) : ℝ) - 2 * invNLogSh (m : ℝ) + invNLogSh ((m - 1 : ℕ) : ℝ))| ≤
              |Δτ m - Δτ (m - 1)| * invNLogSh (m : ℝ) +
                |Δτ m * Δg m| + |Δτ (m - 1) * Δg (m - 1)| +
                τ m * |invNLogSh ((m + 1 : ℕ) : ℝ) - 2 * invNLogSh (m : ℝ) + invNLogSh ((m - 1 : ℕ) : ℝ)| := by
            have t1 := abs_add_le ((Δτ m - Δτ (m - 1)) * invNLogSh (m : ℝ) + Δτ m * Δg m + Δτ (m - 1) * Δg (m - 1))
              (τ m * (invNLogSh ((m + 1 : ℕ) : ℝ) - 2 * invNLogSh (m : ℝ) + invNLogSh ((m - 1 : ℕ) : ℝ)))
            have t2 := abs_add_le ((Δτ m - Δτ (m - 1)) * invNLogSh (m : ℝ) + Δτ m * Δg m) (Δτ (m - 1) * Δg (m - 1))
            have t3 := abs_add_le ((Δτ m - Δτ (m - 1)) * invNLogSh (m : ℝ)) (Δτ m * Δg m)
            rw [abs_mul, abs_of_nonneg hg_nn] at t3
            rw [abs_mul, abs_of_nonneg hτ_nn] at t1
            linarith
          have hm_le := mul_le_mul_of_nonneg_left htri (abs_nonneg (R_psi1_sh m))
          linarith
      _ = _ := by simp only [Finset.sum_add_distrib]
  have hterm1 : ∑ m ∈ Finset.Icc A₀ B₁, |R_psi1_sh m| * |Δτ m - Δτ (m - 1)| * invNLogSh (m : ℝ) ≤
      E₀ * (((A₀ : ℝ) + (A : ℝ)) / (((A - A₀ : ℕ) : ℝ) * L₀)) +
        E_B * (((B : ℝ) + (B₁ : ℝ)) / (((B₁ - B : ℕ) : ℝ) * Real.log (B : ℝ))) := by
    have hkink : ∀ m ∈ Finset.Icc A₀ B₁,
        |Δτ m - Δτ (m - 1)| ≤
          (if m = A₀ then 1 / ((A - A₀ : ℕ) : ℝ) else 0) +
          (if m = A then 1 / ((A - A₀ : ℕ) : ℝ) else 0) +
          (if m = B then 1 / ((B₁ - B : ℕ) : ℝ) else 0) +
          (if m = B₁ then 1 / ((B₁ - B : ℕ) : ℝ) else 0) := by
      intro m hm
      have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; lia
      have hd1 : Δτ m = (if A₀ ≤ m ∧ m < A then 1 / ((A - A₀ : ℕ) : ℝ) else 0) -
          (if B ≤ m ∧ m < B₁ then 1 / ((B₁ - B : ℕ) : ℝ) else 0) :=
        trapezoidWeight_succ_sub h1 h2 h3 m
      have hd2 : Δτ (m - 1) = (if A₀ ≤ m - 1 ∧ m - 1 < A then 1 / ((A - A₀ : ℕ) : ℝ) else 0) -
          (if B ≤ m - 1 ∧ m - 1 < B₁ then 1 / ((B₁ - B : ℕ) : ℝ) else 0) :=
        trapezoidWeight_succ_sub h1 h2 h3 (m - 1)
      rw [hd1, hd2]
      have hL_diff :
          |(if A₀ ≤ m ∧ m < A then (1 : ℝ) / ((A - A₀ : ℕ) : ℝ) else 0) -
            (if A₀ ≤ m - 1 ∧ m - 1 < A then 1 / ((A - A₀ : ℕ) : ℝ) else 0)| ≤
          (if m = A₀ then 1 / ((A - A₀ : ℕ) : ℝ) else 0) +
            (if m = A then 1 / ((A - A₀ : ℕ) : ℝ) else 0) :=
        abs_ind_step_le (by positivity) h1 hm1
      have hR_diff :
          |(if B ≤ m ∧ m < B₁ then (1 : ℝ) / ((B₁ - B : ℕ) : ℝ) else 0) -
            (if B ≤ m - 1 ∧ m - 1 < B₁ then 1 / ((B₁ - B : ℕ) : ℝ) else 0)| ≤
          (if m = B then 1 / ((B₁ - B : ℕ) : ℝ) else 0) +
            (if m = B₁ then 1 / ((B₁ - B : ℕ) : ℝ) else 0) :=
        abs_ind_step_le (by positivity) h3 hm1
      have hsub := abs_sub
        ((if A₀ ≤ m ∧ m < A then (1 : ℝ) / ((A - A₀ : ℕ) : ℝ) else 0) -
          (if A₀ ≤ m - 1 ∧ m - 1 < A then 1 / ((A - A₀ : ℕ) : ℝ) else 0))
        ((if B ≤ m ∧ m < B₁ then (1 : ℝ) / ((B₁ - B : ℕ) : ℝ) else 0) -
          (if B ≤ m - 1 ∧ m - 1 < B₁ then 1 / ((B₁ - B : ℕ) : ℝ) else 0))
      have heq : ((if A₀ ≤ m ∧ m < A then (1 : ℝ) / ((A - A₀ : ℕ) : ℝ) else 0) -
          (if B ≤ m ∧ m < B₁ then 1 / ((B₁ - B : ℕ) : ℝ) else 0)) -
          ((if A₀ ≤ m - 1 ∧ m - 1 < A then 1 / ((A - A₀ : ℕ) : ℝ) else 0) -
          (if B ≤ m - 1 ∧ m - 1 < B₁ then 1 / ((B₁ - B : ℕ) : ℝ) else 0)) =
          ((if A₀ ≤ m ∧ m < A then (1 : ℝ) / ((A - A₀ : ℕ) : ℝ) else 0) -
          (if A₀ ≤ m - 1 ∧ m - 1 < A then 1 / ((A - A₀ : ℕ) : ℝ) else 0)) -
          ((if B ≤ m ∧ m < B₁ then 1 / ((B₁ - B : ℕ) : ℝ) else 0) -
          (if B ≤ m - 1 ∧ m - 1 < B₁ then 1 / ((B₁ - B : ℕ) : ℝ) else 0)) := by ring
      rw [heq]; linarith
    have hle1 : ∑ m ∈ Finset.Icc A₀ B₁, |R_psi1_sh m| * |Δτ m - Δτ (m - 1)| * invNLogSh (m : ℝ) ≤
        |R_psi1_sh A₀| * (1 / ((A - A₀ : ℕ) : ℝ)) * invNLogSh (A₀ : ℝ) +
        |R_psi1_sh A| * (1 / ((A - A₀ : ℕ) : ℝ)) * invNLogSh (A : ℝ) +
        |R_psi1_sh B| * (1 / ((B₁ - B : ℕ) : ℝ)) * invNLogSh (B : ℝ) +
        |R_psi1_sh B₁| * (1 / ((B₁ - B : ℕ) : ℝ)) * invNLogSh (B₁ : ℝ) := by
      have h1' : ∑ m ∈ Finset.Icc A₀ B₁, |R_psi1_sh m| * |Δτ m - Δτ (m - 1)| * invNLogSh (m : ℝ) ≤
          ∑ m ∈ Finset.Icc A₀ B₁,
            ((if m = A₀ then |R_psi1_sh m| * (1 / ((A - A₀ : ℕ) : ℝ)) * invNLogSh (m : ℝ) else 0) +
             (if m = A then |R_psi1_sh m| * (1 / ((A - A₀ : ℕ) : ℝ)) * invNLogSh (m : ℝ) else 0) +
             (if m = B then |R_psi1_sh m| * (1 / ((B₁ - B : ℕ) : ℝ)) * invNLogSh (m : ℝ) else 0) +
             (if m = B₁ then |R_psi1_sh m| * (1 / ((B₁ - B : ℕ) : ℝ)) * invNLogSh (m : ℝ) else 0)) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hg_nn : 0 ≤ invNLogSh (m : ℝ) := by
          unfold invNLogSh
          have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by have := (Finset.mem_Icc.mp hm).1; lia)
          exact div_nonneg zero_le_one (mul_nonneg (by linarith) (Real.log_nonneg (by linarith)))
        have hkm := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hkink m hm) (abs_nonneg (R_psi1_sh m))) hg_nn
        refine hkm.trans_eq ?_
        split_ifs <;> ring
      refine h1'.trans_eq ?_
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_Icc,
        le_rfl, (show A₀ ≤ B₁ by lia), (show A₀ ≤ A by lia), (show A ≤ B₁ by lia),
        (show A₀ ≤ B by lia), (show B ≤ B₁ by lia), and_self, ↓reduceIte]
    have hlog_ge : ∀ n : ℕ, A₀ ≤ n → L₀ ≤ Real.log (n : ℝ) := fun n hn =>
      Real.log_le_log (by exact_mod_cast (show 0 < A₀ - 1 by lia))
        (by exact_mod_cast (show A₀ - 1 ≤ n by lia))
    have hlog_geB : ∀ n : ℕ, B ≤ n → Real.log (B : ℝ) ≤ Real.log (n : ℝ) := fun n hn =>
      Real.log_le_log hB_pos (by exact_mod_cast hn)
    have hpt : ∀ (n : ℕ) (c : ℕ) (L : ℝ) (H : ℕ), 1 ≤ c → c ≤ n → 0 < L → L ≤ Real.log (n : ℝ) → 0 < H →
        |R_psi1_sh n| * (1 / (H : ℝ)) * invNLogSh (n : ℝ) ≤
          ((3 / 10 : ℝ) / Real.sqrt (c : ℝ) + 25 / (c : ℝ) + 24 / ((c : ℝ) * Real.sqrt (c : ℝ))) *
            ((n : ℝ) / ((H : ℝ) * L)) := by
      intro n c L H hc hcn hL hLn hH
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by lia)
      have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hL hLn
      have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
      have hR := hR_bound hc hcn
      calc |R_psi1_sh n| * (1 / (H : ℝ)) * invNLogSh (n : ℝ)
          ≤ (((3 / 10 : ℝ) / Real.sqrt (c : ℝ) + 25 / (c : ℝ) + 24 / ((c : ℝ) * Real.sqrt (c : ℝ))) *
              (n : ℝ) ^ 2) * (1 / (H : ℝ)) * (1 / ((n : ℝ) * Real.log (n : ℝ))) := by
            unfold invNLogSh
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR (by positivity)) (by positivity)
        _ = ((3 / 10 : ℝ) / Real.sqrt (c : ℝ) + 25 / (c : ℝ) + 24 / ((c : ℝ) * Real.sqrt (c : ℝ))) *
              ((n : ℝ) / ((H : ℝ) * Real.log (n : ℝ))) := by
            field_simp [hn_pos.ne', hlogn_pos.ne', hH_pos.ne']
        _ ≤ ((3 / 10 : ℝ) / Real.sqrt (c : ℝ) + 25 / (c : ℝ) + 24 / ((c : ℝ) * Real.sqrt (c : ℝ))) *
              ((n : ℝ) / ((H : ℝ) * L)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact div_le_div_of_nonneg_left hn_pos.le (mul_pos hH_pos hL)
              (mul_le_mul_of_nonneg_left hLn hH_pos.le)
    have hA0_pt := hpt A₀ A₀ L₀ (A - A₀) (by lia) le_rfl hL0_pos (hlog_ge A₀ le_rfl) (by lia)
    have hA_pt := hpt A A₀ L₀ (A - A₀) (by lia) (by lia) hL0_pos (hlog_ge A (by lia)) (by lia)
    have hB_pt := hpt B B (Real.log (B : ℝ)) (B₁ - B) (by lia) le_rfl hlogB_pos le_rfl (by lia)
    have hB1_pt := hpt B₁ B (Real.log (B : ℝ)) (B₁ - B) (by lia) (by lia) hlogB_pos (hlog_geB B₁ (by lia)) (by lia)
    have heqL : E₀ * ((A₀ : ℝ) / (((A - A₀ : ℕ) : ℝ) * L₀)) + E₀ * ((A : ℝ) / (((A - A₀ : ℕ) : ℝ) * L₀)) =
        E₀ * (((A₀ : ℝ) + (A : ℝ)) / (((A - A₀ : ℕ) : ℝ) * L₀)) := by ring
    have heqR : E_B * ((B : ℝ) / (((B₁ - B : ℕ) : ℝ) * Real.log (B : ℝ))) +
        E_B * ((B₁ : ℝ) / (((B₁ - B : ℕ) : ℝ) * Real.log (B : ℝ))) =
        E_B * (((B : ℝ) + (B₁ : ℝ)) / (((B₁ - B : ℕ) : ℝ) * Real.log (B : ℝ))) := by ring
    linarith
  have hcross0 := trapezoid_cross_term_le hGRH h1 h2 h3 hA0_ge10 hexp11 0 (by lia)
  have hcross1 := trapezoid_cross_term_le hGRH h1 h2 h3 hA0_ge10 hexp11 1 le_rfl
  have hterm4 := trapezoid_second_diff_term_le hGRH h1 h2 h3 hA0_ge10 hexp11
  dsimp only at hcross0 hcross1 hterm4
  simp only [Nat.sub_zero] at hcross0
  have h2L : (2 * ((A : ℝ) / (A₀ : ℝ)) * E₀) / L₀ + (2 * ((A : ℝ) / (A₀ : ℝ)) * E₀) / L₀ =
      (4 * ((A : ℝ) / (A₀ : ℝ)) * E₀) / L₀ := by ring
  have h2R : (2 * ((B₁ : ℝ) / (B : ℝ)) * E_B) / Real.log (B : ℝ) +
      (2 * ((B₁ : ℝ) / (B : ℝ)) * E_B) / Real.log (B : ℝ) =
      (4 * ((B₁ : ℝ) / (B : ℝ)) * E_B) / Real.log (B : ℝ) := by ring
  dsimp only [τ, Δτ, Δg, E₀, E_B, L₀] at hsplit hterm1 hcross0 hcross1 hterm4 h2L h2R ⊢
  linarith [hsplit, hterm1, hcross0, hcross1, hterm4, h2L, h2R]

theorem sum_nonprime_vonMangoldt_div_le {A B : ℕ} (hA : 3 ≤ A) (hAB : A ≤ B) :
    ∑ m ∈ (Finset.Ioc A B).filter (fun m => ¬ m.Prime),
      ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ)) ≤
      126 / (Real.sqrt (A : ℝ) * Real.log (A : ℝ)) := by
  let D : ℕ → ℝ := fun n => Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ)
  have hD_step : ∀ m : ℕ, 1 ≤ m →
      D m - D (m - 1) = if ¬ m.Prime then ArithmeticFunction.vonMangoldt m else 0 := by
    intro m hm
    have hpsi : Chebyshev.psi (m : ℝ) - Chebyshev.psi ((m - 1 : ℕ) : ℝ) =
        ArithmeticFunction.vonMangoldt m := by
      unfold Chebyshev.psi
      rw [Nat.floor_natCast, Nat.floor_natCast]
      have hm_eq : m = (m - 1) + 1 := by lia
      conv_lhs => arg 1; rw [hm_eq, Finset.sum_Ioc_succ_top (by lia)]
      rw [← hm_eq, add_sub_cancel_left]
    have hth := chebyshev_theta_nat_sub hm
    dsimp [D]
    by_cases hp : m.Prime
    · simp only [hp, not_true_eq_false, ↓reduceIte] at hth ⊢
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp] at hpsi
      linarith
    · simp only [hp, not_false_eq_true, ↓reduceIte] at hth ⊢
      linarith
  have hD_nn : ∀ n : ℕ, 0 ≤ D n := by
    intro n; dsimp [D]
    unfold Chebyshev.psi Chebyshev.theta
    rw [Nat.floor_natCast]
    have h1 : ∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime, Real.log (p : ℝ) =
        ∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime, ArithmeticFunction.vonMangoldt p :=
      Finset.sum_congr rfl fun p hp => (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2).symm
    rw [h1]
    have hle : ∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime, ArithmeticFunction.vonMangoldt p ≤
        ∑ m ∈ Finset.Ioc 0 n, ArithmeticFunction.vonMangoldt m :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset Nat.Prime (Finset.Ioc 0 n))
        fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
    linarith
  have hD_le : ∀ n : ℕ, D n ≤ 18 * Real.sqrt (n : ℝ) := by
    intro n
    have h := abs_le.mp (abs_theta_sub_psi_le_18_sqrt (n : ℝ))
    dsimp [D]; linarith
  have hlhs : ∑ m ∈ (Finset.Ioc A B).filter (fun m => ¬ m.Prime),
        ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ)) =
      ∑ m ∈ Finset.Ioc A B, (D m - D (m - 1)) * invNLogSh (m : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; lia
    rw [hD_step m hm1]; unfold invNLogSh; split_ifs <;> ring
  rw [hlhs, abel_sum_Ioc D (fun n => invNLogSh (n : ℝ)) hAB]
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by lia)
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by lia)
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < A by lia))
  have hlogB_pos : 0 < Real.log (B : ℝ) := lt_of_lt_of_le hlogA_pos (Real.log_le_log hA_pos (by exact_mod_cast hAB))
  have hhe1 : Real.exp 1 ≤ (A : ℝ) := by
    have : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have : (3 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    linarith
  have hbd_B : D B * invNLogSh (B : ℝ) ≤ 18 / (Real.sqrt (A : ℝ) * Real.log (A : ℝ)) := by
    calc D B * invNLogSh (B : ℝ)
        ≤ (18 * Real.sqrt (B : ℝ)) * (1 / ((B : ℝ) * Real.log (B : ℝ))) := by
          unfold invNLogSh
          exact mul_le_mul_of_nonneg_right (hD_le B) (by positivity)
      _ = 18 / (Real.sqrt (B : ℝ) * Real.log (B : ℝ)) := by
          have hsqB : Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ) = (B : ℝ) := Real.mul_self_sqrt hB_pos.le
          field_simp [hB_pos.ne', (Real.sqrt_pos.mpr hB_pos).ne', hlogB_pos.ne']
          nlinarith [hsqB]
      _ ≤ 18 / (Real.sqrt (A : ℝ) * Real.log (A : ℝ)) := by
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
          exact mul_le_mul (Real.sqrt_le_sqrt (by exact_mod_cast hAB))
            (Real.log_le_log hA_pos (by exact_mod_cast hAB)) hlogA_pos.le (Real.sqrt_nonneg _)
  have hbd_A : 0 ≤ D A * invNLogSh (A : ℝ) := mul_nonneg (hD_nn A) (by unfold invNLogSh; positivity)
  have hbd_sum : ∑ n ∈ Finset.Ico A B, D n * (invNLogSh (n : ℝ) - invNLogSh ((n + 1 : ℕ) : ℝ)) ≤
      108 / (Real.sqrt (A : ℝ) * Real.log (A : ℝ)) := by
    have hterm2 : ∀ n ∈ Finset.Ico A B,
        D n * (invNLogSh (n : ℝ) - invNLogSh ((n + 1 : ℕ) : ℝ)) ≤
          (36 / Real.log (A : ℝ)) * (3 / Real.sqrt (n : ℝ) - 3 / Real.sqrt ((n + 1 : ℕ) : ℝ)) := by
      intro n hn
      have hnA : A ≤ n := (Finset.mem_Ico.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by lia)
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by lia)
      have hsub := invNLogSh_sub_le (a := (n : ℝ)) (b := ((n + 1 : ℕ) : ℝ))
        (hhe1.trans (by exact_mod_cast hnA)) (by exact_mod_cast Nat.le_succ n)
      have hsub1 : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
      rw [hsub1, mul_one] at hsub
      have hlogn : Real.log (A : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hA_pos (by exact_mod_cast hnA)
      have hsq_step : (1 : ℝ) / (Real.sqrt (n : ℝ) * ((n + 1 : ℕ) : ℝ)) ≤
          3 / Real.sqrt (n : ℝ) - 3 / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
        set s1 := Real.sqrt ((n + 1 : ℕ) : ℝ)
        set s2 := Real.sqrt (n : ℝ)
        have hs1 : 0 < s1 := Real.sqrt_pos.mpr hn1_pos
        have hs2 : 0 < s2 := Real.sqrt_pos.mpr hn_pos
        have hle_s : s2 ≤ s1 := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
        have hdiff_sq : s1 ^ 2 - s2 ^ 2 = 1 := by
          rw [Real.sq_sqrt hn1_pos.le, Real.sq_sqrt hn_pos.le]; push_cast; ring
        have hrat : 3 / s2 - 3 / s1 = 3 / (s2 * s1 * (s1 + s2)) := by
          field_simp [hs1.ne', hs2.ne', (show s1 + s2 ≠ 0 by linarith)]; nlinarith [hdiff_sq]
        rw [hrat]
        have hden : s2 * s1 * (s1 + s2) ≤ 3 * (s2 * ((n + 1 : ℕ) : ℝ)) := by
          have hsq1 : s1 ^ 2 = ((n + 1 : ℕ) : ℝ) := Real.sq_sqrt hn1_pos.le
          have h12 : s1 * s2 ≤ s1 ^ 2 := by nlinarith
          nlinarith [mul_nonneg hs2.le (sub_nonneg.mpr h12)]
        have h1' : 3 / (3 * (s2 * ((n + 1 : ℕ) : ℝ))) ≤ 3 / (s2 * s1 * (s1 + s2)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
        have h2' : 3 / (3 * (s2 * ((n + 1 : ℕ) : ℝ))) = 1 / (s2 * ((n + 1 : ℕ) : ℝ)) := by ring
        linarith
      calc D n * (invNLogSh (n : ℝ) - invNLogSh ((n + 1 : ℕ) : ℝ))
          ≤ (18 * Real.sqrt (n : ℝ)) * (2 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ))) :=
            mul_le_mul (hD_le n) hsub
              (sub_nonneg.mpr (invNLogSh_antitoneOn (Set.mem_Ioi.mpr (by exact_mod_cast (show 1 < n by lia)))
                (Set.mem_Ioi.mpr (by exact_mod_cast (show 1 < n + 1 by lia)))
                (by exact_mod_cast Nat.le_succ n))) (by positivity)
        _ = (36 / Real.log (n : ℝ)) * (1 / (Real.sqrt (n : ℝ) * ((n + 1 : ℕ) : ℝ))) := by
            have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
            have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlogA_pos hlogn
            field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne', hn1_pos.ne', hlogn_pos.ne']
            nlinarith [hsqn]
        _ ≤ (36 / Real.log (A : ℝ)) * (1 / (Real.sqrt (n : ℝ) * ((n + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hlogA_pos hlogn) (by positivity)
        _ ≤ (36 / Real.log (A : ℝ)) * (3 / Real.sqrt (n : ℝ) - 3 / Real.sqrt ((n + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hsq_step (by positivity)
    calc ∑ n ∈ Finset.Ico A B, D n * (invNLogSh (n : ℝ) - invNLogSh ((n + 1 : ℕ) : ℝ))
        ≤ ∑ n ∈ Finset.Ico A B, (36 / Real.log (A : ℝ)) *
            (3 / Real.sqrt (n : ℝ) - 3 / Real.sqrt ((n + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum hterm2
      _ = (36 / Real.log (A : ℝ)) * ∑ n ∈ Finset.Ico A B,
            (3 / Real.sqrt (n : ℝ) - 3 / Real.sqrt ((n + 1 : ℕ) : ℝ)) := by
          rw [← Finset.mul_sum]
      _ = (36 / Real.log (A : ℝ)) * (3 / Real.sqrt (A : ℝ) - 3 / Real.sqrt (B : ℝ)) := by
          congr 1
          rw [Finset.sum_Ico_eq_sum_range]
          have htele := Finset.sum_range_sub' (fun j : ℕ => 3 / Real.sqrt ((A + j : ℕ) : ℝ)) (B - A)
          simp only [Nat.add_zero, Nat.add_sub_cancel' hAB, Nat.add_assoc] at htele ⊢
          exact htele
      _ ≤ (36 / Real.log (A : ℝ)) * (3 / Real.sqrt (A : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have : 0 ≤ 3 / Real.sqrt (B : ℝ) := by positivity
          linarith
      _ = 108 / (Real.sqrt (A : ℝ) * Real.log (A : ℝ)) := by ring
  linarith [show (18 : ℝ) / (Real.sqrt (A : ℝ) * Real.log (A : ℝ)) +
    108 / (Real.sqrt (A : ℝ) * Real.log (A : ℝ)) = 126 / (Real.sqrt (A : ℝ) * Real.log (A : ℝ)) by ring]

theorem abs_sum_trapezoid_prime_inv_sub_main_le_of_grh
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {A₀ A B B₁ : ℕ} (h1 : A₀ < A) (h2 : A ≤ B) (h3 : B < B₁)
    (hexp11 : Real.exp 11 ≤ ((A₀ - 1 : ℕ) : ℝ)) :
    let τ := trapezoidWeight A₀ A B B₁
    let E₀ : ℝ := (3 / 10 : ℝ) / Real.sqrt (A₀ : ℝ) + 25 / (A₀ : ℝ) +
        24 / ((A₀ : ℝ) * Real.sqrt (A₀ : ℝ))
    let E_B : ℝ := (3 / 10 : ℝ) / Real.sqrt (B : ℝ) + 25 / (B : ℝ) +
        24 / ((B : ℝ) * Real.sqrt (B : ℝ))
    |∑ p ∈ (Finset.Icc A₀ B₁).filter Nat.Prime, τ p / (p : ℝ) -
        ∑ m ∈ Finset.Icc A₀ B₁, τ m / ((m : ℝ) * Real.log (m : ℝ))| ≤
      E₀ * (((A₀ : ℝ) + (A : ℝ)) / (((A - A₀ : ℕ) : ℝ) * Real.log ((A₀ - 1 : ℕ) : ℝ))) +
      E_B * (((B : ℝ) + (B₁ : ℝ)) / (((B₁ - B : ℕ) : ℝ) * Real.log (B : ℝ))) +
      (4 * ((A : ℝ) / (A₀ : ℝ)) * E₀) / Real.log ((A₀ - 1 : ℕ) : ℝ) +
      (4 * ((B₁ : ℝ) / (B : ℝ)) * E_B) / Real.log (B : ℝ) +
      (6 * ((3 / 10 : ℝ) + 25 / Real.sqrt (A₀ : ℝ) + 24 / (A₀ : ℝ))) /
        (Real.sqrt ((A₀ - 2 : ℕ) : ℝ) * Real.log ((A₀ - 1 : ℕ) : ℝ)) +
      126 / (Real.sqrt (A₀ : ℝ) * Real.log (A₀ : ℝ)) := by
  intro τ E₀ E_B
  have he11 : (50000 : ℝ) < Real.exp 11 := by
    have he : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h1' : (50000 : ℝ) < (2718 / 1000 : ℝ) ^ (11 : ℕ) := by norm_num
    have h2' : (Real.exp 1) ^ (11 : ℕ) = Real.exp 11 := by rw [← Real.exp_nat_mul]; norm_num
    exact lt_of_lt_of_le h1' ((pow_le_pow_left₀ (by norm_num) he 11).trans_eq h2')
  have hA0_ge10 : 10 ≤ A₀ := by
    by_contra hlt
    have : ((A₀ - 1 : ℕ) : ℝ) ≤ 9 := by exact_mod_cast (show A₀ - 1 ≤ 9 by lia)
    linarith
  have hv := abs_sum_trapezoid_vonMangoldt_sub_main_le_of_grh hGRH h1 h2 h3 hexp11
  have hsplit : ∑ m ∈ Finset.Icc A₀ B₁,
        τ m * (ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ))) =
      (∑ p ∈ (Finset.Icc A₀ B₁).filter Nat.Prime, τ p / (p : ℝ)) +
      ∑ m ∈ (Finset.Icc A₀ B₁).filter (fun m => ¬ m.Prime),
        τ m * (ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ))) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc A₀ B₁) Nat.Prime]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    rcases Finset.mem_filter.mp hp with ⟨_, hpr⟩
    rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
    have hlogp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hpr.one_lt)).ne'
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpr.ne_zero
    field_simp [hlogp, hp0]
  have hpp_nn : 0 ≤ ∑ m ∈ (Finset.Icc A₀ B₁).filter (fun m => ¬ m.Prime),
      τ m * (ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ))) := by
    refine Finset.sum_nonneg fun m hm => ?_
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1; lia)
    exact mul_nonneg (trapezoidWeight_bounds h1 h2 h3 m).1
      (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))))
  have hpp_ub : ∑ m ∈ (Finset.Icc A₀ B₁).filter (fun m => ¬ m.Prime),
        τ m * (ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ))) ≤
      126 / (Real.sqrt (A₀ : ℝ) * Real.log (A₀ : ℝ)) := by
    have h1' : ∑ m ∈ (Finset.Icc A₀ B₁).filter (fun m => ¬ m.Prime),
          τ m * (ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ))) =
        ∑ m ∈ (Finset.Ioc A₀ B₁).filter (fun m => ¬ m.Prime),
          τ m * (ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ))) := by
      refine (Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)).symm
      · intro m hm; rcases Finset.mem_filter.mp hm with ⟨hI, hnp⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ioc.mp hI).1.le, (Finset.mem_Ioc.mp hI).2⟩, hnp⟩
      · intro m hm
        rcases Finset.mem_sdiff.mp hm with ⟨hm1, hm2⟩
        rcases Finset.mem_filter.mp hm1 with ⟨hI, hnp⟩
        have hmEq : m = A₀ := by
          by_contra hne
          exact hm2 (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Icc.mp hI).1; lia, (Finset.mem_Icc.mp hI).2⟩, hnp⟩)
        subst hmEq; dsimp [τ]; rw [trapezoidWeight_zero_of_le le_rfl, zero_mul]
    rw [h1']
    refine (Finset.sum_le_sum fun m hm => ?_).trans (sum_nonprime_vonMangoldt_div_le (by lia) (by lia))
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1; lia)
    have hnn : 0 ≤ ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ)) :=
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (mul_nonneg (by linarith) (Real.log_nonneg (by linarith)))
    calc τ m * (ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ)))
        ≤ 1 * (ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ))) :=
          mul_le_mul_of_nonneg_right (trapezoidWeight_bounds h1 h2 h3 m).2 hnn
      _ = _ := one_mul _
  have htri : |∑ p ∈ (Finset.Icc A₀ B₁).filter Nat.Prime, τ p / (p : ℝ) -
        ∑ m ∈ Finset.Icc A₀ B₁, τ m / ((m : ℝ) * Real.log (m : ℝ))| ≤
      |∑ m ∈ Finset.Icc A₀ B₁, τ m * (ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ))) -
        ∑ m ∈ Finset.Icc A₀ B₁, τ m / ((m : ℝ) * Real.log (m : ℝ))| +
      ∑ m ∈ (Finset.Icc A₀ B₁).filter (fun m => ¬ m.Prime),
        τ m * (ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ))) := by
    rw [hsplit]
    set P := ∑ p ∈ (Finset.Icc A₀ B₁).filter Nat.Prime, τ p / (p : ℝ)
    set Q := ∑ m ∈ (Finset.Icc A₀ B₁).filter (fun m => ¬ m.Prime),
      τ m * (ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ)))
    set M := ∑ m ∈ Finset.Icc A₀ B₁, τ m / ((m : ℝ) * Real.log (m : ℝ))
    have h := abs_sub (P + Q - M) Q
    rw [show P + Q - M - Q = P - M by ring, abs_of_nonneg hpp_nn] at h
    exact h
  linarith

lemma sum_Ioc_invNLogSh_ge_log_log {A B : ℕ} (hA : 3 ≤ A) (hAB : A ≤ B) :
    Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) - 1 / ((A : ℝ) * Real.log (A : ℝ)) ≤
      ∑ n ∈ Finset.Ioc A B, (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) := by
  have hAR : (3 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hBR : (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast hAB
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by linarith)
  have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by linarith)
  let F : ℝ → ℝ := fun t => Real.log (Real.log t)
  have hderiv : ∀ t : ℝ, 2 ≤ t → HasDerivAt F (1 / (t * Real.log t)) t := by
    intro t ht
    have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith)
    have h1 := Real.hasDerivAt_log (show t ≠ 0 by linarith)
    have h2 := Real.hasDerivAt_log hlt_pos.ne'
    refine (h2.comp t h1).congr_deriv ?_
    field_simp [show t ≠ 0 by linarith, hlt_pos.ne']
  have hstep : ∀ n ∈ Finset.Ico A B,
      F ((n + 1 : ℕ) : ℝ) - F (n : ℝ) ≤ 1 / ((n : ℝ) * Real.log (n : ℝ)) := by
    intro n hn
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 3 ≤ n by have := (Finset.mem_Ico.mp hn).1; lia)
    obtain ⟨c, hc, hmc⟩ := exists_hasDerivAt_eq_slope F (fun t => 1 / (t * Real.log t))
      (by push_cast; linarith : (n : ℝ) < ((n + 1 : ℕ) : ℝ))
      (fun t ht => (hderiv t (by linarith [ht.1])).continuousAt.continuousWithinAt)
      (fun t ht => hderiv t (by linarith [ht.1]))
    have hden : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
    rw [hden, div_one] at hmc
    rw [← hmc]
    have hc_ge : (n : ℝ) ≤ c := hc.1.le
    exact one_div_le_one_div_of_le (mul_pos (by linarith) (Real.log_pos (by linarith)))
      (mul_le_mul hc_ge (Real.log_le_log (by linarith) hc_ge) (Real.log_pos (by linarith)).le (by linarith))
  have htele : Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) ≤
      ∑ n ∈ Finset.Ico A B, (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) := by
    rw [Real.log_div hlogB_pos.ne' hlogA_pos.ne']
    have ht : F (B : ℝ) - F (A : ℝ) = ∑ n ∈ Finset.Ico A B, (F ((n + 1 : ℕ) : ℝ) - F (n : ℝ)) := by
      rw [Finset.sum_Ico_eq_sum_range]
      have := Finset.sum_range_sub (fun j : ℕ => F ((A + j : ℕ) : ℝ)) (B - A)
      simp only [Nat.add_zero, Nat.add_sub_cancel' hAB, Nat.add_assoc] at this ⊢
      exact this.symm
    dsimp [F] at ht
    rw [ht]
    exact Finset.sum_le_sum hstep
  have hshift : ∑ n ∈ Finset.Ico A B, (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) ≤
      (∑ n ∈ Finset.Ioc A B, (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) +
        1 / ((A : ℝ) * Real.log (A : ℝ)) := by
    rcases eq_or_lt_of_le hAB with rfl | hlt
    · simp; positivity
    · have hBeq : B = (B - 1) + 1 := by lia
      rw [Finset.sum_eq_sum_Ico_succ_bot hlt]
      have hsub : Finset.Ico (A + 1) B = Finset.Ioc A (B - 1) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_Ioc]; lia
      rw [hsub]
      have hB_split : ∑ n ∈ Finset.Ioc A B, (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) =
          (∑ n ∈ Finset.Ioc A (B - 1), (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) +
            (1 : ℝ) / ((B : ℝ) * Real.log (B : ℝ)) := by
        conv_lhs => rw [hBeq]
        rw [Finset.sum_Ioc_succ_top (by lia : A ≤ B - 1), ← hBeq]
      have hB_nn : 0 ≤ (1 : ℝ) / ((B : ℝ) * Real.log (B : ℝ)) := by positivity
      linarith
  linarith

lemma rpow_quarter_ge_115 {x : ℝ} (hx : (178000000 : ℝ) ≤ x) :
    (115 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
  refine rpow_le_of_pow_le_sh (n := 4) (by positivity) (by norm_num) ?_
  rw [← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul (by linarith)]
  norm_num; linarith

lemma rpow_three_quarters_ge_1500000 {x : ℝ} (hx : (178000000 : ℝ) ≤ x) :
    (1500000 : ℝ) ≤ x ^ (3 / 4 : ℝ) := by
  refine rpow_le_of_pow_le_sh (n := 4) (by positivity) (by norm_num) ?_
  rw [← Real.rpow_natCast (x ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul (by linarith)]
  norm_num
  have hx3 : (178000000 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx 3
  linarith [show ((1500000 : ℝ) ^ 4) ≤ (178000000 : ℝ) ^ 3 by norm_num]

lemma rpow_three_quarters_le_frac {x : ℝ} (hx : (178000000 : ℝ) ≤ x) :
    x ^ (3 / 4 : ℝ) ≤ (1 / 115 : ℝ) * x := by
  have hq := rpow_quarter_ge_115 hx
  have hmul : x ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) = x := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  nlinarith [Real.rpow_pos_of_pos (show 0 < x by linarith) (3 / 4 : ℝ)]

lemma grh_E_rel_le {x : ℝ} (hx : (175000000 : ℝ) ≤ x) :
    (3 / 10 : ℝ) / Real.sqrt x + 25 / x + 24 / (x * Real.sqrt x) ≤ (302 / 1000 : ℝ) / Real.sqrt x := by
  have hx_pos : 0 < x := by linarith
  have hs_ge : (13200 : ℝ) ≤ Real.sqrt x := by rw [Real.le_sqrt (by norm_num) hx_pos.le]; norm_num; linarith
  have hs_pos : 0 < Real.sqrt x := by linarith
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
  have h1' : 25 / x ≤ (19 / 10000 : ℝ) / Real.sqrt x := by rw [div_le_div_iff₀ hx_pos hs_pos]; nlinarith
  have h2' : 24 / (x * Real.sqrt x) ≤ (1 / 10000 : ℝ) / Real.sqrt x := by
    rw [div_le_div_iff₀ (mul_pos hx_pos hs_pos) hs_pos]; nlinarith
  linarith [show (3 / 10 : ℝ) / Real.sqrt x + (19 / 10000 : ℝ) / Real.sqrt x +
    (1 / 10000 : ℝ) / Real.sqrt x = (302 / 1000 : ℝ) / Real.sqrt x by ring]

lemma sum_Ioc_invNLogSh_le_log_log {A B : ℕ} (hA : 3 ≤ A) (hAB : A ≤ B) :
    ∑ m ∈ Finset.Ioc A B, (1 : ℝ) / ((m : ℝ) * Real.log (m : ℝ)) ≤
      Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) := by
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by lia)
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < A by lia))
  have hlogB_pos : 0 < Real.log (B : ℝ) := lt_of_lt_of_le hlogA_pos (Real.log_le_log hA_pos (by exact_mod_cast hAB))
  let F : ℝ → ℝ := fun t => Real.log (Real.log t)
  have hderiv : ∀ t : ℝ, 2 ≤ t → HasDerivAt F (1 / (t * Real.log t)) t := by
    intro t ht
    have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith)
    refine ((Real.hasDerivAt_log hlt_pos.ne').comp t (Real.hasDerivAt_log (show t ≠ 0 by linarith))).congr_deriv ?_
    field_simp [show t ≠ 0 by linarith, hlt_pos.ne']
  have hstep : ∀ n ∈ Finset.Ioc A B,
      1 / ((n : ℝ) * Real.log (n : ℝ)) ≤ F (n : ℝ) - F ((n - 1 : ℕ) : ℝ) := by
    intro n hn
    have hnA : A < n := (Finset.mem_Ioc.mp hn).1
    have hlt_n : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (show n - 1 < n by lia)
    have hn1_ge : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n - 1 by lia)
    obtain ⟨c, hc, hmc⟩ := exists_hasDerivAt_eq_slope F (fun t => 1 / (t * Real.log t)) hlt_n
      (fun t ht => (hderiv t (by linarith [ht.1])).continuousAt.continuousWithinAt)
      (fun t ht => hderiv t (by linarith [ht.1]))
    have hden : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by rw [Nat.cast_sub (by lia), Nat.cast_one]; ring
    rw [hden, div_one] at hmc
    rw [← hmc]
    have hc_le : c ≤ (n : ℝ) := hc.2.le
    have hc_pos : 0 < c := by linarith [hc.1]
    have hlc_pos : 0 < Real.log c := Real.log_pos (by linarith [hc.1])
    exact one_div_le_one_div_of_le (mul_pos hc_pos hlc_pos)
      (mul_le_mul hc_le (Real.log_le_log hc_pos hc_le) hlc_pos.le (by linarith))
  calc ∑ m ∈ Finset.Ioc A B, (1 : ℝ) / ((m : ℝ) * Real.log (m : ℝ))
      ≤ ∑ m ∈ Finset.Ioc A B, (F (m : ℝ) - F ((m - 1 : ℕ) : ℝ)) := Finset.sum_le_sum hstep
    _ = F (B : ℝ) - F (A : ℝ) := by
        have hbij : ∑ m ∈ Finset.Ioc A B, (F (m : ℝ) - F ((m - 1 : ℕ) : ℝ)) =
            ∑ k ∈ Finset.Ico A B, (F ((k + 1 : ℕ) : ℝ) - F (k : ℝ)) := by
          refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
          · intro m hm; rcases Finset.mem_Ioc.mp hm with ⟨h1, h2⟩; exact Finset.mem_Ico.mpr ⟨by lia, by lia⟩
          · intro m₁ hm₁ m₂ hm₂ heq; have h1 := (Finset.mem_Ioc.mp hm₁).1; have h2 := (Finset.mem_Ioc.mp hm₂).1; lia
          · intro k hk; rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩; exact ⟨k + 1, Finset.mem_Ioc.mpr ⟨by lia, by lia⟩, by lia⟩
          · intro m hm; have h1 := (Finset.mem_Ioc.mp hm).1; rw [Nat.sub_add_cancel (by lia)]
        rw [hbij, Finset.sum_Ico_eq_sum_range]
        have htele := Finset.sum_range_sub (fun j : ℕ => F ((A + j : ℕ) : ℝ)) (B - A)
        simp only [Nat.add_zero, Nat.add_sub_cancel' hAB, Nat.add_assoc] at htele ⊢
        exact htele
    _ = Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) := by dsimp [F]; rw [Real.log_div hlogB_pos.ne' hlogA_pos.ne']

lemma sum_range_div_le_half {H : ℕ} (hH : 1 ≤ H) :
    ∑ j ∈ Finset.range H, ((j : ℝ) / (H : ℝ)) ≤ (H : ℝ) / 2 := by
  rw [← Finset.sum_div]
  have hgauss : ∑ j ∈ Finset.range H, (j : ℝ) = ((H : ℝ) * ((H : ℝ) - 1)) / 2 := by
    have hnat : 2 * (∑ j ∈ Finset.range H, j) = H * (H - 1) := by
      simpa [mul_comm] using Finset.sum_range_id_mul_two H
    have hR : (2 : ℝ) * ∑ j ∈ Finset.range H, (j : ℝ) = (H : ℝ) * ((H : ℝ) - 1) := by
      have := congrArg (fun n : ℕ => (n : ℝ)) hnat
      push_cast [Nat.cast_sub hH] at this
      exact this
    linarith
  rw [hgauss]
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

lemma log_log_floor_sub_le {u : ℝ} (hu : 19 ≤ u) :
    |Real.log (Real.log ((Nat.floor (Real.exp u) : ℕ) : ℝ)) - Real.log u| ≤ 2 / (u * Real.exp u) := by
  set A : ℕ := Nat.floor (Real.exp u)
  have heu_gt : (178482300 : ℝ) < Real.exp u := lt_of_lt_of_le exp_19_gt_178482300 (Real.exp_le_exp.mpr hu)
  have hA_le : (A : ℝ) ≤ Real.exp u := Nat.floor_le (Real.exp_pos u).le
  have hA_gt : Real.exp u - 1 < (A : ℝ) := by linarith [Nat.lt_floor_add_one (Real.exp u)]
  have hA_pos : (0 : ℝ) < (A : ℝ) := by linarith
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by linarith)
  have h1 : Real.log (A : ℝ) ≤ u := by
    have := Real.log_le_log hA_pos hA_le; rwa [Real.log_exp] at this
  have h2 : Real.log (Real.log (A : ℝ)) ≤ Real.log u := Real.log_le_log hlogA_pos h1
  rw [abs_of_nonpos (by linarith)]
  have h3 : u - Real.log (A : ℝ) ≤ (10 / 9 : ℝ) / Real.exp u := by
    have hA9 : (9 / 10 : ℝ) * Real.exp u ≤ (A : ℝ) := by linarith
    have h4 := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos u) hA_pos)
    rw [Real.log_div (Real.exp_pos u).ne' hA_pos.ne', Real.log_exp] at h4
    have h5 : Real.exp u / (A : ℝ) - 1 = (Real.exp u - (A : ℝ)) / (A : ℝ) := by field_simp [hA_pos.ne']
    have h6 : (Real.exp u - (A : ℝ)) / (A : ℝ) ≤ 1 / ((9 / 10 : ℝ) * Real.exp u) :=
      div_le_div₀ zero_le_one (by linarith) (by positivity) hA9
    linarith [show 1 / ((9 / 10 : ℝ) * Real.exp u) = (10 / 9 : ℝ) / Real.exp u by ring]
  have h4 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < u) hlogA_pos)
  rw [Real.log_div (by linarith) hlogA_pos.ne'] at h4
  have h5 : u / Real.log (A : ℝ) - 1 = (u - Real.log (A : ℝ)) / Real.log (A : ℝ) := by field_simp [hlogA_pos.ne']
  have hlogA9 : (9 / 10 : ℝ) * u ≤ Real.log (A : ℝ) := by
    have : (10 / 9 : ℝ) / Real.exp u ≤ 1 := by rw [div_le_one (Real.exp_pos u)]; linarith
    linarith
  have h6 : (u - Real.log (A : ℝ)) / Real.log (A : ℝ) ≤ ((10 / 9 : ℝ) / Real.exp u) / ((9 / 10 : ℝ) * u) :=
    div_le_div₀ (by positivity) h3 (by positivity) hlogA9
  have h7 : ((10 / 9 : ℝ) / Real.exp u) / ((9 / 10 : ℝ) * u) ≤ 2 / (u * Real.exp u) := by
    rw [show ((10 / 9 : ℝ) / Real.exp u) / ((9 / 10 : ℝ) * u) = (100 / 81 : ℝ) / (u * Real.exp u) by ring]
    exact div_le_div_of_nonneg_right (by norm_num) (mul_pos (by linarith) (Real.exp_pos u)).le
  linarith

end BuchstabSwitchingK2.FiniteSlabs
