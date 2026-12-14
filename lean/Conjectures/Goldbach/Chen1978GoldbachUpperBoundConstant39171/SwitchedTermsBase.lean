import Mathlib
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.Defs
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.WeightedInequalities
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.MertensAndRough
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.SwitchedSieveCore

open scoped BigOperators Classical
open Finset Filter MeasureTheory

namespace Chen1978

/-!
# Base Infrastructure for Switched-Term Evaluation (`Ω₃` and `Γ₉..Γ₂₁`)

Provides:
1. Exact closed-form volume helpers (`sw_int_tu`, `sw_int_uv`, `sw_int_tuv`, `sw_vol_I2_3`,
   `sw_vol_I2_456`) and their 1D FTC integral identities.
2. Elementary combinatorics: `sw_sigmaWeight_le_factorial`, divisor count bounds, `maxPrimeFac`,
   prime-product injectivity for tuples of length 2..5, and `ordSum_le_pow_div_factorial`.
3. Analytic comparisons: `singularFactor_one_le`, `baseSum_le_Theta`, `Dmax`/`Pmax` bounds,
   `roughCount_split_one_and_ge`, `candSet_mem_props`, and `primeBinY` upper bounds up to `Pmax`.
-/

/-! ### 1. Exact Closed-Form Volume Helpers and 1D FTC Identities -/

noncomputable def sw_int_tu (a b : ℝ) : ℝ :=
  1 / a - (Real.log (b / a) + 1) / b

noncomputable def sw_int_uv (a b : ℝ) : ℝ :=
  (Real.log (b / a) - 1) / a + 1 / b

noncomputable def sw_int_tuv (a b : ℝ) : ℝ :=
  (Real.log (b / a) * (1 - (Real.log (b / a) + 1) / (b / a)) -
    (2 - ((Real.log (b / a)) ^ 2 + 2 * Real.log (b / a) + 2) / (b / a))) / a

noncomputable def sw_vol_I2_3 (s s' κ₁ κ₂ κ₃ : ℝ) : ℝ :=
  let a₀ := 1 / s'
  let a₁ := 1 / κ₁
  let a₂ := 1 / κ₂
  let a₃ := 1 / κ₃
  let a₄ := 1 / s
  sw_int_tuv a₁ a₃ + sw_int_tu a₁ a₂ * Real.log (a₄ / a₂) +
    Real.log (a₂ / a₁) * sw_int_uv a₂ a₃ + sw_int_tu a₀ a₁ * Real.log (a₄ / a₃) +
    Real.log (a₁ / a₀) * (1 / a₁ - 1 / a₂) * Real.log (a₄ / a₂) +
    Real.log (a₁ / a₀) * sw_int_uv a₂ a₄ +
    Real.log (a₂ / a₁) * (1 / a₂ - 1 / a₃) * Real.log (a₄ / a₃)

noncomputable def sw_vol_I2_456 (s s' κ₁ κ₂ κ₃ : ℝ) : ℝ :=
  let _ := s'
  let a₁ := 1 / κ₁
  let a₂ := 1 / κ₂
  let a₃ := 1 / κ₃
  let a₄ := 1 / s
  2 * ((1 / a₂) * (Real.log (a₃ / a₂)) ^ 4 / 24 +
      (1 / a₂) * (Real.log (a₃ / a₂)) ^ 3 / 6 * Real.log (a₄ / a₃) +
      (1 / a₃) * ((Real.log (a₃ / a₂)) ^ 2 / 2) * ((Real.log (a₄ / a₃)) ^ 2 / 2) +
      (1 / a₃) * Real.log (a₂ / a₁) * ((Real.log (a₄ / a₃)) ^ 3 / 6) +
      (1 / a₃) * Real.log (a₃ / a₂) * ((Real.log (a₄ / a₃)) ^ 4 / 24) +
      (1 / a₃) * ((Real.log (a₄ / a₃)) ^ 6 / 720)) +
    2 * (Real.log (a₃ / a₂) * ((Real.log (a₄ / a₃)) ^ 3 / 6) * (1 / a₃) +
      ((Real.log (a₄ / a₃)) ^ 5 / 120) * (1 / a₃))

lemma sw_int_tu_self {a : ℝ} (ha : a ≠ 0) : sw_int_tu a a = 0 := by
  unfold sw_int_tu
  rw [div_self ha, Real.log_one]
  ring

lemma sw_int_uv_self {a : ℝ} (ha : a ≠ 0) : sw_int_uv a a = 0 := by
  unfold sw_int_uv
  rw [div_self ha, Real.log_one]
  ring

lemma sw_int_tuv_self {a : ℝ} (ha : a ≠ 0) : sw_int_tuv a a = 0 := by
  unfold sw_int_tuv
  rw [div_self ha, Real.log_one]
  ring

lemma integral_one_div_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ u in a..b, (1 : ℝ) / u ^ 2 = 1 / a - 1 / b := by
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => -(1 : ℝ) / x) ((1 : ℝ) / u ^ 2) u := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have hu0 : u ≠ 0 := by linarith [hu.1]
    have hid : HasDerivAt (fun x : ℝ => x) 1 u := hasDerivAt_id u
    exact ((hasDerivAt_const u (-1 : ℝ)).div hid hu0).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun u : ℝ => (1 : ℝ) / u ^ 2) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    exact continuousOn_const.div (continuousOn_id.pow 2) fun u hu =>
      pow_ne_zero 2 (by show u ≠ 0; linarith [hu.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

lemma integral_log_div_a_div_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ u in a..b, Real.log (u / a) / u ^ 2 = sw_int_tu a b := by
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => -(Real.log (x / a) + 1) / x) (Real.log (u / a) / u ^ 2) u := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have hu0 : u ≠ 0 := by linarith [hu.1]
    have hid : HasDerivAt (fun x : ℝ => x) 1 u := hasDerivAt_id u
    have hlog : HasDerivAt (fun x : ℝ => Real.log (x / a)) ((1 / a) / (u / a)) u :=
      (hid.div_const a).log (div_ne_zero hu0 ha.ne')
    have hnum : HasDerivAt (fun x : ℝ => -(Real.log (x / a) + 1)) (-((1 / a) / (u / a))) u :=
      (hlog.add_const (1 : ℝ)).neg
    exact (hnum.div hid hu0).congr_deriv (by field_simp [ha.ne', hu0]; ring)
  have hint : IntervalIntegrable (fun u : ℝ => Real.log (u / a) / u ^ 2) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    have hlog : ContinuousOn (fun u : ℝ => Real.log (u / a)) (Set.Icc a b) :=
      Real.continuousOn_log.comp (continuousOn_id.div_const a) fun u hu =>
        div_ne_zero (by show u ≠ 0; linarith [hu.1]) ha.ne'
    exact hlog.div (continuousOn_id.pow 2) fun u hu => pow_ne_zero 2 (by show u ≠ 0; linarith [hu.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  unfold sw_int_tu
  rw [div_self ha.ne', Real.log_one]
  ring

lemma integral_log_b_div_div_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ u in a..b, Real.log (b / u) / u ^ 2 = sw_int_uv a b := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => -(Real.log (b / x) - 1) / x) (Real.log (b / u) / u ^ 2) u := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have hu0 : u ≠ 0 := by linarith [hu.1]
    have hid : HasDerivAt (fun x : ℝ => x) 1 u := hasDerivAt_id u
    have hdiv : HasDerivAt (fun x : ℝ => b / x) ((0 * u - b * 1) / u ^ 2) u :=
      (hasDerivAt_const u b).div hid hu0
    have hlog : HasDerivAt (fun x : ℝ => Real.log (b / x)) (((0 * u - b * 1) / u ^ 2) / (b / u)) u :=
      hdiv.log (div_ne_zero hb.ne' hu0)
    have hnum : HasDerivAt (fun x : ℝ => -(Real.log (b / x) - 1))
        (-(((0 * u - b * 1) / u ^ 2) / (b / u))) u :=
      (hlog.sub_const (1 : ℝ)).neg
    exact (hnum.div hid hu0).congr_deriv (by field_simp [hb.ne', hu0]; ring)
  have hint : IntervalIntegrable (fun u : ℝ => Real.log (b / u) / u ^ 2) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    have hdiv : ContinuousOn (fun u : ℝ => b / u) (Set.Icc a b) :=
      continuousOn_const.div continuousOn_id fun u hu => by show u ≠ 0; linarith [hu.1]
    have hlog : ContinuousOn (fun u : ℝ => Real.log (b / u)) (Set.Icc a b) :=
      Real.continuousOn_log.comp hdiv fun u hu => div_ne_zero hb.ne' (by show u ≠ 0; linarith [hu.1])
    exact hlog.div (continuousOn_id.pow 2) fun u hu => pow_ne_zero 2 (by show u ≠ 0; linarith [hu.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  unfold sw_int_uv
  rw [div_self hb.ne', Real.log_one]
  ring

private lemma integral_log_div_a_sq_div_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ u in a..b, (Real.log (u / a)) ^ 2 / u ^ 2 =
      (2 - ((Real.log (b / a)) ^ 2 + 2 * Real.log (b / a) + 2) / (b / a)) / a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => -((Real.log (x / a)) ^ 2 + 2 * Real.log (x / a) + 2) / x)
        ((Real.log (u / a)) ^ 2 / u ^ 2) u := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have hu0 : u ≠ 0 := by linarith [hu.1]
    have hid : HasDerivAt (fun x : ℝ => x) 1 u := hasDerivAt_id u
    have hlog : HasDerivAt (fun x : ℝ => Real.log (x / a)) ((1 / a) / (u / a)) u :=
      (hid.div_const a).log (div_ne_zero hu0 ha.ne')
    have hsq : HasDerivAt (fun x : ℝ => (Real.log (x / a)) ^ 2)
        (2 * (Real.log (u / a)) ^ (2 - 1) * ((1 / a) / (u / a))) u := hlog.pow 2
    have h2l : HasDerivAt (fun x : ℝ => 2 * Real.log (x / a)) (2 * ((1 / a) / (u / a))) u :=
      hlog.const_mul 2
    have hnum : HasDerivAt (fun x : ℝ => -((Real.log (x / a)) ^ 2 + 2 * Real.log (x / a) + 2))
        (-(2 * (Real.log (u / a)) ^ (2 - 1) * ((1 / a) / (u / a)) + 2 * ((1 / a) / (u / a)))) u :=
      ((hsq.add h2l).add_const (2 : ℝ)).neg
    exact (hnum.div hid hu0).congr_deriv (by field_simp [ha.ne', hu0]; ring)
  have hint : IntervalIntegrable (fun u : ℝ => (Real.log (u / a)) ^ 2 / u ^ 2) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    have hlog : ContinuousOn (fun u : ℝ => Real.log (u / a)) (Set.Icc a b) :=
      Real.continuousOn_log.comp (continuousOn_id.div_const a) fun u hu =>
        div_ne_zero (by show u ≠ 0; linarith [hu.1]) ha.ne'
    exact (hlog.pow 2).div (continuousOn_id.pow 2) fun u hu =>
      pow_ne_zero 2 (by show u ≠ 0; linarith [hu.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  rw [div_self ha.ne', Real.log_one]
  field_simp [ha.ne', hb.ne']
  ring

lemma integral_log_both_div_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ u in a..b, Real.log (u / a) * Real.log (b / u) / u ^ 2 = sw_int_tuv a b := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hcongr : Set.EqOn (fun u : ℝ => Real.log (u / a) * Real.log (b / u) / u ^ 2)
      (fun u : ℝ => Real.log (b / a) * (Real.log (u / a) / u ^ 2) - (Real.log (u / a)) ^ 2 / u ^ 2)
      (Set.uIcc a b) := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
    have hlog_split : Real.log (b / u) = Real.log (b / a) - Real.log (u / a) := by
      rw [Real.log_div hb.ne' hu_pos.ne', Real.log_div hb.ne' ha.ne', Real.log_div hu_pos.ne' ha.ne']
      ring
    dsimp only
    rw [hlog_split]
    ring
  rw [intervalIntegral.integral_congr hcongr]
  have hi1 : IntervalIntegrable (fun u : ℝ => Real.log (u / a) / u ^ 2) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    have hlog : ContinuousOn (fun u : ℝ => Real.log (u / a)) (Set.Icc a b) :=
      Real.continuousOn_log.comp (continuousOn_id.div_const a) fun u hu =>
        div_ne_zero (by show u ≠ 0; linarith [hu.1]) ha.ne'
    exact hlog.div (continuousOn_id.pow 2) fun u hu => pow_ne_zero 2 (by show u ≠ 0; linarith [hu.1])
  have hi2 : IntervalIntegrable (fun u : ℝ => (Real.log (u / a)) ^ 2 / u ^ 2) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    have hlog : ContinuousOn (fun u : ℝ => Real.log (u / a)) (Set.Icc a b) :=
      Real.continuousOn_log.comp (continuousOn_id.div_const a) fun u hu =>
        div_ne_zero (by show u ≠ 0; linarith [hu.1]) ha.ne'
    exact (hlog.pow 2).div (continuousOn_id.pow 2) fun u hu =>
      pow_ne_zero 2 (by show u ≠ 0; linarith [hu.1])
  rw [intervalIntegral.integral_sub (hi1.const_mul _) hi2, intervalIntegral.integral_const_mul,
    integral_log_div_a_div_sq ha hab, integral_log_div_a_sq_div_sq ha hab]
  unfold sw_int_tu sw_int_tuv
  field_simp [ha.ne', hb.ne']

lemma sw_int_tu_nonneg {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : 0 ≤ sw_int_tu a b := by
  rw [← integral_log_div_a_div_sq ha hab]
  refine intervalIntegral.integral_nonneg hab fun u hu => ?_
  exact div_nonneg (Real.log_nonneg ((one_le_div ha).mpr hu.1)) (sq_nonneg u)

lemma sw_int_uv_nonneg {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : 0 ≤ sw_int_uv a b := by
  rw [← integral_log_b_div_div_sq ha hab]
  refine intervalIntegral.integral_nonneg hab fun u hu => ?_
  have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
  exact div_nonneg (Real.log_nonneg ((one_le_div hu_pos).mpr hu.2)) (sq_nonneg u)

lemma sw_int_tuv_nonneg {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : 0 ≤ sw_int_tuv a b := by
  rw [← integral_log_both_div_sq ha hab]
  refine intervalIntegral.integral_nonneg hab fun u hu => ?_
  have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
  exact div_nonneg (mul_nonneg (Real.log_nonneg ((one_le_div ha).mpr hu.1))
    (Real.log_nonneg ((one_le_div hu_pos).mpr hu.2))) (sq_nonneg u)

/-! ### 2. Elementary Combinatorics: `sigmaWeight`, Divisors, Prime Products, and `ordSum` -/

lemma sigmaWeight_primeFactorsList_length {N : ℕ} (hN : 2 ≤ N) :
    ∀ (Vs : List ℝ), (∀ V ∈ Vs, 0 < V) → ∀ {d : ℕ},
      sigmaWeight N Vs d ≠ 0 → d.primeFactorsList.length = Vs.length := by
  intro Vs
  induction Vs with
  | nil =>
      intro _ d hd
      simp only [sigmaWeight] at hd
      have hd1 : d = 1 := by by_contra hne; simp [hne] at hd
      subst hd1
      simp
  | cons V rest ih =>
      intro hVpos d hd
      simp only [sigmaWeight] at hd
      obtain ⟨p, hpBand, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
      have hpdvd : p ∣ d := by by_contra hnd; simp [hnd] at hpne
      simp only [hpdvd, ↓reduceIte] at hpne
      have hpPrime : p.Prime := (Finset.mem_filter.mp hpBand).2.1
      have hrest_pos : ∀ W ∈ rest, 0 < W := fun W hW => hVpos W (List.mem_cons_of_mem V hW)
      have hlen_q := ih hrest_pos hpne
      obtain ⟨hq1, _, _, _, _, _⟩ := sigmaWeight_support hN rest hrest_pos hpne
      have hd_eq : p * (d / p) = d := Nat.mul_div_cancel' hpdvd
      have hperm := Nat.perm_primeFactorsList_mul hpPrime.ne_zero (by omega : d / p ≠ 0)
      rw [← hd_eq]
      calc (p * (d / p)).primeFactorsList.length
          = (p.primeFactorsList ++ (d / p).primeFactorsList).length := hperm.length_eq
        _ = p.primeFactorsList.length + (d / p).primeFactorsList.length := List.length_append
        _ = 1 + rest.length := by rw [Nat.primeFactorsList_prime hpPrime, List.length_singleton, hlen_q]
        _ = (V :: rest).length := by simp [add_comm]

lemma sw_sigmaWeight_primeFactors_card_le {N : ℕ} (hN : 2 ≤ N) {Vs : List ℝ}
    (hVpos : ∀ V ∈ Vs, 0 < V) {d : ℕ} (hd : sigmaWeight N Vs d ≠ 0) :
    d.primeFactors.card ≤ Vs.length := by
  have h1 : d.primeFactors.card ≤ d.primeFactorsList.length := by
    have hsub : d.primeFactors ⊆ d.primeFactorsList.toFinset := by
      intro p hp
      rcases Nat.mem_primeFactors.mp hp with ⟨hpP, hpdvd, hd0⟩
      exact List.mem_toFinset.mpr ((Nat.mem_primeFactorsList hd0).mpr ⟨hpP, hpdvd⟩)
    exact (Finset.card_le_card hsub).trans (List.toFinset_card_le d.primeFactorsList)
  exact h1.trans_eq (sigmaWeight_primeFactorsList_length hN Vs hVpos hd)

lemma sw_sigmaWeight_le_factorial {N : ℕ} (hN : 2 ≤ N) :
    ∀ (Vs : List ℝ), (∀ V ∈ Vs, 0 < V) → ∀ (d : ℕ),
      sigmaWeight N Vs d ≤ (Vs.length.factorial : ℝ) := by
  intro Vs
  induction Vs with
  | nil =>
      intro _ d
      simp only [sigmaWeight, List.length_nil, Nat.factorial_zero, Nat.cast_one]
      split_ifs <;> norm_num
  | cons V rest ih =>
      intro hVpos d
      by_cases hd0 : sigmaWeight N (V :: rest) d = 0
      · rw [hd0]; positivity
      · have hrest_pos : ∀ W ∈ rest, 0 < W := fun W hW => hVpos W (List.mem_cons_of_mem V hW)
        have hcard_pf : d.primeFactors.card ≤ (V :: rest).length :=
          sw_sigmaWeight_primeFactors_card_le hN hVpos hd0
        obtain ⟨hd1, _, _, _, _, _⟩ := sigmaWeight_support hN (V :: rest) hVpos hd0
        simp only [sigmaWeight]
        have hle_pf : (∑ p ∈ primeBand N (V / Δgrid N) V,
            if p ∣ d then sigmaWeight N rest (d / p) else 0) ≤
            ∑ _p ∈ d.primeFactors, (rest.length.factorial : ℝ) := by
          rw [← Finset.sum_filter]
          have hsub : (primeBand N (V / Δgrid N) V).filter (fun p => p ∣ d) ⊆ d.primeFactors := by
            intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hpB, hpdvd⟩
            exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hpB).2.1, hpdvd, by omega⟩
          calc ∑ p ∈ (primeBand N (V / Δgrid N) V).filter (fun p => p ∣ d),
                  sigmaWeight N rest (d / p)
              ≤ ∑ _p ∈ (primeBand N (V / Δgrid N) V).filter (fun p => p ∣ d),
                  (rest.length.factorial : ℝ) :=
                Finset.sum_le_sum fun p _ => ih hrest_pos (d / p)
            _ ≤ ∑ _p ∈ d.primeFactors, (rest.length.factorial : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        rw [Finset.sum_const, nsmul_eq_mul] at hle_pf
        have hcardR : (d.primeFactors.card : ℝ) ≤ ((rest.length + 1 : ℕ) : ℝ) := by
          exact_mod_cast hcard_pf
        calc (∑ p ∈ primeBand N (V / Δgrid N) V, if p ∣ d then sigmaWeight N rest (d / p) else 0)
            ≤ (d.primeFactors.card : ℝ) * (rest.length.factorial : ℝ) := hle_pf
          _ ≤ ((rest.length + 1 : ℕ) : ℝ) * (rest.length.factorial : ℝ) :=
              mul_le_mul_of_nonneg_right hcardR (by positivity)
          _ = (((V :: rest).length.factorial : ℕ) : ℝ) := by
              simp only [List.length_cons, Nat.factorial_succ, Nat.cast_mul]

lemma card_divisors_le_two_pow_primeFactorsList :
    ∀ (a : ℕ), 1 ≤ a → a.divisors.card ≤ 2 ^ a.primeFactorsList.length := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
      intro ha1
      by_cases ha_eq1 : a = 1
      · subst ha_eq1; simp
      · have ha2 : 2 ≤ a := by omega
        set p := a.minFac
        have hpP : p.Prime := Nat.minFac_prime (by omega)
        have hpdvd : p ∣ a := Nat.minFac_dvd a
        set b := a / p
        have hab_eq : p * b = a := Nat.mul_div_cancel' hpdvd
        have hb1 : 1 ≤ b := Nat.div_pos (Nat.le_of_dvd (by omega) hpdvd) hpP.pos
        have hb_lt : b < a := by have := hpP.two_le; nlinarith
        have hih := ih b hb_lt hb1
        have hsub : a.divisors ⊆ b.divisors ∪ b.divisors.image (p * ·) := by
          intro x hx
          rcases Nat.mem_divisors.mp hx with ⟨hxa, _⟩
          by_cases hpx : p ∣ x
          · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x / p, ?_, Nat.mul_div_cancel' hpx⟩)
            refine Nat.mem_divisors.mpr ⟨?_, by omega⟩
            have hmul : p * (x / p) ∣ p * b := by rwa [Nat.mul_div_cancel' hpx, hab_eq]
            exact (mul_dvd_mul_iff_left hpP.ne_zero).mp hmul
          · refine Finset.mem_union_left _ (Nat.mem_divisors.mpr ⟨?_, by omega⟩)
            have hcop : Nat.Coprime p x := hpP.coprime_iff_not_dvd.mpr hpx
            rw [← hab_eq] at hxa
            exact hcop.symm.dvd_of_dvd_mul_left hxa
        have hcard_le : a.divisors.card ≤ 2 * b.divisors.card := by
          calc a.divisors.card
              ≤ (b.divisors ∪ b.divisors.image (p * ·)).card := Finset.card_le_card hsub
            _ ≤ b.divisors.card + (b.divisors.image (p * ·)).card := Finset.card_union_le _ _
            _ ≤ b.divisors.card + b.divisors.card := Nat.add_le_add_left Finset.card_image_le _
            _ = 2 * b.divisors.card := by ring
        have hlen : a.primeFactorsList.length = b.primeFactorsList.length + 1 := by
          have hperm := Nat.perm_primeFactorsList_mul hpP.ne_zero (by omega : b ≠ 0)
          rw [hab_eq] at hperm
          calc a.primeFactorsList.length
              = (p.primeFactorsList ++ b.primeFactorsList).length := hperm.length_eq
            _ = p.primeFactorsList.length + b.primeFactorsList.length := List.length_append
            _ = b.primeFactorsList.length + 1 := by
                rw [Nat.primeFactorsList_prime hpP, List.length_singleton, add_comm]
        rw [hlen, pow_succ']
        exact hcard_le.trans (Nat.mul_le_mul_left 2 hih)

lemma primeFactorsList_length_le_of_min_prime {N a : ℕ} {η : ℝ}
    (hN : 2 ≤ N) (hη : 0 < η) (ha1 : 1 ≤ a) (haN : a ≤ N)
    (hmin : ∀ p ∈ a.primeFactors, (N : ℝ) ^ η ≤ (p : ℝ)) :
    a.primeFactorsList.length ≤ ⌊1 / η⌋₊ := by
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hprod_ge : ((N : ℝ) ^ η) ^ a.primeFactorsList.length ≤ (a : ℝ) := by
    have hprod_eq : a.primeFactorsList.prod = a := Nat.prod_primeFactorsList (by omega)
    have hall : ∀ l : List ℕ, (∀ p ∈ l, (N : ℝ) ^ η ≤ (p : ℝ)) →
        ((N : ℝ) ^ η) ^ l.length ≤ (l.map (Nat.cast : ℕ → ℝ)).prod := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons x xs ih =>
          intro h
          simp only [List.length_cons, pow_succ', List.map_cons, List.prod_cons]
          exact mul_le_mul (h x List.mem_cons_self)
            (ih fun p hp => h p (List.mem_cons_of_mem x hp))
            (by positivity) (by positivity)
    have hstep := hall a.primeFactorsList fun p hp =>
      let ⟨hpP, hpd⟩ := (Nat.mem_primeFactorsList (by omega)).mp hp
      hmin p (Nat.mem_primeFactors.mpr ⟨hpP, hpd, by omega⟩)
    calc ((N : ℝ) ^ η) ^ a.primeFactorsList.length
        ≤ (a.primeFactorsList.map (Nat.cast : ℕ → ℝ)).prod := hstep
      _ = (a.primeFactorsList.prod : ℝ) := (Nat.cast_list_prod _).symm
      _ = (a : ℝ) := by rw [hprod_eq]
  have hpow_le : (N : ℝ) ^ (η * (a.primeFactorsList.length : ℝ)) ≤ (N : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one, Real.rpow_mul hNpos.le, Real.rpow_natCast]
    exact hprod_ge.trans (by exact_mod_cast haN)
  have hexp_le : η * (a.primeFactorsList.length : ℝ) ≤ 1 := by
    by_contra hgt
    push Not at hgt
    linarith [Real.rpow_lt_rpow_of_exponent_lt hNgt1 hgt]
  refine Nat.le_floor ?_
  rw [le_div_iff₀ hη, mul_comm]
  exact hexp_le

/-- Largest prime factor of `b` (or `0` when `b ≤ 1`). -/
def maxPrimeFac (b : ℕ) : ℕ := b.primeFactors.sup id

lemma primeFactors_prod_finset_eq {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    (∏ p ∈ T, p).primeFactors = T := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
      have haP : a.Prime := hT a (Finset.mem_insert_self a s)
      have hsP : ∀ p ∈ s, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
      have hs_ne : (∏ p ∈ s, p) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun p hp => (hsP p hp).ne_zero
      rw [Finset.prod_insert has, Nat.primeFactors_mul haP.ne_zero hs_ne,
        haP.primeFactors, ih hsP, Finset.singleton_union]

lemma prime_prod2_primeFactors {p₁ p₂ : ℕ} (h1 : p₁.Prime) (h2 : p₂.Prime) (h12 : p₁ < p₂) :
    (p₁ * p₂).primeFactors = {p₁, p₂} := by
  have hT : ∀ p ∈ ({p₁, p₂} : Finset ℕ), p.Prime := by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption
  have hprod : ∏ p ∈ ({p₁, p₂} : Finset ℕ), p = p₁ * p₂ := Finset.prod_pair h12.ne
  rw [← hprod, primeFactors_prod_finset_eq hT]

lemma prime_prod3_primeFactors {p₁ p₂ p₃ : ℕ} (h1 : p₁.Prime) (h2 : p₂.Prime) (h3 : p₃.Prime)
    (h12 : p₁ < p₂) :
    (p₁ * p₂ * p₃).primeFactors = {p₁, p₂, p₃} := by
  rw [Nat.primeFactors_mul (mul_ne_zero h1.ne_zero h2.ne_zero) h3.ne_zero,
    prime_prod2_primeFactors h1 h2 h12, h3.primeFactors]
  ext x; simp

lemma prime_prod4_primeFactors {p₁ p₂ p₃ p₄ : ℕ} (h1 : p₁.Prime) (h2 : p₂.Prime) (h3 : p₃.Prime)
    (h4 : p₄.Prime) (h12 : p₁ < p₂) :
    (p₁ * p₂ * p₃ * p₄).primeFactors = {p₁, p₂, p₃, p₄} := by
  rw [Nat.primeFactors_mul (mul_ne_zero (mul_ne_zero h1.ne_zero h2.ne_zero) h3.ne_zero) h4.ne_zero,
    prime_prod3_primeFactors h1 h2 h3 h12, h4.primeFactors]
  ext x; simp

lemma prime_prod5_primeFactors {p₁ p₂ p₃ p₄ p₅ : ℕ} (h1 : p₁.Prime) (h2 : p₂.Prime) (h3 : p₃.Prime)
    (h4 : p₄.Prime) (h5 : p₅.Prime) (h12 : p₁ < p₂) :
    (p₁ * p₂ * p₃ * p₄ * p₅).primeFactors = {p₁, p₂, p₃, p₄, p₅} := by
  rw [Nat.primeFactors_mul
      (mul_ne_zero (mul_ne_zero (mul_ne_zero h1.ne_zero h2.ne_zero) h3.ne_zero) h4.ne_zero)
      h5.ne_zero,
    prime_prod4_primeFactors h1 h2 h3 h4 h12, h5.primeFactors]
  ext x; simp

lemma prime_prod2_maxPrimeFac {p₁ p₂ : ℕ} (h1 : p₁.Prime) (h2 : p₂.Prime) (h12 : p₁ < p₂) :
    maxPrimeFac (p₁ * p₂) = p₂ := by
  unfold maxPrimeFac
  rw [prime_prod2_primeFactors h1 h2 h12]
  simp only [Finset.sup_insert, Finset.sup_singleton, id_eq]
  exact max_eq_right h12.le

lemma prime_prod3_maxPrimeFac {p₁ p₂ p₃ : ℕ} (h1 : p₁.Prime) (h2 : p₂.Prime) (h3 : p₃.Prime)
    (h12 : p₁ < p₂) (h23 : p₂ < p₃) :
    maxPrimeFac (p₁ * p₂ * p₃) = p₃ := by
  unfold maxPrimeFac
  rw [prime_prod3_primeFactors h1 h2 h3 h12]
  simp only [Finset.sup_insert, Finset.sup_singleton, id_eq]
  rw [max_eq_right h23.le, max_eq_right (lt_trans h12 h23).le]

lemma prime_prod4_maxPrimeFac {p₁ p₂ p₃ p₄ : ℕ} (h1 : p₁.Prime) (h2 : p₂.Prime) (h3 : p₃.Prime)
    (h4 : p₄.Prime) (h12 : p₁ < p₂) (h23 : p₂ < p₃) (h34 : p₃ < p₄) :
    maxPrimeFac (p₁ * p₂ * p₃ * p₄) = p₄ := by
  unfold maxPrimeFac
  rw [prime_prod4_primeFactors h1 h2 h3 h4 h12]
  simp only [Finset.sup_insert, Finset.sup_singleton, id_eq]
  rw [max_eq_right h34.le, max_eq_right (lt_trans h23 h34).le,
    max_eq_right (lt_trans h12 (lt_trans h23 h34)).le]

lemma prime_prod5_maxPrimeFac {p₁ p₂ p₃ p₄ p₅ : ℕ} (h1 : p₁.Prime) (h2 : p₂.Prime) (h3 : p₃.Prime)
    (h4 : p₄.Prime) (h5 : p₅.Prime) (h12 : p₁ < p₂) (h23 : p₂ < p₃) (h34 : p₃ < p₄) (h45 : p₄ < p₅) :
    maxPrimeFac (p₁ * p₂ * p₃ * p₄ * p₅) = p₅ := by
  unfold maxPrimeFac
  rw [prime_prod5_primeFactors h1 h2 h3 h4 h5 h12]
  simp only [Finset.sup_insert, Finset.sup_singleton, id_eq]
  rw [max_eq_right h45.le, max_eq_right (lt_trans h34 h45).le,
    max_eq_right (lt_trans h23 (lt_trans h34 h45)).le,
    max_eq_right (lt_trans h12 (lt_trans h23 (lt_trans h34 h45))).le]

lemma prime_prod2_inj {p₁ p₂ q₁ q₂ : ℕ}
    (hp1 : p₁.Prime) (hp2 : p₂.Prime) (hp12 : p₁ < p₂)
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq12 : q₁ < q₂)
    (heq : p₁ * p₂ = q₁ * q₂) : p₁ = q₁ ∧ p₂ = q₂ := by
  have h2 : p₂ = q₂ := by
    have := congrArg maxPrimeFac heq
    rwa [prime_prod2_maxPrimeFac hp1 hp2 hp12, prime_prod2_maxPrimeFac hq1 hq2 hq12] at this
  subst h2
  exact ⟨Nat.eq_of_mul_eq_mul_right hp2.pos heq, rfl⟩

lemma prime_prod3_inj {p₁ p₂ p₃ q₁ q₂ q₃ : ℕ}
    (hp1 : p₁.Prime) (hp2 : p₂.Prime) (hp3 : p₃.Prime) (hp12 : p₁ < p₂) (hp23 : p₂ < p₃)
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime) (hq12 : q₁ < q₂) (hq23 : q₂ < q₃)
    (heq : p₁ * p₂ * p₃ = q₁ * q₂ * q₃) : p₁ = q₁ ∧ p₂ = q₂ ∧ p₃ = q₃ := by
  have h3 : p₃ = q₃ := by
    have := congrArg maxPrimeFac heq
    rwa [prime_prod3_maxPrimeFac hp1 hp2 hp3 hp12 hp23,
      prime_prod3_maxPrimeFac hq1 hq2 hq3 hq12 hq23] at this
  subst h3
  have h12 := prime_prod2_inj hp1 hp2 hp12 hq1 hq2 hq12 (Nat.eq_of_mul_eq_mul_right hp3.pos heq)
  exact ⟨h12.1, h12.2, rfl⟩

lemma prime_prod4_inj {p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℕ}
    (hp1 : p₁.Prime) (hp2 : p₂.Prime) (hp3 : p₃.Prime) (hp4 : p₄.Prime)
    (hp12 : p₁ < p₂) (hp23 : p₂ < p₃) (hp34 : p₃ < p₄)
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime) (hq4 : q₄.Prime)
    (hq12 : q₁ < q₂) (hq23 : q₂ < q₃) (hq34 : q₃ < q₄)
    (heq : p₁ * p₂ * p₃ * p₄ = q₁ * q₂ * q₃ * q₄) :
    p₁ = q₁ ∧ p₂ = q₂ ∧ p₃ = q₃ ∧ p₄ = q₄ := by
  have h4 : p₄ = q₄ := by
    have := congrArg maxPrimeFac heq
    rwa [prime_prod4_maxPrimeFac hp1 hp2 hp3 hp4 hp12 hp23 hp34,
      prime_prod4_maxPrimeFac hq1 hq2 hq3 hq4 hq12 hq23 hq34] at this
  subst h4
  have h123 := prime_prod3_inj hp1 hp2 hp3 hp12 hp23 hq1 hq2 hq3 hq12 hq23
    (Nat.eq_of_mul_eq_mul_right hp4.pos heq)
  exact ⟨h123.1, h123.2.1, h123.2.2, rfl⟩

lemma prime_prod5_inj {p₁ p₂ p₃ p₄ p₅ q₁ q₂ q₃ q₄ q₅ : ℕ}
    (hp1 : p₁.Prime) (hp2 : p₂.Prime) (hp3 : p₃.Prime) (hp4 : p₄.Prime) (hp5 : p₅.Prime)
    (hp12 : p₁ < p₂) (hp23 : p₂ < p₃) (hp34 : p₃ < p₄) (hp45 : p₄ < p₅)
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime) (hq4 : q₄.Prime) (hq5 : q₅.Prime)
    (hq12 : q₁ < q₂) (hq23 : q₂ < q₃) (hq34 : q₃ < q₄) (hq45 : q₄ < q₅)
    (heq : p₁ * p₂ * p₃ * p₄ * p₅ = q₁ * q₂ * q₃ * q₄ * q₅) :
    p₁ = q₁ ∧ p₂ = q₂ ∧ p₃ = q₃ ∧ p₄ = q₄ ∧ p₅ = q₅ := by
  have h5 : p₅ = q₅ := by
    have := congrArg maxPrimeFac heq
    rwa [prime_prod5_maxPrimeFac hp1 hp2 hp3 hp4 hp5 hp12 hp23 hp34 hp45,
      prime_prod5_maxPrimeFac hq1 hq2 hq3 hq4 hq5 hq12 hq23 hq34 hq45] at this
  subst h5
  have h1234 := prime_prod4_inj hp1 hp2 hp3 hp4 hp12 hp23 hp34 hq1 hq2 hq3 hq4 hq12 hq23 hq34
    (Nat.eq_of_mul_eq_mul_right hp5.pos heq)
  exact ⟨h1234.1, h1234.2.1, h1234.2.2.1, h1234.2.2.2, rfl⟩

/-- Ordered `m`-tuple sum `∑_{p₁ < ... < p_m ∈ S} f p₁ * ⋯ * f p_m`. -/
noncomputable def ordSum : ℕ → Finset ℕ → (ℕ → ℝ) → ℝ
  | 0, _, _ => 1
  | m + 1, S, f => ∑ p ∈ S, f p * ordSum m (S.filter (p < ·)) f

lemma ordSum_nonneg : ∀ (m : ℕ) (S : Finset ℕ) (f : ℕ → ℝ),
    (∀ p ∈ S, 0 ≤ f p) → 0 ≤ ordSum m S f
  | 0, _, _, _ => zero_le_one
  | m + 1, S, f, hf =>
      Finset.sum_nonneg fun p hp =>
        mul_nonneg (hf p hp) (ordSum_nonneg m _ f fun q hq => hf q (Finset.mem_filter.mp hq).1)

lemma ordSum_mono {f : ℕ → ℝ} (hf : ∀ p, 0 ≤ f p) :
    ∀ (m : ℕ) {S₁ S₂ : Finset ℕ}, S₁ ⊆ S₂ → ordSum m S₁ f ≤ ordSum m S₂ f
  | 0, _, _, _ => le_rfl
  | m + 1, S₁, S₂, hsub => by
      simp only [ordSum]
      have h1 : ∑ p ∈ S₁, f p * ordSum m (S₁.filter (p < ·)) f ≤
          ∑ p ∈ S₁, f p * ordSum m (S₂.filter (p < ·)) f :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
          (ordSum_mono hf m (Finset.filter_subset_filter _ hsub)) (hf p)
      exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
        mul_nonneg (hf p) (ordSum_nonneg m _ f fun q _ => hf q))

private lemma pow_ge_linear_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∀ m : ℕ, y ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * x * y ^ m ≤ (x + y) ^ (m + 1)
  | 0 => le_of_eq (by simp; ring)
  | m + 1 => by
      have ih := pow_ge_linear_add hx hy m
      have h1 : (x + y) * (y ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * x * y ^ m) ≤ (x + y) ^ (m + 2) := by
        rw [show (x + y) ^ (m + 2) = (x + y) * (x + y) ^ (m + 1) by ring]
        exact mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ x + y)
      have hsq : 0 ≤ ((m + 1 : ℕ) : ℝ) * x ^ 2 * y ^ m := by positivity
      have hexp : (x + y) * (y ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * x * y ^ m) =
          y ^ (m + 2) + ((m + 2 : ℕ) : ℝ) * x * y ^ (m + 1) +
            ((m + 1 : ℕ) : ℝ) * x ^ 2 * y ^ m := by
        push_cast; ring
      linarith

lemma ordSum_le_pow_div_factorial {f : ℕ → ℝ} (hf : ∀ p, 0 ≤ f p) :
    ∀ (S : Finset ℕ) (m : ℕ),
      ordSum m S f ≤ (∑ p ∈ S, f p) ^ m / (m.factorial : ℝ) := by
  intro S
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
      intro m
      rcases S.eq_empty_or_nonempty with rfl | hne
      · cases m with
        | zero => simp [ordSum]
        | succ k => simp [ordSum]
      · cases m with
        | zero => simp [ordSum]
        | succ k =>
            set a := S.min' hne
            have haS : a ∈ S := Finset.min'_mem S hne
            set S' := S.erase a
            have hcardS' : S'.card < n := by
              rw [← hn]; exact Finset.card_erase_lt_of_mem haS
            have hfa : S.filter (a < ·) = S' := by
              ext p
              simp only [Finset.mem_filter, Finset.mem_erase, S']
              constructor
              · rintro ⟨hpS, hap⟩; exact ⟨hap.ne', hpS⟩
              · rintro ⟨hne', hpS⟩
                exact ⟨hpS, lt_of_le_of_ne (Finset.min'_le S p hpS) hne'.symm⟩
            have hfp : ∀ p ∈ S', S.filter (p < ·) = S'.filter (p < ·) := by
              intro p hp
              have hap : a < p :=
                lt_of_le_of_ne (Finset.min'_le S p (Finset.mem_of_mem_erase hp))
                  (Finset.ne_of_mem_erase hp).symm
              ext q
              simp only [Finset.mem_filter, Finset.mem_erase, S']
              constructor
              · rintro ⟨hqS, hpq⟩; exact ⟨⟨(lt_trans hap hpq).ne', hqS⟩, hpq⟩
              · rintro ⟨⟨_, hqS⟩, hpq⟩; exact ⟨hqS, hpq⟩
            have hsplit : ordSum (k + 1) S f = f a * ordSum k S' f + ordSum (k + 1) S' f := by
              simp only [ordSum]
              rw [← Finset.add_sum_erase S _ haS, hfa]
              congr 1
              exact Finset.sum_congr rfl fun p hp => by rw [hfp p hp]
            have hsumS : ∑ p ∈ S, f p = f a + ∑ p ∈ S', f p :=
              (Finset.add_sum_erase S f haS).symm
            have ih1 := ih S'.card hcardS' S' rfl k
            have ih2 := ih S'.card hcardS' S' rfl (k + 1)
            rw [hsplit, hsumS]
            set Y := ∑ p ∈ S', f p
            have hYnn : 0 ≤ Y := Finset.sum_nonneg fun p _ => hf p
            have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := by positivity
            have h1 : f a * ordSum k S' f + ordSum (k + 1) S' f ≤
                f a * (Y ^ k / (k.factorial : ℝ)) + Y ^ (k + 1) / ((k + 1).factorial : ℝ) := by
              have ha_le := mul_le_mul_of_nonneg_left ih1 (hf a)
              linarith
            have h2 : f a * (Y ^ k / (k.factorial : ℝ)) + Y ^ (k + 1) / ((k + 1).factorial : ℝ) =
                (Y ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * f a * Y ^ k) / ((k + 1).factorial : ℝ) := by
              rw [Nat.factorial_succ, Nat.cast_mul]
              have hkpos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
              have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
              field_simp [hkpos.ne', hk1pos.ne']
              ring
            exact h1.trans (h2.le.trans (div_le_div_of_nonneg_right
              (pow_ge_linear_add (hf a) hYnn k) hfac_pos.le))

private lemma filter_gt_filter_gt (S : Finset ℕ) {p q : ℕ} (hpq : p < q) :
    (S.filter (p < ·)).filter (q < ·) = S.filter (q < ·) := by
  ext r; simp only [Finset.mem_filter]
  exact ⟨fun ⟨⟨hr, _⟩, hqr⟩ => ⟨hr, hqr⟩, fun ⟨hr, hqr⟩ => ⟨⟨hr, lt_trans hpq hqr⟩, hqr⟩⟩

lemma ordSum_one (S : Finset ℕ) (f : ℕ → ℝ) :
    ordSum 1 S f = ∑ p ∈ S, f p := by
  simp [ordSum]

lemma ordSum_two (S : Finset ℕ) (f : ℕ → ℝ) :
    ordSum 2 S f = ∑ p₁ ∈ S, ∑ p₂ ∈ S.filter (p₁ < ·), f p₁ * f p₂ := by
  simp only [ordSum, mul_one, Finset.mul_sum]

lemma ordSum_three (S : Finset ℕ) (f : ℕ → ℝ) :
    ordSum 3 S f =
      ∑ p₁ ∈ S, ∑ p₂ ∈ S.filter (p₁ < ·), ∑ p₃ ∈ S.filter (p₂ < ·),
        f p₁ * f p₂ * f p₃ := by
  simp only [ordSum, mul_one]
  refine Finset.sum_congr rfl fun p₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p₂ hp₂ => ?_
  rw [filter_gt_filter_gt S (Finset.mem_filter.mp hp₂).2, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma ordSum_four (S : Finset ℕ) (f : ℕ → ℝ) :
    ordSum 4 S f =
      ∑ p₁ ∈ S, ∑ p₂ ∈ S.filter (p₁ < ·), ∑ p₃ ∈ S.filter (p₂ < ·),
        ∑ p₄ ∈ S.filter (p₃ < ·), f p₁ * f p₂ * f p₃ * f p₄ := by
  simp only [ordSum, mul_one]
  refine Finset.sum_congr rfl fun p₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p₂ hp₂ => ?_
  rw [filter_gt_filter_gt S (Finset.mem_filter.mp hp₂).2, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p₃ hp₃ => ?_
  rw [filter_gt_filter_gt S (Finset.mem_filter.mp hp₃).2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma ordSum_five (S : Finset ℕ) (f : ℕ → ℝ) :
    ordSum 5 S f =
      ∑ p₁ ∈ S, ∑ p₂ ∈ S.filter (p₁ < ·), ∑ p₃ ∈ S.filter (p₂ < ·),
        ∑ p₄ ∈ S.filter (p₃ < ·), ∑ p₅ ∈ S.filter (p₄ < ·),
          f p₁ * f p₂ * f p₃ * f p₄ * f p₅ := by
  simp only [ordSum, mul_one]
  refine Finset.sum_congr rfl fun p₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p₂ hp₂ => ?_
  rw [filter_gt_filter_gt S (Finset.mem_filter.mp hp₂).2, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p₃ hp₃ => ?_
  rw [filter_gt_filter_gt S (Finset.mem_filter.mp hp₃).2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p₄ hp₄ => ?_
  rw [filter_gt_filter_gt S (Finset.mem_filter.mp hp₄).2, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma ordSum_six (S : Finset ℕ) (f : ℕ → ℝ) :
    ordSum 6 S f =
      ∑ p₁ ∈ S, ∑ p₂ ∈ S.filter (p₁ < ·), ∑ p₃ ∈ S.filter (p₂ < ·),
        ∑ p₄ ∈ S.filter (p₃ < ·), ∑ p₅ ∈ S.filter (p₄ < ·),
          ∑ p₆ ∈ S.filter (p₅ < ·), f p₁ * f p₂ * f p₃ * f p₄ * f p₅ * f p₆ := by
  simp only [ordSum, mul_one]
  refine Finset.sum_congr rfl fun p₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p₂ hp₂ => ?_
  rw [filter_gt_filter_gt S (Finset.mem_filter.mp hp₂).2, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p₃ hp₃ => ?_
  rw [filter_gt_filter_gt S (Finset.mem_filter.mp hp₃).2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p₄ hp₄ => ?_
  rw [filter_gt_filter_gt S (Finset.mem_filter.mp hp₄).2, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p₅ hp₅ => ?_
  rw [filter_gt_filter_gt S (Finset.mem_filter.mp hp₅).2, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-! ### 3. Analytic Comparisons (`singularFactor`, `li2`, `Theta`, `Dmax`/`Pmax`, `roughCount`) -/

lemma singularFactor_one_le {N d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d) :
    ChenCore.singularFactor N 1 ≤ ChenCore.singularFactor N d := by
  unfold ChenCore.singularFactor
  refine mul_le_mul_of_nonneg_left ?_ ChenCore.twinConst_pos.le
  set S₁ := (N * 1).primeFactors.filter (2 < ·)
  set S₂ := (N * d).primeFactors.filter (2 < ·)
  have hsub : S₁ ⊆ S₂ := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpf, hp2⟩
    rcases Nat.mem_primeFactors.mp hpf with ⟨hpP, hpdvd, _⟩
    rw [mul_one] at hpdvd
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hpP, dvd_mul_of_dvd_left hpdvd d, by positivity⟩, hp2⟩
  have hge1 : ∀ p ∈ S₂, (1 : ℝ) ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2) := fun p hp => by
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    rw [one_le_div (by linarith)]; linarith
  have hsplit : ∏ p ∈ S₂, (((p : ℝ) - 1) / ((p : ℝ) - 2)) =
      (∏ p ∈ S₁, (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
      (∏ p ∈ S₂ \ S₁, (((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
  rw [hsplit]
  have hp1_nn : 0 ≤ ∏ p ∈ S₁, (((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
    Finset.prod_nonneg fun p hp => le_trans zero_le_one (hge1 p (hsub hp))
  have hp2_ge1 : 1 ≤ ∏ p ∈ S₂ \ S₁, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    calc (1 : ℝ) = ∏ _p ∈ S₂ \ S₁, (1 : ℝ) := Finset.prod_const_one.symm
      _ ≤ ∏ p ∈ S₂ \ S₁, (((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
          Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun p hp => hge1 p (Finset.mem_sdiff.mp hp).1
  exact le_mul_of_one_le_right hp1_nn hp2_ge1

lemma div_log_le_mul_li2 {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      (N : ℝ) / Real.log (N : ℝ) ≤ (1 + δ) * ChenCore.li2 (N : ℝ) := by
  set N₀ : ℕ := max 4 (Nat.ceil (2 * (1 + δ) / δ))
  refine ⟨N₀, le_max_left _ _, fun N hN => ?_⟩
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hli_lb : ((N : ℝ) - 2) / Real.log (N : ℝ) ≤ ChenCore.li2 (N : ℝ) := by
    rw [PrimeBV.li2_eq_integral hN2R]
    have hi : IntervalIntegrable (fun u : ℝ => (Real.log u)⁻¹) volume 2 (N : ℝ) :=
      (PrimeBV.continuousOn_inv_log (by norm_num : (1 : ℝ) < 2)).intervalIntegrable_of_Icc hN2R
    have hmono : ∫ _u in (2 : ℝ)..(N : ℝ), (Real.log (N : ℝ))⁻¹ ≤
        ∫ u in (2 : ℝ)..(N : ℝ), (Real.log u)⁻¹ :=
      intervalIntegral.integral_mono_on hN2R intervalIntegrable_const hi fun u hu =>
        inv_anti₀ (Real.log_pos (by linarith [hu.1])) (Real.log_le_log (by linarith [hu.1]) hu.2)
    rwa [intervalIntegral.integral_const, smul_eq_mul, ← div_eq_mul_inv] at hmono
  have hNge : 2 * (1 + δ) / δ ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
  have hnum : (N : ℝ) ≤ (1 + δ) * ((N : ℝ) - 2) := by
    have h1 : 2 * (1 + δ) ≤ δ * (N : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hNge hδ.le
      rwa [mul_div_cancel₀ _ hδ.ne'] at hmul
    linarith
  calc (N : ℝ) / Real.log (N : ℝ)
      ≤ ((1 + δ) * ((N : ℝ) - 2)) / Real.log (N : ℝ) :=
        div_le_div_of_nonneg_right hnum hlogN.le
    _ = (1 + δ) * (((N : ℝ) - 2) / Real.log (N : ℝ)) := by ring
    _ ≤ (1 + δ) * ChenCore.li2 (N : ℝ) := mul_le_mul_of_nonneg_left hli_lb (by linarith)

lemma baseSum_le_Theta (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ spec : FactorSpec k N,
      8 * ChenCore.singularFactor N 1 * ((N : ℝ) / Real.log (N : ℝ)) *
        (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d / ((d : ℝ) * Real.log (dBar N d))) ≤
      (2 + δ) * Theta N spec.Vs := by
  obtain ⟨N₀, hN₀4, hli⟩ := div_log_le_mul_li2 (half_pos hδ)
  refine ⟨N₀, hN₀4, fun N hN spec => ?_⟩
  have hN4 : 4 ≤ N := hN₀4.trans hN
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hsum_le : ChenCore.singularFactor N 1 *
        (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d / ((d : ℝ) * Real.log (dBar N d))) ≤
      ∑ d ∈ Finset.Icc 1 N,
        sigmaWeight N spec.Vs d * ChenCore.singularFactor N d /
          ((d.totient : ℝ) * Real.log (dBar N d)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    by_cases hw0 : sigmaWeight N spec.Vs d = 0
    · simp [hw0]
    · have hw_nn : 0 ≤ sigmaWeight N spec.Vs d := sigmaWeight_nonneg N spec.Vs d
      have hsf := singularFactor_one_le hN1 hd1
      have hsf1_nn : 0 ≤ ChenCore.singularFactor N 1 := (ChenCore.singularFactor_pos N 1).le
      have htot_pos : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd1
      have htot_le : (d.totient : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.totient_le d
      have hdBar_gt1 : 1 < dBar N d := by
        have hW : Wlevel k N ≤ dBar N d := dBar_ge_W hN2 spec hw0
        have hW1 : 1 < Wlevel k N := Real.one_lt_rpow hNgt1 (pow_pos δ₀_pos _)
        exact lt_of_lt_of_le hW1 hW
      have hlog_pos : 0 < Real.log (dBar N d) := Real.log_pos hdBar_gt1
      have hnum : sigmaWeight N spec.Vs d * ChenCore.singularFactor N 1 ≤
          sigmaWeight N spec.Vs d * ChenCore.singularFactor N d :=
        mul_le_mul_of_nonneg_left hsf hw_nn
      have hden : (d.totient : ℝ) * Real.log (dBar N d) ≤ (d : ℝ) * Real.log (dBar N d) :=
        mul_le_mul_of_nonneg_right htot_le hlog_pos.le
      calc ChenCore.singularFactor N 1 * (sigmaWeight N spec.Vs d / ((d : ℝ) * Real.log (dBar N d)))
          = (sigmaWeight N spec.Vs d * ChenCore.singularFactor N 1) / ((d : ℝ) * Real.log (dBar N d)) := by ring
        _ ≤ (sigmaWeight N spec.Vs d * ChenCore.singularFactor N d) /
              ((d.totient : ℝ) * Real.log (dBar N d)) :=
            div_le_div₀ (mul_nonneg hw_nn (ChenCore.singularFactor_pos N d).le) hnum (mul_pos htot_pos hlog_pos) hden
  have hliN := hli N hN
  have hfac_eq : 8 * ((1 + δ / 2) * ChenCore.li2 (N : ℝ)) = (2 + δ) * (4 * ChenCore.li2 (N : ℝ)) := by ring
  unfold Theta
  calc 8 * ChenCore.singularFactor N 1 * ((N : ℝ) / Real.log (N : ℝ)) *
          (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d / ((d : ℝ) * Real.log (dBar N d)))
      = 8 * ((N : ℝ) / Real.log (N : ℝ)) *
          (ChenCore.singularFactor N 1 *
            ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d / ((d : ℝ) * Real.log (dBar N d))) := by ring
    _ ≤ 8 * ((1 + δ / 2) * ChenCore.li2 (N : ℝ)) *
          (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d * ChenCore.singularFactor N d /
            ((d.totient : ℝ) * Real.log (dBar N d))) := by
        have hsum1_nn : 0 ≤ ChenCore.singularFactor N 1 *
            ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d / ((d : ℝ) * Real.log (dBar N d)) := by
          refine mul_nonneg (ChenCore.singularFactor_pos N 1).le (Finset.sum_nonneg fun d _ => ?_)
          by_cases hw0 : sigmaWeight N spec.Vs d = 0
          · simp [hw0]
          · have hW1 : 1 < Wlevel k N := Real.one_lt_rpow hNgt1 (pow_pos δ₀_pos _)
            have hlog_pos : 0 < Real.log (dBar N d) := Real.log_pos (lt_of_lt_of_le hW1 (dBar_ge_W hN2 spec hw0))
            have hw_nn := sigmaWeight_nonneg N spec.Vs d
            positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left hliN (by norm_num)) hsum_le hsum1_nn
          (mul_nonneg (by norm_num) (mul_nonneg (by linarith) (PrimeBV.li2_nonneg _)))
    _ = (2 + δ) * (4 * ChenCore.li2 (N : ℝ) *
          ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d * ChenCore.singularFactor N d /
            ((d.totient : ℝ) * Real.log (dBar N d))) := by rw [hfac_eq, mul_assoc]

/-- Uniform upper envelope `Dmax` for `dBar N d` across the support of `sigmaWeight N spec.Vs`. -/
noncomputable def Dmax (N : ℕ) (Vs : List ℝ) : ℝ :=
  (Qlevel N / Vs.prod) * (Δgrid N) ^ Vs.length

/-- Uniform upper prime cutoff `Pmax = Dmax ^ b_hi` for switched terms. -/
noncomputable def Pmax (N : ℕ) (Vs : List ℝ) (b_hi : ℝ) : ℝ :=
  (Dmax N Vs) ^ b_hi

lemma prod_Vs_ge_one {k N : ℕ} (hN : 1 ≤ N) (spec : FactorSpec k N) :
    1 ≤ spec.Vs.prod := by
  have hall : ∀ l : List ℝ, (∀ V ∈ l, (1 : ℝ) ≤ V) → 1 ≤ l.prod := by
    intro l; induction l with
    | nil => intro _; simp
    | cons a t ih =>
        intro h
        simp only [List.prod_cons]
        exact one_le_mul_of_one_le_of_one_le (h a List.mem_cons_self)
          (ih fun V hV => h V (List.mem_cons_of_mem a hV))
  exact hall spec.Vs fun V hV => (Wlevel_ge_one k hN).trans (spec.ge_W V hV)

lemma Dmax_ge_Wlevel {k N : ℕ} (hN : 2 ≤ N) (spec : FactorSpec k N) :
    Wlevel k N ≤ Dmax N spec.Vs := by
  have hN1 : 1 ≤ N := by omega
  have hprod1 : 1 ≤ spec.Vs.prod := prod_Vs_ge_one hN1 spec
  have hΔ1 : 1 ≤ (Δgrid N) ^ spec.Vs.length := one_le_pow₀ (Δgrid_gt_one hN).le
  unfold Dmax
  have hdiv : Wlevel k N ≤ Qlevel N / spec.Vs.prod := by
    rw [le_div_iff₀ (by linarith)]
    by_cases hne : spec.Vs = []
    · rw [hne, List.prod_nil, mul_one]
      unfold Wlevel Qlevel
      refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) ?_
      have hδ : δ₀ ^ (1 + k) ≤ δ₀ := by
        rw [pow_add, pow_one]
        exact mul_le_of_le_one_right δ₀_pos.le (pow_le_one₀ δ₀_pos.le (by unfold δ₀; norm_num))
      unfold δ₀ at *; linarith
    · rw [mul_comm]; exact spec.prod_mul_W_le_Q hN1 hne
  exact hdiv.trans (le_mul_of_one_le_right (div_nonneg (Qlevel_pos hN1).le (by linarith)) hΔ1)

lemma Dmax_le_Q_mul_Delta {k N : ℕ} (hN : 2 ≤ N) (spec : FactorSpec k N) :
    Dmax N spec.Vs ≤ Qlevel N * (Δgrid N) ^ k := by
  have hN1 : 1 ≤ N := by omega
  have hprod1 : 1 ≤ spec.Vs.prod := prod_Vs_ge_one hN1 spec
  unfold Dmax
  have h1 : Qlevel N / spec.Vs.prod ≤ Qlevel N := div_le_self (Qlevel_pos hN1).le hprod1
  have h2 : (Δgrid N) ^ spec.Vs.length ≤ (Δgrid N) ^ k :=
    pow_le_pow_right₀ (Δgrid_gt_one hN).le spec.len_le
  exact mul_le_mul h1 h2 (pow_nonneg (Δgrid_pos hN).le _) (Qlevel_pos hN1).le

lemma dBar_le_Dmax_le_mul {k N : ℕ} (hN : 2 ≤ N) (spec : FactorSpec k N) {d : ℕ}
    (hd : sigmaWeight N spec.Vs d ≠ 0) :
    dBar N d ≤ Dmax N spec.Vs ∧ Dmax N spec.Vs ≤ dBar N d * (Δgrid N) ^ k := by
  have hN1 : 1 ≤ N := by omega
  have hVpos : ∀ V ∈ spec.Vs, 0 < V := fun V hV => (Wlevel_pos k hN1).trans_le (spec.ge_W V hV)
  obtain ⟨hd1, _, _, hd_lo, hd_hi, _⟩ := sigmaWeight_support hN spec.Vs hVpos hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hprod_pos : 0 < spec.Vs.prod := lt_of_lt_of_le zero_lt_one (prod_Vs_ge_one hN1 spec)
  have hΔ_pos : 0 < (Δgrid N) ^ spec.Vs.length := pow_pos (Δgrid_pos hN) _
  unfold dBar Dmax
  constructor
  · rw [div_le_iff₀ hd_pos]
    have hmul : Qlevel N / spec.Vs.prod * (Δgrid N) ^ spec.Vs.length * (d : ℝ) =
        Qlevel N * ((d : ℝ) / (spec.Vs.prod / (Δgrid N) ^ spec.Vs.length)) := by
      field_simp [hprod_pos.ne', hΔ_pos.ne']
    rw [hmul]
    exact le_mul_of_one_le_right (Qlevel_pos hN1).le
      ((one_le_div (div_pos hprod_pos hΔ_pos)).mpr hd_lo)
  · have h1 : Qlevel N / spec.Vs.prod ≤ Qlevel N / (d : ℝ) :=
      div_le_div_of_nonneg_left (Qlevel_pos hN1).le hd_pos hd_hi
    have h2 : (Δgrid N) ^ spec.Vs.length ≤ (Δgrid N) ^ k :=
      pow_le_pow_right₀ (Δgrid_gt_one hN).le spec.len_le
    exact mul_le_mul h1 h2 hΔ_pos.le (div_nonneg (Qlevel_pos hN1).le hd_pos.le)

lemma Pmax_bounds_of_support {k N : ℕ} (hN : 2 ≤ N) (spec : FactorSpec k N) {d : ℕ}
    (hd : sigmaWeight N spec.Vs d ≠ 0) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (dBar N d) ^ b ≤ Pmax N spec.Vs b ∧ Pmax N spec.Vs b ≤ (dBar N d) ^ b * (Δgrid N) ^ k := by
  have hN1 : 1 ≤ N := by omega
  have hdBar_pos : 0 < dBar N d := lt_of_lt_of_le (Wlevel_pos k hN1) (dBar_ge_W hN spec hd)
  obtain ⟨h1, h2⟩ := dBar_le_Dmax_le_mul hN spec hd
  unfold Pmax
  constructor
  · exact Real.rpow_le_rpow hdBar_pos.le h1 hb0
  · calc (Dmax N spec.Vs) ^ b
        ≤ (dBar N d * (Δgrid N) ^ k) ^ b := Real.rpow_le_rpow (by linarith) h2 hb0
      _ = (dBar N d) ^ b * ((Δgrid N) ^ k) ^ b :=
          Real.mul_rpow hdBar_pos.le (pow_nonneg (Δgrid_pos hN).le _)
      _ ≤ (dBar N d) ^ b * ((Δgrid N) ^ k) ^ (1 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (Δgrid_gt_one hN).le) hb1)
            (Real.rpow_nonneg hdBar_pos.le _)
      _ = (dBar N d) ^ b * (Δgrid N) ^ k := by rw [Real.rpow_one]

lemma Pmax_range_asymp (k : ℕ) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ spec : FactorSpec k N, ∀ b : ℝ,
      (1 / 5 : ℝ) ≤ b → b ≤ 10 / 21 →
      (N : ℝ) ^ (2 * (δ₀ ^ (1 + k) / 10)) ≤ Pmax N spec.Vs b ∧
        Pmax N spec.Vs b ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
  set N₁ : ℕ := max 4 (Nat.ceil ((2 : ℝ) ^ (84 * k)))
  refine ⟨N₁, le_max_left _ _, fun N hN spec b hblo hbhi => ?_⟩
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN1 : 1 ≤ Real.log (N : ℝ) := by
    have he : Real.exp 1 ≤ (N : ℝ) :=
      (le_trans (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 4) (by exact_mod_cast hN4))
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos 1) he
  have hΔle2 : Δgrid N ≤ 2 := by
    unfold Δgrid
    have h1 : 1 / (Real.log (N : ℝ)) ^ 4 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ hlogN1
    linarith
  have hDgeW : Wlevel k N ≤ Dmax N spec.Vs := Dmax_ge_Wlevel hN2 spec
  have hWge1 : 1 ≤ Wlevel k N := Wlevel_ge_one k hN1
  constructor
  · unfold Pmax
    calc (N : ℝ) ^ (2 * (δ₀ ^ (1 + k) / 10))
        = (N : ℝ) ^ (δ₀ ^ (1 + k) * (1 / 5 : ℝ)) := by congr 1; ring
      _ = (Wlevel k N) ^ (1 / 5 : ℝ) := by unfold Wlevel; rw [Real.rpow_mul hNpos.le]
      _ ≤ (Wlevel k N) ^ b := Real.rpow_le_rpow_of_exponent_le hWge1 hblo
      _ ≤ (Dmax N spec.Vs) ^ b := Real.rpow_le_rpow (by linarith) hDgeW (by linarith)
  · unfold Pmax
    have hDle := Dmax_le_Q_mul_Delta hN2 spec
    have h2k : (2 : ℝ) ^ k ≤ (N : ℝ) ^ (1 / 84 : ℝ) := by
      have hNge : (2 : ℝ) ^ (84 * k) ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
      calc (2 : ℝ) ^ k = ((2 : ℝ) ^ ((84 * k : ℕ) : ℝ)) ^ (1 / 84 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
            congr 1; push_cast; ring
        _ = ((2 : ℝ) ^ (84 * k)) ^ (1 / 84 : ℝ) := by rw [Real.rpow_natCast]
        _ ≤ (N : ℝ) ^ (1 / 84 : ℝ) := Real.rpow_le_rpow (by positivity) hNge (by norm_num)
    have hΔk_le : (Δgrid N) ^ k ≤ (N : ℝ) ^ (1 / 84 : ℝ) :=
      (pow_le_pow_left₀ (Δgrid_pos hN2).le hΔle2 k).trans h2k
    have hD_le_pow : Dmax N spec.Vs ≤ (N : ℝ) ^ ((1 / 2 : ℝ) + 1 / 84) := by
      calc Dmax N spec.Vs ≤ Qlevel N * (Δgrid N) ^ k := hDle
        _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 84 : ℝ) := by
            refine mul_le_mul ?_ hΔk_le (pow_nonneg (Δgrid_pos hN2).le _) (Real.rpow_nonneg hNpos.le _)
            unfold Qlevel δ₀
            exact Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num)
        _ = (N : ℝ) ^ ((1 / 2 : ℝ) + 1 / 84) := (Real.rpow_add hNpos _ _).symm
    have hD_ge1 : 1 ≤ Dmax N spec.Vs := hWge1.trans hDgeW
    calc (Dmax N spec.Vs) ^ b
        ≤ (Dmax N spec.Vs) ^ (10 / 21 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD_ge1 hbhi
      _ ≤ ((N : ℝ) ^ ((1 / 2 : ℝ) + 1 / 84)) ^ (10 / 21 : ℝ) :=
          Real.rpow_le_rpow (by linarith) hD_le_pow (by norm_num)
      _ = (N : ℝ) ^ (((1 / 2 : ℝ) + 1 / 84) * (10 / 21 : ℝ)) := (Real.rpow_mul hNpos.le _ _).symm
      _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num)

lemma roughCount_split_one_and_ge {x y : ℝ} (hy : 2 ≤ y) :
    roughCount x y ≤ (if 1 ≤ x then (1 : ℝ) else 0) + (if y ≤ x then roughCount x y else 0) := by
  by_cases hyx : y ≤ x
  · have h1x : 1 ≤ x := by linarith
    simp only [h1x, hyx, ↓reduceIte]
    linarith [roughCount_nonneg x y]
  · simp only [hyx, ↓reduceIte, add_zero]
    by_cases h1x : 1 ≤ x
    · simp only [h1x, ↓reduceIte]
      unfold roughCount
      have hsub : (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ∀ p : ℕ, p ∈ n.primeFactors → y ≤ (p : ℝ)) ⊆ {1} := by
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hI, hrough⟩
        rcases Finset.mem_Icc.mp hI with ⟨hn1, hnx⟩
        refine Finset.mem_singleton.mpr ?_
        by_contra hne1
        have hn2 : 2 ≤ n := by omega
        have hpP : n.minFac.Prime := Nat.minFac_prime (by omega)
        have hpdvd : n.minFac ∣ n := Nat.minFac_dvd n
        have hp_ge_y : y ≤ (n.minFac : ℝ) :=
          hrough n.minFac (Nat.mem_primeFactors.mpr ⟨hpP, hpdvd, by omega⟩)
        have hp_le_n : (n.minFac : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.minFac_le (by omega)
        have hn_le_x : (n : ℝ) ≤ x :=
          (by exact_mod_cast hnx : (n : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
        linarith
      have hcard : ((Finset.Icc 1 ⌊x⌋₊).filter
          (fun n : ℕ => ∀ p : ℕ, p ∈ n.primeFactors → y ≤ (p : ℝ))).card ≤ 1 := by
        simpa using Finset.card_le_card hsub
      exact_mod_cast hcard
    · simp only [h1x, ↓reduceIte]
      unfold roughCount
      have hfl0 : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (lt_of_not_ge h1x)
      rw [hfl0]; simp

lemma candSet_mem_props {N c : ℕ} (hN : 4 ≤ N) (hEven : Even N) (hc : c ∈ candSet N) :
    2 ≤ c ∧ c < N ∧ Odd c ∧ Nat.Coprime c N ∧ (N - c).Prime := by
  unfold candSet ChenCore.shiftedCand ChenCore.candPrimes at hc
  rcases Finset.mem_image.mp hc with ⟨q, hq, rfl⟩
  rcases Finset.mem_filter.mp hq with ⟨hqI, hqP, _, hqndvd⟩
  rcases Finset.mem_Icc.mp hqI with ⟨hq2, hqN2⟩
  have h2c : 2 ≤ N - q := by omega
  have hclt : N - q < N := by omega
  have hqne2 : q ≠ 2 := by
    intro h2; subst h2
    exact hqndvd (even_iff_two_dvd.mp hEven)
  have hqOdd : Odd q := hqP.odd_of_ne_two hqne2
  have hcOdd : Odd (N - q) := by
    rcases hEven with ⟨k, hk⟩
    rcases hqOdd with ⟨m, hm⟩
    refine ⟨k - m - 1, ?_⟩
    omega
  have hcop : Nat.Coprime (N - q) N := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    set g := Nat.gcd (N - q) N
    have hg2 : 2 ≤ g := by
      have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
      omega
    have hpdvd_g : g.minFac ∣ g := Nat.minFac_dvd g
    have hpP : g.minFac.Prime := Nat.minFac_prime (by omega)
    have hpc : g.minFac ∣ N - q := dvd_trans hpdvd_g (Nat.gcd_dvd_left _ _)
    have hpN : g.minFac ∣ N := dvd_trans hpdvd_g (Nat.gcd_dvd_right _ _)
    have hpq : g.minFac ∣ q := by
      have hsum : N - q + q = N := Nat.sub_add_cancel (by omega)
      exact (Nat.dvd_add_right hpc).mp (hsum.symm ▸ hpN)
    have hpeq : g.minFac = q := (Nat.prime_dvd_prime_iff_eq hpP hqP).mp hpq
    rw [hpeq] at hpN
    exact hqndvd hpN
  have hsub : N - (N - q) = q := by omega
  rw [hsub]
  exact ⟨h2c, hclt, hcOdd, hcop, hqP⟩

lemma primeBinY_recip_upper_of_le_Pmax (k : ℕ) {a_min b_hi ε : ℝ}
    (ha_min : 0 < a_min) (hb_lo : a_min ≤ b_hi) (hb_hi : b_hi ≤ 1) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ spec : FactorSpec k N, ∀ d : ℕ,
      sigmaWeight N spec.Vs d ≠ 0 → ∀ u : ℝ, a_min ≤ u → u ≤ b_hi →
      let Y := dBar N d
      let b_eff := Real.log (Pmax N spec.Vs b_hi) / Real.log Y
      b_hi ≤ b_eff ∧
        ∑ p ∈ primeBinY Y u b_eff, (1 : ℝ) / (p : ℝ) ≤ Real.log (b_hi / u) + ε := by
  set α : ℝ := δ₀ ^ (1 + k)
  have hα : 0 < α := pow_pos δ₀_pos _
  set L₁ : ℝ := max 2 (max (4 * (ChenMertens.mertensC + 1) / (a_min * α * ε))
    (2 * (k : ℝ) / (a_min * α * ε) + 1))
  set N₁ : ℕ := max 4 (max (Nat.ceil (Real.exp L₁)) (Nat.ceil ((2 : ℝ) ^ ((a_min * α)⁻¹))))
  refine ⟨N₁, le_max_left _ _, fun N hN spec d hd u hu_lo hu_hi => ?_⟩
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_ge : L₁ ≤ Real.log (N : ℝ) :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _)
      ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hN))))
  have hlogN_ge2 : 2 ≤ Real.log (N : ℝ) := (le_max_left _ _).trans hlogN_ge
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hY_geW : (N : ℝ) ^ α ≤ dBar N d := dBar_ge_W hN2 spec hd
  have hY_gt1 : 1 < dBar N d := lt_of_lt_of_le (Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < N)) hα) hY_geW
  have hY_pos : 0 < dBar N d := by linarith
  have hlogY_ge : α * Real.log (N : ℝ) ≤ Real.log (dBar N d) := by
    calc α * Real.log (N : ℝ) = Real.log ((N : ℝ) ^ α) := (Real.log_rpow hNpos α).symm
      _ ≤ Real.log (dBar N d) := Real.log_le_log (Real.rpow_pos_of_pos hNpos α) hY_geW
  have hlogY_pos : 0 < Real.log (dBar N d) := lt_of_lt_of_le (mul_pos hα hlogN_pos) hlogY_ge
  obtain ⟨hP_lo, hP_hi⟩ := Pmax_bounds_of_support hN2 spec hd (le_trans ha_min.le hb_lo) hb_hi
  set b_eff := Real.log (Pmax N spec.Vs b_hi) / Real.log (dBar N d)
  have hb_le_eff : b_hi ≤ b_eff := by
    dsimp only [b_eff]
    rw [le_div_iff₀ hlogY_pos]
    calc b_hi * Real.log (dBar N d) = Real.log ((dBar N d) ^ b_hi) := (Real.log_rpow hY_pos b_hi).symm
      _ ≤ Real.log (Pmax N spec.Vs b_hi) := Real.log_le_log (Real.rpow_pos_of_pos hY_pos b_hi) hP_lo
  have hYu_ge2 : 2 ≤ (dBar N d) ^ u := by
    have hNge2 : (2 : ℝ) ^ ((a_min * α)⁻¹) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hN))
    calc (2 : ℝ) = ((2 : ℝ) ^ ((a_min * α)⁻¹)) ^ (a_min * α) := by
          rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ (by positivity), Real.rpow_one]
      _ ≤ (N : ℝ) ^ (a_min * α) := Real.rpow_le_rpow (by positivity) hNge2 (by positivity)
      _ = ((N : ℝ) ^ α) ^ a_min := by rw [← Real.rpow_mul hNpos.le, mul_comm]
      _ ≤ (dBar N d) ^ a_min := Real.rpow_le_rpow (Real.rpow_nonneg hNpos.le _) hY_geW ha_min.le
      _ ≤ (dBar N d) ^ u := Real.rpow_le_rpow_of_exponent_le hY_gt1.le hu_lo
  have hmert := (abs_le.mp (primeBinY_recip_sub_log_bound hY_gt1 (lt_of_lt_of_le ha_min hu_lo)
    (hu_hi.trans hb_le_eff) hYu_ge2)).2
  have hmert_err : 2 * (ChenMertens.mertensC + 1) / (u * Real.log (dBar N d)) ≤ ε / 2 := by
    have h1 : 4 * (ChenMertens.mertensC + 1) / (a_min * α * ε) ≤ Real.log (N : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hlogN_ge
    have h2 : 4 * (ChenMertens.mertensC + 1) ≤ a_min * α * ε * Real.log (N : ℝ) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ a_min * α * ε)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    have h3 : a_min * α * Real.log (N : ℝ) ≤ u * Real.log (dBar N d) := by
      calc a_min * α * Real.log (N : ℝ) = a_min * (α * Real.log (N : ℝ)) := by ring
        _ ≤ u * Real.log (dBar N d) := mul_le_mul hu_lo hlogY_ge (by positivity) (by linarith)
    rw [div_le_iff₀ (mul_pos (lt_of_lt_of_le ha_min hu_lo) hlogY_pos)]
    nlinarith [ChenMertens.mertensC_pos]
  have hlog_gap : Real.log (b_eff / b_hi) ≤ ε / 2 := by
    have hb_pos : 0 < b_hi := lt_of_lt_of_le ha_min hb_lo
    have hbeff_hi : b_eff ≤ b_hi + (k : ℝ) / (Real.log (N : ℝ) * α) := by
      dsimp only [b_eff]
      rw [div_le_iff₀ hlogY_pos]
      have hlogP : Real.log (Pmax N spec.Vs b_hi) ≤
          b_hi * Real.log (dBar N d) + (k : ℝ) * Real.log (Δgrid N) := by
        calc Real.log (Pmax N spec.Vs b_hi)
            ≤ Real.log ((dBar N d) ^ b_hi * (Δgrid N) ^ k) :=
              Real.log_le_log (lt_of_lt_of_le (Real.rpow_pos_of_pos hY_pos b_hi) hP_lo) hP_hi
          _ = Real.log ((dBar N d) ^ b_hi) + Real.log ((Δgrid N) ^ k) :=
              Real.log_mul (Real.rpow_pos_of_pos hY_pos b_hi).ne' (pow_pos (Δgrid_pos hN2) k).ne'
          _ = b_hi * Real.log (dBar N d) + (k : ℝ) * Real.log (Δgrid N) := by
              rw [Real.log_rpow hY_pos b_hi, Real.log_pow]
      have hlogΔ : Real.log (Δgrid N) ≤ 1 := by
        have h1 : Real.log (Δgrid N) ≤ Δgrid N - 1 := Real.log_le_sub_one_of_pos (Δgrid_pos hN2)
        have h2 : Δgrid N - 1 = 1 / (Real.log (N : ℝ)) ^ 4 := by unfold Δgrid; ring
        have h3 : 1 / (Real.log (N : ℝ)) ^ 4 ≤ 1 := by
          rw [div_le_one (by positivity)]; exact one_le_pow₀ (by linarith)
        linarith
      have hterm : (k : ℝ) * Real.log (Δgrid N) ≤ (k : ℝ) / (Real.log (N : ℝ) * α) * Real.log (dBar N d) := by
        calc (k : ℝ) * Real.log (Δgrid N) ≤ (k : ℝ) * 1 := mul_le_mul_of_nonneg_left hlogΔ (Nat.cast_nonneg k)
          _ = (k : ℝ) / (Real.log (N : ℝ) * α) * (α * Real.log (N : ℝ)) := by
              field_simp [hα.ne', hlogN_pos.ne']
          _ ≤ (k : ℝ) / (Real.log (N : ℝ) * α) * Real.log (dBar N d) :=
              mul_le_mul_of_nonneg_left hlogY_ge (by positivity)
      linarith
    have hlog1 : Real.log (b_eff / b_hi) ≤ b_eff / b_hi - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (lt_of_lt_of_le hb_pos hb_le_eff) hb_pos)
    have hdiff : b_eff / b_hi - 1 ≤ (k : ℝ) / (a_min * α * Real.log (N : ℝ)) := by
      have h1 : b_eff - b_hi ≤ (k : ℝ) / (Real.log (N : ℝ) * α) := by linarith
      calc b_eff / b_hi - 1 = (b_eff - b_hi) / b_hi := by field_simp [hb_pos.ne']
        _ ≤ ((k : ℝ) / (Real.log (N : ℝ) * α)) / a_min :=
            div_le_div₀ (by positivity) h1 ha_min hb_lo
        _ = (k : ℝ) / (a_min * α * Real.log (N : ℝ)) := by ring
    have hL : 2 * (k : ℝ) / (a_min * α * ε) ≤ Real.log (N : ℝ) := by
      have := ((le_max_right _ _).trans (le_max_right _ _)).trans hlogN_ge
      linarith
    have h2 : (k : ℝ) / (a_min * α * Real.log (N : ℝ)) ≤ ε / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ a_min * α * ε)
      rw [mul_div_cancel₀ _ (by positivity)] at hmul
      linarith
    linarith
  have hlog_eq : Real.log (b_eff / u) = Real.log (b_hi / u) + Real.log (b_eff / b_hi) := by
    have hb_pos : 0 < b_hi := lt_of_lt_of_le ha_min hb_lo
    have hu_pos : 0 < u := lt_of_lt_of_le ha_min hu_lo
    have hbeff_pos : 0 < b_eff := lt_of_lt_of_le hb_pos hb_le_eff
    rw [← Real.log_mul (div_pos hb_pos hu_pos).ne' (div_pos hbeff_pos hb_pos).ne']
    congr 1; field_simp [hb_pos.ne', hu_pos.ne']
  exact ⟨hb_le_eff, by linarith⟩

end Chen1978
