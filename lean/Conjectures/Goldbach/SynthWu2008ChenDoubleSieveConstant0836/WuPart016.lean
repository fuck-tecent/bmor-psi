import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart008
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart009

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.SieveTheory.Arithmetic.MertensTheorem

namespace MathlibNt.SieveTheory.MertensTheorem

open Filter Real Finset

open scoped Topology

noncomputable def primeReciprocalSum (x : ℕ) : ℝ :=
  ((range (x + 1)).filter Nat.Prime).sum (fun p => 1 / (p : ℝ))

theorem primeReciprocalSum_eq_analyticNumberTheory (x : ℕ) :
    primeReciprocalSum x = AnalyticNumberTheory.Mertens.primeReciprocalSum x := rfl

theorem mertens_second_theorem :
    ∃ B₁ : ℝ, ∃ C : ℝ,
      ∀ x : ℕ, 2 ≤ x →
        |primeReciprocalSum x - (log (log x) + B₁)| ≤ C / log x := by
  obtain ⟨C, hC, hbound⟩ :=
    AnalyticNumberTheory.Mertens.mertensSecond_nat
  refine ⟨AnalyticNumberTheory.Mertens.mertensSecondConstant, C, ?_⟩
  intro x hx
  simpa only [primeReciprocalSum_eq_analyticNumberTheory] using hbound x hx

noncomputable def rpowFloor (N : ℕ) (a : ℝ) : ℕ :=
  Nat.floor ((N : ℝ) ^ a)

private theorem wu101_tendsto_rpowFloor_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ => rpowFloor N a) atTop atTop := by
  exact tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop)

private theorem wu101_eventually_two_le_rpowFloor {a : ℝ} (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, 2 ≤ rpowFloor N a :=
  (wu101_tendsto_rpowFloor_atTop ha).eventually (eventually_ge_atTop 2)

private theorem wu101_tendsto_rpowFloor_div_rpow {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ => (rpowFloor N a : ℝ) / ((N : ℝ) ^ a))
      atTop (nhds 1) := by
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have hlower : Tendsto (fun N : ℕ => 1 - 1 / ((N : ℝ) ^ a))
      atTop (nhds 1) := by
    simpa using (hpow.const_div_atTop 1).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [hpow.eventually (eventually_gt_atTop 0)] with N hpos
    have hfloorlt : ((N : ℝ) ^ a) < (rpowFloor N a : ℝ) + 1 := by
      exact_mod_cast Nat.lt_floor_add_one ((N : ℝ) ^ a)
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hpos]
    simpa only [one_mul] using le_of_lt hfloorlt
  · filter_upwards [hpow.eventually (eventually_gt_atTop 0)] with N hpos
    rw [div_le_one hpos]
    exact Nat.floor_le (le_of_lt hpos)

private theorem wu101_tendsto_log_rpowFloor_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ => log (rpowFloor N a : ℝ)) atTop atTop := by
  exact Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp (wu101_tendsto_rpowFloor_atTop ha))

private theorem wu101_tendsto_log_rpowFloor_sub_log_rpow {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ =>
      log (rpowFloor N a : ℝ) - log ((N : ℝ) ^ a))
      atTop (nhds 0) := by
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have h := (wu101_tendsto_rpowFloor_div_rpow ha).log one_ne_zero
  simpa only [Real.log_one] using h.congr' (by
    filter_upwards [wu101_eventually_two_le_rpowFloor ha,
      hpow.eventually (eventually_gt_atTop 0)] with N hfloor hpowPos
    rw [Real.log_div (by positivity) (ne_of_gt hpowPos)])

private theorem wu101_tendsto_log_log_rpowFloor_sub {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ =>
      log (log (rpowFloor N a : ℝ)) -
        (log a + log (log (N : ℝ)))) atTop (nhds 0) := by
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have hlogpow : Tendsto (fun N : ℕ => log ((N : ℝ) ^ a))
      atTop atTop :=
    Real.tendsto_log_atTop.comp hpow
  have hsmallRatio : Tendsto (fun N : ℕ =>
      (log (rpowFloor N a : ℝ) - log ((N : ℝ) ^ a)) /
        log ((N : ℝ) ^ a)) atTop (nhds 0) :=
    (wu101_tendsto_log_rpowFloor_sub_log_rpow ha).div_atTop hlogpow
  have hden : ∀ᶠ N : ℕ in atTop, log ((N : ℝ) ^ a) ≠ 0 := by
    filter_upwards [hlogpow.eventually (eventually_gt_atTop 0)] with N hN
    exact ne_of_gt hN
  have hlogRatio : Tendsto (fun N : ℕ =>
      log (rpowFloor N a : ℝ) / log ((N : ℝ) ^ a))
      atTop (nhds 1) := by
    simpa only [zero_add] using (hsmallRatio.add_const 1).congr' (by
      filter_upwards [hden] with N hN
      field_simp [hN]
      ring)
  have hloglogRatio := hlogRatio.log one_ne_zero
  simpa only [Real.log_one] using hloglogRatio.congr' (by
    filter_upwards [wu101_eventually_two_le_rpowFloor ha,
      hlogpow.eventually (eventually_gt_atTop 0),
      eventually_gt_atTop (1 : ℕ)] with N hfloor hlogpowPos hN
    have hNpos : (0 : ℝ) < N := by
      exact_mod_cast Nat.zero_lt_of_lt hN
    have hlogNpos : 0 < log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast hN)
    have hlogfloorPos : 0 < log (rpowFloor N a : ℝ) :=
      Real.log_pos (by
        exact_mod_cast lt_of_lt_of_le Nat.one_lt_two hfloor)
    rw [Real.log_div (ne_of_gt hlogfloorPos) (ne_of_gt hlogpowPos)]
    congr 1
    rw [Real.log_rpow hNpos,
      Real.log_mul (ne_of_gt ha) (ne_of_gt hlogNpos)])

private theorem wu101_tendsto_mertens_error_rpowFloor {a B C : ℝ} (ha : 0 < a)
    (hM : ∀ x : ℕ, 2 ≤ x →
      |primeReciprocalSum x - (log (log x) + B)| ≤ C / log x) :
    Tendsto (fun N : ℕ =>
      primeReciprocalSum (rpowFloor N a) -
        (log (log (rpowFloor N a)) + B)) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hupper : Tendsto
      (fun N : ℕ => C / log (rpowFloor N a : ℝ))
      atTop (nhds 0) :=
    (wu101_tendsto_log_rpowFloor_atTop ha).const_div_atTop C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun N => norm_nonneg _) ?_
  filter_upwards [wu101_eventually_two_le_rpowFloor ha] with N hN
  simpa only [Real.norm_eq_abs] using hM (rpowFloor N a) hN

private theorem wu101_tendsto_mertens_prefix_normalized {a B C : ℝ} (ha : 0 < a)
    (hM : ∀ x : ℕ, 2 ≤ x →
      |primeReciprocalSum x - (log (log x) + B)| ≤ C / log x) :
    Tendsto (fun N : ℕ =>
      primeReciprocalSum (rpowFloor N a) -
        (log a + log (log (N : ℝ)) + B))
      atTop (nhds 0) := by
  have h := (wu101_tendsto_mertens_error_rpowFloor ha hM).add
    (wu101_tendsto_log_log_rpowFloor_sub ha)
  convert h using 1
  · funext N
    ring
  · ring_nf

noncomputable def primeProduct (x : ℕ) : ℝ :=
  ((range (x + 1)).filter Nat.Prime).prod (fun p => 1 - 1 / (p : ℝ))

theorem primeProduct_eq_analyticNumberTheory (x : ℕ) :
    primeProduct x = AnalyticNumberTheory.Mertens.primeProduct x := rfl

theorem mertens_product_formula :
    ∃ C : ℝ,
      ∀ x : ℕ, 2 ≤ x →
        |primeProduct x - exp (-eulerMascheroniConstant) / log x| ≤
          C / (log x) ^ 2 := by
  obtain ⟨C, _hC, hbound⟩ :=
    AnalyticNumberTheory.Mertens.primeProduct_mertens_nat
  refine ⟨C, fun x hx => ?_⟩
  simpa only [primeProduct_eq_analyticNumberTheory] using hbound x hx

private lemma wu101_log_one_sub_bound {t : ℝ} (ht0 : 0 < t) (htle : t ≤ 1 / 2) :
    |log (1 - t) + t| ≤ 2 * t ^ 2 := by
  exact AnalyticNumberTheory.Mertens.abs_log_one_sub_add_le ht0 htle

private lemma wu101_log_one_sub_prime_bound {p : ℕ} (hp : p.Prime) :
    |log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)| ≤ 2 / (p : ℝ) ^ 2 := by
  exact AnalyticNumberTheory.Mertens.abs_log_primeFactor_add_le hp

theorem primeProduct_asymptotic_order :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ x : ℕ, 2 ≤ x →
      c₁ / log x ≤ primeProduct x ∧ primeProduct x ≤ c₂ / log x := by
  obtain ⟨B₁, C₁, hM⟩ := mertens_second_theorem
  have hlog2 : 0 < log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hC1 : 0 ≤ C₁ := by
    have hb := hM 2 (by norm_num)
    have hnonneg : 0 ≤ C₁ / log 2 := le_trans (abs_nonneg _) hb
    simpa using (le_div_iff₀ hlog2).mp hnonneg

  have hsum2 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num : (1 : ℕ) < 2)
  have hbound : ∃ T : ℝ, 0 ≤ T ∧
      ∀ s : Finset ℕ, s.sum (fun p => 2 / (p : ℝ) ^ 2) ≤ T := by
    refine ⟨2 * ∑' n : ℕ, (1 / (n : ℝ) ^ 2 : ℝ), ?_, ?_⟩
    · exact mul_nonneg (by norm_num) (tsum_nonneg (fun n => by positivity))
    · intro s
      calc
        s.sum (fun p => 2 / (p : ℝ) ^ 2) = 2 * s.sum (fun p => 1 / (p : ℝ) ^ 2) := by
          rw [Finset.mul_sum]
          congr 1
          ext p
          ring
        _ ≤ 2 * (∑' n : ℕ, (1 / (n : ℝ) ^ 2 : ℝ)) := by
          exact mul_le_mul_of_nonneg_left
            (Summable.sum_le_tsum s (fun n _hn => by positivity) hsum2) (by norm_num)
  obtain ⟨T, hT0, hbound⟩ := hbound

  have hlocal : ∀ p : ℕ, p.Prime →
      |log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)| ≤ 2 / (p : ℝ) ^ 2 :=
    by
    intro p hp
    exact wu101_log_one_sub_prime_bound hp
  refine ⟨exp (-B₁ - T - C₁ / log 2), exp (-B₁ + T + C₁ / log 2), ?_, ?_⟩
  · exact Real.exp_pos _
  · intro x hx
    have hx1 : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
    have hlogxpos : 0 < log x := Real.log_pos hx1
    have hprod_pos : 0 < primeProduct x := by
      unfold primeProduct
      exact Finset.prod_pos (fun p hp => by
        have hp' : p.Prime := (mem_filter.mp hp).2
        have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp'.one_lt
        exact sub_pos.mpr ((div_lt_one₀ (lt_trans zero_lt_one hp1)).mpr hp1))

    have hlogprod : log (primeProduct x) =
        ((range (x + 1)).filter Nat.Prime).sum (fun p => log (1 - 1 / (p : ℝ))) := by
      unfold primeProduct
      rw [Real.log_prod]
      intro p hp
      have hp' : p.Prime := (mem_filter.mp hp).2
      have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp'.one_lt
      exact ne_of_gt (sub_pos.mpr
        ((div_lt_one₀ (lt_trans zero_lt_one hp1)).mpr hp1))

    let E : ℝ := ((range (x + 1)).filter Nat.Prime).sum
      (fun p => -log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ))
    have hneglog : -log (primeProduct x) = primeReciprocalSum x + E := by
      unfold E primeReciprocalSum
      rw [hlogprod]
      rw [← Finset.sum_neg_distrib]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      ring
    have hEabs : |E| ≤ T := by
      unfold E
      calc
        |((range (x + 1)).filter Nat.Prime).sum
            (fun p => -log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ))|
            ≤ ((range (x + 1)).filter Nat.Prime).sum
              (fun p => |(-log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ))|) :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ((range (x + 1)).filter Nat.Prime).sum (fun p => 2 / (p : ℝ) ^ 2) := by
            apply Finset.sum_le_sum
            intro p hp
            have hp' : p.Prime := (mem_filter.mp hp).2
            have h := hlocal p hp'
            rw [← abs_neg] at h
            rwa [show (-(log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))) =
                -log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ) by ring] at h
        _ ≤ T := hbound _

    let δ : ℝ := primeReciprocalSum x - (log (log x) + B₁)
    have hδ_le : |δ| ≤ C₁ / log x := by
      simpa [δ] using (hM x hx)
    have hδ_le2 : |δ| ≤ C₁ / log 2 := by
      have hlelog : log 2 ≤ log x :=
        (Real.log_le_log_iff (by norm_num : (0 : ℝ) < 2)
          (by exact_mod_cast (by omega : 0 < x))).2 (by exact_mod_cast hx)
      exact le_trans hδ_le (div_le_div_of_nonneg_left hC1 hlog2 hlelog)

    have hlogP : log (primeProduct x) = -(log (log x) + B₁ + δ + E) := by
      have h1 : -log (primeProduct x) = log (log x) + B₁ + δ + E := by
        rw [hneglog]
        unfold δ
        ring
      linarith only [h1]
    have hP' : primeProduct x = exp (-B₁ - δ - E) / log x := by
      rw [← Real.exp_log hprod_pos]
      have hsplit : -(log (log x) + B₁ + δ + E) = -log (log x) + (-B₁ - δ - E) := by ring
      rw [hlogP, hsplit, Real.exp_add, Real.exp_neg, Real.exp_log (by positivity : 0 < log x)]
      rw [div_eq_mul_inv]
      ring

    have hlower : -B₁ - T - C₁ / log 2 ≤ -B₁ - δ - E := by
      have hδ : δ ≤ |δ| := le_abs_self _
      have hE : E ≤ |E| := le_abs_self _
      linarith only [hδ, hE, hδ_le2, hEabs]
    have hupper : -B₁ - δ - E ≤ -B₁ + T + C₁ / log 2 := by
      have hδ' : -δ ≤ |δ| := neg_le_abs δ
      have hE' : -E ≤ |E| := neg_le_abs E
      linarith only [hδ', hE', hδ_le2, hEabs]
    have hP_low : exp (-B₁ - T - C₁ / log 2) ≤ exp (-B₁ - δ - E) :=
      Real.exp_le_exp.mpr hlower
    have hP_up : exp (-B₁ - δ - E) ≤ exp (-B₁ + T + C₁ / log 2) :=
      Real.exp_le_exp.mpr hupper
    rw [hP']
    constructor
    · exact div_le_div_of_nonneg_right hP_low (le_of_lt hlogxpos)
    · exact div_le_div_of_nonneg_right hP_up (le_of_lt hlogxpos)

noncomputable def goldbachSieveProduct (N z : ℕ) : ℝ :=
  ((range z).filter (fun p => Nat.Prime p ∧ ¬ p ∣ N)).prod
    (fun p => 1 - 1 / ((p : ℝ) - 1))

theorem sieveProduct_identity (N z : ℕ) (hz : 2 ≤ z) (hN : Even N) :
    goldbachSieveProduct N z =
      primeProduct (z - 1) * SingularSeries.singularSeriesTruncated N (z - 1) := by
  have hz1 : 1 ≤ z := by omega
  have h2dvd : 2 ∣ N := by
    rcases hN with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hk]
    ring
  have hrangeP : (range (z - 1 + 1)).filter Nat.Prime = (range z).filter Nat.Prime := by
    rw [Nat.sub_add_cancel hz1]
  unfold goldbachSieveProduct primeProduct SingularSeries.singularSeriesTruncated
  rw [hrangeP]

  rw [← Finset.prod_mul_distrib]

  have hpart : ((range z).filter Nat.Prime) =
      ((range z).filter (fun p => Nat.Prime p ∧ ¬ p ∣ N)) ∪
      ((range z).filter (fun p => Nat.Prime p ∧ p ∣ N)) := by
    ext p
    simp only [mem_filter, mem_union, mem_range]
    by_cases hp : p ∣ N <;> simp [hp]
  have hdisj : Disjoint ((range z).filter (fun p => Nat.Prime p ∧ ¬ p ∣ N))
      ((range z).filter (fun p => Nat.Prime p ∧ p ∣ N)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [mem_filter] at hp1 hp2
    exact hp1.2.2 hp2.2.2
  rw [hpart, Finset.prod_union hdisj]

  have hF_pnd : ∀ p ∈ (range z).filter (fun p => Nat.Prime p ∧ ¬ p ∣ N),
      1 - 1 / ((p : ℝ) - 1) =
        (1 - 1 / (p : ℝ)) * SingularSeries.localFactor p N := by
    intro p hp
    have hp' : p.Prime := (mem_filter.mp hp).2.1
    have hpnd : ¬ p ∣ N := (mem_filter.mp hp).2.2
    have hpne2 : p ≠ 2 := by
      intro hp2
      exact hpnd (by simpa [hp2] using h2dvd)
    unfold SingularSeries.localFactor
    rw [ite_eq_right hpne2, ite_eq_right hpnd]
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp'.ne_zero
    have hpm1 : (p : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
      have : 0 < (p : ℝ) - 1 := by linarith
      exact ne_of_gt this
    field_simp [hp0, hpm1]
    ring

  have hF_pd : ∀ p ∈ (range z).filter (fun p => Nat.Prime p ∧ p ∣ N),
      (1 - 1 / (p : ℝ)) * SingularSeries.localFactor p N = 1 := by
    intro p hp
    have hp' : p.Prime := (mem_filter.mp hp).2.1
    have hpd : p ∣ N := (mem_filter.mp hp).2.2
    unfold SingularSeries.localFactor
    by_cases hp2 : p = 2
    · subst hp2
      rw [ite_eq_left rfl, ite_eq_left h2dvd]
      norm_num
    · rw [ite_eq_right hp2, ite_eq_left hpd]
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp'.ne_zero
      have hpm1 : (p : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
        have : 0 < (p : ℝ) - 1 := by linarith
        exact ne_of_gt this
      field_simp [hp0, hpm1]

  have hLHS : ((range z).filter (fun p => Nat.Prime p ∧ ¬ p ∣ N)).prod
        (fun p => 1 - 1 / ((p : ℝ) - 1)) =
      ((range z).filter (fun p => Nat.Prime p ∧ ¬ p ∣ N)).prod
        (fun p => (1 - 1 / (p : ℝ)) * SingularSeries.localFactor p N) :=
    Finset.prod_congr rfl hF_pnd
  have hRHS : ((range z).filter (fun p => Nat.Prime p ∧ p ∣ N)).prod
        (fun p => (1 - 1 / (p : ℝ)) * SingularSeries.localFactor p N) = 1 :=
    Finset.prod_eq_one hF_pd
  rw [hLHS, hRHS, mul_one]

theorem prime_inv_sq_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : ℕ, ((range (y + 1)).filter Nat.Prime).sum
      (fun p => 1 / (p : ℝ) ^ 2) ≤ K := by
  have hsum2 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num : (1 : ℕ) < 2)
  refine ⟨∑' n : ℕ, (1 / (n : ℝ) ^ 2 : ℝ), tsum_nonneg (fun n => by positivity), ?_⟩
  intro y
  exact Summable.sum_le_tsum ((range (y + 1)).filter Nat.Prime) (fun n _hn => by positivity) hsum2

theorem prime_inv_pminus1_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℕ, 3 ≤ y →
      ((range (y + 1)).filter Nat.Prime).sum
        (fun p => 1 / ((p : ℝ) - 1)) ≤ log (log y) + C := by
  obtain ⟨B₁, C₁, hM⟩ := mertens_second_theorem
  obtain ⟨K, hK0, hK⟩ := prime_inv_sq_bound
  have hlog2 : 0 < log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hC1 : 0 ≤ C₁ := by
    have hb := hM 2 (by norm_num)
    have hnonneg : 0 ≤ C₁ / log 2 := le_trans (abs_nonneg _) hb
    simpa using (le_div_iff₀ hlog2).mp hnonneg
  refine ⟨max (B₁ + C₁ / log 2 + 4 * K) 0, le_max_right _ _, ?_⟩
  intro y hy
  have hlogy : 0 < log y := Real.log_pos (by exact_mod_cast (by omega : 1 < y))

  have hS : primeReciprocalSum y ≤ log (log y) + B₁ + C₁ / log 2 := by
    have hMz := hM y (by omega : 2 ≤ y)
    have h1 : primeReciprocalSum y ≤ log (log y) + B₁ + C₁ / log y := by
      have h := (abs_le.mp hMz).2
      linarith
    have h2 : C₁ / log y ≤ C₁ / log 2 := by
      have hlelog : log 2 ≤ log y :=
        (Real.log_le_log_iff (by norm_num : (0 : ℝ) < 2)
          (by exact_mod_cast (by omega : 0 < y))).2 (by exact_mod_cast (by omega : 2 ≤ y))
      exact div_le_div_of_nonneg_left hC1 hlog2 hlelog
    nlinarith

  have hsum : ((range (y + 1)).filter Nat.Prime).sum
      (fun p => 1 / ((p : ℝ) - 1)) ≤ primeReciprocalSum y + 4 * K := by
    calc
      ((range (y + 1)).filter Nat.Prime).sum (fun p => 1 / ((p : ℝ) - 1))
          ≤ ((range (y + 1)).filter Nat.Prime).sum
              (fun p => 1 / (p : ℝ) + 1 / ((p : ℝ) - 1) ^ 2) := by
            apply Finset.sum_le_sum
            intro p hp
            have hp' : p.Prime := (mem_filter.mp hp).2
            have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp'.ne_zero
            have hpm1 : (p : ℝ) - 1 ≠ 0 := by
              have : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
              have : 0 < (p : ℝ) - 1 := by linarith
              exact ne_of_gt this
            have hpos1 : 0 < (p : ℝ) - 1 := by
              have : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
              linarith
            have hpos2 : 0 < (p : ℝ) := by exact_mod_cast hp'.pos
            have hstep : 1 / ((p : ℝ) - 1) - 1 / ((p : ℝ) - 1) ^ 2 =
                ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2 := by
              field_simp [hpm1]
              ring
            have hle' : ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2 ≤ 1 / (p : ℝ) := by
              rw [div_le_div_iff₀ (sq_pos_of_pos hpos1) hpos2]
              nlinarith
            have hsub : 1 / ((p : ℝ) - 1) - 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / (p : ℝ) := by
              rwa [hstep]
            nlinarith
      _ = ((range (y + 1)).filter Nat.Prime).sum (fun p => 1 / (p : ℝ)) +
          ((range (y + 1)).filter Nat.Prime).sum
            (fun p => 1 / ((p : ℝ) - 1) ^ 2) := by
            rw [Finset.sum_add_distrib]
      _ ≤ primeReciprocalSum y + 4 * K := by
          have h1 : ((range (y + 1)).filter Nat.Prime).sum (fun p => 1 / (p : ℝ)) ≤
              primeReciprocalSum y := by
            unfold primeReciprocalSum
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (by intro p hp; simp only [mem_filter, mem_range] at hp ⊢; exact ⟨by omega, hp.2⟩)
              (fun p _hp _hnot => by positivity)
          have h2 : ((range (y + 1)).filter Nat.Prime).sum
              (fun p => 1 / ((p : ℝ) - 1) ^ 2) ≤ 4 * K := by
            calc
              ((range (y + 1)).filter Nat.Prime).sum (fun p => 1 / ((p : ℝ) - 1) ^ 2)
                  ≤ ((range (y + 1)).filter Nat.Prime).sum (fun p => 4 / (p : ℝ) ^ 2) := by
                    apply Finset.sum_le_sum
                    intro p hp
                    have hp' : p.Prime := (mem_filter.mp hp).2
                    have hpos1 : 0 < (p : ℝ) - 1 := by
                      have : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
                      linarith
                    have hpos2 : 0 < (p : ℝ) := by exact_mod_cast hp'.pos
                    rw [div_le_div_iff₀ (sq_pos_of_pos hpos1) (sq_pos_of_pos hpos2)]
                    have hp2' : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
                    nlinarith
              _ = 4 * ((range (y + 1)).filter Nat.Prime).sum (fun p => 1 / (p : ℝ) ^ 2) := by
                    rw [Finset.mul_sum]
                    congr 1
                    ext p
                    ring
              _ ≤ 4 * K := mul_le_mul_of_nonneg_left (hK y) (by norm_num)
          nlinarith

  have hle : ((range (y + 1)).filter Nat.Prime).sum
      (fun p => 1 / ((p : ℝ) - 1)) ≤ log (log y) + (B₁ + C₁ / log 2 + 4 * K) := by
    nlinarith [hS, hsum]
  have hmax : B₁ + C₁ / log 2 + 4 * K ≤ max (B₁ + C₁ / log 2 + 4 * K) 0 :=
    le_max_left _ _
  linarith

theorem sieve_product_asymptotic :
    ∃ C : ℝ,
      ∀ N z : ℕ, 3 ≤ z → Even N → 4 ≤ N →
        |goldbachSieveProduct N z -
          SingularSeries.singularSeriesTruncated N (z - 1) *
            exp (-eulerMascheroniConstant) / log ((z - 1 : ℕ) : ℝ)| ≤
          C * SingularSeries.singularSeriesTruncated N (z - 1) /
            (log ((z - 1 : ℕ) : ℝ)) ^ 2 := by
  obtain ⟨C, hC⟩ := mertens_product_formula
  refine ⟨C, ?_⟩
  intro N z hz hN _hN4
  have hz2 : 2 ≤ z - 1 := by omega
  have hz1 : 1 ≤ z - 1 := by omega
  have hP := hC (z - 1) hz2
  have hSpos : 0 < SingularSeries.singularSeriesTruncated N (z - 1) :=
    SingularSeries.singularSeriesTruncated_pos N (z - 1) hz1
  rw [sieveProduct_identity N z (by omega) hN]
  have hmul := mul_le_mul_of_nonneg_right hP (le_of_lt hSpos)
  calc
    |primeProduct (z - 1) * SingularSeries.singularSeriesTruncated N (z - 1) -
        SingularSeries.singularSeriesTruncated N (z - 1) *
          exp (-eulerMascheroniConstant) / log ((z - 1 : ℕ) : ℝ)| =
        |primeProduct (z - 1) - exp (-eulerMascheroniConstant) /
          log ((z - 1 : ℕ) : ℝ)| *
          SingularSeries.singularSeriesTruncated N (z - 1) := by
            rw [show primeProduct (z - 1) *
                SingularSeries.singularSeriesTruncated N (z - 1) -
              SingularSeries.singularSeriesTruncated N (z - 1) *
                exp (-eulerMascheroniConstant) / log ((z - 1 : ℕ) : ℝ) =
              (primeProduct (z - 1) - exp (-eulerMascheroniConstant) /
                log ((z - 1 : ℕ) : ℝ)) *
                SingularSeries.singularSeriesTruncated N (z - 1) by ring,
              abs_mul, abs_of_pos hSpos]
    _ ≤ C / (log ((z - 1 : ℕ) : ℝ)) ^ 2 *
          SingularSeries.singularSeriesTruncated N (z - 1) := hmul
    _ = C * SingularSeries.singularSeriesTruncated N (z - 1) /
          (log ((z - 1 : ℕ) : ℝ)) ^ 2 := by ring

def primeCount (x : ℕ) : ℕ :=
  ((range (x + 1)).filter Nat.Prime).card

private lemma wu101_goldbach_local_factor_pos {p : ℕ} (hp2 : 2 < p) :
    0 < 1 - 1 / ((p : ℝ) - 1) := by
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
  have hrec : 1 / ((p : ℝ) - 1) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

private lemma wu101_log_goldbach_inverse_factor_le {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    log (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤
      1 / (p : ℝ) + 12 / (p : ℝ) ^ 2 := by
  have hp3 : 3 ≤ p := by omega
  have hpm1 : 0 < (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    linarith
  have ht : 0 < 1 / ((p : ℝ) - 1) := div_pos one_pos hpm1
  have htle : 1 / ((p : ℝ) - 1) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have : (2 : ℝ) ≤ (p : ℝ) - 1 := by
      have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
      linarith
    linarith
  have hlocal := wu101_log_one_sub_bound ht htle
  have hlog :
      log (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤
        1 / ((p : ℝ) - 1) + 2 * (1 / ((p : ℝ) - 1)) ^ 2 := by
    rw [Real.log_inv]
    have := (abs_le.mp hlocal).1
    nlinarith
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpm1ne : (p : ℝ) - 1 ≠ 0 := ne_of_gt hpm1
  have hmain :
      1 / ((p : ℝ) - 1) + 2 * (1 / ((p : ℝ) - 1)) ^ 2 ≤
        1 / (p : ℝ) + 12 / (p : ℝ) ^ 2 := by
    have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    field_simp [hp0, hpm1ne]
    nlinarith [sq_nonneg ((p : ℝ) - 3)]
  exact hlog.trans hmain

theorem exists_log_goldbach_inverse_interval_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k n : ℕ, 2 ≤ k → k ≤ n →
      ∀ s : Finset ℕ,
        (∀ p ∈ s, p.Prime ∧ k < p ∧ p ≤ n) →
        log (∏ p ∈ s, (1 - 1 / ((p : ℝ) - 1))⁻¹) ≤
          log (log n / log k) + (2 * C + 24) / log k := by
  obtain ⟨B, C, hM⟩ := mertens_second_theorem
  have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
  have hC : 0 ≤ C := by
    have h := hM 2 (by norm_num)
    have : 0 ≤ C / log 2 := le_trans (abs_nonneg _) h
    simpa using (le_div_iff₀ hlog2).mp this
  refine ⟨C, hC, ?_⟩
  intro k n hk hkn s hs
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hlogk : 0 < log k := Real.log_pos hk1
  have hn2 : 2 ≤ n := le_trans hk hkn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlogn : 0 < log n := Real.log_pos hn1
  let T := (Finset.Ioo k (n + 1)).filter Nat.Prime
  have hsub : s ⊆ T := by
    intro p hp
    rcases hs p hp with ⟨hpp, hkp, hpn⟩
    simp only [T, Finset.mem_filter, Finset.mem_Ioo]
    exact ⟨⟨hkp, by omega⟩, hpp⟩
  have hlogprod :
      log (∏ p ∈ s, (1 - 1 / ((p : ℝ) - 1))⁻¹) =
        ∑ p ∈ s, log (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
    apply Real.log_prod
    intro p hp
    exact (inv_pos.mpr (wu101_goldbach_local_factor_pos
      (lt_of_le_of_lt hk (hs p hp).2.1))).ne'
  have hlocal :
      (∑ p ∈ s, log (1 - 1 / ((p : ℝ) - 1))⁻¹) ≤
        (∑ p ∈ s, (1 / (p : ℝ) + 12 / (p : ℝ) ^ 2)) := by
    apply Finset.sum_le_sum
    intro p hp
    exact wu101_log_goldbach_inverse_factor_le (hs p hp).1
      (lt_of_le_of_lt hk (hs p hp).2.1)
  have hrecip :
      (∑ p ∈ s, 1 / (p : ℝ)) ≤
        primeReciprocalSum n - primeReciprocalSum k := by
    have hT :
        (∑ p ∈ T, 1 / (p : ℝ)) =
          primeReciprocalSum n - primeReciprocalSum k := by
      let Pn := (Finset.range (n + 1)).filter Nat.Prime
      let Pk := (Finset.range (k + 1)).filter Nat.Prime
      have hPk : Pk ⊆ Pn := by
        intro p hp
        simp only [Pk, Pn, Finset.mem_filter, Finset.mem_range] at hp ⊢
        exact ⟨by omega, hp.2⟩
      have hTdiff : T = Pn \ Pk := by
        ext p
        simp only [T, Pn, Pk, Finset.mem_filter, Finset.mem_Ioo,
          Finset.mem_sdiff, Finset.mem_range]
        constructor
        · rintro ⟨⟨hkp, hpn⟩, hp⟩
          exact ⟨⟨hpn, hp⟩, by
            intro hpk
            omega⟩
        · rintro ⟨⟨hpn, hp⟩, hnot⟩
          refine ⟨⟨?_, hpn⟩, hp⟩
          by_contra hkp
          apply hnot
          exact ⟨Nat.lt_succ_iff.mpr (le_of_not_gt hkp), hp⟩
      rw [hTdiff, Finset.sum_sdiff_eq_sub hPk]
      rfl
    calc
      (∑ p ∈ s, 1 / (p : ℝ)) ≤ ∑ p ∈ T, 1 / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun p _ _ => div_nonneg zero_le_one (by positivity))
      _ = primeReciprocalSum n - primeReciprocalSum k := hT
  have hMrecip :
      primeReciprocalSum n - primeReciprocalSum k ≤
        log (log n / log k) + 2 * C / log k := by
    have hMn := hM n hn2
    have hMk := hM k hk
    have hupper :
        primeReciprocalSum n ≤ log (log n) + B + C / log n := by
      linarith [(abs_le.mp hMn).2]
    have hlower :
        log (log k) + B - C / log k ≤ primeReciprocalSum k := by
      linarith [(abs_le.mp hMk).1]
    have hCdiv : C / log n ≤ C / log k := by
      apply div_le_div_of_nonneg_left hC hlogk
      exact Real.log_le_log (by positivity) (by exact_mod_cast hkn)
    have hlogs :
        log (log n) - log (log k) = log (log n / log k) := by
      rw [← Real.log_div hlogn.ne' hlogk.ne']
    calc
      primeReciprocalSum n - primeReciprocalSum k ≤
          (log (log n) - log (log k)) + C / log n + C / log k := by
        linarith
      _ ≤ log (log n / log k) + 2 * C / log k := by
        rw [hlogs]
        have htwo : 2 * C / log k = C / log k + C / log k := by ring
        rw [htwo]
        linarith
  have hsq :
      (∑ p ∈ s, 1 / (p : ℝ) ^ 2) ≤ 2 / (k : ℝ) := by
    calc
      (∑ p ∈ s, 1 / (p : ℝ) ^ 2) ≤
          ∑ p ∈ Finset.Ioo k (n + 1), 1 / (p : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun p hp => (Finset.mem_filter.mp (hsub hp)).1)
          (fun p _ _ => by positivity)
      _ ≤ 2 / ((k : ℝ) + 1) := by
        simpa only [one_div] using (sum_Ioo_inv_sq_le (α := ℝ) k (n + 1))
      _ ≤ 2 / (k : ℝ) := by
        apply div_le_div_of_nonneg_left (by norm_num)
        positivity
        linarith
  have hloginv : 1 / (k : ℝ) ≤ 1 / log k := by
    apply one_div_le_one_div_of_le hlogk
    have := Real.log_le_sub_one_of_pos (by exact_mod_cast (Nat.zero_lt_of_lt hk) :
      0 < (k : ℝ))
    linarith
  calc
    log (∏ p ∈ s, (1 - 1 / ((p : ℝ) - 1))⁻¹) =
        ∑ p ∈ s, log (1 - 1 / ((p : ℝ) - 1))⁻¹ := hlogprod
    _ ≤ ∑ p ∈ s, (1 / (p : ℝ) + 12 / (p : ℝ) ^ 2) := hlocal
    _ = (∑ p ∈ s, 1 / (p : ℝ)) + 12 * (∑ p ∈ s, 1 / (p : ℝ) ^ 2) := by
      rw [Finset.sum_add_distrib]
      congr 1
      symm
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      ring
    _ ≤ (primeReciprocalSum n - primeReciprocalSum k) +
        12 * (2 / (k : ℝ)) := by
      exact add_le_add (hrecip) (mul_le_mul_of_nonneg_left hsq (by norm_num))
    _ ≤ log (log n / log k) + (2 * C + 24) / log k := by
      have h24 : 24 / (k : ℝ) ≤ 24 / log k := by
        calc
          24 / (k : ℝ) = 24 * (1 / (k : ℝ)) := by ring
          _ ≤ 24 * (1 / log k) :=
            mul_le_mul_of_nonneg_left hloginv (by norm_num)
          _ = 24 / log k := by ring
      have htwentyfour : 12 * (2 / (k : ℝ)) = 24 / (k : ℝ) := by ring
      calc
        (primeReciprocalSum n - primeReciprocalSum k) + 12 * (2 / (k : ℝ)) ≤
            log (log n / log k) + 2 * C / log k + 24 / log k := by
              rw [htwentyfour]
              linarith
        _ = log (log n / log k) + (2 * C + 24) / log k := by ring

theorem exists_goldbach_inverse_interval_bound :
    ∃ K : ℝ, 1 < K ∧ ∀ s : Finset ℕ,
      (∀ p ∈ s, p.Prime ∧ 2 < p) →
      ∀ z₁ z₂ : ℝ, 2 ≤ z₁ → z₁ ≤ z₂ →
        (∀ p ∈ s, z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂) →
        (∏ p ∈ s, (1 - 1 / ((p : ℝ) - 1))⁻¹) ≤
          log z₂ / log z₁ * (1 + K / log z₁) := by
  obtain ⟨C, hC, hinterval⟩ := exists_log_goldbach_inverse_interval_bound
  let A : ℝ := 2 * C + 24
  let D : ℝ := 2 * A + 2 * log 2
  let K : ℝ := D * exp (D / log 2) + 2
  have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
  have hA : 0 ≤ A := by dsimp [A]; linarith only [hC]
  have hD : 0 < D := by dsimp [D]; positivity
  have hK : 1 < K := by
    have : 0 < D * exp (D / log 2) := mul_pos hD (Real.exp_pos _)
    dsimp [K]
    linarith only [this]
  refine ⟨K, hK, ?_⟩
  intro s hs z₁ z₂ hz₁ hz₁₂ hsinterval
  have hz₁pos : 0 < z₁ := by linarith only [hz₁]
  have hz₂pos : 0 < z₂ := hz₁pos.trans_le hz₁₂
  have hlogz₁ : 0 < log z₁ := Real.log_pos (by linarith only [hz₁])
  have hlogz₁₂ : log z₁ ≤ log z₂ := Real.log_le_log hz₁pos hz₁₂
  have hlogz₂ : 0 < log z₂ := hlogz₁.trans_le hlogz₁₂
  have hratio_pos : 0 < log z₂ / log z₁ := div_pos hlogz₂ hlogz₁



  let k : ℕ := max 2 (Nat.ceil z₁ - 1)
  let n : ℕ := max k (Nat.floor z₂)
  have hk2 : 2 ≤ k := le_max_left _ _
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hceil1 : 1 ≤ Nat.ceil z₁ := by
    have := Nat.le_ceil z₁
    by_contra h
    have : Nat.ceil z₁ = 0 := by omega
    simp only [this, Nat.cast_zero] at *
    linarith
  have hpredcast : ((Nat.ceil z₁ - 1 : ℕ) : ℝ) = (Nat.ceil z₁ : ℝ) - 1 := by
    rw [Nat.cast_sub hceil1, Nat.cast_one]
  have hklez₁ : (k : ℝ) ≤ z₁ := by
    dsimp [k]
    rw [Nat.cast_max, max_le_iff, hpredcast]
    exact ⟨hz₁, by linarith only [Nat.ceil_lt_add_one hz₁pos.le]⟩
  have hz₁lek : z₁ ≤ (k : ℝ) + 1 := by
    have hpred : (Nat.ceil z₁ : ℝ) - 1 ≤ (k : ℝ) := by
      rw [← hpredcast]
      exact_mod_cast (le_max_right 2 (Nat.ceil z₁ - 1))
    linarith [Nat.le_ceil z₁]
  have hkhalf : z₁ / 2 ≤ (k : ℝ) := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    linarith only [this, hz₁lek]
  have hnlez₂ : (n : ℝ) ≤ z₂ := by
    dsimp [n]
    rw [Nat.cast_max, max_le_iff]
    exact ⟨hklez₁.trans hz₁₂, Nat.floor_le hz₂pos.le⟩
  have hkn : k ≤ n := le_max_left _ _
  have hlogk : 0 < log (k : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  have hlogn : 0 < log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hbound := hinterval k n hk2 hkn s (by
    intro p hp
    refine ⟨(hs p hp).1, ?_, ?_⟩
    · have hceil : Nat.ceil z₁ ≤ p := Nat.ceil_le.mpr (hsinterval p hp).1
      have hp2 := (hs p hp).2
      dsimp [k]
      omega
    · exact (Nat.le_floor (hsinterval p hp).2.le).trans (le_max_right _ _))


  have hlogk_half : log z₁ / 2 ≤ log (k : ℝ) := by
    have hk2r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hz₁sq : z₁ ≤ (k : ℝ) ^ 2 := by nlinarith only [hk2r, hz₁lek]
    have h := Real.log_le_log hz₁pos hz₁sq
    rw [Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h]
  have hlogk_lower : log z₁ - log 2 ≤ log (k : ℝ) := by
    calc
      log z₁ - log 2 = log (z₁ / 2) :=
        (Real.log_div hz₁pos.ne' (by norm_num)).symm
      _ ≤ log (k : ℝ) := Real.log_le_log (by positivity) hkhalf
  have hAdiv : A / log (k : ℝ) ≤ 2 * A / log z₁ := by
    apply (div_le_div_iff₀ hlogk hlogz₁).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hlogk_half hA]
  have hlogratio : log (log z₁ / log (k : ℝ)) ≤ 2 * log 2 / log z₁ := by
    calc
      log (log z₁ / log (k : ℝ)) ≤ log z₁ / log (k : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hlogz₁ hlogk)
      _ = (log z₁ - log (k : ℝ)) / log (k : ℝ) := by field_simp
      _ ≤ log 2 / log (k : ℝ) :=
        div_le_div_of_nonneg_right (by linarith only [hlogk_lower]) hlogk.le
      _ ≤ 2 * log 2 / log z₁ := by
        apply (div_le_div_iff₀ hlogk hlogz₁).mpr
        nlinarith only [mul_le_mul_of_nonneg_left hlogk_half hlog2.le]
  have hinner : log (log (n : ℝ) / log (k : ℝ)) ≤
      log (log z₂ / log (k : ℝ)) :=
    Real.log_le_log (div_pos hlogn hlogk)
      (div_le_div_of_nonneg_right
        (Real.log_le_log (by positivity) hnlez₂) hlogk.le)
  have hsplit : log (log z₂ / log (k : ℝ)) =
      log (log z₂ / log z₁) + log (log z₁ / log (k : ℝ)) := by
    rw [Real.log_div hlogz₂.ne' hlogk.ne',
      Real.log_div hlogz₂.ne' hlogz₁.ne', Real.log_div hlogz₁.ne' hlogk.ne']
    ring
  have hlogprod : log (∏ p ∈ s, (1 - 1 / ((p : ℝ) - 1))⁻¹) ≤
      log (log z₂ / log z₁) + D / log z₁ := by
    calc
      log (∏ p ∈ s, (1 - 1 / ((p : ℝ) - 1))⁻¹) ≤
          log (log (n : ℝ) / log (k : ℝ)) + A / log (k : ℝ) := hbound
      _ ≤ log (log z₂ / log (k : ℝ)) + 2 * A / log z₁ := by
        exact add_le_add hinner hAdiv
      _ ≤ log (log z₂ / log z₁) +
          (2 * log 2 / log z₁ + 2 * A / log z₁) := by
        rw [hsplit]
        linarith only [hlogratio]
      _ = log (log z₂ / log z₁) + D / log z₁ := by dsimp [D]; ring


  have hx : 0 ≤ D / log z₁ := by positivity
  have hxupper : D / log z₁ ≤ D / log 2 :=
    div_le_div_of_nonneg_left hD.le hlog2
      (Real.log_le_log (by norm_num) hz₁)
  have hexp : exp (D / log z₁) ≤ 1 + K / log z₁ := by
    have htangent := mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp (-(D / log z₁))) (Real.exp_pos (D / log z₁)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at htangent
    have hmul := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxupper) hx
    calc
      exp (D / log z₁) ≤ 1 + (D / log z₁) * exp (D / log 2) := by
        nlinarith only [htangent, hmul]
      _ ≤ 1 + K / log z₁ := by
        have hKdiv : K / log z₁ =
            (D / log z₁) * exp (D / log 2) + 2 / log z₁ := by
          dsimp only [K]
          ring
        rw [hKdiv]
        have hslack : 0 ≤ (2 : ℝ) / log z₁ := by positivity
        linarith only [hslack]
  have hprodpos : 0 < ∏ p ∈ s, (1 - 1 / ((p : ℝ) - 1))⁻¹ :=
    Finset.prod_pos (fun p hp => inv_pos.mpr (wu101_goldbach_local_factor_pos (hs p hp).2))
  have hprodexp := Real.exp_le_exp.mpr hlogprod
  rw [Real.exp_log hprodpos, Real.exp_add, Real.exp_log hratio_pos] at hprodexp
  exact hprodexp.trans (mul_le_mul_of_nonneg_left hexp hratio_pos.le)

end MathlibNt.SieveTheory.MertensTheorem

end

section

-- Source: MathlibNt.SieveTheory.Liu.Weights.LiuWeightPaperQ

open scoped BigOperators

namespace MathlibNt.SieveTheory.LiuWeight

open Finset

def paperQStylePrimes (N w : ℕ) : Finset ℕ :=
  (range (w + 1)).filter (fun r => r.Prime ∧ ¬r ∣ N)

def paperQStyleModulus (N w : ℕ) : ℕ :=
  (paperQStylePrimes N w).prod id

theorem primeFactors_prod_eq_self_paperQ {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) : (S.prod id).primeFactors = S := by
  induction S using Finset.induction_on with
  | empty => simp [Nat.primeFactors_one]
  | insert p S hp ih =>
      rw [Finset.prod_insert hp]
      show (p * S.prod id).primeFactors = insert p S
      have hp' := hS p (Finset.mem_insert_self _ _)
      have h0p : p ≠ 0 := hp'.ne_zero
      have h0s : S.prod id ≠ 0 := ne_of_gt <| Finset.prod_pos fun q hq =>
        Nat.Prime.pos (hS q (Finset.mem_insert_of_mem hq))
      rw [Nat.primeFactors_mul h0p h0s, Nat.Prime.primeFactors hp',
        ih fun q hq => hS q (Finset.mem_insert_of_mem hq)]
      rfl

theorem paperQStyleModulus_ne_zero (N w : ℕ) :
    paperQStyleModulus N w ≠ 0 := by
  unfold paperQStyleModulus paperQStylePrimes
  exact ne_of_gt (Finset.prod_pos (by
    intro r hr
    exact (Finset.mem_filter.mp hr).2.1.pos))

theorem paperQStyleModulus_primeFactors (N w : ℕ) :
    (paperQStyleModulus N w).primeFactors = paperQStylePrimes N w := by
  unfold paperQStyleModulus
  exact primeFactors_prod_eq_self_paperQ (by
    intro p hp
    exact (Finset.mem_filter.mp hp).2.1)

theorem prime_dvd_paperQStyleModulus {N w r : ℕ} (hr : r.Prime) :
    r ∣ paperQStyleModulus N w ↔ r ≤ w ∧ ¬r ∣ N := by
  constructor
  · intro hrd
    have hmem : r ∈ (paperQStyleModulus N w).primeFactors :=
      (Nat.mem_primeFactors_of_ne_zero (paperQStyleModulus_ne_zero N w)).mpr
        ⟨hr, hrd⟩
    rw [paperQStyleModulus_primeFactors N w] at hmem
    rcases Finset.mem_filter.mp hmem with ⟨hrange, hcond⟩
    exact ⟨by simpa using hrange, hcond.2⟩
  · rintro ⟨hrw, hrN⟩
    have hmem : r ∈ (paperQStyleModulus N w).primeFactors := by
      rw [paperQStyleModulus_primeFactors N w]
      exact Finset.mem_filter.mpr ⟨by simpa using hrw, hr, hrN⟩
    exact (Nat.mem_primeFactors_of_ne_zero
      (paperQStyleModulus_ne_zero N w)).mp hmem |>.2

theorem paperQStyleModulus_squarefree (N w : ℕ) :
    Squarefree (paperQStyleModulus N w) := by
  unfold paperQStyleModulus
  refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ ?_
  · rintro p hp q hq hpq
    simp only [Finset.mem_coe] at hp hq
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (Finset.mem_filter.mp hp).2.1
        (Finset.mem_filter.mp hq).2.1).mpr hpq)
  · intro p hp
    exact (Finset.mem_filter.mp hp).2.1.squarefree

def PaperLiUpperModel (main : ℝ → ℝ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x → |main x| ≤ C * x / Real.log x

noncomputable def paperQSourceCutoff (N : ℕ) (ε : ℝ) : ℕ :=
  Nat.floor ((N : ℝ) ^ (1 / 4 - ε / 2 : ℝ))

noncomputable def liuPaperQPrimes (N : ℕ) (ε : ℝ) : Finset ℕ :=
  (range (paperQSourceCutoff N ε + 1)).filter fun p =>
    p.Prime ∧ ¬p ∣ N ∧
      (p : ℝ) ≤ (N : ℝ) ^ (1 / 4 - ε / 2 : ℝ)

theorem mem_liuPaperQPrimes {N p : ℕ} {ε : ℝ} :
    p ∈ liuPaperQPrimes N ε ↔
      p.Prime ∧ ¬p ∣ N ∧
        (p : ℝ) ≤ (N : ℝ) ^ (1 / 4 - ε / 2 : ℝ) := by
  have hpow : 0 ≤ (N : ℝ) ^ (1 / 4 - ε / 2 : ℝ) :=
    Real.rpow_nonneg (by positivity) _
  simp only [liuPaperQPrimes, mem_filter, mem_range]
  rw [show p < paperQSourceCutoff N ε + 1 ↔
      p ≤ paperQSourceCutoff N ε by omega]
  rw [show p ≤ paperQSourceCutoff N ε ↔
      (p : ℝ) ≤ (N : ℝ) ^ (1 / 4 - ε / 2 : ℝ) by
    exact Nat.le_floor_iff hpow]
  tauto

theorem liuPaperQPrimes_eq_paperQStylePrimes (N : ℕ) (ε : ℝ) :
    liuPaperQPrimes N ε =
      paperQStylePrimes N (paperQSourceCutoff N ε) := by
  ext p
  rw [mem_liuPaperQPrimes]
  have hpow : 0 ≤ (N : ℝ) ^ (1 / 4 - ε / 2 : ℝ) :=
    Real.rpow_nonneg (by positivity) _
  simp only [paperQStylePrimes, mem_filter, mem_range]
  rw [show p < paperQSourceCutoff N ε + 1 ↔
      p ≤ paperQSourceCutoff N ε by omega]
  rw [show p ≤ paperQSourceCutoff N ε ↔
      (p : ℝ) ≤ (N : ℝ) ^ (1 / 4 - ε / 2 : ℝ) by
    exact Nat.le_floor_iff hpow]
  tauto

noncomputable def liuPaperQModulus (N : ℕ) (ε : ℝ) : ℕ :=
  (liuPaperQPrimes N ε).prod id

theorem liuPaperQModulus_eq_paperQStyleModulus (N : ℕ) (ε : ℝ) :
    liuPaperQModulus N ε =
      paperQStyleModulus N (paperQSourceCutoff N ε) := by
  rw [liuPaperQModulus, paperQStyleModulus,
    liuPaperQPrimes_eq_paperQStylePrimes]

end MathlibNt.SieveTheory.LiuWeight

end

section

-- Source: MathlibNt.SieveTheory.Arithmetic.LiuLogarithmicIntegral

open MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory.LiuWeight

noncomputable def liuLogarithmicIntegral (κ x : ℝ) : ℝ :=
  κ + ∫ t in (2 : ℝ)..x, 1 / Real.log t

noncomputable def liuLogarithmicIntegralRemainder (κ x : ℝ) : ℝ :=
  liuLogarithmicIntegral κ x - x / Real.log x

noncomputable def liuLogarithmicIntegralUpperConstant (κ : ℝ) : ℝ :=
  |κ| + 2 / Real.log 2 + 2

lemma liuLogarithmicIntegrand_nonneg {t : ℝ} (ht : 2 ≤ t) :
    0 ≤ 1 / Real.log t := by
  exact one_div_nonneg.mpr (le_of_lt (Real.log_pos (by linarith)))

lemma liuLogarithmicIntegrand_intervalIntegrable_of_two_le
    {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => 1 / Real.log t) volume a b := by
  apply intervalIntegral.intervalIntegrable_one_div
  · intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact ne_of_gt (Real.log_pos (by linarith [ht.1]))
  · apply Real.continuousOn_log.mono
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    linarith [ht.1]

lemma liuLogarithmicIntegrand_intervalIntegrable {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t : ℝ => 1 / Real.log t) volume 2 x :=
  liuLogarithmicIntegrand_intervalIntegrable_of_two_le (le_refl 2) hx

lemma liuLogarithmicIntegral_integral_nonneg {x : ℝ} (hx : 2 ≤ x) :
    0 ≤ ∫ t in (2 : ℝ)..x, 1 / Real.log t := by
  apply intervalIntegral.integral_nonneg hx
  intro t ht
  exact liuLogarithmicIntegrand_nonneg ht.1

lemma liuLogarithmicIntegral_nonneg (κ : ℝ) (hκ : 0 ≤ κ)
    {x : ℝ} (hx : 2 ≤ x) :
    0 ≤ liuLogarithmicIntegral κ x := by
  unfold liuLogarithmicIntegral
  exact add_nonneg hκ (liuLogarithmicIntegral_integral_nonneg hx)

lemma liuLogarithmicSquaredIntegrand_intervalIntegrable
    {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t : ℝ => 1 / Real.log t ^ 2) volume 2 x := by
  apply intervalIntegral.intervalIntegrable_one_div
  · intro t ht
    rw [Set.uIcc_of_le hx] at ht
    exact pow_ne_zero 2 (ne_of_gt (Real.log_pos (by linarith [ht.1])))
  · apply (Real.continuousOn_log.mono ?_).pow 2
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    linarith [ht.1]

lemma hasDerivAt_div_log {t : ℝ} (ht : 2 ≤ t) :
    HasDerivAt (fun u : ℝ => u / Real.log u)
      (1 / Real.log t - 1 / Real.log t ^ 2) t := by
  have ht0 : t ≠ 0 := by linarith
  have hlog : Real.log t ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
  have hd := (hasDerivAt_id t).fun_div (Real.hasDerivAt_log ht0) hlog
  have heq : 1 / Real.log t - 1 / Real.log t ^ 2 =
      (1 * Real.log t - id t * t⁻¹) / Real.log t ^ 2 := by
    simp only [id_eq, one_mul]
    field_simp [ht0, hlog]
  exact heq ▸ hd

theorem liuLogarithmicIntegralRemainder_eq (κ : ℝ) {x : ℝ} (hx : 2 ≤ x) :
    liuLogarithmicIntegralRemainder κ x =
      κ - 2 / Real.log 2 + ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2 := by
  have hint₁ := liuLogarithmicIntegrand_intervalIntegrable hx
  have hint₂ := liuLogarithmicSquaredIntegrand_intervalIntegrable hx
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) x,
      HasDerivAt (fun u : ℝ => u / Real.log u)
        (1 / Real.log t - 1 / Real.log t ^ 2) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    exact hasDerivAt_div_log ht.1
  have hfund := intervalIntegral.integral_eq_sub_of_hasDerivAt
    hderiv (hint₁.sub hint₂)
  rw [intervalIntegral.integral_sub hint₁ hint₂] at hfund
  unfold liuLogarithmicIntegralRemainder liuLogarithmicIntegral
  linarith

lemma log_le_two_mul_sqrt {x : ℝ} (hx : 2 ≤ x) :
    Real.log x ≤ 2 * √x := by
  have hx0 : 0 ≤ x := by linarith
  have hsqrt_pos : 0 < √x := Real.sqrt_pos.2 (by linarith)
  have h := Real.log_le_sub_one_of_pos hsqrt_pos
  rw [Real.log_sqrt hx0] at h
  linarith

lemma one_le_div_log {x : ℝ} (hx : 2 ≤ x) :
    1 ≤ x / Real.log x := by
  have hxpos : 0 < x := by linarith
  have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
  apply (le_div_iff₀ hlogpos).2
  have hlog := Real.log_le_sub_one_of_pos hxpos
  linarith

private lemma wu103_liuLogarithmicIntegral_integral_le_sub_div_log_two
    {x : ℝ} (hx : 2 ≤ x) :
    (∫ t in (2 : ℝ)..x, 1 / Real.log t) ≤ (x - 2) / Real.log 2 := by
  calc
    (∫ t in (2 : ℝ)..x, 1 / Real.log t) ≤
        ∫ _t in (2 : ℝ)..x, 1 / Real.log 2 := by
      apply intervalIntegral.integral_mono_on hx
        (liuLogarithmicIntegrand_intervalIntegrable hx) intervalIntegrable_const
      intro t ht
      exact one_div_le_one_div_of_le (Real.log_pos (by norm_num))
        (Real.log_le_log (by norm_num) ht.1)
    _ = (x - 2) / Real.log 2 := by
      simp [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv]

lemma liuLogarithmicIntegral_integral_le {x : ℝ} (hx : 2 ≤ x) :
    (∫ t in (2 : ℝ)..x, 1 / Real.log t) ≤
      (2 / Real.log 2 + 2) * (x / Real.log x) := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hxpos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hx4 : 4 ≤ x
  · have hx0 : 0 ≤ x := le_of_lt hxpos
    have hsqrt0 : 0 ≤ √x := Real.sqrt_nonneg x
    have hsqrt2 : 2 ≤ √x := by
      nlinarith [Real.sq_sqrt hx0]
    have hsqrtx : √x ≤ x := by
      nlinarith [Real.sq_sqrt hx0]
    have hint₁ := liuLogarithmicIntegrand_intervalIntegrable_of_two_le
      (le_refl 2) hsqrt2
    have hint₂ := liuLogarithmicIntegrand_intervalIntegrable_of_two_le
      hsqrt2 hsqrtx
    have hfirst : (∫ t in (2 : ℝ)..√x, 1 / Real.log t) ≤
        √x / Real.log 2 := by
      calc
        (∫ t in (2 : ℝ)..√x, 1 / Real.log t) ≤ (√x - 2) / Real.log 2 :=
          wu103_liuLogarithmicIntegral_integral_le_sub_div_log_two hsqrt2
        _ ≤ √x / Real.log 2 := by
          exact (div_le_div_iff_of_pos_right hlog2).2 (by linarith)
    have hsecond : (∫ t in √x..x, 1 / Real.log t) ≤
        2 * x / Real.log x := by
      calc
        (∫ t in √x..x, 1 / Real.log t) ≤
            ∫ _t in √x..x, 2 / Real.log x := by
          apply intervalIntegral.integral_mono_on hsqrtx hint₂ intervalIntegrable_const
          intro t ht
          calc
            1 / Real.log t ≤ 1 / (Real.log x / 2) := by
              apply one_div_le_one_div_of_le (div_pos hlogx (by norm_num))
              calc
                Real.log x / 2 = Real.log √x := (Real.log_sqrt hx0).symm
                _ ≤ Real.log t := Real.log_le_log (Real.sqrt_pos.2 hxpos) ht.1
            _ = 2 / Real.log x := by field_simp
        _ = (x - √x) * (2 / Real.log x) := by
          simp [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv]
          ring
        _ ≤ 2 * x / Real.log x := by
          rw [show 2 * x / Real.log x = x * (2 / Real.log x) by ring]
          exact mul_le_mul_of_nonneg_right (by linarith)
            (div_nonneg (by norm_num) (le_of_lt hlogx))
    have hsqrt_bound : √x / Real.log 2 ≤
        (2 / Real.log 2) * (x / Real.log x) := by
      have hsqrt_log : √x * Real.log x ≤ 2 * x := by
        calc
          √x * Real.log x ≤ √x * (2 * √x) :=
            mul_le_mul_of_nonneg_left (log_le_two_mul_sqrt hx) hsqrt0
          _ = 2 * (√x) ^ 2 := by ring
          _ = 2 * x := by rw [Real.sq_sqrt hx0]
      have hsqrt_div : √x ≤ 2 * x / Real.log x :=
        (le_div_iff₀ hlogx).2 (by simpa [mul_comm] using hsqrt_log)
      calc
        √x / Real.log 2 ≤ (2 * x / Real.log x) / Real.log 2 :=
          (div_le_div_iff_of_pos_right hlog2).2 hsqrt_div
        _ = (2 / Real.log 2) * (x / Real.log x) := by ring
    rw [← intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂]
    calc
      (∫ t in (2 : ℝ)..√x, 1 / Real.log t) +
          ∫ t in √x..x, 1 / Real.log t ≤
          √x / Real.log 2 + 2 * x / Real.log x := add_le_add hfirst hsecond
      _ ≤ (2 / Real.log 2) * (x / Real.log x) +
          2 * x / Real.log x := add_le_add hsqrt_bound (le_refl _)
      _ = (2 / Real.log 2 + 2) * (x / Real.log x) := by ring
  · have hx4' : x ≤ 4 := le_of_not_ge hx4
    have hlogx_le : Real.log x ≤ 2 * Real.log 2 := by
      calc
        Real.log x ≤ Real.log 4 := Real.log_le_log hxpos hx4'
        _ = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 * 2 by norm_num,
            Real.log_mul (by norm_num) (by norm_num)]
          ring
    have hrough := wu103_liuLogarithmicIntegral_integral_le_sub_div_log_two hx
    have hsmall : (x - 2) / Real.log 2 ≤ 2 * x / Real.log x := by
      apply (div_le_div_iff₀ hlog2 hlogx).2
      calc
        (x - 2) * Real.log x ≤ x * Real.log x :=
          mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hlogx)
        _ ≤ x * (2 * Real.log 2) :=
          mul_le_mul_of_nonneg_left hlogx_le (le_of_lt hxpos)
        _ = (2 * x) * Real.log 2 := by ring
    calc
      (∫ t in (2 : ℝ)..x, 1 / Real.log t) ≤ 2 * x / Real.log x :=
        hrough.trans hsmall
      _ ≤ (2 / Real.log 2 + 2) * (x / Real.log x) := by
        have hratio : 0 ≤ x / Real.log x :=
          div_nonneg (le_of_lt hxpos) (le_of_lt hlogx)
        have hcoef : 2 ≤ 2 / Real.log 2 + 2 := by
          have : 0 ≤ 2 / Real.log 2 :=
            div_nonneg (by norm_num) (le_of_lt hlog2)
          linarith
        rw [show 2 * x / Real.log x = 2 * (x / Real.log x) by ring]
        exact mul_le_mul_of_nonneg_right hcoef hratio

lemma liuLogarithmicIntegralUpperConstant_nonneg (κ : ℝ) :
    0 ≤ liuLogarithmicIntegralUpperConstant κ := by
  unfold liuLogarithmicIntegralUpperConstant
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  positivity

lemma liuLogarithmicIntegral_abs_le (κ : ℝ) {x : ℝ} (hx : 2 ≤ x) :
    |liuLogarithmicIntegral κ x| ≤
      liuLogarithmicIntegralUpperConstant κ * x / Real.log x := by
  have hxpos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hκ : |κ| ≤ |κ| * (x / Real.log x) := by
    calc
      |κ| = |κ| * 1 := by ring
      _ ≤ |κ| * (x / Real.log x) :=
        mul_le_mul_of_nonneg_left (one_le_div_log hx) (abs_nonneg κ)
  have hint_nonneg := liuLogarithmicIntegral_integral_nonneg hx
  have hint := liuLogarithmicIntegral_integral_le hx
  unfold liuLogarithmicIntegral liuLogarithmicIntegralUpperConstant
  rw [show (|κ| + 2 / Real.log 2 + 2) * x / Real.log x =
      (|κ| + (2 / Real.log 2 + 2)) * (x / Real.log x) by ring]
  calc
    |κ + ∫ t in (2 : ℝ)..x, 1 / Real.log t| ≤
        |κ| + |∫ t in (2 : ℝ)..x, 1 / Real.log t| := abs_add_le _ _
    _ = |κ| + ∫ t in (2 : ℝ)..x, 1 / Real.log t := by
      rw [abs_of_nonneg hint_nonneg]
    _ ≤ |κ| * (x / Real.log x) +
        (2 / Real.log 2 + 2) * (x / Real.log x) := add_le_add hκ hint
    _ = (|κ| + (2 / Real.log 2 + 2)) * (x / Real.log x) := by ring

end MathlibNt.SieveTheory.LiuWeight

end

section

-- Source: MathlibNt.SieveTheory.Liu.Weights.LiuWeightMainSum

open scoped BigOperators

open Filter Asymptotics

namespace MathlibNt.SieveTheory.LiuWeight

open Finset

lemma eventually_abs_liuLogarithmicIntegralRemainder_le (kappa : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, 2 ≤ x →
      |liuLogarithmicIntegralRemainder kappa x| ≤
        C * x / Real.log x ^ 2 := by
  obtain ⟨c, hc⟩ :=
    Asymptotics.isBigO_iff.mp Chebyshev.integral_one_div_log_sq_isBigO
  have hlograw := (Asymptotics.isLittleO_iff.mp
    (Real.isLittleO_pow_log_id_atTop (n := 2))) (by norm_num : (0 : ℝ) < 1)
  have hlog : ∀ᶠ x : ℝ in atTop, |Real.log x ^ 2| ≤ 1 * |x| := by
    filter_upwards [hlograw] with x hx
    simpa [Real.norm_eq_abs] using hx
  refine ⟨max c 0 + |kappa - 2 / Real.log 2|, by positivity, ?_⟩
  filter_upwards [hc, hlog] with x hcx hlogx hx
  have hxpos : 0 < x := by linarith
  have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hscale : 0 ≤ x / Real.log x ^ 2 := by positivity
  have hlogx' : Real.log x ^ 2 ≤ x := by
    simpa [abs_of_nonneg (sq_nonneg (Real.log x)), abs_of_pos hxpos] using hlogx
  have hscale_one : 1 ≤ x / Real.log x ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hlogpos)]
    simpa using hlogx'
  have hcintegral : |∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2| ≤
      max c 0 * (x / Real.log x ^ 2) := by
    calc
      |∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2| =
          ‖∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2‖ := by rfl
      _ ≤ c * ‖x / Real.log x ^ 2‖ := hcx
      _ ≤ max c 0 * ‖x / Real.log x ^ 2‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ = max c 0 * (x / Real.log x ^ 2) := by
        rw [Real.norm_eq_abs, abs_of_nonneg hscale]
  have hconstant : |kappa - 2 / Real.log 2| ≤
      |kappa - 2 / Real.log 2| * (x / Real.log x ^ 2) := by
    calc
      |kappa - 2 / Real.log 2| = |kappa - 2 / Real.log 2| * 1 := by ring
      _ ≤ |kappa - 2 / Real.log 2| * (x / Real.log x ^ 2) :=
        mul_le_mul_of_nonneg_left hscale_one (abs_nonneg _)
  rw [liuLogarithmicIntegralRemainder_eq kappa hx]
  calc
    |kappa - 2 / Real.log 2 + ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2| ≤
        |kappa - 2 / Real.log 2| + |∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2| :=
      abs_add_le _ _
    _ ≤ |kappa - 2 / Real.log 2| + max c 0 * (x / Real.log x ^ 2) := by
      exact add_le_add (le_refl _) hcintegral
    _ ≤ |kappa - 2 / Real.log 2| * (x / Real.log x ^ 2) +
        max c 0 * (x / Real.log x ^ 2) := add_le_add hconstant (le_refl _)
    _ = (max c 0 + |kappa - 2 / Real.log 2|) * x / Real.log x ^ 2 := by ring

end MathlibNt.SieveTheory.LiuWeight

end

section

-- Source: MathlibNt.SieveTheory.Liu.LogarithmicIntegral.LiuTrueLiPan

open scoped Asymptotics BigOperators

namespace MathlibNt.SieveTheory.LiuWeight

open Filter Finset

noncomputable def panModulusCutoff (N : ℕ) (B : ℝ) : ℕ :=
  Nat.floor ((N : ℝ) ^ (1 / 2 : ℝ) / Real.log N ^ B)

end MathlibNt.SieveTheory.LiuWeight

end

section

-- Source: MathlibNt.SieveTheory.Selberg.Liu.LiuSelbergRemainder

open scoped BigOperators

namespace MathlibNt.SieveTheory.LiuWeight

open Filter Finset

noncomputable def liuSelbergLambdaSourceCarrier
    (N : ℕ) (epsilon : ℝ) : Finset ℕ :=
  (liuPaperQModulus N epsilon).divisors.filter
    (fun d => d ≤ paperQSourceCutoff N epsilon)

theorem liuPaperQModulus_squarefree (N : ℕ) (epsilon : ℝ) :
    Squarefree (liuPaperQModulus N epsilon) := by
  rw [liuPaperQModulus_eq_paperQStyleModulus]
  exact paperQStyleModulus_squarefree N (paperQSourceCutoff N epsilon)

theorem mem_liuSelbergLambdaSourceCarrier {N d : ℕ} {epsilon : ℝ} :
    d ∈ liuSelbergLambdaSourceCarrier N epsilon ↔
      d ∣ liuPaperQModulus N epsilon ∧
        d ≤ paperQSourceCutoff N epsilon := by
  have hQ0 : liuPaperQModulus N epsilon ≠ 0 :=
    (liuPaperQModulus_squarefree N epsilon).ne_zero
  simp [liuSelbergLambdaSourceCarrier, Nat.mem_divisors, hQ0]

end MathlibNt.SieveTheory.LiuWeight

end

section

-- Source: MathlibNt.SieveTheory.Selberg.SelbergUpperBound

namespace MathlibNt.SieveTheory.SelbergUpperBound

open Real Finset

open MathlibNt.SieveTheory.MertensTheorem

open scoped Classical

open scoped ArithmeticFunction.Moebius

open scoped ArithmeticFunction.zeta

open BoundingSieve

noncomputable def divisorWeight (A : ℝ) : ArithmeticFunction ℝ where
  toFun d := (A : ℝ) ^ d.primeFactors.card / Nat.totient d
  map_zero' := by simp [Nat.totient_zero]

noncomputable def chenDivisorWeight (A : ℝ) : ArithmeticFunction ℝ where
  toFun d := A ^ (d.primeFactors.card : ℕ) / Nat.totient d
  map_zero' := by simp [Nat.totient_zero]

private lemma wu108_primeFactors_card_eq_cardDistinctFactors (d : ℕ) :
    d.primeFactors.card = ArithmeticFunction.cardDistinctFactors d := by
  rw [ArithmeticFunction.cardDistinctFactors_eq_length_dedup_primeFactorsList, ← List.card_toFinset, Nat.toFinset_factors]

private lemma wu108_chenDivisorWeight_mul (A : ℝ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hmn : m.Coprime n) :
    chenDivisorWeight A (m * n) = chenDivisorWeight A m * chenDivisorWeight A n := by
  unfold chenDivisorWeight
  change A ^ (m * n).primeFactors.card / ↑(m * n).totient =
    (A ^ m.primeFactors.card / ↑m.totient) * (A ^ n.primeFactors.card / ↑n.totient)
  have hω : (m * n).primeFactors.card = m.primeFactors.card + n.primeFactors.card := by
    rw [wu108_primeFactors_card_eq_cardDistinctFactors, wu108_primeFactors_card_eq_cardDistinctFactors,
      wu108_primeFactors_card_eq_cardDistinctFactors]
    exact ArithmeticFunction.cardDistinctFactors_mul hmn
  have hφ : Nat.totient (m * n) = Nat.totient m * Nat.totient n := Nat.totient_mul hmn
  have hφm : Nat.totient m ≠ 0 := by
    have : 0 < Nat.totient m := (Nat.totient_pos).2 (Nat.pos_of_ne_zero hm)
    exact ne_of_gt this
  have hφn : Nat.totient n ≠ 0 := by
    have : 0 < Nat.totient n := (Nat.totient_pos).2 (Nat.pos_of_ne_zero hn)
    exact ne_of_gt this
  rw [hω, hφ, pow_add]
  field_simp [hφm, hφn]
  rw [Nat.cast_mul]
  ring

private lemma wu108_chenDivisorWeight_isMultiplicative (A : ℝ) :
    (chenDivisorWeight A).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  constructor
  · unfold chenDivisorWeight
    simp
  · intro m n hm hn hmn
    exact wu108_chenDivisorWeight_mul A hm hn hmn

theorem divisor_sum_bound_squarefree (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, ∀ n y : ℕ, 1 ≤ n →
      Squarefree n →
      (∀ p : ℕ, p.Prime → p ∣ n → p ≤ y) →
      3 ≤ y →
      (n.divisors).sum (fun d =>
        (A : ℝ) ^ (d.primeFactors.card : ℕ) / Nat.totient d) ≤
      C * (log y) ^ A := by
  obtain ⟨C0, hC00, hC0⟩ := MertensTheorem.prime_inv_pminus1_bound
  refine ⟨exp (A * C0), ?_⟩
  intro n y hn hsq hle hy
  have hlogy : 0 < log y := Real.log_pos (by exact_mod_cast (by omega : 1 < y))

  have hprod := (wu108_chenDivisorWeight_isMultiplicative A).prodPrimeFactors_one_add_of_squarefree hsq
  have hfp : ∀ p ∈ n.primeFactors, chenDivisorWeight A p = A / ((p : ℝ) - 1) := by
    intro p hp
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
    unfold chenDivisorWeight
    change A ^ p.primeFactors.card / ↑p.totient = A / (↑p - 1)
    have hω : p.primeFactors.card = 1 := by
      have hpf : p.primeFactors = {p} := by
        ext q
        constructor
        · intro hq
          have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq
          have hqd : q ∣ p := Nat.dvd_of_mem_primeFactors hq
          rcases hp'.eq_one_or_self_of_dvd q hqd with hq1 | hqp
          · exact absurd hq1 hqP.ne_one
          · simp [hqp]
        · intro hq
          simp at hq
          subst hq
          simp [hp']
      rw [hpf]
      simp
    have hφ : Nat.totient p = p - 1 := Nat.totient_prime hp'
    rw [hω, hφ]
    have hcast : (↑(p - 1) : ℝ) = (p : ℝ) - 1 := by
      simpa using (Nat.cast_sub (by exact hp'.one_lt.le : 1 ≤ p))
    rw [hcast]
    simp
  have hsum_eq : (n.divisors).sum (fun d =>
        A ^ (d.primeFactors.card : ℕ) / Nat.totient d) =
      n.primeFactors.prod (fun p => 1 + chenDivisorWeight A p) := by
    change (n.divisors).sum (fun d => chenDivisorWeight A d) =
      n.primeFactors.prod (fun p => 1 + chenDivisorWeight A p)
    rw [← hprod]

  have hprod_le : n.primeFactors.prod (fun p => 1 + chenDivisorWeight A p) ≤
      exp (A * ((n.primeFactors).sum (fun p => 1 / ((p : ℝ) - 1)))) := by
    calc
      n.primeFactors.prod (fun p => 1 + chenDivisorWeight A p)
          ≤ n.primeFactors.prod (fun p => exp (A * (1 / ((p : ℝ) - 1)))) := by
            apply Finset.prod_le_prod₀
            · intro p hp
              have hnonneg : 0 ≤ chenDivisorWeight A p := by
                unfold chenDivisorWeight
                exact div_nonneg (pow_nonneg (le_of_lt hA) _) (Nat.cast_nonneg _)
              linarith
            · intro p hp
              have hfp' : chenDivisorWeight A p = A / ((p : ℝ) - 1) := hfp p hp
              rw [hfp']
              have harg : A * (1 / ((p : ℝ) - 1)) = A / ((p : ℝ) - 1) := by
                rw [mul_one_div]
              rw [harg, add_comm]
              exact Real.add_one_le_exp (A / ((p : ℝ) - 1))
      _ = exp (A * ((n.primeFactors).sum (fun p => 1 / ((p : ℝ) - 1)))) := by
            have hlin : A * (n.primeFactors.sum (fun p => 1 / ((p : ℝ) - 1))) =
                n.primeFactors.sum (fun p => A * (1 / ((p : ℝ) - 1))) := by
              rw [Finset.mul_sum]
            rw [hlin, Real.exp_sum]

  have hsum_le : (n.primeFactors).sum (fun p => 1 / ((p : ℝ) - 1)) ≤
      log (log y) + C0 := by
    have hsub : n.primeFactors ⊆ ((range (y + 1)).filter Nat.Prime) := by
      intro p hp
      have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      exact Finset.mem_filter.mpr ⟨by simp [mem_range, hle p hp' hpd], hp'⟩
    have hle1 : (n.primeFactors).sum (fun p => 1 / ((p : ℝ) - 1)) ≤
        ((range (y + 1)).filter Nat.Prime).sum (fun p => 1 / ((p : ℝ) - 1)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _hnot => by
        have hp' : p.Prime := (mem_filter.mp hp).2
        have hpos : 0 < (p : ℝ) - 1 := by
          have : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
          linarith
        exact div_nonneg zero_le_one (le_of_lt hpos))
    exact le_trans hle1 (hC0 y hy)

  have hfinal : exp (A * ((n.primeFactors).sum (fun p => 1 / ((p : ℝ) - 1)))) ≤
      exp (A * C0) * (log y) ^ A := by
    have h1 : exp (A * (log (log y) + C0)) = exp (A * C0) * (log y) ^ A := by
      have hsplit : A * (log (log y) + C0) = A * log (log y) + A * C0 := by ring
      rw [hsplit, Real.exp_add]
      have hterm : exp (A * log (log y)) = (log y) ^ A := by
        calc exp (A * log (log y)) = exp (log (log y) * A) := by rw [mul_comm]
          _ = (exp (log (log y))) ^ A := by rw [Real.exp_mul]
          _ = (log y) ^ A := by
            rw [Real.exp_log (by linarith : 0 < log y)]
      rw [hterm]
      ring
    have hle : exp (A * ((n.primeFactors).sum (fun p => 1 / ((p : ℝ) - 1)))) ≤
        exp (A * (log (log y) + C0)) := by
      have hmul : A * (n.primeFactors.sum (fun p => 1 / ((p : ℝ) - 1))) ≤
          A * (log (log y) + C0) :=
        mul_le_mul_of_nonneg_left hsum_le (le_of_lt hA)
      exact Real.exp_le_exp.mpr hmul
    rwa [h1] at hle

  have hmain : (n.divisors).sum (fun d =>
        A ^ (d.primeFactors.card : ℕ) / Nat.totient d) ≤
      exp (A * C0) * (log y) ^ A := by
    rw [hsum_eq]
    exact hprod_le.trans hfinal
  exact hmain

end MathlibNt.SieveTheory.SelbergUpperBound

end

section

-- Source: MathlibNt.SieveTheory.Selberg.Liu.LiuSelbergOptimalWeights

open scoped BigOperators

open scoped ArithmeticFunction.Moebius

open scoped ArithmeticFunction.zeta

namespace MathlibNt.SieveTheory.LiuWeight

open Filter Finset

noncomputable def liuSelbergTerm (l : ℕ) : ℝ :=
  ∏ p ∈ l.primeFactors, ((p : ℝ) - 2)⁻¹

noncomputable def liuSelbergDenominator (N : ℕ) (epsilon : ℝ) : ℝ :=
  ∑ l ∈ liuSelbergLambdaSourceCarrier N epsilon, liuSelbergTerm l

end MathlibNt.SieveTheory.LiuWeight

end

section

-- Source: MathlibNt.SieveTheory.Selberg.Liu.LiuSelbergDenominatorConvolution

open scoped BigOperators

open scoped ArithmeticFunction.Moebius

open scoped ArithmeticFunction.zeta

namespace MathlibNt.SieveTheory.LiuWeight

open Finset

noncomputable def liuSelbergArithmetic (N n : ℕ) : ℝ :=
  if n = 0 then 0
  else if Squarefree n ∧ Nat.Coprime n N then
    ∏ p ∈ n.primeFactors, ((p : ℝ) - 2)⁻¹
  else 0

@[simp]
theorem liuSelbergArithmetic_zero (N : ℕ) : liuSelbergArithmetic N 0 = 0 := by
  simp [liuSelbergArithmetic]

@[simp]
theorem liuSelbergArithmetic_one (N : ℕ) : liuSelbergArithmetic N 1 = 1 := by
  simp [liuSelbergArithmetic]

theorem liuSelbergArithmetic_eq_zero_of_not_squarefree_or_not_coprime
    {N n : ℕ} (h : ¬(Squarefree n ∧ Nat.Coprime n N)) :
    liuSelbergArithmetic N n = 0 := by
  simp [liuSelbergArithmetic, h]

theorem liuSelbergArithmetic_eq_prod
    {N n : ℕ} (hn : n ≠ 0) (hs : Squarefree n) (hc : Nat.Coprime n N) :
    liuSelbergArithmetic N n =
      ∏ p ∈ n.primeFactors, ((p : ℝ) - 2)⁻¹ := by
  simp [liuSelbergArithmetic, hn, hs, hc]

theorem dvd_liuPaperQModulus_iff_squarefree_coprime
    {ε : ℝ} {N n : ℕ} (hn : n ≤ paperQSourceCutoff N ε) :
    n ∣ liuPaperQModulus N ε ↔ Squarefree n ∧ Nat.Coprime n N := by
  classical
  constructor
  · intro hd
    refine ⟨(liuPaperQModulus_squarefree N ε).squarefree_of_dvd hd, ?_⟩
    have hQN : Nat.Coprime (liuPaperQModulus N ε) N := by
      rw [liuPaperQModulus_eq_paperQStyleModulus]
      unfold paperQStyleModulus
      apply Nat.Coprime.prod_left
      intro p hp
      exact (Finset.mem_filter.mp hp).2.1.coprime_iff_not_dvd.mpr
        (Finset.mem_filter.mp hp).2.2
    exact Nat.Coprime.of_dvd_left hd hQN
  · rintro ⟨hs, hc⟩
    have hQ0 : liuPaperQModulus N ε ≠ 0 :=
      (liuPaperQModulus_squarefree N ε).ne_zero
    have hsub : n.primeFactors ⊆
        (liuPaperQModulus N ε).primeFactors := by
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpn : ¬p ∣ N := by
        exact (Nat.Prime.coprime_iff_not_dvd hpp).mp
          (Nat.Coprime.of_dvd_left (Nat.dvd_of_mem_primeFactors hp) hc)
      have hple : p ≤ paperQSourceCutoff N ε := by
        exact le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero
          (Squarefree.ne_zero hs)) (Nat.dvd_of_mem_primeFactors hp)) hn
      have hpQ : p ∣ liuPaperQModulus N ε := by
        rw [liuPaperQModulus_eq_paperQStyleModulus]
        exact (prime_dvd_paperQStyleModulus hpp).mpr ⟨hple, hpn⟩
      exact (Nat.mem_primeFactors_of_ne_zero hQ0).mpr ⟨hpp, hpQ⟩
    rw [← Nat.prod_primeFactors_of_squarefree hs]
    exact (Nat.prod_primeFactors_dvd_iff hQ0).mpr hsub

theorem liuSelbergDenominator_eq_sum_Icc
    {N : ℕ} {epsilon : ℝ} (_hNeven : Even N)
    (_hR : 1 ≤ paperQSourceCutoff N epsilon) :
    liuSelbergDenominator N epsilon =
      ∑ n ∈ Finset.Icc 1 (paperQSourceCutoff N epsilon),
        liuSelbergArithmetic N n := by
  classical
  unfold liuSelbergDenominator
  let C := liuSelbergLambdaSourceCarrier N epsilon
  let I := Finset.Icc 1 (paperQSourceCutoff N epsilon)
  have hCsub : C ⊆ I := by
    intro n hn
    rw [mem_liuSelbergLambdaSourceCarrier] at hn
    have hn0 : n ≠ 0 := by
      intro hn0
      apply (liuPaperQModulus_squarefree N epsilon).ne_zero
      exact zero_dvd_iff.mp (hn0 ▸ hn.1)
    exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hn0, hn.2⟩
  have hterm : ∀ n ∈ C, liuSelbergTerm n = liuSelbergArithmetic N n := by
    intro n hn
    obtain ⟨hd, hcutoff⟩ := mem_liuSelbergLambdaSourceCarrier.mp hn
    obtain ⟨hs, hc⟩ := (dvd_liuPaperQModulus_iff_squarefree_coprime (ε := epsilon) hcutoff).mp hd
    exact (liuSelbergArithmetic_eq_prod hs.ne_zero hs hc).symm
  have hzero : ∀ n ∈ I, n ∉ C → liuSelbergArithmetic N n = 0 := by
    intro n hnI hnC
    apply liuSelbergArithmetic_eq_zero_of_not_squarefree_or_not_coprime
    intro hsc
    have hcutoff := (Finset.mem_Icc.mp hnI).2
    exact hnC (mem_liuSelbergLambdaSourceCarrier.mpr
      ⟨(dvd_liuPaperQModulus_iff_squarefree_coprime (ε := epsilon) hcutoff).mpr hsc, hcutoff⟩)
  calc
    ∑ l ∈ C, liuSelbergTerm l = ∑ l ∈ C, liuSelbergArithmetic N l := by
      apply Finset.sum_congr rfl
      intro l hl
      exact hterm l hl
    _ = ∑ l ∈ I, liuSelbergArithmetic N l := by
      exact Finset.sum_subset hCsub (fun n hnI hnC => hzero n hnI hnC)

noncomputable def liuReciprocal : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else (n : ℝ)⁻¹, by simp⟩

@[simp]
theorem liuReciprocal_apply (n : ℕ) :
    liuReciprocal n = if n = 0 then 0 else (n : ℝ)⁻¹ := rfl

noncomputable def liuSelbergArithmeticFunction (N : ℕ) : ArithmeticFunction ℝ :=
  ⟨liuSelbergArithmetic N, liuSelbergArithmetic_zero N⟩

@[simp]
theorem liuSelbergArithmeticFunction_apply (N n : ℕ) :
    liuSelbergArithmeticFunction N n = liuSelbergArithmetic N n := rfl

noncomputable def liuMoebiusReciprocal : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else (μ n : ℝ) / (n : ℝ), by simp⟩

noncomputable def liuSelbergCorrection (N : ℕ) : ArithmeticFunction ℝ :=
  liuMoebiusReciprocal * liuSelbergArithmeticFunction N

theorem liuSelbergCorrection_apply (N n : ℕ) :
    liuSelbergCorrection N n =
      ∑ d ∈ n.divisors, liuMoebiusReciprocal (n / d) *
        liuSelbergArithmeticFunction N d := by
  unfold liuSelbergCorrection
  rw [ArithmeticFunction.mul_apply]
  simpa only [liuSelbergArithmeticFunction_apply] using
    (Nat.sum_divisorsAntidiagonal'
      (fun a b => liuMoebiusReciprocal a * liuSelbergArithmeticFunction N b)
      (n := n))

@[simp]
theorem liuSelbergCorrection_one (N : ℕ) : liuSelbergCorrection N 1 = 1 := by
  rw [liuSelbergCorrection_apply]
  simp [liuMoebiusReciprocal]

theorem liuSelbergArithmeticFunction_isMultiplicative (N : ℕ) :
    (liuSelbergArithmeticFunction N).IsMultiplicative := by
  classical
  refine ⟨liuSelbergArithmetic_one N, ?_⟩
  intro m n hmn
  by_cases hm : m = 0
  · subst m
    simp [liuSelbergArithmetic]
  by_cases hn : n = 0
  · subst n
    simp [liuSelbergArithmetic]
  have hsmn : Squarefree (m * n) ↔ Squarefree m ∧ Squarefree n :=
    Nat.squarefree_mul hmn
  have hcmn : Nat.Coprime (m * n) N ↔
      Nat.Coprime m N ∧ Nat.Coprime n N := by
    constructor
    · intro h
      exact ⟨Nat.Coprime.of_dvd_left (dvd_mul_right m n) h,
        Nat.Coprime.of_dvd_left (dvd_mul_left n m) h⟩
    · rintro ⟨hmN, hnN⟩
      exact hmN.mul_left hnN
  by_cases hsm : Squarefree m ∧ Nat.Coprime m N
  · by_cases hsn : Squarefree n ∧ Nat.Coprime n N
    · change liuSelbergArithmetic N (m * n) =
        liuSelbergArithmetic N m * liuSelbergArithmetic N n
      rw [liuSelbergArithmetic_eq_prod (mul_ne_zero hm hn)
        (hsmn.mpr ⟨hsm.1, hsn.1⟩)
        (hcmn.mpr ⟨hsm.2, hsn.2⟩),
        liuSelbergArithmetic_eq_prod hm hsm.1 hsm.2,
        liuSelbergArithmetic_eq_prod hn hsn.1 hsn.2,
        Nat.Coprime.primeFactors_mul hmn]
      rw [Finset.prod_union hmn.disjoint_primeFactors]
    · have hprod : ¬(Squarefree (m * n) ∧ Nat.Coprime (m * n) N) := by
        intro h
        exact hsn ⟨(hsmn.mp h.1).2, (hcmn.mp h.2).2⟩
      change liuSelbergArithmetic N (m * n) =
        liuSelbergArithmetic N m * liuSelbergArithmetic N n
      simp [liuSelbergArithmetic, hm, hn, hprod, hsn]
  · have hprod : ¬(Squarefree (m * n) ∧ Nat.Coprime (m * n) N) := by
      intro h
      exact hsm ⟨(hsmn.mp h.1).1, (hcmn.mp h.2).1⟩
    change liuSelbergArithmetic N (m * n) =
      liuSelbergArithmetic N m * liuSelbergArithmetic N n
    simp [liuSelbergArithmetic, hm, hn, hprod, hsm]

theorem liuReciprocal_isMultiplicative :
    liuReciprocal.IsMultiplicative := by
  classical
  have h :
      liuReciprocal =
        ArithmeticFunction.pdiv (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
          (ArithmeticFunction.id : ArithmeticFunction ℝ) := by
    ext n
    cases n <;> simp [liuReciprocal, ArithmeticFunction.pdiv_apply]
  rw [h]
  have hid : ((ArithmeticFunction.id : ArithmeticFunction ℕ) :
      ArithmeticFunction ℝ).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_id.natCast
  exact ArithmeticFunction.IsMultiplicative.pdiv
    ArithmeticFunction.isMultiplicative_zeta.natCast
    hid

theorem liuMoebiusReciprocal_isMultiplicative :
    liuMoebiusReciprocal.IsMultiplicative := by
  classical
  have h :
      liuMoebiusReciprocal =
        ArithmeticFunction.pdiv (μ : ArithmeticFunction ℝ)
          (ArithmeticFunction.id : ArithmeticFunction ℝ) := by
    ext n
    cases n <;> simp [liuMoebiusReciprocal, ArithmeticFunction.pdiv_apply]
  rw [h]
  have hmu : (μ : ArithmeticFunction ℝ).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_moebius.intCast
  have hid : ((ArithmeticFunction.id : ArithmeticFunction ℕ) :
      ArithmeticFunction ℝ).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_id.natCast
  exact ArithmeticFunction.IsMultiplicative.pdiv
    hmu hid

theorem liuSelbergCorrection_isMultiplicative (N : ℕ) :
    (liuSelbergCorrection N).IsMultiplicative :=
  liuMoebiusReciprocal_isMultiplicative.mul
    (liuSelbergArithmeticFunction_isMultiplicative N)

private theorem wu110_liu_pdiv_mul_pdiv
    (f g : ArithmeticFunction ℝ) :
    ArithmeticFunction.pdiv f (ArithmeticFunction.id : ArithmeticFunction ℝ) *
        ArithmeticFunction.pdiv g (ArithmeticFunction.id : ArithmeticFunction ℝ) =
      ArithmeticFunction.pdiv (f * g) (ArithmeticFunction.id : ArithmeticFunction ℝ) := by
  ext n
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.pdiv_apply]
  rw [Finset.sum_div]
  by_cases hn : n = 0
  · subst n
    simp
  · apply Finset.sum_congr rfl
    intro x hx
    obtain ⟨hxy, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have hx0 : x.1 ≠ 0 :=
      Nat.left_ne_zero_of_mem_divisorsAntidiagonal hx
    have hy0 : x.2 ≠ 0 :=
      Nat.right_ne_zero_of_mem_divisorsAntidiagonal hx
    change f x.1 * (x.1 : ℝ)⁻¹ * (g x.2 * (x.2 : ℝ)⁻¹) =
      f x.1 * g x.2 * (n : ℝ)⁻¹
    have hcast : (x.1 : ℝ) * (x.2 : ℝ) = (n : ℝ) := by
      exact_mod_cast hxy
    field_simp [hx0, hy0]
    calc
      f x.1 * g x.2 * (n : ℝ) =
          f x.1 * g x.2 * ((x.1 : ℝ) * (x.2 : ℝ)) := by rw [hcast]
      _ = f x.1 * (x.1 : ℝ) * g x.2 * (x.2 : ℝ) := by ring

theorem liuReciprocal_mul_liuMoebiusReciprocal :
    liuReciprocal * liuMoebiusReciprocal = 1 := by
  have hr :
      liuReciprocal =
        ArithmeticFunction.pdiv (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
          (ArithmeticFunction.id : ArithmeticFunction ℝ) := by
    ext n
    cases n <;> simp [liuReciprocal, ArithmeticFunction.pdiv_apply]
  have hm :
      liuMoebiusReciprocal =
        ArithmeticFunction.pdiv (μ : ArithmeticFunction ℝ)
          (ArithmeticFunction.id : ArithmeticFunction ℝ) := by
    ext n
    cases n <;> simp [liuMoebiusReciprocal, ArithmeticFunction.pdiv_apply]
  rw [hr, hm, wu110_liu_pdiv_mul_pdiv,
    ArithmeticFunction.coe_zeta_mul_coe_moebius]
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rcases n with _ | n
    · simp [ArithmeticFunction.pdiv_apply]
    · simp [ArithmeticFunction.pdiv_apply, ArithmeticFunction.id_apply]

theorem liuSelbergArithmeticFunction_eq_convolution :
    ∀ N, liuSelbergArithmeticFunction N =
      liuReciprocal * liuSelbergCorrection N := by
  intro N
  rw [liuSelbergCorrection, ← mul_assoc,
    liuReciprocal_mul_liuMoebiusReciprocal, one_mul]

theorem liuSelbergCorrection_prime_pow_sum
    {N p k : ℕ} (hp : p.Prime) :
    liuSelbergCorrection N (p ^ k) =
      ∑ j ∈ Finset.range (k + 1),
        liuMoebiusReciprocal (p ^ (k - j)) *
          liuSelbergArithmeticFunction N (p ^ j) := by
  rw [liuSelbergCorrection_apply, Nat.sum_divisors_prime_pow hp]
  apply Finset.sum_congr rfl
  intro x hx
  have hle : x ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hx)
  have hdiv : p ^ k / p ^ x = p ^ (k - x) := by
    apply Nat.div_eq_of_eq_mul_left
    · exact pow_pos hp.pos x
    · calc
        p ^ k = p ^ (k - x + x) :=
          congrArg (fun t => p ^ t) (Nat.sub_add_cancel hle).symm
        _ = p ^ (k - x) * p ^ x := by rw [pow_add]
  rw [hdiv]

private theorem wu110_liuSelbergArithmeticFunction_prime_pow_one
    {N p : ℕ} (hp : p.Prime) (hpn : ¬p ∣ N) :
    liuSelbergArithmeticFunction N p = ((p : ℝ) - 2)⁻¹ := by
  rw [liuSelbergArithmeticFunction_apply,
    liuSelbergArithmetic_eq_prod hp.ne_zero hp.squarefree
      (hp.coprime_iff_not_dvd.mpr hpn)]
  simp [hp.primeFactors]

private theorem wu110_liuSelbergArithmeticFunction_prime_pow_eq_zero
    {N p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    liuSelbergArithmeticFunction N (p ^ k) = 0 := by
  rw [liuSelbergArithmeticFunction_apply]
  apply liuSelbergArithmetic_eq_zero_of_not_squarefree_or_not_coprime
  intro h
  have hk0 : k ≠ 0 := by omega
  have hsf : ¬Squarefree (p ^ k) := by
    rw [Nat.squarefree_pow_iff hp.ne_one hk0]
    simp [Nat.ne_of_gt hk]
  exact hsf h.1

private theorem wu110_liuSelbergArithmeticFunction_prime_pow_eq_zero_of_dvd
    {N p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hpn : p ∣ N) :
    liuSelbergArithmeticFunction N (p ^ k) = 0 := by
  rw [liuSelbergArithmeticFunction_apply]
  apply liuSelbergArithmetic_eq_zero_of_not_squarefree_or_not_coprime
  intro h
  have hcop : Nat.Coprime p N :=
    Nat.Coprime.of_dvd_left (dvd_pow_self p (by omega)) h.2
  exact (hp.coprime_iff_not_dvd.mp hcop) hpn

@[simp] theorem liuMoebiusReciprocal_one :
    liuMoebiusReciprocal 1 = 1 := by
  simp [liuMoebiusReciprocal]

private theorem wu110_liuMoebiusReciprocal_prime_pow_one
    {p : ℕ} (hp : p.Prime) :
    liuMoebiusReciprocal p = -(p : ℝ)⁻¹ := by
  simp [liuMoebiusReciprocal, hp.ne_zero,
    ArithmeticFunction.moebius_apply_prime hp, div_eq_mul_inv]

private theorem wu110_liuMoebiusReciprocal_prime_pow_eq_zero
    {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    liuMoebiusReciprocal (p ^ k) = 0 := by
  rw [liuMoebiusReciprocal]
  have hk0 : k ≠ 0 := by omega
  have hk1 : k ≠ 1 := by omega
  simp [ArithmeticFunction.moebius_apply_prime_pow hp hk0, hp.ne_zero, hk0, hk1]

theorem liuSelbergCorrection_prime_of_not_dvd
    {N p : ℕ} (hNeven : Even N) (hp : p.Prime) (hpn : ¬p ∣ N) :
    liuSelbergCorrection N p =
      2 / ((p : ℝ) * ((p : ℝ) - 2)) := by
  have hp2 : p ≠ 2 := by
    intro hp2
    apply hpn
    rw [hp2]
    exact hNeven.two_dvd
  rw [show p = p ^ 1 by simp, liuSelbergCorrection_prime_pow_sum hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    pow_zero, pow_one, tsub_self]
  simp only [Nat.one_sub, ite_true, pow_one]
  rw [wu110_liuMoebiusReciprocal_prime_pow_one hp,
    wu110_liuSelbergArithmeticFunction_prime_pow_one hp hpn]
  simp [liuMoebiusReciprocal_one, liuSelbergArithmeticFunction_apply]
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpR2 : (p : ℝ) - 2 ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast hp2
  field_simp [hpR, hpR2]
  ring

theorem liuSelbergCorrection_prime_sq_of_not_dvd
    {N p : ℕ} (hp : p.Prime) (hpn : ¬p ∣ N) :
    liuSelbergCorrection N (p ^ 2) =
      -1 / ((p : ℝ) * ((p : ℝ) - 2)) := by
  rw [liuSelbergCorrection_prime_pow_sum hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    pow_zero, pow_one, tsub_self]
  simp only [Nat.reduceSub, pow_one]
  rw [wu110_liuMoebiusReciprocal_prime_pow_eq_zero hp (by omega),
    wu110_liuMoebiusReciprocal_prime_pow_one hp,
    wu110_liuSelbergArithmeticFunction_prime_pow_one hp hpn,
    wu110_liuSelbergArithmeticFunction_prime_pow_eq_zero hp (by omega)]
  simp [liuMoebiusReciprocal_one, liuSelbergArithmeticFunction_apply,
    div_eq_mul_inv]
  ring

theorem liuSelbergCorrection_prime_pow_eq_zero_of_not_dvd
    {N p k : ℕ} (hp : p.Prime) (_hpn : ¬p ∣ N) (hk : 3 ≤ k) :
    liuSelbergCorrection N (p ^ k) = 0 := by
  rw [liuSelbergCorrection_prime_pow_sum hp]
  apply Finset.sum_eq_zero
  intro j hj
  by_cases hjle : j ≤ 1
  · have hkj : 2 ≤ k - j := by omega
    rw [wu110_liuMoebiusReciprocal_prime_pow_eq_zero hp hkj]
    simp
  · have hj2 : 2 ≤ j := by omega
    rw [wu110_liuSelbergArithmeticFunction_prime_pow_eq_zero hp hj2]
    simp

theorem liuSelbergCorrection_prime_of_dvd
    {N p : ℕ} (hp : p.Prime) (hpn : p ∣ N) :
    liuSelbergCorrection N p = -(p : ℝ)⁻¹ := by
  rw [show p = p ^ 1 by simp, liuSelbergCorrection_prime_pow_sum hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    pow_zero, pow_one, Nat.one_sub, ite_true]
  rw [wu110_liuMoebiusReciprocal_prime_pow_one hp]
  have ha : liuSelbergArithmeticFunction N p = 0 :=
    by simpa using
      (wu110_liuSelbergArithmeticFunction_prime_pow_eq_zero_of_dvd hp le_rfl hpn)
  simp [ha, liuMoebiusReciprocal_one, liuSelbergArithmeticFunction_apply]

theorem liuSelbergCorrection_prime_pow_eq_zero_of_dvd
    {N p k : ℕ} (hp : p.Prime) (hpn : p ∣ N) (hk : 2 ≤ k) :
    liuSelbergCorrection N (p ^ k) = 0 := by
  rw [liuSelbergCorrection_prime_pow_sum hp]
  apply Finset.sum_eq_zero
  intro j hj
  by_cases hj0 : j = 0
  · subst j
    have hkp : 2 ≤ k - 0 := by simpa using hk
    rw [wu110_liuMoebiusReciprocal_prime_pow_eq_zero hp hkp]
    simp
  · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
    rw [wu110_liuSelbergArithmeticFunction_prime_pow_eq_zero_of_dvd hp hj1 hpn]
    simp

noncomputable def liuHarmonic (x : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 x, (m : ℝ)⁻¹

@[simp]
theorem liuHarmonic_zero : liuHarmonic 0 = 0 := by
  simp [liuHarmonic]

theorem liuReciprocal_sum_Ioc (x : ℕ) :
    ∑ m ∈ Finset.Ioc 0 x, liuReciprocal m = liuHarmonic x := by
  have hI : Finset.Ioc 0 x = Finset.Icc 1 x := by
    ext m
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [hI]
  simp only [liuHarmonic, liuReciprocal_apply]
  apply Finset.sum_congr rfl
  intro m hm
  simp [Nat.ne_of_gt (Finset.mem_Icc.mp hm).1]

theorem liuSelbergArithmetic_sum_Icc (N x : ℕ) :
    ∑ n ∈ Finset.Icc 1 x, liuSelbergArithmetic N n =
      ∑ d ∈ Finset.Icc 1 x,
        liuSelbergCorrection N d * liuHarmonic (x / d) := by
  have hI : Finset.Ioc 0 x = Finset.Icc 1 x := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  have hfun :
      liuSelbergArithmeticFunction N =
        liuSelbergCorrection N * liuReciprocal := by
    simpa only [mul_comm] using
      (liuSelbergArithmeticFunction_eq_convolution N)
  calc
    ∑ n ∈ Finset.Icc 1 x, liuSelbergArithmetic N n =
        ∑ n ∈ Finset.Ioc 0 x, liuSelbergArithmeticFunction N n := by
          rw [hI]
          simp only [liuSelbergArithmeticFunction_apply]
    _ = ∑ n ∈ Finset.Ioc 0 x,
        (liuSelbergCorrection N * liuReciprocal) n := by
          apply Finset.sum_congr rfl
          intro n hn
          rw [← hfun]
    _ = ∑ d ∈ Finset.Ioc 0 x, liuSelbergCorrection N d *
        ∑ m ∈ Finset.Ioc 0 (x / d), liuReciprocal m :=
      ArithmeticFunction.sum_Ioc_mul_eq_sum_sum
        (liuSelbergCorrection N) liuReciprocal x
    _ = ∑ d ∈ Finset.Icc 1 x,
        liuSelbergCorrection N d * liuHarmonic (x / d) := by
          rw [hI]
          apply Finset.sum_congr rfl
          intro d hd
          rw [liuReciprocal_sum_Ioc]

end MathlibNt.SieveTheory.LiuWeight

end

section

-- Source: MathlibNt.SieveTheory.Selberg.Liu.LiuSelbergCorrectionEuler

private theorem wu111_wuSubtypeSumLiuSelbergCorrectionEuler {A : Type*} [AddCommMonoid A] [TopologicalSpace A]
    (s : Set ℕ) (f : ℕ → A) : (∑' n : s, f n) = ∑' n : ℕ, s.indicator f n :=
  tsum_subtype s f


open scoped BigOperators

namespace MathlibNt.SieveTheory.LiuWeight

open Finset

open Filter

open MathlibNt.SieveTheory.SingularSeries

noncomputable def liuSelbergAbsPrimeDeviation (N : ℕ) (p : Nat.Primes) : ℝ :=
  (∑' e : ℕ, |liuSelbergCorrection N ((p : ℕ) ^ e)|) - 1

theorem summable_abs_liuSelbergCorrection_prime_pow
    (N : ℕ) {p : ℕ} (hp : p.Prime) :
    Summable (fun e : ℕ => |liuSelbergCorrection N (p ^ e)|) := by
  by_cases hpn : p ∣ N
  · apply summable_of_ne_finset_zero (s := Finset.range 2)
    intro e he
    have he2 : 2 ≤ e := Nat.le_of_not_gt (by simpa using he)
    rw [liuSelbergCorrection_prime_pow_eq_zero_of_dvd hp hpn he2]
    simp
  · apply summable_of_ne_finset_zero (s := Finset.range 3)
    intro e he
    have he3 : 3 ≤ e := Nat.le_of_not_gt (by simpa using he)
    rw [liuSelbergCorrection_prime_pow_eq_zero_of_not_dvd hp hpn he3]
    simp

theorem tsum_abs_liuSelbergCorrection_prime_pow
    {N p : ℕ} (hNeven : Even N) (hp : p.Prime) :
    (∑' e : ℕ, |liuSelbergCorrection N (p ^ e)|) =
      if p ∣ N then
        1 + (p : ℝ)⁻¹
      else
        1 + 3 / ((p : ℝ) * ((p : ℝ) - 2)) := by
  by_cases hpn : p ∣ N
  · rw [ite_eq_left hpn, tsum_eq_sum (s := Finset.range 2)]
    · simp [Finset.sum_range_succ, liuSelbergCorrection_one,
        liuSelbergCorrection_prime_of_dvd hp hpn, abs_inv]
    · intro e he
      have he2 : 2 ≤ e := Nat.le_of_not_gt (by simpa using he)
      rw [liuSelbergCorrection_prime_pow_eq_zero_of_dvd hp hpn he2]
      simp
  · rw [ite_eq_right hpn, tsum_eq_sum (s := Finset.range 3)]
    · have hp2 : 2 < p := by
        have hpne : p ≠ 2 := by
          intro h
          apply hpn
          rw [h]
          exact hNeven.two_dvd
        have := hp.two_le
        omega
      have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hpR2 : (0 : ℝ) < (p : ℝ) - 2 := by
        have : (2 : ℝ) < p := by exact_mod_cast hp2
        linarith
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        pow_zero, pow_one, liuSelbergCorrection_one, abs_one,
        liuSelbergCorrection_prime_of_not_dvd hNeven hp hpn,
        liuSelbergCorrection_prime_sq_of_not_dvd hp hpn]
      rw [abs_div, abs_div, abs_of_pos (mul_pos hpR hpR2)]
      norm_num
      field_simp [ne_of_gt hpR, ne_of_gt hpR2]
      ring
    · intro e he
      have he3 : 3 ≤ e := Nat.le_of_not_gt (by simpa using he)
      rw [liuSelbergCorrection_prime_pow_eq_zero_of_not_dvd hp hpn he3]
      simp

theorem tsum_liuSelbergCorrection_prime_pow_eq_localFactor_inv
    {N p : ℕ} (hNeven : Even N) (hp : p.Prime) :
    (∑' e : ℕ, liuSelbergCorrection N (p ^ e)) =
      (localFactor p N)⁻¹ := by
  by_cases hp2 : p = 2
  · subst p
    have h2N : 2 ∣ N := hNeven.two_dvd
    rw [tsum_eq_sum (s := Finset.range 2)]
    · simp [Finset.sum_range_succ,
        liuSelbergCorrection_prime_of_dvd Nat.prime_two h2N,
        localFactor_two hNeven]
      norm_num
    · intro e he
      have he2 : 2 ≤ e := Nat.le_of_not_gt (by simpa using he)
      rw [liuSelbergCorrection_prime_pow_eq_zero_of_dvd Nat.prime_two h2N he2]
  · have hpgt : 2 < p := by
      have := hp.two_le
      omega
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hpR1 : (p : ℝ) - 1 ≠ 0 := by
      exact sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
    have hpR2 : (p : ℝ) - 2 ≠ 0 := by
      exact sub_ne_zero.mpr (by exact_mod_cast hp2)
    by_cases hpn : p ∣ N
    · rw [tsum_eq_sum (s := Finset.range 2)]
      · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          pow_zero, pow_one, liuSelbergCorrection_one,
          liuSelbergCorrection_prime_of_dvd hp hpn]
        rw [localFactor_of_dvd hp hpgt hpn]
        field_simp [hpR, hpR1]
        ring
      · intro e he
        have he2 : 2 ≤ e := Nat.le_of_not_gt (by simpa using he)
        rw [liuSelbergCorrection_prime_pow_eq_zero_of_dvd hp hpn he2]
    · rw [tsum_eq_sum (s := Finset.range 3)]
      · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          pow_zero, pow_one, liuSelbergCorrection_one,
          liuSelbergCorrection_prime_of_not_dvd hNeven hp hpn,
          liuSelbergCorrection_prime_sq_of_not_dvd hp hpn]
        rw [localFactor_of_not_dvd hp hpgt hpn]
        field_simp [hpR, hpR1, hpR2]
        ring
      · intro e he
        have he3 : 3 ≤ e := Nat.le_of_not_gt (by simpa using he)
        rw [liuSelbergCorrection_prime_pow_eq_zero_of_not_dvd hp hpn he3]

theorem liuSelbergAbsPrimeDeviation_nonneg_core
    {N : ℕ} (hNeven : Even N) (p : Nat.Primes) :
    0 ≤ liuSelbergAbsPrimeDeviation N p := by
  rw [liuSelbergAbsPrimeDeviation,
    tsum_abs_liuSelbergCorrection_prime_pow hNeven p.2]
  by_cases hpdvd : (p : ℕ) ∣ N
  · simp [hpdvd]
  · rw [ite_eq_right hpdvd]
    have hp2 : 2 < (p : ℕ) := by
      have hpne : (p : ℕ) ≠ 2 := by
        intro heq
        apply hpdvd
        rw [heq]
        exact hNeven.two_dvd
      have := p.2.two_le
      omega
    have hpR : (0 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.pos
    have hpR2 : (0 : ℝ) < ((p : ℕ) : ℝ) - 2 := by
      have : (2 : ℝ) < (p : ℕ) := by exact_mod_cast hp2
      linarith
    have hq : 0 ≤ 3 / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 2)) := by
      positivity
    linarith

theorem summable_liuSelbergAbsPrimeDeviation
    {N : ℕ} (hNeven : Even N) (hN : 0 < N) :
    Summable (liuSelbergAbsPrimeDeviation N) := by
  classical
  let d : Nat.Primes → ℝ :=
    fun p => if (p : ℕ) ∣ N then ((p : ℕ) : ℝ)⁻¹ else 0
  let b : Nat.Primes → ℝ :=
    fun p => 12 / (((p : ℕ) : ℝ) - 1) ^ 2
  have hd : Summable d := by
    let dNat : ℕ → ℝ :=
      fun p => if p ∈ N.primeFactors then (p : ℝ)⁻¹ else 0
    have hdNat : Summable dNat := by
      apply summable_of_ne_finset_zero (s := N.primeFactors)
      intro p hp
      simp only [dNat, ite_eq_right hp]
    have hdsub := hdNat.subtype Nat.Prime
    apply hdsub.congr
    intro p
    simp only [Function.comp_apply, dNat, d]
    by_cases hpd : (p : ℕ) ∣ N
    · have hm : (p : ℕ) ∈ N.primeFactors := by
        rw [Nat.mem_primeFactors]
        exact ⟨p.2, hpd, hN.ne'⟩
      simp [hm, hpd]
    · have hm : (p : ℕ) ∉ N.primeFactors := by
        simp [Nat.mem_primeFactors, hpd]
      simp [hm, hpd]
  have hb : Summable b := by
    apply ((summable_liuBaseDeviation_bound.mul_left 12).subtype Nat.Prime).congr
    intro p
    simp [b, Function.comp_apply, div_eq_mul_inv, mul_comm]
  apply Summable.of_nonneg_of_le
    (fun p => ?_) (fun p => ?_) (hd.add hb)
  · exact liuSelbergAbsPrimeDeviation_nonneg_core hNeven p
  · rw [liuSelbergAbsPrimeDeviation,
      tsum_abs_liuSelbergCorrection_prime_pow hNeven p.2]
    by_cases hpdvd : (p : ℕ) ∣ N
    · simp only [ite_eq_left hpdvd, d, b]
      have hbnonneg :
          (0 : ℝ) ≤ 12 / (((p : ℕ) : ℝ) - 1) ^ 2 := by positivity
      linarith
    · simp only [ite_eq_right hpdvd, d, b, zero_add]
      have hp2 : 2 < (p : ℕ) := by
        have hpne : (p : ℕ) ≠ 2 := by
          intro heq
          apply hpdvd
          rw [heq]
          exact hNeven.two_dvd
        have := p.2.two_le
        omega
      have hpR : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.pos
      have hpR1 : (0 : ℝ) < ((p : ℕ) : ℝ) - 1 := by
        have : (1 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < (p : ℕ))
        linarith
      have hpR2 : (0 : ℝ) < ((p : ℕ) : ℝ) - 2 := by
        have : (2 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast hp2
        linarith
      rw [show 1 + 3 / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 2)) - 1 =
        3 / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 2)) by ring]
      rw [div_le_div_iff₀ (mul_pos hpR hpR2) (sq_pos_of_pos hpR1)]
      have hpR3 : (3 : ℝ) ≤ (p : ℕ) := by
        exact_mod_cast (Nat.succ_le_iff.mpr hp2)
      nlinarith [sq_nonneg (((p : ℕ) : ℝ) - 3)]

private theorem wu111_summable_norm_of_summable_prime_deviation
    (f : ℕ → ℝ) (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    (hfmul : ∀ {m n : ℕ}, m.Coprime n → f (m * n) = f m * f n)
    (hlocal : ∀ {p : ℕ}, p.Prime → Summable (fun e : ℕ => ‖f (p ^ e)‖))
    (hdev : Summable (fun p : Nat.Primes => (∑' e : ℕ, ‖f (p ^ e)‖) - 1))
    (hdev_nonneg : ∀ p : Nat.Primes, 0 ≤ (∑' e : ℕ, ‖f (p ^ e)‖) - 1) :
    Summable (fun d : ℕ => ‖f d‖) := by
  classical
  have hmult :
      Multipliable (fun p : Nat.Primes => ∑' e : ℕ, ‖f ((p : ℕ) ^ e)‖) := by
    simpa only [add_sub_cancel] using
      Real.multipliable_one_add_of_summable hdev
  refine summable_of_sum_range_le
    (c := ∏' p : Nat.Primes, ∑' e : ℕ, ‖f ((p : ℕ) ^ e)‖)
    (fun _ => norm_nonneg _) fun z => ?_
  have hnorm1 : ‖f 1‖ = 1 := by simp [hf1]
  have hnorm_mul : ∀ {m n : ℕ}, m.Coprime n →
      ‖f (m * n)‖ = ‖f m‖ * ‖f n‖ := by
    intro m n hmn
    rw [hfmul hmn, norm_mul]
  have hsmooth :=
    EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
      (f := fun n => ‖f n‖) hnorm1 hnorm_mul (by
        intro p hp
        simpa only [norm_norm] using hlocal hp) z
  have hsind :
      Summable (z.smoothNumbers.indicator fun n => ‖f n‖) := by
    apply summable_subtype_iff_indicator.mp
    change Summable (fun n : z.smoothNumbers => ‖f (n : ℕ)‖)
    simpa only [norm_norm] using hsmooth.1
  calc
    ∑ n ∈ Finset.range z, ‖f n‖ =
        ∑ n ∈ Finset.range z,
          z.smoothNumbers.indicator (fun n => ‖f n‖) n := by
            apply sum_congr rfl
            intro n hn
            by_cases hn0 : n = 0
            · subst n
              simp [Set.indicator, hf0]
            · rw [Set.indicator_of_mem
                (Nat.mem_smoothNumbers_of_lt (Nat.pos_of_ne_zero hn0)
                  (Finset.mem_range.mp hn))]
    _ ≤ ∑' n : ℕ, z.smoothNumbers.indicator (fun n => ‖f n‖) n :=
      hsind.sum_le_tsum _ (fun n _ => by
        by_cases hn : n ∈ z.smoothNumbers <;> simp [Set.indicator, hn])
    _ = ∑' n : z.smoothNumbers, ‖f n‖ := (wu111_wuSubtypeSumLiuSelbergCorrectionEuler _ _).symm
    _ = ∏ p ∈ z.primesBelow, ∑' e : ℕ, ‖f (p ^ e)‖ := by
      simpa only using hsmooth.2.tsum_eq
    _ ≤ ∏' p : Nat.Primes, ∑' e : ℕ, ‖f ((p : ℕ) ^ e)‖ := by
      let e : z.primesBelow ↪ Nat.Primes :=
        ⟨fun p => ⟨p.1, Nat.prime_of_mem_primesBelow p.2⟩, by
          intro a b hab
          apply Subtype.ext
          exact congrArg (fun q : Nat.Primes => (q : ℕ)) hab⟩
      let S : Finset Nat.Primes := z.primesBelow.attach.map e
      have hprod :
          (∏ p ∈ z.primesBelow, ∑' k : ℕ, ‖f (p ^ k)‖) =
            ∏ p ∈ S, ∑' k : ℕ, ‖f ((p : ℕ) ^ k)‖ := by
        refine Finset.prod_bij (fun p hp => e ⟨p, hp⟩) ?_ ?_ ?_ ?_
        · intro p hp
          simp [S]
        · intro a ha b hb hab
          exact congrArg (fun q : Nat.Primes => (q : ℕ)) hab
        · intro p hp
          dsimp only [S] at hp
          obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
          exact ⟨q.1, q.2, rfl⟩
        · intro p hp
          rfl
      rw [hprod]
      exact ge_of_tendsto hmult.hasProd (Filter.eventually_atTop.mpr
        ⟨S, fun T hST =>
          Finset.prod_le_prod_of_subset_of_one_le₀ hST
            (fun p _ => by linarith [hdev_nonneg p])
            (fun p _ _ => by linarith [hdev_nonneg p])⟩)

theorem summable_norm_liuSelbergCorrection
    {N : ℕ} (hNeven : Even N) (hN : 0 < N) :
    Summable (fun d : ℕ => ‖liuSelbergCorrection N d‖) := by
  apply wu111_summable_norm_of_summable_prime_deviation (liuSelbergCorrection N)
    (by simp) (by simp)
    (fun {_ _} hmn => (liuSelbergCorrection_isMultiplicative N).map_mul_of_coprime hmn)
  · intro p hp
    simpa only [Real.norm_eq_abs] using
      summable_abs_liuSelbergCorrection_prime_pow N hp
  · simp only [Real.norm_eq_abs]
    exact summable_liuSelbergAbsPrimeDeviation hNeven hN
  · intro p
    simp only [Real.norm_eq_abs]
    exact liuSelbergAbsPrimeDeviation_nonneg_core hNeven p

theorem summable_abs_liuSelbergCorrection
    {N : ℕ} (hNeven : Even N) (hN : 0 < N) :
    Summable (fun d : ℕ => |liuSelbergCorrection N d|) := by
  simpa only [Real.norm_eq_abs] using
    summable_norm_liuSelbergCorrection hNeven hN

private theorem wu111_summable_abs_liuSelbergCorrection_mul_fourthRoot
    {N : ℕ} (hNeven : Even N) (hN : 0 < N) :
    Summable (fun d : ℕ =>
      |liuSelbergCorrection N d| * Real.sqrt (Real.sqrt d)) := by
  classical
  let f : ℕ → ℝ :=
    fun d => |liuSelbergCorrection N d| * Real.sqrt (Real.sqrt d)
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = 1 := by simp [f, liuSelbergCorrection_one]
  have hfmul : ∀ {m n : ℕ}, m.Coprime n → f (m * n) = f m * f n := by
    intro m n hmn
    simp only [f, (liuSelbergCorrection_isMultiplicative N).map_mul_of_coprime hmn,
      abs_mul, Nat.cast_mul]
    rw [Real.sqrt_mul (Nat.cast_nonneg m),
      Real.sqrt_mul (Real.sqrt_nonneg (m : ℝ))]
    ring
  have hlocal : ∀ {p : ℕ}, p.Prime →
      Summable (fun e : ℕ => ‖f (p ^ e)‖) := by
    intro p hp
    by_cases hpn : p ∣ N
    · apply summable_of_ne_finset_zero (s := Finset.range 2)
      intro e he
      have he2 : 2 ≤ e := Nat.le_of_not_gt (by simpa using he)
      simp only [f]
      rw [liuSelbergCorrection_prime_pow_eq_zero_of_dvd hp hpn he2]
      simp
    · apply summable_of_ne_finset_zero (s := Finset.range 3)
      intro e he
      have he3 : 3 ≤ e := Nat.le_of_not_gt (by simpa using he)
      simp only [f]
      rw [liuSelbergCorrection_prime_pow_eq_zero_of_not_dvd hp hpn he3]
      simp
  have hdev_eq (p : Nat.Primes) :
      (∑' e : ℕ, ‖f ((p : ℕ) ^ e)‖) - 1 =
        if (p : ℕ) ∣ N then ‖f p‖ else ‖f p‖ + ‖f ((p : ℕ) ^ 2)‖ := by
    by_cases hpn : (p : ℕ) ∣ N
    · rw [ite_eq_left hpn, tsum_eq_sum (s := Finset.range 2)]
      · simp [Finset.sum_range_succ, hf1]
      · intro e he
        have he2 : 2 ≤ e := Nat.le_of_not_gt (by simpa using he)
        simp only [f]
        rw [liuSelbergCorrection_prime_pow_eq_zero_of_dvd p.2 hpn he2]
        simp
    · rw [ite_eq_right hpn, tsum_eq_sum (s := Finset.range 3)]
      · simp [Finset.sum_range_succ, hf1]
        ring
      · intro e he
        have he3 : 3 ≤ e := Nat.le_of_not_gt (by simpa using he)
        simp only [f]
        rw [liuSelbergCorrection_prime_pow_eq_zero_of_not_dvd p.2 hpn he3]
        simp
  let a : Nat.Primes → ℝ :=
    fun p => if (p : ℕ) ∣ N then ‖f p‖ else 0
  let b : Nat.Primes → ℝ :=
    fun p => 9 * (((p : ℕ) : ℝ) * Real.sqrt (p : ℕ))⁻¹
  have ha : Summable a := by
    let aNat : ℕ → ℝ :=
      fun p => if p ∈ N.primeFactors then ‖f p‖ else 0
    have haNat : Summable aNat := by
      apply summable_of_ne_finset_zero (s := N.primeFactors)
      intro p hp
      simp only [aNat, ite_eq_right hp]
    apply (haNat.subtype Nat.Prime).congr
    intro p
    simp only [Function.comp_apply, aNat, a]
    by_cases hpd : (p : ℕ) ∣ N
    · have hm : (p : ℕ) ∈ N.primeFactors := by
        rw [Nat.mem_primeFactors]
        exact ⟨p.2, hpd, hN.ne'⟩
      simp [hm, hpd]
    · have hm : (p : ℕ) ∉ N.primeFactors := by
        simp [Nat.mem_primeFactors, hpd]
      simp [hm, hpd]
  have hb : Summable b := by
    have hs :
        Summable (fun n : ℕ => (((n : ℝ) ^ (3 / 2 : ℝ))⁻¹)) :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    apply ((hs.mul_left 9).subtype Nat.Prime).congr
    intro p
    have hpR : (0 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.pos
    simp only [Function.comp_apply, b, Real.sqrt_eq_rpow]
    congr 2
    calc
      (p : ℝ) ^ (3 / 2 : ℝ) = (p : ℝ) ^ (1 + 1 / 2 : ℝ) := by norm_num
      _ = (p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_add hpR 1 (1 / 2)
      _ = (p : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
  have hdev_nonneg (p : Nat.Primes) :
      0 ≤ (∑' e : ℕ, ‖f ((p : ℕ) ^ e)‖) - 1 := by
    rw [hdev_eq]
    split_ifs <;> positivity
  have hdev_le (p : Nat.Primes) :
      (∑' e : ℕ, ‖f ((p : ℕ) ^ e)‖) - 1 ≤ a p + b p := by
    rw [hdev_eq]
    by_cases hpd : (p : ℕ) ∣ N
    · simp [a, b, hpd]
      positivity
    · simp only [a, hpd, ite_false, zero_add]
      have hp2 : 2 < (p : ℕ) := by
        have hpne : (p : ℕ) ≠ 2 := by
          intro heq
          have : (p : ℕ) ∣ N := by
            rw [heq]
            exact hNeven.two_dvd
          exact hpd this
        exact lt_of_le_of_ne p.2.two_le hpne.symm
      let P : ℝ := (p : ℕ)
      let s : ℝ := Real.sqrt P
      let r : ℝ := Real.sqrt s
      have hpR : 0 < P := by
        dsimp only [P]
        exact_mod_cast p.2.pos
      have hpR2 : 0 < P - 2 := by
        dsimp only [P]
        exact sub_pos.mpr (by exact_mod_cast hp2)
      have hs0 : 0 ≤ s := Real.sqrt_nonneg _
      have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr (by
        dsimp only [P]
        exact_mod_cast p.2.one_lt.le)
      have hs_sq : s ^ 2 = P := Real.sq_sqrt hpR.le
      have hr0 : 0 ≤ r := Real.sqrt_nonneg _
      have hr_sq : r ^ 2 = s := Real.sq_sqrt hs0
      have hrle : r ≤ s := by nlinarith [sq_nonneg (s - r)]
      have hden : 0 < P * (P - 2) := mul_pos hpR hpR2
      have hspos : 0 < s := lt_of_lt_of_le (by norm_num) hs1
      have hfp : ‖f (p : ℕ)‖ = 2 / (P * (P - 2)) * r := by
        simp only [f, liuSelbergCorrection_prime_of_not_dvd hNeven p.2 hpd,
          Real.norm_eq_abs, abs_mul, abs_abs, abs_div]
        norm_num
        rw [abs_of_pos hpR2, abs_of_nonneg hr0]
      have hfp2 : ‖f ((p : ℕ) ^ 2)‖ = 1 / (P * (P - 2)) * s := by
        simp only [f, liuSelbergCorrection_prime_sq_of_not_dvd p.2 hpd,
          Real.norm_eq_abs, abs_mul, abs_abs, abs_div]
        norm_num
        rw [abs_of_pos hpR2, abs_of_nonneg hs0]
      rw [hfp, hfp2]
      change 2 / (P * (P - 2)) * r + 1 / (P * (P - 2)) * s ≤
        9 * (P * s)⁻¹
      rw [show 2 / (P * (P - 2)) * r + 1 / (P * (P - 2)) * s =
        (2 * r + s) / (P * (P - 2)) by field_simp]
      rw [show 9 * (P * s)⁻¹ = 9 / (P * s) by simp [div_eq_mul_inv]]
      rw [div_le_div_iff₀ hden (mul_pos hpR hspos)]
      have hnum : 2 * r + s ≤ 3 * s := by linarith
      have hmul := mul_le_mul_of_nonneg_right hnum (mul_nonneg hpR.le hs0)
      have hp3 : (3 : ℝ) ≤ P := by
        dsimp only [P]
        exact_mod_cast (Nat.succ_le_iff.mpr hp2)
      nlinarith [sq_nonneg P]
  have hdev : Summable
      (fun p : Nat.Primes => (∑' e : ℕ, ‖f ((p : ℕ) ^ e)‖) - 1) :=
    Summable.of_nonneg_of_le hdev_nonneg hdev_le (ha.add hb)
  have hf := wu111_summable_norm_of_summable_prime_deviation
    f hf0 hf1 hfmul hlocal hdev hdev_nonneg
  simpa only [f, Real.norm_eq_abs, abs_mul, abs_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)] using hf

theorem summable_abs_liuSelbergCorrection_mul_log
    {N : ℕ} (hNeven : Even N) (hN : 0 < N) :
    Summable (fun d : ℕ => |liuSelbergCorrection N d| * Real.log (2 * d)) := by
  have hroot (d : ℕ) :
      Real.sqrt (Real.sqrt d) = (d : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (Nat.cast_nonneg d)]
    norm_num
  have hmajorant :
      Summable (fun d : ℕ =>
        Real.log 2 * |liuSelbergCorrection N d| +
          4 * (|liuSelbergCorrection N d| * Real.sqrt (Real.sqrt d))) :=
    ((summable_abs_liuSelbergCorrection hNeven hN).mul_left (Real.log 2)).add
      ((wu111_summable_abs_liuSelbergCorrection_mul_fourthRoot hNeven hN).mul_left 4)
  apply Summable.of_nonneg_of_le
    (fun d => mul_nonneg (abs_nonneg _) (by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        Real.log_natCast_nonneg (2 * d)))
    (fun d => ?_) hmajorant
  by_cases hd : d = 0
  · subst d
    simp
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hlog :
      Real.log (d : ℝ) ≤ 4 * Real.sqrt (Real.sqrt d) := by
    have h := Real.log_natCast_le_rpow_div d (by norm_num : (0 : ℝ) < 1 / 4)
    rw [← hroot] at h
    simpa [div_eq_mul_inv, mul_comm] using h
  rw [Real.log_mul (by norm_num) hdR]
  have := mul_le_mul_of_nonneg_left hlog (abs_nonneg (liuSelbergCorrection N d))
  nlinarith

theorem liuSelbergCorrection_finiteEulerProduct
    {N z : ℕ} (hNeven : Even N) (hz : 2 ≤ z) :
    (∏ p ∈ (z + 1).primesBelow,
        ∑' e : ℕ, liuSelbergCorrection N (p ^ e)) =
      1 / (2 * liuSingularSeriesTruncated N z) := by
  rw [show (z + 1).primesBelow =
      (Finset.range (z + 1)).filter Nat.Prime by rfl]
  calc
    ∏ p ∈ (Finset.range (z + 1)).filter Nat.Prime,
        ∑' e : ℕ, liuSelbergCorrection N (p ^ e) =
      ∏ p ∈ (Finset.range (z + 1)).filter Nat.Prime,
        (localFactor p N)⁻¹ := by
          apply prod_congr rfl
          intro p hp
          exact tsum_liuSelbergCorrection_prime_pow_eq_localFactor_inv
            hNeven (Finset.mem_filter.mp hp).2
    _ = (singularSeriesTruncated N z)⁻¹ := by
      rw [Finset.prod_inv_distrib]
      rfl
    _ = 1 / (2 * liuSingularSeriesTruncated N z) := by
      rw [singularSeriesTruncated_eq_two_mul_liuSingularSeriesTruncated
        N z hNeven hz]
      simp [div_eq_mul_inv]

theorem tsum_liuSelbergCorrection
    {N : ℕ} (hNeven : Even N) (hN : 0 < N) :
    (∑' d : ℕ, liuSelbergCorrection N d) =
      1 / (2 * liuSingularSeries N) := by
  have hs := summable_norm_liuSelbergCorrection hNeven hN
  have heuler :=
    (liuSelbergCorrection_isMultiplicative N).eulerProduct hs
  have heuler' :
      Filter.Tendsto
        (fun z : ℕ => ∏ p ∈ (z + 1).primesBelow,
          ∑' e : ℕ, liuSelbergCorrection N (p ^ e))
        Filter.atTop (nhds (∑' d : ℕ, liuSelbergCorrection N d)) :=
    heuler.comp (Filter.tendsto_add_atTop_nat 1)
  have hsing :
      Filter.Tendsto (fun z : ℕ => 1 / (2 * liuSingularSeriesTruncated N z))
        Filter.atTop (nhds (1 / (2 * liuSingularSeries N))) := by
    have hmul :
        Filter.Tendsto
          (fun z : ℕ => (2 : ℝ) * liuSingularSeriesTruncated N z)
          Filter.atTop (nhds ((2 : ℝ) * liuSingularSeries N)) :=
      tendsto_const_nhds.mul (tendsto_liuSingularSeriesTruncated N hN)
    simpa only [one_div] using hmul.inv₀
      (mul_ne_zero (by norm_num) (ne_of_gt (liuSingularSeries_pos N)))
  apply tendsto_nhds_unique heuler'
  apply hsing.congr'
  filter_upwards [Filter.eventually_ge_atTop 2] with z hz
  exact (liuSelbergCorrection_finiteEulerProduct hNeven hz).symm

end MathlibNt.SieveTheory.LiuWeight

end

section

-- Source: MathlibNt.SieveTheory.Distribution.LiuPan.LiuPanPrimePowerCorrection

open scoped BigOperators

namespace MathlibNt.SieveTheory.LiuWeight

open Filter Finset

open AnalyticNumberTheory.Sieve

open ArithmeticFunction

noncomputable def globalPrimePowerCorrection (y : ℕ) : ℝ :=
  ∑ n ∈ range (y + 1), if n.Prime then 0 else Λ n / Real.log (n : ℝ)

private theorem wu155_globalPrimePowerCorrection_term_le (n : ℕ) :
    (if n.Prime then 0 else Λ n / Real.log (n : ℝ)) ≤
      (if n.Prime then 0 else Λ n / Real.log 2) := by
  by_cases hp : n.Prime
  · simp [hp]
  simp only [hp, ite_false]
  by_cases hΛ : Λ n = 0
  · simp [hΛ]
  have hn : 2 ≤ n := IsPrimePow.two_le (vonMangoldt_ne_zero_iff.mp hΛ)
  exact div_le_div_of_nonneg_left vonMangoldt_nonneg (Real.log_pos one_lt_two)
    (Real.log_le_log (by norm_num) (by exact_mod_cast hn))

private theorem wu155_sum_not_prime_vonMangoldt_eq_psi_sub_theta (y : ℕ) :
    (∑ n ∈ range (y + 1), if n.Prime then 0 else Λ n) =
      Chebyshev.psi y - Chebyshev.theta y := by
  have h := Chebyshev.psi_sub_theta_eq_sum_not_prime (y : ℝ)
  rw [Nat.floor_natCast] at h
  rw [h, Nat.range_succ_eq_Icc_zero]
  rw [← add_sum_Ioc_eq_sum_Icc (Nat.zero_le y)]
  simp [sum_filter]

theorem globalPrimePowerCorrection_le_psi_sub_theta (y : ℕ) :
    globalPrimePowerCorrection y ≤
      (Chebyshev.psi y - Chebyshev.theta y) / Real.log 2 := by
  unfold globalPrimePowerCorrection
  calc
    (∑ n ∈ range (y + 1), if n.Prime then 0 else
        Λ n / Real.log (n : ℝ)) ≤
        ∑ n ∈ range (y + 1), if n.Prime then 0 else Λ n / Real.log 2 := by
      apply sum_le_sum
      intro n hn
      exact wu155_globalPrimePowerCorrection_term_le n
    _ = (∑ n ∈ range (y + 1), if n.Prime then 0 else Λ n) / Real.log 2 := by
      rw [sum_div]
      apply sum_congr rfl
      intro n hn
      by_cases hp : n.Prime <;> simp [hp]
    _ = (Chebyshev.psi y - Chebyshev.theta y) / Real.log 2 := by
      rw [wu155_sum_not_prime_vonMangoldt_eq_psi_sub_theta]

theorem exists_globalPrimePowerCorrection_le_sqrt :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℕ,
      globalPrimePowerCorrection y ≤ C * Real.sqrt y := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let D := max C 0 / Real.log 2
  refine ⟨D,
    div_nonneg (le_max_right C 0) (le_of_lt (Real.log_pos one_lt_two)), ?_⟩
  intro y
  calc
    globalPrimePowerCorrection y ≤
        (Chebyshev.psi y - Chebyshev.theta y) / Real.log 2 :=
      globalPrimePowerCorrection_le_psi_sub_theta y
    _ ≤ (max C 0 * Real.sqrt y) / Real.log 2 := by
      apply (div_le_div_iff_of_pos_right (Real.log_pos one_lt_two)).2
      exact (hC (y : ℝ)).trans
        (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.sqrt_nonneg _))
    _ = D * Real.sqrt y := by
      dsimp [D]
      ring

end MathlibNt.SieveTheory.LiuWeight

end

section

-- Source: Hf4QuadModelRadical

noncomputable section

namespace Hf4Quad

theorem Model.radical : Model (fun _ => TerminalE.radical)
    ⟨(7745966692415/2000000000000),0,0,0⟩ (1/2000000000000) := by
  intro x _
  simp only [Cubic.eval,zero_mul,add_zero]
  apply abs_le.mpr
  constructor <;> linarith only [Hf4Target.radical_bounds.1,Hf4Target.radical_bounds.2]

end Hf4Quad

end

end
