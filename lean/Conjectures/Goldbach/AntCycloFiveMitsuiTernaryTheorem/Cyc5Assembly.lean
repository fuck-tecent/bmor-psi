import Mathlib
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Arithmetic
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Torus
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Shared
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5MajorArcs
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5MinorArcs

/-!
# Circle-Method Assembly for Mitsui's Ternary Goldbach Theorem in `Cyc5`

Combines `major_arcs_lower_bound` (`Cyc5MajorArcs`), `minor_arcs_upper_bound` (`Cyc5MinorArcs`),
`exists_primes_of_circle_lower` (`Cyc5Torus`), and `main_of_primary_targets` (`Cyc5Arithmetic`)
to prove `mitsui_ternary_of_box_siegel_walfisz`.
-/

namespace Cyc5Mitsui

open Complex Real Finset MeasureTheory intervalIntegral NumberField

private lemma asm_intervalIntegrable_complex_of_stronglyMeasurable_bounded
    {f : ℝ → ℂ} (hf : StronglyMeasurable f) {B : ℝ} (hbd : ∀ t, ‖f t‖ ≤ B) :
    IntervalIntegrable f volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := B))
    hf.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun t => hbd t

/-- Additivity of a 4D iterated interval integral over `[0, 1]^4` for bounded
strongly measurable complex functions. -/
private lemma asm_iterated_integral4_add
    {F G1 G2 : ℝ × ℝ × ℝ × ℝ → ℂ}
    (hG1m : StronglyMeasurable G1) (hG2m : StronglyMeasurable G2)
    {B : ℝ} (hB : 0 ≤ B)
    (hG1bd : ∀ p, ‖G1 p‖ ≤ B) (hG2bd : ∀ p, ‖G2 p‖ ≤ B)
    (hadd : ∀ p, F p = G1 p + G2 p) :
    (∫ t0 in (0 : ℝ)..1, ∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1, ∫ t3 in (0 : ℝ)..1,
      F (t0, t1, t2, t3)) =
    (∫ t0 in (0 : ℝ)..1, ∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1, ∫ t3 in (0 : ℝ)..1,
      G1 (t0, t1, t2, t3)) +
    (∫ t0 in (0 : ℝ)..1, ∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1, ∫ t3 in (0 : ℝ)..1,
      G2 (t0, t1, t2, t3)) := by
  let F3 : (ℝ × ℝ × ℝ) × ℝ → ℂ := fun q => F (q.1.1, q.1.2.1, q.1.2.2, q.2)
  let G13 : (ℝ × ℝ × ℝ) × ℝ → ℂ := fun q => G1 (q.1.1, q.1.2.1, q.1.2.2, q.2)
  let G23 : (ℝ × ℝ × ℝ) × ℝ → ℂ := fun q => G2 (q.1.1, q.1.2.1, q.1.2.2, q.2)
  have hm3 : Measurable (fun q : (ℝ × ℝ × ℝ) × ℝ => (q.1.1, q.1.2.1, q.1.2.2, q.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk (measurable_fst.snd.snd.prodMk measurable_snd))
  have hG13m : StronglyMeasurable G13 := hG1m.comp_measurable hm3
  have hG23m : StronglyMeasurable G23 := hG2m.comp_measurable hm3
  obtain ⟨hI31m, hI31b⟩ := min_stronglyMeasurable_intervalIntegral_01 hG13m hB (fun x t => hG1bd _)
  obtain ⟨hI32m, hI32b⟩ := min_stronglyMeasurable_intervalIntegral_01 hG23m hB (fun x t => hG2bd _)
  have hI3eq : ∀ x : ℝ × ℝ × ℝ,
      (∫ t3 in (0 : ℝ)..1, F3 (x, t3)) =
      (∫ t3 in (0 : ℝ)..1, G13 (x, t3)) + (∫ t3 in (0 : ℝ)..1, G23 (x, t3)) := by
    intro x
    have hcongr : ∫ t3 in (0 : ℝ)..1, F3 (x, t3) =
        ∫ t3 in (0 : ℝ)..1, (G13 (x, t3) + G23 (x, t3)) :=
      intervalIntegral.integral_congr fun t _ => hadd _
    rw [hcongr]
    exact intervalIntegral.integral_add
      (asm_intervalIntegrable_complex_of_stronglyMeasurable_bounded
        (hG13m.comp_measurable (measurable_const.prodMk measurable_id)) (fun _ => hG1bd _))
      (asm_intervalIntegrable_complex_of_stronglyMeasurable_bounded
        (hG23m.comp_measurable (measurable_const.prodMk measurable_id)) (fun _ => hG2bd _))
  let F2 : (ℝ × ℝ) × ℝ → ℂ := fun q => ∫ t3 in (0 : ℝ)..1, F3 ((q.1.1, q.1.2, q.2), t3)
  let G12 : (ℝ × ℝ) × ℝ → ℂ := fun q => ∫ t3 in (0 : ℝ)..1, G13 ((q.1.1, q.1.2, q.2), t3)
  let G22 : (ℝ × ℝ) × ℝ → ℂ := fun q => ∫ t3 in (0 : ℝ)..1, G23 ((q.1.1, q.1.2, q.2), t3)
  have hm2 : Measurable (fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2, q.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have hG12m : StronglyMeasurable G12 := hI31m.comp_measurable hm2
  have hG22m : StronglyMeasurable G22 := hI32m.comp_measurable hm2
  obtain ⟨hI21m, hI21b⟩ := min_stronglyMeasurable_intervalIntegral_01 hG12m hB (fun x t => hI31b _)
  obtain ⟨hI22m, hI22b⟩ := min_stronglyMeasurable_intervalIntegral_01 hG22m hB (fun x t => hI32b _)
  have hI2eq : ∀ x : ℝ × ℝ,
      (∫ t2 in (0 : ℝ)..1, F2 (x, t2)) =
      (∫ t2 in (0 : ℝ)..1, G12 (x, t2)) + (∫ t2 in (0 : ℝ)..1, G22 (x, t2)) := by
    intro x
    have hcongr : ∫ t2 in (0 : ℝ)..1, F2 (x, t2) =
        ∫ t2 in (0 : ℝ)..1, (G12 (x, t2) + G22 (x, t2)) :=
      intervalIntegral.integral_congr fun t _ => hI3eq _
    rw [hcongr]
    exact intervalIntegral.integral_add
      (asm_intervalIntegrable_complex_of_stronglyMeasurable_bounded
        (hG12m.comp_measurable (measurable_const.prodMk measurable_id)) (fun _ => hI31b _))
      (asm_intervalIntegrable_complex_of_stronglyMeasurable_bounded
        (hG22m.comp_measurable (measurable_const.prodMk measurable_id)) (fun _ => hI32b _))
  let F1 : ℝ × ℝ → ℂ := fun q => ∫ t2 in (0 : ℝ)..1, F2 ((q.1, q.2), t2)
  let G11 : ℝ × ℝ → ℂ := fun q => ∫ t2 in (0 : ℝ)..1, G12 ((q.1, q.2), t2)
  let G21 : ℝ × ℝ → ℂ := fun q => ∫ t2 in (0 : ℝ)..1, G22 ((q.1, q.2), t2)
  have hG11m : StronglyMeasurable G11 := hI21m.comp_measurable (measurable_fst.prodMk measurable_snd)
  have hG21m : StronglyMeasurable G21 := hI22m.comp_measurable (measurable_fst.prodMk measurable_snd)
  obtain ⟨hI11m, hI11b⟩ := min_stronglyMeasurable_intervalIntegral_01 hG11m hB (fun x t => hI21b _)
  obtain ⟨hI12m, hI12b⟩ := min_stronglyMeasurable_intervalIntegral_01 hG21m hB (fun x t => hI22b _)
  have hI1eq : ∀ t0 : ℝ,
      (∫ t1 in (0 : ℝ)..1, F1 (t0, t1)) =
      (∫ t1 in (0 : ℝ)..1, G11 (t0, t1)) + (∫ t1 in (0 : ℝ)..1, G21 (t0, t1)) := by
    intro t0
    have hcongr : ∫ t1 in (0 : ℝ)..1, F1 (t0, t1) =
        ∫ t1 in (0 : ℝ)..1, (G11 (t0, t1) + G21 (t0, t1)) :=
      intervalIntegral.integral_congr fun t _ => hI2eq _
    rw [hcongr]
    exact intervalIntegral.integral_add
      (asm_intervalIntegrable_complex_of_stronglyMeasurable_bounded
        (hG11m.comp_measurable (measurable_const.prodMk measurable_id)) (fun _ => hI21b _))
      (asm_intervalIntegrable_complex_of_stronglyMeasurable_bounded
        (hG21m.comp_measurable (measurable_const.prodMk measurable_id)) (fun _ => hI22b _))
  have hcongr0 :
      (∫ t0 in (0 : ℝ)..1, ∫ t1 in (0 : ℝ)..1, F1 (t0, t1)) =
      (∫ t0 in (0 : ℝ)..1,
        ((∫ t1 in (0 : ℝ)..1, G11 (t0, t1)) + (∫ t1 in (0 : ℝ)..1, G21 (t0, t1)))) :=
    intervalIntegral.integral_congr fun t0 _ => hI1eq t0
  change (∫ t0 in (0 : ℝ)..1, ∫ t1 in (0 : ℝ)..1, F1 (t0, t1)) =
    (∫ t0 in (0 : ℝ)..1, ∫ t1 in (0 : ℝ)..1, G11 (t0, t1)) +
    (∫ t0 in (0 : ℝ)..1, ∫ t1 in (0 : ℝ)..1, G21 (t0, t1))
  rw [hcongr0]
  exact intervalIntegral.integral_add
    (asm_intervalIntegrable_complex_of_stronglyMeasurable_bounded hI11m hI11b)
    (asm_intervalIntegrable_complex_of_stronglyMeasurable_bounded hI12m hI12b)

/-- Elementary asymptotic bound: `(log N + 1)^4 < c * sqrt N` for all sufficiently large `N`. -/
private lemma asm_exists_prime_power_dom (c : ℝ) (hc : 0 < c) :
    ∃ N1 : ℕ, 10 ^ 8 ≤ N1 ∧
      ∀ N : ℕ, N1 ≤ N →
        6000000 * (N : ℝ) * Real.sqrt (N : ℝ) * (Real.log (N : ℝ) + 1) ^ 4 <
          c * (N : ℝ) ^ 2 := by
  have h_ev : Filter.Tendsto
      (fun x : ℝ => (Real.log x + 1) ^ 4 / Real.sqrt x) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 8 : ℝ)) Filter.atTop (nhds 0) :=
      isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8) |>.tendsto_div_nhds_zero
    have h2 : Filter.Tendsto (fun x : ℝ => (1 : ℝ) / x ^ (1 / 8 : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8))
    have hsum : Filter.Tendsto (fun x : ℝ => (Real.log x + 1) / x ^ (1 / 8 : ℝ)) Filter.atTop (nhds 0) := by
      have hadd := h1.add h2
      simp only [add_zero] at hadd
      refine hadd.congr (fun x => ?_)
      ring
    have hpow : Filter.Tendsto (fun x : ℝ => ((Real.log x + 1) / x ^ (1 / 8 : ℝ)) ^ 4) Filter.atTop (nhds 0) := by
      simpa using hsum.pow 4
    refine hpow.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    rw [div_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (x ^ (1 / 8 : ℝ)) 4, ← Real.rpow_mul hx.le]
    norm_num
  have hlt := h_ev.eventually (gt_mem_nhds (div_pos hc (by norm_num : (0 : ℝ) < 6000000)))
  rw [Filter.eventually_atTop] at hlt
  obtain ⟨X0, hX0⟩ := hlt
  refine ⟨max (10 ^ 8) (Nat.ceil X0 + 1), le_max_left _ _, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hgeX : X0 ≤ (N : ℝ) := by
    have h1 : Nat.ceil X0 ≤ N := le_trans (by omega) (le_trans (le_max_right _ _) hN)
    exact (Nat.le_ceil X0).trans (by exact_mod_cast h1)
  have hbound : (Real.log (N : ℝ) + 1) ^ 4 / Real.sqrt (N : ℝ) < c / 6000000 := hX0 (N : ℝ) hgeX
  have hbound' : 6000000 * (Real.log (N : ℝ) + 1) ^ 4 < c * Real.sqrt (N : ℝ) := by
    rw [div_lt_div_iff₀ hsqrt_pos (by norm_num)] at hbound
    linarith
  have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
  calc 6000000 * (N : ℝ) * Real.sqrt (N : ℝ) * (Real.log (N : ℝ) + 1) ^ 4
      = (N : ℝ) * Real.sqrt (N : ℝ) * (6000000 * (Real.log (N : ℝ) + 1) ^ 4) := by ring
    _ < (N : ℝ) * Real.sqrt (N : ℝ) * (c * Real.sqrt (N : ℝ)) :=
        mul_lt_mul_of_pos_left hbound' (mul_pos hNpos hsqrt_pos)
    _ = c * (N : ℝ) * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
    _ = c * (N : ℝ) ^ 2 := by rw [hsq]; ring

/-- Conditional Mitsui ternary Goldbach theorem in `𝒪_{ℚ(ζ₅)}`, given `BoxSiegelWalfiszProp`. -/
theorem mitsui_ternary_of_box_siegel_walfisz (hSW : BoxSiegelWalfiszProp) :
    ∃ N : ℕ,
      ∀ z : NumberField.RingOfIntegers (CyclotomicField 5 ℚ),
        N ≤ (Algebra.norm ℤ z).natAbs →
        ∃ p q r : NumberField.RingOfIntegers (CyclotomicField 5 ℚ),
          Prime p ∧ Prime q ∧ Prime r ∧ p + q + r = z := by
  classical
  apply main_of_primary_targets
  obtain ⟨c_maj, hc_maj, N_maj, hN_maj, hmaj⟩ := major_arcs_lower_bound hSW
  obtain ⟨C_min, hC_min, N_min, hN_min, hmin⟩ := minor_arcs_upper_bound
  obtain ⟨N_pp, hN_pp, hpp⟩ := asm_exists_prime_power_dom (c_maj / 2) (by linarith)
  let N_log : ℕ := Nat.ceil (Real.exp (4 * C_min / c_maj)) + 2
  refine ⟨max (max N_maj N_min) (max N_pp N_log), fun z hz hNz => ?_⟩
  have hN_ge_maj : N_maj ≤ cyc5Norm z :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hNz)
  have hN_ge_min : N_min ≤ cyc5Norm z :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hNz)
  have hN_ge_pp : N_pp ≤ cyc5Norm z :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hNz)
  have hN_ge_log : N_log ≤ cyc5Norm z :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hNz)
  have hN_1e8 : 10 ^ 8 ≤ cyc5Norm z := le_trans hN_maj hN_ge_maj
  have hNpos : (0 : ℝ) < (cyc5Norm z : ℝ) := by exact_mod_cast (by omega : 0 < cyc5Norm z)
  have hlog_gt : 4 * C_min / c_maj < Real.log (cyc5Norm z : ℝ) := by
    have hexp_lt : Real.exp (4 * C_min / c_maj) < (cyc5Norm z : ℝ) := by
      have h1 : (Nat.ceil (Real.exp (4 * C_min / c_maj)) : ℝ) < (N_log : ℝ) := by
        simp only [N_log]; push_cast; linarith
      exact lt_of_le_of_lt (Nat.le_ceil _) (lt_of_lt_of_le h1 (by exact_mod_cast hN_ge_log))
    rw [← Real.log_exp (4 * C_min / c_maj)]
    exact Real.log_lt_log (Real.exp_pos _) hexp_lt
  have hlog_pos : 0 < Real.log (cyc5Norm z : ℝ) := lt_trans (by positivity) hlog_gt
  have hFcont : Continuous (fun p : ℝ × ℝ × ℝ × ℝ =>
      (primeExpSum z p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 3 * e4 (-p.1) (-p.2.1) (-p.2.2.1) (-p.2.2.2) z) := by
    have h1 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => (primeExpSum z p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 3) :=
      (continuous_primeExpSum z).pow 3
    have h2 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => e4 (-p.1) (-p.2.1) (-p.2.2.1) (-p.2.2.2) z) := by
      simpa only [e4_neg_freq] using continuous_e4 (-z)
    exact h1.mul h2
  have hFbd : ∀ p : ℝ × ℝ × ℝ × ℝ,
      ‖(primeExpSum z p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 3 * e4 (-p.1) (-p.2.1) (-p.2.2.1) (-p.2.2.2) z‖ ≤
        (∑ x ∈ primeBox z, cLambda x) ^ 3 := by
    intro p
    rw [norm_mul, norm_pow, norm_e4, mul_one]
    have hS : ‖primeExpSum z p.1 p.2.1 p.2.2.1 p.2.2.2‖ ≤ ∑ x ∈ primeBox z, cLambda x := by
      unfold primeExpSum
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [norm_mul, norm_e4, mul_one, Complex.norm_real, Real.norm_of_nonneg (cLambda_nonneg x)]
    exact pow_le_pow_left₀ (norm_nonneg _) hS 3
  have hBnn : 0 ≤ (∑ x ∈ primeBox z, cLambda x) ^ 3 :=
    pow_nonneg (Finset.sum_nonneg fun x _ => cLambda_nonneg x) 3
  have hSm : MeasurableSet (majorUnion (circleQ z) (circleDelta z)) :=
    measurableSet_majorUnion (circleQ z) (circleDelta z)
  have hsplit := asm_iterated_integral4_add
    (F := fun p => (primeExpSum z p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 3 * e4 (-p.1) (-p.2.1) (-p.2.2.1) (-p.2.2.2) z)
    (G1 := fun p => if p ∈ majorUnion (circleQ z) (circleDelta z)
      then (primeExpSum z p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 3 * e4 (-p.1) (-p.2.1) (-p.2.2.1) (-p.2.2.2) z
      else 0)
    (G2 := fun p => if p ∈ majorUnion (circleQ z) (circleDelta z) then 0
      else (primeExpSum z p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 3 * e4 (-p.1) (-p.2.1) (-p.2.2.1) (-p.2.2.2) z)
    (hFcont.stronglyMeasurable.ite hSm stronglyMeasurable_const)
    (stronglyMeasurable_const.ite hSm hFcont.stronglyMeasurable)
    hBnn
    (fun p => by split_ifs; exact hFbd p; simpa using hBnn)
    (fun p => by split_ifs; simpa using hBnn; exact hFbd p)
    (fun p => by split_ifs <;> simp)
  have hre_split :
      (∫ t0 in (0 : ℝ)..1, ∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1, ∫ t3 in (0 : ℝ)..1,
        (primeExpSum z t0 t1 t2 t3) ^ 3 * e4 (-t0) (-t1) (-t2) (-t3) z).re =
      (∫ t0 in (0 : ℝ)..1, ∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1, ∫ t3 in (0 : ℝ)..1,
        if (t0, t1, t2, t3) ∈ majorUnion (circleQ z) (circleDelta z)
        then (primeExpSum z t0 t1 t2 t3) ^ 3 * e4 (-t0) (-t1) (-t2) (-t3) z
        else 0).re +
      (∫ t0 in (0 : ℝ)..1, ∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1, ∫ t3 in (0 : ℝ)..1,
        if (t0, t1, t2, t3) ∈ majorUnion (circleQ z) (circleDelta z) then 0
        else (primeExpSum z t0 t1 t2 t3) ^ 3 * e4 (-t0) (-t1) (-t2) (-t3) z).re := by
    have h := congrArg Complex.re hsplit
    rw [Complex.add_re] at h
    exact h
  have hmaj_z := hmaj z hz hN_ge_maj
  have hmin_z := hmin z hz hN_ge_min
  have hmin_re : -(C_min * (cyc5Norm z : ℝ) ^ 2 / Real.log (cyc5Norm z : ℝ)) ≤
      (∫ t0 in (0 : ℝ)..1, ∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1, ∫ t3 in (0 : ℝ)..1,
        if (t0, t1, t2, t3) ∈ majorUnion (circleQ z) (circleDelta z) then 0
        else (primeExpSum z t0 t1 t2 t3) ^ 3 * e4 (-t0) (-t1) (-t2) (-t3) z).re := by
    have h1 := Complex.abs_re_le_norm
      (∫ t0 in (0 : ℝ)..1, ∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1, ∫ t3 in (0 : ℝ)..1,
        if (t0, t1, t2, t3) ∈ majorUnion (circleQ z) (circleDelta z) then 0
        else (primeExpSum z t0 t1 t2 t3) ^ 3 * e4 (-t0) (-t1) (-t2) (-t3) z)
    linarith [(abs_le.mp (h1.trans hmin_z)).1]
  have hmin_small : C_min * (cyc5Norm z : ℝ) ^ 2 / Real.log (cyc5Norm z : ℝ) <
      (c_maj / 4) * (cyc5Norm z : ℝ) ^ 2 := by
    rw [div_lt_iff₀ hlog_pos]
    have hmul : C_min < (c_maj / 4) * Real.log (cyc5Norm z : ℝ) := by
      have := (div_lt_iff₀ hc_maj).mp hlog_gt
      linarith
    have hsq_pos : 0 < (cyc5Norm z : ℝ) ^ 2 := sq_pos_of_pos hNpos
    nlinarith
  have hpp_z := hpp (cyc5Norm z) hN_ge_pp
  have hcm_pos : 0 < c_maj * (cyc5Norm z : ℝ) ^ 2 := mul_pos hc_maj (sq_pos_of_pos hNpos)
  apply exists_primes_of_circle_lower hz hN_1e8
  linarith

end Cyc5Mitsui
