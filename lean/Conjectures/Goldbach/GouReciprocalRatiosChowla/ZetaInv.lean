import Mathlib
import Lib.Analytic.PrimeNumberTheorem.LFunctionGrowth

open Complex Real Set Filter Topology MeasureTheory Metric
open scoped BigOperators Classical

namespace GouChowla

noncomputable section

/-- Holomorphic inverse of the Riemann zeta function on `Re s > 1/2` (removable zero at `s = 1`). -/
def invZeta (s : ℂ) : ℂ :=
  if s = 1 then 0 else (riemannZeta s)⁻¹

lemma invZeta_one : invZeta 1 = 0 := by
  simp [invZeta]

lemma invZeta_of_ne_one {s : ℂ} (hs : s ≠ 1) : invZeta s = (riemannZeta s)⁻¹ := by
  simp [invZeta, hs]

lemma invZeta_conj (s : ℂ) : invZeta (starRingEnd ℂ s) = starRingEnd ℂ (invZeta s) := by
  unfold invZeta
  by_cases hs : s = 1
  · subst hs; simp
  · have hs' : starRingEnd ℂ s ≠ 1 := by
      intro h
      apply hs
      have := congrArg (starRingEnd ℂ) h
      simpa using this
    simp [hs, hs', riemannZeta_conj]

lemma hasSum_moebius_eq_invZeta {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => if n = 0 then (0 : ℂ) else (ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-s))
      (invZeta s) := by
  have hs1 : s ≠ 1 := by intro h; subst h; simp at hs
  rw [invZeta_of_ne_one hs1]
  have hsum := (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs).LSeriesHasSum
  have hmul := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at hmul
  have hL : LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s = (riemannZeta s)⁻¹ := by
    have hne := riemannZeta_ne_zero_of_one_lt_re hs
    exact eq_inv_of_mul_eq_one_right hmul
  rw [← hL]
  refine hsum.congr_fun fun n => ?_
  by_cases hn : n = 0
  · simp [LSeries.term, hn]
  · simp [LSeries.term, hn, cpow_neg, div_eq_mul_inv]

lemma tsum_nat_rpow_neg_le {α : ℝ} (hα : 0 < α) :
    ∑' n : ℕ, (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(1 + α))) ≤ 1 + 1 / α := by
  have hsumm : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(1 + α))) := by
    have h := Real.summable_nat_rpow_inv.mpr (show 1 < 1 + α by linarith)
    refine h.congr fun n => ?_
    by_cases hn : n = 0
    · simp [hn, Real.zero_rpow (by linarith : (1 + α) ≠ 0)]
    · simp only [hn, ↓reduceIte]
      rw [Real.rpow_neg (Nat.cast_nonneg n)]
  have hpart : ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ Finset.range (N + 1), (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(1 + α))) ≤ 1 + 1 / α := by
    intro N hN
    have hstep : ∀ k : ℕ, 2 ≤ k →
        (k : ℝ) ^ (-(1 + α)) ≤ ∫ x in ((k - 1 : ℕ) : ℝ)..(k : ℝ), x ^ (-(1 + α)) := by
      intro k hk
      have hk1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k - 1 by omega)
      have hle : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show k - 1 ≤ k by omega)
      have hcont : ContinuousOn (fun x : ℝ => x ^ (-(1 + α))) (Set.Icc ((k - 1 : ℕ) : ℝ) (k : ℝ)) :=
        ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (by linarith [hx.1])
      have hmono : ∫ _x in ((k - 1 : ℕ) : ℝ)..(k : ℝ), (k : ℝ) ^ (-(1 + α)) ≤
          ∫ x in ((k - 1 : ℕ) : ℝ)..(k : ℝ), x ^ (-(1 + α)) :=
        intervalIntegral.integral_mono_on (μ := volume) hle intervalIntegrable_const
          (hcont.intervalIntegrable_of_Icc hle) fun x hx => by
            have hx0 : 0 < x := by linarith [hx.1]
            have hxk : x ≤ (k : ℝ) := hx.2
            rw [Real.rpow_neg (by positivity), Real.rpow_neg hx0.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hx0 _)
              (Real.rpow_le_rpow hx0.le hxk (by linarith))
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hdiff : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by
        have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        linarith
      rw [hdiff, one_mul] at hmono
      exact hmono
    have hsum_tail : ∑ k ∈ Finset.Icc 2 N, (k : ℝ) ^ (-(1 + α)) ≤
        ∫ x in (1 : ℝ)..(N : ℝ), x ^ (-(1 + α)) := by
      induction N with
      | zero => omega
      | succ m ih =>
        by_cases hm : m = 0
        · subst hm; simp
        · have hm1 : 1 ≤ m := by omega
          have hsplit : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : m + 1 ∉ Finset.Icc 2 m := by simp
          rw [hsplit, Finset.sum_insert hnot]
          have hle1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          have hlem : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
          have hc1 : ContinuousOn (fun x : ℝ => x ^ (-(1 + α))) (Set.Icc 1 (m : ℝ)) :=
            ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (by linarith [hx.1])
          have hc2 : ContinuousOn (fun x : ℝ => x ^ (-(1 + α))) (Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) :=
            ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (by linarith [hx.1])
          have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (hc1.intervalIntegrable_of_Icc hle1) (hc2.intervalIntegrable_of_Icc hlem)
          have hst := hstep (m + 1) (by omega)
          rw [Nat.add_sub_cancel] at hst
          linarith [ih hm1]
    have hint_eval : ∫ x in (1 : ℝ)..(N : ℝ), x ^ (-(1 + α)) ≤ 1 / α := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hne : -(1 + α) ≠ -1 := by linarith
      have h0 : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) (N : ℝ) := by
        rw [Set.uIcc_of_le hN1]; rintro ⟨h1, _⟩; linarith
      rw [integral_rpow (Or.inr ⟨hne, h0⟩)]
      have hrew : -(1 + α) + 1 = -α := by ring
      rw [hrew, Real.one_rpow]
      have hNpos : 0 ≤ (N : ℝ) ^ (-α) := Real.rpow_nonneg (by linarith) _
      have hdiv : ((N : ℝ) ^ (-α) - 1) / (-α) = 1 / α - (N : ℝ) ^ (-α) / α := by
        field_simp [hα.ne']; ring
      rw [hdiv]
      have : 0 ≤ (N : ℝ) ^ (-α) / α := div_nonneg hNpos hα.le
      linarith
    have hdecomp : ∑ n ∈ Finset.range (N + 1), (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(1 + α))) =
        1 + ∑ k ∈ Finset.Icc 2 N, (k : ℝ) ^ (-(1 + α)) := by
      have hU : Finset.range (N + 1) = insert 0 (insert 1 (Finset.Icc 2 N)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hU, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp only [ite_true, zero_add, Nat.one_ne_zero, ite_false, Nat.cast_one, Real.one_rpow]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
      simp [hk0]
    rw [hdecomp]
    linarith
  have ht : Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(1 + α))))
      Filter.atTop (nhds (∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(1 + α)))) :=
    (hsumm.hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
  exact le_of_tendsto ht (Filter.eventually_atTop.mpr ⟨1, hpart⟩)

lemma norm_riemannZeta_le_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s‖ ≤ 1 + 1 / (s.re - 1) := by
  have hα : 0 < s.re - 1 := by linarith
  have hsum := (ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs).LSeriesHasSum
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at hsum
  have hnorm_sum : Summable (fun n : ℕ => ‖LSeries.term (fun k => (ArithmeticFunction.zeta k : ℂ)) s n‖) :=
    (ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs).norm
  have h1 : ‖riemannZeta s‖ ≤ ∑' n : ℕ, ‖LSeries.term (fun k => (ArithmeticFunction.zeta k : ℂ)) s n‖ := by
    rw [← hsum.tsum_eq]
    exact norm_tsum_le_tsum_norm hnorm_sum
  have h2 : (fun n : ℕ => ‖LSeries.term (fun k => (ArithmeticFunction.zeta k : ℂ)) s n‖) =
      (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(1 + (s.re - 1)))) := by
    funext n
    by_cases hn : n = 0
    · simp [LSeries.term, hn]
    · simp only [LSeries.term, hn, ite_false, ArithmeticFunction.zeta_apply, Nat.cast_one,
        one_div, norm_inv]
      rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), ← Real.rpow_neg (Nat.cast_nonneg n)]
      congr 1; ring
  rw [h2] at h1
  exact h1.trans (tsum_nat_rpow_neg_le hα)

lemma norm_invZeta_le_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    ‖invZeta s‖ ≤ 1 + 1 / (s.re - 1) := by
  have hα : 0 < s.re - 1 := by linarith
  have hsum := hasSum_moebius_eq_invZeta hs
  have hsumm_r : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(1 + (s.re - 1)))) := by
    have h := Real.summable_nat_rpow_inv.mpr (show 1 < 1 + (s.re - 1) by linarith)
    refine h.congr fun n => ?_
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte, Nat.cast_zero, Real.zero_rpow (by linarith : 1 + (s.re - 1) ≠ 0), inv_zero]
    · simp only [hn, ↓reduceIte]
      rw [Real.rpow_neg (Nat.cast_nonneg n)]
  have hle : ∀ n : ℕ, ‖if n = 0 then (0 : ℂ) else (ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-s)‖ ≤
      if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(1 + (s.re - 1))) := by
    intro n
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ite_false, norm_mul, Complex.norm_intCast,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), neg_re]
      have hm : (|ArithmeticFunction.moebius n| : ℝ) ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
      calc
        |(ArithmeticFunction.moebius n : ℝ)| * (n : ℝ) ^ (-s.re)
          ≤ 1 * (n : ℝ) ^ (-s.re) := mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        _ = (n : ℝ) ^ (-(1 + (s.re - 1))) := by rw [one_mul]; congr 1; ring
  have hnorm_sum : Summable (fun n : ℕ =>
      ‖if n = 0 then (0 : ℂ) else (ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-s)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsumm_r
  calc
    ‖invZeta s‖ = ‖∑' n : ℕ, if n = 0 then (0 : ℂ) else (ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-s)‖ := by
      rw [hsum.tsum_eq]
    _ ≤ ∑' n : ℕ, ‖if n = 0 then (0 : ℂ) else (ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-s)‖ :=
      norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(1 + (s.re - 1)))) :=
      hnorm_sum.tsum_le_tsum hle hsumm_r
    _ ≤ 1 + 1 / (s.re - 1) := tsum_nat_rpow_neg_le hα

lemma norm_invZeta_le_two {s : ℂ} (hs : 2 ≤ s.re) : ‖invZeta s‖ ≤ 2 := by
  have h1 : 1 < s.re := by linarith
  have h2 := norm_invZeta_le_of_one_lt_re h1
  have h3 : 1 / (s.re - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  linarith

lemma norm_D_le {η : ℝ} (hη : 0 < η) (τ : ℝ) :
    ‖riemannZeta (1 + (((2 * η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) /
      riemannZeta (2 + 2 * (((2 * η : ℝ) : ℂ) + (τ : ℂ) * Complex.I))‖ ≤ 2 * (1 + 1 / (2 * η)) := by
  set s : ℂ := ((2 * η : ℝ) : ℂ) + (τ : ℂ) * Complex.I
  have hs1 : (1 + s).re = 1 + 2 * η := by simp [s]
  have hs2 : (2 + 2 * s).re = 2 + 4 * η := by simp [s]; ring
  have hnum : ‖riemannZeta (1 + s)‖ ≤ 1 + 1 / (2 * η) := by
    have h := norm_riemannZeta_le_of_one_lt_re (s := 1 + s) (by linarith)
    simpa [hs1] using h
  have hden_ne1 : 2 + 2 * s ≠ 1 := by intro h; have := congrArg Complex.re h; simp [hs2] at this; linarith
  have hden : ‖(riemannZeta (2 + 2 * s))⁻¹‖ ≤ 2 := by
    rw [← invZeta_of_ne_one hden_ne1]
    exact norm_invZeta_le_two (by linarith)
  rw [div_eq_mul_inv, norm_mul]
  calc
    ‖riemannZeta (1 + s)‖ * ‖(riemannZeta (2 + 2 * s))⁻¹‖
      ≤ (1 + 1 / (2 * η)) * 2 := mul_le_mul hnum hden (norm_nonneg _) (by positivity)
    _ = 2 * (1 + 1 / (2 * η)) := by ring

lemma hasDerivAt_invZeta_one : HasDerivAt invZeta 1 1 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hres := riemannZeta_residue_one
  have hinv : Filter.Tendsto (fun s : ℂ => ((s - 1) * riemannZeta s)⁻¹) (nhdsWithin 1 {1}ᶜ) (nhds 1) := by
    simpa using hres.inv₀ one_ne_zero
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs1 : s ≠ 1 := hs
  simp only [slope_def_field, invZeta_of_ne_one hs1, invZeta_one, sub_zero, div_eq_mul_inv, mul_inv]
  ring

lemma differentiableOn_invZeta {σ₀ : ℝ}
    (hzero : ∀ z : ℂ, σ₀ < z.re → z ≠ 1 → riemannZeta z ≠ 0) :
    DifferentiableOn ℂ invZeta {z : ℂ | σ₀ < z.re} := by
  intro z hz
  by_cases hz1 : z = 1
  · subst hz1
    exact hasDerivAt_invZeta_one.differentiableAt.differentiableWithinAt
  · have hd : DifferentiableAt ℂ (fun w => (riemannZeta w)⁻¹) z :=
      (differentiableAt_riemannZeta hz1).inv (hzero z hz hz1)
    have heq : invZeta =ᶠ[nhds z] (fun w => (riemannZeta w)⁻¹) := by
      filter_upwards [isOpen_ne.mem_nhds hz1] with w hw
      exact invZeta_of_ne_one hw
    exact (hd.congr_of_eventuallyEq heq).differentiableWithinAt

lemma norm_mul_sub_one_riemannZeta_le {s : ℂ} (hs : 1 / 2 ≤ s.re) (h1 : s ≠ 1) :
    ‖(s - 1) * riemannZeta s‖ ≤ ‖s‖ * (1 + 4 * ‖s‖) := by
  let χ : DirichletCharacter ℂ 1 := 1
  have hreg_eq_gt1 : ∀ z : ℂ, 1 < z.re → z * New.regularL χ z = (z - 1) * riemannZeta z := by
    intro z hz
    have hz0 : z ≠ 0 := by intro h; subst h; simp at hz; linarith
    have hL : LSeries (fun n : ℕ => χ n) z = riemannZeta z := by
      rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hz]
      unfold LSeries
      refine tsum_congr fun n => ?_
      by_cases hn : n = 0
      · simp [LSeries.term, hn]
      · simp [LSeries.term, hn, χ, ArithmeticFunction.zeta_apply]
    rw [New.regularL_eq χ hz, hL]
    simp only [χ, ↓reduceIte]
    field_simp [hz0]
  let f1 : ℂ → ℂ := fun z => z * New.regularL χ z
  let f2 : ℂ → ℂ := fun z => if z = 1 then 1 else (z - 1) * riemannZeta z
  have hf1_an : AnalyticOnNhd ℂ f1 {z : ℂ | 0 < z.re} := by
    refine DifferentiableOn.analyticOnNhd ?_ (isOpen_lt continuous_const Complex.continuous_re)
    intro z hz
    exact (differentiableAt_id.mul (New.differentiableAt_regularL χ hz)).differentiableWithinAt
  have hf2_diff : DifferentiableOn ℂ f2 {z : ℂ | 0 < z.re} := by
    intro z hz
    by_cases hz1 : z = 1
    · subst hz1
      have hlim : Filter.Tendsto f2 (nhdsWithin 1 {1}ᶜ) (nhds 1) := by
        refine riemannZeta_residue_one.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        simp [f2, show w ≠ 1 from hw]
      have hcont : ContinuousAt f2 1 := by
        rw [Metric.continuousAt_iff]
        intro ε hε
        obtain ⟨δ, hδ0, hδ⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hlim) ε hε
        refine ⟨δ, hδ0, fun w hw => ?_⟩
        by_cases hw1 : w = 1
        · subst hw1; simpa using hε
        · have := hδ hw1 hw
          simpa [f2] using this
      have hd_diff : DifferentiableOn ℂ f2 (Metric.ball (1 : ℂ) 1 \ {1}) := fun w hw => by
        have hw1 : w ≠ 1 := hw.2
        have hd : DifferentiableAt ℂ (fun u => (u - 1) * riemannZeta u) w :=
          (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hw1)
        exact (hd.congr_of_eventuallyEq (by
          filter_upwards [isOpen_ne.mem_nhds hw1] with u hu
          simp [f2, show u ≠ 1 from hu])).differentiableWithinAt
      have hlo : (fun w : ℂ => f2 w - f2 1) =o[nhdsWithin 1 {1}ᶜ] (fun w : ℂ => (w - 1)⁻¹) := by
        rw [Asymptotics.isLittleO_iff_tendsto']
        · have hsub : Filter.Tendsto (fun w : ℂ => f2 w - f2 1) (nhdsWithin 1 {1}ᶜ) (nhds 0) := by
            have h1' : Filter.Tendsto (fun w : ℂ => f2 w - (1 : ℂ)) (nhdsWithin 1 {1}ᶜ) (nhds (1 - 1)) :=
              hlim.sub tendsto_const_nhds
            simpa [f2] using h1'
          have hlin : Filter.Tendsto (fun w : ℂ => w - 1) (nhdsWithin 1 {1}ᶜ) (nhds 0) := by
            have : ContinuousAt (fun w : ℂ => w - (1 : ℂ)) 1 := by fun_prop
            simpa using this.tendsto.mono_left nhdsWithin_le_nhds
          have hmul : Filter.Tendsto (fun w : ℂ => (f2 w - f2 1) * (w - 1)) (nhdsWithin 1 {1}ᶜ) (nhds 0) := by
            simpa using hsub.mul hlin
          refine hmul.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with w _
          rw [div_inv_eq_mul]
        · filter_upwards [self_mem_nhdsWithin] with w hw h0
          exact (inv_ne_zero (sub_ne_zero.mpr hw) h0).elim
      have hupd := Complex.differentiableOn_update_limUnder_of_isLittleO
        (Metric.ball_mem_nhds (1 : ℂ) zero_lt_one) hd_diff hlo
      have hlim_eq : limUnder (nhdsWithin (1 : ℂ) {1}ᶜ) f2 = f2 1 := by
        simpa [f2] using hlim.limUnder_eq
      have hd1 : DifferentiableAt ℂ f2 1 := by
        have h1' := hupd.differentiableAt (Metric.ball_mem_nhds (1 : ℂ) zero_lt_one)
        refine h1'.congr_of_eventuallyEq ?_
        filter_upwards with w
        by_cases hw : w = 1
        · subst hw; simp [Function.update_self, hlim_eq]
        · simp [Function.update_of_ne hw]
      exact hd1.differentiableWithinAt
    · have hd : DifferentiableAt ℂ (fun u => (u - 1) * riemannZeta u) z :=
        (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hz1)
      exact (hd.congr_of_eventuallyEq (by
        filter_upwards [isOpen_ne.mem_nhds hz1] with u hu
        simp [f2, show u ≠ 1 from hu])).differentiableWithinAt
  have hf2_an : AnalyticOnNhd ℂ f2 {z : ℂ | 0 < z.re} :=
    hf2_diff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)
  have hpre : IsPreconnected {z : ℂ | 0 < z.re} :=
    (convex_halfSpace_re_gt 0).isPreconnected
  have heq_ev : f1 =ᶠ[nhds (2 : ℂ)] f2 := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    have hz1 : z ≠ 1 := by intro h; subst h; simp at hz
    simp only [f1, f2, hz1, ite_false]
    exact hreg_eq_gt1 z hz
  have heq_all := hf1_an.eqOn_of_preconnected_of_eventuallyEq hf2_an hpre
    (show (0 : ℝ) < (2 : ℂ).re by norm_num) heq_ev
  have hs0 : (0 : ℝ) < s.re := by linarith
  have hfs := heq_all hs0
  simp only [f1, f2, h1, ite_false] at hfs
  rw [← hfs, norm_mul]
  have hlin := New.norm_regularL_le_linear (χ := χ) hs
  have hN1 : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
  rw [hN1, mul_one] at hlin
  exact mul_le_mul_of_nonneg_left hlin (norm_nonneg s)

/-- Holomorphic logarithm of a nonvanishing holomorphic function on an open ball. -/
lemma exists_holomorphic_log_on_ball {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball c R))
    (hne : ∀ w ∈ Metric.ball c R, f w ≠ 0) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (Metric.ball c R) ∧
      H c = Complex.log (f c) ∧
      ∀ w ∈ Metric.ball c R, Complex.exp (H w) = f w := by
  have hopen : IsOpen (Metric.ball c R) := isOpen_ball
  have hderiv_diff : DifferentiableOn ℂ (fun w => deriv f w / f w) (Metric.ball c R) := by
    have hd : DifferentiableOn ℂ (deriv f) (Metric.ball c R) := hf.deriv hopen
    exact hd.div hf hne
  obtain ⟨G, hG⟩ := hderiv_diff.isExactOn_ball
  let H : ℂ → ℂ := fun w => G w - G c + Complex.log (f c)
  have hH_deriv : ∀ w ∈ Metric.ball c R, HasDerivAt H (deriv f w / f w) w := by
    intro w hw
    simpa [H] using ((hG w hw).sub_const (G c)).add_const (Complex.log (f c))
  have hH_diff : DifferentiableOn ℂ H (Metric.ball c R) := fun w hw =>
    (hH_deriv w hw).differentiableAt.differentiableWithinAt
  have hHc : H c = Complex.log (f c) := by simp [H]
  have hconst : ∀ w ∈ Metric.ball c R, f w * Complex.exp (-H w) = 1 := by
    let Q : ℂ → ℂ := fun w => f w * Complex.exp (-H w)
    have hQd : ∀ w ∈ Metric.ball c R, HasDerivAt Q 0 w := by
      intro w hw
      have hfw : HasDerivAt f (deriv f w) w := (hf.differentiableAt (hopen.mem_nhds hw)).hasDerivAt
      have hew : HasDerivAt (fun u => Complex.exp (-H u))
          (Complex.exp (-H w) * -(deriv f w / f w)) w := by
        have := ((hH_deriv w hw).neg).cexp
        simpa using this
      have hprod := hfw.mul hew
      have h0 : deriv f w * Complex.exp (-H w) + f w * (Complex.exp (-H w) * -(deriv f w / f w)) = 0 := by
        have hfwne : f w ≠ 0 := hne w hw
        field_simp [hfwne]
        ring
      rwa [h0] at hprod
    intro w hw
    have hc_mem : c ∈ Metric.ball c R := Metric.mem_ball_self hR
    have hQc : Q c = 1 := by
      simp only [Q, hHc, Complex.exp_neg, Complex.exp_log (hne c hc_mem)]
      exact mul_inv_cancel₀ (hne c hc_mem)
    rw [← hQc]
    exact (convex_ball c R).is_const_of_fderivWithin_eq_zero
      (fun u hu => (hQd u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [(hQd u hu).hasFDerivAt.hasFDerivWithinAt.fderivWithin (hopen.uniqueDiffWithinAt hu)]
        ext; simp) hw hc_mem
  refine ⟨H, hH_diff, hHc, fun w hw => ?_⟩
  have h1 := hconst w hw
  calc
    Complex.exp (H w) = 1 * Complex.exp (H w) := (one_mul _).symm
    _ = (f w * Complex.exp (-H w)) * Complex.exp (H w) := by rw [h1]
    _ = f w * (Complex.exp (-H w) * Complex.exp (H w)) := by ring
    _ = f w := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-- Polynomial bound for `invZeta` on `Re s ≥ 1/2 + η` from a zero-free strip `Re z ≥ 1/2 + η - δ`. -/
lemma norm_invZeta_poly_bound {η δ : ℝ} (hη : 0 < η) (hηu : η ≤ 1 / 16) (hδ : 0 < δ)
    (hzero : ∀ z : ℂ, 1 / 2 + η - δ ≤ z.re → z ≠ 1 → riemannZeta z ≠ 0) :
    ∃ C E : ℝ, 0 < C ∧ 0 ≤ E ∧ ∀ s : ℂ, 1 / 2 + η ≤ s.re →
      ‖invZeta s‖ ≤ C * (1 + |s.im|) ^ E := by
  let δ' : ℝ := min (δ / 2) (η / 2)
  have hδ'0 : 0 < δ' := lt_min (by linarith) (by linarith)
  have hδ'_le_δ : δ' ≤ δ / 2 := min_le_left _ _
  have hδ'_le_η : δ' ≤ η / 2 := min_le_right _ _
  let r : ℝ := 3 / 2 - η
  let R : ℝ := 3 / 2 - η + δ'
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hR0 : 0 < R := by dsimp [R]; linarith
  have hrR : r < R := by dsimp [r, R]; linarith
  have hR_le2 : R ≤ 2 := by dsimp [R]; linarith
  -- Compact box `[1/2 + η, 2] × [-4, 4]`
  let Kset : Set ℂ := {z : ℂ | 1 / 2 + η ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ 4}
  have hK_eq : Kset = Complex.equivRealProdCLM ⁻¹' (Set.Icc (1 / 2 + η) 2 ×ˢ Set.Icc (-4 : ℝ) 4) := by
    ext z
    simp only [Kset, Set.mem_preimage, Set.mem_prod, Set.mem_Icc, Complex.equivRealProdCLM_apply,
      abs_le, Set.mem_ofPred_eq]
    tauto
  have hK_compact : IsCompact Kset := by
    rw [hK_eq]
    exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
      (isCompact_Icc.prod isCompact_Icc)
  have hinv_diff : DifferentiableOn ℂ invZeta {z : ℂ | 1 / 2 + η - δ < z.re} :=
    differentiableOn_invZeta fun z hz h1 => hzero z hz.le h1
  have hinv_cont_K : ContinuousOn invZeta Kset :=
    hinv_diff.continuousOn.mono fun z hz => by
      simp only [Set.mem_ofPred_eq]
      dsimp [Kset] at hz
      linarith [hz.1]
  obtain ⟨C_K, hCK⟩ := hK_compact.exists_bound_of_continuousOn hinv_cont_K
  -- Borel-Caratheodory constants for `|s.im| ≥ 4` and `1/2 + η ≤ s.re ≤ 2`
  let E : ℝ := 4 * r / δ'
  have hE0 : 0 ≤ E := by dsimp [E]; positivity
  let C_bc : ℝ := Real.exp (6 + 2 * r / δ' * (10 : ℝ))
  have hCbc0 : 0 < C_bc := Real.exp_pos _
  let C : ℝ := max 2 (max (max 1 C_K) C_bc)
  have hC0 : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C, E, hC0, hE0, fun s hs => ?_⟩
  have h1im : (1 : ℝ) ≤ (1 + |s.im|) ^ E :=
    Real.one_le_rpow (by linarith [abs_nonneg s.im]) hE0
  by_cases hs2 : 2 ≤ s.re
  · calc
      ‖invZeta s‖ ≤ 2 := norm_invZeta_le_two hs2
      _ ≤ C := le_max_left _ _
      _ ≤ C * (1 + |s.im|) ^ E := le_mul_of_one_le_right hC0.le h1im
  · push Not at hs2
    by_cases him : |s.im| ≤ 4
    · have hsK : s ∈ Kset := ⟨hs, hs2.le, him⟩
      calc
        ‖invZeta s‖ ≤ C_K := hCK s hsK
        _ ≤ max 1 C_K := le_max_right _ _
        _ ≤ max (max 1 C_K) C_bc := le_max_left _ _
        _ ≤ C := le_max_right _ _
        _ ≤ C * (1 + |s.im|) ^ E := le_mul_of_one_le_right hC0.le h1im
    · push Not at him
      let z₀ : ℂ := (2 : ℂ) + (s.im : ℂ) * Complex.I
      have hz₀_re : z₀.re = 2 := by simp [z₀]
      have hz₀_im : z₀.im = s.im := by simp [z₀]
      have hball_prop : ∀ w ∈ Metric.ball z₀ R,
          1 / 2 + η - δ' < w.re ∧ 2 < |w.im| ∧ w ≠ 1 ∧ ‖w‖ ≤ 4 + |s.im| := by
        intro w hw
        have hdist : ‖w - z₀‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        have hre_diff : |w.re - 2| < R := by
          have := Complex.abs_re_le_norm (w - z₀)
          simp only [Complex.sub_re, hz₀_re] at this
          linarith
        have him_diff : |w.im - s.im| < R := by
          have := Complex.abs_im_le_norm (w - z₀)
          simp only [Complex.sub_im, hz₀_im] at this
          linarith
        have hre_lb : 1 / 2 + η - δ' < w.re := by
          have := (abs_lt.mp hre_diff).1
          dsimp [R] at this; linarith
        have him_lb : 2 < |w.im| := by
          have h1 : |s.im| - |w.im| ≤ |w.im - s.im| := by
            simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub s.im w.im
          linarith
        have hw1 : w ≠ 1 := by
          intro h; subst h; simp at him_lb; linarith
        have hwnorm : ‖w‖ ≤ 4 + |s.im| := by
          have h1 : ‖w‖ ≤ ‖w - z₀‖ + ‖z₀‖ := norm_le_norm_sub_add w z₀
          have h2 : ‖z₀‖ ≤ 2 + |s.im| := by
            have := norm_add_le (2 : ℂ) ((s.im : ℂ) * Complex.I)
            simpa [z₀, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I] using this
          linarith
        exact ⟨hre_lb, him_lb, hw1, hwnorm⟩
      have hzeta_diff : DifferentiableOn ℂ riemannZeta (Metric.ball z₀ R) := fun w hw =>
        (differentiableAt_riemannZeta (hball_prop w hw).2.2.1).differentiableWithinAt
      have hzeta_ne : ∀ w ∈ Metric.ball z₀ R, riemannZeta w ≠ 0 := fun w hw =>
        hzero w (by linarith [(hball_prop w hw).1]) (hball_prop w hw).2.2.1
      obtain ⟨H, hH_diff, hHz₀, hHexp⟩ := exists_holomorphic_log_on_ball hR0 hzeta_diff hzeta_ne
      -- Bound `(H w).re` on `ball z₀ R`
      have hHre_bd : ∀ w ∈ Metric.ball z₀ R, (H w).re ≤ 4 + 2 * Real.log (1 + |s.im|) := by
        intro w hw
        obtain ⟨hre_lb, him_lb, hw1, hwnorm⟩ := hball_prop w hw
        have hre_half : 1 / 2 ≤ w.re := by linarith
        have hmul := norm_mul_sub_one_riemannZeta_le hre_half hw1
        have hwsub : (2 : ℝ) ≤ ‖w - 1‖ := by
          have := Complex.abs_im_le_norm (w - 1)
          simp only [Complex.sub_im, Complex.one_im, sub_zero] at this
          linarith
        have hzeta_bd : ‖riemannZeta w‖ ≤ 40 * (1 + |s.im|) ^ 2 := by
          rw [norm_mul] at hmul
          have h1 : 2 * ‖riemannZeta w‖ ≤ ‖w - 1‖ * ‖riemannZeta w‖ :=
            mul_le_mul_of_nonneg_right hwsub (norm_nonneg _)
          have h2 : ‖w‖ * (1 + 4 * ‖w‖) ≤ 80 * (1 + |s.im|) ^ 2 := by
            have hw1' : ‖w‖ ≤ 4 * (1 + |s.im|) := by linarith [abs_nonneg s.im]
            have hw2' : 1 + 4 * ‖w‖ ≤ 20 * (1 + |s.im|) := by linarith [abs_nonneg s.im]
            nlinarith [norm_nonneg w, abs_nonneg s.im]
          linarith
        have hlog_eq : (H w).re = Real.log ‖riemannZeta w‖ := by
          rw [← hHexp w hw, Complex.norm_exp, Real.log_exp]
        rw [hlog_eq]
        have hpos : 0 < ‖riemannZeta w‖ := norm_pos_iff.mpr (hzeta_ne w hw)
        have hle := Real.log_le_log hpos hzeta_bd
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hle
        have hlog40 : Real.log 40 ≤ 4 := by
          have h40 : (40 : ℝ) ≤ Real.exp 4 := by
            have h1 := Real.exp_one_gt_d9
            have h2 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith
            have h3 : (2.7 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
            rw [← Real.exp_nat_mul] at h3
            norm_num at h3
            linarith
          have := Real.log_le_log (by norm_num) h40
          rwa [Real.log_exp] at this
        push_cast at hle
        linarith
      -- Bound `‖H z₀‖`
      have hHz₀_bd : ‖H z₀‖ ≤ 5 := by
        rw [hHz₀]
        have hz₀_ne1 : z₀ ≠ 1 := by intro h; have := congrArg Complex.re h; simp [hz₀_re] at this
        have h1 : ‖riemannZeta z₀‖ ≤ 2 := by
          have := norm_riemannZeta_le_of_one_lt_re (s := z₀) (by linarith)
          rw [hz₀_re] at this; norm_num at this; exact this
        have h2 : (1 / 2 : ℝ) ≤ ‖riemannZeta z₀‖ := by
          have hinv := norm_invZeta_le_two (s := z₀) (by linarith)
          rw [invZeta_of_ne_one hz₀_ne1, norm_inv] at hinv
          have hpos : 0 < ‖riemannZeta z₀‖ := norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by linarith))
          have := (inv_le_comm₀ hpos (by norm_num : (0 : ℝ) < 2)).mp hinv
          linarith
        have hre_abs : |Real.log ‖riemannZeta z₀‖| ≤ 1 := by
          rw [abs_le]
          constructor
          · have hlog2 : Real.log 2 ≤ 1 := by
              have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
            have := Real.log_le_log (by norm_num) h2
            rw [one_div, Real.log_inv] at this
            linarith
          · have hlog2 : Real.log 2 ≤ 1 := by
              have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
            have := Real.log_le_log (by linarith) h1
            linarith
        have hlog_norm : ‖Complex.log (riemannZeta z₀)‖ ≤ |Real.log ‖riemannZeta z₀‖| + Real.pi := by
          have h1' : Complex.log (riemannZeta z₀) = (Real.log ‖riemannZeta z₀‖ : ℂ) +
              (Complex.arg (riemannZeta z₀) : ℂ) * Complex.I := by
            apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]
          rw [h1']
          have htri := norm_add_le (Real.log ‖riemannZeta z₀‖ : ℂ) ((Complex.arg (riemannZeta z₀) : ℂ) * Complex.I)
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_I, mul_one] at htri
          linarith [Complex.abs_arg_le_pi (riemannZeta z₀)]
        linarith [Real.pi_lt_four]
      -- Apply `Complex.borelCaratheodory_zero` to `g w = H (z₀ + w) - H z₀`
      let g : ℂ → ℂ := fun w => H (z₀ + w) - H z₀
      have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 R) := by
        have hmap : Set.MapsTo (fun w : ℂ => z₀ + w) (Metric.ball 0 R) (Metric.ball z₀ R) := by
          intro w hw; simpa [Metric.mem_ball, dist_eq_norm] using hw
        exact (hH_diff.comp (differentiable_const z₀ |>.add differentiable_id).differentiableOn hmap).sub_const _
      let M : ℝ := 10 + 2 * Real.log (1 + |s.im|)
      have hlog_nn : 0 ≤ Real.log (1 + |s.im|) := Real.log_nonneg (by linarith [abs_nonneg s.im])
      have hMpos : 0 < M := by dsimp [M]; linarith
      have hg_maps : Set.MapsTo g (Metric.ball 0 R) {w : ℂ | w.re ≤ M} := by
        intro w hw
        have hw' : z₀ + w ∈ Metric.ball z₀ R := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        have h1 := hHre_bd (z₀ + w) hw'
        have h2 : -(H z₀).re ≤ 5 := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hHz₀_bd)
        simp only [Set.mem_ofPred_eq, g, Complex.sub_re, M]
        linarith
      have hs_sub : ‖s - z₀‖ ≤ r := by
        have hrew : s - z₀ = ((s.re - 2 : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [z₀]
        rw [hrew, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
        dsimp [r]; linarith
      have hs_ball : s - z₀ ∈ Metric.ball (0 : ℂ) R := by
        simp only [Metric.mem_ball, dist_zero_right]
        exact lt_of_le_of_lt hs_sub hrR
      have hbc := Complex.borelCaratheodory_zero hMpos hg_diff hg_maps hR0 hs_ball (by simp [g])
      have hgs : g (s - z₀) = H s - H z₀ := by simp [g]
      rw [hgs] at hbc
      have hfrac : 2 * M * ‖s - z₀‖ / (R - ‖s - z₀‖) ≤ 2 * r / δ' * M := by
        have hdenom1 : 0 < R - ‖s - z₀‖ := sub_pos.mpr (lt_of_le_of_lt hs_sub hrR)
        have hdenom2 : R - r = δ' := by dsimp [R, r]; ring
        rw [← hdenom2]
        have h1 : ‖s - z₀‖ / (R - ‖s - z₀‖) ≤ r / (R - r) := by
          rw [div_le_div_iff₀ hdenom1 (by linarith)]
          nlinarith [norm_nonneg (s - z₀)]
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * M)
        linarith [show 2 * M * (‖s - z₀‖ / (R - ‖s - z₀‖)) = 2 * M * ‖s - z₀‖ / (R - ‖s - z₀‖) by ring,
          show 2 * M * (r / (R - r)) = 2 * r / (R - r) * M by ring]
      have hHs_re : -(H s).re ≤ (6 + 2 * r / δ' * 10) + E * Real.log (1 + |s.im|) := by
        have h1 : -(H s).re ≤ ‖H s‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
        have h2 : ‖H s‖ ≤ ‖H s - H z₀‖ + ‖H z₀‖ := norm_le_norm_sub_add _ _
        have h3 : 2 * r / δ' * M = 2 * r / δ' * 10 + E * Real.log (1 + |s.im|) := by
          dsimp [M, E]; ring
        linarith
      have hs_in_ball : s ∈ Metric.ball z₀ R := by
        simpa [Metric.mem_ball, dist_eq_norm] using lt_of_le_of_lt hs_sub hrR
      have hs_ne1 : s ≠ 1 := (hball_prop s hs_in_ball).2.2.1
      have hinv_eq : ‖invZeta s‖ = Real.exp (-(H s).re) := by
        rw [invZeta_of_ne_one hs_ne1, norm_inv, ← hHexp s hs_in_ball, Complex.norm_exp,
          Real.exp_neg]
      rw [hinv_eq]
      calc
        Real.exp (-(H s).re) ≤ Real.exp ((6 + 2 * r / δ' * 10) + E * Real.log (1 + |s.im|)) :=
          Real.exp_le_exp.mpr hHs_re
        _ = C_bc * Real.exp (E * Real.log (1 + |s.im|)) := by rw [Real.exp_add]
        _ = C_bc * (1 + |s.im|) ^ E := by
          rw [mul_comm E, Real.rpow_def_of_pos (by linarith [abs_nonneg s.im])]
        _ ≤ C * (1 + |s.im|) ^ E := by
          have hCbc_le : C_bc ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
          exact mul_le_mul_of_nonneg_right hCbc_le (Real.rpow_nonneg (by linarith [abs_nonneg s.im]) _)

end

end GouChowla
