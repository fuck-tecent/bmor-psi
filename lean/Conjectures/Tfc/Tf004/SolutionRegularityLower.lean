import Conjectures.Tfc.Tf004.SolutionRegularity
import Mathlib.Tactic

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# The p < 2 original solution density is integrable

F031, the lower-power input from GHLM Lemma 3.1. This consumer uses the
independently paid original boundedness theorem before running the lower
power tests, so the near-kernel density input has no critical HLS endpoint.
Every final premise is an original IsSolution/admissible-parameter premise.
Radiality and compact support are not needed for this integral consequence;
no far-field ratio or full Holder regularity is asserted here.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace TfcTf000.SolutionRegularity

private theorem power_meas {N : ℕ} {u : Profile N}
    (hu : AEStronglyMeasurable u (lebesgue N)) (a : ℝ) :
    AEStronglyMeasurable (absPow a u) (lebesgue N) := by
  change AEStronglyMeasurable (fun x => |u x| ^ a) (lebesgue N)
  simpa only [Real.norm_eq_abs] using
    (hu.norm.aemeasurable.pow_const a).aestronglyMeasurable

/-- A bounded profile with a genuine finite a-power integral has every
higher power integral. No finite ambient measure is assumed. -/
theorem higher_power_integrable {N : ℕ} {u : Profile N} {a b : ℝ}
    (hu : MemLp u ∞ (lebesgue N)) (ha : 0 < a) (hab : a ≤ b)
    (hia : Integrable (absPow a u) (lebesgue N)) :
    Integrable (absPow b u) (lebesgue N) := by
  have hess : eLpNormEssSup u (lebesgue N) < ⊤ := by
    simpa only [eLpNorm_exponent_top hu.aestronglyMeasurable] using hu.eLpNorm_lt_top
  obtain ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.1 hess
  let B : ℝ := max 1 (C : ℝ)
  have hB : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
  have hmeas := power_meas hu.aestronglyMeasurable b
  apply (hia.const_mul (B ^ (b - a))).mono' hmeas
  filter_upwards [hC] with x hx
  have hxB : |u x| ≤ B := by
    have hxC : |u x| ≤ (C : ℝ) := by
      simpa only [coe_nnnorm, Real.norm_eq_abs] using (NNReal.coe_le_coe.mpr hx)
    exact hxC.trans (le_max_right _ _)
  simp only [absPow, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (u x)) _)]
  have hr := Real.rpow_le_rpow (abs_nonneg (u x)) hxB (sub_nonneg.mpr hab)
  calc
    absPow b u x = |u x| ^ (b - a) * |u x| ^ a := by
      unfold absPow
      rw [← Real.rpow_add_of_nonneg (abs_nonneg (u x)) (sub_nonneg.mpr hab) ha.le]
      congr 1; ring
    _ ≤ B ^ (b - a) * absPow a u x :=
      mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg (abs_nonneg _) _)

/-- A low-value original equation test pays its lower full-space power once
both actual mixed kernel products have been proved finite. -/
theorem low_power_gain {params : Parameters} {u : Profile params.N}
    (hp : params.IsAdmissible) (hu : IsSolution params u)
    {s a tn tf : ℝ} (hps : params.p < s) (ha : 0 < a) (has : a < s)
    (hd : 0 < 2 - params.p + a) (hd2 : 2 - params.p + a ≤ 2)
    (htn : 1 < tn) (htf : 1 < tf)
    (hbn : 1 / (s / a) + 1 / s + 1 / tn = 2)
    (hbf : 1 / (s / a) + 1 / (s / params.p) + 1 / tf = 2)
    (hnear : ((params.N : ℝ) - params.alpha) * tn < (params.N : ℝ))
    (hfar : (params.N : ℝ) < ((params.N : ℝ) - params.alpha) * tf)
    (hi : Integrable (absPow s u) (lebesgue params.N)) :
    Integrable (absPow (2 - params.p + a) u) (lebesgue params.N) := by
  classical
  let S : Set (Space params.N) := {x | |u x| ≤ 1}
  let f : Profile params.N := S.indicator (absPow a u)
  have humeas := hu.1.1.aestronglyMeasurable
  have hs0 : 0 < s := hp.p_pos.trans hps
  have hs1 : 1 < s := hp.p_gt_one.trans hps
  have hsr : 1 < s / a := (lt_div_iff₀ ha).2 (by linarith)
  have hpr : 1 < s / params.p := (lt_div_iff₀ hp.p_pos).2 (by linarith)
  have hS : NullMeasurableSet S (lebesgue params.N) :=
    humeas.norm.nullMeasurableSet_le stronglyMeasurable_const.aestronglyMeasurable
  have hfmeas : AEStronglyMeasurable f (lebesgue params.N) := (power_meas humeas a).indicator₀ hS
  have hfa : Integrable (absPow (a * (s / a)) u) (lebesgue params.N) := by
    have he : a * (s / a) = s := mul_div_cancel₀ s ha.ne'
    simpa only [he] using hi
  have hfbase := absPow_memLp humeas (div_pos hs0 ha) hfa
  have hf : MemLp f (ENNReal.ofReal (s / a)) (lebesgue params.N) := by
    apply hfbase.mono' hfmeas
    exact Eventually.of_forall fun x => by
      by_cases hx : x ∈ S
      · simp [f, hx, absPow, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      · simp [f, hx, absPow, Real.rpow_nonneg]
  have hip : Integrable (absPow (params.p * s) u) (lebesgue params.N) :=
    higher_power_integrable (hu.memLp_top hp) hs0 (by nlinarith [hp.p_gt_one]) hi
  have hdensityn := absPow_memLp humeas hs0 hip
  have hif : Integrable (absPow (params.p * (s / params.p)) u) (lebesgue params.N) := by
    have he : params.p * (s / params.p) = s := mul_div_cancel₀ s hp.p_pos.ne'
    simpa only [he] using hi
  have hdensityf := absPow_memLp humeas (div_pos hs0 hp.p_pos) hif
  have hin := tested_potential_integrable (trilinear_integrable hsr hs1 htn hbn hf hdensityn
    (rieszNearKernel_memLp hp.1 hp.alpha_pos hp.alpha_lt_N (zero_lt_one.trans htn) hnear))
  have hifull := tested_potential_integrable (trilinear_integrable hsr hpr htf hbf hf hdensityf
    (rieszFarKernel_memLp hp.1 hp.alpha_pos hp.alpha_lt_N (zero_lt_one.trans htf) hfar))
  obtain ⟨C, hC, hfarrows⟩ := far_potential_bounded hp hu.1
  have hwhole : Integrable (fun x => f x * potential params u x) (lebesgue params.N) := by
    apply (hin.add hifull).congr
    filter_upwards [hu.1.potential_integrable_ae hp] with x hx
    have hn := near_row_integrable_of_far hx (hfarrows x).1
    simp only [Pi.add_apply]
    rw [potential_eq_split hn (hfarrows x).1]
    ring
  have hmass : Integrable (absPow 2 u) (lebesgue params.N) := by
    change Integrable (fun x => |u x| ^ (2 : ℝ)) (lebesgue params.N)
    simpa only [Real.rpow_two] using hu.1.massL2_integrable
  refine (hwhole.add hmass).mono' (power_meas humeas _) ?_
  filter_upwards [hu.2.1, hu.2.2.2] with x hxnn hxeq
  simp only [Pi.add_apply, absPow, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (u x)) _)]
  by_cases hx : x ∈ S
  · by_cases hx0 : u x = 0
    · simp [absPow, hx0, f, hx, Real.zero_rpow ha.ne', Real.zero_rpow hd.ne']
    · have hux : 0 < u x := lt_of_le_of_ne hxnn (Ne.symm hx0)
      have hV := TfcTf000.RadialBoundary.boundaryNonlinearity_of_equation hux hxeq
      have hpbound : u x ^ (2 - params.p) ≤ potential params u x := by
        rw [hV, TfcTf000.BoundaryScalar.boundaryNonlinearity]
        exact le_add_of_nonneg_right (Real.rpow_nonneg hux.le _)
      have hmul := mul_le_mul_of_nonneg_left hpbound (Real.rpow_nonneg hux.le a)
      simp only [f, indicator_of_mem hx, absPow, abs_of_nonneg hxnn, Pi.add_apply]
      calc
        u x ^ (2 - params.p + a) = u x ^ a * u x ^ (2 - params.p) := by
          rw [← Real.rpow_add hux]; congr 1; ring
        _ ≤ u x ^ a * potential params u x := hmul
        _ ≤ u x ^ a * potential params u x + u x ^ 2 :=
          le_add_of_nonneg_right (Real.rpow_nonneg hxnn _)
  · have hx1 : 1 ≤ |u x| := (lt_of_not_ge hx).le
    simp only [f, indicator_of_notMem hx, zero_mul, zero_add, absPow]
    exact Real.rpow_le_rpow_of_exponent_le hx1 hd2

/-- The source strict p bound supplies a fixed positive downward gain. -/
def lowerIncrement (params : Parameters) : ℝ := params.p - 1 - params.alpha / (params.N : ℝ)

theorem lowerIncrement_pos {params : Parameters} (hp : params.IsAdmissible) :
    0 < lowerIncrement params := by
  have hbase := (div_lt_iff₀ hp.N_pos_real).1 hp.2.2.2.1
  unfold lowerIncrement
  have hdiv : params.alpha / (params.N : ℝ) < params.p - 1 :=
    (div_lt_iff₀ hp.N_pos_real).2 (by nlinarith [hbase])
  linarith

/-- Two literal noncritical kernel exponents pay every low-power stage.
The equality stopping case yields Lp itself and is not silently discarded. -/
theorem lower_step_exponents {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) {s : ℝ} (hps : params.p < s) (hs2 : s ≤ 2) :
    ∃ a tn tf : ℝ, 0 < a ∧ a < s ∧
      0 < 2 - params.p + a ∧ 2 - params.p + a ≤ 2 ∧
      1 < tn ∧ 1 < tf ∧
      1 / (s / a) + 1 / s + 1 / tn = 2 ∧
      1 / (s / a) + 1 / (s / params.p) + 1 / tf = 2 ∧
      ((params.N : ℝ) - params.alpha) * tn < (params.N : ℝ) ∧
      (params.N : ℝ) < ((params.N : ℝ) - params.alpha) * tf ∧
      2 - params.p + a ≤ s - lowerIncrement params := by
  let e : ℝ := params.alpha / (2 * (params.N : ℝ))
  let a : ℝ := s + e * s - 1
  let tn : ℝ := (2 * (params.N : ℝ)) / (2 * (params.N : ℝ) - params.alpha)
  let tf : ℝ := s / (2 * s - a - params.p)
  have hdenN : 0 < 2 * (params.N : ℝ) := mul_pos two_pos hp.N_pos_real
  have he : 0 < e := div_pos hp.alpha_pos hdenN
  have hs0 : 0 < s := hp.p_pos.trans hps
  have hs1 : 1 < s := hp.p_gt_one.trans hps
  have hdelta := lowerIncrement_pos hp
  have hes : e * s ≤ params.alpha / (params.N : ℝ) := by
    calc
      e * s ≤ e * 2 := mul_le_mul_of_nonneg_left hs2 he.le
      _ = params.alpha / (params.N : ℝ) := by
        dsimp [e]
        field_simp [hp.N_pos_real.ne']
  have ha : 0 < a := by dsimp [a]; nlinarith [mul_pos he hs0]
  have has : a < s := by dsimp [a, lowerIncrement] at *; linarith
  have hd : 0 < 2 - params.p + a := by dsimp [a]; nlinarith [mul_pos he hs0]
  have hgain : 2 - params.p + a ≤ s - lowerIncrement params := by
    dsimp [a, lowerIncrement]; linarith
  have hd2 : 2 - params.p + a ≤ 2 := by linarith
  have hdn : 0 < 2 * (params.N : ℝ) - params.alpha := by linarith [hp.alpha_lt_N]
  have htn : 1 < tn := by
    dsimp [tn]; exact (lt_div_iff₀ hdn).2 (by linarith [hp.alpha_pos])
  have hden : 0 < 2 * s - a - params.p := by linarith
  have hsumlo : s < a + params.p := by dsimp [a]; nlinarith [mul_pos he hs0, hp.p_gt_one]
  have htf : 1 < tf := by dsimp [tf]; exact (lt_div_iff₀ hden).2 (by linarith)
  have hbn : 1 / (s / a) + 1 / s + 1 / tn = 2 := by
    dsimp [a, tn, e]
    field_simp [hs0.ne', ha.ne', hdn.ne', hp.N_pos_real.ne']
    ring
  have hbf : 1 / (s / a) + 1 / (s / params.p) + 1 / tf = 2 := by
    dsimp [tf]
    field_simp [hs0.ne', ha.ne', hp.p_pos.ne', hden.ne']
    ring
  have hn : ((params.N : ℝ) - params.alpha) * tn < (params.N : ℝ) := by
    dsimp [tn]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hdn).2
    nlinarith [mul_pos hp.N_pos_real hp.alpha_pos]
  have hf : (params.N : ℝ) < ((params.N : ℝ) - params.alpha) * tf := by
    dsimp [tf]
    rw [← mul_div_assoc]
    apply (lt_div_iff₀ hden).2
    have heN : (params.N : ℝ) * e = params.alpha / 2 := by
      dsimp [e]; field_simp [hp.N_pos_real.ne']
    have heNs : (params.N : ℝ) * e * s = params.alpha * s / 2 := by rw [heN]; ring
    have hbase := (div_lt_iff₀ hp.N_pos_real).1 hp.2.2.2.1
    have hmul : params.alpha * s ≤ params.alpha * 2 :=
      mul_le_mul_of_nonneg_left hs2 hp.alpha_pos.le
    dsimp [a]
    nlinarith [heNs, hbase, hmul]
  exact ⟨a, tn, tf, ha, has, hd, hd2, htn, htf, hbn, hbf, hn, hf, hgain⟩

/-- Finite actual downward iteration reaches a positive exponent at or below
p. The equality case already pays the needed source density L1. -/
theorem exists_lower_power {params : Parameters} {u : Profile params.N}
    (hp : params.IsAdmissible) (hu : IsSolution params u) (hp2 : params.p < 2) :
    ∃ s : ℝ, 0 < s ∧ s ≤ params.p ∧ Integrable (absPow s u) (lebesgue params.N) := by
  by_contra h
  have hbound : ∀ s : ℝ, 0 < s → Integrable (absPow s u) (lebesgue params.N) → params.p < s := by
    intro s hs hi
    by_contra hsp
    exact h ⟨s, hs, le_of_not_gt hsp, hi⟩
  have hdelta := lowerIncrement_pos hp
  have hseq : ∀ n : ℕ, ∃ s : ℝ, 0 < s ∧ s ≤ 2 - (n : ℝ) * lowerIncrement params ∧
      Integrable (absPow s u) (lebesgue params.N) := by
    intro n
    induction n with
    | zero =>
      refine ⟨2, by norm_num, by simp, ?_⟩
      change Integrable (fun x => |u x| ^ (2 : ℝ)) (lebesgue params.N)
      simpa only [Real.rpow_two] using hu.1.massL2_integrable
    | succ n ih =>
      obtain ⟨s, hs0, hs, hi⟩ := ih
      have hs2 : s ≤ 2 := by
        have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith [mul_nonneg hn hdelta.le]
      have hps := hbound s hs0 hi
      obtain ⟨a, tn, tf, ha, has, hd, hd2, htn, htf, hbn, hbf, hn, hf, hgain⟩ :=
        lower_step_exponents hp hp2 hps hs2
      refine ⟨2 - params.p + a, hd, ?_,
        low_power_gain hp hu hps ha has hd hd2 htn htf hbn hbf hn hf hi⟩
      push_cast
      nlinarith
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / lowerIncrement params)
  obtain ⟨s, hs0, hs, hi⟩ := hseq n
  have hlarge := (div_lt_iff₀ hdelta).1 hn
  linarith

end TfcTf000.SolutionRegularity

namespace TfcTf000.IsSolution

open SolutionRegularity

/-- The original p<2 source density input, derived from the unchanged original
solution class. No lower-integrability assumption occurs in this statement. -/
theorem density_integrable_of_p_lt_two {params : Parameters}
    {u : Profile params.N} (hu : IsSolution params u) (hp : params.IsAdmissible)
    (hp2 : params.p < 2) : Integrable (absPow params.p u) (lebesgue params.N) := by
  obtain ⟨s, hs0, hsp, hi⟩ := exists_lower_power hp hu hp2
  have hmass : Integrable (absPow 2 u) (lebesgue params.N) := by
    change Integrable (fun x => |u x| ^ (2 : ℝ)) (lebesgue params.N)
    simpa only [Real.rpow_two] using hu.1.massL2_integrable
  exact absPow_integrable_between hu.1.1.aestronglyMeasurable hs0 hsp hp2.le hi hmass

end TfcTf000.IsSolution
