import Conjectures.Tfc.Tf153.Base

/- From Conjectures.Tfc.Tf004 by kamyururi (501876edb), Apache-2.0. -/
open TF153Prior
namespace TF153Prior

-- Conjectures.Tfc.Tf004.SolutionRegularityLower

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
end

-- Conjectures.Tfc.Tf004.SolutionPotential

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# The literal potential of every original nonnegative solution

F035 composes the paid original solution regularity with the frozen generic
potential theorems. The full original parameter range is retained. No lower
integrability, global bound, origin bound, compact support, radiality or
interior smoothness premise is added to the original solution consumers.
The final decay result takes only the existing weak radial witness in
addition to the original inputs. No Newton identity or uniqueness is claimed.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.IsSolution

/-- The literal source density belongs to L1 for every admissible original
parameter, reusing the existing p>2 interpolation and p=2 mass branches. -/
theorem density_integrable {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) :
    Integrable (absPow params.p u) (lebesgue params.N) := by
  rcases lt_trichotomy params.p 2 with hp2 | hp2 | hp2
  · exact hu.density_integrable_of_p_lt_two hp hp2
  · rw [hp2]
    change Integrable (fun x => |u x| ^ (2 : ℝ)) (lebesgue params.N)
    simpa only [Real.rpow_two] using hu.1.massL2_integrable
  · exact TfcTf000.RadialBoundary.density_integrable hp hu.1 hp2

/-- Essential boundedness of the actual density follows from the already
proved original solution bound, without a finite ambient measure. -/
theorem density_memLp_top {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) :
    MemLp (absPow params.p u) ∞ (lebesgue params.N) := by
  have h := (hu.memLp_top hp).norm_rpow_div (ENNReal.ofReal params.p)
  change MemLp (fun x => |u x| ^ params.p) ∞ (lebesgue params.N)
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.p_pos.le,
    ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top] using h

/-- A finite essential density bound is derived, rather than assumed. -/
theorem density_ae_bound {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ y ∂lebesgue params.N, ‖absPow params.p u y‖ ≤ K := by
  have hess : eLpNormEssSup (absPow params.p u) (lebesgue params.N) < ⊤ := by
    have hm := hu.density_memLp_top hp
    simpa only [eLpNorm_exponent_top hm.aestronglyMeasurable] using hm.eLpNorm_lt_top
  obtain ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.1 hess
  refine ⟨(C : ℝ), C.coe_nonneg, ?_⟩
  filter_upwards [hC] with y hy
  simpa only [coe_nnnorm] using (NNReal.coe_le_coe.mpr hy)

/-- Every point, including the origin, has the local a.e. density bound
required by the frozen generic theorem. This is an output of original inputs. -/
theorem density_locally_bounded {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) (x : Space params.N) :
    ∃ R > 0, ∃ K ≥ 0,
      ∀ᵐ y ∂lebesgue params.N, y ∈ Metric.ball x R → ‖absPow params.p u y‖ ≤ K := by
  obtain ⟨K, hK, hb⟩ := hu.density_ae_bound hp
  exact ⟨1, zero_lt_one, K, hK, hb.mono (fun _ hy _ => hy)⟩

/-- The original integral is genuinely finite at every point. The chosen
zero value of the kernel at its null singular point is unchanged. -/
theorem potential_row_integrable {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) (x : Space params.N) :
    Integrable (fun y => rieszKernel params.N params.alpha (x - y) *
      absPow params.p u y) (lebesgue params.N) :=
  TfcTf000.PotentialRegularity.densityPotential_row_integrable hp.1 hp.alpha_pos hp.alpha_lt_N
    (hu.density_integrable hp) (hu.density_locally_bounded hp x)

/-- Continuity of the canonical literal potential for every original solution.
No continuity of the chosen profile representative is presumed. -/
theorem potential_continuous {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) :
    Continuous (potential params u) := by
  apply continuous_iff_continuousAt.2
  intro x
  change ContinuousAt
    (TfcTf000.SmallSetInteraction.densityPotential params.N params.alpha (absPow params.p u)) x
  exact TfcTf000.PotentialRegularity.densityPotential_continuousAt hp.1 hp.alpha_pos hp.alpha_lt_N
    (hu.density_integrable hp) (hu.density_locally_bounded hp x)

/-- The actual source density is nonzero in the a.e. quotient. -/
theorem density_nonzeroAE {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) :
    NonzeroAE (absPow params.p u) := by
  intro hrho
  apply hu.2.2.1
  filter_upwards [hrho] with x hx
  change u x = 0
  change |u x| ^ params.p = 0 at hx
  by_contra hux
  exact (Real.rpow_pos_of_pos (abs_pos.mpr hux) params.p).ne' hx

/-- The finite original density mass is strictly positive. -/
theorem density_integral_pos {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) :
    0 < ∫ y, absPow params.p u y ∂lebesgue params.N := by
  have hnn (y : Space params.N) : 0 ≤ absPow params.p u y :=
    Real.rpow_nonneg (abs_nonneg (u y)) params.p
  have hzero : (∫ y, absPow params.p u y ∂lebesgue params.N) ≠ 0 := by
    intro hz
    exact hu.density_nonzeroAE hp ((integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall hnn) (hu.density_integrable hp)).1 hz)
  exact lt_of_le_of_ne (integral_nonneg hnn) hzero.symm

/-- At every point, strict potential positivity follows from the actual finite
row and nonzero density, with the singular singleton explicitly excluded a.e. -/
theorem potential_pos {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) (x : Space params.N) :
    0 < potential params u x := by
  letI : Nonempty (Fin params.N) := ⟨⟨0, hp.N_pos⟩⟩
  have hnn (y : Space params.N) : 0 ≤ rieszKernel params.N params.alpha (x - y) *
      absPow params.p u y :=
    mul_nonneg (rieszKernel_nonneg hp.alpha_pos hp.alpha_lt_N _)
      (Real.rpow_nonneg (abs_nonneg (u y)) params.p)
  have hVnn : 0 ≤ potential params u x := integral_nonneg hnn
  have hVne : potential params u x ≠ 0 := by
    intro hz
    have hzero : (fun y => rieszKernel params.N params.alpha (x - y) * absPow params.p u y)
        =ᵐ[lebesgue params.N] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hnn)
        (hu.potential_row_integrable hp x)).1 hz
    have haway : ∀ᵐ y ∂lebesgue params.N, y ≠ x := by
      simpa only [lebesgue] using (volume : Measure (Space params.N)).ae_ne x
    apply hu.density_nonzeroAE hp
    filter_upwards [hzero, haway] with y hy hyx
    change absPow params.p u y = 0
    change rieszKernel params.N params.alpha (x - y) * absPow params.p u y = 0 at hy
    have hxy : x - y ≠ 0 := fun h => hyx (sub_eq_zero.mp h).symm
    have hK := rieszKernel_pos_of_ne_zero hp.alpha_pos hp.alpha_lt_N hxy
    exact (mul_eq_zero.mp hy).resolve_left hK.ne'
  exact lt_of_le_of_ne hVnn hVne.symm

/-- The unchanged weak radial witness pays the existing essential-tail decay
criterion once the genuine original density L1 has been derived. -/
theorem potential_tendsto_zero_of_weakRadial {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) :
    Tendsto (potential params u) (cocompact (Space params.N)) (𝓝 0) := by
  change Tendsto
    (TfcTf000.SmallSetInteraction.densityPotential params.N params.alpha (absPow params.p u))
    (cocompact (Space params.N)) (𝓝 0)
  exact TfcTf000.PotentialRegularity.densityPotential_tendsto_zero hp.1 hp.alpha_pos hp.alpha_lt_N
    (hu.density_integrable hp) (w.density_tail_small hp.1 hp.p_pos.le (hu.density_integrable hp))

end TfcTf000.IsSolution
end

-- Conjectures.Tfc.Tf004.OriginalSupport

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Original weak radial ground-state support in the p<=2 regimes

F036 translates the positive/support inputs of Newton G1a-G1b. The full
original IsGroundState and its real own-P comparison class are retained.
The only radial input is the frozen positive-radius WeakRadialWitness.
No positivity, support, trace, cost jet, or origin bound is assumed.

The published p<2 positive-patch perturbation is composed with the already
proved actual shell insertion and exact spatial restoration. This pays the
same original-ground conclusion without assuming a quotient maximizer.
All-point potential continuity/positivity comes from frozen original
SolutionPotential consumers. Assigned point values of the raw u are not
claimed continuous or positive; the witness is unconstrained at radius zero.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.OriginalPositiveInverse

open TfcTf000.RadialBoundary TfcTf000.BoundaryScalar TfcTf000.ShellAverages

/-- Supremum bookkeeping with an actually paid upper bound. -/
theorem supportRadius_pos_of_bddAbove {N : ℕ} {u : Profile N}
    (w : WeakRadialWitness u) (hN : 1 ≤ N) (hnz : NonzeroAE u)
    (hb : BddAbove w.positivityRadii) : 0 < w.supportRadius := by
  obtain ⟨r, hr, hp⟩ := w.exists_positive_radius hN hnz
  exact hr.trans_le (le_csSup hb ⟨hr, hp⟩)

theorem radial_positive_inside_of_bddAbove {N : ℕ} {u : Profile N}
    (w : WeakRadialWitness u) (hN : 1 ≤ N) (hnz : NonzeroAE u)
    {r : ℝ} (hr : 0 < r) (hrR : r < w.supportRadius) : 0 < w.radial r := by
  obtain ⟨s, hs, hrs⟩ :=
    exists_lt_of_lt_csSup (w.positivityRadii_nonempty hN hnz) hrR
  exact hs.2.trans_le (w.antitone hr hs.1 hrs.le)

theorem radial_zero_outside_of_bddAbove {N : ℕ} {u : Profile N}
    (w : WeakRadialWitness u) (hN : 1 ≤ N) (hnz : NonzeroAE u)
    (hb : BddAbove w.positivityRadii) {r : ℝ} (hRr : w.supportRadius < r) :
    w.radial r = 0 := by
  have hr := (supportRadius_pos_of_bddAbove w hN hnz hb).trans hRr
  by_contra hz
  have hs : 0 < w.radial r :=
    lt_of_le_of_ne (w.nonnegative r hr) (fun h => hz h.symm)
  exact (not_le_of_gt hRr) (le_csSup hb ⟨hr, hs⟩)

theorem ae_zero_outside_ball_of_bddAbove {N : ℕ} {u : Profile N}
    (w : WeakRadialWitness u) (hN : 1 ≤ N) (hnz : NonzeroAE u)
    (hb : BddAbove w.positivityRadii) :
    ∀ᵐ x ∂lebesgue N, x ∉ Metric.ball (0 : Space N) w.supportRadius → u x = 0 := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hR := supportRadius_pos_of_bddAbove w hN hnz hb
  have hnull : lebesgue N (Metric.sphere (0 : Space N) w.supportRadius) = 0 :=
    Measure.addHaar_sphere_of_ne_zero (lebesgue N) 0 hR.ne'
  have hne : ∀ᵐ x ∂lebesgue N, x ∉ Metric.sphere (0 : Space N) w.supportRadius :=
    measure_eq_zero_iff_ae_notMem.mp hnull
  filter_upwards [w.ae_eq, hne] with x hx hxne hxout
  have hxR : w.supportRadius ≤ ‖x‖ := by
    simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hxout
  have hxneq : ‖x‖ ≠ w.supportRadius := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hxne
  rw [hx]
  exact radial_zero_outside_of_bddAbove w hN hnz hb (lt_of_le_of_ne hxR hxneq.symm)

/-- Positive equation-valid interior points pay the true boundary value.
For p=2 the zero trace is handled by the constant s^0=1, with no division
at the trace. For p<2 all powers extend continuously to zero. -/
theorem boundary_at_finite_support_le_two {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (hp2 : params.p ≤ 2) (hb : BddAbove w.positivityRadii)
    {x : Space params.N} (hx : ‖x‖ = w.supportRadius) :
    potential params u x =
      boundaryNonlinearity params.p params.q (w.innerTrace w.supportRadius) := by
  classical
  have hR := supportRadius_pos_of_bddAbove w hp.1 hu.2.2.1 hb
  have hhalf : 0 < w.supportRadius / 2 := half_pos hR
  have hhalfR : w.supportRadius / 2 < w.supportRadius := half_lt_self hR
  have hP : ∀ᵐ y ∂lebesgue params.N,
      u y = w.radial ‖y‖ ∧
        u y + u y ^ (params.q - 1) = potential params u y * u y ^ (params.p - 1) :=
    w.ae_eq.and hu.2.2.2
  have hex : ∀ n : ℕ, ∃ y,
      y ∈ Metric.ball x (1 / ((n : ℝ) + 1)) ∩
        innerStrip params.N w.supportRadius (w.supportRadius / 2) ∧
      (u y = w.radial ‖y‖ ∧
        u y + u y ^ (params.q - 1) = potential params u y * u y ^ (params.p - 1)) := by
    intro n
    exact exists_mem_ball_inter_innerStrip_of_ae hR hx hhalf hhalfR
      (by positivity) hP
  choose y hy hyP using hex
  have hdist : Tendsto (fun n => dist (y n) x) atTop (𝓝 0) :=
    squeeze_zero (fun n => dist_nonneg)
      (fun n => (Metric.mem_ball.mp (hy n).1).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hyT : Tendsto y atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.mpr hdist
  have hnormT : Tendsto (fun n => ‖y n‖) atTop (𝓝 w.supportRadius) := by
    simpa only [hx] using hyT.norm
  have hnormL : Tendsto (fun n => ‖y n‖) atTop (𝓝[<] w.supportRadius) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hnormT, Eventually.of_forall fun n => (hy n).2.2⟩
  have hradT : Tendsto (fun n => w.radial ‖y n‖) atTop
      (𝓝 (w.innerTrace w.supportRadius)) := (w.tendsto_innerTrace hR).comp hnormL
  have huT : Tendsto (fun n => u (y n)) atTop (𝓝 (w.innerTrace w.supportRadius)) :=
    Filter.Tendsto.congr' (Eventually.of_forall fun n => (hyP n).1.symm) hradT
  have hVT : Tendsto (fun n => potential params u (y n)) atTop (𝓝 (potential params u x)) :=
    (hu.potential_continuous hp).continuousAt.tendsto.comp hyT
  have hupos : ∀ n, 0 < u (y n) := by
    intro n
    rw [(hyP n).1]
    have hnlow : w.supportRadius - w.supportRadius / 2 < ‖y n‖ := (hy n).2.1
    have hnpos : 0 < ‖y n‖ := by linarith
    exact radial_positive_inside_of_bddAbove w hp.1 hu.2.2.1 hnpos (hy n).2.2
  have hF : Tendsto (fun n => boundaryNonlinearity params.p params.q (u (y n))) atTop
      (𝓝 (boundaryNonlinearity params.p params.q (w.innerTrace w.supportRadius))) := by
    exact (huT.rpow_const (Or.inr (sub_nonneg.mpr hp2))).add
      (huT.rpow_const (Or.inr (sub_pos.mpr hp.q_gt_p).le))
  have hW : Tendsto (fun n => potential params u (y n)) atTop
      (𝓝 (boundaryNonlinearity params.p params.q (w.innerTrace w.supportRadius))) :=
    Filter.Tendsto.congr'
      (Eventually.of_forall fun n =>
        (boundaryNonlinearity_of_equation (hupos n) (hyP n).2).symm) hF
  exact tendsto_nhds_unique hVT hW

private theorem localCost_lt_boundary_product_le_two {p q lam V : ℝ}
    (hp : 0 < p) (hp2 : p ≤ 2) (hpq : p < q) (hlam : 0 < lam)
    (hV : V = boundaryNonlinearity p q lam) : localCost q lam < V * lam ^ p / p := by
  rw [boundary_interaction hlam hV]
  have hA : lam ^ 2 / 2 ≤ lam ^ 2 / p :=
    div_le_div_of_nonneg_left (sq_nonneg _) hp hp2
  have hB : lam ^ q / q < lam ^ q / p :=
    div_lt_div_of_pos_left (Real.rpow_pos_of_pos hlam _) hp hpq
  calc
    localCost q lam = lam ^ 2 / 2 + lam ^ q / q := rfl
    _ < lam ^ 2 / p + lam ^ q / p := add_lt_add_of_le_of_lt hA hB
    _ = (lam ^ 2 + lam ^ q) / p := (add_div _ _ _).symm

/-- Full original minimality excludes a positive finite inner trace when
p<=2. The actual inserted shell family and its jets are already proved. -/
theorem ground_no_positive_finite_trace_le_two {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (hp2 : params.p ≤ 2)
    (hb : BddAbove w.positivityRadii) : ¬ 0 < w.innerTrace w.supportRadius := by
  intro hlam
  have hp := hu.isAdmissible
  have hR := supportRadius_pos_of_bddAbove w hp.1 hu.isSolution.2.2.1 hb
  let V := boundaryNonlinearity params.p params.q (w.innerTrace w.supportRadius)
  have hface : ∀ x, ‖x‖ = w.supportRadius → potential params u x = V :=
    fun _ hx => boundary_at_finite_support_le_two w hu.isSolution hp hp2 hb hx
  have htrace : UniformShellTrace (outerShell params.N w.supportRadius) (potential params u) V :=
    uniform_outerTrace_of_boundary_continuous hR
      (fun _ _ => (hu.isSolution.potential_continuous hp).continuousAt) hface
  have hzero := ae_zero_outside_ball_of_bddAbove w hp.1 hu.isSolution.2.2.1 hb
  obtain ⟨hw, hC, hD⟩ := GroundJump.outer_shell_cost_limits hu.isSolution.1 hp
    hu.isSolution.2.1 hu.isSolution.2.2.1 hR hlam hzero htrace
  have hmpos : ∀ᶠ eps : ℝ in 𝓝[>] 0, 0 < outerVolume params.N w.supportRadius eps := by
    filter_upwards [self_mem_nhdsWithin] with eps he
    exact outerVolume_pos hp.1 hR he
  have hineq := hu.normalized_first_variation_nonnegative (Eventually.of_forall hw)
    hmpos (outerVolume_tendsto_zero hR) hC hD
  have hcalc : (2 * V * (w.innerTrace w.supportRadius) ^ params.p) / (2 * params.p) =
      V * (w.innerTrace w.supportRadius) ^ params.p / params.p := by
    field_simp [hp.p_pos.ne']
  rw [hcalc] at hineq
  have hlt := localCost_lt_boundary_product_le_two hp.p_pos hp2 hp.q_gt_p hlam (V := V) rfl
  exact (not_lt_of_ge hineq) (sub_neg.mpr hlt)

/-- Every positive-radius value of the actual weak radial ground representative
is positive for p<2. The arbitrary raw representative is treated only a.e. -/
theorem ground_radial_positive_p_lt_two {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (hp2 : params.p < 2) :
    ∀ r > 0, 0 < w.radial r := by
  intro r hr
  have hp := hu.isAdmissible
  by_contra hpos
  have hz : w.radial r = 0 := le_antisymm (le_of_not_gt hpos) (w.nonnegative r hr)
  have hb : BddAbove w.positivityRadii := by
    refine ⟨r, ?_⟩
    intro s hs
    by_contra hsr
    have hrs : r < s := lt_of_not_ge hsr
    have hle := w.antitone hr hs.1 hrs.le
    rw [hz] at hle
    exact (not_le_of_gt hs.2) hle
  have hR := supportRadius_pos_of_bddAbove w hp.1 hu.isSolution.2.2.1 hb
  letI : Nonempty (Fin params.N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hp.1⟩⟩
  obtain ⟨x, hx⟩ := exists_norm_eq (Space params.N) hR.le
  have hV := boundary_at_finite_support_le_two w hu.isSolution hp hp2.le hb hx
  have hlam : 0 < w.innerTrace w.supportRadius := by
    by_contra h
    have hztrace : w.innerTrace w.supportRadius = 0 :=
      le_antisymm (le_of_not_gt h) (w.innerTrace_nonnegative hR)
    rw [hztrace, boundaryNonlinearity, Real.zero_rpow (sub_pos.mpr hp2).ne',
      Real.zero_rpow (sub_pos.mpr hp.q_gt_p).ne', zero_add] at hV
    exact (hu.isSolution.potential_pos hp x).ne' hV
  exact ground_no_positive_finite_trace_le_two w hu hp2.le hb hlam

theorem ground_positiveAE_p_lt_two {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (hp2 : params.p < 2) :
    ∀ᵐ x ∂lebesgue params.N, 0 < u x := by
  letI : Nonempty (Fin params.N) :=
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hu.isAdmissible.1⟩⟩
  have hne : ∀ᵐ x ∂lebesgue params.N, x ≠ 0 := by
    simpa [lebesgue] using (volume : Measure (Space params.N)).ae_ne (0 : Space params.N)
  filter_upwards [w.ae_eq, hne] with x hx hxne
  rw [hx]
  exact ground_radial_positive_p_lt_two w hu hp2 ‖x‖ (norm_pos_iff.mpr hxne)

/-- The p=2 finite support implication is already a true solution consequence;
zero boundary trace and continuity require the original ground hypothesis. -/
theorem exists_outer_zero_p_eq_two {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsSolution params u) (hp : params.IsAdmissible) (hp2 : params.p = 2) :
    ∃ A > 0, ∀ r > A, w.radial r = 0 := by
  have hdecay := hu.potential_tendsto_zero_of_weakRadial hp w
  have hsmall : ∀ᶠ x in cocompact (Space params.N), potential params u x < 1 :=
    hdecay.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨B, hB⟩ := Metric.closedBall_compl_subset_of_mem_cocompact hsmall (0 : Space params.N)
  let A : ℝ := max B 1
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨A, hA, ?_⟩
  intro r hr
  have hrpos : 0 < r := hA.trans hr
  by_contra hz
  have hpositive : 0 < w.radial r :=
    lt_of_le_of_ne (w.nonnegative r hrpos) (fun h => hz h.symm)
  let delta : ℝ := (r - A) / 2
  have hd : 0 < delta := by dsimp [delta]; linarith
  have hdr : delta < r := by dsimp [delta]; linarith
  have hP : ∀ᵐ x ∂lebesgue params.N,
      u x = w.radial ‖x‖ ∧
        u x + u x ^ (params.q - 1) = potential params u x * u x ^ (params.p - 1) :=
    w.ae_eq.and hu.2.2.2
  obtain ⟨x, hxstrip, hxP⟩ := exists_mem_innerStrip_of_ae hp.1 hrpos hd hdr hP
  have hxlow : r - delta < ‖x‖ := hxstrip.1
  have hxhigh : ‖x‖ < r := hxstrip.2
  have hxA : A < ‖x‖ := by dsimp [delta] at hxlow; linarith
  have hxpos : 0 < ‖x‖ := hA.trans hxA
  have hup : 0 < u x := by
    rw [hxP.1]
    exact hpositive.trans_le (w.antitone hxpos hrpos hxhigh.le)
  have hxout : x ∈ (Metric.closedBall (0 : Space params.N) B)ᶜ := by
    have hBX : B < ‖x‖ := (le_max_left B 1).trans_lt hxA
    simpa only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] using hBX
  have hVlt : potential params u x < 1 := hB hxout
  have hVeq := boundaryNonlinearity_of_equation hup hxP.2
  have hVge : 1 ≤ potential params u x := by
    rw [hVeq, hp2, boundaryNonlinearity]
    simpa only [sub_self, Real.rpow_zero, le_add_iff_nonneg_right] using
      Real.rpow_nonneg hup.le (params.q - 2)
  linarith

theorem positivityRadii_bddAbove_p_eq_two {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsSolution params u) (hp : params.IsAdmissible) (hp2 : params.p = 2) :
    BddAbove w.positivityRadii := by
  obtain ⟨A, _, hzero⟩ := exists_outer_zero_p_eq_two w hu hp hp2
  refine ⟨A, ?_⟩
  intro r hr
  by_contra h
  exact hr.2.ne' (hzero r (lt_of_not_ge h))

/-- Actual p=2 support and zero trace, with the true potential value one on
EVERY boundary sphere point. No boundary equation or zero trace is assumed. -/
theorem ground_support_p_eq_two {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (hp2 : params.p = 2) :
    0 < w.supportRadius ∧
    (∀ r > 0, r < w.supportRadius → 0 < w.radial r) ∧
    (∀ r > w.supportRadius, w.radial r = 0) ∧
    (∀ᵐ x ∂lebesgue params.N,
      x ∉ Metric.ball (0 : Space params.N) w.supportRadius → u x = 0) ∧
    w.innerTrace w.supportRadius = 0 ∧
    (∀ x, ‖x‖ = w.supportRadius → potential params u x = 1) := by
  have hp := hu.isAdmissible
  have hb := positivityRadii_bddAbove_p_eq_two w hu.isSolution hp hp2
  have hR := supportRadius_pos_of_bddAbove w hp.1 hu.isSolution.2.2.1 hb
  have htrace : w.innerTrace w.supportRadius = 0 := by
    apply le_antisymm
    · exact le_of_not_gt (ground_no_positive_finite_trace_le_two w hu hp2.le hb)
    · exact w.innerTrace_nonnegative hR
  refine ⟨hR, fun _ hr hrR => radial_positive_inside_of_bddAbove w hp.1
    hu.isSolution.2.2.1 hr hrR,
    fun _ hr => radial_zero_outside_of_bddAbove w hp.1 hu.isSolution.2.2.1 hb hr,
    ae_zero_outside_ball_of_bddAbove w hp.1 hu.isSolution.2.2.1 hb, htrace, ?_⟩
  intro x hx
  have heq := boundary_at_finite_support_le_two w hu.isSolution hp hp2.le hb hx
  simpa only [hp2, htrace, boundaryNonlinearity, sub_self, Real.rpow_zero,
    Real.zero_rpow (sub_pos.mpr hp.q_gt_two).ne', add_zero] using heq

end TfcTf000.OriginalPositiveInverse
end

end TF153Prior
