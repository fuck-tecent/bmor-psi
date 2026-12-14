import Conjectures.Tfc.Tf010.NewtonPohozaev
import Conjectures.Tfc.Tf010.NewtonReaction
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# The actual normalized reaction primitive in all original Newton regimes

F027 / G2.1. The actual inverse amplitude determines the source primitive.
Its derivative is proved to be the actual reaction, its lower constant is
proved zero, and FTC identifies it with the literal integral from beta.
The p>2 lower constant uses the already proved exact J-STRICT jump law.
No primitive identity, integration constant or abstract H/F datum is assumed.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace TfcTf000.NewtonPrimitive

open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse
open TfcTf000.NewtonCompact TfcTf000.NewtonReaction TfcTf000.NewtonPohozaev

def sourceAmplitude (params : Parameters) (t : ℝ) : ℝ :=
  if params.p < 2 then branchInverse params.p params.q 0 t
  else if params.p = 2 then quadraticInverse params.q t
  else branchInverse params.p params.q (jumpValue params.p params.q) t

def sourcePrimitive (params : Parameters) (t : ℝ) : ℝ :=
  amplitudePrimitive params.p params.q (sourceAmplitude params t)

def sourceRatio (params : Parameters) (t : ℝ) : ℝ :=
  sourcePrimitive params t / sourceReaction params t

/-- This equality is literal for the chosen branch definitions, including
their unused defaults outside the source level ray. -/
theorem sourceReaction_eq_amplitude_power (params : Parameters) (t : ℝ) :
    sourceReaction params t = (sourceAmplitude params t) ^ params.p := by
  by_cases hp2 : params.p < 2
  · simp only [sourceReaction, sourceAmplitude, if_pos hp2, branchDensity]
  · by_cases heq : params.p = 2
    · simp [sourceReaction, sourceAmplitude, hp2, heq]
    · simp only [sourceReaction, sourceAmplitude, if_neg hp2, if_neg heq, branchDensity]

/-- The frozen original branch theorems pay the positive amplitude, right
inverse, nondegenerate scalar derivative and smooth inverse above beta. -/
theorem sourceAmplitude_branch_properties {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params < t) :
    0 < sourceAmplitude params t ∧
      boundaryNonlinearity params.p params.q (sourceAmplitude params t) = t ∧
      0 < deriv (boundaryNonlinearity params.p params.q) (sourceAmplitude params t) ∧
      ContDiffAt ℝ ∞ (sourceAmplitude params) t := by
  rcases lt_trichotomy params.p 2 with hp2 | hp2 | hp2
  · have hm := boundary_strictMonoOn_le_two hp2.le hp.q_gt_p
    have hc : ContinuousOn (boundaryNonlinearity params.p params.q) (Ici 0) :=
      (boundary_continuous_le_two hp2.le hp.q_gt_p).continuousOn
    have hb : boundaryNonlinearity params.p params.q 0 < t := by
      rw [boundary_zero_p_lt_two hp2 hp.q_gt_p]
      simpa only [sourceLevel, if_pos hp2] using ht
    have hs := branchInverse_gt hm hc hp.q_gt_p hb
    have heq : sourceAmplitude params = branchInverse params.p params.q 0 := by
      funext y
      simp only [sourceAmplitude, if_pos hp2]
    simp only [heq]
    exact ⟨hs, (branchInverse_mem_and_right hm hc hp.q_gt_p hb.le).2,
      boundary_derivative_pos_le_two hp2.le hp.q_gt_p hs,
      branchInverse_contDiffAt (show (0 : ℝ) ≤ 0 from le_rfl) hm hc hp.q_gt_p
        (fun s hs' => boundary_derivative_pos_le_two hp2.le hp.q_gt_p hs') hb⟩
  · have hn : ¬ params.p < 2 := by rw [hp2]; exact lt_irrefl 2
    have ht1 : 1 < t := by
      simpa only [sourceLevel, if_neg hn, compactLevel, if_pos hp2] using ht
    have hs : 0 < quadraticInverse params.q t := by
      rw [quadraticInverse, max_eq_left (sub_pos.mpr ht1).le]
      exact Real.rpow_pos_of_pos (sub_pos.mpr ht1) _
    have hright : boundaryNonlinearity params.p params.q (quadraticInverse params.q t) = t := by
      rw [hp2, boundaryNonlinearity, quadraticInverse,
        max_eq_left (sub_pos.mpr ht1).le, sub_self, Real.rpow_zero,
        Real.rpow_inv_rpow (sub_pos.mpr ht1).le (sub_pos.mpr hp.q_gt_two).ne']
      ring
    have heq : sourceAmplitude params = quadraticInverse params.q := by
      funext y
      simp only [sourceAmplitude, if_neg hn, if_pos hp2]
    simp only [heq]
    exact ⟨hs, hright, boundary_derivative_pos_le_two hp2.le hp.q_gt_p hs,
      quadraticInverse_contDiffAt hp.q_gt_two ht1⟩
  · have hn : ¬ params.p < 2 := not_lt_of_ge hp2.le
    have hL := TfcTf000.Endpoint.jumpValue_pos hp2 hp.q_gt_p
    have hm := TfcTf000.Endpoint.boundary_strictMonoOn_jump_branch hp2 hp.q_gt_p
    have hc : ContinuousOn (boundaryNonlinearity params.p params.q)
        (Ici (jumpValue params.p params.q)) := by
      intro s hs
      exact (hasDerivAt_boundaryNonlinearity (hL.trans_le hs)).continuousAt.continuousWithinAt
    have hb : boundaryNonlinearity params.p params.q (jumpValue params.p params.q) < t := by
      simpa only [sourceLevel, if_neg hn, compactLevel, if_neg (ne_of_gt hp2)] using ht
    have hs := branchInverse_gt hm hc hp.q_gt_p hb
    have heq : sourceAmplitude params = branchInverse params.p params.q (jumpValue params.p params.q) := by
      funext y
      simp only [sourceAmplitude, if_neg hn, if_neg (ne_of_gt hp2)]
    simp only [heq]
    exact ⟨hL.trans hs, (branchInverse_mem_and_right hm hc hp.q_gt_p hb.le).2,
      TfcTf000.Endpoint.boundary_derivative_pos_on_jump_branch hp2 hp.q_gt_p hs.le,
      jump_branch_contDiffAt hp2 hp.q_gt_p hb⟩

/-- Original inverse continuity includes the actual lower endpoint. -/
theorem sourceAmplitude_continuousOn {params : Parameters} (hp : params.IsAdmissible) :
    ContinuousOn (sourceAmplitude params) (Ici (sourceLevel params)) := by
  rcases lt_trichotomy params.p 2 with hp2 | hp2 | hp2
  · have heq : sourceAmplitude params = branchInverse params.p params.q 0 := by
      funext y; simp only [sourceAmplitude, if_pos hp2]
    rw [heq]
    simpa only [sourceLevel, if_pos hp2, boundary_zero_p_lt_two hp2 hp.q_gt_p] using
      branchInverse_continuousOn (boundary_strictMonoOn_le_two hp2.le hp.q_gt_p)
        (boundary_continuous_le_two hp2.le hp.q_gt_p).continuousOn hp.q_gt_p
  · have hn : ¬ params.p < 2 := by rw [hp2]; exact lt_irrefl 2
    have heq : sourceAmplitude params = quadraticInverse params.q := by
      funext y; simp only [sourceAmplitude, if_neg hn, if_pos hp2]
    rw [heq]
    exact (quadraticInverse_continuous hp.q_gt_two).continuousOn
  · have hn : ¬ params.p < 2 := not_lt_of_ge hp2.le
    have heq : sourceAmplitude params = branchInverse params.p params.q (jumpValue params.p params.q) := by
      funext y; simp only [sourceAmplitude, if_neg hn, if_neg (ne_of_gt hp2)]
    rw [heq]
    simpa only [sourceLevel, if_neg hn, compactLevel, if_neg (ne_of_gt hp2)] using
      jump_branch_continuousOn hp2 hp.q_gt_p

/-- The actual amplitude inverse derivative is obtained from its proved
right identity and smoothness; no inverse derivative is prescribed. -/
theorem sourceAmplitude_hasDerivAt {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params < t) :
    HasDerivAt (sourceAmplitude params)
      (deriv (boundaryNonlinearity params.p params.q) (sourceAmplitude params t))⁻¹ t := by
  have hs := sourceAmplitude_branch_properties hp ht
  have hd := (hs.2.2.2.differentiableAt (by simp)).hasDerivAt
  have hf := (hasDerivAt_boundaryNonlinearity (p := params.p) (q := params.q) hs.1).differentiableAt.hasDerivAt
  have hi : HasDerivAt (fun y : ℝ => y)
      (deriv (boundaryNonlinearity params.p params.q) (sourceAmplitude params t) *
        deriv (sourceAmplitude params) t) t := by
    apply (hf.comp t hd).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with y hy
    exact (sourceAmplitude_branch_properties hp (mem_Ioi.mp hy)).2.1.symm
  have hmul := hi.deriv
  simp only [deriv_id''] at hmul
  apply hd.congr_deriv
  rw [← one_div]
  apply (eq_div_iff hs.2.2.1.ne').mpr
  simpa only [mul_comm] using hmul.symm

/-- The actual reaction derivative follows from the genuine inverse branch. -/
theorem sourceReaction_hasDerivAt {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params < t) :
    HasDerivAt (sourceReaction params)
      (params.p * (sourceAmplitude params t) ^ (params.p - 1) /
        deriv (boundaryNonlinearity params.p params.q) (sourceAmplitude params t)) t := by
  have hs := sourceAmplitude_branch_properties hp ht
  have hd := (sourceAmplitude_hasDerivAt hp ht).rpow_const (p := params.p) (Or.inl hs.1.ne')
  have hd' : HasDerivAt (fun y : ℝ => (sourceAmplitude params y) ^ params.p)
      (params.p * (sourceAmplitude params t) ^ (params.p - 1) /
        deriv (boundaryNonlinearity params.p params.q) (sourceAmplitude params t)) t := by
    apply hd.congr_deriv
    simp only [div_eq_mul_inv]
    ring
  exact hd'.congr_of_eventuallyEq
    (Eventually.of_forall (fun y => sourceReaction_eq_amplitude_power params y))

private theorem amplitudeDerivative_eq_density_mul {p q s : ℝ} (hs : 0 < s) :
    (2 - p) * s + (q - p) * s ^ (q - 1) =
      s ^ p * deriv (boundaryNonlinearity p q) s := by
  have hp : s ^ p * s ^ (1 - p) = s := by
    rw [← Real.rpow_add hs]
    have he : p + (1 - p) = 1 := by ring
    rw [he, Real.rpow_one]
  have hq : s * s ^ (q - 2) = s ^ (q - 1) := by
    calc
      _ = s ^ (1 : ℝ) * s ^ (q - 2) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hs]; congr 1; ring
  rw [(hasDerivAt_boundaryNonlinearity hs).deriv]
  symm
  calc
    _ = s * (-(p - 2) + (q - p) * s ^ (q - 2)) := by rw [← mul_assoc, hp]
    _ = (2 - p) * s + (q - p) * (s * s ^ (q - 2)) := by ring
    _ = _ := by rw [hq]

/-- Chain rule gives the actual normalized primitive derivative H'=F. -/
theorem sourcePrimitive_hasDerivAt {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params < t) :
    HasDerivAt (sourcePrimitive params) (sourceReaction params t) t := by
  have hs := sourceAmplitude_branch_properties hp ht
  have hq : params.q ≠ 0 := (lt_trans (by norm_num : (0 : ℝ) < 2) hp.q_gt_two).ne'
  change HasDerivAt ((amplitudePrimitive params.p params.q) ∘ sourceAmplitude params) _ t
  apply ((amplitudePrimitive_hasDerivAt hs.1 hq).comp t
    (sourceAmplitude_hasDerivAt hp ht)).congr_deriv
  rw [amplitudeDerivative_eq_density_mul hs.1, sourceReaction_eq_amplitude_power,
    mul_assoc, mul_inv_cancel₀ hs.2.2.1.ne', mul_one]

/-- The lower integration constant is zero in EACH original regime. -/
theorem sourcePrimitive_at_sourceLevel {params : Parameters} (hp : params.IsAdmissible) :
    sourcePrimitive params (sourceLevel params) = 0 := by
  have hq : params.q ≠ 0 := (lt_trans (by norm_num : (0 : ℝ) < 2) hp.q_gt_two).ne'
  rcases lt_trichotomy params.p 2 with hp2 | hp2 | hp2
  · have hl := branchInverse_left (boundary_strictMonoOn_le_two hp2.le hp.q_gt_p)
      (show (0 : ℝ) ≤ 0 from le_rfl)
    rw [boundary_zero_p_lt_two hp2 hp.q_gt_p] at hl
    rw [sourcePrimitive, sourceLevel, if_pos hp2, sourceAmplitude, if_pos hp2, hl]
    simp only [amplitudePrimitive, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      Real.zero_rpow hq, mul_zero, add_zero]
  · have hn : ¬ params.p < 2 := by rw [hp2]; exact lt_irrefl 2
    rw [sourcePrimitive, sourceLevel, if_neg hn, compactLevel, if_pos hp2,
      sourceAmplitude, if_neg hn, if_pos hp2, quadraticInverse_at_one hp.q_gt_two]
    simp only [amplitudePrimitive, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      Real.zero_rpow hq, mul_zero, add_zero]
  · have hn : ¬ params.p < 2 := not_lt_of_ge hp2.le
    rw [sourcePrimitive, sourceLevel, if_neg hn, compactLevel, if_neg (ne_of_gt hp2),
      sourceAmplitude, if_neg hn, if_neg (ne_of_gt hp2), (jump_branch_at_boundary hp2 hp.q_gt_p).1]
    exact amplitudePrimitive_at_jumpValue hp2 hp.q_gt_p

/-- The actual primitive remains continuous at its normalized lower endpoint. -/
theorem sourcePrimitive_continuousOn {params : Parameters} (hp : params.IsAdmissible) :
    ContinuousOn (sourcePrimitive params) (Ici (sourceLevel params)) := by
  have hq : 0 ≤ params.q := le_trans (by norm_num : (0 : ℝ) ≤ 2) hp.q_gt_two.le
  have hc : Continuous (amplitudePrimitive params.p params.q) := by
    change Continuous (fun s : ℝ => (2 - params.p) / 2 * s ^ (2 : ℕ) +
      (params.q - params.p) / params.q * s ^ params.q)
    exact ((continuous_id.pow 2).const_mul ((2 - params.p) / 2)).add
      ((continuous_id.rpow_const (fun _ => Or.inr hq)).const_mul ((params.q - params.p) / params.q))
  change ContinuousOn ((amplitudePrimitive params.p params.q) ∘ sourceAmplitude params) _
  exact hc.comp_continuousOn (sourceAmplitude_continuousOn hp)

/-- The inverse reaction is continuous from its actual lower level. It is
not extended by zero across a p>2 jump in this statement. -/
theorem sourceReaction_continuousOn {params : Parameters} (hp : params.IsAdmissible) :
    ContinuousOn (sourceReaction params) (Ici (sourceLevel params)) := by
  have heq : sourceReaction params = (fun y : ℝ => (sourceAmplitude params y) ^ params.p) := by
    funext y
    exact sourceReaction_eq_amplitude_power params y
  rw [heq]
  exact (sourceAmplitude_continuousOn hp).rpow_const (fun _ _ => Or.inr hp.p_pos.le)

/-- The source algebraic primitive equals the literal normalized reaction
integral. This proves the exact G2.1 normalization rather than assuming it. -/
theorem sourcePrimitive_eq_integral {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params ≤ t) :
    sourcePrimitive params t = ∫ y in sourceLevel params..t, sourceReaction params y := by
  have hsub : Icc (sourceLevel params) t ⊆ Ici (sourceLevel params) :=
    fun _ hx => mem_Ici.mpr hx.1
  have hi : IntervalIntegrable (sourceReaction params) volume (sourceLevel params) t :=
    ((sourceReaction_continuousOn hp).mono hsub).intervalIntegrable_of_Icc ht
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    ((sourcePrimitive_continuousOn hp).mono hsub)
    (fun y hy => sourcePrimitive_hasDerivAt hp hy.1) hi
  rw [sourcePrimitive_at_sourceLevel hp, sub_zero] at h
  exact h.symm

/-- Positivity of the ACTUAL normalized primitive above its source level. -/
theorem sourcePrimitive_pos {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params < t) : 0 < sourcePrimitive params t := by
  have hm : StrictMonoOn (sourcePrimitive params) (Ici (sourceLevel params)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (sourcePrimitive_continuousOn hp)
    intro y hy
    have hy' : sourceLevel params < y := by simpa only [interior_Ici, mem_Ioi] using hy
    rw [(sourcePrimitive_hasDerivAt hp hy').deriv]
    exact sourceReaction_pos hp hy'
  have h := hm (mem_Ici.mpr (le_refl (sourceLevel params))) (mem_Ici.mpr ht.le) ht
  simpa only [sourcePrimitive_at_sourceLevel hp] using h

/-- K is the literal ratio H/F and has the actual derivative required by
the frozen Pohozaev identity, with genuine primitive and reaction inputs. -/
theorem sourceRatio_hasDerivAt {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params < t) :
    HasDerivAt (sourceRatio params)
      (1 - sourcePrimitive params t * deriv (sourceReaction params) t /
        (sourceReaction params t) ^ 2) t := by
  exact primitive_ratio_hasDerivAt (sourcePrimitive_hasDerivAt hp ht)
    ((sourceReaction_contDiffAt hp ht).differentiableAt (by simp)).hasDerivAt
    (sourceReaction_pos hp ht).ne'

/-- The normalized ratio vanishes at the lower endpoint in every regime. -/
theorem sourceRatio_at_sourceLevel {params : Parameters} (hp : params.IsAdmissible) :
    sourceRatio params (sourceLevel params) = 0 := by
  simp only [sourceRatio, sourcePrimitive_at_sourceLevel hp, zero_div]

end TfcTf000.NewtonPrimitive
