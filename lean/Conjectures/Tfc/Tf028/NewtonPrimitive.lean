import Conjectures.Tfc.Tf000.BoundaryScalar
import Conjectures.Tfc.Tf028.NewtonReaction
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Exact differential identities in the existing Newton noncrossing proof

F032 translates G2 and the differential comparison part of G5. These identities
take genuine one-variable functions and explicit differential equations. They
do not construct the original potential, its inverse radius, endpoint limits,
or positivity/noncrossing. No original-ground uniqueness is asserted here.
-/

noncomputable section

namespace TfcTf000.NewtonPohozaev

def amplitudePrimitive (p q s : ℝ) : ℝ :=
  (2 - p) / 2 * s ^ 2 + (q - p) / q * s ^ q

def radialJ (N : ℝ) (V w H K : ℝ → ℝ) (r : ℝ) : ℝ :=
  r ^ N * (w r ^ 2 / 2 + H (V r)) - N * r ^ (N - 1) * w r * K (V r)

def levelY (N : ℝ) (r w H K : ℝ → ℝ) (t : ℝ) : ℝ :=
  r t * w t / 2 + r t * H t / w t - N * K t

theorem amplitudePrimitive_hasDerivAt {p q s : ℝ} (hs : 0 < s) (hq : q ≠ 0) :
    HasDerivAt (amplitudePrimitive p q)
      ((2 - p) * s + (q - p) * s ^ (q - 1)) s := by
  have h := (((hasDerivAt_id s).pow 2).const_mul ((2 - p) / 2)).add
    ((Real.hasDerivAt_rpow_const (x := s) (p := q) (Or.inl hs.ne')).const_mul ((q - p) / q))
  apply h.congr_deriv
  simp only [id_eq, pow_one, mul_one]
  field_simp [hq]
  <;> ring

/-- The lower primitive constant really vanishes at the proved jump value. -/
theorem amplitudePrimitive_zero_of_jump_power {p q L : ℝ}
    (hL : 0 < L) (hq : q ≠ 0) (hqp : q - p ≠ 0)
    (hjump : L ^ (q - 2) = q * (p - 2) / (2 * (q - p))) :
    amplitudePrimitive p q L = 0 := by
  have hpow : L ^ q = L ^ (2 : ℕ) * L ^ (q - 2) := by
    rw [← Real.rpow_natCast L 2, ← Real.rpow_add hL]
    congr 1
    norm_num
  rw [amplitudePrimitive, hpow, hjump]
  field_simp [hq, hqp]
  <;> ring

theorem amplitudePrimitive_at_jumpValue {p q : ℝ} (hp : 2 < p) (hpq : p < q) :
    amplitudePrimitive p q (BoundaryScalar.jumpValue p q) = 0 := by
  have hq : 0 < q := by linarith
  have hbase : 0 < q * (p - 2) / (2 * (q - p)) := by positivity
  have hL : 0 < BoundaryScalar.jumpValue p q := Real.rpow_pos_of_pos hbase _
  apply amplitudePrimitive_zero_of_jump_power hL hq.ne' (sub_pos.mpr hpq).ne'
  unfold BoundaryScalar.jumpValue
  rw [← Real.rpow_mul hbase.le]
  have hq2 : q - 2 ≠ 0 := by linarith
  rw [one_div_mul_cancel hq2, Real.rpow_one]

/-- A genuine derivative of H/F, rather than an independent formal symbol K'. -/
theorem primitive_ratio_hasDerivAt {H F : ℝ → ℝ} {t Fp : ℝ}
    (hH : HasDerivAt H (F t) t) (hF : HasDerivAt F Fp t) (hnz : F t ≠ 0) :
    HasDerivAt (fun s => H s / F s) (1 - H t * Fp / (F t) ^ 2) t := by
  apply (hH.div hF hnz).congr_deriv
  field_simp [hnz]
  <;> ring

/-- Radial Pohozaev identity G2.3, with the actual ODE and primitive relation. -/
theorem radialJ_hasDerivAt {N x F Kp : ℝ} {V w H K : ℝ → ℝ}
    (hN : N ≠ 0) (hx : 0 < x)
    (hV : HasDerivAt V (-w x) x)
    (hw : HasDerivAt w (F - (N - 1) * w x / x) x)
    (hH : HasDerivAt H F (V x)) (hK : HasDerivAt K Kp (V x))
    (hHK : H (V x) = F * K (V x)) :
    HasDerivAt (radialJ N V w H K)
      (N * x ^ (N - 1) * (w x) ^ 2 * (Kp - (N - 2) / (2 * N))) x := by
  have hn := Real.hasDerivAt_rpow_const (x := x) (p := N) (Or.inl hx.ne')
  have hn1 := Real.hasDerivAt_rpow_const (x := x) (p := N - 1) (Or.inl hx.ne')
  have h := (hn.mul (((hw.pow 2).div_const 2).add (hH.comp x hV))).sub
    (((hn1.const_mul N).mul hw).mul (hK.comp x hV))
  apply h.congr_deriv
  have hp : x ^ N = x ^ (N - 1) * x := by
    calc
      _ = x ^ ((N - 1) + 1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hx, Real.rpow_one]
  have hp1 : x ^ ((N - 1) - 1) = x ^ (N - 1) / x := by
    rw [Real.rpow_sub hx, Real.rpow_one]
  dsimp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, id_eq]
  norm_num only [Pi.pow_apply, Function.comp_apply]
  rw [hp, hp1, hHK]
  field_simp [hx.ne', hN]
  <;> ring

/-- The quotient representation of Y uses nonzero physical slope. -/
theorem radialJ_quotient {N x : ℝ} {V w H K : ℝ → ℝ}
    (hx : 0 < x) (hw : w x ≠ 0) :
    radialJ N V w H K x / (x ^ (N - 1) * w x) =
      x * w x / 2 + x * H (V x) / w x - N * K (V x) := by
  have hpow : x ^ N = x ^ (N - 1) * x := by
    calc
      _ = x ^ ((N - 1) + 1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hx, Real.rpow_one]
  unfold radialJ
  rw [hpow]
  field_simp [hw, (Real.rpow_pos_of_pos hx (N - 1)).ne']
  <;> ring

/-- Inverse-level identity G2.4. Radius and slope obey their actual inverse ODE. -/
theorem levelY_hasDerivAt {N t F Kp : ℝ} {r w H K : ℝ → ℝ}
    (hN : N ≠ 0) (hr : r t ≠ 0) (hw : w t ≠ 0)
    (hdr : HasDerivAt r (-1 / w t) t)
    (hdw : HasDerivAt w ((N - 1) / r t - F / w t) t)
    (hdH : HasDerivAt H F t) (hdK : HasDerivAt K Kp t)
    (hHK : H t = F * K t) :
    HasDerivAt (levelY N r w H K)
      (-N * (Kp - (N - 2) / (2 * N)) + F / (w t) ^ 2 * levelY N r w H K t) t := by
  have h := (((hdr.mul hdw).div_const 2).add ((hdr.mul hdH).div hdw hw)).sub
    (hdK.const_mul N)
  apply h.congr_deriv
  unfold levelY
  dsimp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply]
  rw [hHK]
  field_simp [hN, hr, hw]
  <;> ring

/-- Subtracting two genuine Y equations retains the complete shared term. -/
theorem level_difference_hasDerivAt {Y1 Y2 : ℝ → ℝ} {N Phi F w1 w2 t : ℝ}
    (h1 : HasDerivAt Y1 (-N * Phi + F / w1 ^ 2 * Y1 t) t)
    (h2 : HasDerivAt Y2 (-N * Phi + F / w2 ^ 2 * Y2 t) t) :
    HasDerivAt (fun s => Y1 s - Y2 s)
      (F / w1 ^ 2 * (Y1 t - Y2 t) + F * Y2 t * (1 / w1 ^ 2 - 1 / w2 ^ 2)) t := by
  apply (h1.sub h2).congr_deriv
  ring

theorem compact_boundary_levelY {N beta R : ℝ} {r w H K : ℝ → ℝ}
    (hR : R ≠ 0) (hr : r beta = R) (hw : w beta = (N - 2) * beta / R)
    (hH : H beta = 0) (hK : K beta = 0) :
    levelY N r w H K beta = (N - 2) * beta / 2 := by
  simp only [levelY, hr, hw, hH, hK, mul_zero, zero_div, add_zero, sub_zero]
  field_simp [hR]
  <;> ring

end TfcTf000.NewtonPohozaev
end
end


section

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
end
end
