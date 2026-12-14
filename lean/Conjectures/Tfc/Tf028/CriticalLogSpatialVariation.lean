import Conjectures.Tfc.Tf028.CriticalLogLogVariation
import Conjectures.Tfc.Tf028.CriticalLogTransportGeometry
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Function.Jacobian

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# The actual Section 7 mass-preserving spatial variation

F045 / TF028. This one group constructs the source compact C1 field,
the literal global map id+tX, its genuine inverse and positive Jacobian,
legal full L1/Lbeta competitors, both actual integral derivatives, and
the original stationarity identity. Every N>=1 and beta>1 is retained.
No competitor height, support or L2 hypothesis is introduced.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace TfcTf000.CriticalLog

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

def logSpatialMap {N : ℕ} (X : Space N → Space N) (t : ℝ) :
    Space N → Space N := fun x => x + t • X x

def logSpatialJacobian {N : ℕ} (X : Space N → Space N) (t : ℝ) :
    Profile N := fun x =>
      (ContinuousLinearMap.id ℝ (Space N) + t • fderiv ℝ X x).toLinearMap.det

def logSpatialDensity {N : ℕ} (rho : Profile N)
    (X : Space N → Space N) (t : ℝ) : Profile N := fun y =>
  rho (Function.invFun (logSpatialMap X t) y) /
    logSpatialJacobian X t (Function.invFun (logSpatialMap X t) y)

def logSpatialDivergence {N : ℕ} (X : Space N → Space N) : Profile N :=
  fun x => LinearMap.trace ℝ (Space N) (fderiv ℝ X x).toLinearMap

def logPairedTangent {N : ℕ} (X : Space N → Space N)
    (z : Space N × Space N) : ℝ :=
  inner ℝ (z.1 - z.2) (X z.1 - X z.2) / ‖z.1 - z.2‖ ^ 2

def logSpatialFreeEnergy {N : ℕ} (beta : ℝ) (rho : Profile N)
    (X : Space N → Space N) (t : ℝ) : ℝ :=
  logMu N beta * localLq beta (logSpatialDensity rho X t) -
    logPairEnergy (logSpatialDensity rho X t)

private def radialPrimitiveLinearExtension (R : ℝ) (H d : ℝ → ℝ) :
    ℝ → ℝ := fun r =>
  if r ≤ R then H r else H R + d R * (r - R)

private def radialPrimitiveDerivativeExtension (R : ℝ) (d : ℝ → ℝ) :
    ℝ → ℝ := fun r => if r ≤ R then d r else d R

private def radialPrimitiveField (N : ℕ) (R : ℝ) (H d : ℝ → ℝ) :
    Space N → Space N := fun x =>
  (radialPrimitiveLinearExtension R H d ‖x‖ / ‖x‖) • x

private def radialPrimitiveFieldDerivative (N : ℕ) (R q : ℝ)
    (H d : ℝ → ℝ) : Space N → (Space N →L[ℝ] Space N) := fun x =>
  if x = 0 then q • ContinuousLinearMap.id ℝ (Space N) else
    (radialPrimitiveLinearExtension R H d ‖x‖ / ‖x‖) •
        ContinuousLinearMap.id ℝ (Space N) +
      ((radialPrimitiveDerivativeExtension R d ‖x‖ -
        radialPrimitiveLinearExtension R H d ‖x‖ / ‖x‖) / ‖x‖ ^ 2) •
        (innerSL ℝ x).smulRight x

private theorem radialPrimitiveLinearExtension_hasDerivAt
    {R : ℝ} (hR : 0 < R) {H d : ℝ → ℝ}
    (hH : ContinuousOn H (Icc 0 R))
    (hderiv : ∀ r ∈ Icc 0 R, HasDerivWithinAt H (d r) (Icc 0 R) r) :
    ∀ r : ℝ, 0 < r →
      HasDerivAt (radialPrimitiveLinearExtension R H d)
        (radialPrimitiveDerivativeExtension R d r) r := by
  intro r hr
  by_cases hlt : r < R
  · have hi : r ∈ Ioo (0 : ℝ) R := ⟨hr, hlt⟩
    have heq : radialPrimitiveLinearExtension R H d =ᶠ[𝓝 r] H := by
      filter_upwards [Icc_mem_nhds hr hlt] with s hs
      simp only [radialPrimitiveLinearExtension, if_pos hs.2]
    have hd := (hderiv r ⟨hr.le, hlt.le⟩).hasDerivAt (Icc_mem_nhds hr hlt)
    simpa only [radialPrimitiveDerivativeExtension, if_pos hlt.le] using
      hd.congr_of_eventuallyEq heq
  · by_cases heq : r = R
    · subst r
      have hleft : HasDerivWithinAt (radialPrimitiveLinearExtension R H d)
          (d R) (Icc 0 R) R :=
        (hderiv R ⟨hR.le, le_rfl⟩).congr
          (fun s hs => by simp only [radialPrimitiveLinearExtension, if_pos hs.2])
          (by simp only [radialPrimitiveLinearExtension, if_pos le_rfl])
      have hright : HasDerivWithinAt (radialPrimitiveLinearExtension R H d)
          (d R) (Ici R) R := by
        have ha : HasDerivAt (fun s : ℝ => H R + d R * (s - R)) (d R) R := by
          have hraw := (((hasDerivAt_id R).sub_const R).const_mul (d R)).const_add (H R)
          change HasFDerivAt (fun s : ℝ => H R + d R * (s - R))
            (ContinuousLinearMap.toSpanSingleton ℝ (d R)) R
          apply HasFDerivAt.of_isLittleOTVS
          simpa only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
            id_eq, one_mul, mul_one] using hraw.hasFDerivAt.isLittleOTVS
        apply ha.hasDerivWithinAt.congr
        · intro s hs
          by_cases hsR : s = R
          · simp only [hsR, radialPrimitiveLinearExtension, if_pos le_rfl,
              sub_self, mul_zero, add_zero]
          · have hgt : R < s := lt_of_le_of_ne hs (Ne.symm hsR)
            simp only [radialPrimitiveLinearExtension, if_neg (not_le.mpr hgt)]
        · simp only [radialPrimitiveLinearExtension, if_pos le_rfl,
            sub_self, mul_zero, add_zero]
      have hunion : Icc (0 : ℝ) R ∪ Ici R = Ici 0 := by
        ext s
        constructor
        · rintro (hs | hs)
          · exact hs.1
          · exact hR.le.trans hs
        · intro hs
          by_cases hsR : s ≤ R
          · exact Or.inl ⟨hs, hsR⟩
          · exact Or.inr (not_le.mp hsR).le
      have hd := hleft.union hright
      rw [hunion] at hd
      simpa only [radialPrimitiveDerivativeExtension, if_pos le_rfl] using
        hd.hasDerivAt (Ici_mem_nhds hR)
    · have hgt : R < r := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      have hevent : radialPrimitiveLinearExtension R H d =ᶠ[𝓝 r]
          (fun s : ℝ => H R + d R * (s - R)) := by
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        have hs' : R < s := hs
        simp only [radialPrimitiveLinearExtension, if_neg (not_le.mpr hs')]
      have ha : HasDerivAt (fun s : ℝ => H R + d R * (s - R)) (d R) r := by
        have hraw := (((hasDerivAt_id r).sub_const R).const_mul (d R)).const_add (H R)
        change HasFDerivAt (fun s : ℝ => H R + d R * (s - R))
          (ContinuousLinearMap.toSpanSingleton ℝ (d R)) r
        apply HasFDerivAt.of_isLittleOTVS
        simpa only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
          id_eq, one_mul, mul_one] using hraw.hasFDerivAt.isLittleOTVS
      simpa only [radialPrimitiveDerivativeExtension, if_neg (not_le.mpr hgt)] using
        ha.congr_of_eventuallyEq hevent

private theorem logNormLine_hasDerivAt {N : ℕ}
    {a b : Space N} {t : ℝ} (h : a + t • b ≠ 0) :
    HasDerivAt (fun s : ℝ => Real.log ‖a + s • b‖)
      (inner ℝ (a + t • b) b / ‖a + t • b‖ ^ 2) t := by
  have hline : HasDerivAt (fun s : ℝ => a + s • b) b t := by
    have hd : HasDerivAt (fun s : ℝ => s • b) ((1 : ℝ) • b) t :=
      (hasDerivAt_id t).smul_const b
    simpa only [one_smul] using hd.const_add a
  have hsq : ‖a + t • b‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr h)
  have hd := (hline.norm_sq.log hsq).const_mul (1 / 2 : ℝ)
  have hfun : (fun s : ℝ => (1 / 2 : ℝ) * Real.log (‖a + s • b‖ ^ 2)) =
      (fun s : ℝ => Real.log ‖a + s • b‖) := by
    funext s
    rw [Real.log_pow]
    ring
  rw [hfun] at hd
  convert hd using 1 <;> first | rfl | ring

private theorem logNormLine_derivative_bound {N : ℕ}
    {a b : Space N} {C t : ℝ} (hC : 0 ≤ C) (ha : a ≠ 0)
    (hb : ‖b‖ ≤ C * ‖a‖) (ht : |t| * C ≤ 1 / 2) :
    (1 / 2) * ‖a‖ ≤ ‖a + t • b‖ ∧
      ‖a + t • b‖ ≤ (3 / 2) * ‖a‖ ∧
      |inner ℝ (a + t • b) b / ‖a + t • b‖ ^ 2| ≤ 2 * C := by
  have ha0 : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hpert : ‖t • b‖ ≤ (1 / 2 : ℝ) * ‖a‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |t| * ‖b‖ ≤ |t| * (C * ‖a‖) :=
        mul_le_mul_of_nonneg_left hb (abs_nonneg t)
      _ = (|t| * C) * ‖a‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖a‖ :=
        mul_le_mul_of_nonneg_right ht ha0.le
  have hlow : (1 / 2 : ℝ) * ‖a‖ ≤ ‖a + t • b‖ := by
    have heq : a = (a + t • b) - t • b := by abel
    have htri : ‖a‖ ≤ ‖a + t • b‖ + ‖t • b‖ := by
      conv_lhs => rw [heq]
      exact norm_sub_le _ _
    linarith
  have hupp : ‖a + t • b‖ ≤ (3 / 2 : ℝ) * ‖a‖ :=
    (norm_add_le _ _).trans (by linarith)
  have hn : 0 < ‖a + t • b‖ := lt_of_lt_of_le (by positivity) hlow
  refine ⟨hlow, hupp, ?_⟩
  rw [abs_div, abs_of_nonneg (sq_nonneg ‖a + t • b‖),
    div_le_iff₀ (sq_pos_of_pos hn)]
  calc
    |inner ℝ (a + t • b) b| ≤ ‖a + t • b‖ * ‖b‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ ‖a + t • b‖ * (C * ‖a‖) :=
      mul_le_mul_of_nonneg_left hb hn.le
    _ ≤ ‖a + t • b‖ * (C * (2 * ‖a + t • b‖)) := by
      gcongr
      linarith only [hlow]
    _ = 2 * C * ‖a + t • b‖ ^ 2 := by ring

private theorem spatialDiagonal_ne_ae {N : ℕ} (hN : 1 ≤ N) :
    ∀ᵐ z : Space N × Space N ∂((lebesgue N).prod (lebesgue N)), z.1 ≠ z.2 := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  letI : Nontrivial (Space N) := by unfold Space; infer_instance
  letI : NullSingletonClass (lebesgue N) := by
    unfold lebesgue
    infer_instance
  apply (MeasureTheory.Measure.ae_prod_iff_ae_ae
    (isClosed_eq continuous_fst continuous_snd).measurableSet.compl).mpr
  exact Eventually.of_forall fun x =>
    (Measure.ae_ne (μ := lebesgue N) x).mono fun y hy => Ne.symm hy


private theorem radialPrimitiveField_contDiff_one
    {N : ℕ} {R q : ℝ} (hR : 0 < R) {H d : ℝ → ℝ}
    (hH : ContinuousOn H (Icc 0 R))
    (hd : ContinuousOn d (Icc 0 R))
    (hderiv : ∀ r ∈ Icc 0 R, HasDerivWithinAt H (d r) (Icc 0 R) r)
    (hzero : H 0 = 0) (hdzero : d 0 = q)
    (hratio : Tendsto (fun r : ℝ => H r / r) (𝓝[>] 0) (𝓝 q)) :
    ContDiff ℝ 1 (radialPrimitiveField N R H d) ∧
      (∀ x : Space N, HasFDerivAt (radialPrimitiveField N R H d)
        (radialPrimitiveFieldDerivative N R q H d x) x) := by
  let He : ℝ → ℝ := radialPrimitiveLinearExtension R H d
  let de : ℝ → ℝ := radialPrimitiveDerivativeExtension R d
  let F : Space N → Space N := radialPrimitiveField N R H d
  let D : Space N → (Space N →L[ℝ] Space N) :=
    radialPrimitiveFieldDerivative N R q H d
  have hHe (r : ℝ) (hr : 0 < r) : HasDerivAt He (de r) r :=
    radialPrimitiveLinearExtension_hasDerivAt hR hH hderiv r hr
  have hde : ContinuousOn de (Ici (0 : ℝ)) := by
    apply ContinuousOn.if
    · intro r hr
      have he : r = R := by
        have hmem : r ∈ frontier (Iic R) := hr.2
        simpa only [frontier_Iic, mem_singleton_iff] using hmem
      simp only [he]
    · apply hd.mono
      intro r hr
      have hrR : r ≤ R := by
        have hmem : r ∈ closure (Iic R) := hr.2
        simpa only [closure_Iic, mem_Iic] using hmem
      exact ⟨hr.1, hrR⟩
    · exact continuousOn_const
  have hF0 : F 0 = 0 := by simp only [F, radialPrimitiveField, norm_zero, smul_zero]
  have hD0 : D 0 = q • ContinuousLinearMap.id ℝ (Space N) := by
    simp only [D, radialPrimitiveFieldDerivative, if_true]
  have hFderiv : ∀ x : Space N, HasFDerivAt F (D x) x := by
    intro x
    by_cases hx : x = 0
    · subst x
      rw [hD0]
      apply hasFDerivAt_iff_isLittleO_nhds_zero.mpr
      apply Asymptotics.IsLittleO.of_bound
      intro ε hε
      obtain ⟨δ, hδ, hratioδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hratio ε hε
      filter_upwards [Metric.ball_mem_nhds (0 : Space N) (lt_min hδ hR)] with x hx
      have hxr : ‖x‖ < min δ R := by simpa only [Metric.mem_ball, dist_zero_right] using hx
      have hxR : ‖x‖ ≤ R := (hxr.trans_le (min_le_right _ _)).le
      by_cases hx0 : x = 0
      · simp only [hx0, zero_add, hF0, sub_self, map_zero, norm_zero, mul_zero, le_refl]
      · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have hrat : |H ‖x‖ / ‖x‖ - q| < ε := by
          simpa only [Real.dist_eq, dist_zero_right, Real.norm_eq_abs] using
            (@hratioδ ‖x‖) hxpos (by
              simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg x)] using
                hxr.trans_le (min_le_left _ _))
        have heq : F x - F 0 -
            (q • ContinuousLinearMap.id ℝ (Space N)) x =
              (H ‖x‖ / ‖x‖ - q) • x := by
          simp only [F, radialPrimitiveField, radialPrimitiveLinearExtension,
            if_pos hxR, norm_zero, smul_zero, sub_zero,
            ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, sub_smul]
        simpa only [zero_add, heq, norm_smul, Real.norm_eq_abs] using
          mul_le_mul_of_nonneg_right hrat.le (norm_nonneg x)
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hnorm : HasFDerivAt (norm : Space N → ℝ)
          (‖x‖⁻¹ • innerSL ℝ x) x := by
        have hn := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt
          (pow_ne_zero 2 (ne_of_gt hxpos))
        have heq : (fun y : Space N => Real.sqrt (‖y‖ ^ 2)) = norm := by
          funext y
          exact Real.sqrt_sq (norm_nonneg y)
        rw [heq] at hn
        have heqD : (1 / (2 * Real.sqrt (‖x‖ ^ 2))) •
            (2 • innerSL ℝ x) = ‖x‖⁻¹ • innerSL ℝ x := by
          rw [Real.sqrt_sq (norm_nonneg x)]
          ext1 y
          simp only [two_smul, smul_apply, add_apply, innerSL_apply_apply, smul_eq_mul]
          field_simp [ne_of_gt hxpos]
          <;> ring
        rw [heqD] at hn
        exact hn
      have hquot : HasDerivAt (fun r : ℝ => He r / r)
          ((de ‖x‖ * ‖x‖ - He ‖x‖) / ‖x‖ ^ 2) ‖x‖ := by
        have hraw := (hHe ‖x‖ hxpos).div (hasDerivAt_id ‖x‖) (ne_of_gt hxpos)
        change HasFDerivAt (fun r : ℝ => He r / r)
          (ContinuousLinearMap.toSpanSingleton ℝ
            ((de ‖x‖ * ‖x‖ - He ‖x‖) / ‖x‖ ^ 2)) ‖x‖
        apply HasFDerivAt.of_isLittleOTVS
        simpa only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
          Pi.div_apply, id_eq, mul_one] using hraw.hasFDerivAt.isLittleOTVS
      have hscalar := hquot.comp_hasFDerivAt x hnorm
      have hprod := hscalar.smul (hasFDerivAt_id x)
      have heqD : (He ‖x‖ / ‖x‖) • ContinuousLinearMap.id ℝ (Space N) +
          (((de ‖x‖ * ‖x‖ - He ‖x‖) / ‖x‖ ^ 2) •
             (‖x‖⁻¹ • innerSL ℝ x)).smulRight x =
            D x := by
        have hDx : D x = (He ‖x‖ / ‖x‖) • ContinuousLinearMap.id ℝ (Space N) +
            ((de ‖x‖ - He ‖x‖ / ‖x‖) / ‖x‖ ^ 2) •
              (innerSL ℝ x).smulRight x := by
          simp only [D, radialPrimitiveFieldDerivative, if_neg hx, He, de]
        rw [hDx]
        have hcoeff : ((de ‖x‖ * ‖x‖ - He ‖x‖) / ‖x‖ ^ 2) * ‖x‖⁻¹ =
            (de ‖x‖ - He ‖x‖ / ‖x‖) / ‖x‖ ^ 2 := by
          field_simp [ne_of_gt hxpos]
          <;> ring
        ext1 y
        simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, smul_smul]
        rw [hcoeff]
      change HasFDerivAt (fun y : Space N => (He ‖y‖ / ‖y‖) • y) (D x) x
      convert hprod using 1 <;> first | rfl | exact heqD.symm
  have hDc : Continuous D := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x = 0
    · subst x
      apply Metric.continuousAt_iff.mpr
      intro ε hε
      have hε3 : 0 < ε / 3 := by positivity
      obtain ⟨δ1, hδ1, hr⟩ :=
        Metric.tendsto_nhdsWithin_nhds.mp hratio (ε / 3) hε3
      obtain ⟨δ2, hδ2, hdr⟩ :=
        Metric.continuousWithinAt_iff.mp (hd 0 ⟨le_rfl, hR.le⟩) (ε / 3) hε3
      refine ⟨min R (min δ1 δ2), lt_min hR (lt_min hδ1 hδ2), ?_⟩
      intro x hx
      have hxr : ‖x‖ < min R (min δ1 δ2) := by
        simpa only [dist_zero_right] using hx
      have hxR : ‖x‖ ≤ R := (hxr.trans_le (min_le_left _ _)).le
      by_cases hx0 : x = 0
      · simpa only [hx0, dist_self] using hε
      · have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have hrat : |H ‖x‖ / ‖x‖ - q| < ε / 3 := by
          simpa only [Real.dist_eq, dist_zero_right] using
            (@hr ‖x‖) hxp (by
              simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg x)] using
                (hxr.trans_le (min_le_right _ _)).trans_le (min_le_left _ _))
        have hdev : |d ‖x‖ - q| < ε / 3 := by
          simpa only [Real.dist_eq, dist_zero_right, hdzero] using
            (@hdr ‖x‖) ⟨hxp.le, hxR⟩
              (by
                simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg x)] using
                  (hxr.trans_le (min_le_right _ _)).trans_le (min_le_right _ _))
        have hrank : ‖(innerSL ℝ x).smulRight x‖ = ‖x‖ ^ 2 := by
          rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, sq]
        have hbound : ‖D x - D 0‖ ≤
            2 * |H ‖x‖ / ‖x‖ - q| + |d ‖x‖ - q| := by
          rw [hD0]
          have hDexpr : D x - q • ContinuousLinearMap.id ℝ (Space N) =
              (H ‖x‖ / ‖x‖ - q) • ContinuousLinearMap.id ℝ (Space N) +
                ((d ‖x‖ - H ‖x‖ / ‖x‖) / ‖x‖ ^ 2) •
                  (innerSL ℝ x).smulRight x := by
            simp only [D, radialPrimitiveFieldDerivative, if_neg hx0,
              radialPrimitiveLinearExtension, radialPrimitiveDerivativeExtension,
              if_pos hxR]
            module
          rw [hDexpr]
          calc
            _ ≤ ‖(H ‖x‖ / ‖x‖ - q) • ContinuousLinearMap.id ℝ (Space N)‖ +
                ‖((d ‖x‖ - H ‖x‖ / ‖x‖) / ‖x‖ ^ 2) •
                  (innerSL ℝ x).smulRight x‖ := norm_add_le _ _
            _ ≤ |H ‖x‖ / ‖x‖ - q| + |d ‖x‖ - H ‖x‖ / ‖x‖| := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hrank,
                abs_div, abs_of_nonneg (sq_nonneg ‖x‖),
                div_mul_cancel₀ _ (pow_ne_zero 2 (ne_of_gt hxp))]
              gcongr
              have hidnorm : ‖ContinuousLinearMap.id ℝ (Space N)‖ ≤ 1 :=
                ContinuousLinearMap.norm_id_le
              simpa only [mul_one] using mul_le_mul_of_nonneg_left hidnorm
                (abs_nonneg (H ‖x‖ / ‖x‖ - q))
            _ ≤ 2 * |H ‖x‖ / ‖x‖ - q| + |d ‖x‖ - q| := by
              have ha : |d ‖x‖ - H ‖x‖ / ‖x‖| ≤
                  |d ‖x‖ - q| + |H ‖x‖ / ‖x‖ - q| := by
                simpa only [abs_sub_comm, add_comm] using
                  abs_sub_le (H ‖x‖ / ‖x‖) q (d ‖x‖)
              linarith
        rw [dist_eq_norm]
        exact lt_of_le_of_lt hbound (by linarith only [hrat, hdev])
    · have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hnormC : ContinuousAt (norm : Space N → ℝ) x := continuous_norm.continuousAt
      have hHeC : ContinuousAt (fun y : Space N => He ‖y‖) x :=
        (hHe ‖x‖ hxp).continuousAt.comp hnormC
      have hdeC : ContinuousAt (fun y : Space N => de ‖y‖) x :=
        (hde ‖x‖ hxp.le).continuousAt (Ici_mem_nhds hxp) |>.comp hnormC
      have hrankC : Continuous (fun y : Space N => (innerSL ℝ y).smulRight y) := by
        fun_prop
      have hcoeff := hHeC.div hnormC (ne_of_gt hxp)
      have hformula : D =ᶠ[𝓝 x] fun y : Space N =>
          (He ‖y‖ / ‖y‖) • ContinuousLinearMap.id ℝ (Space N) +
            ((de ‖y‖ - He ‖y‖ / ‖y‖) / ‖y‖ ^ 2) •
              (innerSL ℝ y).smulRight y := by
        filter_upwards [eventually_ne_nhds hx] with y hy
        simp only [D, radialPrimitiveFieldDerivative, if_neg hy, He, de]
      have hIdC : ContinuousAt
          (fun _ : Space N => ContinuousLinearMap.id ℝ (Space N)) x := continuousAt_const
      have hformulaC : ContinuousAt (fun y : Space N =>
          (He ‖y‖ / ‖y‖) • ContinuousLinearMap.id ℝ (Space N) +
            ((de ‖y‖ - He ‖y‖ / ‖y‖) / ‖y‖ ^ 2) •
              (innerSL ℝ y).smulRight y) x :=
        (hcoeff.smul hIdC).add
          (((hdeC.sub hcoeff).div (hnormC.pow 2)
            (pow_ne_zero 2 (ne_of_gt hxp))).smul hrankC.continuousAt)
      exact hformulaC.congr_of_eventuallyEq hformula
  have hfderiv : fderiv ℝ F = D := by
    funext x
    exact (hFderiv x).fderiv
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun x => (hFderiv x).differentiableAt, ?_⟩,
    hFderiv⟩
  rw [hfderiv]
  exact hDc


theorem radialLogDivergence_compactField {N : ℕ} (hN : 1 ≤ N)
    {R : ℝ} (hR : 0 < R) {phi : ℝ → ℝ}
    (hphi : ContinuousOn phi (Icc 0 R))
    (hpos : ∀ r ∈ Icc 0 R, 0 < phi r) :
    ∃ X : Space N → Space N,
      ContDiff ℝ 1 X ∧ HasCompactSupport X ∧
      (∀ x : Space N, ‖x‖ ≤ R →
        X x = (radialLogDivergencePrimitive N phi ‖x‖ / ‖x‖) • x) ∧
      (∀ x : Space N, ‖x‖ ≤ R →
        logSpatialDivergence X x = Real.log (phi ‖x‖)) := by
  let xi : ℝ → ℝ := radialLogDivergencePrimitive N phi
  let q : ℝ := Real.log (phi 0) / (N : ℝ)
  let d : ℝ → ℝ := fun r =>
    if r = 0 then q else Real.log (phi r) - ((N - 1 : ℕ) : ℝ) * xi r / r
  have hdata := radialLogDivergencePrimitive_data hN hR hphi hpos
  change xi 0 = 0 ∧ ContinuousOn xi (Icc 0 R) ∧ ContinuousOn d (Icc 0 R) ∧
    (∀ r ∈ Icc 0 R, HasDerivWithinAt xi (d r) (Icc 0 R) r) ∧
    Tendsto (fun r : ℝ => xi r / r) (𝓝[>] 0) (𝓝 q) ∧
    Tendsto (deriv xi) (𝓝[>] 0) (𝓝 q) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ r ∈ Ioc 0 R, |xi r / r| ≤ C ∧ |d r| ≤ C) at hdata
  rcases hdata with ⟨hz, hxi, hd, hjets, hratio, htrue, hbds⟩
  have hd0 : d 0 = q := by simp only [d, if_pos rfl]
  have hfield := radialPrimitiveField_contDiff_one (N := N)
    hR hxi hd hjets hz hd0 hratio
  let b : ContDiffBump (0 : Space N) :=
    ⟨R + 1, R + 2, by linarith, by linarith⟩
  let X : Space N → Space N := fun x => b x • radialPrimitiveField N R xi d x
  have hX : ContDiff ℝ 1 X := b.contDiff.smul hfield.1
  have hXsupport : HasCompactSupport X :=
    b.hasCompactSupport.smul_right
  have hXnear (x : Space N) (hx : ‖x‖ ≤ R) :
      X =ᶠ[𝓝 x] radialPrimitiveField N R xi d := by
    have hrad : ∀ᶠ y : Space N in 𝓝 x, ‖y‖ < R + 1 :=
      (continuous_norm.continuousAt : ContinuousAt (norm : Space N → ℝ) x).eventually
        (Iio_mem_nhds (by linarith only [hx]))
    filter_upwards [hrad] with y hy
    have hyball : y ∈ Metric.closedBall (0 : Space N) b.rIn := by
      simpa only [b, Metric.mem_closedBall, dist_zero_right] using hy.le
    simp only [X, b.one_of_mem_closedBall hyball, one_smul]
  have htrace (x : Space N) (hx : ‖x‖ ≤ R) :
      LinearMap.trace ℝ (Space N)
        (radialPrimitiveFieldDerivative N R q xi d x).toLinearMap =
          Real.log (phi ‖x‖) := by
    have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have htraceId : LinearMap.trace ℝ (Space N)
        (ContinuousLinearMap.id ℝ (Space N)).toLinearMap = (N : ℝ) := by
      change LinearMap.trace ℝ (Space N) (LinearMap.id : Space N →ₗ[ℝ] Space N) = _
      simp only [LinearMap.trace_id, Space, finrank_euclideanSpace_fin]
    have htraceRank : LinearMap.trace ℝ (Space N)
        ((innerSL ℝ x).smulRight x).toLinearMap = ‖x‖ ^ 2 := by
      change LinearMap.trace ℝ (Space N) ((innerSL ℝ x).toLinearMap.smulRight x) = _
      rw [LinearMap.trace_smulRight]
      change inner ℝ x x = ‖x‖ ^ 2
      exact real_inner_self_eq_norm_sq x
    by_cases hx0 : x = 0
    · simp only [hx0, radialPrimitiveFieldDerivative, if_true,
        ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul, htraceId,
        norm_zero, q]
      field_simp
    · have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hNcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub hN, Nat.cast_one]
      simp only [radialPrimitiveFieldDerivative, if_neg hx0,
        radialPrimitiveLinearExtension, radialPrimitiveDerivativeExtension,
        if_pos hx, ContinuousLinearMap.toLinearMap_add,
        ContinuousLinearMap.toLinearMap_smul, map_add, map_smul,
        smul_eq_mul, htraceId, htraceRank]
      simp only [d, if_neg (ne_of_gt hxp), hNcast]
      field_simp [ne_of_gt hxp]
      ring
  refine ⟨X, hX, hXsupport, ?_, ?_⟩
  · intro x hx
    have hb : b x = 1 := b.one_of_mem_closedBall (by
      simpa only [b, Metric.mem_closedBall, dist_zero_right] using
        (show ‖x‖ ≤ R + 1 by linarith only [hx]))
    simp only [X, hb, one_smul, radialPrimitiveField,
      radialPrimitiveLinearExtension, if_pos hx, xi]
  · intro x hx
    have hf := (hfield.2 x).congr_of_eventuallyEq (hXnear x hx)
    change LinearMap.trace ℝ (Space N) (fderiv ℝ X x).toLinearMap = _
    rw [hf.fderiv]
    exact htrace x hx


/-- A private witness keeps the homeomorphism constructor out of the density proof. -/
private theorem spatial_homeomorph_of_approximates {N : ℕ} (hN : 1 ≤ N)
    {Phi : Space N → Space N}
    (hApprox : ApproximatesLinearOn Phi
      (ContinuousLinearEquiv.refl ℝ (Space N) : Space N →L[ℝ] Space N)
        Set.univ (1 / 2 : NNReal)) :
    ∃ H : Space N ≃ₜ Space N, ∀ x : Space N, H x = Phi x := by
  classical
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  letI : Nontrivial (Space N) := by unfold Space; infer_instance
  have hidNorm :
      ‖((ContinuousLinearEquiv.refl ℝ (Space N)).symm : Space N →L[ℝ] Space N)‖₊ =
        (1 : NNReal) := by
    change ‖ContinuousLinearMap.id ℝ (Space N)‖₊ = 1
    exact ContinuousLinearMap.nnnorm_id
  have hsmall : Subsingleton (Space N) ∨ (1 / 2 : NNReal) <
      ‖((ContinuousLinearEquiv.refl ℝ (Space N)).symm : Space N →L[ℝ] Space N)‖₊⁻¹ := by
    right
    rw [hidNorm]
    norm_num
  let e : OpenPartialHomeomorph (Space N) (Space N) :=
    hApprox.toOpenPartialHomeomorph Phi Set.univ hsmall isOpen_univ
  have heFun : (e : Space N → Space N) = Phi :=
    ApproximatesLinearOn.toOpenPartialHomeomorph_coe
      (f := Phi) (s := Set.univ) (f' := ContinuousLinearEquiv.refl ℝ (Space N))
        hApprox hsmall isOpen_univ
  have heSource : e.source = Set.univ :=
    ApproximatesLinearOn.toOpenPartialHomeomorph_source
      (f := Phi) (s := Set.univ) (f' := ContinuousLinearEquiv.refl ℝ (Space N))
        hApprox hsmall isOpen_univ
  have heTarget : e.target = Set.univ := by
    have htarget : e.target = Phi '' Set.univ :=
      ApproximatesLinearOn.toOpenPartialHomeomorph_target
        (f := Phi) (s := Set.univ) (f' := ContinuousLinearEquiv.refl ℝ (Space N))
          hApprox hsmall isOpen_univ
    have hsurj : Function.Surjective Phi :=
      hApprox.surjective (f' := ContinuousLinearEquiv.refl ℝ (Space N)) hsmall
    rw [htarget, Set.image_univ, hsurj.range_eq]
  refine ⟨e.toHomeomorphOfSourceEqUnivTargetEqUniv heSource heTarget, ?_⟩
  intro x
  change e x = Phi x
  exact congrFun heFun x


theorem DensityClass.logSpatialDensity_data {N : ℕ} (hN : 1 ≤ N)
    {beta : ℝ} (hb : 1 < beta) {rho : Profile N}
    (hrho : DensityClass N beta rho) (hfinite : FiniteFarEnergy rho)
    {X : Space N → Space N} (hX : ContDiff ℝ 1 X)
    (hc : HasCompactSupport X) :
    ∃ delta > 0, ∀ t : ℝ, |t| < delta →
      (∃ H : Space N ≃ₜ Space N, ∀ x : Space N, H x = logSpatialMap X t x) ∧
      (∀ x : Space N, 1 / 2 ≤ logSpatialJacobian X t x ∧
        logSpatialJacobian X t x ≤ 2) ∧
      (∀ x : Space N, HasFDerivAt (logSpatialMap X t)
        (ContinuousLinearMap.id ℝ (Space N) + t • fderiv ℝ X x) x) ∧
      NonnegativeAE (logSpatialDensity rho X t) ∧
      MemLp (logSpatialDensity rho X t) 1 (lebesgue N) ∧
      MemLp (logSpatialDensity rho X t) (ENNReal.ofReal beta) (lebesgue N) ∧
      (∫ y, logSpatialDensity rho X t y ∂lebesgue N) = 1 ∧
      FiniteFarEnergy (logSpatialDensity rho X t) ∧
      localLq beta (logSpatialDensity rho X t) =
        ∫ x, |rho x| ^ beta * logSpatialJacobian X t x ^ (1 - beta)
          ∂lebesgue N ∧
      logPairEnergy (logSpatialDensity rho X t) =
        ∫ z, -Real.log ‖logSpatialMap X t z.1 - logSpatialMap X t z.2‖ *
          rho z.1 * rho z.2 ∂((lebesgue N).prod (lebesgue N)) := by
  classical
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  letI : Nontrivial (Space N) := by unfold Space; infer_instance
  let μ : Measure (Space N) := lebesgue N
  let D : Space N → (Space N →L[ℝ] Space N) := fderiv ℝ X
  have hDc : Continuous D := hX.continuous_fderiv (by decide)
  have hDcompact : IsCompact (range D) := (hc.fderiv (𝕜 := ℝ)).isCompact_range hDc
  obtain ⟨B, hB⟩ := hDcompact.isBounded.exists_norm_le
  let C : ℝ := max 1 B
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hDbd (x : Space N) : ‖D x‖ ≤ C :=
    (hB _ (mem_range_self x)).trans (le_max_right _ _)
  have hLip : LipschitzWith ⟨C, hC.le⟩ X :=
    lipschitzWith_of_nnnorm_fderiv_le hX.differentiable_one
      (fun x => by exact_mod_cast hDbd x)
  have hdetC : Continuous (fun A : Space N →L[ℝ] Space N => A.toLinearMap.det) :=
    ContinuousLinearMap.continuous_det
  obtain ⟨η, hη, hηdet⟩ := Metric.continuousAt_iff.mp
    (hdetC.continuousAt (x := ContinuousLinearMap.id ℝ (Space N)))
      (1 / 2 : ℝ) (by norm_num)
  let delta : ℝ := min (1 / (2 * C)) (η / (2 * C))
  have hdelta : 0 < delta := lt_min (by positivity) (by positivity)
  refine ⟨delta, hdelta, ?_⟩
  intro t ht
  have htC : |t| * C < 1 / 2 := by
    have ht' := ht.trans_le (min_le_left _ _)
    have hct : |t| * (2 * C) < 1 :=
      (lt_div_iff₀ (by positivity : 0 < 2 * C)).mp ht'
    nlinarith only [hct]
  have htη : |t| * C < η := by
    have ht' := ht.trans_le (min_le_right _ _)
    have hc' : |t| * (2 * C) < η := (lt_div_iff₀ (by positivity)).mp ht'
    nlinarith only [hc', hC, abs_nonneg t, hη]
  let L : Space N → (Space N →L[ℝ] Space N) :=
    fun x => ContinuousLinearMap.id ℝ (Space N) + t • D x
  let Phi : Space N → Space N := logSpatialMap X t
  have hPhiC : Continuous Phi := by
    change Continuous (fun x : Space N => x + t • X x)
    exact continuous_id.add (hX.continuous.const_smul t)
  have hPhiD (x : Space N) : HasFDerivAt Phi (L x) x := by
    exact (hasFDerivAt_id x).add
      ((hX.differentiable_one x).hasFDerivAt.const_smul t)
  have hApprox : ApproximatesLinearOn Phi
      (ContinuousLinearEquiv.refl ℝ (Space N) : Space N →L[ℝ] Space N)
        univ (1 / 2 : NNReal) := by
    intro x hx y hy
    have heq : Phi x - Phi y -
        (ContinuousLinearEquiv.refl ℝ (Space N) : Space N →L[ℝ] Space N) (x - y) =
          t • (X x - X y) := by
      have hrefl :
          (ContinuousLinearEquiv.refl ℝ (Space N) : Space N →L[ℝ] Space N) (x - y) =
            x - y := rfl
      rw [hrefl]
      simp only [Phi, logSpatialMap]
      rw [smul_sub]
      abel
    rw [heq, norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ |t| * (C * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (hLip.norm_sub_le x y) (abs_nonneg t)
      _ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right htC.le (norm_nonneg _)
  obtain ⟨H, hH⟩ := spatial_homeomorph_of_approximates hN hApprox
  have hHfun : (H : Space N → Space N) = Phi := funext hH
  have hPhiInj : Function.Injective Phi := by
    rw [← hHfun]
    exact H.injective
  have hPhiSurj : Function.Surjective Phi := by
    rw [← hHfun]
    exact H.surjective
  have hJ (x : Space N) :
      1 / 2 ≤ logSpatialJacobian X t x ∧ logSpatialJacobian X t x ≤ 2 := by
    have hdist : dist (L x) (ContinuousLinearMap.id ℝ (Space N)) < η := by
      rw [dist_eq_norm]
      have heq : L x - ContinuousLinearMap.id ℝ (Space N) = t • D x := by
        dsimp only [L]
        abel
      rw [heq, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hDbd x) (abs_nonneg t)).trans_lt htη
    have hd := hηdet hdist
    have hdet0 : (ContinuousLinearMap.id ℝ (Space N)).toLinearMap.det = 1 := by
      simp
    have habs : |logSpatialJacobian X t x - 1| < 1 / 2 := by
      simpa only [L, D, logSpatialJacobian, hdet0, Real.dist_eq] using hd
    exact ⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2]⟩
  have hJpos (x : Space N) : 0 < logSpatialJacobian X t x :=
    lt_of_lt_of_le (by norm_num) (hJ x).1
  have hJc : Continuous (logSpatialJacobian X t) := by
    have hLc : Continuous L := continuous_const.add (hDc.const_smul t)
    exact hdetC.comp hLc
  have hInv (y : Space N) : Function.invFun Phi y = H.symm y := by
    apply hPhiInj
    have hsymm : Phi (H.symm y) = y := by
      rw [← hH (H.symm y)]
      exact H.apply_symm_apply y
    exact (Function.rightInverse_invFun hPhiSurj y).trans hsymm.symm
  have hPull (x : Space N) : logSpatialDensity rho X t (Phi x) =
      rho x / logSpatialJacobian X t x := by
    change rho (Function.invFun Phi (Phi x)) /
      logSpatialJacobian X t (Function.invFun Phi (Phi x)) =
        rho x / logSpatialJacobian X t x
    rw [Function.leftInverse_invFun hPhiInj x]
  have hAbsJ (x : Space N) :
      |(L x).toLinearMap.det| = logSpatialJacobian X t x := by
    change |logSpatialJacobian X t x| = logSpatialJacobian X t x
    exact abs_of_pos (hJpos x)
  have hmap :
      Measure.map Phi (μ.withDensity (fun x => ENNReal.ofReal
        (logSpatialJacobian X t x))) = μ := by
    have hraw := map_withDensity_abs_det_fderiv_eq_addHaar μ
      (s := univ) nullMeasurableSet_univ
      (fun x hx => (hPhiD x).hasFDerivWithinAt) hPhiInj.injOn
    simpa only [Measure.restrict_univ, image_univ, hPhiSurj.range_eq,
      hAbsJ] using hraw
  have hInvQ : MeasureTheory.QuasiMeasurePreserving H.symm μ μ := by
    refine ⟨H.symm.measurable.aemeasurable, ?_⟩
    have hmapi : Measure.map H.symm μ =
        μ.withDensity (fun x => ENNReal.ofReal (logSpatialJacobian X t x)) := by
      have hid : H.symm ∘ Phi = id := by
        funext x
        change H.symm (Phi x) = x
        rw [← hH x]
        exact H.symm_apply_apply x
      have hm :
          Measure.map H.symm (Measure.map Phi
            (μ.withDensity (fun x => ENNReal.ofReal
              (logSpatialJacobian X t x)))) = Measure.map H.symm μ :=
        congrArg (fun v : Measure (Space N) => Measure.map H.symm v) hmap
      rw [Measure.map_map H.symm.measurable hPhiC.measurable,
        hid, Measure.map_id] at hm
      exact hm.symm
    rw [hmapi]
    exact withDensity_absolutelyContinuous _ _
  have hmeasInv : AEStronglyMeasurable (fun y : Space N =>
      rho (Function.invFun Phi y)) μ := by
    have hm := hrho.memLp_one.aestronglyMeasurable.comp_quasiMeasurePreserving hInvQ
    exact hm.congr (Eventually.of_forall fun y => congrArg rho (hInv y).symm)
  have hRmeas : AEStronglyMeasurable (logSpatialDensity rho X t) μ := by
    have hdenom : Continuous (fun y : Space N =>
        logSpatialJacobian X t (Function.invFun Phi y)) := by
      have heq : (fun y : Space N => logSpatialJacobian X t (Function.invFun Phi y)) =
          logSpatialJacobian X t ∘ H.symm := by
        funext y
        change logSpatialJacobian X t (Function.invFun Phi y) =
          logSpatialJacobian X t (H.symm y)
        rw [hInv]
      rw [heq]
      exact hJc.comp H.symm.continuous
    exact hmeasInv.div₀ hdenom.aestronglyMeasurable
  have hnn : NonnegativeAE (logSpatialDensity rho X t) := by
    filter_upwards [hInvQ.ae hrho.nonnegative] with y hy
    have hy0 : 0 ≤ rho (H.symm y) := hy
    change 0 ≤ rho (Function.invFun Phi y) /
      logSpatialJacobian X t (Function.invFun Phi y)
    rw [hInv]
    exact div_nonneg hy0 (hJpos _).le
  have hcovI (f : Profile N) :
      Integrable f μ ↔ Integrable (fun x : Space N =>
        logSpatialJacobian X t x * f (Phi x)) μ := by
    have hh := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ
      (s := univ) MeasurableSet.univ
      (fun x hx => (hPhiD x).hasFDerivWithinAt) hPhiInj.injOn f
    simpa only [image_univ, hPhiSurj.range_eq, integrableOn_univ,
      hAbsJ, smul_eq_mul] using hh
  have hcov (f : Profile N) :
      (∫ y, f y ∂μ) = ∫ x, logSpatialJacobian X t x * f (Phi x) ∂μ := by
    have hh := integral_image_eq_integral_abs_det_fderiv_smul μ
      (s := univ) MeasurableSet.univ
      (fun x hx => (hPhiD x).hasFDerivWithinAt) hPhiInj.injOn f
    simpa only [image_univ, hPhiSurj.range_eq, MeasureTheory.setIntegral_univ,
      hAbsJ, smul_eq_mul] using hh
  have hmassPull (x : Space N) :
      logSpatialJacobian X t x * logSpatialDensity rho X t (Phi x) = rho x := by
    rw [hPull]
    field_simp [ne_of_gt (hJpos x)]
  have hRint : Integrable (logSpatialDensity rho X t) μ :=
    (hcovI _).mpr ((memLp_one_iff_integrable.mp hrho.memLp_one).congr
      (Eventually.of_forall fun x => (hmassPull x).symm))
  have hR1 : MemLp (logSpatialDensity rho X t) 1 μ := memLp_one_iff_integrable.mpr hRint
  have hmass : (∫ y, logSpatialDensity rho X t y ∂μ) = 1 := by
    rw [hcov]
    exact (integral_congr_ae (Eventually.of_forall hmassPull)).trans hrho.mass
  have hpowint : Integrable (fun x : Space N => |rho x| ^ beta) μ := by
    simpa only [ENNReal.toReal_ofReal (show 0 ≤ beta by linarith), Real.norm_eq_abs] using
      hrho.memLp_beta.integrable_norm_rpow
        (ne_of_gt (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hb)))
        ENNReal.ofReal_ne_top
  have hpowC : ContinuousOn (fun r : ℝ => r ^ (1 - beta)) (Icc (1 / 2 : ℝ) 2) :=
    continuousOn_id.rpow_const (fun r hr => Or.inl (ne_of_gt (lt_of_lt_of_le (by norm_num) hr.1)))
  obtain ⟨P, hP⟩ := (isCompact_Icc.image_of_continuousOn hpowC).isBounded.exists_norm_le
  have hfactor (x : Space N) : ‖logSpatialJacobian X t x ^ (1 - beta)‖ ≤ P :=
    hP _ ⟨logSpatialJacobian X t x, hJ x, rfl⟩
  have hweightedPow : Integrable (fun x : Space N =>
      |rho x| ^ beta * logSpatialJacobian X t x ^ (1 - beta)) μ :=
    hpowint.mul_bdd
      (hJc.rpow_const (fun x => Or.inl (ne_of_gt (hJpos x)))).aestronglyMeasurable
      (Eventually.of_forall hfactor)
  have hbetaPull (x : Space N) :
      logSpatialJacobian X t x * |logSpatialDensity rho X t (Phi x)| ^ beta =
        |rho x| ^ beta * logSpatialJacobian X t x ^ (1 - beta) := by
    rw [hPull, abs_div, abs_of_pos (hJpos x),
      Real.div_rpow (abs_nonneg _) (hJpos x).le,
      Real.rpow_sub (hJpos x), Real.rpow_one]
    field_simp [ne_of_gt (hJpos x), ne_of_gt (Real.rpow_pos_of_pos (hJpos x) beta)]
  have hRpow : Integrable (fun y : Space N => |logSpatialDensity rho X t y| ^ beta) μ :=
    (hcovI _).mpr (hweightedPow.congr (Eventually.of_forall fun x => (hbetaPull x).symm))
  have hRb : MemLp (logSpatialDensity rho X t) (ENNReal.ofReal beta) μ := by
    apply (integrable_norm_rpow_iff hRmeas
      (ne_of_gt (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hb)))
      ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal (show 0 ≤ beta by linarith), Real.norm_eq_abs] using hRpow
  have hmombeta : localLq beta (logSpatialDensity rho X t) =
      ∫ x, |rho x| ^ beta * logSpatialJacobian X t x ^ (1 - beta) ∂μ := by
    change (∫ y, |logSpatialDensity rho X t y| ^ beta ∂μ) = _
    rw [hcov]
    exact integral_congr_ae (Eventually.of_forall hbetaPull)
  let nu : Measure (Space N × Space N) := μ.prod μ
  let Psi : Space N × Space N → Space N × Space N := Prod.map Phi Phi
  let LP : Space N × Space N → ((Space N × Space N) →L[ℝ] (Space N × Space N)) :=
    fun z => (L z.1).prodMap (L z.2)
  have hPsiD (z : Space N × Space N) : HasFDerivAt Psi (LP z) z :=
    HasFDerivAt.prodMap z (hPhiD z.1) (hPhiD z.2)
  have hPsiI : Function.Injective Psi := hPhiInj.prodMap hPhiInj
  have hPsiS : Function.Surjective Psi := hPhiSurj.prodMap hPhiSurj
  have hprodJ (z : Space N × Space N) :
      |(LP z).toLinearMap.det| =
        logSpatialJacobian X t z.1 * logSpatialJacobian X t z.2 := by
    change |((L z.1).prodMap (L z.2)).toLinearMap.det| = _
    rw [ContinuousLinearMap.coe_prodMap, LinearMap.det_prodMap,
      abs_mul, hAbsJ z.1, hAbsJ z.2]
  have hpCovI (f : Space N × Space N → ℝ) :
      Integrable f nu ↔ Integrable (fun z : Space N × Space N =>
        logSpatialJacobian X t z.1 * logSpatialJacobian X t z.2 * f (Psi z)) nu := by
    have hh := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul nu
      (s := univ) MeasurableSet.univ
      (fun z hz => (hPsiD z).hasFDerivWithinAt) hPsiI.injOn f
    simpa only [image_univ, hPsiS.range_eq, integrableOn_univ, hprodJ, smul_eq_mul] using hh
  have hpCov (f : Space N × Space N → ℝ) :
      (∫ z, f z ∂nu) = ∫ z,
        logSpatialJacobian X t z.1 * logSpatialJacobian X t z.2 * f (Psi z) ∂nu := by
    have hh := integral_image_eq_integral_abs_det_fderiv_smul nu
      (s := univ) MeasurableSet.univ
      (fun z hz => (hPsiD z).hasFDerivWithinAt) hPsiI.injOn f
    simpa only [image_univ, hPsiS.range_eq, MeasureTheory.setIntegral_univ,
      hprodJ, smul_eq_mul] using hh
  let K : Space N × Space N → ℝ := fun z =>
    -Real.log ‖Phi z.1 - Phi z.2‖ * rho z.1 * rho z.2
  have hKmeas : AEStronglyMeasurable K nu := by
    apply ((Real.measurable_log.comp
      ((hPhiC.comp continuous_fst).sub
        (hPhiC.comp continuous_snd)).norm.measurable).aestronglyMeasurable.neg.mul
          hrho.memLp_one.aestronglyMeasurable.comp_fst).mul
            hrho.memLp_one.aestronglyMeasurable.comp_snd
  have hbase := (log_pair_data hN hb hrho.nonnegative hrho.memLp_one
    hrho.memLp_beta hrho.mass hfinite).1
  have hprodNorm : Integrable (fun z : Space N × Space N => |rho z.1| * |rho z.2|) nu :=
    ((memLp_one_iff_integrable.mp hrho.memLp_one).abs.mul_prod
      (memLp_one_iff_integrable.mp hrho.memLp_one).abs)
  have hKbound (z : Space N × Space N) :
      ‖K z‖ ≤ ‖AlphaZero.pairIntegrand (fun w : Space N => -Real.log ‖w‖) rho rho z‖ +
        Real.log 2 * (|rho z.1| * |rho z.2|) := by
    by_cases hz : z.1 = z.2
    · simp only [K, hz, sub_self, norm_zero, Real.log_zero, neg_zero,
        zero_mul, AlphaZero.pairIntegrand, mul_zero, norm_zero]
      positivity
    · let a : Space N := z.1 - z.2
      let b : Space N := X z.1 - X z.2
      have hb' : ‖b‖ ≤ C * ‖a‖ := hLip.norm_sub_le _ _
      have hd := logNormLine_derivative_bound hC.le (sub_ne_zero.mpr hz) hb' htC.le
      have hPhiDiff : Phi z.1 - Phi z.2 = a + t • b := by
        simp only [Phi, logSpatialMap, a, b]
        module
      have ha : 0 < ‖a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
      have hnew : 0 < ‖a + t • b‖ := lt_of_lt_of_le (by positivity) hd.1
      have hratLow : 1 / 2 ≤ ‖a + t • b‖ / ‖a‖ := (le_div_iff₀ ha).mpr hd.1
      have hratHigh : ‖a + t • b‖ / ‖a‖ ≤ 2 :=
        (div_le_iff₀ ha).mpr (by linarith only [hd.2.1, ha])
      have hloglow := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hratLow
      have hloghigh := Real.log_le_log (div_pos hnew ha) hratHigh
      have hloghalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
        rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]
        ring
      have hlograt : |Real.log (‖a + t • b‖ / ‖a‖)| ≤ Real.log 2 := by
        rw [abs_le]
        exact ⟨by simpa only [hloghalf] using hloglow, hloghigh⟩
      have hlogdiff : |Real.log ‖a + t • b‖| ≤ |Real.log ‖a‖| + Real.log 2 := by
        rw [Real.log_div (ne_of_gt hnew) (ne_of_gt ha)] at hlograt
        have htri := abs_add_le (Real.log ‖a + t • b‖ - Real.log ‖a‖) (Real.log ‖a‖)
        simp only [sub_add_cancel] at htri
        linarith
      dsimp only [K, AlphaZero.pairIntegrand]
      rw [hPhiDiff, norm_mul, norm_mul, norm_neg, Real.norm_eq_abs,
        norm_mul, norm_mul, norm_neg, Real.norm_eq_abs,
        Real.norm_eq_abs, Real.norm_eq_abs]
      calc
        _ ≤ (|Real.log ‖a‖| + Real.log 2) * |rho z.1| * |rho z.2| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hlogdiff (abs_nonneg _)) (abs_nonneg _)
        _ = _ := by dsimp only [a]; ring
  have hKint : Integrable K nu :=
    (hbase.norm.add (hprodNorm.const_mul (Real.log 2))).mono' hKmeas
      (Eventually.of_forall hKbound)
  let Pair : Space N × Space N → ℝ :=
    AlphaZero.pairIntegrand (fun w : Space N => -Real.log ‖w‖)
      (logSpatialDensity rho X t) (logSpatialDensity rho X t)
  have hPairPull (z : Space N × Space N) :
      logSpatialJacobian X t z.1 * logSpatialJacobian X t z.2 * Pair (Psi z) = K z := by
    dsimp only [Pair, Psi, AlphaZero.pairIntegrand, Prod.map, K]
    rw [hPull, hPull]
    field_simp [ne_of_gt (hJpos _)]
  have hPairInt : Integrable Pair nu :=
    (hpCovI Pair).mpr (hKint.congr (Eventually.of_forall fun z => (hPairPull z).symm))
  have hfarMeas : AEStronglyMeasurable
      (AlphaZero.pairIntegrand (farLogKernel N)
        (logSpatialDensity rho X t) (logSpatialDensity rho X t)) nu :=
    ((hRmeas.comp_fst.mul
      ((farLogKernel_continuous N).measurable.comp
        (measurable_fst.sub measurable_snd)).aestronglyMeasurable).mul hRmeas.comp_snd)
  have hfar : Integrable (AlphaZero.pairIntegrand (farLogKernel N)
      (logSpatialDensity rho X t) (logSpatialDensity rho X t)) nu := by
    apply hPairInt.norm.mono' hfarMeas
    apply Eventually.of_forall
    intro z
    dsimp only [AlphaZero.pairIntegrand, Pair, farLogKernel]
    by_cases hz : z.1 - z.2 ∈ Metric.ball (0 : Space N) 1
    · simp only [Set.indicator_of_notMem (show z.1 - z.2 ∉
        (Metric.ball (0 : Space N) 1)ᶜ from not_not.mpr hz), mul_zero,
        zero_mul, norm_zero]
      positivity
    · rw [Set.indicator_of_mem (show z.1 - z.2 ∈
        (Metric.ball (0 : Space N) 1)ᶜ from hz)]
      simp only [norm_mul, norm_neg]
      exact le_rfl
  have hfinite' : FiniteFarEnergy (logSpatialDensity rho X t) :=
    finite_far_of_pair_integrable hnn hfar
  have hPairEq : logPairEnergy (logSpatialDensity rho X t) = ∫ z, K z ∂nu := by
    change (∫ z, Pair z ∂nu) = _
    rw [hpCov]
    exact integral_congr_ae (Eventually.of_forall hPairPull)
  exact ⟨⟨H, hH⟩, hJ, hPhiD, hnn, hR1, hRb, hmass, hfinite', hmombeta, hPairEq⟩


set_option maxHeartbeats 800000 in
/-- The Jacobian power differentiates under the true spatial pushforward. -/
theorem DensityClass.logSpatialMoment_hasDerivAt_zero {N : ℕ} (hN : 1 ≤ N)
    {beta : ℝ} (hb : 1 < beta) {rho : Profile N}
    (hrho : DensityClass N beta rho) (hfinite : FiniteFarEnergy rho)
    {X : Space N → Space N} (hX : ContDiff ℝ 1 X)
    (hc : HasCompactSupport X) :
    HasDerivAt (fun t : ℝ => localLq beta (logSpatialDensity rho X t))
      ((1 - beta) * ∫ x, |rho x| ^ beta * logSpatialDivergence X x
        ∂lebesgue N) 0 := by
  classical
  let μ : Measure (Space N) := lebesgue N
  let D : Space N → (Space N →L[ℝ] Space N) := fderiv ℝ X
  let Id : Space N →L[ℝ] Space N := ContinuousLinearMap.id ℝ (Space N)
  let b : Module.Basis (Fin N) ℝ (Space N) := (EuclideanSpace.basisFun (Fin N) ℝ).toBasis
  let mat : (Space N →L[ℝ] Space N) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ :=
    (LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)
  let detF : (Space N →L[ℝ] Space N) → ℝ := fun A => A.toLinearMap.det
  have hmat (i j : Fin N) :
      ContDiff ℝ 1 (fun A : Space N →L[ℝ] Space N => mat A i j) := by
    let entry : (Space N →L[ℝ] Space N) →ₗ[ℝ] ℝ :=
      { toFun := fun A => mat A i j
        map_add' := fun A B => by
          change mat (A + B) i j = mat A i j + mat B i j
          rw [map_add]
          rfl
        map_smul' := fun c A => by
          change mat (c • A) i j = c * mat A i j
          rw [map_smul]
          rfl }
    exact entry.toContinuousLinearMap.contDiff
  have hdetSmooth : ContDiff ℝ 1 detF := by
    have hm : ContDiff ℝ 1 (fun A : Space N →L[ℝ] Space N => Matrix.det (mat A)) := by
      simp_rw [Matrix.det_apply']
      apply ContDiff.sum
      intro σ hσ
      apply contDiff_const.mul
      apply contDiff_prod
      intro i hi
      exact hmat (σ i) i
    have heq : (fun A : Space N →L[ℝ] Space N => Matrix.det (mat A)) = detF := by
      funext A
      exact LinearMap.det_toMatrix b A.toLinearMap
    rwa [heq] at hm
  have hDc : Continuous D := hX.continuous_fderiv (by decide)
  obtain ⟨B, hB⟩ := ((hc.fderiv (𝕜 := ℝ)).isCompact_range hDc).isBounded.exists_norm_le
  let C : ℝ := max 1 B
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hDbd (x : Space N) : ‖D x‖ ≤ C :=
    (hB _ (mem_range_self x)).trans (le_max_right _ _)
  have hdetDerivC : Continuous (fderiv ℝ detF) := hdetSmooth.continuous_fderiv (by decide)
  have hdetNormC : Continuous (fun A : Space N →L[ℝ] Space N =>
      ‖fderiv ℝ detF A‖) := by
    have hnormRaw := @continuous_norm
      ((Space N →L[ℝ] Space N) →L[ℝ] ℝ)
        (inferInstance : SeminormedAddGroup ((Space N →L[ℝ] Space N) →L[ℝ] ℝ))
    have hnormC : Continuous (fun G : (Space N →L[ℝ] Space N) →L[ℝ] ℝ => ‖G‖) := by
      convert hnormRaw using 1 <;> rfl
    exact hnormC.comp hdetDerivC
  obtain ⟨M, hM⟩ := ((isCompact_closedBall Id (1 : ℝ)).image
    hdetNormC).isBounded.exists_norm_le
  let M0 : ℝ := max 0 M
  have hM0 : 0 ≤ M0 := le_max_left _ _
  have hdetDerivBd {A : Space N →L[ℝ] Space N} (hA : ‖A - Id‖ ≤ 1) :
      ‖fderiv ℝ detF A‖ ≤ M0 := by
    have hA' : A ∈ Metric.closedBall Id (1 : ℝ) := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hA
    have hM' : ‖fderiv ℝ detF A‖ ≤ M := by
      have hMabs := hM (‖fderiv ℝ detF A‖) ⟨A, hA', rfl⟩
      change |‖fderiv ℝ detF A‖| ≤ M at hMabs
      exact (le_abs_self (‖fderiv ℝ detF A‖)).trans hMabs
    exact hM'.trans (le_max_right _ _)
  obtain ⟨δ, hδ, hdata⟩ := hrho.logSpatialDensity_data hN hb hfinite hX hc
  let ε : ℝ := min δ (1 / (2 * C))
  have hε : 0 < ε := lt_min hδ (by positivity)
  have htδ {t : ℝ} (ht : t ∈ Metric.ball (0 : ℝ) ε) : |t| < δ :=
    (show |t| < ε by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht).trans_le
      (min_le_left _ _)
  have htC {t : ℝ} (ht : t ∈ Metric.ball (0 : ℝ) ε) : |t| * C < 1 / 2 := by
    have ht' : |t| < 1 / (2 * C) :=
      (show |t| < ε by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht).trans_le
        (min_le_right _ _)
    have hct : |t| * (2 * C) < 1 := (lt_div_iff₀ (by positivity)).mp ht'
    nlinarith only [hct]
  have hJ (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) ε) (x : Space N) :
      1 / 2 ≤ logSpatialJacobian X t x ∧ logSpatialJacobian X t x ≤ 2 :=
    (hdata t (htδ ht)).2.1 x
  have hJzero (x : Space N) : logSpatialJacobian X 0 x = 1 := by
    have hOpzero : ContinuousLinearMap.id ℝ (Space N) +
        (0 : ℝ) • fderiv ℝ X x = ContinuousLinearMap.id ℝ (Space N) := by
      ext v
      simp
    change (ContinuousLinearMap.id ℝ (Space N) +
      (0 : ℝ) • fderiv ℝ X x).toLinearMap.det = 1
    rw [hOpzero]
    simp
  have hJdt (t : ℝ) (x : Space N) :
      HasDerivAt (fun s : ℝ => logSpatialJacobian X s x)
        ((fderiv ℝ detF (Id + t • D x)) (D x)) t := by
    have hline : HasDerivAt (fun s : ℝ => Id + s • D x) (D x) t := by
      change HasFDerivAt (fun s : ℝ => Id + s • D x)
        (ContinuousLinearMap.toSpanSingleton ℝ (D x)) t
      apply HasFDerivAt.of_isLittleOTVS
      have hres : (fun s : ℝ => (Id + s • D x) - (Id + t • D x) -
          (ContinuousLinearMap.toSpanSingleton ℝ (D x)) (s - t)) =
            (0 : ℝ → (Space N →L[ℝ] Space N)) := by
        funext s
        ext v
        simp [ContinuousLinearMap.toSpanSingleton_apply, sub_smul]
      rw [hres]
      exact Asymptotics.IsLittleOTVS.zero (𝕜 := ℝ)
        (E := Space N →L[ℝ] Space N) (fun s : ℝ => s - t) (𝓝 t)
    exact (hdetSmooth.differentiable_one (Id + t • D x)).hasFDerivAt.comp_hasDerivAt t hline
  have htraceJet (x : Space N) :
      HasDerivAt (fun s : ℝ => logSpatialJacobian X s x) (logSpatialDivergence X x) 0 := by
    let Q : Matrix (Fin N) (Fin N) ℝ := mat (D x)
    let P : Polynomial ℝ := Matrix.det
      (1 + (Polynomial.X : Polynomial ℝ) • Q.map Polynomial.C)
    have hEval (s : ℝ) : P.eval s = Matrix.det (1 + s • Q) := by
      dsimp only [P]
      rw [Polynomial.eval, ← Polynomial.coe_eval₂RingHom, RingHom.map_det]
      congr 1
      ext i j
      change (Polynomial.eval₂RingHom (RingHom.id ℝ) s)
          ((if i = j then (1 : Polynomial ℝ) else 0) +
            Polynomial.X * Polynomial.C (Q i j)) =
          (if i = j then (1 : ℝ) else 0) + s * (Q i j)
      rw [map_add, map_mul]
      have hevalX : (Polynomial.eval₂RingHom (RingHom.id ℝ) s)
          (Polynomial.X : Polynomial ℝ) = s :=
        Polynomial.eval₂_X _ _
      have hevalC : (Polynomial.eval₂RingHom (RingHom.id ℝ) s)
          (Polynomial.C (Q i j)) = Q i j :=
        Polynomial.eval₂_C _ _
      rw [hevalX, hevalC]
      by_cases hij : i = j
      · simp only [if_pos hij, map_one]
      · simp only [if_neg hij, map_zero]
    have hFun : (fun s : ℝ => P.eval s) = (fun s : ℝ => logSpatialJacobian X s x) := by
      funext s
      rw [hEval]
      change Matrix.det (1 + s • mat (D x)) = (Id + s • D x).toLinearMap.det
      rw [← LinearMap.det_toMatrix b]
      congr 1
      have hmatApply : mat (D x) =
          LinearMap.toMatrix b b (D x).toLinearMap := rfl
      rw [hmatApply]
      change 1 + s • LinearMap.toMatrix b b (D x).toLinearMap =
        LinearMap.toMatrix b b (LinearMap.id + s • (D x).toLinearMap)
      rw [map_add, map_smul, LinearMap.toMatrix_id]
    have hCoeff : P.derivative.eval 0 = logSpatialDivergence X x := by
      change (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) • Q.map Polynomial.C)).derivative.eval 0 = _
      rw [Matrix.derivative_det_one_add_X_smul]
      exact (LinearMap.trace_eq_matrix_trace ℝ b (D x).toLinearMap).symm
    have hp := P.hasDerivAt (0 : ℝ)
    rw [hFun, hCoeff] at hp
    exact hp
  have hprime0 (x : Space N) :
      (fderiv ℝ detF Id) (D x) = logSpatialDivergence X x := by
    have hOpzero : Id + (0 : ℝ) • D x = Id := by
      ext v
      simp
    have hu := (hJdt 0 x).unique (htraceJet x)
    rw [hOpzero] at hu
    exact hu
  have hJprimeBd (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) ε) (x : Space N) :
      ‖(fderiv ℝ detF (Id + t • D x)) (D x)‖ ≤ M0 * C := by
    have hA : ‖Id + t • D x - Id‖ ≤ 1 := by
      simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hDbd x) (abs_nonneg t)).trans (by
        linarith only [htC ht])
    exact ((fderiv ℝ detF (Id + t • D x)).le_opNorm (D x)).trans
      (mul_le_mul (hdetDerivBd hA) (hDbd x) (norm_nonneg _) hM0)
  let a : ℝ := 1 - beta
  have hpowC : ContinuousOn (fun r : ℝ => r ^ (a - 1)) (Icc (1 / 2 : ℝ) 2) :=
    continuousOn_id.rpow_const (fun r hr => Or.inl
      (ne_of_gt (lt_of_lt_of_le (by norm_num) hr.1)))
  obtain ⟨Pbd, hPbd⟩ := (isCompact_Icc.image_of_continuousOn hpowC).isBounded.exists_norm_le
  let P0 : ℝ := max 0 Pbd
  have hP0 : 0 ≤ P0 := le_max_left _ _
  have hpowerBd (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) ε) (x : Space N) :
      ‖logSpatialJacobian X t x ^ (a - 1)‖ ≤ P0 :=
    (hPbd _ ⟨logSpatialJacobian X t x, hJ t ht x, rfl⟩).trans (le_max_right _ _)
  let F : ℝ → Space N → ℝ := fun t x => |rho x| ^ beta * logSpatialJacobian X t x ^ a
  let F' : ℝ → Space N → ℝ := fun t x =>
    |rho x| ^ beta * (((fderiv ℝ detF (Id + t • D x)) (D x)) * a *
      logSpatialJacobian X t x ^ (a - 1))
  let E : ℝ := (M0 * C) * |a| * P0
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hFderiv (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) ε) (x : Space N) :
      HasDerivAt (fun s : ℝ => F s x) (F' t x) t := by
    have hpos : 0 < logSpatialJacobian X t x :=
      lt_of_lt_of_le (by norm_num) (hJ t ht x).1
    exact ((hJdt t x).rpow_const (Or.inl (ne_of_gt hpos))).const_mul (|rho x| ^ beta)
  have hbound : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) ε,
      ‖F' t x‖ ≤ E * |rho x| ^ beta := by
    apply Eventually.of_forall
    intro x t ht
    dsimp only [F']
    rw [norm_mul, norm_mul, norm_mul,
      Real.norm_eq_abs (|rho x| ^ beta), abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      Real.norm_eq_abs a]
    calc
      _ ≤ |rho x| ^ beta * (((M0 * C) * |a|) * P0) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul
            (mul_le_mul_of_nonneg_right (hJprimeBd t ht x) (abs_nonneg a))
            (hpowerBd t ht x) (norm_nonneg _)
            (mul_nonneg (mul_nonneg hM0 hC.le) (abs_nonneg a)))
          (Real.rpow_nonneg (abs_nonneg _) _)
      _ = E * |rho x| ^ beta := by dsimp only [E]; ring
  have hpint : Integrable (fun x : Space N => |rho x| ^ beta) μ := by
    simpa only [ENNReal.toReal_ofReal (show 0 ≤ beta by linarith), Real.norm_eq_abs] using
      hrho.memLp_beta.integrable_norm_rpow
        (ne_of_gt (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hb))) ENNReal.ofReal_ne_top
  have hF0 : Integrable (F 0) μ := by
    simpa only [F, hJzero, Real.one_rpow, mul_one] using hpint
  have hFmeas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) μ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
    have hjc : Continuous (logSpatialJacobian X t) := by
      have hLc : Continuous (fun x : Space N => Id + t • D x) :=
        continuous_const.add (hDc.const_smul t)
      exact ContinuousLinearMap.continuous_det.comp hLc
    have hjp : ∀ x, logSpatialJacobian X t x ≠ 0 := fun x =>
      ne_of_gt (lt_of_lt_of_le (by norm_num) (hJ t ht x).1)
    exact hpint.aestronglyMeasurable.mul
      (hjc.rpow_const (fun x => Or.inl (hjp x))).aestronglyMeasurable
  have hdivc : Continuous (logSpatialDivergence X) := by
    let tr : (Space N →L[ℝ] Space N) →ₗ[ℝ] ℝ :=
      (LinearMap.trace ℝ (Space N)).comp (ContinuousLinearMap.coeLM ℝ)
    change Continuous (tr.toContinuousLinearMap ∘ D)
    exact tr.toContinuousLinearMap.continuous.comp hDc
  have hFprime0 (x : Space N) : F' 0 x = a * (|rho x| ^ beta * logSpatialDivergence X x) := by
    have hOpzero : Id + (0 : ℝ) • D x = Id := by
      ext v
      simp
    dsimp only [F']
    rw [hOpzero, hprime0, hJzero, Real.one_rpow]
    ring
  have hFprimeMeas : AEStronglyMeasurable (F' 0) μ := by
    have hm : AEStronglyMeasurable
        (fun x : Space N => a * (|rho x| ^ beta * logSpatialDivergence X x)) μ :=
      (hpint.aestronglyMeasurable.mul hdivc.aestronglyMeasurable).const_mul a
    exact hm.congr (Eventually.of_forall fun x => (hFprime0 x).symm)
  obtain ⟨hFprimeInt, hIntegral⟩ :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := μ) (F := F) (F' := F') (bound := fun x => E * |rho x| ^ beta)
      (Metric.ball_mem_nhds (0 : ℝ) hε) hFmeas hF0 hFprimeMeas hbound
      (hpint.const_mul E) (Eventually.of_forall fun x t ht => hFderiv t ht x)
  have hSlope : (∫ x, F' 0 x ∂μ) =
      (1 - beta) * ∫ x, |rho x| ^ beta * logSpatialDivergence X x ∂μ := by
    calc
      _ = ∫ x, a * (|rho x| ^ beta * logSpatialDivergence X x) ∂μ :=
        integral_congr_ae (Eventually.of_forall hFprime0)
      _ = _ := by rw [integral_const_mul]
  rw [hSlope] at hIntegral
  apply hIntegral.congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
  exact (hdata t (htδ ht)).2.2.2.2.2.2.2.2.1

/-- The paired logarithmic jet retains both moving variables and no factor two. -/
theorem DensityClass.logSpatialPair_hasDerivAt_zero {N : ℕ} (hN : 1 ≤ N)
    {beta : ℝ} (hb : 1 < beta) {rho : Profile N}
    (hrho : DensityClass N beta rho) (hfinite : FiniteFarEnergy rho)
    {X : Space N → Space N} (hX : ContDiff ℝ 1 X)
    (hc : HasCompactSupport X) :
    Integrable (fun z : Space N × Space N =>
      logPairedTangent X z * rho z.1 * rho z.2)
        ((lebesgue N).prod (lebesgue N)) ∧
    HasDerivAt (fun t : ℝ => logPairEnergy (logSpatialDensity rho X t))
      (-∫ z, logPairedTangent X z * rho z.1 * rho z.2
        ∂((lebesgue N).prod (lebesgue N))) 0 := by
  classical
  let μ : Measure (Space N) := lebesgue N
  let ν : Measure (Space N × Space N) := μ.prod μ
  let D : Space N → (Space N →L[ℝ] Space N) := fderiv ℝ X
  have hDc : Continuous D := hX.continuous_fderiv (by decide)
  obtain ⟨B, hB⟩ := ((hc.fderiv (𝕜 := ℝ)).isCompact_range hDc).isBounded.exists_norm_le
  let C : ℝ := max 1 B
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hDbd (x : Space N) : ‖D x‖ ≤ C :=
    (hB _ (mem_range_self x)).trans (le_max_right _ _)
  have hLip : LipschitzWith ⟨C, hC.le⟩ X :=
    lipschitzWith_of_nnnorm_fderiv_le hX.differentiable_one
      (fun x => by exact_mod_cast hDbd x)
  obtain ⟨δ, hδ, hdata⟩ := hrho.logSpatialDensity_data hN hb hfinite hX hc
  let ε : ℝ := min δ (1 / (2 * C))
  have hε : 0 < ε := lt_min hδ (by positivity)
  have htδ {t : ℝ} (ht : t ∈ Metric.ball (0 : ℝ) ε) : |t| < δ :=
    (show |t| < ε by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht).trans_le
      (min_le_left _ _)
  have htC {t : ℝ} (ht : t ∈ Metric.ball (0 : ℝ) ε) : |t| * C ≤ 1 / 2 := by
    have ht' : |t| < 1 / (2 * C) :=
      (show |t| < ε by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht).trans_le
        (min_le_right _ _)
    have hct : |t| * (2 * C) < 1 := (lt_div_iff₀ (by positivity)).mp ht'
    linarith
  let a : Space N × Space N → Space N := fun z => z.1 - z.2
  let b : Space N × Space N → Space N := fun z => X z.1 - X z.2
  let F : ℝ → Space N × Space N → ℝ := fun t z =>
    -Real.log ‖logSpatialMap X t z.1 - logSpatialMap X t z.2‖ * rho z.1 * rho z.2
  let F' : ℝ → Space N × Space N → ℝ := fun t z =>
    -(inner ℝ (a z + t • b z) (b z) / ‖a z + t • b z‖ ^ 2) * rho z.1 * rho z.2
  have hline (t : ℝ) (z : Space N × Space N) :
      logSpatialMap X t z.1 - logSpatialMap X t z.2 = a z + t • b z := by
    dsimp only [logSpatialMap, a, b]
    module
  have hcoeff (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) ε)
      (z : Space N × Space N) (hz : z.1 ≠ z.2) :
      (1 / 2) * ‖a z‖ ≤ ‖a z + t • b z‖ ∧
        ‖a z + t • b z‖ ≤ (3 / 2) * ‖a z‖ ∧
        |inner ℝ (a z + t • b z) (b z) / ‖a z + t • b z‖ ^ 2| ≤ 2 * C :=
    logNormLine_derivative_bound hC.le (sub_ne_zero.mpr hz) (hLip.norm_sub_le _ _) (htC ht)
  have hFdiff : ∀ᵐ z ∂ν, ∀ t ∈ Metric.ball (0 : ℝ) ε,
      HasDerivAt (fun s : ℝ => F s z) (F' t z) t := by
    filter_upwards [spatialDiagonal_ne_ae hN] with z hz
    intro t ht
    have hnonzero : a z + t • b z ≠ 0 := norm_pos_iff.mp
      (lt_of_lt_of_le (by
        have hapos : 0 < ‖a z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
        positivity) (hcoeff t ht z hz).1)
    have hd := ((logNormLine_hasDerivAt hnonzero).neg.mul_const (rho z.1)).mul_const (rho z.2)
    have heq : (fun s : ℝ => -Real.log ‖a z + s • b z‖ * rho z.1 * rho z.2) =
        (fun s : ℝ => F s z) := by
      funext s
      dsimp only [F]
      rw [hline]
    change HasDerivAt
      (fun s : ℝ => -Real.log ‖a z + s • b z‖ * rho z.1 * rho z.2)
      (-(inner ℝ (a z + t • b z) (b z) / ‖a z + t • b z‖ ^ 2) *
        rho z.1 * rho z.2) t at hd
    rw [heq] at hd
    exact hd
  have hbound : ∀ᵐ z ∂ν, ∀ t ∈ Metric.ball (0 : ℝ) ε,
      ‖F' t z‖ ≤ 2 * C * (|rho z.1| * |rho z.2|) := by
    filter_upwards [spatialDiagonal_ne_ae hN] with z hz
    intro t ht
    dsimp only [F']
    rw [norm_mul, norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    calc
      _ ≤ (2 * C) * |rho z.1| * |rho z.2| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hcoeff t ht z hz).2.2 (abs_nonneg _))
          (abs_nonneg _)
      _ = _ := by ring
  have hrint : Integrable rho μ := memLp_one_iff_integrable.mp hrho.memLp_one
  have hmajor : Integrable (fun z : Space N × Space N =>
      2 * C * (|rho z.1| * |rho z.2|)) ν := by
    simpa only [Real.norm_eq_abs] using (hrint.norm.mul_prod hrint.norm).const_mul (2 * C)
  have hF0 : Integrable (F 0) ν := by
    have hp := (log_pair_data hN hb hrho.nonnegative hrho.memLp_one hrho.memLp_beta
      hrho.mass hfinite).1
    apply hp.congr
    apply Eventually.of_forall
    intro z
    dsimp only [AlphaZero.pairIntegrand, F, logSpatialMap]
    simp only [zero_smul, add_zero]
    ring
  have hFmeas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) ν := by
    apply Eventually.of_forall
    intro t
    have hXc : Continuous X := hX.continuous
    have hfst : Continuous (Prod.fst : Space N × Space N → Space N) := continuous_fst
    have hsnd : Continuous (Prod.snd : Space N × Space N → Space N) := continuous_snd
    have hleft : Continuous (fun z : Space N × Space N => t • X z.1) :=
      (hXc.comp hfst).const_smul t
    have hright : Continuous (fun z : Space N × Space N => t • X z.2) :=
      (hXc.comp hsnd).const_smul t
    have hlineC : Continuous (fun z : Space N × Space N =>
        logSpatialMap X t z.1 - logSpatialMap X t z.2) := by
      change Continuous (fun z : Space N × Space N =>
        (z.1 + t • X z.1) - (z.2 + t • X z.2))
      exact (hfst.add hleft).sub (hsnd.add hright)
    exact ((hlineC.norm.measurable.log.aestronglyMeasurable.neg.mul
      hrint.aestronglyMeasurable.comp_fst).mul hrint.aestronglyMeasurable.comp_snd)
  have hFprimeMeas : AEStronglyMeasurable (F' 0) ν := by
    have haC : Continuous a := continuous_fst.sub continuous_snd
    have hbC : Continuous b := (hX.continuous.comp continuous_fst).sub
      (hX.continuous.comp continuous_snd)
    have hcMeas : Measurable (fun z : Space N × Space N =>
        inner ℝ (a z) (b z) / ‖a z‖ ^ 2) :=
      (haC.inner hbC).measurable.div (haC.norm.pow 2).measurable
    have hrawMeas :=
      (hcMeas.aestronglyMeasurable.neg.mul hrint.aestronglyMeasurable.comp_fst).mul
        hrint.aestronglyMeasurable.comp_snd
    change AEStronglyMeasurable (fun z : Space N × Space N =>
      -(inner ℝ (a z) (b z) / ‖a z‖ ^ 2) * rho z.1 * rho z.2) (μ.prod μ) at hrawMeas
    change AEStronglyMeasurable (F' 0) (μ.prod μ)
    refine hrawMeas.congr (Eventually.of_forall fun z => ?_)
    simp only [F', zero_smul, add_zero]
  obtain ⟨hprimeInt, hdInt⟩ :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := ν) (F := F) (F' := F')
      (bound := fun z => 2 * C * (|rho z.1| * |rho z.2|))
      (Metric.ball_mem_nhds (0 : ℝ) hε) hFmeas hF0 hFprimeMeas hbound hmajor hFdiff
  have hprime0 (z : Space N × Space N) :
      F' 0 z = -(logPairedTangent X z * rho z.1 * rho z.2) := by
    dsimp only [F', logPairedTangent, a, b]
    simp only [zero_smul, add_zero]
    ring
  have hpInt : Integrable (fun z : Space N × Space N =>
      logPairedTangent X z * rho z.1 * rho z.2) ν :=
    hprimeInt.neg.congr (Eventually.of_forall fun z => by
      change -(F' 0 z) = logPairedTangent X z * rho z.1 * rho z.2
      rw [hprime0]
      ring)
  have hSlope : (∫ z, F' 0 z ∂ν) =
      -(∫ z, logPairedTangent X z * rho z.1 * rho z.2 ∂ν) := by
    rw [integral_congr_ae (Eventually.of_forall hprime0), integral_neg]
  rw [hSlope] at hdInt
  refine ⟨hpInt, hdInt.congr_of_eventuallyEq ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
  exact (hdata t (htδ ht)).2.2.2.2.2.2.2.2.2

/-- Actual global free-energy minimality applies to the legal spatial path. -/
theorem IsGlobalMaximizer.logSpatial_stationarity {N : ℕ} (hN : 1 ≤ N)
    {beta : ℝ} (hb : 1 < beta) {rho : Profile N}
    (hmax : IsGlobalMaximizer N beta rho)
    {X : Space N → Space N} (hX : ContDiff ℝ 1 X)
    (hc : HasCompactSupport X) :
    (∫ z, logPairedTangent X z * rho z.1 * rho z.2
      ∂((lebesgue N).prod (lebesgue N))) =
      logMu N beta * (beta - 1) *
        (∫ x, |rho x| ^ beta * logSpatialDivergence X x ∂lebesgue N) := by
  have hrho : DensityClass N beta rho := hmax.1
  have hfinite : FiniteFarEnergy rho := hmax.2.1
  have hMoment := hrho.logSpatialMoment_hasDerivAt_zero hN hb hfinite hX hc
  have hPair := hrho.logSpatialPair_hasDerivAt_zero hN hb hfinite hX hc
  have hzeroDensity : logSpatialDensity rho X 0 = rho := by
    funext y
    have hPhi0 (x : Space N) : logSpatialMap X 0 x = x := by
      simp only [logSpatialMap, zero_smul, add_zero]
    have hInj : Function.Injective (logSpatialMap X 0) := by
      intro x y hxy
      simpa only [hPhi0] using hxy
    have hInv : Function.invFun (logSpatialMap X 0) y = y := by
      simpa only [hPhi0] using Function.leftInverse_invFun hInj y
    change rho (Function.invFun (logSpatialMap X 0) y) /
      logSpatialJacobian X 0 (Function.invFun (logSpatialMap X 0) y) = rho y
    rw [hInv]
    have hJzero : logSpatialJacobian X 0 y = 1 := by
      have hOpzero : ContinuousLinearMap.id ℝ (Space N) +
          (0 : ℝ) • fderiv ℝ X y = ContinuousLinearMap.id ℝ (Space N) := by
        ext v
        simp
      change (ContinuousLinearMap.id ℝ (Space N) +
        (0 : ℝ) • fderiv ℝ X y).toLinearMap.det = 1
      rw [hOpzero]
      simp
    rw [hJzero, div_one]
  obtain ⟨δ, hδ, hdata⟩ := hrho.logSpatialDensity_data hN hb hfinite hX hc
  have hmin : IsLocalMin (logSpatialFreeEnergy beta rho X) 0 := by
    change ∀ᶠ t in 𝓝 (0 : ℝ), logSpatialFreeEnergy beta rho X 0 ≤
      logSpatialFreeEnergy beta rho X t
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    have ht' : |t| < δ := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht
    rcases hdata t ht' with ⟨hH, hJ, hPhi, hnn, h1, hbeta, hmass, hf, hM, hE⟩
    have hcomp := hmax.finite_mass_freeEnergy_minimum hN hb hnn h1 hbeta hmass hf
    simpa only [logSpatialFreeEnergy, hzeroDensity, hrho.beta_moment, mul_one] using hcomp
  have hd := (hMoment.const_mul (logMu N beta)).sub hPair.2
  change HasDerivAt (logSpatialFreeEnergy beta rho X)
    (logMu N beta * ((1 - beta) * ∫ x, |rho x| ^ beta * logSpatialDivergence X x
      ∂lebesgue N) -
      (-∫ z, logPairedTangent X z * rho z.1 * rho z.2
        ∂((lebesgue N).prod (lebesgue N)))) 0 at hd
  have hstationary := hmin.hasDerivAt_eq_zero hd
  nlinarith only [hstationary]

end TfcTf000.CriticalLog
