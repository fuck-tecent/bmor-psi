import Conjectures.Tfc.Route251.Part4PhysicalBand
import Conjectures.Tfc.Route251.Part4Positivity
import Mathlib.MeasureTheory.Function.ContinuousMapDense

namespace TfcRoute251

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

section GroundState

-- Inlined algebraic lift from SharedPhysicalBandLift
private lemma physical_band_lift (v y : ℝ) (hv : 0 ≤ v) (hv₁ : v ≤ 1)
    (hz : |v * (y + v ^ 4 * y ^ 5)| ≤ 3)
    (hband : |(1 - v) * (y + v ^ 4 * y ^ 5)| ≤ 12 / 25) :
    let G := fun a : ℝ => a + v ^ 4 * a ^ 5
    let z := v * G y
    let b := if v = 1 then (3 : ℝ) else min 3 ((12 / 25 : ℝ) * v / (1 - v))
    let c := max (-b) (min b z)
    let w := Function.invFun (fun s : ℝ => s + s ^ 5) c
    (if v = 0 then 0 else 5 / v ^ 2 * (w ^ 3 + 3 * w ^ 2 / (1 + 5 * w ^ 4) * (z - c))) = 5 * v * y ^ 3 := by
  intro G z b c w
  have hzband : |z| ≤ b := by
    dsimp only [b]
    split_ifs with h
    · exact hz
    · refine le_min hz ((le_div_iff₀ (sub_pos.mpr (lt_of_le_of_ne hv₁ h))).2 ?_)
      have heq : |z| * (1 - v) = v * |(1 - v) * G y| := by
        dsimp only [z]
        rw [abs_mul, abs_mul, abs_of_nonneg hv, abs_of_nonneg (sub_nonneg.mpr hv₁)]
        ring
      rw [heq, mul_comm (12 / 25 : ℝ) v]
      exact mul_le_mul_of_nonneg_left hband hv
  have hc : c = z := by
    dsimp only [c]
    rw [min_eq_right (abs_le.mp hzband).2, max_eq_right (abs_le.mp hzband).1]
  have hp : StrictMono (fun s : ℝ => s ^ 5) :=
    (show Odd (5 : ℕ) from ⟨2, by decide⟩).strictMono_pow
  let f : ℝ → ℝ := fun s => s + s ^ 5
  have hf : StrictMono f := fun _ _ hst => add_lt_add hst (hp hst)
  have hfy : f (v * y) = z := by dsimp only [f, z, G]; ring
  have hw : w = v * y := by
    change Function.invFun f c = v * y
    rw [hc, ← hfy]
    exact Function.leftInverse_invFun hf.injective _
  rw [hw, hc, sub_self, mul_zero, add_zero]
  split_ifs with h
  · simp [h]
  · field_simp [h]

-- Helper: pushforward of μS3 under s ↦ clampI (s 3) equals (2 π^2) • μI
private lemma lintegral_μS3_clampI {F : I → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ s : Y4, F (clampI (s 3)) ∂μS3 = ENNReal.ofReal (2 * Real.pi ^ 2) * ∫⁻ t : I, F t ∂μI := by
  let H : ℝ × ℝ → ℝ≥0∞ := fun p => F (clampI p.1)
  have hH : Measurable H := hF.comp (continuous_clampI.measurable.comp measurable_fst)
  change ∫⁻ s : Y4, H (s 3, s 0) ∂μS3 = _
  rw [lintegral_μS3_marginal hH]
  have hinner : ∀ φ ∈ Set.Ioo (0 : ℝ) Real.pi,
      ENNReal.ofReal (Real.sin φ ^ 2) * ∫⁻ u in Set.Ioo (-1 : ℝ) 1, H (Real.cos φ, Real.sin φ * u) ∂volume =
        ENNReal.ofReal 2 * (ENNReal.ofReal (Real.sin φ ^ 2) * F (clampI (Real.cos φ))) := by
    intro φ _
    dsimp only [H]
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
    have h2 : ENNReal.ofReal (1 - (-1 : ℝ)) = ENNReal.ofReal 2 := by norm_num
    rw [h2]; ring
  have hm_sin : Measurable (fun x : ℝ => ENNReal.ofReal (Real.sin x ^ 2) * F (clampI (Real.cos x))) :=
    (ENNReal.measurable_ofReal.comp (Real.continuous_sin.pow 2).measurable).mul
      (hF.comp (continuous_clampI.measurable.comp Real.continuous_cos.measurable))
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner, lintegral_const_mul _ hm_sin]
  -- Express ∫⁻ t : I, F t ∂μI via t = cos φ on (0, π)
  have hμI_trig : ∫⁻ t : I, F t ∂μI =
      ENNReal.ofReal (2 / Real.pi) *
        ∫⁻ φ in Set.Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (Real.sin φ ^ 2) * F (clampI (Real.cos φ)) ∂volume := by
    unfold μI
    have hm_w : Measurable (fun t : I => ENNReal.ofReal (2 / Real.pi * Real.sqrt (1 - t.val ^ 2))) :=
      ENNReal.measurable_ofReal.comp ((continuous_const.mul (Real.continuous_sqrt.comp
        (continuous_const.sub (continuous_subtype_val.pow 2)))).measurable)
    rw [lintegral_withDensity_eq_lintegral_mul _ hm_w hF]
    have hval_emb : MeasurableEmbedding (Subtype.val : I → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Icc
    have hcomap : ∫⁻ t : I, ENNReal.ofReal (2 / Real.pi * Real.sqrt (1 - t.val ^ 2)) * F t ∂(volume.comap Subtype.val) =
        ∫⁻ x in I, ENNReal.ofReal (2 / Real.pi * Real.sqrt (1 - x ^ 2)) * F (clampI x) ∂volume := by
      have hmap : Measure.map (Subtype.val : I → ℝ) (volume.comap Subtype.val) = volume.restrict I := by
        refine Measure.ext fun A hA => ?_
        rw [Measure.map_apply hval_emb.measurable hA,
            Measure.comap_apply _ hval_emb.injective (fun s hs => hval_emb.measurableSet_image.mpr hs) _ (hval_emb.measurable hA),
            Measure.restrict_apply hA]
        congr 1; ext x; simp [and_comm]
      rw [← hmap, hval_emb.lintegral_map]
      refine lintegral_congr fun t => ?_
      have heq : clampI t.val = t := Subtype.ext (clampI_of_mem t.property)
      rw [heq]
    have hrew_I : ∫⁻ t : I, ENNReal.ofReal (2 / Real.pi * Real.sqrt (1 - t.val ^ 2)) * F t ∂(volume.comap Subtype.val) =
        ∫⁻ x in Set.Ioo (-1 : ℝ) 1, ENNReal.ofReal (2 / Real.pi * Real.sqrt (1 - x ^ 2)) * F (clampI x) ∂volume := by
      rw [hcomap]
      exact setLIntegral_congr Ioo_ae_eq_Icc.symm
    -- Substitute x = cos φ on (0, π)
    have himg : Real.cos '' Set.Ioo (0 : ℝ) Real.pi = Set.Ioo (-1 : ℝ) 1 := by
      ext x; simp only [Set.mem_image, Set.mem_Ioo]
      constructor
      · rintro ⟨φ, ⟨h0, hpi⟩, rfl⟩
        exact ⟨by have := Real.cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl hpi; simpa using this,
               by have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hpi.le h0; simpa using this⟩
      · rintro ⟨h1, h2⟩
        refine ⟨Real.arccos x, ⟨?_, ?_⟩, Real.cos_arccos h1.le h2.le⟩
        · exact Real.arccos_pos.mpr h2
        · exact Real.arccos_lt_pi.mpr h1
    have hderiv : ∀ φ ∈ Set.Ioo (0 : ℝ) Real.pi, HasDerivWithinAt Real.cos (-Real.sin φ) (Set.Ioo (0 : ℝ) Real.pi) φ :=
      fun φ _ => (Real.hasDerivAt_cos φ).hasDerivWithinAt
    have hinj : Set.InjOn Real.cos (Set.Ioo (0 : ℝ) Real.pi) :=
      Real.strictAntiOn_cos.injOn.mono Set.Ioo_subset_Icc_self
    dsimp only [Pi.mul_apply]
    rw [hrew_I, ← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj]
    have hcongr : ∀ φ ∈ Set.Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal |-Real.sin φ| *
          (ENNReal.ofReal (2 / Real.pi * Real.sqrt (1 - Real.cos φ ^ 2)) * F (clampI (Real.cos φ))) =
        ENNReal.ofReal (2 / Real.pi) * (ENNReal.ofReal (Real.sin φ ^ 2) * F (clampI (Real.cos φ))) := by
      intro φ hφ
      have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
      have hsqrt : Real.sqrt (1 - Real.cos φ ^ 2) = Real.sin φ := by
        rw [show 1 - Real.cos φ ^ 2 = Real.sin φ ^ 2 by linarith [Real.sin_sq_add_cos_sq φ],
            Real.sqrt_sq hsin_pos.le]
      rw [abs_neg, abs_of_pos hsin_pos, hsqrt, ← mul_assoc, ← ENNReal.ofReal_mul hsin_pos.le]
      conv_rhs => rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2; ring
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, lintegral_const_mul _ hm_sin]
  rw [hμI_trig, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2; field_simp [Real.pi_ne_zero]

-- Kernel L^(4/3) bound on S^3 (from any basepoint s0 ∈ S^3)
set_option maxHeartbeats 600000 in
private lemma lintegral_sphere_kernel_rpow_43 {s0 : Y4} (hs0 : s0 ∈ Metric.sphere (0 : Y4) 1) :
    ∫⁻ s : Y4, (ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * ‖s0 - s‖ ^ 2))) ^ ((4 : ℝ) / 3) ∂μS3 ≤
      ENNReal.ofReal (48 * Real.pi ^ ((1 : ℝ) / 3)) := by
  have hns0 : ‖s0‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hs0
  have hns0_sq : s0 0 ^ 2 + s0 1 ^ 2 + s0 2 ^ 2 + s0 3 ^ 2 = 1 := by rw [← norm_sq_Y4, hns0, one_pow]
  have hs3_mem : s0 3 ∈ I := by
    constructor <;> nlinarith [sq_nonneg (s0 0), sq_nonneg (s0 1), sq_nonneg (s0 2),
      sq_nonneg (s0 3 + 1), sq_nonneg (s0 3 - 1)]
  let t : I := clampI (s0 3)
  have ht_val : t.val = s0 3 := clampI_of_mem hs3_mem
  let r0 : ℝ := Real.sqrt (1 - t.val ^ 2)
  have hr0_sq : r0 ^ 2 = s0 0 ^ 2 + s0 1 ^ 2 + s0 2 ^ 2 := by
    dsimp only [r0]; rw [Real.sq_sqrt (by rw [ht_val]; nlinarith [sq_nonneg (s0 0), sq_nonneg (s0 1), sq_nonneg (s0 2)]), ht_val]; linarith
  let H := householder4 (s0 0 - r0) (s0 1) (s0 2)
  have hHs0 : H s0 = pOfI t := by
    change householder4LM (s0 0 - r0) (s0 1) (s0 2) s0 = pOfI t
    unfold householder4LM
    by_cases h : (s0 0 - r0) ^ 2 + s0 1 ^ 2 + s0 2 ^ 2 = 0
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, h, ↓reduceIte]
      have h0 : s0 0 = r0 := by nlinarith [sq_nonneg (s0 0 - r0), sq_nonneg (s0 1), sq_nonneg (s0 2)]
      have h1 : s0 1 = 0 := by nlinarith [sq_nonneg (s0 0 - r0), sq_nonneg (s0 1), sq_nonneg (s0 2)]
      have h2 : s0 2 = 0 := by nlinarith [sq_nonneg (s0 0 - r0), sq_nonneg (s0 1), sq_nonneg (s0 2)]
      ext i; fin_cases i
      · simpa [pOfI, r0] using h0
      · simpa [pOfI] using h1
      · simpa [pOfI] using h2
      · simpa [pOfI] using ht_val.symm
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, h, ↓reduceIte]
      have hdot : 2 * (s0 0 * (s0 0 - r0) + s0 1 * s0 1 + s0 2 * s0 2) =
          (s0 0 - r0) ^ 2 + s0 1 ^ 2 + s0 2 ^ 2 := by linarith [hr0_sq]
      have hd1 : 2 * (s0 0 * (s0 0 - r0) + s0 1 * s0 1 + s0 2 * s0 2) /
          ((s0 0 - r0) ^ 2 + s0 1 ^ 2 + s0 2 ^ 2) = 1 := by rw [hdot, div_self h]
      ext i; fin_cases i
      · simp only [Fin.zero_eta, WithLp.ofLp_toLp, Matrix.cons_val_zero, pOfI, hd1, one_mul]; dsimp only [r0]; ring
      · simp only [Fin.mk_one, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero, pOfI, hd1, one_mul]; ring
      · simp only [Fin.reduceFinMk, WithLp.ofLp_toLp, Matrix.cons_val, pOfI, hd1, one_mul]; ring
      · simp only [Fin.reduceFinMk, WithLp.ofLp_toLp, Matrix.cons_val, pOfI, ht_val]
  have hmpH := (householder4_measurePreserving_μS3 (s0 0 - r0) (s0 1) (s0 2)).symm H.toHomeomorph.toMeasurableEquiv
  have hdistH : ∀ s : Y4, ‖s0 - H.symm s‖ = ‖pOfI t - s‖ := fun s => by
    have h1 := H.norm_map (s0 - H.symm s)
    rw [map_sub, hHs0, LinearIsometryEquiv.apply_symm_apply H s] at h1
    exact h1.symm
  have hstepH : ∫⁻ s : Y4, (ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * ‖s0 - s‖ ^ 2))) ^ ((4 : ℝ) / 3) ∂μS3 =
      ∫⁻ s : Y4, (ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * ‖pOfI t - s‖ ^ 2))) ^ ((4 : ℝ) / 3) ∂μS3 := by
    rw [← hmpH.lintegral_comp_emb H.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun s : Y4 => (ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * ‖s0 - s‖ ^ 2))) ^ ((4 : ℝ) / 3))]
    exact lintegral_congr fun s => by
      have hsymm : H.toHomeomorph.toMeasurableEquiv.symm s = H.symm s := rfl
      rw [hsymm, hdistH s]
  rw [hstepH]
  -- Rotate pOfI t to north pole e3
  have ht1 : 0 ≤ 1 - t.val ^ 2 := by nlinarith [t.property.1, t.property.2]
  have hcs : t.val ^ 2 + Real.sqrt (1 - t.val ^ 2) ^ 2 = 1 := by rw [Real.sq_sqrt ht1]; ring
  let R := rot03 t.val (Real.sqrt (1 - t.val ^ 2)) hcs
  have hmpR := rot03_measurePreserving_μS3 _ _ hcs
  let e3 : Y4 := WithLp.toLp 2 ![0, 0, 0, 1]
  have hRe3 : R e3 = pOfI t := by ext i; fin_cases i <;> simp [R, rot03_apply, e3, pOfI]
  rw [← hmpR.lintegral_comp_emb R.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  have hae : (fun s : Y4 => (ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * ‖pOfI t - R s‖ ^ 2))) ^ ((4 : ℝ) / 3)) =ᵐ[μS3]
      fun s : Y4 => ENNReal.ofReal ((1 / (4 * Real.pi ^ 2 * (1 - s 3))) ^ ((4 : ℝ) / 3)) := by
    filter_upwards [μS3_ae_sphere] with s hs
    have hns : ‖s‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hs
    have hns2 : s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 + s 3 ^ 2 = 1 := by rw [← norm_sq_Y4, hns, one_pow]
    have h1ms : 0 ≤ 1 - s 3 := by nlinarith [sq_nonneg (s 0), sq_nonneg (s 1), sq_nonneg (s 2), sq_nonneg (s 3 - 1)]
    have hdist : ‖pOfI t - R s‖ ^ 2 = 2 * (1 - s 3) := by
      rw [← hRe3, ← map_sub, R.norm_map, norm_sq_Y4]
      simp only [PiLp.sub_apply, e3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith
    rw [hdist, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    congr 2; ring
  rw [lintegral_congr_ae hae]
  let Hm : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal ((1 / (4 * Real.pi ^ 2 * (1 - p.1))) ^ ((4 : ℝ) / 3))
  have hHm : Measurable Hm :=
    ENNReal.measurable_ofReal.comp
      ((measurable_const.div (measurable_const.mul (continuous_const.sub continuous_fst).measurable)).pow_const _)
  change ∫⁻ s : Y4, Hm (s 3, s 0) ∂μS3 ≤ _
  rw [lintegral_μS3_marginal hHm]
  have hphi_bound : ∀ φ ∈ Set.Ioo (0 : ℝ) Real.pi,
      ENNReal.ofReal (Real.sin φ ^ 2) * ∫⁻ u in Set.Ioo (-1 : ℝ) 1, Hm (Real.cos φ, Real.sin φ * u) ∂volume ≤
        ENNReal.ofReal (8 / Real.pi ^ 2 * φ ^ (-(2 : ℝ) / 3)) := by
    intro φ hφ
    have hsin_half_pos : 0 < Real.sin (φ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith [hφ.2, Real.pi_pos])
    have h1mc : 1 - Real.cos φ = 2 * Real.sin (φ / 2) ^ 2 := by
      have h := Real.cos_two_mul (φ / 2)
      rw [show 2 * (φ / 2) = φ by ring] at h
      linarith [Real.sin_sq_add_cos_sq (φ / 2)]
    have hsin_eq : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
      have h := Real.sin_two_mul (φ / 2); rwa [show 2 * (φ / 2) = φ by ring] at h
    have hsin_lb : φ / Real.pi ≤ Real.sin (φ / 2) := by
      have h := Real.mul_le_sin (by linarith [hφ.1] : 0 ≤ φ / 2) (by linarith [hφ.2] : φ / 2 ≤ Real.pi / 2)
      linarith [show 2 / Real.pi * (φ / 2) = φ / Real.pi by field_simp [Real.pi_ne_zero]]
    have hu_const : ∫⁻ u in Set.Ioo (-1 : ℝ) 1, Hm (Real.cos φ, Real.sin φ * u) ∂volume =
        ENNReal.ofReal 2 * ENNReal.ofReal ((1 / (4 * Real.pi ^ 2 * (1 - Real.cos φ))) ^ ((4 : ℝ) / 3)) := by
      dsimp only [Hm]; rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
      norm_num; rw [mul_comm]
    rw [hu_const, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsin2_le : Real.sin φ ^ 2 ≤ 4 * Real.sin (φ / 2) ^ 2 := by
      rw [hsin_eq]; have hc2 : Real.cos (φ / 2) ^ 2 ≤ 1 := by nlinarith [Real.cos_le_one (φ / 2), Real.neg_one_le_cos (φ / 2)]
      nlinarith [sq_nonneg (Real.sin (φ / 2))]
    have hterm1 : Real.sin φ ^ 2 * 2 * (1 / (4 * Real.pi ^ 2 * (1 - Real.cos φ))) ^ ((4 : ℝ) / 3) ≤
        8 * Real.sin (φ / 2) ^ 2 * (1 / (8 * Real.pi ^ 2 * Real.sin (φ / 2) ^ 2)) ^ ((4 : ℝ) / 3) := by
      rw [h1mc]
      have heq : 4 * Real.pi ^ 2 * (2 * Real.sin (φ / 2) ^ 2) = 8 * Real.pi ^ 2 * Real.sin (φ / 2) ^ 2 := by ring
      rw [heq]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hterm2 : 8 * Real.sin (φ / 2) ^ 2 * (1 / (8 * Real.pi ^ 2 * Real.sin (φ / 2) ^ 2)) ^ ((4 : ℝ) / 3) ≤
        8 / Real.pi ^ 2 * φ ^ (-(2 : ℝ) / 3) := by
      have h8 : (1 / (8 * Real.pi ^ 2 * Real.sin (φ / 2) ^ 2)) ^ ((4 : ℝ) / 3) =
          (1 / (8 * Real.pi ^ 2)) ^ ((4 : ℝ) / 3) * (Real.sin (φ / 2) ^ 2) ^ (-(4 : ℝ) / 3) := by
        rw [one_div, mul_inv, Real.mul_rpow (by positivity) (by positivity), one_div,
            Real.inv_rpow (sq_nonneg _), ← Real.rpow_neg (sq_nonneg _)]
        congr 1; congr 1; ring
      rw [h8]
      have hcomb : Real.sin (φ / 2) ^ 2 * (Real.sin (φ / 2) ^ 2) ^ (-(4 : ℝ) / 3) =
          Real.sin (φ / 2) ^ (-(2 : ℝ) / 3) := by
        have hpos : 0 < Real.sin (φ / 2) ^ 2 := sq_pos_of_pos hsin_half_pos
        conv_lhs => arg 1; rw [← Real.rpow_one (Real.sin (φ / 2) ^ 2)]
        rw [← Real.rpow_add hpos, ← Real.rpow_natCast, ← Real.rpow_mul hsin_half_pos.le]
        congr 1; norm_num
      have hsin_rpow : Real.sin (φ / 2) ^ (-(2 : ℝ) / 3) ≤ (φ / Real.pi) ^ (-(2 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_nonpos (div_pos hφ.1 Real.pi_pos) hsin_lb (by norm_num)
      have hpi_rpow : (φ / Real.pi) ^ (-(2 : ℝ) / 3) = Real.pi ^ ((2 : ℝ) / 3) * φ ^ (-(2 : ℝ) / 3) := by
        rw [Real.div_rpow hφ.1.le Real.pi_pos.le, div_eq_mul_inv, ← Real.rpow_neg Real.pi_pos.le, mul_comm]
        congr 1; congr 1; ring
      have hcoef : 8 * (1 / (8 * Real.pi ^ 2)) ^ ((4 : ℝ) / 3) * Real.pi ^ ((2 : ℝ) / 3) ≤ 8 / Real.pi ^ 2 := by
        have h1 : (1 / (8 * Real.pi ^ 2)) ^ ((4 : ℝ) / 3) ≤ 1 / (8 * Real.pi ^ 2) := by
          have hle1 : 1 / (8 * Real.pi ^ 2) ≤ 1 := by
            rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
          calc (1 / (8 * Real.pi ^ 2)) ^ ((4 : ℝ) / 3)
              ≤ (1 / (8 * Real.pi ^ 2)) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge (by positivity) hle1 (by norm_num)
            _ = 1 / (8 * Real.pi ^ 2) := Real.rpow_one _
        have h2 : Real.pi ^ ((2 : ℝ) / 3) ≤ 8 := by
          have hlt : Real.pi < 8 := by linarith [Real.pi_lt_four]
          calc Real.pi ^ ((2 : ℝ) / 3) ≤ Real.pi ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by norm_num)
            _ = Real.pi := Real.rpow_one _
            _ ≤ 8 := hlt.le
        have h3 : 8 * (1 / (8 * Real.pi ^ 2)) * 8 = 8 / Real.pi ^ 2 := by field_simp [Real.pi_ne_zero]
        calc 8 * (1 / (8 * Real.pi ^ 2)) ^ ((4 : ℝ) / 3) * Real.pi ^ ((2 : ℝ) / 3)
            ≤ 8 * (1 / (8 * Real.pi ^ 2)) * 8 :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (by positivity) (by positivity)
          _ = 8 / Real.pi ^ 2 := h3
      calc 8 * Real.sin (φ / 2) ^ 2 * ((1 / (8 * Real.pi ^ 2)) ^ ((4 : ℝ) / 3) * (Real.sin (φ / 2) ^ 2) ^ (-(4 : ℝ) / 3))
          = (8 * (1 / (8 * Real.pi ^ 2)) ^ ((4 : ℝ) / 3)) *
              (Real.sin (φ / 2) ^ 2 * (Real.sin (φ / 2) ^ 2) ^ (-(4 : ℝ) / 3)) := by ring
        _ = (8 * (1 / (8 * Real.pi ^ 2)) ^ ((4 : ℝ) / 3)) * Real.sin (φ / 2) ^ (-(2 : ℝ) / 3) := by rw [hcomb]
        _ ≤ (8 * (1 / (8 * Real.pi ^ 2)) ^ ((4 : ℝ) / 3)) * (Real.pi ^ ((2 : ℝ) / 3) * φ ^ (-(2 : ℝ) / 3)) := by
              rw [← hpi_rpow]; exact mul_le_mul_of_nonneg_left hsin_rpow (by positivity)
        _ = (8 * (1 / (8 * Real.pi ^ 2)) ^ ((4 : ℝ) / 3) * Real.pi ^ ((2 : ℝ) / 3)) * φ ^ (-(2 : ℝ) / 3) := by ring
        _ ≤ (8 / Real.pi ^ 2) * φ ^ (-(2 : ℝ) / 3) := mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hφ.1.le _)
    exact hterm1.trans hterm2
  -- Integrate φ^(-2/3) on (0, π) = 3 * π^(1/3)
  have hint_phi : ∫⁻ φ in Set.Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (φ ^ (-(2 : ℝ) / 3)) ∂volume ≤
      ENNReal.ofReal (3 * Real.pi ^ ((1 : ℝ) / 3)) := by
    let seq : ℕ → ℝ := fun n => Real.pi / ((n : ℝ) + 2)
    have hseq_pos : ∀ n, 0 < seq n := fun n => by dsimp only [seq]; positivity
    have hseq_lt : ∀ n, seq n < Real.pi := fun n => by
      dsimp only [seq]; exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) n])
    have hseq_anti : Antitone seq := fun m n hmn =>
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
        (by have : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn; linarith)
    have hunion : (⋃ n : ℕ, Set.Ioo (seq n) Real.pi) = Set.Ioo (0 : ℝ) Real.pi := by
      ext φ; simp only [Set.mem_iUnion, Set.mem_Ioo]
      constructor
      · rintro ⟨n, h1, h2⟩; exact ⟨(hseq_pos n).trans h1, h2⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨N, hN⟩ := exists_nat_gt (Real.pi / φ)
        refine ⟨N, ?_, h2⟩
        dsimp only [seq]; rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ h1).mp hN; nlinarith
    have hmon : Monotone (fun n : ℕ => (Set.Ioo (seq n) Real.pi).indicator
        (fun φ => ENNReal.ofReal (φ ^ (-(2 : ℝ) / 3)))) := fun m n hmn φ =>
      Set.indicator_le_indicator_of_subset (Set.Ioo_subset_Ioo_left (hseq_anti hmn)) (fun _ => zero_le) φ
    have hsup : (fun φ : ℝ => (Set.Ioo (0 : ℝ) Real.pi).indicator (fun φ => ENNReal.ofReal (φ ^ (-(2 : ℝ) / 3))) φ) =
        fun φ => ⨆ n : ℕ, (Set.Ioo (seq n) Real.pi).indicator (fun φ => ENNReal.ofReal (φ ^ (-(2 : ℝ) / 3))) φ := by
      funext φ
      by_cases hφ : φ ∈ Set.Ioo (0 : ℝ) Real.pi
      · rw [Set.indicator_of_mem hφ]; rw [← hunion, Set.mem_iUnion] at hφ
        obtain ⟨n0, hn0⟩ := hφ
        exact le_antisymm (le_iSup_of_le n0 (by rw [Set.indicator_of_mem hn0]))
          (iSup_le fun n => Set.indicator_le_self _ _ φ)
      · rw [Set.indicator_of_notMem hφ]; symm
        exact le_antisymm (iSup_le fun n => by
          rw [Set.indicator_of_notMem (fun h : φ ∈ Set.Ioo (seq n) Real.pi => hφ ⟨(hseq_pos n).trans h.1, h.2⟩)]) zero_le
    have hm : Measurable (fun φ : ℝ => ENNReal.ofReal (φ ^ (-(2 : ℝ) / 3))) :=
      ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
    rw [← lintegral_indicator measurableSet_Ioo, hsup, lintegral_iSup (fun n => hm.indicator measurableSet_Ioo) hmon]
    refine iSup_le fun n => ?_
    rw [lintegral_indicator measurableSet_Ioo]
    have hcont : ContinuousOn (fun φ : ℝ => φ ^ (-(2 : ℝ) / 3)) (Set.Icc (seq n) Real.pi) :=
      continuousOn_id.rpow_const fun φ hφ => Or.inl (lt_of_lt_of_le (hseq_pos n) hφ.1).ne'
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (seq n) Real.pi)] fun φ : ℝ => φ ^ (-(2 : ℝ) / 3) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with φ hφ
      exact Real.rpow_nonneg ((hseq_pos n).trans hφ.1).le _
    rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self) hnn,
        setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (hseq_lt n).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hderiv : ∀ φ ∈ Set.uIcc (seq n) Real.pi,
        HasDerivAt (fun t : ℝ => 3 * t ^ ((1 : ℝ) / 3)) (φ ^ (-(2 : ℝ) / 3)) φ := by
      intro φ hφ
      rw [Set.uIcc_of_le (hseq_lt n).le] at hφ
      have hφ0 : 0 < φ := lt_of_lt_of_le (hseq_pos n) hφ.1
      have hd := (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 3) (Or.inl hφ0.ne')).const_mul 3
      convert hd using 1; norm_num; ring
    have hcont_u : ContinuousOn (fun φ : ℝ => φ ^ (-(2 : ℝ) / 3)) (Set.uIcc (seq n) Real.pi) := by
      rwa [Set.uIcc_of_le (hseq_lt n).le]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_u.intervalIntegrable]
    have hnn2 : 0 ≤ 3 * (seq n) ^ ((1 : ℝ) / 3) := by positivity
    linarith
  calc ENNReal.ofReal (2 * Real.pi) * _
      ≤ ENNReal.ofReal (2 * Real.pi) *
          ∫⁻ φ in Set.Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (8 / Real.pi ^ 2 * φ ^ (-(2 : ℝ) / 3)) ∂volume :=
        mul_le_mul_of_nonneg_left (setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ hphi_bound)) zero_le
    _ = ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal (8 / Real.pi ^ 2) *
          ∫⁻ φ in Set.Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (φ ^ (-(2 : ℝ) / 3)) ∂volume) := by
        congr 1
        have hcongr : ∀ φ ∈ Set.Ioo (0 : ℝ) Real.pi,
            ENNReal.ofReal (8 / Real.pi ^ 2 * φ ^ (-(2 : ℝ) / 3)) =
              ENNReal.ofReal (8 / Real.pi ^ 2) * ENNReal.ofReal (φ ^ (-(2 : ℝ) / 3)) :=
          fun _ _ => ENNReal.ofReal_mul (by positivity)
        have hm_phi : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ (-(2 : ℝ) / 3))) :=
          ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
        rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, lintegral_const_mul _ hm_phi]
    _ ≤ ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal (8 / Real.pi ^ 2) * ENNReal.ofReal (3 * Real.pi ^ ((1 : ℝ) / 3))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_phi zero_le) zero_le
    _ = ENNReal.ofReal (48 / Real.pi * Real.pi ^ ((1 : ℝ) / 3)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp [Real.pi_ne_zero]; ring
    _ ≤ ENNReal.ofReal (48 * Real.pi ^ ((1 : ℝ) / 3)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : 48 / Real.pi ≤ 48 := div_le_self (by norm_num) (by linarith [Real.pi_gt_three])
        exact mul_le_mul_of_nonneg_right h1 (by positivity)

-- Local helper: open annulus in X3 has positive volume
private lemma volume_annulus_pos_X3' {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < (volume : Measure X3) {x : X3 | a < ‖x‖ ∧ ‖x‖ < b} := by
  let S : Set X3 := {x : X3 | a < ‖x‖ ∧ ‖x‖ < b}
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_lt continuous_norm.measurable measurable_const)
  rw [← setLIntegral_one, ← lintegral_indicator hS_meas]
  have hrew : ∫⁻ x : X3, S.indicator (fun _ => (1 : ℝ≥0∞)) x ∂volume =
      ∫⁻ x : X3, (Set.Ioo a b).indicator (fun _ => (1 : ℝ≥0∞)) ‖x‖ ∂volume := by
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show ‖x‖ ∈ Set.Ioo a b from hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show ‖x‖ ∉ Set.Ioo a b from hx)]
  rw [hrew, lintegral_X3_radial (f := (Set.Ioo a b).indicator (fun _ => (1 : ℝ≥0∞)))
    (measurable_const.indicator measurableSet_Ioo)]
  have hpos_int : 0 < ∫⁻ s in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (s ^ 2) * (Set.Ioo a b).indicator (fun _ => (1 : ℝ≥0∞)) s ∂volume := by
    have hsub : Set.Ioo a b ⊆ Set.Ioi 0 := fun _ hs => lt_of_le_of_lt ha hs.1
    have hrew2 : (fun s : ℝ => ENNReal.ofReal (s ^ 2) * (Set.Ioo a b).indicator (fun _ => (1 : ℝ≥0∞)) s) =
        (Set.Ioo a b).indicator (fun s => ENNReal.ofReal (s ^ 2)) := by
      funext s; by_cases hs : s ∈ Set.Ioo a b <;> simp [Set.indicator, hs]
    rw [hrew2, lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_left.mpr hsub]
    let m : ℝ := (a + b) / 2
    have hm_pos : 0 < m := by dsimp only [m]; linarith
    have hm_lt : m < b := by dsimp only [m]; linarith
    have hIsub : Set.Ioo m b ⊆ Set.Ioo a b := fun s hs => ⟨by dsimp only [m] at hs; linarith [hs.1], hs.2⟩
    calc (0 : ℝ≥0∞) < ENNReal.ofReal (m ^ 2) * ENNReal.ofReal (b - m) :=
          ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hm_pos)).ne'
            (ENNReal.ofReal_pos.mpr (sub_pos.mpr hm_lt)).ne'
      _ = ∫⁻ _ in Set.Ioo m b, ENNReal.ofReal (m ^ 2) ∂volume := by
          rw [setLIntegral_const, Real.volume_Ioo]
      _ ≤ ∫⁻ s in Set.Ioo m b, ENNReal.ofReal (s ^ 2) ∂volume :=
          setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun s hs =>
            ENNReal.ofReal_le_ofReal (by nlinarith [hs.1]))
      _ ≤ ∫⁻ s in Set.Ioo a b, ENNReal.ofReal (s ^ 2) ∂volume :=
          lintegral_mono_set hIsub
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hpos_int.ne'

-- Conjunct 5: every radial decreasing ground state embeds into a zero of residual 5!
set_option maxHeartbeats 800000 in
theorem conjunct5 :
    ∀ u : X3 → ℝ, groundFun u → decFun 0 u →
      ∃ c : Fin 5 → ℝ, residual 5 c = 0 ∧ embedFun u (field 5 c) := by
  intro u hu hdec
  obtain ⟨g, hg_anti, hg_nn, hg_ae, hband, _⟩ := ground_physical_band hu hdec
  have hu_pos_ae := ground_pos_ae hu
  -- Define bounded measurable source hI : I → ℝ on (-1, 1)
  let rOfI : I → ℝ := fun t => 10 * Real.sqrt ((1 - vI t) / vI t)
  let hI : I → ℝ := fun t =>
    if -1 < t.val ∧ t.val < 1 then 5 * (vI t) ^ (-(2 : ℝ)) * (g (rOfI t)) ^ ((3 : ℝ) / 2) else 0
  have hhI_meas : Measurable hI := by
    have hv_cont : Continuous vI := (continuous_const.add continuous_subtype_val).div_const 2
    have hr_meas : Measurable rOfI :=
      measurable_const.mul (Real.continuous_sqrt.measurable.comp ((measurable_const.sub hv_cont.measurable).div hv_cont.measurable))
    have hset : MeasurableSet {a : I | -1 < a.val ∧ a.val < 1} := by
      change MeasurableSet ({a : I | (-1 : ℝ) < a.val} ∩ {a : I | a.val < (1 : ℝ)})
      exact (measurableSet_lt measurable_const continuous_subtype_val.measurable).inter
        (measurableSet_lt continuous_subtype_val.measurable measurable_const)
    exact Measurable.ite hset
      ((measurable_const.mul (hv_cont.measurable.pow_const _)).mul ((hg_anti.measurable.comp hr_meas).pow_const _))
      measurable_const
  -- Show 0 ≤ hI t ≤ 240 everywhere on I!
  have hhI_bd : ∀ t : I, 0 ≤ hI t ∧ hI t ≤ 240 := by
    intro t
    dsimp only [hI]
    split_ifs with ht
    · have hv_pos : 0 < vI t := by unfold vI; linarith [ht.1]
      have hv_lt1 : vI t < 1 := by unfold vI; linarith [ht.2]
      have hr_pos : 0 < rOfI t := by
        dsimp only [rOfI]; exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos (by linarith) hv_pos))
      -- Get g (rOfI t)^(1/2) ≤ 3 and (rOfI t)^2 * g (rOfI t)^(1/2) ≤ 48 from hband + EL
      have hgr_bd : (g (rOfI t)) ^ ((1 : ℝ) / 2) ≤ 3 ∧ (rOfI t) ^ 2 * (g (rOfI t)) ^ ((1 : ℝ) / 2) ≤ 48 := by
        have hEL_ae : ∀ᵐ x ∂volume, (g ‖x‖) ^ ((1 : ℝ) / 2) ≤ potentialFun u x := by
          filter_upwards [hu.2.2.1, hg_ae, hu_pos_ae] with x hEL hx hpos
          rw [hx] at hEL hpos
          have hrt : 0 < (g ‖x‖) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hpos _
          have h1 : (g ‖x‖ + (g ‖x‖) ^ ((4 : ℝ) - 1)) / (g ‖x‖) ^ ((1 : ℝ) / 2) =
              (g ‖x‖) ^ ((1 : ℝ) / 2) + (g ‖x‖) ^ ((5 : ℝ) / 2) := by
            rw [add_div]
            have ha : g ‖x‖ / (g ‖x‖) ^ ((1 : ℝ) / 2) = (g ‖x‖) ^ ((1 : ℝ) / 2) := by
              conv_lhs => arg 1; rw [← Real.rpow_one (g ‖x‖)]
              rw [← Real.rpow_sub hpos]; norm_num
            have hb : (g ‖x‖) ^ ((4 : ℝ) - 1) / (g ‖x‖) ^ ((1 : ℝ) / 2) = (g ‖x‖) ^ ((5 : ℝ) / 2) := by
              rw [← Real.rpow_sub hpos]; norm_num
            rw [ha, hb]
          have h2 : potentialFun u x * (g ‖x‖) ^ (((3 : ℝ) / 2) - 1) / (g ‖x‖) ^ ((1 : ℝ) / 2) = potentialFun u x := by
            rw [show ((3 : ℝ) / 2) - 1 = 1 / 2 by norm_num, mul_div_cancel_right₀ _ hrt.ne']
          have heq : (g ‖x‖) ^ ((1 : ℝ) / 2) + (g ‖x‖) ^ ((5 : ℝ) / 2) = potentialFun u x := by
            rw [← h1, hEL, h2]
          linarith [Real.rpow_nonneg (hg_nn ‖x‖) ((5 : ℝ) / 2)]
        have hle_of : ∀ {B : ℝ}, (∀ x : X3, rOfI t / 2 < ‖x‖ → ‖x‖ < rOfI t → potentialFun u x ≤ B) →
            (g (rOfI t)) ^ ((1 : ℝ) / 2) ≤ B := by
          intro B hB
          -- Pick witness in annulus (rOfI t / 2, rOfI t)
          let A : Set X3 := {x : X3 | rOfI t / 2 < ‖x‖ ∧ ‖x‖ < rOfI t}
          have hposA : 0 < (volume : Measure X3) A := volume_annulus_pos_X3' (by linarith) (by linarith)
          have hne : (A ∩ {x : X3 | (g ‖x‖) ^ ((1 : ℝ) / 2) ≤ potentialFun u x}).Nonempty := by
            by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
            exact hposA.ne' (measure_mono_null
              (fun x hx => show ¬ ((g ‖x‖) ^ ((1 : ℝ) / 2) ≤ potentialFun u x) from
                fun hP => Set.eq_empty_iff_forall_notMem.mp hemp x ⟨hx, hP⟩)
              (ae_iff.mp hEL_ae))
          obtain ⟨x, ⟨hx1, hx2⟩, hxEL⟩ := hne
          exact (Real.rpow_le_rpow (hg_nn _) (hg_anti hx2.le) (by norm_num)).trans (hxEL.trans (hB x hx1 hx2))
        refine ⟨hle_of fun x _ _ => (hband x).2.1, ?_⟩
        -- For r^2 g(r)^(1/2) ≤ 48, use ε-shrinking annulus (r - ε, r)
        refine le_of_forall_pos_le_add fun ε hε => ?_
        -- Pick δ ∈ (0, r/2) so 48 * (r / (r - δ))^2 ≤ 48 + ε
        have hcont : ContinuousAt (fun s : ℝ => 48 / s ^ 2) (rOfI t) :=
          continuousAt_const.div (continuousAt_id.pow 2) (sq_pos_of_pos hr_pos).ne'
        obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp hcont (ε / (rOfI t) ^ 2) (by positivity)
        let a : ℝ := max (rOfI t / 2) (rOfI t - δ / 2)
        have ha_pos : 0 < a := lt_of_lt_of_le (by linarith) (le_max_left _ _)
        have ha_lt : a < rOfI t := max_lt (by linarith) (by linarith)
        let A : Set X3 := {x : X3 | a < ‖x‖ ∧ ‖x‖ < rOfI t}
        have hposA : 0 < (volume : Measure X3) A := volume_annulus_pos_X3' ha_pos.le ha_lt
        have hne : (A ∩ {x : X3 | (g ‖x‖) ^ ((1 : ℝ) / 2) ≤ potentialFun u x}).Nonempty := by
          by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
          exact hposA.ne' (measure_mono_null
            (fun x hx => show ¬ ((g ‖x‖) ^ ((1 : ℝ) / 2) ≤ potentialFun u x) from
              fun hP => Set.eq_empty_iff_forall_notMem.mp hemp x ⟨hx, hP⟩)
            (ae_iff.mp hEL_ae))
        obtain ⟨x, ⟨hx1, hx2⟩, hxEL⟩ := hne
        have hnx_pos : 0 < ‖x‖ := ha_pos.trans hx1
        have hVx : potentialFun u x ≤ 48 / ‖x‖ ^ 2 :=
          (le_div_iff₀ (sq_pos_of_pos hnx_pos)).mpr (by rw [mul_comm]; exact (hband x).2.2)
        have hdist : dist ‖x‖ (rOfI t) < δ := by
          rw [Real.dist_eq, abs_of_neg (by linarith)]
          have : rOfI t - δ / 2 < ‖x‖ := lt_of_le_of_lt (le_max_right _ _) hx1
          linarith
        have h48x : 48 / ‖x‖ ^ 2 ≤ 48 / (rOfI t) ^ 2 + ε / (rOfI t) ^ 2 := by
          have := hδ_lt hdist; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
        have hgr : (g (rOfI t)) ^ ((1 : ℝ) / 2) ≤ 48 / (rOfI t) ^ 2 + ε / (rOfI t) ^ 2 :=
          (Real.rpow_le_rpow (hg_nn _) (hg_anti hx2.le) (by norm_num)).trans (hxEL.trans (hVx.trans h48x))
        have hmul := mul_le_mul_of_nonneg_left hgr (sq_nonneg (rOfI t))
        have hrhs : (rOfI t) ^ 2 * (48 / (rOfI t) ^ 2 + ε / (rOfI t) ^ 2) = 48 + ε := by
          field_simp [hr_pos.ne']
        linarith
      refine ⟨mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hv_pos.le _)) (Real.rpow_nonneg (hg_nn _) _), ?_⟩
      have hr2 : (rOfI t) ^ 2 = 100 * ((1 - vI t) / vI t) := by
        dsimp only [rOfI]; rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) hv_pos.le)]; ring
      have hv_inv : (vI t) ^ (-(1 : ℝ)) = 1 + (rOfI t) ^ 2 / 100 := by
        rw [hr2, Real.rpow_neg_one]; field_simp [hv_pos.ne']; ring
      have hv_prod : (vI t) ^ (-(1 : ℝ)) * (g (rOfI t)) ^ ((1 : ℝ) / 2) ≤ 4 := by
        rw [hv_inv, add_mul, one_mul, div_mul_eq_mul_div]
        linarith [hgr_bd.1, hgr_bd.2]
      -- Avoid g = 0 edge case in rpow_add by splitting on g (rOfI t) = 0
      by_cases hg0 : g (rOfI t) = 0
      · rw [hg0, Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0), mul_zero]; norm_num
      · have hg_pos : 0 < g (rOfI t) := lt_of_le_of_ne (hg_nn _) (Ne.symm hg0)
        have hrew2 : 5 * (vI t) ^ (-(2 : ℝ)) * (g (rOfI t)) ^ ((3 : ℝ) / 2) =
            5 * ((vI t) ^ (-(1 : ℝ)) * (g (rOfI t)) ^ ((1 : ℝ) / 2)) ^ 2 * (g (rOfI t)) ^ ((1 : ℝ) / 2) := by
          rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hv_pos.le,
              ← Real.rpow_natCast, ← Real.rpow_mul hg_pos.le,
              show (-(1 : ℝ)) * (2 : ℕ) = -(2 : ℝ) by norm_num,
              show ((1 : ℝ) / 2) * (2 : ℕ) = 1 by norm_num]
          have hg32 : (g (rOfI t)) ^ ((3 : ℝ) / 2) = (g (rOfI t)) ^ (1 : ℝ) * (g (rOfI t)) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_add hg_pos]; congr 1; norm_num
          rw [hg32]; ring
        rw [hrew2]
        have hsq : ((vI t) ^ (-(1 : ℝ)) * (g (rOfI t)) ^ ((1 : ℝ) / 2)) ^ 2 ≤ 16 := by
          have := pow_le_pow_left₀ (by positivity) hv_prod 2; norm_num at this; exact this
        have h1 : 5 * ((vI t) ^ (-(1 : ℝ)) * (g (rOfI t)) ^ ((1 : ℝ) / 2)) ^ 2 * (g (rOfI t)) ^ ((1 : ℝ) / 2) ≤
            5 * 16 * 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num)) hgr_bd.1 (by positivity) (by norm_num)
        linarith
    · norm_num
  -- Approximate hI in L^4(μI) by continuous f_n : Field using ContinuousMap.denseRange_toLp
  have hhI_memLp4 : MemLp hI 4 μI := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hhI_meas.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
    have hle : ∫⁻ t : I, ‖hI t‖ₑ ^ (4 : ℝ) ∂μI ≤ ENNReal.ofReal (240 ^ 4) := by
      calc ∫⁻ t : I, ‖hI t‖ₑ ^ (4 : ℝ) ∂μI
          ≤ ∫⁻ _ : I, ENNReal.ofReal (240 ^ 4) ∂μI := by
            refine lintegral_mono fun t => ?_
            rw [Real.eNorm_eq_ofReal (hhI_bd t).1, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
                ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (hhI_bd t).1]
            exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hhI_bd t).1 (hhI_bd t).2 4)
        _ = ENNReal.ofReal (240 ^ 4) := by rw [lintegral_const, μI_univ, mul_one]
    exact (lt_of_le_of_lt hle ENNReal.ofReal_lt_top).ne
  have : IsFiniteMeasure μI := ⟨by rw [μI_univ]; exact ENNReal.one_lt_top⟩
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hmemC : ∀ f : Field, MemLp f 4 μI := fun f =>
    MemLp.of_bound f.continuous.aestronglyMeasurable ‖f‖ (ae_of_all _ fun t => ContinuousMap.norm_coe_le_norm f t)
  have hint4_of : ∀ {F : I → ℝ}, MemLp F 4 μI → Integrable (fun t : I => |F t| ^ (4 : ℕ)) μI := fun hF =>
    (hF.integrable_norm_rpow (by norm_num) (by norm_num)).congr (ae_of_all _ fun t => by
      dsimp only
      rw [Real.norm_eq_abs, ENNReal.toReal_ofNat, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
  have hdense := ContinuousMap.toLp_denseRange (α := I) (E := ℝ) (𝕜 := ℝ) (p := 4) (μ := μI) (by norm_num)
  have hex_seq : ∀ n : ℕ, ∃ f : Field,
      ‖ContinuousMap.toLp 4 μI ℝ f - hhI_memLp4.toLp hI‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    rw [Metric.denseRange_iff] at hdense
    obtain ⟨f, hf⟩ := hdense (hhI_memLp4.toLp hI) (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨f, by rwa [dist_eq_norm, norm_sub_rev] at hf⟩
  let fseq : ℕ → Field := fun n => Classical.choose (hex_seq n)
  have hfseq_lt : ∀ n : ℕ, ‖ContinuousMap.toLp 4 μI ℝ (fseq n) - hhI_memLp4.toLp hI‖ < 1 / ((n : ℝ) + 1) :=
    fun n => Classical.choose_spec (hex_seq n)
  -- Helper: L^4 integral equals ‖toLp - toLp‖^4
  have hL4_eq_norm : ∀ (g1 : Field) (g2 : I → ℝ) (hg2 : MemLp g2 4 μI),
      (∫ t : I, |g1 t - g2 t| ^ (4 : ℕ) ∂μI) ^ ((1 : ℝ) / 4) =
        ‖ContinuousMap.toLp 4 μI ℝ g1 - hg2.toLp g2‖ := by
    intro g1 g2 hg2
    have hdiff_mem : MemLp (fun t : I => g1 t - g2 t) 4 μI := (hmemC g1).sub hg2
    have hdiff_eq : ContinuousMap.toLp 4 μI ℝ g1 - hg2.toLp g2 = hdiff_mem.toLp (fun t => g1 t - g2 t) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (ContinuousMap.toLp 4 μI ℝ g1) (hg2.toLp g2),
        ContinuousMap.coeFn_toLp (p := 4) (μ := μI) (𝕜 := ℝ) g1, hg2.coeFn_toLp, hdiff_mem.coeFn_toLp] with t h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, h4]
    rw [hdiff_eq, Lp.norm_def, eLpNorm_congr_ae hdiff_mem.coeFn_toLp,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hdiff_mem.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    have hint : Integrable (fun t : I => |g1 t - g2 t| ^ (4 : ℕ)) μI := hint4_of hdiff_mem
    have heq : ∫⁻ t : I, ‖g1 t - g2 t‖ₑ ^ (4 : ℝ) ∂μI = ENNReal.ofReal (∫ t : I, |g1 t - g2 t| ^ (4 : ℕ) ∂μI) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => by positivity)]
      refine lintegral_congr fun t => ?_
      rw [Real.eNorm_eq_ofReal_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
          ← ENNReal.ofReal_pow (abs_nonneg _)]
    rw [heq, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num),
        ENNReal.toReal_ofReal (by positivity)]
  -- KzonalCLM (fseq n) is Cauchy in Field → converges uniformly to W : Field!
  obtain ⟨C4, hC4_pos, hC4⟩ := Kzonal_L4_bound
  have hCauchy : CauchySeq (fun n => KzonalCLM (fseq n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * C4 / ε)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm, ← map_sub]
    have hnorm : ‖KzonalCLM (fseq m - fseq n)‖ ≤
        C4 * (∫ t : I, |(fseq m - fseq n) t| ^ 4 ∂μI) ^ ((1 : ℝ) / 4) := by
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro t; exact hC4 (fseq m - fseq n) t
    have hL4_diff : (∫ t : I, |(fseq m - fseq n) t| ^ 4 ∂μI) ^ ((1 : ℝ) / 4) =
        ‖ContinuousMap.toLp 4 μI ℝ (fseq m) - ContinuousMap.toLp 4 μI ℝ (fseq n)‖ := by
      have h1 := hL4_eq_norm (fseq m) (fseq n) (hmemC (fseq n))
      have hto : (hmemC (fseq n)).toLp (fseq n) = ContinuousMap.toLp 4 μI ℝ (fseq n) := by
        apply Lp.ext
        filter_upwards [(hmemC (fseq n)).coeFn_toLp,
          ContinuousMap.coeFn_toLp (p := 4) (μ := μI) (𝕜 := ℝ) (fseq n)] with t h1 h2
        rw [h1, h2]
      rw [hto] at h1
      exact h1
    rw [hL4_diff] at hnorm
    have htri : ‖ContinuousMap.toLp 4 μI ℝ (fseq m) - ContinuousMap.toLp 4 μI ℝ (fseq n)‖ <
        1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by
      calc ‖ContinuousMap.toLp 4 μI ℝ (fseq m) - ContinuousMap.toLp 4 μI ℝ (fseq n)‖
          = ‖(ContinuousMap.toLp 4 μI ℝ (fseq m) - hhI_memLp4.toLp hI) -
              (ContinuousMap.toLp 4 μI ℝ (fseq n) - hhI_memLp4.toLp hI)‖ := by congr 1; abel
        _ ≤ ‖ContinuousMap.toLp 4 μI ℝ (fseq m) - hhI_memLp4.toLp hI‖ +
            ‖ContinuousMap.toLp 4 μI ℝ (fseq n) - hhI_memLp4.toLp hI‖ := norm_sub_le _ _
        _ < 1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1) := add_lt_add (hfseq_lt m) (hfseq_lt n)
    have hmn_lt : 1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1) < ε / C4 := by
      have hm1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by have : (N : ℝ) ≤ m := Nat.cast_le.mpr hm; linarith)
      have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith)
      have hN_lt : 2 / ((N : ℝ) + 1) < ε / C4 := by
        rw [div_lt_div_iff₀ (by positivity) hC4_pos]
        have := (div_lt_iff₀ hε).mp hN; nlinarith
      have hsum2 : (1 : ℝ) / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) = 2 / ((N : ℝ) + 1) := by ring
      linarith
    calc ‖KzonalCLM (fseq m - fseq n)‖
        ≤ C4 * ‖ContinuousMap.toLp 4 μI ℝ (fseq m) - ContinuousMap.toLp 4 μI ℝ (fseq n)‖ := hnorm
      _ < C4 * (ε / C4) := mul_lt_mul_of_pos_left (htri.trans hmn_lt) hC4_pos
      _ = ε := mul_div_cancel₀ ε hC4_pos.ne'
  obtain ⟨W, hW_lim⟩ := cauchySeq_tendsto_of_complete hCauchy
  -- Mode identity: ∀ l, cf W l = cf hI l / (l + 1)
  have hcf_W : ∀ l : ℕ, cf W l = cf hI l / ((l : ℝ) + 1) := by
    intro l
    have h1 : Tendsto (fun n => cf (KzonalCLM (fseq n)) l) atTop (𝓝 (cf W l)) :=
      ((cfCLM l).continuous.tendsto W).comp hW_lim
    have h2 : Tendsto (fun n => cf (fseq n) l / ((l : ℝ) + 1)) atTop (𝓝 (cf hI l / ((l : ℝ) + 1))) := by
      refine Tendsto.div_const ?_ _
      rw [Metric.tendsto_atTop]
      intro ε hε
      let M_U : ℝ := ‖UCont l‖ + 1
      obtain ⟨N, hN⟩ := exists_nat_gt (M_U / ε)
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have hsub : cf (fseq n) l - cf hI l = ∫ t : I, (fseq n t - hI t) * UFun l t ∂μI := by
        unfold cf
        have hf_int : Integrable (fun t : I => fseq n t * UFun l t) μI :=
          ((fseq n).continuous.mul (UCont l).continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hh_int : Integrable (fun t : I => hI t * UFun l t) μI := by
          refine Integrable.mono' (integrable_const (240 * ‖UCont l‖))
            (hhI_meas.aestronglyMeasurable.mul (UCont l).continuous.aestronglyMeasurable) (ae_of_all _ fun t => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hhI_bd t).1]
          exact mul_le_mul (hhI_bd t).2 (ContinuousMap.norm_coe_le_norm (UCont l) t) (abs_nonneg _) (by norm_num)
        rw [← integral_sub hf_int hh_int]; congr 1; ext t; ring
      rw [hsub]
      have hL1 : ∫ t : I, |(fseq n t - hI t) * UFun l t| ∂μI ≤
          M_U * (∫ t : I, |fseq n t - hI t| ^ (4 : ℕ) ∂μI) ^ ((1 : ℝ) / 4) := by
        have h1 : ∫ t : I, |(fseq n t - hI t) * UFun l t| ∂μI ≤ M_U * ∫ t : I, |fseq n t - hI t| ∂μI := by
          rw [← integral_const_mul]
          have hint_abs : Integrable (fun t : I => |fseq n t - hI t|) μI :=
            (integrable_const (‖fseq n‖ + 240)).mono'
              ((fseq n).continuous.aestronglyMeasurable.sub hhI_meas.aestronglyMeasurable).norm
              (ae_of_all _ fun t => by
                rw [Real.norm_eq_abs, abs_abs]
                have := ContinuousMap.norm_coe_le_norm (fseq n) t
                rw [Real.norm_eq_abs] at this
                calc |fseq n t - hI t| ≤ |fseq n t| + |hI t| := abs_sub _ _
                  _ ≤ ‖fseq n‖ + 240 := add_le_add this (by rw [abs_of_nonneg (hhI_bd t).1]; exact (hhI_bd t).2))
          have hint_prod : Integrable (fun t : I => |(fseq n t - hI t) * UFun l t|) μI :=
            (hint_abs.const_mul M_U).mono'
              (((fseq n).continuous.aestronglyMeasurable.sub hhI_meas.aestronglyMeasurable).mul
                (UCont l).continuous.aestronglyMeasurable).norm
              (ae_of_all _ fun t => by
                rw [Real.norm_eq_abs, abs_abs, abs_mul, mul_comm]
                have hU : |UFun l t| ≤ ‖UCont l‖ := by
                  change |(UCont l) t| ≤ ‖UCont l‖
                  simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (UCont l) t
                exact mul_le_mul_of_nonneg_right (by dsimp only [M_U]; linarith) (abs_nonneg _))
          refine integral_mono hint_prod (hint_abs.const_mul M_U) fun t => by
            rw [abs_mul, mul_comm]
            have hU : |UFun l t| ≤ ‖UCont l‖ := by
              change |(UCont l) t| ≤ ‖UCont l‖
              simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (UCont l) t
            exact mul_le_mul_of_nonneg_right (by dsimp only [M_U]; linarith) (abs_nonneg _)
        -- L^1 ≤ L^4 on probability space (I, μI)
        have h14 : ∫ t : I, |fseq n t - hI t| ∂μI ≤ (∫ t : I, |fseq n t - hI t| ^ (4 : ℕ) ∂μI) ^ ((1 : ℝ) / 4) := by
          have hpq : Real.HolderConjugate ((4 : ℝ) / 3) 4 := by constructor <;> norm_num
          have hm_abs : Measurable (fun t : I => ENNReal.ofReal |fseq n t - hI t|) :=
            ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp ((fseq n).continuous.measurable.sub hhI_meas))
          have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μI hpq
            (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable hm_abs.aemeasurable
          simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, μI_univ] at hhold
          have hrew4 : ∀ t : I, (ENNReal.ofReal |fseq n t - hI t|) ^ (4 : ℝ) =
              ENNReal.ofReal (|fseq n t - hI t| ^ (4 : ℕ)) := fun t => by
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (abs_nonneg _)]
          have h4_eq : ∫⁻ t : I, (ENNReal.ofReal |fseq n t - hI t|) ^ (4 : ℝ) ∂μI =
              ∫⁻ t : I, ENNReal.ofReal (|fseq n t - hI t| ^ (4 : ℕ)) ∂μI := lintegral_congr hrew4
          rw [h4_eq] at hhold
          have hint1 : Integrable (fun t : I => |fseq n t - hI t|) μI :=
            (integrable_const (‖fseq n‖ + 240)).mono'
              ((fseq n).continuous.aestronglyMeasurable.sub hhI_meas.aestronglyMeasurable).norm
              (ae_of_all _ fun t => by
                rw [Real.norm_eq_abs, abs_abs]
                have := ContinuousMap.norm_coe_le_norm (fseq n) t; rw [Real.norm_eq_abs] at this
                calc |fseq n t - hI t| ≤ |fseq n t| + |hI t| := abs_sub _ _
                  _ ≤ ‖fseq n‖ + 240 := add_le_add this (by rw [abs_of_nonneg (hhI_bd t).1]; exact (hhI_bd t).2))
          have hint4 : Integrable (fun t : I => |fseq n t - hI t| ^ (4 : ℕ)) μI :=
            hint4_of ((hmemC (fseq n)).sub hhI_memLp4)
          rw [← ofReal_integral_eq_lintegral_ofReal hint1 (ae_of_all _ fun _ => abs_nonneg _),
              ← ofReal_integral_eq_lintegral_ofReal hint4 (ae_of_all _ fun _ => by positivity),
              ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num)] at hhold
          exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hhold
        exact h1.trans (mul_le_mul_of_nonneg_left h14 (by positivity))
      rw [hL4_eq_norm (fseq n) hI hhI_memLp4] at hL1
      have hbd : |∫ t : I, (fseq n t - hI t) * UFun l t ∂μI| ≤
          M_U * ‖ContinuousMap.toLp 4 μI ℝ (fseq n) - hhI_memLp4.toLp hI‖ :=
        (abs_integral_le_integral_abs).trans hL1
      have hlt : M_U * (1 / ((n : ℝ) + 1)) < ε := by
        rw [mul_one_div, div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hε).mp hN
        have hnm : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
        nlinarith
      exact hbd.trans_lt ((mul_lt_mul_of_pos_left (hfseq_lt n) (by positivity)).trans hlt)
    have hmode : (fun n => cf (KzonalCLM (fseq n)) l) = fun n => cf (fseq n) l / ((l : ℝ) + 1) :=
      funext fun n => cf_Kzonal (fseq n) l
    rw [hmode] at h1
    exact tendsto_nhds_unique h1 h2
  -- Sphere potential identity: ∀ s0 ∈ S^3, ∫ s, hI(clampI (s 3)) / (2 π^2 ‖s0 - s‖^2) ∂μS3 = W(clampI (s0 3))
  have hsphere_W : ∀ s0 : Y4, s0 ∈ Metric.sphere (0 : Y4) 1 →
      ∫ s : Y4, hI (clampI (s 3)) / (2 * Real.pi ^ 2 * ‖s0 - s‖ ^ 2) ∂μS3 = W (clampI (s0 3)) := by
    intro s0 hs0
    have h1 : Tendsto (fun n => KzonalCLM (fseq n) (clampI (s0 3))) atTop (𝓝 (W (clampI (s0 3)))) :=
      ((ContinuousMap.evalCLM ℝ (clampI (s0 3))).continuous.tendsto W).comp hW_lim
    have h2 : Tendsto (fun n => ∫ s : Y4, (fseq n) (clampI (s 3)) / (2 * Real.pi ^ 2 * ‖s0 - s‖ ^ 2) ∂μS3)
        atTop (𝓝 (∫ s : Y4, hI (clampI (s 3)) / (2 * Real.pi ^ 2 * ‖s0 - s‖ ^ 2) ∂μS3)) := by
      let C_s : ℝ := (48 * Real.pi ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 4) * (2 * Real.pi ^ 2) ^ ((1 : ℝ) / 4)
      have hCs_pos : 0 < C_s := by positivity
      -- Integrability helper for any bounded measurable F : I → ℝ
      have hint_sph : ∀ (F : I → ℝ) (hFm : Measurable F) (hF4 : MemLp F 4 μI),
          Integrable (fun s : Y4 => F (clampI (s 3)) / (2 * Real.pi ^ 2 * ‖s0 - s‖ ^ 2)) μS3 ∧
          ∫⁻ s : Y4, ‖F (clampI (s 3)) / (2 * Real.pi ^ 2 * ‖s0 - s‖ ^ 2)‖ₑ ∂μS3 ≤
            ENNReal.ofReal C_s * (∫⁻ t : I, ENNReal.ofReal (|F t| ^ (4 : ℕ)) ∂μI) ^ ((1 : ℝ) / 4) := by
        intro F hFm hF4
        have hm_s : Measurable (fun s : Y4 => F (clampI (s 3)) / (2 * Real.pi ^ 2 * ‖s0 - s‖ ^ 2)) :=
          (hFm.comp (continuous_clampI.measurable.comp (EuclideanSpace.proj (3 : Fin 4)).continuous.measurable)).div
            (measurable_const.mul ((continuous_const.sub continuous_id).norm.pow 2).measurable)
        have hle : ∫⁻ s : Y4, ‖F (clampI (s 3)) / (2 * Real.pi ^ 2 * ‖s0 - s‖ ^ 2)‖ₑ ∂μS3 ≤
            ENNReal.ofReal C_s * (∫⁻ t : I, ENNReal.ofReal (|F t| ^ (4 : ℕ)) ∂μI) ^ ((1 : ℝ) / 4) := by
          have hrew : (fun s : Y4 => ‖F (clampI (s 3)) / (2 * Real.pi ^ 2 * ‖s0 - s‖ ^ 2)‖ₑ) =
              fun s => ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * ‖s0 - s‖ ^ 2)) * ENNReal.ofReal |F (clampI (s 3))| := by
            funext s
            rw [Real.eNorm_eq_ofReal_abs, abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi ^ 2 * ‖s0 - s‖ ^ 2),
                ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
          rw [hrew]
          have hpq : Real.HolderConjugate ((4 : ℝ) / 3) 4 := by constructor <;> norm_num
          have hmK : Measurable (fun s : Y4 => ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * ‖s0 - s‖ ^ 2))) :=
            ENNReal.measurable_ofReal.comp (measurable_const.div (measurable_const.mul
              ((continuous_const.sub continuous_id).norm.pow 2).measurable))
          have hmF : Measurable (fun s : Y4 => ENNReal.ofReal |F (clampI (s 3))|) :=
            ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
              (hFm.comp (continuous_clampI.measurable.comp (EuclideanSpace.proj (3 : Fin 4)).continuous.measurable)))
          have hhold : ∫⁻ s : Y4, ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * ‖s0 - s‖ ^ 2)) *
                ENNReal.ofReal |F (clampI (s 3))| ∂μS3 ≤
              (∫⁻ s : Y4, ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * ‖s0 - s‖ ^ 2)) ^ ((4 : ℝ) / 3) ∂μS3) ^ ((3 : ℝ) / 4) *
                (∫⁻ s : Y4, ENNReal.ofReal |F (clampI (s 3))| ^ (4 : ℝ) ∂μS3) ^ ((1 : ℝ) / 4) := by
            have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μS3 hpq hmK.aemeasurable hmF.aemeasurable
            simpa [Pi.mul_apply, show (1 : ℝ) / ((4 : ℝ) / 3) = (3 : ℝ) / 4 by norm_num] using h1
          have hF_sph : ∫⁻ s : Y4, (ENNReal.ofReal |F (clampI (s 3))|) ^ (4 : ℝ) ∂μS3 =
              ENNReal.ofReal (2 * Real.pi ^ 2) * ∫⁻ t : I, ENNReal.ofReal (|F t| ^ (4 : ℕ)) ∂μI := by
            have hrew4 : ∀ s : Y4, (ENNReal.ofReal |F (clampI (s 3))|) ^ (4 : ℝ) =
                ENNReal.ofReal (|F (clampI (s 3))| ^ (4 : ℕ)) := fun s => by
              rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (abs_nonneg _)]
            simp_rw [hrew4]
            exact lintegral_μS3_clampI (ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp hFm).pow_const 4))
          rw [hF_sph] at hhold
          have hK_bd := lintegral_sphere_kernel_rpow_43 hs0
          calc _ ≤ (ENNReal.ofReal (48 * Real.pi ^ ((1 : ℝ) / 3))) ^ ((3 : ℝ) / 4) *
                  (ENNReal.ofReal (2 * Real.pi ^ 2) * ∫⁻ t : I, ENNReal.ofReal (|F t| ^ (4 : ℕ)) ∂μI) ^ ((1 : ℝ) / 4) :=
                hhold.trans (mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hK_bd (by norm_num)) zero_le)
            _ = ENNReal.ofReal C_s * (∫⁻ t : I, ENNReal.ofReal (|F t| ^ (4 : ℕ)) ∂μI) ^ ((1 : ℝ) / 4) := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc,
                    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
                    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
                    ← ENNReal.ofReal_mul (by positivity)]
        refine ⟨⟨hm_s.aestronglyMeasurable, lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)⟩, hle⟩
        have hint4 : Integrable (fun t : I => |F t| ^ (4 : ℕ)) μI := hint4_of hF4
        rw [← ofReal_integral_eq_lintegral_ofReal hint4 (ae_of_all _ fun _ => by positivity)]
        exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (C_s / ε)
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have hfn_int := (hint_sph (fseq n) (fseq n).continuous.measurable (hmemC (fseq n))).1
      have hhI_int := (hint_sph hI hhI_meas hhI_memLp4).1
      rw [← integral_sub hfn_int hhI_int]
      have hsub_eq : (fun s : Y4 => (fseq n) (clampI (s 3)) / (2 * Real.pi ^ 2 * ‖s0 - s‖ ^ 2) -
            hI (clampI (s 3)) / (2 * Real.pi ^ 2 * ‖s0 - s‖ ^ 2)) =
          fun s => ((fun t => fseq n t - hI t) (clampI (s 3))) / (2 * Real.pi ^ 2 * ‖s0 - s‖ ^ 2) := by
        funext s; ring
      rw [hsub_eq]
      have hdiff_int := hint_sph (fun t => fseq n t - hI t) ((fseq n).continuous.measurable.sub hhI_meas)
        ((hmemC (fseq n)).sub hhI_memLp4)
      have habs_le : ENNReal.ofReal |∫ s : Y4, (fseq n (clampI (s 3)) - hI (clampI (s 3))) / (2 * Real.pi ^ 2 * ‖s0 - s‖ ^ 2) ∂μS3| ≤
          ENNReal.ofReal (C_s * ‖ContinuousMap.toLp 4 μI ℝ (fseq n) - hhI_memLp4.toLp hI‖) := by
        calc ENNReal.ofReal |∫ s : Y4, (fseq n (clampI (s 3)) - hI (clampI (s 3))) / (2 * Real.pi ^ 2 * ‖s0 - s‖ ^ 2) ∂μS3|
            ≤ ENNReal.ofReal (∫ s : Y4, |(fseq n (clampI (s 3)) - hI (clampI (s 3))) / (2 * Real.pi ^ 2 * ‖s0 - s‖ ^ 2)| ∂μS3) :=
              ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs
          _ = ∫⁻ s : Y4, ‖(fseq n (clampI (s 3)) - hI (clampI (s 3))) / (2 * Real.pi ^ 2 * ‖s0 - s‖ ^ 2)‖ₑ ∂μS3 := by
              rw [ofReal_integral_eq_lintegral_ofReal hdiff_int.1.abs (ae_of_all _ fun _ => abs_nonneg _)]
              exact lintegral_congr fun s => (Real.eNorm_eq_ofReal_abs _).symm
          _ ≤ ENNReal.ofReal C_s * (∫⁻ t : I, ENNReal.ofReal (|fseq n t - hI t| ^ (4 : ℕ)) ∂μI) ^ ((1 : ℝ) / 4) := hdiff_int.2
          _ = ENNReal.ofReal (C_s * ‖ContinuousMap.toLp 4 μI ℝ (fseq n) - hhI_memLp4.toLp hI‖) := by
              have hint4 : Integrable (fun t : I => |fseq n t - hI t| ^ (4 : ℕ)) μI :=
                hint4_of ((hmemC (fseq n)).sub hhI_memLp4)
              rw [← ofReal_integral_eq_lintegral_ofReal hint4 (ae_of_all _ fun _ => by positivity),
                  ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num),
                  hL4_eq_norm (fseq n) hI hhI_memLp4, ← ENNReal.ofReal_mul hCs_pos.le]
      have hreal_le := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCs_pos.le (norm_nonneg _))).mp habs_le
      have hlt : C_s * (1 / ((n : ℝ) + 1)) < ε := by
        rw [mul_one_div, div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hε).mp hN
        have hnm : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
        nlinarith
      exact hreal_le.trans_lt ((mul_lt_mul_of_pos_left (hfseq_lt n) hCs_pos).trans hlt)
    have heq_seq : (fun n => ∫ s : Y4, (fseq n) (clampI (s 3)) / (2 * Real.pi ^ 2 * ‖s0 - s‖ ^ 2) ∂μS3) =
        fun n => KzonalCLM (fseq n) (clampI (s0 3)) :=
      funext fun n => sphere_zonal_eq_Kzonal (fseq n) hs0
    rw [heq_seq] at h2
    exact tendsto_nhds_unique h2 h1
  -- Connect potentialFun u x = vfFun x * W (tpFun x) for EVERY x : X3!
  have hpot_W : ∀ x : X3, potentialFun u x = vfFun x * W (tpFun x) := by
    intro x
    have hcongr : (fun y : X3 => KFun (x - y) * |u y| ^ ((3 : ℝ) / 2)) =ᵐ[volume]
        fun y => (vFun y ^ 2 * hI (clampI ((SFun y) 3)) / 5) / (2 * Real.pi ^ 2 * ‖x - y‖ ^ 2) := by
      have hne0 : ∀ᵐ y ∂volume, y ≠ (0 : X3) := by rw [ae_iff]; simp
      filter_upwards [hg_ae, hne0] with y hy hny
      rw [KFun_eq, hy, abs_of_nonneg (hg_nn ‖y‖)]
      have hv_pos : 0 < vFun y := vFun_pos y
      have hv_lt1 : vFun y < 1 := by
        unfold vFun; rw [div_lt_one (by positivity)]
        have : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hny); linarith
      have hS3 : (clampI ((SFun y) 3)).val = 2 * vFun y - 1 := by
        have : (SFun y) 3 = 2 * vFun y - 1 := rfl
        rw [this]; exact clampI_of_mem ⟨by linarith, by linarith⟩
      have hmem : -1 < (clampI ((SFun y) 3)).val ∧ (clampI ((SFun y) 3)).val < 1 := by
        rw [hS3]; exact ⟨by linarith, by linarith⟩
      have hvI_y : vI (clampI ((SFun y) 3)) = vFun y := by unfold vI; rw [hS3]; ring
      have hr_y : rOfI (clampI ((SFun y) 3)) = ‖y‖ := by
        dsimp only [rOfI]; rw [hvI_y]
        have hfrac : (1 - vFun y) / vFun y = ‖y‖ ^ 2 / 100 := by
          unfold vFun; field_simp [(by positivity : 1 + ‖y‖ ^ 2 / 100 ≠ 0)]; ring
        rw [hfrac, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg y),
            show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        ring
      have hhI_y : hI (clampI ((SFun y) 3)) = 5 * (vFun y) ^ (-(2 : ℝ)) * (g ‖y‖) ^ ((3 : ℝ) / 2) := by
        dsimp only [hI]; rw [if_pos hmem, hvI_y, hr_y]
      rw [hhI_y]
      have hv2_cancel : vFun y ^ 2 * (5 * (vFun y) ^ (-(2 : ℝ)) * (g ‖y‖) ^ ((3 : ℝ) / 2)) / 5 =
          (g ‖y‖) ^ ((3 : ℝ) / 2) := by
        rw [Real.rpow_neg hv_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp [hv_pos.ne']
      rw [hv2_cancel]; ring
    unfold potentialFun
    have hm_fS : Measurable (fun s : Y4 => hI (clampI (s 3))) :=
      hhI_meas.comp (continuous_clampI.measurable.comp (EuclideanSpace.proj (3 : Fin 4)).continuous.measurable)
    rw [integral_congr_ae hcongr, V2F3_potential_eq hm_fS x,
        hsphere_W (SFun x) (SFun_mem_sphere x), vfFun_eq_vFun, tpFun_eq_clampI]
  -- Show ns W =ᵐ[μI] hI via SharedPhysicalBandLift + V2F3 pushforward!
  have hns_ae_I : (fun t : I => ns W t) =ᵐ[μI] hI := by
    have hns_ae_X3 : ∀ᵐ x ∂volume, ns W (clampI ((SFun x) 3)) = hI (clampI ((SFun x) 3)) := by
      have hne0 : ∀ᵐ x ∂volume, x ≠ (0 : X3) := by rw [ae_iff]; simp
      filter_upwards [hg_ae, hu_pos_ae, hu.2.2.1, hne0] with x hx hup hEL hnx
      have hv_pos : 0 < vFun x := vFun_pos x
      have hv_lt1 : vFun x < 1 := by
        unfold vFun; rw [div_lt_one (by positivity)]
        have : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hnx); linarith
      have hS3 : (clampI ((SFun x) 3)).val = 2 * vFun x - 1 := by
        have : (SFun x) 3 = 2 * vFun x - 1 := rfl
        rw [this]; exact clampI_of_mem ⟨by linarith, by linarith⟩
      have hmem : -1 < (clampI ((SFun x) 3)).val ∧ (clampI ((SFun x) 3)).val < 1 := by
        rw [hS3]; exact ⟨by linarith, by linarith⟩
      have hvI_x : vI (clampI ((SFun x) 3)) = vFun x := by unfold vI; rw [hS3]; ring
      have hr_x : rOfI (clampI ((SFun x) 3)) = ‖x‖ := by
        dsimp only [rOfI]; rw [hvI_x]
        have hfrac : (1 - vFun x) / vFun x = ‖x‖ ^ 2 / 100 := by
          unfold vFun; field_simp [(by positivity : 1 + ‖x‖ ^ 2 / 100 ≠ 0)]; ring
        rw [hfrac, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg x),
            show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        ring
      have hgx_pos : 0 < g ‖x‖ := hx ▸ hup
      let y : ℝ := (g ‖x‖) ^ ((1 : ℝ) / 2) / vFun x
      have hGy : y + (vFun x) ^ 4 * y ^ 5 = W (clampI ((SFun x) 3)) := by
        have hVeq : potentialFun u x = vFun x * W (clampI ((SFun x) 3)) := by
          rw [hpot_W x, vfFun_eq_vFun, tpFun_eq_clampI]
        have hELg : (g ‖x‖) ^ ((1 : ℝ) / 2) + (g ‖x‖) ^ ((5 : ℝ) / 2) = potentialFun u x := by
          rw [hx] at hEL
          have hrt : 0 < (g ‖x‖) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hgx_pos _
          have h1 : ((g ‖x‖) ^ ((1 : ℝ) / 2) + (g ‖x‖) ^ ((5 : ℝ) / 2)) * (g ‖x‖) ^ ((1 : ℝ) / 2) =
              g ‖x‖ + (g ‖x‖) ^ ((4 : ℝ) - 1) := by
            rw [add_mul, ← Real.rpow_add hgx_pos, ← Real.rpow_add hgx_pos]
            congr 1
            · rw [show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.rpow_one]
            · congr 1; norm_num
          have h2 : potentialFun u x * (g ‖x‖) ^ (((3 : ℝ) / 2) - 1) =
              potentialFun u x * (g ‖x‖) ^ ((1 : ℝ) / 2) := by congr 2; norm_num
          rw [h2] at hEL
          exact mul_right_cancel₀ hrt.ne' (h1.trans hEL)
        have hmul : vFun x * (y + (vFun x) ^ 4 * y ^ 5) = vFun x * W (clampI ((SFun x) 3)) := by
          rw [← hVeq, ← hELg]; dsimp only [y]
          have hpow5 : ((g ‖x‖) ^ ((1 : ℝ) / 2)) ^ 5 = (g ‖x‖) ^ ((5 : ℝ) / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hgx_pos.le]; congr 1; norm_num
          rw [div_pow, hpow5]; field_simp [hv_pos.ne']
        exact mul_left_cancel₀ hv_pos.ne' hmul
      have hz_bd : |vFun x * (y + (vFun x) ^ 4 * y ^ 5)| ≤ 3 := by
        rw [hGy, ← vfFun_eq_vFun, ← tpFun_eq_clampI, ← hpot_W x, abs_of_nonneg (hband x).1]
        exact (hband x).2.1
      have h1mv_bd : |(1 - vFun x) * (y + (vFun x) ^ 4 * y ^ 5)| ≤ 12 / 25 := by
        rw [hGy]
        have h1mv : 1 - vFun x = (‖x‖ ^ 2 / 100) * vFun x := by
          unfold vFun; field_simp [(by positivity : 1 + ‖x‖ ^ 2 / 100 ≠ 0)]; ring
        rw [h1mv, mul_assoc, ← vfFun_eq_vFun, ← tpFun_eq_clampI, ← hpot_W x,
            abs_of_nonneg (mul_nonneg (by positivity) (hband x).1)]
        have h48 := (hband x).2.2
        linarith
      have hlift := physical_band_lift (vFun x) y hv_pos.le hv_lt1.le hz_bd h1mv_bd
      have hns_eq : ns W (clampI ((SFun x) 3)) = 5 * vFun x * y ^ 3 := by
        unfold ns src bFun wFun phi
        rw [hvI_x, ← hGy]
        exact hlift
      rw [hns_eq]
      dsimp only [hI]; rw [if_pos hmem, hvI_x, hr_x]
      dsimp only [y]
      have hpow3 : ((g ‖x‖) ^ ((1 : ℝ) / 2)) ^ 3 = (g ‖x‖) ^ ((3 : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hgx_pos.le]; congr 1; norm_num
      rw [div_pow, hpow3, Real.rpow_neg hv_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [hv_pos.ne']
    -- Push nullity from X3 → S^3 → (I, μI)
    have hdiff_zero : ∫⁻ t : I, ENNReal.ofReal |ns W t - hI t| ∂μI = 0 := by
      have hm_diff : Measurable (fun t : I => ENNReal.ofReal |ns W t - hI t|) :=
        ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp ((nsC W).continuous.measurable.sub hhI_meas))
      have hS3_zero : ∫⁻ s : Y4, ENNReal.ofReal |ns W (clampI (s 3)) - hI (clampI (s 3))| ∂μS3 = 0 := by
        have hm_dS : Measurable (fun s : Y4 => ENNReal.ofReal |ns W (clampI (s 3)) - hI (clampI (s 3))|) :=
          hm_diff.comp (continuous_clampI.measurable.comp (EuclideanSpace.proj (3 : Fin 4)).continuous.measurable)
        have hm_dSX : Measurable (fun x : X3 => ENNReal.ofReal |ns W (clampI ((SFun x) 3)) - hI (clampI ((SFun x) 3))|) :=
          hm_dS.comp continuous_SFun.measurable
        have hm_dens : Measurable (fun x : X3 => ENNReal.ofReal (vFun x ^ 3 / 125)) :=
          ENNReal.measurable_ofReal.comp ((continuous_vFun.pow 3).div_const 125).measurable
        rw [← map_SFun_eq_μS3, lintegral_map hm_dS continuous_SFun.measurable,
            lintegral_withDensity_eq_lintegral_mul _ hm_dens hm_dSX]
        have hae0 : (fun x : X3 => ENNReal.ofReal (vFun x ^ 3 / 125) *
              ENNReal.ofReal |ns W (clampI ((SFun x) 3)) - hI (clampI ((SFun x) 3))|) =ᵐ[volume] 0 := by
          filter_upwards [hns_ae_X3] with x hx; simp [hx]
        dsimp only [Pi.mul_apply]
        rw [lintegral_congr_ae hae0]; simp
      rw [lintegral_μS3_clampI hm_diff] at hS3_zero
      exact (mul_eq_zero.mp hS3_zero).resolve_left (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hae0 := (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      ((nsC W).continuous.measurable.sub hhI_meas)))).mp hdiff_zero
    filter_upwards [hae0] with t ht
    have h0 : |ns W t - hI t| = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp ht) (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp h0)
  -- Mode identity with ns W: ∀ l, cf W l = cf (ns W) l / (l + 1)
  have hcf_ns : ∀ l : ℕ, cf W l = cf (ns W) l / ((l : ℝ) + 1) := by
    intro l
    rw [hcf_W l]
    congr 1; unfold cf
    refine integral_congr_ae ?_
    filter_upwards [hns_ae_I] with t ht; rw [ht]
  -- Set c i := cf W i; verify graph 5 c W, residual 5 c = 0, and embedFun u (field 5 c)!
  let c : Fin 5 → ℝ := fun i => cf W i
  have hgraph : graph 5 c W := by
    refine ⟨fun i => rfl, fun j _ => ?_⟩
    rw [hcf_ns j]
    have hjpos : ((j : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hjpos]
  have hfield_eq : field 5 c = W := field_eq_of_graph hgraph
  refine ⟨c, ?_, ?_⟩
  · funext i
    unfold residual
    rw [hfield_eq, ← hcf_ns i.val]
    simp only [Pi.zero_apply, c]; ring
  · rw [hfield_eq]
    exact ae_of_all _ hpot_W

end GroundState

end

end TfcRoute251
