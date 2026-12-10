import Mathlib
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.Gap2DCusp

/-!
# The gap inequality on the fundamental domain: the bottom region

Lemma 5.4 of `soft_route/gap_and_operator.md` (bottom region), in the form

  `∫_{F1} |f|^2 / y^2 ≤ (21/50) ∫_{-1/2}^{1/2} |f(x,1)|^2 dx + (63/1000) ∫_{F1} |∂_y f|^2`

(`gap2d_bottom`), together with the Cauchy-Schwarz bound used in Step 3 of Theorem 5.5,

  `|∫_{F1} f / y^2|^2 ≤ (21/100) ∫_{F1} |f|^2 / y^2`  (`gap2d_cs_F1`).

The constants are cruder than in the document (`1/3, 1/20, 1/6` there): we only use that
`F1` lies in the rectangle `[-1/2, 1/2] × [17/20, 1]`, where `1 / y^2 ≤ 7/5` and `1 - y ≤ 3/20`.
These constants still leave a positive margin in Theorem 5.5.
-/

open MeasureTheory Set Filter Topology

namespace DISoft

/-! ## Geometry of the bottom piece -/

theorem gapF1_lower {p : ℝ × ℝ} (hp : p ∈ gapF1) : 17 / 20 ≤ p.2 :=
  gapF_lower (gapF1_sub_F hp)

/-- The vertical slice of `F1` above `x`. -/
theorem gapF1_slice_sub (x : ℝ) : {y | (x, y) ∈ gapF1} ⊆ Icc (17 / 20 : ℝ) 1 := fun y hy =>
  ⟨gapF1_lower hy, le_of_lt hy.2.2.2⟩

theorem gapF1_slice_up {x y t : ℝ} (hy : (x, y) ∈ gapF1) (ht : t ∈ Ioo y 1) : (x, t) ∈ gapF1 := by
  obtain ⟨h1, h2, h3, h4⟩ := hy
  have hyt : y < t := ht.1
  refine ⟨h1, ?_, by linarith, ht.2⟩
  simp only at h2 ⊢
  nlinarith

theorem gapF1_slice_volume (x : ℝ) : volume.real {y | (x, y) ∈ gapF1} ≤ 3 / 20 := by
  have h := measureReal_mono (μ := volume) (gapF1_slice_sub x)
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  rw [Real.volume_real_Icc] at h
  have e : max ((1 : ℝ) - 17 / 20) 0 = 3 / 20 := by norm_num
  linarith

theorem gapF1_volume : volume.real gapF1 ≤ 3 / 20 := by
  have hsub : gapF1 ⊆ Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Icc (17 / 20 : ℝ) 1 := fun p hp =>
    ⟨gap2d_abs_iff.mp hp.1, gapF1_lower hp, le_of_lt hp.2.2.2⟩
  have hvol : volume (Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Icc (17 / 20 : ℝ) 1) = ENNReal.ofReal (3 / 20) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have h := measureReal_mono (μ := volume) hsub (by rw [hvol]; exact ENNReal.ofReal_ne_top)
  have h2 : volume.real (Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Icc (17 / 20 : ℝ) 1) = 3 / 20 := by
    rw [measureReal_def, hvol, ENNReal.toReal_ofReal (by norm_num)]
  linarith

/-! ## Slicing over the bottom piece -/

theorem gap2d_sliceF1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : ℝ → ℝ → E}
    (hG : IntegrableOn (fun p : ℝ × ℝ => G p.1 p.2) gapF1) :
    (∫ p in gapF1, G p.1 p.2 =
      ∫ x in Icc (-(1 / 2) : ℝ) (1 / 2), ∫ y in {y | (x, y) ∈ gapF1}, G x y) ∧
    IntegrableOn (fun x => ∫ y in {y | (x, y) ∈ gapF1}, G x y) (Icc (-(1 / 2) : ℝ) (1 / 2)) := by
  obtain ⟨h1, h2, -⟩ := gap2d_slice_x measurableSet_gapF1 hG
  dsimp only at h1 h2
  refine ⟨?_, h2.integrableOn⟩
  rw [h1, setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)]
  have hs : {y | (x, y) ∈ gapF1} = ∅ := by
    ext y
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro hy
    exact hx (gap2d_abs_iff.mp hy.1)
  rw [hs, Measure.restrict_empty, integral_zero_measure]

/-- Integrability of the mass density and of the weighted function on a subset of `F`. -/
theorem gap2d_int_mass {f fx fy : ℝ → ℝ → ℂ} {M : ℝ} (h : GapHyp f fx fy M) {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) (hSF : S ⊆ gapF) :
    IntegrableOn (fun p : ℝ × ℝ => ‖f p.1 p.2‖ ^ 2 / p.2 ^ 2) S ∧
    IntegrableOn (fun p : ℝ × ℝ => f p.1 p.2 / (p.2 : ℂ) ^ 2) S := by
  have hSR : S ⊆ gapR := hSF.trans gapF_sub_R
  have hpos : ∀ p ∈ S, 0 < p.2 := fun p hp => lt_of_lt_of_le (by norm_num) (gapF_lower (hSF hp))
  refine ⟨?_, ?_⟩
  · refine gap2d_int_bdd hS hSR (K := M ^ 2) ?_ ?_
    · exact ((h.cont.mono hSR).norm.pow 2).div (continuous_snd.continuousOn.pow 2)
        (fun p hp => pow_ne_zero 2 (ne_of_gt (hpos p hp)))
    · intro p hp
      have hb := h.bound p (hSF hp)
      have := hpos p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hb 2) (by positivity)
  · refine gap2d_int_bdd hS hSR (K := M) ?_ ?_
    · refine (h.cont.mono hSR).div
        ((Complex.continuous_ofReal.comp continuous_snd).continuousOn.pow 2) (fun p hp => ?_)
      exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ne_of_gt (hpos p hp)))
    · intro p hp
      have hb := h.bound p (hSF hp)
      have := hpos p hp
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos this,
        div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hb (by positivity)

/-! ## Lemma 5.4 on one vertical slice -/

theorem gap2d_bottom_x {f fx fy : ℝ → ℝ → ℂ} {M : ℝ} (h : GapHyp f fx fy M) {x : ℝ}
    (hx : x ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    ∫ y in {y | (x, y) ∈ gapF1}, ‖f x y‖ ^ 2 / y ^ 2 ≤
      (21 / 50) * ‖f x 1‖ ^ 2 + (63 / 1000) * ∫ y in {y | (x, y) ∈ gapF1}, ‖fy x y‖ ^ 2 := by
  set S := {y | (x, y) ∈ gapF1} with hSdef
  have hSm : MeasurableSet S := measurable_prodMk_left measurableSet_gapF1
  have hIcc : Icc (17 / 20 : ℝ) 1 ⊆ Ici (1 / 2) :=
    fun y hy => mem_Ici.mpr (le_trans (by norm_num) hy.1)
  have cfy : ContinuousOn (fun y => fy x y) (Icc (17 / 20 : ℝ) 1) :=
    (gap2d_cont_vslice h.conty hx).mono hIcc
  have cf : ContinuousOn (fun y => f x y) (Icc (17 / 20 : ℝ) 1) :=
    (gap2d_cont_vslice h.cont hx).mono hIcc
  have iJ : IntegrableOn (fun y => ‖fy x y‖ ^ 2) S :=
    ((cfy.norm.pow 2).integrableOn_Icc).mono_set (gapF1_slice_sub x)
  set J := ∫ y in S, ‖fy x y‖ ^ 2 with hJ
  set b := f x 1 with hb
  -- pointwise bound on the slice
  have hpt : ∀ y ∈ S, ‖f x y‖ ^ 2 ≤ 2 * ‖b‖ ^ 2 + (3 / 10) * J := by
    intro y hy
    have hyI := gapF1_slice_sub x hy
    have hy1 : y ≤ 1 := hyI.2
    have hsub : Icc y 1 ⊆ Icc (17 / 20 : ℝ) 1 := Icc_subset_Icc hyI.1 le_rfl
    have hftc : ∫ t in y..1, fy x t = f x 1 - f x y := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => ?_)
        ((cfy.mono hsub).intervalIntegrable_of_Icc hy1)
      rw [uIcc_of_le hy1] at ht
      exact h.dery (x, t) ⟨hx, hIcc (hsub ht)⟩
    have hn1 : ‖∫ t in y..1, fy x t‖ ≤ ∫ t in y..1, ‖fy x t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hy1
    have hcs := gap1d_sq_integral_le hy1 (((cfy.mono hsub).norm).intervalIntegrable_of_Icc hy1)
      (((cfy.mono hsub).norm.pow 2).intervalIntegrable_of_Icc hy1)
    have hJy : ∫ t in y..1, ‖fy x t‖ ^ 2 ≤ J := by
      rw [intervalIntegral.integral_of_le hy1, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_mono_set iJ (Eventually.of_forall fun t => sq_nonneg _) ?_
      exact Eventually.of_forall (fun t (ht : t ∈ Ioo y 1) => gapF1_slice_up hy ht)
    have hJ0 : 0 ≤ ∫ t in y..1, ‖fy x t‖ ^ 2 :=
      intervalIntegral.integral_nonneg hy1 (fun _ _ => sq_nonneg _)
    have hn0 : 0 ≤ ∫ t in y..1, ‖fy x t‖ :=
      intervalIntegral.integral_nonneg hy1 (fun _ _ => norm_nonneg _)
    have hly : 1 - y ≤ 3 / 20 := by linarith [hyI.1]
    have hD : ‖f x 1 - f x y‖ ^ 2 ≤ (3 / 20) * J := by
      rw [← hftc]
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hn1 2
      have h2 : (1 - y) * ∫ t in y..1, ‖fy x t‖ ^ 2 ≤ (3 / 20) * J :=
        mul_le_mul hly hJy hJ0 (by norm_num)
      linarith
    have htri : ‖f x y‖ ≤ ‖b‖ + ‖f x 1 - f x y‖ := by
      have := norm_sub_norm_le (f x 1) (f x y)
      have := norm_sub_le (f x 1) (f x 1 - f x y)
      rw [sub_sub_cancel] at this
      linarith
    have := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖b‖ - ‖f x 1 - f x y‖), norm_nonneg (f x 1 - f x y)]
  -- integrate against 1 / y^2 over the slice
  have hJ0 : 0 ≤ J := setIntegral_nonneg hSm (fun _ _ => sq_nonneg _)
  have hC : ∀ y ∈ S, ‖‖f x y‖ ^ 2 / y ^ 2‖ ≤ (7 / 5) * (2 * ‖b‖ ^ 2 + (3 / 10) * J) := by
    intro y hy
    have hyI := gapF1_slice_sub x hy
    have hy0 : 0 < y ^ 2 := by have : (0 : ℝ) < y := lt_of_lt_of_le (by norm_num) hyI.1; positivity
    have hy2 : 1 ≤ (7 / 5) * y ^ 2 := by nlinarith [hyI.1]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ hy0]
    have := hpt y hy
    nlinarith [sq_nonneg ‖f x y‖]
  have hfin : volume S < ⊤ :=
    lt_of_le_of_lt (measure_mono (gapF1_slice_sub x)) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  have hint := norm_setIntegral_le_of_norm_le_const hfin hC
  have hle := le_trans (Real.le_norm_self _) hint
  have hvol := gapF1_slice_volume x
  have hK : 0 ≤ (7 / 5) * (2 * ‖b‖ ^ 2 + (3 / 10) * J) := by positivity
  have := mul_le_mul_of_nonneg_left hvol hK
  linarith

/-! ## Lemma 5.4 -/

/-- **Lemma 5.4** (bottom region), with the constants `21/50` and `63/1000`. -/
theorem gap2d_bottom {f fx fy : ℝ → ℝ → ℂ} {M : ℝ} (h : GapHyp f fx fy M) :
    ∫ p in gapF1, ‖f p.1 p.2‖ ^ 2 / p.2 ^ 2 ≤
      (21 / 50) * (∫ x in (-(1 / 2) : ℝ)..(1 / 2), ‖f x 1‖ ^ 2) +
        (63 / 1000) * ∫ p in gapF1, ‖fy p.1 p.2‖ ^ 2 := by
  obtain ⟨e1, i1⟩ := gap2d_sliceF1 (G := fun x y => ‖f x y‖ ^ 2 / y ^ 2)
    (gap2d_int_mass h measurableSet_gapF1 gapF1_sub_F).1
  obtain ⟨e2, i2⟩ := gap2d_sliceF1 (G := fun x y => ‖fy x y‖ ^ 2) (h.inty.mono_set gapF1_sub_F)
  have hb : IntegrableOn (fun x => ‖f x 1‖ ^ 2) (Icc (-(1 / 2) : ℝ) (1 / 2)) :=
    ((gap2d_cont_slice h.cont (y := 1) (by norm_num)).norm.pow 2).integrableOn_Icc
  rw [e1, e2, intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
  have hm := setIntegral_mono_on i1 ((hb.const_mul (21 / 50)).add (i2.const_mul (63 / 1000)))
    measurableSet_Icc (fun x hx => gap2d_bottom_x h hx)
  have j := integral_add (hb.const_mul (21 / 50)) (i2.const_mul (63 / 1000))
  simp only [Pi.add_apply] at hm
  rw [j, integral_const_mul, integral_const_mul] at hm
  exact hm

/-! ## Cauchy-Schwarz on the bottom piece (Step 3 of Theorem 5.5) -/

theorem gap2d_cs_F1 {f fx fy : ℝ → ℝ → ℂ} {M : ℝ} (h : GapHyp f fx fy M) :
    ‖∫ p in gapF1, f p.1 p.2 / (p.2 : ℂ) ^ 2‖ ^ 2 ≤
      (21 / 100) * ∫ p in gapF1, ‖f p.1 p.2‖ ^ 2 / p.2 ^ 2 := by
  obtain ⟨iQ, iS⟩ := gap2d_int_mass h measurableSet_gapF1 gapF1_sub_F
  have iw : IntegrableOn (fun p : ℝ × ℝ => (p.2 ^ 2)⁻¹) gapF1 :=
    gap2d_int_invsq_R.mono_set gapF1_sub_R
  have hcast : ∀ p : ℝ × ℝ, f p.1 p.2 / (p.2 : ℂ) ^ 2 = (((p.2 ^ 2)⁻¹ : ℝ) : ℂ) * f p.1 p.2 := by
    intro p; push_cast; ring
  set S := ∫ p in gapF1, f p.1 p.2 / (p.2 : ℂ) ^ 2 with hSdef
  set Q := ∫ p in gapF1, ‖f p.1 p.2‖ ^ 2 / p.2 ^ 2 with hQdef
  have hS : ∫ p in gapF1, (((p.2 ^ 2)⁻¹ : ℝ) : ℂ) * f p.1 p.2 = S :=
    setIntegral_congr_fun measurableSet_gapF1 (fun p _ => (hcast p).symm)
  have hQ : ∫ p in gapF1, (p.2 ^ 2)⁻¹ * ‖f p.1 p.2‖ ^ 2 = Q :=
    setIntegral_congr_fun measurableSet_gapF1 (fun p _ => (div_eq_inv_mul _ _).symm)
  -- the total weight of F1
  have hW : ∫ p in gapF1, (p.2 ^ 2)⁻¹ ≤ 21 / 100 := by
    have hC : ∀ p ∈ gapF1, ‖(p.2 ^ 2)⁻¹‖ ≤ 7 / 5 := by
      intro p hp
      have h1 := gapF1_lower hp
      have hy0 : 0 < p.2 ^ 2 := by have : (0 : ℝ) < p.2 := lt_of_lt_of_le (by norm_num) h1; positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_le_comm₀ hy0 (by norm_num)]
      nlinarith
    have hfin : volume gapF1 < ⊤ := by
      have hv := gapF1_volume
      by_contra hc
      rw [not_lt, top_le_iff] at hc
      rw [measureReal_def, hc] at hv
      have hsub : gapF1 ⊆ Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Icc (17 / 20 : ℝ) 1 := fun p hp =>
        ⟨gap2d_abs_iff.mp hp.1, gapF1_lower hp, le_of_lt hp.2.2.2⟩
      have hm := measure_mono (μ := volume) hsub
      rw [hc, top_le_iff, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
        Real.volume_Icc] at hm
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hm
    have hint := norm_setIntegral_le_of_norm_le_const hfin hC
    have hv := gapF1_volume
    have hle := le_trans (Real.le_norm_self _) hint
    nlinarith
  have hW0 : 0 ≤ ∫ p in gapF1, (p.2 ^ 2)⁻¹ :=
    setIntegral_nonneg measurableSet_gapF1 (fun p _ => by positivity)
  -- expand the square with c = t S, t = 100/21
  set t : ℝ := 100 / 21 with ht
  have hwe := gap2d_wexpand (μ := volume.restrict gapF1) (w := fun p : ℝ × ℝ => (p.2 ^ 2)⁻¹)
    (a := fun p : ℝ × ℝ => f p.1 p.2) ((t : ℂ) * S) iw
    (iS.congr_fun (fun p _ => hcast p) measurableSet_gapF1)
    (iQ.congr_fun (fun p _ => div_eq_inv_mul _ _) measurableSet_gapF1)
  rw [hS, hQ] at hwe
  have h0 : 0 ≤ ∫ p in gapF1, (p.2 ^ 2)⁻¹ * ‖f p.1 p.2 - (t : ℂ) * S‖ ^ 2 :=
    setIntegral_nonneg measurableSet_gapF1 (fun p _ => by positivity)
  have hre : ((starRingEnd ℂ) ((t : ℂ) * S) * S).re = t * ‖S‖ ^ 2 := by
    rw [map_mul, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul, gap2d_conj_mul_self_re]
  have hn : ‖(t : ℂ) * S‖ ^ 2 = t ^ 2 * ‖S‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num), mul_pow]
  rw [hre, hn] at hwe
  have hS0 := sq_nonneg ‖S‖
  have key : t ^ 2 * ‖S‖ ^ 2 * (∫ p in gapF1, (p.2 ^ 2)⁻¹) ≤ t ^ 2 * ‖S‖ ^ 2 * (21 / 100) :=
    mul_le_mul_of_nonneg_left hW (by positivity)
  rw [ht] at key hwe
  nlinarith

end DISoft
