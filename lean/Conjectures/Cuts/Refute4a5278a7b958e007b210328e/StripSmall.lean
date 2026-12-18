import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.LocalEnergy
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.View
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Pressure

open Filter Topology MeasureTheory Set Real
open Complex (I)
noncomputable section
namespace Shift18

set_option maxHeartbeats 500000 in
private theorem strip_slicing {K : ℕ} {y L : ℝ} :
    (volume {z : ℂ | z ∈ D L ∧ ‖F K (y+z)‖ ≤ (K:ℝ)^(-(1:ℝ)/5)}).toReal =
    ∫ v in Icc (-2/L) (2/L),
      (volume {t : ℝ | |t| ≤ 7 ∧ ‖F K ((y+t:ℝ)+I*(v:ℂ))‖ ≤ (K:ℝ)^(-(1:ℝ)/5)}).toReal := by
  let E := {z : ℂ | z ∈ D L ∧ ‖F K (y+z)‖ ≤ (K:ℝ)^(-(1:ℝ)/5)}
  let S := Icc (-2/L) (2/L)
  let E' := Complex.measurableEquivRealProd.symm ⁻¹' E
  have hc : Continuous (fun z : ℂ => ‖F K (y+z)‖) :=
    ((F_cont K).comp (continuous_const.add continuous_id')).norm
  have hm : MeasurableSet E := ((isClosed_le Complex.continuous_re.abs continuous_const).inter
    (isClosed_le Complex.continuous_im.abs continuous_const)).measurableSet.inter
      (isClosed_le hc continuous_const).measurableSet
  have hm' : MeasurableSet E' := Complex.measurableEquivRealProd.symm.measurable hm
  have hfin : (volume.prod volume) E' ≠ ⊤ := by
    have hs : E' ⊆ (Icc (-7:ℝ) 7) ×ˢ S := by
      intro p hp
      have h : |p.1| ≤ 7 ∧ |p.2| ≤ 2 / L := hp.1
      exact ⟨abs_le.mp h.1, by simpa [S, neg_div] using abs_le.mp h.2⟩
    refine ne_top_of_le_ne_top ?_ (measure_mono hs)
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne
  have hI : Integrable (E'.indicator (fun _ => (1:ℝ))) (volume.prod volume) :=
    (integrableOn_const (C := (1:ℝ)) hfin).integrable_indicator hm'
  have hmp : MeasurePreserving (⇑Complex.measurableEquivRealProd.symm) volume volume :=
    Complex.volume_preserving_equiv_real_prod.symm _
  rw [← hmp.measure_preimage hm.nullMeasurableSet, Measure.volume_eq_prod]
  have h := integral_indicator_const (μ := volume.prod volume) (1:ℝ) hm'
  rw [smul_eq_mul, mul_one, Measure.real, integral_prod_symm _ hI] at h
  refine h.symm.trans ?_
  rw [← integral_indicator (show MeasurableSet S from measurableSet_Icc)]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  let E₀ := {t : ℝ | |t| ≤ 7 ∧ ‖F K ((y+t:ℝ) + I*(v:ℂ))‖ ≤ (K:ℝ)^(-(1:ℝ)/5)}
  have hvE (t : ℝ) : (t,v) ∈ E' ↔ v ∈ S ∧ t ∈ E₀ := by
    have he : (y:ℂ) + Complex.measurableEquivRealProd.symm (t,v) = ↑(y + t) + I*v := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    change ((|t| ≤ 7 ∧ |v| ≤ 2/L) ∧
      ‖F K ((y:ℂ) + Complex.measurableEquivRealProd.symm (t,v))‖ ≤ (K:ℝ)^(-(1:ℝ)/5)) ↔ _
    rw [he]
    have hsv : v ∈ S ↔ |v| ≤ 2/L := by simp [S,abs_le,neg_div]
    rw [hsv]
    exact ⟨fun h => ⟨h.1.2,h.1.1,h.2⟩, fun h => ⟨⟨h.2.1,h.1⟩,h.2.2⟩⟩
  by_cases hv : v ∈ S
  · have hm₀ : MeasurableSet E₀ :=
      (isClosed_le continuous_abs continuous_const).measurableSet.inter
        (isClosed_le (Half.amp_cont K y v) continuous_const).measurableSet
    have hh : (fun t : ℝ => E'.indicator (fun _ => (1:ℝ)) (t,v)) =
        E₀.indicator (fun _ => (1:ℝ)) := by
      ext t
      simp [Set.indicator, hvE, hv]
    rw [Set.indicator_of_mem hv]
    change (∫ t : ℝ, E'.indicator (fun _ => (1:ℝ)) (t,v)) = (volume E₀).toReal
    rw [hh, integral_indicator_const (1:ℝ) hm₀, smul_eq_mul,
      mul_one, Measure.real]
  · simp only [Set.indicator_of_notMem hv]
    have hh (t : ℝ) : (t,v) ∉ E' := by simp [hvE, hv]
    simp [Set.indicator_of_notMem (hh _)]

private theorem log_evenbound {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) :
    Real.log (a ^ 5 + u) ≤ 5 * Real.log a + u / (a^5) := by
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (a^5 + u)/(a^5))
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, add_div, div_self (by positivity)] at h
  push_cast at h
  linarith

private theorem strip_tend (C : ℝ) :
    Tendsto (fun K : ℕ => C * (20 * Real.log (Real.log K) + 3) / Real.log K) atTop (𝓝 0) := by
  have h : Tendsto (fun K : ℕ => Real.log K) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h₀ : Tendsto (fun K : ℕ => Real.log (Real.log K) / Real.log K) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h
  have h₁ : Tendsto (fun K : ℕ => 3 / Real.log K) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h
  have ht := ((h₀.const_mul 20).add h₁).const_mul C
  simp only [mul_zero, add_zero] at ht
  exact ht.congr (fun K => by ring)

set_option maxHeartbeats 650000 in
theorem strip_small (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ K : ℕ in atTop, ∀ y L : ℝ, Real.log K ≤ L → L ≤ 3*Real.log K →
      (∫ v in Icc (-2/L) (2/L), pressure K y v) ≤ (Real.log K)^4 →
      (volume {z : ℂ | z ∈ D L ∧ ‖F K (y+z)‖ ≤ (K:ℝ)^(-(1:ℝ)/5)}).toReal ≤ δ/L := by
  obtain ⟨C, hC, hcc⟩ := local_small_full
  have hklog : Tendsto (fun K : ℕ => Real.log K) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 100, hklog.eventually (eventually_ge_atTop 200),
    (strip_tend C).eventually (gt_mem_nhds hd)] with K hK hA hδ
  intro y L hL hL' hp
  rw [strip_slicing]
  let U := Real.log K
  change 200 ≤ U at hA
  have hu : 0 < U := by linarith
  have hl : 0 < L := lt_of_lt_of_le hu hL
  have hpow : 2 ≤ U ^ 5 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 200) hA 5
    exact le_trans (by norm_num : (2:ℝ) ≤ 200^5) h
  let S := Icc (-2/L) (2/L)
  let W (v : ℝ) := C * (5 * Real.log U + pressure K y v / U^5) / U
  have hc : Continuous (pressure K y) := by
    change Continuous (fun v : ℝ => pressure K (y,v).1 (y,v).2)
    exact Continuous.comp (f := fun v : ℝ => (y,v)) (pressure_cont₂ K) (by fun_prop)
  have hpr : IntegrableOn (pressure K y) S := hc.integrableOn_Icc
  have hcc0 : Integrable (fun _ => 5 * Real.log U) (volume.restrict S) :=
    integrableOn_const (s := S) (μ := volume) (C := 5 * Real.log U) measure_Icc_lt_top.ne
  have hW : IntegrableOn W S := by
    have hWc : Continuous W := by unfold W; fun_prop
    exact hWc.integrableOn_Icc
  refine le_trans ?_ (show (∫ v in S, W v) ≤ δ/L from ?_)
  · refine integral_mono_of_nonneg (ae_of_all _ (fun _ => ENNReal.toReal_nonneg)) hW ?_
    filter_upwards [ae_restrict_mem (show MeasurableSet S from measurableSet_Icc)] with v hv
    have hh : |v| ≤ 1/100 := by
      refine le_trans (b := 2/L) (abs_le.mpr (by simpa only [S, mem_Icc, neg_div] using hv)) ?_
      rw [div_le_iff₀ hl]
      linarith
    have hpos := pressure_nonneg K y v
    refine le_trans (hcc K y v (U^5 + pressure K y v) hK hh
      (hpow.trans (le_add_of_nonneg_right hpos)) (le_add_of_nonneg_left (by positivity))) ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (log_evenbound hu hpos) hC.le) hu.le
  · unfold W
    rw [integral_div, integral_const_mul, integral_add
      hcc0
      (hpr.div_const _), integral_div, setIntegral_const, smul_eq_mul]
    have hs : volume.real S = 4 / L := by
      rw [show S = Icc _ _ from rfl, Real.volume_real_Icc,
        max_eq_left (by rw [neg_div]; linarith [show 0 < (2:ℝ)/L by positivity])]
      ring
    rw [hs]
    have hp' : (∫ v in S, pressure K y v) / U ^ 5 ≤ 3/L := by
      calc
        _ ≤ U^4 / U^5 := div_le_div_of_nonneg_right hp (by positivity)
        _ = 1 / U := by field_simp
        _ ≤ _ := (div_le_div_iff₀ hu hl).mpr (by rw [one_mul]; exact hL')
    calc
      _ ≤ C * (4/L * (5 * Real.log U) + 3/L) / U :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_right hp' _)
          hC.le) hu.le
      _ = C * (20 * Real.log U + 3) / U / L := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (le_of_lt hδ) hl.le

end Shift18
