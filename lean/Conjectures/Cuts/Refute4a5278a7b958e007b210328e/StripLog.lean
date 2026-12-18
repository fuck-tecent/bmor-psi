import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.StripSmall

open Filter Topology MeasureTheory Set Real
open Complex (I)
noncomputable section

namespace Shift18

lemma D_preimage (L : ℝ) :
    Complex.measurableEquivRealProd.symm ⁻¹' D L = Icc (-7 : ℝ) 7 ×ˢ Icc (-2/L) (2/L) := by
  ext v
  change (|v.1| ≤ 7 ∧ |v.2| ≤ 2 / L) ↔
    (v.1 ∈ Icc (-7 : ℝ) 7 ∧ v.2 ∈ Icc (-2/L) (2/L))
  simp [abs_le, neg_div]

lemma D_vol {L : ℝ} (hL : 0 < L) : volume.real (D L) = 56/L := by
  have hmp : MeasurePreserving (⇑Complex.measurableEquivRealProd.symm) volume volume :=
    Complex.volume_preserving_equiv_real_prod.symm _
  have hD : MeasurableSet (D L) :=
    ((isClosed_le Complex.continuous_re.abs continuous_const).inter
      (isClosed_le Complex.continuous_im.abs continuous_const)).measurableSet
  rw [Measure.real, ← hmp.measure_preimage hD.nullMeasurableSet, Measure.volume_eq_prod,
    D_preimage, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real, ← Measure.real,
    Real.volume_real_Icc, Real.volume_real_Icc, max_eq_left (by norm_num),
    max_eq_left (by rw [neg_div]; linarith [show 0 < (2:ℝ)/L by positivity])]
  ring

open Half in
private theorem local_small_tau (τ : ℝ) (hτ : 0 < τ) : ∃ C : ℝ, 0<C ∧ ∀ (K : ℕ) (y v B : ℝ),
    100 ≤ K → |v|≤1/100 → 2 ≤ B → pressure K y v ≤ B →
    (volume {t : ℝ | |t|≤7 ∧ ‖F K ((y+t:ℝ)+I*(v:ℂ))‖ ≤ (K:ℝ)^(-τ)}).toReal
      ≤ C * Real.log B / Real.log K := by
  refine ⟨1000 / τ, by positivity, ?_⟩
  intro K y v B hK hv hB hp
  have hk : 1 < (K:ℝ) := by exact_mod_cast (by omega : 1 < K)
  let r := (K:ℝ)^(-τ)
  have hr : 0 < r := Real.rpow_pos_of_pos (by linarith) _
  have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk.le (by linarith)
  let E := {t : ℝ | |t|≤7 ∧ amp K y v t ≤ r}
  have hm : MeasurableSet E :=
    (isClosed_le continuous_abs continuous_const).measurableSet.inter
      (isClosed_le (amp_cont K y v) continuous_const).measurableSet
  have hfin : volume E ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_Icc_lt_top (μ := volume) (a := (-7:ℝ)) (b := 7)).ne ?_
    exact measure_mono (fun _ ht => abs_le.mp ht.1)
  have hh := energy_ineq (by omega : 1 ≤ K) hv hB hp hr hr1 hm
    (U := fun _ => 0) (integrable_zero _ _ _) (fun _ => le_rfl)
    (fun t ht => by rw [max_eq_left ((div_le_one hr).mpr ht.2), Real.log_one]; simp)
  have hlog : Real.log r = -τ * Real.log K := Real.log_rpow (by linarith) _
  rw [hlog, integral_zero, add_zero] at hh
  have hwt : (volume E).toReal * (1/32) ≤ ∫ t in E, wt t := by
    have h := integral_mono_ae (μ := volume.restrict E) (g := wt) (f := fun _ => (1/32:ℝ))
      (integrableOn_const (μ := volume) (C := (1/32:ℝ)) hfin (by finiteness))
      (weight_integrable.integrableOn (s := E))
      (by filter_upwards [ae_restrict_mem hm] with t ht; exact wt_ge ht.1)
    simpa only [setIntegral_const, smul_eq_mul, Measure.real] using h
  have hkb := Real.log_pos hk
  have hbb : 1/2 ≤ Real.log B := by
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) hB]
  have hpi := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (show 0 ≤ Real.log B by linarith)
  have hmul := mul_le_mul_of_nonneg_right hwt
    (show 0 ≤ Real.log B - 2 * (-τ * Real.log K) by
      nlinarith [mul_pos hτ hkb])
  change (volume E).toReal ≤ _
  rw [le_div_iff₀ hkb]
  have hnn := mul_nonneg (ENNReal.toReal_nonneg (a := volume E))
    (show 0 ≤ Real.log B by linarith)
  have hmain : (volume E).toReal * Real.log K * τ ≤ 1000 * Real.log B := by
    nlinarith only [hh, hmul, hnn, hpi, hbb]
  rw [div_mul_eq_mul_div, le_div_iff₀ hτ]
  exact hmain

set_option maxHeartbeats 500000 in
private theorem strip_tau_slicing (τ : ℝ) {K : ℕ} {y L : ℝ} :
    (volume {z : ℂ | z ∈ D L ∧ ‖F K (y+z)‖ ≤ (K:ℝ)^(-τ)}).toReal =
    ∫ v in Icc (-2/L) (2/L),
      (volume {t : ℝ | |t| ≤ 7 ∧ ‖F K ((y+t:ℝ)+I*(v:ℂ))‖ ≤ (K:ℝ)^(-τ)}).toReal := by
  let E := {z : ℂ | z ∈ D L ∧ ‖F K (y+z)‖ ≤ (K:ℝ)^(-τ)}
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
  let E₀ := {t : ℝ | |t| ≤ 7 ∧ ‖F K ((y+t:ℝ) + I*(v:ℂ))‖ ≤ (K:ℝ)^(-τ)}
  have hvE (t : ℝ) : (t,v) ∈ E' ↔ v ∈ S ∧ t ∈ E₀ := by
    have he : (y:ℂ) + Complex.measurableEquivRealProd.symm (t,v) = ↑(y + t) + I*v := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    change ((|t| ≤ 7 ∧ |v| ≤ 2/L) ∧
      ‖F K ((y:ℂ) + Complex.measurableEquivRealProd.symm (t,v))‖ ≤ (K:ℝ)^(-τ)) ↔ _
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

private theorem strip_log_evenbound {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) :
    Real.log (a ^ 5 + u) ≤ 5 * Real.log a + u / (a^5) := by
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (a^5 + u)/(a^5))
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, add_div, div_self (by positivity)] at h
  push_cast at h
  linarith

private theorem strip_tau_tend (C : ℝ) :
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
private theorem strip_small_tau (τ δ : ℝ) (hτ : 0 < τ) (hd : 0 < δ) :
    ∀ᶠ K : ℕ in atTop, ∀ y L : ℝ, Real.log K ≤ L → L ≤ 3*Real.log K →
      (∫ v in Icc (-2/L) (2/L), pressure K y v) ≤ (Real.log K)^4 →
      (volume {z : ℂ | z ∈ D L ∧ ‖F K (y+z)‖ ≤ (K:ℝ)^(-τ)}).toReal ≤ δ/L := by
  obtain ⟨C, hC, hcc⟩ := local_small_tau τ hτ
  have hklog : Tendsto (fun K : ℕ => Real.log K) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 100, hklog.eventually (eventually_ge_atTop 200),
    (strip_tau_tend C).eventually (gt_mem_nhds hd)] with K hK hA hδ
  intro y L hL hL' hp
  rw [strip_tau_slicing τ]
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
      (mul_le_mul_of_nonneg_left (strip_log_evenbound hu hpos) hC.le) hu.le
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

private lemma D_meas (L : ℝ) : MeasurableSet (D L) :=
  ((isClosed_le Complex.continuous_re.abs continuous_const).inter
    (isClosed_le Complex.continuous_im.abs continuous_const)).measurableSet

private lemma D_compact (L : ℝ) : IsCompact (D L) := by
  have h : IsCompact (Icc (-7 : ℝ) 7 ×ˢ Icc (-2/L) (2/L)) :=
    isCompact_Icc.prod isCompact_Icc
  rw [← D_preimage] at h
  have he : Complex.measurableEquivRealProd.symm '' (Complex.measurableEquivRealProd.symm ⁻¹' D L)
      = D L := Complex.measurableEquivRealProd.symm.surjective.image_preimage _
  rw [← he]
  have hc : Continuous (fun p : ℝ × ℝ => Complex.measurableEquivRealProd.symm p) := by
    exact Complex.equivRealProdCLM.symm.continuous
  exact h.image hc

private lemma D_meas_fin (L : ℝ) : volume (D L) ≠ ⊤ :=
  (D_compact L).measure_lt_top.ne

set_option maxHeartbeats 500000 in
private lemma D_energy (K : ℕ) (y L : ℝ) :
    (∫ z in D L, ‖F K ((y:ℂ)+z)‖^2 + ‖F K ((y:ℂ)+star z)‖^2) ≤
      54 * (∫ v in Icc (-2/L) (2/L), pressure K y v) := by
  let φ (z : ℂ) := ‖F K ((y:ℂ)+z)‖^2 + ‖F K ((y:ℂ)+star z)‖^2
  have hcF := F_cont K
  have hc : Continuous φ := by unfold φ; fun_prop
  let A := Icc (-7:ℝ) 7
  let B := Icc (-2/L) (2/L)
  let eq := Complex.measurableEquivRealProd.symm
  have hm : MeasurePreserving (⇑eq) volume volume :=
    Complex.volume_preserving_equiv_real_prod.symm _
  have hC : Continuous (φ ∘ eq) := by
    apply hc.comp
    exact Complex.equivRealProdCLM.symm.continuous
  have hInt : Integrable (φ ∘ eq) ((volume.restrict A).prod (volume.restrict B)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hC.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  change (∫ z in D L, φ z) ≤ _
  rw [← hm.setIntegral_preimage_emb eq.measurableEmbedding φ (D L)]
  change (∫ t in Complex.measurableEquivRealProd.symm ⁻¹' D L, φ (eq t)) ≤ _
  rw [D_preimage, Measure.volume_eq_prod, ← Measure.prod_restrict]
  change (∫ t, (φ ∘ eq) t ∂((volume.restrict A).prod (volume.restrict B))) ≤ _
  rw [integral_prod_symm _ hInt]
  have hvC : Continuous (pressure K y) := by
    change Continuous (fun v : ℝ => pressure K (y,v).1 (y,v).2)
    exact Continuous.comp (f := fun v : ℝ => (y,v)) (pressure_cont₂ K) (by fun_prop)
  have hsymm : (∫ v in B, pressure K y (-v)) = ∫ v in B, pressure K y v := by
    have mp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : (fun v : ℝ => -v) ⁻¹' B = B := by
      ext v
      simp only [B, mem_preimage, mem_Icc, neg_div]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    simpa only [hpre] using mp.setIntegral_preimage_emb
      ((Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding) (pressure K y) B
  have hPos : IntegrableOn (fun v => 27 * pressure K y v) B :=
    (hvC.const_mul _).integrableOn_Icc
  have hNeg : IntegrableOn (fun v => 27 * pressure K y (-v)) B :=
    ((hvC.comp continuous_neg).const_mul _).integrableOn_Icc
  have eint := hPos.add hNeg
  calc
    _ ≤ ∫ v in B, (27 * pressure K y v + 27 * pressure K y (-v)) := ?_
    _ = _ := by
      rw [integral_add hPos hNeg, integral_const_mul, integral_const_mul, hsymm]
      change 27 * _ + 27 * _ = 54 * (∫ v in B, pressure K y v)
      ring
  refine integral_mono_ae hInt.integral_prod_right eint ?_
  filter_upwards with v
  have hh (v : ℝ) :
      (∫ t in A, ‖F K ((y+t:ℝ)+I*(v:ℂ))‖^2) ≤ 27 * pressure K y v := by
    let f (t : ℝ) := 27 * ((2/(4+t^2)) * ‖F K ((y+t:ℝ)+I*(v:ℂ))‖^2)
    have hf : Integrable f := (pressure_int K y v).const_mul _
    have hf_nonneg : ∀ t, 0 ≤ f t := by intro t; unfold f; positivity
    calc
      _ ≤ ∫ t in A, f t := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hf.integrableOn ?_
        filter_upwards [ae_restrict_mem (show MeasurableSet A from measurableSet_Icc)] with t ht
        have ht₁ : |t| ≤ 7 := abs_le.mpr ht
        have ht₂ : t^2 ≤ 49 := by nlinarith [abs_le.mp ht₁]
        have ht₃ : 1 ≤ 27 * (2 / (4 + t^2)) := by
          rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
          linarith
        unfold f
        rw [← mul_assoc]
        exact le_mul_of_one_le_left (sq_nonneg _) ht₃
      _ ≤ ∫ t, f t := setIntegral_le_integral hf (ae_of_all _ hf_nonneg)
      _ = 27 * pressure K y v := by unfold f pressure; rw [integral_const_mul]
  have he (t : ℝ) : ((y:ℂ) + eq (t,v)) = ↑(y+t) + I*(v:ℂ) := by
    apply Complex.ext <;> simp [eq,Complex.mul_re,Complex.mul_im]
  have he' (t : ℝ) : ((y:ℂ) + star (eq (t,v))) = ↑(y+t) + I*((-v:ℝ):ℂ) := by
    apply Complex.ext <;> simp [eq,Complex.mul_re,Complex.mul_im]
  change (∫ t in A, φ (eq (t,v))) ≤ 27 * pressure K y v + 27 * pressure K y (-v)
  unfold φ
  simp only [he, he']
  have h1 (v : ℝ) : IntegrableOn (fun t : ℝ => ‖F K ((y+t:ℝ)+I*(v:ℂ))‖^2) A := by
    have h : Continuous (fun t : ℝ => ‖F K ((y+t:ℝ)+I*(v:ℂ))‖^2) := by fun_prop
    exact h.integrableOn_Icc
  rw [integral_add (h1 v) (h1 (-v))]
  exact add_le_add (hh v) (hh (-v))


private lemma log_growth : Tendsto
    (fun K : ℕ => (100 + (1:ℝ)/2 + 4 * Real.log (Real.log K)) / Real.log K) atTop (𝓝 0) := by
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun K : ℕ => ((100:ℝ) + 1/2) / Real.log K) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have h2 : Tendsto (fun K : ℕ => Real.log (Real.log K) / Real.log K) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog
  have h := h1.add (h2.const_mul 4)
  simp only [mul_zero, add_zero] at h
  exact h.congr (fun K => by ring)

private lemma inv_logfour : Tendsto (fun K : ℕ => (54:ℝ) / (Real.log K)^4) atTop (𝓝 0) := by
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp hlog)

private lemma log_envelope (a u f g : ℝ) (ha : 1 ≤ a) (hu : 0 < u) (hf : 0 ≤ f)
    (hg : 0 ≤ g) (h : u ≤ Real.exp 100 * (1+f+g)) :
    Real.log u ≤ 100 + 1/2 + 4 * Real.log a + (f^2 + g^2) / a^8 := by
  have hlog := Real.log_le_log hu h
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity : 1+f+g ≠ 0), Real.log_exp] at hlog
  have h₀ : 0 < a^4 := pow_pos (lt_of_lt_of_le zero_lt_one ha) _
  have h₁ := Real.log_le_sub_one_of_pos (by positivity : 0 < (1 + f + g)/a^4)
  rw [Real.log_div (by positivity) h₀.ne', Real.log_pow] at h₁
  push_cast at h₁
  have hpow : 1 ≤ a^4 := one_le_pow₀ ha
  have h₂ : (1+f+g)/a^4 ≤ 3/2 + (f^2+g^2)/a^8 := by
    have hden : a^8 = a^4 * a^4 := by ring
    have hm : (1+f+g)*a^4 ≤ 3/2*(a^4*a^4) + (f^2+g^2) := by
      nlinarith only [sq_nonneg (f - a^4/2), sq_nonneg (g - a^4/2),
        mul_nonneg (sub_nonneg.mpr hpow) h₀.le]
    calc
      _ = ((1+f+g)*a^4)/a^8 := by rw [hden, mul_div_mul_right _ _ h₀.ne']
      _ ≤ (3/2*(a^4*a^4) + (f^2+g^2)) / a^8 :=
        div_le_div_of_nonneg_right hm (by positivity)
      _ = _ := by rw [hden, add_div, mul_div_cancel_right₀ _ (by positivity : a^4*a^4 ≠ 0)]
  linarith

set_option maxHeartbeats 700000 in
theorem strip_log_small (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ K : ℕ in atTop, ∀ y L : ℝ, Real.log K ≤ L → L ≤ 3*Real.log K →
      (∫ v in Icc (-2/L) (2/L), pressure K y v) ≤ (Real.log K)^4 →
      ∀ U : ℂ → ℝ, (∀ z ∈ D L, (1/K:ℝ) ≤ U z ∧
        ‖F K (y+z)‖ ≤ Real.exp 100 * U z ∧
        U z ≤ Real.exp 100 * (1+‖F K (y+z)‖+‖F K (y+star z)‖)) →
      ∃ W : ℂ → ℝ, IntegrableOn W (D L) ∧
        (∀ z ∈ D L, |Real.log (U z)| ≤ W z) ∧ (∫ z in D L, W z) ≤ δ := by
  let τ := δ/224
  have hτ : 0 < τ := by unfold τ; positivity
  have hklog : Tendsto (fun K : ℕ => Real.log K) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have eps : 0 < δ/4 := by positivity
  have hC := ((log_growth.const_mul 56).add (tendsto_const_nhds.div_atTop hklog :
      Tendsto (fun K : ℕ => (5600:ℝ) / Real.log K) atTop (𝓝 0))).add (inv_logfour.const_mul 2)
  simp only [mul_zero, add_zero] at hC
  filter_upwards [eventually_ge_atTop 100, hklog.eventually (eventually_ge_atTop 200),
    strip_small_tau τ (δ/4) hτ eps, hC.eventually (gt_mem_nhds eps)]
    with K hK hk hsmall herror
  intro y L hy hy' hp U hU
  let a := Real.log K
  have ha : 0 < a := by dsimp [a]; linarith
  have hLa : a ≤ L := hy
  have hL : 0 < L := ha.trans_le hLa
  have hkpos : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  have ha₁ : 1 ≤ a := by dsimp [a]; linarith
  let E := {z : ℂ | z ∈ D L ∧ ‖F K (y+z)‖ ≤ (K:ℝ)^(-τ)}
  let Q (z : ℂ) := ‖F K (y+z)‖^2 + ‖F K (y+star z)‖^2
  let c := 200 + (1:ℝ)/2 + 4 * Real.log a + τ * a
  let W (z : ℂ) := c + 2 * Q z / a^8 + E.indicator (fun _ => a) z
  have hm : MeasurableSet E := (D_meas L).inter
    (isClosed_le (((F_cont K).comp (continuous_const.add continuous_id')).norm)
        continuous_const).measurableSet
  have hvE : volume E ≠ ⊤ :=
    ne_top_of_le_ne_top (D_meas_fin L) (measure_mono fun _ h => h.1)
  have hQ : Continuous Q := by
    have hf := F_cont K
    unfold Q
    fun_prop
  have he : Integrable (E.indicator (fun _ => a)) volume :=
    (integrableOn_const (s := E) (μ := volume) (C := a) hvE).integrable_indicator hm
  have hQc : IntegrableOn (fun z => 2 * Q z / a^8) (D L) :=
    (((hQ.const_mul 2).div_const _).continuousOn.integrableOn_compact (D_compact L))
  have hIc : IntegrableOn (fun _ => c) (D L) :=
    integrableOn_const (s := D L) (μ := volume) (C := c) (D_meas_fin L)
  refine ⟨W, (hIc.add hQc).add (he.integrableOn), ?_, ?_⟩
  · intro z hz
    obtain ⟨hu₁, hu₂, hu₃⟩ := hU z hz
    have hu : 0 < U z := lt_of_lt_of_le (by positivity) hu₁
    have hpos := log_envelope a (U z) _ _ ha₁ hu (norm_nonneg _) (norm_nonneg _) hu₃
    have hQ₀ : 0 ≤ Q z / a^8 := by unfold Q; positivity
    have hwlog : 0 ≤ Real.log a := Real.log_nonneg ha₁
    have hneg : -Real.log (U z) ≤ 100 + τ * a + E.indicator (fun _ => a) z := by
      by_cases hE : z ∈ E
      · simp only [indicator_of_mem hE]
        have hl := Real.log_le_log (by positivity : 0 < (1/K:ℝ)) hu₁
        rw [one_div, Real.log_inv] at hl
        have ht := mul_nonneg hτ.le ha.le
        unfold a at *
        linarith
      · simp only [indicator_of_notMem hE, add_zero]
        have hh : (K:ℝ)^(-τ) < ‖F K (y+z)‖ :=
          lt_of_not_ge (fun h => hE ⟨hz, h⟩)
        have hlog := Real.log_le_log (Real.rpow_pos_of_pos hkpos _) (hh.le.trans hu₂)
        rw [Real.log_rpow hkpos, Real.log_mul (Real.exp_pos _).ne' hu.ne', Real.log_exp] at hlog
        unfold a at *
        linarith
    have hI_nonneg : 0 ≤ E.indicator (fun _ => a) z := by
      by_cases hE : z ∈ E <;> simp [hE,ha.le]
    have ht := mul_nonneg hτ.le ha.le
    have hpos' : Real.log (U z) ≤ 100 + 1/2 + 4 * Real.log a + Q z / a^8 := hpos
    rw [abs_le]
    unfold W c
    have hmul : 2 * Q z / a^8 = 2 * (Q z / a^8) := by ring
    rw [hmul]
    constructor
    · linarith only [hneg, hQ₀, hwlog]
    · linarith only [hpos', hQ₀, hI_nonneg, ht]
  · have hmE : (D L).indicator (E.indicator (fun _ => a)) = E.indicator (fun _ => a) := by
      ext z
      by_cases hz : z ∈ E
      · simp [hz, hz.1]
      · simp [hz]
    have harea : (∫ z in D L, E.indicator (fun _ => a) z) = volume.real E * a := by
      rw [← integral_indicator (D_meas L), hmE, integral_indicator_const _ hm, smul_eq_mul]
    have hsum : (∫ z in D L, W z) =
        56/L * c + 2 * (∫ z in D L, Q z) / a^8 + volume.real E * a := by
      unfold W
      have hmid : IntegrableOn (fun z => c + 2 * Q z / a^8) (D L) :=
        hIc.add hQc
      have he' : IntegrableOn (fun z => E.indicator (fun _ => a) z) (D L) := he.integrableOn
      rw [integral_add hmid he', integral_add hIc hQc, harea,
        setIntegral_const, smul_eq_mul, D_vol hL, integral_div, integral_const_mul]
    have hq : (∫ z in D L, Q z) ≤ 54 * a^4 :=
      (D_energy K y L).trans (mul_le_mul_of_nonneg_left hp (by norm_num))
    have hq' : 2 * (∫ z in D L, Q z) / a^8 ≤ 2 * (54/a^4) := by
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by norm_num)) (by positivity)).trans_eq ?_
      field_simp
    have hbad : volume.real E * a ≤ δ/4 := by
      have hv : volume.real E ≤ (δ/4)/L := hsmall y L hy hy' hp
      calc
        _ ≤ (δ/4)/L * a := mul_le_mul_of_nonneg_right hv ha.le
        _ ≤ δ/4 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hL]
          exact mul_le_mul_of_nonneg_left hLa (by positivity)
    have hbase : 56/L * c ≤
        56*((100+(1:ℝ)/2+4*Real.log a)/a) + 5600/a + δ/4 := by
      have hc : 0 ≤ c := by
        unfold c
        linarith [Real.log_nonneg ha₁, mul_nonneg hτ.le ha.le]
      have hmain : 56/L * c ≤ 56/a * c :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) ha hLa) hc
      refine hmain.trans_eq ?_
      unfold c τ
      field_simp
      ring
    have hef : 56*((100+(1:ℝ)/2+4*Real.log a)/a) + 5600/a + 2 * (54/a^4) < δ/4 := herror
    rw [hsum]
    linarith

end Shift18
