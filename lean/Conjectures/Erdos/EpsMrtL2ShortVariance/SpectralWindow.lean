import Conjectures.Erdos.EpsMrtL2ShortVariance.ExponentialWindow

namespace MrtShortVariance

open Filter Finset MeasureTheory OAI.JointDickman OAI.TwoPointCorrelations
open scoped Classical

noncomputable section

private theorem bounded_intervalIntegrable {f : ℝ → ℝ} (hf : Measurable f)
    {a b K : ℝ} (hab : a ≤ b) (hK : ∀ x ∈ Set.Icc a b, ‖f x‖ ≤ K) :
    IntervalIntegrable f volume a b := by
  apply (intervalIntegrable_const (c := K)).mono_fun' hf.aestronglyMeasurable
  rw [Set.uIoc_of_le hab]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hK x ⟨hx.1.le, hx.2⟩

theorem log_energy_le (G : ℝ → ℝ) (hG : Measurable G) (hI : Integrable G)
    {K X Y : ℝ} (hK : ∀ v, G v ∈ Set.Icc 0 K) (hX : 0 < X) (hXY : X ≤ Y) :
    (∫ x in X..Y, G (Real.log x)) ≤ Y * ∫ v : ℝ, G v := by
  have hlog : ContinuousOn Real.log (Set.uIcc X Y) := by
    rw [Set.uIcc_of_le hXY]
    intro x hx
    exact (Real.continuousAt_log (hX.trans_le hx.1).ne').continuousWithinAt
  have hchange :
      (∫ x in X..Y, G (Real.log x) * x⁻¹) = ∫ v in Real.log X..Real.log Y, G v := by
    exact intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg hlog
      (fun x hx => Real.hasDerivAt_log
        ((hX.trans (by simpa only [min_eq_left hXY] using hx.1)).ne'))
      (fun x hx => inv_nonneg.mpr
        ((hX.trans (by simpa only [min_eq_left hXY] using hx.1)).le))
  have hGlog : Measurable (fun x => G (Real.log x)) := hG.comp Real.measurable_log
  have hlocal : IntervalIntegrable (fun x => G (Real.log x)) volume X Y :=
    bounded_intervalIntegrable hGlog hXY fun x _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hK _).1]
      exact (hK _).2
  have hweighted : IntervalIntegrable (fun x => G (Real.log x) * x⁻¹) volume X Y := by
    apply bounded_intervalIntegrable (hGlog.mul measurable_id.inv) hXY (K := K * X⁻¹)
    intro x hx
    have hx0 : 0 < x := hX.trans_le hx.1
    change ‖G (Real.log x) * x⁻¹‖ ≤ K * X⁻¹
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hK _).1 (inv_nonneg.mpr hx0.le))]
    exact mul_le_mul (hK _).2 ((inv_le_inv₀ hx0 hX).mpr hx.1)
      (inv_nonneg.mpr hx0.le) ((hK 0).1.trans (hK 0).2)
  calc
    _ ≤ ∫ x in X..Y, Y * (G (Real.log x) * x⁻¹) := by
      apply intervalIntegral.integral_mono_on hXY hlocal (hweighted.const_mul _)
      intro x hx
      have h := (one_le_div (hX.trans_le hx.1)).mpr hx.2
      have hh := mul_le_mul_of_nonneg_right h (hK (Real.log x)).1
      rw [one_mul, div_eq_mul_inv] at hh
      exact hh.trans_eq (by ring)
    _ = Y * (∫ v in Real.log X..Real.log Y, G v) := by
      rw [intervalIntegral.integral_const_mul, hchange]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (hX.trans_le hXY).le
      rw [intervalIntegral.integral_of_le (Real.log_le_log hX hXY)]
      exact setIntegral_le_integral hI (Filter.Eventually.of_forall (fun x => (hK x).1))

private theorem window_integral_le (G : ℝ → ℝ) (hG : Measurable G) (hI : Integrable G)
    (hn : ∀ v, 0 ≤ G v) {a b d : ℝ} (hab : a ≤ b) (hd : 0 ≤ d) :
    (∫ x in a..b, ∫ u in x..x + d, G u) ≤ d * ∫ u : ℝ, G u := by
  let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) d)
  let F := fun z : ℝ × ℝ => G (z.2 + z.1)
  have hm : Measurable F := hG.comp (measurable_snd.add measurable_fst)
  have houter (z : ℝ) : (∫ x : ℝ, G (x + z)) = ∫ x : ℝ, G x := by
    simpa only [add_comm] using integral_add_left_eq_self z (f := G) (μ := volume)
  have hν : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    change (volume.restrict (Set.Ioc (0 : ℝ) d)) Set.univ < ⊤
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hF : Integrable F (ν.prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact Filter.Eventually.of_forall (fun z => hI.comp_add_right z)
    · have he (z : ℝ) : (∫ x : ℝ, ‖F (z, x)‖) = ∫ x : ℝ, G x := by
        have hnorm (x : ℝ) : ‖F (z, x)‖ = G (x + z) := Real.norm_of_nonneg (hn _)
        simp_rw [hnorm]
        exact houter z
      simp_rw [he]
      exact integrable_const _
  have hlocal (x : ℝ) : (∫ u in x..x + d, G u) = ∫ z, F (z, x) ∂ν := by
    rw [← show (∫ u in 0..d, G (u + x)) = ∫ u in x..x + d, G u by
      simpa only [zero_add, add_comm d x] using
        (intervalIntegral.integral_comp_add_right (a := 0) (b := d) G x)]
    rw [intervalIntegral.integral_of_le hd]
    simp only [F, ν, add_comm]
  calc
    _ ≤ ∫ x : ℝ, ∫ z, F (z, x) ∂ν := by
      simp_rw [hlocal]
      rw [intervalIntegral.integral_of_le hab]
      exact setIntegral_le_integral hF.integral_prod_right
        (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => hn _)
    _ = ∫ z, (∫ x : ℝ, F (z, x)) ∂ν := by
      exact (integral_integral_swap (f := fun z x => F (z, x)) hF).symm
    _ = _ := by
      simp only [F, houter, integral_const, ν, measureReal_def, Measure.restrict_apply_univ,
        Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hd, smul_eq_mul]

private theorem sq_norm_integral_le (W : ℝ → ℂ) (hW : Integrable W)
    (hG : Integrable (fun x => ‖W x‖ ^ 2)) {a b : ℝ} (hab : a ≤ b) :
    ‖∫ x in a..b, W x‖ ^ 2 ≤ (b - a) * ∫ x in a..b, ‖W x‖ ^ 2 := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc a b)
  have hμ : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    change (volume.restrict (Set.Ioc a b)) Set.univ < ⊤
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hf : MemLp (fun x => ‖W x‖) 2 μ :=
    (memLp_two_iff_integrable_sq hW.norm.aestronglyMeasurable.restrict).mpr hG.restrict
  have hg : MemLp (fun _ : ℝ => (1 : ℝ)) 2 μ := memLp_const 1
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall (fun x => norm_nonneg (W x)))
    (Filter.Eventually.of_forall (fun _ => (zero_le_one : (0 : ℝ) ≤ 1))) hf hg
  simp only [mul_one, Real.rpow_two, ← Real.sqrt_eq_rpow, one_pow, integral_const,
    smul_eq_mul, mul_one, μ, measureReal_def, Measure.restrict_apply_univ,
    Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at h
  simp only [intervalIntegral.integral_of_le hab]
  have hs := (norm_integral_le_integral_norm (μ := μ) W).trans h
  have he := pow_le_pow_left₀ (norm_nonneg _) hs 2
  simpa only [μ, mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (sub_nonneg.mpr hab), mul_comm (b - a)] using he


theorem spectralWindow_intervalIntegrable {ι : Type*} (S : Finset ι) (a : ι → ℂ) (r : ι → ℝ)
    {X Y : ℝ} (hXY : X ≤ Y) (H : ℝ) :
    IntervalIntegrable (fun x => ‖∑ i ∈ S.filter
      (fun i => r i ∈ Set.Ioc (Real.log x) (Real.log (x + H))), a i‖ ^ 2) volume X Y := by
  let R := fun x => ∑ i ∈ S.filter
    (fun i => r i ∈ Set.Ioc (Real.log x) (Real.log (x + H))), a i
  have hm : Measurable R := by
    unfold R
    simp_rw [sum_filter]
    apply Finset.measurable_sum
    intro i _
    have hset : MeasurableSet {x : ℝ | r i ∈ Set.Ioc (Real.log x) (Real.log (x + H))} :=
      (measurableSet_lt Real.measurable_log measurable_const).inter
        (measurableSet_le measurable_const (Real.measurable_log.comp (measurable_id.add_const H)))
    exact Measurable.ite hset measurable_const measurable_const
  apply bounded_intervalIntegrable (hm.norm.pow_const 2) hXY (K := (∑ i ∈ S, ‖a i‖) ^ 2)
  intro x _
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  exact (norm_sum_le _ _).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => norm_nonneg _))

theorem spectralWindow_bound {ι : Type*} (S : Finset ι) (a : ι → ℂ) (r : ι → ℝ)
    {X H : ℝ} (hX : 0 < X) (hH : 0 < H) (hHX : H ≤ X) :
    (∫ x in X..3 * X, ‖∑ i ∈ S.filter
        (fun i => r i ∈ Set.Ioc (Real.log x) (Real.log (x + H))), a i‖ ^ 2) ≤
      36 * X * ∫ v : ℝ, ‖exponentialSum S a r (H / X) v‖ ^ 2 := by
  let δ := H / X
  let W := exponentialSum S a r δ
  let G := fun v => ‖W v‖ ^ 2
  let V := (Set.Icc X (4 * X)).indicator (fun x => G (Real.log x))
  let K := ∑ i ∈ S, ‖a i‖
  have hδ : 0 < δ := div_pos hH hX
  have hK : 0 ≤ K := sum_nonneg (fun _ _ => norm_nonneg _)
  have hW : Integrable W := by
    unfold W exponentialSum
    exact integrable_finsetSum S (fun i _ =>
      ((exponentialTail_integrable hδ (r i)).ofReal).const_mul (a i))
  have hM : Measurable W := measurable_exponentialSum S a r δ
  have hw (v : ℝ) : ‖W v‖ ≤ K := by
    unfold W exponentialSum K
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro i _
    have htn : ‖(exponentialTail δ (r i) v : ℂ)‖ ≤ 1 := by
      by_cases hq : v ∈ Set.Ici (r i)
      · have hle : r i ≤ v := hq
        rw [exponentialTail, Set.indicator_of_mem hq, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
      · simp [exponentialTail, Set.indicator_of_notMem hq]
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) htn
  have hG : ∀ v, G v ∈ Set.Icc 0 (K ^ 2) :=
    fun v => ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) (hw v) 2⟩
  have hGI : Integrable G := by
    apply (hW.norm.const_mul K).mono' (hM.norm.pow_const 2).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hG v).1]
      change ‖W v‖ ^ 2 ≤ K * ‖W v‖
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hw v) (norm_nonneg _)
  have hlogMeas : Measurable (fun x => G (Real.log x)) :=
    (hM.norm.pow_const 2).comp Real.measurable_log
  have hVMeas : Measurable V := hlogMeas.indicator measurableSet_Icc
  have hV (x : ℝ) : V x ∈ Set.Icc 0 (K ^ 2) := by
    by_cases hx : x ∈ Set.Icc X (4 * X)
    · unfold V
      rw [Set.indicator_of_mem hx]
      exact hG (Real.log x)
    · simp [V, hx, sq_nonneg K]
  have hVe (x : ℝ) (hx : x ∈ Set.Icc X (4 * X)) : V x = G (Real.log x) :=
    Set.indicator_of_mem hx _
  have hVI : Integrable V := by
    have hloc := bounded_intervalIntegrable hlogMeas (show X ≤ 4 * X by linarith)
      (K := K ^ 2) (fun x _ => by rw [Real.norm_of_nonneg (hG _).1]; exact (hG _).2)
    exact (integrable_indicator_iff measurableSet_Icc).mpr
      ((integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr hloc.1)
  have hglobal : (∫ x : ℝ, V x) ≤ 4 * X * ∫ v : ℝ, G v := by
    unfold V
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (show X ≤ 4 * X by linarith)]
    exact log_energy_le G (hM.norm.pow_const 2) hGI hG hX (by linarith)
  let A := fun x => ∑ i ∈ S.filter
    (fun i => r i ∈ Set.Ioc (Real.log x) (Real.log (x + H))), a i
  have hAint : IntervalIntegrable (fun x => ‖A x‖ ^ 2) volume X (3 * X) :=
    spectralWindow_intervalIntegrable S a r (by linarith) H
  have hVterm (x : ℝ) (hx : x ∈ Set.Icc X (3 * X)) :
      (∫ v in Real.log x..Real.log (x + H), G v) ≤ (1 / X) * ∫ u in x..x + H, V u := by
    have hx0 := hX.trans_le hx.1
    have hxH : x ≤ x + H := le_add_of_nonneg_right hH.le
    have hl : ContinuousOn Real.log (Set.uIcc x (x + H)) := by
      rw [Set.uIcc_of_le hxH]
      intro u hu
      exact (Real.continuousAt_log (hx0.trans_le hu.1).ne').continuousWithinAt
    have hc := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := G) hl
      (f' := fun u => u⁻¹)
      (fun u hu => Real.hasDerivAt_log (hx0.trans
        (by simpa only [min_eq_left hxH] using hu.1)).ne')
      (fun u hu => inv_nonneg.mpr (hx0.trans
        (by simpa only [min_eq_left hxH] using hu.1)).le)
    rw [← hc, ← intervalIntegral.integral_const_mul]
    have hi : IntervalIntegrable (fun u => G (Real.log u) * u⁻¹) volume x (x + H) := by
      apply bounded_intervalIntegrable (hlogMeas.mul measurable_id.inv) hxH (K := K ^ 2 * X⁻¹)
      intro u hu
      have huX := hx.1.trans hu.1
      change ‖G (Real.log u) * u⁻¹‖ ≤ K ^ 2 * X⁻¹
      rw [Real.norm_of_nonneg (mul_nonneg (hG _).1 (inv_nonneg.mpr (hX.le.trans huX)))]
      exact mul_le_mul (hG _).2 ((inv_le_inv₀ (hX.trans_le huX) hX).mpr huX)
        (inv_nonneg.mpr (hX.le.trans huX)) (sq_nonneg K)
    apply intervalIntegral.integral_mono_on hxH hi (hVI.intervalIntegrable.const_mul _)
    intro u hu
    have huX := hx.1.trans hu.1
    have hu₄ : u ≤ 4 * X := by linarith [hu.2, hx.2, hHX]
    rw [hVe u ⟨huX, hu₄⟩, one_div, mul_comm X⁻¹]
    exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ (hX.trans_le huX) hX).mpr huX) (hG _).1
  have hpoint (x : ℝ) (hx : x ∈ Set.Icc X (3 * X)) :
      ‖A x‖ ^ 2 ≤ 3 * (V (x + H) + V x + (1 / H) * ∫ u in x..x + H, V u) := by
    have hx0 := hX.trans_le hx.1
    have hxH : x ≤ x + H := le_add_of_nonneg_right hH.le
    have hlogs := Real.log_le_log hx0 hxH
    let Z := ∫ v in Real.log x..Real.log (x + H), W v
    have he : A x = W (Real.log (x + H)) - W (Real.log x) + ((1 / δ : ℝ) : ℂ) * Z :=
      exponentialSum_window S a r hδ hlogs
    have hlen : Real.log (x + H) - Real.log x ≤ δ := by
      rw [← Real.log_div (by positivity : (x + H) ≠ 0) hx0.ne']
      exact (logarithmic_window_width hx0 hH).2.2.trans
        (div_le_div_of_nonneg_left hH.le hX hx.1)
    have hZ := sq_norm_integral_le W hW hGI hlogs
    have hnn : 0 ≤ ∫ v in Real.log x..Real.log (x + H), G v :=
      intervalIntegral.integral_nonneg hlogs (fun _ _ => sq_nonneg _)
    have hZ' : ‖((1 / δ : ℝ) : ℂ) * Z‖ ^ 2 ≤ (1 / H) * ∫ u in x..x + H, V u := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (one_div_nonneg.mpr hδ.le), mul_pow]
      calc
        _ ≤ (1 / δ) ^ 2 * (δ * ((1 / X) * ∫ u in x..x + H, V u)) :=
          mul_le_mul_of_nonneg_left
            (hZ.trans (mul_le_mul hlen (hVterm x hx) hnn hδ.le)) (sq_nonneg _)
        _ = _ := by dsimp [δ]; field_simp
    have hn := norm_add_le (W (Real.log (x + H)) - W (Real.log x)) (((1 / δ : ℝ) : ℂ) * Z)
    have hn' := hn.trans (add_le_add (norm_sub_le _ _) le_rfl)
    rw [← he] at hn'
    have hbound := pow_le_pow_left₀ (norm_nonneg _) hn' 2
    rw [hVe (x + H) ⟨by linarith [hx.1], by linarith [hx.2]⟩, hVe x ⟨hx.1, by linarith [hx.2]⟩]
    dsimp only [G]
    nlinarith only [hbound, hZ', sq_nonneg (‖W (Real.log (x + H))‖ - ‖W (Real.log x)‖),
      sq_nonneg (‖W (Real.log x)‖ - ‖((1 / δ : ℝ) : ℂ) * Z‖),
      sq_nonneg (‖((1 / δ : ℝ) : ℂ) * Z‖ - ‖W (Real.log (x + H))‖)]
  have hVI' : IntervalIntegrable (fun x => V (x + H)) volume X (3 * X) :=
    (hVI.comp_add_right H).intervalIntegrable
  have hprim : Continuous (fun x => ∫ u in (0 : ℝ)..x, V u) := hVI.continuous_primitive 0
  have hmove : Continuous (fun x => ∫ u in x..x + H, V u) := by
    have he (x : ℝ) : (∫ u in x..x + H, V u) =
        (∫ u in (0 : ℝ)..x + H, V u) - ∫ u in (0 : ℝ)..x, V u :=
      eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
        hVI.intervalIntegrable hVI.intervalIntegrable)
    simp_rw [he]
    exact (hprim.comp (continuous_id.add_const H)).sub hprim
  have hm : IntervalIntegrable (fun x => (1 / H) * ∫ u in x..x + H, V u) volume X (3 * X) :=
    (hmove.const_mul _).intervalIntegrable _ _
  have hmass {a b : ℝ} (hab : a ≤ b) : (∫ x in a..b, V x) ≤ ∫ x : ℝ, V x := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_le_integral hVI (Filter.Eventually.of_forall (fun x => (hV x).1))
  have hU : (∫ x in X..3 * X, V (x + H)) ≤ ∫ x : ℝ, V x := by
    rw [intervalIntegral.integral_comp_add_right]
    exact hmass (by linarith)
  have hMmove := window_integral_le V hVMeas hVI (fun x => (hV x).1)
    (show X ≤ 3 * X by linarith) hH.le
  calc
    _ ≤ ∫ x in X..3 * X, 3 * (V (x + H) + V x + (1 / H) * ∫ u in x..x + H, V u) :=
      intervalIntegral.integral_mono_on (by linarith) hAint
        (((hVI'.add hVI.intervalIntegrable).add hm).const_mul _) hpoint
    _ = 3 * ((∫ x in X..3 * X, V (x + H)) + (∫ x in X..3 * X, V x) +
        (1 / H) * ∫ x in X..3 * X, ∫ u in x..x + H, V u) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hVI'.add hVI.intervalIntegrable) hm,
        intervalIntegral.integral_add hVI' hVI.intervalIntegrable,
        intervalIntegral.integral_const_mul]
    _ ≤ 9 * ∫ x : ℝ, V x := by
      have h := mul_le_mul_of_nonneg_left hMmove (one_div_nonneg.mpr hH.le)
      have he : (1 / H) * (H * ∫ x : ℝ, V x) = ∫ x : ℝ, V x := by field_simp
      rw [he] at h
      linarith only [hU, hmass (show X ≤ 3 * X by linarith), h]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hglobal (by norm_num)).trans_eq (by ring)

end

end MrtShortVariance
