import Mathlib

open MeasureTheory Set

private lemma sthp_shear {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]
    (μ : Measure G) [Measure.IsAddLeftInvariant μ] [SFinite μ] (K : G × G → ℝ)
    (hK : Integrable (fun p : G × G => K (p.2, p.1 - p.2)) (μ.prod μ)) :
    (∫ z, ∫ u, K (u, z - u) ∂μ ∂μ) = ∫ u, ∫ v, K (u, v) ∂μ ∂μ := by
  rw [integral_integral_swap (f := fun z u => K (u, z - u)) hK]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  rw [← integral_add_left_eq_self (fun z => K (u, z - u)) u]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hsub : u + x - u = x := add_sub_cancel_left u x
  show K (u, u + x - u) = K (u, x)
  rw [hsub]

private lemma sthp_layer {G : Type*} [MeasurableSpace G] (μ : Measure G) {f : G → ℝ}
    (hf : Integrable f μ) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    ∫ x, f x ∂μ = ∫ t in Ioo (0 : ℝ) 1, μ.real {a | t < f a} := by
  rw [hf.integral_eq_integral_meas_lt (Filter.Eventually.of_forall h0)]
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero nullMeasurableSet_Ioi Ioo_subset_Ioi_self ?_
  filter_upwards with t ht
  have ht1 : 1 ≤ t := by
    by_contra h
    exact ht.2 ⟨ht.1, not_le.mp h⟩
  have hemp : {a | t < f a} = ∅ := by
    ext a
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    linarith [h1 a]
  simp [hemp]

private lemma sthp_threshold {G : Type*} [MeasurableSpace G] (μ : Measure G)
    [IsProbabilityMeasure μ] {l r : G → ℝ} (hl : Measurable l) (hr : Measurable r)
    (hl0 : ∀ x, 0 ≤ l x) (hl1 : ∀ x, l x ≤ 1) (hr0 : ∀ x, 0 ≤ r x) (hr1 : ∀ x, r x ≤ 1)
    {s : ℝ} (hlint : ∫ x, l x ∂μ = s) (hrint : ∫ x, r x ∂μ = s) :
    ∃ t ∈ Icc (0 : ℝ) 1, 2 * s ≤ μ.real {a | t < l a} + μ.real {a | 1 - t < r a} := by
  have hli : Integrable l μ := (MemLp.of_bound hl.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hl0 x)]; exact hl1 x)).integrable le_top
  have hri : Integrable r μ := (MemLp.of_bound hr.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hr0 x)]; exact hr1 x)).integrable le_top
  have hF : Measurable (fun t : ℝ => μ.real {a | t < l a}) :=
    Antitone.measurable fun t₁ t₂ h => measureReal_mono fun a ha => lt_of_le_of_lt h ha
  have hG : Measurable (fun t : ℝ => μ.real {a | t < r a}) :=
    Antitone.measurable fun t₁ t₂ h => measureReal_mono fun a ha => lt_of_le_of_lt h ha
  have hFl : ∫ t in Ioo (0 : ℝ) 1, μ.real {a | t < l a} = s := by
    rw [← sthp_layer μ hli hl0 hl1, hlint]
  have hGr : ∫ t in Ioo (0 : ℝ) 1, μ.real {a | t < r a} = s := by
    rw [← sthp_layer μ hri hr0 hr1, hrint]
  have hGsub : ∫ t in Ioo (0 : ℝ) 1, μ.real {a | 1 - t < r a} = s := by
    calc ∫ t in Ioo (0 : ℝ) 1, μ.real {a | 1 - t < r a}
      _ = ∫ t in Ioc (0 : ℝ) 1, μ.real {a | 1 - t < r a} := (integral_Ioc_eq_integral_Ioo).symm
      _ = ∫ t in (0 : ℝ)..1, μ.real {a | 1 - t < r a} :=
          (intervalIntegral.integral_of_le zero_le_one).symm
      _ = ∫ t in (0 : ℝ)..1, μ.real {a | t < r a} := by
          rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => μ.real {a | t < r a}) 1]
          norm_num
      _ = ∫ t in Ioc (0 : ℝ) 1, μ.real {a | t < r a} :=
          intervalIntegral.integral_of_le zero_le_one
      _ = ∫ t in Ioo (0 : ℝ) 1, μ.real {a | t < r a} := integral_Ioc_eq_integral_Ioo
      _ = s := hGr
  have hFi : IntegrableOn (fun t : ℝ => μ.real {a | t < l a}) (Ioo 0 1) volume :=
    (MemLp.of_bound hF.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)).integrable le_top
  have hGm : Measurable (fun t : ℝ => μ.real {a | 1 - t < r a}) :=
    hG.comp (measurable_const.sub measurable_id)
  have hGi : IntegrableOn (fun t : ℝ => μ.real {a | 1 - t < r a}) (Ioo 0 1) volume :=
    (MemLp.of_bound hGm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)).integrable le_top
  have hsum : ∫ t in Ioo (0 : ℝ) 1,
      (μ.real {a | t < l a} + μ.real {a | 1 - t < r a}) = 2 * s := by
    rw [integral_add hFi hGi, hFl, hGsub]
    ring
  by_contra h
  have hlt : ∀ t ∈ Icc (0 : ℝ) 1,
      μ.real {a | t < l a} + μ.real {a | 1 - t < r a} < 2 * s := fun t ht => by
    by_contra h2
    exact h ⟨t, ht, not_lt.mp h2⟩
  let ψ : ℝ → ℝ := fun t => 2 * s - (μ.real {a | t < l a} + μ.real {a | 1 - t < r a})
  have hψi : IntegrableOn ψ (Ioo 0 1) volume :=
    (integrableOn_const measure_Ioo_lt_top.ne).sub (hFi.add hGi)
  have hvol : (volume.restrict (Ioo (0 : ℝ) 1)).real univ = 1 := by
    rw [measureReal_restrict_apply_univ]
    simp [measureReal_def, Real.volume_Ioo]
  have hψ0 : ∫ t in Ioo (0 : ℝ) 1, ψ t = 0 := by
    show ∫ t in Ioo (0 : ℝ) 1,
      (2 * s - (μ.real {a | t < l a} + μ.real {a | 1 - t < r a})) = 0
    rw [integral_sub (f := fun _ : ℝ => 2 * s)
      (g := fun t : ℝ => μ.real {a | t < l a} + μ.real {a | 1 - t < r a})
      (integrableOn_const measure_Ioo_lt_top.ne) (hFi.add hGi), integral_const, hvol, smul_eq_mul]
    linarith [hsum]
  have hψnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] ψ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have h3 : μ.real {a | t < l a} + μ.real {a | 1 - t < r a} < 2 * s := hlt t ht'
    show 0 ≤ 2 * s - (μ.real {a | t < l a} + μ.real {a | 1 - t < r a})
    linarith
  have hψpos : 0 < ∫ t in Ioo (0 : ℝ) 1, ψ t := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hψnn hψi]
    have hsub : Ioo (0 : ℝ) 1 ⊆ Function.support ψ ∩ Ioo (0 : ℝ) 1 := by
      intro t ht
      refine ⟨?_, ht⟩
      simp only [Function.mem_support, ne_eq]
      have ht' : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
      have h3 : μ.real {a | t < l a} + μ.real {a | 1 - t < r a} < 2 * s := hlt t ht'
      show 2 * s - (μ.real {a | t < l a} + μ.real {a | 1 - t < r a}) ≠ 0
      linarith
    have hpos : 0 < volume (Ioo (0 : ℝ) 1) := by simp
    exact lt_of_lt_of_le hpos (measure_mono hsub)
  linarith

theorem Conjectures.Erdos.SmoothTriplesHaarPositiveSupportStep : (by
  classical
  exact ∀ (d : ℕ), 0 < d →
    let G := UnitAddTorus (Fin d)
    ∀ (μ : MeasureTheory.Measure G), μ.IsAddHaarMeasure → MeasureTheory.IsProbabilityMeasure μ →
    let mass := fun E : Set G => (μ E).toReal
    let conv := fun (E H : Set G) (z : G) => ∫ u,
      (if u ∈ E then (1:ℝ) else 0) * (if z-u ∈ H then (1:ℝ) else 0) ∂μ
    (∀ E H : Set G, MeasurableSet E → MeasurableSet H →
      0 < mass E → 0 < mass H →
      min 1 (mass E + mass H) ≤ mass {z | 0 < conv E H z}) →
    ∀ (s : ℝ), 1/4 < s → s < 1/3 →
    ∀ (l r c : G → ℝ), Measurable l → Measurable r → Measurable c →
    (∀ x, l x ∈ Set.Icc (0 : ℝ) 1 ∧ r x ∈ Set.Icc (0 : ℝ) 1 ∧ c x ∈ Set.Icc (0 : ℝ) 1) →
    (∫ x, l x ∂μ) = s → (∫ x, r x ∂μ) = s →
    mass {x | 0 < l x} ≤ 1-2*s → mass {x | 0 < r x} ≤ 1-2*s →
    (∫ u, (∫ v, max (l u+r v-1) 0 * c (u+v) ∂μ) ∂μ) = 0 →
    mass {x | 0 < c x} ≤ 1-2*s) := by
  classical
  intro d hd G μ hμ hprob mass conv hK s hs1 hs2 l r c hl hr hc hrange hlint hrint hlsup hrsup
    hzero
  have : μ.IsAddHaarMeasure := hμ
  have : IsProbabilityMeasure μ := hprob
  dsimp only [mass, conv] at hK hlsup hrsup ⊢
  have hl0 : ∀ x, 0 ≤ l x := fun x => (hrange x).1.1
  have hl1 : ∀ x, l x ≤ 1 := fun x => (hrange x).1.2
  have hr0 : ∀ x, 0 ≤ r x := fun x => (hrange x).2.1.1
  have hr1 : ∀ x, r x ≤ 1 := fun x => (hrange x).2.1.2
  have hc0 : ∀ x, 0 ≤ c x := fun x => (hrange x).2.2.1
  have hc1 : ∀ x, c x ≤ 1 := fun x => (hrange x).2.2.2
  obtain ⟨t, ht, htsum⟩ := sthp_threshold μ hl hr hl0 hl1 hr0 hr1 hlint hrint
  let A : Set G := {x | t < l x}
  let B : Set G := {x | 1 - t < r x}
  have hA : MeasurableSet A := hl measurableSet_Ioi
  have hB : MeasurableSet B := hr measurableSet_Ioi
  have hAle : (μ A).toReal ≤ 1 - 2 * s :=
    (measureReal_mono fun x hx => lt_of_le_of_lt ht.1 hx).trans hlsup
  have hBle : (μ B).toReal ≤ 1 - 2 * s :=
    (measureReal_mono fun x hx =>
      lt_of_le_of_lt (sub_nonneg.mpr ht.2 : 0 ≤ 1 - t) hx).trans hrsup
  have htsum' : 2 * s ≤ (μ A).toReal + (μ B).toReal := htsum
  have hApos : 0 < (μ A).toReal := by linarith [htsum', hAle, hs1]
  have hBpos : 0 < (μ B).toReal := by linarith [htsum', hBle, hs1]
  have hKneser : min 1 ((μ A).toReal + (μ B).toReal) ≤
      (μ {z | 0 < ∫ u, (if u ∈ A then (1:ℝ) else 0) * (if z - u ∈ B then (1:ℝ) else 0) ∂μ}).toReal :=
    hK A B hA hB hApos hBpos
  have h2s1 : 2 * s ≤ 1 := by linarith
  set U : Set G :=
    {z | 0 < ∫ u, (if u ∈ A then (1:ℝ) else 0) * (if z - u ∈ B then (1:ℝ) else 0) ∂μ}
  set T : Set G :=
    {z | ∫ u, (if u ∈ A then (1:ℝ) else 0) * (if z - u ∈ B then (1:ℝ) else 0) ∂μ = 0}
  set S : Set G := {x | 0 < c x}
  have hT : 2 * s ≤ (μ U).toReal := le_trans (le_min h2s1 htsum') hKneser
  let K : G × G → ℝ := fun p => max (l p.1 + r p.2 - 1) 0 * c (p.1 + p.2)
  let Ψ : G × G → ℝ := fun p => K (p.2, p.1 - p.2)
  have hKmeas : Measurable K :=
    (((hl.comp measurable_fst).add (hr.comp measurable_snd)).sub measurable_const).max
      measurable_const |>.mul (hc.comp (measurable_fst.add measurable_snd))
  have hΨmeas : Measurable Ψ := hKmeas.comp (measurable_snd.prodMk (measurable_fst.sub
    measurable_snd))
  have hΨnn : ∀ p, 0 ≤ Ψ p := fun p => by
    show 0 ≤ max (l p.2 + r (p.1 - p.2) - 1) 0 * c (p.2 + (p.1 - p.2))
    exact mul_nonneg (le_max_right _ _) (hc0 _)
  have hΨbound : ∀ p, ‖Ψ p‖ ≤ 1 := fun p => by
    show ‖max (l p.2 + r (p.1 - p.2) - 1) 0 * c (p.2 + (p.1 - p.2))‖ ≤ 1
    rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (hc0 _))]
    have hmx : max (l p.2 + r (p.1 - p.2) - 1) 0 ≤ 1 :=
      max_le (by linarith [hl1 p.2, hr1 (p.1 - p.2)]) zero_le_one
    calc max (l p.2 + r (p.1 - p.2) - 1) 0 * c (p.2 + (p.1 - p.2))
      _ ≤ 1 * 1 := mul_le_mul hmx (hc1 _) (hc0 _) zero_le_one
      _ = 1 := one_mul 1
  have hΨint : Integrable Ψ (μ.prod μ) :=
    (MemLp.of_bound hΨmeas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall hΨbound)).integrable le_top
  have hΨiter : (∫ z, ∫ u, Ψ (z, u) ∂μ ∂μ) = 0 := by
    change (∫ z, ∫ u, K (u, z - u) ∂μ ∂μ) = 0
    rw [sthp_shear μ K hΨint]
    exact hzero
  have hΨae : Ψ =ᵐ[μ.prod μ] 0 := by
    have h0 : ∫ p, Ψ p ∂(μ.prod μ) = 0 := by
      rw [integral_prod Ψ hΨint]
      exact hΨiter
    exact (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hΨnn) hΨint).mp h0
  have hΨae' : ∀ᵐ z ∂μ, ∀ᵐ u ∂μ, Ψ (z, u) = 0 := Measure.ae_ae_of_ae_prod hΨae
  have hkey : ∀ᵐ z ∂μ, 0 < c z →
      ∫ u, (if u ∈ A then (1:ℝ) else 0) * (if z - u ∈ B then (1:ℝ) else 0) ∂μ = 0 := by
    filter_upwards [hΨae'] with z hz hcz
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with u hu
    have hu' : max (l u + r (z - u) - 1) 0 * c (u + (z - u)) = 0 := hu
    have hcz' : c (u + (z - u)) ≠ 0 := by
      rw [add_sub_cancel]
      exact hcz.ne'
    have hmax : max (l u + r (z - u) - 1) 0 = 0 := (mul_eq_zero.mp hu').resolve_right hcz'
    have hle : l u + r (z - u) - 1 ≤ 0 := by
      by_contra h
      have hpos : 0 < l u + r (z - u) - 1 := not_le.mp h
      have hmx : max (l u + r (z - u) - 1) 0 = l u + r (z - u) - 1 := max_eq_left hpos.le
      linarith [hmax, hmx]
    by_cases hAu : u ∈ A
    · have hlu : t < l u := hAu
      have hBu : z - u ∉ B := by
        show ¬(1 - t < r (z - u))
        linarith
      simp [hAu, hBu]
    · simp [hAu]
  have hfun : Measurable (fun p : G × G =>
      (if p.2 ∈ A then (1:ℝ) else 0) * (if p.1 - p.2 ∈ B then (1:ℝ) else 0)) :=
    ((measurable_const.indicator hA).comp measurable_snd).mul
      ((measurable_const.indicator hB).comp (measurable_fst.sub measurable_snd))
  have hconvmeas : Measurable (fun z : G =>
      ∫ u, (if u ∈ A then (1:ℝ) else 0) * (if z - u ∈ B then (1:ℝ) else 0) ∂μ) :=
    (hfun.stronglyMeasurable.integral_prod_right').measurable
  have hUmeas : MeasurableSet U := hconvmeas (measurableSet_Ioi (a := 0))
  have hconvnn : ∀ z, 0 ≤ ∫ u, (if u ∈ A then (1:ℝ) else 0) * (if z - u ∈ B then (1:ℝ) else 0) ∂μ :=
    fun z => integral_nonneg fun u => by split_ifs <;> norm_num
  have hST : (μ S).toReal ≤ (μ T).toReal := by
    have hN0 : μ {z | ¬(0 < c z → ∫ u, (if u ∈ A then (1:ℝ) else 0) *
        (if z - u ∈ B then (1:ℝ) else 0) ∂μ = 0)} = 0 := ae_iff.mp hkey
    have hN : μ.real {z | ¬(0 < c z → ∫ u, (if u ∈ A then (1:ℝ) else 0) *
        (if z - u ∈ B then (1:ℝ) else 0) ∂μ = 0)} = 0 := by
      rw [measureReal_def, hN0, ENNReal.toReal_zero]
    have hSd : μ.real (S \ T) = 0 := by
      refine measureReal_mono_null ?_ hN
      intro z ⟨hzS, hzT⟩
      show ¬(0 < c z → ∫ u, (if u ∈ A then (1:ℝ) else 0) *
        (if z - u ∈ B then (1:ℝ) else 0) ∂μ = 0)
      have h1 : 0 < c z := hzS
      intro h
      have h2 : ∫ u, (if u ∈ A then (1:ℝ) else 0) *
        (if z - u ∈ B then (1:ℝ) else 0) ∂μ = 0 := h h1
      exact hzT h2
    have hsub : μ.real (S ∩ T) ≤ μ.real T := measureReal_mono inter_subset_right
    calc μ.real S ≤ μ.real (S ∩ T) + μ.real (S \ T) := by
          have hle : μ.real ((S ∩ T) ∪ (S \ T)) ≤ μ.real (S ∩ T) + μ.real (S \ T) :=
            measureReal_union_le (S ∩ T) (S \ T)
          have hu : (S ∩ T) ∪ (S \ T) = S := inter_union_sdiff S T
          rwa [hu] at hle
      _ ≤ μ.real T := by linarith [hsub, hSd]
  have hTle : (μ T).toReal ≤ 1 - (μ U).toReal := by
    have h1 : (μ T).toReal ≤ (μ Uᶜ).toReal := by
      refine measureReal_mono fun z hz => ?_
      show z ∈ Uᶜ
      show ¬(0 < ∫ u, (if u ∈ A then (1:ℝ) else 0) * (if z - u ∈ B then (1:ℝ) else 0) ∂μ)
      have hz' : ∫ u, (if u ∈ A then (1:ℝ) else 0) *
        (if z - u ∈ B then (1:ℝ) else 0) ∂μ = 0 := hz
      intro h
      linarith
    have h2 : (μ U).toReal + (μ Uᶜ).toReal = (μ univ).toReal :=
      measureReal_add_measureReal_compl hUmeas
    have h3 : (μ univ).toReal = 1 := by simp
    linarith
  calc (μ {x | 0 < c x}).toReal = (μ S).toReal := rfl
    _ ≤ (μ T).toReal := hST
    _ ≤ 1 - (μ U).toReal := hTle
    _ ≤ 1 - 2 * s := by linarith [hT]
