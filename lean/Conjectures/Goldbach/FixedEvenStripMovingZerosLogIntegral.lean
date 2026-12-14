import Mathlib

open Set Filter Metric MeasureTheory Topology

namespace StripLog

private noncomputable def loss (u : ℝ) : ℝ := max 0 (-Real.log u)

private lemma loss_nn (u : ℝ) : 0 ≤ loss u := le_max_left _ _

private lemma loss_int : Integrable loss := by
  have hi : IntegrableOn Real.log (Icc (-1 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
      intervalIntegral.intervalIntegrable_log'
  have hj : IntegrableOn loss (Icc (-1 : ℝ) 1) := by
    exact (integrableOn_const (by simp : volume (Icc (-1 : ℝ) 1) ≠ ⊤) (C := (0 : ℝ))).sup hi.neg
  have he : (Icc (-1 : ℝ) 1).indicator loss = loss := by
    ext t
    by_cases ht : t ∈ Icc (-1 : ℝ) 1
    · exact indicator_of_mem ht _
    rw [indicator_of_notMem ht]
    have h : 1 ≤ |t| := le_of_not_ge fun h => ht (abs_le.mp h)
    have hn := Real.log_nonneg h
    rw [Real.log_abs] at hn
    exact (max_eq_left (neg_nonpos.mpr hn)).symm
  rwa [← he, integrable_indicator_iff measurableSet_Icc]

private def Bound (a b : ℝ) (z : ℝ → ℂ) (s : Set ℝ) (f : ℂ → ℂ) (C : ℝ) : Prop :=
  ∃ (E : Set ℝ) (g : ℝ → ℝ), E.Finite ∧ IntegrableOn g (Icc a b) ∧
    (∀ t, 0 ≤ g t) ∧ (∫ t in Icc a b, g t) ≤ C ∧
    ∀ t ∈ s, t ∉ E → f (z t) ≠ 0 ∧ loss ‖f (z t)‖ ≤ g t

private lemma factor {a b : ℝ} {z : ℝ → ℂ} (hz : ∀ t, (z t).im = t)
    {s : Set ℝ} {f : ℂ → ℂ} {C : ℝ} {w : ℂ} (hw : f w = 0)
    (h : Bound a b z s (dslope f w) C) :
    Bound a b z s f (C + ∫ t, loss t) := by
  obtain ⟨E, g, hE, hg, hg0, hC, h⟩ := h
  have hi := loss_int.comp_sub_right w.im
  refine ⟨insert w.im E, fun t => g t + loss (t - w.im), hE.insert _,
    hg.add hi.integrableOn, fun t => add_nonneg (hg0 _) (loss_nn _), ?_, ?_⟩
  · rw [integral_add hg hi.integrableOn]
    apply add_le_add hC
    exact (setIntegral_le_integral hi (Eventually.of_forall fun t => loss_nn _)).trans_eq
      (integral_sub_right_eq_self loss w.im)
  intro t ht hte
  obtain ⟨hne, hl⟩ := h t ht (fun h => hte (mem_insert_of_mem _ h))
  have ht0 : t - w.im ≠ 0 := sub_ne_zero.mpr fun he => hte (Or.inl he)
  have hle : |t - w.im| ≤ ‖z t - w‖ := by
    simpa only [Complex.sub_im, hz] using Complex.abs_im_le_norm (z t - w)
  have hpos := lt_of_lt_of_le (abs_pos.mpr ht0) hle
  have he : f (z t) = (z t - w) * dslope f w (z t) := by
    simpa [hw, smul_eq_mul] using (sub_smul_dslope f w (z t)).symm
  rw [he]
  refine ⟨mul_ne_zero (norm_pos_iff.mp hpos) hne,
    max_le (add_nonneg (hg0 _) (loss_nn _)) ?_⟩
  rw [norm_mul, Real.log_mul hpos.ne' (norm_ne_zero_iff.mpr hne)]
  have hlog := Real.log_le_log (abs_pos.mpr ht0) hle
  rw [Real.log_abs] at hlog
  have h₁ := (le_max_right 0 _).trans hl
  have h₂ : -Real.log (t - w.im) ≤ loss (t - w.im) := le_max_right _ _
  linarith


private lemma diskMax {c : ℂ} {R B : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (closedBall c R))
    (h : ∀ u ∈ sphere c R, ‖f u‖ ≤ B) {u : ℂ} (hu : u ∈ closedBall c R) :
    ‖f u‖ ≤ B := by
  rw [← closure_ball c hR.ne'] at hf hu
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hf.diffContOnCl _ hu
  rwa [frontier_ball c hR.ne']

private lemma diskMin {c : ℂ} {R d : ℝ} (hR : 0 < R) (hd : 0 < d) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (closedBall c R))
    (hn : ∀ u ∈ closedBall c R, f u ≠ 0)
    (h : ∀ u ∈ sphere c R, d ≤ ‖f u‖) {u : ℂ} (hu : u ∈ closedBall c R) :
    d ≤ ‖f u‖ := by
  apply (inv_le_inv₀ (norm_pos_iff.mpr (hn u hu)) hd).mp
  rw [← norm_inv]
  refine diskMax hR (hf.inv hn) ?_ hu
  intro v hv
  rw [Pi.inv_apply, norm_inv]
  exact (inv_le_inv₀ (hd.trans_le (h v hv)) hd).mpr (h v hv)

private noncomputable def baseCost (a b d : ℝ) : ℝ := ∫ _t in Icc a b, loss d

private lemma zeroFree {a b : ℝ} {z : ℝ → ℂ} {c : ℂ} {r d : ℝ}
    (hr : 0 < r) (hd : 0 < d) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (closedBall c (8*r)))
    (hn : ∀ u ∈ closedBall c (8*r), f u ≠ 0)
    (h : ∀ u ∈ sphere c (8*r), d ≤ ‖f u‖) :
    Bound a b z (z ⁻¹' closedBall c (8*r)) f (baseCost a b d) := by
  refine ⟨∅, fun _ => loss d, finite_empty, integrableOn_const ?_, fun _ => loss_nn _,
    le_rfl, fun t ht _ => ⟨hn _ ht, ?_⟩⟩
  · simp
  · exact max_le_max le_rfl (neg_le_neg (Real.log_le_log hd
      (diskMin (by positivity) hd hf hn h ht)))

private lemma enlarge {a b : ℝ} {z : ℝ → ℂ} {s : Set ℝ} {f : ℂ → ℂ} {C D : ℝ}
    (h : Bound a b z s f C) (hle : C ≤ D) : Bound a b z s f D := by
  obtain ⟨E,g,hE,hg,hg0,hC,H⟩ := h
  exact ⟨E,g,hE,hg,hg0,hC.trans hle,H⟩

private lemma diskBound (a b : ℝ) {z : ℝ → ℂ} (hz : ∀ t, (z t).im = t)
    {c y : ℂ} {r : ℝ} (hr : 0 < r) (hy : dist y c = r)
    (k : ℕ) (M d : ℝ) (hd : 0 < d) :
    ∃ C : ℝ, ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (closedBall c (8*r)) →
      (∀ u ∈ sphere c (8*r), ‖f u‖ ≤ M) →
      (∀ u ∈ closedBall c (8*r), r ≤ dist u c → d ≤ ‖f u‖) →
      M < 2 ^ k * ‖f y‖ → Bound a b z (z ⁻¹' closedBall c (8*r)) f C := by
  have hR : 0 < 8*r := by positivity
  have hy' : y ∈ closedBall c (8*r) := mem_closedBall.mpr (by linarith)
  induction k generalizing M d with
  | zero =>
    refine ⟨0, fun f hf hu _ hk => ?_⟩
    rw [pow_zero, one_mul] at hk
    exact False.elim (hk.not_ge (diskMax hR hf hu hy'))
  | succ k ih =>
    obtain ⟨C,hC⟩ := ih (M / (4*r)) (d / (10*r)) (by positivity)
    refine ⟨max (baseCost a b d) (C + ∫ t, loss t), fun f hf hu hl hk => ?_⟩
    by_cases hn : ∀ u ∈ closedBall c (8*r), f u ≠ 0
    · refine enlarge (zeroFree hr hd hf hn ?_) (le_max_left _ _)
      intro u hw
      have he := mem_sphere.mp hw
      exact hl u (mem_closedBall.mpr he.le) (by linarith)
    push Not at hn
    obtain ⟨w, hw, hw0⟩ := hn
    have hw' : dist w c < r := by
      by_contra! h
      have h' := hl w hw h
      rw [hw0, norm_zero] at h'
      exact hd.not_ge h'
    have hnorm (u : ℂ) : ‖f u‖ = dist u w * ‖dslope f w u‖ := by
      rw [dist_eq_norm, ← norm_mul]
      congr 1
      simpa [smul_eq_mul, hw0] using (sub_smul_dslope f w u).symm
    refine enlarge (factor hz hw0 (hC (dslope f w) ?_ ?_ ?_ ?_)) (le_max_right _ _)
    · exact (Complex.differentiableOn_dslope
        (closedBall_mem_nhds_of_mem (mem_ball.mpr (by linarith : dist w c < 8*r)))).mpr hf
    · intro u hu'
      have hdist : 4*r ≤ dist u w := by
        linarith [dist_triangle u w c, mem_sphere.mp hu']
      rw [le_div_iff₀ (by positivity : 0 < 4*r), mul_comm]
      calc
        _ ≤ dist u w * ‖dslope f w u‖ := mul_le_mul_of_nonneg_right hdist (norm_nonneg _)
        _ ≤ M := (hnorm u).symm.le.trans (hu u hu')
    · intro u hu' hru
      have hdist : dist u w ≤ 10*r := by
        linarith [dist_triangle_right u w c, mem_closedBall.mp hu']
      rw [div_le_iff₀ (by positivity : 0 < 10*r), mul_comm]
      calc
        d ≤ ‖f u‖ := hl u hu' hru
        _ = _ := hnorm u
        _ ≤ _ := mul_le_mul_of_nonneg_right hdist (norm_nonneg _)
    · have hdist : dist y w ≤ 2*r := by linarith [dist_triangle_right y w c]
      rw [div_lt_iff₀ (by positivity : 0 < 4*r)]
      rw [pow_succ, hnorm y] at hk
      apply hk.trans_le
      calc
        _ ≤ 2 ^ k * 2 * (2*r * ‖dslope f w y‖) := by gcongr
        _ = _ := by ring

private def Good (a b : ℝ) (z : ℝ → ℂ) (F : ℕ → ℂ → ℂ) (s : Set ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ n in atTop, Bound a b z s (F n) C

private lemma localBound (a b : ℝ) {z : ℝ → ℂ} (hz : ∀ t, (z t).im = t)
    {U : Set ℂ} {f : ℂ → ℂ} {F : ℕ → ℂ → ℂ}
    (ho : IsOpen U) (hc : IsConnected U) (hf : DifferentiableOn ℂ f U)
    (hne : ∃ w ∈ U, f w ≠ 0) (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    (ht : TendstoLocallyUniformlyOn F f atTop U) {c : ℂ} (hcU : c ∈ U) :
    ∃ R > 0, Good a b z F (z ⁻¹' closedBall c R) := by
  have ha := hf.analyticOnNhd ho
  have hn : ∀ᶠ u in 𝓝[≠] c, f u ≠ 0 := by
    refine ((ha c hcU).eventually_eq_zero_or_eventually_ne_zero).resolve_left ?_
    intro he
    obtain ⟨w, hw, hw'⟩ := hne
    exact hw' (ha.eqOn_of_preconnected_of_eventuallyEq
      (g := fun _ => 0) analyticOnNhd_const hc.isPreconnected hcU he hw)
  obtain ⟨ε, hε, hmem⟩ := Metric.mem_nhdsWithin_iff.mp
    (hn.and (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hcU)))
  let r := ε / 10
  have hr : 0 < r := by unfold r; positivity
  have hR : 0 < 8*r := by positivity
  have hsub : closedBall c (8*r) ⊆ U := by
    intro u hu
    by_cases he : u = c
    · exact he.symm ▸ hcU
    exact (hmem (a := u) ⟨mem_ball.mpr ((mem_closedBall.mp hu).trans_lt
      (by unfold r; linarith)), he⟩).2
  obtain ⟨y, hy⟩ := NormedSpace.sphere_nonempty (x := c) |>.mpr hr.le
  rw [mem_sphere] at hy
  let A := closedBall c (8*r) \ ball c r
  have hyA : y ∈ A := ⟨mem_closedBall.mpr (by linarith), fun h => hy.not_lt (mem_ball.mp h)⟩
  have hA : IsCompact A := (isCompact_closedBall _ _).diff isOpen_ball
  obtain ⟨v,hv,hmin⟩ := hA.exists_isMinOn ⟨y,hyA⟩
    (hf.continuousOn.norm.mono (sdiff_subset.trans hsub))
  have hv0 : f v ≠ 0 := by
    have hvne : v ≠ c := fun h => hv.2 (h.symm ▸ mem_ball_self hr)
    exact (hmem (a := v) ⟨mem_ball.mpr ((mem_closedBall.mp hv.1).trans_lt
      (by unfold r; linarith)), hvne⟩).1
  let d := ‖f v‖ / 2
  have hd : 0 < d := half_pos (norm_pos_iff.mpr hv0)
  obtain ⟨B,hB⟩ := (isCompact_closedBall c (8*r)).exists_bound_of_continuousOn
    (hf.continuousOn.mono hsub)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((B+d)/d) (by norm_num : (1:ℝ) < 2)
  obtain ⟨C,hC⟩ := diskBound a b hz hr hy k (B+d) d hd
  refine ⟨8*r, hR, C, ?_⟩
  have hconv := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_closedBall c (8*r))).mp (ht.mono hsub)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv d hd] with n hn'
  have hnorm (u : ℂ) (hu : u ∈ closedBall c (8*r)) :
      |‖f u‖ - ‖F n u‖| < d := by
    exact (abs_norm_sub_norm_le _ _).trans_lt (by rw [← dist_eq_norm]; exact hn' u hu)
  have hl (u : ℂ) (hu : u ∈ A) : d ≤ ‖F n u‖ := by
    have hm : ‖f v‖ ≤ ‖f u‖ := hmin hu
    have hh := (abs_lt.mp (hnorm u hu.1)).2
    unfold d at *
    linarith
  apply hC _ ((hF n).mono hsub)
  · intro u hu
    have hu' := mem_closedBall.mpr (mem_sphere.mp hu).le
    linarith [(abs_lt.mp (hnorm u hu')).1, hB u hu']
  · exact fun u hu he => hl u ⟨hu, fun h => he.not_gt (mem_ball.mp h)⟩
  · exact ((div_lt_iff₀ hd).mp hk).trans_le
      (mul_le_mul_of_nonneg_left (hl y hyA) (by positivity))

private lemma compactBound {a b : ℝ} {z : ℝ → ℂ} {F : ℕ → ℂ → ℂ}
    (h : ∀ x ∈ Icc a b, ∃ s ∈ 𝓝[Icc a b] x, Good a b z F s) :
    Good a b z F (Icc a b) := by
  apply isCompact_Icc.induction_on (p := Good a b z F) _ _ _ h
  · refine ⟨0, Eventually.of_forall fun n => ⟨∅, fun _ => 0, finite_empty, ?_,
      fun _ => le_rfl, ?_, ?_⟩⟩
    · exact integrable_zero _ _ _
    · simp
    · simp
  · rintro s t hst ⟨C,hC⟩
    refine ⟨C, hC.mono ?_⟩
    rintro n ⟨E,g,hE,hg,hg0,hgC,H⟩
    exact ⟨E,g,hE,hg,hg0,hgC, fun u hu => H u (hst hu)⟩
  · rintro s t ⟨C,hC⟩ ⟨D,hD⟩
    refine ⟨C+D, ?_⟩
    filter_upwards [hC, hD] with n hs ht
    obtain ⟨E,g,hE,hg,hg0,hgC,H⟩ := hs
    obtain ⟨E',g',hE',hg',hg0',hgD,H'⟩ := ht
    refine ⟨E ∪ E', fun u => g u + g' u, hE.union hE', hg.add hg',
      fun u => add_nonneg (hg0 u) (hg0' u), ?_, ?_⟩
    · rw [integral_add hg hg']
      exact add_le_add hgC hgD
    · intro u hu he
      rcases hu with hu | hu
      · obtain ⟨h₁,h₂⟩ := H u hu (fun h => he (Or.inl h))
        exact ⟨h₁,h₂.trans (le_add_of_nonneg_right (hg0' u))⟩
      · obtain ⟨h₁,h₂⟩ := H' u hu (fun h => he (Or.inr h))
        exact ⟨h₁,h₂.trans (le_add_of_nonneg_left (hg0 u))⟩

private lemma finish {a b : ℝ} {z : ℝ → ℂ} {f : ℂ → ℂ} {C : ℝ}
    (h : Bound a b z (Icc a b) f C) (hf : ContinuousOn (fun t => f (z t)) (Icc a b)) :
    {t | t ∈ Icc a b ∧ f (z t) = 0}.Finite ∧
    IntegrableOn (fun t => loss ‖f (z t)‖) (Icc a b) ∧
    (∫ t in Icc a b, loss ‖f (z t)‖) ≤ max 0 C := by
  obtain ⟨E,g,hE,hg,_,hgC,H⟩ := h
  refine ⟨hE.subset ?_, ?_⟩
  · rintro t ⟨ht,he⟩
    exact by_contra fun hn => (H t ht hn).1 he
  have ha : ∀ᵐ t ∂volume.restrict (Icc a b), t ∉ E := by
    rw [ae_iff]
    simpa using hE.measure_zero (volume.restrict (Icc a b))
  have hle : ∀ᵐ t ∂volume.restrict (Icc a b), loss ‖f (z t)‖ ≤ g t := by
    filter_upwards [ha, ae_restrict_mem measurableSet_Icc] with t hn ht
    exact (H t ht hn).2
  have hm : AEMeasurable (fun t => loss ‖f (z t)‖) (volume.restrict (Icc a b)) := by
    have hme := hf.norm.aestronglyMeasurable (μ := volume) measurableSet_Icc
    exact (aemeasurable_const (b := (0:ℝ))).sup
      (Real.measurable_log.comp_aemeasurable hme.aemeasurable).neg
  have hi : IntegrableOn (fun t => loss ‖f (z t)‖) (Icc a b) := by
    apply Integrable.mono' hg hm.aestronglyMeasurable
    filter_upwards [hle] with t ht
    rwa [Real.norm_of_nonneg (loss_nn _)]
  exact ⟨hi, (integral_mono_ae hi hg hle).trans (hgC.trans (le_max_right _ _))⟩

end StripLog

open StripLog

theorem Conjectures.Goldbach.FixedEvenStripMovingZerosLogIntegral : (by
  classical
  exact ∀ (U : Set ℂ) (x a b : ℝ) (f : ℂ → ℂ) (F : ℕ → ℂ → ℂ),
    IsOpen U → IsConnected U → a < b →
    let z := fun t : ℝ => (x : ℂ) + Complex.I * t
    (∀ t ∈ Set.Icc a b, z t ∈ U) →
    DifferentiableOn ℂ f U → (∃ w ∈ U, f w ≠ 0) →
    (∀ n, DifferentiableOn ℂ (F n) U) →
    TendstoLocallyUniformlyOn F f Filter.atTop U →
    ∃ (C : ℝ) (n₀ : ℕ), 0 ≤ C ∧ ∀ n ≥ n₀,
      let m := fun t : ℝ => max 0 (-Real.log ‖F n (z t)‖)
      Set.Finite {t : ℝ | t ∈ Set.Icc a b ∧ F n (z t) = 0} ∧
      MeasureTheory.IntegrableOn m (Set.Icc a b) ∧
      (∫ t in Set.Icc a b, m t) ≤ C) := by
  intro U x a b f F ho hc _ z hzu hf hne hF ht
  have hz : ∀ t, (z t).im = t := by intro t; simp [z]
  have hzc : Continuous z := by unfold z; fun_prop
  have h : Good a b z F (Icc a b) := by
    apply compactBound
    intro t ht'
    obtain ⟨R,hR,H⟩ := localBound a b hz ho hc hf hne hF ht (hzu t ht')
    exact ⟨_, mem_nhdsWithin_of_mem_nhds
      (hzc.continuousAt.preimage_mem_nhds (closedBall_mem_nhds _ hR)), H⟩
  obtain ⟨C,hC⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.1 hC
  refine ⟨max 0 C, N, le_max_left _ _, fun n hn => ?_⟩
  exact finish (hN n hn) ((hF n).continuousOn.comp hzc.continuousOn hzu)
