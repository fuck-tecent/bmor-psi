import Mathlib

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology

namespace TfcV2S1

lemma w_nonneg {a b q z : ℝ} (ha : 0 < a) (hb : 2 ≤ b) (hq : 0 < q) (hz : 0 ≤ z) :
    0 ≤ a / 2 * z ^ (a - 1) + b / q * z ^ (b - 1) := by
  have h1 : 0 ≤ z ^ (a - 1) := Real.rpow_nonneg hz _
  have h2 : 0 ≤ z ^ (b - 1) := Real.rpow_nonneg hz _
  positivity

lemma phi_nonneg {a b q z : ℝ} (hq : 0 < q) (hz : 0 ≤ z) :
    0 ≤ z ^ a / 2 + z ^ b / q := by
  have h1 : 0 ≤ z ^ a := Real.rpow_nonneg hz _
  have h2 : 0 ≤ z ^ b := Real.rpow_nonneg hz _
  positivity

lemma phi_zero {a b q : ℝ} (ha : 0 < a) (hb : 2 ≤ b) :
    (0 : ℝ) ^ a / 2 + (0 : ℝ) ^ b / q = 0 := by
  rw [Real.zero_rpow ha.ne', Real.zero_rpow (by linarith)]
  ring

lemma hasDerivAt_phi {a b q z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun t : ℝ => t ^ a / 2 + t ^ b / q)
      (a / 2 * z ^ (a - 1) + b / q * z ^ (b - 1)) z := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ a) (a * z ^ (a - 1)) z :=
    Real.hasDerivAt_rpow_const (Or.inl hz.ne')
  have h2 : HasDerivAt (fun t : ℝ => t ^ b) (b * z ^ (b - 1)) z :=
    Real.hasDerivAt_rpow_const (Or.inl hz.ne')
  have h1' := h1.div_const 2
  have h2' := h2.div_const q
  convert h1'.add h2' using 1
  ring

lemma measurable_w (a b q : ℝ) :
    Measurable (fun z : ℝ => a / 2 * z ^ (a - 1) + b / q * z ^ (b - 1)) := by
  fun_prop

lemma measurable_phi (a b q : ℝ) :
    Measurable (fun z : ℝ => z ^ a / 2 + z ^ b / q) := by
  fun_prop

lemma lintegral_w_Ioo {a b q y : ℝ} (ha : 0 < a) (hb : 2 ≤ b) (hq : 0 < q) (hy : 0 ≤ y) :
    ∫⁻ z in Ioo 0 y, ENNReal.ofReal (a / 2 * z ^ (a - 1) + b / q * z ^ (b - 1)) =
      ENNReal.ofReal (y ^ a / 2 + y ^ b / q) := by
  let φ : ℝ → ℝ := fun z => z ^ a / 2 + z ^ b / q
  let w : ℝ → ℝ := fun z => a / 2 * z ^ (a - 1) + b / q * z ^ (b - 1)
  rcases eq_or_lt_of_le hy with rfl | hypos
  · simp [phi_zero ha hb]
  · let δ : ℕ → ℝ := fun n => y / ((n : ℝ) + 2)
    have hδ_pos : ∀ n, 0 < δ n := fun n => by
      dsimp [δ]; positivity
    have hδ_lt : ∀ n, δ n < y := fun n => by
      dsimp [δ]
      exact div_lt_self hypos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hδ_anti : Antitone δ := by
      intro m n hmn
      dsimp [δ]
      exact div_le_div_of_nonneg_left hypos.le (by positivity) (by gcongr)
    have hδ_tendsto : Tendsto δ atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop h1
    have hmono : Monotone (fun n => Ioo (δ n) y) := by
      intro m n hmn z hz
      exact ⟨(hδ_anti hmn).trans_lt hz.1, hz.2⟩
    have hind_eq : (Ioo 0 y).indicator (fun z => ENNReal.ofReal (w z)) =
        fun z => ⨆ n : ℕ, (Ioo (δ n) y).indicator (fun z => ENNReal.ofReal (w z)) z := by
      ext z
      by_cases hz : z ∈ Ioo 0 y
      · rw [indicator_of_mem hz]
        apply le_antisymm
        · obtain ⟨n, hn⟩ := (hδ_tendsto.eventually (gt_mem_nhds hz.1)).exists
          have hmem : z ∈ Ioo (δ n) y := ⟨hn, hz.2⟩
          exact le_iSup_of_le n (by rw [indicator_of_mem hmem])
        · exact iSup_le fun n => by
            by_cases hmem : z ∈ Ioo (δ n) y
            · rw [indicator_of_mem hmem]
            · rw [indicator_of_notMem hmem]; exact bot_le
      · rw [indicator_of_notMem hz]
        symm
        apply le_antisymm _ bot_le
        exact iSup_le fun n => by
          have hnot : z ∉ Ioo (δ n) y := fun hmem => hz ⟨(hδ_pos n).trans hmem.1, hmem.2⟩
          rw [indicator_of_notMem hnot]; exact le_rfl
    have hstep : ∀ n : ℕ,
        ∫⁻ z in Ioo (δ n) y, ENNReal.ofReal (w z) = ENNReal.ofReal (φ y - φ (δ n)) := by
      intro n
      have hcont : ContinuousOn w (Icc (δ n) y) := by
        intro z hz
        have hzpos : 0 < z := (hδ_pos n).trans_le hz.1
        have h1 : ContinuousAt (fun t : ℝ => t ^ (a - 1)) z :=
          Real.continuousAt_rpow_const z (a - 1) (Or.inl hzpos.ne')
        have h2 : ContinuousAt (fun t : ℝ => t ^ (b - 1)) z :=
          Real.continuousAt_rpow_const z (b - 1) (Or.inl hzpos.ne')
        exact (((continuousAt_const.mul h1).add (continuousAt_const.mul h2))).continuousWithinAt
      have hint : IntervalIntegrable w volume (δ n) y :=
        hcont.intervalIntegrable_of_Icc (hδ_lt n).le
      have hftc : ∫ z in δ n..y, w z = φ y - φ (δ n) := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hint
        intro z hz
        rw [uIcc_of_le (hδ_lt n).le] at hz
        exact hasDerivAt_phi ((hδ_pos n).trans_le hz.1)
      have hnn : ∀ z ∈ Ioc (δ n) y, 0 ≤ w z := fun z hz =>
        w_nonneg ha hb hq ((hδ_pos n).trans hz.1).le
      have hio : ∫⁻ z in Ioo (δ n) y, ENNReal.ofReal (w z) =
          ∫⁻ z in Ioc (δ n) y, ENNReal.ofReal (w z) := by
        rw [MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
      rw [hio, ← ofReal_integral_eq_lintegral_ofReal (hint.1)
        (ae_restrict_of_forall_mem measurableSet_Ioc hnn)]
      rw [← intervalIntegral.integral_of_le (hδ_lt n).le, hftc]
    have hmeas_ind : ∀ n : ℕ, Measurable ((Ioo (δ n) y).indicator (fun z => ENNReal.ofReal (w z))) :=
      fun n => (ENNReal.measurable_ofReal.comp (measurable_w a b q)).indicator measurableSet_Ioo
    have hmono_ind : Monotone (fun n => (Ioo (δ n) y).indicator (fun z => ENNReal.ofReal (w z))) := by
      intro m n hmn z
      dsimp only
      by_cases hmem : z ∈ Ioo (δ m) y
      · rw [indicator_of_mem hmem, indicator_of_mem (hmono hmn hmem)]
      · rw [indicator_of_notMem hmem]; exact bot_le
    have hsup : ∫⁻ z in Ioo 0 y, ENNReal.ofReal (w z) =
        ⨆ n : ℕ, ∫⁻ z in Ioo (δ n) y, ENNReal.ofReal (w z) := by
      rw [← lintegral_indicator measurableSet_Ioo, hind_eq, lintegral_iSup hmeas_ind hmono_ind]
      congr 1; ext n
      rw [lintegral_indicator measurableSet_Ioo]
    have hlim : Tendsto (fun n => ∫⁻ z in Ioo (δ n) y, ENNReal.ofReal (w z)) atTop
        (nhds (∫⁻ z in Ioo 0 y, ENNReal.ofReal (w z))) := by
      rw [hsup]
      exact tendsto_atTop_iSup (fun m n hmn => lintegral_mono_set (hmono hmn))
    have hlim2 : Tendsto (fun n => ENNReal.ofReal (φ y - φ (δ n))) atTop
        (nhds (ENNReal.ofReal (φ y))) := by
      have hφ0 : Tendsto (fun n => φ (δ n)) atTop (nhds 0) := by
        have h1 : Tendsto (fun n => (δ n) ^ a) atTop (nhds ((0 : ℝ) ^ a)) :=
          (Real.continuous_rpow_const ha.le).continuousAt.tendsto.comp hδ_tendsto
        have h2 : Tendsto (fun n => (δ n) ^ b) atTop (nhds ((0 : ℝ) ^ b)) :=
          (Real.continuous_rpow_const (by linarith)).continuousAt.tendsto.comp hδ_tendsto
        have h3 := (h1.div_const 2).add (h2.div_const q)
        rwa [phi_zero ha hb] at h3
      have hsub : Tendsto (fun n => φ y - φ (δ n)) atTop (nhds (φ y)) := by
        simpa using tendsto_const_nhds.sub hφ0
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsub
    simp_rw [hstep] at hlim
    exact tendsto_nhds_unique hlim hlim2

lemma lintegral_min_eq (y z : ℝ) :
    ∫⁻ t in Ioo 0 z, (if t < y then (1 : ℝ≥0∞) else 0) = ENNReal.ofReal (min y z) := by
  have heq : (fun t : ℝ => if t < y then (1 : ℝ≥0∞) else 0) =
      Set.indicator (Iio y) (fun _ => (1 : ℝ≥0∞)) := by
    ext t; simp [Set.indicator]
  rw [heq, lintegral_indicator measurableSet_Iio, lintegral_const, one_mul,
    Measure.restrict_restrict measurableSet_Iio, Measure.restrict_apply_univ]
  have hinter : Iio y ∩ Ioo 0 z = Ioo 0 (min y z) := by
    ext t; simp only [mem_inter_iff, mem_Iio, mem_Ioo, lt_min_iff]; tauto
  rw [hinter, Real.volume_Ioo, sub_zero]

end TfcV2S1

theorem Conjectures.Tfc.V2S1 : (by
    classical
    exact ∀ (N : ℕ), 0 < N →
      let X := EuclideanSpace ℝ (Fin N)
      let μ : MeasureTheory.Measure X := MeasureTheory.volume
      let m : MeasureTheory.Measure ℝ := MeasureTheory.volume
      ∀ (ρ : X → ℝ) (B R a b q : ℝ), Measurable ρ → 0 < B → 0 < R →
        0 < a → a < 1 → 2 ≤ b → 0 < q →
        (∀ x, 0 ≤ ρ x ∧ ρ x ≤ B ∧ (R < ‖x‖ → ρ x = 0)) →
        (∀ z : ℝ, 0 ≤ z → z < B → 0 < μ {x | z < ρ x}) →
        let H := fun z : ℝ => MeasureTheory.integral μ (fun x => min (ρ x) z)
        let M := MeasureTheory.integral μ ρ
        let φ := fun z : ℝ => z^a/2 + z^b/q
        let w := fun z : ℝ => a/2*z^(a-1) + b/q*z^(b-1)
        ∀ h : ℝ → ℝ, ContinuousOn h (Set.Icc 0 M) →
          (∀ s ∈ Set.Icc 0 M, h s ∈ Set.Icc 0 B ∧ H (h s) = s) →
          let layer := fun z : ℝ => w z * (μ {x | z < ρ x}).toReal
          let ht := fun s : ℝ => w (h s)
          MeasureTheory.IntegrableOn layer (Set.Ioo 0 B) m ∧
          MeasureTheory.IntegrableOn ht (Set.Ioo 0 M) m ∧
          MeasureTheory.integral μ (fun x => φ (ρ x)) =
            MeasureTheory.integral (m.restrict (Set.Ioo 0 B)) layer ∧
          MeasureTheory.integral (m.restrict (Set.Ioo 0 B)) layer =
            MeasureTheory.integral (m.restrict (Set.Ioo 0 M)) ht) := by
  classical
  intro N hN
  dsimp only
  set X := EuclideanSpace ℝ (Fin N)
  set μ : Measure X := volume
  set m : Measure ℝ := volume
  intro ρ B R a b q hρ hB hR ha ha1 hb hq hρ_prop hpos
  set H : ℝ → ℝ := fun z => ∫ x, min (ρ x) z ∂μ
  set M : ℝ := ∫ x, ρ x ∂μ
  set φ : ℝ → ℝ := fun z => z ^ a / 2 + z ^ b / q
  set w : ℝ → ℝ := fun z => a / 2 * z ^ (a - 1) + b / q * z ^ (b - 1)
  intro h hh_cont hh_inv
  set layer : ℝ → ℝ := fun z => w z * (μ {x | z < ρ x}).toReal
  set ht : ℝ → ℝ := fun s => w (h s)
  let F : ℝ → ℝ≥0∞ := fun z => μ {x | z < ρ x}
  have hball_lt_top : μ (Metric.closedBall (0 : X) R) < ⊤ :=
    (isCompact_closedBall (0 : X) R).measure_lt_top
  have hF_subset : ∀ z : ℝ, 0 ≤ z → {x : X | z < ρ x} ⊆ Metric.closedBall (0 : X) R := by
    intro z hz x hx
    simp only [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt
    push Not at hlt
    have h0 : ρ x = 0 := (hρ_prop x).2.2 hlt
    linarith [show z < ρ x from hx]
  have hF_lt_top : ∀ z : ℝ, 0 ≤ z → F z < ⊤ := fun z hz =>
    (measure_mono (hF_subset z hz)).trans_lt hball_lt_top
  have hF_anti : Antitone F := by
    intro z₁ z₂ hz
    exact measure_mono fun x hx => lt_of_le_of_lt hz hx
  have hF_meas : Measurable F := hF_anti.measurable
  -- Part 1 & 3: Layer-cake for φ ∘ ρ
  have hφρ_lintegral : ∫⁻ x, ENNReal.ofReal (φ (ρ x)) ∂μ =
      ∫⁻ z in Ioo 0 B, ENNReal.ofReal (layer z) ∂m := by
    have hpt : ∀ x : X, ENNReal.ofReal (φ (ρ x)) =
        ∫⁻ z in Ioo 0 B, (if z < ρ x then ENNReal.ofReal (w z) else 0) ∂m := by
      intro x
      have hx0 : 0 ≤ ρ x := (hρ_prop x).1
      have hxB : ρ x ≤ B := (hρ_prop x).2.1
      rw [← TfcV2S1.lintegral_w_Ioo ha hb hq hx0]
      have heq : (fun z : ℝ => if z < ρ x then ENNReal.ofReal (w z) else 0) =
          (Iio (ρ x)).indicator (fun z => ENNReal.ofReal (w z)) := by
        ext z; simp [Set.indicator]
      rw [heq, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
      have hinter : Iio (ρ x) ∩ Ioo 0 B = Ioo 0 (ρ x) := by
        ext z; simp only [mem_inter_iff, mem_Iio, mem_Ioo]; constructor
        · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans_le hxB⟩
      rw [hinter]
    simp_rw [hpt]
    have hmeas_prod : Measurable (fun p : X × ℝ =>
        if p.2 < ρ p.1 then ENNReal.ofReal (w p.2) else 0) := by
      refine Measurable.ite (measurableSet_lt measurable_snd (hρ.comp measurable_fst)) ?_ measurable_const
      exact ENNReal.measurable_ofReal.comp ((TfcV2S1.measurable_w a b q).comp measurable_snd)
    rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo (fun z hz => ?_)
    have heq : (fun x : X => if z < ρ x then ENNReal.ofReal (w z) else 0) =
        {x : X | z < ρ x}.indicator (fun _ => ENNReal.ofReal (w z)) := by
      ext x; simp [Set.indicator]
    have hset : MeasurableSet {x : X | z < ρ x} := measurableSet_lt measurable_const hρ
    rw [heq, lintegral_indicator hset, lintegral_const, Measure.restrict_apply_univ]
    have hw_nn : 0 ≤ w z := TfcV2S1.w_nonneg ha hb hq hz.1.le
    have hF_ne : F z ≠ ⊤ := (hF_lt_top z hz.1.le).ne
    change ENNReal.ofReal (w z) * F z = ENNReal.ofReal (w z * (F z).toReal)
    rw [ENNReal.ofReal_mul hw_nn, ENNReal.ofReal_toReal hF_ne]
  have hφρ_lt_top : ∫⁻ x, ENNReal.ofReal (φ (ρ x)) ∂μ < ⊤ := by
    have hle : ∀ x : X, ENNReal.ofReal (φ (ρ x)) ≤
        (Metric.closedBall (0 : X) R).indicator (fun _ => ENNReal.ofReal (φ B)) x := by
      intro x
      by_cases hx : x ∈ Metric.closedBall (0 : X) R
      · rw [indicator_of_mem hx]
        apply ENNReal.ofReal_le_ofReal
        have h1 : (ρ x) ^ a ≤ B ^ a := Real.rpow_le_rpow (hρ_prop x).1 (hρ_prop x).2.1 ha.le
        have h2 : (ρ x) ^ b ≤ B ^ b := Real.rpow_le_rpow (hρ_prop x).1 (hρ_prop x).2.1 (by linarith)
        dsimp [φ]
        gcongr
      · rw [indicator_of_notMem hx]
        have hgt : R < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
        rw [(hρ_prop x).2.2 hgt]
        dsimp [φ]
        rw [TfcV2S1.phi_zero ha hb, ENNReal.ofReal_zero]
    calc ∫⁻ x, ENNReal.ofReal (φ (ρ x)) ∂μ
        ≤ ∫⁻ x, (Metric.closedBall (0 : X) R).indicator (fun _ => ENNReal.ofReal (φ B)) x ∂μ :=
          lintegral_mono hle
      _ = ENNReal.ofReal (φ B) * μ (Metric.closedBall (0 : X) R) := by
          rw [lintegral_indicator measurableSet_closedBall, lintegral_const,
            Measure.restrict_apply_univ]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hball_lt_top
  have hlayer_meas : Measurable layer :=
    (TfcV2S1.measurable_w a b q).mul (ENNReal.measurable_toReal.comp hF_meas)
  have hlayer_int : IntegrableOn layer (Ioo 0 B) m := by
    refine ⟨hlayer_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioo fun z hz =>
      mul_nonneg (TfcV2S1.w_nonneg ha hb hq hz.1.le) ENNReal.toReal_nonneg)]
    rw [← hφρ_lintegral]
    exact hφρ_lt_top
  have hφρ_int : Integrable (fun x => φ (ρ x)) μ := by
    refine ⟨((TfcV2S1.measurable_phi a b q).comp hρ).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => TfcV2S1.phi_nonneg hq (hρ_prop x).1)]
    exact hφρ_lt_top
  have h_eq1 : ∫ x, φ (ρ x) ∂μ = ∫ z in Ioo 0 B, layer z ∂m := by
    have h1 := integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x => TfcV2S1.phi_nonneg hq (hρ_prop x).1) hφρ_int.aestronglyMeasurable
    have h2 := integral_eq_lintegral_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioo fun z hz =>
        mul_nonneg (TfcV2S1.w_nonneg ha hb hq hz.1.le) ENNReal.toReal_nonneg)
      hlayer_int.aestronglyMeasurable
    rw [h1, h2, hφρ_lintegral]
  -- Part C: Layer-cake for H(z) = ∫ min (ρ x) z ∂μ
  have hH_lintegral : ∀ z : ℝ, 0 ≤ z →
      ENNReal.ofReal (H z) = ∫⁻ t in Ioo 0 z, F t ∂m := by
    intro z hz
    have hmin_nn : ∀ x, 0 ≤ min (ρ x) z := fun x => le_min (hρ_prop x).1 hz
    have hmin_meas : Measurable (fun x => min (ρ x) z) := hρ.min measurable_const
    have hmin_int : Integrable (fun x => min (ρ x) z) μ := by
      refine ⟨hmin_meas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hmin_nn)]
      have hle : ∀ x : X, ENNReal.ofReal (min (ρ x) z) ≤
          (Metric.closedBall (0 : X) R).indicator (fun _ => ENNReal.ofReal B) x := by
        intro x
        by_cases hx : x ∈ Metric.closedBall (0 : X) R
        · rw [indicator_of_mem hx]
          exact ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (hρ_prop x).2.1)
        · rw [indicator_of_notMem hx]
          have hgt : R < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
          rw [(hρ_prop x).2.2 hgt, min_eq_left hz, ENNReal.ofReal_zero]
      calc ∫⁻ x, ENNReal.ofReal (min (ρ x) z) ∂μ
          ≤ ∫⁻ x, (Metric.closedBall (0 : X) R).indicator (fun _ => ENNReal.ofReal B) x ∂μ :=
            lintegral_mono hle
        _ = ENNReal.ofReal B * μ (Metric.closedBall (0 : X) R) := by
            rw [lintegral_indicator measurableSet_closedBall, lintegral_const,
              Measure.restrict_apply_univ]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hball_lt_top
    have h1 := ofReal_integral_eq_lintegral_ofReal hmin_int (ae_of_all _ hmin_nn)
    rw [h1]
    simp_rw [← TfcV2S1.lintegral_min_eq (ρ _) z]
    have hmeas_p : Measurable (fun p : X × ℝ => if p.2 < ρ p.1 then (1 : ℝ≥0∞) else 0) :=
      Measurable.ite (measurableSet_lt measurable_snd (hρ.comp measurable_fst))
        measurable_const measurable_const
    rw [lintegral_lintegral_swap hmeas_p.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo (fun t _ => ?_)
    have heq : (fun x : X => if t < ρ x then (1 : ℝ≥0∞) else 0) =
        {x : X | t < ρ x}.indicator (fun _ => (1 : ℝ≥0∞)) := by
      ext x; simp [Set.indicator]
    rw [heq, lintegral_indicator (measurableSet_lt measurable_const hρ), lintegral_const,
      Measure.restrict_apply_univ, one_mul]
  have hH_zero : H 0 = 0 := by
    have h0 : ∀ x : X, min (ρ x) 0 = 0 := fun x => min_eq_right (hρ_prop x).1
    simp [H, h0]
  have hH_B : H B = M := by
    have h1 : ∀ x : X, min (ρ x) B = ρ x := fun x => min_eq_left (hρ_prop x).2.1
    simp [H, M, h1]
  have hH_nonneg : ∀ z : ℝ, 0 ≤ z → 0 ≤ H z := fun z hz =>
    integral_nonneg fun x => le_min (hρ_prop x).1 hz
  have hH_diff : ∀ u v : ℝ, 0 ≤ u → u ≤ v →
      ENNReal.ofReal (H v - H u) = ∫⁻ t in Ioc u v, F t ∂m := by
    intro u v hu huv
    have hv : 0 ≤ v := hu.trans huv
    have hH_mono : H u ≤ H v := by
      have h1 := hH_lintegral u hu
      have h2 := hH_lintegral v hv
      have hle : ENNReal.ofReal (H u) ≤ ENNReal.ofReal (H v) := by
        rw [h1, h2]
        exact lintegral_mono_set (Ioo_subset_Ioo_right huv)
      exact (ENNReal.ofReal_le_ofReal_iff (hH_nonneg v hv)).mp hle
    have hsplit : ∫⁻ t in Ioo 0 v, F t ∂m = (∫⁻ t in Ioo 0 u, F t ∂m) + ∫⁻ t in Ioc u v, F t ∂m := by
      rw [MeasureTheory.restrict_Ioo_eq_restrict_Ioc, MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
      have hunion : Ioc 0 v = Ioc 0 u ∪ Ioc u v := (Ioc_union_Ioc_eq_Ioc hu huv).symm
      have hdisj : Disjoint (Ioc 0 u) (Ioc u v) := Ioc_disjoint_Ioc_of_le le_rfl
      rw [hunion, lintegral_union measurableSet_Ioc hdisj]
    have hHu_lt : ∫⁻ t in Ioo 0 u, F t ∂m ≠ ⊤ := by
      rw [← hH_lintegral u hu]; exact ENNReal.ofReal_ne_top
    have hadd : ENNReal.ofReal (H v) = ENNReal.ofReal (H u) + ENNReal.ofReal (H v - H u) := by
      rw [← ENNReal.ofReal_add (hH_nonneg u hu) (sub_nonneg.mpr hH_mono), add_sub_cancel]
    rw [hH_lintegral v hv, hH_lintegral u hu] at hadd
    exact (ENNReal.add_right_inj hHu_lt).mp (hadd.symm.trans hsplit)
  have hH_strict : StrictMonoOn H (Icc 0 B) := by
    intro u hu v hv huv
    by_contra hle
    push Not at hle
    have hsub0 : H v - H u ≤ 0 := sub_nonpos.mpr hle
    have hzero : ∫⁻ t in Ioc u v, F t ∂m = 0 := by
      rw [← hH_diff u v hu.1 huv.le, ENNReal.ofReal_eq_zero.mpr hsub0]
    let mid := (u + v) / 2
    have hmid_lt : mid < B := by dsimp [mid]; linarith [hv.2]
    have hmid_nn : 0 ≤ mid := by dsimp [mid]; linarith [hu.1]
    have hF_mid : 0 < F mid := hpos mid hmid_nn hmid_lt
    have hle_int : F mid * m (Ioc u mid) ≤ ∫⁻ t in Ioc u v, F t ∂m := by
      calc F mid * m (Ioc u mid)
          = ∫⁻ _ in Ioc u mid, F mid ∂m := by rw [lintegral_const, Measure.restrict_apply_univ]
        _ ≤ ∫⁻ t in Ioc u mid, F t ∂m :=
            setLIntegral_mono' measurableSet_Ioc fun t ht => hF_anti ht.2
        _ ≤ ∫⁻ t in Ioc u v, F t ∂m :=
            lintegral_mono_set (Ioc_subset_Ioc_right (by dsimp [mid]; linarith))
    rw [hzero] at hle_int
    have hm_pos : 0 < m (Ioc u mid) := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.mpr (by dsimp [mid]; linarith)
    exact not_le_of_gt (ENNReal.mul_pos hF_mid.ne' hm_pos.ne') hle_int
  have hM_pos : 0 < M := by
    rw [← hH_B, ← hH_zero]
    exact hH_strict ⟨le_rfl, hB.le⟩ ⟨hB.le, le_rfl⟩ hB
  -- Part D: Measure pushforward (m.restrict (Ioo 0 M)).map h' = (m.restrict (Ioo 0 B)).withDensity F
  have hh_strict : StrictMonoOn h (Icc 0 M) := by
    intro s₁ hs₁ s₂ hs₂ hlt
    have h1 := hh_inv s₁ hs₁
    have h2 := hh_inv s₂ hs₂
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · have : s₂ = s₁ := by rw [← h2.2, ← h1.2, heq]
      linarith
    · have : H (h s₂) < H (h s₁) := hH_strict h2.1 h1.1 hgt
      linarith [h1.2, h2.2]
  have hh_0 : h 0 = 0 := by
    have h0 := hh_inv 0 ⟨le_rfl, hM_pos.le⟩
    exact hH_strict.injOn h0.1 ⟨le_rfl, hB.le⟩ (h0.2.trans hH_zero.symm)
  have hh_M : h M = B := by
    have hM := hh_inv M ⟨hM_pos.le, le_rfl⟩
    exact hH_strict.injOn hM.1 ⟨hB.le, le_rfl⟩ (hM.2.trans hH_B.symm)
  have hh_Ioo : ∀ s ∈ Ioo 0 M, h s ∈ Ioo 0 B := by
    intro s hs
    have h1 : h 0 < h s := hh_strict ⟨le_rfl, hM_pos.le⟩ (Ioo_subset_Icc_self hs) hs.1
    have h2 : h s < h M := hh_strict (Ioo_subset_Icc_self hs) ⟨hM_pos.le, le_rfl⟩ hs.2
    rw [hh_0] at h1; rw [hh_M] at h2
    exact ⟨h1, h2⟩
  let h' : ℝ → ℝ := fun s => if s ∈ Icc 0 M then h s else 0
  have hh'_meas : Measurable h' := by
    refine measurable_of_isOpen fun U hU => ?_
    obtain ⟨V, hV, hVU⟩ := (continuousOn_iff'.mp hh_cont) U hU
    have h1 : MeasurableSet (Icc 0 M ∩ h ⁻¹' U) := by
      rw [inter_comm, hVU]
      exact hV.measurableSet.inter measurableSet_Icc
    have h2 : MeasurableSet ((Icc 0 M)ᶜ ∩ (fun _ : ℝ => (0 : ℝ)) ⁻¹' U) :=
      measurableSet_Icc.compl.inter (measurable_const hU.measurableSet)
    have heq : h' ⁻¹' U = (Icc 0 M ∩ h ⁻¹' U) ∪ ((Icc 0 M)ᶜ ∩ (fun _ : ℝ => (0 : ℝ)) ⁻¹' U) := by
      ext s
      simp only [h', mem_preimage, mem_union, mem_inter_iff, mem_compl_iff]
      by_cases hs : s ∈ Icc 0 M <;> simp [hs]
    rw [heq]
    exact h1.union h2
  let μ₁ : Measure ℝ := (m.restrict (Ioo 0 M)).map h'
  let μ₂ : Measure ℝ := (m.restrict (Ioo 0 B)).withDensity F
  have hμ₁_fin : IsFiniteMeasure μ₁ := by
    refine ⟨?_⟩
    rw [Measure.map_apply hh'_meas MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hμ₁_eq_μ₂ : μ₁ = μ₂ := by
    refine Measure.ext_of_Ioc μ₁ μ₂ fun a₁ b₁ hab => ?_
    let u := max 0 (min a₁ B)
    let v := max 0 (min b₁ B)
    have hu0 : 0 ≤ u := le_max_left _ _
    have huv : u ≤ v := max_le_max_left 0 (min_le_min_right B hab.le)
    have hvB : v ≤ B := max_le hB.le (min_le_right _ _)
    have huB : u ≤ B := huv.trans hvB
    have hHu0 : 0 ≤ H u := hH_nonneg u hu0
    have hHvM : H v ≤ M := by
      rw [← hH_B]
      exact hH_strict.monotoneOn ⟨hu0.trans huv, hvB⟩ ⟨hB.le, le_rfl⟩ hvB
    have hHuv : H u ≤ H v := hH_strict.monotoneOn ⟨hu0, huB⟩ ⟨hu0.trans huv, hvB⟩ huv
    -- Evaluate μ₁ (Ioc a₁ b₁)
    have hμ₁_val : μ₁ (Ioc a₁ b₁) = ENNReal.ofReal (H v - H u) := by
      rw [Measure.map_apply hh'_meas measurableSet_Ioc,
        Measure.restrict_apply (hh'_meas measurableSet_Ioc)]
      have hset : h' ⁻¹' Ioc a₁ b₁ ∩ Ioo 0 M = Ioo 0 M ∩ Ioc (H u) (H v) := by
        ext s
        simp only [mem_inter_iff, mem_preimage, mem_Ioc, mem_Ioo]
        constructor
        · rintro ⟨hs_ab, hs0, hsM⟩
          have hs_icc : s ∈ Icc 0 M := ⟨hs0.le, hsM.le⟩
          have hh's : h' s = h s := ite_eq_left_iff.mpr (fun hnot => absurd hs_icc hnot)
          rw [hh's] at hs_ab
          have hhs_ioo : h s ∈ Ioo 0 B := hh_Ioo s ⟨hs0, hsM⟩
          have hhs_icc : h s ∈ Icc 0 B := Ioo_subset_Icc_self hhs_ioo
          have hu_lt : u < h s := max_lt hhs_ioo.1 (min_lt_of_left_lt hs_ab.1)
          have hle_v : h s ≤ v := le_max_of_le_right (le_min hs_ab.2 hhs_ioo.2.le)
          have hHu_lt : H u < s := by
            rw [← (hh_inv s hs_icc).2]
            exact hH_strict ⟨hu0, huB⟩ hhs_icc hu_lt
          have hle_Hv : s ≤ H v := by
            rw [← (hh_inv s hs_icc).2]
            exact hH_strict.monotoneOn hhs_icc ⟨hu0.trans huv, hvB⟩ hle_v
          exact ⟨⟨hs0, hsM⟩, hHu_lt, hle_Hv⟩
        · rintro ⟨⟨hs0, hsM⟩, hHu_lt, hle_Hv⟩
          have hs_icc : s ∈ Icc 0 M := ⟨hs0.le, hsM.le⟩
          have hh's : h' s = h s := ite_eq_left_iff.mpr (fun hnot => absurd hs_icc hnot)
          have hhs_ioo : h s ∈ Ioo 0 B := hh_Ioo s ⟨hs0, hsM⟩
          have hhs_icc : h s ∈ Icc 0 B := Ioo_subset_Icc_self hhs_ioo
          have hu_lt : u < h s := by
            by_contra hge
            push Not at hge
            have : H (h s) ≤ H u := hH_strict.monotoneOn hhs_icc ⟨hu0, huB⟩ hge
            linarith [(hh_inv s hs_icc).2]
          have hle_v : h s ≤ v := by
            by_contra hgt
            push Not at hgt
            have : H v < H (h s) := hH_strict ⟨hu0.trans huv, hvB⟩ hhs_icc hgt
            linarith [(hh_inv s hs_icc).2]
          have ha_lt : a₁ < h s := by
            have h1 : min a₁ B < h s := lt_of_le_of_lt (le_max_right _ _) hu_lt
            by_cases haB : a₁ ≤ B
            · rwa [min_eq_left haB] at h1
            · rw [min_eq_right (le_of_not_ge haB)] at h1; linarith [hhs_ioo.2]
          have hle_b : h s ≤ b₁ := by
            by_cases hb0 : b₁ ≤ 0
            · have hv0 : v = 0 := max_eq_left (min_le_of_left_le hb0)
              linarith [hhs_ioo.1]
            · push Not at hb0
              by_cases hbB : b₁ ≤ B
              · have hvb : v = b₁ := by
                  dsimp [v]; rw [min_eq_left hbB, max_eq_right hb0.le]
                linarith
              · linarith [hhs_ioo.2]
          rw [hh's]
          exact ⟨⟨ha_lt, hle_b⟩, hs0, hsM⟩
      rw [hset]
      have hae : (Ioo 0 M ∩ Ioc (H u) (H v) : Set ℝ) =ᵐ[m] Ioc (H u) (H v) := by
        have hsub : Ioc (H u) (H v) \ (Ioo 0 M ∩ Ioc (H u) (H v)) ⊆ {M} := by
          intro s ⟨hs_ioc, hs_not⟩
          simp only [mem_singleton_iff]
          by_contra hne
          apply hs_not
          refine ⟨⟨hHu0.trans_lt hs_ioc.1, lt_of_le_of_ne (hs_ioc.2.trans hHvM) hne⟩, hs_ioc⟩
        have hzero : m (Ioc (H u) (H v) \ (Ioo 0 M ∩ Ioc (H u) (H v))) = 0 :=
          measure_mono_null hsub (measure_singleton M)
        exact Filter.eventuallyEqSet_iff.mpr (by
          rw [ae_iff]
          have : {s | ¬(s ∈ Ioo 0 M ∩ Ioc (H u) (H v) ↔ s ∈ Ioc (H u) (H v))} ⊆
              Ioc (H u) (H v) \ (Ioo 0 M ∩ Ioc (H u) (H v)) := by
            intro s hs
            by_cases h1 : s ∈ Ioc (H u) (H v)
            · exact ⟨h1, fun h2 => hs (by simp [h1, h2])⟩
            · exfalso; exact hs (by simp [h1])
          exact measure_mono_null this hzero)
      rw [measure_congr hae, Real.volume_Ioc]
    -- Evaluate μ₂ (Ioc a₁ b₁)
    have hμ₂_val : μ₂ (Ioc a₁ b₁) = ENNReal.ofReal (H v - H u) := by
      rw [withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
      have hae : (Ioc a₁ b₁ ∩ Ioo 0 B : Set ℝ) =ᵐ[m] Ioc u v := by
        have hsub1 : Ioc a₁ b₁ ∩ Ioo 0 B ⊆ Ioc u v := by
          intro z ⟨⟨ha_lt, hle_b⟩, hz0, hzB⟩
          exact ⟨max_lt hz0 (min_lt_of_left_lt ha_lt), le_max_of_le_right (le_min hle_b hzB.le)⟩
        have hsub2 : Ioc u v \ (Ioc a₁ b₁ ∩ Ioo 0 B) ⊆ {B} := by
          intro z ⟨⟨hu_lt, hle_v⟩, hz_not⟩
          simp only [mem_singleton_iff]
          by_contra hne
          apply hz_not
          have hz0 : 0 < z := lt_of_le_of_lt hu0 hu_lt
          have hzB : z < B := lt_of_le_of_ne (hle_v.trans hvB) hne
          have ha_lt : a₁ < z := by
            have h1 : min a₁ B < z := lt_of_le_of_lt (le_max_right _ _) hu_lt
            by_cases haB : a₁ ≤ B
            · rwa [min_eq_left haB] at h1
            · rw [min_eq_right (le_of_not_ge haB)] at h1; linarith
          have hle_b : z ≤ b₁ := by
            by_cases hb0 : b₁ ≤ 0
            · have hv0 : v = 0 := max_eq_left (min_le_of_left_le hb0)
              linarith
            · push Not at hb0
              by_cases hbB : b₁ ≤ B
              · have hvb : v = b₁ := by
                  dsimp [v]; rw [min_eq_left hbB, max_eq_right hb0.le]
                linarith
              · linarith
          exact ⟨⟨ha_lt, hle_b⟩, hz0, hzB⟩
        have hzero : m (Ioc u v \ (Ioc a₁ b₁ ∩ Ioo 0 B)) = 0 :=
          measure_mono_null hsub2 (measure_singleton B)
        exact Filter.eventuallyEqSet_iff.mpr (by
          rw [ae_iff]
          have : {z | ¬(z ∈ Ioc a₁ b₁ ∩ Ioo 0 B ↔ z ∈ Ioc u v)} ⊆
              Ioc u v \ (Ioc a₁ b₁ ∩ Ioo 0 B) := by
            intro z hz
            by_cases h1 : z ∈ Ioc u v
            · exact ⟨h1, fun h2 => hz (by simp [h1, h2])⟩
            · exfalso; exact hz (iff_of_false (fun h2 => h1 (hsub1 h2)) h1)
          exact measure_mono_null this hzero)
      rw [setLIntegral_congr hae, ← hH_diff u v hu0 huv]
    rw [hμ₁_val, hμ₂_val]
  -- Apply lintegral_map to w
  have hht_lintegral : ∫⁻ s in Ioo 0 M, ENNReal.ofReal (ht s) ∂m =
      ∫⁻ z in Ioo 0 B, ENNReal.ofReal (layer z) ∂m := by
    have hcongr : ∫⁻ s in Ioo 0 M, ENNReal.ofReal (ht s) ∂m =
        ∫⁻ s in Ioo 0 M, ENNReal.ofReal (w (h' s)) ∂m := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      dsimp [ht, h']
      rw [ite_eq_left_iff.mpr (fun hnot => absurd (Ioo_subset_Icc_self hs) hnot)]
    rw [hcongr]
    have hw_meas : Measurable (fun z => ENNReal.ofReal (w z)) :=
      ENNReal.measurable_ofReal.comp (TfcV2S1.measurable_w a b q)
    rw [← lintegral_map hw_meas hh'_meas]
    change ∫⁻ z, ENNReal.ofReal (w z) ∂μ₁ = _
    rw [hμ₁_eq_μ₂]
    dsimp [μ₂]
    rw [lintegral_withDensity_eq_lintegral_mul _ hF_meas hw_meas]
    refine setLIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
    have hw_nn : 0 ≤ w z := TfcV2S1.w_nonneg ha hb hq hz.1.le
    have hF_ne : F z ≠ ⊤ := (hF_lt_top z hz.1.le).ne
    change F z * ENNReal.ofReal (w z) = ENNReal.ofReal (w z * (F z).toReal)
    rw [mul_comm, ENNReal.ofReal_mul hw_nn, ENNReal.ofReal_toReal hF_ne]
  have hht_meas : AEStronglyMeasurable ht (m.restrict (Ioo 0 M)) := by
    have hm1 : Measurable (fun s => w (h' s)) := (TfcV2S1.measurable_w a b q).comp hh'_meas
    have hae : (fun s => w (h' s)) =ᵐ[m.restrict (Ioo 0 M)] ht := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      dsimp [ht, h']
      rw [ite_eq_left_iff.mpr (fun hnot => absurd (Ioo_subset_Icc_self hs) hnot)]
    exact hm1.aestronglyMeasurable.congr hae
  have hht_nn : 0 ≤ᵐ[m.restrict (Ioo 0 M)] ht := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact TfcV2S1.w_nonneg ha hb hq (hh_Ioo s hs).1.le
  have hht_int : IntegrableOn ht (Ioo 0 M) m := by
    refine ⟨hht_meas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hht_nn, hht_lintegral, ← hφρ_lintegral]
    exact hφρ_lt_top
  have h_eq2 : ∫ z in Ioo 0 B, layer z ∂m = ∫ s in Ioo 0 M, ht s ∂m := by
    have h1 := integral_eq_lintegral_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioo fun z hz =>
        mul_nonneg (TfcV2S1.w_nonneg ha hb hq hz.1.le) ENNReal.toReal_nonneg)
      hlayer_int.aestronglyMeasurable
    have h2 := integral_eq_lintegral_of_nonneg_ae hht_nn hht_int.aestronglyMeasurable
    rw [h1, h2, hht_lintegral]
  exact ⟨hlayer_int, hht_int, h_eq1, h_eq2⟩
