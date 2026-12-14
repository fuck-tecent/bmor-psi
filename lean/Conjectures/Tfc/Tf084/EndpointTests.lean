import Conjectures.Tfc.Tf084.Common

open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal

noncomputable section

namespace TF084

private theorem R_pos : 0 < R := by
  rw [R_eq_unitRadius]
  exact TfcTf000.AlphaZero.unitRadius_pos 3

private theorem bEnt_pos (x : X) : 0 < bEnt x := by
  rw [bEnt_eq_trialBubble]
  exact Tf086Part03Proof.DotSpherical.trialBubble_pos x

private theorem bEnt_eq_profile (x : X) :
    bEnt x = Tf086Part03Proof.DotSpherical.trialC /
      (Real.sqrt (Tf086Part03Proof.DotSpherical.trialR ^ 2 + ‖x‖ ^ 2)) ^ 3 := by
  rw [bEnt_eq_trialBubble, Tf086Part03Proof.DotSpherical.trialBubble_profile]
  rfl

private theorem bEnt_continuous : Continuous bEnt := by
  have hR := Tf086Part03Proof.DotSpherical.trialR_pos
  have heq : bEnt = fun x : X => Tf086Part03Proof.DotSpherical.trialC /
      (Real.sqrt (Tf086Part03Proof.DotSpherical.trialR ^ 2 + ‖x‖ ^ 2)) ^ 3 :=
    funext bEnt_eq_profile
  rw [heq]
  refine continuous_const.div ?_ (fun x => pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne')
  exact ((continuous_const.add (continuous_norm.pow 2)).sqrt).pow 3

private theorem bEnt_strictAnti_norm {x y : X} (h : ‖x‖ < ‖y‖) : bEnt y < bEnt x := by
  rw [bEnt_eq_profile x, bEnt_eq_profile y]
  have hC := Tf086Part03Proof.DotSpherical.trialC_pos
  have hR := Tf086Part03Proof.DotSpherical.trialR_pos
  have hsq : ‖x‖ ^ 2 < ‖y‖ ^ 2 := by nlinarith [norm_nonneg x, norm_nonneg y]
  have h1 : 0 < Tf086Part03Proof.DotSpherical.trialR ^ 2 + ‖x‖ ^ 2 := by positivity
  have h2 : Tf086Part03Proof.DotSpherical.trialR ^ 2 + ‖x‖ ^ 2 <
      Tf086Part03Proof.DotSpherical.trialR ^ 2 + ‖y‖ ^ 2 := by linarith
  have hs : Real.sqrt (Tf086Part03Proof.DotSpherical.trialR ^ 2 + ‖x‖ ^ 2) <
      Real.sqrt (Tf086Part03Proof.DotSpherical.trialR ^ 2 + ‖y‖ ^ 2) :=
    Real.sqrt_lt_sqrt h1.le h2
  have hpow : (Real.sqrt (Tf086Part03Proof.DotSpherical.trialR ^ 2 + ‖x‖ ^ 2)) ^ 3 <
      (Real.sqrt (Tf086Part03Proof.DotSpherical.trialR ^ 2 + ‖y‖ ^ 2)) ^ 3 :=
    pow_lt_pow_left₀ hs (Real.sqrt_nonneg _) (by decide)
  exact div_lt_div_of_pos_left hC (by positivity) hpow

theorem centered_bEnt : centered bEnt := by
  refine ⟨Tf086Part03Proof.DotSpherical.trialProfile, ?_, .of_forall fun x => ?_⟩
  · intro r₁ hr₁ r₂ hr₂ hle
    unfold Tf086Part03Proof.DotSpherical.trialProfile Tf086Part03Proof.DotSpherical.bubbleProfile
    have hC := Tf086Part03Proof.DotSpherical.trialC_pos
    have hR := Tf086Part03Proof.DotSpherical.trialR_pos
    have hr₁' : 0 ≤ r₁ := hr₁
    have hsq : r₁ ^ 2 ≤ r₂ ^ 2 := by nlinarith
    have h2 : Tf086Part03Proof.DotSpherical.trialR ^ 2 + r₁ ^ 2 ≤
        Tf086Part03Proof.DotSpherical.trialR ^ 2 + r₂ ^ 2 := by linarith
    have hs : Real.sqrt (Tf086Part03Proof.DotSpherical.trialR ^ 2 + r₁ ^ 2) ≤
        Real.sqrt (Tf086Part03Proof.DotSpherical.trialR ^ 2 + r₂ ^ 2) := Real.sqrt_le_sqrt h2
    exact div_le_div_of_nonneg_left hC.le (by positivity)
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 3)
  · rw [bEnt_eq_trialBubble]
    exact Tf086Part03Proof.DotSpherical.trialBubble_profile x

theorem J_bEnt_eq_threshold : J bEnt = Dot042.threshold 3 := by
  rw [J_eq_criticalForm A_bEnt, bEnt_eq_bubble]
  have hv := Dot042.bubble_value (N := 3) (by decide)
  have hr := Dot042.bubble_raw 3 (by decide) (p := 3 / 2) (by norm_num)
  rw [Tf042Selection.Selection033.literalJ_eq (by decide) _ hr.near (Dot042.mass_eq 3 (by decide)),
    Dot042.offset_eq (by decide), sub_self, add_zero] at hv
  exact hv

private theorem finiteNearForm_of_A {f : X → ℝ} (hf : A f) :
    TfcTf000.CriticalProfile.FiniteNearForm f := by
  have hv : TF082.valid f := (A_iff_valid f).mp hf
  have hnr : Integrable (TF082.nr 1 f) volume :=
    TF082.H_int hv.1.aestronglyMeasurable hv.2.2.1
  refine hnr.comp_neg.congr ?_
  filter_upwards [volume.ae_ne (0 : X)] with z hz
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hte : ∫ x : X, (f (x + -z) - f x) ^ 2 = TfcTf000.AlphaZero.translationError f z := by
    have h := translationError_neg_eq f (-z)
    simpa only [neg_neg] using h.symm
  unfold TF082.nr TF082.kernel TF082.inc TfcTf000.CriticalProfile.nearIntegrand
    TfcTf000.AlphaZero.criticalNearKernel
  simp only [norm_neg, hzp, true_and, hte]
  by_cases h1 : ‖z‖ < 1
  · simp [h1]
  · simp [h1]

private theorem compact_rpow_hasDerivAt {h : X → ℝ} (hc : Continuous h)
    (hs : HasCompactSupport h) (hnn : ∀ x, 0 ≤ h x) :
    HasDerivAt (fun s : ℝ => ∫ x : X, (h x) ^ s) (Ent h) 2 := by
  let F : ℝ → X → ℝ := fun s x => (h x) ^ s
  let F' : ℝ → X → ℝ := fun s x => (h x) ^ s * Real.log (h x)
  obtain ⟨C, hC⟩ := hs.isCompact.exists_bound_of_continuousOn hc.continuousOn
  let M : ℝ := max C 0
  have hM0 : 0 ≤ M := le_max_right C 0
  have hleM : ∀ x : X, h x ≤ M := by
    intro x
    by_cases hx : x ∈ tsupport h
    · have h1 := hC x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn x)] at h1
      exact h1.trans (le_max_left C 0)
    · rw [image_eq_zero_of_notMem_tsupport hx]
      exact hM0
  let Bconst : ℝ := 1 + (M + 1) ^ 4
  have hB0 : 0 ≤ Bconst := by unfold Bconst; positivity
  let bound : X → ℝ := (tsupport h).indicator (fun _ => Bconst)
  have hbound_int : Integrable bound volume :=
    (integrable_indicator_iff (isClosed_tsupport h).measurableSet).mpr
      (integrableOn_const hs.isCompact.measure_lt_top.ne)
  have hnhds : Set.Ioo (1 : ℝ) 3 ∈ 𝓝 (2 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hF2_int : Integrable (F 2) volume := by
    have hcont2 : Continuous (F 2) := by
      have heq : F 2 = fun x => (h x) ^ (2 : ℕ) := by
        funext x
        exact Real.rpow_two (h x)
      rw [heq]
      exact hc.pow 2
    have hsupp2 : HasCompactSupport (F 2) :=
      hs.comp_left (g := fun y : ℝ => y ^ (2 : ℝ)) (Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0))
    exact hcont2.integrable_of_hasCompactSupport hsupp2
  have hEnt_eq : (∫ x : X, F' 2 x) = Ent h := by
    unfold Ent F'
    apply integral_congr_ae
    filter_upwards with x
    rw [Real.rpow_two]
  rw [← hEnt_eq]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') hnhds ?_
    hF2_int ?_ ?_ hbound_int ?_).2
  · exact Eventually.of_forall fun s => (hc.measurable.pow_const s).aestronglyMeasurable
  · exact ((hc.measurable.pow_const (2 : ℝ)).mul hc.measurable.log).aestronglyMeasurable
  · refine Eventually.of_forall fun x s hsI => ?_
    rcases eq_or_lt_of_le (hnn x) with hz | hxpos
    · simp only [F', ← hz, Real.log_zero, mul_zero, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => hB0) x
    · have hmem : x ∈ tsupport h := subset_tsupport h hxpos.ne'
      simp only [bound, Set.indicator_of_mem hmem, F', Real.norm_eq_abs]
      by_cases hx1 : h x ≤ 1
      · have hlog_le : Real.log (h x) ≤ 0 := Real.log_nonpos hxpos.le hx1
        have hrpow_le : (h x) ^ s ≤ h x := by
          calc
            (h x) ^ s ≤ (h x) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge hxpos hx1 hsI.1.le
            _ = h x := Real.rpow_one (h x)
        have hneg_log : -Real.log (h x) ≤ (h x)⁻¹ := by
          rw [← Real.log_inv]
          have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hxpos)
          linarith
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hxpos.le s), abs_of_nonpos hlog_le]
        calc
          (h x) ^ s * -Real.log (h x) ≤ h x * (h x)⁻¹ :=
            mul_le_mul hrpow_le hneg_log (neg_nonneg.mpr hlog_le) hxpos.le
          _ = 1 := mul_inv_cancel₀ hxpos.ne'
          _ ≤ Bconst := by unfold Bconst; exact le_add_of_nonneg_right (by positivity)
      · have hxgt1 : 1 < h x := not_le.mp hx1
        have hlog_nn : 0 ≤ Real.log (h x) := Real.log_nonneg hxgt1.le
        have hlog_le : Real.log (h x) ≤ M + 1 := by
          have h1 := Real.log_le_sub_one_of_pos hxpos
          linarith [hleM x]
        have hrpow_le : (h x) ^ s ≤ (M + 1) ^ 3 := by
          calc
            (h x) ^ s ≤ (M + 1) ^ s :=
              Real.rpow_le_rpow hxpos.le (by linarith [hleM x]) (by linarith [hsI.1])
            _ ≤ (M + 1) ^ (3 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) hsI.2.le
            _ = (M + 1) ^ (3 : ℕ) := Real.rpow_natCast (M + 1) 3
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hxpos.le s), abs_of_nonneg hlog_nn]
        calc
          (h x) ^ s * Real.log (h x) ≤ (M + 1) ^ 3 * (M + 1) :=
            mul_le_mul hrpow_le hlog_le hlog_nn (by positivity)
          _ = (M + 1) ^ 4 := by ring
          _ ≤ Bconst := by unfold Bconst; linarith
  · refine Eventually.of_forall fun x s hsI => ?_
    rcases eq_or_lt_of_le (hnn x) with hz | hxpos
    · have hev : (fun t : ℝ => F t x) =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < s by linarith [hsI.1])] with t ht
        change (h x) ^ t = 0
        rw [← hz, Real.zero_rpow ht.ne']
      have h0 : F' s x = 0 := by simp [F', ← hz]
      rw [h0]
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
    · simpa only [F', F, id_eq, mul_comm, one_mul] using HasDerivAt.const_rpow hxpos (hasDerivAt_id s)

private theorem smooth_compact_J_le_bEnt {h : X → ℝ} (hh : A h) (hc : Continuous h)
    (hs : HasCompactSupport h) (hnn : ∀ x, 0 ≤ h x) : J h ≤ J bEnt := by
  have hA1 : area h = 1 := hh.2.2.2.2.1
  have hEnt0 : Ent h = 0 := hh.2.2.2.2.2.1
  have hmass2 : TfcTf000.massL2 h = 1 := by
    unfold TfcTf000.massL2 TfcTf000.lebesgue
    simp_rw [sq_abs]
    exact hA1
  have hfn : TfcTf000.CriticalProfile.FiniteNearForm h := finiteNearForm_of_A hh
  have hchord : ∀ s ∈ Set.Ioo (1 : ℝ) 2,
      TfcTf000.AlphaZero.criticalForm h ≤
        Dot042.threshold 3 + (2 : ℝ) / 3 * (Real.log (∫ x : X, (h x) ^ s) / (2 - s)) := by
    intro s hsI
    have hs0 : 0 < s := zero_lt_one.trans hsI.1
    have hp : 1 < 2 / s := (one_lt_div hs0).mpr hsI.2
    have he : 2 / (2 / s) = s := by field_simp
    have hLq_eq : TfcTf000.localLq s h = ∫ x : X, (h x) ^ s := by
      unfold TfcTf000.localLq TfcTf000.absPow TfcTf000.lebesgue
      apply integral_congr_ae
      filter_upwards with x
      rw [abs_of_nonneg (hnn x)]
    have hcont_s : Continuous (fun x : X => (h x) ^ s) := hc.rpow_const (fun _ => Or.inr hs0.le)
    have hsupp_s : HasCompactSupport (fun x : X => (h x) ^ s) :=
      hs.comp_left (g := fun y : ℝ => y ^ s) (Real.zero_rpow hs0.ne')
    have hint_s : Integrable (fun x : X => (h x) ^ s) volume :=
      hcont_s.integrable_of_hasCompactSupport hsupp_s
    have hLq_pos : 0 < TfcTf000.localLq s h := by
      rw [hLq_eq]
      refine lt_of_le_of_ne (integral_nonneg fun x => Real.rpow_nonneg (hnn x) s) ?_
      intro hzero
      have hae := (integral_eq_zero_iff_of_nonneg_ae
        (.of_forall fun x => Real.rpow_nonneg (hnn x) s) hint_s).mp hzero.symm
      have hz : (fun x : X => (h x) ^ 2) =ᵐ[volume] 0 := by
        filter_upwards [hae] with x hx
        have hx0 : h x = 0 := (Real.rpow_eq_zero (hnn x) hs0.ne').mp hx
        simp [hx0]
      exact zero_ne_one ((integral_eq_zero_of_ae hz).symm.trans hA1)
    have hraw : Tf042Selection.Selection033.Raw (2 / s) h := by
      refine ⟨.of_forall hnn, ?_, show MemLp h 2 volume from hc.memLp_of_hasCompactSupport hs, ?_, ?_, hfn⟩
      · rw [he]
        exact show MemLp h (ENNReal.ofReal s) volume from hc.memLp_of_hasCompactSupport hs
      · rw [he]
        exact hLq_pos
      · rw [hmass2]
        exact zero_lt_one
    obtain ⟨hclass, hnear, hval⟩ := hraw.gauge (by decide : 1 ≤ 3) hp
    have hcu := Dot042.critical_upper (by decide : 1 ≤ 3) hp hclass hnear
    rw [hval, hmass2, div_one, Real.log_one, he, zero_sub, hLq_eq] at hcu
    have hcoef : -(2 / s * Real.log (∫ x : X, (h x) ^ s)) / (((3 : ℕ) : ℝ) * (2 / s - 1)) =
        -(2 / (3 : ℝ) * (Real.log (∫ x : X, (h x) ^ s) / (2 - s))) := by
      have hsne : s ≠ 0 := hs0.ne'
      have h2s : 2 - s ≠ 0 := (sub_pos.mpr hsI.2).ne'
      have hdiv : 2 / s - 1 = (2 - s) / s := by field_simp
      rw [hdiv]
      push_cast
      field_simp [hsne, h2s]
    rw [hcoef] at hcu
    linarith
  have hφ2 : (∫ x : X, (h x) ^ (2 : ℝ)) = 1 := by
    have heq : (fun x : X => (h x) ^ (2 : ℝ)) = fun x : X => (h x) ^ 2 := by
      funext x
      exact Real.rpow_two (h x)
    rw [heq]
    exact hA1
  have hderiv : HasDerivAt (fun s : ℝ => ∫ x : X, (h x) ^ s) 0 2 := by
    rw [← hEnt0]
    exact compact_rpow_hasDerivAt hc hs hnn
  have hlog_deriv : HasDerivAt (fun s : ℝ => Real.log (∫ x : X, (h x) ^ s)) 0 2 := by
    have h := hderiv.log (by rw [hφ2]; norm_num)
    simpa only [zero_div] using h
  have hslope : Tendsto (fun s : ℝ => Real.log (∫ x : X, (h x) ^ s) / (s - 2))
      (𝓝[≠] (2 : ℝ)) (𝓝 0) := by
    have hs1 := hasDerivAt_iff_tendsto_slope.mp hlog_deriv
    simpa only [funext (slope_def_field (fun s => Real.log (∫ x : X, (h x) ^ s)) 2),
      hφ2, Real.log_one, sub_zero] using hs1
  have hslope_lt : Tendsto (fun s : ℝ => Real.log (∫ x : X, (h x) ^ s) / (2 - s))
      (𝓝[<] (2 : ℝ)) (𝓝 0) := by
    have hneg : Tendsto (fun s : ℝ => -(Real.log (∫ x : X, (h x) ^ s) / (s - 2)))
        (𝓝[<] (2 : ℝ)) (𝓝 (-0)) :=
      (hslope.mono_left (nhdsLT_le_nhdsNE (2 : ℝ))).neg
    rw [neg_zero] at hneg
    refine hneg.congr fun s => ?_
    rw [← div_neg, neg_sub]
  have hrhs : Tendsto
      (fun s : ℝ => Dot042.threshold 3 + (2 : ℝ) / 3 * (Real.log (∫ x : X, (h x) ^ s) / (2 - s)))
      (𝓝[<] (2 : ℝ)) (𝓝 (Dot042.threshold 3)) := by
    simpa only [mul_zero, add_zero] using (hslope_lt.const_mul ((2 : ℝ) / 3)).const_add (Dot042.threshold 3)
  have hcrit : TfcTf000.AlphaZero.criticalForm h ≤ Dot042.threshold 3 := by
    refine ge_of_tendsto hrhs ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 : ℝ) < 2)] with s hsI
    exact hchord s hsI
  rw [J_eq_criticalForm hh, J_bEnt_eq_threshold]
  exact hcrit

theorem J_le_J_bEnt {g : X → ℝ} (hg : A g) : J g ≤ J bEnt := by
  by_contra hlt
  push Not at hlt
  have hlt' : J bEnt < TF082.J κ g - 0 * TF082.M g / 2 := by
    simpa only [J_eq_tf082, zero_mul, zero_div, sub_zero] using hlt
  obtain ⟨h, hh, hd, hs, hnn, hgt⟩ :=
    TF082.Approx.approximate (κ := κ) (t := 0) (a := J bEnt) ((A_iff_valid g).mp hg) hlt'
  simp only [zero_mul, zero_div, sub_zero] at hgt
  have hle := smooth_compact_J_le_bEnt ((A_iff_valid h).mpr hh) (hd 0).continuous hs hnn
  rw [J_eq_tf082] at hle
  linarith

private theorem bEnt_euler_zero {h : X → ℝ} (hd : ∀ k : ℕ, ContDiff ℝ k h)
    (hc : HasCompactSupport h) :
    (J (fun x => bEnt x + h x) - J (fun x => bEnt x - h x)) / 4 =
      ∫ x : X, bEnt x * h x * (J bEnt - (2 / 3) * Real.log (bEnt x)) := by
  have hm : ∀ g, TF082.valid g →
      TF082.J κ g - 0 * TF082.M g / 2 ≤ TF082.J κ bEnt - 0 * TF082.M bEnt / 2 := by
    intro g hg
    simp only [zero_mul, zero_div, sub_zero]
    exact J_le_J_bEnt ((A_iff_valid g).mpr hg)
  have hstat := TF082.stationary_formula (κ := κ) (t := 0) le_rfl
    ((A_iff_valid bEnt).mp A_bEnt) hm centered_bEnt hd hc
  simpa only [J_eq_tf082, zero_mul, zero_div, sub_zero, add_zero] using hstat

private theorem F_le_S {t : ℝ} (ht : 0 < t) {g : X → ℝ} (hg : A g) : F t g ≤ S t := by
  obtain ⟨⟨f₀, hf₀⟩, -, -⟩ := TF082.variational_branch t ht
  have hS : S t = F t f₀ := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨f₀, hf₀.1, rfl⟩, ?_⟩
    rintro a ⟨u, hu, rfl⟩
    exact hf₀.2.2 u hu
  rw [hS]
  exact hf₀.2.2 g hg

private theorem F_B_lt_S {t : ℝ} (ht : 0 < t) : F t B < S t := by
  have hle : F t B ≤ S t := F_le_S ht A_B
  refine lt_of_le_of_ne hle ?_
  intro heq
  obtain ⟨-, hNoComp, -⟩ := TF082.variational_branch t ht
  have hmax : ∀ g, A g → F t g ≤ F t B := fun g hg => (F_le_S ht hg).trans_eq heq.symm
  refine hNoComp B A_B hmax R R_pos ?_
  refine Eventually.of_forall fun x hx => ?_
  unfold B
  rw [ite_eq_right (not_lt.mpr hx.le)]

private theorem F_bEnt_lt_S {t : ℝ} (ht : 0 < t) : F t bEnt < S t := by
  have hle : F t bEnt ≤ S t := F_le_S ht A_bEnt
  refine lt_of_le_of_ne hle ?_
  intro heq
  obtain ⟨-, -, hEuler⟩ := TF082.variational_branch t ht
  have hG : G t bEnt :=
    ⟨A_bEnt, centered_bEnt, fun g hg => (F_le_S ht hg).trans_eq heq.symm⟩
  have hEuler_t := (hEuler bEnt hG).2
  let q : X → ℝ := fun x =>
    bEnt x * ((S t - J bEnt) + (t / 2) * ((Real.log (bEnt x)) ^ 2 + Real.log (bEnt x)))
  have hlog_cont : Continuous (fun x : X => Real.log (bEnt x)) :=
    bEnt_continuous.log fun x => (bEnt_pos x).ne'
  have hq_cont : Continuous q :=
    bEnt_continuous.mul (continuous_const.add (continuous_const.mul ((hlog_cont.pow 2).add hlog_cont)))
  have horth : ∀ h : X → ℝ, (∀ k : ℕ, ContDiff ℝ k h) → HasCompactSupport h →
      (∫ x : X, h x * q x) = 0 := by
    intro h hd hc
    have h1 : (J (fun x => bEnt x + h x) - J (fun x => bEnt x - h x)) / 4 =
        ∫ x : X, bEnt x * h x *
          (S t - (2 / 3) * Real.log (bEnt x) +
            t / 2 * ((Real.log (bEnt x)) ^ 2 + Real.log (bEnt x))) := hEuler_t h hd hc
    have h2 := bEnt_euler_zero hd hc
    have hhc : Continuous h := (hd 0).continuous
    have hi1 : Integrable (fun x : X => bEnt x * h x *
        (S t - (2 / 3) * Real.log (bEnt x) +
          t / 2 * ((Real.log (bEnt x)) ^ 2 + Real.log (bEnt x)))) volume := by
      have hcont1 : Continuous (fun x : X => bEnt x * h x *
          (S t - (2 / 3) * Real.log (bEnt x) +
            t / 2 * ((Real.log (bEnt x)) ^ 2 + Real.log (bEnt x)))) :=
        (bEnt_continuous.mul hhc).mul
          ((continuous_const.sub (continuous_const.mul hlog_cont)).add
            (continuous_const.mul ((hlog_cont.pow 2).add hlog_cont)))
      have hsupp1 : HasCompactSupport (fun x : X => bEnt x * h x *
          (S t - (2 / 3) * Real.log (bEnt x) +
            t / 2 * ((Real.log (bEnt x)) ^ 2 + Real.log (bEnt x)))) :=
        (hc.mul_left).mul_right
      exact hcont1.integrable_of_hasCompactSupport hsupp1
    have hi2 : Integrable (fun x : X => bEnt x * h x *
        (J bEnt - (2 / 3) * Real.log (bEnt x))) volume := by
      have hcont2 : Continuous (fun x : X => bEnt x * h x *
          (J bEnt - (2 / 3) * Real.log (bEnt x))) :=
        (bEnt_continuous.mul hhc).mul (continuous_const.sub (continuous_const.mul hlog_cont))
      have hsupp2 : HasCompactSupport (fun x : X => bEnt x * h x *
          (J bEnt - (2 / 3) * Real.log (bEnt x))) :=
        (hc.mul_left).mul_right
      exact hcont2.integrable_of_hasCompactSupport hsupp2
    have hdiff : (∫ x : X, h x * q x) =
        (∫ x : X, bEnt x * h x *
          (S t - (2 / 3) * Real.log (bEnt x) +
            t / 2 * ((Real.log (bEnt x)) ^ 2 + Real.log (bEnt x)))) -
        (∫ x : X, bEnt x * h x * (J bEnt - (2 / 3) * Real.log (bEnt x))) := by
      rw [← integral_sub hi1 hi2]
      apply integral_congr_ae
      filter_upwards with x
      unfold q
      ring
    rw [hdiff, ← h1, ← h2, sub_self]
  have hne : ∃ x₀ : X, q x₀ ≠ 0 := by
    let e₀ : X := EuclideanSpace.single (0 : Fin 3) 1
    let x₀ : X := 0
    let x₁ : X := e₀
    let x₂ : X := (2 : ℝ) • e₀
    have he₀ : ‖e₀‖ = 1 := by
      simp [e₀]
    have hn0 : ‖x₀‖ = 0 := norm_zero
    have hn1 : ‖x₁‖ = 1 := he₀
    have hn2 : ‖x₂‖ = 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), he₀, mul_one]
    have hb1 : bEnt x₁ < bEnt x₀ := bEnt_strictAnti_norm (by rw [hn0, hn1]; norm_num)
    have hb2 : bEnt x₂ < bEnt x₁ := bEnt_strictAnti_norm (by rw [hn1, hn2]; norm_num)
    have hL1 : Real.log (bEnt x₁) < Real.log (bEnt x₀) :=
      Real.log_lt_log (bEnt_pos x₁) hb1
    have hL2 : Real.log (bEnt x₂) < Real.log (bEnt x₁) :=
      Real.log_lt_log (bEnt_pos x₂) hb2
    by_contra hall
    push Not at hall
    have h0 := (mul_eq_zero.mp (hall x₀)).resolve_left (bEnt_pos x₀).ne'
    have h1 := (mul_eq_zero.mp (hall x₁)).resolve_left (bEnt_pos x₁).ne'
    have h2 := (mul_eq_zero.mp (hall x₂)).resolve_left (bEnt_pos x₂).ne'
    set L₀ := Real.log (bEnt x₀)
    set L₁ := Real.log (bEnt x₁)
    set L₂ := Real.log (bEnt x₂)
    have hd01 : (t / 2) * (L₀ - L₁) * (L₀ + L₁ + 1) = 0 := by linarith
    have hd12 : (t / 2) * (L₁ - L₂) * (L₁ + L₂ + 1) = 0 := by linarith
    have ht01 : (t / 2) * (L₀ - L₁) ≠ 0 := mul_ne_zero (by positivity) (sub_pos.mpr hL1).ne'
    have ht12 : (t / 2) * (L₁ - L₂) ≠ 0 := mul_ne_zero (by positivity) (sub_pos.mpr hL2).ne'
    have hs01 : L₀ + L₁ + 1 = 0 := (mul_eq_zero.mp hd01).resolve_left ht01
    have hs12 : L₁ + L₂ + 1 = 0 := (mul_eq_zero.mp hd12).resolve_left ht12
    linarith
  obtain ⟨x₀, hx₀⟩ := hne
  let sgn : ℝ := if 0 < q x₀ then 1 else -1
  let p : X → ℝ := fun x => sgn * q x
  have hp_cont : Continuous p := continuous_const.mul hq_cont
  have hp0 : 0 < p x₀ := by
    unfold p sgn
    rcases lt_or_gt_of_ne hx₀ with hlt | hgt
    · rw [ite_eq_right (not_lt.mpr hlt.le)]
      linarith
    · rw [ite_eq_left hgt]
      linarith
  obtain ⟨r, hr_pos, hr_ball⟩ :=
    Metric.isOpen_iff.mp (isOpen_lt (continuous_const (y := (0 : ℝ))) hp_cont) x₀ hp0
  let φ : ContDiffBump x₀ := ⟨r / 2, r, by positivity, by linarith⟩
  have hφ_cd : ∀ k : ℕ, ContDiff ℝ k (φ : X → ℝ) := fun k => φ.contDiff (n := k)
  have hφ_zero : (∫ x : X, φ x * p x) = 0 := by
    have hmul : (fun x : X => φ x * p x) = fun x : X => sgn * (φ x * q x) := by
      funext x
      unfold p
      ring
    rw [hmul, integral_const_mul, horth φ hφ_cd φ.hasCompactSupport, mul_zero]
  have hφ_nn : ∀ x : X, 0 ≤ φ x * p x := by
    intro x
    by_cases hx : x ∈ Metric.ball x₀ r
    · exact mul_nonneg φ.nonneg (hr_ball hx).le
    · have hdist : φ.rOut ≤ dist x x₀ := not_lt.mp (by simpa [Metric.mem_ball] using hx)
      rw [φ.zero_of_le_dist hdist, zero_mul]
  have hφ_int : Integrable (fun x : X => φ x * p x) volume :=
    (φ.continuous.mul hp_cont).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right
  have hφ_pos : 0 < ∫ x : X, φ x * p x := by
    apply integral_pos_of_integrable_nonneg_ne_zero (φ.continuous.mul hp_cont) hφ_int hφ_nn (x := x₀)
    have h1 : φ x₀ = 1 := φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le)
    change φ x₀ * p x₀ ≠ 0
    rw [h1, one_mul]
    exact hp0.ne'
  linarith

theorem conjunct1 :
    ∀ t : ℝ, 0 < t → A B ∧ A bEnt ∧ F t B < S t ∧ F t bEnt < S t :=
  fun _ ht => ⟨A_B, A_bEnt, F_B_lt_S ht, F_bEnt_lt_S ht⟩

end TF084

end
