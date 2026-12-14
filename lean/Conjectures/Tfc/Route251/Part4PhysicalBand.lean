import Conjectures.Tfc.Route251.Part4Radial

namespace TfcRoute251

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

section PhysicalBand

-- Helper: ∫⁻ s in Ioi R, ofReal (s ^ (-p)) = ofReal (R ^ (1 - p) / (p - 1)) for R > 0, p > 1
private lemma lintegral_Ioi_rpow_neg {R p : ℝ} (hR : 0 < R) (hp : 1 < p) :
    ∫⁻ s in Set.Ioi R, ENNReal.ofReal (s ^ (-p)) ∂volume =
      ENNReal.ofReal (R ^ (1 - p) / (p - 1)) := by
  have hunion : (⋃ n : ℕ, Set.Ioo R (R + (n : ℝ) + 1)) = Set.Ioi R := by
    ext s; simp only [Set.mem_iUnion, Set.mem_Ioo, Set.mem_Ioi]
    constructor
    · rintro ⟨n, h1, _⟩; exact h1
    · intro hs; obtain ⟨N, hN⟩ := exists_nat_gt (s - R); exact ⟨N, hs, by linarith⟩
  have hmon : Monotone (fun n : ℕ => (Set.Ioo R (R + (n : ℝ) + 1)).indicator
      (fun s => ENNReal.ofReal (s ^ (-p)))) := fun m n hmn s =>
    Set.indicator_le_indicator_of_subset
      (Set.Ioo_subset_Ioo_right (by have : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn; linarith))
      (fun _ => zero_le') s
  have hsup : (fun s : ℝ => (Set.Ioi R).indicator (fun s => ENNReal.ofReal (s ^ (-p))) s) =
      fun s => ⨆ n : ℕ, (Set.Ioo R (R + (n : ℝ) + 1)).indicator
        (fun s => ENNReal.ofReal (s ^ (-p))) s := by
    funext s
    by_cases hs : s ∈ Set.Ioi R
    · rw [Set.indicator_of_mem hs]
      rw [← hunion, Set.mem_iUnion] at hs
      obtain ⟨n0, hn0⟩ := hs
      exact le_antisymm (le_iSup_of_le n0 (by rw [Set.indicator_of_mem hn0]))
        (iSup_le fun n => Set.indicator_le_self _ _ s)
    · rw [Set.indicator_of_notMem hs]; symm
      exact le_antisymm (iSup_le fun n => by
        have hnot : s ∉ Set.Ioo R (R + (n : ℝ) + 1) := fun h => hs h.1
        rw [Set.indicator_of_notMem hnot]) zero_le'
  have hm : Measurable (fun s : ℝ => ENNReal.ofReal (s ^ (-p))) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const (-p))
  rw [← lintegral_indicator measurableSet_Ioi, hsup,
      lintegral_iSup (fun n => hm.indicator measurableSet_Ioo) hmon]
  have hterm : ∀ n : ℕ, ∫⁻ s : ℝ, (Set.Ioo R (R + (n : ℝ) + 1)).indicator
        (fun s => ENNReal.ofReal (s ^ (-p))) s ∂volume =
      ENNReal.ofReal (R ^ (1 - p) / (p - 1) - (R + (n : ℝ) + 1) ^ (1 - p) / (p - 1)) := by
    intro n
    rw [lintegral_indicator measurableSet_Ioo]
    have hRn : R ≤ R + (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hcont : ContinuousOn (fun s : ℝ => s ^ (-p)) (Set.Icc R (R + (n : ℝ) + 1)) :=
      continuousOn_id.rpow_const fun s hs => Or.inl (lt_of_lt_of_le hR hs.1).ne'
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo R (R + (n : ℝ) + 1))] fun s : ℝ => s ^ (-p) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact Real.rpow_nonneg (hR.trans hs.1).le _
    rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self) hnn,
        setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hRn]
    have hderiv : ∀ s ∈ Set.uIcc R (R + (n : ℝ) + 1),
        HasDerivAt (fun t : ℝ => -(t ^ (1 - p) / (p - 1))) (s ^ (-p)) s := by
      intro s hs
      rw [Set.uIcc_of_le hRn] at hs
      have hs0 : 0 < s := lt_of_lt_of_le hR hs.1
      have hd := ((Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl hs0.ne')).div_const (p - 1)).neg
      convert hd using 1
      have h1 : 1 - p - 1 = -p := by ring
      rw [h1]; field_simp [(by linarith : p - 1 ≠ 0)]; ring
    have hcont_u : ContinuousOn (fun s : ℝ => s ^ (-p)) (Set.uIcc R (R + (n : ℝ) + 1)) := by
      rwa [Set.uIcc_of_le hRn]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_u.intervalIntegrable]
    congr 1; ring
  simp_rw [hterm]
  apply le_antisymm
  · refine iSup_le fun n => ENNReal.ofReal_le_ofReal ?_
    have hnn : 0 ≤ (R + (n : ℝ) + 1) ^ (1 - p) / (p - 1) :=
      div_nonneg (Real.rpow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]) _) (by linarith)
    linarith
  · have hlim0 : Tendsto (fun n : ℕ => (R + (n : ℝ) + 1) ^ (1 - p) / (p - 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => R + (n : ℝ) + 1) atTop atTop :=
        (tendsto_atTop_add_const_left atTop R tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
      have h2 : Tendsto (fun x : ℝ => x ^ (1 - p)) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by linarith : 0 < -(1 - p)) |>.congr fun x => by congr 1; ring
      simpa using (h2.comp h1).div_const (p - 1)
    have hlim_sub : Tendsto (fun n : ℕ => R ^ (1 - p) / (p - 1) - (R + (n : ℝ) + 1) ^ (1 - p) / (p - 1))
        atTop (𝓝 (R ^ (1 - p) / (p - 1))) := by
      simpa using tendsto_const_nhds.sub hlim0
    exact le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp hlim_sub)
      (Eventually.of_forall fun n => le_iSup _ n)

-- Helper: ∫⁻ s in Ioo 0 1, ofReal (s ^ (-3/4)) ≤ ofReal 4
private lemma lintegral_Ioo_rpow_neg_three_quarters :
    ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (s ^ (-(3 : ℝ) / 4)) ∂volume ≤ ENNReal.ofReal 4 := by
  let seq : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  have hseq_pos : ∀ n, 0 < seq n := fun n => by dsimp only [seq]; positivity
  have hseq_lt : ∀ n, seq n < 1 := fun n => by
    dsimp only [seq]; exact (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hseq_anti : Antitone seq := fun m n hmn =>
    one_div_le_one_div_of_le (by positivity) (by have : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn; linarith)
  have hunion : (⋃ n : ℕ, Set.Ioo (seq n) 1) = Set.Ioo (0 : ℝ) 1 := by
    ext s; simp only [Set.mem_iUnion, Set.mem_Ioo]
    constructor
    · rintro ⟨n, h1, h2⟩; exact ⟨(hseq_pos n).trans h1, h2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / s)
      refine ⟨N, ?_, h2⟩
      dsimp only [seq]
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ h1).mp hN
      nlinarith
  have hmon : Monotone (fun n : ℕ => (Set.Ioo (seq n) 1).indicator
      (fun s => ENNReal.ofReal (s ^ (-(3 : ℝ) / 4)))) := fun m n hmn s =>
    Set.indicator_le_indicator_of_subset (Set.Ioo_subset_Ioo_left (hseq_anti hmn)) (fun _ => zero_le') s
  have hsup : (fun s : ℝ => (Set.Ioo (0 : ℝ) 1).indicator (fun s => ENNReal.ofReal (s ^ (-(3 : ℝ) / 4))) s) =
      fun s => ⨆ n : ℕ, (Set.Ioo (seq n) 1).indicator
        (fun s => ENNReal.ofReal (s ^ (-(3 : ℝ) / 4))) s := by
    funext s
    by_cases hs : s ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hs]
      rw [← hunion, Set.mem_iUnion] at hs
      obtain ⟨n0, hn0⟩ := hs
      exact le_antisymm (le_iSup_of_le n0 (by rw [Set.indicator_of_mem hn0]))
        (iSup_le fun n => Set.indicator_le_self _ _ s)
    · rw [Set.indicator_of_notMem hs]; symm
      exact le_antisymm (iSup_le fun n => by
        have hnot : s ∉ Set.Ioo (seq n) 1 := fun h => hs ⟨(hseq_pos n).trans h.1, h.2⟩
        rw [Set.indicator_of_notMem hnot]) zero_le'
  have hm : Measurable (fun s : ℝ => ENNReal.ofReal (s ^ (-(3 : ℝ) / 4))) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const (-(3 : ℝ) / 4))
  rw [← lintegral_indicator measurableSet_Ioo, hsup,
      lintegral_iSup (fun n => hm.indicator measurableSet_Ioo) hmon]
  refine iSup_le fun n => ?_
  rw [lintegral_indicator measurableSet_Ioo]
  have hcont : ContinuousOn (fun s : ℝ => s ^ (-(3 : ℝ) / 4)) (Set.Icc (seq n) 1) :=
    continuousOn_id.rpow_const fun s hs => Or.inl (lt_of_lt_of_le (hseq_pos n) hs.1).ne'
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (seq n) 1)] fun s : ℝ => s ^ (-(3 : ℝ) / 4) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact Real.rpow_nonneg ((hseq_pos n).trans hs.1).le _
  rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self) hnn,
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (hseq_lt n).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hderiv : ∀ s ∈ Set.uIcc (seq n) 1,
      HasDerivAt (fun t : ℝ => 4 * t ^ ((1 : ℝ) / 4)) (s ^ (-(3 : ℝ) / 4)) s := by
    intro s hs
    rw [Set.uIcc_of_le (hseq_lt n).le] at hs
    have hs0 : 0 < s := lt_of_lt_of_le (hseq_pos n) hs.1
    have hd := (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 4) (Or.inl hs0.ne')).const_mul 4
    convert hd using 1
    have h1 : (1 : ℝ) / 4 - 1 = -(3 : ℝ) / 4 := by norm_num
    rw [h1]; ring
  have hcont_u : ContinuousOn (fun s : ℝ => s ^ (-(3 : ℝ) / 4)) (Set.uIcc (seq n) 1) := by
    rwa [Set.uIcc_of_le (hseq_lt n).le]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_u.intervalIntegrable]
  have hnn2 : 0 ≤ 4 * (seq n) ^ ((1 : ℝ) / 4) := by positivity
  simp only [Real.one_rpow, mul_one]; linarith

-- Helper: annulus {x : X3 | a < ‖x‖ ∧ ‖x‖ < b} has positive 3D Lebesgue measure
private lemma volume_annulus_pos_X3 {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < (volume : Measure X3) {x : X3 | a < ‖x‖ ∧ ‖x‖ < b} := by
  let S : Set X3 := {x : X3 | a < ‖x‖ ∧ ‖x‖ < b}
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_lt continuous_norm.measurable measurable_const)
  rw [← setLIntegral_one]
  have hrew : ∫⁻ x in S, (1 : ℝ≥0∞) ∂volume =
      ∫⁻ x : X3, (Set.Ioo a b).indicator (fun _ => (1 : ℝ≥0∞)) ‖x‖ ∂volume := by
    rw [← lintegral_indicator hS_meas]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show ‖x‖ ∈ Set.Ioo a b from hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show ‖x‖ ∉ Set.Ioo a b from hx)]
  rw [hrew, lintegral_X3_radial (measurable_const.indicator measurableSet_Ioo)]
  have hsub : Set.Ioo a b ⊆ Set.Ioi (0 : ℝ) := fun s hs => lt_of_le_of_lt ha hs.1
  have hpos_int : 0 < ∫⁻ s in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (s ^ 2) * (Set.Ioo a b).indicator (fun _ => (1 : ℝ≥0∞)) s ∂volume := by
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

-- Main theorem of Part4PhysicalBand: a priori physical-band estimates for radial decreasing ground states
set_option maxHeartbeats 800000 in
theorem ground_physical_band {u : X3 → ℝ} (hu : groundFun u) (hdec : decFun 0 u) :
    ∃ g : ℝ → ℝ, Antitone g ∧ (∀ r, 0 ≤ g r) ∧ (∀ᵐ x ∂volume, u x = g ‖x‖) ∧
      (∀ x : X3, 0 ≤ potentialFun u x ∧ potentialFun u x ≤ 3 ∧ ‖x‖ ^ 2 * potentialFun u x ≤ 48) ∧
      Integrable (fun y : X3 => |u y| ^ ((3 : ℝ) / 2)) volume := by
  obtain ⟨g0, hg0_anti, hg0_ae⟩ := hdec
  let g : ℝ → ℝ := fun r => if 0 ≤ r then max 0 (g0 r) else max 0 (g0 0)
  have hg_anti : Antitone g := by
    intro a b hab
    dsimp only [g]
    by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
    · simp only [ha, hb, ↓reduceIte]; exact max_le_max le_rfl (hg0_anti ha hb hab)
    · linarith
    · simp only [ha, hb, ↓reduceIte]; exact max_le_max le_rfl (hg0_anti (Set.mem_Ici.mpr le_rfl) hb hb)
    · simp only [ha, hb, ↓reduceIte]; exact le_rfl
  have hg_nn : ∀ r : ℝ, 0 ≤ g r := fun r => by dsimp only [g]; split_ifs <;> exact le_max_left _ _
  have hg_meas : Measurable g := hg_anti.measurable
  have hg_ae : ∀ᵐ x ∂volume, u x = g ‖x‖ := by
    filter_upwards [hu.2.1, hg0_ae] with x hnn hx
    rw [sub_zero] at hx
    dsimp only [g]
    rw [if_pos (norm_nonneg x), ← hx, max_eq_right hnn]
  let h : ℝ → ℝ := fun s => (g s) ^ ((3 : ℝ) / 2)
  have hh_anti : Antitone h := fun a b hab =>
    Real.rpow_le_rpow (hg_nn b) (hg_anti hab) (by norm_num)
  have hh_nn : ∀ s : ℝ, 0 ≤ h s := fun s => Real.rpow_nonneg (hg_nn s) _
  have hh_meas : Measurable h := hg_meas.pow_const ((3 : ℝ) / 2)
  have hh_ae : ∀ᵐ y ∂volume, |u y| ^ ((3 : ℝ) / 2) = h ‖y‖ := by
    filter_upwards [hg_ae] with y hy
    rw [hy, abs_of_nonneg (hg_nn ‖y‖)]
  -- Step 0: L^2 radial moment bound I2 ≤ 28 / π
  have hA_lt : (∫ x : X3, |u x| ^ (2 : ℕ)) < 112 := (ground_nehari_bounds hu).2.2.2.2.2
  have hA_int : Integrable (fun x : X3 => |u x| ^ (2 : ℕ)) volume := by
    have h2 := (memLp_two_iff_integrable_sq hu.1.1.aestronglyMeasurable).mp hu.1.1
    exact h2.congr (ae_of_all _ fun x => (sq_abs (u x)).symm)
  let I2 : ℝ≥0∞ := ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2 * g s ^ 2) ∂volume
  have hI2_le : I2 ≤ ENNReal.ofReal (28 / Real.pi) := by
    have hrad : ∫⁻ x : X3, ENNReal.ofReal (|u x| ^ (2 : ℕ)) ∂volume = ENNReal.ofReal (4 * Real.pi) * I2 := by
      have hae : (fun x : X3 => ENNReal.ofReal (|u x| ^ (2 : ℕ))) =ᵐ[volume]
          fun x => ENNReal.ofReal (g ‖x‖ ^ 2) := by
        filter_upwards [hg_ae] with x hx
        rw [hx, abs_of_nonneg (hg_nn ‖x‖)]
      have hm_g2 : Measurable (fun s : ℝ => ENNReal.ofReal (g s ^ 2)) :=
        ENNReal.measurable_ofReal.comp (hg_meas.pow_const 2)
      rw [lintegral_congr_ae hae, lintegral_X3_radial hm_g2]
      congr 1
      refine setLIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
      rw [← ENNReal.ofReal_mul (sq_nonneg s)]
    have hle1 : ENNReal.ofReal (4 * Real.pi) * I2 ≤ ENNReal.ofReal 112 := by
      rw [← hrad, ← ofReal_integral_eq_lintegral_ofReal hA_int (ae_of_all _ fun _ => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hA_lt.le
    calc I2 = ENNReal.ofReal (1 / (4 * Real.pi)) * (ENNReal.ofReal (4 * Real.pi) * I2) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel (by positivity),
              ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (1 / (4 * Real.pi)) * ENNReal.ofReal 112 :=
          mul_le_mul_of_nonneg_left hle1 zero_le
      _ = ENNReal.ofReal (28 / Real.pi) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [Real.pi_ne_zero]; ring
  -- Decay g(s) → 0 and h(s) → 0 at ∞
  have hg_lim0 : Tendsto g atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (84 / (Real.pi * ε ^ 2) + 1)
    refine ⟨max (N : ℝ) 1, fun R hR => ?_⟩
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hR)
    have hR3 : ENNReal.ofReal (R ^ 3 / 3 * g R ^ 2) ≤ ENNReal.ofReal (28 / Real.pi) := by
      have hs2 : ∫⁻ s in Set.Ioo (0 : ℝ) R, ENNReal.ofReal (s ^ 2 * g R ^ 2) ∂volume =
          ENNReal.ofReal (R ^ 3 / 3 * g R ^ 2) := by
        have hcont : ContinuousOn (fun s : ℝ => s ^ 2 * g R ^ 2) (Set.Icc 0 R) :=
          (continuous_pow 2).continuousOn.mul continuousOn_const
        rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
            (ae_of_all _ fun _ => by positivity),
            setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR_pos.le,
            intervalIntegral.integral_mul_const, integral_pow]
        norm_num
      rw [← hs2]
      calc ∫⁻ s in Set.Ioo (0 : ℝ) R, ENNReal.ofReal (s ^ 2 * g R ^ 2) ∂volume
          ≤ ∫⁻ s in Set.Ioo (0 : ℝ) R, ENNReal.ofReal (s ^ 2 * g s ^ 2) ∂volume :=
            setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun s hs =>
              ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (hg_nn R) (hg_anti hs.2.le) 2) (sq_nonneg s)))
        _ ≤ I2 := lintegral_mono_set (fun _ hs => hs.1)
        _ ≤ ENNReal.ofReal (28 / Real.pi) := hI2_le
    have hreal : R ^ 3 / 3 * g R ^ 2 ≤ 28 / Real.pi :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hR3
    have hR1 : 1 ≤ R := le_trans (le_max_right _ _) hR
    have hR_le_R3 : R ≤ R ^ 3 := by nlinarith [sq_nonneg R]
    have hR_gt : 84 / (Real.pi * ε ^ 2) < R := by
      have : (N : ℝ) ≤ R := le_trans (le_max_left _ _) hR
      linarith
    have hgt3 : 84 / (Real.pi * ε ^ 2) < R ^ 3 := lt_of_lt_of_le hR_gt hR_le_R3
    have hg2_lt : g R ^ 2 < ε ^ 2 := by
      have h1 : 84 < R ^ 3 * (Real.pi * ε ^ 2) := (div_lt_iff₀ (by positivity)).mp hgt3
      have h2 : R ^ 3 / 3 * g R ^ 2 * Real.pi ≤ 28 := (le_div_iff₀ Real.pi_pos).mp hreal
      have h3 : R ^ 3 * Real.pi * g R ^ 2 < R ^ 3 * Real.pi * ε ^ 2 := by linarith
      exact lt_of_mul_lt_mul_left h3 (by positivity)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg_nn R)]
    nlinarith [hg_nn R]
  have hh_lim0 : Tendsto h atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ => t ^ ((3 : ℝ) / 2)) 0 :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).continuousAt
    have h1 := hcont.tendsto.comp hg_lim0
    rw [Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0)] at h1
    exact h1
  -- Helper: L(x) = ∫⁻ y, ofReal(K(x - y) * |u y|^(3/2))
  let L : X3 → ℝ≥0∞ := fun x => ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y) * |u y| ^ ((3 : ℝ) / 2)) ∂volume
  have hL_eq_h : ∀ x : X3, L x = ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y) * h ‖y‖) ∂volume := fun x => by
    refine lintegral_congr_ae ?_
    filter_upwards [hh_ae] with y hy; rw [hy]
  have hpot_of_L : ∀ x : X3, L x < ⊤ →
      0 ≤ potentialFun u x ∧ ENNReal.ofReal (potentialFun u x) = L x := by
    intro x hLx
    have hm_int : AEStronglyMeasurable (fun y : X3 => KFun (x - y) * |u y| ^ ((3 : ℝ) / 2)) volume :=
      ((KFun_measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable).mul
        (((hu.1.1.aestronglyMeasurable.norm).aemeasurable.pow_const ((3 : ℝ) / 2)).aestronglyMeasurable)
    have hnn_int : ∀ y : X3, 0 ≤ KFun (x - y) * |u y| ^ ((3 : ℝ) / 2) :=
      fun y => mul_nonneg (KFun_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
    have hint : Integrable (fun y : X3 => KFun (x - y) * |u y| ^ ((3 : ℝ) / 2)) volume := by
      refine ⟨hm_int, ?_⟩
      unfold HasFiniteIntegral
      have heq : (fun y : X3 => ‖KFun (x - y) * |u y| ^ ((3 : ℝ) / 2)‖ₑ) =
          fun y => ENNReal.ofReal (KFun (x - y) * |u y| ^ ((3 : ℝ) / 2)) := by
        funext y; exact Real.eNorm_eq_ofReal (hnn_int y)
      rwa [heq]
    exact ⟨integral_nonneg hnn_int, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn_int)⟩
  -- Step 1: Radial Hölder bound L(x) ≤ ofReal ((11 / 2) * ‖x‖ ^ (-5/4)) for all x ≠ 0
  have hV_r54 : ∀ x : X3, x ≠ 0 →
      L x ≤ ENNReal.ofReal ((11 / 2 : ℝ) * ‖x‖ ^ (-(5 : ℝ) / 4)) := by
    intro x hx
    let r : ℝ := ‖x‖
    have hr : 0 < r := norm_pos_iff.mpr hx
    rw [hL_eq_h x, potential_radial_pos_lintegral hh_meas hh_nn hx]
    let fA : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (s ^ ((3 : ℝ) / 2) * h s)
    let fB : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (s ^ (-(1 : ℝ) / 2) * Real.log (|(r + s) / (r - s)|))
    have hfA_meas : Measurable fA :=
      ENNReal.measurable_ofReal.comp ((measurable_id.pow_const _).mul hh_meas)
    have hfB_meas : Measurable fB :=
      ENNReal.measurable_ofReal.comp ((measurable_id.pow_const _).mul
        (Real.measurable_log.comp (continuous_abs.measurable.comp
          ((measurable_const.add measurable_id).div (measurable_const.sub measurable_id)))))
    have hprod_eq : ∀ s ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal (s * h s * Real.log (|(r + s) / (r - s)|)) = fA s * fB s := by
      intro s hs
      have hs0 : 0 < s := hs
      dsimp only [fA, fB]
      rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hs0.le _) (hh_nn s))]
      congr 1
      have hsp : s ^ ((3 : ℝ) / 2) * s ^ (-(1 : ℝ) / 2) = s := by
        rw [← Real.rpow_add hs0]; norm_num
      linear_combination h s * Real.log (|(r + s) / (r - s)|) * hsp.symm
    have hholder : ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s * h s * Real.log (|(r + s) / (r - s)|)) ∂volume ≤
        (∫⁻ s in Set.Ioi (0 : ℝ), fA s ^ ((4 : ℝ) / 3) ∂volume) ^ ((3 : ℝ) / 4) *
        (∫⁻ s in Set.Ioi (0 : ℝ), fB s ^ (4 : ℝ) ∂volume) ^ ((1 : ℝ) / 4) := by
      rw [setLIntegral_congr_fun measurableSet_Ioi hprod_eq]
      have hpq : Real.HolderConjugate ((4 : ℝ) / 3) 4 := by constructor <;> norm_num
      have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Set.Ioi (0 : ℝ))) hpq
        hfA_meas.aemeasurable hfB_meas.aemeasurable
      simpa [one_div] using h1
    have hA_eq : ∫⁻ s in Set.Ioi (0 : ℝ), fA s ^ ((4 : ℝ) / 3) ∂volume = I2 := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      have hs0 : 0 < s := hs
      dsimp only [fA, h]
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg hs0.le _) (Real.rpow_nonneg (hg_nn s) _))
          (by norm_num)]
      congr 1
      rw [Real.mul_rpow (Real.rpow_nonneg hs0.le _) (Real.rpow_nonneg (hg_nn s) _),
          ← Real.rpow_mul hs0.le, ← Real.rpow_mul (hg_nn s),
          show ((3 : ℝ) / 2) * (4 / 3) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
    have hB_le : ∫⁻ s in Set.Ioi (0 : ℝ), fB s ^ (4 : ℝ) ∂volume ≤
        ENNReal.ofReal (120 * r ^ (-(1 : ℝ))) := by
      have hB_rew : ∫⁻ s in Set.Ioi (0 : ℝ), fB s ^ (4 : ℝ) ∂volume =
          ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ (-(2 : ℝ)) * (Real.log (|(r + s) / (r - s)|)) ^ 4) ∂volume := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
        have hs0 : 0 < s := hs
        dsimp only [fB]
        by_cases hsr : s = r
        · subst hsr; simp
        · have habs_ge : 1 ≤ |(r + s) / (r - s)| := by
            have h1 : |r - s| < |r + s| := by
              rw [abs_of_pos (add_pos hr hs0)]
              rcases le_or_gt s r with hle | hgt
              · rw [abs_of_nonneg (by linarith)]; linarith
              · rw [abs_of_neg (by linarith)]; linarith
            rw [abs_div]
            exact (one_le_div (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hsr)))).mpr h1.le
          have hnn : 0 ≤ s ^ (-(1 : ℝ) / 2) * Real.log (|(r + s) / (r - s)|) :=
            mul_nonneg (Real.rpow_nonneg hs0.le _) (Real.log_nonneg habs_ge)
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
              ← ENNReal.ofReal_pow hnn, mul_pow]
          congr 2
          rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; congr 1; norm_num
      rw [hB_rew]
      -- Substitute s = r * t on Ioi 0
      have himg : (fun t : ℝ => r * t) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
        ext s; simp only [Set.mem_image, Set.mem_Ioi]
        exact ⟨fun ⟨t, ht, hst⟩ => hst ▸ mul_pos hr ht,
          fun hs => ⟨s / r, div_pos hs hr, mul_div_cancel₀ s hr.ne'⟩⟩
      have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun u : ℝ => r * u) r (Set.Ioi (0 : ℝ)) t :=
        fun t _ => by simpa using ((hasDerivAt_id t).const_mul r).hasDerivWithinAt
      have hinj : Set.InjOn (fun u : ℝ => r * u) (Set.Ioi (0 : ℝ)) :=
        fun a _ b _ h => mul_left_cancel₀ hr.ne' h
      rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj]
      have hcongr : ∀ t ∈ Set.Ioi (0 : ℝ),
          ENNReal.ofReal |r| * ENNReal.ofReal ((r * t) ^ (-(2 : ℝ)) * (Real.log (|(r + r * t) / (r - r * t)|)) ^ 4) =
            ENNReal.ofReal (r ^ (-(1 : ℝ))) * ENNReal.ofReal (t ^ (-(2 : ℝ)) * (Real.log (|(1 + t) / (1 - t)|)) ^ 4) := by
        intro t ht
        have ht0 : 0 < t := ht
        rw [abs_of_pos hr, ← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
        congr 1
        have hfrac : (r + r * t) / (r - r * t) = (1 + t) / (1 - t) := by
          have h1 : r + r * t = r * (1 + t) := by ring
          have h2 : r - r * t = r * (1 - t) := by ring
          rw [h1, h2, mul_div_mul_left _ _ hr.ne']
        have hpow : r * (r * t) ^ (-(2 : ℝ)) = r ^ (-(1 : ℝ)) * t ^ (-(2 : ℝ)) := by
          rw [Real.mul_rpow hr.le ht0.le, ← mul_assoc]
          congr 1
          conv_lhs => arg 1; rw [← Real.rpow_one r]
          rw [← Real.rpow_add hr]; congr 1; norm_num
        rw [hfrac, ← mul_assoc, hpow, mul_assoc]
      have hmK : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (-(2 : ℝ)) * (Real.log (|(1 + t) / (1 - t)|)) ^ 4)) :=
        ENNReal.measurable_ofReal.comp ((measurable_id.pow_const _).mul
          ((Real.measurable_log.comp (continuous_abs.measurable.comp
            ((measurable_const.add measurable_id).div (measurable_const.sub measurable_id)))).pow_const 4))
      rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, lintegral_const_mul _ hmK]
      calc ENNReal.ofReal (r ^ (-(1 : ℝ))) * _
          ≤ ENNReal.ofReal (r ^ (-(1 : ℝ))) * ENNReal.ofReal 120 :=
            mul_le_mul_of_nonneg_left K4_bound zero_le
        _ = ENNReal.ofReal (120 * r ^ (-(1 : ℝ))) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), mul_comm]
    -- Combine bounds and verify constant ≤ 11/2
    calc ENNReal.ofReal (1 / (Real.pi * r)) *
            ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s * h s * Real.log (|(r + s) / (r - s)|)) ∂volume
        ≤ ENNReal.ofReal (1 / (Real.pi * r)) *
            ((ENNReal.ofReal (28 / Real.pi)) ^ ((3 : ℝ) / 4) *
              (ENNReal.ofReal (120 * r ^ (-(1 : ℝ)))) ^ ((1 : ℝ) / 4)) := by
          refine mul_le_mul_of_nonneg_left (hholder.trans ?_) zero_le
          rw [hA_eq]
          exact mul_le_mul' (ENNReal.rpow_le_rpow hI2_le (by norm_num))
            (ENNReal.rpow_le_rpow hB_le (by norm_num))
      _ = ENNReal.ofReal ((1 / Real.pi) * (28 / Real.pi) ^ ((3 : ℝ) / 4) * 120 ^ ((1 : ℝ) / 4) *
            r ^ (-(5 : ℝ) / 4)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
              ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le]
          have hr_comb : (1 / r) * r ^ (-(1 : ℝ) * (1 / 4)) = r ^ (-(5 : ℝ) / 4) := by
            rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hr]; congr 1; norm_num
          have h1 : 1 / (Real.pi * r) = (1 / Real.pi) * (1 / r) := by ring
          rw [h1]; linear_combination (1 / Real.pi) * (28 / Real.pi) ^ ((3 : ℝ) / 4) * 120 ^ ((1 : ℝ) / 4) * hr_comb
      _ ≤ ENNReal.ofReal ((11 / 2 : ℝ) * r ^ (-(5 : ℝ) / 4)) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr.le _))
          have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
          have hC4 : ((1 / Real.pi) * (28 / Real.pi) ^ ((3 : ℝ) / 4) * 120 ^ ((1 : ℝ) / 4)) ^ 4 ≤ (11 / 2 : ℝ) ^ 4 := by
            have h28 : ((28 / Real.pi) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = (28 / Real.pi) ^ 3 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
                  show ((3 : ℝ) / 4) * (4 : ℕ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            have h120 : ((120 : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = 120 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                  show ((1 : ℝ) / 4) * (4 : ℕ) = 1 by norm_num, Real.rpow_one]
            rw [mul_pow, mul_pow, h28, h120]
            have hdiv : (1 / Real.pi) ^ 4 * (28 / Real.pi) ^ 3 * 120 = 28 ^ 3 * 120 / Real.pi ^ 7 := by
              field_simp [Real.pi_ne_zero]
            rw [hdiv, div_le_iff₀ (pow_pos Real.pi_pos 7)]
            have hpi7 : (3.14 : ℝ) ^ 7 < Real.pi ^ 7 := pow_lt_pow_left₀ hpi (by norm_num) (by norm_num)
            have hnum : (28 : ℝ) ^ 3 * 120 ≤ (11 / 2 : ℝ) ^ 4 * (3.14 : ℝ) ^ 7 := by norm_num
            nlinarith
          by_contra hgt; push Not at hgt
          have := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 4 ≠ 0)
          linarith
  -- Pointwise EL lower bound on g: for a.e. x, g ‖x‖^(1/2) + g ‖x‖^(5/2) ≤ potentialFun u x
  have hEL_ae : ∀ᵐ x ∂volume, (g ‖x‖) ^ ((1 : ℝ) / 2) + (g ‖x‖) ^ ((5 : ℝ) / 2) ≤ potentialFun u x := by
    filter_upwards [hu.2.2.1, hg_ae] with x hEL hx
    rw [hx] at hEL
    by_cases hg0 : g ‖x‖ = 0
    · rw [hg0, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), add_zero]
      exact integral_nonneg fun y => mul_nonneg (KFun_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
    · have hpos : 0 < g ‖x‖ := lt_of_le_of_ne (hg_nn ‖x‖) (Ne.symm hg0)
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
        have heq : ((3 : ℝ) / 2) - 1 = 1 / 2 := by norm_num
        rw [heq, mul_div_cancel_right₀ _ hrt.ne']
      rw [← h1, hEL, h2]
  -- Helper: from ∀ᵐ x, P x and positive measure of annulus, extract witness
  have hEL_le_of_bound : ∀ {r B : ℝ}, 0 < r → (∀ x : X3, r / 2 < ‖x‖ → ‖x‖ < r → potentialFun u x ≤ B) →
      (g r) ^ ((1 : ℝ) / 2) + (g r) ^ ((5 : ℝ) / 2) ≤ B := by
    intro r B hr hB
    let A : Set X3 := {x : X3 | r / 2 < ‖x‖ ∧ ‖x‖ < r}
    have hposA : 0 < (volume : Measure X3) A := volume_annulus_pos_X3 (by linarith) (by linarith)
    have hne : (A ∩ {x : X3 | (g ‖x‖) ^ ((1 : ℝ) / 2) + (g ‖x‖) ^ ((5 : ℝ) / 2) ≤ potentialFun u x}).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hsub : A ⊆ {x : X3 | ¬ ((g ‖x‖) ^ ((1 : ℝ) / 2) + (g ‖x‖) ^ ((5 : ℝ) / 2) ≤ potentialFun u x)} := by
        intro x hx hP; exact Set.eq_empty_iff_forall_notMem.mp hemp x ⟨hx, hP⟩
      have h0 : (volume : Measure X3) A = 0 := measure_mono_null hsub (ae_iff.mp hEL_ae)
      exact hposA.ne' h0
    obtain ⟨x, ⟨hx1, hx2⟩, hxEL⟩ := hne
    have hgr : g r ≤ g ‖x‖ := hg_anti hx2.le
    calc (g r) ^ ((1 : ℝ) / 2) + (g r) ^ ((5 : ℝ) / 2)
        ≤ (g ‖x‖) ^ ((1 : ℝ) / 2) + (g ‖x‖) ^ ((5 : ℝ) / 2) := by
          exact add_le_add (Real.rpow_le_rpow (hg_nn r) hgr (by norm_num))
            (Real.rpow_le_rpow (hg_nn r) hgr (by norm_num))
      _ ≤ potentialFun u x := hxEL
      _ ≤ B := hB x hx1 hx2
  -- Also exact radial bound without factor 2 (for Step 3 bootstrap)
  have hEL_le_of_monotone : ∀ {r : ℝ} {Φ : ℝ → ℝ}, 0 < r → ContinuousAt Φ r →
      (∀ x : X3, x ≠ 0 → potentialFun u x ≤ Φ ‖x‖) →
      (g r) ^ ((1 : ℝ) / 2) + (g r) ^ ((5 : ℝ) / 2) ≤ Φ r := by
    intro r Φ hr hΦcont hΦ
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [Metric.continuousAt_iff] at hΦcont
    obtain ⟨δ, hδ, hδ_lt⟩ := hΦcont ε hε
    let a : ℝ := max (r / 2) (r - δ / 2)
    have ha_nn : 0 ≤ a := le_trans (by linarith) (le_max_left _ _)
    have ha_lt : a < r := max_lt (by linarith) (by linarith)
    let A : Set X3 := {x : X3 | a < ‖x‖ ∧ ‖x‖ < r}
    have hposA : 0 < (volume : Measure X3) A := volume_annulus_pos_X3 ha_nn ha_lt
    have hne : (A ∩ {x : X3 | (g ‖x‖) ^ ((1 : ℝ) / 2) + (g ‖x‖) ^ ((5 : ℝ) / 2) ≤ potentialFun u x}).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hsub : A ⊆ {x : X3 | ¬ ((g ‖x‖) ^ ((1 : ℝ) / 2) + (g ‖x‖) ^ ((5 : ℝ) / 2) ≤ potentialFun u x)} :=
        fun x hx hP => Set.eq_empty_iff_forall_notMem.mp hemp x ⟨hx, hP⟩
      exact hposA.ne' (measure_mono_null hsub (ae_iff.mp hEL_ae))
    obtain ⟨x, ⟨hx1, hx2⟩, hxEL⟩ := hne
    have hx_ne : x ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt ha_nn hx1)
    have hdist : dist ‖x‖ r < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have : r - δ / 2 < ‖x‖ := lt_of_le_of_lt (le_max_right _ _) hx1
      linarith
    have hΦx : Φ ‖x‖ ≤ Φ r + ε := by
      have := hδ_lt hdist; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
    have hgr : g r ≤ g ‖x‖ := hg_anti hx2.le
    calc (g r) ^ ((1 : ℝ) / 2) + (g r) ^ ((5 : ℝ) / 2)
        ≤ (g ‖x‖) ^ ((1 : ℝ) / 2) + (g ‖x‖) ^ ((5 : ℝ) / 2) := by
          exact add_le_add (Real.rpow_le_rpow (hg_nn r) hgr (by norm_num))
            (Real.rpow_le_rpow (hg_nn r) hgr (by norm_num))
      _ ≤ potentialFun u x := hxEL
      _ ≤ Φ ‖x‖ := hΦ x hx_ne
      _ ≤ Φ r + ε := hΦx
  -- Step 2: V(0) < ∞, V(x) ≤ V(0) ≤ 3
  have hV_r54_real : ∀ x : X3, x ≠ 0 →
      0 ≤ potentialFun u x ∧ potentialFun u x ≤ (11 / 2 : ℝ) * ‖x‖ ^ (-(5 : ℝ) / 4) := by
    intro x hx
    have hLx := hV_r54 x hx
    have hfin : L x < ⊤ := lt_of_le_of_lt hLx ENNReal.ofReal_lt_top
    obtain ⟨hnn, hof⟩ := hpot_of_L x hfin
    rw [← hof] at hLx
    exact ⟨hnn, (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hLx⟩
  have hL0_lt : L 0 < ⊤ := by
    rw [hL_eq_h 0, potential_radial_zero_lintegral hh_meas hh_nn]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hsplit : Set.Ioi (0 : ℝ) =ᵐ[volume] Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
      refine ae_eq_set.mpr ⟨?_, ?_⟩
      · have hsub : Set.Ioi (0 : ℝ) \ (Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ)) ⊆ ({1} : Set ℝ) := by
          intro s ⟨hs, hnot⟩
          simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ioi, Set.mem_singleton_iff] at hnot ⊢
          by_contra hne
          rcases lt_or_gt_of_ne hne with h1 | h1
          · exact hnot (Or.inl ⟨hs, h1⟩)
          · exact hnot (Or.inr h1)
        exact measure_mono_null hsub (measure_singleton 1)
      · have hemp : (Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ)) \ Set.Ioi (0 : ℝ) = ∅ := by
          ext s; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_Ioo, Set.mem_Ioi,
            Set.mem_empty_iff_false, iff_false, not_and, not_not]
          rintro (⟨h1, _⟩ | h1); exact h1; exact lt_trans zero_lt_one h1
        rw [hemp, measure_empty]
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) :=
      Set.disjoint_left.mpr fun s hs1 hs2 => not_lt_of_gt hs1.2 hs2
    rw [setLIntegral_congr hsplit, lintegral_union measurableSet_Ioi hdisj]
    refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · -- On (0, 1): g(s)^(5/2) ≤ (11/2) * s^(-5/4) ⇒ g(s)^(3/2) ≤ (11/2)^(3/5) * s^(-3/4)
      have hbd1 : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (h s) ≤ ENNReal.ofReal ((11 / 2 : ℝ) ^ ((3 : ℝ) / 5)) * ENNReal.ofReal (s ^ (-(3 : ℝ) / 4)) := by
        intro s hs
        have hgs : (g s) ^ ((1 : ℝ) / 2) + (g s) ^ ((5 : ℝ) / 2) ≤ (11 / 2 : ℝ) * s ^ (-(5 : ℝ) / 4) := by
          refine hEL_le_of_monotone (Φ := fun t : ℝ => (11 / 2 : ℝ) * t ^ (-(5 : ℝ) / 4)) hs.1 ?_
            (fun x hx => (hV_r54_real x hx).2)
          exact continuousAt_const.mul ((Real.continuousAt_rpow_const s _ (Or.inl hs.1.ne')))
        have hg52 : (g s) ^ ((5 : ℝ) / 2) ≤ (11 / 2 : ℝ) * s ^ (-(5 : ℝ) / 4) := by
          linarith [Real.rpow_nonneg (hg_nn s) ((1 : ℝ) / 2)]
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (hg_nn s) _) hg52 (by norm_num : (0 : ℝ) ≤ 3 / 5)
        rw [← Real.rpow_mul (hg_nn s), Real.mul_rpow (by norm_num) (Real.rpow_nonneg hs.1.le _),
            ← Real.rpow_mul hs.1.le] at hpow
        have he1 : ((5 : ℝ) / 2) * (3 / 5) = 3 / 2 := by norm_num
        have he2 : (-(5 : ℝ) / 4) * (3 / 5) = -(3 : ℝ) / 4 := by norm_num
        rw [he1, he2] at hpow
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal hpow
      have h1 : ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (h s) ∂volume ≤
          ENNReal.ofReal ((11 / 2 : ℝ) ^ ((3 : ℝ) / 5)) * ENNReal.ofReal 4 := by
        calc ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (h s) ∂volume
            ≤ ∫⁻ s in Set.Ioo (0 : ℝ) 1,
                ENNReal.ofReal ((11 / 2 : ℝ) ^ ((3 : ℝ) / 5)) * ENNReal.ofReal (s ^ (-(3 : ℝ) / 4)) ∂volume :=
              setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ hbd1)
          _ = ENNReal.ofReal ((11 / 2 : ℝ) ^ ((3 : ℝ) / 5)) *
                ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (s ^ (-(3 : ℝ) / 4)) ∂volume :=
              lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
          _ ≤ ENNReal.ofReal ((11 / 2 : ℝ) ^ ((3 : ℝ) / 5)) * ENNReal.ofReal 4 :=
              mul_le_mul_of_nonneg_left lintegral_Ioo_rpow_neg_three_quarters zero_le'
      exact lt_of_le_of_lt h1 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    · -- On (1, ∞): Hölder with L^2 and s^(-6)
      have hpq : Real.HolderConjugate ((4 : ℝ) / 3) 4 := by constructor <;> norm_num
      let fA : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (s ^ ((3 : ℝ) / 2) * h s)
      let fB : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (s ^ (-(3 : ℝ) / 2))
      have hprod : ∀ s ∈ Set.Ioi (1 : ℝ), ENNReal.ofReal (h s) = fA s * fB s := by
        intro s hs
        have hs0 : 0 < s := lt_trans zero_lt_one hs
        dsimp only [fA, fB]
        rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hs0.le _) (hh_nn s))]
        congr 1
        have hsp : s ^ ((3 : ℝ) / 2) * s ^ (-(3 : ℝ) / 2) = 1 := by
          rw [← Real.rpow_add hs0]; norm_num
        linear_combination h s * hsp.symm
      rw [setLIntegral_congr_fun measurableSet_Ioi hprod]
      have hfA_m : Measurable fA :=
        ENNReal.measurable_ofReal.comp ((measurable_id.pow_const ((3 : ℝ) / 2)).mul hh_meas)
      have hfB_m : Measurable fB :=
        ENNReal.measurable_ofReal.comp (measurable_id.pow_const (-(3 : ℝ) / 2))
      have hhold : ∫⁻ s in Set.Ioi (1 : ℝ), fA s * fB s ∂volume ≤
          (∫⁻ s in Set.Ioi (1 : ℝ), fA s ^ ((4 : ℝ) / 3) ∂volume) ^ ((3 : ℝ) / 4) *
            (∫⁻ s in Set.Ioi (1 : ℝ), fB s ^ (4 : ℝ) ∂volume) ^ ((1 : ℝ) / 4) := by
        have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Set.Ioi (1 : ℝ))) hpq
          hfA_m.aemeasurable hfB_m.aemeasurable
        simpa [Pi.mul_apply, show (1 : ℝ) / ((4 : ℝ) / 3) = (3 : ℝ) / 4 by norm_num] using h1
      have hA_le : ∫⁻ s in Set.Ioi (1 : ℝ), fA s ^ ((4 : ℝ) / 3) ∂volume ≤ I2 := by
        have hrew : ∀ s ∈ Set.Ioi (1 : ℝ), fA s ^ ((4 : ℝ) / 3) = ENNReal.ofReal (s ^ 2 * g s ^ 2) := by
          intro s hs
          have hs0 : 0 < s := lt_trans zero_lt_one hs
          dsimp only [fA, h]
          rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg hs0.le _) (Real.rpow_nonneg (hg_nn s) _))
              (by norm_num),
              Real.mul_rpow (Real.rpow_nonneg hs0.le _) (Real.rpow_nonneg (hg_nn s) _),
              ← Real.rpow_mul hs0.le, ← Real.rpow_mul (hg_nn s),
              show ((3 : ℝ) / 2) * (4 / 3) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
        rw [setLIntegral_congr_fun measurableSet_Ioi hrew]
        exact lintegral_mono_set (fun s (hs : 1 < s) => Set.mem_Ioi.mpr (lt_trans zero_lt_one hs))
      have hB_eq : ∫⁻ s in Set.Ioi (1 : ℝ), fB s ^ (4 : ℝ) ∂volume = ENNReal.ofReal (1 / 5) := by
        have hrew : ∀ s ∈ Set.Ioi (1 : ℝ), fB s ^ (4 : ℝ) = ENNReal.ofReal (s ^ (-(6 : ℝ))) := by
          intro s hs
          have hs0 : 0 < s := lt_trans zero_lt_one hs
          dsimp only [fB]
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hs0.le _) (by norm_num),
              ← Real.rpow_mul hs0.le]; norm_num
        rw [setLIntegral_congr_fun measurableSet_Ioi hrew, lintegral_Ioi_rpow_neg zero_lt_one (by norm_num : (1 : ℝ) < 6)]
        norm_num
      refine lt_of_le_of_lt hhold ?_
      rw [hB_eq]
      exact ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (lt_of_le_of_lt (hA_le.trans hI2_le) ENNReal.ofReal_lt_top).ne)
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
  -- Layer-cake: L(x) ≤ L(0) for ALL x : X3!
  have hL_le_L0 : ∀ x : X3, L x ≤ L 0 := by
    intro x
    by_cases hx : x = 0
    · subst hx; exact le_rfl
    · have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
      rw [hL_eq_h x, hL_eq_h 0, potential_radial_pos_lintegral hh_meas hh_nn hx,
          potential_radial_zero_lintegral hh_meas hh_nn]
      have hball : ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s * Real.log (|(‖x‖ + s) / (‖x‖ - s)|)) *
            ENNReal.ofReal (h s) ∂volume ≤
          ENNReal.ofReal (2 * ‖x‖) * ∫⁻ s in Set.Ioi (0 : ℝ), (1 : ℝ≥0∞) * ENNReal.ofReal (h s) ∂volume :=
        lintegral_antitone_le_of_ball hh_anti hh_nn hh_lim0
          (ENNReal.measurable_ofReal.comp (measurable_id.mul (Real.measurable_log.comp
            (continuous_abs.measurable.comp ((measurable_const.add measurable_id).div
              (measurable_const.sub measurable_id))))))
          measurable_const (by positivity) (fun R hR => G_ball_le_linear hr hR)
      have hcongr1 : ∀ s ∈ Set.Ioi (0 : ℝ),
          ENNReal.ofReal (s * h s * Real.log (|(‖x‖ + s) / (‖x‖ - s)|)) =
            ENNReal.ofReal (s * Real.log (|(‖x‖ + s) / (‖x‖ - s)|)) * ENNReal.ofReal (h s) := by
        intro s hs
        have hs0 : 0 < s := hs
        rw [← ENNReal.ofReal_mul (mul_nonneg hs0.le ?_)]
        · congr 1; ring
        · by_cases hsr : s = ‖x‖
          · subst hsr; simp
          · have habs_ge : 1 ≤ |(‖x‖ + s) / (‖x‖ - s)| := by
              rw [abs_div, one_le_div (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hsr)))]
              rw [abs_of_pos (add_pos hr hs0)]
              rcases le_or_gt s ‖x‖ with hle | hgt
              · rw [abs_of_nonneg (by linarith)]; linarith
              · rw [abs_of_neg (by linarith)]; linarith
            exact Real.log_nonneg habs_ge
      rw [setLIntegral_congr_fun measurableSet_Ioi hcongr1]
      calc ENNReal.ofReal (1 / (Real.pi * ‖x‖)) * _
          ≤ ENNReal.ofReal (1 / (Real.pi * ‖x‖)) * (ENNReal.ofReal (2 * ‖x‖) *
              ∫⁻ s in Set.Ioi (0 : ℝ), (1 : ℝ≥0∞) * ENNReal.ofReal (h s) ∂volume) :=
            mul_le_mul_of_nonneg_left hball zero_le'
        _ = ENNReal.ofReal (2 / Real.pi) * ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (h s) ∂volume := by
            simp only [one_mul]
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2; field_simp [Real.pi_ne_zero, hr.ne']
  -- Deduce 0 ≤ V(x) ≤ V(0) for ALL x : X3
  obtain ⟨hV0_nn, hV0_of⟩ := hpot_of_L 0 hL0_lt
  have hV_le_V0 : ∀ x : X3, 0 ≤ potentialFun u x ∧ potentialFun u x ≤ potentialFun u 0 := by
    intro x
    obtain ⟨hnn, hof⟩ := hpot_of_L x (lt_of_le_of_lt (hL_le_L0 x) hL0_lt)
    refine ⟨hnn, ?_⟩
    have hle := hL_le_L0 x
    rw [← hof, ← hV0_of] at hle
    exact (ENNReal.ofReal_le_ofReal_iff hV0_nn).mp hle
  -- Deduce V(0) ≤ 3 via M = sSup (g '' Ioi 0) and 2-piece Hölder!
  have hV0_le_3 : potentialFun u 0 ≤ 3 := by
    have hgr_le : ∀ r : ℝ, 0 < r → (g r) ^ ((1 : ℝ) / 2) + (g r) ^ ((5 : ℝ) / 2) ≤ potentialFun u 0 :=
      fun r hr => hEL_le_of_bound hr fun x _ _ => (hV_le_V0 x).2
    have hbdd : BddAbove (g '' Set.Ioi (0 : ℝ)) := by
      refine ⟨(potentialFun u 0) ^ 2, ?_⟩
      rintro _ ⟨r, hr, rfl⟩
      have h1 : (g r) ^ ((1 : ℝ) / 2) ≤ potentialFun u 0 := by
        linarith [hgr_le r hr, Real.rpow_nonneg (hg_nn r) ((5 : ℝ) / 2)]
      have h2 := pow_le_pow_left₀ (Real.rpow_nonneg (hg_nn r) _) h1 2
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (hg_nn r), show ((1 : ℝ) / 2) * (2 : ℕ) = 1 by norm_num,
           Real.rpow_one] at h2
    let M : ℝ := sSup (g '' Set.Ioi (0 : ℝ))
    have hM_nn : 0 ≤ M := le_trans (hg_nn 1) (le_csSup hbdd ⟨1, (zero_lt_one : (0 : ℝ) < 1), rfl⟩)
    have hg_le_M : ∀ r : ℝ, 0 < r → g r ≤ M := fun r hr => le_csSup hbdd ⟨r, hr, rfl⟩
    by_cases hM0 : M = 0
    · have hg0_all : ∀ s ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (h s) = 0 := by
        intro s hs
        have hgs : g s = 0 := le_antisymm (hM0 ▸ hg_le_M s hs) (hg_nn s)
        simp [h, hgs, Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0)]
      have hL0z : L 0 = 0 := by
        rw [hL_eq_h 0, potential_radial_zero_lintegral hh_meas hh_nn,
            setLIntegral_congr_fun measurableSet_Ioi hg0_all, lintegral_zero, mul_zero]
      rw [hL0z] at hV0_of
      have hV0z : potentialFun u 0 = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp hV0_of) hV0_nn
      linarith
    · have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
      have hM_EL : M ^ ((1 : ℝ) / 2) + M ^ ((5 : ℝ) / 2) ≤ potentialFun u 0 := by
        by_contra hlt; push Not at hlt
        let Φ : ℝ → ℝ := fun t => t ^ ((1 : ℝ) / 2) + t ^ ((5 : ℝ) / 2)
        have hΦ_cont : ContinuousAt Φ M :=
          (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt.add
            (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 5 / 2)).continuousAt
        have hlt_eps : 0 < Φ M - potentialFun u 0 := sub_pos.mpr hlt
        obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp hΦ_cont (Φ M - potentialFun u 0) hlt_eps
        have hne : (g '' Set.Ioi (0 : ℝ)).Nonempty := ⟨g 1, 1, (zero_lt_one : (0 : ℝ) < 1), rfl⟩
        obtain ⟨y, ⟨r, hr, rfl⟩, hy⟩ := (lt_csSup_iff hbdd hne).mp (by linarith : M - δ < M)
        have hdist : dist (g r) M < δ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hg_le_M r hr))]; linarith
        have hΦr := hδ_lt hdist
        rw [Real.dist_eq] at hΦr
        have h1 : potentialFun u 0 < Φ (g r) := by linarith [(abs_lt.mp hΦr).1]
        linarith [hgr_le r hr]
      -- 2-piece Hölder at R = c^(4/9) * M^(-2/3)
      let c : ℝ := (28 / Real.pi) ^ ((3 : ℝ) / 4) * (1 / 5 : ℝ) ^ ((1 : ℝ) / 4)
      have hc_pos : 0 < c := by positivity
      let R : ℝ := c ^ ((4 : ℝ) / 9) * M ^ (-(2 : ℝ) / 3)
      have hR_pos : 0 < R := by positivity
      have hsplitR : Set.Ioi (0 : ℝ) =ᵐ[volume] Set.Ioo (0 : ℝ) R ∪ Set.Ioi R := by
        refine ae_eq_set.mpr ⟨?_, ?_⟩
        · have hsub : Set.Ioi (0 : ℝ) \ (Set.Ioo (0 : ℝ) R ∪ Set.Ioi R) ⊆ ({R} : Set ℝ) := by
            intro s ⟨hs, hnot⟩
            simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ioi, Set.mem_singleton_iff] at hnot ⊢
            by_contra hne
            rcases lt_or_gt_of_ne hne with h1 | h1
            · exact hnot (Or.inl ⟨hs, h1⟩)
            · exact hnot (Or.inr h1)
          exact measure_mono_null hsub (measure_singleton R)
        · have hemp : (Set.Ioo (0 : ℝ) R ∪ Set.Ioi R) \ Set.Ioi (0 : ℝ) = ∅ := by
            ext s; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_Ioo, Set.mem_Ioi,
              Set.mem_empty_iff_false, iff_false, not_and, not_not]
            rintro (⟨h1, _⟩ | h1); exact h1; exact lt_trans hR_pos h1
          rw [hemp, measure_empty]
      have hdisjR : Disjoint (Set.Ioo (0 : ℝ) R) (Set.Ioi R) :=
        Set.disjoint_left.mpr fun s hs1 hs2 => not_lt_of_gt hs1.2 hs2
      have hinner : ∫⁻ s in Set.Ioo (0 : ℝ) R, ENNReal.ofReal (h s) ∂volume ≤
          ENNReal.ofReal (R * M ^ ((3 : ℝ) / 2)) := by
        calc ∫⁻ s in Set.Ioo (0 : ℝ) R, ENNReal.ofReal (h s) ∂volume
            ≤ ∫⁻ _ in Set.Ioo (0 : ℝ) R, ENNReal.ofReal (M ^ ((3 : ℝ) / 2)) ∂volume :=
              setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun s hs =>
                ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hg_nn s) (hg_le_M s hs.1) (by norm_num)))
          _ = ENNReal.ofReal (R * M ^ ((3 : ℝ) / 2)) := by
              rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by positivity), mul_comm]
      have houter : ∫⁻ s in Set.Ioi R, ENNReal.ofReal (h s) ∂volume ≤
          ENNReal.ofReal (c * R ^ (-(5 : ℝ) / 4)) := by
        have hpq : Real.HolderConjugate ((4 : ℝ) / 3) 4 := by constructor <;> norm_num
        let fA : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (s ^ ((3 : ℝ) / 2) * h s)
        let fB : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (s ^ (-(3 : ℝ) / 2))
        have hprod : ∀ s ∈ Set.Ioi R, ENNReal.ofReal (h s) = fA s * fB s := by
          intro s hs
          have hs0 : 0 < s := lt_trans hR_pos hs
          dsimp only [fA, fB]
          rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hs0.le _) (hh_nn s))]
          congr 1
          have hsp : s ^ ((3 : ℝ) / 2) * s ^ (-(3 : ℝ) / 2) = 1 := by
            rw [← Real.rpow_add hs0]; norm_num
          linear_combination h s * hsp.symm
        rw [setLIntegral_congr_fun measurableSet_Ioi hprod]
        have hfA_m : Measurable fA :=
          ENNReal.measurable_ofReal.comp ((measurable_id.pow_const ((3 : ℝ) / 2)).mul hh_meas)
        have hfB_m : Measurable fB :=
          ENNReal.measurable_ofReal.comp (measurable_id.pow_const (-(3 : ℝ) / 2))
        have hhold : ∫⁻ s in Set.Ioi R, fA s * fB s ∂volume ≤
            (∫⁻ s in Set.Ioi R, fA s ^ ((4 : ℝ) / 3) ∂volume) ^ ((3 : ℝ) / 4) *
              (∫⁻ s in Set.Ioi R, fB s ^ (4 : ℝ) ∂volume) ^ ((1 : ℝ) / 4) := by
          have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Set.Ioi R)) hpq
            hfA_m.aemeasurable hfB_m.aemeasurable
          simpa [Pi.mul_apply, show (1 : ℝ) / ((4 : ℝ) / 3) = (3 : ℝ) / 4 by norm_num] using h1
        have hA_le : ∫⁻ s in Set.Ioi R, fA s ^ ((4 : ℝ) / 3) ∂volume ≤ ENNReal.ofReal (28 / Real.pi) := by
          have hrew : ∀ s ∈ Set.Ioi R, fA s ^ ((4 : ℝ) / 3) = ENNReal.ofReal (s ^ 2 * g s ^ 2) := by
            intro s hs
            have hs0 : 0 < s := lt_trans hR_pos hs
            dsimp only [fA, h]
            rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg hs0.le _) (Real.rpow_nonneg (hg_nn s) _))
                (by norm_num),
                Real.mul_rpow (Real.rpow_nonneg hs0.le _) (Real.rpow_nonneg (hg_nn s) _),
                ← Real.rpow_mul hs0.le, ← Real.rpow_mul (hg_nn s),
                show ((3 : ℝ) / 2) * (4 / 3) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
          rw [setLIntegral_congr_fun measurableSet_Ioi hrew]
          exact (lintegral_mono_set (Set.Ioi_subset_Ioi hR_pos.le)).trans hI2_le
        have hB_eq : ∫⁻ s in Set.Ioi R, fB s ^ (4 : ℝ) ∂volume = ENNReal.ofReal (R ^ (-(5 : ℝ)) / 5) := by
          have hrew : ∀ s ∈ Set.Ioi R, fB s ^ (4 : ℝ) = ENNReal.ofReal (s ^ (-(6 : ℝ))) := by
            intro s hs
            have hs0 : 0 < s := lt_trans hR_pos hs
            dsimp only [fB]
            rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hs0.le _) (by norm_num),
                ← Real.rpow_mul hs0.le]; norm_num
          rw [setLIntegral_congr_fun measurableSet_Ioi hrew, lintegral_Ioi_rpow_neg hR_pos (by norm_num : (1 : ℝ) < 6)]
          congr 1; norm_num
        calc _ ≤ (ENNReal.ofReal (28 / Real.pi)) ^ ((3 : ℝ) / 4) *
                  (ENNReal.ofReal (R ^ (-(5 : ℝ)) / 5)) ^ ((1 : ℝ) / 4) := by
                rw [hB_eq] at hhold
                exact hhold.trans (mul_le_mul_of_nonneg_right
                  (ENNReal.rpow_le_rpow hA_le (by norm_num)) zero_le)
          _ = ENNReal.ofReal (c * R ^ (-(5 : ℝ) / 4)) := by
                rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
                    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
                    ← ENNReal.ofReal_mul (by positivity)]
                congr 1
                have hdiv : R ^ (-(5 : ℝ)) / 5 = (1 / 5 : ℝ) * R ^ (-(5 : ℝ)) := by ring
                rw [hdiv, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hR_pos.le _),
                    ← Real.rpow_mul hR_pos.le]
                dsimp only [c]
                have he : (-(5 : ℝ)) * (1 / 4) = -(5 : ℝ) / 4 := by norm_num
                rw [he]; ring
      have hterm_eq1 : R * M ^ ((3 : ℝ) / 2) = c ^ ((4 : ℝ) / 9) * M ^ ((5 : ℝ) / 6) := by
        dsimp only [R]; rw [mul_assoc, ← Real.rpow_add hM_pos]; congr 2; norm_num
      have hterm_eq2 : c * R ^ (-(5 : ℝ) / 4) = c ^ ((4 : ℝ) / 9) * M ^ ((5 : ℝ) / 6) := by
        dsimp only [R]
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hM_pos.le _),
            ← Real.rpow_mul hc_pos.le, ← Real.rpow_mul hM_pos.le, ← mul_assoc]
        conv_lhs => arg 1; arg 1; rw [← Real.rpow_one c]
        rw [← Real.rpow_add hc_pos]
        congr 1 <;> congr 1 <;> norm_num
      have hV0_le_M : potentialFun u 0 ≤ (4 / Real.pi) * c ^ ((4 : ℝ) / 9) * M ^ ((5 : ℝ) / 6) := by
        have hL0_le : ENNReal.ofReal (potentialFun u 0) ≤
            ENNReal.ofReal ((4 / Real.pi) * c ^ ((4 : ℝ) / 9) * M ^ ((5 : ℝ) / 6)) := by
          rw [hV0_of, hL_eq_h 0, potential_radial_zero_lintegral hh_meas hh_nn,
              setLIntegral_congr hsplitR, lintegral_union measurableSet_Ioi hdisjR]
          calc ENNReal.ofReal (2 / Real.pi) * _
              ≤ ENNReal.ofReal (2 / Real.pi) *
                  (ENNReal.ofReal (R * M ^ ((3 : ℝ) / 2)) + ENNReal.ofReal (c * R ^ (-(5 : ℝ) / 4))) :=
                mul_le_mul_of_nonneg_left (add_le_add hinner houter) zero_le'
            _ = ENNReal.ofReal ((4 / Real.pi) * c ^ ((4 : ℝ) / 9) * M ^ ((5 : ℝ) / 6)) := by
                rw [hterm_eq1, hterm_eq2, ← ENNReal.ofReal_add (by positivity) (by positivity),
                    ← ENNReal.ofReal_mul (by positivity)]
                congr 1; ring
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hL0_le
      -- Constant bound: (4 / π) * c^(4/9) ≤ 222 / 100
      have hconst_le : (4 / Real.pi) * c ^ ((4 : ℝ) / 9) ≤ 222 / 100 := by
        have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
        have hc4 : c ^ 4 ≤ (173 / 50 : ℝ) ^ 4 := by
          dsimp only [c]
          rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
          have h1 : (28 / Real.pi) ^ 3 * (1 / 5 : ℝ) = 28 ^ 3 / (5 * Real.pi ^ 3) := by
            field_simp [Real.pi_ne_zero]
          rw [h1, div_le_iff₀ (by positivity)]
          have hpi3 : (3.14 : ℝ) ^ 3 < Real.pi ^ 3 := pow_lt_pow_left₀ hpi (by norm_num) (by norm_num)
          have hnum : (28 : ℝ) ^ 3 ≤ (173 / 50 : ℝ) ^ 4 * (5 * (3.14 : ℝ) ^ 3) := by norm_num
          nlinarith
        have hc49 : c ^ ((4 : ℝ) / 9) ≤ 174 / 100 := by
          have hpow9 : (c ^ ((4 : ℝ) / 9)) ^ 9 ≤ (174 / 100 : ℝ) ^ 9 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hc_pos.le,
                show ((4 : ℝ) / 9) * (9 : ℕ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            have hnum : (173 / 50 : ℝ) ^ 4 ≤ (174 / 100 : ℝ) ^ 9 := by norm_num
            linarith
          by_contra hgt; push Not at hgt
          have := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 9 ≠ 0)
          linarith
        have h4pi : 4 / Real.pi ≤ 4 / 3.14 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi.le
        calc (4 / Real.pi) * c ^ ((4 : ℝ) / 9) ≤ (4 / 3.14) * (174 / 100) :=
              mul_le_mul h4pi hc49 (by positivity) (by positivity)
          _ ≤ 222 / 100 := by norm_num
      have hV0_222 : potentialFun u 0 ≤ (222 / 100 : ℝ) * M ^ ((5 : ℝ) / 6) :=
        hV0_le_M.trans (mul_le_mul_of_nonneg_right hconst_le (by positivity))
      -- Let s = M^(1/3): 1 + s^6 ≤ (222/100) * s ⇒ s < 27/25 ⇒ V(0) ≤ (222/100) * (27/25)^3 < 3!
      let s : ℝ := M ^ ((1 : ℝ) / 3)
      have hs_pos : 0 < s := by positivity
      have hs_ineq : 1 + s ^ 6 ≤ (222 / 100 : ℝ) * s := by
        have h1 : M ^ ((1 : ℝ) / 2) + M ^ ((5 : ℝ) / 2) ≤ (222 / 100 : ℝ) * M ^ ((5 : ℝ) / 6) :=
          hM_EL.trans hV0_222
        have hM12 : 0 < M ^ ((1 : ℝ) / 2) := by positivity
        have hdiv := div_le_div_of_nonneg_right h1 hM12.le
        rw [add_div, div_self hM12.ne', ← Real.rpow_sub hM_pos, mul_div_assoc, ← Real.rpow_sub hM_pos] at hdiv
        have he1 : (5 : ℝ) / 2 - 1 / 2 = ((2 : ℕ) : ℝ) := by norm_num
        have he2 : (5 : ℝ) / 6 - 1 / 2 = (1 : ℝ) / 3 := by norm_num
        rw [he1, he2, Real.rpow_natCast] at hdiv
        have hs6 : s ^ 6 = M ^ 2 := by
          dsimp only [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]; norm_num
        rw [hs6]; exact hdiv
      have hs_lt : s < 27 / 25 := by
        by_contra hge; push Not at hge
        let t : ℝ := s - 27 / 25
        have ht : 0 ≤ t := sub_nonneg.mpr hge
        have hpoly : 1 + s ^ 6 - (222 / 100 : ℝ) * s =
            1 + (t + 27 / 25) ^ 6 - (222 / 100 : ℝ) * (t + 27 / 25) := by dsimp only [t]; ring
        have hpos : 0 < 1 + (t + 27 / 25) ^ 6 - (222 / 100 : ℝ) * (t + 27 / 25) := by
          have hexp : 1 + (t + 27 / 25) ^ 6 - (222 / 100 : ℝ) * (t + 27 / 25) =
              t ^ 6 + (162 / 25) * t ^ 5 + (2187 / 125) * t ^ 4 + (78732 / 3125) * t ^ 3 +
              (1594323 / 78125) * t ^ 2 + (128827509 / 19531250) * t + (92419103 / 488281250) := by ring
          rw [hexp]; positivity
        linarith
      have hM56 : M ^ ((5 : ℝ) / 6) ≤ (27 / 25 : ℝ) ^ 3 := by
        have hM_eq : M ^ ((5 : ℝ) / 6) = s ^ ((5 : ℝ) / 2) := by
          dsimp only [s]; rw [← Real.rpow_mul hM_pos.le]; congr 1; norm_num
        rw [hM_eq]
        calc s ^ ((5 : ℝ) / 2) ≤ (27 / 25 : ℝ) ^ ((5 : ℝ) / 2) :=
              Real.rpow_le_rpow hs_pos.le hs_lt.le (by norm_num)
          _ ≤ (27 / 25 : ℝ) ^ ((3 : ℕ) : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = (27 / 25 : ℝ) ^ 3 := Real.rpow_natCast _ 3
      calc potentialFun u 0 ≤ (222 / 100 : ℝ) * M ^ ((5 : ℝ) / 6) := hV0_222
        _ ≤ (222 / 100 : ℝ) * (27 / 25 : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hM56 (by norm_num)
        _ ≤ 3 := by norm_num
  -- Step 3: ‖x‖^2 * V(x) ≤ 48 and Integrable (|u|^(3/2)) via R = 16 3-step bootstrap!
  let J : ℝ≥0∞ := ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2 * h s) ∂volume
  have hL_le_J : ∀ x : X3, x ≠ 0 →
      L x ≤ ENNReal.ofReal (33 / (10 * Real.pi * ‖x‖ ^ 2)) * J := by
    intro x hx
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [hL_eq_h x, potential_radial_pos_lintegral hh_meas hh_nn hx]
    have hball : ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s * Real.log (|(‖x‖ + s) / (‖x‖ - s)|)) *
          ENNReal.ofReal (h s) ∂volume ≤
        ENNReal.ofReal (33 / (10 * ‖x‖)) * ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2) * ENNReal.ofReal (h s) ∂volume :=
      lintegral_antitone_le_of_ball hh_anti hh_nn hh_lim0
        (ENNReal.measurable_ofReal.comp (measurable_id.mul (Real.measurable_log.comp
          (continuous_abs.measurable.comp ((measurable_const.add measurable_id).div
            (measurable_const.sub measurable_id))))))
        (ENNReal.measurable_ofReal.comp (continuous_pow 2).measurable)
        (by positivity) (fun R hR => G_ball_le_cubic hr hR)
    have hcongr1 : ∀ s ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal (s * h s * Real.log (|(‖x‖ + s) / (‖x‖ - s)|)) =
          ENNReal.ofReal (s * Real.log (|(‖x‖ + s) / (‖x‖ - s)|)) * ENNReal.ofReal (h s) := by
      intro s hs
      have hs0 : 0 < s := hs
      rw [← ENNReal.ofReal_mul (mul_nonneg hs0.le ?_)]
      · congr 1; ring
      · by_cases hsr : s = ‖x‖
        · subst hsr; simp
        · have habs_ge : 1 ≤ |(‖x‖ + s) / (‖x‖ - s)| := by
            rw [abs_div, one_le_div (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hsr)))]
            rw [abs_of_pos (add_pos hr hs0)]
            rcases le_or_gt s ‖x‖ with hle | hgt
            · rw [abs_of_nonneg (by linarith)]; linarith
            · rw [abs_of_neg (by linarith)]; linarith
          exact Real.log_nonneg habs_ge
    have hcongr2 : ∀ s ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal (s ^ 2) * ENNReal.ofReal (h s) = ENNReal.ofReal (s ^ 2 * h s) :=
      fun s _ => (ENNReal.ofReal_mul (sq_nonneg s)).symm
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr1]
    calc ENNReal.ofReal (1 / (Real.pi * ‖x‖)) * _
        ≤ ENNReal.ofReal (1 / (Real.pi * ‖x‖)) *
            (ENNReal.ofReal (33 / (10 * ‖x‖)) * ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2) * ENNReal.ofReal (h s) ∂volume) :=
          mul_le_mul_of_nonneg_left hball zero_le'
      _ = ENNReal.ofReal (33 / (10 * Real.pi * ‖x‖ ^ 2)) * J := by
          rw [setLIntegral_congr_fun measurableSet_Ioi hcongr2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; field_simp [Real.pi_ne_zero, hr.ne']
  -- Inner ball J_in = ∫_0^16 s^2 h(s) ds ≤ 63 / 2
  have hsplit16 : Set.Ioi (0 : ℝ) =ᵐ[volume] Set.Ioo (0 : ℝ) 16 ∪ Set.Ioi (16 : ℝ) := by
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · have hsub : Set.Ioi (0 : ℝ) \ (Set.Ioo (0 : ℝ) 16 ∪ Set.Ioi (16 : ℝ)) ⊆ ({16} : Set ℝ) := by
        intro s ⟨hs, hnot⟩
        simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ioi, Set.mem_singleton_iff] at hnot ⊢
        by_contra hne
        rcases lt_or_gt_of_ne hne with h1 | h1
        · exact hnot (Or.inl ⟨hs, h1⟩)
        · exact hnot (Or.inr h1)
      exact measure_mono_null hsub (measure_singleton 16)
    · have hemp : (Set.Ioo (0 : ℝ) 16 ∪ Set.Ioi (16 : ℝ)) \ Set.Ioi (0 : ℝ) = ∅ := by
        ext s; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_Ioo, Set.mem_Ioi,
          Set.mem_empty_iff_false, iff_false, not_and, not_not]
        rintro (⟨h1, _⟩ | h1); exact h1; exact lt_trans (by norm_num : (0 : ℝ) < 16) h1
      rw [hemp, measure_empty]
  have hdisj16 : Disjoint (Set.Ioo (0 : ℝ) 16) (Set.Ioi (16 : ℝ)) :=
    Set.disjoint_left.mpr fun s hs1 hs2 => not_lt_of_gt hs1.2 hs2
  have hJ_in : ∫⁻ s in Set.Ioo (0 : ℝ) 16, ENNReal.ofReal (s ^ 2 * h s) ∂volume ≤ ENNReal.ofReal (63 / 2) := by
    have hpq : Real.HolderConjugate ((4 : ℝ) / 3) 4 := by constructor <;> norm_num
    let fA : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (s ^ ((3 : ℝ) / 2) * h s)
    let fB : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (s ^ ((1 : ℝ) / 2))
    have hprod : ∀ s ∈ Set.Ioo (0 : ℝ) 16, ENNReal.ofReal (s ^ 2 * h s) = fA s * fB s := by
      intro s hs
      dsimp only [fA, fB]
      rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hs.1.le _) (hh_nn s))]
      congr 1
      have hsp : s ^ ((3 : ℝ) / 2) * s ^ ((1 : ℝ) / 2) = s ^ 2 := by
        rw [← Real.rpow_add hs.1, show (3 : ℝ) / 2 + 1 / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      linear_combination h s * hsp.symm
    rw [setLIntegral_congr_fun measurableSet_Ioo hprod]
    have hfA_m : Measurable fA :=
      ENNReal.measurable_ofReal.comp ((measurable_id.pow_const ((3 : ℝ) / 2)).mul hh_meas)
    have hfB_m : Measurable fB :=
      ENNReal.measurable_ofReal.comp (measurable_id.pow_const ((1 : ℝ) / 2))
    have hhold : ∫⁻ s in Set.Ioo (0 : ℝ) 16, fA s * fB s ∂volume ≤
        (∫⁻ s in Set.Ioo (0 : ℝ) 16, fA s ^ ((4 : ℝ) / 3) ∂volume) ^ ((3 : ℝ) / 4) *
          (∫⁻ s in Set.Ioo (0 : ℝ) 16, fB s ^ (4 : ℝ) ∂volume) ^ ((1 : ℝ) / 4) := by
      have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Set.Ioo (0 : ℝ) 16)) hpq
        hfA_m.aemeasurable hfB_m.aemeasurable
      simpa [Pi.mul_apply, show (1 : ℝ) / ((4 : ℝ) / 3) = (3 : ℝ) / 4 by norm_num] using h1
    have hA_le : ∫⁻ s in Set.Ioo (0 : ℝ) 16, fA s ^ ((4 : ℝ) / 3) ∂volume ≤ ENNReal.ofReal (28 / Real.pi) := by
      have hrew : ∀ s ∈ Set.Ioo (0 : ℝ) 16, fA s ^ ((4 : ℝ) / 3) = ENNReal.ofReal (s ^ 2 * g s ^ 2) := by
        intro s hs
        dsimp only [fA, h]
        rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg (hg_nn s) _))
            (by norm_num),
            Real.mul_rpow (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg (hg_nn s) _),
            ← Real.rpow_mul hs.1.le, ← Real.rpow_mul (hg_nn s),
            show ((3 : ℝ) / 2) * (4 / 3) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
      rw [setLIntegral_congr_fun measurableSet_Ioo hrew]
      exact (lintegral_mono_set Set.Ioo_subset_Ioi_self).trans hI2_le
    have hB_eq : ∫⁻ s in Set.Ioo (0 : ℝ) 16, fB s ^ (4 : ℝ) ∂volume = ENNReal.ofReal (4096 / 3) := by
      have hrew : ∀ s ∈ Set.Ioo (0 : ℝ) 16, fB s ^ (4 : ℝ) = ENNReal.ofReal (s ^ 2) := by
        intro s hs
        dsimp only [fB]
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hs.1.le _) (by norm_num),
            ← Real.rpow_mul hs.1.le, show ((1 : ℝ) / 2) * 4 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [setLIntegral_congr_fun measurableSet_Ioo hrew]
      have hcont : ContinuousOn (fun s : ℝ => s ^ 2) (Set.Icc 0 16) := (continuous_pow 2).continuousOn
      rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
          (ae_of_all _ fun _ => sq_nonneg _),
          setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 16),
          integral_pow]
      norm_num
    calc _ ≤ (ENNReal.ofReal (28 / Real.pi)) ^ ((3 : ℝ) / 4) * (ENNReal.ofReal (4096 / 3)) ^ ((1 : ℝ) / 4) := by
            rw [hB_eq] at hhold
            exact hhold.trans (mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hA_le (by norm_num)) zero_le)
      _ = ENNReal.ofReal ((28 / Real.pi) ^ ((3 : ℝ) / 4) * (4096 / 3 : ℝ) ^ ((1 : ℝ) / 4)) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
                ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num),
                ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (63 / 2) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
            have hpow4 : ((28 / Real.pi) ^ ((3 : ℝ) / 4) * (4096 / 3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 ≤ (63 / 2 : ℝ) ^ 4 := by
              rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
                  ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              norm_num
              have h1 : (28 / Real.pi) ^ 3 * (4096 / 3 : ℝ) = 28 ^ 3 * 4096 / (3 * Real.pi ^ 3) := by
                field_simp [Real.pi_ne_zero]
              rw [h1, div_le_iff₀ (by positivity)]
              have hpi3 : (3.14 : ℝ) ^ 3 < Real.pi ^ 3 := pow_lt_pow_left₀ hpi (by norm_num) (by norm_num)
              have hnum : (28 : ℝ) ^ 3 * 4096 ≤ (63 / 2 : ℝ) ^ 4 * (3 * (3.14 : ℝ) ^ 3) := by norm_num
              nlinarith
            by_contra hgt; push Not at hgt
            have := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 4 ≠ 0)
            linarith
  -- Step 3a: K0 = 63 from V(r) ≤ (11/2) r^(-5/4)
  have hK0 : ∀ x : X3, x ≠ 0 → ‖x‖ ^ 2 * potentialFun u x ≤ 63 := by
    have hJ0 : J ≤ ENNReal.ofReal (63 / 2 + 1331 / 48) := by
      dsimp only [J]
      rw [setLIntegral_congr hsplit16, lintegral_union measurableSet_Ioi hdisj16]
      have hout : ∫⁻ s in Set.Ioi (16 : ℝ), ENNReal.ofReal (s ^ 2 * h s) ∂volume ≤ ENNReal.ofReal (1331 / 48) := by
        have hle : ∫⁻ s in Set.Ioi (16 : ℝ), ENNReal.ofReal (s ^ 2 * h s) ∂volume ≤
            ENNReal.ofReal ((11 / 2 : ℝ) ^ 3) * ∫⁻ s in Set.Ioi (16 : ℝ), ENNReal.ofReal (s ^ (-(7 : ℝ) / 4)) ∂volume := by
          have hm74 : Measurable (fun s : ℝ => ENNReal.ofReal (s ^ (-(7 : ℝ) / 4))) :=
            ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
          rw [← lintegral_const_mul _ hm74]
          refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun s hs => ?_)
          have hs0 : 0 < s := lt_trans (by norm_num : (0 : ℝ) < 16) hs
          have hgs : (g s) ^ ((1 : ℝ) / 2) ≤ (11 / 2 : ℝ) * s ^ (-(5 : ℝ) / 4) := by
            have h1 := hEL_le_of_monotone hs0
              (continuousAt_const.mul (Real.continuousAt_rpow_const s _ (Or.inl hs0.ne')))
              (fun x hx => (hV_r54_real x hx).2)
            dsimp only [Pi.mul_apply] at h1
            linarith [Real.rpow_nonneg (hg_nn s) ((5 : ℝ) / 2)]
          have hcub := pow_le_pow_left₀ (Real.rpow_nonneg (hg_nn s) _) hgs 3
          have hs3 : (s ^ (-(5 : ℝ) / 4)) ^ (3 : ℕ) = s ^ (-(15 : ℝ) / 4) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; congr 1; norm_num
          rw [← Real.rpow_natCast, ← Real.rpow_mul (hg_nn s), mul_pow, hs3] at hcub
          rw [← ENNReal.ofReal_mul (by norm_num)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hh_le : h s ≤ (11 / 2 : ℝ) ^ 3 * s ^ (-(15 : ℝ) / 4) := by
            dsimp only [h]
            have he : ((1 : ℝ) / 2) * (3 : ℕ) = 3 / 2 := by norm_num
            rwa [he] at hcub
          have hsp : s ^ 2 * s ^ (-(15 : ℝ) / 4) = s ^ (-(7 : ℝ) / 4) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add hs0]; congr 1; norm_num
          calc s ^ 2 * h s ≤ s ^ 2 * ((11 / 2 : ℝ) ^ 3 * s ^ (-(15 : ℝ) / 4)) :=
                mul_le_mul_of_nonneg_left hh_le (sq_nonneg s)
            _ = (11 / 2 : ℝ) ^ 3 * s ^ (-(7 : ℝ) / 4) := by linear_combination (11 / 2 : ℝ) ^ 3 * hsp
        refine hle.trans ?_
        have hint74 := lintegral_Ioi_rpow_neg (R := 16) (p := 7 / 4) (by norm_num) (by norm_num)
        have heq74 : -((7 : ℝ) / 4) = -(7 : ℝ) / 4 := by ring
        rw [heq74] at hint74
        rw [hint74, ← ENNReal.ofReal_mul (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h16 : (16 : ℝ) ^ (1 - (7 : ℝ) / 4) = 1 / 8 := by
          have h1 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
          rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          have he : ((4 : ℕ) : ℝ) * (1 - (7 : ℝ) / 4) = -((3 : ℕ) : ℝ) := by norm_num
          rw [he, Real.rpow_neg (by norm_num), Real.rpow_natCast]; norm_num
        rw [h16]; norm_num
      calc _ ≤ ENNReal.ofReal (63 / 2) + ENNReal.ofReal (1331 / 48) := add_le_add hJ_in hout
        _ = ENNReal.ofReal (63 / 2 + 1331 / 48) := (ENNReal.ofReal_add (by norm_num) (by norm_num)).symm
    intro x hx
    have hLx := (hL_le_J x hx).trans (mul_le_mul_of_nonneg_left hJ0 zero_le')
    rw [← ENNReal.ofReal_mul (by positivity)] at hLx
    obtain ⟨hnn, hof⟩ := hpot_of_L x (lt_of_le_of_lt (hL_le_L0 x) hL0_lt)
    rw [← hof] at hLx
    have hV := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hLx
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hmul := mul_le_mul_of_nonneg_left hV (sq_nonneg ‖x‖)
    have hsimp : ‖x‖ ^ 2 * (33 / (10 * Real.pi * ‖x‖ ^ 2) * (63 / 2 + 1331 / 48)) =
        33 / (10 * Real.pi) * (63 / 2 + 1331 / 48) := by field_simp [Real.pi_ne_zero, hr.ne']
    rw [hsimp] at hmul
    have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hnum : 33 / (10 * Real.pi) * (63 / 2 + 1331 / 48) ≤ 63 := by
      have : 33 / (10 * Real.pi) ≤ 33 / (10 * 3.14) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      nlinarith
    linarith
  -- Bootstrap step lemma: if ‖x‖^2 V(x) ≤ K then J ≤ 63/2 + K^3/12288 and ‖x‖^2 V(x) ≤ 33/(10*3.14)*(63/2 + K^3/12288)
  have hboot : ∀ K : ℝ, 0 ≤ K → (∀ x : X3, x ≠ 0 → ‖x‖ ^ 2 * potentialFun u x ≤ K) →
      J ≤ ENNReal.ofReal (63 / 2 + K ^ 3 / 12288) ∧
      (∀ x : X3, x ≠ 0 → ‖x‖ ^ 2 * potentialFun u x ≤ 33 / (10 * 3.14) * (63 / 2 + K ^ 3 / 12288)) := by
    intro K hK hVK
    have hJ_le : J ≤ ENNReal.ofReal (63 / 2 + K ^ 3 / 12288) := by
      dsimp only [J]
      rw [setLIntegral_congr hsplit16, lintegral_union measurableSet_Ioi hdisj16]
      have hout : ∫⁻ s in Set.Ioi (16 : ℝ), ENNReal.ofReal (s ^ 2 * h s) ∂volume ≤
          ENNReal.ofReal (K ^ 3 / 12288) := by
        have hle : ∫⁻ s in Set.Ioi (16 : ℝ), ENNReal.ofReal (s ^ 2 * h s) ∂volume ≤
            ENNReal.ofReal (K ^ 3) * ∫⁻ s in Set.Ioi (16 : ℝ), ENNReal.ofReal (s ^ (-(4 : ℝ))) ∂volume := by
          have hm4 : Measurable (fun s : ℝ => ENNReal.ofReal (s ^ (-(4 : ℝ)))) :=
            ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
          rw [← lintegral_const_mul _ hm4]
          refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun s hs => ?_)
          have hs0 : 0 < s := lt_trans (by norm_num : (0 : ℝ) < 16) hs
          have hgs : (g s) ^ ((1 : ℝ) / 2) ≤ K / s ^ 2 := by
            have h1 := hEL_le_of_monotone hs0
              (continuousAt_const.div (continuousAt_id.pow 2) (sq_pos_of_pos hs0).ne')
              (fun x hx => (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))).mpr (by rw [mul_comm]; exact hVK x hx))
            dsimp only [Pi.div_apply, Pi.pow_apply, id_eq] at h1
            linarith [Real.rpow_nonneg (hg_nn s) ((5 : ℝ) / 2)]
          have hcub := pow_le_pow_left₀ (Real.rpow_nonneg (hg_nn s) _) hgs 3
          rw [← Real.rpow_natCast, ← Real.rpow_mul (hg_nn s), div_pow] at hcub
          rw [← ENNReal.ofReal_mul (pow_nonneg hK 3)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hh_le : h s ≤ K ^ 3 / s ^ 6 := by
            dsimp only [h]
            have he : ((1 : ℝ) / 2) * (3 : ℕ) = 3 / 2 := by norm_num
            rw [he] at hcub
            have hp : (s ^ 2) ^ 3 = s ^ 6 := by ring
            rwa [hp] at hcub
          have hsp : s ^ 2 * (K ^ 3 / s ^ 6) = K ^ 3 * s ^ (-(4 : ℝ)) := by
            rw [Real.rpow_neg hs0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            field_simp [hs0.ne']
          calc s ^ 2 * h s ≤ s ^ 2 * (K ^ 3 / s ^ 6) := mul_le_mul_of_nonneg_left hh_le (sq_nonneg s)
            _ = K ^ 3 * s ^ (-(4 : ℝ)) := hsp
        refine hle.trans ?_
        rw [lintegral_Ioi_rpow_neg (R := 16) (p := 4) (by norm_num) (by norm_num),
            ← ENNReal.ofReal_mul (pow_nonneg hK 3)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h16 : (16 : ℝ) ^ (1 - (4 : ℝ)) = 1 / 4096 := by
          rw [show (1 : ℝ) - 4 = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
          norm_num
        rw [h16]; ring_nf; exact le_rfl
      calc _ ≤ ENNReal.ofReal (63 / 2) + ENNReal.ofReal (K ^ 3 / 12288) := add_le_add hJ_in hout
        _ = ENNReal.ofReal (63 / 2 + K ^ 3 / 12288) := (ENNReal.ofReal_add (by norm_num) (by positivity)).symm
    refine ⟨hJ_le, fun x hx => ?_⟩
    have hLx := (hL_le_J x hx).trans (mul_le_mul_of_nonneg_left hJ_le zero_le')
    rw [← ENNReal.ofReal_mul (by positivity)] at hLx
    obtain ⟨hnn, hof⟩ := hpot_of_L x (lt_of_le_of_lt (hL_le_L0 x) hL0_lt)
    rw [← hof] at hLx
    have hV := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hLx
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hmul := mul_le_mul_of_nonneg_left hV (sq_nonneg ‖x‖)
    have hsimp : ‖x‖ ^ 2 * (33 / (10 * Real.pi * ‖x‖ ^ 2) * (63 / 2 + K ^ 3 / 12288)) =
        33 / (10 * Real.pi) * (63 / 2 + K ^ 3 / 12288) := by field_simp [Real.pi_ne_zero, hr.ne']
    rw [hsimp] at hmul
    have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have h1 : 33 / (10 * Real.pi) ≤ 33 / (10 * 3.14) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h2 : 0 ≤ 63 / 2 + K ^ 3 / 12288 := by positivity
    exact hmul.trans (mul_le_mul_of_nonneg_right h1 h2)
  -- Step 3b: 63 → 55 → 48!
  have hK1 : ∀ x : X3, x ≠ 0 → ‖x‖ ^ 2 * potentialFun u x ≤ 55 := fun x hx =>
    ((hboot 63 (by norm_num) hK0).2 x hx).trans (by norm_num)
  obtain ⟨hJ_fin_le, hK2_raw⟩ := hboot 55 (by norm_num) hK1
  have hK2 : ∀ x : X3, ‖x‖ ^ 2 * potentialFun u x ≤ 48 := fun x => by
    by_cases hx : x = 0
    · subst hx; simp
    · exact (hK2_raw x hx).trans (by norm_num)
  -- Step 4: Integrable (fun y => |u y|^(3/2)) from J < ⊤
  have hint32 : Integrable (fun y : X3 => |u y| ^ ((3 : ℝ) / 2)) volume := by
    refine ⟨((hu.1.1.aestronglyMeasurable.norm).aemeasurable.pow_const ((3 : ℝ) / 2)).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have hae : (fun y : X3 => ‖|u y| ^ ((3 : ℝ) / 2)‖ₑ) =ᵐ[volume] fun y => ENNReal.ofReal (h ‖y‖) := by
      filter_upwards [hh_ae] with y hy
      rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _), hy]
    have hm_ofh : Measurable (fun s : ℝ => ENNReal.ofReal (h s)) := ENNReal.measurable_ofReal.comp hh_meas
    rw [lintegral_congr_ae hae, lintegral_X3_radial hm_ofh]
    have hrew : ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2) * ENNReal.ofReal (h s) ∂volume = J :=
      setLIntegral_congr_fun measurableSet_Ioi fun s _ => (ENNReal.ofReal_mul (sq_nonneg s)).symm
    rw [hrew]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt hJ_fin_le ENNReal.ofReal_lt_top)
  exact ⟨g, hg_anti, hg_nn, hg_ae, fun x => ⟨(hV_le_V0 x).1, (hV_le_V0 x).2.trans hV0_le_3, hK2 x⟩, hint32⟩

end PhysicalBand

end

end TfcRoute251
