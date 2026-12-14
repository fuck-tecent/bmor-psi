import Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.ShiftedDivisorOsc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace HeathBrown1979

open Complex Real MeasureTheory Finset Set Filter
open scoped BigOperators Topology

noncomputable section

/-! ### Section 1: 1D second-derivative Van der Corput and uniform `z`-kernel bound -/

/-- Weighted 1D second-derivative Van der Corput bound from `weighted_vanDerCorput_first_deriv`. -/
theorem osc_1d_second_deriv_bound {a b m G0 G1 : ℝ} (hab : a ≤ b) (hm : 0 < m)
    (hG0 : 0 ≤ G0) (hG1 : 0 ≤ G1)
    {F F' F'' : ℝ → ℝ} {g g' : ℝ → ℂ}
    (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (F' t) t)
    (hF' : ∀ t ∈ Set.Icc a b, HasDerivAt F' (F'' t) t)
    (hF''c : ContinuousOn F'' (Set.Icc a b))
    (hF''_ge : ∀ t ∈ Set.Icc a b, m ≤ F'' t)
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hg'c : ContinuousOn g' (Set.Icc a b))
    (hbg0 : ∀ t ∈ Set.Icc a b, ‖g t‖ ≤ G0)
    (hbg1 : ∀ t ∈ Set.Icc a b, ‖g' t‖ ≤ G1) :
    ‖∫ t in a..b, g t * Complex.exp ((F t : ℂ) * Complex.I)‖ ≤
      (10 / Real.sqrt m) * (G0 + G1 * (b - a)) := by
  let δ : ℝ := 1 / Real.sqrt m
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hmδ : m * δ = Real.sqrt m := by
    dsimp [δ]
    calc m * (1 / Real.sqrt m) = (Real.sqrt m * Real.sqrt m) / Real.sqrt m := by
          rw [mul_one_div, Real.mul_self_sqrt hm.le]
      _ = Real.sqrt m := mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hm).ne'
  have hFc : ContinuousOn F (Set.Icc a b) := fun t ht => (hF t ht).continuousAt.continuousWithinAt
  have hF'c : ContinuousOn F' (Set.Icc a b) := fun t ht => (hF' t ht).continuousAt.continuousWithinAt
  have hgc : ContinuousOn g (Set.Icc a b) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hint_fn : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b →
      IntervalIntegrable (fun t => g t * Complex.exp ((F t : ℂ) * Complex.I)) volume u v := by
    intro u v hau huv hvb
    have hsub : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hau hvb
    have hc : ContinuousOn (fun t => g t * Complex.exp ((F t : ℂ) * Complex.I)) (Set.Icc u v) :=
      (hgc.mono hsub).mul (Complex.continuous_exp.comp_continuousOn
        ((Complex.continuous_ofReal.comp_continuousOn (hFc.mono hsub)).mul continuousOn_const))
    exact hc.intervalIntegrable_of_Icc huv
  have hslope : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b → m * (v - u) ≤ F' v - F' u := by
    intro u v hau huv hvb
    have hsub : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hau hvb
    have hftc : ∫ t in u..v, F'' t = F' v - F' u := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ((hF''c.mono hsub).intervalIntegrable_of_Icc huv)
      intro t ht; rw [Set.uIcc_of_le huv] at ht; exact hF' t (hsub ht)
    rw [← hftc]
    have hle : ∫ _t in u..v, m ≤ ∫ t in u..v, F'' t :=
      intervalIntegral.integral_mono_on huv intervalIntegrable_const
        ((hF''c.mono hsub).intervalIntegrable_of_Icc huv) fun t ht => hF''_ge t (hsub ht)
    simpa [mul_comm] using hle
  have hvdc_sub : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b →
      (∀ t ∈ Set.Icc u v, Real.sqrt m ≤ |F' t|) →
      ‖∫ t in u..v, g t * Complex.exp ((F t : ℂ) * Complex.I)‖ ≤
        (4 / Real.sqrt m) * (G0 + G1 * (b - a)) := by
    intro u v hau huv hvb hbd
    have hsub : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hau hvb
    have h1 := weighted_vanDerCorput_first_deriv huv (Real.sqrt_pos.mpr hm)
      (fun t ht => hF t (hsub ht)) (fun t ht => hF' t (hsub ht)) (hF''c.mono hsub)
      (Or.inl fun t ht => le_trans hm.le (hF''_ge t (hsub ht)))
      hbd (fun t ht => hg t (hsub ht)) (hg'c.mono hsub)
    have hgb : ‖g v‖ ≤ G0 := hbg0 v (hsub (Set.right_mem_Icc.mpr huv))
    have hint_g' : ∫ t in u..v, ‖g' t‖ ≤ G1 * (b - a) := by
      have hle : ∫ t in u..v, ‖g' t‖ ≤ ∫ _t in u..v, G1 :=
        intervalIntegral.integral_mono_on huv ((hg'c.mono hsub).norm.intervalIntegrable_of_Icc huv)
          intervalIntegrable_const fun t ht => hbg1 t (hsub ht)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hle
      have hlen : v - u ≤ b - a := by linarith only [hau, hvb]
      exact hle.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hlen hG1)
    exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add hgb hint_g') (by positivity))
  have htriv_sub : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b → v - u ≤ 2 * δ →
      ‖∫ t in u..v, g t * Complex.exp ((F t : ℂ) * Complex.I)‖ ≤
        (2 / Real.sqrt m) * (G0 + G1 * (b - a)) := by
    intro u v hau huv hvb hlen
    have hsub : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hau hvb
    have hc : ContinuousOn (fun t => g t * Complex.exp ((F t : ℂ) * Complex.I)) (Set.Icc u v) :=
      (hgc.mono hsub).mul (Complex.continuous_exp.comp_continuousOn
        ((Complex.continuous_ofReal.comp_continuousOn (hFc.mono hsub)).mul continuousOn_const))
    calc ‖∫ t in u..v, g t * Complex.exp ((F t : ℂ) * Complex.I)‖
        ≤ ∫ t in u..v, ‖g t * Complex.exp ((F t : ℂ) * Complex.I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm huv
      _ ≤ ∫ _t in u..v, G0 := by
          refine intervalIntegral.integral_mono_on huv (hc.norm.intervalIntegrable_of_Icc huv)
            intervalIntegrable_const fun t ht => ?_
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hbg0 t (hsub ht)
      _ = (v - u) * G0 := by simp
      _ ≤ (2 * δ) * G0 := mul_le_mul_of_nonneg_right hlen hG0
      _ = (2 / Real.sqrt m) * G0 := by dsimp [δ]; ring
      _ ≤ (2 / Real.sqrt m) * (G0 + G1 * (b - a)) :=
          mul_le_mul_of_nonneg_left (by linarith only [mul_nonneg hG1 (sub_nonneg.mpr hab)]) (by positivity)
  by_cases ha_hi : Real.sqrt m ≤ F' a
  · have h1 := hvdc_sub a b le_rfl hab le_rfl fun t ht => by
      have hs := hslope a t le_rfl ht.1 ht.2
      have hpos : Real.sqrt m ≤ F' t := by nlinarith only [ha_hi, hs, hm, ht.1]
      exact hpos.trans (le_abs_self _)
    have hnn : 0 ≤ (1 / Real.sqrt m) * (G0 + G1 * (b - a)) := by
      have : 0 ≤ G1 * (b - a) := mul_nonneg hG1 (sub_nonneg.mpr hab); positivity
    linarith only [h1, hnn,
      show (4 / Real.sqrt m) * (G0 + G1 * (b - a)) = 4 * ((1 / Real.sqrt m) * (G0 + G1 * (b - a))) by ring,
      show (10 / Real.sqrt m) * (G0 + G1 * (b - a)) = 10 * ((1 / Real.sqrt m) * (G0 + G1 * (b - a))) by ring]
  · by_cases hb_lo : F' b ≤ -Real.sqrt m
    · have h1 := hvdc_sub a b le_rfl hab le_rfl fun t ht => by
        have hs := hslope t b ht.1 ht.2 le_rfl
        have hneg : F' t ≤ -Real.sqrt m := by nlinarith only [hb_lo, hs, hm, ht.2]
        exact (by linarith only [hneg] : Real.sqrt m ≤ -F' t).trans (neg_le_abs _)
      have hnn : 0 ≤ (1 / Real.sqrt m) * (G0 + G1 * (b - a)) := by
        have : 0 ≤ G1 * (b - a) := mul_nonneg hG1 (sub_nonneg.mpr hab); positivity
      linarith only [h1, hnn,
        show (4 / Real.sqrt m) * (G0 + G1 * (b - a)) = 4 * ((1 / Real.sqrt m) * (G0 + G1 * (b - a))) by ring,
        show (10 / Real.sqrt m) * (G0 + G1 * (b - a)) = 10 * ((1 / Real.sqrt m) * (G0 + G1 * (b - a))) by ring]
    · push Not at ha_hi hb_lo
      have ht1_ex : ∃ t1 ∈ Set.Icc a b,
          -Real.sqrt m ≤ F' t1 ∧
          (t1 = a ∨ (F' t1 = -Real.sqrt m ∧ ∀ t ∈ Set.Icc a t1, Real.sqrt m ≤ |F' t|)) := by
        by_cases h1 : F' a < -Real.sqrt m
        · obtain ⟨t1, ht1, hFt1⟩ := intermediate_value_Icc hab hF'c ⟨h1.le, hb_lo.le⟩
          refine ⟨t1, ht1, hFt1.ge, Or.inr ⟨hFt1, fun t ht => ?_⟩⟩
          have hs := hslope t t1 ht.1 ht.2 ht1.2
          have hle : F' t ≤ -Real.sqrt m := by nlinarith only [hs, hFt1, hm, ht.2]
          exact (by linarith only [hle] : Real.sqrt m ≤ -F' t).trans (neg_le_abs _)
        · exact ⟨a, Set.left_mem_Icc.mpr hab, not_lt.mp h1, Or.inl rfl⟩
      have ht2_ex : ∃ t2 ∈ Set.Icc a b,
          F' t2 ≤ Real.sqrt m ∧
          (t2 = b ∨ (F' t2 = Real.sqrt m ∧ ∀ t ∈ Set.Icc t2 b, Real.sqrt m ≤ |F' t|)) := by
        by_cases h2 : Real.sqrt m < F' b
        · obtain ⟨t2, ht2, hFt2⟩ := intermediate_value_Icc hab hF'c ⟨ha_hi.le, h2.le⟩
          refine ⟨t2, ht2, hFt2.le, Or.inr ⟨hFt2, fun t ht => ?_⟩⟩
          have hs := hslope t2 t ht2.1 ht.1 ht.2
          have hge : Real.sqrt m ≤ F' t := by nlinarith only [hs, hFt2, hm, ht.1]
          exact hge.trans (le_abs_self _)
        · exact ⟨b, Set.right_mem_Icc.mpr hab, not_lt.mp h2, Or.inl rfl⟩
      obtain ⟨t1, ht1_mem, hFt1_ge, ht1_cases⟩ := ht1_ex
      obtain ⟨t2, ht2_mem, hFt2_le, ht2_cases⟩ := ht2_ex
      have ht12 : t1 ≤ t2 := by
        by_contra hlt; push Not at hlt
        have hs := hslope t2 t1 ht2_mem.1 hlt.le ht1_mem.2
        rcases ht1_cases with hta | ⟨hFt1_eq, _⟩
        · linarith only [ht2_mem.1, hlt, hta]
        · rcases ht2_cases with htb | ⟨hFt2_eq, _⟩
          · linarith only [ht1_mem.2, hlt, htb]
          · have hpos1 : 0 < m * (t1 - t2) := mul_pos hm (sub_pos.mpr hlt)
            have hpos2 : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
            linarith only [hs, hFt1_eq, hFt2_eq, hpos1, hpos2]
      have hlen12 : t2 - t1 ≤ 2 * δ := by
        have hs := hslope t1 t2 ht1_mem.1 ht12 ht2_mem.2
        have hdiff : F' t2 - F' t1 ≤ 2 * Real.sqrt m := by linarith only [hFt1_ge, hFt2_le]
        have h1 : m * (t2 - t1) ≤ 2 * (m * δ) := by rw [hmδ]; linarith only [hs, hdiff]
        nlinarith only [h1, hm]
      have hsplit1 : (∫ t in a..b, g t * Complex.exp ((F t : ℂ) * Complex.I)) =
          (∫ t in a..t1, g t * Complex.exp ((F t : ℂ) * Complex.I)) +
          (∫ t in t1..t2, g t * Complex.exp ((F t : ℂ) * Complex.I)) +
          (∫ t in t2..b, g t * Complex.exp ((F t : ℂ) * Complex.I)) := by
        have ha12 := intervalIntegral.integral_add_adjacent_intervals
          (hint_fn a t1 le_rfl ht1_mem.1 ht1_mem.2) (hint_fn t1 t2 ht1_mem.1 ht12 ht2_mem.2)
        have ha12b := intervalIntegral.integral_add_adjacent_intervals
          (hint_fn a t2 le_rfl (ht1_mem.1.trans ht12) ht2_mem.2) (hint_fn t2 b ht2_mem.1 ht2_mem.2 le_rfl)
        rw [← ha12b, ← ha12]
      have hbd1 : ‖∫ t in a..t1, g t * Complex.exp ((F t : ℂ) * Complex.I)‖ ≤
          (4 / Real.sqrt m) * (G0 + G1 * (b - a)) := by
        rcases ht1_cases with hta | ⟨_, hbd⟩
        · rw [hta, intervalIntegral.integral_same, norm_zero]
          have : 0 ≤ G1 * (b - a) := mul_nonneg hG1 (sub_nonneg.mpr hab); positivity
        · exact hvdc_sub a t1 le_rfl ht1_mem.1 ht1_mem.2 hbd
      have hbd2 : ‖∫ t in t1..t2, g t * Complex.exp ((F t : ℂ) * Complex.I)‖ ≤
          (2 / Real.sqrt m) * (G0 + G1 * (b - a)) :=
        htriv_sub t1 t2 ht1_mem.1 ht12 ht2_mem.2 hlen12
      have hbd3 : ‖∫ t in t2..b, g t * Complex.exp ((F t : ℂ) * Complex.I)‖ ≤
          (4 / Real.sqrt m) * (G0 + G1 * (b - a)) := by
        rcases ht2_cases with htb | ⟨_, hbd⟩
        · rw [htb, intervalIntegral.integral_same, norm_zero]
          have : 0 ≤ G1 * (b - a) := mul_nonneg hG1 (sub_nonneg.mpr hab); positivity
        · exact hvdc_sub t2 b ht2_mem.1 ht2_mem.2 le_rfl hbd
      rw [hsplit1]
      have htri1 := norm_add_le
        ((∫ t in a..t1, g t * Complex.exp ((F t : ℂ) * Complex.I)) +
         (∫ t in t1..t2, g t * Complex.exp ((F t : ℂ) * Complex.I)))
        (∫ t in t2..b, g t * Complex.exp ((F t : ℂ) * Complex.I))
      have htri2 := norm_add_le
        (∫ t in a..t1, g t * Complex.exp ((F t : ℂ) * Complex.I))
        (∫ t in t1..t2, g t * Complex.exp ((F t : ℂ) * Complex.I))
      have hsum : (4 / Real.sqrt m) * (G0 + G1 * (b - a)) + (2 / Real.sqrt m) * (G0 + G1 * (b - a)) +
          (4 / Real.sqrt m) * (G0 + G1 * (b - a)) = (10 / Real.sqrt m) * (G0 + G1 * (b - a)) := by ring
      linarith only [htri1, htri2, hbd1, hbd2, hbd3, hsum]

/-- Uniform 1D oscillatory bound for `∫_{z1}^{z2} g(z) exp(i (P/z - β z²)) dz` for ALL `β ∈ ℝ`. -/
theorem osc_z_kernel_bound {z1 z2 Z P cP β G0 G1 : ℝ}
    (hz12 : z1 ≤ z2) (hZ : 0 < Z) (hz1 : Z / 4 ≤ z1) (hz2 : z2 ≤ 4 * Z)
    (hcP : 0 < cP) (hP : cP ≤ P) (hlam : 1 ≤ cP / Z)
    (hG0 : 0 ≤ G0) (hG1 : 0 ≤ G1)
    {g g' : ℝ → ℂ}
    (hg : ∀ z ∈ Set.Icc z1 z2, HasDerivAt g (g' z) z)
    (hg'c : ContinuousOn g' (Set.Icc z1 z2))
    (hbg0 : ∀ z ∈ Set.Icc z1 z2, ‖g z‖ ≤ G0)
    (hbg1 : ∀ z ∈ Set.Icc z1 z2, ‖g' z‖ ≤ G1) :
    ‖∫ z in z1..z2, g z * Complex.exp (((P / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I)‖ ≤
      600 * (Z / Real.sqrt (cP / Z)) * (G0 + G1 * Z) := by
  have hP_pos : 0 < P := lt_of_lt_of_le hcP hP
  let lam : ℝ := cP / Z
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  have hz_pos : ∀ z ∈ Set.Icc z1 z2, 0 < z := fun z hz => by linarith only [hz.1, hz1, hZ]
  let Φ : ℝ → ℝ := fun z => P / z - β * z ^ 2
  let Φ' : ℝ → ℝ := fun z => -P / z ^ 2 - 2 * β * z
  let Φ'' : ℝ → ℝ := fun z => 2 * P / z ^ 3 - 2 * β
  have hΦ : ∀ z ∈ Set.Icc z1 z2, HasDerivAt Φ (Φ' z) z := fun z hz => by
    have hzp := (hz_pos z hz).ne'
    have h1 : HasDerivAt (fun x : ℝ => P / x) (-P / z ^ 2) z :=
      ((hasDerivAt_const z P).div (hasDerivAt_id' z) hzp).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => β * x ^ 2) (2 * β * z) z :=
      ((hasDerivAt_pow 2 z).const_mul β).congr_deriv (by push_cast; ring)
    exact h1.sub h2
  have hΦ' : ∀ z ∈ Set.Icc z1 z2, HasDerivAt Φ' (Φ'' z) z := fun z hz => by
    have hzp := (hz_pos z hz).ne'
    have h1 : HasDerivAt (fun x : ℝ => -P / x ^ 2) (2 * P / z ^ 3) z :=
      ((hasDerivAt_const z (-P)).div (hasDerivAt_pow 2 z) (pow_ne_zero 2 hzp)).congr_deriv
        (by field_simp [hzp]; ring)
    have h2 : HasDerivAt (fun x : ℝ => 2 * β * x) (2 * β) z := by
      simpa using (hasDerivAt_id' z).const_mul (2 * β)
    exact h1.sub h2
  have hΦ''c : ContinuousOn Φ'' (Set.Icc z1 z2) := by
    have hne : ∀ z ∈ Set.Icc z1 z2, z ^ 3 ≠ 0 := fun z hz => pow_ne_zero 3 (hz_pos z hz).ne'
    dsimp only [Φ'']; fun_prop (disch := assumption)
  have hlen : z2 - z1 ≤ 4 * Z := by linarith only [hz1, hz2, hZ]
  by_cases hβ : β ≤ 0
  · let m : ℝ := lam / (32 * Z ^ 2)
    have hm : 0 < m := by dsimp [m]; positivity
    have hΦ''_ge : ∀ z ∈ Set.Icc z1 z2, m ≤ Φ'' z := fun z hz => by
      have hzp := hz_pos z hz
      have hz_hi : z ≤ 4 * Z := hz.2.trans hz2
      have hcube : z ^ 3 ≤ (4 * Z) ^ 3 := pow_le_pow_left₀ hzp.le hz_hi 3
      have h1 : 2 * cP / (4 * Z) ^ 3 ≤ 2 * P / z ^ 3 :=
        div_le_div₀ (by positivity) (by linarith only [hP]) (pow_pos hzp 3) hcube
      have h2 : 2 * cP / (4 * Z) ^ 3 = m := by
        dsimp [m, lam]; field_simp [hZ.ne']; ring
      dsimp [Φ'']; linarith only [h1, h2, hβ]
    have h2d := osc_1d_second_deriv_bound hz12 hm hG0 hG1 hΦ hΦ' hΦ''c hΦ''_ge hg hg'c hbg0 hbg1
    have hsqrt_m : Real.sqrt m = Real.sqrt lam / (Real.sqrt 32 * Z) := by
      dsimp [m]
      rw [Real.sqrt_div hlam_pos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 32), Real.sqrt_sq hZ.le]
    have h10 : 10 / Real.sqrt m ≤ 60 * (Z / Real.sqrt lam) := by
      rw [hsqrt_m]
      have hsq32 : Real.sqrt 32 ≤ 6 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have heq : 10 / (Real.sqrt lam / (Real.sqrt 32 * Z)) = (10 * Real.sqrt 32) * (Z / Real.sqrt lam) := by
        field_simp [(Real.sqrt_pos.mpr hlam_pos).ne', (by positivity : Real.sqrt 32 ≠ 0), hZ.ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_right (by linarith only [hsq32]) (by positivity)
    have hG_le : G0 + G1 * (z2 - z1) ≤ 4 * (G0 + G1 * Z) := by
      have := mul_le_mul_of_nonneg_left hlen hG1
      linarith only [this, hG0]
    calc ‖∫ z in z1..z2, g z * Complex.exp (((P / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I)‖
        ≤ (10 / Real.sqrt m) * (G0 + G1 * (z2 - z1)) := h2d
      _ ≤ (60 * (Z / Real.sqrt lam)) * (4 * (G0 + G1 * Z)) :=
          mul_le_mul h10 hG_le (by linarith only [hG0, mul_nonneg hG1 (sub_nonneg.mpr hz12)]) (by positivity)
      _ = 240 * (Z / Real.sqrt lam) * (G0 + G1 * Z) := by ring
      _ ≤ 600 * (Z / Real.sqrt lam) * (G0 + G1 * Z) := by
          have hnn : 0 ≤ (Z / Real.sqrt lam) * (G0 + G1 * Z) := by positivity
          linarith only [hnn,
            show 240 * (Z / Real.sqrt lam) * (G0 + G1 * Z) = 240 * ((Z / Real.sqrt lam) * (G0 + G1 * Z)) by ring,
            show 600 * (Z / Real.sqrt lam) * (G0 + G1 * Z) = 600 * ((Z / Real.sqrt lam) * (G0 + G1 * Z)) by ring]
  · push Not at hβ
    let μ : ℝ := lam / (16 * Z)
    have hμ : 0 < μ := by dsimp [μ]; positivity
    have hΦ'_bd : ∀ z ∈ Set.Icc z1 z2, μ ≤ |Φ' z| := fun z hz => by
      have hzp := hz_pos z hz
      have hz_hi : z ≤ 4 * Z := hz.2.trans hz2
      have hsq : z ^ 2 ≤ (4 * Z) ^ 2 := pow_le_pow_left₀ hzp.le hz_hi 2
      have h1 : cP / (4 * Z) ^ 2 ≤ P / z ^ 2 :=
        div_le_div₀ hP_pos.le hP (pow_pos hzp 2) hsq
      have h2 : cP / (4 * Z) ^ 2 = μ := by dsimp [μ, lam]; field_simp [hZ.ne']; ring
      have h3 : 0 < 2 * β * z := by positivity
      have hneg : Φ' z ≤ -μ := by dsimp [Φ']; rw [neg_div]; linarith only [h1, h2, h3]
      exact (by linarith only [hneg] : μ ≤ -Φ' z).trans (neg_le_abs _)
    let zc0 : ℝ := (P / β) ^ (1 / 3 : ℝ)
    let zc : ℝ := max z1 (min z2 zc0)
    have hzc_mem : zc ∈ Set.Icc z1 z2 := ⟨le_max_left _ _, max_le hz12 (min_le_left _ _)⟩
    have hzc0_cube : zc0 ^ 3 = P / β := by
      dsimp [zc0]
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity : 0 ≤ P / β),
        show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    have hΦc : ContinuousOn Φ (Set.Icc z1 z2) := fun z hz => (hΦ z hz).continuousAt.continuousWithinAt
    have hgc : ContinuousOn g (Set.Icc z1 z2) := fun z hz => (hg z hz).continuousAt.continuousWithinAt
    have hint_all : ∀ u v : ℝ, z1 ≤ u → u ≤ v → v ≤ z2 →
        IntervalIntegrable (fun z => g z * Complex.exp ((Φ z : ℂ) * Complex.I)) volume u v := fun u v hu huv hv => by
      have hsub : Set.Icc u v ⊆ Set.Icc z1 z2 := Set.Icc_subset_Icc hu hv
      exact ((hgc.mono hsub).mul (Complex.continuous_exp.comp_continuousOn
        ((Complex.continuous_ofReal.comp_continuousOn (hΦc.mono hsub)).mul continuousOn_const))).intervalIntegrable_of_Icc huv
    have hvdc_piece : ∀ u v : ℝ, z1 ≤ u → u ≤ v → v ≤ z2 →
        ((∀ z ∈ Set.Icc u v, 0 ≤ Φ'' z) ∨ (∀ z ∈ Set.Icc u v, Φ'' z ≤ 0)) →
        ‖∫ z in u..v, g z * Complex.exp ((Φ z : ℂ) * Complex.I)‖ ≤
          256 * (Z / lam) * (G0 + G1 * Z) := by
      intro u v hu huv hv hmono
      have hsub : Set.Icc u v ⊆ Set.Icc z1 z2 := Set.Icc_subset_Icc hu hv
      have h1 := weighted_vanDerCorput_first_deriv huv hμ
        (fun z hz => hΦ z (hsub hz)) (fun z hz => hΦ' z (hsub hz)) (hΦ''c.mono hsub)
        hmono (fun z hz => hΦ'_bd z (hsub hz)) (fun z hz => hg z (hsub hz)) (hg'c.mono hsub)
      have hgb : ‖g v‖ ≤ G0 := hbg0 v (hsub (Set.right_mem_Icc.mpr huv))
      have hint_g' : ∫ z in u..v, ‖g' z‖ ≤ G1 * (4 * Z) := by
        have hle : ∫ z in u..v, ‖g' z‖ ≤ ∫ _z in u..v, G1 :=
          intervalIntegral.integral_mono_on huv ((hg'c.mono hsub).norm.intervalIntegrable_of_Icc huv)
            intervalIntegrable_const fun z hz => hbg1 z (hsub hz)
        simp only [intervalIntegral.integral_const, smul_eq_mul] at hle
        exact hle.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith only [hu, hv, hlen]) hG1)
      have h4μ : 4 / μ = 64 * (Z / lam) := by dsimp [μ]; field_simp [hZ.ne', hlam_pos.ne']; ring
      rw [h4μ] at h1
      have hG : G0 + G1 * (4 * Z) ≤ 4 * (G0 + G1 * Z) := by linarith only [hG0]
      exact h1.trans ((mul_le_mul_of_nonneg_left (add_le_add hgb hint_g' |>.trans hG) (by positivity)).trans_eq (by ring))
    have hsplit : (∫ z in z1..z2, g z * Complex.exp ((Φ z : ℂ) * Complex.I)) =
        (∫ z in z1..zc, g z * Complex.exp ((Φ z : ℂ) * Complex.I)) +
        (∫ z in zc..z2, g z * Complex.exp ((Φ z : ℂ) * Complex.I)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hint_all z1 zc le_rfl hzc_mem.1 hzc_mem.2) (hint_all zc z2 hzc_mem.1 hzc_mem.2 le_rfl)).symm
    have hleft : ‖∫ z in z1..zc, g z * Complex.exp ((Φ z : ℂ) * Complex.I)‖ ≤ 256 * (Z / lam) * (G0 + G1 * Z) := by
      by_cases h1 : zc0 < z1
      · have hzc_eq : zc = z1 := by dsimp [zc]; rw [min_eq_right (by linarith only [h1, hz12]), max_eq_left h1.le]
        rw [hzc_eq, intervalIntegral.integral_same, norm_zero]; positivity
      · push Not at h1
        have hzc_le : zc ≤ zc0 := max_le h1 (min_le_right _ _)
        refine hvdc_piece z1 zc le_rfl hzc_mem.1 hzc_mem.2 (Or.inl fun z hz => ?_)
        have hzp := hz_pos z ⟨hz.1, hz.2.trans hzc_mem.2⟩
        have hcube : z ^ 3 ≤ P / β :=
          (pow_le_pow_left₀ hzp.le (hz.2.trans hzc_le) 3).trans_eq hzc0_cube
        have hmul : β * z ^ 3 ≤ P := by
          have := (le_div_iff₀ hβ).mp hcube; linarith only [this]
        have hdiv : β ≤ P / z ^ 3 := (le_div_iff₀ (pow_pos hzp 3)).mpr hmul
        dsimp [Φ'']; rw [mul_div_assoc]; linarith only [hdiv]
    have hright : ‖∫ z in zc..z2, g z * Complex.exp ((Φ z : ℂ) * Complex.I)‖ ≤ 256 * (Z / lam) * (G0 + G1 * Z) := by
      by_cases h2 : z2 < zc0
      · have hzc_eq : zc = z2 := by dsimp [zc]; rw [min_eq_left h2.le, max_eq_right hz12]
        rw [hzc_eq, intervalIntegral.integral_same, norm_zero]; positivity
      · push Not at h2
        have hzc_ge : zc0 ≤ zc := le_trans (le_min h2 le_rfl) (le_max_right _ _)
        refine hvdc_piece zc z2 hzc_mem.1 hzc_mem.2 le_rfl (Or.inr fun z hz => ?_)
        have hzp := hz_pos z ⟨hzc_mem.1.trans hz.1, hz.2⟩
        have hzc0_nn : 0 ≤ zc0 := by dsimp [zc0]; positivity
        have hcube : P / β ≤ z ^ 3 :=
          hzc0_cube.symm.trans_le (pow_le_pow_left₀ hzc0_nn (hzc_ge.trans hz.1) 3)
        have hmul : P ≤ β * z ^ 3 := by
          have := (div_le_iff₀ hβ).mp hcube; linarith only [this]
        have hdiv : P / z ^ 3 ≤ β := (div_le_iff₀ (pow_pos hzp 3)).mpr hmul
        dsimp [Φ'']; rw [mul_div_assoc]; linarith only [hdiv]
    have hlam_inv : Z / lam ≤ Z / Real.sqrt lam := by
      have hsq_le : Real.sqrt lam ≤ lam := by
        rw [Real.sqrt_le_left hlam_pos.le]; nlinarith only [hlam]
      exact div_le_div_of_nonneg_left hZ.le (Real.sqrt_pos.mpr hlam_pos) hsq_le
    have htot : ‖∫ z in z1..z2, g z * Complex.exp ((Φ z : ℂ) * Complex.I)‖ ≤ 512 * (Z / lam) * (G0 + G1 * Z) := by
      rw [hsplit]
      have htri := norm_add_le
        (∫ z in z1..zc, g z * Complex.exp ((Φ z : ℂ) * Complex.I))
        (∫ z in zc..z2, g z * Complex.exp ((Φ z : ℂ) * Complex.I))
      linarith only [htri, hleft, hright]
    calc ‖∫ z in z1..z2, g z * Complex.exp (((P / z - β * z ^ 2 : ℝ) : ℂ) * Complex.I)‖
        ≤ 512 * (Z / lam) * (G0 + G1 * Z) := htot
      _ ≤ 512 * (Z / Real.sqrt lam) * (G0 + G1 * Z) := by gcongr
      _ ≤ 600 * (Z / Real.sqrt lam) * (G0 + G1 * Z) := by
          have hnn : 0 ≤ (Z / Real.sqrt lam) * (G0 + G1 * Z) := by positivity
          linarith only [hnn,
            show 512 * (Z / Real.sqrt lam) * (G0 + G1 * Z) = 512 * ((Z / Real.sqrt lam) * (G0 + G1 * Z)) by ring,
            show 600 * (Z / Real.sqrt lam) * (G0 + G1 * Z) = 600 * ((Z / Real.sqrt lam) * (G0 + G1 * Z)) by ring]

/-! ### Section 2: Unified 3-fold IBP bound for `a / x - b * x` -/

set_option maxHeartbeats 400000 in
/-- Unified 3-fold IBP bound for `∫_{x1}^{x2} u(x) exp(i(a/x - b*x)) dx` with vanishing derivatives at endpoints.
Works for ANY `a, b ∈ ℝ` whenever `|-(a/x²) - b| ≥ μ` on `[x1, x2] ⊆ [L/4, 4L]` and `|a| / L² ≤ 4 μ`. -/
theorem osc_1d_inv_lin_ibp3_bound {x1 x2 L a b M0 μ : ℝ}
    (hx12 : x1 ≤ x2) (hL : 0 < L) (hM0 : 0 ≤ M0) (hμ : 0 < μ)
    (hx1 : L / 4 ≤ x1) (hx2 : x2 ≤ 4 * L)
    (hdom : ∀ x ∈ Set.Icc x1 x2, μ ≤ |-(a / x ^ 2) - b|)
    (ha_le : |a| / L ^ 2 ≤ 4 * μ)
    {u u1 u2 u3 : ℝ → ℂ}
    (hu1 : ∀ x ∈ Set.Icc x1 x2, HasDerivAt u (u1 x) x)
    (hu2 : ∀ x ∈ Set.Icc x1 x2, HasDerivAt u1 (u2 x) x)
    (hu3 : ∀ x ∈ Set.Icc x1 x2, HasDerivAt u2 (u3 x) x)
    (hu3c : ContinuousOn u3 (Set.Icc x1 x2))
    (hvan0 : u x1 = 0 ∧ u x2 = 0) (hvan1 : u1 x1 = 0 ∧ u1 x2 = 0) (hvan2 : u2 x1 = 0 ∧ u2 x2 = 0)
    (hbu0 : ∀ x ∈ Set.Icc x1 x2, ‖u x‖ ≤ M0)
    (hbu1 : ∀ x ∈ Set.Icc x1 x2, ‖u1 x‖ ≤ M0 / L)
    (hbu2 : ∀ x ∈ Set.Icc x1 x2, ‖u2 x‖ ≤ M0 / L ^ 2)
    (hbu3 : ∀ x ∈ Set.Icc x1 x2, ‖u3 x‖ ≤ M0 / L ^ 3) :
    ‖∫ x in x1..x2, u x * Complex.exp (((a / x - b * x : ℝ) : ℂ) * Complex.I)‖ ≤
      (10 ^ 30 : ℝ) * L * M0 / (L * μ) ^ 3 := by
  have hx_pos : ∀ x ∈ Set.Icc x1 x2, 0 < x := fun x hx => by linarith only [hx.1, hx1, hL]
  let F : ℝ → ℝ := fun x => a / x - b * x
  let F' : ℝ → ℝ := fun x => -(a / x ^ 2) - b
  let F2 : ℝ → ℝ := fun x => 2 * a / x ^ 3
  let F3 : ℝ → ℝ := fun x => -(6 * a / x ^ 4)
  let F4 : ℝ → ℝ := fun x => 24 * a / x ^ 5
  let r : ℝ → ℝ := fun x => (F' x)⁻¹
  let r1 : ℝ → ℝ := fun x => -(F2 x) / F' x ^ 2
  let r2 : ℝ → ℝ := fun x => 2 * F2 x ^ 2 / F' x ^ 3 - F3 x / F' x ^ 2
  let r3 : ℝ → ℝ := fun x => -6 * F2 x ^ 3 / F' x ^ 4 + 6 * F2 x * F3 x / F' x ^ 3 - F4 x / F' x ^ 2
  have hF'_ne : ∀ x ∈ Set.Icc x1 x2, F' x ≠ 0 := fun x hx hz => by
    have := hdom x hx; dsimp [F'] at hz; rw [hz, abs_zero] at this; linarith only [this, hμ]
  have hF : ∀ x ∈ Set.Icc x1 x2, HasDerivAt F (F' x) x := fun x hx => by
    have hxp := (hx_pos x hx).ne'
    have h1 : HasDerivAt (fun t : ℝ => a / t) (-(a / x ^ 2)) x :=
      ((hasDerivAt_const x a).div (hasDerivAt_id' x) hxp).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => b * t) b x := by simpa using (hasDerivAt_id' x).const_mul b
    exact h1.sub h2
  have hF1 : ∀ x ∈ Set.Icc x1 x2, HasDerivAt F' (F2 x) x := fun x hx => by
    have hxp := (hx_pos x hx).ne'
    have h1 : HasDerivAt (fun t : ℝ => -(a / t ^ 2)) (2 * a / x ^ 3) x :=
      (((hasDerivAt_const x a).div (hasDerivAt_pow 2 x) (pow_ne_zero 2 hxp)).neg).congr_deriv
        (by field_simp [hxp]; ring)
    exact h1.sub_const b
  have hF2 : ∀ x ∈ Set.Icc x1 x2, HasDerivAt F2 (F3 x) x := fun x hx => by
    have hxp := (hx_pos x hx).ne'
    exact ((hasDerivAt_const x (2 * a)).div (hasDerivAt_pow 3 x) (pow_ne_zero 3 hxp)).congr_deriv
      (by dsimp [F3]; field_simp [hxp]; ring)
  have hF3 : ∀ x ∈ Set.Icc x1 x2, HasDerivAt F3 (F4 x) x := fun x hx => by
    have hxp := (hx_pos x hx).ne'
    exact (((hasDerivAt_const x (6 * a)).div (hasDerivAt_pow 4 x) (pow_ne_zero 4 hxp)).neg).congr_deriv
      (by dsimp [F4]; field_simp [hxp]; ring)
  have hr1 : ∀ x ∈ Set.Icc x1 x2, HasDerivAt r (r1 x) x := fun x hx =>
    ((hF1 x hx).inv (hF'_ne x hx)).congr_deriv (by dsimp [r1])
  have hr2 : ∀ x ∈ Set.Icc x1 x2, HasDerivAt r1 (r2 x) x := fun x hx => by
    have hne := hF'_ne x hx
    exact ((hF2 x hx).neg.div ((hF1 x hx).pow 2) (pow_ne_zero 2 hne)).congr_deriv (by dsimp [r2]; field_simp [hne]; ring)
  have hr3 : ∀ x ∈ Set.Icc x1 x2, HasDerivAt r2 (r3 x) x := fun x hx => by
    have hne := hF'_ne x hx
    have hd1 := (((hF2 x hx).pow 2).const_mul 2).div ((hF1 x hx).pow 3) (pow_ne_zero 3 hne)
    have hd2 := (hF3 x hx).div ((hF1 x hx).pow 2) (pow_ne_zero 2 hne)
    exact (hd1.sub hd2).congr_deriv (by dsimp [r3]; field_simp [hne]; ring)
  have hr3c : ContinuousOn r3 (Set.Icc x1 x2) := by
    have hF'c : ContinuousOn F' (Set.Icc x1 x2) := fun x hx => (hF1 x hx).continuousAt.continuousWithinAt
    have hF2c : ContinuousOn F2 (Set.Icc x1 x2) := fun x hx => (hF2 x hx).continuousAt.continuousWithinAt
    have hF3c : ContinuousOn F3 (Set.Icc x1 x2) := fun x hx => (hF3 x hx).continuousAt.continuousWithinAt
    have hF4c : ContinuousOn F4 (Set.Icc x1 x2) :=
      continuousOn_const.div (continuous_pow 5).continuousOn fun x hx => pow_ne_zero 5 (hx_pos x hx).ne'
    have hne4 : ∀ x ∈ Set.Icc x1 x2, F' x ^ 4 ≠ 0 := fun x hx => pow_ne_zero 4 (hF'_ne x hx)
    have hne3 : ∀ x ∈ Set.Icc x1 x2, F' x ^ 3 ≠ 0 := fun x hx => pow_ne_zero 3 (hF'_ne x hx)
    have hne2 : ∀ x ∈ Set.Icc x1 x2, F' x ^ 2 ≠ 0 := fun x hx => pow_ne_zero 2 (hF'_ne x hx)
    exact (((continuousOn_const.mul (hF2c.pow 3)).div (hF'c.pow 4) hne4).add
      (((continuousOn_const.mul hF2c).mul hF3c).div (hF'c.pow 3) hne3)).sub
      (hF4c.div (hF'c.pow 2) hne2)
  let Bq : ℝ := 10 ^ 9 / μ
  have hBq : 0 ≤ Bq := by dsimp [Bq]; positivity
  have hF2_bd : ∀ x ∈ Set.Icc x1 x2, |F2 x| ≤ 512 * μ / L := fun x hx => by
    have hx_lo : L / 4 ≤ x := hx1.trans hx.1
    dsimp [F2]; rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow, abs_of_pos (hx_pos x hx)]
    have h1 : 2 * |a| / x ^ 3 ≤ 2 * |a| / (L / 4) ^ 3 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) hx_lo 3)
    have h2 : 2 * |a| / (L / 4) ^ 3 = 128 * (|a| / L ^ 2) / L := by field_simp [hL.ne']; ring
    have h3 : 128 * (|a| / L ^ 2) / L ≤ 512 * μ / L :=
      div_le_div_of_nonneg_right (by linarith only [ha_le]) hL.le
    linarith only [h1, h2, h3]
  have hF3_bd : ∀ x ∈ Set.Icc x1 x2, |F3 x| ≤ 6144 * μ / L ^ 2 := fun x hx => by
    have hx_lo : L / 4 ≤ x := hx1.trans hx.1
    dsimp [F3]; rw [abs_neg, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_pow, abs_of_pos (hx_pos x hx)]
    have h1 : 6 * |a| / x ^ 4 ≤ 6 * |a| / (L / 4) ^ 4 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) hx_lo 4)
    have h2 : 6 * |a| / (L / 4) ^ 4 = 1536 * (|a| / L ^ 2) / L ^ 2 := by field_simp [hL.ne']; ring
    have h3 : 1536 * (|a| / L ^ 2) / L ^ 2 ≤ 6144 * μ / L ^ 2 :=
      div_le_div_of_nonneg_right (by linarith only [ha_le]) (sq_nonneg L)
    linarith only [h1, h2, h3]
  have hF4_bd : ∀ x ∈ Set.Icc x1 x2, |F4 x| ≤ 98304 * μ / L ^ 3 := fun x hx => by
    have hx_lo : L / 4 ≤ x := hx1.trans hx.1
    dsimp [F4]; rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24), abs_pow, abs_of_pos (hx_pos x hx)]
    have h1 : 24 * |a| / x ^ 5 ≤ 24 * |a| / (L / 4) ^ 5 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) hx_lo 5)
    have h2 : 24 * |a| / (L / 4) ^ 5 = 24576 * (|a| / L ^ 2) / L ^ 3 := by field_simp [hL.ne']; ring
    have h3 : 24576 * (|a| / L ^ 2) / L ^ 3 ≤ 98304 * μ / L ^ 3 :=
      div_le_div_of_nonneg_right (by linarith only [ha_le]) (by positivity)
    linarith only [h1, h2, h3]
  have hbr0 : ∀ x ∈ Set.Icc x1 x2, |r x| ≤ Bq := fun x hx => by
    dsimp [r, Bq]; rw [abs_inv]
    have h1 : |F' x|⁻¹ ≤ μ⁻¹ := inv_anti₀ hμ (hdom x hx)
    have h2 : μ⁻¹ ≤ 10 ^ 9 / μ := by rw [div_eq_mul_inv]; nlinarith only [inv_pos.mpr hμ]
    linarith only [h1, h2]
  have hbr1 : ∀ x ∈ Set.Icc x1 x2, |r1 x| ≤ Bq / L := fun x hx => by
    dsimp [r1, Bq]; rw [abs_div, abs_neg, abs_pow]
    have h1 : |F2 x| / |F' x| ^ 2 ≤ (512 * μ / L) / μ ^ 2 :=
      div_le_div₀ (by positivity) (hF2_bd x hx) (pow_pos hμ 2) (pow_le_pow_left₀ hμ.le (hdom x hx) 2)
    have h2 : (512 * μ / L) / μ ^ 2 = 512 / (μ * L) := by field_simp [hμ.ne', hL.ne']
    rw [show (10 ^ 9 : ℝ) / μ / L = 10 ^ 9 / (μ * L) by ring]
    exact (h1.trans_eq h2).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have hbr2 : ∀ x ∈ Set.Icc x1 x2, |r2 x| ≤ Bq / L ^ 2 := fun x hx => by
    dsimp [r2, Bq]
    have htri := abs_sub (2 * F2 x ^ 2 / F' x ^ 3) (F3 x / F' x ^ 2)
    have h1 : |2 * F2 x ^ 2 / F' x ^ 3| ≤ 2 * (512 * μ / L) ^ 2 / μ ^ 3 := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow, abs_pow]
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hF2_bd x hx) 2) (by norm_num))
        (pow_pos hμ 3) (pow_le_pow_left₀ hμ.le (hdom x hx) 3)
    have h2 : |F3 x / F' x ^ 2| ≤ (6144 * μ / L ^ 2) / μ ^ 2 := by
      rw [abs_div, abs_pow]
      exact div_le_div₀ (by positivity) (hF3_bd x hx) (pow_pos hμ 2) (pow_le_pow_left₀ hμ.le (hdom x hx) 2)
    have h1' : 2 * (512 * μ / L) ^ 2 / μ ^ 3 = 524288 / (μ * L ^ 2) := by field_simp [hμ.ne', hL.ne']; ring
    have h2' : (6144 * μ / L ^ 2) / μ ^ 2 = 6144 / (μ * L ^ 2) := by field_simp [hμ.ne', hL.ne']
    have htot : |r2 x| ≤ 530432 / (μ * L ^ 2) := by
      dsimp [r2]
      linarith only [htri, h1, h2, h1', h2',
        show 524288 / (μ * L ^ 2) + 6144 / (μ * L ^ 2) = 530432 / (μ * L ^ 2) by ring]
    rw [show (10 ^ 9 : ℝ) / μ / L ^ 2 = 10 ^ 9 / (μ * L ^ 2) by ring]
    exact htot.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have hbr3 : ∀ x ∈ Set.Icc x1 x2, |r3 x| ≤ Bq / L ^ 3 := fun x hx => by
    dsimp [r3, Bq]
    have htri1 := abs_sub (-6 * F2 x ^ 3 / F' x ^ 4 + 6 * F2 x * F3 x / F' x ^ 3) (F4 x / F' x ^ 2)
    have htri2 := abs_add_le (-6 * F2 x ^ 3 / F' x ^ 4) (6 * F2 x * F3 x / F' x ^ 3)
    have h1 : |-6 * F2 x ^ 3 / F' x ^ 4| ≤ 6 * (512 * μ / L) ^ 3 / μ ^ 4 := by
      rw [abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_pow, abs_pow]
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hF2_bd x hx) 3) (by norm_num))
        (pow_pos hμ 4) (pow_le_pow_left₀ hμ.le (hdom x hx) 4)
    have h2 : |6 * F2 x * F3 x / F' x ^ 3| ≤ 6 * (512 * μ / L) * (6144 * μ / L ^ 2) / μ ^ 3 := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_pow]
      exact div_le_div₀ (by positivity)
        (mul_le_mul (mul_le_mul_of_nonneg_left (hF2_bd x hx) (by norm_num)) (hF3_bd x hx) (abs_nonneg _) (by positivity))
        (pow_pos hμ 3) (pow_le_pow_left₀ hμ.le (hdom x hx) 3)
    have h3 : |F4 x / F' x ^ 2| ≤ (98304 * μ / L ^ 3) / μ ^ 2 := by
      rw [abs_div, abs_pow]
      exact div_le_div₀ (by positivity) (hF4_bd x hx) (pow_pos hμ 2) (pow_le_pow_left₀ hμ.le (hdom x hx) 2)
    have h1' : 6 * (512 * μ / L) ^ 3 / μ ^ 4 = 805306368 / (μ * L ^ 3) := by field_simp [hμ.ne', hL.ne']; ring
    have h2' : 6 * (512 * μ / L) * (6144 * μ / L ^ 2) / μ ^ 3 = 18874368 / (μ * L ^ 3) := by field_simp [hμ.ne', hL.ne']; ring
    have h3' : (98304 * μ / L ^ 3) / μ ^ 2 = 98304 / (μ * L ^ 3) := by field_simp [hμ.ne', hL.ne']
    have htot : |r3 x| ≤ 824279040 / (μ * L ^ 3) := by
      dsimp [r3]
      linarith only [htri1, htri2, h1, h2, h3, h1', h2', h3',
        show 805306368 / (μ * L ^ 3) + 18874368 / (μ * L ^ 3) + 98304 / (μ * L ^ 3) =
          824279040 / (μ * L ^ 3) by ring]
    rw [show (10 ^ 9 : ℝ) / μ / L ^ 3 = 10 ^ 9 / (μ * L ^ 3) by ring]
    exact htot.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have hibp := ibp_osc_three_bound hx12 hL hM0 hBq hF (fun x hx => mul_inv_cancel₀ (hF'_ne x hx))
    hr1 hr2 hr3 hr3c hu1 hu2 hu3 hu3c hvan0 hvan1 hvan2 hbr0 hbr1 hbr2 hbr3 hbu0 hbu1 hbu2 hbu3
  have hlen : x2 - x1 ≤ 4 * L := by linarith only [hx1, hx2, hL]
  have hBqL : (Bq / L) ^ 3 = (10 ^ 27 : ℝ) / (L * μ) ^ 3 := by dsimp [Bq]; field_simp [hL.ne', hμ.ne']
  calc ‖∫ x in x1..x2, u x * Complex.exp (((a / x - b * x : ℝ) : ℂ) * Complex.I)‖
      ≤ 48 * (x2 - x1) * M0 * (Bq / L) ^ 3 := hibp
    _ ≤ 48 * (4 * L) * M0 * ((10 ^ 27 : ℝ) / (L * μ) ^ 3) := by
        rw [hBqL]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen (by norm_num)) hM0) (by positivity)
    _ = (192 * 10 ^ 27 : ℝ) * L * M0 / (L * μ) ^ 3 := by ring
    _ ≤ (10 ^ 30 : ℝ) * L * M0 / (L * μ) ^ 3 := by
        have hnn : 0 ≤ L * M0 / (L * μ) ^ 3 := by positivity
        linarith only [hnn,
          show (192 * 10 ^ 27 : ℝ) * L * M0 / (L * μ) ^ 3 = (192 * 10 ^ 27 : ℝ) * (L * M0 / (L * μ) ^ 3) by ring,
          show (10 ^ 30 : ℝ) * L * M0 / (L * μ) ^ 3 = (10 ^ 30 : ℝ) * (L * M0 / (L * μ) ^ 3) by ring]

/-! ### Section 3: 2-variable chain rule from continuous coordinate derivatives -/

lemma hasDerivAt_comp_pair {G Gx Gy : ℝ → ℝ → ℂ} {p q : ℝ → ℝ} {t₀ p' q' : ℝ}
    (hGx_cont : Continuous (Function.uncurry Gx))
    (hGx : ∀ x y : ℝ, HasDerivAt (fun u => G u y) (Gx x y) x)
    (hGy : ∀ x y : ℝ, HasDerivAt (fun v => G x v) (Gy x y) y)
    (hp : HasDerivAt p p' t₀) (hq : HasDerivAt q q' t₀) :
    HasDerivAt (fun t : ℝ => G (p t) (q t)) ((p' : ℂ) * Gx (p t₀) (q t₀) + (q' : ℂ) * Gy (p t₀) (q t₀)) t₀ := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hshift : Tendsto (fun s : ℝ => t₀ + s) (𝓝[≠] (0 : ℝ)) (𝓝 t₀) := by
    have hc : Continuous (fun s : ℝ => t₀ + s) := continuous_const.add continuous_id
    have h0 := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    simpa only [add_zero] using h0
  have h1_int : ∀ s : ℝ, G (p (t₀ + s)) (q (t₀ + s)) - G (p t₀) (q (t₀ + s)) =
      ((p (t₀ + s) - p t₀ : ℝ) : ℂ) * ∫ u in (0 : ℝ)..1, Gx (p t₀ + u * (p (t₀ + s) - p t₀)) (q (t₀ + s)) := by
    intro s
    let Δ : ℝ := p (t₀ + s) - p t₀
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun r : ℝ => G (p t₀ + r * Δ) (q (t₀ + s))) ((Δ : ℂ) * Gx (p t₀ + u * Δ) (q (t₀ + s))) u := fun u _ => by
      have hlin : HasDerivAt (fun r : ℝ => p t₀ + r * Δ) Δ u := by
        simpa using ((hasDerivAt_id' u).mul_const Δ).const_add (p t₀)
      have hcomp := (hGx (p t₀ + u * Δ) (q (t₀ + s))).scomp u hlin
      simpa only [Function.comp_def, Complex.real_smul] using hcomp
    have hc : Continuous (fun u : ℝ => (Δ : ℂ) * Gx (p t₀ + u * Δ) (q (t₀ + s))) :=
      continuous_const.mul (hGx_cont.comp ((continuous_const.add (continuous_id.mul continuous_const)).prodMk continuous_const))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_const_mul] at hftc
    simpa [Δ] using hftc.symm
  have hp_sl : Tendsto (fun s : ℝ => s⁻¹ * (p (t₀ + s) - p t₀)) (𝓝[≠] 0) (𝓝 p') := by
    have := hasDerivAt_iff_tendsto_slope_zero.mp hp
    simpa [smul_eq_mul] using this
  have hq_comp : Tendsto (fun s : ℝ => ((s⁻¹ : ℝ) : ℂ) * (G (p t₀) (q (t₀ + s)) - G (p t₀) (q t₀)))
      (𝓝[≠] 0) (𝓝 ((q' : ℂ) * Gy (p t₀) (q t₀))) := by
    have hd : HasDerivAt (fun t : ℝ => G (p t₀) (q t)) ((q' : ℂ) * Gy (p t₀) (q t₀)) t₀ := by
      have hcomp := (hGy (p t₀) (q t₀)).scomp t₀ hq
      simpa only [Function.comp_def, Complex.real_smul] using hcomp
    simpa only [Complex.real_smul] using hasDerivAt_iff_tendsto_slope_zero.mp hd
  have hgx_lim : Tendsto (fun s : ℝ => ∫ u in (0 : ℝ)..1, Gx (p t₀ + u * (p (t₀ + s) - p t₀)) (q (t₀ + s)))
      (𝓝[≠] 0) (𝓝 (Gx (p t₀) (q t₀))) := by
    have hp_lim : Tendsto (fun s : ℝ => p (t₀ + s)) (𝓝[≠] 0) (𝓝 (p t₀)) := hp.continuousAt.tendsto.comp hshift
    have hq_lim : Tendsto (fun s : ℝ => q (t₀ + s)) (𝓝[≠] 0) (𝓝 (q t₀)) := hq.continuousAt.tendsto.comp hshift
    have hball_mem : ∀ᶠ s in 𝓝[≠] (0 : ℝ), |p (t₀ + s) - p t₀| ≤ 1 ∧ |q (t₀ + s) - q t₀| ≤ 1 := by
      have hm1 := (hp_lim.sub_const (p t₀)) (by simpa [sub_self] using Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one)
      have hm2 := (hq_lim.sub_const (q t₀)) (by simpa [sub_self] using Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one)
      filter_upwards [hm1, hm2] with s hs1 hs2
      exact ⟨by simpa [Metric.mem_closedBall, Real.dist_eq] using hs1,
        by simpa [Metric.mem_closedBall, Real.dist_eq] using hs2⟩
    let K : Set (ℝ × ℝ) := Set.Icc (p t₀ - 1) (p t₀ + 1) ×ˢ Set.Icc (q t₀ - 1) (q t₀ + 1)
    obtain ⟨MG, hMG⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hGx_cont.continuousOn (s := K))
    have hdom : Tendsto (fun s : ℝ => ∫ u in (0 : ℝ)..1, Gx (p t₀ + u * (p (t₀ + s) - p t₀)) (q (t₀ + s)))
        (𝓝[≠] 0) (𝓝 (∫ _u in (0 : ℝ)..1, Gx (p t₀) (q t₀))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => max MG 0)
        (Eventually.of_forall fun s =>
          (hGx_cont.comp ((continuous_const.add (continuous_id.mul continuous_const)).prodMk continuous_const)).aestronglyMeasurable)
        ?_ intervalIntegrable_const ?_
      · filter_upwards [hball_mem] with s ⟨hs1, hs2⟩
        filter_upwards with u hu
        rw [Set.uIoc_of_le zero_le_one] at hu
        have hmem : (p t₀ + u * (p (t₀ + s) - p t₀), q (t₀ + s)) ∈ K := by
          have h1 : |u * (p (t₀ + s) - p t₀)| ≤ 1 := by
            rw [abs_mul, abs_of_nonneg hu.1.le]; nlinarith only [hu.1, hu.2, hs1, abs_nonneg (p (t₀ + s) - p t₀)]
          exact ⟨⟨by linarith only [(abs_le.mp h1).1], by linarith only [(abs_le.mp h1).2]⟩,
            ⟨by linarith only [(abs_le.mp hs2).1], by linarith only [(abs_le.mp hs2).2]⟩⟩
        exact (hMG _ hmem).trans (le_max_left _ _)
      · filter_upwards with u _
        have h1 : Tendsto (fun s : ℝ => p t₀ + u * (p (t₀ + s) - p t₀)) (𝓝[≠] 0) (𝓝 (p t₀)) := by
          have := ((hp_lim.sub_const (p t₀)).const_mul u).const_add (p t₀)
          simpa using this
        exact (hGx_cont.continuousAt (x := (p t₀, q t₀))).tendsto.comp (h1.prodMk_nhds hq_lim)
    simpa using hdom
  have h1_lim : Tendsto (fun s : ℝ =>
      (((s⁻¹ * (p (t₀ + s) - p t₀) : ℝ) : ℂ) *
        ∫ u in (0 : ℝ)..1, Gx (p t₀ + u * (p (t₀ + s) - p t₀)) (q (t₀ + s))))
      (𝓝[≠] 0) (𝓝 ((p' : ℂ) * Gx (p t₀) (q t₀))) :=
    ((Complex.continuous_ofReal.tendsto p').comp hp_sl).mul hgx_lim
  refine (h1_lim.add hq_comp).congr fun s => ?_
  have hsplit : G (p (t₀ + s)) (q (t₀ + s)) - G (p t₀) (q t₀) =
      (G (p (t₀ + s)) (q (t₀ + s)) - G (p t₀) (q (t₀ + s))) +
      (G (p t₀) (q (t₀ + s)) - G (p t₀) (q t₀)) := by ring
  rw [hsplit, smul_add, h1_int s, Complex.real_smul, Complex.real_smul]
  push_cast; ring

end

end HeathBrown1979
