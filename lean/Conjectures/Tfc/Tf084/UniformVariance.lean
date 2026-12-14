import Conjectures.Tfc.Tf084.Common

open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal

noncomputable section

namespace TF084

private abbrev params (e t : ℝ) : TfcTf000.Parameters :=
  ⟨3, e ^ 2, 2 / (2 - e), 2 / (2 - e) * (2 + t * e)⟩

private theorem params_ok {e t : ℝ} (he : 0 < e) (he1 : e < 1) (ht : 0 < t) :
    (params e t).IsAdmissible := by
  have hd : 0 < 2 - e := by linarith
  have hp : 0 < 2 / (2 - e) := by positivity
  simp only [TfcTf000.Parameters.IsAdmissible, Nat.cast_ofNat]
  refine ⟨by decide, pow_pos he 2, by nlinarith, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) hd]
    nlinarith [mul_pos he (show (0 : ℝ) < 3 - 2 * e + e ^ 2 by nlinarith)]
  · apply lt_trans (b := 2 / (2 - e) * 2)
    · rw [div_lt_iff₀ (by positivity)]
      nlinarith [mul_pos hp (pow_pos he 2)]
    · exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _ (mul_pos ht he)) hp

private theorem ground_from_tuple {e t : ℝ} (he : 0 < e) (he1 : e < 1) (ht : 0 < t)
    {u : X → ℝ} (hu : tuple e t u) : TfcTf000.IsGroundState (params e t) u :=
  Tf051Proof.ground_from_target (params_ok he he1 ht) hu

private theorem ground_shift {e t : ℝ} (he : 0 < e) (he1 : e < 1) (ht : 0 < t)
    {u : X → ℝ} (hu : tuple e t u) (y : X) :
    TfcTf000.IsGroundState (params e t) (fun x : X => u (y + x)) := by
  have h := (TfcTf000.isGroundState_translate_iff (params e t) (-y) u).mpr
    (ground_from_tuple he he1 ht hu)
  have hh : TfcTf000.translate (-y) u = fun x : X => u (y + x) := by
    funext x
    simp [TfcTf000.translate, add_comm]
  rwa [hh] at h

private def powers (e d : ℝ) (f : X → ℝ) : Prop :=
  Integrable (fun x => f x ^ (2 - e)) volume ∧ Integrable (fun x => f x ^ (2 + d)) volume

private theorem sq_le_powers {x e d : ℝ} (he : 0 < e) (hd : 0 < d) (hx : 0 ≤ x) :
    x ^ 2 ≤ x ^ (2 - e) + x ^ (2 + d) := by
  rcases hx.eq_or_lt with rfl | h
  · rw [zero_pow (by decide : 2 ≠ 0)]
    positivity
  rw [← Real.rpow_two]
  rcases le_total x 1 with h' | h'
  · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_ge h h' (by linarith))
      (Real.rpow_nonneg hx _)
  · exact le_add_of_nonneg_of_le (Real.rpow_nonneg hx _)
      (Real.rpow_le_rpow_of_exponent_le h' (by linarith))

private theorem log_sq_estimate {x b : ℝ} (hx : 0 < x) (hb : b ≠ 0) (h : 0 ≤ b * Real.log x) :
    TF082.mom x ≤ (b ^ 2)⁻¹ * x ^ (2 + 2 * b) := by
  have hh := Real.log_le_self (Real.rpow_nonneg hx.le b)
  rw [Real.log_rpow hx] at hh
  have ht := pow_le_pow_left₀ h hh 2
  rw [← Real.rpow_mul_natCast hx.le b 2] at ht
  norm_num only [Nat.cast_ofNat] at ht
  rw [Real.rpow_add hx, Real.rpow_two, mul_comm 2 b, ← div_eq_inv_mul,
    le_div_iff₀ (by positivity : 0 < b ^ 2)]
  calc
    TF082.mom x * b ^ 2 = x ^ 2 * (b * Real.log x) ^ 2 := by unfold TF082.mom; ring
    _ ≤ x ^ 2 * x ^ (b * 2) := mul_le_mul_of_nonneg_left ht (sq_nonneg _)

private theorem mom_le_powers {x e d : ℝ} (he : 0 < e) (hd : 0 < d) (hx : 0 ≤ x) :
    TF082.mom x ≤ ((-e / 2) ^ 2)⁻¹ * x ^ (2 - e) + ((d / 2) ^ 2)⁻¹ * x ^ (2 + d) := by
  rcases hx.eq_or_lt with rfl | h
  · rw [show TF082.mom 0 = 0 by simp [TF082.mom]]
    positivity
  rcases le_total (Real.log x) 0 with h' | h'
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have hh := log_sq_estimate h (show -e / 2 ≠ 0 by linarith)
      (mul_nonneg_of_nonpos_of_nonpos (by linarith) h')
    rwa [show 2 + 2 * (-e / 2) = 2 - e by ring] at hh
  · apply le_add_of_nonneg_of_le (by positivity)
    have hh := log_sq_estimate h (show d / 2 ≠ 0 by positivity)
      (mul_nonneg (by positivity) h')
    rwa [show 2 + 2 * (d / 2) = 2 + d by ring] at hh

private theorem powers_regular {e d : ℝ} {f : X → ℝ} (hp : powers e d f)
    (he : 0 < e) (hd : 0 < d) (hf : AEMeasurable f volume) (hn : ∀ x, 0 ≤ f x) :
    MemLp f 2 volume ∧ Integrable (fun x => TF082.mom (f x)) volume := by
  constructor
  · rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
    apply (hp.1.add hp.2).mono' (hf.pow_const (2 : ℕ)).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_le_powers he hd (hn x)
  · apply ((hp.1.const_mul ((-e / 2) ^ 2)⁻¹).add (hp.2.const_mul ((d / 2) ^ 2)⁻¹)).mono'
      ((hf.mul hf.log).pow_const (2 : ℕ)).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact mom_le_powers he hd (hn x)

private theorem powers_dil {e d : ℝ} {f : X → ℝ} (hp : powers e d f) (hn : ∀ x, 0 ≤ f x)
    {L a : ℝ} (hL : 0 < L) (ha : 0 < a) :
    powers e d (TF082.dilation a L f) := by
  have h (r : ℝ) (hi : Integrable (fun x => f x ^ r) volume) :
      Integrable (fun x => TF082.dilation a L f x ^ r) volume := by
    apply ((hi.comp_smul hL.ne').const_mul (a ^ r)).congr
    exact .of_forall fun x => (Real.mul_rpow ha.le (hn (L • x))).symm
  exact ⟨h _ hp.1, h _ hp.2⟩

private def raw (p : ℝ) (u : X → ℝ) (y z : X) : ℝ := |u (y + z)| ^ p
private def unit (f : X → ℝ) (x : X) : ℝ := f x / Real.sqrt (area f)
private def dscale (f : X → ℝ) : ℝ := Real.exp (-2 * Ent f / 3)
private def normed (f : X → ℝ) : X → ℝ := TF082.dilation (dscale f ^ ((3 : ℝ) / 2)) (dscale f) f

private theorem unit_eq (f : X → ℝ) : unit f = TF082.dilation (Real.sqrt (area f))⁻¹ 1 f := by
  ext x
  rw [unit, TF082.dilation, one_smul, div_eq_inv_mul]

private theorem unit_area {f : X → ℝ} (hb : 0 < area f) : area (unit f) = 1 := by
  change TF082.A (unit f) = 1
  rw [unit_eq, TF082.A_dil zero_lt_one, one_pow, div_one, inv_pow, Real.sq_sqrt hb.le]
  change (area f)⁻¹ * area f = 1
  exact inv_mul_cancel₀ hb.ne'

private theorem raw_bounds {e d p : ℝ} (he : 0 < e) (he1 : e < 1) (hd : 0 < d)
    (hp : p = 2 / (2 - e)) {u : X → ℝ} (h2 : MemLp u 2 volume)
    (hq : MemLp u (ENNReal.ofReal (p * (2 + d))) volume)
    (hz : ¬ (u =ᵐ[volume] (fun _ => 0))) (y : X) :
    AEMeasurable (raw p u y) volume ∧ (∀ x, 0 ≤ raw p u y x) ∧
      powers e d (raw p u y) ∧ 0 < area (raw p u y) := by
  have h2e : 0 < 2 - e := by linarith
  have hp0 : 0 < p := by rw [hp]; positivity
  have hq0 : 0 < p * (2 + d) := by positivity
  have hm : AEMeasurable (raw p u y) volume :=
    (h2.aemeasurable.comp_quasiMeasurePreserving
      (measurePreserving_add_left volume y).quasiMeasurePreserving).abs.pow_const p
  have hn : ∀ x : X, 0 ≤ raw p u y x := fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hw : powers e d (raw p u y) := by
    constructor
    · apply (h2.integrable_sq.comp_add_left y).congr
      filter_upwards with x
      rw [raw, ← Real.rpow_mul (abs_nonneg _), hp, div_mul_cancel₀ _ h2e.ne', Real.rpow_two, sq_abs]
    · have hi := hq.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hq0) ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hq0.le] at hi
      apply (hi.comp_add_left y).congr
      filter_upwards with x
      rw [raw, Real.norm_eq_abs, Real.rpow_mul (abs_nonneg _)]
  refine ⟨hm, hn, hw, ?_⟩
  have hi := (powers_regular hw he hd hm hn).1.integrable_sq
  apply lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _)
  intro h
  have h0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp h.symm
  apply hz
  filter_upwards [(measurePreserving_add_left volume (-y)).quasiMeasurePreserving.ae h0] with x hx
  change (|u (y + (-y + x))| ^ p) ^ 2 = 0 at hx
  rw [add_neg_cancel_left, sq_eq_zero_iff, Real.rpow_eq_zero (abs_nonneg _) hp0.ne',
    abs_eq_zero] at hx
  exact hx

private theorem dil_meas {f : X → ℝ} (hm : AEMeasurable f volume) {L : ℝ} (hL : 0 < L) (a : ℝ) :
    AEMeasurable (TF082.dilation a L f) volume :=
  (hm.comp_quasiMeasurePreserving ((volume : Measure X).quasiMeasurePreserving_smul hL.ne')).const_mul a

private theorem dil_nn {f : X → ℝ} (hn : ∀ x, 0 ≤ f x) {a : ℝ} (ha : 0 < a) (L : ℝ) :
    ∀ x, 0 ≤ TF082.dilation a L f x := fun _ => mul_nonneg ha.le (hn _)

private theorem centered_dil {f : X → ℝ} (hf : centered f) {a L : ℝ}
    (ha : 0 < a) (hL : 0 < L) : centered (TF082.dilation a L f) := by
  obtain ⟨u, hu, he⟩ := hf
  refine ⟨fun r => a * u (L * r), ?_, ?_⟩
  · intro x hx y hy h
    exact mul_le_mul_of_nonneg_left
      (hu (mul_nonneg hL.le hx) (mul_nonneg hL.le hy) (mul_le_mul_of_nonneg_left h hL.le)) ha.le
  · filter_upwards [((volume : Measure X).quasiMeasurePreserving_smul hL.ne').ae he] with x hx
    change f (L • x) = u ‖L • x‖ at hx
    rw [TF082.dilation, hx, norm_smul, Real.norm_of_nonneg hL.le]

private theorem raw_centered {p : ℝ} (hp : 0 < p) {u : X → ℝ}
    (hn : ∀ᵐ x ∂volume, 0 ≤ u x) {y : X} (hr : centered (fun x => u (y + x))) :
    centered (raw p u y) := by
  obtain ⟨v, hv, he⟩ := hr
  refine ⟨fun r => (max 0 (v r)) ^ p, ?_, ?_⟩
  · intro x hx z hz h
    exact Real.rpow_le_rpow (le_max_left _ _) (max_le_max le_rfl (hv hx hz h)) hp.le
  · filter_upwards [he, (measurePreserving_add_left volume y).quasiMeasurePreserving.ae hn] with x hx hh
    rw [raw, abs_of_nonneg hh, ← hx, max_eq_right hh]

private theorem normed_area_ent {f : X → ℝ} (hf : MemLp f 2 volume)
    (hm : Integrable (fun x => TF082.mom (f x)) volume) (hb : area f = 1) :
    area (normed f) = 1 ∧ Ent (normed f) = 0 := by
  have hL : 0 < dscale f := Real.exp_pos _
  have ha : 0 < dscale f ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hL _
  have hs : (dscale f ^ ((3 : ℝ) / 2)) ^ 2 / dscale f ^ 3 = 1 := by
    rw [← Real.rpow_mul_natCast hL.le, show (3 : ℝ) / 2 * (↑(2 : ℕ) : ℝ) = (↑(3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, div_self (by positivity)]
  have he : Real.log (dscale f ^ ((3 : ℝ) / 2)) = -Ent f := by
    rw [Real.log_rpow hL, dscale, Real.log_exp]
    ring
  obtain ⟨hE, _, _⟩ := TF082.moment_formulas hf hm hL ha
  change TF082.A (normed f) = 1 ∧ TF082.Ent (normed f) = 0
  unfold normed
  rw [TF082.A_dil hL, hE, he, hs]
  change 1 * area f = 1 ∧ 1 * (Ent f + -Ent f * area f) = 0
  rw [hb]
  exact ⟨by ring, by ring⟩

private theorem density_full {e t : ℝ} (he : 0 < e) (he1 : e < 1) (ht : 0 < t)
    {u : X → ℝ} {y : X} (hu : tuple e t u) (hc : centered (fun x => u (y + x))) :
    let f := density (2 / (2 - e)) u y
    MemLp f 2 volume ∧ (∀ x, 0 ≤ f x) ∧ powers e (t * e) f ∧
      area f = 1 ∧ Ent f = 0 ∧
      Integrable (fun x => (f x * Real.log (f x)) ^ 2) volume ∧ centered f := by
  have hd : 0 < t * e := mul_pos ht he
  have hp0 : 0 < 2 / (2 - e) := div_pos zero_lt_two (by linarith)
  obtain ⟨hm, hn, hw, hb⟩ := raw_bounds he he1 hd rfl hu.1.1 hu.1.2.1 hu.1.2.2.1 y
  let f0 := raw (2 / (2 - e)) u y
  let g := unit f0
  have ha : 0 < (Real.sqrt (area f0))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hb)
  have gm : AEMeasurable g volume := by
    unfold g; rw [unit_eq]; exact dil_meas hm zero_lt_one _
  have gn : ∀ x, 0 ≤ g x := by
    unfold g; rw [unit_eq]; exact dil_nn hn ha _
  have gw : powers e (t * e) g := by
    unfold g; rw [unit_eq]; exact powers_dil hw hn zero_lt_one ha
  obtain ⟨g2, gi⟩ := powers_regular gw he hd gm gn
  obtain ⟨hA, hE⟩ := normed_area_ent g2 gi (unit_area hb)
  have hL : 0 < dscale g := Real.exp_pos _
  have hL' : 0 < dscale g ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hL _
  have dn : ∀ x, 0 ≤ normed g x := dil_nn gn hL' (dscale g)
  have dw : powers e (t * e) (normed g) := powers_dil gw gn hL hL'
  obtain ⟨h2, hi⟩ := powers_regular dw he hd (dil_meas gm hL _) dn
  have hcent : centered (normed g) := by
    have h0 : centered f0 := raw_centered hp0 hu.2.1 hc
    have h1 : centered g := by
      unfold g; rw [unit_eq]; exact centered_dil h0 ha zero_lt_one
    exact centered_dil h1 hL' hL
  exact ⟨h2, dn, dw, hA, hE, hi, hcent⟩

theorem density_basic {e t : ℝ} (he : 0 < e) (he1 : e < 1) (ht : 0 < t)
    {u : X → ℝ} {y : X} (hu : tuple e t u) (hc : centered (fun x => u (y + x))) :
    let f := density (2 / (2 - e)) u y
    AEMeasurable f volume ∧ (∀ᵐ x ∂volume, 0 ≤ f x) ∧ area f = 1 ∧ Ent f = 0 ∧
      Integrable (fun x => (f x * Real.log (f x)) ^ 2) volume ∧ centered f := by
  obtain ⟨h2, hn, _, hA, hE, hi, hcent⟩ := density_full he he1 ht hu hc
  exact ⟨h2.aemeasurable, .of_forall hn, hA, hE, hi, hcent⟩

private theorem exponent_a {e t : ℝ} (he : 0 < e) (he1 : e < 1) (ht : 0 < t) :
    TfcTf000.AlphaZero.massExponent (params e t) = ea e t := by
  have hd : 0 < 2 - e := by linarith
  have hdn : 2 / (2 - e) * (2 + t * e) - 2 ≠ 0 :=
    (sub_pos.mpr (params_ok he he1 ht).q_gt_two).ne'
  simp only [TfcTf000.AlphaZero.massExponent, ea, Nat.cast_ofNat]
  rw [div_eq_iff (mul_ne_zero (by norm_num) hdn)]
  field_simp
  ring

private theorem exponent_b {e t : ℝ} (he : 0 < e) (he1 : e < 1) (ht : 0 < t) :
    TfcTf000.AlphaZero.localExponent (params e t) = eb e t := by
  have hd : 0 < 2 - e := by linarith
  have hdn : 2 / (2 - e) * (2 + t * e) - 2 ≠ 0 :=
    (sub_pos.mpr (params_ok he he1 ht).q_gt_two).ne'
  simp only [TfcTf000.AlphaZero.localExponent, eb, Nat.cast_ofNat]
  rw [div_eq_iff (mul_ne_zero (by norm_num) hdn)]
  field_simp
  ring

private theorem interact_abs (e t : ℝ) (u : X → ℝ) :
    interact (e ^ 2) (TfcTf000.absPow (params e t).p u) =
      TfcTf000.interaction (params e t) u := by
  rw [interact_eq_intK]
  exact Tf051Proof.intK_abs (e ^ 2) (2 / (2 - e)) (2 + t * e) u

private theorem pow_moments {e t : ℝ} (he1 : e < 1) (u : X → ℝ) :
    (∫ x, |TfcTf000.absPow (params e t).p u x| ^ (2 - e)) = TfcTf000.massL2 u ∧
      (∫ x, |TfcTf000.absPow (params e t).p u x| ^ (2 + t * e)) =
        TfcTf000.localLq (params e t).q u := by
  have hp : 2 / (2 - e) * (2 - e) = 2 := div_mul_cancel₀ _ (by linarith)
  simp only [TfcTf000.absPow, TfcTf000.localLq, TfcTf000.massL2, TfcTf000.lebesgue,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _), hp,
    Real.rpow_two]
  simp

private theorem quotient_abs {e t : ℝ} (he : 0 < e) (he1 : e < 1) (ht : 0 < t) (u : X → ℝ) :
    quotient e t (TfcTf000.absPow (params e t).p u) =
      TfcTf000.AlphaZero.quotient (params e t) u := by
  obtain ⟨ha, hb⟩ := pow_moments (t := t) he1 u
  unfold quotient TfcTf000.AlphaZero.quotient
  rw [interact_abs, ha, hb, TfcTf000.AlphaZero.momentProduct,
    exponent_a he he1 ht, exponent_b he he1 ht]

private theorem density_witness {e t : ℝ} (he : 0 < e) (he1 : e < 1) (ht : 0 < t)
    {u : X → ℝ} (hu : tuple e t u) (y : X) :
    ∃ v : X → ℝ, TfcTf000.AdmissibleFunction (params e t) v ∧ TfcTf000.NonzeroAE v ∧
      density (2 / (2 - e)) u y = TfcTf000.absPow (params e t).p v ∧
      TfcTf000.AlphaZero.quotient (params e t) v =
        TfcTf000.AlphaZero.quotient (params e t) (fun x : X => u (y + x)) := by
  let w : X → ℝ := fun x => u (y + x)
  let p : ℝ := (params e t).p
  let r0 : ℝ := Real.sqrt (area (raw p u y))
  let g : X → ℝ := unit (raw p u y)
  let L : ℝ := dscale g
  let b : ℝ := L ^ ((3 : ℝ) / 2) / r0
  let c : ℝ := b ^ p⁻¹
  have hw : TfcTf000.IsGroundState (params e t) w := ground_shift he he1 ht hu y
  have ha := hw.isSolution.1
  have hn := hw.isSolution.2.2.1
  have hp : 0 < p := hw.isAdmissible.p_pos
  have hb_area : 0 < area (raw p u y) :=
    (raw_bounds he he1 (mul_pos ht he) rfl hu.1.1 hu.1.2.1 hu.1.2.2.1 y).2.2.2
  have hr0 : 0 < r0 := Real.sqrt_pos_of_pos hb_area
  have hL : 0 < L := Real.exp_pos _
  have hb : 0 < b := div_pos (Real.rpow_pos_of_pos hL _) hr0
  have hc : 0 < c := Real.rpow_pos_of_pos hb _
  refine ⟨TfcTf000.P2Mass.amplitude c (TfcTf000.dilate L⁻¹ w),
    TfcTf000.P2Mass.amplitude_admissible (ha.dilate (inv_pos.mpr hL)) _,
    TfcTf000.P2Mass.amplitude_nonzero (hn.dilate (inv_pos.mpr hL)) hc.ne', ?_,
    TfcTf000.AlphaZero.quotient_amplitude_dilate hw.isAdmissible ha hn hc (inv_pos.mpr hL)⟩
  funext x
  change L ^ ((3 : ℝ) / 2) * (TfcTf000.absPow p w (L • x) / r0) =
    TfcTf000.absPow p (TfcTf000.P2Mass.amplitude c (TfcTf000.dilate L⁻¹ w)) x
  rw [TfcTf000.P2Mass.absPow_amplitude _ _ hc.le,
    show c ^ p = b from Real.rpow_inv_rpow hb.le hp.ne']
  unfold b TfcTf000.absPow TfcTf000.dilate
  rw [inv_inv]
  ring

private theorem density_pair {e t : ℝ} (he : 0 < e) (he1 : e < 1) (ht : 0 < t)
    {u : X → ℝ} (hu : tuple e t u) (y : X) :
    let f := density (2 / (2 - e)) u y
    Integrable (TfcTf000.AlphaZero.pairIntegrand (TfcTf000.rieszKernel 3 (e ^ 2)) f f)
      (Dot042.pairs 3) ∧
      interact (e ^ 2) f = TfcTf000.CriticalProfile.rieszDensityEnergy 3 (e ^ 2) f := by
  obtain ⟨v, hv, _, hf, _⟩ := density_witness he he1 ht hu y
  have hp := params_ok he he1 ht
  dsimp only
  rw [hf]
  constructor
  · exact (hv.coulomb_integrable hp).congr (.of_forall fun z => by
      simp only [TfcTf000.AlphaZero.pairIntegrand, mul_assoc])
  · exact (interact_abs e t v).trans (TfcTf000.AlphaZero.interaction_eq_pairEnergy hp hv)

private theorem interact_B_eq_pairEnergy {α : ℝ} (hα : 0 < α) (hα3 : α < 3) :
    interact α B =
      TfcTf000.AlphaZero.pairEnergy (TfcTf000.rieszKernel 3 α)
        (TfcTf000.AlphaZero.ballTrial 3) (TfcTf000.AlphaZero.ballTrial 3) := by
  let P : TfcTf000.Parameters := ⟨3, α, 2, 2 * 3⟩
  have hP : P.IsAdmissible := by
    simp only [P, TfcTf000.Parameters.IsAdmissible, Nat.cast_ofNat]
    refine ⟨by decide, hα, hα3, ?_, ?_⟩
    · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 3)]
      linarith
    · rw [div_lt_iff₀ (by linarith)]
      linarith
  have had := TfcTf000.AlphaZero.ballTrial_admissible P
  have hab : TfcTf000.absPow (2 : ℝ) (TfcTf000.AlphaZero.ballTrial 3) =
      TfcTf000.AlphaZero.ballTrial 3 :=
    TfcTf000.AlphaZero.ballTrial_absPow (by norm_num : (0 : ℝ) < 2)
  rw [B_eq_ballTrial, ← hab, interact_eq_intK]
  exact (Tf051Proof.intK_abs α 2 3 (TfcTf000.AlphaZero.ballTrial 3)).trans
    (by simpa only [P, hab] using TfcTf000.AlphaZero.interaction_eq_pairEnergy hP had)

private theorem interact_B_le_quotient {e t : ℝ} (he : 0 < e) (he1 : e < 1) (ht : 0 < t)
    {u : X → ℝ} (hu : tuple e t u) (y : X) :
    interact (e ^ 2) B ≤ quotient e t (density (2 / (2 - e)) u y) := by
  obtain ⟨v, _, _, hf, hq⟩ := density_witness he he1 ht hu y
  have hQ : quotient e t (density (2 / (2 - e)) u y) =
      TfcTf000.AlphaZero.quotient (params e t) (fun x : X => u (y + x)) := by
    rw [hf, quotient_abs he he1 ht, hq]
  rw [hQ]
  have hw := ground_shift he he1 ht hu y
  have hbd := TfcTf000.AlphaZero.ground_quotient_bound_nonzero hw
    (TfcTf000.AlphaZero.ballTrial_admissible (params e t))
    (TfcTf000.AlphaZero.ballTrial_nonzero (by decide : 1 ≤ 3))
  have hm : TfcTf000.AlphaZero.momentProduct (params e t) (TfcTf000.AlphaZero.ballTrial 3) = 1 := by
    unfold TfcTf000.AlphaZero.momentProduct
    rw [TfcTf000.AlphaZero.ballTrial_massL2 (by decide : 1 ≤ 3),
      TfcTf000.AlphaZero.ballTrial_localLq (by decide : 1 ≤ 3) (params_ok he he1 ht).q_pos,
      Real.one_rpow, Real.one_rpow, one_mul]
  have hint : TfcTf000.interaction (params e t) (TfcTf000.AlphaZero.ballTrial 3) =
      interact (e ^ 2) B := by
    rw [B_eq_ballTrial, ← interact_abs e t (TfcTf000.AlphaZero.ballTrial 3),
      TfcTf000.AlphaZero.ballTrial_absPow (params_ok he he1 ht).p_pos]
  rw [hm, mul_one, hint] at hbd
  exact hbd

private theorem tendsto_log_div_of_slope {g : ℝ → ℝ} {L : ℝ}
    (hg : Tendsto (fun α : ℝ => (g α - 1) / α) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    (∀ᶠ α in 𝓝[>] (0 : ℝ), 0 < g α) ∧
      Tendsto (fun α : ℝ => Real.log (g α) / α) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  have hid : Tendsto (fun α : ℝ => α) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hg1 : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    have hmul := (hid.mul hg).add_const (1 : ℝ)
    rw [zero_mul, zero_add] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α hα
    have hα' : (0 : ℝ) < α := hα
    rw [mul_div_cancel₀ _ hα'.ne', sub_add_cancel]
  have hpos : ∀ᶠ α in 𝓝[>] (0 : ℝ), 0 < g α := hg1.eventually (Ioi_mem_nhds zero_lt_one)
  let D : ℝ → ℝ := Function.update (fun x => (Real.log x - Real.log 1) / (x - 1)) 1 (1 : ℝ)⁻¹
  have hD : ContinuousAt D 1 := (Real.hasDerivAt_log one_ne_zero).continuousAt_div
  have hD1 : D 1 = 1 := by simp [D]
  have hlim : Tendsto (fun α : ℝ => D (g α) * ((g α - 1) / α)) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    simpa only [hD1, one_mul, Function.comp_def] using (hD.tendsto.comp hg1).mul hg
  refine ⟨hpos, hlim.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with α _
  have he : D (g α) * (g α - 1) = Real.log (g α) := by
    by_cases h : g α = 1
    · simp [h]
    · simp only [D, Function.update_of_ne h, Real.log_one, sub_zero]
      exact div_mul_cancel₀ _ (sub_ne_zero.mpr h)
  rw [← mul_div_assoc, he]

private theorem delta_upper_asymptotic :
    ∃ e₁ D₀ : ℝ, 0 < e₁ ∧ e₁ ≤ 1 ∧ 0 < D₀ ∧
      ∀ e : ℝ, 0 < e → e < e₁ →
        0 < CH (e ^ 2) ∧ 0 < interact (e ^ 2) B ∧
          Real.log (CH (e ^ 2)) - Real.log (interact (e ^ 2) B) ≤ D₀ * e ^ 2 := by
  have hsmall3 : ∀ᶠ α in 𝓝[>] (0 : ℝ), α < (3 : ℝ) :=
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 3)).filter_mono nhdsWithin_le_nhds
  have hCH_slope : Tendsto (fun α : ℝ => (CH α - 1) / α) (𝓝[>] (0 : ℝ))
      (𝓝 (Dot042.threshold 3)) := by
    have hu := (Dot042.sharp_deriv (by decide : 1 ≤ 3)).tendsto_slope_zero.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 from nhdsGT_le_nhdsNE _)
    have hz : Dot042.sharpExt 3 0 = 1 := by
      simp [Dot042.sharpExt, Dot042.factor_zero (by decide : 1 ≤ 3)]
    simp only [zero_add, hz, smul_eq_mul] at hu
    refine hu.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hsmall3] with α hα hα3
    rw [CH_eq_sharpExt hα hα3, div_eq_inv_mul]
  have hB_slope : Tendsto (fun α : ℝ => (interact α B - 1) / α) (𝓝[>] (0 : ℝ))
      (𝓝 (TfcTf000.AlphaZero.criticalForm (TfcTf000.AlphaZero.ballTrial 3))) := by
    refine (TfcTf000.AlphaZero.ballTrial_pairEnergy_first_order_tendsto
      (by decide : 1 ≤ 3)).congr' ?_
    filter_upwards [self_mem_nhdsWithin, hsmall3] with α hα hα3
    rw [interact_B_eq_pairEnergy hα hα3]
  obtain ⟨hCH_pos, hCH_log⟩ := tendsto_log_div_of_slope hCH_slope
  obtain ⟨hB_pos, hB_log⟩ := tendsto_log_div_of_slope hB_slope
  let L : ℝ := Dot042.threshold 3 -
    TfcTf000.AlphaZero.criticalForm (TfcTf000.AlphaZero.ballTrial 3)
  let D₀ : ℝ := |L| + 1
  have hD₀ : 0 < D₀ := by positivity
  have hLD : L < D₀ := by
    dsimp only [D₀]
    linarith [le_abs_self L]
  have hdiff : Tendsto (fun α : ℝ => (Real.log (CH α) - Real.log (interact α B)) / α)
      (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    simpa only [sub_div] using hCH_log.sub hB_log
  have hev : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      0 < CH α ∧ 0 < interact α B ∧ (Real.log (CH α) - Real.log (interact α B)) / α < D₀ := by
    filter_upwards [hCH_pos, hB_pos, hdiff.eventually_lt_const hLD] with α h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hev' : {α : ℝ | 0 < CH α ∧ 0 < interact α B ∧
      (Real.log (CH α) - Real.log (interact α B)) / α < D₀} ∈ 𝓝[>] (0 : ℝ) := hev
  rw [Metric.mem_nhdsWithin_iff] at hev'
  obtain ⟨δ, hδ, hmem⟩ := hev'
  refine ⟨min 1 δ, D₀, lt_min zero_lt_one hδ, min_le_left _ _, hD₀, ?_⟩
  intro e he he1
  have he_lt1 : e < 1 := lt_of_lt_of_le he1 (min_le_left _ _)
  have he_ltδ : e < δ := lt_of_lt_of_le he1 (min_le_right _ _)
  have hsq_pos : 0 < e ^ 2 := pow_pos he 2
  have hball : e ^ 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hsq_pos]
    nlinarith
  obtain ⟨h1, h2, h3⟩ := hmem ⟨hball, hsq_pos⟩
  exact ⟨h1, h2, (div_le_iff₀ hsq_pos).mp h3.le⟩

private theorem scalar_convex_lower {t : ℝ} (ht : 0 < t) (z : ℝ) :
    ((1 + t) * t ^ (2 / (1 + t)) / 2) * z ^ 2 ≤
      t * Real.exp (-z) + Real.exp (t * z) - (1 + t) := by
  let cτ : ℝ := (1 + t) * t ^ (2 / (1 + t)) / 2
  let G : ℝ → ℝ := fun x => t * Real.exp (-x) + Real.exp (t * x) - (1 + t) - cτ * x ^ 2
  let G' : ℝ → ℝ := fun x => -t * Real.exp (-x) + t * Real.exp (t * x) - 2 * cτ * x
  let G'' : ℝ → ℝ := fun x => t * Real.exp (-x) + t ^ 2 * Real.exp (t * x) - 2 * cτ
  have hG : ∀ x, HasDerivAt G (G' x) x := by
    intro x
    have hneg : HasDerivAt (fun y : ℝ => -y) (-1) x := by
      simpa only [neg_mul, one_mul] using (hasDerivAt_id' x).const_mul (-1)
    have h1 : HasDerivAt (fun y : ℝ => t * Real.exp (-y)) (-t * Real.exp (-x)) x := by
      convert (hneg.exp.const_mul t) using 1
      ring
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (t * y)) (t * Real.exp (t * x)) x := by
      convert (((hasDerivAt_id' x).const_mul t).exp) using 1
      ring
    have h3 : HasDerivAt (fun y : ℝ => cτ * y ^ 2) (2 * cτ * x) x := by
      convert ((hasDerivAt_pow 2 x).const_mul cτ) using 1
      ring
    convert ((h1.add h2).sub_const (1 + t)).sub h3 using 1
  have hG' : ∀ x, HasDerivAt G' (G'' x) x := by
    intro x
    have hneg : HasDerivAt (fun y : ℝ => -y) (-1) x := by
      simpa only [neg_mul, one_mul] using (hasDerivAt_id' x).const_mul (-1)
    have h1 : HasDerivAt (fun y : ℝ => -t * Real.exp (-y)) (t * Real.exp (-x)) x := by
      convert (hneg.exp.const_mul (-t)) using 1
      ring
    have h2 : HasDerivAt (fun y : ℝ => t * Real.exp (t * y)) (t ^ 2 * Real.exp (t * x)) x := by
      convert (((hasDerivAt_id' x).const_mul t).exp.const_mul t) using 1
      ring
    have h3 : HasDerivAt (fun y : ℝ => 2 * cτ * y) (2 * cτ) x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul (2 * cτ)
    exact (h1.add h2).sub h3
  have hG'' : ∀ x, 0 ≤ G'' x := by
    intro x
    have h1t : 0 < 1 + t := by linarith
    let w₁ : ℝ := t / (1 + t)
    let w₂ : ℝ := 1 / (1 + t)
    have hw₁ : 0 ≤ w₁ := by positivity
    have hw₂ : 0 ≤ w₂ := by positivity
    have hw12 : w₁ + w₂ = 1 := by
      dsimp only [w₁, w₂]
      field_simp [h1t.ne']
      ring
    let A₁ : ℝ := (1 + t) * Real.exp (-x)
    let A₂ : ℝ := (1 + t) * t ^ 2 * Real.exp (t * x)
    have hA₁ : 0 ≤ A₁ := by positivity
    have hA₂ : 0 ≤ A₂ := by positivity
    have ham := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ hA₁ hA₂ hw12
    have hrhs : w₁ * A₁ + w₂ * A₂ = t * Real.exp (-x) + t ^ 2 * Real.exp (t * x) := by
      dsimp only [w₁, w₂, A₁, A₂]
      field_simp [h1t.ne']
    have hlhs : A₁ ^ w₁ * A₂ ^ w₂ = 2 * cτ := by
      dsimp only [A₁, A₂, cτ]
      rw [Real.mul_rpow h1t.le (Real.exp_pos _).le,
        Real.mul_rpow (by positivity) (Real.exp_pos _).le,
        Real.mul_rpow h1t.le (sq_nonneg t),
        ← Real.exp_mul, ← Real.exp_mul,
        ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]
      have hexp : Real.exp (-x * w₁) * Real.exp (t * x * w₂) = 1 := by
        rw [← Real.exp_add]
        have hzero : -x * w₁ + t * x * w₂ = 0 := by
          dsimp only [w₁, w₂]
          field_simp [h1t.ne']
          ring
        rw [hzero, Real.exp_zero]
      have h1tp : (1 + t) ^ w₁ * (1 + t) ^ w₂ = 1 + t := by
        rw [← Real.rpow_add h1t, hw12, Real.rpow_one]
      have htw : (↑(2 : ℕ) : ℝ) * w₂ = 2 / (1 + t) := by
        dsimp only [w₂]
        norm_num
        ring
      calc
        (1 + t) ^ w₁ * Real.exp (-x * w₁) *
            ((1 + t) ^ w₂ * t ^ ((↑(2 : ℕ) : ℝ) * w₂) * Real.exp (t * x * w₂))
          = ((1 + t) ^ w₁ * (1 + t) ^ w₂) * t ^ ((↑(2 : ℕ) : ℝ) * w₂) *
              (Real.exp (-x * w₁) * Real.exp (t * x * w₂)) := by ring
        _ = (1 + t) * t ^ (2 / (1 + t)) * 1 := by rw [h1tp, htw, hexp]
        _ = 2 * ((1 + t) * t ^ (2 / (1 + t)) / 2) := by ring
    rw [hlhs, hrhs] at ham
    dsimp only [G'']
    linarith
  have hmono : Monotone G' := monotone_of_deriv_nonneg (fun x => (hG' x).differentiableAt)
    (fun x => by rw [(hG' x).deriv]; exact hG'' x)
  have hG'0 : G' 0 = 0 := by
    dsimp only [G']
    simp
  have hG0 : G 0 = 0 := by
    dsimp only [G]
    simp
    ring
  have hGz : 0 ≤ G z := by
    rcases lt_trichotomy z 0 with hz | rfl | hz
    · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope G G' hz
        (fun x _ => (hG x).continuousAt.continuousWithinAt) (fun x _ => hG x)
      have hc0 : G' c ≤ 0 := (hmono hc.2.le).trans_eq hG'0
      rw [hG0, zero_sub, zero_sub] at hsl
      have hneg : 0 < -z := by linarith
      have hle : -G z ≤ 0 := (div_nonpos_iff.mp (hsl ▸ hc0)).resolve_left
        (fun h => not_le_of_gt hneg h.2) |>.1
      linarith
    · exact hG0.ge
    · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope G G' hz
        (fun x _ => (hG x).continuousAt.continuousWithinAt) (fun x _ => hG x)
      have hc0 : 0 ≤ G' c := hG'0.symm.trans_le (hmono hc.1.le)
      rw [hG0, sub_zero, sub_zero] at hsl
      exact (div_nonneg_iff.mp (hsl ▸ hc0)).resolve_right
        (fun h => not_le_of_gt hz h.2) |>.1
  dsimp only [G, cτ] at hGz
  linarith

private theorem exp_sub_one_le_mul_exp (u : ℝ) : Real.exp u - 1 ≤ u * Real.exp u := by
  have h := Real.add_one_le_exp (-u)
  have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos u).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  linarith

private theorem sq_mul_exp_s_log {x s : ℝ} (hx : 0 ≤ x) (hs : 0 < 2 + s) :
    x ^ 2 * Real.exp (s * Real.log x) = |x| ^ (2 + s) := by
  rw [abs_of_nonneg hx]
  rcases hx.eq_or_lt with rfl | hpos
  · rw [zero_pow (by decide : 2 ≠ 0), zero_mul, Real.zero_rpow hs.ne']
  · rw [mul_comm s (Real.log x), ← Real.rpow_def_of_pos hpos s, ← Real.rpow_two x,
      ← Real.rpow_add hpos]

private theorem hls_holder_bound {e t : ℝ} (he : 0 < e) (he1 : e < 1) (ht : 0 < t)
    {f : X → ℝ} (hf2 : MemLp f 2 volume) (hfn : ∀ x, 0 ≤ f x) (hfp : powers e (t * e) f)
    (harea : area f = 1) (hEnt : Ent f = 0)
    (hM_int : Integrable (fun x => (f x * Real.log (f x)) ^ 2) volume)
    (hpair_int : Integrable
      (TfcTf000.AlphaZero.pairIntegrand (TfcTf000.rieszKernel 3 (e ^ 2)) f f) (Dot042.pairs 3))
    (hpair_eq : interact (e ^ 2) f = TfcTf000.CriticalProfile.rieszDensityEnergy 3 (e ^ 2) f)
    (hball_le : interact (e ^ 2) B ≤ quotient e t f)
    (hCH_pos : 0 < CH (e ^ 2)) (hB_pos : 0 < interact (e ^ 2) B) :
    let Δ := Real.log (CH (e ^ 2)) - Real.log (interact (e ^ 2) B)
    let cτ := (1 + t) * t ^ (2 / (1 + t)) / 2
    let φ := fun s : ℝ => Real.log (∫ x : X, (f x) ^ 2 * Real.exp (s * Real.log (f x)))
    0 ≤ φ (-e) ∧ 0 ≤ φ (t * e) ∧ eb e t * (t * φ (-e) + φ (t * e)) ≤ Δ ∧
      cτ * e ^ 2 * M f ≤ t * (Real.exp (φ (-e)) - 1) + (Real.exp (φ (t * e)) - 1) := by
  have h1t : 0 < 1 + t := by linarith
  have hsq_pos : 0 < e ^ 2 := pow_pos he 2
  have hsq_lt1 : e ^ 2 < 1 := by nlinarith
  let Δ : ℝ := Real.log (CH (e ^ 2)) - Real.log (interact (e ^ 2) B)
  let cτ : ℝ := (1 + t) * t ^ (2 / (1 + t)) / 2
  let φ : ℝ → ℝ := fun s => Real.log (∫ x : X, (f x) ^ 2 * Real.exp (s * Real.log (f x)))
  let I₁ : ℝ := ∫ x : X, |f x| ^ (2 - e)
  let I₂ : ℝ := ∫ x : X, |f x| ^ (2 + t * e)
  have hf_exp_neg : (fun x : X => (f x) ^ 2 * Real.exp ((-e) * Real.log (f x))) =
      fun x : X => |f x| ^ (2 - e) := by
    funext x
    have h := sq_mul_exp_s_log (hfn x) (show 0 < 2 + (-e) by linarith)
    simpa only [show 2 + (-e) = 2 - e by ring] using h
  have hf_exp_pos : (fun x : X => (f x) ^ 2 * Real.exp ((t * e) * Real.log (f x))) =
      fun x : X => |f x| ^ (2 + t * e) := by
    funext x
    exact sq_mul_exp_s_log (hfn x) (by positivity)
  have hI₁_int : Integrable (fun x : X => |f x| ^ (2 - e)) volume := by
    refine hfp.1.congr (.of_forall fun x => ?_)
    dsimp only
    rw [abs_of_nonneg (hfn x)]
  have hI₂_int : Integrable (fun x : X => |f x| ^ (2 + t * e)) volume := by
    refine hfp.2.congr (.of_forall fun x => ?_)
    dsimp only
    rw [abs_of_nonneg (hfn x)]
  have hφ_neg_eq : φ (-e) = Real.log I₁ := by
    dsimp only [φ, I₁]
    rw [hf_exp_neg]
  have hφ_pos_eq : φ (t * e) = Real.log I₂ := by
    dsimp only [φ, I₂]
    rw [hf_exp_pos]
  have hEnt_int : Integrable (fun x : X => (f x) ^ 2 * Real.log (f x)) volume := by
    have hmf : MemLp (fun x => f x * Real.log (f x)) 2 volume :=
      (memLp_two_iff_integrable_sq
        (hf2.aemeasurable.mul hf2.aemeasurable.log).aestronglyMeasurable).mpr hM_int
    refine (hf2.integrable_mul hmf).congr (.of_forall fun x => ?_)
    simp only [Pi.mul_apply]
    ring
  have h_one_le_int : ∀ s : ℝ,
      Integrable (fun x : X => (f x) ^ 2 * Real.exp (s * Real.log (f x))) volume →
      1 ≤ ∫ x : X, (f x) ^ 2 * Real.exp (s * Real.log (f x)) := by
    intro s hs_int
    have hsum_int : Integrable (fun x : X => (f x) ^ 2 + s * ((f x) ^ 2 * Real.log (f x)))
        volume := hf2.integrable_sq.add (hEnt_int.const_mul s)
    have hmono := integral_mono hsum_int hs_int (fun x => by
      have hexp := Real.add_one_le_exp (s * Real.log (f x))
      have hmul := mul_le_mul_of_nonneg_left hexp (sq_nonneg (f x))
      linarith)
    rw [integral_add hf2.integrable_sq (hEnt_int.const_mul s), integral_const_mul] at hmono
    change area f + s * Ent f ≤ _ at hmono
    rw [harea, hEnt, mul_zero, add_zero] at hmono
    exact hmono
  have hI₁_exp_int : Integrable (fun x : X => (f x) ^ 2 * Real.exp ((-e) * Real.log (f x)))
      volume := hf_exp_neg ▸ hI₁_int
  have hI₂_exp_int : Integrable (fun x : X => (f x) ^ 2 * Real.exp ((t * e) * Real.log (f x)))
      volume := hf_exp_pos ▸ hI₂_int
  have hI₁_ge1 : 1 ≤ I₁ := by
    dsimp only [I₁]
    rw [← hf_exp_neg]
    exact h_one_le_int (-e) hI₁_exp_int
  have hI₂_ge1 : 1 ≤ I₂ := by
    dsimp only [I₂]
    rw [← hf_exp_pos]
    exact h_one_le_int (t * e) hI₂_exp_int
  have hI₁_pos : 0 < I₁ := lt_of_lt_of_le zero_lt_one hI₁_ge1
  have hI₂_pos : 0 < I₂ := lt_of_lt_of_le zero_lt_one hI₂_ge1
  have hφ_neg_nn : 0 ≤ φ (-e) := by
    rw [hφ_neg_eq]
    exact Real.log_nonneg hI₁_ge1
  have hφ_pos_nn : 0 ≤ φ (t * e) := by
    rw [hφ_pos_eq]
    exact Real.log_nonneg hI₂_ge1
  let r : ℝ := Dot042.index 3 (e ^ 2)
  let lam : ℝ := 2 * e / (3 + e ^ 2)
  have hlam_pos : 0 < lam := by positivity
  have hlam_lt1 : lam < 1 := by
    dsimp only [lam]
    rw [div_lt_one (by positivity)]
    nlinarith
  have h1lam_pos : 0 < 1 - lam := sub_pos.mpr hlam_lt1
  have hr_eq : (2 - e) * lam + 2 * (1 - lam) = r := by
    dsimp only [r, Dot042.index, lam]
    norm_num
    field_simp [show (3 : ℝ) + e ^ 2 ≠ 0 by positivity]
    ring
  have hr_pos : 0 < r := by
    dsimp only [r, Dot042.index]
    positivity
  have hholder_pt : ∀ x : X,
      |f x| ^ r / I₁ ^ lam ≤ lam / I₁ * |f x| ^ (2 - e) + (1 - lam) * |f x| ^ 2 := by
    intro x
    have hgm := Real.geom_mean_le_arith_mean2_weighted hlam_pos.le h1lam_pos.le
      (div_nonneg (Real.rpow_nonneg (abs_nonneg (f x)) (2 - e)) hI₁_pos.le)
      (sq_nonneg |f x|) (by ring : lam + (1 - lam) = 1)
    rw [Real.div_rpow (Real.rpow_nonneg (abs_nonneg (f x)) (2 - e)) hI₁_pos.le,
      ← Real.rpow_mul (abs_nonneg (f x)), ← Real.rpow_two |f x|,
      ← Real.rpow_mul (abs_nonneg (f x)), div_mul_eq_mul_div,
      ← Real.rpow_add' (abs_nonneg (f x)) (hr_eq.symm ▸ hr_pos.ne'), hr_eq, Real.rpow_two] at hgm
    have hrhs_eq : lam * (|f x| ^ (2 - e) / I₁) + (1 - lam) * |f x| ^ 2 =
        lam / I₁ * |f x| ^ (2 - e) + (1 - lam) * |f x| ^ 2 := by ring
    rwa [hrhs_eq] at hgm
  have hsq_abs_int : Integrable (fun x : X => |f x| ^ 2) volume := by
    refine hf2.integrable_sq.congr (.of_forall fun x => ?_)
    dsimp only
    rw [sq_abs]
  have hmaj_int : Integrable (fun x : X => lam / I₁ * |f x| ^ (2 - e) + (1 - lam) * |f x| ^ 2)
      volume :=
    (hI₁_int.const_mul (lam / I₁)).add (hsq_abs_int.const_mul (1 - lam))
  have hdiv_int : Integrable (fun x : X => |f x| ^ r / I₁ ^ lam) volume := by
    refine hmaj_int.mono'
      (((hf2.aemeasurable.abs.pow_const r).div_const (I₁ ^ lam)).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_pos_of_pos hI₁_pos _).le)]
    exact hholder_pt x
  have hr_int : Integrable (fun x : X => |f x| ^ r) volume := by
    have hmul := hdiv_int.const_mul (I₁ ^ lam)
    refine hmul.congr (.of_forall fun x => ?_)
    exact mul_div_cancel₀ _ (Real.rpow_pos_of_pos hI₁_pos _).ne'
  have hr_pos_int : 0 < ∫ x : X, |f x| ^ r := by
    refine lt_of_le_of_ne (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) ?_
    intro h0
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
      hr_int).mp h0.symm
    have hsq0 : (fun x : X => (f x) ^ 2) =ᵐ[volume] 0 := by
      filter_upwards [hae] with x hx
      have hfx : |f x| = 0 := (Real.rpow_eq_zero (abs_nonneg (f x)) hr_pos.ne').mp hx
      simp [abs_eq_zero.mp hfx]
    exact zero_ne_one ((integral_eq_zero_of_ae hsq0).symm.trans harea)
  have hr_le : (∫ x : X, |f x| ^ r) ≤ I₁ ^ lam := by
    have hint := integral_mono hdiv_int hmaj_int hholder_pt
    rw [integral_div, integral_add (hI₁_int.const_mul _) (hsq_abs_int.const_mul _),
      integral_const_mul, integral_const_mul] at hint
    have hsq_val : (∫ x : X, |f x| ^ 2) = 1 := by
      have hcongr : (∫ x : X, |f x| ^ 2) = area f := by
        unfold area
        exact integral_congr_ae (.of_forall fun x => sq_abs (f x))
      rw [hcongr, harea]
    rw [hsq_val, mul_one] at hint
    change (∫ x : X, |f x| ^ r) / I₁ ^ lam ≤ lam / I₁ * I₁ + (1 - lam) at hint
    rw [div_mul_cancel₀ _ hI₁_pos.ne', add_sub_cancel] at hint
    exact (div_le_one (Real.rpow_pos_of_pos hI₁_pos _)).mp hint
  have hsharp := Dot042.sharp_bound (by decide : 1 ≤ 3) hsq_pos
    (lt_min (by linarith) (by norm_num; linarith)) hf2.aemeasurable (.of_forall hfn) hpair_int hr_int
    hr_pos_int
  rw [← hpair_eq, ← CH_eq_sharp hsq_pos (by linarith : e ^ 2 < 3), Nat.cast_ofNat] at hsharp
  have hpow_exp : lam * (1 + e ^ 2 / (3 : ℝ)) = 2 * e / 3 := by
    dsimp only [lam]
    field_simp [show (3 : ℝ) + e ^ 2 ≠ 0 by positivity]
  have hinter_le : interact (e ^ 2) f ≤ CH (e ^ 2) * I₁ ^ (2 * e / 3) := by
    have hrpow : (∫ x : X, |f x| ^ r) ^ (1 + e ^ 2 / (3 : ℝ)) ≤ I₁ ^ (2 * e / 3) := by
      calc
        (∫ x : X, |f x| ^ r) ^ (1 + e ^ 2 / (3 : ℝ))
          ≤ (I₁ ^ lam) ^ (1 + e ^ 2 / (3 : ℝ)) :=
            Real.rpow_le_rpow hr_pos_int.le hr_le (by positivity)
        _ = I₁ ^ (lam * (1 + e ^ 2 / (3 : ℝ))) := (Real.rpow_mul hI₁_pos.le _ _).symm
        _ = I₁ ^ (2 * e / 3) := by rw [hpow_exp]
    exact hsharp.trans (mul_le_mul_of_nonneg_left hrpow hCH_pos.le)
  have hdenom_pos : 0 < I₁ ^ ea e t * I₂ ^ eb e t :=
    mul_pos (Real.rpow_pos_of_pos hI₁_pos _) (Real.rpow_pos_of_pos hI₂_pos _)
  have hprod_le : interact (e ^ 2) B * (I₁ ^ ea e t * I₂ ^ eb e t) ≤
      CH (e ^ 2) * I₁ ^ (2 * e / 3) := by
    have h1 : interact (e ^ 2) B * (I₁ ^ ea e t * I₂ ^ eb e t) ≤ interact (e ^ 2) f :=
      (le_div_iff₀ hdenom_pos).mp hball_le
    exact h1.trans hinter_le
  have hlog_le := Real.log_le_log (mul_pos hB_pos hdenom_pos) hprod_le
  rw [Real.log_mul hB_pos.ne' hdenom_pos.ne',
    Real.log_mul (Real.rpow_pos_of_pos hI₁_pos _).ne' (Real.rpow_pos_of_pos hI₂_pos _).ne',
    Real.log_rpow hI₁_pos, Real.log_rpow hI₂_pos,
    Real.log_mul hCH_pos.ne' (Real.rpow_pos_of_pos hI₁_pos _).ne',
    Real.log_rpow hI₁_pos] at hlog_le
  have hexp_id : ea e t - 2 * e / 3 = t * eb e t := by
    unfold ea eb
    field_simp [h1t.ne']
    ring
  have hΔ_bound : eb e t * (t * φ (-e) + φ (t * e)) ≤ Δ := by
    dsimp only [Δ]
    rw [hφ_neg_eq, hφ_pos_eq]
    have hlin : (ea e t - 2 * e / 3) * Real.log I₁ + eb e t * Real.log I₂ ≤
        Real.log (CH (e ^ 2)) - Real.log (interact (e ^ 2) B) := by linarith
    rw [hexp_id] at hlin
    linarith
  have h_conv_pt : ∀ x : X,
      cτ * e ^ 2 * (f x * Real.log (f x)) ^ 2 ≤
        t * ((f x) ^ 2 * Real.exp ((-e) * Real.log (f x))) +
          (f x) ^ 2 * Real.exp ((t * e) * Real.log (f x)) - (1 + t) * (f x) ^ 2 := by
    intro x
    have hsc := scalar_convex_lower ht (e * Real.log (f x))
    have hmul := mul_le_mul_of_nonneg_left hsc (sq_nonneg (f x))
    have h1 : -(e * Real.log (f x)) = (-e) * Real.log (f x) := by ring
    have h2 : t * (e * Real.log (f x)) = (t * e) * Real.log (f x) := by ring
    rw [h1, h2] at hmul
    dsimp only [cτ]
    linarith
  have hM_int_add : Integrable (fun x : X =>
      t * ((f x) ^ 2 * Real.exp ((-e) * Real.log (f x))) +
        (f x) ^ 2 * Real.exp ((t * e) * Real.log (f x))) volume :=
    (hI₁_exp_int.const_mul t).add hI₂_exp_int
  have hM_int_rhs : Integrable (fun x : X =>
      t * ((f x) ^ 2 * Real.exp ((-e) * Real.log (f x))) +
        (f x) ^ 2 * Real.exp ((t * e) * Real.log (f x)) - (1 + t) * (f x) ^ 2) volume :=
    hM_int_add.sub (hf2.integrable_sq.const_mul (1 + t))
  have hM_conv := integral_mono (hM_int.const_mul (cτ * e ^ 2)) hM_int_rhs h_conv_pt
  rw [integral_const_mul, integral_sub hM_int_add (hf2.integrable_sq.const_mul (1 + t)),
    integral_add (hI₁_exp_int.const_mul t) hI₂_exp_int,
    integral_const_mul, integral_const_mul, hf_exp_neg, hf_exp_pos] at hM_conv
  change cτ * e ^ 2 * M f ≤ t * I₁ + I₂ - (1 + t) * area f at hM_conv
  rw [harea, mul_one, ← Real.exp_log hI₁_pos, ← Real.exp_log hI₂_pos,
    ← hφ_neg_eq, ← hφ_pos_eq] at hM_conv
  have hM_conv' : cτ * e ^ 2 * M f ≤ t * (Real.exp (φ (-e)) - 1) + (Real.exp (φ (t * e)) - 1) := by
    linarith
  exact ⟨hφ_neg_nn, hφ_pos_nn, hΔ_bound, hM_conv'⟩

theorem conjunct3 :
    ∀ a b : ℝ, 0 < a → a ≤ b → ∃ C e₀ : ℝ, 0 < C ∧ 0 < e₀ ∧ e₀ ≤ 1 ∧
      ∀ e t : ℝ, 0 < e → e < e₀ → a ≤ t → t ≤ b →
      ∀ (u : X → ℝ) (y : X), tuple e t u → centered (fun x => u (y + x)) →
      let f := density (2 / (2 - e)) u y
      let Δ := Real.log (CH (e ^ 2)) - Real.log (interact (e ^ 2) B)
      let cτ := (1 + t) * t ^ (2 / (1 + t)) / 2
      let φ := fun s : ℝ => Real.log (∫ x : X, (f x) ^ 2 * Real.exp (s * Real.log (f x)))
      area f = 1 ∧ Ent f = 0 ∧ eb e t * (t * φ (-e) + φ (t * e)) ≤ Δ ∧ M f ≤ C ∧
      M f ≤ Real.exp (C * e ^ 2) * Δ / (e ^ 2 * eb e t * cτ) := by
  intro a b ha hab
  obtain ⟨e₁, D₀, he₁, he₁_le, hD₀, hΔ⟩ := delta_upper_asymptotic
  have hb : 0 < b := lt_of_lt_of_le ha hab
  let eb_min : ℝ := 2 / (3 * (1 + b))
  have heb_min : 0 < eb_min := by positivity
  let c_min : ℝ := (1 + a) * min 1 (a ^ 2) / 2
  have hc_min : 0 < c_min := by
    have hmin : 0 < min 1 (a ^ 2) := lt_min zero_lt_one (pow_pos ha 2)
    positivity
  let C_exp : ℝ := max (D₀ / (eb_min * a)) (D₀ / eb_min)
  have hC_exp : 0 < C_exp := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let C : ℝ := max C_exp (Real.exp C_exp * D₀ / (eb_min * c_min))
  have hC : 0 < C := lt_of_lt_of_le hC_exp (le_max_left _ _)
  refine ⟨C, e₁, hC, he₁, he₁_le, ?_⟩
  intro e t he he0 hat htb u y hu hc
  have he1 : e < 1 := lt_of_lt_of_le he0 he₁_le
  have ht : 0 < t := lt_of_lt_of_le ha hat
  have h1t : 0 < 1 + t := by linarith
  have hsq_pos : 0 < e ^ 2 := pow_pos he 2
  have hsq_lt1 : e ^ 2 < 1 := by nlinarith
  obtain ⟨hCH_pos, hB_pos, hΔ_le⟩ := hΔ e he he0
  obtain ⟨hf2, hfn, hfp, harea, hEnt, hM_int, _⟩ := density_full he he1 ht hu hc
  obtain ⟨hpair_int, hpair_eq⟩ := density_pair he he1 ht hu y
  have hball_le := interact_B_le_quotient he he1 ht hu y
  obtain ⟨hφ_neg_nn, hφ_pos_nn, hΔ_bound, hM_conv⟩ :=
    hls_holder_bound he he1 ht hf2 hfn hfp harea hEnt hM_int hpair_int hpair_eq hball_le
      hCH_pos hB_pos
  dsimp only
  set f : X → ℝ := density (2 / (2 - e)) u y
  set Δ : ℝ := Real.log (CH (e ^ 2)) - Real.log (interact (e ^ 2) B)
  set cτ : ℝ := (1 + t) * t ^ (2 / (1 + t)) / 2
  set φ : ℝ → ℝ := fun s => Real.log (∫ x : X, (f x) ^ 2 * Real.exp (s * Real.log (f x)))
  have heb_ge : eb_min ≤ eb e t := by
    dsimp only [eb_min, eb]
    have hnum : (2 : ℝ) ≤ 3 - 2 * e + e ^ 2 := by nlinarith
    have hrew : 1 / (1 + t) - 2 * e / (3 * (1 + t)) + e ^ 2 / (3 * (1 + t)) =
        (3 - 2 * e + e ^ 2) / (3 * (1 + t)) := by
      field_simp [h1t.ne']
    rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have heb_pos : 0 < eb e t := lt_of_lt_of_le heb_min heb_ge
  have hcτ_ge : c_min ≤ cτ := by
    dsimp only [c_min, cτ]
    have hpow_ge : min 1 (a ^ 2) ≤ t ^ (2 / (1 + t)) := by
      have hexp_pos : 0 ≤ 2 / (1 + t) := by positivity
      have hexp_le2 : 2 / (1 + t) ≤ 2 := by
        rw [div_le_iff₀ h1t]
        linarith
      rcases le_total t 1 with ht1 | ht1
      · refine (min_le_right 1 (a ^ 2)).trans ?_
        have ha2 : a ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ ha.le hat 2
        have ht2 : t ^ 2 ≤ t ^ (2 / (1 + t)) := by
          rw [← Real.rpow_two t]
          exact Real.rpow_le_rpow_of_exponent_ge ht ht1 hexp_le2
        exact ha2.trans ht2
      · exact (min_le_left 1 (a ^ 2)).trans (Real.one_le_rpow ht1 hexp_pos)
    have hmul := mul_le_mul (show 1 + a ≤ 1 + t by linarith) hpow_ge
      (le_min zero_le_one (sq_nonneg a)) h1t.le
    linarith
  have hcτ_pos : 0 < cτ := lt_of_lt_of_le hc_min hcτ_ge
  have hΔ_nn : 0 ≤ Δ :=
    le_trans (mul_nonneg heb_pos.le (add_nonneg (mul_nonneg ht.le hφ_neg_nn) hφ_pos_nn)) hΔ_bound
  have hsum_le_D₀ : eb_min * (t * φ (-e) + φ (t * e)) ≤ D₀ * e ^ 2 :=
    (mul_le_mul_of_nonneg_right heb_ge
      (add_nonneg (mul_nonneg ht.le hφ_neg_nn) hφ_pos_nn)).trans (hΔ_bound.trans hΔ_le)
  have hφ_neg_le : φ (-e) ≤ C_exp * e ^ 2 := by
    have h1 : eb_min * a * φ (-e) ≤ D₀ * e ^ 2 := by
      have ha1 : eb_min * a * φ (-e) ≤ eb_min * (t * φ (-e)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hat hφ_neg_nn) heb_min.le
      exact ha1.trans ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hφ_pos_nn)
        heb_min.le).trans hsum_le_D₀)
    have h2 : φ (-e) ≤ D₀ / (eb_min * a) * e ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos heb_min ha)]
      linarith
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hsq_pos.le)
  have hφ_pos_le : φ (t * e) ≤ C_exp * e ^ 2 := by
    have h1 : eb_min * φ (t * e) ≤ D₀ * e ^ 2 :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_nonneg ht.le hφ_neg_nn))
        heb_min.le).trans hsum_le_D₀
    have h2 : φ (t * e) ≤ D₀ / eb_min * e ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ heb_min]
      linarith
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hsq_pos.le)
  have h1_exp : Real.exp (φ (-e)) - 1 ≤ φ (-e) * Real.exp (C_exp * e ^ 2) :=
    (exp_sub_one_le_mul_exp (φ (-e))).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hφ_neg_le) hφ_neg_nn)
  have h2_exp : Real.exp (φ (t * e)) - 1 ≤ φ (t * e) * Real.exp (C_exp * e ^ 2) :=
    (exp_sub_one_le_mul_exp (φ (t * e))).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hφ_pos_le) hφ_pos_nn)
  have hM_mul : cτ * e ^ 2 * M f ≤ Real.exp (C_exp * e ^ 2) * (t * φ (-e) + φ (t * e)) := by
    have hmul_t := mul_le_mul_of_nonneg_left h1_exp ht.le
    linarith
  have hM_core : M f ≤ Real.exp (C_exp * e ^ 2) * Δ / (e ^ 2 * eb e t * cτ) := by
    have hsum_Δ : t * φ (-e) + φ (t * e) ≤ Δ / eb e t := (le_div_iff₀ heb_pos).mpr
      (by linarith [hΔ_bound])
    have hstep : cτ * e ^ 2 * M f ≤ Real.exp (C_exp * e ^ 2) * (Δ / eb e t) :=
      hM_mul.trans (mul_le_mul_of_nonneg_left hsum_Δ (Real.exp_pos _).le)
    rw [le_div_iff₀ (mul_pos (mul_pos hsq_pos heb_pos) hcτ_pos)]
    have hstep2 := mul_le_mul_of_nonneg_right hstep heb_pos.le
    rw [mul_assoc (Real.exp (C_exp * e ^ 2)), div_mul_cancel₀ _ heb_pos.ne'] at hstep2
    linarith
  have hM_C_exp : M f ≤ Real.exp (C * e ^ 2) * Δ / (e ^ 2 * eb e t * cτ) := by
    refine hM_core.trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hsq_pos.le)) hΔ_nn)
      (mul_pos (mul_pos hsq_pos heb_pos) hcτ_pos).le
  have hM_C : M f ≤ C := by
    refine hM_core.trans ?_
    have hexp_le : Real.exp (C_exp * e ^ 2) ≤ Real.exp C_exp :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hnum_le : Real.exp (C_exp * e ^ 2) * Δ ≤ Real.exp C_exp * (D₀ * e ^ 2) :=
      mul_le_mul hexp_le hΔ_le hΔ_nn (Real.exp_pos _).le
    have hden_ge : e ^ 2 * eb_min * c_min ≤ e ^ 2 * eb e t * cτ := by
      have h1 : e ^ 2 * eb_min ≤ e ^ 2 * eb e t := mul_le_mul_of_nonneg_left heb_ge hsq_pos.le
      exact mul_le_mul h1 hcτ_ge hc_min.le (mul_pos hsq_pos heb_pos).le
    have hfrac : Real.exp (C_exp * e ^ 2) * Δ / (e ^ 2 * eb e t * cτ) ≤
        Real.exp C_exp * (D₀ * e ^ 2) / (e ^ 2 * eb_min * c_min) :=
      (div_le_div_of_nonneg_right hnum_le (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge)
    have hcancel : Real.exp C_exp * (D₀ * e ^ 2) / (e ^ 2 * eb_min * c_min) =
        Real.exp C_exp * D₀ / (eb_min * c_min) := by
      field_simp [hsq_pos.ne', heb_min.ne', hc_min.ne']
    rw [hcancel] at hfrac
    exact hfrac.trans (le_max_right _ _)
  exact ⟨harea, hEnt, hΔ_bound, hM_C, hM_C_exp⟩

end TF084

end
