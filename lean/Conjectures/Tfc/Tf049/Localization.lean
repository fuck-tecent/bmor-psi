import Conjectures.Tfc.Tf049.Defs

open MeasureTheory Set Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero
open scoped ENNReal

noncomputable section
namespace TF049

/-! ### Part 1: Elementary scalar secant and MVT helpers -/

private def gFn (θ m n t : ℝ) : ℝ :=
  θ * t ^ (m - 1) + (1 - θ) * t ^ (n - 1)

private def dgFn (θ m n t : ℝ) : ℝ :=
  θ * (m - 1) * t ^ (m - 2) + (1 - θ) * (n - 1) * t ^ (n - 2)

private lemma hasDerivAt_gFn {θ m n t : ℝ} (ht : 0 < t) :
    HasDerivAt (gFn θ m n) (dgFn θ m n t) t := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ (m - 1)) ((m - 1) * t ^ (m - 2)) t := by
    simpa [show m - 1 - 1 = m - 2 by ring] using
      Real.hasDerivAt_rpow_const (p := m - 1) (Or.inl ht.ne')
  have h2 : HasDerivAt (fun x : ℝ => x ^ (n - 1)) ((n - 1) * t ^ (n - 2)) t := by
    simpa [show n - 1 - 1 = n - 2 by ring] using
      Real.hasDerivAt_rpow_const (p := n - 1) (Or.inl ht.ne')
  have h3 := (h1.const_mul θ).add (h2.const_mul (1 - θ))
  have hfn : (fun y : ℝ => θ * y ^ (m - 1)) + (fun y : ℝ => (1 - θ) * y ^ (n - 1)) = gFn θ m n := rfl
  rw [hfn] at h3
  convert h3 using 1
  unfold dgFn
  ring

private lemma exists_secant_point {θ m n s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ∃ ξ : ℝ, min s t ≤ ξ ∧ ξ ≤ max s t ∧
      gFn θ m n s - gFn θ m n t = dgFn θ m n ξ * (s - t) := by
  rcases lt_trichotomy s t with hst | rfl | hts
  · have hc : ContinuousOn (gFn θ m n) (Icc s t) := fun x hx =>
      (hasDerivAt_gFn (hs.trans_le hx.1)).continuousAt.continuousWithinAt
    have hd : ∀ x ∈ Ioo s t, HasDerivAt (gFn θ m n) (dgFn θ m n x) x :=
      fun x hx => hasDerivAt_gFn (hs.trans hx.1)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (gFn θ m n) (dgFn θ m n) hst hc hd
    refine ⟨ξ, (min_eq_left hst.le).symm ▸ hξ.1.le, (max_eq_right hst.le).symm ▸ hξ.2.le, ?_⟩
    have hne : t - s ≠ 0 := (sub_pos.mpr hst).ne'
    have hmul : gFn θ m n t - gFn θ m n s = dgFn θ m n ξ * (t - s) := by
      rw [hslope, div_mul_cancel₀ _ hne]
    linarith only [hmul]
  · exact ⟨s, by simp, by simp, by ring⟩
  · have hc : ContinuousOn (gFn θ m n) (Icc t s) := fun x hx =>
      (hasDerivAt_gFn (ht.trans_le hx.1)).continuousAt.continuousWithinAt
    have hd : ∀ x ∈ Ioo t s, HasDerivAt (gFn θ m n) (dgFn θ m n x) x :=
      fun x hx => hasDerivAt_gFn (ht.trans hx.1)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (gFn θ m n) (dgFn θ m n) hts hc hd
    refine ⟨ξ, (min_eq_right hts.le).symm ▸ hξ.1.le, (max_eq_left hts.le).symm ▸ hξ.2.le, ?_⟩
    have hne : s - t ≠ 0 := (sub_pos.mpr hts).ne'
    rw [hslope, div_mul_cancel₀ _ hne]

private def secVal (θ m n s t : ℝ) : ℝ :=
  if s = t then dgFn θ m n s else (gFn θ m n s - gFn θ m n t) / (s - t)

private lemma secVal_eq_dgFn {θ m n s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ∃ ξ : ℝ, min s t ≤ ξ ∧ ξ ≤ max s t ∧ secVal θ m n s t = dgFn θ m n ξ := by
  by_cases hst : s = t
  · subst hst
    exact ⟨s, by simp, by simp, by simp [secVal]⟩
  · obtain ⟨ξ, h1, h2, heq⟩ := exists_secant_point (θ := θ) (m := m) (n := n) hs ht
    refine ⟨ξ, h1, h2, ?_⟩
    unfold secVal
    rw [ite_eq_right_iff.mpr (fun h => (hst h).elim), heq,
      mul_div_cancel_right₀ _ (sub_ne_zero.mpr hst)]

private lemma secVal_mul_sub {θ m n s t : ℝ} :
    gFn θ m n s - gFn θ m n t = secVal θ m n s t * (s - t) := by
  by_cases hst : s = t
  · subst hst; simp
  · unfold secVal
    rw [ite_eq_right_iff.mpr (fun h => (hst h).elim), div_mul_cancel₀ _ (sub_ne_zero.mpr hst)]

private lemma dgFn_lower {θ m n ξ : ℝ} (hθ1 : θ ≤ 1)
    (hn1 : 1 < n) (hξ : 0 < ξ) :
    θ * (m - 1) * ξ ^ (m - 2) ≤ dgFn θ m n ξ := by
  unfold dgFn
  have h1 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  have h2 : 0 ≤ n - 1 := by linarith
  have h3 : 0 ≤ ξ ^ (n - 2) := Real.rpow_nonneg hξ.le _
  have hnn : 0 ≤ (1 - θ) * (n - 1) * ξ ^ (n - 2) := by positivity
  linarith only [hnn]

private lemma secVal_lower_max {θ m n s t : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hm1 : 1 < m) (hm2 : m < 2) (hn1 : 1 < n) (hs : 0 < s) (ht : 0 < t) :
    θ * (m - 1) * (max s t) ^ (m - 2) ≤ secVal θ m n s t := by
  obtain ⟨ξ, hmin, hmax, hsec⟩ := secVal_eq_dgFn (θ := θ) (m := m) (n := n) hs ht
  have hξ : 0 < ξ := (lt_min hs ht).trans_le hmin
  rw [hsec]
  refine le_trans ?_ (dgFn_lower hθ1 hn1 hξ)
  have hpow : (max s t) ^ (m - 2) ≤ ξ ^ (m - 2) :=
    Real.rpow_le_rpow_of_nonpos hξ hmax (by linarith)
  have hc : 0 ≤ θ * (m - 1) := mul_nonneg hθ.le (by linarith)
  exact mul_le_mul_of_nonneg_left hpow hc

private def powSec (m s t : ℝ) : ℝ :=
  if s = t then m * s ^ (m - 1) else (s ^ m - t ^ m) / (s - t)

private lemma powSec_mul_sub {m s t : ℝ} :
    s ^ m - t ^ m = powSec m s t * (s - t) := by
  by_cases hst : s = t
  · subst hst; simp
  · unfold powSec
    rw [ite_eq_right_iff.mpr (fun h => (hst h).elim), div_mul_cancel₀ _ (sub_ne_zero.mpr hst)]

private lemma powSec_le_upper {m s t : ℝ} (hm1 : 1 < m) (hs : 0 < s) (ht : 0 < t)
    (hs2 : s ≤ 2) (ht2 : t ≤ 2) :
    powSec m s t ≤ m * (2 : ℝ) ^ (m - 1) := by
  have hm0 : 0 ≤ m - 1 := by linarith
  by_cases hst : s = t
  · subst hst
    unfold powSec
    rw [ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.le hs2 hm0) (by linarith)
  · rcases lt_or_gt_of_ne hst with hlt | hgt
    · have hc : ContinuousOn (fun x : ℝ => x ^ m) (Icc s t) := fun x hx =>
        (Real.hasDerivAt_rpow_const (p := m) (Or.inl (hs.trans_le hx.1).ne')).continuousAt.continuousWithinAt
      have hd : ∀ x ∈ Ioo s t, HasDerivAt (fun z : ℝ => z ^ m) (m * x ^ (m - 1)) x :=
        fun x hx => Real.hasDerivAt_rpow_const (p := m) (Or.inl (hs.trans hx.1).ne')
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ => z ^ m)
        (fun x => m * x ^ (m - 1)) hlt hc hd
      unfold powSec
      rw [ite_eq_right_iff.mpr (fun h => (hst h).elim)]
      have heq : (s ^ m - t ^ m) / (s - t) = (t ^ m - s ^ m) / (t - s) := by
        rw [← neg_div_neg_eq]; ring_nf
      rw [heq, ← hslope]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hs.trans hξ.1).le (hξ.2.le.trans ht2) hm0) (by linarith)
    · have hc : ContinuousOn (fun x : ℝ => x ^ m) (Icc t s) := fun x hx =>
        (Real.hasDerivAt_rpow_const (p := m) (Or.inl (ht.trans_le hx.1).ne')).continuousAt.continuousWithinAt
      have hd : ∀ x ∈ Ioo t s, HasDerivAt (fun z : ℝ => z ^ m) (m * x ^ (m - 1)) x :=
        fun x hx => Real.hasDerivAt_rpow_const (p := m) (Or.inl (ht.trans hx.1).ne')
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ => z ^ m)
        (fun x => m * x ^ (m - 1)) hgt hc hd
      unfold powSec
      rw [ite_eq_right_iff.mpr (fun h => (hst h).elim), ← hslope]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (ht.trans hξ.1).le (hξ.2.le.trans hs2) hm0) (by linarith)

private lemma powSec_ge_max {m s t : ℝ} (hm1 : 1 < m) (hs : 0 < s) (ht : 0 < t) :
    (max s t) ^ (m - 1) ≤ powSec m s t := by
  have hm0 : 0 < m - 1 := by linarith
  by_cases hst : s = t
  · subst hst
    unfold powSec
    rw [ite_eq_left_iff.mpr (fun h => (h rfl).elim), max_self]
    have hnn : 0 ≤ s ^ (m - 1) := Real.rpow_nonneg hs.le _
    nlinarith only [hm1, hnn]
  · unfold powSec
    rw [ite_eq_right_iff.mpr (fun h => (hst h).elim)]
    rcases lt_or_gt_of_ne hst with hlt | hgt
    · rw [max_eq_right hlt.le]
      have heq : (s ^ m - t ^ m) / (s - t) = (t ^ m - s ^ m) / (t - s) := by
        rw [← neg_div_neg_eq]; ring_nf
      rw [heq, le_div_iff₀ (sub_pos.mpr hlt)]
      have htm : t ^ m = t ^ (m - 1) * t := by
        rw [← Real.rpow_add_one ht.ne', sub_add_cancel]
      have hsm : s ^ m = s ^ (m - 1) * s := by
        rw [← Real.rpow_add_one hs.ne', sub_add_cancel]
      have hpow : s ^ (m - 1) ≤ t ^ (m - 1) := Real.rpow_le_rpow hs.le hlt.le hm0.le
      have hmul : s ^ (m - 1) * s ≤ t ^ (m - 1) * s := mul_le_mul_of_nonneg_right hpow hs.le
      rw [htm, hsm]
      linarith only [hmul]
    · rw [max_eq_left hgt.le, le_div_iff₀ (sub_pos.mpr hgt)]
      have hsm : s ^ m = s ^ (m - 1) * s := by
        rw [← Real.rpow_add_one hs.ne', sub_add_cancel]
      have htm : t ^ m = t ^ (m - 1) * t := by
        rw [← Real.rpow_add_one ht.ne', sub_add_cancel]
      have hpow : t ^ (m - 1) ≤ s ^ (m - 1) := Real.rpow_le_rpow ht.le hgt.le hm0.le
      have hmul : t ^ (m - 1) * t ≤ s ^ (m - 1) * t := mul_le_mul_of_nonneg_right hpow ht.le
      rw [hsm, htm]
      linarith only [hmul]

private lemma mass_pos_of_lt {N : ℕ} {α : ℝ} (hN : 2 ≤ N) (hα : 0 < α) (hαN : α < (N : ℝ)) :
    0 < TF046M.mass N α := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  unfold TF046M.mass
  have h1 := Real.Gamma_pos_of_pos (show 0 < ((N : ℝ) - α) / 2 by linarith)
  have h2 := Real.Gamma_pos_of_pos (show 0 < (N : ℝ) / 2 by positivity)
  have h3 := Real.Gamma_pos_of_pos (show 0 < α / 2 + 1 by positivity)
  positivity

/-! ### Part 2: Nonnegative Tonelli helpers in ℝ≥0∞ -/

private lemma lintegral_kernel_operator_le {N : ℕ} {α B : ℝ}
    (hα : 0 < α) (hαN : α < (N : ℝ))
    {w f : X N → ℝ} (hwm : Measurable w) (hfm : Measurable f)
    (hwnn : ∀ x, 0 ≤ w x)
    (hcol : ∀ y : X N, (∫⁻ x, ENNReal.ofReal (K N α (x - y) * w x)) ≤ ENNReal.ofReal B) :
    (∫⁻ x, ENNReal.ofReal (w x) * (∫⁻ y, ENNReal.ofReal (K N α (x - y) * f y))) ≤
      ENNReal.ofReal B * ∫⁻ y, ENNReal.ofReal (f y) := by
  have hKm : Measurable (fun p : X N × X N => K N α (p.1 - p.2)) :=
    (TF046S.riesz_meas N α).comp (measurable_fst.sub measurable_snd)
  have hFmeas : Measurable (fun p : X N × X N =>
      ENNReal.ofReal (K N α (p.1 - p.2) * w p.1) * ENNReal.ofReal (f p.2)) :=
    ((hKm.mul (hwm.comp measurable_fst)).ennreal_ofReal).mul
      ((hfm.comp measurable_snd).ennreal_ofReal)
  have hlhs : (∫⁻ x, ENNReal.ofReal (w x) * (∫⁻ y, ENNReal.ofReal (K N α (x - y) * f y))) =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (K N α (x - y) * w x) * ENNReal.ofReal (f y) := by
    refine lintegral_congr fun x => ?_
    have hm1 : Measurable (fun y : X N => ENNReal.ofReal (K N α (x - y) * f y)) :=
      (((TF046S.riesz_meas N α).comp (measurable_const.sub measurable_id)).mul hfm).ennreal_ofReal
    rw [← lintegral_const_mul _ hm1]
    refine lintegral_congr fun y => ?_
    have hk : 0 ≤ K N α (x - y) := TF046S.riesz_pos hα hαN (x - y)
    rw [← ENNReal.ofReal_mul (hwnn x), ← ENNReal.ofReal_mul (mul_nonneg hk (hwnn x))]
    congr 1
    ring
  rw [hlhs, lintegral_lintegral_swap hFmeas.aemeasurable]
  calc
    (∫⁻ y, ∫⁻ x, ENNReal.ofReal (K N α (x - y) * w x) * ENNReal.ofReal (f y))
      = ∫⁻ y, (∫⁻ x, ENNReal.ofReal (K N α (x - y) * w x)) * ENNReal.ofReal (f y) := by
        refine lintegral_congr fun y => ?_
        have hm2 : Measurable (fun x : X N => ENNReal.ofReal (K N α (x - y) * w x)) :=
          (((TF046S.riesz_meas N α).comp (measurable_id.sub measurable_const)).mul hwm).ennreal_ofReal
        rw [lintegral_mul_const _ hm2]
    _ ≤ ∫⁻ y, ENNReal.ofReal B * ENNReal.ofReal (f y) := by
        refine lintegral_mono fun y => mul_le_mul_of_nonneg_right (hcol y) zero_le
    _ = ENNReal.ofReal B * ∫⁻ y, ENNReal.ofReal (f y) :=
        lintegral_const_mul _ (hfm.ennreal_ofReal)

private lemma lintegral_comm_operator_le {N : ℕ} {α B : ℝ}
    (hα : 0 < α) (hαN : α < (N : ℝ))
    {w f χ : X N → ℝ} (hwm : Measurable w) (hfm : Measurable f) (hχm : Measurable χ)
    (hwnn : ∀ x, 0 ≤ w x)
    (hcomm : ∀ y : X N, (∫⁻ x, ENNReal.ofReal (K N α (x - y) * w x * |χ x - χ y|)) ≤
      ENNReal.ofReal B) :
    (∫⁻ x, ENNReal.ofReal (w x) * (∫⁻ y, ENNReal.ofReal (K N α (x - y) * |χ x - χ y| * f y))) ≤
      ENNReal.ofReal B * ∫⁻ y, ENNReal.ofReal (f y) := by
  have hKm : Measurable (fun p : X N × X N => K N α (p.1 - p.2)) :=
    (TF046S.riesz_meas N α).comp (measurable_fst.sub measurable_snd)
  have hχdiff : Measurable (fun p : X N × X N => |χ p.1 - χ p.2|) :=
    ((hχm.comp measurable_fst).sub (hχm.comp measurable_snd)).abs
  have hFmeas : Measurable (fun p : X N × X N =>
      ENNReal.ofReal (K N α (p.1 - p.2) * w p.1 * |χ p.1 - χ p.2|) * ENNReal.ofReal (f p.2)) :=
    (((hKm.mul (hwm.comp measurable_fst)).mul hχdiff).ennreal_ofReal).mul
      ((hfm.comp measurable_snd).ennreal_ofReal)
  have hlhs : (∫⁻ x, ENNReal.ofReal (w x) *
      (∫⁻ y, ENNReal.ofReal (K N α (x - y) * |χ x - χ y| * f y))) =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (K N α (x - y) * w x * |χ x - χ y|) * ENNReal.ofReal (f y) := by
    refine lintegral_congr fun x => ?_
    have hm1 : Measurable (fun y : X N => ENNReal.ofReal (K N α (x - y) * |χ x - χ y| * f y)) :=
      ((((TF046S.riesz_meas N α).comp (measurable_const.sub measurable_id)).mul
        (measurable_const.sub hχm).abs).mul hfm).ennreal_ofReal
    rw [← lintegral_const_mul _ hm1]
    refine lintegral_congr fun y => ?_
    have hk : 0 ≤ K N α (x - y) := TF046S.riesz_pos hα hαN (x - y)
    have hd : 0 ≤ |χ x - χ y| := abs_nonneg _
    have hkw : 0 ≤ K N α (x - y) * w x * |χ x - χ y| := mul_nonneg (mul_nonneg hk (hwnn x)) hd
    rw [← ENNReal.ofReal_mul (hwnn x), ← ENNReal.ofReal_mul hkw]
    congr 1
    ring
  rw [hlhs, lintegral_lintegral_swap hFmeas.aemeasurable]
  calc
    (∫⁻ y, ∫⁻ x, ENNReal.ofReal (K N α (x - y) * w x * |χ x - χ y|) * ENNReal.ofReal (f y))
      = ∫⁻ y, (∫⁻ x, ENNReal.ofReal (K N α (x - y) * w x * |χ x - χ y|)) * ENNReal.ofReal (f y) := by
        refine lintegral_congr fun y => ?_
        have hm2 : Measurable (fun x : X N => ENNReal.ofReal (K N α (x - y) * w x * |χ x - χ y|)) :=
          ((((TF046S.riesz_meas N α).comp (measurable_id.sub measurable_const)).mul hwm).mul
            (hχm.sub measurable_const).abs).ennreal_ofReal
        rw [lintegral_mul_const _ hm2]
    _ ≤ ∫⁻ y, ENNReal.ofReal B * ENNReal.ofReal (f y) := by
        refine lintegral_mono fun y => mul_le_mul_of_nonneg_right (hcomm y) zero_le
    _ = ENNReal.ofReal B * ∫⁻ y, ENNReal.ofReal (f y) :=
        lintegral_const_mul _ (hfm.ennreal_ofReal)

/-! ### Part 3: Section 3 global sign mass helper -/

private lemma global_sign_masses_step {N : ℕ} {α p q CW Kw K₁ η : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2) (hq : 2 * p < q)
    (hα : 0 < α) (hαb : α < bound N p)
    (hCW : 0 < CW) (hKw : 0 < Kw) (hK₁ : 0 < K₁) (hη : 0 < η)
    (hmass2 : TF046M.mass N α ≤ 2) (hK1α : K₁ * α ≤ 1 / 4)
    (hη_bound : 2 * (CW * η ^ ((2 - 2 / p) / (2 / p - 1))) ≤ 1 / 4)
    {u₁ u₂ : X N → ℝ} (hu₁ : actual N α p q u₁) (hu₂ : actual N α p q u₂)
    (hint₁ : Integrable (TF046Ann.ρ p q u₁) volume) (hint₂ : Integrable (TF046Ann.ρ p q u₂) volume)
    (ha_le2 : ∀ x, TF046Ann.ρ p q u₁ x ≤ 2) (hb_le2 : ∀ x, TF046Ann.ρ p q u₂ x ≤ 2)
    {Wp : X N → ℝ} (hWp_meas : Measurable Wp) (hWp_pos : ∀ x, 0 < Wp x)
    (hWp_max : ∀ x, Wp x ≤ CW * (max (TF046Ann.ρ p q u₁ x) (TF046Ann.ρ p q u₂ x)) ^ (2 - 2 / p))
    (hWp_decay : ∀ x, Wp x ≤ Kw * (1 + ‖x‖) ^ (-((N : ℝ) * (p - 1))))
    (hKa_int : ∀ x, Integrable (fun y => K N α (x - y) * TF046Ann.ρ p q u₁ y) volume)
    (hKb_int : ∀ x, Integrable (fun y => K N α (x - y) * TF046Ann.ρ p q u₂ y) volume)
    (hv_abs_le : ∀ x, |TF046Ann.ρ p q u₁ x - TF046Ann.ρ p q u₂ x| ≤
      Wp x * ∫ y, K N α (x - y) * |TF046Ann.ρ p q u₁ y - TF046Ann.ρ p q u₂ y|)
    (hcol_α : ∀ (w : X N → ℝ) (Mw : ℝ), 0 ≤ Mw → Measurable w → (∀ x, 0 ≤ w x) →
      (∀ x, w x ≤ Mw) → (∀ x, w x ≤ Kw * (1 + ‖x‖) ^ (-((N : ℝ) * (p - 1)))) →
      ∀ y : X N, (∫⁻ x, ENNReal.ofReal (K N α (x - y) * w x)) ≤
        ENNReal.ofReal (TF046M.mass N α * Mw + K₁ * α)) :
    let m : ℝ := 2 / p
    let Km : ℝ := m * (2 : ℝ) ^ (m - 1)
    let v : X N → ℝ := fun x => TF046Ann.ρ p q u₁ x - TF046Ann.ρ p q u₂ x
    (η / (4 * Km)) * (∫ x, |v x|) ≤ (∫ x, max (v x) 0) ∧
    (η / (4 * Km)) * (∫ x, |v x|) ≤ (∫ x, max (-v x) 0) := by
  intro m Km v
  have hp0 : 0 < p := by linarith
  have hm1 : 1 < m := (lt_div_iff₀ hp0).mpr (by linarith)
  have hm2 : m < 2 := (div_lt_iff₀ hp0).mpr (by linarith)
  have hαN : α < (N : ℝ) := hαb.trans_le bound_le_N
  have hmass_pos : 0 < TF046M.mass N α := mass_pos_of_lt hN hα hαN
  let γ : ℝ := (2 - m) / (m - 1)
  have hKm : 0 < Km := by unfold Km; positivity
  let a : X N → ℝ := TF046Ann.ρ p q u₁
  let b : X N → ℝ := TF046Ann.ρ p q u₂
  let vp : X N → ℝ := fun x => max (v x) 0
  let vm : X N → ℝ := fun x => max (-v x) 0
  let M : ℝ := ∫ x, |v x|
  have ha_pos : ∀ x, 0 < a x := actual_rho_pos hN hp hp2 hq hu₁
  have hb_pos : ∀ x, 0 < b x := actual_rho_pos hN hp hp2 hq hu₂
  have ha_cont : Continuous a := actual_rho_cont hN hp hp2 hq hu₁
  have hb_cont : Continuous b := actual_rho_cont hN hp hp2 hq hu₂
  have hv_int : Integrable v volume := hint₁.sub hint₂
  have hv_abs_int : Integrable (fun x => |v x|) volume := hv_int.abs
  have hvp_int : Integrable vp volume := hv_int.pos_part
  have hvm_int : Integrable vm volume := hv_int.neg.pos_part
  have hM_nn : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  let Am : X N → ℝ := fun x => powSec m (a x) (b x)
  have hAm_meas : Measurable Am := by
    unfold Am powSec
    refine Measurable.ite (measurableSet_eq_fun ha_cont.measurable hb_cont.measurable) ?_ ?_
    · exact measurable_const.mul (ha_cont.measurable.pow_const (m - 1))
    · exact ((ha_cont.measurable.pow_const m).sub (hb_cont.measurable.pow_const m)).div
        (ha_cont.measurable.sub hb_cont.measurable)
  have hAm_ge : ∀ x, (max (a x) (b x)) ^ (m - 1) ≤ Am x :=
    fun x => powSec_ge_max hm1 (ha_pos x) (hb_pos x)
  have hAm_le : ∀ x, Am x ≤ Km :=
    fun x => powSec_le_upper hm1 (ha_pos x) (hb_pos x) (ha_le2 x) (hb_le2 x)
  have hAm_nn : ∀ x, 0 ≤ Am x := fun x =>
    (Real.rpow_nonneg (le_max_of_le_left (ha_pos x).le) _).trans (hAm_ge x)
  let Eη : Set (X N) := {x : X N | Am x ≤ η}
  have hEη_meas : MeasurableSet Eη := measurableSet_le hAm_meas measurable_const
  let wE : X N → ℝ := Eη.indicator Wp
  have hwE_meas : Measurable wE := hWp_meas.indicator hEη_meas
  have hwE_nn : ∀ x, 0 ≤ wE x := fun x => Set.indicator_nonneg (fun y _ => (hWp_pos y).le) x
  have hwE_decay : ∀ x, wE x ≤ Kw * (1 + ‖x‖) ^ (-((N : ℝ) * (p - 1))) := fun x => by
    dsimp only [wE]
    by_cases hx : x ∈ Eη
    · rw [Set.indicator_of_mem hx]; exact hWp_decay x
    · rw [Set.indicator_of_notMem hx]; positivity
  have hwE_sup : ∀ x, wE x ≤ CW * η ^ γ := fun x => by
    dsimp only [wE]
    by_cases hx : x ∈ Eη
    · rw [Set.indicator_of_mem hx]
      have h1 : (max (a x) (b x)) ^ (m - 1) ≤ η := (hAm_ge x).trans hx
      have hmp : 0 < max (a x) (b x) := lt_max_of_lt_left (ha_pos x)
      have hm1p : 0 < m - 1 := by linarith
      have h2 : max (a x) (b x) ≤ η ^ (1 / (m - 1)) := by
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hmp.le _) h1 (by positivity : 0 ≤ 1 / (m - 1))
        rwa [← Real.rpow_mul hmp.le, mul_one_div_cancel hm1p.ne', Real.rpow_one] at hpow
      have h3 : (max (a x) (b x)) ^ (2 - m) ≤ η ^ γ := by
        calc
          (max (a x) (b x)) ^ (2 - m) ≤ (η ^ (1 / (m - 1))) ^ (2 - m) :=
            Real.rpow_le_rpow hmp.le h2 (sub_pos.mpr hm2).le
          _ = η ^ γ := by
            rw [← Real.rpow_mul hη.le]
            congr 1; unfold γ; ring
      exact (hWp_max x).trans (mul_le_mul_of_nonneg_left h3 hCW.le)
    · rw [Set.indicator_of_notMem hx]; positivity
  have hB_nn : 0 ≤ TF046M.mass N α * (CW * η ^ γ) + K₁ * α := by positivity
  have hEη_int_le : (∫ x in Eη, |v x|) ≤ (1 / 2) * M := by
    have hcolE := hcol_α wE (CW * η ^ γ) (by positivity) hwE_meas hwE_nn hwE_sup hwE_decay
    have hton := lintegral_kernel_operator_le hα hαN hwE_meas
      (ha_cont.sub hb_cont).abs.measurable hwE_nn hcolE
    have hpt : ∀ x, ENNReal.ofReal (Eη.indicator (fun z => |v z|) x) ≤
        ENNReal.ofReal (wE x) * (∫⁻ y, ENNReal.ofReal (K N α (x - y) * |v y|)) := by
      intro x
      by_cases hx : x ∈ Eη
      · rw [Set.indicator_of_mem hx]
        have h1 : wE x = Wp x := Set.indicator_of_mem hx Wp
        rw [h1]
        have hKv_abs_int : Integrable (fun y => K N α (x - y) * |v y|) volume := by
          refine ((hKa_int x).add (hKb_int x)).mono'
            (((TF046S.riesz_meas N α).comp (measurable_const.sub measurable_id)).mul
              (ha_cont.sub hb_cont).abs.measurable).aestronglyMeasurable (.of_forall fun y => ?_)
          have hk := TF046S.riesz_pos hα hαN (x - y)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk (abs_nonneg _))]
          have hab : |v y| ≤ a y + b y := by
            have := abs_sub (a y) (b y)
            rwa [abs_of_pos (ha_pos y), abs_of_pos (hb_pos y)] at this
          calc
            K N α (x - y) * |v y| ≤ K N α (x - y) * (a y + b y) :=
              mul_le_mul_of_nonneg_left hab hk
            _ = K N α (x - y) * a y + K N α (x - y) * b y := by ring
        rw [← ofReal_integral_eq_lintegral_ofReal hKv_abs_int
            (.of_forall fun y => mul_nonneg (TF046S.riesz_pos hα hαN _) (abs_nonneg _)),
          ← ENNReal.ofReal_mul (hWp_pos x).le]
        exact ENNReal.ofReal_le_ofReal (hv_abs_le x)
      · rw [Set.indicator_of_notMem hx, ENNReal.ofReal_zero]; exact zero_le
    have hlin : ∫⁻ x, ENNReal.ofReal (Eη.indicator (fun z => |v z|) x) ≤
        ENNReal.ofReal ((TF046M.mass N α * (CW * η ^ γ) + K₁ * α) * M) := by
      calc
        ∫⁻ x, ENNReal.ofReal (Eη.indicator (fun z => |v z|) x)
          ≤ ∫⁻ x, ENNReal.ofReal (wE x) * (∫⁻ y, ENNReal.ofReal (K N α (x - y) * |v y|)) :=
            lintegral_mono hpt
        _ ≤ ENNReal.ofReal (TF046M.mass N α * (CW * η ^ γ) + K₁ * α) *
            ∫⁻ y, ENNReal.ofReal |v y| := hton
        _ = ENNReal.ofReal ((TF046M.mass N α * (CW * η ^ γ) + K₁ * α) * M) := by
            rw [← ofReal_integral_eq_lintegral_ofReal hv_abs_int (.of_forall fun _ => abs_nonneg _),
              ← ENNReal.ofReal_mul hB_nn]
    have hsub : Integrable (Eη.indicator (fun z => |v z|)) volume :=
      hv_abs_int.indicator hEη_meas
    rw [← ofReal_integral_eq_lintegral_ofReal hsub
      (.of_forall fun x => Set.indicator_nonneg (fun _ _ => abs_nonneg _) x)] at hlin
    rw [integral_indicator hEη_meas] at hlin
    have hreal : (∫ x in Eη, |v x|) ≤ (TF046M.mass N α * (CW * η ^ γ) + K₁ * α) * M :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB_nn hM_nn)).mp hlin
    have hcoeff : TF046M.mass N α * (CW * η ^ γ) + K₁ * α ≤ 1 / 2 := by
      have hm_mul : TF046M.mass N α * (CW * η ^ γ) ≤ 2 * (CW * η ^ γ) :=
        mul_le_mul_of_nonneg_right hmass2 (by positivity)
      linarith only [hm_mul, hη_bound, hK1α]
    exact hreal.trans (mul_le_mul_of_nonneg_right hcoeff hM_nn)
  have hAm_abs_int : Integrable (fun x => Am x * |v x|) volume :=
    (hv_abs_int.const_mul Km).mono' (hAm_meas.aestronglyMeasurable.mul hv_abs_int.aestronglyMeasurable)
      (.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hAm_nn x) (abs_nonneg _))]
        exact mul_le_mul_of_nonneg_right (hAm_le x) (abs_nonneg _))
  have hAm_vp_int : Integrable (fun x => Am x * vp x) volume :=
    (hvp_int.const_mul Km).mono' (hAm_meas.aestronglyMeasurable.mul hvp_int.aestronglyMeasurable)
      (.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hAm_nn x) (le_max_right _ _))]
        exact mul_le_mul_of_nonneg_right (hAm_le x) (le_max_right _ _))
  have hAm_vm_int : Integrable (fun x => Am x * vm x) volume :=
    (hvm_int.const_mul Km).mono' (hAm_meas.aestronglyMeasurable.mul hvm_int.aestronglyMeasurable)
      (.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hAm_nn x) (le_max_right _ _))]
        exact mul_le_mul_of_nonneg_right (hAm_le x) (le_max_right _ _))
  have hAm_abs_ge : η * (1 / 2) * M ≤ ∫ x, Am x * |v x| := by
    have hsplit : (∫ x in Eη, |v x|) + (∫ x in Eηᶜ, |v x|) = M :=
      integral_add_compl hEη_meas hv_abs_int
    have hcompl : (1 / 2) * M ≤ ∫ x in Eηᶜ, |v x| := by linarith only [hsplit, hEη_int_le]
    calc
      η * (1 / 2) * M = η * ((1 / 2) * M) := by ring
      _ ≤ η * ∫ x in Eηᶜ, |v x| := mul_le_mul_of_nonneg_left hcompl hη.le
      _ = ∫ x in Eηᶜ, η * |v x| := (integral_const_mul _ _).symm
      _ ≤ ∫ x in Eηᶜ, Am x * |v x| := by
        refine setIntegral_mono_on (hv_abs_int.integrableOn.const_mul η) hAm_abs_int.integrableOn
          hEη_meas.compl fun x hx => ?_
        have hgt : η < Am x := lt_of_not_ge hx
        exact mul_le_mul_of_nonneg_right hgt.le (abs_nonneg _)
      _ ≤ ∫ x, Am x * |v x| :=
        setIntegral_le_integral hAm_abs_int (.of_forall fun x => mul_nonneg (hAm_nn x) (abs_nonneg _))
  have hAm_bal : (∫ x, Am x * vp x) = ∫ x, Am x * vm x := by
    have h1 := (actual_scale_length_pos hN hp hp2 hq hu₁).2.2.1
    have h2 := (actual_scale_length_pos hN hp hp2 hq hu₂).2.2.1
    have hi1 : Integrable (fun x => (a x) ^ m) volume := integrable_of_integral_eq_one h1
    have hi2 : Integrable (fun x => (b x) ^ m) volume := integrable_of_integral_eq_one h2
    have hzero : (∫ x, ((a x) ^ m - (b x) ^ m)) = 0 := by
      rw [integral_sub hi1 hi2, h1, h2, sub_self]
    have hpt : (fun x => (a x) ^ m - (b x) ^ m) = (fun x => Am x * vp x - Am x * vm x) := by
      funext x
      have h1' := powSec_mul_sub (m := m) (s := a x) (t := b x)
      have hv_split : v x = vp x - vm x := by
        unfold vp vm; rcases le_total (v x) 0 with h | h
        · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
        · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
      change (a x) ^ m - (b x) ^ m = Am x * vp x - Am x * vm x
      rw [h1']
      change Am x * v x = _
      rw [hv_split]; ring
    rw [hpt, integral_sub hAm_vp_int hAm_vm_int] at hzero
    linarith only [hzero]
  have hAm_sum : (∫ x, Am x * vp x) + (∫ x, Am x * vm x) = ∫ x, Am x * |v x| := by
    rw [← integral_add hAm_vp_int hAm_vm_int]
    congr 1; funext x
    have habs : |v x| = vp x + vm x := by
      unfold vp vm; rcases le_total (v x) 0 with h | h
      · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
      · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
    rw [habs]; ring
  constructor
  · have h1 : (η / 4) * M ≤ ∫ x, Am x * vp x := by linarith only [hAm_abs_ge, hAm_bal, hAm_sum]
    have h2 : (∫ x, Am x * vp x) ≤ Km * ∫ x, vp x := by
      rw [← integral_const_mul]
      exact integral_mono hAm_vp_int (hvp_int.const_mul Km) fun x =>
        mul_le_mul_of_nonneg_right (hAm_le x) (le_max_right _ _)
    have h3 : (η / 4) * M ≤ Km * ∫ x, vp x := h1.trans h2
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [h3]
  · have h1 : (η / 4) * M ≤ ∫ x, Am x * vm x := by linarith only [hAm_abs_ge, hAm_bal, hAm_sum]
    have h2 : (∫ x, Am x * vm x) ≤ Km * ∫ x, vm x := by
      rw [← integral_const_mul]
      exact integral_mono hAm_vm_int (hvm_int.const_mul Km) fun x =>
        mul_le_mul_of_nonneg_right (hAm_le x) (le_max_right _ _)
    have h3 : (η / 4) * M ≤ Km * ∫ x, vm x := h1.trans h2
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [h3]

/-! ### Part 4: Section 2 off-collar localization helper -/

private lemma off_collar_localization_step {N : ℕ} {α p q δ Kw K₁ K₂ κ' κ'' : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2) (hq : 2 * p < q)
    (hα : 0 < α) (hαb : α < bound N p) (hδ : 0 < δ)
    (hKw : 0 < Kw) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hκ'_pos : 0 < κ') (hκ''_lt : κ'' < 1)
    (hcontr : TF046M.mass N α * κ' + K₁ * α ≤ κ'')
    {u₁ u₂ : X N → ℝ} (hu₁ : actual N α p q u₁) (hu₂ : actual N α p q u₂)
    (hint₁ : Integrable (TF046Ann.ρ p q u₁) volume) (hint₂ : Integrable (TF046Ann.ρ p q u₂) volume)
    {Wp : X N → ℝ} (hWp_meas : Measurable Wp) (hWp_pos : ∀ x, 0 < Wp x)
    (hWp_decay : ∀ x, Wp x ≤ Kw * (1 + ‖x‖) ^ (-((N : ℝ) * (p - 1))))
    (hWp_away : ∀ x, TF046M.away (TF046Ann.R N) (δ / 2) x → Wp x ≤ κ')
    (hKa_int : ∀ x, Integrable (fun y => K N α (x - y) * TF046Ann.ρ p q u₁ y) volume)
    (hKb_int : ∀ x, Integrable (fun y => K N α (x - y) * TF046Ann.ρ p q u₂ y) volume)
    (hv_eq : ∀ x, TF046Ann.ρ p q u₁ x - TF046Ann.ρ p q u₂ x =
      Wp x * ∫ y, K N α (x - y) * (TF046Ann.ρ p q u₁ y - TF046Ann.ρ p q u₂ y))
    (hcol_α : ∀ (w : X N → ℝ) (Mw : ℝ), 0 ≤ Mw → Measurable w → (∀ x, 0 ≤ w x) →
      (∀ x, w x ≤ Mw) → (∀ x, w x ≤ Kw * (1 + ‖x‖) ^ (-((N : ℝ) * (p - 1)))) →
      ∀ y : X N, (∫⁻ x, ENNReal.ofReal (K N α (x - y) * w x)) ≤
        ENNReal.ofReal (TF046M.mass N α * Mw + K₁ * α))
    (hcomm_α : ∀ (w : X N → ℝ), Measurable w → (∀ x, 0 ≤ w x) →
      (∀ x, w x ≤ Kw * (1 + ‖x‖) ^ (-((N : ℝ) * (p - 1)))) →
      ∀ y : X N, (∫⁻ x, ENNReal.ofReal (K N α (x - y) * w x *
        |TF046M.cut (TF046Ann.R N) δ x - TF046M.cut (TF046Ann.R N) δ y|)) ≤
        ENNReal.ofReal (K₂ * (1 / δ + 1) * α)) :
    let v : X N → ℝ := fun x => TF046Ann.ρ p q u₁ x - TF046Ann.ρ p q u₂ x
    (∫ x in (collar N δ)ᶜ, |v x|) ≤ (K₂ * (1 / δ + 1) / (1 - κ'')) * α * (∫ x, |v x|) := by
  intro v
  have hαN : α < (N : ℝ) := hαb.trans_le bound_le_N
  have hmass_pos : 0 < TF046M.mass N α := mass_pos_of_lt hN hα hαN
  let a : X N → ℝ := TF046Ann.ρ p q u₁
  let b : X N → ℝ := TF046Ann.ρ p q u₂
  let M : ℝ := ∫ x, |v x|
  have ha_pos : ∀ x, 0 < a x := actual_rho_pos hN hp hp2 hq hu₁
  have hb_pos : ∀ x, 0 < b x := actual_rho_pos hN hp hp2 hq hu₂
  have ha_cont : Continuous a := actual_rho_cont hN hp hp2 hq hu₁
  have hb_cont : Continuous b := actual_rho_cont hN hp hp2 hq hu₂
  have hv_int : Integrable v volume := hint₁.sub hint₂
  have hv_abs_int : Integrable (fun x => |v x|) volume := hv_int.abs
  have hM_nn : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  let χ : X N → ℝ := TF046M.cut (TF046Ann.R N) δ
  have hχ_meas : Measurable χ := by unfold χ TF046M.cut; fun_prop
  have hχ_01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x => TF046M.cut_01 (TF046Ann.R N) δ x
  let Qset : Set (X N) := {x : X N | TF046M.away (TF046Ann.R N) (δ / 2) x}
  have hQset_meas : MeasurableSet Qset := by
    unfold Qset TF046M.away
    exact measurableSet_le measurable_const ((measurable_norm.sub measurable_const).abs)
  let wQ : X N → ℝ := Qset.indicator Wp
  have hwQ_meas : Measurable wQ := hWp_meas.indicator hQset_meas
  have hwQ_nn : ∀ x, 0 ≤ wQ x := fun x => Set.indicator_nonneg (fun y _ => (hWp_pos y).le) x
  have hwQ_decay : ∀ x, wQ x ≤ Kw * (1 + ‖x‖) ^ (-((N : ℝ) * (p - 1))) := fun x => by
    dsimp only [wQ]
    by_cases hx : x ∈ Qset
    · rw [Set.indicator_of_mem hx]; exact hWp_decay x
    · rw [Set.indicator_of_notMem hx]; positivity
  have hwQ_sup : ∀ x, wQ x ≤ κ' := fun x => by
    dsimp only [wQ]
    by_cases hx : x ∈ Qset
    · rw [Set.indicator_of_mem hx]; exact hWp_away x hx
    · rw [Set.indicator_of_notMem hx]; exact hκ'_pos.le
  let f : X N → ℝ := fun x => χ x * v x
  have hf_meas : Measurable f := hχ_meas.mul (ha_cont.sub hb_cont).measurable
  have hf_abs_int : Integrable (fun x => |f x|) volume :=
    hv_abs_int.mono' hf_meas.abs.aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (hχ_01 x).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hχ_01 x).2)
  have hf_pt : ∀ x, ENNReal.ofReal |f x| ≤
      ENNReal.ofReal (wQ x) * (∫⁻ y, ENNReal.ofReal (K N α (x - y) * |f y|)) +
      ENNReal.ofReal (Wp x) * (∫⁻ y, ENNReal.ofReal (K N α (x - y) * |χ x - χ y| * |v y|)) := by
    intro x
    by_cases hx : x ∈ Qset
    · have hwQx : wQ x = Wp x := Set.indicator_of_mem hx Wp
      rw [hwQx]
      have hKab_int : Integrable (fun y => K N α (x - y) * (a y + b y)) volume := by
        have : (fun y => K N α (x - y) * (a y + b y)) =
            (fun y => K N α (x - y) * a y + K N α (x - y) * b y) := by funext y; ring
        rw [this]
        exact (hKa_int x).add (hKb_int x)
      have hKf_int : Integrable (fun y => K N α (x - y) * |f y|) volume :=
        hKab_int.mono' (((TF046S.riesz_meas N α).comp (measurable_const.sub measurable_id)).mul
          hf_meas.abs).aestronglyMeasurable (.of_forall fun y => by
          have hk := TF046S.riesz_pos hα hαN (x - y)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk (abs_nonneg _))]
          have h1 : |f y| ≤ |v y| := by
            simp only [f, abs_mul, abs_of_nonneg (hχ_01 y).1]
            exact mul_le_of_le_one_left (abs_nonneg _) (hχ_01 y).2
          have h2 : |v y| ≤ a y + b y := by
            have := abs_sub (a y) (b y)
            rwa [abs_of_pos (ha_pos y), abs_of_pos (hb_pos y)] at this
          exact mul_le_mul_of_nonneg_left (h1.trans h2) hk)
      have hKcomm_int : Integrable (fun y => K N α (x - y) * |χ x - χ y| * |v y|) volume :=
        hKab_int.mono' ((((TF046S.riesz_meas N α).comp (measurable_const.sub measurable_id)).mul
          (measurable_const.sub hχ_meas).abs).mul (ha_cont.sub hb_cont).abs.measurable).aestronglyMeasurable
          (.of_forall fun y => by
          have hk := TF046S.riesz_pos hα hαN (x - y)
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have hχd : |χ x - χ y| ≤ 1 := by
            obtain ⟨h1, h2⟩ := hχ_01 x
            obtain ⟨h3, h4⟩ := hχ_01 y
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          have h2 : |v y| ≤ a y + b y := by
            have := abs_sub (a y) (b y)
            rwa [abs_of_pos (ha_pos y), abs_of_pos (hb_pos y)] at this
          calc
            K N α (x - y) * |χ x - χ y| * |v y| ≤ K N α (x - y) * 1 * (a y + b y) := by
              rw [mul_one]
              exact mul_le_mul (mul_le_of_le_one_right hk hχd) h2 (abs_nonneg _) hk
            _ = K N α (x - y) * (a y + b y) := by ring)
      have hreal : |f x| ≤ Wp x * (∫ y, K N α (x - y) * |f y|) +
          Wp x * (∫ y, K N α (x - y) * |χ x - χ y| * |v y|) := by
        have hfx : f x = Wp x * ∫ y, K N α (x - y) * (χ x * v y) := by
          dsimp only [f, v]
          rw [hv_eq x]
          have hmul : χ x * (Wp x * ∫ y, K N α (x - y) * (TF046Ann.ρ p q u₁ y - TF046Ann.ρ p q u₂ y)) =
              Wp x * (χ x * ∫ y, K N α (x - y) * (TF046Ann.ρ p q u₁ y - TF046Ann.ρ p q u₂ y)) := by ring
          rw [hmul, ← integral_const_mul]
          congr 1
          apply integral_congr_ae
          filter_upwards with y
          ring
        rw [hfx, abs_mul, abs_of_pos (hWp_pos x), ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (hWp_pos x).le
        have htri : |∫ y, K N α (x - y) * (χ x * v y)| ≤
            ∫ y, (K N α (x - y) * |f y| + K N α (x - y) * |χ x - χ y| * |v y|) := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le (hKf_int.add hKcomm_int) (.of_forall fun y => ?_)
          have hk := TF046S.riesz_pos hα hαN (x - y)
          change ‖K N α (x - y) * (χ x * v y)‖ ≤
            K N α (x - y) * |f y| + K N α (x - y) * |χ x - χ y| * |v y|
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk]
          have hsplit : χ x * v y = f y + (χ x - χ y) * v y := by dsimp only [f]; ring
          have hle : |χ x * v y| ≤ |f y| + |χ x - χ y| * |v y| := by
            rw [hsplit]
            calc
              |f y + (χ x - χ y) * v y| ≤ |f y| + |(χ x - χ y) * v y| := abs_add_le _ _
              _ = |f y| + |χ x - χ y| * |v y| := by rw [abs_mul (χ x - χ y)]
          calc
            K N α (x - y) * |χ x * v y| ≤ K N α (x - y) * (|f y| + |χ x - χ y| * |v y|) :=
              mul_le_mul_of_nonneg_left hle hk
            _ = _ := by ring
        rw [integral_add hKf_int hKcomm_int] at htri
        exact htri
      rw [← ofReal_integral_eq_lintegral_ofReal hKf_int
            (.of_forall fun y => mul_nonneg (TF046S.riesz_pos hα hαN _) (abs_nonneg _)),
          ← ofReal_integral_eq_lintegral_ofReal hKcomm_int
            (.of_forall fun y => by have := TF046S.riesz_pos hα hαN (x - y); positivity),
          ← ENNReal.ofReal_mul (hWp_pos x).le, ← ENNReal.ofReal_mul (hWp_pos x).le,
          ← ENNReal.ofReal_add (mul_nonneg (hWp_pos x).le (integral_nonneg fun _ =>
            mul_nonneg (TF046S.riesz_pos hα hαN _) (abs_nonneg _)))
            (mul_nonneg (hWp_pos x).le (integral_nonneg fun y => by
              have := TF046S.riesz_pos hα hαN (x - y); positivity))]
      exact ENNReal.ofReal_le_ofReal hreal
    · have hχ0 : χ x = 0 := TF046M.cut_zero hδ x hx
      simp only [f, hχ0, zero_mul, abs_zero, ENNReal.ofReal_zero]
      exact zero_le
  have hcolQ := hcol_α wQ κ' hκ'_pos.le hwQ_meas hwQ_nn hwQ_sup hwQ_decay
  have hcommW := hcomm_α Wp hWp_meas (fun x => (hWp_pos x).le) hWp_decay
  have htonQ := lintegral_kernel_operator_le hα hαN hwQ_meas hf_meas.abs hwQ_nn hcolQ
  have htonC := lintegral_comm_operator_le hα hαN hWp_meas (ha_cont.sub hb_cont).abs.measurable
    hχ_meas (fun x => (hWp_pos x).le) hcommW
  have hB1_nn : 0 ≤ TF046M.mass N α * κ' + K₁ * α := by positivity
  have hB2_nn : 0 ≤ K₂ * (1 / δ + 1) * α := by positivity
  have hf_int_nn : 0 ≤ ∫ x, |f x| := integral_nonneg fun _ => abs_nonneg _
  have hf_int_bound : (∫ x, |f x|) ≤ (K₂ * (1 / δ + 1) / (1 - κ'')) * α * M := by
    have hprod_m : Measurable (fun z : X N × X N => ENNReal.ofReal (K N α (z.1 - z.2) * |f z.2|)) :=
      (((TF046S.riesz_meas N α).comp (measurable_fst.sub measurable_snd)).mul
        (hf_meas.abs.comp measurable_snd)).ennreal_ofReal
    have hm1' : Measurable (fun x => ENNReal.ofReal (wQ x) *
        ∫⁻ y, ENNReal.ofReal (K N α (x - y) * |f y|)) :=
      hwQ_meas.ennreal_ofReal.mul hprod_m.lintegral_prod_right'
    have hlin : (∫⁻ x, ENNReal.ofReal |f x|) ≤
        ENNReal.ofReal ((TF046M.mass N α * κ' + K₁ * α) * (∫ x, |f x|) +
          (K₂ * (1 / δ + 1) * α) * M) := by
      calc
        (∫⁻ x, ENNReal.ofReal |f x|)
          ≤ ∫⁻ x, (ENNReal.ofReal (wQ x) * (∫⁻ y, ENNReal.ofReal (K N α (x - y) * |f y|)) +
              ENNReal.ofReal (Wp x) * (∫⁻ y, ENNReal.ofReal (K N α (x - y) * |χ x - χ y| * |v y|))) :=
            lintegral_mono hf_pt
        _ = (∫⁻ x, ENNReal.ofReal (wQ x) * (∫⁻ y, ENNReal.ofReal (K N α (x - y) * |f y|))) +
            (∫⁻ x, ENNReal.ofReal (Wp x) * (∫⁻ y, ENNReal.ofReal (K N α (x - y) * |χ x - χ y| * |v y|))) :=
            lintegral_add_left hm1' _
        _ ≤ ENNReal.ofReal (TF046M.mass N α * κ' + K₁ * α) * (∫⁻ y, ENNReal.ofReal |f y|) +
            ENNReal.ofReal (K₂ * (1 / δ + 1) * α) * (∫⁻ y, ENNReal.ofReal |v y|) :=
            by exact add_le_add htonQ htonC
        _ = ENNReal.ofReal ((TF046M.mass N α * κ' + K₁ * α) * (∫ x, |f x|) +
              (K₂ * (1 / δ + 1) * α) * M) := by
            rw [← ofReal_integral_eq_lintegral_ofReal hf_abs_int (.of_forall fun _ => abs_nonneg _),
              ← ofReal_integral_eq_lintegral_ofReal hv_abs_int (.of_forall fun _ => abs_nonneg _),
              ← ENNReal.ofReal_mul hB1_nn, ← ENNReal.ofReal_mul hB2_nn,
              ← ENNReal.ofReal_add (mul_nonneg hB1_nn hf_int_nn) (mul_nonneg hB2_nn hM_nn)]
    rw [← ofReal_integral_eq_lintegral_ofReal hf_abs_int (.of_forall fun _ => abs_nonneg _)] at hlin
    have hreal : (∫ x, |f x|) ≤ (TF046M.mass N α * κ' + K₁ * α) * (∫ x, |f x|) +
        (K₂ * (1 / δ + 1) * α) * M :=
      (ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg hB1_nn hf_int_nn)
        (mul_nonneg hB2_nn hM_nn))).mp hlin
    have hstep : (1 - κ'') * (∫ x, |f x|) ≤ (K₂ * (1 / δ + 1) * α) * M := by
      have hm := mul_le_mul_of_nonneg_right hcontr hf_int_nn
      linarith only [hreal, hm]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hκ''_lt)]
    linarith only [hstep]
  have hcollar_meas : MeasurableSet (collar N δ) :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have h1 : (∫ x in (collar N δ)ᶜ, |v x|) ≤ ∫ x in (collar N δ)ᶜ, |f x| := by
    refine setIntegral_mono_on hv_abs_int.integrableOn hf_abs_int.integrableOn
      hcollar_meas.compl fun x hx => ?_
    have haway : TF046M.away (TF046Ann.R N) δ x := by
      unfold TF046M.away
      unfold collar at hx
      simp only [mem_compl_iff, mem_ofPred_eq, not_and_or, not_le] at hx
      rcases hx with hlo | hhi
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simp only [f, χ, TF046M.cut_one hδ x haway, one_mul, le_rfl]
  calc
    (∫ x in (collar N δ)ᶜ, |v x|) ≤ ∫ x in (collar N δ)ᶜ, |f x| := h1
    _ ≤ ∫ x, |f x| := setIntegral_le_integral hf_abs_int (.of_forall fun _ => abs_nonneg _)
    _ ≤ (K₂ * (1 / δ + 1) / (1 - κ'')) * α * M := hf_int_bound

/-! ### Part 5: Main Sections 2 & 3 theorem (`collar_sign_masses`) -/

theorem collar_sign_masses {N : ℕ} {p q : ℝ} (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2)
    (hq : 2 * p < q)
    (hcol : ∀ {β Kw : ℝ}, 0 < β → β < (N : ℝ) → 0 < Kw →
      ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ α : ℝ, 0 < α → α ≤ β / 2 →
        ∀ (w : X N → ℝ) (Mw : ℝ), 0 ≤ Mw → Measurable w → (∀ x, 0 ≤ w x) →
          (∀ x, w x ≤ Mw) → (∀ x, w x ≤ Kw * (1 + ‖x‖) ^ (-β)) →
          ∀ y : X N, (∫⁻ x, ENNReal.ofReal (K N α (x - y) * w x)) ≤
            ENNReal.ofReal (TF046M.mass N α * Mw + K₁ * α))
    (hcomm : ∀ {β Kw : ℝ}, 0 < β → β < (N : ℝ) → 0 < Kw →
      ∃ K₂ : ℝ, 0 < K₂ ∧ ∀ α : ℝ, 0 < α → α ≤ β / 2 →
        ∀ δ : ℝ, 0 < δ → ∀ (w : X N → ℝ), Measurable w → (∀ x, 0 ≤ w x) →
          (∀ x, w x ≤ Kw * (1 + ‖x‖) ^ (-β)) →
          ∀ y : X N, (∫⁻ x, ENNReal.ofReal (K N α (x - y) * w x *
            |TF046M.cut (TF046Ann.R N) δ x - TF046M.cut (TF046Ann.R N) δ y|)) ≤
            ENNReal.ofReal (K₂ * (1 / δ + 1) * α)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ δ : ℝ, 0 < δ → δ < TF046Ann.R N / 4 →
      ∃ d_loc : ℝ, 0 < d_loc ∧ d_loc ≤ bound N p ∧
        ∀ α : ℝ, 0 < α → α < d_loc → ∀ u₁ u₂ : X N → ℝ,
          actual N α p q u₁ → actual N α p q u₂ →
          Integrable (TF046Ann.ρ p q u₁) volume → Integrable (TF046Ann.ρ p q u₂) volume →
          let v := fun x => TF046Ann.ρ p q u₁ x - TF046Ann.ρ p q u₂ x
          let vp := fun x => max (v x) 0
          let vm := fun x => max (-v x) 0
          let M := ∫ x, |v x|
          c₀ * M ≤ (∫ x in collar N δ, vp x) ∧ c₀ * M ≤ (∫ x in collar N δ, vm x) := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp0 : 0 < p := by linarith
  have hq2 : 0 < q - 2 := by linarith
  let m : ℝ := 2 / p
  let n : ℝ := q / p
  have hm1 : 1 < m := (lt_div_iff₀ hp0).mpr (by linarith)
  have hm2 : m < 2 := (div_lt_iff₀ hp0).mpr (by linarith)
  have hn2 : 2 < n := (lt_div_iff₀ hp0).mpr hq
  have hn1 : 1 < n := by linarith
  let β : ℝ := (N : ℝ) * (p - 1)
  have hβ0 : 0 < β := mul_pos hNpos (sub_pos.mpr hp)
  have hβN : β < (N : ℝ) := by unfold β; nlinarith only [hNpos, hp2]
  let tmin : ℝ := (q - 2 * p) / (p * (q - 2))
  have htmin : 0 < tmin := div_pos (by linarith) (mul_pos hp0 hq2)
  let CW : ℝ := (1 / 2 * (tmin * (m - 1)))⁻¹
  have hCW : 0 < CW :=
    inv_pos.mpr (mul_pos (by norm_num) (mul_pos htmin (sub_pos.mpr hm1)))
  let Bvol : ℝ := volume.real (Metric.closedBall (0 : X N) 1)
  have hBvol : 0 < Bvol := ENNReal.toReal_pos
    (Metric.measure_closedBall_pos _ _ zero_lt_one).ne' measure_closedBall_lt_top.ne
  let Ctail : ℝ := ((2 : ℝ) ^ N * ((2 : ℝ) ^ m + 1 / Bvol)) ^ (p - 1)
  have hCtail : 0 < Ctail := by unfold Ctail; positivity
  let Kw : ℝ := CW * Ctail
  have hKw : 0 < Kw := mul_pos hCW hCtail
  obtain ⟨K₁, hK₁, hcol_bound⟩ := hcol hβ0 hβN hKw
  obtain ⟨K₂, hK₂, hcomm_bound⟩ := hcomm hβ0 hβN hKw
  let γ : ℝ := (2 - m) / (m - 1)
  have hγ : 0 < γ := div_pos (sub_pos.mpr hm2) (sub_pos.mpr hm1)
  let η : ℝ := min 1 ((1 / (8 * CW)) ^ (1 / γ))
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  have hη_bound : 2 * (CW * η ^ γ) ≤ 1 / 4 := by
    have hle : η ≤ (1 / (8 * CW)) ^ (1 / γ) := min_le_right _ _
    have hpow : η ^ γ ≤ 1 / (8 * CW) := by
      calc
        η ^ γ ≤ ((1 / (8 * CW)) ^ (1 / γ)) ^ γ := Real.rpow_le_rpow hη.le hle hγ.le
        _ = 1 / (8 * CW) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ.ne', Real.rpow_one]
    have hmul := mul_le_mul_of_nonneg_left hpow (mul_nonneg zero_le_two hCW.le)
    have hsimp : 2 * CW * (1 / (8 * CW)) = 1 / 4 := by field_simp [hCW.ne']; ring
    linarith only [hmul, hsimp]
  let Km : ℝ := m * (2 : ℝ) ^ (m - 1)
  have hKm : 0 < Km := by unfold Km; positivity
  let c_sign : ℝ := η / (4 * Km)
  have hc_sign : 0 < c_sign := div_pos hη (by positivity)
  let c₀ : ℝ := c_sign / 2
  have hc₀ : 0 < c₀ := half_pos hc_sign
  obtain ⟨d_mass, hd_mass, hmass_le⟩ :=
    Metric.eventually_nhds_iff.mp ((TF046M.mass_at_zero hN).eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)))
  obtain ⟨d_C, hd_C, _, hC_near⟩ := actual_Cval_tendsto hN hp hp2 hq (by norm_num : (0 : ℝ) < 1 / 2)
  have hRpos := R_pos N
  obtain ⟨d_pk, hd_pk, _, hpk_near⟩ :=
    TF046.concentration N p q hN hp hp2 hq (TF046Ann.R N / 8) (by positivity)
      (show TF046Ann.R N / 8 < TF046Ann.R N / 4 by linarith) (1 / 2) (by norm_num)
  refine ⟨c₀, hc₀, ?_⟩
  intro δ hδ hδR
  let κ0 : ℝ := TF046Ann.κ p q
  have hκ_lt : κ0 < 1 := TF046.kappa_lt hp hq
  have hκ_pos : 0 < κ0 := by
    unfold κ0 TF046Ann.κ
    have : 0 < 2 - 2 / p := sub_pos.mpr ((div_lt_iff₀ hp0).mpr (by linarith))
    have : 0 < q / p - 2 := sub_pos.mpr ((lt_div_iff₀ hp0).mpr hq)
    positivity
  let e_tr : ℝ := (1 - κ0) / 4
  have he_tr : 0 < e_tr := by unfold e_tr; linarith
  let κ' : ℝ := κ0 + e_tr
  have hκ'_lt : κ' < 1 := by unfold κ' e_tr; linarith
  have hκ'_pos : 0 < κ' := by unfold κ'; linarith
  let κ'' : ℝ := (κ' + 1) / 2
  have hκ''_lt : κ'' < 1 := by unfold κ''; linarith
  have hκ'_lt_κ'' : κ' < κ'' := by unfold κ''; linarith
  obtain ⟨d_tr, hd_tr, htr⟩ := TF046Ann.transfer hN hp hp2 hq he_tr
  obtain ⟨d_C2, hd_C2, _, hC2_near⟩ := actual_Cval_tendsto hN hp hp2 hq hd_tr
  obtain ⟨d_conc, hd_conc, _, hconc_near⟩ :=
    TF046.concentration N p q hN hp hp2 hq (δ / 2) (by positivity)
      (show δ / 2 < TF046Ann.R N / 4 by linarith) d_tr hd_tr
  have htend_contr : Tendsto (fun α : ℝ => TF046M.mass N α * κ' + K₁ * α) (𝓝 0) (𝓝 κ') := by
    simpa using ((TF046M.mass_at_zero hN).mul tendsto_const_nhds).add
      (tendsto_const_nhds.mul tendsto_id)
  obtain ⟨d_contr, hd_contr, hcontr_le⟩ :=
    Metric.eventually_nhds_iff.mp (htend_contr.eventually (gt_mem_nhds hκ'_lt_κ''))
  let L_loc : ℝ := K₂ * (1 / δ + 1) / (1 - κ'')
  have hL_loc : 0 < L_loc := div_pos (mul_pos hK₂ (by positivity)) (sub_pos.mpr hκ''_lt)
  let d_loc : ℝ := min (bound N p) (min (β / 2) (min d_mass (min d_C (min d_pk
    (min (1 / (4 * K₁)) (min d_tr (min d_C2 (min d_conc (min d_contr (c₀ / L_loc))))))))))
  have hd_loc_pos : 0 < d_loc := by
    unfold d_loc
    have hbp := bound_pos hN hp
    positivity
  refine ⟨d_loc, hd_loc_pos, min_le_left _ _, ?_⟩
  intro α hα hα_loc u₁ u₂ hu₁ hu₂ hint₁ hint₂
  have hα_b : α < bound N p := lt_of_lt_of_le hα_loc (min_le_left _ _)
  have h1 := lt_of_lt_of_le hα_loc (min_le_right _ _)
  have hα_β2 : α ≤ β / 2 := (lt_of_lt_of_le h1 (min_le_left _ _)).le
  have h2 := lt_of_lt_of_le h1 (min_le_right _ _)
  have hα_mass : α < d_mass := lt_of_lt_of_le h2 (min_le_left _ _)
  have h3 := lt_of_lt_of_le h2 (min_le_right _ _)
  have hα_C : α < d_C := lt_of_lt_of_le h3 (min_le_left _ _)
  have h4 := lt_of_lt_of_le h3 (min_le_right _ _)
  have hα_pk : α < d_pk := lt_of_lt_of_le h4 (min_le_left _ _)
  have h5 := lt_of_lt_of_le h4 (min_le_right _ _)
  have hα_K1 : α < 1 / (4 * K₁) := lt_of_lt_of_le h5 (min_le_left _ _)
  have h6 := lt_of_lt_of_le h5 (min_le_right _ _)
  have hα_tr : α < d_tr := lt_of_lt_of_le h6 (min_le_left _ _)
  have h7 := lt_of_lt_of_le h6 (min_le_right _ _)
  have hα_C2 : α < d_C2 := lt_of_lt_of_le h7 (min_le_left _ _)
  have h8 := lt_of_lt_of_le h7 (min_le_right _ _)
  have hα_conc : α < d_conc := lt_of_lt_of_le h8 (min_le_left _ _)
  have h9 := lt_of_lt_of_le h8 (min_le_right _ _)
  have hα_contr : α < d_contr := lt_of_lt_of_le h9 (min_le_left _ _)
  have hα_Lloc : α < c₀ / L_loc := lt_of_lt_of_le h9 (min_le_right _ _)
  have hαN : α < (N : ℝ) := hα_b.trans_le bound_le_N
  have hαβ : α < β := hα_b.trans_le bound_le_beta
  have hmass2 : TF046M.mass N α ≤ 2 :=
    (hmass_le (show dist α 0 < d_mass by simpa [Real.dist_eq, abs_of_pos hα] using hα_mass)).le
  have hK1α : K₁ * α ≤ 1 / 4 := by
    have := mul_lt_mul_of_pos_left hα_K1 hK₁
    have hsimp : K₁ * (1 / (4 * K₁)) = 1 / 4 := by field_simp [hK₁.ne']
    linarith only [this, hsimp]
  have hcontr : TF046M.mass N α * κ' + K₁ * α ≤ κ'' :=
    (hcontr_le (show dist α 0 < d_contr by simpa [Real.dist_eq, abs_of_pos hα] using hα_contr)).le
  have hLloc_le : L_loc * α ≤ c₀ := by
    have := mul_lt_mul_of_pos_left hα_Lloc hL_loc
    rw [mul_div_cancel₀ _ hL_loc.ne'] at this
    exact this.le
  let a : X N → ℝ := TF046Ann.ρ p q u₁
  let b : X N → ℝ := TF046Ann.ρ p q u₂
  let v : X N → ℝ := fun x => a x - b x
  let vp : X N → ℝ := fun x => max (v x) 0
  let vm : X N → ℝ := fun x => max (-v x) 0
  let M : ℝ := ∫ x, |v x|
  have ha_pos : ∀ x, 0 < a x := actual_rho_pos hN hp hp2 hq hu₁
  have hb_pos : ∀ x, 0 < b x := actual_rho_pos hN hp hp2 hq hu₂
  have ha_cont : Continuous a := actual_rho_cont hN hp hp2 hq hu₁
  have hb_cont : Continuous b := actual_rho_cont hN hp hp2 hq hu₂
  have hv_int : Integrable v volume := hint₁.sub hint₂
  have hv_abs_int : Integrable (fun x => |v x|) volume := hv_int.abs
  have hvp_int : Integrable vp volume := hv_int.pos_part
  have hvm_int : Integrable vm volume := hv_int.neg.pos_part
  have hM_nn : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  have hCeq : Cval N α p q u₁ = Cval N α p q u₂ := actual_Cval_eq hN hp hp2 hq hα hα_b hu₁ hu₂
  let C₀ : ℝ := Cval N α p q u₁
  have hC₀_pos : 0 < C₀ := actual_Cval_pos hN hp hp2 hq hα hα_b hu₁
  have hC₀_half : 1 / 2 ≤ C₀ := by
    have := hC_near α hα hα_C u₁ hu₁
    linarith only [(abs_lt.mp this).1]
  have hC₀_tr : |C₀ - 1| < d_tr := hC2_near α hα hα_C2 u₁ hu₁
  have ha0_le2 : a 0 ≤ 2 := by
    have hpk1 : |a 0 - 1| < 1 / 2 := (hpk_near α hα hα_pk u₁ hu₁).1
    linarith only [(abs_lt.mp hpk1).2]
  have hb0_le2 : b 0 ≤ 2 := by
    have hpk2 : |b 0 - 1| < 1 / 2 := (hpk_near α hα hα_pk u₂ hu₂).1
    linarith only [(abs_lt.mp hpk2).2]
  have ha_le2 : ∀ x, a x ≤ 2 := fun x =>
    (actual_rho_mono hN hp hp2 hq hu₁ (by simp : ‖(0 : X N)‖ ≤ ‖x‖)).trans ha0_le2
  have hb_le2 : ∀ x, b x ≤ 2 := fun x =>
    (actual_rho_mono hN hp hp2 hq hu₂ (by simp : ‖(0 : X N)‖ ≤ ‖x‖)).trans hb0_le2
  let θ0 : ℝ := TF046Ann.θ N p q α
  obtain ⟨_, hθ_lo, hθ_hi⟩ := TF046.theta_range hNpos hp hq hα hαβ
  have hθ_pos : 0 < θ0 := htmin.trans_le hθ_lo
  let S : X N → ℝ := fun x => secVal θ0 m n (a x) (b x)
  let Wp : X N → ℝ := fun x => (C₀ * S x)⁻¹
  have hS_meas : Measurable S := by
    unfold S secVal gFn dgFn
    refine Measurable.ite (measurableSet_eq_fun ha_cont.measurable hb_cont.measurable) ?_ ?_
    · exact (measurable_const.mul (ha_cont.measurable.pow_const (m - 2))).add
        (measurable_const.mul (ha_cont.measurable.pow_const (n - 2)))
    · exact (((measurable_const.mul (ha_cont.measurable.pow_const (m - 1))).add
        (measurable_const.mul (ha_cont.measurable.pow_const (n - 1)))).sub
        ((measurable_const.mul (hb_cont.measurable.pow_const (m - 1))).add
        (measurable_const.mul (hb_cont.measurable.pow_const (n - 1))))).div
        (ha_cont.measurable.sub hb_cont.measurable)
  have hWp_meas : Measurable Wp := (measurable_const.mul hS_meas).inv
  have hS_lower : ∀ x, tmin * (m - 1) * (max (a x) (b x)) ^ (m - 2) ≤ S x := by
    intro x
    have h1 := secVal_lower_max hθ_pos hθ_hi hm1 hm2 hn1 (ha_pos x) (hb_pos x)
    have h2 : tmin * (m - 1) * (max (a x) (b x)) ^ (m - 2) ≤
        θ0 * (m - 1) * (max (a x) (b x)) ^ (m - 2) := by
      have hm1p : 0 ≤ m - 1 := by linarith
      have hrp : 0 ≤ (max (a x) (b x)) ^ (m - 2) :=
        Real.rpow_nonneg (le_max_of_le_left (ha_pos x).le) _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hθ_lo hm1p) hrp
    exact h2.trans h1
  have hS_pos : ∀ x, 0 < S x := fun x => by
    have hm1p : 0 < m - 1 := by linarith
    have hmp : 0 < max (a x) (b x) := lt_max_of_lt_left (ha_pos x)
    exact lt_of_lt_of_le (by positivity) (hS_lower x)
  have hWp_pos : ∀ x, 0 < Wp x := fun x => inv_pos.mpr (mul_pos hC₀_pos (hS_pos x))
  have hWp_max : ∀ x, Wp x ≤ CW * (max (a x) (b x)) ^ (2 - m) := by
    intro x
    have hmp : 0 < max (a x) (b x) := lt_max_of_lt_left (ha_pos x)
    have hm1p : 0 < m - 1 := by linarith
    have hden : 1 / 2 * (tmin * (m - 1)) * (max (a x) (b x)) ^ (m - 2) ≤ C₀ * S x := by
      have h1 : 1 / 2 * (tmin * (m - 1) * (max (a x) (b x)) ^ (m - 2)) ≤ C₀ * S x :=
        mul_le_mul hC₀_half (hS_lower x) (by positivity) hC₀_pos.le
      linarith only [h1]
    calc
      Wp x = (C₀ * S x)⁻¹ := rfl
      _ ≤ (1 / 2 * (tmin * (m - 1)) * (max (a x) (b x)) ^ (m - 2))⁻¹ :=
        inv_anti₀ (by positivity) hden
      _ = CW * (max (a x) (b x)) ^ (2 - m) := by
        unfold CW
        rw [mul_inv, ← Real.rpow_neg hmp.le, show -(m - 2) = 2 - m by ring]
  have hWp_decay : ∀ x, Wp x ≤ Kw * (1 + ‖x‖) ^ (-β) := by
    intro x
    have ha_tail := TF046.rho_tail hp ha_pos (fun y z h => actual_rho_mono hN hp hp2 hq hu₁ h)
      (actual_scale_length_pos hN hp hp2 hq hu₁).2.2.1 ha0_le2 x
    have hb_tail := TF046.rho_tail hp hb_pos (fun y z h => actual_rho_mono hN hp hp2 hq hu₂ h)
      (actual_scale_length_pos hN hp hp2 hq hu₂).2.2.1 hb0_le2 x
    have hmax_tail : (max (a x) (b x)) ^ (2 - m) ≤ Ctail * (1 + ‖x‖) ^ (-β) := by
      rcases le_total (a x) (b x) with hab | hba
      · rw [max_eq_right hab]
        simpa only [m, β, Ctail, Bvol, neg_mul] using hb_tail
      · rw [max_eq_left hba]
        simpa only [m, β, Ctail, Bvol, neg_mul] using ha_tail
    exact (hWp_max x).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hmax_tail hCW.le)
  have hKa_int : ∀ x, Integrable (fun y => K N α (x - y) * a y) volume := by
    intro x
    by_contra hnot
    have h0 : pot N α p q u₁ x = 0 := integral_undef hnot
    have heu := actual_pot_euler hN hp hp2 hq hα hα_b hu₁ x
    rw [h0] at heu
    have hpos : 0 < C₀ * gFn θ0 m n (a x) := by
      have : 0 < a x := ha_pos x
      have h1 : 0 ≤ 1 - θ0 := sub_nonneg.mpr hθ_hi
      unfold gFn; positivity
    exact hpos.ne heu
  have hKb_int : ∀ x, Integrable (fun y => K N α (x - y) * b y) volume := by
    intro x
    by_contra hnot
    have h0 : pot N α p q u₂ x = 0 := integral_undef hnot
    have heu := actual_pot_euler hN hp hp2 hq hα hα_b hu₂ x
    rw [h0] at heu
    have hpos : 0 < Cval N α p q u₂ * gFn θ0 m n (b x) := by
      have : 0 < b x := hb_pos x
      have h1 : 0 ≤ 1 - θ0 := sub_nonneg.mpr hθ_hi
      have hC2p := actual_Cval_pos hN hp hp2 hq hα hα_b hu₂
      unfold gFn; positivity
    exact hpos.ne heu
  have hv_eq : ∀ x, v x = Wp x * ∫ y, K N α (x - y) * v y := by
    intro x
    have hsub : (∫ y, K N α (x - y) * v y) = pot N α p q u₁ x - pot N α p q u₂ x := by
      unfold pot v
      rw [← integral_sub (hKa_int x) (hKb_int x)]
      congr 1; funext y; ring
    rw [hsub, actual_pot_euler hN hp hp2 hq hα hα_b hu₁ x,
      actual_pot_euler hN hp hp2 hq hα hα_b hu₂ x, ← hCeq]
    have hdiff : C₀ * gFn θ0 m n (a x) - C₀ * gFn θ0 m n (b x) = C₀ * S x * v x := by
      have hs := secVal_mul_sub (θ := θ0) (m := m) (n := n) (s := a x) (t := b x)
      calc
        C₀ * gFn θ0 m n (a x) - C₀ * gFn θ0 m n (b x) =
            C₀ * (gFn θ0 m n (a x) - gFn θ0 m n (b x)) := by ring
        _ = C₀ * (S x * v x) := by rw [hs]
        _ = C₀ * S x * v x := by ring
    change v x = (C₀ * S x)⁻¹ * (C₀ * gFn θ0 m n (a x) - C₀ * gFn θ0 m n (b x))
    rw [hdiff, ← mul_assoc, inv_mul_cancel₀ (mul_pos hC₀_pos (hS_pos x)).ne', one_mul]
  have hv_abs_le : ∀ x, |v x| ≤ Wp x * ∫ y, K N α (x - y) * |v y| := by
    intro x
    rw [hv_eq x, abs_mul, abs_of_pos (hWp_pos x)]
    refine mul_le_mul_of_nonneg_left ?_ (hWp_pos x).le
    have h1 := norm_integral_le_integral_norm (μ := volume) (f := fun y => K N α (x - y) * v y)
    refine h1.trans (le_of_eq ?_)
    congr 1; funext y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TF046S.riesz_pos hα hαN (x - y))]
  have hWp_away : ∀ x, TF046M.away (TF046Ann.R N) (δ / 2) x → Wp x ≤ κ' := by
    intro x hx
    obtain ⟨ξ, hmin, hmax, hsec⟩ := secVal_eq_dgFn (θ := θ0) (m := m) (n := n) (ha_pos x) (hb_pos x)
    have hξ_pos : 0 < ξ := (lt_min (ha_pos x) (hb_pos x)).trans_le hmin
    have hWp_eq : Wp x = TF046Ann.W N p q α C₀ ξ := by
      unfold Wp S TF046Ann.W; rw [hsec]; rfl
    rw [hWp_eq]
    have htr_x := htr α C₀ ξ (by simpa [abs_of_pos hα] using hα_tr) hC₀_tr hξ_pos
    have hconc1 := hconc_near α hα hα_conc u₁ hu₁
    have hconc2 := hconc_near α hα hα_conc u₂ hu₂
    change δ / 2 ≤ |‖x‖ - TF046Ann.R N| at hx
    rcases le_abs.mp hx with hfar | hnear
    · have hx_far : TF046Ann.R N + δ / 2 ≤ ‖x‖ := by linarith
      have ha_s : |a x| < d_tr := (hconc1.2.2 x hx_far).1
      have hb_s : |b x| < d_tr := (hconc2.2.2 x hx_far).1
      have hξ_s : |ξ| < d_tr := by
        rw [abs_of_pos hξ_pos]
        have ha_lt : a x < d_tr := by rwa [abs_of_pos (ha_pos x)] at ha_s
        have hb_lt : b x < d_tr := by rwa [abs_of_pos (hb_pos x)] at hb_s
        exact lt_of_le_of_lt hmax (max_lt ha_lt hb_lt)
      have hW_le := (abs_lt.mp (htr_x.2 hξ_s)).2
      unfold κ'; linarith only [hW_le, hκ_pos]
    · have hx_in : ‖x‖ ≤ TF046Ann.R N - δ / 2 := by linarith
      have ha_s : |a x - 1| < d_tr := (hconc1.2.1 x hx_in).1
      have hb_s : |b x - 1| < d_tr := (hconc2.2.1 x hx_in).1
      have hξ_s : |ξ - 1| < d_tr := by
        rw [abs_lt] at ha_s hb_s ⊢
        constructor
        · have : 1 - d_tr < min (a x) (b x) := lt_min (by linarith) (by linarith)
          linarith only [this, hmin]
        · have : max (a x) (b x) < 1 + d_tr := max_lt (by linarith) (by linarith)
          linarith only [this, hmax]
      have hW_le := (abs_lt.mp (htr_x.1 hξ_s)).2
      unfold κ'; linarith only [hW_le]
  obtain ⟨hvp_global, hvm_global⟩ := global_sign_masses_step hN hp hp2 hq hα hα_b
    hCW hKw hK₁ hη hmass2 hK1α hη_bound hu₁ hu₂ hint₁ hint₂ ha_le2 hb_le2
    hWp_meas hWp_pos hWp_max hWp_decay hKa_int hKb_int hv_abs_le
    (hcol_bound α hα hα_β2)
  have hcompl_raw := off_collar_localization_step hN hp hp2 hq hα hα_b hδ
    hKw hK₁ hK₂ hκ'_pos hκ''_lt hcontr hu₁ hu₂ hint₁ hint₂
    hWp_meas hWp_pos hWp_decay hWp_away hKa_int hKb_int hv_eq
    (hcol_bound α hα hα_β2) (hcomm_bound α hα hα_β2 δ hδ)
  have hcompl_le : (∫ x in (collar N δ)ᶜ, |v x|) ≤ c₀ * M :=
    hcompl_raw.trans (mul_le_mul_of_nonneg_right hLloc_le hM_nn)
  have hcollar_meas : MeasurableSet (collar N δ) :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  constructor
  · have hsp : (∫ x in collar N δ, vp x) + (∫ x in (collar N δ)ᶜ, vp x) = ∫ x, vp x :=
      integral_add_compl hcollar_meas hvp_int
    have hle : (∫ x in (collar N δ)ᶜ, vp x) ≤ ∫ x in (collar N δ)ᶜ, |v x| :=
      setIntegral_mono_on hvp_int.integrableOn hv_abs_int.integrableOn hcollar_meas.compl
        fun x _ => max_le (le_abs_self _) (abs_nonneg _)
    change c₀ * M ≤ _
    unfold c₀ c_sign at *
    linarith only [hsp, hle, hcompl_le, hvp_global]
  · have hsp : (∫ x in collar N δ, vm x) + (∫ x in (collar N δ)ᶜ, vm x) = ∫ x, vm x :=
      integral_add_compl hcollar_meas hvm_int
    have hle : (∫ x in (collar N δ)ᶜ, vm x) ≤ ∫ x in (collar N δ)ᶜ, |v x| :=
      setIntegral_mono_on hvm_int.integrableOn hv_abs_int.integrableOn hcollar_meas.compl
        fun x _ => max_le (neg_le_abs _) (abs_nonneg _)
    change c₀ * M ≤ _
    unfold c₀ c_sign at *
    linarith only [hsp, hle, hcompl_le, hvm_global]

end TF049
end
