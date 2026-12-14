import Conjectures.Tfc.Tf048SmoothTests.Reduction

open MeasureTheory Set Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TF049
open scoped ENNReal

noncomputable section
namespace TF048Smooth

/-! ### Part 1: Elementary helpers and nonnegative Tonelli bounds in ℝ≥0∞ -/

private lemma mass_pos_of_lt {N : ℕ} {α : ℝ} (hN : 2 ≤ N) (hα : 0 < α) (hαN : α < (N : ℝ)) :
    0 < TF046M.mass N α := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  unfold TF046M.mass
  have h1 := Real.Gamma_pos_of_pos (show 0 < ((N : ℝ) - α) / 2 by linarith)
  have h2 := Real.Gamma_pos_of_pos (show 0 < (N : ℝ) / 2 by positivity)
  have h3 := Real.Gamma_pos_of_pos (show 0 < α / 2 + 1 by positivity)
  positivity

private lemma lintegral_kernel_operator_le {N : ℕ} {α B : ℝ}
    (hα : 0 < α) (hαN : α < (N : ℝ))
    {w f : X N → ℝ} (hwm : Measurable w) (hfm : AEMeasurable f volume)
    (hwnn : ∀ x, 0 ≤ w x)
    (hcol : ∀ y : X N, (∫⁻ x, ENNReal.ofReal (K N α (x - y) * w x)) ≤ ENNReal.ofReal B) :
    (∫⁻ x, ENNReal.ofReal (w x) * (∫⁻ y, ENNReal.ofReal (K N α (x - y) * f y))) ≤
      ENNReal.ofReal B * ∫⁻ y, ENNReal.ofReal (f y) := by
  have hKm : Measurable (fun p : X N × X N => K N α (p.1 - p.2)) :=
    (TF046S.riesz_meas N α).comp (measurable_fst.sub measurable_snd)
  have hFmeas : AEMeasurable (fun p : X N × X N =>
      ENNReal.ofReal (K N α (p.1 - p.2) * w p.1) * ENNReal.ofReal (f p.2))
      (volume.prod volume) :=
    ((hKm.mul (hwm.comp measurable_fst)).ennreal_ofReal.aemeasurable).mul
      ((hfm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).ennreal_ofReal)
  have hlhs : (∫⁻ x, ENNReal.ofReal (w x) * (∫⁻ y, ENNReal.ofReal (K N α (x - y) * f y))) =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (K N α (x - y) * w x) * ENNReal.ofReal (f y) := by
    refine lintegral_congr fun x => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y => ?_
    have hk : 0 ≤ K N α (x - y) := TF046S.riesz_pos hα hαN (x - y)
    rw [← ENNReal.ofReal_mul (hwnn x), ← ENNReal.ofReal_mul (mul_nonneg hk (hwnn x))]
    congr 1
    ring
  rw [hlhs, lintegral_lintegral_swap hFmeas]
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
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private lemma lintegral_comm_operator_le {N : ℕ} {α B : ℝ}
    (hα : 0 < α) (hαN : α < (N : ℝ))
    {w f χ : X N → ℝ} (hwm : Measurable w) (hfm : AEMeasurable f volume) (hχm : Measurable χ)
    (hwnn : ∀ x, 0 ≤ w x)
    (hcomm : ∀ y : X N, (∫⁻ x, ENNReal.ofReal (K N α (x - y) * w x * |χ x - χ y|)) ≤
      ENNReal.ofReal B) :
    (∫⁻ x, ENNReal.ofReal (w x) * (∫⁻ y, ENNReal.ofReal (K N α (x - y) * |χ x - χ y| * f y))) ≤
      ENNReal.ofReal B * ∫⁻ y, ENNReal.ofReal (f y) := by
  have hKm : Measurable (fun p : X N × X N => K N α (p.1 - p.2)) :=
    (TF046S.riesz_meas N α).comp (measurable_fst.sub measurable_snd)
  have hχdiff : Measurable (fun p : X N × X N => |χ p.1 - χ p.2|) :=
    ((hχm.comp measurable_fst).sub (hχm.comp measurable_snd)).abs
  have hFmeas : AEMeasurable (fun p : X N × X N =>
      ENNReal.ofReal (K N α (p.1 - p.2) * w p.1 * |χ p.1 - χ p.2|) * ENNReal.ofReal (f p.2))
      (volume.prod volume) :=
    ((((hKm.mul (hwm.comp measurable_fst)).mul hχdiff).ennreal_ofReal).aemeasurable).mul
      ((hfm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).ennreal_ofReal)
  have hlhs : (∫⁻ x, ENNReal.ofReal (w x) *
      (∫⁻ y, ENNReal.ofReal (K N α (x - y) * |χ x - χ y| * f y))) =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (K N α (x - y) * w x * |χ x - χ y|) * ENNReal.ofReal (f y) := by
    refine lintegral_congr fun x => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y => ?_
    have hk : 0 ≤ K N α (x - y) := TF046S.riesz_pos hα hαN (x - y)
    have hd : 0 ≤ |χ x - χ y| := abs_nonneg _
    have hkw : 0 ≤ K N α (x - y) * w x * |χ x - χ y| := mul_nonneg (mul_nonneg hk (hwnn x)) hd
    rw [← ENNReal.ofReal_mul (hwnn x), ← ENNReal.ofReal_mul hkw]
    congr 1
    ring
  rw [hlhs, lintegral_lintegral_swap hFmeas]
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
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-! ### Part 2: Global sign mass lower bound -/

private lemma global_sign_masses_step {N : ℕ} {α CW Kw K₁ η : ℝ}
    (hN : 2 ≤ N) (hα : 0 < α) (hαb : α < bound N (4 / 3))
    (hCW : 0 < CW) (hKw : 0 < Kw) (hK₁ : 0 < K₁) (hη : 0 < η)
    (hmass2 : TF046M.mass N α ≤ 2) (hK1α : K₁ * α ≤ 1 / 4)
    (hη_bound : 2 * (4 * CW * η) ≤ 1 / 4)
    {u : X N → ℝ} (hu : actual N α (4 / 3) 4 u)
    (hρ_le2 : ∀ x, TF046Ann.ρ (4 / 3) 4 u x ≤ 2)
    (hW_rho : ∀ x, Wnorm N α (4 / 3) 4 u x ≤ CW * (TF046Ann.ρ (4 / 3) 4 u x) ^ ((1 : ℝ) / 2))
    (hW_decay : ∀ x, Wnorm N α (4 / 3) 4 u x ≤ Kw * (1 + ‖x‖) ^ (-((N : ℝ) * ((4 / 3 : ℝ) - 1))))
    {v : X N → ℝ} (hv_int : Integrable v volume)
    (hv_eq : ∀ᵐ x ∂volume, v x = Wnorm N α (4 / 3) 4 u x * ∫ y : X N, K N α (x - y) * v y)
    (hv_orth : (∫ x : X N,
      (TF046Ann.θ N (4 / 3) 4 α * ((1 : ℝ) / 2) * (TF046Ann.ρ (4 / 3) 4 u x) ^ ((1 : ℝ) / 2) +
        (1 - TF046Ann.θ N (4 / 3) 4 α) * 2 * (TF046Ann.ρ (4 / 3) 4 u x) ^ (2 : ℝ)) * v x) = 0)
    (hcol_α : ∀ (w : X N → ℝ) (Mw : ℝ), 0 ≤ Mw → Measurable w → (∀ x, 0 ≤ w x) →
      (∀ x, w x ≤ Mw) → (∀ x, w x ≤ Kw * (1 + ‖x‖) ^ (-((N : ℝ) * ((4 / 3 : ℝ) - 1)))) →
      ∀ y : X N, (∫⁻ x, ENNReal.ofReal (K N α (x - y) * w x)) ≤
        ENNReal.ofReal (TF046M.mass N α * Mw + K₁ * α)) :
    (η / 36) * (∫ x, |v x|) ≤ (∫ x, max (v x) 0) ∧
    (η / 36) * (∫ x, |v x|) ≤ (∫ x, max (-v x) 0) := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp : (1 : ℝ) < 4 / 3 := by norm_num
  have hp2 : (4 / 3 : ℝ) < 2 := by norm_num
  have hq : 2 * (4 / 3 : ℝ) < 4 := by norm_num
  have hαN : α < (N : ℝ) := hαb.trans_le bound_le_N
  have hαβ : α < (N : ℝ) * ((4 / 3 : ℝ) - 1) := hαb.trans_le bound_le_beta
  have hmass_pos : 0 < TF046M.mass N α := mass_pos_of_lt hN hα hαN
  obtain ⟨_, hθ_lo_raw, hθ_hi⟩ := TF046.theta_range hNpos hp hq hα hαβ
  change (4 - 2 * (4 / 3 : ℝ)) / ((4 / 3 : ℝ) * (4 - 2)) ≤ TF046Ann.θ N (4 / 3) 4 α at hθ_lo_raw
  change TF046Ann.θ N (4 / 3) 4 α ≤ 1 at hθ_hi
  have hθ_lo : (1 : ℝ) / 2 ≤ TF046Ann.θ N (4 / 3) 4 α := by
    have hval : ((4 : ℝ) - 2 * (4 / 3)) / ((4 / 3) * (4 - 2)) = 1 / 2 := by norm_num
    linarith only [hθ_lo_raw, hval]
  let ρf : X N → ℝ := TF046Ann.ρ (4 / 3) 4 u
  let W : X N → ℝ := Wnorm N α (4 / 3) 4 u
  let vp : X N → ℝ := fun x => max (v x) 0
  let vm : X N → ℝ := fun x => max (-v x) 0
  let M : ℝ := ∫ x, |v x|
  have hρ_pos : ∀ x, 0 < ρf x := actual_rho_pos hN hp hp2 hq hu
  have hρ_cont : Continuous ρf := actual_rho_cont hN hp hp2 hq hu
  have hW_pos : ∀ x, 0 < W x := Wnorm_pos hN hp hp2 hq hα hαb hu
  have hW_meas : Measurable W := (Wnorm_continuous hN hp hp2 hq hα hαb hu).measurable
  have hv_abs_int : Integrable (fun x => |v x|) volume := hv_int.abs
  have hvp_int : Integrable vp volume := hv_int.pos_part
  have hvm_int : Integrable vm volume := hv_int.neg.pos_part
  have hM_nn : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  let Am : X N → ℝ := fun x =>
    TF046Ann.θ N (4 / 3) 4 α * ((1 : ℝ) / 2) * (ρf x) ^ ((1 : ℝ) / 2) +
      (1 - TF046Ann.θ N (4 / 3) 4 α) * 2 * (ρf x) ^ (2 : ℝ)
  have hAm_meas : Measurable Am :=
    (measurable_const.mul (hρ_cont.measurable.pow_const ((1 : ℝ) / 2))).add
      (measurable_const.mul (hρ_cont.measurable.pow_const (2 : ℝ)))
  have hAm_ge : ∀ x, (1 / 4 : ℝ) * (ρf x) ^ ((1 : ℝ) / 2) ≤ Am x := fun x => by
    dsimp only [Am]
    have h1 : (1 / 4 : ℝ) * (ρf x) ^ ((1 : ℝ) / 2) ≤
        TF046Ann.θ N (4 / 3) 4 α * ((1 : ℝ) / 2) * (ρf x) ^ ((1 : ℝ) / 2) := by
      have hrp : 0 ≤ (ρf x) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg (hρ_pos x).le _
      nlinarith [hθ_lo, hrp]
    have h2 : 0 ≤ (1 - TF046Ann.θ N (4 / 3) 4 α) * 2 * (ρf x) ^ (2 : ℝ) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hθ_hi) (by norm_num))
        (Real.rpow_nonneg (hρ_pos x).le _)
    linarith
  have hAm_nn : ∀ x, 0 ≤ Am x := fun x =>
    (mul_nonneg (by norm_num) (Real.rpow_nonneg (hρ_pos x).le _)).trans (hAm_ge x)
  have hAm_le : ∀ x, Am x ≤ 9 := fun x => by
    dsimp only [Am]
    have hρ2 : ρf x ≤ 2 := hρ_le2 x
    have h1 : (ρf x) ^ ((1 : ℝ) / 2) ≤ 2 := by
      calc (ρf x) ^ ((1 : ℝ) / 2) ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow (hρ_pos x).le hρ2 (by norm_num)
        _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have h2 : (ρf x) ^ (2 : ℝ) ≤ 4 := by
      calc (ρf x) ^ (2 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow (hρ_pos x).le hρ2 (by norm_num)
        _ = 4 := by norm_num
    have hθ_nn : 0 ≤ TF046Ann.θ N (4 / 3) 4 α := by linarith only [hθ_lo]
    have h1mθ_le : 1 - TF046Ann.θ N (4 / 3) 4 α ≤ 1 := by linarith only [hθ_nn]
    have ht1 : TF046Ann.θ N (4 / 3) 4 α * ((1 : ℝ) / 2) * (ρf x) ^ ((1 : ℝ) / 2) ≤ 1 := by
      calc TF046Ann.θ N (4 / 3) 4 α * ((1 : ℝ) / 2) * (ρf x) ^ ((1 : ℝ) / 2)
          ≤ 1 * ((1 : ℝ) / 2) * 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hθ_hi (by norm_num)) h1
              (Real.rpow_nonneg (hρ_pos x).le _) (by norm_num)
        _ = 1 := by norm_num
    have ht2 : (1 - TF046Ann.θ N (4 / 3) 4 α) * 2 * (ρf x) ^ (2 : ℝ) ≤ 8 := by
      calc (1 - TF046Ann.θ N (4 / 3) 4 α) * 2 * (ρf x) ^ (2 : ℝ)
          ≤ 1 * 2 * 4 :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1mθ_le (by norm_num)) h2
              (Real.rpow_nonneg (hρ_pos x).le _) (by norm_num)
        _ = 8 := by norm_num
    linarith only [ht1, ht2]
  let Eη : Set (X N) := {x : X N | Am x ≤ η}
  have hEη_meas : MeasurableSet Eη := measurableSet_le hAm_meas measurable_const
  let wE : X N → ℝ := Eη.indicator W
  have hwE_meas : Measurable wE := hW_meas.indicator hEη_meas
  have hwE_nn : ∀ x, 0 ≤ wE x := fun x => Set.indicator_nonneg (fun y _ => (hW_pos y).le) x
  have hwE_decay : ∀ x, wE x ≤ Kw * (1 + ‖x‖) ^ (-((N : ℝ) * ((4 / 3 : ℝ) - 1))) := fun x => by
    dsimp only [wE]
    by_cases hx : x ∈ Eη
    · rw [Set.indicator_of_mem hx]; exact hW_decay x
    · rw [Set.indicator_of_notMem hx]; positivity
  have hwE_sup : ∀ x, wE x ≤ 4 * CW * η := fun x => by
    dsimp only [wE]
    by_cases hx : x ∈ Eη
    · rw [Set.indicator_of_mem hx]
      have h1 : (1 / 4 : ℝ) * (ρf x) ^ ((1 : ℝ) / 2) ≤ η := (hAm_ge x).trans hx
      have h2 : (ρf x) ^ ((1 : ℝ) / 2) ≤ 4 * η := by linarith
      calc W x ≤ CW * (ρf x) ^ ((1 : ℝ) / 2) := hW_rho x
        _ ≤ CW * (4 * η) := mul_le_mul_of_nonneg_left h2 hCW.le
        _ = 4 * CW * η := by ring
    · rw [Set.indicator_of_notMem hx]; positivity
  have hB_nn : 0 ≤ TF046M.mass N α * (4 * CW * η) + K₁ * α := by positivity
  have hEη_int_le : (∫ x in Eη, |v x|) ≤ (1 / 2) * M := by
    have hcolE := hcol_α wE (4 * CW * η) (by positivity) hwE_meas hwE_nn hwE_sup hwE_decay
    have hton := lintegral_kernel_operator_le hα hαN hwE_meas
      hv_abs_int.aemeasurable hwE_nn hcolE
    have hpt : ∀ᵐ x ∂volume, ENNReal.ofReal (Eη.indicator (fun z => |v z|) x) ≤
        ENNReal.ofReal (wE x) * (∫⁻ y, ENNReal.ofReal (K N α (x - y) * |v y|)) := by
      filter_upwards [hv_eq] with x hx_eq
      by_cases hx : x ∈ Eη
      · rw [Set.indicator_of_mem hx]
        have h1 : wE x = W x := Set.indicator_of_mem hx W
        rw [h1]
        by_cases hInt : Integrable (fun y => K N α (x - y) * v y) volume
        · have hKv_abs_int : Integrable (fun y => K N α (x - y) * |v y|) volume := by
            have hnorm := hInt.norm
            refine hnorm.congr (.of_forall fun y => ?_)
            dsimp only
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TF046S.riesz_pos hα hαN (x - y))]
          have hv_abs_le : |v x| ≤ W x * ∫ y, K N α (x - y) * |v y| := by
            rw [hx_eq, abs_mul, abs_of_pos (hW_pos x)]
            refine mul_le_mul_of_nonneg_left ?_ (hW_pos x).le
            have htri := norm_integral_le_integral_norm (μ := volume)
              (f := fun y => K N α (x - y) * v y)
            refine htri.trans (le_of_eq ?_)
            congr 1; funext y
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TF046S.riesz_pos hα hαN (x - y))]
          rw [← ofReal_integral_eq_lintegral_ofReal hKv_abs_int
              (.of_forall fun y => mul_nonneg (TF046S.riesz_pos hα hαN _) (abs_nonneg _)),
            ← ENNReal.ofReal_mul (hW_pos x).le]
          exact ENNReal.ofReal_le_ofReal hv_abs_le
        · have h0 : ∫ y : X N, K N α (x - y) * v y = 0 := integral_undef hInt
          rw [hx_eq, h0, mul_zero, abs_zero, ENNReal.ofReal_zero]
          exact zero_le
      · rw [Set.indicator_of_notMem hx, ENNReal.ofReal_zero]; exact zero_le
    have hlin : ∫⁻ x, ENNReal.ofReal (Eη.indicator (fun z => |v z|) x) ≤
        ENNReal.ofReal ((TF046M.mass N α * (4 * CW * η) + K₁ * α) * M) := by
      calc
        ∫⁻ x, ENNReal.ofReal (Eη.indicator (fun z => |v z|) x)
          ≤ ∫⁻ x, ENNReal.ofReal (wE x) * (∫⁻ y, ENNReal.ofReal (K N α (x - y) * |v y|)) :=
            lintegral_mono_ae hpt
        _ ≤ ENNReal.ofReal (TF046M.mass N α * (4 * CW * η) + K₁ * α) *
            ∫⁻ y, ENNReal.ofReal |v y| := hton
        _ = ENNReal.ofReal ((TF046M.mass N α * (4 * CW * η) + K₁ * α) * M) := by
            rw [← ofReal_integral_eq_lintegral_ofReal hv_abs_int (.of_forall fun _ => abs_nonneg _),
              ← ENNReal.ofReal_mul hB_nn]
    have hsub : Integrable (Eη.indicator (fun z => |v z|)) volume :=
      hv_abs_int.indicator hEη_meas
    rw [← ofReal_integral_eq_lintegral_ofReal hsub
      (.of_forall fun x => Set.indicator_nonneg (fun _ _ => abs_nonneg _) x)] at hlin
    rw [integral_indicator hEη_meas] at hlin
    have hreal : (∫ x in Eη, |v x|) ≤ (TF046M.mass N α * (4 * CW * η) + K₁ * α) * M :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB_nn hM_nn)).mp hlin
    have hcoeff : TF046M.mass N α * (4 * CW * η) + K₁ * α ≤ 1 / 2 := by
      have hm_mul : TF046M.mass N α * (4 * CW * η) ≤ 2 * (4 * CW * η) :=
        mul_le_mul_of_nonneg_right hmass2 (by positivity)
      linarith only [hm_mul, hη_bound, hK1α]
    exact hreal.trans (mul_le_mul_of_nonneg_right hcoeff hM_nn)
  have hAm_abs_int : Integrable (fun x => Am x * |v x|) volume :=
    (hv_abs_int.const_mul 9).mono' (hAm_meas.aestronglyMeasurable.mul hv_abs_int.aestronglyMeasurable)
      (.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hAm_nn x) (abs_nonneg _))]
        exact mul_le_mul_of_nonneg_right (hAm_le x) (abs_nonneg _))
  have hAm_vp_int : Integrable (fun x => Am x * vp x) volume :=
    (hvp_int.const_mul 9).mono' (hAm_meas.aestronglyMeasurable.mul hvp_int.aestronglyMeasurable)
      (.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hAm_nn x) (le_max_right _ _))]
        exact mul_le_mul_of_nonneg_right (hAm_le x) (le_max_right _ _))
  have hAm_vm_int : Integrable (fun x => Am x * vm x) volume :=
    (hvm_int.const_mul 9).mono' (hAm_meas.aestronglyMeasurable.mul hvm_int.aestronglyMeasurable)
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
    have hpt : (fun x => Am x * v x) = (fun x => Am x * vp x - Am x * vm x) := by
      funext x
      have hv_split : v x = vp x - vm x := by
        unfold vp vm; rcases le_total (v x) 0 with h | h
        · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
        · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
      rw [hv_split]; ring
    have hzero : (∫ x, Am x * vp x) - (∫ x, Am x * vm x) = 0 := by
      rw [← integral_sub hAm_vp_int hAm_vm_int, ← hpt]
      exact hv_orth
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
    have h2 : (∫ x, Am x * vp x) ≤ 9 * ∫ x, vp x := by
      rw [← integral_const_mul]
      exact integral_mono hAm_vp_int (hvp_int.const_mul 9) fun x =>
        mul_le_mul_of_nonneg_right (hAm_le x) (le_max_right _ _)
    linarith only [h1, h2]
  · have h1 : (η / 4) * M ≤ ∫ x, Am x * vm x := by linarith only [hAm_abs_ge, hAm_bal, hAm_sum]
    have h2 : (∫ x, Am x * vm x) ≤ 9 * ∫ x, vm x := by
      rw [← integral_const_mul]
      exact integral_mono hAm_vm_int (hvm_int.const_mul 9) fun x =>
        mul_le_mul_of_nonneg_right (hAm_le x) (le_max_right _ _)
    linarith only [h1, h2]

/-! ### Part 3: Off-collar localization bound -/

private lemma off_collar_localization_step {N : ℕ} {α δ Kw K₁ K₂ κ' κ'' : ℝ}
    (hN : 2 ≤ N) (hα : 0 < α) (hαb : α < bound N (4 / 3)) (hδ : 0 < δ)
    (hKw : 0 < Kw) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hκ'_pos : 0 < κ') (hκ''_lt : κ'' < 1)
    (hcontr : TF046M.mass N α * κ' + K₁ * α ≤ κ'')
    {u : X N → ℝ} (hu : actual N α (4 / 3) 4 u)
    (hW_decay : ∀ x, Wnorm N α (4 / 3) 4 u x ≤ Kw * (1 + ‖x‖) ^ (-((N : ℝ) * ((4 / 3 : ℝ) - 1))))
    (hW_away : ∀ x, TF046M.away (TF046Ann.R N) (δ / 2) x → Wnorm N α (4 / 3) 4 u x ≤ κ')
    {v : X N → ℝ} (hv_int : Integrable v volume)
    (hv_eq : ∀ᵐ x ∂volume, v x = Wnorm N α (4 / 3) 4 u x * ∫ y : X N, K N α (x - y) * v y)
    (hcol_α : ∀ (w : X N → ℝ) (Mw : ℝ), 0 ≤ Mw → Measurable w → (∀ x, 0 ≤ w x) →
      (∀ x, w x ≤ Mw) → (∀ x, w x ≤ Kw * (1 + ‖x‖) ^ (-((N : ℝ) * ((4 / 3 : ℝ) - 1)))) →
      ∀ y : X N, (∫⁻ x, ENNReal.ofReal (K N α (x - y) * w x)) ≤
        ENNReal.ofReal (TF046M.mass N α * Mw + K₁ * α))
    (hcomm_α : ∀ (w : X N → ℝ), Measurable w → (∀ x, 0 ≤ w x) →
      (∀ x, w x ≤ Kw * (1 + ‖x‖) ^ (-((N : ℝ) * ((4 / 3 : ℝ) - 1)))) →
      ∀ y : X N, (∫⁻ x, ENNReal.ofReal (K N α (x - y) * w x *
        |TF046M.cut (TF046Ann.R N) δ x - TF046M.cut (TF046Ann.R N) δ y|)) ≤
        ENNReal.ofReal (K₂ * (1 / δ + 1) * α)) :
    (∫ x in (collar N δ)ᶜ, |v x|) ≤ (K₂ * (1 / δ + 1) / (1 - κ'')) * α * (∫ x, |v x|) := by
  have hp : (1 : ℝ) < 4 / 3 := by norm_num
  have hp2 : (4 / 3 : ℝ) < 2 := by norm_num
  have hq : 2 * (4 / 3 : ℝ) < 4 := by norm_num
  have hαN : α < (N : ℝ) := hαb.trans_le bound_le_N
  have hmass_pos : 0 < TF046M.mass N α := mass_pos_of_lt hN hα hαN
  let W : X N → ℝ := Wnorm N α (4 / 3) 4 u
  have hW_pos : ∀ x, 0 < W x := Wnorm_pos hN hp hp2 hq hα hαb hu
  have hW_meas : Measurable W := (Wnorm_continuous hN hp hp2 hq hα hαb hu).measurable
  let M : ℝ := ∫ x, |v x|
  have hv_abs_int : Integrable (fun x => |v x|) volume := hv_int.abs
  have hM_nn : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  let χ : X N → ℝ := TF046M.cut (TF046Ann.R N) δ
  have hχ_meas : Measurable χ := by unfold χ TF046M.cut; fun_prop
  have hχ_01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x => TF046M.cut_01 (TF046Ann.R N) δ x
  let Qset : Set (X N) := {x : X N | TF046M.away (TF046Ann.R N) (δ / 2) x}
  have hQset_meas : MeasurableSet Qset := by
    unfold Qset TF046M.away
    exact measurableSet_le measurable_const ((measurable_norm.sub measurable_const).abs)
  let wQ : X N → ℝ := Qset.indicator W
  have hwQ_meas : Measurable wQ := hW_meas.indicator hQset_meas
  have hwQ_nn : ∀ x, 0 ≤ wQ x := fun x => Set.indicator_nonneg (fun y _ => (hW_pos y).le) x
  have hwQ_decay : ∀ x, wQ x ≤ Kw * (1 + ‖x‖) ^ (-((N : ℝ) * ((4 / 3 : ℝ) - 1))) := fun x => by
    dsimp only [wQ]
    by_cases hx : x ∈ Qset
    · rw [Set.indicator_of_mem hx]; exact hW_decay x
    · rw [Set.indicator_of_notMem hx]; positivity
  have hwQ_sup : ∀ x, wQ x ≤ κ' := fun x => by
    dsimp only [wQ]
    by_cases hx : x ∈ Qset
    · rw [Set.indicator_of_mem hx]; exact hW_away x hx
    · rw [Set.indicator_of_notMem hx]; exact hκ'_pos.le
  let f : X N → ℝ := fun x => χ x * v x
  have hf_aem : AEStronglyMeasurable f volume :=
    hχ_meas.aestronglyMeasurable.mul hv_int.aestronglyMeasurable
  have hf_abs_int : Integrable (fun x => |f x|) volume :=
    hv_abs_int.mono' (continuous_abs.comp_aestronglyMeasurable hf_aem) (.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (hχ_01 x).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hχ_01 x).2)
  have hf_pt : ∀ᵐ x ∂volume, ENNReal.ofReal |f x| ≤
      ENNReal.ofReal (wQ x) * (∫⁻ y, ENNReal.ofReal (K N α (x - y) * |f y|)) +
      ENNReal.ofReal (W x) * (∫⁻ y, ENNReal.ofReal (K N α (x - y) * |χ x - χ y| * |v y|)) := by
    filter_upwards [hv_eq] with x hx_eq
    by_cases hx : x ∈ Qset
    · have hwQx : wQ x = W x := Set.indicator_of_mem hx W
      rw [hwQx]
      by_cases hInt : Integrable (fun y => K N α (x - y) * v y) volume
      · have hKv_abs_int : Integrable (fun y => K N α (x - y) * |v y|) volume := by
          have hnorm := hInt.norm
          refine hnorm.congr (.of_forall fun y => ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TF046S.riesz_pos hα hαN (x - y))]
        have hKf_int : Integrable (fun y => K N α (x - y) * |f y|) volume :=
          hKv_abs_int.mono'
            ((((TF046S.riesz_meas N α).comp (measurable_const.sub measurable_id)).aestronglyMeasurable).mul
              hf_abs_int.aestronglyMeasurable) (.of_forall fun y => by
            have hk := TF046S.riesz_pos hα hαN (x - y)
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk (abs_nonneg _))]
            have h1 : |f y| ≤ |v y| := by
              simp only [f, abs_mul, abs_of_nonneg (hχ_01 y).1]
              exact mul_le_of_le_one_left (abs_nonneg _) (hχ_01 y).2
            exact mul_le_mul_of_nonneg_left h1 hk)
        have hKcomm_int : Integrable (fun y => K N α (x - y) * |χ x - χ y| * |v y|) volume :=
          hKv_abs_int.mono'
            (((((TF046S.riesz_meas N α).comp (measurable_const.sub measurable_id)).mul
              (measurable_const.sub hχ_meas).abs).aestronglyMeasurable).mul hv_abs_int.aestronglyMeasurable)
            (.of_forall fun y => by
            have hk := TF046S.riesz_pos hα hαN (x - y)
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            have hχd : |χ x - χ y| ≤ 1 := by
              obtain ⟨h1, h2⟩ := hχ_01 x
              obtain ⟨h3, h4⟩ := hχ_01 y
              exact abs_le.mpr ⟨by linarith, by linarith⟩
            calc
              K N α (x - y) * |χ x - χ y| * |v y| ≤ K N α (x - y) * 1 * |v y| :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hχd hk) (abs_nonneg _)
              _ = K N α (x - y) * |v y| := by ring)
        have hreal : |f x| ≤ W x * (∫ y, K N α (x - y) * |f y|) +
            W x * (∫ y, K N α (x - y) * |χ x - χ y| * |v y|) := by
          have hfx : f x = W x * ∫ y, K N α (x - y) * (χ x * v y) := by
            dsimp only [f]
            rw [hx_eq]
            have hmul : χ x * (W x * ∫ y, K N α (x - y) * v y) =
                W x * (χ x * ∫ y, K N α (x - y) * v y) := by ring
            rw [hmul, ← integral_const_mul]
            congr 1
            apply integral_congr_ae
            filter_upwards with y
            ring
          rw [hfx, abs_mul, abs_of_pos (hW_pos x), ← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ (hW_pos x).le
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
            ← ENNReal.ofReal_mul (hW_pos x).le, ← ENNReal.ofReal_mul (hW_pos x).le,
            ← ENNReal.ofReal_add (mul_nonneg (hW_pos x).le (integral_nonneg fun _ =>
              mul_nonneg (TF046S.riesz_pos hα hαN _) (abs_nonneg _)))
              (mul_nonneg (hW_pos x).le (integral_nonneg fun y => by
                have := TF046S.riesz_pos hα hαN (x - y); positivity))]
        exact ENNReal.ofReal_le_ofReal hreal
      · have h0 : ∫ y : X N, K N α (x - y) * v y = 0 := integral_undef hInt
        simp only [f, hx_eq, h0, mul_zero, abs_zero, ENNReal.ofReal_zero]
        exact zero_le
    · have hχ0 : χ x = 0 := TF046M.cut_zero hδ x hx
      simp only [f, hχ0, zero_mul, abs_zero, ENNReal.ofReal_zero]
      exact zero_le
  have hcolQ := hcol_α wQ κ' hκ'_pos.le hwQ_meas hwQ_nn hwQ_sup hwQ_decay
  have hcommW := hcomm_α W hW_meas (fun x => (hW_pos x).le) hW_decay
  have htonQ := lintegral_kernel_operator_le hα hαN hwQ_meas hf_abs_int.aemeasurable hwQ_nn hcolQ
  have htonC := lintegral_comm_operator_le hα hαN hW_meas hv_abs_int.aemeasurable
    hχ_meas (fun x => (hW_pos x).le) hcommW
  have hB1_nn : 0 ≤ TF046M.mass N α * κ' + K₁ * α := by positivity
  have hB2_nn : 0 ≤ K₂ * (1 / δ + 1) * α := by positivity
  have hf_int_nn : 0 ≤ ∫ x, |f x| := integral_nonneg fun _ => abs_nonneg _
  have hf_int_bound : (∫ x, |f x|) ≤ (K₂ * (1 / δ + 1) / (1 - κ'')) * α * M := by
    have hprod_m : AEMeasurable (fun z : X N × X N => ENNReal.ofReal (K N α (z.1 - z.2) * |f z.2|))
        (volume.prod volume) :=
      ((((TF046S.riesz_meas N α).comp (measurable_fst.sub measurable_snd)).aemeasurable).mul
        (hf_abs_int.aemeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd)).ennreal_ofReal
    have hm1' : AEMeasurable (fun x => ENNReal.ofReal (wQ x) *
        ∫⁻ y, ENNReal.ofReal (K N α (x - y) * |f y|)) volume :=
      hwQ_meas.ennreal_ofReal.aemeasurable.mul hprod_m.lintegral_prod_right'
    have hlin : (∫⁻ x, ENNReal.ofReal |f x|) ≤
        ENNReal.ofReal ((TF046M.mass N α * κ' + K₁ * α) * (∫ x, |f x|) +
          (K₂ * (1 / δ + 1) * α) * M) := by
      calc
        (∫⁻ x, ENNReal.ofReal |f x|)
          ≤ ∫⁻ x, (ENNReal.ofReal (wQ x) * (∫⁻ y, ENNReal.ofReal (K N α (x - y) * |f y|)) +
              ENNReal.ofReal (W x) * (∫⁻ y, ENNReal.ofReal (K N α (x - y) * |χ x - χ y| * |v y|))) :=
            lintegral_mono_ae hf_pt
        _ = (∫⁻ x, ENNReal.ofReal (wQ x) * (∫⁻ y, ENNReal.ofReal (K N α (x - y) * |f y|))) +
            (∫⁻ x, ENNReal.ofReal (W x) * (∫⁻ y, ENNReal.ofReal (K N α (x - y) * |χ x - χ y| * |v y|))) :=
            lintegral_add_left' hm1' _
        _ ≤ ENNReal.ofReal (TF046M.mass N α * κ' + K₁ * α) * (∫⁻ y, ENNReal.ofReal |f y|) +
            ENNReal.ofReal (K₂ * (1 / δ + 1) * α) * (∫⁻ y, ENNReal.ofReal |v y|) := by
            exact add_le_add htonQ htonC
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

/-! ### Part 4: Main theorem (`linear_collar_sign_masses`) -/

theorem linear_collar_sign_masses {N : ℕ} (hN : 2 ≤ N) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ δ : ℝ, 0 < δ → δ < TF046Ann.R N / 4 →
        ∃ d_loc : ℝ, 0 < d_loc ∧ d_loc ≤ bound N (4 / 3) ∧
          ∀ α : ℝ, 0 < α → α < d_loc →
            ∀ u : X N → ℝ, actual N α (4 / 3) 4 u →
              ∀ v : X N → ℝ, Integrable v volume →
                (∀ᵐ x ∂volume, v x = Wnorm N α (4 / 3) 4 u x * ∫ y : X N, K N α (x - y) * v y) →
                (∫ x : X N,
                  (TF046Ann.θ N (4 / 3) 4 α * ((1 : ℝ) / 2) * (TF046Ann.ρ (4 / 3) 4 u x) ^ ((1 : ℝ) / 2) +
                    (1 - TF046Ann.θ N (4 / 3) 4 α) * 2 * (TF046Ann.ρ (4 / 3) 4 u x) ^ (2 : ℝ)) * v x) = 0 →
                let vp := fun x => max (v x) 0
                let vm := fun x => max (-v x) 0
                let M := ∫ x, |v x|
                c₀ * M ≤ ∫ x in collar N δ, vp x ∧
                c₀ * M ≤ ∫ x in collar N δ, vm x := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp : (1 : ℝ) < 4 / 3 := by norm_num
  have hp2 : (4 / 3 : ℝ) < 2 := by norm_num
  have hq : 2 * (4 / 3 : ℝ) < 4 := by norm_num
  let β : ℝ := (N : ℝ) * ((4 / 3 : ℝ) - 1)
  have hβ0 : 0 < β := by unfold β; positivity
  have hβN : β < (N : ℝ) := by unfold β; linarith
  let CW : ℝ := 8
  have hCW : 0 < CW := by norm_num
  let Bvol : ℝ := volume.real (Metric.closedBall (0 : X N) 1)
  have hBvol : 0 < Bvol := ENNReal.toReal_pos
    (Metric.measure_closedBall_pos _ _ zero_lt_one).ne' measure_closedBall_lt_top.ne
  let Ctail : ℝ := ((2 : ℝ) ^ N * ((2 : ℝ) ^ (2 / (4 / 3 : ℝ)) + 1 / Bvol)) ^ ((4 / 3 : ℝ) - 1)
  have hCtail : 0 < Ctail := by unfold Ctail; positivity
  let Kw : ℝ := CW * Ctail
  have hKw : 0 < Kw := mul_pos hCW hCtail
  obtain ⟨K₁, hK₁, hcol_bound⟩ := TF049.column_bound hN hβ0 hβN hKw
  obtain ⟨K₂, hK₂, hcomm_bound⟩ := TF049.comm_column_bound hN hβ0 hβN hKw
  let η : ℝ := min 1 (1 / (32 * CW))
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  have hη_bound : 2 * (4 * CW * η) ≤ 1 / 4 := by
    have hle : η ≤ 1 / (32 * CW) := min_le_right _ _
    have hmul : 2 * (4 * CW * η) ≤ 2 * (4 * CW * (1 / (32 * CW))) := by
      nlinarith [hCW, hle]
    have hsimp : 2 * (4 * CW * (1 / (32 * CW))) = 1 / 4 := by field_simp [hCW.ne']; ring
    linarith only [hmul, hsimp]
  let c_sign : ℝ := η / 36
  have hc_sign : 0 < c_sign := by unfold c_sign; positivity
  let c₀ : ℝ := c_sign / 2
  have hc₀ : 0 < c₀ := half_pos hc_sign
  obtain ⟨d_mass, hd_mass, hmass_le⟩ :=
    Metric.eventually_nhds_iff.mp ((TF046M.mass_at_zero hN).eventually
      (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)))
  obtain ⟨d_C, hd_C, _, hC_near⟩ :=
    actual_Cval_tendsto hN hp hp2 hq (by norm_num : (0 : ℝ) < 1 / 2)
  have hRpos := R_pos N
  obtain ⟨d_pk, hd_pk, _, hpk_near⟩ :=
    TF046.concentration N (4 / 3) 4 hN hp hp2 hq (TF046Ann.R N / 8) (by positivity)
      (show TF046Ann.R N / 8 < TF046Ann.R N / 4 by linarith) (1 / 2) (by norm_num)
  refine ⟨c₀, hc₀, ?_⟩
  intro δ hδ hδR
  let κ0 : ℝ := TF046Ann.κ (4 / 3) 4
  have hκ_lt : κ0 < 1 := TF046.kappa_lt hp hq
  have hκ_pos : 0 < κ0 := by unfold κ0 TF046Ann.κ; norm_num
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
    TF046.concentration N (4 / 3) 4 hN hp hp2 hq (δ / 2) (by positivity)
      (show δ / 2 < TF046Ann.R N / 4 by linarith) d_tr hd_tr
  have htend_contr : Tendsto (fun α : ℝ => TF046M.mass N α * κ' + K₁ * α) (𝓝 0) (𝓝 κ') := by
    simpa using ((TF046M.mass_at_zero hN).mul tendsto_const_nhds).add
      (tendsto_const_nhds.mul tendsto_id)
  obtain ⟨d_contr, hd_contr, hcontr_le⟩ :=
    Metric.eventually_nhds_iff.mp (htend_contr.eventually (gt_mem_nhds hκ'_lt_κ''))
  let L_loc : ℝ := K₂ * (1 / δ + 1) / (1 - κ'')
  have hL_loc : 0 < L_loc := div_pos (mul_pos hK₂ (by positivity)) (sub_pos.mpr hκ''_lt)
  let d_loc : ℝ := min (bound N (4 / 3)) (min (β / 2) (min d_mass (min d_C (min d_pk
    (min (1 / (4 * K₁)) (min d_tr (min d_C2 (min d_conc (min d_contr (c₀ / L_loc))))))))))
  have hd_loc_pos : 0 < d_loc := by
    unfold d_loc
    have hbp := bound_pos hN hp
    positivity
  refine ⟨d_loc, hd_loc_pos, min_le_left _ _, ?_⟩
  intro α hα hα_loc u hu v hv_int hv_eq hv_orth
  have hα_b : α < bound N (4 / 3) := lt_of_lt_of_le hα_loc (min_le_left _ _)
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
  let ρf : X N → ℝ := TF046Ann.ρ (4 / 3) 4 u
  let vp : X N → ℝ := fun x => max (v x) 0
  let vm : X N → ℝ := fun x => max (-v x) 0
  let M : ℝ := ∫ x, |v x|
  have hρ_pos : ∀ x, 0 < ρf x := actual_rho_pos hN hp hp2 hq hu
  have hv_abs_int : Integrable (fun x => |v x|) volume := hv_int.abs
  have hvp_int : Integrable vp volume := hv_int.pos_part
  have hvm_int : Integrable vm volume := hv_int.neg.pos_part
  have hM_nn : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  let C₀ : ℝ := Cval N α (4 / 3) 4 u
  have hC₀_pos : 0 < C₀ := actual_Cval_pos hN hp hp2 hq hα hα_b hu
  have hC₀_half : 1 / 2 ≤ C₀ := by
    have := hC_near α hα hα_C u hu
    linarith only [(abs_lt.mp this).1]
  have hC₀_tr : |C₀ - 1| < d_tr := hC2_near α hα hα_C2 u hu
  have hρ0_le2 : ρf 0 ≤ 2 := by
    have hpk : |ρf 0 - 1| < 1 / 2 := (hpk_near α hα hα_pk u hu).1
    linarith only [(abs_lt.mp hpk).2]
  have hρ_le2 : ∀ x, ρf x ≤ 2 := fun x =>
    (actual_rho_mono hN hp hp2 hq hu (by simp : ‖(0 : X N)‖ ≤ ‖x‖)).trans hρ0_le2
  obtain ⟨_, hθ_lo_raw, hθ_hi⟩ := TF046.theta_range hNpos hp hq hα hαβ
  change (4 - 2 * (4 / 3 : ℝ)) / ((4 / 3 : ℝ) * (4 - 2)) ≤ TF046Ann.θ N (4 / 3) 4 α at hθ_lo_raw
  change TF046Ann.θ N (4 / 3) 4 α ≤ 1 at hθ_hi
  have hθ_lo : (1 : ℝ) / 2 ≤ TF046Ann.θ N (4 / 3) 4 α := by
    have hval : ((4 : ℝ) - 2 * (4 / 3)) / ((4 / 3) * (4 - 2)) = 1 / 2 := by norm_num
    linarith only [hθ_lo_raw, hval]
  have hW_rho : ∀ x, Wnorm N α (4 / 3) 4 u x ≤ CW * (ρf x) ^ ((1 : ℝ) / 2) := by
    intro x
    have hρx : 0 < ρf x := hρ_pos x
    have hden_pos : 0 < (1 / 8 : ℝ) * (ρf x) ^ (-((1 : ℝ) / 2)) :=
      mul_pos (by norm_num) (Real.rpow_pos_of_pos hρx _)
    have hterm2 : 0 ≤ (1 - TF046Ann.θ N (4 / 3) 4 α) * (4 / (4 / 3 : ℝ) - 1) *
        (ρf x) ^ (4 / (4 / 3 : ℝ) - 2) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hθ_hi) (by norm_num))
        (Real.rpow_nonneg hρx.le _)
    have hden : (1 / 8 : ℝ) * (ρf x) ^ (-((1 : ℝ) / 2)) ≤
        C₀ * (TF046Ann.θ N (4 / 3) 4 α * (2 / (4 / 3 : ℝ) - 1) * (ρf x) ^ (2 / (4 / 3 : ℝ) - 2) +
          (1 - TF046Ann.θ N (4 / 3) 4 α) * (4 / (4 / 3 : ℝ) - 1) *
            (ρf x) ^ (4 / (4 / 3 : ℝ) - 2)) := by
      have hexp : (2 : ℝ) / (4 / 3 : ℝ) - 2 = -((1 : ℝ) / 2) := by norm_num
      have hc1 : (2 : ℝ) / (4 / 3 : ℝ) - 1 = 1 / 2 := by norm_num
      rw [hexp, hc1]
      have h1 : (1 / 4 : ℝ) * (ρf x) ^ (-((1 : ℝ) / 2)) ≤
          TF046Ann.θ N (4 / 3) 4 α * (1 / 2) * (ρf x) ^ (-((1 : ℝ) / 2)) := by
        have hrp := Real.rpow_nonneg hρx.le (-((1 : ℝ) / 2))
        nlinarith only [hθ_lo, hrp]
      have h2 : (1 / 8 : ℝ) * (ρf x) ^ (-((1 : ℝ) / 2)) ≤
          C₀ * ((1 / 4 : ℝ) * (ρf x) ^ (-((1 : ℝ) / 2))) := by
        have hrp := Real.rpow_nonneg hρx.le (-((1 : ℝ) / 2))
        nlinarith only [hC₀_half, hrp]
      nlinarith only [hC₀_pos, hterm2, h1, h2]
    calc
      Wnorm N α (4 / 3) 4 u x ≤ ((1 / 8 : ℝ) * (ρf x) ^ (-((1 : ℝ) / 2)))⁻¹ :=
        inv_anti₀ hden_pos hden
      _ = CW * (ρf x) ^ ((1 : ℝ) / 2) := by
        rw [mul_inv, ← Real.rpow_neg hρx.le, neg_neg]
        unfold CW
        norm_num
  have hW_decay : ∀ x, Wnorm N α (4 / 3) 4 u x ≤ Kw * (1 + ‖x‖) ^ (-β) := by
    intro x
    have hρ_tail := TF046.rho_tail hp hρ_pos (fun y z h => actual_rho_mono hN hp hp2 hq hu h)
      (actual_scale_length_pos hN hp hp2 hq hu).2.2.1 hρ0_le2 x
    have htail' : (ρf x) ^ ((1 : ℝ) / 2) ≤ Ctail * (1 + ‖x‖) ^ (-β) := by
      have hexp : (2 : ℝ) - 2 / (4 / 3 : ℝ) = (1 : ℝ) / 2 := by norm_num
      simpa only [hexp, β, Ctail, Bvol, neg_mul] using hρ_tail
    exact (hW_rho x).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left htail' hCW.le)
  have hW_away : ∀ x, TF046M.away (TF046Ann.R N) (δ / 2) x → Wnorm N α (4 / 3) 4 u x ≤ κ' := by
    intro x hx
    have hW_eq : Wnorm N α (4 / 3) 4 u x = TF046Ann.W N (4 / 3) 4 α C₀ (ρf x) := rfl
    rw [hW_eq]
    have htr_x := htr α C₀ (ρf x) (by simpa [abs_of_pos hα] using hα_tr) hC₀_tr (hρ_pos x)
    have hconc := hconc_near α hα hα_conc u hu
    change δ / 2 ≤ |‖x‖ - TF046Ann.R N| at hx
    rcases le_abs.mp hx with hfar | hnear
    · have hx_far : TF046Ann.R N + δ / 2 ≤ ‖x‖ := by linarith
      have hρ_s : |ρf x| < d_tr := (hconc.2.2 x hx_far).1
      have hW_le := (abs_lt.mp (htr_x.2 hρ_s)).2
      unfold κ'; linarith only [hW_le, hκ_pos]
    · have hx_in : ‖x‖ ≤ TF046Ann.R N - δ / 2 := by linarith
      have hρ_s : |ρf x - 1| < d_tr := (hconc.2.1 x hx_in).1
      have hW_le := (abs_lt.mp (htr_x.1 hρ_s)).2
      unfold κ'; linarith only [hW_le]
  obtain ⟨hvp_global, hvm_global⟩ := global_sign_masses_step hN hα hα_b
    hCW hKw hK₁ hη hmass2 hK1α hη_bound hu hρ_le2 hW_rho hW_decay hv_int hv_eq hv_orth
    (hcol_bound α hα hα_β2)
  have hcompl_raw := off_collar_localization_step hN hα hα_b hδ
    hKw hK₁ hK₂ hκ'_pos hκ''_lt hcontr hu hW_decay hW_away hv_int hv_eq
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

end TF048Smooth
end
