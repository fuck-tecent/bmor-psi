import Mathlib
import Conjectures.Tfc.Tf046SmoothTests
import Conjectures.Tfc.Tf049.Defs
import Conjectures.Tfc.Tf049.ColumnAndTail

open MeasureTheory Set Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TF049
open scoped ENNReal

noncomputable section
namespace TF048Smooth

abbrev Wnorm (N : ℕ) (α p q : ℝ) (u : X N → ℝ) (x : X N) : ℝ :=
  (Cval N α p q u *
    (TF046Ann.θ N p q α * (2 / p - 1) * (TF046Ann.ρ p q u x) ^ (2 / p - 2) +
      (1 - TF046Ann.θ N p q α) * (q / p - 1) * (TF046Ann.ρ p q u x) ^ (q / p - 2)))⁻¹

lemma Wnorm_pos {N : ℕ} {α p q : ℝ} (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2) (hq : 2 * p < q)
    (hα : 0 < α) (hαb : α < bound N p) {u : X N → ℝ} (hu : actual N α p q u) (x : X N) :
    0 < Wnorm N α p q u x := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp0 : 0 < p := by linarith
  have hm1 : 1 < 2 / p := (one_lt_div hp0).mpr hp2
  have hn1 : 1 < q / p := by
    have : 2 < q / p := (lt_div_iff₀ hp0).mpr hq
    linarith
  have hC : 0 < Cval N α p q u := actual_Cval_pos hN hp hp2 hq hα hαb hu
  have hαβ : α < (N : ℝ) * (p - 1) := lt_of_lt_of_le hαb bound_le_beta
  obtain ⟨ht_pos, ht_le, hθ_le⟩ := TF046.theta_range hNpos hp hq hα hαβ
  have hθ_pos : 0 < TF046Ann.θ N p q α := lt_of_lt_of_le ht_pos ht_le
  have hθ_le1 : TF046Ann.θ N p q α ≤ 1 := hθ_le
  have hρ : 0 < TF046Ann.ρ p q u x := actual_rho_pos hN hp hp2 hq hu x
  unfold Wnorm
  apply inv_pos.mpr
  apply mul_pos hC
  have h1 : 0 < TF046Ann.θ N p q α * (2 / p - 1) * (TF046Ann.ρ p q u x) ^ (2 / p - 2) :=
    mul_pos (mul_pos hθ_pos (sub_pos.mpr hm1)) (Real.rpow_pos_of_pos hρ _)
  have h2 : 0 ≤ (1 - TF046Ann.θ N p q α) * (q / p - 1) * (TF046Ann.ρ p q u x) ^ (q / p - 2) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hθ_le1) (sub_pos.mpr hn1).le)
      (Real.rpow_pos_of_pos hρ _).le
  linarith

lemma Wnorm_le_rho_pow {N : ℕ} {α p q : ℝ} (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2) (hq : 2 * p < q)
    (hα : 0 < α) (hαb : α < bound N p) {u : X N → ℝ} (hu : actual N α p q u) :
    ∃ CW : ℝ, 0 < CW ∧ ∀ x : X N, Wnorm N α p q u x ≤ CW * (TF046Ann.ρ p q u x) ^ (2 - 2 / p) := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp0 : 0 < p := by linarith
  have hm1 : 1 < 2 / p := (one_lt_div hp0).mpr hp2
  have hn1 : 1 < q / p := by
    have : 2 < q / p := (lt_div_iff₀ hp0).mpr hq
    linarith
  have hC : 0 < Cval N α p q u := actual_Cval_pos hN hp hp2 hq hα hαb hu
  have hαβ : α < (N : ℝ) * (p - 1) := lt_of_lt_of_le hαb bound_le_beta
  obtain ⟨ht_pos, ht_le, hθ_le⟩ := TF046.theta_range hNpos hp hq hα hαβ
  have hθ_pos : 0 < TF046Ann.θ N p q α := lt_of_lt_of_le ht_pos ht_le
  have hθ_le1 : TF046Ann.θ N p q α ≤ 1 := hθ_le
  let c : ℝ := Cval N α p q u * (TF046Ann.θ N p q α * (2 / p - 1))
  have hc : 0 < c := mul_pos hC (mul_pos hθ_pos (sub_pos.mpr hm1))
  refine ⟨c⁻¹, inv_pos.mpr hc, fun x => ?_⟩
  have hρ : 0 < TF046Ann.ρ p q u x := actual_rho_pos hN hp hp2 hq hu x
  have hterm2 : 0 ≤ (1 - TF046Ann.θ N p q α) * (q / p - 1) * (TF046Ann.ρ p q u x) ^ (q / p - 2) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hθ_le1) (sub_pos.mpr hn1).le)
      (Real.rpow_pos_of_pos hρ _).le
  have hden : c * (TF046Ann.ρ p q u x) ^ (2 / p - 2) ≤
      Cval N α p q u *
        (TF046Ann.θ N p q α * (2 / p - 1) * (TF046Ann.ρ p q u x) ^ (2 / p - 2) +
          (1 - TF046Ann.θ N p q α) * (q / p - 1) * (TF046Ann.ρ p q u x) ^ (q / p - 2)) := by
    dsimp only [c]
    nlinarith [hC, hterm2]
  have hden_pos : 0 < c * (TF046Ann.ρ p q u x) ^ (2 / p - 2) :=
    mul_pos hc (Real.rpow_pos_of_pos hρ _)
  calc
    Wnorm N α p q u x ≤ (c * (TF046Ann.ρ p q u x) ^ (2 / p - 2))⁻¹ :=
      inv_anti₀ hden_pos hden
    _ = c⁻¹ * ((TF046Ann.ρ p q u x) ^ (2 / p - 2))⁻¹ := mul_inv _ _
    _ = c⁻¹ * (TF046Ann.ρ p q u x) ^ (2 - 2 / p) := by
      rw [← Real.rpow_neg hρ.le]
      congr 2; ring

lemma Wnorm_continuous {N : ℕ} {α p q : ℝ} (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2) (hq : 2 * p < q)
    (hα : 0 < α) (hαb : α < bound N p) {u : X N → ℝ} (hu : actual N α p q u) :
    Continuous (Wnorm N α p q u) := by
  have hρc := actual_rho_cont hN hp hp2 hq hu
  have hρp := actual_rho_pos hN hp hp2 hq hu
  have hpos := Wnorm_pos hN hp hp2 hq hα hαb hu
  unfold Wnorm
  refine Continuous.inv₀ ?_ (fun x => (inv_pos.mp (hpos x)).ne')
  exact continuous_const.mul
    ((continuous_const.mul (hρc.rpow_const fun x => Or.inl (hρp x).ne')).add
      (continuous_const.mul (hρc.rpow_const fun x => Or.inl (hρp x).ne')))

/-- Decay `ρ(x) ≤ K₀ * (1 + ‖x‖) ^ (-N)` from radial monotonicity and L¹ integrability. -/
lemma actual_rho_decay_N {N : ℕ} {α p q : ℝ} (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2)
    (hq : 2 * p < q) (hα : 0 < α) (hαb : α < bound N p)
    {u : X N → ℝ} (hu : actual N α p q u) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ x : X N, TF046Ann.ρ p q u x ≤ K₀ * (1 + ‖x‖) ^ (-(N : ℝ)) := by
  have hint := actual_rho_integrable hN hp hp2 hq hα hαb hu
  have hρp := actual_rho_pos hN hp hp2 hq hu
  have hmono : ∀ {x y : X N}, ‖x‖ ≤ ‖y‖ → TF046Ann.ρ p q u y ≤ TF046Ann.ρ p q u x :=
    fun hxy => actual_rho_mono hN hp hp2 hq hu hxy
  let Bvol : ℝ := volume.real (Metric.ball (0 : X N) 1)
  have hBvol : 0 < Bvol := ENNReal.toReal_pos
    (Metric.measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne
  let I : ℝ := ∫ y : X N, TF046Ann.ρ p q u y
  have hI_nn : 0 ≤ I := integral_nonneg fun y => (hρp y).le
  let K₀ : ℝ := max (TF046Ann.ρ p q u 0 * (2 : ℝ) ^ N) (I / Bvol * (2 : ℝ) ^ N)
  have hK₀ : 0 < K₀ := lt_max_of_lt_left (mul_pos (hρp 0) (by positivity))
  refine ⟨K₀, hK₀, fun x => ?_⟩
  have h1x : 0 < 1 + ‖x‖ := by positivity
  by_cases hx : ‖x‖ ≤ 1
  · have h1le2 : 1 + ‖x‖ ≤ 2 := by linarith
    have hpow : (2 : ℝ) ^ (-(N : ℝ)) ≤ (1 + ‖x‖) ^ (-(N : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos h1x h1le2 (neg_nonpos.mpr (Nat.cast_nonneg N))
    have h2 : (2 : ℝ) ^ N * (2 : ℝ) ^ (-(N : ℝ)) = 1 := by
      rw [← Real.rpow_natCast (2 : ℝ) N, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      simp
    calc
      TF046Ann.ρ p q u x ≤ TF046Ann.ρ p q u 0 := hmono (by simp)
      _ = TF046Ann.ρ p q u 0 * (2 : ℝ) ^ N * (2 : ℝ) ^ (-(N : ℝ)) := by
        rw [mul_assoc, h2, mul_one]
      _ ≤ K₀ * (2 : ℝ) ^ (-(N : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ K₀ * (1 + ‖x‖) ^ (-(N : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow hK₀.le
  · push Not at hx
    have hxpos : 0 < ‖x‖ := by linarith
    have hball : volume.real (Metric.closedBall (0 : X N) ‖x‖) * TF046Ann.ρ p q u x ≤ I := by
      have hset : (∫ y in Metric.closedBall (0 : X N) ‖x‖, TF046Ann.ρ p q u x) ≤
          ∫ y in Metric.closedBall (0 : X N) ‖x‖, TF046Ann.ρ p q u y := by
        refine setIntegral_mono_on (integrableOn_const (hs := measure_closedBall_lt_top.ne))
          hint.integrableOn measurableSet_closedBall fun y hy => ?_
        exact hmono (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)
      have hconst : (∫ _ in Metric.closedBall (0 : X N) ‖x‖, TF046Ann.ρ p q u x) =
          volume.real (Metric.closedBall (0 : X N) ‖x‖) * TF046Ann.ρ p q u x := by
        rw [setIntegral_const, smul_eq_mul]
      have hleI : (∫ y in Metric.closedBall (0 : X N) ‖x‖, TF046Ann.ρ p q u y) ≤ I :=
        setIntegral_le_integral hint (.of_forall fun y => (hρp y).le)
      linarith
    have hvol : volume.real (Metric.closedBall (0 : X N) ‖x‖) = ‖x‖ ^ N * Bvol := by
      have hfin : Module.finrank ℝ (X N) = N := finrank_euclideanSpace_fin
      rw [Measure.real, Measure.addHaar_closedBall volume (0 : X N) hxpos.le,
        ENNReal.toReal_mul, hfin, ENNReal.toReal_ofReal (pow_nonneg hxpos.le N)]
      rfl
    have hρ_le : TF046Ann.ρ p q u x ≤ (I / Bvol) * ‖x‖ ^ (-(N : ℝ)) := by
      rw [hvol] at hball
      have hpos : 0 < ‖x‖ ^ N * Bvol := mul_pos (pow_pos hxpos N) hBvol
      have h1 : TF046Ann.ρ p q u x ≤ I / (‖x‖ ^ N * Bvol) := (le_div_iff₀' hpos).mpr hball
      have h2 : I / (‖x‖ ^ N * Bvol) = (I / Bvol) * ‖x‖ ^ (-(N : ℝ)) := by
        rw [Real.rpow_neg hxpos.le, Real.rpow_natCast, div_eq_mul_inv, mul_inv, div_eq_mul_inv]
        ring
      rwa [h2] at h1
    have h1x_le : 1 + ‖x‖ ≤ 2 * ‖x‖ := by linarith
    have hpow : (2 * ‖x‖) ^ (-(N : ℝ)) ≤ (1 + ‖x‖) ^ (-(N : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos h1x h1x_le (neg_nonpos.mpr (Nat.cast_nonneg N))
    have hmulpow : (2 * ‖x‖) ^ (-(N : ℝ)) = (2 : ℝ) ^ (-(N : ℝ)) * ‖x‖ ^ (-(N : ℝ)) :=
      Real.mul_rpow (by norm_num) hxpos.le
    have h2 : (2 : ℝ) ^ N * (2 : ℝ) ^ (-(N : ℝ)) = 1 := by
      rw [← Real.rpow_natCast (2 : ℝ) N, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      simp
    calc
      TF046Ann.ρ p q u x ≤ (I / Bvol) * ‖x‖ ^ (-(N : ℝ)) := hρ_le
      _ = (I / Bvol * (2 : ℝ) ^ N) * ((2 : ℝ) ^ (-(N : ℝ)) * ‖x‖ ^ (-(N : ℝ))) := by
        calc (I / Bvol) * ‖x‖ ^ (-(N : ℝ))
            = (I / Bvol) * ((2 : ℝ) ^ N * (2 : ℝ) ^ (-(N : ℝ))) * ‖x‖ ^ (-(N : ℝ)) := by
              rw [h2, mul_one]
          _ = (I / Bvol * (2 : ℝ) ^ N) * ((2 : ℝ) ^ (-(N : ℝ)) * ‖x‖ ^ (-(N : ℝ))) := by ring
      _ = (I / Bvol * (2 : ℝ) ^ N) * (2 * ‖x‖) ^ (-(N : ℝ)) := by rw [hmulpow]
      _ ≤ K₀ * (2 * ‖x‖) ^ (-(N : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ K₀ * (1 + ‖x‖) ^ (-(N : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow hK₀.le

/-- Decay of `Wnorm` for `p = 4/3`: `Wnorm x ≤ K_W * (1 + ‖x‖) ^ (-N/2)`. -/
lemma Wnorm_decay_half_N {N : ℕ} {α : ℝ} (hN : 2 ≤ N)
    (hα : 0 < α) (hαb : α < bound N (4 / 3))
    {u : X N → ℝ} (hu : actual N α (4 / 3) 4 u) :
    ∃ KW : ℝ, 0 < KW ∧ ∀ x : X N, Wnorm N α (4 / 3) 4 u x ≤ KW * (1 + ‖x‖) ^ (-((N : ℝ) / 2)) := by
  have hp : (1 : ℝ) < 4 / 3 := by norm_num
  have hp2 : (4 / 3 : ℝ) < 2 := by norm_num
  have hq : 2 * (4 / 3 : ℝ) < 4 := by norm_num
  obtain ⟨CW, hCW, hWle⟩ := Wnorm_le_rho_pow hN hp hp2 hq hα hαb hu
  obtain ⟨K₀, hK₀, hρdec⟩ := actual_rho_decay_N hN hp hp2 hq hα hαb hu
  refine ⟨CW * K₀ ^ ((1 : ℝ) / 2), mul_pos hCW (Real.rpow_pos_of_pos hK₀ _), fun x => ?_⟩
  have hρp := actual_rho_pos hN hp hp2 hq hu x
  have h1x : 0 < 1 + ‖x‖ := by positivity
  have hexp : (2 : ℝ) - 2 / (4 / 3 : ℝ) = (1 : ℝ) / 2 := by norm_num
  calc
    Wnorm N α (4 / 3) 4 u x ≤ CW * (TF046Ann.ρ (4 / 3) 4 u x) ^ ((1 : ℝ) / 2) := by
      simpa only [hexp] using hWle x
    _ ≤ CW * (K₀ * (1 + ‖x‖) ^ (-(N : ℝ))) ^ ((1 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hρp.le (hρdec x) (by norm_num)) hCW.le
    _ = CW * (K₀ ^ ((1 : ℝ) / 2) * ((1 + ‖x‖) ^ (-(N : ℝ))) ^ ((1 : ℝ) / 2)) := by
      rw [Real.mul_rpow hK₀.le (Real.rpow_nonneg h1x.le _)]
    _ = (CW * K₀ ^ ((1 : ℝ) / 2)) * (1 + ‖x‖) ^ (-((N : ℝ) / 2)) := by
      rw [← Real.rpow_mul h1x.le, ← mul_assoc]
      congr 2; ring

private lemma powCut_nonneg {N : ℕ} (t : ℝ) (s : Set ℝ) (x : X N) :
    0 ≤ TF046M.powCut N t s x := by
  unfold TF046M.powCut
  split
  · exact le_rfl
  · by_cases hx : ‖x‖ ∈ s
    · rw [Set.indicator_of_mem hx]
      exact Real.rpow_nonneg (norm_nonneg x) _
    · rw [Set.indicator_of_notMem hx]

private lemma lintegral_norm_rpow_eq_powCut {N : ℕ} (hN : 2 ≤ N) (t : ℝ)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (∫⁻ x in {x : X N | ‖x‖ ∈ s}, ENNReal.ofReal (‖x‖ ^ (t - (N : ℝ)))) =
      ∫⁻ x : X N, ENNReal.ofReal (TF046M.powCut N t s x) := by
  let _ : NeZero N := ⟨by omega⟩
  have hS : MeasurableSet {x : X N | ‖x‖ ∈ s} := measurableSet_preimage measurable_norm hs
  rw [← lintegral_indicator hS]
  apply lintegral_congr_ae
  have hae : ∀ᵐ x : X N ∂volume, x ≠ 0 := by simp [ae_iff]
  filter_upwards [hae] with x hx
  unfold TF046M.powCut
  simp only [hx, ite_false]
  by_cases hmem : ‖x‖ ∈ s
  · simp [Set.indicator_of_mem, hmem]
  · simp [Set.indicator_of_notMem, hmem]

lemma lintegral_norm_rpow_Iic {N : ℕ} (hN : 2 ≤ N) {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    (∫⁻ x in {x : X N | ‖x‖ ≤ r}, ENNReal.ofReal (‖x‖ ^ (t - (N : ℝ)))) =
      ENNReal.ofReal (TF046M.area N * r ^ t / t) := by
  have hval : (∫ x : X N, TF046M.powCut N t (Iic r) x) = TF046M.area N * r ^ t / t := by
    rw [TF046M.cut_int hN t measurableSet_Iic]
    have hset : Ioi (0 : ℝ) ∩ Iic r = Ioc 0 r := rfl
    rw [hset]
    have hi := integral_rpow (a := (0 : ℝ)) (b := r) (r := t - 1) (Or.inl (by linarith))
    rw [intervalIntegral.integral_of_le hr.le, sub_add_cancel, Real.zero_rpow ht.ne',
      sub_zero] at hi
    rw [hi]; ring
  have hpos : 0 < TF046M.area N * r ^ t / t := by
    have ha := TF046M.area_pos hN; positivity
  have hint : Integrable (TF046M.powCut N t (Iic r)) volume := by
    by_contra hnot
    exact hpos.ne' (hval.symm.trans (integral_undef hnot))
  have hl : (∫⁻ x : X N, ENNReal.ofReal (TF046M.powCut N t (Iic r) x)) =
      ENNReal.ofReal (TF046M.area N * r ^ t / t) := by
    rw [← hval, ofReal_integral_eq_lintegral_ofReal hint (.of_forall (powCut_nonneg t (Iic r)))]
  simpa [Set.mem_Iic] using (lintegral_norm_rpow_eq_powCut hN t measurableSet_Iic).trans hl

lemma lintegral_norm_rpow_Ici {N : ℕ} (hN : 2 ≤ N) {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    (∫⁻ x in {x : X N | r ≤ ‖x‖}, ENNReal.ofReal (‖x‖ ^ (-s - (N : ℝ)))) =
      ENNReal.ofReal (TF046M.area N * r ^ (-s) / s) := by
  have hval : (∫ x : X N, TF046M.powCut N (-s) (Ici r) x) =
      TF046M.area N * r ^ (-s) / s := by
    rw [TF046M.cut_int hN (-s) measurableSet_Ici]
    have hsub : Ici r ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le hr hx
    rw [inter_eq_right.mpr hsub, integral_Ici_eq_integral_Ioi,
      integral_Ioi_rpow_of_lt (by linarith : -s - 1 < -1) hr, sub_add_cancel,
      neg_div_neg_eq]
    ring
  have hpos : 0 < TF046M.area N * r ^ (-s) / s := by
    have ha := TF046M.area_pos hN; positivity
  have hint : Integrable (TF046M.powCut N (-s) (Ici r)) volume := by
    by_contra hnot
    exact hpos.ne' (hval.symm.trans (integral_undef hnot))
  have hl : (∫⁻ x : X N, ENNReal.ofReal (TF046M.powCut N (-s) (Ici r) x)) =
      ENNReal.ofReal (TF046M.area N * r ^ (-s) / s) := by
    rw [← hval, ofReal_integral_eq_lintegral_ofReal hint (.of_forall (powCut_nonneg (-s) (Ici r)))]
  simpa [Set.mem_Ici] using (lintegral_norm_rpow_eq_powCut hN (-s) measurableSet_Ici).trans hl

lemma integrable_one_add_norm_rpow {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs : (N : ℝ) < s) :
    Integrable (fun x : X N => (1 + ‖x‖) ^ (-s)) volume := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hmeas : AEStronglyMeasurable (fun x : X N => (1 + ‖x‖) ^ (-s)) volume :=
    ((continuous_const.add continuous_norm).rpow_const fun x =>
      Or.inl (show 1 + ‖x‖ ≠ 0 by linarith [norm_nonneg x])).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x => Real.rpow_nonneg (by positivity) _)]
  have hS1 : MeasurableSet {x : X N | ‖x‖ ≤ 1} := measurableSet_le measurable_norm measurable_const
  have h1 : (∫⁻ x in {x : X N | ‖x‖ ≤ 1}, ENNReal.ofReal ((1 + ‖x‖) ^ (-s))) < ∞ := by
    have hle : (∫⁻ x in {x : X N | ‖x‖ ≤ 1}, ENNReal.ofReal ((1 + ‖x‖) ^ (-s))) ≤
        ∫⁻ _ in {x : X N | ‖x‖ ≤ 1}, (1 : ℝ≥0∞) := by
      refine setLIntegral_mono' hS1 fun x _ => ?_
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by linarith)
    refine lt_of_le_of_lt hle ?_
    rw [setLIntegral_const, one_mul]
    have hsub : {x : X N | ‖x‖ ≤ 1} ⊆ Metric.closedBall (0 : X N) 1 := fun x hx => by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx
    exact lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top
  have h2 : (∫⁻ x in {x : X N | 1 ≤ ‖x‖}, ENNReal.ofReal ((1 + ‖x‖) ^ (-s))) < ∞ := by
    have hsN : 0 < s - (N : ℝ) := sub_pos.mpr hs
    have hle : (∫⁻ x in {x : X N | 1 ≤ ‖x‖}, ENNReal.ofReal ((1 + ‖x‖) ^ (-s))) ≤
        ∫⁻ x in {x : X N | 1 ≤ ‖x‖}, ENNReal.ofReal (‖x‖ ^ (-(s - (N : ℝ)) - (N : ℝ))) := by
      refine setLIntegral_mono' (measurableSet_le measurable_const measurable_norm) fun x hx => ?_
      apply ENNReal.ofReal_le_ofReal
      have hxpos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
      have heq : -(s - (N : ℝ)) - (N : ℝ) = -s := by ring
      rw [heq]
      exact Real.rpow_le_rpow_of_nonpos hxpos (by linarith) (by linarith [show (0 : ℝ) < N by positivity])
    rw [lintegral_norm_rpow_Ici hN hsN zero_lt_one] at hle
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  have hsplit : (∫⁻ x : X N, ENNReal.ofReal ((1 + ‖x‖) ^ (-s))) ≤
      (∫⁻ x in {x : X N | ‖x‖ ≤ 1}, ENNReal.ofReal ((1 + ‖x‖) ^ (-s))) +
        ∫⁻ x in {x : X N | 1 ≤ ‖x‖}, ENNReal.ofReal ((1 + ‖x‖) ^ (-s)) := by
    have hunion : (Set.univ : Set (X N)) ⊆ {x : X N | ‖x‖ ≤ 1} ∪ {x : X N | 1 ≤ ‖x‖} :=
      fun x _ => le_total ‖x‖ 1
    calc
      (∫⁻ x : X N, ENNReal.ofReal ((1 + ‖x‖) ^ (-s)))
        = ∫⁻ x in Set.univ, ENNReal.ofReal ((1 + ‖x‖) ^ (-s)) := by simp
      _ ≤ ∫⁻ x in {x : X N | ‖x‖ ≤ 1} ∪ {x : X N | 1 ≤ ‖x‖},
            ENNReal.ofReal ((1 + ‖x‖) ^ (-s)) := lintegral_mono_set hunion
      _ ≤ _ := lintegral_union_le _ _ _
  exact lt_of_le_of_lt hsplit (ENNReal.add_lt_top.mpr ⟨h1, h2⟩)

set_option maxHeartbeats 800000 in
/-- Three-region convolution decay: if `0 ≤ w x ≤ Kw * (1 + ‖x‖)^(-γ)` with `0 < α < γ < N`,
then for `‖y‖ ≥ 1`, `∫⁻ x, K(x-y) w(x) ≤ C * ‖y‖^(α - γ)`. -/
lemma conv_decay_far {N : ℕ} {α γ Kw : ℝ} (hN : 2 ≤ N) (hα : 0 < α) (hαγ : α < γ)
    (hγN : γ < (N : ℝ)) (hKw : 0 < Kw) {w : X N → ℝ} (hw_nn : ∀ x, 0 ≤ w x)
    (hw_dec : ∀ x, w x ≤ Kw * (1 + ‖x‖) ^ (-γ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : X N, 1 ≤ ‖y‖ →
      (∫⁻ x : X N, ENNReal.ofReal (K N α (x - y) * w x)) ≤
        ENNReal.ofReal (C * ‖y‖ ^ (α - γ)) := by
  have hαN : α < (N : ℝ) := hαγ.trans hγN
  have hc_pos : 0 < TF046M.coeff N α := by
    unfold TF046M.coeff
    have h1 : 0 < Real.Gamma (((N : ℝ) - α) / 2) := Real.Gamma_pos_of_pos (by linarith)
    have h2 : 0 < Real.Gamma (α / 2) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  have harea : 0 < TF046M.area N := TF046M.area_pos hN
  have hK_eq : ∀ z : X N, z ≠ 0 → K N α z = TF046M.coeff N α * ‖z‖ ^ (α - (N : ℝ)) := by
    intro z hz
    unfold K TF046.riesz TF046M.coeff
    simp [hz]
  let C₁ : ℝ := TF046M.coeff N α * (1 / 2 : ℝ) ^ (α - (N : ℝ)) * Kw *
    (TF046M.area N * (1 / 2 : ℝ) ^ ((N : ℝ) - γ) / ((N : ℝ) - γ))
  let C₂ : ℝ := Kw * (1 / 2 : ℝ) ^ (-γ) * TF046M.coeff N α *
    (TF046M.area N * (3 : ℝ) ^ α / α)
  let C₃ : ℝ := TF046M.coeff N α * (1 / 2 : ℝ) ^ (α - (N : ℝ)) * Kw *
    (TF046M.area N * (2 : ℝ) ^ (α - γ) / (γ - α))
  have hC₁ : 0 < C₁ := by unfold C₁; have : 0 < (N : ℝ) - γ := sub_pos.mpr hγN; positivity
  have hC₂ : 0 < C₂ := by unfold C₂; positivity
  have hC₃ : 0 < C₃ := by unfold C₃; have : 0 < γ - α := sub_pos.mpr hαγ; positivity
  refine ⟨C₁ + C₂ + C₃, by positivity, fun y hy => ?_⟩
  set r : ℝ := ‖y‖
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one hy
  let F : X N → ℝ≥0∞ := fun x => ENNReal.ofReal (K N α (x - y) * w x)
  let S₁ : Set (X N) := {x : X N | ‖x‖ ≤ r / 2}
  let S₂ : Set (X N) := {x : X N | r / 2 < ‖x‖ ∧ ‖x‖ ≤ 2 * r}
  let S₃ : Set (X N) := {x : X N | 2 * r < ‖x‖}
  have hS₁ : MeasurableSet S₁ := measurableSet_le measurable_norm measurable_const
  have hS₂ : MeasurableSet S₂ :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have hS₃ : MeasurableSet S₃ := measurableSet_lt measurable_const measurable_norm
  have hsplit : (∫⁻ x : X N, F x) ≤ (∫⁻ x in S₁, F x) + (∫⁻ x in S₂, F x) + ∫⁻ x in S₃, F x := by
    have hcov : (Set.univ : Set (X N)) ⊆ S₁ ∪ S₂ ∪ S₃ := by
      intro x _
      by_cases h1 : ‖x‖ ≤ r / 2
      · exact Or.inl (Or.inl h1)
      · push Not at h1
        by_cases h2 : ‖x‖ ≤ 2 * r
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
        · push Not at h2; exact Or.inr h2
    calc
      (∫⁻ x : X N, F x) = ∫⁻ x in Set.univ, F x := by simp
      _ ≤ ∫⁻ x in S₁ ∪ S₂ ∪ S₃, F x := lintegral_mono_set hcov
      _ ≤ (∫⁻ x in S₁ ∪ S₂, F x) + ∫⁻ x in S₃, F x := lintegral_union_le _ _ _
      _ ≤ (∫⁻ x in S₁, F x) + (∫⁻ x in S₂, F x) + ∫⁻ x in S₃, F x := by
        exact add_le_add (lintegral_union_le _ _ _) le_rfl
  -- Region 1: ‖x‖ ≤ r / 2 ⇒ ‖x - y‖ ≥ r / 2
  have hP₁ : (∫⁻ x in S₁, F x) ≤ ENNReal.ofReal (C₁ * r ^ (α - γ)) := by
    let _ : NeZero N := ⟨by omega⟩
    have hae : ∀ᵐ x : X N ∂volume.restrict S₁, x ≠ 0 := by
      exact ae_restrict_of_ae (by simp [ae_iff])
    have hpt : ∀ᵐ x : X N ∂volume.restrict S₁, F x ≤
        ENNReal.ofReal (TF046M.coeff N α * (1 / 2 : ℝ) ^ (α - (N : ℝ)) *
          r ^ (α - (N : ℝ)) * Kw) * ENNReal.ofReal (‖x‖ ^ (((N : ℝ) - γ) - (N : ℝ))) := by
      filter_upwards [ae_restrict_mem hS₁, hae] with x hx hx0
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hxy : r / 2 ≤ ‖x - y‖ := by
        have := norm_sub_norm_le y x
        rw [norm_sub_rev] at this
        linarith [show ‖x‖ ≤ r / 2 from hx]
      have hxy_ne : x - y ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (half_pos hr) hxy)
      have hk : K N α (x - y) ≤ TF046M.coeff N α * (1 / 2 : ℝ) ^ (α - (N : ℝ)) * r ^ (α - (N : ℝ)) := by
        rw [hK_eq _ hxy_ne]
        have h1 : ‖x - y‖ ^ (α - (N : ℝ)) ≤ (r / 2) ^ (α - (N : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (half_pos hr) hxy (by linarith)
        rw [show r / 2 = (1 / 2 : ℝ) * r by ring, Real.mul_rpow (by positivity) hr.le] at h1
        have := mul_le_mul_of_nonneg_left h1 hc_pos.le
        linarith
      have hwx : w x ≤ Kw * ‖x‖ ^ (((N : ℝ) - γ) - (N : ℝ)) := by
        have hsub : ((N : ℝ) - γ) - (N : ℝ) = -γ := by ring
        rw [hsub]
        exact (hw_dec x).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hxpos (by linarith) (by linarith)) hKw.le)
      calc
        K N α (x - y) * w x
          ≤ (TF046M.coeff N α * (1 / 2 : ℝ) ^ (α - (N : ℝ)) * r ^ (α - (N : ℝ))) *
              (Kw * ‖x‖ ^ (((N : ℝ) - γ) - (N : ℝ))) :=
            mul_le_mul hk hwx (hw_nn x) (by positivity)
        _ = (TF046M.coeff N α * (1 / 2 : ℝ) ^ (α - (N : ℝ)) * r ^ (α - (N : ℝ)) * Kw) *
              ‖x‖ ^ (((N : ℝ) - γ) - (N : ℝ)) := by ring
    calc
      (∫⁻ x in S₁, F x)
        ≤ ∫⁻ x in S₁, ENNReal.ofReal (TF046M.coeff N α * (1 / 2 : ℝ) ^ (α - (N : ℝ)) *
            r ^ (α - (N : ℝ)) * Kw) * ENNReal.ofReal (‖x‖ ^ (((N : ℝ) - γ) - (N : ℝ))) :=
          lintegral_mono_ae hpt
      _ = ENNReal.ofReal (TF046M.coeff N α * (1 / 2 : ℝ) ^ (α - (N : ℝ)) * r ^ (α - (N : ℝ)) * Kw) *
            ∫⁻ x in S₁, ENNReal.ofReal (‖x‖ ^ (((N : ℝ) - γ) - (N : ℝ))) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (TF046M.coeff N α * (1 / 2 : ℝ) ^ (α - (N : ℝ)) * r ^ (α - (N : ℝ)) * Kw) *
            ENNReal.ofReal (TF046M.area N * (r / 2) ^ ((N : ℝ) - γ) / ((N : ℝ) - γ)) := by
          rw [lintegral_norm_rpow_Iic hN (sub_pos.mpr hγN) (half_pos hr)]
      _ = ENNReal.ofReal (C₁ * r ^ (α - γ)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hpow : (r / 2) ^ ((N : ℝ) - γ) = (1 / 2 : ℝ) ^ ((N : ℝ) - γ) * r ^ ((N : ℝ) - γ) := by
            rw [show r / 2 = (1 / 2 : ℝ) * r by ring, Real.mul_rpow (by positivity) hr.le]
          have hrpow : r ^ (α - (N : ℝ)) * r ^ ((N : ℝ) - γ) = r ^ (α - γ) := by
            rw [← Real.rpow_add hr]; congr 1; ring
          unfold C₁
          rw [hpow]
          calc
            TF046M.coeff N α * (1 / 2 : ℝ) ^ (α - (N : ℝ)) * r ^ (α - (N : ℝ)) * Kw *
                (TF046M.area N * ((1 / 2 : ℝ) ^ ((N : ℝ) - γ) * r ^ ((N : ℝ) - γ)) / ((N : ℝ) - γ))
              = TF046M.coeff N α * (1 / 2 : ℝ) ^ (α - (N : ℝ)) * Kw *
                  (TF046M.area N * (1 / 2 : ℝ) ^ ((N : ℝ) - γ) / ((N : ℝ) - γ)) *
                  (r ^ (α - (N : ℝ)) * r ^ ((N : ℝ) - γ)) := by ring
            _ = _ := by rw [hrpow]
  -- Region 2: r / 2 < ‖x‖ ≤ 2r ⇒ w x ≤ Kw (r/2)^(-γ) and ‖x - y‖ ≤ 3r
  have hP₂ : (∫⁻ x in S₂, F x) ≤ ENNReal.ofReal (C₂ * r ^ (α - γ)) := by
    have hsub : S₂ ⊆ {x : X N | ‖x - y‖ ≤ 3 * r} := by
      intro x hx
      calc
        ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
        _ ≤ 2 * r + r := add_le_add hx.2 le_rfl
        _ = 3 * r := by ring
    have hpt : ∀ x ∈ S₂, F x ≤ ENNReal.ofReal (Kw * (1 / 2 : ℝ) ^ (-γ) * r ^ (-γ) *
        TF046M.coeff N α) * ENNReal.ofReal (‖x - y‖ ^ (α - (N : ℝ))) := by
      intro x hx
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hxpos : 0 < ‖x‖ := lt_trans (half_pos hr) hx.1
      have hwx : w x ≤ Kw * (1 / 2 : ℝ) ^ (-γ) * r ^ (-γ) := by
        have h1 : (1 + ‖x‖) ^ (-γ) ≤ (r / 2) ^ (-γ) :=
          Real.rpow_le_rpow_of_nonpos (half_pos hr) (by linarith [hx.1]) (by linarith)
        rw [show r / 2 = (1 / 2 : ℝ) * r by ring, Real.mul_rpow (by positivity) hr.le] at h1
        have := (hw_dec x).trans (mul_le_mul_of_nonneg_left h1 hKw.le)
        linarith
      have hk : K N α (x - y) ≤ TF046M.coeff N α * ‖x - y‖ ^ (α - (N : ℝ)) := by
        by_cases hxy : x - y = 0
        · simp [K, TF046.riesz, hxy]; positivity
        · rw [hK_eq _ hxy]
      calc
        K N α (x - y) * w x
          ≤ (TF046M.coeff N α * ‖x - y‖ ^ (α - (N : ℝ))) * (Kw * (1 / 2 : ℝ) ^ (-γ) * r ^ (-γ)) :=
            mul_le_mul hk hwx (hw_nn x) (by positivity)
        _ = (Kw * (1 / 2 : ℝ) ^ (-γ) * r ^ (-γ) * TF046M.coeff N α) * ‖x - y‖ ^ (α - (N : ℝ)) := by ring
    have hshift : (∫⁻ x in {x : X N | ‖x - y‖ ≤ 3 * r}, ENNReal.ofReal (‖x - y‖ ^ (α - (N : ℝ)))) =
        ∫⁻ z in {z : X N | ‖z‖ ≤ 3 * r}, ENNReal.ofReal (‖z‖ ^ (α - (N : ℝ))) := by
      have hm := measurePreserving_sub_right (volume : Measure (X N)) y
      rw [← hm.setLIntegral_comp_preimage_emb (measurableEmbedding_subRight y)
        (fun z => ENNReal.ofReal (‖z‖ ^ (α - (N : ℝ)))) {z : X N | ‖z‖ ≤ 3 * r}]
      rfl
    calc
      (∫⁻ x in S₂, F x)
        ≤ ∫⁻ x in S₂, ENNReal.ofReal (Kw * (1 / 2 : ℝ) ^ (-γ) * r ^ (-γ) *
            TF046M.coeff N α) * ENNReal.ofReal (‖x - y‖ ^ (α - (N : ℝ))) :=
          setLIntegral_mono' hS₂ hpt
      _ ≤ ∫⁻ x in {x : X N | ‖x - y‖ ≤ 3 * r}, ENNReal.ofReal (Kw * (1 / 2 : ℝ) ^ (-γ) * r ^ (-γ) *
            TF046M.coeff N α) * ENNReal.ofReal (‖x - y‖ ^ (α - (N : ℝ))) :=
          lintegral_mono_set hsub
      _ = ENNReal.ofReal (Kw * (1 / 2 : ℝ) ^ (-γ) * r ^ (-γ) * TF046M.coeff N α) *
            ∫⁻ z in {z : X N | ‖z‖ ≤ 3 * r}, ENNReal.ofReal (‖z‖ ^ (α - (N : ℝ))) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hshift]
      _ = ENNReal.ofReal (Kw * (1 / 2 : ℝ) ^ (-γ) * r ^ (-γ) * TF046M.coeff N α) *
            ENNReal.ofReal (TF046M.area N * (3 * r) ^ α / α) := by
          rw [lintegral_norm_rpow_Iic hN hα (by positivity)]
      _ = ENNReal.ofReal (C₂ * r ^ (α - γ)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hpow : (3 * r) ^ α = (3 : ℝ) ^ α * r ^ α := Real.mul_rpow (by positivity) hr.le
          have hrpow : r ^ (-γ) * r ^ α = r ^ (α - γ) := by
            rw [← Real.rpow_add hr]; congr 1; ring
          unfold C₂
          rw [hpow]
          calc
            Kw * (1 / 2 : ℝ) ^ (-γ) * r ^ (-γ) * TF046M.coeff N α *
                (TF046M.area N * ((3 : ℝ) ^ α * r ^ α) / α)
              = Kw * (1 / 2 : ℝ) ^ (-γ) * TF046M.coeff N α *
                  (TF046M.area N * (3 : ℝ) ^ α / α) * (r ^ (-γ) * r ^ α) := by ring
            _ = _ := by rw [hrpow]
  -- Region 3: ‖x‖ > 2r ⇒ ‖x - y‖ ≥ ‖x‖ / 2
  have hP₃ : (∫⁻ x in S₃, F x) ≤ ENNReal.ofReal (C₃ * r ^ (α - γ)) := by
    have hpt : ∀ x ∈ S₃, F x ≤ ENNReal.ofReal (TF046M.coeff N α * (1 / 2 : ℝ) ^ (α - (N : ℝ)) * Kw) *
        ENNReal.ofReal (‖x‖ ^ (-(γ - α) - (N : ℝ))) := by
      intro x hx
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hxpos : 0 < ‖x‖ := lt_trans (mul_pos (by norm_num : (0 : ℝ) < 2) hr) hx
      have hxy : ‖x‖ / 2 ≤ ‖x - y‖ := by
        have := norm_sub_norm_le x y
        linarith [show 2 * r < ‖x‖ from hx]
      have hxy_ne : x - y ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (half_pos hxpos) hxy)
      have hk : K N α (x - y) ≤ TF046M.coeff N α * (1 / 2 : ℝ) ^ (α - (N : ℝ)) * ‖x‖ ^ (α - (N : ℝ)) := by
        rw [hK_eq _ hxy_ne]
        have h1 : ‖x - y‖ ^ (α - (N : ℝ)) ≤ (‖x‖ / 2) ^ (α - (N : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (half_pos hxpos) hxy (by linarith)
        rw [show ‖x‖ / 2 = (1 / 2 : ℝ) * ‖x‖ by ring, Real.mul_rpow (by positivity) hxpos.le] at h1
        have := mul_le_mul_of_nonneg_left h1 hc_pos.le
        linarith
      have hwx : w x ≤ Kw * ‖x‖ ^ (-γ) :=
        (hw_dec x).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hxpos (by linarith) (by linarith)) hKw.le)
      have hcomb : ‖x‖ ^ (α - (N : ℝ)) * ‖x‖ ^ (-γ) = ‖x‖ ^ (-(γ - α) - (N : ℝ)) := by
        rw [← Real.rpow_add hxpos]; congr 1; ring
      calc
        K N α (x - y) * w x
          ≤ (TF046M.coeff N α * (1 / 2 : ℝ) ^ (α - (N : ℝ)) * ‖x‖ ^ (α - (N : ℝ))) *
              (Kw * ‖x‖ ^ (-γ)) := mul_le_mul hk hwx (hw_nn x) (by positivity)
        _ = (TF046M.coeff N α * (1 / 2 : ℝ) ^ (α - (N : ℝ)) * Kw) *
              (‖x‖ ^ (α - (N : ℝ)) * ‖x‖ ^ (-γ)) := by ring
        _ = _ := by rw [hcomb]
    calc
      (∫⁻ x in S₃, F x)
        ≤ ∫⁻ x in S₃, ENNReal.ofReal (TF046M.coeff N α * (1 / 2 : ℝ) ^ (α - (N : ℝ)) * Kw) *
            ENNReal.ofReal (‖x‖ ^ (-(γ - α) - (N : ℝ))) := setLIntegral_mono' hS₃ hpt
      _ ≤ ∫⁻ x in {x : X N | 2 * r ≤ ‖x‖},
            ENNReal.ofReal (TF046M.coeff N α * (1 / 2 : ℝ) ^ (α - (N : ℝ)) * Kw) *
              ENNReal.ofReal (‖x‖ ^ (-(γ - α) - (N : ℝ))) :=
          lintegral_mono_set fun x (hx : 2 * r < ‖x‖) => hx.le
      _ = ENNReal.ofReal (TF046M.coeff N α * (1 / 2 : ℝ) ^ (α - (N : ℝ)) * Kw) *
            ENNReal.ofReal (TF046M.area N * (2 * r) ^ (-(γ - α)) / (γ - α)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_norm_rpow_Ici hN (sub_pos.mpr hαγ) (by positivity)]
      _ = ENNReal.ofReal (C₃ * r ^ (α - γ)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hpow : (2 * r) ^ (-(γ - α)) = (2 : ℝ) ^ (α - γ) * r ^ (α - γ) := by
            rw [show -(γ - α) = α - γ by ring, Real.mul_rpow (by positivity) hr.le]
          unfold C₃
          rw [hpow]; ring
  calc
    (∫⁻ x : X N, F x)
      ≤ (∫⁻ x in S₁, F x) + (∫⁻ x in S₂, F x) + ∫⁻ x in S₃, F x := hsplit
    _ ≤ ENNReal.ofReal (C₁ * r ^ (α - γ)) + ENNReal.ofReal (C₂ * r ^ (α - γ)) +
          ENNReal.ofReal (C₃ * r ^ (α - γ)) := add_le_add (add_le_add hP₁ hP₂) hP₃
    _ = ENNReal.ofReal ((C₁ + C₂ + C₃) * r ^ (α - γ)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

set_option maxHeartbeats 800000 in
/-- For `p = 4/3, q = 4`, `0 < α < min (bound N (4/3)) (N/4)`, any `f ∈ L²` with `S.operator f = f`
has `v = √(Wnorm) * f ∈ L¹` and `v =ᵐ Wnorm * (K * v)`. -/
lemma eigen_v_integrable {N : ℕ} {α : ℝ} (hN : 2 ≤ N)
    (hα : 0 < α) (hαb : α < bound N (4 / 3)) (hα4 : α < (N : ℝ) / 4)
    {u : X N → ℝ} (hu : actual N α (4 / 3) 4 u)
    {S : TF046S.Schur N} (hSA : S.A = TF046S.weighted α (Wnorm N α (4 / 3) 4 u))
    {f : TF046.L N} (hf : S.operator f = f) :
    let W := Wnorm N α (4 / 3) 4 u
    let v : X N → ℝ := fun x => Real.sqrt (W x) * f x
    Integrable v volume ∧
      (∀ᵐ x ∂volume, v x = W x * ∫ y : X N, K N α (x - y) * v y) ∧
      (∀ᵐ x ∂volume, |v x| ≤ W x * ∫ y : X N, K N α (x - y) * |v y|) := by
  intro W v
  have hp : (1 : ℝ) < 4 / 3 := by norm_num
  have hp2 : (4 / 3 : ℝ) < 2 := by norm_num
  have hq : 2 * (4 / 3 : ℝ) < 4 := by norm_num
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hαN : α < (N : ℝ) := lt_of_lt_of_le hαb bound_le_N
  have hWpos : ∀ x, 0 < W x := Wnorm_pos hN hp hp2 hq hα hαb hu
  have hWcont : Continuous W := Wnorm_continuous hN hp hp2 hq hα hαb hu
  have hWmeas : Measurable W := hWcont.measurable
  have hsqWmeas : Measurable (fun x => Real.sqrt (W x)) := hWmeas.sqrt
  have hf_meas : AEStronglyMeasurable f volume := (Lp.memLp f).aestronglyMeasurable
  have hv_meas : AEStronglyMeasurable v volume := hsqWmeas.aestronglyMeasurable.mul hf_meas
  have hK_nn : ∀ z : X N, 0 ≤ K N α z := fun z => TF046S.riesz_pos hα hαN z
  have hK_meas : Measurable (fun z : X N × X N => K N α (z.1 - z.2)) :=
    (TF046S.riesz_meas N α).comp (measurable_fst.sub measurable_snd)
  -- Pointwise equation from S.operator_ae
  have hfeq : ∀ᵐ x ∂volume, f x = Real.sqrt (W x) * ∫ y : X N, K N α (x - y) * v y := by
    have hae := S.operator_ae f
    rw [hf] at hae
    filter_upwards [hae] with x hx
    rw [hx, TF046S.Schur.op, hSA]
    simp only [TF046S.weighted, ← integral_const_mul]
    congr 1; funext y; simp only [v, K]; ring
  have hveq : ∀ᵐ x ∂volume, v x = W x * ∫ y : X N, K N α (x - y) * v y := by
    filter_upwards [hfeq] with x hx
    dsimp only [v]
    rw [hx, ← mul_assoc, Real.mul_self_sqrt (hWpos x).le]
  -- L¹ integrability via W(x) ≤ KW (1+‖x‖)^(-N/2) and Tonelli + Cauchy-Schwarz
  obtain ⟨KW, hKW, hWdec⟩ := Wnorm_decay_half_N hN hα hαb hu
  have hγ_gt : α < (N : ℝ) / 2 := by linarith
  have hγ_lt : (N : ℝ) / 2 < (N : ℝ) := by linarith
  obtain ⟨Cfar, hCfar, hfar⟩ := conv_decay_far hN hα hγ_gt hγ_lt hKW (fun x => (hWpos x).le) hWdec
  -- Also uniform bound for ‖y‖ ≤ 1 using column_bound
  obtain ⟨K₁, hK₁, hcol⟩ := column_bound hN (show 0 < (N : ℝ) / 2 by positivity) hγ_lt hKW
  have hcol_y : ∀ y : X N, (∫⁻ x : X N, ENNReal.ofReal (K N α (x - y) * W x)) ≤
      ENNReal.ofReal (TF046M.mass N α * KW + K₁ * α) := by
    intro y
    refine hcol α hα (by linarith) W KW hKW.le hWmeas (fun x => (hWpos x).le) (fun x => ?_) hWdec y
    have h1 : (1 + ‖x‖) ^ (-((N : ℝ) / 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by linarith)
    nlinarith [hWdec x, hKW]
  let C_all : ℝ := max ((TF046M.mass N α * KW + K₁ * α) * (2 : ℝ) ^ ((N : ℝ) / 2 - α))
    (Cfar * (2 : ℝ) ^ ((N : ℝ) / 2 - α))
  have hmass_nn : 0 ≤ TF046M.mass N α := by
    unfold TF046M.mass
    have h1 : 0 < Real.Gamma (((N : ℝ) - α) / 2) := Real.Gamma_pos_of_pos (by linarith)
    have h2 : 0 < Real.Gamma ((N : ℝ) / 2) := Real.Gamma_pos_of_pos (by linarith)
    have h3 : 0 < Real.Gamma (α / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  have hCall : 0 < C_all := lt_max_of_lt_right (mul_pos hCfar (by positivity))
  have hconv_all : ∀ y : X N, (∫⁻ x : X N, ENNReal.ofReal (K N α (x - y) * W x)) ≤
      ENNReal.ofReal (C_all * (1 + ‖y‖) ^ (α - (N : ℝ) / 2)) := by
    intro y
    have h1y : 0 < 1 + ‖y‖ := by positivity
    by_cases hy : ‖y‖ ≤ 1
    · refine (hcol_y y).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : (2 : ℝ) ^ (α - (N : ℝ) / 2) ≤ (1 + ‖y‖) ^ (α - (N : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos h1y (by linarith) (by linarith)
      have h2 : (2 : ℝ) ^ ((N : ℝ) / 2 - α) * (2 : ℝ) ^ (α - (N : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; simp
      calc
        TF046M.mass N α * KW + K₁ * α
          = (TF046M.mass N α * KW + K₁ * α) * (2 : ℝ) ^ ((N : ℝ) / 2 - α) *
              (2 : ℝ) ^ (α - (N : ℝ) / 2) := by rw [mul_assoc, h2, mul_one]
        _ ≤ C_all * (2 : ℝ) ^ (α - (N : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ C_all * (1 + ‖y‖) ^ (α - (N : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left h1 hCall.le
    · push Not at hy
      refine (hfar y hy.le).trans (ENNReal.ofReal_le_ofReal ?_)
      have hypos : 0 < ‖y‖ := by linarith
      have h1 : (2 * ‖y‖) ^ (α - (N : ℝ) / 2) ≤ (1 + ‖y‖) ^ (α - (N : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos h1y (by linarith) (by linarith)
      rw [Real.mul_rpow (by norm_num) hypos.le] at h1
      have h2 : (2 : ℝ) ^ ((N : ℝ) / 2 - α) * (2 : ℝ) ^ (α - (N : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; simp
      calc
        Cfar * ‖y‖ ^ (α - (N : ℝ) / 2)
          = (Cfar * (2 : ℝ) ^ ((N : ℝ) / 2 - α)) *
              ((2 : ℝ) ^ (α - (N : ℝ) / 2) * ‖y‖ ^ (α - (N : ℝ) / 2)) := by
            calc Cfar * ‖y‖ ^ (α - (N : ℝ) / 2)
                = Cfar * ((2 : ℝ) ^ ((N : ℝ) / 2 - α) * (2 : ℝ) ^ (α - (N : ℝ) / 2)) *
                    ‖y‖ ^ (α - (N : ℝ) / 2) := by rw [h2, mul_one]
              _ = _ := by ring
        _ ≤ C_all * ((2 : ℝ) ^ (α - (N : ℝ) / 2) * ‖y‖ ^ (α - (N : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ ≤ C_all * (1 + ‖y‖) ^ (α - (N : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left h1 hCall.le
  -- Now bound ∫⁻ x, ENNReal.ofReal |v x| via Tonelli + Cauchy-Schwarz
  have hv_int : Integrable v volume := by
    refine ⟨hv_meas, ?_⟩
    change (∫⁻ x : X N, ‖v x‖ₑ) < ∞
    simp_rw [Real.eNorm_eq_ofReal_abs]
    -- First show |v x| ≤ W x * ∫ y, K(x-y) * |v y| in lintegral
    have hpt_lin : ∀ᵐ x ∂volume, ENNReal.ofReal |v x| ≤
        ∫⁻ y : X N, ENNReal.ofReal (W x * K N α (x - y) * Real.sqrt (W y) * |f y|) := by
      filter_upwards [hveq, S.A_int f] with x hx hint_x
      rw [hx, abs_mul, abs_of_pos (hWpos x)]
      have hint_v : Integrable (fun y => K N α (x - y) * v y) volume := by
        have h1 : (fun y => K N α (x - y) * v y) =
            fun y => (Real.sqrt (W x))⁻¹ * (S.A x y * f y) := by
          funext y
          rw [hSA]
          simp only [TF046S.weighted, v, K]
          have hsq : Real.sqrt (W x) ≠ 0 := (Real.sqrt_pos.mpr (hWpos x)).ne'
          field_simp [hsq]; dsimp only [W]; ring
        rw [h1]
        exact hint_x.const_mul _
      have habs : |∫ y, K N α (x - y) * v y| ≤ ∫ y, |K N α (x - y) * v y| :=
        abs_integral_le_integral_abs
      have hmul : W x * |∫ y, K N α (x - y) * v y| ≤ ∫ y, W x * K N α (x - y) * Real.sqrt (W y) * |f y| := by
        calc
          W x * |∫ y, K N α (x - y) * v y|
            ≤ W x * ∫ y, |K N α (x - y) * v y| := mul_le_mul_of_nonneg_left habs (hWpos x).le
          _ = ∫ y, W x * |K N α (x - y) * v y| := (integral_const_mul _ _).symm
          _ = ∫ y, W x * K N α (x - y) * Real.sqrt (W y) * |f y| := by
              congr 1; funext y
              simp only [v, abs_mul, abs_of_nonneg (hK_nn _), abs_of_nonneg (Real.sqrt_nonneg _)]
              ring
      have hint_rhs : Integrable (fun y => W x * K N α (x - y) * Real.sqrt (W y) * |f y|) volume := by
        have hcongr : (fun y => W x * K N α (x - y) * Real.sqrt (W y) * |f y|) =
            fun y => W x * |K N α (x - y) * v y| := by
          funext y
          simp only [v, abs_mul, abs_of_nonneg (hK_nn _), abs_of_nonneg (Real.sqrt_nonneg _)]
          ring
        rw [hcongr]
        exact hint_v.abs.const_mul _
      calc
        ENNReal.ofReal (W x * |∫ y, K N α (x - y) * v y|)
          ≤ ENNReal.ofReal (∫ y, W x * K N α (x - y) * Real.sqrt (W y) * |f y|) :=
            ENNReal.ofReal_le_ofReal hmul
        _ = ∫⁻ y, ENNReal.ofReal (W x * K N α (x - y) * Real.sqrt (W y) * |f y|) :=
            ofReal_integral_eq_lintegral_ofReal hint_rhs
              (.of_forall fun y =>
                mul_nonneg (mul_nonneg (mul_nonneg (hWpos x).le (hK_nn _)) (Real.sqrt_nonneg _))
                  (abs_nonneg _))
    have hton : (∫⁻ x : X N, ∫⁻ y : X N,
          ENNReal.ofReal (W x * K N α (x - y) * Real.sqrt (W y) * |f y|)) =
        ∫⁻ y : X N, ENNReal.ofReal (Real.sqrt (W y) * |f y|) *
          ∫⁻ x : X N, ENNReal.ofReal (K N α (x - y) * W x) := by
      have haemeas : AEMeasurable (fun z : X N × X N =>
          ENNReal.ofReal (W z.1 * K N α (z.1 - z.2) * Real.sqrt (W z.2) * |f z.2|))
          (volume.prod volume) := by
        refine ENNReal.measurable_ofReal.comp_aemeasurable ?_
        exact (((hWmeas.comp measurable_fst).aemeasurable.mul hK_meas.aemeasurable).mul
          (hsqWmeas.comp measurable_snd).aemeasurable).mul
          (hf_meas.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).norm
      rw [lintegral_lintegral_swap haemeas]
      congr 1; funext y
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1; funext x
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have hsqW_dec : ∀ y : X N, Real.sqrt (W y) ≤ Real.sqrt KW * (1 + ‖y‖) ^ (-(N : ℝ) / 4) := by
      intro y
      have h1y : 0 < 1 + ‖y‖ := by positivity
      calc
        Real.sqrt (W y) ≤ Real.sqrt (KW * (1 + ‖y‖) ^ (-((N : ℝ) / 2))) :=
          Real.sqrt_le_sqrt (hWdec y)
        _ = Real.sqrt KW * Real.sqrt ((1 + ‖y‖) ^ (-((N : ℝ) / 2))) :=
          Real.sqrt_mul hKW.le _
        _ = Real.sqrt KW * (1 + ‖y‖) ^ (-(N : ℝ) / 4) := by
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h1y.le]
          congr 1; ring
    let g : X N → ℝ := fun y => (Real.sqrt KW * C_all) * (1 + ‖y‖) ^ (α - 3 * (N : ℝ) / 4)
    have hg_sq : Integrable (fun y : X N => (g y) ^ 2) volume := by
      have hdec := integrable_one_add_norm_rpow hN (s := 3 * (N : ℝ) / 2 - 2 * α) (by linarith)
      have heq : (fun y : X N => (g y) ^ 2) =
          fun y : X N => (Real.sqrt KW * C_all) ^ 2 * (1 + ‖y‖) ^ (-(3 * (N : ℝ) / 2 - 2 * α)) := by
        funext y
        dsimp only [g]
        rw [mul_pow, ← Real.rpow_natCast ((1 + ‖y‖) ^ _) 2, ← Real.rpow_mul (by positivity)]
        congr 2; push_cast; ring
      rw [heq]
      exact hdec.const_mul _
    have hfg_int : Integrable (fun y : X N => g y * |f y|) volume := by
      have hg_meas : AEStronglyMeasurable g volume :=
        ((continuous_const.add continuous_norm).rpow_const fun y =>
          Or.inl (show 1 + ‖y‖ ≠ 0 by linarith [norm_nonneg y])).aestronglyMeasurable.const_mul _
      have hg_mem : MemLp g 2 volume := (memLp_two_iff_integrable_sq hg_meas).mpr hg_sq
      have hf_mem : MemLp (fun y => |f y|) 2 volume := (Lp.memLp f).abs
      exact hg_mem.integrable_mul hf_mem
    have hbound : (∫⁻ y : X N, ENNReal.ofReal (Real.sqrt (W y) * |f y|) *
          ∫⁻ x : X N, ENNReal.ofReal (K N α (x - y) * W x)) ≤
        ∫⁻ y : X N, ENNReal.ofReal (g y * |f y|) := by
      refine lintegral_mono fun y => ?_
      refine (mul_le_mul_right (hconv_all y) _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have h1y : 0 < 1 + ‖y‖ := by positivity
      have hcomb : (1 + ‖y‖) ^ (-(N : ℝ) / 4) * (1 + ‖y‖) ^ (α - (N : ℝ) / 2) =
          (1 + ‖y‖) ^ (α - 3 * (N : ℝ) / 4) := by
        rw [← Real.rpow_add h1y]; congr 1; ring
      calc
        Real.sqrt (W y) * |f y| * (C_all * (1 + ‖y‖) ^ (α - (N : ℝ) / 2))
          ≤ (Real.sqrt KW * (1 + ‖y‖) ^ (-(N : ℝ) / 4)) * |f y| *
              (C_all * (1 + ‖y‖) ^ (α - (N : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hsqW_dec y) (abs_nonneg _)) (by positivity)
        _ = (Real.sqrt KW * C_all) *
              ((1 + ‖y‖) ^ (-(N : ℝ) / 4) * (1 + ‖y‖) ^ (α - (N : ℝ) / 2)) * |f y| := by ring
        _ = g y * |f y| := by rw [hcomb]
    have hfin : (∫⁻ y : X N, ENNReal.ofReal (g y * |f y|)) < ∞ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hfg_int (.of_forall fun y => by
        dsimp only [g]; positivity)]
      exact ENNReal.ofReal_lt_top
    calc
      (∫⁻ x : X N, ENNReal.ofReal |v x|)
        ≤ ∫⁻ x : X N, ∫⁻ y : X N,
            ENNReal.ofReal (W x * K N α (x - y) * Real.sqrt (W y) * |f y|) :=
          lintegral_mono_ae hpt_lin
      _ = ∫⁻ y : X N, ENNReal.ofReal (Real.sqrt (W y) * |f y|) *
            ∫⁻ x : X N, ENNReal.ofReal (K N α (x - y) * W x) := hton
      _ ≤ ∫⁻ y : X N, ENNReal.ofReal (g y * |f y|) := hbound
      _ < ∞ := hfin
  refine ⟨hv_int, hveq, ?_⟩
  filter_upwards [hveq] with x hx
  rw [hx, abs_mul, abs_of_pos (hWpos x)]
  refine mul_le_mul_of_nonneg_left ?_ (hWpos x).le
  calc
    |∫ y : X N, K N α (x - y) * v y|
      ≤ ∫ y : X N, |K N α (x - y) * v y| := abs_integral_le_integral_abs
    _ = ∫ y : X N, K N α (x - y) * |v y| := by
        congr 1; funext y
        rw [abs_mul, abs_of_nonneg (hK_nn _)]

end TF048Smooth
end


