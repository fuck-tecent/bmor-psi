import Conjectures.Tfc.Tf034.Case2Defs
import Conjectures.Tfc.Tf022Part03

open MeasureTheory Set Filter TF022Prior
open scoped Topology

noncomputable section

namespace Tf034Case2

private theorem bubbleScale_pos {N : ℕ} {α : ℝ} (hN : 1 ≤ N) (hα0 : 0 < α)
    (hαN : α < (N : ℝ)) : 0 < bubbleScale N α := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  unfold bubbleScale CriticalScale.bubbleScale
  apply Real.rpow_pos_of_pos
  exact div_pos (Real.Gamma_pos_of_pos (by linarith))
    (mul_pos (Real.rpow_pos_of_pos zero_lt_two α) (Real.Gamma_pos_of_pos (by linarith)))

private theorem joint_bridge_control {p q r M w V : ℝ}
    (hr : 2 < r) (hq : r < q) (hM : 0 < M) (hm : M ^ (q - r) ≤ 2) (hw : 0 < w)
    (he : M ^ (2 - q) * w + w ^ (q - 1) = V * w ^ (p - 1)) :
    w ^ (q - p) ≤ V ∧ w ^ (r - p) ≤ 2 * V := by
  have h₁ : w ^ (q - 1) ≤ V * w ^ (p - 1) := by
    rw [← he]
    exact le_add_of_nonneg_left (by positivity)
  have h₂ : M ^ (2 - q) * w ≤ V * w ^ (p - 1) := by
    rw [← he]
    exact le_add_of_nonneg_right (by positivity)
  have hmul (c : ℝ) : w ^ (c - p) * w ^ (p - 1) = w ^ (c - 1) := by
    rw [← Real.rpow_add hw]
    congr 1
    ring
  have hc := Real.rpow_pos_of_pos hw (p - 1)
  refine ⟨le_of_mul_le_mul_right ((hmul q).trans_le h₁) hc, ?_⟩
  apply le_of_mul_le_mul_right _ hc
  rw [hmul, mul_assoc]
  rcases le_total (M * w) 1 with h | h
  · have ht := Real.rpow_le_one (mul_pos hM hw).le h (sub_nonneg.mpr hr.le)
    have hpow : (M * w) ^ (r - 2) * (M ^ (q - r) * (M ^ (2 - q) * w)) = w ^ (r - 1) := by
      rw [Real.mul_rpow hM.le hw.le, ← mul_assoc (M ^ (q - r)), ← Real.rpow_add hM,
        mul_mul_mul_comm, ← Real.rpow_add hM, show r - 2 + (q - r + (2 - q)) = 0 by ring,
        Real.rpow_zero, one_mul, ← Real.rpow_add_one hw.ne', show r - 2 + 1 = r - 1 by ring]
    calc
      _ = _ := hpow.symm
      _ ≤ M ^ (q - r) * (M ^ (2 - q) * w) := mul_le_of_le_one_left (by positivity) ht
      _ ≤ _ := mul_le_mul hm h₂ (by positivity) (by norm_num)
  · have ht := Real.one_le_rpow h (sub_nonneg.mpr hq.le)
    calc
      _ ≤ (M * w) ^ (q - r) * w ^ (r - 1) := le_mul_of_one_le_left (by positivity) ht
      _ = M ^ (q - r) * w ^ (q - 1) := by
        rw [Real.mul_rpow hM.le hw.le, mul_assoc, ← Real.rpow_add hw,
          show q - r + (r - 1) = q - 1 by ring]
      _ ≤ _ := mul_le_mul hm h₁ (by positivity) (by norm_num)

private theorem joint_bridge_pointwise {n α a δ p q M w V R : ℝ}
    (hN : 0 < n) (hα : 0 < α) (hαn : α < n) (ha0 : 0 < a) (hδ : 0 < δ)
    (hp : 2 < p) (hq : 2 * n * p / (n + α) < q) (hqa : q < p + p / a)
    (hM : 0 < M) (hscale : M ^ (q - 2 * n * p / (n + α)) ≤ 2)
    (hw : 0 ≤ w) (hw1 : w ≤ 1) (hV : 0 ≤ V)
    (he : M ^ (2 - q) * w + w ^ (q - 1) = V * w ^ (p - 1)) :
    w ^ p ≤ V ^ a ∧
      (0 < R → (w ^ p) ^ (2 * n / (n + α)) * R ^ n ≤ (δ / 2) ^ (n / α) →
        w ^ p ≤ δ * R ^ (-α) * V) := by
  let r := 2 * n * p / (n + α)
  have hp0 : 0 < p := by linarith
  have hna : 0 < n + α := add_pos hN hα
  have hpr : p < r := by
    dsimp only [r]
    rw [lt_div_iff₀ hna]
    nlinarith
  rcases hw.eq_or_lt with hz | hw0
  · rw [← hz, Real.zero_rpow hp0.ne']
    exact ⟨Real.rpow_nonneg hV _, fun _ _ => by positivity⟩
  obtain ⟨h₁, h₂⟩ := joint_bridge_control (hp.trans hpr) hq hM hscale hw0 he
  have hqa' : (q - p) * a < p := (lt_div_iff₀ ha0).mp (by linarith)
  constructor
  · calc
      w ^ p ≤ w ^ ((q - p) * a) := Real.rpow_le_rpow_of_exponent_ge hw0 hw1 hqa'.le
      _ = (w ^ (q - p)) ^ a := Real.rpow_mul hw _ _
      _ ≤ V ^ a := Real.rpow_le_rpow (by positivity) h₁ ha0.le
  · intro hR htail
    have hpow_r : (w ^ p) ^ (2 * n / (n + α)) = w ^ r := by
      rw [← Real.rpow_mul hw]
      congr 1
      dsimp only [r]
      ring
    rw [hpow_r] at htail
    have ht := Real.rpow_le_rpow (by positivity) htail (div_pos hα hN).le
    have hrs : r * (α / n) = 2 * p - r := by
      dsimp only [r]
      field_simp
      ring
    rw [Real.mul_rpow (by positivity : 0 ≤ w ^ r) (by positivity : 0 ≤ R ^ n),
      ← Real.rpow_mul hw, ← Real.rpow_mul hR.le, ← Real.rpow_mul (by positivity : 0 ≤ δ / 2),
      show (n / α) * (α / n) = 1 by field_simp, Real.rpow_one, hrs,
      show n * (α / n) = α by field_simp] at ht
    rw [Real.rpow_neg hR.le, mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc
      w ^ p * R ^ α = w ^ (r - p) * (w ^ (2 * p - r) * R ^ α) := by
        rw [← mul_assoc, ← Real.rpow_add hw0, show r - p + (2 * p - r) = p by ring]
      _ ≤ (2 * V) * (δ / 2) := mul_le_mul h₂ ht (by positivity) (by positivity)
      _ = δ * V := by ring

private theorem joint_profile_envelope
    {N : ℕ} {α : ℝ} (hN : 1 ≤ N) (hα0 : 0 < α) (hαN : α < (N : ℝ))
    {p q M : ℕ → ℝ} {w V : ℕ → TfcTf000.Profile N}
    (hp : ∀ j, 2 < p j) (hp_lim : Tendsto p atTop (𝓝 2))
    (hq : ∀ j, 2 * (N : ℝ) * p j / ((N : ℝ) + α) < q j)
    (hq_lim : Tendsto q atTop (𝓝 (4 * (N : ℝ) / ((N : ℝ) + α))))
    (hM_pos : ∀ j, 0 < M j)
    (hlog : Tendsto (fun j => (q j - 2 * (N : ℝ) * p j / ((N : ℝ) + α)) *
      Real.log (M j)) atTop (𝓝 0))
    (hcap : ∀ j x, 0 ≤ w j x ∧ w j x ≤ 1)
    (hmono : ∀ j, ∀ x y : TfcTf000.Space N, ‖x‖ ≤ ‖y‖ → w j y ≤ w j x)
    (hsup : ∀ j, ∃ B : ℝ, ∀ x, B ≤ ‖x‖ → w j x = 0)
    (hρ_Lt : Tendsto (fun j => eLpNorm
      (fun x : Euc N => (w j x) ^ (p j) - bubbleRho N α x)
      (ENNReal.ofReal (2 * (N : ℝ) / ((N : ℝ) + α))) volume) atTop (𝓝 0))
    (hconv : ∀ j x, V j x = ∫ y, TfcTf000.rieszKernel N α (x - y) * (w j y) ^ (p j)
      ∂TfcTf000.lebesgue N)
    (heq : ∀ j, ∀ᵐ x ∂TfcTf000.lebesgue N,
      M j ^ (2 - q j) * w j x + (w j x) ^ (q j - 1) = V j x * (w j x) ^ (p j - 1)) :
    ∃ β C : ℝ, (N : ℝ) < β ∧ 1 ≤ C ∧ ∀ᶠ j in atTop, ∀ x : Euc N,
      (w j x) ^ (p j) ≤ C * (1 + ‖x‖) ^ (-β) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := hα0.trans hαN
  have hm : 0 < (N : ℝ) - α := sub_pos.mpr hαN
  have hna : 0 < (N : ℝ) + α := add_pos hNpos hα0
  let a : ℝ := (2 * (N : ℝ) + α) / (2 * ((N : ℝ) - α))
  have ha_lo : (N : ℝ) / ((N : ℝ) - α) < a := by
    dsimp only [a]
    rw [div_lt_div_iff₀ hm (by positivity)]
    nlinarith
  have ha_hi : a < ((N : ℝ) + α) / ((N : ℝ) - α) := by
    dsimp only [a]
    rw [div_lt_div_iff₀ (by positivity) hm]
    nlinarith
  have ha0 : 0 < a := (div_pos hNpos hm).trans ha_lo
  have ht_ge : (1 : ℝ) ≤ 2 * (N : ℝ) / ((N : ℝ) + α) := by
    rw [le_div_iff₀ hna]
    linarith
  have hr0_lt : 4 * (N : ℝ) / ((N : ℝ) + α) < 2 + 2 / a := by
    have hinv : ((N : ℝ) - α) / ((N : ℝ) + α) < 1 / a := by
      rw [div_lt_div_iff₀ hna ha0, one_mul, mul_comm]
      exact (lt_div_iff₀ hm).mp ha_hi
    have hdiff : 4 * (N : ℝ) / ((N : ℝ) + α) - 2 = 2 * (((N : ℝ) - α) / ((N : ℝ) + α)) := by
      field_simp
      ring
    have h2 : 2 * (1 / a) = 2 / a := by ring
    linarith
  have hup_lim : Tendsto (fun j => (p j + p j / a) - q j) atTop
      (𝓝 ((2 + 2 / a) - 4 * (N : ℝ) / ((N : ℝ) + α))) :=
    (hp_lim.add (hp_lim.div_const a)).sub hq_lim
  have hq_lt_up : ∀ᶠ j in atTop, q j < p j + p j / a := by
    filter_upwards [hup_lim.eventually (Ioi_mem_nhds (sub_pos.mpr hr0_lt))] with j hj
    exact sub_pos.mp hj
  have hM_scale : Tendsto (fun j => (M j) ^ (q j - 2 * (N : ℝ) * p j / ((N : ℝ) + α)))
      atTop (𝓝 1) := by
    have hh := hlog.rexp
    rw [Real.exp_zero] at hh
    exact hh.congr fun j => by rw [Real.rpow_def_of_pos (hM_pos j), mul_comm]
  obtain ⟨β, δ, hβ, hδ, hboost⟩ := TF022B.boosted_density_ae hN hα0 hαN ha_lo
  let η : ℝ := (δ / 2) ^ ((N : ℝ) / α)
  have hη : 0 < η := by dsimp only [η]; positivity
  let ρ : ℕ → TfcTf000.Profile N := fun j x => (w j x) ^ (p j)
  have hρ_nn : ∀ j x, 0 ≤ ρ j x := fun j x => Real.rpow_nonneg (hcap j x).1 (p j)
  have hρ_mono : ∀ j, ∀ x y : TfcTf000.Space N, ‖x‖ ≤ ‖y‖ → ρ j y ≤ ρ j x := fun j x y hxy =>
    Real.rpow_le_rpow (hcap j y).1 (hmono j x y hxy) (by linarith [hp j])
  have hρ_sup : ∀ j, ∃ B : ℝ, ∀ x, B ≤ ‖x‖ → ρ j x = 0 := by
    intro j
    obtain ⟨B, hB⟩ := hsup j
    refine ⟨B, fun x hx => ?_⟩
    dsimp only [ρ]
    rw [hB x hx, Real.zero_rpow (by linarith [hp j] : p j ≠ 0)]
  obtain ⟨T, hT, htail⟩ := TF022B.radial_tight ht_ge hρ_nn hρ_mono hρ_sup hρ_Lt hη
  obtain ⟨C, hC, hpow⟩ := hboost T hT
  refine ⟨β, C, hβ, hC, ?_⟩
  filter_upwards [htail, hq_lt_up, hM_scale.eventually_lt_const (by norm_num : (1 : ℝ) < 2)]
    with j htailj hqj hMj
  have hVp : ∀ x, 0 ≤ V j x := fun x => by
    rw [hconv j x]
    exact integral_nonneg fun y => mul_nonneg (TfcTf000.rieszKernel_nonneg hα0 hαN _) (hρ_nn j y)
  have hb : ∀ᵐ x ∂TfcTf000.lebesgue N,
      ρ j x ≤ (V j x) ^ a ∧ (T ≤ ‖x‖ → ρ j x ≤ δ * ‖x‖ ^ (-α) * V j x) := by
    filter_upwards [heq j] with x hx
    have h := joint_bridge_pointwise (R := ‖x‖) hNpos hα0 hαN ha0 hδ (hp j) (hq j) hqj (hM_pos j) hMj.le
      (hcap j x).1 (hcap j x).2 (hVp x) hx
    exact ⟨h.1, fun htx => h.2 (hT.trans_le htx) (htailj x htx)⟩
  exact hpow (ρ j) (V j) (hconv j)
    (fun x => ⟨hρ_nn j x, Real.rpow_le_one (hcap j x).1 (hcap j x).2 (by linarith [hp j])⟩)
    (hρ_sup j) (hb.mono fun _ h => h.2) (hb.mono fun _ h => h.1) (hρ_mono j)

private theorem joint_boundary_scale_identity {n α p r q M R : ℝ}
    (hα : 0 < α) (hαn : α < n) (hr : r = 2 * n * p / (n + α))
    (hM : 0 < M) (hR : 0 < R) :
    (R / M ^ ((q - 2 * p) / α)) ^ (n - α) * (M ^ (p - q) * TF022B.edgeValue p q) =
      (R * M ^ (p / (n + α))) ^ (n - α) * (M ^ ((-n / α) * (q - r)) * TF022B.edgeValue p q) := by
  have hn : 0 < n := hα.trans hαn
  have hid : p - q - (q - 2 * p) / α * (n - α) = p / (n + α) * (n - α) + (-n / α) * (q - r) := by
    rw [hr]
    field_simp
    ring
  have hu := congrArg (fun s : ℝ => M ^ s) hid
  rw [Real.rpow_sub hM, Real.rpow_add hM] at hu
  rw [Real.div_rpow hR.le (by positivity), Real.mul_rpow hR.le (by positivity),
    ← Real.rpow_mul hM.le, ← Real.rpow_mul hM.le]
  calc
    _ = R ^ (n - α) * (M ^ (p - q) / M ^ ((q - 2 * p) / α * (n - α))) * TF022B.edgeValue p q := by
      ring
    _ = _ := by rw [hu]; ring

private theorem joint_boundary_radius_limit {n α A : ℝ} {p q M R : ℕ → ℝ}
    (hα : 0 < α) (hαn : α < n) (hA : 0 < A)
    (hp : ∀ j, 2 < p j)
    (hq : ∀ j, 2 * n * p j / (n + α) < q j)
    (hM_pos : ∀ j, 0 < M j) (hR_pos : ∀ j, 0 < R j)
    (hlog : Tendsto (fun j => (q j - 2 * n * p j / (n + α)) * Real.log (M j)) atTop (𝓝 0))
    (h_edge_lim : Tendsto (fun j => TF022B.edgeValue (p j) (q j)) atTop (𝓝 1))
    (hedge : Tendsto (fun j => (R j / M j ^ ((q j - 2 * p j) / α)) ^ (n - α) *
      (M j ^ (p j - q j) * TF022B.edgeValue (p j) (q j))) atTop (𝓝 (A ^ (n - α)))) :
    Tendsto (fun j => R j * M j ^ (p j / (n + α))) atTop (𝓝 A) := by
  have hn : 0 < n := hα.trans hαn
  have hm : 0 < n - α := sub_pos.mpr hαn
  have hna : 0 < n + α := add_pos hn hα
  have hY : Tendsto (fun j => M j ^ ((-n / α) * (q j - 2 * n * p j / (n + α)))) atTop (𝓝 1) := by
    have ht := (hlog.const_mul (-n / α)).rexp
    rw [mul_zero, Real.exp_zero] at ht
    refine ht.congr fun j => ?_
    rw [Real.rpow_def_of_pos (hM_pos j)]
    congr 1
    ring
  have hC : Tendsto (fun j => M j ^ ((-n / α) * (q j - 2 * n * p j / (n + α))) *
      TF022B.edgeValue (p j) (q j)) atTop (𝓝 1) := by
    simpa only [one_mul] using hY.mul h_edge_lim
  have hZ : Tendsto (fun j => (R j * M j ^ (p j / (n + α))) ^ (n - α)) atTop (𝓝 (A ^ (n - α))) := by
    have hdiv := hedge.div hC one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr fun j => ?_
    dsimp only [Pi.div_apply]
    have hpq : p j < q j := by
      have hpr : p j < 2 * n * p j / (n + α) := by
        rw [lt_div_iff₀ hna]
        nlinarith [hp j]
      exact hpr.trans (hq j)
    have hEpos : 0 < TF022B.edgeValue (p j) (q j) := TF022B.edgeValue_pos (hp j) hpq
    rw [joint_boundary_scale_identity hα hαn rfl (hM_pos j) (hR_pos j), mul_div_cancel_right₀]
    exact mul_ne_zero (Real.rpow_pos_of_pos (hM_pos j) _).ne' hEpos.ne'
  have hfin := hZ.rpow_const (p := (n - α)⁻¹) (Or.inr (by positivity))
  rw [← Real.rpow_mul hA.le, mul_inv_cancel₀ hm.ne', Real.rpow_one] at hfin
  refine hfin.congr fun j => ?_
  rw [← Real.rpow_mul (mul_pos (hR_pos j) (Real.rpow_pos_of_pos (hM_pos j) _)).le,
    mul_inv_cancel₀ hm.ne', Real.rpow_one]

private theorem joint_kappa_pos {N : ℕ} {α : ℝ} (hN : 1 ≤ N) (hα0 : 0 < α)
    (hαN : α < (N : ℝ)) :
    0 < (∫ x : Euc N, bubbleRho N α x) ∧ 0 < jointKappa N α := by
  have hNpos : (0 : ℝ) < (N : ℝ) := hα0.trans hαN
  have hA : 0 < bubbleScale N α := bubbleScale_pos hN hα0 hαN
  obtain ⟨F, hF, hform⟩ := T23.bubble_integral hN hA
  have hI1 := (hform (N : ℝ) (by linarith)).2
  have hI2 := (hform (((N : ℝ) + α) / 2) (by linarith)).2
  have hI1_pos : 0 < ∫ x : Euc N,
      (1 + ‖x‖ ^ (2 : ℕ) / (bubbleScale N α) ^ (2 : ℕ)) ^ (-(N : ℝ)) := by
    rw [hI1]
    exact mul_pos hF (div_pos (Real.Gamma_pos_of_pos (by linarith))
      (Real.Gamma_pos_of_pos hNpos))
  have hI2_eq : (fun x : Euc N => bubbleRho N α x) =
      fun x : Euc N => (1 + ‖x‖ ^ (2 : ℕ) / (bubbleScale N α) ^ (2 : ℕ)) ^ (-(((N : ℝ) + α) / 2)) := by
    funext x
    unfold bubbleRho
    rw [neg_div]
  have hI2_pos : 0 < ∫ x : Euc N, bubbleRho N α x := by
    rw [hI2_eq, hI2]
    exact mul_pos hF (div_pos (Real.Gamma_pos_of_pos (by linarith))
      (Real.Gamma_pos_of_pos (by linarith)))
  refine ⟨hI2_pos, ?_⟩
  unfold jointKappa
  dsimp only
  have hr0 : 0 < 4 * (N : ℝ) / ((N : ℝ) + α) := by positivity
  have hb0 : 0 < 2 * ((N : ℝ) - α) / ((N : ℝ) + α) := div_pos (by linarith) (by positivity)
  exact div_pos (mul_pos (div_pos zero_lt_two (mul_pos hr0 hb0)) hI1_pos) hI2_pos

private theorem joint_interior_error_tendsto_zero
    {N : ℕ} {α : ℝ} (hα0 : 0 < α) (hαN : α < (N : ℝ))
    {p q M : ℕ → ℝ} (hp : ∀ j, 2 < p j) (hp_lim : Tendsto p atTop (𝓝 2))
    (hq : ∀ j, 2 * (N : ℝ) * p j / ((N : ℝ) + α) < q j)
    (hq_lim : Tendsto q atTop (𝓝 (4 * (N : ℝ) / ((N : ℝ) + α))))
    (hM_pos : ∀ j, 0 < M j) (hM_top : Tendsto M atTop atTop)
    (h_edge_lim : Tendsto (fun j => TF022B.edgeValue (p j) (q j)) atTop (𝓝 1)) :
    Tendsto (fun j => CriticalScale.interiorError (M j) (p j) (q j)) atTop (𝓝 0) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := hα0.trans hαN
  have hna : 0 < (N : ℝ) + α := add_pos hNpos hα0
  have hsub_neg : 2 - 4 * (N : ℝ) / ((N : ℝ) + α) < 0 := by
    have h : 2 - 4 * (N : ℝ) / ((N : ℝ) + α) = -2 * ((N : ℝ) - α) / ((N : ℝ) + α) := by
      field_simp
      ring
    rw [h]
    exact div_neg_of_neg_of_pos (by linarith) hna
  have hpow : Tendsto (fun j => (M j) ^ (p j - q j)) atTop (𝓝 0) :=
    CriticalScale.shrinking_power hM_top (hp_lim.sub hq_lim) hsub_neg
  have hupper : Tendsto (fun j => (M j) ^ (p j - q j) * TF022B.edgeValue (p j) (q j))
      atTop (𝓝 0) := by
    simpa only [zero_mul] using hpow.mul h_edge_lim
  refine squeeze_zero (fun j => ?_) (fun j => ?_) hupper
  · have hpq : p j < q j := by
      have hpr : p j < 2 * (N : ℝ) * p j / ((N : ℝ) + α) := by
        rw [lt_div_iff₀ hna]
        nlinarith [hp j]
      exact hpr.trans (hq j)
    have hJ : 0 ≤ TfcTf000.BoundaryScalar.jumpValue (p j) (q j) := by
      unfold TfcTf000.BoundaryScalar.jumpValue
      exact Real.rpow_nonneg (div_nonneg (mul_nonneg (by linarith [hp j, hpq]) (by linarith [hp j]))
        (mul_nonneg zero_le_two (by linarith [hpq]))) _
    exact mul_nonneg (Real.rpow_nonneg (hM_pos j).le _) (Real.rpow_nonneg hJ _)
  · have hpq : p j < q j := by
      have hpr : p j < 2 * (N : ℝ) * p j / ((N : ℝ) + α) := by
        rw [lt_div_iff₀ hna]
        nlinarith [hp j]
      exact hpr.trans (hq j)
    have hJ : 0 ≤ TfcTf000.BoundaryScalar.jumpValue (p j) (q j) := by
      unfold TfcTf000.BoundaryScalar.jumpValue
      exact Real.rpow_nonneg (div_nonneg (mul_nonneg (by linarith [hp j, hpq]) (by linarith [hp j]))
        (mul_nonneg zero_le_two (by linarith [hpq]))) _
    unfold CriticalScale.interiorError TF022B.edgeValue
    dsimp only
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Real.rpow_nonneg hJ _))
      (Real.rpow_nonneg (hM_pos j).le _)

private theorem joint_w_tendsto_ae
    {N : ℕ} {α : ℝ} (hN : 1 ≤ N) (hα0 : 0 < α) (hαN : α < (N : ℝ))
    {p q : ℕ → ℝ} {u : ℕ → Euc N → ℝ}
    (hp : ∀ j, 2 < p j) (hp_lim : Tendsto p atTop (𝓝 2))
    (hq : ∀ j, 2 * (N : ℝ) * p j / ((N : ℝ) + α) < q j)
    (hq_lim : Tendsto q atTop (𝓝 (4 * (N : ℝ) / ((N : ℝ) + α))))
    (B : JointBubbleOutput N α p q u) :
    ∀ᵐ x ∂(volume : Measure (Euc N)),
      Tendsto (fun j =>
        let M := essSup (u j) volume
        let ℓ := M ^ ((q j - 2 * p j) / α)
        B.v j (ℓ • x) / M) atTop (𝓝 (bubbleW N α x)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := hα0.trans hαN
  have hna : 0 < (N : ℝ) + α := add_pos hNpos hα0
  have hm : 0 < (N : ℝ) - α := sub_pos.mpr hαN
  let M : ℕ → ℝ := fun j => essSup (u j) volume
  let ℓ : ℕ → ℝ := fun j => (M j) ^ ((q j - 2 * p j) / α)
  let w : ℕ → Euc N → ℝ := fun j x => B.v j (ℓ j • x) / M j
  let V : ℕ → Euc N → ℝ := fun j x => TfcTf000.potential ⟨N, α, p j, q j⟩ (w j) x
  have hnw : ∀ j x, 0 ≤ w j x := by
    intro j x
    rcases B.hW j with ⟨_, _, _, _, hvpos, hvzero, _, _, _, _⟩
    have hvp : 0 ≤ B.v j (ℓ j • x) := by
      by_cases h : ‖ℓ j • x‖ < B.R j
      · exact (hvpos _ h).le
      · rw [hvzero _ (le_of_not_gt h)]
    exact div_nonneg hvp (B.hM_pos j).le
  have herr : Tendsto (fun j => CriticalScale.interiorError (M j) (p j) (q j)) atTop (𝓝 0) :=
    joint_interior_error_tendsto_zero hα0 hαN hp hp_lim hq hq_lim B.hM_pos B.hM_top B.h_edge_lim
  have hae_each : ∀ j, ∀ᵐ x ∂(volume : Measure (Euc N)),
      ‖x‖ < B.R j / ℓ j →
        0 ≤ V j x - (w j x) ^ (q j - p j) ∧
        V j x - (w j x) ^ (q j - p j) ≤ CriticalScale.interiorError (M j) (p j) (q j) := by
    intro j
    rcases B.hW j with ⟨_, _, _, _, _, _, hgV, _, _, hfloor⟩
    exact CriticalScale.interior_error_ae hgV (hp j) (B.hM_pos j) hfloor
  have hae_all : ∀ᵐ x ∂(volume : Measure (Euc N)), ∀ j,
      ‖x‖ < B.R j / ℓ j →
        0 ≤ V j x - (w j x) ^ (q j - p j) ∧
        V j x - (w j x) ^ (q j - p j) ≤ CriticalScale.interiorError (M j) (p j) (q j) :=
    ae_all_iff.mpr hae_each
  have hb0_pos : 0 < 2 * ((N : ℝ) - α) / ((N : ℝ) + α) := div_pos (by linarith) hna
  have hqp_lim : Tendsto (fun j => q j - p j) atTop (𝓝 (2 * ((N : ℝ) - α) / ((N : ℝ) + α))) := by
    have h := hq_lim.sub hp_lim
    rwa [show 4 * (N : ℝ) / ((N : ℝ) + α) - 2 = 2 * ((N : ℝ) - α) / ((N : ℝ) + α) by
      field_simp; ring] at h
  filter_upwards [hae_all] with x hx
  have hVx : Tendsto (fun j => V j x) atTop (𝓝 (bubbleV N α x)) :=
    (tendstoLocallyUniformlyOn_univ.mpr B.hV_loc).tendsto_at (Set.mem_univ x)
  have hpow_lim : Tendsto (fun j => (w j x) ^ (q j - p j)) atTop (𝓝 (bubbleV N α x)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using hVx.sub herr) hVx ?_ ?_
    · filter_upwards [B.hS_top.eventually_gt_atTop ‖x‖] with j hj
      linarith [(hx j hj).2]
    · filter_upwards [B.hS_top.eventually_gt_atTop ‖x‖] with j hj
      linarith [(hx j hj).1]
  have hVpos : 0 < bubbleV N α x := by
    unfold bubbleV
    exact Real.rpow_pos_of_pos (by positivity) _
  have hrec := hpow_lim.rpow (hqp_lim.inv₀ hb0_pos.ne') (Or.inl hVpos.ne')
  have htarget : (bubbleV N α x) ^ ((2 * ((N : ℝ) - α) / ((N : ℝ) + α))⁻¹) = bubbleW N α x := by
    unfold bubbleV bubbleW
    rw [← Real.rpow_mul (by positivity : 0 ≤ 1 + ‖x‖ ^ (2 : ℕ) / (bubbleScale N α) ^ (2 : ℕ))]
    congr 1
    field_simp [hm.ne', hna.ne']
    ring
  rw [htarget] at hrec
  refine hrec.congr fun j => ?_
  have hpq : p j < q j := by
    have hpr : p j < 2 * (N : ℝ) * p j / ((N : ℝ) + α) := by
      rw [lt_div_iff₀ hna]
      nlinarith [hp j]
    exact hpr.trans (hq j)
  exact Real.rpow_rpow_inv (hnw j x) (sub_pos.mpr hpq).ne'

private theorem joint_moments_tendsto
    {N : ℕ} {α β C₀ : ℝ} (hβ : (N : ℝ) < β) (hC₀ : 1 ≤ C₀)
    {p q : ℕ → ℝ} {w : ℕ → Euc N → ℝ}
    (hp : ∀ j, 2 < p j) (hp_lim : Tendsto p atTop (𝓝 2))
    (hq : ∀ j, 2 * (N : ℝ) * p j / ((N : ℝ) + α) < q j)
    (hq_lim : Tendsto q atTop (𝓝 (4 * (N : ℝ) / ((N : ℝ) + α))))
    (hα0 : 0 < α) (hαN : α < (N : ℝ))
    (hmeas : ∀ j, AEStronglyMeasurable (w j) volume)
    (hcap : ∀ j x, 0 ≤ w j x ∧ w j x ≤ 1)
    (hdom : ∀ᶠ j in atTop, ∀ x : Euc N, (w j x) ^ (p j) ≤ C₀ * (1 + ‖x‖) ^ (-β))
    (hpt : ∀ᵐ x ∂(volume : Measure (Euc N)), Tendsto (fun j => w j x) atTop (𝓝 (bubbleW N α x))) :
    Tendsto (fun j => ∫ x : Euc N, |w j x| ^ (2 : ℕ)) atTop
      (𝓝 (∫ x : Euc N, bubbleRho N α x)) ∧
    Tendsto (fun j => ∫ x : Euc N, |w j x| ^ (q j)) atTop
      (𝓝 (∫ x : Euc N, (1 + ‖x‖ ^ (2 : ℕ) / (bubbleScale N α) ^ (2 : ℕ)) ^ (-(N : ℝ)))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := hα0.trans hαN
  have hna : 0 < (N : ℝ) + α := add_pos hNpos hα0
  have hβpos : 0 < β := hNpos.trans hβ
  let γ : ℝ := ((N : ℝ) + β) / 2
  have hγN : (N : ℝ) < γ := by dsimp only [γ]; linarith
  have hγβ : γ < β := by dsimp only [γ]; linarith
  let D : Euc N → ℝ := fun x => C₀ * (1 + ‖x‖) ^ (-γ)
  have hD_int : Integrable D volume :=
    (integrable_one_add_norm (by simpa only [Euc, finrank_euclideanSpace_fin] using hγN)).const_mul C₀
  have hratio_lim : Tendsto (fun j => 2 / p j) atTop (𝓝 1) := by
    have h : Tendsto (fun j => (2 : ℝ) / p j) atTop (𝓝 (2 / 2)) :=
      tendsto_const_nhds.div hp_lim two_ne_zero
    rwa [div_self (two_ne_zero : (2 : ℝ) ≠ 0)] at h
  have hratio_ev : ∀ᶠ j in atTop, γ / β < 2 / p j :=
    hratio_lim.eventually (Ioi_mem_nhds ((div_lt_one hβpos).mpr hγβ))
  have hsq_dom : ∀ᶠ j in atTop, ∀ x : Euc N, (w j x) ^ (2 : ℕ) ≤ D x := by
    filter_upwards [hdom, hratio_ev] with j hj hrat x
    have hpj : 0 < p j := by linarith [hp j]
    have h2p_pos : 0 < 2 / p j := div_pos zero_lt_two hpj
    have h2p_le1 : 2 / p j ≤ 1 := (div_le_one hpj).mpr (hp j).le
    have hw2_eq : (w j x) ^ (2 : ℕ) = ((w j x) ^ (p j)) ^ (2 / p j) := by
      rw [← Real.rpow_mul (hcap j x).1, mul_div_cancel₀ 2 hpj.ne', Real.rpow_two]
    have hC_pow : C₀ ^ (2 / p j) ≤ C₀ := by
      calc
        C₀ ^ (2 / p j) ≤ C₀ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hC₀ h2p_le1
        _ = C₀ := Real.rpow_one C₀
    have hexp_le : -β * (2 / p j) ≤ -γ := by
      have h1 : γ < β * (2 / p j) := by
        have := (div_lt_iff₀ hβpos).mp hrat
        linarith
      linarith
    have hbase_le : (1 + ‖x‖) ^ (-β * (2 / p j)) ≤ (1 + ‖x‖) ^ (-γ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x]) hexp_le
    rw [hw2_eq]
    calc
      ((w j x) ^ (p j)) ^ (2 / p j)
          ≤ (C₀ * (1 + ‖x‖) ^ (-β)) ^ (2 / p j) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (hcap j x).1 _) (hj x) h2p_pos.le
      _ = C₀ ^ (2 / p j) * (1 + ‖x‖) ^ (-β * (2 / p j)) := by
        rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul (by positivity)]
      _ ≤ C₀ * (1 + ‖x‖) ^ (-γ) :=
        mul_le_mul hC_pow hbase_le (by positivity) (by linarith)
  have hbW_sq (x : Euc N) : (bubbleW N α x) ^ (2 : ℕ) = bubbleRho N α x := by
    unfold bubbleW bubbleRho
    rw [← Real.rpow_two,
      ← Real.rpow_mul (by positivity : 0 ≤ 1 + ‖x‖ ^ (2 : ℕ) / (bubbleScale N α) ^ (2 : ℕ))]
    congr 1
    ring
  have hbW_r0 (x : Euc N) :
      (bubbleW N α x) ^ (4 * (N : ℝ) / ((N : ℝ) + α)) =
        (1 + ‖x‖ ^ (2 : ℕ) / (bubbleScale N α) ^ (2 : ℕ)) ^ (-(N : ℝ)) := by
    unfold bubbleW
    rw [← Real.rpow_mul (by positivity : 0 ≤ 1 + ‖x‖ ^ (2 : ℕ) / (bubbleScale N α) ^ (2 : ℕ))]
    congr 1
    field_simp [hna.ne']
  have hbW_nn (x : Euc N) : 0 ≤ bubbleW N α x := by
    unfold bubbleW
    positivity
  constructor
  · have hlim2 : Tendsto (fun j => ∫ x : Euc N, |w j x| ^ (2 : ℕ)) atTop
        (𝓝 (∫ x : Euc N, (bubbleW N α x) ^ (2 : ℕ))) := by
      simp only [sq_abs]
      refine tendsto_integral_filter_of_dominated_convergence D
        (Eventually.of_forall fun j => (hmeas j).pow 2) ?_ hD_int ?_
      · filter_upwards [hsq_dom] with j hj
        refine ae_of_all _ fun x => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hj x
      · filter_upwards [hpt] with x hx
        exact hx.pow 2
    simpa only [hbW_sq] using hlim2
  · have hr0_pos : 0 < 4 * (N : ℝ) / ((N : ℝ) + α) := by positivity
    have hlimq : Tendsto (fun j => ∫ x : Euc N, |w j x| ^ (q j)) atTop
        (𝓝 (∫ x : Euc N, (bubbleW N α x) ^ (4 * (N : ℝ) / ((N : ℝ) + α)))) := by
      refine tendsto_integral_filter_of_dominated_convergence D
        (Eventually.of_forall fun j =>
          ((hmeas j).aemeasurable.norm.pow_const (q j)).aestronglyMeasurable.congr
            (ae_of_all _ fun x => by simp only [Real.norm_eq_abs]))
        ?_ hD_int ?_
      · filter_upwards [hsq_dom] with j hj
        refine ae_of_all _ fun x => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          abs_of_nonneg (hcap j x).1]
        have h2q : (2 : ℝ) < q j := by
          have hpr : p j < 2 * (N : ℝ) * p j / ((N : ℝ) + α) := by
            rw [lt_div_iff₀ hna]
            nlinarith [hp j]
          linarith [hp j, hq j]
        rcases (hcap j x).1.eq_or_lt with hz | hwpos
        · rw [← hz, Real.zero_rpow (by linarith)]
          have h0 := hj x
          rw [← hz, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h0
          exact h0
        · exact (Real.rpow_le_rpow_of_exponent_ge hwpos (hcap j x).2 h2q.le).trans
            (by simpa only [Real.rpow_two] using hj x)
      · filter_upwards [hpt] with x hx
        simpa only [abs_of_nonneg (hbW_nn x)] using hx.abs.rpow hq_lim (Or.inr hr0_pos)
    simpa only [hbW_r0] using hlimq

theorem build_joint_envelope
    {N : ℕ} {α : ℝ} (hN : 1 ≤ N) (hα0 : 0 < α) (hαn : α < min 2 (N : ℝ))
    {p q : ℕ → ℝ} {u : ℕ → Euc N → ℝ}
    (hp : ∀ j, 2 < p j) (hp_lim : Tendsto p atTop (𝓝 2))
    (hq : ∀ j, 2 * (N : ℝ) * p j / ((N : ℝ) + α) < q j)
    (hq_lim : Tendsto q atTop (𝓝 (4 * (N : ℝ) / ((N : ℝ) + α))))
    (B : JointBubbleOutput N α p q u) :
    Nonempty (JointEnvelopeOutput N α p q u B) := by
  have hαN : α < (N : ℝ) := hαn.trans_le (min_le_right _ _)
  have hNpos : (0 : ℝ) < (N : ℝ) := hα0.trans hαN
  have hm : 0 < (N : ℝ) - α := sub_pos.mpr hαN
  have hmN : (N : ℝ) - α < (N : ℝ) := sub_lt_self _ hα0
  have hna : 0 < (N : ℝ) + α := add_pos hNpos hα0
  have hA : 0 < bubbleScale N α := bubbleScale_pos hN hα0 hαN
  let M : ℕ → ℝ := fun j => essSup (u j) volume
  let ℓ : ℕ → ℝ := fun j => (M j) ^ ((q j - 2 * p j) / α)
  let w : ℕ → TfcTf000.Profile N := fun j x => B.v j (ℓ j • x) / M j
  let ρ : ℕ → TfcTf000.Profile N := fun j x => (w j x) ^ (p j)
  let V : ℕ → TfcTf000.Profile N := fun j x => TfcTf000.potential ⟨N, α, p j, q j⟩ (w j) x
  have hℓ_pos : ∀ j, 0 < ℓ j := fun j => Real.rpow_pos_of_pos (B.hM_pos j) _
  have hR_pos : ∀ j, 0 < B.R j := fun j => (B.hW j).2.2.2.1
  have hgV : ∀ j, TfcTf000.IsGroundState ⟨N, α, p j, q j⟩ (B.v j) :=
    fun j => (B.hW j).2.2.2.2.2.2.1
  have hnw : ∀ j x, 0 ≤ w j x := by
    intro j x
    rcases B.hW j with ⟨_, _, _, _, hvpos, hvzero, _, _, _, _⟩
    have hvp : 0 ≤ B.v j (ℓ j • x) := by
      by_cases h : ‖ℓ j • x‖ < B.R j
      · exact (hvpos _ h).le
      · rw [hvzero _ (le_of_not_gt h)]
    exact div_nonneg hvp (B.hM_pos j).le
  have hv_mono : ∀ j, ∀ x y : Euc N, ‖x‖ ≤ ‖y‖ → B.v j y ≤ B.v j x := by
    intro j x y hxy
    obtain ⟨f, hf, he⟩ := (B.hW j).2.1
    rw [he, he]
    exact hf (norm_nonneg _) (norm_nonneg _) hxy
  have hmono : ∀ j, ∀ x y : TfcTf000.Space N, ‖x‖ ≤ ‖y‖ → w j y ≤ w j x := by
    intro j x y hxy
    apply div_le_div_of_nonneg_right _ (B.hM_pos j).le
    apply hv_mono j
    rw [norm_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left hxy (norm_nonneg _)
  have hcap : ∀ j x, 0 ≤ w j x ∧ w j x ≤ 1 := by
    intro j x
    refine ⟨hnw j x, (div_le_one (B.hM_pos j)).mpr ?_⟩
    exact (hv_mono j 0 (ℓ j • x) (by simp)).trans_eq (B.hW j).2.2.1
  have hsup : ∀ j, ∃ B0 : ℝ, ∀ x, B0 ≤ ‖x‖ → w j x = 0 := by
    intro j
    refine ⟨B.R j / ℓ j, fun x hx => ?_⟩
    have hy : B.R j ≤ ‖ℓ j • x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hℓ_pos j), mul_comm]
      exact (div_le_iff₀ (hℓ_pos j)).mp hx
    exact div_eq_zero_iff.mpr (Or.inl ((B.hW j).2.2.2.2.2.1 _ hy))
  have hconv : ∀ j x, V j x = ∫ y, TfcTf000.rieszKernel N α (x - y) * ρ j y ∂TfcTf000.lebesgue N := by
    intro j x
    change (∫ y, TfcTf000.rieszKernel N α (x - y) * |w j y| ^ (p j) ∂TfcTf000.lebesgue N) = _
    simp only [abs_of_nonneg (hnw j _)]
    rfl
  have heq : ∀ j, ∀ᵐ x ∂TfcTf000.lebesgue N,
      M j ^ (2 - q j) * w j x + (w j x) ^ (q j - 1) = V j x * (w j x) ^ (p j - 1) :=
    fun j => CriticalScale.peak_scale_equation (hgV j) (B.hM_pos j)
  have hmeas_w : ∀ j, AEStronglyMeasurable (w j) volume := by
    intro j
    have hsm := Measure.quasiMeasurePreserving_smul (volume : Measure (Euc N)) (hℓ_pos j).ne'
    exact ((((hgV j).isSolution.1.1.aestronglyMeasurable.comp_quasiMeasurePreserving
      hsm).aemeasurable.div_const (M j))).aestronglyMeasurable
  have hmeas_ρ : ∀ j, AEStronglyMeasurable (ρ j) volume := fun j =>
    ((hmeas_w j).aemeasurable.pow_const (p j)).aestronglyMeasurable
  have hρ_nn : ∀ j x, 0 ≤ ρ j x := fun j x => Real.rpow_nonneg (hnw j x) (p j)
  obtain ⟨β, C₀, hβ, hC₀_ge1, hdom⟩ := joint_profile_envelope hN hα0 hαN hp hp_lim hq hq_lim
    B.hM_pos B.hlog hcap hmono hsup B.hρ_Lt hconv heq
  have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le hC₀_ge1
  let c : ℝ := TfcTf000.rieszConstant N α
  have hc_pos : 0 < c := TfcTf000.rieszConstant_pos hα0 hαN
  have hker_eq : ∀ z : Euc N,
      TfcTf000.rieszKernel N α z = if z = 0 then 0 else c * ‖z‖ ^ (-((N : ℝ) - α)) := by
    intro z
    dsimp only [TfcTf000.rieszKernel, TfcTf000.rieszKernelWithOrigin, c]
    rw [neg_sub]
  have hV_ker : ∀ j x,
      V j x = ∫ y : Euc N, (if x - y = 0 then 0 else c * ‖x - y‖ ^ (-((N : ℝ) - α))) * ρ j y := by
    intro j x
    rw [hconv j x]
    simp only [hker_eq]
    rfl
  obtain ⟨Bfar, hBfar_pos, hBfar⟩ := TF022B.far_decay hN hm hmN hβ hC₀_pos.le c hc_pos.le
  have hdecay : ∃ β' C : ℝ, (N : ℝ) < β' ∧ 0 < C ∧ ∀ᶠ j in atTop, ∀ x : Euc N,
      (w j x) ^ (p j) ≤ C * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-β' / 2) ∧
      V j x ≤ C * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-((N : ℝ) - α) / 2) := by
    refine ⟨β, max C₀ Bfar, hβ, hC₀_pos.trans_le (le_max_left _ _), ?_⟩
    filter_upwards [hdom] with j hj x
    have hvb : V j x ≤ Bfar * (1 + ‖x‖) ^ (-((N : ℝ) - α)) := by
      rw [hV_ker j x]
      exact hBfar (ρ j) (hmeas_ρ j) (hρ_nn j) hj x
    exact ⟨(hj x).trans (mul_le_mul (le_max_left _ _)
      (TF022B.decay_le_bracket (norm_nonneg x) (hNpos.trans hβ)) (by positivity) (by positivity)),
      hvb.trans (mul_le_mul (le_max_right _ _)
        (TF022B.decay_le_bracket (norm_nonneg x) hm) (by positivity) (by positivity))⟩
  have hfar : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ ∀ᶠ j in atTop,
      ∀ x : Euc N, T ≤ ‖x‖ → |‖x‖ ^ ((N : ℝ) - α) * V j x - c * ∫ y : Euc N, ρ j y| < ε := by
    intro ε hε
    obtain ⟨T, hT, hf⟩ := TF022B.far_uniform hN hm hmN hβ hC₀_pos.le c ε hε
    refine ⟨T, hT, ?_⟩
    filter_upwards [hdom] with j hj x hx
    rw [hV_ker j x]
    exact hf (ρ j) (hmeas_ρ j) (hρ_nn j) hj x hx
  let : NeZero N := ⟨by omega⟩
  obtain ⟨htrace, hV_Xm⟩ := TF022B.weighted_and_trace hm hA B.hV_loc
    ⟨fun j => c * ∫ y : Euc N, ρ j y, hfar⟩
  have hedge_val : ∀ j, ∀ x : Euc N, ‖x‖ = B.R j / ℓ j →
      V j x = M j ^ (p j - q j) * TF022B.edgeValue (p j) (q j) := by
    intro j x hx
    have hb := (B.hW j).2.2.2.2.2.2.2.2.1 (ℓ j • x) (by
      rw [norm_smul, hx, Real.norm_eq_abs, abs_of_pos (hℓ_pos j),
        mul_div_cancel₀ _ (hℓ_pos j).ne'])
    exact (CriticalScale.peak_scale_field ⟨N, α, p j, q j⟩ (B.v j) (B.hM_pos j) hα0 x).trans
      (congrArg (fun s => M j ^ (p j - q j) * s) hb)
  have hR_lim : Tendsto (fun j => B.R j * M j ^ (p j / ((N : ℝ) + α)))
      atTop (𝓝 (bubbleScale N α)) :=
    joint_boundary_radius_limit hα0 hαN hA hp hq B.hM_pos hR_pos B.hlog B.h_edge_lim
      (htrace _ _ B.hS_top hedge_val)
  obtain ⟨hI2_pos, hκ_pos⟩ := joint_kappa_pos hN hα0 hαN
  have hpt_ae := joint_w_tendsto_ae hN hα0 hαN hp hp_lim hq hq_lim B
  obtain ⟨hI2_lim, hIq_lim⟩ := joint_moments_tendsto hβ hC₀_ge1 hp hp_lim hq hq_lim hα0 hαN
    hmeas_w hcap hdom hpt_ae
  have hμ_ratio : Tendsto
      (fun j => M j ^ (2 - q j) / (q j - 2 * (N : ℝ) * p j / ((N : ℝ) + α)))
      atTop (𝓝 (jointKappa N α)) := by
    let r0 : ℝ := 4 * (N : ℝ) / ((N : ℝ) + α)
    let b0 : ℝ := 2 * ((N : ℝ) - α) / ((N : ℝ) + α)
    have hr0_pos : 0 < r0 := by dsimp only [r0]; positivity
    have hb0_pos : 0 < b0 := div_pos (by linarith) hna
    have hr_lim : Tendsto (fun j => 2 * (N : ℝ) * p j / ((N : ℝ) + α)) atTop (𝓝 r0) := by
      have h := (hp_lim.const_mul (2 * (N : ℝ))).div_const ((N : ℝ) + α)
      rwa [show 2 * (N : ℝ) * 2 / ((N : ℝ) + α) = r0 by dsimp only [r0]; ring] at h
    have hr2_lim : Tendsto (fun j => 2 * (N : ℝ) * p j / ((N : ℝ) + α) - 2) atTop (𝓝 b0) := by
      have h := hr_lim.sub_const 2
      rwa [show r0 - 2 = b0 by dsimp only [r0, b0]; field_simp; ring] at h
    have hfac_lim : Tendsto
        (fun j => 2 / (q j * (2 * (N : ℝ) * p j / ((N : ℝ) + α) - 2)))
        atTop (𝓝 (2 / (r0 * b0))) :=
      tendsto_const_nhds.div (hq_lim.mul hr2_lim) (mul_pos hr0_pos hb0_pos).ne'
    have hprod := hfac_lim.mul (hIq_lim.div hI2_lim hI2_pos.ne')
    have htarget : 2 / (r0 * b0) *
        ((∫ x : Euc N, (1 + ‖x‖ ^ (2 : ℕ) / (bubbleScale N α) ^ (2 : ℕ)) ^ (-(N : ℝ))) /
          (∫ x : Euc N, bubbleRho N α x)) = jointKappa N α := by
      unfold jointKappa
      dsimp only [r0, b0]
      ring
    rw [htarget] at hprod
    refine hprod.congr fun j => ?_
    exact (T23.moment (hgV j) (hp j) (B.hM_pos j)).symm
  exact ⟨⟨hR_lim, hκ_pos, hμ_ratio, hdecay, hV_Xm⟩⟩

theorem joint_peak_ratio_tendsto_one
    {N : ℕ} {α : ℝ} (hN : 1 ≤ N) (hα0 : 0 < α) (hαn : α < min 2 (N : ℝ))
    {p q : ℕ → ℝ} {u₁ u₂ : ℕ → Euc N → ℝ}
    (hp : ∀ j, 2 < p j) (hp_lim : Tendsto p atTop (𝓝 2))
    (hq : ∀ j, 2 * (N : ℝ) * p j / ((N : ℝ) + α) < q j)
    (hq_lim : Tendsto q atTop (𝓝 (4 * (N : ℝ) / ((N : ℝ) + α))))
    (B₁ : JointBubbleOutput N α p q u₁) (B₂ : JointBubbleOutput N α p q u₂)
    (E₁ : JointEnvelopeOutput N α p q u₁ B₁) (E₂ : JointEnvelopeOutput N α p q u₂ B₂) :
    Tendsto (fun j => essSup (u₁ j) volume / essSup (u₂ j) volume) atTop (𝓝 1) := by
  let _ := hN
  let _ := hp_lim
  have hαN : α < (N : ℝ) := hαn.trans_le (min_le_right _ _)
  have hNpos : (0 : ℝ) < (N : ℝ) := hα0.trans hαN
  have hna : 0 < (N : ℝ) + α := add_pos hNpos hα0
  let M₁ : ℕ → ℝ := fun j => essSup (u₁ j) volume
  let M₂ : ℕ → ℝ := fun j => essSup (u₂ j) volume
  have hratio_μ : Tendsto (fun j => (M₁ j / M₂ j) ^ (2 - q j)) atTop (𝓝 1) := by
    have hdiv := E₁.hμ_ratio.div E₂.hμ_ratio E₁.hκ_pos.ne'
    rw [div_self E₁.hκ_pos.ne'] at hdiv
    refine hdiv.congr fun j => ?_
    dsimp only [Pi.div_apply, M₁, M₂]
    have hδ : q j - 2 * (N : ℝ) * p j / ((N : ℝ) + α) ≠ 0 := sub_ne_zero.mpr (hq j).ne'
    rw [div_div_div_cancel_right₀ hδ, Real.div_rpow (B₁.hM_pos j).le (B₂.hM_pos j).le]
  have hlog_prod : Tendsto (fun j => (2 - q j) * Real.log (M₁ j / M₂ j)) atTop (𝓝 0) := by
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio_μ
    rw [Real.log_one] at hlog
    refine hlog.congr fun j => ?_
    simp only [Function.comp_def]
    exact Real.log_rpow (div_pos (B₁.hM_pos j) (B₂.hM_pos j)) _
  have h2q : Tendsto (fun j => 2 - q j) atTop (𝓝 (2 - 4 * (N : ℝ) / ((N : ℝ) + α))) :=
    tendsto_const_nhds.sub hq_lim
  have h2r_ne : 2 - 4 * (N : ℝ) / ((N : ℝ) + α) ≠ 0 := by
    have h : 2 - 4 * (N : ℝ) / ((N : ℝ) + α) = -2 * ((N : ℝ) - α) / ((N : ℝ) + α) := by
      field_simp
      ring
    rw [h]
    exact (div_neg_of_neg_of_pos (by linarith) hna).ne
  have hlog_ratio : Tendsto (fun j => Real.log (M₁ j / M₂ j)) atTop (𝓝 0) := by
    have hdiv := hlog_prod.div h2q h2r_ne
    rw [zero_div] at hdiv
    refine hdiv.congr fun j => ?_
    have hpr : p j < 2 * (N : ℝ) * p j / ((N : ℝ) + α) := by
      rw [lt_div_iff₀ hna]
      nlinarith [hp j]
    have hne : 2 - q j ≠ 0 := by linarith [hp j, hpr, hq j]
    exact mul_div_cancel_left₀ _ hne
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog_ratio
  rw [Real.exp_zero] at hexp
  refine hexp.congr fun j => ?_
  simp only [Function.comp_def]
  exact Real.exp_log (div_pos (B₁.hM_pos j) (B₂.hM_pos j))

end Tf034Case2
