import Conjectures.Erdos.P269.Part36
noncomputable section
/- Inlined local module ForcingClockActualRooms. -/
section


/-! Power margins for the actual clock packet with a polylogarithmic short return. -/
namespace Erdos269Proof

open Filter

private theorem eventually_forcing_log_height_lt {A C β d : ℝ} (hA : 0 ≤ A)
    (hC : 0 < C) (hβ : 0 < β) :
    ∀ᶠ Y : ℝ in atTop, A * (Real.log Y) ^ d < C * Y ^ β := by
  have h := DependentTriple.eventually_polylog_deletion_lt_population
    (p := d) (q := 0) hA hC hβ
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with Y h hy
  have hy₀ := zero_lt_one.trans hy
  apply (mul_lt_mul_iff_of_pos_left (Real.rpow_pos_of_pos hy₀ (1 - β))).mp
  rw [Real.rpow_zero, div_one] at h
  calc
    _ = A * Y ^ (1 - β) * (Real.log Y) ^ d := by ring
    _ < C * Y := h
    _ = _ := by
      rw [show Y ^ (1 - β) * (C * Y ^ β) = C * (Y ^ (1 - β) * Y ^ β) by ring,
        ← Real.rpow_add hy₀, sub_add_cancel, Real.rpow_one]

theorem eventually_forcing_actual_clock_rooms {P : Finset ℕ} (ref : P)
    {B ℓ D c κ M CU CH CW eH eW θ cT V₀ : ℝ}
    (hM : 0 ≤ M) (hℓM : ℓ ≤ M) (hCU : 0 ≤ CU) (hCH : 0 ≤ CH) (hCW : 0 ≤ CW)
    (heH : eH < 1 - θ) (heW : 0 < eW) (hθ : 0 ≤ θ) (hθ₁ : θ < 1) (hcT : 0 < cT) :
    ∀ᶠ Y : ℝ in atTop, ∀ (setup : ForcingClockPreband P ref Y B ℓ D c κ),
      (setup.U : ℝ) ≤ CU * (Real.log Y) ^ ((P.card : ℝ) * (D + 1)) →
      ∀ (otherHeight otherSpread εbase T : ℝ),
      otherHeight ≤ CH * Y ^ eH →
      0 ≤ otherSpread →
      εbase + otherSpread ≤ CW * Y ^ (-eW) →
      cT * Y ^ (1 - θ) ≤ T → T ≤ V₀ * Y →
      let cap := (setup.U : ℝ) + otherHeight
      let width := (Real.log Y) ^ (-D)
      let H := ⌈(B * Real.log Y + 2) / ℓ⌉₊
      εbase + (width / 4 + otherSpread) ≤ width ∧
      ((H : ℝ) + cap) * M + εbase < T / 2 ∧
      B * Real.log Y + 1 + M * cap < T / 2 ∧
      T + M * cap ≤ (V₀ + 1) * Y - B * Real.log Y - 1 := by
  let C := min (cT / 2) 1
  have hC : 0 < C := lt_min (half_pos hcT) zero_lt_one
  have h1 : 0 < 1 - θ := by linarith only [hθ₁]
  have hshort := eventually_forcing_log_height_lt (A := 2 * M * CU)
    (d := (P.card : ℝ) * (D + 1)) (mul_nonneg (by positivity) hCU)
    (div_pos hC (by norm_num : (0 : ℝ) < 3)) h1
  have hother := eventually_forcing_finite_powers_dominate (J := Unit)
    (fun _ => M * CH) (fun _ => eH) (div_pos hC (by norm_num : (0 : ℝ) < 3))
    (fun _ => mul_nonneg hM hCH) (fun _ => heH)
  have hone := eventually_forcing_finite_powers_dominate (J := Unit)
    (fun _ => 1) (fun _ => 0) (div_pos hC (by norm_num : (0 : ℝ) < 3))
    (fun _ => zero_le_one) (fun _ => h1)
  have hspread := DependentTriple.eventually_power_gap_lt_log_gap (K := D)
    hCW (by norm_num : (0 : ℝ) < 3 / 4) heW
  filter_upwards [hshort, hother, hone, hspread, eventually_ge_atTop (1 : ℝ)]
    with Y hshort hother hone hspread hY
  intro setup hU otherHeight otherSpread εbase T hheight hS hwidth ht₀ ht₁ cap width H
  have hHU : H ≤ setup.U := (Nat.le_add_right _ _).trans (setup.height ref)
  have hHU' : (H : ℝ) ≤ setup.U := by exact_mod_cast hHU
  have hA : B * Real.log Y + 1 ≤ (setup.U : ℝ) * M := by
    have happ : B * Real.log Y + 1 + (Real.log Y) ^ (-D) ≤ (H : ℝ) * ℓ := setup.aperture
    have hmul : (H : ℝ) * ℓ ≤ (setup.U : ℝ) * M := by
      simpa only [mul_comm] using mul_le_mul hℓM hHU' (Nat.cast_nonneg H) hM
    linarith only [happ, setup.tolerance_pos, hmul]
  have hε : εbase ≤ 1 := by
    have hspan := hwidth.trans hspread.le
    have hw := setup.tolerance_le_one
    linarith only [hS, hspan, hw]
  have hUbound := mul_le_mul_of_nonneg_left hU (show 0 ≤ 2 * M by positivity)
  have hVbound := mul_le_mul_of_nonneg_left hheight hM
  have hdom : 2 * M * (setup.U : ℝ) + M * otherHeight + 1 < C * Y ^ (1 - θ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul] at hother hone
    simp only [Real.rpow_zero, mul_one] at hone
    linarith only [hUbound, hVbound, hshort, hother, hone]
  have hdomT : C * Y ^ (1 - θ) ≤ T / 2 := by
    have h : C * Y ^ (1 - θ) ≤ (cT / 2) * Y ^ (1 - θ) :=
      mul_le_mul_of_nonneg_right (min_le_left (cT / 2) 1)
      (Real.rpow_nonneg (zero_le_one.trans hY) _)
    linarith only [h, ht₀]
  have hdomY : C * Y ^ (1 - θ) ≤ Y := calc
    _ ≤ 1 * Y ^ (1 - θ) := mul_le_mul_of_nonneg_right (min_le_right _ _)
      (Real.rpow_nonneg (zero_le_one.trans hY) _)
    _ ≤ Y := by simpa only [one_mul, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hY (show 1 - θ ≤ 1 by linarith only [hθ])
  have hHM := mul_le_mul_of_nonneg_right hHU' hM
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hspan := hwidth.trans hspread.le
    change εbase + (width / 4 + otherSpread) ≤ width
    linarith only [hspan]
  · have hdomT' := hdom.trans_le hdomT
    dsimp [cap]
    nlinarith only [hdomT', hε, hHM]
  · have hdomT' := hdom.trans_le hdomT
    dsimp [cap]
    nlinarith only [hdomT', hA]
  · have hdomY' := hdom.trans_le hdomY
    dsimp [cap]
    nlinarith only [hdomY', hA, ht₁]

end Erdos269Proof

end

/- Inlined local module ForcingClockMainPowerCaps. -/
section


/-! Explicit power envelopes for the scaled main clock and its model error. -/
namespace Erdos269Proof

theorem forcing_main_clock_power_caps
    {Y ε c₀ boost CM Q m n N : ℝ} (hY : 1 ≤ Y)
    (hCM : 0 ≤ CM) (hQ : 0 ≤ Q) (hm : 0 ≤ m)
    (hn : 0 ≤ n) (hnN : n ≤ N)
    (hscale : m ≤ CM * Y ^ boost) (hhigh : Y ^ (-c₀) ≤ Y ^ (1 - ε))
    (hboost : boost ≤ ε) :
    n * (m * (Q * (Y ^ (1 - ε) + Y ^ (-c₀)))) ≤
        (2 * N * CM * Q) * Y ^ (1 - ε + boost) ∧
    n * (m * Y ^ (-c₀)) ≤ (N * CM) * Y ^ (-(c₀ - boost)) ∧
    m * (2 * Q * N * Y ^ (1 - ε)) ≤ (2 * N * CM * Q) * Y := by
  have hY₀ := zero_lt_one.trans_le hY
  have hN : 0 ≤ N := hn.trans hnN
  have htarget : 0 ≤ Y ^ (1 - ε) := Real.rpow_nonneg hY₀.le _
  have hsum : Q * (Y ^ (1 - ε) + Y ^ (-c₀)) ≤ 2 * Q * Y ^ (1 - ε) := by
    calc
      _ ≤ Q * (Y ^ (1 - ε) + Y ^ (1 - ε)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hhigh) hQ
      _ = _ := by ring
  have hnm : n * m ≤ N * (CM * Y ^ boost) := mul_le_mul hnN hscale hm hN
  have ht := mul_le_mul_of_nonneg_right hnm (show 0 ≤ 2 * Q * Y ^ (1 - ε) by positivity)
  have hmphase := mul_le_mul_of_nonneg_right hnm (Real.rpow_nonneg hY₀.le (-c₀))
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ = (n * m) * (Q * (Y ^ (1 - ε) + Y ^ (-c₀))) := by ring
      _ ≤ (n * m) * (2 * Q * Y ^ (1 - ε)) := mul_le_mul_of_nonneg_left hsum (mul_nonneg hn hm)
      _ ≤ _ := ht
      _ = _ := by
        rw [Real.rpow_add hY₀]
        ring
  · calc
      _ = (n * m) * Y ^ (-c₀) := by ring
      _ ≤ _ := hmphase
      _ = _ := by
        rw [neg_sub, Real.rpow_sub hY₀, Real.rpow_neg hY₀.le, div_eq_mul_inv]
        ring
  · have hr : Y ^ (1 - ε + boost) ≤ Y := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hY
        (show 1 - ε + boost ≤ 1 by linarith only [hboost])
    calc
      _ ≤ (CM * Y ^ boost) * (2 * Q * N * Y ^ (1 - ε)) :=
        mul_le_mul_of_nonneg_right hscale (by positivity)
      _ = (2 * N * CM * Q) * Y ^ (1 - ε + boost) := by
        rw [Real.rpow_add hY₀]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hr (by positivity)

end Erdos269Proof

end

/- Inlined local module ForcingClockModelErrorRate. -/
section


/-! Transfer the actual clock chart error from the frame scale to the forcing scale. -/
namespace Erdos269Proof

theorem forcing_clock_model_error_of_linear_height
    {X Y τ ℓ g c C K Hbase Hmain Cbase Cmain saving : ℝ} {n : ℕ}
    (hX : 1 ≤ X) (hY : Y = X ^ τ) (hc : 0 < c) (hK : 0 ≤ K)
    (hbase : Hbase ≤ Cbase * Y) (hmain : Hmain ≤ Cmain * Y)
    (hCbase : 0 ≤ Cbase) (hCmain : 0 ≤ Cmain)
    (hmargin : τ * saving ≤ ℓ - g)
    (hconstant : K * (Cbase + 2 * (n : ℝ) * Cmain) / c ^ 2 ≤ C) :
    let δ := X ^ (g - τ - ℓ)
    let baseError := Hbase * δ / c ^ 2
    let mainError := 2 * (Hmain * δ / c ^ 2)
    K * (baseError + (n : ℝ) * mainError) ≤ C * Y ^ (-saving) := by
  intro δ baseError mainError
  have hX₀ := zero_lt_one.trans_le hX
  have hδ : 0 ≤ δ := Real.rpow_nonneg hX₀.le _
  have hden : 0 < c ^ 2 := sq_pos_of_pos hc
  have hB : baseError ≤ Cbase * Y * δ / c ^ 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hbase hδ) hden.le
  have hM : mainError ≤ 2 * (Cmain * Y * δ / c ^ 2) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hmain hδ) hden.le) (by norm_num)
  have hrate : Y * δ ≤ Y ^ (-saving) := by
    rw [hY]
    dsimp only [δ]
    rw [← Real.rpow_add hX₀, ← Real.rpow_mul hX₀.le]
    apply Real.rpow_le_rpow_of_exponent_le hX
    nlinarith only [hmargin]
  have hcoef : 0 ≤ K * (Cbase + 2 * (n : ℝ) * Cmain) / c ^ 2 := by positivity
  calc
    _ ≤ K * (Cbase * Y * δ / c ^ 2 + (n : ℝ) * (2 * (Cmain * Y * δ / c ^ 2))) :=
      mul_le_mul_of_nonneg_left (add_le_add hB (mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _))) hK
    _ = (K * (Cbase + 2 * (n : ℝ) * Cmain) / c ^ 2) * (Y * δ) := by ring
    _ ≤ _ := mul_le_mul hconstant hrate
      (mul_nonneg (hY.symm ▸ Real.rpow_nonneg hX₀.le τ) hδ) (hcoef.trans hconstant)

end Erdos269Proof

end

/- Inlined local module ForcingClockBandSampleRooms. -/
section



/-! The actual time and phase bands fund the logarithmic packet rooms and preserve the full model saving. -/
namespace Erdos269Proof

open Filter

theorem eventually_forcing_source_band_sample_rooms {P : Finset ℕ} (ref : P)
    {B ℓ₀ D cgap κ M CU CH CA speed c K V₀ CW a ω θ cT ε c₀ boost eLong longDecay saving τ : ℝ}
    (J maxLong : ℕ)
    (hM : 0 ≤ M) (hℓM : ℓ₀ ≤ M) (hCU : 0 ≤ CU) (hCH : 0 ≤ CH) (hCA : 0 ≤ CA)
    (hSpeed : 0 ≤ speed) (hc : 0 < c) (hK : 0 ≤ K) (hV₀ : 0 ≤ V₀) (hCW : 0 ≤ CW)
    (hWidth : 0 < a - ω) (hSave : a - ω ≤ saving)
    (hθ : 0 ≤ θ) (hθ₁ : θ < 1) (hcT : 0 < cT)
    (hMainTime : 1 - ε + boost < 1 - θ) (hLongTime : eLong < 1 - θ)
    (hMainDecay : boost < c₀) (hLongDecay : 0 < longDecay) (hboost : boost ≤ ε)
    {Q : ℝ} (hQ : 0 ≤ Q) :
    let Cbase := V₀ * speed + CW
    let Cmain := 2 * (J : ℝ) * Q
    let Cp := K * (Cbase + 2 * (J : ℝ) * Cmain) / c ^ 2
    0 ≤ Cp ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ (setup : ForcingClockPreband P ref Y B ℓ₀ D cgap κ),
      (setup.U : ℝ) ≤ CU * (Real.log Y) ^ ((P.card : ℝ) * (D + 1)) →
      ∀ {X ℓ g m T w longHeight longSpread : ℝ} {n k : ℕ},
      1 ≤ X → Y = X ^ τ → τ * saving ≤ ℓ - g →
      0 ≤ m → m ≤ Y ^ boost → Y ^ (-c₀) ≤ Y ^ (1 - ε) →
      n ≤ J → k ≤ maxLong →
      longHeight ≤ CH * Y ^ eLong → 0 ≤ longSpread → longSpread ≤ CA * Y ^ (-longDecay) →
      cT * Y ^ (1 - θ) ≤ T → T ≤ V₀ * Y → w ≤ CW * Y ^ (-a + ω) →
      let Hword := ⌈(B * Real.log Y + 2) / ℓ₀⌉₊
      let width := (Real.log Y) ^ (-D)
      let cap := (setup.U : ℝ) + (n : ℝ) * (m * (Q * (Y ^ (1 - ε) + Y ^ (-c₀)))) + (k : ℝ) * longHeight
      let εchart := (T * speed + w) * X ^ (g - τ - ℓ) / c ^ 2
      let εbase := εchart + (2 / c) * 2 * w
      let η := 2 * (m * (2 * Q * (J : ℝ) * Y ^ (1 - ε)) * X ^ (g - τ - ℓ) / c ^ 2)
      εbase + (width / 4 + (n : ℝ) * (m * Y ^ (-c₀)) + (k : ℝ) * longSpread) ≤ width ∧
      ((Hword : ℝ) + cap) * M + εbase < T / 2 ∧
      B * Real.log Y + 1 + M * cap < T / 2 ∧
      T + M * cap ≤ (V₀ + 1) * Y - B * Real.log Y - 1 ∧
      K * (εchart + (n : ℝ) * η) ≤ Cp * Y ^ (-saving) := by
  intro Cbase Cmain Cp
  let L := (2 / c) * 2
  let heightPower := max (1 - ε + boost) eLong
  let decay := min (a - ω) (min (c₀ - boost) longDecay)
  let CHeight := Cmain + (maxLong : ℝ) * CH
  let CWidth := Cbase / c ^ 2 + L * CW + (J : ℝ) + (maxLong : ℝ) * CA
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hCbase : 0 ≤ Cbase := by dsimp [Cbase]; positivity
  have hCmain : 0 ≤ Cmain := by dsimp [Cmain]; positivity
  have hCWidth : 0 ≤ CWidth := by dsimp [CWidth]; positivity
  have hCHeight : 0 ≤ CHeight := by dsimp [CHeight]; positivity
  have hCp : 0 ≤ Cp := by dsimp [Cp]; positivity
  have hdecay : 0 < decay := lt_min hWidth (lt_min (sub_pos.mpr hMainDecay) hLongDecay)
  have hrooms := eventually_forcing_actual_clock_rooms (B := B) (D := D) (c := cgap) (κ := κ)
    (CH := CHeight) (CW := CWidth) (V₀ := V₀) ref hM hℓM hCU hCHeight hCWidth
      (max_lt hMainTime hLongTime) hdecay hθ hθ₁ hcT
  refine ⟨hCp, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hrooms] with Y hY hroom
  intro setup hU X ℓ g m T w longHeight longSpread n k hX hYX hSaving hm hscale hHigh
    hn hk hHeight hSpread₀ hSpread hT hTV hw Hword width cap εchart εbase η
  have hy : 0 < Y := zero_lt_one.trans_le hY
  have hn' : (n : ℝ) ≤ J := by exact_mod_cast hn
  have hk' : (k : ℝ) ≤ maxLong := by exact_mod_cast hk
  have ⟨hMainH, hMainS, hMainLinear⟩ := forcing_main_clock_power_caps hY
    (show (0 : ℝ) ≤ 1 by norm_num) hQ hm (Nat.cast_nonneg _)
    hn' (by simpa only [one_mul] using hscale) hHigh hboost
  simp only [mul_one] at hMainH hMainS hMainLinear
  have hBaseLinear : T * speed + w ≤ Cbase * Y := by
    have hwpow : Y ^ (-a + ω) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY (by linarith)
    have hw' : w ≤ CW := hw.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hwpow hCW)
    have hT' := mul_le_mul_of_nonneg_right hTV hSpeed
    have hw'' := le_mul_of_one_le_right hCW hY
    dsimp only [Cbase]
    nlinarith only [hT', hw', hw'']
  have hChart : εchart ≤ (Cbase / c ^ 2) * Y ^ (-saving) := by
    have hb := forcing_clock_model_error_of_linear_height (n := 0) (Hmain := 0) (Cmain := 0)
      (K := 1) (C := Cbase / c ^ 2) hX hYX hc zero_le_one hBaseLinear
      (by simp) hCbase le_rfl hSaving (by simp)
    simpa only [Nat.cast_zero, zero_mul, add_zero, one_mul] using hb
  have hη : K * (εchart + (n : ℝ) * η) ≤ Cp * Y ^ (-saving) :=
    forcing_clock_model_error_of_linear_height hX hYX hc hK hBaseLinear
      hMainLinear hCbase hCmain hSaving (by
        dsimp only [Cp]
        gcongr)
  have hChartDecay : εchart ≤ (Cbase / c ^ 2) * Y ^ (-decay) :=
    hChart.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY
      (neg_le_neg ((min_le_left _ _).trans hSave))) (by positivity))
  have hwDecay : w ≤ CW * Y ^ (-decay) := hw.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hY (by linarith only [min_le_left (a - ω) (min (c₀ - boost) longDecay)])) hCW)
  have hMainS' : (n : ℝ) * (m * Y ^ (-c₀)) ≤ (J : ℝ) * Y ^ (-decay) :=
    hMainS.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY
      (neg_le_neg ((min_le_right _ _).trans (min_le_left _ _)))) (Nat.cast_nonneg _))
  have hLongS : (k : ℝ) * longSpread ≤ ((maxLong : ℝ) * CA) * Y ^ (-decay) := calc
    _ ≤ (maxLong : ℝ) * (CA * Y ^ (-longDecay)) :=
      mul_le_mul hk' hSpread hSpread₀ (Nat.cast_nonneg _)
    _ = ((maxLong : ℝ) * CA) * Y ^ (-longDecay) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY
      (neg_le_neg ((min_le_right _ _).trans (min_le_right _ _)))) (by positivity)
  let otherS := (n : ℝ) * (m * Y ^ (-c₀)) + (k : ℝ) * longSpread
  have hotherS : 0 ≤ otherS := by dsimp [otherS]; positivity
  have hspread : εbase + otherS ≤ CWidth * Y ^ (-decay) := calc
    _ ≤ (Cbase / c ^ 2) * Y ^ (-decay) + L * (CW * Y ^ (-decay)) +
      ((J : ℝ) * Y ^ (-decay) + ((maxLong : ℝ) * CA) * Y ^ (-decay)) :=
      (add_le_add) (add_le_add hChartDecay (mul_le_mul_of_nonneg_left hwDecay hL)) (add_le_add hMainS' hLongS)
    _ = _ := by dsimp only [CWidth]; ring
  have hMainHeight : (n : ℝ) * (m * (Q * (Y ^ (1 - ε) + Y ^ (-c₀)))) ≤ Cmain * Y ^ heightPower :=
    hMainH.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY (le_max_left _ _)) hCmain)
  have hLongHeight : (k : ℝ) * longHeight ≤ ((maxLong : ℝ) * CH) * Y ^ heightPower := calc
    _ ≤ (k : ℝ) * (CH * Y ^ eLong) := mul_le_mul_of_nonneg_left hHeight (Nat.cast_nonneg _)
    _ ≤ (maxLong : ℝ) * (CH * Y ^ eLong) := mul_le_mul_of_nonneg_right hk' (by positivity)
    _ = ((maxLong : ℝ) * CH) * Y ^ eLong := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY (le_max_right _ _)) (by positivity)
  let otherH := (n : ℝ) * (m * (Q * (Y ^ (1 - ε) + Y ^ (-c₀)))) + (k : ℝ) * longHeight
  have hotherH : otherH ≤ CHeight * Y ^ heightPower := by
    rw [show CHeight * Y ^ heightPower = Cmain * Y ^ heightPower +
      ((maxLong : ℝ) * CH) * Y ^ heightPower by dsimp only [CHeight]; ring]
    exact add_le_add hMainHeight hLongHeight
  obtain ⟨hwidth, hroomH, hleft, hright⟩ :=
    hroom setup hU otherH otherS εbase T hotherH hotherS hspread hT hTV
  exact ⟨by simpa only [otherS, add_assoc] using hwidth,
    by simpa only [otherH, cap, add_assoc] using hroomH,
    by simpa only [otherH, cap, add_assoc] using hleft,
    by simpa only [otherH, cap, add_assoc] using hright, hη⟩

end Erdos269Proof


end

/- Inlined local module ForcingLiteralDigitRates. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! The finite long/main multiplicities and short telescope fit the endgame fiber allowance. -/
namespace Erdos269Proof

open Filter

theorem eventually_forcing_literal_digit_budget
    {r bands maxLong : ℕ} {CU Ccross d crossingPower budgetPower : ℝ}
    (hCU : 0 ≤ CU) (hCcross : 0 ≤ Ccross) (hpower : crossingPower < budgetPower) :
    ∀ᶠ Y : ℝ in atTop, ∀ U : ℕ, ∀ crossingBound : ℝ,
      (U : ℝ) ≤ CU * (Real.log Y) ^ d →
      crossingBound ≤ Ccross * Y ^ crossingPower →
      forcingLiteralDigitBudget r bands maxLong U crossingBound ≤ Y ^ budgetPower := by
  let C := ((2 : ℝ) ^ maxLong *
    (mainPrimeRosterBound r bands * (2 : ℝ) ^ (r * mainPrimeRosterBound r bands))) * CU * Ccross
  have hC : 0 ≤ C := by dsimp [C]; positivity
  filter_upwards [sourceChamber_polylog_roster_absorbed (p := d) hC (sub_pos.mpr hpower),
    eventually_gt_atTop (1 : ℝ)] with Y hlog hY
  intro U crossingBound hU hcross
  have hy : 0 < Y := zero_lt_one.trans hY
  calc
    _ ≤ forcingLiteralDigitBudget r bands maxLong U (Ccross * Y ^ crossingPower) := by
      unfold forcingLiteralDigitBudget
      exact mul_le_mul_of_nonneg_left hcross (by positivity)
    _ ≤ C * (Real.log Y) ^ d * Y ^ crossingPower := by
      unfold forcingLiteralDigitBudget C
      calc
        _ = (U : ℝ) * ((2 : ℝ) ^ maxLong *
            (mainPrimeRosterBound r bands * (2 : ℝ) ^ (r * mainPrimeRosterBound r bands)) *
            (Ccross * Y ^ crossingPower)) := by ring
        _ ≤ (CU * (Real.log Y) ^ d) * ((2 : ℝ) ^ maxLong *
            (mainPrimeRosterBound r bands * (2 : ℝ) ^ (r * mainPrimeRosterBound r bands)) *
            (Ccross * Y ^ crossingPower)) :=
          mul_le_mul_of_nonneg_right hU (by positivity)
        _ = _ := by ring
    _ ≤ Y ^ (budgetPower - crossingPower) * Y ^ crossingPower :=
      mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hy.le _)
    _ = _ := by rw [← Real.rpow_add hy, sub_add_cancel]

end Erdos269Proof

end

/- Inlined local module StrictAsymptoticPrimes. -/
section



/-! The strict two-term smooth count for every prime set of rank at least two. -/

namespace Erdos269Proof

theorem strict_smooth_count_two_term_of_primes {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hcard : 2 ≤ P.card) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 2 ∧
      StrictTwoTermExpansion (smoothLogCount P) P.card
        (strictSmoothLeading P) (strictSmoothSecond P) σ := by
  have hlt : 1 < P.card := hcard
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hlt
  obtain ⟨c, κ, hc, _, hsep⟩ := exists_primeLogSeparation_finset P hP
  let k := max 1 ⌈κ⌉₊
  have hk : 0 < k := zero_lt_one.trans_le (le_max_left _ _)
  have hq' : (⟨p, hp⟩ : P) ≠ ⟨q, hq⟩ := fun h => hpq (congrArg Subtype.val h)
  exact ⟨rotationPowerSaving k, (rotationPowerSaving_bounds hk).1, (rotationPowerSaving_bounds hk).2,
    strict_smooth_count_two_term_of_logSeparation hP ⟨p, hp⟩ ⟨q, hq⟩ hq' hc hsep⟩



end Erdos269Proof

end

/- Inlined local module ForcingSampleScaledPrincipal. -/
section



/-! Bounds for the entire physical time window, with a common saving in the strict count. -/

namespace Erdos269Proof

theorem forcing_smooth_principal_bounds_of_primes {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hr : 3 ≤ P.card) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 2 ∧
      ∀ K : ℝ, 1 ≤ K →
        ∃ C₀ C₁ C₂ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
          ∀ Y : ℝ, 1 ≤ Y → ∀ t ∈ Set.Icc (1 : ℝ) (K * Y),
            |(smoothLogCount P t : ℝ) - forcingPrincipal P 0 t| ≤
              C₀ * Y ^ ((P.card : ℝ) - 1 - σ) ∧
            |forcingPrincipal P 1 t| ≤ C₁ * Y ^ (P.card - 1) ∧
            |forcingPrincipal P 2 t| ≤ C₂ * Y ^ (P.card - 2) := by
  obtain ⟨σ, hσ, hσhalf, A, hA, hcount⟩ :=
    strict_smooth_count_two_term_of_primes hP (by omega)
  refine ⟨σ, hσ, hσhalf, fun K hK => ?_⟩
  let e := (P.card : ℝ) - 1 - σ
  let coeff (k : ℕ) := strictSmoothLeading P * (P.card.descFactorial k : ℝ) +
    strictSmoothSecond P * ((P.card - 1).descFactorial k : ℝ)
  have hc (k : ℕ) : 0 ≤ coeff k := by
    dsimp [coeff]
    exact add_nonneg (mul_nonneg (strictSmoothLeading_pos hP).le (Nat.cast_nonneg _))
      (mul_nonneg (forcingSmoothSecond_nonneg hP) (Nat.cast_nonneg _))
  have h1K : 0 ≤ 1 + K := by linarith
  refine ⟨A * (1 + K) ^ e, coeff 1 * K ^ (P.card - 1), coeff 2 * K ^ (P.card - 2),
    mul_nonneg hA (Real.rpow_nonneg h1K _), mul_nonneg (hc 1) (pow_nonneg (by linarith) _),
    mul_nonneg (hc 2) (pow_nonneg (by linarith) _), fun Y hY t ht => ?_⟩
  have ht₀ : 0 ≤ t := zero_le_one.trans ht.1
  have hY₀ : 0 ≤ Y := zero_le_one.trans hY
  have hre : (3 : ℝ) ≤ P.card := by exact_mod_cast hr
  have he : 0 ≤ e := by dsimp [e]; linarith
  have hderiv (k : ℕ) : |forcingPrincipal P k t| ≤ coeff k * K ^ (P.card - k) * Y ^ (P.card - k) := by
    have h := forcingPrincipal_derivative_bounds hP k ht.1
    have hnonneg : 0 ≤ forcingPrincipal P k t :=
      le_trans (mul_nonneg (mul_nonneg (strictSmoothLeading_pos hP).le (Nat.cast_nonneg _))
        (pow_nonneg ht₀ _)) h.1
    rw [abs_of_nonneg hnonneg, mul_assoc, ← mul_pow]
    exact h.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₀ ht.2 _) (hc k))
  refine ⟨?_, hderiv 1, hderiv 2⟩
  rw [forcingPrincipal_zero]
  have htime : 1 + t ≤ (1 + K) * Y := by
    rw [add_mul, one_mul]
    exact add_le_add hY ht.2
  calc
    _ ≤ A * (1 + t) ^ e := hcount t ht₀
    _ ≤ A * ((1 + K) * Y) ^ e :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) htime he) hA
    _ = _ := by rw [Real.mul_rpow h1K hY₀, mul_assoc]

end Erdos269Proof


end

/- Inlined local module WeightedMinWallBlocks. -/
section


/-! Away from null subspaces, tied blocks on a wall are its identical restricted phase forms. -/

namespace Erdos269Proof

open Filter MeasureTheory

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def wallPhaseMap (a : ι → ℝ) (b : ι → E →L[ℝ] ℝ)
    (g : E →L[ℝ] ℝ) (i : ι) : E →L[ℝ] ℝ :=
  a i • g + b i

noncomputable def wallPhaseBlocks (s : Finset ι) (a : ι → ℝ) (b : ι → E →L[ℝ] ℝ)
    (g : E →L[ℝ] ℝ) : Finset (E →L[ℝ] ℝ) := by
  classical
  exact s.image (wallPhaseMap a b g)

noncomputable def wallBlockLabels (s : Finset ι) (a : ι → ℝ) (b : ι → E →L[ℝ] ℝ)
    (g u : E →L[ℝ] ℝ) : Finset ι := by
  classical
  exact s.filter fun i => wallPhaseMap a b g i = u

theorem wallPhaseMap_apply (a : ι → ℝ) (b : ι → E →L[ℝ] ℝ) (g : E →L[ℝ] ℝ)
    (i : ι) (y : E) :
    wallPhaseMap a b g i y = a i * g y + b i y := by
  simp only [wallPhaseMap, add_apply, smul_apply, smul_eq_mul]

theorem wallBlockLabels_nonempty (s : Finset ι) (a : ι → ℝ) (b : ι → E →L[ℝ] ℝ)
    (g : E →L[ℝ] ℝ) {u : E →L[ℝ] ℝ} (hu : u ∈ wallPhaseBlocks s a b g) :
    (wallBlockLabels s a b g u).Nonempty := by
  classical
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hu
  exact ⟨i, Finset.mem_filter.mpr ⟨hi, he⟩⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem ae_sum_wallPhaseBlocks (μ : Measure E) [Measure.IsAddHaarMeasure μ] (s : Finset ι)
    (a : ι → ℝ) (b : ι → E →L[ℝ] ℝ) (g : E →L[ℝ] ℝ)
    (F : E → Finset ι → ℝ → ℝ) :
    ∀ᵐ y ∂μ,
      (∑ u ∈ s.image (fun i => a i * g y + b i y),
        F y (s.filter fun i => a i * g y + b i y = u) u) =
      ∑ u ∈ wallPhaseBlocks s a b g, F y (wallBlockLabels s a b g u) (u y) := by
  classical
  filter_upwards [ae_evaluation_injOn_finset_clm μ (wallPhaseBlocks s a b g)] with y hy
  have hlevels : s.image (fun i => a i * g y + b i y) =
      (wallPhaseBlocks s a b g).image (fun u => u y) := by
    simp only [wallPhaseBlocks, Finset.image_image, Function.comp_def, wallPhaseMap_apply]
  rw [hlevels, Finset.sum_image hy]
  apply Finset.sum_congr rfl
  intro u hu
  congr 1
  ext i
  simp only [wallBlockLabels, Finset.mem_filter]
  constructor
  · rintro ⟨hi, he⟩
    refine ⟨hi, hy (Finset.mem_image_of_mem _ hi) hu ?_⟩
    simpa only [wallPhaseMap_apply] using he
  · rintro ⟨hi, he⟩
    exact ⟨hi, by rw [← wallPhaseMap_apply, he]⟩

end Erdos269Proof

end

/- Inlined local module WeightedMinTieBlocks. -/
section



/-! A tied block contributes its own slope jump times the product of the later weights. -/

open scoped BigOperators

namespace Erdos269Proof

noncomputable def forcingTieBlock {ι : Type*} (s : Finset ι) (phase : ι → ℝ) (q : ℝ) : Finset ι := by
  classical
  exact s.filter (fun i => phase i = q)

noncomputable def forcingAboveBlock {ι : Type*} (s : Finset ι) (phase : ι → ℝ) (q : ℝ) : Finset ι := by
  classical
  exact s.filter (fun i => q < phase i)

theorem mem_forcingTieBlock {ι : Type*} (s : Finset ι) (phase : ι → ℝ) (q : ℝ) (i : ι) :
    i ∈ forcingTieBlock s phase q ↔ i ∈ s ∧ phase i = q := by
  classical simp [forcingTieBlock]

theorem mem_forcingAboveBlock {ι : Type*} (s : Finset ι) (phase : ι → ℝ) (q : ℝ) (i : ι) :
    i ∈ forcingAboveBlock s phase q ↔ i ∈ s ∧ q < phase i := by
  classical simp [forcingAboveBlock]

noncomputable def forcingCoincidentJump {ι : Type*} (s : Finset ι) (prime a : ι → ℝ) : ℝ :=
  forcingWeightedSlopeJump s prime a (fun _ => 0) 0

private theorem forcingSubsetMinimum_mem {ι : Type*} (s : Finset ι) (v : ι → ℝ) (hs : s.Nonempty) :
    forcingSubsetMinimum v s ∈ s.image v := by
  classical
  rw [forcingSubsetMinimum, dite_eq_left (hs.image v)]
  exact Finset.min'_mem _ _

private theorem forcingSubsetMinimum_le {ι : Type*} {s : Finset ι} (v : ι → ℝ) {i : ι} (hi : i ∈ s) :
    forcingSubsetMinimum v s ≤ v i := by
  classical
  rw [forcingSubsetMinimum, dite_eq_left ((show s.Nonempty from ⟨i, hi⟩).image v)]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hi)

private theorem forcingSubsetMinimum_eq_of_lower {ι : Type*} {s : Finset ι} (v : ι → ℝ)
    {i : ι} (hi : i ∈ s) (hlower : ∀ j ∈ s, v i ≤ v j) : forcingSubsetMinimum v s = v i := by
  classical
  apply (forcingSubsetMinimum_le v hi).antisymm
  obtain ⟨j, hj, h⟩ := Finset.mem_image.mp (forcingSubsetMinimum_mem s v ⟨i, hi⟩)
  rw [← h]
  exact hlower j hj

private theorem affineSubsetSlopeJump_zero_empty {ι : Type*} (a b : ι → ℝ) (x : ℝ) :
    affineSubsetSlopeJump ∅ a b x = 0 := by
  simp [affineSubsetSlopeJump]

theorem affineSubsetSlopeJump_minimum_block {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a b : ι → ℝ) (x : ℝ) :
    let v := fun i => a i * x + b i
    let q := forcingSubsetMinimum v s
    affineSubsetSlopeJump s a b x =
      affineSubsetSlopeJump (forcingTieBlock s v q) a (fun _ => 0) 0 := by
  classical
  let v := fun i => a i * x + b i
  let q := forcingSubsetMinimum v s
  let block := forcingTieBlock s v q
  have hleft : finiteAffineActive s hs a b x = block := by
    ext i
    simp only [finiteAffineActive, Finset.mem_filter, block, mem_forcingTieBlock, q, v,
      forcingSubsetMinimum_affine_eq s hs a b x, eq_comm]
  have hblock : block.Nonempty := hleft ▸ finiteAffineActive_nonempty s hs a b x
  have hright : finiteAffineActive block hblock a (fun _ => 0) 0 = block := by
    ext i
    simp [finiteAffineActive, finiteAffineMin, Finset.inf'_const]
  change affineSubsetSlopeJump s a b x = affineSubsetSlopeJump block a (fun _ => 0) 0
  simp only [affineSubsetSlopeJump, dite_eq_left hs, dite_eq_left hblock, finiteAffineSlopeJump]
  congr 1
  · exact Finset.inf'_congr _ (hleft.trans hright.symm) (fun _ _ => rfl)
  · exact Finset.sup'_congr _ (hleft.trans hright.symm) (fun _ _ => rfl)

private theorem forcing_sum_nonempty_powerset {ι : Type*} (s : Finset ι) (f : Finset ι → ℝ)
    (hzero : f ∅ = 0) :
    (∑ S ∈ s.powerset.filter Finset.Nonempty, f S) = ∑ S ∈ s.powerset, f S := by
  classical
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro S hS hnot
  have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp (fun hne =>
    hnot (Finset.mem_filter.mpr ⟨hS, hne⟩))
  rwa [he]

private theorem forcing_tied_fiber_sum {ι : Type*} (s : Finset ι)
    (prime a b : ι → ℝ) (x q : ℝ) :
    let v := fun i => a i * x + b i
    ∑ S ∈ (s.powerset.filter Finset.Nonempty).filter (fun S => forcingSubsetMinimum v S = q),
      (∏ i ∈ S, (prime i - 1)) * affineSubsetSlopeJump S a b x =
      forcingCoincidentJump (forcingTieBlock s v q) prime a * ∏ i ∈ forcingAboveBlock s v q, prime i := by
  classical
  let v := fun i => a i * x + b i
  let block := forcingTieBlock s v q
  let above := forcingAboveBlock s v q
  let fiber := (s.powerset.filter Finset.Nonempty).filter (fun S => forcingSubsetMinimum v S = q)
  let weight (S : Finset ι) := ∏ i ∈ S, (prime i - 1)
  let parts := (block.powerset.filter Finset.Nonempty) ×ˢ above.powerset
  let split (S : Finset ι) := (forcingTieBlock S v q, forcingAboveBlock S v q)
  let join (p : Finset ι × Finset ι) := p.1 ∪ p.2
  change (∑ S ∈ fiber, weight S * affineSubsetSlopeJump S a b x) = _
  have hfiber (S : Finset ι) (hS : S ∈ fiber) :
      S ⊆ s ∧ S.Nonempty ∧ forcingSubsetMinimum v S = q := by simpa [fiber, and_assoc] using hS
  have hparts (p : Finset ι × Finset ι) (hp : p ∈ parts) :
      p.1 ⊆ block ∧ p.1.Nonempty ∧ p.2 ⊆ above := by simpa [parts, and_assoc] using hp
  have hjoin_min (p : Finset ι × Finset ι) (hp : p ∈ parts) : forcingSubsetMinimum v (join p) = q := by
    obtain ⟨hA, ⟨i, hi⟩, hH⟩ := hparts p hp
    have hvi := (mem_forcingTieBlock s v q i).mp (hA hi) |>.2
    rw [← hvi]
    apply forcingSubsetMinimum_eq_of_lower v (Finset.mem_union_left _ hi)
    intro j hj
    rw [hvi]
    rcases Finset.mem_union.mp hj with hj | hj
    · exact ((mem_forcingTieBlock s v q j).mp (hA hj)).2.ge
    · exact ((mem_forcingAboveBlock s v q j).mp (hH hj)).2.le
  have hsplit (S : Finset ι) (hS : S ∈ fiber) : split S ∈ parts := by
    obtain ⟨hSsub, hs, hmin⟩ := hfiber S hS
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩, Finset.mem_powerset.mpr ?_⟩
    · intro i hi
      obtain ⟨hi, hv⟩ := (mem_forcingTieBlock S v q i).mp hi
      exact (mem_forcingTieBlock s v q i).mpr ⟨hSsub hi, hv⟩
    · obtain ⟨i, hi, hv⟩ := Finset.mem_image.mp (forcingSubsetMinimum_mem S v hs)
      exact ⟨i, (mem_forcingTieBlock S v q i).mpr ⟨hi, hv.trans hmin⟩⟩
    · intro i hi
      obtain ⟨hi, hv⟩ := (mem_forcingAboveBlock S v q i).mp hi
      exact (mem_forcingAboveBlock s v q i).mpr ⟨hSsub hi, hv⟩
  have hjoin (p : Finset ι × Finset ι) (hp : p ∈ parts) : join p ∈ fiber := by
    obtain ⟨hA, hne, hH⟩ := hparts p hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩, hjoin_min p hp⟩
    · intro i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · exact ((mem_forcingTieBlock s v q i).mp (hA hi)).1
      · exact ((mem_forcingAboveBlock s v q i).mp (hH hi)).1
    · exact hne.mono Finset.subset_union_left
  have hleft (S : Finset ι) (hS : S ∈ fiber) : join (split S) = S := by
    obtain ⟨_, _, hmin⟩ := hfiber S hS
    ext i
    simp only [join, split, Finset.mem_union, mem_forcingTieBlock, mem_forcingAboveBlock]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro hi
      have hq : q ≤ v i := hmin ▸ forcingSubsetMinimum_le v hi
      rcases hq.eq_or_lt with h | h
      · exact Or.inl ⟨hi, h.symm⟩
      · exact Or.inr ⟨hi, h⟩
  have hright (p : Finset ι × Finset ι) (hp : p ∈ parts) : split (join p) = p := by
    obtain ⟨hA, _, hH⟩ := hparts p hp
    apply Prod.ext <;> ext i
    · change i ∈ forcingTieBlock (join p) v q ↔ i ∈ p.1
      simp only [mem_forcingTieBlock, join, Finset.mem_union]
      constructor
      · rintro ⟨hi | hi, hval⟩
        · exact hi
        · exact False.elim (((mem_forcingAboveBlock s v q i).mp (hH hi)).2.ne hval.symm)
      · exact fun hi => ⟨Or.inl hi, ((mem_forcingTieBlock s v q i).mp (hA hi)).2⟩
    · change i ∈ forcingAboveBlock (join p) v q ↔ i ∈ p.2
      simp only [mem_forcingAboveBlock, join, Finset.mem_union]
      constructor
      · rintro ⟨hi | hi, hval⟩
        · exact False.elim (hval.ne (((mem_forcingTieBlock s v q i).mp (hA hi)).2).symm)
        · exact hi
      · exact fun hi => ⟨Or.inr hi, ((mem_forcingAboveBlock s v q i).mp (hH hi)).2⟩
  have hdisj (S : Finset ι) : Disjoint (split S).1 (split S).2 := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (((mem_forcingAboveBlock S v q i).mp hj).2).ne
      (((mem_forcingTieBlock S v q i).mp hi).2).symm
  calc
    _ = ∑ p ∈ parts, (weight p.1 * affineSubsetSlopeJump p.1 a (fun _ => 0) 0) * weight p.2 := by
      apply Finset.sum_nbij' split join hsplit hjoin hleft hright
      intro S hS
      obtain ⟨_, hs, hmin⟩ := hfiber S hS
      have hjump := affineSubsetSlopeJump_minimum_block S hs a b x
      change affineSubsetSlopeJump S a b x =
        affineSubsetSlopeJump (forcingTieBlock S v (forcingSubsetMinimum v S)) a (fun _ => 0) 0 at hjump
      rw [hmin] at hjump
      have hweight : weight S = weight (split S).1 * weight (split S).2 := by
        calc
          _ = weight (join (split S)) := congrArg weight (hleft S hS).symm
          _ = _ := Finset.prod_union (hdisj S)
      rw [hweight, hjump]
      change (weight (split S).1 * weight (split S).2) *
        affineSubsetSlopeJump (split S).1 a (fun _ => 0) 0 = _
      ring
    _ = _ := by
      dsimp only [parts]
      rw [Finset.sum_product]
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      have hAbove : (∑ H ∈ above.powerset, weight H) = ∏ i ∈ above, prime i := by
        simpa only [weight, sub_add_cancel] using
          (Finset.prod_add_one (f := fun i => prime i - 1) above).symm
      rw [hAbove, forcing_sum_nonempty_powerset block _ (by simp [affineSubsetSlopeJump_zero_empty])]
      rfl

theorem forcingWeightedSlopeJump_eq_tie_blocks {ι : Type*} (s : Finset ι)
    (prime a b : ι → ℝ) (x : ℝ) :
    let v := fun i => a i * x + b i
    forcingWeightedSlopeJump s prime a b x = ∑ q ∈ s.image v,
      forcingCoincidentJump (forcingTieBlock s v q) prime a * ∏ i ∈ forcingAboveBlock s v q, prime i := by
  classical
  let v := fun i => a i * x + b i
  let t := s.powerset.filter Finset.Nonempty
  let f (S : Finset ι) := (∏ i ∈ S, (prime i - 1)) * affineSubsetSlopeJump S a b x
  have hmaps (S : Finset ι) (hS : S ∈ t) : forcingSubsetMinimum v S ∈ s.image v := by
    obtain ⟨hS, hs⟩ := Finset.mem_filter.mp hS
    exact Finset.image_subset_image (Finset.mem_powerset.mp hS) (forcingSubsetMinimum_mem S v hs)
  change (∑ S ∈ s.powerset, f S) = _
  rw [← forcing_sum_nonempty_powerset s f (by simp [f, affineSubsetSlopeJump_zero_empty])]
  rw [← Finset.sum_fiberwise_of_maps_to (s := t) (t := s.image v) hmaps f]
  apply Finset.sum_congr rfl
  intro q _
  exact forcing_tied_fiber_sum s prime a b x q

end Erdos269Proof

end

/- Inlined local module WeightedMinWallDensities. -/
section



/-! Each tied block contributes a fixed jump times the prime product above it. -/

namespace Erdos269Proof

open Filter MeasureTheory
open scoped Distributions

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def weightedWallBlockDensity (s : Finset ι) (prime a : ι → ℝ)
    (b : ι → E →L[ℝ] ℝ) (g u : E →L[ℝ] ℝ) (y : E) : ℝ :=
  forcingCoincidentJump (wallBlockLabels s a b g u) prime a *
    ∏ i ∈ forcingAboveBlock s (fun i => a i * g y + b i y) (u y), prime i

theorem ae_forcingWeightedSlopeJump_eq_wallBlockDensities
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] (s : Finset ι) (prime a : ι → ℝ)
    (b : ι → E →L[ℝ] ℝ) (g : E →L[ℝ] ℝ) :
    ∀ᵐ y ∂μ, forcingWeightedSlopeJump s prime a (fun i => b i y) (g y) =
      ∑ u ∈ wallPhaseBlocks s a b g, weightedWallBlockDensity s prime a b g u y := by
  let F : E → Finset ι → ℝ → ℝ := fun y S q =>
    forcingCoincidentJump S prime a *
      ∏ i ∈ forcingAboveBlock s (fun i => a i * g y + b i y) q, prime i
  filter_upwards [ae_sum_wallPhaseBlocks μ s a b g F] with y hy
  rw [forcingWeightedSlopeJump_eq_tie_blocks]
  exact hy

theorem vertical_distribution_weightedMinimum_wall_block_densities
    (s : Finset ι) (μ : Measure E) [Measure.IsAddHaarMeasure μ] (prime a : ι → ℝ)
    (b : ι → E →L[ℝ] ℝ)
    (hf : LocallyIntegrableOn (verticalWeightedMinimum s prime a (fun y i => b i y))
      (⊤ : TopologicalSpace.Opens (E × ℝ)) (μ.prod volume))
    (φ : 𝓓((⊤ : TopologicalSpace.Opens (E × ℝ)), ℝ)) :
    distributionDirections [((0 : E), (1 : ℝ)), (0, 1)]
      (Distribution.ofFun ⊤ (verticalWeightedMinimum s prime a (fun y i => b i y)) (μ.prod volume) ⊤) φ =
      ∫ y, ∑ g ∈ affineCrossingMaps s a b, ∑ u ∈ wallPhaseBlocks s a b g,
        weightedWallBlockDensity s prime a b g u y * φ (y, g y) ∂μ := by
  rw [vertical_distribution_weightedMinimum_wall_graphs s μ prime a b hf φ]
  apply integral_congr_ae
  have h := (Filter.eventually_all_finset (affineCrossingMaps s a b)).mpr
    (fun g _ => ae_forcingWeightedSlopeJump_eq_wallBlockDensities μ s prime a b g)
  filter_upwards [h] with y hy
  apply Finset.sum_congr rfl
  intro g hg
  rw [hy g hg, Finset.sum_mul]

end Erdos269Proof

end

/- Inlined local module WeightedMinWallOrder. -/
section


/-! The slope-jump density is constant on each weak-order cell of a wall. -/

namespace Erdos269Proof

private theorem finiteAffineMin_eq_line_iff {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a b : ι → ℝ) (x : ℝ) {i : ι} (hi : i ∈ s) :
    finiteAffineMin s hs a b x = a i * x + b i ↔
      ∀ j ∈ s, a i * x + b i ≤ a j * x + b j := by
  constructor
  · intro he j hj
    rw [← he]
    exact Finset.inf'_le _ hj
  · intro h
    exact le_antisymm (Finset.inf'_le _ hi) (Finset.le_inf' _ _ h)

theorem affineSubsetSlopeJump_eq_of_weak_order {ι : Type*} (s : Finset ι)
    (a b c : ι → ℝ) (x y : ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, a i * x + b i ≤ a j * x + b j ↔
      a i * y + c i ≤ a j * y + c j) :
    affineSubsetSlopeJump s a b x = affineSubsetSlopeJump s a c y := by
  classical
  by_cases hs : s.Nonempty
  · have he : finiteAffineActive s hs a b x = finiteAffineActive s hs a c y := by
      ext i
      simp only [finiteAffineActive, Finset.mem_filter]
      constructor <;> rintro ⟨hi, hm⟩ <;> refine ⟨hi, ?_⟩
      · apply (finiteAffineMin_eq_line_iff s hs a c y hi).mpr
        intro j hj
        exact (h i hi j hj).mp ((finiteAffineMin_eq_line_iff s hs a b x hi).mp hm j hj)
      · apply (finiteAffineMin_eq_line_iff s hs a b x hi).mpr
        intro j hj
        exact (h i hi j hj).mpr ((finiteAffineMin_eq_line_iff s hs a c y hi).mp hm j hj)
    simp only [affineSubsetSlopeJump, dite_eq_left hs, finiteAffineSlopeJump]
    congr 1
    · exact Finset.inf'_congr (finiteAffineActive_nonempty s hs a b x) he (fun _ _ => rfl)
    · exact Finset.sup'_congr (finiteAffineActive_nonempty s hs a b x) he (fun _ _ => rfl)
  · simp only [affineSubsetSlopeJump, dite_eq_right hs]

theorem forcingWeightedSlopeJump_eq_of_weak_order {ι : Type*} (s : Finset ι)
    (prime a b c : ι → ℝ) (x y : ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, a i * x + b i ≤ a j * x + b j ↔
      a i * y + c i ≤ a j * y + c j) :
    forcingWeightedSlopeJump s prime a b x = forcingWeightedSlopeJump s prime a c y := by
  apply Finset.sum_congr rfl
  intro S hS
  have hsub := Finset.mem_powerset.mp hS
  rw [affineSubsetSlopeJump_eq_of_weak_order S a b c x y (fun i hi j hj => h i (hsub hi) j (hsub hj))]

section Graph

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def wallComparisonMap (a : ι → ℝ) (b : ι → E →L[ℝ] ℝ)
    (g : E →L[ℝ] ℝ) (i j : ι) : E →L[ℝ] ℝ :=
  (a j - a i) • g + (b j - b i)

theorem wallComparisonMap_nonneg_iff (a : ι → ℝ) (b : ι → E →L[ℝ] ℝ)
    (g : E →L[ℝ] ℝ) (i j : ι) (x : E) :
    0 ≤ wallComparisonMap a b g i j x ↔ a i * g x + b i x ≤ a j * g x + b j x := by
  simp only [wallComparisonMap, add_apply, smul_apply, sub_apply, smul_eq_mul]
  constructor <;> intro h <;> linarith only [h]

theorem forcingWeightedSlopeJump_eq_on_wall_order_cells (s : Finset ι) (prime a : ι → ℝ)
    (b : ι → E →L[ℝ] ℝ) (g : E →L[ℝ] ℝ) (x y : E)
    (h : ∀ i ∈ s, ∀ j ∈ s,
      0 ≤ wallComparisonMap a b g i j x ↔ 0 ≤ wallComparisonMap a b g i j y) :
    forcingWeightedSlopeJump s prime a (fun i => b i x) (g x) =
      forcingWeightedSlopeJump s prime a (fun i => b i y) (g y) := by
  apply forcingWeightedSlopeJump_eq_of_weak_order
  intro i hi j hj
  rw [← wallComparisonMap_nonneg_iff a b g, ← wallComparisonMap_nonneg_iff a b g]
  exact h i hi j hj

end Graph

end Erdos269Proof

end

/- Inlined local module WeightedMinAnchorJumps. -/
section



/-! A tie-block summand only uses the signs of comparisons with its anchor. -/

open scoped BigOperators

namespace Erdos269Proof

theorem forcingCoincidentJump_eq_zero_of_constant_slopes {ι : Type*} (s : Finset ι)
    (prime a : ι → ℝ) (c : ℝ) (hc : ∀ i ∈ s, a i = c) : forcingCoincidentJump s prime a = 0 := by
  classical
  unfold forcingCoincidentJump forcingWeightedSlopeJump
  apply Finset.sum_eq_zero
  intro S hS
  by_cases hs : S.Nonempty
  · let active := finiteAffineActive S hs a (fun _ => 0) 0
    have hactive : active.Nonempty := finiteAffineActive_nonempty S hs a (fun _ => 0) 0
    have hc' (i : ι) (hi : i ∈ active) : a i = c := hc i
      (Finset.mem_powerset.mp hS (Finset.mem_filter.mp hi).1)
    have hmin : active.inf' hactive a = c := by
      rw [Finset.inf'_congr hactive rfl hc', Finset.inf'_const]
    have hmax : active.sup' hactive a = c := by
      rw [Finset.sup'_congr hactive rfl hc', Finset.sup'_const]
    have hjump : affineSubsetSlopeJump S a (fun _ => 0) 0 = c - c := by
      rw [affineSubsetSlopeJump, dite_eq_left hs]
      change active.inf' hactive a - active.sup' hactive a = c - c
      rw [hmin, hmax]
    rw [hjump, sub_self, mul_zero]
  · simp [affineSubsetSlopeJump, hs]

theorem forcingCoincidentJump_singleton {ι : Type*} (i : ι) (prime a : ι → ℝ) :
    forcingCoincidentJump {i} prime a = 0 :=
  forcingCoincidentJump_eq_zero_of_constant_slopes {i} prime a (a i) (by simp)

def forcingTieAnchor {ι : Type*} [LinearOrder ι] (s : Finset ι) (phase : ι → ℝ) (i : ι) : Prop :=
  ∀ j ∈ s, phase j = phase i → i ≤ j

noncomputable def forcingAnchorJump {ι : Type*} [LinearOrder ι] (s : Finset ι)
    (prime a phase : ι → ℝ) (i : ι) : ℝ := by
  classical
  exact if forcingTieAnchor s phase i then
    forcingCoincidentJump (forcingTieBlock s phase (phase i)) prime a *
      ∏ j ∈ forcingAboveBlock s phase (phase i), prime j else 0

theorem forcingAnchorJump_eq_of_anchor_signs {ι : Type*} [LinearOrder ι] (s : Finset ι)
    (prime a phase other : ι → ℝ) (i : ι)
    (hEq : ∀ j ∈ s, phase j = phase i ↔ other j = other i)
    (hGt : ∀ j ∈ s, phase i < phase j ↔ other i < other j) :
    forcingAnchorJump s prime a phase i = forcingAnchorJump s prime a other i := by
  classical
  have hB : forcingTieBlock s phase (phase i) = forcingTieBlock s other (other i) := by
    ext j
    by_cases hj : j ∈ s
    · simpa [mem_forcingTieBlock, hj] using hEq j hj
    · simp [mem_forcingTieBlock, hj]
  have hH : forcingAboveBlock s phase (phase i) = forcingAboveBlock s other (other i) := by
    ext j
    by_cases hj : j ∈ s
    · simpa [mem_forcingAboveBlock, hj] using hGt j hj
    · simp [mem_forcingAboveBlock, hj]
  have ha : forcingTieAnchor s phase i ↔ forcingTieAnchor s other i := by
    constructor <;> intro h j hj he
    · exact h j hj ((hEq j hj).mpr he)
    · exact h j hj ((hEq j hj).mp he)
  simp only [forcingAnchorJump, propext ha, hB, hH]

theorem forcingAnchorJump_eq_zero_of_no_other_ties {ι : Type*} [LinearOrder ι]
    (s : Finset ι) (prime a phase : ι → ℝ) {i : ι} (hi : i ∈ s)
    (h : ∀ j ∈ s, phase j = phase i → j = i) : forcingAnchorJump s prime a phase i = 0 := by
  classical
  have hb : forcingTieBlock s phase (phase i) = {i} := by
    ext j
    constructor
    · intro hj
      obtain ⟨hj, he⟩ := (mem_forcingTieBlock s phase (phase i) j).mp hj
      exact Finset.mem_singleton.mpr (h j hj he)
    · intro hj
      rw [Finset.mem_singleton.mp hj]
      exact (mem_forcingTieBlock s phase (phase i) i).mpr ⟨hi, rfl⟩
  simp [forcingAnchorJump, hb, forcingCoincidentJump_singleton]

theorem forcingAnchorJump_eq_coordinate_factor {ι : Type*} [LinearOrder ι] (s : Finset ι)
    (prime a phase coordinate speed : ι → ℝ) (i : ι) (hi : i ∈ s)
    (hSpeed : ∀ j ∈ s, 0 < speed j)
    (hPhase : ∀ j ∈ s, phase j - phase i = coordinate j / speed j) :
    forcingAnchorJump s prime a phase i =
      if ∀ j ∈ s, coordinate j = 0 → i ≤ j then
        forcingCoincidentJump (forcingTieBlock s coordinate 0) prime a *
          ∏ j ∈ forcingAboveBlock s coordinate 0, prime j else 0 := by
  classical
  have hci : coordinate i = 0 := by
    have h := (hPhase i hi).symm
    rw [sub_self, div_eq_zero_iff] at h
    exact h.resolve_right (hSpeed i hi).ne'
  have hEq (j : ι) (hj : j ∈ s) : phase j = phase i ↔ coordinate j = coordinate i := by
    rw [hci, ← sub_eq_zero, hPhase j hj, div_eq_zero_iff]
    simp [(hSpeed j hj).ne']
  have hGt (j : ι) (hj : j ∈ s) : phase i < phase j ↔ coordinate i < coordinate j := by
    rw [hci, ← sub_pos, hPhase j hj, div_pos_iff_of_pos_right (hSpeed j hj)]
  rw [forcingAnchorJump_eq_of_anchor_signs s prime a phase coordinate i hEq hGt]
  simp only [forcingAnchorJump, forcingTieAnchor, hci]

theorem forcingWeightedSlopeJump_eq_sum_anchors {ι : Type*} [LinearOrder ι] (s : Finset ι)
    (prime a b : ι → ℝ) (x : ℝ) :
    forcingWeightedSlopeJump s prime a b x =
      ∑ i ∈ s, forcingAnchorJump s prime a (fun j => a j * x + b j) i := by
  classical
  let v := fun i => a i * x + b i
  let anchors := s.filter (forcingTieAnchor s v)
  have hsubset : anchors ⊆ s := Finset.filter_subset (forcingTieAnchor s v) s
  have himage : anchors.image v = s.image v := by
    ext q
    constructor
    · intro hq
      exact Finset.image_subset_image (f := v) hsubset hq
    · intro hq
      obtain ⟨i, hi, hq⟩ := Finset.mem_image.mp hq
      let B := forcingTieBlock s v q
      have hB : B.Nonempty := ⟨i, (mem_forcingTieBlock s v q i).mpr ⟨hi, hq⟩⟩
      have hk := Finset.min'_mem B hB
      obtain ⟨hks, hkv⟩ := (mem_forcingTieBlock s v q _).mp hk
      refine Finset.mem_image.mpr ⟨B.min' hB, Finset.mem_filter.mpr ⟨hks, ?_⟩, hkv⟩
      intro j hj hval
      exact Finset.min'_le B j ((mem_forcingTieBlock s v q j).mpr ⟨hj, hval.trans hkv⟩)
  have hinj : Set.InjOn v (↑anchors : Set ι) := by
    intro i hi j hj he
    obtain ⟨his, hia⟩ := Finset.mem_filter.mp hi
    obtain ⟨hjs, hja⟩ := Finset.mem_filter.mp hj
    exact (hia j hjs he.symm).antisymm (hja i his he)
  have h := forcingWeightedSlopeJump_eq_tie_blocks s prime a b x
  change forcingWeightedSlopeJump s prime a b x = ∑ q ∈ s.image v,
    forcingCoincidentJump (forcingTieBlock s v q) prime a * ∏ j ∈ forcingAboveBlock s v q, prime j at h
  rw [← himage, Finset.sum_image hinj] at h
  rw [h]
  exact Finset.sum_filter (s := s) (forcingTieAnchor s v) _

section Wall

variable {ι E : Type*} [LinearOrder ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem forcingAnchorJump_eq_on_wall_anchor_signs (s : Finset ι) (prime a : ι → ℝ)
    (b : ι → E →L[ℝ] ℝ) (g : E →L[ℝ] ℝ) (i : ι) (x y : E)
    (hzero : ∀ j ∈ s, wallComparisonMap a b g i j x = 0 ↔ wallComparisonMap a b g i j y = 0)
    (hpos : ∀ j ∈ s, 0 < wallComparisonMap a b g i j x ↔ 0 < wallComparisonMap a b g i j y) :
    forcingAnchorJump s prime a (fun j => a j * g x + b j x) i =
      forcingAnchorJump s prime a (fun j => a j * g y + b j y) i := by
  have hd (z : E) (j : ι) : wallComparisonMap a b g i j z =
      (a j * g z + b j z) - (a i * g z + b i z) := by
    simp only [wallComparisonMap, add_apply, smul_apply, sub_apply, smul_eq_mul]
    ring
  apply forcingAnchorJump_eq_of_anchor_signs
  · intro j hj
    simpa only [hd, sub_eq_zero] using hzero j hj
  · intro j hj
    simpa only [hd, sub_pos] using hpos j hj

end Wall

end Erdos269Proof

end

/- Inlined local module WeightedMinWallFinite. -/
section



/-! The finite wall roster keeps only blocks containing a transverse pair. -/

open Set MeasureTheory
open scoped Distributions BigOperators

namespace Erdos269Proof

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def transverseWallPhaseBlocks (s : Finset ι) (a : ι → ℝ)
    (b : ι → E →L[ℝ] ℝ) (g : E →L[ℝ] ℝ) : Finset (E →L[ℝ] ℝ) := by
  classical
  exact (wallPhaseBlocks s a b g).filter (fun u => ∃ p ∈ wallBlockLabels s a b g u,
    ∃ q ∈ wallBlockLabels s a b g u, a p ≠ a q)

theorem weightedWallBlockDensity_zero_of_not_transverse
    (s : Finset ι) (prime a : ι → ℝ) (b : ι → E →L[ℝ] ℝ) (g u : E →L[ℝ] ℝ)
    (hu : u ∈ wallPhaseBlocks s a b g) (hnt : u ∉ transverseWallPhaseBlocks s a b g) (y : E) :
    weightedWallBlockDensity s prime a b g u y = 0 := by
  classical
  obtain ⟨p, hp⟩ := wallBlockLabels_nonempty s a b g hu
  have hconst (q : ι) (hq : q ∈ wallBlockLabels s a b g u) : a q = a p := by
    by_contra hne
    exact hnt (Finset.mem_filter.mpr ⟨hu, q, hq, p, hp, hne⟩)
  rw [weightedWallBlockDensity, forcingCoincidentJump_eq_zero_of_constant_slopes _ prime a (a p) hconst,
    zero_mul]

theorem transverseWallPhaseBlock_pair
    (s : Finset ι) (a : ι → ℝ) (b : ι → E →L[ℝ] ℝ) {g u : E →L[ℝ] ℝ}
    (hu : u ∈ transverseWallPhaseBlocks s a b g) :
    ∃ p ∈ s, ∃ q ∈ s, wallPhaseMap a b g p = u ∧ wallPhaseMap a b g q = u ∧
      a p ≠ a q ∧ g = (a p - a q)⁻¹ • (b q - b p) := by
  classical
  obtain ⟨_, p, hp, q, hq, hne⟩ := Finset.mem_filter.mp hu
  obtain ⟨hpS, hpu⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqS, hqu⟩ := Finset.mem_filter.mp hq
  refine ⟨p, hpS, q, hqS, hpu, hqu, hne, ?_⟩
  ext y
  have hpv := congrArg (fun v : E →L[ℝ] ℝ => v y) (hpu.trans hqu.symm)
  change wallPhaseMap a b g p y = wallPhaseMap a b g q y at hpv
  rw [wallPhaseMap_apply, wallPhaseMap_apply] at hpv
  simp only [smul_apply, sub_apply, smul_eq_mul, ← div_eq_inv_mul]
  rw [eq_div_iff (sub_ne_zero.mpr hne)]
  linear_combination hpv

section Integration

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem weightedWallBlockDensity_measurable
    (s : Finset ι) (prime a : ι → ℝ) (b : ι → E →L[ℝ] ℝ) (g u : E →L[ℝ] ℝ) :
    Measurable (weightedWallBlockDensity s prime a b g u) := by
  classical
  unfold weightedWallBlockDensity
  apply Measurable.const_mul
  have he (y : E) :
      (∏ j ∈ forcingAboveBlock s (fun i => a i * g y + b i y) (u y), prime j) =
        ∏ j ∈ s, if u y < wallPhaseMap a b g j y then prime j else 1 := by
    simp only [forcingAboveBlock, Finset.prod_filter, wallPhaseMap_apply]
  simp_rw [he]
  apply Finset.measurable_fun_prod
  intro i _
  exact measurable_const.ite (measurableSet_lt u.continuous.measurable
    (wallPhaseMap a b g i).continuous.measurable) measurable_const

theorem weightedWallBlockDensity_norm_bound
    (s : Finset ι) (prime a : ι → ℝ) (b : ι → E →L[ℝ] ℝ) (g u : E →L[ℝ] ℝ) (y : E) :
    ‖weightedWallBlockDensity s prime a b g u y‖ ≤
      ‖forcingCoincidentJump (wallBlockLabels s a b g u) prime a‖ *
        ∏ i ∈ s, max 1 ‖prime i‖ := by
  classical
  simp only [weightedWallBlockDensity, norm_mul, norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simp only [forcingAboveBlock, Finset.prod_filter]
  apply Finset.prod_le_prod₀
  · intro i _
    split_ifs <;> positivity
  · intro i _
    split_ifs
    · exact le_max_right _ _
    · exact le_max_left _ _

theorem weightedWall_graph_test_integrable (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (g : E →L[ℝ] ℝ) (φ : 𝓓((⊤ : TopologicalSpace.Opens (E × ℝ)), ℝ)) :
    Integrable (fun y => φ (y, g y)) μ := by
  apply (φ.contDiff.continuous.comp (continuous_id.prodMk g.continuous)).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (φ.hasCompactSupport.image continuous_fst)
  intro y hy
  exact ⟨(y, g y), subset_tsupport _ hy, rfl⟩

theorem weightedWallBlock_test_integrable
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] (s : Finset ι)
    (prime a : ι → ℝ) (b : ι → E →L[ℝ] ℝ) (g u : E →L[ℝ] ℝ)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens (E × ℝ)), ℝ)) :
    Integrable (fun y => weightedWallBlockDensity s prime a b g u y * φ (y, g y)) μ :=
  (weightedWall_graph_test_integrable μ g φ).bdd_mul
    (weightedWallBlockDensity_measurable s prime a b g u).aestronglyMeasurable
    (Filter.Eventually.of_forall (weightedWallBlockDensity_norm_bound s prime a b g u))

theorem vertical_distribution_weightedMinimum_transverse_block_sum
    (s : Finset ι) (μ : Measure E) [Measure.IsAddHaarMeasure μ] (prime a : ι → ℝ)
    (b : ι → E →L[ℝ] ℝ)
    (hf : LocallyIntegrableOn (verticalWeightedMinimum s prime a (fun y i => b i y))
      (⊤ : TopologicalSpace.Opens (E × ℝ)) (μ.prod volume))
    (φ : 𝓓((⊤ : TopologicalSpace.Opens (E × ℝ)), ℝ)) :
    distributionDirections [((0 : E), (1 : ℝ)), (0, 1)]
      (Distribution.ofFun ⊤ (verticalWeightedMinimum s prime a (fun y i => b i y)) (μ.prod volume) ⊤) φ =
      ∑ g ∈ affineCrossingMaps s a b, ∑ u ∈ transverseWallPhaseBlocks s a b g,
        ∫ y, weightedWallBlockDensity s prime a b g u y * φ (y, g y) ∂μ := by
  classical
  rw [vertical_distribution_weightedMinimum_wall_block_densities s μ prime a b hf φ,
    integral_finsetSum _ (fun g _ => integrable_finsetSum _ (fun u _ =>
      weightedWallBlock_test_integrable μ s prime a b g u φ))]
  apply Finset.sum_congr rfl
  intro g _
  rw [integral_finsetSum _ (fun u _ => weightedWallBlock_test_integrable μ s prime a b g u φ)]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro u hu hnot
  simp only [weightedWallBlockDensity_zero_of_not_transverse s prime a b g u hu hnot, zero_mul, integral_zero]

end Integration

end Erdos269Proof

end

/- Inlined local module WeightedMinAnchorCones. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The jump of one tied block is constant on its rational coordinate sign cone. -/

open Set MeasureTheory MeasureTheory.Measure
open scoped BigOperators

namespace Erdos269Proof

noncomputable def forcingAnchorCellConstant {ι : Type*} [LinearOrder ι]
    (s active : Finset ι) (prime a sign : ι → ℝ) (i : ι) : ℝ := by
  classical
  exact if ∀ j ∈ s \ active, i ≤ j then
    forcingCoincidentJump (s \ active) prime a *
      ∏ j ∈ s.filter (fun j => j ∈ active ∧ 0 < sign j), prime j else 0

theorem forcingAnchorJump_eq_coordinate_cell {ι : Type*} [LinearOrder ι]
    (s active : Finset ι) (prime a phase coordinate speed sign : ι → ℝ) (i : ι) (hi : i ∈ s)
    (hSpeed : ∀ j ∈ s, 0 < speed j)
    (hPhase : ∀ j ∈ s, phase j - phase i = coordinate j / speed j)
    (hZero : ∀ j ∈ s, j ∉ active → coordinate j = 0)
    (hSign : ∀ j ∈ s, j ∈ active → 0 < sign j * coordinate j) :
    forcingAnchorJump s prime a phase i = forcingAnchorCellConstant s active prime a sign i := by
  classical
  have hEq (j : ι) (hj : j ∈ s) : coordinate j = 0 ↔ j ∉ active := by
    constructor
    · intro hzero hJ
      simpa [hzero] using hSign j hj hJ
    · exact hZero j hj
  have hPos (j : ι) (hj : j ∈ s) : 0 < coordinate j ↔ j ∈ active ∧ 0 < sign j := by
    constructor
    · intro hcoord
      have hJ : j ∈ active := by
        by_contra hn
        exact hcoord.ne' (hZero j hj hn)
      refine ⟨hJ, ?_⟩
      exact pos_of_mul_pos_left (hSign j hj hJ) hcoord.le
    · rintro ⟨hJ, hs⟩
      exact pos_of_mul_pos_right (hSign j hj hJ) hs.le
  have hTie : forcingTieBlock s coordinate 0 = s \ active := by
    ext j
    by_cases hj : j ∈ s
    · simp [mem_forcingTieBlock, hj, hEq j hj]
    · simp [mem_forcingTieBlock, hj]
  have hAbove : forcingAboveBlock s coordinate 0 = s.filter (fun j => j ∈ active ∧ 0 < sign j) := by
    ext j
    by_cases hj : j ∈ s
    · simp [mem_forcingAboveBlock, hj, hPos j hj]
    · simp [mem_forcingAboveBlock, hj]
  have hanchor : (∀ j ∈ s, coordinate j = 0 → i ≤ j) ↔ ∀ j ∈ s \ active, i ≤ j := by
    constructor
    · intro h j hj
      obtain ⟨hjs, hja⟩ := Finset.mem_sdiff.mp hj
      exact h j hjs ((hEq j hjs).mpr hja)
    · intro h j hj he
      exact h j (Finset.mem_sdiff.mpr ⟨hj, (hEq j hj).mp he⟩)
  rw [forcingAnchorJump_eq_coordinate_factor s prime a phase coordinate speed i hi hSpeed hPhase,
    hTie, hAbove]
  simp only [forcingAnchorCellConstant, propext hanchor]

theorem forcingAnchorJump_ae_eq_coordinate_cell_constant {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (s active : Finset (Fin r))
    (prime a speed sign : Fin r → ℝ) (phase : W → Fin r → ℝ) (i : Fin r) (hi : i ∈ s)
    (hSpeed : ∀ j ∈ s, 0 < speed j)
    (hPhase : ∀ x : W, ∀ j ∈ s, phase x j - phase x i = (x : EuclideanSpace ℝ (Fin r)) j / speed j)
    (hSignNe : ∀ j, sign j ≠ 0)
    (hZero : ∀ j ∉ active, ∀ x : W, (x : EuclideanSpace ℝ (Fin r)) j = 0)
    (hNonzero : ∀ j ∈ active, ∃ x : W, (x : EuclideanSpace ℝ (Fin r)) j ≠ 0)
    (μ : Measure W) [IsAddHaarMeasure μ] :
    (fun x : W => forcingAnchorJump s prime a (phase x) i) =ᵐ[μ.restrict (coordinateSignSet W sign)]
      fun _ => forcingAnchorCellConstant s active prime a sign i := by
  classical
  let strictCell := {x : W | ∀ j ∈ active, 0 < sign j * (x : EuclideanSpace ℝ (Fin r)) j}
  have hm : MeasurableSet strictCell := by
    have heq : strictCell = ⋂ j : active, {x : W | 0 < sign j * (x : EuclideanSpace ℝ (Fin r)) j} := by
      ext x
      simp [strictCell]
    rw [heq]
    apply MeasurableSet.iInter
    intro j
    apply measurableSet_lt measurable_const
    exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin r => ℝ) j).continuous.comp continuous_subtype_val).measurable.const_mul _
  have hrestrict : μ.restrict (coordinateSignSet W sign) = μ.restrict strictCell :=
    Measure.restrict_congr_set (coordinateSignSet_ae_eq_strict W sign hSignNe active hZero hNonzero μ)
  rw [hrestrict]
  filter_upwards [ae_restrict_mem hm] with x hx
  exact forcingAnchorJump_eq_coordinate_cell s active prime a (phase x)
    (fun j => (x : EuclideanSpace ℝ (Fin r)) j) speed sign i hi hSpeed (hPhase x)
    (fun j _ hj => hZero j hj x) (fun j _ hj => hx j hj)

end Erdos269Proof

end

/- Inlined local module WeightedMinWallSignPartition. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! A finite partition by signs of the active intrinsic coordinate forms. -/

open Filter Set MeasureTheory MeasureTheory.Measure
open scoped BigOperators

namespace Erdos269Proof

noncomputable def wallCoordinateActive {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) : Finset (Fin r) := by
  classical
  exact Finset.univ.filter (fun j => ∃ x : W, (x : EuclideanSpace ℝ (Fin r)) j ≠ 0)

theorem wallCoordinateActive_nonzero {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) {j : Fin r} (hj : j ∈ wallCoordinateActive W) :
    ∃ x : W, (x : EuclideanSpace ℝ (Fin r)) j ≠ 0 := by
  classical
  simpa [wallCoordinateActive] using hj

theorem wallCoordinateActive_zero {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) {j : Fin r} (hj : j ∉ wallCoordinateActive W) (x : W) :
    (x : EuclideanSpace ℝ (Fin r)) j = 0 := by
  classical
  by_contra h
  exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, h⟩)

def wallCoordinateSign {r : ℕ} {active : Finset (Fin r)} (sign : active → Bool) (j : Fin r) : ℝ :=
  if h : j ∈ active then if sign ⟨j, h⟩ then 1 else -1 else 1

theorem wallCoordinateSign_ne_zero {r : ℕ} {active : Finset (Fin r)} (sign : active → Bool) (j : Fin r) :
    wallCoordinateSign sign j ≠ 0 := by
  unfold wallCoordinateSign
  split_ifs <;> norm_num

def wallCoordinateStrictCell {r : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    {active : Finset (Fin r)} (sign : active → Bool) : Set W :=
  {x | ∀ j ∈ active, 0 < wallCoordinateSign sign j * (x : EuclideanSpace ℝ (Fin r)) j}

theorem wallCoordinateStrictCell_measurableSet {r : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    {active : Finset (Fin r)} (sign : active → Bool) : MeasurableSet (wallCoordinateStrictCell W sign) := by
  have h : wallCoordinateStrictCell W sign = ⋂ j : active,
      {x : W | 0 < wallCoordinateSign sign j * (x : EuclideanSpace ℝ (Fin r)) j} := by
    ext x
    simp [wallCoordinateStrictCell]
  rw [h]
  apply MeasurableSet.iInter
  intro j
  apply measurableSet_lt measurable_const
  exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin r => ℝ) j).continuous.comp continuous_subtype_val).measurable.const_mul _

theorem wallCoordinateStrictCell_pairwiseDisjoint {r : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (active : Finset (Fin r)) : Pairwise (fun sign other : active → Bool =>
      Disjoint (wallCoordinateStrictCell W sign) (wallCoordinateStrictCell W other)) := by
  classical
  intro sign other hne
  apply Set.disjoint_left.mpr
  intro x hx hy
  apply hne
  funext j
  have h₁ := hx j j.property
  have h₂ := hy j j.property
  simp only [wallCoordinateSign, dite_eq_left j.property, Subtype.coe_eta] at h₁ h₂
  cases hs : sign j <;> cases ht : other j <;> simp [hs, ht] at h₁ h₂ ⊢ <;> linarith

theorem ae_mem_wallCoordinateStrictCell_union {r : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (active : Finset (Fin r)) (hNonzero : ∀ j ∈ active, ∃ x : W, (x : EuclideanSpace ℝ (Fin r)) j ≠ 0)
    (μ : Measure W) [IsAddHaarMeasure μ] :
    ∀ᵐ x ∂μ, x ∈ ⋃ sign : active → Bool, wallCoordinateStrictCell W sign := by
  classical
  have h (j : Fin r) (hj : j ∈ active) : ∀ᵐ x : W ∂μ, (x : EuclideanSpace ℝ (Fin r)) j ≠ 0 := by
    let coord := (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin r => ℝ) j).comp W.subtype
    obtain ⟨y, hy⟩ := hNonzero j hj
    have hProper : coord.ker ≠ ⊤ := by
      intro he
      exact hy (LinearMap.mem_ker.mp (he ▸ (Submodule.mem_top : y ∈ ⊤)))
    rw [ae_iff]
    change μ {x | ¬coord x ≠ 0} = 0
    have heq : {x | ¬coord x ≠ 0} = (coord.ker : Set W) := by
      ext x
      simp [LinearMap.mem_ker]
    rw [heq]
    exact Measure.addHaar_submodule μ coord.ker hProper
  filter_upwards [(Filter.eventually_all_finset active).mpr h] with x hx
  let sign (j : active) := decide (0 < (x : EuclideanSpace ℝ (Fin r)) (j : Fin r))
  apply Set.mem_iUnion.mpr
  refine ⟨sign, fun j hj => ?_⟩
  by_cases hp : 0 < (x : EuclideanSpace ℝ (Fin r)) j
  · simp [wallCoordinateSign, sign, hj, hp]
  · have hn := lt_of_le_of_ne (le_of_not_gt hp) (hx j hj)
    simpa [wallCoordinateSign, sign, hj, hp] using hn

theorem integral_wallCoordinateSigns {r : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (active : Finset (Fin r))
    (hZero : ∀ j ∉ active, ∀ x : W, (x : EuclideanSpace ℝ (Fin r)) j = 0)
    (hNonzero : ∀ j ∈ active, ∃ x : W, (x : EuclideanSpace ℝ (Fin r)) j ≠ 0)
    (μ : Measure W) [IsAddHaarMeasure μ] (f : W → ℝ) (hf : Integrable f μ) :
    (∫ x, f x ∂μ) =
      ∑ sign : active → Bool, ∫ x in coordinateSignSet W (wallCoordinateSign sign), f x ∂μ := by
  classical
  have hrestr := Measure.restrict_eq_self_of_ae_mem (ae_mem_wallCoordinateStrictCell_union W active hNonzero μ)
  calc
    _ = ∫ x in ⋃ sign : active → Bool, wallCoordinateStrictCell W sign, f x ∂μ := by rw [hrestr]
    _ = ∑ sign : active → Bool, ∫ x in wallCoordinateStrictCell W sign, f x ∂μ :=
      integral_iUnion_fintype (wallCoordinateStrictCell_measurableSet W)
        (wallCoordinateStrictCell_pairwiseDisjoint W active) (fun _ => hf.integrableOn)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro sign _
      have hAE := coordinateSignSet_ae_eq_strict W (wallCoordinateSign sign)
        (wallCoordinateSign_ne_zero sign) active hZero hNonzero μ
      change coordinateSignSet W (wallCoordinateSign sign) =ᵐ[μ] wallCoordinateStrictCell W sign at hAE
      rw [Measure.restrict_congr_set hAE]

theorem wallCoordinate_prime_prod_ae_const {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (s active : Finset (Fin r))
    (hZero : ∀ j ∉ active, ∀ x : W, (x : EuclideanSpace ℝ (Fin r)) j = 0)
    (hNonzero : ∀ j ∈ active, ∃ x : W, (x : EuclideanSpace ℝ (Fin r)) j ≠ 0)
    (μ : Measure W) [IsAddHaarMeasure μ] (prime : Fin r → ℝ) (sign : active → Bool) :
    (fun x : W => ∏ j ∈ forcingAboveBlock s (fun i => (x : EuclideanSpace ℝ (Fin r)) i) 0, prime j)
      =ᵐ[μ.restrict (coordinateSignSet W (wallCoordinateSign sign))]
      fun _ => ∏ j ∈ s.filter (fun j => j ∈ active ∧ 0 < wallCoordinateSign sign j), prime j := by
  classical
  rw [Measure.restrict_congr_set (coordinateSignSet_ae_eq_strict W (wallCoordinateSign sign)
    (wallCoordinateSign_ne_zero sign) active hZero hNonzero μ)]
  filter_upwards [ae_restrict_mem (wallCoordinateStrictCell_measurableSet W sign)] with x hx
  congr 1
  ext j
  simp only [mem_forcingAboveBlock, Finset.mem_filter]
  apply and_congr_right
  intro _
  constructor
  · intro hp
    have hj : j ∈ active := by
      by_contra hj
      exact hp.ne' (hZero j hj x)
    exact ⟨hj, pos_of_mul_pos_left (hx j hj) hp.le⟩
  · rintro ⟨hj, hs⟩
    exact pos_of_mul_pos_right (hx j hj) hs.le

end Erdos269Proof

end

/- Inlined local module WeightedMinClockBlockCones. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Pairing transverse wall blocks with the simplicial measures of rational sign cells. -/

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators Distributions

namespace Erdos269Proof

/-- Finite generators with a positive pulling section on one closed sign cell. -/
structure WallCellConeData {r : ℕ} (R : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (sign : Fin r → ℝ) where
  n : ℕ
  ray : Fin n → R
  section_pos : ∀ i, 0 < (coordinatePullingSection sign).comp R.subtype (ray i)
  hull_eq : coordinateSignSet R sign = (PointedCone.hull ℝ (Set.range ray) : Set R)

section ClockBlock

variable {r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u : EuclideanSpace ℝ (Fin r))
  (ref : Fin r) (split : clockReferenceSection W ref ≃L[ℝ] E × ℝ)
  (p q : Fin r) (hu : u ∈ W) (hs : ∀ i, 0 < u i)
  (htrans : clockGraphSlope W u ref split p ≠ clockGraphSlope W u ref split q)








theorem clockWallBlock_above_iff (s : Finset (Fin r)) (level : E →L[ℝ] ℝ)
    (hLevel : wallPhaseMap (Erdos269Proof.clockGraphSlope W u ref split) (Erdos269Proof.clockGraphOffset W u ref split) (Erdos269Proof.clockWallGraph W u ref split p q) p = level) (x : (Erdos269Proof.coordinateZeroSubspace W {p, q})) :
    forcingAboveBlock s (fun i => (Erdos269Proof.clockGraphSlope W u ref split) i * (Erdos269Proof.clockWallGraph W u ref split p q) ((Erdos269Proof.clockWallGraphBaseEquiv W u ref split p q hu hs htrans) x) + (Erdos269Proof.clockGraphOffset W u ref split) i ((Erdos269Proof.clockWallGraphBaseEquiv W u ref split p q hu hs htrans) x)) (level ((Erdos269Proof.clockWallGraphBaseEquiv W u ref split p q hu hs htrans) x)) =
      forcingAboveBlock s (fun i => (x : EuclideanSpace ℝ (Fin r)) i) 0 := by
  ext i
  simp only [mem_forcingAboveBlock]
  apply and_congr_right
  intro _
  have hLevelValue : level ((Erdos269Proof.clockWallGraphBaseEquiv W u ref split p q hu hs htrans) x) = clockWallGraphValue W u ref split p q ((Erdos269Proof.clockWallGraphBaseEquiv W u ref split p q hu hs htrans) x) p := by
    rw [← hLevel, wallPhaseMap_apply]
    rfl
  have hdiff := clockWallGraph_value_sub_anchor W u ref split p q hu hs htrans ((Erdos269Proof.clockWallGraphBaseEquiv W u ref split p q hu hs htrans) x) i
  dsimp only at hdiff
  rw [ContinuousLinearEquiv.symm_apply_apply] at hdiff
  rw [hLevelValue]
  change clockWallGraphValue W u ref split p q ((Erdos269Proof.clockWallGraphBaseEquiv W u ref split p q hu hs htrans) x) p <
      clockWallGraphValue W u ref split p q ((Erdos269Proof.clockWallGraphBaseEquiv W u ref split p q hu hs htrans) x) i ↔ 0 < (x : EuclideanSpace ℝ (Fin r)) i
  rw [← sub_pos, hdiff, div_pos_iff_of_pos_right (hs i)]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [IsAddHaarMeasure μ]



/-- Exact block pairing with the finite pulling weights of every coordinate sign cell. -/
theorem clockWallBlock_test_eq_sum_cones {d : ℕ} (s : Finset (Fin r)) (prime : Fin r → ℝ)
    (level : E →L[ℝ] ℝ) (hLevel : wallPhaseMap (Erdos269Proof.clockGraphSlope W u ref split) (Erdos269Proof.clockGraphOffset W u ref split) (Erdos269Proof.clockWallGraph W u ref split p q) p = level)
    (basis : Module.Basis (Fin d) ℝ (Erdos269Proof.coordinateZeroSubspace W {p, q}))
    (cell : (sign : wallCoordinateActive (Erdos269Proof.coordinateZeroSubspace W {p, q}) → Bool) → WallCellConeData (Erdos269Proof.coordinateZeroSubspace W {p, q}) (wallCoordinateSign sign))
    (φ : 𝓓((⊤ : TopologicalSpace.Opens (E × ℝ)), ℝ)) :
    (∫ y, weightedWallBlockDensity s prime (Erdos269Proof.clockGraphSlope W u ref split) (Erdos269Proof.clockGraphOffset W u ref split) (Erdos269Proof.clockWallGraph W u ref split p q) level y * φ (y, (Erdos269Proof.clockWallGraph W u ref split p q) y) ∂μ) =
      ∑ sign : wallCoordinateActive (Erdos269Proof.coordinateZeroSubspace W {p, q}) → Bool,
        ∑ S : pullingTopFaces (cell sign).ray d,
          (forcingCoincidentJump (wallBlockLabels s (Erdos269Proof.clockGraphSlope W u ref split) (Erdos269Proof.clockGraphOffset W u ref split) (Erdos269Proof.clockWallGraph W u ref split p q) level) prime (Erdos269Proof.clockGraphSlope W u ref split) *
            (∏ i ∈ s.filter (fun i => i ∈ wallCoordinateActive (Erdos269Proof.coordinateZeroSubspace W {p, q}) ∧ 0 < wallCoordinateSign sign i), prime i) *
            pullingTopFaceWeight (cell sign).ray basis (Erdos269Proof.clockWallGraphHaar W u ref split p q hu hs htrans μ) S) *
          simplicialConeDistribution 0 ((Erdos269Proof.clockWallGraphLift W u ref split p q hu hs) ∘ pullingFaceRayList (cell sign).ray S.val) φ := by
  classical
  let : IsAddHaarMeasure (Erdos269Proof.clockWallGraphHaar W u ref split p q hu hs htrans μ) := clockWallGraphHaar_isAddHaarMeasure W u ref split p q hu hs htrans μ
  let f (y : E) := weightedWallBlockDensity s prime (Erdos269Proof.clockGraphSlope W u ref split) (Erdos269Proof.clockGraphOffset W u ref split) (Erdos269Proof.clockWallGraph W u ref split p q) level y * φ (y, (Erdos269Proof.clockWallGraph W u ref split p q) y)
  have hmap : Measure.map (Erdos269Proof.clockWallGraphBaseEquiv W u ref split p q hu hs htrans) (Erdos269Proof.clockWallGraphHaar W u ref split p q hu hs htrans μ) = μ := wallGraphPullback_map_base (Erdos269Proof.clockWallGraphBaseEquiv W u ref split p q hu hs htrans) μ
  have he : MeasurableEmbedding ((Erdos269Proof.clockWallGraphBaseEquiv W u ref split p q hu hs htrans) : (Erdos269Proof.coordinateZeroSubspace W {p, q}) → E) := ((Erdos269Proof.clockWallGraphBaseEquiv W u ref split p q hu hs htrans)).toHomeomorph.measurableEmbedding
  have hIntMap : Integrable f (Measure.map (Erdos269Proof.clockWallGraphBaseEquiv W u ref split p q hu hs htrans) (Erdos269Proof.clockWallGraphHaar W u ref split p q hu hs htrans μ)) := by
    rw [hmap]
    exact weightedWallBlock_test_integrable μ s prime (Erdos269Proof.clockGraphSlope W u ref split) (Erdos269Proof.clockGraphOffset W u ref split) (Erdos269Proof.clockWallGraph W u ref split p q) level φ
  have hInt : Integrable (fun x : (Erdos269Proof.coordinateZeroSubspace W {p, q}) => f ((Erdos269Proof.clockWallGraphBaseEquiv W u ref split p q hu hs htrans) x)) (Erdos269Proof.clockWallGraphHaar W u ref split p q hu hs htrans μ) := he.integrable_map_iff.mp hIntMap
  calc
    _ = ∫ x : (Erdos269Proof.coordinateZeroSubspace W {p, q}), f ((Erdos269Proof.clockWallGraphBaseEquiv W u ref split p q hu hs htrans) x) ∂(Erdos269Proof.clockWallGraphHaar W u ref split p q hu hs htrans μ) := by rw [← he.integral_map f, hmap]
    _ = ∑ sign : wallCoordinateActive (Erdos269Proof.coordinateZeroSubspace W {p, q}) → Bool,
        ∫ x in coordinateSignSet (Erdos269Proof.coordinateZeroSubspace W {p, q}) (wallCoordinateSign sign), f ((Erdos269Proof.clockWallGraphBaseEquiv W u ref split p q hu hs htrans) x) ∂(Erdos269Proof.clockWallGraphHaar W u ref split p q hu hs htrans μ) :=
      integral_wallCoordinateSigns (Erdos269Proof.coordinateZeroSubspace W {p, q}) (wallCoordinateActive (Erdos269Proof.coordinateZeroSubspace W {p, q})) (fun _ => wallCoordinateActive_zero (Erdos269Proof.coordinateZeroSubspace W {p, q}))
        (fun _ => wallCoordinateActive_nonzero (Erdos269Proof.coordinateZeroSubspace W {p, q})) (Erdos269Proof.clockWallGraphHaar W u ref split p q hu hs htrans μ) _ hInt
    _ = _ := by
      apply Finset.sum_congr rfl
      intro sign _
      let jump := forcingCoincidentJump (wallBlockLabels s (Erdos269Proof.clockGraphSlope W u ref split) (Erdos269Proof.clockGraphOffset W u ref split) (Erdos269Proof.clockWallGraph W u ref split p q) level) prime (Erdos269Proof.clockGraphSlope W u ref split)
      let prod := ∏ i ∈ s.filter (fun i => i ∈ wallCoordinateActive (Erdos269Proof.coordinateZeroSubspace W {p, q}) ∧ 0 < wallCoordinateSign sign i), prime i
      have hAE := wallCoordinate_prime_prod_ae_const (Erdos269Proof.coordinateZeroSubspace W {p, q}) s (wallCoordinateActive (Erdos269Proof.coordinateZeroSubspace W {p, q}))
        (fun _ => wallCoordinateActive_zero (Erdos269Proof.coordinateZeroSubspace W {p, q})) (fun _ => wallCoordinateActive_nonzero (Erdos269Proof.coordinateZeroSubspace W {p, q})) (Erdos269Proof.clockWallGraphHaar W u ref split p q hu hs htrans μ) prime sign
      calc
        _ = ∫ x in coordinateSignSet (Erdos269Proof.coordinateZeroSubspace W {p, q}) (wallCoordinateSign sign), (jump * prod) * φ ((Erdos269Proof.clockWallGraphLift W u ref split p q hu hs) x) ∂(Erdos269Proof.clockWallGraphHaar W u ref split p q hu hs htrans μ) := by
          apply integral_congr_ae
          filter_upwards [hAE] with x hProd
          dsimp only [f, weightedWallBlockDensity]
          rw [clockWallBlock_above_iff W u ref split p q hu hs htrans s level hLevel, hProd,
            clockWallGraphLift_eq_graph W u ref split p q hu hs htrans]
        _ = _ := by
          rw [integral_const_mul, (cell sign).hull_eq, pullingHaar_integral_eq_sum_cones (Erdos269Proof.clockWallGraphLift W u ref split p q hu hs)
            (clockWallGraphLift_injective W u ref split p q hu hs) (cell sign).ray _
            (cell sign).section_pos basis (Erdos269Proof.clockWallGraphHaar W u ref split p q hu hs htrans μ) φ, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro S _
          dsimp only [jump, prod]
          simp only [mul_assoc]

end ClockBlock

end Erdos269Proof

end

/- Inlined local module WeightedMinClockRosterData. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Actual weighted clock wall blocks and their integer simplicial ray occurrences. -/

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators Distributions

namespace Erdos269Proof

section ClockRoster

variable {r : ℕ} {E : Type*} [NormedAddCommGroup E] [wallNormed : NormedSpace ℝ E]
variable (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u : EuclideanSpace ℝ (Fin r))
  (ref : Fin r) (split : clockReferenceSection W ref ≃L[ℝ] E × ℝ)
  (s : Finset (Fin r))




noncomputable abbrev WeightedMinClockBlocks :=
  Σ g : affineCrossingMaps s (Erdos269Proof.clockGraphSlope W u ref split) (Erdos269Proof.clockGraphOffset W u ref split), transverseWallPhaseBlocks s (Erdos269Proof.clockGraphSlope W u ref split) (Erdos269Proof.clockGraphOffset W u ref split) g.val

/-- A transverse pair falling in exactly the given graph and phase block. -/
structure WeightedMinClockBlockPair (k : WeightedMinClockBlocks W u ref split s) where
  p : Fin r
  q : Fin r
  p_mem : p ∈ s
  q_mem : q ∈ s
  phase_p : wallPhaseMap (Erdos269Proof.clockGraphSlope W u ref split) (Erdos269Proof.clockGraphOffset W u ref split) k.1.val p = k.2.val
  phase_q : wallPhaseMap (Erdos269Proof.clockGraphSlope W u ref split) (Erdos269Proof.clockGraphOffset W u ref split) k.1.val q = k.2.val
  transverse : (Erdos269Proof.clockGraphSlope W u ref split) p ≠ (Erdos269Proof.clockGraphSlope W u ref split) q
  graph : k.1.val = clockWallGraph W u ref split p q

theorem weightedMinClockBlockPair_nonempty (k : WeightedMinClockBlocks W u ref split s) :
    Nonempty (WeightedMinClockBlockPair W u ref split s k) := by
  obtain ⟨p, hp, q, hq, h₁, h₂, htrans, hg⟩ :=
    transverseWallPhaseBlock_pair s (Erdos269Proof.clockGraphSlope W u ref split) (Erdos269Proof.clockGraphOffset W u ref split) k.2.property
  exact ⟨⟨p, q, hp, hq, h₁, h₂, htrans,
    hg.trans (clockWallGraph_eq_crossing W u ref split p q).symm⟩⟩

/-- Keep a prescribed orientation at one wall block while choosing the other pairs. -/
noncomputable def weightedMinClockBlockPair_select (k : WeightedMinClockBlocks W u ref split s)
    (P : WeightedMinClockBlockPair W u ref split s k)
    (j : WeightedMinClockBlocks W u ref split s) : WeightedMinClockBlockPair W u ref split s j := by
  classical
  exact if h : j = k then h.symm ▸ P else
    Classical.choice (weightedMinClockBlockPair_nonempty W u ref split s j)

theorem weightedMinClockBlockPair_select_self (k : WeightedMinClockBlocks W u ref split s)
    (P : WeightedMinClockBlockPair W u ref split s k) :
    weightedMinClockBlockPair_select W u ref split s k P k = P := by
  simp [weightedMinClockBlockPair_select]

/-- The integer generators are chosen on one sign cell of the exact rational two-row slice. -/
structure WeightedMinClockCell {R : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    (sign : Fin r → ℝ) (H : ℝ) extends WallCellConeData R sign where
  generator_count : n ≤ 2 * 2 ^ r
  z : Fin n → Fin r → ℤ
  ray_cast : ∀ i, (ray i : EuclideanSpace ℝ (Fin r)) = integerEuclideanCast r (z i)
  height : ∀ i j, |(z i j : ℝ)| ≤ H
  ray_norm : ∀ i, 1 ≤ ‖ray i‖ ∧ ‖ray i‖ ≤ Real.sqrt r * H

noncomputable abbrev WeightedMinClockWallSlice {k : WeightedMinClockBlocks W u ref split s}
    (P : WeightedMinClockBlockPair W u ref split s k) :=
  coordinateZeroSubspace W (insert P.p (singleton P.q))

structure WeightedMinClockRosterData (H : ℝ) where
  pair : ∀ k, WeightedMinClockBlockPair W u ref split s k
  cell : ∀ (k : WeightedMinClockBlocks W u ref split s)
      (sign : wallCoordinateActive (WeightedMinClockWallSlice W u ref split s (pair k)) → Bool),
    WeightedMinClockCell (R := WeightedMinClockWallSlice W u ref split s (pair k))
      (wallCoordinateSign sign) H

theorem bounded_weightedMinClockRosterData_with_pairs (m r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ (A : Matrix (Fin m) (Fin r) ℤ) (B : ℝ),
      1 ≤ B → (∀ i j, |(A i j : ℝ)| ≤ B) →
      ∀ (u : EuclideanSpace ℝ (Fin r)) (ref : Fin r)
        (split : clockReferenceSection (meshModeKernel A) ref ≃L[ℝ] E × ℝ)
        (s : Finset (Fin r)) (P : ∀ block : WeightedMinClockBlocks (meshModeKernel A) u ref split s,
          WeightedMinClockBlockPair (meshModeKernel A) u ref split s block),
        ∃ D : WeightedMinClockRosterData (meshModeKernel A) u ref split s (C * (B + 1) ^ k),
          D.pair = P := by
  classical
  obtain ⟨C, hC, k, hbounded⟩ := bounded_coordinateSignSet_hull m r
  refine ⟨C, hC, k, fun A B hB hA u ref split s P => ?_⟩
  let R (block : WeightedMinClockBlocks (meshModeKernel A) u ref split s) :=
    WeightedMinClockWallSlice (meshModeKernel A) u ref split s (P block)
  have hCell (block : WeightedMinClockBlocks (meshModeKernel A) u ref split s)
      (sign : wallCoordinateActive (R block) → Bool) :
      Nonempty (WeightedMinClockCell (R := R block) (wallCoordinateSign sign) (C * (B + 1) ^ k)) := by
    let J : Finset (Fin r) := insert (P block).p (singleton (P block).q)
    obtain ⟨n, hn, z, ray, hz, hh, hnorm, hpos, hhull⟩ :=
      hbounded A B hB hA J (wallCoordinateSign sign) (wallCoordinateSign_ne_zero sign)
    exact ⟨{
      n := n
      ray := ray
      section_pos := hpos
      hull_eq := hhull
      generator_count := hn
      z := z
      ray_cast := hz
      height := hh
      ray_norm := hnorm }⟩
  exact ⟨{ pair := P, cell := fun block sign => Classical.choice (hCell block sign) }, rfl⟩

theorem bounded_weightedMinClockRosterData (m r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ (A : Matrix (Fin m) (Fin r) ℤ) (B : ℝ),
      1 ≤ B → (∀ i j, |(A i j : ℝ)| ≤ B) →
      ∀ (u : EuclideanSpace ℝ (Fin r)) (ref : Fin r)
        (split : clockReferenceSection (meshModeKernel A) ref ≃L[ℝ] E × ℝ)
        (s : Finset (Fin r)),
        Nonempty (WeightedMinClockRosterData (meshModeKernel A) u ref split s (C * (B + 1) ^ k)) := by
  obtain ⟨C, hC, k, hbounded⟩ := bounded_weightedMinClockRosterData_with_pairs (E := E) m r
  refine ⟨C, hC, k, fun A B hB hA u ref split s => ?_⟩
  obtain ⟨D, _⟩ := hbounded A B hB hA u ref split s (fun block =>
    Classical.choice (weightedMinClockBlockPair_nonempty (meshModeKernel A) u ref split s block))
  exact ⟨D⟩

variable {W u ref split s} {H : ℝ} (D : WeightedMinClockRosterData W u ref split s H)

noncomputable abbrev WeightedMinClockCellIndices (k : WeightedMinClockBlocks W u ref split s) :=
  wallCoordinateActive (WeightedMinClockWallSlice W u ref split s (D.pair k)) → Bool

noncomputable abbrev WeightedMinClockFaces (d : ℕ) (k : WeightedMinClockBlocks W u ref split s) :=
  Σ sign : WeightedMinClockCellIndices D k, pullingTopFaces (D.cell k sign).ray d

noncomputable abbrev WeightedMinClockCones (d : ℕ) :=
  Σ k : WeightedMinClockBlocks W u ref split s, WeightedMinClockFaces D d k

noncomputable def weightedMinClockIntrinsicRay {d : ℕ} (c : WeightedMinClockCones D d) (i : Fin d) :
    WeightedMinClockWallSlice W u ref split s (D.pair c.1) :=
  pullingFaceRayList (D.cell c.1 c.2.1).ray c.2.2.val
    (Fin.cast (pullingTopFace_card (D.cell c.1 c.2.1).ray c.2.2).symm i)

noncomputable def weightedMinClockIntegerRay {d : ℕ} (c : WeightedMinClockCones D d)
    (i : Fin d) : Fin r → ℤ :=
  pullingFaceRayList (D.cell c.1 c.2.1).z c.2.2.val
    (Fin.cast (pullingTopFace_card (D.cell c.1 c.2.1).ray c.2.2).symm i)

theorem weightedMinClockIntrinsicRay_cast {d : ℕ} (c : WeightedMinClockCones D d) (i : Fin d) :
    (weightedMinClockIntrinsicRay D c i : EuclideanSpace ℝ (Fin r)) =
      integerEuclideanCast r (weightedMinClockIntegerRay D c i) :=
  (D.cell c.1 c.2.1).ray_cast _

theorem weightedMinClockIntegerRay_height {d : ℕ} (c : WeightedMinClockCones D d)
    (i : Fin d) (j : Fin r) :
    |(weightedMinClockIntegerRay D c i j : ℝ)| ≤ H :=
  (D.cell c.1 c.2.1).height _ j

theorem weightedMinClockIntrinsicRay_norm {d : ℕ} (c : WeightedMinClockCones D d) (i : Fin d) :
    1 ≤ ‖weightedMinClockIntrinsicRay D c i‖ ∧
      ‖weightedMinClockIntrinsicRay D c i‖ ≤ Real.sqrt r * H :=
  (D.cell c.1 c.2.1).ray_norm _

variable (hu : u ∈ W) (hs : ∀ i, 0 < u i)

noncomputable def weightedMinClockRay {d : ℕ} (c : WeightedMinClockCones D d) : Fin d → E × ℝ :=
  clockWallGraphLift W u ref split (D.pair c.1).p (D.pair c.1).q hu hs ∘
    weightedMinClockIntrinsicRay D c

theorem weightedMinClockRay_projected_independent {d : ℕ} (c : WeightedMinClockCones D d) :
    LinearIndependent ℝ (Prod.fst ∘ weightedMinClockRay D hu hs c) := by
  exact (clockWallGraph_projected_rays_independent W u ref split (D.pair c.1).p (D.pair c.1).q
    hu hs (D.pair c.1).transverse (D.cell c.1 c.2.1).ray c.2.2).comp _
      (Fin.cast_injective _)

theorem weightedMinClockRay_eq_graph {d : ℕ} (c : WeightedMinClockCones D d) (i : Fin d) :
    weightedMinClockRay D hu hs c i =
      ((weightedMinClockRay D hu hs c i).1, c.1.1.val (weightedMinClockRay D hu hs c i).1) := by
  let P := D.pair c.1
  let x := weightedMinClockIntrinsicRay D c i
  have h := clockWallGraphLift_eq_graph W u ref split P.p P.q hu hs P.transverse x
  change clockWallGraphLift W u ref split P.p P.q hu hs x =
    ((clockWallGraphLift W u ref split P.p P.q hu hs x).1,
      c.1.1.val (clockWallGraphLift W u ref split P.p P.q hu hs x).1)
  rw [h, P.graph]

theorem weightedMinClockRay_fst_eq_intrinsic {d : ℕ} (c : WeightedMinClockCones D d) (i : Fin d) :
    (weightedMinClockRay D hu hs c i).1 =
      clockWallGraphBaseEquiv W u ref split (D.pair c.1).p (D.pair c.1).q hu hs
        (D.pair c.1).transverse (weightedMinClockIntrinsicRay D c i) := by
  have h := clockWallGraphLift_eq_graph W u ref split (D.pair c.1).p (D.pair c.1).q
    hu hs (D.pair c.1).transverse (weightedMinClockIntrinsicRay D c i)
  have hfst := congrArg (fun x : E × ℝ => x.1) h
  exact hfst

/-- Pull an actual ray back to the physical reference section. -/
noncomputable def weightedMinClockReferenceRay {d : ℕ} (c : WeightedMinClockCones D d) (i : Fin d) :
    clockReferenceSection W ref :=
  split.symm (weightedMinClockRay D hu hs c i)

theorem weightedMinClockReferenceRay_coe {d : ℕ} (c : WeightedMinClockCones D d) (i : Fin d) :
    (weightedMinClockReferenceRay D hu hs c i : EuclideanSpace ℝ (Fin r)) =
      clockWallReferenceProjection u ref (integerEuclideanCast r (weightedMinClockIntegerRay D c i)) := by
  rw [weightedMinClockReferenceRay, weightedMinClockRay, Function.comp_apply, clockWallGraphLift]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, Submodule.subtypeL_apply]
  rw [clockWallSliceToReference_apply_coe, weightedMinClockIntrinsicRay_cast]

theorem weightedMinClockRay_norm_le {d : ℕ} (c : WeightedMinClockCones D d) (i : Fin d) :
    ‖weightedMinClockRay D hu hs c i‖ ≤ ‖split.toContinuousLinearMap‖ *
      ((1 + ‖u‖ / |u ref|) * (Real.sqrt r * H)) := by
  let x := weightedMinClockReferenceRay D hu hs c i
  have hNorm : ‖x‖ ≤ (1 + ‖u‖ / |u ref|) * (Real.sqrt r * H) := by
    change ‖(x : EuclideanSpace ℝ (Fin r))‖ ≤ _
    rw [show (x : EuclideanSpace ℝ (Fin r)) = _ from weightedMinClockReferenceRay_coe D hu hs c i,
      ← weightedMinClockIntrinsicRay_cast D c i]
    exact (clockWallReferenceProjection_norm u _ ref).trans
      (mul_le_mul_of_nonneg_left (weightedMinClockIntrinsicRay_norm D c i).2 (by positivity))
  have he : split x = weightedMinClockRay D hu hs c i := split.apply_symm_apply _
  rw [← he]
  exact (split.toContinuousLinearMap.le_opNorm x).trans
    (mul_le_mul_of_nonneg_left hNorm (ContinuousLinearMap.opNorm_nonneg _))

end ClockRoster

end Erdos269Proof

end

/- Inlined local module WeightedMinClockRoster. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! The second vertical derivative is the exact sum over the integer clock wall roster. -/

open MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators Distributions

namespace Erdos269Proof

theorem continuous_verticalWeightedMinimum {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (prime a : ι → ℝ) (b : ι → E →L[ℝ] ℝ) :
    Continuous (verticalWeightedMinimum s prime a (fun y i => b i y)) := by
  classical
  unfold verticalWeightedMinimum forcingWeightedMinimum
  apply continuous_finsetSum
  intro S _
  apply Continuous.const_mul
  by_cases hS : S.Nonempty
  · have h (x : E × ℝ) := forcingSubsetMinimum_affine_eq S hS a (fun i => b i x.1) x.2
    simp_rw [h, finiteAffineMin]
    exact Continuous.finset_inf'_apply hS (fun i _ =>
      (continuous_const.mul continuous_snd).add ((b i).continuous.comp continuous_fst))
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hS
    simpa [forcingSubsetMinimum] using (continuous_const : Continuous (fun _ : E × ℝ => (0 : ℝ)))

private theorem simplicialConeDistribution_cast {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    {n d : ℕ} (h : n = d) (ray : Fin n → F) :
    simplicialConeDistribution 0 (ray ∘ Fin.cast h.symm) = simplicialConeDistribution 0 ray := by
  subst d
  rfl

section ClockRoster

variable {r d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} {u : EuclideanSpace ℝ (Fin r)}
  {ref : Fin r} {split : clockReferenceSection W ref ≃L[ℝ] E × ℝ}
  {s : Finset (Fin r)} {H : ℝ} (D : WeightedMinClockRosterData W u ref split s H)
  (hu : u ∈ W) (hs : ∀ i, 0 < u i) (base : Module.Basis (Fin d) ℝ E)
  (μ : Measure E) (prime : Fin r → ℝ)





noncomputable def weightedMinClockSliceBasis (k : (Erdos269Proof.WeightedMinClockBlocks W u ref split s)) :
    Module.Basis (Fin d) ℝ (WeightedMinClockWallSlice W u ref split s (D.pair k)) :=
  base.map (clockWallGraphBaseEquiv W u ref split (D.pair k).p (D.pair k).q hu hs
    (D.pair k).transverse).symm.toLinearEquiv

noncomputable def weightedMinClockCellJump (k : (Erdos269Proof.WeightedMinClockBlocks W u ref split s)) (sign : WeightedMinClockCellIndices D k) : ℝ :=
  forcingCoincidentJump (wallBlockLabels s (Erdos269Proof.clockGraphSlope W u ref split) (Erdos269Proof.clockGraphOffset W u ref split) k.1.val k.2.val) prime (Erdos269Proof.clockGraphSlope W u ref split) *
    ∏ i ∈ s.filter (fun i =>
      i ∈ wallCoordinateActive (WeightedMinClockWallSlice W u ref split s (D.pair k)) ∧
      0 < wallCoordinateSign sign i), prime i

noncomputable def weightedMinClockConeWeight (c : WeightedMinClockCones D d) : ℝ :=
  let P := D.pair c.1
  weightedMinClockCellJump D prime c.1 c.2.1 *
    pullingTopFaceWeight (D.cell c.1 c.2.1).ray (weightedMinClockSliceBasis D hu hs base c.1)
      (clockWallGraphHaar W u ref split P.p P.q hu hs P.transverse μ) c.2.2

variable [IsAddHaarMeasure μ]

include base in
omit [MeasurableSpace E] [BorelSpace E] in
/-- Projected independent rays span the base, so an entire face is horizontal exactly on the zero graph. -/
theorem weightedMinClockRay_tangent_iff_graph_zero (c : WeightedMinClockCones D d) :
    (∀ i, (weightedMinClockRay D hu hs c i).2 = 0) ↔ c.1.1.val = 0 := by
  constructor
  · intro h
    have hdim : Fintype.card (Fin d) = Module.finrank ℝ E :=
      (Module.finrank_eq_card_basis base).symm
    let v := Prod.fst ∘ weightedMinClockRay D hu hs c
    let bv := basisOfLinearIndependentOfCardEqFinrank' v
      (weightedMinClockRay_projected_independent D hu hs c) hdim
    have hbv : (⇑bv : Fin d → E) = v :=
      coe_basisOfLinearIndependentOfCardEqFinrank' v _ hdim
    apply ContinuousLinearMap.coe_injective
    change (c.1.1.val : E →ₗ[ℝ] ℝ) = 0
    apply bv.ext
    intro i
    have hv := congrArg Prod.snd (weightedMinClockRay_eq_graph D hu hs c i)
    rw [show bv i = v i from congrFun hbv i, LinearMap.zero_apply]
    change c.1.1.val (v i) = 0
    exact hv.symm.trans (h i)
  · intro h i
    have hv := congrArg Prod.snd (weightedMinClockRay_eq_graph D hu hs c i)
    simpa only [h, zero_apply] using hv

theorem weightedMinClockBlock_pairing (k : (Erdos269Proof.WeightedMinClockBlocks W u ref split s))
    (φ : 𝓓((⊤ : TopologicalSpace.Opens (E × ℝ)), ℝ)) :
    (∫ y, weightedWallBlockDensity s prime (Erdos269Proof.clockGraphSlope W u ref split) (Erdos269Proof.clockGraphOffset W u ref split) k.1.val k.2.val y * φ (y, k.1.val y) ∂μ) =
      ∑ c : WeightedMinClockFaces D d k,
        weightedMinClockConeWeight D hu hs base μ prime ⟨k, c⟩ *
          simplicialConeDistribution 0 (weightedMinClockRay D hu hs (d := d) ⟨k, c⟩) φ := by
  classical
  let P := D.pair k
  let g := clockWallGraph W u ref split P.p P.q
  have hGraph : k.1.val = g := P.graph
  have hLevel : wallPhaseMap (Erdos269Proof.clockGraphSlope W u ref split) (Erdos269Proof.clockGraphOffset W u ref split) g P.p = k.2.val :=
    (congrArg (fun f => wallPhaseMap (Erdos269Proof.clockGraphSlope W u ref split) (Erdos269Proof.clockGraphOffset W u ref split) f P.p) hGraph.symm).trans P.phase_p
  have hPairing := clockWallBlock_test_eq_sum_cones W u ref split P.p P.q hu hs P.transverse μ
    s prime k.2.val hLevel (weightedMinClockSliceBasis D hu hs base k)
    (fun sign => (D.cell k sign).toWallCellConeData) φ
  rw [Fintype.sum_sigma]
  have hIntegral := congrArg (fun f : E →L[ℝ] ℝ =>
    ∫ y, weightedWallBlockDensity s prime (Erdos269Proof.clockGraphSlope W u ref split) (Erdos269Proof.clockGraphOffset W u ref split) f k.2.val y * φ (y, f y) ∂μ) hGraph
  refine hIntegral.trans (hPairing.trans ?_)
  apply Finset.sum_congr rfl
  intro sign _
  apply Finset.sum_congr rfl
  intro S _
  have hcone : simplicialConeDistribution 0 (weightedMinClockRay D hu hs (d := d) ⟨k, sign, S⟩) =
      simplicialConeDistribution 0
        (clockWallGraphLift W u ref split P.p P.q hu hs ∘
          pullingFaceRayList (D.cell k sign).ray S.val) :=
    simplicialConeDistribution_cast (pullingTopFace_card (D.cell k sign).ray S)
      (clockWallGraphLift W u ref split P.p P.q hu hs ∘ pullingFaceRayList (D.cell k sign).ray S.val)
  rw [hcone]
  simp only [weightedMinClockConeWeight, weightedMinClockCellJump, hGraph, g, P,
    WeightedMinClockWallSlice]

theorem weightedMinClock_second_derivative_eq_cones
    (hf : LocallyIntegrableOn (verticalWeightedMinimum s prime (Erdos269Proof.clockGraphSlope W u ref split) (fun y i => (Erdos269Proof.clockGraphOffset W u ref split) i y))
      (⊤ : TopologicalSpace.Opens (E × ℝ)) (μ.prod volume)) :
    distributionDirections [((0 : E), (1 : ℝ)), (0, 1)]
      (Distribution.ofFun ⊤ (verticalWeightedMinimum s prime (Erdos269Proof.clockGraphSlope W u ref split) (fun y i => (Erdos269Proof.clockGraphOffset W u ref split) i y)) (μ.prod volume) ⊤) =
      ∑ c : WeightedMinClockCones D d, weightedMinClockConeWeight D hu hs base μ prime c •
        simplicialConeDistribution 0 (weightedMinClockRay D hu hs c) := by
  classical
  ext φ
  rw [vertical_distribution_weightedMinimum_transverse_block_sum s μ prime (Erdos269Proof.clockGraphSlope W u ref split) (Erdos269Proof.clockGraphOffset W u ref split) hf φ]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  rw [← Finset.sum_attach (affineCrossingMaps s (Erdos269Proof.clockGraphSlope W u ref split) (Erdos269Proof.clockGraphOffset W u ref split)), Finset.attach_eq_univ]
  apply Finset.sum_congr rfl
  intro g _
  rw [← Finset.sum_attach (transverseWallPhaseBlocks s (Erdos269Proof.clockGraphSlope W u ref split) (Erdos269Proof.clockGraphOffset W u ref split) g.val), Finset.attach_eq_univ]
  apply Finset.sum_congr rfl
  intro level _
  exact weightedMinClockBlock_pairing D hu hs base μ prime ⟨g, level⟩ φ

end ClockRoster

end Erdos269Proof

end

/- Inlined local module WeightedMinClockRosterOccurrences. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Cardinality and occurrence partitions for the actual weighted minimum wall roster. -/

open scoped BigOperators

namespace Erdos269Proof

theorem wallRoster_occurrences_perm {K V : Type*} [Fintype K] {d : ℕ} [DecidableEq (K × Fin d)]
    (ray : K → Fin d → V) (c : K) :
    ((Finset.univ : Finset (K × Fin d)).toList.map (fun p => ray p.1 p.2)).Perm
      (List.ofFn (ray c) ++
        ((Finset.univ : Finset (K × Fin d)) \ (Finset.univ.image (Prod.mk c))).toList.map
          (fun p => ray p.1 p.2)) := by
  let all : Finset (K × Fin d) := Finset.univ
  let own : Finset (K × Fin d) := Finset.univ.image (Prod.mk c)
  let remaining := all \ own
  let f := fun p : K × Fin d => ray p.1 p.2
  have hmap : (List.ofFn (Prod.mk c) : List (K × Fin d)).Nodup := by
    rw [List.nodup_ofFn]
    exact fun _ _ h => congrArg Prod.snd h
  have hDisj : List.Disjoint (List.ofFn (Prod.mk c)) remaining.toList := by
    intro p hp hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hr)).2
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hn : (List.ofFn (Prod.mk c) ++ remaining.toList).Nodup :=
    List.nodup_append'.mpr ⟨hmap, remaining.nodup_toList, hDisj⟩
  have hOwn : (List.ofFn (Prod.mk c)).toFinset = own := by
    ext p
    simp only [List.mem_toFinset, List.mem_ofFn, own, Finset.mem_image, Finset.mem_univ, true_and]
  have hcover : (List.ofFn (Prod.mk c) ++ remaining.toList).toFinset = all := by
    rw [List.toFinset_append, hOwn, Finset.toList_toFinset]
    exact Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have h := List.perm_of_nodup_nodup_toFinset_eq all.nodup_toList hn
    (by rw [hcover, Finset.toList_toFinset])
  simpa only [List.map_append, List.map_ofFn, Function.comp_def] using h.map f

theorem wallRoster_own_occurrences_card {K : Type*} {d : ℕ} [DecidableEq (K × Fin d)] (c : K) :
    (Finset.univ.image (Prod.mk c) : Finset (K × Fin d)).card = d := by
  rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
    Finset.card_univ, Fintype.card_fin]

theorem wallRoster_remaining_occurrences_card {K : Type*} [Fintype K] {d : ℕ}
    [DecidableEq (K × Fin d)] (c : K) :
    ((Finset.univ : Finset (K × Fin d)) \ (Finset.univ.image (Prod.mk c))).card =
      Fintype.card K * d - d := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), wallRoster_own_occurrences_card,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin]

section ClockRoster

variable {r d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} {u : EuclideanSpace ℝ (Fin r)}
  {ref : Fin r} {split : clockReferenceSection W ref ≃L[ℝ] E × ℝ}
  {s : Finset (Fin r)} {H : ℝ} (D : WeightedMinClockRosterData W u ref split s H)





theorem weightedMinClockCones_card_le :
    Fintype.card (WeightedMinClockCones D d) ≤ r ^ 3 * (2 ^ r * 2 ^ (2 * 2 ^ r)) := by
  classical
  have hGraphs : (affineCrossingMaps s (Erdos269Proof.clockGraphSlope W u ref split) (Erdos269Proof.clockGraphOffset W u ref split)).card ≤ r * r := by
    calc
      _ ≤ ((s ×ˢ s).filter (fun p => (Erdos269Proof.clockGraphSlope W u ref split) p.1 ≠ (Erdos269Proof.clockGraphSlope W u ref split) p.2)).card := Finset.card_image_le
      _ ≤ s.card * s.card := (Finset.card_filter_le _ _).trans_eq (Finset.card_product _ _)
      _ ≤ r * r := Nat.mul_le_mul
        (by simpa only [Fintype.card_fin] using Finset.card_le_univ s)
        (by simpa only [Fintype.card_fin] using Finset.card_le_univ s)
  have hPhase (g : affineCrossingMaps s (Erdos269Proof.clockGraphSlope W u ref split) (Erdos269Proof.clockGraphOffset W u ref split)) :
      Fintype.card (transverseWallPhaseBlocks s (Erdos269Proof.clockGraphSlope W u ref split) (Erdos269Proof.clockGraphOffset W u ref split) g.val) ≤ r := by
    rw [Fintype.card_coe]
    calc
      _ ≤ (wallPhaseBlocks s (Erdos269Proof.clockGraphSlope W u ref split) (Erdos269Proof.clockGraphOffset W u ref split) g.val).card := by
        apply Finset.card_le_card
        intro level hlevel
        simp only [transverseWallPhaseBlocks, Finset.mem_filter] at hlevel
        exact hlevel.1
      _ ≤ s.card := Finset.card_image_le
      _ ≤ r := by simpa only [Fintype.card_fin] using Finset.card_le_univ s
  have hBlocks : Fintype.card (Erdos269Proof.WeightedMinClockBlocks W u ref split s) ≤ r ^ 3 := by
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _ : affineCrossingMaps s (Erdos269Proof.clockGraphSlope W u ref split) (Erdos269Proof.clockGraphOffset W u ref split), r := Finset.sum_le_sum (fun g _ => hPhase g)
      _ = (affineCrossingMaps s (Erdos269Proof.clockGraphSlope W u ref split) (Erdos269Proof.clockGraphOffset W u ref split)).card * r := by simp
      _ ≤ r ^ 3 := by simpa only [pow_succ, pow_zero, one_mul] using Nat.mul_le_mul_right r hGraphs
  have hSigns (k : (Erdos269Proof.WeightedMinClockBlocks W u ref split s)) : Fintype.card (WeightedMinClockCellIndices D k) ≤ 2 ^ r := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    apply Nat.pow_le_pow_right (by decide)
    simpa only [Fintype.card_fin] using Finset.card_le_univ
      (wallCoordinateActive (WeightedMinClockWallSlice W u ref split s (D.pair k)))
  have hTop (k : (Erdos269Proof.WeightedMinClockBlocks W u ref split s)) (sign : WeightedMinClockCellIndices D k) :
      Fintype.card (pullingTopFaces (D.cell k sign).ray d) ≤ 2 ^ (2 * 2 ^ r) := by
    rw [Fintype.card_coe]
    exact ((Finset.card_filter_le _ _).trans (pullingFaces_card_le (D.cell k sign).ray)).trans
      (Nat.pow_le_pow_right (by decide) (D.cell k sign).generator_count)
  have hFaces (k : (Erdos269Proof.WeightedMinClockBlocks W u ref split s)) : Fintype.card (WeightedMinClockFaces D d k) ≤ 2 ^ r * 2 ^ (2 * 2 ^ r) := by
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _ : WeightedMinClockCellIndices D k, 2 ^ (2 * 2 ^ r) :=
        Finset.sum_le_sum (fun sign _ => hTop k sign)
      _ = Fintype.card (WeightedMinClockCellIndices D k) * 2 ^ (2 * 2 ^ r) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (hSigns k)
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : (Erdos269Proof.WeightedMinClockBlocks W u ref split s), 2 ^ r * 2 ^ (2 * 2 ^ r) := Finset.sum_le_sum (fun k _ => hFaces k)
    _ = Fintype.card (Erdos269Proof.WeightedMinClockBlocks W u ref split s) * (2 ^ r * 2 ^ (2 * 2 ^ r)) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hBlocks

end ClockRoster

end Erdos269Proof

end

/- Inlined local module PointDerivativeRoster. -/
section



/-! The actual ray list, its differential order, and its cone-to-point identity. -/
namespace Erdos269Proof

open scoped Distributions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem pointDirectionTuple_prod_norm {L : ℕ} (xs : List E) (h : xs.length = L) :
    (∏ i, ‖pointDirectionTuple L xs i‖) = (xs.map norm).prod := by
  rw [← List.prod_ofFn]
  have hmap : List.ofFn (fun i => ‖pointDirectionTuple L xs i‖) =
      (List.ofFn (pointDirectionTuple L xs)).map norm := List.map_ofFn.symm
  rw [hmap, ofFn_pointDirectionTuple h]

theorem point_roster_partition {ι : Type*} [DecidableEq ι]
    (rays own : Finset ι) (hsub : own ⊆ rays) (direction : ι → E) :
    (rays.toList.map direction).Perm
      (own.toList.map direction ++ (rays \ own).toList.map direction) := by
  have hnodup : (own.toList ++ (rays \ own).toList).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨own.nodup_toList, (rays \ own).nodup_toList, ?_⟩
    intro i hi j hj hij
    subst j
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hj)).2 (Finset.mem_toList.mp hi)
  have hp : rays.toList.Perm (own.toList ++ (rays \ own).toList) := by
    apply List.perm_of_nodup_nodup_toFinset_eq rays.nodup_toList hnodup
    simp only [Finset.toList_toFinset, List.toFinset_append]
    exact (Finset.union_sdiff_of_subset hsub).symm
  simpa only [List.map_append] using hp.map direction

theorem point_roster_partition_of_enumeration {ι J : Type*} [DecidableEq ι]
    {n : ℕ} (rays : Finset ι) (direction : ι → E) (cones : Finset J)
    (own : J → Finset ι) (ray : J → Fin n → E)
    (hsub : ∀ c ∈ cones, own c ⊆ rays)
    (henum : ∀ c ∈ cones, (own c).toList.map direction = List.ofFn (ray c)) :
    ∀ c ∈ cones, (rays.toList.map direction).Perm
      (List.ofFn (ray c) ++ (rays \ own c).toList.map direction) := by
  intro c hc
  rw [← henum c hc]
  exact point_roster_partition rays (own c) (hsub c hc) direction

/-- Append the complete ray list to the original directional derivative identity. -/
theorem distributionDirections_first_cones_to_points
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {J : Type*} {n : ℕ} (cones : Finset J) (ray : J → Fin n → E) (weight : J → ℝ)
    (first tail : List E) (rest : J → List E)
    (T : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ))
    (hfirst : distributionDirections first T =
      ∑ c ∈ cones, weight c • simplicialConeDistribution 0 (ray c))
    (hlinear : ∀ c ∈ cones, LinearIndependent ℝ (ray c))
    (hperm : ∀ c ∈ cones, tail.Perm (List.ofFn (ray c) ++ rest c)) :
    distributionDirections (first ++ tail) T =
      ∑ c ∈ cones, weight c • distributionDirections (rest c)
        (Distribution.delta 0 : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)) := by
  rw [distributionDirections_append, hfirst]
  exact distributionDirections_cone_sum_to_points cones (fun _ => n) (fun _ => 0)
    ray weight tail rest hlinear hperm

/-- The tuple representation used by the bump theorem has the same cone-to-point identity. -/
theorem pointHomogeneousOperator_first_roster
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {ι J : Type*} [DecidableEq ι] {n L k : ℕ}
    (rays : Finset ι) (direction : ι → E) (cones : Finset J)
    (own : J → Finset ι) (ray : J → Fin n → E) (weight : J → ℝ)
    (first : List E) (T : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ))
    (hfirst : distributionDirections first T =
      ∑ c ∈ cones, weight c • simplicialConeDistribution 0 (ray c))
    (hlinear : ∀ c ∈ cones, LinearIndependent ℝ (ray c))
    (hperm : ∀ c ∈ cones, (rays.toList.map direction).Perm
      (List.ofFn (ray c) ++ (rays \ own c).toList.map direction))
    (hL : first.length + rays.card = L) (hk : ∀ c ∈ cones, (rays \ own c).card = k) :
    pointHomogeneousOperator ({()} : Finset Unit) (fun _ => 1)
      (fun _ => pointDirectionTuple L (first ++ rays.toList.map direction)) T =
    pointHomogeneousOperator cones weight
      (fun c => pointDirectionTuple k ((rays \ own c).toList.map direction))
      (Distribution.delta 0 : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)) := by
  have hlen : (first ++ rays.toList.map direction).length = L := by simpa using hL
  rw [pointHomogeneousOperator_eq_list_sum _ _ _ (fun _ _ => hlen)]
  simp only [Finset.sum_singleton, one_smul]
  rw [pointHomogeneousOperator_eq_list_sum _ _ _ (fun c hc => by simp [hk c hc])]
  exact distributionDirections_first_cones_to_points cones ray weight first
    (rays.toList.map direction) (fun c => (rays \ own c).toList.map direction)
    T hfirst hlinear hperm

/-- Two unit normal derivatives add exactly two to the full roster differential order. -/
theorem point_roster_order {ι J : Type*} [DecidableEq ι] {n k : ℕ}
    (rays : Finset ι) (cones : Finset J) (own : J → Finset ι)
    (hne : cones.Nonempty) (hsub : ∀ c ∈ cones, own c ⊆ rays)
    (hcard : ∀ c ∈ cones, (own c).card = n)
    (hk : ∀ c ∈ cones, (rays \ own c).card = k)
    (hdim : Module.finrank ℝ E = n + 1) :
    k + Module.finrank ℝ E + 1 = rays.card + 2 := by
  obtain ⟨c, hc⟩ := hne
  have hcount := hk c hc
  rw [Finset.card_sdiff_of_subset (hsub c hc), hcard c hc] at hcount
  have hle : n ≤ rays.card := by simpa [hcard c hc] using Finset.card_le_card (hsub c hc)
  omega

theorem point_roster_normal_product {ι : Type*} [DecidableEq ι]
    (rays : Finset ι) (direction : ι → E) (e : E) :
    (∏ i, ‖pointDirectionTuple (rays.card + 2)
      ([e, e] ++ rays.toList.map direction) i‖) =
      ‖e‖ ^ 2 * ∏ i ∈ rays, ‖direction i‖ := by
  rw [pointDirectionTuple_prod_norm _ (by simp), List.map_append, List.prod_append]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    List.map_map, Finset.prod_map_toList, Function.comp_def, pow_two]

theorem point_roster_normal_norm_bound {ι : Type*} [DecidableEq ι]
    (rays : Finset ι) (direction : ι → E) (e : E) {B : ℝ}
    (he : ‖e‖ = 1) (hB : 0 ≤ B) (hdir : ∀ i ∈ rays, ‖direction i‖ ≤ B) :
    (∑ _j ∈ ({()} : Finset Unit), |(1 : ℝ)| *
      ∏ i, ‖pointDirectionTuple (rays.card + 2) ([e, e] ++ rays.toList.map direction) i‖) ≤
      B ^ rays.card := by
  simp only [Finset.sum_singleton, abs_one, one_mul, point_roster_normal_product, he,
    one_pow]
  simpa using (Finset.prod_le_prod₀ (fun i _ => norm_nonneg (direction i)) hdir :
    (∏ i ∈ rays, ‖direction i‖) ≤ ∏ _i ∈ rays, B)

end Erdos269Proof

end

/- Inlined local module WeightedMinClockPointOperator. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! The weighted clock minimum has an explicit finite homogeneous differential operator. -/
namespace Erdos269Proof

open MeasureTheory MeasureTheory.Measure
open scoped Distributions Classical



section ClockPointOperator

variable {r d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} {u : EuclideanSpace ℝ (Fin r)}
  {ref : Fin r} {split : clockReferenceSection W ref ≃L[ℝ] E × ℝ}
  {s : Finset (Fin r)} {H : ℝ} (D : WeightedMinClockRosterData W u ref split s H)
  (hu : u ∈ W) (hs : ∀ i, 0 < u i)







noncomputable abbrev weightedMinClockDirection (i : (Erdos269Proof.WeightedMinClockCones D d × Fin d)) : E × ℝ :=
  weightedMinClockRay D hu hs i.1 i.2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem weightedMinClockDirection_norm_le {S : ℝ} (hH : 0 ≤ H)
    (hS : ‖split.toContinuousLinearMap‖ ≤ S) (i : (Erdos269Proof.WeightedMinClockCones D d × Fin d)) :
    ‖weightedMinClockDirection D hu hs i‖ ≤ S * ((1 + ‖u‖ / |u ref|) * (Real.sqrt r * H)) := by
  exact (weightedMinClockRay_norm_le D hu hs i.1 i.2).trans
    (mul_le_mul_of_nonneg_right hS (by positivity))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem weightedMinClockOperator_norm_le {B : ℝ} (hB : 0 ≤ B)
    (hray : ∀ i : (Erdos269Proof.WeightedMinClockCones D d × Fin d), ‖weightedMinClockDirection D hu hs i‖ ≤ B) :
    (∑ _j ∈ ({()} : Finset Unit), |(1 : ℝ)| *
      ∏ i, ‖pointDirectionTuple ((((Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d × Fin d)))).card + 2)
        ([(((0 : E), (1 : ℝ))), (((0 : E), (1 : ℝ)))] ++ (((Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d × Fin d)))).toList.map (weightedMinClockDirection D hu hs)) i‖) ≤
    B ^ (((Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d × Fin d)))).card := by
  refine point_roster_normal_norm_bound ((Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d × Fin d))) (weightedMinClockDirection D hu hs) (((0 : E), (1 : ℝ))) ?_ hB (fun i _ => hray i)
  simp [Prod.norm_def]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem weightedMinClockDirection_count_le (hd : d ≤ r) :
    (((Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d × Fin d)))).card ≤ (r ^ 3 * (2 ^ r * 2 ^ (2 * 2 ^ r))) * r := by
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul (weightedMinClockCones_card_le (d := d) D) hd

variable (base : Module.Basis (Fin d) ℝ E) (μ : Measure E) [IsAddHaarMeasure μ] (prime : Fin r → ℝ)






include base in
theorem weightedMinClockOrder (hne : Nonempty (Erdos269Proof.WeightedMinClockCones D d)) :
    ((((Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d × Fin d)))).card - d) + Module.finrank ℝ (E × ℝ) + 1 = (((Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d × Fin d)))).card + 2 := by
  obtain ⟨c⟩ := hne
  have hdim : Module.finrank ℝ (E × ℝ) = d + 1 := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_eq_card_basis base, Fintype.card_fin]
  have hcard := Finset.card_le_card (Finset.subset_univ (((fun c : (Erdos269Proof.WeightedMinClockCones D d) => Finset.univ.image (Prod.mk c : Fin d → (Erdos269Proof.WeightedMinClockCones D d × Fin d)))) c))
  change (Finset.univ.image (Prod.mk c : Fin d → (Erdos269Proof.WeightedMinClockCones D d × Fin d))).card ≤ (((Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d × Fin d)))).card at hcard
  rw [wallRoster_own_occurrences_card c] at hcard
  omega

/-- The front two vertical derivatives and the actual occurrence list resolve the minimum at zero. -/
theorem weightedMinClockOperator_eq_point
    (hf : LocallyIntegrableOn (Erdos269Proof.verticalWeightedMinimum s prime (Erdos269Proof.clockGraphSlope W u ref split) (fun y i => (Erdos269Proof.clockGraphOffset W u ref split) i y)) (⊤ : TopologicalSpace.Opens (E × ℝ)) (μ.prod volume)) :
    pointHomogeneousOperator ({()} : Finset Unit) (fun _ => 1)
      (fun _ => pointDirectionTuple ((((Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d × Fin d)))).card + 2)
        ([(((0 : E), (1 : ℝ))), (((0 : E), (1 : ℝ)))] ++ (((Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d × Fin d)))).toList.map (weightedMinClockDirection D hu hs)))
      (Distribution.ofFun ⊤ (Erdos269Proof.verticalWeightedMinimum s prime (Erdos269Proof.clockGraphSlope W u ref split) (fun y i => (Erdos269Proof.clockGraphOffset W u ref split) i y)) (μ.prod volume) ⊤) =
    pointHomogeneousOperator (Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d)) (Erdos269Proof.weightedMinClockConeWeight D hu hs base μ prime)
      (fun c => pointDirectionTuple ((((Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d × Fin d)))).card - d)
        ((((Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d × Fin d))) \ ((fun c : (Erdos269Proof.WeightedMinClockCones D d) => Finset.univ.image (Prod.mk c : Fin d → (Erdos269Proof.WeightedMinClockCones D d × Fin d)))) c).toList.map (weightedMinClockDirection D hu hs)))
      (Distribution.delta 0 : 𝓓'((⊤ : TopologicalSpace.Opens (E × ℝ)), ℝ)) := by
  refine pointHomogeneousOperator_first_roster ((Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d × Fin d))) (weightedMinClockDirection D hu hs)
    (Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d)) ((fun c : (Erdos269Proof.WeightedMinClockCones D d) => Finset.univ.image (Prod.mk c : Fin d → (Erdos269Proof.WeightedMinClockCones D d × Fin d)))) (weightedMinClockRay D hu hs) (Erdos269Proof.weightedMinClockConeWeight D hu hs base μ prime) [(((0 : E), (1 : ℝ))), (((0 : E), (1 : ℝ)))] _
    (weightedMinClock_second_derivative_eq_cones D hu hs base μ prime hf) ?_ ?_ ?_ ?_
  · intro c _
    exact LinearIndependent.of_comp (LinearMap.fst ℝ E ℝ)
      (weightedMinClockRay_projected_independent D hu hs c)
  · intro c _
    exact wallRoster_occurrences_perm (weightedMinClockRay D hu hs) c
  · simp [Nat.add_comm]
  · intro c _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), wallRoster_own_occurrences_card]

end ClockPointOperator

end Erdos269Proof

end

/- Inlined local module WallSymbolPower. -/
section


/-! The explicit coefficient bound is an inverse power at fixed roster sizes. -/

namespace Erdos269Proof

theorem wallAmbientCoefficient_bound_to_power {R : ℝ} (hR : 0 < R)
    (n d q : ℕ) (scaleDepth chartHeight dualHeight gapDepth : ℝ) :
    ((R ^ (-scaleDepth) * (1 / (R ^ chartHeight) ^ q)) *
      (R ^ (-gapDepth)) ^ n / wallInterpolationCost n) /
        (((n + 1 : ℝ) ^ d) * (((n + 1 : ℝ) * R ^ dualHeight) ^ n)) =
      R ^ (-(scaleDepth + chartHeight * (q : ℝ) + (gapDepth + dualHeight) * (n : ℝ))) /
        (wallInterpolationCost n * (n + 1 : ℝ) ^ d * (n + 1 : ℝ) ^ n) := by
  have hC : wallInterpolationCost n ≠ 0 := (wallInterpolationCost_pos n).ne'
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have hpow :
      R ^ (-(scaleDepth + chartHeight * (q : ℝ) + (gapDepth + dualHeight) * (n : ℝ))) =
        R ^ (-scaleDepth) * (R ^ (chartHeight * (q : ℝ)))⁻¹ *
          R ^ ((-gapDepth) * (n : ℝ)) * (R ^ (dualHeight * (n : ℝ)))⁻¹ := by
    rw [show -(scaleDepth + chartHeight * (q : ℝ) + (gapDepth + dualHeight) * (n : ℝ)) =
      -scaleDepth + -(chartHeight * (q : ℝ)) + (-gapDepth) * (n : ℝ) + -(dualHeight * (n : ℝ)) by ring]
    rw [Real.rpow_add hR, Real.rpow_add hR, Real.rpow_add hR,
      Real.rpow_neg hR.le (chartHeight * (q : ℝ)), Real.rpow_neg hR.le (dualHeight * (n : ℝ))]
  rw [mul_pow, ← Real.rpow_mul_natCast hR.le chartHeight q,
    ← Real.rpow_mul_natCast hR.le (-gapDepth) n, ← Real.rpow_mul_natCast hR.le dualHeight n, hpow]
  field_simp [Real.rpow_pos_of_pos hR]

end Erdos269Proof

end

/- Inlined local module PointDerivativeRosterSymbol. -/
section



/-! Quantitative ambient coefficient extraction for the exact cone roster point operator. -/
namespace Erdos269Proof

open scoped Classical

variable {E σ τ ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype σ] [Fintype τ] [DecidableEq ι]

theorem exists_point_coefficient_of_rational_wall
    (coord : E ≃L[ℝ] (σ → ℝ)) (rays : Finset ι) (direction : ι → E)
    (cones : Finset J) (own : J → Finset ι) (weight : J → ℝ)
    (normal : σ → ℝ) (rationalCoordinate : ι → τ → ℚ) (rationalWeight : J → ℚ)
    (hsub : ∀ c ∈ cones, own c ⊆ rays) {k kWall : ℕ}
    (hk : ∀ c ∈ cones, (rays \ own c).card = k)
    {R scaleDepth chartHeight dualHeight gapDepth scale : ℝ}
    (hR : 1 ≤ R) (hchartHeight : 0 ≤ chartHeight) (hdualHeight : 0 ≤ dualHeight)
    (hgapDepth : 0 ≤ gapDepth) (hscale : R ^ (-scaleDepth) ≤ |scale|)
    (hnormal : ∀ j, |normal j| ≤ R ^ dualHeight)
    (hgap : ∀ i ∈ rays, (∑ j, coord (direction i) j * normal j) ≠ 0 →
      R ^ (-gapDepth) ≤ |∑ j, coord (direction i) j * normal j|) :
    let coordinate := fun i => coord (direction i)
    let wallRays := ordinarySymbolWallRays rays coordinate normal
    let wallCones := ordinarySymbolWallCones cones own coordinate normal
    let q := wallCones.card + wallRays.card * Fintype.card τ * kWall
    let exponent := scaleDepth + chartHeight * (q : ℝ) +
      (gapDepth + dualHeight) * (rays.card : ℝ)
    let cost := wallInterpolationCost rays.card * (rays.card + 1 : ℝ) ^ Fintype.card σ *
      (rays.card + 1 : ℝ) ^ rays.card
    (∀ c ∈ wallCones, (wallRays \ own c).card = kWall) →
    wallRosterSymbol wallRays rationalCoordinate wallCones own rationalWeight ≠ 0 →
    (∀ i ∈ wallRays, ∀ j, ((rationalCoordinate i j).den : ℝ) ≤ R ^ chartHeight) →
    (∀ i ∈ wallRays, ∀ j, |(rationalCoordinate i j : ℝ)| ≤ R ^ chartHeight) →
    (∀ c ∈ wallCones, ((rationalWeight c).den : ℝ) ≤ R ^ chartHeight) →
    (∀ c ∈ wallCones, |(rationalWeight c : ℝ)| ≤ R ^ chartHeight) →
    (∀ c ∈ wallCones, weight c = scale * (rationalWeight c : ℝ)) →
    (∀ x : τ → ℕ, (∀ j, x j ≤ kWall) →
      ∃ base : σ → ℝ, (∀ j, |base j| ≤ R ^ dualHeight) ∧ ∀ i ∈ wallRays,
        (∑ j, coordinate i j * base j) = ((∑ j, rationalCoordinate i j * (x j : ℚ) : ℚ) : ℝ)) →
    ∃ α,
      R ^ (-exponent) / cost ≤
        |(pointDistributionCoordinateSymbol cones weight coord
          (fun c => pointDirectionTuple k ((rays \ own c).toList.map direction))).coeff α| := by
  intro coordinate wallRays wallCones q exponent cost hsize hwall hden hcoords hweightDen
    hweight hconvert hlift
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hscalepos : 0 < |scale| := (Real.rpow_pos_of_pos hRpos _).trans_le hscale
  obtain ⟨α, _, hα⟩ := exists_ambient_wall_coefficient_of_rational_slice rays
    coordinate cones own weight normal rationalCoordinate rationalWeight hsub
    (abs_pos.mp hscalepos) (Real.one_le_rpow hR hchartHeight)
    (Real.one_le_rpow hR hdualHeight) hnormal (Real.rpow_pos_of_pos hRpos _)
    (Real.rpow_le_one_of_one_le_of_nonpos hR (neg_nonpos.mpr hgapDepth))
    hgap hsize hwall hden hcoords hweightDen hweight hconvert hlift
  have hmono :
      ((R ^ (-scaleDepth) * (1 / (R ^ chartHeight) ^ q)) *
        (R ^ (-gapDepth)) ^ rays.card / wallInterpolationCost rays.card) /
          (((rays.card + 1 : ℝ) ^ Fintype.card σ) *
            (((rays.card + 1 : ℝ) * R ^ dualHeight) ^ rays.card)) ≤
      ((|scale| * (1 / (R ^ chartHeight) ^ q)) *
        (R ^ (-gapDepth)) ^ rays.card / wallInterpolationCost rays.card) /
          (((rays.card + 1 : ℝ) ^ Fintype.card σ) *
            (((rays.card + 1 : ℝ) * R ^ dualHeight) ^ rays.card)) := by
    gcongr
    exact (wallInterpolationCost_pos rays.card).le
  refine ⟨α, ?_⟩
  rw [pointDistributionCoordinateSymbol_eq_wallRosterSymbol rays direction cones own weight coord hk]
  change R ^ (-exponent) / cost ≤ _
  have heq := wallAmbientCoefficient_bound_to_power hRpos rays.card (Fintype.card σ) q
    scaleDepth chartHeight dualHeight gapDepth
  exact heq ▸ (hmono.trans hα)

theorem point_coefficient_power_lower_positive
    {R exponent : ℝ} (hR : 0 < R) (N d : ℕ) :
    0 < R ^ (-exponent) /
      (wallInterpolationCost N * (N + 1 : ℝ) ^ d * (N + 1 : ℝ) ^ N) := by
  exact div_pos (Real.rpow_pos_of_pos hR _) (mul_pos
    (mul_pos (wallInterpolationCost_pos N) (by positivity)) (by positivity))

end Erdos269Proof

end
