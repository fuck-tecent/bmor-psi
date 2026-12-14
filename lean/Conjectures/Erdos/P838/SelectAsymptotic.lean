import Conjectures.Erdos.P838.TreeParams

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology
namespace Erdos838.Tree

def samplingRoot (L : ℝ) : ℝ := L ^ (1 / 16 : ℝ)

def samplingTime (L : ℝ) : ℕ := ⌈samplingRoot L ^ (17 : ℕ)⌉₊

def samplingYoung (L : ℝ) : ℝ := 1 / samplingRoot L ^ (8 : ℕ)

def samplingThreshold (L : ℝ) : ℝ := (Real.log L) ^ (-4 : ℤ)

theorem samplingRoot_pow {L : ℝ} (hL : 0 ≤ L) : samplingRoot L ^ (16 : ℕ) = L := by
  rw [samplingRoot, ← Real.rpow_natCast, ← Real.rpow_mul hL]
  norm_num

theorem samplingRoot_atTop : Tendsto samplingRoot atTop atTop :=
  tendsto_rpow_atTop (by norm_num)

theorem samplingRoot_ge_one {L : ℝ} (hL : 1 ≤ L) : 1 ≤ samplingRoot L :=
  Real.one_le_rpow hL (by norm_num)

theorem samplingTime_bounds {L : ℝ} (hL : 1 ≤ L) :
    samplingRoot L ^ (17 : ℕ) ≤ (samplingTime L : ℝ) ∧
      (samplingTime L : ℝ) ≤ 2 * samplingRoot L ^ (17 : ℕ) := by
  have hA : 1 ≤ samplingRoot L ^ (17 : ℕ) := one_le_pow₀ (samplingRoot_ge_one hL)
  unfold samplingTime
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (zero_le_one.trans hA)).le.trans (by linarith)⟩

theorem inv_samplingRoot_pow_zero (k : ℕ) (hk : 0 < k) :
    Tendsto (fun L : ℝ => 1 / samplingRoot L ^ k) atTop (𝓝 0) := by
  have ht : Tendsto (fun L : ℝ => samplingRoot L ^ k) atTop atTop :=
    (tendsto_pow_atTop hk.ne').comp samplingRoot_atTop
  convert ht.inv_tendsto_atTop using 1
  funext L
  simp [one_div]

theorem log_four_div_root_zero :
    Tendsto (fun L : ℝ => Real.log L ^ (4 : ℕ) / samplingRoot L) atTop (𝓝 0) := by
  have h := isLittleO_log_rpow_rpow_atTop 4 (show 0 < (1 / 16 : ℝ) by norm_num)
  have hv := h.tendsto_div_nhds_zero
  simpa only [Real.rpow_ofNat, samplingRoot] using hv

theorem threshold_eq (L : ℝ) :
    samplingThreshold L = 1 / Real.log L ^ (4 : ℕ) ∧
      Real.sqrt (samplingThreshold L) = 1 / Real.log L ^ (2 : ℕ) := by
  have h₁ : samplingThreshold L = 1 / Real.log L ^ (4 : ℕ) := by
    rw [samplingThreshold, zpow_neg, zpow_ofNat, one_div]
  refine ⟨h₁, ?_⟩
  rw [h₁, Real.sqrt_div zero_le_one, Real.sqrt_one]
  congr 1
  rw [show Real.log L ^ (4 : ℕ) = (Real.log L ^ (2 : ℕ)) ^ 2 by ring,
    Real.sqrt_sq (sq_nonneg _)]

theorem sparseK_log_le {L C : ℝ} {q : ℕ} (hL : 1 ≤ L) (hC : 0 ≤ C) (hq : (q : ℝ) ≤ C * L) :
    Real.log (sparseK q : ℝ) ≤ Real.log ((25 * (C + 1) ^ 2) ^ 2) + 4 * Real.log L := by
  have hq₁ : (q : ℝ) + 1 ≤ (C + 1) * L := by linarith
  have h₁ : ((q : ℝ) + 1) * (24 * ((q : ℝ) + 1)) + 1 ≤ 25 * ((C + 1) * L) ^ 2 := by
    have hh := pow_le_pow_left₀ (show 0 ≤ (q : ℝ) + 1 by positivity) hq₁ 2
    have hx : 1 ≤ ((C + 1) * L) ^ 2 := by
      have hz : 1 ≤ (C + 1) * L := (show 1 ≤ (q : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) q]).trans hq₁
      exact one_le_pow₀ hz
    nlinarith only [hh, hx]
  have h₂ : (sparseK q : ℝ) ≤ (25 * (C + 1) ^ 2) ^ 2 * L ^ 4 := by
    unfold sparseK
    push_cast
    have hx := pow_le_pow_left₀ (show 0 ≤ ((q : ℝ) + 1) * (24 * ((q : ℝ) + 1)) + 1 by positivity) h₁ 2
    convert hx using 1
    ring
  have hpos : 0 < (sparseK q : ℝ) := by unfold sparseK; positivity
  have hlog := Real.log_le_log hpos h₂
  rw [Real.log_mul (by positivity : (25 * (C + 1) ^ 2) ^ 2 ≠ 0)
    (pow_ne_zero _ (zero_lt_one.trans_le hL).ne')] at hlog
  have hLp : Real.log (L ^ (4 : ℕ)) = 4 * Real.log L := by
    rw [Real.log_pow]
    norm_num
  rwa [hLp] at hlog

theorem sampling_time_extra_bounds {e C : ℝ} (he : 0 < e) (hC : 0 ≤ C) (H : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ m q : ℕ, (m : ℝ) ≤ samplingRoot L → (q : ℝ) ≤ C * L →
      initTime L (samplingThreshold L) m q H / samplingTime L ≤ 1 / 16 ∧
      2 / (e * L) * initExtra L (samplingThreshold L) (e / 100) m q H ≤ 1 / 16 := by
  let a := samplingRoot
  let K : ℝ := Real.log ((25 * (C + 1) ^ 2) ^ 2)
  have htimeLim : Tendsto (fun L : ℝ => 1 / a L ^ 15 + 4 * (Real.log L ^ (4 : ℕ) / a L) +
      (16 * C * H) * (1 / a L)) atTop (𝓝 0) := by
    have h := ((inv_samplingRoot_pow_zero 15 (by decide)).add (log_four_div_root_zero.const_mul 4)).add
      ((inv_samplingRoot_pow_zero 1 (by decide)).const_mul (16 * C * H))
    simpa only [a, pow_one, mul_zero, add_zero] using h
  have hlogInv : Tendsto (fun L : ℝ => (Real.log L)⁻¹) atTop (𝓝 0) :=
    Real.tendsto_log_atTop.inv_tendsto_atTop
  have hExtraLim : Tendsto (fun L : ℝ => (2 / e) * (1 / a L ^ 14) +
      (32 * C * H / e) * (K * ((Real.log L)⁻¹) ^ 2 + 4 * (Real.log L)⁻¹)) atTop (𝓝 0) := by
    have h := ((inv_samplingRoot_pow_zero 14 (by decide)).const_mul (2 / e)).add
      ((((hlogInv.pow 2).const_mul K).add (hlogInv.const_mul 4)).const_mul (32 * C * H / e))
    simpa only [a, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] using h
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    htimeLim.eventually (gt_mem_nhds (show (0 : ℝ) < 1/16 by norm_num)),
    hExtraLim.eventually (gt_mem_nhds (show (0 : ℝ) < 1/32 by norm_num))]
    with L hL hlog htime hExtra m q hm hq
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hb₀ := samplingRoot_ge_one hL
  let b := a L
  have hb : 0 < b := zero_lt_one.trans_le hb₀
  have hpow : b ^ 16 = L := samplingRoot_pow hL₀.le
  have hb₁₇ : b ^ 17 ≤ (samplingTime L : ℝ) := (samplingTime_bounds hL).1
  have hT : 0 < (samplingTime L : ℝ) := (pow_pos hb _).trans_le hb₁₇
  have hlog₀ : 0 < Real.log L := zero_lt_one.trans_le hlog
  obtain ⟨hτ, hτs⟩ := threshold_eq L
  have hs : Real.sqrt (samplingThreshold L) ≤ 1 := by
    rw [hτs]
    apply (div_le_iff₀ (sq_pos_of_pos hlog₀)).mpr
    simpa using (one_le_pow₀ hlog : 1 ≤ Real.log L ^ (2 : ℕ))
  have hm₂ := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) m) hm 2
  have hQ : (q : ℝ) * H ≤ C * L * H :=
    mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)
  have hTimeRaw : initTime L (samplingThreshold L) m q H ≤
      b ^ 2 + 4 * (Real.log L ^ (4 : ℕ)) * L + 16 * C * L * H := by
    unfold initTime
    rw [hτ]
    have hrate : 4 / (1 / Real.log L ^ (4 : ℕ)) = 4 * Real.log L ^ (4 : ℕ) := by
      field_simp [hlog₀.ne']
    rw [hrate]
    have hsq := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (q : ℝ) * H)
    rw [hτ] at hsq
    change (m : ℝ) ^ 2 ≤ b ^ 2 at hm₂
    nlinarith only [hm₂, hQ, hsq]
  have hTim : initTime L (samplingThreshold L) m q H / samplingTime L ≤
      1 / b ^ 15 + 4 * (Real.log L ^ (4 : ℕ) / b) + (16 * C * H) * (1 / b) := by
    calc
      _ ≤ (b ^ 2 + 4 * (Real.log L ^ (4 : ℕ)) * L + 16 * C * L * H) /
            (samplingTime L : ℝ) := div_le_div_of_nonneg_right hTimeRaw hT.le
      _ ≤ (b ^ 2 + 4 * (Real.log L ^ (4 : ℕ)) * L + 16 * C * L * H) / b ^ 17 :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hb _) hb₁₇
      _ = _ := by
        rw [← hpow]
        field_simp [hb.ne']
  have hK := sparseK_log_le hL hC hq
  have hK₀ : 0 ≤ Real.log (sparseK q : ℝ) := lnN_nonneg _
  have hExtraRaw : 2 / (e * L) * initExtra L (samplingThreshold L) (e / 100) m q H ≤
      (2 / e) * (1 / b ^ 14) + (32 * C * H / e) *
        (K * ((Real.log L)⁻¹) ^ 2 + 4 * (Real.log L)⁻¹) + 1/50 := by
    have hK' : (q : ℝ) * H * Real.log (sparseK q : ℝ) ≤
        C * L * H * (K + 4 * Real.log L) :=
      (mul_le_mul_of_nonneg_right hQ hK₀).trans
        (mul_le_mul_of_nonneg_left hK (by positivity))
    have hx : initExtra L (samplingThreshold L) (e / 100) m q H ≤
        b ^ 2 + (e / 100) * L + 16 * (1 / Real.log L ^ (2 : ℕ)) *
          (C * L * H * (K + 4 * Real.log L)) := by
      unfold initExtra
      rw [hτs]
      have hmul := mul_le_mul_of_nonneg_left hK' (show 0 ≤ 16 * (1 / Real.log L ^ (2 : ℕ)) by positivity)
      nlinarith only [hm₂, hmul]
    refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq ?_
    have hmain : (2 / (e * L)) * b ^ 2 = 2 / e * (1 / b ^ 14) := by
      rw [← hpow]
      field_simp [hb.ne', he.ne']
    calc
      _ = (2 / (e * L)) * b ^ 2 +
          ((2 / (e * L)) * ((e / 100) * L) +
            (2 / (e * L)) * (16 * (1 / Real.log L ^ (2 : ℕ)) *
                (C * L * H * (K + 4 * Real.log L)))) := by ring
      _ = _ := by
        rw [hmain]
        field_simp [he.ne', hL₀.ne', hlog₀.ne']
        ring
  exact ⟨hTim.trans htime.le, hExtraRaw.trans (by
    change 2 / e * (1 / b ^ (14 : ℕ)) + _ + 1 / 50 ≤ _
    linarith only [hExtra])⟩

end Erdos838.Tree
