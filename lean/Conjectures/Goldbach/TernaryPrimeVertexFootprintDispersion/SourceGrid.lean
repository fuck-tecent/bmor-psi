import Conjectures.Goldbach.TernaryPrimeVertexFootprintDispersion.SourceGaussianSmoothing

/- Three private grid proofs extracted from KcDeviationFirstPrimePlaceV2.
Original source SHA256: 8a1fa2ee01cb0c86500efc9eb814aa4b1a753881d32a5baf753ae35f9892092e.
Only their submission module context is new; the original proof bodies are retained. -/

namespace TernaryFootprintGrid

open Real Finset Filter KcDeviation KcFirstPrimePlace
open scoped BigOperators Classical

private lemma smooth_grid_interval_lower
    {N ϑ R σ Δ : ℝ} {n M : ℕ}
    (hN0 : 0 < N) (hϑ0 : 0 < ϑ)
    (hn_lo : N ≤ (n : ℝ)) (hn_hi : (n : ℝ) ≤ 2 * N)
    (hS_pos : 0 < singularSeriesS n) (hR_ge1 : 1 ≤ R) (hσ_pos : 0 < σ)
    (hRσ_eq : R * σ = ϑ * N / 64) (hexpR : Real.exp (-(R ^ 2) / 2) = ϑ / 64)
    (hΔ_pos : 0 < Δ) (hΔ_le : Δ ≤ ϑ * N) (hΔ_ge : (2 / 3 : ℝ) * ϑ * N ≤ Δ) (hMΔ : (M : ℝ) * Δ = 2 * N)
    (hR_le_2 : goldbachR n ≤ 2 * (n : ℝ) * singularSeriesS n)
    (hLower : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → k₂ ≤ M →
      |(∑ t ∈ Finset.range (n + 1),
          smoothBox σ ((k₁ : ℝ) * Δ) ((k₂ : ℝ) * Δ) (t : ℝ) * (primeWeight t * primeWeight (n - t))) -
        (∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ ((k₁ : ℝ) * Δ) ((k₂ : ℝ) * Δ) v) *
          singularSeriesS n| ≤ (1 / 8 : ℝ) * ϑ * (n : ℝ) * singularSeriesS n)
    {lo hi : ℝ} {lc rc : Bool} (hlo : 0 ≤ lo) (hlohi : lo ≤ hi) (hhi : hi ≤ (n : ℝ)) :
    -(24 * (n : ℝ) * singularSeriesS n * ϑ) ≤
      (∑ t ∈ Finset.range (n + 1),
        if ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
            (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))
        then primeWeight t * primeWeight (n - t) else 0) -
      (hi - lo) * singularSeriesS n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hN0 hn_lo
  have hhi_nn : 0 ≤ hi := hlo.trans hlohi
  have hww_nn : ∀ t : ℕ, 0 ≤ primeWeight t * primeWeight (n - t) := fun t => by
    unfold primeWeight; split_ifs <;> positivity
  let RI := ∑ t ∈ Finset.range (n + 1),
    if ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
        (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))
    then primeWeight t * primeWeight (n - t) else 0
  change -(24 * (n : ℝ) * singularSeriesS n * ϑ) ≤ RI - (hi - lo) * singularSeriesS n
  by_cases hshort : hi - lo ≤ 4 * Δ
  · have hRI_nn : 0 ≤ RI := Finset.sum_nonneg fun t _ => by
      by_cases hcond : ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
          (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))
      · simp only [hcond, ↓reduceIte]; exact hww_nn t
      · simp only [hcond, ↓reduceIte]; exact le_rfl
    have h4 : 4 * Δ ≤ 4 * (n : ℝ) * ϑ := by nlinarith only [hΔ_le, hn_lo, hϑ0]
    have hnϑ : 0 < (n : ℝ) * ϑ := mul_pos hn_pos hϑ0
    nlinarith only [hRI_nn, hshort, h4, hS_pos, hnϑ]
  · push Not at hshort
    let k₁ := Nat.floor (lo / Δ) + 2
    let k₂ := Nat.floor (hi / Δ) - 1
    have hfl_lo_le : (Nat.floor (lo / Δ) : ℝ) ≤ lo / Δ := Nat.floor_le (by positivity)
    have hfl_lo_gt : lo / Δ - 1 < (Nat.floor (lo / Δ) : ℝ) := Nat.sub_one_lt_floor _
    have hfl_hi_le : (Nat.floor (hi / Δ) : ℝ) ≤ hi / Δ := Nat.floor_le (by positivity)
    have hfl_hi_gt : hi / Δ - 1 < (Nat.floor (hi / Δ) : ℝ) := Nat.sub_one_lt_floor _
    have hfl_diff : Nat.floor (lo / Δ) + 3 ≤ Nat.floor (hi / Δ) := by
      have hlt : (Nat.floor (lo / Δ) : ℝ) + 3 < (Nat.floor (hi / Δ) : ℝ) := by
        have h1 : 4 < (hi - lo) / Δ := by rw [lt_div_iff₀ hΔ_pos]; linarith only [hshort]
        have h2 : lo / Δ + 4 < hi / Δ := by rw [sub_div] at h1; linarith only [h1]
        linarith only [hfl_lo_le, hfl_hi_gt, h2]
      have hnat : Nat.floor (lo / Δ) + 3 < Nat.floor (hi / Δ) := by exact_mod_cast hlt
      omega
    have hk12 : k₁ ≤ k₂ := by dsimp [k₁, k₂]; omega
    have hk2M : k₂ ≤ M := by
      have hhiM : hi / Δ ≤ (M : ℝ) := by rw [div_le_iff₀ hΔ_pos, hMΔ]; linarith only [hhi, hn_hi]
      have hflM : Nat.floor (hi / Δ) ≤ M := Nat.floor_le_of_le hhiM
      dsimp [k₂]; omega
    have hϑN : 0 ≤ ϑ * N := mul_nonneg hϑ0.le hN0.le
    have hRσ_nn : 0 ≤ R * σ := by rw [hRσ_eq]; positivity
    have ha_lo : lo + R * σ ≤ (k₁ : ℝ) * Δ - R * σ := by
      have h1 : lo + Δ < (k₁ : ℝ) * Δ := by
        dsimp [k₁]; push_cast
        have h2 := mul_lt_mul_of_pos_right hfl_lo_gt hΔ_pos
        have heq : (lo / Δ - 1) * Δ = lo - Δ := by rw [sub_mul, div_mul_cancel₀ lo hΔ_pos.ne', one_mul]
        linarith only [h2, heq]
      linarith only [h1, hRσ_eq, hΔ_ge, hϑN]
    have hb_hi : (k₂ : ℝ) * Δ + R * σ ≤ hi - R * σ := by
      have h1 : (k₂ : ℝ) * Δ ≤ hi - Δ := by
        dsimp [k₂]
        rw [Nat.cast_sub (by omega : 1 ≤ Nat.floor (hi / Δ)), Nat.cast_one]
        have h2 := mul_le_mul_of_nonneg_right hfl_hi_le hΔ_pos.le
        have heq : (hi / Δ) * Δ = hi := div_mul_cancel₀ hi hΔ_pos.ne'
        linarith only [h2, heq]
      linarith only [h1, hRσ_eq, hΔ_ge, hϑN]
    have hk_le : (k₁ : ℝ) * Δ ≤ (k₂ : ℝ) * Δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hk12) hΔ_pos.le
    have hbox_le : ∑ t ∈ Finset.range (n + 1), smoothBox σ ((k₁ : ℝ) * Δ) ((k₂ : ℝ) * Δ) (t : ℝ) *
          (primeWeight t * primeWeight (n - t)) ≤ RI + (ϑ / 64) * goldbachR n := by
      unfold goldbachR; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t _ => ?_
      by_cases hmem : ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
          (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))
      · simp only [hmem, and_self, ↓reduceIte]
        have h1 := smoothBox_le_one hσ_pos hk_le (t : ℝ)
        have hw := hww_nn t
        nlinarith only [h1, hw, hϑ0]
      · simp only [hmem, ↓reduceIte, zero_add]
        have hout : (t : ℝ) ≤ lo ∨ hi ≤ (t : ℝ) := by
          by_contra hc; push Not at hc
          apply hmem; constructor
          · cases lc <;> simp <;> linarith only [hc.1]
          · cases rc <;> simp <;> linarith only [hc.2]
        have hsb : smoothBox σ ((k₁ : ℝ) * Δ) ((k₂ : ℝ) * Δ) (t : ℝ) ≤ ϑ / 64 := by
          rcases hout with htl | htr
          · have h1 := smoothBox_le_outside_left hσ_pos hR_ge1 hk_le
              (by linarith only [htl, ha_lo, hRσ_nn] : (t : ℝ) ≤ (k₁ : ℝ) * Δ - R * σ)
            rw [hexpR] at h1; linarith only [h1, hϑ0]
          · have h1 := smoothBox_le_outside_right hσ_pos hR_ge1 hk_le
              (by linarith only [htr, hb_hi, hRσ_nn] : (k₂ : ℝ) * Δ + R * σ ≤ (t : ℝ))
            rw [hexpR] at h1; linarith only [h1, hϑ0]
        exact mul_le_mul_of_nonneg_right hsb (hww_nn t)
    have hint_ge : ((k₂ : ℝ) * Δ - (k₁ : ℝ) * Δ) * (1 - ϑ / 64) ≤
        ∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ ((k₁ : ℝ) * Δ) ((k₂ : ℝ) * Δ) v := by
      have hRσ_nn : 0 ≤ R * σ := by rw [hRσ_eq]; positivity
      have h0a : (0 : ℝ) + R * σ ≤ (k₁ : ℝ) * Δ := by linarith only [hlo, ha_lo, hRσ_nn]
      have hbn : (k₂ : ℝ) * Δ + R * σ ≤ (n : ℝ) := by linarith only [hhi, hb_hi, hRσ_nn]
      have h1 := integral_smoothBox_ge_inner hσ_pos hR_ge1 hk_le h0a hbn
      rwa [hexpR] at h1
    have hlen_ge : hi - lo - 4 * Δ ≤ (k₂ : ℝ) * Δ - (k₁ : ℝ) * Δ := by
      have hk1_le : (k₁ : ℝ) * Δ ≤ lo + 2 * Δ := by
        dsimp [k₁]; push_cast
        have h1 := mul_le_mul_of_nonneg_right hfl_lo_le hΔ_pos.le
        have heq : (lo / Δ) * Δ = lo := div_mul_cancel₀ lo hΔ_pos.ne'
        linarith only [h1, heq]
      have hk2_ge : hi - 2 * Δ ≤ (k₂ : ℝ) * Δ := by
        dsimp [k₂]
        rw [Nat.cast_sub (by omega : 1 ≤ Nat.floor (hi / Δ)), Nat.cast_one]
        have h1 := mul_lt_mul_of_pos_right hfl_hi_gt hΔ_pos
        have heq : (hi / Δ - 1) * Δ = hi - Δ := by rw [sub_mul, div_mul_cancel₀ hi hΔ_pos.ne', one_mul]
        linarith only [h1, heq]
      linarith only [hk1_le, hk2_ge]
    have hlen_le_n : (k₂ : ℝ) * Δ - (k₁ : ℝ) * Δ ≤ (n : ℝ) := by
      have hRσ_nn : 0 ≤ R * σ := by rw [hRσ_eq]; positivity
      linarith only [hlo, hhi, ha_lo, hb_hi, hRσ_nn]
    have hlow_box := (abs_le.mp (hLower k₁ k₂ hk12 hk2M)).1
    have h4Δ : 4 * Δ ≤ 4 * (n : ℝ) * ϑ := by nlinarith only [hΔ_le, hn_lo, hϑ0]
    let I := ∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ ((k₁ : ℝ) * Δ) ((k₂ : ℝ) * Δ) v
    have hϑnS : 0 < (n : ℝ) * singularSeriesS n * ϑ := by positivity
    have hstep1 : I * singularSeriesS n ≤ RI + (1 / 4 : ℝ) * ϑ * (n : ℝ) * singularSeriesS n := by
      dsimp only [I]
      have h1 : (ϑ / 64) * goldbachR n ≤ (1 / 32 : ℝ) * ϑ * (n : ℝ) * singularSeriesS n := by
        nlinarith only [hR_le_2, hϑ0]
      linarith only [hlow_box, hbox_le, h1, hϑnS]
    have hstep2 : ((k₂ : ℝ) * Δ - (k₁ : ℝ) * Δ) - (ϑ / 64) * (n : ℝ) ≤ I := by
      nlinarith only [hint_ge, hlen_le_n, hϑ0]
    have hstep3 : (hi - lo) - (4 + 1 / 64 : ℝ) * (n : ℝ) * ϑ ≤ I := by
      nlinarith only [hstep2, hlen_ge, h4Δ]
    have hstep4 : ((hi - lo) - (4 + 1 / 64 : ℝ) * (n : ℝ) * ϑ) * singularSeriesS n ≤ I * singularSeriesS n :=
      mul_le_mul_of_nonneg_right hstep3 hS_pos.le
    linarith only [hstep1, hstep4, hϑnS]

private lemma smooth_grid_interval_upper
    {N ϑ R σ Δ : ℝ} {n M : ℕ}
    (hN0 : 0 < N) (hϑ0 : 0 < ϑ)
    (hn_lo : N ≤ (n : ℝ)) (hn_hi : (n : ℝ) ≤ 2 * N)
    (hS_pos : 0 < singularSeriesS n) (hR_ge1 : 1 ≤ R) (hσ_pos : 0 < σ)
    (hRσ_eq : R * σ = ϑ * N / 64) (hexpR : Real.exp (-(R ^ 2) / 2) = ϑ / 64)
    (hΔ_pos : 0 < Δ) (hΔ_le : Δ ≤ ϑ * N) (hMΔ : (M : ℝ) * Δ = 2 * N)
    (hR_le_2 : goldbachR n ≤ 2 * (n : ℝ) * singularSeriesS n)
    (hUpper : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → k₂ ≤ M →
      |(∑ t ∈ Finset.range (n + 1),
          smoothBox σ ((k₁ : ℝ) * Δ - R * σ) ((k₂ : ℝ) * Δ + R * σ) (t : ℝ) *
            (primeWeight t * primeWeight (n - t))) -
        (∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ ((k₁ : ℝ) * Δ - R * σ) ((k₂ : ℝ) * Δ + R * σ) v) *
          singularSeriesS n| ≤ (1 / 8 : ℝ) * ϑ * (n : ℝ) * singularSeriesS n)
    {lo hi : ℝ} {lc rc : Bool} (hlo : 0 ≤ lo) (hlohi : lo ≤ hi) (hhi : hi ≤ (n : ℝ)) :
    (∑ t ∈ Finset.range (n + 1),
      if ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
          (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))
      then primeWeight t * primeWeight (n - t) else 0) -
      (hi - lo) * singularSeriesS n ≤ 24 * (n : ℝ) * singularSeriesS n * ϑ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hN0 hn_lo
  have hhi_nn : 0 ≤ hi := hlo.trans hlohi
  have hww_nn : ∀ t : ℕ, 0 ≤ primeWeight t * primeWeight (n - t) := fun t => by
    unfold primeWeight; split_ifs <;> positivity
  let RI := ∑ t ∈ Finset.range (n + 1),
    if ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
        (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))
    then primeWeight t * primeWeight (n - t) else 0
  change RI - (hi - lo) * singularSeriesS n ≤ 24 * (n : ℝ) * singularSeriesS n * ϑ
  let k₁ := Nat.floor (lo / Δ)
  let k₂ := min M (Nat.floor (hi / Δ) + 1)
  have hfl_lo_le : (k₁ : ℝ) ≤ lo / Δ := Nat.floor_le (by positivity)
  have hfl_lo_gt : lo / Δ - 1 < (k₁ : ℝ) := Nat.sub_one_lt_floor _
  have hfl_hi_le : (Nat.floor (hi / Δ) : ℝ) ≤ hi / Δ := Nat.floor_le (by positivity)
  have hfl_hi_gt : hi / Δ < (Nat.floor (hi / Δ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk1M : k₁ ≤ M := Nat.floor_le_of_le (by rw [div_le_iff₀ hΔ_pos, hMΔ]; linarith only [hlohi, hhi, hn_hi])
  have hk12 : k₁ ≤ k₂ := le_min hk1M (by
    have : Nat.floor (lo / Δ) ≤ Nat.floor (hi / Δ) := Nat.floor_mono (div_le_div_of_nonneg_right hlohi hΔ_pos.le)
    omega)
  have hk2M : k₂ ≤ M := min_le_left _ _
  have ha_le : (k₁ : ℝ) * Δ ≤ lo := by
    have h1 := mul_le_mul_of_nonneg_right hfl_lo_le hΔ_pos.le
    rwa [div_mul_cancel₀ lo hΔ_pos.ne'] at h1
  have hb_ge : hi ≤ (k₂ : ℝ) * Δ := by
    rcases le_total M (Nat.floor (hi / Δ) + 1) with hm | hm
    · rw [show k₂ = M by exact min_eq_left hm, hMΔ]; linarith only [hhi, hn_hi]
    · rw [show k₂ = Nat.floor (hi / Δ) + 1 by exact min_eq_right hm]
      push_cast
      have h1 := mul_lt_mul_of_pos_right hfl_hi_gt hΔ_pos
      rw [div_mul_cancel₀ hi hΔ_pos.ne'] at h1; linarith only [h1]
  have hk_le : (k₁ : ℝ) * Δ - R * σ ≤ (k₂ : ℝ) * Δ + R * σ := by
    have h1 : (k₁ : ℝ) * Δ ≤ (k₂ : ℝ) * Δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hk12) hΔ_pos.le
    have hRσ_nn : 0 ≤ R * σ := by rw [hRσ_eq]; positivity
    linarith only [h1, hRσ_nn]
  have hRI_le : RI ≤ ∑ t ∈ Finset.range (n + 1),
        smoothBox σ ((k₁ : ℝ) * Δ - R * σ) ((k₂ : ℝ) * Δ + R * σ) (t : ℝ) *
          (primeWeight t * primeWeight (n - t)) + (ϑ / 64) * goldbachR n := by
    unfold goldbachR; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    by_cases hmem : ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
        (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))
    · simp only [hmem, and_self, ↓reduceIte]
      have htl : lo ≤ (t : ℝ) := by cases lc <;> simp at hmem <;> linarith only [hmem.1]
      have htr : (t : ℝ) ≤ hi := by cases rc <;> simp at hmem <;> linarith only [hmem.2]
      have hge := smoothBox_ge_on_inner hσ_pos hR_ge1 (ha_le.trans htl) (htr.trans hb_ge)
      rw [hexpR] at hge
      have hw := hww_nn t
      nlinarith only [hge, hw]
    · simp only [hmem, ↓reduceIte]
      have hsb := smoothBox_nonneg hσ_pos hk_le (t : ℝ)
      have hw := hww_nn t
      nlinarith only [hsb, hw, hϑ0]
  have hint_le : ∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ ((k₁ : ℝ) * Δ - R * σ) ((k₂ : ℝ) * Δ + R * σ) v ≤
      ((k₂ : ℝ) * Δ + R * σ) - ((k₁ : ℝ) * Δ - R * σ) :=
    integral_smoothBox_le_len hσ_pos hk_le (Nat.cast_nonneg n)
  have hlen_le : (k₂ : ℝ) * Δ - (k₁ : ℝ) * Δ ≤ (hi - lo) + 2 * Δ := by
    have hk2_le : (k₂ : ℝ) * Δ ≤ hi + Δ := by
      have h1 : (k₂ : ℝ) ≤ (Nat.floor (hi / Δ) : ℝ) + 1 := by exact_mod_cast min_le_right M _
      have h1' : (k₂ : ℝ) ≤ hi / Δ + 1 := by linarith only [h1, hfl_hi_le]
      have h2 := mul_le_mul_of_nonneg_right h1' hΔ_pos.le
      have heq : (hi / Δ + 1) * Δ = hi + Δ := by rw [add_mul, div_mul_cancel₀ hi hΔ_pos.ne', one_mul]
      linarith only [h2, heq]
    have hk1_ge : lo - Δ ≤ (k₁ : ℝ) * Δ := by
      have h2 := mul_lt_mul_of_pos_right hfl_lo_gt hΔ_pos
      have heq : (lo / Δ - 1) * Δ = lo - Δ := by rw [sub_mul, div_mul_cancel₀ lo hΔ_pos.ne', one_mul]
      linarith only [h2, heq]
    linarith only [hk2_le, hk1_ge]
  have hup_box := (abs_le.mp (hUpper k₁ k₂ hk12 hk2M)).2
  have h2Δ : 2 * Δ ≤ 2 * (n : ℝ) * ϑ := by nlinarith only [hΔ_le, hn_lo, hϑ0]
  have h2Rσ : 2 * (R * σ) ≤ (n : ℝ) * ϑ := by rw [hRσ_eq]; nlinarith only [hn_lo, hϑ0]
  let I := ∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ ((k₁ : ℝ) * Δ - R * σ) ((k₂ : ℝ) * Δ + R * σ) v
  have hϑnS : 0 < (n : ℝ) * singularSeriesS n * ϑ := by positivity
  have hstep1 : RI ≤ I * singularSeriesS n + (1 / 4 : ℝ) * ϑ * (n : ℝ) * singularSeriesS n := by
    dsimp only [I]
    have h1 : (ϑ / 64) * goldbachR n ≤ (1 / 32 : ℝ) * ϑ * (n : ℝ) * singularSeriesS n := by
      nlinarith only [hR_le_2, hϑ0]
    linarith only [hup_box, hRI_le, h1, hϑnS]
  have hstep2 : I ≤ (hi - lo) + 3 * (n : ℝ) * ϑ := by
    linarith only [hint_le, hlen_le, h2Δ, h2Rσ]
  have hstep3 : I * singularSeriesS n ≤ ((hi - lo) + 3 * (n : ℝ) * ϑ) * singularSeriesS n :=
    mul_le_mul_of_nonneg_right hstep2 hS_pos.le
  linarith only [hstep1, hstep3, hϑnS]

private lemma smooth_grid_controls_all_intervals
    {N ϑ : ℝ} {n : ℕ} (hN : 3 ≤ N) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ ≤ 1)
    (hn_lo : N ≤ (n : ℝ)) (hn_hi : (n : ℝ) ≤ 2 * N)
    (M : ℕ) (hM_def : M = Nat.ceil (2 / ϑ))
    (hR_total :
      |(∑ t ∈ Finset.range (n + 1),
          smoothBox (ϑ * N / (64 * Real.sqrt (2 * Real.log (64 / ϑ))))
            (-(Real.sqrt (2 * Real.log (64 / ϑ)) * (ϑ * N / (64 * Real.sqrt (2 * Real.log (64 / ϑ))))))
            (2 * N + Real.sqrt (2 * Real.log (64 / ϑ)) * (ϑ * N / (64 * Real.sqrt (2 * Real.log (64 / ϑ))))) (t : ℝ) *
            (primeWeight t * primeWeight (n - t))) -
        (∫ v in (0 : ℝ)..(n : ℝ),
          smoothBox (ϑ * N / (64 * Real.sqrt (2 * Real.log (64 / ϑ))))
            (-(Real.sqrt (2 * Real.log (64 / ϑ)) * (ϑ * N / (64 * Real.sqrt (2 * Real.log (64 / ϑ))))))
            (2 * N + Real.sqrt (2 * Real.log (64 / ϑ)) * (ϑ * N / (64 * Real.sqrt (2 * Real.log (64 / ϑ))))) v) *
          singularSeriesS n| ≤ (1 / 8 : ℝ) * ϑ * (n : ℝ) * singularSeriesS n)
    (hUpper : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → k₂ ≤ M →
      let Δ := 2 * N / (M : ℝ)
      let R := Real.sqrt (2 * Real.log (64 / ϑ))
      let σ := ϑ * N / (64 * R)
      |(∑ t ∈ Finset.range (n + 1),
          smoothBox σ ((k₁ : ℝ) * Δ - R * σ) ((k₂ : ℝ) * Δ + R * σ) (t : ℝ) *
            (primeWeight t * primeWeight (n - t))) -
        (∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ ((k₁ : ℝ) * Δ - R * σ) ((k₂ : ℝ) * Δ + R * σ) v) *
          singularSeriesS n| ≤ (1 / 8 : ℝ) * ϑ * (n : ℝ) * singularSeriesS n)
    (hLower : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → k₂ ≤ M →
      let Δ := 2 * N / (M : ℝ)
      let R := Real.sqrt (2 * Real.log (64 / ϑ))
      let σ := ϑ * N / (64 * R)
      |(∑ t ∈ Finset.range (n + 1),
          smoothBox σ ((k₁ : ℝ) * Δ) ((k₂ : ℝ) * Δ) (t : ℝ) * (primeWeight t * primeWeight (n - t))) -
        (∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ ((k₁ : ℝ) * Δ) ((k₂ : ℝ) * Δ) v) *
          singularSeriesS n| ≤ (1 / 8 : ℝ) * ϑ * (n : ℝ) * singularSeriesS n)
    {lo hi : ℝ} {lc rc : Bool} (hlo : 0 ≤ lo) (hlohi : lo ≤ hi) (hhi : hi ≤ (n : ℝ)) :
    |(∑ t ∈ Finset.range (n + 1),
        if ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
            (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))
        then primeWeight t * primeWeight (n - t) else 0) -
      (hi - lo) * singularSeriesS n| ≤ 24 * (n : ℝ) * singularSeriesS n * ϑ := by
  let R := Real.sqrt (2 * Real.log (64 / ϑ))
  let σ := ϑ * N / (64 * R)
  let Δ := 2 * N / (M : ℝ)
  have hN0 : 0 < N := by linarith only [hN]
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hN0 hn_lo
  have hS1 : 1 ≤ singularSeriesS n := singularSeriesS_ge_one n
  have hS_pos : 0 < singularSeriesS n := by linarith only [hS1]
  have h2ϑ_ge2 : (2 : ℝ) ≤ 2 / ϑ := by rw [le_div_iff₀ hϑ0]; linarith only [hϑ1]
  have hR_ge1 : 1 ≤ R := by
    have h64 : (2 : ℝ) ≤ 64 / ϑ := by linarith only [h2ϑ_ge2, show (2 : ℝ) / ϑ ≤ 64 / ϑ by gcongr; norm_num]
    have hlg : (1 / 2 : ℝ) ≤ Real.log (64 / ϑ) := by
      linarith only [Real.log_two_gt_d9, Real.log_le_log (by norm_num) h64]
    rw [Real.le_sqrt (by norm_num) (by linarith only [hlg])]; linarith only [hlg]
  have hR_pos : 0 < R := by linarith only [hR_ge1]
  have hσ_pos : 0 < σ := by dsimp only [σ]; positivity
  have hRσ_eq : R * σ = ϑ * N / 64 := by dsimp only [σ]; field_simp [hR_pos.ne']
  have hexpR : Real.exp (-(R ^ 2) / 2) = ϑ / 64 := by
    have hlg_pos : 0 ≤ 2 * Real.log (64 / ϑ) := by
      have h64 : (1 : ℝ) ≤ 64 / ϑ := by rw [one_le_div hϑ0]; linarith only [hϑ1]
      exact mul_nonneg (by norm_num) (Real.log_nonneg h64)
    have hsq : R ^ 2 = 2 * Real.log (64 / ϑ) := Real.sq_sqrt hlg_pos
    rw [hsq, show -(2 * Real.log (64 / ϑ)) / 2 = Real.log (ϑ / 64) by
      rw [Real.log_div hϑ0.ne' (by norm_num), Real.log_div (by norm_num) hϑ0.ne']; ring]
    exact Real.exp_log (by positivity)
  have hM_ge : 2 / ϑ ≤ (M : ℝ) := by rw [hM_def]; exact Nat.le_ceil _
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hM_ge
  have hM_le : (M : ℝ) ≤ 3 / ϑ := by
    rw [hM_def]
    have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 / ϑ)
    have h1 : (1 : ℝ) ≤ 1 / ϑ := by rw [one_le_div hϑ0]; exact hϑ1
    have hadd : 2 / ϑ + 1 / ϑ = 3 / ϑ := by ring
    linarith only [hlt, h1, hadd]
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  have hΔ_le : Δ ≤ ϑ * N := by
    dsimp only [Δ]; rw [div_le_iff₀ hM_pos]
    have h1 := mul_le_mul_of_nonneg_left hM_ge (show 0 ≤ ϑ * N by positivity)
    have heq : ϑ * N * (2 / ϑ) = 2 * N := by field_simp [hϑ0.ne']
    linarith only [h1, heq]
  have hΔ_ge : (2 / 3 : ℝ) * ϑ * N ≤ Δ := by
    dsimp only [Δ]; rw [le_div_iff₀ hM_pos]
    have h1 := mul_le_mul_of_nonneg_left hM_le (show 0 ≤ (2 / 3 : ℝ) * ϑ * N by positivity)
    have heq : (2 / 3 : ℝ) * ϑ * N * (3 / ϑ) = 2 * N := by field_simp [hϑ0.ne']
    linarith only [h1, heq]
  have hMΔ : (M : ℝ) * Δ = 2 * N := by dsimp only [Δ]; field_simp [hM_pos.ne']
  have hww_nn : ∀ t : ℕ, 0 ≤ primeWeight t * primeWeight (n - t) := fun t => by
    unfold primeWeight; split_ifs <;> positivity
  have hR_le_2 : goldbachR n ≤ 2 * (n : ℝ) * singularSeriesS n := by
    have hsum_le : (1 - ϑ / 64) * goldbachR n ≤
        ∑ t ∈ Finset.range (n + 1), smoothBox σ (0 - R * σ) (2 * N + R * σ) (t : ℝ) *
          (primeWeight t * primeWeight (n - t)) := by
      unfold goldbachR; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht => ?_
      have ht_le : (t : ℝ) ≤ 2 * N := by
        have : t ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        exact (by exact_mod_cast this : (t : ℝ) ≤ (n : ℝ)).trans hn_hi
      have hge := smoothBox_ge_on_inner hσ_pos hR_ge1 (Nat.cast_nonneg t) ht_le
      rw [hexpR] at hge
      exact mul_le_mul_of_nonneg_right hge (hww_nn t)
    have hint_le : ∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ (-(R * σ)) (2 * N + R * σ) v ≤ (n : ℝ) := by
      have hab : -(R * σ) ≤ 2 * N + R * σ := by linarith only [hN0, show 0 ≤ R * σ by rw [hRσ_eq]; positivity]
      calc ∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ (-(R * σ)) (2 * N + R * σ) v
          ≤ ∫ _v in (0 : ℝ)..(n : ℝ), (1 : ℝ) :=
            intervalIntegral.integral_mono_on (Nat.cast_nonneg n)
              ((smoothBox_continuous hσ_pos).intervalIntegrable _ _) intervalIntegrable_const
              (fun v _ => smoothBox_le_one hσ_pos hab v)
        _ = (n : ℝ) := by simp
    have hupper_tot : ∑ t ∈ Finset.range (n + 1), smoothBox σ (-(R * σ)) (2 * N + R * σ) (t : ℝ) *
          (primeWeight t * primeWeight (n - t)) ≤
        (n : ℝ) * singularSeriesS n + (1 / 8 : ℝ) * ϑ * (n : ℝ) * singularSeriesS n := by
      have h1 := (abs_le.mp hR_total).2
      nlinarith only [h1, hint_le, hS_pos]
    have h0sub : (0 : ℝ) - R * σ = -(R * σ) := by ring
    rw [h0sub] at hsum_le
    have hR_nn : 0 ≤ goldbachR n := by unfold goldbachR; exact Finset.sum_nonneg fun t _ => hww_nn t
    have hns_pos : 0 < (n : ℝ) * singularSeriesS n := mul_pos hn_pos hS_pos
    nlinarith only [hsum_le, hupper_tot, hϑ1, hR_nn, hns_pos]
  rw [abs_le]
  exact ⟨smooth_grid_interval_lower hN0 hϑ0 hn_lo hn_hi hS_pos hR_ge1 hσ_pos hRσ_eq hexpR
      hΔ_pos hΔ_le hΔ_ge hMΔ hR_le_2 hLower hlo hlohi hhi,
    smooth_grid_interval_upper hN0 hϑ0 hn_lo hn_hi hS_pos hR_ge1 hσ_pos hRσ_eq hexpR
      hΔ_pos hΔ_le hMΔ hR_le_2 hUpper hlo hlohi hhi⟩


lemma footprint_grid_controls_all_intervals
    {N ϑ : ℝ} {n : ℕ} (hN : 3 ≤ N) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ ≤ 1)
    (hn_lo : N ≤ (n : ℝ)) (hn_hi : (n : ℝ) ≤ 2 * N)
    (M : ℕ) (hM_def : M = Nat.ceil (2 / ϑ))
    (hR_total :
      |(∑ t ∈ Finset.range (n + 1),
          smoothBox (ϑ * N / (64 * Real.sqrt (2 * Real.log (64 / ϑ))))
            (-(Real.sqrt (2 * Real.log (64 / ϑ)) * (ϑ * N / (64 * Real.sqrt (2 * Real.log (64 / ϑ))))))
            (2 * N + Real.sqrt (2 * Real.log (64 / ϑ)) * (ϑ * N / (64 * Real.sqrt (2 * Real.log (64 / ϑ))))) (t : ℝ) *
            (primeWeight t * primeWeight (n - t))) -
        (∫ v in (0 : ℝ)..(n : ℝ),
          smoothBox (ϑ * N / (64 * Real.sqrt (2 * Real.log (64 / ϑ))))
            (-(Real.sqrt (2 * Real.log (64 / ϑ)) * (ϑ * N / (64 * Real.sqrt (2 * Real.log (64 / ϑ))))))
            (2 * N + Real.sqrt (2 * Real.log (64 / ϑ)) * (ϑ * N / (64 * Real.sqrt (2 * Real.log (64 / ϑ))))) v) *
          singularSeriesS n| ≤ (1 / 8 : ℝ) * ϑ * (n : ℝ) * singularSeriesS n)
    (hUpper : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → k₂ ≤ M →
      let Δ := 2 * N / (M : ℝ)
      let R := Real.sqrt (2 * Real.log (64 / ϑ))
      let σ := ϑ * N / (64 * R)
      |(∑ t ∈ Finset.range (n + 1),
          smoothBox σ ((k₁ : ℝ) * Δ - R * σ) ((k₂ : ℝ) * Δ + R * σ) (t : ℝ) *
            (primeWeight t * primeWeight (n - t))) -
        (∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ ((k₁ : ℝ) * Δ - R * σ) ((k₂ : ℝ) * Δ + R * σ) v) *
          singularSeriesS n| ≤ (1 / 8 : ℝ) * ϑ * (n : ℝ) * singularSeriesS n)
    (hLower : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → k₂ ≤ M →
      let Δ := 2 * N / (M : ℝ)
      let R := Real.sqrt (2 * Real.log (64 / ϑ))
      let σ := ϑ * N / (64 * R)
      |(∑ t ∈ Finset.range (n + 1),
          smoothBox σ ((k₁ : ℝ) * Δ) ((k₂ : ℝ) * Δ) (t : ℝ) * (primeWeight t * primeWeight (n - t))) -
        (∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ ((k₁ : ℝ) * Δ) ((k₂ : ℝ) * Δ) v) *
          singularSeriesS n| ≤ (1 / 8 : ℝ) * ϑ * (n : ℝ) * singularSeriesS n)
    {lo hi : ℝ} {lc rc : Bool} (hlo : 0 ≤ lo) (hlohi : lo ≤ hi) (hhi : hi ≤ (n : ℝ)) :
    |(∑ t ∈ Finset.range (n + 1),
        if ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
            (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))
        then primeWeight t * primeWeight (n - t) else 0) -
      (hi - lo) * singularSeriesS n| ≤ 24 * (n : ℝ) * singularSeriesS n * ϑ := by
  exact smooth_grid_controls_all_intervals hN hϑ0 hϑ1 hn_lo hn_hi M hM_def
    hR_total hUpper hLower hlo hlohi hhi

end TernaryFootprintGrid
