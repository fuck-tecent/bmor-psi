import Conjectures.Erdos.P838.SelectAsymptotic

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology
namespace Erdos838.Tree

theorem sampling_risk_eventually {M e : ℝ} (hM : 0 < M) (he : 0 < e) :
    ∀ᶠ L : ℝ in atTop, ∀ m : ℕ, (m : ℝ) ≤ samplingRoot L →
      (samplingTime L : ℝ) *
        risk (M / L) (e * L) L m (samplingTime L) (samplingYoung L) ≤
        Real.exp (-2 * ((M / L) * (e * L))) / 8 := by
  let f := fun L : ℝ => 16 * M ^ 2 * (1 / samplingRoot L ^ 5) +
    8 * M ^ 2 * (1 / samplingRoot L ^ 6) +
    (100 * Real.exp (2 * M)) * (L ^ (4 : ℕ) * Real.exp (-(6 * e) * L))
  have hLim : Tendsto f atTop (𝓝 0) := by
    have h₁ := (inv_samplingRoot_pow_zero 5 (by decide)).const_mul (16 * M ^ 2)
    have h₂ := (inv_samplingRoot_pow_zero 6 (by decide)).const_mul (8 * M ^ 2)
    have h₃' := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 (6 * e) (by positivity)
    have h₃ := h₃'.const_mul (100 * Real.exp (2 * M))
    simpa only [f, Real.rpow_ofNat, mul_zero, add_zero] using (h₁.add h₂).add h₃
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hLim.eventually (gt_mem_nhds (show 0 < Real.exp (-2 * (e * M)) / 8 by positivity))]
    with L hL hLm m hm
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let b := samplingRoot L
  let T : ℝ := (samplingTime L : ℝ)
  let u := samplingYoung L
  have hb : 0 < b := zero_lt_one.trans_le (samplingRoot_ge_one hL)
  have hb₁ : 1 ≤ b := samplingRoot_ge_one hL
  have hT₀ : 0 ≤ T := Nat.cast_nonneg _
  have hT : T ≤ 2 * b ^ 17 := (samplingTime_bounds hL).2
  have hu : u = 1 / b ^ (8 : ℕ) := rfl
  have hu₀ : 0 < u := by rw [hu]; positivity
  have hLb : L = b ^ 16 := (samplingRoot_pow hL₀.le).symm
  have hTerm1 : 4 * (M / L) ^ 2 * (m : ℝ) * T ^ 2 * u ≤
      16 * M ^ 2 * (1 / b ^ 5) := by
    have hT₂ := pow_le_pow_left₀ hT₀ hT 2
    calc
      _ ≤ 4 * (M / L) ^ 2 * b * (2 * b ^ 17) ^ 2 * u := by
        gcongr
      _ = _ := by
        rw [hu, hLb]
        field_simp [hb.ne']
        ring
  have hTerm2 : 4 * (M / L) ^ 2 * (m : ℝ) * T / u ≤
      8 * M ^ 2 * (1 / b ^ 6) := by
    calc
      _ ≤ 4 * (M / L) ^ 2 * b * (2 * b ^ 17) / u := by gcongr
      _ = _ := by
        rw [hu, hLb]
        field_simp [hb.ne']
        ring
  have hfac : 2 * (m : ℝ) * T + 1 ≤ 5 * b ^ 18 := by
    have h := mul_le_mul hm hT hT₀ hb.le
    have hb₁₈ : 1 ≤ b ^ (18 : ℕ) := one_le_pow₀ hb₁
    nlinarith only [h, hb₁₈]
  have hPoly : T * (2 * (m : ℝ) * T + 1) ^ 2 * (m : ℝ) ^ 2 ≤ 50 * L ^ 4 := by
    have h0 : 0 ≤ 2 * (m : ℝ) * T + 1 := by positivity
    calc
      _ ≤ (2 * b ^ 17) * (5 * b ^ 18) ^ 2 * b ^ 2 := by gcongr
      _ = 50 * b ^ 55 := by ring
      _ ≤ 50 * b ^ 64 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb₁ (by decide)) (by norm_num)
      _ = _ := by rw [hLb]; ring
  have hLeak : leak (M / L) (e * L) L = 2 * Real.exp (2 * M) * Real.exp (-(6 * e) * L) := by
    unfold leak
    rw [show -6 * (e * L) + 2 * (M / L) * L = 2 * M + -(6 * e) * L by
      field_simp [hL₀.ne']; ring, Real.exp_add]
    ring
  have hTerm3 : T * (2 * (m : ℝ) * T + 1) ^ 2 * (m : ℝ) ^ 2 * leak (M / L) (e * L) L ≤
      100 * Real.exp (2 * M) * (L ^ (4 : ℕ) * Real.exp (-(6 * e) * L)) := by
    rw [hLeak]
    calc
      _ ≤ (50 * L ^ 4) * (2 * Real.exp (2 * M) * Real.exp (-(6 * e) * L)) :=
        mul_le_mul_of_nonneg_right hPoly (by positivity)
      _ = _ := by ring
  have hAll : T * risk (M / L) (e * L) L m (samplingTime L) u ≤ f L := by
    change T * (2 * (M / L)^2 * (2 * (m : ℝ) * T * u + 2 * m / u) +
      (2 * (m : ℝ) * T + 1)^2 * ((m : ℝ)^2 * leak (M / L) (e * L) L)) ≤ f L
    have hF : f L = 16 * M ^ 2 * (1 / b ^ 5) + 8 * M ^ 2 * (1 / b ^ 6) +
      100 * Real.exp (2 * M) * (L ^ (4 : ℕ) * Real.exp (-(6 * e) * L)) := rfl
    rw [hF]
    have heq : T * (2 * (M / L)^2 * (2 * (m : ℝ) * T * u + 2 * m / u) +
        (2 * (m : ℝ) * T + 1)^2 * ((m : ℝ)^2 * leak (M / L) (e * L) L)) =
        4 * (M / L)^2 * (m : ℝ) * T^2 * u + 4 * (M / L)^2 * (m : ℝ) * T / u +
        T * (2 * (m : ℝ) * T + 1)^2 * (m : ℝ)^2 * leak (M / L) (e * L) L := by ring
    rw [heq]
    exact add_le_add (add_le_add hTerm1 hTerm2) hTerm3
  have heq : (M / L) * (e * L) = e * M := by field_simp [hL₀.ne']
  rw [heq]
  exact hAll.trans hLm.le

end Erdos838.Tree
