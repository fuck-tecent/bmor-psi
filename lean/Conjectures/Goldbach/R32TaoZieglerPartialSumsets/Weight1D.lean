import Conjectures.Goldbach.R32TaoZieglerPartialSumsets.HarmonicSquarefree

open Finset BigOperators

namespace TZPS

noncomputable def wt1 (W : ℕ) (A : ℝ) (R : ℕ) (d : ℕ) : ℝ :=
  if 1 ≤ d ∧ (d : ℝ) ≤ (R : ℝ) ^ (1 / 4 : ℝ) ∧ Squarefree d ∧ Nat.Coprime d W then
    1 / (1 + A * (Real.log (d : ℝ) / Real.log (R : ℝ)))
  else 0

private lemma wt1_of_pos {W R d : ℕ} {A : ℝ}
    (h : 1 ≤ d ∧ (d : ℝ) ≤ (R : ℝ) ^ (1 / 4 : ℝ) ∧ Squarefree d ∧ Nat.Coprime d W) :
    wt1 W A R d = 1 / (1 + A * (Real.log (d : ℝ) / Real.log (R : ℝ))) := by
  unfold wt1
  split_ifs with hc
  · rfl
  · exact absurd h hc

private lemma wt1_of_neg {W R d : ℕ} {A : ℝ}
    (h : ¬ (1 ≤ d ∧ (d : ℝ) ≤ (R : ℝ) ^ (1 / 4 : ℝ) ∧ Squarefree d ∧ Nat.Coprime d W)) :
    wt1 W A R d = 0 := by
  unfold wt1
  split_ifs with hc
  · exact absurd hc h
  · rfl

lemma wt1_nonneg {W R d : ℕ} {A : ℝ} (hA : 0 ≤ A) (hR : 2 ≤ R) : 0 ≤ wt1 W A R d := by
  unfold wt1
  split_ifs with h
  · have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
    have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast h.1)
    positivity
  · exact le_rfl

lemma wt1_le_one {W R d : ℕ} {A : ℝ} (hA : 0 ≤ A) (hR : 2 ≤ R) : wt1 W A R d ≤ 1 := by
  unfold wt1
  split_ifs with h
  · have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
    have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast h.1)
    have hnn : 0 ≤ A * (Real.log (d : ℝ) / Real.log (R : ℝ)) := by positivity
    rw [div_le_one (by linarith)]; linarith
  · exact zero_le_one

lemma wt1_eq_zero_of_gt {W R d : ℕ} {A : ℝ} (hR : 1 ≤ R) (hgt : R < d) : wt1 W A R d = 0 := by
  refine wt1_of_neg fun h => ?_
  have h1 : (R : ℝ) ^ (1 / 4 : ℝ) ≤ (R : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hR) (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have h2 : (R : ℝ) < (d : ℝ) := by exact_mod_cast hgt
  linarith [h.2.1]

lemma wt1_mul_le {W R a b : ℕ} {A : ℝ} (hA : 0 ≤ A) (hR : 2 ≤ R) :
    wt1 W A R (a * b) ≤ wt1 W A R a := by
  by_cases h : 1 ≤ a * b ∧ ((a * b : ℕ) : ℝ) ≤ (R : ℝ) ^ (1 / 4 : ℝ) ∧ Squarefree (a * b) ∧ Nat.Coprime (a * b) W
  · have ha1 : 1 ≤ a := by
      by_contra h0; have ha0 : a = 0 := by omega
      subst ha0; simp at h
    have hb1 : 1 ≤ b := by
      by_contra h0; have hb0 : b = 0 := by omega
      subst hb0; simp at h
    have hale : a ≤ a * b := Nat.le_mul_of_pos_right a hb1
    have ha_cond : 1 ≤ a ∧ (a : ℝ) ≤ (R : ℝ) ^ (1 / 4 : ℝ) ∧ Squarefree a ∧ Nat.Coprime a W :=
      ⟨ha1, (by exact_mod_cast hale : (a : ℝ) ≤ ((a * b : ℕ) : ℝ)).trans h.2.1,
        squarefree_of_dvd h.2.2.1 (dvd_mul_right a b), h.2.2.2.coprime_dvd_left (dvd_mul_right a b)⟩
    rw [wt1_of_pos h, wt1_of_pos ha_cond]
    have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
    have hloga : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by exact_mod_cast ha1)
    have hlog_le : Real.log (a : ℝ) ≤ Real.log ((a * b : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast ha1) (by exact_mod_cast hale)
    have hden_pos : 0 < 1 + A * (Real.log (a : ℝ) / Real.log (R : ℝ)) := by positivity
    refine div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) hden_pos ?_
    have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_le hlogR.le) hA
    linarith
  · rw [wt1_of_neg h]
    exact wt1_nonneg hA hR

noncomputable def I1 (W : ℕ) (A : ℝ) (R : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 R, (wt1 W A R d) ^ 2 / (d.totient : ℝ)

noncomputable def J1 (W : ℕ) (A : ℝ) (R : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 R, wt1 W A R d / (d.totient : ℝ)

noncomputable def M1 (W : ℕ) (A : ℝ) (R : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 R, (Real.log (d : ℝ) / Real.log (R : ℝ)) * (wt1 W A R d) ^ 2 / (d.totient : ℝ)

lemma M1_le_J1_div_A {W R : ℕ} {A : ℝ} (hA : 0 < A) (hR : 2 ≤ R) :
    M1 W A R ≤ J1 W A R / A := by
  unfold M1 J1
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_le_sum fun d hd => ?_
  rw [← div_eq_mul_inv]
  have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
  have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
  have hphi_pos : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd1
  by_cases hc : 1 ≤ d ∧ (d : ℝ) ≤ (R : ℝ) ^ (1 / 4 : ℝ) ∧ Squarefree d ∧ Nat.Coprime d W
  · have hwt : wt1 W A R d = 1 / (1 + A * (Real.log (d : ℝ) / Real.log (R : ℝ))) := wt1_of_pos hc
    have hden_pos : 0 < 1 + A * (Real.log (d : ℝ) / Real.log (R : ℝ)) := by positivity
    have h1 : (Real.log (d : ℝ) / Real.log (R : ℝ)) * (wt1 W A R d) ≤ 1 / A := by
      rw [hwt, mul_one_div, div_le_div_iff₀ hden_pos hA]
      linarith
    have h2 : (Real.log (d : ℝ) / Real.log (R : ℝ)) * (wt1 W A R d) ^ 2 ≤ wt1 W A R d / A := by
      have hm := mul_le_mul_of_nonneg_right h1 (wt1_nonneg (W := W) (d := d) hA.le hR)
      have hre1 : (Real.log (d : ℝ) / Real.log (R : ℝ)) * wt1 W A R d * wt1 W A R d =
          (Real.log (d : ℝ) / Real.log (R : ℝ)) * (wt1 W A R d) ^ 2 := by ring
      have hre2 : 1 / A * wt1 W A R d = wt1 W A R d / A := by ring
      linarith only [hm, hre1, hre2]
    have h3 := div_le_div_of_nonneg_right h2 hphi_pos.le
    have hre : wt1 W A R d / A / (d.totient : ℝ) = wt1 W A R d / (d.totient : ℝ) / A := by ring
    exact h3.trans_eq hre
  · rw [wt1_of_neg hc]; simp

private lemma wt1_telescoping_sums {A : ℝ} (hA : 100 ≤ A) (Q : ℕ) (hQ_ge : 100 * A ≤ (Q : ℝ)) :
    let Δ : ℝ := 1 / (4 * (Q : ℝ))
    let t : ℕ → ℝ := fun j => (j : ℝ) * Δ
    (∀ j : ℕ, 1 + A * t (j + 1) ≤ (401 / 400 : ℝ) * (1 + A * t j)) ∧
    (∑ j ∈ Finset.range Q, Δ / ((1 + A * t j) * (1 + A * t (j + 1)))) =
      (1 / A) * (1 - 1 / (1 + A / 4)) ∧
    (400 / 401 : ℝ) * (Real.log (1 + A / 4) / A) ≤ ∑ j ∈ Finset.range Q, Δ / (1 + A * t (j + 1)) ∧
    (∑ j ∈ Finset.range Q, Δ / (1 + A * t j)) ≤ (401 / 400 : ℝ) * (Real.log (1 + A / 4) / A) := by
  intro Δ t
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by linarith
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  have hAΔ : A * Δ ≤ 1 / 400 := by
    dsimp only [Δ]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have htQ : t Q = 1 / 4 := by
    dsimp only [t, Δ]; field_simp [hQ_pos.ne']
  have hratio_step : ∀ j : ℕ, 1 + A * t (j + 1) ≤ (401 / 400 : ℝ) * (1 + A * t j) := by
    intro j
    have htd : t (j + 1) = t j + Δ := by dsimp only [t]; push_cast; ring
    have hnn : 0 ≤ A * t j := by dsimp only [t]; positivity
    rw [htd]; nlinarith only [hAΔ, hnn]
  have htel_I : (∑ j ∈ Finset.range Q, Δ / ((1 + A * t j) * (1 + A * t (j + 1)))) =
      (1 / A) * (1 - 1 / (1 + A / 4)) := by
    have hpt : ∀ j : ℕ, Δ / ((1 + A * t j) * (1 + A * t (j + 1))) =
        (1 / A) * (1 / (1 + A * t j) - 1 / (1 + A * t (j + 1))) := by
      intro j
      have h1 : 0 < 1 + A * t j := by dsimp only [t]; positivity
      have h2 : 0 < 1 + A * t (j + 1) := by dsimp only [t]; positivity
      have htd : t (j + 1) - t j = Δ := by dsimp only [t]; push_cast; ring
      field_simp [h1.ne', h2.ne', (by linarith : A ≠ 0)]
      rw [← htd]; ring
    simp_rw [hpt]
    rw [← Finset.mul_sum, Finset.sum_range_sub' (fun j => 1 / (1 + A * t j)) Q]
    simp only [t, Nat.cast_zero, zero_mul, mul_zero, add_zero, div_one]
    rw [show (Q : ℝ) * Δ = 1 / 4 from htQ]
    ring
  have hlog_tel : (∑ j ∈ Finset.range Q, (Real.log (1 + A * t (j + 1)) - Real.log (1 + A * t j))) =
      Real.log (1 + A / 4) := by
    rw [Finset.sum_range_sub (fun j => Real.log (1 + A * t j)) Q]
    simp only [t, Nat.cast_zero, zero_mul, mul_zero, add_zero, Real.log_one, sub_zero]
    rw [show (Q : ℝ) * Δ = 1 / 4 from htQ]; ring_nf
  have htel_J_lo : (400 / 401 : ℝ) * (Real.log (1 + A / 4) / A) ≤ ∑ j ∈ Finset.range Q, Δ / (1 + A * t (j + 1)) := by
    have hpt : ∀ j ∈ Finset.range Q,
        (400 / 401 : ℝ) * ((Real.log (1 + A * t (j + 1)) - Real.log (1 + A * t j)) / A) ≤
        Δ / (1 + A * t (j + 1)) := by
      intro j _
      have h1 : 0 < 1 + A * t j := by dsimp only [t]; positivity
      have h2 : 0 < 1 + A * t (j + 1) := by dsimp only [t]; positivity
      have htd : t (j + 1) = t j + Δ := by dsimp only [t]; push_cast; ring
      have hdiv : (1 + A * t (j + 1)) / (1 + A * t j) - 1 = A * Δ / (1 + A * t j) := by
        rw [htd]; field_simp [h1.ne']; ring
      have hlog_ub : Real.log (1 + A * t (j + 1)) - Real.log (1 + A * t j) ≤ A * Δ / (1 + A * t j) := by
        rw [← Real.log_div h2.ne' h1.ne']
        exact (Real.log_le_sub_one_of_pos (div_pos h2 h1)).trans_eq hdiv
      have hdivA : (Real.log (1 + A * t (j + 1)) - Real.log (1 + A * t j)) / A ≤ Δ / (1 + A * t j) := by
        rw [div_le_iff₀ (by linarith : 0 < A)]
        exact hlog_ub.trans_eq (by ring)
      have hstep : (400 / 401 : ℝ) * (Δ / (1 + A * t j)) ≤ Δ / (1 + A * t (j + 1)) := by
        rw [← mul_div_assoc, div_le_div_iff₀ h1 h2]
        have hr := hratio_step j
        nlinarith only [hr, hΔ_pos]
      exact (mul_le_mul_of_nonneg_left hdivA (by norm_num)).trans hstep
    have hsum := Finset.sum_le_sum hpt
    rw [← Finset.mul_sum] at hsum
    simp_rw [div_eq_mul_inv] at hsum
    rw [← Finset.sum_mul, hlog_tel, ← div_eq_mul_inv] at hsum
    exact hsum
  have htel_J_hi : (∑ j ∈ Finset.range Q, Δ / (1 + A * t j)) ≤ (401 / 400 : ℝ) * (Real.log (1 + A / 4) / A) := by
    have hpt : ∀ j ∈ Finset.range Q,
        Δ / (1 + A * t j) ≤ (401 / 400 : ℝ) * ((Real.log (1 + A * t (j + 1)) - Real.log (1 + A * t j)) / A) := by
      intro j _
      have h1 : 0 < 1 + A * t j := by dsimp only [t]; positivity
      have h2 : 0 < 1 + A * t (j + 1) := by dsimp only [t]; positivity
      have htd : t (j + 1) = t j + Δ := by dsimp only [t]; push_cast; ring
      have hdiv : 1 - ((1 + A * t (j + 1)) / (1 + A * t j))⁻¹ = A * Δ / (1 + A * t (j + 1)) := by
        rw [htd] at h2 ⊢
        field_simp [h1.ne', h2.ne']; ring
      have hlog_lb : A * Δ / (1 + A * t (j + 1)) ≤ Real.log (1 + A * t (j + 1)) - Real.log (1 + A * t j) := by
        rw [← Real.log_div h2.ne' h1.ne']
        exact hdiv.symm ▸ Real.one_sub_inv_le_log_of_pos (div_pos h2 h1)
      have hdivA : Δ / (1 + A * t (j + 1)) ≤ (Real.log (1 + A * t (j + 1)) - Real.log (1 + A * t j)) / A := by
        rw [le_div_iff₀ (by linarith : 0 < A)]
        exact (by ring : Δ / (1 + A * t (j + 1)) * A = A * Δ / (1 + A * t (j + 1))).trans_le hlog_lb
      have hstep : Δ / (1 + A * t j) ≤ (401 / 400 : ℝ) * (Δ / (1 + A * t (j + 1))) := by
        rw [← mul_div_assoc, div_le_div_iff₀ h1 h2]
        have hr := hratio_step j
        nlinarith only [hr, hΔ_pos]
      exact hstep.trans (mul_le_mul_of_nonneg_left hdivA (by norm_num))
    have hsum := Finset.sum_le_sum hpt
    rw [← Finset.mul_sum] at hsum
    simp_rw [div_eq_mul_inv] at hsum
    rw [← Finset.sum_mul, hlog_tel, ← div_eq_mul_inv] at hsum
    exact hsum
  exact ⟨hratio_step, htel_I, htel_J_lo, htel_J_hi⟩

private lemma wt1_block_decomp {W R Q : ℕ} {A CW : ℝ}
    (hW : 1 ≤ W) (hA : 100 ≤ A)
    (hQ_ge : 100 * A ≤ (Q : ℝ)) (hR2 : 2 ≤ R)
    (hΔL : 2 ≤ (1 / (4 * (Q : ℝ))) * Real.log (R : ℝ))
    (hsqf : ∀ u : ℕ, 1 ≤ u → |sqfHarmonic W u - ((W.totient : ℝ) / (W : ℝ)) * Real.log (u : ℝ)| ≤ CW) :
    let Δ : ℝ := 1 / (4 * (Q : ℝ))
    let t : ℕ → ℝ := fun j => (j : ℝ) * Δ
    let u : ℕ → ℕ := fun j => ⌊(R : ℝ) ^ (t j)⌋₊
    let cW : ℝ := (W.totient : ℝ) / (W : ℝ)
    let L : ℝ := Real.log (R : ℝ)
    (I1 W A R = (wt1 W A R 1) ^ 2 / ((1 : ℕ).totient : ℝ) +
      ∑ j ∈ Finset.range Q, ∑ d ∈ Finset.Ioc (u j) (u (j + 1)), (wt1 W A R d) ^ 2 / (d.totient : ℝ)) ∧
    (J1 W A R = wt1 W A R 1 / ((1 : ℕ).totient : ℝ) +
      ∑ j ∈ Finset.range Q, ∑ d ∈ Finset.Ioc (u j) (u (j + 1)), wt1 W A R d / (d.totient : ℝ)) ∧
    (∀ j < Q, (cW * Δ * L - (2 * CW + 2)) / (1 + A * t (j + 1)) ^ 2 ≤
      ∑ d ∈ Finset.Ioc (u j) (u (j + 1)), (wt1 W A R d) ^ 2 / (d.totient : ℝ)) ∧
    (∀ j < Q, (∑ d ∈ Finset.Ioc (u j) (u (j + 1)), (wt1 W A R d) ^ 2 / (d.totient : ℝ)) ≤
      (cW * Δ * L + (2 * CW + 2)) / (1 + A * t j) ^ 2) ∧
    (∀ j < Q, (cW * Δ * L - (2 * CW + 2)) / (1 + A * t (j + 1)) ≤
      ∑ d ∈ Finset.Ioc (u j) (u (j + 1)), wt1 W A R d / (d.totient : ℝ)) ∧
    (∀ j < Q, (∑ d ∈ Finset.Ioc (u j) (u (j + 1)), wt1 W A R d / (d.totient : ℝ)) ≤
      (cW * Δ * L + (2 * CW + 2)) / (1 + A * t j)) := by
  intro Δ t u cW L
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by linarith
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hcW_pos : 0 < cW := div_pos (by exact_mod_cast Nat.totient_pos.mpr hW) (by exact_mod_cast hW)
  have hcW_le1 : cW ≤ 1 := by dsimp only [cW]; rw [div_le_one (by exact_mod_cast hW)]; exact_mod_cast Nat.totient_le W
  have htQ : t Q = 1 / 4 := by dsimp only [t, Δ]; field_simp [hQ_pos.ne']
  have hu0 : u 0 = 1 := by simp [u, t]
  have hu_mono : ∀ j ≤ Q, u j ≤ u (j + 1) := fun j _ => by
    refine Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ R by omega)) ?_)
    dsimp only [t]; push_cast; nlinarith only [hΔ_pos]
  have hu_ge1 : ∀ j, 1 ≤ u j := fun j =>
    Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow (by exact_mod_cast (show 1 ≤ R by omega)) (by dsimp only [t]; positivity))
  have hu_le_R : ∀ j ≤ Q, u j ≤ R := fun j hj => by
    have htj : t j ≤ 1 := by
      have : t j ≤ t Q := by dsimp only [t]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hΔ_pos.le
      linarith only [this, htQ]
    have h1 : (R : ℝ) ^ (t j) ≤ (R : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ R by omega)) htj
    exact Nat.floor_le_of_le h1
  have huQ_iff : ∀ d : ℕ, (d : ℝ) ≤ (R : ℝ) ^ (1 / 4 : ℝ) ↔ d ≤ u Q := fun d => by
    dsimp only [u]; rw [htQ]; exact (Nat.le_floor_iff (by positivity)).symm
  have hpart_sum : ∀ f : ℕ → ℝ,
      (∑ d ∈ Finset.Icc 1 (u Q), f d) = f 1 + ∑ j ∈ Finset.range Q, ∑ d ∈ Finset.Ioc (u j) (u (j + 1)), f d := by
    intro f
    have hrec : ∀ m ≤ Q, (∑ d ∈ Finset.Icc 1 (u m), f d) =
        f 1 + ∑ j ∈ Finset.range m, ∑ d ∈ Finset.Ioc (u j) (u (j + 1)), f d := by
      intro m hm
      induction m with
      | zero => simp [hu0]
      | succ m ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ← ih (by omega)]
        have hle := hu_mono m (by omega)
        have hg := hu_ge1 m
        have hun : Finset.Icc 1 (u (m + 1)) = Finset.Icc 1 (u m) ∪ Finset.Ioc (u m) (u (m + 1)) := by
          ext x; simp only [mem_Icc, mem_Ioc, mem_union]; omega
        have hdisj : Disjoint (Finset.Icc 1 (u m)) (Finset.Ioc (u m) (u (m + 1))) := by
          rw [Finset.disjoint_left]; intro x h1 h2; simp only [mem_Icc, mem_Ioc] at h1 h2; omega
        rw [hun, Finset.sum_union hdisj]
    exact hrec Q le_rfl
  have hI1_eq : I1 W A R = (wt1 W A R 1) ^ 2 / ((1 : ℕ).totient : ℝ) +
      ∑ j ∈ Finset.range Q, ∑ d ∈ Finset.Ioc (u j) (u (j + 1)), (wt1 W A R d) ^ 2 / (d.totient : ℝ) := by
    rw [← hpart_sum (fun d => (wt1 W A R d) ^ 2 / (d.totient : ℝ))]
    unfold I1
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (hu_le_R Q le_rfl)) fun d hd hnd => ?_
    have hgt : u Q < d := by simp only [mem_Icc] at hd hnd; omega
    rw [wt1_of_neg (fun h => by have := (huQ_iff d).mp h.2.1; omega)]; simp
  have hJ1_eq : J1 W A R = wt1 W A R 1 / ((1 : ℕ).totient : ℝ) +
      ∑ j ∈ Finset.range Q, ∑ d ∈ Finset.Ioc (u j) (u (j + 1)), wt1 W A R d / (d.totient : ℝ) := by
    rw [← hpart_sum (fun d => wt1 W A R d / (d.totient : ℝ))]
    unfold J1
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (hu_le_R Q le_rfl)) fun d hd hnd => ?_
    have hgt : u Q < d := by simp only [mem_Icc] at hd hnd; omega
    rw [wt1_of_neg (fun h => by have := (huQ_iff d).mp h.2.1; omega)]; simp
  have hblk_cnt : ∀ j < Q,
      |(sqfHarmonic W (u (j + 1)) - sqfHarmonic W (u j)) - cW * Δ * L| ≤ 2 * CW + 2 := by
    intro j _
    have h1 := hsqf (u (j + 1)) (hu_ge1 (j + 1))
    have h2 := hsqf (u j) (hu_ge1 j)
    have hlog_u : ∀ i : ℕ, t i * L - 1 ≤ Real.log ((u i : ℕ) : ℝ) ∧ Real.log ((u i : ℕ) : ℝ) ≤ t i * L := by
      intro i
      by_cases hi0 : i = 0
      · subst hi0; simp [hu0, t]
      · have hi1 : 1 ≤ i := by omega
        have htiL : 2 ≤ t i * L := by
          have : Δ ≤ t i := by dsimp only [t]; nlinarith only [hΔ_pos, (show (1 : ℝ) ≤ (i : ℝ) by exact_mod_cast hi1)]
          nlinarith only [this, hL_pos, hΔL]
        have hr_ge4 : (4 : ℝ) ≤ (R : ℝ) ^ (t i) := by
          have he : (R : ℝ) ^ (t i) = Real.exp (t i * L) := by
            rw [Real.rpow_def_of_pos hR_pos]; dsimp only [L]; ring_nf
          rw [he]
          have h2e : (4 : ℝ) ≤ Real.exp 2 := by
            have := Real.add_one_le_exp (1 : ℝ)
            have hsq : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := by nlinarith
            rw [← Real.exp_nat_mul] at hsq; norm_num at hsq; exact hsq
          exact h2e.trans (Real.exp_le_exp.mpr htiL)
        have hu_le : ((u i : ℕ) : ℝ) ≤ (R : ℝ) ^ (t i) := Nat.floor_le (by positivity)
        have hu_ge : (R : ℝ) ^ (t i) / 2 ≤ ((u i : ℕ) : ℝ) := by
          have := Nat.lt_floor_add_one ((R : ℝ) ^ (t i)); linarith
        constructor
        · have hl := Real.log_le_log (by positivity) hu_ge
          rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hR_pos] at hl
          have hlog2 : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
          dsimp only [L]; linarith
        · have hl := Real.log_le_log (by exact_mod_cast hu_ge1 i) hu_le
          rw [Real.log_rpow hR_pos] at hl
          dsimp only [L]; exact hl
    have hlu1 := hlog_u (j + 1)
    have hlu0 := hlog_u j
    have htdiff : t (j + 1) * L - t j * L = Δ * L := by dsimp only [t]; push_cast; ring
    rw [abs_le] at h1 h2 ⊢
    constructor <;> nlinarith only [h1.1, h1.2, h2.1, h2.2, hlu1.1, hlu1.2, hlu0.1, hlu0.2, htdiff, hcW_pos, hcW_le1]
  have hblk_sqf : ∀ j < Q,
      (∑ d ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W),
        (1 : ℝ) / (d.totient : ℝ)) = sqfHarmonic W (u (j + 1)) - sqfHarmonic W (u j) := by
    intro j hj
    unfold sqfHarmonic
    have hle := hu_mono j (by omega)
    have hg := hu_ge1 j
    have hun : (Finset.Icc 1 (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W) =
        (Finset.Icc 1 (u j)).filter (fun d => Squarefree d ∧ Nat.Coprime d W) ∪
        (Finset.Ioc (u j) (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W) := by
      ext x; simp only [mem_filter, mem_Icc, mem_Ioc, mem_union]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        by_cases hx : x ≤ u j
        · left; exact ⟨⟨h1, hx⟩, h3⟩
        · right; exact ⟨⟨by omega, h2⟩, h3⟩
      · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) <;> exact ⟨⟨by omega, by omega⟩, h3⟩
    have hdisj : Disjoint ((Finset.Icc 1 (u j)).filter (fun d => Squarefree d ∧ Nat.Coprime d W))
        ((Finset.Ioc (u j) (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W)) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [mem_filter, mem_Icc, mem_Ioc] at h1 h2; omega
    rw [hun, Finset.sum_union hdisj]; ring
  have hwt_blk : ∀ j < Q, ∀ d ∈ Finset.Ioc (u j) (u (j + 1)), Squarefree d → Nat.Coprime d W →
      1 / (1 + A * t (j + 1)) ≤ wt1 W A R d ∧ wt1 W A R d ≤ 1 / (1 + A * t j) := by
    intro j hj d hd hsq hcop
    have hdI := mem_Ioc.mp hd
    have hd1 : 1 ≤ d := by have := hu_ge1 j; omega
    have hduQ : d ≤ u Q := hdI.2.trans (by
      have hrec : ∀ a b, a ≤ b → b ≤ Q → u a ≤ u b := by
        intro a b hab hbQ; induction b with
        | zero => exact le_of_eq (congrArg u (by omega))
        | succ b ih =>
          rcases eq_or_lt_of_le hab with rfl | hlt
          · exact le_rfl
          · exact (ih (by omega) (by omega)).trans (hu_mono b (by omega))
      exact hrec (j + 1) Q (by omega) le_rfl)
    have hcond : 1 ≤ d ∧ (d : ℝ) ≤ (R : ℝ) ^ (1 / 4 : ℝ) ∧ Squarefree d ∧ Nat.Coprime d W :=
      ⟨hd1, (huQ_iff d).mpr hduQ, hsq, hcop⟩
    rw [wt1_of_pos hcond]
    have hgt : (R : ℝ) ^ (t j) < (d : ℝ) := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hdI.1)
    have hle : (d : ℝ) ≤ (R : ℝ) ^ (t (j + 1)) := (by exact_mod_cast hdI.2 : (d : ℝ) ≤ (u (j + 1) : ℝ)).trans (Nat.floor_le (by positivity))
    have hlog_gt : t j ≤ Real.log (d : ℝ) / L := by
      have h1 := Real.log_lt_log (by positivity) hgt
      rw [Real.log_rpow hR_pos] at h1
      exact (le_div_iff₀ hL_pos).mpr h1.le
    have hlog_le : Real.log (d : ℝ) / L ≤ t (j + 1) := by
      have h1 := Real.log_le_log (by exact_mod_cast hd1) hle
      rw [Real.log_rpow hR_pos] at h1
      exact (div_le_iff₀ hL_pos).mpr h1
    have hlogd_nn : 0 ≤ Real.log (d : ℝ) / Real.log (R : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast hd1)) hL_pos.le
    constructor
    · refine div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by positivity) ?_
      have := mul_le_mul_of_nonneg_left hlog_le (by linarith : 0 ≤ A)
      dsimp only [L] at this; linarith
    · refine div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by dsimp only [t]; positivity) ?_
      have := mul_le_mul_of_nonneg_left hlog_gt (by linarith : 0 ≤ A)
      dsimp only [L] at this; linarith
  have hI_lo : ∀ j < Q, (cW * Δ * L - (2 * CW + 2)) / (1 + A * t (j + 1)) ^ 2 ≤
      ∑ d ∈ Finset.Ioc (u j) (u (j + 1)), (wt1 W A R d) ^ 2 / (d.totient : ℝ) := by
    intro j hjQ
    have hfilt : (∑ d ∈ Finset.Ioc (u j) (u (j + 1)), (wt1 W A R d) ^ 2 / (d.totient : ℝ)) =
        ∑ d ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W),
          (wt1 W A R d) ^ 2 / (d.totient : ℝ) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs with h
      · rfl
      · rw [wt1_of_neg (fun hc => h ⟨hc.2.2.1, hc.2.2.2⟩)]; simp
    rw [hfilt]
    have h1 : (1 / (1 + A * t (j + 1))) ^ 2 * (sqfHarmonic W (u (j + 1)) - sqfHarmonic W (u j)) ≤
        ∑ d ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W),
          (wt1 W A R d) ^ 2 / (d.totient : ℝ) := by
      rw [← hblk_sqf j hjQ, Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      obtain ⟨hdI, hsq, hcop⟩ := mem_filter.mp hd
      have hsq_le := pow_le_pow_left₀ (by dsimp only [t]; positivity) (hwt_blk j hjQ d hdI hsq hcop).1 2
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hsq_le (Nat.cast_nonneg _)
    have hcnt := (abs_le.mp (hblk_cnt j hjQ)).1
    have h2 := mul_le_mul_of_nonneg_left (by linarith : cW * Δ * L - (2 * CW + 2) ≤ sqfHarmonic W (u (j + 1)) - sqfHarmonic W (u j))
      (by dsimp only [t]; positivity : 0 ≤ (1 / (1 + A * t (j + 1))) ^ 2)
    have hre : (1 / (1 + A * t (j + 1))) ^ 2 * (cW * Δ * L - (2 * CW + 2)) =
        (cW * Δ * L - (2 * CW + 2)) / (1 + A * t (j + 1)) ^ 2 := by
      rw [div_pow, one_pow, one_div_mul_eq_div]
    exact (hre ▸ h2).trans h1
  have hI_hi : ∀ j < Q, (∑ d ∈ Finset.Ioc (u j) (u (j + 1)), (wt1 W A R d) ^ 2 / (d.totient : ℝ)) ≤
      (cW * Δ * L + (2 * CW + 2)) / (1 + A * t j) ^ 2 := by
    intro j hjQ
    have hfilt : (∑ d ∈ Finset.Ioc (u j) (u (j + 1)), (wt1 W A R d) ^ 2 / (d.totient : ℝ)) =
        ∑ d ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W),
          (wt1 W A R d) ^ 2 / (d.totient : ℝ) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs with h
      · rfl
      · rw [wt1_of_neg (fun hc => h ⟨hc.2.2.1, hc.2.2.2⟩)]; simp
    rw [hfilt]
    have h1 : (∑ d ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W),
          (wt1 W A R d) ^ 2 / (d.totient : ℝ)) ≤
        (1 / (1 + A * t j)) ^ 2 * (sqfHarmonic W (u (j + 1)) - sqfHarmonic W (u j)) := by
      rw [← hblk_sqf j hjQ, Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      obtain ⟨hdI, hsq, hcop⟩ := mem_filter.mp hd
      have hsq_le := pow_le_pow_left₀ (wt1_nonneg (by linarith) hR2) (hwt_blk j hjQ d hdI hsq hcop).2 2
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hsq_le (Nat.cast_nonneg _)
    have hcnt := (abs_le.mp (hblk_cnt j hjQ)).2
    have h2 := mul_le_mul_of_nonneg_left (by linarith : sqfHarmonic W (u (j + 1)) - sqfHarmonic W (u j) ≤ cW * Δ * L + (2 * CW + 2))
      (by dsimp only [t]; positivity : 0 ≤ (1 / (1 + A * t j)) ^ 2)
    have hre : (1 / (1 + A * t j)) ^ 2 * (cW * Δ * L + (2 * CW + 2)) =
        (cW * Δ * L + (2 * CW + 2)) / (1 + A * t j) ^ 2 := by
      rw [div_pow, one_pow, one_div_mul_eq_div]
    exact h1.trans (h2.trans_eq hre)
  have hJ_lo : ∀ j < Q, (cW * Δ * L - (2 * CW + 2)) / (1 + A * t (j + 1)) ≤
      ∑ d ∈ Finset.Ioc (u j) (u (j + 1)), wt1 W A R d / (d.totient : ℝ) := by
    intro j hjQ
    have hfilt : (∑ d ∈ Finset.Ioc (u j) (u (j + 1)), wt1 W A R d / (d.totient : ℝ)) =
        ∑ d ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W),
          wt1 W A R d / (d.totient : ℝ) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs with h
      · rfl
      · rw [wt1_of_neg (fun hc => h ⟨hc.2.2.1, hc.2.2.2⟩)]; simp
    rw [hfilt]
    have h1 : (1 / (1 + A * t (j + 1))) * (sqfHarmonic W (u (j + 1)) - sqfHarmonic W (u j)) ≤
        ∑ d ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W),
          wt1 W A R d / (d.totient : ℝ) := by
      rw [← hblk_sqf j hjQ, Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      obtain ⟨hdI, hsq, hcop⟩ := mem_filter.mp hd
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (hwt_blk j hjQ d hdI hsq hcop).1 (Nat.cast_nonneg _)
    have hcnt := (abs_le.mp (hblk_cnt j hjQ)).1
    have h2 := mul_le_mul_of_nonneg_left (by linarith : cW * Δ * L - (2 * CW + 2) ≤ sqfHarmonic W (u (j + 1)) - sqfHarmonic W (u j))
      (by dsimp only [t]; positivity : 0 ≤ 1 / (1 + A * t (j + 1)))
    rw [one_div_mul_eq_div] at h2
    exact h2.trans h1
  have hJ_hi : ∀ j < Q, (∑ d ∈ Finset.Ioc (u j) (u (j + 1)), wt1 W A R d / (d.totient : ℝ)) ≤
      (cW * Δ * L + (2 * CW + 2)) / (1 + A * t j) := by
    intro j hjQ
    have hfilt : (∑ d ∈ Finset.Ioc (u j) (u (j + 1)), wt1 W A R d / (d.totient : ℝ)) =
        ∑ d ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W),
          wt1 W A R d / (d.totient : ℝ) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs with h
      · rfl
      · rw [wt1_of_neg (fun hc => h ⟨hc.2.2.1, hc.2.2.2⟩)]; simp
    rw [hfilt]
    have h1 : (∑ d ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W),
          wt1 W A R d / (d.totient : ℝ)) ≤
        (1 / (1 + A * t j)) * (sqfHarmonic W (u (j + 1)) - sqfHarmonic W (u j)) := by
      rw [← hblk_sqf j hjQ, Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      obtain ⟨hdI, hsq, hcop⟩ := mem_filter.mp hd
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (hwt_blk j hjQ d hdI hsq hcop).2 (Nat.cast_nonneg _)
    have hcnt := (abs_le.mp (hblk_cnt j hjQ)).2
    have h2 := mul_le_mul_of_nonneg_left (by linarith : sqfHarmonic W (u (j + 1)) - sqfHarmonic W (u j) ≤ cW * Δ * L + (2 * CW + 2))
      (by dsimp only [t]; positivity : 0 ≤ 1 / (1 + A * t j))
    exact h1.trans (h2.trans_eq (one_div_mul_eq_div _ _))
  exact ⟨hI1_eq, hJ1_eq, hI_lo, hI_hi, hJ_lo, hJ_hi⟩

/-- Explicit asymptotic upper and lower bounds for `I1` and `J1` via `Q`-piece telescoping sums
(no integrals required). -/
lemma exists_R0_wt1_bounds {W : ℕ} (hW : 1 ≤ W) {A : ℝ} (hA : 100 ≤ A) :
    ∃ R0 : ℕ, 100 ≤ R0 ∧ ∀ R : ℕ, R0 ≤ R →
      ((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ) / (2 * A) ≤ I1 W A R ∧
      I1 W A R ≤ 2 * ((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ) / A ∧
      ((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ) * Real.log (1 + A / 4) / (2 * A) ≤ J1 W A R ∧
      J1 W A R ≤ 2 * ((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ) * Real.log (1 + A / 4) / A := by
  obtain ⟨CW, hCW, hsqf⟩ := sqfHarmonic_approx hW
  set Q : ℕ := Nat.ceil (100 * A)
  have hQ_ge : 100 * A ≤ (Q : ℝ) := Nat.le_ceil (100 * A)
  set Δ : ℝ := 1 / (4 * (Q : ℝ))
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  set cW : ℝ := (W.totient : ℝ) / (W : ℝ)
  have hcW_pos : 0 < cW := div_pos (by exact_mod_cast Nat.totient_pos.mpr hW) (by exact_mod_cast hW)
  obtain ⟨L0, hL0⟩ := exists_nat_gt (max (2 / Δ) (10 * A * ((Q : ℝ) * (2 * CW + 2) + 1) / cW + 10))
  obtain ⟨R0, hR0⟩ := exists_nat_gt (Real.exp (L0 : ℝ) + 100)
  refine ⟨max R0 100, le_max_right _ _, fun R hR => ?_⟩
  have hR100 : 100 ≤ R := le_trans (le_max_right _ _) hR
  have hR2 : 2 ≤ R := by omega
  have hR_gt : Real.exp (L0 : ℝ) < (R : ℝ) := by
    have h1 : (R0 : ℝ) ≤ (R : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hR
    linarith
  set L : ℝ := Real.log (R : ℝ)
  have hL_gt : (L0 : ℝ) < L :=
    (Real.lt_log_iff_exp_lt (by exact_mod_cast (show 0 < R by omega))).mpr hR_gt
  have hL_pos : 0 < L := by
    have hnn : (0 : ℝ) ≤ 10 * A * ((Q : ℝ) * (2 * CW + 2) + 1) / cW := by positivity
    have h10 : (10 : ℝ) < (L0 : ℝ) := lt_of_le_of_lt (le_trans (by linarith) (le_max_right _ _)) hL0
    linarith
  have hΔL : 2 ≤ Δ * L := by
    have h2 : 2 / Δ < L := lt_trans (lt_of_le_of_lt (le_max_left _ _) hL0) hL_gt
    have h3 := (div_lt_iff₀ hΔ_pos).mp h2
    linarith
  have herr_small : (Q : ℝ) * (2 * CW + 2) + 1 ≤ cW * L / (10 * A) := by
    have h1 : 10 * A * ((Q : ℝ) * (2 * CW + 2) + 1) / cW < L :=
      lt_trans (lt_of_le_of_lt (le_trans (by linarith) (le_max_right _ _)) hL0) hL_gt
    have h2 := (div_lt_iff₀ hcW_pos).mp h1
    rw [le_div_iff₀ (by positivity)]
    linarith
  set t : ℕ → ℝ := fun j => (j : ℝ) * Δ
  set u : ℕ → ℕ := fun j => ⌊(R : ℝ) ^ (t j)⌋₊
  obtain ⟨hratio_step, htel_I, htel_J_lo, htel_J_hi⟩ := wt1_telescoping_sums hA Q hQ_ge
  obtain ⟨hI1_eq, hJ1_eq, hI_blk_lo, hI_blk_hi, hJ_blk_lo, hJ_blk_hi⟩ :=
    wt1_block_decomp hW hA hQ_ge hR2 hΔL hsqf
  change ∀ j : ℕ, 1 + A * t (j + 1) ≤ (401 / 400 : ℝ) * (1 + A * t j) at hratio_step
  change (∑ j ∈ Finset.range Q, Δ / ((1 + A * t j) * (1 + A * t (j + 1)))) = (1 / A) * (1 - 1 / (1 + A / 4)) at htel_I
  change (400 / 401 : ℝ) * (Real.log (1 + A / 4) / A) ≤ ∑ j ∈ Finset.range Q, Δ / (1 + A * t (j + 1)) at htel_J_lo
  change (∑ j ∈ Finset.range Q, Δ / (1 + A * t j)) ≤ (401 / 400 : ℝ) * (Real.log (1 + A / 4) / A) at htel_J_hi
  change I1 W A R = (wt1 W A R 1) ^ 2 / ((1 : ℕ).totient : ℝ) +
      ∑ j ∈ Finset.range Q, ∑ d ∈ Finset.Ioc (u j) (u (j + 1)), (wt1 W A R d) ^ 2 / (d.totient : ℝ) at hI1_eq
  change J1 W A R = wt1 W A R 1 / ((1 : ℕ).totient : ℝ) +
      ∑ j ∈ Finset.range Q, ∑ d ∈ Finset.Ioc (u j) (u (j + 1)), wt1 W A R d / (d.totient : ℝ) at hJ1_eq
  change ∀ j < Q, (cW * Δ * L - (2 * CW + 2)) / (1 + A * t (j + 1)) ^ 2 ≤
      ∑ d ∈ Finset.Ioc (u j) (u (j + 1)), (wt1 W A R d) ^ 2 / (d.totient : ℝ) at hI_blk_lo
  change ∀ j < Q, (∑ d ∈ Finset.Ioc (u j) (u (j + 1)), (wt1 W A R d) ^ 2 / (d.totient : ℝ)) ≤
      (cW * Δ * L + (2 * CW + 2)) / (1 + A * t j) ^ 2 at hI_blk_hi
  change ∀ j < Q, (cW * Δ * L - (2 * CW + 2)) / (1 + A * t (j + 1)) ≤
      ∑ d ∈ Finset.Ioc (u j) (u (j + 1)), wt1 W A R d / (d.totient : ℝ) at hJ_blk_lo
  change ∀ j < Q, (∑ d ∈ Finset.Ioc (u j) (u (j + 1)), wt1 W A R d / (d.totient : ℝ)) ≤
      (cW * Δ * L + (2 * CW + 2)) / (1 + A * t j) at hJ_blk_hi
  have hwt1_at1 : wt1 W A R 1 = 1 := by
    have hcond : 1 ≤ (1 : ℕ) ∧ ((1 : ℕ) : ℝ) ≤ (R : ℝ) ^ (1 / 4 : ℝ) ∧ Squarefree 1 ∧ Nat.Coprime 1 W :=
      ⟨le_rfl, by simpa only [Nat.cast_one] using Real.one_le_rpow (by exact_mod_cast (show 1 ≤ R by omega)) (by norm_num),
        squarefree_one, Nat.coprime_one_left W⟩
    rw [wt1_of_pos hcond]; simp
  have h1A4 : (25 / 26 : ℝ) ≤ 1 - 1 / (1 + A / 4) := by
    have : 1 / (1 + A / 4) ≤ 1 / 26 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by norm_num) (by linarith)
    linarith
  have hlogA4 : (1 : ℝ) ≤ Real.log (1 + A / 4) := by
    have h3 : (3 : ℝ) ≤ 1 + A / 4 := by linarith
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact le_of_lt ((Real.lt_log_iff_exp_lt (by linarith)).mpr (lt_of_lt_of_le he3 h3))
  have herr_J : (Q : ℝ) * (2 * CW + 2) + 1 ≤ cW * L * Real.log (1 + A / 4) / (10 * A) := by
    have h1 := mul_le_mul_of_nonneg_left hlogA4 (by positivity : 0 ≤ cW * L / (10 * A))
    have hre : cW * L / (10 * A) * Real.log (1 + A / 4) = cW * L * Real.log (1 + A / 4) / (10 * A) := by ring
    linarith only [herr_small, h1, hre]
  have hI_lo : cW * L / (2 * A) ≤ I1 W A R := by
    rw [hI1_eq]
    have hsum := Finset.sum_le_sum fun j hj => hI_blk_lo j (mem_range.mp hj)
    have hsub_s : cW * L * (400 / 401 : ℝ) * ((1 / A) * (1 - 1 / (1 + A / 4))) - (Q : ℝ) * (2 * CW + 2) ≤
        ∑ j ∈ Finset.range Q, (cW * Δ * L - (2 * CW + 2)) / (1 + A * t (j + 1)) ^ 2 := by
      have hpt : ∀ j ∈ Finset.range Q,
          cW * L * (400 / 401 : ℝ) * (Δ / ((1 + A * t j) * (1 + A * t (j + 1)))) - (2 * CW + 2) ≤
          (cW * Δ * L - (2 * CW + 2)) / (1 + A * t (j + 1)) ^ 2 := by
        intro j _
        rw [sub_div]
        have hpos1 : 0 < 1 + A * t j := by dsimp only [t]; positivity
        have hpos2 : 0 < 1 + A * t (j + 1) := by dsimp only [t]; positivity
        have h1 : 1 ≤ (1 + A * t (j + 1)) ^ 2 := by
          have : 0 ≤ A * t (j + 1) := by dsimp only [t]; positivity
          nlinarith
        have herr : (2 * CW + 2) / (1 + A * t (j + 1)) ^ 2 ≤ 2 * CW + 2 := by
          rw [div_le_iff₀ (by positivity)]; nlinarith only [h1, hCW]
        have hstep : (400 / 401 : ℝ) / ((1 + A * t j) * (1 + A * t (j + 1))) ≤ 1 / (1 + A * t (j + 1)) ^ 2 := by
          rw [div_le_div_iff₀ (mul_pos hpos1 hpos2) (pow_pos hpos2 2)]
          nlinarith only [hratio_step j, hpos2]
        have hm := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ cW * Δ * L)
        have hre1 : cW * Δ * L * ((400 / 401 : ℝ) / ((1 + A * t j) * (1 + A * t (j + 1)))) =
            cW * L * (400 / 401 : ℝ) * (Δ / ((1 + A * t j) * (1 + A * t (j + 1)))) := by ring
        have hre2 : cW * Δ * L * (1 / (1 + A * t (j + 1)) ^ 2) = cW * Δ * L / (1 + A * t (j + 1)) ^ 2 := by ring
        linarith only [hm, hre1, hre2, herr]
      have hs := Finset.sum_le_sum hpt
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, htel_I, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
      exact hs
    have h1_nn : (0 : ℝ) ≤ (wt1 W A R 1) ^ 2 / ((1 : ℕ).totient : ℝ) := by positivity
    have hmain_lo : cW * L * (9 / 10 : ℝ) / A ≤ cW * L * (400 / 401 : ℝ) * ((1 / A) * (1 - 1 / (1 + A / 4))) := by
      have hm := mul_le_mul_of_nonneg_left h1A4 (by positivity : 0 ≤ cW * L * (400 / 401 : ℝ) * (1 / A))
      have hre : cW * L * (400 / 401 : ℝ) * (1 / A) * (25 / 26) = (10000 / 10426 : ℝ) * (cW * L / A) := by ring
      have hre2 : cW * L * (400 / 401 : ℝ) * ((1 / A) * (1 - 1 / (1 + A / 4))) =
          cW * L * (400 / 401 : ℝ) * (1 / A) * (1 - 1 / (1 + A / 4)) := by ring
      have hre3 : cW * L * (9 / 10 : ℝ) / A = (9 / 10 : ℝ) * (cW * L / A) := by ring
      have hpos : 0 ≤ cW * L / A := by positivity
      linarith only [hm, hre, hre2, hre3, hpos]
    have hre3 : cW * L / (2 * A) = (1 / 2 : ℝ) * (cW * L / A) := by ring
    have hre4 : cW * L / (10 * A) = (1 / 10 : ℝ) * (cW * L / A) := by ring
    have hre5 : cW * L * (9 / 10 : ℝ) / A = (9 / 10 : ℝ) * (cW * L / A) := by ring
    have hpos : 0 ≤ cW * L / A := by positivity
    linarith only [hsum, hsub_s, h1_nn, hmain_lo, herr_small, hre3, hre4, hre5, hpos]
  have hI_hi : I1 W A R ≤ 2 * cW * L / A := by
    rw [hI1_eq, hwt1_at1]
    simp only [one_pow, Nat.totient_one, Nat.cast_one, div_one]
    have hsum := Finset.sum_le_sum fun j hj => hI_blk_hi j (mem_range.mp hj)
    have hhi_s : (∑ j ∈ Finset.range Q, (cW * Δ * L + (2 * CW + 2)) / (1 + A * t j) ^ 2) ≤
        cW * L * (401 / 400 : ℝ) * ((1 / A) * (1 - 1 / (1 + A / 4))) + (Q : ℝ) * (2 * CW + 2) := by
      have hpt : ∀ j ∈ Finset.range Q,
          (cW * Δ * L + (2 * CW + 2)) / (1 + A * t j) ^ 2 ≤
          cW * L * (401 / 400 : ℝ) * (Δ / ((1 + A * t j) * (1 + A * t (j + 1)))) + (2 * CW + 2) := by
        intro j _
        rw [add_div]
        have hpos1 : 0 < 1 + A * t j := by dsimp only [t]; positivity
        have hpos2 : 0 < 1 + A * t (j + 1) := by dsimp only [t]; positivity
        have h1 : 1 ≤ (1 + A * t j) ^ 2 := by
          have : 0 ≤ A * t j := by dsimp only [t]; positivity
          nlinarith
        have herr : (2 * CW + 2) / (1 + A * t j) ^ 2 ≤ 2 * CW + 2 := by
          rw [div_le_iff₀ (by positivity)]; nlinarith only [h1, hCW]
        have hstep : 1 / (1 + A * t j) ^ 2 ≤ (401 / 400 : ℝ) / ((1 + A * t j) * (1 + A * t (j + 1))) := by
          rw [div_le_div_iff₀ (pow_pos hpos1 2) (mul_pos hpos1 hpos2)]
          nlinarith only [hratio_step j, hpos1]
        have hm := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ cW * Δ * L)
        have hre1 : cW * Δ * L * (1 / (1 + A * t j) ^ 2) = cW * Δ * L / (1 + A * t j) ^ 2 := by ring
        have hre2 : cW * Δ * L * ((401 / 400 : ℝ) / ((1 + A * t j) * (1 + A * t (j + 1)))) =
            cW * L * (401 / 400 : ℝ) * (Δ / ((1 + A * t j) * (1 + A * t (j + 1)))) := by ring
        linarith only [hm, hre1, hre2, herr]
      have hs := Finset.sum_le_sum hpt
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, htel_I, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
      exact hs
    have hmain_hi : cW * L * (401 / 400 : ℝ) * ((1 / A) * (1 - 1 / (1 + A / 4))) ≤ (401 / 400 : ℝ) * (cW * L / A) := by
      have hpos1 : (0 : ℝ) ≤ 1 / (1 + A / 4) := by positivity
      have hle1 : 1 - 1 / (1 + A / 4) ≤ 1 := by linarith
      have hm := mul_le_mul_of_nonneg_left hle1 (by positivity : 0 ≤ cW * L * (401 / 400 : ℝ) * (1 / A))
      have hre1 : cW * L * (401 / 400 : ℝ) * ((1 / A) * (1 - 1 / (1 + A / 4))) =
          cW * L * (401 / 400 : ℝ) * (1 / A) * (1 - 1 / (1 + A / 4)) := by ring
      have hre2 : cW * L * (401 / 400 : ℝ) * (1 / A) * 1 = (401 / 400 : ℝ) * (cW * L / A) := by ring
      linarith only [hm, hre1, hre2]
    have hre3 : 2 * cW * L / A = 2 * (cW * L / A) := by ring
    have hre4 : cW * L / (10 * A) = (1 / 10 : ℝ) * (cW * L / A) := by ring
    have hpos : 0 ≤ cW * L / A := by positivity
    linarith only [hsum, hhi_s, hmain_hi, herr_small, hre3, hre4, hpos]
  have hJ_lo : cW * L * Real.log (1 + A / 4) / (2 * A) ≤ J1 W A R := by
    rw [hJ1_eq]
    have hsum := Finset.sum_le_sum fun j hj => hJ_blk_lo j (mem_range.mp hj)
    have hlo_s : cW * L * ((400 / 401 : ℝ) * (Real.log (1 + A / 4) / A)) - (Q : ℝ) * (2 * CW + 2) ≤
        ∑ j ∈ Finset.range Q, (cW * Δ * L - (2 * CW + 2)) / (1 + A * t (j + 1)) := by
      have hpt : ∀ j ∈ Finset.range Q,
          cW * L * (Δ / (1 + A * t (j + 1))) - (2 * CW + 2) ≤
          (cW * Δ * L - (2 * CW + 2)) / (1 + A * t (j + 1)) := by
        intro j _
        rw [sub_div]
        have h1 : 1 ≤ 1 + A * t (j + 1) := by dsimp only [t]; linarith [show 0 ≤ A * t (j + 1) by positivity]
        have herr : (2 * CW + 2) / (1 + A * t (j + 1)) ≤ 2 * CW + 2 := by
          rw [div_le_iff₀ (by linarith)]; nlinarith only [h1, hCW]
        have hre : cW * L * (Δ / (1 + A * t (j + 1))) = cW * Δ * L / (1 + A * t (j + 1)) := by ring
        linarith only [herr, hre]
      have hs := Finset.sum_le_sum hpt
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
      have hm := mul_le_mul_of_nonneg_left htel_J_lo (by positivity : 0 ≤ cW * L)
      linarith only [hs, hm]
    have h1_nn : (0 : ℝ) ≤ wt1 W A R 1 / ((1 : ℕ).totient : ℝ) := by positivity
    have hre1 : cW * L * ((400 / 401 : ℝ) * (Real.log (1 + A / 4) / A)) = (400 / 401 : ℝ) * (cW * L * Real.log (1 + A / 4) / A) := by ring
    have hre2 : cW * L * Real.log (1 + A / 4) / (2 * A) = (1 / 2 : ℝ) * (cW * L * Real.log (1 + A / 4) / A) := by ring
    have hre3 : cW * L * Real.log (1 + A / 4) / (10 * A) = (1 / 10 : ℝ) * (cW * L * Real.log (1 + A / 4) / A) := by ring
    have hpos : 0 ≤ cW * L * Real.log (1 + A / 4) / A := by positivity
    linarith only [hsum, hlo_s, h1_nn, herr_J, hre1, hre2, hre3, hpos]
  have hJ_hi : J1 W A R ≤ 2 * cW * L * Real.log (1 + A / 4) / A := by
    rw [hJ1_eq, hwt1_at1]
    simp only [Nat.totient_one, Nat.cast_one, div_one]
    have hsum := Finset.sum_le_sum fun j hj => hJ_blk_hi j (mem_range.mp hj)
    have hhi_s : (∑ j ∈ Finset.range Q, (cW * Δ * L + (2 * CW + 2)) / (1 + A * t j)) ≤
        cW * L * ((401 / 400 : ℝ) * (Real.log (1 + A / 4) / A)) + (Q : ℝ) * (2 * CW + 2) := by
      have hpt : ∀ j ∈ Finset.range Q,
          (cW * Δ * L + (2 * CW + 2)) / (1 + A * t j) ≤
          cW * L * (Δ / (1 + A * t j)) + (2 * CW + 2) := by
        intro j _
        rw [add_div]
        have h1 : 1 ≤ 1 + A * t j := by dsimp only [t]; linarith [show 0 ≤ A * t j by positivity]
        have herr : (2 * CW + 2) / (1 + A * t j) ≤ 2 * CW + 2 := by
          rw [div_le_iff₀ (by linarith)]; nlinarith only [h1, hCW]
        have hre : cW * L * (Δ / (1 + A * t j)) = cW * Δ * L / (1 + A * t j) := by ring
        linarith only [herr, hre]
      have hs := Finset.sum_le_sum hpt
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
      have hm := mul_le_mul_of_nonneg_left htel_J_hi (by positivity : 0 ≤ cW * L)
      linarith only [hs, hm]
    have hre1 : cW * L * ((401 / 400 : ℝ) * (Real.log (1 + A / 4) / A)) = (401 / 400 : ℝ) * (cW * L * Real.log (1 + A / 4) / A) := by ring
    have hre2 : 2 * cW * L * Real.log (1 + A / 4) / A = 2 * (cW * L * Real.log (1 + A / 4) / A) := by ring
    have hre3 : cW * L * Real.log (1 + A / 4) / (10 * A) = (1 / 10 : ℝ) * (cW * L * Real.log (1 + A / 4) / A) := by ring
    have hpos : 0 ≤ cW * L * Real.log (1 + A / 4) / A := by positivity
    linarith only [hsum, hhi_s, herr_J, hre1, hre2, hre3, hpos]
  exact ⟨hI_lo, hI_hi, hJ_lo, hJ_hi⟩

end TZPS
