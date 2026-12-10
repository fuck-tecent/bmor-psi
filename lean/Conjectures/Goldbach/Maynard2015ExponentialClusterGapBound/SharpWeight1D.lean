import Conjectures.Goldbach.R32TaoZieglerPartialSumsets.HarmonicSquarefree

/-!
Sharp 1D Maynard weight sums (mI1, mJ1, mM1, mV1) on [0, tau] with (1 +- eps) precision
via Q-piece Riemann telescoping and TZPS.sqfHarmonic_approx.
-/

open Finset BigOperators

namespace MaynardExpCluster

noncomputable def mwt (W : ℕ) (B τ : ℝ) (R : ℕ) (d : ℕ) : ℝ :=
  if 1 ≤ d ∧ (d : ℝ) ≤ (R : ℝ) ^ τ ∧ Squarefree d ∧ Nat.Coprime d W then
    1 / (1 + B * (Real.log (d : ℝ) / Real.log (R : ℝ)))
  else 0

lemma mwt_of_pos {W R d : ℕ} {B τ : ℝ}
    (h : 1 ≤ d ∧ (d : ℝ) ≤ (R : ℝ) ^ τ ∧ Squarefree d ∧ Nat.Coprime d W) :
    mwt W B τ R d = 1 / (1 + B * (Real.log (d : ℝ) / Real.log (R : ℝ))) := by
  simp [mwt, h]

lemma mwt_of_neg {W R d : ℕ} {B τ : ℝ}
    (h : ¬ (1 ≤ d ∧ (d : ℝ) ≤ (R : ℝ) ^ τ ∧ Squarefree d ∧ Nat.Coprime d W)) :
    mwt W B τ R d = 0 := by
  simp [mwt, h]

lemma mwt_nonneg {W R d : ℕ} {B τ : ℝ} (hB : 0 ≤ B) (hR : 2 ≤ R) : 0 ≤ mwt W B τ R d := by
  unfold mwt; split_ifs with h
  · have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
    have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast h.1)
    positivity
  · exact le_rfl

lemma mwt_le_one {W R d : ℕ} {B τ : ℝ} (hB : 0 ≤ B) (hR : 2 ≤ R) : mwt W B τ R d ≤ 1 := by
  unfold mwt; split_ifs with h
  · have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
    have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast h.1)
    have hnn : 0 ≤ B * (Real.log (d : ℝ) / Real.log (R : ℝ)) := by positivity
    rw [div_le_one (by linarith)]; linarith
  · exact zero_le_one

lemma mwt_mul_le {W R a b : ℕ} {B τ : ℝ} (hB : 0 ≤ B) (hR : 2 ≤ R) :
    mwt W B τ R (a * b) ≤ mwt W B τ R a := by
  by_cases h : 1 ≤ a * b ∧ ((a * b : ℕ) : ℝ) ≤ (R : ℝ) ^ τ ∧ Squarefree (a * b) ∧ Nat.Coprime (a * b) W
  · have ha1 : 1 ≤ a := by
      by_contra h0; have ha0 : a = 0 := by omega
      subst ha0; simp at h
    have hb1 : 1 ≤ b := by
      by_contra h0; have hb0 : b = 0 := by omega
      subst hb0; simp at h
    have hale : a ≤ a * b := Nat.le_mul_of_pos_right a hb1
    have ha_cond : 1 ≤ a ∧ (a : ℝ) ≤ (R : ℝ) ^ τ ∧ Squarefree a ∧ Nat.Coprime a W :=
      ⟨ha1, (by exact_mod_cast hale : (a : ℝ) ≤ ((a * b : ℕ) : ℝ)).trans h.2.1,
        TZPS.squarefree_of_dvd h.2.2.1 (dvd_mul_right a b),
        h.2.2.2.coprime_dvd_left (dvd_mul_right a b)⟩
    rw [mwt_of_pos h, mwt_of_pos ha_cond]
    have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
    have hloga : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by exact_mod_cast ha1)
    have hlog_le : Real.log (a : ℝ) ≤ Real.log ((a * b : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast ha1) (by exact_mod_cast hale)
    have hden_pos : 0 < 1 + B * (Real.log (a : ℝ) / Real.log (R : ℝ)) := by positivity
    refine div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) hden_pos ?_
    have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_le hlogR.le) hB
    linarith
  · rw [mwt_of_neg h]
    exact mwt_nonneg hB hR

noncomputable def mI1 (W : ℕ) (B τ : ℝ) (R : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 R, (mwt W B τ R d) ^ 2 / (d.totient : ℝ)

noncomputable def mJ1 (W : ℕ) (B τ : ℝ) (R : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 R, mwt W B τ R d / (d.totient : ℝ)

noncomputable def mM1 (W : ℕ) (B τ : ℝ) (R : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 R, (Real.log (d : ℝ) / Real.log (R : ℝ)) * (mwt W B τ R d) ^ 2 / (d.totient : ℝ)

noncomputable def mV1 (W : ℕ) (B τ : ℝ) (R : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 R, (Real.log (d : ℝ) / Real.log (R : ℝ)) ^ 2 * (mwt W B τ R d) ^ 2 / (d.totient : ℝ)

lemma mM1_eq {W R : ℕ} {B τ : ℝ} (hB : 0 < B) (hR : 2 ≤ R) :
    mM1 W B τ R = (mJ1 W B τ R - mI1 W B τ R) / B := by
  unfold mM1 mJ1 mI1
  rw [← Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
  simp_rw [← div_eq_mul_inv]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
  have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
  have hphi : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd1
  by_cases hc : 1 ≤ d ∧ (d : ℝ) ≤ (R : ℝ) ^ τ ∧ Squarefree d ∧ Nat.Coprime d W
  · rw [mwt_of_pos hc]
    set t : ℝ := Real.log (d : ℝ) / Real.log (R : ℝ)
    have hden : 0 < 1 + B * t := by positivity
    field_simp [hB.ne', hden.ne', hphi.ne']
    ring
  · rw [mwt_of_neg hc]; simp

lemma mV1_le_sqfHarmonic {W R : ℕ} {B τ : ℝ} (hB : 0 < B) (_hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hR : 2 ≤ R) :
    mV1 W B τ R ≤ TZPS.sqfHarmonic W (Nat.floor ((R : ℝ) ^ τ)) / B ^ 2 := by
  unfold mV1 TZPS.sqfHarmonic
  rw [div_eq_mul_inv, Finset.sum_mul]
  simp_rw [← div_eq_mul_inv]
  set M : ℕ := Nat.floor ((R : ℝ) ^ τ)
  have hMR : M ≤ R := by
    apply Nat.floor_le_of_le
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ R by omega)) hτ1
  have hsub : (Finset.Icc 1 M).filter (fun d => Squarefree d ∧ Nat.Coprime d W) ⊆ Finset.Icc 1 R := by
    intro d hd
    have hI := (mem_filter.mp hd).1
    exact mem_Icc.mpr ⟨(mem_Icc.mp hI).1, (mem_Icc.mp hI).2.trans hMR⟩
  have hsupp : ∑ d ∈ Finset.Icc 1 R,
        (Real.log (d : ℝ) / Real.log (R : ℝ)) ^ 2 * (mwt W B τ R d) ^ 2 / (d.totient : ℝ) =
      ∑ d ∈ (Finset.Icc 1 M).filter (fun d => Squarefree d ∧ Nat.Coprime d W),
        (Real.log (d : ℝ) / Real.log (R : ℝ)) ^ 2 * (mwt W B τ R d) ^ 2 / (d.totient : ℝ) := by
    symm
    refine Finset.sum_subset hsub fun d hd hd' => ?_
    have hneg : ¬ (1 ≤ d ∧ (d : ℝ) ≤ (R : ℝ) ^ τ ∧ Squarefree d ∧ Nat.Coprime d W) := by
      intro hc
      apply hd'
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hc.1, Nat.le_floor hc.2.1⟩, hc.2.2.1, hc.2.2.2⟩
    rw [mwt_of_neg hneg]; simp
  rw [hsupp]
  refine Finset.sum_le_sum fun d hd => ?_
  obtain ⟨hI, hsq, hcop⟩ := mem_filter.mp hd
  have hd1 : 1 ≤ d := (mem_Icc.mp hI).1
  have hdle : (d : ℝ) ≤ (R : ℝ) ^ τ :=
    (by exact_mod_cast (mem_Icc.mp hI).2 : (d : ℝ) ≤ (M : ℝ)).trans (Nat.floor_le (by positivity))
  have hc : 1 ≤ d ∧ (d : ℝ) ≤ (R : ℝ) ^ τ ∧ Squarefree d ∧ Nat.Coprime d W := ⟨hd1, hdle, hsq, hcop⟩
  rw [mwt_of_pos hc]
  have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
  have hphi : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd1
  set t : ℝ := Real.log (d : ℝ) / Real.log (R : ℝ)
  have ht0 : 0 ≤ t := div_nonneg hlogd hlogR.le
  have hden : 0 < 1 + B * t := by positivity
  have hbt : (B * t) ^ 2 ≤ (1 + B * t) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hstep : t ^ 2 * (1 / (1 + B * t)) ^ 2 ≤ 1 / B ^ 2 := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (sq_pos_of_pos hden) (sq_pos_of_pos hB)]
    nlinarith
  calc t ^ 2 * (1 / (1 + B * t)) ^ 2 / (d.totient : ℝ)
      ≤ (1 / B ^ 2) / (d.totient : ℝ) := div_le_div_of_nonneg_right hstep hphi.le
    _ = (1 / (d.totient : ℝ)) / B ^ 2 := by ring

private lemma riemann_inv_sq_bounds {B τ : ℝ} (hB : 0 < B) (hτ : 0 < τ) (Q : ℕ) (hQ : 1 ≤ Q) :
    let Δ := τ / (Q : ℝ)
    let t := fun j : ℕ => (j : ℝ) * Δ
    (1 - 1 / (1 + B * τ)) / B - Δ ≤ ∑ j ∈ Finset.range Q, Δ / (1 + B * t (j + 1)) ^ 2 ∧
    ∑ j ∈ Finset.range Q, Δ / (1 + B * t j) ^ 2 ≤ (1 - 1 / (1 + B * τ)) / B + Δ := by
  intro Δ t
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hΔ : 0 < Δ := div_pos hτ hQpos
  have ht_pos : ∀ j : ℕ, 0 < 1 + B * t j := fun j => by dsimp only [t]; positivity
  have hstep : ∀ j : ℕ,
      Δ / (1 + B * t (j + 1)) ^ 2 ≤ (1 / (1 + B * t j) - 1 / (1 + B * t (j + 1))) / B ∧
      (1 / (1 + B * t j) - 1 / (1 + B * t (j + 1))) / B ≤ Δ / (1 + B * t j) ^ 2 := by
    intro j
    have hdiff : t (j + 1) - t j = Δ := by dsimp only [t]; push_cast; ring
    have h1 := ht_pos j
    have h2 := ht_pos (j + 1)
    have hle : 1 + B * t j ≤ 1 + B * t (j + 1) := by dsimp only [t]; push_cast; nlinarith
    have hid : (1 / (1 + B * t j) - 1 / (1 + B * t (j + 1))) / B =
        Δ / ((1 + B * t j) * (1 + B * t (j + 1))) := by
      have hsub : (1 + B * t (j + 1)) - (1 + B * t j) = B * Δ := by
        calc (1 + B * t (j + 1)) - (1 + B * t j) = B * (t (j + 1) - t j) := by ring
          _ = B * Δ := by rw [hdiff]
      field_simp [hB.ne', h1.ne', h2.ne']
      linarith
    rw [hid]
    constructor
    · apply div_le_div_of_nonneg_left hΔ.le (mul_pos h1 h2)
      nlinarith
    · apply div_le_div_of_nonneg_left hΔ.le (sq_pos_of_pos h1)
      nlinarith
  have htel : ∑ j ∈ Finset.range Q, (1 / (1 + B * t j) - 1 / (1 + B * t (j + 1))) / B =
      (1 - 1 / (1 + B * τ)) / B := by
    simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
    congr 1
    have ht0 : t 0 = 0 := by simp [t]
    have htQ : t Q = τ := by dsimp only [t, Δ]; field_simp [hQpos.ne']
    have hsum := Finset.sum_range_sub' (fun j => 1 / (1 + B * t j)) Q
    rw [ht0, htQ] at hsum
    simpa using hsum
  have hsum_lo : ∑ j ∈ Finset.range Q, Δ / (1 + B * t (j + 1)) ^ 2 ≤ (1 - 1 / (1 + B * τ)) / B :=
    (Finset.sum_le_sum fun j _ => (hstep j).1).trans_eq htel
  have hsum_hi : (1 - 1 / (1 + B * τ)) / B ≤ ∑ j ∈ Finset.range Q, Δ / (1 + B * t j) ^ 2 :=
    htel.symm.le.trans (Finset.sum_le_sum fun j _ => (hstep j).2)
  have hgap : (∑ j ∈ Finset.range Q, Δ / (1 + B * t j) ^ 2) -
      (∑ j ∈ Finset.range Q, Δ / (1 + B * t (j + 1)) ^ 2) ≤ Δ := by
    rw [← Finset.sum_sub_distrib]
    have hsum := Finset.sum_range_sub' (fun j => Δ / (1 + B * t j) ^ 2) Q
    rw [hsum]
    have ht0 : t 0 = 0 := by simp [t]
    rw [ht0]
    have hnn : 0 ≤ Δ / (1 + B * t Q) ^ 2 := div_nonneg hΔ.le (sq_nonneg _)
    norm_num; linarith
  constructor <;> linarith

private lemma riemann_inv_bounds {B τ : ℝ} (hB : 0 < B) (hτ : 0 < τ) (Q : ℕ) (hQ : 1 ≤ Q) :
    let Δ := τ / (Q : ℝ)
    let t := fun j : ℕ => (j : ℝ) * Δ
    Real.log (1 + B * τ) / B - Δ ≤ ∑ j ∈ Finset.range Q, Δ / (1 + B * t (j + 1)) ∧
    ∑ j ∈ Finset.range Q, Δ / (1 + B * t j) ≤ Real.log (1 + B * τ) / B + Δ := by
  intro Δ t
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hΔ : 0 < Δ := div_pos hτ hQpos
  have ht_pos : ∀ j : ℕ, 0 < 1 + B * t j := fun j => by dsimp only [t]; positivity
  have hstep : ∀ j : ℕ,
      Δ / (1 + B * t (j + 1)) ≤ (Real.log (1 + B * t (j + 1)) - Real.log (1 + B * t j)) / B ∧
      (Real.log (1 + B * t (j + 1)) - Real.log (1 + B * t j)) / B ≤ Δ / (1 + B * t j) := by
    intro j
    have hdiff : t (j + 1) - t j = Δ := by dsimp only [t]; push_cast; ring
    have h1 := ht_pos j
    have h2 := ht_pos (j + 1)
    have hsub : (1 + B * t (j + 1)) - (1 + B * t j) = B * Δ := by
      calc (1 + B * t (j + 1)) - (1 + B * t j) = B * (t (j + 1) - t j) := by ring
        _ = B * Δ := by rw [hdiff]
    constructor
    · rw [div_le_div_iff₀ h2 hB]
      have hratio : 0 < (1 + B * t j) / (1 + B * t (j + 1)) := div_pos h1 h2
      have hlog := Real.log_le_sub_one_of_pos hratio
      rw [Real.log_div h1.ne' h2.ne'] at hlog
      have hcalc : 1 - (1 + B * t j) / (1 + B * t (j + 1)) = B * Δ / (1 + B * t (j + 1)) := by
        field_simp [h2.ne']; linarith
      have hlog2 : B * Δ / (1 + B * t (j + 1)) ≤ Real.log (1 + B * t (j + 1)) - Real.log (1 + B * t j) := by
        linarith
      rw [div_le_iff₀ h2] at hlog2
      linarith
    · rw [div_le_div_iff₀ hB h1]
      have hratio : 0 < (1 + B * t (j + 1)) / (1 + B * t j) := div_pos h2 h1
      have hlog := Real.log_le_sub_one_of_pos hratio
      rw [Real.log_div h2.ne' h1.ne'] at hlog
      have hcalc : (1 + B * t (j + 1)) / (1 + B * t j) - 1 = B * Δ / (1 + B * t j) := by
        field_simp [h1.ne']; linarith
      have hlog2 : Real.log (1 + B * t (j + 1)) - Real.log (1 + B * t j) ≤ B * Δ / (1 + B * t j) := by
        linarith
      rw [le_div_iff₀ h1] at hlog2
      linarith
  have htel : ∑ j ∈ Finset.range Q, (Real.log (1 + B * t (j + 1)) - Real.log (1 + B * t j)) / B =
      Real.log (1 + B * τ) / B := by
    simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
    congr 1
    have ht0 : t 0 = 0 := by simp [t]
    have htQ : t Q = τ := by dsimp only [t, Δ]; field_simp [hQpos.ne']
    have hsum := Finset.sum_range_sub (fun j => Real.log (1 + B * t j)) Q
    rw [ht0, htQ] at hsum
    simpa using hsum
  have hsum_lo : ∑ j ∈ Finset.range Q, Δ / (1 + B * t (j + 1)) ≤ Real.log (1 + B * τ) / B :=
    (Finset.sum_le_sum fun j _ => (hstep j).1).trans_eq htel
  have hsum_hi : Real.log (1 + B * τ) / B ≤ ∑ j ∈ Finset.range Q, Δ / (1 + B * t j) :=
    htel.symm.le.trans (Finset.sum_le_sum fun j _ => (hstep j).2)
  have hgap : (∑ j ∈ Finset.range Q, Δ / (1 + B * t j)) -
      (∑ j ∈ Finset.range Q, Δ / (1 + B * t (j + 1))) ≤ Δ := by
    rw [← Finset.sum_sub_distrib]
    have hsum := Finset.sum_range_sub' (fun j => Δ / (1 + B * t j)) Q
    rw [hsum]
    have ht0 : t 0 = 0 := by simp [t]
    rw [ht0]
    have hnn : 0 ≤ Δ / (1 + B * t Q) := div_nonneg hΔ.le (ht_pos Q).le
    norm_num; linarith
  constructor <;> linarith

private lemma sharp_block_sums {W R Q : ℕ} {B τ CW : ℝ}
    (hB : 0 < B) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hQ : 1 ≤ Q) (hR2 : 2 ≤ R) (_hCW : 0 ≤ CW)
    (hsqf : ∀ u : ℕ, 1 ≤ u →
      |TZPS.sqfHarmonic W u - ((W.totient : ℝ) / (W : ℝ)) * Real.log (u : ℝ)| ≤ CW)
    (_hΔL : 2 ≤ (τ / (Q : ℝ)) * Real.log (R : ℝ)) :
    let Δ := τ / (Q : ℝ)
    let L := Real.log (R : ℝ)
    let cW := (W.totient : ℝ) / (W : ℝ)
    let t := fun j : ℕ => (j : ℝ) * Δ
    let u := fun j : ℕ => Nat.floor (Real.exp (t j * L))
    mI1 W B τ R = 1 + ∑ j ∈ Finset.range Q, ∑ d ∈ Finset.Ioc (u j) (u (j + 1)), (mwt W B τ R d) ^ 2 / (d.totient : ℝ) ∧
    mJ1 W B τ R = 1 + ∑ j ∈ Finset.range Q, ∑ d ∈ Finset.Ioc (u j) (u (j + 1)), mwt W B τ R d / (d.totient : ℝ) ∧
    (∀ j < Q, (cW * Δ * L - (2 * CW + 2)) / (1 + B * t (j + 1)) ^ 2 ≤
      ∑ d ∈ Finset.Ioc (u j) (u (j + 1)), (mwt W B τ R d) ^ 2 / (d.totient : ℝ)) ∧
    (∀ j < Q, (∑ d ∈ Finset.Ioc (u j) (u (j + 1)), (mwt W B τ R d) ^ 2 / (d.totient : ℝ)) ≤
      (cW * Δ * L + (2 * CW + 2)) / (1 + B * t j) ^ 2) ∧
    (∀ j < Q, (cW * Δ * L - (2 * CW + 2)) / (1 + B * t (j + 1)) ≤
      ∑ d ∈ Finset.Ioc (u j) (u (j + 1)), mwt W B τ R d / (d.totient : ℝ)) ∧
    (∀ j < Q, (∑ d ∈ Finset.Ioc (u j) (u (j + 1)), mwt W B τ R d / (d.totient : ℝ)) ≤
      (cW * Δ * L + (2 * CW + 2)) / (1 + B * t j)) := by
  intro Δ L cW t u
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hΔ : 0 < Δ := div_pos hτ0 hQpos
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hu0 : u 0 = 1 := by simp [u, t]
  have hu_mono : ∀ j, u j ≤ u (j + 1) := fun j => by
    apply Nat.floor_mono
    apply Real.exp_le_exp.mpr
    have : t j ≤ t (j + 1) := by dsimp only [t]; push_cast; linarith
    exact mul_le_mul_of_nonneg_right this hL.le
  have hu_ge1 : ∀ j, 1 ≤ u j := fun j => by
    have : 1 ≤ Real.exp (t j * L) := Real.one_le_exp (by dsimp only [t]; positivity)
    exact Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr this).ne'
  have huQ : u Q = Nat.floor ((R : ℝ) ^ τ) := by
    dsimp only [u, t, Δ, L]
    have h1 : (Q : ℝ) * (τ / (Q : ℝ)) = τ := by field_simp [hQpos.ne']
    rw [h1, Real.rpow_def_of_pos hR_pos, mul_comm]
  have huQ_le_R : u Q ≤ R := by
    rw [huQ]
    apply Nat.floor_le_of_le
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ R by omega)) hτ1
  have hmwt1 : mwt W B τ R 1 = 1 := by
    have h1le : (1 : ℝ) ≤ (R : ℝ) ^ τ := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ R by omega)) hτ0.le
    rw [mwt_of_pos ⟨le_rfl, h1le, squarefree_one, Nat.coprime_one_left W⟩]
    simp
  have hpart : ∀ f : ℕ → ℝ, (∀ d, u Q < d → f d = 0) →
      ∑ d ∈ Finset.Icc 1 R, f d = f 1 + ∑ j ∈ Finset.range Q, ∑ d ∈ Finset.Ioc (u j) (u (j + 1)), f d := by
    intro f hf0
    have h1 : ∑ d ∈ Finset.Icc 1 R, f d = ∑ d ∈ Finset.Icc 1 (u Q), f d := by
      symm
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right huQ_le_R) fun d hd hd' => ?_
      have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
      have hgt : u Q < d := by
        by_contra hle; exact hd' (mem_Icc.mpr ⟨hd1, by omega⟩)
      exact hf0 d hgt
    rw [h1]
    have h2 : ∑ d ∈ Finset.Icc 1 (u Q), f d = f 1 + ∑ d ∈ Finset.Ioc 1 (u Q), f d := by
      have h := Finset.add_sum_Ioc_eq_sum_Icc (f := f) (hu_ge1 Q)
      exact h.symm
    rw [h2]; congr 1
    have htel : ∀ n : ℕ, ∑ j ∈ Finset.range n, ∑ d ∈ Finset.Ioc (u j) (u (j + 1)), f d =
        ∑ d ∈ Finset.Ioc (u 0) (u n), f d := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        have hu0n : u 0 ≤ u n := by
          have : 1 ≤ u n := hu_ge1 n; omega
        have hun : u n ≤ u (n + 1) := hu_mono n
        have hdisj : Disjoint (Finset.Ioc (u 0) (u n)) (Finset.Ioc (u n) (u (n + 1))) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [mem_Ioc] at hx1 hx2; omega
        have hunion : Finset.Ioc (u 0) (u n) ∪ Finset.Ioc (u n) (u (n + 1)) = Finset.Ioc (u 0) (u (n + 1)) := by
          ext x; simp only [mem_union, mem_Ioc]; omega
        rw [← Finset.sum_union hdisj, hunion]
    rw [htel Q, hu0]
  have hI1_eq : mI1 W B τ R = 1 + ∑ j ∈ Finset.range Q, ∑ d ∈ Finset.Ioc (u j) (u (j + 1)),
      (mwt W B τ R d) ^ 2 / (d.totient : ℝ) := by
    unfold mI1
    have h := hpart (fun d => (mwt W B τ R d) ^ 2 / (d.totient : ℝ)) fun d hd => by
      have hneg : ¬ (1 ≤ d ∧ (d : ℝ) ≤ (R : ℝ) ^ τ ∧ Squarefree d ∧ Nat.Coprime d W) := by
        intro hc
        have : d ≤ u Q := huQ ▸ Nat.le_floor hc.2.1
        omega
      rw [mwt_of_neg hneg]; simp
    rw [hmwt1] at h; simpa using h
  have hJ1_eq : mJ1 W B τ R = 1 + ∑ j ∈ Finset.range Q, ∑ d ∈ Finset.Ioc (u j) (u (j + 1)),
      mwt W B τ R d / (d.totient : ℝ) := by
    unfold mJ1
    have h := hpart (fun d => mwt W B τ R d / (d.totient : ℝ)) fun d hd => by
      have hneg : ¬ (1 ≤ d ∧ (d : ℝ) ≤ (R : ℝ) ^ τ ∧ Squarefree d ∧ Nat.Coprime d W) := by
        intro hc
        have : d ≤ u Q := huQ ▸ Nat.le_floor hc.2.1
        omega
      rw [mwt_of_neg hneg]; simp
    rw [hmwt1] at h; simpa using h
  have hblk_sqf : ∀ j < Q,
      ∑ d ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W),
        (1 : ℝ) / (d.totient : ℝ) = TZPS.sqfHarmonic W (u (j + 1)) - TZPS.sqfHarmonic W (u j) := by
    intro j _
    unfold TZPS.sqfHarmonic
    have hsub : (Finset.Icc 1 (u j)).filter (fun d => Squarefree d ∧ Nat.Coprime d W) ⊆
        (Finset.Icc 1 (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W) :=
      Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (hu_mono j))
    have hsdiff : ((Finset.Icc 1 (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W)) \
        ((Finset.Icc 1 (u j)).filter (fun d => Squarefree d ∧ Nat.Coprime d W)) =
        (Finset.Ioc (u j) (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W) := by
      ext d; simp only [mem_sdiff, mem_filter, mem_Icc, mem_Ioc]
      have h1 := hu_ge1 j
      constructor
      · rintro ⟨⟨⟨hd1, hd2⟩, hsq, hcop⟩, hnot⟩
        refine ⟨⟨?_, hd2⟩, hsq, hcop⟩
        by_contra hle
        exact hnot ⟨⟨hd1, by omega⟩, hsq, hcop⟩
      · rintro ⟨⟨hd1, hd2⟩, hsq, hcop⟩
        exact ⟨⟨⟨by omega, hd2⟩, hsq, hcop⟩, fun h => by omega⟩
    have := Finset.sum_sdiff hsub (f := fun d : ℕ => (1 : ℝ) / (d.totient : ℝ))
    rw [hsdiff] at this; linarith
  have hlog_u : ∀ j, t j * L - 1 ≤ Real.log (u j : ℝ) ∧ Real.log (u j : ℝ) ≤ t j * L := by
    intro j
    have hexp_ge1 : 1 ≤ Real.exp (t j * L) := Real.one_le_exp (by dsimp only [t]; positivity)
    have hle : (u j : ℝ) ≤ Real.exp (t j * L) := Nat.floor_le (by positivity)
    have hgt : Real.exp (t j * L) - 1 < (u j : ℝ) := by linarith [Nat.lt_floor_add_one (Real.exp (t j * L))]
    have huj1 : (1 : ℝ) ≤ (u j : ℝ) := by exact_mod_cast hu_ge1 j
    constructor
    · have hhalf : Real.exp (t j * L - 1) ≤ (u j : ℝ) := by
        rw [Real.exp_sub]
        have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        by_cases hbig : 2 ≤ Real.exp (t j * L)
        · have hdiv : Real.exp (t j * L) / Real.exp 1 ≤ Real.exp (t j * L) / 2 :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) he2
          linarith
        · have hdiv : Real.exp (t j * L) / Real.exp 1 ≤ 1 := by
            rw [div_le_one (Real.exp_pos 1)]
            linarith [Real.exp_one_gt_d9]
          linarith
      have h1 := Real.log_le_log (Real.exp_pos _) hhalf
      rwa [Real.log_exp] at h1
    · have h1 := Real.log_le_log (by linarith) hle
      rwa [Real.log_exp] at h1
  have hblk_cnt : ∀ j < Q,
      |(TZPS.sqfHarmonic W (u (j + 1)) - TZPS.sqfHarmonic W (u j)) - cW * Δ * L| ≤ 2 * CW + 2 := by
    intro j _
    have ha1 := hsqf (u (j + 1)) (hu_ge1 (j + 1))
    have ha2 := hsqf (u j) (hu_ge1 j)
    have hl1 := hlog_u (j + 1)
    have hl2 := hlog_u j
    have hdt : t (j + 1) * L - t j * L = Δ * L := by dsimp only [t]; push_cast; ring
    have hcW_le1 : cW ≤ 1 := by
      dsimp only [cW]
      by_cases hW0 : W = 0
      · simp [hW0]
      · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hW0)]
        exact_mod_cast Nat.totient_le W
    have hcW_nn : 0 ≤ cW := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [abs_le] at ha1 ha2 ⊢
    constructor <;> nlinarith
  have hwt_blk : ∀ j < Q, ∀ d ∈ Finset.Ioc (u j) (u (j + 1)), Squarefree d → Nat.Coprime d W →
      1 / (1 + B * t (j + 1)) ≤ mwt W B τ R d ∧ mwt W B τ R d ≤ 1 / (1 + B * t j) := by
    intro j hjQ d hdI hsq hcop
    obtain ⟨hgt, hle⟩ := mem_Ioc.mp hdI
    have hd1 : 1 ≤ d := by have := hu_ge1 j; omega
    have htj1_le : t (j + 1) ≤ τ := by
      dsimp only [t, Δ]
      have hjle : ((j + 1 : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (show j + 1 ≤ Q by omega)
      calc ((j + 1 : ℕ) : ℝ) * (τ / (Q : ℝ)) ≤ (Q : ℝ) * (τ / (Q : ℝ)) :=
            mul_le_mul_of_nonneg_right hjle hΔ.le
        _ = τ := by field_simp [hQpos.ne']
    have hd_rpow : (d : ℝ) ≤ (R : ℝ) ^ τ := by
      have h1 : (d : ℝ) ≤ (u (j + 1) : ℝ) := by exact_mod_cast hle
      have h2 : (u (j + 1) : ℝ) ≤ Real.exp (t (j + 1) * L) := Nat.floor_le (by positivity)
      have h3 : Real.exp (t (j + 1) * L) ≤ Real.exp (τ * L) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right htj1_le hL.le)
      have h4 : Real.exp (τ * L) = (R : ℝ) ^ τ := by
        dsimp only [L]; rw [Real.rpow_def_of_pos hR_pos, mul_comm]
      linarith
    rw [mwt_of_pos ⟨hd1, hd_rpow, hsq, hcop⟩]
    have hlog_le : Real.log (d : ℝ) / L ≤ t (j + 1) := by
      rw [div_le_iff₀ hL]
      have h1 : (d : ℝ) ≤ Real.exp (t (j + 1) * L) :=
        (by exact_mod_cast hle : (d : ℝ) ≤ (u (j + 1) : ℝ)).trans (Nat.floor_le (by positivity))
      have h2 := Real.log_le_log (by exact_mod_cast hd1) h1
      rwa [Real.log_exp] at h2
    have hlog_ge : t j ≤ Real.log (d : ℝ) / L := by
      rw [le_div_iff₀ hL]
      have h1 : Real.exp (t j * L) < (d : ℝ) := by
        have hlt : Real.exp (t j * L) < ((u j + 1 : ℕ) : ℝ) := by
          push_cast; exact Nat.lt_floor_add_one _
        have hle' : ((u j + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show u j + 1 ≤ d by omega)
        linarith
      have h2 := Real.log_le_log (Real.exp_pos _) h1.le
      rwa [Real.log_exp] at h2
    have hposj : 0 < 1 + B * t j := by dsimp only [t]; positivity
    have hposd : 0 < 1 + B * (Real.log (d : ℝ) / L) := by
      have : 0 ≤ Real.log (d : ℝ) / L := div_nonneg (Real.log_nonneg (by exact_mod_cast hd1)) hL.le
      positivity
    constructor
    · refine div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) hposd ?_
      have := mul_le_mul_of_nonneg_left hlog_le hB.le; linarith
    · refine div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) hposj ?_
      have := mul_le_mul_of_nonneg_left hlog_ge hB.le; linarith
  have hI_lo : ∀ j < Q, (cW * Δ * L - (2 * CW + 2)) / (1 + B * t (j + 1)) ^ 2 ≤
      ∑ d ∈ Finset.Ioc (u j) (u (j + 1)), (mwt W B τ R d) ^ 2 / (d.totient : ℝ) := by
    intro j hjQ
    have hfilt : (∑ d ∈ Finset.Ioc (u j) (u (j + 1)), (mwt W B τ R d) ^ 2 / (d.totient : ℝ)) =
        ∑ d ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W),
          (mwt W B τ R d) ^ 2 / (d.totient : ℝ) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs with h
      · rfl
      · rw [mwt_of_neg (fun hc => h ⟨hc.2.2.1, hc.2.2.2⟩)]; simp
    rw [hfilt]
    have h1 : (1 / (1 + B * t (j + 1))) ^ 2 * (TZPS.sqfHarmonic W (u (j + 1)) - TZPS.sqfHarmonic W (u j)) ≤
        ∑ d ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W),
          (mwt W B τ R d) ^ 2 / (d.totient : ℝ) := by
      rw [← hblk_sqf j hjQ, Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      obtain ⟨hdI, hsq, hcop⟩ := mem_filter.mp hd
      have hsq_le := pow_le_pow_left₀ (by dsimp only [t]; positivity) (hwt_blk j hjQ d hdI hsq hcop).1 2
      rw [mul_one_div]; exact div_le_div_of_nonneg_right hsq_le (Nat.cast_nonneg _)
    have hcnt := (abs_le.mp (hblk_cnt j hjQ)).1
    have h2 := mul_le_mul_of_nonneg_left
      (by linarith : cW * Δ * L - (2 * CW + 2) ≤ TZPS.sqfHarmonic W (u (j + 1)) - TZPS.sqfHarmonic W (u j))
      (by dsimp only [t]; positivity : 0 ≤ (1 / (1 + B * t (j + 1))) ^ 2)
    have hre : (1 / (1 + B * t (j + 1))) ^ 2 * (cW * Δ * L - (2 * CW + 2)) =
        (cW * Δ * L - (2 * CW + 2)) / (1 + B * t (j + 1)) ^ 2 := by
      rw [div_pow, one_pow, one_div_mul_eq_div]
    exact (hre ▸ h2).trans h1
  have hI_hi : ∀ j < Q, (∑ d ∈ Finset.Ioc (u j) (u (j + 1)), (mwt W B τ R d) ^ 2 / (d.totient : ℝ)) ≤
      (cW * Δ * L + (2 * CW + 2)) / (1 + B * t j) ^ 2 := by
    intro j hjQ
    have hfilt : (∑ d ∈ Finset.Ioc (u j) (u (j + 1)), (mwt W B τ R d) ^ 2 / (d.totient : ℝ)) =
        ∑ d ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W),
          (mwt W B τ R d) ^ 2 / (d.totient : ℝ) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs with h
      · rfl
      · rw [mwt_of_neg (fun hc => h ⟨hc.2.2.1, hc.2.2.2⟩)]; simp
    rw [hfilt]
    have h1 : (∑ d ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W),
          (mwt W B τ R d) ^ 2 / (d.totient : ℝ)) ≤
        (1 / (1 + B * t j)) ^ 2 * (TZPS.sqfHarmonic W (u (j + 1)) - TZPS.sqfHarmonic W (u j)) := by
      rw [← hblk_sqf j hjQ, Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      obtain ⟨hdI, hsq, hcop⟩ := mem_filter.mp hd
      have hsq_le := pow_le_pow_left₀ (mwt_nonneg hB.le hR2) (hwt_blk j hjQ d hdI hsq hcop).2 2
      rw [mul_one_div]; exact div_le_div_of_nonneg_right hsq_le (Nat.cast_nonneg _)
    have hcnt := (abs_le.mp (hblk_cnt j hjQ)).2
    have h2 := mul_le_mul_of_nonneg_left
      (by linarith : TZPS.sqfHarmonic W (u (j + 1)) - TZPS.sqfHarmonic W (u j) ≤ cW * Δ * L + (2 * CW + 2))
      (by dsimp only [t]; positivity : 0 ≤ (1 / (1 + B * t j)) ^ 2)
    have hre : (1 / (1 + B * t j)) ^ 2 * (cW * Δ * L + (2 * CW + 2)) =
        (cW * Δ * L + (2 * CW + 2)) / (1 + B * t j) ^ 2 := by
      rw [div_pow, one_pow, one_div_mul_eq_div]
    exact h1.trans (h2.trans_eq hre)
  have hJ_lo : ∀ j < Q, (cW * Δ * L - (2 * CW + 2)) / (1 + B * t (j + 1)) ≤
      ∑ d ∈ Finset.Ioc (u j) (u (j + 1)), mwt W B τ R d / (d.totient : ℝ) := by
    intro j hjQ
    have hfilt : (∑ d ∈ Finset.Ioc (u j) (u (j + 1)), mwt W B τ R d / (d.totient : ℝ)) =
        ∑ d ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W),
          mwt W B τ R d / (d.totient : ℝ) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs with h
      · rfl
      · rw [mwt_of_neg (fun hc => h ⟨hc.2.2.1, hc.2.2.2⟩)]; simp
    rw [hfilt]
    have h1 : (1 / (1 + B * t (j + 1))) * (TZPS.sqfHarmonic W (u (j + 1)) - TZPS.sqfHarmonic W (u j)) ≤
        ∑ d ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W),
          mwt W B τ R d / (d.totient : ℝ) := by
      rw [← hblk_sqf j hjQ, Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      obtain ⟨hdI, hsq, hcop⟩ := mem_filter.mp hd
      rw [mul_one_div]; exact div_le_div_of_nonneg_right (hwt_blk j hjQ d hdI hsq hcop).1 (Nat.cast_nonneg _)
    have hcnt := (abs_le.mp (hblk_cnt j hjQ)).1
    have h2 := mul_le_mul_of_nonneg_left
      (by linarith : cW * Δ * L - (2 * CW + 2) ≤ TZPS.sqfHarmonic W (u (j + 1)) - TZPS.sqfHarmonic W (u j))
      (by dsimp only [t]; positivity : 0 ≤ 1 / (1 + B * t (j + 1)))
    rw [one_div_mul_eq_div] at h2
    exact h2.trans h1
  have hJ_hi : ∀ j < Q, (∑ d ∈ Finset.Ioc (u j) (u (j + 1)), mwt W B τ R d / (d.totient : ℝ)) ≤
      (cW * Δ * L + (2 * CW + 2)) / (1 + B * t j) := by
    intro j hjQ
    have hfilt : (∑ d ∈ Finset.Ioc (u j) (u (j + 1)), mwt W B τ R d / (d.totient : ℝ)) =
        ∑ d ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W),
          mwt W B τ R d / (d.totient : ℝ) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs with h
      · rfl
      · rw [mwt_of_neg (fun hc => h ⟨hc.2.2.1, hc.2.2.2⟩)]; simp
    rw [hfilt]
    have h1 : (∑ d ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W),
          mwt W B τ R d / (d.totient : ℝ)) ≤
        (1 / (1 + B * t j)) * (TZPS.sqfHarmonic W (u (j + 1)) - TZPS.sqfHarmonic W (u j)) := by
      rw [← hblk_sqf j hjQ, Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      obtain ⟨hdI, hsq, hcop⟩ := mem_filter.mp hd
      rw [mul_one_div]; exact div_le_div_of_nonneg_right (hwt_blk j hjQ d hdI hsq hcop).2 (Nat.cast_nonneg _)
    have hcnt := (abs_le.mp (hblk_cnt j hjQ)).2
    have h2 := mul_le_mul_of_nonneg_left
      (by linarith : TZPS.sqfHarmonic W (u (j + 1)) - TZPS.sqfHarmonic W (u j) ≤ cW * Δ * L + (2 * CW + 2))
      (by dsimp only [t]; positivity : 0 ≤ 1 / (1 + B * t j))
    exact h1.trans (h2.trans_eq (one_div_mul_eq_div _ _))
  exact ⟨hI1_eq, hJ1_eq, hI_lo, hI_hi, hJ_lo, hJ_hi⟩

set_option maxHeartbeats 800000 in
/-- Sharp `(1 +- eps)` asymptotic bounds for `mI1`, `mJ1`, and `mV1` for all large `R`. -/
lemma exists_R0_sharp_wt_bounds {W : ℕ} (hW : 1 ≤ W) {B τ ε : ℝ}
    (hB : 0 < B) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hBτ : 1 ≤ B * τ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    ∃ R0 : ℕ, 100 ≤ R0 ∧ ∀ R : ℕ, R0 ≤ R →
      let cW := (W.totient : ℝ) / (W : ℝ)
      let L := Real.log (R : ℝ)
      (1 - ε) * cW * L * (1 - 1 / (1 + B * τ)) / B ≤ mI1 W B τ R ∧
      mI1 W B τ R ≤ (1 + ε) * cW * L * (1 - 1 / (1 + B * τ)) / B ∧
      (1 - ε) * cW * L * Real.log (1 + B * τ) / B ≤ mJ1 W B τ R ∧
      mJ1 W B τ R ≤ (1 + ε) * cW * L * Real.log (1 + B * τ) / B ∧
      mV1 W B τ R ≤ (1 + ε) * cW * L * τ / B ^ 2 := by
  obtain ⟨CW, hCW, hsqf⟩ := TZPS.sqfHarmonic_approx hW
  set cW : ℝ := (W.totient : ℝ) / (W : ℝ)
  have hcW : 0 < cW := div_pos (by exact_mod_cast Nat.totient_pos.mpr hW) (by exact_mod_cast hW)
  have hIcoef_ge : 1 / (2 * B) ≤ (1 - 1 / (1 + B * τ)) / B := by
    have h1 : 1 / (1 + B * τ) ≤ 1 / 2 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); linarith
    rw [div_le_div_iff₀ (by positivity) hB]; nlinarith
  have hJcoef_ge : 1 / (2 * B) ≤ Real.log (1 + B * τ) / B := by
    have h2 : (2 : ℝ) ≤ 1 + B * τ := by linarith
    have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at this; linarith
    have hl : (1 / 2 : ℝ) ≤ Real.log (1 + B * τ) := hl2.trans (Real.log_le_log (by norm_num) h2)
    rw [div_le_div_iff₀ (by positivity) hB]; nlinarith
  set Q : ℕ := max 1 (Nat.ceil (4 * B * τ / ε))
  have hQ1 : 1 ≤ Q := le_max_left _ _
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
  set Δ : ℝ := τ / (Q : ℝ)
  have hΔ : 0 < Δ := div_pos hτ0 hQpos
  have hΔ_small : Δ ≤ ε / (4 * B) := by
    have hQge : 4 * B * τ / ε ≤ (Q : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    dsimp only [Δ]
    rw [div_le_div_iff₀ hQpos (by positivity)]
    rw [div_le_iff₀ hε0] at hQge
    nlinarith
  have hΔ_le_I : Δ ≤ (ε / 2) * ((1 - 1 / (1 + B * τ)) / B) := by
    have h1 : (ε / 2) * (1 / (2 * B)) = ε / (4 * B) := by ring
    exact hΔ_small.trans (h1 ▸ mul_le_mul_of_nonneg_left hIcoef_ge (by positivity))
  have hΔ_le_J : Δ ≤ (ε / 2) * (Real.log (1 + B * τ) / B) := by
    have h1 : (ε / 2) * (1 / (2 * B)) = ε / (4 * B) := by ring
    exact hΔ_small.trans (h1 ▸ mul_le_mul_of_nonneg_left hJcoef_ge (by positivity))
  set errC : ℝ := (Q : ℝ) * (2 * CW + 2) + 1
  have herrC_pos : 0 < errC := by dsimp only [errC]; positivity
  obtain ⟨L0, hL0⟩ := exists_nat_gt (max (max (2 / Δ) (4 * B * errC / (ε * cW))) (max (CW / (ε * cW * τ)) 10))
  obtain ⟨R0, hR0⟩ := exists_nat_gt (Real.exp (L0 : ℝ) + 100)
  refine ⟨max R0 100, le_max_right _ _, fun R hR => ?_⟩
  have hR100 : 100 ≤ R := le_trans (le_max_right _ _) hR
  have hR2 : 2 ≤ R := by omega
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hR_gt : Real.exp (L0 : ℝ) < (R : ℝ) := by
    have h1 : (R0 : ℝ) ≤ (R : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hR
    linarith
  set L : ℝ := Real.log (R : ℝ)
  have hL_gt : (L0 : ℝ) < L := (Real.lt_log_iff_exp_lt hR_pos).mpr hR_gt
  have hL10 : 10 < L := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) (lt_trans hL0 hL_gt)
  have hLpos : 0 < L := by linarith
  have hΔL : 2 ≤ Δ * L := by
    have h1 : 2 / Δ < L := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) (lt_trans hL0 hL_gt)
    have h2 : 2 < L * Δ := (div_lt_iff₀ hΔ).mp h1
    linarith
  have herr_I : errC ≤ (ε / 2) * cW * L * ((1 - 1 / (1 + B * τ)) / B) := by
    have h1 : 4 * B * errC / (ε * cW) < L :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) (lt_trans hL0 hL_gt)
    have h2 : 4 * B * errC < L * (ε * cW) := (div_lt_iff₀ (mul_pos hε0 hcW)).mp h1
    have h3 : errC < (ε / 2) * cW * L * (1 / (2 * B)) := by
      have : (ε / 2) * cW * L * (1 / (2 * B)) = (L * (ε * cW)) / (4 * B) := by ring
      rw [this, lt_div_iff₀ (by positivity)]; linarith
    have h4 : (ε / 2) * cW * L * (1 / (2 * B)) ≤ (ε / 2) * cW * L * ((1 - 1 / (1 + B * τ)) / B) :=
      mul_le_mul_of_nonneg_left hIcoef_ge (by positivity)
    linarith
  have herr_J : errC ≤ (ε / 2) * cW * L * (Real.log (1 + B * τ) / B) := by
    have h1 : 4 * B * errC / (ε * cW) < L :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) (lt_trans hL0 hL_gt)
    have h2 : 4 * B * errC < L * (ε * cW) := (div_lt_iff₀ (mul_pos hε0 hcW)).mp h1
    have h3 : errC < (ε / 2) * cW * L * (1 / (2 * B)) := by
      have : (ε / 2) * cW * L * (1 / (2 * B)) = (L * (ε * cW)) / (4 * B) := by ring
      rw [this, lt_div_iff₀ (by positivity)]; linarith
    have h4 : (ε / 2) * cW * L * (1 / (2 * B)) ≤ (ε / 2) * cW * L * (Real.log (1 + B * τ) / B) :=
      mul_le_mul_of_nonneg_left hJcoef_ge (by positivity)
    linarith
  obtain ⟨hI1_eq, hJ1_eq, hI_lo, hI_hi, hJ_lo, hJ_hi⟩ :=
    sharp_block_sums hB hτ0 hτ1 hQ1 hR2 hCW.le hsqf hΔL
  obtain ⟨hRI_lo, hRI_hi⟩ := riemann_inv_sq_bounds hB hτ0 Q hQ1
  obtain ⟨hRJ_lo, hRJ_hi⟩ := riemann_inv_bounds hB hτ0 Q hQ1
  set t := fun j : ℕ => (j : ℝ) * Δ
  have h1_le_den : ∀ j : ℕ, 1 ≤ 1 + B * t j := fun j => by dsimp only [t]; linarith [show 0 ≤ B * t j by dsimp only [t]; positivity]
  have hinv_le1 : ∀ j : ℕ, 1 / (1 + B * t j) ≤ 1 := fun j => by rw [div_le_one (by linarith [h1_le_den j])]; exact h1_le_den j
  have hinvsq_le1 : ∀ j : ℕ, 1 / (1 + B * t j) ^ 2 ≤ 1 := fun j => by
    rw [div_le_one (by nlinarith [h1_le_den j])]; nlinarith [h1_le_den j]
  -- Assemble mI1 lower bound
  have hmI_lo : (1 - ε) * cW * L * (1 - 1 / (1 + B * τ)) / B ≤ mI1 W B τ R := by
    rw [hI1_eq]
    have hsum1 : ∑ j ∈ Finset.range Q, (cW * Δ * L - (2 * CW + 2)) / (1 + B * t (j + 1)) ^ 2 ≤
        ∑ j ∈ Finset.range Q, ∑ d ∈ Finset.Ioc (Nat.floor (Real.exp (t j * L))) (Nat.floor (Real.exp (t (j + 1) * L))),
          (mwt W B τ R d) ^ 2 / (d.totient : ℝ) :=
      Finset.sum_le_sum fun j hj => hI_lo j (mem_range.mp hj)
    have hsplit : ∑ j ∈ Finset.range Q, (cW * Δ * L - (2 * CW + 2)) / (1 + B * t (j + 1)) ^ 2 =
        (cW * L) * (∑ j ∈ Finset.range Q, Δ / (1 + B * t (j + 1)) ^ 2) -
        (2 * CW + 2) * (∑ j ∈ Finset.range Q, 1 / (1 + B * t (j + 1)) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have htail : ∑ j ∈ Finset.range Q, 1 / (1 + B * t (j + 1)) ^ 2 ≤ (Q : ℝ) := by
      calc ∑ j ∈ Finset.range Q, 1 / (1 + B * t (j + 1)) ^ 2
          ≤ ∑ _j ∈ Finset.range Q, (1 : ℝ) := Finset.sum_le_sum fun j _ => hinvsq_le1 (j + 1)
        _ = (Q : ℝ) := by simp
    have hmain : (cW * L) * ((1 - 1 / (1 + B * τ)) / B - Δ) ≤
        (cW * L) * (∑ j ∈ Finset.range Q, Δ / (1 + B * t (j + 1)) ^ 2) :=
      mul_le_mul_of_nonneg_left hRI_lo (by positivity)
    have herr_use : (2 * CW + 2) * (Q : ℝ) ≤ errC := by dsimp only [errC]; linarith
    have hmul_tail : (2 * CW + 2) * (∑ j ∈ Finset.range Q, 1 / (1 + B * t (j + 1)) ^ 2) ≤ (2 * CW + 2) * (Q : ℝ) :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    have hΔ_mul : (cW * L) * Δ ≤ (ε / 2) * cW * L * ((1 - 1 / (1 + B * τ)) / B) := by
      have := mul_le_mul_of_nonneg_left hΔ_le_I (by positivity : 0 ≤ cW * L); linarith
    have hre : (1 - ε) * cW * L * (1 - 1 / (1 + B * τ)) / B =
        cW * L * ((1 - 1 / (1 + B * τ)) / B) - 2 * ((ε / 2) * cW * L * ((1 - 1 / (1 + B * τ)) / B)) := by ring
    linarith
  -- Assemble mI1 upper bound
  have hmI_hi : mI1 W B τ R ≤ (1 + ε) * cW * L * (1 - 1 / (1 + B * τ)) / B := by
    rw [hI1_eq]
    have hsum1 : ∑ j ∈ Finset.range Q, ∑ d ∈ Finset.Ioc (Nat.floor (Real.exp (t j * L))) (Nat.floor (Real.exp (t (j + 1) * L))),
          (mwt W B τ R d) ^ 2 / (d.totient : ℝ) ≤
        ∑ j ∈ Finset.range Q, (cW * Δ * L + (2 * CW + 2)) / (1 + B * t j) ^ 2 :=
      Finset.sum_le_sum fun j hj => hI_hi j (mem_range.mp hj)
    have hsplit : ∑ j ∈ Finset.range Q, (cW * Δ * L + (2 * CW + 2)) / (1 + B * t j) ^ 2 =
        (cW * L) * (∑ j ∈ Finset.range Q, Δ / (1 + B * t j) ^ 2) +
        (2 * CW + 2) * (∑ j ∈ Finset.range Q, 1 / (1 + B * t j) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have htail : ∑ j ∈ Finset.range Q, 1 / (1 + B * t j) ^ 2 ≤ (Q : ℝ) := by
      calc ∑ j ∈ Finset.range Q, 1 / (1 + B * t j) ^ 2
          ≤ ∑ _j ∈ Finset.range Q, (1 : ℝ) := Finset.sum_le_sum fun j _ => hinvsq_le1 j
        _ = (Q : ℝ) := by simp
    have hmain : (cW * L) * (∑ j ∈ Finset.range Q, Δ / (1 + B * t j) ^ 2) ≤
        (cW * L) * ((1 - 1 / (1 + B * τ)) / B + Δ) :=
      mul_le_mul_of_nonneg_left hRI_hi (by positivity)
    have hmul_tail : 1 + (2 * CW + 2) * (∑ j ∈ Finset.range Q, 1 / (1 + B * t j) ^ 2) ≤ errC := by
      have := mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ 2 * CW + 2)
      dsimp only [errC]; linarith
    have hΔ_mul : (cW * L) * Δ ≤ (ε / 2) * cW * L * ((1 - 1 / (1 + B * τ)) / B) := by
      have := mul_le_mul_of_nonneg_left hΔ_le_I (by positivity : 0 ≤ cW * L); linarith
    have hre : (1 + ε) * cW * L * (1 - 1 / (1 + B * τ)) / B =
        cW * L * ((1 - 1 / (1 + B * τ)) / B) + 2 * ((ε / 2) * cW * L * ((1 - 1 / (1 + B * τ)) / B)) := by ring
    linarith
  -- Assemble mJ1 lower bound
  have hmJ_lo : (1 - ε) * cW * L * Real.log (1 + B * τ) / B ≤ mJ1 W B τ R := by
    rw [hJ1_eq]
    have hsum1 : ∑ j ∈ Finset.range Q, (cW * Δ * L - (2 * CW + 2)) / (1 + B * t (j + 1)) ≤
        ∑ j ∈ Finset.range Q, ∑ d ∈ Finset.Ioc (Nat.floor (Real.exp (t j * L))) (Nat.floor (Real.exp (t (j + 1) * L))),
          mwt W B τ R d / (d.totient : ℝ) :=
      Finset.sum_le_sum fun j hj => hJ_lo j (mem_range.mp hj)
    have hsplit : ∑ j ∈ Finset.range Q, (cW * Δ * L - (2 * CW + 2)) / (1 + B * t (j + 1)) =
        (cW * L) * (∑ j ∈ Finset.range Q, Δ / (1 + B * t (j + 1))) -
        (2 * CW + 2) * (∑ j ∈ Finset.range Q, 1 / (1 + B * t (j + 1))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have htail : ∑ j ∈ Finset.range Q, 1 / (1 + B * t (j + 1)) ≤ (Q : ℝ) := by
      calc ∑ j ∈ Finset.range Q, 1 / (1 + B * t (j + 1))
          ≤ ∑ _j ∈ Finset.range Q, (1 : ℝ) := Finset.sum_le_sum fun j _ => hinv_le1 (j + 1)
        _ = (Q : ℝ) := by simp
    have hmain : (cW * L) * (Real.log (1 + B * τ) / B - Δ) ≤
        (cW * L) * (∑ j ∈ Finset.range Q, Δ / (1 + B * t (j + 1))) :=
      mul_le_mul_of_nonneg_left hRJ_lo (by positivity)
    have hmul_tail : (2 * CW + 2) * (∑ j ∈ Finset.range Q, 1 / (1 + B * t (j + 1))) ≤ errC := by
      have := mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ 2 * CW + 2)
      dsimp only [errC]; linarith
    have hΔ_mul : (cW * L) * Δ ≤ (ε / 2) * cW * L * (Real.log (1 + B * τ) / B) := by
      have := mul_le_mul_of_nonneg_left hΔ_le_J (by positivity : 0 ≤ cW * L); linarith
    have hre : (1 - ε) * cW * L * Real.log (1 + B * τ) / B =
        cW * L * (Real.log (1 + B * τ) / B) - 2 * ((ε / 2) * cW * L * (Real.log (1 + B * τ) / B)) := by ring
    linarith
  -- Assemble mJ1 upper bound
  have hmJ_hi : mJ1 W B τ R ≤ (1 + ε) * cW * L * Real.log (1 + B * τ) / B := by
    rw [hJ1_eq]
    have hsum1 : ∑ j ∈ Finset.range Q, ∑ d ∈ Finset.Ioc (Nat.floor (Real.exp (t j * L))) (Nat.floor (Real.exp (t (j + 1) * L))),
          mwt W B τ R d / (d.totient : ℝ) ≤
        ∑ j ∈ Finset.range Q, (cW * Δ * L + (2 * CW + 2)) / (1 + B * t j) :=
      Finset.sum_le_sum fun j hj => hJ_hi j (mem_range.mp hj)
    have hsplit : ∑ j ∈ Finset.range Q, (cW * Δ * L + (2 * CW + 2)) / (1 + B * t j) =
        (cW * L) * (∑ j ∈ Finset.range Q, Δ / (1 + B * t j)) +
        (2 * CW + 2) * (∑ j ∈ Finset.range Q, 1 / (1 + B * t j)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have htail : ∑ j ∈ Finset.range Q, 1 / (1 + B * t j) ≤ (Q : ℝ) := by
      calc ∑ j ∈ Finset.range Q, 1 / (1 + B * t j)
          ≤ ∑ _j ∈ Finset.range Q, (1 : ℝ) := Finset.sum_le_sum fun j _ => hinv_le1 j
        _ = (Q : ℝ) := by simp
    have hmain : (cW * L) * (∑ j ∈ Finset.range Q, Δ / (1 + B * t j)) ≤
        (cW * L) * (Real.log (1 + B * τ) / B + Δ) :=
      mul_le_mul_of_nonneg_left hRJ_hi (by positivity)
    have hmul_tail : 1 + (2 * CW + 2) * (∑ j ∈ Finset.range Q, 1 / (1 + B * t j)) ≤ errC := by
      have := mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ 2 * CW + 2)
      dsimp only [errC]; linarith
    have hΔ_mul : (cW * L) * Δ ≤ (ε / 2) * cW * L * (Real.log (1 + B * τ) / B) := by
      have := mul_le_mul_of_nonneg_left hΔ_le_J (by positivity : 0 ≤ cW * L); linarith
    have hre : (1 + ε) * cW * L * Real.log (1 + B * τ) / B =
        cW * L * (Real.log (1 + B * τ) / B) + 2 * ((ε / 2) * cW * L * (Real.log (1 + B * τ) / B)) := by ring
    linarith
  -- Assemble mV1 upper bound
  have hmV_hi : mV1 W B τ R ≤ (1 + ε) * cW * L * τ / B ^ 2 := by
    have hv := mV1_le_sqfHarmonic (W := W) (R := R) hB hτ0.le hτ1 hR2
    set M : ℕ := Nat.floor ((R : ℝ) ^ τ)
    have hM1 : 1 ≤ M := by
      have : (1 : ℝ) ≤ (R : ℝ) ^ τ := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ R by omega)) hτ0.le
      exact Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr this).ne'
    have hsqM := (abs_le.mp (hsqf M hM1)).2
    have hlogM : Real.log (M : ℝ) ≤ τ * L := by
      have h1 : (M : ℝ) ≤ (R : ℝ) ^ τ := Nat.floor_le (by positivity)
      have h2 := Real.log_le_log (by exact_mod_cast hM1) h1
      rwa [Real.log_rpow hR_pos] at h2
    have hCW_le : CW ≤ ε * cW * L * τ := by
      have h1 : CW / (ε * cW * τ) < L :=
        lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) (lt_trans hL0 hL_gt)
      have h2 := (div_lt_iff₀ (by positivity : 0 < ε * cW * τ)).mp h1
      linarith
    have hnum : TZPS.sqfHarmonic W M ≤ (1 + ε) * cW * L * τ := by
      have h1 : cW * Real.log (M : ℝ) ≤ cW * (τ * L) := mul_le_mul_of_nonneg_left hlogM hcW.le
      linarith
    exact hv.trans (div_le_div_of_nonneg_right hnum (sq_nonneg B))
  exact ⟨hmI_lo, hmI_hi, hmJ_lo, hmJ_hi, hmV_hi⟩

end MaynardExpCluster
