import Conjectures.Goldbach.Merikoski2020NormalizedPrimeGapLimitPoints4tuple.WeightAsymp
import Conjectures.Goldbach.Merikoski2020NormalizedPrimeGapLimitPoints4tuple.RankinAsymp
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Mertens

open Finset BigOperators

namespace Merikoski4

/-!
Finite-range (`1 ≤ u ≤ R`) 1D weight bounds for `Wz zStar Wbad`, `M1 ≤ J1 / A`,
and Mertens Euler-product ratio `(φ(W') / W') * (Wz / φ(Wz)) ≤ 25`.
-/

/-- Pointwise bound `M1 W A R ≤ (1 / A) * J1 W A R` for all `A > 0` and `R ≥ 2`. -/
lemma M1_le_inv_A_mul_J1 {W R : ℕ} {A : ℝ} (hA : 0 < A) (hR : 2 ≤ R) :
    TZPS.M1 W A R ≤ (1 / A) * TZPS.J1 W A R := by
  rw [TZPS.M1_eq_sum_CoordSqf, TZPS.J1_eq_sum_CoordSqf, Finset.mul_sum]
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  refine Finset.sum_le_sum fun d hd => ?_
  have hd' := TZPS.mem_CoordSqf_iff.mp hd
  have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd'.1)
  set t : ℝ := Real.log (d : ℝ) / Real.log (R : ℝ)
  have ht_nn : 0 ≤ t := div_nonneg hlogd_nn hlogR_pos.le
  unfold TZPS.wt1
  split_ifs with hc
  · have hden : 0 < 1 + A * t := by positivity
    have hAt : A * t / (1 + A * t) ≤ 1 := by rw [div_le_one hden]; linarith
    have hstep : t * (1 / (1 + A * t)) ^ 2 ≤ (1 / A) * (1 / (1 + A * t)) := by
      have hre : t * (1 / (1 + A * t)) ^ 2 = (A * t / (1 + A * t)) * ((1 / A) * (1 / (1 + A * t))) := by
        field_simp [hA.ne', hden.ne']
      rw [hre]; exact mul_le_of_le_one_left (by positivity) hAt
    have hdiv := div_le_div_of_nonneg_right hstep (Nat.cast_nonneg d.totient)
    exact hdiv.trans_eq (by ring)
  · simp

set_option maxHeartbeats 800000 in
/-- Uniform `I1`/`J1` bounds when `|sqfHarmonic W u - cW * log u| ≤ CW` holds on `1 ≤ u ≤ R`. -/
lemma wt1_I1_J1_uniform_bounds_on_R {W R : ℕ} {A cW CW : ℝ}
    (hA : 100 ≤ A) (hR2 : 2 ≤ R)
    (hcW_pos : 0 < cW) (hcW_le1 : cW ≤ 1) (hCW : 0 ≤ CW)
    (hsqf : ∀ u : ℕ, 1 ≤ u → u ≤ R → |TZPS.sqfHarmonic W u - cW * Real.log (u : ℝ)| ≤ CW)
    (hL1 : 8 * ((Nat.ceil (100 * A) : ℕ) : ℝ) ≤ Real.log (R : ℝ))
    (hL2 : 10 * A * (((Nat.ceil (100 * A) : ℕ) : ℝ) * (2 * CW + 2) + 1) / cW ≤ Real.log (R : ℝ)) :
    cW * Real.log (R : ℝ) / (2 * A) ≤ TZPS.I1 W A R ∧
    TZPS.I1 W A R ≤ 2 * cW * Real.log (R : ℝ) / A ∧
    cW * Real.log (R : ℝ) * Real.log (1 + A / 4) / (2 * A) ≤ TZPS.J1 W A R ∧
    TZPS.J1 W A R ≤ 2 * cW * Real.log (R : ℝ) * Real.log (1 + A / 4) / A := by
  set Q : ℕ := Nat.ceil (100 * A)
  have hQ_ge : 100 * A ≤ (Q : ℝ) := Nat.le_ceil (100 * A)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by linarith
  set Δ : ℝ := 1 / (4 * (Q : ℝ))
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  set L : ℝ := Real.log (R : ℝ)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hAΔ : A * Δ ≤ 1 / 400 := by
    dsimp only [Δ]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hΔL : 2 ≤ Δ * L := by
    dsimp only [Δ, L]; rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
  have herr_small : (Q : ℝ) * (2 * CW + 2) + 1 ≤ cW * L / (10 * A) := by
    have h1 := (div_le_iff₀ hcW_pos).mp hL2
    rw [le_div_iff₀ (by positivity)]; linarith
  set t : ℕ → ℝ := fun j => (j : ℝ) * Δ
  set u : ℕ → ℕ := fun j => ⌊(R : ℝ) ^ (t j)⌋₊
  have htQ : t Q = 1 / 4 := by dsimp only [t, Δ]; field_simp [hQ_pos.ne']
  have hratio_step : ∀ j : ℕ, 1 + A * t (j + 1) ≤ (401 / 400 : ℝ) * (1 + A * t j) := fun j => by
    have htd : t (j + 1) = t j + Δ := by dsimp only [t]; push_cast; ring
    have hnn : 0 ≤ A * t j := by dsimp only [t]; positivity
    rw [htd]; nlinarith only [hAΔ, hnn]
  have htel_I : (∑ j ∈ Finset.range Q, Δ / ((1 + A * t j) * (1 + A * t (j + 1)))) =
      (1 / A) * (1 - 1 / (1 + A / 4)) := by
    have hpt : ∀ j : ℕ, Δ / ((1 + A * t j) * (1 + A * t (j + 1))) =
        (1 / A) * (1 / (1 + A * t j) - 1 / (1 + A * t (j + 1))) := fun j => by
      have h1 : 0 < 1 + A * t j := by dsimp only [t]; positivity
      have h2 : 0 < 1 + A * t (j + 1) := by dsimp only [t]; positivity
      have htd : t (j + 1) - t j = Δ := by dsimp only [t]; push_cast; ring
      field_simp [h1.ne', h2.ne', (by linarith : A ≠ 0)]; rw [← htd]; ring
    simp_rw [hpt]
    rw [← Finset.mul_sum, Finset.sum_range_sub' (fun j => 1 / (1 + A * t j)) Q]
    simp only [t, Nat.cast_zero, zero_mul, mul_zero, add_zero, div_one]
    rw [show (Q : ℝ) * Δ = 1 / 4 from htQ]; ring
  have hlog_tel : (∑ j ∈ Finset.range Q, (Real.log (1 + A * t (j + 1)) - Real.log (1 + A * t j))) =
      Real.log (1 + A / 4) := by
    rw [Finset.sum_range_sub (fun j => Real.log (1 + A * t j)) Q]
    simp only [t, Nat.cast_zero, zero_mul, mul_zero, add_zero, Real.log_one, sub_zero]
    rw [show (Q : ℝ) * Δ = 1 / 4 from htQ]; ring_nf
  have htel_J_lo : (400 / 401 : ℝ) * (Real.log (1 + A / 4) / A) ≤ ∑ j ∈ Finset.range Q, Δ / (1 + A * t (j + 1)) := by
    have hpt : ∀ j ∈ Finset.range Q,
        (400 / 401 : ℝ) * ((Real.log (1 + A * t (j + 1)) - Real.log (1 + A * t j)) / A) ≤
        Δ / (1 + A * t (j + 1)) := fun j _ => by
      have h1 : 0 < 1 + A * t j := by dsimp only [t]; positivity
      have h2 : 0 < 1 + A * t (j + 1) := by dsimp only [t]; positivity
      have htd : t (j + 1) = t j + Δ := by dsimp only [t]; push_cast; ring
      have hdiv : (1 + A * t (j + 1)) / (1 + A * t j) - 1 = A * Δ / (1 + A * t j) := by
        rw [htd]; field_simp [h1.ne']; ring
      have hlog_ub : Real.log (1 + A * t (j + 1)) - Real.log (1 + A * t j) ≤ A * Δ / (1 + A * t j) := by
        rw [← Real.log_div h2.ne' h1.ne']
        exact (Real.log_le_sub_one_of_pos (div_pos h2 h1)).trans_eq hdiv
      have hdivA : (Real.log (1 + A * t (j + 1)) - Real.log (1 + A * t j)) / A ≤ Δ / (1 + A * t j) := by
        rw [div_le_iff₀ (by linarith : 0 < A)]; exact hlog_ub.trans_eq (by ring)
      have hstep : (400 / 401 : ℝ) * (Δ / (1 + A * t j)) ≤ Δ / (1 + A * t (j + 1)) := by
        rw [← mul_div_assoc, div_le_div_iff₀ h1 h2]; nlinarith only [hratio_step j, hΔ_pos]
      exact (mul_le_mul_of_nonneg_left hdivA (by norm_num)).trans hstep
    have hsum := Finset.sum_le_sum hpt
    rw [← Finset.mul_sum] at hsum; simp_rw [div_eq_mul_inv] at hsum
    rw [← Finset.sum_mul, hlog_tel, ← div_eq_mul_inv] at hsum; exact hsum
  have htel_J_hi : (∑ j ∈ Finset.range Q, Δ / (1 + A * t j)) ≤ (401 / 400 : ℝ) * (Real.log (1 + A / 4) / A) := by
    have hpt : ∀ j ∈ Finset.range Q,
        Δ / (1 + A * t j) ≤ (401 / 400 : ℝ) * ((Real.log (1 + A * t (j + 1)) - Real.log (1 + A * t j)) / A) := fun j _ => by
      have h1 : 0 < 1 + A * t j := by dsimp only [t]; positivity
      have h2 : 0 < 1 + A * t (j + 1) := by dsimp only [t]; positivity
      have htd : t (j + 1) = t j + Δ := by dsimp only [t]; push_cast; ring
      have hdiv : 1 - ((1 + A * t (j + 1)) / (1 + A * t j))⁻¹ = A * Δ / (1 + A * t (j + 1)) := by
        rw [htd] at h2 ⊢; field_simp [h1.ne', h2.ne']; ring
      have hlog_lb : A * Δ / (1 + A * t (j + 1)) ≤ Real.log (1 + A * t (j + 1)) - Real.log (1 + A * t j) := by
        rw [← Real.log_div h2.ne' h1.ne']
        exact hdiv.symm ▸ Real.one_sub_inv_le_log_of_pos (div_pos h2 h1)
      have hdivA : Δ / (1 + A * t (j + 1)) ≤ (Real.log (1 + A * t (j + 1)) - Real.log (1 + A * t j)) / A := by
        rw [le_div_iff₀ (by linarith : 0 < A)]
        exact (by ring : Δ / (1 + A * t (j + 1)) * A = A * Δ / (1 + A * t (j + 1))).trans_le hlog_lb
      have hstep : Δ / (1 + A * t j) ≤ (401 / 400 : ℝ) * (Δ / (1 + A * t (j + 1))) := by
        rw [← mul_div_assoc, div_le_div_iff₀ h1 h2]; nlinarith only [hratio_step j, hΔ_pos]
      exact hstep.trans (mul_le_mul_of_nonneg_left hdivA (by norm_num))
    have hsum := Finset.sum_le_sum hpt
    rw [← Finset.mul_sum] at hsum; simp_rw [div_eq_mul_inv] at hsum
    rw [← Finset.sum_mul, hlog_tel, ← div_eq_mul_inv] at hsum; exact hsum
  -- Block decomposition on `1 ≤ u j ≤ R`
  have hu0 : u 0 = 1 := by simp [u, t]
  have hu_mono : ∀ j ≤ Q, u j ≤ u (j + 1) := fun j _ =>
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ R by omega))
      (by dsimp only [t]; push_cast; nlinarith only [hΔ_pos]))
  have hu_ge1 : ∀ j, 1 ≤ u j := fun j =>
    Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow (by exact_mod_cast (show 1 ≤ R by omega)) (by dsimp only [t]; positivity))
  have hu_le_R : ∀ j ≤ Q, u j ≤ R := fun j hj => by
    have htj : t j ≤ 1 := by
      have : t j ≤ t Q := by dsimp only [t]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hΔ_pos.le
      linarith only [this, htQ]
    have h1 : (R : ℝ) ^ (t j) ≤ (R : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ R by omega)) htj
    exact Nat.floor_le_of_le (by exact_mod_cast h1)
  have hpart : ∀ (f : ℕ → ℝ), (∀ d, u Q < d → d ≤ R → f d = 0) →
      (∑ d ∈ Finset.Icc 1 R, f d) = f 1 + ∑ j ∈ Finset.range Q, ∑ d ∈ Finset.Ioc (u j) (u (j + 1)), f d := by
    intro f hf0
    have hIcc_eq : (∑ d ∈ Finset.Icc 1 R, f d) = ∑ d ∈ Finset.Icc 1 (u Q), f d := by
      symm
      refine Finset.sum_subset (fun d hd => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd).1, (Finset.mem_Icc.mp hd).2.trans (hu_le_R Q le_rfl)⟩) fun d hd hnd => ?_
      have hd1 := (Finset.mem_Icc.mp hd).1; have hdR := (Finset.mem_Icc.mp hd).2
      exact hf0 d (by by_contra hle; exact hnd (Finset.mem_Icc.mpr ⟨hd1, by omega⟩)) hdR
    rw [hIcc_eq]
    have hind : ∀ k ≤ Q, (∑ d ∈ Finset.Icc 1 (u k), f d) = f 1 + ∑ j ∈ Finset.range k, ∑ d ∈ Finset.Ioc (u j) (u (j + 1)), f d := by
      intro k; induction k with
      | zero => intro _; rw [hu0]; simp
      | succ k ih =>
        intro hk; rw [Finset.sum_range_succ, ← add_assoc, ← ih (Nat.le_of_succ_le hk)]
        have hdisj : Disjoint (Finset.Icc 1 (u k)) (Finset.Ioc (u k) (u (k + 1))) := by
          rw [Finset.disjoint_left]; intro d h1 h2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
        have hunion : Finset.Icc 1 (u (k + 1)) = Finset.Icc 1 (u k) ∪ Finset.Ioc (u k) (u (k + 1)) := by
          ext d; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
          have hle := hu_mono k (Nat.le_of_succ_le hk); have h1 := hu_ge1 k; omega
        rw [hunion, Finset.sum_union hdisj]
    exact hind Q le_rfl
  have hwt_zero_gt : ∀ d, u Q < d → TZPS.wt1 W A R d = 0 := fun d hgt => by
    unfold TZPS.wt1; split_ifs with h
    · exfalso; have h1 : d ≤ ⌊(R : ℝ) ^ (1 / 4 : ℝ)⌋₊ := Nat.le_floor h.2.1
      have h2 : u Q = ⌊(R : ℝ) ^ (1 / 4 : ℝ)⌋₊ := by dsimp only [u]; rw [htQ]
      omega
    · rfl
  have hI1_eq : TZPS.I1 W A R = (TZPS.wt1 W A R 1) ^ 2 / ((1 : ℕ).totient : ℝ) +
      ∑ j ∈ Finset.range Q, ∑ d ∈ Finset.Ioc (u j) (u (j + 1)), (TZPS.wt1 W A R d) ^ 2 / (d.totient : ℝ) :=
    hpart _ fun d hgt _ => by rw [hwt_zero_gt d hgt]; simp
  have hJ1_eq : TZPS.J1 W A R = TZPS.wt1 W A R 1 / ((1 : ℕ).totient : ℝ) +
      ∑ j ∈ Finset.range Q, ∑ d ∈ Finset.Ioc (u j) (u (j + 1)), TZPS.wt1 W A R d / (d.totient : ℝ) :=
    hpart _ fun d hgt _ => by rw [hwt_zero_gt d hgt]; simp
  have hwt_blk : ∀ j < Q, ∀ d ∈ Finset.Ioc (u j) (u (j + 1)), Squarefree d → Nat.Coprime d W →
      1 / (1 + A * t (j + 1)) ≤ TZPS.wt1 W A R d ∧ TZPS.wt1 W A R d ≤ 1 / (1 + A * t j) := by
    intro j hjQ d hd hsq hcop
    have hdu1 := (Finset.mem_Ioc.mp hd).1; have hdu2 := (Finset.mem_Ioc.mp hd).2
    have hd1 : 1 ≤ d := by have := hu_ge1 j; omega
    have hd_gt : (R : ℝ) ^ (t j) < (d : ℝ) := by
      have h1 : (R : ℝ) ^ (t j) < (u j : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (u j : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hdu1
      linarith
    have hd_le : (d : ℝ) ≤ (R : ℝ) ^ (t (j + 1)) :=
      (by exact_mod_cast hdu2 : (d : ℝ) ≤ (u (j + 1) : ℝ)).trans (Nat.floor_le (by positivity))
    have ht_le : t (j + 1) ≤ 1 / 4 := by
      rw [← htQ]; dsimp only [t]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hjQ) hΔ_pos.le
    have hd_r14 : (d : ℝ) ≤ (R : ℝ) ^ (1 / 4 : ℝ) :=
      hd_le.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ R by omega)) ht_le)
    have hwt_val : TZPS.wt1 W A R d = 1 / (1 + A * (Real.log (d : ℝ) / L)) := by
      unfold TZPS.wt1
      have hcond : 1 ≤ d ∧ (d : ℝ) ≤ (R : ℝ) ^ (1 / 4 : ℝ) ∧ Squarefree d ∧ Nat.Coprime d W := ⟨hd1, hd_r14, hsq, hcop⟩
      split_ifs with hc; rfl; exact absurd hcond hc
    rw [hwt_val]
    have hlog_lo : t j ≤ Real.log (d : ℝ) / L := by
      rw [le_div_iff₀ hL_pos]; have h1 := Real.log_le_log (Real.rpow_pos_of_pos hR_pos _) hd_gt.le; rwa [Real.log_rpow hR_pos] at h1
    have hlog_hi : Real.log (d : ℝ) / L ≤ t (j + 1) := by
      rw [div_le_iff₀ hL_pos]; have h1 := Real.log_le_log (by exact_mod_cast hd1) hd_le; rwa [Real.log_rpow hR_pos] at h1
    have hden_d : 0 < 1 + A * (Real.log (d : ℝ) / L) := by
      have : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1); positivity
    exact ⟨div_le_div_of_nonneg_left (by norm_num) hden_d (by have := mul_le_mul_of_nonneg_left hlog_hi (by linarith : 0 ≤ A); linarith),
      div_le_div_of_nonneg_left (by norm_num) (by dsimp only [t]; positivity) (by have := mul_le_mul_of_nonneg_left hlog_lo (by linarith : 0 ≤ A); linarith)⟩
  have hblk_cnt : ∀ j < Q, |TZPS.sqfHarmonic W (u (j + 1)) - TZPS.sqfHarmonic W (u j) - cW * Δ * L| ≤ 2 * CW + 2 := by
    intro j hjQ
    have h1 := hsqf (u (j + 1)) (hu_ge1 (j + 1)) (hu_le_R (j + 1) hjQ)
    have h2 := hsqf (u j) (hu_ge1 j) (hu_le_R j (Nat.le_of_lt hjQ))
    have hlog_u : ∀ k, k ≤ Q → |Real.log (u k : ℝ) - t k * L| ≤ 1 := fun k _ => by
      have hge1_r : (1 : ℝ) ≤ (R : ℝ) ^ (t k) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ R by omega)) (by dsimp only [t]; positivity)
      have hle : (u k : ℝ) ≤ (R : ℝ) ^ (t k) := Nat.floor_le (by positivity)
      have hgt : (R : ℝ) ^ (t k) / 2 ≤ (u k : ℝ) := by
        have hlt : (R : ℝ) ^ (t k) - 1 < (u k : ℝ) := Nat.sub_one_lt_floor _
        have hu1 : (1 : ℝ) ≤ (u k : ℝ) := by exact_mod_cast hu_ge1 k
        linarith
      have hl_hi : Real.log (u k : ℝ) ≤ t k * L := by
        have := Real.log_le_log (by exact_mod_cast hu_ge1 k) hle; rwa [Real.log_rpow hR_pos] at this
      have hl_lo : t k * L - Real.log 2 ≤ Real.log (u k : ℝ) := by
        have := Real.log_le_log (by positivity) hgt; rwa [Real.log_div (by positivity) (by norm_num), Real.log_rpow hR_pos] at this
      have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      rw [abs_le]; constructor <;> linarith
    have hlu1 := hlog_u (j + 1) hjQ; have hlu0 := hlog_u j (Nat.le_of_lt hjQ)
    have htdiff : t (j + 1) * L - t j * L = Δ * L := by dsimp only [t]; push_cast; ring
    have hdiff_log : |Real.log (u (j + 1) : ℝ) - Real.log (u j : ℝ) - Δ * L| ≤ 2 := by
      rw [abs_le] at hlu1 hlu0 ⊢; constructor <;> linarith
    have hcW_diff : |cW * (Real.log (u (j + 1) : ℝ) - Real.log (u j : ℝ) - Δ * L)| ≤ 2 := by
      rw [abs_mul, abs_of_pos hcW_pos]; nlinarith [abs_nonneg (Real.log (u (j + 1) : ℝ) - Real.log (u j : ℝ) - Δ * L)]
    rw [abs_le] at h1 h2 hcW_diff ⊢; constructor <;> linarith
  have hsqf_diff : ∀ j < Q, TZPS.sqfHarmonic W (u (j + 1)) - TZPS.sqfHarmonic W (u j) =
      ∑ d ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W), (1 : ℝ) / (d.totient : ℝ) := by
    intro j hjQ; unfold TZPS.sqfHarmonic
    have hdisj : Disjoint ((Finset.Icc 1 (u j)).filter (fun d => Squarefree d ∧ Nat.Coprime d W))
        ((Finset.Ioc (u j) (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W)) := by
      rw [Finset.disjoint_left]; intro d h1 h2; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    have hunion : (Finset.Icc 1 (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W) =
        (Finset.Icc 1 (u j)).filter (fun d => Squarefree d ∧ Nat.Coprime d W) ∪
        (Finset.Ioc (u j) (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W) := by
      ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
      have hle := hu_mono j (Nat.le_of_lt hjQ); have h1 := hu_ge1 j
      constructor
      · rintro ⟨⟨hd1, hd2⟩, h3⟩; by_cases h : d ≤ u j; exact Or.inl ⟨⟨hd1, h⟩, h3⟩; exact Or.inr ⟨⟨by omega, hd2⟩, h3⟩
      · rintro (⟨⟨hd1, hd2⟩, h3⟩ | ⟨⟨hd1, hd2⟩, h3⟩); exact ⟨⟨hd1, hd2.trans hle⟩, h3⟩; exact ⟨⟨by omega, hd2⟩, h3⟩
    rw [hunion, Finset.sum_union hdisj]; ring
  have hfilter_I : ∀ j < Q, (∑ d ∈ Finset.Ioc (u j) (u (j + 1)), (TZPS.wt1 W A R d) ^ 2 / (d.totient : ℝ)) =
      ∑ d ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W),
        (TZPS.wt1 W A R d) ^ 2 / (d.totient : ℝ) := fun j _ => by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnd => ?_
    have hnot : ¬ (Squarefree d ∧ Nat.Coprime d W) := fun h => hnd (Finset.mem_filter.mpr ⟨hd, h⟩)
    have h0 : TZPS.wt1 W A R d = 0 := by unfold TZPS.wt1; split_ifs with hc; exact absurd ⟨hc.2.2.1, hc.2.2.2⟩ hnot; rfl
    rw [h0]; simp
  have hfilter_J : ∀ j < Q, (∑ d ∈ Finset.Ioc (u j) (u (j + 1)), TZPS.wt1 W A R d / (d.totient : ℝ)) =
      ∑ d ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W),
        TZPS.wt1 W A R d / (d.totient : ℝ) := fun j _ => by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnd => ?_
    have hnot : ¬ (Squarefree d ∧ Nat.Coprime d W) := fun h => hnd (Finset.mem_filter.mpr ⟨hd, h⟩)
    have h0 : TZPS.wt1 W A R d = 0 := by unfold TZPS.wt1; split_ifs with hc; exact absurd ⟨hc.2.2.1, hc.2.2.2⟩ hnot; rfl
    rw [h0]; simp
  have hwt1_at1 : TZPS.wt1 W A R 1 = 1 := by
    unfold TZPS.wt1
    have hcond : 1 ≤ (1 : ℕ) ∧ ((1 : ℕ) : ℝ) ≤ (R : ℝ) ^ (1 / 4 : ℝ) ∧ Squarefree 1 ∧ Nat.Coprime 1 W :=
      ⟨le_rfl, by simpa only [Nat.cast_one] using Real.one_le_rpow (by exact_mod_cast (show 1 ≤ R by omega)) (by norm_num),
        squarefree_one, Nat.coprime_one_left W⟩
    split_ifs with hc; simp; exact absurd hcond hc
  have h1A4 : (25 / 26 : ℝ) ≤ 1 - 1 / (1 + A / 4) := by
    have : 1 / (1 + A / 4) ≤ 1 / 26 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by norm_num) (by linarith)
    linarith
  have hlogA4 : (1 : ℝ) ≤ Real.log (1 + A / 4) := by
    have h3 : (3 : ℝ) ≤ 1 + A / 4 := by linarith
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact le_of_lt ((Real.lt_log_iff_exp_lt (by linarith)).mpr (lt_of_lt_of_le he3 h3))
  have herr_J : (Q : ℝ) * (2 * CW + 2) + 1 ≤ cW * L * Real.log (1 + A / 4) / (10 * A) := by
    have h1 := mul_le_mul_of_nonneg_left hlogA4 (by positivity : 0 ≤ cW * L / (10 * A))
    linarith only [herr_small, h1, show cW * L / (10 * A) * Real.log (1 + A / 4) = cW * L * Real.log (1 + A / 4) / (10 * A) by ring]
  -- Assemble the 4 bounds (`I1` lo/hi, `J1` lo/hi)
  have hI_blk_lo : ∀ j < Q, (cW * Δ * L - (2 * CW + 2)) / (1 + A * t (j + 1)) ^ 2 ≤
      ∑ d ∈ Finset.Ioc (u j) (u (j + 1)), (TZPS.wt1 W A R d) ^ 2 / (d.totient : ℝ) := fun j hjQ => by
    rw [hfilter_I j hjQ]
    have h1 : (1 / (1 + A * t (j + 1))) ^ 2 * (TZPS.sqfHarmonic W (u (j + 1)) - TZPS.sqfHarmonic W (u j)) ≤
        ∑ d ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W), (TZPS.wt1 W A R d) ^ 2 / (d.totient : ℝ) := by
      rw [hsqf_diff j hjQ, Finset.mul_sum]; refine Finset.sum_le_sum fun d hd => ?_
      obtain ⟨hdI, hsq, hcop⟩ := Finset.mem_filter.mp hd
      have hsq' := pow_le_pow_left₀ (by dsimp only [t]; positivity) (hwt_blk j hjQ d hdI hsq hcop).1 2
      exact (div_le_div_of_nonneg_right hsq' (Nat.cast_nonneg _)).trans_eq' (by ring)
    have h2 := mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hblk_cnt j hjQ)).1] : cW * Δ * L - (2 * CW + 2) ≤ TZPS.sqfHarmonic W (u (j + 1)) - TZPS.sqfHarmonic W (u j))
      (sq_nonneg (1 / (1 + A * t (j + 1))))
    exact (le_of_eq (by rw [div_pow, one_pow, one_div_mul_eq_div])).trans (h2.trans h1)
  have hI_blk_hi : ∀ j < Q, (∑ d ∈ Finset.Ioc (u j) (u (j + 1)), (TZPS.wt1 W A R d) ^ 2 / (d.totient : ℝ)) ≤
      (cW * Δ * L + (2 * CW + 2)) / (1 + A * t j) ^ 2 := fun j hjQ => by
    rw [hfilter_I j hjQ]
    have h1 : (∑ d ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W), (TZPS.wt1 W A R d) ^ 2 / (d.totient : ℝ)) ≤
        (1 / (1 + A * t j)) ^ 2 * (TZPS.sqfHarmonic W (u (j + 1)) - TZPS.sqfHarmonic W (u j)) := by
      rw [hsqf_diff j hjQ, Finset.mul_sum]; refine Finset.sum_le_sum fun d hd => ?_
      obtain ⟨hdI, hsq, hcop⟩ := Finset.mem_filter.mp hd
      have hsq' := pow_le_pow_left₀ (TZPS.wt1_nonneg (by linarith) hR2) (hwt_blk j hjQ d hdI hsq hcop).2 2
      exact (div_le_div_of_nonneg_right hsq' (Nat.cast_nonneg _)).trans_eq (by ring)
    have h2 := mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hblk_cnt j hjQ)).2] : TZPS.sqfHarmonic W (u (j + 1)) - TZPS.sqfHarmonic W (u j) ≤ cW * Δ * L + (2 * CW + 2))
      (sq_nonneg (1 / (1 + A * t j)))
    exact (h1.trans h2).trans_eq (by rw [div_pow, one_pow, one_div_mul_eq_div])
  have hJ_blk_lo : ∀ j < Q, (cW * Δ * L - (2 * CW + 2)) / (1 + A * t (j + 1)) ≤
      ∑ d ∈ Finset.Ioc (u j) (u (j + 1)), TZPS.wt1 W A R d / (d.totient : ℝ) := fun j hjQ => by
    rw [hfilter_J j hjQ]
    have h1 : (1 / (1 + A * t (j + 1))) * (TZPS.sqfHarmonic W (u (j + 1)) - TZPS.sqfHarmonic W (u j)) ≤
        ∑ d ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W), TZPS.wt1 W A R d / (d.totient : ℝ) := by
      rw [hsqf_diff j hjQ, Finset.mul_sum]; refine Finset.sum_le_sum fun d hd => ?_
      obtain ⟨hdI, hsq, hcop⟩ := Finset.mem_filter.mp hd
      exact (div_le_div_of_nonneg_right (hwt_blk j hjQ d hdI hsq hcop).1 (Nat.cast_nonneg _)).trans_eq' (by ring)
    have h2 := mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hblk_cnt j hjQ)).1] : cW * Δ * L - (2 * CW + 2) ≤ TZPS.sqfHarmonic W (u (j + 1)) - TZPS.sqfHarmonic W (u j))
      (by dsimp only [t]; positivity : 0 ≤ 1 / (1 + A * t (j + 1)))
    exact (le_of_eq (by ring)).trans (h2.trans h1)
  have hJ_blk_hi : ∀ j < Q, (∑ d ∈ Finset.Ioc (u j) (u (j + 1)), TZPS.wt1 W A R d / (d.totient : ℝ)) ≤
      (cW * Δ * L + (2 * CW + 2)) / (1 + A * t j) := fun j hjQ => by
    rw [hfilter_J j hjQ]
    have h1 : (∑ d ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W), TZPS.wt1 W A R d / (d.totient : ℝ)) ≤
        (1 / (1 + A * t j)) * (TZPS.sqfHarmonic W (u (j + 1)) - TZPS.sqfHarmonic W (u j)) := by
      rw [hsqf_diff j hjQ, Finset.mul_sum]; refine Finset.sum_le_sum fun d hd => ?_
      obtain ⟨hdI, hsq, hcop⟩ := Finset.mem_filter.mp hd
      exact (div_le_div_of_nonneg_right (hwt_blk j hjQ d hdI hsq hcop).2 (Nat.cast_nonneg _)).trans_eq (by ring)
    have h2 := mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hblk_cnt j hjQ)).2] : TZPS.sqfHarmonic W (u (j + 1)) - TZPS.sqfHarmonic W (u j) ≤ cW * Δ * L + (2 * CW + 2))
      (by dsimp only [t]; positivity : 0 ≤ 1 / (1 + A * t j))
    exact (h1.trans h2).trans_eq (by ring)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hI1_eq]
    have hsum := Finset.sum_le_sum fun j hj => hI_blk_lo j (Finset.mem_range.mp hj)
    have hsub_s : cW * L * (400 / 401 : ℝ) * ((1 / A) * (1 - 1 / (1 + A / 4))) - (Q : ℝ) * (2 * CW + 2) ≤
        ∑ j ∈ Finset.range Q, (cW * Δ * L - (2 * CW + 2)) / (1 + A * t (j + 1)) ^ 2 := by
      have hpt : ∀ j ∈ Finset.range Q,
          cW * L * (400 / 401 : ℝ) * (Δ / ((1 + A * t j) * (1 + A * t (j + 1)))) - (2 * CW + 2) ≤
          (cW * Δ * L - (2 * CW + 2)) / (1 + A * t (j + 1)) ^ 2 := fun j _ => by
        rw [sub_div]
        have hpos1 : 0 < 1 + A * t j := by dsimp only [t]; positivity
        have hpos2 : 0 < 1 + A * t (j + 1) := by dsimp only [t]; positivity
        have h1 : 1 ≤ (1 + A * t (j + 1)) ^ 2 := by
          have hnn : 0 ≤ A * t (j + 1) := by dsimp only [t]; positivity
          nlinarith only [hnn]
        have herr : (2 * CW + 2) / (1 + A * t (j + 1)) ^ 2 ≤ 2 * CW + 2 := by
          rw [div_le_iff₀ (by positivity)]; nlinarith only [h1, hCW]
        have hstep : (400 / 401 : ℝ) / ((1 + A * t j) * (1 + A * t (j + 1))) ≤ 1 / (1 + A * t (j + 1)) ^ 2 := by
          rw [div_le_div_iff₀ (mul_pos hpos1 hpos2) (pow_pos hpos2 2)]; nlinarith only [hratio_step j, hpos2]
        have hm := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ cW * Δ * L)
        linarith only [hm, herr, show cW * Δ * L * ((400 / 401 : ℝ) / ((1 + A * t j) * (1 + A * t (j + 1)))) =
          cW * L * (400 / 401 : ℝ) * (Δ / ((1 + A * t j) * (1 + A * t (j + 1)))) by ring,
          show cW * Δ * L * (1 / (1 + A * t (j + 1)) ^ 2) = cW * Δ * L / (1 + A * t (j + 1)) ^ 2 by ring]
      have hs := Finset.sum_le_sum hpt
      rwa [Finset.sum_sub_distrib, ← Finset.mul_sum, htel_I, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    have hmain_lo := mul_le_mul_of_nonneg_left h1A4 (by positivity : 0 ≤ cW * L * (400 / 401 : ℝ) * (1 / A))
    have h1_nn : (0 : ℝ) ≤ (TZPS.wt1 W A R 1) ^ 2 / ((1 : ℕ).totient : ℝ) := by positivity
    have hpos : 0 ≤ cW * L / A := by positivity
    linarith only [hsum, hsub_s, h1_nn, hmain_lo, herr_small, hpos,
      show cW * L * (400 / 401 : ℝ) * (1 / A) * (25 / 26) = (10000 / 10426 : ℝ) * (cW * L / A) by ring,
      show cW * L * (400 / 401 : ℝ) * ((1 / A) * (1 - 1 / (1 + A / 4))) = cW * L * (400 / 401 : ℝ) * (1 / A) * (1 - 1 / (1 + A / 4)) by ring,
      show cW * L / (2 * A) = (1 / 2 : ℝ) * (cW * L / A) by ring,
      show cW * L / (10 * A) = (1 / 10 : ℝ) * (cW * L / A) by ring]
  · rw [hI1_eq, hwt1_at1]; simp only [one_pow, Nat.totient_one, Nat.cast_one, div_one]
    have hsum := Finset.sum_le_sum fun j hj => hI_blk_hi j (Finset.mem_range.mp hj)
    have hhi_s : (∑ j ∈ Finset.range Q, (cW * Δ * L + (2 * CW + 2)) / (1 + A * t j) ^ 2) ≤
        cW * L * (401 / 400 : ℝ) * ((1 / A) * (1 - 1 / (1 + A / 4))) + (Q : ℝ) * (2 * CW + 2) := by
      have hpt : ∀ j ∈ Finset.range Q,
          (cW * Δ * L + (2 * CW + 2)) / (1 + A * t j) ^ 2 ≤
          cW * L * (401 / 400 : ℝ) * (Δ / ((1 + A * t j) * (1 + A * t (j + 1)))) + (2 * CW + 2) := fun j _ => by
        rw [add_div]
        have hpos1 : 0 < 1 + A * t j := by dsimp only [t]; positivity
        have hpos2 : 0 < 1 + A * t (j + 1) := by dsimp only [t]; positivity
        have h1 : 1 ≤ (1 + A * t j) ^ 2 := by
          have hnn : 0 ≤ A * t j := by dsimp only [t]; positivity
          nlinarith only [hnn]
        have herr : (2 * CW + 2) / (1 + A * t j) ^ 2 ≤ 2 * CW + 2 := by
          rw [div_le_iff₀ (by positivity)]; nlinarith only [h1, hCW]
        have hstep : 1 / (1 + A * t j) ^ 2 ≤ (401 / 400 : ℝ) / ((1 + A * t j) * (1 + A * t (j + 1))) := by
          rw [div_le_div_iff₀ (pow_pos hpos1 2) (mul_pos hpos1 hpos2)]; nlinarith only [hratio_step j, hpos1]
        have hm := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ cW * Δ * L)
        linarith only [hm, herr, show cW * Δ * L * (1 / (1 + A * t j) ^ 2) = cW * Δ * L / (1 + A * t j) ^ 2 by ring,
          show cW * Δ * L * ((401 / 400 : ℝ) / ((1 + A * t j) * (1 + A * t (j + 1)))) =
            cW * L * (401 / 400 : ℝ) * (Δ / ((1 + A * t j) * (1 + A * t (j + 1)))) by ring]
      have hs := Finset.sum_le_sum hpt
      rwa [Finset.sum_add_distrib, ← Finset.mul_sum, htel_I, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    have hmain_hi := mul_le_mul_of_nonneg_left (show 1 - 1 / (1 + A / 4) ≤ 1 by linarith [show (0 : ℝ) < 1 / (1 + A / 4) by positivity])
      (by positivity : 0 ≤ cW * L * (401 / 400 : ℝ) * (1 / A))
    have hpos : 0 ≤ cW * L / A := by positivity
    linarith only [hsum, hhi_s, hmain_hi, herr_small, hpos,
      show cW * L * (401 / 400 : ℝ) * (1 / A) * 1 = (401 / 400 : ℝ) * (cW * L / A) by ring,
      show cW * L * (401 / 400 : ℝ) * ((1 / A) * (1 - 1 / (1 + A / 4))) = cW * L * (401 / 400 : ℝ) * (1 / A) * (1 - 1 / (1 + A / 4)) by ring,
      show 2 * cW * L / A = 2 * (cW * L / A) by ring,
      show cW * L / (10 * A) = (1 / 10 : ℝ) * (cW * L / A) by ring]
  · rw [hJ1_eq]
    have hsum := Finset.sum_le_sum fun j hj => hJ_blk_lo j (Finset.mem_range.mp hj)
    have hsub_s : cW * L * ((400 / 401 : ℝ) * (Real.log (1 + A / 4) / A)) - (Q : ℝ) * (2 * CW + 2) ≤
        ∑ j ∈ Finset.range Q, (cW * Δ * L - (2 * CW + 2)) / (1 + A * t (j + 1)) := by
      have hpt : ∀ j ∈ Finset.range Q,
          cW * L * (Δ / (1 + A * t (j + 1))) - (2 * CW + 2) ≤
          (cW * Δ * L - (2 * CW + 2)) / (1 + A * t (j + 1)) := fun j _ => by
        rw [sub_div]
        have h1 : 1 ≤ 1 + A * t (j + 1) := by
          have hnn : 0 ≤ A * t (j + 1) := by dsimp only [t]; positivity
          linarith only [hnn]
        have herr : (2 * CW + 2) / (1 + A * t (j + 1)) ≤ 2 * CW + 2 := by
          rw [div_le_iff₀ (by linarith only [h1])]; nlinarith only [h1, hCW]
        linarith only [herr, show cW * Δ * L / (1 + A * t (j + 1)) = cW * L * (Δ / (1 + A * t (j + 1))) by ring]
      have hs := Finset.sum_le_sum hpt
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
      exact (sub_le_sub_right (mul_le_mul_of_nonneg_left htel_J_lo (by positivity)) _).trans hs
    have h1_nn : 0 ≤ TZPS.wt1 W A R 1 / ((1 : ℕ).totient : ℝ) := div_nonneg (TZPS.wt1_nonneg (by linarith) hR2) (Nat.cast_nonneg _)
    have hpos : 0 ≤ cW * L * Real.log (1 + A / 4) / A := by positivity
    linarith only [hsum, hsub_s, h1_nn, herr_J, hpos,
      show cW * L * ((400 / 401 : ℝ) * (Real.log (1 + A / 4) / A)) = (400 / 401 : ℝ) * (cW * L * Real.log (1 + A / 4) / A) by ring,
      show cW * L * Real.log (1 + A / 4) / (2 * A) = (1 / 2 : ℝ) * (cW * L * Real.log (1 + A / 4) / A) by ring,
      show cW * L * Real.log (1 + A / 4) / (10 * A) = (1 / 10 : ℝ) * (cW * L * Real.log (1 + A / 4) / A) by ring]
  · rw [hJ1_eq, hwt1_at1]; simp only [Nat.totient_one, Nat.cast_one, div_one]
    have hsum := Finset.sum_le_sum fun j hj => hJ_blk_hi j (Finset.mem_range.mp hj)
    have hhi_s : (∑ j ∈ Finset.range Q, (cW * Δ * L + (2 * CW + 2)) / (1 + A * t j)) ≤
        cW * L * ((401 / 400 : ℝ) * (Real.log (1 + A / 4) / A)) + (Q : ℝ) * (2 * CW + 2) := by
      have hpt : ∀ j ∈ Finset.range Q,
          (cW * Δ * L + (2 * CW + 2)) / (1 + A * t j) ≤
          cW * L * (Δ / (1 + A * t j)) + (2 * CW + 2) := fun j _ => by
        rw [add_div]
        have h1 : 1 ≤ 1 + A * t j := by
          have hnn : 0 ≤ A * t j := by dsimp only [t]; positivity
          linarith only [hnn]
        have herr : (2 * CW + 2) / (1 + A * t j) ≤ 2 * CW + 2 := by
          rw [div_le_iff₀ (by linarith only [h1])]; nlinarith only [h1, hCW]
        linarith only [herr, show cW * Δ * L / (1 + A * t j) = cW * L * (Δ / (1 + A * t j)) by ring]
      have hs := Finset.sum_le_sum hpt
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
      exact hs.trans (add_le_add (mul_le_mul_of_nonneg_left htel_J_hi (by positivity : 0 ≤ cW * L)) le_rfl)
    have hpos : 0 ≤ cW * L * Real.log (1 + A / 4) / A := by positivity
    linarith only [hsum, hhi_s, herr_J, hpos,
      show cW * L * ((401 / 400 : ℝ) * (Real.log (1 + A / 4) / A)) = (401 / 400 : ℝ) * (cW * L * Real.log (1 + A / 4) / A) by ring,
      show 2 * cW * L * Real.log (1 + A / 4) / A = 2 * (cW * L * Real.log (1 + A / 4) / A) by ring,
      show cW * L * Real.log (1 + A / 4) / (10 * A) = (1 / 10 : ℝ) * (cW * L * Real.log (1 + A / 4) / A) by ring]

set_option maxHeartbeats 600000 in
/-- Explicit uniform error bound on `sqfHarmonic (Wz zStar Wbad) u` for all `1 ≤ u ≤ R`. -/
lemma sqfHarmonic_Wz_approx_on_R {zStar Wbad R : ℕ}
    (hWb : 1 ≤ Wbad) (hz : 100 ≤ zStar) (hR : 4 ≤ R)
    (hWbad_le : ∀ p ∈ Wbad.primeFactors, p ≤ zStar)
    (hzR2 : 16 * (Real.log (R : ℝ)) ^ 2 ≤ (zStar : ℝ)) :
    ∀ u : ℕ, 1 ≤ u → u ≤ R →
      |TZPS.sqfHarmonic (Wz zStar Wbad) u -
        (((Wz zStar Wbad).totient : ℝ) / ((Wz zStar Wbad : ℕ) : ℝ)) * Real.log (u : ℝ)| ≤
      2000 * (Real.log (zStar : ℝ)) ^ 2 + 6 := by
  intro u hu huR
  set W := Wz zStar Wbad
  set S := SZ zStar Wbad
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast Wz_pos (zStar := zStar) hWb
  have hphi_pos : (0 : ℝ) < (W.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Wz_pos (zStar := zStar) hWb)
  have hzR : (100 : ℝ) ≤ (zStar : ℝ) := by exact_mod_cast hz
  have hlogz_ge4 : (4 : ℝ) ≤ Real.log (zStar : ℝ) := by
    have he4 : Real.exp 4 ≤ 100 := by
      have h1 := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 4) (by norm_num)
      simp [Finset.sum_range_succ, Nat.factorial] at h1; rw [abs_le] at h1
      have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 3 ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 4
        _ ≤ 100 := by norm_num
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 4) (he4.trans hzR)
  have hlogz_pos : 0 < Real.log (zStar : ℝ) := by linarith
  have hlogR_ge1 : (1 : ℝ) ≤ Real.log (R : ℝ) := by
    have h4 : (4 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have he1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (he1.trans h4)
  have hS_pr : ∀ p ∈ S, p.Prime := fun _ hp => SZ_prime hp
  have hS_lo : ∀ p : ℕ, p.Prime → p ≤ zStar → p ∈ S := fun p hp hle =>
    Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hle⟩, hp⟩)
  have hS_hi : ∀ p ∈ S, p ≤ zStar := fun p hp => by
    rcases Finset.mem_union.mp hp with h1 | h2
    · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
    · exact hWbad_le p h2
  have heu : eulerInv S = (W : ℝ) / (W.totient : ℝ) := eulerInv_SZ_eq_div_totient hWb
  rw [sqfHarmonic_Wz_eq_roughHarmonic hWb]
  -- Lower bound: `roughHarmonic S u ≥ (φ(W)/W) * log u`
  have hlo : ((W.totient : ℝ) / (W : ℝ)) * Real.log (u : ℝ) ≤ roughHarmonic S u := by
    have h1 := roughHarmonic_ge hS_pr hu
    rw [heu] at h1
    refine le_trans ?_ h1
    exact le_of_eq (by field_simp [hW_pos.ne', hphi_pos.ne'])
  -- Upper bound via `roughHarmonic_le` with `v = ⌊exp (1000 * (log zStar)^2)⌋₊`
  set v : ℕ := Nat.floor (Real.exp (1000 * (Real.log (zStar : ℝ)) ^ 2))
  have hE_ge : (16000 : ℝ) ≤ 1000 * (Real.log (zStar : ℝ)) ^ 2 := by nlinarith
  have hv_half : Real.exp (1000 * (Real.log (zStar : ℝ)) ^ 2) / 2 ≤ (v : ℝ) := by
    have h2 : (2 : ℝ) ≤ Real.exp (1000 * (Real.log (zStar : ℝ)) ^ 2) := by
      linarith [Real.add_one_le_exp (1000 * (Real.log (zStar : ℝ)) ^ 2)]
    linarith [Nat.sub_one_lt_floor (Real.exp (1000 * (Real.log (zStar : ℝ)) ^ 2))]
  have hv_pos : 1 ≤ v := Nat.le_floor (by rw [Nat.cast_one]; linarith [Real.add_one_le_exp (1000 * (Real.log (zStar : ℝ)) ^ 2)])
  have hv_le_exp : (v : ℝ) ≤ Real.exp (1000 * (Real.log (zStar : ℝ)) ^ 2) := Nat.floor_le (Real.exp_pos _).le
  have hlogv_le : Real.log (v : ℝ) ≤ 1000 * (Real.log (zStar : ℝ)) ^ 2 := by
    simpa [Real.log_exp] using Real.log_le_log (by exact_mod_cast hv_pos) hv_le_exp
  have hlogv_ge : 500 * (Real.log (zStar : ℝ)) ^ 2 ≤ Real.log (v : ℝ) := by
    have hl := Real.log_le_log (by positivity) hv_half
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at hl
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    nlinarith
  set σ : ℝ := 1 / (4 * Real.log (zStar : ℝ))
  set δ : ℝ := 2 / (zStar : ℝ)
  have hσ_pos : 0 < σ := by dsimp only [σ]; positivity
  have hδ_lt1 : δ < 1 := by dsimp only [δ]; rw [div_lt_one (by linarith)]; linarith
  have hS_card : (S.card : ℝ) ≤ (zStar : ℝ) := by
    have hsub : S ⊆ Finset.Icc 1 zStar := fun p hp => Finset.mem_Icc.mpr ⟨(hS_pr p hp).one_le, hS_hi p hp⟩
    have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc
    exact_mod_cast (show S.card ≤ zStar by omega)
  have h2pow_v : (zStar : ℝ) ^ 2 ≤ (2 : ℝ) ^ v := by
    have hv_ge_z2 : (zStar : ℝ) ^ 2 ≤ (v : ℝ) := by
      have h1 : 2 * Real.log (zStar : ℝ) + 1 ≤ 500 * (Real.log (zStar : ℝ)) ^ 2 := by nlinarith
      have h2 := Real.exp_le_exp.mpr (h1.trans hlogv_ge)
      rw [Real.exp_log (by exact_mod_cast hv_pos)] at h2
      have hz2 : (zStar : ℝ) ^ 2 = Real.exp (2 * Real.log (zStar : ℝ)) := by
        rw [show (2 : ℝ) * Real.log (zStar : ℝ) = ((2 : ℕ) : ℝ) * Real.log (zStar : ℝ) by norm_num,
            Real.exp_nat_mul, Real.exp_log (by linarith)]
      have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
      rw [hz2]; rw [Real.exp_add] at h2; nlinarith [Real.exp_pos (2 * Real.log (zStar : ℝ))]
    have hnat : (v : ℝ) ≤ (2 : ℝ) ^ v := by
      have : ∀ n : ℕ, n ≤ 2 ^ n := fun n => Nat.lt_two_pow_self.le
      exact_mod_cast this v
    exact hv_ge_z2.trans hnat
  have hterm1 : (S.card : ℝ) / (2 : ℝ) ^ v ≤ 1 / (zStar : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith [hS_card, h2pow_v]
  have hterm2 : (v : ℝ) ^ (-σ) * Real.exp (6 * σ * (Real.log (zStar : ℝ) + 6)) ≤ 1 / (zStar : ℝ) := by
    rw [Real.rpow_def_of_pos (by exact_mod_cast hv_pos), ← Real.exp_add]
    have h1 : Real.log (v : ℝ) * -σ + 6 * σ * (Real.log (zStar : ℝ) + 6) ≤ -Real.log (zStar : ℝ) := by
      have hσ_mul : σ * Real.log (zStar : ℝ) = 1 / 4 := by dsimp only [σ]; field_simp [hlogz_pos.ne']
      have hmul := mul_le_mul_of_nonneg_left hlogv_ge hσ_pos.le
      have hre1 : σ * (500 * (Real.log (zStar : ℝ)) ^ 2) = 125 * Real.log (zStar : ℝ) := by
        dsimp only [σ]; field_simp [hlogz_pos.ne']; ring
      have hre2 : 6 * σ * (Real.log (zStar : ℝ) + 6) = 3 / 2 + 9 / Real.log (zStar : ℝ) := by
        dsimp only [σ]; field_simp [hlogz_pos.ne']; ring
      have h9 : 9 / Real.log (zStar : ℝ) ≤ 9 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlogz_ge4
      linarith
    calc Real.exp (Real.log (v : ℝ) * -σ + 6 * σ * (Real.log (zStar : ℝ) + 6))
        ≤ Real.exp (-Real.log (zStar : ℝ)) := Real.exp_le_exp.mpr h1
      _ = 1 / (zStar : ℝ) := by rw [Real.exp_neg, Real.exp_log (by linarith), one_div]
  have hup := roughHarmonic_le hS_pr (Z0 := zStar) (Zmax := zStar) (u := u) (v := v)
    (by omega) (by omega) hu hv_pos hS_lo hS_hi hσ_pos le_rfl hδ_lt1 (by
      dsimp only [δ]
      linarith only [hterm1, hterm2, show (1 : ℝ) / (zStar : ℝ) + 1 / (zStar : ℝ) = 2 / (zStar : ℝ) by ring])
  rw [heu, Real.log_mul (by exact_mod_cast (show u ≠ 0 by omega)) (by exact_mod_cast (show v ≠ 0 by omega))] at hup
  have hfactor : Real.exp (Real.log (u : ℝ) / ((zStar : ℝ) * Real.log (zStar : ℝ))) / (1 - δ) ≤ 1 + 1 / Real.log (R : ℝ) := by
    have hlogu_le : Real.log (u : ℝ) ≤ Real.log (R : ℝ) := Real.log_le_log (by exact_mod_cast hu) (by exact_mod_cast huR)
    have harg : Real.log (u : ℝ) / ((zStar : ℝ) * Real.log (zStar : ℝ)) ≤ 1 / (4 * Real.log (R : ℝ)) := by
      have h1 : Real.log (u : ℝ) / ((zStar : ℝ) * Real.log (zStar : ℝ)) ≤ Real.log (R : ℝ) / (zStar : ℝ) := by
        refine (div_le_div_of_nonneg_right hlogu_le (by positivity)).trans ?_
        exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by nlinarith)
      have h2 : Real.log (R : ℝ) / (zStar : ℝ) ≤ 1 / (4 * Real.log (R : ℝ)) := by
        rw [div_le_div_iff₀ (by linarith) (by positivity)]; nlinarith
      exact h1.trans h2
    have hexp_le : Real.exp (1 / (4 * Real.log (R : ℝ))) ≤ 1 + 1 / (2 * Real.log (R : ℝ)) := by
      have h1 := Real.add_one_le_exp (-(1 / (4 * Real.log (R : ℝ))))
      have hinv : 1 - 1 / (4 * Real.log (R : ℝ)) ≤ (Real.exp (1 / (4 * Real.log (R : ℝ))))⁻¹ := by
        rw [← Real.exp_neg]; linarith
      have hm := mul_le_mul_of_nonneg_left hinv (Real.exp_pos (1 / (4 * Real.log (R : ℝ)))).le
      rw [mul_inv_cancel₀ (Real.exp_pos (1 / (4 * Real.log (R : ℝ)))).ne'] at hm
      have hpos : 0 < 1 - 1 / (4 * Real.log (R : ℝ)) := by
        have : 1 / (4 * Real.log (R : ℝ)) ≤ 1 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
        linarith
      have hle1 : Real.exp (1 / (4 * Real.log (R : ℝ))) ≤ 1 / (1 - 1 / (4 * Real.log (R : ℝ))) :=
        (le_div_iff₀ hpos).mpr (by linarith)
      refine hle1.trans ?_
      rw [div_le_iff₀ hpos]
      have hsq : 0 ≤ 1 / (8 * (Real.log (R : ℝ)) ^ 2) := by positivity
      have hre : (1 + 1 / (2 * Real.log (R : ℝ))) * (1 - 1 / (4 * Real.log (R : ℝ))) =
          1 + 1 / (4 * Real.log (R : ℝ)) - 1 / (8 * (Real.log (R : ℝ)) ^ 2) := by
        field_simp [(by linarith : Real.log (R : ℝ) ≠ 0)]; ring
      have hcmp : 1 / (8 * (Real.log (R : ℝ)) ^ 2) ≤ 1 / (4 * Real.log (R : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
    have hδ_le : δ ≤ 1 / (8 * Real.log (R : ℝ)) := by
      dsimp only [δ]; rw [div_le_div_iff₀ (by linarith) (by positivity)]
      have h1 : 16 * Real.log (R : ℝ) ≤ 16 * (Real.log (R : ℝ)) ^ 2 := by nlinarith only [hlogR_ge1]
      linarith only [h1, hzR2]
    have h1mδ : 1 - 1 / (8 * Real.log (R : ℝ)) ≤ 1 - δ := by linarith only [hδ_le]
    have hpos8 : 0 < 1 - 1 / (8 * Real.log (R : ℝ)) := by
      have : 1 / (8 * Real.log (R : ℝ)) ≤ 1 / 8 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hlogR_ge1])
      linarith only [this]
    have hdiv_le : Real.exp (Real.log (u : ℝ) / ((zStar : ℝ) * Real.log (zStar : ℝ))) / (1 - δ) ≤
        (1 + 1 / (2 * Real.log (R : ℝ))) / (1 - 1 / (8 * Real.log (R : ℝ))) :=
      div_le_div₀ (by positivity) ((Real.exp_le_exp.mpr harg).trans hexp_le) hpos8 h1mδ
    refine hdiv_le.trans ?_
    rw [div_le_iff₀ hpos8]
    have hre : (1 + 1 / Real.log (R : ℝ)) * (1 - 1 / (8 * Real.log (R : ℝ))) =
        1 + 7 / (8 * Real.log (R : ℝ)) - 1 / (8 * (Real.log (R : ℝ)) ^ 2) := by
      field_simp [(by linarith only [hlogR_ge1] : Real.log (R : ℝ) ≠ 0)]; ring
    have hcmp : 1 / (8 * (Real.log (R : ℝ)) ^ 2) ≤ 3 / (8 * Real.log (R : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hlogR_ge1]
    linarith only [hre, hcmp,
      show 7 / (8 * Real.log (R : ℝ)) - 3 / (8 * Real.log (R : ℝ)) = 1 / (2 * Real.log (R : ℝ)) by ring]
  have hup_rew : Real.exp (Real.log (u : ℝ) / ((zStar : ℝ) * Real.log (zStar : ℝ))) *
        (Real.log (u : ℝ) + Real.log (v : ℝ) + 1) / ((1 - δ) * ((W : ℝ) / (W.totient : ℝ))) =
      (Real.exp (Real.log (u : ℝ) / ((zStar : ℝ) * Real.log (zStar : ℝ))) / (1 - δ)) *
        ((W.totient : ℝ) / (W : ℝ)) * (Real.log (u : ℝ) + Real.log (v : ℝ) + 1) := by
    field_simp [hW_pos.ne', hphi_pos.ne', (by linarith : 1 - δ ≠ 0)]
  rw [hup_rew] at hup
  have hsum_nn : 0 ≤ Real.log (u : ℝ) + Real.log (v : ℝ) + 1 := by
    have : 0 ≤ Real.log (u : ℝ) := Real.log_nonneg (by exact_mod_cast hu)
    have : 0 ≤ Real.log (v : ℝ) := Real.log_nonneg (by exact_mod_cast hv_pos)
    linarith
  have hup2 := hup.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hfactor (by positivity : 0 ≤ (W.totient : ℝ) / (W : ℝ))) hsum_nn)
  have hphi_le1 : (W.totient : ℝ) / (W : ℝ) ≤ 1 := (div_le_one hW_pos).mpr (by exact_mod_cast Nat.totient_le W)
  have hlogu_div : Real.log (u : ℝ) / Real.log (R : ℝ) ≤ 1 :=
    (div_le_one (by linarith)).mpr (Real.log_le_log (by exact_mod_cast hu) (by exact_mod_cast huR))
  have hinv_R : 1 / Real.log (R : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hlogR_ge1
  have hdiff_le : (1 + 1 / Real.log (R : ℝ)) * ((W.totient : ℝ) / (W : ℝ)) * (Real.log (u : ℝ) + Real.log (v : ℝ) + 1) -
      ((W.totient : ℝ) / (W : ℝ)) * Real.log (u : ℝ) ≤ 2000 * (Real.log (zStar : ℝ)) ^ 2 + 6 := by
    have hre : (1 + 1 / Real.log (R : ℝ)) * ((W.totient : ℝ) / (W : ℝ)) * (Real.log (u : ℝ) + Real.log (v : ℝ) + 1) -
        ((W.totient : ℝ) / (W : ℝ)) * Real.log (u : ℝ) =
        ((W.totient : ℝ) / (W : ℝ)) * ((Real.log (u : ℝ) / Real.log (R : ℝ)) +
          (1 + 1 / Real.log (R : ℝ)) * (Real.log (v : ℝ) + 1)) := by ring
    rw [hre]
    have hlogv_nn : 0 ≤ Real.log (v : ℝ) := Real.log_nonneg (by exact_mod_cast hv_pos)
    have hin : (Real.log (u : ℝ) / Real.log (R : ℝ)) + (1 + 1 / Real.log (R : ℝ)) * (Real.log (v : ℝ) + 1) ≤
        2000 * (Real.log (zStar : ℝ)) ^ 2 + 6 := by nlinarith
    exact (mul_le_of_le_one_left (by positivity) hphi_le1).trans hin
  rw [abs_le]; constructor <;> linarith

/-- Mertens ratio bound: `(φ(W') / W') * (Wz / φ(Wz)) ≤ 25` when `log zStar / log D ≤ 20` and `D` is large. -/
lemma euler_ratio_W'_Wz_le :
    ∃ Z_e : ℕ, 100 ≤ Z_e ∧ ∀ {D zStar Wbad : ℕ}, Z_e ≤ D → D ≤ zStar → 1 ≤ Wbad →
      Real.log (zStar : ℝ) ≤ 20 * Real.log (D : ℝ) →
      let W' := TZPS.primorial D * Wbad
      let W := Wz zStar Wbad
      ((W'.totient : ℝ) / (W' : ℝ)) * ((W : ℝ) / (W.totient : ℝ)) ≤ 25 := by
  have hlim := ChenMertens.mertens_third_asymptotic
  rw [Metric.tendsto_nhds] at hlim
  obtain ⟨Z0, hZ0⟩ := Filter.eventually_atTop.mp (hlim (Real.exp (-Real.eulerMascheroniConstant) / 10)
    (div_pos (Real.exp_pos _) (by norm_num)))
  set Z_e : ℕ := max 100 (Nat.ceil Z0 + 1)
  refine ⟨Z_e, le_max_left _ _, fun {D zStar Wbad} hD hDz hWb hratio => ?_⟩
  dsimp only
  set W' := TZPS.primorial D * Wbad
  set W := Wz zStar Wbad
  have hD100 : 100 ≤ D := (le_max_left _ _).trans hD
  have hW'_pos : 1 ≤ W' := Nat.mul_pos (TZPS.primorial_pos D) hWb
  have hW_pos : 1 ≤ W := Wz_pos hWb
  have hW'_dvd : W' ∣ W := Nat.mul_dvd_mul_right
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hDz))) Wbad
  have hpf_sub : W'.primeFactors ⊆ W.primeFactors :=
    Nat.primeFactors_mono hW'_dvd (by omega)
  have hratio_prod : ((W'.totient : ℝ) / (W' : ℝ)) * ((W : ℝ) / (W.totient : ℝ)) =
      eulerInv (W.primeFactors \ W'.primeFactors) := by
    have h1 := eulerInv_primeFactors_eq hW'_pos
    have h2 := eulerInv_primeFactors_eq hW_pos
    have hunion : W'.primeFactors ∪ (W.primeFactors \ W'.primeFactors) = W.primeFactors :=
      Finset.union_sdiff_of_subset hpf_sub
    have hprod : eulerInv W.primeFactors = eulerInv W'.primeFactors * eulerInv (W.primeFactors \ W'.primeFactors) := by
      unfold eulerInv; conv_lhs => rw [← hunion]
      exact Finset.prod_union Finset.disjoint_sdiff
    rw [h1, h2] at hprod
    have hW'R : (W' : ℝ) ≠ 0 := by exact_mod_cast (show W' ≠ 0 by omega)
    have hphi'R : (W'.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hW'_pos).ne'
    have hWR : (W : ℝ) ≠ 0 := by exact_mod_cast (show W ≠ 0 by omega)
    have hphiR : (W.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hW_pos).ne'
    field_simp [hW'R, hphi'R, hWR, hphiR] at hprod ⊢
    linarith [hprod]
  rw [hratio_prod]
  have hsdiff_sub : W.primeFactors \ W'.primeFactors ⊆ (Finset.Ioc D zStar).filter Nat.Prime := fun p hp => by
    obtain ⟨hpW, hp_nW'⟩ := Finset.mem_sdiff.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hpW
    have hpdW := Nat.dvd_of_mem_primeFactors hpW
    have hndW' : ¬ p ∣ W' := fun h => hp_nW' (Nat.mem_primeFactors.mpr ⟨hpp, h, by omega⟩)
    have hgtD : D < p := by
      by_contra hle; push Not at hle
      exact hndW' (dvd_trans ((TZPS.prime_dvd_primorial_iff hpp).mpr hle) (dvd_mul_right _ _))
    have hleZ : p ≤ zStar := by
      rcases hpp.dvd_mul.mp hpdW with h1 | h2
      · exact (TZPS.prime_dvd_primorial_iff hpp).mp h1
      · exact absurd (dvd_mul_of_dvd_right h2 _) hndW'
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgtD, hleZ⟩, hpp⟩
  have heu_le : eulerInv (W.primeFactors \ W'.primeFactors) ≤ eulerInv ((Finset.Ioc D zStar).filter Nat.Prime) := by
    unfold eulerInv
    conv_rhs => rw [← Finset.union_sdiff_of_subset hsdiff_sub]
    rw [Finset.prod_union Finset.disjoint_sdiff]
    have hge1 : (1 : ℝ) ≤ ∏ p ∈ ((Finset.Ioc D zStar).filter Nat.Prime) \ (W.primeFactors \ W'.primeFactors), (1 - 1 / (p : ℝ))⁻¹ := by
      calc (1 : ℝ) = ∏ _p ∈ ((Finset.Ioc D zStar).filter Nat.Prime) \ (W.primeFactors \ W'.primeFactors), (1 : ℝ) := Finset.prod_const_one.symm
        _ ≤ _ := TZPS.prod_le_prod_nonneg (fun _ _ => zero_le_one) fun p hp => by
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.two_le
            have h1 : 0 < 1 - 1 / (p : ℝ) := by
              have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2; linarith
            rw [one_le_inv₀ h1]; linarith [show (0 : ℝ) < 1 / (p : ℝ) by positivity]
    exact le_mul_of_one_le_right (eulerInv_pos fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).le hge1
  refine heu_le.trans ?_
  -- Evaluate Mertens 3rd theorem at `D + 1` and `zStar + 1`
  have hmert : ∀ N : ℕ, Z_e ≤ N →
      (9 / 10 : ℝ) * Real.exp (-Real.eulerMascheroniConstant) / Real.log ((N + 1 : ℕ) : ℝ) ≤
        (∏ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 - 1 / (p : ℝ))) ∧
      (∏ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 - 1 / (p : ℝ))) ≤
        (11 / 10 : ℝ) * Real.exp (-Real.eulerMascheroniConstant) / Real.log ((N + 1 : ℕ) : ℝ) := fun N hN => by
    have hZ0_le : Z0 ≤ ((N + 1 : ℕ) : ℝ) :=
      (Nat.le_ceil Z0).trans (by exact_mod_cast (show Nat.ceil Z0 ≤ N + 1 by have := (le_max_right 100 _).trans hN; omega))
    have hdist := hZ0 ((N + 1 : ℕ) : ℝ) hZ0_le
    rw [Real.dist_eq, abs_lt] at hdist
    have hset : (Finset.range (Nat.ceil ((N + 1 : ℕ) : ℝ))).filter Nat.Prime = (Finset.Icc 2 N).filter Nat.Prime := by
      rw [Nat.ceil_natCast]; ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      constructor; rintro ⟨h1, h2⟩; exact ⟨⟨h2.two_le, by omega⟩, h2⟩; rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨by omega, h3⟩
    rw [hset] at hdist
    have hlogN : 0 < Real.log ((N + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N + 1 by have := (le_max_left _ _).trans hN; omega))
    constructor
    · rw [div_le_iff₀ hlogN]; linarith [hdist.1]
    · rw [le_div_iff₀ hlogN]; linarith [hdist.2]
  have hmD := hmert D hD
  have hmZ := hmert zStar (hD.trans hDz)
  have hprod_split : (∏ p ∈ (Finset.Icc 2 zStar).filter Nat.Prime, (1 - 1 / (p : ℝ))) =
      (∏ p ∈ (Finset.Icc 2 D).filter Nat.Prime, (1 - 1 / (p : ℝ))) *
      (∏ p ∈ (Finset.Ioc D zStar).filter Nat.Prime, (1 - 1 / (p : ℝ))) := by
    have hdisj : Disjoint ((Finset.Icc 2 D).filter Nat.Prime) ((Finset.Ioc D zStar).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro p h1 h2; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    have hunion : (Finset.Icc 2 zStar).filter Nat.Prime = (Finset.Icc 2 D).filter Nat.Prime ∪ (Finset.Ioc D zStar).filter Nat.Prime := by
      ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩; by_cases h : p ≤ D; exact Or.inl ⟨⟨h1, h⟩, hp⟩; exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩); exact ⟨⟨h1, h2.trans hDz⟩, hp⟩; exact ⟨⟨hp.two_le, h2⟩, hp⟩
    rw [hunion, Finset.prod_union hdisj]
  have heu_Ioc : eulerInv ((Finset.Ioc D zStar).filter Nat.Prime) =
      (∏ p ∈ (Finset.Icc 2 D).filter Nat.Prime, (1 - 1 / (p : ℝ))) /
      (∏ p ∈ (Finset.Icc 2 zStar).filter Nat.Prime, (1 - 1 / (p : ℝ))) := by
    unfold eulerInv
    have hpos_Ioc : 0 < ∏ p ∈ (Finset.Ioc D zStar).filter Nat.Prime, (1 - 1 / (p : ℝ)) := Finset.prod_pos fun p hp => by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2; linarith
    have hpos_D : 0 < ∏ p ∈ (Finset.Icc 2 D).filter Nat.Prime, (1 - 1 / (p : ℝ)) := Finset.prod_pos fun p hp => by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2; linarith
    rw [Finset.prod_inv_distrib, hprod_split, div_mul_eq_div_div, div_self hpos_D.ne', one_div]
  rw [heu_Ioc]
  have hlogD_pos : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < D by omega))
  have hlogD1_pos : 0 < Real.log ((D + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < D + 1 by omega))
  have hlogZ1_pos : 0 < Real.log ((zStar + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < zStar + 1 by omega))
  have hdiv_mert : (∏ p ∈ (Finset.Icc 2 D).filter Nat.Prime, (1 - 1 / (p : ℝ))) /
        (∏ p ∈ (Finset.Icc 2 zStar).filter Nat.Prime, (1 - 1 / (p : ℝ))) ≤
      ((11 / 10 : ℝ) * Real.exp (-Real.eulerMascheroniConstant) / Real.log ((D + 1 : ℕ) : ℝ)) /
      ((9 / 10 : ℝ) * Real.exp (-Real.eulerMascheroniConstant) / Real.log ((zStar + 1 : ℕ) : ℝ)) :=
    div_le_div₀ (by positivity) hmD.2 (by positivity) hmZ.1
  have hsimp : ((11 / 10 : ℝ) * Real.exp (-Real.eulerMascheroniConstant) / Real.log ((D + 1 : ℕ) : ℝ)) /
      ((9 / 10 : ℝ) * Real.exp (-Real.eulerMascheroniConstant) / Real.log ((zStar + 1 : ℕ) : ℝ)) =
      (11 / 9 : ℝ) * (Real.log ((zStar + 1 : ℕ) : ℝ) / Real.log ((D + 1 : ℕ) : ℝ)) := by
    have he := (Real.exp_pos (-Real.eulerMascheroniConstant)).ne'
    field_simp [he, hlogD1_pos.ne', hlogZ1_pos.ne']
  rw [hsimp] at hdiv_mert
  have hlogZ1_le : Real.log ((zStar + 1 : ℕ) : ℝ) ≤ Real.log (zStar : ℝ) + 1 := by
    have hle : ((zStar + 1 : ℕ) : ℝ) ≤ (zStar : ℝ) * Real.exp 1 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hz1 : (1 : ℝ) ≤ (zStar : ℝ) := by exact_mod_cast (show 1 ≤ zStar by omega)
      push_cast; nlinarith
    have h1 := Real.log_le_log (by exact_mod_cast (show 0 < zStar + 1 by omega)) hle
    rwa [Real.log_mul (by exact_mod_cast (show zStar ≠ 0 by omega)) (Real.exp_pos 1).ne', Real.log_exp] at h1
  have hlogD_le1 : Real.log (D : ℝ) ≤ Real.log ((D + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < D by omega)) (by exact_mod_cast Nat.le_succ D)
  have hlogD_ge4 : (4 : ℝ) ≤ Real.log (D : ℝ) := by
    have he4 : Real.exp 4 ≤ 100 := by
      have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 3 ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 4
        _ ≤ 100 := by norm_num
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 4) (he4.trans (by exact_mod_cast hD100))
  have hfrac_le : Real.log ((zStar + 1 : ℕ) : ℝ) / Real.log ((D + 1 : ℕ) : ℝ) ≤ 20 + 1 / 4 := by
    rw [div_le_iff₀ hlogD1_pos]; nlinarith
  nlinarith

end Merikoski4
