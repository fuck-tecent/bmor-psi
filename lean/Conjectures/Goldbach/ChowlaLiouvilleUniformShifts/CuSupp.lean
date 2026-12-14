import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuLongMajorAux

/- Adapted from Goldbach-Proofs contributors, Apache-2.0,
   ChowlaTypicalLiouvilleCancellation.lean, ChowlaMajor.qfp_sup_bound.
   Choose the truncation using H, leaving the coprimality gate at h.
   The character conductor may reach H times a power of its logarithm. -/

open Finset ArithmeticFunction Complex Filter
open scoped ArithmeticFunction.Moebius BigOperators Classical
noncomputable section
namespace CU.MA

private lemma uniform_qfp {ε A0 A₁ C_M : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hA0 : 1 ≤ A0) (_hA1 : 1 ≤ A₁) (hCM : 1 ≤ C_M)
    (hqfp : ∀ (Q H M Z T : ℕ) [NeZero Q] [NeZero H], 1 ≤ M → 8 ≤ Z → 1 ≤ T → T ≤ M →
      ∀ (χ : DirichletCharacter ℂ Q) (t0 : ℝ),
        ‖(M : ℂ)⁻¹ * ∑ m ∈ Ioc M (2 * M), χ (m : ZMod Q) * (if m.Coprime H then (1 : ℂ) else 0) *
          ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m * (m : ℂ) ^ ((t0 : ℂ) * I)‖ ≤
        2 * C_M * ((Q : ℝ) * (H : ℝ) * (2 + |t0|)) ^ (1 / 10000 : ℝ) * (T : ℝ) *
          ((2 * M : ℕ) : ℝ) ^ (GoldbachQuasiRh.q0a (1 / 2) + 1 / 10000) / (M : ℝ) +
        192 * Real.exp 6 * (Z : ℝ) ^ 6 * (T : ℝ) ^ (-(1 / Real.log (Z : ℝ))))
    {Q h H M Z : ℕ} [NeZero Q] [NeZero h] {L τ : ℝ}
    (hL10000 : 10000 ≤ L) (hshift : (h:ℝ) ≤ (H:ℝ))
    (hHlo : Real.exp L ≤ (H:ℝ))
    (hM_ge : (H : ℝ) ^ (1 / 100 : ℝ) ≤ (M : ℝ)) (hM1 : 1 ≤ M)
    (hQ_le : (Q : ℝ) ≤ L ^ A0 * (H : ℝ)) (hτ : |τ| ≤ L ^ (A0 + 4))
    (hZ_ge8 : 8 ≤ Z) (hZ_le : (Z : ℝ) ≤ Real.exp (L ^ (1 / 2 - ε / 16)))
    (hL2 : 64 * C_M * L ^ (2 * A0 + A₁ + 10) ≤ Real.exp (L / 1000))
    (hL3 : 1000 * Real.exp 6 * L ^ (A₁ + 1) ≤ Real.exp ((1 / 8000 : ℝ) * L ^ (1 / 2 + ε / 16)))
    (hL_eps8 : (10 ^ 6 : ℝ) ≤ L ^ (ε / 8))
    (χ : DirichletCharacter ℂ Q) :
    ‖GoldbachQuasiRh.q2w M h Z 0 Q χ τ‖ ≤ L ^ (-A₁) := by
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hHhalf : Real.exp (L / 2) ≤ (H:ℝ) :=
    (Real.exp_le_exp.mpr (by linarith only [hLpos])).trans hHlo
  have hH_posR : (0 : ℝ) < (H : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hHhalf
  have hH_ge1 : (1 : ℝ) ≤ (H : ℝ) := (Real.one_le_exp (by linarith)).trans hHhalf
  have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  let T : ℕ := ⌊(H : ℝ) ^ (1 / 1600 : ℝ)⌋₊
  have hH1600_ge2 : (2 : ℝ) ≤ (H : ℝ) ^ (1 / 1600 : ℝ) := by
    have h1 : Real.exp (L / 3200) ≤ (H : ℝ) ^ (1 / 1600 : ℝ) := by
      have : Real.exp (L / 3200) = (Real.exp (L / 2)) ^ (1 / 1600 : ℝ) := by
        rw [← Real.exp_mul]; congr 1; ring
      rw [this]; exact Real.rpow_le_rpow (Real.exp_nonneg _) hHhalf (by norm_num)
    have h2 : (2 : ℝ) ≤ Real.exp (L / 3200) := by
      have := Real.add_one_le_exp (L / 3200); linarith
    exact h2.trans h1
  have hT_ge1 : 1 ≤ T := Nat.le_floor (by linarith)
  have hT_le_M : T ≤ M := by
    have h1 : (T : ℝ) ≤ (H : ℝ) ^ (1 / 1600 : ℝ) := Nat.floor_le (by positivity)
    have h2 : (H : ℝ) ^ (1 / 1600 : ℝ) ≤ (H : ℝ) ^ (1 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hH_ge1 (by norm_num)
    exact_mod_cast h1.trans (h2.trans hM_ge)
  have hT_le_r : (T : ℝ) ≤ (H : ℝ) ^ (1 / 1600 : ℝ) := Nat.floor_le (by positivity)
  have hT_ge_half : (H : ℝ) ^ (1 / 1600 : ℝ) / 2 ≤ (T : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((H : ℝ) ^ (1 / 1600 : ℝ))
    linarith
  have hbound := hqfp Q h M Z T hM1 hZ_ge8 hT_ge1 hT_le_M χ τ
  have hq2w_eq : GoldbachQuasiRh.q2w M h Z 0 Q χ τ =
      (M : ℂ)⁻¹ * ∑ m ∈ Ioc M (2 * M), χ (m : ZMod Q) * (if m.Coprime h then (1 : ℂ) else 0) *
        ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m * (m : ℂ) ^ ((τ : ℂ) * I) := by
    unfold GoldbachQuasiRh.q2w; simp only [add_zero]
  rw [hq2w_eq]
  -- Term 1 ≤ (1/2) * L^{-A₁}
  have hterm1 :
      2 * C_M * ((Q : ℝ) * (h : ℝ) * (2 + |τ|)) ^ (1 / 10000 : ℝ) * (T : ℝ) *
        ((2 * M : ℕ) : ℝ) ^ (GoldbachQuasiRh.q0a (1 / 2) + 1 / 10000) / (M : ℝ) ≤
      (1 / 2 : ℝ) * L ^ (-A₁) := by
    have hq0a : GoldbachQuasiRh.q0a (1 / 2) + 1 / 10000 = 3 / 4 + 1 / 10000 := by
      unfold GoldbachQuasiRh.q0a; norm_num
    rw [hq0a]
    have h2τ : 2 + |τ| ≤ 3 * L ^ (A0 + 4) := by
      have h1 : (1 : ℝ) ≤ L ^ (A0 + 4) := Real.one_le_rpow hL1 (by linarith)
      linarith
    have hQhτ : ((Q : ℝ) * (h : ℝ) * (2 + |τ|)) ^ (1 / 10000 : ℝ) ≤
        3 * L ^ (2 * A0 + 4) * (H : ℝ) ^ (2 / 10000 : ℝ) := by
      have hinner : (Q : ℝ) * (h : ℝ) * (2 + |τ|) ≤ (3 * L ^ (2 * A0 + 4)) * (H : ℝ) ^ (2 : ℝ) := by
        have h1 : (Q : ℝ) * (h : ℝ) ≤ L ^ A0 * (H : ℝ) ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
          calc (Q : ℝ) * (h : ℝ) ≤ (L ^ A0 * (H : ℝ)) * (H : ℝ) :=
                mul_le_mul hQ_le hshift (by positivity) (by positivity)
            _ = L ^ A0 * ((H : ℝ) * (H : ℝ)) := by ring
        calc (Q : ℝ) * (h : ℝ) * (2 + |τ|)
            ≤ (L ^ A0 * (H : ℝ) ^ (2 : ℝ)) * (3 * L ^ (A0 + 4)) :=
              mul_le_mul h1 h2τ (by positivity) (by positivity)
          _ = 3 * (L ^ A0 * L ^ (A0 + 4)) * (H : ℝ) ^ (2 : ℝ) := by ring
          _ = (3 * L ^ (2 * A0 + 4)) * (H : ℝ) ^ (2 : ℝ) := by
              rw [← Real.rpow_add hLpos, show A0 + (A0 + 4) = 2 * A0 + 4 by ring]
      have hge1 : 1 ≤ 3 * L ^ (2 * A0 + 4) := by
        have := Real.one_le_rpow hL1 (show (0 : ℝ) ≤ 2 * A0 + 4 by linarith); linarith
      calc ((Q : ℝ) * (h : ℝ) * (2 + |τ|)) ^ (1 / 10000 : ℝ)
          ≤ ((3 * L ^ (2 * A0 + 4)) * (H : ℝ) ^ (2 : ℝ)) ^ (1 / 10000 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hinner (by norm_num)
        _ = (3 * L ^ (2 * A0 + 4)) ^ (1 / 10000 : ℝ) * ((H : ℝ) ^ (2 : ℝ)) ^ (1 / 10000 : ℝ) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ ≤ (3 * L ^ (2 * A0 + 4)) ^ (1 : ℝ) * (H : ℝ) ^ (2 / 10000 : ℝ) := by
            rw [← Real.rpow_mul hH_posR.le, show (2 : ℝ) * (1 / 10000 : ℝ) = 2 / 10000 by norm_num]
            exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)) (by positivity)
        _ = 3 * L ^ (2 * A0 + 4) * (H : ℝ) ^ (2 / 10000 : ℝ) := by rw [Real.rpow_one]
    have hM_fac : ((2 * M : ℕ) : ℝ) ^ (3 / 4 + 1 / 10000 : ℝ) / (M : ℝ) ≤
        2 * (H : ℝ) ^ (-(1 / 400 : ℝ) + 1 / 1000000) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) hM_posR.le]
      have h2p : (2 : ℝ) ^ (3 / 4 + 1 / 10000 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (3 / 4 + 1 / 10000 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      have hM_div : (M : ℝ) ^ (3 / 4 + 1 / 10000 : ℝ) / (M : ℝ) = (M : ℝ) ^ (-(1 / 4 : ℝ) + 1 / 10000) := by
        conv_lhs => rhs; rw [← Real.rpow_one (M : ℝ)]
        rw [← Real.rpow_sub hM_posR]; congr 1; ring
      have hM_neg : (M : ℝ) ^ (-(1 / 4 : ℝ) + 1 / 10000) ≤ (H : ℝ) ^ (-(1 / 400 : ℝ) + 1 / 1000000) := by
        calc (M : ℝ) ^ (-(1 / 4 : ℝ) + 1 / 10000)
            ≤ ((H : ℝ) ^ (1 / 100 : ℝ)) ^ (-(1 / 4 : ℝ) + 1 / 10000) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hM_ge (by norm_num)
          _ = (H : ℝ) ^ (-(1 / 400 : ℝ) + 1 / 1000000) := by
              rw [← Real.rpow_mul hH_posR.le]; congr 1; norm_num
      calc (2 : ℝ) ^ (3 / 4 + 1 / 10000 : ℝ) * (M : ℝ) ^ (3 / 4 + 1 / 10000 : ℝ) / (M : ℝ)
          = (2 : ℝ) ^ (3 / 4 + 1 / 10000 : ℝ) * ((M : ℝ) ^ (3 / 4 + 1 / 10000 : ℝ) / (M : ℝ)) := by ring
        _ ≤ 2 * (H : ℝ) ^ (-(1 / 400 : ℝ) + 1 / 1000000) := by
            rw [hM_div]; exact mul_le_mul h2p hM_neg (by positivity) (by norm_num)
    have hH_decay : (H : ℝ) ^ (2 / 10000 : ℝ) * (H : ℝ) ^ (1 / 1600 : ℝ) *
        (H : ℝ) ^ (-(1 / 400 : ℝ) + 1 / 1000000) ≤ Real.exp (-(L / 800)) := by
      rw [← Real.rpow_add hH_posR, ← Real.rpow_add hH_posR]
      have h1 : (H : ℝ) ^ (2 / 10000 + 1 / 1600 + (-(1 / 400 : ℝ) + 1 / 1000000)) ≤
          (H : ℝ) ^ (-(1 / 800 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hH_ge1 (by norm_num)
      have h2 : (H : ℝ) ^ (-(1 / 800 : ℝ)) ≤ (Real.exp L) ^ (-(1 / 800 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hHlo (by norm_num)
      rw [← Real.exp_mul] at h2
      have h3 : L * (-(1 / 800 : ℝ)) = -(L / 800) := by ring
      rw [h3] at h2
      exact h1.trans h2
    have hpre : 12 * C_M * L ^ (2 * A0 + 4) * Real.exp (-(L / 800)) ≤ (1 / 2 : ℝ) * L ^ (-A₁) := by
      have hLA1_pos : 0 < L ^ A₁ := Real.rpow_pos_of_pos hLpos A₁
      have hpow_le : 24 * C_M * L ^ (2 * A0 + 4) * L ^ A₁ ≤ Real.exp (L / 1000) := by
        have h1 : L ^ (2 * A0 + 4) * L ^ A₁ = L ^ (2 * A0 + A₁ + 4) := by
          rw [← Real.rpow_add hLpos]; congr 1; ring
        have h2 : L ^ (2 * A0 + A₁ + 4) ≤ L ^ (2 * A0 + A₁ + 10) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        rw [mul_assoc, h1]
        have h3 : 24 * C_M * L ^ (2 * A0 + A₁ + 4) ≤ 64 * C_M * L ^ (2 * A0 + A₁ + 10) := by
          nlinarith only [hCM, h2, Real.rpow_pos_of_pos hLpos (2 * A0 + A₁ + 4)]
        exact h3.trans hL2
      have hexp_half : Real.exp (L / 1000) * Real.exp (-(L / 800)) ≤ 1 := by
        rw [← Real.exp_add, show L / 1000 + -(L / 800) = -(L / 4000) by ring]
        exact Real.exp_le_one_iff.mpr (by linarith)
      have hprod : 24 * C_M * L ^ (2 * A0 + 4) * Real.exp (-(L / 800)) * L ^ A₁ ≤ 1 := by
        calc 24 * C_M * L ^ (2 * A0 + 4) * Real.exp (-(L / 800)) * L ^ A₁
            = (24 * C_M * L ^ (2 * A0 + 4) * L ^ A₁) * Real.exp (-(L / 800)) := by ring
          _ ≤ Real.exp (L / 1000) * Real.exp (-(L / 800)) :=
              mul_le_mul_of_nonneg_right hpow_le (Real.exp_nonneg _)
          _ ≤ 1 := hexp_half
      rw [Real.rpow_neg hLpos.le]
      have hdiv : 24 * C_M * L ^ (2 * A0 + 4) * Real.exp (-(L / 800)) ≤ (L ^ A₁)⁻¹ := by
        have h1 := mul_le_mul_of_nonneg_right hprod (inv_nonneg.mpr hLA1_pos.le)
        rwa [mul_assoc, mul_inv_cancel₀ hLA1_pos.ne', mul_one, one_mul] at h1
      linarith
    calc 2 * C_M * ((Q : ℝ) * (h : ℝ) * (2 + |τ|)) ^ (1 / 10000 : ℝ) * (T : ℝ) *
            ((2 * M : ℕ) : ℝ) ^ (3 / 4 + 1 / 10000 : ℝ) / (M : ℝ)
        = 2 * C_M * ((Q : ℝ) * (h : ℝ) * (2 + |τ|)) ^ (1 / 10000 : ℝ) * (T : ℝ) *
            (((2 * M : ℕ) : ℝ) ^ (3 / 4 + 1 / 10000 : ℝ) / (M : ℝ)) := by ring
      _ ≤ 2 * C_M * (3 * L ^ (2 * A0 + 4) * (H : ℝ) ^ (2 / 10000 : ℝ)) * (H : ℝ) ^ (1 / 1600 : ℝ) *
            (2 * (H : ℝ) ^ (-(1 / 400 : ℝ) + 1 / 1000000)) := by gcongr
      _ = 12 * C_M * L ^ (2 * A0 + 4) *
            ((H : ℝ) ^ (2 / 10000 : ℝ) * (H : ℝ) ^ (1 / 1600 : ℝ) * (H : ℝ) ^ (-(1 / 400 : ℝ) + 1 / 1000000)) := by ring
      _ ≤ 12 * C_M * L ^ (2 * A0 + 4) * Real.exp (-(L / 800)) :=
            mul_le_mul_of_nonneg_left hH_decay (by positivity)
      _ ≤ (1 / 2 : ℝ) * L ^ (-A₁) := hpre
  -- Term 2 ≤ (1/2) * L^{-A₁}
  have hterm2 :
      192 * Real.exp 6 * (Z : ℝ) ^ 6 * (T : ℝ) ^ (-(1 / Real.log (Z : ℝ))) ≤ (1 / 2 : ℝ) * L ^ (-A₁) := by
    have hZ_pos : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast (by omega : 0 < Z)
    have hlogZ_pos : 0 < Real.log (Z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Z))
    have hlogZ_le : Real.log (Z : ℝ) ≤ L ^ (1 / 2 - ε / 16) := by
      calc Real.log (Z : ℝ) ≤ Real.log (Real.exp (L ^ (1 / 2 - ε / 16))) :=
            Real.log_le_log hZ_pos hZ_le
        _ = L ^ (1 / 2 - ε / 16) := Real.log_exp _
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_ge1
    have hlogT_ge : L / 5000 ≤ Real.log (T : ℝ) := by
      have h1 : Real.log ((H : ℝ) ^ (1 / 1600 : ℝ) / 2) ≤ Real.log (T : ℝ) :=
        Real.log_le_log (by positivity) hT_ge_half
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hH_posR] at h1
      have hlogh : L / 2 ≤ Real.log (H : ℝ) := by
        calc L / 2 = Real.log (Real.exp (L / 2)) := (Real.log_exp _).symm
          _ ≤ Real.log (H : ℝ) := Real.log_le_log (Real.exp_pos _) hHhalf
      have hlog2 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
      linarith
    have hratio : (1 / 5000 : ℝ) * L ^ (1 / 2 + ε / 16) ≤ Real.log (T : ℝ) / Real.log (Z : ℝ) := by
      have hdiv_le : L / 5000 / L ^ (1 / 2 - ε / 16) ≤ Real.log (T : ℝ) / Real.log (Z : ℝ) := by
        calc L / 5000 / L ^ (1 / 2 - ε / 16)
            ≤ Real.log (T : ℝ) / L ^ (1 / 2 - ε / 16) := div_le_div_of_nonneg_right hlogT_ge (by positivity)
          _ ≤ Real.log (T : ℝ) / Real.log (Z : ℝ) := div_le_div_of_nonneg_left (by linarith) hlogZ_pos hlogZ_le
      have hpow_eq : L / 5000 / L ^ (1 / 2 - ε / 16) = (1 / 5000 : ℝ) * L ^ (1 / 2 + ε / 16) := by
        rw [show L / 5000 / L ^ (1 / 2 - ε / 16) = (1 / 5000 : ℝ) * (L ^ (1 : ℝ) / L ^ (1 / 2 - ε / 16)) by
          rw [Real.rpow_one]; ring]
        rw [← Real.rpow_sub hLpos, show 1 - (1 / 2 - ε / 16) = 1 / 2 + ε / 16 by ring]
      rwa [hpow_eq] at hdiv_le
    have h6logZ : 6 * Real.log (Z : ℝ) ≤ (1 / 20000 : ℝ) * L ^ (1 / 2 + ε / 16) := by
      have hmul := mul_le_mul_of_nonneg_left hL_eps8 (Real.rpow_nonneg hLpos.le (1 / 2 - ε / 16))
      rw [← Real.rpow_add hLpos, show (1 / 2 - ε / 16) + ε / 8 = 1 / 2 + ε / 16 by ring] at hmul
      linarith
    have hZT : (Z : ℝ) ^ 6 * (T : ℝ) ^ (-(1 / Real.log (Z : ℝ))) ≤
        Real.exp (-((1 / 8000 : ℝ) * L ^ (1 / 2 + ε / 16))) := by
      have hZ6 : (Z : ℝ) ^ 6 = Real.exp (6 * Real.log (Z : ℝ)) := by
        conv_lhs => rw [← Real.exp_log hZ_pos]
        rw [← Real.exp_nat_mul]; push_cast; rfl
      have hTp : (T : ℝ) ^ (-(1 / Real.log (Z : ℝ))) = Real.exp (-(Real.log (T : ℝ) / Real.log (Z : ℝ))) := by
        rw [Real.rpow_def_of_pos hT_pos]; congr 1; ring
      rw [hZ6, hTp, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hLA1_pos : 0 < L ^ A₁ := Real.rpow_pos_of_pos hLpos A₁
    have hprod : 384 * Real.exp 6 * ((Z : ℝ) ^ 6 * (T : ℝ) ^ (-(1 / Real.log (Z : ℝ)))) * L ^ A₁ ≤ 1 := by
      have h1 : 384 * Real.exp 6 * L ^ A₁ ≤ 1000 * Real.exp 6 * L ^ (A₁ + 1) := by
        have hle : L ^ A₁ ≤ L ^ (A₁ + 1) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        have : 0 < Real.exp 6 := Real.exp_pos 6
        nlinarith only [hle, hLA1_pos, this]
      calc 384 * Real.exp 6 * ((Z : ℝ) ^ 6 * (T : ℝ) ^ (-(1 / Real.log (Z : ℝ)))) * L ^ A₁
          = (384 * Real.exp 6 * L ^ A₁) * ((Z : ℝ) ^ 6 * (T : ℝ) ^ (-(1 / Real.log (Z : ℝ)))) := by ring
        _ ≤ Real.exp ((1 / 8000 : ℝ) * L ^ (1 / 2 + ε / 16)) * Real.exp (-((1 / 8000 : ℝ) * L ^ (1 / 2 + ε / 16))) :=
            mul_le_mul (h1.trans hL3) hZT (by positivity) (Real.exp_nonneg _)
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [Real.rpow_neg hLpos.le]
    have hdiv : 384 * Real.exp 6 * ((Z : ℝ) ^ 6 * (T : ℝ) ^ (-(1 / Real.log (Z : ℝ)))) ≤ (L ^ A₁)⁻¹ := by
      have h1 := mul_le_mul_of_nonneg_right hprod (inv_nonneg.mpr hLA1_pos.le)
      rwa [mul_assoc, mul_inv_cancel₀ hLA1_pos.ne', mul_one, one_mul] at h1
    linarith
  linarith [hbound, hterm1, hterm2]

theorem supp (hGRH : GoldbachQuasiRh.q7f (1/2:ℝ)) {ε A0 E D : ℝ}
    (hε : 0 < ε) (hε' : ε < 1) (hA : 1 ≤ A0) (hE : 1 ≤ E) (hD : 1 ≤ D) :
    ∀ᶠ H : ℕ in Filter.atTop, let L := Real.log (H:ℝ)
      ∀ (h Q M Z : ℕ) [NeZero Q], 1 ≤ h → h ≤ H → (Q:ℝ) ≤ L^A0 * H →
        Real.exp (L/100) ≤ (M:ℝ) → 8 ≤ Z → (Z:ℝ) ≤ Real.exp (L ^ (1/2 - ε/16)) →
        ∀ (χ : DirichletCharacter ℂ Q) (t : ℝ), |t| ≤ L^E →
          ‖GoldbachQuasiRh.q2w M h Z 0 Q χ t‖ ≤ L^(-D) := by
  let B := A0 + E
  have hB : 1 ≤ B := by unfold B; linarith
  obtain ⟨C_M, hCM, hqfp⟩ := GoldbachQuasiRh.qfp (Θ := 1/2) (eps := 1/10000)
    (by norm_num) (by norm_num) hGRH (by norm_num)
  obtain ⟨L₂, _, h₂⟩ := CU.Long.exp_rpow_beats_poly_maj (C := 64 * C_M)
    (α := 2 * B + D + 10) (c := (1/1000:ℝ)) (β := 1) (by norm_num) zero_lt_one
  obtain ⟨L₃, _, h₃⟩ := CU.Long.exp_rpow_beats_poly_maj (C := 1000 * Real.exp 6)
    (α := D + 1) (c := (1/8000:ℝ)) (β := 1/2 + ε/16) (by norm_num) (by linarith)
  have hl : Tendsto (fun H : ℕ => Real.log (H:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hp := (tendsto_rpow_atTop (show 0 < ε/8 by positivity)).comp hl
  filter_upwards [hl.eventually_ge_atTop 10000, hl.eventually_ge_atTop L₂,
    hl.eventually_ge_atTop L₃, hp.eventually_ge_atTop (10^6)] with H hL hL₂ hL₃ hpow
  intro L h Q M Z _ hh hH hQ hM hZ hZ' χ t ht
  let : NeZero h := ⟨Nat.one_le_iff_ne_zero.mp hh⟩
  have hL1 : 1 ≤ L := le_trans (by norm_num) hL
  have hHp : (0:ℝ) < H := Nat.cast_pos.mpr (hh.trans hH)
  have hM1 : 1 ≤ M := by
    have hm : (1:ℝ) ≤ M := (Real.one_le_exp (by linarith only [hL1])).trans hM
    exact_mod_cast hm
  have hMge : (H:ℝ)^(1/100:ℝ) ≤ M := by
    rw [Real.rpow_def_of_pos hHp, mul_one_div]
    exact hM
  have hQB : (Q:ℝ) ≤ L^B * H := hQ.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hL1 (by unfold B; linarith)) (Nat.cast_nonneg _))
  have htB : |t| ≤ L^(B+4) := ht.trans
    (Real.rpow_le_rpow_of_exponent_le hL1 (by unfold B; linarith))
  have hsmall := h₂ L hL₂
  rw [Real.rpow_one, one_div_mul_eq_div] at hsmall
  exact uniform_qfp hε hε' hB hD hCM hqfp hL (Nat.cast_le.mpr hH)
    (Real.exp_log hHp).le hMge hM1 hQB htB hZ hZ' hsmall (h₃ L hL₃) hpow χ

end CU.MA
end
