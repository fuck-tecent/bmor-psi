import Conjectures.Goldbach.MoebiusGoldbachComplement

/- Adapted from Goldbach-Proofs contributors, Apache-2.0,
   Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation, ChowlaMajor.
   We retain the character estimates and separate the lower bound on the shift
   from the condition on the original summation interval. -/

open Finset ArithmeticFunction MeasureTheory Complex
open scoped ArithmeticFunction.Moebius BigOperators Classical FourierTransform

noncomputable section
namespace CU.Long

private lemma changeLevel_mul_injective {Q Q_big : ℕ} [NeZero Q] [NeZero Q_big]
    (hQ_dvd : Q ∣ Q_big) (ψ_big : DirichletCharacter ℂ Q_big) :
    Function.Injective (fun χ : DirichletCharacter ℂ Q => χ.changeLevel hQ_dvd * ψ_big) := by
  intro χ₁ χ₂ heq
  have h1 : χ₁.changeLevel hQ_dvd = χ₂.changeLevel hQ_dvd := mul_right_cancel heq
  have h2 : (χ₁ * χ₂⁻¹).changeLevel hQ_dvd = 1 := by
    rw [map_mul, map_inv, h1, mul_inv_cancel]
  by_contra hne
  have hne1 : χ₁ * χ₂⁻¹ ≠ 1 := fun h => hne (mul_inv_eq_one.mp h)
  exact GoldbachQuasiRh.qgq hQ_dvd hne1 h2

lemma exp_rpow_beats_poly_maj {C α c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    ∃ L₀ : ℝ, 4 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → C * L ^ α ≤ Real.exp (c * L ^ β) := by
  let N : ℕ := ⌈max α 0 / β⌉₊ + 1
  have hN_ge : max α 0 + β ≤ β * (N : ℝ) := by
    have h1 := Nat.le_ceil (max α 0 / β)
    have h2 : max α 0 ≤ β * (⌈max α 0 / β⌉₊ : ℝ) := (div_le_iff₀' hβ).mp h1
    dsimp only [N]; push_cast; nlinarith
  have hexp_ge : ∀ L : ℝ, 1 ≤ L → (c * L ^ β) ^ N / (N.factorial : ℝ) ≤ Real.exp (c * L ^ β) := fun L hL => by
    have hu : 0 ≤ c * L ^ β := mul_nonneg hc.le (Real.rpow_nonneg (by linarith) _)
    exact (Finset.single_le_sum (f := fun m => (c * L ^ β) ^ m / (m.factorial : ℝ))
      (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_self N))).trans
      (Real.sum_le_exp_of_nonneg hu (N + 1))
  let K : ℝ := max 1 (max C 0 * (N.factorial : ℝ) / c ^ N)
  let L₀ : ℝ := max 4 (K ^ (1 / β))
  refine ⟨L₀, le_max_left _ _, fun L hL => ?_⟩
  have hL4 : 4 ≤ L := (le_max_left 4 _).trans hL
  have hL1 : 1 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hKL : K ≤ L ^ β := by
    have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    calc K = (K ^ (1 / β)) ^ β := by
          rw [← Real.rpow_mul hKpos.le, one_div_mul_cancel hβ.ne', Real.rpow_one]
      _ ≤ L ^ β := Real.rpow_le_rpow (by positivity) ((le_max_right 4 _).trans hL) hβ.le
  have hC_le : max C 0 * (N.factorial : ℝ) / c ^ N ≤ K := le_max_right _ _
  have h1 : max C 0 * L ^ α ≤ (c * L ^ β) ^ N / (N.factorial : ℝ) := by
    have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
    rw [le_div_iff₀ hfac_pos, mul_pow, ← Real.rpow_natCast (L ^ β), ← Real.rpow_mul hLpos.le]
    have hpow_le : L ^ α * L ^ β ≤ L ^ (β * (N : ℝ)) := by
      rw [← Real.rpow_add hLpos]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [le_max_left α 0])
    have h2 : max C 0 * (N.factorial : ℝ) ≤ c ^ N * L ^ β := by
      have hmul := (div_le_iff₀ (pow_pos hc N)).mp (hC_le.trans hKL)
      linarith
    calc max C 0 * L ^ α * (N.factorial : ℝ)
        = (max C 0 * (N.factorial : ℝ)) * L ^ α := by ring
      _ ≤ (c ^ N * L ^ β) * L ^ α := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hLpos.le _)
      _ = c ^ N * (L ^ α * L ^ β) := by ring
      _ ≤ c ^ N * L ^ (β * (N : ℝ)) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
  exact (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hLpos.le _)).trans
    (h1.trans (hexp_ge L hL1))

lemma qfp_sup_bound {ε A0 A₁ C_M : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hA0 : 1 ≤ A0) (_hA1 : 1 ≤ A₁) (hCM : 1 ≤ C_M)
    (hqfp : ∀ (Q H M Z T : ℕ) [NeZero Q] [NeZero H], 1 ≤ M → 8 ≤ Z → 1 ≤ T → T ≤ M →
      ∀ (χ : DirichletCharacter ℂ Q) (t0 : ℝ),
        ‖(M : ℂ)⁻¹ * ∑ m ∈ Ioc M (2 * M), χ (m : ZMod Q) * (if m.Coprime H then (1 : ℂ) else 0) *
          ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m * (m : ℂ) ^ ((t0 : ℂ) * I)‖ ≤
        2 * C_M * ((Q : ℝ) * (H : ℝ) * (2 + |t0|)) ^ (1 / 10000 : ℝ) * (T : ℝ) *
          ((2 * M : ℕ) : ℝ) ^ (GoldbachQuasiRh.q0a (1 / 2) + 1 / 10000) / (M : ℝ) +
        192 * Real.exp 6 * (Z : ℝ) ^ 6 * (T : ℝ) ^ (-(1 / Real.log (Z : ℝ))))
    {Q h M Z : ℕ} [NeZero Q] [NeZero h] {L τ : ℝ}
    (hL10000 : 10000 ≤ L) (hh_lo : Real.exp (L / 2) ≤ (h : ℝ))
    (hM_ge : (h : ℝ) ^ (1 / 50 : ℝ) ≤ (M : ℝ)) (hM1 : 1 ≤ M)
    (hQ_le : (Q : ℝ) ≤ L ^ A0 * (h : ℝ)) (hτ : |τ| ≤ L ^ (A0 + 4))
    (hZ_ge8 : 8 ≤ Z) (hZ_le : (Z : ℝ) ≤ Real.exp (L ^ (1 / 2 - ε / 16)))
    (hL2 : 64 * C_M * L ^ (2 * A0 + A₁ + 10) ≤ Real.exp (L / 1000))
    (hL3 : 1000 * Real.exp 6 * L ^ (A₁ + 1) ≤ Real.exp ((1 / 8000 : ℝ) * L ^ (1 / 2 + ε / 16)))
    (hL_eps8 : (10 ^ 6 : ℝ) ≤ L ^ (ε / 8))
    (χ : DirichletCharacter ℂ Q) :
    ‖GoldbachQuasiRh.q2w M h Z 0 Q χ τ‖ ≤ L ^ (-A₁) := by
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hh_posR : (0 : ℝ) < (h : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hh_lo
  have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := (Real.one_le_exp (by linarith)).trans hh_lo
  have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  let T : ℕ := ⌊(h : ℝ) ^ (1 / 1600 : ℝ)⌋₊
  have hh1600_ge2 : (2 : ℝ) ≤ (h : ℝ) ^ (1 / 1600 : ℝ) := by
    have h1 : Real.exp (L / 3200) ≤ (h : ℝ) ^ (1 / 1600 : ℝ) := by
      have : Real.exp (L / 3200) = (Real.exp (L / 2)) ^ (1 / 1600 : ℝ) := by
        rw [← Real.exp_mul]; congr 1; ring
      rw [this]; exact Real.rpow_le_rpow (Real.exp_nonneg _) hh_lo (by norm_num)
    have h2 : (2 : ℝ) ≤ Real.exp (L / 3200) := by
      have := Real.add_one_le_exp (L / 3200); linarith
    exact h2.trans h1
  have hT_ge1 : 1 ≤ T := Nat.le_floor (by linarith)
  have hT_le_M : T ≤ M := by
    have h1 : (T : ℝ) ≤ (h : ℝ) ^ (1 / 1600 : ℝ) := Nat.floor_le (by positivity)
    have h2 : (h : ℝ) ^ (1 / 1600 : ℝ) ≤ (h : ℝ) ^ (1 / 50 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hh_ge1 (by norm_num)
    exact_mod_cast h1.trans (h2.trans hM_ge)
  have hT_le_r : (T : ℝ) ≤ (h : ℝ) ^ (1 / 1600 : ℝ) := Nat.floor_le (by positivity)
  have hT_ge_half : (h : ℝ) ^ (1 / 1600 : ℝ) / 2 ≤ (T : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((h : ℝ) ^ (1 / 1600 : ℝ))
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
        3 * L ^ (2 * A0 + 4) * (h : ℝ) ^ (2 / 10000 : ℝ) := by
      have hinner : (Q : ℝ) * (h : ℝ) * (2 + |τ|) ≤ (3 * L ^ (2 * A0 + 4)) * (h : ℝ) ^ (2 : ℝ) := by
        have h1 : (Q : ℝ) * (h : ℝ) ≤ L ^ A0 * (h : ℝ) ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
          calc (Q : ℝ) * (h : ℝ) ≤ (L ^ A0 * (h : ℝ)) * (h : ℝ) := mul_le_mul_of_nonneg_right hQ_le hh_posR.le
            _ = L ^ A0 * ((h : ℝ) * (h : ℝ)) := by ring
        calc (Q : ℝ) * (h : ℝ) * (2 + |τ|)
            ≤ (L ^ A0 * (h : ℝ) ^ (2 : ℝ)) * (3 * L ^ (A0 + 4)) :=
              mul_le_mul h1 h2τ (by positivity) (by positivity)
          _ = 3 * (L ^ A0 * L ^ (A0 + 4)) * (h : ℝ) ^ (2 : ℝ) := by ring
          _ = (3 * L ^ (2 * A0 + 4)) * (h : ℝ) ^ (2 : ℝ) := by
              rw [← Real.rpow_add hLpos]; congr 2; ring
      have hge1 : 1 ≤ 3 * L ^ (2 * A0 + 4) := by
        have := Real.one_le_rpow hL1 (show (0 : ℝ) ≤ 2 * A0 + 4 by linarith); linarith
      calc ((Q : ℝ) * (h : ℝ) * (2 + |τ|)) ^ (1 / 10000 : ℝ)
          ≤ ((3 * L ^ (2 * A0 + 4)) * (h : ℝ) ^ (2 : ℝ)) ^ (1 / 10000 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hinner (by norm_num)
        _ = (3 * L ^ (2 * A0 + 4)) ^ (1 / 10000 : ℝ) * ((h : ℝ) ^ (2 : ℝ)) ^ (1 / 10000 : ℝ) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ ≤ (3 * L ^ (2 * A0 + 4)) ^ (1 : ℝ) * (h : ℝ) ^ (2 / 10000 : ℝ) := by
            rw [← Real.rpow_mul hh_posR.le, show (2 : ℝ) * (1 / 10000 : ℝ) = 2 / 10000 by norm_num]
            exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)) (by positivity)
        _ = 3 * L ^ (2 * A0 + 4) * (h : ℝ) ^ (2 / 10000 : ℝ) := by rw [Real.rpow_one]
    have hM_fac : ((2 * M : ℕ) : ℝ) ^ (3 / 4 + 1 / 10000 : ℝ) / (M : ℝ) ≤
        2 * (h : ℝ) ^ (-(1 / 200 : ℝ) + 1 / 500000) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) hM_posR.le]
      have h2p : (2 : ℝ) ^ (3 / 4 + 1 / 10000 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (3 / 4 + 1 / 10000 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      have hM_div : (M : ℝ) ^ (3 / 4 + 1 / 10000 : ℝ) / (M : ℝ) = (M : ℝ) ^ (-(1 / 4 : ℝ) + 1 / 10000) := by
        conv_lhs => rhs; rw [← Real.rpow_one (M : ℝ)]
        rw [← Real.rpow_sub hM_posR]; congr 1; ring
      have hM_neg : (M : ℝ) ^ (-(1 / 4 : ℝ) + 1 / 10000) ≤ (h : ℝ) ^ (-(1 / 200 : ℝ) + 1 / 500000) := by
        calc (M : ℝ) ^ (-(1 / 4 : ℝ) + 1 / 10000)
            ≤ ((h : ℝ) ^ (1 / 50 : ℝ)) ^ (-(1 / 4 : ℝ) + 1 / 10000) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hM_ge (by norm_num)
          _ = (h : ℝ) ^ (-(1 / 200 : ℝ) + 1 / 500000) := by
              rw [← Real.rpow_mul hh_posR.le]; congr 1; norm_num
      calc (2 : ℝ) ^ (3 / 4 + 1 / 10000 : ℝ) * (M : ℝ) ^ (3 / 4 + 1 / 10000 : ℝ) / (M : ℝ)
          = (2 : ℝ) ^ (3 / 4 + 1 / 10000 : ℝ) * ((M : ℝ) ^ (3 / 4 + 1 / 10000 : ℝ) / (M : ℝ)) := by ring
        _ ≤ 2 * (h : ℝ) ^ (-(1 / 200 : ℝ) + 1 / 500000) := by
            rw [hM_div]; exact mul_le_mul h2p hM_neg (by positivity) (by norm_num)
    have hh_decay : (h : ℝ) ^ (2 / 10000 : ℝ) * (h : ℝ) ^ (1 / 1600 : ℝ) *
        (h : ℝ) ^ (-(1 / 200 : ℝ) + 1 / 500000) ≤ Real.exp (-(L / 500)) := by
      rw [← Real.rpow_add hh_posR, ← Real.rpow_add hh_posR]
      have h1 : (h : ℝ) ^ (2 / 10000 + 1 / 1600 + (-(1 / 200 : ℝ) + 1 / 500000)) ≤
          (h : ℝ) ^ (-(1 / 250 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hh_ge1 (by norm_num)
      have h2 : (h : ℝ) ^ (-(1 / 250 : ℝ)) ≤ (Real.exp (L / 2)) ^ (-(1 / 250 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hh_lo (by norm_num)
      rw [← Real.exp_mul] at h2
      have h3 : (L / 2) * (-(1 / 250 : ℝ)) = -(L / 500) := by ring
      rw [h3] at h2
      exact h1.trans h2
    have hpre : 12 * C_M * L ^ (2 * A0 + 4) * Real.exp (-(L / 500)) ≤ (1 / 2 : ℝ) * L ^ (-A₁) := by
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
      have hexp_half : Real.exp (L / 1000) * Real.exp (-(L / 500)) ≤ 1 := by
        rw [← Real.exp_add, show L / 1000 + -(L / 500) = -(L / 1000) by ring]
        exact Real.exp_le_one_iff.mpr (by linarith)
      have hprod : 24 * C_M * L ^ (2 * A0 + 4) * Real.exp (-(L / 500)) * L ^ A₁ ≤ 1 := by
        calc 24 * C_M * L ^ (2 * A0 + 4) * Real.exp (-(L / 500)) * L ^ A₁
            = (24 * C_M * L ^ (2 * A0 + 4) * L ^ A₁) * Real.exp (-(L / 500)) := by ring
          _ ≤ Real.exp (L / 1000) * Real.exp (-(L / 500)) :=
              mul_le_mul_of_nonneg_right hpow_le (Real.exp_nonneg _)
          _ ≤ 1 := hexp_half
      rw [Real.rpow_neg hLpos.le]
      have hdiv : 24 * C_M * L ^ (2 * A0 + 4) * Real.exp (-(L / 500)) ≤ (L ^ A₁)⁻¹ := by
        have h1 := mul_le_mul_of_nonneg_right hprod (inv_nonneg.mpr hLA1_pos.le)
        rwa [mul_assoc, mul_inv_cancel₀ hLA1_pos.ne', mul_one, one_mul] at h1
      linarith
    calc 2 * C_M * ((Q : ℝ) * (h : ℝ) * (2 + |τ|)) ^ (1 / 10000 : ℝ) * (T : ℝ) *
            ((2 * M : ℕ) : ℝ) ^ (3 / 4 + 1 / 10000 : ℝ) / (M : ℝ)
        = 2 * C_M * ((Q : ℝ) * (h : ℝ) * (2 + |τ|)) ^ (1 / 10000 : ℝ) * (T : ℝ) *
            (((2 * M : ℕ) : ℝ) ^ (3 / 4 + 1 / 10000 : ℝ) / (M : ℝ)) := by ring
      _ ≤ 2 * C_M * (3 * L ^ (2 * A0 + 4) * (h : ℝ) ^ (2 / 10000 : ℝ)) * (h : ℝ) ^ (1 / 1600 : ℝ) *
            (2 * (h : ℝ) ^ (-(1 / 200 : ℝ) + 1 / 500000)) := by gcongr
      _ = 12 * C_M * L ^ (2 * A0 + 4) *
            ((h : ℝ) ^ (2 / 10000 : ℝ) * (h : ℝ) ^ (1 / 1600 : ℝ) * (h : ℝ) ^ (-(1 / 200 : ℝ) + 1 / 500000)) := by ring
      _ ≤ 12 * C_M * L ^ (2 * A0 + 4) * Real.exp (-(L / 500)) :=
            mul_le_mul_of_nonneg_left hh_decay (by positivity)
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
      have h1 : Real.log ((h : ℝ) ^ (1 / 1600 : ℝ) / 2) ≤ Real.log (T : ℝ) :=
        Real.log_le_log (by positivity) hT_ge_half
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hh_posR] at h1
      have hlogh : L / 2 ≤ Real.log (h : ℝ) := by
        calc L / 2 = Real.log (Real.exp (L / 2)) := (Real.log_exp _).symm
          _ ≤ Real.log (h : ℝ) := Real.log_le_log (Real.exp_pos _) hh_lo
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
        rw [← Real.rpow_sub hLpos]; congr 2; ring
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

lemma qmx_qhj_bound {ε A0 A₁ C_beta C_HM : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hA0 : 1 ≤ A0) (hA1 : 1 ≤ A₁) (_hCb : 0 ≤ C_beta) (hCHM : 1 ≤ C_HM)
    (hqhj : ∀ (Q N : ℕ) [NeZero Q], 1 ≤ N →
      ∀ (Xset : Finset (DirichletCharacter ℂ Q)) (β : ℕ → ℂ) (B : ℝ),
        0 ≤ B → (∀ n ∈ Ioc N (2 * N), ‖β n‖ ≤ B) → ∀ t : ℝ,
        ∑ χ ∈ Xset, ‖(N : ℂ)⁻¹ * ∑ n ∈ Ioc N (2 * N), β n * χ (n : ZMod Q) * (n : ℂ) ^ ((t : ℂ) * I)‖ ^ 2 ≤
          B ^ 2 * (1 + 2 * C_HM * (Xset.card : ℝ) * (Q : ℝ) ^ (1 / 10000 : ℝ) *
            ((2 * N : ℕ) : ℝ) ^ (GoldbachQuasiRh.q0a (1 / 2) + 1 / 10000) / (N : ℝ)))
    {q h Q N' P0 : ℕ} [NeZero q] [NeZero h] [NeZero Q] [NeZero (q * h)]
    (hQ_dvd : Q ∣ q * h) (hq_dvd : q ∣ q * h) (hN'1 : 1 ≤ N')
    {S_P : Finset ℕ} (hS : ∀ p ∈ S_P, p.Prime ∧ P0 ≤ p ∧ p < 2 * P0 ∧ p.Coprime (q * h))
    {L : ℝ} (hL10000 : 10000 ≤ L) (hh_lo : Real.exp (L / 2) ≤ (h : ℝ)) (hh_hi : (h : ℝ) ≤ Real.exp L)
    (hq_le : (q : ℝ) ≤ L ^ A0) (hq_le_h : (q : ℝ) ≤ (h : ℝ))
    (hN'_ge : (h : ℝ) ^ (1 / 100 : ℝ) ≤ (N' : ℝ))
    (hP0_ge2 : 2 ≤ P0) (hP0_lo : Real.exp (L ^ (ε / 8)) / 2 < (P0 : ℝ))
    (hP0_hi : (P0 : ℝ) ≤ Real.exp (L ^ (1 / 2 - ε / 8)))
    (hL4 : 16 * C_HM * L ^ (A0 + 2) ≤ Real.exp (L / 4000))
    (hL_eps16 : 10 ^ 6 * (2 * A₁ + 10) * (16 / ε) ≤ L ^ (ε / 16))
    (ψ : DirichletCharacter ℂ q) {β' : ℕ → ℂ} (hβ_bd : ∀ n ∈ Ioc N' (2 * N'), ‖β' n‖ ≤ L ^ C_beta)
    (τ ξ' : ℝ) :
    let Xbad := (univ : Finset (DirichletCharacter ℂ Q)).filter fun χ =>
      L ^ (-A₁) < ‖GoldbachQuasiRh.q2l S_P (fun _ => 1) (q * h) (χ.changeLevel hQ_dvd * ψ.changeLevel hq_dvd) (τ + ξ')‖
    ∑ χ ∈ Xbad, ‖GoldbachQuasiRh.q30 N' β' Q χ τ‖ ^ 2 ≤ (L ^ C_beta) ^ 2 * (1 + 1) := by
  intro Xbad
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hh_posR : (0 : ℝ) < (h : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hh_lo
  have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := (Real.one_le_exp (by linarith)).trans hh_lo
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqh_pos : (0 : ℝ) < ((q * h : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (q * h)))
  have hQ_le_qh : (Q : ℝ) ≤ ((q * h : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne (q * h))) hQ_dvd
  -- Step 1: Bound Xbad.card via changeLevel_mul_injective + GoldbachQuasiRh.qmx
  let ℓ : ℕ := ⌊Real.log ((q * h : ℕ) : ℝ) / Real.log ((2 * P0 : ℕ) : ℝ)⌋₊
  have h2P0_gt : Real.exp (L ^ (ε / 8)) < ((2 * P0 : ℕ) : ℝ) := by push_cast; linarith
  have h2P0_le : ((2 * P0 : ℕ) : ℝ) ≤ 2 * Real.exp (L ^ (1 / 2 - ε / 8)) := by push_cast; linarith
  have hlog2P0_ge : L ^ (ε / 8) ≤ Real.log ((2 * P0 : ℕ) : ℝ) := by
    calc L ^ (ε / 8) = Real.log (Real.exp (L ^ (ε / 8))) := (Real.log_exp _).symm
      _ ≤ Real.log ((2 * P0 : ℕ) : ℝ) := Real.log_le_log (Real.exp_pos _) h2P0_gt.le
  have hlog2P0_pos : 0 < Real.log ((2 * P0 : ℕ) : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hLpos _) hlog2P0_ge
  have hlog2P0_le : Real.log ((2 * P0 : ℕ) : ℝ) ≤ 2 * L ^ (1 / 2 - ε / 8) := by
    have h1 : Real.log ((2 * P0 : ℕ) : ℝ) ≤ Real.log 2 + L ^ (1 / 2 - ε / 8) := by
      calc Real.log ((2 * P0 : ℕ) : ℝ) ≤ Real.log (2 * Real.exp (L ^ (1 / 2 - ε / 8))) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * P0)) h2P0_le
        _ = Real.log 2 + L ^ (1 / 2 - ε / 8) := by rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp]
    have h2 : (1 : ℝ) ≤ L ^ (1 / 2 - ε / 8) := Real.one_le_rpow hL1 (by linarith)
    have h3 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
    linarith
  have hlog_qh_ge : L / 2 ≤ Real.log ((q * h : ℕ) : ℝ) := by
    have hle : Real.exp (L / 2) ≤ ((q * h : ℕ) : ℝ) := by
      have : (h : ℝ) ≤ ((q * h : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left h hq1
      exact hh_lo.trans this
    calc L / 2 = Real.log (Real.exp (L / 2)) := (Real.log_exp _).symm
      _ ≤ Real.log ((q * h : ℕ) : ℝ) := Real.log_le_log (Real.exp_pos _) hle
  have hlog_qh_le : Real.log ((q * h : ℕ) : ℝ) ≤ 2 * L := by
    have hle : ((q * h : ℕ) : ℝ) ≤ Real.exp (2 * L) := by
      have h1 : ((q * h : ℕ) : ℝ) ≤ (h : ℝ) * (h : ℝ) := by
        rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right hq_le_h hh_posR.le
      have h2 : (h : ℝ) * (h : ℝ) ≤ Real.exp L * Real.exp L := mul_le_mul hh_hi hh_hi hh_posR.le (Real.exp_nonneg _)
      rw [← Real.exp_add, show L + L = 2 * L by ring] at h2
      exact h1.trans h2
    calc Real.log ((q * h : ℕ) : ℝ) ≤ Real.log (Real.exp (2 * L)) := Real.log_le_log hqh_pos hle
      _ = 2 * L := Real.log_exp _
  have hℓ_ge1 : 1 ≤ ℓ := by
    dsimp only [ℓ]
    apply Nat.le_floor
    rw [Nat.cast_one, one_le_div hlog2P0_pos]
    have hsqrt : L ^ (1 / 2 - ε / 8) ≤ L ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have hsq : (4 : ℝ) ≤ L ^ (1 / 2 : ℝ) := by
      have h16 : (4 : ℝ) ^ (2 : ℕ) ≤ L := by linarith
      have h := Real.rpow_le_rpow (by positivity) h16 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h; norm_num at h; exact h
    have hmul := mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hLpos.le (1 / 2 : ℝ))
    rw [← Real.rpow_add hLpos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one] at hmul
    linarith
  have hℓ_le : (ℓ : ℝ) ≤ 2 * L ^ (1 - ε / 8) := by
    have h1 : (ℓ : ℝ) ≤ Real.log ((q * h : ℕ) : ℝ) / Real.log ((2 * P0 : ℕ) : ℝ) :=
      Nat.floor_le (div_nonneg (by linarith) hlog2P0_pos.le)
    have h2 : Real.log ((q * h : ℕ) : ℝ) / Real.log ((2 * P0 : ℕ) : ℝ) ≤ (2 * L) / L ^ (ε / 8) :=
      div_le_div₀ (by linarith) hlog_qh_le (Real.rpow_pos_of_pos hLpos _) hlog2P0_ge
    have h3 : (2 * L) / L ^ (ε / 8) = 2 * L ^ (1 - ε / 8) := by
      rw [show (2 * L) / L ^ (ε / 8) = 2 * (L ^ (1 : ℝ) / L ^ (ε / 8)) by rw [Real.rpow_one]; ring]
      rw [← Real.rpow_sub hLpos]
    exact h1.trans (h2.trans_eq h3)
  have h2P0_pow_le : (2 * P0) ^ ℓ ≤ q * h := by
    have hlog : (ℓ : ℝ) * Real.log ((2 * P0 : ℕ) : ℝ) ≤ Real.log ((q * h : ℕ) : ℝ) :=
      (le_div_iff₀ hlog2P0_pos).mp (Nat.floor_le (div_nonneg (by linarith) hlog2P0_pos.le))
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log hqh_pos, Real.exp_nat_mul, Real.exp_log (by exact_mod_cast (by omega : 0 < 2 * P0))] at hexp
    exact_mod_cast hexp
  have h2P0_succ_ge : ((q * h : ℕ) : ℝ) ≤ ((2 * P0 : ℕ) : ℝ) ^ (ℓ + 1) := by
    have hfl := Nat.lt_floor_add_one (Real.log ((q * h : ℕ) : ℝ) / Real.log ((2 * P0 : ℕ) : ℝ))
    have hlog : Real.log ((q * h : ℕ) : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) * Real.log ((2 * P0 : ℕ) : ℝ) := by
      have hfl' : Real.log ((q * h : ℕ) : ℝ) / Real.log ((2 * P0 : ℕ) : ℝ) < (ℓ : ℝ) + 1 := hfl
      rw [Nat.cast_add, Nat.cast_one]
      exact ((div_lt_iff₀ hlog2P0_pos).mp hfl').le
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log hqh_pos, Real.exp_nat_mul, Real.exp_log (by exact_mod_cast (by omega : 0 < 2 * P0))] at hexp
    exact hexp
  have hXbad_card : (Xbad.card : ℝ) ≤ (h : ℝ) ^ (1 / 1000 : ℝ) := by
    let Xbig := (univ : Finset (DirichletCharacter ℂ (q * h))).filter fun χ' =>
      L ^ (-A₁) < ‖GoldbachQuasiRh.q2l S_P (fun _ => 1) (q * h) χ' (τ + ξ')‖
    have hcard_le_big : Xbad.card ≤ Xbig.card := by
      refine Finset.card_le_card_of_injOn (fun χ => χ.changeLevel hQ_dvd * ψ.changeLevel hq_dvd)
        (fun χ hχ => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hχ).2⟩)
        (fun χ₁ _ χ₂ _ heq => changeLevel_mul_injective hQ_dvd (ψ.changeLevel hq_dvd) heq)
    have hqmx := GoldbachQuasiRh.qmx (S_P := S_P) (v := fun _ => 1) (P := P0) (Q := q * h) (ℓ := ℓ)
      hP0_ge2 hℓ_ge1 h2P0_pow_le hS (fun _ _ => by norm_num) (τ + ξ') (Real.rpow_pos_of_pos hLpos (-A₁))
    have hXbig_le : (Xbig.card : ℝ) ≤ ((2 * P0 : ℕ) : ℝ) * (2 * (ℓ : ℝ) / (L ^ (-A₁)) ^ 2) ^ ℓ := by
      have htot : ((q * h).totient : ℝ) ≤ ((q * h : ℕ) : ℝ) := by exact_mod_cast Nat.totient_le (q * h)
      have hfac_le : (ℓ.factorial : ℝ) ≤ (ℓ : ℝ) ^ ℓ := by exact_mod_cast Nat.factorial_le_pow ℓ
      have hP0_pow : ((q * h : ℕ) : ℝ) / (((2 * P0 : ℕ) : ℝ) * (2 : ℝ) ^ ℓ) ≤ (P0 : ℝ) ^ ℓ := by
        rw [div_le_iff₀ (by positivity)]
        calc ((q * h : ℕ) : ℝ) ≤ ((2 * P0 : ℕ) : ℝ) ^ (ℓ + 1) := h2P0_succ_ge
          _ = ((2 * P0 : ℕ) : ℝ) * ((2 * (P0 : ℝ)) ^ ℓ) := by rw [pow_succ']; push_cast; ring
          _ = (P0 : ℝ) ^ ℓ * (((2 * P0 : ℕ) : ℝ) * (2 : ℝ) ^ ℓ) := by rw [mul_pow]; ring
      have hden_pos : 0 < (L ^ (-A₁)) ^ (2 * ℓ) * (P0 : ℝ) ^ ℓ := by positivity
      have hden_pos2 : 0 < (L ^ (-A₁)) ^ (2 * ℓ) * (((q * h : ℕ) : ℝ) / (((2 * P0 : ℕ) : ℝ) * (2 : ℝ) ^ ℓ)) := by
        positivity
      calc (Xbig.card : ℝ)
          ≤ ((q * h).totient : ℝ) * (ℓ.factorial : ℝ) / ((L ^ (-A₁)) ^ (2 * ℓ) * (P0 : ℝ) ^ ℓ) := hqmx
        _ ≤ ((q * h : ℕ) : ℝ) * (ℓ : ℝ) ^ ℓ /
              ((L ^ (-A₁)) ^ (2 * ℓ) * (((q * h : ℕ) : ℝ) / (((2 * P0 : ℕ) : ℝ) * (2 : ℝ) ^ ℓ))) :=
            div_le_div₀ (by positivity) (mul_le_mul htot hfac_le (by positivity) (by positivity))
              hden_pos2 (mul_le_mul_of_nonneg_left hP0_pow (by positivity))
        _ = ((2 * P0 : ℕ) : ℝ) * (2 * (ℓ : ℝ) / (L ^ (-A₁)) ^ 2) ^ ℓ := by
            rw [div_pow, mul_pow, pow_mul]
            field_simp [hqh_pos.ne', (show (L ^ (-A₁)) ^ 2 ≠ 0 by positivity)]
    have hexp_bound : ((2 * P0 : ℕ) : ℝ) * (2 * (ℓ : ℝ) / (L ^ (-A₁)) ^ 2) ^ ℓ ≤ Real.exp (L / 2000) := by
      have hlogL_le : Real.log L ≤ (16 / ε) * L ^ (ε / 16) := by
        have h1 : Real.log (L ^ (ε / 16)) ≤ L ^ (ε / 16) := by
          linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hLpos (ε / 16))]
        rw [Real.log_rpow hLpos] at h1
        have h2 : 0 < ε / 16 := by linarith
        have := (le_div_iff₀' h2).mpr h1
        rwa [div_eq_mul_inv, show (ε / 16)⁻¹ = 16 / ε by field_simp [hε0.ne'], mul_comm] at this
      have hbase_le : 2 * (ℓ : ℝ) / (L ^ (-A₁)) ^ 2 ≤ Real.exp ((2 * A₁ + 4) * Real.log L) := by
        have hinv : ((L ^ (-A₁)) ^ 2)⁻¹ = L ^ (2 * A₁) := by
          rw [← Real.rpow_natCast (L ^ (-A₁)), ← Real.rpow_mul hLpos.le, ← Real.rpow_neg hLpos.le]
          congr 1; push_cast; ring
        have h4L : 2 * (ℓ : ℝ) ≤ L ^ (4 : ℝ) := by
          have h1 : (ℓ : ℝ) ≤ 2 * L := hℓ_le.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith) |>.trans_eq (Real.rpow_one L)) (by norm_num))
          have hL4_eq : L ^ (4 : ℝ) = L * L * L * L := by
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
          have hL2 : 4 * L ≤ L * L := by nlinarith only [hL10000]
          have hL3 : L * L ≤ L * L * L := le_mul_of_one_le_right (by positivity) hL1
          have hL4 : L * L * L ≤ L * L * L * L := le_mul_of_one_le_right (by positivity) hL1
          rw [hL4_eq]; linarith
        calc 2 * (ℓ : ℝ) / (L ^ (-A₁)) ^ 2
            = (2 * (ℓ : ℝ)) * L ^ (2 * A₁) := by rw [div_eq_mul_inv, hinv]
          _ ≤ L ^ (4 : ℝ) * L ^ (2 * A₁) := mul_le_mul_of_nonneg_right h4L (by positivity)
          _ = L ^ (2 * A₁ + 4) := by rw [← Real.rpow_add hLpos]; congr 1; ring
          _ = Real.exp ((2 * A₁ + 4) * Real.log L) := by rw [Real.rpow_def_of_pos hLpos, mul_comm]
      have hpow_le : (2 * (ℓ : ℝ) / (L ^ (-A₁)) ^ 2) ^ ℓ ≤ Real.exp ((ℓ : ℝ) * ((2 * A₁ + 4) * Real.log L)) := by
        calc (2 * (ℓ : ℝ) / (L ^ (-A₁)) ^ 2) ^ ℓ
            ≤ (Real.exp ((2 * A₁ + 4) * Real.log L)) ^ ℓ := pow_le_pow_left₀ (by positivity) hbase_le ℓ
          _ = Real.exp ((ℓ : ℝ) * ((2 * A₁ + 4) * Real.log L)) := (Real.exp_nat_mul _ ℓ).symm
      have h2P0_exp : ((2 * P0 : ℕ) : ℝ) ≤ Real.exp (2 * L ^ (1 / 2 - ε / 8)) := by
        have := Real.exp_le_exp.mpr hlog2P0_le
        rwa [Real.exp_log (by exact_mod_cast (by omega : 0 < 2 * P0))] at this
      have hexp_sum : 2 * L ^ (1 / 2 - ε / 8) + (ℓ : ℝ) * ((2 * A₁ + 4) * Real.log L) ≤ L / 2000 := by
        have hpart1 : 2 * L ^ (1 / 2 - ε / 8) ≤ L / 4000 := by
          have h1 : L ^ (1 / 2 - ε / 8) ≤ L ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
          have h2 : (8000 : ℝ) ≤ L ^ (1 / 2 : ℝ) := by
            have h16 : (8000 : ℝ) ≤ (10 ^ 6 : ℝ) := by norm_num
            have h3 : (10 ^ 6 : ℝ) ≤ L ^ (1 / 2 : ℝ) :=
              hL_eps16.trans' (by nlinarith only [hA1, hε0, hε1, show (16 : ℝ) ≤ 16 / ε by rw [le_div_iff₀ hε0]; linarith])
                |>.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
            linarith
          have hmul := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hLpos.le (1 / 2 : ℝ))
          rw [← Real.rpow_add hLpos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one] at hmul
          linarith
        have hpart2 : (ℓ : ℝ) * ((2 * A₁ + 4) * Real.log L) ≤ L / 4000 := by
          have hprod : (ℓ : ℝ) * ((2 * A₁ + 4) * Real.log L) ≤
              (2 * (2 * A₁ + 4) * (16 / ε)) * L ^ (1 - ε / 16) := by
            have ha : (2 * A₁ + 4) * Real.log L ≤ ((2 * A₁ + 4) * (16 / ε)) * L ^ (ε / 16) := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlogL_le (by linarith)
            calc (ℓ : ℝ) * ((2 * A₁ + 4) * Real.log L)
                ≤ (2 * L ^ (1 - ε / 8)) * (((2 * A₁ + 4) * (16 / ε)) * L ^ (ε / 16)) :=
                  mul_le_mul hℓ_le ha (mul_nonneg (by linarith) (Real.log_nonneg hL1)) (by positivity)
              _ = (2 * (2 * A₁ + 4) * (16 / ε)) * (L ^ (1 - ε / 8) * L ^ (ε / 16)) := by ring
              _ = (2 * (2 * A₁ + 4) * (16 / ε)) * L ^ (1 - ε / 16) := by
                  rw [← Real.rpow_add hLpos]; congr 2; ring
          have hcoef : 2 * (2 * A₁ + 4) * (16 / ε) ≤ (1 / 4000 : ℝ) * L ^ (ε / 16) := by
            have hpos16 : 0 < 16 / ε := by positivity
            nlinarith only [hL_eps16, hA1, hpos16]
          calc (ℓ : ℝ) * ((2 * A₁ + 4) * Real.log L)
              ≤ (2 * (2 * A₁ + 4) * (16 / ε)) * L ^ (1 - ε / 16) := hprod
            _ ≤ ((1 / 4000 : ℝ) * L ^ (ε / 16)) * L ^ (1 - ε / 16) :=
                mul_le_mul_of_nonneg_right hcoef (by positivity)
            _ = (1 / 4000 : ℝ) * (L ^ (ε / 16) * L ^ (1 - ε / 16)) := by ring
            _ = L / 4000 := by
                rw [← Real.rpow_add hLpos, show ε / 16 + (1 - ε / 16) = 1 by ring, Real.rpow_one]; ring
        linarith
      calc ((2 * P0 : ℕ) : ℝ) * (2 * (ℓ : ℝ) / (L ^ (-A₁)) ^ 2) ^ ℓ
          ≤ Real.exp (2 * L ^ (1 / 2 - ε / 8)) * Real.exp ((ℓ : ℝ) * ((2 * A₁ + 4) * Real.log L)) :=
            mul_le_mul h2P0_exp hpow_le (by positivity) (Real.exp_nonneg _)
        _ = Real.exp (2 * L ^ (1 / 2 - ε / 8) + (ℓ : ℝ) * ((2 * A₁ + 4) * Real.log L)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (L / 2000) := Real.exp_le_exp.mpr hexp_sum
    have hexp_h1000 : Real.exp (L / 2000) ≤ (h : ℝ) ^ (1 / 1000 : ℝ) := by
      have : Real.exp (L / 2000) = (Real.exp (L / 2)) ^ (1 / 1000 : ℝ) := by rw [← Real.exp_mul]; congr 1; ring
      rw [this]; exact Real.rpow_le_rpow (Real.exp_nonneg _) hh_lo (by norm_num)
    exact (Nat.cast_le.mpr hcard_le_big).trans (hXbig_le.trans (hexp_bound.trans hexp_h1000))
  -- Step 2: Apply hqhj and show 2 * C_HM * Xbad.card * Q^{1/10000} * (2*N')^{3/4+1/10000} / N' ≤ 1
  have hhm := hqhj Q N' hN'1 Xbad β' (L ^ C_beta) (by positivity) hβ_bd τ
  refine hhm.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (sq_nonneg _))
  have hq0a : GoldbachQuasiRh.q0a (1 / 2) + 1 / 10000 = 3 / 4 + 1 / 10000 := by
    unfold GoldbachQuasiRh.q0a; norm_num
  rw [hq0a]
  have hN'_posR : (0 : ℝ) < (N' : ℝ) := Nat.cast_pos.mpr hN'1
  have hQ_pow : (Q : ℝ) ^ (1 / 10000 : ℝ) ≤ L ^ A0 * (h : ℝ) ^ (1 / 10000 : ℝ) := by
    have hQ_le2 : (Q : ℝ) ≤ L ^ A0 * (h : ℝ) := by
      refine hQ_le_qh.trans ?_; rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right hq_le hh_posR.le
    calc (Q : ℝ) ^ (1 / 10000 : ℝ)
        ≤ (L ^ A0 * (h : ℝ)) ^ (1 / 10000 : ℝ) := Real.rpow_le_rpow (by positivity) hQ_le2 (by norm_num)
      _ = (L ^ A0) ^ (1 / 10000 : ℝ) * (h : ℝ) ^ (1 / 10000 : ℝ) := Real.mul_rpow (by positivity) hh_posR.le
      _ ≤ (L ^ A0) ^ (1 : ℝ) * (h : ℝ) ^ (1 / 10000 : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (Real.one_le_rpow hL1 (by linarith)) (by norm_num)) (by positivity)
      _ = L ^ A0 * (h : ℝ) ^ (1 / 10000 : ℝ) := by rw [Real.rpow_one]
  have hN'_fac : ((2 * N' : ℕ) : ℝ) ^ (3 / 4 + 1 / 10000 : ℝ) / (N' : ℝ) ≤
      2 * (h : ℝ) ^ (-(1 / 400 : ℝ) + 1 / 1000000) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) hN'_posR.le]
    have h2p : (2 : ℝ) ^ (3 / 4 + 1 / 10000 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (3 / 4 + 1 / 10000 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hdiv : (N' : ℝ) ^ (3 / 4 + 1 / 10000 : ℝ) / (N' : ℝ) = (N' : ℝ) ^ (-(1 / 4 : ℝ) + 1 / 10000) := by
      conv_lhs => rhs; rw [← Real.rpow_one (N' : ℝ)]
      rw [← Real.rpow_sub hN'_posR]; congr 1; ring
    have hneg : (N' : ℝ) ^ (-(1 / 4 : ℝ) + 1 / 10000) ≤ (h : ℝ) ^ (-(1 / 400 : ℝ) + 1 / 1000000) := by
      calc (N' : ℝ) ^ (-(1 / 4 : ℝ) + 1 / 10000)
          ≤ ((h : ℝ) ^ (1 / 100 : ℝ)) ^ (-(1 / 4 : ℝ) + 1 / 10000) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hN'_ge (by norm_num)
        _ = (h : ℝ) ^ (-(1 / 400 : ℝ) + 1 / 1000000) := by
            rw [← Real.rpow_mul hh_posR.le]; congr 1; norm_num
    calc (2 : ℝ) ^ (3 / 4 + 1 / 10000 : ℝ) * (N' : ℝ) ^ (3 / 4 + 1 / 10000 : ℝ) / (N' : ℝ)
        = (2 : ℝ) ^ (3 / 4 + 1 / 10000 : ℝ) * ((N' : ℝ) ^ (3 / 4 + 1 / 10000 : ℝ) / (N' : ℝ)) := by ring
      _ ≤ 2 * (h : ℝ) ^ (-(1 / 400 : ℝ) + 1 / 1000000) := by
          rw [hdiv]; exact mul_le_mul h2p hneg (by positivity) (by norm_num)
  have hh_dec : (h : ℝ) ^ (1 / 1000 : ℝ) * (h : ℝ) ^ (1 / 10000 : ℝ) *
      (h : ℝ) ^ (-(1 / 400 : ℝ) + 1 / 1000000) ≤ Real.exp (-(L / 4000)) := by
    rw [← Real.rpow_add hh_posR, ← Real.rpow_add hh_posR]
    have h1 : (h : ℝ) ^ (1 / 1000 + 1 / 10000 + (-(1 / 400 : ℝ) + 1 / 1000000)) ≤
        (h : ℝ) ^ (-(1 / 2000 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hh_ge1 (by norm_num)
    have h2 : (h : ℝ) ^ (-(1 / 2000 : ℝ)) ≤ (Real.exp (L / 2)) ^ (-(1 / 2000 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hh_lo (by norm_num)
    rw [← Real.exp_mul] at h2
    have h3 : (L / 2) * (-(1 / 2000 : ℝ)) = -(L / 4000) := by ring
    rw [h3] at h2
    exact h1.trans h2
  calc 2 * C_HM * (Xbad.card : ℝ) * (Q : ℝ) ^ (1 / 10000 : ℝ) *
        ((2 * N' : ℕ) : ℝ) ^ (3 / 4 + 1 / 10000 : ℝ) / (N' : ℝ)
      = 2 * C_HM * (Xbad.card : ℝ) * (Q : ℝ) ^ (1 / 10000 : ℝ) *
        (((2 * N' : ℕ) : ℝ) ^ (3 / 4 + 1 / 10000 : ℝ) / (N' : ℝ)) := by ring
    _ ≤ 2 * C_HM * (h : ℝ) ^ (1 / 1000 : ℝ) * (L ^ A0 * (h : ℝ) ^ (1 / 10000 : ℝ)) *
        (2 * (h : ℝ) ^ (-(1 / 400 : ℝ) + 1 / 1000000)) := by gcongr
    _ = (4 * C_HM * L ^ A0) *
        ((h : ℝ) ^ (1 / 1000 : ℝ) * (h : ℝ) ^ (1 / 10000 : ℝ) * (h : ℝ) ^ (-(1 / 400 : ℝ) + 1 / 1000000)) := by ring
    _ ≤ (16 * C_HM * L ^ (A0 + 2)) * Real.exp (-(L / 4000)) := by
        have hle : 4 * C_HM * L ^ A0 ≤ 16 * C_HM * L ^ (A0 + 2) := by
          have ha := Real.rpow_le_rpow_of_exponent_le hL1 (show A0 ≤ A0 + 2 by linarith)
          nlinarith only [hCHM, ha, Real.rpow_pos_of_pos hLpos A0]
        exact mul_le_mul hle hh_dec (by positivity) (by positivity)
    _ ≤ Real.exp (L / 4000) * Real.exp (-(L / 4000)) :=
        mul_le_mul_of_nonneg_right hL4 (Real.exp_nonneg _)
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- A box covering the prescribed logarithmic fraction of X forces the
shift above the square root threshold when the box fits below it. -/
lemma shift_size (A : ℝ) :
    ∃ L₀ : ℝ, 4 ≤ L₀ ∧ ∀ H X h : ℕ, L₀ ≤ Real.log (H : ℝ) →
      (H : ℝ) * Real.exp (-((Real.log (H : ℝ)) ^ (3 / 5 : ℝ))) ≤ (X : ℝ) →
      (X : ℝ) / (Real.log (H : ℝ)) ^ A ≤ (h : ℝ) →
      Real.exp (Real.log (H : ℝ) / 2) ≤ (h : ℝ) := by
  obtain ⟨L₁, h₁, hpow⟩ := exp_rpow_beats_poly_maj (C := 1) (α := A)
    (c := (1/4:ℝ)) (β := 1) (by norm_num) zero_lt_one
  refine ⟨max L₁ 10000, h₁.trans (le_max_left _ _), ?_⟩
  intro H X h hH hX hbox
  set L := Real.log (H : ℝ)
  obtain ⟨hle,hbig⟩ := max_le_iff.mp hH
  have hpos : 0 < L := by linarith only [hbig]
  have hHpos := Real.log_pos_iff (Nat.cast_nonneg H) |>.mp hpos
  have hs : L ^ A ≤ Real.exp (L / 4) := by
    have hb := hpow L hle
    rwa [Real.rpow_one, one_div_mul_eq_div, one_mul] at hb
  have h4 : (4 : ℝ) ≤ L ^ (2/5:ℝ) := by
    have h₄ : (4 : ℝ) ^ (5 : ℕ) ≤ L ^ (2 : ℕ) := by nlinarith only [hbig]
    have hp := Real.rpow_le_rpow (by positivity) h₄ (show (0:ℝ) ≤ 1/5 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast,
      ← Real.rpow_mul hpos.le] at hp
    norm_num at hp
    exact hp
  have hm := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hpos.le (3/5:ℝ))
  rw [← Real.rpow_add hpos, show (3/5:ℝ) + 2/5 = 1 by norm_num, Real.rpow_one] at hm
  refine le_trans ((le_div_iff₀ (Real.rpow_pos_of_pos hpos A)).mpr ?_) hbox
  refine (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le).trans (le_trans ?_ hX)
  change Real.exp (L/2) * Real.exp (L/4) ≤ (H : ℝ) * Real.exp (-(L ^ (3/5:ℝ)))
  have hHexp : (H:ℝ) = Real.exp L := (Real.exp_log (zero_lt_one.trans hHpos)).symm
  calc _ = Real.exp (L/2 + L/4) := (Real.exp_add _ _).symm
       _ ≤ Real.exp (L + -(L ^ (3/5:ℝ))) := Real.exp_le_exp.mpr (by linarith only [hm])
       _ = _ := by rw [Real.exp_add, ← hHexp]

end CU.Long
end
