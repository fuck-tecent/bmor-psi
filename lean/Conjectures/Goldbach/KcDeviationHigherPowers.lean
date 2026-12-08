import Mathlib
import Main
import Conjectures.Goldbach.SingleNPrimeKthPowerGrh
import Conjectures.Goldbach.KcDeviationMomentInequality
import Conjectures.Goldbach.KcDeviationSquaresCount
import Conjectures.Goldbach.KcDeviationHigherPowers.I


open Finset Real MeasureTheory
open SingleN2sMain
open scoped BigOperators
noncomputable section
namespace KcHP

-- @@ fam_shift

theorem fam_shift_half_ge (d : ℕ) (hd : 3 ≤ d) : d ≤ PrimePowerShift.half d := by
  unfold PrimePowerShift.half
  by_cases h3 : d = 3
  · subst h3; decide
  by_cases h4 : d = 4
  · subst h4; decide
  simp only [h3, h4, ↓reduceIte]
  apply (Nat.le_div_iff_mul_le (by norm_num)).mpr
  nlinarith

theorem fam_shift_expdom (C : ℝ) (N : ℕ) :
    ∃ L0 : ℝ, 1 ≤ L0 ∧ ∀ x : ℝ, L0 ≤ x → C * x ^ N ≤ Real.exp x := by
  refine ⟨max 1 (|C| * ((N + 1).factorial : ℝ)), le_max_left _ _, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hx0 : 0 < x := by linarith
  have hCx : |C| * ((N + 1).factorial : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have h := Real.pow_div_factorial_le_exp x hx0.le (N + 1)
  have hf : (0 : ℝ) < ((N + 1).factorial : ℝ) := by positivity
  have hxN : 0 < x ^ N := pow_pos hx0 N
  calc C * x ^ N ≤ |C| * x ^ N := mul_le_mul_of_nonneg_right (le_abs_self C) hxN.le
    _ ≤ x ^ (N + 1) / ((N + 1).factorial : ℝ) := by
        rw [le_div_iff₀ hf, pow_succ]
        have := mul_le_mul_of_nonneg_left hCx hxN.le
        nlinarith
    _ ≤ _ := h

theorem fam_shift_dev (a b c x ϑ : ℝ) (hx : 0 < x) (h : |a - x * b| > x * ϑ)
    (hbc : |b - c| ≤ ϑ / 4) :
    ϑ / 2 * x < 1 * (a - x * c) ∨ ϑ / 2 * x < -1 * (a - x * c) := by
  have h1 := abs_le.mp hbc
  have hu : x * (b - c) ≤ x * (ϑ / 4) := mul_le_mul_of_nonneg_left h1.2 hx.le
  have hl : x * (-(ϑ / 4)) ≤ x * (b - c) := mul_le_mul_of_nonneg_left h1.1 hx.le
  rcases lt_abs.mp h with h2 | h2
  · left; nlinarith
  · right; nlinarith

theorem fam_shift_powbd (d : ℕ) (hd : 1 ≤ d) (Y x : ℝ) (hx0 : 0 ≤ x)
    (hx : x ≤ (2 : ℝ) ^ (1 / (d : ℝ)) * Y) : x ^ d ≤ 2 * Y ^ d := by
  calc x ^ d ≤ ((2 : ℝ) ^ (1 / (d : ℝ)) * Y) ^ d := pow_le_pow_left₀ hx0 hx d
    _ = ((2 : ℝ) ^ (1 / (d : ℝ))) ^ d * Y ^ d := mul_pow _ _ _
    _ = 2 * Y ^ d := by
        rw [one_div, Real.rpow_inv_natCast_pow (by norm_num) (by omega)]

theorem fam_shift_two_rpow (d : ℕ) (hd : 1 ≤ d) :
    1 ≤ (2 : ℝ) ^ (1 / (d : ℝ)) ∧ (2 : ℝ) ^ (1 / (d : ℝ)) ≤ 2 := by
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨Real.one_le_rpow (by norm_num) (by positivity), ?_⟩
  calc (2 : ℝ) ^ (1 / (d : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [div_le_one (by linarith)]; exact hd0)
    _ = 2 := Real.rpow_one 2

theorem fam_shift_params (d j τ A : ℝ) (hd3 : 3 ≤ d) (hdj : d ≤ j) (hτ : 0 ≤ τ)
    (hAd : 4 * j * (1 + τ) + 2 < A * d) :
    4 * (1 + τ) < A ∧ 8 * τ + 8 ≤ A * d ∧ 2 * A + 4 + 2 * τ ≤ A * d := by
  have h1 : 4 * d * (1 + τ) + 2 < A * d := lt_of_le_of_lt (by nlinarith) hAd
  have hA4 : 4 * (1 + τ) < A := by
    by_contra hc
    have hc' := not_lt.mp hc
    nlinarith
  refine ⟨hA4, by nlinarith, by nlinarith⟩

theorem fam_shift_Qfacts (H Q : ℕ) (hQdef : Q = ⌊Real.sqrt H / 4⌋₊) (hH : 400 ≤ H) :
    2 ≤ Q ∧ 16 * Q ^ 2 ≤ H ∧ (H : ℝ) ≤ 64 * (Q : ℝ) ^ 2 ∧ Q + 2 ≤ H := by
  have hH0 : (400 : ℝ) ≤ H := by exact_mod_cast hH
  have hsqH : 20 ≤ Real.sqrt H := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hQle : (Q : ℝ) ≤ Real.sqrt H / 4 := hQdef ▸ Nat.floor_le (by positivity)
  have hQge : Real.sqrt H / 8 ≤ Q := by
    have := Nat.lt_floor_add_one (Real.sqrt H / 4)
    rw [← hQdef] at this
    linarith
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hsqsq : Real.sqrt H ^ 2 = H := Real.sq_sqrt (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : (2 : ℝ) ≤ Q := by linarith
    exact_mod_cast this
  · have : 16 * (Q : ℝ) ^ 2 ≤ H := by nlinarith
    exact_mod_cast this
  · nlinarith
  · have : (Q : ℝ) + 2 ≤ H := by nlinarith
    exact_mod_cast this

set_option maxHeartbeats 4000000 in
theorem fam_shift_core (d : ℕ) (hd : 3 ≤ d) (τ A : ℝ) (hτ : 0 ≤ τ)
    (hA : (4 * (PrimePowerShift.half d : ℝ) * (1 + τ) + 2) / (d : ℝ) < A) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ (κ C : ℝ) (M0 : ℕ), 0 < κ ∧ 0 < C ∧ ∀ M : ℕ, M0 ≤ M → Even M →
      (((prsSet d (Real.log (3 * (M : ℝ)) ^ A)).filter (fun r : ℕ =>
          devBad τ (Real.log (3 * (M : ℝ))) ((M : ℤ) + σ * 2 * (r : ℤ) ^ d))).card : ℝ) ≤
        C * (Real.log (3 * (M : ℝ)) ^ A) ^ (1 - κ) := by
  classical
  set j := PrimePowerShift.half d with hjdef
  have hdj : d ≤ j := fam_shift_half_ge d hd
  have hj1 : 1 ≤ j := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hdjR : (d : ℝ) ≤ j := by exact_mod_cast hdj
  have hAd : 4 * (j : ℝ) * (1 + τ) + 2 < A * d := by rwa [div_lt_iff₀ hd0] at hA
  obtain ⟨hA4, hAd8, hA2d⟩ := fam_shift_params d j τ A hd3 hdjR hτ hAd
  have hA1 : 1 ≤ A := by linarith
  obtain ⟨κ, u, hκ, hu, hB1, hB2⟩ := budget d j τ A hd hdj hτ hA
  obtain ⟨CE, hCE, m₀, hE⟩ := energy_bound d hd u hu
  obtain ⟨CT, K, hCT, hK, X₀, hT⟩ := ts_ineq j hj1
  obtain ⟨CS, hCS, hS⟩ := sing_shift_exc d (by omega)
  set N : ℕ := ⌈A * d⌉₊ with hN
  set Nτ : ℕ := ⌈τ⌉₊ with hNτ
  set e : ℝ := 2 * (j : ℝ) - d + u with he
  have he0 : 0 < e := by rw [he]; linarith
  set C1 : ℝ := CT * 2 ^ (2 * j) * ((N : ℝ) + 2) ^ (2 * j) * 2 * (CE * (2 : ℝ) ^ e) with hC1
  have hC1pos : 0 < C1 := by positivity
  obtain ⟨ℓ₁, hℓ₁⟩ := hB1 C1 (2 * j) hC1pos
  set C2 : ℝ := CS * 4 * 193 * ((N : ℝ) + 2) ^ d with hC2
  have hC2pos : 0 < C2 := by positivity
  obtain ⟨ℓ₂, hℓ₂⟩ := hB2 C2 d hC2pos
  set Cb : ℝ := 3 * (4000 * 403 ^ 3 + 8 * K * 403 ^ 2 + 7) with hCb
  obtain ⟨L0, hL0, hexp⟩ := fam_shift_expdom Cb (3 * N + Nτ)
  set L : ℝ := max (max (max 201 (m₀ : ℝ)) (max ℓ₁ ℓ₂)) L0 with hL
  refine ⟨κ, 3, max ⌈Real.exp L⌉₊ X₀, hκ, by norm_num, ?_⟩
  intro M hM hEven
  have hMX0 : X₀ ≤ M := le_trans (le_max_right _ _) hM
  have hML : Real.exp L ≤ (M : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_left _ _) hM)
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le (Real.exp_pos L) hML
  set ell := Real.log (3 * (M : ℝ)) with hell
  have hexpell : Real.exp ell = 3 * M := Real.exp_log (by positivity)
  have hLell : L ≤ ell := by
    rw [hell, Real.le_log_iff_exp_le (by positivity)]
    linarith
  have hell201 : 201 ≤ ell := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_left _ _)) hLell
  have hellm0 : (m₀ : ℝ) ≤ ell := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_left _ _)) hLell
  have hell1' : ℓ₁ ≤ ell := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_left _ _)) hLell
  have hell2' : ℓ₂ ≤ ell := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_left _ _)) hLell
  have hellL0 : L0 ≤ ell := le_trans (le_max_right _ _) hLell
  have hell1 : 1 ≤ ell := by linarith
  have hell0 : 0 < ell := by linarith
  have hpoly : Cb * ell ^ (3 * N + Nτ) ≤ 3 * M := hexpell ▸ hexp ell hellL0
  have hpowle : ∀ k : ℕ, k ≤ 3 * N + Nτ → ell ^ k ≤ ell ^ (3 * N + Nτ) :=
    fun k hk => pow_le_pow_right₀ hell1 hk
  have hbig0 : 0 ≤ ell ^ (3 * N + Nτ) := by positivity
  set Y := ell ^ A with hYdef
  have hYell : ell ≤ Y := by
    have := Real.rpow_le_rpow_of_exponent_le hell1 hA1
    rwa [Real.rpow_one] at this
  have hY0 : 0 < Y := by linarith
  have hYd : Y ^ d = ell ^ (A * d) := by
    rw [hYdef, ← Real.rpow_natCast, ← Real.rpow_mul hell0.le]
  have hYdN : Y ^ d ≤ ell ^ N := by
    rw [hYd, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hell1 (Nat.le_ceil _)
  have hYdY : Y ≤ Y ^ d := le_self_pow₀ (by linarith) (by omega)
  have hellN1 : 1 ≤ ell ^ N := one_le_pow₀ hell1
  obtain ⟨H, hHdef⟩ : ∃ H : ℕ, H = ⌈2 * Y ^ d⌉₊ + 400 := ⟨_, rfl⟩
  have hHlo : 2 * Y ^ d + 400 ≤ (H : ℝ) := by
    rw [hHdef]; push_cast; linarith [Nat.le_ceil (2 * Y ^ d)]
  have hHhi : (H : ℝ) ≤ 2 * Y ^ d + 401 := by
    rw [hHdef]; push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 * Y ^ d)]
  have hH400 : 400 ≤ H := by rw [hHdef]; omega
  have hH4 : (H : ℝ) ≤ 4 * Y ^ d := by linarith
  have hHN : (H : ℝ) ≤ 403 * ell ^ N := by linarith
  have hH0 : (0 : ℝ) < H := by linarith [pow_pos hY0 d]
  have hHlog : Real.log H ≤ ((N : ℝ) + 2) * Real.log ell := by
    have h1 : (H : ℝ) ≤ ell ^ (N + 2) := by
      have h2 : (403 : ℝ) ≤ ell ^ 2 := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ ell ^ N)
      rw [pow_add]; linarith
    calc Real.log H ≤ Real.log (ell ^ (N + 2)) := Real.log_le_log hH0 h1
      _ = ((N : ℝ) + 2) * Real.log ell := by rw [Real.log_pow]; push_cast; ring
  have hlogH0 : 0 ≤ Real.log H := Real.log_nonneg (by linarith)
  have hlogHle : Real.log H ≤ H := by linarith [Real.log_le_sub_one_of_pos hH0]
  have hlogell : 1 ≤ Real.log ell := by
    rw [Real.le_log_iff_exp_le hell0]; linarith [Real.exp_one_lt_d9]
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℕ, Q = ⌊Real.sqrt H / 4⌋₊ := ⟨_, rfl⟩
  obtain ⟨hQ2, h16Q, hHQ, hQH⟩ := fam_shift_Qfacts H Q hQdef hH400
  have hQ1 : 1 ≤ Q := by omega
  obtain ⟨t, ht⟩ := hEven
  obtain ⟨X, hXdef⟩ : ∃ X : ℕ, X = 3 * t := ⟨_, rfl⟩
  have hMt : (M : ℝ) = 2 * t := by rw [ht]; push_cast; ring
  have hXt : (X : ℝ) = 3 * t := by rw [hXdef]; push_cast; ring
  have hXM : (M : ℝ) ≤ X := by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  have hX3M : (X : ℝ) ≤ 3 * M := by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  have hX0 : (0 : ℝ) < X := by linarith
  have hlogX : Real.log X ≤ ell := Real.log_le_log hX0 hX3M
  have hX1 : (1 : ℝ) ≤ X := by
    have : 0 < X := by exact_mod_cast hX0
    exact_mod_cast this
  have hlogX0 : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hlogXX : Real.log X ≤ X := by linarith [Real.log_le_sub_one_of_pos hX0]
  have hCb1 : 3 * (4000 * 403 ^ 3) ≤ Cb := by rw [hCb]; linarith
  have hCb2 : 3 * (8 * K * 403 ^ 2) ≤ Cb := by rw [hCb]; linarith
  have hCb3 : 3 * 7 ≤ Cb := by rw [hCb]; linarith
  have hP1 : 4000 * (H : ℝ) ^ 3 ≤ M := by
    have h1 : (H : ℝ) ^ 3 ≤ (403 * ell ^ N) ^ 3 := pow_le_pow_left₀ hH0.le hHN 3
    have h2 : (403 * ell ^ N) ^ 3 = 403 ^ 3 * ell ^ (3 * N) := by rw [mul_pow, ← pow_mul, mul_comm N 3]
    have h3 := hpowle (3 * N) (by omega)
    have h4 := mul_le_mul_of_nonneg_right hCb1 hbig0
    rw [h2] at h1
    linarith
  have hP2 : 8 * K * (H : ℝ) ^ 2 * ell ^ τ ≤ M := by
    have hτN : ell ^ τ ≤ ell ^ Nτ := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hell1 (Nat.le_ceil _)
    have h1 : (H : ℝ) ^ 2 ≤ (403 * ell ^ N) ^ 2 := pow_le_pow_left₀ hH0.le hHN 2
    have h2 : (403 * ell ^ N) ^ 2 * ell ^ Nτ = 403 ^ 2 * ell ^ (2 * N + Nτ) := by
      rw [mul_pow, ← pow_mul, pow_add, mul_comm N 2]; ring
    have h3 := hpowle (2 * N + Nτ) (by omega)
    have h4 := mul_le_mul_of_nonneg_right hCb2 hbig0
    have h5 : (H : ℝ) ^ 2 * ell ^ τ ≤ (403 * ell ^ N) ^ 2 * ell ^ Nτ :=
      mul_le_mul h1 hτN (by positivity) (by positivity)
    rw [h2] at h5
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 8 * K)
    have h7 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 8 * K * 403 ^ 2)
    linarith
  have hP3 : 7 * ell ^ N ≤ M := by
    have h3 := hpowle N (by omega)
    have h4 := mul_le_mul_of_nonneg_right hCb3 hbig0
    linarith
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ, w = ell ^ τ := ⟨_, rfl⟩
  have hw1 : 1 ≤ w := hwdef ▸ Real.one_le_rpow hell1 hτ
  have hw0 : 0 < w := by linarith
  have hϑ : ell ^ (-τ) = w⁻¹ := by rw [Real.rpow_neg hell0.le, hwdef]
  have hwinv : w * w⁻¹ = 1 := mul_inv_cancel₀ hw0.ne'
  have hwi0 : 0 < w⁻¹ := inv_pos.mpr hw0
  have hwi1 : w⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hw1
  have hYdH : Y ^ d ≤ H := by linarith [pow_pos hY0 d]
  have hT1 : (2000 * ((2 : ℕ) : ℝ) * (H : ℝ)) * (Real.log H) ^ 2 ≤ X := by
    have h1 : (Real.log H) ^ 2 ≤ (H : ℝ) ^ 2 := pow_le_pow_left₀ hlogH0 hlogHle 2
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4000 * H)
    have h3 : (H : ℝ) * (H : ℝ) ^ 2 = (H : ℝ) ^ 3 := by ring
    push_cast
    linarith
  have hT2 : (Real.log X) ^ 8 ≤ H := by
    have h1 : (Real.log X) ^ 8 ≤ ell ^ 8 := pow_le_pow_left₀ hlogX0 hlogX 8
    have h2 : ell ^ 8 ≤ Y ^ d := by
      rw [hYd, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hell1 (by push_cast; linarith)
    linarith
  have hH1 : (1 : ℝ) ≤ H := by linarith
  have hT3 : (H : ℝ) ^ 2 ≤ X := by
    have h1 : (H : ℝ) ^ 2 ≤ (H : ℝ) ^ 3 := pow_le_pow_right₀ hH1 (by norm_num)
    linarith
  have hT4 : (H : ℝ) ^ (-(1 / 8 : ℝ)) ≤ w⁻¹ / 2 := by
    have h1 : ell ^ (8 * τ + 8) ≤ (H : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le hell1 hAd8
      rw [← hYd] at this
      linarith
    have h2 : ell ^ (τ + 1) ≤ (H : ℝ) ^ (1 / 8 : ℝ) := by
      have := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rwa [← Real.rpow_mul hell0.le, show (8 * τ + 8) * (1 / 8 : ℝ) = τ + 1 by ring] at this
    have h3 : ell ^ (τ + 1) = w * ell := by rw [Real.rpow_add hell0, Real.rpow_one, hwdef]
    have h4 : 2 * w ≤ (H : ℝ) ^ (1 / 8 : ℝ) := by
      have := mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ≤ ell) hw0.le
      linarith
    rw [Real.rpow_neg hH0.le]
    calc ((H : ℝ) ^ (1 / 8 : ℝ))⁻¹ ≤ (2 * w)⁻¹ := inv_anti₀ (by positivity) h4
      _ = w⁻¹ / 2 := by rw [mul_inv]; ring
  have hT5 : K * ((2 : ℕ) : ℝ) ^ 2 * (Q : ℝ) ^ 4 * Real.log X ≤ w⁻¹ / 2 * (X : ℝ) ^ 2 := by
    have hQ16 : 16 * (Q : ℝ) ^ 2 ≤ H := by exact_mod_cast h16Q
    have h1 : (Q : ℝ) ^ 4 ≤ (H : ℝ) ^ 2 := by
      have : (Q : ℝ) ^ 4 = ((Q : ℝ) ^ 2) ^ 2 := by ring
      rw [this]
      exact pow_le_pow_left₀ (by positivity) (by linarith [sq_nonneg (Q : ℝ)]) 2
    have h2 : 8 * K * (H : ℝ) ^ 2 ≤ w⁻¹ * X := by
      have := mul_le_mul_of_nonneg_left (le_trans hP2 hXM) hwi0.le
      rw [← hwdef] at this
      have e : w⁻¹ * (8 * K * (H : ℝ) ^ 2 * w) = 8 * K * (H : ℝ) ^ 2 := by
        field_simp
      linarith
    have h3 : K * (Q : ℝ) ^ 4 * Real.log X ≤ K * (H : ℝ) ^ 2 * X :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 hK.le) hlogXX hlogX0 (by positivity)
    have h4 := mul_le_mul_of_nonneg_right h2 hX0.le
    push_cast
    linarith
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = ⌊(2 : ℝ) ^ (1 / (d : ℝ)) * Y⌋₊ := ⟨_, rfl⟩
  have h2d := fam_shift_two_rpow d (by omega)
  have hmle : (m : ℝ) ≤ (2 : ℝ) ^ (1 / (d : ℝ)) * Y := hmdef ▸ Nat.floor_le (by positivity)
  have hm2Y : (m : ℝ) ≤ 2 * Y := le_trans hmle (mul_le_mul_of_nonneg_right h2d.2 hY0.le)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hmm0 : m₀ ≤ m := by
    rw [hmdef]
    apply Nat.le_floor
    have := mul_le_mul_of_nonneg_right h2d.1 hY0.le
    linarith
  have hrd : ∀ r : ℕ, r ≤ m → ((r : ℝ)) ^ d ≤ 2 * Y ^ d := fun r hr =>
    fam_shift_powbd d (by omega) Y r (Nat.cast_nonneg _) (le_trans (by exact_mod_cast hr) hmle)
  have hnpos : ∀ r : ℕ, r ≤ m → (0 : ℝ) < (((M : ℤ) + σ * 2 * (r : ℤ) ^ d : ℤ) : ℝ) := by
    intro r hr
    have := hrd r hr
    have h0 : (0 : ℝ) ≤ (r : ℝ) ^ d := by positivity
    rcases hσ with rfl | rfl <;> push_cast <;> linarith
  have hkH : ∀ r : ℕ, r ≤ m → -(H : ℤ) ≤ σ * (r : ℤ) ^ d - 0 ∧ σ * (r : ℤ) ^ d - 0 ≤ (H : ℤ) := by
    intro r hr
    have h1 : ((r ^ d : ℕ) : ℝ) ≤ (H : ℝ) := by push_cast; linarith [hrd r hr]
    have h2 : r ^ d ≤ H := by exact_mod_cast h1
    have h3 : (r : ℤ) ^ d ≤ (H : ℤ) := by exact_mod_cast h2
    have h4 : (0 : ℤ) ≤ (r : ℤ) ^ d := by positivity
    rcases hσ with rfl | rfl <;> constructor <;> linarith
  -- the singular series exceptional set
  have hEv : Even M := ⟨t, ht⟩
  have hSb := hS M m Q σ (w⁻¹ / 4) hσ hEv hQ2 (by linarith) (by linarith)
  set G := Real.log ((M : ℝ) + 2 * (m : ℝ) ^ d + 3) with hGdef
  have hG0 : 0 ≤ G := Real.log_nonneg (by linarith [pow_nonneg hm0 d])
  have hGell : G ≤ ell := by
    have h1 := hrd m le_rfl
    have h2 : (0 : ℝ) < (M : ℝ) + 2 * (m : ℝ) ^ d + 3 := by positivity
    exact Real.log_le_log h2 (by linarith)
  have hkey : (m : ℝ) * ell ^ 2 * w ≤ 12 * Q := by
    have hexp : ell ^ (2 * A + 4 + 2 * τ) = Y ^ 2 * ell ^ 4 * w ^ 2 := by
      rw [show 2 * A + 4 + 2 * τ = A * ((2 : ℕ) : ℝ) + ((4 : ℕ) : ℝ) + τ * ((2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_add hell0, Real.rpow_add hell0, Real.rpow_mul hell0.le, Real.rpow_mul hell0.le,
        Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, hYdef, hwdef]
    have h1 : Y ^ 2 * ell ^ 4 * w ^ 2 ≤ Y ^ d := by
      rw [← hexp, hYd]
      exact Real.rpow_le_rpow_of_exponent_le hell1 hA2d
    have h2 : (m : ℝ) ^ 2 ≤ (2 * Y) ^ 2 := pow_le_pow_left₀ hm0 hm2Y 2
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ ell ^ 4 * w ^ 2)
    have h4 : ((m : ℝ) * ell ^ 2 * w) ^ 2 ≤ (12 * (Q : ℝ)) ^ 2 := by
      have e1 : ((m : ℝ) * ell ^ 2 * w) ^ 2 = (m : ℝ) ^ 2 * (ell ^ 4 * w ^ 2) := by ring
      have e2 : (2 * Y) ^ 2 * (ell ^ 4 * w ^ 2) = 4 * (Y ^ 2 * ell ^ 4 * w ^ 2) := by ring
      rw [e1]
      have hQ16 : (H : ℝ) ≤ 64 * (Q : ℝ) ^ 2 := hHQ
      linarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h4
  have hQpos : (0 : ℝ) < Q := by
    have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
    linarith
  have hew : 1 ≤ ell * w := one_le_mul_of_one_le_of_one_le hell1 hw1
  have hexp2 : ell ^ (2 + 2 * τ) = ell ^ 2 * w ^ 2 := by
    rw [show 2 + 2 * τ = ((2 : ℕ) : ℝ) + τ * ((2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_add hell0, Real.rpow_mul hell0.le, Real.rpow_natCast, Real.rpow_natCast, hwdef]
  have hlogQ0 : 0 ≤ Real.log ((Q : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hlogQ : Real.log ((Q : ℝ) + 2) ≤ ((N : ℝ) + 2) * Real.log ell := by
    have h1 : (Q : ℝ) + 2 ≤ H := by exact_mod_cast hQH
    exact le_trans (Real.log_le_log (by linarith) h1) hHlog
  have hE1 : (((Finset.Icc 1 m).filter (fun r : ℕ => 0 < (M : ℤ) + σ * 2 * (r : ℤ) ^ d ∧
        w⁻¹ / 4 < |KcSq.kS ((M : ℤ) + σ * 2 * (r : ℤ) ^ d).toNat -
          Strunc 2 Q ((M : ℤ) + σ * 2 * (r : ℤ) ^ d).toNat|)).card : ℝ) ≤ Y ^ (1 - κ) := by
    refine le_trans hSb ?_
    have hA' : G / (w⁻¹ / 4) = 4 * w * G := by field_simp
    have hT' : G ^ 3 * (m : ℝ) / ((w⁻¹ / 4) ^ 2 * (Q : ℝ)) = 16 * w ^ 2 * G ^ 3 * m / Q := by
      field_simp
      ring
    have hTb : 16 * w ^ 2 * G ^ 3 * m / Q ≤ 192 * (ell * w) := by
      rw [div_le_iff₀ hQpos]
      have h1 : G ^ 3 ≤ ell ^ 3 := pow_le_pow_left₀ hG0 hGell 3
      have h2 : 16 * w ^ 2 * G ^ 3 * m ≤ 16 * w ^ 2 * ell ^ 3 * m := by
        have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 16 * w ^ 2)
        exact mul_le_mul_of_nonneg_right this hm0
      have h3 := mul_le_mul_of_nonneg_left hkey (by positivity : (0 : ℝ) ≤ 16 * w * ell)
      have e : 16 * w * ell * ((m : ℝ) * ell ^ 2 * w) = 16 * w ^ 2 * ell ^ 3 * m := by ring
      linarith
    have hTn : 0 ≤ 16 * w ^ 2 * G ^ 3 * m / Q :=
      div_nonneg (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hG0 3)) hm0) hQpos.le
    have a1 : 4 * w * G ≤ 4 * (ell * w) := by
      have := mul_le_mul_of_nonneg_left hGell (by positivity : (0 : ℝ) ≤ 4 * w)
      linarith
    have a2 : 1 + 16 * w ^ 2 * G ^ 3 * m / Q ≤ 193 * (ell * w) := by linarith
    have a3 : (Real.log ((Q : ℝ) + 2)) ^ d ≤ (((N : ℝ) + 2) * Real.log ell) ^ d :=
      pow_le_pow_left₀ hlogQ0 hlogQ d
    rw [hA', hT']
    calc CS * (4 * w * G) * (1 + 16 * w ^ 2 * G ^ 3 * m / Q) * (Real.log ((Q : ℝ) + 2)) ^ d
        ≤ CS * (4 * (ell * w)) * (193 * (ell * w)) * (((N : ℝ) + 2) * Real.log ell) ^ d := by
          apply mul_le_mul _ a3 (pow_nonneg hlogQ0 d) (by positivity)
          apply mul_le_mul (mul_le_mul_of_nonneg_left a1 hCS.le) a2 (by linarith) (by positivity)
      _ = C2 * (ell ^ 2 * w ^ 2) * (Real.log ell) ^ d := by rw [hC2, mul_pow]; ring
      _ = C2 * ell ^ (2 + 2 * τ) * (Real.log ell) ^ d := by rw [hexp2]
      _ ≤ Y ^ (1 - κ) := hℓ₂ ell hell2'
  have hXX0 : X₀ ≤ X := by rw [hXdef]; omega
  have hX3a : X ≤ 3 * M := by rw [hXdef]; omega
  have h3aX : 3 * M ≤ 2 * X := by rw [hXdef, ht]; omega
  have hexp3 : ell ^ ((2 * j : ℝ) * τ + 2 * j + 1) = w ^ (2 * j) * ell ^ (2 * j + 1) := by
    rw [show (2 * j : ℝ) * τ + 2 * j + 1 = τ * ((2 * j : ℕ) : ℝ) + ((2 * j + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_add hell0, Real.rpow_mul hell0.le, Real.rpow_natCast, Real.rpow_natCast, hwdef]
  have hsqrtH : Real.sqrt H ≤ 2 * Y ^ ((d : ℝ) / 2) := by
    have h1 : (2 * Y ^ ((d : ℝ) / 2)) ^ 2 = 4 * Y ^ d := by
      rw [mul_pow, ← Real.rpow_natCast (Y ^ ((d : ℝ) / 2)), ← Real.rpow_mul hY0.le]
      rw [show (d : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((d : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      norm_num
    calc Real.sqrt H ≤ Real.sqrt ((2 * Y ^ ((d : ℝ) / 2)) ^ 2) := Real.sqrt_le_sqrt (by rw [h1]; exact hH4)
      _ = 2 * Y ^ ((d : ℝ) / 2) := Real.sqrt_sq (by positivity)
  have hBb : ∀ σ' : ℝ, (σ' = 1 ∨ σ' = -1) → ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 m →
      (∀ r ∈ B, w⁻¹ / 2 * (((M : ℤ) + σ * 2 * (r : ℤ) ^ d : ℤ) : ℝ) <
        σ' * (KcSq.kR ((M : ℤ) + σ * 2 * (r : ℤ) ^ d).toNat -
          (((M : ℤ) + σ * 2 * (r : ℤ) ^ d : ℤ) : ℝ) * Strunc 2 Q ((M : ℤ) + σ * 2 * (r : ℤ) ^ d).toNat)) →
      (B.card : ℝ) ≤ Y ^ (1 - κ) := by
    intro σ' hσ' B hBsub hBsign
    have hinj : Function.Injective (fun r : ℕ => σ * (r : ℤ) ^ d - 0) := by
      intro a b' hab
      simp only [sub_zero] at hab
      have h1 : (a : ℤ) ^ d = (b' : ℤ) ^ d := by rcases hσ with rfl | rfl <;> linarith
      have h2 : a ^ d = b' ^ d := by exact_mod_cast h1
      exact Nat.pow_left_injective (by omega) h2
    have hcard : (B.image (fun r : ℕ => σ * (r : ℤ) ^ d - 0)).card = B.card :=
      Finset.card_image_of_injective _ hinj
    have hts := hT X M 2 H Q (w⁻¹ / 2) σ' (B.image (fun r : ℕ => σ * (r : ℤ) ^ d - 0))
      hXX0 hX3a h3aX hEv (le_refl _) even_two hH400 hT1 hT2 hT3 hQ1 h16Q
      (le_trans hHQ (by nlinarith [show (1 : ℝ) ≤ (Q : ℝ) by exact_mod_cast hQ1])) (by linarith) (by linarith)
      hT4 hT5 hσ' (by
        intro k hk
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
        exact hkH r (Finset.mem_Icc.mp (hBsub hr)).2) (by
        intro k hk
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
        have e : ((M : ℕ) : ℤ) + ((2 : ℕ) : ℤ) * (σ * (r : ℤ) ^ d - 0) = (M : ℤ) + σ * 2 * (r : ℤ) ^ d := by
          push_cast; ring
        rw [e]
        exact hBsign r hr)
    have hEb := hE m hmm0 B σ 0 hBsub hσ
    have hee : ((2 * j : ℕ) : ℝ) - d + u = e := by rw [he]; push_cast; ring
    rw [hee] at hEb
    have hme : (m : ℝ) ^ e ≤ 2 ^ e * Y ^ e := by
      rw [← Real.mul_rpow (by norm_num) hY0.le]
      exact Real.rpow_le_rpow hm0 hm2Y he0.le
    have b1 : 1 / (w⁻¹ / 2) = 2 * w := by field_simp
    have b2 : (Real.log X) ^ (2 * j + 1) ≤ ell ^ (2 * j + 1) := pow_le_pow_left₀ hlogX0 hlogX _
    have b3 : (Real.log H) ^ (2 * j) ≤ (((N : ℝ) + 2) * Real.log ell) ^ (2 * j) :=
      pow_le_pow_left₀ hlogH0 hHlog _
    have b5 : combEnergy (B.image (fun r : ℕ => σ * (r : ℤ) ^ d - 0)) (2 * j) ≤ CE * (2 ^ e * Y ^ e) :=
      le_trans hEb (mul_le_mul_of_nonneg_left hme hCE.le)
    rw [hcard, b1] at hts
    have hfin : (B.card : ℝ) ^ (2 * j) ≤ (Y ^ (1 - κ)) ^ (2 * j) := by
      calc (B.card : ℝ) ^ (2 * j) ≤ _ := hts
        _ ≤ CT * (2 * w) ^ (2 * j) * ell ^ (2 * j + 1) * (((N : ℝ) + 2) * Real.log ell) ^ (2 * j) *
              (2 * Y ^ ((d : ℝ) / 2)) * (CE * (2 ^ e * Y ^ e)) := by
          gcongr
          unfold combEnergy
          exact intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => by positivity)
        _ = C1 * ell ^ ((2 * j : ℝ) * τ + 2 * j + 1) * (Real.log ell) ^ (2 * j) * Y ^ ((d : ℝ) / 2) *
              Y ^ e := by
          rw [hC1, hexp3, mul_pow, mul_pow]; ring
        _ ≤ (Y ^ (1 - κ)) ^ (2 * j) := hℓ₁ ell hell1'
    exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by omega)).mp hfin
  have hprs : prsSet d Y ⊆ Finset.Icc 1 m := by
    intro r hr
    unfold prsSet at hr
    rw [hmdef]
    exact (Finset.mem_filter.mp hr).1
  set E1 := (Finset.Icc 1 m).filter (fun r : ℕ => 0 < (M : ℤ) + σ * 2 * (r : ℤ) ^ d ∧
        w⁻¹ / 4 < |KcSq.kS ((M : ℤ) + σ * 2 * (r : ℤ) ^ d).toNat -
          Strunc 2 Q ((M : ℤ) + σ * 2 * (r : ℤ) ^ d).toNat|) with hE1def
  set Bp := (prsSet d Y).filter (fun r : ℕ => w⁻¹ / 2 * (((M : ℤ) + σ * 2 * (r : ℤ) ^ d : ℤ) : ℝ) <
        1 * (KcSq.kR ((M : ℤ) + σ * 2 * (r : ℤ) ^ d).toNat -
          (((M : ℤ) + σ * 2 * (r : ℤ) ^ d : ℤ) : ℝ) * Strunc 2 Q ((M : ℤ) + σ * 2 * (r : ℤ) ^ d).toNat))
    with hBpdef
  set Bm := (prsSet d Y).filter (fun r : ℕ => w⁻¹ / 2 * (((M : ℤ) + σ * 2 * (r : ℤ) ^ d : ℤ) : ℝ) <
        -1 * (KcSq.kR ((M : ℤ) + σ * 2 * (r : ℤ) ^ d).toNat -
          (((M : ℤ) + σ * 2 * (r : ℤ) ^ d : ℤ) : ℝ) * Strunc 2 Q ((M : ℤ) + σ * 2 * (r : ℤ) ^ d).toNat))
    with hBmdef
  have hBp := hBb 1 (Or.inl rfl) Bp ((Finset.filter_subset _ _).trans hprs)
    (fun r hr => (Finset.mem_filter.mp hr).2)
  have hBm := hBb (-1) (Or.inr rfl) Bm ((Finset.filter_subset _ _).trans hprs)
    (fun r hr => (Finset.mem_filter.mp hr).2)
  have hsub : (prsSet d Y).filter (fun r : ℕ => devBad τ ell ((M : ℤ) + σ * 2 * (r : ℤ) ^ d)) ⊆
      E1 ∪ Bp ∪ Bm := by
    intro r hr
    obtain ⟨hrP, hbad⟩ := Finset.mem_filter.mp hr
    have hrI := hprs hrP
    have hrm : r ≤ m := (Finset.mem_Icc.mp hrI).2
    have hn := hnpos r hrm
    by_cases hη : w⁻¹ / 4 < |KcSq.kS ((M : ℤ) + σ * 2 * (r : ℤ) ^ d).toNat -
        Strunc 2 Q ((M : ℤ) + σ * 2 * (r : ℤ) ^ d).toNat|
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hrI, Int.cast_pos.mp hn, hη⟩))
    · have hle := not_lt.mp hη
      have hdev := hbad
      unfold devBad at hdev
      rw [hϑ] at hdev
      rcases fam_shift_dev _ _ _ _ _ hn hdev hle with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hrP, h⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hrP, h⟩)
  have hc := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hcR : (((prsSet d Y).filter (fun r : ℕ => devBad τ ell ((M : ℤ) + σ * 2 * (r : ℤ) ^ d))).card : ℝ)
      ≤ (E1.card : ℝ) + Bp.card + Bm.card := by exact_mod_cast hc
  linarith


/-- Shift families n = M + 2 s r^d, s = 1 or -1. -/
theorem fam_shift (d : ℕ) (hd : 3 ≤ d) (τ A : ℝ) (hτ : 0 ≤ τ)
    (hA : (4 * (PrimePowerShift.half d : ℝ) * (1 + τ) + 2) / (d : ℝ) < A) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ (κ C : ℝ) (M0 : ℕ), 0 < κ ∧ 0 < C ∧ ∀ M : ℕ, M0 ≤ M → Even M →
      (((prsSet d (Real.log (3 * (M : ℝ)) ^ A)).filter (fun r : ℕ =>
          devBad τ (Real.log (3 * (M : ℝ))) ((M : ℤ) + σ * 2 * (r : ℤ) ^ d))).card : ℝ) ≤
        C * (Real.log (3 * (M : ℝ)) ^ A) ^ (1 - κ) := by
  exact fam_shift_core d hd τ A hτ hA σ hσ

-- @@ fam_mult

theorem fam_mult_half_ge (d : ℕ) (hd : 3 ≤ d) : d ≤ PrimePowerShift.half d := by
  unfold PrimePowerShift.half
  split_ifs with h3 h4
  · omega
  · omega
  · have h : d * 2 ≤ d * (d + 1) := Nat.mul_le_mul_left d (by omega)
    exact (Nat.le_div_iff_mul_le (by norm_num)).2 h

theorem fam_mult_ev (C e e' : ℝ) (he : e < e') :
    ∃ ℓ1 : ℝ, 1 ≤ ℓ1 ∧ ∀ ℓ : ℝ, ℓ1 ≤ ℓ → C * ℓ ^ e ≤ ℓ ^ e' := by
  refine ⟨max 1 (max C 1 ^ (1 / (e' - e))), le_max_left _ _, ?_⟩
  intro ℓ hℓ
  have h1 : 1 ≤ ℓ := le_trans (le_max_left _ _) hℓ
  have hℓ0 : 0 < ℓ := by linarith
  have hd : 0 < e' - e := by linarith
  have h2 : max C 1 ≤ ℓ ^ (e' - e) := by
    have h3 : max C 1 ^ (1 / (e' - e)) ≤ ℓ := le_trans (le_max_right _ _) hℓ
    have h4 := Real.rpow_le_rpow (by positivity) h3 hd.le
    rwa [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hd.ne', Real.rpow_one] at h4
  have h5 : ℓ ^ e' = ℓ ^ e * ℓ ^ (e' - e) := by
    rw [← Real.rpow_add hℓ0]; ring_nf
  rw [h5]
  have h6 : 0 < ℓ ^ e := Real.rpow_pos_of_pos hℓ0 e
  nlinarith [le_max_left C 1]

theorem fam_mult_logM (c : ℝ) : ∃ N : ℕ, ∀ M : ℕ, N ≤ M → Real.log (3 * (M : ℝ)) ^ c ≤ M := by
  have h := (isLittleO_log_rpow_rpow_atTop c (show (0 : ℝ) < 1 by norm_num)).bound
    (show (0 : ℝ) < 1 / 3 by norm_num)
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.1 h
  refine ⟨⌈max x0 1⌉₊, fun M hM => ?_⟩
  have hM' : max x0 1 ≤ (M : ℝ) := Nat.ceil_le.1 hM
  have h3 : x0 ≤ 3 * (M : ℝ) := by linarith [le_max_left x0 1, le_max_right x0 1]
  have h4 := hx0 (3 * (M : ℝ)) h3
  have h5 : (0 : ℝ) ≤ 3 * (M : ℝ) := by positivity
  rw [Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h5] at h4
  calc _ ≤ |Real.log (3 * (M : ℝ)) ^ c| := le_abs_self _
    _ ≤ 1 / 3 * (3 * (M : ℝ)) := h4
    _ = M := by ring

theorem fam_mult_win (N0 H t : ℕ) (hH : 1 ≤ H) (h1 : N0 ≤ t) (h2 : t ≤ 2 * N0 + 1) :
    ∃ i, i < (N0 + 1) / (2 * H) + 1 ∧
      |(t : ℤ) - ((N0 + (2 * i + 1) * H : ℕ) : ℤ)| ≤ (H : ℤ) := by
  refine ⟨(t - N0) / (2 * H), ?_, ?_⟩
  · have : (t - N0) / (2 * H) ≤ (N0 + 1) / (2 * H) := Nat.div_le_div_right (by omega)
    omega
  · have hdm := Nat.div_add_mod (t - N0) (2 * H)
    have hlt := Nat.mod_lt (t - N0) (show 0 < 2 * H by omega)
    set i := (t - N0) / (2 * H)
    set rr := (t - N0) % (2 * H)
    have e1 : (t : ℤ) = N0 + 2 * H * i + rr := by
      have h' : 2 * H * i + rr + N0 = t := by omega
      have h'' : ((2 * H * i + rr + N0 : ℕ) : ℤ) = (t : ℤ) := by rw [h']
      push_cast at h''
      linarith
    have hlt' : (rr : ℤ) < 2 * H := by exact_mod_cast hlt
    rw [abs_le]
    push_cast
    constructor <;> nlinarith [e1, hlt']

theorem fam_mult_sign {σ x s t n ϑ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hn : 0 ≤ n)
    (hbad : n * (2 * ϑ) < σ * (x - n * s)) (hst : |s - t| ≤ ϑ) :
    ϑ * n < σ * (x - n * t) := by
  have h1 := abs_le.1 hst
  rcases hσ with rfl | rfl
  · nlinarith [mul_nonneg hn (show 0 ≤ s - t + ϑ by linarith [h1.1])]
  · nlinarith [mul_nonneg hn (show 0 ≤ ϑ - (s - t) by linarith [h1.2])]
set_option maxHeartbeats 4000000 in
theorem fam_mult_aux (d : ℕ) (hd : 3 ≤ d) (τ A : ℝ) (hτ : 0 ≤ τ)
    (hA : (4 * (PrimePowerShift.half d : ℝ) * (1 + τ) + 2) / (d : ℝ) < A) :
    ∃ (κ C : ℝ) (M0 : ℕ), 0 < κ ∧ 0 < C ∧ ∀ M : ℕ, M0 ≤ M → Even M →
      (((prsSet d (Real.log (3 * (M : ℝ)) ^ A)).filter (fun r : ℕ =>
          devBad τ (Real.log (3 * (M : ℝ))) ((M : ℤ) * (r : ℤ) ^ d))).card : ℝ) ≤
        C * (Real.log (3 * (M : ℝ)) ^ A) ^ (1 - κ) := by
  classical
  have hdj : d ≤ PrimePowerShift.half d := fam_mult_half_ge d hd
  set j := PrimePowerShift.half d with hjdef
  have hj1 : 1 ≤ j := by omega
  obtain ⟨κ, u, hκ, hu, hb1, -⟩ := budget d j τ A hd hdj hτ hA
  obtain ⟨Cs, hCs, hsing⟩ := sing_mult
  obtain ⟨Ce, hCe, m0, hE⟩ := energy_bound d hd u hu
  obtain ⟨Ct, Kt, hCt, hKt, X0, hts⟩ := ts_ineq j hj1
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hjd : (d : ℝ) ≤ j := by exact_mod_cast hdj
  have hAd : 4 * (j : ℝ) * (1 + τ) + 2 < A * d := (div_lt_iff₀ (by linarith)).1 hA
  have hA4 : 4 * (1 + τ) < A := by nlinarith
  have hAd2 : 14 + 12 * τ < A * d := by nlinarith
  have hA0 : 0 < A := by nlinarith
  set Cs' := max Cs 1 with hCs'
  have hCs'1 : 1 ≤ Cs' := le_max_right _ _
  have hCsCs' : Cs ≤ Cs' := le_max_left _ _
  set c0 : ℝ := 1312 + 400 * Cs' ^ 2 with hc0
  have hc0400 : 400 * Cs' ^ 2 + 912 ≤ c0 := by rw [hc0]; linarith
  set Cbig : ℝ := 4000 * ((d : ℝ) * A) ^ 2 * c0 + 2500 * Kt * Cs' ^ 4 + 3 with hCbig
  set e : ℝ := ((2 * j : ℕ) : ℝ) - (d : ℝ) + u with he
  have he' : e = (2 * j : ℝ) - d + u := by rw [he]; push_cast; ring
  have he0 : 0 ≤ e := by rw [he']; nlinarith
  set Cb : ℝ := (10000 * ((d : ℝ) * A) ^ 2) ^ (2 * j) * Ct * 2 ^ (2 * j) * 2 ^ (2 * j + 1) *
    ((d : ℝ) * A) ^ (2 * j) * Ce * (2 : ℝ) ^ e with hCb
  have hCb0 : 0 < Cb := by positivity
  obtain ⟨ℓ0, hℓ0⟩ := hb1 Cb (6 * j) hCb0
  obtain ⟨ℓ2, -, hℓ2⟩ := fam_mult_ev (4 * Cs) (1 + τ) A (by linarith)
  obtain ⟨ℓ3, -, hℓ3⟩ := fam_mult_ev (Cbig + 1) (10 + 8 * τ) (A * d) (by linarith)
  obtain ⟨N1, hN1⟩ := fam_mult_logM (A * d)
  set ℓ1 := max (max (max 2 (m0 : ℝ)) ℓ0) (max ℓ2 ℓ3) with hℓ1def
  refine ⟨κ, 1, max (max N1 X0) (max 2 ⌈Real.exp ℓ1⌉₊), hκ, one_pos, ?_⟩
  intro M hM hMe
  have hMN1 : N1 ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
  have hMX0 : X0 ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM
  have hM2 : 2 ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM
  have hMexp : ⌈Real.exp ℓ1⌉₊ ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM
  have hMr : (2 : ℝ) ≤ M := by exact_mod_cast hM2
  set ℓ := Real.log (3 * (M : ℝ)) with hℓdef
  have hℓ1 : ℓ1 ≤ ℓ := by
    rw [hℓdef, Real.le_log_iff_exp_le (by positivity)]
    have := Nat.ceil_le.1 hMexp
    linarith
  have hℓge2 : 2 ≤ ℓ := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hℓ1
  have hℓge1 : 1 ≤ ℓ := by linarith
  have hℓm0 : (m0 : ℝ) ≤ ℓ := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hℓ1
  have hℓℓ0 : ℓ0 ≤ ℓ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hℓ1
  have hℓℓ2 : ℓ2 ≤ ℓ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hℓ1
  have hℓℓ3 : ℓ3 ≤ ℓ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hℓ1
  have hℓpos : 0 < ℓ := by linarith
  set Y := ℓ ^ A with hYdef
  set t := ℓ ^ τ with htdef
  have ht1 : 1 ≤ t := Real.one_le_rpow hℓge1 hτ
  have hYpos : 0 < Y := Real.rpow_pos_of_pos hℓpos A
  have hYd : Y ^ d = ℓ ^ (A * d) := by
    rw [hYdef, ← Real.rpow_natCast, ← Real.rpow_mul hℓpos.le]
  have hYge : 4 * Cs * (ℓ * t) ≤ Y := by
    have h := hℓ2 ℓ hℓℓ2
    rw [Real.rpow_add hℓpos, Real.rpow_one] at h
    linarith
  have hYℓ : ℓ ≤ Y := by
    have h := Real.rpow_le_rpow_of_exponent_le hℓge1 (show (1 : ℝ) ≤ A by linarith)
    rwa [Real.rpow_one] at h
  have hZ : (Cbig + 1) * (ℓ ^ 10 * t ^ 8) ≤ Y ^ d := by
    have h := hℓ3 ℓ hℓℓ3
    rw [hYd]
    have e1 : ℓ ^ ((10 : ℝ) + 8 * τ) = ℓ ^ 10 * t ^ 8 := by
      rw [Real.rpow_add hℓpos, show (8 : ℝ) * τ = τ * ((8 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_mul_natCast hℓpos.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [e1] at h
    exact h
  have hZM : Y ^ d ≤ (M : ℝ) := by rw [hYd]; exact hN1 M hMN1
  have hp10 : 1 ≤ ℓ ^ 10 * t ^ 8 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hℓge1) (one_le_pow₀ ht1)
  have hp8 : 1 ≤ ℓ ^ 8 * t ^ 8 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hℓge1) (one_le_pow₀ ht1)
  have hp810 : ℓ ^ 8 * t ^ 8 ≤ ℓ ^ 10 * t ^ 8 := by
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hℓge1 (by norm_num)) (by positivity)
  have hc01 : 1 ≤ c0 := by have := sq_nonneg Cs'; linarith
  have hKt0 : 0 < Kt := hKt
  set N0 := ⌊Y ^ d⌋₊ with hN0def
  have hN0le : (N0 : ℝ) ≤ Y ^ d := Nat.floor_le (by positivity)
  have hN0gt : Y ^ d < N0 + 1 := Nat.lt_floor_add_one _
  have hN0big : Cbig * (ℓ ^ 10 * t ^ 8) ≤ N0 := by
    have h1 : (Cbig + 1) * (ℓ ^ 10 * t ^ 8) = Cbig * (ℓ ^ 10 * t ^ 8) + ℓ ^ 10 * t ^ 8 := by ring
    linarith
  have hCbig3 : 3 ≤ Cbig := by
    have h1 : 0 ≤ 4000 * ((d : ℝ) * A) ^ 2 * c0 := by positivity
    have h2 : 0 ≤ 2500 * Kt * Cs' ^ 4 := by positivity
    rw [hCbig]; linarith
  have hN03 : (3 : ℝ) ≤ N0 := by
    have h1 : Cbig ≤ Cbig * (ℓ ^ 10 * t ^ 8) := le_mul_of_one_le_right (by linarith) hp10
    linarith
  have hN0pos : (0 : ℝ) < N0 := by linarith
  have hN0M : (N0 : ℝ) ≤ M := le_trans hN0le hZM
  set L := Real.log (N0 : ℝ) with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hN0pos]
    linarith [Real.exp_one_lt_d9]
  have hlogℓ0 : 0 ≤ Real.log ℓ := Real.log_nonneg hℓge1
  have hlogℓ : Real.log ℓ ≤ ℓ := by linarith [Real.log_le_sub_one_of_pos hℓpos]
  have hLle : L ≤ (d : ℝ) * A * Real.log ℓ := by
    have h1 : L ≤ Real.log (Y ^ d) := Real.log_le_log hN0pos hN0le
    rw [Real.log_pow, hYdef, Real.log_rpow hℓpos] at h1
    linarith
  have hdA0 : 0 < (d : ℝ) * A := by positivity
  have hL2 : L ^ 2 ≤ ((d : ℝ) * A) ^ 2 * ℓ ^ 2 := by
    have h1 : L ≤ (d : ℝ) * A * ℓ := le_trans hLle (by gcongr)
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) h1 2
  set x := (N0 : ℝ) / (2000 * L ^ 2) with hxdef
  have hL2pos : 0 < 2000 * L ^ 2 := by positivity
  have hxbig : 2 * c0 * (ℓ ^ 8 * t ^ 8) ≤ x := by
    rw [hxdef, le_div_iff₀ hL2pos]
    have h1 : 2 * c0 * (ℓ ^ 8 * t ^ 8) * (2000 * L ^ 2) ≤
        2 * c0 * (ℓ ^ 8 * t ^ 8) * (2000 * (((d : ℝ) * A) ^ 2 * ℓ ^ 2)) := by gcongr
    have h2 : 2 * c0 * (ℓ ^ 8 * t ^ 8) * (2000 * (((d : ℝ) * A) ^ 2 * ℓ ^ 2)) =
        4000 * ((d : ℝ) * A) ^ 2 * c0 * (ℓ ^ 10 * t ^ 8) := by ring
    have h3 : 4000 * ((d : ℝ) * A) ^ 2 * c0 * (ℓ ^ 10 * t ^ 8) ≤ Cbig * (ℓ ^ 10 * t ^ 8) := by
      have h4 : (0 : ℝ) ≤ 2500 * Kt * Cs' ^ 4 := by positivity
      exact mul_le_mul_of_nonneg_right (by rw [hCbig]; linarith) (by positivity)
    linarith
  have hc0p8 : 1 ≤ c0 * (ℓ ^ 8 * t ^ 8) := one_le_mul_of_one_le_of_one_le hc01 hp8
  have hx2 : 2 ≤ x := by linarith
  set H := ⌊x⌋₊ with hHdef
  have hHle : (H : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hHgt : x < H + 1 := Nat.lt_floor_add_one _
  have hHge : c0 * (ℓ ^ 8 * t ^ 8) ≤ H := by linarith
  have hHgex : x / 2 ≤ H := by linarith
  have hH400r : (400 : ℝ) ≤ H := by
    have h1 : c0 ≤ c0 * (ℓ ^ 8 * t ^ 8) := le_mul_of_one_le_right (by linarith) hp8
    have h2 := sq_nonneg Cs'
    linarith
  have hH400 : 400 ≤ H := by exact_mod_cast hH400r
  have hH1 : 1 ≤ H := by omega
  have hHpos : (0 : ℝ) < H := by linarith
  have hxN0 : x ≤ N0 := by
    have h1 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
    rw [hxdef]; exact div_le_self hN0pos.le (by linarith)
  have hHN0 : (H : ℝ) ≤ N0 := le_trans hHle hxN0
  have hlogH0 : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by linarith)
  have hlogHL : Real.log (H : ℝ) ≤ L := Real.log_le_log hHpos hHN0
  have hHcore : 2000 * (H : ℝ) * Real.log (H : ℝ) ^ 2 ≤ N0 := by
    have h1 : (H : ℝ) * (2000 * L ^ 2) ≤ N0 := (le_div_iff₀ hL2pos).1 hHle
    have h2 : Real.log (H : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlogH0 hlogHL 2
    have h3 : 2000 * (H : ℝ) * Real.log (H : ℝ) ^ 2 ≤ 2000 * (H : ℝ) * L ^ 2 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  set W := (N0 + 1) / (2 * H) + 1 with hWdef
  have hW : (W : ℝ) ≤ 5000 * (((d : ℝ) * A) ^ 2 * Real.log ℓ ^ 2) := by
    have h1 : (((N0 + 1) / (2 * H) : ℕ) : ℝ) ≤ ((N0 + 1 : ℕ) : ℝ) / ((2 * H : ℕ) : ℝ) :=
      Nat.cast_div_le
    have h2 : ((N0 + 1 : ℕ) : ℝ) / ((2 * H : ℕ) : ℝ) ≤ 4000 * L ^ 2 := by
      push_cast
      rw [div_le_iff₀ (by positivity)]
      have h3 : x * (2000 * L ^ 2) = N0 := by rw [hxdef]; field_simp
      have h6 : 4000 * L ^ 2 * x ≤ 4000 * L ^ 2 * (2 * H) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have h4 : L ^ 2 ≤ ((d : ℝ) * A) ^ 2 * Real.log ℓ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) hLle 2
    have h5 : (W : ℝ) = (((N0 + 1) / (2 * H) : ℕ) : ℝ) + 1 := by rw [hWdef]; push_cast; ring
    have h7 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
    linarith
  have hW1 : (1 : ℝ) ≤ W := by rw [hWdef]; push_cast; linarith [(Nat.cast_nonneg _ : (0:ℝ) ≤ (((N0 + 1) / (2 * H) : ℕ) : ℝ))]
  have hℓt1 : 1 ≤ ℓ * t := one_le_mul_of_one_le_of_one_le hℓge1 ht1
  set Q0 := ⌈4 * Cs * (ℓ * t)⌉₊ with hQ0def
  have hQ0ge : 4 * Cs * (ℓ * t) ≤ Q0 := Nat.le_ceil _
  have hQ0lt : (Q0 : ℝ) < 4 * Cs * (ℓ * t) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hQ0pos : (0 : ℝ) < Q0 := lt_of_lt_of_le (by positivity) hQ0ge
  have hQ5 : (Q0 : ℝ) ≤ 5 * Cs' * (ℓ * t) := by
    have h1 : 4 * Cs * (ℓ * t) ≤ 4 * Cs' * (ℓ * t) := by gcongr
    have h2 : 1 ≤ Cs' * (ℓ * t) := one_le_mul_of_one_le_of_one_le hCs'1 hℓt1
    linarith
  have hQ0 : (0 : ℝ) ≤ Q0 := hQ0pos.le
  have hQ0H : 16 * Q0 ^ 2 ≤ H := by
    have h1 : (Q0 : ℝ) ^ 2 ≤ (5 * Cs' * (ℓ * t)) ^ 2 := pow_le_pow_left₀ hQ0 hQ5 2
    have h2 : (ℓ * t) ^ 2 ≤ ℓ ^ 8 * t ^ 8 := by
      rw [← mul_pow]; exact pow_le_pow_right₀ hℓt1 (by norm_num)
    have h3 : (5 * Cs' * (ℓ * t)) ^ 2 = 25 * Cs' ^ 2 * (ℓ * t) ^ 2 := by ring
    have h4 : 400 * Cs' ^ 2 * (ℓ * t) ^ 2 ≤ 400 * Cs' ^ 2 * (ℓ ^ 8 * t ^ 8) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h5 : 400 * Cs' ^ 2 * (ℓ ^ 8 * t ^ 8) ≤ c0 * (ℓ ^ 8 * t ^ 8) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h6 : ((16 * Q0 ^ 2 : ℕ) : ℝ) ≤ H := by push_cast; linarith
    exact_mod_cast h6
  -- REPAIR: the Farey level must satisfy H <= 64 Q^4 (hs_sup); take Q = max Q0 (H^(1/4) + 1)
  have hH4096 : 4096 ≤ H := by
    have h1 : (256 : ℝ) ≤ ℓ ^ 8 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hℓge2 8
      norm_num at this ⊢; linarith
    have h2 : (1 : ℝ) ≤ t ^ 8 := one_le_pow₀ ht1
    have h3 : (256 : ℝ) ≤ ℓ ^ 8 * t ^ 8 := by nlinarith only [h1, h2]
    have h5 : (912 : ℝ) ≤ c0 := by nlinarith only [hc0400, sq_nonneg Cs']
    have h4 : (4096 : ℝ) ≤ H := by nlinarith only [hHge, h3, h5]
    exact_mod_cast h4
  set rH := Nat.sqrt H with hrH
  set s4 := Nat.sqrt rH with hs4
  have hr64 : 64 ≤ rH := Nat.le_sqrt.2 (by omega)
  have hrr : rH * rH ≤ H := Nat.sqrt_le H
  have hss : s4 * s4 ≤ rH := Nat.sqrt_le rH
  have hs41 : 1 ≤ s4 := Nat.le_sqrt.2 (by omega)
  have hrlt : H < (rH + 1) * (rH + 1) := Nat.lt_succ_sqrt H
  have hslt : rH < (s4 + 1) * (s4 + 1) := Nat.lt_succ_sqrt rH
  set Q := max Q0 (s4 + 1) with hQdef
  have hQge : 4 * Cs * (ℓ * t) ≤ Q := le_trans hQ0ge (by exact_mod_cast le_max_left Q0 (s4 + 1))
  have hQpos : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQge
  have hQ1 : 1 ≤ Q := le_trans (by omega) (le_max_right Q0 (s4 + 1))
  have hs4Q : s4 + 1 ≤ Q := le_max_right Q0 (s4 + 1)
  have hs4b : (s4 + 1) ^ 4 ≤ 16 * H := by
    have e1 : s4 + 1 ≤ 2 * s4 := by omega
    have e2 : (s4 + 1) ^ 4 ≤ (2 * s4) ^ 4 := Nat.pow_le_pow_left e1 4
    have e3 : (2 * s4) ^ 4 = 16 * ((s4 * s4) * (s4 * s4)) := by ring
    have e4 : (s4 * s4) * (s4 * s4) ≤ rH * rH := Nat.mul_le_mul hss hss
    calc (s4 + 1) ^ 4 ≤ (2 * s4) ^ 4 := e2
      _ = 16 * ((s4 * s4) * (s4 * s4)) := e3
      _ ≤ 16 * (rH * rH) := Nat.mul_le_mul_left 16 e4
      _ ≤ 16 * H := Nat.mul_le_mul_left 16 hrr
  have hQH : 16 * Q ^ 2 ≤ H := by
    rcases le_total Q0 (s4 + 1) with h | h
    · rw [hQdef, max_eq_right h]
      have e1 : s4 + 1 ≤ 2 * s4 := by omega
      have e2 : (s4 + 1) ^ 2 ≤ (2 * s4) ^ 2 := Nat.pow_le_pow_left e1 2
      have e3 : (2 * s4) ^ 2 = 4 * (s4 * s4) := by ring
      have e5 : 64 * rH ≤ rH * rH := Nat.mul_le_mul_right rH hr64
      calc 16 * (s4 + 1) ^ 2 ≤ 16 * (2 * s4) ^ 2 := Nat.mul_le_mul_left 16 e2
        _ = 64 * (s4 * s4) := by rw [e3]; ring
        _ ≤ 64 * rH := Nat.mul_le_mul_left 64 hss
        _ ≤ rH * rH := e5
        _ ≤ H := hrr
    · rw [hQdef, max_eq_left h]; exact hQ0H
  have h64Q : (H : ℝ) ≤ 64 * (Q : ℝ) ^ 4 := by
    have e1 : rH + 1 ≤ (s4 + 1) * (s4 + 1) := hslt
    have e2 : (rH + 1) * (rH + 1) ≤ ((s4 + 1) * (s4 + 1)) * ((s4 + 1) * (s4 + 1)) := Nat.mul_le_mul e1 e1
    have e3 : ((s4 + 1) * (s4 + 1)) * ((s4 + 1) * (s4 + 1)) = (s4 + 1) ^ 4 := by ring
    have e4 : (s4 + 1) ^ 4 ≤ Q ^ 4 := Nat.pow_le_pow_left hs4Q 4
    have e5 : H ≤ Q ^ 4 := by omega
    have e6 : (H : ℝ) ≤ (Q : ℝ) ^ 4 := by exact_mod_cast e5
    have e7 : (0 : ℝ) ≤ (Q : ℝ) ^ 4 := by positivity
    linarith only [e6, e7]
  have hQ4 : (Q : ℝ) ^ 4 ≤ (5 * Cs' * (ℓ * t)) ^ 4 + 16 * (H : ℝ) := by
    rcases le_total Q0 (s4 + 1) with h | h
    · rw [hQdef, max_eq_right h]
      have e1 : (((s4 + 1) ^ 4 : ℕ) : ℝ) ≤ ((16 * H : ℕ) : ℝ) := by exact_mod_cast hs4b
      have e2 : (0 : ℝ) ≤ (5 * Cs' * (ℓ * t)) ^ 4 := by positivity
      push_cast at e1 ⊢
      linarith only [e1, e2]
    · rw [hQdef, max_eq_left h]
      have e1 : (Q0 : ℝ) ^ 4 ≤ (5 * Cs' * (ℓ * t)) ^ 4 := pow_le_pow_left₀ hQ0 hQ5 4
      have e2 : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg _
      linarith only [e1, e2]
  have htpos : 0 < t := by linarith
  set ϑ : ℝ := 1 / (2 * t) with hϑdef
  have hϑ0 : 0 < ϑ := by positivity
  have hϑ1 : ϑ ≤ 1 := by
    rw [hϑdef, div_le_one (by positivity)]; linarith
  have hℓτ : ℓ ^ (-τ) = 2 * ϑ := by
    rw [Real.rpow_neg hℓpos.le, ← htdef, hϑdef]; field_simp
  have hϑH : (H : ℝ) ^ (-(1 / 8 : ℝ)) ≤ ϑ := by
    have h2t : (2 * t) ^ 8 ≤ (H : ℝ) := by
      have h1 : (2 * t) ^ 8 = 256 * t ^ 8 := by ring
      have h2 : t ^ 8 ≤ ℓ ^ 8 * t ^ 8 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hℓge1)
      have h3 : 256 * (ℓ ^ 8 * t ^ 8) ≤ c0 * (ℓ ^ 8 * t ^ 8) :=
        mul_le_mul_of_nonneg_right (by have := sq_nonneg Cs'; linarith) (by positivity)
      linarith
    set p := (H : ℝ) ^ (1 / 8 : ℝ) with hpdef
    have hp0 : 0 < p := Real.rpow_pos_of_pos hHpos _
    have hp8 : p ^ 8 = (H : ℝ) := by
      rw [hpdef, show (1 / 8 : ℝ) = ((8 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.rpow_inv_natCast_pow hHpos.le (by norm_num)
    have h2tp : 2 * t ≤ p := by
      rcases le_or_gt (2 * t) p with hc | hc
      · exact hc
      exfalso
      have := pow_lt_pow_left₀ hc hp0.le (by norm_num : (8 : ℕ) ≠ 0)
      linarith
    rw [Real.rpow_neg hHpos.le, ← hpdef, hϑdef, one_div]
    exact inv_anti₀ (by positivity) h2tp
  set m := Nat.floor ((2 : ℝ) ^ (1 / (d : ℝ)) * Y) with hmdef
  have h2d1 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / (d : ℝ)) := Real.one_le_rpow (by norm_num) (by positivity)
  have h2d2 : (2 : ℝ) ^ (1 / (d : ℝ)) ≤ 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
      (show 1 / (d : ℝ) ≤ 1 by rw [div_le_one (by linarith)]; linarith)
    rwa [Real.rpow_one] at h
  have hm0 : m0 ≤ m := by
    rw [hmdef]; apply Nat.le_floor
    have h1 : Y ≤ (2 : ℝ) ^ (1 / (d : ℝ)) * Y := le_mul_of_one_le_left hYpos.le h2d1
    linarith
  have hmY : (m : ℝ) ≤ 2 * Y := by
    have h1 : (m : ℝ) ≤ (2 : ℝ) ^ (1 / (d : ℝ)) * Y := Nat.floor_le (by positivity)
    have h2 : (2 : ℝ) ^ (1 / (d : ℝ)) * Y ≤ 2 * Y := mul_le_mul_of_nonneg_right h2d2 hYpos.le
    linarith
  have hme : (m : ℝ) ^ e ≤ (2 : ℝ) ^ e * Y ^ e := by
    rw [← Real.mul_rpow (by norm_num) hYpos.le]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hmY he0
  have hsqH : Real.sqrt (H : ℝ) ≤ Y ^ ((d : ℝ) / 2) := by
    have h1 : (H : ℝ) ≤ Y ^ d := le_trans hHN0 hN0le
    have h2 : Real.sqrt (H : ℝ) ≤ Real.sqrt (Y ^ d) := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_eq_rpow (Y ^ d), ← Real.rpow_natCast, ← Real.rpow_mul hYpos.le] at h2
    rw [show (d : ℝ) / 2 = (d : ℝ) * (1 / 2) by ring]
    exact h2
  have hlogM : Real.log ((M : ℝ) + 2) ≤ ℓ := by
    have h1 : (0 : ℝ) < (M : ℝ) + 2 := by linarith
    have h2 : (M : ℝ) + 2 ≤ 3 * (M : ℝ) := by linarith
    exact Real.log_le_log h1 h2
  have hsingb : ∀ r : ℕ, Y ≤ (r : ℝ) → Cs * Real.log ((M : ℝ) + 2) * (1 / (Q : ℝ) + 1 / (r : ℝ)) ≤ ϑ := by
    intro r hr
    have hq4 : 0 < 4 * Cs * (ℓ * t) := by positivity
    have h1 : 1 / (Q : ℝ) ≤ 1 / (4 * Cs * (ℓ * t)) := one_div_le_one_div_of_le hq4 hQge
    have h2 : 1 / (r : ℝ) ≤ 1 / (4 * Cs * (ℓ * t)) := one_div_le_one_div_of_le hq4 (le_trans hYge hr)
    have h3 : Cs * Real.log ((M : ℝ) + 2) ≤ Cs * ℓ := mul_le_mul_of_nonneg_left hlogM hCs.le
    have h4 : 0 ≤ Real.log ((M : ℝ) + 2) := Real.log_nonneg (by linarith)
    calc Cs * Real.log ((M : ℝ) + 2) * (1 / (Q : ℝ) + 1 / (r : ℝ))
        ≤ Cs * ℓ * (1 / (4 * Cs * (ℓ * t)) + 1 / (4 * Cs * (ℓ * t))) := by
          gcongr
      _ = ϑ := by rw [hϑdef]; field_simp; ring
  obtain ⟨Bs, hBs⟩ : ∃ Bs : ℕ → ℝ → Finset ℕ, ∀ i σ, Bs i σ = (prsSet d Y).filter (fun r : ℕ =>
      |(r : ℤ) ^ d - ((N0 + (2 * i + 1) * H : ℕ) : ℤ)| ≤ (H : ℤ) ∧
      ((M * r ^ d : ℕ) : ℝ) * (2 * ϑ) <
        σ * (KcSq.kR (M * r ^ d) - ((M * r ^ d : ℕ) : ℝ) * KcSq.kS (M * r ^ d))) :=
    ⟨_, fun _ _ => rfl⟩
  have piece : ∀ i, i < W → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      2 * (W : ℝ) * ((Bs i σ).card : ℝ) ≤ Y ^ (1 - κ) := by
    intro i hi σ hσ
    obtain ⟨K, hK⟩ : ∃ K, K = N0 + (2 * i + 1) * H := ⟨_, rfl⟩
    have h2Hi : i * (2 * H) ≤ N0 + 1 :=
      le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.div_mul_le_self _ _)
    have h2Hir : (i : ℝ) * (2 * H) ≤ N0 + 1 := by exact_mod_cast h2Hi
    have hKr : (K : ℝ) = N0 + (2 * i + 1) * H := by rw [hK]; push_cast; ring
    have hiH : 0 ≤ (i : ℝ) * H := by positivity
    have hKlo : (N0 : ℝ) ≤ K := by rw [hKr]; linarith
    have hKhi : (K : ℝ) ≤ 4 * N0 := by rw [hKr]; linarith
    have hKpos : (0 : ℝ) < K := by linarith
    obtain ⟨a, ha⟩ : ∃ a, a = M * K := ⟨_, rfl⟩
    have hae : Even a := ha ▸ hMe.mul_right K
    obtain ⟨b, hb⟩ := hae
    obtain ⟨X, hX⟩ : ∃ X, X = 3 * a / 2 := ⟨_, rfl⟩
    have hX2 : 2 * X = 3 * a := by omega
    have har : (a : ℝ) = M * K := by rw [ha]; push_cast; ring
    have hXr : (X : ℝ) = 3 * M * K / 2 := by
      have h : ((2 * X : ℕ) : ℝ) = ((3 * a : ℕ) : ℝ) := by rw [hX2]
      push_cast at h
      rw [har] at h
      linarith
    have hM0 : (0 : ℝ) ≤ M := by positivity
    have hMK : (M : ℝ) * N0 ≤ M * K := mul_le_mul_of_nonneg_left hKlo hM0
    have hMK0 : (0 : ℝ) ≤ M * K := by positivity
    have hMN0X : (M : ℝ) * N0 ≤ X := by rw [hXr]; linarith
    have hXle : (X : ℝ) ≤ (3 * M) ^ 2 := by
      have h1 : (M : ℝ) * K ≤ M * (4 * N0) := mul_le_mul_of_nonneg_left hKhi hM0
      have h2 : (M : ℝ) * N0 ≤ M * M := mul_le_mul_of_nonneg_left hN0M hM0
      have h3 : ((3 : ℝ) * M) ^ 2 = 9 * (M * M) := by ring
      rw [hXr, h3]; linarith
    have hMN0 : (M : ℝ) ≤ M * N0 := le_mul_of_one_le_right hM0 (by linarith)
    have hX1 : (1 : ℝ) ≤ X := by linarith
    have hXpos : (0 : ℝ) < X := by linarith
    have hlogX : Real.log (X : ℝ) ≤ 2 * ℓ := by
      have h := Real.log_le_log hXpos hXle
      rw [Real.log_pow, ← hℓdef] at h
      push_cast at h
      linarith
    have hlogX0 : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
    have hX0X : X0 ≤ X := by
      have h : ((M : ℕ) : ℝ) ≤ ((X : ℕ) : ℝ) := by linarith
      have h' : M ≤ X := by exact_mod_cast h
      omega
    have hBsub : Bs i σ ⊆ Finset.Icc 1 m := by
      intro r hr
      rw [hBs] at hr
      have h1 := (Finset.mem_filter.1 hr).1
      unfold prsSet at h1
      exact (Finset.mem_filter.1 h1).1
    have hEn := hE m hm0 (Bs i σ) 1 (K : ℤ) hBsub (Or.inl rfl)
    have hinj : Function.Injective (fun r : ℕ => (1 : ℤ) * (r : ℤ) ^ d - ((K : ℕ) : ℤ)) := by
      intro r1 r2 h
      simp only at h
      have h1 : (r1 : ℤ) ^ d = (r2 : ℤ) ^ d := by linarith
      have h2 : r1 ^ d = r2 ^ d := by exact_mod_cast h1
      exact Nat.pow_left_injective (by omega) h2
    have hDcard : ((Bs i σ).image (fun r : ℕ => (1 : ℤ) * (r : ℤ) ^ d - ((K : ℕ) : ℤ))).card =
        (Bs i σ).card := Finset.card_image_of_injective _ hinj
    have hDrange : ∀ k ∈ (Bs i σ).image (fun r : ℕ => (1 : ℤ) * (r : ℤ) ^ d - ((K : ℕ) : ℤ)),
        -(H : ℤ) ≤ k ∧ k ≤ (H : ℤ) := by
      intro k hk
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hk
      rw [hBs] at hr
      have h1 := (Finset.mem_filter.1 hr).2.1
      rw [← hK] at h1
      have h2 := abs_le.1 h1
      constructor <;> linarith [h2.1, h2.2]
    have hDdev : ∀ k ∈ (Bs i σ).image (fun r : ℕ => (1 : ℤ) * (r : ℤ) ^ d - ((K : ℕ) : ℤ)),
        ϑ * (((a : ℤ) + (M : ℤ) * k : ℤ) : ℝ) <
          σ * (KcSq.kR ((a : ℤ) + (M : ℤ) * k).toNat -
            (((a : ℤ) + (M : ℤ) * k : ℤ) : ℝ) * Strunc M Q ((a : ℤ) + (M : ℤ) * k).toNat) := by
      intro k hk
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hk
      have e1 : (a : ℤ) + (M : ℤ) * ((1 : ℤ) * (r : ℤ) ^ d - ((K : ℕ) : ℤ)) =
          ((M * r ^ d : ℕ) : ℤ) := by rw [ha]; push_cast; ring
      rw [e1, Int.toNat_natCast, Int.cast_natCast]
      rw [hBs] at hr
      obtain ⟨hrP, -, hrbad⟩ := Finset.mem_filter.1 hr
      have hrP' := hrP
      unfold prsSet at hrP'
      obtain ⟨-, hrY, -, hrprime⟩ := Finset.mem_filter.1 hrP'
      have hst := le_trans (hsing M Q r d hM2 hMe hQ1 hrprime (by omega)) (hsingb r hrY)
      exact fam_mult_sign hσ (Nat.cast_nonneg _) hrbad hst
    have hc1 : 2000 * (M : ℝ) * H * Real.log (H : ℝ) ^ 2 ≤ X := by
      have h1 := mul_le_mul_of_nonneg_left hHcore hM0
      have h2 : 2000 * (M : ℝ) * H * Real.log (H : ℝ) ^ 2 = M * (2000 * H * Real.log (H : ℝ) ^ 2) := by
        ring
      linarith
    have hc2 : Real.log (X : ℝ) ^ 8 ≤ H := by
      have h1 : Real.log (X : ℝ) ^ 8 ≤ (2 * ℓ) ^ 8 := pow_le_pow_left₀ hlogX0 hlogX 8
      have h2 : (2 * ℓ) ^ 8 = 256 * ℓ ^ 8 := by ring
      have h3 : ℓ ^ 8 ≤ ℓ ^ 8 * t ^ 8 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht1)
      have h4 : 256 * (ℓ ^ 8 * t ^ 8) ≤ c0 * (ℓ ^ 8 * t ^ 8) :=
        mul_le_mul_of_nonneg_right (by have := sq_nonneg Cs'; linarith) (by positivity)
      linarith
    have hc3 : (H : ℝ) ^ 2 ≤ X := by
      have h1 : (H : ℝ) * H ≤ N0 * M := mul_le_mul hHN0 (le_trans hHN0 hN0M) hHpos.le hN0pos.le
      have h2 : (H : ℝ) ^ 2 = H * H := by ring
      have h3 : (N0 : ℝ) * M = M * N0 := by ring
      linarith
    have hmain : Kt * (M : ℝ) ^ 2 * (Q : ℝ) ^ 4 * Real.log (X : ℝ) ≤ ϑ * (X : ℝ) ^ 2 := by
      have g1 : ℓ ^ 5 * t ^ 5 ≤ ℓ ^ 10 * t ^ 8 :=
        mul_le_mul (pow_le_pow_right₀ hℓge1 (by norm_num)) (pow_le_pow_right₀ ht1 (by norm_num))
          (by positivity) (by positivity)
      have g1' : ℓ * t ≤ ℓ ^ 10 * t ^ 8 :=
        mul_le_mul (le_self_pow₀ hℓge1 (by norm_num)) (le_self_pow₀ ht1 (by norm_num))
          (by positivity) (by positivity)
      have g2 : 2500 * Kt * Cs' ^ 4 * (ℓ ^ 10 * t ^ 8) ≤ Cbig * (ℓ ^ 10 * t ^ 8) := by
        have h4 : (0 : ℝ) ≤ 4000 * ((d : ℝ) * A) ^ 2 * c0 := by positivity
        exact mul_le_mul_of_nonneg_right (by rw [hCbig]; linarith) (by positivity)
      have hCs4 : (1 : ℝ) ≤ Cs' ^ 4 := one_le_pow₀ hCs'1
      have GA : 2500 * Kt * Cs' ^ 4 * (ℓ ^ 5 * t ^ 5) ≤ (N0 : ℝ) := by
        have : 2500 * Kt * Cs' ^ 4 * (ℓ ^ 5 * t ^ 5) ≤ 2500 * Kt * Cs' ^ 4 * (ℓ ^ 10 * t ^ 8) :=
          mul_le_mul_of_nonneg_left g1 (by positivity)
        exact le_trans this (le_trans g2 hN0big)
      have GB : 128 * Kt * (ℓ * t) ≤ (N0 : ℝ) := by
        have h1 : 128 * Kt * (ℓ * t) ≤ 2500 * Kt * Cs' ^ 4 * (ℓ * t) := by
          have : 128 * Kt ≤ 2500 * Kt * Cs' ^ 4 := by nlinarith only [hCs4, hKt0]
          exact mul_le_mul_of_nonneg_right this (by positivity)
        have h2 : 2500 * Kt * Cs' ^ 4 * (ℓ * t) ≤ 2500 * Kt * Cs' ^ 4 * (ℓ ^ 10 * t ^ 8) :=
          mul_le_mul_of_nonneg_left g1' (by positivity)
        exact le_trans h1 (le_trans h2 (le_trans g2 hN0big))
      have hN0sq : 3 * (N0 : ℝ) ≤ (N0 : ℝ) ^ 2 := by nlinarith only [hN03]
      have L1 : Kt * (M : ℝ) ^ 2 * (Q : ℝ) ^ 4 * Real.log (X : ℝ) ≤
          Kt * (M : ℝ) ^ 2 * ((5 * Cs' * (ℓ * t)) ^ 4 + 16 * (H : ℝ)) * (2 * ℓ) := by
        have h5 : 0 ≤ Kt * (M : ℝ) ^ 2 := by positivity
        calc Kt * (M : ℝ) ^ 2 * (Q : ℝ) ^ 4 * Real.log (X : ℝ)
            ≤ Kt * (M : ℝ) ^ 2 * ((5 * Cs' * (ℓ * t)) ^ 4 + 16 * (H : ℝ)) * Real.log (X : ℝ) := by
              apply mul_le_mul_of_nonneg_right _ hlogX0
              exact mul_le_mul_of_nonneg_left hQ4 h5
          _ ≤ _ := mul_le_mul_of_nonneg_left hlogX (by positivity)
      have L2 : Kt * (M : ℝ) ^ 2 * ((5 * Cs' * (ℓ * t)) ^ 4 + 16 * (H : ℝ)) * (2 * ℓ) =
          (M : ℝ) ^ 2 * ((2500 * Kt * Cs' ^ 4 * (ℓ ^ 5 * t ^ 5)) / (2 * t) +
            (128 * Kt * (ℓ * t)) * (H : ℝ) / (4 * t)) := by
        field_simp
        ring
      have L3 : (2500 * Kt * Cs' ^ 4 * (ℓ ^ 5 * t ^ 5)) / (2 * t) +
          (128 * Kt * (ℓ * t)) * (H : ℝ) / (4 * t) ≤ (N0 : ℝ) ^ 2 / (2 * t) := by
        have h2 : (128 * Kt * (ℓ * t)) * (H : ℝ) ≤ (N0 : ℝ) ^ 2 := by
          rw [sq]; exact mul_le_mul GB hHN0 (by positivity) (by positivity)
        have e1 : (2500 * Kt * Cs' ^ 4 * (ℓ ^ 5 * t ^ 5)) / (2 * t) +
            (128 * Kt * (ℓ * t)) * (H : ℝ) / (4 * t) =
            (2 * (2500 * Kt * Cs' ^ 4 * (ℓ ^ 5 * t ^ 5)) + (128 * Kt * (ℓ * t)) * (H : ℝ)) / (4 * t) := by
          field_simp; ring
        have e2 : (N0 : ℝ) ^ 2 / (2 * t) = (2 * (N0 : ℝ) ^ 2) / (4 * t) := by field_simp; ring
        rw [e1, e2]
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith only [GA, h2, hN0sq, hN0pos]
      have L4 : (M : ℝ) ^ 2 * ((N0 : ℝ) ^ 2 / (2 * t)) = ϑ * ((M : ℝ) * N0) ^ 2 := by
        rw [hϑdef]; field_simp
      have L5 : ϑ * ((M : ℝ) * N0) ^ 2 ≤ ϑ * (X : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hMN0X 2) hϑ0.le
      have L6 : (M : ℝ) ^ 2 * ((2500 * Kt * Cs' ^ 4 * (ℓ ^ 5 * t ^ 5)) / (2 * t) +
            (128 * Kt * (ℓ * t)) * (H : ℝ) / (4 * t)) ≤ (M : ℝ) ^ 2 * ((N0 : ℝ) ^ 2 / (2 * t)) :=
        mul_le_mul_of_nonneg_left L3 (by positivity)
      linarith only [L1, L2, L6, L4, L5]
    have hT := hts X a M H Q ϑ σ _ hX0X (by omega) (by omega) ⟨b, hb⟩ hM2 hMe hH400 hc1 hc2 hc3 hQ1
      hQH h64Q hϑ0 hϑ1 hϑH hmain hσ hDrange hDdev
    rw [hDcard] at hT
    set c := ((Bs i σ).card : ℝ) with hcdef
    have hc0' : 0 ≤ c := Nat.cast_nonneg _
    have hlogH0' := hlogH0
    have hsqH0 : 0 ≤ Real.sqrt (H : ℝ) := Real.sqrt_nonneg _
    have hT2 : c ^ (2 * j) ≤ Ct * (1 / ϑ) ^ (2 * j) * Real.log (X : ℝ) ^ (2 * j + 1) *
        Real.log (H : ℝ) ^ (2 * j) * Real.sqrt (H : ℝ) * (Ce * (m : ℝ) ^ e) := by
      refine le_trans hT (mul_le_mul_of_nonneg_left hEn ?_)
      have : 0 ≤ (1 / ϑ) := by positivity
      positivity
    have hWb : 2 * (W : ℝ) ≤ 10000 * ((d : ℝ) * A) ^ 2 * Real.log ℓ ^ 2 := by linarith
    have hϑinv : 1 / ϑ = 2 * t := by rw [hϑdef]; field_simp
    have hlogHb : Real.log (H : ℝ) ≤ (d : ℝ) * A * Real.log ℓ := le_trans hlogHL hLle
    have hYe0 : 0 ≤ Y ^ e := by positivity
    have hYd0 : 0 ≤ Y ^ ((d : ℝ) / 2) := by positivity
    have hme0 : 0 ≤ (m : ℝ) ^ e := by positivity
    have hbig : (2 * (W : ℝ) * c) ^ (2 * j) ≤
        Cb * (t ^ (2 * j) * ℓ ^ (2 * j + 1)) * Real.log ℓ ^ (6 * j) * Y ^ ((d : ℝ) / 2) * Y ^ e := by
      calc (2 * (W : ℝ) * c) ^ (2 * j) = (2 * (W : ℝ)) ^ (2 * j) * c ^ (2 * j) := mul_pow _ _ _
        _ ≤ (2 * (W : ℝ)) ^ (2 * j) * (Ct * (1 / ϑ) ^ (2 * j) * Real.log (X : ℝ) ^ (2 * j + 1) *
            Real.log (H : ℝ) ^ (2 * j) * Real.sqrt (H : ℝ) * (Ce * (m : ℝ) ^ e)) :=
          mul_le_mul_of_nonneg_left hT2 (by positivity)
        _ ≤ (10000 * ((d : ℝ) * A) ^ 2 * Real.log ℓ ^ 2) ^ (2 * j) * (Ct * (2 * t) ^ (2 * j) *
            (2 * ℓ) ^ (2 * j + 1) * ((d : ℝ) * A * Real.log ℓ) ^ (2 * j) * Y ^ ((d : ℝ) / 2) *
            (Ce * ((2 : ℝ) ^ e * Y ^ e))) := by
          rw [hϑinv]
          gcongr
        _ = Cb * (t ^ (2 * j) * ℓ ^ (2 * j + 1)) * Real.log ℓ ^ (6 * j) * Y ^ ((d : ℝ) / 2) * Y ^ e := by
          rw [hCb]; ring
    have hex : ℓ ^ ((2 * j : ℝ) * τ + 2 * j + 1) = t ^ (2 * j) * ℓ ^ (2 * j + 1) := by
      rw [show (2 * j : ℝ) * τ + 2 * j + 1 = τ * ((2 * j : ℕ) : ℝ) + ((2 * j + 1 : ℕ) : ℝ) by
        push_cast; ring, Real.rpow_add hℓpos, Real.rpow_mul_natCast hℓpos.le, Real.rpow_natCast]
    have hbud := hℓ0 ℓ hℓℓ0
    rw [hex, ← he'] at hbud
    have hfin : (2 * (W : ℝ) * c) ^ (2 * j) ≤ (Y ^ (1 - κ)) ^ (2 * j) := le_trans hbig hbud
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega)).1 hfin
  have hsub : (prsSet d Y).filter (fun r : ℕ => devBad τ ℓ ((M : ℤ) * (r : ℤ) ^ d)) ⊆
      (Finset.range W).biUnion (fun i => Bs i 1 ∪ Bs i (-1)) := by
    intro r hr
    rw [Finset.mem_filter] at hr
    obtain ⟨hrP, hbad⟩ := hr
    have hrP' := hrP
    unfold prsSet at hrP'
    rw [Finset.mem_filter] at hrP'
    obtain ⟨-, hrY, hrY2, -⟩ := hrP'
    have hrd1 : Y ^ d ≤ (r : ℝ) ^ d := pow_le_pow_left₀ hYpos.le hrY d
    have hrd2 : (r : ℝ) ^ d ≤ 2 * Y ^ d := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg r) hrY2 d
      have h2 : ((2 : ℝ) ^ (1 / (d : ℝ))) ^ d = 2 := by
        rw [one_div]; exact Real.rpow_inv_natCast_pow (by norm_num) (by omega)
      rw [mul_pow, h2] at h
      exact h
    have ht1' : N0 ≤ r ^ d := by
      have h : (N0 : ℝ) ≤ ((r ^ d : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast h
    have ht2' : r ^ d ≤ 2 * N0 + 1 := by
      have h : ((r ^ d : ℕ) : ℝ) < ((2 * N0 + 2 : ℕ) : ℝ) := by push_cast; linarith
      have h' := Nat.cast_lt.1 h
      omega
    obtain ⟨i, hi, hwin⟩ := fam_mult_win N0 H (r ^ d) hH1 ht1' ht2'
    rw [Nat.cast_pow] at hwin
    rw [Finset.mem_biUnion]
    refine ⟨i, Finset.mem_range.2 hi, ?_⟩
    have hn : ((M : ℤ) * (r : ℤ) ^ d) = ((M * r ^ d : ℕ) : ℤ) := by push_cast; ring
    simp only [devBad] at hbad
    rw [hn, Int.toNat_natCast, Int.cast_natCast, hℓτ] at hbad
    rcases lt_abs.1 hbad with h | h
    · apply Finset.mem_union_left
      rw [hBs]
      exact Finset.mem_filter.2 ⟨hrP, hwin, by linarith⟩
    · apply Finset.mem_union_right
      rw [hBs]
      exact Finset.mem_filter.2 ⟨hrP, hwin, by linarith⟩
  have hWpos : (0 : ℝ) < W := by linarith
  calc (((prsSet d Y).filter (fun r : ℕ => devBad τ ℓ ((M : ℤ) * (r : ℤ) ^ d))).card : ℝ)
      ≤ (((Finset.range W).biUnion (fun i => Bs i 1 ∪ Bs i (-1))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ i ∈ Finset.range W, ((Bs i 1 ∪ Bs i (-1)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ i ∈ Finset.range W, (Y ^ (1 - κ) / W) := by
        apply Finset.sum_le_sum
        intro i hi
        have h1 := piece i (Finset.mem_range.1 hi) 1 (Or.inl rfl)
        have h2 := piece i (Finset.mem_range.1 hi) (-1) (Or.inr rfl)
        have h3 : ((Bs i 1 ∪ Bs i (-1)).card : ℝ) ≤ (Bs i 1).card + (Bs i (-1)).card := by
          exact_mod_cast Finset.card_union_le _ _
        rw [le_div_iff₀ hWpos]
        have h4 := mul_le_mul_of_nonneg_right h3 hWpos.le
        linarith
    _ = 1 * Y ^ (1 - κ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp


/-- Multiplicative family n = M r^d. -/
theorem fam_mult (d : ℕ) (hd : 3 ≤ d) (τ A : ℝ) (hτ : 0 ≤ τ)
    (hA : (4 * (PrimePowerShift.half d : ℝ) * (1 + τ) + 2) / (d : ℝ) < A) :
    ∃ (κ C : ℝ) (M0 : ℕ), 0 < κ ∧ 0 < C ∧ ∀ M : ℕ, M0 ≤ M → Even M →
      (((prsSet d (Real.log (3 * (M : ℝ)) ^ A)).filter (fun r : ℕ =>
          devBad τ (Real.log (3 * (M : ℝ))) ((M : ℤ) * (r : ℤ) ^ d))).card : ℝ) ≤
        C * (Real.log (3 * (M : ℝ)) ^ A) ^ (1 - κ) := by
  exact fam_mult_aux d hd τ A hτ hA

-- @@ main

theorem rpow_le_of_kappa {Y κ κ' : ℝ} (hY : 1 ≤ Y) (h : κ' ≤ κ) : Y ^ (1 - κ) ≤ Y ^ (1 - κ') :=
  Real.rpow_le_rpow_of_exponent_le hY (by linarith)

end KcHP

end

theorem Conjectures.Goldbach.KcDeviationHigherPowers : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let R := fun n : ℤ => ∑ p ∈ Finset.range (n.toNat+1), w p * w (n.toNat-p); let S := fun n : ℤ => 2 * C2 * ∏ p ∈ (n.toNat).primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∀ d : ℕ, 3 ≤ d → let jd := min (2 ^ (d - 1)) (d * (d + 1) / 2); ∀ (τ A : ℝ), 0 ≤ τ → (4 * (jd : ℝ) * (1 + τ) + 2) / (d : ℝ) < A → ∃ (κ C : ℝ) (M0 : ℕ), 0 < κ ∧ 0 < C ∧ ∀ M : ℕ, M0 ≤ M → Even M → let ell := Real.log (3 * (M : ℝ)); let Y := ell ^ A; let prs := (Finset.Icc 1 (Nat.floor ((2 : ℝ) ^ (1 / (d : ℝ)) * Y))).filter (fun r : ℕ => Y ≤ (r : ℝ) ∧ (r : ℝ) ≤ (2 : ℝ) ^ (1 / (d : ℝ)) * Y ∧ Nat.Prime r); ((prs.filter (fun r : ℕ => (let n1 : ℤ := (M : ℤ) * (r : ℤ) ^ d; |R n1 - (n1 : ℝ) * S n1| > (n1 : ℝ) * ell ^ (-τ)) ∨ (let n2 : ℤ := (M : ℤ) - 2 * (r : ℤ) ^ d; |R n2 - (n2 : ℝ) * S n2| > (n2 : ℝ) * ell ^ (-τ)) ∨ (let n3 : ℤ := (M : ℤ) + 2 * (r : ℤ) ^ d; |R n3 - (n3 : ℝ) * S n3| > (n3 : ℝ) * ell ^ (-τ)))).card : ℝ) ≤ C * Y ^ (1 - κ)) := by
  classical
  intro w twin C2 R S d hd jd τ A hτ hA
  have hj : jd = PrimePowerShift.half d := KcHP.jd_eq d hd
  rw [hj] at hA
  obtain ⟨κ1, C1, M1, hκ1, hC1, h1⟩ := KcHP.fam_mult d hd τ A hτ hA
  obtain ⟨κ2, C2', M2, hκ2, hC2, h2⟩ := KcHP.fam_shift d hd τ A hτ hA (-1) (Or.inr rfl)
  obtain ⟨κ3, C3, M3, hκ3, hC3, h3⟩ := KcHP.fam_shift d hd τ A hτ hA 1 (Or.inl rfl)
  refine ⟨min κ1 (min κ2 κ3), C1 + C2' + C3, max 1 (max M1 (max M2 M3)),
    lt_min hκ1 (lt_min hκ2 hκ3), by positivity, ?_⟩
  intro M hM hEven ell Y prs
  have hM1 : 1 ≤ M := le_trans (le_max_left _ _) hM
  have hMa : M1 ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM
  have hMb : M2 ≤ M := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hM
  have hMc : M3 ≤ M := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hM
  have hnum : 0 < 4 * (PrimePowerShift.half d : ℝ) * (1 + τ) + 2 := by positivity
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hA0 : 0 < A := lt_trans (div_pos hnum hd0) hA
  have hell : 1 ≤ ell := by
    have h3M : (3 : ℝ) ≤ 3 * (M : ℝ) := by
      have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      linarith
    show 1 ≤ Real.log (3 * (M : ℝ))
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hY1 : 1 ≤ Y := Real.one_le_rpow hell hA0.le
  set F1 := (KcHP.prsSet d (Real.log (3 * (M : ℝ)) ^ A)).filter (fun r : ℕ =>
    KcHP.devBad τ (Real.log (3 * (M : ℝ))) ((M : ℤ) * (r : ℤ) ^ d)) with hF1
  set F2 := (KcHP.prsSet d (Real.log (3 * (M : ℝ)) ^ A)).filter (fun r : ℕ =>
    KcHP.devBad τ (Real.log (3 * (M : ℝ))) ((M : ℤ) + (-1) * 2 * (r : ℤ) ^ d)) with hF2
  set F3 := (KcHP.prsSet d (Real.log (3 * (M : ℝ)) ^ A)).filter (fun r : ℕ =>
    KcHP.devBad τ (Real.log (3 * (M : ℝ))) ((M : ℤ) + 1 * 2 * (r : ℤ) ^ d)) with hF3
  have b1 := h1 M hMa hEven
  have b2 := h2 M hMb hEven
  have b3 := h3 M hMc hEven
  rw [← hF1] at b1
  rw [← hF2] at b2
  rw [← hF3] at b3
  have hsub : prs.filter (fun r : ℕ => (let n1 : ℤ := (M : ℤ) * (r : ℤ) ^ d;
      |R n1 - (n1 : ℝ) * S n1| > (n1 : ℝ) * ell ^ (-τ)) ∨
      (let n2 : ℤ := (M : ℤ) - 2 * (r : ℤ) ^ d; |R n2 - (n2 : ℝ) * S n2| > (n2 : ℝ) * ell ^ (-τ)) ∨
      (let n3 : ℤ := (M : ℤ) + 2 * (r : ℤ) ^ d; |R n3 - (n3 : ℝ) * S n3| > (n3 : ℝ) * ell ^ (-τ)))
      ⊆ F1 ∪ F2 ∪ F3 := by
    intro r hr
    rw [Finset.mem_filter] at hr
    obtain ⟨hrp, hbad⟩ := hr
    have hrp' : r ∈ KcHP.prsSet d (Real.log (3 * (M : ℝ)) ^ A) := by
      unfold KcHP.prsSet
      convert hrp using 2
    rcases hbad with hb | hb | hb
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hrp', hb⟩))
    · have e2 : (M : ℤ) + (-1) * 2 * (r : ℤ) ^ d = (M : ℤ) - 2 * (r : ℤ) ^ d := by ring
      refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hrp', ?_⟩))
      rw [e2]
      exact hb
    · have e3 : (M : ℤ) + 1 * 2 * (r : ℤ) ^ d = (M : ℤ) + 2 * (r : ℤ) ^ d := by ring
      refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hrp', ?_⟩)
      rw [e3]
      exact hb
  have hcard := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hcardR : ((prs.filter (fun r : ℕ => (let n1 : ℤ := (M : ℤ) * (r : ℤ) ^ d;
      |R n1 - (n1 : ℝ) * S n1| > (n1 : ℝ) * ell ^ (-τ)) ∨
      (let n2 : ℤ := (M : ℤ) - 2 * (r : ℤ) ^ d; |R n2 - (n2 : ℝ) * S n2| > (n2 : ℝ) * ell ^ (-τ)) ∨
      (let n3 : ℤ := (M : ℤ) + 2 * (r : ℤ) ^ d; |R n3 - (n3 : ℝ) * S n3| > (n3 : ℝ) * ell ^ (-τ)))).card : ℝ)
      ≤ (F1.card : ℝ) + F2.card + F3.card := by exact_mod_cast hcard
  have k1 : Y ^ (1 - κ1) ≤ Y ^ (1 - min κ1 (min κ2 κ3)) :=
    KcHP.rpow_le_of_kappa hY1 (min_le_left _ _)
  have k2 : Y ^ (1 - κ2) ≤ Y ^ (1 - min κ1 (min κ2 κ3)) :=
    KcHP.rpow_le_of_kappa hY1 ((min_le_right _ _).trans (min_le_left _ _))
  have k3 : Y ^ (1 - κ3) ≤ Y ^ (1 - min κ1 (min κ2 κ3)) :=
    KcHP.rpow_le_of_kappa hY1 ((min_le_right _ _).trans (min_le_right _ _))
  have hYdef : Y = Real.log (3 * (M : ℝ)) ^ A := rfl
  rw [← hYdef] at b1 b2 b3
  calc _ ≤ (F1.card : ℝ) + F2.card + F3.card := hcardR
    _ ≤ C1 * Y ^ (1 - κ1) + C2' * Y ^ (1 - κ2) + C3 * Y ^ (1 - κ3) := by linarith
    _ ≤ C1 * Y ^ (1 - min κ1 (min κ2 κ3)) + C2' * Y ^ (1 - min κ1 (min κ2 κ3)) +
          C3 * Y ^ (1 - min κ1 (min κ2 κ3)) := by
        gcongr
    _ = (C1 + C2' + C3) * Y ^ (1 - min κ1 (min κ2 κ3)) := by ring
