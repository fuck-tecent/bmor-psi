import Mathlib
import Conjectures.Goldbach.Voronoi1904DirichletDivisorOneThirdBound
import Conjectures.Goldbach.VanDerCorput1922SecondDerivativeExponentialSum

namespace DivisorApSelbergHooley
noncomputable section

open Finset
open scoped BigOperators Classical

/-! ### Phase and Trigonometric Helpers -/

private lemma norm_phase (x : ℝ) : ‖VoronoiDivisorProof.phase x‖ = 1 := by
  have heq : 2 * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [VoronoiDivisorProof.phase, heq, Complex.norm_exp_ofReal_mul_I]

private lemma phase_add (x y : ℝ) :
    VoronoiDivisorProof.phase (x + y) =
      VoronoiDivisorProof.phase x * VoronoiDivisorProof.phase y := by
  unfold VoronoiDivisorProof.phase
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma phase_int (k : ℤ) : VoronoiDivisorProof.phase (k : ℝ) = 1 := by
  have heq : 2 * Real.pi * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [VoronoiDivisorProof.phase, heq, Complex.exp_int_mul_two_pi_mul_I]

private lemma phase_eq_cos_add_sin (x : ℝ) :
    VoronoiDivisorProof.phase x =
      (Real.cos (2 * Real.pi * x) : ℂ) + (Real.sin (2 * Real.pi * x) : ℂ) * Complex.I := by
  have heq : 2 * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [VoronoiDivisorProof.phase, heq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma two_mul_le_sin_pi {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    2 * δ ≤ Real.sin (Real.pi * δ) := by
  have h := Real.mul_le_sin (x := Real.pi * δ)
    (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have heq : (2 / Real.pi) * (Real.pi * δ) = 2 * δ := by
    field_simp [Real.pi_ne_zero]
  linarith

private lemma norm_phase_sub_one (x : ℝ) :
    ‖VoronoiDivisorProof.phase x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  have hsub : VoronoiDivisorProof.phase x - 1 =
      ((Real.cos (2 * Real.pi * x) - 1 : ℝ) : ℂ) + (Real.sin (2 * Real.pi * x) : ℂ) * Complex.I := by
    rw [phase_eq_cos_add_sin]
    push_cast
    ring
  have hsq : ‖VoronoiDivisorProof.phase x - 1‖ ^ 2 = (2 * |Real.sin (Real.pi * x)|) ^ 2 := by
    rw [hsub, Complex.sq_norm, Complex.normSq_add_mul_I]
    have h2 : 2 * Real.pi * x = 2 * (Real.pi * x) := by ring
    rw [h2, Real.cos_two_mul, Real.sin_two_mul]
    have htrig := Real.sin_sq_add_cos_sq (Real.pi * x)
    rw [mul_pow 2 |Real.sin (Real.pi * x)|, sq_abs]
    nlinarith
  have hnn1 : 0 ≤ ‖VoronoiDivisorProof.phase x - 1‖ := norm_nonneg _
  have hnn2 : 0 ≤ 2 * |Real.sin (Real.pi * x)| := by positivity
  nlinarith

/-! ### 1. Geometric Exponential Sum Bound -/

theorem geom_phase_sum_le (L R q : ℕ) (hq : 2 ≤ q) (k : ℤ) (hk0 : k ≠ 0)
    (hk : 2 * |k| ≤ (q : ℤ)) :
    ‖∑ u ∈ Finset.Ioc L R, VoronoiDivisorProof.phase (-(k : ℝ) * (u : ℝ) / (q : ℝ))‖ ≤
      (q : ℝ) / (2 * |(k : ℝ)|) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hkpos : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk0)
  have hkR : 2 * |(k : ℝ)| ≤ (q : ℝ) := by exact_mod_cast hk
  by_cases hLR : L ≤ R
  · let θ : ℝ := -(k : ℝ) / (q : ℝ)
    have hθ_abs : |θ| = |(k : ℝ)| / (q : ℝ) := by
      dsimp [θ]
      rw [abs_div, abs_neg, abs_of_pos hqpos]
    have hθ0 : 0 < |θ| := by rw [hθ_abs]; positivity
    have hθ1 : |θ| ≤ 1 / 2 := by
      rw [hθ_abs, div_le_iff₀ hqpos]
      linarith
    have hsin_abs : |Real.sin (Real.pi * θ)| = Real.sin (Real.pi * |θ|) := by
      by_cases hneg : 0 ≤ θ
      · rw [abs_of_nonneg hneg, abs_of_nonneg]
        exact Real.sin_nonneg_of_nonneg_of_le_pi
          (mul_nonneg Real.pi_pos.le hneg)
          (by nlinarith [Real.pi_pos, abs_of_nonneg hneg])
      · have hneg' : θ < 0 := lt_of_not_ge hneg
        have habs : |θ| = -θ := abs_of_neg hneg'
        rw [show Real.pi * θ = -(Real.pi * |θ|) by rw [habs]; ring,
          Real.sin_neg, abs_neg, abs_of_nonneg]
        exact Real.sin_nonneg_of_nonneg_of_le_pi
          (mul_nonneg Real.pi_pos.le (abs_nonneg θ))
          (by nlinarith [Real.pi_pos])
    have hden : 4 * |θ| ≤ ‖VoronoiDivisorProof.phase θ - 1‖ := by
      rw [norm_phase_sub_one, hsin_abs]
      linarith [two_mul_le_sin_pi (abs_nonneg θ) hθ1]
    have htel : (VoronoiDivisorProof.phase θ - 1) *
        (∑ u ∈ Finset.Ioc L R, VoronoiDivisorProof.phase ((u : ℝ) * θ)) =
        VoronoiDivisorProof.phase (((R + 1 : ℕ) : ℝ) * θ) -
          VoronoiDivisorProof.phase (((L + 1 : ℕ) : ℝ) * θ) := by
      induction R, hLR using Nat.le_induction with
      | base => simp
      | succ R hLR' ih =>
        rw [Finset.sum_Ioc_succ_top hLR', mul_add, ih]
        have hstep : VoronoiDivisorProof.phase θ *
            VoronoiDivisorProof.phase (((R + 1 : ℕ) : ℝ) * θ) =
            VoronoiDivisorProof.phase (((R + 1 + 1 : ℕ) : ℝ) * θ) := by
          rw [← phase_add]
          congr 1
          push_cast
          ring
        calc VoronoiDivisorProof.phase (((R + 1 : ℕ) : ℝ) * θ) -
              VoronoiDivisorProof.phase (((L + 1 : ℕ) : ℝ) * θ) +
              (VoronoiDivisorProof.phase θ - 1) *
                VoronoiDivisorProof.phase (((R + 1 : ℕ) : ℝ) * θ)
            = VoronoiDivisorProof.phase θ *
                VoronoiDivisorProof.phase (((R + 1 : ℕ) : ℝ) * θ) -
              VoronoiDivisorProof.phase (((L + 1 : ℕ) : ℝ) * θ) := by ring
          _ = VoronoiDivisorProof.phase (((R + 1 + 1 : ℕ) : ℝ) * θ) -
              VoronoiDivisorProof.phase (((L + 1 : ℕ) : ℝ) * θ) := by rw [hstep]
    have hrew : ∑ u ∈ Finset.Ioc L R, VoronoiDivisorProof.phase (-(k : ℝ) * (u : ℝ) / (q : ℝ)) =
        ∑ u ∈ Finset.Ioc L R, VoronoiDivisorProof.phase ((u : ℝ) * θ) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp [θ]
      congr 1
      ring
    rw [hrew]
    have hprod_le : ‖VoronoiDivisorProof.phase θ - 1‖ *
        ‖∑ u ∈ Finset.Ioc L R, VoronoiDivisorProof.phase ((u : ℝ) * θ)‖ ≤ 2 := by
      rw [← norm_mul, htel]
      calc ‖VoronoiDivisorProof.phase (((R + 1 : ℕ) : ℝ) * θ) -
              VoronoiDivisorProof.phase (((L + 1 : ℕ) : ℝ) * θ)‖
          ≤ ‖VoronoiDivisorProof.phase (((R + 1 : ℕ) : ℝ) * θ)‖ +
            ‖VoronoiDivisorProof.phase (((L + 1 : ℕ) : ℝ) * θ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_phase, norm_phase]; norm_num
    have hmul_le : (4 * |θ|) *
        ‖∑ u ∈ Finset.Ioc L R, VoronoiDivisorProof.phase ((u : ℝ) * θ)‖ ≤ 2 :=
      (mul_le_mul_of_nonneg_right hden (norm_nonneg _)).trans hprod_le
    have hdiv : ‖∑ u ∈ Finset.Ioc L R, VoronoiDivisorProof.phase ((u : ℝ) * θ)‖ ≤
        2 / (4 * |θ|) :=
      (le_div_iff₀' (by positivity)).mpr hmul_le
    refine hdiv.trans_eq ?_
    rw [hθ_abs]
    field_simp
    ring
  · have hemp : Finset.Ioc L R = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, norm_zero]
    positivity

/-! ### 2. Discrete Kusmin-Landau Bound -/

private def cCot (r : ℝ) : ℂ :=
  -(1 / 2 : ℂ) - (Complex.I / 2) * ((Real.cos (Real.pi * r) / Real.sin (Real.pi * r) : ℝ) : ℂ)

private lemma sin_pi_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 0 < Real.sin (Real.pi * r) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hr0) (by nlinarith [Real.pi_pos])

private lemma phase_sub_one_mul_cCot_alg (S C : ℂ) (hSC : S ^ 2 + C ^ 2 = 1) :
    (2 * (1 - S ^ 2) - 1 + 2 * C * S * Complex.I - 1) * (-S - C * Complex.I) = 2 * S := by
  calc
    (2 * (1 - S ^ 2) - 1 + 2 * C * S * Complex.I - 1) * (-S - C * Complex.I)
        = 2 * S * (S ^ 2 - Complex.I ^ 2 * C ^ 2) := by ring
    _ = 2 * S * (S ^ 2 + C ^ 2) := by rw [Complex.I_sq]; ring
    _ = 2 * S := by rw [hSC]; ring

private lemma phase_sub_one_mul_cCot {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (VoronoiDivisorProof.phase r - 1) * cCot r = 1 := by
  have hsin : 0 < Real.sin (Real.pi * r) := sin_pi_pos hr0 hr1
  have hsin_ne : Real.sin (Real.pi * r) ≠ 0 := hsin.ne'
  rw [phase_eq_cos_add_sin, show 2 * Real.pi * r = 2 * (Real.pi * r) by ring,
    Real.cos_two_mul, Real.sin_two_mul, cCot]
  push_cast
  have hsq : Complex.cos ((Real.pi : ℂ) * (r : ℂ)) ^ 2 =
      1 - Complex.sin ((Real.pi : ℂ) * (r : ℂ)) ^ 2 := by
    rw [← Complex.sin_sq_add_cos_sq ((Real.pi : ℂ) * (r : ℂ))]
    ring
  have hs_neC : Complex.sin ((Real.pi : ℂ) * (r : ℂ)) ≠ 0 := by
    have heq1 : Complex.sin ((Real.pi : ℂ) * (r : ℂ)) = (Real.sin (Real.pi * r) : ℂ) := by
      rw [← Complex.ofReal_mul]
      exact (Complex.ofReal_sin (Real.pi * r)).symm
    rw [heq1]
    exact Complex.ofReal_ne_zero.mpr hsin_ne
  field_simp [hs_neC]
  rw [hsq]
  exact phase_sub_one_mul_cCot_alg _ _ (Complex.sin_sq_add_cos_sq _)

private lemma norm_cCot {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ‖cCot r‖ = 1 / (2 * Real.sin (Real.pi * r)) := by
  have hsin : 0 < Real.sin (Real.pi * r) := sin_pi_pos hr0 hr1
  have hc : cCot r = ((-1 / 2 : ℝ) : ℂ) +
      ((-(Real.cos (Real.pi * r) / (2 * Real.sin (Real.pi * r))) : ℝ) : ℂ) * Complex.I := by
    rw [cCot]
    push_cast
    ring
  have hsq : ‖cCot r‖ ^ 2 = (1 / (2 * Real.sin (Real.pi * r))) ^ 2 := by
    rw [hc, Complex.sq_norm, Complex.normSq_add_mul_I]
    have htrig : Real.sin (Real.pi * r) ^ 2 + Real.cos (Real.pi * r) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq _
    field_simp [hsin.ne']
    nlinarith [htrig]
  have hrhs : 0 < 1 / (2 * Real.sin (Real.pi * r)) := by positivity
  nlinarith [norm_nonneg (cCot r)]

private lemma cot_pi_sub_nonneg {r₁ r₂ : ℝ} (h0 : 0 < r₁) (hle : r₁ ≤ r₂) (h1 : r₂ < 1) :
    0 ≤ Real.cos (Real.pi * r₁) / Real.sin (Real.pi * r₁) -
      Real.cos (Real.pi * r₂) / Real.sin (Real.pi * r₂) := by
  have hs1 : 0 < Real.sin (Real.pi * r₁) := sin_pi_pos h0 (hle.trans_lt h1)
  have hs2 : 0 < Real.sin (Real.pi * r₂) := sin_pi_pos (h0.trans_le hle) h1
  have heq : Real.cos (Real.pi * r₁) / Real.sin (Real.pi * r₁) -
      Real.cos (Real.pi * r₂) / Real.sin (Real.pi * r₂) =
      Real.sin (Real.pi * r₂ - Real.pi * r₁) /
        (Real.sin (Real.pi * r₁) * Real.sin (Real.pi * r₂)) := by
    rw [Real.sin_sub]
    field_simp [hs1.ne', hs2.ne']
  rw [heq]
  have hsin_nn : 0 ≤ Real.sin (Real.pi * r₂ - Real.pi * r₁) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  exact div_nonneg hsin_nn (mul_pos hs1 hs2).le

private lemma norm_cCot_sub {r₁ r₂ : ℝ} (h0 : 0 < r₁) (hle : r₁ ≤ r₂) (h1 : r₂ < 1) :
    ‖cCot r₁ - cCot r₂‖ =
      (1 / 2) * (Real.cos (Real.pi * r₁) / Real.sin (Real.pi * r₁) -
        Real.cos (Real.pi * r₂) / Real.sin (Real.pi * r₂)) := by
  have hnn := cot_pi_sub_nonneg h0 hle h1
  have heq : cCot r₁ - cCot r₂ =
      ((-(1 / 2) * (Real.cos (Real.pi * r₁) / Real.sin (Real.pi * r₁) -
        Real.cos (Real.pi * r₂) / Real.sin (Real.pi * r₂)) : ℝ) : ℂ) * Complex.I := by
    rw [cCot, cCot]
    push_cast
    ring
  rw [heq, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
    abs_of_nonpos (by linarith)]
  ring

private lemma sin_pi_ge_of_mem {δ r : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hr1 : δ ≤ r) (hr2 : r ≤ 1 - δ) :
    Real.sin (Real.pi * δ) ≤ Real.sin (Real.pi * r) := by
  by_cases hr_half : r ≤ 1 / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  · rw [← Real.sin_pi_sub (Real.pi * r)]
    have heq : Real.pi - Real.pi * r = Real.pi * (1 - r) := by ring
    rw [heq]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])

private lemma sum_by_parts_range (m : ℕ) (x c : ℕ → ℂ) :
    ∑ j ∈ Finset.range (m + 1), (x (j + 1) - x j) * c j =
      x (m + 1) * c m - x 0 * c 0 + ∑ j ∈ Finset.range m, x (j + 1) * (c j - c (j + 1)) := by
  induction m with
  | zero =>
    simp
    ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

private lemma kusmin_landau_Icc_nat (u m : ℕ) (k : ℤ) (g : ℝ → ℝ) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hmono : ∀ j : ℕ, j < m →
      g ((u + j + 1 : ℕ) : ℝ) - g ((u + j : ℕ) : ℝ) ≤
        g ((u + j + 1 + 1 : ℕ) : ℝ) - g ((u + j + 1 : ℕ) : ℝ))
    (hbounds : ∀ j : ℕ, j ≤ m →
      (k : ℝ) + δ ≤ g ((u + j + 1 : ℕ) : ℝ) - g ((u + j : ℕ) : ℝ) ∧
        g ((u + j + 1 : ℕ) : ℝ) - g ((u + j : ℕ) : ℝ) ≤ (k : ℝ) + 1 - δ) :
    ‖∑ j ∈ Finset.range (m + 1), VoronoiDivisorProof.phase (g ((u + j : ℕ) : ℝ))‖ ≤ 1 / δ := by
  let x : ℕ → ℂ := fun j => VoronoiDivisorProof.phase (g ((u + j : ℕ) : ℝ))
  let r : ℕ → ℝ := fun j => g ((u + j + 1 : ℕ) : ℝ) - g ((u + j : ℕ) : ℝ) - (k : ℝ)
  let c : ℕ → ℂ := fun j => cCot (r j)
  have hr_bounds : ∀ j : ℕ, j ≤ m → δ ≤ r j ∧ r j ≤ 1 - δ := by
    intro j hj
    have hb := hbounds j hj
    dsimp [r]
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hr_open : ∀ j : ℕ, j ≤ m → 0 < r j ∧ r j < 1 := by
    intro j hj
    have hb := hr_bounds j hj
    exact ⟨lt_of_lt_of_le hδ0 hb.1, lt_of_le_of_lt hb.2 (by linarith)⟩
  have hterm : ∀ j ∈ Finset.range (m + 1), x j = (x (j + 1) - x j) * c j := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have ho := hr_open j hjm
    have hfx : g ((u + (j + 1) : ℕ) : ℝ) = g ((u + j : ℕ) : ℝ) + r j + (k : ℝ) := by
      dsimp [r]
      have hnat : u + (j + 1) = u + j + 1 := by omega
      rw [hnat]
      ring
    have hx1 : x (j + 1) = x j * VoronoiDivisorProof.phase (r j) := by
      dsimp [x]
      rw [hfx, phase_add, phase_add, phase_int, mul_one]
    rw [hx1, show x j * VoronoiDivisorProof.phase (r j) - x j =
        x j * (VoronoiDivisorProof.phase (r j) - 1) by ring,
      mul_assoc, phase_sub_one_mul_cCot ho.1 ho.2, mul_one]
  have hsum_eq : ∑ j ∈ Finset.range (m + 1), x j =
      x (m + 1) * c m - x 0 * c 0 + ∑ j ∈ Finset.range m, x (j + 1) * (c j - c (j + 1)) := by
    calc ∑ j ∈ Finset.range (m + 1), x j
        = ∑ j ∈ Finset.range (m + 1), (x (j + 1) - x j) * c j := Finset.sum_congr rfl hterm
      _ = x (m + 1) * c m - x 0 * c 0 + ∑ j ∈ Finset.range m, x (j + 1) * (c j - c (j + 1)) :=
          sum_by_parts_range m x c
  change ‖∑ j ∈ Finset.range (m + 1), x j‖ ≤ 1 / δ
  rw [hsum_eq]
  have hsinδ : 0 < Real.sin (Real.pi * δ) := sin_pi_pos hδ0 (by linarith)
  have hm_bd : ‖x (m + 1) * c m‖ ≤ 1 / (2 * Real.sin (Real.pi * δ)) := by
    have hm0 := hr_open m le_rfl
    have hmb := hr_bounds m le_rfl
    rw [norm_mul, norm_phase, one_mul]
    dsimp [c]
    rw [norm_cCot hm0.1 hm0.2]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (sin_pi_ge_of_mem hδ0 hδ1 hmb.1 hmb.2) (by norm_num))
  have h0_bd : ‖x 0 * c 0‖ ≤ 1 / (2 * Real.sin (Real.pi * δ)) := by
    have h00 := hr_open 0 (Nat.zero_le m)
    have h0b := hr_bounds 0 (Nat.zero_le m)
    rw [norm_mul, norm_phase, one_mul]
    dsimp [c]
    rw [norm_cCot h00.1 h00.2]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (sin_pi_ge_of_mem hδ0 hδ1 h0b.1 h0b.2) (by norm_num))
  have htail_bd : ‖∑ j ∈ Finset.range m, x (j + 1) * (c j - c (j + 1))‖ ≤
      1 / Real.sin (Real.pi * δ) := by
    have hstep : ∑ j ∈ Finset.range m, ‖x (j + 1) * (c j - c (j + 1))‖ =
        (1 / 2) * (Real.cos (Real.pi * r 0) / Real.sin (Real.pi * r 0) -
          Real.cos (Real.pi * r m) / Real.sin (Real.pi * r m)) := by
      have hterm_norm : ∀ j ∈ Finset.range m,
          ‖x (j + 1) * (c j - c (j + 1))‖ =
            (1 / 2) * (Real.cos (Real.pi * r j) / Real.sin (Real.pi * r j)) -
              (1 / 2) * (Real.cos (Real.pi * r (j + 1)) / Real.sin (Real.pi * r (j + 1))) := by
        intro j hj
        have hjm : j < m := Finset.mem_range.mp hj
        have hoj := hr_open j (Nat.le_of_lt hjm)
        have hoj1 := hr_open (j + 1) hjm
        have hle : r j ≤ r (j + 1) := by
          dsimp [r]
          have hnat1 : u + (j + 1) = u + j + 1 := by omega
          rw [hnat1]
          linarith [hmono j hjm]
        rw [norm_mul, norm_phase, one_mul]
        dsimp [c]
        rw [norm_cCot_sub hoj.1 hle hoj1.2]
        ring
      rw [Finset.sum_congr rfl hterm_norm,
        Finset.sum_range_sub'
          (fun j => (1 / 2) * (Real.cos (Real.pi * r j) / Real.sin (Real.pi * r j))) m]
      ring
    have h0b := hr_bounds 0 (Nat.zero_le m)
    have hmb := hr_bounds m le_rfl
    have h00 := hr_open 0 (Nat.zero_le m)
    have hm0 := hr_open m le_rfl
    have hcot0 : Real.cos (Real.pi * r 0) / Real.sin (Real.pi * r 0) ≤
        1 / Real.sin (Real.pi * δ) := by
      have hs0 := sin_pi_pos h00.1 h00.2
      calc Real.cos (Real.pi * r 0) / Real.sin (Real.pi * r 0)
          ≤ 1 / Real.sin (Real.pi * r 0) :=
            div_le_div_of_nonneg_right (Real.cos_le_one _) hs0.le
        _ ≤ 1 / Real.sin (Real.pi * δ) :=
            one_div_le_one_div_of_le hsinδ (sin_pi_ge_of_mem hδ0 hδ1 h0b.1 h0b.2)
    have hcotm : -(Real.cos (Real.pi * r m) / Real.sin (Real.pi * r m)) ≤
        1 / Real.sin (Real.pi * δ) := by
      have hsm := sin_pi_pos hm0.1 hm0.2
      have hneg : -Real.cos (Real.pi * r m) ≤ 1 := by linarith [Real.neg_one_le_cos (Real.pi * r m)]
      calc -(Real.cos (Real.pi * r m) / Real.sin (Real.pi * r m))
          = (-Real.cos (Real.pi * r m)) / Real.sin (Real.pi * r m) := by ring
        _ ≤ 1 / Real.sin (Real.pi * r m) := div_le_div_of_nonneg_right hneg hsm.le
        _ ≤ 1 / Real.sin (Real.pi * δ) :=
            one_div_le_one_div_of_le hsinδ (sin_pi_ge_of_mem hδ0 hδ1 hmb.1 hmb.2)
    refine (norm_sum_le _ _).trans ?_
    rw [hstep]
    linarith
  have hsin_lower : 1 / Real.sin (Real.pi * δ) ≤ 1 / (2 * δ) :=
    one_div_le_one_div_of_le (by positivity) (two_mul_le_sin_pi hδ0.le hδ1)
  have htri1 := norm_add_le (x (m + 1) * c m - x 0 * c 0)
    (∑ j ∈ Finset.range m, x (j + 1) * (c j - c (j + 1)))
  have htri2 := norm_sub_le (x (m + 1) * c m) (x 0 * c 0)
  have h12 : 2 * (1 / (2 * δ)) = 1 / δ := by field_simp
  have hhalf : 1 / (2 * Real.sin (Real.pi * δ)) + 1 / (2 * Real.sin (Real.pi * δ)) =
      1 / Real.sin (Real.pi * δ) := by ring
  linarith

theorem kusmin_landau_Ioc {a b : ℕ} (hab : a ≤ b) {g : ℝ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hmono : ∀ m n : ℕ, a < m → m ≤ n → n < b →
      g ((m + 1 : ℕ) : ℝ) - g (m : ℝ) ≤ g ((n + 1 : ℕ) : ℝ) - g (n : ℝ))
    (hrange :
      (∀ n : ℕ, a < n → n < b →
        δ ≤ g ((n + 1 : ℕ) : ℝ) - g (n : ℝ) ∧ g ((n + 1 : ℕ) : ℝ) - g (n : ℝ) ≤ 1 - δ) ∨
      (∀ n : ℕ, a < n → n < b →
        -1 + δ ≤ g ((n + 1 : ℕ) : ℝ) - g (n : ℝ) ∧ g ((n + 1 : ℕ) : ℝ) - g (n : ℝ) ≤ -δ)) :
    ‖∑ n ∈ Finset.Ioc a b, VoronoiDivisorProof.phase (g (n : ℝ))‖ ≤ 2 / δ := by
  have hone_le : (1 : ℝ) ≤ 1 / δ := by
    rw [le_div_iff₀ hδ0]
    linarith
  have h2δ : 2 / δ = 1 / δ + 1 / δ := by ring
  by_cases hsmall : b ≤ a + 1
  · have hcard : (Finset.Ioc a b).card ≤ 1 := by
      rw [Nat.card_Ioc]
      omega
    calc ‖∑ n ∈ Finset.Ioc a b, VoronoiDivisorProof.phase (g (n : ℝ))‖
        ≤ ∑ n ∈ Finset.Ioc a b, ‖VoronoiDivisorProof.phase (g (n : ℝ))‖ := norm_sum_le _ _
      _ = ((Finset.Ioc a b).card : ℝ) := by
          simp only [norm_phase, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ 1 := by exact_mod_cast hcard
      _ ≤ 2 / δ := by linarith
  · have hab2 : a + 2 ≤ b := by omega
    have hsplit : ∑ n ∈ Finset.Ioc a b, VoronoiDivisorProof.phase (g (n : ℝ)) =
        VoronoiDivisorProof.phase (g (b : ℝ)) +
          ∑ n ∈ Finset.Icc (a + 1) (b - 1), VoronoiDivisorProof.phase (g (n : ℝ)) := by
      have hset : Finset.Ioc a b = insert b (Finset.Icc (a + 1) (b - 1)) := by
        ext n
        simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Icc]
        omega
      have hnot : b ∉ Finset.Icc (a + 1) (b - 1) := by
        simp only [Finset.mem_Icc]
        omega
      rw [hset, Finset.sum_insert hnot]
    let m : ℕ := b - 1 - (a + 1)
    have hreindex : ∑ n ∈ Finset.Icc (a + 1) (b - 1), VoronoiDivisorProof.phase (g (n : ℝ)) =
        ∑ j ∈ Finset.range (m + 1), VoronoiDivisorProof.phase (g ((a + 1 + j : ℕ) : ℝ)) := by
      refine (Finset.sum_bij (fun j _ => a + 1 + j) ?_ ?_ ?_ ?_).symm
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [Finset.mem_Icc]
        omega
      · intro j₁ _ j₂ _ heq
        omega
      · intro n hn
        rw [Finset.mem_Icc] at hn
        refine ⟨n - (a + 1), Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _
        rfl
    have hshift : ∃ k : ℤ, ∀ j : ℕ, j ≤ m →
        (k : ℝ) + δ ≤ g ((a + 1 + j + 1 : ℕ) : ℝ) - g ((a + 1 + j : ℕ) : ℝ) ∧
          g ((a + 1 + j + 1 : ℕ) : ℝ) - g ((a + 1 + j : ℕ) : ℝ) ≤ (k : ℝ) + 1 - δ := by
      rcases hrange with hpos | hneg
      · refine ⟨0, fun j hj => ?_⟩
        have hb := hpos (a + 1 + j) (by omega) (by omega)
        simp only [Int.cast_zero]
        exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
      · refine ⟨-1, fun j hj => ?_⟩
        have hb := hneg (a + 1 + j) (by omega) (by omega)
        simp only [Int.cast_neg, Int.cast_one]
        exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    obtain ⟨k, hk_bd⟩ := hshift
    have hmono' : ∀ j : ℕ, j < m →
        g ((a + 1 + j + 1 : ℕ) : ℝ) - g ((a + 1 + j : ℕ) : ℝ) ≤
          g ((a + 1 + j + 1 + 1 : ℕ) : ℝ) - g ((a + 1 + j + 1 : ℕ) : ℝ) := fun j hj =>
      hmono (a + 1 + j) (a + 1 + j + 1) (by omega) (by omega) (by omega)
    have hcore : ‖∑ j ∈ Finset.range (m + 1),
        VoronoiDivisorProof.phase (g ((a + 1 + j : ℕ) : ℝ))‖ ≤ 1 / δ :=
      kusmin_landau_Icc_nat (a + 1) m k g δ hδ0 hδ1 hmono' hk_bd
    rw [hsplit, hreindex]
    calc ‖VoronoiDivisorProof.phase (g (b : ℝ)) +
            ∑ j ∈ Finset.range (m + 1), VoronoiDivisorProof.phase (g ((a + 1 + j : ℕ) : ℝ))‖
        ≤ ‖VoronoiDivisorProof.phase (g (b : ℝ))‖ +
            ‖∑ j ∈ Finset.range (m + 1), VoronoiDivisorProof.phase (g ((a + 1 + j : ℕ) : ℝ))‖ :=
          norm_add_le _ _
      _ ≤ 1 + 1 / δ := by rw [norm_phase]; linarith
      _ ≤ 2 / δ := by linarith

/-! ### 3. Reciprocal-Linear Kusmin-Landau Bound -/

theorem recip_linear_kusmin_landau {a b q h X : ℕ} {k : ℤ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hq : 2 ≤ q) (hk : 2 * |k| ≤ (q : ℤ))
    (hdom : 4 * (h : ℝ) * (X : ℝ) / (a : ℝ) ^ 2 < |(k : ℝ)|) :
    ‖∑ u ∈ Finset.Ioc a b,
      VoronoiDivisorProof.phase
        ((h : ℝ) * (X : ℝ) / ((q : ℝ) * (u : ℝ)) - (k : ℝ) * (u : ℝ) / (q : ℝ))‖ ≤
      4 * (q : ℝ) / |(k : ℝ)| := by
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hkpos : (0 : ℝ) < |(k : ℝ)| :=
    lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ 4 * (h : ℝ) * (X : ℝ) / (a : ℝ) ^ 2) hdom
  have hkR : 2 * |(k : ℝ)| ≤ (q : ℝ) := by exact_mod_cast hk
  let g : ℝ → ℝ := fun t => (h : ℝ) * (X : ℝ) / ((q : ℝ) * t) - (k : ℝ) * t / (q : ℝ)
  let δ : ℝ := |(k : ℝ)| / (2 * (q : ℝ))
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ_quarter : δ ≤ 1 / 4 := by
    dsimp [δ]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hδ1 : δ ≤ 1 / 2 := by linarith
  have hdiff_eq : ∀ n : ℕ, 1 ≤ n →
      g ((n + 1 : ℕ) : ℝ) - g (n : ℝ) =
        -((h : ℝ) * (X : ℝ) / ((q : ℝ) * (n : ℝ) * ((n + 1 : ℕ) : ℝ))) - (k : ℝ) / (q : ℝ) := by
    intro n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hnp : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    dsimp [g]
    push_cast
    field_simp
    ring
  have hmono : ∀ m n : ℕ, a < m → m ≤ n → n < b →
      g ((m + 1 : ℕ) : ℝ) - g (m : ℝ) ≤ g ((n + 1 : ℕ) : ℝ) - g (n : ℝ) := by
    intro m n ham hmn _
    rw [hdiff_eq m (by omega), hdiff_eq n (by omega)]
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hmp : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    have hmnpR : ((m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hmn
    have hden_le : (q : ℝ) * (m : ℝ) * ((m + 1 : ℕ) : ℝ) ≤
        (q : ℝ) * (n : ℝ) * ((n + 1 : ℕ) : ℝ) := by
      gcongr
    have hfrac_le : (h : ℝ) * (X : ℝ) / ((q : ℝ) * (n : ℝ) * ((n + 1 : ℕ) : ℝ)) ≤
        (h : ℝ) * (X : ℝ) / ((q : ℝ) * (m : ℝ) * ((m + 1 : ℕ) : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
    linarith
  have herr_le : ∀ n : ℕ, a < n →
      0 ≤ (h : ℝ) * (X : ℝ) / ((q : ℝ) * (n : ℝ) * ((n + 1 : ℕ) : ℝ)) ∧
        (h : ℝ) * (X : ℝ) / ((q : ℝ) * (n : ℝ) * ((n + 1 : ℕ) : ℝ)) ≤ δ / 2 := by
    intro n han
    refine ⟨by positivity, ?_⟩
    have hanR : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast han.le
    have hanpR : (a : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : a ≤ n + 1)
    have hden_ge : (q : ℝ) * (a : ℝ) ^ 2 ≤ (q : ℝ) * (n : ℝ) * ((n + 1 : ℕ) : ℝ) := by
      have hsq : (a : ℝ) ^ 2 ≤ (n : ℝ) * ((n + 1 : ℕ) : ℝ) := by nlinarith
      nlinarith
    calc (h : ℝ) * (X : ℝ) / ((q : ℝ) * (n : ℝ) * ((n + 1 : ℕ) : ℝ))
        ≤ (h : ℝ) * (X : ℝ) / ((q : ℝ) * (a : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      _ = (4 * (h : ℝ) * (X : ℝ) / (a : ℝ) ^ 2) / (4 * (q : ℝ)) := by field_simp
      _ ≤ |(k : ℝ)| / (4 * (q : ℝ)) :=
          div_le_div_of_nonneg_right hdom.le (by positivity)
      _ = δ / 2 := by dsimp [δ]; ring
  have hrange :
      (∀ n : ℕ, a < n → n < b →
        δ ≤ g ((n + 1 : ℕ) : ℝ) - g (n : ℝ) ∧ g ((n + 1 : ℕ) : ℝ) - g (n : ℝ) ≤ 1 - δ) ∨
      (∀ n : ℕ, a < n → n < b →
        -1 + δ ≤ g ((n + 1 : ℕ) : ℝ) - g (n : ℝ) ∧ g ((n + 1 : ℕ) : ℝ) - g (n : ℝ) ≤ -δ) := by
    by_cases hk0 : 0 < (k : ℝ)
    · right
      intro n han _
      rw [hdiff_eq n (by omega)]
      have he := herr_le n han
      have hkq : (k : ℝ) / (q : ℝ) = 2 * δ := by
        dsimp [δ]
        rw [abs_of_pos hk0]
        field_simp
      rw [hkq]
      constructor <;> linarith
    · left
      intro n han _
      rw [hdiff_eq n (by omega)]
      have hkneg : (k : ℝ) < 0 :=
        lt_of_le_of_ne (le_of_not_gt hk0) (abs_pos.mp hkpos)
      have he := herr_le n han
      have hkq : -((k : ℝ) / (q : ℝ)) = 2 * δ := by
        dsimp [δ]
        rw [abs_of_neg hkneg]
        field_simp
      constructor <;> linarith
  have hkl := kusmin_landau_Ioc hab hδ0 hδ1 hmono hrange
  have h2δ : 2 / δ = 4 * (q : ℝ) / |(k : ℝ)| := by
    dsimp [δ]
    field_simp
    ring
  rw [h2δ] at hkl
  exact hkl

/-! ### 4. Van der Corput Bound for Reciprocal-Linear Phase -/

theorem vdc_recip_linear_Ioc :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : ℝ}, 0 < A → ∀ (β : ℝ) {a b : ℕ}, 1 ≤ a → a ≤ b → b ≤ 2 * a →
      ‖∑ u ∈ Finset.Ioc a b, VoronoiDivisorProof.phase (A / (u : ℝ) - β * (u : ℝ))‖ ≤
        C * (8 * (a : ℝ) * Real.sqrt (A / (4 * (a : ℝ) ^ 3)) +
          (Real.sqrt (A / (4 * (a : ℝ) ^ 3)))⁻¹) := by
  obtain ⟨C, hC, hbound⟩ := Conjectures.Goldbach.VanDerCorput1922SecondDerivativeExponentialSum
  refine ⟨C, hC, ?_⟩
  intro A hA β a b ha hab hb
  rcases eq_or_lt_of_le hab with rfl | hab
  · simp
    positivity
  let lam := A / (4 * (a : ℝ) ^ 3)
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hlam : 0 < lam := by dsimp [lam]; positivity
  let f : ℝ → ℝ := fun z => A / z - β * z
  have hf₁ {t : ℝ} (ht : t ≠ 0) : deriv f t = -A / t ^ 2 - β := by
    have h1 : HasDerivAt (fun z : ℝ => A / z) (-A / t ^ 2) t := by
      simpa only [id_eq, zero_mul, mul_one, zero_sub] using
        (hasDerivAt_const t A).fun_div (hasDerivAt_id t) ht
    have h2 : HasDerivAt (fun z : ℝ => β * z) β t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul β
    exact (h1.fun_sub h2).deriv
  have hf₂ {t : ℝ} (ht : 0 < t) : deriv (deriv f) t = 2 * A / t ^ 3 := by
    have heq : deriv f =ᶠ[nhds t] (fun z => -A / z ^ 2 - β) := by
      filter_upwards [lt_mem_nhds ht] with z hz
      exact hf₁ hz.ne'
    rw [heq.deriv_eq]
    have h1 := (hasDerivAt_const t (-A)).fun_div (hasDerivAt_pow 2 t) (pow_ne_zero _ ht.ne')
    have h2 := hasDerivAt_const t β
    rw [(h1.fun_sub h2).deriv]
    field_simp [ht.ne']
    ring
  have hnat : (a : ℤ) < (b : ℤ) := by exact_mod_cast hab
  have h := hbound (a : ℤ) (b : ℤ) hnat lam 8 hlam (by norm_num) f
    (by
      have hdiv : ContDiffOn ℝ 2 (fun t : ℝ => A / t) (Set.Icc ((a : ℤ) : ℝ) ((b : ℤ) : ℝ)) := by
        apply contDiffOn_const.div contDiffOn_id
        intro t ht
        exact (ha0.trans_le (by simpa using ht.1)).ne'
      exact hdiv.sub (contDiffOn_const.mul contDiffOn_id))
    (fun t ht => by
      have hlo : (a : ℝ) ≤ t := by simpa using ht.1
      have hhi : t ≤ 2 * (a : ℝ) :=
        (by simpa using ht.2 : t ≤ (b : ℝ)).trans (by exact_mod_cast hb)
      have ht0 := ha0.trans_le hlo
      rw [hf₂ ht0, abs_of_pos (by positivity)]
      constructor
      · apply (div_le_div_iff₀ (by positivity : 0 < 4 * (a : ℝ) ^ 3) (by positivity)).2
        calc A * t ^ 3 ≤ A * (2 * (a : ℝ)) ^ 3 := by gcongr
          _ = 2 * A * (4 * (a : ℝ) ^ 3) := by ring
      · calc 2 * A / t ^ 3 ≤ 2 * A / (a : ℝ) ^ 3 := by gcongr
          _ = 8 * lam := by dsimp [lam]; ring)
  have hsum : (∑ u ∈ Finset.Ioc a b, VoronoiDivisorProof.phase (A / (u : ℝ) - β * (u : ℝ))) =
      ∑ n ∈ Finset.Ioc (a : ℤ) (b : ℤ), VoronoiDivisorProof.phase (f (n : ℝ)) := by
    refine Finset.sum_bij (fun n _ => (n : ℤ)) ?_ ?_ ?_ ?_
    · intro n hn
      simpa using hn
    · intro n _ m _ he
      exact_mod_cast he
    · intro n hn
      have hn0 : 0 ≤ n := (Int.natCast_nonneg a).trans (Finset.mem_Ioc.mp hn).1.le
      refine ⟨n.toNat, ?_, Int.toNat_of_nonneg hn0⟩
      have he := Int.toNat_of_nonneg hn0
      exact Finset.mem_Ioc.mpr
        ⟨by exact_mod_cast ((Finset.mem_Ioc.mp hn).1.trans_eq he.symm),
         by exact_mod_cast (he.le.trans (Finset.mem_Ioc.mp hn).2)⟩
    · intro n _
      simp [f]
  rw [hsum]
  apply h.trans
  simp only [Int.cast_sub, Int.cast_natCast, one_div]
  have hlen : (b : ℝ) - a ≤ a := by
    have : (b : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast hb
    linarith
  gcongr

end
end DivisorApSelbergHooley
