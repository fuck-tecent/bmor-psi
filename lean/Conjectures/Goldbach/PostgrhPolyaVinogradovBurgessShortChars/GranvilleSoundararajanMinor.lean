import Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars.GranvilleSoundararajanBilinear

/-!
# Granville–Soundararajan Cubic Character Sum Bound (`granville_soundararajan_cubic`)

Proves Conjunct 3 of `PostgrhPolyaVinogradovBurgessShortChars`:
there exists `C_GS > 0` such that for every prime `q`, nonprincipal cubic Dirichlet
character `χ : DirichletCharacter ℂ q` (`χ ≠ 1`, `χ ^ 3 = 1`), and `M, N : ℕ`,
```
‖∑ n ∈ Finset.Icc (M + 1) (M + N), χ (n : ZMod q)‖ ≤
  C_GS * Real.sqrt q * (Real.log (2 * q)) ^ (1 - 1 / 100).
```

Combines:
- `charSum_fourier_trunc` (from `PolyaVinogradov`),
- `major_arc_sin_sum_bound` (from `GranvilleSoundararajanMajor`),
- `dirichlet_approx` and `exists_dyadic_prime_inv_bounds` (from `GranvilleSoundararajanSieve`),
- `bilinear_sin_sum_bound` (from `GranvilleSoundararajanBilinear`).
-/

namespace Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars

noncomputable section

open Complex Real Filter Topology BigOperators
open scoped Classical

section CubicCharAndPerturbation

lemma cubic_char_even {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ3 : χ ^ 3 = 1) :
    χ (-1) = 1 := by
  have hsq : (χ (-1)) ^ 2 = 1 := by
    rw [sq, ← map_mul]; simp
  have hcube : (χ (-1)) ^ 3 = 1 := by
    have h1 : (χ ^ 3) (-1) = (χ (-1)) ^ 3 := by
      rw [pow_succ, pow_succ, pow_one, pow_succ, pow_succ, pow_one]; rfl
    rw [← h1, hχ3]
    exact MulChar.one_apply isUnit_one.neg
  calc
    χ (-1) = χ (-1) * 1 := (mul_one _).symm
    _ = χ (-1) * (χ (-1)) ^ 2 := by rw [hsq]
    _ = (χ (-1)) ^ 3 := by ring
    _ = 1 := hcube

lemma sin_perturbation_sum_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (H₁ : ℕ) (α β : ℝ) :
    ‖(∑ h ∈ Finset.Icc 1 H₁, star (χ (h : ZMod q)) *
        ((Real.sin (2 * Real.pi * (h : ℝ) * α) / (h : ℝ) : ℝ) : ℂ)) -
      (∑ h ∈ Finset.Icc 1 H₁, star (χ (h : ZMod q)) *
        ((Real.sin (2 * Real.pi * (h : ℝ) * β) / (h : ℝ) : ℝ) : ℂ))‖ ≤
      2 * Real.pi * (H₁ : ℝ) * |α - β| := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ h ∈ Finset.Icc 1 H₁,
        ‖star (χ (h : ZMod q)) * ((Real.sin (2 * Real.pi * (h : ℝ) * α) / (h : ℝ) : ℝ) : ℂ) -
         star (χ (h : ZMod q)) * ((Real.sin (2 * Real.pi * (h : ℝ) * β) / (h : ℝ) : ℝ) : ℂ)‖
      ≤ ∑ _h ∈ Finset.Icc 1 H₁, (2 * Real.pi * |α - β|) := by
        refine Finset.sum_le_sum fun h hh => ?_
        have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
        have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh1
        have hfac : star (χ (h : ZMod q)) * ((Real.sin (2 * Real.pi * (h : ℝ) * α) / (h : ℝ) : ℝ) : ℂ) -
            star (χ (h : ZMod q)) * ((Real.sin (2 * Real.pi * (h : ℝ) * β) / (h : ℝ) : ℝ) : ℂ) =
            star (χ (h : ZMod q)) *
              (((Real.sin (2 * Real.pi * (h : ℝ) * α) - Real.sin (2 * Real.pi * (h : ℝ) * β)) /
                (h : ℝ) : ℝ) : ℂ) := by
          push_cast; ring
        rw [hfac, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_div,
          abs_of_pos hh_pos]
        have hsin_lip : |Real.sin (2 * Real.pi * (h : ℝ) * α) -
            Real.sin (2 * Real.pi * (h : ℝ) * β)| ≤ 2 * Real.pi * (h : ℝ) * |α - β| := by
          have h1 := Real.abs_sin_sub_sin_le (2 * Real.pi * (h : ℝ) * α) (2 * Real.pi * (h : ℝ) * β)
          have h2 : |2 * Real.pi * (h : ℝ) * α - 2 * Real.pi * (h : ℝ) * β| =
              2 * Real.pi * (h : ℝ) * |α - β| := by
            rw [show 2 * Real.pi * (h : ℝ) * α - 2 * Real.pi * (h : ℝ) * β =
              (2 * Real.pi * (h : ℝ)) * (α - β) by ring, abs_mul, abs_of_pos (by positivity)]
          linarith
        have hdiv : |Real.sin (2 * Real.pi * (h : ℝ) * α) -
            Real.sin (2 * Real.pi * (h : ℝ) * β)| / (h : ℝ) ≤ 2 * Real.pi * |α - β| := by
          rw [div_le_iff₀ hh_pos]; linarith
        calc
          ‖χ (h : ZMod q)‖ *
              (|Real.sin (2 * Real.pi * (h : ℝ) * α) - Real.sin (2 * Real.pi * (h : ℝ) * β)| / (h : ℝ))
            ≤ 1 * (2 * Real.pi * |α - β|) :=
              mul_le_mul (DirichletCharacter.norm_le_one χ _) hdiv (by positivity) zero_le_one
          _ = 2 * Real.pi * |α - β| := one_mul _
    _ = ((Finset.Icc 1 H₁).card : ℝ) * (2 * Real.pi * |α - β|) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ = 2 * Real.pi * (H₁ : ℝ) * |α - β| := by
        rw [Nat.card_Icc]; simp; ring

end CubicCharAndPerturbation

section LargeQParameters

private structure LargeQParams (X₀ q : ℕ) where
  L : ℝ
  H : ℕ
  R : ℕ
  K₁ : ℕ
  K₂ : ℕ
  y₁ : ℕ
  y₂ : ℕ
  Q_dir : ℕ
  hL_def : L = Real.log (q : ℝ)
  hH_def : H = ⌊(q : ℝ) / L⌋₊
  hR_def : R = ⌊L ^ ((3 : ℝ) / 20)⌋₊
  hK₁_def : K₁ = ⌊L ^ ((3 : ℝ) / 200)⌋₊
  hK₂_def : K₂ = ⌊L ^ ((11 : ℝ) / 200)⌋₊
  hy₁_def : y₁ = 2 ^ K₁
  hy₂_def : y₂ = 2 ^ K₂
  hQdir_def : Q_dir = ⌊(y₁ : ℝ) / L ^ 2⌋₊
  hq100 : 100 ≤ q
  hL_ge : 100 ≤ L
  hH_ge : 16 ≤ H
  hH_log_lo : L / 2 ≤ Real.log (H : ℝ)
  hH_log_hi : Real.log (H : ℝ) ≤ L
  hH_ge_e2 : Real.exp 2 ≤ (H : ℝ)
  hK1_ge2 : 2 ≤ K₁
  hK1_lt_K2 : K₁ < K₂
  hX0_le : X₀ ≤ y₁
  hK1_lo : L ^ ((3 : ℝ) / 200) / 2 ≤ (K₁ : ℝ)
  hK1_hi : (K₁ : ℝ) + 1 ≤ 2 * L ^ ((3 : ℝ) / 200)
  hK2_lo : L ^ ((11 : ℝ) / 200) / 2 ≤ (K₂ : ℝ)
  hK2_hi : (K₂ : ℝ) ≤ L ^ ((11 : ℝ) / 200)
  hK2_logH : (K₂ : ℝ) ≤ Real.log (H : ℝ) / 10
  hR_ge : 4 ≤ R
  hR_lo : L ^ ((3 : ℝ) / 20) / 2 ≤ (R : ℝ)
  hR_hi : (R : ℝ) ≤ L ^ ((3 : ℝ) / 20)
  hQdir_ge : 8 * R ≤ Q_dir
  hQdir_L4 : 128 * L ^ 4 ≤ (Q_dir : ℝ)
  hQdir_le_y1 : Q_dir ≤ y₁
  hy1_L4 : 128 * L ^ 4 ≤ (y₁ : ℝ)
  hlog_R_L : (Real.log L + 2) * (Real.log (R : ℝ) + 1) ≤ L ^ ((1 : ℝ) / 200)
  hlog_4R2H : Real.log (4 * (R : ℝ) ^ 2 * (H : ℝ)) + 2 ≤ 2 * L
  hlog_y2 : Real.log (((y₂ : ℝ) ^ 2) * L ^ 4) + 1 ≤ L ^ ((99 : ℝ) / 100)
  hlog_4R2L4 : Real.log (4 * (R : ℝ) ^ 2 * L ^ 4) + 1 ≤ L ^ ((99 : ℝ) / 100)
  hlog_K2 : 15 * (Real.log (K₂ : ℝ) + 1) ≤ L ^ ((99 : ℝ) / 100)
  hlog_log_q : Real.log L + 1 ≤ L ^ ((99 : ℝ) / 100)

private lemma eventually_rpow_gt (a C : ℝ) (ha : 0 < a) :
    ∀ᶠ L : ℝ in atTop, C ≤ L ^ a :=
  (tendsto_rpow_atTop ha).eventually (eventually_ge_atTop C)

private lemma eventually_log_le_rpow (a C : ℝ) (ha : 0 < a) :
    ∀ᶠ L : ℝ in atTop, C * Real.log L ≤ L ^ a := by
  have h1 := (isLittleO_log_rpow_atTop ha).bound (by norm_num : (0 : ℝ) < 1 / (max C 1))
  filter_upwards [h1, eventually_gt_atTop (1 : ℝ)] with L hL hL1
  have hlog_nn : 0 ≤ Real.log L := Real.log_nonneg hL1.le
  have hrpow_pos : 0 < L ^ a := Real.rpow_pos_of_pos (by linarith) a
  rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hrpow_pos.le] at hL
  have hmax : C ≤ max C 1 := le_max_left C 1
  have hmax_pos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have h2 : max C 1 * Real.log L ≤ L ^ a := by
    have := mul_le_mul_of_nonneg_left hL hmax_pos.le
    have hmul : max C 1 * (1 / max C 1 * L ^ a) = L ^ a := by field_simp [hmax_pos.ne']
    linarith
  nlinarith

private lemma eventually_pow_le_exp_rpow (a : ℝ) (ha : 0 < a) (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, C * L ^ 6 ≤ Real.exp (L ^ a / 4) := by
  let N : ℕ := ⌈(7 : ℝ) / a⌉₊ + 1
  have hNa : (7 : ℝ) ≤ (N : ℝ) * a := by
    have h1 : (7 : ℝ) / a ≤ (⌈(7 : ℝ) / a⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (7 : ℝ) / a ≤ (N : ℝ) := by dsimp [N]; push_cast; linarith
    exact (div_le_iff₀ ha).mp h2
  have hexp_pow : ∀ᶠ u : ℝ in atTop, u ^ N ≤ Real.exp u := by
    have ht := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N
    have hev := ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with u hu _
    rw [Real.exp_neg] at hu
    have hexp_pos : 0 < Real.exp u := Real.exp_pos u
    have := (mul_lt_iff_lt_one_left hexp_pos).mpr (by simpa [mul_comm] using hu)
    have hmul := mul_le_mul_of_nonneg_right hu.le hexp_pos.le
    rw [mul_assoc, inv_mul_cancel₀ hexp_pos.ne', mul_one, one_mul] at hmul
    exact hmul
  have htend_u : Tendsto (fun L : ℝ => L ^ a / 4) atTop atTop :=
    (tendsto_rpow_atTop ha).atTop_div_const (by norm_num)
  have h1 := htend_u.eventually hexp_pow
  have h2 : ∀ᶠ L : ℝ in atTop, max C 1 * (4 : ℝ) ^ N ≤ L :=
    eventually_ge_atTop _
  filter_upwards [h1, h2, eventually_ge_atTop (1 : ℝ)] with L hL1 hL2 hLge1
  have hLpos : 0 < L := by linarith
  have hpow7 : L ^ (7 : ℝ) ≤ (L ^ a) ^ N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le, mul_comm]
    exact Real.rpow_le_rpow_of_exponent_le hLge1 hNa
  have hdiv : (L ^ a / 4) ^ N = (L ^ a) ^ N / (4 : ℝ) ^ N := div_pow _ _ _
  rw [hdiv] at hL1
  have hC : C * L ^ 6 ≤ L ^ (7 : ℝ) / (4 : ℝ) ^ N := by
    rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ N := by positivity
    rw [le_div_iff₀ h4pos]
    have hL6 : 0 ≤ L ^ 6 := pow_nonneg hLpos.le 6
    have hmax : C ≤ max C 1 := le_max_left C 1
    have hpow_eq : L ^ 7 = L * L ^ 6 := by ring
    rw [hpow_eq]
    have hstep : C * (4 : ℝ) ^ N ≤ L := by nlinarith [h4pos]
    calc
      C * L ^ 6 * (4 : ℝ) ^ N = (C * (4 : ℝ) ^ N) * L ^ 6 := by ring
      _ ≤ L * L ^ 6 := mul_le_mul_of_nonneg_right hstep hL6
  calc
    C * L ^ 6 ≤ L ^ (7 : ℝ) / (4 : ℝ) ^ N := hC
    _ ≤ (L ^ a) ^ N / (4 : ℝ) ^ N := div_le_div_of_nonneg_right hpow7 (by positivity)
    _ ≤ Real.exp (L ^ a / 4) := hL1

private lemma large_q_eventually_bounds (X₀ : ℕ) :
    ∃ Q₀ : ℕ, 100 ≤ Q₀ ∧ ∀ q : ℕ, Q₀ ≤ q →
      let L : ℝ := Real.log (q : ℝ)
      (100 ≤ q ∧ 2 * L ≤ Real.sqrt (q : ℝ) ∧ 16 ≤ (q : ℝ) / L - 1) ∧
      (100 : ℝ) ≤ L ∧
      (4 : ℝ) ≤ L ^ ((3 : ℝ) / 200) ∧
      (8 : ℝ) ≤ L ^ ((3 : ℝ) / 20) ∧
      4 * L ^ ((3 : ℝ) / 200) ≤ L ^ ((11 : ℝ) / 200) ∧
      20 * L ^ ((11 : ℝ) / 200) ≤ L ∧
      (max ((X₀ : ℝ) + 1) 1000) * L ^ 6 ≤ Real.exp (L ^ ((3 : ℝ) / 200) / 4) ∧
      (Real.log L + 2) * (Real.log L + 1) ≤ L ^ ((1 : ℝ) / 200) ∧
      20 * (Real.log L + 2) ≤ L ^ ((99 : ℝ) / 100) ∧
      2 * L ^ ((11 : ℝ) / 200) + 4 * Real.log L + 1 ≤ L ^ ((99 : ℝ) / 100) := by
  have htend_L : Tendsto (fun q : ℕ => Real.log (q : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_L100 : ∀ᶠ L : ℝ in atTop, (100 : ℝ) ≤ L := eventually_ge_atTop 100
  have hev_K1_4 : ∀ᶠ L : ℝ in atTop, (4 : ℝ) ≤ L ^ ((3 : ℝ) / 200) :=
    eventually_rpow_gt (3 / 200) 4 (by norm_num)
  have hev_R_8 : ∀ᶠ L : ℝ in atTop, (8 : ℝ) ≤ L ^ ((3 : ℝ) / 20) :=
    eventually_rpow_gt (3 / 20) 8 (by norm_num)
  have hev_K1_K2 : ∀ᶠ L : ℝ in atTop, 4 * L ^ ((3 : ℝ) / 200) ≤ L ^ ((11 : ℝ) / 200) := by
    have h := eventually_rpow_gt (8 / 200) 4 (by norm_num)
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with L hL hL1
    have hpos : 0 < L := by linarith
    have hmul := mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hpos.le (3 / 200))
    rw [← Real.rpow_add hpos] at hmul
    norm_num at hmul
    exact hmul
  have hev_K2_L : ∀ᶠ L : ℝ in atTop, 20 * L ^ ((11 : ℝ) / 200) ≤ L := by
    have h := eventually_rpow_gt (189 / 200) 20 (by norm_num)
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with L hL hL1
    have hpos : 0 < L := by linarith
    have hmul := mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hpos.le (11 / 200))
    rw [← Real.rpow_add hpos] at hmul
    norm_num at hmul
    exact hmul
  have hev_y1_big : ∀ᶠ L : ℝ in atTop,
      (max ((X₀ : ℝ) + 1) 1000) * L ^ 6 ≤ Real.exp (L ^ ((3 : ℝ) / 200) / 4) :=
    eventually_pow_le_exp_rpow (3 / 200) (by norm_num) (max ((X₀ : ℝ) + 1) 1000)
  have hev_log_RL : ∀ᶠ L : ℝ in atTop,
      (Real.log L + 2) * (Real.log L + 1) ≤ L ^ ((1 : ℝ) / 200) := by
    have h := eventually_log_le_rpow (1 / 400) 2 (by norm_num)
    have h2 := eventually_rpow_gt (1 / 400) 4 (by norm_num)
    filter_upwards [h, h2, eventually_ge_atTop (1 : ℝ)] with L hL hL2 hL1
    have hpos : 0 < L := by linarith
    have hlog_nn : 0 ≤ Real.log L := Real.log_nonneg hL1
    have ha : Real.log L + 2 ≤ L ^ ((1 : ℝ) / 400) := by linarith
    have hb : Real.log L + 1 ≤ L ^ ((1 : ℝ) / 400) := by linarith
    have hmul := mul_le_mul ha hb (by linarith) (Real.rpow_nonneg hpos.le _)
    rw [← Real.rpow_add hpos] at hmul
    norm_num at hmul
    exact hmul
  have hev_log_L_small : ∀ᶠ L : ℝ in atTop, 20 * (Real.log L + 2) ≤ L ^ ((99 : ℝ) / 100) := by
    have h := eventually_log_le_rpow (99 / 100) 40 (by norm_num)
    have h2 := eventually_rpow_gt (99 / 100) 80 (by norm_num)
    filter_upwards [h, h2] with L hL hL2
    linarith
  have hev_L_y2 : ∀ᶠ L : ℝ in atTop,
      2 * L ^ ((11 : ℝ) / 200) + 4 * Real.log L + 1 ≤ L ^ ((99 : ℝ) / 100) := by
    have h1 := eventually_rpow_gt (187 / 200) 4 (by norm_num)
    have h2 := eventually_log_le_rpow (99 / 100) 16 (by norm_num)
    have h3 := eventually_rpow_gt (99 / 100) 8 (by norm_num)
    filter_upwards [h1, h2, h3, eventually_ge_atTop (1 : ℝ)] with L hL1 hL2 hL3 hLge1
    have hpos : 0 < L := by linarith
    have hpow : 4 * L ^ ((11 : ℝ) / 200) ≤ L ^ ((99 : ℝ) / 100) := by
      have hmul := mul_le_mul_of_nonneg_right hL1 (Real.rpow_nonneg hpos.le (11 / 200))
      rw [← Real.rpow_add hpos] at hmul
      norm_num at hmul
      exact hmul
    linarith
  have hev_q_big : ∀ᶠ q : ℕ in atTop,
      100 ≤ q ∧ 2 * Real.log (q : ℝ) ≤ Real.sqrt (q : ℝ) ∧
        16 ≤ (q : ℝ) / Real.log (q : ℝ) - 1 := by
    have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound (by norm_num : (0 : ℝ) < 1 / 4)
    have h1 := tendsto_natCast_atTop_atTop.eventually hlog
    have h2 := tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (10000 : ℝ))
    filter_upwards [h1, h2, eventually_ge_atTop 100] with q hq1 hq2 hq100
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
    have hlog_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg (Real.rpow_nonneg hq_pos.le _),
      ← Real.sqrt_eq_rpow] at hq1
    have hsqrt_ge : 100 ≤ Real.sqrt (q : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hq_pos.le]; norm_num; exact_mod_cast hq2
    have hlog_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
    have hdiv_ge : Real.sqrt (q : ℝ) / 2 ≤ (q : ℝ) / Real.log (q : ℝ) := by
      rw [div_le_div_iff₀ zero_lt_two hlog_pos]
      have hsq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) := Real.mul_self_sqrt hq_pos.le
      nlinarith [Real.sqrt_nonneg (q : ℝ)]
    refine ⟨hq100, by linarith, by linarith⟩
  have hall := hev_q_big.and (htend_L.eventually
    (hev_L100.and (hev_K1_4.and (hev_R_8.and (hev_K1_K2.and (hev_K2_L.and
      (hev_y1_big.and (hev_log_RL.and (hev_log_L_small.and hev_L_y2)))))))))
  rw [Filter.eventually_atTop] at hall
  obtain ⟨N₀, hN₀⟩ := hall
  refine ⟨max 100 N₀, le_max_left _ _, fun q hq => hN₀ q (le_trans (le_max_right _ _) hq)⟩

set_option maxHeartbeats 600000 in
private lemma mk_large_q_params (X₀ q : ℕ) (L : ℝ) (H R K₁ K₂ y₁ y₂ Q_dir : ℕ)
    (hL_def : L = Real.log (q : ℝ)) (hH_def : H = ⌊(q : ℝ) / L⌋₊)
    (hR_def : R = ⌊L ^ ((3 : ℝ) / 20)⌋₊) (hK1_def : K₁ = ⌊L ^ ((3 : ℝ) / 200)⌋₊)
    (hK2_def : K₂ = ⌊L ^ ((11 : ℝ) / 200)⌋₊) (hy1_def : y₁ = 2 ^ K₁)
    (hy2_def : y₂ = 2 ^ K₂) (hQdir_def : Q_dir = ⌊(y₁ : ℝ) / L ^ 2⌋₊)
    (hq100 : 100 ≤ q) (h2log_sqrt : 2 * L ≤ Real.sqrt (q : ℝ))
    (hqdiv16 : 16 ≤ (q : ℝ) / L - 1) (hL100 : (100 : ℝ) ≤ L)
    (hK1_4 : (4 : ℝ) ≤ L ^ ((3 : ℝ) / 200)) (hR_8 : (8 : ℝ) ≤ L ^ ((3 : ℝ) / 20))
    (hK1_K2 : 4 * L ^ ((3 : ℝ) / 200) ≤ L ^ ((11 : ℝ) / 200))
    (hK2_L : 20 * L ^ ((11 : ℝ) / 200) ≤ L)
    (hy1_big : (max ((X₀ : ℝ) + 1) 1000) * L ^ 6 ≤ Real.exp (L ^ ((3 : ℝ) / 200) / 4))
    (hlog_RL : (Real.log L + 2) * (Real.log L + 1) ≤ L ^ ((1 : ℝ) / 200))
    (hlog_L_small : 20 * (Real.log L + 2) ≤ L ^ ((99 : ℝ) / 100))
    (hL_y2 : 2 * L ^ ((11 : ℝ) / 200) + 4 * Real.log L + 1 ≤ L ^ ((99 : ℝ) / 100)) :
    Nonempty (LargeQParams X₀ q) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : 0 < L := by linarith
  have hH_gt : (q : ℝ) / L - 1 < (H : ℝ) := by
    rw [hH_def]; have := Nat.lt_floor_add_one ((q : ℝ) / L); linarith
  have hH_le : (H : ℝ) ≤ (q : ℝ) / L := by rw [hH_def]; exact Nat.floor_le (by positivity)
  have hH_ge : 16 ≤ H := by
    have : (16 : ℝ) ≤ (H : ℝ) := by linarith
    exact_mod_cast this
  have hH_ge_sqrt : Real.sqrt (q : ℝ) ≤ (H : ℝ) := by
    have hdiv : 2 * Real.sqrt (q : ℝ) ≤ (q : ℝ) / L := by
      rw [le_div_iff₀ hL_pos]
      have hsq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) := Real.mul_self_sqrt hq_pos.le
      nlinarith [Real.sqrt_nonneg (q : ℝ)]
    have hsqrt1 : 1 ≤ Real.sqrt (q : ℝ) := by
      rw [Real.le_sqrt zero_le_one hq_pos.le]; norm_num; exact_mod_cast (by omega : 1 ≤ q)
    linarith
  have hH_log_lo : L / 2 ≤ Real.log (H : ℝ) := by
    have h1 := Real.log_le_log (Real.sqrt_pos.mpr hq_pos) hH_ge_sqrt
    rw [Real.log_sqrt hq_pos.le, ← hL_def] at h1
    exact h1
  have hH_log_hi : Real.log (H : ℝ) ≤ L := by
    have hH_le_q : (H : ℝ) ≤ (q : ℝ) := by
      have : (q : ℝ) / L ≤ (q : ℝ) := div_le_self hq_pos.le (by linarith)
      linarith
    rw [hL_def]
    exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) hH_le_q
  have hH_ge_e2 : Real.exp 2 ≤ (H : ℝ) := by
    have he2 : Real.exp 2 ≤ 16 := by
      have h1 : Real.exp 1 ≤ 2.72 := (Real.exp_one_lt_d9.trans (by norm_num)).le
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      nlinarith [Real.exp_pos 1]
    have h16 : (16 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_ge
    linarith
  have hK1_gt : L ^ ((3 : ℝ) / 200) - 1 < (K₁ : ℝ) := by
    rw [hK1_def]; have := Nat.lt_floor_add_one (L ^ ((3 : ℝ) / 200)); linarith
  have hK1_le : (K₁ : ℝ) ≤ L ^ ((3 : ℝ) / 200) := by
    rw [hK1_def]; exact Nat.floor_le (by positivity)
  have hK1_lo : L ^ ((3 : ℝ) / 200) / 2 ≤ (K₁ : ℝ) := by linarith
  have hK1_hi : (K₁ : ℝ) + 1 ≤ 2 * L ^ ((3 : ℝ) / 200) := by linarith
  have hK1_ge2 : 2 ≤ K₁ := by
    have : (2 : ℝ) ≤ (K₁ : ℝ) := by linarith
    exact_mod_cast this
  have hK2_gt : L ^ ((11 : ℝ) / 200) - 1 < (K₂ : ℝ) := by
    rw [hK2_def]; have := Nat.lt_floor_add_one (L ^ ((11 : ℝ) / 200)); linarith
  have hK2_le : (K₂ : ℝ) ≤ L ^ ((11 : ℝ) / 200) := by
    rw [hK2_def]; exact Nat.floor_le (by positivity)
  have hK2_lo : L ^ ((11 : ℝ) / 200) / 2 ≤ (K₂ : ℝ) := by linarith
  have hK1_lt_K2 : K₁ < K₂ := by
    have : (K₁ : ℝ) < (K₂ : ℝ) := by linarith
    exact_mod_cast this
  have hK2_logH : (K₂ : ℝ) ≤ Real.log (H : ℝ) / 10 := by linarith
  have hR_gt : L ^ ((3 : ℝ) / 20) - 1 < (R : ℝ) := by
    rw [hR_def]; have := Nat.lt_floor_add_one (L ^ ((3 : ℝ) / 20)); linarith
  have hR_le : (R : ℝ) ≤ L ^ ((3 : ℝ) / 20) := by
    rw [hR_def]; exact Nat.floor_le (by positivity)
  have hR_lo : L ^ ((3 : ℝ) / 20) / 2 ≤ (R : ℝ) := by linarith
  have hR_ge : 4 ≤ R := by
    have : (4 : ℝ) ≤ (R : ℝ) := by linarith
    exact_mod_cast this
  have hy1_exp : Real.exp (L ^ ((3 : ℝ) / 200) / 4) ≤ (y₁ : ℝ) := by
    rw [hy1_def, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith [hK1_lo]
  have hy1_L6 : (max ((X₀ : ℝ) + 1) 1000) * L ^ 6 ≤ (y₁ : ℝ) := hy1_big.trans hy1_exp
  have hL6_ge1 : (1 : ℝ) ≤ L ^ 6 := one_le_pow₀ (by linarith)
  have hX0_le : X₀ ≤ y₁ := by
    have h1 : (X₀ : ℝ) ≤ (y₁ : ℝ) := by
      have hmax : (X₀ : ℝ) + 1 ≤ max ((X₀ : ℝ) + 1) 1000 := le_max_left _ _
      have hX0_nn : (0 : ℝ) ≤ (X₀ : ℝ) := Nat.cast_nonneg X₀
      have hmul : (X₀ : ℝ) * 1 ≤ max ((X₀ : ℝ) + 1) 1000 * L ^ 6 :=
        mul_le_mul (by linarith) hL6_ge1 zero_le_one (by positivity)
      exact (mul_one (X₀ : ℝ)).symm.trans_le (hmul.trans hy1_L6)
    exact_mod_cast h1
  have hy1_L4 : 128 * L ^ 4 ≤ (y₁ : ℝ) := by
    have hmax : (1000 : ℝ) ≤ max ((X₀ : ℝ) + 1) 1000 := le_max_right _ _
    have hL4_le_L6 : L ^ 4 ≤ L ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hL4_nn : 0 ≤ L ^ 4 := pow_nonneg hL_pos.le 4
    have hL6_nn : 0 ≤ L ^ 6 := pow_nonneg hL_pos.le 6
    calc
      128 * L ^ 4 ≤ 1000 * L ^ 4 := mul_le_mul_of_nonneg_right (by norm_num) hL4_nn
      _ ≤ 1000 * L ^ 6 := mul_le_mul_of_nonneg_left hL4_le_L6 (by norm_num)
      _ ≤ max ((X₀ : ℝ) + 1) 1000 * L ^ 6 := mul_le_mul_of_nonneg_right hmax hL6_nn
      _ ≤ (y₁ : ℝ) := hy1_L6
  have hQdir_L4 : 128 * L ^ 4 ≤ (Q_dir : ℝ) := by
    have hgt : (y₁ : ℝ) / L ^ 2 - 1 < (Q_dir : ℝ) := by
      rw [hQdir_def]; have := Nat.lt_floor_add_one ((y₁ : ℝ) / L ^ 2); linarith
    have hdiv : 1000 * L ^ 4 ≤ (y₁ : ℝ) / L ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have hmax : (1000 : ℝ) ≤ max ((X₀ : ℝ) + 1) 1000 := le_max_right _ _
      have hL6_nn : 0 ≤ L ^ 6 := pow_nonneg hL_pos.le 6
      calc
        1000 * L ^ 4 * L ^ 2 = 1000 * L ^ 6 := by ring
        _ ≤ max ((X₀ : ℝ) + 1) 1000 * L ^ 6 := mul_le_mul_of_nonneg_right hmax hL6_nn
        _ ≤ (y₁ : ℝ) := hy1_L6
    have hL4 : (1 : ℝ) ≤ L ^ 4 := one_le_pow₀ (by linarith)
    linarith
  have hQdir_ge : 8 * R ≤ Q_dir := by
    have hR_le_L : (R : ℝ) ≤ L := by
      have : L ^ ((3 : ℝ) / 20) ≤ L ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [Real.rpow_one] at this; linarith
    have h1 : (8 * R : ℝ) ≤ (Q_dir : ℝ) := by
      have hL4 : L ≤ L ^ 4 := by
        calc L = L ^ 1 := (pow_one L).symm
          _ ≤ L ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have hR_le_L4 : (R : ℝ) ≤ L ^ 4 := hR_le_L.trans hL4
      calc (8 * R : ℝ) = 8 * (R : ℝ) := rfl
        _ ≤ 8 * L ^ 4 := mul_le_mul_of_nonneg_left hR_le_L4 (by norm_num)
        _ ≤ 128 * L ^ 4 := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hL_pos.le 4)
        _ ≤ (Q_dir : ℝ) := hQdir_L4
    exact_mod_cast h1
  have hQdir_le_y1 : Q_dir ≤ y₁ := by
    have h1 : (Q_dir : ℝ) ≤ (y₁ : ℝ) := by
      have hfl : (Q_dir : ℝ) ≤ (y₁ : ℝ) / L ^ 2 := by
        rw [hQdir_def]; exact Nat.floor_le (by positivity)
      have hL2_ge1 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ (by linarith)
      have hdiv : (y₁ : ℝ) / L ^ 2 ≤ (y₁ : ℝ) := div_le_self (Nat.cast_nonneg y₁) hL2_ge1
      exact hfl.trans hdiv
    exact_mod_cast h1
  have hlog_R_L : (Real.log L + 2) * (Real.log (R : ℝ) + 1) ≤ L ^ ((1 : ℝ) / 200) := by
    have hR_le_L : (R : ℝ) ≤ L := by
      have : L ^ ((3 : ℝ) / 20) ≤ L ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [Real.rpow_one] at this; linarith
    have hlogR : Real.log (R : ℝ) ≤ Real.log L := Real.log_le_log (by linarith) hR_le_L
    have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
    have hlogR_nn : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ R))
    exact (mul_le_mul_of_nonneg_left (by linarith) (by linarith)).trans hlog_RL
  have hlog_4R2H : Real.log (4 * (R : ℝ) ^ 2 * (H : ℝ)) + 2 ≤ 2 * L := by
    have hR_le_L : (R : ℝ) ≤ L := by
      have : L ^ ((3 : ℝ) / 20) ≤ L ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [Real.rpow_one] at this; linarith
    rw [Real.log_mul (by positivity) (Nat.cast_pos.mpr (by omega)).ne',
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have hlog4 : Real.log 4 ≤ 2 := by
      have h1 : (4 : ℝ) ≤ Real.exp 2 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        nlinarith
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr h1
    have hlogR_le : Real.log (R : ℝ) ≤ Real.log L := Real.log_le_log (by linarith) hR_le_L
    have hlogL_le : Real.log L ≤ L / 4 := by
      have h1 := Real.log_le_sub_one_of_pos (x := L / 8) (by linarith)
      rw [Real.log_div hL_pos.ne' (by norm_num)] at h1
      have hlog8 : Real.log 8 ≤ 3 := by
        have h8 : (8 : ℝ) ≤ Real.exp 3 := by
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          have h2' : (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
          linarith
        exact (Real.log_le_iff_le_exp (by norm_num)).mpr h8
      linarith
    push_cast
    linarith
  have hlog_y2 : Real.log (((y₂ : ℝ) ^ 2) * L ^ 4) + 1 ≤ L ^ ((99 : ℝ) / 100) := by
    have hy2_pos : (0 : ℝ) < (y₂ : ℝ) := by rw [hy2_def]; positivity
    rw [Real.log_mul (pow_ne_zero 2 hy2_pos.ne') (pow_ne_zero 4 hL_pos.ne'),
      Real.log_pow, Real.log_pow, hy2_def, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    push_cast
    have h1 : (K₂ : ℝ) * Real.log 2 ≤ (K₂ : ℝ) := by
      calc (K₂ : ℝ) * Real.log 2 ≤ (K₂ : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg K₂)
        _ = (K₂ : ℝ) := mul_one _
    linarith only [h1, hK2_le, hL_y2]
  have hlog_4R2L4 : Real.log (4 * (R : ℝ) ^ 2 * L ^ 4) + 1 ≤ L ^ ((99 : ℝ) / 100) := by
    have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
    have hR_le_L : (R : ℝ) ≤ L := by
      have : L ^ ((3 : ℝ) / 20) ≤ L ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hL100]) (by norm_num)
      rw [Real.rpow_one] at this; linarith only [hR_le, this]
    rw [Real.log_mul (mul_ne_zero (by norm_num) (pow_ne_zero 2 hR_pos.ne')) (pow_ne_zero 4 hL_pos.ne'),
      Real.log_mul (by norm_num) (pow_ne_zero 2 hR_pos.ne'), Real.log_pow, Real.log_pow]
    have hlog4 : Real.log 4 ≤ 2 := by
      have h1 : (4 : ℝ) ≤ Real.exp 2 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        have h2' : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
        linarith only [h2']
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr h1
    have hlogR_le : Real.log (R : ℝ) ≤ Real.log L := Real.log_le_log hR_pos hR_le_L
    have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith only [hL100])
    push_cast
    linarith only [hlog4, hlogR_le, hlogL_nn, hlog_L_small]
  have hlog_K2 : 15 * (Real.log (K₂ : ℝ) + 1) ≤ L ^ ((99 : ℝ) / 100) := by
    have hK2_le_L : (K₂ : ℝ) ≤ L := by linarith only [hK2_le, hK2_L, hL_pos]
    have hlogK2 : Real.log (K₂ : ℝ) ≤ Real.log L :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) hK2_le_L
    have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith only [hL100])
    linarith only [hlogK2, hlogL_nn, hlog_L_small]
  have hlog_log_q : Real.log L + 1 ≤ L ^ ((99 : ℝ) / 100) := by
    linarith only [Real.log_nonneg (by linarith only [hL100]), hlog_L_small]
  exact ⟨⟨L, H, R, K₁, K₂, y₁, y₂, Q_dir, hL_def, hH_def, hR_def, hK1_def, hK2_def,
    hy1_def, hy2_def, hQdir_def, hq100, hL100, hH_ge, hH_log_lo, hH_log_hi, hH_ge_e2,
    hK1_ge2, hK1_lt_K2, hX0_le, hK1_lo, hK1_hi, hK2_lo, hK2_le, hK2_logH, hR_ge, hR_lo,
    hR_le, hQdir_ge, hQdir_L4, hQdir_le_y1, hy1_L4, hlog_R_L, hlog_4R2H, hlog_y2,
    hlog_4R2L4, hlog_K2, hlog_log_q⟩⟩

lemma exists_large_q_params (X₀ : ℕ) :
    ∃ Q₀ : ℕ, 100 ≤ Q₀ ∧ ∀ q : ℕ, Q₀ ≤ q → Nonempty (LargeQParams X₀ q) := by
  obtain ⟨Q₀, hQ₀_ge, hQ₀⟩ := large_q_eventually_bounds X₀
  refine ⟨Q₀, hQ₀_ge, fun q hq => ?_⟩
  rcases hQ₀ q hq with ⟨⟨hq100, h2log_sqrt, hqdiv16⟩, hL100, hK1_4, hR_8, hK1_K2, hK2_L,
    hy1_big, hlog_RL, hlog_L_small, hL_y2⟩
  exact mk_large_q_params X₀ q (Real.log (q : ℝ))
    ⌊(q : ℝ) / Real.log (q : ℝ)⌋₊ ⌊(Real.log (q : ℝ)) ^ ((3 : ℝ) / 20)⌋₊
    ⌊(Real.log (q : ℝ)) ^ ((3 : ℝ) / 200)⌋₊ ⌊(Real.log (q : ℝ)) ^ ((11 : ℝ) / 200)⌋₊
    (2 ^ ⌊(Real.log (q : ℝ)) ^ ((3 : ℝ) / 200)⌋₊)
    (2 ^ ⌊(Real.log (q : ℝ)) ^ ((11 : ℝ) / 200)⌋₊)
    ⌊((2 ^ ⌊(Real.log (q : ℝ)) ^ ((3 : ℝ) / 200)⌋₊ : ℕ) : ℝ) / (Real.log (q : ℝ)) ^ 2⌋₊
    rfl rfl rfl rfl rfl rfl rfl rfl
    hq100 h2log_sqrt hqdiv16 hL100 hK1_4 hR_8 hK1_K2 hK2_L hy1_big hlog_RL hlog_L_small hL_y2

end LargeQParameters

section LargeQMainBound

private lemma setA_and_setB_ov_bounds {q X₀ : ℕ} (P : LargeQParams X₀ q) :
    Real.exp 1 * (1 + Real.log (P.H : ℝ)) *
        Real.exp (-(2 / 5 : ℝ) * Real.log ((P.K₂ : ℝ) / ((P.K₁ : ℝ) + 1))) ≤
      20 * P.L ^ ((99 : ℝ) / 100) ∧
    (Real.log (P.H : ℝ) + 1) * (18 / (P.K₁ : ℝ)) ≤ 72 * P.L ^ ((99 : ℝ) / 100) := by
  have hL_pos : 0 < P.L := by linarith [P.hL_ge]
  have hL1 : (1 : ℝ) ≤ P.L := by linarith [P.hL_ge]
  have hsetA_le : Real.exp 1 * (1 + Real.log (P.H : ℝ)) *
      Real.exp (-(2 / 5 : ℝ) * Real.log ((P.K₂ : ℝ) / ((P.K₁ : ℝ) + 1))) ≤
      20 * P.L ^ ((99 : ℝ) / 100) := by
    have hKratio : P.L ^ ((1 : ℝ) / 25) / 4 ≤ (P.K₂ : ℝ) / ((P.K₁ : ℝ) + 1) := by
      have hnum : P.L ^ ((11 : ℝ) / 200) / 2 ≤ (P.K₂ : ℝ) := P.hK2_lo
      have hden : (P.K₁ : ℝ) + 1 ≤ 2 * P.L ^ ((3 : ℝ) / 200) := P.hK1_hi
      have hden_pos : (0 : ℝ) < (P.K₁ : ℝ) + 1 := by positivity
      have h1 : (P.L ^ ((11 : ℝ) / 200) / 2) / (2 * P.L ^ ((3 : ℝ) / 200)) ≤
          (P.K₂ : ℝ) / ((P.K₁ : ℝ) + 1) :=
        div_le_div₀ (by positivity) hnum hden_pos hden
      have h2 : (P.L ^ ((11 : ℝ) / 200) / 2) / (2 * P.L ^ ((3 : ℝ) / 200)) =
          P.L ^ ((1 : ℝ) / 25) / 4 := by
        have hring : (P.L ^ ((11 : ℝ) / 200) / 2) / (2 * P.L ^ ((3 : ℝ) / 200)) =
            P.L ^ ((11 : ℝ) / 200) / P.L ^ ((3 : ℝ) / 200) / 4 := by ring
        rw [hring, ← Real.rpow_sub hL_pos]
        norm_num
      linarith
    have hlog_ge : Real.log (P.L ^ ((1 : ℝ) / 25) / 4) ≤ Real.log ((P.K₂ : ℝ) / ((P.K₁ : ℝ) + 1)) :=
      Real.log_le_log (by positivity) hKratio
    have hexp_le : Real.exp (-(2 / 5 : ℝ) * Real.log ((P.K₂ : ℝ) / ((P.K₁ : ℝ) + 1))) ≤
        2 * P.L ^ (-(2 : ℝ) / 125) := by
      calc
        Real.exp (-(2 / 5 : ℝ) * Real.log ((P.K₂ : ℝ) / ((P.K₁ : ℝ) + 1)))
          ≤ Real.exp (-(2 / 5 : ℝ) * Real.log (P.L ^ ((1 : ℝ) / 25) / 4)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = (P.L ^ ((1 : ℝ) / 25) / 4) ^ (-(2 : ℝ) / 5) := by
            have hXpos : 0 < P.L ^ ((1 : ℝ) / 25) / 4 := by positivity
            simp only [Real.rpow_def_of_pos hXpos]
            congr 1
            ring
        _ = (4 : ℝ) ^ ((2 : ℝ) / 5) * P.L ^ (-(2 : ℝ) / 125) := by
            rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hL_pos.le,
              show (-(2 : ℝ) / 5) = -(2 / 5 : ℝ) from by norm_num,
              Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
            norm_num
            ring
        _ ≤ 2 * P.L ^ (-(2 : ℝ) / 125) := by
            have h4 : (4 : ℝ) ^ ((2 : ℝ) / 5) ≤ 2 := by
              have hpow : (4 : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) ^ (5 : ℕ) := by norm_num
              have h1 := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 5)
              rw [← Real.rpow_natCast 4 2, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_natCast 2 5, ← Real.rpow_mul (by norm_num)] at h1
              norm_num at h1; exact h1
            gcongr
    have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hlogH : 1 + Real.log (P.H : ℝ) ≤ 2 * P.L := by linarith [P.hH_log_hi, P.hL_ge]
    have hpow_comb : P.L * P.L ^ (-(2 : ℝ) / 125) ≤ P.L ^ ((99 : ℝ) / 100) := by
      conv_lhs => rw [← Real.rpow_one P.L]
      rw [← Real.rpow_mul hL_pos.le, ← Real.rpow_add hL_pos]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    calc
      Real.exp 1 * (1 + Real.log (P.H : ℝ)) *
          Real.exp (-(2 / 5 : ℝ) * Real.log ((P.K₂ : ℝ) / ((P.K₁ : ℝ) + 1)))
        ≤ 3 * (2 * P.L) * (2 * P.L ^ (-(2 : ℝ) / 125)) := by gcongr
      _ = 12 * (P.L * P.L ^ (-(2 : ℝ) / 125)) := by ring
      _ ≤ 20 * P.L ^ ((99 : ℝ) / 100) := by
          have := mul_le_mul_of_nonneg_left hpow_comb (by norm_num : (0 : ℝ) ≤ 12)
          have hnn : 0 ≤ P.L ^ ((99 : ℝ) / 100) := by positivity
          linarith
  have hsetB_ov : (Real.log (P.H : ℝ) + 1) * (18 / (P.K₁ : ℝ)) ≤ 72 * P.L ^ ((99 : ℝ) / 100) := by
    have h1 : Real.log (P.H : ℝ) + 1 ≤ 2 * P.L := by linarith [P.hH_log_hi, P.hL_ge]
    have h2 : 18 / (P.K₁ : ℝ) ≤ 36 / P.L ^ ((3 : ℝ) / 200) := by
      calc
        18 / (P.K₁ : ℝ) ≤ 18 / (P.L ^ ((3 : ℝ) / 200) / 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) P.hK1_lo
        _ = 36 / P.L ^ ((3 : ℝ) / 200) := by ring
    have h3 : P.L / P.L ^ ((3 : ℝ) / 200) ≤ P.L ^ ((99 : ℝ) / 100) := by
      conv_lhs => rw [← Real.rpow_one P.L]
      rw [← Real.rpow_mul hL_pos.le, ← Real.rpow_sub hL_pos]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    calc
      (Real.log (P.H : ℝ) + 1) * (18 / (P.K₁ : ℝ))
        ≤ (2 * P.L) * (36 / P.L ^ ((3 : ℝ) / 200)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 72 * (P.L / P.L ^ ((3 : ℝ) / 200)) := by ring
      _ ≤ 72 * P.L ^ ((99 : ℝ) / 100) := by gcongr
  exact ⟨hsetA_le, hsetB_ov⟩

private lemma fourier_sin_sum_minor_arc {q X₀ : ℕ} [NeZero q]
    (P : LargeQParams X₀ q)
    (hdyadic : ∀ P₀ : ℕ, X₀ ≤ P₀ →
      (2 / 5 : ℝ) / Real.log (2 * (P₀ : ℝ)) ≤
        ∑ p ∈ (Finset.Ioc P₀ (2 * P₀)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ∧
      ∑ p ∈ (Finset.Ioc P₀ (2 * P₀)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        (3 / 2 : ℝ) / Real.log (P₀ : ℝ))
    (χ : DirichletCharacter ℂ q) (α : ℝ)
    {r : ℕ} {a : ℤ} (hr1 : 1 ≤ r) (hrQ : r ≤ P.Q_dir) (hcop : a.natAbs.Coprime r)
    (happrox : |α - (a : ℝ) / (r : ℝ)| ≤ 1 / ((r : ℝ) * (P.Q_dir : ℝ)))
    (hminor : P.R ≤ r) :
    ‖∑ h ∈ Finset.Icc 1 P.H, star (χ (h : ZMod q)) *
      ((Real.sin (2 * Real.pi * (h : ℝ) * α) / (h : ℝ) : ℝ) : ℂ)‖ ≤
      (Real.exp 27 + 200) * P.L ^ ((99 : ℝ) / 100) := by
  have hL_pos : 0 < P.L := by linarith [P.hL_ge]
  have hL1 : (1 : ℝ) ≤ P.L := by linarith [P.hL_ge]
  obtain ⟨hsetA_le, hsetB_ov⟩ := setA_and_setB_ov_bounds P
  let δ : ℝ := α - (a : ℝ) / (r : ℝ)
  have hδ_le : |δ| ≤ 1 / ((r : ℝ) * (P.Q_dir : ℝ)) := happrox
  have hIcc_Ioc : Finset.Icc 1 P.H = Finset.Ioc 0 P.H := by
    ext h; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hIcc_Ioc]
  let B_len : ℕ := r / 2
  let η : ℝ := 1 / (2 * (r : ℝ))
  have hr4 : 4 ≤ r := le_trans P.hR_ge hminor
  have hB1 : 1 ≤ B_len := by dsimp [B_len]; omega
  have hη0 : 0 < η := by dsimp [η]; positivity
  have hη12 : η ≤ 1 / 2 := by
    dsimp [η]; rw [div_le_div_iff₀ (by positivity) zero_lt_two]
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    linarith
  have hsep : ∀ d₁ d₂ : ℕ, d₁ ≠ d₂ → Int.natAbs ((d₁ : ℤ) - (d₂ : ℤ)) < B_len →
      η ≤ distToInt (((d₁ : ℤ) - (d₂ : ℤ) : ℝ) * α) := by
    intro d₁ d₂ hne hlt
    let d : ℤ := (d₁ : ℤ) - (d₂ : ℤ)
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    have hndvd : ¬ (r : ℤ) ∣ d := by
      intro hdvd
      have hle : r ≤ d.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hd_ne) (Int.natCast_dvd.mp hdvd)
      dsimp [B_len] at hlt; omega
    have hrat := distToInt_rat_ge hr1 hcop hndvd
    have hsplit : (d : ℝ) * α = (d : ℝ) * (a : ℝ) / (r : ℝ) + (d : ℝ) * δ := by
      dsimp [δ]; ring
    rw [show (((d₁ : ℤ) - (d₂ : ℤ) : ℝ) * α) = (d : ℝ) * α by dsimp [d]; push_cast; rfl, hsplit]
    have htri := distToInt_add_ge ((d : ℝ) * (a : ℝ) / (r : ℝ)) ((d : ℝ) * δ)
    have hdδ : |(d : ℝ) * δ| ≤ 1 / (2 * (r : ℝ)) := by
      rw [abs_mul]
      have hd_le : |(d : ℝ)| ≤ (r : ℝ) / 2 := by
        have hlt' : d.natAbs < B_len := hlt
        have h1 : (d.natAbs : ℝ) ≤ (B_len : ℝ) := by exact_mod_cast hlt'.le
        have h2 : (B_len : ℝ) ≤ (r : ℝ) / 2 := by
          dsimp [B_len]; rw [le_div_iff₀ zero_lt_two]; exact_mod_cast (by omega : r / 2 * 2 ≤ r)
        have h3 : |(d : ℝ)| = (d.natAbs : ℝ) := by exact_mod_cast (Nat.cast_natAbs d).symm
        linarith
      calc
        |(d : ℝ)| * |δ| ≤ ((r : ℝ) / 2) * (1 / ((r : ℝ) * (P.Q_dir : ℝ))) :=
          mul_le_mul hd_le hδ_le (abs_nonneg _) (by positivity)
        _ = 1 / (2 * (P.Q_dir : ℝ)) := by
          have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hr_ne]
        _ ≤ 1 / (2 * (r : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) (by gcongr)
    dsimp [η]
    have hhalf : 1 / (r : ℝ) - 1 / (2 * (r : ℝ)) = 1 / (2 * (r : ℝ)) := by ring
    linarith
  have hbilin := bilinear_sin_sum_bound (L := 0) χ P.hH_ge (by have := P.hH_ge; omega) P.hK1_ge2
    P.hK1_lt_K2 (by rw [← P.hy₁_def]; exact P.hX0_le) P.hK2_logH hB1 hdyadic hη0 hη12 hsep
  have hshell_minor : ∀ k ∈ Finset.Ico P.K₁ P.K₂,
      Real.sqrt ((Real.log (P.H : ℝ) + 1) *
        ((Real.log (P.H : ℝ) + 1) / ((2 ^ k : ℕ) : ℝ) +
          (2 / (B_len : ℝ) + 2 / ((2 ^ k : ℕ) : ℝ)) *
            (2 * (Real.log (P.H : ℝ) + 1) +
              (1 / (((0 + 1 : ℕ) : ℝ) * η)) * (Real.log (1 / η) + 2)))) ≤
      17 * P.L ^ ((37 : ℝ) / 40) := by
    intro k hk
    have hk1 : P.K₁ ≤ k := (Finset.mem_Ico.mp hk).1
    have hr_le_P : (r : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
      have h1 : r ≤ P.y₁ := hrQ.trans P.hQdir_le_y1
      have h2 : P.y₁ ≤ 2 ^ k := by rw [P.hy₁_def]; exact Nat.pow_le_pow_right (by norm_num) hk1
      exact_mod_cast h1.trans h2
    have hB_ge : (r : ℝ) / 3 ≤ (B_len : ℝ) := by
      dsimp [B_len]
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
      exact_mod_cast (by omega : r ≤ r / 2 * 3)
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
    have hinv_sum : 2 / (B_len : ℝ) + 2 / ((2 ^ k : ℕ) : ℝ) ≤ 8 / (r : ℝ) := by
      have h1 : 2 / (B_len : ℝ) ≤ 6 / (r : ℝ) := by
        calc
          2 / (B_len : ℝ) ≤ 2 / ((r : ℝ) / 3) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hB_ge
          _ = 6 / (r : ℝ) := by ring
      have h2 : 2 / ((2 ^ k : ℕ) : ℝ) ≤ 2 / (r : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hr_pos hr_le_P
      have hsum_eq : 6 / (r : ℝ) + 2 / (r : ℝ) = 8 / (r : ℝ) := by ring
      linarith
    have hlogH : Real.log (P.H : ℝ) + 1 ≤ 2 * P.L := by linarith [P.hH_log_hi, P.hL_ge]
    have hlog2r : Real.log (1 / η) + 2 ≤ 4 * P.L ^ ((3 : ℝ) / 200) := by
      have h1η : 1 / η = 2 * (r : ℝ) := by dsimp [η]; rw [one_div_one_div]
      rw [h1η]
      have h2r_le : 2 * (r : ℝ) ≤ (2 : ℝ) ^ (P.K₁ + 1) := by
        have h1 : r ≤ 2 ^ P.K₁ := by rw [← P.hy₁_def]; exact hrQ.trans P.hQdir_le_y1
        have h2 : 2 * r ≤ 2 ^ (P.K₁ + 1) := by rw [pow_succ, mul_comm 2 r]; exact Nat.mul_le_mul_right 2 h1
        exact_mod_cast h2
      have hlog_le : Real.log (2 * (r : ℝ)) ≤ ((P.K₁ : ℝ) + 1) * Real.log 2 := by
        calc
          Real.log (2 * (r : ℝ)) ≤ Real.log ((2 : ℝ) ^ (P.K₁ + 1)) :=
            Real.log_le_log (by positivity) h2r_le
          _ = ((P.K₁ + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (P.K₁ + 1)
          _ = ((P.K₁ : ℝ) + 1) * Real.log 2 := by push_cast; rfl
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hK1_ge2 : (2 : ℝ) ≤ (P.K₁ : ℝ) := by exact_mod_cast P.hK1_ge2
      nlinarith [P.hK1_hi]
    have h1η_eq : 1 / (((0 + 1 : ℕ) : ℝ) * η) = 2 * (r : ℝ) := by
      dsimp [η]; push_cast; rw [one_mul, one_div_one_div]
    rw [h1η_eq]
    have hr_ge_R : P.L ^ ((3 : ℝ) / 20) / 2 ≤ (r : ℝ) :=
      P.hR_lo.trans (by exact_mod_cast hminor)
    have hL_div_r : P.L / (r : ℝ) ≤ 2 * P.L ^ ((17 : ℝ) / 20) := by
      calc
        P.L / (r : ℝ) ≤ P.L / (P.L ^ ((3 : ℝ) / 20) / 2) :=
          div_le_div_of_nonneg_left hL_pos.le (by positivity) hr_ge_R
        _ = 2 * (P.L / P.L ^ ((3 : ℝ) / 20)) := by ring
        _ = 2 * P.L ^ ((17 : ℝ) / 20) := by
          congr 1
          nth_rw 1 [← Real.rpow_one P.L]
          rw [← Real.rpow_sub hL_pos]; norm_num
    have hL3200_le : P.L ^ ((3 : ℝ) / 200) ≤ P.L ^ ((17 : ℝ) / 20) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have hinner_le : (Real.log (P.H : ℝ) + 1) / ((2 ^ k : ℕ) : ℝ) +
        (2 / (B_len : ℝ) + 2 / ((2 ^ k : ℕ) : ℝ)) *
          (2 * (Real.log (P.H : ℝ) + 1) + 2 * (r : ℝ) * (Real.log (1 / η) + 2)) ≤
        132 * P.L ^ ((17 : ℝ) / 20) := by
      have h1 : (Real.log (P.H : ℝ) + 1) / ((2 ^ k : ℕ) : ℝ) ≤ 2 * P.L / (r : ℝ) := by
        calc
          (Real.log (P.H : ℝ) + 1) / ((2 ^ k : ℕ) : ℝ) ≤ (2 * P.L) / ((2 ^ k : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hlogH (by positivity)
          _ ≤ (2 * P.L) / (r : ℝ) := div_le_div_of_nonneg_left (by positivity) hr_pos hr_le_P
      have h2 : (2 / (B_len : ℝ) + 2 / ((2 ^ k : ℕ) : ℝ)) *
          (2 * (Real.log (P.H : ℝ) + 1) + 2 * (r : ℝ) * (Real.log (1 / η) + 2)) ≤
          (8 / (r : ℝ)) * (4 * P.L + 2 * (r : ℝ) * (4 * P.L ^ ((3 : ℝ) / 200))) := by
        have hnn : 0 ≤ 2 * (Real.log (P.H : ℝ) + 1) + 2 * (r : ℝ) * (Real.log (1 / η) + 2) := by
          have hlog_nn : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [one_le_div hη0]; linarith)
          have hlogH_nn : 0 ≤ Real.log (P.H : ℝ) := Real.log_nonneg (by exact_mod_cast (by have := P.hH_ge; omega : 1 ≤ P.H))
          positivity
        refine mul_le_mul hinv_sum ?_ hnn (by positivity)
        have hmul : 2 * (r : ℝ) * (Real.log (1 / η) + 2) ≤ 2 * (r : ℝ) * (4 * P.L ^ ((3 : ℝ) / 200)) :=
          mul_le_mul_of_nonneg_left hlog2r (by positivity)
        linarith
      have h3 : (8 / (r : ℝ)) * (4 * P.L + 2 * (r : ℝ) * (4 * P.L ^ ((3 : ℝ) / 200))) =
          32 * (P.L / (r : ℝ)) + 64 * P.L ^ ((3 : ℝ) / 200) := by
        field_simp [hr_pos.ne']; ring
      rw [h3] at h2
      have h1' : 2 * P.L / (r : ℝ) = 2 * (P.L / (r : ℝ)) := by ring
      linarith
    have hprod_le : (Real.log (P.H : ℝ) + 1) *
        ((Real.log (P.H : ℝ) + 1) / ((2 ^ k : ℕ) : ℝ) +
          (2 / (B_len : ℝ) + 2 / ((2 ^ k : ℕ) : ℝ)) *
            (2 * (Real.log (P.H : ℝ) + 1) + 2 * (r : ℝ) * (Real.log (1 / η) + 2))) ≤
        (17 * P.L ^ ((37 : ℝ) / 40)) ^ 2 := by
      have h1 : (Real.log (P.H : ℝ) + 1) *
          ((Real.log (P.H : ℝ) + 1) / ((2 ^ k : ℕ) : ℝ) +
            (2 / (B_len : ℝ) + 2 / ((2 ^ k : ℕ) : ℝ)) *
              (2 * (Real.log (P.H : ℝ) + 1) + 2 * (r : ℝ) * (Real.log (1 / η) + 2))) ≤
          (2 * P.L) * (132 * P.L ^ ((17 : ℝ) / 20)) := by
        have hlogH_nn : 0 ≤ Real.log (P.H : ℝ) + 1 := by
          linarith [Real.log_nonneg (by exact_mod_cast (by have := P.hH_ge; omega : 1 ≤ P.H) : (1 : ℝ) ≤ (P.H : ℝ))]
        have hlog_nn : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [one_le_div hη0]; linarith)
        exact mul_le_mul hlogH hinner_le (by positivity) (by positivity)
      have h2 : (2 * P.L) * (132 * P.L ^ ((17 : ℝ) / 20)) = 264 * P.L ^ ((37 : ℝ) / 20) := by
        have : P.L * P.L ^ ((17 : ℝ) / 20) = P.L ^ ((37 : ℝ) / 20) := by
          nth_rw 1 [← Real.rpow_one P.L]
          rw [← Real.rpow_add hL_pos]; norm_num
        linarith
      have h3 : (17 * P.L ^ ((37 : ℝ) / 40)) ^ 2 = 289 * P.L ^ ((37 : ℝ) / 20) := by
        rw [mul_pow, ← Real.rpow_natCast (P.L ^ ((37 : ℝ) / 40)) 2, ← Real.rpow_mul hL_pos.le]
        norm_num
      rw [h3]
      have hnn : 0 ≤ P.L ^ ((37 : ℝ) / 20) := by positivity
      linarith
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hprod_le⟩
  have hsum_minor : ∑ k ∈ Finset.Ico P.K₁ P.K₂,
      Real.sqrt ((Real.log (P.H : ℝ) + 1) *
        ((Real.log (P.H : ℝ) + 1) / ((2 ^ k : ℕ) : ℝ) +
          (2 / (B_len : ℝ) + 2 / ((2 ^ k : ℕ) : ℝ)) *
            (2 * (Real.log (P.H : ℝ) + 1) +
              (1 / (((0 + 1 : ℕ) : ℝ) * η)) * (Real.log (1 / η) + 2)))) ≤
      17 * P.L ^ ((99 : ℝ) / 100) := by
    have h1 := Finset.sum_le_sum hshell_minor
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h1
    have hcard : ((P.K₂ - P.K₁ : ℕ) : ℝ) ≤ P.L ^ ((11 : ℝ) / 200) :=
      (by exact_mod_cast Nat.sub_le P.K₂ P.K₁ : ((P.K₂ - P.K₁ : ℕ) : ℝ) ≤ (P.K₂ : ℝ)).trans P.hK2_hi
    have hpow : P.L ^ ((11 : ℝ) / 200) * P.L ^ ((37 : ℝ) / 40) ≤ P.L ^ ((99 : ℝ) / 100) := by
      rw [← Real.rpow_add hL_pos]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    calc
      _ ≤ ((P.K₂ - P.K₁ : ℕ) : ℝ) * (17 * P.L ^ ((37 : ℝ) / 40)) := h1
      _ ≤ P.L ^ ((11 : ℝ) / 200) * (17 * P.L ^ ((37 : ℝ) / 40)) := by gcongr
      _ = 17 * (P.L ^ ((11 : ℝ) / 200) * P.L ^ ((37 : ℝ) / 40)) := by ring
      _ ≤ 17 * P.L ^ ((99 : ℝ) / 100) := by gcongr
  simp only [ite_true] at hbilin
  have he27_pos : 0 ≤ Real.exp 27 := (Real.exp_pos 27).le
  have hL99_nn : 0 ≤ P.L ^ ((99 : ℝ) / 100) := by positivity
  linarith [hbilin, hsetA_le, hsetB_ov, P.hlog_K2, hsum_minor, mul_nonneg he27_pos hL99_nn]

set_option maxHeartbeats 400000 in
private lemma major_tail_shell_le {q X₀ : ℕ}
    (P : LargeQParams X₀ q)
    {H₂ B_len r : ℕ} {δ η : ℝ}
    (hr1 : 1 ≤ r) (hδ_pos : 0 < |δ|) (hη0 : 0 < η) (hη12 : η ≤ 1 / 2)
    (hη_def : η = (r : ℝ) * |δ|)
    (hη_le_Q : η ≤ 1 / (P.Q_dir : ℝ))
    (hB_ge : 1 / (8 * η) ≤ (B_len : ℝ))
    (hH2_pos : 1 ≤ H₂)
    (hH2_ge_L4 : P.L ^ 4 / (2 * |δ|) ≤ (H₂ : ℝ))
    (hH2_ge_y2 : (P.y₂ : ℝ) ^ 2 * P.L ^ 4 / 2 ≤ (H₂ : ℝ))
    (hlog_inv_η : Real.log (1 / η) + 2 ≤ 2 * P.L) :
    ∀ k ∈ Finset.Ico P.K₁ P.K₂,
      Real.sqrt ((Real.log (P.H : ℝ) + 1) *
        ((Real.log (P.H : ℝ) + 1) / ((2 ^ k : ℕ) : ℝ) +
          (2 / (B_len : ℝ) + 2 / ((2 ^ k : ℕ) : ℝ)) *
            (2 * (Real.log (P.H : ℝ) + 1) +
              (1 / (((H₂ / 2 ^ k + 1 + 1 : ℕ) : ℝ) * η)) * (Real.log (1 / η) + 2)))) ≤
      4 * P.L ^ ((1 : ℝ) / 2) := by
  intro k hk
  have hL_pos : 0 < P.L := by linarith [P.hL_ge]
  have hL1 : (1 : ℝ) ≤ P.L := by linarith [P.hL_ge]
  rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
  have hPk_ge_y1 : (P.y₁ : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
    rw [P.hy₁_def]; exact_mod_cast Nat.pow_le_pow_right (by norm_num) hk1
  have hPk_le_y2 : ((2 ^ k : ℕ) : ℝ) ≤ (P.y₂ : ℝ) := by
    rw [P.hy₂_def]; exact_mod_cast Nat.pow_le_pow_right (by norm_num) hk2.le
  have hPk_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hMlo_ge : (H₂ : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤ ((H₂ / 2 ^ k + 1 + 1 : ℕ) : ℝ) := by
    have hdiv := Nat.div_add_mod H₂ (2 ^ k)
    have hmod := Nat.mod_lt H₂ (by positivity : 0 < 2 ^ k)
    rw [div_le_iff₀ hPk_pos]
    have : H₂ ≤ (H₂ / 2 ^ k + 1 + 1) * 2 ^ k := by
      have hcomm : (H₂ / 2 ^ k + 1 + 1) * 2 ^ k = 2 ^ k * (H₂ / 2 ^ k) + 2 ^ k + 2 ^ k := by ring
      omega
    exact_mod_cast this
  have hlogH_le : Real.log (P.H : ℝ) + 1 ≤ 2 * P.L := by linarith only [P.hH_log_hi, P.hL_ge]
  have hL2_ge : 100 * P.L ≤ P.L ^ 2 := by
    have := mul_le_mul_of_nonneg_right P.hL_ge hL_pos.le
    linarith only [this]
  have hL4_ge : 100 * P.L ≤ P.L ^ 4 := by
    have hL2_le_L4 : P.L ^ 2 ≤ P.L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
    linarith only [hL2_ge, hL2_le_L4]
  have hterm1 : (Real.log (P.H : ℝ) + 1) / ((2 ^ k : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hPk_pos]
    have : 2 * P.L ≤ 128 * P.L ^ 4 := by linarith only [hL4_ge, hL_pos]
    linarith only [hlogH_le, this, P.hy1_L4, hPk_ge_y1]
  have hB_inv : 2 / (B_len : ℝ) ≤ 16 * η := by
    calc
      2 / (B_len : ℝ) ≤ 2 / (1 / (8 * η)) :=
        div_le_div_of_nonneg_left zero_le_two (one_div_pos.mpr (mul_pos (by norm_num) hη0)) hB_ge
      _ = 16 * η := by field_simp [hη0.ne']; ring
  have hMlo_pos : 0 < (((H₂ / 2 ^ k + 1 + 1 : ℕ) : ℝ) * η) :=
    mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hη0
  have hMlo_inv : 1 / (((H₂ / 2 ^ k + 1 + 1 : ℕ) : ℝ) * η) ≤
      ((2 ^ k : ℕ) : ℝ) / ((H₂ : ℝ) * η) := by
    have h1 : (H₂ : ℝ) / ((2 ^ k : ℕ) : ℝ) * η ≤ ((H₂ / 2 ^ k + 1 + 1 : ℕ) : ℝ) * η :=
      mul_le_mul_of_nonneg_right hMlo_ge hη0.le
    have hH2d_pos : 0 < (H₂ : ℝ) / ((2 ^ k : ℕ) : ℝ) * η :=
      mul_pos (div_pos (Nat.cast_pos.mpr hH2_pos) hPk_pos) hη0
    have h2 := one_div_le_one_div_of_le hH2d_pos h1
    have h3 : 1 / ((H₂ : ℝ) / ((2 ^ k : ℕ) : ℝ) * η) = ((2 ^ k : ℕ) : ℝ) / ((H₂ : ℝ) * η) := by
      field_simp [hPk_pos.ne', hη0.ne']
    linarith only [h2, h3]
  have hcross1 : (16 * η) * (4 * P.L) ≤ 1 := by
    calc
      (16 * η) * (4 * P.L) ≤ (16 * (1 / (P.Q_dir : ℝ))) * (4 * P.L) := by gcongr
      _ = 64 * P.L / (P.Q_dir : ℝ) := by ring
      _ ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr (by have := P.hR_ge; have := P.hQdir_ge; omega))]
        have : 64 * P.L ≤ 128 * P.L ^ 4 := by linarith only [hL4_ge, hL_pos]
        linarith only [this, P.hQdir_L4]
  have hcross2 : (2 / ((2 ^ k : ℕ) : ℝ)) * (4 * P.L) ≤ 1 := by
    have : (2 / ((2 ^ k : ℕ) : ℝ)) * (4 * P.L) = 8 * P.L / ((2 ^ k : ℕ) : ℝ) := by ring
    rw [this, div_le_one hPk_pos]
    have : 8 * P.L ≤ 128 * P.L ^ 4 := by linarith only [hL4_ge, hL_pos]
    linarith only [this, P.hy1_L4, hPk_ge_y1]
  have hcross3 : (16 * η) * (((2 ^ k : ℕ) : ℝ) / ((H₂ : ℝ) * η) * (2 * P.L)) ≤ 1 := by
    have hsimp : (16 * η) * (((2 ^ k : ℕ) : ℝ) / ((H₂ : ℝ) * η) * (2 * P.L)) =
        32 * ((2 ^ k : ℕ) : ℝ) * P.L / (H₂ : ℝ) := by field_simp [hη0.ne']; ring
    rw [hsimp, div_le_one (Nat.cast_pos.mpr hH2_pos)]
    have hy2_ge1 : (1 : ℝ) ≤ (P.y₂ : ℝ) := by rw [P.hy₂_def]; exact_mod_cast Nat.one_le_two_pow
    have hPk_sq : ((2 ^ k : ℕ) : ℝ) ≤ (P.y₂ : ℝ) ^ 2 :=
      hPk_le_y2.trans (le_self_pow₀ hy2_ge1 (by norm_num))
    have h1 : 32 * ((2 ^ k : ℕ) : ℝ) * P.L ≤ 32 * (P.y₂ : ℝ) ^ 2 * P.L := by
      calc 32 * ((2 ^ k : ℕ) : ℝ) * P.L
          = (32 * P.L) * ((2 ^ k : ℕ) : ℝ) := by ring
        _ ≤ (32 * P.L) * (P.y₂ : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hPk_sq (by linarith only [hL_pos])
        _ = 32 * (P.y₂ : ℝ) ^ 2 * P.L := by ring
    have h2 : 32 * (P.y₂ : ℝ) ^ 2 * P.L ≤ (P.y₂ : ℝ) ^ 2 * P.L ^ 4 / 2 := by
      have h64 : 64 * P.L ≤ P.L ^ 4 := by linarith only [hL4_ge, hL_pos]
      calc 32 * (P.y₂ : ℝ) ^ 2 * P.L
          = (P.y₂ : ℝ) ^ 2 * (64 * P.L) / 2 := by ring
        _ ≤ (P.y₂ : ℝ) ^ 2 * P.L ^ 4 / 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h64 (sq_nonneg (P.y₂ : ℝ))) zero_le_two
    linarith only [h1, h2, hH2_ge_y2]
  have hcross4 : (2 / ((2 ^ k : ℕ) : ℝ)) *
      (((2 ^ k : ℕ) : ℝ) / ((H₂ : ℝ) * η) * (2 * P.L)) ≤ 1 := by
    have hsimp : (2 / ((2 ^ k : ℕ) : ℝ)) * (((2 ^ k : ℕ) : ℝ) / ((H₂ : ℝ) * η) * (2 * P.L)) =
        4 * P.L / ((H₂ : ℝ) * η) := by field_simp [hPk_pos.ne']; ring
    rw [hsimp, div_le_one (mul_pos (Nat.cast_pos.mpr hH2_pos) hη0)]
    have hr1' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    have h1 : P.L ^ 4 / 2 ≤ (H₂ : ℝ) * |δ| := by
      have := mul_le_mul_of_nonneg_right hH2_ge_L4 hδ_pos.le
      have heq : P.L ^ 4 / (2 * |δ|) * |δ| = P.L ^ 4 / 2 := by field_simp [hδ_pos.ne']
      linarith only [this, heq]
    have h2 : (H₂ : ℝ) * |δ| ≤ (H₂ : ℝ) * η := by
      have hδ_le_η : |δ| ≤ η := by
        rw [hη_def]
        exact (one_mul |δ|).symm.trans_le (mul_le_mul_of_nonneg_right hr1' hδ_pos.le)
      exact mul_le_mul_of_nonneg_left hδ_le_η (Nat.cast_nonneg H₂)
    have h3 : 4 * P.L ≤ P.L ^ 4 / 2 := by linarith only [hL4_ge, hL_pos]
    linarith only [h1, h2, h3]
  have hinner_le5 : (Real.log (P.H : ℝ) + 1) / ((2 ^ k : ℕ) : ℝ) +
      (2 / (B_len : ℝ) + 2 / ((2 ^ k : ℕ) : ℝ)) *
        (2 * (Real.log (P.H : ℝ) + 1) +
          (1 / (((H₂ / 2 ^ k + 1 + 1 : ℕ) : ℝ) * η)) * (Real.log (1 / η) + 2)) ≤ 5 := by
    have hlog_nn : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [one_le_div hη0]; linarith only [hη12])
    have hlogH_nn : 0 ≤ Real.log (P.H : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by have := P.hH_ge; omega : 1 ≤ P.H))
    have hprod : (2 / (B_len : ℝ) + 2 / ((2 ^ k : ℕ) : ℝ)) *
        (2 * (Real.log (P.H : ℝ) + 1) +
          (1 / (((H₂ / 2 ^ k + 1 + 1 : ℕ) : ℝ) * η)) * (Real.log (1 / η) + 2)) ≤
        (16 * η + 2 / ((2 ^ k : ℕ) : ℝ)) * (4 * P.L + ((2 ^ k : ℕ) : ℝ) / ((H₂ : ℝ) * η) * (2 * P.L)) := by
      have hright_nn : 0 ≤ 2 * (Real.log (P.H : ℝ) + 1) +
          (1 / (((H₂ / 2 ^ k + 1 + 1 : ℕ) : ℝ) * η)) * (Real.log (1 / η) + 2) := by
        exact add_nonneg (by linarith only [hlogH_nn])
          (mul_nonneg (div_nonneg zero_le_one hMlo_pos.le) (by linarith only [hlog_nn]))
      have hleft_nn : 0 ≤ 16 * η + 2 / ((2 ^ k : ℕ) : ℝ) := by
        exact add_nonneg (by linarith only [hη0]) (div_nonneg zero_le_two hPk_pos.le)
      refine mul_le_mul (by linarith only [hB_inv]) ?_ hright_nn hleft_nn
      have hm := mul_le_mul hMlo_inv hlog_inv_η (by linarith only [hlog_nn])
        (div_nonneg hPk_pos.le (mul_nonneg (Nat.cast_nonneg H₂) hη0.le))
      linarith only [hm, hlogH_le]
    have hexp : (16 * η + 2 / ((2 ^ k : ℕ) : ℝ)) * (4 * P.L + ((2 ^ k : ℕ) : ℝ) / ((H₂ : ℝ) * η) * (2 * P.L)) =
        (16 * η) * (4 * P.L) + (2 / ((2 ^ k : ℕ) : ℝ)) * (4 * P.L) +
        (16 * η) * (((2 ^ k : ℕ) : ℝ) / ((H₂ : ℝ) * η) * (2 * P.L)) +
        (2 / ((2 ^ k : ℕ) : ℝ)) * (((2 ^ k : ℕ) : ℝ) / ((H₂ : ℝ) * η) * (2 * P.L)) := by ring
    linarith only [hterm1, hprod, hexp, hcross1, hcross2, hcross3, hcross4]
  have hprod_le : (Real.log (P.H : ℝ) + 1) *
      ((Real.log (P.H : ℝ) + 1) / ((2 ^ k : ℕ) : ℝ) +
        (2 / (B_len : ℝ) + 2 / ((2 ^ k : ℕ) : ℝ)) *
          (2 * (Real.log (P.H : ℝ) + 1) +
            (1 / (((H₂ / 2 ^ k + 1 + 1 : ℕ) : ℝ) * η)) * (Real.log (1 / η) + 2))) ≤
      (4 * P.L ^ ((1 : ℝ) / 2)) ^ 2 := by
    have hlog_nn : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [one_le_div hη0]; linarith only [hη12])
    have hlogH_nn : 0 ≤ Real.log (P.H : ℝ) := Real.log_nonneg (by exact_mod_cast (by have := P.hH_ge; omega : 1 ≤ P.H))
    have hinner_nn : 0 ≤ (Real.log (P.H : ℝ) + 1) / ((2 ^ k : ℕ) : ℝ) +
        (2 / (B_len : ℝ) + 2 / ((2 ^ k : ℕ) : ℝ)) *
          (2 * (Real.log (P.H : ℝ) + 1) +
            (1 / (((H₂ / 2 ^ k + 1 + 1 : ℕ) : ℝ) * η)) * (Real.log (1 / η) + 2)) := by
      have ha : 0 ≤ (Real.log (P.H : ℝ) + 1) / ((2 ^ k : ℕ) : ℝ) :=
        div_nonneg (by linarith only [hlogH_nn]) hPk_pos.le
      have hb : 0 ≤ 2 / (B_len : ℝ) + 2 / ((2 ^ k : ℕ) : ℝ) := by
        exact add_nonneg (div_nonneg zero_le_two (Nat.cast_nonneg B_len)) (div_nonneg zero_le_two hPk_pos.le)
      have hc : 0 ≤ 2 * (Real.log (P.H : ℝ) + 1) +
          (1 / (((H₂ / 2 ^ k + 1 + 1 : ℕ) : ℝ) * η)) * (Real.log (1 / η) + 2) := by
        exact add_nonneg (by linarith only [hlogH_nn])
          (mul_nonneg (div_nonneg zero_le_one hMlo_pos.le) (by linarith only [hlog_nn]))
      exact add_nonneg ha (mul_nonneg hb hc)
    have hlogH1_nn : 0 ≤ 2 * P.L := by linarith only [hL_pos]
    have h1 := mul_le_mul hlogH_le hinner_le5 hinner_nn hlogH1_nn
    have hsq : (4 * P.L ^ ((1 : ℝ) / 2)) ^ 2 = 16 * P.L := by
      rw [mul_pow, ← Real.rpow_natCast (P.L ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hL_pos.le]
      norm_num
    rw [hsq]; linarith only [h1, hL_pos]
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (by norm_num) (Real.rpow_nonneg hL_pos.le _), hprod_le⟩

private lemma fourier_sin_sum_major_tail {q X₀ : ℕ} [NeZero q]
    (P : LargeQParams X₀ q)
    (hdyadic : ∀ P₀ : ℕ, X₀ ≤ P₀ →
      (2 / 5 : ℝ) / Real.log (2 * (P₀ : ℝ)) ≤
        ∑ p ∈ (Finset.Ioc P₀ (2 * P₀)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ∧
      ∑ p ∈ (Finset.Ioc P₀ (2 * P₀)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        (3 / 2 : ℝ) / Real.log (P₀ : ℝ))
    (χ : DirichletCharacter ℂ q) (α : ℝ)
    {r : ℕ} {a : ℤ} (hr1 : 1 ≤ r) (_hrQ : r ≤ P.Q_dir) (hcop : a.natAbs.Coprime r)
    (hrR : r < P.R)
    (hδ_small : 1 / (4 * (P.R : ℝ) ^ 2 * (P.H : ℝ)) < |α - (a : ℝ) / (r : ℝ)|)
    (happrox : |α - (a : ℝ) / (r : ℝ)| ≤ 1 / ((r : ℝ) * (P.Q_dir : ℝ))) :
    let H₂ : ℕ := min P.H (max ⌊P.L ^ 4 / |α - (a : ℝ) / (r : ℝ)|⌋₊ ⌊(P.y₂ : ℝ) ^ 2 * P.L ^ 4⌋₊)
    ‖∑ h ∈ Finset.Ioc H₂ P.H, star (χ (h : ZMod q)) *
      ((Real.sin (2 * Real.pi * (h : ℝ) * α) / (h : ℝ) : ℝ) : ℂ)‖ ≤
      100 * P.L ^ ((99 : ℝ) / 100) := by
  intro H₂
  have hL_pos : 0 < P.L := by linarith [P.hL_ge]
  have hL1 : (1 : ℝ) ≤ P.L := by linarith [P.hL_ge]
  have hQdir1 : 1 ≤ P.Q_dir := by have := P.hR_ge; have := P.hQdir_ge; omega
  obtain ⟨hsetA_le, hsetB_ov⟩ := setA_and_setB_ov_bounds P
  let δ : ℝ := α - (a : ℝ) / (r : ℝ)
  have hδ_le : |δ| ≤ 1 / ((r : ℝ) * (P.Q_dir : ℝ)) := happrox
  have hR4 : (4 : ℝ) ≤ (P.R : ℝ) := by exact_mod_cast P.hR_ge
  have hHpos : (0 : ℝ) < (P.H : ℝ) := by exact_mod_cast (by have := P.hH_ge; omega)
  have hden : 0 < 4 * (P.R : ℝ) ^ 2 * (P.H : ℝ) :=
    mul_pos (mul_pos (by norm_num) (pow_pos (by linarith) 2)) hHpos
  have hδ_pos : 0 < |δ| := lt_trans (div_pos (by positivity) hden) hδ_small
  have hH2_le_H : H₂ ≤ P.H := min_le_left _ _
  by_cases hH2_eq : H₂ = P.H
  · rw [hH2_eq, Finset.Ioc_self, Finset.sum_empty, norm_zero]; positivity
  · have hH2_lt : H₂ < P.H := lt_of_le_of_ne hH2_le_H hH2_eq
    have hH2_def : H₂ = max ⌊P.L ^ 4 / |δ|⌋₊ ⌊(P.y₂ : ℝ) ^ 2 * P.L ^ 4⌋₊ := by
      dsimp [H₂, δ] at hH2_lt ⊢; omega
    have hL4_ge2 : (2 : ℝ) ≤ P.L ^ 4 := by
      calc (2 : ℝ) ≤ P.L := by linarith [P.hL_ge]
        _ = P.L ^ 1 := (pow_one _).symm
        _ ≤ P.L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
    have hH2_ge_L4 : P.L ^ 4 / (2 * |δ|) ≤ (H₂ : ℝ) := by
      have h1 : ⌊P.L ^ 4 / |δ|⌋₊ ≤ H₂ := by rw [hH2_def]; exact le_max_left _ _
      have hgt : P.L ^ 4 / |δ| - 1 < (H₂ : ℝ) := by
        have hfl := Nat.lt_floor_add_one (P.L ^ 4 / |δ|)
        have h1' : (⌊P.L ^ 4 / |δ|⌋₊ : ℝ) ≤ (H₂ : ℝ) := by exact_mod_cast h1
        linarith
      have hbig : 2 ≤ P.L ^ 4 / |δ| := by
        rw [le_div_iff₀ hδ_pos]
        have h1' : |δ| ≤ 1 := hδ_le.trans (div_le_one_of_le₀
          (by exact_mod_cast Nat.mul_pos hr1 hQdir1) (by positivity))
        have hL4 : (2 : ℝ) ≤ P.L ^ 4 := hL4_ge2
        linarith
      have : P.L ^ 4 / |δ| - 1 ≥ P.L ^ 4 / (2 * |δ|) := by
        have heq : P.L ^ 4 / |δ| - P.L ^ 4 / (2 * |δ|) = P.L ^ 4 / (2 * |δ|) := by ring
        have : 1 ≤ P.L ^ 4 / (2 * |δ|) := by
          have h2 : P.L ^ 4 / |δ| / 2 = P.L ^ 4 / (2 * |δ|) := by ring
          rw [← h2]; linarith
        linarith
      linarith
    have hH2_ge_y2 : (P.y₂ : ℝ) ^ 2 * P.L ^ 4 / 2 ≤ (H₂ : ℝ) := by
      have h1 : ⌊(P.y₂ : ℝ) ^ 2 * P.L ^ 4⌋₊ ≤ H₂ := by rw [hH2_def]; exact le_max_right _ _
      have hgt : (P.y₂ : ℝ) ^ 2 * P.L ^ 4 - 1 < (H₂ : ℝ) := by
        have hfl := Nat.lt_floor_add_one ((P.y₂ : ℝ) ^ 2 * P.L ^ 4)
        have h1' : (⌊(P.y₂ : ℝ) ^ 2 * P.L ^ 4⌋₊ : ℝ) ≤ (H₂ : ℝ) := by exact_mod_cast h1
        linarith
      have hy2_ge1 : (1 : ℝ) ≤ (P.y₂ : ℝ) := by
        rw [P.hy₂_def]; exact_mod_cast Nat.one_le_two_pow
      have hy2sq : (1 : ℝ) ≤ (P.y₂ : ℝ) ^ 2 := by nlinarith
      have hL4 : (2 : ℝ) ≤ P.L ^ 4 := hL4_ge2
      have hprod2 : (2 : ℝ) ≤ (P.y₂ : ℝ) ^ 2 * P.L ^ 4 := by nlinarith
      linarith
    have hH2_pos : 1 ≤ H₂ := by
      have h1 : (1 : ℝ) ≤ (H₂ : ℝ) := by
        have hy2_ge1 : (1 : ℝ) ≤ (P.y₂ : ℝ) := by rw [P.hy₂_def]; exact_mod_cast Nat.one_le_two_pow
        have hy2sq : (1 : ℝ) ≤ (P.y₂ : ℝ) ^ 2 := by nlinarith
        have hL4 : (2 : ℝ) ≤ P.L ^ 4 := hL4_ge2
        have hprod2 : (1 : ℝ) ≤ (P.y₂ : ℝ) ^ 2 * P.L ^ 4 / 2 := by nlinarith
        linarith
      exact_mod_cast h1
    let η : ℝ := (r : ℝ) * |δ|
    let B_len : ℕ := ⌊1 / (4 * η)⌋₊
    have hη0 : 0 < η := mul_pos (Nat.cast_pos.mpr hr1) hδ_pos
    have hη_le_Q : η ≤ 1 / (P.Q_dir : ℝ) := by
      dsimp [η]
      have h1 := mul_le_mul_of_nonneg_left hδ_le (Nat.cast_nonneg r)
      have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have heq : (r : ℝ) * (1 / ((r : ℝ) * (P.Q_dir : ℝ))) = 1 / (P.Q_dir : ℝ) := by
        field_simp [hr_ne]
      linarith
    have hQ_ge8 : (8 : ℝ) ≤ (P.Q_dir : ℝ) := by
      have : 8 ≤ P.Q_dir := by have := P.hR_ge; have := P.hQdir_ge; omega
      exact_mod_cast this
    have hη12 : η ≤ 1 / 2 := hη_le_Q.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
    have h14η_ge2 : (2 : ℝ) ≤ 1 / (4 * η) := by
      rw [le_div_iff₀ (by positivity)]
      have : 8 * η ≤ 8 / (P.Q_dir : ℝ) := by
        have := mul_le_mul_of_nonneg_left hη_le_Q (by norm_num : (0 : ℝ) ≤ 8)
        rwa [mul_one_div] at this
      have : 8 / (P.Q_dir : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hQ_ge8
      linarith
    have hB_ge : 1 / (8 * η) ≤ (B_len : ℝ) := by
      have hgt : 1 / (4 * η) - 1 < (B_len : ℝ) := by
        have := Nat.lt_floor_add_one (1 / (4 * η)); linarith
      have : 1 / (4 * η) - 1 / (8 * η) = 1 / (8 * η) := by ring
      linarith
    have hB1 : 1 ≤ B_len := by
      have : (1 : ℝ) ≤ (B_len : ℝ) := by
        have := Nat.lt_floor_add_one (1 / (4 * η)); linarith
      exact_mod_cast this
    have hB_le : (B_len : ℝ) ≤ 1 / (4 * η) := Nat.floor_le (by positivity)
    have hsep : ∀ d₁ d₂ : ℕ, d₁ ≠ d₂ → Int.natAbs ((d₁ : ℤ) - (d₂ : ℤ)) < B_len →
        η ≤ distToInt (((d₁ : ℤ) - (d₂ : ℤ) : ℝ) * α) := by
      intro d₁ d₂ hne hlt
      let d : ℤ := (d₁ : ℤ) - (d₂ : ℤ)
      have hd_ne : d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
      have hd_lt : |(d : ℝ)| < 1 / (4 * η) := by
        have hlt' : d.natAbs < B_len := hlt
        have h1 : (d.natAbs : ℝ) < (B_len : ℝ) := by exact_mod_cast hlt'
        have h2 : |(d : ℝ)| = (d.natAbs : ℝ) := by exact_mod_cast (Nat.cast_natAbs d).symm
        linarith
      have hsplit : (d : ℝ) * α = (d : ℝ) * (a : ℝ) / (r : ℝ) + (d : ℝ) * δ := by
        dsimp [δ]; ring
      rw [show (((d₁ : ℤ) - (d₂ : ℤ) : ℝ) * α) = (d : ℝ) * α by dsimp [d]; push_cast; rfl, hsplit]
      by_cases hdvd : (r : ℤ) ∣ d
      · rcases hdvd with ⟨k, hk⟩
        have hk_ne : k ≠ 0 := by intro h0; rw [h0, mul_zero] at hk; exact hd_ne hk
        have hka : (d : ℝ) * (a : ℝ) / (r : ℝ) = ((k * a : ℤ) : ℝ) := by
          rw [hk]; push_cast
          have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hr_ne]
        rw [hka, add_comm, distToInt_add_int]
        have hdδ_le : |(d : ℝ) * δ| ≤ 1 / 2 := by
          rw [abs_mul]
          have hr1' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
          calc
            |(d : ℝ)| * |δ| ≤ (1 / (4 * η)) * |δ| :=
              mul_le_mul_of_nonneg_right hd_lt.le (abs_nonneg _)
            _ = 1 / (4 * (r : ℝ)) := by dsimp [η]; field_simp [hδ_pos.ne']
            _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
        rw [distToInt_eq_abs_of_abs_le_half hdδ_le, abs_mul]
        have hd_ge_r : (r : ℝ) ≤ |(d : ℝ)| := by
          rw [hk, Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_pos (Nat.cast_pos.mpr hr1)]
          have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
          nlinarith [Nat.cast_nonneg (α := ℝ) r]
        dsimp [η]
        exact mul_le_mul_of_nonneg_right hd_ge_r (abs_nonneg _)
      · have hrat := distToInt_rat_ge hr1 hcop hdvd
        have htri := distToInt_add_ge ((d : ℝ) * (a : ℝ) / (r : ℝ)) ((d : ℝ) * δ)
        have hdδ_le : |(d : ℝ) * δ| ≤ 1 / (4 * (r : ℝ)) := by
          rw [abs_mul]
          calc
            |(d : ℝ)| * |δ| ≤ (1 / (4 * η)) * |δ| :=
              mul_le_mul_of_nonneg_right hd_lt.le (abs_nonneg _)
            _ = 1 / (4 * (r : ℝ)) := by dsimp [η]; field_simp [hδ_pos.ne']
        have hη_le_r : η ≤ 3 / (4 * (r : ℝ)) := by
          have h8r : 8 * (r : ℝ) ≤ (P.Q_dir : ℝ) := by
            have : 8 * r ≤ P.Q_dir := le_trans (Nat.mul_le_mul_left 8 hrR.le) P.hQdir_ge
            exact_mod_cast this
          have h1 : 1 / (P.Q_dir : ℝ) ≤ 1 / (8 * (r : ℝ)) :=
            one_div_le_one_div_of_le (by positivity) h8r
          have h2 : 1 / (8 * (r : ℝ)) ≤ 3 / (4 * (r : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
            linarith
          linarith
        have h34 : 1 / (r : ℝ) - 1 / (4 * (r : ℝ)) = 3 / (4 * (r : ℝ)) := by
          have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hr_ne]; ring
        linarith
    have hbilin := bilinear_sin_sum_bound χ P.hH_ge hH2_lt P.hK1_ge2 P.hK1_lt_K2
      (by rw [← P.hy₁_def]; exact P.hX0_le)
      P.hK2_logH hB1 hdyadic hη0 hη12 hsep
    have hH2_ne0 : H₂ ≠ 0 := by omega
    simp only [hH2_ne0, ite_false] at hbilin
    have hlog_inv_η : Real.log (1 / η) + 2 ≤ 2 * P.L := by
      have h1η_le : 1 / η ≤ 4 * (P.R : ℝ) ^ 2 * (P.H : ℝ) := by
        rw [div_le_iff₀ hη0]
        have hr1' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        have h1 : 1 ≤ 4 * (P.R : ℝ) ^ 2 * (P.H : ℝ) * |δ| :=
          ((div_lt_iff₀ (by positivity)).mp hδ_small |>.trans_eq (by ring)).le
        calc (1 : ℝ) ≤ (4 * (P.R : ℝ) ^ 2 * (P.H : ℝ) * |δ|) * 1 := by linarith
          _ ≤ (4 * (P.R : ℝ) ^ 2 * (P.H : ℝ) * |δ|) * (r : ℝ) :=
            mul_le_mul_of_nonneg_left hr1' (by positivity)
          _ = 4 * (P.R : ℝ) ^ 2 * (P.H : ℝ) * η := by dsimp [η]; ring
      have hlog_le := Real.log_le_log (by positivity) h1η_le
      linarith [P.hlog_4R2H]
    have hshell_tail := major_tail_shell_le P hr1 hδ_pos hη0 hη12 rfl hη_le_Q
      hB_ge hH2_pos hH2_ge_L4 hH2_ge_y2 hlog_inv_η
    have hsum_tail : ∑ k ∈ Finset.Ico P.K₁ P.K₂,
        Real.sqrt ((Real.log (P.H : ℝ) + 1) *
          ((Real.log (P.H : ℝ) + 1) / ((2 ^ k : ℕ) : ℝ) +
            (2 / (B_len : ℝ) + 2 / ((2 ^ k : ℕ) : ℝ)) *
              (2 * (Real.log (P.H : ℝ) + 1) +
                (1 / (((H₂ / 2 ^ k + 1 + 1 : ℕ) : ℝ) * η)) * (Real.log (1 / η) + 2)))) ≤
        4 * P.L ^ ((99 : ℝ) / 100) := by
      have h1 := Finset.sum_le_sum hshell_tail
      simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h1
      have hcard : ((P.K₂ - P.K₁ : ℕ) : ℝ) ≤ P.L ^ ((11 : ℝ) / 200) :=
        (by exact_mod_cast Nat.sub_le P.K₂ P.K₁ : ((P.K₂ - P.K₁ : ℕ) : ℝ) ≤ (P.K₂ : ℝ)).trans P.hK2_hi
      have hpow : P.L ^ ((11 : ℝ) / 200) * P.L ^ ((1 : ℝ) / 2) ≤ P.L ^ ((99 : ℝ) / 100) := by
        rw [← Real.rpow_add hL_pos]
        exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      calc
        _ ≤ ((P.K₂ - P.K₁ : ℕ) : ℝ) * (4 * P.L ^ ((1 : ℝ) / 2)) := h1
        _ ≤ P.L ^ ((11 : ℝ) / 200) * (4 * P.L ^ ((1 : ℝ) / 2)) := by gcongr
        _ = 4 * (P.L ^ ((11 : ℝ) / 200) * P.L ^ ((1 : ℝ) / 2)) := by ring
        _ ≤ 4 * P.L ^ ((99 : ℝ) / 100) := by gcongr
    have hL99_nn : 0 ≤ P.L ^ ((99 : ℝ) / 100) := Real.rpow_nonneg hL_pos.le _
    refine hbilin.trans ?_
    have hadd : Real.exp 1 * (1 + Real.log (P.H : ℝ)) *
          Real.exp (-(2 / 5 : ℝ) * Real.log ((P.K₂ : ℝ) / ((P.K₁ : ℝ) + 1))) +
        (Real.log (P.H : ℝ) + 1) * (18 / (P.K₁ : ℝ)) +
        15 * (Real.log (P.K₂ : ℝ) + 1) +
        ∑ k ∈ Finset.Ico P.K₁ P.K₂,
          Real.sqrt ((Real.log (P.H : ℝ) + 1) *
            ((Real.log (P.H : ℝ) + 1) / ((2 ^ k : ℕ) : ℝ) +
              (2 / (B_len : ℝ) + 2 / ((2 ^ k : ℕ) : ℝ)) *
                (2 * (Real.log (P.H : ℝ) + 1) +
                  (1 / (((H₂ / 2 ^ k + 1 + 1 : ℕ) : ℝ) * η)) * (Real.log (1 / η) + 2)))) ≤
        20 * P.L ^ ((99 : ℝ) / 100) + 72 * P.L ^ ((99 : ℝ) / 100) +
          P.L ^ ((99 : ℝ) / 100) + 4 * P.L ^ ((99 : ℝ) / 100) := by
      exact add_le_add (add_le_add (add_le_add hsetA_le hsetB_ov) P.hlog_K2) hsum_tail
    have hsum_coeff : 20 * P.L ^ ((99 : ℝ) / 100) + 72 * P.L ^ ((99 : ℝ) / 100) +
        P.L ^ ((99 : ℝ) / 100) + 4 * P.L ^ ((99 : ℝ) / 100) ≤ 100 * P.L ^ ((99 : ℝ) / 100) := by
      linarith only [hL99_nn]
    exact hadd.trans hsum_coeff

private lemma fourier_sin_sum_large_q {q X₀ : ℕ} [NeZero q] (hq : Nat.Prime q)
    (P : LargeQParams X₀ q)
    (hdyadic : ∀ P₀ : ℕ, X₀ ≤ P₀ →
      (2 / 5 : ℝ) / Real.log (2 * (P₀ : ℝ)) ≤
        ∑ p ∈ (Finset.Ioc P₀ (2 * P₀)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ∧
      ∑ p ∈ (Finset.Ioc P₀ (2 * P₀)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        (3 / 2 : ℝ) / Real.log (P₀ : ℝ))
    {χ : DirichletCharacter ℂ q} (hχ3 : χ ^ 3 = 1) (K : ℕ) :
    ‖∑ h ∈ Finset.Icc 1 P.H, star (χ (h : ZMod q)) *
      ((Real.sin (2 * Real.pi * (h : ℝ) * (K : ℝ) / (q : ℝ)) / (h : ℝ) : ℝ) : ℂ)‖ ≤
      (Real.exp 27 + 200) * P.L ^ ((99 : ℝ) / 100) := by
  let α : ℝ := (K : ℝ) / (q : ℝ)
  have harg : ∀ h : ℕ, 2 * Real.pi * (h : ℝ) * (K : ℝ) / (q : ℝ) =
      2 * Real.pi * (h : ℝ) * α := fun h => by dsimp [α]; ring
  simp_rw [harg]
  have hL_pos : 0 < P.L := by linarith [P.hL_ge]
  have hL1 : (1 : ℝ) ≤ P.L := by linarith [P.hL_ge]
  have hQdir1 : 1 ≤ P.Q_dir := by have := P.hR_ge; have := P.hQdir_ge; omega
  obtain ⟨r, a, hr1, hrQ, hcop, happrox⟩ := dirichlet_approx α hQdir1
  let δ : ℝ := α - (a : ℝ) / (r : ℝ)
  have hδ_le : |δ| ≤ 1 / ((r : ℝ) * (P.Q_dir : ℝ)) := happrox
  -- Helper: major-arc bound for `∑_{h ∈ Icc 1 H₁} star (χ h) * sin (2π h a / r) / h` when `H₁ ≤ P.H`, `r < P.R`.
  have hmajor_main : ∀ (H₁ : ℕ), H₁ ≤ P.H → r < P.R →
      ‖∑ h ∈ Finset.Icc 1 H₁, star (χ (h : ZMod q)) *
        ((Real.sin (2 * Real.pi * (h : ℝ) * ((a : ℝ) / (r : ℝ))) / (h : ℝ) : ℝ) : ℂ)‖ ≤
      Real.exp 27 * P.L ^ ((99 : ℝ) / 100) := by
    intro H₁ hH1_le hrR
    by_cases hsmall : H₁ < 8
    · have h8 : ‖∑ h ∈ Finset.Icc 1 H₁, star (χ (h : ZMod q)) *
          ((Real.sin (2 * Real.pi * (h : ℝ) * ((a : ℝ) / (r : ℝ))) / (h : ℝ) : ℝ) : ℂ)‖ ≤ 8 := by
        refine (norm_sum_le _ _).trans ?_
        calc
          ∑ h ∈ Finset.Icc 1 H₁,
              ‖star (χ (h : ZMod q)) *
                ((Real.sin (2 * Real.pi * (h : ℝ) * ((a : ℝ) / (r : ℝ))) / (h : ℝ) : ℝ) : ℂ)‖
            ≤ ∑ _h ∈ Finset.Icc 1 H₁, (1 : ℝ) := by
              refine Finset.sum_le_sum fun h hh => ?_
              have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hh).1
              have hhpos : (0 : ℝ) < (h : ℝ) := by linarith
              rw [norm_mul, norm_star]
              have hsin1 :
                  ‖((Real.sin (2 * Real.pi * (h : ℝ) * ((a : ℝ) / (r : ℝ))) / (h : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
                rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hhpos]
                calc |Real.sin (2 * Real.pi * (h : ℝ) * ((a : ℝ) / (r : ℝ)))| / (h : ℝ)
                    ≤ 1 / (h : ℝ) :=
                  div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hhpos.le
                _ ≤ 1 := (div_le_one hhpos).mpr hh1
              exact (mul_le_mul (DirichletCharacter.norm_le_one χ _) hsin1
                (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
          _ = ((Finset.Icc 1 H₁).card : ℝ) := by simp
          _ ≤ 8 := by rw [Nat.card_Icc]; exact_mod_cast (by omega : H₁ + 1 - 1 ≤ 8)
      have he27 : (8 : ℝ) ≤ Real.exp 27 := by linarith [Real.add_one_le_exp (27 : ℝ)]
      have hL99 : (1 : ℝ) ≤ P.L ^ ((99 : ℝ) / 100) := Real.one_le_rpow hL1 (by norm_num)
      nlinarith
    · push Not at hsmall
      have hx_ge : Real.exp 2 ≤ (H₁ : ℝ) := by
        have he2 : Real.exp 2 ≤ 8 := by
          have h1 : Real.exp 1 ≤ 2.72 := (Real.exp_one_lt_d9.trans (by norm_num)).le
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          nlinarith [Real.exp_pos 1]
        have h8 : (8 : ℝ) ≤ (H₁ : ℝ) := by exact_mod_cast hsmall
        linarith
      have hmaj := major_arc_sin_sum_bound hq hχ3 hr1 hcop hx_ge
      rw [Nat.floor_natCast] at hmaj
      have harg_eq : ∀ h : ℕ, 2 * Real.pi * (h : ℝ) * ((a : ℝ) / (r : ℝ)) =
          2 * Real.pi * (h : ℝ) * (a : ℝ) / (r : ℝ) := fun h => by ring
      simp_rw [harg_eq]
      have hlogH1_le : Real.log (H₁ : ℝ) ≤ P.L :=
        (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hH1_le)).trans P.hH_log_hi
      have hlogH1_ge2 : 2 ≤ Real.log (H₁ : ℝ) :=
        (Real.le_log_iff_exp_le (Nat.cast_pos.mpr (by omega))).mpr hx_ge
      have hr_le_R : (r : ℝ) ≤ (P.R : ℝ) := by exact_mod_cast hrR.le
      have hlogr_le : Real.log (r : ℝ) ≤ Real.log (P.R : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hr1) hr_le_R
      have hloglog_le : Real.log (Real.log (H₁ : ℝ)) ≤ Real.log P.L :=
        Real.log_le_log (by linarith) hlogH1_le
      have hpow_R : (P.R : ℝ) ^ ((11 : ℝ) / 18) ≤ P.L ^ ((11 : ℝ) / 120) := by
        calc
          (P.R : ℝ) ^ ((11 : ℝ) / 18) ≤ (P.L ^ ((3 : ℝ) / 20)) ^ ((11 : ℝ) / 18) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) P.hR_hi (by norm_num)
          _ = P.L ^ ((11 : ℝ) / 120) := by
            rw [← Real.rpow_mul hL_pos.le]; norm_num
      have hcomb : P.L ^ ((8 : ℝ) / 9) * P.L ^ ((11 : ℝ) / 120) * P.L ^ ((1 : ℝ) / 200) ≤
          P.L ^ ((99 : ℝ) / 100) := by
        rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]
        exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      calc
        ‖∑ h ∈ Finset.Icc 1 H₁, star (χ (h : ZMod q)) *
            ((Real.sin (2 * Real.pi * (h : ℝ) * (a : ℝ) / (r : ℝ)) / (h : ℝ) : ℝ) : ℂ)‖
          ≤ Real.exp 27 * (Real.log (H₁ : ℝ)) ^ ((8 : ℝ) / 9) *
              (Real.log (Real.log (H₁ : ℝ)) + 2) * (r : ℝ) ^ ((11 : ℝ) / 18) *
              (Real.log (r : ℝ) + 1) := hmaj
        _ ≤ Real.exp 27 * P.L ^ ((8 : ℝ) / 9) * (Real.log P.L + 2) *
              (P.R : ℝ) ^ ((11 : ℝ) / 18) * (Real.log (P.R : ℝ) + 1) := by
            have h1 : (Real.log (H₁ : ℝ)) ^ ((8 : ℝ) / 9) ≤ P.L ^ ((8 : ℝ) / 9) :=
              Real.rpow_le_rpow (by linarith) hlogH1_le (by norm_num)
            have h2 : (r : ℝ) ^ ((11 : ℝ) / 18) ≤ (P.R : ℝ) ^ ((11 : ℝ) / 18) :=
              Real.rpow_le_rpow (Nat.cast_nonneg r) hr_le_R (by norm_num)
            have h3 : 0 ≤ Real.log (Real.log (H₁ : ℝ)) + 2 := by
              linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ Real.log (H₁ : ℝ))]
            have h4 : 0 ≤ Real.log (r : ℝ) + 1 := by
              linarith [Real.log_nonneg (by exact_mod_cast hr1 : (1 : ℝ) ≤ (r : ℝ))]
            have h5 : 0 ≤ Real.log P.L + 2 := by
              linarith [Real.log_nonneg hL1]
            gcongr
        _ = Real.exp 27 * (P.L ^ ((8 : ℝ) / 9) * (P.R : ℝ) ^ ((11 : ℝ) / 18) *
              ((Real.log P.L + 2) * (Real.log (P.R : ℝ) + 1))) := by ring
        _ ≤ Real.exp 27 * (P.L ^ ((8 : ℝ) / 9) * P.L ^ ((11 : ℝ) / 120) * P.L ^ ((1 : ℝ) / 200)) := by
            have hnn1 : 0 ≤ (Real.log P.L + 2) * (Real.log (P.R : ℝ) + 1) :=
              mul_nonneg (by linarith [Real.log_nonneg hL1])
                (by linarith [Real.log_nonneg (by exact_mod_cast (by have := P.hR_ge; omega : 1 ≤ P.R) : (1 : ℝ) ≤ (P.R : ℝ))])
            gcongr
            exact P.hlog_R_L
        _ ≤ Real.exp 27 * P.L ^ ((99 : ℝ) / 100) := by gcongr
  -- Now split into Minor arc (`P.R ≤ r`) and Major arc (`r < P.R`).
  by_cases hminor : P.R ≤ r
  · exact fourier_sin_sum_minor_arc P hdyadic χ α hr1 hrQ hcop happrox hminor
  · -- **MAJOR ARC** (`1 ≤ r < P.R`):
    push Not at hminor
    by_cases hδ_small : |δ| ≤ 1 / (4 * (P.R : ℝ) ^ 2 * (P.H : ℝ))
    · -- Subcase 2a: `|δ|` is tiny — perturb all `h ∈ Icc 1 P.H` directly to `a / r`.
      have hpert := sin_perturbation_sum_bound χ P.H α ((a : ℝ) / (r : ℝ))
      have hpert_le : 2 * Real.pi * (P.H : ℝ) * |α - (a : ℝ) / (r : ℝ)| ≤ 2 := by
        have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
        have hR4 : (4 : ℝ) ≤ (P.R : ℝ) := by exact_mod_cast P.hR_ge
        calc
          2 * Real.pi * (P.H : ℝ) * |δ|
            ≤ 2 * 4 * (P.H : ℝ) * (1 / (4 * (P.R : ℝ) ^ 2 * (P.H : ℝ))) := by gcongr
          _ = 2 / (P.R : ℝ) ^ 2 := by
            have hH_ne : (P.H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := P.hH_ge; omega)
            field_simp [hH_ne]
          _ ≤ 2 := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith
      have hmaj := hmajor_main P.H le_rfl hminor
      have htri := norm_add_le
        ((∑ h ∈ Finset.Icc 1 P.H, star (χ (h : ZMod q)) *
            ((Real.sin (2 * Real.pi * (h : ℝ) * α) / (h : ℝ) : ℝ) : ℂ)) -
         (∑ h ∈ Finset.Icc 1 P.H, star (χ (h : ZMod q)) *
            ((Real.sin (2 * Real.pi * (h : ℝ) * ((a : ℝ) / (r : ℝ))) / (h : ℝ) : ℝ) : ℂ)))
        (∑ h ∈ Finset.Icc 1 P.H, star (χ (h : ZMod q)) *
          ((Real.sin (2 * Real.pi * (h : ℝ) * ((a : ℝ) / (r : ℝ))) / (h : ℝ) : ℝ) : ℂ))
      rw [sub_add_cancel] at htri
      have hL99 : (1 : ℝ) ≤ P.L ^ ((99 : ℝ) / 100) := Real.one_le_rpow hL1 (by norm_num)
      linarith
    · -- Subcase 2b: `|δ| > 1 / (4 * R^2 * H)` — split `Icc 1 H` at `H₁ ≤ H₂ ≤ H`.
      push Not at hδ_small
      have hR4 : (4 : ℝ) ≤ (P.R : ℝ) := by exact_mod_cast P.hR_ge
      have hHpos : (0 : ℝ) < (P.H : ℝ) := by exact_mod_cast (by have := P.hH_ge; omega)
      have hden : 0 < 4 * (P.R : ℝ) ^ 2 * (P.H : ℝ) :=
        mul_pos (mul_pos (by norm_num) (pow_pos (by linarith) 2)) hHpos
      have hδ_pos : 0 < |δ| := lt_trans (div_pos (by positivity) hden) hδ_small
      let H₁ : ℕ := min P.H ⌊1 / (4 * (P.R : ℝ) ^ 2 * |δ|)⌋₊
      let H₂ : ℕ := min P.H (max ⌊P.L ^ 4 / |δ|⌋₊ ⌊(P.y₂ : ℝ) ^ 2 * P.L ^ 4⌋₊)
      have hH1_le_H2 : H₁ ≤ H₂ := by
        dsimp [H₁, H₂]
        refine min_le_min_left P.H ?_
        refine le_trans ?_ (le_max_left _ _)
        apply Nat.floor_mono
        have h4R2 : (1 : ℝ) ≤ 4 * (P.R : ℝ) ^ 2 := by nlinarith
        have hL4 : (1 : ℝ) ≤ P.L ^ 4 := one_le_pow₀ hL1
        have hprod : 1 ≤ P.L ^ 4 * (4 * (P.R : ℝ) ^ 2) := by
          calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
            _ ≤ P.L ^ 4 * (4 * (P.R : ℝ) ^ 2) := mul_le_mul hL4 h4R2 zero_le_one (by positivity)
        have hmul := mul_le_mul_of_nonneg_right hprod hδ_pos.le
        rw [div_le_div_iff₀ (by positivity) hδ_pos]
        calc 1 * |δ| ≤ P.L ^ 4 * (4 * (P.R : ℝ) ^ 2) * |δ| := hmul
          _ = P.L ^ 4 * (4 * (P.R : ℝ) ^ 2 * |δ|) := by ring
      have hH2_le_H : H₂ ≤ P.H := min_le_left _ _
      -- Split `Icc 1 H = Icc 1 H₁ ∪ Ioc H₁ H₂ ∪ Ioc H₂ H`.
      have hsplit3 : ∀ f : ℕ → ℂ,
          ∑ h ∈ Finset.Icc 1 P.H, f h =
            (∑ h ∈ Finset.Icc 1 H₁, f h) + (∑ h ∈ Finset.Ioc H₁ H₂, f h) +
            ∑ h ∈ Finset.Ioc H₂ P.H, f h := by
        intro f
        have hd1 : Disjoint (Finset.Icc 1 H₁) (Finset.Ioc H₁ H₂) :=
          Finset.disjoint_left.mpr fun h h1 h2 => by
            simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
        have hd2 : Disjoint (Finset.Icc 1 H₁ ∪ Finset.Ioc H₁ H₂) (Finset.Ioc H₂ P.H) :=
          Finset.disjoint_left.mpr fun h h1 h2 => by
            simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
            rcases h1 with h1 | h1 <;> omega
        have hu : Finset.Icc 1 P.H = (Finset.Icc 1 H₁ ∪ Finset.Ioc H₁ H₂) ∪ Finset.Ioc H₂ P.H := by
          ext h; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
        rw [hu, Finset.sum_union hd2, Finset.sum_union hd1]
      rw [hsplit3]
      -- Piece 1: `Icc 1 H₁` via perturbation + `hmajor_main`.
      have hpiece1 : ‖∑ h ∈ Finset.Icc 1 H₁, star (χ (h : ZMod q)) *
            ((Real.sin (2 * Real.pi * (h : ℝ) * α) / (h : ℝ) : ℝ) : ℂ)‖ ≤
          Real.exp 27 * P.L ^ ((99 : ℝ) / 100) + 2 := by
        have hpert := sin_perturbation_sum_bound χ H₁ α ((a : ℝ) / (r : ℝ))
        have hH1_bound : (H₁ : ℝ) ≤ 1 / (4 * (P.R : ℝ) ^ 2 * |δ|) := by
          have h1 : H₁ ≤ ⌊1 / (4 * (P.R : ℝ) ^ 2 * |δ|)⌋₊ := min_le_right _ _
          exact (by exact_mod_cast h1 : (H₁ : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
        have hpert_le : 2 * Real.pi * (H₁ : ℝ) * |α - (a : ℝ) / (r : ℝ)| ≤ 2 := by
          have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
          have hR4 : (4 : ℝ) ≤ (P.R : ℝ) := by exact_mod_cast P.hR_ge
          calc
            2 * Real.pi * (H₁ : ℝ) * |δ|
              ≤ 2 * 4 * (1 / (4 * (P.R : ℝ) ^ 2 * |δ|)) * |δ| := by gcongr
            _ = 2 / (P.R : ℝ) ^ 2 := by field_simp [hδ_pos.ne']
            _ ≤ 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
        have hmaj := hmajor_main H₁ (hH1_le_H2.trans hH2_le_H) hminor
        have htri := norm_add_le
          ((∑ h ∈ Finset.Icc 1 H₁, star (χ (h : ZMod q)) *
              ((Real.sin (2 * Real.pi * (h : ℝ) * α) / (h : ℝ) : ℝ) : ℂ)) -
           (∑ h ∈ Finset.Icc 1 H₁, star (χ (h : ZMod q)) *
              ((Real.sin (2 * Real.pi * (h : ℝ) * ((a : ℝ) / (r : ℝ))) / (h : ℝ) : ℝ) : ℂ)))
          (∑ h ∈ Finset.Icc 1 H₁, star (χ (h : ZMod q)) *
            ((Real.sin (2 * Real.pi * (h : ℝ) * ((a : ℝ) / (r : ℝ))) / (h : ℝ) : ℝ) : ℂ))
        rw [sub_add_cancel] at htri
        linarith
      -- Piece 2: `Ioc H₁ H₂` via `sum_inv_Ioc_le_log_add_one`.
      have hpiece2 : ‖∑ h ∈ Finset.Ioc H₁ H₂, star (χ (h : ZMod q)) *
            ((Real.sin (2 * Real.pi * (h : ℝ) * α) / (h : ℝ) : ℝ) : ℂ)‖ ≤
          P.L ^ ((99 : ℝ) / 100) := by
        by_cases hemp : H₁ = H₂
        · rw [hemp, Finset.Ioc_self, Finset.sum_empty, norm_zero]; positivity
        · have hlt : H₁ < H₂ := lt_of_le_of_ne hH1_le_H2 hemp
          have hH1_lt_H : H₁ < P.H := lt_of_lt_of_le hlt hH2_le_H
          have hH1_eq : H₁ = ⌊1 / (4 * (P.R : ℝ) ^ 2 * |δ|)⌋₊ := by
            dsimp [H₁] at hH1_lt_H ⊢; omega
          have hH1_gt : 1 / (4 * (P.R : ℝ) ^ 2 * |δ|) < ((H₁ + 1 : ℕ) : ℝ) := by
            rw [hH1_eq]; push_cast; exact Nat.lt_floor_add_one _
          have hH2_le : (H₂ : ℝ) ≤ max (P.L ^ 4 / |δ|) ((P.y₂ : ℝ) ^ 2 * P.L ^ 4) := by
            have h1 : H₂ ≤ max ⌊P.L ^ 4 / |δ|⌋₊ ⌊(P.y₂ : ℝ) ^ 2 * P.L ^ 4⌋₊ := min_le_right _ _
            rcases le_total ⌊P.L ^ 4 / |δ|⌋₊ ⌊(P.y₂ : ℝ) ^ 2 * P.L ^ 4⌋₊ with hle | hle
            · rw [max_eq_right hle] at h1
              exact ((by exact_mod_cast h1 : (H₂ : ℝ) ≤ _).trans (Nat.floor_le (by positivity))).trans (le_max_right _ _)
            · rw [max_eq_left hle] at h1
              exact ((by exact_mod_cast h1 : (H₂ : ℝ) ≤ _).trans (Nat.floor_le (by positivity))).trans (le_max_left _ _)
          have htri : ‖∑ h ∈ Finset.Ioc H₁ H₂, star (χ (h : ZMod q)) *
                ((Real.sin (2 * Real.pi * (h : ℝ) * α) / (h : ℝ) : ℝ) : ℂ)‖ ≤
              ∑ h ∈ Finset.Ioc H₁ H₂, (1 : ℝ) / (h : ℝ) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h hh => ?_)
            have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Ioc.mp hh).1; omega)
            rw [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hh_pos]
            have h1 : ‖χ (h : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
            have h2 : |Real.sin (2 * Real.pi * (h : ℝ) * α)| / (h : ℝ) ≤ 1 / (h : ℝ) :=
              div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hh_pos.le
            calc
              ‖χ (h : ZMod q)‖ * (|Real.sin (2 * Real.pi * (h : ℝ) * α)| / (h : ℝ))
                ≤ 1 * (1 / (h : ℝ)) := mul_le_mul h1 h2 (by positivity) zero_le_one
              _ = 1 / (h : ℝ) := one_mul _
          have hsum_le := htri.trans (sum_inv_Ioc_le_log_add_one H₁ H₂ hlt)
          rcases le_total (P.L ^ 4 / |δ|) ((P.y₂ : ℝ) ^ 2 * P.L ^ 4) with hcase | hcase
          · rw [max_eq_right hcase] at hH2_le
            have hratio : (H₂ : ℝ) / ((H₁ + 1 : ℕ) : ℝ) ≤ (P.y₂ : ℝ) ^ 2 * P.L ^ 4 := by
              have h1 : (1 : ℝ) ≤ ((H₁ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos H₁
              exact (div_le_self (Nat.cast_nonneg _) h1).trans hH2_le
            have hlog_le : Real.log ((H₂ : ℝ) / ((H₁ + 1 : ℕ) : ℝ)) ≤
                Real.log ((P.y₂ : ℝ) ^ 2 * P.L ^ 4) :=
              Real.log_le_log (div_pos (Nat.cast_pos.mpr (by omega)) (by positivity)) hratio
            linarith [P.hlog_y2]
          · rw [max_eq_left hcase] at hH2_le
            have hratio : (H₂ : ℝ) / ((H₁ + 1 : ℕ) : ℝ) ≤ 4 * (P.R : ℝ) ^ 2 * P.L ^ 4 := by
              calc
                (H₂ : ℝ) / ((H₁ + 1 : ℕ) : ℝ)
                  ≤ (P.L ^ 4 / |δ|) / (1 / (4 * (P.R : ℝ) ^ 2 * |δ|)) :=
                    div_le_div₀ (by positivity) hH2_le (by positivity) hH1_gt.le
                _ = 4 * (P.R : ℝ) ^ 2 * P.L ^ 4 := by field_simp [hδ_pos.ne']
            have hlog_le : Real.log ((H₂ : ℝ) / ((H₁ + 1 : ℕ) : ℝ)) ≤
                Real.log (4 * (P.R : ℝ) ^ 2 * P.L ^ 4) :=
              Real.log_le_log (div_pos (Nat.cast_pos.mpr (by omega)) (by positivity)) hratio
            linarith [P.hlog_4R2L4]
      have hpiece3 : ‖∑ h ∈ Finset.Ioc H₂ P.H, star (χ (h : ZMod q)) *
            ((Real.sin (2 * Real.pi * (h : ℝ) * α) / (h : ℝ) : ℝ) : ℂ)‖ ≤
          100 * P.L ^ ((99 : ℝ) / 100) :=
        fourier_sin_sum_major_tail P hdyadic χ α hr1 hrQ hcop hminor hδ_small happrox
      -- Combine Pieces 1, 2, 3.
      have htri1 := norm_add_le
        ((∑ h ∈ Finset.Icc 1 H₁, star (χ (h : ZMod q)) *
            ((Real.sin (2 * Real.pi * (h : ℝ) * α) / (h : ℝ) : ℝ) : ℂ)) +
         (∑ h ∈ Finset.Ioc H₁ H₂, star (χ (h : ZMod q)) *
            ((Real.sin (2 * Real.pi * (h : ℝ) * α) / (h : ℝ) : ℝ) : ℂ)))
        (∑ h ∈ Finset.Ioc H₂ P.H, star (χ (h : ZMod q)) *
          ((Real.sin (2 * Real.pi * (h : ℝ) * α) / (h : ℝ) : ℝ) : ℂ))
      have htri2 := norm_add_le
        (∑ h ∈ Finset.Icc 1 H₁, star (χ (h : ZMod q)) *
          ((Real.sin (2 * Real.pi * (h : ℝ) * α) / (h : ℝ) : ℝ) : ℂ))
        (∑ h ∈ Finset.Ioc H₁ H₂, star (χ (h : ZMod q)) *
          ((Real.sin (2 * Real.pi * (h : ℝ) * α) / (h : ℝ) : ℝ) : ℂ))
      have hL99 : (1 : ℝ) ≤ P.L ^ ((99 : ℝ) / 100) := Real.one_le_rpow hL1 (by norm_num)
      linarith

end LargeQMainBound

section MainTheorem

/-- Conjunct 3 of `PostgrhPolyaVinogradovBurgessShortChars`: Granville–Soundararajan
bound for nonprincipal cubic Dirichlet characters of prime modulus. -/
theorem granville_soundararajan_cubic :
    ∃ C_GS : ℝ, 0 < C_GS ∧
      ∀ (q : ℕ) [NeZero q], Nat.Prime q → ∀ (χ : DirichletCharacter ℂ q),
        χ ≠ 1 → χ ^ 3 = 1 → ∀ (M N : ℕ),
          ‖Finset.sum (Finset.Icc (M + 1) (M + N)) (fun n => χ (n : ZMod q))‖ ≤
            C_GS * Real.sqrt (q : ℝ) * (Real.log (2 * (q : ℝ))) ^ (1 - (1 : ℝ) / 100) := by
  obtain ⟨X₀, _, hdyadic⟩ := exists_dyadic_prime_inv_bounds
  obtain ⟨Q₀, _, hQ₀⟩ := exists_large_q_params X₀
  let C_GS : ℝ := max (Real.exp 27 + 300) (2 * Real.sqrt (Q₀ : ℝ))
  refine ⟨C_GS, by positivity, fun q _ hq χ hχ1 hχ3 M N => ?_⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hlog2q_ge1 : (1 : ℝ) ≤ Real.log (2 * (q : ℝ)) := by
    have h4 : Real.exp 1 ≤ 2 * (q : ℝ) := by
      have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
      linarith
    exact (Real.le_log_iff_exp_le (by positivity)).mpr h4
  have hlog2q_rpow : (1 : ℝ) ≤ (Real.log (2 * (q : ℝ))) ^ (1 - (1 : ℝ) / 100) :=
    Real.one_le_rpow hlog2q_ge1 (by norm_num)
  by_cases hq_large : Q₀ ≤ q
  · -- Large prime `q ≥ Q₀`: reduce to `∑_{n ∈ Icc 1 K} χ n` (`1 ≤ K < q`) and apply `charSum_fourier_trunc`.
    obtain ⟨P⟩ := hQ₀ q hq_large
    have hχ_even : χ (-1) = 1 := cubic_char_even hχ3
    have hbound_Icc1 : ∀ K : ℕ, K < q →
        ‖∑ n ∈ Finset.Icc 1 K, χ (n : ZMod q)‖ ≤
          (Real.exp 27 + 210) / 2 * Real.sqrt (q : ℝ) *
            (Real.log (2 * (q : ℝ))) ^ (1 - (1 : ℝ) / 100) := by
      intro K hKq
      rcases Nat.eq_zero_or_pos K with rfl | hK1
      · simp; positivity
      · have htrunc := charSum_fourier_trunc hq P.hq100 hχ1 hχ_even K hK1 hKq
        dsimp only at htrunc
        rw [← P.hL_def, ← P.hH_def] at htrunc
        have hsin := fourier_sin_sum_large_q hq P hdyadic hχ3 K
        have hpi : (1 : ℝ) / Real.pi ≤ 1 / 3 :=
          one_div_le_one_div_of_le (by norm_num) Real.pi_gt_three.le
        have hL_le : P.L ≤ Real.log (2 * (q : ℝ)) := by
          rw [P.hL_def]; exact Real.log_le_log hq_pos (by linarith)
        have hL99_le : P.L ^ ((99 : ℝ) / 100) ≤ (Real.log (2 * (q : ℝ))) ^ (1 - (1 : ℝ) / 100) := by
          rw [show (1 - (1 : ℝ) / 100) = (99 : ℝ) / 100 by norm_num]
          exact Real.rpow_le_rpow (by linarith [P.hL_ge]) hL_le (by norm_num)
        have hL99_nn : 0 ≤ P.L ^ ((99 : ℝ) / 100) :=
          Real.rpow_nonneg (by linarith [P.hL_ge]) _
        have hterm1 : (Real.sqrt (q : ℝ) / Real.pi) *
            ‖∑ h ∈ Finset.Icc 1 P.H, star (χ (h : ZMod q)) *
              ((Real.sin (2 * Real.pi * (h : ℝ) * (K : ℝ) / (q : ℝ)) / (h : ℝ) : ℝ) : ℂ)‖ ≤
            ((Real.exp 27 + 200) / 3) * Real.sqrt (q : ℝ) * P.L ^ ((99 : ℝ) / 100) := by
          calc
            (Real.sqrt (q : ℝ) / Real.pi) * _
              ≤ (Real.sqrt (q : ℝ) / Real.pi) * ((Real.exp 27 + 200) * P.L ^ ((99 : ℝ) / 100)) :=
                mul_le_mul_of_nonneg_left hsin (by positivity)
            _ = (1 / Real.pi) * ((Real.exp 27 + 200) * Real.sqrt (q : ℝ) * P.L ^ ((99 : ℝ) / 100)) := by ring
            _ ≤ (1 / 3) * ((Real.exp 27 + 200) * Real.sqrt (q : ℝ) * P.L ^ ((99 : ℝ) / 100)) := by
                have hnn : 0 ≤ (Real.exp 27 + 200) * Real.sqrt (q : ℝ) *
                    P.L ^ ((99 : ℝ) / 100) :=
                  mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg (q : ℝ))) hL99_nn
                exact mul_le_mul_of_nonneg_right hpi hnn
            _ = ((Real.exp 27 + 200) / 3) * Real.sqrt (q : ℝ) * P.L ^ ((99 : ℝ) / 100) := by ring
        have hterm2 : 10 * Real.sqrt (q : ℝ) * (Real.log P.L + 1) ≤
            10 * Real.sqrt (q : ℝ) * P.L ^ ((99 : ℝ) / 100) :=
          mul_le_mul_of_nonneg_left P.hlog_log_q (by positivity)
        have hcomb : ((Real.exp 27 + 200) / 3 + 10) ≤ (Real.exp 27 + 210) / 2 := by
          have : (0 : ℝ) ≤ Real.exp 27 := (Real.exp_pos 27).le
          linarith
        calc
          ‖∑ n ∈ Finset.Icc 1 K, χ (n : ZMod q)‖
            ≤ ((Real.exp 27 + 200) / 3 + 10) * Real.sqrt (q : ℝ) * P.L ^ ((99 : ℝ) / 100) := by linarith
          _ ≤ (Real.exp 27 + 210) / 2 * Real.sqrt (q : ℝ) *
                (Real.log (2 * (q : ℝ))) ^ (1 - (1 : ℝ) / 100) := by
              have h1 := mul_le_mul_of_nonneg_right hcomb (Real.sqrt_nonneg (q : ℝ))
              exact mul_le_mul h1 hL99_le hL99_nn (by positivity)
    -- Reduce `∑_{n ∈ Icc (M+1) (M+N)} χ n = ∑_{n ∈ Icc 1 ((M+N) % q)} χ n - ∑_{n ∈ Icc 1 (M % q)} χ n`.
    have hdiff_eq : ∑ n ∈ Finset.Icc (M + 1) (M + N), χ (n : ZMod q) =
        (∑ n ∈ Finset.Icc 1 ((M + N) % q), χ (n : ZMod q)) -
        (∑ n ∈ Finset.Icc 1 (M % q), χ (n : ZMod q)) := by
      have hsplit : Finset.Icc 1 (M + N) = Finset.Icc 1 M ∪ Finset.Icc (M + 1) (M + N) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) (M + N)) :=
        Finset.disjoint_left.mpr fun n h1 h2 => by
          simp only [Finset.mem_Icc] at h1 h2; omega
      have h1 : ∑ n ∈ Finset.Icc 1 (M + N), χ (n : ZMod q) =
          (∑ n ∈ Finset.Icc 1 M, χ (n : ZMod q)) + ∑ n ∈ Finset.Icc (M + 1) (M + N), χ (n : ZMod q) := by
        rw [hsplit, Finset.sum_union hdisj]
      have hmod1 := charSum_Icc_mod hχ1 0 (M + N)
      have hmod2 := charSum_Icc_mod hχ1 0 M
      simp only [zero_add] at hmod1 hmod2
      linear_combination h1.symm + hmod1 - hmod2
    rw [hdiff_eq]
    have hb1 := hbound_Icc1 ((M + N) % q) (Nat.mod_lt _ hq.pos)
    have hb2 := hbound_Icc1 (M % q) (Nat.mod_lt _ hq.pos)
    have hC_ge : Real.exp 27 + 210 ≤ C_GS := by
      have : Real.exp 27 + 300 ≤ C_GS := le_max_left _ _
      linarith
    calc
      ‖(∑ n ∈ Finset.Icc 1 ((M + N) % q), χ (n : ZMod q)) -
          (∑ n ∈ Finset.Icc 1 (M % q), χ (n : ZMod q))‖
        ≤ ‖∑ n ∈ Finset.Icc 1 ((M + N) % q), χ (n : ZMod q)‖ +
          ‖∑ n ∈ Finset.Icc 1 (M % q), χ (n : ZMod q)‖ := norm_sub_le _ _
      _ ≤ (Real.exp 27 + 210) * Real.sqrt (q : ℝ) *
            (Real.log (2 * (q : ℝ))) ^ (1 - (1 : ℝ) / 100) := by linarith
      _ ≤ C_GS * Real.sqrt (q : ℝ) * (Real.log (2 * (q : ℝ))) ^ (1 - (1 : ℝ) / 100) := by gcongr
  · -- Small prime `q < Q₀`: trivial bound `≤ q ≤ √Q₀ * √q`.
    push Not at hq_large
    rw [charSum_Icc_mod hχ1 M N]
    have htriv : ‖∑ n ∈ Finset.Icc (M + 1) (M + N % q), χ (n : ZMod q)‖ ≤ (q : ℝ) := by
      calc
        ‖∑ n ∈ Finset.Icc (M + 1) (M + N % q), χ (n : ZMod q)‖
          ≤ ∑ n ∈ Finset.Icc (M + 1) (M + N % q), ‖χ (n : ZMod q)‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Icc (M + 1) (M + N % q), (1 : ℝ) :=
            Finset.sum_le_sum fun n _ => DirichletCharacter.norm_le_one χ _
        _ = ((N % q : ℕ) : ℝ) := by simp [Nat.card_Icc]
        _ ≤ (q : ℝ) := by exact_mod_cast (Nat.mod_lt N hq.pos).le
    have hq_sqrt : (q : ℝ) ≤ Real.sqrt (Q₀ : ℝ) * Real.sqrt (q : ℝ) := by
      have h1 : Real.sqrt (q : ℝ) ≤ Real.sqrt (Q₀ : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hq_large.le)
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (q : ℝ))
      rwa [Real.mul_self_sqrt hq_pos.le] at h2
    have hC_ge : Real.sqrt (Q₀ : ℝ) ≤ C_GS := by
      have : 2 * Real.sqrt (Q₀ : ℝ) ≤ C_GS := le_max_right _ _
      linarith [Real.sqrt_nonneg (Q₀ : ℝ)]
    calc
      ‖∑ n ∈ Finset.Icc (M + 1) (M + N % q), χ (n : ZMod q)‖
        ≤ Real.sqrt (Q₀ : ℝ) * Real.sqrt (q : ℝ) := htriv.trans hq_sqrt
      _ ≤ C_GS * Real.sqrt (q : ℝ) * 1 := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_right hC_ge (Real.sqrt_nonneg _)
      _ ≤ C_GS * Real.sqrt (q : ℝ) * (Real.log (2 * (q : ℝ))) ^ (1 - (1 : ℝ) / 100) := by
          gcongr

end MainTheorem

end

end Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars
