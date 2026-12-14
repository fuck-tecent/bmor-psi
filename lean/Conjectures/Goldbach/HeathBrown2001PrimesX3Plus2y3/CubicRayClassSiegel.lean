import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicRayClassSiegelAux

/-!
# Siegel's Theorem for Ray-Class Hecke L-Functions of Q(2^(1/3))

Establishes Siegel's theorem (`1 - β >= C_ε * M^(-ε)`) for real quadratic ray-class
characters of `Q(2^(1/3))` via Estermann's 1948 elementary proof:
1. Nonnegativity of Taylor coefficients `(-1)^n F^(n)(2) / n! >= 0` for the 4-fold product
   `F(s) = L(s, χ₀) * L(s, χ₁) * L(s, χ₂) * L(s, χ₁ * χ₂)` via `F = exp ∘ G` and
   Leibniz induction.
2. Estermann's Taylor-remainder inequality on `|s - 2| <= 6/5` giving
   `λ >= (1 - β) / (2 * (2 - β)^N)` for the residue `λ` at `s = 1`.
3. `rayHeckeLExt_siegel_real_zero_free`: for every `ε > 0`, there exists `C_ε > 0` such that
   no real quadratic `χ : RayChar M` (`M >= 1`) has a real zero in `[1 - C_ε * M^(-ε), 1]`.
-/

namespace HeathBrown2001

open Complex Filter Topology BigOperators
open scoped Classical

noncomputable section

/-! ## Section 2: Nonnegativity of Taylor Coefficients for the 4-Fold Product `F(2 - z)` -/

/-- Uniqueness of power series coefficients on `Metric.ball 0 r` (`r > 0`). -/
private lemma tsum_pow_coeff_unique {a b : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (ha : ∀ z ∈ Metric.ball (0 : ℂ) r, Summable (fun n => ‖a n * z ^ n‖))
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) r, Summable (fun n => ‖b n * z ^ n‖))
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) r, ∑' n, a n * z ^ n = ∑' n, b n * z ^ n) :
    ∀ k, a k = b k := by
  let d : ℕ → ℂ := fun n => a n - b n
  have hd_norm : ∀ z ∈ Metric.ball (0 : ℂ) r, Summable (fun n => ‖d n * z ^ n‖) := by
    intro z hz
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) ((ha z hz).add (hb z hz))
    dsimp only [d]; rw [sub_mul]; exact norm_sub_le _ _
  have hd_zero : ∀ z ∈ Metric.ball (0 : ℂ) r, ∑' n, d n * z ^ n = 0 := by
    intro z hz
    have h1 := (ha z hz).of_norm.tsum_sub (hb z hz).of_norm
    have hrew : (fun n => a n * z ^ n - b n * z ^ n) = fun n => d n * z ^ n := by
      ext n; dsimp only [d]; ring
    rw [hrew] at h1
    rw [h1, heq z hz, sub_self]
  suffices h : ∀ k, d k = 0 by
    intro k; exact sub_eq_zero.mp (h k)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    -- Evaluate `∑' m, d (m + k) * z^m = 0` for `0 < ‖z‖ < r/2`, then let `z → 0`.
    set ρ : ℝ := r / 2
    have hρ_pos : 0 < ρ := by positivity
    have hρ_mem : (ρ : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
      dsimp only [ρ]; linarith
    have hsum_ρ : Summable (fun n => ‖d n‖ * ρ ^ n) := by
      refine (hd_norm (ρ : ℂ) hρ_mem).congr fun n => ?_
      rw [norm_mul, Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
    have hsum_shift : Summable (fun m => ‖d (m + k)‖ * ρ ^ (m + k)) :=
      (summable_nat_add_iff k).mpr hsum_ρ
    set S_tail : ℝ := ∑' m : ℕ, ‖d (m + 1 + k)‖ * ρ ^ (m + 1)
    have hsum_tail : Summable (fun m : ℕ => ‖d (m + 1 + k)‖ * ρ ^ (m + 1)) := by
      have h1 : Summable (fun m : ℕ => ‖d (m + 1 + k)‖ * ρ ^ (m + 1 + k)) :=
        (summable_nat_add_iff 1).mpr hsum_shift
      have h2 := h1.mul_right (ρ ^ k)⁻¹
      refine h2.congr fun m => ?_
      rw [pow_add]
      field_simp [(pow_pos hρ_pos k).ne']
    have hbound : ∀ t : ℝ, 0 < t → t ≤ ρ / 2 → ‖d k‖ ≤ (t / ρ) * S_tail := by
      intro t ht_pos ht_le
      have ht_mem : (t : ℂ) ∈ Metric.ball (0 : ℂ) r := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        dsimp only [ρ] at ht_le; linarith
      have hsum_t : Summable (fun n => d n * (t : ℂ) ^ n) := (hd_norm (t : ℂ) ht_mem).of_norm
      have hsplit := hsum_t.sum_add_tsum_nat_add k
      have hhead0 : ∑ n ∈ Finset.range k, d n * (t : ℂ) ^ n = 0 :=
        Finset.sum_eq_zero fun n hn => by rw [ih n (Finset.mem_range.mp hn), zero_mul]
      rw [hhead0, zero_add, hd_zero (t : ℂ) ht_mem] at hsplit
      have hfac : ∑' m : ℕ, d (m + k) * (t : ℂ) ^ (m + k) =
          (t : ℂ) ^ k * ∑' m : ℕ, d (m + k) * (t : ℂ) ^ m := by
        rw [← tsum_mul_left]
        refine tsum_congr fun m => ?_
        rw [pow_add]; ring
      rw [hfac] at hsplit
      have htk_ne : (t : ℂ) ^ k ≠ 0 := pow_ne_zero k (by exact_mod_cast ht_pos.ne')
      have hzero_m : ∑' m : ℕ, d (m + k) * (t : ℂ) ^ m = 0 :=
        (mul_eq_zero.mp hsplit).resolve_left htk_ne
      have hsum_m_norm : Summable (fun m : ℕ => ‖d (m + k) * (t : ℂ) ^ m‖) := by
        have h1 : Summable (fun m : ℕ => ‖d (m + k) * (t : ℂ) ^ (m + k)‖) :=
          (summable_nat_add_iff k).mpr (hd_norm (t : ℂ) ht_mem)
        have h2 := h1.mul_right (t ^ k)⁻¹
        refine h2.congr fun m => ?_
        rw [norm_mul, Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
          norm_mul, Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, pow_add]
        field_simp [(pow_pos ht_pos k).ne']
      have hsplit1 := hsum_m_norm.of_norm.tsum_eq_zero_add
      rw [hzero_m, pow_zero, mul_one, zero_add] at hsplit1
      have hdk_eq : d k = -(∑' m : ℕ, d (m + 1 + k) * (t : ℂ) ^ (m + 1)) :=
        eq_neg_of_add_eq_zero_left hsplit1.symm
      rw [hdk_eq, norm_neg]
      have hsum_m1 : Summable (fun m : ℕ => ‖d (m + 1 + k) * (t : ℂ) ^ (m + 1)‖) :=
        (summable_nat_add_iff 1).mpr hsum_m_norm
      have hpt : ∀ m : ℕ,
          ‖d (m + 1 + k) * (t : ℂ) ^ (m + 1)‖ ≤
            (t / ρ) * (‖d (m + 1 + k)‖ * ρ ^ (m + 1)) := by
        intro m
        rw [norm_mul, Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        have htm : t ^ (m + 1) ≤ (t / ρ) * ρ ^ (m + 1) := by
          rw [pow_succ, pow_succ]
          have h1 : t ^ m ≤ ρ ^ m := pow_le_pow_left₀ ht_pos.le (by linarith) m
          have h2 : (t / ρ) * (ρ ^ m * ρ) = ρ ^ m * t := by field_simp [hρ_pos.ne']
          rw [h2]
          exact mul_le_mul_of_nonneg_right h1 ht_pos.le
        calc ‖d (m + 1 + k)‖ * t ^ (m + 1)
            ≤ ‖d (m + 1 + k)‖ * ((t / ρ) * ρ ^ (m + 1)) :=
              mul_le_mul_of_nonneg_left htm (norm_nonneg _)
          _ = (t / ρ) * (‖d (m + 1 + k)‖ * ρ ^ (m + 1)) := by ring
      calc ‖∑' m : ℕ, d (m + 1 + k) * (t : ℂ) ^ (m + 1)‖
          ≤ ∑' m : ℕ, ‖d (m + 1 + k) * (t : ℂ) ^ (m + 1)‖ := norm_tsum_le_tsum_norm hsum_m1
        _ ≤ ∑' m : ℕ, (t / ρ) * (‖d (m + 1 + k)‖ * ρ ^ (m + 1)) :=
            Summable.tsum_le_tsum hpt hsum_m1 (hsum_tail.mul_left _)
        _ = (t / ρ) * S_tail := by rw [tsum_mul_left]
    by_contra hne
    have hpos : 0 < ‖d k‖ := norm_pos_iff.mpr hne
    have hS_nn : 0 ≤ S_tail := tsum_nonneg fun m => by positivity
    set t : ℝ := min (ρ / 2) (‖d k‖ * ρ / (2 * (S_tail + 1)))
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    have ht_le : t ≤ ρ / 2 := min_le_left _ _
    have h1 := hbound t ht_pos ht_le
    have h2 : (t / ρ) * S_tail ≤ ‖d k‖ / 2 := by
      have ht_le2 : t ≤ ‖d k‖ * ρ / (2 * (S_tail + 1)) := min_le_right _ _
      have hdiv : t / ρ ≤ ‖d k‖ / (2 * (S_tail + 1)) := by
        rw [div_le_iff₀ hρ_pos]
        calc t ≤ ‖d k‖ * ρ / (2 * (S_tail + 1)) := ht_le2
          _ = ‖d k‖ / (2 * (S_tail + 1)) * ρ := by ring
      calc (t / ρ) * S_tail ≤ (‖d k‖ / (2 * (S_tail + 1))) * S_tail :=
            mul_le_mul_of_nonneg_right hdiv hS_nn
        _ = (‖d k‖ / 2) * (S_tail / (S_tail + 1)) := by
            field_simp [(show S_tail + 1 ≠ 0 by linarith)]
        _ ≤ (‖d k‖ / 2) * 1 := by
            gcongr
            rw [div_le_one (by linarith)]
            linarith
        _ = ‖d k‖ / 2 := mul_one _
    linarith

/-- Nonnegativity of `iteratedDeriv n (exp ∘ g) 0` when all `iteratedDeriv k g 0` are real and `>= 0`. -/
private lemma iteratedDeriv_cexp_comp_nonneg {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hg_diff : DifferentiableOn ℂ g (Metric.ball 0 r))
    (hg_nn : ∀ k : ℕ, (iteratedDeriv k g 0).im = 0 ∧ 0 ≤ (iteratedDeriv k g 0).re) :
    ∀ n : ℕ, (iteratedDeriv n (fun z => Complex.exp (g z)) 0).im = 0 ∧
      0 ≤ (iteratedDeriv n (fun z => Complex.exp (g z)) 0).re := by
  have hg_an : AnalyticAt ℂ g 0 :=
    (hg_diff.analyticOnNhd Metric.isOpen_ball) 0 (Metric.mem_ball_self hr)
  have hf_an : AnalyticAt ℂ (fun z => Complex.exp (g z)) 0 :=
    ((Complex.differentiable_exp.differentiableOn.analyticOnNhd isOpen_univ) (g 0) trivial).comp hg_an
  have hderiv_ev : deriv (fun z => Complex.exp (g z)) =ᶠ[𝓝 (0 : ℂ)]
      (fun z => deriv g z * Complex.exp (g z)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with z hz
    have hgz : DifferentiableAt ℂ g z :=
      (hg_diff z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    have hcomp := (Complex.hasDerivAt_exp (g z)).comp z hgz.hasDerivAt
    change deriv (Complex.exp ∘ g) z = _
    rw [hcomp.deriv, mul_comm]
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      simp only [iteratedDeriv_zero]
      have h0 := hg_nn 0
      simp only [iteratedDeriv_zero] at h0
      rw [Complex.exp_im, Complex.exp_re, h0.1, Real.sin_zero, Real.cos_zero, mul_zero, mul_one]
      exact ⟨rfl, (Real.exp_pos _).le⟩
    | succ m =>
      rw [iteratedDeriv_succ', Filter.EventuallyEq.iteratedDeriv_eq m hderiv_ev]
      have hcd_dg : ContDiffAt ℂ (m : WithTop ℕ∞) (deriv g) 0 :=
        ((hg_an.deriv).contDiffAt).of_le le_top
      have hcd_f : ContDiffAt ℂ (m : WithTop ℕ∞) (fun z => Complex.exp (g z)) 0 :=
        (hf_an.contDiffAt).of_le le_top
      rw [show (fun z => deriv g z * Complex.exp (g z)) = deriv g * (fun z => Complex.exp (g z)) from rfl,
        iteratedDeriv_mul hcd_dg hcd_f]
      rw [Complex.im_sum, Complex.re_sum]
      constructor
      · refine Finset.sum_eq_zero fun i hi => ?_
        have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have h1 : (iteratedDeriv i (deriv g) 0).im = 0 := by
          rw [← iteratedDeriv_succ']; exact (hg_nn (i + 1)).1
        have h2 : (iteratedDeriv (m - i) (fun z => Complex.exp (g z)) 0).im = 0 :=
          (ih (m - i) (by omega)).1
        simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero,
          h1, h2, mul_zero]
      · refine Finset.sum_nonneg fun i hi => ?_
        have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have h1 := hg_nn (i + 1)
        have h1' : (iteratedDeriv i (deriv g) 0).im = 0 ∧ 0 ≤ (iteratedDeriv i (deriv g) 0).re := by
          rw [← iteratedDeriv_succ']; exact h1
        have h2 := ih (m - i) (by omega)
        simp only [Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
          zero_mul, sub_zero, add_zero, h1'.1, h2.1, mul_zero]
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h1'.2) h2.2

set_option maxHeartbeats 800000 in
/-- Nonnegativity of Taylor coefficients `(-1)^n F^(n)(2) >= 0` for the 4-fold Estermann product
    `F(s) = L(s, χ₀) * L(s, χ₁) * L(s, χ₂) * L(s, χ₁ * χ₂)` of two real quadratic characters. -/
private lemma estermann_iteratedDeriv_nonneg {M : ℕ} (hM : 1 ≤ M)
    {χ₁ χ₂ : RayChar M} (h1 : χ₁.isRealQuad) (h2 : χ₂.isRealQuad) :
    let F : ℂ → ℂ := fun s =>
      rayHeckeLExt (RayChar.trivial M) 0 0 s * rayHeckeLExt χ₁ 0 0 s *
        rayHeckeLExt χ₂ 0 0 s * rayHeckeLExt (χ₁.mul χ₂) 0 0 s
    ∀ n : ℕ, (iteratedDeriv n (fun z => F (2 - z)) 0).im = 0 ∧
      0 ≤ (iteratedDeriv n (fun z => F (2 - z)) 0).re ∧
      (n = 0 → 1 ≤ (iteratedDeriv 0 (fun z => F (2 - z)) 0).re) := by
  intro F
  have hneg1_bd : ∀ k : ℕ, -1 ≤ (-1 : ℝ) ^ k ∧ (-1 : ℝ) ^ k ≤ 1 := fun k => by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [← two_mul, pow_mul]; norm_num
    · rw [pow_add, pow_mul]; norm_num
  let G : ℂ → ℂ := fun w =>
    rayLogL (RayChar.trivial M) 0 0 w + rayLogL χ₁ 0 0 w +
      rayLogL χ₂ 0 0 w + rayLogL (χ₁.mul χ₂) 0 0 w
  let g : ℂ → ℂ := fun z => G (2 - z)
  have hF_eq_exp : ∀ z ∈ Metric.ball (0 : ℂ) (1 / 2), F (2 - z) = Complex.exp (g z) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hre : 1 < (2 - z).re := by
      have := (abs_le.mp ((Complex.abs_re_le_norm z).trans hz.le)).2
      simp; linarith
    dsimp only [F, g, G]
    rw [rayHeckeLExt_eq_of_re_gt_one hM _ 0 0 hre,
      rayHeckeLExt_eq_of_re_gt_one hM _ 0 0 hre,
      rayHeckeLExt_eq_of_re_gt_one hM _ 0 0 hre,
      rayHeckeLExt_eq_of_re_gt_one hM _ 0 0 hre,
      ← exp_rayLogL_eq_rayHeckeL _ 0 0 hre,
      ← exp_rayLogL_eq_rayHeckeL _ 0 0 hre,
      ← exp_rayLogL_eq_rayHeckeL _ 0 0 hre,
      ← exp_rayLogL_eq_rayHeckeL _ 0 0 hre,
      ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  have hχ12_real : ∀ (z : CubicInt), 0 < sigmaReal z →
      rayGrossenchar (χ₁.mul χ₂) 0 0 z = rayGrossenchar χ₁ 0 0 z * rayGrossenchar χ₂ 0 0 z := by
    intro z hz
    have hz0 : z ≠ 0 := by intro h; subst h; simp at hz
    have hfu1 := χ₁.val_fundUnit_eq_one_of_isRealQuad hM h1
    have hfu2 := χ₂.val_fundUnit_eq_one_of_isRealQuad hM h2
    have hth12 : thetaOf (χ₁.mul χ₂) = 0 := by
      unfold thetaOf RayChar.mul; dsimp only; rw [hfu1, hfu2, mul_one, Complex.arg_one]; simp
    have hδ12 : (if deltaOf (χ₁.mul χ₂) = true then (1 : ℂ) else 1) = 1 := by
      cases deltaOf (χ₁.mul χ₂) <;> rfl
    rw [rayGrossenchar_eq_val_of_isRealQuad hM h1 hz,
      rayGrossenchar_eq_val_of_isRealQuad hM h2 hz]
    unfold rayGrossenchar grossencharReal
    simp only [hz0, ↓reduceIte, hz, hδ12]
    rw [hth12]
    simp [RayChar.mul]
  have hχ0_val : ∀ (z : CubicInt), 0 < sigmaReal z →
      rayGrossenchar (RayChar.trivial M) 0 0 z =
        if Nat.Coprime z.norm.natAbs M then 1 else 0 := by
    intro z hz
    have hz0 : z ≠ 0 := by intro h; subst h; simp at hz
    have hfu0 : (RayChar.trivial M).val CubicInt.fundUnit = 1 := by
      have hfu : CubicInt.fundUnit.norm.natAbs = 1 := by
        unfold CubicInt.fundUnit CubicInt.norm; norm_num
      unfold RayChar.trivial; simp [hfu]
    have hth0 : thetaOf (RayChar.trivial M) = 0 := by
      unfold thetaOf; rw [hfu0, Complex.arg_one]; simp
    have hδ0 : (if deltaOf (RayChar.trivial M) = true then (1 : ℂ) else 1) = 1 := by
      cases deltaOf (RayChar.trivial M) <;> rfl
    unfold rayGrossenchar grossencharReal
    simp only [hz0, ↓reduceIte, hz, hδ0]
    rw [hth0]
    simp [RayChar.trivial]
  -- Coefficient `c(n, m) >= 0` for `g(z) = ∑' (n, m), c(n, m) * exp(z * (m + 1) * log n)`:
  let c : ℕ × ℕ → ℝ := fun p =>
    if 2 ≤ p.1 then
      (∑ π ∈ primeIdealNormFinset p.1,
        (if Nat.Coprime p.1 M then
          (1 + (rayGrossenchar χ₁ 0 0 π).re ^ (p.2 + 1)) *
          (1 + (rayGrossenchar χ₂ 0 0 π).re ^ (p.2 + 1))
        else 0)) / ((p.2 + 1 : ℕ) : ℝ) * (p.1 : ℝ) ^ (-(2 * ((p.2 + 1 : ℕ) : ℝ)))
    else 0
  let α : ℕ × ℕ → ℝ := fun p => ((p.2 + 1 : ℕ) : ℝ) * Real.log (p.1 : ℝ)
  have hc_nn : ∀ p : ℕ × ℕ, 0 ≤ c p := by
    intro p
    dsimp only [c]
    by_cases hp : 2 ≤ p.1
    · rw [if_pos hp]
      refine mul_nonneg (div_nonneg (Finset.sum_nonneg fun π hπ => ?_) (by positivity))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      by_cases hcop : Nat.Coprime p.1 M
      · rw [if_pos hcop]
        have hpos : 0 < sigmaReal π := (mem_primeIdealNormFinset_iff.mp hπ).1.1.1
        have hr1 := (rayGrossenchar_real_of_isRealQuad hM h1 hpos).2
        have hr2 := (rayGrossenchar_real_of_isRealQuad hM h2 hpos).2
        have hb1 : -1 ≤ (rayGrossenchar χ₁ 0 0 π).re ^ (p.2 + 1) := by
          rcases hr1 with h | h | h
          · rw [h, one_pow]; norm_num
          · rw [h]; exact (hneg1_bd (p.2 + 1)).1
          · rw [h, zero_pow (Nat.succ_ne_zero _)]; norm_num
        have hb2 : -1 ≤ (rayGrossenchar χ₂ 0 0 π).re ^ (p.2 + 1) := by
          rcases hr2 with h | h | h
          · rw [h, one_pow]; norm_num
          · rw [h]; exact (hneg1_bd (p.2 + 1)).1
          · rw [h, zero_pow (Nat.succ_ne_zero _)]; norm_num
        exact mul_nonneg (by linarith) (by linarith)
      · rw [if_neg hcop]
    · rw [if_neg hp]
  have hα_nn : ∀ p : ℕ × ℕ, 2 ≤ p.1 → 0 ≤ α p := fun p hp =>
    mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ p.1 by omega)))
  -- Show `c p * exp ((1/2) * α p)` is summable over `ℕ × ℕ`:
  have hc_le : ∀ p : ℕ × ℕ,
      c p * Real.exp ((1 / 2) * α p) ≤
        if 2 ≤ p.1 then
          4 * (primeIdealNormCount p.1 : ℝ) * ((p.1 : ℝ) ^ (-(3 : ℝ) / 2)) ^ (p.2 + 1)
        else 0 := by
    intro p
    dsimp only [c, α]
    by_cases hp : 2 ≤ p.1
    · rw [if_pos hp, if_pos hp]
      have hn_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast (show 0 < p.1 by omega)
      have hexp : (p.1 : ℝ) ^ (-(2 * ((p.2 + 1 : ℕ) : ℝ))) *
          Real.exp ((1 / 2) * (((p.2 + 1 : ℕ) : ℝ) * Real.log (p.1 : ℝ))) =
          ((p.1 : ℝ) ^ (-(3 : ℝ) / 2)) ^ (p.2 + 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
          Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos hn_pos, ← Real.exp_add]
        congr 1; ring
      have hsum_le : (∑ π ∈ primeIdealNormFinset p.1,
          if Nat.Coprime p.1 M then
            (1 + (rayGrossenchar χ₁ 0 0 π).re ^ (p.2 + 1)) *
            (1 + (rayGrossenchar χ₂ 0 0 π).re ^ (p.2 + 1))
          else 0) ≤ 4 * (primeIdealNormCount p.1 : ℝ) := by
        calc _ ≤ ∑ _π ∈ primeIdealNormFinset p.1, (4 : ℝ) := by
              refine Finset.sum_le_sum fun π hπ => ?_
              by_cases hcop : Nat.Coprime p.1 M
              · rw [if_pos hcop]
                have hpos : 0 < sigmaReal π := (mem_primeIdealNormFinset_iff.mp hπ).1.1.1
                have hr1 := (rayGrossenchar_real_of_isRealQuad hM h1 hpos).2
                have hr2 := (rayGrossenchar_real_of_isRealQuad hM h2 hpos).2
                have hb1 : (rayGrossenchar χ₁ 0 0 π).re ^ (p.2 + 1) ≤ 1 := by
                  rcases hr1 with h | h | h
                  · rw [h, one_pow]
                  · rw [h]; exact (hneg1_bd (p.2 + 1)).2
                  · rw [h, zero_pow (Nat.succ_ne_zero _)]; norm_num
                have hb2 : (rayGrossenchar χ₂ 0 0 π).re ^ (p.2 + 1) ≤ 1 := by
                  rcases hr2 with h | h | h
                  · rw [h, one_pow]
                  · rw [h]; exact (hneg1_bd (p.2 + 1)).2
                  · rw [h, zero_pow (Nat.succ_ne_zero _)]; norm_num
                have hnn1 : 0 ≤ 1 + (rayGrossenchar χ₁ 0 0 π).re ^ (p.2 + 1) := by
                  rcases hr1 with h | h | h
                  · rw [h, one_pow]; norm_num
                  · rw [h]; linarith [(hneg1_bd (p.2 + 1)).1]
                  · rw [h, zero_pow (Nat.succ_ne_zero _)]; norm_num
                have hnn2 : 0 ≤ 1 + (rayGrossenchar χ₂ 0 0 π).re ^ (p.2 + 1) := by
                  rcases hr2 with h | h | h
                  · rw [h, one_pow]; norm_num
                  · rw [h]; linarith [(hneg1_bd (p.2 + 1)).1]
                  · rw [h, zero_pow (Nat.succ_ne_zero _)]; norm_num
                nlinarith
              · rw [if_neg hcop]; norm_num
          _ = 4 * (primeIdealNormCount p.1 : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
      have hdiv_le : (∑ π ∈ primeIdealNormFinset p.1,
          if Nat.Coprime p.1 M then
            (1 + (rayGrossenchar χ₁ 0 0 π).re ^ (p.2 + 1)) *
            (1 + (rayGrossenchar χ₂ 0 0 π).re ^ (p.2 + 1))
          else 0) / ((p.2 + 1 : ℕ) : ℝ) ≤ 4 * (primeIdealNormCount p.1 : ℝ) := by
        have h1 : (1 : ℝ) ≤ ((p.2 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos p.2
        calc _ ≤ (4 * (primeIdealNormCount p.1 : ℝ)) / ((p.2 + 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right hsum_le (by linarith)
          _ ≤ 4 * (primeIdealNormCount p.1 : ℝ) := div_le_self (by positivity) h1
      rw [mul_assoc, hexp]
      exact mul_le_mul_of_nonneg_right hdiv_le (pow_nonneg (Real.rpow_nonneg hn_pos.le _) _)
    · rw [if_neg hp, if_neg hp, zero_mul]
  have hsum_dom : Summable (fun p : ℕ × ℕ =>
      if 2 ≤ p.1 then
        4 * (primeIdealNormCount p.1 : ℝ) * ((p.1 : ℝ) ^ (-(3 : ℝ) / 2)) ^ (p.2 + 1)
      else 0) := by
    rw [summable_prod_of_nonneg (fun p => by split_ifs <;> positivity)]
    constructor
    · intro n
      by_cases hn : 2 ≤ n
      · simp only [hn, ↓reduceIte]
        have hlt1 : (n : ℝ) ^ (-(3 : ℝ) / 2) < 1 := by
          calc (n : ℝ) ^ (-(3 : ℝ) / 2) ≤ (2 : ℝ) ^ (-(3 : ℝ) / 2) :=
                Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hn) (by norm_num)
            _ < (2 : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
            _ = 1 := Real.rpow_zero 2
        have hgeom := summable_geometric_of_lt_one (Real.rpow_nonneg (Nat.cast_nonneg n) _) hlt1
        exact ((summable_nat_add_iff 1).mpr hgeom).mul_left _
      · simp [hn]
    · have hbase0 : Summable (fun n : ℕ =>
          (idealNormCount n : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
        summable_idealNormCount_rpow (by norm_num : (1 : ℝ) < 3 / 2)
      have hbase : Summable (fun n : ℕ =>
          8 * ((idealNormCount n : ℝ) * (n : ℝ) ^ (-(3 : ℝ) / 2))) := by
        simpa only [neg_div] using hbase0.mul_left 8
      refine Summable.of_nonneg_of_le (fun n => tsum_nonneg fun m => by split_ifs <;> positivity)
        (fun n => ?_) hbase
      by_cases hn : 2 ≤ n
      · simp only [hn, ↓reduceIte, tsum_mul_left]
        have hr_le : (n : ℝ) ^ (-(3 : ℝ) / 2) ≤ 1 / 2 := by
          have h2le : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          calc (n : ℝ) ^ (-(3 : ℝ) / 2) ≤ (2 : ℝ) ^ (-(3 : ℝ) / 2) :=
                Real.rpow_le_rpow_of_nonpos (by norm_num) h2le (by norm_num)
            _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
        have hr_nn : 0 ≤ (n : ℝ) ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg n) _
        have hts : ∑' m : ℕ, ((n : ℝ) ^ (-(3 : ℝ) / 2)) ^ (m + 1) =
            (n : ℝ) ^ (-(3 : ℝ) / 2) * (1 - (n : ℝ) ^ (-(3 : ℝ) / 2))⁻¹ := by
          simp_rw [pow_succ']
          rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn (by linarith)]
        rw [hts]
        have hinv_le : (1 - (n : ℝ) ^ (-(3 : ℝ) / 2))⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        have hcard : primeIdealNormCount n ≤ idealNormCount n := by
          unfold primeIdealNormCount idealNormCount
          refine Finset.card_le_card fun π hπ => ?_
          have ⟨hcp, hnorm⟩ := mem_primeIdealNormFinset_iff.mp hπ
          have hpos : 0 < π.norm := norm_pos_of_inFundDomain hcp.1
          have hle : (π.norm : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show π.norm ≤ (n : ℤ) by omega)
          exact Finset.mem_filter.mpr ⟨mem_fundDomainFinset.mpr ⟨hcp.1, hle⟩, hnorm⟩
        have hcardR : (primeIdealNormCount n : ℝ) ≤ (idealNormCount n : ℝ) := by
          exact_mod_cast hcard
        have h1m_pos : 0 < 1 - (n : ℝ) ^ (-(3 : ℝ) / 2) := by linarith
        calc 4 * (primeIdealNormCount n : ℝ) * ((n : ℝ) ^ (-(3 : ℝ) / 2) * (1 - (n : ℝ) ^ (-(3 : ℝ) / 2))⁻¹)
            ≤ 4 * (idealNormCount n : ℝ) * ((n : ℝ) ^ (-(3 : ℝ) / 2) * 2) := by gcongr
          _ = 8 * ((idealNormCount n : ℝ) * (n : ℝ) ^ (-(3 : ℝ) / 2)) := by ring
      · simp only [hn, ↓reduceIte, tsum_zero]; positivity
  have hsum_cexp : Summable (fun p : ℕ × ℕ => c p * Real.exp ((1 / 2) * α p)) :=
    Summable.of_nonneg_of_le (fun p => mul_nonneg (hc_nn p) (Real.exp_pos _).le) hc_le hsum_dom
  -- Show `g z = ∑' p : ℕ × ℕ, (c p : ℂ) * exp (z * (α p : ℂ))` on `ball 0 (1/2)`:
  have hg_eq_tsum : ∀ z ∈ Metric.ball (0 : ℂ) (1 / 2),
      g z = ∑' p : ℕ × ℕ, (c p : ℂ) * Complex.exp (z * (α p : ℂ)) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hre : 1 < (2 - z).re := by
      have := (abs_le.mp ((Complex.abs_re_le_norm z).trans hz.le)).2
      simp; linarith
    have hs0 := summable_rayLogL_terms (RayChar.trivial M) 0 0 hre
    have hs1 := summable_rayLogL_terms χ₁ 0 0 hre
    have hs2 := summable_rayLogL_terms χ₂ 0 0 hre
    have hs12 := summable_rayLogL_terms (χ₁.mul χ₂) 0 0 hre
    have hsum_p : Summable (fun p : ℕ × ℕ => (c p : ℂ) * Complex.exp (z * (α p : ℂ))) := by
      refine Summable.of_norm_bounded hsum_cexp fun p => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc_nn p), Complex.norm_exp]
      by_cases hp : 2 ≤ p.1
      · have hre_le : (z * (α p : ℂ)).re ≤ (1 / 2) * α p := by
          have h1' : (z * (α p : ℂ)).re = z.re * α p := by simp
          rw [h1']
          have hzre : z.re ≤ 1 / 2 := (abs_le.mp ((Complex.abs_re_le_norm z).trans hz.le)).2
          exact mul_le_mul_of_nonneg_right hzre (hα_nn p hp)
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre_le) (hc_nn p)
      · simp [c, hp]
    rw [hsum_p.tsum_prod]
    dsimp only [g, G, rayLogL]
    rw [← hs0.tsum_add hs1, ← (hs0.add hs1).tsum_add hs2, ← ((hs0.add hs1).add hs2).tsum_add hs12]
    refine tsum_congr fun n => ?_
    by_cases hn : 2 ≤ n
    · simp only [hn, ↓reduceIte]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      -- Expand each `rayLogTerm` as `∑' m, (ψ(π) * n^(-(2-z)))^(m+1) / (m+1)` and sum over `π`.
      have hterm_m : ∀ (χ' : RayChar M) (π : CubicInt), π ∈ primeIdealNormFinset n →
          rayLogTerm χ' 0 0 (2 - z) π =
            ∑' m : ℕ, (rayGrossenchar χ' 0 0 π) ^ (m + 1) / ((m + 1 : ℕ) : ℂ) *
              (((n : ℝ) ^ (-(2 * ((m + 1 : ℕ) : ℝ))) : ℝ) : ℂ) * Complex.exp (z * (α (n, m) : ℂ)) := by
        intro χ' π hπ
        have hnorm : π.norm.natAbs = n := (mem_primeIdealNormFinset_iff.mp hπ).2
        unfold rayLogTerm
        rw [hnorm]
        refine tsum_congr fun m => ?_
        rw [mul_pow, ← Complex.cpow_nat_mul]
        have hcpow : (n : ℂ) ^ (((m + 1 : ℕ) : ℂ) * -(2 - z)) =
            (((n : ℝ) ^ (-(2 * ((m + 1 : ℕ) : ℝ))) : ℝ) : ℂ) * Complex.exp (z * (α (n, m) : ℂ)) := by
          rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (by exact_mod_cast hn_pos.ne'),
            ← Complex.ofReal_log hn_pos.le, Real.rpow_def_of_pos hn_pos, Complex.ofReal_exp,
            ← Complex.exp_add]
          congr 1; dsimp only [α]; push_cast; ring
        rw [hcpow]; ring
      have hsum_m_π : ∀ (χ' : RayChar M) (π : CubicInt), π ∈ primeIdealNormFinset n →
          Summable (fun m : ℕ =>
            (rayGrossenchar χ' 0 0 π) ^ (m + 1) / ((m + 1 : ℕ) : ℂ) *
              (((n : ℝ) ^ (-(2 * ((m + 1 : ℕ) : ℝ))) : ℝ) : ℂ) * Complex.exp (z * (α (n, m) : ℂ))) := by
        intro χ' π _
        have hlt1 : (n : ℝ) ^ (-(3 : ℝ) / 2) < 1 := by
          calc (n : ℝ) ^ (-(3 : ℝ) / 2) ≤ (2 : ℝ) ^ (-(3 : ℝ) / 2) :=
                Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hn) (by norm_num)
            _ < (2 : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
            _ = 1 := Real.rpow_zero 2
        have hgeom := (summable_nat_add_iff 1).mpr
          (summable_geometric_of_lt_one (Real.rpow_nonneg hn_pos.le _) hlt1)
        refine Summable.of_norm_bounded hgeom fun m => ?_
        rw [norm_mul, norm_mul, norm_div, Complex.norm_pow, Complex.norm_natCast, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _), Complex.norm_exp]
        have h1' : ‖rayGrossenchar χ' 0 0 π‖ ^ (m + 1) / ((m + 1 : ℕ) : ℝ) ≤ 1 := by
          have hp1 : ‖rayGrossenchar χ' 0 0 π‖ ^ (m + 1) ≤ 1 :=
            pow_le_one₀ (norm_nonneg _) (norm_rayGrossenchar_le_one χ' 0 0 π)
          exact div_le_one_of_le₀ (hp1.trans (by exact_mod_cast Nat.succ_pos m)) (by positivity)
        have hre_le : (z * (α (n, m) : ℂ)).re ≤ (1 / 2) * α (n, m) := by
          have : (z * (α (n, m) : ℂ)).re = z.re * α (n, m) := by simp
          rw [this]
          exact mul_le_mul_of_nonneg_right
            ((abs_le.mp ((Complex.abs_re_le_norm z).trans hz.le)).2) (hα_nn (n, m) hn)
        have hexp : (n : ℝ) ^ (-(2 * ((m + 1 : ℕ) : ℝ))) * Real.exp ((1 / 2) * α (n, m)) =
            ((n : ℝ) ^ (-(3 : ℝ) / 2)) ^ (m + 1) := by
          dsimp only [α]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
            Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos hn_pos, ← Real.exp_add]
          congr 1; ring
        calc ‖rayGrossenchar χ' 0 0 π‖ ^ (m + 1) / ((m + 1 : ℕ) : ℝ) *
              (n : ℝ) ^ (-(2 * ((m + 1 : ℕ) : ℝ))) * Real.exp (z * (α (n, m) : ℂ)).re
            ≤ 1 * (n : ℝ) ^ (-(2 * ((m + 1 : ℕ) : ℝ))) * Real.exp ((1 / 2) * α (n, m)) := by
              gcongr
          _ = ((n : ℝ) ^ (-(3 : ℝ) / 2)) ^ (m + 1) := by rw [one_mul, hexp]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have hrew_sum : ∀ π ∈ primeIdealNormFinset n,
          rayLogTerm (RayChar.trivial M) 0 0 (2 - z) π + rayLogTerm χ₁ 0 0 (2 - z) π +
            rayLogTerm χ₂ 0 0 (2 - z) π + rayLogTerm (χ₁.mul χ₂) 0 0 (2 - z) π =
          ∑' m : ℕ,
            ((if Nat.Coprime n M then
                (1 + (rayGrossenchar χ₁ 0 0 π).re ^ (m + 1)) *
                (1 + (rayGrossenchar χ₂ 0 0 π).re ^ (m + 1))
              else 0 : ℝ) : ℂ) / ((m + 1 : ℕ) : ℂ) *
              (((n : ℝ) ^ (-(2 * ((m + 1 : ℕ) : ℝ))) : ℝ) : ℂ) * Complex.exp (z * (α (n, m) : ℂ)) := by
        intro π hπ
        rw [hterm_m _ π hπ, hterm_m _ π hπ, hterm_m _ π hπ, hterm_m _ π hπ]
        have hs0' := hsum_m_π (RayChar.trivial M) π hπ
        have hs1' := hsum_m_π χ₁ π hπ
        have hs2' := hsum_m_π χ₂ π hπ
        have hs12' := hsum_m_π (χ₁.mul χ₂) π hπ
        rw [← hs0'.tsum_add hs1', ← (hs0'.add hs1').tsum_add hs2',
          ← ((hs0'.add hs1').add hs2').tsum_add hs12']
        refine tsum_congr fun m => ?_
        have ⟨hcp, hnorm⟩ := mem_primeIdealNormFinset_iff.mp hπ
        have hpos : 0 < sigmaReal π := hcp.1.1
        rw [hχ0_val π hpos, hχ12_real π hpos, hnorm]
        have hre1 : rayGrossenchar χ₁ 0 0 π = ((rayGrossenchar χ₁ 0 0 π).re : ℂ) :=
          Complex.ext rfl (by simp [(rayGrossenchar_real_of_isRealQuad hM h1 hpos).1])
        have hre2 : rayGrossenchar χ₂ 0 0 π = ((rayGrossenchar χ₂ 0 0 π).re : ℂ) :=
          Complex.ext rfl (by simp [(rayGrossenchar_real_of_isRealQuad hM h2 hpos).1])
        by_cases hcop : Nat.Coprime n M
        · rw [if_pos hcop, if_pos hcop, one_pow]
          rw [hre1, hre2]; simp only [Complex.ofReal_re]; push_cast; rw [mul_pow]; ring
        · rw [if_neg hcop, if_neg hcop]
          have hnc : ¬ Nat.Coprime π.norm.natAbs M := hnorm.symm ▸ hcop
          have h10 : rayGrossenchar χ₁ 0 0 π = 0 := by
            unfold rayGrossenchar; rw [χ₁.eq_zero_of_not_coprime π hnc, zero_mul]
          have h20 : rayGrossenchar χ₂ 0 0 π = 0 := by
            unfold rayGrossenchar; rw [χ₂.eq_zero_of_not_coprime π hnc, zero_mul]
          rw [h10, h20]; simp
      rw [Finset.sum_congr rfl hrew_sum]
      rw [← Summable.tsum_finsetSum (fun π hπ => by
        have := ((hsum_m_π (RayChar.trivial M) π hπ).add (hsum_m_π χ₁ π hπ)).add
          ((hsum_m_π χ₂ π hπ).add (hsum_m_π (χ₁.mul χ₂) π hπ))
        refine this.congr fun m => ?_
        have ⟨hcp, hnorm⟩ := mem_primeIdealNormFinset_iff.mp hπ
        have hpos : 0 < sigmaReal π := hcp.1.1
        rw [hχ0_val π hpos, hχ12_real π hpos, hnorm]
        have hre1 : rayGrossenchar χ₁ 0 0 π = ((rayGrossenchar χ₁ 0 0 π).re : ℂ) :=
          Complex.ext rfl (by simp [(rayGrossenchar_real_of_isRealQuad hM h1 hpos).1])
        have hre2 : rayGrossenchar χ₂ 0 0 π = ((rayGrossenchar χ₂ 0 0 π).re : ℂ) :=
          Complex.ext rfl (by simp [(rayGrossenchar_real_of_isRealQuad hM h2 hpos).1])
        by_cases hcop : Nat.Coprime n M
        · rw [if_pos hcop, if_pos hcop, one_pow]
          rw [hre1, hre2]; simp only [Complex.ofReal_re]; push_cast; rw [mul_pow]; ring
        · rw [if_neg hcop, if_neg hcop]
          have hnc : ¬ Nat.Coprime π.norm.natAbs M := hnorm.symm ▸ hcop
          have h10 : rayGrossenchar χ₁ 0 0 π = 0 := by
            unfold rayGrossenchar; rw [χ₁.eq_zero_of_not_coprime π hnc, zero_mul]
          have h20 : rayGrossenchar χ₂ 0 0 π = 0 := by
            unfold rayGrossenchar; rw [χ₂.eq_zero_of_not_coprime π hnc, zero_mul]
          rw [h10, h20]; simp)]
      refine tsum_congr fun m => ?_
      dsimp only [c]
      simp only [hn, ↓reduceIte]
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_div]
      push_cast; ring
    · simp [c, hn]
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (1 / 2)) := by
    have hd_tsum : DifferentiableOn ℂ
        (fun z => ∑' p : ℕ × ℕ, (c p : ℂ) * Complex.exp (z * (α p : ℂ)))
        (Metric.ball 0 (1 / 2)) := by
      refine Complex.differentiableOn_tsum_of_summable_norm hsum_cexp
        (fun p => ((differentiable_id.mul_const _).cexp.const_mul _).differentiableOn)
        Metric.isOpen_ball fun p z hz => ?_
      rw [Metric.mem_ball, dist_zero_right] at hz
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc_nn p), Complex.norm_exp]
      by_cases hp : 2 ≤ p.1
      · have hre_le : (z * (α p : ℂ)).re ≤ (1 / 2) * α p := by
          have : (z * (α p : ℂ)).re = z.re * α p := by simp
          rw [this]
          exact mul_le_mul_of_nonneg_right
            ((abs_le.mp ((Complex.abs_re_le_norm z).trans hz.le)).2) (hα_nn p hp)
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre_le) (hc_nn p)
      · simp [c, hp]
    exact hd_tsum.congr hg_eq_tsum
  -- Expand `exp (z * α p)` into power series and swap sums via `Summable.tsum_comm`:
  let pk : ℕ → ℝ := fun k => ∑' p : ℕ × ℕ, c p * (α p ^ k / (k.factorial : ℝ))
  have hpk_nn : ∀ k : ℕ, 0 ≤ pk k := fun k =>
    tsum_nonneg fun p => by
      by_cases hp : 2 ≤ p.1
      · exact mul_nonneg (hc_nn p) (div_nonneg (pow_nonneg (hα_nn p hp) k) (Nat.cast_nonneg _))
      · simp [c, hp]
  have hsum_dbl : ∀ z ∈ Metric.ball (0 : ℂ) (1 / 2),
      Summable (fun q : (ℕ × ℕ) × ℕ =>
        ‖(c q.1 : ℂ) * ((z * (α q.1 : ℂ)) ^ q.2 / (q.2.factorial : ℂ))‖) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    constructor
    · intro p
      have h1 := (Real.summable_pow_div_factorial (‖z‖ * |α p|)).mul_left (c p)
      refine h1.congr fun k => ?_
      rw [norm_mul, norm_div, Complex.norm_pow, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hc_nn p), Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    · refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _)
        (fun p => ?_) hsum_cexp
      by_cases hp : 2 ≤ p.1
      · have hts : ∑' k : ℕ, ‖(c p : ℂ) * ((z * (α p : ℂ)) ^ k / (k.factorial : ℂ))‖ =
            c p * Real.exp (‖z‖ * α p) := by
          have hrew : ∀ k : ℕ, ‖(c p : ℂ) * ((z * (α p : ℂ)) ^ k / (k.factorial : ℂ))‖ =
              c p * ((‖z‖ * α p) ^ k / (k.factorial : ℝ)) := by
            intro k
            rw [norm_mul, norm_div, Complex.norm_pow, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (hc_nn p), Complex.norm_real, Real.norm_of_nonneg (hα_nn p hp),
              Complex.norm_natCast]
          simp_rw [hrew]
          have hexp_tsum : Real.exp (‖z‖ * α p) = ∑' k : ℕ, (‖z‖ * α p) ^ k / (k.factorial : ℝ) := by
            rw [congrFun Real.exp_eq_exp_ℝ (‖z‖ * α p), NormedSpace.exp_eq_tsum_div]
          rw [tsum_mul_left, ← hexp_tsum]
        rw [hts]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right hz.le (hα_nn p hp))) (hc_nn p)
      · simp [c, hp]
  have hg_pow : ∀ z ∈ Metric.ball (0 : ℂ) (1 / 2),
      g z = ∑' k : ℕ, (pk k : ℂ) * z ^ k := by
    intro z hz
    rw [hg_eq_tsum z hz]
    have hcomm := Summable.tsum_comm
      (f := fun (p : ℕ × ℕ) (k : ℕ) => (c p : ℂ) * ((z * (α p : ℂ)) ^ k / (k.factorial : ℂ)))
      (hsum_dbl z hz).of_norm
    have hlhs : ∑' p : ℕ × ℕ, (c p : ℂ) * Complex.exp (z * (α p : ℂ)) =
        ∑' p : ℕ × ℕ, ∑' k : ℕ, (c p : ℂ) * ((z * (α p : ℂ)) ^ k / (k.factorial : ℂ)) := by
      refine tsum_congr fun p => ?_
      rw [congrFun Complex.exp_eq_exp_ℂ (z * (α p : ℂ)), NormedSpace.exp_eq_tsum_div, tsum_mul_left]
    rw [hlhs, hcomm.symm]
    refine tsum_congr fun k => ?_
    dsimp only [pk]
    rw [Complex.ofReal_tsum, ← tsum_mul_right]
    refine tsum_congr fun p => ?_
    rw [mul_pow]; push_cast; ring
  -- Extract `iteratedDeriv k g 0 = k! * (pk k : ℂ)` via `tsum_pow_coeff_unique`:
  have hg_deriv_nn : ∀ k : ℕ, (iteratedDeriv k g 0).im = 0 ∧ 0 ≤ (iteratedDeriv k g 0).re := by
    have ha_norm : ∀ z ∈ Metric.ball (0 : ℂ) (1 / 4),
        Summable (fun k : ℕ => ‖(((k.factorial : ℂ)⁻¹ * iteratedDeriv k g 0) * z ^ k)‖) := by
      intro z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      have hdiff38 : DiffContOnCl ℂ g (Metric.ball 0 (3 / 8)) :=
        ⟨hg_diff.mono (Metric.ball_subset_ball (by norm_num)),
         (hg_diff.mono (Metric.closedBall_subset_ball (by norm_num))).continuousOn.mono
           Metric.closure_ball_subset_closedBall⟩
      have hcomp_sph : IsCompact (Metric.sphere (0 : ℂ) (3 / 8)) := isCompact_sphere 0 (3 / 8)
      have hcont_sph : ContinuousOn (fun w => ‖g w‖) (Metric.sphere (0 : ℂ) (3 / 8)) :=
        (hg_diff.mono (Metric.sphere_subset_closedBall.trans
          (Metric.closedBall_subset_ball (by norm_num)))).continuousOn.norm
      obtain ⟨Cg, hCg⟩ := hcomp_sph.exists_bound_of_continuousOn hcont_sph
      set Cg' : ℝ := max Cg 1
      have hCg'_pos : 0 < Cg' := lt_of_lt_of_le one_pos (le_max_right _ _)
      have hsph : ∀ w ∈ Metric.sphere (0 : ℂ) (3 / 8), ‖g w‖ ≤ Cg' := fun w hw =>
        (le_trans (le_abs_self _) (hCg w hw)).trans (le_max_left _ _)
      have hgeom : Summable (fun k : ℕ => Cg' * (2 / 3 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left Cg'
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hgeom
      have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
        (by norm_num : (0 : ℝ) < 3 / 8) hdiff38 hsph
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_pow]
      have hfk_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have h1 : ((k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k g 0‖) ≤ Cg' / (3 / 8 : ℝ) ^ k := by
        calc (k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k g 0‖
            ≤ (k.factorial : ℝ)⁻¹ * ((k.factorial : ℝ) * Cg' / (3 / 8 : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_left hc (by positivity)
          _ = Cg' / (3 / 8 : ℝ) ^ k := by field_simp [hfk_pos.ne']
      have h2 : ‖z‖ ^ k ≤ (1 / 4 : ℝ) ^ k := pow_le_pow_left₀ (norm_nonneg z) hz.le k
      calc (k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k g 0‖ * ‖z‖ ^ k
          ≤ (Cg' / (3 / 8 : ℝ) ^ k) * (1 / 4 : ℝ) ^ k :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = Cg' * ((1 / 4 : ℝ) * (3 / 8 : ℝ)⁻¹) ^ k := by rw [mul_pow, inv_pow]; ring
        _ = Cg' * (2 / 3 : ℝ) ^ k := by norm_num
    have hcoeff : ∀ k : ℕ, (k.factorial : ℂ)⁻¹ * iteratedDeriv k g 0 = (pk k : ℂ) := by
      refine tsum_pow_coeff_unique (by norm_num : (0 : ℝ) < 1 / 4) ha_norm
        (fun z hz => ?_)
        (fun z hz => ?_)
      · have hz' : z ∈ Metric.ball (0 : ℂ) (1 / 2) := Metric.ball_subset_ball (by norm_num) hz
        have hsum_swap : Summable (fun q : ℕ × (ℕ × ℕ) =>
            ‖(c q.2 : ℂ) * ((z * (α q.2 : ℂ)) ^ q.1 / (q.1.factorial : ℂ))‖) :=
          ((Equiv.prodComm ℕ (ℕ × ℕ)).summable_iff (f := fun q : (ℕ × ℕ) × ℕ =>
            ‖(c q.1 : ℂ) * ((z * (α q.1 : ℂ)) ^ q.2 / (q.2.factorial : ℂ))‖)).mpr (hsum_dbl z hz')
        have h1 := ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hsum_swap).2
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) h1
        dsimp only [pk]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hpk_nn k), Complex.norm_pow, ← tsum_mul_right]
        refine (Summable.tsum_le_tsum (fun p => ?_) ?_ ?_)
        · by_cases hp : 2 ≤ p.1
          · rw [norm_mul, norm_div, Complex.norm_pow, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (hc_nn p), Complex.norm_real, Real.norm_of_nonneg (hα_nn p hp),
              Complex.norm_natCast, mul_pow]
            exact le_of_eq (by dsimp only [α]; rw [mul_pow]; ring)
          · simp [c, hp]
        · have hsp : Summable (fun p : ℕ × ℕ =>
              ‖(c p : ℂ) * ((z * (α p : ℂ)) ^ k / (k.factorial : ℂ))‖) :=
            ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hsum_swap).1 k
          refine hsp.congr fun p => ?_
          by_cases hp : 2 ≤ p.1
          · rw [norm_mul, norm_div, Complex.norm_pow, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (hc_nn p), Complex.norm_real, Real.norm_of_nonneg (hα_nn p hp),
              Complex.norm_natCast, mul_pow]; ring
          · simp [c, hp]
        · exact ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hsum_swap).1 k
      · have hz' : z ∈ Metric.ball (0 : ℂ) (1 / 2) := Metric.ball_subset_ball (by norm_num) hz
        have htay := Complex.taylorSeries_eq_on_ball hg_diff hz'
        rw [← hg_pow z hz', ← htay]
        refine tsum_congr fun k => ?_
        simp only [smul_eq_mul, sub_zero]; ring
    intro k
    have hfk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have heq : iteratedDeriv k g 0 = (k.factorial : ℂ) * (pk k : ℂ) := by
      have h1 := congrArg (fun w => (k.factorial : ℂ) * w) (hcoeff k)
      simpa [mul_inv_cancel_left₀ hfk] using h1
    rw [heq]
    simp only [Complex.mul_im, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, add_zero, sub_zero]
    exact ⟨by simp, mul_nonneg (Nat.cast_nonneg _) (hpk_nn k)⟩
  -- Apply `iteratedDeriv_cexp_comp_nonneg` and match `F (2 - z) = exp (g z)` on `ball 0 (1/2)`:
  have hev_F : (fun z => F (2 - z)) =ᶠ[𝓝 (0 : ℂ)] (fun z => Complex.exp (g z)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))] with z hz
    exact hF_eq_exp z hz
  intro n
  rw [Filter.EventuallyEq.iteratedDeriv_eq n hev_F]
  have hnn := iteratedDeriv_cexp_comp_nonneg (by norm_num : (0 : ℝ) < 1 / 2) hg_diff hg_deriv_nn n
  refine ⟨hnn.1, hnn.2, fun hn0 => ?_⟩
  subst hn0
  simp only [iteratedDeriv_zero]
  rw [hF_eq_exp 0 (Metric.mem_ball_self (by norm_num))]
  have h0 := hg_deriv_nn 0
  simp only [iteratedDeriv_zero] at h0
  rw [Complex.exp_re, h0.1, Real.cos_zero, mul_one]
  exact Real.one_le_exp h0.2

/-! ## Section 3: Estermann's Residue Lower Bound -/

/-- `iteratedDeriv n (fun z => (1 - z)⁻¹) 0 = n.factorial`. -/
private lemma iteratedDeriv_inv_one_sub_zero (n : ℕ) :
    iteratedDeriv n (fun z : ℂ => (1 - z)⁻¹) 0 = (n.factorial : ℂ) := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => (1 - z)⁻¹) (Metric.ball 0 (1 / 2)) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hne : (1 : ℂ) - z ≠ 0 := by
      intro h0
      have hz1 : z = 1 := (sub_eq_zero.mp h0).symm
      rw [hz1, norm_one] at hz; linarith
    exact ((differentiableAt_const _).sub differentiableAt_id).inv hne |>.differentiableWithinAt
  have hgeom : ∀ z ∈ Metric.ball (0 : ℂ) (1 / 2),
      (1 - z)⁻¹ = ∑' k : ℕ, (1 : ℂ) * z ^ k := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    simp only [one_mul]
    exact (tsum_geometric_of_norm_lt_one (by linarith)).symm
  have ha_norm : ∀ z ∈ Metric.ball (0 : ℂ) (1 / 4),
      Summable (fun k : ℕ => ‖(((k.factorial : ℂ)⁻¹ * iteratedDeriv k (fun w : ℂ => (1 - w)⁻¹) 0) * z ^ k)‖) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hdiff38 : DiffContOnCl ℂ (fun w : ℂ => (1 - w)⁻¹) (Metric.ball 0 (3 / 8)) :=
      ⟨hdiff.mono (Metric.ball_subset_ball (by norm_num)),
       (hdiff.mono (Metric.closedBall_subset_ball (by norm_num))).continuousOn.mono
         Metric.closure_ball_subset_closedBall⟩
    have hsph : ∀ w ∈ Metric.sphere (0 : ℂ) (3 / 8), ‖((1 : ℂ) - w)⁻¹‖ ≤ 2 := by
      intro w hw
      rw [Metric.mem_sphere, dist_zero_right] at hw
      have hge : (1 : ℝ) / 2 ≤ ‖(1 : ℂ) - w‖ := by
        have := norm_sub_norm_le (1 : ℂ) w; rw [norm_one, hw] at this; linarith
      rw [norm_inv]
      exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
    have hgeom' : Summable (fun k : ℕ => (2 : ℝ) * (2 / 3 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hgeom'
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
      (by norm_num : (0 : ℝ) < 3 / 8) hdiff38 hsph
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_pow]
    have hfk_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have h1 : ((k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k (fun w : ℂ => (1 - w)⁻¹) 0‖) ≤
        2 / (3 / 8 : ℝ) ^ k := by
      calc (k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k (fun w : ℂ => (1 - w)⁻¹) 0‖
          ≤ (k.factorial : ℝ)⁻¹ * ((k.factorial : ℝ) * 2 / (3 / 8 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left hc (by positivity)
        _ = 2 / (3 / 8 : ℝ) ^ k := by field_simp [hfk_pos.ne']
    have h2 : ‖z‖ ^ k ≤ (1 / 4 : ℝ) ^ k := pow_le_pow_left₀ (norm_nonneg z) hz.le k
    calc (k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k (fun w : ℂ => (1 - w)⁻¹) 0‖ * ‖z‖ ^ k
        ≤ (2 / (3 / 8 : ℝ) ^ k) * (1 / 4 : ℝ) ^ k := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 2 * ((1 / 4 : ℝ) * (3 / 8 : ℝ)⁻¹) ^ k := by rw [mul_pow, inv_pow]; ring
      _ = 2 * (2 / 3 : ℝ) ^ k := by norm_num
  have hcoeff := tsum_pow_coeff_unique (by norm_num : (0 : ℝ) < 1 / 4) ha_norm
    (fun z hz => by
      rw [Metric.mem_ball, dist_zero_right] at hz
      have h1 := summable_geometric_of_lt_one (norm_nonneg z) (by linarith : ‖z‖ < 1)
      refine h1.congr fun k => by rw [one_mul, Complex.norm_pow])
    (fun z hz => by
      have hz' : z ∈ Metric.ball (0 : ℂ) (1 / 2) := Metric.ball_subset_ball (by norm_num) hz
      rw [← hgeom z hz', ← Complex.taylorSeries_eq_on_ball hdiff hz']
      refine tsum_congr fun k => by simp only [smul_eq_mul, sub_zero]; ring)
    n
  have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h1 := congrArg (fun w => (n.factorial : ℂ) * w) hcoeff
  simpa [mul_inv_cancel_left₀ hfn] using h1

/-- **Estermann's Residue Lower Bound**: If `χ₁, χ₂ : RayChar M` are real quadratic with
    `(χ₁.mul χ₂).isNontrivial` and `β ∈ (9/10, 1)` satisfies `rayHeckeLExt χ₁ 0 0 β = 0`,
    then the residue `λ = rayPrincipalResidue M * L(1, χ₁) * L(1, χ₂) * L(1, χ₁ * χ₂)`
    satisfies `‖λ‖ >= (1 - β) / (2 * (2 - β)^N)` where `N <= 300 * log (2 * M) + C_N`. -/
theorem estermann_residue_lower_bound :
    ∃ C_h > 0, ∀ {M : ℕ}, 1 ≤ M → ∀ (χ₁ χ₂ : RayChar M) (β : ℝ),
      χ₁.isRealQuad → χ₂.isRealQuad → (χ₁.mul χ₂).isNontrivial →
      (9 : ℝ) / 10 < β → β < 1 →
      rayHeckeLExt χ₁ 0 0 (β : ℂ) = 0 →
      let M_h : ℝ := C_h * (M : ℝ) ^ 24
      let N : ℕ := Nat.ceil (12 * Real.log (24 * M_h + 2)) + 1
      (1 - β) / (2 * (2 - β) ^ N) ≤
        rayPrincipalResidue M * ‖rayHeckeLExt χ₁ 0 0 1‖ *
          ‖rayHeckeLExt χ₂ 0 0 1‖ * ‖rayHeckeLExt (χ₁.mul χ₂) 0 0 1‖ := by
  obtain ⟨C_ext, hCext_pos, hCext_nt, hCext_triv⟩ := norm_rayHeckeLExt_polyM
  -- Bound on `h(z) = F(2 - z) - λ / (1 - z)` on `|z| = 6/5`:
  -- On `|z| = 6/5`, `Re(2 - z) >= 4/5 >= 3/4`, `Re(2 - z) <= 16/5`? Wait: `|z| = 6/5` has `Re(2 - z)` up to `16/5`!
  -- To stay in `3/4 <= Re(2 - z) <= 2`, shift center to `s_c = 11/8`?
  -- NO! For `Re(2 - z) > 2`, `rayHeckeLExt` is bounded by `∑ n^{-2}` (trivial absolute constant)!
  -- Even simpler: on `|z| = 6/5`, if `Re(2 - z) > 2` then `‖L(2 - z)‖ <= ‖ζ_K(2)‖`!
  have hzeta2_bnd : ∃ C_gt2 > 0, ∀ {M : ℕ}, 1 ≤ M → ∀ (χ : RayChar M) (w : ℂ),
      2 ≤ w.re → ‖rayHeckeLExt χ 0 0 w‖ ≤ C_gt2 := by
    have hsum2 := summable_idealNormCount_rpow (by norm_num : (1 : ℝ) < 2)
    refine ⟨(∑' n : ℕ, (idealNormCount n : ℝ) * (n : ℝ) ^ (-2 : ℝ)) + 1, by
      have : 0 ≤ ∑' n : ℕ, (idealNormCount n : ℝ) * (n : ℝ) ^ (-2 : ℝ) :=
        tsum_nonneg fun n => by positivity
      linarith, fun {M} hM χ w hw => ?_⟩
    rw [rayHeckeLExt_eq_of_re_gt_one hM χ 0 0 (by linarith)]
    unfold rayHeckeL
    have hpt : ∀ n : ℕ, ‖(∑ z ∈ idealNormFinset n, rayGrossenchar χ 0 0 z) * (n : ℂ) ^ (-w)‖ ≤
        (idealNormCount n : ℝ) * (n : ℝ) ^ (-2 : ℝ) := by
      intro n
      by_cases hn0 : n = 0
      · subst hn0; simp [idealNormFinset_zero]
      · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
          Complex.neg_re]
        have hS : ‖∑ z ∈ idealNormFinset n, rayGrossenchar χ 0 0 z‖ ≤ (idealNormCount n : ℝ) := by
          calc ‖∑ z ∈ idealNormFinset n, rayGrossenchar χ 0 0 z‖
              ≤ ∑ z ∈ idealNormFinset n, ‖rayGrossenchar χ 0 0 z‖ := norm_sum_le _ _
            _ ≤ ∑ _z ∈ idealNormFinset n, (1 : ℝ) :=
                Finset.sum_le_sum fun z _ => norm_rayGrossenchar_le_one χ 0 0 z
            _ = (idealNormCount n : ℝ) := by simp [idealNormCount]
        have hpow : (n : ℝ) ^ (-w.re) ≤ (n : ℝ) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
        exact mul_le_mul hS hpow (Real.rpow_nonneg hn_pos.le _) (Nat.cast_nonneg _)
    have hnorm_sum : Summable (fun n : ℕ => ‖(∑ z ∈ idealNormFinset n, rayGrossenchar χ 0 0 z) * (n : ℂ) ^ (-w)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hsum2
    calc ‖∑' n : ℕ, (∑ z ∈ idealNormFinset n, rayGrossenchar χ 0 0 z) * (n : ℂ) ^ (-w)‖
        ≤ ∑' n : ℕ, ‖(∑ z ∈ idealNormFinset n, rayGrossenchar χ 0 0 z) * (n : ℂ) ^ (-w)‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' n : ℕ, (idealNormCount n : ℝ) * (n : ℝ) ^ (-2 : ℝ) :=
          Summable.tsum_le_tsum hpt hnorm_sum hsum2
      _ ≤ (∑' n : ℕ, (idealNormCount n : ℝ) * (n : ℝ) ^ (-2 : ℝ)) + 1 := by linarith
  obtain ⟨C_gt2, hCgt2_pos, hCgt2⟩ := hzeta2_bnd
  set C1 : ℝ := max (25 * C_ext) C_gt2
  have hC1_pos : 0 < C1 := lt_of_lt_of_le hCgt2_pos (le_max_right _ _)
  set C_h : ℝ := 10 * C1 ^ 4 + 5 * gamma0 * C1 ^ 3 + 1
  have hCh_pos : 0 < C_h := by have := gamma0_pos; unfold C_h; positivity
  refine ⟨C_h, hCh_pos, fun {M} hM χ₁ χ₂ β h1 h2 h12_nt hβ_lo hβ_hi hβ_zero => ?_⟩
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM6_ge1 : (1 : ℝ) ≤ (M : ℝ) ^ 6 := one_le_pow₀ hM1
  have hM18_ge1 : (1 : ℝ) ≤ (M : ℝ) ^ 18 := one_le_pow₀ hM1
  have hM24_ge1 : (1 : ℝ) ≤ (M : ℝ) ^ 24 := one_le_pow₀ hM1
  set M_h : ℝ := C_h * (M : ℝ) ^ 24
  have hMh_pos : 0 < M_h := by positivity
  set N : ℕ := Nat.ceil (12 * Real.log (24 * M_h + 2)) + 1
  let F : ℂ → ℂ := fun s =>
    rayHeckeLExt (RayChar.trivial M) 0 0 s * rayHeckeLExt χ₁ 0 0 s *
      rayHeckeLExt χ₂ 0 0 s * rayHeckeLExt (χ₁.mul χ₂) 0 0 s
  let lamC : ℂ := (rayPrincipalResidue M : ℂ) * rayHeckeLExt χ₁ 0 0 1 *
    rayHeckeLExt χ₂ 0 0 1 * rayHeckeLExt (χ₁.mul χ₂) 0 0 1
  -- `lamC` is real since `χ₁, χ₂, χ₁*χ₂` are real quadratic!
  have h12_rq : (χ₁.mul χ₂).isRealQuad := by
    refine ⟨h12_nt, ?_, ?_⟩
    · rintro ⟨r, hr, hne⟩
      apply hne
      have hcop : Nat.Coprime r.norm.natAbs M := (Finset.mem_filter.mp hr).2
      change (χ₁.val r * χ₂.val r) * (χ₁.val r * χ₂.val r) = 1
      rcases χ₁.val_eq_one_or_neg_one_of_isRealQuad hM h1 r hcop with ha | ha <;>
      rcases χ₂.val_eq_one_or_neg_one_of_isRealQuad hM h2 r hcop with hb | hb <;>
      simp [ha, hb]
    · have hfu : (χ₁.mul χ₂).val CubicInt.fundUnit = 1 := by
        change χ₁.val CubicInt.fundUnit * χ₂.val CubicInt.fundUnit = 1
        rw [χ₁.val_fundUnit_eq_one_of_isRealQuad hM h1,
          χ₂.val_fundUnit_eq_one_of_isRealQuad hM h2, mul_one]
      unfold sqShift thetaOf
      rw [hfu, Complex.arg_one]
      simp
  have hlam_im : lamC.im = 0 := by
    have hi1 := rayHeckeLExt_im_eq_zero_of_isRealQuad hM h1 1
    have hi2 := rayHeckeLExt_im_eq_zero_of_isRealQuad hM h2 1
    have hi12 := rayHeckeLExt_im_eq_zero_of_isRealQuad hM h12_rq 1
    simp only [Complex.ofReal_one] at hi1 hi2 hi12
    dsimp only [lamC]
    simp [Complex.mul_im, hi1, hi2, hi12]
  -- Define `h(z) = F(2 - z) - lamC / (1 - z)` (with removable singularity filled at `z = 1`).
  let f : ℂ → ℂ := fun z => F (2 - z)
  -- On `Metric.closedBall 0 (6/5)`, `Re(2 - z) >= 4/5 > 2/3`.
  -- Express `h` explicitly using `rayTrivProd` so it is manifestly holomorphic at `z = 1`!
  let P3 : ℂ → ℂ := fun w =>
    rayHeckeLExt χ₁ 0 0 w * rayHeckeLExt χ₂ 0 0 w * rayHeckeLExt (χ₁.mul χ₂) 0 0 w
  let h : ℂ → ℂ := fun z =>
    if z = 1 then
      deriv (fun w => rayTrivProd (RayChar.trivial M) w * P3 w) 1
    else
      F (2 - z) - lamC * (1 - z)⁻¹
  have hP3_diff : DifferentiableOn ℂ P3 {w : ℂ | (2 : ℝ) / 3 < w.re} := by
    intro w hw
    exact (((differentiableAt_rayHeckeLExt_nontrivial hM χ₁ 0 0 (Or.inl h1.1) hw).mul
      (differentiableAt_rayHeckeLExt_nontrivial hM χ₂ 0 0 (Or.inl h2.1) hw)).mul
      (differentiableAt_rayHeckeLExt_nontrivial hM (χ₁.mul χ₂) 0 0 (Or.inl h12_nt) hw)).differentiableWithinAt
  have hTP_diff : DifferentiableOn ℂ (fun w => rayTrivProd (RayChar.trivial M) w * P3 w)
      {w : ℂ | (2 : ℝ) / 3 < w.re} := by
    have htriv0 : ¬ (RayChar.trivial M).isNontrivial := by
      rintro ⟨r, hr, hne⟩
      exact hne (by simp [RayChar.trivial, (Finset.mem_filter.mp hr).2])
    exact (differentiableOn_rayTrivProd hM (RayChar.trivial M) htriv0).mul hP3_diff
  have hTP_at1 : rayTrivProd (RayChar.trivial M) 1 * P3 1 = lamC := by
    simp only [rayTrivProd, ↓reduceIte, P3, lamC]; ring
  have hh_eq_dslope : ∀ z : ℂ,
      h z = dslope (fun w => rayTrivProd (RayChar.trivial M) w * P3 w) 1 (2 - z) := by
    intro z
    by_cases hz1 : z = 1
    · subst hz1
      simp only [h, ↓reduceIte, show (2 : ℂ) - 1 = 1 by ring, dslope_same]
    · have h2z_ne1 : (2 : ℂ) - z ≠ 1 := by
        intro heq; apply hz1; linear_combination -heq
      have hsub : (2 : ℂ) - z - 1 = 1 - z := by ring
      simp only [h, hz1, ↓reduceIte, dslope_of_ne _ h2z_ne1, slope_def_field, hsub, hTP_at1]
      simp only [rayTrivProd, h2z_ne1, ↓reduceIte, F, P3, hsub]
      have hne : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
      field_simp [hne]
  have hh_diff : DifferentiableOn ℂ h (Metric.closedBall 0 (6 / 5)) := by
    have hrew : h = fun z => dslope (fun w => rayTrivProd (RayChar.trivial M) w * P3 w) 1 (2 - z) :=
      funext hh_eq_dslope
    rw [hrew]
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hre : (2 : ℝ) / 3 < (2 - z).re := by
      have := (abs_le.mp ((Complex.abs_re_le_norm z).trans hz)).2
      simp; linarith
    have hd_dslope : DifferentiableAt ℂ
        (dslope (fun w => rayTrivProd (RayChar.trivial M) w * P3 w) 1) (2 - z) := by
      have hopen : IsOpen {w : ℂ | (2 : ℝ) / 3 < w.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      have h1_mem : (1 : ℂ) ∈ {w : ℂ | (2 : ℝ) / 3 < w.re} := by simp; norm_num
      have hds_on : DifferentiableOn ℂ
          (dslope (fun w => rayTrivProd (RayChar.trivial M) w * P3 w) 1)
          {w : ℂ | (2 : ℝ) / 3 < w.re} :=
        (Complex.differentiableOn_dslope (hopen.mem_nhds h1_mem)).mpr hTP_diff
      exact (hds_on (2 - z) hre).differentiableAt (hopen.mem_nhds hre)
    have hsub : DifferentiableAt ℂ (fun w : ℂ => (2 : ℂ) - w) z :=
      (differentiableAt_const _).sub differentiableAt_id
    exact (hd_dslope.comp z hsub).differentiableWithinAt
  -- Bound `‖h z‖ <= M_h` on `Metric.sphere 0 (6/5)`:
  have hL_nt_bnd : ∀ (χ : RayChar M) (w : ℂ), χ.isNontrivial →
      (3 : ℝ) / 4 ≤ w.re → ‖w‖ ≤ 4 → ‖rayHeckeLExt χ 0 0 w‖ ≤ C1 * (M : ℝ) ^ 6 := by
    intro χ w hnt hw_lo hw_norm
    by_cases hw2 : w.re ≤ 2
    · have hb := hCext_nt hM χ 0 0 w (Or.inl hnt) hw_lo hw2
      simp only [abs_zero, Int.cast_zero, add_zero, mul_one] at hb
      have hC1_ge : 5 * C_ext ≤ C1 := by
        have : 25 * C_ext ≤ C1 := le_max_left _ _
        linarith
      calc ‖rayHeckeLExt χ 0 0 w‖ ≤ C_ext * (M : ℝ) ^ 6 * (1 + ‖w‖) := hb
        _ ≤ C_ext * (M : ℝ) ^ 6 * 5 := by gcongr; linarith
        _ = (5 * C_ext) * (M : ℝ) ^ 6 := by ring
        _ ≤ C1 * (M : ℝ) ^ 6 := by gcongr
    · have hb := hCgt2 hM χ w (le_of_not_ge hw2)
      have hC1_ge : C_gt2 ≤ C1 := le_max_right _ _
      calc ‖rayHeckeLExt χ 0 0 w‖ ≤ C_gt2 := hb
        _ ≤ C1 := hC1_ge
        _ ≤ C1 * (M : ℝ) ^ 6 := le_mul_of_one_le_right hC1_pos.le hM6_ge1
  have hL0_bnd : ∀ w : ℂ, (3 : ℝ) / 4 ≤ w.re → ‖w‖ ≤ 4 → (1 : ℝ) / 5 ≤ ‖w - 1‖ →
      ‖rayHeckeLExt (RayChar.trivial M) 0 0 w‖ ≤ 5 * C1 * (M : ℝ) ^ 6 := by
    intro w hw_lo hw_norm hw1
    by_cases hw2 : w.re ≤ 2
    · have htriv0 : ¬ (RayChar.trivial M).isNontrivial := by
        rintro ⟨r, hr, hne⟩
        exact hne (by simp [RayChar.trivial, (Finset.mem_filter.mp hr).2])
      have hb := hCext_triv hM (RayChar.trivial M) w htriv0 hw_lo hw2
      rw [norm_mul] at hb
      have hC1_ge : 25 * C_ext ≤ C1 := le_max_left _ _
      have hdiv : ‖rayHeckeLExt (RayChar.trivial M) 0 0 w‖ ≤
          (C_ext * (M : ℝ) ^ 6 * (1 + ‖w‖) ^ 2) / ‖w - 1‖ := by
        rw [le_div_iff₀ (by linarith)]; linarith
      calc ‖rayHeckeLExt (RayChar.trivial M) 0 0 w‖
          ≤ (C_ext * (M : ℝ) ^ 6 * (1 + ‖w‖) ^ 2) / ‖w - 1‖ := hdiv
        _ ≤ (C_ext * (M : ℝ) ^ 6 * 5 ^ 2) / (1 / 5) :=
            div_le_div₀ (by positivity) (by gcongr; linarith) (by norm_num) hw1
        _ = 5 * (25 * C_ext) * (M : ℝ) ^ 6 := by ring
        _ ≤ 5 * C1 * (M : ℝ) ^ 6 := by gcongr
    · have hb := hCgt2 hM (RayChar.trivial M) w (le_of_not_ge hw2)
      have hC1_ge : C_gt2 ≤ C1 := le_max_right _ _
      calc ‖rayHeckeLExt (RayChar.trivial M) 0 0 w‖ ≤ C_gt2 := hb
        _ ≤ C1 := hC1_ge
        _ ≤ 5 * C1 * (M : ℝ) ^ 6 := by
            have : C1 ≤ C1 * (M : ℝ) ^ 6 := le_mul_of_one_le_right hC1_pos.le hM6_ge1
            linarith
  have hlam_bnd : ‖lamC‖ ≤ gamma0 * C1 ^ 3 * (M : ℝ) ^ 18 := by
    dsimp only [lamC]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (rayPrincipalResidue_pos hM).le]
    have hr := rayPrincipalResidue_le_gamma0 hM
    have hb1 := hL_nt_bnd χ₁ 1 h1.1 (by norm_num) (by norm_num)
    have hb2 := hL_nt_bnd χ₂ 1 h2.1 (by norm_num) (by norm_num)
    have hb12 := hL_nt_bnd (χ₁.mul χ₂) 1 h12_nt (by norm_num) (by norm_num)
    have hgam_nn : 0 ≤ gamma0 := gamma0_pos.le
    calc rayPrincipalResidue M * ‖rayHeckeLExt χ₁ 0 0 1‖ *
          ‖rayHeckeLExt χ₂ 0 0 1‖ * ‖rayHeckeLExt (χ₁.mul χ₂) 0 0 1‖
        ≤ gamma0 * (C1 * (M : ℝ) ^ 6) * (C1 * (M : ℝ) ^ 6) * (C1 * (M : ℝ) ^ 6) := by gcongr
      _ = gamma0 * C1 ^ 3 * (M : ℝ) ^ 18 := by ring
  have hh_sph : ∀ z ∈ Metric.sphere (0 : ℂ) (6 / 5), ‖h z‖ ≤ M_h := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have hz_ne1 : z ≠ 1 := by intro h0; subst h0; simp at hz; norm_num at hz
    have h1mz_ge : (1 : ℝ) / 5 ≤ ‖1 - z‖ := by
      have := norm_sub_norm_le z 1; rw [hz, norm_one] at this; rw [norm_sub_rev]; linarith
    have hw_re : (3 : ℝ) / 4 ≤ (2 - z).re := by
      have := (abs_le.mp ((Complex.abs_re_le_norm z).trans hz.le)).2
      simp; linarith
    have hw_norm : ‖(2 : ℂ) - z‖ ≤ 4 := by
      calc ‖(2 : ℂ) - z‖ ≤ ‖(2 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
        _ ≤ 2 + 6 / 5 := by rw [Complex.norm_ofNat, hz]
        _ ≤ 4 := by norm_num
    have hw1_ge : (1 : ℝ) / 5 ≤ ‖(2 : ℂ) - z - 1‖ := by
      have : (2 : ℂ) - z - 1 = 1 - z := by ring
      rw [this]; exact h1mz_ge
    simp only [h, hz_ne1, ↓reduceIte]
    have hF_le : ‖F (2 - z)‖ ≤ 5 * C1 ^ 4 * (M : ℝ) ^ 24 := by
      dsimp only [F]
      rw [norm_mul, norm_mul, norm_mul]
      have hb0 := hL0_bnd (2 - z) hw_re hw_norm hw1_ge
      have hb1 := hL_nt_bnd χ₁ (2 - z) h1.1 hw_re hw_norm
      have hb2 := hL_nt_bnd χ₂ (2 - z) h2.1 hw_re hw_norm
      have hb12 := hL_nt_bnd (χ₁.mul χ₂) (2 - z) h12_nt hw_re hw_norm
      calc ‖rayHeckeLExt (RayChar.trivial M) 0 0 (2 - z)‖ * ‖rayHeckeLExt χ₁ 0 0 (2 - z)‖ *
            ‖rayHeckeLExt χ₂ 0 0 (2 - z)‖ * ‖rayHeckeLExt (χ₁.mul χ₂) 0 0 (2 - z)‖
          ≤ (5 * C1 * (M : ℝ) ^ 6) * (C1 * (M : ℝ) ^ 6) *
              (C1 * (M : ℝ) ^ 6) * (C1 * (M : ℝ) ^ 6) := by gcongr
        _ = 5 * C1 ^ 4 * (M : ℝ) ^ 24 := by ring
    have hpole_le : ‖lamC * (1 - z)⁻¹‖ ≤ 5 * gamma0 * C1 ^ 3 * (M : ℝ) ^ 24 := by
      rw [norm_mul, norm_inv]
      have hinv : ‖(1 : ℂ) - z‖⁻¹ ≤ 5 := (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
      have hM18_24 : (M : ℝ) ^ 18 ≤ (M : ℝ) ^ 24 := pow_le_pow_right₀ hM1 (by norm_num)
      have hgam_nn : 0 ≤ gamma0 := gamma0_pos.le
      calc ‖lamC‖ * ‖(1 : ℂ) - z‖⁻¹
          ≤ (gamma0 * C1 ^ 3 * (M : ℝ) ^ 18) * 5 := by gcongr
        _ = 5 * gamma0 * C1 ^ 3 * (M : ℝ) ^ 18 := by ring
        _ ≤ 5 * gamma0 * C1 ^ 3 * (M : ℝ) ^ 24 := by gcongr
    calc ‖F (2 - z) - lamC * (1 - z)⁻¹‖
        ≤ ‖F (2 - z)‖ + ‖lamC * (1 - z)⁻¹‖ := norm_sub_le _ _
      _ ≤ 5 * C1 ^ 4 * (M : ℝ) ^ 24 + 5 * gamma0 * C1 ^ 3 * (M : ℝ) ^ 24 := by linarith
      _ ≤ (10 * C1 ^ 4 + 5 * gamma0 * C1 ^ 3 + 1) * (M : ℝ) ^ 24 := by
          have : 0 ≤ C1 ^ 4 * (M : ℝ) ^ 24 := by positivity
          nlinarith
      _ = M_h := rfl
  -- Cauchy bound on Taylor coefficients `b_n = iteratedDeriv n h 0 / n!`:
  have hb_bnd : ∀ n : ℕ, ‖((n.factorial : ℂ)⁻¹ * iteratedDeriv n h 0)‖ ≤ M_h * (5 / 6 : ℝ) ^ n := by
    intro n
    have hdiff_cl : DiffContOnCl ℂ h (Metric.ball 0 (6 / 5)) :=
      ⟨hh_diff.mono Metric.ball_subset_closedBall,
        hh_diff.continuousOn.mono Metric.closure_ball_subset_closedBall⟩
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
      (by norm_num : (0 : ℝ) < 6 / 5) hdiff_cl hh_sph
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hfn_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    calc (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n h 0‖
        ≤ (n.factorial : ℝ)⁻¹ * ((n.factorial : ℝ) * M_h / (6 / 5 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
      _ = M_h * ((6 / 5 : ℝ)⁻¹) ^ n := by rw [inv_pow]; field_simp [hfn_pos.ne']
      _ = M_h * (5 / 6 : ℝ) ^ n := by norm_num
  -- Relate `iteratedDeriv n h 0 / n! = c_n - lamC`:
  have hh_deriv : ∀ n : ℕ,
      (n.factorial : ℂ)⁻¹ * iteratedDeriv n h 0 =
        (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 - lamC := by
    intro n
    have hev : h =ᶠ[𝓝 (0 : ℂ)] (fun z => f z - lamC * (1 - z)⁻¹) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))] with z hz
      have hz1 : z ≠ 1 := by
        intro h0; subst h0; rw [Metric.mem_ball, dist_zero_right, norm_one] at hz; linarith
      simp [h, f, hz1]
    rw [Filter.EventuallyEq.iteratedDeriv_eq n hev]
    have hf_cd : ContDiffAt ℂ (n : WithTop ℕ∞) f 0 := by
      have hf_diff0 : DifferentiableOn ℂ f (Metric.ball 0 (1 / 2)) := by
        intro z hz
        rw [Metric.mem_ball, dist_zero_right] at hz
        have hre : 1 < (2 - z).re := by
          have := (abs_le.mp ((Complex.abs_re_le_norm z).trans hz.le)).2
          simp; linarith
        have hsub : DifferentiableAt ℂ (fun w : ℂ => (2 : ℂ) - w) z :=
          (differentiableAt_const _).sub differentiableAt_id
        have hdF : DifferentiableAt ℂ F (2 - z) := by
          have hne1 : (2 : ℂ) - z ≠ 1 := by
            intro h0; rw [h0, Complex.one_re] at hre; linarith
          exact (((differentiableAt_rayHeckeLExt hM (RayChar.trivial M) 0 0 (by linarith) hne1).mul
            (differentiableAt_rayHeckeLExt_nontrivial hM χ₁ 0 0 (Or.inl h1.1) (by linarith))).mul
            (differentiableAt_rayHeckeLExt_nontrivial hM χ₂ 0 0 (Or.inl h2.1) (by linarith))).mul
            (differentiableAt_rayHeckeLExt_nontrivial hM (χ₁.mul χ₂) 0 0 (Or.inl h12_nt) (by linarith))
        exact (hdF.comp z hsub).differentiableWithinAt
      exact ((hf_diff0.analyticOnNhd Metric.isOpen_ball) 0 (Metric.mem_ball_self (by norm_num))).contDiffAt.of_le le_top
    have hp_cd : ContDiffAt ℂ (n : WithTop ℕ∞) (fun z : ℂ => lamC * (1 - z)⁻¹) 0 := by
      have hp_diff0 : DifferentiableOn ℂ (fun z : ℂ => lamC * (1 - z)⁻¹) (Metric.ball 0 (1 / 2)) := by
        intro z hz
        rw [Metric.mem_ball, dist_zero_right] at hz
        have hne : (1 : ℂ) - z ≠ 0 := by
          intro h0; have hz1 : z = 1 := (sub_eq_zero.mp h0).symm
          rw [hz1, norm_one] at hz; norm_num at hz
        exact (((differentiableAt_const _).sub differentiableAt_id).inv hne).const_mul lamC |>.differentiableWithinAt
      exact ((hp_diff0.analyticOnNhd Metric.isOpen_ball) 0 (Metric.mem_ball_self (by norm_num))).contDiffAt.of_le le_top
    change (n.factorial : ℂ)⁻¹ * iteratedDeriv n (f - fun z : ℂ => lamC * (1 - z)⁻¹) 0 = _
    rw [iteratedDeriv_sub hf_cd hp_cd, iteratedDeriv_const_mul_field, iteratedDeriv_inv_one_sub_zero n]
    have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hfn]
  -- Evaluate Taylor series of `h` at `x = 2 - β ∈ (1, 11/10) ⊆ ball 0 (6/5)`:
  set x : ℝ := 2 - β
  have hx_gt1 : 1 < x := by dsimp only [x]; linarith
  have hx_lt : x < 11 / 10 := by dsimp only [x]; linarith
  have hx_mem : (x : ℂ) ∈ Metric.ball (0 : ℂ) (6 / 5) := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have htay := Complex.taylorSeries_eq_on_ball (hh_diff.mono Metric.ball_subset_closedBall) hx_mem
  have hx_ne1 : (x : ℂ) ≠ 1 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hFβ_zero : F (2 - (x : ℂ)) = 0 := by
    have h2x : (2 : ℂ) - (x : ℂ) = (β : ℂ) := by
      dsimp only [x]; push_cast; ring
    rw [h2x]
    dsimp only [F]
    rw [hβ_zero, mul_zero, zero_mul, zero_mul]
  have hhx_val : h (x : ℂ) = lamC * (((1 - β : ℝ)⁻¹ : ℝ) : ℂ) := by
    simp only [h, hx_ne1, ↓reduceIte, hFβ_zero, zero_sub]
    have h1x : (1 : ℂ) - (x : ℂ) = -((1 - β : ℝ) : ℂ) := by
      dsimp only [x]; push_cast; ring
    rw [h1x, inv_neg, mul_neg, neg_neg, Complex.ofReal_inv]
  -- Split Taylor sum at `N`:
  let b : ℕ → ℂ := fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n h 0
  have hb_sum_norm : Summable (fun n : ℕ => ‖b n * (x : ℂ) ^ n‖) := by
    have hgeom : Summable (fun n : ℕ => M_h * (11 / 12 : ℝ) ^ n) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M_h
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hgeom
    rw [norm_mul, Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    calc ‖b n‖ * x ^ n ≤ (M_h * (5 / 6 : ℝ) ^ n) * (11 / 10 : ℝ) ^ n :=
          mul_le_mul (hb_bnd n) (pow_le_pow_left₀ (by linarith) hx_lt.le n) (by positivity) (by positivity)
      _ = M_h * ((5 / 6 : ℝ) * (11 / 10 : ℝ)) ^ n := by rw [mul_pow]; ring
      _ = M_h * (11 / 12 : ℝ) ^ n := by norm_num
  have htay' : ∑' n : ℕ, b n * (x : ℂ) ^ n = h (x : ℂ) := by
    rw [← htay]
    refine tsum_congr fun n => ?_
    dsimp only [b]; simp only [smul_eq_mul, sub_zero]; ring
  have hsplit := (hb_sum_norm.of_norm).sum_add_tsum_nat_add N
  rw [htay', hhx_val] at hsplit
  -- Bound tail `‖∑' n, b (n + N) * x^(n + N)‖ <= 1 / 2`:
  have htail_le : ‖∑' n : ℕ, b (n + N) * (x : ℂ) ^ (n + N)‖ ≤ 1 / 2 := by
    have hsum_sh : Summable (fun n : ℕ => ‖b (n + N) * (x : ℂ) ^ (n + N)‖) :=
      (summable_nat_add_iff N).mpr hb_sum_norm
    have hgeomN : Summable (fun n : ℕ => (M_h * (11 / 12 : ℝ) ^ N) * (11 / 12 : ℝ) ^ n) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hpt : ∀ n : ℕ, ‖b (n + N) * (x : ℂ) ^ (n + N)‖ ≤
        (M_h * (11 / 12 : ℝ) ^ N) * (11 / 12 : ℝ) ^ n := by
      intro n
      rw [norm_mul, Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      calc ‖b (n + N)‖ * x ^ (n + N)
          ≤ (M_h * (5 / 6 : ℝ) ^ (n + N)) * (11 / 10 : ℝ) ^ (n + N) :=
            mul_le_mul (hb_bnd (n + N)) (pow_le_pow_left₀ (by linarith) hx_lt.le _) (by positivity) (by positivity)
        _ = M_h * ((5 / 6 : ℝ) * (11 / 10 : ℝ)) ^ (n + N) := by rw [mul_pow]; ring
        _ = M_h * (11 / 12 : ℝ) ^ (n + N) := by norm_num
        _ = (M_h * (11 / 12 : ℝ) ^ N) * (11 / 12 : ℝ) ^ n := by rw [pow_add]; ring
    have hts : ‖∑' n : ℕ, b (n + N) * (x : ℂ) ^ (n + N)‖ ≤ 12 * M_h * (11 / 12 : ℝ) ^ N := by
      calc ‖∑' n : ℕ, b (n + N) * (x : ℂ) ^ (n + N)‖
          ≤ ∑' n : ℕ, ‖b (n + N) * (x : ℂ) ^ (n + N)‖ := norm_tsum_le_tsum_norm hsum_sh
        _ ≤ ∑' n : ℕ, (M_h * (11 / 12 : ℝ) ^ N) * (11 / 12 : ℝ) ^ n :=
            Summable.tsum_le_tsum hpt hsum_sh hgeomN
        _ = (M_h * (11 / 12 : ℝ) ^ N) * (1 - 11 / 12 : ℝ)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        _ = 12 * M_h * (11 / 12 : ℝ) ^ N := by ring
    have hpow_exp : (11 / 12 : ℝ) ^ N ≤ 1 / (24 * M_h + 2) := by
      have h11 : (11 / 12 : ℝ) ≤ Real.exp (-(1 : ℝ) / 12) := by
        have := Real.add_one_le_exp (-(1 : ℝ) / 12)
        linarith
      have hN_ge : 12 * Real.log (24 * M_h + 2) ≤ (N : ℝ) := by
        dsimp only [N]
        have := Nat.le_ceil (12 * Real.log (24 * M_h + 2))
        push_cast; linarith
      calc (11 / 12 : ℝ) ^ N ≤ (Real.exp (-(1 : ℝ) / 12)) ^ N :=
            pow_le_pow_left₀ (by norm_num) h11 N
        _ = Real.exp ((N : ℝ) * (-(1 : ℝ) / 12)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (-Real.log (24 * M_h + 2)) := by
            apply Real.exp_le_exp.mpr; linarith
        _ = 1 / (24 * M_h + 2) := by
            rw [Real.exp_neg, Real.exp_log (by linarith), one_div]
    calc ‖∑' n : ℕ, b (n + N) * (x : ℂ) ^ (n + N)‖
        ≤ 12 * M_h * (11 / 12 : ℝ) ^ N := hts
      _ ≤ 12 * M_h * (1 / (24 * M_h + 2)) := by gcongr
      _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
          linarith
  -- Take real parts of `hsplit` and apply nonnegativity of `c_n`!
  have hre := congrArg Complex.re hsplit
  have hhead_re : (∑ n ∈ Finset.range N, b n * (x : ℂ) ^ n).re =
      (∑ n ∈ Finset.range N, ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0).re * x ^ n) -
      lamC.re * (∑ n ∈ Finset.range N, x ^ n) := by
    rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [b]
    rw [hh_deriv n, sub_mul, Complex.sub_re]
    have hpow_re : ((x : ℂ) ^ n).re = x ^ n ∧ ((x : ℂ) ^ n).im = 0 := by
      rw [← Complex.ofReal_pow]; exact ⟨Complex.ofReal_re _, Complex.ofReal_im _⟩
    have h1 := Complex.mul_re ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0) ((x : ℂ) ^ n)
    have h2 := Complex.mul_re lamC ((x : ℂ) ^ n)
    rw [h1, h2, hpow_re.1, hpow_re.2]; ring
  have hgeom_N : ∑ n ∈ Finset.range N, x ^ n = (x ^ N - 1) / (x - 1) := by
    have h1 := geom_sum_mul x N
    have hne : x - 1 ≠ 0 := by linarith
    field_simp [hne]; linarith
  have hrhs_re : (lamC * (((1 - β : ℝ)⁻¹ : ℝ) : ℂ)).re = lamC.re / (1 - β) := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
  have hnn_f := estermann_iteratedDeriv_nonneg hM h1 h2
  have hc_sum_ge1 : 1 ≤ ∑ n ∈ Finset.range N,
      ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0).re * x ^ n := by
    have h0_mem : 0 ∈ Finset.range N := Finset.mem_range.mpr (by dsimp only [N]; omega)
    have hterm_nn : ∀ n ∈ Finset.range N,
        0 ≤ ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0).re * x ^ n := by
      intro n _
      have hn := hnn_f n
      have hre_inv : ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0).re =
          (n.factorial : ℝ)⁻¹ * (iteratedDeriv n f 0).re := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
      rw [hre_inv]
      exact mul_nonneg (mul_nonneg (by positivity) hn.2.1) (pow_nonneg (by linarith) n)
    have h0_ge1 : 1 ≤ ((Nat.factorial 0 : ℂ)⁻¹ * iteratedDeriv 0 f 0).re * x ^ 0 := by
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, pow_zero, mul_one]
      exact (hnn_f 0).2.2 rfl
    exact h0_ge1.trans (Finset.single_le_sum hterm_nn h0_mem)
  have htail_re_ge : -(1 / 2 : ℝ) ≤ (∑' n : ℕ, b (n + N) * (x : ℂ) ^ (n + N)).re := by
    have := (abs_le.mp ((Complex.abs_re_le_norm _).trans htail_le)).1
    linarith
  rw [Complex.add_re, hhead_re, hrhs_re, hgeom_N] at hre
  have hx1_eq : x - 1 = 1 - β := by dsimp only [x]; ring
  rw [hx1_eq] at hre
  have hlam_ge : (1 - β) / (2 * x ^ N) ≤ lamC.re := by
    have hcomb : lamC.re / (1 - β) + lamC.re * ((x ^ N - 1) / (1 - β)) =
        lamC.re * (x ^ N / (1 - β)) := by
      have hne : 1 - β ≠ 0 := by linarith
      field_simp [hne]; ring
    have h1' : 1 / 2 ≤ lamC.re * (x ^ N / (1 - β)) := by linarith
    have hxN_pos : 0 < x ^ N := pow_pos (by linarith) N
    have h1mβ_pos : 0 < 1 - β := by linarith
    rw [div_le_iff₀ (by positivity)]
    have h2' := mul_le_mul_of_nonneg_right h1' h1mβ_pos.le
    have h3' : lamC.re * (x ^ N / (1 - β)) * (1 - β) = lamC.re * x ^ N := by
      field_simp [h1mβ_pos.ne']
    linarith
  have hnorm_lam : ‖lamC‖ = rayPrincipalResidue M * ‖rayHeckeLExt χ₁ 0 0 1‖ *
      ‖rayHeckeLExt χ₂ 0 0 1‖ * ‖rayHeckeLExt (χ₁.mul χ₂) 0 0 1‖ := by
    dsimp only [lamC]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (rayPrincipalResidue_pos hM).le]
  calc (1 - β) / (2 * (2 - β) ^ N)
      ≤ lamC.re := hlam_ge
    _ ≤ |lamC.re| := le_abs_self _
    _ ≤ ‖lamC‖ := Complex.abs_re_le_norm lamC
    _ = rayPrincipalResidue M * ‖rayHeckeLExt χ₁ 0 0 1‖ *
          ‖rayHeckeLExt χ₂ 0 0 1‖ * ‖rayHeckeLExt (χ₁.mul χ₂) 0 0 1‖ := hnorm_lam

/-! ## Section 4: Siegel's Theorem for `Q(2^(1/3))` Ray-Class L-Functions -/

/-- Auxiliary: `(Real.log (2 * M))^k <= C * M^δ` for any `δ > 0` and `k : ℕ`. -/
private lemma log_pow_le_rpow (δ : ℝ) (hδ : 0 < δ) (k : ℕ) :
    ∃ C > 0, ∀ M : ℕ, 1 ≤ M → (Real.log (2 * (M : ℝ))) ^ k ≤ C * (M : ℝ) ^ δ := by
  by_cases hk : k = 0
  · subst hk
    refine ⟨1, one_pos, fun M hM => ?_⟩
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    simp [Real.one_le_rpow hM1 hδ.le]
  · set α : ℝ := δ / (k : ℝ)
    have hα_pos : 0 < α := div_pos hδ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk))
    refine ⟨((2 : ℝ) ^ α / α) ^ k, by positivity, fun M hM => ?_⟩
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
    have h2M_pos : (0 : ℝ) < 2 * (M : ℝ) := by linarith
    have hlog_nn : 0 ≤ Real.log (2 * (M : ℝ)) := Real.log_nonneg (by linarith)
    have h1 : Real.log (2 * (M : ℝ)) ≤ ((2 : ℝ) ^ α / α) * (M : ℝ) ^ α := by
      have hexp := Real.add_one_le_exp (α * Real.log (2 * (M : ℝ)))
      have hrpow : Real.exp (α * Real.log (2 * (M : ℝ))) = (2 * (M : ℝ)) ^ α := by
        rw [Real.rpow_def_of_pos h2M_pos, mul_comm]
      rw [hrpow, Real.mul_rpow (by norm_num) hM_pos.le] at hexp
      have hle : α * Real.log (2 * (M : ℝ)) ≤ (2 : ℝ) ^ α * (M : ℝ) ^ α := by linarith
      calc Real.log (2 * (M : ℝ))
          = (α * Real.log (2 * (M : ℝ))) / α := by field_simp [hα_pos.ne']
        _ ≤ ((2 : ℝ) ^ α * (M : ℝ) ^ α) / α := div_le_div_of_nonneg_right hle hα_pos.le
        _ = ((2 : ℝ) ^ α / α) * (M : ℝ) ^ α := by ring
    calc (Real.log (2 * (M : ℝ))) ^ k
        ≤ (((2 : ℝ) ^ α / α) * (M : ℝ) ^ α) ^ k := pow_le_pow_left₀ hlog_nn h1 k
      _ = ((2 : ℝ) ^ α / α) ^ k * ((M : ℝ) ^ α) ^ k := by rw [mul_pow]
      _ = ((2 : ℝ) ^ α / α) ^ k * (M : ℝ) ^ δ := by
          rw [← Real.rpow_natCast ((M : ℝ) ^ α) k, ← Real.rpow_mul hM_pos.le]
          congr 2; dsimp only [α]; field_simp [(Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)).ne']

/-- Nonvanishing at `s = 1` for any nontrivial ray-class character, directly from
    the fixed-`M` zero-free region. -/
private lemma rayHeckeLExt_ne_zero_at_one {M : ℕ} (hM : 1 ≤ M) (χ : RayChar M)
    (hnt : χ.isNontrivial) : rayHeckeLExt χ 0 0 1 ≠ 0 := by
  obtain ⟨c, hc_pos, _, hzf⟩ := rayHeckeLExt_zero_free_region hM
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hle : 1 - c / Real.log ((|(0 : ℤ)| : ℝ) + (|(0 : ℤ)| : ℝ) + |(1 : ℂ).im| + 4) ≤ (1 : ℂ).re := by
    simp only [abs_zero, Int.cast_zero, Complex.one_im, Complex.one_re, zero_add]
    have : 0 ≤ c / Real.log 4 := div_nonneg hc_pos.le hlog4.le
    linarith
  exact hzf χ 0 0 1 (Or.inl hnt) hle (by simp)

set_option maxHeartbeats 800000 in
/-- **Siegel's Theorem for Ray-Class Hecke L-Functions of `Q(2^(1/3))`**:
    For every `ε > 0`, there exists `C_ε > 0` such that for every modulus `M >= 1`,
    every real quadratic character `χ : RayChar M`, and every real `σ ∈ [1 - C_ε * M^(-ε), 1]`,
    `rayHeckeLExt χ 0 0 σ ≠ 0`. -/
theorem rayHeckeLExt_siegel_real_zero_free (ε : ℝ) (hε : 0 < ε) :
    ∃ C_ε > 0, ∀ {M : ℕ}, 1 ≤ M → ∀ (χ : RayChar M) (σ : ℝ),
      χ.isRealQuad →
      1 - C_ε * (M : ℝ) ^ (-ε) ≤ σ → σ ≤ 1 →
      rayHeckeLExt χ 0 0 (σ : ℂ) ≠ 0 := by
  set δ0 : ℝ := min (1 / 20) (ε / 1000)
  have hδ0_pos : 0 < δ0 := lt_min (by norm_num) (by positivity)
  by_cases hex : ∃ (M₁ : ℕ) (_hM₁ : 1 ≤ M₁) (χ₁ : RayChar M₁) (β : ℝ),
      χ₁.isRealQuad ∧ 1 - δ0 < β ∧ β < 1 ∧ rayHeckeLExt χ₁ 0 0 (β : ℂ) = 0
  · rcases hex with ⟨M₁, hM₁, χ₁, β, h1_rq, hβ_lo, hβ_hi, hβ_zero⟩
    have hβ_gt910 : (9 : ℝ) / 10 < β := by
      have : δ0 ≤ 1 / 20 := min_le_left _ _
      linarith
    obtain ⟨C_h, hCh_pos, hest⟩ := estermann_residue_lower_bound
    obtain ⟨C_L, hCL_pos, hCL⟩ := norm_rayHeckeLExt_near_one_le_log
    obtain ⟨C_dL, hCdL_pos, hCdL⟩ := norm_deriv_rayHeckeLExt_near_one_le_log_sq
    obtain ⟨c_M1, hcM1_pos, hcM1_le32, hzf_M1⟩ := rayHeckeLExt_zero_free_region hM₁
    obtain ⟨C_log4, hClog4_pos, hlog4⟩ := log_pow_le_rpow (ε / 4) (by positivity) 4
    obtain ⟨C_log1, hClog1_pos, hlog1⟩ := log_pow_le_rpow ε hε 1
    set E_M1 : ℝ := (2 : ℝ) ^ (∑ n ∈ Finset.Icc 2 (M₁ ^ 3), (primeIdealNormFinset n).card)
    have hEM1_pos : 0 < E_M1 := by positivity
    -- Choose `C_ε` small enough for all subcases:
    have h1mβ_pos : 0 < 1 - β := by linarith
    have h1mβ_le : 1 - β ≤ ε / 1000 := by
      have : δ0 ≤ ε / 1000 := min_le_right _ _
      linarith
    have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (show 0 < M₁ by omega)
    set C_est_const : ℝ :=
      Real.exp ((1 - β) * (12 * Real.log (24 * C_h + 2) + 2)) * ((M₁ : ℝ) ^ (288 * (1 - β)))
    have hCest_pos : 0 < C_est_const := by positivity
    set K_den : ℝ :=
      2 * C_est_const * gamma0 * C_L ^ 2 * E_M1 * C_dL *
        ((2 * (M₁ : ℝ)) + 2) ^ 2 * C_log4 + 1
    have hKden_pos : 0 < K_den := by have := gamma0_pos; unfold K_den; positivity
    set C_ε : ℝ := min (min (c_M1 / Real.log 4) (1 / (60 * C_log1))) ((1 - β) / (2 * K_den))
    have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hCε_pos : 0 < C_ε :=
      lt_min (lt_min (div_pos hcM1_pos hlog4_pos) (by positivity)) (by positivity)
    refine ⟨C_ε, hCε_pos, fun {M₂} hM₂ χ₂ σ h2_rq hσ_lo hσ_hi hσ_zero => ?_⟩
    have hM2_pos : (0 : ℝ) < (M₂ : ℝ) := by exact_mod_cast (show 0 < M₂ by omega)
    have hM2_ge1 : (1 : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast hM₂
    have hM12 : 1 ≤ M₁ * M₂ := Nat.mul_pos (by omega) (by omega)
    let χ₁' : RayChar (M₁ * M₂) := χ₁.liftMul (M₂ := M₂)
    let χ₂' : RayChar (M₁ * M₂) := χ₂.liftMulLeft (M₁ := M₁)
    have h1'_rq : χ₁'.isRealQuad :=
      ⟨liftMul_isNontrivial hM₁ hM₂ h1_rq.1, liftMul_isRealQuad_of_isRealQuad hM₁ hM₂ h1_rq⟩
    have h2'_rq : χ₂'.isRealQuad :=
      ⟨liftMulLeft_isNontrivial hM₁ hM₂ h2_rq.1, liftMulLeft_isRealQuad_of_isRealQuad hM₁ hM₂ h2_rq⟩
    by_cases h12_nt : (χ₁'.mul χ₂').isNontrivial
    · -- Subcase B: Estermann's bound applies!
      have hσ_lt1 : σ < 1 := by
        rcases eq_or_lt_of_le hσ_hi with rfl | hlt
        · exfalso
          exact rayHeckeLExt_ne_zero_at_one hM₂ χ₂ h2_rq.1 (by simpa using hσ_zero)
        · exact hlt
      -- First check `1 - 1 / (60 * log (2 * M₂)) <= σ` so MVT + `norm_deriv_rayHeckeLExt_near_one_le_log_sq` apply:
      have hσ_near1 : 1 - 1 / (60 * Real.log (2 * (M₂ : ℝ))) ≤ σ := by
        have hC1 : C_ε ≤ 1 / (60 * C_log1) := (min_le_left _ _).trans (min_le_right _ _)
        have hlog_le := hlog1 M₂ hM₂
        have hlog_pos : 0 < Real.log (2 * (M₂ : ℝ)) := Real.log_pos (by linarith)
        have hpow_le : C_ε * (M₂ : ℝ) ^ (-ε) ≤ 1 / (60 * Real.log (2 * (M₂ : ℝ))) := by
          have h1' : (M₂ : ℝ) ^ (-ε) ≤ C_log1 / Real.log (2 * (M₂ : ℝ)) := by
            rw [le_div_iff₀ hlog_pos, Real.rpow_neg hM2_pos.le]
            simp only [pow_one] at hlog_le
            have hmul := mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr (Real.rpow_nonneg hM2_pos.le ε))
            rw [mul_left_comm, inv_mul_cancel₀ (Real.rpow_pos_of_pos hM2_pos ε).ne', mul_one] at hmul
            linarith
          calc C_ε * (M₂ : ℝ) ^ (-ε)
              ≤ (1 / (60 * C_log1)) * (C_log1 / Real.log (2 * (M₂ : ℝ))) :=
                mul_le_mul hC1 h1' (Real.rpow_nonneg hM2_pos.le _) (by positivity)
            _ = 1 / (60 * Real.log (2 * (M₂ : ℝ))) := by field_simp [hClog1_pos.ne', hlog_pos.ne']
        linarith
      -- `β` is a zero of `χ₁'`:
      have hβ_zero' : rayHeckeLExt χ₁' 0 0 (β : ℂ) = 0 := by
        rw [rayHeckeLExt_liftMul_eq_prod_mul hM₁ hM₂ χ₁ (by simp; linarith)
          (by intro h0; have := congrArg Complex.re h0; simp at this; linarith),
          hβ_zero, mul_zero]
      -- Apply `hest`:
      have hest_res := hest hM12 χ₁' χ₂' β h1'_rq h2'_rq h12_nt hβ_gt910 hβ_hi hβ_zero'
      set M_h : ℝ := C_h * ((M₁ * M₂ : ℕ) : ℝ) ^ 24
      set N : ℕ := Nat.ceil (12 * Real.log (24 * M_h + 2)) + 1
      -- Upper bound `(2 - β)^N`:
      have h2mβ_N : (2 - β) ^ N ≤ C_est_const * (M₂ : ℝ) ^ (ε / 2) := by
        have hN_le : (N : ℝ) ≤ 12 * Real.log (24 * M_h + 2) + 2 := by
          dsimp only [N]
          have hlog_nn : 0 ≤ 12 * Real.log (24 * M_h + 2) := by
            have : 0 ≤ M_h := by positivity
            exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
          have := (Nat.ceil_lt_add_one hlog_nn).le
          push_cast; linarith
        have h24Mh_le : 24 * M_h + 2 ≤ (24 * C_h + 2) * ((M₁ * M₂ : ℕ) : ℝ) ^ 24 := by
          have h12ge1 : (1 : ℝ) ≤ ((M₁ * M₂ : ℕ) : ℝ) ^ 24 :=
            one_le_pow₀ (by exact_mod_cast hM12)
          dsimp only [M_h]; nlinarith
        have hlog_Mh : Real.log (24 * M_h + 2) ≤
            Real.log (24 * C_h + 2) + 24 * Real.log (M₁ : ℝ) + 24 * Real.log (M₂ : ℝ) := by
          have h1' : Real.log (24 * M_h + 2) ≤
              Real.log ((24 * C_h + 2) * ((M₁ * M₂ : ℕ) : ℝ) ^ 24) :=
            Real.log_le_log (by positivity) h24Mh_le
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
            Nat.cast_mul, Real.log_mul hM1_pos.ne' hM2_pos.ne'] at h1'
          push_cast at h1'; linarith
        have h2mβ_exp : (2 - β) ^ N ≤ Real.exp ((N : ℝ) * (1 - β)) := by
          have h1' : 2 - β ≤ Real.exp (1 - β) := by
            have := Real.add_one_le_exp (1 - β); linarith
          calc (2 - β) ^ N ≤ (Real.exp (1 - β)) ^ N := pow_le_pow_left₀ (by linarith) h1' N
            _ = Real.exp ((N : ℝ) * (1 - β)) := by rw [← Real.exp_nat_mul]
        have hexp_le : (N : ℝ) * (1 - β) ≤
            (1 - β) * (12 * Real.log (24 * C_h + 2) + 2) +
            288 * (1 - β) * Real.log (M₁ : ℝ) + (ε / 2) * Real.log (M₂ : ℝ) := by
          have hlogM2_nn : 0 ≤ Real.log (M₂ : ℝ) := Real.log_nonneg hM2_ge1
          have h288 : 288 * (1 - β) ≤ ε / 2 := by linarith
          have h1' : (N : ℝ) * (1 - β) ≤
              (12 * Real.log (24 * C_h + 2) + 2 + 288 * Real.log (M₁ : ℝ) +
                288 * Real.log (M₂ : ℝ)) * (1 - β) := by
            nlinarith
          nlinarith
        calc (2 - β) ^ N ≤ Real.exp ((N : ℝ) * (1 - β)) := h2mβ_exp
          _ ≤ Real.exp ((1 - β) * (12 * Real.log (24 * C_h + 2) + 2) +
                288 * (1 - β) * Real.log (M₁ : ℝ) + (ε / 2) * Real.log (M₂ : ℝ)) :=
              Real.exp_le_exp.mpr hexp_le
          _ = Real.exp ((1 - β) * (12 * Real.log (24 * C_h + 2) + 2)) *
                Real.exp (288 * (1 - β) * Real.log (M₁ : ℝ)) *
                Real.exp ((ε / 2) * Real.log (M₂ : ℝ)) := by rw [Real.exp_add, Real.exp_add]
          _ = C_est_const * (M₂ : ℝ) ^ (ε / 2) := by
              rw [mul_comm (288 * (1 - β)), ← Real.rpow_def_of_pos hM1_pos,
                mul_comm (ε / 2), ← Real.rpow_def_of_pos hM2_pos]
      -- Upper bound RHS of `hest_res` using `C_L`, `E_M1`, and MVT (`C_dL`):
      have hM12_log : Real.log (2 * ((M₁ * M₂ : ℕ) : ℝ)) ≤
          ((2 * (M₁ : ℝ)) + 2) * Real.log (2 * (M₂ : ℝ)) := by
        have h2M2_ge2 : (2 : ℝ) ≤ 2 * (M₂ : ℝ) := by linarith
        have hlog2M2_ge : (1 : ℝ) / 2 ≤ Real.log (2 * (M₂ : ℝ)) :=
          (by linarith [Real.log_two_gt_d9] : (1 : ℝ) / 2 ≤ Real.log 2).trans
            (Real.log_le_log (by norm_num) h2M2_ge2)
        have hlogM1_le : Real.log (M₁ : ℝ) ≤ (M₁ : ℝ) :=
          (Real.log_le_sub_one_of_pos hM1_pos).trans (by linarith)
        have hsplit_log : Real.log (2 * ((M₁ * M₂ : ℕ) : ℝ)) =
            Real.log (M₁ : ℝ) + Real.log (2 * (M₂ : ℝ)) := by
          rw [Nat.cast_mul, show 2 * ((M₁ : ℝ) * (M₂ : ℝ)) = (M₁ : ℝ) * (2 * (M₂ : ℝ)) by ring,
            Real.log_mul hM1_pos.ne' (by linarith)]
        rw [hsplit_log]
        nlinarith
      have hlog12_pos : 0 < Real.log (2 * ((M₁ * M₂ : ℕ) : ℝ)) := by
        have h12_ge1 : (1 : ℝ) ≤ ((M₁ * M₂ : ℕ) : ℝ) := by exact_mod_cast hM12
        exact Real.log_pos (by linarith)
      have h12_re_le : 1 - 1 / (30 * Real.log (2 * ((M₁ * M₂ : ℕ) : ℝ))) ≤ (1 : ℂ).re := by
        have hpos : 0 ≤ 1 / (30 * Real.log (2 * ((M₁ * M₂ : ℕ) : ℝ))) :=
          div_nonneg zero_le_one (mul_nonneg (by norm_num) hlog12_pos.le)
        simp only [Complex.one_re]; linarith
      have hL1'_le : ‖rayHeckeLExt χ₁' 0 0 1‖ ≤ C_L * Real.log (2 * ((M₁ * M₂ : ℕ) : ℝ)) :=
        hCL hM12 χ₁' 1 h1'_rq.1 h12_re_le (by simp)
      have hL12'_le : ‖rayHeckeLExt (χ₁'.mul χ₂') 0 0 1‖ ≤ C_L * Real.log (2 * ((M₁ * M₂ : ℕ) : ℝ)) :=
        hCL hM12 (χ₁'.mul χ₂') 1 h12_nt h12_re_le (by simp)
      -- MVT on `[σ, 1]` for `t ↦ (rayHeckeLExt χ₂ 0 0 (t : ℂ)).re`:
      have hL2_mvt : ‖rayHeckeLExt χ₂ 0 0 1‖ ≤ (1 - σ) * (C_dL * (Real.log (2 * (M₂ : ℝ))) ^ 2) := by
        have hnorm_eq : ‖rayHeckeLExt χ₂ 0 0 1‖ = |(rayHeckeLExt χ₂ 0 0 1).re| := by
          have him := rayHeckeLExt_im_eq_zero_of_isRealQuad hM₂ h2_rq 1
          simp only [Complex.ofReal_one] at him
          have hreal : rayHeckeLExt χ₂ 0 0 1 = (((rayHeckeLExt χ₂ 0 0 1).re : ℝ) : ℂ) :=
            Complex.ext rfl (by simp [him])
          conv_lhs => rw [hreal, Complex.norm_real, Real.norm_eq_abs]
        rw [hnorm_eq]
        let φ : ℝ → ℝ := fun t => (rayHeckeLExt χ₂ 0 0 (t : ℂ)).re
        have hφ_σ : φ σ = 0 := by dsimp only [φ]; rw [hσ_zero]; simp
        have hφ_deriv : ∀ t ∈ Set.Icc σ 1,
            HasDerivAt φ (deriv (rayHeckeLExt χ₂ 0 0) (t : ℂ)).re t := by
          intro t ht
          have ht_gt : (2 : ℝ) / 3 < ((t : ℂ)).re := by
            simp only [Complex.ofReal_re]
            have hlog2 : (1 : ℝ) / 2 ≤ Real.log (2 * (M₂ : ℝ)) :=
              (by linarith [Real.log_two_gt_d9] : (1 : ℝ) / 2 ≤ Real.log 2).trans
                (Real.log_le_log (by norm_num) (by linarith))
            have : 1 / (60 * Real.log (2 * (M₂ : ℝ))) ≤ 1 / 30 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
            linarith [ht.1]
          have hd := (differentiableAt_rayHeckeLExt_nontrivial hM₂ χ₂ 0 0 (Or.inl h2_rq.1) ht_gt).hasDerivAt
          have hfd := (Complex.reCLM.hasFDerivAt (x := rayHeckeLExt χ₂ 0 0 (t : ℂ))).comp t hd.comp_ofReal
          have hclm : Complex.reCLM.comp (ContinuousLinearMap.toSpanSingleton ℝ (deriv (rayHeckeLExt χ₂ 0 0) (t : ℂ))) =
              ContinuousLinearMap.toSpanSingleton ℝ (deriv (rayHeckeLExt χ₂ 0 0) (t : ℂ)).re := by
            ext; simp
          rw [hclm] at hfd
          exact hfd
        obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope φ
          (fun t => (deriv (rayHeckeLExt χ₂ 0 0) (t : ℂ)).re) hσ_lt1
          (fun t ht => (hφ_deriv t ht).continuousAt.continuousWithinAt)
          (fun t ht => hφ_deriv t (Set.Ioo_subset_Icc_self ht))
        have hsub : φ 1 - φ σ = (1 - σ) * (deriv (rayHeckeLExt χ₂ 0 0) (ξ : ℂ)).re := by
          rw [hξ_eq]; field_simp [(sub_pos.mpr hσ_lt1).ne']
        rw [hφ_σ, sub_zero] at hsub
        have hφ1 : φ 1 = (rayHeckeLExt χ₂ 0 0 1).re := by simp [φ]
        rw [← hφ1, hsub, abs_mul, abs_of_pos (by linarith)]
        have hξ_d := hCdL hM₂ χ₂ ξ h2_rq.1 (hσ_near1.trans hξ_mem.1.le) hξ_mem.2.le
        exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hξ_d) (by linarith)
      have hL2'_le : ‖rayHeckeLExt χ₂' 0 0 1‖ ≤
          E_M1 * ((1 - σ) * (C_dL * (Real.log (2 * (M₂ : ℝ))) ^ 2)) := by
        rw [rayHeckeLExt_liftMulLeft_eq_prod_mul_at_one hM₁ hM₂ h2_rq.1, norm_mul]
        exact mul_le_mul (norm_liftEulerFactor_le M₁ χ₂ (by norm_num)) hL2_mvt
          (norm_nonneg _) hEM1_pos.le
      -- Combine lower bound and upper bound to contradict `1 - σ <= C_ε * M₂^(-ε)`!
      have hrhs_le : rayPrincipalResidue (M₁ * M₂) * ‖rayHeckeLExt χ₁' 0 0 1‖ *
          ‖rayHeckeLExt χ₂' 0 0 1‖ * ‖rayHeckeLExt (χ₁'.mul χ₂') 0 0 1‖ ≤
          (gamma0 * C_L ^ 2 * E_M1 * C_dL * ((2 * (M₁ : ℝ)) + 2) ^ 2 * C_log4) *
            (1 - σ) * (M₂ : ℝ) ^ (ε / 4) := by
        have hres_le := rayPrincipalResidue_le_gamma0 hM12
        have hgam_nn : 0 ≤ gamma0 := gamma0_pos.le
        have h1mσ_nn : 0 ≤ 1 - σ := by linarith
        have hlog_nn : 0 ≤ Real.log (2 * (M₂ : ℝ)) := Real.log_nonneg (by linarith)
        have h4 := hlog4 M₂ hM₂
        calc rayPrincipalResidue (M₁ * M₂) * ‖rayHeckeLExt χ₁' 0 0 1‖ *
              ‖rayHeckeLExt χ₂' 0 0 1‖ * ‖rayHeckeLExt (χ₁'.mul χ₂') 0 0 1‖
            ≤ gamma0 * (C_L * Real.log (2 * ((M₁ * M₂ : ℕ) : ℝ))) *
                (E_M1 * ((1 - σ) * (C_dL * (Real.log (2 * (M₂ : ℝ))) ^ 2))) *
                (C_L * Real.log (2 * ((M₁ * M₂ : ℕ) : ℝ))) := by gcongr
          _ ≤ gamma0 * (C_L * (((2 * (M₁ : ℝ)) + 2) * Real.log (2 * (M₂ : ℝ)))) *
                (E_M1 * ((1 - σ) * (C_dL * (Real.log (2 * (M₂ : ℝ))) ^ 2))) *
                (C_L * (((2 * (M₁ : ℝ)) + 2) * Real.log (2 * (M₂ : ℝ)))) := by
                have : 0 ≤ 1 - σ := by linarith
                gcongr
          _ = (gamma0 * C_L ^ 2 * E_M1 * C_dL * ((2 * (M₁ : ℝ)) + 2) ^ 2) *
                (1 - σ) * (Real.log (2 * (M₂ : ℝ))) ^ 4 := by ring
          _ ≤ (gamma0 * C_L ^ 2 * E_M1 * C_dL * ((2 * (M₁ : ℝ)) + 2) ^ 2) *
                (1 - σ) * (C_log4 * (M₂ : ℝ) ^ (ε / 4)) :=
                mul_le_mul_of_nonneg_left h4 (by positivity)
          _ = (gamma0 * C_L ^ 2 * E_M1 * C_dL * ((2 * (M₁ : ℝ)) + 2) ^ 2 * C_log4) *
                (1 - σ) * (M₂ : ℝ) ^ (ε / 4) := by ring
      have hlhs_ge : (1 - β) / (2 * C_est_const * (M₂ : ℝ) ^ (ε / 2)) ≤
          (1 - β) / (2 * (2 - β) ^ N) := by
        have h2mβ_pos : 0 < 2 - β := by linarith
        exact div_le_div_of_nonneg_left h1mβ_pos.le (by positivity) (by linarith)
      have hchain : (1 - β) / (2 * C_est_const * (M₂ : ℝ) ^ (ε / 2)) ≤
          (gamma0 * C_L ^ 2 * E_M1 * C_dL * ((2 * (M₁ : ℝ)) + 2) ^ 2 * C_log4) *
            (1 - σ) * (M₂ : ℝ) ^ (ε / 4) :=
        hlhs_ge.trans (hest_res.trans hrhs_le)
      have h1mσ_le : 1 - σ ≤ ((1 - β) / (2 * K_den)) * (M₂ : ℝ) ^ (-ε) := by
        have hC2 : C_ε ≤ (1 - β) / (2 * K_den) := min_le_right _ _
        have : C_ε * (M₂ : ℝ) ^ (-ε) ≤ ((1 - β) / (2 * K_den)) * (M₂ : ℝ) ^ (-ε) :=
          mul_le_mul_of_nonneg_right hC2 (Real.rpow_nonneg hM2_pos.le _)
        linarith
      -- Multiply `hchain` by `2 * C_est_const * M₂^(ε/2)` to get `1 - β <= (1 - β) / 2`, contradiction!
      have hmul_pos : 0 < 2 * C_est_const * (M₂ : ℝ) ^ (ε / 2) := by positivity
      have h1' := mul_le_mul_of_nonneg_left hchain hmul_pos.le
      rw [mul_div_cancel₀ _ hmul_pos.ne'] at h1'
      have hrpow_le1 : (M₂ : ℝ) ^ (ε / 2) * (M₂ : ℝ) ^ (-ε) * (M₂ : ℝ) ^ (ε / 4) ≤ 1 := by
        rw [← Real.rpow_add hM2_pos, ← Real.rpow_add hM2_pos]
        calc (M₂ : ℝ) ^ (ε / 2 + -ε + ε / 4) ≤ (M₂ : ℝ) ^ (0 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hM2_ge1 (by linarith)
          _ = 1 := Real.rpow_zero _
      have hK_le : 2 * C_est_const * (gamma0 * C_L ^ 2 * E_M1 * C_dL *
          ((2 * (M₁ : ℝ)) + 2) ^ 2 * C_log4) < K_den := by
        dsimp only [K_den]; linarith
      have hupper : (2 * C_est_const * (M₂ : ℝ) ^ (ε / 2)) *
          ((gamma0 * C_L ^ 2 * E_M1 * C_dL * ((2 * (M₁ : ℝ)) + 2) ^ 2 * C_log4) *
            (1 - σ) * (M₂ : ℝ) ^ (ε / 4)) ≤ (1 - β) / 2 := by
        have h1mσ_nn : 0 ≤ 1 - σ := by linarith
        calc (2 * C_est_const * (M₂ : ℝ) ^ (ε / 2)) *
              ((gamma0 * C_L ^ 2 * E_M1 * C_dL * ((2 * (M₁ : ℝ)) + 2) ^ 2 * C_log4) *
                (1 - σ) * (M₂ : ℝ) ^ (ε / 4))
            = (2 * C_est_const * (gamma0 * C_L ^ 2 * E_M1 * C_dL *
                ((2 * (M₁ : ℝ)) + 2) ^ 2 * C_log4)) *
                (1 - σ) * ((M₂ : ℝ) ^ (ε / 2) * (M₂ : ℝ) ^ (ε / 4)) := by ring
          _ ≤ K_den * (((1 - β) / (2 * K_den)) * (M₂ : ℝ) ^ (-ε)) *
                ((M₂ : ℝ) ^ (ε / 2) * (M₂ : ℝ) ^ (ε / 4)) := by
                have := gamma0_pos; gcongr
          _ = ((1 - β) / 2) * ((M₂ : ℝ) ^ (ε / 2) * (M₂ : ℝ) ^ (-ε) * (M₂ : ℝ) ^ (ε / 4)) := by
                field_simp [hKden_pos.ne']
          _ ≤ ((1 - β) / 2) * 1 := by gcongr
          _ = (1 - β) / 2 := mul_one _
      linarith
    · -- Subcase A: `χ₁' * χ₂'` is trivial, so `χ₂' = χ₁'`, reducing to fixed `M₁`!
      have heq_val : ∀ x : CubicInt, χ₂'.val x = χ₁'.val x := by
        intro x
        by_cases hcop : Nat.Coprime x.norm.natAbs (M₁ * M₂)
        · have hmem : cubicMod (M₁ * M₂) x ∈ cubicUnitResidues (M₁ * M₂) := by
            refine Finset.mem_filter.mpr ⟨cubicMod_mem_cubicResidueFinset hM12 x, ?_⟩
            rwa [← coprime_norm_of_cubicCongr (cubicCongr_cubicMod x)]
          have hprod1 : (χ₁'.mul χ₂').val (cubicMod (M₁ * M₂) x) = 1 := by
            by_contra hne; exact h12_nt ⟨cubicMod (M₁ * M₂) x, hmem, hne⟩
          have hper := (χ₁'.mul χ₂').periodic x (cubicMod (M₁ * M₂) x) (cubicCongr_cubicMod x)
          have hmul1 : χ₁'.val x * χ₂'.val x = 1 := by
            simpa [RayChar.mul] using hper.trans hprod1
          rcases χ₁'.val_eq_one_or_neg_one_of_isRealQuad hM12 h1'_rq x hcop with h | h
          · rw [h, one_mul] at hmul1; rw [h, hmul1]
          · rw [h] at hmul1; rw [h]; linear_combination -hmul1
        · rw [χ₂'.eq_zero_of_not_coprime x hcop, χ₁'.eq_zero_of_not_coprime x hcop]
      have heq_ext : rayHeckeLExt χ₂' 0 0 (σ : ℂ) = rayHeckeLExt χ₁' 0 0 (σ : ℂ) := by
        have hth : thetaOf χ₂' = thetaOf χ₁' := by unfold thetaOf; rw [heq_val]
        have hδ : deltaOf χ₂' = deltaOf χ₁' := by unfold deltaOf; rw [heq_val]
        have hgr : ∀ z : CubicInt, rayGrossenchar χ₂' 0 0 z = rayGrossenchar χ₁' 0 0 z := by
          intro z; unfold rayGrossenchar grossencharReal; rw [heq_val, hth, hδ]
        unfold rayHeckeLExt rayHeckeLRemainder
        simp only [Or.inl h2'_rq.1, Or.inl h1'_rq.1, ↓reduceIte, zero_add, zero_mul, sub_zero, hgr]
      have hσ_ne1 : (σ : ℂ) ≠ 1 := by
        intro h0
        have hσ1 : σ = 1 := by exact_mod_cast h0
        subst hσ1
        exact rayHeckeLExt_ne_zero_at_one hM₂ χ₂ h2_rq.1 (by simpa using hσ_zero)
      have hσ_ge_zf : 1 - c_M1 / Real.log 4 ≤ σ := by
        have hC1 : C_ε ≤ c_M1 / Real.log 4 := (min_le_left _ _).trans (min_le_left _ _)
        have hpow_le1 : (M₂ : ℝ) ^ (-ε) ≤ 1 := by
          calc (M₂ : ℝ) ^ (-ε) ≤ (M₂ : ℝ) ^ (0 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hM2_ge1 (by linarith)
            _ = 1 := Real.rpow_zero _
        have hmul : C_ε * (M₂ : ℝ) ^ (-ε) ≤ c_M1 / Real.log 4 := by
          calc C_ε * (M₂ : ℝ) ^ (-ε) ≤ C_ε * 1 := mul_le_mul_of_nonneg_left hpow_le1 hCε_pos.le
            _ = C_ε := mul_one _
            _ ≤ c_M1 / Real.log 4 := hC1
        linarith
      have hσ_gt23 : (2 : ℝ) / 3 < ((σ : ℂ)).re := by
        simp only [Complex.ofReal_re]
        have hcM1_le : c_M1 / Real.log 4 ≤ 1 / 32 := by
          have hlog4_ge1 : (1 : ℝ) ≤ Real.log 4 := by
            have : Real.exp 1 ≤ (4 : ℝ) := by linarith [Real.exp_one_lt_d9]
            calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
              _ ≤ Real.log 4 := Real.log_le_log (Real.exp_pos 1) this
          exact (div_le_self hcM1_pos.le hlog4_ge1).trans hcM1_le32
        linarith
      have hzero_1 : rayHeckeLExt χ₁ 0 0 (σ : ℂ) = 0 := by
        have hzero_2' : rayHeckeLExt χ₂' 0 0 (σ : ℂ) = 0 := by
          rw [rayHeckeLExt_liftMulLeft_eq_prod_mul hM₁ hM₂ χ₂ hσ_gt23 hσ_ne1, hσ_zero, mul_zero]
        rw [heq_ext, rayHeckeLExt_liftMul_eq_prod_mul hM₁ hM₂ χ₁ hσ_gt23 hσ_ne1,
          mul_eq_zero] at hzero_2'
        exact hzero_2'.resolve_left (liftEulerFactor_ne_zero M₂ χ₁ hσ_gt23)
      have hne_1 := hzf_M1 χ₁ 0 0 (σ : ℂ) (Or.inl h1_rq.1) (by simpa using hσ_ge_zf) (by simp; linarith)
      exact hne_1 hzero_1
  · -- No exceptional zero in `(1 - δ0, 1)` exists at all!
    push Not at hex
    refine ⟨δ0 / 2, by positivity, fun {M} hM χ σ hrq hσ_lo hσ_hi hσ_zero => ?_⟩
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hpow_le1 : (M : ℝ) ^ (-ε) ≤ 1 := by
      calc (M : ℝ) ^ (-ε) ≤ (M : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
        _ = 1 := Real.rpow_zero _
    rcases eq_or_lt_of_le hσ_hi with rfl | hσ_lt1
    · exact rayHeckeLExt_ne_zero_at_one hM χ hrq.1 (by simpa using hσ_zero)
    · have hσ_gt : 1 - δ0 < σ := by
        have hmul : (δ0 / 2) * (M : ℝ) ^ (-ε) ≤ δ0 / 2 := by
          calc (δ0 / 2) * (M : ℝ) ^ (-ε) ≤ (δ0 / 2) * 1 :=
                mul_le_mul_of_nonneg_left hpow_le1 (by positivity)
            _ = δ0 / 2 := mul_one _
        linarith
      exact hex M hM χ σ hrq hσ_gt hσ_lt1 hσ_zero

end

end HeathBrown2001
