import Mathlib
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part018
import Conjectures.SieveParity.KloostermanGeneralWeilBound

/-!
Layer 2B (`DispSmooth`): Smooth dyadic bumps, derivative scaling, rapid Schwartz Fourier decay,
1-variable shifted lattice Poisson summation on `ℕ` (including the exact Kloosterman Poisson
identity for `p ≡ u₀ * x [MOD q]`), and Fourier/Mellin variable separation.
-/

namespace MaynardPascadi.Smooth

open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap FourierTransform Real

noncomputable section

open Goldbach.Dyadic2k.HighModulus

/-! ### 1. Basic additive character `crossCuspExp` identities -/

theorem crossCuspExp_zero : crossCuspExp 0 = 1 := by
  unfold crossCuspExp; simp

theorem crossCuspExp_add_eq (a b : ℝ) :
    crossCuspExp (a + b) = crossCuspExp a * crossCuspExp b := by
  unfold crossCuspExp
  rw [← Complex.exp_add, Complex.ofReal_add]
  congr 1; ring

theorem crossCuspExp_sub_eq (a b : ℝ) :
    crossCuspExp (a - b) = crossCuspExp a * crossCuspExp (-b) := by
  rw [sub_eq_add_neg, crossCuspExp_add_eq]

theorem crossCuspExp_neg_eq (a : ℝ) :
    crossCuspExp (-a) = starRingEnd ℂ (crossCuspExp a) := by
  unfold crossCuspExp
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.ofReal_neg]
  ring

theorem crossCuspExp_int_eq_one (k : ℤ) : crossCuspExp (k : ℝ) = 1 := by
  unfold crossCuspExp
  have h : (2 : ℂ) * ↑Real.pi * Complex.I * ↑(k : ℝ) = ↑k * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

theorem crossCuspExp_add_int (t : ℝ) (k : ℤ) : crossCuspExp (t + k) = crossCuspExp t := by
  rw [crossCuspExp_add_eq, crossCuspExp_int_eq_one, mul_one]

theorem crossCuspExp_norm (t : ℝ) : ‖crossCuspExp t‖ = 1 :=
  r5_exp_norm t

theorem norm_crossCuspExp_sub_one_le (t : ℝ) :
    ‖crossCuspExp t - 1‖ ≤ 2 * Real.pi * |t| := by
  unfold crossCuspExp
  set u : ℝ := 2 * Real.pi * t
  have h1 : Complex.exp (2 * ↑Real.pi * Complex.I * (t : ℂ)) =
      Complex.exp ((u : ℂ) * Complex.I) := by
    congr 1; dsimp only [u]; push_cast; ring
  rw [h1]
  have hnorm_sq : ‖Complex.exp ((u : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |u| ^ 2 := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hre : (↑(Real.cos u) + ↑(Real.sin u) * Complex.I - 1).re = Real.cos u - 1 := by
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_re, mul_zero]
      ring
    have him : (↑(Real.cos u) + ↑(Real.sin u) * Complex.I - 1).im = Real.sin u := by
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_im, mul_one, zero_mul]
      ring
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have htrig : (Real.cos u - 1) * (Real.cos u - 1) + Real.sin u * Real.sin u =
        4 * Real.sin (u / 2) ^ 2 := by
      have hsc : Real.sin u ^ 2 + Real.cos u ^ 2 = 1 := Real.sin_sq_add_cos_sq u
      have hhalf : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
        have h := Real.cos_two_mul' (u / 2)
        have h2 : 2 * (u / 2) = u := by ring
        rw [h2] at h
        have hsc2 := Real.sin_sq_add_cos_sq (u / 2)
        nlinarith only [h, hsc2]
      nlinarith only [hsc, hhalf]
    rw [htrig]
    have hsin : |Real.sin (u / 2)| ≤ |u / 2| := Real.abs_sin_le_abs
    have hsq : Real.sin (u / 2) ^ 2 ≤ (u / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (u / 2)), ← sq_abs (u / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    rw [sq_abs]; linarith only [hsq]
  have hle : ‖Complex.exp ((u : ℂ) * Complex.I) - 1‖ ≤ |u| :=
    le_of_sq_le_sq hnorm_sq (abs_nonneg u)
  calc ‖Complex.exp ((u : ℂ) * Complex.I) - 1‖ ≤ |u| := hle
    _ = 2 * Real.pi * |t| := by
        dsimp only [u]
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]

theorem stdAddChar_intCast_eq_e (q : ℕ) [NeZero q] (j : ℤ) :
    ZMod.stdAddChar (j : ZMod q) = crossCuspExp ((j : ℝ) / (q : ℝ)) := by
  rw [ZMod.stdAddChar_coe, crossCuspExp, Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_natCast]
  congr 1; ring

theorem fourier_unitAddCircle_eq_e (m : ℤ) (x : ℝ) :
    fourier m (x : UnitAddCircle) = crossCuspExp ((m : ℝ) * x) := by
  rw [fourier_coe_apply, crossCuspExp]
  congr 1; push_cast; ring

/-! ### 2. Smooth bumps (`[1/2, 5/2]` and tight `[1/2, 2]`) and derivative scaling -/

/-- Standard smooth bump `= 1` on `[1, 2]` and supported on `[1/2, 5/2]`. -/
def dispPhi (x : ℝ) : ℝ := r5DispersionTest x

/-- Schwartz version of `dispPhi`. -/
def dispPhiS : 𝓢(ℝ, ℂ) := r5DispersionSchwartzTest

theorem dispPhi_nonneg (x : ℝ) : 0 ≤ dispPhi x := (r5DispersionTest_mem_unit x).1
theorem dispPhi_le_one (x : ℝ) : dispPhi x ≤ 1 := (r5DispersionTest_mem_unit x).2
theorem dispPhi_eq_one {x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) 2) : dispPhi x = 1 :=
  r5DispersionTest_eq_one hx
theorem dispPhi_eq_zero_of_not_mem {x : ℝ} (hx : x ∉ Set.Icc (1 / 2 : ℝ) (5 / 2)) :
    dispPhi x = 0 := by
  by_contra hne
  exact hx (r5DispersionTest_support hne)
theorem dispPhi_contDiff : ContDiff ℝ ∞ dispPhi := r5DispersionTest_contDiff
theorem dispPhiS_apply (x : ℝ) : dispPhiS x = (dispPhi x : ℂ) := rfl

/-- Tight smooth bump `= 1` on `[1, 3/2]` and supported on `[1/2, 2]`, matching Slot 2's `[M/2, 2*M]` support. -/
def dispPhiTight (x : ℝ) : ℝ :=
  Real.smoothTransition (2 * x - 1) * Real.smoothTransition (4 - 2 * x)

theorem dispPhiTight_nonneg (x : ℝ) : 0 ≤ dispPhiTight x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem dispPhiTight_le_one (x : ℝ) : dispPhiTight x ≤ 1 :=
  (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul _)

theorem dispPhiTight_eq_one {x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) (3 / 2)) : dispPhiTight x = 1 := by
  rw [dispPhiTight, Real.smoothTransition.one_of_one_le (by linarith [hx.1]),
    Real.smoothTransition.one_of_one_le (by linarith [hx.2]), one_mul]

theorem dispPhiTight_support : Function.support dispPhiTight ⊆ Set.Icc (1 / 2 : ℝ) 2 := by
  intro x hx
  constructor
  · by_contra! h
    exact hx (by rw [dispPhiTight, Real.smoothTransition.zero_of_nonpos (by linarith : 2 * x - 1 ≤ 0), zero_mul])
  · by_contra! h
    exact hx (by rw [dispPhiTight, Real.smoothTransition.zero_of_nonpos (by linarith : 4 - 2 * x ≤ 0), mul_zero])

theorem dispPhiTight_eq_zero_of_not_mem {x : ℝ} (hx : x ∉ Set.Icc (1 / 2 : ℝ) 2) :
    dispPhiTight x = 0 := by
  by_contra hne
  exact hx (dispPhiTight_support hne)

theorem dispPhiTight_contDiff : ContDiff ℝ ∞ dispPhiTight :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

def dispPhiTightS : 𝓢(ℝ, ℂ) :=
  (show HasCompactSupport (fun x => (dispPhiTight x : ℂ)) from
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (fun _ hx => dispPhiTight_support (fun h => hx (by simp [h])))).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp dispPhiTight_contDiff)

theorem dispPhiTightS_apply (x : ℝ) : dispPhiTightS x = (dispPhiTight x : ℂ) := rfl

/-- Uniform `C^n` derivative scaling under `x ↦ g (x / M)`. -/
theorem iteratedDeriv_comp_div_eq (g : ℝ → ℂ) (M : ℝ) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun y : ℝ => g (y / M)) x = ((M⁻¹ : ℝ) : ℂ) ^ k * iteratedDeriv k g (x / M) := by
  have hrew : (fun y : ℝ => g (y / M)) = fun y : ℝ => g (M⁻¹ * y) := by
    funext y; rw [div_eq_inv_mul]
  rw [hrew]
  induction k generalizing x with
  | zero => simp [div_eq_inv_mul]
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun y : ℝ => g (M⁻¹ * y)) =
        fun y => ((M⁻¹ : ℝ) : ℂ) ^ k * iteratedDeriv k g (y / M) := by
      funext y; exact ih y
    rw [hfun, deriv_const_mul_field]
    have hrew2 : (fun y : ℝ => iteratedDeriv k g (y / M)) =
        fun y : ℝ => iteratedDeriv k g (M⁻¹ * y) := by
      funext y; rw [div_eq_inv_mul]
    rw [hrew2, deriv_comp_mul_left M⁻¹ (iteratedDeriv k g) x]
    simp only [Complex.real_smul, div_eq_inv_mul, pow_succ]
    ring

theorem exists_schwartz_Ck_bound (g : 𝓢(ℝ, ℂ)) (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ k : ℕ, k ≤ n → ∀ x : ℝ, ‖iteratedDeriv k (g : ℝ → ℂ) x‖ ≤ K := by
  let S : Finset ℕ := Finset.range (n + 1)
  refine ⟨1 + ∑ k ∈ S, SchwartzMap.seminorm ℝ 0 k g,
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ => apply_nonneg _ _)), ?_⟩
  intro k hk x
  have h1 : ‖iteratedDeriv k (g : ℝ → ℂ) x‖ ≤ SchwartzMap.seminorm ℝ 0 k g := by
    have h := SchwartzMap.le_seminorm' ℝ 0 k g x
    simpa only [pow_zero, one_mul] using h
  have h2 : SchwartzMap.seminorm ℝ 0 k g ≤ ∑ j ∈ S, SchwartzMap.seminorm ℝ 0 j g :=
    Finset.single_le_sum (fun j _ => apply_nonneg (SchwartzMap.seminorm ℝ 0 j) g)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  linarith

theorem schwartz_dilate_Ck_bound (g : 𝓢(ℝ, ℂ)) {n : ℕ} {K M : ℝ}
    (hM : 0 < M) (hg : ∀ k ≤ n, ∀ u : ℝ, ‖iteratedDeriv k (g : ℝ → ℂ) u‖ ≤ K) :
    ContDiff ℝ n (fun x : ℝ => g (x / M)) ∧
    ∀ k ≤ n, ∀ x : ℝ, ‖iteratedDeriv k (fun y : ℝ => g (y / M)) x‖ ≤ K * M ^ (-(k : ℤ)) := by
  refine ⟨(g.smooth n).comp (by fun_prop), ?_⟩
  intro k hk x
  rw [iteratedDeriv_comp_div_eq (g : ℝ → ℂ) M k x, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM),
    ← zpow_natCast, inv_zpow, ← zpow_neg]
  calc M ^ (-(k : ℤ)) * ‖iteratedDeriv k (g : ℝ → ℂ) (x / M)‖
      ≤ M ^ (-(k : ℤ)) * K := mul_le_mul_of_nonneg_left (hg k hk (x / M)) (by positivity)
    _ = K * M ^ (-(k : ℤ)) := mul_comm _ _

/-! ### 3. Rapid Schwartz Fourier decay and integer tail sums -/

/-- Every Schwartz function's Fourier transform has rapid decay `≤ C / (1 + |ξ|)^N`. -/
theorem schwartz_fourier_decay (f : 𝓢(ℝ, ℂ)) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℝ, ‖𝓕 (f : ℝ → ℂ) ξ‖ ≤ C / (1 + |ξ|) ^ N := by
  let g : 𝓢(ℝ, ℂ) := 𝓕 f
  have hfg : ∀ ξ : ℝ, 𝓕 (f : ℝ → ℂ) ξ = g ξ := fun ξ => by
    change 𝓕 (f : ℝ → ℂ) ξ = (𝓕 f) ξ
    rw [SchwartzMap.fourier_coe]
  let M0 : ℝ := SchwartzMap.seminorm ℝ 0 0 g
  let MN : ℝ := SchwartzMap.seminorm ℝ N 0 g
  refine ⟨2 ^ N * (1 + M0 + MN), by
    have h0 : 0 ≤ M0 := apply_nonneg _ _
    have hN : 0 ≤ MN := apply_nonneg _ _
    positivity, ?_⟩
  intro ξ
  rw [hfg ξ, le_div_iff₀ (by positivity)]
  have h0 : ‖g ξ‖ ≤ M0 := by
    have h := SchwartzMap.le_seminorm' ℝ 0 0 g ξ
    simpa only [pow_zero, one_mul, iteratedDeriv_zero] using h
  have hN : |ξ| ^ N * ‖g ξ‖ ≤ MN := by
    have h := SchwartzMap.le_seminorm' ℝ N 0 g ξ
    simpa only [Real.norm_eq_abs, iteratedDeriv_zero] using h
  have hpow : (1 + |ξ|) ^ N ≤ 2 ^ N * (1 + |ξ| ^ N) := by
    by_cases hle : |ξ| ≤ 1
    · calc (1 + |ξ|) ^ N ≤ (2 : ℝ) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
        _ = 2 ^ N * 1 := (mul_one _).symm
        _ ≤ 2 ^ N * (1 + |ξ| ^ N) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    · push Not at hle
      calc (1 + |ξ|) ^ N ≤ (2 * |ξ|) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
        _ = 2 ^ N * |ξ| ^ N := mul_pow 2 |ξ| N
        _ ≤ 2 ^ N * (1 + |ξ| ^ N) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hM0_nn : 0 ≤ M0 := apply_nonneg _ _
  have hMN_nn : 0 ≤ MN := apply_nonneg _ _
  calc ‖g ξ‖ * (1 + |ξ|) ^ N
      ≤ ‖g ξ‖ * (2 ^ N * (1 + |ξ| ^ N)) := mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = 2 ^ N * (‖g ξ‖ + |ξ| ^ N * ‖g ξ‖) := by ring
    _ ≤ 2 ^ N * (M0 + MN) := mul_le_mul_of_nonneg_left (add_le_add h0 hN) (by positivity)
    _ ≤ 2 ^ N * (1 + M0 + MN) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Derivative rapid decay of `𝓕 f` for any `f : 𝓢(ℝ, ℂ)`. -/
theorem schwartz_fourier_deriv_decay (f : 𝓢(ℝ, ℂ)) (k N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℝ, ‖iteratedDeriv k (𝓕 (f : ℝ → ℂ)) ξ‖ ≤ C / (1 + |ξ|) ^ N := by
  let g : 𝓢(ℝ, ℂ) := 𝓕 f
  have hfg : (𝓕 (f : ℝ → ℂ)) = (g : ℝ → ℂ) := by
    funext ξ; exact congrFun (SchwartzMap.fourier_coe f).symm ξ
  rw [hfg]
  let M0 : ℝ := SchwartzMap.seminorm ℝ 0 k g
  let MN : ℝ := SchwartzMap.seminorm ℝ N k g
  refine ⟨2 ^ N * (1 + M0 + MN), by
    have h0 : 0 ≤ M0 := apply_nonneg _ _
    have hN : 0 ≤ MN := apply_nonneg _ _
    positivity, ?_⟩
  intro ξ
  rw [le_div_iff₀ (by positivity)]
  have h0 : ‖iteratedDeriv k (g : ℝ → ℂ) ξ‖ ≤ M0 := by
    have h := SchwartzMap.le_seminorm' ℝ 0 k g ξ
    simpa only [pow_zero, one_mul] using h
  have hN : |ξ| ^ N * ‖iteratedDeriv k (g : ℝ → ℂ) ξ‖ ≤ MN := by
    have h := SchwartzMap.le_seminorm' ℝ N k g ξ
    simpa only [Real.norm_eq_abs] using h
  have hpow : (1 + |ξ|) ^ N ≤ 2 ^ N * (1 + |ξ| ^ N) := by
    by_cases hle : |ξ| ≤ 1
    · calc (1 + |ξ|) ^ N ≤ (2 : ℝ) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
        _ = 2 ^ N * 1 := (mul_one _).symm
        _ ≤ 2 ^ N * (1 + |ξ| ^ N) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    · push Not at hle
      calc (1 + |ξ|) ^ N ≤ (2 * |ξ|) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
        _ = 2 ^ N * |ξ| ^ N := mul_pow 2 |ξ| N
        _ ≤ 2 ^ N * (1 + |ξ| ^ N) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hM0_nn : 0 ≤ M0 := apply_nonneg _ _
  have hMN_nn : 0 ≤ MN := apply_nonneg _ _
  calc ‖iteratedDeriv k (g : ℝ → ℂ) ξ‖ * (1 + |ξ|) ^ N
      ≤ ‖iteratedDeriv k (g : ℝ → ℂ) ξ‖ * (2 ^ N * (1 + |ξ| ^ N)) :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = 2 ^ N * (‖iteratedDeriv k (g : ℝ → ℂ) ξ‖ + |ξ| ^ N * ‖iteratedDeriv k (g : ℝ → ℂ) ξ‖) := by ring
    _ ≤ 2 ^ N * (M0 + MN) := mul_le_mul_of_nonneg_left (add_le_add h0 hN) (by positivity)
    _ ≤ 2 ^ N * (1 + M0 + MN) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Elementary `∑' h : ℤ, if H < |h| then (1 + α |h|)^(-N) else 0` tail bound for `N ≥ 2`. -/
theorem tsum_int_rpow_tail_le {α : ℝ} (hα : 0 < α) {H : ℕ} (hH : 1 ≤ H) {N : ℕ} (hN : 2 ≤ N) :
    (∑' h : ℤ, if (H : ℝ) < |(h : ℝ)| then (1 + α * |(h : ℝ)|)⁻¹ ^ N else 0) ≤
      6 * (α * (H : ℝ))⁻¹ ^ (N - 1) * (1 / α) := by
  have hsum_nat : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℕ))⁻¹) := by
    have h := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
    have hrew : (fun n : ℕ => ((n : ℝ) ^ (2 : ℕ))⁻¹) = (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) := by
      funext n; rw [← Real.rpow_natCast]; norm_num
    rw [hrew]; exact h
  have hsum_inv2 : (∑' n : ℕ, if H < n then ((n : ℝ) ^ 2)⁻¹ else 0) ≤ 2 / (H : ℝ) := by
    have hHpos : (0 : ℝ) < (H : ℝ) := by positivity
    -- Bound `(n : ℝ)⁻² ≤ 1 / (n - 1) - 1 / n` for `n > H ≥ 1` via telescoping finite sums!
    have htele : ∀ K : ℕ, ∑ n ∈ Finset.Icc (H + 1) (H + K), (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
        1 / (H : ℝ) - 1 / ((H + K : ℕ) : ℝ) := by
      intro K
      induction K with
      | zero => simp
      | succ k ih =>
        have hsub : Finset.Icc (H + 1) (H + (k + 1)) = insert (H + k + 1) (Finset.Icc (H + 1) (H + k)) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsub, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
        have h1 : H + k + 1 - 1 = H + k := by omega
        rw [h1]; push_cast; ring
    have hpart : ∀ K : ℕ, (∑ n ∈ Finset.Icc (H + 1) (H + K), ((n : ℝ) ^ 2)⁻¹) ≤ 1 / (H : ℝ) := by
      intro K
      have hterm : ∀ n ∈ Finset.Icc (H + 1) (H + K),
          ((n : ℝ) ^ 2)⁻¹ ≤ 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
        intro n hn
        have hn2 : 2 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
        have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        rw [hcast, div_sub_div _ _ (by linarith only [hn2R] : (n : ℝ) - 1 ≠ 0) hn_pos.ne']
        have hnum : 1 * (n : ℝ) - ((n : ℝ) - 1) * 1 = 1 := by ring
        rw [hnum, one_div]
        exact inv_anti₀ (mul_pos (by linarith only [hn2R]) hn_pos) (by nlinarith only [hn2R])
      calc _ ≤ ∑ n ∈ Finset.Icc (H + 1) (H + K), (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = 1 / (H : ℝ) - 1 / ((H + K : ℕ) : ℝ) := htele K
        _ ≤ 1 / (H : ℝ) := sub_le_self _ (by positivity)
    have h12 : 1 / (H : ℝ) ≤ 2 / (H : ℝ) := div_le_div_of_nonneg_right (by norm_num) hHpos.le
    refine (Real.tsum_le_of_sum_range_le (fun n => by split_ifs <;> positivity) ?_).trans h12
    intro m
    by_cases hm : m ≤ H + 1
    · have h0 : ∑ n ∈ Finset.range m, (if H < n then ((n : ℝ) ^ 2)⁻¹ else 0) = 0 := by
        refine Finset.sum_eq_zero fun n hn => ite_eq_right (by have := Finset.mem_range.mp hn; omega)
      rw [h0]; positivity
    · push Not at hm
      have heq : ∑ n ∈ Finset.range m, (if H < n then ((n : ℝ) ^ 2)⁻¹ else 0) =
          ∑ n ∈ Finset.Icc (H + 1) (H + (m - 1 - H)), ((n : ℝ) ^ 2)⁻¹ := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
      rw [heq]; exact hpart (m - 1 - H)
  -- Compare each `|h| > H` term to `(α H)^(-(N-2)) * α^(-2) * |h|^(-2)`.
  have hterm_le : ∀ h : ℤ,
      (if (H : ℝ) < |(h : ℝ)| then (1 + α * |(h : ℝ)|)⁻¹ ^ N else 0) ≤
        ((α * (H : ℝ))⁻¹ ^ (N - 2) * α⁻¹ ^ 2) *
          (if H < h.natAbs then ((h.natAbs : ℝ) ^ 2)⁻¹ else 0) := by
    intro h
    have habs : |(h : ℝ)| = (h.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs]
    have hiff : ((H : ℝ) < (h.natAbs : ℝ)) ↔ H < h.natAbs := Nat.cast_lt
    by_cases hgt : H < h.natAbs
    · rw [ite_eq_left (hiff.mpr hgt), ite_eq_left hgt]
      have hHpos : (0 : ℝ) < (H : ℝ) := by positivity
      have hn_pos : (0 : ℝ) < (h.natAbs : ℝ) := by exact_mod_cast (by omega : 0 < h.natAbs)
      have h1 : (1 + α * (h.natAbs : ℝ))⁻¹ ≤ (α * (h.natAbs : ℝ))⁻¹ :=
        inv_anti₀ (by positivity) (by linarith)
      have hpow1 : (1 + α * (h.natAbs : ℝ))⁻¹ ^ N ≤ (α * (h.natAbs : ℝ))⁻¹ ^ N :=
        pow_le_pow_left₀ (by positivity) h1 N
      have hsplit : (α * (h.natAbs : ℝ))⁻¹ ^ N =
          (α * (h.natAbs : ℝ))⁻¹ ^ (N - 2) * (α * (h.natAbs : ℝ))⁻¹ ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel hN]
      have h2 : (α * (h.natAbs : ℝ))⁻¹ ^ (N - 2) ≤ (α * (H : ℝ))⁻¹ ^ (N - 2) :=
        pow_le_pow_left₀ (by positivity)
          (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (by exact_mod_cast hgt.le) hα.le)) (N - 2)
      have h3 : (α * (h.natAbs : ℝ))⁻¹ ^ 2 = α⁻¹ ^ 2 * ((h.natAbs : ℝ) ^ 2)⁻¹ := by
        rw [mul_inv, mul_pow, ← inv_pow]
      calc (1 + α * (h.natAbs : ℝ))⁻¹ ^ N
          ≤ (α * (h.natAbs : ℝ))⁻¹ ^ (N - 2) * (α * (h.natAbs : ℝ))⁻¹ ^ 2 := hpow1.trans_eq hsplit
        _ ≤ (α * (H : ℝ))⁻¹ ^ (N - 2) * (α⁻¹ ^ 2 * ((h.natAbs : ℝ) ^ 2)⁻¹) := by
            rw [h3]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = ((α * (H : ℝ))⁻¹ ^ (N - 2) * α⁻¹ ^ 2) * ((h.natAbs : ℝ) ^ 2)⁻¹ := by ring
    · rw [ite_eq_right (mt hiff.mp hgt), ite_eq_right hgt, mul_zero]
  have hsum_nat_filt : Summable (fun n : ℕ => if H < n then ((n : ℝ) ^ 2)⁻¹ else 0) :=
    hsum_nat.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun _ => by split_ifs; exact le_rfl; positivity)
  have hsum_int_filt : Summable (fun h : ℤ => if H < h.natAbs then ((h.natAbs : ℝ) ^ 2)⁻¹ else 0) := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨?_, ?_⟩
    · simpa using hsum_nat_filt
    · simpa using hsum_nat_filt
  have hsum_lhs : Summable (fun h : ℤ => if (H : ℝ) < |(h : ℝ)| then (1 + α * |(h : ℝ)|)⁻¹ ^ N else 0) :=
    (hsum_int_filt.mul_left _).of_nonneg_of_le (fun _ => by split_ifs <;> positivity) hterm_le
  have hint_eq : (∑' h : ℤ, if H < h.natAbs then ((h.natAbs : ℝ) ^ 2)⁻¹ else 0) ≤
      2 * (∑' n : ℕ, if H < n then ((n : ℝ) ^ 2)⁻¹ else 0) := by
    rw [tsum_int_eq_zero_add_tsum_pnat hsum_int_filt]
    have h0 : (if H < (0 : ℤ).natAbs then (((0 : ℤ).natAbs : ℝ) ^ 2)⁻¹ else 0) = 0 := by
      simp only [Int.natAbs_zero, Nat.not_lt_zero, ite_false]
    rw [h0, zero_add]
    have hpnat : (∑' n : ℕ+, if H < (n : ℕ) then (((n : ℕ) : ℝ) ^ 2)⁻¹ else 0) ≤
        ∑' n : ℕ, if H < n then ((n : ℝ) ^ 2)⁻¹ else 0 := by
      have h1 := hsum_nat_filt.tsum_eq_zero_add
      have hz : (if H < 0 then (((0 : ℕ) : ℝ) ^ 2)⁻¹ else 0) = 0 := by
        simp only [Nat.not_lt_zero, ite_false]
      have heq' : (∑' n : ℕ+, if H < (n : ℕ) then (((n : ℕ) : ℝ) ^ 2)⁻¹ else 0) =
          ∑' n : ℕ, if H < n + 1 then (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ else 0 :=
        (Equiv.tsum_eq Equiv.pnatEquivNat.symm (fun n : ℕ+ => if H < (n : ℕ) then (((n : ℕ) : ℝ) ^ 2)⁻¹ else 0)).symm
      rw [heq']; linarith
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    linarith
  calc (∑' h : ℤ, if (H : ℝ) < |(h : ℝ)| then (1 + α * |(h : ℝ)|)⁻¹ ^ N else 0)
      ≤ ∑' h : ℤ, ((α * (H : ℝ))⁻¹ ^ (N - 2) * α⁻¹ ^ 2) *
          (if H < h.natAbs then ((h.natAbs : ℝ) ^ 2)⁻¹ else 0) :=
        hsum_lhs.tsum_le_tsum hterm_le (hsum_int_filt.mul_left _)
    _ = ((α * (H : ℝ))⁻¹ ^ (N - 2) * α⁻¹ ^ 2) *
          (∑' h : ℤ, if H < h.natAbs then ((h.natAbs : ℝ) ^ 2)⁻¹ else 0) := tsum_mul_left
    _ ≤ ((α * (H : ℝ))⁻¹ ^ (N - 2) * α⁻¹ ^ 2) * (2 * (2 / (H : ℝ))) :=
        mul_le_mul_of_nonneg_left (hint_eq.trans (mul_le_mul_of_nonneg_left hsum_inv2 (by norm_num)))
          (by positivity)
    _ = 4 * (α * (H : ℝ))⁻¹ ^ (N - 1) * (1 / α) := by
        have hN1 : N - 1 = (N - 2) + 1 := by omega
        rw [hN1, pow_succ, mul_inv]; ring
    _ ≤ 6 * (α * (H : ℝ))⁻¹ ^ (N - 1) * (1 / α) := by
        have hnn : 0 ≤ (α * (H : ℝ))⁻¹ ^ (N - 1) * (1 / α) := by positivity
        linarith

/-! ### 4. Shifted lattice Poisson summation on `ℕ` and Kloosterman Poisson -/

/-- 1-variable shifted lattice Poisson summation for a Schwartz function supported in `[1/2, 5/2]`
summed over a congruence class `m ≡ b [ZMOD q]` in `Icc 1 R` (`R ≥ 3 * M`). -/
theorem poisson_Icc_modEq (f : 𝓢(ℝ, ℂ)) (hsupp : ∀ x, x ∉ Set.Icc (1 / 2 : ℝ) (5 / 2) → f x = 0)
    {M : ℝ} (hM : 0 < M) {q R : ℕ} (hq : 1 ≤ q) (hR : ⌈3 * M⌉₊ ≤ R) (b : ℤ) :
    (∑ m ∈ (Finset.Icc 1 R).filter (fun m : ℕ => (m : ℤ) ≡ b [ZMOD q]), f ((m : ℝ) / M)) =
      (((M / (q : ℝ)) : ℝ) : ℂ) *
        ∑' h : ℤ, 𝓕 (f : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) *
          crossCuspExp (((b * h : ℤ) : ℝ) / (q : ℝ)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hLpos : (0 : ℝ) < (q : ℝ) / M := div_pos hqpos hM
  -- Apply `schwartz_shifted_lattice_poisson` at `L = q / M` and `x = b / M`.
  have hpois := schwartz_shifted_lattice_poisson f hLpos ((b : ℝ) / M)
  have hLHS : (∑ m ∈ (Finset.Icc 1 R).filter (fun m : ℕ => (m : ℤ) ≡ b [ZMOD q]), f ((m : ℝ) / M)) =
      ∑' n : ℤ, f ((b : ℝ) / M + ((q : ℝ) / M) * (n : ℝ)) := by
    let S_fin : Finset ℤ := ((Finset.Icc 1 R).filter (fun m : ℕ => (m : ℤ) ≡ b [ZMOD q])).image
      (fun m : ℕ => ((m : ℤ) - b) / (q : ℤ))
    have hsuppZ : ∀ n : ℤ, n ∉ S_fin → f ((b : ℝ) / M + ((q : ℝ) / M) * (n : ℝ)) = 0 := by
      intro n hn
      by_contra hnz
      have hin : (b : ℝ) / M + ((q : ℝ) / M) * (n : ℝ) ∈ Set.Icc (1 / 2 : ℝ) (5 / 2) := by
        by_contra hnot; exact hnz (hsupp _ hnot)
      have hrew : (b : ℝ) / M + ((q : ℝ) / M) * (n : ℝ) = ((b + (q : ℤ) * n : ℤ) : ℝ) / M := by
        push_cast; ring
      rw [hrew] at hin
      have h1 : (1 / 2 : ℝ) * M ≤ ((b + (q : ℤ) * n : ℤ) : ℝ) := (le_div_iff₀ hM).mp hin.1
      have h2 : ((b + (q : ℤ) * n : ℤ) : ℝ) ≤ (5 / 2 : ℝ) * M := (div_le_iff₀ hM).mp hin.2
      have hposZ : (0 : ℤ) < b + (q : ℤ) * n := by
        have : (0 : ℝ) < ((b + (q : ℤ) * n : ℤ) : ℝ) := by linarith
        exact_mod_cast this
      let m : ℕ := (b + (q : ℤ) * n).toNat
      have hm_eq : (m : ℤ) = b + (q : ℤ) * n := Int.toNat_of_nonneg hposZ.le
      have hm1 : 1 ≤ m := by omega
      have hmR : m ≤ R := by
        have hlt : (m : ℝ) ≤ 3 * M := by
          have : (m : ℝ) = ((b + (q : ℤ) * n : ℤ) : ℝ) := by exact_mod_cast hm_eq
          linarith
        have hceil : m ≤ ⌈3 * M⌉₊ := by
          rw [← Nat.cast_le (α := ℝ)]
          exact hlt.trans (Nat.le_ceil _)
        exact hceil.trans hR
      have hm_mod : (m : ℤ) ≡ b [ZMOD q] := by
        rw [Int.modEq_iff_dvd, hm_eq]; exact ⟨-n, by ring⟩
      have hn_eq : ((m : ℤ) - b) / (q : ℤ) = n := by
        rw [hm_eq, add_sub_cancel_left, Int.mul_ediv_cancel_left n (by omega : (q : ℤ) ≠ 0)]
      exact hn (Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmR⟩, hm_mod⟩, hn_eq⟩)
    rw [tsum_eq_sum hsuppZ]
    refine Finset.sum_bij (fun m _ => ((m : ℤ) - b) / (q : ℤ)) ?_ ?_ ?_ ?_
    · intro m hm; exact Finset.mem_image.mpr ⟨m, hm, rfl⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      have hd1 : (q : ℤ) ∣ (m₁ : ℤ) - b := Int.modEq_iff_dvd.mp (Finset.mem_filter.mp hm₁).2.symm
      have hd2 : (q : ℤ) ∣ (m₂ : ℤ) - b := Int.modEq_iff_dvd.mp (Finset.mem_filter.mp hm₂).2.symm
      have h1 : (q : ℤ) * (((m₁ : ℤ) - b) / (q : ℤ)) = (m₁ : ℤ) - b := Int.mul_ediv_cancel' hd1
      have h2 : (q : ℤ) * (((m₂ : ℤ) - b) / (q : ℤ)) = (m₂ : ℤ) - b := Int.mul_ediv_cancel' hd2
      have hsub : (m₁ : ℤ) - b = (m₂ : ℤ) - b := by rw [← h1, heq, h2]
      omega
    · intro n hn
      rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
      exact ⟨m, hm, rfl⟩
    · intro m hm
      have hd : (q : ℤ) ∣ (m : ℤ) - b := Int.modEq_iff_dvd.mp (Finset.mem_filter.mp hm).2.symm
      have hcancel : (b : ℝ) + (q : ℝ) * ((((m : ℤ) - b) / (q : ℤ) : ℤ) : ℝ) = (m : ℝ) := by
        have hZ : b + (q : ℤ) * (((m : ℤ) - b) / (q : ℤ)) = (m : ℤ) := by
          rw [Int.mul_ediv_cancel' hd]; ring
        exact_mod_cast hZ
      congr 1
      calc (m : ℝ) / M = ((b : ℝ) + (q : ℝ) * ((((m : ℤ) - b) / (q : ℤ) : ℤ) : ℝ)) / M := by rw [hcancel]
        _ = (b : ℝ) / M + ((q : ℝ) / M) * ((((m : ℤ) - b) / (q : ℤ) : ℤ) : ℝ) := by ring
  rw [hLHS, hpois, ← tsum_mul_left]
  refine tsum_congr fun h => ?_
  have h1 : (((q : ℝ) / M)⁻¹ : ℝ) = M / (q : ℝ) := by rw [inv_div]
  have h2 : (h : ℝ) / ((q : ℝ) / M) = (h : ℝ) * M / (q : ℝ) := by rw [div_div_eq_mul_div]
  have h3 : ((b : ℝ) / M) / ((q : ℝ) / M) = (b : ℝ) / (q : ℝ) :=
    div_div_div_cancel_right₀ hM.ne' (b : ℝ) (q : ℝ)
  rw [h1, h2, h3, fourier_unitAddCircle_eq_e]
  have h4 : (h : ℝ) * ((b : ℝ) / (q : ℝ)) = ((b * h : ℤ) : ℝ) / (q : ℝ) := by push_cast; ring
  rw [h4, mul_assoc]

/-- Exact Kloosterman Poisson identity for any `u₀ : ℕ` (both `u₀ = 1` and `u₀ = f''` via CRT!). -/
theorem poisson_kloosterman_shifted (f : 𝓢(ℝ, ℂ))
    (hsupp : ∀ x, x ∉ Set.Icc (1 / 2 : ℝ) (5 / 2) → f x = 0)
    {P : ℝ} (hP : 0 < P) {q R : ℕ} [NeZero q] (hq : 1 ≤ q) (hR : ⌈3 * P⌉₊ ≤ R)
    (u₀ : ℕ) (B : ZMod q) :
    (∑ x : (ZMod q)ˣ, ZMod.stdAddChar (B * (↑x⁻¹ : ZMod q)) *
      (∑ p ∈ (Finset.Icc 1 R).filter (fun p : ℕ => (p : ZMod q) = (u₀ : ZMod q) * (x : ZMod q)),
        f ((p : ℝ) / P))) =
    (((P / (q : ℝ)) : ℝ) : ℂ) *
      ∑' m : ℤ, 𝓕 (f : ℝ → ℂ) ((m : ℝ) * P / (q : ℝ)) *
        kloostermanSum q ((u₀ : ZMod q) * (m : ZMod q)) B := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hLpos : (0 : ℝ) < (q : ℝ) / P := div_pos hqpos hP
  have hstep : ∀ x : (ZMod q)ˣ,
      (∑ p ∈ (Finset.Icc 1 R).filter (fun p : ℕ => (p : ZMod q) = (u₀ : ZMod q) * (x : ZMod q)),
        f ((p : ℝ) / P)) =
      (((P / (q : ℝ)) : ℝ) : ℂ) *
        ∑' m : ℤ, 𝓕 (f : ℝ → ℂ) ((m : ℝ) * P / (q : ℝ)) *
          ZMod.stdAddChar (((u₀ : ZMod q) * (m : ZMod q)) * (x : ZMod q)) := by
    intro x
    let bx : ℤ := ((u₀ * (x : ZMod q).val : ℕ) : ℤ)
    have hfilt : (Finset.Icc 1 R).filter (fun p : ℕ => (p : ZMod q) = (u₀ : ZMod q) * (x : ZMod q)) =
        (Finset.Icc 1 R).filter (fun p : ℕ => (p : ℤ) ≡ bx [ZMOD q]) := by
      ext p; simp only [Finset.mem_filter]
      refine and_congr_right fun _ => ?_
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast]
      dsimp only [bx]; push_cast; rw [ZMod.natCast_zmod_val]
    rw [hfilt, poisson_Icc_modEq f hsupp hP hq hR bx]
    refine congrArg ((((P / (q : ℝ)) : ℝ) : ℂ) * ·) ?_
    refine tsum_congr fun m => ?_
    refine congrArg (𝓕 (f : ℝ → ℂ) ((m : ℝ) * P / (q : ℝ)) * ·) ?_
    rw [← stdAddChar_intCast_eq_e q (bx * m)]
    refine congrArg ZMod.stdAddChar ?_
    dsimp only [bx]; push_cast; rw [ZMod.natCast_zmod_val]; ring
  have hsumm_base : Summable (fun m : ℤ => ‖𝓕 (f : ℝ → ℂ) ((m : ℝ) * P / (q : ℝ))‖) := by
    set L : ℝ := (q : ℝ) / P
    have h1 := (summable_schwartz_fourier_scaled f hLpos).norm
    have hrew : (fun m : ℤ => ‖𝓕 (f : ℝ → ℂ) ((m : ℝ) * P / (q : ℝ))‖) =
        fun m : ℤ => L * ‖((L⁻¹ : ℝ) : ℂ) * 𝓕 (f : ℝ → ℂ) ((m : ℝ) / L)‖ := by
      funext m
      have harg : (m : ℝ) * P / (q : ℝ) = (m : ℝ) / L := by
        dsimp only [L]; rw [div_div_eq_mul_div]
      rw [harg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hLpos),
        ← mul_assoc, mul_inv_cancel₀ hLpos.ne', one_mul]
    rw [hrew]
    exact h1.mul_left L
  have hsumm_x : ∀ x : (ZMod q)ˣ,
      Summable (fun m : ℤ => ZMod.stdAddChar (B * (↑x⁻¹ : ZMod q)) *
        (𝓕 (f : ℝ → ℂ) ((m : ℝ) * P / (q : ℝ)) *
          ZMod.stdAddChar (((u₀ : ZMod q) * (m : ZMod q)) * (x : ZMod q)))) := by
    intro x
    refine Summable.of_norm_bounded hsumm_base fun m => ?_
    rw [norm_mul, norm_mul]
    have h1 : ‖ZMod.stdAddChar (B * (↑x⁻¹ : ZMod q))‖ = 1 := by
      have : B * (↑x⁻¹ : ZMod q) = (((B * (↑x⁻¹ : ZMod q)).val : ℤ) : ZMod q) := by simp
      rw [this, stdAddChar_intCast_eq_e, crossCuspExp_norm]
    have h2 : ‖ZMod.stdAddChar (((u₀ : ZMod q) * (m : ZMod q)) * (x : ZMod q))‖ = 1 := by
      have : ((u₀ : ZMod q) * (m : ZMod q)) * (x : ZMod q) =
          (((((u₀ : ZMod q) * (m : ZMod q)) * (x : ZMod q)).val : ℤ) : ZMod q) := by simp
      rw [this, stdAddChar_intCast_eq_e, crossCuspExp_norm]
    rw [h1, h2, one_mul, mul_one]
  calc (∑ x : (ZMod q)ˣ, ZMod.stdAddChar (B * (↑x⁻¹ : ZMod q)) *
          (∑ p ∈ (Finset.Icc 1 R).filter (fun p : ℕ => (p : ZMod q) = (u₀ : ZMod q) * (x : ZMod q)),
            f ((p : ℝ) / P)))
      = ∑ x : (ZMod q)ˣ, (((P / (q : ℝ)) : ℝ) : ℂ) *
          (∑' m : ℤ, ZMod.stdAddChar (B * (↑x⁻¹ : ZMod q)) *
            (𝓕 (f : ℝ → ℂ) ((m : ℝ) * P / (q : ℝ)) *
              ZMod.stdAddChar (((u₀ : ZMod q) * (m : ZMod q)) * (x : ZMod q)))) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hstep x, ← mul_assoc, mul_comm (ZMod.stdAddChar _) _, mul_assoc, ← tsum_mul_left]
    _ = (((P / (q : ℝ)) : ℝ) : ℂ) *
          ∑ x : (ZMod q)ˣ, ∑' m : ℤ, ZMod.stdAddChar (B * (↑x⁻¹ : ZMod q)) *
            (𝓕 (f : ℝ → ℂ) ((m : ℝ) * P / (q : ℝ)) *
              ZMod.stdAddChar (((u₀ : ZMod q) * (m : ZMod q)) * (x : ZMod q))) := by
        rw [← Finset.mul_sum]
    _ = (((P / (q : ℝ)) : ℝ) : ℂ) *
          ∑' m : ℤ, ∑ x : (ZMod q)ˣ, ZMod.stdAddChar (B * (↑x⁻¹ : ZMod q)) *
            (𝓕 (f : ℝ → ℂ) ((m : ℝ) * P / (q : ℝ)) *
              ZMod.stdAddChar (((u₀ : ZMod q) * (m : ZMod q)) * (x : ZMod q))) := by
        congr 1; exact (Summable.tsum_finsetSum (fun x _ => hsumm_x x)).symm
    _ = (((P / (q : ℝ)) : ℝ) : ℂ) *
          ∑' m : ℤ, 𝓕 (f : ℝ → ℂ) ((m : ℝ) * P / (q : ℝ)) *
            kloostermanSum q ((u₀ : ZMod q) * (m : ZMod q)) B := by
        congr 1; refine tsum_congr fun m => ?_
        rw [kloostermanSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [AddChar.map_add_eq_mul]; ring

/-- Truncation error of replacing `∑' h : ℤ, 𝓕 f (h * α) * c h` (with `‖c h‖ ≤ B_c`)
by `∑ h ∈ Icc (-H) H`. -/
theorem fourier_tsum_trunc_bound (f : 𝓢(ℝ, ℂ)) {N : ℕ} (hN : 2 ≤ N) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α B_c : ℝ} {H : ℕ}, 0 < α → 0 ≤ B_c → 1 ≤ H →
        ∀ (c : ℤ → ℂ), (∀ h, ‖c h‖ ≤ B_c) →
          ‖(∑' h : ℤ, 𝓕 (f : ℝ → ℂ) ((h : ℝ) * α) * c h) -
            (∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), 𝓕 (f : ℝ → ℂ) ((h : ℝ) * α) * c h)‖ ≤
            C * B_c * (α * (H : ℝ))⁻¹ ^ (N - 1) * (1 / α) := by
  obtain ⟨Cf, hCf, hdec⟩ := schwartz_fourier_decay f N
  refine ⟨6 * Cf, by positivity, ?_⟩
  intro α B_c H hα hBc hH c hc
  have hsumm_tail : Summable (fun h : ℤ => if (H : ℝ) < |(h : ℝ)| then (1 + α * |(h : ℝ)|)⁻¹ ^ N else 0) := by
    have hsum_nat : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℕ))⁻¹) := by
      have h := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
      have hrew : (fun n : ℕ => ((n : ℝ) ^ (2 : ℕ))⁻¹) = (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) := by
        funext n; rw [← Real.rpow_natCast]; norm_num
      rw [hrew]; exact h
    have hsum_int : Summable (fun h : ℤ => if H < h.natAbs then ((h.natAbs : ℝ) ^ 2)⁻¹ else 0) := by
      rw [summable_int_iff_summable_nat_and_neg]
      have h1 : Summable (fun n : ℕ => if H < n then ((n : ℝ) ^ 2)⁻¹ else 0) :=
        hsum_nat.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
          (fun _ => by split_ifs; exact le_rfl; positivity)
      exact ⟨by simpa using h1, by simpa using h1⟩
    refine (hsum_int.mul_left ((α * (H : ℝ))⁻¹ ^ (N - 2) * α⁻¹ ^ 2)).of_nonneg_of_le
      (fun _ => by split_ifs <;> positivity) fun h => ?_
    have habs : |(h : ℝ)| = (h.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs]
    have hiff : ((H : ℝ) < (h.natAbs : ℝ)) ↔ H < h.natAbs := Nat.cast_lt
    by_cases hgt : H < h.natAbs
    · rw [ite_eq_left (hiff.mpr hgt), ite_eq_left hgt]
      have hHpos : (0 : ℝ) < (H : ℝ) := by positivity
      have hn_pos : (0 : ℝ) < (h.natAbs : ℝ) := by exact_mod_cast (by omega : 0 < h.natAbs)
      have h1 : (1 + α * (h.natAbs : ℝ))⁻¹ ^ N ≤ (α * (h.natAbs : ℝ))⁻¹ ^ N :=
        pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) (by linarith)) N
      have hsp : (α * (h.natAbs : ℝ))⁻¹ ^ N =
          (α * (h.natAbs : ℝ))⁻¹ ^ (N - 2) * (α * (h.natAbs : ℝ))⁻¹ ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel hN]
      have h2 : (α * (h.natAbs : ℝ))⁻¹ ^ (N - 2) ≤ (α * (H : ℝ))⁻¹ ^ (N - 2) :=
        pow_le_pow_left₀ (by positivity)
          (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (by exact_mod_cast hgt.le) hα.le)) (N - 2)
      have h3 : (α * (h.natAbs : ℝ))⁻¹ ^ 2 = α⁻¹ ^ 2 * ((h.natAbs : ℝ) ^ 2)⁻¹ := by
        rw [mul_inv, mul_pow, ← inv_pow]
      calc _ ≤ (α * (h.natAbs : ℝ))⁻¹ ^ (N - 2) * (α * (h.natAbs : ℝ))⁻¹ ^ 2 := h1.trans_eq hsp
        _ ≤ (α * (H : ℝ))⁻¹ ^ (N - 2) * (α⁻¹ ^ 2 * ((h.natAbs : ℝ) ^ 2)⁻¹) := by
            rw [h3]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = ((α * (H : ℝ))⁻¹ ^ (N - 2) * α⁻¹ ^ 2) * ((h.natAbs : ℝ) ^ 2)⁻¹ := by ring
    · rw [ite_eq_right (mt hiff.mp hgt), ite_eq_right hgt, mul_zero]
  have hsumm_all : Summable (fun h : ℤ => 𝓕 (f : ℝ → ℂ) ((h : ℝ) * α) * c h) := by
    set L : ℝ := α⁻¹
    have hLpos : 0 < L := inv_pos.mpr hα
    have h1 := (summable_schwartz_fourier_scaled f hLpos).norm
    have h2 : Summable (fun h : ℤ => B_c * ‖𝓕 (f : ℝ → ℂ) ((h : ℝ) * α)‖) := by
      have hrew : (fun h : ℤ => B_c * ‖𝓕 (f : ℝ → ℂ) ((h : ℝ) * α)‖) =
          fun h : ℤ => (B_c * L) * ‖((L⁻¹ : ℝ) : ℂ) * 𝓕 (f : ℝ → ℂ) ((h : ℝ) / L)‖ := by
        funext h
        have harg : (h : ℝ) * α = (h : ℝ) / L := by dsimp only [L]; rw [div_inv_eq_mul]
        rw [harg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hLpos),
          ← mul_assoc, mul_assoc B_c, mul_inv_cancel₀ hLpos.ne', mul_one]
      rw [hrew]; exact h1.mul_left (B_c * L)
    refine Summable.of_norm_bounded h2 fun h => ?_
    rw [norm_mul, mul_comm B_c]
    exact mul_le_mul_of_nonneg_left (hc h) (norm_nonneg _)
  let g_tail : ℤ → ℂ := fun h =>
    if h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) then 0 else 𝓕 (f : ℝ → ℂ) ((h : ℝ) * α) * c h
  have hdiff : (∑' h : ℤ, 𝓕 (f : ℝ → ℂ) ((h : ℝ) * α) * c h) -
      (∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), 𝓕 (f : ℝ → ℂ) ((h : ℝ) * α) * c h) =
      ∑' h : ℤ, g_tail h := by
    have hfin : (∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), 𝓕 (f : ℝ → ℂ) ((h : ℝ) * α) * c h) =
        ∑' h : ℤ, if h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) then 𝓕 (f : ℝ → ℂ) ((h : ℝ) * α) * c h else 0 := by
      rw [tsum_eq_sum (s := Finset.Icc (-(H : ℤ)) (H : ℤ)) (fun _ hn => ite_eq_right hn)]
      exact Finset.sum_congr rfl fun h hm => (ite_eq_left hm).symm
    have hsumm_fin : Summable (fun h : ℤ =>
        if h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) then 𝓕 (f : ℝ → ℂ) ((h : ℝ) * α) * c h else 0) :=
      summable_of_ne_finset_zero (s := Finset.Icc (-(H : ℤ)) (H : ℤ)) (fun _ hn => ite_eq_right hn)
    rw [hfin, ← hsumm_all.tsum_sub hsumm_fin]
    refine tsum_congr fun h => ?_
    dsimp only [g_tail]; split_ifs <;> ring
  rw [hdiff]
  have hpt : ∀ h : ℤ, ‖g_tail h‖ ≤
      (Cf * B_c) * (if (H : ℝ) < |(h : ℝ)| then (1 + α * |(h : ℝ)|)⁻¹ ^ N else 0) := by
    intro h
    dsimp only [g_tail]
    by_cases hm : h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ)
    · rw [ite_eq_left hm, norm_zero]
      have : ¬ (H : ℝ) < |(h : ℝ)| := by
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
        have hab : |(h : ℝ)| ≤ (H : ℝ) := abs_le.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
        linarith
      rw [ite_eq_right this, mul_zero]
    · rw [ite_eq_right hm]
      have hgt : (H : ℝ) < |(h : ℝ)| := by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hm
        rcases hm with hlt | hgt'
        · have : (H : ℝ) < -(h : ℝ) := by
            have : (h : ℝ) < -(H : ℝ) := by exact_mod_cast hlt
            linarith
          exact this.trans_le (neg_le_abs _)
        · exact (by exact_mod_cast hgt' : (H : ℝ) < (h : ℝ)).trans_le (le_abs_self _)
      rw [ite_eq_left hgt, norm_mul]
      have hd := hdec ((h : ℝ) * α)
      have hab : |(h : ℝ) * α| = α * |(h : ℝ)| := by rw [abs_mul, abs_of_pos hα, mul_comm]
      rw [hab, div_eq_mul_inv, ← inv_pow] at hd
      calc ‖𝓕 (f : ℝ → ℂ) ((h : ℝ) * α)‖ * ‖c h‖
          ≤ (Cf * (1 + α * |(h : ℝ)|)⁻¹ ^ N) * B_c := mul_le_mul hd (hc h) (norm_nonneg _) (by positivity)
        _ = (Cf * B_c) * (1 + α * |(h : ℝ)|)⁻¹ ^ N := by ring
  have hsumm_g : Summable (fun h : ℤ => ‖g_tail h‖) :=
    (hsumm_tail.mul_left (Cf * B_c)).of_nonneg_of_le (fun _ => norm_nonneg _) hpt
  calc ‖∑' h : ℤ, g_tail h‖
      ≤ ∑' h : ℤ, ‖g_tail h‖ := norm_tsum_le_tsum_norm hsumm_g
    _ ≤ ∑' h : ℤ, (Cf * B_c) * (if (H : ℝ) < |(h : ℝ)| then (1 + α * |(h : ℝ)|)⁻¹ ^ N else 0) :=
        hsumm_g.tsum_le_tsum hpt (hsumm_tail.mul_left _)
    _ = (Cf * B_c) * ∑' h : ℤ, if (H : ℝ) < |(h : ℝ)| then (1 + α * |(h : ℝ)|)⁻¹ ^ N else 0 :=
        tsum_mul_left
    _ ≤ (Cf * B_c) * (6 * (α * (H : ℝ))⁻¹ ^ (N - 1) * (1 / α)) :=
        mul_le_mul_of_nonneg_left (tsum_int_rpow_tail_le hα hH hN) (by positivity)
    _ = 6 * Cf * B_c * (α * (H : ℝ))⁻¹ ^ (N - 1) * (1 / α) := by ring

/-! ### 5. Fourier and Mellin variable separation for Schwartz functions -/

/-- Fourier inversion for `g : 𝓢(ℝ, ℂ)` written with `crossCuspExp`:
`g t = ∫ ξ, 𝓕 g ξ * crossCuspExp (ξ * t)`. -/
theorem fourier_inv_schwartz (g : 𝓢(ℝ, ℂ)) (t : ℝ) :
    g t = ∫ ξ : ℝ, 𝓕 (g : ℝ → ℂ) ξ * crossCuspExp (ξ * t) := by
  have hinv0 : (𝓕⁻ (𝓕 g) : 𝓢(ℝ, ℂ)) = g := FourierTransform.fourierInv_fourier_eq g
  have hinv := congrFun (congrArg DFunLike.coe hinv0) t
  -- `𝓕⁻¹ (𝓕 g) t = ∫ ξ, e(ξ * t) * (𝓕 g) ξ`.
  have heq : (𝓕⁻ (𝓕 g) : 𝓢(ℝ, ℂ)) t = ∫ ξ : ℝ, 𝓕 (g : ℝ → ℂ) ξ * crossCuspExp (ξ * t) := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [SchwartzMap.fourier_coe, smul_eq_mul, mul_comm, crossCuspExp, RCLike.inner_apply]
    simp only [conj_trivial]
    congr 1; push_cast; ring
  exact hinv.symm.trans heq

/-- `‖𝓕 g‖` is integrable on `ℝ` for every `g : 𝓢(ℝ, ℂ)`. -/
theorem integrable_norm_fourier_schwartz (g : 𝓢(ℝ, ℂ)) :
    Integrable (fun ξ : ℝ => ‖𝓕 (g : ℝ → ℂ) ξ‖) := by
  have h := ((𝓕 g).integrable (μ := volume)).norm
  have heq : (fun ξ : ℝ => ‖𝓕 (g : ℝ → ℂ) ξ‖) = fun ξ => ‖(𝓕 g) ξ‖ := by
    funext ξ; rw [SchwartzMap.fourier_coe]
  rw [heq]; exact h

/-- Multiplicative Mellin separation for any smooth compactly-supported function `f : 𝓢(ℝ, ℂ)`
supported in `[a, b] ⊆ (0, ∞)`: expresses `f x` as `∫ ξ, 𝓕 g ξ * crossCuspExp (ξ * Real.log x)`
for all `x > 0`, where `g ∈ 𝓢(ℝ, ℂ)` has `∫ ‖𝓕 g ξ‖ < ∞` and rapid decay. -/
theorem mellin_separate_compact_pos (f : 𝓢(ℝ, ℂ)) {a b : ℝ} (ha : 0 < a)
    (hsupp : ∀ x : ℝ, x ∉ Set.Icc a b → f x = 0) :
    ∃ g : 𝓢(ℝ, ℂ),
      (∀ u : ℝ, g u = f (Real.exp u)) ∧
      (∀ x : ℝ, 0 < x → f x = ∫ ξ : ℝ, 𝓕 (g : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log x)) ∧
      Integrable (fun ξ : ℝ => ‖𝓕 (g : ℝ → ℂ) ξ‖) := by
  have hcomp : HasCompactSupport (fun u : ℝ => f (Real.exp u)) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := Real.log a) (b := Real.log (max a b))) ?_
    intro u hu
    have hmem : Real.exp u ∈ Set.Icc a b := by
      by_contra hnot; exact hu (hsupp _ hnot)
    refine ⟨?_, ?_⟩
    · rw [← Real.log_exp u]; exact Real.log_le_log ha hmem.1
    · rw [← Real.log_exp u]; exact Real.log_le_log (Real.exp_pos u) (hmem.2.trans (le_max_right a b))
  have hsm : ContDiff ℝ ∞ (fun u : ℝ => f (Real.exp u)) :=
    (f.smooth (⊤ : ℕ∞)).comp Real.contDiff_exp
  let g : 𝓢(ℝ, ℂ) := hcomp.toSchwartzMap hsm
  refine ⟨g, fun _ => rfl, ?_, integrable_norm_fourier_schwartz g⟩
  intro x hx
  have h1 : f x = g (Real.log x) := by
    change f x = f (Real.exp (Real.log x))
    rw [Real.exp_log hx]
  rw [h1]
  exact fourier_inv_schwartz g (Real.log x)

/-- Separating a smooth function `𝓕 f (y)` at `y ∈ [a, b] ⊆ (0, ∞)` by multiplying with a
bump `χ` supported in `[a/2, 2b]` (`= 1` on `[a, b]`): produces a single Schwartz weight `g`
with `𝓕 f (x) = ∫ ξ, 𝓕 g ξ * crossCuspExp (ξ * log x)` on `[a, b]`! -/
theorem mellin_separate_on_Icc (f : 𝓢(ℝ, ℂ)) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ g : 𝓢(ℝ, ℂ),
      (∀ x ∈ Set.Icc a b, f x = ∫ ξ : ℝ, 𝓕 (g : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log x)) ∧
      Integrable (fun ξ : ℝ => ‖𝓕 (g : ℝ → ℂ) ξ‖) := by
  -- Cut off `f` smoothly with a bump `χ = 1` on `[a, b]`, supported on `[a/2, 2*b]`.
  let χ : ℝ → ℝ := fun x =>
    Real.smoothTransition (2 * x / a - 1) * Real.smoothTransition (2 - x / b)
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hχ_one : ∀ x ∈ Set.Icc a b, χ x = 1 := by
    intro x hx
    dsimp only [χ]
    have h1 : 1 ≤ 2 * x / a - 1 := by
      have : 2 ≤ 2 * x / a := (le_div_iff₀ ha).mpr (by linarith [hx.1])
      linarith
    have h2 : 1 ≤ 2 - x / b := by
      have : x / b ≤ 1 := (div_le_iff₀ hb).mpr (by linarith [hx.2])
      linarith
    rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, one_mul]
  have hχ_supp : Function.support χ ⊆ Set.Icc (a / 2) (2 * b) := by
    intro x hx
    constructor
    · by_contra! h
      have hle : 2 * x / a - 1 ≤ 0 := by
        have : 2 * x / a ≤ 1 := (div_le_iff₀ ha).mpr (by linarith)
        linarith
      exact hx (by dsimp only [χ]; rw [Real.smoothTransition.zero_of_nonpos hle, zero_mul])
    · by_contra! h
      have hle : 2 - x / b ≤ 0 := by
        have : 2 ≤ x / b := (le_div_iff₀ hb).mpr (by linarith)
        linarith
      exact hx (by dsimp only [χ]; rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero])
  have hχ_sm : ContDiff ℝ ∞ χ :=
    (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hcomp : HasCompactSupport (fun x : ℝ => (χ x : ℂ) * f x) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun x hx =>
      hχ_supp fun h0 => hx (by simp [h0])
  let f_cut : 𝓢(ℝ, ℂ) := hcomp.toSchwartzMap ((Complex.ofRealCLM.contDiff.comp hχ_sm).mul (f.smooth (⊤ : ℕ∞)))
  have hf_cut_supp : ∀ x, x ∉ Set.Icc (a / 2) (2 * b) → f_cut x = 0 := by
    intro x hx
    have h0 : χ x = 0 := by by_contra hne; exact hx (hχ_supp hne)
    change (χ x : ℂ) * f x = 0; simp [h0]
  obtain ⟨g, _, hrep, hint⟩ := mellin_separate_compact_pos f_cut (by positivity) hf_cut_supp
  refine ⟨g, ?_, hint⟩
  intro x hx
  have hxeq : f x = f_cut x := by
    change f x = (χ x : ℂ) * f x
    rw [hχ_one x hx, Complex.ofReal_one, one_mul]
  rw [hxeq]
  exact hrep x (lt_of_lt_of_le ha hx.1)

/-! ### 8. Kloosterman Weil bound, Ramanujan zero-mode bound, and reciprocity -/

/-- Complete Kloosterman sum Weil bound directly on `Goldbach.Dyadic2k.HighModulus.kloostermanSum`,
from `Conjectures.SieveParity.KloostermanGeneralWeilBound`. -/
theorem norm_kloostermanSum_le_weil {q : ℕ} [NeZero q] (a b : ZMod q) :
    ‖kloostermanSum q a b‖ ≤
      (q.divisors.card : ℝ) * Real.sqrt ((a.val.gcd b.val).gcd q : ℝ) * Real.sqrt (q : ℝ) := by
  have hq : 0 < q := NeZero.pos q
  have hw := Conjectures.SieveParity.KloostermanGeneralWeilBound q a.val b.val hq
  dsimp only at hw
  rw [dite_eq_right (NeZero.ne q)] at hw
  have hsum : kloostermanSum q a b =
      ∑ x : (ZMod q)ˣ,
        Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) *
          (((a.val * (x : ZMod q).val + b.val * ((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℂ) / (q : ℂ))) := by
    unfold kloostermanSum
    refine Finset.sum_congr rfl fun u _ => ?_
    have he : a * (u : ZMod q) + b * (↑u⁻¹ : ZMod q) =
        (((a.val * (u : ZMod q).val + b.val * ((u⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℤ) : ZMod q) := by
      push_cast
      simp only [ZMod.natCast_zmod_val]
    rw [he, stdAddChar_intCast_eq_e]
    unfold crossCuspExp
    congr 1
    push_cast
    ring
  rw [hsum]
  refine hw.trans (le_of_eq ?_)
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  ring

/-- Exact Ramanujan sum divisor bound: `‖kloostermanSum q 0 (r⁻¹ * E)‖ ≤ ∑_{d ∣ |E|, d ∣ q} d`. -/
theorem norm_kloostermanSum_zero_unit_le {q r : ℕ} [NeZero q] (hrc : r.Coprime q) {E : ℤ} (hE : E ≠ 0) :
    ‖kloostermanSum q 0 ((↑(ZMod.unitOfCoprime r hrc)⁻¹ : ZMod q) * (E : ZMod q))‖ ≤
      ∑ d ∈ E.natAbs.divisors, if d ∣ q then (d : ℝ) else 0 := by
  rw [mul_comm]
  exact WideZero.hbWide_zero_majorant hE (ZMod.unitOfCoprime r hrc)⁻¹

/-- Ramanujan sum bound for `kloostermanSum q 0 (E : ZMod q)` with `E ≠ 0`:
`‖kloostermanSum q 0 (E : ZMod q)‖ ≤ ∑_{d ∣ |E|, d ∣ q} d`. -/
theorem norm_kloostermanSum_zero_le {q : ℕ} [NeZero q] {E : ℤ} (hE : E ≠ 0) :
    ‖kloostermanSum q 0 (E : ZMod q)‖ ≤
      ∑ d ∈ E.natAbs.divisors, if d ∣ q then (d : ℝ) else 0 := by
  have h1 : (E : ZMod q) = (↑(ZMod.unitOfCoprime 1 (Nat.coprime_one_left q))⁻¹ : ZMod q) * (E : ZMod q) := by
    have hu : (ZMod.unitOfCoprime 1 (Nat.coprime_one_left q)) = 1 := by
      ext; simp [ZMod.unitOfCoprime]
    rw [hu, inv_one, Units.val_one, one_mul]
  rw [h1]
  exact norm_kloostermanSum_zero_unit_le (Nat.coprime_one_left q) hE

/-- Symmetry `kloostermanSum q a b = kloostermanSum q b a` (via `u ↦ u⁻¹`). -/
theorem kloostermanSum_comm {q : ℕ} [NeZero q] (a b : ZMod q) :
    kloostermanSum q a b = kloostermanSum q b a := by
  unfold kloostermanSum
  refine Finset.sum_bij (fun u _ => u⁻¹) (fun _ _ => Finset.mem_univ _)
    (fun u₁ _ u₂ _ h => inv_injective h) (fun u _ => ⟨u⁻¹, Finset.mem_univ _, inv_inv u⟩) ?_
  intro u _
  rw [inv_inv, add_comm]

/-- Ramanujan sum bound for `kloostermanSum q (E : ZMod q) 0` with `E ≠ 0`. -/
theorem norm_kloostermanSum_right_zero_le {q : ℕ} [NeZero q] {E : ℤ} (hE : E ≠ 0) :
    ‖kloostermanSum q (E : ZMod q) 0‖ ≤
      ∑ d ∈ E.natAbs.divisors, if d ∣ q then (d : ℝ) else 0 := by
  rw [kloostermanSum_comm]
  exact norm_kloostermanSum_zero_le hE

/-- Zero-zero Kloosterman sum equals `φ(q)`. -/
theorem kloostermanSum_zero_zero (q : ℕ) [NeZero q] :
    kloostermanSum q 0 0 = (Nat.totient q : ℂ) := by
  unfold kloostermanSum
  simp [ZMod.card_units_eq_totient]

/-- Additive reciprocity for coprime positive integers `u, v`:
`e(t * u⁻¹ / v) * e(t * v⁻¹ / u) = e(t / (u * v))` where `u⁻¹` is taken in `(ZMod v)ˣ`
and `v⁻¹` is taken in `(ZMod u)ˣ`. -/
theorem crossCuspExp_reciprocity {u v : ℕ} [NeZero u] [NeZero v] (huv : u.Coprime v) (t : ℤ) :
    ZMod.stdAddChar (((t : ZMod v) * (↑(ZMod.unitOfCoprime u huv)⁻¹ : ZMod v))) *
      ZMod.stdAddChar (((t : ZMod u) * (↑(ZMod.unitOfCoprime v huv.symm)⁻¹ : ZMod u))) =
      crossCuspExp ((t : ℝ) / ((u : ℝ) * (v : ℝ))) := by
  set a : ℕ := ((↑(ZMod.unitOfCoprime u huv)⁻¹ : ZMod v)).val
  set b : ℕ := ((↑(ZMod.unitOfCoprime v huv.symm)⁻¹ : ZMod u)).val
  have ha_mod : (u : ZMod v) * (a : ZMod v) = 1 := by
    dsimp only [a]; rw [ZMod.natCast_zmod_val]
    exact_mod_cast Units.mul_inv (ZMod.unitOfCoprime u huv)
  have hb_mod : (v : ZMod u) * (b : ZMod u) = 1 := by
    dsimp only [b]; rw [ZMod.natCast_zmod_val]
    exact_mod_cast Units.mul_inv (ZMod.unitOfCoprime v huv.symm)
  have hdvd_v : (v : ℤ) ∣ ((u : ℤ) * (a : ℤ) + (v : ℤ) * (b : ℤ) - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ha_mod, ZMod.natCast_self, zero_mul, add_zero, sub_self]
  have hdvd_u : (u : ℤ) ∣ ((u : ℤ) * (a : ℤ) + (v : ℤ) * (b : ℤ) - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hb_mod, ZMod.natCast_self, zero_mul, zero_add, sub_self]
  have hdvd_uv : ((u * v : ℕ) : ℤ) ∣ ((u : ℤ) * (a : ℤ) + (v : ℤ) * (b : ℤ) - 1) := by
    have hcopZ : IsCoprime (u : ℤ) (v : ℤ) := huv.isCoprime
    push_cast
    exact hcopZ.mul_dvd hdvd_u hdvd_v
  obtain ⟨k, hk⟩ := hdvd_uv
  have h1 : ((t : ZMod v) * (↑(ZMod.unitOfCoprime u huv)⁻¹ : ZMod v)) = ((t * (a : ℤ) : ℤ) : ZMod v) := by
    push_cast; dsimp only [a]; rw [ZMod.natCast_zmod_val]
  have h2 : ((t : ZMod u) * (↑(ZMod.unitOfCoprime v huv.symm)⁻¹ : ZMod u)) = ((t * (b : ℤ) : ℤ) : ZMod u) := by
    push_cast; dsimp only [b]; rw [ZMod.natCast_zmod_val]
  rw [h1, h2, stdAddChar_intCast_eq_e, stdAddChar_intCast_eq_e, ← crossCuspExp_add_eq]
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (NeZero.pos u)
  have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr (NeZero.pos v)
  have hsum_real : ((t * (a : ℤ) : ℤ) : ℝ) / (v : ℝ) + ((t * (b : ℤ) : ℤ) : ℝ) / (u : ℝ) =
      (t : ℝ) / ((u : ℝ) * (v : ℝ)) + ((t * k : ℤ) : ℝ) := by
    have hkR : (u : ℝ) * (a : ℝ) + (v : ℝ) * (b : ℝ) - 1 = (u : ℝ) * (v : ℝ) * (k : ℝ) := by
      exact_mod_cast hk
    push_cast
    field_simp [hu_pos.ne', hv_pos.ne']
    linear_combination (t : ℝ) * hkR
  rw [hsum_real, crossCuspExp_add_int]

/-- Exponential phase `e(x)` at `1/q`: conjugate equals negation. -/
theorem crossCuspExp_conj (x : ℝ) : starRingEnd ℂ (crossCuspExp x) = crossCuspExp (-x) := by
  unfold crossCuspExp
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, map_mul, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal,
    Complex.ofReal_neg]
  ring

end
end MaynardPascadi.Smooth
