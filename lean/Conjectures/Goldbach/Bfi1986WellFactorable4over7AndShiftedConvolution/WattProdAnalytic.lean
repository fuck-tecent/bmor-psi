import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.WattProdUnfold

/-!
Layer 3 (Extension 1c): 1D analytic, Poisson, reciprocity, and non-stationary phase toolbox
for `WattProdSieve`:
- `prodPsi`: smooth nonnegative bump on `[3/4, 5]` equal to `1` on `[1, 4]`
- `fourier_ck_decay`, `fourier_c4_scaled_decay`, `fourier_inv_c2_compact`
- `poisson_twisted_c2`, `poisson_ap_c2`, `poisson_kloosterman_c2`
- `stdAddChar_reciprocity_signed`
- `prodH`, `prodH_fourier_inv`, `prodH_fourier_decay` (uniform 1D Mellin/Fourier separation)
- `nonstat_ibp_decay` (arbitrary-order 1D non-stationary phase IBP for Range 1)
- `norm_kloostermanSum_zero_le`, `tsum_inv_one_add_pow4_ne_zero`, `sum_gcd_div_Icc_le`.
-/

noncomputable section

namespace Bfi47Spec.Watt

open Finset Filter MeasureTheory Set Real FourierTransform
open scoped ComplexConjugate BigOperators ContDiff Topology

open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
open Bfi47Spec.Exc
open Bfi47Spec.Sparse

private theorem int_sign_cases {r : ℤ} (hr : r ≠ 0) : r.sign = 1 ∨ r.sign = -1 := by
  rcases lt_or_gt_of_ne hr with h | h
  · exact Or.inr (Int.sign_eq_neg_one_of_neg h)
  · exact Or.inl (Int.sign_eq_one_of_pos h)

/-! ### 1. Smooth `q'`-majorant bump `prodPsi` on `[3/4, 5]` -/

def prodPsiBump : ContDiffBump (5 / 2 : ℝ) :=
  ⟨3 / 2, 7 / 4, by norm_num, by norm_num⟩

def prodPsi (x : ℝ) : ℝ := prodPsiBump x

theorem prodPsi_smooth : ContDiff ℝ ∞ prodPsi := prodPsiBump.contDiff

theorem prodPsi_nonneg (x : ℝ) : 0 ≤ prodPsi x := prodPsiBump.nonneg

theorem prodPsi_le_one (x : ℝ) : prodPsi x ≤ 1 := prodPsiBump.le_one

theorem prodPsi_eq_one {x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) 4) : prodPsi x = 1 := by
  refine prodPsiBump.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, Real.dist_eq]
  change |x - 5 / 2| ≤ 3 / 2
  exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem prodPsi_eq_zero {x : ℝ} (hx : x ∉ Set.Icc (3 / 4 : ℝ) 5) : prodPsi x = 0 := by
  refine prodPsiBump.zero_of_le_dist ?_
  rw [Real.dist_eq]
  change 7 / 4 ≤ |x - 5 / 2|
  by_contra hlt; push Not at hlt
  have h := abs_le.mp hlt.le
  exact hx ⟨by linarith [h.1], by linarith [h.2]⟩

theorem prodPsi_deriv_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j ≤ k, ∀ x : ℝ, ‖iteratedDeriv j (fun t => (prodPsi t : ℂ)) x‖ ≤ C := by
  have hsm : ContDiff ℝ ∞ (fun t => (prodPsi t : ℂ)) := Complex.ofRealCLM.contDiff.comp prodPsi_smooth
  have hsupp (j : ℕ) (x : ℝ) (hx : x ∉ Set.Icc (3 / 4 : ℝ) 5) :
      iteratedDeriv j (fun t => (prodPsi t : ℂ)) x = 0 := by
    have hev : (fun t => (prodPsi t : ℂ)) =ᶠ[𝓝 x] 0 := by
      have hopen : IsOpen (Set.Icc (3 / 4 : ℝ) 5)ᶜ := isClosed_Icc.isOpen_compl
      filter_upwards [hopen.mem_nhds hx] with y hy
      simp [prodPsi_eq_zero hy]
    rw [hev.iteratedDeriv_eq]; simp
  have hper (j : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ‖iteratedDeriv j (fun t => (prodPsi t : ℂ)) x‖ ≤ M := by
    have hc : Continuous (iteratedDeriv j (fun t => (prodPsi t : ℂ))) :=
      hsm.continuous_iteratedDeriv j (by simp)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max 0 M, le_max_left _ _, fun x => ?_⟩
    by_cases hx : x ∈ Set.Icc (3 / 4 : ℝ) 5
    · exact (hM x hx).trans (le_max_right _ _)
    · rw [hsupp j x hx, norm_zero]; exact le_max_left _ _
  choose M hMnn hMbd using hper
  refine ⟨1 + ∑ j ∈ Finset.range (k + 1), M j, by
    have : 0 ≤ ∑ j ∈ Finset.range (k + 1), M j := Finset.sum_nonneg fun j _ => hMnn j
    linarith, fun j hj x => ?_⟩
  have hmem : j ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
  have hle : M j ≤ ∑ i ∈ Finset.range (k + 1), M i :=
    Finset.single_le_sum (fun i _ => hMnn i) hmem
  linarith [hMbd j x]

/-! ### 2. Arbitrary-order compactly supported Fourier decay, inversion, and 1D Poisson -/

private theorem fourier_deriv_eq {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContDiff ℝ 1 f) (hsupp : ∀ x ∉ Set.Icc a b, f x = 0) (ξ : ℝ) :
    𝓕 (deriv f) ξ = (2 * ↑Real.pi * Complex.I * (ξ : ℂ)) * 𝓕 f ξ := by
  have hsupp_d : ∀ x ∉ Set.Icc a b, deriv f x = 0 := fun x hx => by
    have hev : f =ᶠ[𝓝 x] 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy; exact hsupp y hy
    rw [hev.deriv_eq]; simp
  set c : ℂ := -(2 * ↑Real.pi * Complex.I * (ξ : ℂ))
  have hF_eq (g : ℝ → ℂ) (hg : ∀ x ∉ Set.Icc a b, g x = 0) :
      𝓕 g ξ = ∫ x in (a - 1)..(b + 1), Complex.exp (c * (x : ℂ)) * g x := by
    rw [Real.fourier_eq', intervalIntegral.integral_of_le (by linarith),
      ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hph : Complex.exp (↑(-2 * Real.pi * (ξ * x)) * Complex.I) * g x = Complex.exp (c * (x : ℂ)) * g x := by
      congr 2; unfold c; push_cast; ring
    dsimp only
    rw [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    by_cases hx : x ∈ Set.Icc (a - 1) (b + 1)
    · rw [Set.indicator_of_mem hx, hph]
    · have hx2 : x ∉ Set.Icc a b := fun h => hx ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [Set.indicator_of_notMem hx, hg x hx2, mul_zero]
  rw [hF_eq (deriv f) hsupp_d, hF_eq f hsupp]
  have hu : ∀ x ∈ Set.uIcc (a - 1) (b + 1),
      HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ))) (c * Complex.exp (c * (x : ℂ))) x := fun x _ => by
    have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
    simpa [mul_comm] using h1.cexp
  have hv : ∀ x ∈ Set.uIcc (a - 1) (b + 1), HasDerivAt f (deriv f x) x := fun x _ =>
    (hf.differentiable one_ne_zero x).hasDerivAt
  have hu' : IntervalIntegrable (fun x : ℝ => c * Complex.exp (c * (x : ℂ))) volume (a - 1) (b + 1) :=
    (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
  have hv' : IntervalIntegrable (deriv f) volume (a - 1) (b + 1) :=
    (hf.continuous_deriv le_rfl).intervalIntegrable _ _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hfa : f (a - 1) = 0 := hsupp (a - 1) (fun h => by linarith [h.1])
  have hfb : f (b + 1) = 0 := hsupp (b + 1) (fun h => by linarith [h.2])
  rw [hfa, hfb, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  rw [hibp]
  have hpull :
      -(∫ x in (a - 1)..(b + 1), c * Complex.exp (c * (x : ℂ)) * f x) =
        (-c) * ∫ x in (a - 1)..(b + 1), Complex.exp (c * (x : ℂ)) * f x := by
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]; ring
  rw [hpull]; unfold c; ring

theorem fourier_iteratedDeriv_eq {a b : ℝ} (hab : a ≤ b) :
    ∀ k : ℕ, ∀ {g : ℝ → ℂ}, ContDiff ℝ k g → (∀ x ∉ Set.Icc a b, g x = 0) → ∀ ξ : ℝ,
      𝓕 (iteratedDeriv k g) ξ = (2 * ↑Real.pi * Complex.I * (ξ : ℂ)) ^ k * 𝓕 g ξ := by
  intro k
  induction k with
  | zero => intro g _ _ ξ; simp [iteratedDeriv_zero]
  | succ n ih =>
    intro g hg hsupp ξ
    rw [iteratedDeriv_succ']
    have hsupp_d : ∀ x ∉ Set.Icc a b, deriv g x = 0 := fun x hx => by
      have hev : g =ᶠ[𝓝 x] 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy; exact hsupp y hy
      rw [hev.deriv_eq]; simp
    have hsm_d : ContDiff ℝ n (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
    have hsm_1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast Nat.succ_pos n)
    rw [ih hsm_d hsupp_d ξ, fourier_deriv_eq hab hsm_1 hsupp ξ, pow_succ]
    ring

/-- General `C^k` Fourier decay for compactly supported functions (`supp f ⊆ [a, b]`). -/
theorem fourier_ck_decay {f : ℝ → ℂ} {a b M₀ Mk : ℝ} {k : ℕ}
    (hab : a ≤ b) (hM₀ : 0 ≤ M₀) (hMk : 0 ≤ Mk)
    (hf : ContDiff ℝ k f) (hsupp : ∀ x ∉ Set.Icc a b, f x = 0)
    (hb0 : ∀ x, ‖f x‖ ≤ M₀) (hbk : ∀ x, ‖iteratedDeriv k f x‖ ≤ Mk) (ξ : ℝ) :
    ‖𝓕 f ξ‖ ≤ (b - a) * M₀ ∧ (2 * Real.pi * |ξ|) ^ k * ‖𝓕 f ξ‖ ≤ (b - a) * Mk := by
  have hL1 (g : ℝ → ℂ) (hg_cont : Continuous g) (hg_supp : ∀ x ∉ Set.Icc a b, g x = 0)
      (M : ℝ) (hM : 0 ≤ M) (hgb : ∀ x, ‖g x‖ ≤ M) : ‖𝓕 g ξ‖ ≤ (b - a) * M := by
    have h1 := VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume (innerₗ ℝ) g ξ
    refine h1.trans ?_
    have heq : (∫ x : ℝ, ‖g x‖) = ∫ x in Set.Icc a b, ‖g x‖ := by
      rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Set.Icc a b
      · rw [Set.indicator_of_mem hx]
      · dsimp only; rw [Set.indicator_of_notMem hx, hg_supp x hx, norm_zero]
    rw [heq]
    have hmono : (∫ x in Set.Icc a b, ‖g x‖) ≤ ∫ _x in Set.Icc a b, M :=
      integral_mono_ae hg_cont.norm.integrableOn_Icc continuousOn_const.integrableOn_Icc
        (Eventually.of_forall hgb)
    refine hmono.trans_eq ?_
    rw [setIntegral_const, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
      smul_eq_mul]
  have hsupp_k : ∀ x ∉ Set.Icc a b, iteratedDeriv k f x = 0 := fun x hx => by
    have hev : f =ᶠ[𝓝 x] 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy; exact hsupp y hy
    rw [hev.iteratedDeriv_eq]; simp
  refine ⟨hL1 f hf.continuous hsupp M₀ hM₀ hb0, ?_⟩
  have heq := congrArg norm (fourier_iteratedDeriv_eq hab k hf hsupp ξ)
  rw [norm_mul, norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs] at heq
  rw [← heq]
  exact hL1 (iteratedDeriv k f) (hf.continuous_iteratedDeriv k le_rfl) hsupp_k Mk hMk hbk

/-- Clean scaled `C^4` Fourier decay: for `supp f ⊆ [a * L, b * L]` (`0 ≤ a ≤ b`, `0 < L`)
with `‖f^(j)‖ ≤ K * L^(-j)` for `j ≤ 4`, `‖𝓕 f ξ‖ ≤ 16 * (b - a) * K * L * (1 + L * |ξ|)⁻¹ ^ 4`. -/
theorem fourier_c4_scaled_decay {f : ℝ → ℂ} {a b L K : ℝ}
    (hab : a ≤ b) (hL : 0 < L) (hK : 0 ≤ K)
    (hf : ContDiff ℝ 4 f) (hsupp : ∀ x ∉ Set.Icc (a * L) (b * L), f x = 0)
    (hb0 : ∀ x, ‖f x‖ ≤ K) (hb4 : ∀ x, ‖iteratedDeriv 4 f x‖ ≤ K * L ^ (-4 : ℤ)) (ξ : ℝ) :
    ‖𝓕 f ξ‖ ≤ 16 * (b - a) * K * L * (1 + L * |ξ|)⁻¹ ^ 4 := by
  obtain ⟨h0, h4⟩ := fourier_ck_decay (k := 4) (mul_le_mul_of_nonneg_right hab hL.le) hK (by positivity)
    hf hsupp hb0 hb4 ξ
  have hba_eq : b * L - a * L = (b - a) * L := by ring
  rw [hba_eq] at h0 h4
  have h1 : (1 + L * |ξ|) ^ 4 ≤ 8 * (1 + (2 * Real.pi * L * |ξ|) ^ 4) := by
    have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hle : L * |ξ| ≤ 2 * Real.pi * L * |ξ| := by
      have : 0 ≤ L * |ξ| := by positivity
      nlinarith
    have hpow : (1 + L * |ξ|) ^ 4 ≤ 8 * (1 + (L * |ξ|) ^ 4) := by
      have hnn : 0 ≤ L * |ξ| := by positivity
      nlinarith [sq_nonneg ((L * |ξ|) ^ 2 - 1), sq_nonneg (L * |ξ| - 1)]
    have hpow2 : (L * |ξ|) ^ 4 ≤ (2 * Real.pi * L * |ξ|) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hle 4
    linarith
  have hcomb : (1 + (2 * Real.pi * L * |ξ|) ^ 4) * ‖𝓕 f ξ‖ ≤ 2 * (b - a) * K * L := by
    have h4' : (2 * Real.pi * L * |ξ|) ^ 4 * ‖𝓕 f ξ‖ ≤ (b - a) * K * L := by
      have hL4 : L ^ (4 : ℕ) * ((2 * Real.pi * |ξ|) ^ 4 * ‖𝓕 f ξ‖) ≤ L ^ (4 : ℕ) * ((b - a) * L * (K * L ^ (-4 : ℤ))) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      have hlhs : L ^ (4 : ℕ) * ((2 * Real.pi * |ξ|) ^ 4 * ‖𝓕 f ξ‖) = (2 * Real.pi * L * |ξ|) ^ 4 * ‖𝓕 f ξ‖ := by
        ring
      have hrhs : L ^ (4 : ℕ) * ((b - a) * L * (K * L ^ (-4 : ℤ))) = (b - a) * K * L := by
        rw [zpow_neg, zpow_ofNat]; field_simp [hL.ne']
      rwa [hlhs, hrhs] at hL4
    linarith
  have h1_pos : 0 < (1 + L * |ξ|) ^ 4 := by positivity
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ h1_pos, mul_comm]
  calc
    (1 + L * |ξ|) ^ 4 * ‖𝓕 f ξ‖ ≤ 8 * (1 + (2 * Real.pi * L * |ξ|) ^ 4) * ‖𝓕 f ξ‖ := by gcongr
    _ = 8 * ((1 + (2 * Real.pi * L * |ξ|) ^ 4) * ‖𝓕 f ξ‖) := by ring
    _ ≤ 8 * (2 * (b - a) * K * L) := by gcongr
    _ = 16 * (b - a) * K * L := by ring

/-- Fourier inversion for any compactly supported `C^2` function. -/
theorem fourier_inv_c2_compact {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContDiff ℝ 2 f) (hsupp : ∀ x ∉ Set.Icc a b, f x = 0) :
    Integrable (𝓕 f) ∧ ∀ x : ℝ, f x = ∫ ξ : ℝ, Complex.exp (2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) * 𝓕 f ξ := by
  have h0_bd : ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ x, ‖f x‖ ≤ M₀ := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuous.continuousOn
    refine ⟨max 0 M, le_max_left _ _, fun x => ?_⟩
    by_cases hx : x ∈ Set.Icc a b
    · exact (hM x hx).trans (le_max_right _ _)
    · rw [hsupp x hx, norm_zero]; exact le_max_left _ _
  have h2_bd : ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ x, ‖iteratedDeriv 2 f x‖ ≤ M₂ := by
    have hc : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv 2 le_rfl
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max 0 M, le_max_left _ _, fun x => ?_⟩
    by_cases hx : x ∈ Set.Icc a b
    · exact (hM x hx).trans (le_max_right _ _)
    · have hev : f =ᶠ[𝓝 x] 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy; exact hsupp y hy
      rw [hev.iteratedDeriv_eq]; simp
  obtain ⟨M₀, hM₀, hb0⟩ := h0_bd
  obtain ⟨M₂, hM₂, hb2⟩ := h2_bd
  have hF_bd (ξ : ℝ) : ‖𝓕 f ξ‖ ≤ ((b - a) * (M₀ + M₂)) * (1 + ξ ^ 2)⁻¹ := by
    obtain ⟨h0, h2⟩ := fourier_ck_decay (k := 2) hab hM₀ hM₂ hf hsupp hb0 hb2 ξ
    have h2pi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by
      have : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      exact one_le_pow₀ this
    have h2' : ξ ^ 2 * ‖𝓕 f ξ‖ ≤ (b - a) * M₂ := by
      calc ξ ^ 2 * ‖𝓕 f ξ‖ = 1 * |ξ| ^ 2 * ‖𝓕 f ξ‖ := by rw [one_mul, sq_abs]
        _ ≤ (2 * Real.pi) ^ 2 * |ξ| ^ 2 * ‖𝓕 f ξ‖ := by gcongr
        _ = (2 * Real.pi * |ξ|) ^ 2 * ‖𝓕 f ξ‖ := by ring
        _ ≤ (b - a) * M₂ := h2
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith
  have hf_int : Integrable f := by
    have heq : f = Set.indicator (Set.Icc a b) f := by
      funext x; by_cases hx : x ∈ Set.Icc a b <;> simp [hx, hsupp]
    rw [heq]; exact hf.continuous.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hF_cont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous continuous_fourierChar (innerSL ℝ).continuous₂ hf_int
  have hF_int : Integrable (𝓕 f) := by
    refine (integrable_inv_one_add_sq.const_mul ((b - a) * (M₀ + M₂))).mono' hF_cont.aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    simpa [mul_comm] using hF_bd ξ
  refine ⟨hF_int, fun x => ?_⟩
  have hinv := congrFun (hf.continuous.fourierInv_fourier_eq hf_int hF_int) x
  rw [← hinv, Real.fourierInv_eq']
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  have he : ((2 * Real.pi * (x * ξ) : ℝ) : ℂ) * Complex.I =
      2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ) := by push_cast; ring
  rw [he]

/-- Shifted lattice Poisson summation for any compactly supported `C^2` function. -/
theorem poisson_shifted_c2 {f : ℝ → ℂ} {a b L : ℝ} (hab : a ≤ b) (hL : 0 < L)
    (hf : ContDiff ℝ 2 f) (hsupp : ∀ x ∉ Set.Icc a b, f x = 0) (x : ℝ) :
    (∑' n : ℤ, f (x + L * (n : ℝ))) =
      ∑' m : ℤ, ((L⁻¹ : ℝ) : ℂ) * 𝓕 f ((m : ℝ) / L) *
        Complex.exp (2 * ↑Real.pi * Complex.I * (((m : ℝ) * (x / L) : ℝ) : ℂ)) := by
  let g : ℝ → ℂ := fun u => f (L * u)
  have hg_sm : ContDiff ℝ 2 g := hf.comp (contDiff_const.mul contDiff_id)
  have hg_supp : ∀ u ∉ Set.Icc (a / L) (b / L), g u = 0 := fun u hu =>
    hsupp (L * u) fun hm => hu ⟨(div_le_iff₀ hL).mpr (by linarith [hm.1]), (le_div_iff₀ hL).mpr (by linarith [hm.2])⟩
  have hg_decay : g =O[cocompact ℝ] fun u => |u| ^ (-(2 : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨0, ?_⟩
    filter_upwards [Filter.mem_cocompact.mpr ⟨Set.Icc (a / L) (b / L), isCompact_Icc, Set.Subset.rfl⟩] with u hu
    rw [hg_supp u hu, norm_zero, zero_mul]
  have hFg_eq (m : ℤ) : 𝓕 g (m : ℝ) = ((L⁻¹ : ℝ) : ℂ) * 𝓕 f ((m : ℝ) / L) :=
    fourier_comp_mul_pos f hL (m : ℝ)
  have hFg_summ : Summable (fun m : ℤ => 𝓕 g (m : ℝ)) := by
    obtain ⟨M₀, hM₀, hb0⟩ : ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ u, ‖g u‖ ≤ M₀ := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_sm.continuous.continuousOn
      refine ⟨max 0 M, le_max_left _ _, fun u => ?_⟩
      by_cases hu : u ∈ Set.Icc (a / L) (b / L)
      · exact (hM u hu).trans (le_max_right _ _)
      · rw [hg_supp u hu, norm_zero]; exact le_max_left _ _
    obtain ⟨M₂, hM₂, hb2⟩ : ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ u, ‖iteratedDeriv 2 g u‖ ≤ M₂ := by
      have hc := hg_sm.continuous_iteratedDeriv 2 le_rfl
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
      refine ⟨max 0 M, le_max_left _ _, fun u => ?_⟩
      by_cases hu : u ∈ Set.Icc (a / L) (b / L)
      · exact (hM u hu).trans (le_max_right _ _)
      · have hev : g =ᶠ[𝓝 u] 0 := by
          filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hu] with y hy; exact hg_supp y hy
        rw [hev.iteratedDeriv_eq]; simp
    have hbd (m : ℤ) : ‖𝓕 g (m : ℝ)‖ ≤ ((b / L - a / L) * (M₀ + M₂)) * (1 + (m : ℝ) ^ 2)⁻¹ := by
      obtain ⟨h0, h2⟩ := fourier_ck_decay (k := 2) (div_le_div_of_nonneg_right hab hL.le) hM₀ hM₂ hg_sm hg_supp hb0 hb2 (m : ℝ)
      have h2pi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := one_le_pow₀ (by linarith [Real.pi_gt_three])
      have h2' : (m : ℝ) ^ 2 * ‖𝓕 g (m : ℝ)‖ ≤ (b / L - a / L) * M₂ := by
        calc (m : ℝ) ^ 2 * ‖𝓕 g (m : ℝ)‖ = 1 * |(m : ℝ)| ^ 2 * ‖𝓕 g (m : ℝ)‖ := by rw [one_mul, sq_abs]
          _ ≤ (2 * Real.pi) ^ 2 * |(m : ℝ)| ^ 2 * ‖𝓕 g (m : ℝ)‖ := by gcongr
          _ = (2 * Real.pi * |(m : ℝ)|) ^ 2 * ‖𝓕 g (m : ℝ)‖ := by ring
          _ ≤ (b / L - a / L) * M₂ := h2
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
    have hs_inv : Summable (fun m : ℤ => (1 + (m : ℝ) ^ 2)⁻¹) := by
      have hs : Summable (fun m : ℤ => |(m : ℝ)| ^ (-(2 : ℝ))) :=
        Real.summable_abs_int_rpow (show (1 : ℝ) < 2 by norm_num)
      have h0 : Summable (fun m : ℤ => if m = 0 then (1 : ℝ) else 0) :=
        summable_of_ne_finset_zero (s := {0}) (fun m hm => ite_eq_right (Finset.notMem_singleton.mp hm))
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) (hs.add h0)
      by_cases hm : m = 0
      · subst hm; simp
      · have hle : (1 + (m : ℝ) ^ 2)⁻¹ ≤ |(m : ℝ)| ^ (-(2 : ℝ)) := by
          rw [Real.rpow_neg (abs_nonneg _), Real.rpow_two, sq_abs]
          exact inv_anti₀ (by positivity) (by linarith)
        have hnn : 0 ≤ (if m = 0 then (1 : ℝ) else 0) := by rw [ite_eq_right hm]
        linarith
    exact Summable.of_norm_bounded (hs_inv.mul_left _) hbd
  have hp := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hg_sm.continuous
    (show (1 : ℝ) < 2 by norm_num) hg_decay hFg_summ (x / L)
  have hlhs (n : ℤ) : g (x / L + (n : ℝ)) = f (x + L * (n : ℝ)) := by
    unfold g; rw [mul_add, mul_div_cancel₀ x hL.ne']
  simp_rw [hlhs] at hp
  rw [hp]
  refine tsum_congr fun m => ?_
  rw [hFg_eq m, fourier_coe_apply]
  have he : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((x / L : ℝ) : ℂ) / ((1 : ℝ) : ℂ) =
      2 * ↑Real.pi * Complex.I * (((m : ℝ) * (x / L) : ℝ) : ℂ) := by
    push_cast; ring
  rw [he]

/-- Twisted 1D Poisson summation mod `R` for compactly supported `C^2` functions on `[A, B]` (`0 < A ≤ B`). -/
theorem poisson_twisted_c2 {f : ℝ → ℂ} {A B : ℝ} {R : ℕ} [NeZero R]
    (hA : 0 < A) (hAB : A ≤ B) (hf : ContDiff ℝ 2 f) (hsupp : ∀ x ∉ Set.Icc A B, f x = 0) (a : ℤ) :
    (∑ m ∈ Finset.Icc 1 ⌊B⌋₊, f (m : ℝ) * ZMod.stdAddChar (((a * (m : ℤ) : ℤ) : ZMod R))) =
      ∑' k : ℤ, 𝓕 f (((k * (R : ℤ) - a : ℤ) : ℝ) / (R : ℝ)) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast NeZero.pos R
  let g : ℝ → ℂ := fun x => f x * Complex.exp (2 * ↑Real.pi * Complex.I * (((a : ℝ) / (R : ℝ) : ℝ) : ℂ) * (x : ℂ))
  have hg_sm : ContDiff ℝ 2 g :=
    hf.mul (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))
  have hg_supp : ∀ x ∉ Set.Icc A B, g x = 0 := fun x hx => by unfold g; rw [hsupp x hx, zero_mul]
  have hp := poisson_shifted_c2 hAB zero_lt_one hg_sm hg_supp 0
  have hlhs_eq :
      (∑' n : ℤ, g (0 + 1 * (n : ℝ))) =
        ∑ m ∈ Finset.Icc 1 ⌊B⌋₊, f (m : ℝ) * ZMod.stdAddChar (((a * (m : ℤ) : ℤ) : ZMod R)) := by
    let FinZ : Finset ℤ := (Finset.Icc 1 ⌊B⌋₊).map ⟨Int.ofNat, Int.ofNat_injective⟩
    rw [tsum_eq_sum (s := FinZ)]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [zero_add, one_mul, Function.Embedding.coeFn_mk, Int.ofNat_eq_natCast, Int.cast_natCast, g]
      congr 1
      rw [ZMod.stdAddChar_coe]
      congr 1; push_cast; field_simp [hR_pos.ne']
    · intro n hn
      simp only [zero_add, one_mul]
      refine hg_supp (n : ℝ) fun hmem => hn ?_
      have hn_pos : 0 < n := by
        have : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hA hmem.1
        exact_mod_cast this
      have hn_le : n.toNat ≤ ⌊B⌋₊ := by
        refine Nat.le_floor ?_
        have hcast : (n.toNat : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn_pos.le
        linarith [hmem.2]
      refine Finset.mem_map.mpr ⟨n.toNat, Finset.mem_Icc.mpr ⟨by omega, hn_le⟩, ?_⟩
      simp only [Function.Embedding.coeFn_mk, Int.ofNat_eq_natCast, Int.toNat_of_nonneg hn_pos.le]
  rw [← hlhs_eq, hp]
  refine tsum_congr fun k => ?_
  simp only [inv_one, Complex.ofReal_one, one_mul, div_one, mul_zero, Complex.ofReal_zero,
    Complex.exp_zero, mul_one]
  rw [Real.fourier_eq', Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only [g]
  rw [smul_eq_mul, smul_eq_mul, RCLike.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
  have he :
      ↑(-2 * Real.pi * ((k : ℝ) * x)) * Complex.I +
          2 * ↑Real.pi * Complex.I * ↑((a : ℝ) / (R : ℝ)) * (x : ℂ) =
        ↑(-2 * Real.pi * ((((k * (R : ℤ) - a : ℤ) : ℝ) / (R : ℝ)) * x)) * Complex.I := by
    have hR_C : (R : ℂ) ≠ 0 := by exact_mod_cast hR_pos.ne'
    push_cast; field_simp [hR_C]; ring
  rw [he]; ring

/-- Arithmetic-progression 1D Poisson summation mod `R` (`t ≡ u (mod R)`). -/
theorem poisson_ap_c2 {f : ℝ → ℂ} {A B : ℝ} {R : ℕ} [NeZero R]
    (hA : 0 < A) (hAB : A ≤ B) (hf : ContDiff ℝ 2 f) (hsupp : ∀ x ∉ Set.Icc A B, f x = 0)
    (u : ZMod R) :
    (∑ t ∈ (Finset.Icc 1 ⌊B⌋₊).filter (fun t : ℕ => (t : ZMod R) = u), f (t : ℝ)) =
      ∑' l : ℤ, ((R : ℝ)⁻¹ : ℂ) * ZMod.stdAddChar ((l : ZMod R) * u) * 𝓕 f ((l : ℝ) / (R : ℝ)) := by
  have hR_pos : 0 < R := NeZero.pos R
  have hR_R : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_pos
  have hp := poisson_shifted_c2 hAB hR_R hf hsupp (u.val : ℝ)
  have hlhs_eq :
      (∑' n : ℤ, f ((u.val : ℝ) + (R : ℝ) * (n : ℝ))) =
        ∑ t ∈ (Finset.Icc 1 ⌊B⌋₊).filter (fun t : ℕ => (t : ZMod R) = u), f (t : ℝ) := by
    let FinN : Finset ℤ := ((Finset.Icc 1 ⌊B⌋₊).filter (fun t : ℕ => (t : ZMod R) = u)).image
      (fun t : ℕ => (((t : ℤ) - (u.val : ℤ)) / (R : ℤ)))
    rw [tsum_eq_sum (s := FinN)]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun t ht => ?_
        have htu : (t : ZMod R) = u := (Finset.mem_filter.mp ht).2
        have hdvd : (R : ℤ) ∣ ((t : ℤ) - (u.val : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast; rw [htu, ZMod.natCast_zmod_val, sub_self]
        have hmul : (R : ℤ) * (((t : ℤ) - (u.val : ℤ)) / (R : ℤ)) = (t : ℤ) - (u.val : ℤ) :=
          Int.mul_ediv_cancel' hdvd
        have hcast : (u.val : ℝ) + (R : ℝ) * ((((t : ℤ) - (u.val : ℤ)) / (R : ℤ) : ℤ) : ℝ) = (t : ℝ) := by
          have := congrArg (fun z : ℤ => (z : ℝ)) hmul
          push_cast at this; linarith
        rw [hcast]
      · intro t₁ ht₁ t₂ ht₂ heq
        have hd1 : (R : ℤ) ∣ ((t₁ : ℤ) - (u.val : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
          rw [(Finset.mem_filter.mp ht₁).2, ZMod.natCast_zmod_val, sub_self]
        have hd2 : (R : ℤ) ∣ ((t₂ : ℤ) - (u.val : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
          rw [(Finset.mem_filter.mp ht₂).2, ZMod.natCast_zmod_val, sub_self]
        have h1 := Int.mul_ediv_cancel' hd1
        have h2 := Int.mul_ediv_cancel' hd2
        dsimp only at heq
        rw [heq] at h1; omega
    · intro n hn
      refine hsupp _ fun hmem => hn ?_
      set z : ℤ := (u.val : ℤ) + (R : ℤ) * n
      have hz_real : (z : ℝ) = (u.val : ℝ) + (R : ℝ) * (n : ℝ) := by unfold z; push_cast; rfl
      have hz_pos : 0 < z := by
        have : (0 : ℝ) < (z : ℝ) := by rw [hz_real]; exact lt_of_lt_of_le hA hmem.1
        exact_mod_cast this
      have hz_le : z.toNat ≤ ⌊B⌋₊ := by
        refine Nat.le_floor ?_
        have hcast : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz_pos.le
        rw [hcast, hz_real]; exact hmem.2
      have hz_mod : (z.toNat : ZMod R) = u := by
        have hcast : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz_pos.le
        have h1 : ((z.toNat : ℕ) : ZMod R) = (z : ZMod R) := by rw [← hcast]; push_cast; rfl
        rw [h1]; unfold z; push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero]
      have hz_toNat_pos : 1 ≤ z.toNat := by
        have hcast : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz_pos.le
        omega
      refine Finset.mem_image.mpr ⟨z.toNat, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hz_toNat_pos, hz_le⟩, hz_mod⟩, ?_⟩
      have hcast : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz_pos.le
      rw [hcast]; unfold z
      rw [add_sub_cancel_left, Int.mul_ediv_cancel_left _ (by exact_mod_cast hR_pos.ne')]
  rw [← hlhs_eq, hp]
  refine tsum_congr fun l => ?_
  have hch : Complex.exp (2 * ↑Real.pi * Complex.I * (((l : ℝ) * ((u.val : ℝ) / (R : ℝ)) : ℝ) : ℂ)) =
      ZMod.stdAddChar ((l : ZMod R) * u) := by
    have harg : (l : ZMod R) * u = ((l * (u.val : ℤ) : ℤ) : ZMod R) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [harg, ZMod.stdAddChar_coe]
    congr 1; push_cast; field_simp [hR_R.ne']
  rw [hch, Complex.ofReal_inv]; ring

/-- Coprime-variable Poisson summation directly producing `kloostermanSum R l A`! -/
theorem poisson_kloosterman_c2 {f : ℝ → ℂ} {A B : ℝ} {R : ℕ} [NeZero R]
    (hA : 0 < A) (hAB : A ≤ B) (hf : ContDiff ℝ 2 f) (hsupp : ∀ x ∉ Set.Icc A B, f x = 0)
    (a : ZMod R) :
    (∑ t ∈ (Finset.Icc 1 ⌊B⌋₊).filter (fun t => t.Coprime R),
        f (t : ℝ) * ZMod.stdAddChar (a * (t : ZMod R)⁻¹)) =
      ∑' l : ℤ, ((R : ℝ)⁻¹ : ℂ) * 𝓕 f ((l : ℝ) / (R : ℝ)) * kloostermanSum R (l : ZMod R) a := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast NeZero.pos R
  have hpart :
      (∑ t ∈ (Finset.Icc 1 ⌊B⌋₊).filter (fun t => t.Coprime R),
          f (t : ℝ) * ZMod.stdAddChar (a * (t : ZMod R)⁻¹)) =
      ∑ u : (ZMod R)ˣ, ZMod.stdAddChar (a * (↑u⁻¹ : ZMod R)) *
        ∑ t ∈ (Finset.Icc 1 ⌊B⌋₊).filter (fun t : ℕ => (t : ZMod R) = (u : ZMod R)), f (t : ℝ) := by
    simp_rw [Finset.mul_sum]
    have hswap :
        (∑ u : (ZMod R)ˣ, ∑ t ∈ (Finset.Icc 1 ⌊B⌋₊).filter (fun t : ℕ => (t : ZMod R) = (u : ZMod R)),
            ZMod.stdAddChar (a * (↑u⁻¹ : ZMod R)) * f (t : ℝ)) =
        ∑ t ∈ Finset.Icc 1 ⌊B⌋₊, ∑ u : (ZMod R)ˣ,
            if (t : ZMod R) = (u : ZMod R) then ZMod.stdAddChar (a * (↑u⁻¹ : ZMod R)) * f (t : ℝ) else 0 := by
      simp_rw [Finset.sum_filter]; exact Finset.sum_comm
    rw [hswap, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hcop : t.Coprime R
    · rw [ite_eq_left hcop]
      let u₀ : (ZMod R)ˣ := ZMod.unitOfCoprime t hcop
      have hu₀ : (u₀ : ZMod R) = (t : ZMod R) := ZMod.coe_unitOfCoprime t hcop
      rw [Finset.sum_eq_single u₀]
      · rw [ite_eq_left hu₀.symm]
        have hinv : (t : ZMod R)⁻¹ = (↑u₀⁻¹ : ZMod R) := by
          rw [← hu₀, ZMod.inv_coe_unit]
        rw [hinv, mul_comm]
      · intro u _ hne
        rw [ite_eq_right fun h => hne (Units.ext (h.symm.trans hu₀.symm))]
      · intro h; exact absurd (Finset.mem_univ u₀) h
    · rw [ite_eq_right hcop]
      symm
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [ite_eq_right fun h => hcop ?_]
      have hu : IsUnit (t : ZMod R) := h ▸ u.isUnit
      exact (ZMod.isUnit_iff_coprime t R).mp hu
  rw [hpart]
  -- Check summability of each `u`-term so we can swap finite `∑ u` with `∑' l`.
  have hF_summ : Summable (fun l : ℤ => ‖((R : ℝ)⁻¹ : ℂ) * 𝓕 f ((l : ℝ) / (R : ℝ))‖) := by
    obtain ⟨M₀, hM₀, hb0⟩ : ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ x, ‖f x‖ ≤ M₀ := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuous.continuousOn
      refine ⟨max 0 M, le_max_left _ _, fun x => ?_⟩
      by_cases hx : x ∈ Set.Icc A B
      · exact (hM x hx).trans (le_max_right _ _)
      · rw [hsupp x hx, norm_zero]; exact le_max_left _ _
    obtain ⟨M₂, hM₂, hb2⟩ : ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ x, ‖iteratedDeriv 2 f x‖ ≤ M₂ := by
      have hc := hf.continuous_iteratedDeriv 2 le_rfl
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
      refine ⟨max 0 M, le_max_left _ _, fun x => ?_⟩
      by_cases hx : x ∈ Set.Icc A B
      · exact (hM x hx).trans (le_max_right _ _)
      · have hev : f =ᶠ[𝓝 x] 0 := by
          filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy; exact hsupp y hy
        rw [hev.iteratedDeriv_eq]; simp
    have hbd (l : ℤ) : ‖((R : ℝ)⁻¹ : ℂ) * 𝓕 f ((l : ℝ) / (R : ℝ))‖ ≤
        ((R : ℝ)⁻¹ * (B - A) * (M₀ + M₂ * (R : ℝ) ^ 2)) * (1 + (l : ℝ) ^ 2)⁻¹ := by
      obtain ⟨h0, h2⟩ := fourier_ck_decay (k := 2) hAB hM₀ hM₂ hf hsupp hb0 hb2 ((l : ℝ) / (R : ℝ))
      have h2pi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := one_le_pow₀ (by linarith [Real.pi_gt_three])
      have h2' : (l : ℝ) ^ 2 * ‖𝓕 f ((l : ℝ) / (R : ℝ))‖ ≤ (B - A) * M₂ * (R : ℝ) ^ 2 := by
        have habs : |(l : ℝ) / (R : ℝ)| = |(l : ℝ)| / (R : ℝ) := by rw [abs_div, abs_of_pos hR_pos]
        rw [habs] at h2
        have hmul := mul_le_mul_of_nonneg_right h2 (sq_nonneg (R : ℝ))
        have hrhs : (B - A) * M₂ * (R : ℝ) ^ 2 = (B - A) * M₂ * (R : ℝ) ^ 2 := rfl
        have hlhs : (2 * Real.pi * (|(l : ℝ)| / (R : ℝ))) ^ 2 * ‖𝓕 f ((l : ℝ) / (R : ℝ))‖ * (R : ℝ) ^ 2 =
            (2 * Real.pi) ^ 2 * (l : ℝ) ^ 2 * ‖𝓕 f ((l : ℝ) / (R : ℝ))‖ := by
          rw [mul_pow, div_pow, sq_abs]; field_simp [hR_pos.ne']
        rw [hlhs] at hmul
        calc (l : ℝ) ^ 2 * ‖𝓕 f ((l : ℝ) / (R : ℝ))‖
            = 1 * (l : ℝ) ^ 2 * ‖𝓕 f ((l : ℝ) / (R : ℝ))‖ := by ring
          _ ≤ (2 * Real.pi) ^ 2 * (l : ℝ) ^ 2 * ‖𝓕 f ((l : ℝ) / (R : ℝ))‖ := by gcongr
          _ ≤ (B - A) * M₂ * (R : ℝ) ^ 2 := hmul
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
        ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have hcomb : (1 + (l : ℝ) ^ 2) * ‖𝓕 f ((l : ℝ) / (R : ℝ))‖ ≤ (B - A) * (M₀ + M₂ * (R : ℝ) ^ 2) := by
        linarith
      calc (R : ℝ)⁻¹ * ‖𝓕 f ((l : ℝ) / (R : ℝ))‖ * (1 + (l : ℝ) ^ 2)
          = (R : ℝ)⁻¹ * ((1 + (l : ℝ) ^ 2) * ‖𝓕 f ((l : ℝ) / (R : ℝ))‖) := by ring
        _ ≤ (R : ℝ)⁻¹ * ((B - A) * (M₀ + M₂ * (R : ℝ) ^ 2)) := by gcongr
        _ = (R : ℝ)⁻¹ * (B - A) * (M₀ + M₂ * (R : ℝ) ^ 2) := by ring
    have hs_inv : Summable (fun l : ℤ => (1 + (l : ℝ) ^ 2)⁻¹) := by
      have hs : Summable (fun m : ℤ => |(m : ℝ)| ^ (-(2 : ℝ))) :=
        Real.summable_abs_int_rpow (show (1 : ℝ) < 2 by norm_num)
      have h0 : Summable (fun m : ℤ => if m = 0 then (1 : ℝ) else 0) :=
        summable_of_ne_finset_zero (s := {0}) (fun m hm => ite_eq_right (Finset.notMem_singleton.mp hm))
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) (hs.add h0)
      by_cases hm : m = 0
      · subst hm; simp
      · have hle : (1 + (m : ℝ) ^ 2)⁻¹ ≤ |(m : ℝ)| ^ (-(2 : ℝ)) := by
          rw [Real.rpow_neg (abs_nonneg _), Real.rpow_two, sq_abs]
          exact inv_anti₀ (by positivity) (by linarith)
        have hnn : 0 ≤ (if m = 0 then (1 : ℝ) else 0) := by rw [ite_eq_right hm]
        linarith
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd (hs_inv.mul_left _)
  have hrew (u : (ZMod R)ˣ) :
      ZMod.stdAddChar (a * (↑u⁻¹ : ZMod R)) *
        ∑ t ∈ (Finset.Icc 1 ⌊B⌋₊).filter (fun t : ℕ => (t : ZMod R) = (u : ZMod R)), f (t : ℝ) =
      ∑' l : ℤ, ((R : ℝ)⁻¹ : ℂ) * 𝓕 f ((l : ℝ) / (R : ℝ)) *
        ZMod.stdAddChar ((l : ZMod R) * (u : ZMod R) + a * (↑u⁻¹ : ZMod R)) := by
    rw [poisson_ap_c2 hA hAB hf hsupp (u : ZMod R), ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    rw [AddChar.map_add_eq_mul]; ring
  simp_rw [hrew]
  rw [← Summable.tsum_finsetSum]
  · refine tsum_congr fun l => ?_
    rw [kloostermanSum, Finset.mul_sum]
  · intro u _
    refine Summable.of_norm ?_
    refine hF_summ.congr fun l => ?_
    have hch : ‖ZMod.stdAddChar ((l : ZMod R) * (u : ZMod R) + a * (↑u⁻¹ : ZMod R))‖ = 1 :=
      (ZMod.toCircle _).norm_coe
    rw [norm_mul, norm_mul, norm_mul, hch, mul_one]

/-! ### 3. Signed Modular Reciprocity -/

theorem stdAddChar_reciprocity_signed {Q_mod : ℕ} [NeZero Q_mod] {r : ℤ}
    (hr : r ≠ 0) (hcop : Q_mod.Coprime r.natAbs) (m : ℤ) :
    have : NeZero r.natAbs := ⟨Int.natAbs_ne_zero.mpr hr⟩
    ZMod.stdAddChar ((m : ZMod Q_mod) * (r : ZMod Q_mod)⁻¹) =
      ZMod.stdAddChar (((-(m * r.sign) : ℤ) : ZMod r.natAbs) * (Q_mod : ZMod r.natAbs)⁻¹) *
        Complex.exp (2 * ↑Real.pi * Complex.I * ((m : ℝ) / ((r : ℝ) * (Q_mod : ℝ)))) := by
  dsimp only
  let R := r.natAbs
  have hR_pos : 0 < R := Int.natAbs_pos.mpr hr
  have : NeZero R := ⟨hR_pos.ne'⟩
  have hQ_pos : 0 < Q_mod := NeZero.pos Q_mod
  have hR_R : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_pos
  have hQ_R : (0 : ℝ) < (Q_mod : ℝ) := by exact_mod_cast hQ_pos
  let u_Q : (ZMod Q_mod)ˣ := ZMod.unitOfCoprime R hcop.symm
  let u_R : (ZMod R)ˣ := ZMod.unitOfCoprime Q_mod hcop
  let x : ℕ := (↑u_Q⁻¹ : ZMod Q_mod).val
  let y : ℕ := (↑u_R⁻¹ : ZMod R).val
  have hx_cong : (R : ℤ) * (x : ℤ) ≡ 1 [ZMOD (Q_mod : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    have h1 : (R : ZMod Q_mod) = (u_Q : ZMod Q_mod) := (ZMod.coe_unitOfCoprime R hcop.symm).symm
    have h2 : (x : ZMod Q_mod) = (↑u_Q⁻¹ : ZMod Q_mod) := ZMod.natCast_zmod_val _
    rw [h1, h2]; exact u_Q.val_inv
  have hy_cong : (Q_mod : ℤ) * (y : ℤ) ≡ 1 [ZMOD (R : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    have h1 : (Q_mod : ZMod R) = (u_R : ZMod R) := (ZMod.coe_unitOfCoprime Q_mod hcop).symm
    have h2 : (y : ZMod R) = (↑u_R⁻¹ : ZMod R) := ZMod.natCast_zmod_val _
    rw [h1, h2]; exact u_R.val_inv
  have hdvd_Q : (Q_mod : ℤ) ∣ ((R : ℤ) * (x : ℤ) + (Q_mod : ℤ) * (y : ℤ) - 1) := by
    have h1 : (Q_mod : ℤ) ∣ ((R : ℤ) * (x : ℤ) - 1) := Int.ModEq.dvd hx_cong.symm
    have h2 : (Q_mod : ℤ) ∣ (Q_mod : ℤ) * (y : ℤ) := dvd_mul_right _ _
    have := dvd_add h1 h2
    rwa [show (R : ℤ) * (x : ℤ) - 1 + (Q_mod : ℤ) * (y : ℤ) =
        (R : ℤ) * (x : ℤ) + (Q_mod : ℤ) * (y : ℤ) - 1 by ring] at this
  have hdvd_R : (R : ℤ) ∣ ((R : ℤ) * (x : ℤ) + (Q_mod : ℤ) * (y : ℤ) - 1) := by
    have h1 : (R : ℤ) ∣ ((Q_mod : ℤ) * (y : ℤ) - 1) := Int.ModEq.dvd hy_cong.symm
    have h2 : (R : ℤ) ∣ (R : ℤ) * (x : ℤ) := dvd_mul_right _ _
    have := dvd_add h2 h1
    rwa [show (R : ℤ) * (x : ℤ) + ((Q_mod : ℤ) * (y : ℤ) - 1) =
        (R : ℤ) * (x : ℤ) + (Q_mod : ℤ) * (y : ℤ) - 1 by ring] at this
  obtain ⟨k, hk⟩ := hcop.isCoprime.mul_dvd hdvd_Q hdvd_R
  have hr_eq : r = r.sign * (R : ℤ) := (Int.sign_mul_natAbs r).symm
  have hs_sq : r.sign * r.sign = 1 := by
    rcases int_sign_cases hr with h | h <;> rw [h] <;> decide
  have hs_real : (r : ℝ) = (r.sign : ℝ) * (R : ℝ) := by exact_mod_cast hr_eq
  have hs_inv_Q : (r : ZMod Q_mod)⁻¹ = (r.sign : ZMod Q_mod) * (x : ZMod Q_mod) := by
    have hx_eq : (↑u_Q⁻¹ : ZMod Q_mod) = (x : ZMod Q_mod) := (ZMod.natCast_zmod_val _).symm
    rcases int_sign_cases hr with hs | hs
    · have hrQ : (r : ZMod Q_mod) = (u_Q : ZMod Q_mod) := by
        conv_lhs => rw [hr_eq, hs, one_mul]
        rw [Int.cast_natCast, ZMod.coe_unitOfCoprime]
      rw [hrQ, ZMod.inv_coe_unit, hx_eq, hs, Int.cast_one, one_mul]
    · have hrQ : (r : ZMod Q_mod) = ((-u_Q : (ZMod Q_mod)ˣ) : ZMod Q_mod) := by
        conv_lhs => rw [hr_eq, hs]
        rw [Int.cast_mul, Int.cast_neg, Int.cast_one, Int.cast_natCast, Units.val_neg, ZMod.coe_unitOfCoprime]
        ring
      rw [hrQ, ZMod.inv_coe_unit, inv_neg, Units.val_neg, hx_eq, hs, Int.cast_neg, Int.cast_one, neg_one_mul]
  have hQ_inv_R : (Q_mod : ZMod R)⁻¹ = (y : ZMod R) := by
    have h1 : (Q_mod : ZMod R) = (u_R : ZMod R) := (ZMod.coe_unitOfCoprime Q_mod hcop).symm
    rw [h1, ZMod.inv_coe_unit]; exact (ZMod.natCast_zmod_val _).symm
  rw [hs_inv_Q, hQ_inv_R]
  have harg1 : (m : ZMod Q_mod) * ((r.sign : ZMod Q_mod) * (x : ZMod Q_mod)) =
      ((m * r.sign * (x : ℤ) : ℤ) : ZMod Q_mod) := by push_cast; ring
  have harg2 : ((-(m * r.sign) : ℤ) : ZMod R) * (y : ZMod R) =
      ((-(m * r.sign) * (y : ℤ) : ℤ) : ZMod R) := by push_cast; ring
  rw [harg1, harg2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ← Complex.exp_add]
  have hk_real : (R : ℝ) * (x : ℝ) + (Q_mod : ℝ) * (y : ℝ) - 1 = (Q_mod : ℝ) * (R : ℝ) * (k : ℝ) := by
    change (R : ℤ) * (x : ℤ) + (Q_mod : ℤ) * (y : ℤ) - 1 = (Q_mod : ℤ) * (R : ℤ) * k at hk
    have := congrArg (fun z : ℤ => (z : ℝ)) hk
    push_cast at this; linarith
  have hdiff :
      ((m * r.sign * (x : ℤ) : ℤ) : ℝ) / (Q_mod : ℝ) =
        ((-(m * r.sign) * (y : ℤ) : ℤ) : ℝ) / (R : ℝ) + (m : ℝ) / ((r : ℝ) * (Q_mod : ℝ)) +
          ((m * r.sign * k : ℤ) : ℝ) := by
    have hs_ne : (r.sign : ℝ) ≠ 0 := by
      rcases int_sign_cases hr with h | h <;> simp [h]
    have hs_sq_R : (r.sign : ℝ) * (r.sign : ℝ) = 1 := by exact_mod_cast hs_sq
    rw [hs_real]; push_cast
    field_simp [hQ_R.ne', hR_R.ne', hs_ne]
    linear_combination (m : ℝ) * (r.sign : ℝ) ^ 2 * hk_real + (m : ℝ) * hs_sq_R
  have hexp_eq :
      2 * ↑Real.pi * Complex.I * (((m * r.sign * (x : ℤ) : ℤ) : ℂ)) / (Q_mod : ℂ) =
        (2 * ↑Real.pi * Complex.I * (((-(m * r.sign) * (y : ℤ) : ℤ) : ℂ)) / (R : ℂ) +
          2 * ↑Real.pi * Complex.I * ((m : ℝ) / ((r : ℝ) * (Q_mod : ℝ)))) +
        ((m * r.sign * k : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    have hc := congrArg (fun t : ℝ => (2 * ↑Real.pi * Complex.I : ℂ) * (t : ℂ)) hdiff
    simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_natCast,
      mul_add, ← mul_div_assoc] at hc
    rw [hc]; congr 1
    · congr 1; push_cast; ring
    · push_cast; ring
  rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-! ### 4. Uniform 1D Fourier/Mellin separation of `prodH s₀ β₀` -/

/-- The smooth Mellin/Fourier kernel `s ↦ hat(s + s₀) * exp(2 π I β₀ e^s)`. -/
def prodH (s₀ β₀ s : ℝ) : ℂ :=
  (R15Spec.hat (s + s₀) : ℂ) * Complex.exp (2 * ↑Real.pi * Complex.I * (β₀ : ℂ) * (Real.exp s : ℂ))

private theorem iteratedDeriv_cexp_exp_bound :
    ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ β₀ : ℝ, |β₀| ≤ 2500 * Real.exp 24 →
      ∀ s ∈ Set.Icc (-45 : ℝ) 45,
        ‖iteratedDeriv k (fun t => Complex.exp (2 * ↑Real.pi * Complex.I * (β₀ : ℂ) * (Real.exp t : ℂ))) s‖ ≤ C := by
  -- Stronger induction: `iteratedDeriv k f t = P_k(β₀ * e^t) * f t` for an explicit degree-`k` polynomial!
  suffices hpoly : ∀ k : ℕ, ∃ (P : Polynomial ℂ), ∀ (β₀ : ℝ) (t : ℝ),
      iteratedDeriv k (fun s => Complex.exp (2 * ↑Real.pi * Complex.I * (β₀ : ℂ) * (Real.exp s : ℂ))) t =
        P.eval ((β₀ : ℂ) * (Real.exp t : ℂ)) *
          Complex.exp (2 * ↑Real.pi * Complex.I * (β₀ : ℂ) * (Real.exp t : ℂ)) by
    intro k
    obtain ⟨P, hP⟩ := hpoly k
    let B : ℝ := 2500 * Real.exp 24 * Real.exp 45
    have hcont : Continuous (fun z : ℂ => ‖P.eval z‖) := P.continuous.norm
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) B).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max 1 M, by positivity, fun β₀ hβ s hs => ?_⟩
    rw [hP β₀ s, norm_mul]
    have hexp1 : ‖Complex.exp (2 * ↑Real.pi * Complex.I * (β₀ : ℂ) * (Real.exp s : ℂ))‖ = 1 := by
      have hre : (2 * ↑Real.pi * Complex.I * (β₀ : ℂ) * (Real.exp s : ℂ)).re = 0 := by
        simp [Complex.mul_re]
      rw [Complex.norm_exp, hre, Real.exp_zero]
    rw [hexp1, mul_one]
    have hmem : (β₀ : ℂ) * (Real.exp s : ℂ) ∈ Metric.closedBall (0 : ℂ) B := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hes : Real.exp s ≤ Real.exp 45 := Real.exp_le_exp.mpr hs.2
      unfold B; gcongr
    have hle := hM _ hmem
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hle
    exact hle.trans (le_max_right _ _)
  intro k
  induction k with
  | zero =>
    refine ⟨1, fun β₀ t => by simp [iteratedDeriv_zero]⟩
  | succ n ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨Polynomial.X * Polynomial.derivative P + Polynomial.C (2 * ↑Real.pi * Complex.I) * Polynomial.X * P,
      fun β₀ t => ?_⟩
    rw [iteratedDeriv_succ]
    have hfn : iteratedDeriv n (fun s => Complex.exp (2 * ↑Real.pi * Complex.I * (β₀ : ℂ) * (Real.exp s : ℂ))) =
        fun s => P.eval ((β₀ : ℂ) * (Real.exp s : ℂ)) *
          Complex.exp (2 * ↑Real.pi * Complex.I * (β₀ : ℂ) * (Real.exp s : ℂ)) := funext (hP β₀)
    rw [hfn]
    have hz : HasDerivAt (fun s : ℝ => (β₀ : ℂ) * (Real.exp s : ℂ)) ((β₀ : ℂ) * (Real.exp t : ℂ)) t :=
      (Real.hasDerivAt_exp t).ofReal_comp.const_mul (β₀ : ℂ)
    have h1 : HasDerivAt (fun s : ℝ => P.eval ((β₀ : ℂ) * (Real.exp s : ℂ)))
        ((Polynomial.derivative P).eval ((β₀ : ℂ) * (Real.exp t : ℂ)) * ((β₀ : ℂ) * (Real.exp t : ℂ))) t := by
      have h1' := ((P.hasDerivAt ((β₀ : ℂ) * (Real.exp t : ℂ))).hasFDerivAt.restrictScalars ℝ).comp t hz.hasFDerivAt
      simpa [Function.comp_def, mul_comm] using h1'.hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => Complex.exp (2 * ↑Real.pi * Complex.I * (β₀ : ℂ) * (Real.exp s : ℂ)))
        ((2 * ↑Real.pi * Complex.I) * ((β₀ : ℂ) * (Real.exp t : ℂ)) *
          Complex.exp (2 * ↑Real.pi * Complex.I * (β₀ : ℂ) * (Real.exp t : ℂ))) t := by
      have harg : HasDerivAt (fun s : ℝ => (2 * ↑Real.pi * Complex.I) * ((β₀ : ℂ) * (Real.exp s : ℂ)))
          ((2 * ↑Real.pi * Complex.I) * ((β₀ : ℂ) * (Real.exp t : ℂ))) t := hz.const_mul _
      have heq : (fun s : ℝ => (2 * ↑Real.pi * Complex.I) * ((β₀ : ℂ) * (Real.exp s : ℂ))) =
          (fun s : ℝ => 2 * ↑Real.pi * Complex.I * (β₀ : ℂ) * (Real.exp s : ℂ)) := funext fun _ => by ring
      rw [heq] at harg
      simpa [mul_comm] using harg.cexp
    exact (h1.mul h2).deriv.trans (by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]; ring)

theorem prodH_fourier_uniform (k : ℕ) (_hk : 2 ≤ k) :
    ∃ C_H : ℝ, 0 < C_H ∧ ∀ (s₀ β₀ : ℝ), |s₀| ≤ 35 → |β₀| ≤ 2500 * Real.exp 24 →
      Integrable (𝓕 (prodH s₀ β₀)) ∧
      (∀ s : ℝ, prodH s₀ β₀ s = ∫ t : ℝ, Complex.exp (2 * ↑Real.pi * Complex.I * (t : ℂ) * (s : ℂ)) * 𝓕 (prodH s₀ β₀) t) ∧
      (∀ t : ℝ, ‖𝓕 (prodH s₀ β₀) t‖ ≤ C_H * (1 + |t|) ^ (-(k : ℤ))) := by
  have hhat_bd (j : ℕ) : ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, ‖iteratedDeriv j (fun u => (R15Spec.hat u : ℂ)) x‖ ≤ M := by
    have hsm : ContDiff ℝ ∞ (fun u => (R15Spec.hat u : ℂ)) := Complex.ofRealCLM.contDiff.comp R15Spec.hat_smooth
    have hc := hsm.continuous_iteratedDeriv j (by simp)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-8 : ℝ) 8) hc.continuousOn
    refine ⟨max 1 M, by positivity, fun x => ?_⟩
    by_cases hx : x ∈ Set.Icc (-8 : ℝ) 8
    · exact (hM x hx).trans (le_max_right _ _)
    · have hev : (fun u => (R15Spec.hat u : ℂ)) =ᶠ[𝓝 x] 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
        simp [R15Spec.hat_zero hy]
      rw [hev.iteratedDeriv_eq]; simp
  choose Mhat hMhat_pos hMhat_bd using hhat_bd
  choose Mexp hMexp_pos hMexp_bd using iteratedDeriv_cexp_exp_bound
  set M_tot : ℝ := ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * Mhat j * Mexp (k - j)
  have hMtot_pos : 0 < M_tot := by
    refine Finset.sum_pos (fun j hj => by
      have := hMhat_pos j; have := hMexp_pos (k - j)
      have hc : 0 < k.choose j := Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      positivity) ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
  set C_H : ℝ := 2 ^ k * 90 * (Mhat 0 + M_tot)
  have hCH_pos : 0 < C_H := by
    have := hMhat_pos 0; unfold C_H; positivity
  refine ⟨C_H, hCH_pos, fun s₀ β₀ hs₀ hβ₀ => ?_⟩
  have hsm : ContDiff ℝ ∞ (prodH s₀ β₀) := by
    unfold prodH
    have h1 : ContDiff ℝ ∞ (fun s : ℝ => (R15Spec.hat (s + s₀) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (R15Spec.hat_smooth.comp (contDiff_id.add contDiff_const))
    have h2 : ContDiff ℝ ∞ (fun s : ℝ => Complex.exp (2 * ↑Real.pi * Complex.I * (β₀ : ℂ) * (Real.exp s : ℂ))) :=
      Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp Real.contDiff_exp))
    exact h1.mul h2
  have hsupp : ∀ s ∉ Set.Icc (-45 : ℝ) 45, prodH s₀ β₀ s = 0 := fun s hs => by
    unfold prodH
    have hs0_b := abs_le.mp hs₀
    have hnot : s + s₀ ∉ Set.Icc (-8 : ℝ) 8 := fun hm => hs ⟨by linarith [hs0_b.1, hs0_b.2, hm.1],
      by linarith [hs0_b.1, hs0_b.2, hm.2]⟩
    rw [R15Spec.hat_zero hnot, Complex.ofReal_zero, zero_mul]
  obtain ⟨hF_int, hF_inv⟩ := fourier_inv_c2_compact (by norm_num : (-45 : ℝ) ≤ 45)
    (hsm.of_le (by simp)) hsupp
  refine ⟨hF_int, hF_inv, fun t => ?_⟩
  have hb0 (s : ℝ) : ‖prodH s₀ β₀ s‖ ≤ Mhat 0 := by
    unfold prodH
    rw [norm_mul]
    have hexp1 : ‖Complex.exp (2 * ↑Real.pi * Complex.I * (β₀ : ℂ) * (Real.exp s : ℂ))‖ = 1 := by
      have hre : (2 * ↑Real.pi * Complex.I * (β₀ : ℂ) * (Real.exp s : ℂ)).re = 0 := by simp [Complex.mul_re]
      rw [Complex.norm_exp, hre, Real.exp_zero]
    rw [hexp1, mul_one]
    simpa [iteratedDeriv_zero] using hMhat_bd 0 (s + s₀)
  have hbk (s : ℝ) : ‖iteratedDeriv k (prodH s₀ β₀) s‖ ≤ M_tot := by
    by_cases hs : s ∈ Set.Icc (-45 : ℝ) 45
    · let f₁ : ℝ → ℂ := fun u => (R15Spec.hat (u + s₀) : ℂ)
      let f₂ : ℝ → ℂ := fun u => Complex.exp (2 * ↑Real.pi * Complex.I * (β₀ : ℂ) * (Real.exp u : ℂ))
      have hf₁ : ContDiff ℝ k f₁ :=
        (Complex.ofRealCLM.contDiff.comp (R15Spec.hat_smooth.comp (contDiff_id.add contDiff_const))).of_le
          (WithTop.coe_le_coe.mpr le_top)
      have hf₂ : ContDiff ℝ k f₂ :=
        (Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp Real.contDiff_exp))).of_le
          (WithTop.coe_le_coe.mpr le_top)
      have heq : prodH s₀ β₀ = f₁ * f₂ := rfl
      rw [heq, iteratedDeriv_mul hf₁.contDiffAt hf₂.contDiffAt]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      have h1 : ‖iteratedDeriv j f₁ s‖ ≤ Mhat j := by
        have hshift : iteratedDeriv j f₁ s = iteratedDeriv j (fun u => (R15Spec.hat u : ℂ)) (s + s₀) :=
          congrFun (iteratedDeriv_comp_add_const j (fun u => (R15Spec.hat u : ℂ)) s₀) s
        rw [hshift]; exact hMhat_bd j (s + s₀)
      have h2 : ‖iteratedDeriv (k - j) f₂ s‖ ≤ Mexp (k - j) := hMexp_bd (k - j) β₀ hβ₀ s hs
      have hM1 := (hMhat_pos j).le
      gcongr
    · have hev : prodH s₀ β₀ =ᶠ[𝓝 s] 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hs] with y hy; exact hsupp y hy
      rw [hev.iteratedDeriv_eq]; simp [hMtot_pos.le]
  obtain ⟨h0, hk_bd⟩ := fourier_ck_decay (k := k) (by norm_num : (-45 : ℝ) ≤ 45) (hMhat_pos 0).le hMtot_pos.le
    (hsm.of_le (WithTop.coe_le_coe.mpr le_top)) hsupp hb0 hbk t
  have h2pi : (1 : ℝ) ≤ (2 * Real.pi) ^ k := one_le_pow₀ (by linarith [Real.pi_gt_three])
  have hk_bd' : |t| ^ k * ‖𝓕 (prodH s₀ β₀) t‖ ≤ 90 * M_tot := by
    calc |t| ^ k * ‖𝓕 (prodH s₀ β₀) t‖ = 1 * |t| ^ k * ‖𝓕 (prodH s₀ β₀) t‖ := by ring
      _ ≤ (2 * Real.pi) ^ k * |t| ^ k * ‖𝓕 (prodH s₀ β₀) t‖ := by gcongr
      _ = (2 * Real.pi * |t|) ^ k * ‖𝓕 (prodH s₀ β₀) t‖ := by rw [← mul_pow]
      _ ≤ (45 - (-45)) * M_tot := hk_bd
      _ = 90 * M_tot := by ring
  have h0' : ‖𝓕 (prodH s₀ β₀) t‖ ≤ 90 * Mhat 0 := by linarith
  have h1t : (1 + |t|) ^ k ≤ 2 ^ k * (1 + |t| ^ k) := by
    by_cases ht : |t| ≤ 1
    · calc (1 + |t|) ^ k ≤ (1 + 1) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
        _ = 2 ^ k * 1 := by ring
        _ ≤ 2 ^ k * (1 + |t| ^ k) := by gcongr; linarith [pow_nonneg (abs_nonneg t) k]
    · push Not at ht
      calc (1 + |t|) ^ k ≤ (|t| + |t|) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
        _ = 2 ^ k * |t| ^ k := by rw [← two_mul, mul_pow]
        _ ≤ 2 ^ k * (1 + |t| ^ k) := by gcongr; linarith
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  calc
    (1 + |t|) ^ k * ‖𝓕 (prodH s₀ β₀) t‖
        ≤ 2 ^ k * (1 + |t| ^ k) * ‖𝓕 (prodH s₀ β₀) t‖ := by gcongr
    _ = 2 ^ k * (‖𝓕 (prodH s₀ β₀) t‖ + |t| ^ k * ‖𝓕 (prodH s₀ β₀) t‖) := by ring
    _ ≤ 2 ^ k * (90 * Mhat 0 + 90 * M_tot) := by gcongr
    _ = C_H := by unfold C_H; ring

/-! ### 5. Arbitrary-order 1D non-stationary phase IBP (for Range 1) -/

private theorem inv_phi'_deriv_bound :
    ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (Φ_rec ξ : ℝ), 4 * |Φ_rec| ≤ |ξ| → 1 ≤ |ξ| →
      let ψ : ℝ → ℂ := fun x => (2 * ↑Real.pi * Complex.I * ((-Φ_rec / x ^ 2 - ξ : ℝ) : ℂ))⁻¹
      ∀ j ≤ n, ∀ x ∈ Set.Icc (3 / 4 : ℝ) 5, ‖iteratedDeriv j ψ x‖ ≤ C * |ξ|⁻¹ := by
  intro n
  -- Let `h(x) = -Φ_rec / x² - ξ`. On `[3/4, 5]`, `|h(x)| ≥ (5/9) |ξ|` and `|h^(r)(x)| ≤ C_r |ξ|` for all `r ≥ 1`.
  have hderiv_h : ∀ r : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ (Φ_rec ξ : ℝ), 4 * |Φ_rec| ≤ |ξ| → 1 ≤ |ξ| →
      ∀ x ∈ Set.Icc (3 / 4 : ℝ) 5,
        ‖iteratedDeriv (r + 1) (fun t : ℝ => ((-Φ_rec / t ^ 2 - ξ : ℝ) : ℂ)) x‖ ≤ B * |ξ| := by
    intro r
    -- `iteratedDeriv (r + 1) (-Φ_rec * t^(-2) - ξ) x = (-1)^r * (r+2)! * Φ_rec * x^(-(r+3))`!
    have hpow_neg : ∀ m : ℕ, ∀ x : ℝ, 0 < x →
        iteratedDeriv m (fun t : ℝ => ((t ^ (-2 : ℤ) : ℝ) : ℂ)) x =
          (((-1 : ℝ) ^ m * ((m + 1).factorial : ℝ) * x ^ (-(m + 2 : ℤ)) : ℝ) : ℂ) := by
      intro m
      induction m with
      | zero => intro x _; simp [iteratedDeriv_zero]
      | succ j ih =>
        intro x hx
        rw [iteratedDeriv_succ]
        have hev : iteratedDeriv j (fun t : ℝ => ((t ^ (-2 : ℤ) : ℝ) : ℂ)) =ᶠ[𝓝 x]
            fun t => (((-1 : ℝ) ^ j * ((j + 1).factorial : ℝ) * t ^ (-(j + 2 : ℤ)) : ℝ) : ℂ) := by
          filter_upwards [Ioi_mem_nhds hx] with t ht
          exact ih t ht
        rw [hev.deriv_eq]
        have hd_real : HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ j * ((j + 1).factorial : ℝ) * t ^ (-(j + 2 : ℤ)))
            ((-1 : ℝ) ^ j * ((j + 1).factorial : ℝ) * ((-(j + 2 : ℤ) : ℝ) * x ^ (-(j + 2 : ℤ) - 1))) x :=
          (hasDerivAt_zpow (-(j + 2 : ℤ)) x (Or.inl hx.ne')).const_mul _
        have hd_c := hd_real.ofReal_comp
        rw [hd_c.deriv]
        change (((-1 : ℝ) ^ j * ((j + 1).factorial : ℝ) * ((-(j + 2 : ℤ) : ℝ) * x ^ (-(j + 2 : ℤ) - 1)) : ℝ) : ℂ) = _
        congr 1
        have hexp : (-(j + 2 : ℤ) - 1 : ℤ) = -((j + 1) + 2 : ℤ) := by omega
        have hfac : ((j + 1) + 1).factorial = (j + 2) * (j + 1).factorial := Nat.factorial_succ (j + 1)
        rw [hexp, hfac]
        push_cast; ring
    refine ⟨((r + 2).factorial : ℝ) * (4 / 3) ^ (r + 3), by positivity, fun Φ_rec ξ hΦ hξ x hx => ?_⟩
    have hxpos : 0 < x := by linarith [hx.1]
    have heq : (fun t : ℝ => ((-Φ_rec / t ^ 2 - ξ : ℝ) : ℂ)) =
        (fun t : ℝ => ((-Φ_rec : ℝ) : ℂ) * ((t ^ (-2 : ℤ) : ℝ) : ℂ) + ((-ξ : ℝ) : ℂ)) := by
      funext t; rw [zpow_neg, zpow_two, ← Complex.ofReal_mul, ← Complex.ofReal_add]; congr 1; ring
    have hdrop : iteratedDeriv (r + 1) (fun t : ℝ => ((-Φ_rec : ℝ) : ℂ) * ((t ^ (-2 : ℤ) : ℝ) : ℂ) + ((-ξ : ℝ) : ℂ)) x =
        iteratedDeriv (r + 1) (fun t : ℝ => ((-Φ_rec : ℝ) : ℂ) * ((t ^ (-2 : ℤ) : ℝ) : ℂ)) x := by
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      congr 1
      exact funext fun t => deriv_add_const _
    rw [heq, hdrop, iteratedDeriv_const_mul_field,
      hpow_neg (r + 1) x hxpos, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [abs_neg, abs_mul, abs_pow, abs_one, one_pow, one_mul, Nat.abs_cast,
      abs_of_pos (zpow_pos hxpos _)]
    have hx_inv : x ^ (-((r + 1) + 2 : ℤ)) ≤ (4 / 3 : ℝ) ^ (r + 3) := by
      rw [show -((r + 1) + 2 : ℤ) = -((r + 3 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, ← inv_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ (r + 3)
      rw [inv_le_comm₀ hxpos (by norm_num)]; linarith [hx.1]
    have hΦ_le : |Φ_rec| ≤ |ξ| := by linarith [abs_nonneg Φ_rec]
    calc
      |Φ_rec| * (((r + 2).factorial : ℝ) * x ^ (-((r + 1) + 2 : ℤ)))
          ≤ |ξ| * (((r + 2).factorial : ℝ) * (4 / 3) ^ (r + 3)) := by gcongr
      _ = ((r + 2).factorial : ℝ) * (4 / 3) ^ (r + 3) * |ξ| := by ring
  choose Bh hBh_pos hBh_bd using hderiv_h
  -- Prove bound on `iteratedDeriv j ψ x` for all `j` by strong induction using Leibniz rule on `ψ * φ' = 1`!
  suffices hall : ∀ j : ℕ, ∃ Cj : ℝ, 0 < Cj ∧ ∀ (Φ_rec ξ : ℝ), 4 * |Φ_rec| ≤ |ξ| → 1 ≤ |ξ| →
      ∀ x ∈ Set.Icc (3 / 4 : ℝ) 5,
        ‖iteratedDeriv j (fun t : ℝ => (2 * ↑Real.pi * Complex.I * ((-Φ_rec / t ^ 2 - ξ : ℝ) : ℂ))⁻¹) x‖ ≤
          Cj * |ξ|⁻¹ by
    choose Cj hCj_pos hCj_bd using hall
    refine ⟨∑ j ∈ Finset.range (n + 1), Cj j, Finset.sum_pos (fun j _ => hCj_pos j)
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩, fun Φ_rec ξ hΦ hξ j hj x hx => ?_⟩
    exact (hCj_bd j Φ_rec ξ hΦ hξ x hx).trans
      (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ => (hCj_pos i).le)
        (Finset.mem_range.mpr (by omega))) (by positivity))
  intro j
  induction j using Nat.strong_induction_on with
  | ind m ih =>
    have hlb (Φ_rec ξ x : ℝ) (hΦ : 4 * |Φ_rec| ≤ |ξ|) (hx : x ∈ Set.Icc (3 / 4 : ℝ) 5) :
        |ξ| ≤ ‖2 * ↑Real.pi * Complex.I * ((-Φ_rec / x ^ 2 - ξ : ℝ) : ℂ)‖ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have hx2 : (9 / 16 : ℝ) ≤ x ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num) hx.1 2; norm_num at this; exact this
      have hterm : |Φ_rec / x ^ 2| ≤ 4 / 9 * |ξ| := by
        rw [abs_div, abs_of_pos (by positivity : 0 < x ^ 2)]
        calc |Φ_rec| / x ^ 2 ≤ |Φ_rec| / (9 / 16) := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hx2
          _ = 4 / 9 * (4 * |Φ_rec|) := by ring
          _ ≤ 4 / 9 * |ξ| := by gcongr
      have htri : |ξ| - |Φ_rec / x ^ 2| ≤ |-Φ_rec / x ^ 2 - ξ| := by
        have h1 : |-Φ_rec / x ^ 2 - ξ| = |ξ + Φ_rec / x ^ 2| := by rw [← abs_neg]; congr 1; ring
        rw [h1]
        have := abs_sub_abs_le_abs_sub ξ (-(Φ_rec / x ^ 2))
        rw [sub_neg_eq_add, abs_neg] at this; exact this
      have h59 : 5 / 9 * |ξ| ≤ |-Φ_rec / x ^ 2 - ξ| := by linarith
      have hpi : (9 / 5 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      calc |ξ| = (9 / 5) * (5 / 9 * |ξ|) := by ring
        _ ≤ (2 * Real.pi) * |-Φ_rec / x ^ 2 - ξ| := by gcongr
    cases m with
    | zero =>
      refine ⟨1, zero_lt_one, fun Φ_rec ξ hΦ hξ x hx => ?_⟩
      rw [iteratedDeriv_zero, norm_inv, one_mul]
      exact inv_anti₀ (by linarith) (hlb Φ_rec ξ x hΦ hx)
    | succ r =>
      -- Use `iteratedDeriv (r+1) (ψ * φ') = 0` at `x ∈ [3/4, 5]`, since `ψ * φ' = 1` near `x`!
      have hC_prev : ∀ i : Fin (r + 1), ∃ Ci : ℝ, 0 < Ci ∧ ∀ (Φ_rec ξ : ℝ), 4 * |Φ_rec| ≤ |ξ| → 1 ≤ |ξ| →
          ∀ x ∈ Set.Icc (3 / 4 : ℝ) 5,
            ‖iteratedDeriv i.1 (fun t : ℝ => (2 * ↑Real.pi * Complex.I * ((-Φ_rec / t ^ 2 - ξ : ℝ) : ℂ))⁻¹) x‖ ≤
              Ci * |ξ|⁻¹ := fun i => ih i.1 i.2
      choose Ci hCi_pos hCi_bd using hC_prev
      set C_next : ℝ := 1 + ∑ i : Fin (r + 1), ((r + 1).choose i.1 : ℝ) * Ci i * (2 * Real.pi * Bh (r - i.1))
      have hCn_pos : 0 < C_next := by
        have hnn : 0 ≤ ∑ i : Fin (r + 1), ((r + 1).choose i.1 : ℝ) * Ci i * (2 * Real.pi * Bh (r - i.1)) :=
          Finset.sum_nonneg fun i _ => by have := hCi_pos i; have := hBh_pos (r - i.1); positivity
        unfold C_next; linarith
      refine ⟨C_next, hCn_pos, fun Φ_rec ξ hΦ hξ x hx => ?_⟩
      let g₁ : ℝ → ℂ := fun t => (2 * ↑Real.pi * Complex.I * ((-Φ_rec / t ^ 2 - ξ : ℝ) : ℂ))⁻¹
      let g₂ : ℝ → ℂ := fun t => 2 * ↑Real.pi * Complex.I * ((-Φ_rec / t ^ 2 - ξ : ℝ) : ℂ)
      have hne_near : ∀ t ∈ Set.Ioo (1 / 2 : ℝ) 6, g₂ t ≠ 0 := by
        intro t ht
        have ht2 : (1 / 4 : ℝ) < t ^ 2 := by
          have := pow_lt_pow_left₀ ht.1 (by norm_num) (by decide : 2 ≠ 0); norm_num at this; exact this
        have hterm : |Φ_rec / t ^ 2| < |ξ| := by
          rw [abs_div, abs_of_pos (by positivity : 0 < t ^ 2)]
          by_cases hΦ0 : Φ_rec = 0
          · rw [hΦ0, abs_zero, zero_div]; linarith
          · have hlt : |Φ_rec| / t ^ 2 < |Φ_rec| / (1 / 4) :=
              div_lt_div_of_pos_left (abs_pos.mpr hΦ0) (by norm_num) ht2
            linarith
        have hdiff_ne : -Φ_rec / t ^ 2 - ξ ≠ 0 := by
          intro h0
          have h1 : |Φ_rec / t ^ 2| = |ξ| := by
            have : Φ_rec / t ^ 2 = -ξ := by rw [neg_div] at h0; linarith
            rw [this, abs_neg]
          linarith
        unfold g₂
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
          Complex.I_ne_zero) (by exact_mod_cast hdiff_ne)
      have hx_oo : x ∈ Set.Ioo (1 / 2 : ℝ) 6 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hg₂_sm : ContDiffAt ℝ (r + 1) g₂ x := by
        have hsq : ContDiff ℝ (r + 1) (fun t : ℝ => t ^ 2) := contDiff_id.pow 2
        have hinv : ContDiffAt ℝ (r + 1) (fun t : ℝ => -Φ_rec / t ^ 2 - ξ) x := by
          have hx0 : x ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [hx.1])
          exact (contDiffAt_const.div hsq.contDiffAt hx0).sub contDiffAt_const
        exact contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x hinv)
      have hg₁_sm : ContDiffAt ℝ (r + 1) g₁ x := hg₂_sm.inv (hne_near x hx_oo)
      have hprod_one : (g₁ * g₂) =ᶠ[𝓝 x] (fun _ => (1 : ℂ)) := by
        filter_upwards [isOpen_Ioo.mem_nhds hx_oo] with t ht
        change g₁ t * g₂ t = 1
        exact inv_mul_cancel₀ (hne_near t ht)
      have hleib : (∑ j ∈ Finset.range (r + 2), ((r + 1).choose j : ℂ) *
          iteratedDeriv j g₁ x * iteratedDeriv (r + 1 - j) g₂ x) = 0 := by
        rw [← iteratedDeriv_mul hg₁_sm hg₂_sm, hprod_one.iteratedDeriv_eq,
          iteratedDeriv_succ', show deriv (fun _ : ℝ => (1 : ℂ)) = 0 from funext fun _ => deriv_const _ _,
          iteratedDeriv_const_zero]
      rw [Finset.sum_range_succ] at hleib
      simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero] at hleib
      have hsolve : iteratedDeriv (r + 1) g₁ x * g₂ x =
          -(∑ j ∈ Finset.range (r + 1), ((r + 1).choose j : ℂ) *
            iteratedDeriv j g₁ x * iteratedDeriv (r + 1 - j) g₂ x) := eq_neg_of_add_eq_zero_right hleib
      have hnorm_eq : ‖iteratedDeriv (r + 1) g₁ x‖ * ‖g₂ x‖ =
          ‖∑ j ∈ Finset.range (r + 1), ((r + 1).choose j : ℂ) *
            iteratedDeriv j g₁ x * iteratedDeriv (r + 1 - j) g₂ x‖ := by
        rw [← norm_mul, hsolve, norm_neg]
      have hsum_bd :
          ‖∑ j ∈ Finset.range (r + 1), ((r + 1).choose j : ℂ) *
              iteratedDeriv j g₁ x * iteratedDeriv (r + 1 - j) g₂ x‖ ≤ C_next := by
        refine (norm_sum_le _ _).trans ?_
        have hfin :
            (∑ j ∈ Finset.range (r + 1), ‖((r + 1).choose j : ℂ) *
              iteratedDeriv j g₁ x * iteratedDeriv (r + 1 - j) g₂ x‖) =
            ∑ i : Fin (r + 1), ‖((r + 1).choose i.1 : ℂ) *
              iteratedDeriv i.1 g₁ x * iteratedDeriv (r + 1 - i.1) g₂ x‖ :=
          (Fin.sum_univ_eq_sum_range _ (r + 1)).symm
        rw [hfin]
        have hterm (i : Fin (r + 1)) :
            ‖((r + 1).choose i.1 : ℂ) * iteratedDeriv i.1 g₁ x * iteratedDeriv (r + 1 - i.1) g₂ x‖ ≤
              ((r + 1).choose i.1 : ℝ) * Ci i * (2 * Real.pi * Bh (r - i.1)) := by
          rw [norm_mul, norm_mul, Complex.norm_natCast]
          have h1 := hCi_bd i Φ_rec ξ hΦ hξ x hx
          have hsub_eq : r + 1 - i.1 = (r - i.1) + 1 := by omega
          have h2 : ‖iteratedDeriv (r + 1 - i.1) g₂ x‖ ≤ (2 * Real.pi * Bh (r - i.1)) * |ξ| := by
            rw [hsub_eq]
            have hg₂_eq : iteratedDeriv ((r - i.1) + 1) g₂ x =
                (2 * ↑Real.pi * Complex.I) *
                  iteratedDeriv ((r - i.1) + 1) (fun t : ℝ => ((-Φ_rec / t ^ 2 - ξ : ℝ) : ℂ)) x := by
              unfold g₂; rw [iteratedDeriv_const_mul_field]
            rw [hg₂_eq, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
            calc 2 * Real.pi * ‖iteratedDeriv ((r - i.1) + 1) _ x‖
                ≤ 2 * Real.pi * (Bh (r - i.1) * |ξ|) := by gcongr; exact hBh_bd (r - i.1) Φ_rec ξ hΦ hξ x hx
              _ = 2 * Real.pi * Bh (r - i.1) * |ξ| := by ring
          have hξpos : 0 < |ξ| := by linarith
          have hCi_nn : 0 ≤ Ci i := (hCi_pos i).le
          calc
            ((r + 1).choose i.1 : ℝ) * ‖iteratedDeriv i.1 g₁ x‖ * ‖iteratedDeriv (r + 1 - i.1) g₂ x‖
                ≤ ((r + 1).choose i.1 : ℝ) * (Ci i * |ξ|⁻¹) * (2 * Real.pi * Bh (r - i.1) * |ξ|) := by
                  gcongr
            _ = ((r + 1).choose i.1 : ℝ) * Ci i * (2 * Real.pi * Bh (r - i.1)) := by
                  field_simp [hξpos.ne']
        refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
        unfold C_next; linarith
      have hξpos : 0 < |ξ| := by linarith
      have hlb_g₂ : |ξ| ≤ ‖g₂ x‖ := hlb Φ_rec ξ x hΦ hx
      have hmul_le : ‖iteratedDeriv (r + 1) g₁ x‖ * |ξ| ≤ C_next := by
        calc ‖iteratedDeriv (r + 1) g₁ x‖ * |ξ|
            ≤ ‖iteratedDeriv (r + 1) g₁ x‖ * ‖g₂ x‖ := by gcongr
          _ ≤ C_next := hnorm_eq.le.trans hsum_bd
      rw [← div_eq_mul_inv, le_div_iff₀ hξpos]; exact hmul_le

private theorem nonstat_ibp_step_eq {g h_fn : ℝ → ℂ} {Φ_rec ξ : ℝ}
    (hh_sm : ContDiff ℝ 1 h_fn)
    (hg_supp : ∀ x ∉ Set.Icc (3 / 4 : ℝ) 5, g x = 0)
    (hh_supp : ∀ x ∉ Set.Icc (3 / 4 : ℝ) 5, h_fn x = 0)
    (hrel : ∀ x ∈ Set.Icc (5 / 8 : ℝ) (11 / 2 : ℝ),
      g x = h_fn x * (2 * ↑Real.pi * Complex.I * ((-Φ_rec / x ^ 2 - ξ : ℝ) : ℂ))) :
    (∫ x : ℝ, g x * Complex.exp (2 * ↑Real.pi * Complex.I * ((Φ_rec / x - ξ * x : ℝ) : ℂ))) =
      ∫ x : ℝ, (-deriv h_fn x) * Complex.exp (2 * ↑Real.pi * Complex.I * ((Φ_rec / x - ξ * x : ℝ) : ℂ)) := by
  let E : ℝ → ℂ := fun x => Complex.exp (2 * ↑Real.pi * Complex.I * ((Φ_rec / x - ξ * x : ℝ) : ℂ))
  have hg1_supp : ∀ x ∉ Set.Icc (3 / 4 : ℝ) 5, -deriv h_fn x = 0 := fun x hx => by
    have hev : h_fn =ᶠ[𝓝 x] 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with s hs; exact hh_supp s hs
    rw [hev.deriv_eq]; simp
  have to_int (f : ℝ → ℂ) (hf_supp : ∀ x ∉ Set.Icc (3 / 4 : ℝ) 5, f x = 0) :
      (∫ x : ℝ, f x * E x) = ∫ x in (5 / 8 : ℝ)..(11 / 2 : ℝ), f x * E x := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Set.Icc (5 / 8 : ℝ) (11 / 2 : ℝ)
    · rw [Set.indicator_of_mem hx]
    · have hx2 : x ∉ Set.Icc (3 / 4 : ℝ) 5 := fun hm => hx ⟨by linarith [hm.1], by linarith [hm.2]⟩
      dsimp only; rw [Set.indicator_of_notMem hx, hf_supp x hx2, zero_mul]
  change (∫ x : ℝ, g x * E x) = ∫ x : ℝ, (-deriv h_fn x) * E x
  rw [to_int g hg_supp, to_int (fun x => -deriv h_fn x) hg1_supp]
  have hu : ∀ x ∈ Set.uIcc (5 / 8 : ℝ) (11 / 2 : ℝ), HasDerivAt h_fn (deriv h_fn x) x := fun x _ =>
    (hh_sm.differentiable one_ne_zero x).hasDerivAt
  have hv : ∀ x ∈ Set.uIcc (5 / 8 : ℝ) (11 / 2 : ℝ),
      HasDerivAt E (2 * ↑Real.pi * Complex.I * ((-Φ_rec / x ^ 2 - ξ : ℝ) : ℂ) * E x) x := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have h1 : HasDerivAt (fun t : ℝ => Φ_rec / t - ξ * t) (-Φ_rec / x ^ 2 - ξ) x := by
      have ha : HasDerivAt (fun t : ℝ => Φ_rec * t⁻¹) (Φ_rec * (-(x ^ 2)⁻¹)) x :=
        (hasDerivAt_inv hx0).const_mul Φ_rec
      have hb : HasDerivAt (fun t : ℝ => ξ * t) ξ x := by simpa using (hasDerivAt_id x).const_mul ξ
      have heq : (fun t : ℝ => Φ_rec / t - ξ * t) = fun t => Φ_rec * t⁻¹ - ξ * t := funext fun _ => by ring
      rw [heq]
      convert ha.sub hb using 1; ring
    have h2 : HasDerivAt (fun t : ℝ => 2 * ↑Real.pi * Complex.I * ((Φ_rec / t - ξ * t : ℝ) : ℂ))
        (2 * ↑Real.pi * Complex.I * ((-Φ_rec / x ^ 2 - ξ : ℝ) : ℂ)) x := by
      have hm := (hasDerivAt_const x (2 * ↑Real.pi * Complex.I)).mul h1.ofReal_comp
      simp only [zero_mul, zero_add] at hm
      exact hm.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    simpa [E, mul_comm] using h2.cexp
  have hu' : IntervalIntegrable (deriv h_fn) volume (5 / 8 : ℝ) (11 / 2 : ℝ) :=
    (hh_sm.continuous_deriv le_rfl).intervalIntegrable _ _
  have hv' : IntervalIntegrable (fun x : ℝ => 2 * ↑Real.pi * Complex.I * ((-Φ_rec / x ^ 2 - ξ : ℝ) : ℂ) * E x)
      volume (5 / 8 : ℝ) (11 / 2 : ℝ) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num)]
    have hnz : ∀ x ∈ Set.Icc (5 / 8 : ℝ) (11 / 2 : ℝ), x ≠ 0 := fun x hx => by linarith [hx.1]
    have hc1 : ContinuousOn (fun x : ℝ => 2 * ↑Real.pi * Complex.I * ((-Φ_rec / x ^ 2 - ξ : ℝ) : ℂ))
        (Set.Icc (5 / 8 : ℝ) (11 / 2 : ℝ)) :=
      continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_const.div (continuousOn_id.pow 2) fun x hx => pow_ne_zero 2 (hnz x hx)).sub continuousOn_const))
    have hc2 : ContinuousOn E (Set.Icc (5 / 8 : ℝ) (11 / 2 : ℝ)) :=
      Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_const.div continuousOn_id hnz).sub (continuousOn_const.mul continuousOn_id))))
    exact hc1.mul hc2
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hbd1 : h_fn (5 / 8 : ℝ) = 0 := hh_supp _ (fun hm => by linarith [hm.1])
  have hbd2 : h_fn (11 / 2 : ℝ) = 0 := hh_supp _ (fun hm => by linarith [hm.2])
  rw [hbd1, hbd2, zero_mul, zero_mul, sub_self, zero_sub] at hibp
  have hlhs_eq :
      (∫ x in (5 / 8 : ℝ)..(11 / 2 : ℝ), g x * E x) =
      ∫ x in (5 / 8 : ℝ)..(11 / 2 : ℝ),
        h_fn x * (2 * ↑Real.pi * Complex.I * ((-Φ_rec / x ^ 2 - ξ : ℝ) : ℂ) * E x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    rw [hrel x hx, mul_assoc]
  rw [hlhs_eq, hibp, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x _ => by ring

/-- Arbitrary-order 1D non-stationary phase IBP on `[3/4, 5]` when `4 * |Φ_rec| ≤ |ξ|` and `1 ≤ |ξ|`. -/
theorem nonstat_ibp_decay (K : ℕ) :
    ∃ C_K : ℝ, 0 < C_K ∧ ∀ {g : ℝ → ℂ} {M_g Φ_rec ξ : ℝ},
      0 ≤ M_g → 4 * |Φ_rec| ≤ |ξ| → 1 ≤ |ξ| →
      ContDiff ℝ K g → (∀ x ∉ Set.Icc (3 / 4 : ℝ) 5, g x = 0) →
      (∀ j ≤ K, ∀ x, ‖iteratedDeriv j g x‖ ≤ M_g) →
      ‖∫ x : ℝ, g x * Complex.exp (2 * ↑Real.pi * Complex.I * ((Φ_rec / x - ξ * x : ℝ) : ℂ))‖ ≤
        C_K * M_g * |ξ| ^ (-(K : ℤ)) := by
  induction K with
  | zero =>
    refine ⟨5, by norm_num, fun {g M_g Φ_rec ξ} hMg _ _ hg hsupp hbd => ?_⟩
    have hIcc :
        (∫ x : ℝ, g x * Complex.exp (2 * ↑Real.pi * Complex.I * ((Φ_rec / x - ξ * x : ℝ) : ℂ))) =
        ∫ x in Set.Icc (3 / 4 : ℝ) 5, g x * Complex.exp (2 * ↑Real.pi * Complex.I * ((Φ_rec / x - ξ * x : ℝ) : ℂ)) := by
      rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Set.Icc (3 / 4 : ℝ) 5
      · rw [Set.indicator_of_mem hx]
      · dsimp only; rw [Set.indicator_of_notMem hx, hsupp x hx, zero_mul]
    rw [hIcc]
    have hcont : ContinuousOn (fun x : ℝ => g x * Complex.exp (2 * ↑Real.pi * Complex.I * ((Φ_rec / x - ξ * x : ℝ) : ℂ)))
        (Set.Icc (3 / 4 : ℝ) 5) :=
      hg.continuous.continuousOn.mul (Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
          ((continuousOn_const.div (continuousOn_id (s := Set.Icc (3 / 4 : ℝ) 5))
            fun x hx => by change x ≠ 0; linarith [hx.1]).sub
            (continuousOn_const.mul continuousOn_id)))))
    refine (norm_integral_le_integral_norm _).trans ?_
    have hmono : (∫ x in Set.Icc (3 / 4 : ℝ) 5,
        ‖g x * Complex.exp (2 * ↑Real.pi * Complex.I * ((Φ_rec / x - ξ * x : ℝ) : ℂ))‖) ≤
        ∫ _x in Set.Icc (3 / 4 : ℝ) 5, M_g := by
      refine integral_mono_ae hcont.norm.integrableOn_Icc continuousOn_const.integrableOn_Icc
        (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [norm_mul]
      have hexp1 : ‖Complex.exp (2 * ↑Real.pi * Complex.I * ((Φ_rec / x - ξ * x : ℝ) : ℂ))‖ = 1 := by
        have hre : (2 * ↑Real.pi * Complex.I * ((Φ_rec / x - ξ * x : ℝ) : ℂ)).re = 0 := by simp [Complex.mul_re]
        rw [Complex.norm_exp, hre, Real.exp_zero]
      rw [hexp1, mul_one]; simpa [iteratedDeriv_zero] using hbd 0 le_rfl x
    refine hmono.trans ?_
    rw [setIntegral_const, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num),
      smul_eq_mul, Int.ofNat_zero, neg_zero, zpow_zero, mul_one]
    linarith
  | succ k ih =>
    obtain ⟨Ck, hCk_pos, hCk⟩ := ih
    obtain ⟨Cψ, hCψ_pos, hCψ⟩ := inv_phi'_deriv_bound (k + 1)
    set C_step : ℝ := 2 ^ (k + 1) * Cψ
    refine ⟨Ck * C_step, by unfold C_step; positivity,
      fun {g M_g Φ_rec ξ} hMg hΦ hξ hg hsupp hbd => ?_⟩
    -- Define `g₁ x := -deriv (fun t => g t * ψ t) x` supported on `[3/4, 5]`.
    let ψ : ℝ → ℂ := fun t => (2 * ↑Real.pi * Complex.I * ((-Φ_rec / t ^ 2 - ξ : ℝ) : ℂ))⁻¹
    let h_fn : ℝ → ℂ := fun t => if t ∈ Set.Icc (1 / 2 : ℝ) 6 then g t * ψ t else 0
    let g₁ : ℝ → ℂ := fun t => -deriv h_fn t
    have hψ_ne : ∀ t ∈ Set.Ioo (1 / 2 : ℝ) 6,
        2 * ↑Real.pi * Complex.I * ((-Φ_rec / t ^ 2 - ξ : ℝ) : ℂ) ≠ 0 := fun t ht => by
      have ht2 : (1 / 4 : ℝ) < t ^ 2 := by
        have := pow_lt_pow_left₀ ht.1 (by norm_num) (by decide : 2 ≠ 0); norm_num at this; exact this
      have hterm : |Φ_rec / t ^ 2| < |ξ| := by
        rw [abs_div, abs_of_pos (by positivity : 0 < t ^ 2)]
        by_cases hΦ0 : Φ_rec = 0
        · rw [hΦ0, abs_zero, zero_div]; linarith
        · have hlt : |Φ_rec| / t ^ 2 < |Φ_rec| / (1 / 4) :=
            div_lt_div_of_pos_left (abs_pos.mpr hΦ0) (by norm_num) ht2
          linarith
      have hdiff_ne : -Φ_rec / t ^ 2 - ξ ≠ 0 := by
        intro h0
        have heq1 : Φ_rec / t ^ 2 = -ξ := by
          have h1 : -Φ_rec / t ^ 2 = -(Φ_rec / t ^ 2) := neg_div _ _
          linarith
        have : |Φ_rec / t ^ 2| = |ξ| := by rw [heq1, abs_neg]
        linarith
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
        Complex.I_ne_zero) (by exact_mod_cast hdiff_ne)
    have hh_supp : ∀ t ∉ Set.Icc (3 / 4 : ℝ) 5, h_fn t = 0 := fun t ht => by
      unfold h_fn; split_ifs
      · rw [hsupp t ht, zero_mul]
      · rfl
    have hh_sm : ContDiff ℝ (k + 1) h_fn := by
      rw [contDiff_iff_contDiffAt]
      intro t
      by_cases ht : t ∈ Set.Ioo (1 / 2 : ℝ) 6
      · have hev : h_fn =ᶠ[𝓝 t] fun s => g s * ψ s := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
          unfold h_fn; rw [ite_eq_left ⟨hs.1.le, hs.2.le⟩]
        have hψ_at : ContDiffAt ℝ (k + 1) ψ t := by
          have hsq : ContDiff ℝ (k + 1) (fun s : ℝ => s ^ 2) := contDiff_id.pow 2
          have h1 : ContDiffAt ℝ (k + 1) (fun s : ℝ => -Φ_rec / s ^ 2 - ξ) t :=
            (contDiffAt_const.div hsq.contDiffAt (pow_ne_zero 2 (by linarith [ht.1]))).sub contDiffAt_const
          exact (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp t h1)).inv (hψ_ne t ht)
        exact (hg.contDiffAt.mul hψ_at).congr_of_eventuallyEq hev
      · have hnot : t ∉ Set.Icc (3 / 4 : ℝ) 5 := fun hm => ht ⟨by linarith [hm.1], by linarith [hm.2]⟩
        have hev : h_fn =ᶠ[𝓝 t] 0 := by
          filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hnot] with s hs; exact hh_supp s hs
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hg₁_sm : ContDiff ℝ k g₁ :=
      (contDiff_succ_iff_deriv.mp hh_sm).2.2.neg
    have hg₁_supp : ∀ t ∉ Set.Icc (3 / 4 : ℝ) 5, g₁ t = 0 := fun t ht => by
      have hev : h_fn =ᶠ[𝓝 t] 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with s hs; exact hh_supp s hs
      unfold g₁; rw [hev.deriv_eq]; simp
    have hg₁_bd : ∀ j ≤ k, ∀ t, ‖iteratedDeriv j g₁ t‖ ≤ (C_step * M_g * |ξ|⁻¹) := by
      intro j hj t
      by_cases ht : t ∈ Set.Icc (3 / 4 : ℝ) 5
      · have heq_j : iteratedDeriv j g₁ t = -iteratedDeriv (j + 1) h_fn t := by
          have : g₁ = -deriv h_fn := rfl
          rw [this, iteratedDeriv_neg, iteratedDeriv_succ']
        rw [heq_j, norm_neg]
        have ht_oo : t ∈ Set.Ioo (1 / 2 : ℝ) 6 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hev : h_fn =ᶠ[𝓝 t] fun s => g s * ψ s := by
          filter_upwards [isOpen_Ioo.mem_nhds ht_oo] with s hs
          unfold h_fn; rw [ite_eq_left ⟨hs.1.le, hs.2.le⟩]
        rw [hev.iteratedDeriv_eq]
        have hψ_at : ContDiffAt ℝ (j + 1) ψ t := by
          have hsq : ContDiff ℝ (j + 1) (fun s : ℝ => s ^ 2) := contDiff_id.pow 2
          have h1 : ContDiffAt ℝ (j + 1) (fun s : ℝ => -Φ_rec / s ^ 2 - ξ) t :=
            (contDiffAt_const.div hsq.contDiffAt (pow_ne_zero 2 (by linarith [ht.1]))).sub contDiffAt_const
          exact (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp t h1)).inv (hψ_ne t ht_oo)
        have hg_at : ContDiffAt ℝ (j + 1) g t := (hg.of_le (by exact_mod_cast (by omega : j + 1 ≤ k + 1))).contDiffAt
        have hmul_eq : iteratedDeriv (j + 1) (g * ψ) t =
            ∑ m ∈ Finset.range (j + 1 + 1),
              ((j + 1).choose m : ℂ) * iteratedDeriv m g t * iteratedDeriv (j + 1 - m) ψ t := by
          have h1 := iteratedDeriv_mul (n := j + 1) (f := g) (g := ψ) (x := t)
            (by exact_mod_cast hg_at) (by exact_mod_cast hψ_at)
          simpa only [smul_eq_mul, nsmul_eq_mul, mul_assoc] using h1
        change ‖iteratedDeriv (j + 1) (g * ψ) t‖ ≤ _
        rw [hmul_eq]
        refine (norm_sum_le _ _).trans ?_
        have hper (m : ℕ) (hm : m ∈ Finset.range (j + 2)) :
            ‖((j + 1).choose m : ℂ) * iteratedDeriv m g t * iteratedDeriv (j + 1 - m) ψ t‖ ≤
              ((j + 1).choose m : ℝ) * (M_g * (Cψ * |ξ|⁻¹)) := by
          have hm_le : m ≤ j + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          rw [norm_mul, norm_mul, Complex.norm_natCast]
          have h1 := hbd m (by omega) t
          have h2 := hCψ Φ_rec ξ hΦ hξ (j + 1 - m) (by omega) t ht
          have hnn : 0 ≤ Cψ * |ξ|⁻¹ := by positivity
          calc ((j + 1).choose m : ℝ) * ‖iteratedDeriv m g t‖ * ‖iteratedDeriv (j + 1 - m) ψ t‖
              ≤ ((j + 1).choose m : ℝ) * M_g * (Cψ * |ξ|⁻¹) := by gcongr
            _ = ((j + 1).choose m : ℝ) * (M_g * (Cψ * |ξ|⁻¹)) := by ring
        refine (Finset.sum_le_sum hper).trans ?_
        rw [← Finset.sum_mul]
        have hsum_ch : (∑ m ∈ Finset.range (j + 2), ((j + 1).choose m : ℝ)) = 2 ^ (j + 1) := by
          exact_mod_cast Nat.sum_range_choose (j + 1)
        rw [hsum_ch]
        have hpow_le : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ (k + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        unfold C_step
        calc (2 : ℝ) ^ (j + 1) * (M_g * (Cψ * |ξ|⁻¹))
            ≤ (2 : ℝ) ^ (k + 1) * (M_g * (Cψ * |ξ|⁻¹)) := by gcongr
          _ = 2 ^ (k + 1) * Cψ * M_g * |ξ|⁻¹ := by ring
      · have hev : g₁ =ᶠ[𝓝 t] 0 := by
          filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with s hs; exact hg₁_supp s hs
        rw [hev.iteratedDeriv_eq]; simp; unfold C_step; positivity
    -- IBP identity via `nonstat_ibp_step_eq`:
    have hibp_eq :
        (∫ x : ℝ, g x * Complex.exp (2 * ↑Real.pi * Complex.I * ((Φ_rec / x - ξ * x : ℝ) : ℂ))) =
        ∫ x : ℝ, g₁ x * Complex.exp (2 * ↑Real.pi * Complex.I * ((Φ_rec / x - ξ * x : ℝ) : ℂ)) :=
      nonstat_ibp_step_eq (hh_sm.of_le (by exact_mod_cast Nat.succ_pos k)) hsupp hh_supp fun x hx => by
        have hx_oo : x ∈ Set.Ioo (1 / 2 : ℝ) 6 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        unfold h_fn ψ
        rw [ite_eq_left ⟨hx_oo.1.le, hx_oo.2.le⟩, mul_assoc, inv_mul_cancel₀ (hψ_ne x hx_oo), mul_one]
    rw [hibp_eq]
    have hrec := hCk (by unfold C_step; positivity : 0 ≤ C_step * M_g * |ξ|⁻¹) hΦ hξ hg₁_sm hg₁_supp hg₁_bd
    refine hrec.trans_eq ?_
    have hξ0 : |ξ| ≠ 0 := by linarith
    rw [show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) + (-1 : ℤ) by omega, zpow_add₀ hξ0, zpow_neg_one]
    ring

/-! ### 6. Ramanujan sum, `L^4` lattice tail, and gcd harmonic sum -/

theorem norm_kloostermanSum_zero_right_le (R : ℕ) [NeZero R] {n : ℤ} (hn : n ≠ 0) :
    ‖kloostermanSum R (n : ZMod R) 0‖ ≤ (Nat.gcd R n.natAbs : ℝ) := by
  let g := Nat.gcd R n.natAbs
  have hR_pos : 0 < R := NeZero.pos R
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hR_pos
  have hg_R : g ∣ R := Nat.gcd_dvd_left R n.natAbs
  have hg_n : g ∣ n.natAbs := Nat.gcd_dvd_right R n.natAbs
  let R' := R / g
  have hR_eq : R' * g = R := Nat.div_mul_cancel hg_R
  have hR'_pos : 0 < R' := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hR_eq; omega
  have : NeZero R' := ⟨hR'_pos.ne'⟩
  have hR'_dvd : R' ∣ R := ⟨g, hR_eq.symm⟩
  obtain ⟨n', hn'⟩ : (g : ℤ) ∣ n := Int.natCast_dvd.mpr hg_n
  have hcop : Nat.Coprime R' n'.natAbs := by
    have hna : n.natAbs = g * n'.natAbs := by
      rw [hn', Int.natAbs_mul, Int.natAbs_natCast]
    have hg_eq : Nat.gcd (g * R') (g * n'.natAbs) = g := by
      rw [mul_comm g R', hR_eq, ← hna]
    rw [Nat.gcd_mul_left] at hg_eq
    exact Nat.eq_of_mul_eq_mul_left hg_pos (hg_eq.trans (mul_one g).symm)
  let φ_u : (ZMod R)ˣ →* (ZMod R')ˣ := Units.map (ZMod.castHom hR'_dvd (ZMod R')).toMonoidHom
  have hφ_surj : Function.Surjective φ_u := ZMod.unitsMap_surjective hR'_dvd
  have hterm (u : (ZMod R)ˣ) :
      ZMod.stdAddChar ((n : ZMod R) * (u : ZMod R)) =
        ZMod.stdAddChar ((n' : ZMod R') * (φ_u u : ZMod R')) := by
    have h1 : (n : ZMod R) * (u : ZMod R) = ((n * ((u : ZMod R).val : ℤ) : ℤ) : ZMod R) := by
      push_cast; simp only [ZMod.natCast_zmod_val]
    have h2 : (φ_u u : ZMod R') = (((u : ZMod R).val : ℕ) : ZMod R') := by
      change ZMod.castHom hR'_dvd (ZMod R') (u : ZMod R) = _
      conv_lhs => rw [← ZMod.natCast_zmod_val (u : ZMod R)]
      rw [map_natCast]
    have h3 : (n' : ZMod R') * (φ_u u : ZMod R') = ((n' * ((u : ZMod R).val : ℤ) : ℤ) : ZMod R') := by
      rw [h2]; push_cast; rfl
    rw [h1, h3, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
    congr 1
    have hR_C : (R : ℂ) = (R' : ℂ) * (g : ℂ) := by exact_mod_cast hR_eq.symm
    have hn_C : (n : ℂ) = (g : ℂ) * (n' : ℂ) := by exact_mod_cast hn'
    have hg_ne : (g : ℂ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    have hR'_ne : (R' : ℂ) ≠ 0 := by exact_mod_cast hR'_pos.ne'
    push_cast; rw [hR_C, hn_C]; field_simp [hg_ne, hR'_ne]
  let kerSet : Finset (ZMod R)ˣ := Finset.univ.filter fun u => φ_u u = 1
  have hfib_card (v : (ZMod R')ˣ) :
      (Finset.univ.filter fun u : (ZMod R)ˣ => φ_u u = v).card = kerSet.card := by
    obtain ⟨u₀, hu₀⟩ := hφ_surj v
    refine Finset.card_bij (fun u _ => u₀⁻¹ * u) ?_ ?_ ?_
    · intro u hu
      have hfu : φ_u u = v := (Finset.mem_filter.mp hu).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_mul, map_inv, hu₀, hfu, inv_mul_cancel]⟩
    · intro a _ b _ hab; exact mul_left_cancel hab
    · intro k hk
      have hfk : φ_u k = 1 := (Finset.mem_filter.mp hk).2
      exact ⟨u₀ * k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_mul, hu₀, hfk, mul_one]⟩,
        inv_mul_cancel_left u₀ k⟩
  have hker_le : kerSet.card ≤ g := by
    let f : (ZMod R)ˣ → ℕ := fun u => (u : ZMod R).val / R'
    have hmap : ∀ u ∈ kerSet, f u ∈ Finset.range g := by
      intro u _
      rw [Finset.mem_range]
      exact (Nat.div_lt_iff_lt_mul hR'_pos).mpr (by rw [mul_comm, hR_eq]; exact ZMod.val_lt (u : ZMod R))
    have hinj : Set.InjOn f kerSet := by
      intro a ha b hb hab
      have hfa : φ_u a = 1 := (Finset.mem_filter.mp ha).2
      have hfb : φ_u b = 1 := (Finset.mem_filter.mp hb).2
      have hmod (u : (ZMod R)ˣ) (hu : φ_u u = 1) : (u : ZMod R).val % R' = (1 : ZMod R').val := by
        have hc : ((u : ZMod R).val : ZMod R') = (1 : ZMod R') := by
          have : (φ_u u : ZMod R') = (1 : ZMod R') := by rw [hu]; rfl
          change ZMod.castHom hR'_dvd (ZMod R') (u : ZMod R) = 1 at this
          conv_lhs at this => rw [← ZMod.natCast_zmod_val (u : ZMod R)]
          rwa [map_natCast] at this
        have := congrArg ZMod.val hc
        rwa [ZMod.val_natCast] at this
      have hval : (a : ZMod R).val = (b : ZMod R).val := by
        have ha_eq := (Nat.div_add_mod (a : ZMod R).val R').symm
        have hb_eq := (Nat.div_add_mod (b : ZMod R).val R').symm
        rw [hmod a hfa] at ha_eq
        rw [hmod b hfb] at hb_eq
        change (a : ZMod R).val / R' = (b : ZMod R).val / R' at hab
        rw [ha_eq, hb_eq, hab]
      exact Units.ext (by rw [← ZMod.natCast_zmod_val (a : ZMod R), ← ZMod.natCast_zmod_val (b : ZMod R), hval])
    exact (Finset.card_le_card_of_injOn f hmap hinj).trans_eq (Finset.card_range g)
  have hsum_eq :
      kloostermanSum R (n : ZMod R) 0 =
        (kerSet.card : ℂ) * ∑ v : (ZMod R')ˣ, ZMod.stdAddChar ((n' : ZMod R') * (v : ZMod R')) := by
    unfold kloostermanSum
    simp only [zero_mul, add_zero]
    rw [Finset.sum_congr rfl fun u _ => hterm u]
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := φ_u) (fun _ _ => Finset.mem_univ _)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hconst :
        (∑ u ∈ Finset.univ.filter (fun u : (ZMod R)ˣ => φ_u u = v),
          ZMod.stdAddChar ((n' : ZMod R') * (φ_u u : ZMod R'))) =
        ∑ _u ∈ Finset.univ.filter (fun u : (ZMod R)ˣ => φ_u u = v),
          ZMod.stdAddChar ((n' : ZMod R') * (v : ZMod R')) :=
      Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, hfib_card v]
  have hunit_n' : IsUnit (n' : ZMod R') := by
    by_cases h0 : n' = 0
    · rw [h0, mul_zero] at hn'; exact absurd hn' hn
    · have hu_abs : IsUnit (n'.natAbs : ZMod R') := (ZMod.unitOfCoprime n'.natAbs hcop.symm).isUnit
      have hsign : (n' : ZMod R') = (n'.sign : ZMod R') * (n'.natAbs : ZMod R') := by
        conv_lhs => rw [← Int.sign_mul_natAbs n']
        rw [Int.cast_mul, Int.cast_natCast]
      rw [hsign]
      rcases int_sign_cases h0 with hs | hs
      · rw [hs, Int.cast_one, one_mul]; exact hu_abs
      · rw [hs, Int.cast_neg, Int.cast_one, neg_one_mul]; exact hu_abs.neg
  obtain ⟨u_n, hu_n⟩ := hunit_n'
  have hred :
      (∑ v : (ZMod R')ˣ, ZMod.stdAddChar ((n' : ZMod R') * (v : ZMod R'))) =
        kloostermanSum R' (1 : ZMod R') 0 := by
    unfold kloostermanSum
    simp only [zero_mul, add_zero, one_mul]
    refine Fintype.sum_equiv (Equiv.mulLeft u_n) _ _ fun v => ?_
    change ZMod.stdAddChar ((n' : ZMod R') * (v : ZMod R')) =
      ZMod.stdAddChar (((u_n * v : (ZMod R')ˣ) : ZMod R'))
    rw [Units.val_mul, hu_n]
  have hmu_eq : kloostermanSum R' (1 : ZMod R') 0 = ((ArithmeticFunction.moebius R' : ℤ) : ℂ) := by
    have h1 := WideZero.kloostermanSum_zero_eq_sum_natAbs_divisors R' (by decide : (1 : ℤ) ≠ 0)
    simpa [Int.cast_one] using h1
  rw [hsum_eq, hred, hmu_eq, norm_mul, Complex.norm_natCast, Complex.norm_intCast]
  have hmu_bd : (|(ArithmeticFunction.moebius R' : ℤ)| : ℝ) ≤ 1 := by
    have h1 : |ArithmeticFunction.moebius R'| ≤ 1 := by
      by_cases hsq : Squarefree R'
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, abs_pow, abs_neg, abs_one, one_pow]
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; decide
    exact_mod_cast h1
  calc (kerSet.card : ℝ) * (|(ArithmeticFunction.moebius R' : ℤ)| : ℝ)
      ≤ (g : ℝ) * 1 := mul_le_mul (by exact_mod_cast hker_le) hmu_bd (by positivity) (by positivity)
    _ = (g : ℝ) := mul_one _

theorem norm_kloostermanSum_zero_left_le (R : ℕ) [NeZero R] {n : ℤ} (hn : n ≠ 0) :
    ‖kloostermanSum R 0 (n : ZMod R)‖ ≤ (Nat.gcd R n.natAbs : ℝ) := by
  have heq : kloostermanSum R 0 (n : ZMod R) = kloostermanSum R (n : ZMod R) 0 := by
    unfold kloostermanSum
    refine Fintype.sum_equiv (Equiv.inv (ZMod R)ˣ) _ _ fun u => ?_
    simp [add_comm]
  rw [heq]
  exact norm_kloostermanSum_zero_right_le R hn

private theorem sum_inv_sq_Icc_le (M₀ N : ℕ) (hM₀ : 1 ≤ M₀) :
    (∑ k ∈ Finset.Icc (M₀ + 1) N, ((k : ℝ) ^ 2)⁻¹) ≤ 2 / ((M₀ : ℝ) + 1) := by
  have hM0_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀
  by_cases hle : M₀ + 1 ≤ N
  · have hstep (k : ℕ) (hk : k ∈ Finset.Icc (M₀ + 1) N) :
        ((k : ℝ) ^ 2)⁻¹ ≤ ((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹ := by
      have hk1 : M₀ + 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkm1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
      have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast (by omega : k - 1 + 1 = k)
      have hdiff : ((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹ = (((k - 1 : ℕ) : ℝ) * (k : ℝ))⁻¹ := by
        field_simp [hkm1.ne', hkR.ne']; linarith
      rw [hdiff]
      exact inv_anti₀ (by positivity) (by nlinarith)
    refine (Finset.sum_le_sum hstep).trans ?_
    have htele :
        (∑ k ∈ Finset.Icc (M₀ + 1) N, (((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹)) = (M₀ : ℝ)⁻¹ - (N : ℝ)⁻¹ := by
      have hbij :
          (∑ k ∈ Finset.Icc (M₀ + 1) N, (((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹)) =
            ∑ m ∈ Finset.range (N - M₀), (((M₀ + m : ℕ) : ℝ)⁻¹ - ((M₀ + m + 1 : ℕ) : ℝ)⁻¹) := by
        refine Finset.sum_bij (fun k _ => k - (M₀ + 1)) ?_ ?_ ?_ ?_
        · intro k hk; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk; exact Finset.mem_range.mpr (by omega)
        · intro a ha b hb hab
          have ha1 := (Finset.mem_Icc.mp ha).1; have hb1 := (Finset.mem_Icc.mp hb).1; omega
        · intro m hm; rw [Finset.mem_range] at hm
          exact ⟨M₀ + 1 + m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          have hk1 := (Finset.mem_Icc.mp hk).1
          have h1 : M₀ + (k - (M₀ + 1)) = k - 1 := by omega
          rw [h1, Nat.sub_add_cancel (by omega : 1 ≤ k)]
      rw [hbij]
      have hgen : ∀ n : ℕ,
          (∑ m ∈ Finset.range n, (((M₀ + m : ℕ) : ℝ)⁻¹ - ((M₀ + m + 1 : ℕ) : ℝ)⁻¹)) =
            (M₀ : ℝ)⁻¹ - ((M₀ + n : ℕ) : ℝ)⁻¹ := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, ih]; ring
      rw [hgen (N - M₀), show M₀ + (N - M₀) = N by omega]
    rw [htele]
    have hM1 : (1 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀
    have hle2 : (M₀ : ℝ)⁻¹ ≤ 2 / ((M₀ : ℝ) + 1) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hM0_pos (by positivity)]; linarith
    have hNn : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
    linarith
  · rw [Finset.Icc_eq_empty hle, Finset.sum_empty]; positivity

theorem tsum_inv_one_add_pow4_ne_zero {A : ℝ} (hA : 0 < A) :
    (∑' m : ℤ, if m = 0 then (0 : ℝ) else (1 + A * |(m : ℝ)|)⁻¹ ^ 4) ≤ 8 / A := by
  have hpos_summ : Summable (fun m : ℕ => (1 + A * ((m + 1 : ℕ) : ℝ))⁻¹ ^ 4) := by
    have hbase : Summable (fun m : ℕ => (A ^ 4)⁻¹ * (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
      have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := by
        simpa only [Real.rpow_two] using Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
      exact (h1.comp_injective Nat.succ_injective).mul_left _
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) hbase
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have h1 : A * ((m + 1 : ℕ) : ℝ) ≤ 1 + A * ((m + 1 : ℕ) : ℝ) := by linarith
    have hinv : (1 + A * ((m + 1 : ℕ) : ℝ))⁻¹ ≤ (A * ((m + 1 : ℕ) : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) h1
    have h2 : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) ^ 4 := by
      have hsq : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ hm1
      nlinarith [sq_nonneg ((m + 1 : ℕ) : ℝ)]
    calc (1 + A * ((m + 1 : ℕ) : ℝ))⁻¹ ^ 4
        ≤ (A * ((m + 1 : ℕ) : ℝ))⁻¹ ^ 4 := pow_le_pow_left₀ (by positivity) hinv 4
      _ = (A ^ 4)⁻¹ * (((m + 1 : ℕ) : ℝ) ^ 4)⁻¹ := by rw [mul_inv, mul_pow, inv_pow, inv_pow]
      _ ≤ (A ^ 4)⁻¹ * (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h2) (by positivity)
  have hpos_bd : (∑' m : ℕ, (1 + A * ((m + 1 : ℕ) : ℝ))⁻¹ ^ 4) ≤ 4 / A := by
    by_cases hA1 : 1 ≤ A
    · have hterm (m : ℕ) : (1 + A * ((m + 1 : ℕ) : ℝ))⁻¹ ^ 4 ≤ A⁻¹ * (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
        have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        have hinv : (1 + A * ((m + 1 : ℕ) : ℝ))⁻¹ ≤ (A * ((m + 1 : ℕ) : ℝ))⁻¹ :=
          inv_anti₀ (by positivity) (by linarith)
        have hA4 : A ≤ A ^ 4 := by
          have : (1 : ℝ) ≤ A ^ 3 := one_le_pow₀ hA1
          nlinarith
        have hm24 : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) ^ 4 := by
          have hsq : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ hm1
          nlinarith [sq_nonneg ((m + 1 : ℕ) : ℝ)]
        calc (1 + A * ((m + 1 : ℕ) : ℝ))⁻¹ ^ 4
            ≤ (A * ((m + 1 : ℕ) : ℝ))⁻¹ ^ 4 := pow_le_pow_left₀ (by positivity) hinv 4
          _ = (A ^ 4)⁻¹ * (((m + 1 : ℕ) : ℝ) ^ 4)⁻¹ := by rw [mul_inv, mul_pow, inv_pow, inv_pow]
          _ ≤ A⁻¹ * (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
              mul_le_mul (inv_anti₀ hA hA4) (inv_anti₀ (by positivity) hm24) (by positivity) (by positivity)
      have hs2 : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
        have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := by
          simpa only [Real.rpow_two] using Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
        exact h1.comp_injective Nat.succ_injective
      have hs2_le : (∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) ≤ 2 := by
        refine Real.tsum_le_of_sum_range_le (fun _ => by positivity) fun N => ?_
        cases N with
        | zero => simp
        | succ k =>
          have heq : (∑ m ∈ Finset.range (k + 1), (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) =
              1 + ∑ m ∈ Finset.Icc 2 (k + 1), ((m : ℝ) ^ 2)⁻¹ := by
            rw [Finset.sum_range_succ', add_comm]
            have h0 : (((0 + 1 : ℕ) : ℝ) ^ 2)⁻¹ = 1 := by norm_num
            rw [h0]; congr 1
            refine Finset.sum_bij (fun m _ => m + 2) ?_ ?_ ?_ ?_
            · intro m hm; rw [Finset.mem_range] at hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            · intro a _ b _ hab; omega
            · intro m hm; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
              exact ⟨m - 2, Finset.mem_range.mpr (by omega), by omega⟩
            · intro m _; rfl
          rw [heq]
          have htail := sum_inv_sq_Icc_le 1 (k + 1) le_rfl
          norm_num at htail; linarith
      calc (∑' m : ℕ, (1 + A * ((m + 1 : ℕ) : ℝ))⁻¹ ^ 4)
          ≤ ∑' m : ℕ, A⁻¹ * (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ := hpos_summ.tsum_le_tsum hterm (hs2.mul_left _)
        _ = A⁻¹ * ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ := tsum_mul_left
        _ ≤ A⁻¹ * 2 := by gcongr
        _ ≤ 4 / A := by rw [div_eq_mul_inv]; linarith [inv_pos.mpr hA]
    · push Not at hA1
      set M₀ : ℕ := ⌊A⁻¹⌋₊
      have hM0_pos : 1 ≤ M₀ := Nat.le_floor (by rw [Nat.cast_one, one_le_inv₀ hA]; exact hA1.le)
      have hM0_le : (M₀ : ℝ) ≤ A⁻¹ := Nat.floor_le (by positivity)
      have hM0_gt : A⁻¹ < (M₀ : ℝ) + 1 := Nat.lt_floor_add_one A⁻¹
      refine Real.tsum_le_of_sum_range_le (fun _ => by positivity) fun N => ?_
      have hsplit :
          (∑ m ∈ Finset.range N, (1 + A * ((m + 1 : ℕ) : ℝ))⁻¹ ^ 4) ≤
            (∑ m ∈ (Finset.range N).filter (fun m => m < M₀), (1 : ℝ)) +
            ∑ m ∈ (Finset.range N).filter (fun m => M₀ ≤ m), A⁻¹ ^ 2 * (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun m => m < M₀)]
        refine add_le_add ?_ ?_
        · refine Finset.sum_le_sum fun m _ => ?_
          exact (pow_le_pow_left₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith [show 0 ≤ A * ((m + 1 : ℕ) : ℝ) by positivity])) 4).trans_eq (one_pow 4)
        · have hf : (Finset.range N).filter (fun m => ¬ m < M₀) = (Finset.range N).filter (fun m => M₀ ≤ m) := by
            ext m; simp [not_lt]
          rw [hf]
          refine Finset.sum_le_sum fun m hm => ?_
          have hmM : M₀ ≤ m := (Finset.mem_filter.mp hm).2
          have hAm : (1 : ℝ) ≤ A * ((m + 1 : ℕ) : ℝ) := by
            have h1 : (M₀ : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hmM
            have := mul_le_mul_of_nonneg_left (hM0_gt.le.trans h1) hA.le
            rwa [mul_inv_cancel₀ hA.ne'] at this
          have hinv1 : (1 + A * ((m + 1 : ℕ) : ℝ))⁻¹ ≤ (A * ((m + 1 : ℕ) : ℝ))⁻¹ :=
            inv_anti₀ (by positivity) (by linarith)
          have hpow42 : (A * ((m + 1 : ℕ) : ℝ))⁻¹ ^ 4 ≤ (A * ((m + 1 : ℕ) : ℝ))⁻¹ ^ 2 := by
            have hle1 : (A * ((m + 1 : ℕ) : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hAm
            have h2 : (A * ((m + 1 : ℕ) : ℝ))⁻¹ ^ 2 ≤ 1 := (pow_le_pow_left₀ (by positivity) hle1 2).trans_eq (one_pow 2)
            calc (A * ((m + 1 : ℕ) : ℝ))⁻¹ ^ 4 = (A * ((m + 1 : ℕ) : ℝ))⁻¹ ^ 2 * (A * ((m + 1 : ℕ) : ℝ))⁻¹ ^ 2 := by ring
              _ ≤ (A * ((m + 1 : ℕ) : ℝ))⁻¹ ^ 2 * 1 := by gcongr
              _ = _ := mul_one _
          calc (1 + A * ((m + 1 : ℕ) : ℝ))⁻¹ ^ 4
              ≤ (A * ((m + 1 : ℕ) : ℝ))⁻¹ ^ 4 := pow_le_pow_left₀ (by positivity) hinv1 4
            _ ≤ (A * ((m + 1 : ℕ) : ℝ))⁻¹ ^ 2 := hpow42
            _ = A⁻¹ ^ 2 * (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by rw [mul_inv, mul_pow, inv_pow, inv_pow]
      refine hsplit.trans ?_
      have hpart1 : (∑ _m ∈ (Finset.range N).filter (fun m => m < M₀), (1 : ℝ)) ≤ A⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsub : (Finset.range N).filter (fun m => m < M₀) ⊆ Finset.range M₀ := fun m hm =>
          Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
        have hcard : (((Finset.range N).filter (fun m => m < M₀)).card : ℝ) ≤ (M₀ : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range M₀)
        exact hcard.trans hM0_le
      have hpart2 :
          (∑ m ∈ (Finset.range N).filter (fun m => M₀ ≤ m), A⁻¹ ^ 2 * (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) ≤ 2 * A⁻¹ := by
        rw [← Finset.mul_sum]
        have hbij :
            (∑ m ∈ (Finset.range N).filter (fun m => M₀ ≤ m), (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) ≤
              ∑ k ∈ Finset.Icc (M₀ + 1) N, ((k : ℝ) ^ 2)⁻¹ := by
          have heq :
              (∑ m ∈ (Finset.range N).filter (fun m => M₀ ≤ m), (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) =
              ∑ k ∈ ((Finset.range N).filter (fun m => M₀ ≤ m)).image (fun m : ℕ => m + 1), ((k : ℝ) ^ 2)⁻¹ :=
            (Finset.sum_image (f := fun k : ℕ => ((k : ℝ) ^ 2)⁻¹) (g := fun m : ℕ => m + 1)
              fun a _ b _ hab => by dsimp only at hab; omega).symm
          rw [heq]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun _ _ _ => by positivity)
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
          have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
          have h2 := (Finset.mem_filter.mp hm).2
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have htail := sum_inv_sq_Icc_le M₀ N hM0_pos
        calc A⁻¹ ^ 2 * ∑ m ∈ (Finset.range N).filter (fun m => M₀ ≤ m), (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹
            ≤ A⁻¹ ^ 2 * (2 / ((M₀ : ℝ) + 1)) := by gcongr; exact hbij.trans htail
          _ ≤ A⁻¹ ^ 2 * (2 / A⁻¹) := by gcongr
          _ = 2 * A⁻¹ := by field_simp [hA.ne']
      have : A⁻¹ + 2 * A⁻¹ ≤ 4 / A := by rw [div_eq_mul_inv]; linarith [inv_pos.mpr hA]
      linarith
  have hsplit_z :
      (∑' m : ℤ, if m = 0 then (0 : ℝ) else (1 + A * |(m : ℝ)|)⁻¹ ^ 4) =
        (∑' m : ℕ, (1 + A * ((m + 1 : ℕ) : ℝ))⁻¹ ^ 4) + ∑' m : ℕ, (1 + A * ((m + 1 : ℕ) : ℝ))⁻¹ ^ 4 := by
    let F : ℤ → ℝ := fun m => if m = 0 then (0 : ℝ) else (1 + A * |(m : ℝ)|)⁻¹ ^ 4
    have hpos_eq : ∀ m : ℕ, F ((m + 1 : ℕ) : ℤ) = (1 + A * ((m + 1 : ℕ) : ℝ))⁻¹ ^ 4 := fun m => by
      dsimp only [F]
      have hne : ((m + 1 : ℕ) : ℤ) ≠ 0 := by omega
      rw [ite_eq_right hne, Int.cast_natCast, abs_of_pos (by positivity)]
    have hneg_eq : ∀ m : ℕ, F (-(m + 1 : ℤ)) = (1 + A * ((m + 1 : ℕ) : ℝ))⁻¹ ^ 4 := fun m => by
      dsimp only [F]
      have hne : (-(m + 1 : ℤ)) ≠ 0 := by omega
      rw [ite_eq_right hne, Int.cast_neg, abs_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
        abs_of_pos (by positivity), Nat.cast_add, Nat.cast_one]
    have hs_pos : Summable (fun m : ℕ => F (m : ℤ)) := by
      rw [← summable_nat_add_iff 1]
      exact hpos_summ.congr fun m => (hpos_eq m).symm
    have hs_neg : Summable (fun m : ℕ => F (-(m + 1 : ℤ))) :=
      hpos_summ.congr fun m => (hneg_eq m).symm
    change (∑' m : ℤ, F m) = _
    rw [tsum_of_nat_of_neg_add_one hs_pos hs_neg]
    congr 1
    · rw [hs_pos.tsum_eq_zero_add]
      have hF0 : F 0 = 0 := by simp [F]
      rw [Nat.cast_zero, hF0, zero_add]
      exact tsum_congr hpos_eq
    · exact tsum_congr hneg_eq
  rw [hsplit_z]
  have h48 : 4 / A + 4 / A = 8 / A := by ring
  linarith

theorem sum_gcd_div_Icc_le {X A : ℕ} (hX : 1 ≤ X) (hA : 1 ≤ A) :
    (∑ R ∈ Finset.Icc 1 X, (Nat.gcd R A : ℝ) / (R : ℝ)) ≤
      (A.divisors.card : ℝ) * (1 + Real.log (X : ℝ)) := by
  have hterm (R : ℕ) (hR : R ∈ Finset.Icc 1 X) :
      (Nat.gcd R A : ℝ) / (R : ℝ) ≤
        ∑ d ∈ A.divisors, if d ∣ R then (d : ℝ) / (R : ℝ) else 0 := by
    have hg_mem : Nat.gcd R A ∈ A.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right R A, (Nat.lt_of_lt_of_le Nat.zero_lt_one hA).ne'⟩
    have hle := Finset.single_le_sum (f := fun d => if d ∣ R then (d : ℝ) / (R : ℝ) else 0)
      (fun d _ => by split_ifs <;> positivity) hg_mem
    rwa [ite_eq_left (Nat.gcd_dvd_left R A)] at hle
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_comm]
  have hper_d (d : ℕ) (hd : d ∈ A.divisors) :
      (∑ R ∈ Finset.Icc 1 X, if d ∣ R then (d : ℝ) / (R : ℝ) else 0) ≤ 1 + Real.log (X : ℝ) := by
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    rw [← Finset.sum_filter]
    have hbij :
        (∑ R ∈ (Finset.Icc 1 X).filter (fun R => d ∣ R), (d : ℝ) / (R : ℝ)) =
        ∑ k ∈ Finset.Icc 1 (X / d), ((k : ℝ))⁻¹ := by
      refine Finset.sum_bij (fun R _ => R / d) ?_ ?_ ?_ ?_
      · intro R hR
        have hR1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hR).1).1
        have hR2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hR).1).2
        have hdvd := (Finset.mem_filter.mp hR).2
        have hmul := Nat.mul_div_cancel' hdvd
        have hpos : 0 < R / d := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; omega
        exact Finset.mem_Icc.mpr ⟨hpos, Nat.div_le_div_right hR2⟩
      · intro a ha b hb hab
        have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2
        have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hb).2
        rw [← h1, ← h2, hab]
      · intro k hk
        obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
        refine ⟨d * k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd_pos hk1, ?_⟩, ⟨k, rfl⟩⟩,
          Nat.mul_div_cancel_left k hd_pos⟩
        exact (Nat.mul_le_mul_left d hk2).trans (Nat.mul_div_le X d)
      · intro R hR
        have hmul := Nat.mul_div_cancel' (Finset.mem_filter.mp hR).2
        have hcast : (R : ℝ) = (d : ℝ) * ((R / d : ℕ) : ℝ) := by exact_mod_cast hmul.symm
        rw [hcast, div_mul_eq_div_div, div_self hdR.ne', one_div]
    rw [hbij]
    refine (harmonic_sum_le (X / d)).trans ?_
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have hdiv_le : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.div_le_self X d
    have hmax : max (1 : ℝ) ((X / d : ℕ) : ℝ) ≤ (X : ℝ) := max_le hX1 hdiv_le
    gcongr
  refine (Finset.sum_le_card_nsmul _ _ _ hper_d).trans_eq ?_
  rw [nsmul_eq_mul]

end Bfi47Spec.Watt
end
