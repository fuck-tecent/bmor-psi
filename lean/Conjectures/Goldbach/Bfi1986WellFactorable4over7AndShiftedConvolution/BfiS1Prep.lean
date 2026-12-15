import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiDispS2Core
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiS1KuzPrep

/-!
Layer 2D (`BfiS1Prep`):
Shared analytic & arithmetic preparation for Stage-1 `S_1 - M_1` (`stage1S1GoodBfi - stage1M1GoodBfi`)
for 2-fold BFI `4/7 - ε` and arbitrary nonzero signed `a : ℤ`:
1. Arbitrary-order uniform Mellin–Fourier separation `mellinSepS32` on `[1, 32]` with
   `‖𝓕 (mellinSepS32 y) ξ‖ ≤ C_N / (1 + |ξ|)^N` uniformly in `y, ξ ∈ ℝ`,
2. Exact swap symmetry `stage1S1Good_sub_M1Good_le_odd_k2` reducing `S_1 - M_1` to `Odd k₂'` (⇒ `Odd c₂`),
3. Safe inverse phase `s1InvPhaseBfi`, exact `m`-Poisson + `stage1_reciprocity_ck_bfi` formula,
   flat Archimedean drop `‖crossCuspExp θ - 1‖ ≤ 2 π |θ|`, and `h`-truncation at `H_g`,
4. Exact `b`-Poisson summation into `kloostermanSum`, `kloostermanSum_mul_unit_right`,
   `s1InvPhaseBfi_cancel_gcd`, and `s1InvPhaseBfi_mul_conj_lcm`.
-/

namespace Bfi47

open Finset ArithmeticFunction Filter MeasureTheory Set Goldbach.Dyadic2k.HighModulus
open scoped FourierTransform SchwartzMap Classical

noncomputable section

/-! ### 1. Arbitrary-order uniform Mellin–Fourier separation `mellinSepS32` on `[1, 32]` -/

/-- Smooth bump on `log`-space: `= 1` on `[0, 4]` (covering `log r` for `r ∈ [1, 32]`),
supported in `[-1, 5]`. -/
def bumpLog32 (v : ℝ) : ℝ :=
  Real.smoothTransition (v + 1) * Real.smoothTransition (5 - v)

theorem bumpLog32_eq_one {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 4) : bumpLog32 v = 1 := by
  dsimp only [bumpLog32]
  rw [Real.smoothTransition.one_of_one_le (by linarith [hv.1]),
      Real.smoothTransition.one_of_one_le (by linarith [hv.2]), one_mul]

theorem bumpLog32_eq_zero_of_not_mem {v : ℝ} (hv : v ∉ Set.Icc (-1 : ℝ) 5) : bumpLog32 v = 0 := by
  dsimp only [bumpLog32]
  simp only [Set.mem_Icc, not_and_or, not_le] at hv
  rcases hv with hlt | hgt
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : v + 1 ≤ 0), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 5 - v ≤ 0), mul_zero]

theorem bumpLog32_contDiff : ContDiff ℝ (⊤ : ℕ∞) bumpLog32 :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem bumpLog32_support : Function.support bumpLog32 ⊆ Set.Icc (-1 : ℝ) 5 := by
  intro v hv
  by_contra hnot
  exact hv (bumpLog32_eq_zero_of_not_mem hnot)

/-- Schwartz separation kernel `v ↦ bumpLog32 v * 𝓕 dispPhiS (y * exp (-v))` for any `y : ℝ`. -/
def mellinSepS32 (y : ℝ) : 𝓢(ℝ, ℂ) :=
  let F : 𝓢(ℝ, ℂ) := 𝓕 dispPhiS
  have hcomp : HasCompactSupport (fun v : ℝ => (bumpLog32 v : ℂ) * F (y * Real.exp (-v))) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun v hv =>
      bumpLog32_support fun h0 => hv (by simp [h0])
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ => (bumpLog32 v : ℂ) * F (y * Real.exp (-v))) :=
    (Complex.ofRealCLM.contDiff.comp bumpLog32_contDiff).mul
      ((F.smooth (⊤ : ℕ∞)).comp (contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg)))
  hcomp.toSchwartzMap hsm

theorem mellinSepS32_apply (y v : ℝ) :
    mellinSepS32 y v = (bumpLog32 v : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) (y * Real.exp (-v)) := by
  change (bumpLog32 v : ℂ) * (𝓕 dispPhiS : 𝓢(ℝ, ℂ)) (y * Real.exp (-v)) = _
  rw [SchwartzMap.fourier_coe]

theorem mellinSepS32_eq_zero_of_not_mem (y : ℝ) {v : ℝ} (hv : v ∉ Set.Icc (-1 : ℝ) 5) :
    mellinSepS32 y v = 0 := by
  rw [mellinSepS32_apply, bumpLog32_eq_zero_of_not_mem hv, Complex.ofReal_zero, zero_mul]

/-- Exact multiplicative Mellin–Fourier separation on `r ∈ [1, 32]` for EVERY `y : ℝ`:
`𝓕 dispPhiS (y / r) = ∫ ξ, 𝓕 (mellinSepS32 y) ξ * crossCuspExp (ξ * Real.log r)`. -/
theorem mellinSepS32_eq_fourier_inv (y : ℝ) {r : ℝ} (hr : r ∈ Set.Icc (1 : ℝ) 32) :
    𝓕 (dispPhiS : ℝ → ℂ) (y / r) =
      ∫ ξ : ℝ, 𝓕 (mellinSepS32 y : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log r) := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr.1
  have hlog_mem : Real.log r ∈ Set.Icc (0 : ℝ) 4 := by
    refine ⟨Real.log_nonneg hr.1, ?_⟩
    have h32 : Real.log r ≤ Real.log 32 := Real.log_le_log hr_pos hr.2
    have hlog32 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
      have : (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
      rw [this, Real.log_pow]; norm_num
    have hlog2 : Real.log 2 < 3 / 4 := by linarith only [Real.log_two_lt_d9]
    linarith only [h32, hlog32, hlog2]
  have hval : mellinSepS32 y (Real.log r) = 𝓕 (dispPhiS : ℝ → ℂ) (y / r) := by
    rw [mellinSepS32_apply, bumpLog32_eq_one hlog_mem, Complex.ofReal_one, one_mul,
      Real.exp_neg, Real.exp_log hr_pos, div_eq_mul_inv]
  rw [← hval]
  exact fourier_inv_schwartz (mellinSepS32 y) (Real.log r)

/-- Signed Stirling-like coefficients for `d^k / dv^k [F(y e^{-v})]`. -/
private def stirlingNeg : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => 0
  | n + 1, j + 1 => -(((j + 1 : ℕ) : ℝ) * stirlingNeg n (j + 1) + stirlingNeg n j)

private theorem stirlingNeg_eq_zero_of_lt {n j : ℕ} (h : n < j) : stirlingNeg n j = 0 := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ j' => rfl
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j' =>
      dsimp only [stirlingNeg]
      rw [ih (by omega), ih (by omega)]; ring

private theorem contDiff_infty_iteratedDeriv {F : ℝ → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (j : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv j F) := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using hF
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp ih).2

private theorem iteratedDeriv_comp_mul_exp_neg {F : ℝ → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (y : ℝ) (k : ℕ) :
    ∀ v : ℝ,
      iteratedDeriv k (fun t : ℝ => F (y * Real.exp (-t))) v =
        ∑ j ∈ Finset.range (k + 1),
          (stirlingNeg k j : ℂ) * iteratedDeriv j F (y * Real.exp (-v)) *
            (((y * Real.exp (-v)) ^ j : ℝ) : ℂ) := by
  have harg : ∀ v : ℝ, HasDerivAt (fun t : ℝ => y * Real.exp (-t)) (-(y * Real.exp (-v))) v := by
    intro v
    have h1 : HasDerivAt (fun t : ℝ => -t) (-1 : ℝ) v := (hasDerivAt_id v).neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-v) * (-1)) v := h1.exp
    simpa [mul_comm, mul_left_comm, mul_assoc] using h2.const_mul y
  induction k with
  | zero =>
    intro v; simp [stirlingNeg]
  | succ k ih =>
    intro v
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun t : ℝ => F (y * Real.exp (-t))) =
        fun t : ℝ => ∑ j ∈ Finset.range (k + 1),
          (stirlingNeg k j : ℂ) * iteratedDeriv j F (y * Real.exp (-t)) *
            (((y * Real.exp (-t)) ^ j : ℝ) : ℂ) := funext ih
    rw [hfun]
    have hterm_deriv (j : ℕ) :
        HasDerivAt
          (fun t : ℝ => (stirlingNeg k j : ℂ) * iteratedDeriv j F (y * Real.exp (-t)) *
            (((y * Real.exp (-t)) ^ j : ℝ) : ℂ))
          (-((stirlingNeg k j : ℂ) * iteratedDeriv (j + 1) F (y * Real.exp (-v)) *
              (((y * Real.exp (-v)) ^ (j + 1) : ℝ) : ℂ)) -
            ((j : ℕ) : ℂ) * (stirlingNeg k j : ℂ) * iteratedDeriv j F (y * Real.exp (-v)) *
              (((y * Real.exp (-v)) ^ j : ℝ) : ℂ)) v := by
      have hFj_sm : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv j F) := contDiff_infty_iteratedDeriv hF j
      have hd1 : HasDerivAt (fun t : ℝ => iteratedDeriv j F (y * Real.exp (-t)))
          (iteratedDeriv (j + 1) F (y * Real.exp (-v)) * ((-(y * Real.exp (-v)) : ℝ) : ℂ)) v := by
        have hda : HasDerivAt (iteratedDeriv j F) (iteratedDeriv (j + 1) F (y * Real.exp (-v))) (y * Real.exp (-v)) := by
          rw [iteratedDeriv_succ]
          exact (hFj_sm.differentiable (by decide) _).hasDerivAt
        have hcomp := hda.scomp v (harg v)
        have heq : (-(y * Real.exp (-v))) • iteratedDeriv (j + 1) F (y * Real.exp (-v)) =
            iteratedDeriv (j + 1) F (y * Real.exp (-v)) * ((-(y * Real.exp (-v)) : ℝ) : ℂ) := by
          rw [Complex.real_smul]; ring
        exact heq ▸ hcomp
      have hd2 : HasDerivAt (fun t : ℝ => (((y * Real.exp (-t)) ^ j : ℝ) : ℂ))
          ((((-(j : ℝ)) * (y * Real.exp (-v)) ^ j : ℝ) : ℂ)) v := by
        have hp : HasDerivAt (fun t : ℝ => (y * Real.exp (-t)) ^ j)
            ((j : ℝ) * (y * Real.exp (-v)) ^ (j - 1) * (-(y * Real.exp (-v)))) v := (harg v).pow j
        have heq : (j : ℝ) * (y * Real.exp (-v)) ^ (j - 1) * (-(y * Real.exp (-v))) =
            (-(j : ℝ)) * (y * Real.exp (-v)) ^ j := by
          cases j with
          | zero => simp
          | succ j' => simp only [Nat.add_sub_cancel, pow_succ]; ring
        rw [heq] at hp
        exact hp.ofReal_comp
      have hmul := (hd1.const_mul (stirlingNeg k j : ℂ)).mul hd2
      convert hmul using 1
      push_cast; rw [pow_succ]; push_cast; ring
    have hsum_d := HasDerivAt.fun_sum (u := Finset.range (k + 1)) fun j _ => hterm_deriv j
    rw [hsum_d.deriv, Finset.sum_sub_distrib]
    have hsum1 :
        (∑ j ∈ Finset.range (k + 1),
          -((stirlingNeg k j : ℂ) * iteratedDeriv (j + 1) F (y * Real.exp (-v)) *
            (((y * Real.exp (-v)) ^ (j + 1) : ℝ) : ℂ))) =
        ∑ m ∈ Finset.range (k + 2),
          if m = 0 then 0 else
            -((stirlingNeg k (m - 1) : ℂ) * iteratedDeriv m F (y * Real.exp (-v)) *
              (((y * Real.exp (-v)) ^ m : ℝ) : ℂ)) := by
      symm
      rw [Finset.sum_range_succ']
      simp
    have hsum2 :
        (∑ j ∈ Finset.range (k + 1),
          ((j : ℕ) : ℂ) * (stirlingNeg k j : ℂ) * iteratedDeriv j F (y * Real.exp (-v)) *
            (((y * Real.exp (-v)) ^ j : ℝ) : ℂ)) =
        ∑ m ∈ Finset.range (k + 2),
          ((m : ℕ) : ℂ) * (stirlingNeg k m : ℂ) * iteratedDeriv m F (y * Real.exp (-v)) *
            (((y * Real.exp (-v)) ^ m : ℝ) : ℂ) := by
      symm
      rw [Finset.sum_range_succ, stirlingNeg_eq_zero_of_lt (Nat.lt_succ_self k)]
      simp
    rw [hsum1, hsum2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    cases m with
    | zero => simp [stirlingNeg]
    | succ m' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, stirlingNeg]
      push_cast; ring

/-- Arbitrary-order Fourier IBP on `[-1, 5]`: for any smooth `ψ` supported in `[-1, 5]` and `ξ ≠ 0`,
`∫ e(-ξ v) ψ(v) dv = (-c⁻¹)^m * ∫ e(-ξ v) iteratedDeriv m ψ v dv` with `c = -2 π i ξ`. -/
private theorem fourier_ibp_Icc_neg1_5 {ψ : ℝ → ℂ} (hψ_sm : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_supp : ∀ v ∉ Set.Icc (-1 : ℝ) 5, ψ v = 0) {ξ : ℝ} (hξ : ξ ≠ 0) (m : ℕ) :
    let eξ : ℝ → ℂ := fun v => Complex.exp (-(2 * Real.pi * Complex.I * (v : ℂ) * (ξ : ℂ)))
    let c : ℂ := -(2 * Real.pi * Complex.I * (ξ : ℂ))
    (∫ v : ℝ, eξ v * ψ v) = (-c⁻¹) ^ m * ∫ v : ℝ, eξ v * iteratedDeriv m ψ v := by
  intro eξ c
  have hc_ne : c ≠ 0 := by
    dsimp only [c]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero) (by exact_mod_cast hξ))
  have heξ_deriv : ∀ v : ℝ, HasDerivAt (fun t : ℝ => c⁻¹ * eξ t) (eξ v) v := by
    intro v
    have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c v := by
      simpa using ((hasDerivAt_id v).ofReal_comp).const_mul c
    have h2 : HasDerivAt eξ (eξ v * c) v := by
      have heq : eξ = fun t : ℝ => Complex.exp (c * (t : ℂ)) := by
        funext t; dsimp only [eξ, c]; congr 1; ring
      rw [heq]; exact h1.cexp
    convert h2.const_mul c⁻¹ using 1
    field_simp [hc_ne]
  have hstep : ∀ (f : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) f → (∀ v ∉ Set.Icc (-1 : ℝ) 5, f v = 0) →
      (∫ v : ℝ, eξ v * f v) = (-c⁻¹) * ∫ v : ℝ, eξ v * deriv f v := by
    intro f hf_sm hf_supp
    have hf'_supp : ∀ v ∉ Set.Icc (-1 : ℝ) 5, deriv f v = 0 := by
      intro v hv
      have hev : f =ᶠ[nhds v] 0 := Filter.eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hv) hf_supp
      rw [hev.deriv_eq]; exact deriv_const v (0 : ℂ)
    have hprod_d : ∀ v : ℝ, HasDerivAt (fun t : ℝ => (c⁻¹ * eξ t) * f t)
        (eξ v * f v + c⁻¹ * (eξ v * deriv f v)) v := by
      intro v
      have h := (heξ_deriv v).mul (hf_sm.differentiable (by decide) v).hasDerivAt
      convert h using 1; ring
    have heξ_cont : Continuous eξ := by dsimp only [eξ]; fun_prop
    have hf'_cont : Continuous (deriv f) := hf_sm.continuous_deriv (by simp)
    have hint_sub : ∀ (g : ℝ → ℂ), Continuous g → (∀ v ∉ Set.Icc (-1 : ℝ) 5, g v = 0) →
        (∫ v : ℝ, g v) = ∫ v in (-2 : ℝ)..(6 : ℝ), g v := by
      intro g hg_cont hg_supp
      have h1 : (∫ v : ℝ, g v) = ∫ v in Set.Ioc (-2 : ℝ) 6, g v := by
        symm; refine setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => hg_supp v ?_
        intro hm; apply hv; exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
      rw [h1, intervalIntegral.integral_of_le (by norm_num)]
    have hftc : (∫ v in (-2 : ℝ)..(6 : ℝ), (eξ v * f v + c⁻¹ * (eξ v * deriv f v))) = 0 := by
      have hcont : Continuous (fun v => eξ v * f v + c⁻¹ * (eξ v * deriv f v)) :=
        (heξ_cont.mul hf_sm.continuous).add (continuous_const.mul (heξ_cont.mul hf'_cont))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hprod_d v) (hcont.intervalIntegrable _ _)]
      rw [hf_supp 6 (by norm_num), hf_supp (-2) (by norm_num)]; ring
    have hlin : (∫ v in (-2 : ℝ)..(6 : ℝ), eξ v * f v) +
        c⁻¹ * (∫ v in (-2 : ℝ)..(6 : ℝ), eξ v * deriv f v) = 0 := by
      calc (∫ v in (-2 : ℝ)..(6 : ℝ), eξ v * f v) +
            c⁻¹ * (∫ v in (-2 : ℝ)..(6 : ℝ), eξ v * deriv f v)
          = (∫ v in (-2 : ℝ)..(6 : ℝ), eξ v * f v) +
            ∫ v in (-2 : ℝ)..(6 : ℝ), c⁻¹ * (eξ v * deriv f v) := by
              rw [intervalIntegral.integral_const_mul]
        _ = ∫ v in (-2 : ℝ)..(6 : ℝ), (eξ v * f v + c⁻¹ * (eξ v * deriv f v)) :=
            (intervalIntegral.integral_add
              ((heξ_cont.mul hf_sm.continuous).intervalIntegrable _ _)
              ((continuous_const.mul (heξ_cont.mul hf'_cont)).intervalIntegrable _ _)).symm
        _ = 0 := hftc
    rw [hint_sub (fun v => eξ v * f v) (heξ_cont.mul hf_sm.continuous) (fun v hv => by simp [hf_supp v hv]),
      hint_sub (fun v => eξ v * deriv f v) (heξ_cont.mul hf'_cont) (fun v hv => by simp [hf'_supp v hv])]
    linear_combination hlin
  have hsupp_iter : ∀ n : ℕ, ∀ v ∉ Set.Icc (-1 : ℝ) 5, iteratedDeriv n ψ v = 0 := by
    intro n
    induction n with
    | zero => simpa only [iteratedDeriv_zero] using hψ_supp
    | succ n ih =>
      intro v hv
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv n ψ =ᶠ[nhds v] 0 :=
        Filter.eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hv) ih
      rw [hev.deriv_eq]; exact deriv_const v (0 : ℂ)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ih, pow_succ, mul_assoc]
    congr 1
    rw [hstep (iteratedDeriv m ψ) (contDiff_infty_iteratedDeriv hψ_sm m) (hsupp_iter m)]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun v => by rw [iteratedDeriv_succ])

/-- Arbitrary-order uniform Fourier decay of `mellinSepS32 y`:
for EVERY `N : ℕ`, `∃ C_sep > 0` s.t. `‖𝓕 (mellinSepS32 y) ξ‖ ≤ C_sep / (1 + |ξ|)^N`
COMPLETELY UNIFORMLY in `y, ξ ∈ ℝ`! -/
theorem exists_mellinSepS32_fourier_bound_N (N : ℕ) :
    ∃ C_sep : ℝ, 0 < C_sep ∧ ∀ (y ξ : ℝ),
      ‖𝓕 (mellinSepS32 y : ℝ → ℂ) ξ‖ ≤ C_sep / (1 + |ξ|) ^ N := by
  have hbm_comp : HasCompactSupport (fun v : ℝ => (bumpLog32 v : ℂ)) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun v hv =>
      bumpLog32_support fun h0 => hv (by simp [h0])
  let bS : 𝓢(ℝ, ℂ) := hbm_comp.toSchwartzMap (Complex.ofRealCLM.contDiff.comp bumpLog32_contDiff)
  obtain ⟨B_all, hB_pos, hB⟩ := exists_schwartz_Ck_bound bS N
  have hF_bd_ex : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, ‖iteratedDeriv j (𝓕 (dispPhiS : ℝ → ℂ)) u‖ * |u| ^ j ≤ C := by
    intro j
    obtain ⟨C, hC_pos, hC⟩ := schwartz_fourier_deriv_decay dispPhiS j j
    refine ⟨C, hC_pos, fun u => ?_⟩
    calc ‖iteratedDeriv j (𝓕 (dispPhiS : ℝ → ℂ)) u‖ * |u| ^ j
        ≤ (C / (1 + |u|) ^ j) * |u| ^ j := mul_le_mul_of_nonneg_right (hC u) (by positivity)
      _ = C * (|u| ^ j / (1 + |u|) ^ j) := by ring
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by positivity)).mpr (pow_le_pow_left₀ (abs_nonneg _) (by linarith) j)) hC_pos.le
      _ = C := mul_one C
  choose CF hCF_pos hCF using hF_bd_ex
  let G_bd (k : ℕ) : ℝ := ∑ j ∈ Finset.range (k + 1), |stirlingNeg k j| * CF j
  have hG_nn (k : ℕ) : 0 ≤ G_bd k := Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hCF_pos j).le
  let M_bd (k : ℕ) : ℝ := ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * B_all * G_bd (k - r)
  have hM_nn (k : ℕ) : 0 ≤ M_bd k := Finset.sum_nonneg fun r _ => by have := hG_nn (k - r); positivity
  let C_sep : ℝ := max (2 ^ N * 6 * (M_bd 0 + 1)) (6 * (M_bd N + 1))
  refine ⟨C_sep, lt_of_lt_of_le (by have := hM_nn 0; positivity) (le_max_left _ _), ?_⟩
  intro y ξ
  let F : ℝ → ℂ := 𝓕 (dispPhiS : ℝ → ℂ)
  have hF_sm : ContDiff ℝ (⊤ : ℕ∞) F := by
    have heq : F = (𝓕 dispPhiS : 𝓢(ℝ, ℂ)) := funext fun u => (SchwartzMap.fourier_coe dispPhiS) ▸ rfl
    rw [heq]; exact (𝓕 dispPhiS).smooth (⊤ : ℕ∞)
  let g : ℝ → ℂ := fun v => F (y * Real.exp (-v))
  let Φ : ℝ → ℂ := fun v => mellinSepS32 y v
  have hΦ_eq : Φ = fun v => (bS : ℝ → ℂ) v * g v := funext fun v => mellinSepS32_apply y v
  have hΦ_sm : ContDiff ℝ (⊤ : ℕ∞) Φ := (mellinSepS32 y).smooth (⊤ : ℕ∞)
  have hg_sm : ContDiff ℝ (⊤ : ℕ∞) g := hF_sm.comp (contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg))
  have hb_sm : ContDiff ℝ (⊤ : ℕ∞) (bS : ℝ → ℂ) := bS.smooth (⊤ : ℕ∞)
  have hg_bd (k : ℕ) (v : ℝ) : ‖iteratedDeriv k g v‖ ≤ G_bd k := by
    rw [iteratedDeriv_comp_mul_exp_neg hF_sm y k v]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
      abs_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hCF j (y * Real.exp (-v))) (abs_nonneg _)
  have hΦ_bd (k : ℕ) (hk : k ≤ N) (v : ℝ) : ‖iteratedDeriv k Φ v‖ ≤ M_bd k := by
    rw [hΦ_eq, show (fun v => (bS : ℝ → ℂ) v * g v) = (bS : ℝ → ℂ) * g from rfl,
      iteratedDeriv_mul (hb_sm.contDiffAt.of_le (by simp)) (hg_sm.contDiffAt.of_le (by simp))]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [norm_mul, norm_mul, Complex.norm_natCast, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hB r (hrk.trans hk) v) (hg_bd (k - r) v) (norm_nonneg _) hB_pos.le) (Nat.cast_nonneg _)
  have hsupp_iter : ∀ n : ℕ, ∀ v ∉ Set.Icc (-1 : ℝ) 5, iteratedDeriv n Φ v = 0 := by
    intro n
    induction n with
    | zero => simpa only [iteratedDeriv_zero] using fun v hv => mellinSepS32_eq_zero_of_not_mem y hv
    | succ n ih =>
      intro v hv; rw [iteratedDeriv_succ]
      have hev : iteratedDeriv n Φ =ᶠ[nhds v] 0 :=
        Filter.eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hv) ih
      rw [hev.deriv_eq]; exact deriv_const v (0 : ℂ)
  let eξ : ℝ → ℂ := fun v => Complex.exp (-(2 * Real.pi * Complex.I * (v : ℂ) * (ξ : ℂ)))
  have heξ_norm (v : ℝ) : ‖eξ v‖ = 1 := by
    dsimp only [eξ]
    rw [show -(2 * Real.pi * Complex.I * (v : ℂ) * (ξ : ℂ)) =
      (((-(2 * Real.pi * v * ξ) : ℝ) : ℂ) * Complex.I) by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hF_eq : 𝓕 (mellinSepS32 y : ℝ → ℂ) ξ = ∫ v : ℝ, eξ v * Φ v := by
    rw [Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    change Complex.exp (↑(-2 * Real.pi * (ξ * v)) * Complex.I) * Φ v = eξ v * Φ v
    dsimp only [eξ]; congr 2; push_cast; ring
  have hint_bd (k : ℕ) (hk : k ≤ N) : ‖∫ v : ℝ, eξ v * iteratedDeriv k Φ v‖ ≤ 6 * M_bd k := by
    have hsplit : (∫ v : ℝ, eξ v * iteratedDeriv k Φ v) = ∫ v in Set.Icc (-1 : ℝ) 5, eξ v * iteratedDeriv k Φ v := by
      symm; refine setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => by rw [hsupp_iter k v hv, mul_zero]
    rw [hsplit]
    have hvol : volume.real (Set.Icc (-1 : ℝ) 5) = 6 := by
      rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; norm_num
    refine (norm_setIntegral_le_of_norm_le_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
      fun v _ => by rw [norm_mul, heξ_norm, one_mul]; exact hΦ_bd k hk v).trans_eq ?_
    rw [hvol, mul_comm]
  by_cases hξ1 : |ξ| ≤ 1
  · have hbd0 : ‖𝓕 (mellinSepS32 y : ℝ → ℂ) ξ‖ ≤ 6 * M_bd 0 := by
      rw [hF_eq]; simpa only [iteratedDeriv_zero] using hint_bd 0 (Nat.zero_le N)
    have hpow : (1 + |ξ|) ^ N ≤ (2 : ℝ) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
    calc ‖𝓕 (mellinSepS32 y : ℝ → ℂ) ξ‖ ≤ 6 * M_bd 0 := hbd0
      _ ≤ 6 * (M_bd 0 + 1) := by linarith
      _ = (2 ^ N * 6 * (M_bd 0 + 1)) / (2 : ℝ) ^ N := by field_simp [show (2 : ℝ) ^ N ≠ 0 by positivity]
      _ ≤ (2 ^ N * 6 * (M_bd 0 + 1)) / (1 + |ξ|) ^ N :=
          div_le_div_of_nonneg_left (by have := hM_nn 0; positivity) (by positivity) hpow
      _ ≤ C_sep / (1 + |ξ|) ^ N := div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  · push Not at hξ1
    have hξ_ne : ξ ≠ 0 := fun h0 => by subst h0; simp at hξ1; linarith
    have hibp := fourier_ibp_Icc_neg1_5 hΦ_sm (fun v hv => mellinSepS32_eq_zero_of_not_mem y hv) hξ_ne N
    rw [hF_eq, hibp, norm_mul, norm_pow, norm_neg, norm_inv]
    have hc_norm : ‖-(2 * Real.pi * Complex.I * (ξ : ℂ))‖ = 2 * Real.pi * |ξ| := by
      rw [norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [hc_norm]
    have hge : 1 + |ξ| ≤ 2 * Real.pi * |ξ| := by
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      nlinarith only [hξ1, hpi]
    have hinv_le : ((2 * Real.pi * |ξ|)⁻¹) ^ N ≤ ((1 + |ξ|)⁻¹) ^ N :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) hge) N
    calc ((2 * Real.pi * |ξ|)⁻¹) ^ N * ‖∫ v : ℝ, eξ v * iteratedDeriv N Φ v‖
        ≤ ((1 + |ξ|)⁻¹) ^ N * (6 * M_bd N) := mul_le_mul hinv_le (hint_bd N le_rfl) (norm_nonneg _) (by positivity)
      _ ≤ ((1 + |ξ|)⁻¹) ^ N * (6 * (M_bd N + 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (6 * (M_bd N + 1)) / (1 + |ξ|) ^ N := by rw [inv_pow, div_eq_mul_inv, mul_comm]
      _ ≤ C_sep / (1 + |ξ|) ^ N := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

/-! ### 2. Swap symmetry reducing `stage1S1GoodBfi - stage1M1GoodBfi` to `Odd k₂'` -/

/-- Parity-restricted good `S_1` sum requiring `P_k1 (k₁ / gcd k₁ k₂) ∧ Odd (k₂ / gcd k₁ k₂)`. -/
def stage1S1GoodParBfi (a : ℤ) (M₁ C₀ : ℕ) (Dset Rset : Finset ℕ) (γr : ℕ → ℝ) (K₁ K₂ : ℕ)
    (β : ℕ → ℂ) (P_k1 : ℕ → Prop) : ℂ :=
  ∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
    ((γr r₁ * γr r₂ : ℝ) : ℂ) *
      ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
        ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
          if k₁ ≠ k₂ ∧ Nat.gcd k₁ k₂ < C₀ ∧ k₁ % (d * Nat.gcd r₁ r₂) = k₂ % (d * Nat.gcd r₁ r₂) ∧
              P_k1 (k₁ / Nat.gcd k₁ k₂) ∧ Odd (k₂ / Nat.gcd k₁ k₂) then
            β k₁ * starRingEnd ℂ (β k₂) *
              ∑ m ∈ Finset.Icc 1 (3 * M₁),
                if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                   (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then
                  dispPhiS ((m : ℝ) / (M₁ : ℝ))
                else 0
          else 0

/-- Parity-restricted good `M_1` sum matching `stage1S1GoodParBfi`. -/
def stage1M1GoodParBfi (M₁ C₀ : ℕ) (Dset Rset : Finset ℕ) (γr : ℕ → ℝ) (K₁ K₂ : ℕ)
    (β : ℕ → ℂ) (P_k1 : ℕ → Prop) : ℂ :=
  (M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
    ∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
      let g := Nat.gcd r₁ r₂
      ((γr r₁ * γr r₂ * ((g : ℝ) / ((d : ℝ) * (r₁ : ℝ) * (r₂ : ℝ))) : ℝ) : ℂ) *
        ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
          ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
            if k₁ ≠ k₂ ∧ Nat.gcd k₁ k₂ < C₀ ∧ k₁ % (d * g) = k₂ % (d * g) ∧
                P_k1 (k₁ / Nat.gcd k₁ k₂) ∧ Odd (k₂ / Nat.gcd k₁ k₂) then
              β k₁ * starRingEnd ℂ (β k₂)
            else 0

private theorem fourier_dispPhiS_zero_conj :
    starRingEnd ℂ (𝓕 (dispPhiS : ℝ → ℂ) 0) = 𝓕 (dispPhiS : ℝ → ℂ) 0 := by
  have h1 : 𝓕 (dispPhiS : ℝ → ℂ) 0 = ((∫ x : ℝ, dispPhi x : ℝ) : ℂ) := by
    rw [Real.fourier_eq']
    simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
    have hfun : (fun x : ℝ => (dispPhiS : ℝ → ℂ) x) = fun x => (dispPhi x : ℂ) := funext dispPhiS_apply
    rw [hfun]; exact integral_ofReal
  rw [h1, Complex.conj_ofReal]

set_option maxHeartbeats 600000 in
/-- Swap symmetry: reduces `stage1S1GoodBfi - stage1M1GoodBfi` to TWO sums with `Odd (k₂ / gcd k₁ k₂)`
(namely `P_k1 := fun _ => True` and `P_k1 := Even`)! -/
theorem stage1S1Good_sub_M1Good_le_odd_k2 (a : ℤ) (M₁ C₀ : ℕ) (Dset Rset : Finset ℕ)
    (γr : ℕ → ℝ) (K₁ K₂ : ℕ) (β : ℕ → ℂ) (hK₁ : 1 ≤ K₁) :
    ‖stage1S1GoodBfi a M₁ C₀ Dset Rset γr K₁ K₂ β - stage1M1GoodBfi M₁ C₀ Dset Rset γr K₁ K₂ β‖ ≤
      ‖stage1S1GoodParBfi a M₁ C₀ Dset Rset γr K₁ K₂ β (fun _ => True) -
        stage1M1GoodParBfi M₁ C₀ Dset Rset γr K₁ K₂ β (fun _ => True)‖ +
      ‖stage1S1GoodParBfi a M₁ C₀ Dset Rset γr K₁ K₂ β Even -
        stage1M1GoodParBfi M₁ C₀ Dset Rset γr K₁ K₂ β Even‖ := by
  have hcop_par (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) :
      Odd (k₂ / Nat.gcd k₁ k₂) ∨ (Even (k₂ / Nat.gcd k₁ k₂) ∧ Odd (k₁ / Nat.gcd k₁ k₂)) := by
    by_cases h : Odd (k₂ / Nat.gcd k₁ k₂)
    · exact Or.inl h
    · right
      have hev : Even (k₂ / Nat.gcd k₁ k₂) := Nat.not_odd_iff_even.mp h
      refine ⟨hev, ?_⟩
      by_contra hno
      have hev1 : Even (k₁ / Nat.gcd k₁ k₂) := Nat.not_odd_iff_even.mp hno
      have hcop : (k₁ / Nat.gcd k₁ k₂).Coprime (k₂ / Nat.gcd k₁ k₂) :=
        Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left k₂ (by omega))
      have h2 : 2 ∣ Nat.gcd (k₁ / Nat.gcd k₁ k₂) (k₂ / Nat.gcd k₁ k₂) :=
        Nat.dvd_gcd (even_iff_two_dvd.mp hev1) (even_iff_two_dvd.mp hev)
      rw [hcop.gcd_eq_one] at h2; omega
  have hdisj (k₁ k₂ : ℕ) : ¬ (Odd (k₂ / Nat.gcd k₁ k₂) ∧ Even (k₂ / Nat.gcd k₁ k₂)) :=
    fun ⟨ho, he⟩ => (Nat.not_odd_iff_even.mpr he) ho
  -- Define the complementary `(Even k₂' ∧ Odd k₁')` sums and show they equal the conjugates of `(Odd k₂' ∧ Even k₁')`.
  let S_comp : ℂ :=
    ∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
      ((γr r₁ * γr r₂ : ℝ) : ℂ) *
        ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
          ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
            if k₁ ≠ k₂ ∧ Nat.gcd k₁ k₂ < C₀ ∧ k₁ % (d * Nat.gcd r₁ r₂) = k₂ % (d * Nat.gcd r₁ r₂) ∧
                Even (k₂ / Nat.gcd k₁ k₂) ∧ Odd (k₁ / Nat.gcd k₁ k₂) then
              β k₁ * starRingEnd ℂ (β k₂) *
                ∑ m ∈ Finset.Icc 1 (3 * M₁),
                  if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                     (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then
                    dispPhiS ((m : ℝ) / (M₁ : ℝ))
                  else 0
            else 0
  let M_comp : ℂ :=
    (M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
      ∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
        let g := Nat.gcd r₁ r₂
        ((γr r₁ * γr r₂ * ((g : ℝ) / ((d : ℝ) * (r₁ : ℝ) * (r₂ : ℝ))) : ℝ) : ℂ) *
          ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
            ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
              if k₁ ≠ k₂ ∧ Nat.gcd k₁ k₂ < C₀ ∧ k₁ % (d * g) = k₂ % (d * g) ∧
                  Even (k₂ / Nat.gcd k₁ k₂) ∧ Odd (k₁ / Nat.gcd k₁ k₂) then
                β k₁ * starRingEnd ℂ (β k₂)
              else 0
  have hS_split : stage1S1GoodBfi a M₁ C₀ Dset Rset γr K₁ K₂ β =
      stage1S1GoodParBfi a M₁ C₀ Dset Rset γr K₁ K₂ β (fun _ => True) + S_comp := by
    unfold stage1S1GoodBfi stage1S1GoodParBfi; dsimp only [S_comp]
    simp only [← Finset.sum_add_distrib, ← mul_add]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun k₁ hk₁ => Finset.sum_congr rfl fun k₂ _ => ?_
    have hk₁1 : 1 ≤ k₁ := hK₁.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₁).1).1
    rcases hcop_par k₁ k₂ hk₁1 with hodd | ⟨hev, hodd1⟩
    · have hno : ¬ Even (k₂ / Nat.gcd k₁ k₂) := fun he => hdisj k₁ k₂ ⟨hodd, he⟩
      by_cases hc : k₁ ≠ k₂ ∧ Nat.gcd k₁ k₂ < C₀ ∧ k₁ % (d * Nat.gcd r₁ r₂) = k₂ % (d * Nat.gcd r₁ r₂)
      · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, hc.2.1, hc.2.2, trivial, hodd⟩,
          ite_eq_right (fun h => hno h.2.2.2.1), add_zero]
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩),
          ite_eq_right (fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩), add_zero]
    · have hno : ¬ Odd (k₂ / Nat.gcd k₁ k₂) := fun ho => hdisj k₁ k₂ ⟨ho, hev⟩
      by_cases hc : k₁ ≠ k₂ ∧ Nat.gcd k₁ k₂ < C₀ ∧ k₁ % (d * Nat.gcd r₁ r₂) = k₂ % (d * Nat.gcd r₁ r₂)
      · rw [ite_eq_left hc, ite_eq_right (fun h => hno h.2.2.2.2),
          ite_eq_left ⟨hc.1, hc.2.1, hc.2.2, hev, hodd1⟩, zero_add]
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩),
          ite_eq_right (fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩), add_zero]
  have hM_split : stage1M1GoodBfi M₁ C₀ Dset Rset γr K₁ K₂ β =
      stage1M1GoodParBfi M₁ C₀ Dset Rset γr K₁ K₂ β (fun _ => True) + M_comp := by
    unfold stage1M1GoodBfi stage1M1GoodParBfi; dsimp only [M_comp]
    rw [← mul_add]
    refine congrArg (((M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0) * ·) ?_
    simp only [← Finset.sum_add_distrib, ← mul_add]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun k₁ hk₁ => Finset.sum_congr rfl fun k₂ _ => ?_
    have hk₁1 : 1 ≤ k₁ := hK₁.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₁).1).1
    rcases hcop_par k₁ k₂ hk₁1 with hodd | ⟨hev, hodd1⟩
    · have hno : ¬ Even (k₂ / Nat.gcd k₁ k₂) := fun he => hdisj k₁ k₂ ⟨hodd, he⟩
      by_cases hc : k₁ ≠ k₂ ∧ Nat.gcd k₁ k₂ < C₀ ∧ k₁ % (d * Nat.gcd r₁ r₂) = k₂ % (d * Nat.gcd r₁ r₂)
      · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, hc.2.1, hc.2.2, trivial, hodd⟩,
          ite_eq_right (fun h => hno h.2.2.2.1), add_zero]
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩),
          ite_eq_right (fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩), add_zero]
    · have hno : ¬ Odd (k₂ / Nat.gcd k₁ k₂) := fun ho => hdisj k₁ k₂ ⟨ho, hev⟩
      by_cases hc : k₁ ≠ k₂ ∧ Nat.gcd k₁ k₂ < C₀ ∧ k₁ % (d * Nat.gcd r₁ r₂) = k₂ % (d * Nat.gcd r₁ r₂)
      · rw [ite_eq_left hc, ite_eq_right (fun h => hno h.2.2.2.2),
          ite_eq_left ⟨hc.1, hc.2.1, hc.2.2, hev, hodd1⟩, zero_add]
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩),
          ite_eq_right (fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩), add_zero]
  have hS_conj : S_comp = starRingEnd ℂ (stage1S1GoodParBfi a M₁ C₀ Dset Rset γr K₁ K₂ β Even) := by
    unfold stage1S1GoodParBfi; dsimp only [S_comp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_sum]; simp_rw [map_sum]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
    rw [map_mul, Complex.conj_ofReal, mul_comm (γr r₂) (γr r₁)]
    congr 1
    rw [map_sum]; simp_rw [map_sum]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
    have hcond :
        (k₁ ≠ k₂ ∧ Nat.gcd k₁ k₂ < C₀ ∧ k₁ % (d * Nat.gcd r₁ r₂) = k₂ % (d * Nat.gcd r₁ r₂) ∧
          Even (k₂ / Nat.gcd k₁ k₂) ∧ Odd (k₁ / Nat.gcd k₁ k₂)) ↔
        (k₂ ≠ k₁ ∧ Nat.gcd k₂ k₁ < C₀ ∧ k₂ % (d * Nat.gcd r₂ r₁) = k₁ % (d * Nat.gcd r₂ r₁) ∧
          Even (k₂ / Nat.gcd k₂ k₁) ∧ Odd (k₁ / Nat.gcd k₂ k₁)) := by
      rw [ne_comm, Nat.gcd_comm k₂ k₁, Nat.gcd_comm r₂ r₁, eq_comm]
    rw [apply_ite (starRingEnd ℂ), RingHom.map_zero]
    by_cases hc : k₁ ≠ k₂ ∧ Nat.gcd k₁ k₂ < C₀ ∧ k₁ % (d * Nat.gcd r₁ r₂) = k₂ % (d * Nat.gcd r₁ r₂) ∧
        Even (k₂ / Nat.gcd k₁ k₂) ∧ Odd (k₁ / Nat.gcd k₁ k₂)
    · rw [ite_eq_left hc, ite_eq_left (hcond.mp hc), map_mul, map_mul, RingHomCompTriple.comp_apply,
        RingHom.id_apply, mul_comm (starRingEnd ℂ (β k₂)) (β k₁), map_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [apply_ite (starRingEnd ℂ), RingHom.map_zero, dispPhiS_apply, Complex.conj_ofReal]
      by_cases hm : (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧ (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a))
      · rw [ite_eq_left hm, ite_eq_left hm.symm]
      · rw [ite_eq_right hm, ite_eq_right (fun h => hm h.symm)]
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hcond.mpr h))]
  have hM_conj : M_comp = starRingEnd ℂ (stage1M1GoodParBfi M₁ C₀ Dset Rset γr K₁ K₂ β Even) := by
    unfold stage1M1GoodParBfi; dsimp only [M_comp]
    rw [map_mul, map_mul, map_natCast, fourier_dispPhiS_zero_conj]
    refine congrArg (((M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0) * ·) ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_sum]; simp_rw [map_sum]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
    rw [map_mul, Complex.conj_ofReal, Nat.gcd_comm r₂ r₁]
    have hcoeff : γr r₂ * γr r₁ * ((Nat.gcd r₁ r₂ : ℝ) / ((d : ℝ) * (r₂ : ℝ) * (r₁ : ℝ))) =
        γr r₁ * γr r₂ * ((Nat.gcd r₁ r₂ : ℝ) / ((d : ℝ) * (r₁ : ℝ) * (r₂ : ℝ))) := by ring
    rw [hcoeff]
    congr 1
    rw [map_sum]; simp_rw [map_sum]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
    have hcond :
        (k₁ ≠ k₂ ∧ Nat.gcd k₁ k₂ < C₀ ∧ k₁ % (d * Nat.gcd r₁ r₂) = k₂ % (d * Nat.gcd r₁ r₂) ∧
          Even (k₂ / Nat.gcd k₁ k₂) ∧ Odd (k₁ / Nat.gcd k₁ k₂)) ↔
        (k₂ ≠ k₁ ∧ Nat.gcd k₂ k₁ < C₀ ∧ k₂ % (d * Nat.gcd r₁ r₂) = k₁ % (d * Nat.gcd r₁ r₂) ∧
          Even (k₂ / Nat.gcd k₂ k₁) ∧ Odd (k₁ / Nat.gcd k₂ k₁)) := by
      rw [ne_comm, Nat.gcd_comm k₂ k₁, eq_comm]
    rw [apply_ite (starRingEnd ℂ), RingHom.map_zero]
    by_cases hc : k₁ ≠ k₂ ∧ Nat.gcd k₁ k₂ < C₀ ∧ k₁ % (d * Nat.gcd r₁ r₂) = k₂ % (d * Nat.gcd r₁ r₂) ∧
        Even (k₂ / Nat.gcd k₁ k₂) ∧ Odd (k₁ / Nat.gcd k₁ k₂)
    · rw [ite_eq_left hc, ite_eq_left (hcond.mp hc), map_mul, RingHomCompTriple.comp_apply,
        RingHom.id_apply, mul_comm]
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hcond.mpr h))]
  have hdiff :
      stage1S1GoodBfi a M₁ C₀ Dset Rset γr K₁ K₂ β - stage1M1GoodBfi M₁ C₀ Dset Rset γr K₁ K₂ β =
      (stage1S1GoodParBfi a M₁ C₀ Dset Rset γr K₁ K₂ β (fun _ => True) -
        stage1M1GoodParBfi M₁ C₀ Dset Rset γr K₁ K₂ β (fun _ => True)) +
      starRingEnd ℂ (stage1S1GoodParBfi a M₁ C₀ Dset Rset γr K₁ K₂ β Even -
        stage1M1GoodParBfi M₁ C₀ Dset Rset γr K₁ K₂ β Even) := by
    rw [hS_split, hM_split, hS_conj, hM_conj, map_sub]; ring
  rw [hdiff]
  calc ‖_ + starRingEnd ℂ _‖
      ≤ ‖stage1S1GoodParBfi a M₁ C₀ Dset Rset γr K₁ K₂ β (fun _ => True) -
          stage1M1GoodParBfi M₁ C₀ Dset Rset γr K₁ K₂ β (fun _ => True)‖ +
        ‖starRingEnd ℂ (stage1S1GoodParBfi a M₁ C₀ Dset Rset γr K₁ K₂ β Even -
          stage1M1GoodParBfi M₁ C₀ Dset Rset γr K₁ K₂ β Even)‖ := norm_add_le _ _
    _ = _ := by rw [Complex.norm_conj]

/-! ### 3. Safe modular-inverse phase, `crossCuspExp` flat bound, and exact `m`-Poisson reciprocity -/

/-- Safe `ZMod M` additive phase `e(num * u⁻¹ / M)` avoiding `NeZero M` in types. -/
def s1InvPhaseBfi (M u : ℕ) (num : ℤ) : ℂ :=
  if h : 1 ≤ M ∧ u.Coprime M then
    letI : NeZero M := ⟨by omega⟩
    ZMod.stdAddChar ((num : ZMod M) * (↑(ZMod.unitOfCoprime u h.2)⁻¹ : ZMod M))
  else 0

theorem norm_s1InvPhaseBfi_le_one (M u : ℕ) (num : ℤ) : ‖s1InvPhaseBfi M u num‖ ≤ 1 := by
  unfold s1InvPhaseBfi
  split_ifs with h
  · have : NeZero M := ⟨by omega⟩
    let z : ZMod M := (num : ZMod M) * (↑(ZMod.unitOfCoprime u h.2)⁻¹ : ZMod M)
    change ‖ZMod.stdAddChar z‖ ≤ 1
    rw [← ZMod.natCast_zmod_val z, ← Int.cast_natCast, stdAddChar_intCast_eq_e M (z.val : ℤ), crossCuspExp_norm]
  · simp

theorem s1InvPhaseBfi_eq_of_coprime {M u : ℕ} [NeZero M] (num : ℤ) (hcop : u.Coprime M) :
    s1InvPhaseBfi M u num =
      ZMod.stdAddChar ((num : ZMod M) * (↑(ZMod.unitOfCoprime u hcop)⁻¹ : ZMod M)) := by
  unfold s1InvPhaseBfi
  rw [dite_eq_left ⟨Nat.pos_of_ne_zero (NeZero.ne M), hcop⟩]

theorem s1InvPhaseBfi_eq_zero_of_not_coprime {M u : ℕ} (num : ℤ) (hnc : ¬ u.Coprime M) :
    s1InvPhaseBfi M u num = 0 := by
  unfold s1InvPhaseBfi; exact dite_eq_right fun h => hnc h.2

theorem s1InvPhaseBfi_congr_u {M u₁ u₂ : ℕ} (num : ℤ) (h : u₁ % M = u₂ % M) :
    s1InvPhaseBfi M u₁ num = s1InvPhaseBfi M u₂ num := by
  unfold s1InvPhaseBfi
  have hiff : u₁.Coprime M ↔ u₂.Coprime M := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm u₁ M, Nat.gcd_comm u₂ M,
      Nat.gcd_rec M u₁, Nat.gcd_rec M u₂, h]
  by_cases h1 : 1 ≤ M ∧ u₁.Coprime M
  · have h2 : 1 ≤ M ∧ u₂.Coprime M := ⟨h1.1, hiff.mp h1.2⟩
    rw [dite_eq_left h1, dite_eq_left h2]
    have : NeZero M := ⟨by omega⟩
    congr 2
    have hu : ZMod.unitOfCoprime u₁ h1.2 = ZMod.unitOfCoprime u₂ h2.2 := by
      ext; exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
    rw [hu]
  · rw [dite_eq_right h1, dite_eq_right fun h2 => h1 ⟨h2.1, hiff.mpr h2.2⟩]

/-- Exact common-factor cancellation in `s1InvPhaseBfi`:
`e((g * N') * u⁻¹ / (g * M')) = e(N' * u⁻¹ / M')` whenever `u.Coprime (g * M')`! -/
theorem s1InvPhaseBfi_cancel_gcd {g M' u : ℕ} (hg : 1 ≤ g) (hM' : 1 ≤ M')
    (hcop : u.Coprime (g * M')) (N' : ℤ) :
    s1InvPhaseBfi (g * M') u ((g : ℤ) * N') = s1InvPhaseBfi M' u N' := by
  have : NeZero (g * M') := ⟨by positivity⟩
  have : NeZero M' := ⟨by positivity⟩
  have hcop' : u.Coprime M' := hcop.coprime_dvd_right (dvd_mul_left M' g)
  rw [s1InvPhaseBfi_eq_of_coprime _ hcop, s1InvPhaseBfi_eq_of_coprime _ hcop']
  let v1 : ℕ := (↑(ZMod.unitOfCoprime u hcop)⁻¹ : ZMod (g * M')).val
  let v2 : ℕ := (↑(ZMod.unitOfCoprime u hcop')⁻¹ : ZMod M').val
  have hv1 : (u : ZMod (g * M')) * (v1 : ZMod (g * M')) = 1 := by
    dsimp only [v1]; rw [ZMod.natCast_zmod_val]
    change (ZMod.unitOfCoprime u hcop : ZMod (g * M')) * (↑(ZMod.unitOfCoprime u hcop)⁻¹ : ZMod (g * M')) = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hv2 : (u : ZMod M') * (v2 : ZMod M') = 1 := by
    dsimp only [v2]; rw [ZMod.natCast_zmod_val]
    change (ZMod.unitOfCoprime u hcop' : ZMod M') * (↑(ZMod.unitOfCoprime u hcop')⁻¹ : ZMod M') = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hdiff : (M' : ℤ) ∣ (v1 : ℤ) - (v2 : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hu : IsUnit (u : ZMod M') := (ZMod.isUnit_iff_coprime u M').mpr hcop'
    apply hu.mul_right_eq_zero.mp
    have hv1_M' : ((u * v1 : ℕ) : ZMod M') = 1 := by
      have hZ : ((g * M' : ℕ) : ℤ) ∣ ((u * v1 : ℕ) : ℤ) - 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hv1, sub_self]
      have hM : (M' : ℤ) ∣ ((u * v1 : ℕ) : ℤ) - 1 := dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_left M' g)) hZ
      simpa [sub_eq_zero] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ M').mpr hM
    push_cast at hv1_M' ⊢
    calc (u : ZMod M') * ((v1 : ZMod M') - (v2 : ZMod M'))
        = (u : ZMod M') * (v1 : ZMod M') - (u : ZMod M') * (v2 : ZMod M') := by ring
      _ = 1 - 1 := by rw [hv1_M', hv2]
      _ = 0 := sub_self 1
  obtain ⟨q, hq⟩ := hdiff
  have h1 : ZMod.stdAddChar ((((g : ℤ) * N' : ℤ) : ZMod (g * M')) * (↑(ZMod.unitOfCoprime u hcop)⁻¹ : ZMod (g * M'))) =
      crossCuspExp ((((g : ℤ) * N' * (v1 : ℤ) : ℤ) : ℝ) / ((g * M' : ℕ) : ℝ)) := by
    rw [← stdAddChar_intCast_eq_e (g * M') ((g : ℤ) * N' * (v1 : ℤ))]
    congr 1; push_cast; dsimp only [v1]; rw [ZMod.natCast_zmod_val]
  have h2 : ZMod.stdAddChar ((N' : ZMod M') * (↑(ZMod.unitOfCoprime u hcop')⁻¹ : ZMod M')) =
      crossCuspExp (((N' * (v2 : ℤ) : ℤ) : ℝ) / (M' : ℝ)) := by
    rw [← stdAddChar_intCast_eq_e M' (N' * (v2 : ℤ))]
    congr 1; push_cast; dsimp only [v2]; rw [ZMod.natCast_zmod_val]
  rw [h1, h2]
  have hreal : ((((g : ℤ) * N' * (v1 : ℤ) : ℤ) : ℝ) / ((g * M' : ℕ) : ℝ)) =
      (((N' * (v2 : ℤ) : ℤ) : ℝ) / (M' : ℝ)) + ((N' * q : ℤ) : ℝ) := by
    have hv1R : (v1 : ℝ) = (v2 : ℝ) + (M' : ℝ) * (q : ℝ) := by
      have : (v1 : ℤ) = (v2 : ℤ) + (M' : ℤ) * q := by linarith only [hq]
      exact_mod_cast this
    push_cast; rw [hv1R]
    field_simp [show (g : ℝ) ≠ 0 by positivity, show (M' : ℝ) ≠ 0 by positivity]
  rw [hreal, crossCuspExp_add_int]

/-- Exact phase-difference combination:
`s1InvPhaseBfi M (c * u₁ * b) (N * h₁) * conj(s1InvPhaseBfi M (c * u₂ * b) (N * h₂)) =`
`s1InvPhaseBfi M (c * u₁ * u₂ * b) (N * (u₂ * h₁ - u₁ * h₂))`! -/
theorem s1InvPhaseBfi_mul_conj_lcm {M c u₁ u₂ b : ℕ} (hM : 1 ≤ M)
    (hcop : (c * u₁ * u₂ * b).Coprime M) (N h₁ h₂ : ℤ) :
    s1InvPhaseBfi M (c * u₁ * b) (N * h₁) * starRingEnd ℂ (s1InvPhaseBfi M (c * u₂ * b) (N * h₂)) =
      s1InvPhaseBfi M (c * u₁ * u₂ * b) (N * ((u₂ : ℤ) * h₁ - (u₁ : ℤ) * h₂)) := by
  have : NeZero M := ⟨by omega⟩
  have hcop1 : (c * u₁ * b).Coprime M := hcop.coprime_dvd_left ⟨u₂, by ring⟩
  have hcop2 : (c * u₂ * b).Coprime M := hcop.coprime_dvd_left ⟨u₁, by ring⟩
  rw [s1InvPhaseBfi_eq_of_coprime _ hcop1, s1InvPhaseBfi_eq_of_coprime _ hcop2,
    s1InvPhaseBfi_eq_of_coprime _ hcop]
  have hconj (z : ZMod M) : starRingEnd ℂ (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
    have hz : z = ((z.val : ℤ) : ZMod M) := by simp
    conv_lhs => rw [hz, stdAddChar_intCast_eq_e M (z.val : ℤ), crossCuspExp_conj]
    conv_rhs => rw [hz, ← Int.cast_neg, stdAddChar_intCast_eq_e M (-(z.val : ℤ))]
    congr 1; push_cast; ring
  rw [hconj, ← AddChar.map_add_eq_mul]
  congr 1
  have hu : IsUnit ((c * u₁ * u₂ * b : ℕ) : ZMod M) := (ZMod.isUnit_iff_coprime _ M).mpr hcop
  apply hu.mul_left_cancel
  have hinv_all : ((c * u₁ * u₂ * b : ℕ) : ZMod M) * (↑(ZMod.unitOfCoprime (c * u₁ * u₂ * b) hcop)⁻¹ : ZMod M) = 1 := by
    change (ZMod.unitOfCoprime _ hcop : ZMod M) * (↑(ZMod.unitOfCoprime _ hcop)⁻¹ : ZMod M) = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hinv1 : ((c * u₁ * b : ℕ) : ZMod M) * (↑(ZMod.unitOfCoprime (c * u₁ * b) hcop1)⁻¹ : ZMod M) = 1 := by
    change (ZMod.unitOfCoprime _ hcop1 : ZMod M) * (↑(ZMod.unitOfCoprime _ hcop1)⁻¹ : ZMod M) = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hinv2 : ((c * u₂ * b : ℕ) : ZMod M) * (↑(ZMod.unitOfCoprime (c * u₂ * b) hcop2)⁻¹ : ZMod M) = 1 := by
    change (ZMod.unitOfCoprime _ hcop2 : ZMod M) * (↑(ZMod.unitOfCoprime _ hcop2)⁻¹ : ZMod M) = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have heq1 : ((c * u₁ * u₂ * b : ℕ) : ZMod M) = ((c * u₁ * b : ℕ) : ZMod M) * (u₂ : ZMod M) := by push_cast; ring
  have heq2 : ((c * u₁ * u₂ * b : ℕ) : ZMod M) = ((c * u₂ * b : ℕ) : ZMod M) * (u₁ : ZMod M) := by push_cast; ring
  calc ((c * u₁ * u₂ * b : ℕ) : ZMod M) *
          (((N * h₁ : ℤ) : ZMod M) * (↑(ZMod.unitOfCoprime (c * u₁ * b) hcop1)⁻¹ : ZMod M) +
            -(((N * h₂ : ℤ) : ZMod M) * (↑(ZMod.unitOfCoprime (c * u₂ * b) hcop2)⁻¹ : ZMod M)))
      = ((N * h₁ : ℤ) : ZMod M) * (u₂ : ZMod M) *
          (((c * u₁ * b : ℕ) : ZMod M) * (↑(ZMod.unitOfCoprime (c * u₁ * b) hcop1)⁻¹ : ZMod M)) -
        ((N * h₂ : ℤ) : ZMod M) * (u₁ : ZMod M) *
          (((c * u₂ * b : ℕ) : ZMod M) * (↑(ZMod.unitOfCoprime (c * u₂ * b) hcop2)⁻¹ : ZMod M)) := by
        rw [mul_add, mul_neg, sub_eq_add_neg]
        congr 1
        · rw [heq1]; ring
        · congr 1; rw [heq2]; ring
    _ = ((N * h₁ : ℤ) : ZMod M) * (u₂ : ZMod M) * 1 - ((N * h₂ : ℤ) : ZMod M) * (u₁ : ZMod M) * 1 := by
        rw [hinv1, hinv2]
    _ = ((N * ((u₂ : ℤ) * h₁ - (u₁ : ℤ) * h₂) : ℤ) : ZMod M) * 1 := by push_cast; ring
    _ = ((N * ((u₂ : ℤ) * h₁ - (u₁ : ℤ) * h₂) : ℤ) : ZMod M) *
          (((c * u₁ * u₂ * b : ℕ) : ZMod M) * (↑(ZMod.unitOfCoprime (c * u₁ * u₂ * b) hcop)⁻¹ : ZMod M)) := by
        rw [hinv_all]
    _ = _ := by ring

set_option maxHeartbeats 600000 in
/-- Exact `m`-Poisson + `stage1_reciprocity_ck_bfi` formula for any valid off-diagonal tuple
`(d, g, r₁', r₂', k₁, k₂)`! -/
theorem stage1_m_poisson_reciprocity_diff {a : ℤ} {M₁ d g r₁' r₂' k₁ k₂ : ℕ}
    (hM₁ : 1 ≤ M₁) (hd : 1 ≤ d) (hg : 1 ≤ g) (hr₁' : 1 ≤ r₁') (hr₂' : 1 ≤ r₂')
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hr_cop : r₁'.Coprime r₂')
    (hk₁_cop : k₁.Coprime (d * g * r₁')) (hk₂_cop : k₂.Coprime (d * g * r₂'))
    (hmod : k₁ % (d * g) = k₂ % (d * g)) (hne : k₁ ≠ k₂) :
    let L : ℕ := d * g * r₁' * r₂'
    let c_k : ℕ := Nat.gcd k₁ k₂
    let k₁' : ℕ := k₁ / c_k
    let k₂' : ℕ := k₂ / c_k
    let c₂ : ℕ := Nat.gcd c_k (k₂' ^ c_k)
    let c₁ : ℕ := c_k / c₂
    let k₁_eff : ℕ := c₁ * k₁'
    let k₂_eff : ℕ := c₂ * k₂'
    let M : ℕ := k₁_eff * r₂'
    let f' : ℤ := ((k₁' : ℤ) - (k₂' : ℤ)) / ((d * g : ℕ) : ℤ)
    ((d * g : ℕ) : ℤ) * f' = (k₁' : ℤ) - (k₂' : ℤ) ∧ f' ≠ 0 ∧
    c₁ * c₂ = c_k ∧ c₁.Coprime c₂ ∧ c_k.Coprime L ∧ k₁'.Coprime k₂' ∧
    (r₁' * k₂_eff).Coprime M ∧ (L * k₂_eff).Coprime c₁ ∧ (L * k₁_eff).Coprime c₂ ∧
    ((∑ m ∈ Finset.Icc 1 (3 * M₁),
        if (((d * g * r₁' : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
           (((d * g * r₂' : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then
          dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0) -
      ((((M₁ : ℝ) / (L : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0) =
    ((((M₁ : ℝ) / (L : ℝ)) : ℝ) : ℂ) *
      ∑' h : ℤ, if h ≠ 0 then
        𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / (L : ℝ)) *
        crossCuspExp (((a : ℝ) * (h : ℝ)) / ((k₁ : ℝ) * (L : ℝ))) *
        s1InvPhaseBfi M (r₁' * k₂_eff) (a * f' * h) *
        s1InvPhaseBfi c₁ (L * k₂_eff) ((-a) * h) *
        s1InvPhaseBfi c₂ (L * k₁_eff) ((-a) * h)
      else 0 := by
  intro L c_k k₁' k₂' c₂ c₁ k₁_eff k₂_eff M f'
  obtain ⟨f'₀, b₀, hM_cop, hc₁_cop, hc₂_cop, hM_nz, hc₁_nz, hc₂_nz,
    hc₁_mul, hc₁_cop_c₂, hck_cop_L, hk'_cop, hc₁_pos, hc₂_pos, hk₁'_pos, hk₂'_pos, hM_pos,
    hf'₀_eq, hf'₀_ne, hb₀_lt, hb₀_iff, hphase⟩ :=
    stage1_reciprocity_ck_bfi (a := a) hd hg hr₁' hr₂' hk₁ hk₂ hr_cop hk₁_cop hk₂_cop hmod hne
  have hf'_eq_f'₀ : f' = f'₀ := by
    dsimp only [f']
    have hdg_ne : ((d * g : ℕ) : ℤ) ≠ 0 := by positivity
    have h1 : (k₁' : ℤ) - (k₂' : ℤ) = ((d * g : ℕ) : ℤ) * f'₀ := by push_cast at hf'₀_eq ⊢; exact hf'₀_eq.symm
    rw [h1, Int.mul_ediv_cancel_left f'₀ hdg_ne]
  have hf'_eq : ((d * g : ℕ) : ℤ) * f' = (k₁' : ℤ) - (k₂' : ℤ) := by
    rw [hf'_eq_f'₀]; push_cast at hf'₀_eq ⊢; exact hf'₀_eq
  have hf'_ne : f' ≠ 0 := hf'_eq_f'₀ ▸ hf'₀_ne
  refine ⟨hf'_eq, hf'_ne, hc₁_mul, hc₁_cop_c₂, hck_cop_L, hk'_cop, hM_cop, hc₁_cop, hc₂_cop, ?_⟩
  have hL_pos : 1 ≤ L := by dsimp only [L]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd hg) hr₁') hr₂'
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := by positivity
  have hL_posR : (0 : ℝ) < (L : ℝ) := by positivity
  have hR : ⌈3 * (M₁ : ℝ)⌉₊ ≤ 3 * M₁ := by
    have hcast : 3 * (M₁ : ℝ) = ((3 * M₁ : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, Nat.ceil_natCast]
  have h1 : (∑ m ∈ Finset.Icc 1 (3 * M₁),
      if (((d * g * r₁' : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
         (((d * g * r₂' : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then
        dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0) =
      ∑ m ∈ (Finset.Icc 1 (3 * M₁)).filter (fun m : ℕ => (m : ℤ) ≡ (b₀ : ℤ) [ZMOD L]),
        dispPhiS ((m : ℝ) / (M₁ : ℝ)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h : (m : ℤ) ≡ (b₀ : ℤ) [ZMOD L]
    · rw [ite_eq_left ((hb₀_iff m).mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun hc => h ((hb₀_iff m).mp hc)), ite_eq_right h]
  rw [h1, poisson_Icc_modEq dispPhiS (fun x hx => dispPhiS_eq_zero_of_not_mem hx) hM₁_pos hL_pos hR (b₀ : ℤ)]
  have hsumm_all : Summable (fun h : ℤ =>
      𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / (L : ℝ)) *
        crossCuspExp ((((b₀ : ℤ) * h : ℤ) : ℝ) / (L : ℝ))) := by
    have h1s := (summable_schwartz_fourier_scaled dispPhiS (div_pos hL_posR hM₁_pos)).norm.mul_left ((L : ℝ) / (M₁ : ℝ))
    refine Summable.of_norm_bounded h1s fun h => ?_
    rw [norm_mul, crossCuspExp_norm, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (div_pos hL_posR hM₁_pos)), ← mul_assoc,
      mul_inv_cancel₀ (div_pos hL_posR hM₁_pos).ne', one_mul, div_div_eq_mul_div]
  -- Split `h = 0` from `h ≠ 0` and apply `hphase`!
  have hsplit : (∑' h : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / (L : ℝ)) *
        crossCuspExp ((((b₀ : ℤ) * h : ℤ) : ℝ) / (L : ℝ))) =
      𝓕 (dispPhiS : ℝ → ℂ) 0 +
      ∑' h : ℤ, if h ≠ 0 then
        𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / (L : ℝ)) *
        crossCuspExp ((((b₀ : ℤ) * h : ℤ) : ℝ) / (L : ℝ)) else 0 := by
    have h0 : 𝓕 (dispPhiS : ℝ → ℂ) ((0 : ℤ) * (M₁ : ℝ) / (L : ℝ)) *
        crossCuspExp ((((b₀ : ℤ) * (0 : ℤ) : ℤ) : ℝ) / (L : ℝ)) = 𝓕 (dispPhiS : ℝ → ℂ) 0 := by
      simp [crossCuspExp]
    have hfin0 : Summable (fun h : ℤ => if h = 0 then
        𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / (L : ℝ)) *
          crossCuspExp ((((b₀ : ℤ) * h : ℤ) : ℝ) / (L : ℝ)) else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun h hh => ite_eq_right (by simpa using hh)
    have hnz : Summable (fun h : ℤ => if h ≠ 0 then
        𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / (L : ℝ)) *
          crossCuspExp ((((b₀ : ℤ) * h : ℤ) : ℝ) / (L : ℝ)) else 0) := by
      refine Summable.of_norm_bounded hsumm_all.norm fun h => ?_
      by_cases hh : h ≠ 0
      · rw [ite_eq_left hh]
      · rw [ite_eq_right hh, norm_zero]; exact norm_nonneg _
    have hadd := hfin0.tsum_add hnz
    have hfun_eq : (fun h : ℤ =>
        (if h = 0 then 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / (L : ℝ)) *
          crossCuspExp ((((b₀ : ℤ) * h : ℤ) : ℝ) / (L : ℝ)) else 0) +
        (if h ≠ 0 then 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / (L : ℝ)) *
          crossCuspExp ((((b₀ : ℤ) * h : ℤ) : ℝ) / (L : ℝ)) else 0)) =
        fun h : ℤ => 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / (L : ℝ)) *
          crossCuspExp ((((b₀ : ℤ) * h : ℤ) : ℝ) / (L : ℝ)) := by
      funext h; by_cases hh : h = 0 <;> simp [hh]
    rw [hfun_eq] at hadd
    rw [hadd, tsum_eq_single (0 : ℤ) (fun h hh => ite_eq_right hh), ite_eq_left rfl, h0]
  rw [hsplit, mul_add, add_sub_cancel_left]
  congr 1
  refine tsum_congr fun h => ?_
  by_cases hh : h = 0
  · simp [hh]
  · rw [ite_eq_left hh, ite_eq_left hh]
    have : NeZero M := hM_nz
    have : NeZero c₁ := hc₁_nz
    have : NeZero c₂ := hc₂_nz
    rw [hphase h, ← hf'_eq_f'₀,
      ← s1InvPhaseBfi_eq_of_coprime (a * f' * h) hM_cop,
      ← s1InvPhaseBfi_eq_of_coprime ((-a) * h) hc₁_cop,
      ← s1InvPhaseBfi_eq_of_coprime ((-a) * h) hc₂_cop]
    ring

/-! ### 4. Unified `b`-Poisson summation into `kloostermanSum` and Kloosterman shift -/

/-- Exact unit shift in `kloostermanSum`: for `s.Coprime M`,
`kloostermanSum M j ((s : ZMod M) * B) = kloostermanSum M ((s : ZMod M) * j) B`. -/
theorem kloostermanSum_mul_unit_right {M s : ℕ} [NeZero M] (hs : s.Coprime M) (j B : ZMod M) :
    kloostermanSum M j ((s : ZMod M) * B) = kloostermanSum M ((s : ZMod M) * j) B := by
  unfold kloostermanSum
  let u : (ZMod M)ˣ := ZMod.unitOfCoprime s hs
  have hu_coe : (u : ZMod M) = (s : ZMod M) := ZMod.coe_unitOfCoprime s hs
  refine Finset.sum_bij (fun x _ => u⁻¹ * x) (fun _ _ => Finset.mem_univ _)
    (fun x₁ _ x₂ _ h => mul_left_cancel h)
    (fun y _ => ⟨u * y, Finset.mem_univ _, by simp⟩) (fun x _ => ?_)
  congr 1
  have h1 : (↑(u⁻¹ * x) : ZMod M) = (↑u⁻¹ : ZMod M) * (x : ZMod M) := Units.val_mul u⁻¹ x
  have h2 : (↑(u⁻¹ * x)⁻¹ : ZMod M) = (↑x⁻¹ : ZMod M) * (u : ZMod M) := by
    rw [mul_inv_rev, inv_inv, Units.val_mul]
  rw [h1, h2, ← hu_coe]
  have hu_inv : (u : ZMod M) * (↑u⁻¹ : ZMod M) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  calc j * (x : ZMod M) + (u : ZMod M) * B * (↑x⁻¹ : ZMod M)
      = ((u : ZMod M) * (↑u⁻¹ : ZMod M)) * (j * (x : ZMod M)) + B * ((↑x⁻¹ : ZMod M) * (u : ZMod M)) := by
        rw [hu_inv, one_mul]; ring
    _ = (u : ZMod M) * j * ((↑u⁻¹ : ZMod M) * (x : ZMod M)) + B * ((↑x⁻¹ : ZMod M) * (u : ZMod M)) := by ring

/-- Exact `b`-Poisson summation into `kloostermanSum`:
for all `K₀ ≥ 1`, `M ≥ 1` (`[NeZero M]`), `c_cop.Coprime M`, and `N : ℤ`,
`∑_{b ∈ Icc 1 (3 K₀)} dispPhiS (b / K₀) * s1InvPhaseBfi M (c_cop * b) N =`
`(K₀ / M) * ∑' j : ℤ, 𝓕 dispPhiS (j * K₀ / M) * kloostermanSum M j (N * c_cop⁻¹)`. -/
theorem s1_b_poisson_kloosterman {K₀ M c_cop : ℕ} [NeZero M] (hK₀ : 1 ≤ K₀) (hM : 1 ≤ M)
    (hc_cop : c_cop.Coprime M) (N : ℤ) :
    (∑ b ∈ Finset.Icc 1 (3 * K₀), dispPhiS ((b : ℝ) / (K₀ : ℝ)) * s1InvPhaseBfi M (c_cop * b) N) =
      ((K₀ : ℂ) / (M : ℂ)) *
        ∑' j : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₀ : ℝ) / (M : ℝ)) *
          kloostermanSum M (j : ZMod M)
            ((N : ZMod M) * (↑(ZMod.unitOfCoprime c_cop hc_cop)⁻¹ : ZMod M)) := by
  have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := by positivity
  have hR : ⌈3 * (K₀ : ℝ)⌉₊ ≤ 3 * K₀ := by
    have hcast : 3 * (K₀ : ℝ) = ((3 * K₀ : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, Nat.ceil_natCast]
  set N' : ZMod M := (N : ZMod M) * (↑(ZMod.unitOfCoprime c_cop hc_cop)⁻¹ : ZMod M)
  have hLHS_eq :
      (∑ b ∈ Finset.Icc 1 (3 * K₀), dispPhiS ((b : ℝ) / (K₀ : ℝ)) * s1InvPhaseBfi M (c_cop * b) N) =
      ∑ x : (ZMod M)ˣ, ZMod.stdAddChar (N' * (↑x⁻¹ : ZMod M)) *
        (∑ b ∈ (Finset.Icc 1 (3 * K₀)).filter (fun b : ℕ => (b : ZMod M) = (1 : ZMod M) * (x : ZMod M)),
          dispPhiS ((b : ℝ) / (K₀ : ℝ))) := by
    have hfilt : (∑ b ∈ Finset.Icc 1 (3 * K₀), dispPhiS ((b : ℝ) / (K₀ : ℝ)) * s1InvPhaseBfi M (c_cop * b) N) =
        ∑ b ∈ (Finset.Icc 1 (3 * K₀)).filter (fun b => b.Coprime M),
          dispPhiS ((b : ℝ) / (K₀ : ℝ)) * s1InvPhaseBfi M (c_cop * b) N := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : b.Coprime M
      · rw [ite_eq_left hb]
      · rw [ite_eq_right hb, s1InvPhaseBfi_eq_zero_of_not_coprime _ (fun h => hb (Nat.coprime_mul_iff_left.mp h).2),
          mul_zero]
    rw [hfilt, ← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod M)ˣ))
      (g := fun b => if h : b.Coprime M then ZMod.unitOfCoprime b h else 1) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    have hset : ((Finset.Icc 1 (3 * K₀)).filter (fun b => b.Coprime M)).filter
          (fun b => (if h : b.Coprime M then ZMod.unitOfCoprime b h else 1) = x) =
        (Finset.Icc 1 (3 * K₀)).filter (fun b : ℕ => (b : ZMod M) = (1 : ZMod M) * (x : ZMod M)) := by
      ext b; simp only [Finset.mem_filter, one_mul]
      constructor
      · rintro ⟨⟨hbI, hbcop⟩, hux⟩
        rw [dite_eq_left hbcop] at hux; exact ⟨hbI, by rw [← hux]; rfl⟩
      · rintro ⟨hbI, hbz⟩
        have hbcop : b.Coprime M := (ZMod.isUnit_iff_coprime b M).mp (hbz ▸ x.isUnit)
        refine ⟨⟨hbI, hbcop⟩, ?_⟩
        rw [dite_eq_left hbcop]; ext; exact hbz
    rw [hset]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbz : (b : ZMod M) = (x : ZMod M) := by simpa using (Finset.mem_filter.mp hb).2
    have hbcop : b.Coprime M := (ZMod.isUnit_iff_coprime b M).mp (hbz ▸ x.isUnit)
    have hcb : (c_cop * b).Coprime M := hc_cop.mul_left hbcop
    rw [s1InvPhaseBfi_eq_of_coprime _ hcb, mul_comm]
    congr 2
    have hu_eq : ZMod.unitOfCoprime (c_cop * b) hcb = ZMod.unitOfCoprime c_cop hc_cop * x := by
      ext; simp [ZMod.coe_unitOfCoprime, hbz]
    rw [hu_eq, mul_inv_rev, Units.val_mul]; dsimp only [N']; ring
  have hpk := poisson_kloosterman_shifted dispPhiS (fun x hx => dispPhiS_eq_zero_of_not_mem hx) hK₀_pos hM hR 1 N'
  simp only [Nat.cast_one] at hpk
  rw [hLHS_eq, hpk]
  simp only [one_mul, Complex.ofReal_div, Complex.ofReal_natCast]

/-- Truncation bound for `s1_b_poisson_kloosterman` tail `|j| > J_max`, using the trivial
`‖kloostermanSum M _ _‖ ≤ M` bound (super-fast rapid decay in `N_dec`!). -/
theorem s1_b_poisson_tail_bound {K₀ M J_max N_dec : ℕ} [NeZero M]
    (hK₀ : 1 ≤ K₀) (hM : 1 ≤ M) (hJ : 1 ≤ J_max) (hN : 2 ≤ N_dec) (N' : ZMod M) :
    ∃ C_tr : ℝ, 0 < C_tr ∧
      ‖(∑' j : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₀ : ℝ) / (M : ℝ)) * kloostermanSum M (j : ZMod M) N') -
        (∑ j ∈ Finset.Icc (-(J_max : ℤ)) (J_max : ℤ),
          𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₀ : ℝ) / (M : ℝ)) * kloostermanSum M (j : ZMod M) N')‖ ≤
      C_tr * (M : ℝ) * (((K₀ : ℝ) / (M : ℝ)) * (J_max : ℝ))⁻¹ ^ (N_dec - 1) * ((M : ℝ) / (K₀ : ℝ)) := by
  obtain ⟨C_tr, hCtr_pos, hTrunc⟩ := fourier_tsum_trunc_bound dispPhiS hN
  refine ⟨C_tr, hCtr_pos, ?_⟩
  have hα : (0 : ℝ) < (K₀ : ℝ) / (M : ℝ) := by positivity
  have hkl (j : ℤ) : ‖kloostermanSum M (j : ZMod M) N'‖ ≤ (M : ℝ) := by
    unfold kloostermanSum
    calc _ ≤ ∑ _x : (ZMod M)ˣ, (1 : ℝ) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => by
            let z : ZMod M := (j : ZMod M) * (x : ZMod M) + N' * (↑x⁻¹ : ZMod M)
            change ‖ZMod.stdAddChar z‖ ≤ 1
            rw [← ZMod.natCast_zmod_val z, ← Int.cast_natCast, stdAddChar_intCast_eq_e M (z.val : ℤ), crossCuspExp_norm])
      _ = (Fintype.card (ZMod M)ˣ : ℝ) := by simp
      _ ≤ (M : ℝ) := by rw [ZMod.card_units_eq_totient]; exact_mod_cast Nat.totient_le M
  have h1 := hTrunc hα (by positivity : (0 : ℝ) ≤ (M : ℝ)) hJ (c := fun j => kloostermanSum M (j : ZMod M) N') hkl
  have heq : ∀ j : ℤ, ((j : ℝ) * ((K₀ : ℝ) / (M : ℝ))) = (j : ℝ) * (K₀ : ℝ) / (M : ℝ) := fun j => by ring
  simp_rw [heq] at h1
  refine h1.trans_eq ?_
  rw [one_div_div]

end
end Bfi47
