import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part2Smooth

/-!
`Part2Stage2Smooth`: Smooth dyadic bumps, Mellin/Fourier separation kernels, and Kuznetsov
logarithmic test functions for Part 2 Stage 2 (`Part2DispStage2A/B` and `Part2Kuznetsov`).

Provides:
1. `norm_fourier_le_of_Icc`: uniform `(1 + |ξ|)^{-N}` Fourier decay for compactly supported `C^∞` functions.
2. `mellinSepS128`: uniform Mellin separation of `𝓕 dispPhiS (y / r)` (`r ∈ [1, 128]`), decay independent of `y`.
3. `dyadicBump` & `stage2WeightB`: exact telescoping `C^∞` dyadic partition on `[1, 2^J]` with uniform `C^n` bounds.
4. `fourierSepQS`: Fourier separation of `(dispPhi w / w) * e(ξ log (2 w))` with arbitrary-order decay.
5. `mellinSepExpS`: `C²` Mellin separation of `e(β r)` on `r ∈ [1, 128]` with `(1 + |β|)^2 / (1 + |η|)^2` decay.
6. `exists_stage2_3d_kernel_L1_bound`: joint 3D `L¹` bound `≤ C * (1 + |Λ|)^2` for Stage 2A separation.
7. `kuzPhiLog`, `dispPhiExpS`, and `exists_kuz_2d_kernel_L1_bound`: Stage 2B / Kuznetsov weight separation.
-/

noncomputable section

namespace MaynardPascadi.Part2Stage2Smooth

open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap FourierTransform Real Classical
open Goldbach.Dyadic2k.HighModulus
open MaynardPascadi.Smooth

/-! ### 1. General `N`-fold Fourier decay for compactly supported smooth functions -/

theorem iteratedDeriv_eq_zero_of_not_mem_Icc {a b : ℝ} {f : ℝ → ℂ}
    (hsupp : ∀ v ∉ Set.Icc a b, f v = 0) (n : ℕ) :
    ∀ v ∉ Set.Icc a b, iteratedDeriv n f v = 0 := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hsupp
  | succ n ih =>
    intro v hv
    rw [iteratedDeriv_succ]
    have hopen : IsOpen (Set.Icc a b)ᶜ := isClosed_Icc.isOpen_compl
    have hev : iteratedDeriv n f =ᶠ[nhds v] 0 :=
      Filter.eventually_of_mem (hopen.mem_nhds hv) fun t ht => ih t ht
    rw [hev.deriv_eq]; exact deriv_const v (0 : ℂ)

theorem integrable_iteratedDeriv_of_Icc {a b : ℝ} {f : ℝ → ℂ}
    (hsm : ContDiff ℝ (⊤ : ℕ∞) f) (hsupp : ∀ v ∉ Set.Icc a b, f v = 0) (n : ℕ) :
    Integrable (iteratedDeriv n f) := by
  have hcont : Continuous (iteratedDeriv n f) := hsm.continuous_iteratedDeriv n (by simp)
  have hcomp : HasCompactSupport (iteratedDeriv n f) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun v hv => by
      by_contra hn; exact hv (iteratedDeriv_eq_zero_of_not_mem_Icc hsupp n v hn)
  exact hcont.integrable_of_hasCompactSupport hcomp

theorem fourier_iteratedDeriv_eq {a b : ℝ} {f : ℝ → ℂ}
    (hsm : ContDiff ℝ (⊤ : ℕ∞) f) (hsupp : ∀ v ∉ Set.Icc a b, f v = 0) (n : ℕ) (ξ : ℝ) :
    𝓕 (iteratedDeriv n f) ξ = (2 * ↑Real.pi * Complex.I * (ξ : ℂ)) ^ n * 𝓕 f ξ := by
  induction n with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hi1 : Integrable (iteratedDeriv n f) := integrable_iteratedDeriv_of_Icc hsm hsupp n
    have hi2 : Integrable (deriv (iteratedDeriv n f)) := by
      simpa only [← iteratedDeriv_succ] using integrable_iteratedDeriv_of_Icc hsm hsupp (n + 1)
    have hdiff : Differentiable ℝ (iteratedDeriv n f) :=
      hsm.differentiable_iteratedDeriv n (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))
    rw [Real.fourier_deriv hi1 hdiff hi2]
    dsimp only
    rw [ih, smul_eq_mul, pow_succ]
    ring

theorem norm_fourier_le_of_Icc {a b M0 MN : ℝ} {f : ℝ → ℂ} {N : ℕ}
    (hab : a ≤ b) (hM0_nn : 0 ≤ M0) (hMN_nn : 0 ≤ MN)
    (hsm : ContDiff ℝ (⊤ : ℕ∞) f) (hsupp : ∀ v ∉ Set.Icc a b, f v = 0)
    (h0 : ∀ v : ℝ, ‖f v‖ ≤ M0) (hN : ∀ v : ℝ, ‖iteratedDeriv N f v‖ ≤ MN) (ξ : ℝ) :
    ‖𝓕 f ξ‖ ≤ 2 ^ N * (b - a) * (M0 + MN) / (1 + |ξ|) ^ N := by
  have hint_bd : ∀ (n : ℕ) (M : ℝ), 0 ≤ M → (∀ v, ‖iteratedDeriv n f v‖ ≤ M) →
      ‖𝓕 (iteratedDeriv n f) ξ‖ ≤ (b - a) * M := by
    intro n M hM hbd
    have h1 := VectorFourier.norm_fourierIntegral_le_integral_norm
      Real.fourierChar volume (innerₗ ℝ) (iteratedDeriv n f) ξ
    change ‖𝓕 (iteratedDeriv n f) ξ‖ ≤ ∫ v : ℝ, ‖iteratedDeriv n f v‖ at h1
    have hsplit : (∫ v : ℝ, ‖iteratedDeriv n f v‖) = ∫ v in Set.Icc a b, ‖iteratedDeriv n f v‖ := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_
      rw [iteratedDeriv_eq_zero_of_not_mem_Icc hsupp n v hv, norm_zero]
    have hvol : volume.real (Set.Icc a b) = b - a := by
      rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    have h2 : ∫ v in Set.Icc a b, ‖iteratedDeriv n f v‖ ≤ (b - a) * M := by
      have hi : IntegrableOn (fun v => ‖iteratedDeriv n f v‖) (Set.Icc a b) volume :=
        (integrable_iteratedDeriv_of_Icc hsm hsupp n).norm.integrableOn
      have hconst : IntegrableOn (fun _ : ℝ => M) (Set.Icc a b) volume :=
        integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)
      calc ∫ v in Set.Icc a b, ‖iteratedDeriv n f v‖
          ≤ ∫ _v in Set.Icc a b, M := setIntegral_mono_on hi hconst measurableSet_Icc (fun v _ => hbd v)
        _ = (b - a) * M := by rw [setIntegral_const, smul_eq_mul, hvol]
    exact h1.trans (hsplit ▸ h2)
  have hF0 : ‖𝓕 f ξ‖ ≤ (b - a) * M0 := by
    simpa only [iteratedDeriv_zero] using hint_bd 0 M0 hM0_nn (by simpa only [iteratedDeriv_zero] using h0)
  have hFN : |ξ| ^ N * ‖𝓕 f ξ‖ ≤ (b - a) * MN := by
    have h := hint_bd N MN hMN_nn hN
    rw [fourier_iteratedDeriv_eq hsm hsupp N ξ, norm_mul, norm_pow] at h
    have hnorm_fac : ‖(2 : ℂ) * ↑Real.pi * Complex.I * (ξ : ℂ)‖ = 2 * Real.pi * |ξ| := by
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one, abs_of_pos Real.pi_pos]
    rw [hnorm_fac] at h
    have hge : |ξ| ≤ 2 * Real.pi * |ξ| :=
      le_mul_of_one_le_left (abs_nonneg ξ) (by linarith [Real.pi_gt_three])
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg ξ) hge N) (norm_nonneg _)).trans h
  have hpow : (1 + |ξ|) ^ N ≤ 2 ^ N * (1 + |ξ| ^ N) := by
    by_cases hle : |ξ| ≤ 1
    · calc (1 + |ξ|) ^ N ≤ (2 : ℝ) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
        _ = 2 ^ N * 1 := (mul_one _).symm
        _ ≤ 2 ^ N * (1 + |ξ| ^ N) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    · push Not at hle
      calc (1 + |ξ|) ^ N ≤ (2 * |ξ|) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
        _ = 2 ^ N * |ξ| ^ N := mul_pow 2 |ξ| N
        _ ≤ 2 ^ N * (1 + |ξ| ^ N) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  calc ‖𝓕 f ξ‖ * (1 + |ξ|) ^ N
      ≤ ‖𝓕 f ξ‖ * (2 ^ N * (1 + |ξ| ^ N)) := mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = 2 ^ N * (‖𝓕 f ξ‖ + |ξ| ^ N * ‖𝓕 f ξ‖) := by ring
    _ ≤ 2 ^ N * ((b - a) * M0 + (b - a) * MN) :=
        mul_le_mul_of_nonneg_left (add_le_add hF0 hFN) (by positivity)
    _ = 2 ^ N * (b - a) * (M0 + MN) := by ring

theorem integrable_inv_one_add_abs_sq : Integrable (fun x : ℝ => (1 + |x|)⁻¹ ^ 2) := by
  have h1 : Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹) := integrable_inv_one_add_sq
  have hcont : Continuous (fun x : ℝ => (1 + |x|)⁻¹ ^ 2) :=
    ((continuous_const.add continuous_abs).inv₀ fun x => by change 1 + |x| ≠ 0; linarith [abs_nonneg x]).pow 2
  refine h1.const_mul 2 |>.mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity), inv_pow]
  have hsq : 1 + x ^ 2 ≤ 2 * (1 + |x|) ^ 2 := by
    have : |x| ^ 2 = x ^ 2 := sq_abs x
    nlinarith only [this, abs_nonneg x]
  have h2 : (2 * (1 + |x|) ^ 2)⁻¹ ≤ (1 + x ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq
  rw [mul_inv] at h2; linarith only [h2]

/-! ### 2. `mellinSepS128` (`r ∈ [1, 128]`) with uniform arbitrary-order decay -/

def bumpLog128 (v : ℝ) : ℝ :=
  Real.smoothTransition (v + 1) * Real.smoothTransition (6 - v)

theorem bumpLog128_eq_one {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 5) : bumpLog128 v = 1 := by
  dsimp only [bumpLog128]
  rw [Real.smoothTransition.one_of_one_le (by linarith [hv.1]),
      Real.smoothTransition.one_of_one_le (by linarith [hv.2]), one_mul]

theorem bumpLog128_eq_zero_of_not_mem {v : ℝ} (hv : v ∉ Set.Icc (-1 : ℝ) 6) : bumpLog128 v = 0 := by
  dsimp only [bumpLog128]
  simp only [Set.mem_Icc, not_and_or, not_le] at hv
  rcases hv with hlt | hgt
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : v + 1 ≤ 0), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 6 - v ≤ 0), mul_zero]

theorem bumpLog128_contDiff : ContDiff ℝ (⊤ : ℕ∞) bumpLog128 :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem bumpLog128_support : Function.support bumpLog128 ⊆ Set.Icc (-1 : ℝ) 6 := fun _ hv => by
  by_contra hnot; exact hv (bumpLog128_eq_zero_of_not_mem hnot)

theorem log_mem_Icc_zero_five {r : ℝ} (hr : r ∈ Set.Icc (1 : ℝ) 128) :
    Real.log r ∈ Set.Icc (0 : ℝ) 5 := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr.1
  refine ⟨Real.log_nonneg hr.1, ?_⟩
  have h128 : Real.log r ≤ Real.log 128 := Real.log_le_log hr_pos hr.2
  have hlog128 : Real.log (128 : ℝ) = 7 * Real.log 2 := by
    have : (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) := by norm_num
    rw [this, Real.log_pow]; norm_num
  have hlog2 : Real.log 2 < 7 / 10 := by
    have := Real.log_two_lt_d9
    linarith only [this]
  linarith only [h128, hlog128, hlog2]

def mellinSepS128 (y : ℝ) : 𝓢(ℝ, ℂ) :=
  let F : 𝓢(ℝ, ℂ) := 𝓕 dispPhiS
  have hcomp : HasCompactSupport (fun v : ℝ => (bumpLog128 v : ℂ) * F (y * Real.exp (-v))) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun v hv =>
      bumpLog128_support fun h0 => hv (by simp [h0])
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ => (bumpLog128 v : ℂ) * F (y * Real.exp (-v))) :=
    (Complex.ofRealCLM.contDiff.comp bumpLog128_contDiff).mul
      ((F.smooth (⊤ : ℕ∞)).comp (contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg)))
  hcomp.toSchwartzMap hsm

theorem mellinSepS128_apply (y v : ℝ) :
    mellinSepS128 y v = (bumpLog128 v : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) (y * Real.exp (-v)) := by
  change (bumpLog128 v : ℂ) * (𝓕 dispPhiS : 𝓢(ℝ, ℂ)) (y * Real.exp (-v)) = _
  rw [SchwartzMap.fourier_coe]

theorem mellinSepS128_eq_zero_of_not_mem (y : ℝ) {v : ℝ} (hv : v ∉ Set.Icc (-1 : ℝ) 6) :
    mellinSepS128 y v = 0 := by
  rw [mellinSepS128_apply, bumpLog128_eq_zero_of_not_mem hv, Complex.ofReal_zero, zero_mul]

theorem mellinSepS128_eq_fourier_inv (y : ℝ) {r : ℝ} (hr : r ∈ Set.Icc (1 : ℝ) 128) :
    𝓕 (dispPhiS : ℝ → ℂ) (y / r) =
      ∫ ξ : ℝ, 𝓕 (mellinSepS128 y : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log r) := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr.1
  have hval : mellinSepS128 y (Real.log r) = 𝓕 (dispPhiS : ℝ → ℂ) (y / r) := by
    rw [mellinSepS128_apply, bumpLog128_eq_one (log_mem_Icc_zero_five hr), Complex.ofReal_one, one_mul,
      Real.exp_neg, Real.exp_log hr_pos, div_eq_mul_inv]
  rw [← hval]
  exact fourier_inv_schwartz (mellinSepS128 y) (Real.log r)

private theorem exists_stirling_exp_neg_iteratedDeriv (n : ℕ) :
    ∃ c : ℕ → ℤ, ∀ (F : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) F → ∀ (y v : ℝ),
      iteratedDeriv n (fun t : ℝ => F (y * Real.exp (-t))) v =
        ∑ k ∈ Finset.range (n + 1),
          (c k : ℂ) * (((y * Real.exp (-v) : ℝ) : ℂ) ^ k) *
            iteratedDeriv k F (y * Real.exp (-v)) := by
  induction n with
  | zero =>
    refine ⟨fun _ => 1, fun F _ y v => ?_⟩
    simp [iteratedDeriv_zero]
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    let c' : ℕ → ℤ := fun k =>
      (if k ≤ n then -(k : ℤ) * c k else 0) + (if 1 ≤ k then -c (k - 1) else 0)
    refine ⟨c', fun F hF y v => ?_⟩
    have hfun : iteratedDeriv n (fun t : ℝ => F (y * Real.exp (-t))) =
        fun t => ∑ k ∈ Finset.range (n + 1),
          (c k : ℂ) * (((y * Real.exp (-t) : ℝ) : ℂ) ^ k) *
            iteratedDeriv k F (y * Real.exp (-t)) := by
      funext t; exact hc F hF y t
    rw [iteratedDeriv_succ, hfun]
    have harg_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => y * Real.exp (-s)) (-(y * Real.exp (-t))) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => -s) (-1 : ℝ) t := (hasDerivAt_id t).neg
      have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t := h1.exp
      simpa [mul_comm, mul_left_comm, mul_assoc] using h2.const_mul y
    have hterm_deriv : ∀ k : ℕ,
        HasDerivAt
          (fun t : ℝ => (c k : ℂ) * (((y * Real.exp (-t) : ℝ) : ℂ) ^ k) *
            iteratedDeriv k F (y * Real.exp (-t)))
          ((-(k : ℤ) * c k : ℤ) * (((y * Real.exp (-v) : ℝ) : ℂ) ^ k) *
            iteratedDeriv k F (y * Real.exp (-v)) +
           ((-c k : ℤ) : ℂ) * (((y * Real.exp (-v) : ℝ) : ℂ) ^ (k + 1)) *
            iteratedDeriv (k + 1) F (y * Real.exp (-v))) v := by
      intro k
      have hd_pow : HasDerivAt (fun t : ℝ => (((y * Real.exp (-t) : ℝ) : ℂ) ^ k))
          ((-(k : ℂ)) * (((y * Real.exp (-v) : ℝ) : ℂ) ^ k)) v := by
        have h1 : HasDerivAt (fun t : ℝ => ((y * Real.exp (-t) : ℝ) : ℂ))
            (((-(y * Real.exp (-v) : ℝ)) : ℂ)) v := (harg_deriv v).ofReal_comp
        cases k with
        | zero => simpa only [pow_zero, Nat.cast_zero, neg_zero, zero_mul] using hasDerivAt_const v (1 : ℂ)
        | succ m =>
          have h2 := h1.pow (m + 1)
          convert h2 using 1
          push_cast; ring
      have hd_F : HasDerivAt (fun t : ℝ => iteratedDeriv k F (y * Real.exp (-t)))
          (iteratedDeriv (k + 1) F (y * Real.exp (-v)) * (((-(y * Real.exp (-v) : ℝ)) : ℂ))) v := by
        have hFk_diff : Differentiable ℝ (iteratedDeriv k F) :=
          hF.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))
        have ha : HasDerivAt (iteratedDeriv k F) (deriv (iteratedDeriv k F) (y * Real.exp (-v)))
            (y * Real.exp (-v)) := (hFk_diff _).hasDerivAt
        have h2 := ha.scomp v (harg_deriv v)
        rw [← iteratedDeriv_succ] at h2
        have heq : (-(y * Real.exp (-v))) • iteratedDeriv (k + 1) F (y * Real.exp (-v)) =
            iteratedDeriv (k + 1) F (y * Real.exp (-v)) * (((-(y * Real.exp (-v) : ℝ)) : ℂ)) := by
          rw [Complex.real_smul, Complex.ofReal_neg]; ring
        exact heq ▸ h2
      have hmul := (hd_pow.const_mul (c k : ℂ)).mul hd_F
      convert hmul using 1
      push_cast; ring
    have hsum_d := HasDerivAt.fun_sum (u := Finset.range (n + 1)) fun k _ => hterm_deriv k
    rw [hsum_d.deriv, Finset.sum_add_distrib]
    have hshift :
        (∑ k ∈ Finset.range (n + 1),
          ((-c k : ℤ) : ℂ) * (((y * Real.exp (-v) : ℝ) : ℂ) ^ (k + 1)) *
            iteratedDeriv (k + 1) F (y * Real.exp (-v))) =
        ∑ k ∈ Finset.range (n + 2),
          ((if 1 ≤ k then -c (k - 1) else 0 : ℤ) : ℂ) *
            (((y * Real.exp (-v) : ℝ) : ℂ) ^ k) * iteratedDeriv k F (y * Real.exp (-v)) := by
      conv_rhs => rw [Finset.sum_range_succ', ite_eq_right (show ¬ (1 ≤ 0) by omega)]
      simp only [Int.cast_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ => by
        rw [ite_eq_left (show 1 ≤ k + 1 by omega), Nat.add_sub_cancel]
    have hfirst :
        (∑ k ∈ Finset.range (n + 1),
          ((-(k : ℤ) * c k : ℤ) : ℂ) * (((y * Real.exp (-v) : ℝ) : ℂ) ^ k) *
            iteratedDeriv k F (y * Real.exp (-v))) =
        ∑ k ∈ Finset.range (n + 2),
          ((if k ≤ n then -(k : ℤ) * c k else 0 : ℤ) : ℂ) *
            (((y * Real.exp (-v) : ℝ) : ℂ) ^ k) * iteratedDeriv k F (y * Real.exp (-v)) := by
      conv_rhs => rw [Finset.sum_range_succ, ite_eq_right (show ¬ (n + 1 ≤ n) by omega)]
      simp only [Int.cast_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k hk => by
        rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    rw [hfirst, hshift, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by dsimp only [c']; push_cast; ring

theorem exists_exp_neg_iteratedDeriv_bound (F : 𝓢(ℝ, ℂ)) (n : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ (y v : ℝ),
      ‖iteratedDeriv n (fun t : ℝ => (F : ℝ → ℂ) (y * Real.exp (-t))) v‖ ≤ M := by
  obtain ⟨c, hc⟩ := exists_stirling_exp_neg_iteratedDeriv n
  let M : ℝ := 1 + ∑ k ∈ Finset.range (n + 1), (|(c k : ℝ)| * SchwartzMap.seminorm ℝ k k F)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right
    (Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (apply_nonneg _ _)))
  refine ⟨M, hM_pos, fun y v => ?_⟩
  rw [hc (F : ℝ → ℂ) (F.smooth (⊤ : ℕ∞)) y v]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ‖(c k : ℂ) * (((y * Real.exp (-v) : ℝ) : ℂ) ^ k) *
          iteratedDeriv k (F : ℝ → ℂ) (y * Real.exp (-v))‖ ≤
        |(c k : ℝ)| * SchwartzMap.seminorm ℝ k k F := by
    intro k _
    rw [norm_mul, norm_mul, Complex.norm_intCast, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    have hsem := SchwartzMap.le_seminorm' ℝ k k F (y * Real.exp (-v))
    exact mul_le_mul_of_nonneg_left hsem (abs_nonneg _)
  have hsum := Finset.sum_le_sum hterm
  dsimp only [M]; linarith only [hsum]

theorem exists_mellinSepS128_fourier_decay (N : ℕ) :
    ∃ C_N : ℝ, 0 < C_N ∧ ∀ (y ξ : ℝ),
      ‖𝓕 (mellinSepS128 y : ℝ → ℂ) ξ‖ ≤ C_N / (1 + |ξ|) ^ N := by
  let F : 𝓢(ℝ, ℂ) := 𝓕 dispPhiS
  have hbm_comp : HasCompactSupport (fun v : ℝ => (bumpLog128 v : ℂ)) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun v hv =>
      bumpLog128_support fun h0 => hv (by simp [h0])
  let bS : 𝓢(ℝ, ℂ) := hbm_comp.toSchwartzMap (Complex.ofRealCLM.contDiff.comp bumpLog128_contDiff)
  obtain ⟨B, hB_pos, hB⟩ := exists_schwartz_Ck_bound bS N
  have hMg : ∀ k : ℕ, ∃ M : ℝ, 0 < M ∧ ∀ y v : ℝ,
      ‖iteratedDeriv k (fun t : ℝ => (F : ℝ → ℂ) (y * Real.exp (-t))) v‖ ≤ M :=
    fun k => exists_exp_neg_iteratedDeriv_bound F k
  choose Mf hMf_pos hMf using hMg
  let M0 : ℝ := B * Mf 0
  let MN : ℝ := ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * B * Mf (N - j)
  have hM0_pos : 0 < M0 := mul_pos hB_pos (hMf_pos 0)
  have hMN_nn : 0 ≤ MN := Finset.sum_nonneg fun j _ => by
    have := (hMf_pos (N - j)).le; positivity
  let C_N : ℝ := 2 ^ N * 7 * (M0 + MN)
  refine ⟨C_N, by dsimp only [C_N]; positivity, fun y ξ => ?_⟩
  have hEq : (mellinSepS128 y : ℝ → ℂ) = fun v => (bS : ℝ → ℂ) v * (F : ℝ → ℂ) (y * Real.exp (-v)) := by
    funext v
    rw [mellinSepS128_apply]
    change (bumpLog128 v : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) (y * Real.exp (-v)) =
      (bumpLog128 v : ℂ) * (𝓕 dispPhiS : 𝓢(ℝ, ℂ)) (y * Real.exp (-v))
    rw [SchwartzMap.fourier_coe]
  have h0 : ∀ v : ℝ, ‖(mellinSepS128 y : ℝ → ℂ) v‖ ≤ M0 := fun v => by
    rw [hEq, norm_mul]
    have hb0 : ‖(bS : ℝ → ℂ) v‖ ≤ B := by simpa only [iteratedDeriv_zero] using hB 0 (Nat.zero_le N) v
    have hf0 : ‖(F : ℝ → ℂ) (y * Real.exp (-v))‖ ≤ Mf 0 := by
      simpa only [iteratedDeriv_zero] using hMf 0 y v
    exact mul_le_mul hb0 hf0 (norm_nonneg _) hB_pos.le
  have hN : ∀ v : ℝ, ‖iteratedDeriv N (mellinSepS128 y : ℝ → ℂ) v‖ ≤ MN := fun v => by
    rw [hEq]
    have hg_sm : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (F : ℝ → ℂ) (y * Real.exp (-t))) :=
      (F.smooth (⊤ : ℕ∞)).comp (contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg))
    change ‖iteratedDeriv N ((bS : ℝ → ℂ) * fun t : ℝ => (F : ℝ → ℂ) (y * Real.exp (-t))) v‖ ≤ MN
    rw [iteratedDeriv_mul ((bS.smooth (⊤ : ℕ∞)).contDiffAt.of_le (by simp))
      (hg_sm.contDiffAt.of_le (by simp))]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    have h1 := hB j hjN v
    have h2 := hMf (N - j) y v
    have h3 : (N.choose j : ℝ) * ‖iteratedDeriv j (bS : ℝ → ℂ) v‖ ≤ (N.choose j : ℝ) * B :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    exact mul_le_mul h3 h2 (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hB_pos.le)
  have hbd := norm_fourier_le_of_Icc (a := -1) (b := 6) (by norm_num) hM0_pos.le hMN_nn
    ((mellinSepS128 y).smooth (⊤ : ℕ∞)) (fun v hv => mellinSepS128_eq_zero_of_not_mem y hv) h0 hN ξ
  simpa only [show (6 : ℝ) - (-1 : ℝ) = 7 by norm_num] using hbd

/-! ### 3. Telescoping smooth dyadic partition `dyadicBump` & `stage2WeightB` -/

def dyadicStep (x : ℝ) : ℝ := Real.smoothTransition (2 * x - 1)

def dyadicBump (x : ℝ) : ℝ := dyadicStep x - dyadicStep (x / 2)

theorem dyadicStep_zero_of_le {x : ℝ} (hx : x ≤ 1 / 2) : dyadicStep x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem dyadicStep_one_of_ge {x : ℝ} (hx : 1 ≤ x) : dyadicStep x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem dyadicBump_eq_zero_of_not_mem {x : ℝ} (hx : x ∉ Set.Icc (1 / 2 : ℝ) 2) : dyadicBump x = 0 := by
  dsimp only [dyadicBump]
  simp only [Set.mem_Icc, not_and_or, not_le] at hx
  rcases hx with hlt | hgt
  · rw [dyadicStep_zero_of_le hlt.le, dyadicStep_zero_of_le (by linarith), sub_self]
  · rw [dyadicStep_one_of_ge (by linarith), dyadicStep_one_of_ge (by linarith), sub_self]

theorem dyadicBump_support : Function.support dyadicBump ⊆ Set.Icc (1 / 2 : ℝ) 2 := fun _ hx => by
  by_contra hnot; exact hx (dyadicBump_eq_zero_of_not_mem hnot)

theorem dyadicBump_contDiff : ContDiff ℝ (⊤ : ℕ∞) dyadicBump :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).sub
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem abs_dyadicBump_le_one (x : ℝ) : |dyadicBump x| ≤ 1 := by
  dsimp only [dyadicBump, dyadicStep]
  have h1 := Real.smoothTransition.nonneg (2 * x - 1)
  have h2 := Real.smoothTransition.le_one (2 * x - 1)
  have h3 := Real.smoothTransition.nonneg (2 * (x / 2) - 1)
  have h4 := Real.smoothTransition.le_one (2 * (x / 2) - 1)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem sum_dyadicBump_eq_one (J : ℕ) {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ (2 : ℝ) ^ J) :
    ∑ j ∈ Finset.range (J + 1), dyadicBump (x / (2 : ℝ) ^ j) = 1 := by
  have htele : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), dyadicBump (x / (2 : ℝ) ^ j) =
      dyadicStep x - dyadicStep (x / (2 : ℝ) ^ (n + 1)) := by
    intro n
    induction n with
    | zero => simp [dyadicBump]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp only [dyadicBump]
      have hdiv : x / (2 : ℝ) ^ (m + 1) / 2 = x / (2 : ℝ) ^ (m + 2) := by
        rw [div_div, ← pow_succ]
      rw [hdiv]; ring
  rw [htele J, dyadicStep_one_of_ge hx1]
  have hle : x / (2 : ℝ) ^ (J + 1) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (J + 1)), pow_succ]
    linarith only [hx2]
  rw [dyadicStep_zero_of_le hle, sub_zero]

def uSafe (u : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (1 - Real.smoothTransition (4 * u - 1)) + u * Real.smoothTransition (4 * u - 1)

theorem uSafe_ge (u : ℝ) : (1 / 4 : ℝ) ≤ uSafe u := by
  dsimp only [uSafe]
  have h0 := Real.smoothTransition.nonneg (4 * u - 1)
  have h1 := Real.smoothTransition.le_one (4 * u - 1)
  by_cases hu : u ≤ 1 / 4
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; norm_num
  · push Not at hu; nlinarith only [h0, h1, hu]

theorem uSafe_eq_of_ge {u : ℝ} (hu : 1 / 2 ≤ u) : uSafe u = u := by
  dsimp only [uSafe]
  rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring

theorem uSafe_contDiff : ContDiff ℝ (⊤ : ℕ∞) uSafe := by
  unfold uSafe
  exact (contDiff_const.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop)))).add
    (contDiff_id.mul (Real.smoothTransition.contDiff.comp (by fun_prop)))

def stage2WeightUnit (ξ u : ℝ) : ℂ :=
  (dyadicBump u : ℂ) * crossCuspExp (-ξ * Real.log (uSafe u / 2))

def stage2WeightB (B ξ x : ℝ) : ℂ := stage2WeightUnit ξ (x / B)

theorem stage2WeightUnit_eq_zero_of_not_mem (ξ : ℝ) {u : ℝ} (hu : u ∉ Set.Icc (1 / 2 : ℝ) 2) :
    stage2WeightUnit ξ u = 0 := by
  rw [stage2WeightUnit, dyadicBump_eq_zero_of_not_mem hu, Complex.ofReal_zero, zero_mul]

theorem stage2WeightUnit_eq_of_ge (ξ : ℝ) {u : ℝ} (hu : 1 / 2 ≤ u) :
    stage2WeightUnit ξ u = (dyadicBump u : ℂ) * crossCuspExp (-ξ * Real.log (u / 2)) := by
  rw [stage2WeightUnit, uSafe_eq_of_ge hu]

theorem stage2WeightB_eq_zero_of_not_mem {B : ℝ} (hB : 0 < B) (ξ : ℝ) {x : ℝ}
    (hx : x ∉ Set.Icc (B / 2) (2 * B)) : stage2WeightB B ξ x = 0 := by
  apply stage2WeightUnit_eq_zero_of_not_mem
  intro hmem; apply hx
  exact ⟨(le_div_iff₀ hB).mp hmem.1 |> fun h => by linarith, (div_le_iff₀ hB).mp hmem.2⟩

theorem stage2WeightB_eq_of_pos {B : ℝ} (_hB : 0 < B) (ξ : ℝ) {x : ℝ} (_hx : 0 < x) :
    stage2WeightB B ξ x = (dyadicBump (x / B) : ℂ) * crossCuspExp (-ξ * Real.log (x / (2 * B))) := by
  by_cases hge : 1 / 2 ≤ x / B
  · rw [stage2WeightB, stage2WeightUnit_eq_of_ge ξ hge, div_div, mul_comm B 2]
  · push Not at hge
    have hnot : x / B ∉ Set.Icc (1 / 2 : ℝ) 2 := fun hm => not_lt_of_ge hm.1 hge
    rw [stage2WeightB, stage2WeightUnit_eq_zero_of_not_mem ξ hnot, dyadicBump_eq_zero_of_not_mem hnot,
      Complex.ofReal_zero, zero_mul]

theorem stage2WeightUnit_contDiff (ξ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (stage2WeightUnit ξ) := by
  unfold stage2WeightUnit crossCuspExp
  have hlog : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => Real.log (uSafe u / 2)) :=
    (uSafe_contDiff.div_const 2).log fun u => by linarith [uSafe_ge u]
  have hexp : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ =>
      Complex.exp (2 * ↑Real.pi * Complex.I * (((-ξ * Real.log (uSafe u / 2)) : ℝ) : ℂ))) :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hlog))).cexp
  exact (Complex.ofRealCLM.contDiff.comp dyadicBump_contDiff).mul hexp

theorem stage2WeightB_contDiff {B : ℝ} (ξ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (stage2WeightB B ξ) :=
  (stage2WeightUnit_contDiff ξ).comp (contDiff_id.div_const B)

theorem iteratedDeriv_logPhase_eq (θ : ℝ) (k : ℕ) :
    ∀ u : ℝ, 0 < u →
      iteratedDeriv k (fun t : ℝ => crossCuspExp (θ * Real.log t)) u =
        (∏ j ∈ Finset.range k, ((2 * ↑Real.pi * Complex.I * (θ : ℂ)) - (j : ℂ))) *
          (((u : ℂ)⁻¹) ^ k) * crossCuspExp (θ * Real.log u) := by
  let α : ℂ := 2 * ↑Real.pi * Complex.I * (θ : ℂ)
  have hphase_eq : ∀ t : ℝ, crossCuspExp (θ * Real.log t) =
      Complex.exp (α * (Real.log t : ℂ)) := fun t => by
    dsimp only [α, crossCuspExp]; congr 1; push_cast; ring
  induction k with
  | zero => intro u _; simp
  | succ k ih =>
    intro u hu
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (fun t : ℝ => crossCuspExp (θ * Real.log t)) =ᶠ[nhds u]
        fun t : ℝ => (∏ j ∈ Finset.range k, (α - (j : ℂ))) *
          (((t : ℂ)⁻¹) ^ k) * crossCuspExp (θ * Real.log t) :=
      Filter.eventually_of_mem ((isOpen_Ioi (a := (0 : ℝ))).mem_nhds hu) fun t ht => ih t ht
    rw [hev.deriv_eq]
    have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    have hd_inv : HasDerivAt (fun t : ℝ => ((t : ℂ)⁻¹) ^ k)
        ((-(k : ℂ)) * ((u : ℂ)⁻¹) ^ (k + 1)) u := by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
      have h2 : HasDerivAt (fun t : ℝ => (t : ℂ)⁻¹) (-(1 : ℂ) / (u : ℂ) ^ 2) u := h1.inv hu_ne
      cases k with
      | zero => simpa only [pow_zero, Nat.cast_zero, neg_zero, zero_mul] using hasDerivAt_const u (1 : ℂ)
      | succ m =>
        have h3 := h2.pow (m + 1)
        convert h3 using 1
        rw [Nat.add_sub_cancel, div_eq_mul_inv, show ((u : ℂ) ^ 2)⁻¹ = ((u : ℂ)⁻¹) ^ 2 by rw [inv_pow]]; ring
    have hd_exp : HasDerivAt (fun t : ℝ => crossCuspExp (θ * Real.log t))
        (α * (u : ℂ)⁻¹ * crossCuspExp (θ * Real.log u)) u := by
      simp_rw [hphase_eq]
      have hlog : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu.ne'
      have h3 : HasDerivAt (fun t : ℝ => α * (Real.log t : ℂ)) (α * (u : ℂ)⁻¹) u := by
        simpa only [Complex.ofReal_inv] using hlog.ofReal_comp.const_mul α
      convert h3.cexp using 1; ring
    have hmul := (hd_inv.const_mul (∏ j ∈ Finset.range k, (α - (j : ℂ)))).mul hd_exp
    have hfun_eq : (fun t : ℝ => (∏ j ∈ Finset.range k, (α - (j : ℂ))) * (((t : ℂ)⁻¹) ^ k) *
          crossCuspExp (θ * Real.log t)) =
        ((fun y : ℝ => (∏ j ∈ Finset.range k, (α - (j : ℂ))) * (((y : ℂ)⁻¹) ^ k)) *
          fun t : ℝ => crossCuspExp (θ * Real.log t)) := rfl
    rw [hfun_eq, hmul.deriv, Finset.prod_range_succ]; ring

private theorem norm_iteratedDeriv_mul_logPhase_le {g : 𝓢(ℝ, ℂ)} {a b : ℝ} (ha : 1 / 2 ≤ a) (_hab : a ≤ b)
    (hsupp : ∀ u ∉ Set.Icc a b, (g : ℝ → ℂ) u = 0) (n : ℕ) :
    ∃ C_n : ℝ, 0 < C_n ∧ ∀ (θ : ℝ) (k : ℕ), k ≤ n → ∀ u : ℝ,
      ‖iteratedDeriv k (fun t : ℝ => (g : ℝ → ℂ) t * crossCuspExp (θ * Real.log (uSafe t))) u‖ ≤
        C_n * (1 + |θ|) ^ n := by
  obtain ⟨D, hD_pos, hD⟩ := exists_schwartz_Ck_bound g n
  let C_n : ℝ := D * (2 : ℝ) ^ n * (2 * Real.pi + (n : ℝ) + 1) ^ n * (2 : ℝ) ^ n
  refine ⟨C_n, by dsimp only [C_n]; positivity, fun θ k hk u => ?_⟩
  by_cases hu : u ∈ Set.Icc a b
  · have hu_pos : 0 < u := by linarith [hu.1, ha]
    have hev : (fun t : ℝ => (g : ℝ → ℂ) t * crossCuspExp (θ * Real.log (uSafe t))) =ᶠ[nhds u]
        fun t : ℝ => (g : ℝ → ℂ) t * crossCuspExp (θ * Real.log t) := by
      refine Filter.eventually_of_mem ((isOpen_Ioi (a := (1 / 3 : ℝ))).mem_nhds
        (Set.mem_Ioi.mpr (by linarith [hu.1, ha]))) fun t ht => ?_
      dsimp only
      by_cases ht12 : 1 / 2 ≤ t
      · rw [uSafe_eq_of_ge ht12]
      · push Not at ht12
        have hnot : t ∉ Set.Icc a b := fun h => not_lt_of_ge (ha.trans h.1) ht12
        rw [hsupp t hnot, zero_mul, zero_mul]
    have hphase_at : ContDiffAt ℝ k (fun t : ℝ => crossCuspExp (θ * Real.log t)) u := by
      unfold crossCuspExp
      exact (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp u
        (contDiffAt_const.mul (contDiffAt_id.log hu_pos.ne')))).cexp
    rw [hev.iteratedDeriv_eq]
    change ‖iteratedDeriv k ((g : ℝ → ℂ) * fun t : ℝ => crossCuspExp (θ * Real.log t)) u‖ ≤ C_n * (1 + |θ|) ^ n
    rw [iteratedDeriv_mul ((g.smooth (⊤ : ℕ∞)).contDiffAt.of_le (by simp)) hphase_at]
    refine (norm_sum_le _ _).trans ?_
    have hu_inv : u⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ hu_pos]; linarith [hu.1, ha]
    have hterm : ∀ j ∈ Finset.range (k + 1),
        ‖(k.choose j : ℂ) * iteratedDeriv j (g : ℝ → ℂ) u *
            iteratedDeriv (k - j) (fun t : ℝ => crossCuspExp (θ * Real.log t)) u‖ ≤
          (k.choose j : ℝ) * (D * (2 * Real.pi + (n : ℝ) + 1) ^ n * (2 : ℝ) ^ n * (1 + |θ|) ^ n) := by
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [iteratedDeriv_logPhase_eq θ (k - j) u hu_pos, norm_mul, norm_mul, norm_mul, norm_mul,
        Complex.norm_natCast, crossCuspExp_norm, mul_one, norm_pow, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hu_pos, norm_prod]
      have hDj : ‖iteratedDeriv j (g : ℝ → ℂ) u‖ ≤ D := hD j (hjk.trans hk) u
      have hprod_le : ∏ i ∈ Finset.range (k - j),
          ‖2 * ↑Real.pi * Complex.I * (θ : ℂ) - (i : ℂ)‖ ≤
          ((2 * Real.pi + (n : ℝ) + 1) * (1 + |θ|)) ^ (k - j) := by
        calc ∏ i ∈ Finset.range (k - j), ‖2 * ↑Real.pi * Complex.I * (θ : ℂ) - (i : ℂ)‖
            ≤ ∏ _i ∈ Finset.range (k - j), ((2 * Real.pi + (n : ℝ) + 1) * (1 + |θ|)) := by
              refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i hi => ?_)
              have hi_le : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show i ≤ n by
                have := Finset.mem_range.mp hi; omega)
              have h1 : ‖2 * ↑Real.pi * Complex.I * (θ : ℂ)‖ = 2 * Real.pi * |θ| := by
                simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
                  Complex.norm_I, mul_one, abs_of_pos Real.pi_pos]
              have h2 : ‖2 * ↑Real.pi * Complex.I * (θ : ℂ) - (i : ℂ)‖ ≤ 2 * Real.pi * |θ| + (n : ℝ) := by
                calc _ ≤ ‖2 * ↑Real.pi * Complex.I * (θ : ℂ)‖ + ‖(i : ℂ)‖ := norm_sub_le _ _
                  _ = 2 * Real.pi * |θ| + (i : ℝ) := by rw [h1, Complex.norm_natCast]
                  _ ≤ 2 * Real.pi * |θ| + (n : ℝ) := by linarith
              have hpi := Real.pi_pos.le
              nlinarith only [h2, abs_nonneg θ, hpi, Nat.cast_nonneg (α := ℝ) n]
          _ = _ := by rw [Finset.prod_const, Finset.card_range]
      have hprod_n : ((2 * Real.pi + (n : ℝ) + 1) * (1 + |θ|)) ^ (k - j) ≤
          (2 * Real.pi + (n : ℝ) + 1) ^ n * (1 + |θ|) ^ n := by
        rw [← mul_pow]
        have hge1 : (1 : ℝ) ≤ (2 * Real.pi + (n : ℝ) + 1) * (1 + |θ|) := by
          have hpi := Real.pi_pos.le; nlinarith only [abs_nonneg θ, hpi, Nat.cast_nonneg (α := ℝ) n]
        exact pow_le_pow_right₀ hge1 (by omega)
      have hinv_n : (u⁻¹) ^ (k - j) ≤ (2 : ℝ) ^ n :=
        (pow_le_pow_left₀ (by positivity) hu_inv (k - j)).trans (pow_le_pow_right₀ (by norm_num) (by omega))
      rw [← mul_assoc]
      calc (k.choose j : ℝ) * ‖iteratedDeriv j (g : ℝ → ℂ) u‖ *
            (∏ i ∈ Finset.range (k - j), ‖2 * ↑Real.pi * Complex.I * (θ : ℂ) - (i : ℂ)‖) * (u⁻¹) ^ (k - j)
          ≤ (k.choose j : ℝ) * D * ((2 * Real.pi + (n : ℝ) + 1) ^ n * (1 + |θ|) ^ n) * (2 : ℝ) ^ n :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hDj (Nat.cast_nonneg _)) (hprod_le.trans hprod_n)
              (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)) hinv_n (by positivity) (by positivity)
        _ = (k.choose j : ℝ) * (D * (2 * Real.pi + (n : ℝ) + 1) ^ n * (2 : ℝ) ^ n * (1 + |θ|) ^ n) := by ring
    calc _ ≤ ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) * (D * (2 * Real.pi + (n : ℝ) + 1) ^ n * (2 : ℝ) ^ n * (1 + |θ|) ^ n) :=
          Finset.sum_le_sum hterm
      _ = (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ)) *
            (D * (2 * Real.pi + (n : ℝ) + 1) ^ n * (2 : ℝ) ^ n * (1 + |θ|) ^ n) := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 : ℝ) ^ n * (D * (2 * Real.pi + (n : ℝ) + 1) ^ n * (2 : ℝ) ^ n * (1 + |θ|) ^ n) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hsum_c : (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ)) = (2 : ℝ) ^ k := by
            exact_mod_cast Nat.sum_range_choose k
          rw [hsum_c]; exact pow_le_pow_right₀ (by norm_num) hk
      _ = C_n * (1 + |θ|) ^ n := by dsimp only [C_n]; ring
  · rw [iteratedDeriv_eq_zero_of_not_mem_Icc (fun v hv => by rw [hsupp v hv, zero_mul]) k u hu, norm_zero]
    positivity

theorem exists_stage2WeightB_Ck_bound (n : ℕ) :
    ∃ C_n : ℝ, 0 < C_n ∧ ∀ {B : ℝ}, 0 < B → ∀ (ξ : ℝ) (k : ℕ), k ≤ n → ∀ x : ℝ,
      ‖iteratedDeriv k (stage2WeightB B ξ) x‖ ≤ C_n * (1 + |ξ|) ^ n * B ^ (-(k : ℤ)) := by
  have hbm_comp : HasCompactSupport (fun u : ℝ => (dyadicBump u : ℂ)) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun u hu =>
      dyadicBump_support fun h0 => hu (by simp [h0])
  let dS : 𝓢(ℝ, ℂ) := hbm_comp.toSchwartzMap (Complex.ofRealCLM.contDiff.comp dyadicBump_contDiff)
  obtain ⟨C_n, hCn_pos, hCn⟩ := norm_iteratedDeriv_mul_logPhase_le (g := dS) (a := 1 / 2) (b := 2)
    le_rfl (by norm_num) (fun u hu => by change (dyadicBump u : ℂ) = 0; rw [dyadicBump_eq_zero_of_not_mem hu]; simp) n
  refine ⟨C_n, hCn_pos, fun {B} hB ξ k hk x => ?_⟩
  have hunit : ∀ u : ℝ, ‖iteratedDeriv k (stage2WeightUnit ξ) u‖ ≤ C_n * (1 + |ξ|) ^ n := by
    intro u
    have hfun : stage2WeightUnit ξ = fun t : ℝ =>
        crossCuspExp (ξ * Real.log 2) * ((dS : ℝ → ℂ) t * crossCuspExp (-ξ * Real.log (uSafe t))) := by
      funext t
      unfold stage2WeightUnit
      change (dyadicBump t : ℂ) * crossCuspExp (-ξ * Real.log (uSafe t / 2)) =
        crossCuspExp (ξ * Real.log 2) * ((dyadicBump t : ℂ) * crossCuspExp (-ξ * Real.log (uSafe t)))
      rw [Real.log_div (by linarith [uSafe_ge t]) (by norm_num), mul_sub, sub_eq_add_neg,
        show -(-ξ * Real.log 2) = ξ * Real.log 2 by ring, crossCuspExp_add_eq]
      ring
    rw [hfun, iteratedDeriv_const_mul_field, norm_mul, crossCuspExp_norm, one_mul]
    simpa only [abs_neg] using hCn (-ξ) k hk u
  have hrew : stage2WeightB B ξ = fun y => stage2WeightUnit ξ (y / B) := rfl
  rw [hrew, iteratedDeriv_comp_div_eq (stage2WeightUnit ξ) B k x, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hB), ← zpow_natCast, inv_zpow, ← zpow_neg]
  calc B ^ (-(k : ℤ)) * ‖iteratedDeriv k (stage2WeightUnit ξ) (x / B)‖
      ≤ B ^ (-(k : ℤ)) * (C_n * (1 + |ξ|) ^ n) := mul_le_mul_of_nonneg_left (hunit (x / B)) (by positivity)
    _ = C_n * (1 + |ξ|) ^ n * B ^ (-(k : ℤ)) := mul_comm _ _

/-! ### 4. Fourier separation kernel `fourierSepQS` for `(dispPhi w / w) * e(ξ log (2 w))` -/

def fourierSepQS (ξ : ℝ) : 𝓢(ℝ, ℂ) :=
  have hcomp : HasCompactSupport
      (fun w : ℝ => ((dispPhi w / uSafe w : ℝ) : ℂ) * crossCuspExp (ξ * Real.log (2 * uSafe w))) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 1 / 2) (b := 5 / 2)) fun w hw => by
      by_contra hnot
      exact hw (by dsimp only; rw [dispPhi_eq_zero_of_not_mem hnot, zero_div, Complex.ofReal_zero, zero_mul])
  have hsm : ContDiff ℝ (⊤ : ℕ∞)
      (fun w : ℝ => ((dispPhi w / uSafe w : ℝ) : ℂ) * crossCuspExp (ξ * Real.log (2 * uSafe w))) := by
    unfold crossCuspExp
    have hq : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℝ => dispPhi w / uSafe w) :=
      dispPhi_contDiff.div uSafe_contDiff fun w => by linarith [uSafe_ge w]
    have hlog : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℝ => Real.log (2 * uSafe w)) :=
      (contDiff_const.mul uSafe_contDiff).log fun w => by linarith [uSafe_ge w]
    exact (Complex.ofRealCLM.contDiff.comp hq).mul
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hlog))).cexp)
  hcomp.toSchwartzMap hsm

theorem fourierSepQS_apply (ξ w : ℝ) :
    fourierSepQS ξ w = ((dispPhi w / uSafe w : ℝ) : ℂ) * crossCuspExp (ξ * Real.log (2 * uSafe w)) := rfl

theorem fourierSepQS_eq_zero_of_not_mem (ξ : ℝ) {w : ℝ} (hw : w ∉ Set.Icc (1 / 2 : ℝ) (5 / 2)) :
    fourierSepQS ξ w = 0 := by
  rw [fourierSepQS_apply, dispPhi_eq_zero_of_not_mem hw, zero_div, Complex.ofReal_zero, zero_mul]

theorem fourierSepQS_eq_fourier_inv (ξ : ℝ) {w : ℝ} (_hw : 0 < w) :
    ((dispPhi w / w : ℝ) : ℂ) * crossCuspExp (ξ * Real.log (2 * w)) =
      ∫ t : ℝ, 𝓕 (fourierSepQS ξ : ℝ → ℂ) t * crossCuspExp (t * w) := by
  by_cases hge : 1 / 2 ≤ w
  · have hval : fourierSepQS ξ w = ((dispPhi w / w : ℝ) : ℂ) * crossCuspExp (ξ * Real.log (2 * w)) := by
      rw [fourierSepQS_apply, uSafe_eq_of_ge hge]
    rw [← hval]
    exact fourier_inv_schwartz (fourierSepQS ξ) w
  · push Not at hge
    have hnot : w ∉ Set.Icc (1 / 2 : ℝ) (5 / 2) := fun hm => not_lt_of_ge hm.1 hge
    have hval : fourierSepQS ξ w = 0 := fourierSepQS_eq_zero_of_not_mem ξ hnot
    rw [dispPhi_eq_zero_of_not_mem hnot, zero_div, Complex.ofReal_zero, zero_mul, ← hval]
    exact fourier_inv_schwartz (fourierSepQS ξ) w

theorem exists_fourierSepQS_fourier_decay (N : ℕ) :
    ∃ C_N : ℝ, 0 < C_N ∧ ∀ (ξ t : ℝ),
      ‖𝓕 (fourierSepQS ξ : ℝ → ℂ) t‖ ≤ C_N * (1 + |ξ|) ^ N / (1 + |t|) ^ N := by
  have hcomp : HasCompactSupport (fun w : ℝ => ((dispPhi w / uSafe w : ℝ) : ℂ)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 1 / 2) (b := 5 / 2)) fun w hw => by
      by_contra hnot; exact hw (by dsimp only; rw [dispPhi_eq_zero_of_not_mem hnot, zero_div, Complex.ofReal_zero])
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℝ => ((dispPhi w / uSafe w : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (dispPhi_contDiff.div uSafe_contDiff fun w => by linarith [uSafe_ge w])
  let qS : 𝓢(ℝ, ℂ) := hcomp.toSchwartzMap hsm
  obtain ⟨D, hD_pos, hD⟩ := norm_iteratedDeriv_mul_logPhase_le (g := qS) (a := 1 / 2) (b := 5 / 2)
    le_rfl (by norm_num) (fun w hw => by
      change ((dispPhi w / uSafe w : ℝ) : ℂ) = 0; rw [dispPhi_eq_zero_of_not_mem hw, zero_div]; simp) N
  let C_N : ℝ := 2 ^ N * 2 * (2 * D)
  refine ⟨C_N, by dsimp only [C_N]; positivity, fun ξ t => ?_⟩
  have hfun : (fourierSepQS ξ : ℝ → ℂ) = fun w =>
      crossCuspExp (ξ * Real.log 2) * ((qS : ℝ → ℂ) w * crossCuspExp (ξ * Real.log (uSafe w))) := by
    funext w
    rw [fourierSepQS_apply, Real.log_mul (by norm_num) (by linarith [uSafe_ge w]), mul_add, crossCuspExp_add_eq]
    change ((dispPhi w / uSafe w : ℝ) : ℂ) * (crossCuspExp (ξ * Real.log 2) * crossCuspExp (ξ * Real.log (uSafe w))) =
      crossCuspExp (ξ * Real.log 2) * (((dispPhi w / uSafe w : ℝ) : ℂ) * crossCuspExp (ξ * Real.log (uSafe w)))
    ring
  have h0 : ∀ w : ℝ, ‖(fourierSepQS ξ : ℝ → ℂ) w‖ ≤ D * (1 + |ξ|) ^ N := fun w => by
    rw [hfun, norm_mul, crossCuspExp_norm, one_mul]
    simpa only [iteratedDeriv_zero] using hD ξ 0 (Nat.zero_le N) w
  have hN : ∀ w : ℝ, ‖iteratedDeriv N (fourierSepQS ξ : ℝ → ℂ) w‖ ≤ D * (1 + |ξ|) ^ N := fun w => by
    rw [hfun, iteratedDeriv_const_mul_field, norm_mul, crossCuspExp_norm, one_mul]
    exact hD ξ N le_rfl w
  have hbd := norm_fourier_le_of_Icc (a := 1 / 2) (b := 5 / 2) (by norm_num) (by positivity) (by positivity)
    ((fourierSepQS ξ).smooth (⊤ : ℕ∞)) (fun w hw => fourierSepQS_eq_zero_of_not_mem ξ hw) h0 hN t
  refine hbd.trans_eq ?_
  dsimp only [C_N]; ring

/-! ### 5. `C²` Mellin separation kernel `mellinSepExpS β` for `e(β * r)` on `r ∈ [1, 128]` -/

def mellinSepExpS (β : ℝ) : 𝓢(ℝ, ℂ) :=
  have hcomp : HasCompactSupport (fun v : ℝ => (bumpLog128 v : ℂ) * crossCuspExp (β * Real.exp v)) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun v hv =>
      bumpLog128_support fun h0 => hv (by simp [h0])
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ => (bumpLog128 v : ℂ) * crossCuspExp (β * Real.exp v)) := by
    unfold crossCuspExp
    exact (Complex.ofRealCLM.contDiff.comp bumpLog128_contDiff).mul
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Real.contDiff_exp))).cexp)
  hcomp.toSchwartzMap hsm

theorem mellinSepExpS_apply (β v : ℝ) :
    mellinSepExpS β v = (bumpLog128 v : ℂ) * crossCuspExp (β * Real.exp v) := rfl

theorem mellinSepExpS_eq_zero_of_not_mem (β : ℝ) {v : ℝ} (hv : v ∉ Set.Icc (-1 : ℝ) 6) :
    mellinSepExpS β v = 0 := by
  rw [mellinSepExpS_apply, bumpLog128_eq_zero_of_not_mem hv, Complex.ofReal_zero, zero_mul]

theorem mellinSepExpS_eq_fourier_inv (β : ℝ) {r : ℝ} (hr : r ∈ Set.Icc (1 : ℝ) 128) :
    crossCuspExp (β * r) =
      ∫ η : ℝ, 𝓕 (mellinSepExpS β : ℝ → ℂ) η * crossCuspExp (η * Real.log r) := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr.1
  have hval : mellinSepExpS β (Real.log r) = crossCuspExp (β * r) := by
    rw [mellinSepExpS_apply, bumpLog128_eq_one (log_mem_Icc_zero_five hr), Complex.ofReal_one, one_mul,
      Real.exp_log hr_pos]
  rw [← hval]
  exact fourier_inv_schwartz (mellinSepExpS β) (Real.log r)

theorem exists_mellinSepExpS_fourier_decay :
    ∃ C : ℝ, 0 < C ∧ ∀ (β η : ℝ),
      ‖𝓕 (mellinSepExpS β : ℝ → ℂ) η‖ ≤ C * (1 + |β|) ^ 2 / (1 + |η|) ^ 2 := by
  have hcomp : HasCompactSupport (fun v : ℝ => (bumpLog128 v : ℂ)) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun v hv =>
      bumpLog128_support fun h0 => hv (by simp [h0])
  let bS : 𝓢(ℝ, ℂ) := hcomp.toSchwartzMap (Complex.ofRealCLM.contDiff.comp bumpLog128_contDiff)
  obtain ⟨D, hD_pos, hD⟩ := exists_schwartz_Ck_bound bS 2
  set E6 : ℝ := Real.exp 6
  have hE6_ge1 : 1 ≤ E6 := Real.one_le_exp (by norm_num)
  let M0_c : ℝ := D
  let M2_c : ℝ := 4 * D * (2 * Real.pi * E6 + 1) ^ 2
  let C : ℝ := 4 * 7 * (M0_c + M2_c)
  refine ⟨C, by dsimp only [C, M0_c, M2_c]; positivity, fun β η => ?_⟩
  let α : ℂ := 2 * ↑Real.pi * Complex.I * (β : ℂ)
  let g : ℝ → ℂ := fun v => crossCuspExp (β * Real.exp v)
  have hg_eq : g = fun v => Complex.exp (α * (Real.exp v : ℂ)) := by
    funext v; dsimp only [g, α, crossCuspExp]; congr 1; push_cast; ring
  have hg1 : ∀ v : ℝ, HasDerivAt g (α * (Real.exp v : ℂ) * g v) v := fun v => by
    rw [hg_eq]
    have h1 : HasDerivAt (fun s : ℝ => α * (Real.exp s : ℂ)) (α * (Real.exp v : ℂ)) v :=
      (Real.hasDerivAt_exp v).ofReal_comp.const_mul α
    convert h1.cexp using 1; ring
  have hg2 : ∀ v : ℝ, HasDerivAt (deriv g)
      ((α * (Real.exp v : ℂ) + (α * (Real.exp v : ℂ)) ^ 2) * g v) v := fun v => by
    have heq_d : deriv g = fun s : ℝ => α * (Real.exp s : ℂ) * g s := funext fun s => (hg1 s).deriv
    rw [heq_d]
    have h1 : HasDerivAt (fun s : ℝ => α * (Real.exp s : ℂ)) (α * (Real.exp v : ℂ)) v :=
      (Real.hasDerivAt_exp v).ofReal_comp.const_mul α
    convert h1.mul (hg1 v) using 1; ring
  have hα_norm : ‖α‖ = 2 * Real.pi * |β| := by
    dsimp only [α]
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one, abs_of_pos Real.pi_pos]
  have h0 : ∀ v : ℝ, ‖(mellinSepExpS β : ℝ → ℂ) v‖ ≤ M0_c * (1 + |β|) ^ 2 := fun v => by
    rw [mellinSepExpS_apply, norm_mul, crossCuspExp_norm, mul_one]
    have hb0 : ‖(bS : ℝ → ℂ) v‖ ≤ D := by simpa only [iteratedDeriv_zero] using hD 0 (by decide) v
    have hge1 : (1 : ℝ) ≤ (1 + |β|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg β])
    change ‖(bS : ℝ → ℂ) v‖ ≤ M0_c * (1 + |β|) ^ 2
    exact (hb0.trans_eq (mul_one D).symm).trans (mul_le_mul_of_nonneg_left hge1 hD_pos.le)
  have h2 : ∀ v : ℝ, ‖iteratedDeriv 2 (mellinSepExpS β : ℝ → ℂ) v‖ ≤ M2_c * (1 + |β|) ^ 2 := fun v => by
    by_cases hv : v ∈ Set.Icc (-1 : ℝ) 6
    · have hfun : (mellinSepExpS β : ℝ → ℂ) = (bS : ℝ → ℂ) * g := funext fun _ => rfl
      have hg_sm : ContDiff ℝ (⊤ : ℕ∞) g := by
        rw [hg_eq]; exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp Real.contDiff_exp)).cexp
      rw [hfun, iteratedDeriv_mul ((bS.smooth (⊤ : ℕ∞)).contDiffAt.of_le (by simp))
        (hg_sm.contDiffAt.of_le (by simp))]
      have hexp_le : Real.exp v ≤ E6 := Real.exp_le_exp.mpr hv.2
      have hαe : ‖α * (Real.exp v : ℂ)‖ ≤ 2 * Real.pi * E6 * |β| := by
        rw [norm_mul, hα_norm, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos v).le]
        calc (2 * Real.pi * |β|) * Real.exp v ≤ (2 * Real.pi * |β|) * E6 :=
              mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ = 2 * Real.pi * E6 * |β| := by ring
      have hA_nn : 0 ≤ 2 * Real.pi * E6 := by positivity
      have hfac_le : 2 * Real.pi * E6 * |β| ≤ (2 * Real.pi * E6 + 1) * (1 + |β|) := by
        nlinarith only [abs_nonneg β, hA_nn]
      have hge1 : (1 : ℝ) ≤ (2 * Real.pi * E6 + 1) * (1 + |β|) :=
        one_le_mul_of_one_le_of_one_le (by linarith only [hA_nn]) (by linarith [abs_nonneg β])
      have hg0_n : ‖iteratedDeriv 0 g v‖ ≤ (2 * Real.pi * E6 + 1) ^ 2 * (1 + |β|) ^ 2 := by
        rw [iteratedDeriv_zero]; dsimp only [g]; rw [crossCuspExp_norm]
        rw [← mul_pow]; exact one_le_pow₀ hge1
      have hg1_n : ‖iteratedDeriv 1 g v‖ ≤ (2 * Real.pi * E6 + 1) ^ 2 * (1 + |β|) ^ 2 := by
        rw [iteratedDeriv_one, (hg1 v).deriv, norm_mul]; dsimp only [g]; rw [crossCuspExp_norm, mul_one]
        calc ‖α * (Real.exp v : ℂ)‖ ≤ (2 * Real.pi * E6 + 1) * (1 + |β|) := hαe.trans hfac_le
          _ ≤ ((2 * Real.pi * E6 + 1) * (1 + |β|)) ^ 2 := by nlinarith only [hge1]
          _ = _ := by ring
      have hg2_n : ‖iteratedDeriv 2 g v‖ ≤ (2 * Real.pi * E6 + 1) ^ 2 * (1 + |β|) ^ 2 := by
        rw [iteratedDeriv_succ, iteratedDeriv_one, (hg2 v).deriv, norm_mul]
        dsimp only [g]; rw [crossCuspExp_norm, mul_one]
        have hAB : 2 * Real.pi * E6 * |β| + 1 ≤ (2 * Real.pi * E6 + 1) * (1 + |β|) := by
          nlinarith only [hA_nn, abs_nonneg β]
        have hX_nn : 0 ≤ 2 * Real.pi * E6 * |β| := by positivity
        calc ‖α * (Real.exp v : ℂ) + (α * (Real.exp v : ℂ)) ^ 2‖
            ≤ ‖α * (Real.exp v : ℂ)‖ + ‖α * (Real.exp v : ℂ)‖ ^ 2 := by
              rw [← norm_pow]; exact norm_add_le _ _
          _ ≤ (2 * Real.pi * E6 * |β|) + (2 * Real.pi * E6 * |β|) ^ 2 := by
              exact add_le_add hαe (pow_le_pow_left₀ (norm_nonneg _) hαe 2)
          _ ≤ (2 * Real.pi * E6 * |β| + 1) ^ 2 := by nlinarith only [hX_nn]
          _ ≤ ((2 * Real.pi * E6 + 1) * (1 + |β|)) ^ 2 := pow_le_pow_left₀ (by positivity) hAB 2
          _ = (2 * Real.pi * E6 + 1) ^ 2 * (1 + |β|) ^ 2 := by ring
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self,
        show Nat.choose 2 1 = 2 by decide, show 2 - 1 = 1 by decide]
      refine (norm_add_le _ _).trans ?_
      refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
      simp only [norm_mul, Complex.norm_ofNat, Nat.cast_one, one_mul, Nat.cast_ofNat]
      have hd0 : ‖iteratedDeriv 0 (bS : ℝ → ℂ) v‖ ≤ D := hD 0 (by decide) v
      have hd1 : ‖iteratedDeriv 1 (bS : ℝ → ℂ) v‖ ≤ D := hD 1 (by decide) v
      have hd2 : ‖iteratedDeriv 2 (bS : ℝ → ℂ) v‖ ≤ D := hD 2 (by decide) v
      have ht0 := mul_le_mul hd0 hg2_n (norm_nonneg _) hD_pos.le
      have ht1 := mul_le_mul hd1 hg1_n (norm_nonneg _) hD_pos.le
      have ht2 := mul_le_mul hd2 hg0_n (norm_nonneg _) hD_pos.le
      dsimp only [M2_c]; linarith only [ht0, ht1, ht2]
    · rw [iteratedDeriv_eq_zero_of_not_mem_Icc (fun w hw => mellinSepExpS_eq_zero_of_not_mem β hw) 2 v hv,
        norm_zero]
      dsimp only [M2_c]; positivity
  have hbd := norm_fourier_le_of_Icc (a := -1) (b := 6) (by norm_num)
    (by dsimp only [M0_c]; positivity) (by dsimp only [M2_c]; positivity)
    ((mellinSepExpS β).smooth (⊤ : ℕ∞)) (fun v hv => mellinSepExpS_eq_zero_of_not_mem β hv) h0 h2 η
  refine hbd.trans_eq ?_
  dsimp only [C]; ring

/-! ### 6. Joint 3D `L¹` bound for Stage 2A separation -/

private theorem fourier_eq_setIntegral_crossCuspExp {a b : ℝ} {f : ℝ → ℂ}
    (hsupp : ∀ v ∉ Set.Icc a b, f v = 0) (ξ : ℝ) :
    𝓕 f ξ = ∫ v in Set.Icc a b, crossCuspExp (-(v * ξ)) * f v := by
  rw [Real.fourier_eq']
  have hrew : (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * inner ℝ v ξ) * Complex.I) • f v) =
      fun v : ℝ => crossCuspExp (-(v * ξ)) * f v := by
    funext v
    rw [smul_eq_mul, crossCuspExp, RCLike.inner_apply]
    simp only [conj_trivial]
    congr 2; push_cast; ring
  rw [hrew]
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => by rw [hsupp v hv, mul_zero]

private theorem continuous_fourier_schwartz (f : 𝓢(ℝ, ℂ)) :
    Continuous (fun ξ : ℝ => 𝓕 (f : ℝ → ℂ) ξ) := by
  have h : (fun ξ : ℝ => 𝓕 (f : ℝ → ℂ) ξ) = ⇑(𝓕 f : 𝓢(ℝ, ℂ)) := by
    funext ξ; exact (congrFun (SchwartzMap.fourier_coe f) ξ).symm
  rw [h]; exact (𝓕 f : 𝓢(ℝ, ℂ)).continuous

theorem exists_stage2_3d_kernel_L1_bound :
    ∃ C_3d : ℝ, 0 < C_3d ∧ ∀ (y₀ Λ : ℝ),
      Integrable (fun ξ : ℝ => (1 + |ξ|) ^ 8 * ‖𝓕 (mellinSepS128 y₀ : ℝ → ℂ) ξ‖ *
        ∫ t : ℝ, ‖𝓕 (fourierSepQS ξ : ℝ → ℂ) t‖ *
          ∫ η : ℝ, ‖𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η‖) ∧
      (∀ ξ : ℝ, Integrable (fun t : ℝ => ‖𝓕 (fourierSepQS ξ : ℝ → ℂ) t‖ *
        ∫ η : ℝ, ‖𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η‖)) ∧
      (∀ t : ℝ, Integrable (fun η : ℝ => ‖𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η‖)) ∧
      (∫ ξ : ℝ, (1 + |ξ|) ^ 8 * ‖𝓕 (mellinSepS128 y₀ : ℝ → ℂ) ξ‖ *
        ∫ t : ℝ, ‖𝓕 (fourierSepQS ξ : ℝ → ℂ) t‖ *
          ∫ η : ℝ, ‖𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η‖) ≤ C_3d * (1 + |Λ|) ^ 2 := by
  obtain ⟨C1, hC1, hdec1⟩ := exists_mellinSepS128_fourier_decay 16
  obtain ⟨C2, hC2, hdec2⟩ := exists_fourierSepQS_fourier_decay 6
  obtain ⟨C3, hC3, hdec3⟩ := exists_mellinSepExpS_fourier_decay
  have hI2 := integrable_inv_one_add_abs_sq
  set I2 : ℝ := ∫ x : ℝ, (1 + |x|)⁻¹ ^ 2
  have hI2_nn : 0 ≤ I2 := integral_nonneg fun _ => by positivity
  refine ⟨C1 * C2 * C3 * I2 ^ 3 + 1, by positivity, fun y₀ Λ => ?_⟩
  have hcont_m1 : Continuous (fun ξ : ℝ => 𝓕 (mellinSepS128 y₀ : ℝ → ℂ) ξ) :=
    continuous_fourier_schwartz (mellinSepS128 y₀)
  have hcont_m3_2d : Continuous (fun p : ℝ × ℝ => 𝓕 (mellinSepExpS (p.1 * Λ) : ℝ → ℂ) p.2) := by
    have hEq : (fun p : ℝ × ℝ => 𝓕 (mellinSepExpS (p.1 * Λ) : ℝ → ℂ) p.2) =
        fun p : ℝ × ℝ => ∫ v in Set.Icc (-1 : ℝ) 6,
          crossCuspExp (-(v * p.2)) * ((bumpLog128 v : ℂ) * crossCuspExp ((p.1 * Λ) * Real.exp v)) := by
      funext p
      exact fourier_eq_setIntegral_crossCuspExp (fun v hv => mellinSepExpS_eq_zero_of_not_mem (p.1 * Λ) hv) p.2
    rw [hEq]
    refine continuous_of_dominated (bound := fun _ : ℝ => (1 : ℝ)) ?_ ?_
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)) ?_
    · intro p
      have hc : Continuous (fun v : ℝ =>
          crossCuspExp (-(v * p.2)) * ((bumpLog128 v : ℂ) * crossCuspExp ((p.1 * Λ) * Real.exp v))) := by
        unfold crossCuspExp
        exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop)))).mul
          ((Complex.continuous_ofReal.comp bumpLog128_contDiff.continuous).mul
            (Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_const.mul Real.continuous_exp)))))
      exact hc.aestronglyMeasurable
    · intro p
      filter_upwards with v
      rw [norm_mul, crossCuspExp_norm, one_mul, norm_mul, crossCuspExp_norm, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      dsimp only [bumpLog128]
      rw [abs_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))]
      exact (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul 1)
    · filter_upwards with v
      unfold crossCuspExp
      exact (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (by fun_prop : Continuous fun p : ℝ × ℝ => -(v * p.2))))).mul
        (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 * Λ) * Real.exp v)))))
  have hcont_m2_2d : Continuous (fun p : ℝ × ℝ => 𝓕 (fourierSepQS p.1 : ℝ → ℂ) p.2) := by
    have hEq : (fun p : ℝ × ℝ => 𝓕 (fourierSepQS p.1 : ℝ → ℂ) p.2) =
        fun p : ℝ × ℝ => ∫ w in Set.Icc (1 / 2 : ℝ) (5 / 2),
          crossCuspExp (-(w * p.2)) * (((dispPhi w / uSafe w : ℝ) : ℂ) * crossCuspExp (p.1 * Real.log (2 * uSafe w))) := by
      funext p
      exact fourier_eq_setIntegral_crossCuspExp (fun w hw => fourierSepQS_eq_zero_of_not_mem p.1 hw) p.2
    rw [hEq]
    refine continuous_of_dominated (bound := fun _ : ℝ => (4 : ℝ)) ?_ ?_
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)) ?_
    · intro p
      have hlog : Continuous (fun w : ℝ => Real.log (2 * uSafe w)) :=
        Continuous.log (continuous_const.mul uSafe_contDiff.continuous) fun w => by linarith [uSafe_ge w]
      have hc : Continuous (fun w : ℝ =>
          crossCuspExp (-(w * p.2)) * (((dispPhi w / uSafe w : ℝ) : ℂ) * crossCuspExp (p.1 * Real.log (2 * uSafe w)))) := by
        unfold crossCuspExp
        exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop)))).mul
          ((Complex.continuous_ofReal.comp (dispPhi_contDiff.continuous.div uSafe_contDiff.continuous
            fun w => by linarith [uSafe_ge w])).mul
            (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul hlog)))))
      exact hc.aestronglyMeasurable
    · intro p
      filter_upwards with w
      rw [norm_mul, crossCuspExp_norm, one_mul, norm_mul, crossCuspExp_norm, mul_one,
        Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (dispPhi_nonneg w) (by linarith [uSafe_ge w]))]
      exact (div_le_iff₀ (by linarith [uSafe_ge w])).mpr (by linarith [dispPhi_le_one w, uSafe_ge w])
    · filter_upwards with w
      unfold crossCuspExp
      exact (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (by fun_prop : Continuous fun p : ℝ × ℝ => -(w * p.2))))).mul
        (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 * Real.log (2 * uSafe w))))))
  have hint_η : ∀ t : ℝ, Integrable (fun η : ℝ => ‖𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η‖) := fun t => by
    have hcont : Continuous (fun η : ℝ => ‖𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η‖) :=
      (hcont_m3_2d.comp (continuous_const.prodMk continuous_id)).norm
    refine (hI2.const_mul (C3 * (1 + |t * Λ|) ^ 2)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun η => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), inv_pow, ← div_eq_mul_inv]
    exact hdec3 (t * Λ) η
  have hbd_η : ∀ t : ℝ, (∫ η : ℝ, ‖𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η‖) ≤
      C3 * I2 * (1 + |Λ|) ^ 2 * (1 + |t|) ^ 2 := fun t => by
    have h1 : (1 + |t * Λ|) ≤ (1 + |Λ|) * (1 + |t|) := by
      rw [abs_mul]; nlinarith [abs_nonneg t, abs_nonneg Λ]
    have h2 : (1 + |t * Λ|) ^ 2 ≤ (1 + |Λ|) ^ 2 * (1 + |t|) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 2
    calc ∫ η : ℝ, ‖𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η‖
        ≤ ∫ η : ℝ, (C3 * (1 + |t * Λ|) ^ 2) * (1 + |η|)⁻¹ ^ 2 :=
          integral_mono (hint_η t) (hI2.const_mul _) fun η => by
            rw [inv_pow, ← div_eq_mul_inv]; exact hdec3 (t * Λ) η
      _ = C3 * (1 + |t * Λ|) ^ 2 * I2 := by rw [integral_const_mul]
      _ ≤ C3 * ((1 + |Λ|) ^ 2 * (1 + |t|) ^ 2) * I2 := by gcongr
      _ = C3 * I2 * (1 + |Λ|) ^ 2 * (1 + |t|) ^ 2 := by ring
  have hmeas_int_η : AEStronglyMeasurable (fun t : ℝ => ∫ η : ℝ, ‖𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η‖) volume :=
    hcont_m3_2d.norm.aestronglyMeasurable.integral_prod_right'
  have hint_t : ∀ ξ : ℝ, Integrable (fun t : ℝ => ‖𝓕 (fourierSepQS ξ : ℝ → ℂ) t‖ *
      ∫ η : ℝ, ‖𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η‖) := fun ξ => by
    have hcont2 : Continuous (fun t : ℝ => ‖𝓕 (fourierSepQS ξ : ℝ → ℂ) t‖) :=
      (hcont_m2_2d.comp (continuous_const.prodMk continuous_id)).norm
    refine (hI2.const_mul (C2 * C3 * I2 * (1 + |Λ|) ^ 2 * (1 + |ξ|) ^ 6)).mono'
      (hcont2.aestronglyMeasurable.mul hmeas_int_η) (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _))]
    have ht_pos : 0 < 1 + |t| := by linarith [abs_nonneg t]
    have hpow4 : (1 + |t|) ^ 2 ≤ (1 + |t|) ^ 4 := pow_le_pow_right₀ (by linarith [abs_nonneg t]) (by decide)
    calc ‖𝓕 (fourierSepQS ξ : ℝ → ℂ) t‖ * ∫ η : ℝ, ‖𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η‖
        ≤ (C2 * (1 + |ξ|) ^ 6 / (1 + |t|) ^ 6) * (C3 * I2 * (1 + |Λ|) ^ 2 * (1 + |t|) ^ 2) :=
          mul_le_mul (hdec2 ξ t) (hbd_η t) (integral_nonneg fun _ => norm_nonneg _) (by positivity)
      _ = (C2 * C3 * I2 * (1 + |Λ|) ^ 2 * (1 + |ξ|) ^ 6) * ((1 + |t|) ^ 4)⁻¹ := by
          field_simp [ht_pos.ne']
      _ ≤ (C2 * C3 * I2 * (1 + |Λ|) ^ 2 * (1 + |ξ|) ^ 6) * (1 + |t|)⁻¹ ^ 2 := by
          rw [inv_pow]; exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hpow4) (by positivity)
  have hbd_t : ∀ ξ : ℝ, (∫ t : ℝ, ‖𝓕 (fourierSepQS ξ : ℝ → ℂ) t‖ *
      ∫ η : ℝ, ‖𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η‖) ≤
      C2 * C3 * I2 ^ 2 * (1 + |Λ|) ^ 2 * (1 + |ξ|) ^ 6 := fun ξ => by
    have hpt : ∀ t : ℝ, ‖𝓕 (fourierSepQS ξ : ℝ → ℂ) t‖ * (∫ η : ℝ, ‖𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η‖) ≤
        (C2 * C3 * I2 * (1 + |Λ|) ^ 2 * (1 + |ξ|) ^ 6) * (1 + |t|)⁻¹ ^ 2 := fun t => by
      have ht_pos : 0 < 1 + |t| := by linarith [abs_nonneg t]
      have hpow4 : (1 + |t|) ^ 2 ≤ (1 + |t|) ^ 4 := pow_le_pow_right₀ (by linarith [abs_nonneg t]) (by decide)
      calc _ ≤ (C2 * (1 + |ξ|) ^ 6 / (1 + |t|) ^ 6) * (C3 * I2 * (1 + |Λ|) ^ 2 * (1 + |t|) ^ 2) :=
            mul_le_mul (hdec2 ξ t) (hbd_η t) (integral_nonneg fun _ => norm_nonneg _) (by positivity)
        _ = (C2 * C3 * I2 * (1 + |Λ|) ^ 2 * (1 + |ξ|) ^ 6) * ((1 + |t|) ^ 4)⁻¹ := by
            field_simp [ht_pos.ne']
        _ ≤ _ := by rw [inv_pow]; exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hpow4) (by positivity)
    calc _ ≤ ∫ t : ℝ, (C2 * C3 * I2 * (1 + |Λ|) ^ 2 * (1 + |ξ|) ^ 6) * (1 + |t|)⁻¹ ^ 2 :=
          integral_mono (hint_t ξ) (hI2.const_mul _) hpt
      _ = C2 * C3 * I2 ^ 2 * (1 + |Λ|) ^ 2 * (1 + |ξ|) ^ 6 := by rw [integral_const_mul]; dsimp only [I2]; ring
  have hmeas_int_t : AEStronglyMeasurable (fun ξ : ℝ => ∫ t : ℝ, ‖𝓕 (fourierSepQS ξ : ℝ → ℂ) t‖ *
      ∫ η : ℝ, ‖𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η‖) volume := by
    have hmeas_2d : AEStronglyMeasurable (fun p : ℝ × ℝ => ‖𝓕 (fourierSepQS p.1 : ℝ → ℂ) p.2‖ *
        ∫ η : ℝ, ‖𝓕 (mellinSepExpS (p.2 * Λ) : ℝ → ℂ) η‖) (volume.prod volume) :=
      hcont_m2_2d.norm.aestronglyMeasurable.mul (hmeas_int_η.comp_snd)
    exact hmeas_2d.integral_prod_right'
  have hint_ξ : Integrable (fun ξ : ℝ => (1 + |ξ|) ^ 8 * ‖𝓕 (mellinSepS128 y₀ : ℝ → ℂ) ξ‖ *
      ∫ t : ℝ, ‖𝓕 (fourierSepQS ξ : ℝ → ℂ) t‖ *
        ∫ η : ℝ, ‖𝓕 (mellinSepExpS (t * Λ) : ℝ → ℂ) η‖) := by
    have hm : AEStronglyMeasurable _ volume :=
      (((by fun_prop : Continuous fun ξ : ℝ => (1 + |ξ|) ^ 8).mul hcont_m1.norm).aestronglyMeasurable).mul hmeas_int_t
    refine (hI2.const_mul (C1 * C2 * C3 * I2 ^ 2 * (1 + |Λ|) ^ 2)).mono' hm (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (norm_nonneg _))
      (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)))]
    have hξ_pos : 0 < 1 + |ξ| := by linarith [abs_nonneg ξ]
    calc _ ≤ (1 + |ξ|) ^ 8 * (C1 / (1 + |ξ|) ^ 16) * (C2 * C3 * I2 ^ 2 * (1 + |Λ|) ^ 2 * (1 + |ξ|) ^ 6) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hdec1 y₀ ξ) (by positivity)) (hbd_t ξ)
            (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)) (by positivity)
      _ = (C1 * C2 * C3 * I2 ^ 2 * (1 + |Λ|) ^ 2) * (1 + |ξ|)⁻¹ ^ 2 := by
          rw [inv_pow]; field_simp [hξ_pos.ne']
  refine ⟨hint_ξ, hint_t, hint_η, ?_⟩
  calc _ ≤ ∫ ξ : ℝ, (C1 * C2 * C3 * I2 ^ 2 * (1 + |Λ|) ^ 2) * (1 + |ξ|)⁻¹ ^ 2 :=
        integral_mono hint_ξ (hI2.const_mul _) fun ξ => by
          have hξ_pos : 0 < 1 + |ξ| := by linarith [abs_nonneg ξ]
          calc _ ≤ (1 + |ξ|) ^ 8 * (C1 / (1 + |ξ|) ^ 16) * (C2 * C3 * I2 ^ 2 * (1 + |Λ|) ^ 2 * (1 + |ξ|) ^ 6) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hdec1 y₀ ξ) (by positivity)) (hbd_t ξ)
                  (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)) (by positivity)
            _ = (C1 * C2 * C3 * I2 ^ 2 * (1 + |Λ|) ^ 2) * (1 + |ξ|)⁻¹ ^ 2 := by
                rw [inv_pow]; field_simp [hξ_pos.ne']
    _ = C1 * C2 * C3 * I2 ^ 3 * (1 + |Λ|) ^ 2 := by rw [integral_const_mul]; dsimp only [I2]; ring
    _ ≤ (C1 * C2 * C3 * I2 ^ 3 + 1) * (1 + |Λ|) ^ 2 := by nlinarith [sq_nonneg (1 + |Λ|)]

/-! ### 7. Kuznetsov log-box test function `kuzPhiLog`, `dispPhiExpS`, and 2D kernel `L¹` bound -/

def kuzLogBox (t : ℝ) : ℝ :=
  Real.smoothTransition (t + 6) * Real.smoothTransition (6 - t)

theorem kuzLogBox_eq_one_of_mem {t : ℝ} (ht : t ∈ Set.Icc (-5 : ℝ) 5) : kuzLogBox t = 1 := by
  dsimp only [kuzLogBox]
  rw [Real.smoothTransition.one_of_one_le (by linarith [ht.1]),
    Real.smoothTransition.one_of_one_le (by linarith [ht.2]), mul_one]

theorem kuzLogBox_eq_zero_of_not_mem {t : ℝ} (ht : t ∉ Set.Icc (-6 : ℝ) 6) : kuzLogBox t = 0 := by
  dsimp only [kuzLogBox]
  simp only [Set.mem_Icc, not_and_or, not_le] at ht
  rcases ht with hlt | hgt
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : t + 6 ≤ 0), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 6 - t ≤ 0), mul_zero]

theorem kuzLogBox_support : Function.support kuzLogBox ⊆ Set.Icc (-6 : ℝ) 6 := fun _ hx => by
  by_contra hnot; exact hx (kuzLogBox_eq_zero_of_not_mem hnot)

theorem kuzLogBox_contDiff : ContDiff ℝ (⊤ : ℕ∞) kuzLogBox :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

def kuzPhiLog (ζ t : ℝ) : ℂ :=
  (kuzLogBox t : ℂ) * crossCuspExp (-ζ * t)

theorem kuzPhiLog_contDiff (ζ : ℝ) : ContDiff ℝ ∞ (kuzPhiLog ζ) := by
  unfold kuzPhiLog crossCuspExp
  exact (Complex.ofRealCLM.contDiff.comp kuzLogBox_contDiff).mul
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id))).cexp)

theorem kuzPhiLog_eq_zero_of_not_mem (ζ : ℝ) {t : ℝ} (ht : t ∉ Set.Icc (-6 : ℝ) 6) :
    kuzPhiLog ζ t = 0 := by
  rw [kuzPhiLog, kuzLogBox_eq_zero_of_not_mem ht, Complex.ofReal_zero, zero_mul]

theorem kuzPhiLog_support (ζ : ℝ) : Function.support (kuzPhiLog ζ) ⊆ Set.Icc (-8 : ℝ) 8 :=
  fun x hx => by
    have h6 : x ∈ Set.Icc (-6 : ℝ) 6 := by
      by_contra hnot; exact hx (kuzPhiLog_eq_zero_of_not_mem ζ hnot)
    exact ⟨by linarith [h6.1], by linarith [h6.2]⟩

theorem iteratedDeriv_crossCuspExp_mul (a : ℝ) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ => crossCuspExp (a * s)) t =
      (2 * ↑Real.pi * Complex.I * (a : ℂ)) ^ k * crossCuspExp (a * t) := by
  let α : ℂ := 2 * ↑Real.pi * Complex.I * (a : ℂ)
  have hEq : (fun s : ℝ => crossCuspExp (a * s)) = fun s : ℝ => Complex.exp (α * (s : ℂ)) :=
    funext fun s => by dsimp only [α, crossCuspExp]; congr 1; push_cast; ring
  have hpt : ∀ s : ℝ, Complex.exp (α * (s : ℂ)) = crossCuspExp (a * s) := fun s => (congrFun hEq s).symm
  rw [hEq, ← hpt t]
  induction k generalizing t with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun s : ℝ => Complex.exp (α * (s : ℂ))) =
        fun s : ℝ => α ^ k * Complex.exp (α * (s : ℂ)) := funext ih
    rw [hfun]
    have hd1 : HasDerivAt (fun s : ℝ => α * (s : ℂ)) α t := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
        (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul α
    have hd2 : HasDerivAt (fun s : ℝ => α ^ k * Complex.exp (α * (s : ℂ)))
        (α ^ k * (Complex.exp (α * (t : ℂ)) * α)) t := hd1.cexp.const_mul (α ^ k)
    rw [hd2.deriv, pow_succ]; ring

theorem exists_kuzPhiLog_C4_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (ζ : ℝ) (t : ℝ) (n : ℕ), n ≤ 4 →
      ‖iteratedDeriv n (kuzPhiLog ζ) t‖ ≤ C * (1 + |ζ|) ^ 4 := by
  have hcomp : HasCompactSupport (fun t : ℝ => (kuzLogBox t : ℂ)) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun t ht =>
      kuzLogBox_support fun h0 => ht (by simp [h0])
  let bS : 𝓢(ℝ, ℂ) := hcomp.toSchwartzMap (Complex.ofRealCLM.contDiff.comp kuzLogBox_contDiff)
  obtain ⟨D, hD_pos, hD⟩ := exists_schwartz_Ck_bound bS 4
  let C : ℝ := 16 * D * (2 * Real.pi + 1) ^ 4
  refine ⟨C, by dsimp only [C]; positivity, fun ζ t n hn => ?_⟩
  have hfun : kuzPhiLog ζ = (bS : ℝ → ℂ) * fun s : ℝ => crossCuspExp (-ζ * s) :=
    funext fun _ => rfl
  have hexp_sm : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => crossCuspExp (-ζ * s)) := by
    unfold crossCuspExp
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id))).cexp
  rw [hfun, iteratedDeriv_mul ((bS.smooth (⊤ : ℕ∞)).contDiffAt.of_le (by simp))
    (hexp_sm.contDiffAt.of_le (by simp))]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ j ∈ Finset.range (n + 1),
      ‖(n.choose j : ℂ) * iteratedDeriv j (bS : ℝ → ℂ) t *
          iteratedDeriv (n - j) (fun s : ℝ => crossCuspExp (-ζ * s)) t‖ ≤
        (n.choose j : ℝ) * (D * (2 * Real.pi + 1) ^ 4 * (1 + |ζ|) ^ 4) := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [iteratedDeriv_crossCuspExp_mul (-ζ) (n - j) t, norm_mul, norm_mul, norm_mul,
      Complex.norm_natCast, crossCuspExp_norm, mul_one, norm_pow]
    have hα : ‖2 * ↑Real.pi * Complex.I * ((-ζ : ℝ) : ℂ)‖ = 2 * Real.pi * |ζ| := by
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one, abs_of_pos Real.pi_pos, abs_neg]
    rw [hα]
    have hα_le : (2 * Real.pi * |ζ|) ^ (n - j) ≤ (2 * Real.pi + 1) ^ 4 * (1 + |ζ|) ^ 4 := by
      have h1 : 2 * Real.pi * |ζ| ≤ (2 * Real.pi + 1) * (1 + |ζ|) := by
        have hpi := Real.pi_pos.le; nlinarith only [abs_nonneg ζ, hpi]
      have hge1 : (1 : ℝ) ≤ (2 * Real.pi + 1) * (1 + |ζ|) := by
        have hpi := Real.pi_pos.le; nlinarith only [abs_nonneg ζ, hpi]
      rw [← mul_pow]
      exact (pow_le_pow_left₀ (by positivity) h1 (n - j)).trans (pow_le_pow_right₀ hge1 (by omega))
    have hDj : ‖iteratedDeriv j (bS : ℝ → ℂ) t‖ ≤ D := hD j (hjn.trans hn) t
    calc (n.choose j : ℝ) * ‖iteratedDeriv j (bS : ℝ → ℂ) t‖ * (2 * Real.pi * |ζ|) ^ (n - j)
        ≤ (n.choose j : ℝ) * D * ((2 * Real.pi + 1) ^ 4 * (1 + |ζ|) ^ 4) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hDj (Nat.cast_nonneg _)) hα_le (by positivity) (by positivity)
      _ = _ := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hbin : (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ)) ≤ 16 := by
    have h1 : (∑ j ∈ Finset.range (n + 1), n.choose j) = 2 ^ n := Nat.sum_range_choose n
    have h2 : 2 ^ n ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hn
    exact_mod_cast (h1 ▸ h2).trans (by norm_num : 2 ^ 4 ≤ 16)
  exact (mul_le_mul_of_nonneg_right hbin (by positivity)).trans_eq (by dsimp only [C]; ring)

private theorem dispPhi_exp_eq_zero_of_not_mem {v : ℝ} (hv : v ∉ Set.Icc (-1 : ℝ) 1) :
    dispPhi (Real.exp v) = 0 := by
  apply dispPhi_eq_zero_of_not_mem
  intro hmem
  apply hv
  have he : (27 : ℝ) / 10 < Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith only [this]
  constructor
  · by_contra hlt; push Not at hlt
    have h1 : Real.exp v < Real.exp (-1) := Real.exp_lt_exp.mpr hlt
    have h2 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
    have h3 : (Real.exp 1)⁻¹ < 1 / 2 := by
      rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith only [he]
    linarith only [hmem.1, h1, h2, h3]
  · by_contra hgt; push Not at hgt
    have h1 : Real.exp 1 < Real.exp v := Real.exp_lt_exp.mpr hgt
    linarith only [hmem.2, h1, he]

def dispPhiExpS (η : ℝ) : 𝓢(ℝ, ℂ) :=
  have hcomp : HasCompactSupport (fun v : ℝ => (dispPhi (Real.exp v) : ℂ) * crossCuspExp (η * v)) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun v hv => by
      by_contra hnot
      exact hv (by dsimp only; rw [dispPhi_exp_eq_zero_of_not_mem hnot, Complex.ofReal_zero, zero_mul])
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ => (dispPhi (Real.exp v) : ℂ) * crossCuspExp (η * v)) := by
    unfold crossCuspExp
    exact (Complex.ofRealCLM.contDiff.comp (dispPhi_contDiff.comp Real.contDiff_exp)).mul
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id))).cexp)
  hcomp.toSchwartzMap hsm

theorem dispPhiExpS_apply (η v : ℝ) :
    dispPhiExpS η v = (dispPhi (Real.exp v) : ℂ) * crossCuspExp (η * v) := rfl

theorem dispPhiExpS_eq_zero_of_not_mem (η : ℝ) {v : ℝ} (hv : v ∉ Set.Icc (-1 : ℝ) 1) :
    dispPhiExpS η v = 0 := by
  rw [dispPhiExpS_apply, dispPhi_exp_eq_zero_of_not_mem hv, Complex.ofReal_zero, zero_mul]

theorem dispPhiExpS_eq_fourier_inv (η : ℝ) {u : ℝ} (hu : 0 < u) :
    (dispPhi u : ℂ) * crossCuspExp (η * Real.log u) =
      ∫ ζ : ℝ, 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ * crossCuspExp (ζ * Real.log u) := by
  have hval : dispPhiExpS η (Real.log u) = (dispPhi u : ℂ) * crossCuspExp (η * Real.log u) := by
    rw [dispPhiExpS_apply, Real.exp_log hu]
  rw [← hval]
  exact fourier_inv_schwartz (dispPhiExpS η) (Real.log u)

theorem exists_dispPhiExpS_fourier_decay (N : ℕ) :
    ∃ C_N : ℝ, 0 < C_N ∧ ∀ (η ζ : ℝ),
      ‖𝓕 (dispPhiExpS η : ℝ → ℂ) ζ‖ ≤ C_N * (1 + |η|) ^ N / (1 + |ζ|) ^ N := by
  have hcomp : HasCompactSupport (fun v : ℝ => (dispPhi (Real.exp v) : ℂ)) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun v hv => by
      by_contra hnot; exact hv (by dsimp only; rw [dispPhi_exp_eq_zero_of_not_mem hnot, Complex.ofReal_zero])
  let gS : 𝓢(ℝ, ℂ) := hcomp.toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (dispPhi_contDiff.comp Real.contDiff_exp))
  obtain ⟨D, hD_pos, hD⟩ := exists_schwartz_Ck_bound gS N
  let C0 : ℝ := D
  let CN_fac : ℝ := (2 : ℝ) ^ N * D * (2 * Real.pi + 1) ^ N
  let C_N : ℝ := (2 : ℝ) ^ N * 2 * (C0 + CN_fac)
  refine ⟨C_N, by dsimp only [C_N, C0, CN_fac]; positivity, fun η ζ => ?_⟩
  have hM0 : ∀ v : ℝ, ‖(dispPhiExpS η : ℝ → ℂ) v‖ ≤ C0 * (1 + |η|) ^ N := fun v => by
    rw [dispPhiExpS_apply, norm_mul, crossCuspExp_norm, mul_one]
    have h0 : ‖(gS : ℝ → ℂ) v‖ ≤ D := by simpa only [iteratedDeriv_zero] using hD 0 (Nat.zero_le N) v
    have hge1 : (1 : ℝ) ≤ (1 + |η|) ^ N := one_le_pow₀ (by linarith [abs_nonneg η])
    exact (h0.trans_eq (mul_one D).symm).trans (mul_le_mul_of_nonneg_left hge1 hD_pos.le)
  have hMN : ∀ v : ℝ, ‖iteratedDeriv N (dispPhiExpS η : ℝ → ℂ) v‖ ≤ CN_fac * (1 + |η|) ^ N := fun v => by
    have hfun : (dispPhiExpS η : ℝ → ℂ) = (gS : ℝ → ℂ) * fun s : ℝ => crossCuspExp (η * s) :=
      funext fun _ => rfl
    have hexp_sm : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => crossCuspExp (η * s)) := by
      unfold crossCuspExp
      exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id))).cexp
    rw [hfun, iteratedDeriv_mul ((gS.smooth (⊤ : ℕ∞)).contDiffAt.of_le (by simp))
      (hexp_sm.contDiffAt.of_le (by simp))]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ j ∈ Finset.range (N + 1),
        ‖(N.choose j : ℂ) * iteratedDeriv j (gS : ℝ → ℂ) v *
            iteratedDeriv (N - j) (fun s : ℝ => crossCuspExp (η * s)) v‖ ≤
          (N.choose j : ℝ) * (D * (2 * Real.pi + 1) ^ N * (1 + |η|) ^ N) := by
      intro j hj
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [iteratedDeriv_crossCuspExp_mul η (N - j) v, norm_mul, norm_mul, norm_mul,
        Complex.norm_natCast, crossCuspExp_norm, mul_one, norm_pow]
      have hα : ‖2 * ↑Real.pi * Complex.I * (η : ℂ)‖ = 2 * Real.pi * |η| := by
        simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_I, mul_one, abs_of_pos Real.pi_pos]
      rw [hα]
      have hα_le : (2 * Real.pi * |η|) ^ (N - j) ≤ (2 * Real.pi + 1) ^ N * (1 + |η|) ^ N := by
        have h1 : 2 * Real.pi * |η| ≤ (2 * Real.pi + 1) * (1 + |η|) := by
          have hpi := Real.pi_pos.le; nlinarith only [abs_nonneg η, hpi]
        have hge1 : (1 : ℝ) ≤ (2 * Real.pi + 1) * (1 + |η|) := by
          have hpi := Real.pi_pos.le; nlinarith only [abs_nonneg η, hpi]
        rw [← mul_pow]
        exact (pow_le_pow_left₀ (by positivity) h1 (N - j)).trans (pow_le_pow_right₀ hge1 (by omega))
      have hDj : ‖iteratedDeriv j (gS : ℝ → ℂ) v‖ ≤ D := hD j hjN v
      calc (N.choose j : ℝ) * ‖iteratedDeriv j (gS : ℝ → ℂ) v‖ * (2 * Real.pi * |η|) ^ (N - j)
          ≤ (N.choose j : ℝ) * D * ((2 * Real.pi + 1) ^ N * (1 + |η|) ^ N) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hDj (Nat.cast_nonneg _)) hα_le (by positivity) (by positivity)
        _ = _ := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    have hbin : (∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ)) = (2 : ℝ) ^ N := by
      exact_mod_cast Nat.sum_range_choose N
    rw [hbin]; dsimp only [CN_fac]; ring_nf; exact le_rfl
  have hbd := norm_fourier_le_of_Icc (a := -1) (b := 1) (by norm_num)
    (by dsimp only [C0]; positivity : 0 ≤ C0 * (1 + |η|) ^ N)
    (by dsimp only [CN_fac]; positivity : 0 ≤ CN_fac * (1 + |η|) ^ N)
    ((dispPhiExpS η).smooth (⊤ : ℕ∞)) (fun v hv => dispPhiExpS_eq_zero_of_not_mem η hv) hM0 hMN ζ
  refine hbd.trans_eq ?_
  dsimp only [C_N]; ring

theorem exists_kuz_2d_kernel_L1_bound :
    ∃ C_sep : ℝ, 0 < C_sep ∧ ∀ y₀ : ℝ,
      Integrable (fun η : ℝ => ∫ ζ : ℝ, (1 + |η|) ^ 8 * (1 + |ζ|) ^ 10 *
        ‖𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ‖) ∧
      (∀ η : ℝ, Integrable (fun ζ : ℝ => (1 + |η|) ^ 8 * (1 + |ζ|) ^ 10 *
        ‖𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ‖)) ∧
      (∫ η : ℝ, ∫ ζ : ℝ, (1 + |η|) ^ 8 * (1 + |ζ|) ^ 10 *
        ‖𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ‖) ≤ C_sep := by
  obtain ⟨C1, hC1, hdec1⟩ := exists_mellinSepS128_fourier_decay 22
  obtain ⟨C2, hC2, hdec2⟩ := exists_dispPhiExpS_fourier_decay 12
  have hI2 := integrable_inv_one_add_abs_sq
  set I2_val : ℝ := ∫ x : ℝ, (1 + |x|)⁻¹ ^ 2
  have hI2_nn : 0 ≤ I2_val := integral_nonneg fun _ => by positivity
  refine ⟨C1 * C2 * I2_val ^ 2 + 1, by positivity, fun y₀ => ?_⟩
  have hpt : ∀ η ζ : ℝ, (1 + |η|) ^ 8 * (1 + |ζ|) ^ 10 *
      ‖𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ‖ ≤
      (C1 * C2) * ((1 + |η|)⁻¹ ^ 2 * (1 + |ζ|)⁻¹ ^ 2) := by
    intro η ζ
    rw [norm_mul]
    have h1 := hdec1 y₀ η
    have h2 := hdec2 η ζ
    have hη_pos : 0 < 1 + |η| := by linarith [abs_nonneg η]
    have hζ_pos : 0 < 1 + |ζ| := by linarith [abs_nonneg ζ]
    calc (1 + |η|) ^ 8 * (1 + |ζ|) ^ 10 * (‖𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η‖ * ‖𝓕 (dispPhiExpS η : ℝ → ℂ) ζ‖)
        ≤ (1 + |η|) ^ 8 * (1 + |ζ|) ^ 10 * ((C1 / (1 + |η|) ^ 22) * (C2 * (1 + |η|) ^ 12 / (1 + |ζ|) ^ 12)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) (by positivity)
      _ = (C1 * C2) * ((1 + |η|)⁻¹ ^ 2 * (1 + |ζ|)⁻¹ ^ 2) := by
          rw [inv_pow, inv_pow]; field_simp [hη_pos.ne', hζ_pos.ne']
  have hcont_ζ : ∀ η : ℝ, Continuous (fun ζ : ℝ => 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ) := fun η =>
    continuous_fourier_schwartz (dispPhiExpS η)
  have hint_ζ : ∀ η : ℝ, Integrable (fun ζ : ℝ => (1 + |η|) ^ 8 * (1 + |ζ|) ^ 10 *
      ‖𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ‖) := fun η =>
    (hI2.const_mul (C1 * C2 * (1 + |η|)⁻¹ ^ 2)).mono'
      ((Continuous.mul (by fun_prop) (Continuous.norm (continuous_const.mul (hcont_ζ η)))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ζ => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact (hpt η ζ).trans_eq (by ring))
  have hbound_η : ∀ η : ℝ, (∫ ζ : ℝ, (1 + |η|) ^ 8 * (1 + |ζ|) ^ 10 *
      ‖𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ‖) ≤
      (C1 * C2 * I2_val) * (1 + |η|)⁻¹ ^ 2 := fun η => by
    calc _ ≤ ∫ ζ : ℝ, (C1 * C2 * (1 + |η|)⁻¹ ^ 2) * (1 + |ζ|)⁻¹ ^ 2 :=
          integral_mono (hint_ζ η) (hI2.const_mul _) fun ζ => (hpt η ζ).trans_eq (by ring)
      _ = (C1 * C2 * I2_val) * (1 + |η|)⁻¹ ^ 2 := by rw [integral_const_mul]; dsimp only [I2_val]; ring
  have hcont_2d : Continuous (fun p : ℝ × ℝ => 𝓕 (dispPhiExpS p.1 : ℝ → ℂ) p.2) := by
    have hEq : (fun p : ℝ × ℝ => 𝓕 (dispPhiExpS p.1 : ℝ → ℂ) p.2) =
        fun p : ℝ × ℝ => ∫ v in Set.Icc (-1 : ℝ) 1,
          crossCuspExp (-(v * p.2)) * ((dispPhi (Real.exp v) : ℂ) * crossCuspExp (p.1 * v)) := by
      funext p
      exact fourier_eq_setIntegral_crossCuspExp (fun v hv => dispPhiExpS_eq_zero_of_not_mem p.1 hv) p.2
    rw [hEq]
    refine continuous_of_dominated (bound := fun _ : ℝ => (1 : ℝ)) ?_ ?_
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)) ?_
    · intro p
      have hc : Continuous (fun v : ℝ =>
          crossCuspExp (-(v * p.2)) * ((dispPhi (Real.exp v) : ℂ) * crossCuspExp (p.1 * v))) := by
        unfold crossCuspExp
        exact (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (by fun_prop : Continuous fun v : ℝ => -(v * p.2))))).mul
          ((Complex.continuous_ofReal.comp (dispPhi_contDiff.continuous.comp Real.continuous_exp)).mul
            (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop)))))
      exact hc.aestronglyMeasurable
    · intro p
      filter_upwards with v
      rw [norm_mul, crossCuspExp_norm, one_mul, norm_mul, crossCuspExp_norm, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (dispPhi_nonneg _)]
      exact dispPhi_le_one _
    · filter_upwards with v
      unfold crossCuspExp
      exact (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (by fun_prop : Continuous fun p : ℝ × ℝ => -(v * p.2))))).mul
        (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 * v)))))
  have hmeas_int : AEStronglyMeasurable (fun η : ℝ => ∫ ζ : ℝ, (1 + |η|) ^ 8 * (1 + |ζ|) ^ 10 *
      ‖𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ‖) volume := by
    have hcont_m1 : Continuous (fun η : ℝ => 𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η) :=
      continuous_fourier_schwartz (mellinSepS128 y₀)
    have hc_prod : Continuous (fun p : ℝ × ℝ => (1 + |p.1|) ^ 8 * (1 + |p.2|) ^ 10 *
        ‖𝓕 (mellinSepS128 y₀ : ℝ → ℂ) p.1 * 𝓕 (dispPhiExpS p.1 : ℝ → ℂ) p.2‖) :=
      ((by fun_prop : Continuous fun p : ℝ × ℝ => (1 + |p.1|) ^ 8 * (1 + |p.2|) ^ 10).mul
        (((hcont_m1.comp continuous_fst).mul hcont_2d).norm))
    exact hc_prod.aestronglyMeasurable.integral_prod_right'
  have hint_η : Integrable (fun η : ℝ => ∫ ζ : ℝ, (1 + |η|) ^ 8 * (1 + |ζ|) ^ 10 *
      ‖𝓕 (mellinSepS128 y₀ : ℝ → ℂ) η * 𝓕 (dispPhiExpS η : ℝ → ℂ) ζ‖) :=
    (hI2.const_mul (C1 * C2 * I2_val)).mono' hmeas_int (Filter.Eventually.of_forall fun η => by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => by positivity)]
      exact hbound_η η)
  refine ⟨hint_η, hint_ζ, ?_⟩
  calc _ ≤ ∫ η : ℝ, (C1 * C2 * I2_val) * (1 + |η|)⁻¹ ^ 2 :=
        integral_mono hint_η (hI2.const_mul _) hbound_η
    _ = C1 * C2 * I2_val ^ 2 := by rw [integral_const_mul]; dsimp only [I2_val]; ring
    _ ≤ C1 * C2 * I2_val ^ 2 + 1 := by linarith

end MaynardPascadi.Part2Stage2Smooth
end
