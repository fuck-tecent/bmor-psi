import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiS1RoughDiag
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiS1KuzBridge

/-!
Layer 2D Part 3A (`BfiS1ArchPrep`):
Shared analytic and arithmetic preparation lemmas for `BfiS1Case1` and `BfiS1Case2`:
1. `dyadPartInv` (`(2^k / x) * dyadPart k x`), `C^4` derivative bounds, and exact `mellinSep_h_L_identity`
   separating `(M₁ / L) * 𝓕 dispPhiS (ε_h * h * M₁ / L) * dyadPart k h` in `(d, r₁', r₂', h)`!
2. `s1_shifted_b_poisson_kloosterman` and `s1_shifted_b_poisson_tail_bound`: shifted `k₂ ≡ k₁ (mod f₁)`
   Poisson summation into `kloostermanSum`, with exact `f₁` cancellation in the Kloosterman sum and
   exact `k₁` cancellation in the additive twist when `M = k₁ * s`!
3. Ramanujan zero-mode bound `norm_kloostermanSum_zero_le` and divisor-gcd harmonic sum `sum_gcd_div_le`.
4. Combinatorial injective fiber bucketing `finset_fiber_bucket` for `(u₁, u₂, v₁, v₂) ↦ (u₂ * v₂, u₁ * v₁)`.
5. Exact Möbius coprimality detector `moebius_coprime_indicator` and 2-adic factorization `nat_factor_two_part`.
-/

namespace Bfi47

open Finset ArithmeticFunction Filter MeasureTheory Set
open scoped FourierTransform SchwartzMap ContDiff ComplexConjugate Classical
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Bfi47Spec.Exc Bfi47Spec.Weighted Bfi47Spec.Watt Bfi47Spec.Sparse Bfi47Spec.Bilinear

noncomputable section

/-! ### 1. Dyadic inverse-weighted smooth bump `dyadPartInv` & exact `(h, L)` Mellin separation -/

/-- Base smooth dyadic bump for scale `k`: `dyadBump0` at `k = 0`, `dyadBump` at `k ≥ 1`,
supported in `[1/2, 2]` with `dyadPartBase k (x / 2^k) = dyadPart k x`! -/
def dyadPartBase (k : ℕ) (u : ℝ) : ℂ :=
  if k = 0 then (dyadBump0 u : ℂ) else (dyadBump u : ℂ)

theorem dyadPartBase_apply_div (k : ℕ) (x : ℝ) :
    dyadPartBase k (x / (2 : ℝ) ^ k) = dyadPart k x := by
  unfold dyadPartBase dyadPart
  split_ifs with hk
  · subst hk; simp only [pow_zero, div_one]
  · rfl

theorem dyadBump0_eq_zero_of_not_mem {t : ℝ} (ht : t ∉ Set.Icc (1 / 2 : ℝ) 2) :
    dyadBump0 t = 0 := by
  have h0 := dyadPart_support 0 t (by simpa [pow_zero] using ht)
  simpa [dyadPart] using h0

theorem dyadBump_eq_zero_of_not_mem {t : ℝ} (ht : t ∉ Set.Icc (1 / 2 : ℝ) 2) :
    dyadBump t = 0 := by
  have h1 := dyadPart_support 1 (2 * t) (by
    intro hmem; apply ht
    simp only [Set.mem_Icc, pow_one] at hmem ⊢
    constructor <;> linarith only [hmem.1, hmem.2])
  have hdiv : (2 * t) / (2 : ℝ) ^ (1 : ℕ) = t := by ring
  simpa [dyadPart, hdiv] using h1

theorem dyadPartBase_eq_zero_of_not_mem (k : ℕ) {t : ℝ} (ht : t ∉ Set.Icc (1 / 2 : ℝ) 2) :
    dyadPartBase k t = 0 := by
  unfold dyadPartBase
  split_ifs
  · rw [dyadBump0_eq_zero_of_not_mem ht, Complex.ofReal_zero]
  · rw [dyadBump_eq_zero_of_not_mem ht, Complex.ofReal_zero]

theorem dyadCum_contDiff : ContDiff ℝ (⊤ : ℕ∞) dyadCum := by
  unfold dyadCum
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem dyadBump0_contDiff : ContDiff ℝ (⊤ : ℕ∞) dyadBump0 := by
  unfold dyadBump0
  exact dyadCum_contDiff.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem dyadBump_contDiff : ContDiff ℝ (⊤ : ℕ∞) dyadBump := by
  unfold dyadBump
  exact dyadCum_contDiff.sub (dyadCum_contDiff.comp (contDiff_const.mul contDiff_id))

theorem dyadPartBase_contDiff (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (dyadPartBase k) := by
  unfold dyadPartBase
  split_ifs
  · exact Complex.ofRealCLM.contDiff.comp dyadBump0_contDiff
  · exact Complex.ofRealCLM.contDiff.comp dyadBump_contDiff

theorem exists_dyadPartBase_C4_bound :
    ∃ C_db : ℝ, 0 < C_db ∧ ∀ (k m : ℕ), m ≤ 4 → ∀ x : ℝ,
      ‖iteratedDeriv m (dyadPartBase k) x‖ ≤ C_db := by
  have hcomp0 : HasCompactSupport (fun u : ℝ => (dyadBump0 u : ℂ)) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun x hx => by
      by_contra hnot; exact hx (by dsimp only; rw [dyadBump0_eq_zero_of_not_mem hnot, Complex.ofReal_zero])
  have hcomp1 : HasCompactSupport (fun u : ℝ => (dyadBump u : ℂ)) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun x hx => by
      by_contra hnot; exact hx (by dsimp only; rw [dyadBump_eq_zero_of_not_mem hnot, Complex.ofReal_zero])
  let s0 : 𝓢(ℝ, ℂ) := hcomp0.toSchwartzMap (Complex.ofRealCLM.contDiff.comp dyadBump0_contDiff)
  let s1 : 𝓢(ℝ, ℂ) := hcomp1.toSchwartzMap (Complex.ofRealCLM.contDiff.comp dyadBump_contDiff)
  obtain ⟨K0, hK0_pos, hK0⟩ := exists_schwartz_Ck_bound s0 4
  obtain ⟨K1, hK1_pos, hK1⟩ := exists_schwartz_Ck_bound s1 4
  refine ⟨max K0 K1, lt_of_lt_of_le hK0_pos (le_max_left _ _), fun k m hm x => ?_⟩
  unfold dyadPartBase
  split_ifs
  · exact (hK0 m hm x).trans (le_max_left _ _)
  · exact (hK1 m hm x).trans (le_max_right _ _)

/-- Base smooth function `t ↦ t⁻¹ * dyadBump0 t` supported on `[1/2, 2]`. -/
def dyadBump0InvBase (t : ℝ) : ℂ :=
  if 0 < t then ((t⁻¹ * dyadBump0 t : ℝ) : ℂ) else 0

/-- Base smooth function `t ↦ t⁻¹ * dyadBump t` supported on `[1/2, 2]`. -/
def dyadBumpInvBase (t : ℝ) : ℂ :=
  if 0 < t then ((t⁻¹ * dyadBump t : ℝ) : ℂ) else 0

theorem dyadBump0InvBase_eq_zero_of_not_mem {t : ℝ} (ht : t ∉ Set.Icc (1 / 2 : ℝ) 2) :
    dyadBump0InvBase t = 0 := by
  unfold dyadBump0InvBase
  split_ifs with hpos
  · rw [dyadBump0_eq_zero_of_not_mem ht, mul_zero, Complex.ofReal_zero]
  · rfl

theorem dyadBumpInvBase_eq_zero_of_not_mem {t : ℝ} (ht : t ∉ Set.Icc (1 / 2 : ℝ) 2) :
    dyadBumpInvBase t = 0 := by
  unfold dyadBumpInvBase
  split_ifs with hpos
  · rw [dyadBump_eq_zero_of_not_mem ht, mul_zero, Complex.ofReal_zero]
  · rfl

theorem dyadBump0InvBase_contDiff : ContDiff ℝ (⊤ : ℕ∞) dyadBump0InvBase := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : (1 / 4 : ℝ) < t
  · have hEq : dyadBump0InvBase =ᶠ[nhds t] fun x : ℝ => ((x⁻¹ * dyadBump0 x : ℝ) : ℂ) := by
      filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr ht)] with x hx
      have hx' : (1 / 4 : ℝ) < x := Set.mem_Ioi.mp hx
      unfold dyadBump0InvBase; rw [ite_eq_left (by linarith only [hx'])]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hEq
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp t
      ((contDiffAt_id.inv (show (id t : ℝ) ≠ 0 by simp only [id_eq]; linarith only [ht])).mul
        dyadBump0_contDiff.contDiffAt)
  · have hlt : t < (1 / 2 : ℝ) := by linarith only [ht]
    have hEq : dyadBump0InvBase =ᶠ[nhds t] fun _ : ℝ => (0 : ℂ) := by
      filter_upwards [isOpen_Iio.mem_nhds (Set.mem_Iio.mpr hlt)] with x hx
      have hx' : x < (1 / 2 : ℝ) := Set.mem_Iio.mp hx
      exact dyadBump0InvBase_eq_zero_of_not_mem (fun h => by linarith only [h.1, hx'])
    exact contDiffAt_const.congr_of_eventuallyEq hEq

theorem dyadBumpInvBase_contDiff : ContDiff ℝ (⊤ : ℕ∞) dyadBumpInvBase := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : (1 / 4 : ℝ) < t
  · have hEq : dyadBumpInvBase =ᶠ[nhds t] fun x : ℝ => ((x⁻¹ * dyadBump x : ℝ) : ℂ) := by
      filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr ht)] with x hx
      have hx' : (1 / 4 : ℝ) < x := Set.mem_Ioi.mp hx
      unfold dyadBumpInvBase; rw [ite_eq_left (by linarith only [hx'])]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hEq
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp t
      ((contDiffAt_id.inv (show (id t : ℝ) ≠ 0 by simp only [id_eq]; linarith only [ht])).mul
        dyadBump_contDiff.contDiffAt)
  · have hlt : t < (1 / 2 : ℝ) := by linarith only [ht]
    have hEq : dyadBumpInvBase =ᶠ[nhds t] fun _ : ℝ => (0 : ℂ) := by
      filter_upwards [isOpen_Iio.mem_nhds (Set.mem_Iio.mpr hlt)] with x hx
      have hx' : x < (1 / 2 : ℝ) := Set.mem_Iio.mp hx
      exact dyadBumpInvBase_eq_zero_of_not_mem (fun h => by linarith only [h.1, hx'])
    exact contDiffAt_const.congr_of_eventuallyEq hEq

/-- Scaled dyadic inverse-weighted smooth bump `x ↦ (2^k / x) * dyadPart k x`, supported on `[2^k / 2, 2 * 2^k]`. -/
def dyadPartInv (k : ℕ) (x : ℝ) : ℂ :=
  if k = 0 then dyadBump0InvBase x else dyadBumpInvBase (x / (2 : ℝ) ^ k)

theorem dyadPartInv_apply {k : ℕ} {x : ℝ} (hx : 0 < x) :
    dyadPartInv k x = (((2 : ℝ) ^ k / x : ℝ) : ℂ) * dyadPart k x := by
  unfold dyadPartInv dyadPart
  split_ifs with hk
  · subst hk
    unfold dyadBump0InvBase
    rw [ite_eq_left hx, pow_zero, one_div, Complex.ofReal_mul]
  · unfold dyadBumpInvBase
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [ite_eq_left (div_pos hx h2k), inv_div, Complex.ofReal_mul]

theorem dyadPartInv_eq_zero_of_not_mem {k : ℕ} {x : ℝ}
    (hx : x ∉ Set.Icc ((2 : ℝ) ^ k / 2) (2 * (2 : ℝ) ^ k)) :
    dyadPartInv k x = 0 := by
  unfold dyadPartInv
  split_ifs with hk
  · subst hk
    exact dyadBump0InvBase_eq_zero_of_not_mem (by simpa [pow_zero] using hx)
  · refine dyadBumpInvBase_eq_zero_of_not_mem fun h => hx ?_
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    constructor
    · have := (le_div_iff₀ h2k).mp h.1; linarith only [this]
    · have := (div_le_iff₀ h2k).mp h.2; linarith only [this]

theorem dyadPartInv_contDiff (k : ℕ) : ContDiff ℝ 4 (dyadPartInv k) := by
  unfold dyadPartInv
  split_ifs
  · exact dyadBump0InvBase_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)
  · exact (dyadBumpInvBase_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).comp (contDiff_id.div_const _)

theorem exists_dyadPartInv_C4_bound :
    ∃ C_di : ℝ, 0 < C_di ∧ ∀ (k m : ℕ), m ≤ 4 → ∀ x : ℝ,
      ‖iteratedDeriv m (dyadPartInv k) x‖ ≤ C_di * ((2 : ℝ) ^ k) ^ (-(m : ℤ)) := by
  have hcomp0 : HasCompactSupport dyadBump0InvBase :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun x hx => by
      by_contra hnot; exact hx (dyadBump0InvBase_eq_zero_of_not_mem hnot)
  have hcomp1 : HasCompactSupport dyadBumpInvBase :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun x hx => by
      by_contra hnot; exact hx (dyadBumpInvBase_eq_zero_of_not_mem hnot)
  let bS0 : 𝓢(ℝ, ℂ) := hcomp0.toSchwartzMap dyadBump0InvBase_contDiff
  let bS1 : 𝓢(ℝ, ℂ) := hcomp1.toSchwartzMap dyadBumpInvBase_contDiff
  obtain ⟨K0, hK0_pos, hK0⟩ := exists_schwartz_Ck_bound bS0 4
  obtain ⟨K1, hK1_pos, hK1⟩ := exists_schwartz_Ck_bound bS1 4
  refine ⟨max K0 K1, lt_of_lt_of_le hK0_pos (le_max_left _ _), fun k m hm x => ?_⟩
  unfold dyadPartInv
  split_ifs with hk
  · subst hk
    simp only [pow_zero, one_zpow, mul_one]
    exact (hK0 m hm x).trans (le_max_left _ _)
  · have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hS := (schwartz_dilate_Ck_bound bS1 (n := 4) (K := K1) (M := (2 : ℝ) ^ k) h2k
      (fun j hj y => hK1 j hj y)).2 m hm x
    have heq : (fun y : ℝ => (bS1 : ℝ → ℂ) (y / (2 : ℝ) ^ k)) = fun y => dyadBumpInvBase (y / (2 : ℝ) ^ k) := rfl
    rw [heq] at hS
    exact hS.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (zpow_nonneg h2k.le _))

/-- Smooth bump on `log`-space equal to `1` on `[-1, 5]`, supported in `[-2, 6]`. -/
def bumpLogWide32 (v : ℝ) : ℝ :=
  Real.smoothTransition (v + 2) * Real.smoothTransition (6 - v)

theorem bumpLogWide32_eq_one {v : ℝ} (hv : v ∈ Set.Icc (-1 : ℝ) 5) : bumpLogWide32 v = 1 := by
  dsimp only [bumpLogWide32]
  rw [Real.smoothTransition.one_of_one_le (by linarith [hv.1]),
      Real.smoothTransition.one_of_one_le (by linarith [hv.2]), one_mul]

theorem bumpLogWide32_eq_zero_of_not_mem {v : ℝ} (hv : v ∉ Set.Icc (-2 : ℝ) 6) : bumpLogWide32 v = 0 := by
  dsimp only [bumpLogWide32]
  simp only [Set.mem_Icc, not_and_or, not_le] at hv
  rcases hv with hlt | hgt
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : v + 2 ≤ 0), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 6 - v ≤ 0), mul_zero]

theorem bumpLogWide32_contDiff : ContDiff ℝ (⊤ : ℕ∞) bumpLogWide32 :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

/-- Schwartz kernel `v ↦ bumpLog32 v * exp(-v) * 𝓕 dispPhiS (y * exp(-v))` giving exact `(1/r) * 𝓕 dispPhiS (y/r)`! -/
def mellinSepInvS32 (y : ℝ) : 𝓢(ℝ, ℂ) :=
  let F : 𝓢(ℝ, ℂ) := 𝓕 dispPhiS
  have hcomp : HasCompactSupport (fun v : ℝ => ((bumpLog32 v * Real.exp (-v) : ℝ) : ℂ) * F (y * Real.exp (-v))) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun v hv =>
      bumpLog32_support fun h0 => hv (by simp [h0])
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ => ((bumpLog32 v * Real.exp (-v) : ℝ) : ℂ) * F (y * Real.exp (-v))) :=
    (Complex.ofRealCLM.contDiff.comp (bumpLog32_contDiff.mul (Real.contDiff_exp.comp contDiff_neg))).mul
      ((F.smooth (⊤ : ℕ∞)).comp (contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg)))
  hcomp.toSchwartzMap hsm

theorem mellinSepInvS32_apply (y v : ℝ) :
    mellinSepInvS32 y v = ((Real.exp (-v) : ℝ) : ℂ) * mellinSepS32 y v := by
  change ((bumpLog32 v * Real.exp (-v) : ℝ) : ℂ) * (𝓕 dispPhiS : 𝓢(ℝ, ℂ)) (y * Real.exp (-v)) = _
  rw [mellinSepS32_apply, SchwartzMap.fourier_coe, Complex.ofReal_mul]; ring

theorem mellinSepInvS32_eq_fourier_inv (y : ℝ) {r : ℝ} (hr : r ∈ Set.Icc (1 : ℝ) 32) :
    ((1 / r : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) (y / r) =
      ∫ ξ : ℝ, 𝓕 (mellinSepInvS32 y : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log r) := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr.1
  have hlog_mem : Real.log r ∈ Set.Icc (0 : ℝ) 4 := by
    refine ⟨Real.log_nonneg hr.1, ?_⟩
    have h32 : Real.log r ≤ Real.log 32 := Real.log_le_log hr_pos hr.2
    have hlog32 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
      have : (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
      rw [this, Real.log_pow]; norm_num
    have hlog2 : Real.log 2 < 3 / 4 := by linarith only [Real.log_two_lt_d9]
    linarith only [h32, hlog32, hlog2]
  have hval : mellinSepInvS32 y (Real.log r) = ((1 / r : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) (y / r) := by
    rw [mellinSepInvS32_apply, mellinSepS32_apply, bumpLog32_eq_one hlog_mem, Complex.ofReal_one, one_mul,
      Real.exp_neg, Real.exp_log hr_pos, one_div, div_eq_mul_inv]
  rw [← hval]
  exact fourier_inv_schwartz (mellinSepInvS32 y) (Real.log r)

/-- Arbitrary-order uniform Fourier decay of `mellinSepInvS32 y` via Fubini convolution with `eS` + Peetre! -/
theorem exists_mellinSepInvS32_fourier_bound_N (N : ℕ) :
    ∃ C_sep : ℝ, 0 < C_sep ∧ ∀ (y ξ : ℝ),
      ‖𝓕 (mellinSepInvS32 y : ℝ → ℂ) ξ‖ ≤ C_sep / (1 + |ξ|) ^ N := by
  have he_comp : HasCompactSupport (fun v : ℝ => ((bumpLogWide32 v * Real.exp (-v) : ℝ) : ℂ)) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun v hv => by
      by_contra hnot; exact hv (by dsimp only; rw [bumpLogWide32_eq_zero_of_not_mem hnot, zero_mul, Complex.ofReal_zero])
  let eS : 𝓢(ℝ, ℂ) := he_comp.toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (bumpLogWide32_contDiff.mul (Real.contDiff_exp.comp contDiff_neg)))
  obtain ⟨Ce, hCe_pos, hCe⟩ := schwartz_fourier_decay eS N
  obtain ⟨Cm, hCm_pos, hCm⟩ := exists_mellinSepS32_fourier_bound_N (N + 2)
  refine ⟨Ce * Cm * Real.pi, by positivity, fun y ξ => ?_⟩
  have hprod_eq : ∀ v : ℝ, mellinSepInvS32 y v = (eS : ℝ → ℂ) v * mellinSepS32 y v := fun v => by
    rw [mellinSepInvS32_apply]
    by_cases hv : v ∈ Set.Icc (-1 : ℝ) 5
    · change _ = ((bumpLogWide32 v * Real.exp (-v) : ℝ) : ℂ) * mellinSepS32 y v
      rw [bumpLogWide32_eq_one hv, one_mul]
    · rw [mellinSepS32_eq_zero_of_not_mem y hv, mul_zero, mul_zero]
  have hF_conv : 𝓕 (mellinSepInvS32 y : ℝ → ℂ) ξ =
      ∫ η : ℝ, 𝓕 (mellinSepS32 y : ℝ → ℂ) η * 𝓕 (eS : ℝ → ℂ) (ξ - η) := by
    have heq_f : ∀ v : ℝ, mellinSepInvS32 y v =
        (eS : ℝ → ℂ) v * ∫ η : ℝ, 𝓕 (mellinSepS32 y : ℝ → ℂ) η * crossCuspExp (η * v) := fun v => by
      rw [hprod_eq v, ← fourier_inv_schwartz (mellinSepS32 y) v]
    have hF_m_int : Integrable (𝓕 (mellinSepS32 y : ℝ → ℂ)) := by
      have heq : (𝓕 (mellinSepS32 y : ℝ → ℂ)) = ⇑(𝓕 (mellinSepS32 y) : 𝓢(ℝ, ℂ)) := by
        funext u; exact congrFun (SchwartzMap.fourier_coe (mellinSepS32 y)).symm u
      rw [heq]; exact (𝓕 (mellinSepS32 y)).integrable
    have hprod_int : Integrable (Function.uncurry fun v η : ℝ =>
        crossCuspExp (-v * ξ) * (eS : ℝ → ℂ) v * (𝓕 (mellinSepS32 y : ℝ → ℂ) η * crossCuspExp (η * v))) := by
      have hmeas : AEStronglyMeasurable (Function.uncurry fun v η : ℝ =>
          crossCuspExp (-v * ξ) * (eS : ℝ → ℂ) v * (𝓕 (mellinSepS32 y : ℝ → ℂ) η * crossCuspExp (η * v)))
          (volume.prod volume) := by
        have hcontF : Continuous (𝓕 (mellinSepS32 y : ℝ → ℂ)) := by
          have heq : (𝓕 (mellinSepS32 y : ℝ → ℂ)) = ⇑(𝓕 (mellinSepS32 y) : 𝓢(ℝ, ℂ)) := by
            funext u; exact congrFun (SchwartzMap.fourier_coe (mellinSepS32 y)).symm u
          rw [heq]; exact (𝓕 (mellinSepS32 y)).continuous
        have hcont_exp1 : Continuous (fun p : ℝ × ℝ => crossCuspExp (-p.1 * ξ)) := by
          unfold crossCuspExp; fun_prop
        have hcont_exp2 : Continuous (fun p : ℝ × ℝ => crossCuspExp (p.2 * p.1)) := by
          unfold crossCuspExp; fun_prop
        exact ((hcont_exp1.mul (eS.continuous.comp continuous_fst)).mul
          ((hcontF.comp continuous_snd).mul hcont_exp2)).aestronglyMeasurable
      refine (eS.integrable.norm.mul_prod hF_m_int.norm).mono' hmeas (Eventually.of_forall fun ⟨v, η⟩ => ?_)
      dsimp only [Function.uncurry_apply_pair]
      rw [norm_mul, norm_mul, norm_mul, crossCuspExp_norm, crossCuspExp_norm, one_mul, mul_one]
    rw [Real.fourier_eq']
    have hL : (∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * inner ℝ v ξ) * Complex.I) • mellinSepInvS32 y v) =
        ∫ v : ℝ, ∫ η : ℝ, crossCuspExp (-v * ξ) * (eS : ℝ → ℂ) v *
          (𝓕 (mellinSepS32 y : ℝ → ℂ) η * crossCuspExp (η * v)) := by
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      dsimp only
      have hexp : Complex.exp (↑(-2 * Real.pi * inner ℝ v ξ) * Complex.I) = crossCuspExp (-v * ξ) := by
        unfold crossCuspExp; congr 1; simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring
      rw [smul_eq_mul, hexp, heq_f v, ← mul_assoc, ← MeasureTheory.integral_const_mul]
    rw [hL, MeasureTheory.integral_integral_swap hprod_int]
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    dsimp only
    have hR : (∫ v : ℝ, crossCuspExp (-v * ξ) * (eS : ℝ → ℂ) v *
        (𝓕 (mellinSepS32 y : ℝ → ℂ) η * crossCuspExp (η * v))) =
        𝓕 (mellinSepS32 y : ℝ → ℂ) η * ∫ v : ℝ, crossCuspExp (-v * (ξ - η)) * (eS : ℝ → ℂ) v := by
      rw [← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      dsimp only
      have hexp : crossCuspExp (-v * ξ) * crossCuspExp (η * v) = crossCuspExp (-v * (ξ - η)) := by
        rw [← crossCuspExp_add_eq]; congr 1; ring
      calc crossCuspExp (-v * ξ) * (eS : ℝ → ℂ) v * (𝓕 (mellinSepS32 y : ℝ → ℂ) η * crossCuspExp (η * v))
          = 𝓕 (mellinSepS32 y : ℝ → ℂ) η * ((crossCuspExp (-v * ξ) * crossCuspExp (η * v)) * (eS : ℝ → ℂ) v) := by ring
        _ = 𝓕 (mellinSepS32 y : ℝ → ℂ) η * (crossCuspExp (-v * (ξ - η)) * (eS : ℝ → ℂ) v) := by rw [hexp]
    rw [hR]
    refine congrArg (𝓕 (mellinSepS32 y : ℝ → ℂ) η * ·) ?_
    rw [Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only
    rw [smul_eq_mul]
    refine congrArg (· * (eS : ℝ → ℂ) v) ?_
    unfold crossCuspExp; congr 1; simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring
  rw [hF_conv]
  have hpt (η : ℝ) : ‖𝓕 (mellinSepS32 y : ℝ → ℂ) η * 𝓕 (eS : ℝ → ℂ) (ξ - η)‖ ≤
      (Ce * Cm / (1 + |ξ|) ^ N) * (1 + η ^ 2)⁻¹ := by
    rw [norm_mul]
    have h1 := hCm y η
    have h2 := hCe (ξ - η)
    have hpeetre : 1 + |ξ| ≤ (1 + |ξ - η|) * (1 + |η|) := by
      have htri : |ξ| ≤ |ξ - η| + |η| := by simpa [sub_add_cancel] using abs_add_le (ξ - η) η
      nlinarith [abs_nonneg (ξ - η), abs_nonneg η]
    have hpeetreN : (1 + |ξ|) ^ N ≤ (1 + |ξ - η|) ^ N * (1 + |η|) ^ N := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hpeetre N
    have hsq : 1 + η ^ 2 ≤ (1 + |η|) ^ 2 := by
      have h0 : 0 ≤ |η| := abs_nonneg η
      have : |η| ^ 2 = η ^ 2 := sq_abs η
      nlinarith
    calc ‖𝓕 (mellinSepS32 y : ℝ → ℂ) η‖ * ‖𝓕 (eS : ℝ → ℂ) (ξ - η)‖
        ≤ (Cm / (1 + |η|) ^ (N + 2)) * (Ce / (1 + |ξ - η|) ^ N) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = (Ce * Cm / ((1 + |ξ - η|) ^ N * (1 + |η|) ^ N)) * ((1 + |η|) ^ 2)⁻¹ := by
          rw [pow_add]; field_simp [show (1 + |η|) ≠ 0 by positivity, show (1 + |ξ - η|) ≠ 0 by positivity]
      _ ≤ (Ce * Cm / (1 + |ξ|) ^ N) * (1 + η ^ 2)⁻¹ :=
          mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity) hpeetreN)
            (inv_anti₀ (by positivity) hsq) (by positivity) (by positivity)
  have hint_dom : Integrable (fun η : ℝ => (Ce * Cm / (1 + |ξ|) ^ N) * (1 + η ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul _
  calc ‖∫ η : ℝ, 𝓕 (mellinSepS32 y : ℝ → ℂ) η * 𝓕 (eS : ℝ → ℂ) (ξ - η)‖
      ≤ ∫ η : ℝ, ‖𝓕 (mellinSepS32 y : ℝ → ℂ) η * 𝓕 (eS : ℝ → ℂ) (ξ - η)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ η : ℝ, (Ce * Cm / (1 + |ξ|) ^ N) * (1 + η ^ 2)⁻¹ :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hint_dom (Eventually.of_forall hpt)
    _ = (Ce * Cm / (1 + |ξ|) ^ N) * Real.pi := by
        rw [MeasureTheory.integral_const_mul, integral_univ_inv_one_add_sq]
    _ = Ce * Cm * Real.pi / (1 + |ξ|) ^ N := by ring

/-- Exact Mellin separation of `(M₁ / L) * 𝓕 dispPhiS (ε_h * h * M₁ / L) * dyadPart k h` for
`h ∈ [H₀ / 2, 2 H₀]` (`H₀ = 2^k`) and `L / L_g ∈ [1, 8]` using `mellinSepInvS32_eq_fourier_inv`! -/
theorem mellinSep_h_L_identity {M₁ L L_g : ℝ} {k : ℕ} {ε_h : ℝ} {h : ℕ}
    (hLg : 0 < L_g) (hL_lo : L_g ≤ L) (hL_hi : L ≤ 8 * L_g)
    (_hεh : |ε_h| = 1) (hh : 1 ≤ h) :
    let H₀ : ℝ := (2 : ℝ) ^ k
    let y₀ : ℝ := ε_h * (2 * H₀ * M₁ / L_g)
    ((M₁ / L : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) (ε_h * (h : ℝ) * M₁ / L) * dyadPart k (h : ℝ) =
      ((2 * M₁ / L_g : ℝ) : ℂ) *
        ∫ u : ℝ, 𝓕 (mellinSepInvS32 y₀ : ℝ → ℂ) u * crossCuspExp (u * Real.log 2) *
          crossCuspExp (u * Real.log (L / L_g)) *
          (dyadPartInv k (h : ℝ) * crossCuspExp (-u * Real.log ((h : ℝ) / H₀))) := by
  intro H₀ y₀
  have hH₀ : 0 < H₀ := by unfold H₀; positivity
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hL_pos : 0 < L := lt_of_lt_of_le hLg hL_lo
  by_cases hmem : (h : ℝ) ∈ Set.Icc (H₀ / 2) (2 * H₀)
  · set r' : ℝ := 2 * (H₀ / (h : ℝ)) * (L / L_g)
    have hr'_mem : r' ∈ Set.Icc (1 : ℝ) 32 := by
      unfold r'
      have h1 : (1 / 2 : ℝ) ≤ H₀ / (h : ℝ) := (le_div_iff₀ hh_pos).mpr (by linarith only [hmem.2])
      have h2 : H₀ / (h : ℝ) ≤ 2 := (div_le_iff₀ hh_pos).mpr (by linarith only [hmem.1])
      have h3 : (1 : ℝ) ≤ L / L_g := (one_le_div hLg).mpr hL_lo
      have h4 : L / L_g ≤ 8 := (div_le_iff₀ hLg).mpr hL_hi
      constructor <;> nlinarith only [h1, h2, h3, h4]
    have hm := mellinSepInvS32_eq_fourier_inv y₀ hr'_mem
    have hy_div : y₀ / r' = ε_h * (h : ℝ) * M₁ / L := by
      unfold y₀ r'; field_simp [hLg.ne', hL_pos.ne', hH₀.ne', hh_pos.ne']
    rw [hy_div] at hm
    have hlog_r' : Real.log r' = Real.log 2 + Real.log (L / L_g) - Real.log ((h : ℝ) / H₀) := by
      unfold r'
      have hrat1 : 2 * (H₀ / (h : ℝ)) * (L / L_g) = (2 * (L / L_g)) / ((h : ℝ) / H₀) := by
        field_simp [hh_pos.ne', hH₀.ne', hLg.ne']
      rw [hrat1, Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
    have hpull :
        ((M₁ / L : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) (ε_h * (h : ℝ) * M₁ / L) * dyadPart k (h : ℝ) =
        ((2 * M₁ / L_g : ℝ) : ℂ) * dyadPartInv k (h : ℝ) *
          (((1 / r' : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) (ε_h * (h : ℝ) * M₁ / L)) := by
      rw [dyadPartInv_apply hh_pos]
      have hreal : (M₁ / L : ℝ) = (2 * M₁ / L_g) * (H₀ / (h : ℝ)) * (1 / r') := by
        unfold r'; field_simp [hLg.ne', hL_pos.ne', hH₀.ne', hh_pos.ne']
      have hC : ((M₁ / L : ℝ) : ℂ) = ((2 * M₁ / L_g : ℝ) : ℂ) * ((H₀ / (h : ℝ) : ℝ) : ℂ) * ((1 / r' : ℝ) : ℂ) := by
        exact_mod_cast hreal
      rw [hC]; unfold H₀; ring
    rw [hpull, hm, mul_assoc, ← MeasureTheory.integral_const_mul (dyadPartInv k (h : ℝ))]
    refine congrArg (((2 * M₁ / L_g : ℝ) : ℂ) * ·) (integral_congr_ae (Eventually.of_forall fun u => ?_))
    dsimp only
    have hexp : crossCuspExp (u * Real.log r') =
        crossCuspExp (u * Real.log 2) * crossCuspExp (u * Real.log (L / L_g)) *
        crossCuspExp (-u * Real.log ((h : ℝ) / H₀)) := by
      rw [← crossCuspExp_add_eq, ← crossCuspExp_add_eq, hlog_r']; congr 1; ring
    rw [hexp]; ring
  · have hd0 : dyadPart k (h : ℝ) = 0 := dyadPart_support k (h : ℝ) hmem
    have hdi0 : dyadPartInv k (h : ℝ) = 0 := dyadPartInv_eq_zero_of_not_mem hmem
    simp [hd0, hdi0]

/-- Exact `(j, c)` Mellin separation matching `geomDisp` verbatim:
using the nonnegative majorant `(C_s / c) * dispPhi (c / C_s)` (`≥ 1/2` on `[C_s, 2 C_s]`),
`(C_s / c)` cancels `(c / C_s)` identically to produce `dispPhiS (c / C_s) * crossCuspExp (ξ * log (c / C_s))`
and `dyadPartInv k_j j * crossCuspExp (-ξ * log (j / 2^{k_j}))`! -/
theorem mellinSep_j_c_identity {A_scale C_s : ℝ} {k_j j c : ℕ} {ε_j : ℝ}
    (hCs : 0 < C_s) (hj : 1 ≤ j) (hc : 1 ≤ c) :
    let M_j : ℝ := (2 : ℝ) ^ k_j
    let y_j : ℝ := ε_j * (4 * M_j * A_scale / C_s)
    (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
      𝓕 (dispPhiS : ℝ → ℂ) (ε_j * (j : ℝ) * A_scale / (c : ℝ)) * dyadPart k_j (j : ℝ) =
      (4 : ℂ) * ∫ ξ : ℝ, 𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
        (dispPhiS ((c : ℝ) / C_s) * crossCuspExp (ξ * Real.log ((c : ℝ) / C_s))) *
        (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) := by
  intro M_j y_j
  have hMj : 0 < M_j := by unfold M_j; positivity
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  by_cases hc_mem : (c : ℝ) / C_s ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)
  · by_cases hj_mem : (j : ℝ) ∈ Set.Icc (M_j / 2) (2 * M_j)
    · set r' : ℝ := 4 * ((c : ℝ) / C_s) * (M_j / (j : ℝ))
      have hr'_mem : r' ∈ Set.Icc (1 : ℝ) 32 := by
        unfold r'
        have h1 : (1 / 2 : ℝ) ≤ M_j / (j : ℝ) := (le_div_iff₀ hj_pos).mpr (by linarith only [hj_mem.2])
        have h2 : M_j / (j : ℝ) ≤ 2 := (div_le_iff₀ hj_pos).mpr (by linarith only [hj_mem.1])
        constructor <;> nlinarith only [h1, h2, hc_mem.1, hc_mem.2]
      have hm := mellinSepInvS32_eq_fourier_inv y_j hr'_mem
      have hy_div : y_j / r' = ε_j * (j : ℝ) * A_scale / (c : ℝ) := by
        unfold y_j r'; field_simp [hCs.ne', hc_pos.ne', hMj.ne', hj_pos.ne']
      rw [hy_div] at hm
      have hlog_r' : Real.log r' = Real.log 4 + Real.log ((c : ℝ) / C_s) - Real.log ((j : ℝ) / M_j) := by
        unfold r'
        have hrat1 : 4 * ((c : ℝ) / C_s) * (M_j / (j : ℝ)) = (4 * ((c : ℝ) / C_s)) / ((j : ℝ) / M_j) := by
          field_simp [hj_pos.ne', hMj.ne', hCs.ne']
        rw [hrat1, Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
      have hpull :
          (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
            𝓕 (dispPhiS : ℝ → ℂ) (ε_j * (j : ℝ) * A_scale / (c : ℝ)) * dyadPart k_j (j : ℝ) =
          (4 : ℂ) * (dispPhiS ((c : ℝ) / C_s) * dyadPartInv k_j (j : ℝ)) *
            (((1 / r' : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) (ε_j * (j : ℝ) * A_scale / (c : ℝ))) := by
        rw [dyadPartInv_apply hj_pos]
        have hreal : (C_s / (c : ℝ)) = 4 * (M_j / (j : ℝ)) * (1 / r') := by
          unfold r'; field_simp [hCs.ne', hc_pos.ne', hMj.ne', hj_pos.ne']
        have hC : ((C_s / (c : ℝ) : ℝ) : ℂ) = (4 : ℂ) * ((M_j / (j : ℝ) : ℝ) : ℂ) * ((1 / r' : ℝ) : ℂ) := by
          exact_mod_cast hreal
        rw [hC]; unfold M_j; ring
      rw [hpull, hm, mul_assoc, ← MeasureTheory.integral_const_mul (dispPhiS ((c : ℝ) / C_s) * dyadPartInv k_j (j : ℝ))]
      refine congrArg ((4 : ℂ) * ·) (integral_congr_ae (Eventually.of_forall fun ξ => ?_))
      dsimp only
      have hexp : crossCuspExp (ξ * Real.log r') =
          crossCuspExp (ξ * Real.log 4) * crossCuspExp (ξ * Real.log ((c : ℝ) / C_s)) *
          crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j)) := by
        rw [← crossCuspExp_add_eq, ← crossCuspExp_add_eq, hlog_r']; congr 1; ring
      rw [hexp]; ring
    · have hd0 : dyadPart k_j (j : ℝ) = 0 := dyadPart_support k_j (j : ℝ) hj_mem
      have hdi0 : dyadPartInv k_j (j : ℝ) = 0 := dyadPartInv_eq_zero_of_not_mem hj_mem
      simp [hd0, hdi0]
  · have hdp0 : dispPhiS ((c : ℝ) / C_s) = 0 := by
      rw [dispPhiS_apply, dispPhi_eq_zero_of_not_mem hc_mem, Complex.ofReal_zero]
    simp [hdp0]

/-! ### 2. Shifted `k₂ ≡ k₁ (mod f₁)` Poisson summation into `kloostermanSum` (Case 2B) -/

/-- Exact shifted `k₂ ≡ k₁ (mod f₁)` Poisson summation into `kloostermanSum`:
when `f₁.Coprime M` and `c_cop.Coprime M`, the factor `f₁` cancels INSIDE `kloostermanSum`
via `kloostermanSum_mul_unit_right`, leaving ONLY the `x`-independent twist `s1InvPhaseBfi f₁ M (j * k₁)`! -/
theorem s1_shifted_b_poisson_kloosterman {K₀ M c_cop f₁ k₁ : ℕ} [NeZero M]
    (hK₀ : 1 ≤ K₀) (hM : 1 ≤ M) (hf₁ : 1 ≤ f₁)
    (hc_cop : c_cop.Coprime M) (hf_cop : f₁.Coprime M) (N : ℤ) :
    (∑ b ∈ (Finset.Icc 1 (3 * K₀)).filter (fun b => b % f₁ = k₁ % f₁),
        dispPhiS ((b : ℝ) / (K₀ : ℝ)) * s1InvPhaseBfi M (c_cop * b) ((f₁ : ℤ) * N)) =
      ((K₀ : ℂ) / ((f₁ * M : ℕ) : ℂ)) *
        ∑' j : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)) *
          s1InvPhaseBfi f₁ M (j * (k₁ : ℤ)) *
          kloostermanSum M (j : ZMod M)
            ((N : ZMod M) * (↑(ZMod.unitOfCoprime c_cop hc_cop)⁻¹ : ZMod M)) := by
  have : NeZero f₁ := ⟨by omega⟩
  have : NeZero (f₁ * M) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := by positivity
  have hR : ⌈3 * (K₀ : ℝ)⌉₊ ≤ 3 * K₀ := by
    have hcast : 3 * (K₀ : ℝ) = ((3 * K₀ : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, Nat.ceil_natCast]
  -- CRT inverses `u_f ≡ f₁⁻¹ (mod M)` and `v_M ≡ M⁻¹ (mod f₁)`.
  let u_f : ℕ := (↑(ZMod.unitOfCoprime f₁ hf_cop)⁻¹ : ZMod M).val
  let v_M : ℕ := (↑(ZMod.unitOfCoprime M hf_cop.symm)⁻¹ : ZMod f₁).val
  have huf_mod : (f₁ : ZMod M) * (u_f : ZMod M) = 1 := by
    dsimp only [u_f]; rw [ZMod.natCast_zmod_val]
    change (ZMod.unitOfCoprime f₁ hf_cop : ZMod M) * (↑(ZMod.unitOfCoprime f₁ hf_cop)⁻¹ : ZMod M) = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hvM_mod : (M : ZMod f₁) * (v_M : ZMod f₁) = 1 := by
    dsimp only [v_M]; rw [ZMod.natCast_zmod_val]
    change (ZMod.unitOfCoprime M hf_cop.symm : ZMod f₁) * (↑(ZMod.unitOfCoprime M hf_cop.symm)⁻¹ : ZMod f₁) = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  let rx (x : (ZMod M)ˣ) : ℤ := (f₁ : ℤ) * (u_f : ℤ) * ((x : ZMod M).val : ℤ) + (M : ℤ) * (v_M : ℤ) * (k₁ : ℤ)
  have hcrt (b : ℕ) (x : (ZMod M)ˣ) :
      ((b : ZMod M) = (x : ZMod M) ∧ b % f₁ = k₁ % f₁) ↔ (b : ℤ) ≡ rx x [ZMOD (f₁ * M : ℕ)] := by
    have hmod_M : (b : ZMod M) = (x : ZMod M) ↔ (M : ℤ) ∣ ((b : ℤ) - rx x) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hrxM : (rx x : ZMod M) = (x : ZMod M) := by
        dsimp only [rx]; push_cast; rw [huf_mod, one_mul, ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, zero_mul, add_zero]
      rw [Int.cast_sub, Int.cast_natCast, hrxM, sub_eq_zero]
    have hmod_f : b % f₁ = k₁ % f₁ ↔ (f₁ : ℤ) ∣ ((b : ℤ) - rx x) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hrxf : (rx x : ZMod f₁) = (k₁ : ZMod f₁) := by
        dsimp only [rx]; push_cast; rw [ZMod.natCast_self, zero_mul, zero_mul, zero_add, hvM_mod, one_mul]
      rw [Int.cast_sub, Int.cast_natCast, hrxf, sub_eq_zero, ZMod.natCast_eq_natCast_iff, Nat.ModEq]
    rw [hmod_M, hmod_f, Int.modEq_iff_dvd]
    have hcopZ : IsCoprime (f₁ : ℤ) (M : ℤ) := hf_cop.isCoprime
    constructor
    · rintro ⟨h1, h2⟩; rw [Nat.cast_mul]; exact dvd_sub_comm.mp (hcopZ.mul_dvd h2 h1)
    · intro h; rw [Nat.cast_mul] at h; have h' := dvd_sub_comm.mp h
      exact ⟨dvd_trans (dvd_mul_left (M : ℤ) (f₁ : ℤ)) h', dvd_trans (dvd_mul_right (f₁ : ℤ) (M : ℤ)) h'⟩
  set N' : ZMod M := (N : ZMod M) * (↑(ZMod.unitOfCoprime c_cop hc_cop)⁻¹ : ZMod M)
  -- Partition `b` by `x = (b : (ZMod M)ˣ)` and apply `poisson_Icc_modEq` to each CRT class `b ≡ rx x [ZMOD f₁*M]`!
  have hLHS :
      (∑ b ∈ (Finset.Icc 1 (3 * K₀)).filter (fun b => b % f₁ = k₁ % f₁),
          dispPhiS ((b : ℝ) / (K₀ : ℝ)) * s1InvPhaseBfi M (c_cop * b) ((f₁ : ℤ) * N)) =
      ∑ x : (ZMod M)ˣ, ZMod.stdAddChar ((f₁ : ZMod M) * N' * (↑x⁻¹ : ZMod M)) *
        (∑ b ∈ (Finset.Icc 1 (3 * K₀)).filter (fun b : ℕ => (b : ℤ) ≡ rx x [ZMOD (f₁ * M : ℕ)]),
          dispPhiS ((b : ℝ) / (K₀ : ℝ))) := by
    have hfilt :
        (∑ b ∈ (Finset.Icc 1 (3 * K₀)).filter (fun b => b % f₁ = k₁ % f₁),
            dispPhiS ((b : ℝ) / (K₀ : ℝ)) * s1InvPhaseBfi M (c_cop * b) ((f₁ : ℤ) * N)) =
        ∑ b ∈ ((Finset.Icc 1 (3 * K₀)).filter (fun b => b % f₁ = k₁ % f₁)).filter (fun b => b.Coprime M),
            dispPhiS ((b : ℝ) / (K₀ : ℝ)) * s1InvPhaseBfi M (c_cop * b) ((f₁ : ℤ) * N) := by
      symm; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : b.Coprime M
      · rw [ite_eq_left hb]
      · rw [ite_eq_right hb, s1InvPhaseBfi_eq_zero_of_not_coprime _ (fun h => hb (Nat.coprime_mul_iff_left.mp h).2), mul_zero]
    rw [hfilt, ← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod M)ˣ))
      (g := fun b => if h : b.Coprime M then ZMod.unitOfCoprime b h else 1) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    have hset : (((Finset.Icc 1 (3 * K₀)).filter (fun b => b % f₁ = k₁ % f₁)).filter (fun b => b.Coprime M)).filter
          (fun b => (if h : b.Coprime M then ZMod.unitOfCoprime b h else 1) = x) =
        (Finset.Icc 1 (3 * K₀)).filter (fun b : ℕ => (b : ℤ) ≡ rx x [ZMOD (f₁ * M : ℕ)]) := by
      ext b; simp only [Finset.mem_filter, ← hcrt b x]
      constructor
      · rintro ⟨⟨⟨hbI, hbf⟩, hbc⟩, hux⟩
        rw [dite_eq_left hbc] at hux; exact ⟨hbI, by rw [← hux]; rfl, hbf⟩
      · rintro ⟨hbI, hbz, hbf⟩
        have hbc : b.Coprime M := (ZMod.isUnit_iff_coprime b M).mp (hbz ▸ x.isUnit)
        refine ⟨⟨⟨hbI, hbf⟩, hbc⟩, ?_⟩
        rw [dite_eq_left hbc]; ext; exact hbz
    rw [hset]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hpair := (hcrt b x).mpr (Finset.mem_filter.mp hb).2
    have hbc : b.Coprime M := (ZMod.isUnit_iff_coprime b M).mp (hpair.1 ▸ x.isUnit)
    have hcb : (c_cop * b).Coprime M := hc_cop.mul_left hbc
    rw [s1InvPhaseBfi_eq_of_coprime _ hcb, mul_comm]
    congr 2
    have hu_eq : ZMod.unitOfCoprime (c_cop * b) hcb = ZMod.unitOfCoprime c_cop hc_cop * x := by
      ext; simp [ZMod.coe_unitOfCoprime, hpair.1]
    rw [hu_eq, mul_inv_rev, Units.val_mul]; dsimp only [N']; push_cast; ring
  rw [hLHS]
  -- Apply `poisson_Icc_modEq` to each `x` and swap the finite `x`-sum with `∑' j : ℤ`!
  have hfM1 : 1 ≤ f₁ * M := Nat.mul_pos hf₁ hM
  have hpois (x : (ZMod M)ˣ) := poisson_Icc_modEq dispPhiS (fun t ht => by
    rw [dispPhiS_apply, dispPhi_eq_zero_of_not_mem ht, Complex.ofReal_zero]) hK₀_pos hfM1 hR (rx x)
  have hsum_j (x : (ZMod M)ˣ) : Summable (fun j : ℤ =>
      ZMod.stdAddChar ((f₁ : ZMod M) * N' * (↑x⁻¹ : ZMod M)) *
        (𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)) *
          crossCuspExp (((rx x * j : ℤ) : ℝ) / ((f₁ * M : ℕ) : ℝ)))) := by
    obtain ⟨C2, hC2_pos, hC2⟩ := schwartz_fourier_decay dispPhiS 2
    set α : ℝ := (K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)
    have hα : 0 < α := by unfold α; positivity
    have hsum_nat : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)
    have hsum_int : Summable (fun j : ℤ => if j = 0 then (1 : ℝ) else ((j.natAbs : ℝ) ^ 2)⁻¹) := by
      rw [summable_int_iff_summable_nat_and_neg]
      have hnat : Summable (fun n : ℕ => if n = 0 then (1 : ℝ) else ((n : ℝ) ^ 2)⁻¹) :=
        hsum_nat.congr_cofinite (Filter.eventually_cofinite.mpr (Set.Finite.subset (Set.finite_singleton 0) (fun n hn => by
          simp only [Set.mem_ofPred_eq] at hn; by_contra h0; exact hn (ite_eq_right h0).symm)))
      refine ⟨?_, ?_⟩
      · simpa using hnat
      · simpa using hnat
    refine Summable.of_norm_bounded (g := fun j : ℤ => (C2 * max 1 (α⁻¹ ^ 2)) * (if j = 0 then (1 : ℝ) else ((j.natAbs : ℝ) ^ 2)⁻¹))
      (hsum_int.mul_left _) (fun j => ?_)
    rw [norm_mul, norm_mul, crossCuspExp_norm, mul_one]
    have hstd : ‖ZMod.stdAddChar ((f₁ : ZMod M) * N' * (↑x⁻¹ : ZMod M))‖ = 1 := by
      have hz : ((f₁ : ZMod M) * N' * (↑x⁻¹ : ZMod M)) = ((((f₁ : ZMod M) * N' * (↑x⁻¹ : ZMod M)).val : ℤ) : ZMod M) := by simp
      rw [hz, stdAddChar_intCast_eq_e M _, crossCuspExp_norm]
    rw [hstd, one_mul, mul_div_assoc]
    refine (hC2 _).trans ?_
    by_cases hj0 : j = 0
    · subst hj0; simp only [ite_true, Int.cast_zero, zero_mul, abs_zero, add_zero, one_pow, div_one, mul_one]
      exact le_mul_of_one_le_right hC2_pos.le (le_max_left _ _)
    · rw [ite_eq_right hj0]
      have hj_pos : (0 : ℝ) < (j.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hj0
      have hge : (α * (j.natAbs : ℝ)) ^ 2 ≤ (1 + |(j : ℝ) * α|) ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        rw [abs_mul, abs_of_pos hα, mul_comm]
        have hnat_eq : |(j : ℝ)| = (j.natAbs : ℝ) := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
        rw [hnat_eq]; linarith
      have hdiv : C2 / (1 + |(j : ℝ) * α|) ^ 2 ≤ C2 * (α⁻¹ ^ 2) * ((j.natAbs : ℝ) ^ 2)⁻¹ := by
        have h1 := div_le_div_of_nonneg_left hC2_pos.le (by positivity) hge
        refine h1.trans_eq ?_
        field_simp [hα.ne', hj_pos.ne']
      refine hdiv.trans ?_
      have hm : α⁻¹ ^ 2 ≤ max 1 (α⁻¹ ^ 2) := le_max_right _ _
      gcongr
  have hrew1 :
      (∑ x : (ZMod M)ˣ, ZMod.stdAddChar ((f₁ : ZMod M) * N' * (↑x⁻¹ : ZMod M)) *
          (∑ b ∈ (Finset.Icc 1 (3 * K₀)).filter (fun b : ℕ => (b : ℤ) ≡ rx x [ZMOD (f₁ * M : ℕ)]),
            dispPhiS ((b : ℝ) / (K₀ : ℝ)))) =
      ((K₀ : ℂ) / ((f₁ * M : ℕ) : ℂ)) *
        ∑' j : ℤ, ∑ x : (ZMod M)ˣ,
          ZMod.stdAddChar ((f₁ : ZMod M) * N' * (↑x⁻¹ : ZMod M)) *
            (𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)) *
              crossCuspExp (((rx x * j : ℤ) : ℝ) / ((f₁ * M : ℕ) : ℝ))) := by
    simp_rw [hpois]
    have hpull : (∑ x : (ZMod M)ˣ, ZMod.stdAddChar ((f₁ : ZMod M) * N' * (↑x⁻¹ : ZMod M)) *
        ((((K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ) : ℝ) : ℂ) *
          ∑' j : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)) *
            crossCuspExp (((rx x * j : ℤ) : ℝ) / ((f₁ * M : ℕ) : ℝ)))) =
        ((K₀ : ℂ) / ((f₁ * M : ℕ) : ℂ)) *
          ∑ x : (ZMod M)ˣ, ∑' j : ℤ, ZMod.stdAddChar ((f₁ : ZMod M) * N' * (↑x⁻¹ : ZMod M)) *
            (𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)) *
              crossCuspExp (((rx x * j : ℤ) : ℝ) / ((f₁ * M : ℕ) : ℝ))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
      have hcast : ((((K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ) : ℝ) : ℂ)) = (K₀ : ℂ) / ((f₁ * M : ℕ) : ℂ) := by
        rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
      rw [hcast, mul_left_comm, ← tsum_mul_left]
    rw [hpull, Summable.tsum_finsetSum (fun x _ => hsum_j x)]
  rw [hrew1]; congr 1; refine tsum_congr fun j => ?_
  -- Split `crossCuspExp (rx x * j / (f₁ * M)) = s1InvPhaseBfi f₁ M (j * k₁) * stdAddChar (j * f₁⁻¹ * x)`!
  have hsplit_x (x : (ZMod M)ˣ) :
      crossCuspExp (((rx x * j : ℤ) : ℝ) / ((f₁ * M : ℕ) : ℝ)) =
        s1InvPhaseBfi f₁ M (j * (k₁ : ℤ)) *
        ZMod.stdAddChar (((j : ZMod M) * (↑(ZMod.unitOfCoprime f₁ hf_cop)⁻¹ : ZMod M)) * (x : ZMod M)) := by
    have hfrac : (((rx x * j : ℤ) : ℝ) / ((f₁ * M : ℕ) : ℝ)) =
        (((j * (k₁ : ℤ) * (v_M : ℤ) : ℤ) : ℝ) / (f₁ : ℝ)) +
        (((j * (u_f : ℤ) * ((x : ZMod M).val : ℤ) : ℤ) : ℝ) / (M : ℝ)) := by
      dsimp only [rx]; push_cast
      field_simp [show (f₁ : ℝ) ≠ 0 by positivity, show (M : ℝ) ≠ 0 by positivity]; ring
    rw [hfrac, crossCuspExp_add_eq]
    congr 1
    · rw [s1InvPhaseBfi_eq_of_coprime _ hf_cop.symm, ← stdAddChar_intCast_eq_e f₁ (j * (k₁ : ℤ) * (v_M : ℤ))]
      congr 1; push_cast; dsimp only [v_M]; rw [ZMod.natCast_zmod_val]
    · rw [← stdAddChar_intCast_eq_e M (j * (u_f : ℤ) * ((x : ZMod M).val : ℤ))]
      congr 1; push_cast; dsimp only [u_f]; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hkl_sum :
      (∑ x : (ZMod M)ˣ, ZMod.stdAddChar ((f₁ : ZMod M) * N' * (↑x⁻¹ : ZMod M)) *
        ZMod.stdAddChar (((j : ZMod M) * (↑(ZMod.unitOfCoprime f₁ hf_cop)⁻¹ : ZMod M)) * (x : ZMod M))) =
      kloostermanSum M (j : ZMod M) N' := by
    have h1 : (∑ x : (ZMod M)ˣ, ZMod.stdAddChar ((f₁ : ZMod M) * N' * (↑x⁻¹ : ZMod M)) *
        ZMod.stdAddChar (((j : ZMod M) * (↑(ZMod.unitOfCoprime f₁ hf_cop)⁻¹ : ZMod M)) * (x : ZMod M))) =
        kloostermanSum M ((j : ZMod M) * (↑(ZMod.unitOfCoprime f₁ hf_cop)⁻¹ : ZMod M)) ((f₁ : ZMod M) * N') := by
      unfold kloostermanSum; refine Finset.sum_congr rfl fun x _ => ?_
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
    rw [h1, kloostermanSum_mul_unit_right hf_cop]
    congr 1
    have hu : (f₁ : ZMod M) * (↑(ZMod.unitOfCoprime f₁ hf_cop)⁻¹ : ZMod M) = 1 := by
      change (ZMod.unitOfCoprime f₁ hf_cop : ZMod M) * (↑(ZMod.unitOfCoprime f₁ hf_cop)⁻¹ : ZMod M) = 1
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc (f₁ : ZMod M) * ((j : ZMod M) * (↑(ZMod.unitOfCoprime f₁ hf_cop)⁻¹ : ZMod M))
        = (j : ZMod M) * ((f₁ : ZMod M) * (↑(ZMod.unitOfCoprime f₁ hf_cop)⁻¹ : ZMod M)) := by ring
      _ = (j : ZMod M) := by rw [hu, mul_one]
  calc (∑ x : (ZMod M)ˣ, ZMod.stdAddChar ((f₁ : ZMod M) * N' * (↑x⁻¹ : ZMod M)) *
          (𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)) *
            crossCuspExp (((rx x * j : ℤ) : ℝ) / ((f₁ * M : ℕ) : ℝ))))
      = 𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)) *
          s1InvPhaseBfi f₁ M (j * (k₁ : ℤ)) *
          ∑ x : (ZMod M)ˣ, ZMod.stdAddChar ((f₁ : ZMod M) * N' * (↑x⁻¹ : ZMod M)) *
            ZMod.stdAddChar (((j : ZMod M) * (↑(ZMod.unitOfCoprime f₁ hf_cop)⁻¹ : ZMod M)) * (x : ZMod M)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by rw [hsplit_x x]; ring
    _ = _ := by rw [hkl_sum]

/-- Exact `k₁` cancellation in the Case 2B additive twist:
when `M = k₁ * s` and `f₁.Coprime (k₁ * s)`, `s1InvPhaseBfi f₁ (k₁ * s) (j * k₁) = s1InvPhaseBfi f₁ s j`! -/
theorem s1InvPhaseBfi_cancel_k1_twist {f₁ k₁ s : ℕ} (hf₁ : 1 ≤ f₁)
    (hcop : (k₁ * s).Coprime f₁) (j : ℤ) :
    s1InvPhaseBfi f₁ (k₁ * s) (j * (k₁ : ℤ)) = s1InvPhaseBfi f₁ s j := by
  have : NeZero f₁ := ⟨by omega⟩
  have hcop_k : k₁.Coprime f₁ := (Nat.coprime_mul_iff_left.mp hcop).1
  have hcop_s : s.Coprime f₁ := (Nat.coprime_mul_iff_left.mp hcop).2
  rw [s1InvPhaseBfi_eq_of_coprime _ hcop, s1InvPhaseBfi_eq_of_coprime _ hcop_s]
  congr 1
  have hu : ZMod.unitOfCoprime (k₁ * s) hcop = ZMod.unitOfCoprime k₁ hcop_k * ZMod.unitOfCoprime s hcop_s := by
    ext; simp [ZMod.coe_unitOfCoprime]
  rw [hu, mul_inv_rev, Units.val_mul]
  have hk_inv : (k₁ : ZMod f₁) * (↑(ZMod.unitOfCoprime k₁ hcop_k)⁻¹ : ZMod f₁) = 1 := by
    change (ZMod.unitOfCoprime k₁ hcop_k : ZMod f₁) * (↑(ZMod.unitOfCoprime k₁ hcop_k)⁻¹ : ZMod f₁) = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  push_cast
  calc (j : ZMod f₁) * (k₁ : ZMod f₁) * ((↑(ZMod.unitOfCoprime s hcop_s)⁻¹ : ZMod f₁) * (↑(ZMod.unitOfCoprime k₁ hcop_k)⁻¹ : ZMod f₁))
      = (j : ZMod f₁) * (↑(ZMod.unitOfCoprime s hcop_s)⁻¹ : ZMod f₁) * ((k₁ : ZMod f₁) * (↑(ZMod.unitOfCoprime k₁ hcop_k)⁻¹ : ZMod f₁)) := by ring
    _ = (j : ZMod f₁) * (↑(ZMod.unitOfCoprime s hcop_s)⁻¹ : ZMod f₁) := by rw [hk_inv, mul_one]

/-- Rapid-decay tail truncation bound for `s1_shifted_b_poisson_kloosterman` (`|j| > J_max`). -/
theorem s1_shifted_b_poisson_tail_bound {K₀ f₁ M J_max N_dec : ℕ} [NeZero M]
    (hK₀ : 1 ≤ K₀) (hf₁ : 1 ≤ f₁) (hM : 1 ≤ M) (hJ : 1 ≤ J_max) (hN : 2 ≤ N_dec)
    (k₁ : ℕ) (N' : ZMod M) :
    ∃ C_tr : ℝ, 0 < C_tr ∧
      ‖(∑' j : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)) *
          s1InvPhaseBfi f₁ M (j * (k₁ : ℤ)) * kloostermanSum M (j : ZMod M) N') -
        (∑ j ∈ Finset.Icc (-(J_max : ℤ)) (J_max : ℤ),
          𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)) *
          s1InvPhaseBfi f₁ M (j * (k₁ : ℤ)) * kloostermanSum M (j : ZMod M) N')‖ ≤
      C_tr * (M : ℝ) * (((K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)) * (J_max : ℝ))⁻¹ ^ (N_dec - 1) *
        (((f₁ * M : ℕ) : ℝ) / (K₀ : ℝ)) := by
  obtain ⟨C_tr, hCtr_pos, hTrunc⟩ := fourier_tsum_trunc_bound dispPhiS hN
  refine ⟨C_tr, hCtr_pos, ?_⟩
  have hα : (0 : ℝ) < (K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ) := by positivity
  have hcoef (j : ℤ) : ‖s1InvPhaseBfi f₁ M (j * (k₁ : ℤ)) * kloostermanSum M (j : ZMod M) N'‖ ≤ (M : ℝ) := by
    rw [norm_mul]
    have hkl : ‖kloostermanSum M (j : ZMod M) N'‖ ≤ (M : ℝ) := by
      unfold kloostermanSum
      refine (norm_sum_le _ _).trans ?_
      calc (∑ x : (ZMod M)ˣ, ‖ZMod.stdAddChar ((j : ZMod M) * (x : ZMod M) + N' * (↑x⁻¹ : ZMod M))‖)
          ≤ ∑ _x : (ZMod M)ˣ, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
            have hz : ((j : ZMod M) * (x : ZMod M) + N' * (↑x⁻¹ : ZMod M)) =
                ((((j : ZMod M) * (x : ZMod M) + N' * (↑x⁻¹ : ZMod M)).val : ℤ) : ZMod M) := by simp
            rw [hz, stdAddChar_intCast_eq_e M _, crossCuspExp_norm]
        _ = (Fintype.card (ZMod M)ˣ : ℝ) := by simp
        _ ≤ (M : ℝ) := by
            rw [ZMod.card_units_eq_totient]; exact_mod_cast Nat.totient_le M
    exact (mul_le_mul (norm_s1InvPhaseBfi_le_one _ _ _) hkl (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have htr := hTrunc (B_c := (M : ℝ)) (H := J_max) hα (Nat.cast_nonneg M) hJ
    (fun j => s1InvPhaseBfi f₁ M (j * (k₁ : ℤ)) * kloostermanSum M (j : ZMod M) N') hcoef
  convert htr using 2
  · congr 1 <;> [refine tsum_congr fun j => ?_; refine Finset.sum_congr rfl fun j _ => ?_] <;>
      · rw [mul_assoc, mul_div_assoc]
  · rw [one_div, inv_div]

/-! ### 3. Ramanujan zero-mode bound & divisor-gcd harmonic sum -/

/-- Exact Möbius coprimality detector: `if a.Coprime b then 1 else 0 = ∑ d ∈ a.divisors, if d ∣ b then μ d else 0`. -/
theorem moebius_coprime_indicator {a b : ℕ} (ha : 1 ≤ a) :
    (if a.Coprime b then (1 : ℂ) else 0) =
      ∑ d ∈ a.divisors, if d ∣ b then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0 := by
  have hg_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hfilt : a.divisors.filter (fun d => d ∣ b) = (Nat.gcd a b).divisors := by
    ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hda, _⟩, hdb⟩; exact ⟨⟨hda, hdb⟩, hg_pos.ne'⟩
    · rintro ⟨⟨hda, hdb⟩, _⟩; exact ⟨⟨hda, by omega⟩, hdb⟩
  rw [← Finset.sum_filter, hfilt]
  have hmob : (∑ d ∈ (Nat.gcd a b).divisors, (ArithmeticFunction.moebius d : ℤ)) =
      if Nat.gcd a b = 1 then 1 else 0 := by
    have h1 := @ArithmeticFunction.coe_mul_zeta_apply ℤ _ ArithmeticFunction.moebius (Nat.gcd a b)
    rw [ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply] at h1
    exact h1.symm
  have hcast : (∑ d ∈ (Nat.gcd a b).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ)) =
      ((∑ d ∈ (Nat.gcd a b).divisors, (ArithmeticFunction.moebius d : ℤ) : ℤ) : ℂ) := by push_cast; rfl
  rw [hcast, hmob]
  by_cases hcop : a.Coprime b
  · rw [ite_eq_left hcop, ite_eq_left (Nat.coprime_iff_gcd_eq_one.mp hcop), Int.cast_one]
  · rw [ite_eq_right hcop, ite_eq_right (fun h => hcop (Nat.coprime_iff_gcd_eq_one.mpr h)), Int.cast_zero]

/-- Ramanujan sum (`j = 0` Kloosterman sum) bound:
`‖kloostermanSum M 0 ((N : ZMod M) * u⁻¹)‖ ≤ (Nat.gcd M N.natAbs : ℝ) * (M.divisors.card : ℝ)`! -/
theorem norm_kloostermanSum_zero_le {M : ℕ} [NeZero M] (hM : 1 ≤ M) (N : ℤ) (u : (ZMod M)ˣ) :
    ‖kloostermanSum M 0 ((N : ZMod M) * (↑u⁻¹ : ZMod M))‖ ≤
      (Nat.gcd M N.natAbs : ℝ) * (M.divisors.card : ℝ) := by
  have hrew : kloostermanSum M 0 ((N : ZMod M) * (↑u⁻¹ : ZMod M)) =
      ∑ x : ZMod M, (if x.val.Coprime M then (1 : ℂ) else 0) * ZMod.stdAddChar ((N : ZMod M) * x) := by
    unfold kloostermanSum
    have hbij : (∑ x : (ZMod M)ˣ, ZMod.stdAddChar (0 * (x : ZMod M) + (N : ZMod M) * (↑u⁻¹ : ZMod M) * (↑x⁻¹ : ZMod M))) =
        ∑ y : (ZMod M)ˣ, ZMod.stdAddChar ((N : ZMod M) * (y : ZMod M)) := by
      refine Finset.sum_bij (fun x _ => u⁻¹ * x⁻¹) (fun _ _ => Finset.mem_univ _)
        (fun x₁ _ x₂ _ h => inv_injective (mul_left_cancel h))
        (fun y _ => ⟨(u * y)⁻¹, Finset.mem_univ _, by simp⟩) (fun x _ => ?_)
      simp only [zero_mul, zero_add, Units.val_mul, mul_assoc]
    rw [hbij]
    symm
    have hite : (∑ x : ZMod M, (if x.val.Coprime M then (1 : ℂ) else 0) * ZMod.stdAddChar ((N : ZMod M) * x)) =
        ∑ x : ZMod M, if x.val.Coprime M then ZMod.stdAddChar ((N : ZMod M) * x) else 0 :=
      Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    rw [hite, ← Finset.sum_filter]
    refine Finset.sum_bij (fun x hx => ZMod.unitOfCoprime x.val (Finset.mem_filter.mp hx).2)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 : (x₁.val : ZMod M) = (x₂.val : ZMod M) := by
        have := congrArg (fun u : (ZMod M)ˣ => (u : ZMod M)) heq
        simpa [ZMod.coe_unitOfCoprime] using this
      simpa [ZMod.natCast_zmod_val] using h1
    · intro y _
      have hyc : (y : ZMod M).val.Coprime M := by
        rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact y.isUnit
      refine ⟨(y : ZMod M), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyc⟩, ?_⟩
      ext; simp [ZMod.coe_unitOfCoprime]
    · intro x _
      congr 2; simp [ZMod.coe_unitOfCoprime]
  rw [hrew]
  -- Expand coprimality via `moebius_coprime_indicator` (`M ≥ 1`)!
  have hexp : (∑ x : ZMod M, (if x.val.Coprime M then (1 : ℂ) else 0) * ZMod.stdAddChar ((N : ZMod M) * x)) =
      ∑ d ∈ M.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ∑ x : ZMod M, if d ∣ x.val then ZMod.stdAddChar ((N : ZMod M) * x) else 0 := by
    have h1 : ∀ x : ZMod M, (if x.val.Coprime M then (1 : ℂ) else 0) * ZMod.stdAddChar ((N : ZMod M) * x) =
        ∑ d ∈ M.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
          if d ∣ x.val then ZMod.stdAddChar ((N : ZMod M) * x) else 0 := fun x => by
      have hswap : (if x.val.Coprime M then (1 : ℂ) else 0) = if M.Coprime x.val then (1 : ℂ) else 0 := by
        by_cases hc : x.val.Coprime M
        · rw [ite_eq_left hc, ite_eq_left hc.symm]
        · rw [ite_eq_right hc, ite_eq_right (fun h => hc h.symm)]
      rw [hswap, moebius_coprime_indicator hM, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm
  rw [hexp]
  refine (norm_sum_le _ _).trans ?_
  have hper_d (d : ℕ) (hd : d ∈ M.divisors) :
      ‖((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ∑ x : ZMod M, if d ∣ x.val then ZMod.stdAddChar ((N : ZMod M) * x) else 0‖ ≤
      (Nat.gcd M N.natAbs : ℝ) := by
    have hd_dvd : d ∣ M := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    set q : ℕ := M / d
    have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hM hd_dvd) hd_pos
    have hdq : d * q = M := Nat.mul_div_cancel' hd_dvd
    rw [norm_mul]
    have hmob1 : ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      have hle : |ArithmeticFunction.moebius d| ≤ 1 := by
        by_cases hs : Squarefree d
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hs]; simp
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp
      exact_mod_cast hle
    refine (mul_le_of_le_one_left (norm_nonneg _) hmob1).trans ?_
    -- Reindex `x : ZMod M` with `d ∣ x.val` by `t ∈ Finset.range q` (`x = ((d * t : ℕ) : ZMod M)`).
    have hreindex : (∑ x : ZMod M, if d ∣ x.val then ZMod.stdAddChar ((N : ZMod M) * x) else 0) =
        ∑ t ∈ Finset.range q, crossCuspExp (((N * (t : ℤ) : ℤ) : ℝ) / (q : ℝ)) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun x _ => x.val / d) ?_ ?_ ?_ ?_
      · intro x _
        refine Finset.mem_range.mpr (Nat.div_lt_of_lt_mul ?_)
        rw [hdq]; exact x.val_lt
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hx₁).2
        have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hx₂).2
        have hv : x₁.val = x₂.val := by rw [← h1, ← h2, heq]
        exact ZMod.val_injective M hv
      · intro t ht
        have hdt : d * t < M := by rw [← hdq]; exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp ht) hd_pos
        refine ⟨((d * t : ℕ) : ZMod M), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [ZMod.val_natCast_of_lt hdt]; exact dvd_mul_right d t
        · rw [ZMod.val_natCast_of_lt hdt, Nat.mul_div_cancel_left t hd_pos]
      · intro x hx
        have hx_eq : x = ((d * (x.val / d) : ℕ) : ZMod M) := by
          rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hx).2, ZMod.natCast_zmod_val]
        conv_lhs => rw [hx_eq]
        rw [show (N : ZMod M) * ((d * (x.val / d) : ℕ) : ZMod M) = (((N * ((d * (x.val / d) : ℕ) : ℤ) : ℤ)) : ZMod M) by simp only [Int.cast_mul, Int.cast_natCast],
          stdAddChar_intCast_eq_e M _]
        have hMdq : (M : ℝ) = (d : ℝ) * (q : ℝ) := by exact_mod_cast hdq.symm
        congr 1; rw [hMdq]; push_cast
        field_simp [show (d : ℝ) ≠ 0 by positivity, show (q : ℝ) ≠ 0 by positivity]
    rw [hreindex]
    by_cases hqN : (q : ℤ) ∣ N
    · have hqd : q ∣ Nat.gcd M N.natAbs := Nat.dvd_gcd ⟨d, by rw [mul_comm, hdq]⟩ (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hqN))
      have hq_le : (q : ℝ) ≤ (Nat.gcd M N.natAbs : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hM) hqd
      refine (norm_sum_le _ _).trans ?_
      calc (∑ t ∈ Finset.range q, ‖crossCuspExp (((N * (t : ℤ) : ℤ) : ℝ) / (q : ℝ))‖)
          = (q : ℝ) := by simp [crossCuspExp_norm]
        _ ≤ (Nat.gcd M N.natAbs : ℝ) := hq_le
    · -- Geometric series with `ζ = crossCuspExp (N / q) ≠ 1` and `ζ ^ q = 1` vanishes identically!
      set ζ : ℂ := crossCuspExp ((N : ℝ) / (q : ℝ))
      have hgeom : (∑ t ∈ Finset.range q, crossCuspExp (((N * (t : ℤ) : ℤ) : ℝ) / (q : ℝ))) =
          ∑ t ∈ Finset.range q, ζ ^ t := by
        refine Finset.sum_congr rfl fun t _ => ?_
        unfold ζ crossCuspExp; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have hζq : ζ ^ q = 1 := by
        unfold ζ crossCuspExp; rw [← Complex.exp_nat_mul]
        have harg : (q : ℂ) * (2 * ↑Real.pi * Complex.I * (((N : ℝ) / (q : ℝ) : ℝ) : ℂ)) =
            (N : ℂ) * (2 * ↑Real.pi * Complex.I) := by
          push_cast; field_simp [show (q : ℂ) ≠ 0 by exact_mod_cast hq_pos.ne']
        rw [harg]; exact Complex.exp_int_mul_two_pi_mul_I N
      have hζ_ne1 : ζ ≠ 1 := by
        intro h1; apply hqN
        unfold ζ crossCuspExp at h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨k, hk⟩ := h1
        have hpiI : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
          exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
        have hrat : (((N : ℝ) / (q : ℝ) : ℝ) : ℂ) = (k : ℂ) := by
          apply mul_left_cancel₀ hpiI; rw [hk]; ring
        have hratR : (N : ℝ) / (q : ℝ) = (k : ℝ) := by exact_mod_cast hrat
        have hZ : (N : ℝ) = ((q : ℤ) * k : ℤ) := by
          push_cast; exact (div_eq_iff (show (q : ℝ) ≠ 0 by positivity)).mp hratR |>.trans (mul_comm _ _)
        exact ⟨k, by exact_mod_cast hZ⟩
      have hsum0 : (∑ t ∈ Finset.range q, ζ ^ t) = 0 := by
        have hmul := geom_sum_mul ζ q
        rw [hζq, sub_self] at hmul
        exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hζ_ne1)
      rw [hgeom, hsum0, norm_zero]; positivity
  calc (∑ d ∈ M.divisors, ‖((ArithmeticFunction.moebius d : ℤ) : ℂ) *
          ∑ x : ZMod M, if d ∣ x.val then ZMod.stdAddChar ((N : ZMod M) * x) else 0‖)
      ≤ ∑ _d ∈ M.divisors, (Nat.gcd M N.natAbs : ℝ) := Finset.sum_le_sum hper_d
    _ = (Nat.gcd M N.natAbs : ℝ) * (M.divisors.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Divisor-gcd harmonic sum bound:
`∑ c ∈ Icc 1 C, (Nat.gcd c N : ℝ) / (c : ℝ) ≤ (N.divisors.card : ℝ) * (1 + Real.log (C : ℝ))` for `1 ≤ C, 1 ≤ N`. -/
theorem sum_gcd_div_le {C N : ℕ} (hC : 1 ≤ C) (hN : 1 ≤ N) :
    (∑ c ∈ Finset.Icc 1 C, (Nat.gcd c N : ℝ) / (c : ℝ)) ≤
      (N.divisors.card : ℝ) * (1 + Real.log (C : ℝ)) := by
  have hpt (c : ℕ) (hc : c ∈ Finset.Icc 1 C) :
      (Nat.gcd c N : ℝ) / (c : ℝ) ≤ ∑ d ∈ N.divisors, if d ∣ c then (d : ℝ) / (c : ℝ) else 0 := by
    have hd_mem : Nat.gcd c N ∈ N.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right c N, by omega⟩
    have h1 := Finset.single_le_sum (f := fun d : ℕ => if d ∣ c then (d : ℝ) / (c : ℝ) else 0)
      (fun _ _ => by split_ifs <;> positivity) hd_mem
    rwa [ite_eq_left (Nat.gcd_dvd_left c N)] at h1
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_comm]
  have hper_d (d : ℕ) (hd : d ∈ N.divisors) :
      (∑ c ∈ Finset.Icc 1 C, if d ∣ c then (d : ℝ) / (c : ℝ) else 0) ≤ 1 + Real.log (C : ℝ) := by
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    rw [← Finset.sum_filter]
    have hrew : (∑ c ∈ (Finset.Icc 1 C).filter (fun c => d ∣ c), (d : ℝ) / (c : ℝ)) =
        ∑ m ∈ Finset.Icc 1 (C / d), (1 : ℝ) / (m : ℝ) := by
      refine Finset.sum_bij (fun c _ => c / d) ?_ ?_ ?_ ?_
      · intro c hc
        have hcI := Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hcI.1 (Finset.mem_filter.mp hc).2) hd_pos,
          Nat.div_le_div_right hcI.2⟩
      · intro c₁ hc₁ c₂ hc₂ heq
        rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hc₁).2, ← Nat.mul_div_cancel' (Finset.mem_filter.mp hc₂).2, heq]
      · intro m hm
        have hmI := Finset.mem_Icc.mp hm
        refine ⟨d * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd_pos hmI.1,
          (Nat.mul_le_mul_left d hmI.2).trans (Nat.mul_div_le C d)⟩, dvd_mul_right d m⟩,
          Nat.mul_div_cancel_left m hd_pos⟩
      · intro c hc
        have hcm : (c : ℝ) = (d : ℝ) * ((c / d : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' (Finset.mem_filter.mp hc).2).symm
        rw [hcm]; field_simp [show (d : ℝ) ≠ 0 by positivity]
    rw [hrew]
    by_cases hCd : C / d = 0
    · rw [hCd, show Finset.Icc 1 0 = ∅ by decide, Finset.sum_empty]
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ (C : ℝ) by exact_mod_cast hC)]
    · have hCd_pos : 0 < C / d := Nat.pos_of_ne_zero hCd
      have h1 := harmonic_sum_le_one_add_log hCd_pos
      have hlog : Real.log ((C / d : ℕ) : ℝ) ≤ Real.log (C : ℝ) :=
        Real.log_le_log (by exact_mod_cast hCd_pos) (by exact_mod_cast Nat.div_le_self C d)
      linarith only [h1, hlog]
  calc (∑ d ∈ N.divisors, ∑ c ∈ Finset.Icc 1 C, if d ∣ c then (d : ℝ) / (c : ℝ) else 0)
      ≤ ∑ _d ∈ N.divisors, (1 + Real.log (C : ℝ)) := Finset.sum_le_sum hper_d
    _ = (N.divisors.card : ℝ) * (1 + Real.log (C : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]

/-! ### 4. Injective fiber bucketing & 2-adic factorization -/

/-- Partition any finite set `T` into `K` buckets `F : Fin K → Finset α` on each of which `π : α → β`
is injective, provided every fiber `T.filter (π · = b)` has cardinality `≤ K`! -/
theorem finset_fiber_bucket {α β : Type*} [DecidableEq α] [DecidableEq β]
    (T : Finset α) (π : α → β) (K : ℕ)
    (hfib : ∀ b : β, (T.filter (fun x => π x = b)).card ≤ K) :
    ∃ F : Fin K → Finset α,
      (∀ i, F i ⊆ T) ∧
      (∀ i, Set.InjOn π (F i : Set α)) ∧
      (∀ (f : α → ℂ), ∑ x ∈ T, f x = ∑ i : Fin K, ∑ x ∈ F i, f x) := by
  let idx (x : α) : ℕ :=
    if hx : x ∈ T then
      ((Finset.equivFin (T.filter (fun y => π y = π x))) ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩).val
    else K
  let F (i : Fin K) : Finset α := T.filter (fun x => idx x = i.val)
  refine ⟨F, fun i => Finset.filter_subset _ _, ?_, ?_⟩
  · intro i x hx y hy hπ
    have hxT := (Finset.mem_filter.mp hx).1
    have hyT := (Finset.mem_filter.mp hy).1
    have hix := (Finset.mem_filter.mp hx).2
    have hiy := (Finset.mem_filter.mp hy).2
    dsimp only [idx] at hix hiy
    rw [dite_eq_left hxT] at hix; rw [dite_eq_left hyT] at hiy
    have hval : ((Finset.equivFin (T.filter (fun z => π z = π x))) ⟨x, Finset.mem_filter.mpr ⟨hxT, rfl⟩⟩).val =
        ((Finset.equivFin (T.filter (fun z => π z = π x))) ⟨y, Finset.mem_filter.mpr ⟨hyT, hπ.symm⟩⟩).val := by
      have hy_cast : ∀ (b : β) (hb : π y = b),
          ((Finset.equivFin (T.filter (fun z => π z = b))) ⟨y, Finset.mem_filter.mpr ⟨hyT, hb⟩⟩).val =
          ((Finset.equivFin (T.filter (fun z => π z = π y))) ⟨y, Finset.mem_filter.mpr ⟨hyT, rfl⟩⟩).val := by
        intro b hb; subst hb; rfl
      rw [hy_cast (π x) hπ.symm, hix, hiy]
    have heq := (Finset.equivFin (T.filter (fun z => π z = π x))).injective (Fin.ext hval)
    exact congrArg Subtype.val heq
  · intro f
    by_cases hK : K = 0
    · subst hK
      have hT : T = ∅ := by
        by_contra hne
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hpos : 0 < (T.filter (fun y => π y = π x)).card :=
          Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
        have := hfib (π x); omega
      simp [hT]
    have hKpos : 0 < K := Nat.pos_of_ne_zero hK
    rw [← Finset.sum_fiberwise_of_maps_to (s := T) (t := (Finset.univ : Finset (Fin K)))
      (g := fun x => if hx : x ∈ T then ⟨idx x, by dsimp only [idx]; rw [dite_eq_left hx]; exact lt_of_lt_of_le (Fin.isLt _) (hfib (π x))⟩ else ⟨0, hKpos⟩)]
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x; simp only [F, Finset.mem_filter]
      constructor
      · rintro ⟨hxT, hgx⟩
        rw [dite_eq_left hxT] at hgx; exact ⟨hxT, congrArg Fin.val hgx⟩
      · rintro ⟨hxT, hix⟩
        refine ⟨hxT, ?_⟩; rw [dite_eq_left hxT]; exact Fin.ext hix
    · intro x _; exact Finset.mem_univ _

/-- Exact 2-adic factorization: every `n ≥ 1` factors uniquely as `n = 2^v * m` with `Odd m` and `1 ≤ m`. -/
theorem nat_factor_two_part {n : ℕ} (hn : 1 ≤ n) :
    ∃ v m : ℕ, n = 2 ^ v * m ∧ Odd m ∧ 1 ≤ m := by
  refine ⟨n.factorization 2, ordCompl[2] n, (Nat.ordProj_mul_ordCompl_eq_self n 2).symm, ?_, ?_⟩
  · rw [Nat.odd_iff]
    have hnd : ¬ (2 ∣ ordCompl[2] n) := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
    omega
  · exact Nat.pos_of_ne_zero (Nat.ordCompl_pos 2 (by omega)).ne'

/-! ### 5. Exact dyadic `bilDiffCoeff` grouping of `(h₁, h₂)` sums with `scale * p.1 * h₁ > scale * p.2 * h₂` -/

/-- Complexified smooth dyadic bump `u ↦ (dyadBump u : ℂ)` supported on `[1/2, 2]`,
forming a uniform single-template partition of unity `∑_{k=0}^L dyadBumpC (x / 2^k) = 1` on `[1, 2^L]`! -/
def dyadBumpC (u : ℝ) : ℂ := (dyadBump u : ℂ)

theorem dyadBumpC_eq_zero_of_not_mem {t : ℝ} (ht : t ∉ Set.Icc (1 / 2 : ℝ) 2) :
    dyadBumpC t = 0 := by
  unfold dyadBumpC; rw [dyadBump_eq_zero_of_not_mem ht, Complex.ofReal_zero]

theorem dyadBumpC_contDiff : ContDiff ℝ (⊤ : ℕ∞) dyadBumpC :=
  Complex.ofRealCLM.contDiff.comp dyadBump_contDiff

theorem dyadBumpC_sum_eq_one {L : ℕ} {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ (2 : ℝ) ^ L) :
    (∑ k ∈ Finset.range (L + 1), dyadBumpC (x / (2 : ℝ) ^ k)) = 1 := by
  have hsumR : ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), dyadBump (x / (2 : ℝ) ^ k)) =
      dyadCum (x / (2 : ℝ) ^ n) := by
    intro n
    induction n with
    | zero =>
      rw [Finset.sum_range_one]
      simp only [pow_zero, div_one, dyadBump]
      have h0 : dyadCum (2 * x) = 0 := by
        unfold dyadCum; exact Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [h0, sub_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, dyadBump]
      have hdiv : 2 * (x / (2 : ℝ) ^ (n + 1)) = x / (2 : ℝ) ^ n := by
        rw [pow_succ]; field_simp
      rw [hdiv]; ring
  have hcast : (∑ k ∈ Finset.range (L + 1), dyadBumpC (x / (2 : ℝ) ^ k)) =
      ((∑ k ∈ Finset.range (L + 1), dyadBump (x / (2 : ℝ) ^ k) : ℝ) : ℂ) := by
    unfold dyadBumpC; push_cast; rfl
  rw [hcast, hsumR L]
  have hcum1 : dyadCum (x / (2 : ℝ) ^ L) = 1 := by
    unfold dyadCum
    exact Real.smoothTransition.one_of_one_le (by
      have hle : x / (2 : ℝ) ^ L ≤ 1 := (div_le_one (by positivity)).mpr hx2
      linarith)
  rw [hcum1, Complex.ofReal_one]

/-- Exact dyadic partition of a positive-difference `(h₁, h₂)` sum into `bilDiffCoeff dyadBumpC W₁ W₂ B (2^k_n) 0 0 scale p.1 p.2 n`
over ONLY those `k_n` satisfying `(2 : ℝ) ^ k_n ≤ 16 * scale * B * U₀`! -/
theorem sum_h1_h2_eq_sum_dyad_bilDiffCoeff {U₀ scale : ℕ} {B : ℝ} {W₁ W₂ : ℝ → ℂ} {p : ℕ × ℕ}
    (hU₀ : 1 ≤ U₀) (hscale : 1 ≤ scale) (hB1 : 1 ≤ B)
    (hp1 : p.1 ≤ 4 * U₀) (_hp2 : p.2 ≤ 4 * U₀)
    (_hW₁_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), W₁ x = 0)
    (_hW₂_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), W₂ x = 0)
    (F : ℕ → ℂ) :
    let K_n := (Finset.range (Nat.log 2 (16 * scale * ⌊2 * B⌋₊ * U₀ + 1) + 2)).filter
      (fun k : ℕ => (2 : ℝ) ^ k ≤ 16 * (scale : ℝ) * B * (U₀ : ℝ))
    (∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
        if scale * p.2 * h₂ < scale * p.1 * h₁ then
          W₁ (h₁ : ℝ) * W₂ (h₂ : ℝ) * F (scale * p.1 * h₁ - scale * p.2 * h₂)
        else 0) =
      ∑ k_n ∈ K_n, ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊,
        bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 scale p.1 p.2 n * F n := by
  intro K_n
  set L_N : ℕ := Nat.log 2 (16 * scale * ⌊2 * B⌋₊ * U₀ + 1) + 1
  have hpow_ge : (16 * scale * ⌊2 * B⌋₊ * U₀ + 1 : ℝ) ≤ (2 : ℝ) ^ L_N := by
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (16 * scale * ⌊2 * B⌋₊ * U₀ + 1)
    exact_mod_cast hlt.le
  symm
  have hstep1 :
      (∑ k_n ∈ K_n, ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊,
        bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 scale p.1 p.2 n * F n) =
      ∑ k_n ∈ K_n, ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
        W₁ (h₁ : ℝ) * W₂ (h₂ : ℝ) *
          ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊,
            if scale * p.1 * h₁ = n + scale * p.2 * h₂ then dyadBumpC ((n : ℝ) / (2 : ℝ) ^ k_n) * F n else 0 := by
    refine Finset.sum_congr rfl fun k_n _ => ?_
    have hterm (n : ℕ) :
        bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 scale p.1 p.2 n * F n =
        ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
          W₁ (h₁ : ℝ) * W₂ (h₂ : ℝ) *
            if scale * p.1 * h₁ = n + scale * p.2 * h₂ then dyadBumpC ((n : ℝ) / (2 : ℝ) ^ k_n) * F n else 0 := by
      unfold bilDiffCoeff
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun h₂ _ => ?_
      split_ifs
      · simp only [zero_mul, sub_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]; ring
      · simp
    simp_rw [hterm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₂ _ => (Finset.mul_sum _ _ _).symm
  rw [hstep1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun h₁ hh₁ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h₂ hh₂ => ?_
  rw [← Finset.mul_sum]
  by_cases hW0 : W₁ (h₁ : ℝ) * W₂ (h₂ : ℝ) = 0
  · split_ifs <;> simp [hW0]
  have hh₁_le : h₁ ≤ ⌊2 * B⌋₊ := (Finset.mem_Icc.mp hh₁).2
  have hh₁_R : (h₁ : ℝ) ≤ 2 * B := (Nat.cast_le.mpr hh₁_le).trans (Nat.floor_le (by linarith only [hB1]))
  by_cases hlt : scale * p.2 * h₂ < scale * p.1 * h₁
  · rw [ite_eq_left hlt]; congr 1
    set n₀ : ℕ := scale * p.1 * h₁ - scale * p.2 * h₂
    have hn₀_pos : 1 ≤ n₀ := by omega
    have hn₀_leR : (n₀ : ℝ) ≤ 8 * (scale : ℝ) * B * (U₀ : ℝ) := by
      have h1 : n₀ ≤ scale * (4 * U₀) * h₁ := by
        have := Nat.mul_le_mul_right h₁ (Nat.mul_le_mul_left scale hp1); omega
      calc (n₀ : ℝ) ≤ ((scale * (4 * U₀) * h₁ : ℕ) : ℝ) := by exact_mod_cast h1
        _ = 4 * (scale : ℝ) * (U₀ : ℝ) * (h₁ : ℝ) := by push_cast; ring
        _ ≤ 4 * (scale : ℝ) * (U₀ : ℝ) * (2 * B) := by gcongr
        _ = 8 * (scale : ℝ) * B * (U₀ : ℝ) := by ring
    have hn₀_le_2L : (n₀ : ℝ) ≤ (2 : ℝ) ^ L_N := by
      have h1 : n₀ ≤ 16 * scale * ⌊2 * B⌋₊ * U₀ + 1 := by
        have := Nat.mul_le_mul (Nat.mul_le_mul_left scale hp1) hh₁_le
        calc n₀ ≤ scale * p.1 * h₁ := Nat.sub_le _ _
          _ ≤ scale * (4 * U₀) * ⌊2 * B⌋₊ := this
          _ = 4 * (scale * ⌊2 * B⌋₊ * U₀) := by ring
          _ ≤ 16 * (scale * ⌊2 * B⌋₊ * U₀) + 1 := by omega
          _ = 16 * scale * ⌊2 * B⌋₊ * U₀ + 1 := by ring
      exact (by exact_mod_cast h1 : (n₀ : ℝ) ≤ _).trans hpow_ge
    have hinner (k_n : ℕ) :
        (∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊,
          if scale * p.1 * h₁ = n + scale * p.2 * h₂ then dyadBumpC ((n : ℝ) / (2 : ℝ) ^ k_n) * F n else 0) =
        dyadBumpC ((n₀ : ℝ) / (2 : ℝ) ^ k_n) * F n₀ := by
      by_cases hn_mem : n₀ ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊
      · rw [Finset.sum_eq_single n₀]
        · rw [ite_eq_left (by omega)]
        · intro n _ hne; rw [ite_eq_right (by omega)]
        · intro hnot; exact absurd hn_mem hnot
      · have hgt : 2 * (2 : ℝ) ^ k_n < (n₀ : ℝ) := by
          have hltN : ⌊2 * (2 : ℝ) ^ k_n⌋₊ < n₀ := by
            by_contra hge; exact hn_mem (Finset.mem_Icc.mpr ⟨hn₀_pos, by omega⟩)
          exact (Nat.lt_floor_add_one (2 * (2 : ℝ) ^ k_n)).trans_le (by exact_mod_cast (by omega : ⌊2 * (2 : ℝ) ^ k_n⌋₊ + 1 ≤ n₀))
        have hdp0 : dyadBumpC ((n₀ : ℝ) / (2 : ℝ) ^ k_n) = 0 :=
          dyadBumpC_eq_zero_of_not_mem fun hmem => by
            have h2k : (0 : ℝ) < (2 : ℝ) ^ k_n := by positivity
            have := (div_le_iff₀ h2k).mp hmem.2
            linarith only [this, hgt]
        rw [hdp0, zero_mul]
        exact Finset.sum_eq_zero fun n _ => ite_eq_right (by intro heq; exact hn_mem (by
          have : n = n₀ := by omega
          subst this; assumption))
    rw [Finset.sum_congr rfl fun k_n _ => hinner k_n, ← Finset.sum_mul]
    have hsum_dp : (∑ k_n ∈ K_n, dyadBumpC ((n₀ : ℝ) / (2 : ℝ) ^ k_n)) = 1 := by
      rw [← dyadBumpC_sum_eq_one (L := L_N) (x := (n₀ : ℝ)) (by exact_mod_cast hn₀_pos) hn₀_le_2L]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k_n _ hnot => ?_
      have hgt : 16 * (scale : ℝ) * B * (U₀ : ℝ) < (2 : ℝ) ^ k_n := by
        by_contra hle; push Not at hle; exact hnot (Finset.mem_filter.mpr ⟨‹_›, hle⟩)
      exact dyadBumpC_eq_zero_of_not_mem fun hmem => by
        have h2k : (0 : ℝ) < (2 : ℝ) ^ k_n := by positivity
        have := (le_div_iff₀ h2k).mp hmem.1
        linarith only [this, hn₀_leR, hgt]
    rw [hsum_dp, one_mul]
  · rw [ite_eq_right hlt]
    have hz : (∑ k_n ∈ K_n, ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊,
        if scale * p.1 * h₁ = n + scale * p.2 * h₂ then dyadBumpC ((n : ℝ) / (2 : ℝ) ^ k_n) * F n else 0) = 0 :=
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun n hn =>
        ite_eq_right (by have := (Finset.mem_Icc.mp hn).1; omega)
    rw [hz, mul_zero]

end
end Bfi47
