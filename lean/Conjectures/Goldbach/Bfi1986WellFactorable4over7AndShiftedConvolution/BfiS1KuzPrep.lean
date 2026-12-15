import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.WattSmoothSieve
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.WattProdSieve
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.SparseBilinearGen
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiDispSmooth

/-!
Layer 2D Part 1 (`BfiS1KuzPrep`):
Analytic, spectral, and Hecke-telescoping primitives for the BFI `4/7 - ε` Kuznetsov engines:
1. `bump8`, `phiTest`, `dispLogS` (arbitrary-order Fourier decay), `smooth_mul_logExp_deriv_bound_C4` / `_C2`,
   smooth telescoping dyadic partition `dyadPart`, and `unitBump1`,
2. `weighted_resolution_bfi` (adds `∀ j, ∀ᵐ i ∂P.μc j, P.a i = 0` and `∀ j ≠ 0, ∀ᵐ i ∂P.μd j, P.a i = 0`),
   and universal single-level `L²` packet sieve `r7_band_packet_sieve` for arbitrary `S ⊆ Icc 1 N_max`,
3. Exact 3-term Hecke telescoping `hecke_odd_prod_eq` (for `Odd f` on the Left),
   `hecke_right_shift_bound` (via `R15Spec.whole_right` + `of_real_eigenvalue` for `2^v` on the Right),
   and `bilDiffCoeff_scale_two_eq` (identifying `packet ... 1` with `scale = 2`),
4. `geomDisp` and exact Fourier log-phase separation `bfi_kuz_geom_eq_integral`.
-/

namespace Bfi47

open Finset MeasureTheory Filter Set
open scoped FourierTransform SchwartzMap ContDiff ComplexConjugate Classical
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.R8Spectrum
open Goldbach.Dyadic2k.HighModulus.R9MS
open Bfi47Spec.Exc Bfi47Spec.Weighted Bfi47Spec.Watt Bfi47Spec.Sparse Bfi47Spec.Bilinear

noncomputable section

/-! ### 1. Smooth bumps `bump8`, `phiTest`, `dispLogS`, `dyadPart`, `unitBump1`, and log-phase `C^4` bounds -/

/-- Smooth bump `= 1` on `[-6, 6]`, supported on `[-7, 7] ⊆ [-8, 8]`. -/
def bump8 (v : ℝ) : ℝ :=
  Real.smoothTransition (v + 7) * Real.smoothTransition (7 - v)

theorem bump8_eq_one {v : ℝ} (hv : v ∈ Set.Icc (-6 : ℝ) 6) : bump8 v = 1 := by
  dsimp only [bump8]
  rw [Real.smoothTransition.one_of_one_le (by linarith [hv.1]),
      Real.smoothTransition.one_of_one_le (by linarith [hv.2]), one_mul]

theorem bump8_eq_zero_of_not_mem {v : ℝ} (hv : v ∉ Set.Icc (-7 : ℝ) 7) : bump8 v = 0 := by
  dsimp only [bump8]
  simp only [Set.mem_Icc, not_and_or, not_le] at hv
  rcases hv with hlt | hgt
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : v + 7 ≤ 0), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 7 - v ≤ 0), mul_zero]

theorem bump8_contDiff : ContDiff ℝ (⊤ : ℕ∞) bump8 :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem bump8_support : Function.support bump8 ⊆ Set.Icc (-8 : ℝ) 8 := by
  intro v hv
  have h7 : v ∈ Set.Icc (-7 : ℝ) 7 := by
    by_contra hnot; exact hv (bump8_eq_zero_of_not_mem hnot)
  exact ⟨by linarith [h7.1], by linarith [h7.2]⟩

/-- Smooth oscillatory test function `v ↦ bump8 v * exp (2π i om v)` supported in `[-8, 8]`. -/
def phiTest (om v : ℝ) : ℂ :=
  (bump8 v : ℂ) * crossCuspExp (om * v)

theorem phiTest_contDiff (om : ℝ) : ContDiff ℝ ∞ (phiTest om) := by
  unfold phiTest crossCuspExp
  refine (Complex.ofRealCLM.contDiff.comp bump8_contDiff).mul ?_
  exact Complex.contDiff_exp.comp
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)))

theorem phiTest_support (om : ℝ) : Function.support (phiTest om) ⊆ Set.Icc (-8 : ℝ) 8 := by
  intro v hv
  refine bump8_support fun h0 => hv ?_
  simp [phiTest, h0]

theorem exists_phiTest_C4_bound :
    ∃ C_phi : ℝ, 1 ≤ C_phi ∧ ∀ (om v : ℝ) (k : ℕ), k ≤ 4 →
      ‖iteratedDeriv k (phiTest om) v‖ ≤ C_phi * (1 + |om|) ^ 4 := by
  have hcomp : HasCompactSupport (fun v : ℝ => (bump8 v : ℂ)) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun v hv =>
      bump8_support fun h0 => hv (by simp [h0])
  let bS : 𝓢(ℝ, ℂ) := hcomp.toSchwartzMap (Complex.ofRealCLM.contDiff.comp bump8_contDiff)
  obtain ⟨B, hB_pos, hB⟩ := exists_schwartz_Ck_bound bS 4
  refine ⟨max 1 (B * 7 ^ 4), le_max_left _ _, fun om v k hk => ?_⟩
  have hsm := smooth_mul_exp_deriv_bound (W := fun x : ℝ => (bump8 x : ℂ)) (M := 1) (K := B) (γ := om) (n := 4)
    le_rfl hB_pos.le ((Complex.ofRealCLM.contDiff.comp bump8_contDiff).of_le (by simp))
    (fun j hj x => by
      have h0 : ‖iteratedDeriv j (fun y : ℝ => (bump8 y : ℂ)) x‖ ≤ B := hB j hj x
      simpa [one_zpow, mul_one] using h0)
  have hfun : phiTest om = fun x : ℝ => (bump8 x : ℂ) * Complex.exp (2 * ↑Real.pi * Complex.I * (om : ℂ) * (x : ℂ)) := by
    funext x; unfold phiTest crossCuspExp; congr 1; push_cast; ring
  rw [hfun]
  have hbd := hsm.2 k hk v
  simp only [one_zpow, mul_one] at hbd
  refine hbd.trans ?_
  have h7 : 1 + 7 * |om| ≤ 7 * (1 + |om|) := by linarith [abs_nonneg om]
  have hpow : (1 + 7 * |om|) ^ 4 ≤ 7 ^ 4 * (1 + |om|) ^ 4 := by
    calc (1 + 7 * |om|) ^ 4 ≤ (7 * (1 + |om|)) ^ 4 := pow_le_pow_left₀ (by positivity) h7 4
      _ = 7 ^ 4 * (1 + |om|) ^ 4 := by ring
  calc B * (1 + 7 * |om|) ^ 4 ≤ B * (7 ^ 4 * (1 + |om|) ^ 4) := mul_le_mul_of_nonneg_left hpow hB_pos.le
    _ = (B * 7 ^ 4) * (1 + |om|) ^ 4 := by ring
    _ ≤ max 1 (B * 7 ^ 4) * (1 + |om|) ^ 4 := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Schwartz log-profile `u ↦ dispPhiS (exp (-u))`, supported in `[-1, 1]`. -/
def dispLogS : 𝓢(ℝ, ℂ) :=
  have hcomp : HasCompactSupport (fun u : ℝ => dispPhiS (Real.exp (-u))) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun u hu => ?_
    by_contra hnot
    apply hu
    dsimp only
    rw [dispPhiS_apply]
    have hmem : Real.exp (-u) ∉ Set.Icc (1 / 2 : ℝ) (5 / 2) := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hnot ⊢
      rcases hnot with hlt | hgt
      · right
        have h1 : Real.exp (1 : ℝ) < Real.exp (-u) := Real.exp_lt_exp.mpr (by linarith)
        have he : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        linarith
      · left
        have h1 : Real.exp (-u) < Real.exp (-1 : ℝ) := Real.exp_lt_exp.mpr (by linarith)
        have he : Real.exp (-1 : ℝ) < 1 / 2 := by
          rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
          linarith [Real.exp_one_gt_d9]
        linarith
    rw [dispPhi_eq_zero_of_not_mem hmem, Complex.ofReal_zero]
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => dispPhiS (Real.exp (-u))) :=
    (dispPhiS.smooth (⊤ : ℕ∞)).comp (Real.contDiff_exp.comp contDiff_neg)
  hcomp.toSchwartzMap hsm

theorem dispLogS_apply (u : ℝ) : dispLogS u = dispPhiS (Real.exp (-u)) := rfl

theorem exists_dispLogS_fourier_decay (N : ℕ) :
    ∃ C_dl : ℝ, 0 < C_dl ∧ ∀ t : ℝ, ‖𝓕 (dispLogS : ℝ → ℂ) t‖ ≤ C_dl / (1 + |t|) ^ N :=
  schwartz_fourier_decay dispLogS N

private theorem iteratedDeriv_zero_fun_C (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun _ : ℝ => (0 : ℂ)) x = 0 := by
  induction k generalizing x with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ']; simp [ih]

private theorem iteratedDeriv_comp_const_mul_C {f : ℝ → ℂ} {n : ℕ} (hf : ContDiff ℝ n f) (a x : ℝ) :
    iteratedDeriv n (fun y => f (a * y)) x = (a : ℂ) ^ n * iteratedDeriv n f (a * x) := by
  induction n generalizing f x with
  | zero => simp
  | succ k ih =>
    have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
    have hfk : ContDiff ℝ k (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
    have hderiv_eq : deriv (fun y => f (a * y)) = fun y => (a : ℂ) * deriv f (a * y) := by
      funext y
      have hd1 : HasDerivAt f (deriv f (a * y)) (a * y) := (hf1.differentiable one_ne_zero (a * y)).hasDerivAt
      have hd2 : HasDerivAt (fun t : ℝ => a * t) a y := by simpa using (hasDerivAt_id y).const_mul a
      have hc := hd1.scomp y hd2
      simpa [Function.comp_def, Complex.real_smul] using hc.deriv
    rw [iteratedDeriv_succ', hderiv_eq, iteratedDeriv_const_mul_field, ih hfk x, iteratedDeriv_succ']
    ring

private theorem hasDerivAt_logExp_term {M om : ℝ} (hMpos : 0 < M) (p : ℂ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    let c : ℂ := 2 * ↑Real.pi * Complex.I * (om : ℂ)
    let E : ℝ → ℂ := fun y => crossCuspExp (om * Real.log (y / M))
    HasDerivAt (fun y : ℝ => p * ((y : ℂ)⁻¹) ^ k * E y)
      ((p * (c - (k : ℂ))) * ((x : ℂ)⁻¹) ^ (k + 1) * E x) x := by
  intro c E
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hE_eq : ∀ y ∈ Set.Ioi (0 : ℝ), E y = Complex.exp (c * ((Real.log (y / M) : ℝ) : ℂ)) := by
    intro y _; unfold E crossCuspExp; congr 1; dsimp only [c]; push_cast; ring
  have hofReal : ∀ z : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) z := fun z =>
    Complex.ofRealCLM.hasDerivAt
  have hE_d1 : HasDerivAt E (c * ((x : ℂ)⁻¹) * E x) x := by
    have hlog : HasDerivAt (fun t : ℝ => Real.log (t / M)) (x⁻¹) x := by
      have h1 := ((hasDerivAt_id x).div_const M).log (div_pos hx hMpos).ne'
      have h2 : 1 / M / (id x / M) = x⁻¹ := by simp only [id]; field_simp [hx.ne', hMpos.ne']
      rw [h2] at h1
      exact h1
    have harg : HasDerivAt (fun t : ℝ => c * ((Real.log (t / M) : ℝ) : ℂ)) (c * ((x : ℂ)⁻¹)) x := by
      have hcomp := (hofReal (Real.log (x / M))).scomp x hlog
      change HasDerivAt (fun t : ℝ => (Real.log (t / M) : ℂ)) (x⁻¹ • (1 : ℂ)) x at hcomp
      rw [Complex.real_smul, mul_one, Complex.ofReal_inv] at hcomp
      exact hcomp.const_mul c
    have hexp := harg.cexp
    have hcongr := hexp.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hx)) hE_eq)
    rw [← hE_eq x hx, mul_comm (E x)] at hcongr
    exact hcongr
  have hinv1 : HasDerivAt (fun t : ℝ => ((t : ℂ)⁻¹)) (-((x : ℂ)⁻¹) ^ 2) x := by
    have h2 := (hofReal x).inv hx0
    convert h2 using 1
    field_simp [hx0]
  have hinvk : HasDerivAt (fun t : ℝ => p * ((t : ℂ)⁻¹) ^ k) (-(p * (k : ℂ)) * ((x : ℂ)⁻¹) ^ (k + 1)) x := by
    rcases k with _ | k'
    · simpa using hasDerivAt_const x p
    · have hp := hinv1.pow (k' + 1)
      have hpc := hp.const_mul p
      convert hpc using 1
      push_cast; ring
  have hprod := hinvk.mul hE_d1
  convert hprod using 1; ring

/-- Multiplying a compactly supported `C^4` bump `W` on `[M/2, 2M]` by `crossCuspExp (om * log (x / M))`
preserves `C^4` and inflates `M^(-k)` derivative bounds by `2000000 * (1 + |om|)^4`. -/
theorem smooth_mul_logExp_deriv_bound_C4 {W : ℝ → ℂ} {M K : ℝ}
    (hM : 1 ≤ M) (hK : 0 ≤ K) (hW : ContDiff ℝ 4 W)
    (hsupp : ∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0)
    (hderiv : ∀ k : ℕ, k ≤ 4 → ∀ x, ‖iteratedDeriv k W x‖ ≤ K * M ^ (-(k : ℤ))) (om : ℝ) :
    let W' : ℝ → ℂ := fun x => if 0 < x then W x * crossCuspExp (om * Real.log (x / M)) else 0
    ContDiff ℝ 4 W' ∧
    (∀ x ∉ Set.Icc (M / 2) (2 * M), W' x = 0) ∧
    ∀ k : ℕ, k ≤ 4 → ∀ x,
      ‖iteratedDeriv k W' x‖ ≤ (2000000 * K * (1 + |om|) ^ 4) * M ^ (-(k : ℤ)) := by
  intro W'
  have hMpos : 0 < M := by linarith
  have hW'_supp : ∀ x ∉ Set.Icc (M / 2) (2 * M), W' x = 0 := by
    intro x hx; dsimp only [W']; split_ifs <;> simp [hsupp x hx]
  let E : ℝ → ℂ := fun x => crossCuspExp (om * Real.log (x / M))
  have hW'_eq_on : ∀ x ∈ Set.Ioi (M / 4), W' x = W x * E x := by
    intro x hx; dsimp only [W', E]; rw [ite_eq_left (by linarith [Set.mem_Ioi.mp hx])]
  have hW'_zero_on : ∀ x ∈ Set.Iio (M / 2), W' x = 0 := fun x hx =>
    hW'_supp x fun h => (Set.mem_Iio.mp hx).not_ge h.1
  have hE_sm_on : ContDiffOn ℝ 4 E (Set.Ioi (0 : ℝ)) := by
    unfold E crossCuspExp
    refine Complex.contDiff_exp.comp_contDiffOn ?_
    refine contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn ?_)
    refine contDiffOn_const.mul ?_
    exact (Real.contDiffOn_log.comp (contDiffOn_id.div_const M)
      (fun x hx => ne_of_gt (div_pos (Set.mem_Ioi.mp hx) hMpos))).of_le (by norm_num : (4 : WithTop ℕ∞) ≤ ⊤)
  have hW'_sm : ContDiff ℝ 4 W' := by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx : M / 3 < x
    · have hnhd : Set.Ioi (M / 4) ∈ nhds x := isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr (by linarith))
      have hE_at : ContDiffAt ℝ 4 E x := hE_sm_on.contDiffAt (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr (by linarith)))
      exact (hW.contDiffAt.mul hE_at).congr_of_eventuallyEq (Filter.eventually_of_mem hnhd hW'_eq_on)
    · have hnhd : Set.Iio (M / 2) ∈ nhds x := isOpen_Iio.mem_nhds (Set.mem_Iio.mpr (by linarith))
      exact contDiffAt_const.congr_of_eventuallyEq (Filter.eventually_of_mem hnhd hW'_zero_on)
  refine ⟨hW'_sm, hW'_supp, fun k hk x => ?_⟩
  by_cases hx : x ∈ Set.Icc (M / 2) (2 * M)
  · have hx_pos : 0 < x := by linarith [hx.1]
    have hnhd : Set.Ioi (M / 4) ∈ nhds x := isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr (by linarith [hx.1]))
    have heq_d : iteratedDeriv k W' x = iteratedDeriv k (W * E) x :=
      Filter.EventuallyEq.iteratedDeriv_eq k (Filter.eventually_of_mem hnhd hW'_eq_on)
    rw [heq_d]
    have hE_at : ContDiffAt ℝ 4 E x := hE_sm_on.contDiffAt (isOpen_Ioi.mem_nhds hx_pos)
    rw [iteratedDeriv_mul ((hW.of_le (Nat.cast_le.mpr hk)).contDiffAt)
      (hE_at.of_le (Nat.cast_le.mpr hk))]
    set c : ℂ := 2 * ↑Real.pi * Complex.I * (om : ℂ)
    have hc_norm : ‖c‖ ≤ 7 * |om| := by
      dsimp only [c]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have : Real.pi < 7 / 2 := by linarith [Real.pi_lt_d2]
      nlinarith [abs_nonneg om]
    have hD1 : ∀ y ∈ Set.Ioi (0 : ℝ), iteratedDeriv 1 E y = c * ((y : ℂ)⁻¹) ^ 1 * E y := by
      intro y hy
      have h0 := hasDerivAt_logExp_term (om := om) hMpos 1 0 hy
      simp only [pow_zero, mul_one, Nat.cast_zero, sub_zero, one_mul] at h0
      rw [iteratedDeriv_one]; simpa [pow_one] using h0.deriv
    have hD2 : ∀ y ∈ Set.Ioi (0 : ℝ), iteratedDeriv 2 E y = (c * (c - 1)) * ((y : ℂ)⁻¹) ^ 2 * E y := by
      intro y hy
      have h0 := hasDerivAt_logExp_term (om := om) hMpos c 1 hy
      have heq := Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hy) hD1
      rw [iteratedDeriv_succ]; simpa using (h0.congr_of_eventuallyEq heq).deriv
    have hD3 : ∀ y ∈ Set.Ioi (0 : ℝ), iteratedDeriv 3 E y = (c * (c - 1) * (c - 2)) * ((y : ℂ)⁻¹) ^ 3 * E y := by
      intro y hy
      have h0 := hasDerivAt_logExp_term (om := om) hMpos (c * (c - 1)) 2 hy
      have heq := Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hy) hD2
      rw [iteratedDeriv_succ]; simpa using (h0.congr_of_eventuallyEq heq).deriv
    have hD4 : iteratedDeriv 4 E x = (c * (c - 1) * (c - 2) * (c - 3)) * ((x : ℂ)⁻¹) ^ 4 * E x := by
      have h0 := hasDerivAt_logExp_term (om := om) hMpos (c * (c - 1) * (c - 2)) 3 hx_pos
      have heq := Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx_pos) hD3
      rw [iteratedDeriv_succ]; simpa using (h0.congr_of_eventuallyEq heq).deriv
    have hinv_x : (x : ℝ)⁻¹ ≤ 2 * M⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ hx_pos]
      have h1 : M / 2 ≤ x := hx.1
      have h2 : 1 ≤ 2 * M⁻¹ * x := by
        have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * M⁻¹ by positivity)
        have hM_can : 2 * M⁻¹ * (M / 2) = 1 := by field_simp [hMpos.ne']
        linarith
      exact h2
    have hinv_pow (j : ℕ) : (x⁻¹) ^ j ≤ (2 : ℝ) ^ j * M ^ (-(j : ℤ)) := by
      have h1 := pow_le_pow_left₀ (inv_nonneg.mpr hx_pos.le) hinv_x j
      have h2 : (2 * M⁻¹) ^ j = (2 : ℝ) ^ j * M ^ (-(j : ℤ)) := by
        rw [mul_pow, inv_pow, ← zpow_natCast M j, ← zpow_neg]
      exact h1.trans_eq h2
    have hE0 : ‖E x‖ = 1 := crossCuspExp_norm _
    have h1w : 1 ≤ 1 + |om| := by linarith [abs_nonneg om]
    have hcm (m : ℕ) : ‖c - (m : ℂ)‖ ≤ (7 + (m : ℝ)) * (1 + |om|) := by
      have h1 : ‖c - (m : ℂ)‖ ≤ ‖c‖ + ‖(m : ℂ)‖ := norm_sub_le _ _
      rw [Complex.norm_natCast] at h1
      nlinarith [abs_nonneg om]
    have hE_bd : ∀ j : ℕ, j ≤ 4 → ‖iteratedDeriv j E x‖ ≤ 100000 * (1 + |om|) ^ 4 * M ^ (-(j : ℤ)) := by
      intro j hj
      have hMneg_nn : 0 ≤ M ^ (-(j : ℤ)) := zpow_nonneg hMpos.le _
      have hw_pow (d : ℕ) (hd : d ≤ 4) : (1 + |om|) ^ d ≤ (1 + |om|) ^ 4 := pow_le_pow_right₀ h1w hd
      match j with
      | 0 =>
        rw [iteratedDeriv_zero, hE0, Nat.cast_zero, neg_zero, zpow_zero, mul_one]
        have := hw_pow 0 (by decide); rw [pow_zero] at this; linarith
      | 1 =>
        rw [hD1 x hx_pos, norm_mul, norm_mul, hE0, mul_one, norm_pow, norm_inv,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos]
        have h1 : ‖c‖ ≤ 7 * (1 + |om|) ^ 4 := by
          have hw1 : 1 + |om| ≤ (1 + |om|) ^ 4 := by simpa [pow_one] using hw_pow 1 (by decide)
          linarith
        have h2 := mul_le_mul h1 (hinv_pow 1) (by positivity) (by positivity)
        have h3 : (7 * (1 + |om|) ^ 4) * ((2 : ℝ) ^ 1 * M ^ (-((1 : ℕ) : ℤ))) = (14 * (1 + |om|) ^ 4) * M ^ (-((1 : ℕ) : ℤ)) := by ring
        rw [h3] at h2
        exact h2.trans (mul_le_mul_of_nonneg_right (by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + |om|) 4]) hMneg_nn)
      | 2 =>
        rw [hD2 x hx_pos, norm_mul, norm_mul, norm_mul, hE0, mul_one, norm_pow, norm_inv,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos]
        have hp : ‖c‖ * ‖c - 1‖ ≤ 56 * (1 + |om|) ^ 2 := by
          have h0 : ‖c‖ ≤ 7 * (1 + |om|) := by linarith
          have h1 := hcm 1; norm_num at h1
          nlinarith [norm_nonneg c, norm_nonneg (c - 1)]
        have h2 := mul_le_mul (hp.trans (mul_le_mul_of_nonneg_left (hw_pow 2 (by decide)) (by norm_num)))
          (hinv_pow 2) (by positivity) (by positivity)
        have h3 : (56 * (1 + |om|) ^ 4) * ((2 : ℝ) ^ 2 * M ^ (-((2 : ℕ) : ℤ))) = (224 * (1 + |om|) ^ 4) * M ^ (-((2 : ℕ) : ℤ)) := by ring
        rw [h3] at h2
        exact h2.trans (mul_le_mul_of_nonneg_right (by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + |om|) 4]) hMneg_nn)
      | 3 =>
        rw [hD3 x hx_pos, norm_mul, norm_mul, norm_mul, norm_mul, hE0, mul_one, norm_pow, norm_inv,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos]
        have hp : ‖c‖ * ‖c - 1‖ * ‖c - 2‖ ≤ 504 * (1 + |om|) ^ 3 := by
          have h0 : ‖c‖ ≤ 7 * (1 + |om|) := by linarith
          have h1 := hcm 1; have h2 := hcm 2; norm_num at h1 h2
          calc ‖c‖ * ‖c - 1‖ * ‖c - 2‖ ≤ (7 * (1 + |om|)) * (8 * (1 + |om|)) * (9 * (1 + |om|)) := by gcongr
            _ = 504 * (1 + |om|) ^ 3 := by ring
        have h2 := mul_le_mul (hp.trans (mul_le_mul_of_nonneg_left (hw_pow 3 (by decide)) (by norm_num)))
          (hinv_pow 3) (by positivity) (by positivity)
        have h3 : (504 * (1 + |om|) ^ 4) * ((2 : ℝ) ^ 3 * M ^ (-((3 : ℕ) : ℤ))) = (4032 * (1 + |om|) ^ 4) * M ^ (-((3 : ℕ) : ℤ)) := by ring
        rw [h3] at h2
        exact h2.trans (mul_le_mul_of_nonneg_right (by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + |om|) 4]) hMneg_nn)
      | 4 =>
        rw [hD4, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, hE0, mul_one, norm_pow, norm_inv,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos]
        have hp : ‖c‖ * ‖c - 1‖ * ‖c - 2‖ * ‖c - 3‖ ≤ 5040 * (1 + |om|) ^ 4 := by
          have h0 : ‖c‖ ≤ 7 * (1 + |om|) := by linarith
          have h1 := hcm 1; have h2 := hcm 2; have h3 := hcm 3; norm_num at h1 h2 h3
          calc ‖c‖ * ‖c - 1‖ * ‖c - 2‖ * ‖c - 3‖
              ≤ (7 * (1 + |om|)) * (8 * (1 + |om|)) * (9 * (1 + |om|)) * (10 * (1 + |om|)) := by gcongr
            _ = 5040 * (1 + |om|) ^ 4 := by ring
        have h2 := mul_le_mul hp (hinv_pow 4) (by positivity) (by positivity)
        have h3 : (5040 * (1 + |om|) ^ 4) * ((2 : ℝ) ^ 4 * M ^ (-((4 : ℕ) : ℤ))) = (80640 * (1 + |om|) ^ 4) * M ^ (-((4 : ℕ) : ℤ)) := by ring
        rw [h3] at h2
        exact h2.trans (mul_le_mul_of_nonneg_right (by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + |om|) 4]) hMneg_nn)
    refine (norm_sum_le _ _).trans ?_
    have hterm (j : ℕ) (hj : j ∈ Finset.range (k + 1)) :
        ‖(k.choose j : ℂ) * iteratedDeriv j W x * iteratedDeriv (k - j) E x‖ ≤
          (k.choose j : ℝ) * (100000 * K * (1 + |om|) ^ 4 * M ^ (-(k : ℤ))) := by
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      have hW_j := hderiv j (hj_le.trans hk) x
      have hE_j := hE_bd (k - j) (by omega)
      have hpow_eq : M ^ (-(j : ℤ)) * M ^ (-((k - j : ℕ) : ℤ)) = M ^ (-(k : ℤ)) := by
        rw [← zpow_add₀ hMpos.ne']; congr 1; omega
      calc (k.choose j : ℝ) * ‖iteratedDeriv j W x‖ * ‖iteratedDeriv (k - j) E x‖
          ≤ (k.choose j : ℝ) * (K * M ^ (-(j : ℤ))) * (100000 * (1 + |om|) ^ 4 * M ^ (-((k - j : ℕ) : ℤ))) := by
            gcongr
        _ = (k.choose j : ℝ) * (100000 * K * (1 + |om|) ^ 4 * (M ^ (-(j : ℤ)) * M ^ (-((k - j : ℕ) : ℤ)))) := by ring
        _ = (k.choose j : ℝ) * (100000 * K * (1 + |om|) ^ 4 * M ^ (-(k : ℤ))) := by rw [hpow_eq]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    have hch : (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ)) ≤ 16 := by
      have hnat : (∑ j ∈ Finset.range (k + 1), k.choose j) = 2 ^ k := Nat.sum_range_choose k
      have h1 : (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ)) = ((2 ^ k : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [h1]
      have h2 : 2 ^ k ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) hk
      exact_mod_cast h2
    calc (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ)) * (100000 * K * (1 + |om|) ^ 4 * M ^ (-(k : ℤ)))
        ≤ 16 * (100000 * K * (1 + |om|) ^ 4 * M ^ (-(k : ℤ))) :=
          mul_le_mul_of_nonneg_right hch (by positivity)
      _ ≤ (2000000 * K * (1 + |om|) ^ 4) * M ^ (-(k : ℤ)) := by
          have hnn : 0 ≤ K * (1 + |om|) ^ 4 * M ^ (-(k : ℤ)) := by positivity
          nlinarith
  · have hopen : IsOpen (Set.Icc (M / 2) (2 * M))ᶜ := isClosed_Icc.isOpen_compl
    have hnhd : (Set.Icc (M / 2) (2 * M))ᶜ ∈ nhds x := hopen.mem_nhds hx
    have hzero : iteratedDeriv k W' x = 0 := by
      have h0 : iteratedDeriv k W' x = iteratedDeriv k (fun _ : ℝ => (0 : ℂ)) x :=
        Filter.EventuallyEq.iteratedDeriv_eq k (Filter.eventually_of_mem hnhd fun y hy => hW'_supp y hy)
      rw [h0, iteratedDeriv_zero_fun_C]
    rw [hzero, norm_zero]
    exact mul_nonneg (by positivity) (zpow_nonneg hMpos.le _)

/-- `C^2` version of `smooth_mul_logExp_deriv_bound_C4`, giving `(1 + |om|)^2` growth for `C^2` weights. -/
theorem smooth_mul_logExp_deriv_bound_C2 {W : ℝ → ℂ} {M K : ℝ}
    (hM : 1 ≤ M) (hK : 0 ≤ K) (hW : ContDiff ℝ 2 W)
    (hsupp : ∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0)
    (hderiv : ∀ k : ℕ, k ≤ 2 → ∀ x, ‖iteratedDeriv k W x‖ ≤ K * M ^ (-(k : ℤ))) (om : ℝ) :
    let W' : ℝ → ℂ := fun x => if 0 < x then W x * crossCuspExp (om * Real.log (x / M)) else 0
    ContDiff ℝ 2 W' ∧
    (∀ x ∉ Set.Icc (M / 2) (2 * M), W' x = 0) ∧
    ∀ k : ℕ, k ≤ 2 → ∀ x,
      ‖iteratedDeriv k W' x‖ ≤ (1000 * K * (1 + |om|) ^ 2) * M ^ (-(k : ℤ)) := by
  intro W'
  have hMpos : 0 < M := by linarith
  have hW'_supp : ∀ x ∉ Set.Icc (M / 2) (2 * M), W' x = 0 := by
    intro x hx; dsimp only [W']; split_ifs <;> simp [hsupp x hx]
  let E : ℝ → ℂ := fun x => crossCuspExp (om * Real.log (x / M))
  have hW'_eq_on : ∀ x ∈ Set.Ioi (M / 4), W' x = W x * E x := by
    intro x hx; dsimp only [W', E]; rw [ite_eq_left (by linarith [Set.mem_Ioi.mp hx])]
  have hW'_zero_on : ∀ x ∈ Set.Iio (M / 2), W' x = 0 := fun x hx =>
    hW'_supp x fun h => (Set.mem_Iio.mp hx).not_ge h.1
  have hE_sm_on : ContDiffOn ℝ 2 E (Set.Ioi (0 : ℝ)) := by
    unfold E crossCuspExp
    refine Complex.contDiff_exp.comp_contDiffOn ?_
    refine contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn ?_)
    refine contDiffOn_const.mul ?_
    exact (Real.contDiffOn_log.comp (contDiffOn_id.div_const M)
      (fun x hx => ne_of_gt (div_pos (Set.mem_Ioi.mp hx) hMpos))).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ⊤)
  have hW'_sm : ContDiff ℝ 2 W' := by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx : M / 3 < x
    · have hnhd : Set.Ioi (M / 4) ∈ nhds x := isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr (by linarith))
      have hE_at : ContDiffAt ℝ 2 E x := hE_sm_on.contDiffAt (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr (by linarith)))
      exact (hW.contDiffAt.mul hE_at).congr_of_eventuallyEq (Filter.eventually_of_mem hnhd hW'_eq_on)
    · have hnhd : Set.Iio (M / 2) ∈ nhds x := isOpen_Iio.mem_nhds (Set.mem_Iio.mpr (by linarith))
      exact contDiffAt_const.congr_of_eventuallyEq (Filter.eventually_of_mem hnhd hW'_zero_on)
  refine ⟨hW'_sm, hW'_supp, fun k hk x => ?_⟩
  by_cases hx : x ∈ Set.Icc (M / 2) (2 * M)
  · have hx_pos : 0 < x := by linarith [hx.1]
    have hnhd : Set.Ioi (M / 4) ∈ nhds x := isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr (by linarith [hx.1]))
    have heq_d : iteratedDeriv k W' x = iteratedDeriv k (W * E) x :=
      Filter.EventuallyEq.iteratedDeriv_eq k (Filter.eventually_of_mem hnhd hW'_eq_on)
    rw [heq_d]
    have hE_at : ContDiffAt ℝ 2 E x := hE_sm_on.contDiffAt (isOpen_Ioi.mem_nhds hx_pos)
    rw [iteratedDeriv_mul ((hW.of_le (Nat.cast_le.mpr hk)).contDiffAt)
      (hE_at.of_le (Nat.cast_le.mpr hk))]
    set c : ℂ := 2 * ↑Real.pi * Complex.I * (om : ℂ)
    have hc_norm : ‖c‖ ≤ 7 * |om| := by
      dsimp only [c]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have : Real.pi < 7 / 2 := by linarith [Real.pi_lt_d2]
      nlinarith [abs_nonneg om]
    have hD1 : ∀ y ∈ Set.Ioi (0 : ℝ), iteratedDeriv 1 E y = c * ((y : ℂ)⁻¹) ^ 1 * E y := by
      intro y hy
      have h0 := hasDerivAt_logExp_term (om := om) hMpos 1 0 hy
      simp only [pow_zero, mul_one, Nat.cast_zero, sub_zero, one_mul] at h0
      rw [iteratedDeriv_one]; simpa [pow_one] using h0.deriv
    have hD2 : iteratedDeriv 2 E x = (c * (c - 1)) * ((x : ℂ)⁻¹) ^ 2 * E x := by
      have h0 := hasDerivAt_logExp_term (om := om) hMpos c 1 hx_pos
      have heq := Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx_pos) hD1
      rw [iteratedDeriv_succ]; simpa using (h0.congr_of_eventuallyEq heq).deriv
    have hinv_x : (x : ℝ)⁻¹ ≤ 2 * M⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ hx_pos]
      have := mul_le_mul_of_nonneg_left hx.1 (show (0 : ℝ) ≤ 2 * M⁻¹ by positivity)
      have hM_can : 2 * M⁻¹ * (M / 2) = 1 := by field_simp [hMpos.ne']
      linarith
    have hinv_pow (j : ℕ) : (x⁻¹) ^ j ≤ (2 : ℝ) ^ j * M ^ (-(j : ℤ)) := by
      have h1 := pow_le_pow_left₀ (inv_nonneg.mpr hx_pos.le) hinv_x j
      have h2 : (2 * M⁻¹) ^ j = (2 : ℝ) ^ j * M ^ (-(j : ℤ)) := by
        rw [mul_pow, inv_pow, ← zpow_natCast M j, ← zpow_neg]
      exact h1.trans_eq h2
    have hE0 : ‖E x‖ = 1 := crossCuspExp_norm _
    have h1w : 1 ≤ 1 + |om| := by linarith [abs_nonneg om]
    have hE_bd : ∀ j : ℕ, j ≤ 2 → ‖iteratedDeriv j E x‖ ≤ 250 * (1 + |om|) ^ 2 * M ^ (-(j : ℤ)) := by
      intro j hj
      have hMneg_nn : 0 ≤ M ^ (-(j : ℤ)) := zpow_nonneg hMpos.le _
      have hw_pow (d : ℕ) (hd : d ≤ 2) : (1 + |om|) ^ d ≤ (1 + |om|) ^ 2 := pow_le_pow_right₀ h1w hd
      match j with
      | 0 =>
        rw [iteratedDeriv_zero, hE0, Nat.cast_zero, neg_zero, zpow_zero, mul_one]
        have := hw_pow 0 (by decide); rw [pow_zero] at this; linarith
      | 1 =>
        rw [hD1 x hx_pos, norm_mul, norm_mul, hE0, mul_one, norm_pow, norm_inv,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos]
        have h1 : ‖c‖ ≤ 7 * (1 + |om|) ^ 2 := by
          have hw1 : 1 + |om| ≤ (1 + |om|) ^ 2 := by simpa [pow_one] using hw_pow 1 (by decide)
          linarith
        have h2 := mul_le_mul h1 (hinv_pow 1) (by positivity) (by positivity)
        have h3 : (7 * (1 + |om|) ^ 2) * ((2 : ℝ) ^ 1 * M ^ (-((1 : ℕ) : ℤ))) = (14 * (1 + |om|) ^ 2) * M ^ (-((1 : ℕ) : ℤ)) := by ring
        rw [h3] at h2
        exact h2.trans (mul_le_mul_of_nonneg_right (by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + |om|) 2]) hMneg_nn)
      | 2 =>
        rw [hD2, norm_mul, norm_mul, norm_mul, hE0, mul_one, norm_pow, norm_inv,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos]
        have hp : ‖c‖ * ‖c - 1‖ ≤ 56 * (1 + |om|) ^ 2 := by
          have h0 : ‖c‖ ≤ 7 * (1 + |om|) := by linarith
          have h1 : ‖c - 1‖ ≤ 8 * (1 + |om|) := by
            have := norm_sub_le c (1 : ℂ); rw [norm_one] at this; linarith
          nlinarith [norm_nonneg c, norm_nonneg (c - 1)]
        have h2 := mul_le_mul hp (hinv_pow 2) (by positivity) (by positivity)
        have h3 : (56 * (1 + |om|) ^ 2) * ((2 : ℝ) ^ 2 * M ^ (-((2 : ℕ) : ℤ))) = (224 * (1 + |om|) ^ 2) * M ^ (-((2 : ℕ) : ℤ)) := by ring
        rw [h3] at h2
        exact h2.trans (mul_le_mul_of_nonneg_right (by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + |om|) 2]) hMneg_nn)
    refine (norm_sum_le _ _).trans ?_
    have hterm (j : ℕ) (hj : j ∈ Finset.range (k + 1)) :
        ‖(k.choose j : ℂ) * iteratedDeriv j W x * iteratedDeriv (k - j) E x‖ ≤
          (k.choose j : ℝ) * (250 * K * (1 + |om|) ^ 2 * M ^ (-(k : ℤ))) := by
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      have hW_j := hderiv j (hj_le.trans hk) x
      have hE_j := hE_bd (k - j) (by omega)
      have hpow_eq : M ^ (-(j : ℤ)) * M ^ (-((k - j : ℕ) : ℤ)) = M ^ (-(k : ℤ)) := by
        rw [← zpow_add₀ hMpos.ne']; congr 1; omega
      calc (k.choose j : ℝ) * ‖iteratedDeriv j W x‖ * ‖iteratedDeriv (k - j) E x‖
          ≤ (k.choose j : ℝ) * (K * M ^ (-(j : ℤ))) * (250 * (1 + |om|) ^ 2 * M ^ (-((k - j : ℕ) : ℤ))) := by
            gcongr
        _ = (k.choose j : ℝ) * (250 * K * (1 + |om|) ^ 2 * (M ^ (-(j : ℤ)) * M ^ (-((k - j : ℕ) : ℤ)))) := by ring
        _ = (k.choose j : ℝ) * (250 * K * (1 + |om|) ^ 2 * M ^ (-(k : ℤ))) := by rw [hpow_eq]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    have hch : (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ)) ≤ 4 := by
      have hnat : (∑ j ∈ Finset.range (k + 1), k.choose j) = 2 ^ k := Nat.sum_range_choose k
      have h1 : (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ)) = ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [h1]
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
    calc (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ)) * (250 * K * (1 + |om|) ^ 2 * M ^ (-(k : ℤ)))
        ≤ 4 * (250 * K * (1 + |om|) ^ 2 * M ^ (-(k : ℤ))) :=
          mul_le_mul_of_nonneg_right hch (by positivity)
      _ = (1000 * K * (1 + |om|) ^ 2) * M ^ (-(k : ℤ)) := by ring
  · have hopen : IsOpen (Set.Icc (M / 2) (2 * M))ᶜ := isClosed_Icc.isOpen_compl
    have hnhd : (Set.Icc (M / 2) (2 * M))ᶜ ∈ nhds x := hopen.mem_nhds hx
    have hzero : iteratedDeriv k W' x = 0 := by
      have h0 : iteratedDeriv k W' x = iteratedDeriv k (fun _ : ℝ => (0 : ℂ)) x :=
        Filter.EventuallyEq.iteratedDeriv_eq k (Filter.eventually_of_mem hnhd fun y hy => hW'_supp y hy)
      rw [h0, iteratedDeriv_zero_fun_C]
    rw [hzero, norm_zero]
    exact mul_nonneg (by positivity) (zpow_nonneg hMpos.le _)

/-- Cumulative smooth cutoff `= 1` on `(-∞, 1]`, `= 0` on `[2, ∞)`. -/
def dyadCum (u : ℝ) : ℝ := Real.smoothTransition (2 - u)

/-- Base smooth dyadic bump on `[1/2, 2]`, equal to `dyadCum u` for `u ≥ 1`. -/
def dyadBump0 (u : ℝ) : ℝ := dyadCum u * Real.smoothTransition (2 * u - 1)

/-- Shifted smooth dyadic bump `dyadCum u - dyadCum (2 u)` supported in `[1/2, 2]`. -/
def dyadBump (u : ℝ) : ℝ := dyadCum u - dyadCum (2 * u)

/-- Smooth telescoping dyadic partition of unity on `[1, 2^L]`, with `dyadPart k` supported in `[2^k / 2, 2 * 2^k]`. -/
def dyadPart (k : ℕ) (x : ℝ) : ℂ :=
  if k = 0 then (dyadBump0 x : ℂ) else (dyadBump (x / (2 : ℝ) ^ k) : ℂ)

theorem dyadPart_sum_eq_one {L : ℕ} {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ (2 : ℝ) ^ L) :
    (∑ k ∈ Finset.range (L + 1), dyadPart k x) = 1 := by
  have hsumR : ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1),
      if k = 0 then dyadBump0 x else dyadBump (x / (2 : ℝ) ^ k)) = dyadCum (x / (2 : ℝ) ^ n) := by
    intro n
    induction n with
    | zero =>
      rw [Finset.sum_range_one]
      simp only [ite_true, pow_zero, div_one, dyadBump0]
      rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, ite_eq_right (Nat.succ_ne_zero n), dyadBump]
      have hdiv : 2 * (x / (2 : ℝ) ^ (n + 1)) = x / (2 : ℝ) ^ n := by
        rw [pow_succ]; field_simp
      rw [hdiv]; ring
  have hcast : (∑ k ∈ Finset.range (L + 1), dyadPart k x) =
      ((∑ k ∈ Finset.range (L + 1), if k = 0 then dyadBump0 x else dyadBump (x / (2 : ℝ) ^ k) : ℝ) : ℂ) := by
    push_cast; refine Finset.sum_congr rfl fun k _ => ?_; unfold dyadPart; split_ifs <;> rfl
  rw [hcast, hsumR L]
  have hcum1 : dyadCum (x / (2 : ℝ) ^ L) = 1 := by
    unfold dyadCum
    refine Real.smoothTransition.one_of_one_le ?_
    have hle : x / (2 : ℝ) ^ L ≤ 1 := (div_le_one (by positivity)).mpr hx2
    linarith
  rw [hcum1, Complex.ofReal_one]

theorem dyadPart_support (k : ℕ) :
    ∀ x ∉ Set.Icc ((2 : ℝ) ^ k / 2) (2 * (2 : ℝ) ^ k), dyadPart k x = 0 := by
  intro x hx
  simp only [Set.mem_Icc, not_and_or, not_le] at hx
  unfold dyadPart
  split_ifs with hk0
  · subst hk0
    simp only [pow_zero, mul_one] at hx
    unfold dyadBump0 dyadCum
    rcases hx with hlt | hgt
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 2 * x - 1 ≤ 0), mul_zero, Complex.ofReal_zero]
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 2 - x ≤ 0), zero_mul, Complex.ofReal_zero]
  · unfold dyadBump dyadCum
    have hp : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rcases hx with hlt | hgt
    · have hu1 : x / (2 : ℝ) ^ k < 1 / 2 := (div_lt_iff₀ hp).mpr (by linarith)
      rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - x / (2 : ℝ) ^ k),
          Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - 2 * (x / (2 : ℝ) ^ k)),
          sub_self, Complex.ofReal_zero]
    · have hu2 : 2 < x / (2 : ℝ) ^ k := (lt_div_iff₀ hp).mpr (by linarith)
      rw [Real.smoothTransition.zero_of_nonpos (by linarith : 2 - x / (2 : ℝ) ^ k ≤ 0),
          Real.smoothTransition.zero_of_nonpos (by linarith : 2 - 2 * (x / (2 : ℝ) ^ k) ≤ 0),
          sub_self, Complex.ofReal_zero]

theorem exists_dyadPart_C4_bound :
    ∃ C_dyad : ℝ, 1 ≤ C_dyad ∧ ∀ k : ℕ,
      ContDiff ℝ 4 (dyadPart k) ∧
      ∀ j : ℕ, j ≤ 4 → ∀ x : ℝ, ‖iteratedDeriv j (dyadPart k) x‖ ≤ C_dyad * ((2 : ℝ) ^ k) ^ (-(j : ℤ)) := by
  have hsm0 : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => (dyadBump0 u : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul
        (Real.smoothTransition.contDiff.comp (by fun_prop)))
  have hsm1 : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => (dyadBump u : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      ((Real.smoothTransition.contDiff.comp (by fun_prop)).sub
        (Real.smoothTransition.contDiff.comp (by fun_prop)))
  have hcomp0 : HasCompactSupport (fun u : ℝ => (dyadBump0 u : ℂ)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 2)) fun u hu => by
      by_contra hnot; apply hu
      simpa [dyadPart] using dyadPart_support 0 u (by simpa using hnot)
  have hcomp1 : HasCompactSupport (fun u : ℝ => (dyadBump u : ℂ)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 2)) fun u hu => by
      by_contra hnot; apply hu
      have h2 := dyadPart_support 1 (2 * u) (by
        simp only [Set.mem_Icc, pow_one] at hnot ⊢; intro h; exact hnot ⟨by linarith [h.1], by linarith [h.2]⟩)
      simp only [dyadPart, Nat.one_ne_zero, ite_false, pow_one,
        mul_div_cancel_left₀ u (by norm_num : (2 : ℝ) ≠ 0)] at h2
      exact h2
  obtain ⟨B0, hB0_pos, hB0⟩ := exists_schwartz_Ck_bound (hcomp0.toSchwartzMap hsm0) 4
  obtain ⟨B1, hB1_pos, hB1⟩ := exists_schwartz_Ck_bound (hcomp1.toSchwartzMap hsm1) 4
  refine ⟨max 1 (max B0 B1), le_max_left _ _, fun k => ?_⟩
  unfold dyadPart
  split_ifs with hk0
  · subst hk0
    refine ⟨hsm0.of_le (by simp), fun j hj x => ?_⟩
    simp only [pow_zero, one_zpow, mul_one]
    have h1 : ‖iteratedDeriv j (fun u : ℝ => (dyadBump0 u : ℂ)) x‖ ≤ B0 := hB0 j hj x
    exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
  · have hfun : (fun x : ℝ => (dyadBump (x / (2 : ℝ) ^ k) : ℂ)) =
        fun x : ℝ => (dyadBump (((2 : ℝ) ^ k)⁻¹ * x) : ℂ) := by
      funext x; simp [div_eq_inv_mul]
    rw [hfun]
    refine ⟨(hsm1.of_le (by simp)).comp (contDiff_const.mul contDiff_id), fun j hj x => ?_⟩
    rw [iteratedDeriv_comp_const_mul_C (f := fun u : ℝ => (dyadBump u : ℂ))
      (hsm1.of_le (by exact_mod_cast (le_top : (j : ℕ∞) ≤ (⊤ : ℕ∞)))) (((2 : ℝ) ^ k)⁻¹) x]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < ((2 : ℝ) ^ k)⁻¹)]
    have hpow : (((2 : ℝ) ^ k)⁻¹) ^ j = ((2 : ℝ) ^ k) ^ (-(j : ℤ)) := by
      rw [inv_pow, ← zpow_natCast, ← zpow_neg]
    rw [hpow, mul_comm]
    have h1 : ‖iteratedDeriv j (fun u : ℝ => (dyadBump u : ℂ)) (((2 : ℝ) ^ k)⁻¹ * x)‖ ≤ B1 :=
      hB1 j hj (((2 : ℝ) ^ k)⁻¹ * x)
    have hbd1 : ‖iteratedDeriv j (fun u : ℝ => (dyadBump u : ℂ)) (((2 : ℝ) ^ k)⁻¹ * x)‖ ≤ max 1 (max B0 B1) :=
      h1.trans ((le_max_right _ _).trans (le_max_right _ _))
    exact mul_le_mul_of_nonneg_right hbd1 (by positivity)

/-- Smooth bump `= 1` at `1`, supported in `[1/2, 3/2] ⊆ [1/2, 2]` (handles `F / 2^k < 1` in Hecke telescoping). -/
def unitBump1 (x : ℝ) : ℂ :=
  ((Real.smoothTransition (2 * x - 1) * Real.smoothTransition (3 - 2 * x) : ℝ) : ℂ)

theorem unitBump1_apply_one : unitBump1 1 = 1 := by
  unfold unitBump1
  rw [show 2 * (1 : ℝ) - 1 = 1 by norm_num, show 3 - 2 * (1 : ℝ) = 1 by norm_num,
    Real.smoothTransition.one_of_one_le le_rfl, mul_one, Complex.ofReal_one]

theorem unitBump1_eq_zero_of_not_mem {x : ℝ} (hx : x ∉ Set.Icc (1 / 2 : ℝ) (3 / 2)) :
    unitBump1 x = 0 := by
  unfold unitBump1
  simp only [Set.mem_Icc, not_and_or, not_le] at hx
  rcases hx with hlt | hgt
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 2 * x - 1 ≤ 0), zero_mul, Complex.ofReal_zero]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 3 - 2 * x ≤ 0), mul_zero, Complex.ofReal_zero]

theorem unitBump1_contDiff : ContDiff ℝ (⊤ : ℕ∞) unitBump1 :=
  Complex.ofRealCLM.contDiff.comp
    ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop)))

theorem exists_unitBump1_C4_bound :
    ∃ C_ub : ℝ, 1 ≤ C_ub ∧ ∀ k : ℕ, k ≤ 4 → ∀ x : ℝ, ‖iteratedDeriv k unitBump1 x‖ ≤ C_ub := by
  have hcomp : HasCompactSupport unitBump1 :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 3 / 2)) fun x hx => by
      by_contra hnot; exact hx (unitBump1_eq_zero_of_not_mem hnot)
  obtain ⟨B, hB_pos, hB⟩ := exists_schwartz_Ck_bound (hcomp.toSchwartzMap unitBump1_contDiff) 4
  exact ⟨max 1 B, le_max_left _ _, fun k hk x => (hB k hk x : ‖iteratedDeriv k unitBump1 x‖ ≤ B).trans (le_max_right _ _)⟩

/-! ### 2. `weighted_resolution_bfi` and universal single-level `L²` packet sieve `r7_band_packet_sieve` -/

local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) (k₀ : ℕ) :
    Fintype (p₀.H k₀) := p₀.fH k₀
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) :
    Fintype p₀.E := p₀.fE
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) (k₀ : ℕ) :
    Fintype (p₀.shell k₀) := p₀.shellFintype k₀

private theorem ae_zero_cont_band {Ω : Type} [MeasurableSpace Ω]
    (p : R8Spectrum Ω) (j : ℕ) : ∀ᵐ i ∂p.μc j, p.a i = 0 :=
  Filter.Eventually.mono (ae_mono (r7_wave_cut_le p.ν p.u j) p.waveData) fun _ h => h.2

private theorem ae_zero_disc_pos_band {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (p : R8Spectrum Ω) {j : ℕ} (hj : j ≠ 0) : ∀ᵐ i ∂p.μd j, p.a i = 0 := by
  have hdirac {x : Ω} (hx : p.a x = 0) : ∀ᵐ i ∂Measure.dirac x, p.a i = 0 := by
    change ∀ᵐ i ∂Measure.dirac x, p.a i ∈ ({0} : Set ℝ)
    rw [ae_dirac_iff (p.ma (measurableSet_singleton 0))]
    exact hx
  have hsum {α : Type} (s : Finset α) (μ : α → Measure Ω)
      (h : ∀ k ∈ s, ∀ᵐ i ∂μ k, p.a i = 0) : ∀ᵐ i ∂(∑ k ∈ s, μ k), p.a i = 0 := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact ae_add_measure_iff.mpr ⟨h a (Finset.mem_insert_self _ _),
        ih fun k hk => h k (Finset.mem_insert_of_mem hk)⟩
  have hhol : ∀ᵐ i ∂holBand p.hol j, p.a i = 0 := by
    unfold holBand
    refine hsum (weightSet j) _ fun k hk => hsum Finset.univ _ fun i _ => ?_
    obtain ⟨hl, _⟩ := Finset.mem_Ico.mp hk
    have hp : 0 < (2 : ℕ) ^ (2 * j) := by positivity
    have hk' : 2 ≤ k := by omega
    exact hdirac (p.holData k hk' i).2
  have hord : ∀ᵐ i ∂maassBand (fun i : p.shell j => p.ord i), p.a i = 0 := by
    unfold maassBand
    exact hsum Finset.univ _ fun i _ => hdirac (p.ordData i).2
  unfold R8Spectrum.μd
  have hite : (if j = 0 then maassBand p.exc else (0 : Measure Ω)) = 0 := ite_eq_right hj
  rw [hite, add_zero]
  exact ae_add_measure_iff.mpr ⟨hhol, hord⟩

set_option maxHeartbeats 1400000 in
/-- Upgraded `weighted_resolution` additionally exposing `P.a i = 0` a.e. on `P.μc j` (all `j`)
and on `P.μd j` (all `j ≠ 0`). -/
theorem weighted_resolution_bfi :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ r s : ℕ, Odd r → Odd s → r.Coprime s →
      ∀ ε : ℤ, |ε| = 1 → ∀ [NeZero (r * s)],
        ∃ P : R7Resolution r s ε A 1,
          let _ := P.mΩ
          Measurable P.a ∧
          (∀ i, P.a i ≤ 1 / 4) ∧
          (∀ j, ∀ᵐ i ∂(P.μd j + P.μc j), 0 ≤ P.a i) ∧
          (∀ j, ∀ᵐ i ∂P.μc j, P.a i = 0) ∧
          (∀ j, j ≠ 0 → ∀ᵐ i ∂P.μd j, P.a i = 0) ∧
          R15Spec.Resolved P ∧
          WeightedSide (r * s) 1 (fun j => P.μd j + P.μc j) P.B P.a ∧
          WeightedSide (r * s) ε (fun j => P.μd j + P.μc j) P.B' P.a ∧
          ExceptionalSide (r * s) 1 (fun j => P.μd j + P.μc j) P.B P.a ∧
          ExceptionalSide (r * s) ε (fun j => P.μd j + P.μc j) P.B' P.a := by
  obtain ⟨B₀, hB₀, hb⟩ := r7_bessel_bounds
  obtain ⟨A, hA, haB⟩ := r7_kernel_apply hB₀ hb
  refine ⟨A, zero_le_one.trans hA, ?_⟩
  intro r s hr hs hc ε he h0
  obtain ⟨b, d, hr', hw, V, hV⟩ := R14.wave_resolution r s hr hs hc
  let M := V.maass hr hs
  let D := M.system hr hs he
  have hP := M.pair hr hs he
  have hAx : ∀ k, R12SpecDecay k → R13.Coefficients D k :=
    fun _ hk => R13Spec.waves V hr hs he hk
  have hh : R11Horizontal D hr.pos := by
    intro P hp m n hm hn
    have hK := R13.restore D P hP (hV ε he)
      (R13.mass_of_coefficients D hP hAx P hp) (hAx _ (r12_spec_decay P ε))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have h := R12.Pretrace.scaled_eq D _ (r11_kcont P ε) hP hK hm hn hu
    exact (D.projection P he hm hn hu).symm.trans (h.symm.trans
      (R12.scaled_orbit hr.pos (s := s) (b := M.b) (d := M.d)
        (by simpa using M.hw) P hp ε hm hn hu))
  let _ := D.mΩ
  let _ := D.mS
  have hgp : D.w.PairInput GreenPair := fun b' d' => PhysicalPair.greenPair (hP b' d')
  let a := D.w.incoming (D.w.family hgp)
  let j := D.e.joint he
  obtain ⟨t, hm⟩ := a.channels.modes he j a.modes
  obtain ⟨⟨wL⟩, ⟨wR⟩⟩ := a.synthesis he (D.w.plancherel hgp)
  have hD : ε ≠ 0 := by intro h; simp [h] at he
  have haQ : ∀ i, D.p.a i ≤ 1 / 4 := V.spectrum_quarter hr hs
  let cl : R7Classical r s ε :=
    D.p.classicalQuarter haQ hm j.d (j.right he) one_ne_zero hD wL wR
      ((hh.common hs.pos hc he).formulaQuarter he j haQ wL wR D.w.q
        (fun h => D.e.complete_petersson he (M.complete hr hs he)))
  refine ⟨cl.convert (hr.mul hs) haB, D.p.ma, haQ,
    fun l => ae_nonneg_band D.p l,
    fun l => ae_zero_cont_band D.p l,
    fun l hl => ae_zero_disc_pos_band D.p hl,
    ⟨fun l _ hS c => R15Spec.band j.d wL haQ l hS c,
     fun l _ hS c => R15Spec.band (j.right he) wR haQ l hS c⟩,
    fun Y hY l _ hS c => weighted_band j.d wL haQ hY l hS c,
    fun Y hY l _ hS c => weighted_band (j.right he) wR haQ hY l hS c,
    fun Y hY l _ hS c => exceptional_band_only j.d haQ hY l hS c,
    fun Y hY l _ hS c => exceptional_band_only (j.right he) haQ hY l hS c⟩

/-- Universal single-level Deshouillers–Iwaniec large-sieve constant. -/
def bfiDiConst : ℝ :=
  2 * ((192 + 1536 * Real.pi) + 2 * ordinaryCore + probeCost (1 / 2) exceptionalMinimum + 2 * continuousCore)

theorem bfiDiConst_pos : 0 < bfiDiConst := by
  have := ordinaryCore_pos
  have := exceptionalMinimum_pos
  have := continuousCore_pos
  unfold bfiDiConst probeCost; positivity

private theorem integrable_finset_sum_E {Ω ι E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → E} (hf : ∀ k ∈ s, Integrable (f k) μ) :
    Integrable (fun i => ∑ k ∈ s, f k i) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun i => ∑ k ∈ insert a s, f k i) = fun i => f a i + ∑ k ∈ s, f k i :=
      funext fun i => Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private theorem integral_finset_sum_E {Ω ι E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → E} (hf : ∀ k ∈ s, Integrable (f k) μ) :
    (∫ i, ∑ k ∈ s, f k i ∂μ) = ∑ k ∈ s, ∫ i, f k i ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun i => ∑ k ∈ insert a s, f k i) = fun i => f a i + ∑ k ∈ s, f k i :=
      funext fun i => Finset.sum_insert ha
    rw [h1, Finset.sum_insert ha, integral_add (hf a (Finset.mem_insert_self _ _))
      (integrable_finset_sum_E s fun k hk => hf k (Finset.mem_insert_of_mem hk)),
      ih fun k hk => hf k (Finset.mem_insert_of_mem hk)]

private theorem r7_band_packet_sieve_core {N : ℕ} [NeZero N] {Ω : Type} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω]
    {μd μc ν : Measure Ω} {u : Ω → ℝ} {B : Ω → ℕ → ℂ} {ε : ℤ} {j : ℕ}
    (hdisc : discreteBand N j B μd) (hcut : μc ≤ ν)
    (hb : ∀ᵐ i ∂μc, |u i| ≤ 4 * (2 : ℝ) ^ (2 * j))
    (hsyn : R7Synthesis N ε ν u B)
    {N_max : ℕ} (hNmax : 1 ≤ N_max) {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N_max) (c : ℕ → ℂ) :
    MemLp (packet B S c 0) 2 (μd + μc) ∧
    (∫ i, ‖packet B S c 0 i‖ ^ 2 ∂(μd + μc)) ≤
      bfiDiConst * ((Nat.log 2 N_max + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (5 * j) *
        (1 + (N_max : ℝ) / (N : ℝ)) ^ 2 * coeffSq S c := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hε0 : ε ≠ 0 := by intro h; have := hsyn.sign; simp [h] at this
  set M : ℝ := 1 + (N_max : ℝ) / (N : ℝ)
  have hM1 : 1 ≤ M := by unfold M; linarith [div_nonneg (Nat.cast_nonneg N_max) hNpos.le]
  set X : ℝ := M * (N : ℝ)
  have hNX : (N_max : ℝ) ≤ X := by
    unfold X M; rw [add_mul, one_mul, div_mul_cancel₀ _ hNpos.ne']; linarith
  have hss : spectralSieve (μd + μc) B (2 ^ j * (discreteCost M + continuousCore * (1 + M))) (2 ^ (2 * j)) N X := by
    rw [mul_add]
    exact (hdisc.sieve hM1 le_rfl).add ((hsyn.analysis.cut hcut).sieve hε0 hb hM1 le_rfl)
  set L : ℕ := Nat.log 2 N_max + 1
  let Sk (k : ℕ) : Finset ℕ := S.filter (fun n => (2 : ℝ) ^ k / 2 < (n : ℝ) ∧ (n : ℝ) ≤ (2 : ℝ) ^ k)
  have hdisj : Set.PairwiseDisjoint (Finset.range (L + 1) : Set ℕ) Sk := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro n hn1 hn2
    have h1 := (Finset.mem_filter.mp hn1).2
    have h2 := (Finset.mem_filter.mp hn2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (2 : ℝ) ^ k₁ ≤ (2 : ℝ) ^ k₂ / 2 := by
        have hk : k₁ + 1 ≤ k₂ := hlt
        have hp : (2 : ℝ) ^ (k₁ + 1) ≤ (2 : ℝ) ^ k₂ := pow_le_pow_right₀ (by norm_num) hk
        rw [pow_succ] at hp; linarith
      linarith
    · have hle : (2 : ℝ) ^ k₂ ≤ (2 : ℝ) ^ k₁ / 2 := by
        have hk : k₂ + 1 ≤ k₁ := hgt
        have hp : (2 : ℝ) ^ (k₂ + 1) ≤ (2 : ℝ) ^ k₁ := pow_le_pow_right₀ (by norm_num) hk
        rw [pow_succ] at hp; linarith
      linarith
  have hbi : (Finset.range (L + 1)).biUnion Sk = S := by
    ext n; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Sk]
    constructor
    · rintro ⟨_, _, hn, _⟩; exact hn
    · intro hn
      have hI := Finset.mem_Icc.mp (hS hn)
      have hn_pos : 0 < n := hI.1
      by_cases hn1 : n = 1
      · subst hn1
        refine ⟨0, by omega, hn, ?_, ?_⟩ <;> norm_num
      · set k : ℕ := Nat.log 2 (n - 1) + 1
        have hk_lt : k < L + 1 := by
          have : Nat.log 2 (n - 1) ≤ Nat.log 2 N_max := Nat.log_mono_right (by omega)
          omega
        have hlo : (2 : ℝ) ^ k / 2 < (n : ℝ) := by
          have h1 : 2 ^ Nat.log 2 (n - 1) ≤ n - 1 := Nat.pow_log_le_self 2 (by omega)
          have h2 : ((2 ^ Nat.log 2 (n - 1) : ℕ) : ℝ) < (n : ℝ) := by
            exact_mod_cast (show 2 ^ Nat.log 2 (n - 1) < n by omega)
          have h3 : (2 : ℝ) ^ k / 2 = ((2 ^ Nat.log 2 (n - 1) : ℕ) : ℝ) := by
            unfold k; push_cast; rw [pow_succ]; ring
          linarith
        have hhi : (n : ℝ) ≤ (2 : ℝ) ^ k := by
          have h1 : n - 1 < 2 ^ (Nat.log 2 (n - 1) + 1) := Nat.lt_pow_succ_log_self (by decide) (n - 1)
          have h2 : n ≤ 2 ^ k := by unfold k; omega
          exact_mod_cast h2
        exact ⟨k, hk_lt, hn, hlo, hhi⟩
  have hcost_le : discreteCost M + continuousCore * (1 + M) ≤ (bfiDiConst / 2) * M := by
    unfold discreteCost bfiDiConst
    have h1 : 1 + M ≤ 2 * M := by linarith
    have ho := ordinaryCore_pos
    have hc := continuousCore_pos
    have he : 0 ≤ probeCost (1 / 2) exceptionalMinimum := by unfold probeCost; have := exceptionalMinimum_pos; positivity
    nlinarith
  have hper_k (k : ℕ) (hk : k ∈ Finset.range (L + 1)) :
      MemLp (packet B (Sk k) c 0) 2 (μd + μc) ∧
      (∫ i, ‖packet B (Sk k) c 0 i‖ ^ 2 ∂(μd + μc)) ≤
        bfiDiConst * (2 : ℝ) ^ (5 * j) * M ^ 2 * coeffSq (Sk k) c := by
    have hbox : freqBox (Sk k) ((2 : ℝ) ^ k / 2) := by
      refine ⟨?_, fun n hn => ?_⟩
      · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        linarith
      · have hm := (Finset.mem_filter.mp hn).2
        exact ⟨hm.1, by linarith [hm.2]⟩
    obtain ⟨hmem, hle⟩ := hss ((2 : ℝ) ^ k / 2) (Sk k) hbox c
    refine ⟨hmem, ?_⟩
    have hJk_le : (2 : ℝ) ^ k / 2 ≤ X := by
      have hk_le : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rcases k with _ | k'
      · have : (1 : ℝ) ≤ (N_max : ℝ) := by exact_mod_cast hNmax
        linarith
      · have hk'_le : k' ≤ Nat.log 2 N_max := by omega
        have h1 : 2 ^ k' ≤ 2 ^ Nat.log 2 N_max := Nat.pow_le_pow_right (by decide) hk'_le
        have h2 : 2 ^ Nat.log 2 N_max ≤ N_max := Nat.pow_log_le_self 2 (by omega)
        have h3 : ((2 ^ k' : ℕ) : ℝ) ≤ (N_max : ℝ) := by exact_mod_cast h1.trans h2
        have h4 : (2 : ℝ) ^ (k' + 1) / 2 = ((2 ^ k' : ℕ) : ℝ) := by push_cast; rw [pow_succ]; ring
        linarith
    have hbd := hle (hJk_le.trans (le_max_right _ _))
    refine hbd.trans ?_
    have hJN_le : (2 : ℝ) ^ k / 2 / (N : ℝ) ≤ M := by
      rw [div_le_iff₀ hNpos]; exact hJk_le
    have hT_ge1 : (1 : ℝ) ≤ ((2 : ℝ) ^ (2 * j)) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
    have hbr : ((2 : ℝ) ^ (2 * j)) ^ 2 + (2 : ℝ) ^ k / 2 / (N : ℝ) ≤ 2 * ((2 : ℝ) ^ (2 * j)) ^ 2 * M := by
      nlinarith
    have hpow5 : (2 : ℝ) ^ j * ((2 : ℝ) ^ (2 * j)) ^ 2 = (2 : ℝ) ^ (5 * j) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have hcsq_nn : 0 ≤ coeffSq (Sk k) c := coeffSq_nonneg _ _
    have hcore_nn : 0 ≤ discreteCost M + continuousCore * (1 + M) := by
      have := discreteCost_pos hM1; have := continuousCore_pos; positivity
    have hdi_nn : 0 ≤ bfiDiConst := bfiDiConst_pos.le
    calc
      (2 : ℝ) ^ j * (discreteCost M + continuousCore * (1 + M)) *
          (((2 : ℝ) ^ (2 * j)) ^ 2 + (2 : ℝ) ^ k / 2 / (N : ℝ)) * coeffSq (Sk k) c
          ≤ (2 : ℝ) ^ j * ((bfiDiConst / 2) * M) * (2 * ((2 : ℝ) ^ (2 * j)) ^ 2 * M) * coeffSq (Sk k) c := by
            gcongr
      _ = bfiDiConst * ((2 : ℝ) ^ j * ((2 : ℝ) ^ (2 * j)) ^ 2) * M ^ 2 * coeffSq (Sk k) c := by ring
      _ = bfiDiConst * (2 : ℝ) ^ (5 * j) * M ^ 2 * coeffSq (Sk k) c := by rw [hpow5]
  have hpkt_eq : packet B S c 0 = fun i => ∑ k ∈ Finset.range (L + 1), packet B (Sk k) c 0 i := by
    funext i; unfold packet
    conv_lhs => rw [← hbi]
    rw [Finset.sum_biUnion hdisj]
  have hmem_sum : MemLp (packet B S c 0) 2 (μd + μc) := by
    rw [hpkt_eq]
    have haux : ∀ (F : Finset ℕ), (∀ k ∈ F, MemLp (packet B (Sk k) c 0) 2 (μd + μc)) →
        MemLp (fun i => ∑ k ∈ F, packet B (Sk k) c 0 i) 2 (μd + μc) := by
      intro F
      induction F using Finset.induction_on with
      | empty => intro _; simp
      | insert a F ha ih =>
        intro hF
        have h1 : (fun i => ∑ k ∈ insert a F, packet B (Sk k) c 0 i) =
            fun i => packet B (Sk a) c 0 i + ∑ k ∈ F, packet B (Sk k) c 0 i :=
          funext fun i => Finset.sum_insert ha
        rw [h1]
        exact (hF a (Finset.mem_insert_self _ _)).add (ih fun k hk => hF k (Finset.mem_insert_of_mem hk))
    exact haux _ fun k hk => (hper_k k hk).1
  refine ⟨hmem_sum, ?_⟩
  have hint_lhs : Integrable (fun i => ‖packet B S c 0 i‖ ^ 2) (μd + μc) :=
    (memLp_two_iff_integrable_sq_norm hmem_sum.aestronglyMeasurable).mp hmem_sum
  have hint_k (k : ℕ) (hk : k ∈ Finset.range (L + 1)) :
      Integrable (fun i => ‖packet B (Sk k) c 0 i‖ ^ 2) (μd + μc) :=
    (memLp_two_iff_integrable_sq_norm (hper_k k hk).1.aestronglyMeasurable).mp (hper_k k hk).1
  have hint_rhs : Integrable (fun i => ((L + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (L + 1), ‖packet B (Sk k) c 0 i‖ ^ 2) (μd + μc) :=
    (integrable_finset_sum_E _ hint_k).const_mul _
  have hpt (i : Ω) :
      ‖packet B S c 0 i‖ ^ 2 ≤ ((L + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (L + 1), ‖packet B (Sk k) c 0 i‖ ^ 2 := by
    rw [hpkt_eq]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (Finset.range (L + 1)) (fun k => packet B (Sk k) c 0 i)) 2
    have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.range (L + 1)) (f := fun k => ‖packet B (Sk k) c 0 i‖)
    rw [Finset.card_range] at h2
    exact h1.trans h2
  have hcsq_sum : (∑ k ∈ Finset.range (L + 1), coeffSq (Sk k) c) = coeffSq S c := by
    unfold coeffSq; rw [← Finset.sum_biUnion hdisj, hbi]
  have hL_eq : ((L + 1 : ℕ) : ℝ) = ((Nat.log 2 N_max + 2 : ℕ) : ℝ) := by unfold L; push_cast; ring
  calc
    (∫ i, ‖packet B S c 0 i‖ ^ 2 ∂(μd + μc))
        ≤ ∫ i, ((L + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (L + 1), ‖packet B (Sk k) c 0 i‖ ^ 2 ∂(μd + μc) :=
          integral_mono hint_lhs hint_rhs hpt
    _ = ((L + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (L + 1), ∫ i, ‖packet B (Sk k) c 0 i‖ ^ 2 ∂(μd + μc) := by
          rw [integral_const_mul, integral_finset_sum_E _ hint_k]
    _ ≤ ((L + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (L + 1), (bfiDiConst * (2 : ℝ) ^ (5 * j) * M ^ 2 * coeffSq (Sk k) c) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => (hper_k k hk).2) (Nat.cast_nonneg _)
    _ = bfiDiConst * ((L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (5 * j) * M ^ 2 * (∑ k ∈ Finset.range (L + 1), coeffSq (Sk k) c) := by
          rw [← Finset.mul_sum]; ring
    _ = bfiDiConst * ((Nat.log 2 N_max + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (5 * j) *
          (1 + (N_max : ℝ) / (N : ℝ)) ^ 2 * coeffSq S c := by rw [hcsq_sum, hL_eq]

/-- Universal single-level `L²` packet sieve on `P.B` for arbitrary `S ⊆ Icc 1 N_max`. -/
theorem r7_band_packet_sieve_left {r s : ℕ} [NeZero (r * s)] {ε : ℤ} {A : ℝ} {L : ℕ}
    (P : R7Resolution r s ε A L) (j : ℕ)
    {N_max : ℕ} (hNmax : 1 ≤ N_max) {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N_max) (c : ℕ → ℂ) :
    let _ := P.mΩ
    MemLp (packet P.B S c 0) 2 (P.μd j + P.μc j) ∧
    (∫ i, ‖packet P.B S c 0 i‖ ^ 2 ∂(P.μd j + P.μc j)) ≤
      bfiDiConst * ((Nat.log 2 N_max + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (5 * j) *
        (1 + (N_max : ℝ) / ((r * s : ℕ) : ℝ)) ^ 2 * coeffSq S c :=
  let _ := P.mΩ
  let _ := P.mS
  r7_band_packet_sieve_core (P.discL j) (P.cut j) (P.bands j) P.left hNmax hS c

/-- Universal single-level `L²` packet sieve on `P.B'` for arbitrary `S ⊆ Icc 1 N_max`. -/
theorem r7_band_packet_sieve_right {r s : ℕ} [NeZero (r * s)] {ε : ℤ} {A : ℝ} {L : ℕ}
    (P : R7Resolution r s ε A L) (j : ℕ)
    {N_max : ℕ} (hNmax : 1 ≤ N_max) {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N_max) (c : ℕ → ℂ) :
    let _ := P.mΩ
    MemLp (packet P.B' S c 0) 2 (P.μd j + P.μc j) ∧
    (∫ i, ‖packet P.B' S c 0 i‖ ^ 2 ∂(P.μd j + P.μc j)) ≤
      bfiDiConst * ((Nat.log 2 N_max + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (5 * j) *
        (1 + (N_max : ℝ) / ((r * s : ℕ) : ℝ)) ^ 2 * coeffSq S c :=
  let _ := P.mΩ
  let _ := P.mS
  r7_band_packet_sieve_core (P.discR j) (P.cut j) (P.bands j) P.right hNmax hS c

/-! ### 3. Hecke 3-term telescoping for `Odd f`, Right-side `2^v` shift, and `scale = 2` identity -/

/-- Pure real 3-term Chebyshev/Hecke cancellation identity isolating `A = 0` (`Odd f`). -/
theorem hecke_odd_cancel_sum (t : ℝ) (A B L : ℕ) (hAL : A < L) :
    (∑ k ∈ Finset.range L,
      ((if k ≤ A ∧ k ≤ B then heckePrimePower t (A + B - 2 * k) else 0) -
       t * (if k + 1 ≤ A ∧ k ≤ B then heckePrimePower t (A + B - 2 * k - 1) else 0) +
       (if k + 2 ≤ A ∧ k ≤ B then heckePrimePower t (A + B - 2 * k - 2) else 0))) =
    if A = 0 then heckePrimePower t B else 0 := by
  have hrec (n : ℕ) : heckePrimePower t (n + 2) - t * heckePrimePower t (n + 1) + heckePrimePower t n = 0 := by
    simp only [heckePrimePower]; ring
  rcases A with _ | A'
  · rw [ite_eq_left rfl, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; ring
    · intro h0; exfalso; exact h0 (Finset.mem_range.mpr hAL)
  · rw [ite_eq_right (Nat.succ_ne_zero A')]
    rcases A' with _ | A''
    · -- `A = 1`
      by_cases hB0 : B = 0
      · subst hB0
        rw [Finset.sum_eq_single 0]
        · simp [heckePrimePower]
        · intro k _ hk0
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; ring
        · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (by omega))
      · -- `A = 1, B ≥ 1`: only `k = 0` and `k = 1` survive!
        have h0m : 0 ∈ Finset.range L := Finset.mem_range.mpr (by omega)
        have h1m : 1 ∈ Finset.range L := Finset.mem_range.mpr (by omega)
        have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range L := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
          have hcond0 : (0 ≤ 1 ∧ 0 ≤ B) ∧ (0 + 1 ≤ 1 ∧ 0 ≤ B) ∧ ¬(0 + 2 ≤ 1 ∧ 0 ≤ B) := by omega
          have hcond1 : (1 ≤ 1 ∧ 1 ≤ B) ∧ ¬(1 + 1 ≤ 1 ∧ 1 ≤ B) ∧ ¬(1 + 2 ≤ 1 ∧ 1 ≤ B) := by omega
          rw [ite_eq_left hcond0.1, ite_eq_left hcond0.2.1, ite_eq_right hcond0.2.2,
              ite_eq_left hcond1.1, ite_eq_right hcond1.2.1, ite_eq_right hcond1.2.2]
          have h1 : 1 + B - 2 * 0 = (B - 1) + 2 := by omega
          have h2 : 1 + B - 2 * 0 - 1 = (B - 1) + 1 := by omega
          have h3 : 1 + B - 2 * 1 = B - 1 := by omega
          rw [h2, h1, h3]; linarith [hrec (B - 1)]
        · intro k _ hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; ring
    · -- `A = A'' + 2 ≥ 2`
      set A : ℕ := A'' + 2
      by_cases hB_lt : B < A - 1
      · -- Every `k` has either `k > B` (all 3 zero) or `k ≤ B < A - 1` (so `k + 2 ≤ A`, all 3 active and sum to 0!).
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hkB : k ≤ B
        · have h1 : k ≤ A ∧ k ≤ B := ⟨by omega, hkB⟩
          have h2 : k + 1 ≤ A ∧ k ≤ B := ⟨by omega, hkB⟩
          have h3 : k + 2 ≤ A ∧ k ≤ B := ⟨by omega, hkB⟩
          rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]
          have he1 : A + B - 2 * k = (A + B - 2 * k - 2) + 2 := by omega
          have he2 : A + B - 2 * k - 1 = (A + B - 2 * k - 2) + 1 := by omega
          rw [he2, he1]; exact hrec (A + B - 2 * k - 2)
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; ring
      · by_cases hB_eq : B = A - 1
        · -- `k < A - 1`: all 3 active (sum 0); `k = A - 1`: `U_1 - t U_0 = 0`; `k > A - 1`: all 0!
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hklt : k < A - 1
          · have h1 : k ≤ A ∧ k ≤ B := ⟨by omega, by omega⟩
            have h2 : k + 1 ≤ A ∧ k ≤ B := ⟨by omega, by omega⟩
            have h3 : k + 2 ≤ A ∧ k ≤ B := ⟨by omega, by omega⟩
            rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]
            have he1 : A + B - 2 * k = (A + B - 2 * k - 2) + 2 := by omega
            have he2 : A + B - 2 * k - 1 = (A + B - 2 * k - 2) + 1 := by omega
            rw [he2, he1]; exact hrec (A + B - 2 * k - 2)
          · by_cases hkeq : k = A - 1
            · subst hkeq
              have h1 : A - 1 ≤ A ∧ A - 1 ≤ B := by omega
              have h2 : A - 1 + 1 ≤ A ∧ A - 1 ≤ B := by omega
              have h3 : ¬(A - 1 + 2 ≤ A ∧ A - 1 ≤ B) := by omega
              rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right h3]
              have he1 : A + B - 2 * (A - 1) = 1 := by omega
              have he2 : A + B - 2 * (A - 1) - 1 = 0 := by omega
              rw [he2, he1]; simp [heckePrimePower]
            · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; ring
        · -- `B ≥ A`: only `k = A - 1` and `k = A` do not vanish individually, and their sum is `0`!
          have hBA : A ≤ B := by omega
          have hsub : ({A - 1, A} : Finset ℕ) ⊆ Finset.range L := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_pair (by omega : A - 1 ≠ A)]
            have ha1 : (A - 1 ≤ A ∧ A - 1 ≤ B) ∧ (A - 1 + 1 ≤ A ∧ A - 1 ≤ B) ∧ ¬(A - 1 + 2 ≤ A ∧ A - 1 ≤ B) := by omega
            have ha2 : (A ≤ A ∧ A ≤ B) ∧ ¬(A + 1 ≤ A ∧ A ≤ B) ∧ ¬(A + 2 ≤ A ∧ A ≤ B) := by omega
            rw [ite_eq_left ha1.1, ite_eq_left ha1.2.1, ite_eq_right ha1.2.2,
                ite_eq_left ha2.1, ite_eq_right ha2.2.1, ite_eq_right ha2.2.2]
            have he1 : A + B - 2 * (A - 1) = (B - A) + 2 := by omega
            have he2 : A + B - 2 * (A - 1) - 1 = (B - A) + 1 := by omega
            have he3 : A + B - 2 * A = B - A := by omega
            rw [he2, he1, he3]; linarith [hrec (B - A)]
          · intro k _ hnot
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            by_cases hklt : k < A - 1
            · have h1 : k ≤ A ∧ k ≤ B := ⟨by omega, by omega⟩
              have h2 : k + 1 ≤ A ∧ k ≤ B := ⟨by omega, by omega⟩
              have h3 : k + 2 ≤ A ∧ k ≤ B := ⟨by omega, by omega⟩
              rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]
              have he1 : A + B - 2 * k = (A + B - 2 * k - 2) + 2 := by omega
              have he2 : A + B - 2 * k - 1 = (A + B - 2 * k - 2) + 1 := by omega
              rw [he2, he1]; exact hrec (A + B - 2 * k - 2)
            · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; ring

/-- Rescaled smooth bump on `[max 1 (F / 2^k) / 2, 2 * max 1 (F / 2^k)]` matching `Φ (2^k * f)`
at EVERY integer `f ≥ 1` (handles `F / 2^k < 1` via `unitBump1`). -/
def rescaledBump (Φ : ℝ → ℂ) (F : ℝ) (k : ℕ) (x : ℝ) : ℂ :=
  if 1 ≤ F / (2 : ℝ) ^ k then Φ ((2 : ℝ) ^ k * x) else Φ ((2 : ℝ) ^ k) * unitBump1 x

theorem rescaledBump_apply_nat {Φ : ℝ → ℂ} {F : ℝ}
    (hΦ_supp : ∀ x ∉ Set.Icc (F / 2) (2 * F), Φ x = 0)
    (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    rescaledBump Φ F k (n : ℝ) = Φ ((2 : ℝ) ^ k * (n : ℝ)) := by
  unfold rescaledBump
  split_ifs with hge
  · rfl
  · push Not at hge
    have hp : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hlt : F < (2 : ℝ) ^ k := (div_lt_one hp).mp hge
    rcases eq_or_lt_of_le hn with rfl | hgt
    · rw [Nat.cast_one, mul_one, unitBump1_apply_one, mul_one]
    · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt
      have hnot1 : (n : ℝ) ∉ Set.Icc (1 / 2 : ℝ) (3 / 2) := fun h => by linarith [h.2]
      have hnot2 : (2 : ℝ) ^ k * (n : ℝ) ∉ Set.Icc (F / 2) (2 * F) := fun h => by nlinarith [h.2]
      rw [unitBump1_eq_zero_of_not_mem hnot1, mul_zero, hΦ_supp _ hnot2]

theorem rescaledBump_C4_props {Φ : ℝ → ℂ} {F KΦ C_ub : ℝ}
    (hF : 1 ≤ F) (hKΦ : 0 ≤ KΦ) (hCub1 : 1 ≤ C_ub)
    (hCub : ∀ j ≤ 4, ∀ x, ‖iteratedDeriv j unitBump1 x‖ ≤ C_ub)
    (hΦ : ContDiff ℝ 4 Φ)
    (hΦ_supp : ∀ x ∉ Set.Icc (F / 2) (2 * F), Φ x = 0)
    (hΦ_deriv : ∀ j ≤ 4, ∀ x, ‖iteratedDeriv j Φ x‖ ≤ KΦ * F ^ (-(j : ℤ)))
    (k : ℕ) :
    let F' : ℝ := max 1 (F / (2 : ℝ) ^ k)
    1 ≤ F' ∧ F' ≤ F ∧
    ContDiff ℝ 4 (rescaledBump Φ F k) ∧
    (∀ x ∉ Set.Icc (F' / 2) (2 * F'), rescaledBump Φ F k x = 0) ∧
    ∀ j ≤ 4, ∀ x, ‖iteratedDeriv j (rescaledBump Φ F k) x‖ ≤ (C_ub * KΦ) * F' ^ (-(j : ℤ)) := by
  intro F'
  have hp : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hp1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hF'_ge : 1 ≤ F' := le_max_left _ _
  have hF'_le : F' ≤ F := max_le hF (div_le_self (by linarith) hp1)
  refine ⟨hF'_ge, hF'_le, ?_, ?_, ?_⟩
  · unfold rescaledBump
    split_ifs
    · exact hΦ.comp (contDiff_const.mul contDiff_id)
    · exact contDiff_const.mul (unitBump1_contDiff.of_le (by simp))
  · intro x hx
    unfold rescaledBump
    split_ifs with hge
    · have hF'_eq : F' = F / (2 : ℝ) ^ k := max_eq_right hge
      rw [hF'_eq] at hx
      refine hΦ_supp _ fun hm => hx ?_
      refine ⟨?_, ?_⟩
      · have h1 : F / (2 : ℝ) ^ k / 2 = F / 2 / (2 : ℝ) ^ k := by ring
        rw [h1, div_le_iff₀ hp]; linarith [hm.1]
      · have h2 : 2 * (F / (2 : ℝ) ^ k) = 2 * F / (2 : ℝ) ^ k := by ring
        rw [h2, le_div_iff₀ hp]; linarith [hm.2]
    · have hF'_eq : F' = 1 := max_eq_left (le_of_not_ge hge)
      rw [hF'_eq] at hx
      have hnot : x ∉ Set.Icc (1 / 2 : ℝ) (3 / 2) := fun hm => hx ⟨hm.1, by linarith [hm.2]⟩
      rw [unitBump1_eq_zero_of_not_mem hnot, mul_zero]
  · intro j hj x
    unfold rescaledBump
    split_ifs with hge
    · have hF'_eq : F' = F / (2 : ℝ) ^ k := max_eq_right hge
      rw [iteratedDeriv_comp_const_mul_C (f := Φ) (hΦ.of_le (Nat.cast_le.mpr hj)) ((2 : ℝ) ^ k) x,
        norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
      have hbd := hΦ_deriv j hj ((2 : ℝ) ^ k * x)
      have hpow : ((2 : ℝ) ^ k) ^ j * F ^ (-(j : ℤ)) = F' ^ (-(j : ℤ)) := by
        rw [hF'_eq, div_zpow, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, div_inv_eq_mul, mul_comm]
      calc ((2 : ℝ) ^ k) ^ j * ‖iteratedDeriv j Φ ((2 : ℝ) ^ k * x)‖
          ≤ ((2 : ℝ) ^ k) ^ j * (KΦ * F ^ (-(j : ℤ))) := mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = KΦ * (((2 : ℝ) ^ k) ^ j * F ^ (-(j : ℤ))) := by ring
        _ = KΦ * F' ^ (-(j : ℤ)) := by rw [hpow]
        _ ≤ (C_ub * KΦ) * F' ^ (-(j : ℤ)) := by
            have : KΦ ≤ C_ub * KΦ := le_mul_of_one_le_left hKΦ hCub1
            exact mul_le_mul_of_nonneg_right this (by positivity)
    · have hF'_eq : F' = 1 := max_eq_left (le_of_not_ge hge)
      rw [hF'_eq, one_zpow, mul_one, iteratedDeriv_const_mul_field, norm_mul]
      have h0 : ‖Φ ((2 : ℝ) ^ k)‖ ≤ KΦ := by simpa [iteratedDeriv_zero] using hΦ_deriv 0 (by decide) ((2 : ℝ) ^ k)
      calc ‖Φ ((2 : ℝ) ^ k)‖ * ‖iteratedDeriv j unitBump1 x‖
          ≤ KΦ * C_ub := mul_le_mul h0 (hCub j hj x) (norm_nonneg _) hKΦ
        _ = C_ub * KΦ := by ring

/-- Exact 3-term Hecke telescoping identity expressing an odd-`f` smooth bilinear packet
`∑_{f odd} ∑_m Φ(f) W(m) B_i(d_s * f * m)` as a `range L` sum of 3 standard `prodCoeff` packets! -/
theorem hecke_odd_prod_eq {Ω : Type} {B : Ω → ℕ → ℂ} {t : Ω → ℝ}
    (hB : onRay B t) {d_s : ℕ} (hd_odd : Odd d_s) {F M : ℝ} (hF : 1 ≤ F) (hM : 1 ≤ M)
    {Φ W : ℝ → ℂ}
    (hΦ_supp : ∀ x ∉ Set.Icc (F / 2) (2 * F), Φ x = 0)
    (hW_supp : ∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0)
    {L : ℕ} (hL : 2 * F < (2 : ℝ) ^ L) (i : Ω) :
    (∑ f ∈ (Finset.Icc 1 ⌊2 * F⌋₊).filter Odd, ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊,
      Φ (f : ℝ) * W (m : ℝ) * B i (d_s * f * m)) =
    ∑ k ∈ Finset.range L,
      let F0 := max 1 (F / (2 : ℝ) ^ k)
      let F1 := max 1 (F / (2 : ℝ) ^ (k + 1))
      let F2 := max 1 (F / (2 : ℝ) ^ (k + 2))
      let M0 := max 1 (M / (2 : ℝ) ^ k)
      (∑ n ∈ Finset.Icc 1 ⌊4 * (d_s : ℝ) * F0 * M0⌋₊,
          prodCoeff d_s (rescaledBump Φ F k) (rescaledBump W M k) F0 M0 n * B i n) -
      (t i : ℂ) * (∑ n ∈ Finset.Icc 1 ⌊4 * (d_s : ℝ) * F1 * M0⌋₊,
          prodCoeff d_s (rescaledBump Φ F (k + 1)) (rescaledBump W M k) F1 M0 n * B i n) +
      (∑ n ∈ Finset.Icc 1 ⌊4 * (d_s : ℝ) * F2 * M0⌋₊,
          prodCoeff d_s (rescaledBump Φ F (k + 2)) (rescaledBump W M k) F2 M0 n * B i n) := by
  have hd_pos : 0 < d_s := hd_odd.pos
  -- Step 1: Unfold each `prodCoeff` packet to a double `(f, m)` sum with divisibility `2^a ∣ f` and `2^b ∣ m`.
  have hunfold (a b : ℕ) :
      let Fa := max 1 (F / (2 : ℝ) ^ a)
      let Mb := max 1 (M / (2 : ℝ) ^ b)
      (∑ n ∈ Finset.Icc 1 ⌊4 * (d_s : ℝ) * Fa * Mb⌋₊,
          prodCoeff d_s (rescaledBump Φ F a) (rescaledBump W M b) Fa Mb n * B i n) =
      ∑ f ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊,
        if 2 ^ a ∣ f ∧ 2 ^ b ∣ m then
          Φ (f : ℝ) * W (m : ℝ) * B i (d_s * (f / 2 ^ a) * (m / 2 ^ b))
        else 0 := by
    intro Fa Mb
    have hFa1 : 1 ≤ Fa := le_max_left _ _
    have hMb1 : 1 ≤ Mb := le_max_left _ _
    have h1 :
        (∑ n ∈ Finset.Icc 1 ⌊4 * (d_s : ℝ) * Fa * Mb⌋₊,
          prodCoeff d_s (rescaledBump Φ F a) (rescaledBump W M b) Fa Mb n * B i n) =
        ∑ f' ∈ Finset.Icc 1 ⌊2 * Fa⌋₊, ∑ m' ∈ Finset.Icc 1 ⌊2 * Mb⌋₊,
          rescaledBump Φ F a (f' : ℝ) * rescaledBump W M b (m' : ℝ) * B i (d_s * f' * m') := by
      unfold prodCoeff
      simp_rw [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f' hf' => ?_
      have hf'1 : 1 ≤ f' := (Finset.mem_Icc.mp hf').1
      have hf'2 : f' ≤ ⌊2 * Fa⌋₊ := (Finset.mem_Icc.mp hf').2
      have hdf'_pos : 0 < d_s * f' := Nat.mul_pos hd_pos hf'1
      let φ (m' : ℕ) : ℕ := d_s * f' * m'
      have hinj : Set.InjOn φ (Finset.Icc 1 ⌊2 * Mb⌋₊ : Set ℕ) := fun x _ y _ hxy =>
        Nat.eq_of_mul_eq_mul_left hdf'_pos hxy
      rw [← Finset.sum_filter]
      have himg : ((Finset.Icc 1 ⌊2 * Mb⌋₊).image φ) ⊆ (Finset.Icc 1 ⌊4 * (d_s : ℝ) * Fa * Mb⌋₊).filter (fun n => d_s * f' ∣ n) := by
        intro n hn; obtain ⟨m', hm', rfl⟩ := Finset.mem_image.mp hn
        have hm'1 := (Finset.mem_Icc.mp hm').1
        have hm'2 := (Finset.mem_Icc.mp hm').2
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hdf'_pos hm'1, Nat.le_floor ?_⟩, dvd_mul_right _ _⟩
        have hfR : (f' : ℝ) ≤ 2 * Fa := (Nat.cast_le.mpr hf'2).trans (Nat.floor_le (by linarith))
        have hmR : (m' : ℝ) ≤ 2 * Mb := (Nat.cast_le.mpr hm'2).trans (Nat.floor_le (by linarith))
        dsimp only [φ]; push_cast
        calc (d_s : ℝ) * (f' : ℝ) * (m' : ℝ) ≤ (d_s : ℝ) * (2 * Fa) * (2 * Mb) := by gcongr
          _ = 4 * (d_s : ℝ) * Fa * Mb := by ring
      symm
      calc
        (∑ m' ∈ Finset.Icc 1 ⌊2 * Mb⌋₊, rescaledBump Φ F a (f' : ℝ) * rescaledBump W M b (m' : ℝ) * B i (d_s * f' * m'))
            = ∑ n ∈ (Finset.Icc 1 ⌊2 * Mb⌋₊).image φ,
                rescaledBump Φ F a (f' : ℝ) * rescaledBump W M b ((n / (d_s * f') : ℕ) : ℝ) * B i n := by
              rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
              refine Finset.sum_congr rfl fun m' _ => ?_
              simp only [φ, Nat.mul_div_cancel_left _ hdf'_pos]
        _ = ∑ n ∈ (Finset.Icc 1 ⌊4 * (d_s : ℝ) * Fa * Mb⌋₊).filter (fun n => d_s * f' ∣ n),
              rescaledBump Φ F a (f' : ℝ) * rescaledBump W M b ((n / (d_s * f') : ℕ) : ℝ) * B i n := by
            refine Finset.sum_subset himg fun n hn hnot => ?_
            have hnf := Finset.mem_filter.mp hn
            set m' : ℕ := n / (d_s * f')
            have hnm : d_s * f' * m' = n := Nat.mul_div_cancel' hnf.2
            have hm'1 : 1 ≤ m' := Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hnf.1).1 hnf.2) hdf'_pos
            have hm'_gt : ⌊2 * Mb⌋₊ < m' := by
              by_contra hle; push Not at hle
              exact hnot (Finset.mem_image.mpr ⟨m', Finset.mem_Icc.mpr ⟨hm'1, hle⟩, hnm⟩)
            have hm'R : 2 * Mb < (m' : ℝ) := (Nat.lt_floor_add_one (2 * Mb)).trans_le (by exact_mod_cast hm'_gt)
            have hW0 : rescaledBump W M b (m' : ℝ) = 0 := by
              rw [rescaledBump_apply_nat hW_supp b hm'1]
              refine hW_supp _ fun hm => ?_
              have hle_b : M / (2 : ℝ) ^ b ≤ Mb := le_max_right _ _
              have hp : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
              have h2M : 2 * M < (2 : ℝ) ^ b * (m' : ℝ) := by
                have h1 : 2 * (M / (2 : ℝ) ^ b) < (m' : ℝ) := lt_of_le_of_lt (by linarith) hm'R
                have h2 := mul_lt_mul_of_pos_left h1 hp
                have h3 : (2 : ℝ) ^ b * (2 * (M / (2 : ℝ) ^ b)) = 2 * M := by field_simp [hp.ne']
                linarith
              linarith [hm.2]
            rw [hW0, mul_zero, zero_mul]
    rw [h1]
    -- Reindex `(f', m') ↦ (2^a * f', 2^b * m')`!
    have h2 :
        (∑ f' ∈ Finset.Icc 1 ⌊2 * Fa⌋₊, ∑ m' ∈ Finset.Icc 1 ⌊2 * Mb⌋₊,
          rescaledBump Φ F a (f' : ℝ) * rescaledBump W M b (m' : ℝ) * B i (d_s * f' * m')) =
        ∑ f ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊,
          if 2 ^ a ∣ f ∧ 2 ^ b ∣ m then Φ (f : ℝ) * W (m : ℝ) * B i (d_s * (f / 2 ^ a) * (m / 2 ^ b)) else 0 := by
      have ha_pos : 0 < 2 ^ a := by positivity
      have hb_pos : 0 < 2 ^ b := by positivity
      have hterm_eq : ∀ f' ∈ Finset.Icc 1 ⌊2 * Fa⌋₊, ∀ m' ∈ Finset.Icc 1 ⌊2 * Mb⌋₊,
          rescaledBump Φ F a (f' : ℝ) * rescaledBump W M b (m' : ℝ) * B i (d_s * f' * m') =
          Φ (((2 ^ a * f' : ℕ) : ℝ)) * W (((2 ^ b * m' : ℕ) : ℝ)) * B i (d_s * f' * m') := by
        intro f' hf' m' hm'
        rw [rescaledBump_apply_nat hΦ_supp a (Finset.mem_Icc.mp hf').1,
            rescaledBump_apply_nat hW_supp b (Finset.mem_Icc.mp hm').1]
        push_cast; rfl
      rw [Finset.sum_congr rfl fun f' hf' => Finset.sum_congr rfl fun m' hm' => hterm_eq f' hf' m' hm']
      rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_filter]
      let ψ (p : ℕ × ℕ) : ℕ × ℕ := (2 ^ a * p.1, 2 ^ b * p.2)
      have hsum_img :
          (∑ p ∈ Finset.Icc 1 ⌊2 * Fa⌋₊ ×ˢ Finset.Icc 1 ⌊2 * Mb⌋₊,
              Φ (((2 ^ a * p.1 : ℕ) : ℝ)) * W (((2 ^ b * p.2 : ℕ) : ℝ)) * B i (d_s * p.1 * p.2)) =
          ∑ q ∈ (Finset.Icc 1 ⌊2 * Fa⌋₊ ×ˢ Finset.Icc 1 ⌊2 * Mb⌋₊).image ψ,
              Φ (q.1 : ℝ) * W (q.2 : ℝ) * B i (d_s * (q.1 / 2 ^ a) * (q.2 / 2 ^ b)) := by
        rw [Finset.sum_image (fun p _ q _ hpq => by
          obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hpq; dsimp only [ψ] at h1 h2
          exact Prod.ext (Nat.eq_of_mul_eq_mul_left ha_pos h1) (Nat.eq_of_mul_eq_mul_left hb_pos h2))]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [ψ, Nat.mul_div_cancel_left _ ha_pos, Nat.mul_div_cancel_left _ hb_pos]
      rw [hsum_img]
      set S1 := (Finset.Icc 1 ⌊2 * Fa⌋₊ ×ˢ Finset.Icc 1 ⌊2 * Mb⌋₊).image ψ
      set S2 := (Finset.Icc 1 ⌊2 * F⌋₊ ×ˢ Finset.Icc 1 ⌊2 * M⌋₊).filter (fun q => 2 ^ a ∣ q.1 ∧ 2 ^ b ∣ q.2)
      let G (q : ℕ × ℕ) : ℂ := Φ (q.1 : ℝ) * W (q.2 : ℝ) * B i (d_s * (q.1 / 2 ^ a) * (q.2 / 2 ^ b))
      change ∑ q ∈ S1, G q = ∑ q ∈ S2, G q
      have hzero_out (q : ℕ × ℕ) (hq : q ∈ S1 \ S2 ∪ S2 \ S1) : G q = 0 := by
        rcases Finset.mem_union.mp hq with h12 | h21
        · obtain ⟨h1m, h2n⟩ := Finset.mem_sdiff.mp h12
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h1m
          have hp1 := Finset.mem_Icc.mp (Finset.mem_product.mp hp).1
          have hp2 := Finset.mem_Icc.mp (Finset.mem_product.mp hp).2
          have hnotI : ¬(2 ^ a * p.1 ≤ ⌊2 * F⌋₊ ∧ 2 ^ b * p.2 ≤ ⌊2 * M⌋₊) := by
            intro hle; apply h2n
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos ha_pos hp1.1, hle.1⟩,
               Finset.mem_Icc.mpr ⟨Nat.mul_pos hb_pos hp2.1, hle.2⟩⟩,
              dvd_mul_right _ _, dvd_mul_right _ _⟩
          push Not at hnotI
          by_cases hf_le : 2 ^ a * p.1 ≤ ⌊2 * F⌋₊
          · have hm_gt : ⌊2 * M⌋₊ < 2 ^ b * p.2 := hnotI hf_le
            have hmR : 2 * M < ((2 ^ b * p.2 : ℕ) : ℝ) := (Nat.lt_floor_add_one (2 * M)).trans_le (by exact_mod_cast hm_gt)
            dsimp only [G, ψ]; rw [hW_supp _ fun hm => by linarith [hm.2], mul_zero, zero_mul]
          · have hf_gt : ⌊2 * F⌋₊ < 2 ^ a * p.1 := by omega
            have hfR : 2 * F < ((2 ^ a * p.1 : ℕ) : ℝ) := (Nat.lt_floor_add_one (2 * F)).trans_le (by exact_mod_cast hf_gt)
            dsimp only [G, ψ]; rw [hΦ_supp _ fun hf => by linarith [hf.2], zero_mul, zero_mul]
        · obtain ⟨h2m, h1n⟩ := Finset.mem_sdiff.mp h21
          obtain ⟨hqI, hd1, hd2⟩ := Finset.mem_filter.mp h2m
          have hq1 := Finset.mem_Icc.mp (Finset.mem_product.mp hqI).1
          have hq2 := Finset.mem_Icc.mp (Finset.mem_product.mp hqI).2
          exfalso; apply h1n
          refine Finset.mem_image.mpr ⟨(q.1 / 2 ^ a, q.2 / 2 ^ b), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
          · refine Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hq1.1 hd1) ha_pos, Nat.le_floor ?_⟩
            have hleF : (q.1 : ℝ) ≤ 2 * F := (Nat.cast_le.mpr hq1.2).trans (Nat.floor_le (by linarith))
            have hdiv : ((q.1 / 2 ^ a : ℕ) : ℝ) = (q.1 : ℝ) / (2 : ℝ) ^ a := by
              have := Nat.mul_div_cancel' hd1
              have hR : (2 : ℝ) ^ a * ((q.1 / 2 ^ a : ℕ) : ℝ) = (q.1 : ℝ) := by exact_mod_cast this
              rw [eq_div_iff (by positivity)]; linarith
            rw [hdiv]
            have : (q.1 : ℝ) / (2 : ℝ) ^ a ≤ 2 * (F / (2 : ℝ) ^ a) := by
              rw [show 2 * (F / (2 : ℝ) ^ a) = (2 * F) / (2 : ℝ) ^ a by ring]
              exact div_le_div_of_nonneg_right hleF (by positivity)
            exact this.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
          · refine Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hq2.1 hd2) hb_pos, Nat.le_floor ?_⟩
            have hleM : (q.2 : ℝ) ≤ 2 * M := (Nat.cast_le.mpr hq2.2).trans (Nat.floor_le (by linarith))
            have hdiv : ((q.2 / 2 ^ b : ℕ) : ℝ) = (q.2 : ℝ) / (2 : ℝ) ^ b := by
              have := Nat.mul_div_cancel' hd2
              have hR : (2 : ℝ) ^ b * ((q.2 / 2 ^ b : ℕ) : ℝ) = (q.2 : ℝ) := by exact_mod_cast this
              rw [eq_div_iff (by positivity)]; linarith
            rw [hdiv]
            have : (q.2 : ℝ) / (2 : ℝ) ^ b ≤ 2 * (M / (2 : ℝ) ^ b) := by
              rw [show 2 * (M / (2 : ℝ) ^ b) = (2 * M) / (2 : ℝ) ^ b by ring]
              exact div_le_div_of_nonneg_right hleM (by positivity)
            exact this.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
          · exact Prod.ext (Nat.mul_div_cancel' hd1) (Nat.mul_div_cancel' hd2)
      have h1 : ∑ q ∈ S1, G q = ∑ q ∈ S1 ∪ S2, G q :=
        Finset.sum_subset Finset.subset_union_left fun q hq hnot =>
          hzero_out q (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hq).resolve_left hnot, hnot⟩))
      have h2 : ∑ q ∈ S2, G q = ∑ q ∈ S1 ∪ S2, G q :=
        Finset.sum_subset Finset.subset_union_right fun q hq hnot =>
          hzero_out q (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hq).resolve_right hnot, hnot⟩))
      rw [h1, h2]
    exact h2
  -- Step 2: Substitute `hunfold` into RHS, swap `∑ k` inside `(f, m)`, and apply `hecke_odd_cancel_sum`!
  have hrhs_eq :
      (∑ k ∈ Finset.range L,
        let F0 := max 1 (F / (2 : ℝ) ^ k)
        let F1 := max 1 (F / (2 : ℝ) ^ (k + 1))
        let F2 := max 1 (F / (2 : ℝ) ^ (k + 2))
        let M0 := max 1 (M / (2 : ℝ) ^ k)
        (∑ n ∈ Finset.Icc 1 ⌊4 * (d_s : ℝ) * F0 * M0⌋₊,
            prodCoeff d_s (rescaledBump Φ F k) (rescaledBump W M k) F0 M0 n * B i n) -
        (t i : ℂ) * (∑ n ∈ Finset.Icc 1 ⌊4 * (d_s : ℝ) * F1 * M0⌋₊,
            prodCoeff d_s (rescaledBump Φ F (k + 1)) (rescaledBump W M k) F1 M0 n * B i n) +
        (∑ n ∈ Finset.Icc 1 ⌊4 * (d_s : ℝ) * F2 * M0⌋₊,
            prodCoeff d_s (rescaledBump Φ F (k + 2)) (rescaledBump W M k) F2 M0 n * B i n)) =
      ∑ f ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊,
        ∑ k ∈ Finset.range L,
          ((if 2 ^ k ∣ f ∧ 2 ^ k ∣ m then Φ (f : ℝ) * W (m : ℝ) * B i (d_s * (f / 2 ^ k) * (m / 2 ^ k)) else 0) -
           (t i : ℂ) * (if 2 ^ (k + 1) ∣ f ∧ 2 ^ k ∣ m then
              Φ (f : ℝ) * W (m : ℝ) * B i (d_s * (f / 2 ^ (k + 1)) * (m / 2 ^ k)) else 0) +
           (if 2 ^ (k + 2) ∣ f ∧ 2 ^ k ∣ m then
              Φ (f : ℝ) * W (m : ℝ) * B i (d_s * (f / 2 ^ (k + 2)) * (m / 2 ^ k)) else 0)) := by
    have hinner (k : ℕ) :
        let F0 := max 1 (F / (2 : ℝ) ^ k)
        let F1 := max 1 (F / (2 : ℝ) ^ (k + 1))
        let F2 := max 1 (F / (2 : ℝ) ^ (k + 2))
        let M0 := max 1 (M / (2 : ℝ) ^ k)
        (∑ n ∈ Finset.Icc 1 ⌊4 * (d_s : ℝ) * F0 * M0⌋₊,
            prodCoeff d_s (rescaledBump Φ F k) (rescaledBump W M k) F0 M0 n * B i n) -
        (t i : ℂ) * (∑ n ∈ Finset.Icc 1 ⌊4 * (d_s : ℝ) * F1 * M0⌋₊,
            prodCoeff d_s (rescaledBump Φ F (k + 1)) (rescaledBump W M k) F1 M0 n * B i n) +
        (∑ n ∈ Finset.Icc 1 ⌊4 * (d_s : ℝ) * F2 * M0⌋₊,
            prodCoeff d_s (rescaledBump Φ F (k + 2)) (rescaledBump W M k) F2 M0 n * B i n) =
        ∑ f ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊,
          ((if 2 ^ k ∣ f ∧ 2 ^ k ∣ m then Φ (f : ℝ) * W (m : ℝ) * B i (d_s * (f / 2 ^ k) * (m / 2 ^ k)) else 0) -
           (t i : ℂ) * (if 2 ^ (k + 1) ∣ f ∧ 2 ^ k ∣ m then
              Φ (f : ℝ) * W (m : ℝ) * B i (d_s * (f / 2 ^ (k + 1)) * (m / 2 ^ k)) else 0) +
           (if 2 ^ (k + 2) ∣ f ∧ 2 ^ k ∣ m then
              Φ (f : ℝ) * W (m : ℝ) * B i (d_s * (f / 2 ^ (k + 2)) * (m / 2 ^ k)) else 0)) := by
      dsimp only
      rw [hunfold k k, hunfold (k + 1) k, hunfold (k + 2) k]
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hrhs_eq, Finset.sum_filter]
  refine Finset.sum_congr rfl fun f hf => ?_
  have hf_pos : 0 < f := (Finset.mem_Icc.mp hf).1
  have hf_le : f ≤ ⌊2 * F⌋₊ := (Finset.mem_Icc.mp hf).2
  obtain ⟨A, f₀, hf₀_odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hf_pos.ne'
  have hAL : A < L := by
    have h1 : (2 : ℝ) ^ A ≤ ((2 ^ A * f₀ : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_right (2 ^ A) hf₀_odd.pos
    have h2 : ((2 ^ A * f₀ : ℕ) : ℝ) ≤ 2 * F := (Nat.cast_le.mpr hf_le).trans (Nat.floor_le (by linarith))
    have h3 : (2 : ℝ) ^ A < (2 : ℝ) ^ L := lt_of_le_of_lt (h1.trans h2) hL
    have h4 : 2 ^ A < 2 ^ L := by exact_mod_cast h3
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h4
  have hodd_iff : Odd (2 ^ A * f₀) ↔ A = 0 := by
    constructor
    · intro ho
      rcases A with _ | A'
      · rfl
      · exfalso; rw [pow_succ'] at ho
        exact ho.not_two_dvd_nat (dvd_mul_of_dvd_left (dvd_mul_right 2 (2 ^ A')) f₀)
    · rintro rfl; simpa using hf₀_odd
  by_cases hA0 : A = 0
  · rw [ite_eq_left (hodd_iff.mpr hA0)]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_pos : 0 < m := (Finset.mem_Icc.mp hm).1
    obtain ⟨B_exp, m₀, hm₀_odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm_pos.ne'
    subst hA0
    have hodd_tot : Odd (d_s * f₀ * m₀) := (hd_odd.mul hf₀_odd).mul hm₀_odd
    have hcancel := hecke_odd_cancel_sum (t i) 0 B_exp L hAL
    rw [ite_eq_left rfl] at hcancel
    have h_eq_term (k : ℕ) :
        ((if 2 ^ k ∣ 2 ^ 0 * f₀ ∧ 2 ^ k ∣ 2 ^ B_exp * m₀ then
            Φ (((2 ^ 0 * f₀ : ℕ) : ℝ)) * W (((2 ^ B_exp * m₀ : ℕ) : ℝ)) *
              B i (d_s * (2 ^ 0 * f₀ / 2 ^ k) * (2 ^ B_exp * m₀ / 2 ^ k)) else 0) -
         (t i : ℂ) * (if 2 ^ (k + 1) ∣ 2 ^ 0 * f₀ ∧ 2 ^ k ∣ 2 ^ B_exp * m₀ then
            Φ (((2 ^ 0 * f₀ : ℕ) : ℝ)) * W (((2 ^ B_exp * m₀ : ℕ) : ℝ)) *
              B i (d_s * (2 ^ 0 * f₀ / 2 ^ (k + 1)) * (2 ^ B_exp * m₀ / 2 ^ k)) else 0) +
         (if 2 ^ (k + 2) ∣ 2 ^ 0 * f₀ ∧ 2 ^ k ∣ 2 ^ B_exp * m₀ then
            Φ (((2 ^ 0 * f₀ : ℕ) : ℝ)) * W (((2 ^ B_exp * m₀ : ℕ) : ℝ)) *
              B i (d_s * (2 ^ 0 * f₀ / 2 ^ (k + 2)) * (2 ^ B_exp * m₀ / 2 ^ k)) else 0)) =
        Φ (((2 ^ 0 * f₀ : ℕ) : ℝ)) * W (((2 ^ B_exp * m₀ : ℕ) : ℝ)) * B i (d_s * f₀ * m₀) *
          (((if k ≤ 0 ∧ k ≤ B_exp then heckePrimePower (t i) (0 + B_exp - 2 * k) else 0) -
            t i * (if k + 1 ≤ 0 ∧ k ≤ B_exp then heckePrimePower (t i) (0 + B_exp - 2 * k - 1) else 0) +
            (if k + 2 ≤ 0 ∧ k ≤ B_exp then heckePrimePower (t i) (0 + B_exp - 2 * k - 2) else 0) : ℝ) : ℂ) := by
      have hdvd_f (e : ℕ) : 2 ^ e ∣ 2 ^ 0 * f₀ ↔ e ≤ 0 := by
        simp only [pow_zero, one_mul, Nat.le_zero]
        exact ⟨fun h => by by_contra hne; exact hf₀_odd.not_two_dvd_nat ((pow_dvd_pow 2 (by omega : 1 ≤ e)).trans h),
          fun h => by subst h; simp⟩
      have hdvd_m (e : ℕ) : 2 ^ e ∣ 2 ^ B_exp * m₀ ↔ e ≤ B_exp := by
        refine ⟨fun h => le_of_not_gt fun hgt => ?_, fun h => dvd_mul_of_dvd_left (pow_dvd_pow 2 h) m₀⟩
        have h1 := (pow_dvd_pow 2 hgt).trans h
        rw [pow_succ, mul_dvd_mul_iff_left (by positivity : 2 ^ B_exp ≠ 0)] at h1
        exact hm₀_odd.not_two_dvd_nat h1
      simp only [hdvd_f, hdvd_m]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [pow_zero, Nat.div_one, one_mul, mul_zero, sub_zero, Nat.sub_zero, Nat.zero_add, add_zero,
          le_refl, Nat.zero_le, and_self, ite_true, show ¬(1 ≤ 0) by decide, show ¬(2 ≤ 0) by decide,
          false_and, ite_false]
        have hmul : d_s * f₀ * (2 ^ B_exp * m₀) = 2 ^ B_exp * (d_s * f₀ * m₀) := by ring
        rw [hmul, hB i _ hodd_tot B_exp]; ring
      · have h1 : ¬(k ≤ 0 ∧ k ≤ B_exp) := by omega
        have h2 : ¬(k + 1 ≤ 0 ∧ k ≤ B_exp) := by omega
        have h3 : ¬(k + 2 ≤ 0 ∧ k ≤ B_exp) := by omega
        simp only [h1, h2, h3, ite_false, mul_zero, sub_zero, add_zero, Complex.ofReal_zero]
    simp_rw [h_eq_term]
    rw [← Finset.mul_sum, ← Complex.ofReal_sum, hcancel]
    have hmul : d_s * (2 ^ 0 * f₀) * (2 ^ B_exp * m₀) = 2 ^ B_exp * (d_s * f₀ * m₀) := by ring
    rw [hmul, hB i _ hodd_tot B_exp]; ring
  · rw [ite_eq_right (fun ho => hA0 (hodd_iff.mp ho))]
    symm
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm_pos : 0 < m := (Finset.mem_Icc.mp hm).1
    obtain ⟨B_exp, m₀, hm₀_odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm_pos.ne'
    have hodd_tot : Odd (d_s * f₀ * m₀) := (hd_odd.mul hf₀_odd).mul hm₀_odd
    have hcancel := hecke_odd_cancel_sum (t i) A B_exp L hAL
    rw [ite_eq_right hA0] at hcancel
    have hdvd_pow (E u e : ℕ) (hu : Odd u) : 2 ^ e ∣ 2 ^ E * u ↔ e ≤ E := by
      refine ⟨fun h => le_of_not_gt fun hgt => ?_, fun h => dvd_mul_of_dvd_left (pow_dvd_pow 2 h) u⟩
      have h1 := (pow_dvd_pow 2 hgt).trans h
      rw [pow_succ, mul_dvd_mul_iff_left (by positivity : 2 ^ E ≠ 0)] at h1
      exact hu.not_two_dvd_nat h1
    have hdiv_pow (E u e : ℕ) (he : e ≤ E) : 2 ^ E * u / 2 ^ e = 2 ^ (E - e) * u := by
      calc 2 ^ E * u / 2 ^ e = (2 ^ e * (2 ^ (E - e) * u)) / 2 ^ e := by
            rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le he]
        _ = 2 ^ (E - e) * u := Nat.mul_div_cancel_left _ (by positivity)
    have h_eq_term (k : ℕ) :
        ((if 2 ^ k ∣ 2 ^ A * f₀ ∧ 2 ^ k ∣ 2 ^ B_exp * m₀ then
            Φ (((2 ^ A * f₀ : ℕ) : ℝ)) * W (((2 ^ B_exp * m₀ : ℕ) : ℝ)) *
              B i (d_s * (2 ^ A * f₀ / 2 ^ k) * (2 ^ B_exp * m₀ / 2 ^ k)) else 0) -
         (t i : ℂ) * (if 2 ^ (k + 1) ∣ 2 ^ A * f₀ ∧ 2 ^ k ∣ 2 ^ B_exp * m₀ then
            Φ (((2 ^ A * f₀ : ℕ) : ℝ)) * W (((2 ^ B_exp * m₀ : ℕ) : ℝ)) *
              B i (d_s * (2 ^ A * f₀ / 2 ^ (k + 1)) * (2 ^ B_exp * m₀ / 2 ^ k)) else 0) +
         (if 2 ^ (k + 2) ∣ 2 ^ A * f₀ ∧ 2 ^ k ∣ 2 ^ B_exp * m₀ then
            Φ (((2 ^ A * f₀ : ℕ) : ℝ)) * W (((2 ^ B_exp * m₀ : ℕ) : ℝ)) *
              B i (d_s * (2 ^ A * f₀ / 2 ^ (k + 2)) * (2 ^ B_exp * m₀ / 2 ^ k)) else 0)) =
        Φ (((2 ^ A * f₀ : ℕ) : ℝ)) * W (((2 ^ B_exp * m₀ : ℕ) : ℝ)) * B i (d_s * f₀ * m₀) *
          (((if k ≤ A ∧ k ≤ B_exp then heckePrimePower (t i) (A + B_exp - 2 * k) else 0) -
            t i * (if k + 1 ≤ A ∧ k ≤ B_exp then heckePrimePower (t i) (A + B_exp - 2 * k - 1) else 0) +
            (if k + 2 ≤ A ∧ k ≤ B_exp then heckePrimePower (t i) (A + B_exp - 2 * k - 2) else 0) : ℝ) : ℂ) := by
      simp only [hdvd_pow A f₀ _ hf₀_odd, hdvd_pow B_exp m₀ _ hm₀_odd]
      have ht_eval (e : ℕ) (he : e ≤ A) (hk : k ≤ B_exp) :
          B i (d_s * (2 ^ A * f₀ / 2 ^ e) * (2 ^ B_exp * m₀ / 2 ^ k)) =
            (heckePrimePower (t i) (A + B_exp - e - k) : ℂ) * B i (d_s * f₀ * m₀) := by
        rw [hdiv_pow A f₀ e he, hdiv_pow B_exp m₀ k hk]
        have hmul : d_s * (2 ^ (A - e) * f₀) * (2 ^ (B_exp - k) * m₀) =
            2 ^ (A + B_exp - e - k) * (d_s * f₀ * m₀) := by
          have hexp : (A - e) + (B_exp - k) = A + B_exp - e - k := by omega
          rw [← hexp, pow_add]; ring
        rw [hmul, hB i _ hodd_tot]
      have hp1 : (if k ≤ A ∧ k ≤ B_exp then
          Φ (((2 ^ A * f₀ : ℕ) : ℝ)) * W (((2 ^ B_exp * m₀ : ℕ) : ℝ)) *
            B i (d_s * (2 ^ A * f₀ / 2 ^ k) * (2 ^ B_exp * m₀ / 2 ^ k)) else 0) =
          Φ (((2 ^ A * f₀ : ℕ) : ℝ)) * W (((2 ^ B_exp * m₀ : ℕ) : ℝ)) * B i (d_s * f₀ * m₀) *
            ((if k ≤ A ∧ k ≤ B_exp then heckePrimePower (t i) (A + B_exp - 2 * k) else 0 : ℝ) : ℂ) := by
        split_ifs with h
        · rw [ht_eval k h.1 h.2, show A + B_exp - k - k = A + B_exp - 2 * k by omega]; ring
        · simp
      have hp2 : (if k + 1 ≤ A ∧ k ≤ B_exp then
          Φ (((2 ^ A * f₀ : ℕ) : ℝ)) * W (((2 ^ B_exp * m₀ : ℕ) : ℝ)) *
            B i (d_s * (2 ^ A * f₀ / 2 ^ (k + 1)) * (2 ^ B_exp * m₀ / 2 ^ k)) else 0) =
          Φ (((2 ^ A * f₀ : ℕ) : ℝ)) * W (((2 ^ B_exp * m₀ : ℕ) : ℝ)) * B i (d_s * f₀ * m₀) *
            ((if k + 1 ≤ A ∧ k ≤ B_exp then heckePrimePower (t i) (A + B_exp - 2 * k - 1) else 0 : ℝ) : ℂ) := by
        split_ifs with h
        · rw [ht_eval (k + 1) h.1 h.2, show A + B_exp - (k + 1) - k = A + B_exp - 2 * k - 1 by omega]; ring
        · simp
      have hp3 : (if k + 2 ≤ A ∧ k ≤ B_exp then
          Φ (((2 ^ A * f₀ : ℕ) : ℝ)) * W (((2 ^ B_exp * m₀ : ℕ) : ℝ)) *
            B i (d_s * (2 ^ A * f₀ / 2 ^ (k + 2)) * (2 ^ B_exp * m₀ / 2 ^ k)) else 0) =
          Φ (((2 ^ A * f₀ : ℕ) : ℝ)) * W (((2 ^ B_exp * m₀ : ℕ) : ℝ)) * B i (d_s * f₀ * m₀) *
            ((if k + 2 ≤ A ∧ k ≤ B_exp then heckePrimePower (t i) (A + B_exp - 2 * k - 2) else 0 : ℝ) : ℂ) := by
        split_ifs with h
        · rw [ht_eval (k + 2) h.1 h.2, show A + B_exp - (k + 2) - k = A + B_exp - 2 * k - 2 by omega]; ring
        · simp
      rw [hp1, hp2, hp3]; push_cast; ring
    simp_rw [h_eq_term]
    rw [← Finset.mul_sum, ← Complex.ofReal_sum, hcancel, Complex.ofReal_zero, mul_zero]

/-- Right-side `2^v` shift bound via `R15Spec.whole_right` + Selberg `|t i| ≤ r7Radius (1/4)`:
reduces arbitrary `2^v * n` to `scale = 1` (`packet ... 0`) and `scale = 2` (`packet ... 1`)! -/
theorem hecke_right_shift_bound {Ω : Type} {B' : Ω → ℕ → ℂ} {t : Ω → ℝ}
    (hB' : onRay B' t) (ht : ∀ i, |t i| ≤ r7Radius (1 / 4))
    {S : Finset ℕ} (hS : ∀ n ∈ S, 0 < n) (b : ℕ → ℂ) (v : ℕ) (i : Ω) :
    ‖packet B' S b v i‖ ≤
      ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
        (‖packet B' S b 0 i‖ + ‖packet B' S b 1 i‖) := by
  have h1 : (1 : ℝ) ≤ ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) :=
    one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) v])
      (Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by norm_num))
  rcases v with _ | v'
  · simp only [Nat.cast_zero, zero_add, pow_zero, Real.one_rpow, one_mul]
    linarith [norm_nonneg (packet B' S b 1 i)]
  · rcases v' with _ | d
    · have hge : (1 : ℝ) ≤ ((1 : ℕ) + 1 : ℝ) * ((2 : ℝ) ^ 1) ^ ((1 : ℝ) / 4) := h1
      calc ‖packet B' S b 1 i‖ ≤ 1 * (‖packet B' S b 0 i‖ + ‖packet B' S b 1 i‖) := by
            linarith [norm_nonneg (packet B' S b 0 i)]
        _ ≤ (((1 : ℕ) : ℝ) + 1) * ((2 : ℝ) ^ 1) ^ ((1 : ℝ) / 4) *
            (‖packet B' S b 0 i‖ + ‖packet B' S b 1 i‖) :=
            mul_le_mul_of_nonneg_right hge (by positivity)
    · have hwr := R15Spec.whole_right hB' i hS b 0 d
      rw [Nat.zero_add] at hwr
      rw [hwr]
      have hhecke (k : ℕ) (hk : k ≤ d + 2) :
          |heckePrimePower (t i) k| ≤ (((d + 2 : ℕ) : ℝ) + 1) * ((2 : ℝ) ^ (d + 2)) ^ ((1 : ℝ) / 4) := by
        have h0 := of_real_eigenvalue (by norm_num : (0 : ℝ) ≤ 1 / 4) (ht i) k
        refine h0.trans ?_
        have h2pow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (d + 2) := pow_le_pow_right₀ (by norm_num) hk
        have hkR : (k : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := by exact_mod_cast hk
        exact mul_le_mul (by linarith) (Real.rpow_le_rpow (by positivity) h2pow (by norm_num))
          (by positivity) (by positivity)
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have ha1 := hhecke (d + 1) (by omega)
      have ha0 := hhecke d (by omega)
      have hsum := add_le_add
        (mul_le_mul_of_nonneg_right ha1 (norm_nonneg (packet B' S b 1 i)))
        (mul_le_mul_of_nonneg_right ha0 (norm_nonneg (packet B' S b 0 i)))
      linarith

/-- Exact identification of `packet B' (Icc 1 ⌊2 N₀⌋₊) (bilDiffCoeff ... 1 u v) 1`
with `packet B' (Icc 1 ⌊2 (2 N₀)⌋₊) (bilDiffCoeff ... 2 u v) 0` (`scale = 2`!). -/
theorem bilDiffCoeff_scale_two_eq {Ω : Type} (B' : Ω → ℕ → ℂ) (χ W₁ W₂ : ℝ → ℂ)
    {B N₀ α β : ℝ} (hN₀ : 1 ≤ N₀) (u v : ℕ) (i : Ω) :
    packet B' (Finset.Icc 1 ⌊2 * N₀⌋₊) (bilDiffCoeff χ W₁ W₂ B N₀ α β 1 u v) 1 i =
      ∑ n ∈ Finset.Icc 1 ⌊2 * (2 * N₀)⌋₊,
        bilDiffCoeff χ W₁ W₂ B (2 * N₀) α β 2 u v n * B' i n := by
  unfold packet
  rw [pow_one]
  let φ (n' : ℕ) : ℕ := 2 * n'
  have hinj : Set.InjOn φ (Finset.Icc 1 ⌊2 * N₀⌋₊ : Set ℕ) := fun x _ y _ h => by dsimp only [φ] at h; omega
  have hsub : (Finset.Icc 1 ⌊2 * N₀⌋₊).image φ ⊆ Finset.Icc 1 ⌊2 * (2 * N₀)⌋₊ := by
    intro n hn; obtain ⟨n', hn', rfl⟩ := Finset.mem_image.mp hn
    have hI := Finset.mem_Icc.mp hn'
    have hI1 := hI.1
    refine Finset.mem_Icc.mpr ⟨by dsimp only [φ]; omega, Nat.le_floor ?_⟩
    have hnR : (n' : ℝ) ≤ 2 * N₀ := (Nat.cast_le.mpr hI.2).trans (Nat.floor_le (by linarith))
    dsimp only [φ]; push_cast; linarith
  have hterm (n' : ℕ) :
      bilDiffCoeff χ W₁ W₂ B N₀ α β 1 u v n' = bilDiffCoeff χ W₁ W₂ B (2 * N₀) α β 2 u v (2 * n') := by
    unfold bilDiffCoeff
    have hdiv : ((2 * n' : ℕ) : ℝ) / (2 * N₀) = (n' : ℝ) / N₀ := by
      push_cast; field_simp [show N₀ ≠ 0 by linarith]
    rw [hdiv]
    congr 1
    refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
    have hiff : 1 * u * h₁ = n' + 1 * v * h₂ ↔ 2 * u * h₁ = 2 * n' + 2 * v * h₂ := by
      have h1 : 1 * u * h₁ = u * h₁ := by ring
      have h2 : 1 * v * h₂ = v * h₂ := by ring
      have h3 : 2 * u * h₁ = 2 * (u * h₁) := by ring
      have h4 : 2 * v * h₂ = 2 * (v * h₂) := by ring
      rw [h1, h2, h3, h4]; omega
    simp only [hiff]
  calc
    (∑ n' ∈ Finset.Icc 1 ⌊2 * N₀⌋₊, bilDiffCoeff χ W₁ W₂ B N₀ α β 1 u v n' * B' i (2 * n'))
        = ∑ n ∈ (Finset.Icc 1 ⌊2 * N₀⌋₊).image φ,
            bilDiffCoeff χ W₁ W₂ B (2 * N₀) α β 2 u v n * B' i n := by
          rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
          refine Finset.sum_congr rfl fun n' _ => by rw [hterm n']
    _ = ∑ n ∈ Finset.Icc 1 ⌊2 * (2 * N₀)⌋₊,
          bilDiffCoeff χ W₁ W₂ B (2 * N₀) α β 2 u v n * B' i n := by
        refine Finset.sum_subset hsub fun n hn hnot => ?_
        have hI := Finset.mem_Icc.mp hn
        by_cases heven : 2 ∣ n
        · obtain ⟨n', rfl⟩ := heven
          exfalso; apply hnot
          have hI1 := hI.1
          refine Finset.mem_image.mpr ⟨n', Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor ?_⟩, rfl⟩
          have hnR : ((2 * n' : ℕ) : ℝ) ≤ 2 * (2 * N₀) :=
            (Nat.cast_le.mpr hI.2).trans (Nat.floor_le (by linarith))
          push_cast at hnR; linarith
        · have hzero : bilDiffCoeff χ W₁ W₂ B (2 * N₀) α β 2 u v n = 0 := by
            unfold bilDiffCoeff
            suffices h0 : (∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                if 2 * u * h₁ = n + 2 * v * h₂ then
                  W₁ (h₁ : ℝ) * W₂ (h₂ : ℝ) *
                    Complex.exp (2 * ↑Real.pi * Complex.I *
                      ((α * (u : ℝ) * (h₁ : ℝ) - β * (v : ℝ) * (h₂ : ℝ) : ℝ) : ℂ))
                else 0) = 0 by rw [h0, mul_zero]
            refine Finset.sum_eq_zero fun h₁ _ => Finset.sum_eq_zero fun h₂ _ => ?_
            rw [ite_eq_right]; intro heq; apply heven
            have h2u : 2 * u * h₁ = 2 * (u * h₁) := by ring
            have h2v : 2 * v * h₂ = 2 * (v * h₂) := by ring
            exact ⟨u * h₁ - v * h₂, by omega⟩
          rw [hzero, zero_mul]

/-! ### 4. Exact Fourier log-phase separation `bfi_kuz_geom_eq_integral` -/

/-- Smoothly-weighted Kloosterman geometric sum with log-phase `(c / C)^(-2πi ξ)`. -/
def geomDisp (r s : ℕ) (ε : ℤ) (C ξ : ℝ) (m n : ℕ) : ℂ :=
  ∑ c ∈ Finset.Icc 1 ⌊3 * C⌋₊,
    if h : r.Coprime (s * c) ∧ s * c ≠ 0 then
      letI : NeZero (s * c) := ⟨h.2⟩
      let q : ℝ := ((s * c : ℕ) : ℝ) * Real.sqrt (r : ℝ)
      dispPhiS ((c : ℝ) / C) * crossCuspExp (-ξ * Real.log ((c : ℝ) / C)) *
        kloostermanSum (s * c) m
          ((↑(ZMod.unitOfCoprime r h.1)⁻¹ : ZMod (s * c)) * ((ε : ZMod (s * c)) * n)) / q
    else 0

private theorem bfi_kuz_geom_trunc_and_integrable {r s m n : ℕ} {ε : ℤ} {C M₀ N₀ ξ : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hC : 1 ≤ C) (hM₀ : 1 ≤ M₀) (hN₀ : 1 ≤ N₀)
    (hm1 : M₀ / 4 ≤ (m : ℝ)) (hm2 : (m : ℝ) ≤ 4 * M₀)
    (hn1 : N₀ / 4 ≤ (n : ℝ)) (hn2 : (n : ℝ) ≤ 4 * N₀) :
    let X₀ : ℝ := 4 * Real.pi * Real.sqrt (M₀ * N₀) / ((s : ℝ) * C * Real.sqrt (r : ℝ))
    (∀ t : ℝ, geom r s ε (fun w => phiTest (t + ξ) (Real.log (w / X₀))) m n =
      ∑ c ∈ Finset.Icc 1 ⌊12000 * C⌋₊,
        geomTerm r s c ε (fun w => phiTest (t + ξ) (Real.log (w / X₀))) m n) ∧
    ∀ c ∈ Finset.Icc 1 ⌊12000 * C⌋₊,
      Integrable (fun t : ℝ => 𝓕 (dispLogS : ℝ → ℂ) t *
        crossCuspExp (-(t + ξ) / 2 * Real.log ((m : ℝ) / M₀)) *
        crossCuspExp (-(t + ξ) / 2 * Real.log ((n : ℝ) / N₀)) *
        geomTerm r s c ε (fun w => phiTest (t + ξ) (Real.log (w / X₀))) m n) := by
  intro X₀
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hCpos : 0 < C := by linarith
  have hMpos : 0 < M₀ := by linarith
  have hNpos : 0 < N₀ := by linarith
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hX₀pos : 0 < X₀ := by unfold X₀; positivity
  set C_top : ℕ := ⌊12000 * C⌋₊
  refine ⟨fun t => ?_, fun c hc => ?_⟩
  · unfold geom
    refine tsum_eq_sum fun c hc => ?_
    unfold geomTerm
    split_ifs with hsc
    · rcases Nat.eq_zero_or_pos c with rfl | hcpos
      · exfalso; exact hsc.2 (by simp)
      · have hc_gt : C_top < c := by
          by_contra hle; exact hc (Finset.mem_Icc.mpr ⟨hcpos, by omega⟩)
        have hcR : 12000 * C < (c : ℝ) := (Nat.lt_floor_add_one (12000 * C)).trans_le (by exact_mod_cast hc_gt)
        have hqpos : (0 : ℝ) < ((s * c : ℕ) : ℝ) * Real.sqrt (r : ℝ) := by positivity
        set w : ℝ := 4 * Real.pi * Real.sqrt ((m : ℝ) * (n : ℝ)) / (((s * c : ℕ) : ℝ) * Real.sqrt (r : ℝ))
        have hwX : w / X₀ = Real.sqrt (((m : ℝ) / M₀) * ((n : ℝ) / N₀)) / ((c : ℝ) / C) := by
          unfold w X₀
          rw [Real.sqrt_mul hmpos.le, Real.sqrt_mul hMpos.le,
            Real.sqrt_mul (div_nonneg hmpos.le hMpos.le),
            Real.sqrt_div hmpos.le, Real.sqrt_div hnpos.le]
          push_cast
          field_simp [hspos.ne', hCpos.ne', (Real.sqrt_pos.mpr hrpos).ne',
            (Real.sqrt_pos.mpr hMpos).ne', (Real.sqrt_pos.mpr hNpos).ne',
            (show (c : ℝ) ≠ 0 by exact_mod_cast hcpos.ne')]
        have hsq_le : Real.sqrt (((m : ℝ) / M₀) * ((n : ℝ) / N₀)) ≤ 4 := by
          have h1 : ((m : ℝ) / M₀) * ((n : ℝ) / N₀) ≤ 16 := by
            have hm4 : (m : ℝ) / M₀ ≤ 4 := (div_le_iff₀ hMpos).mpr (by linarith)
            have hn4 : (n : ℝ) / N₀ ≤ 4 := (div_le_iff₀ hNpos).mpr (by linarith)
            nlinarith [div_nonneg hmpos.le hMpos.le, div_nonneg hnpos.le hNpos.le]
          exact (Real.sqrt_le_sqrt h1).trans_eq (by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
        have hcC : 12000 < (c : ℝ) / C := (lt_div_iff₀ hCpos).mpr hcR
        have hw_lt : w / X₀ < Real.exp (-8) := by
          rw [hwX]
          have h1 : Real.sqrt (((m : ℝ) / M₀) * ((n : ℝ) / N₀)) / ((c : ℝ) / C) < 4 / 12000 := by
            calc _ ≤ 4 / ((c : ℝ) / C) := div_le_div_of_nonneg_right hsq_le (by positivity)
              _ < 4 / 12000 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hcC
          have hexp8 : Real.exp 8 < 3000 := by
            have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
            have h2 : Real.exp 8 = (Real.exp 1) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
            rw [h2]
            have h3 : (Real.exp 1) ^ 8 < (2.7182818286 : ℝ) ^ 8 :=
              pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by decide)
            norm_num at h3; linarith
          have hinv : (1 : ℝ) / 3000 < Real.exp (-8) := by
            rw [Real.exp_neg, one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos 8)]; exact hexp8
          linarith
        have hlog_lt : Real.log (w / X₀) < -8 := by
          have hwpos : 0 < w / X₀ := by unfold w; positivity
          have := Real.log_lt_log hwpos hw_lt
          rwa [Real.log_exp] at this
        have hphi0 : phiTest (t + ξ) (Real.log (w / X₀)) = 0 := by
          unfold phiTest
          rw [bump8_eq_zero_of_not_mem (fun h => by linarith [h.1]), Complex.ofReal_zero, zero_mul]
        dsimp only [w] at hphi0
        dsimp only
        rw [hphi0, zero_mul, zero_div]
    · rfl
  · obtain ⟨Cdl, hCdl_pos, hCdl⟩ := exists_dispLogS_fourier_decay 2
    unfold geomTerm
    split_ifs with hsc
    · let : NeZero (s * c) := ⟨hsc.2⟩
      set q : ℝ := ((s * c : ℕ) : ℝ) * Real.sqrt (r : ℝ)
      set Kval : ℂ := kloostermanSum (s * c) m
        ((↑(ZMod.unitOfCoprime r hsc.1)⁻¹ : ZMod (s * c)) * ((ε : ZMod (s * c)) * n)) / (q : ℂ)
      set w : ℝ := 4 * Real.pi * Real.sqrt ((m : ℝ) * (n : ℝ)) / q
      have hcont : Continuous (fun t : ℝ => 𝓕 (dispLogS : ℝ → ℂ) t *
          crossCuspExp (-(t + ξ) / 2 * Real.log ((m : ℝ) / M₀)) *
          crossCuspExp (-(t + ξ) / 2 * Real.log ((n : ℝ) / N₀)) *
          (phiTest (t + ξ) (Real.log (w / X₀)) * Kval)) := by
        have hFcont : Continuous (𝓕 (dispLogS : ℝ → ℂ)) := by
          have h := (𝓕 dispLogS : 𝓢(ℝ, ℂ)).continuous
          have heq : (𝓕 (dispLogS : ℝ → ℂ)) = ⇑(𝓕 dispLogS : 𝓢(ℝ, ℂ)) := by
            funext u; exact congrFun (SchwartzMap.fourier_coe dispLogS).symm u
          rw [heq]; exact h
        have hcExp (a b : ℝ) : Continuous (fun t : ℝ => crossCuspExp (a * t + b)) := by
          unfold crossCuspExp
          exact Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).add continuous_const)))
        have hc1 : Continuous (fun t : ℝ => crossCuspExp (-(t + ξ) / 2 * Real.log ((m : ℝ) / M₀))) := by
          convert hcExp (-Real.log ((m : ℝ) / M₀) / 2) (-ξ * Real.log ((m : ℝ) / M₀) / 2) using 1
          funext t; congr 1; ring
        have hc2 : Continuous (fun t : ℝ => crossCuspExp (-(t + ξ) / 2 * Real.log ((n : ℝ) / N₀))) := by
          convert hcExp (-Real.log ((n : ℝ) / N₀) / 2) (-ξ * Real.log ((n : ℝ) / N₀) / 2) using 1
          funext t; congr 1; ring
        have hc3 : Continuous (fun t : ℝ => phiTest (t + ξ) (Real.log (w / X₀))) := by
          unfold phiTest
          refine continuous_const.mul ?_
          convert hcExp (Real.log (w / X₀)) (ξ * Real.log (w / X₀)) using 1
          funext t; congr 1; ring
        exact ((hFcont.mul hc1).mul hc2).mul (hc3.mul continuous_const)
      have hdom : Integrable (fun t : ℝ => (Cdl * ‖Kval‖) / (1 + t ^ 2)) := by
        have h1 : Integrable (fun t : ℝ => (1 + t ^ 2)⁻¹) := integrable_inv_one_add_sq
        simpa [div_eq_mul_inv] using h1.const_mul (Cdl * ‖Kval‖)
      have hfun_eq :
          (fun t : ℝ => 𝓕 (dispLogS : ℝ → ℂ) t *
            crossCuspExp (-(t + ξ) / 2 * Real.log ((m : ℝ) / M₀)) *
            crossCuspExp (-(t + ξ) / 2 * Real.log ((n : ℝ) / N₀)) *
            (phiTest (t + ξ) (Real.log (w / X₀)) *
              kloostermanSum (s * c) m ((↑(ZMod.unitOfCoprime r hsc.1)⁻¹ : ZMod (s * c)) * ((ε : ZMod (s * c)) * n)) / (q : ℂ))) =
          (fun t : ℝ => 𝓕 (dispLogS : ℝ → ℂ) t *
            crossCuspExp (-(t + ξ) / 2 * Real.log ((m : ℝ) / M₀)) *
            crossCuspExp (-(t + ξ) / 2 * Real.log ((n : ℝ) / N₀)) *
            (phiTest (t + ξ) (Real.log (w / X₀)) * Kval)) := by
        funext t; unfold Kval; ring
      rw [hfun_eq]
      refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
      rw [norm_mul, norm_mul, norm_mul, norm_mul, crossCuspExp_norm, crossCuspExp_norm, mul_one, mul_one]
      have hphi_le : ‖phiTest (t + ξ) (Real.log (w / X₀))‖ ≤ 1 := by
        unfold phiTest
        rw [norm_mul, crossCuspExp_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
        · unfold bump8
          exact (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
            (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (mul_one 1)
        · unfold bump8; exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
      have hsq : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by
        have := sq_abs t; nlinarith [abs_nonneg t]
      have h1 : ‖𝓕 (dispLogS : ℝ → ℂ) t‖ ≤ Cdl / (1 + t ^ 2) :=
        (hCdl t).trans (div_le_div_of_nonneg_left hCdl_pos.le (by positivity) hsq)
      calc ‖𝓕 (dispLogS : ℝ → ℂ) t‖ * (‖phiTest (t + ξ) (Real.log (w / X₀))‖ * ‖Kval‖)
          ≤ (Cdl / (1 + t ^ 2)) * (1 * ‖Kval‖) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_right hphi_le (norm_nonneg _)) (by positivity) (by positivity)
        _ = Cdl * ‖Kval‖ / (1 + t ^ 2) := by ring
    · simp only [mul_zero]; exact integrable_zero _ _ _

/-- Integrability of the `t`-integrand in `bfi_kuz_geom_eq_integral` (allows commuting finite sums inside `∫ t`). -/
theorem bfi_kuz_geom_integrable {r s m n : ℕ} {ε : ℤ} {C M₀ N₀ ξ : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hC : 1 ≤ C) (hM₀ : 1 ≤ M₀) (hN₀ : 1 ≤ N₀)
    (hm1 : M₀ / 4 ≤ (m : ℝ)) (hm2 : (m : ℝ) ≤ 4 * M₀)
    (hn1 : N₀ / 4 ≤ (n : ℝ)) (hn2 : (n : ℝ) ≤ 4 * N₀) :
    let X₀ : ℝ := 4 * Real.pi * Real.sqrt (M₀ * N₀) / ((s : ℝ) * C * Real.sqrt (r : ℝ))
    Integrable (fun t : ℝ => 𝓕 (dispLogS : ℝ → ℂ) t *
      crossCuspExp (-(t + ξ) / 2 * Real.log ((m : ℝ) / M₀)) *
      crossCuspExp (-(t + ξ) / 2 * Real.log ((n : ℝ) / N₀)) *
      geom r s ε (fun w => phiTest (t + ξ) (Real.log (w / X₀))) m n) := by
  intro X₀
  obtain ⟨htsum_eq, hint_c⟩ := bfi_kuz_geom_trunc_and_integrable (ε := ε) (ξ := ξ) hr hs hC hM₀ hN₀ hm1 hm2 hn1 hn2
  have heq :
      (fun t : ℝ => 𝓕 (dispLogS : ℝ → ℂ) t *
        crossCuspExp (-(t + ξ) / 2 * Real.log ((m : ℝ) / M₀)) *
        crossCuspExp (-(t + ξ) / 2 * Real.log ((n : ℝ) / N₀)) *
        geom r s ε (fun w => phiTest (t + ξ) (Real.log (w / X₀))) m n) =
      fun t : ℝ => ∑ c ∈ Finset.Icc 1 ⌊12000 * C⌋₊,
        𝓕 (dispLogS : ℝ → ℂ) t *
          crossCuspExp (-(t + ξ) / 2 * Real.log ((m : ℝ) / M₀)) *
          crossCuspExp (-(t + ξ) / 2 * Real.log ((n : ℝ) / N₀)) *
          geomTerm r s c ε (fun w => phiTest (t + ξ) (Real.log (w / X₀))) m n := by
    funext t; rw [htsum_eq t, Finset.mul_sum]
  rw [heq]
  exact integrable_finset_sum_E _ hint_c

/-- Exact Fourier log-phase separation expressing `geomDisp` as a `t`-integral of `geom`
with compactly supported smooth test `phiTest (t + ξ) ∘ log(· / X₀)` (ZERO error term!). -/
theorem bfi_kuz_geom_eq_integral {r s m n : ℕ} {ε : ℤ} {C M₀ N₀ ξ : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hC : 1 ≤ C) (hM₀ : 1 ≤ M₀) (hN₀ : 1 ≤ N₀)
    (hm1 : M₀ / 4 ≤ (m : ℝ)) (hm2 : (m : ℝ) ≤ 4 * M₀)
    (hn1 : N₀ / 4 ≤ (n : ℝ)) (hn2 : (n : ℝ) ≤ 4 * N₀) :
    let X₀ : ℝ := 4 * Real.pi * Real.sqrt (M₀ * N₀) / ((s : ℝ) * C * Real.sqrt (r : ℝ))
    geomDisp r s ε C ξ m n =
      ∫ t : ℝ, 𝓕 (dispLogS : ℝ → ℂ) t *
        crossCuspExp (-(t + ξ) / 2 * Real.log ((m : ℝ) / M₀)) *
        crossCuspExp (-(t + ξ) / 2 * Real.log ((n : ℝ) / N₀)) *
        geom r s ε (fun w => phiTest (t + ξ) (Real.log (w / X₀))) m n := by
  intro X₀
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hCpos : 0 < C := by linarith
  have hMpos : 0 < M₀ := by linarith
  have hNpos : 0 < N₀ := by linarith
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hX₀pos : 0 < X₀ := by unfold X₀; positivity
  set C_top : ℕ := ⌊12000 * C⌋₊
  have h3_le : ⌊3 * C⌋₊ ≤ C_top := Nat.floor_mono (by linarith)
  obtain ⟨htsum_eq, hint_c⟩ := bfi_kuz_geom_trunc_and_integrable (ε := ε) (ξ := ξ) hr hs hC hM₀ hN₀ hm1 hm2 hn1 hn2
  change (∀ t : ℝ, geom r s ε (fun w => phiTest (t + ξ) (Real.log (w / X₀))) m n =
      ∑ c ∈ Finset.Icc 1 C_top,
        geomTerm r s c ε (fun w => phiTest (t + ξ) (Real.log (w / X₀))) m n) at htsum_eq
  change (∀ c ∈ Finset.Icc 1 C_top,
      Integrable (fun t : ℝ => 𝓕 (dispLogS : ℝ → ℂ) t *
        crossCuspExp (-(t + ξ) / 2 * Real.log ((m : ℝ) / M₀)) *
        crossCuspExp (-(t + ξ) / 2 * Real.log ((n : ℝ) / N₀)) *
        geomTerm r s c ε (fun w => phiTest (t + ξ) (Real.log (w / X₀))) m n)) at hint_c
  simp_rw [htsum_eq, Finset.mul_sum]
  rw [integral_finset_sum_E _ hint_c]
  -- Evaluate each `c`-term via Fourier inversion of `dispLogS`!
  have heval_c (c : ℕ) (hc : c ∈ Finset.Icc 1 C_top) :
      (∫ t : ℝ, 𝓕 (dispLogS : ℝ → ℂ) t *
        crossCuspExp (-(t + ξ) / 2 * Real.log ((m : ℝ) / M₀)) *
        crossCuspExp (-(t + ξ) / 2 * Real.log ((n : ℝ) / N₀)) *
        geomTerm r s c ε (fun w => phiTest (t + ξ) (Real.log (w / X₀))) m n) =
      if h : r.Coprime (s * c) ∧ s * c ≠ 0 then
        letI : NeZero (s * c) := ⟨h.2⟩
        let q : ℝ := ((s * c : ℕ) : ℝ) * Real.sqrt (r : ℝ)
        dispPhiS ((c : ℝ) / C) * crossCuspExp (-ξ * Real.log ((c : ℝ) / C)) *
          kloostermanSum (s * c) m
            ((↑(ZMod.unitOfCoprime r h.1)⁻¹ : ZMod (s * c)) * ((ε : ZMod (s * c)) * n)) / q
      else 0 := by
    have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hc).1
    unfold geomTerm
    split_ifs with hsc
    · let : NeZero (s * c) := ⟨hsc.2⟩
      set q : ℝ := ((s * c : ℕ) : ℝ) * Real.sqrt (r : ℝ)
      set w : ℝ := 4 * Real.pi * Real.sqrt ((m : ℝ) * (n : ℝ)) / q
      set Kval : ℂ := kloostermanSum (s * c) m
        ((↑(ZMod.unitOfCoprime r hsc.1)⁻¹ : ZMod (s * c)) * ((ε : ZMod (s * c)) * n)) / (q : ℂ)
      have hlog_id :
          Real.log (w / X₀) - Real.log ((m : ℝ) / M₀) / 2 - Real.log ((n : ℝ) / N₀) / 2 =
            -Real.log ((c : ℝ) / C) := by
        have hwX : w / X₀ = (Real.sqrt ((m : ℝ) / M₀) * Real.sqrt ((n : ℝ) / N₀)) / ((c : ℝ) / C) := by
          unfold w X₀ q
          rw [Real.sqrt_div hmpos.le, Real.sqrt_div hnpos.le, Real.sqrt_mul hmpos.le, Real.sqrt_mul hMpos.le]
          push_cast
          field_simp [hspos.ne', hCpos.ne', hcpos.ne', (Real.sqrt_pos.mpr hrpos).ne',
            (Real.sqrt_pos.mpr hMpos).ne', (Real.sqrt_pos.mpr hNpos).ne']
        rw [hwX, Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_sqrt (div_nonneg hmpos.le hMpos.le), Real.log_sqrt (div_nonneg hnpos.le hNpos.le)]
        ring
      have hint_eq (t : ℝ) :
          𝓕 (dispLogS : ℝ → ℂ) t *
            crossCuspExp (-(t + ξ) / 2 * Real.log ((m : ℝ) / M₀)) *
            crossCuspExp (-(t + ξ) / 2 * Real.log ((n : ℝ) / N₀)) *
            (phiTest (t + ξ) (Real.log (w / X₀)) *
              kloostermanSum (s * c) m ((↑(ZMod.unitOfCoprime r hsc.1)⁻¹ : ZMod (s * c)) * ((ε : ZMod (s * c)) * n)) / (q : ℂ)) =
          ((bump8 (Real.log (w / X₀)) : ℂ) * crossCuspExp (-ξ * Real.log ((c : ℝ) / C)) * Kval) *
            (Complex.exp (2 * ↑Real.pi * Complex.I * ((t * (-Real.log ((c : ℝ) / C)) : ℝ) : ℂ)) *
              𝓕 (dispLogS : ℝ → ℂ) t) := by
        unfold phiTest Kval crossCuspExp
        have hphase :
            Complex.exp (2 * ↑Real.pi * Complex.I * ((-(t + ξ) / 2 * Real.log ((m : ℝ) / M₀) : ℝ) : ℂ)) *
            Complex.exp (2 * ↑Real.pi * Complex.I * ((-(t + ξ) / 2 * Real.log ((n : ℝ) / N₀) : ℝ) : ℂ)) *
            Complex.exp (2 * ↑Real.pi * Complex.I * (((t + ξ) * Real.log (w / X₀) : ℝ) : ℂ)) =
            Complex.exp (2 * ↑Real.pi * Complex.I * ((-ξ * Real.log ((c : ℝ) / C) : ℝ) : ℂ)) *
            Complex.exp (2 * ↑Real.pi * Complex.I * ((t * (-Real.log ((c : ℝ) / C)) : ℝ) : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
          congr 1
          have hR : -(t + ξ) / 2 * Real.log ((m : ℝ) / M₀) + -(t + ξ) / 2 * Real.log ((n : ℝ) / N₀) +
              (t + ξ) * Real.log (w / X₀) =
              -ξ * Real.log ((c : ℝ) / C) + t * (-Real.log ((c : ℝ) / C)) := by
            have := congrArg (fun z => (t + ξ) * z) hlog_id
            linarith
          have hC := congrArg (fun z : ℝ => (2 * ↑Real.pi * Complex.I) * (z : ℂ)) hR
          push_cast at hC ⊢
          linear_combination hC
        calc _ = (bump8 (Real.log (w / X₀)) : ℂ) * Kval * 𝓕 (dispLogS : ℝ → ℂ) t *
                (Complex.exp (2 * ↑Real.pi * Complex.I * ((-(t + ξ) / 2 * Real.log ((m : ℝ) / M₀) : ℝ) : ℂ)) *
                 Complex.exp (2 * ↑Real.pi * Complex.I * ((-(t + ξ) / 2 * Real.log ((n : ℝ) / N₀) : ℝ) : ℂ)) *
                 Complex.exp (2 * ↑Real.pi * Complex.I * (((t + ξ) * Real.log (w / X₀) : ℝ) : ℂ))) := by ring
          _ = (bump8 (Real.log (w / X₀)) : ℂ) * Kval * 𝓕 (dispLogS : ℝ → ℂ) t *
                (Complex.exp (2 * ↑Real.pi * Complex.I * ((-ξ * Real.log ((c : ℝ) / C) : ℝ) : ℂ)) *
                 Complex.exp (2 * ↑Real.pi * Complex.I * ((t * (-Real.log ((c : ℝ) / C)) : ℝ) : ℂ))) := by rw [hphase]
          _ = _ := by ring
      rw [integral_congr_ae (Eventually.of_forall fun t => hint_eq t)]
      rw [integral_const_mul]
      have hinv : (∫ t : ℝ, Complex.exp (2 * ↑Real.pi * Complex.I * ((t * (-Real.log ((c : ℝ) / C)) : ℝ) : ℂ)) *
          𝓕 (dispLogS : ℝ → ℂ) t) = dispPhiS ((c : ℝ) / C) := by
        have hfi := fourier_inv_schwartz dispLogS (-Real.log ((c : ℝ) / C))
        rw [dispLogS_apply, neg_neg, Real.exp_log (div_pos hcpos hCpos)] at hfi
        rw [hfi]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        unfold crossCuspExp; ring
      rw [hinv]
      have hbump_mul : (bump8 (Real.log (w / X₀)) : ℂ) * dispPhiS ((c : ℝ) / C) = dispPhiS ((c : ℝ) / C) := by
        by_cases hmem : (c : ℝ) / C ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)
        · have hwX : w / X₀ = (Real.sqrt ((m : ℝ) / M₀) * Real.sqrt ((n : ℝ) / N₀)) / ((c : ℝ) / C) := by
            unfold w X₀ q
            rw [Real.sqrt_div hmpos.le, Real.sqrt_div hnpos.le, Real.sqrt_mul hmpos.le, Real.sqrt_mul hMpos.le]
            push_cast
            field_simp [hspos.ne', hCpos.ne', hcpos.ne', (Real.sqrt_pos.mpr hrpos).ne',
              (Real.sqrt_pos.mpr hMpos).ne', (Real.sqrt_pos.mpr hNpos).ne']
          have hsq_lo : 1 / 4 ≤ Real.sqrt ((m : ℝ) / M₀) * Real.sqrt ((n : ℝ) / N₀) := by
            have h1 : 1 / 2 ≤ Real.sqrt ((m : ℝ) / M₀) := by
              rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num]
              exact Real.sqrt_le_sqrt ((le_div_iff₀ hMpos).mpr (by linarith))
            have h2 : 1 / 2 ≤ Real.sqrt ((n : ℝ) / N₀) := by
              rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num]
              exact Real.sqrt_le_sqrt ((le_div_iff₀ hNpos).mpr (by linarith))
            nlinarith
          have hsq_hi : Real.sqrt ((m : ℝ) / M₀) * Real.sqrt ((n : ℝ) / N₀) ≤ 4 := by
            have h1 : Real.sqrt ((m : ℝ) / M₀) ≤ 2 := by
              rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
              exact Real.sqrt_le_sqrt ((div_le_iff₀ hMpos).mpr (by linarith))
            have h2 : Real.sqrt ((n : ℝ) / N₀) ≤ 2 := by
              rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
              exact Real.sqrt_le_sqrt ((div_le_iff₀ hNpos).mpr (by linarith))
            nlinarith [Real.sqrt_nonneg ((m : ℝ) / M₀), Real.sqrt_nonneg ((n : ℝ) / N₀)]
          have hw_lo : Real.exp (-6) ≤ w / X₀ := by
            rw [hwX]
            have h1 : 1 / 10 ≤ (Real.sqrt ((m : ℝ) / M₀) * Real.sqrt ((n : ℝ) / N₀)) / ((c : ℝ) / C) := by
              calc (1 / 10 : ℝ) = (1 / 4) / (5 / 2) := by norm_num
                _ ≤ (Real.sqrt ((m : ℝ) / M₀) * Real.sqrt ((n : ℝ) / N₀)) / ((c : ℝ) / C) :=
                  div_le_div₀ (by positivity) hsq_lo (by linarith [hmem.1]) hmem.2
            have he6 : Real.exp (-6) ≤ 1 / 10 := by
              rw [Real.exp_neg, show (1 / 10 : ℝ) = 10⁻¹ by norm_num, inv_le_inv₀ (Real.exp_pos 6) (by norm_num)]
              have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
              have h6 : (2 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) h2 6
              rw [← Real.exp_nat_mul] at h6; norm_num at h6; linarith
            linarith
          have hw_hi : w / X₀ ≤ Real.exp 6 := by
            rw [hwX]
            have h1 : (Real.sqrt ((m : ℝ) / M₀) * Real.sqrt ((n : ℝ) / N₀)) / ((c : ℝ) / C) ≤ 8 := by
              calc _ ≤ 4 / (1 / 2) := div_le_div₀ (by positivity) hsq_hi (by norm_num) hmem.1
                _ = 8 := by norm_num
            have he6 : (8 : ℝ) ≤ Real.exp 6 := by
              have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
              have h6 : (2 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) h2 6
              rw [← Real.exp_nat_mul] at h6; norm_num at h6; linarith
            linarith
          have hlog_mem : Real.log (w / X₀) ∈ Set.Icc (-6 : ℝ) 6 := by
            have hwpos : 0 < w / X₀ := lt_of_lt_of_le (Real.exp_pos (-6)) hw_lo
            exact ⟨by rw [← Real.log_exp (-6)]; exact Real.log_le_log (Real.exp_pos _) hw_lo,
              by rw [← Real.log_exp 6]; exact Real.log_le_log hwpos hw_hi⟩
          rw [bump8_eq_one hlog_mem, Complex.ofReal_one, one_mul]
        · rw [dispPhiS_apply, dispPhi_eq_zero_of_not_mem hmem, Complex.ofReal_zero, mul_zero]
      calc ((bump8 (Real.log (w / X₀)) : ℂ) * crossCuspExp (-ξ * Real.log ((c : ℝ) / C)) * Kval) * dispPhiS ((c : ℝ) / C)
          = ((bump8 (Real.log (w / X₀)) : ℂ) * dispPhiS ((c : ℝ) / C)) *
              crossCuspExp (-ξ * Real.log ((c : ℝ) / C)) * Kval := by ring
        _ = dispPhiS ((c : ℝ) / C) * crossCuspExp (-ξ * Real.log ((c : ℝ) / C)) * Kval := by rw [hbump_mul]
        _ = _ := by unfold Kval; ring
    · simp only [mul_zero, integral_zero]
  rw [Finset.sum_congr rfl heval_c]
  unfold geomDisp
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right h3_le) fun c hc hnot => ?_
  have hc1 := (Finset.mem_Icc.mp hc).1
  have hc_gt : ⌊3 * C⌋₊ < c := by by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨hc1, by omega⟩)
  have hcR : 3 * C < (c : ℝ) := (Nat.lt_floor_add_one (3 * C)).trans_le (by exact_mod_cast hc_gt)
  have hnot_mem : (c : ℝ) / C ∉ Set.Icc (1 / 2 : ℝ) (5 / 2) := fun hm => by
    have := (div_le_iff₀ hCpos).mp hm.2; linarith
  split_ifs
  · rw [dispPhiS_apply, dispPhi_eq_zero_of_not_mem hnot_mem, Complex.ofReal_zero, zero_mul, zero_mul, zero_div]
  · rfl

end
end Bfi47
