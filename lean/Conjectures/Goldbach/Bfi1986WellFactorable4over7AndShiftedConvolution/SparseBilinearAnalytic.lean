import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.WattSmoothSieve

/-!
Layer 4 (Part 1a): Analytic tools for Pascadi (2024) sparse-Fourier bilinear-difference
exceptional Maass large sieve (`Contract 2`).

Provides:
1. 4th-order Abel summation `seed_osc_pow4`, `smooth_exp_sum_peak4`, and twisted
   exponential derivative bounds `smooth_mul_exp_deriv_bound`.
2. Compactly supported `C²` Fourier inversion `fourier_inv_c2` with quadratic decay
   `‖𝓕 Φ η‖ ≤ 4 * M / (1 + η²)`.
3. `1`-periodization `periodize_lorentz_integral` and finite `(m₁, m₂)` grid estimate
   `lorentz_peak4_integral_le` (avoiding infinite sums completely).
-/

noncomputable section

namespace Bfi47Spec.Bilinear

open Finset Filter MeasureTheory Set FourierTransform Real
open scoped UpperHalfPlane ComplexConjugate BigOperators ContDiff Topology

open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
open Bfi47Spec.Exc
open Bfi47Spec.Sparse
open Bfi47Spec.Weighted
open Bfi47Spec.Watt

/-! ### 1. 4th-order Abel summation and smooth exponential sums -/

/-- Fourth-order Abel summation: extends `R15.seed_osc_sq` from `peak^2` to `peak^4`. -/
theorem seed_osc_pow4 (f : ℤ → ℂ) {a b : ℤ} (hab : a ≤ b)
    (hs : ∀ i ∉ Finset.Icc a b, f i = 0) (θ : ℝ) {D L : ℝ} (hD : 0 ≤ D)
    (hm : ∑ i ∈ Finset.Icc a b, ‖f i‖ ≤ L)
    (hv : D ^ 4 * (∑ i ∈ Finset.Icc (a - 4) b, ‖R15.seedDiff^[4] f i‖) ≤ L) :
    ‖∑ h ∈ Finset.Icc a b, cuspPhase h θ * f h‖ ≤ L * R15.peak D θ ^ 4 := by
  let S (g : ℤ → ℂ) := ∑ h ∈ Finset.Icc (a - 4) b, cuspPhase h θ * g h
  have hS : ‖∑ h ∈ Finset.Icc a b, cuspPhase h θ * f h‖ ≤ L := by
    refine (norm_sum_le _ _).trans ?_
    simpa only [norm_mul, R15.seed_phase_norm, one_mul] using hm
  rcases le_or_gt (D * |θ - (round θ : ℝ)|) 1 with h | h
  · rw [R15.peak, max_eq_left h, inv_one, one_pow, mul_one]
    exact hS
  have he : (∑ h ∈ Finset.Icc a b, cuspPhase h θ * f h) = S f := by
    apply Finset.sum_subset (show Finset.Icc a b ⊆ Finset.Icc (a - 4) b by intro i; simp; omega)
    intro i _ hi
    rw [hs i hi, mul_zero]
  have hzero (k : ℕ) (i : ℤ) (hi : i + (k : ℤ) < a ∨ b < i) : R15.seedDiff^[k] f i = 0 := by
    induction k generalizing i with
    | zero =>
      simp only [Function.iterate_zero, id_eq]
      exact hs i (by simp only [Finset.mem_Icc, not_and_or, not_le]; omega)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change R15.seedDiff^[k] f (i + 1) - R15.seedDiff^[k] f i = 0
      rw [ih (i + 1) (by omega), ih i (by omega), sub_zero]
  have hab' : a - 4 ≤ b := by omega
  have hstep (k : ℕ) (hk : k ≤ 3) :
      (cuspPhase 1 θ - 1) * S (R15.seedDiff^[k] f) =
        (-cuspPhase 1 θ) * S (R15.seedDiff^[k + 1] f) := by
    have h0 := R15.seed_diff_shift (R15.seedDiff^[k] f) hab'
      (hzero k (a - 4) (Or.inl (by omega))) (hzero k (b + 1) (Or.inr (by omega))) θ
    simpa only [S, Function.iterate_succ_apply'] using h0
  have h0 := hstep 0 (by decide)
  have h1 := hstep 1 (by decide)
  have h2 := hstep 2 (by decide)
  have h3 := hstep 3 (by decide)
  simp only [Function.iterate_zero, id_eq] at h0
  have hx : (cuspPhase 1 θ - 1) ^ 4 * S f =
      (-cuspPhase 1 θ) ^ 4 * S (R15.seedDiff^[4] f) := by
    linear_combination
      (cuspPhase 1 θ - 1) ^ 3 * h0 +
      (cuspPhase 1 θ - 1) ^ 2 * (-cuspPhase 1 θ) * h1 +
      (cuspPhase 1 θ - 1) * (-cuspPhase 1 θ) ^ 2 * h2 +
      (-cuspPhase 1 θ) ^ 3 * h3
  have hnorm := congrArg norm hx
  simp only [norm_mul, norm_pow, norm_neg, R15.seed_phase_norm, one_pow, one_mul] at hnorm
  rw [he, R15.peak, max_eq_right h.le, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  rw [mul_pow, mul_left_comm, mul_comm ‖S f‖]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (R15.seed_phase_lower θ) 4) (norm_nonneg (S f)))
    (pow_nonneg hD 4)).trans ?_
  rw [hnorm]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hD 4)).trans ?_
  simpa only [norm_mul, R15.seed_phase_norm, one_mul] using hv

private theorem seedDiff_affine (w : ℝ → ℂ) (p x : ℝ) :
    R15.seedDiff (fun j : ℤ => w (p * (j : ℝ) + x)) =
      fun j : ℤ => (fun u : ℝ => w (u + p) - w u) (p * (j : ℝ) + x) := by
  funext j
  unfold R15.seedDiff
  have harg : p * ((j + 1 : ℤ) : ℝ) + x = p * (j : ℝ) + x + p := by push_cast; ring
  dsimp only
  rw [harg]

theorem seedCtrl_grid4 {w : ℝ → ℂ} {K p : ℝ} (hw : R15.SeedCtrl 4 w K) (hp : 0 ≤ p) (x : ℝ) :
    ∀ i : ℤ, ‖R15.seedDiff^[4] (fun j : ℤ => w (p * (j : ℝ) + x)) i‖ ≤ K * p ^ 4 := by
  let d1 (u : ℝ) : ℂ := w (u + p) - w u
  let d2 (u : ℝ) : ℂ := d1 (u + p) - d1 u
  let d3 (u : ℝ) : ℂ := d2 (u + p) - d2 u
  let d4 (u : ℝ) : ℂ := d3 (u + p) - d3 u
  have h1 : R15.SeedCtrl 3 d1 (K * p) := hw.diff hp
  have h2 : R15.SeedCtrl 2 d2 (K * p * p) := h1.diff hp
  have h3 : R15.SeedCtrl 1 d3 (K * p * p * p) := h2.diff hp
  have h4 : R15.SeedCtrl 0 d4 (K * p * p * p * p) := h3.diff hp
  intro i
  have heq : R15.seedDiff^[4] (fun j : ℤ => w (p * (j : ℝ) + x)) i = d4 (p * (i : ℝ) + x) := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
    rw [seedDiff_affine w p x]
    change R15.seedDiff (R15.seedDiff (R15.seedDiff (fun j : ℤ => d1 (p * (j : ℝ) + x)))) i = _
    rw [seedDiff_affine d1 p x]
    change R15.seedDiff (R15.seedDiff (fun j : ℤ => d2 (p * (j : ℝ) + x))) i = _
    rw [seedDiff_affine d2 p x]
    change R15.seedDiff (fun j : ℤ => d3 (p * (j : ℝ) + x)) i = _
    rw [seedDiff_affine d3 p x]
  rw [heq]
  exact (h4.value _).trans_eq (by ring)

/-- `peak^4` decay for a `C⁴` weight supported on `[B / 2, 2 B]`. -/
theorem smooth_exp_sum_peak4 {W : ℝ → ℂ} {B Kw : ℝ}
    (hB : 1 ≤ B) (hK : 0 ≤ Kw)
    (hW : ContDiff ℝ 4 W)
    (hsupp : ∀ x ∉ Set.Icc (B / 2) (2 * B), W x = 0)
    (hderiv : ∀ k : ℕ, k ≤ 4 → ∀ x, ‖iteratedDeriv k W x‖ ≤ Kw * B ^ (-(k : ℤ)))
    (θ : ℝ) :
    ‖∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, W (h : ℝ) * cuspPhase (h : ℤ) θ‖ ≤
      7 * Kw * B * R15.peak B θ ^ 4 := by
  have hBpos : 0 < B := by linarith
  let Wsc (u : ℝ) : ℂ := W (B * u)
  have hWsc_ctrl : R15.SeedCtrl 4 Wsc Kw := by
    refine ⟨hK, hW.comp (contDiff_const.mul contDiff_id), fun k hk u => ?_⟩
    unfold Wsc
    rw [iteratedDeriv_comp_const_smul (hW.of_le (Nat.cast_le.mpr hk)), norm_smul, norm_pow,
      Real.norm_of_nonneg hBpos.le]
    have hd := hderiv k hk (B * u)
    have hmul : B ^ k * (Kw * B ^ (-(k : ℤ))) = Kw := by
      rw [mul_left_comm, ← zpow_natCast B k, ← zpow_add₀ hBpos.ne', add_neg_cancel, zpow_zero, mul_one]
    exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq hmul
  let f (i : ℤ) : ℂ := Wsc ((1 / B) * (i : ℝ) + 0)
  have hf_eq (i : ℤ) : f i = W (i : ℝ) := by
    unfold f Wsc
    congr 1
    field_simp [hBpos.ne']
    ring
  let aZ : ℤ := 1
  let bZ : ℤ := (⌊2 * B⌋₊ : ℤ)
  have h2B_ge1 : (1 : ℕ) ≤ ⌊2 * B⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hab : aZ ≤ bZ := by change (1 : ℤ) ≤ (⌊2 * B⌋₊ : ℤ); exact_mod_cast h2B_ge1
  have hf_supp (i : ℤ) (hi : i ∉ Finset.Icc aZ bZ) : f i = 0 := by
    rw [hf_eq]
    apply hsupp
    intro hmem
    apply hi
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · have hi_pos : (0 : ℝ) < (i : ℝ) := by linarith [hmem.1]
      have : (0 : ℤ) < i := by exact_mod_cast hi_pos
      change (1 : ℤ) ≤ i; omega
    · have hi_nn : 0 ≤ i := by
        have : (0 : ℝ) < (i : ℝ) := by linarith [hmem.1]
        exact_mod_cast this.le
      have hnat : i.toNat ≤ ⌊2 * B⌋₊ := Nat.le_floor (by
        have hcast : (i.toNat : ℝ) = (i : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hi_nn
        linarith [hmem.2])
      have : (i.toNat : ℤ) = i := Int.toNat_of_nonneg hi_nn
      change i ≤ (⌊2 * B⌋₊ : ℤ); omega
  have hsum_eq :
      (∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, W (h : ℝ) * cuspPhase (h : ℤ) θ) =
        ∑ i ∈ Finset.Icc aZ bZ, cuspPhase i θ * f i := by
    refine Finset.sum_bij (fun h _ => (h : ℤ)) ?_ ?_ ?_ ?_
    · intro h hh
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hh
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · change (1 : ℤ) ≤ (h : ℤ); exact_mod_cast h1
      · change (h : ℤ) ≤ (⌊2 * B⌋₊ : ℤ); exact_mod_cast h2
    · intro _ _ _ _ heq; exact Int.ofNat_injective heq
    · intro i hi
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
      change (1 : ℤ) ≤ i at h1
      change i ≤ (⌊2 * B⌋₊ : ℤ) at h2
      refine ⟨i.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_of_nonneg (by omega)⟩
    · intro h _
      rw [hf_eq, Int.cast_natCast, mul_comm]
  rw [hsum_eq]
  refine seed_osc_pow4 f hab hf_supp θ hBpos.le ?_ ?_
  · have hcard : ((Finset.Icc aZ bZ).card : ℝ) ≤ 2 * B := by
      have hc : (Finset.Icc aZ bZ).card = ⌊2 * B⌋₊ := by
        rw [Int.card_Icc]; dsimp [aZ, bZ]; omega
      rw [hc]
      exact Nat.floor_le (by linarith)
    calc
      ∑ i ∈ Finset.Icc aZ bZ, ‖f i‖ ≤ ∑ _i ∈ Finset.Icc aZ bZ, Kw :=
        Finset.sum_le_sum fun i _ => hWsc_ctrl.value _
      _ = ((Finset.Icc aZ bZ).card : ℝ) * Kw := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * B) * Kw := mul_le_mul_of_nonneg_right hcard hK
      _ ≤ 7 * Kw * B := by nlinarith
  · have hcard : ((Finset.Icc (aZ - 4) bZ).card : ℝ) ≤ 6 * B := by
      have hc : (Finset.Icc (aZ - 4) bZ).card = ⌊2 * B⌋₊ + 4 := by
        rw [Int.card_Icc]; dsimp [aZ, bZ]; omega
      rw [hc]
      push_cast
      have hf2 : (⌊2 * B⌋₊ : ℝ) ≤ 2 * B := Nat.floor_le (by linarith)
      linarith
    have hgrid := seedCtrl_grid4 hWsc_ctrl (show 0 ≤ 1 / B by positivity) 0
    calc
      B ^ 4 * ∑ i ∈ Finset.Icc (aZ - 4) bZ, ‖R15.seedDiff^[4] f i‖
          ≤ B ^ 4 * ∑ _i ∈ Finset.Icc (aZ - 4) bZ, Kw * (1 / B) ^ 4 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hgrid i) (by positivity)
      _ = ((Finset.Icc (aZ - 4) bZ).card : ℝ) * Kw := by
        rw [Finset.sum_const, nsmul_eq_mul]
        field_simp [hBpos.ne']
      _ ≤ (6 * B) * Kw := mul_le_mul_of_nonneg_right hcard hK
      _ ≤ 7 * Kw * B := by nlinarith

/-- `k`-th derivative of a complex linear exponential `x ↦ exp (c * x)`. -/
theorem iteratedDeriv_cexp_linear (c : ℂ) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ => Complex.exp (c * (t : ℂ))) x =
      c ^ k * Complex.exp (c * (x : ℂ)) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv k (fun t : ℝ => Complex.exp (c * (t : ℂ))) =
        fun t : ℝ => c ^ k * Complex.exp (c * (t : ℂ)) := funext ih
    rw [heq]
    have hd : HasDerivAt (fun t : ℝ => c ^ k * Complex.exp (c * (t : ℂ)))
        (c ^ k * (Complex.exp (c * (x : ℂ)) * c)) x := by
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      exact h1.cexp.const_mul (c ^ k)
    rw [hd.deriv]
    ring

/-- Multiplying a smooth weight `W` by `exp (2π i γ x)` preserves `C^n` and inflates
`M^(-k)` derivative bounds by `(1 + 7 * M * |γ|)^n`. -/
theorem smooth_mul_exp_deriv_bound {W : ℝ → ℂ} {M K γ : ℝ} {n : ℕ}
    (hM : 1 ≤ M) (hK : 0 ≤ K) (hW : ContDiff ℝ n W)
    (hderiv : ∀ k : ℕ, k ≤ n → ∀ x, ‖iteratedDeriv k W x‖ ≤ K * M ^ (-(k : ℤ))) :
    let W' : ℝ → ℂ := fun x => W x * Complex.exp (2 * ↑Real.pi * Complex.I * (γ : ℂ) * (x : ℂ))
    ContDiff ℝ n W' ∧
    ∀ k : ℕ, k ≤ n → ∀ x,
      ‖iteratedDeriv k W' x‖ ≤ (K * (1 + 7 * M * |γ|) ^ n) * M ^ (-(k : ℤ)) := by
  intro W'
  have hMpos : 0 < M := by linarith
  set c : ℂ := 2 * ↑Real.pi * Complex.I * (γ : ℂ)
  let E (x : ℝ) : ℂ := Complex.exp (c * (x : ℂ))
  have hE_sm : ContDiff ℝ ∞ E :=
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hW'_eq : W' = W * E := by
    funext x; simp [W', E, c, Pi.mul_apply]
  have hE_norm (x : ℝ) : ‖E x‖ = 1 := by
    unfold E c
    have hre : ((2 * ↑Real.pi * Complex.I * (γ : ℂ) * (x : ℂ)) : ℂ).re = 0 := by
      simp [Complex.mul_re]
    rw [Complex.norm_exp, hre, Real.exp_zero]
  have hc_norm : ‖c‖ ≤ 7 * |γ| := by
    unfold c
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one, abs_of_pos Real.pi_pos]
    have hpi : Real.pi < 7 / 2 := by linarith [Real.pi_lt_d2]
    nlinarith [abs_nonneg γ]
  refine ⟨hW'_eq ▸ hW.mul (hE_sm.of_le (by simp)), fun k hk x => ?_⟩
  rw [hW'_eq, iteratedDeriv_mul ((hW.of_le (Nat.cast_le.mpr hk)).contDiffAt)
    ((hE_sm.of_le (by simp)).contDiffAt)]
  refine (norm_sum_le _ _).trans ?_
  have hterm (j : ℕ) (hj : j ∈ Finset.range (k + 1)) :
      ‖(k.choose j : ℂ) * iteratedDeriv j W x * iteratedDeriv (k - j) E x‖ ≤
        ((k.choose j : ℝ) * (7 * M * |γ|) ^ (k - j)) * (K * M ^ (-(k : ℤ))) := by
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [iteratedDeriv_cexp_linear, norm_mul, norm_mul, norm_mul, norm_pow, hE_norm, mul_one,
      Complex.norm_natCast]
    have hWj := hderiv j (hjk.trans hk) x
    have hcj : ‖c‖ ^ (k - j) ≤ (7 * |γ|) ^ (k - j) :=
      pow_le_pow_left₀ (norm_nonneg _) hc_norm _
    have hpow_eq : M ^ (-(j : ℤ)) = M ^ (k - j) * M ^ (-(k : ℤ)) := by
      rw [← zpow_natCast M (k - j), ← zpow_add₀ hMpos.ne']
      congr 1
      omega
    calc
      (k.choose j : ℝ) * ‖iteratedDeriv j W x‖ * ‖c‖ ^ (k - j)
          ≤ (k.choose j : ℝ) * (K * M ^ (-(j : ℤ))) * (7 * |γ|) ^ (k - j) := by gcongr
      _ = (k.choose j : ℝ) * (K * (M ^ (k - j) * M ^ (-(k : ℤ)))) * (7 * |γ|) ^ (k - j) := by
        rw [hpow_eq]
      _ = ((k.choose j : ℝ) * (7 * M * |γ|) ^ (k - j)) * (K * M ^ (-(k : ℤ))) := by
        rw [show (7 * M * |γ|) ^ (k - j) = M ^ (k - j) * (7 * |γ|) ^ (k - j) by
          rw [← mul_pow]; congr 1; ring]
        ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hbinom :
      (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (7 * M * |γ|) ^ (k - j)) =
        (1 + 7 * M * |γ|) ^ k := by
    have h := add_pow (1 : ℝ) (7 * M * |γ|) k
    rw [h]
    refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
  rw [hbinom]
  have h1le : 1 ≤ 1 + 7 * M * |γ| := by
    have : 0 ≤ 7 * M * |γ| := by positivity
    linarith
  have hpow : (1 + 7 * M * |γ|) ^ k ≤ (1 + 7 * M * |γ|) ^ n :=
    pow_le_pow_right₀ h1le hk
  calc
    (1 + 7 * M * |γ|) ^ k * (K * M ^ (-(k : ℤ)))
        ≤ (1 + 7 * M * |γ|) ^ n * (K * M ^ (-(k : ℤ))) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = (K * (1 + 7 * M * |γ|) ^ n) * M ^ (-(k : ℤ)) := by ring

/-! ### 2. `C²` compactly-supported Fourier inversion and quadratic decay -/

/-- Quadratic decay `‖𝓕 Φ η‖ ≤ 4 * M / (1 + η²)` for a `C²` function supported on `[1/2, 2]`. -/
theorem fourier_c2_decay {Φ : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hΦ : ContDiff ℝ 2 Φ)
    (hsupp : ∀ t ∉ Set.Icc (1 / 2 : ℝ) 2, Φ t = 0)
    (hderiv : ∀ k : ℕ, k ≤ 2 → ∀ t, ‖iteratedDeriv k Φ t‖ ≤ M) (η : ℝ) :
    ‖𝓕 Φ η‖ ≤ 4 * M / (1 + η ^ 2) := by
  have hΦ0 : ∀ t, ‖Φ t‖ ≤ M := fun t => by
    simpa [iteratedDeriv_zero] using hderiv 0 (by decide) t
  have hΦ1 : ∀ t, ‖deriv Φ t‖ ≤ M := fun t => by
    simpa [iteratedDeriv_one] using hderiv 1 (by decide) t
  have hΦ2 : ∀ t, ‖deriv (deriv Φ) t‖ ≤ M := fun t => by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hderiv 2 (by decide) t
  have hsupp_deriv : ∀ t ∉ Set.Icc (1 / 2 : ℝ) 2, deriv Φ t = 0 := by
    intro t ht
    have hloc : Φ =ᶠ[𝓝 t] 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with u hu
      exact hsupp u hu
    simpa [Pi.zero_def] using hloc.deriv_eq
  have hsupp_deriv2 : ∀ t ∉ Set.Icc (1 / 2 : ℝ) 2, deriv (deriv Φ) t = 0 := by
    intro t ht
    have hloc : deriv Φ =ᶠ[𝓝 t] 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with u hu
      exact hsupp_deriv u hu
    simpa [Pi.zero_def] using hloc.deriv_eq
  have hbound_int {g : ℝ → ℂ} (hg : Continuous g) (hgs : ∀ t ∉ Set.Icc (1 / 2 : ℝ) 2, g t = 0)
      (hgb : ∀ t, ‖g t‖ ≤ M) : Integrable g ∧ ‖∫ t : ℝ, g t‖ ≤ (3 / 2 : ℝ) * M := by
    have hcs : HasCompactSupport g :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun t ht => by
        by_contra hnot; exact ht (hgs t hnot)
    refine ⟨hg.integrable_of_hasCompactSupport hcs, ?_⟩
    have hind : g = Set.indicator (Set.Icc (1 / 2 : ℝ) 2) g := by
      funext t
      by_cases ht : t ∈ Set.Icc (1 / 2 : ℝ) 2
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht, hgs t ht]
    rw [hind, integral_indicator measurableSet_Icc]
    have hvol : volume.real (Set.Icc (1 / 2 : ℝ) 2) = 3 / 2 := by
      rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; norm_num
    refine (norm_setIntegral_le_of_norm_le_const
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) (fun t _ => hgb t)).trans_eq ?_
    rw [hvol, mul_comm]
  let eη (t : ℝ) : ℂ := Complex.exp (↑(-2 * Real.pi * (t * η)) * Complex.I)
  have heη_norm (t : ℝ) : ‖eη t‖ = 1 := by
    unfold eη
    rw [Complex.norm_exp_ofReal_mul_I]
  have heη_cont : Continuous eη := by
    unfold eη; fun_prop
  have hF_eq : 𝓕 Φ η = ∫ t : ℝ, eη t * Φ t := by
    rw [Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    change Complex.exp (↑(-2 * Real.pi * (η * t)) * Complex.I) * Φ t = eη t * Φ t
    simp only [eη, mul_comm t η]
  have hbase : ‖𝓕 Φ η‖ ≤ (3 / 2 : ℝ) * M := by
    rw [hF_eq]
    exact (hbound_int (heη_cont.mul hΦ.continuous) (fun t ht => by simp [hsupp t ht])
      (fun t => by change ‖eη t * Φ t‖ ≤ M; rw [norm_mul, heη_norm, one_mul]; exact hΦ0 t)).2
  by_cases hη : |η| ≤ 1
  · have h12 : 1 + η ^ 2 ≤ 2 := by
      have hsq : η ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg η]
      linarith
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  · push Not at hη
    have hη_ne : η ≠ 0 := by
      intro h0; subst h0; simp at hη; linarith
    set c : ℂ := ↑(-2 * Real.pi * η) * Complex.I
    have hc_ne : c ≠ 0 := by
      unfold c
      exact mul_ne_zero
        (Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hη_ne))
        Complex.I_ne_zero
    have heη_deriv (t : ℝ) : HasDerivAt (fun u : ℝ => c⁻¹ * eη u) (eη t) t := by
      have h1 : HasDerivAt (fun u : ℝ => c * (u : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      have h1e := h1.cexp
      have heq_fn : (fun u : ℝ => Complex.exp (c * (u : ℂ))) = eη := by
        funext u; unfold eη c; congr 1; push_cast; ring
      rw [heq_fn] at h1e
      have h2 := h1e.const_mul c⁻¹
      convert h2 using 1
      rw [← heq_fn]
      field_simp [hc_ne]
    have hsm1 : ContDiff ℝ 1 (deriv Φ) :=
      (contDiff_succ_iff_deriv (n := 1)).mp hΦ |>.2.2
    have hΦ_deriv (t : ℝ) : HasDerivAt Φ (deriv Φ t) t :=
      (hΦ.differentiable (by decide) t).hasDerivAt
    have hΦ1_deriv (t : ℝ) : HasDerivAt (deriv Φ) (deriv (deriv Φ) t) t :=
      (hsm1.differentiable (by decide) t).hasDerivAt
    have hcont2 : Continuous (deriv (deriv Φ)) := hsm1.continuous_deriv le_rfl
    have hint_g {g : ℝ → ℂ} (hg : Continuous g) (hgs : ∀ t ∉ Set.Icc (1 / 2 : ℝ) 2, g t = 0) :
        Integrable (g * eη) ∧ Integrable (g * fun u => c⁻¹ * eη u) := by
      have h1 : HasCompactSupport (g * eη) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 2)) fun t ht => by
          by_contra hnot; exact ht (by simp [Pi.mul_apply, hgs t hnot])
      have h2 : HasCompactSupport (g * fun u => c⁻¹ * eη u) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 2)) fun t ht => by
          by_contra hnot; exact ht (by simp [Pi.mul_apply, hgs t hnot])
      exact ⟨(hg.mul heη_cont).integrable_of_hasCompactSupport h1,
        (hg.mul (continuous_const.mul heη_cont)).integrable_of_hasCompactSupport h2⟩
    have hibp1 : (∫ t : ℝ, Φ t * eη t) = - ∫ t : ℝ, deriv Φ t * (c⁻¹ * eη t) :=
      integral_mul_deriv_eq_deriv_mul_of_integrable
        (fun t _ => hΦ_deriv t) (fun t _ => heη_deriv t)
        (hint_g hΦ.continuous hsupp).1 (hint_g hsm1.continuous hsupp_deriv).2
        (hint_g hΦ.continuous hsupp).2
    have hibp2 : (∫ t : ℝ, deriv Φ t * eη t) = - ∫ t : ℝ, deriv (deriv Φ) t * (c⁻¹ * eη t) :=
      integral_mul_deriv_eq_deriv_mul_of_integrable
        (fun t _ => hΦ1_deriv t) (fun t _ => heη_deriv t)
        (hint_g hsm1.continuous hsupp_deriv).1 (hint_g hcont2 hsupp_deriv2).2
        (hint_g hsm1.continuous hsupp_deriv).2
    have hF_ibp : 𝓕 Φ η = (c⁻¹) ^ 2 * ∫ t : ℝ, eη t * deriv (deriv Φ) t := by
      rw [hF_eq]
      have hcomm1 : (∫ t : ℝ, eη t * Φ t) = ∫ t : ℝ, Φ t * eη t :=
        integral_congr_ae (Eventually.of_forall fun t => mul_comm _ _)
      rw [hcomm1, hibp1]
      have hpull1 : (∫ t : ℝ, deriv Φ t * (c⁻¹ * eη t)) = c⁻¹ * ∫ t : ℝ, deriv Φ t * eη t := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun t => by ring)
      rw [hpull1, hibp2]
      have hpull2 :
          (∫ t : ℝ, deriv (deriv Φ) t * (c⁻¹ * eη t)) =
            c⁻¹ * ∫ t : ℝ, eη t * deriv (deriv Φ) t := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun t => by ring)
      rw [hpull2]
      ring
    have hbd2 : ‖∫ t : ℝ, eη t * deriv (deriv Φ) t‖ ≤ (3 / 2 : ℝ) * M :=
      (hbound_int (heη_cont.mul hcont2) (fun t ht => by simp [hsupp_deriv2 t ht])
        (fun t => by
          change ‖eη t * deriv (deriv Φ) t‖ ≤ M
          rw [norm_mul, heη_norm, one_mul]; exact hΦ2 t)).2
    have hc_norm : ‖c‖ = 2 * Real.pi * |η| := by
      unfold c
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
    have hdecay : ‖𝓕 Φ η‖ ≤ (3 / 2 : ℝ) * M / (4 * Real.pi ^ 2 * η ^ 2) := by
      rw [hF_ibp, norm_mul, norm_pow, norm_inv, hc_norm]
      have hsq : (2 * Real.pi * |η|) ^ 2 = 4 * Real.pi ^ 2 * η ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs]; ring
      rw [inv_pow, hsq, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hbd2 (by positivity)
    have h4pi2 : (36 : ℝ) ≤ 4 * Real.pi ^ 2 := by
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      nlinarith
    have h12 : 1 + η ^ 2 ≤ 2 * η ^ 2 := by
      have hsq : 1 < η ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg η]
      linarith
    refine hdecay.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hη2 : 0 ≤ η ^ 2 := sq_nonneg η
    have hpi_η : 36 * η ^ 2 ≤ 4 * Real.pi ^ 2 * η ^ 2 := by nlinarith
    have hM12 : 3 / 2 * M * (1 + η ^ 2) ≤ 3 * M * η ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hpi_η hM]

/-- Fourier inversion for a `C²` function supported on `[1/2, 2]`. -/
theorem fourier_inv_c2 {Φ : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hΦ : ContDiff ℝ 2 Φ)
    (hsupp : ∀ t ∉ Set.Icc (1 / 2 : ℝ) 2, Φ t = 0)
    (hderiv : ∀ k : ℕ, k ≤ 2 → ∀ t, ‖iteratedDeriv k Φ t‖ ≤ M) :
    Integrable (𝓕 Φ) ∧
    ∀ t : ℝ, Φ t = ∫ η : ℝ, Complex.exp (↑(2 * Real.pi * (η * t)) * Complex.I) * (𝓕 Φ η) := by
  have hΦ_int : Integrable Φ := by
    have hcs : HasCompactSupport Φ :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun t ht => by
        by_contra hnot; exact ht (hsupp t hnot)
    exact hΦ.continuous.integrable_of_hasCompactSupport hcs
  have hF_cont : Continuous (𝓕 Φ) :=
    VectorFourier.fourierIntegral_continuous continuous_fourierChar (innerSL ℝ).continuous₂ hΦ_int
  have hF_int : Integrable (𝓕 Φ) := by
    refine (integrable_inv_one_add_sq.const_mul (4 * M)).mono' hF_cont.aestronglyMeasurable
      (Eventually.of_forall fun η => ?_)
    simpa [div_eq_mul_inv] using fourier_c2_decay hM hΦ hsupp hderiv η
  refine ⟨hF_int, fun t => ?_⟩
  have hinv := congrFun (hΦ.continuous.fourierInv_fourier_eq hΦ_int hF_int) t
  rw [← hinv, Real.fourierInv_eq']
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  change Complex.exp (↑(2 * Real.pi * (t * η)) * Complex.I) * 𝓕 Φ η =
    Complex.exp (↑(2 * Real.pi * (η * t)) * Complex.I) * 𝓕 Φ η
  rw [mul_comm t η]

/-! ### 3. `1`-periodization and finite `(m₁, m₂)` grid bound for the `ξ`-integral -/

private theorem tsum_inv_sq_ge_two_le_one :
    Summable (fun n : ℕ => (((n + 2 : ℕ) : ℝ) ^ 2)⁻¹) ∧
    (∑' n : ℕ, (((n + 2 : ℕ) : ℝ) ^ 2)⁻¹) ≤ 1 := by
  have htel (N : ℕ) :
      (∑ n ∈ Finset.range N, (((n + 1 : ℝ) * (n + 2 : ℝ))⁻¹)) = 1 - ((N + 1 : ℝ))⁻¹ := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : (N + 1 : ℝ) ≠ 0 := by positivity
      have h2 : (N + 2 : ℝ) ≠ 0 := by positivity
      field_simp [h1, h2]
      push_cast
      ring
  have hsum_tel : HasSum (fun n : ℕ => ((n + 1 : ℝ) * (n + 2 : ℝ))⁻¹) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity)]
    have heq : (fun N : ℕ => ∑ n ∈ Finset.range N, ((n + 1 : ℝ) * (n + 2 : ℝ))⁻¹) =
        fun N : ℕ => (1 : ℝ) - ((N + 1 : ℝ))⁻¹ := funext htel
    rw [heq]
    have ht0 : Tendsto (fun N : ℕ => ((N + 1 : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub ht0
  have hle (n : ℕ) : (((n + 2 : ℕ) : ℝ) ^ 2)⁻¹ ≤ ((n + 1 : ℝ) * (n + 2 : ℝ))⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    push_cast
    nlinarith
  have hsm : Summable (fun n : ℕ => (((n + 2 : ℕ) : ℝ) ^ 2)⁻¹) :=
    hsum_tel.summable.of_nonneg_of_le (fun _ => by positivity) hle
  exact ⟨hsm, (hsm.tsum_le_tsum hle hsum_tel.summable).trans_eq hsum_tel.tsum_eq⟩

private theorem lorentz_tail_pointwise {N₀ t : ℝ} (hN : 1 ≤ N₀) (ht : |t| ≤ 1 / 2)
    {j : ℤ} (hj : 2 ≤ |j|) :
    (1 + (N₀ * (t + (j : ℝ))) ^ 2)⁻¹ ≤
      5 * (1 + (N₀ * t) ^ 2)⁻¹ * ((j : ℝ) ^ 2)⁻¹ := by
  have hbase_le : 1 + (N₀ * t) ^ 2 ≤ (5 / 4 : ℝ) * N₀ ^ 2 := by
    have ht2 : t ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
    have hN2 : 1 ≤ N₀ ^ 2 := by nlinarith
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left ht2 (sq_nonneg N₀)]
  have hjR : (2 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast hj
  have hdist : |(j : ℝ)| / 2 ≤ |t + (j : ℝ)| := by
    have h1 : |(j : ℝ)| - |t| ≤ |t + (j : ℝ)| := by
      have := abs_sub_abs_le_abs_sub (j : ℝ) (-t)
      simpa [sub_neg_eq_add, add_comm] using this
    linarith
  have hsq : (j : ℝ) ^ 2 / 4 ≤ (t + (j : ℝ)) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hdist 2
    rw [div_pow, sq_abs, sq_abs] at h1
    simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using h1
  have hmul : N₀ ^ 2 * ((j : ℝ) ^ 2 / 4) ≤ 1 + (N₀ * (t + (j : ℝ))) ^ 2 := by
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg N₀)]
  have hstep : (j : ℝ) ^ 2 * (1 + (N₀ * t) ^ 2) ≤ 5 * (1 + (N₀ * (t + (j : ℝ))) ^ 2) := by
    have hj2 : 0 ≤ (j : ℝ) ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hbase_le hj2]
  have hj2_pos : 0 < (j : ℝ) ^ 2 := by rw [← sq_abs]; positivity
  have hpos_d : 0 < (j : ℝ) ^ 2 * (1 + (N₀ * t) ^ 2) := by positivity
  rw [mul_assoc, ← mul_inv, mul_comm ((1 + (N₀ * t) ^ 2)), ← div_eq_mul_inv]
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hpos_d]
  linarith

/-- Summability and `≤ 13 * (1 + (N₀ t)²)⁻¹` bound for the integer shifts of the Lorentzian kernel. -/
private theorem tsum_lorentz_shift_le {N₀ t : ℝ} (hN : 1 ≤ N₀) (ht : |t| ≤ 1 / 2) :
    Summable (fun j : ℤ => (1 + (N₀ * (t + (j : ℝ))) ^ 2)⁻¹) ∧
    (∑' j : ℤ, (1 + (N₀ * (t + (j : ℝ))) ^ 2)⁻¹) ≤ 13 * (1 + (N₀ * t) ^ 2)⁻¹ := by
  let f (j : ℤ) : ℝ := (1 + (N₀ * (t + (j : ℝ))) ^ 2)⁻¹
  have hinv2 : Summable (fun n : ℕ => (((n + 2 : ℕ) : ℝ) ^ 2)⁻¹) :=
    tsum_inv_sq_ge_two_le_one.1
  have htail_pos (n : ℕ) : f ((n + 2 : ℕ) : ℤ) ≤
      5 * (1 + (N₀ * t) ^ 2)⁻¹ * (((n + 2 : ℕ) : ℝ) ^ 2)⁻¹ := by
    have habs : (2 : ℤ) ≤ |((n + 2 : ℕ) : ℤ)| := by rw [abs_of_nonneg (by omega)]; omega
    simpa [f] using lorentz_tail_pointwise hN ht habs
  have htail_neg (n : ℕ) : f (-((n + 2 : ℕ) : ℤ)) ≤
      5 * (1 + (N₀ * t) ^ 2)⁻¹ * (((n + 2 : ℕ) : ℝ) ^ 2)⁻¹ := by
    have habs : (2 : ℤ) ≤ |-((n + 2 : ℕ) : ℤ)| := by rw [abs_neg, abs_of_nonneg (by omega)]; omega
    have h := lorentz_tail_pointwise hN ht habs
    exact h.trans_eq (by congr 2; push_cast; ring)
  have hsum_nat2 : Summable (fun n : ℕ => f ((n + 2 : ℕ) : ℤ)) :=
    (hinv2.mul_left _).of_nonneg_of_le (fun _ => by unfold f; positivity) htail_pos
  have hsum_neg2 : Summable (fun n : ℕ => f (-((n + 2 : ℕ) : ℤ))) :=
    (hinv2.mul_left _).of_nonneg_of_le (fun _ => by unfold f; positivity) htail_neg
  have hsum_nat : Summable (fun n : ℕ => f (n : ℤ)) :=
    (summable_nat_add_iff 2).mp hsum_nat2
  have hsum_neg1 : Summable (fun n : ℕ => f (-(n : ℤ) - 1)) := by
    have hrew : (fun n : ℕ => f (-((n + 1 : ℕ) : ℤ) - 1)) = fun n : ℕ => f (-((n + 2 : ℕ) : ℤ)) := by
      funext n; congr 1
    exact (summable_nat_add_iff 1).mp (hrew ▸ hsum_neg2)
  have hsum_neg_all : Summable (fun n : ℕ => f (-(n : ℤ))) := by
    have hrew : (fun n : ℕ => f (-((n + 1 : ℕ) : ℤ))) = fun n : ℕ => f (-(n : ℤ) - 1) := by
      funext n; congr 1; omega
    exact (summable_nat_add_iff 1).mp (hrew ▸ hsum_neg1)
  have hsum_int : Summable f :=
    summable_int_iff_summable_nat_and_neg.mpr ⟨hsum_nat, hsum_neg_all⟩
  have hpm1 (j : ℤ) (hj : |j| = 1) : f j ≤ (1 + (N₀ * t) ^ 2)⁻¹ := by
    have hjR : |(j : ℝ)| = 1 := by exact_mod_cast hj
    have hdist : |t| ≤ |t + (j : ℝ)| := by
      have h1 : |(j : ℝ)| - |t| ≤ |t + (j : ℝ)| := by
        have := abs_sub_abs_le_abs_sub (j : ℝ) (-t)
        simpa [sub_neg_eq_add, add_comm] using this
      linarith
    refine inv_anti₀ (by positivity) ?_
    have hsq : t ^ 2 ≤ (t + (j : ℝ)) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg t) hdist 2
    rw [mul_pow, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg N₀)]
  have htsum_eq :
      (∑' j : ℤ, f j) =
        f 0 + f 1 + f (-1) +
          (∑' n : ℕ, f ((n + 2 : ℕ) : ℤ)) +
          (∑' n : ℕ, f (-((n + 2 : ℕ) : ℤ))) := by
    have h1 : (∑' j : ℤ, f j) = (∑' n : ℕ, f (n : ℤ)) + ∑' n : ℕ, f (-(n : ℤ) - 1) := by
      have h' := tsum_of_nat_of_neg_add_one hsum_nat (by
        have hrew : (fun n : ℕ => f (-((n : ℤ) + 1))) = fun n : ℕ => f (-(n : ℤ) - 1) := by
          funext n; congr 1; ring
        rwa [hrew])
      have hrew2 : (∑' n : ℕ, f (-((n : ℤ) + 1))) = ∑' n : ℕ, f (-(n : ℤ) - 1) :=
        tsum_congr fun n => by congr 1; ring
      linarith
    have hpos_split : (∑' n : ℕ, f (n : ℤ)) = f 0 + f 1 + ∑' n : ℕ, f ((n + 2 : ℕ) : ℤ) := by
      rw [hsum_nat.tsum_eq_zero_add]
      have h1' : Summable (fun n : ℕ => f ((n + 1 : ℕ) : ℤ)) := (summable_nat_add_iff 1).mpr hsum_nat
      rw [h1'.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zero_add, Nat.cast_one, add_assoc]
    have hneg_split :
        (∑' n : ℕ, f (-(n : ℤ) - 1)) = f (-1) + ∑' n : ℕ, f (-((n + 2 : ℕ) : ℤ)) := by
      rw [hsum_neg1.tsum_eq_zero_add]
      have h0 : f (-(0 : ℤ) - 1) = f (-1) := by congr 1
      have ht' : (∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ) - 1)) = ∑' n : ℕ, f (-((n + 2 : ℕ) : ℤ)) :=
        tsum_congr fun n => by congr 1
      simp only [Nat.cast_zero, h0, ht']
    rw [h1, hpos_split, hneg_split]
    ring
  have htail_pos_le : (∑' n : ℕ, f ((n + 2 : ℕ) : ℤ)) ≤ 5 * (1 + (N₀ * t) ^ 2)⁻¹ := by
    refine (hsum_nat2.tsum_le_tsum htail_pos (hinv2.mul_left _)).trans ?_
    rw [tsum_mul_left]
    exact mul_le_of_le_one_right (by positivity) tsum_inv_sq_ge_two_le_one.2
  have htail_neg_le : (∑' n : ℕ, f (-((n + 2 : ℕ) : ℤ))) ≤ 5 * (1 + (N₀ * t) ^ 2)⁻¹ := by
    refine (hsum_neg2.tsum_le_tsum htail_neg (hinv2.mul_left _)).trans ?_
    rw [tsum_mul_left]
    exact mul_le_of_le_one_right (by positivity) tsum_inv_sq_ge_two_le_one.2
  refine ⟨hsum_int, ?_⟩
  have hf0 : f 0 = (1 + (N₀ * t) ^ 2)⁻¹ := by simp [f]
  have hf1 : f 1 ≤ (1 + (N₀ * t) ^ 2)⁻¹ := hpm1 1 (by decide)
  have hfm1 : f (-1) ≤ (1 + (N₀ * t) ^ 2)⁻¹ := hpm1 (-1) (by decide)
  change (∑' j : ℤ, f j) ≤ 13 * (1 + (N₀ * t) ^ 2)⁻¹
  linarith

/-- Folding an integral over `ℝ` of `(1 + (N₀ (ξ - t₀))²)⁻¹ * g ξ` for a `1`-periodic
nonnegative continuous function `g` onto the unit interval `[t₀ - 1/2, t₀ + 1/2]`. -/
theorem periodize_lorentz_integral {N₀ t₀ : ℝ} (hN : 1 ≤ N₀) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_nn : ∀ ξ, 0 ≤ g ξ) (hg_per : ∀ ξ, ∀ j : ℤ, g (ξ + (j : ℝ)) = g ξ) :
    (∫ ξ : ℝ, (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ * g ξ) ≤
      13 * ∫ ξ in Set.Icc (t₀ - 1 / 2) (t₀ + 1 / 2), (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ * g ξ := by
  have hNpos : 0 < N₀ := by linarith
  obtain ⟨Mg, hMg⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn
    hg_cont.continuousOn
  have hg_bd (ξ : ℝ) : g ξ ≤ max 0 Mg := by
    have hfr : Int.fract ξ ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg ξ, (Int.fract_lt_one ξ).le⟩
    have hper : g ξ = g (Int.fract ξ) := by
      have : ξ = Int.fract ξ + (⌊ξ⌋ : ℝ) := by unfold Int.fract; ring
      conv_lhs => rw [this]
      exact hg_per _ _
    rw [hper]
    have hb := hMg (Int.fract ξ) hfr
    rw [Real.norm_of_nonneg (hg_nn _)] at hb
    exact hb.trans (le_max_right _ _)
  have hint_full : Integrable (fun ξ : ℝ => (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ * g ξ) := by
    have hlor : Integrable (fun ξ : ℝ => (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹) := by
      have h1 : Integrable (fun u : ℝ => (1 + (N₀ * u) ^ 2)⁻¹) := by
        simpa [mul_pow] using integrable_inv_one_add_mul_sq hNpos.ne'
      exact h1.comp_sub_right t₀
    refine (hlor.mul_const (max 0 Mg)).mono'
      ((continuous_const.add ((continuous_const.mul (continuous_id.sub continuous_const)).pow 2)).inv₀
        (fun _ => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))) |>.mul hg_cont).aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hg_nn ξ))]
    exact mul_le_mul_of_nonneg_left (hg_bd ξ) (by positivity)
  have hshift_L :
      (∫ ξ : ℝ, (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ * g ξ) =
        ∫ t : ℝ, (1 + (N₀ * t) ^ 2)⁻¹ * g (t₀ + t) := by
    have h := integral_add_left_eq_self (μ := volume)
      (fun u : ℝ => (1 + (N₀ * (u - t₀)) ^ 2)⁻¹ * g u) t₀
    simpa [add_sub_cancel_left] using h.symm
  have hshift_R :
      (∫ ξ in Set.Icc (t₀ - 1 / 2) (t₀ + 1 / 2), (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ * g ξ) =
        ∫ t in Set.Ico (-1 / 2 : ℝ) (1 / 2), (1 + (N₀ * t) ^ 2)⁻¹ * g (t₀ + t) := by
    rw [integral_Icc_eq_integral_Ico]
    have hpre : (fun t : ℝ => t₀ + t) ⁻¹' Set.Ico (t₀ - 1 / 2) (t₀ + 1 / 2) =
        Set.Ico (-1 / 2 : ℝ) (1 / 2) := by
      ext t; simp only [Set.mem_preimage, Set.mem_Ico]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have h1 := integral_add_left_eq_self (μ := volume)
      (fun u : ℝ => (Set.Ico (t₀ - 1 / 2) (t₀ + 1 / 2)).indicator
        (fun ξ => (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ * g ξ) u) t₀
    rw [integral_indicator measurableSet_Ico] at h1
    rw [← h1]
    have hind_eq :
        (fun t : ℝ => (Set.Ico (t₀ - 1 / 2) (t₀ + 1 / 2)).indicator
          (fun ξ => (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ * g ξ) (t₀ + t)) =
        (Set.Ico (-1 / 2 : ℝ) (1 / 2)).indicator
          (fun t => (1 + (N₀ * t) ^ 2)⁻¹ * g (t₀ + t)) := by
      funext t
      by_cases ht : t ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2)
      · have ht' : t₀ + t ∈ Set.Ico (t₀ - 1 / 2) (t₀ + 1 / 2) := by rw [← hpre] at ht; exact ht
        rw [Set.indicator_of_mem ht', Set.indicator_of_mem ht, add_sub_cancel_left]
      · have ht' : t₀ + t ∉ Set.Ico (t₀ - 1 / 2) (t₀ + 1 / 2) := by rw [← hpre] at ht; exact ht
        rw [Set.indicator_of_notMem ht', Set.indicator_of_notMem ht]
    rw [hind_eq, integral_indicator measurableSet_Ico]
  rw [hshift_L, hshift_R]
  have hint_t : Integrable (fun t : ℝ => (1 + (N₀ * t) ^ 2)⁻¹ * g (t₀ + t)) := by
    simpa [add_sub_cancel_left] using hint_full.comp_add_left t₀
  have hint_t_Ico : IntegrableOn (fun t : ℝ => (1 + (N₀ * t) ^ 2)⁻¹ * g (t₀ + t))
      (Set.Ico (-1 / 2 : ℝ) (1 / 2)) := hint_t.integrableOn
  have hcover : (⋃ j : ℤ, Set.Ico (-1 / 2 + (j : ℝ)) (1 / 2 + (j : ℝ))) = Set.univ := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_univ, iff_true]
    refine ⟨round t, ?_, ?_⟩
    · rw [round_eq]
      have := Int.floor_le (t + 1 / 2)
      linarith
    · rw [round_eq]
      have := Int.lt_floor_add_one (t + 1 / 2)
      linarith
  have hdisj : Pairwise (Function.onFun Disjoint fun j : ℤ =>
      Set.Ico (-1 / 2 + (j : ℝ)) (1 / 2 + (j : ℝ))) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_iff]
    intro t ⟨hi, hj⟩
    have hlt : |(i : ℝ) - (j : ℝ)| < 1 := by
      rw [abs_lt]; constructor <;> linarith [hi.1, hi.2, hj.1, hj.2]
    have hge : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
      rw [← Int.cast_sub, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hij)
    linarith
  have hlhs_eq :
      ENNReal.ofReal (∫ t : ℝ, (1 + (N₀ * t) ^ 2)⁻¹ * g (t₀ + t)) =
        ∫⁻ t : ℝ, ENNReal.ofReal ((1 + (N₀ * t) ^ 2)⁻¹ * g (t₀ + t)) :=
    ofReal_integral_eq_lintegral_ofReal hint_t
      (Eventually.of_forall fun t => mul_nonneg (by positivity) (hg_nn _))
  have hrhs_eq :
      ENNReal.ofReal (13 * ∫ t in Set.Ico (-1 / 2 : ℝ) (1 / 2), (1 + (N₀ * t) ^ 2)⁻¹ * g (t₀ + t)) =
        ∫⁻ t in Set.Ico (-1 / 2 : ℝ) (1 / 2),
          ENNReal.ofReal (13 * ((1 + (N₀ * t) ^ 2)⁻¹ * g (t₀ + t))) := by
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hint_t_Ico.const_mul 13)
      (Eventually.of_forall fun t => mul_nonneg (by norm_num) (mul_nonneg (by positivity) (hg_nn _)))]
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num)
    (setIntegral_nonneg measurableSet_Ico fun t _ => mul_nonneg (by positivity) (hg_nn _))),
    hlhs_eq, hrhs_eq]
  calc
    (∫⁻ t : ℝ, ENNReal.ofReal ((1 + (N₀ * t) ^ 2)⁻¹ * g (t₀ + t)))
        = ∫⁻ t in (⋃ j : ℤ, Set.Ico (-1 / 2 + (j : ℝ)) (1 / 2 + (j : ℝ))),
            ENNReal.ofReal ((1 + (N₀ * t) ^ 2)⁻¹ * g (t₀ + t)) := by
          rw [hcover, Measure.restrict_univ]
    _ = ∑' j : ℤ, ∫⁻ t in Set.Ico (-1 / 2 + (j : ℝ)) (1 / 2 + (j : ℝ)),
            ENNReal.ofReal ((1 + (N₀ * t) ^ 2)⁻¹ * g (t₀ + t)) :=
          lintegral_iUnion (fun _ => measurableSet_Ico) hdisj _
    _ = ∑' j : ℤ, ∫⁻ t in Set.Ico (-1 / 2 : ℝ) (1 / 2),
            ENNReal.ofReal ((1 + (N₀ * (t + (j : ℝ))) ^ 2)⁻¹ * g (t₀ + t)) := by
          refine tsum_congr fun j => ?_
          have hsh := lintegral_add_right_eq_self (μ := volume)
            (fun u : ℝ => (Set.Ico (-1 / 2 + (j : ℝ)) (1 / 2 + (j : ℝ))).indicator
              (fun t => ENNReal.ofReal ((1 + (N₀ * t) ^ 2)⁻¹ * g (t₀ + t))) u) (j : ℝ)
          rw [lintegral_indicator measurableSet_Ico] at hsh
          rw [← hsh]
          have hind :
              (fun t : ℝ => (Set.Ico (-1 / 2 + (j : ℝ)) (1 / 2 + (j : ℝ))).indicator
                (fun u => ENNReal.ofReal ((1 + (N₀ * u) ^ 2)⁻¹ * g (t₀ + u))) (t + (j : ℝ))) =
              (Set.Ico (-1 / 2 : ℝ) (1 / 2)).indicator
                (fun t => ENNReal.ofReal ((1 + (N₀ * (t + (j : ℝ))) ^ 2)⁻¹ * g (t₀ + t))) := by
            funext t
            by_cases ht : t ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2)
            · have ht' : t + (j : ℝ) ∈ Set.Ico (-1 / 2 + (j : ℝ)) (1 / 2 + (j : ℝ)) :=
                ⟨by linarith [ht.1], by linarith [ht.2]⟩
              rw [Set.indicator_of_mem ht', Set.indicator_of_mem ht,
                show t₀ + (t + (j : ℝ)) = (t₀ + t) + (j : ℝ) by ring, hg_per]
            · have ht' : t + (j : ℝ) ∉ Set.Ico (-1 / 2 + (j : ℝ)) (1 / 2 + (j : ℝ)) := by
                intro hmem; exact ht ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
              rw [Set.indicator_of_notMem ht', Set.indicator_of_notMem ht]
          rw [hind, lintegral_indicator measurableSet_Ico]
    _ = ∫⁻ t in Set.Ico (-1 / 2 : ℝ) (1 / 2),
          ∑' j : ℤ, ENNReal.ofReal ((1 + (N₀ * (t + (j : ℝ))) ^ 2)⁻¹ * g (t₀ + t)) := by
          refine (lintegral_tsum fun j => ?_).symm
          have hc : Continuous (fun t : ℝ => (1 + (N₀ * (t + (j : ℝ))) ^ 2)⁻¹ * g (t₀ + t)) :=
            ((continuous_const.add
              ((continuous_const.mul (continuous_id.add continuous_const)).pow 2)).inv₀
                (fun _ => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)))).mul
              (hg_cont.comp (continuous_const.add continuous_id))
          exact (ENNReal.continuous_ofReal.comp hc).aemeasurable
    _ ≤ ∫⁻ t in Set.Ico (-1 / 2 : ℝ) (1 / 2),
          ENNReal.ofReal (13 * ((1 + (N₀ * t) ^ 2)⁻¹ * g (t₀ + t))) := by
          refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ico).mono fun t ht => ?_)
          have ht_abs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩
          obtain ⟨hsm, hsum_bd⟩ := tsum_lorentz_shift_le hN ht_abs
          have hsm_mul : Summable (fun j : ℤ => (1 + (N₀ * (t + (j : ℝ))) ^ 2)⁻¹ * g (t₀ + t)) :=
            hsm.mul_right _
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (by positivity) (hg_nn _)) hsm_mul]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [tsum_mul_right, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hsum_bd (hg_nn _)

/-- Finite box of integer frequencies `m = round (D * ξ)` for `ξ ∈ [t₀ - 1/2, t₀ + 1/2]`. -/
def mBox (D : ℕ) (t₀ : ℝ) : Finset ℤ :=
  Finset.Icc (⌊(D : ℝ) * (t₀ - 1 / 2)⌋ - 1) (⌈(D : ℝ) * (t₀ + 1 / 2)⌉ + 1)

theorem round_mem_mBox {D : ℕ} {t₀ ξ : ℝ} (hξ : ξ ∈ Set.Icc (t₀ - 1 / 2) (t₀ + 1 / 2)) :
    round ((D : ℝ) * ξ) ∈ mBox D t₀ := by
  unfold mBox
  refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
  · have h1 : (D : ℝ) * (t₀ - 1 / 2) ≤ (D : ℝ) * ξ :=
      mul_le_mul_of_nonneg_left hξ.1 (Nat.cast_nonneg D)
    have h2 : (D : ℝ) * (t₀ - 1 / 2) - 1 < (round ((D : ℝ) * ξ) : ℝ) := by
      rw [round_eq]
      have := Int.lt_floor_add_one ((D : ℝ) * ξ + 1 / 2)
      linarith
    have h3 : (⌊(D : ℝ) * (t₀ - 1 / 2)⌋ : ℝ) - 1 < (round ((D : ℝ) * ξ) : ℝ) :=
      lt_of_le_of_lt (by linarith [Int.floor_le ((D : ℝ) * (t₀ - 1 / 2))]) h2
    have h4 : ⌊(D : ℝ) * (t₀ - 1 / 2)⌋ - 1 < round ((D : ℝ) * ξ) := by exact_mod_cast h3
    omega
  · have h1 : (D : ℝ) * ξ ≤ (D : ℝ) * (t₀ + 1 / 2) :=
      mul_le_mul_of_nonneg_left hξ.2 (Nat.cast_nonneg D)
    have h2 : (round ((D : ℝ) * ξ) : ℝ) ≤ (D : ℝ) * (t₀ + 1 / 2) + 1 := by
      rw [round_eq]
      have := Int.floor_le ((D : ℝ) * ξ + 1 / 2)
      linarith
    have h3 : (round ((D : ℝ) * ξ) : ℝ) ≤ (⌈(D : ℝ) * (t₀ + 1 / 2)⌉ : ℝ) + 1 :=
      le_trans h2 (by linarith [Int.le_ceil ((D : ℝ) * (t₀ + 1 / 2))])
    exact_mod_cast h3

theorem abs_mBox_div_sub_le {D : ℕ} (hD : 1 ≤ D) {t₀ : ℝ} {m : ℤ} (hm : m ∈ mBox D t₀) :
    |(m : ℝ) / (D : ℝ) - t₀| ≤ 3 := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hD
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
  have hm1 : (D : ℝ) * (t₀ - 1 / 2) - 2 ≤ (m : ℝ) := by
    have hf := Int.lt_floor_add_one ((D : ℝ) * (t₀ - 1 / 2))
    have hc : (⌊(D : ℝ) * (t₀ - 1 / 2)⌋ : ℝ) - 1 ≤ (m : ℝ) := by exact_mod_cast h1
    linarith
  have hm2 : (m : ℝ) ≤ (D : ℝ) * (t₀ + 1 / 2) + 2 := by
    have hf := Int.ceil_lt_add_one ((D : ℝ) * (t₀ + 1 / 2))
    have hc : (m : ℝ) ≤ (⌈(D : ℝ) * (t₀ + 1 / 2)⌉ : ℝ) + 1 := by exact_mod_cast h2
    linarith
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hDpos]
    nlinarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hDpos]
    nlinarith

/-- Gap weight `G(k)⁻¹ = (max 1 ((B / (8 T₀²)) * |k|))⁻¹` controlling `|u m₂ - v m₁|`. -/
def gapWeight (B : ℝ) (T₀ : ℕ) (k : ℤ) : ℝ :=
  (max 1 ((B / (8 * (T₀ : ℝ) ^ 2)) * |(k : ℝ)|))⁻¹

theorem gapWeight_pos (B : ℝ) (T₀ : ℕ) (k : ℤ) : 0 < gapWeight B T₀ k := by
  unfold gapWeight
  exact inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

theorem gapWeight_le_one (B : ℝ) (T₀ : ℕ) (k : ℤ) : gapWeight B T₀ k ≤ 1 := by
  unfold gapWeight
  exact inv_le_one_of_one_le₀ (le_max_left _ _)

/-- Continuity of `x ↦ R15.peak D x`. -/
theorem continuous_peak (D : ℝ) : Continuous (fun x : ℝ => R15.peak D x) := by
  have hdist : Continuous (fun x : ℝ => |x - (round x : ℝ)|) := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_le]
    have h1 : |x - (round x : ℝ)| ≤ |y - (round y : ℝ)| + |x - y| := by
      calc
        |x - (round x : ℝ)| ≤ |x - (round y : ℝ)| := round_le x (round y)
        _ = |(x - y) + (y - (round y : ℝ))| := by ring_nf
        _ ≤ |x - y| + |y - (round y : ℝ)| := abs_add_le _ _
        _ = |y - (round y : ℝ)| + |x - y| := by ring
    have h2 : |y - (round y : ℝ)| ≤ |x - (round x : ℝ)| + |x - y| := by
      calc
        |y - (round y : ℝ)| ≤ |y - (round x : ℝ)| := round_le y (round x)
        _ = |(y - x) + (x - (round x : ℝ))| := by ring_nf
        _ ≤ |y - x| + |x - (round x : ℝ)| := abs_add_le _ _
        _ = |x - (round x : ℝ)| + |x - y| := by rw [abs_sub_comm]; ring
    constructor <;> linarith
  unfold R15.peak
  exact (continuous_const.max (continuous_const.mul hdist)).inv₀
    (fun x => (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne')

/-- Elementary integral `∫_{Icc a b} (max 1 (B * |V * ξ - m|))⁻² ≤ 7 / (B * V)`. -/
private theorem setIntegral_inv_max_sq_le {a b B V m : ℝ} (hB : 0 < B) (hV : 0 < V) :
    (∫ ξ in Set.Icc a b, (max 1 (B * |V * ξ - m|))⁻¹ ^ 2) ≤ 7 / (B * V) := by
  have hBV : 0 < B * V := mul_pos hB hV
  have hpw (ξ : ℝ) : (max 1 (B * |V * ξ - m|))⁻¹ ^ 2 ≤ 2 * (1 + (B * V * (ξ - m / V)) ^ 2)⁻¹ := by
    have heq : B * |V * ξ - m| = |B * V * (ξ - m / V)| := by
      rw [← abs_of_pos hB, ← abs_mul]
      congr 1; rw [abs_of_pos hB]; field_simp [hV.ne']
    rw [heq]
    set w := B * V * (ξ - m / V)
    by_cases hw : |w| ≤ 1
    · rw [max_eq_left hw, inv_one, one_pow]
      have hsq : w ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg w]
      rw [← div_eq_mul_inv, one_le_div (by positivity)]
      linarith
    · push Not at hw
      have hsq : 1 < w ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg w]
      have hw2 : 0 < w ^ 2 := by linarith
      rw [max_eq_right hw.le, inv_pow, sq_abs, inv_eq_one_div, ← div_eq_mul_inv,
        div_le_div_iff₀ hw2 (by positivity)]
      nlinarith
  have hint_maj : Integrable (fun ξ : ℝ => 2 * (1 + (B * V * (ξ - m / V)) ^ 2)⁻¹) := by
    have h1 : Integrable (fun u : ℝ => (1 + (B * V * u) ^ 2)⁻¹) := by
      simpa [mul_pow] using integrable_inv_one_add_mul_sq hBV.ne'
    exact (h1.comp_sub_right (m / V)).const_mul 2
  have hcont_lhs : Continuous (fun ξ : ℝ => (max 1 (B * |V * ξ - m|))⁻¹ ^ 2) := by
    have h1 : Continuous (fun ξ : ℝ => max 1 (B * |V * ξ - m|)) :=
      continuous_const.max (continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const).abs)
    exact (h1.inv₀ fun ξ => (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne').pow 2
  have hint_lhs : Integrable (fun ξ : ℝ => (max 1 (B * |V * ξ - m|))⁻¹ ^ 2) :=
    hint_maj.mono' hcont_lhs.aestronglyMeasurable (Eventually.of_forall fun ξ => by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpw ξ)
  have hchg_BV : (∫ u : ℝ, (1 + (B * V * u) ^ 2)⁻¹) = (B * V)⁻¹ * Real.pi := by
    have h := Measure.integral_comp_mul_left (fun w : ℝ => (1 + w ^ 2)⁻¹) (B * V)
    rw [abs_of_pos (inv_pos.mpr hBV), smul_eq_mul, integral_univ_inv_one_add_sq] at h
    exact h
  calc
    (∫ ξ in Set.Icc a b, (max 1 (B * |V * ξ - m|))⁻¹ ^ 2)
        ≤ ∫ ξ : ℝ, (max 1 (B * |V * ξ - m|))⁻¹ ^ 2 :=
      setIntegral_le_integral hint_lhs (Eventually.of_forall fun _ => by positivity)
    _ ≤ ∫ ξ : ℝ, 2 * (1 + (B * V * (ξ - m / V)) ^ 2)⁻¹ :=
      integral_mono hint_lhs hint_maj hpw
    _ = 2 * ∫ ξ : ℝ, (1 + (B * V * (ξ - m / V)) ^ 2)⁻¹ := integral_const_mul _ _
    _ = 2 * ∫ u : ℝ, (1 + (B * V * u) ^ 2)⁻¹ := by
      congr 1
      exact integral_sub_right_eq_self (μ := volume) (fun u : ℝ => (1 + (B * V * u) ^ 2)⁻¹) (m / V)
    _ = 2 * Real.pi / (B * V) := by
      rw [hchg_BV]; ring
    _ ≤ 7 / (B * V) := by
      have hpi : 2 * Real.pi ≤ 7 := by linarith [Real.pi_lt_d2]
      exact div_le_div_of_nonneg_right hpi hBV.le

/-- Pointwise single-cell inequality underlying `lorentz_peak4_integral_le`. -/
private theorem lorentz_peak4_single_cell {T₀ scale u v : ℕ} {B N₀ t₀ ξ : ℝ}
    (hT₀ : 1 ≤ T₀) (hscale : 1 ≤ scale)
    (hu1 : T₀ ^ 2 ≤ u) (hu2 : u ≤ 4 * T₀ ^ 2) (hv1 : T₀ ^ 2 ≤ v) (hv2 : v ≤ 4 * T₀ ^ 2)
    (hB : 1 ≤ B) (hN1 : 1 ≤ N₀) (hN2 : N₀ ≤ 16 * (scale : ℝ) * B * (T₀ : ℝ) ^ 2) :
    let U' : ℕ := scale * u
    let V' : ℕ := scale * v
    let m₁ : ℤ := round ((U' : ℝ) * ξ)
    let m₂ : ℤ := round ((V' : ℝ) * ξ)
    |(v : ℤ) * m₁ - (u : ℤ) * m₂| ≤ 4 * (T₀ : ℤ) ^ 2 ∧
    (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ *
        (R15.peak B ((U' : ℝ) * ξ) ^ 4 * R15.peak B ((V' : ℝ) * ξ) ^ 4) ≤
      289 * gapWeight B T₀ ((u : ℤ) * m₂ - (v : ℤ) * m₁) ^ 2 *
        (max 1 (N₀ * |((m₁ : ℝ) / (U' : ℝ) - t₀)|))⁻¹ ^ 2 *
        (max 1 (B * |(V' : ℝ) * ξ - (m₂ : ℝ)|))⁻¹ ^ 2 := by
  intro U' V' m₁ m₂
  have hBpos : 0 < B := by linarith
  have hT0pos : (0 : ℝ) < (T₀ : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hT₀
  have hscpos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hscale
  have hu_pos : (0 : ℝ) < (u : ℝ) := by
    have : 0 < u := lt_of_lt_of_le (Nat.pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hT₀)) hu1
    exact_mod_cast this
  have hv_pos : (0 : ℝ) < (v : ℝ) := by
    have : 0 < v := lt_of_lt_of_le (Nat.pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hT₀)) hv1
    exact_mod_cast this
  have hU'pos : (0 : ℝ) < (U' : ℝ) := by unfold U'; push_cast; positivity
  have hU'ge : (scale : ℝ) * (T₀ : ℝ) ^ 2 ≤ (U' : ℝ) := by
    unfold U'; push_cast
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hu1) hscpos.le
  have hd₁ : |(U' : ℝ) * ξ - (m₁ : ℝ)| ≤ 1 / 2 := abs_sub_round _
  have hd₂ : |(V' : ℝ) * ξ - (m₂ : ℝ)| ≤ 1 / 2 := abs_sub_round _
  have huR : (u : ℝ) ≤ 4 * (T₀ : ℝ) ^ 2 := by exact_mod_cast hu2
  have hvR : (v : ℝ) ≤ 4 * (T₀ : ℝ) ^ 2 := by exact_mod_cast hv2
  have hgap_bd : |(v : ℤ) * m₁ - (u : ℤ) * m₂| ≤ 4 * (T₀ : ℤ) ^ 2 := by
    have hreal : |(((v : ℤ) * m₁ - (u : ℤ) * m₂ : ℤ) : ℝ)| ≤ 4 * (T₀ : ℝ) ^ 2 := by
      have hid : (((v : ℤ) * m₁ - (u : ℤ) * m₂ : ℤ) : ℝ) =
          (u : ℝ) * ((V' : ℝ) * ξ - (m₂ : ℝ)) - (v : ℝ) * ((U' : ℝ) * ξ - (m₁ : ℝ)) := by
        unfold U' V'; push_cast; ring
      rw [hid]
      calc
        |(u : ℝ) * ((V' : ℝ) * ξ - (m₂ : ℝ)) - (v : ℝ) * ((U' : ℝ) * ξ - (m₁ : ℝ))|
            ≤ |(u : ℝ) * ((V' : ℝ) * ξ - (m₂ : ℝ))| + |(v : ℝ) * ((U' : ℝ) * ξ - (m₁ : ℝ))| :=
          abs_sub _ _
        _ = (u : ℝ) * |(V' : ℝ) * ξ - (m₂ : ℝ)| + (v : ℝ) * |(U' : ℝ) * ξ - (m₁ : ℝ)| := by
          rw [abs_mul, abs_mul, abs_of_pos hu_pos, abs_of_pos hv_pos]
        _ ≤ (u : ℝ) * (1 / 2) + (v : ℝ) * (1 / 2) := by gcongr
        _ ≤ 4 * (T₀ : ℝ) ^ 2 := by linarith
    have hcast : ((|(v : ℤ) * m₁ - (u : ℤ) * m₂| : ℤ) : ℝ) ≤ ((4 * (T₀ : ℤ) ^ 2 : ℤ) : ℝ) := by
      simpa only [Int.cast_abs, Int.cast_mul, Int.cast_ofNat, Int.cast_pow, Int.cast_natCast] using hreal
    exact_mod_cast hcast
  refine ⟨hgap_bd, ?_⟩
  set a := max (1 : ℝ) (B * |(U' : ℝ) * ξ - (m₁ : ℝ)|)
  set b := max (1 : ℝ) (B * |(V' : ℝ) * ξ - (m₂ : ℝ)|)
  set c := max (1 : ℝ) (N₀ * |ξ - t₀|)
  have ha1 : 1 ≤ a := le_max_left _ _
  have hb1 : 1 ≤ b := le_max_left _ _
  have hc1 : 1 ≤ c := le_max_left _ _
  have hlor_c : (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ ≤ c⁻¹ ^ 2 := by
    by_cases h : N₀ * |ξ - t₀| ≤ 1
    · have hc_eq : c = 1 := max_eq_left h
      rw [hc_eq, inv_one, one_pow]
      exact inv_le_one_of_one_le₀ (by nlinarith)
    · push Not at h
      have hc_eq : c = N₀ * |ξ - t₀| := max_eq_right h.le
      rw [hc_eq, inv_pow]
      refine inv_anti₀ (by positivity) ?_
      rw [mul_pow, mul_pow, sq_abs]
      linarith
  have hgap_ab : a⁻¹ ^ 2 * b⁻¹ ^ 2 ≤ gapWeight B T₀ ((u : ℤ) * m₂ - (v : ℤ) * m₁) ^ 2 := by
    have hmax_le : max (1 : ℝ) ((B / (8 * (T₀ : ℝ) ^ 2)) * |(((u : ℤ) * m₂ - (v : ℤ) * m₁ : ℤ) : ℝ)|) ≤
        max a b := by
      refine max_le (ha1.trans (le_max_left _ _)) ?_
      have hid : (((u : ℤ) * m₂ - (v : ℤ) * m₁ : ℤ) : ℝ) =
          (v : ℝ) * ((U' : ℝ) * ξ - (m₁ : ℝ)) - (u : ℝ) * ((V' : ℝ) * ξ - (m₂ : ℝ)) := by
        unfold U' V'; push_cast; ring
      rw [hid]
      have htri :
          |(v : ℝ) * ((U' : ℝ) * ξ - (m₁ : ℝ)) - (u : ℝ) * ((V' : ℝ) * ξ - (m₂ : ℝ))| ≤
            (v : ℝ) * |(U' : ℝ) * ξ - (m₁ : ℝ)| + (u : ℝ) * |(V' : ℝ) * ξ - (m₂ : ℝ)| := by
        refine (abs_sub _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_pos hv_pos, abs_of_pos hu_pos]
      have hBa : B * |(U' : ℝ) * ξ - (m₁ : ℝ)| ≤ a := le_max_right _ _
      have hBb : B * |(V' : ℝ) * ξ - (m₂ : ℝ)| ≤ b := le_max_right _ _
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      calc
        B * |(v : ℝ) * ((U' : ℝ) * ξ - (m₁ : ℝ)) - (u : ℝ) * ((V' : ℝ) * ξ - (m₂ : ℝ))|
            ≤ B * ((v : ℝ) * |(U' : ℝ) * ξ - (m₁ : ℝ)| + (u : ℝ) * |(V' : ℝ) * ξ - (m₂ : ℝ)|) :=
          mul_le_mul_of_nonneg_left htri hBpos.le
        _ = (v : ℝ) * (B * |(U' : ℝ) * ξ - (m₁ : ℝ)|) + (u : ℝ) * (B * |(V' : ℝ) * ξ - (m₂ : ℝ)|) := by
          ring
        _ ≤ (4 * (T₀ : ℝ) ^ 2) * a + (4 * (T₀ : ℝ) ^ 2) * b := by gcongr
        _ ≤ (4 * (T₀ : ℝ) ^ 2) * max a b + (4 * (T₀ : ℝ) ^ 2) * max a b := by
          gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
        _ = max a b * (8 * (T₀ : ℝ) ^ 2) := by ring
    have hinv1 : (max a b)⁻¹ ≤ gapWeight B T₀ ((u : ℤ) * m₂ - (v : ℤ) * m₁) := by
      unfold gapWeight
      exact inv_anti₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax_le
    have hab_inv : a⁻¹ * b⁻¹ ≤ (max a b)⁻¹ := by
      rw [← mul_inv]
      refine inv_anti₀ (lt_of_lt_of_le zero_lt_one (ha1.trans (le_max_left _ _))) ?_
      rcases le_total a b with h | h
      · rw [max_eq_right h]; nlinarith
      · rw [max_eq_left h]; nlinarith
    have hsq := pow_le_pow_left₀ (by positivity) (hab_inv.trans hinv1) 2
    simpa [mul_pow] using hsq
  have hshift_ca :
      c⁻¹ ^ 2 * a⁻¹ ^ 2 ≤ 289 * (max 1 (N₀ * |((m₁ : ℝ) / (U' : ℝ) - t₀)|))⁻¹ ^ 2 := by
    have hmax_le : max 1 (N₀ * |((m₁ : ℝ) / (U' : ℝ) - t₀)|) ≤ 17 * max c a := by
      refine max_le (by linarith [hc1.trans (le_max_left c a)]) ?_
      have htri : |((m₁ : ℝ) / (U' : ℝ) - t₀)| ≤ |ξ - t₀| + |(U' : ℝ) * ξ - (m₁ : ℝ)| / (U' : ℝ) := by
        have hid : (m₁ : ℝ) / (U' : ℝ) - t₀ = (ξ - t₀) - ((U' : ℝ) * ξ - (m₁ : ℝ)) / (U' : ℝ) := by
          field_simp [hU'pos.ne']; ring
        rw [hid]
        refine (abs_sub _ _).trans_eq ?_
        rw [abs_div, abs_of_pos hU'pos]
      have hratio : N₀ / (B * (U' : ℝ)) ≤ 16 := by
        rw [div_le_iff₀ (by positivity)]
        calc
          N₀ ≤ 16 * (scale : ℝ) * B * (T₀ : ℝ) ^ 2 := hN2
          _ = 16 * B * ((scale : ℝ) * (T₀ : ℝ) ^ 2) := by ring
          _ ≤ 16 * B * (U' : ℝ) := mul_le_mul_of_nonneg_left hU'ge (by positivity)
          _ = 16 * (B * (U' : ℝ)) := by ring
      have hN0_nn : 0 ≤ N₀ := by linarith
      calc
        N₀ * |((m₁ : ℝ) / (U' : ℝ) - t₀)|
            ≤ N₀ * (|ξ - t₀| + |(U' : ℝ) * ξ - (m₁ : ℝ)| / (U' : ℝ)) :=
          mul_le_mul_of_nonneg_left htri hN0_nn
        _ = N₀ * |ξ - t₀| + (N₀ / (B * (U' : ℝ))) * (B * |(U' : ℝ) * ξ - (m₁ : ℝ)|) := by
          field_simp [hBpos.ne', hU'pos.ne']
        _ ≤ c + 16 * a := by gcongr <;> exact le_max_right _ _
        _ ≤ max c a + 16 * max c a := by
          gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
        _ = 17 * max c a := by ring
    have hinv1 : (17 * max c a)⁻¹ ≤ (max 1 (N₀ * |((m₁ : ℝ) / (U' : ℝ) - t₀)|))⁻¹ :=
      inv_anti₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax_le
    have hca_inv : c⁻¹ * a⁻¹ ≤ (max c a)⁻¹ := by
      rw [← mul_inv]
      refine inv_anti₀ (lt_of_lt_of_le zero_lt_one (hc1.trans (le_max_left _ _))) ?_
      rcases le_total c a with h | h
      · rw [max_eq_right h]; nlinarith
      · rw [max_eq_left h]; nlinarith
    have h17 : c⁻¹ * a⁻¹ ≤ 17 * (max 1 (N₀ * |((m₁ : ℝ) / (U' : ℝ) - t₀)|))⁻¹ := by
      have : (max c a)⁻¹ = 17 * (17 * max c a)⁻¹ := by
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (17 : ℝ) ≠ 0), one_mul]
      rw [this] at hca_inv
      exact hca_inv.trans (mul_le_mul_of_nonneg_left hinv1 (by norm_num))
    have hsq := pow_le_pow_left₀ (by positivity) h17 2
    simpa [mul_pow, show (17 : ℝ) ^ 2 = 289 by norm_num] using hsq
  change (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ * (a⁻¹ ^ 4 * b⁻¹ ^ 4) ≤ _
  calc
    (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ * (a⁻¹ ^ 4 * b⁻¹ ^ 4)
        ≤ c⁻¹ ^ 2 * (a⁻¹ ^ 4 * b⁻¹ ^ 4) :=
      mul_le_mul_of_nonneg_right hlor_c (by positivity)
    _ = (c⁻¹ ^ 2 * a⁻¹ ^ 2) * (a⁻¹ ^ 2 * b⁻¹ ^ 2) * b⁻¹ ^ 2 := by ring
    _ ≤ (289 * (max 1 (N₀ * |((m₁ : ℝ) / (U' : ℝ) - t₀)|))⁻¹ ^ 2) *
          gapWeight B T₀ ((u : ℤ) * m₂ - (v : ℤ) * m₁) ^ 2 * b⁻¹ ^ 2 := by
      gcongr
    _ = 289 * gapWeight B T₀ ((u : ℤ) * m₂ - (v : ℤ) * m₁) ^ 2 *
          (max 1 (N₀ * |((m₁ : ℝ) / (U' : ℝ) - t₀)|))⁻¹ ^ 2 *
          (max 1 (B * |(V' : ℝ) * ξ - (m₂ : ℝ)|))⁻¹ ^ 2 := by
      unfold b; ring

/-- Core integral-to-grid estimate for the `ξ`-integral of `(1 + (N₀(ξ - t₀))²)⁻¹ * peak⁴ * peak⁴`. -/
theorem lorentz_peak4_integral_le {T₀ scale u v : ℕ} {B N₀ t₀ : ℝ}
    (hT₀ : 1 ≤ T₀) (hscale : 1 ≤ scale)
    (hu1 : T₀ ^ 2 ≤ u) (hu2 : u ≤ 4 * T₀ ^ 2) (hv1 : T₀ ^ 2 ≤ v) (hv2 : v ≤ 4 * T₀ ^ 2)
    (hB : 1 ≤ B) (hN1 : 1 ≤ N₀) (hN2 : N₀ ≤ 16 * (scale : ℝ) * B * (T₀ : ℝ) ^ 2) :
    let U' : ℕ := scale * u
    let V' : ℕ := scale * v
    (∫ ξ : ℝ, (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ *
        R15.peak B ((U' : ℝ) * ξ) ^ 4 * R15.peak B ((V' : ℝ) * ξ) ^ 4) ≤
      26299 / ((scale : ℝ) * B * (T₀ : ℝ) ^ 2) *
        ∑ m₁ ∈ mBox U' t₀, ∑ m₂ ∈ mBox V' t₀,
          if |(v : ℤ) * m₁ - (u : ℤ) * m₂| ≤ 4 * (T₀ : ℤ) ^ 2 then
            gapWeight B T₀ ((u : ℤ) * m₂ - (v : ℤ) * m₁) ^ 2 *
              (max 1 (N₀ * |((m₁ : ℝ) / (U' : ℝ) - t₀)|))⁻¹ ^ 2
          else 0 := by
  intro U' V'
  have hBpos : 0 < B := by linarith
  have hT0pos : (0 : ℝ) < (T₀ : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hT₀
  have hscpos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hscale
  have hV'pos : (0 : ℝ) < (V' : ℝ) := by
    have : 0 < v := lt_of_lt_of_le (Nat.pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hT₀)) hv1
    unfold V'; push_cast; positivity
  have hV'ge : (scale : ℝ) * (T₀ : ℝ) ^ 2 ≤ (V' : ℝ) := by
    unfold V'; push_cast
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hv1) hscpos.le
  let g (ξ : ℝ) : ℝ := R15.peak B ((U' : ℝ) * ξ) ^ 4 * R15.peak B ((V' : ℝ) * ξ) ^ 4
  have hg_cont : Continuous g :=
    (((continuous_peak B).comp (continuous_const.mul continuous_id)).pow 4).mul
      (((continuous_peak B).comp (continuous_const.mul continuous_id)).pow 4)
  have hg_nn (ξ : ℝ) : 0 ≤ g ξ := by unfold g; positivity
  have hg_per (ξ : ℝ) (j : ℤ) : g (ξ + (j : ℝ)) = g ξ := by
    unfold g
    have h1 : (U' : ℝ) * (ξ + (j : ℝ)) = (U' : ℝ) * ξ + (((U' : ℤ) * j : ℤ) : ℝ) := by
      push_cast; ring
    have h2 : (V' : ℝ) * (ξ + (j : ℝ)) = (V' : ℝ) * ξ + (((V' : ℤ) * j : ℤ) : ℝ) := by
      push_cast; ring
    rw [h1, h2, peak_periodic_int, peak_periodic_int]
  have hfold :
      (∫ ξ : ℝ, (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ *
          R15.peak B ((U' : ℝ) * ξ) ^ 4 * R15.peak B ((V' : ℝ) * ξ) ^ 4) ≤
        13 * ∫ ξ in Set.Icc (t₀ - 1 / 2) (t₀ + 1 / 2), (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ * g ξ := by
    have heq :
        (fun ξ : ℝ => (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ *
            R15.peak B ((U' : ℝ) * ξ) ^ 4 * R15.peak B ((V' : ℝ) * ξ) ^ 4) =
        fun ξ : ℝ => (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ * g ξ := by
      funext ξ; unfold g; ring
    rw [heq]
    exact periodize_lorentz_integral hN1 hg_cont hg_nn hg_per
  let coeff (m₁ m₂ : ℤ) : ℝ :=
    if |(v : ℤ) * m₁ - (u : ℤ) * m₂| ≤ 4 * (T₀ : ℤ) ^ 2 then
      289 * gapWeight B T₀ ((u : ℤ) * m₂ - (v : ℤ) * m₁) ^ 2 *
        (max 1 (N₀ * |((m₁ : ℝ) / (U' : ℝ) - t₀)|))⁻¹ ^ 2
    else 0
  let term (m₁ m₂ : ℤ) (ξ : ℝ) : ℝ :=
    coeff m₁ m₂ * (max 1 (B * |(V' : ℝ) * ξ - (m₂ : ℝ)|))⁻¹ ^ 2
  have hcoeff_nn (m₁ m₂ : ℤ) : 0 ≤ coeff m₁ m₂ := by
    unfold coeff; split_ifs <;> positivity
  have hterm_nn (m₁ m₂ : ℤ) (ξ : ℝ) : 0 ≤ term m₁ m₂ ξ :=
    mul_nonneg (hcoeff_nn m₁ m₂) (by positivity)
  have hpw (ξ : ℝ) (hξ : ξ ∈ Set.Icc (t₀ - 1 / 2) (t₀ + 1 / 2)) :
      (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ * g ξ ≤
        ∑ m₁ ∈ mBox U' t₀, ∑ m₂ ∈ mBox V' t₀, term m₁ m₂ ξ := by
    obtain ⟨hgap, hcell⟩ := lorentz_peak4_single_cell (t₀ := t₀) (ξ := ξ)
      hT₀ hscale hu1 hu2 hv1 hv2 hB hN1 hN2
    set m₁ : ℤ := round ((U' : ℝ) * ξ)
    set m₂ : ℤ := round ((V' : ℝ) * ξ)
    have hsingle : (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ * g ξ ≤ term m₁ m₂ ξ := by
      unfold term coeff
      rw [ite_eq_left hgap]
      exact hcell
    refine hsingle.trans ?_
    have hinner : term m₁ m₂ ξ ≤ ∑ m₂' ∈ mBox V' t₀, term m₁ m₂' ξ :=
      Finset.single_le_sum (fun m₂' _ => hterm_nn m₁ m₂' ξ) (round_mem_mBox hξ)
    exact hinner.trans (Finset.single_le_sum
      (fun m₁' _ => Finset.sum_nonneg fun m₂' _ => hterm_nn m₁' m₂' ξ) (round_mem_mBox hξ))
  have hterm_int (m₁ m₂ : ℤ) :
      IntegrableOn (fun ξ : ℝ => term m₁ m₂ ξ) (Set.Icc (t₀ - 1 / 2) (t₀ + 1 / 2)) := by
    have h1 : Continuous (fun ξ : ℝ => max 1 (B * |(V' : ℝ) * ξ - (m₂ : ℝ)|)) :=
      continuous_const.max (continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const).abs)
    have hcont : Continuous (fun ξ : ℝ => term m₁ m₂ ξ) :=
      continuous_const.mul ((h1.inv₀ fun _ => (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne').pow 2)
    exact hcont.continuousOn.integrableOn_Icc
  have hint_lhs :
      IntegrableOn (fun ξ : ℝ => (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ * g ξ)
        (Set.Icc (t₀ - 1 / 2) (t₀ + 1 / 2)) :=
    (((continuous_const.add ((continuous_const.mul (continuous_id.sub continuous_const)).pow 2)).inv₀
      (fun _ => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)))).mul hg_cont).continuousOn.integrableOn_Icc
  have hint_rhs :
      IntegrableOn (fun ξ : ℝ => ∑ m₁ ∈ mBox U' t₀, ∑ m₂ ∈ mBox V' t₀, term m₁ m₂ ξ)
        (Set.Icc (t₀ - 1 / 2) (t₀ + 1 / 2)) :=
    integrable_finsetSum _ fun m₁ _ => integrable_finsetSum _ fun m₂ _ => hterm_int m₁ m₂
  have hint_le :
      (∫ ξ in Set.Icc (t₀ - 1 / 2) (t₀ + 1 / 2), (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ * g ξ) ≤
        ∑ m₁ ∈ mBox U' t₀, ∑ m₂ ∈ mBox V' t₀,
          ∫ ξ in Set.Icc (t₀ - 1 / 2) (t₀ + 1 / 2), term m₁ m₂ ξ := by
    refine (setIntegral_mono_on hint_lhs hint_rhs measurableSet_Icc hpw).trans_eq ?_
    rw [integral_finsetSum _ fun m₁ _ => integrable_finsetSum _ fun m₂ _ => hterm_int m₁ m₂]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    exact integral_finsetSum _ fun m₂ _ => hterm_int m₁ m₂
  have h7' : 7 / (B * (V' : ℝ)) ≤ 7 / ((scale : ℝ) * B * (T₀ : ℝ) ^ 2) := by
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    calc
      (scale : ℝ) * B * (T₀ : ℝ) ^ 2 = B * ((scale : ℝ) * (T₀ : ℝ) ^ 2) := by ring
      _ ≤ B * (V' : ℝ) := mul_le_mul_of_nonneg_left hV'ge hBpos.le
  have heach (m₁ m₂ : ℤ) :
      (∫ ξ in Set.Icc (t₀ - 1 / 2) (t₀ + 1 / 2), term m₁ m₂ ξ) ≤
        (7 / ((scale : ℝ) * B * (T₀ : ℝ) ^ 2)) * coeff m₁ m₂ := by
    unfold term
    rw [integral_const_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((setIntegral_inv_max_sq_le (a := t₀ - 1 / 2) (b := t₀ + 1 / 2) (m := (m₂ : ℝ)) hBpos hV'pos).trans h7')
      (hcoeff_nn m₁ m₂)
  refine hfold.trans ?_
  have hsum_step :
      13 * (∫ ξ in Set.Icc (t₀ - 1 / 2) (t₀ + 1 / 2), (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ * g ξ) ≤
        13 * ((7 / ((scale : ℝ) * B * (T₀ : ℝ) ^ 2)) *
          ∑ m₁ ∈ mBox U' t₀, ∑ m₂ ∈ mBox V' t₀, coeff m₁ m₂) := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine hint_le.trans ((Finset.sum_le_sum fun m₁ _ =>
      Finset.sum_le_sum fun m₂ _ => heach m₁ m₂).trans_eq ?_)
    simp only [← Finset.mul_sum]
  refine hsum_step.trans_eq ?_
  have hpull289 :
      (∑ m₁ ∈ mBox U' t₀, ∑ m₂ ∈ mBox V' t₀, coeff m₁ m₂) =
        289 * ∑ m₁ ∈ mBox U' t₀, ∑ m₂ ∈ mBox V' t₀,
          if |(v : ℤ) * m₁ - (u : ℤ) * m₂| ≤ 4 * (T₀ : ℤ) ^ 2 then
            gapWeight B T₀ ((u : ℤ) * m₂ - (v : ℤ) * m₁) ^ 2 *
              (max 1 (N₀ * |((m₁ : ℝ) / (U' : ℝ) - t₀)|))⁻¹ ^ 2
          else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    unfold coeff
    split_ifs <;> ring
  rw [hpull289]
  ring

end Bfi47Spec.Bilinear
end
