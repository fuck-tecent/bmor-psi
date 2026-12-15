import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.SparseFourier
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.WeightedTrace

/-!
Layer 3 (Contract 1): Smooth / Watt (1995) `Y₁^(2σ)`-weighted exceptional Maass large sieve
on `Γ₀(r * s)` averaged over odd coprime `(r, s) ∈ Qset ⊆ [R₀, 2 R₀] × [S₀, 2 S₀]`.

For any smooth compactly-supported `W : ℝ → ℂ` on `[M / 2, 2 M]` with `C²` derivative bounds
`‖iteratedDeriv k W x‖ ≤ K * M^(-k)` (`k ≤ 2`), any `1 ≤ M ≤ Q_lev`, `1 ≤ Y₁ ≤ Q_lev`,
and any `δ > 0`, proves:
```
  ∑ q ∈ Qset, ∫ i, Y₁^(2 * a q i) * ‖∑ m ∈ Icc 1 ⌊2*M⌋₊, W m * B q i m‖^2 ∂(μ q 0)
    ≤ C * K^2 * Q_lev^δ * (Q_lev + Y₁) * M
```
Works uniformly for BOTH `r ~ T², s ~ T²` and `r = 1, s ~ R²`, for BOTH `P.B` and `P.B'`,
and over BOTH `P.μd 0` and `P.μd 0 + P.μc 0` (using only Selberg `σ ≤ 1/4`, `comm_closure = 1`).
-/

noncomputable section

namespace Bfi47Spec.Watt

open Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate BigOperators ContDiff Topology
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
open Bfi47Spec.Exc
open Bfi47Spec.Sparse
open Bfi47Spec.Weighted

/-! ### 1. Uniform `C²` control of `R15Spec.hat` and `R15Spec.profile U d` -/

private theorem exists_hat_c2_bound :
    ∃ Mh : ℝ, 1 ≤ Mh ∧ ∀ s : ℝ,
      |R15Spec.hat s| ≤ Mh ∧
      |deriv R15Spec.hat s| ≤ Mh ∧
      |deriv (deriv R15Spec.hat) s| ≤ Mh := by
  have hc0 : Continuous R15Spec.hat := R15Spec.hat_smooth.continuous
  have hsm1 : ContDiff ℝ 1 (deriv R15Spec.hat) :=
    (contDiff_succ_iff_deriv.mp (R15Spec.hat_smooth.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞))).2.2
  have hc1 : Continuous (deriv R15Spec.hat) := hsm1.continuous
  have hc2 : Continuous (deriv (deriv R15Spec.hat)) := hsm1.continuous_deriv le_rfl
  obtain ⟨C0, hC0⟩ := isCompact_Icc (a := (-8 : ℝ)) (b := 8) |>.exists_bound_of_continuousOn hc0.continuousOn
  obtain ⟨C1, hC1⟩ := isCompact_Icc (a := (-8 : ℝ)) (b := 8) |>.exists_bound_of_continuousOn hc1.continuousOn
  obtain ⟨C2, hC2⟩ := isCompact_Icc (a := (-8 : ℝ)) (b := 8) |>.exists_bound_of_continuousOn hc2.continuousOn
  refine ⟨max 1 (max C0 (max C1 C2)), le_max_left _ _, fun s => ?_⟩
  by_cases hs : s ∈ Set.Icc (-8 : ℝ) 8
  · refine ⟨?_, ?_, ?_⟩
    · exact (by simpa [Real.norm_eq_abs] using hC0 s hs : |R15Spec.hat s| ≤ C0).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · exact (by simpa [Real.norm_eq_abs] using hC1 s hs : |deriv R15Spec.hat s| ≤ C1).trans
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    · exact (by simpa [Real.norm_eq_abs] using hC2 s hs : |deriv (deriv R15Spec.hat) s| ≤ C2).trans
        (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  · have hloc : R15Spec.hat =ᶠ[𝓝 s] 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hs] with t ht
      exact R15Spec.hat_zero ht
    have hd1 : deriv R15Spec.hat =ᶠ[𝓝 s] 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hs] with t ht
      have htloc : R15Spec.hat =ᶠ[𝓝 t] 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with u hu
        exact R15Spec.hat_zero hu
      simpa [Pi.zero_def] using htloc.deriv_eq
    have h0 : R15Spec.hat s = 0 := R15Spec.hat_zero hs
    have h1 : deriv R15Spec.hat s = 0 := by simpa [Pi.zero_def] using hloc.deriv_eq
    have h2 : deriv (deriv R15Spec.hat) s = 0 := by simpa [Pi.zero_def] using hd1.deriv_eq
    have hnn : (0 : ℝ) ≤ max 1 (max C0 (max C1 C2)) := le_trans zero_le_one (le_max_left _ _)
    simp [h0, h1, h2, hnn]

def hatC2 : ℝ := Classical.choose exists_hat_c2_bound

theorem hatC2_ge_one : 1 ≤ hatC2 := (Classical.choose_spec exists_hat_c2_bound).1

private theorem hatC2_bound (s : ℝ) :
    |R15Spec.hat s| ≤ hatC2 ∧
    |deriv R15Spec.hat s| ≤ hatC2 ∧
    |deriv (deriv R15Spec.hat) s| ≤ hatC2 :=
  (Classical.choose_spec exists_hat_c2_bound).2 s

private theorem hasDerivAt_spectralPhase (U s : ℝ) :
    HasDerivAt (fun x : ℝ => spectralPhase U x)
      ((U : ℂ) * Complex.I * spectralPhase U s) s := by
  unfold spectralPhase
  have h1 : HasDerivAt (fun x : ℝ => (U : ℂ) * Complex.I * (x : ℂ)) ((U : ℂ) * Complex.I) s := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul ((U : ℂ) * Complex.I)
  simpa [mul_comm] using h1.cexp

private theorem hasDerivAt_hatC (s : ℝ) :
    HasDerivAt (fun x : ℝ => (R15Spec.hat x : ℂ)) (((deriv R15Spec.hat s : ℝ) : ℂ)) s :=
  (R15Spec.hat_smooth.differentiable (by simp) s).hasDerivAt.ofReal_comp

private theorem hasDerivAt_hatC_deriv (s : ℝ) :
    HasDerivAt (fun x : ℝ => ((deriv R15Spec.hat x : ℝ) : ℂ))
      (((deriv (deriv R15Spec.hat) s : ℝ) : ℂ)) s := by
  have hsm : ContDiff ℝ 1 (deriv R15Spec.hat) :=
    (contDiff_succ_iff_deriv.mp (R15Spec.hat_smooth.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞))).2.2
  exact (hsm.differentiable (by decide) s).hasDerivAt.ofReal_comp

private theorem profile_log_deriv_bounds {U c₀ u : ℝ} (hU : |U| ≤ 4) (hu : (1 / 2 : ℝ) ≤ u) :
    let H (x : ℝ) : ℂ := (R15Spec.hat (c₀ + Real.log x) : ℂ) * spectralPhase U (c₀ + Real.log x)
    DifferentiableAt ℝ (deriv H) u ∧
    ‖H u‖ ≤ hatC2 ∧ ‖deriv H u‖ ≤ 10 * hatC2 ∧ ‖deriv (deriv H) u‖ ≤ 120 * hatC2 := by
  intro H
  have hupos : 0 < u := by linarith
  let g (s : ℝ) : ℂ := (R15Spec.hat s : ℂ) * spectralPhase U s
  let g1 (s : ℝ) : ℂ :=
    (((deriv R15Spec.hat s : ℝ) : ℂ) + (U : ℂ) * Complex.I * (R15Spec.hat s : ℂ)) * spectralPhase U s
  let g2 (s : ℝ) : ℂ :=
    (((deriv (deriv R15Spec.hat) s : ℝ) : ℂ) +
      2 * ((U : ℂ) * Complex.I) * ((deriv R15Spec.hat s : ℝ) : ℂ) +
      ((U : ℂ) * Complex.I) ^ 2 * (R15Spec.hat s : ℂ)) * spectralPhase U s
  have hg1 (s : ℝ) : HasDerivAt g (g1 s) s := by
    have h := (hasDerivAt_hatC s).mul (hasDerivAt_spectralPhase U s)
    convert h using 1
    unfold g1; ring
  have hg2 (s : ℝ) : HasDerivAt g1 (g2 s) s := by
    have ha : HasDerivAt
        (fun x : ℝ => ((deriv R15Spec.hat x : ℝ) : ℂ) + (U : ℂ) * Complex.I * (R15Spec.hat x : ℂ))
        (((deriv (deriv R15Spec.hat) s : ℝ) : ℂ) + (U : ℂ) * Complex.I * ((deriv R15Spec.hat s : ℝ) : ℂ)) s :=
      (hasDerivAt_hatC_deriv s).add ((hasDerivAt_hatC s).const_mul _)
    have h := ha.mul (hasDerivAt_spectralPhase U s)
    convert h using 1
    unfold g2; ring
  have hH1 (x : ℝ) (hx : 0 < x) : HasDerivAt H (g1 (c₀ + Real.log x) * (x⁻¹ : ℝ)) x := by
    have hlog : HasDerivAt (fun t : ℝ => c₀ + Real.log t) x⁻¹ x := by
      simpa using (Real.hasDerivAt_log hx.ne').const_add c₀
    have hc := (hg1 (c₀ + Real.log x)).scomp x hlog
    simpa [H, g, Function.comp_def, mul_comm, Complex.real_smul] using hc
  have hHderiv_eq : deriv H =ᶠ[𝓝 u] fun x => g1 (c₀ + Real.log x) * (x⁻¹ : ℝ) := by
    filter_upwards [(isOpen_Ioi (a := (0 : ℝ))).mem_nhds hupos] with x hx
    exact (hH1 x hx).deriv
  have hH2 : HasDerivAt (deriv H)
      ((g2 (c₀ + Real.log u) - g1 (c₀ + Real.log u)) * ((u ^ 2)⁻¹ : ℝ)) u := by
    have hlog : HasDerivAt (fun t : ℝ => c₀ + Real.log t) u⁻¹ u := by
      simpa using (Real.hasDerivAt_log hupos.ne').const_add c₀
    have h1 : HasDerivAt (fun x : ℝ => g1 (c₀ + Real.log x))
        (g2 (c₀ + Real.log u) * (u⁻¹ : ℝ)) u := by
      simpa [Function.comp_def, mul_comm, Complex.real_smul] using (hg2 (c₀ + Real.log u)).scomp u hlog
    have h2 : HasDerivAt (fun x : ℝ => ((x⁻¹ : ℝ) : ℂ)) ((-(u ^ 2)⁻¹ : ℝ) : ℂ) u := by
      simpa using (hasDerivAt_inv hupos.ne').ofReal_comp
    have hprod := h1.mul h2
    have hprod' : HasDerivAt (fun x : ℝ => g1 (c₀ + Real.log x) * ((x⁻¹ : ℝ) : ℂ))
        ((g2 (c₀ + Real.log u) - g1 (c₀ + Real.log u)) * (((u ^ 2)⁻¹ : ℝ) : ℂ)) u := by
      convert hprod using 1
      push_cast
      field_simp [hupos.ne']
      ring
    exact hprod'.congr_of_eventuallyEq hHderiv_eq
  set s := c₀ + Real.log u
  have hb := hatC2_bound s
  have hMh : 0 ≤ hatC2 := le_trans zero_le_one hatC2_ge_one
  have huinv : u⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hupos (by norm_num)]
    linarith
  have hu2inv : (u ^ 2)⁻¹ ≤ 4 := by
    rw [← inv_pow]
    exact (pow_le_pow_left₀ (by positivity) huinv 2).trans_eq (by norm_num)
  have hg1_norm : ‖g1 s‖ ≤ 5 * hatC2 := by
    unfold g1
    rw [norm_mul, norm_spectralPhase, mul_one]
    have h1 := norm_add_le (((deriv R15Spec.hat s : ℝ) : ℂ)) ((U : ℂ) * Complex.I * (R15Spec.hat s : ℂ))
    simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one] at h1
    nlinarith [hb.1, hb.2.1, hU, abs_nonneg U]
  have hg2_norm : ‖g2 s‖ ≤ 25 * hatC2 := by
    unfold g2
    rw [norm_mul, norm_spectralPhase, mul_one]
    have h1 :
        ‖(((deriv (deriv R15Spec.hat) s : ℝ) : ℂ)) +
            2 * ((U : ℂ) * Complex.I) * (((deriv R15Spec.hat s : ℝ) : ℂ)) +
            ((U : ℂ) * Complex.I) ^ 2 * (R15Spec.hat s : ℂ)‖ ≤
          |(deriv (deriv R15Spec.hat) s)| +
            2 * |U| * |deriv R15Spec.hat s| + |U| ^ 2 * |R15Spec.hat s| := by
      refine (norm_add_le _ _).trans ?_
      refine add_le_add ((norm_add_le _ _).trans ?_) ?_
      · refine add_le_add (by simp [Complex.norm_real, Real.norm_eq_abs]) ?_
        simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_I, mul_one, le_rfl]
      · simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_I, mul_one, le_rfl]
    have hU2 : |U| ^ 2 ≤ 16 := (pow_le_pow_left₀ (abs_nonneg _) hU 2).trans_eq (by norm_num)
    nlinarith [hb.1, hb.2.1, hb.2.2, hU, hU2, abs_nonneg U]
  refine ⟨hH2.differentiableAt, ?_, ?_, ?_⟩
  · change ‖(R15Spec.hat s : ℂ) * spectralPhase U s‖ ≤ hatC2
    rw [norm_mul, norm_spectralPhase, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hb.1
  · rw [(hH1 u hupos).deriv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hupos)]
    exact (mul_le_mul hg1_norm huinv (by positivity) (by positivity)).trans_eq (by ring)
  · rw [hH2.deriv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hsub : ‖g2 s - g1 s‖ ≤ 30 * hatC2 :=
      (norm_sub_le _ _).trans (by linarith)
    exact (mul_le_mul hsub hu2inv (by positivity) (by positivity)).trans_eq (by ring)

/-! ### 2. `PeakBound` for smooth compactly-supported `W` on `[M / 2, 2 M]` -/

theorem smooth_scaled_product_ctrl {W : ℝ → ℂ} {M K U d y : ℝ}
    (hM : 1 ≤ M) (hK : 0 ≤ K) (hU : |U| ≤ 4) (hd : 0 < d) (hy : 0 < y)
    (hW : ContDiff ℝ 2 W)
    (hsupp : ∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0)
    (hderiv : ∀ k : ℕ, k ≤ 2 → ∀ x, ‖iteratedDeriv k W x‖ ≤ K * M ^ (-(k : ℤ))) :
    R15.SeedCtrl 2 (fun u : ℝ => W (M * u) * R15Spec.profile U d (2 * Real.pi * M * y * u))
      (141 * hatC2 * K) := by
  have hMpos : 0 < M := by linarith
  let Wsc (u : ℝ) : ℂ := W (M * u)
  let c₀ : ℝ := Real.log (2 * Real.pi * M * y / d)
  let H (u : ℝ) : ℂ := (R15Spec.hat (c₀ + Real.log u) : ℂ) * spectralPhase U (c₀ + Real.log u)
  let w (u : ℝ) : ℂ := W (M * u) * R15Spec.profile U d (2 * Real.pi * M * y * u)
  have hWsc_supp : ∀ u ∉ Set.Icc (1 / 2 : ℝ) 2, Wsc u = 0 := by
    intro u hu
    apply hsupp
    intro hmem
    apply hu
    exact ⟨by nlinarith [hmem.1], by nlinarith [hmem.2]⟩
  have hWsc_sm : ContDiff ℝ 2 Wsc := hW.comp (contDiff_const.mul contDiff_id)
  have hWsc_bd (k : ℕ) (hk : k ≤ 2) (u : ℝ) : ‖iteratedDeriv k Wsc u‖ ≤ K := by
    unfold Wsc
    rw [iteratedDeriv_comp_const_smul (hW.of_le (Nat.cast_le.mpr hk)), norm_smul, norm_pow,
      Real.norm_of_nonneg hMpos.le]
    have hd_k := hderiv k hk (M * u)
    have hmul : M ^ k * (K * M ^ (-(k : ℤ))) = K := by
      rw [mul_left_comm, ← zpow_natCast M k, ← zpow_add₀ hMpos.ne', add_neg_cancel, zpow_zero, mul_one]
    exact (mul_le_mul_of_nonneg_left hd_k (by positivity)).trans_eq hmul
  have hH_eq (u : ℝ) (hu : 0 < u) :
      R15Spec.profile U d (2 * Real.pi * M * y * u) = H u := by
    have hpos : 0 < 2 * Real.pi * M * y * u := by positivity
    rw [R15Spec.profile, ite_eq_left hpos]
    have hlog : Real.log (2 * Real.pi * M * y * u / d) = c₀ + Real.log u := by
      rw [mul_div_right_comm, Real.log_mul (by positivity) hu.ne']
    rw [hlog]
  have hw_eq_pos : ∀ u ∈ Set.Ioi (0 : ℝ), w u = Wsc u * H u := fun u hu => by
    unfold w Wsc; rw [hH_eq u hu]
  have hw_eq_zero : ∀ u ∈ Set.Iio (1 / 2 : ℝ), w u = 0 := fun u hu => by
    have h0 : Wsc u = 0 := hWsc_supp u (fun h => by linarith [h.1, show u < 1 / 2 from hu])
    unfold w; change Wsc u * _ = 0; simp [h0]
  have hH_sm : ContDiffOn ℝ 2 H (Set.Ioi 0) := by
    have hlog : ContDiffOn ℝ ∞ (fun u : ℝ => c₀ + Real.log u) (Set.Ioi 0) :=
      contDiffOn_const.add (Real.contDiffOn_log.mono fun u hu => (show (0 : ℝ) < u from hu).ne')
    have h1 : ContDiffOn ℝ ∞ (fun u : ℝ => (R15Spec.hat (c₀ + Real.log u) : ℂ)) (Set.Ioi 0) :=
      (Complex.ofRealCLM.contDiff.comp R15Spec.hat_smooth).comp_contDiffOn hlog
    have h2 : ContDiffOn ℝ ∞ (fun u : ℝ => spectralPhase U (c₀ + Real.log u)) (Set.Ioi 0) := by
      have hsp : ContDiff ℝ ∞ (fun s : ℝ => spectralPhase U s) := by
        unfold spectralPhase
        exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
      exact hsp.comp_contDiffOn hlog
    exact (h1.mul h2).of_le (by simp)
  have hw_sm : ContDiff ℝ 2 w := by
    rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hu : (1 / 4 : ℝ) < u
    · have hupos : (0 : ℝ) < u := by linarith
      have hloc : w =ᶠ[𝓝 u] fun t => Wsc t * H t := by
        filter_upwards [(isOpen_Ioi (a := (0 : ℝ))).mem_nhds hupos] with t ht
        exact hw_eq_pos t ht
      exact ((hWsc_sm.contDiffAt).mul
        (hH_sm.contDiffAt ((isOpen_Ioi (a := (0 : ℝ))).mem_nhds hupos))).congr_of_eventuallyEq hloc
    · have hu' : u ≤ 1 / 4 := not_lt.mp hu
      have hult : u ∈ Set.Iio (1 / 2 : ℝ) := by change u < 1 / 2; linarith
      have hloc : w =ᶠ[𝓝 u] 0 := by
        filter_upwards [isOpen_Iio.mem_nhds hult] with t ht
        exact hw_eq_zero t ht
      exact contDiffAt_const.congr_of_eventuallyEq hloc
  have hMh := hatC2_ge_one
  refine ⟨by positivity, hw_sm, fun k hk u => ?_⟩
  by_cases hu : u ∈ Set.Icc (1 / 2 : ℝ) 2
  · have hupos : 0 < u := by linarith [hu.1]
    have hloc : w =ᶠ[𝓝 u] fun t => Wsc t * H t := by
      filter_upwards [(isOpen_Ioi (a := (0 : ℝ))).mem_nhds hupos] with t ht
      exact hw_eq_pos t ht
    obtain ⟨hHd1, hHb0, hHb1, hHb2⟩ := profile_log_deriv_bounds (c₀ := c₀) hU hu.1
    change DifferentiableAt ℝ (deriv H) u at hHd1
    change ‖H u‖ ≤ hatC2 at hHb0
    change ‖deriv H u‖ ≤ 10 * hatC2 at hHb1
    change ‖deriv (deriv H) u‖ ≤ 120 * hatC2 at hHb2
    have hW0 : ‖Wsc u‖ ≤ K := by simpa [iteratedDeriv_zero] using hWsc_bd 0 (by decide) u
    have hW1 : ‖deriv Wsc u‖ ≤ K := by simpa [iteratedDeriv_one] using hWsc_bd 1 (by decide) u
    have hW2 : ‖deriv (deriv Wsc) u‖ ≤ K := by
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using hWsc_bd 2 (by decide) u
    have hWd0 : DifferentiableAt ℝ Wsc u := (hWsc_sm.differentiable (by decide)) u
    have hWd1 : DifferentiableAt ℝ (deriv Wsc) u :=
      (((contDiff_succ_iff_deriv (n := 1)).mp hWsc_sm).2.2.differentiable (by decide)) u
    have hHd0 : DifferentiableAt ℝ H u :=
      (hH_sm.contDiffAt ((isOpen_Ioi (a := (0 : ℝ))).mem_nhds hupos)).differentiableAt (by decide)
    interval_cases k
    · rw [iteratedDeriv_zero, hH_eq u hupos, norm_mul]
      exact (mul_le_mul hW0 hHb0 (norm_nonneg _) hK).trans (by nlinarith)
    · rw [iteratedDeriv_one, hloc.deriv_eq, deriv_fun_mul hWd0 hHd0]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul (deriv Wsc u) (H u), norm_mul (Wsc u) (deriv H u)]
      have a1 := mul_le_mul hW1 hHb0 (norm_nonneg _) hK
      have a2 := mul_le_mul hW0 hHb1 (norm_nonneg _) hK
      nlinarith
    · rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hder_loc : deriv w =ᶠ[𝓝 u] fun t => deriv Wsc t * H t + Wsc t * deriv H t := by
        filter_upwards [(isOpen_Ioi (a := (0 : ℝ))).mem_nhds hupos] with t ht
        have hloc_t : w =ᶠ[𝓝 t] fun x => Wsc x * H x := by
          filter_upwards [(isOpen_Ioi (a := (0 : ℝ))).mem_nhds ht] with x hx
          exact hw_eq_pos x hx
        rw [hloc_t.deriv_eq,
          deriv_fun_mul ((hWsc_sm.differentiable (by decide)) t)
            ((hH_sm.contDiffAt ((isOpen_Ioi (a := (0 : ℝ))).mem_nhds ht)).differentiableAt (by decide))]
      rw [hder_loc.deriv_eq,
        deriv_fun_add (hWd1.fun_mul hHd0) (hWd0.fun_mul hHd1),
        deriv_fun_mul hWd1 hHd0, deriv_fun_mul hWd0 hHd1]
      have h1 := norm_add_le (deriv (deriv Wsc) u * H u + deriv Wsc u * deriv H u)
        (deriv Wsc u * deriv H u + Wsc u * deriv (deriv H) u)
      have h2 := norm_add_le (deriv (deriv Wsc) u * H u) (deriv Wsc u * deriv H u)
      have h3 := norm_add_le (deriv Wsc u * deriv H u) (Wsc u * deriv (deriv H) u)
      rw [norm_mul (deriv (deriv Wsc) u) (H u), norm_mul (deriv Wsc u) (deriv H u)] at h2
      rw [norm_mul (deriv Wsc u) (deriv H u), norm_mul (Wsc u) (deriv (deriv H) u)] at h3
      have b1 := mul_le_mul hW2 hHb0 (norm_nonneg _) hK
      have b2 := mul_le_mul hW1 hHb1 (norm_nonneg _) hK
      have b3 := mul_le_mul hW0 hHb2 (norm_nonneg _) hK
      nlinarith
  · have hloc : w =ᶠ[𝓝 u] 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hu] with t ht
      have h0 : Wsc t = 0 := hWsc_supp t ht
      unfold w; change Wsc t * _ = 0; simp [h0]
    rw [hloc.iteratedDeriv_eq k, iteratedDeriv_const_zero, norm_zero]
    positivity

theorem smooth_packet_peakBound {W : ℝ → ℂ} {M K U d : ℝ} {ε : ℤ}
    (hM : 1 ≤ M) (hK : 0 ≤ K) (hU : |U| ≤ 4) (hd : 0 < d) (hε : |ε| = 1)
    (hW : ContDiff ℝ 2 W)
    (hsupp : ∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0)
    (hderiv : ∀ k : ℕ, k ≤ 2 → ∀ x, ‖iteratedDeriv k W x‖ ≤ K * M ^ (-(k : ℤ))) :
    PeakBound
      (R15Gram.packet ε (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * M⌋₊) (fun m => W (m : ℝ)))
      (lowHeight d M) (2 * highHeight d M) (850 * hatC2 * K * M) M := by
  have hMpos : 0 < M := by linarith
  have hMh := hatC2_ge_one
  have hha : 0 < lowHeight d M := (R15.broad_heights hd hMpos).1
  have hpkt_eq :
      R15Gram.packet ε (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * M⌋₊) (fun m => W (m : ℝ)) =
        R15Gram.packet ε (R15Spec.profile U d) (R15.leftBand M) (fun m => W (m : ℝ)) := by
    funext z
    unfold R15Gram.packet
    symm
    refine Finset.sum_subset ?_ ?_
    · intro m hm
      obtain ⟨h1, h2⟩ := (R15.mem_leftBand hMpos).mp hm
      refine Finset.mem_Icc.mpr ⟨?_, Nat.le_floor h2⟩
      have : (0 : ℝ) < (m : ℝ) := by linarith
      exact_mod_cast this
    · intro m _ hnot
      have hnot_mem : (m : ℝ) ∉ Set.Icc (M / 2) (2 * M) := by
        intro hmem
        exact hnot ((R15.mem_leftBand hMpos).mpr hmem)
      dsimp only
      rw [hsupp (m : ℝ) hnot_mem, zero_mul]
  have hsc : R15Gram.ScaledSupport (R15Spec.profile U d) (R15.leftBand M)
      (lowHeight d M) (2 * highHeight d M) :=
    R15.broad_scaled U hd hMpos fun _ hm => (R15.mem_leftBand hMpos).mp hm
  refine ⟨R15Gram.packet_continuous ε (R15Spec.profile_smooth U hd).continuous _ _,
    hpkt_eq ▸ R15Gram.packet_supported ε hsc _, by positivity, fun x y hy => ?_⟩
  have hypos : 0 < y := hha.trans_le hy.1
  rw [hpkt_eq, R15Gram.packet_point _ _ _ _ _ hypos]
  have hfactor :
      (∑ n ∈ R15.leftBand M,
          W (n : ℝ) * ((Real.sqrt y : ℂ) * R15Spec.profile U d (2 * Real.pi * (n : ℝ) * y)) *
            cuspPhase (ε * (n : ℤ)) x) =
        (Real.sqrt y : ℂ) *
          ∑ n ∈ R15.leftBand M,
            W (n : ℝ) * R15Spec.profile U d (2 * Real.pi * (n : ℝ) * y) *
              cuspPhase (ε * (n : ℤ)) x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hfactor, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg y),
    mul_assoc (Real.sqrt y)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg y)
  let w (u : ℝ) : ℂ := W (M * u) * R15Spec.profile U d (2 * Real.pi * M * y * u)
  have hctrl := smooth_scaled_product_ctrl hM hK hU hd hypos hW hsupp hderiv
  let f (i : ℤ) : ℂ := w ((i : ℝ) / M)
  have hgrid := hctrl.grid (show 0 ≤ 1 / M by positivity) 0
  have hgrid' (i : ℤ) : ‖f i‖ ≤ 141 * hatC2 * K ∧
      ‖R15.seedDiff f i‖ ≤ 141 * hatC2 * K * (1 / M) ∧
      ‖R15.seedDiff (R15.seedDiff f) i‖ ≤ 141 * hatC2 * K * (1 / M) * (1 / M) := by
    simpa only [f, add_zero, one_div, inv_mul_eq_div] using hgrid i
  set aZ : ℤ := 0
  set bZ : ℤ := ⌊2 * M⌋
  have hab : aZ ≤ bZ := Int.floor_nonneg.mpr (by linarith)
  have hf_supp (i : ℤ) (hi : i ∉ Finset.Icc aZ bZ) : f i = 0 := by
    have hnot : (i : ℝ) ∉ Set.Icc (M / 2) (2 * M) := by
      intro hmem
      apply hi
      refine Finset.mem_Icc.mpr ⟨?_, Int.le_floor.mpr hmem.2⟩
      exact_mod_cast (show (0 : ℝ) ≤ (i : ℝ) by linarith [hmem.1])
    have heq : M * ((i : ℝ) / M) = (i : ℝ) := mul_div_cancel₀ _ hMpos.ne'
    unfold f w
    rw [heq, hsupp (i : ℝ) hnot, zero_mul]
  have hsum_eq :
      (∑ n ∈ R15.leftBand M,
        W (n : ℝ) * R15Spec.profile U d (2 * Real.pi * (n : ℝ) * y) *
          cuspPhase (ε * (n : ℤ)) x) =
        ∑ h ∈ Finset.Icc aZ bZ, cuspPhase h ((ε : ℝ) * x) * f h := by
    have hinj : Set.InjOn (fun n : ℕ => (n : ℤ)) (R15.leftBand M : Set ℕ) :=
      fun _ _ _ _ h => Int.ofNat_injective h
    have hsub : (R15.leftBand M).image (fun n : ℕ => (n : ℤ)) ⊆ Finset.Icc aZ bZ := by
      intro i hi
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨_, h2⟩ := (R15.mem_leftBand hMpos).mp hn
      exact Finset.mem_Icc.mpr ⟨Int.natCast_nonneg n, Int.le_floor.mpr (by exact_mod_cast h2)⟩
    have h1 :
        (∑ n ∈ R15.leftBand M,
          W (n : ℝ) * R15Spec.profile U d (2 * Real.pi * (n : ℝ) * y) *
            cuspPhase (ε * (n : ℤ)) x) =
        ∑ i ∈ (R15.leftBand M).image (fun n : ℕ => (n : ℤ)),
          cuspPhase i ((ε : ℝ) * x) * f i := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun n _ => ?_
      have heq1 : M * ((n : ℝ) / M) = (n : ℝ) := mul_div_cancel₀ _ hMpos.ne'
      have heq2 : cuspPhase (ε * (n : ℤ)) x = cuspPhase (n : ℤ) ((ε : ℝ) * x) := by
        unfold cuspPhase; push_cast; congr 1; ring
      unfold f w
      rw [Int.cast_natCast, heq1, heq2, mul_comm]
      have harg : 2 * Real.pi * M * y * ((n : ℝ) / M) = 2 * Real.pi * (n : ℝ) * y := by
        field_simp [hMpos.ne']
      rw [harg]
    rw [h1]
    refine Finset.sum_subset hsub fun i _ hi => ?_
    have hnot : (i : ℝ) ∉ Set.Icc (M / 2) (2 * M) := by
      intro hmem
      have hi0 : 0 ≤ i := by exact_mod_cast (show (0 : ℝ) ≤ (i : ℝ) by linarith [hmem.1])
      have hto : (i.toNat : ℝ) = (i : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hi0
      apply hi
      refine Finset.mem_image.mpr ⟨i.toNat, (R15.mem_leftBand hMpos).mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩,
        Int.toNat_of_nonneg hi0⟩
    have heq : M * ((i : ℝ) / M) = (i : ℝ) := mul_div_cancel₀ _ hMpos.ne'
    unfold f w
    rw [heq, hsupp (i : ℝ) hnot, zero_mul, mul_zero]
  rw [hsum_eq]
  have hcard1 : ((Finset.Icc aZ bZ).card : ℝ) ≤ 3 * M := by
    have hc : (Finset.Icc aZ bZ).card = (bZ + 1).toNat := by rw [Int.card_Icc]; unfold aZ; omega
    rw [hc]
    have hnn : 0 ≤ bZ + 1 := by omega
    have hcast : (((bZ + 1).toNat : ℕ) : ℝ) = (bZ : ℝ) + 1 := by exact_mod_cast Int.toNat_of_nonneg hnn
    rw [hcast]
    linarith [Int.floor_le (2 * M)]
  have hcard2 : ((Finset.Icc (aZ - 2) bZ).card : ℝ) ≤ 6 * M := by
    have hc : (Finset.Icc (aZ - 2) bZ).card = (bZ + 3).toNat := by rw [Int.card_Icc]; unfold aZ; omega
    rw [hc]
    have hnn : 0 ≤ bZ + 3 := by omega
    have hcast : (((bZ + 3).toNat : ℕ) : ℝ) = (bZ : ℝ) + 3 := by exact_mod_cast Int.toNat_of_nonneg hnn
    rw [hcast]
    linarith [Int.floor_le (2 * M)]
  have hosc := R15.seed_osc_sq f hab hf_supp ((ε : ℝ) * x) hMpos.le (L := 850 * hatC2 * K * M) ?_ ?_
  · have hpk : R15.peak M ((ε : ℝ) * x) = R15.peak M x := by
      rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hε with rfl | rfl
      · simp
      · simp [R15.peak_neg_eq]
    simpa only [hpk] using hosc
  · refine (Finset.sum_le_sum fun i _ => (hgrid' i).1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_right hcard1 (show 0 ≤ 141 * hatC2 * K by positivity)
    nlinarith [mul_nonneg (show 0 ≤ hatC2 * K by positivity) hMpos.le]
  · have hsum2 :
        (∑ i ∈ Finset.Icc (aZ - 2) bZ, ‖R15.seedDiff (R15.seedDiff f) i‖) ≤
          6 * M * (141 * hatC2 * K * (1 / M) * (1 / M)) := by
      refine (Finset.sum_le_sum fun i _ => (hgrid' i).2.2).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard2 (by positivity)
    refine (mul_le_mul_of_nonneg_left hsum2 (sq_nonneg M)).trans ?_
    have hsimp : M ^ 2 * (6 * M * (141 * hatC2 * K * (1 / M) * (1 / M))) = 846 * hatC2 * K * M := by
      field_simp [hMpos.ne']
      ring
    rw [hsimp]
    nlinarith [mul_nonneg (show 0 ≤ hatC2 * K by positivity) hMpos.le]

/-! ### 3. Single-level `positiveCost` and `weightedPrice` bounds for smooth `W` -/

/-- Uniform single-level `positiveCost` bound for smooth `W` on `[M/2, 2M]` across ALL
`|U| ≤ 4` and `small / Y₁ ≤ d`. -/
theorem positiveCost_smooth_le (N : ℕ) [NeZero N] {W : ℝ → ℂ} {M K Y₁ U d : ℝ} {ε : ℤ} {τ : ℕ}
    (hM : 1 ≤ M) (hK : 0 ≤ K) (hY₁ : 1 ≤ Y₁) (hU : |U| ≤ 4) (hε : |ε| = 1)
    (hd_lo : R15Spec.small / Y₁ ≤ d)
    (hW : ContDiff ℝ 2 W)
    (hsupp : ∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0)
    (hderiv : ∀ k : ℕ, k ≤ 2 → ∀ x, ‖iteratedDeriv k W x‖ ≤ K * M ^ (-(k : ℤ)))
    (hτ : ∀ m : ℕ, 0 < m → m ≤ ⌊1 / lowHeight (R15Spec.small / Y₁) M⌋₊ ^ 2 →
      m.divisors.card ≤ τ) :
    let S := Finset.Icc 1 ⌊2 * M⌋₊
    let aY := lowHeight (R15Spec.small / Y₁) M
    R15Spec.positiveCost N ε (R15Spec.profile U d) S (fun m => W (m : ℝ)) ≤
      54 * K ^ 2 * M +
        18 * heightK * (850 * hatC2 * K) ^ 2 * (N : ℝ)⁻¹ *
          (80 * heightK ^ 2 * (1 + Real.log (max 1 (1 / aY))) * M ^ 2 +
            4096 * heightK * (τ : ℝ) * (1 / aY)) := by
  intro S aY
  have hMpos : 0 < M := by linarith
  have hYpos : 0 < Y₁ := by linarith
  have hsm := R15Spec.small_pos
  have hdY : 0 < R15Spec.small / Y₁ := div_pos hsm hYpos
  have hd : 0 < d := hdY.trans_le hd_lo
  obtain ⟨ha, hab, hlog⟩ := R15.broad_heights hd hMpos
  have haY_pos : 0 < aY := (R15.broad_heights hdY hMpos).1
  have haY_le : aY ≤ lowHeight d M := by
    unfold aY lowHeight
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd_lo (Real.exp_pos _).le) (by positivity)
  have hinv_le : 1 / lowHeight d M ≤ 1 / aY :=
    one_div_le_one_div_of_le haY_pos haY_le
  have hε0 : ε ≠ 0 := by intro h; simp [h] at hε
  have hpkt_eq :
      R15Gram.packet ε (R15Spec.profile U d) S (fun m => W (m : ℝ)) =
        R15Gram.packet ε (R15Spec.profile U d) (R15.leftBand M) (fun m => W (m : ℝ)) := by
    funext z
    unfold R15Gram.packet
    symm
    refine Finset.sum_subset ?_ ?_
    · intro m hm
      obtain ⟨h1, h2⟩ := (R15.mem_leftBand hMpos).mp hm
      refine Finset.mem_Icc.mpr ⟨?_, Nat.le_floor h2⟩
      have : (0 : ℝ) < (m : ℝ) := by linarith
      exact_mod_cast this
    · intro m _ hnot
      have hnot_mem : (m : ℝ) ∉ Set.Icc (M / 2) (2 * M) := fun hmem =>
        hnot ((R15.mem_leftBand hMpos).mpr hmem)
      dsimp only
      rw [hsupp (m : ℝ) hnot_mem, zero_mul]
  have hpos_eq :
      R15Spec.positiveCost N ε (R15Spec.profile U d) S (fun m => W (m : ℝ)) =
        R15Spec.positiveCost N ε (R15Spec.profile U d) (R15.leftBand M) (fun m => W (m : ℝ)) := by
    unfold R15Spec.positiveCost
    rw [hpkt_eq]
  rw [hpos_eq]
  have hsc : R15Gram.ScaledSupport (R15Spec.profile U d) (R15.leftBand M)
      (lowHeight d M) (2 * highHeight d M) :=
    R15.broad_scaled U hd hMpos fun _ hm => (R15.mem_leftBand hMpos).mp hm
  have hps := R15.positive_single N hε0 ha hab (R15Spec.profile_smooth U hd).continuous hsc
    (R15Gram.profile_bound U d) (fun m => W (m : ℝ))
  have hdiag : coeffSq (R15.leftBand M) (fun m => W (m : ℝ)) ≤ 3 * M * K ^ 2 := by
    unfold coeffSq
    refine (Finset.sum_le_card_nsmul _ _ (K ^ 2) fun m _ => ?_).trans ?_
    · have h0 : ‖W (m : ℝ)‖ ≤ K := by simpa [iteratedDeriv_zero] using hderiv 0 (by decide) (m : ℝ)
      exact pow_le_pow_left₀ (norm_nonneg _) h0 2
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (R15.left_card hM) (sq_nonneg K)
  have hpeak : PeakBound
      (R15Gram.packet ε (R15Spec.profile U d) (R15.leftBand M) (fun m => W (m : ℝ)))
      (lowHeight d M) (2 * highHeight d M) (850 * hatC2 * K * M) M := by
    rw [← hpkt_eq]
    exact smooth_packet_peakBound hM hK hU hd hε hW hsupp hderiv
  have hτ_d : ∀ m : ℕ, 0 < m → m ≤ ⌊1 / lowHeight d M⌋₊ ^ 2 → m.divisors.card ≤ τ := fun m hm hmd =>
    hτ m hm (hmd.trans (Nat.pow_le_pow_left (Nat.floor_mono hinv_le) 2))
  have hoff := off_peak_le N ha hab one_le_heightK (two_highHeight_le_heightK_sq hd hMpos) hM hpeak hτ_d
  refine hps.trans (add_le_add ?_ ?_)
  · calc
      Real.log (2 * highHeight d M / lowHeight d M) * coeffSq (R15.leftBand M) (fun m => W (m : ℝ))
          ≤ 18 * (3 * M * K ^ 2) := mul_le_mul hlog hdiag (coeffSq_nonneg _ _) (by norm_num)
      _ = 54 * K ^ 2 * M := by ring
  · refine hoff.trans ?_
    have hKnn : 0 ≤ heightK := le_trans zero_le_one one_le_heightK
    have hMh : 0 ≤ hatC2 := le_trans zero_le_one hatC2_ge_one
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast NeZero.pos N
    have hNinv_le : 1 / (lowHeight d M * (N : ℝ)) ≤ 1 / aY := by
      calc
        1 / (lowHeight d M * (N : ℝ)) = (1 / lowHeight d M) / (N : ℝ) := by rw [div_mul_eq_div_div]
        _ ≤ 1 / lowHeight d M := div_le_self (by positivity) hN1
        _ ≤ 1 / aY := hinv_le
    have hlog_le :
        Real.log (max 1 (1 / (lowHeight d M * (N : ℝ)))) ≤ Real.log (max 1 (1 / aY)) :=
      Real.log_le_log (by positivity) (max_le_max le_rfl hNinv_le)
    have hinv_M2 : 1 / (lowHeight d M * M ^ 2) ≤ (1 / aY) / M ^ 2 := by
      rw [div_div]
      exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right haY_le (sq_nonneg M))
    have hbrack :
        80 * heightK ^ 2 * (1 + Real.log (max 1 (1 / (lowHeight d M * (N : ℝ))))) +
            4096 * heightK * (τ : ℝ) / (lowHeight d M * M ^ 2) ≤
          80 * heightK ^ 2 * (1 + Real.log (max 1 (1 / aY))) +
            4096 * heightK * (τ : ℝ) * ((1 / aY) / M ^ 2) := by
      refine add_le_add ?_ ?_
      · gcongr
      · rw [div_eq_mul_inv (4096 * heightK * (τ : ℝ)), ← one_div]
        exact mul_le_mul_of_nonneg_left hinv_M2 (by positivity)
    have hRnn : 0 ≤ 80 * heightK ^ 2 * (1 + Real.log (max 1 (1 / aY))) +
        4096 * heightK * (τ : ℝ) * ((1 / aY) / M ^ 2) := by
      have : 0 ≤ Real.log (max 1 (1 / aY)) := Real.log_nonneg (le_max_left _ _)
      positivity
    calc
      Real.log (2 * highHeight d M / lowHeight d M) * heightK * (850 * hatC2 * K * M) ^ 2 * (N : ℝ)⁻¹ *
          (80 * heightK ^ 2 * (1 + Real.log (max 1 (1 / (lowHeight d M * (N : ℝ))))) +
            4096 * heightK * (τ : ℝ) / (lowHeight d M * M ^ 2))
          ≤ 18 * heightK * (850 * hatC2 * K * M) ^ 2 * (N : ℝ)⁻¹ *
              (80 * heightK ^ 2 * (1 + Real.log (max 1 (1 / aY))) +
                4096 * heightK * (τ : ℝ) * ((1 / aY) / M ^ 2)) := by
            have h1 : Real.log (2 * highHeight d M / lowHeight d M) * heightK * (850 * hatC2 * K * M) ^ 2 * (N : ℝ)⁻¹ ≤
                18 * heightK * (850 * hatC2 * K * M) ^ 2 * (N : ℝ)⁻¹ := by gcongr
            exact mul_le_mul h1 hbrack (by
              have : 0 ≤ Real.log (max 1 (1 / (lowHeight d M * (N : ℝ)))) :=
                Real.log_nonneg (le_max_left _ _)
              positivity) (by positivity)
      _ = 18 * heightK * (850 * hatC2 * K) ^ 2 * (N : ℝ)⁻¹ *
            (80 * heightK ^ 2 * (1 + Real.log (max 1 (1 / aY))) * M ^ 2 +
              4096 * heightK * (τ : ℝ) * (1 / aY)) := by
            field_simp [hMpos.ne']

/-- Uniform bound on the entire `j = 0` weighted spectral price `weightedPrice N ε Y₁ 0 S W`. -/
theorem weightedPrice_zero_smooth_le (N : ℕ) [NeZero N] {W : ℝ → ℂ} {M K Y₁ : ℝ} {ε : ℤ} {τ : ℕ}
    (hM : 1 ≤ M) (hK : 0 ≤ K) (hY₁ : 1 ≤ Y₁) (hε : |ε| = 1)
    (hW : ContDiff ℝ 2 W)
    (hsupp : ∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0)
    (hderiv : ∀ k : ℕ, k ≤ 2 → ∀ x, ‖iteratedDeriv k W x‖ ≤ K * M ^ (-(k : ℤ)))
    (hτ : ∀ m : ℕ, 0 < m → m ≤ ⌊1 / lowHeight (R15Spec.small / Y₁) M⌋₊ ^ 2 →
      m.divisors.card ≤ τ) :
    let S := Finset.Icc 1 ⌊2 * M⌋₊
    let aY := lowHeight (R15Spec.small / Y₁) M
    weightedPrice N ε Y₁ 0 S (fun m => W (m : ℝ)) ≤
      R15Spec.priceConstant *
        (54 * K ^ 2 * M +
          18 * heightK * (850 * hatC2 * K) ^ 2 * (N : ℝ)⁻¹ *
            (80 * heightK ^ 2 * (1 + Real.log (max 1 (1 / aY))) * M ^ 2 +
              4096 * heightK * (τ : ℝ) * (1 / aY))) := by
  intro S aY
  set Q :=
    54 * K ^ 2 * M +
      18 * heightK * (850 * hatC2 * K) ^ 2 * (N : ℝ)⁻¹ *
        (80 * heightK ^ 2 * (1 + Real.log (max 1 (1 / aY))) * M ^ 2 +
          4096 * heightK * (τ : ℝ) * (1 / aY))
  have hQ_nn : 0 ≤ Q := by
    have hKnn : 0 ≤ heightK := le_trans zero_le_one one_le_heightK
    have hMh : 0 ≤ hatC2 := le_trans zero_le_one hatC2_ge_one
    have haY : 0 < aY := (R15.broad_heights (div_pos R15Spec.small_pos (by linarith)) (by linarith)).1
    have hlog : 0 ≤ Real.log (max 1 (1 / aY)) := Real.log_nonneg (le_max_left _ _)
    unfold Q; positivity
  have hS_pos : ∀ n ∈ S, 0 < n := fun n hn => (Finset.mem_Icc.mp hn).1
  have hdom : R15Spec.Dominates N (2 ^ (2 * 0)) S (fun m => W (m : ℝ)) Q := by
    intro ε' hε' U d hU hd_lo _
    have hU4 : |U| ≤ 4 := by simpa using hU
    have hd_Y : R15Spec.small / Y₁ ≤ d := (div_le_self R15Spec.small_pos.le hY₁).trans hd_lo
    exact positiveCost_smooth_le N hM hK hY₁ hU4 hε' hd_Y hW hsupp hderiv hτ
  have hhol := hdom.hol hQ_nn
  have hord1 := hdom.ordinary (ε := ε) hQ_nn hS_pos hε (by decide : 1 ≤ 2 ^ (2 * 0)) _ (Or.inr rfl)
  have hord2 := hdom.ordinary (ε := -ε) hQ_nn hS_pos (by simpa using hε) (by decide : 1 ≤ 2 ^ (2 * 0)) _ (Or.inl rfl)
  have hexc : weightedExceptionalCost N ε Y₁ S (fun m => conj (W (m : ℝ))) ≤
      (exceptionalMinimum ^ 2)⁻¹ * Q := by
    refine (weightedExceptionalCost_le_positiveCost N ε hY₁ hS_pos (fun m => W (m : ℝ))).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact positiveCost_smooth_le N hM hK hY₁ (by simp) (by simpa using hε) le_rfl hW hsupp hderiv hτ
  unfold weightedPrice R15Spec.priceConstant
  simp only [mul_zero, pow_zero, Nat.cast_one, one_pow, mul_one] at hhol hord1 hord2 ⊢
  linarith

/-! ### 4. Analytic `log` / `rpow` absorption helpers -/

theorem log_le_rpow_const {η : ℝ} (hη : 0 < η) :
    ∀ x : ℝ, 1 ≤ x → Real.log x ≤ η⁻¹ * x ^ η := by
  intro x hx
  have hpos : 0 < x := by linarith
  have h1 : Real.log (x ^ η) ≤ x ^ η - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos η)
  rw [Real.log_rpow hpos] at h1
  have h2 : η * Real.log x ≤ x ^ η := by linarith
  exact (le_inv_mul_iff₀ hη).mpr h2

/-! ### 5. Contract 1 main theorem: level-averaged smooth Watt / Pascadi exceptional sieve -/

/-- **Contract 1 (Level-averaged smooth exceptional Maass large sieve, Watt 1995 / Pascadi 2024)**:
for any `δ > 0`, there exists `C > 0` such that for all `1 ≤ R₀, S₀`, `Q_lev = R₀ * S₀`,
`1 ≤ M ≤ Q_lev`, `1 ≤ Y₁ ≤ Q_lev`, any `C²` weight `W` supported on `[M/2, 2M]` with
`‖W^{(k)}‖ ≤ K * M^(-k)` (`k ≤ 2`), and any family of odd coprime pairs `Qset ⊆ [R₀, 2 R₀] × [S₀, 2 S₀]`
equipped with `WeightedSide` (as provided by `WeightedTrace.weighted_resolution`),
```
  ∑ q ∈ Qset, ∫ i, Y₁^(2 * a q i) * ‖∑ m ∈ Icc 1 ⌊2*M⌋₊, W m * B q i m‖^2 ∂(μ q 0)
    ≤ C * K^2 * Q_lev^δ * (Q_lev + Y₁) * M.
```
Applies identically to `P.B` (`ε = 1`), `P.B'` (`|ε| = 1`), `P.μd 0`, and `P.μd 0 + P.μc 0`,
and uniformly covers both `r ~ T², s ~ T²` and `r = 1, s ~ R²`. -/
theorem watt_smooth_sieve {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (R₀ S₀ : ℕ) (M Y₁ K : ℝ) (W : ℝ → ℂ),
        1 ≤ R₀ → 1 ≤ S₀ →
        let Q_lev : ℝ := (R₀ : ℝ) * (S₀ : ℝ)
        1 ≤ M → M ≤ Q_lev → 1 ≤ Y₁ → Y₁ ≤ Q_lev → 0 ≤ K →
        ContDiff ℝ 2 W →
        (∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0) →
        (∀ k : ℕ, k ≤ 2 → ∀ x, ‖iteratedDeriv k W x‖ ≤ K * M ^ (-(k : ℤ))) →
        ∀ (Qset : Finset (ℕ × ℕ)),
          (∀ q ∈ Qset, R₀ ≤ q.1 ∧ q.1 ≤ 2 * R₀ ∧ S₀ ≤ q.2 ∧ q.2 ≤ 2 * S₀) →
        ∀ (Ω : (ℕ × ℕ) → Type) [∀ q, MeasurableSpace (Ω q)]
          (μ : ∀ q, ℕ → Measure (Ω q))
          (B : ∀ q, Ω q → ℕ → ℂ) (a : ∀ q, Ω q → ℝ) (εq : (ℕ × ℕ) → ℤ),
          (∀ q ∈ Qset, |εq q| = 1) →
          (∀ q ∈ Qset, WeightedSide (q.1 * q.2) (εq q) (μ q) (B q) (a q)) →
        (∑ q ∈ Qset,
          ∫ i, Y₁ ^ (2 * a q i) *
            ‖∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, W (m : ℝ) * B q i m‖ ^ 2 ∂(μ q 0)) ≤
          C * K ^ 2 * Q_lev ^ δ * (Q_lev + Y₁) * M := by
  -- Choose integer `p ≥ 1` with `4 / p ≤ δ`, so `r3Tau (⌊C_a * Q_lev^2⌋^2) ≤ C_τ * Q_lev^δ`.
  set p : ℕ := ⌈4 / δ⌉₊ + 1
  have hp_pos : 0 < p := Nat.succ_pos _
  have hp_real : 4 / δ ≤ (p : ℝ) := le_trans (Nat.le_ceil _) (by unfold p; push_cast; linarith)
  have h4p_le : (4 : ℝ) / (p : ℝ) ≤ δ := by
    rw [div_le_iff₀ (by exact_mod_cast hp_pos)]
    have := (div_le_iff₀ hδ).mp hp_real
    linarith
  set Ca : ℝ := 4 * Real.pi / (R15Spec.small * Real.exp (-8))
  have hCa_ge1 : 1 ≤ Ca := by
    unfold Ca
    rw [one_le_div (mul_pos R15Spec.small_pos (Real.exp_pos _))]
    have hsm1 : R15Spec.small ≤ 1 := R15Spec.small_le_one
    have hexp1 : Real.exp (-8) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hpi : (1 : ℝ) ≤ 4 * Real.pi := by linarith [Real.pi_gt_three]
    nlinarith [R15Spec.small_pos, Real.exp_pos (-8)]
  have hCa_pos : 0 < Ca := lt_of_lt_of_le zero_lt_one hCa_ge1
  set Cdiv : ℝ := (p : ℝ) ^ (2 ^ p : ℕ) * (Ca ^ 2) ^ (1 / (p : ℝ))
  have hCdiv_pos : 0 < Cdiv := by unfold Cdiv; positivity
  set Clog : ℝ := 1 + δ⁻¹ * Ca ^ δ
  have hClog_pos : 0 < Clog := by unfold Clog; positivity
  have hMh := hatC2_ge_one
  have hK1 := one_le_heightK
  have hPC := R15Spec.priceConstant_pos
  set C : ℝ :=
    R15Spec.priceConstant *
      (216 + 72 * heightK * (850 * hatC2) ^ 2 *
        (80 * heightK ^ 2 * (1 + Real.log Ca + (δ / 2)⁻¹) + 4096 * heightK * Cdiv * Ca))
  have hC_pos : 0 < C := by
    have hlogCa : 0 ≤ Real.log Ca := Real.log_nonneg hCa_ge1
    unfold C; positivity
  refine ⟨C, hC_pos, ?_⟩
  intro R₀ S₀ M Y₁ K W hR₀ hS₀ Q_lev hM1 hMQ hY1 hYQ hK hW hsupp hderiv Qset hQset Ω _ μ B a εq hεq hWside
  have hQ1 : 1 ≤ Q_lev := by
    unfold Q_lev
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hR₀) (by exact_mod_cast hS₀)
  have hQpos : 0 < Q_lev := lt_of_lt_of_le zero_lt_one hQ1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hYpos : 0 < Y₁ := lt_of_lt_of_le zero_lt_one hY1
  set S := Finset.Icc 1 ⌊2 * M⌋₊
  have hS_pos : ∀ n ∈ S, 0 < n := fun n hn => (Finset.mem_Icc.mp hn).1
  set aY := lowHeight (R15Spec.small / Y₁) M
  have haY_inv : 1 / aY = Ca * Y₁ * M := by
    unfold aY lowHeight Ca
    field_simp [R15Spec.small_pos.ne', hYpos.ne', hMpos.ne', (Real.exp_pos (-8)).ne', Real.pi_pos.ne']
  set Xτ : ℕ := ⌊1 / aY⌋₊ ^ 2
  set τ : ℕ := r3Tau Xτ
  have hτ_bd : ∀ m : ℕ, 0 < m → m ≤ Xτ → m.divisors.card ≤ τ := fun m hm hmx => r3Tau_bound hm hmx
  have hτ_le : (τ : ℝ) ≤ Cdiv * Q_lev ^ δ := by
    have h1 := r3Tau_rpow Xτ p hp_pos
    have hXτ_le : (Xτ : ℝ) ≤ Ca ^ 2 * Q_lev ^ 4 := by
      unfold Xτ
      push_cast
      have hfl : (⌊1 / aY⌋₊ : ℝ) ≤ Ca * Y₁ * M :=
        (Nat.floor_le (by rw [haY_inv]; positivity)).trans_eq haY_inv
      have hsq : (⌊1 / aY⌋₊ : ℝ) ^ 2 ≤ (Ca * Y₁ * M) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hfl 2
      have hYM : Y₁ * M ≤ Q_lev ^ 2 := by
        rw [sq]; exact mul_le_mul hYQ hMQ hMpos.le hQpos.le
      calc
        (⌊1 / aY⌋₊ : ℝ) ^ 2 ≤ Ca ^ 2 * (Y₁ * M) ^ 2 := by linarith [show (Ca * Y₁ * M) ^ 2 = Ca ^ 2 * (Y₁ * M) ^ 2 by ring]
        _ ≤ Ca ^ 2 * (Q_lev ^ 2) ^ 2 := by gcongr
        _ = Ca ^ 2 * Q_lev ^ 4 := by ring
    refine h1.trans ?_
    have hr1 : (Xτ : ℝ) ^ (1 / (p : ℝ)) ≤ (Ca ^ 2 * Q_lev ^ 4) ^ (1 / (p : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hXτ_le (by positivity)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast Q_lev 4,
      ← Real.rpow_mul hQpos.le] at hr1
    have hQpow : Q_lev ^ ((4 : ℝ) * (1 / (p : ℝ))) ≤ Q_lev ^ δ :=
      Real.rpow_le_rpow_of_exponent_le hQ1 (by rw [mul_one_div]; exact h4p_le)
    calc
      (p : ℝ) ^ (2 ^ p : ℕ) * (Xτ : ℝ) ^ (1 / (p : ℝ))
          ≤ (p : ℝ) ^ (2 ^ p : ℕ) * ((Ca ^ 2) ^ (1 / (p : ℝ)) * Q_lev ^ ((4 : ℝ) * (1 / (p : ℝ)))) :=
        mul_le_mul_of_nonneg_left hr1 (by positivity)
      _ = Cdiv * Q_lev ^ ((4 : ℝ) * (1 / (p : ℝ))) := by unfold Cdiv; ring
      _ ≤ Cdiv * Q_lev ^ δ := mul_le_mul_of_nonneg_left hQpow hCdiv_pos.le
  have hlog_le : 1 + Real.log (max 1 (1 / aY)) ≤ (1 + Real.log Ca + (δ / 2)⁻¹) * Q_lev ^ δ := by
    have h1aY : 1 ≤ 1 / aY := by
      rw [haY_inv]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCa_ge1 hY1) hM1
    rw [max_eq_right h1aY, haY_inv]
    have hYM : Y₁ * M ≤ Q_lev ^ 2 := by rw [sq]; exact mul_le_mul hYQ hMQ hMpos.le hQpos.le
    have hlog1 : Real.log (Ca * Y₁ * M) ≤ Real.log Ca + Real.log (Q_lev ^ 2) := by
      rw [mul_assoc, Real.log_mul hCa_pos.ne' (by positivity)]
      exact add_le_add le_rfl (Real.log_le_log (by positivity) hYM)
    have hlogQ : Real.log (Q_lev ^ 2) ≤ (δ / 2)⁻¹ * Q_lev ^ δ := by
      have hQ2 : (1 : ℝ) ≤ Q_lev ^ 2 := one_le_pow₀ hQ1
      have hl := log_le_rpow_const (half_pos hδ) (Q_lev ^ 2) hQ2
      have hr : (Q_lev ^ 2) ^ (δ / 2) = Q_lev ^ δ := by
        rw [← Real.rpow_natCast Q_lev 2, ← Real.rpow_mul hQpos.le]
        congr 1; push_cast; ring
      rwa [hr] at hl
    have hQδ1 : 1 ≤ Q_lev ^ δ := Real.one_le_rpow hQ1 hδ.le
    have hlogCa_nn : 0 ≤ Real.log Ca := Real.log_nonneg hCa_ge1
    nlinarith [hlog1, hlogQ, hQδ1]
  have hQcard : (Qset.card : ℝ) ≤ 4 * Q_lev := by
    have hsub : Qset ⊆ Finset.Icc R₀ (2 * R₀) ×ˢ Finset.Icc S₀ (2 * S₀) := by
      intro q hq
      have h := hQset q hq
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h.1, h.2.1⟩, Finset.mem_Icc.mpr ⟨h.2.2.1, h.2.2.2⟩⟩
    have hc : Qset.card ≤ (R₀ + 1) * (S₀ + 1) := by
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc,
        show 2 * R₀ + 1 - R₀ = R₀ + 1 by omega, show 2 * S₀ + 1 - S₀ = S₀ + 1 by omega]
    have hR1 : (1 : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hR₀
    have hS1 : (1 : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast hS₀
    have hR2 : (R₀ : ℝ) + 1 ≤ 2 * (R₀ : ℝ) := by linarith
    have hS2 : (S₀ : ℝ) + 1 ≤ 2 * (S₀ : ℝ) := by linarith
    have hcR : (Qset.card : ℝ) ≤ ((R₀ : ℝ) + 1) * ((S₀ : ℝ) + 1) := by exact_mod_cast hc
    exact hcR.trans (by unfold Q_lev; nlinarith)
  have hrecip : (∑ q ∈ Qset, ((q.1 * q.2 : ℕ) : ℝ)⁻¹) ≤ 4 := by
    have heach (q : ℕ × ℕ) (hq : q ∈ Qset) : ((q.1 * q.2 : ℕ) : ℝ)⁻¹ ≤ Q_lev⁻¹ := by
      have h := hQset q hq
      have hge : Q_lev ≤ ((q.1 * q.2 : ℕ) : ℝ) := by
        unfold Q_lev; push_cast
        exact mul_le_mul (by exact_mod_cast h.1) (by exact_mod_cast h.2.2.1) (by positivity) (by positivity)
      exact inv_anti₀ hQpos hge
    refine (Finset.sum_le_sum heach).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    calc
      (Qset.card : ℝ) * Q_lev⁻¹ ≤ (4 * Q_lev) * Q_lev⁻¹ :=
        mul_le_mul_of_nonneg_right hQcard (by positivity)
      _ = 4 := by field_simp [hQpos.ne']
  -- Sum the single-level weighted spectral bound over all `q ∈ Qset`.
  set B_off : ℝ :=
    18 * heightK * (850 * hatC2 * K) ^ 2 *
      (80 * heightK ^ 2 * (1 + Real.log (max 1 (1 / aY))) * M ^ 2 +
        4096 * heightK * (τ : ℝ) * (1 / aY))
  have hBoff_nn : 0 ≤ B_off := by
    have hlog : 0 ≤ Real.log (max 1 (1 / aY)) := Real.log_nonneg (le_max_left _ _)
    have haY : 0 < aY := (R15.broad_heights (div_pos R15Spec.small_pos hYpos) hMpos).1
    unfold B_off; positivity
  have hsum_step :
      (∑ q ∈ Qset,
        ∫ i, Y₁ ^ (2 * a q i) *
          ‖∑ m ∈ S, W (m : ℝ) * B q i m‖ ^ 2 ∂(μ q 0)) ≤
      ∑ q ∈ Qset,
        R15Spec.priceConstant * (54 * K ^ 2 * M + B_off * ((q.1 * q.2 : ℕ) : ℝ)⁻¹) := by
    refine Finset.sum_le_sum fun q hq => ?_
    have h := hQset q hq
    have hqpos : 0 < q.1 * q.2 := Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one (hR₀.trans h.1))
      (lt_of_lt_of_le Nat.zero_lt_one (hS₀.trans h.2.2.1))
    let : NeZero (q.1 * q.2) := ⟨hqpos.ne'⟩
    have hwb := (hWside q hq Y₁ hY1 0 S hS_pos (fun m => W (m : ℝ))).2
    have hpkt_simp :
        (fun i => Y₁ ^ (2 * a q i) * ‖packet (B q) S (fun m => W (m : ℝ)) 0 i‖ ^ 2) =
          (fun i => Y₁ ^ (2 * a q i) * ‖∑ m ∈ S, W (m : ℝ) * B q i m‖ ^ 2) := by
      funext i; simp [packet]
    rw [hpkt_simp] at hwb
    refine hwb.trans ?_
    refine (weightedPrice_zero_smooth_le (q.1 * q.2) hM1 hK hY1 (hεq q hq) hW hsupp hderiv hτ_bd).trans_eq ?_
    unfold B_off
    ring
  refine hsum_step.trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have hQδ1 : 1 ≤ Q_lev ^ δ := Real.one_le_rpow hQ1 hδ.le
  have h1 : (Qset.card : ℝ) * (54 * K ^ 2 * M) ≤ 216 * K ^ 2 * Q_lev ^ δ * (Q_lev + Y₁) * M := by
    calc
      (Qset.card : ℝ) * (54 * K ^ 2 * M) ≤ (4 * Q_lev) * (54 * K ^ 2 * M) :=
        mul_le_mul_of_nonneg_right hQcard (by positivity)
      _ = 216 * K ^ 2 * 1 * Q_lev * M := by ring
      _ ≤ 216 * K ^ 2 * Q_lev ^ δ * (Q_lev + Y₁) * M := by
        have hQY : Q_lev ≤ Q_lev + Y₁ := by linarith
        gcongr
  have h2 : B_off * (∑ q ∈ Qset, ((q.1 * q.2 : ℕ) : ℝ)⁻¹) ≤
      72 * heightK * (850 * hatC2) ^ 2 *
        (80 * heightK ^ 2 * (1 + Real.log Ca + (δ / 2)⁻¹) + 4096 * heightK * Cdiv * Ca) *
        K ^ 2 * Q_lev ^ δ * (Q_lev + Y₁) * M := by
    have hmul4 : B_off * (∑ q ∈ Qset, ((q.1 * q.2 : ℕ) : ℝ)⁻¹) ≤ 4 * B_off := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hrecip hBoff_nn
    refine hmul4.trans ?_
    have hM2 : M ^ 2 ≤ (Q_lev + Y₁) * M := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by linarith) hMpos.le
    have hterm1 :
        80 * heightK ^ 2 * (1 + Real.log (max 1 (1 / aY))) * M ^ 2 ≤
          80 * heightK ^ 2 * (1 + Real.log Ca + (δ / 2)⁻¹) * Q_lev ^ δ * (Q_lev + Y₁) * M := by
      calc
        80 * heightK ^ 2 * (1 + Real.log (max 1 (1 / aY))) * M ^ 2
            ≤ 80 * heightK ^ 2 * ((1 + Real.log Ca + (δ / 2)⁻¹) * Q_lev ^ δ) * ((Q_lev + Y₁) * M) := by
              have hlogCa : 0 ≤ Real.log Ca := Real.log_nonneg hCa_ge1
              have hlognn : 0 ≤ 1 + Real.log (max 1 (1 / aY)) := by
                have := Real.log_nonneg (le_max_left (1 : ℝ) (1 / aY)); linarith
              gcongr
        _ = _ := by ring
    have hterm2 :
        4096 * heightK * (τ : ℝ) * (1 / aY) ≤
          4096 * heightK * Cdiv * Ca * Q_lev ^ δ * (Q_lev + Y₁) * M := by
      rw [haY_inv]
      have hYQ_add : Y₁ ≤ Q_lev + Y₁ := by linarith
      calc
        4096 * heightK * (τ : ℝ) * (Ca * Y₁ * M)
            ≤ 4096 * heightK * (Cdiv * Q_lev ^ δ) * (Ca * (Q_lev + Y₁) * M) := by gcongr
        _ = _ := by ring
    unfold B_off
    have hsum_t :
        80 * heightK ^ 2 * (1 + Real.log (max 1 (1 / aY))) * M ^ 2 +
            4096 * heightK * (τ : ℝ) * (1 / aY) ≤
          (80 * heightK ^ 2 * (1 + Real.log Ca + (δ / 2)⁻¹) + 4096 * heightK * Cdiv * Ca) *
            Q_lev ^ δ * (Q_lev + Y₁) * M := by linarith
    calc
      4 * (18 * heightK * (850 * hatC2 * K) ^ 2 *
          (80 * heightK ^ 2 * (1 + Real.log (max 1 (1 / aY))) * M ^ 2 +
            4096 * heightK * (τ : ℝ) * (1 / aY)))
          ≤ 4 * (18 * heightK * (850 * hatC2 * K) ^ 2 *
              ((80 * heightK ^ 2 * (1 + Real.log Ca + (δ / 2)⁻¹) + 4096 * heightK * Cdiv * Ca) *
                Q_lev ^ δ * (Q_lev + Y₁) * M)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_t (by positivity)) (by norm_num)
      _ = _ := by ring
  calc
    R15Spec.priceConstant *
        ((Qset.card : ℝ) * (54 * K ^ 2 * M) + B_off * ∑ q ∈ Qset, ((q.1 * q.2 : ℕ) : ℝ)⁻¹)
        ≤ R15Spec.priceConstant *
            (216 * K ^ 2 * Q_lev ^ δ * (Q_lev + Y₁) * M +
              72 * heightK * (850 * hatC2) ^ 2 *
                (80 * heightK ^ 2 * (1 + Real.log Ca + (δ / 2)⁻¹) + 4096 * heightK * Cdiv * Ca) *
                K ^ 2 * Q_lev ^ δ * (Q_lev + Y₁) * M) :=
      mul_le_mul_of_nonneg_left (add_le_add h1 h2) hPC.le
    _ = C * K ^ 2 * Q_lev ^ δ * (Q_lev + Y₁) * M := by unfold C; ring

/-- Convenience specialization of `watt_smooth_sieve` directly to `∂((P q hq).μd 0)`
(matching Slot 3's Contract 1 signature verbatim, for BOTH `P.B` and `P.B'`). -/
theorem watt_smooth_sieve_discrete {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (R₀ S₀ : ℕ) (M Y₁ K : ℝ) (W : ℝ → ℂ),
        1 ≤ R₀ → 1 ≤ S₀ →
        let Q_lev : ℝ := (R₀ : ℝ) * (S₀ : ℝ)
        1 ≤ M → M ≤ Q_lev → 1 ≤ Y₁ → Y₁ ≤ Q_lev → 0 ≤ K →
        ContDiff ℝ 2 W →
        (∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0) →
        (∀ k : ℕ, k ≤ 2 → ∀ x, ‖iteratedDeriv k W x‖ ≤ K * M ^ (-(k : ℤ))) →
        ∀ (Qset : Finset (ℕ × ℕ)),
          (∀ q ∈ Qset, R₀ ≤ q.1 ∧ q.1 ≤ 2 * R₀ ∧ S₀ ≤ q.2 ∧ q.2 ≤ 2 * S₀) →
        ∀ (Ω : (ℕ × ℕ) → Type) [∀ q, MeasurableSpace (Ω q)]
          (μd μc : ∀ q, ℕ → Measure (Ω q))
          (B : ∀ q, Ω q → ℕ → ℂ) (a : ∀ q, Ω q → ℝ) (εq : (ℕ × ℕ) → ℤ),
          (∀ q ∈ Qset, |εq q| = 1) →
          (∀ q ∈ Qset, WeightedSide (q.1 * q.2) (εq q) (fun j => μd q j + μc q j) (B q) (a q)) →
        (∑ q ∈ Qset,
          ∫ i, Y₁ ^ (2 * a q i) *
            ‖∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, W (m : ℝ) * B q i m‖ ^ 2 ∂(μd q 0)) ≤
          C * K ^ 2 * Q_lev ^ δ * (Q_lev + Y₁) * M := by
  obtain ⟨C, hC, hmain⟩ := watt_smooth_sieve hδ
  refine ⟨C, hC, ?_⟩
  intro R₀ S₀ M Y₁ K W hR₀ hS₀ Q_lev hM1 hMQ hY1 hYQ hK hW hsupp hderiv Qset hQset Ω _ μd μc B a εq hεq hWside
  have hle :
      (∑ q ∈ Qset,
        ∫ i, Y₁ ^ (2 * a q i) *
          ‖∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, W (m : ℝ) * B q i m‖ ^ 2 ∂(μd q 0)) ≤
      ∑ q ∈ Qset,
        ∫ i, Y₁ ^ (2 * a q i) *
          ‖∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, W (m : ℝ) * B q i m‖ ^ 2 ∂(μd q 0 + μc q 0) := by
    refine Finset.sum_le_sum fun q hq => ?_
    have hS_pos : ∀ n ∈ Finset.Icc 1 ⌊2 * M⌋₊, 0 < n := fun n hn => (Finset.mem_Icc.mp hn).1
    have hint := (hWside q hq Y₁ hY1 0 (Finset.Icc 1 ⌊2 * M⌋₊) hS_pos (fun m => W (m : ℝ))).1
    have hpkt_simp :
        (fun i => Y₁ ^ (2 * a q i) * ‖packet (B q) (Finset.Icc 1 ⌊2 * M⌋₊) (fun m => W (m : ℝ)) 0 i‖ ^ 2) =
          (fun i => Y₁ ^ (2 * a q i) * ‖∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, W (m : ℝ) * B q i m‖ ^ 2) := by
      funext i; simp [packet]
    rw [hpkt_simp] at hint
    exact integral_mono_measure (Measure.le_add_right le_rfl)
      (Eventually.of_forall fun i => mul_nonneg (Real.rpow_nonneg (by linarith) _) (sq_nonneg _)) hint
  exact hle.trans (hmain R₀ S₀ M Y₁ K W hR₀ hS₀ hM1 hMQ hY1 hYQ hK hW hsupp hderiv
    Qset hQset Ω (fun q j => μd q j + μc q j) B a εq hεq hWside)

end Bfi47Spec.Watt
end
