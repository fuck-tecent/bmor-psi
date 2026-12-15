import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsPoisson2DFreq
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsSelbergCoprime
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsMasterBilinLow
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsPoisson2DExp

/-!
Part 2 (`τ₃ * d` shifted convolution at `x^(8/9 + ε)`, `1 ≤ h ≤ x^(2/3)`):
Shared Selberg+Fourier separation bridge (`ScsPoisson2DBridge`).
-/

noncomputable section

namespace Bfi47Scs

open Complex Finset Filter MeasureTheory Set
open scoped FourierTransform BigOperators ContDiff Topology
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal

/-! ### 1. Oscillatory Bump Fourier Helper & `scsSubOscW` -/

/-- Uniform iterated derivative bound for `w ↦ scsBumpLog 4 w * exp(I * α * exp w)`. -/
theorem scs_bumpLog4_osc_iteratedDeriv_bound (r : ℕ) :
    ∃ C_r : ℝ, 0 < C_r ∧ ∀ α w : ℝ,
      ‖iteratedDeriv r (fun t : ℝ =>
        ((scsBumpLog 4 t : ℝ) : ℂ) * Complex.exp (Complex.I * ((α * Real.exp t : ℝ) : ℂ))) w‖ ≤
        C_r * (1 + |α|) ^ r := by
  have hpre_bd : ∀ (i : ℕ) (α w : ℝ), w ∈ Set.Icc (-5 : ℝ) 5 →
      ‖iteratedDeriv i (fun t : ℝ => Complex.I * ((α * Real.exp t : ℝ) : ℂ)) w‖ ≤
        Real.exp 5 * (1 + |α|) := fun i α w hw => by
    have hfun : (fun t : ℝ => Complex.I * ((α * Real.exp t : ℝ) : ℂ)) =
        fun t : ℝ => (Complex.I * (α : ℂ)) * Complex.exp (t : ℂ) := by
      funext t; simp [Complex.ofReal_exp]; ring
    rw [hfun]
    have heq_i : ∀ (j : ℕ) (t : ℝ),
        iteratedDeriv j (fun u : ℝ => (Complex.I * (α : ℂ)) * Complex.exp (u : ℂ)) t =
          (Complex.I * (α : ℂ)) * Complex.exp (t : ℂ) := fun j => by
      induction j with
      | zero => intro t; simp
      | succ j' ihj =>
        intro t
        rw [iteratedDeriv_succ, show iteratedDeriv j' (fun u : ℝ => (Complex.I * (α : ℂ)) * Complex.exp (u : ℂ)) =
          fun u : ℝ => (Complex.I * (α : ℂ)) * Complex.exp (u : ℂ) from funext ihj]
        exact ((Complex.hasDerivAt_exp (t : ℂ)).comp_ofReal.const_mul _).deriv
    rw [heq_i i w, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos w)]
    calc |α| * Real.exp w ≤ (1 + |α|) * Real.exp 5 :=
          mul_le_mul (by linarith) (Real.exp_le_exp.mpr hw.2) (Real.exp_pos _).le (by positivity)
      _ = Real.exp 5 * (1 + |α|) := by ring
  have hexp_osc : ∀ m : ℕ, ∃ E_m : ℝ, 0 < E_m ∧ ∀ j ≤ m, ∀ α w : ℝ, w ∈ Set.Icc (-5 : ℝ) 5 →
      ‖iteratedDeriv j (fun t : ℝ => Complex.exp (Complex.I * ((α * Real.exp t : ℝ) : ℂ))) w‖ ≤
        E_m * (1 + |α|) ^ j := by
    intro m
    induction m with
    | zero =>
      refine ⟨1, one_pos, fun j hj α w _ => ?_⟩
      have hj0 : j = 0 := by omega
      subst hj0
      simp only [iteratedDeriv_zero, pow_zero, mul_one]
      rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    | succ m' ihm =>
      obtain ⟨Em, hEm_pos, hEm⟩ := ihm
      have hderiv_eq : ∀ α : ℝ,
          deriv (fun t : ℝ => Complex.exp (Complex.I * ((α * Real.exp t : ℝ) : ℂ))) =
          fun t : ℝ => (Complex.I * ((α * Real.exp t : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((α * Real.exp t : ℝ) : ℂ)) := fun α => by
        funext t
        have h1 : HasDerivAt (fun u : ℝ => Complex.I * ((α * Real.exp u : ℝ) : ℂ))
            (Complex.I * ((α * Real.exp t : ℝ) : ℂ)) t :=
          ((Real.hasDerivAt_exp t).const_mul α).ofReal_comp.const_mul Complex.I
        exact (h1.cexp.deriv).trans (by ring)
      let E_next : ℝ := max Em ((2 : ℝ) ^ m' * Real.exp 5 * Em)
      have hEnext_pos : 0 < E_next := lt_of_lt_of_le hEm_pos (le_max_left _ _)
      refine ⟨E_next, hEnext_pos, fun j hj α w hw => ?_⟩
      rcases lt_or_eq_of_le hj with hlt | rfl
      · exact (hEm j (Nat.lt_succ_iff.mp hlt) α w hw).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      · rw [iteratedDeriv_succ', hderiv_eq α]
        have hsm1 : ContDiff ℝ ∞ (fun t : ℝ => Complex.I * ((α * Real.exp t : ℝ) : ℂ)) :=
          contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Real.contDiff_exp))
        have hsm2 : ContDiff ℝ ∞ (fun t : ℝ => Complex.exp (Complex.I * ((α * Real.exp t : ℝ) : ℂ))) := hsm1.cexp
        change ‖iteratedDeriv m' ((fun t : ℝ => Complex.I * ((α * Real.exp t : ℝ) : ℂ)) *
          (fun t : ℝ => Complex.exp (Complex.I * ((α * Real.exp t : ℝ) : ℂ)))) w‖ ≤ _
        rw [iteratedDeriv_mul (hsm1.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
          (hsm2.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
        refine (norm_sum_le _ _).trans ?_
        have h1a : (1 : ℝ) ≤ 1 + |α| := by linarith [abs_nonneg α]
        calc ∑ i ∈ Finset.range (m' + 1),
                ‖(m'.choose i : ℂ) *
                  iteratedDeriv i (fun t : ℝ => Complex.I * ((α * Real.exp t : ℝ) : ℂ)) w *
                  iteratedDeriv (m' - i) (fun t : ℝ => Complex.exp (Complex.I * ((α * Real.exp t : ℝ) : ℂ))) w‖
            ≤ ∑ i ∈ Finset.range (m' + 1), (m'.choose i : ℝ) * (Real.exp 5 * Em * (1 + |α|) ^ (m' + 1)) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hi_le : i ≤ m' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              rw [norm_mul, norm_mul, Complex.norm_natCast, mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              have h1 := hpre_bd i α w hw
              have h2 := (hEm (m' - i) (Nat.sub_le m' i) α w hw).trans
                (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1a (Nat.sub_le m' i)) hEm_pos.le)
              calc ‖iteratedDeriv i _ w‖ * ‖iteratedDeriv (m' - i) _ w‖
                  ≤ (Real.exp 5 * (1 + |α|)) * (Em * (1 + |α|) ^ m') :=
                    mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
                _ = Real.exp 5 * Em * (1 + |α|) ^ (m' + 1) := by rw [pow_succ']; ring
          _ = (∑ i ∈ Finset.range (m' + 1), (m'.choose i : ℝ)) * (Real.exp 5 * Em * (1 + |α|) ^ (m' + 1)) := by
              rw [← Finset.sum_mul]
          _ = ((2 : ℝ) ^ m' * Real.exp 5 * Em) * (1 + |α|) ^ (m' + 1) := by
              have hbin : (∑ i ∈ Finset.range (m' + 1), (m'.choose i : ℝ)) = (2 : ℝ) ^ m' := by
                exact_mod_cast Nat.sum_range_choose m'
              rw [hbin]; ring
          _ ≤ E_next * (1 + |α|) ^ (m' + 1) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  choose Mb hMb_pos hMb using scsBumpLog_iteratedDeriv_bound
  obtain ⟨Er, hEr_pos, hEr⟩ := hexp_osc r
  let B_max : ℝ := ∑ i ∈ Finset.range (r + 1), (Mb i + 1)
  have hBmax_pos : 0 < B_max := Finset.sum_pos (fun i _ => by linarith [hMb_pos i]) ⟨0, Finset.mem_range.mpr (by omega)⟩
  refine ⟨(2 : ℝ) ^ r * B_max * Er, by positivity, fun α w => ?_⟩
  by_cases hw : w ∈ Set.Icc (-5 : ℝ) 5
  · have hsm1 : ContDiff ℝ ∞ (fun t : ℝ => ((scsBumpLog 4 t : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (scsBumpLog_contDiff 4)
    have hsm2 : ContDiff ℝ ∞ (fun t : ℝ => Complex.exp (Complex.I * ((α * Real.exp t : ℝ) : ℂ))) :=
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Real.contDiff_exp))).cexp
    change ‖iteratedDeriv r ((fun t : ℝ => ((scsBumpLog 4 t : ℝ) : ℂ)) *
      (fun t : ℝ => Complex.exp (Complex.I * ((α * Real.exp t : ℝ) : ℂ)))) w‖ ≤ _
    rw [iteratedDeriv_mul (hsm1.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
      (hsm2.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
    refine (norm_sum_le _ _).trans ?_
    have h1a : (1 : ℝ) ≤ 1 + |α| := by linarith [abs_nonneg α]
    calc ∑ i ∈ Finset.range (r + 1),
            ‖(r.choose i : ℂ) *
              iteratedDeriv i (fun t : ℝ => ((scsBumpLog 4 t : ℝ) : ℂ)) w *
              iteratedDeriv (r - i) (fun t : ℝ => Complex.exp (Complex.I * ((α * Real.exp t : ℝ) : ℂ))) w‖
        ≤ ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * (B_max * (Er * (1 + |α|) ^ r)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi_le : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [norm_mul, norm_mul, Complex.norm_natCast, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have h1 : ‖iteratedDeriv i (fun t : ℝ => ((scsBumpLog 4 t : ℝ) : ℂ)) w‖ ≤ B_max := by
            rw [iteratedDeriv_ofReal_smooth i (scsBumpLog_contDiff 4) w, Complex.norm_real, Real.norm_eq_abs]
            have hm := hMb i 4 w
            have hs := Finset.single_le_sum (f := fun j => Mb j + 1) (fun j _ => by linarith [hMb_pos j])
              (Finset.mem_range.mpr (Nat.lt_succ_of_le hi_le))
            exact hm.trans (by linarith)
          have h2 := (hEr (r - i) (Nat.sub_le r i) α w hw).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1a (Nat.sub_le r i)) hEr_pos.le)
          exact mul_le_mul h1 h2 (norm_nonneg _) hBmax_pos.le
      _ = (∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ)) * (B_max * (Er * (1 + |α|) ^ r)) := by
          rw [← Finset.sum_mul]
      _ = ((2 : ℝ) ^ r * B_max * Er) * (1 + |α|) ^ r := by
          have hbin : (∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ)) = (2 : ℝ) ^ r := by
            exact_mod_cast Nat.sum_range_choose r
          rw [hbin]; ring
  · have hev : (fun t : ℝ => ((scsBumpLog 4 t : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((α * Real.exp t : ℝ) : ℂ))) =ᶠ[𝓝 w] fun _ => (0 : ℂ) := by
      have hhor : w < -5 ∨ 5 < w := by simp only [Set.mem_Icc, not_and_or, not_le] at hw; exact hw
      rcases hhor with hlo | hhi
      · filter_upwards [Iio_mem_nhds hlo] with t ht
        rw [scsBumpLog_eq_zero (Or.inl (by linarith [Set.mem_Iio.mp ht])), Complex.ofReal_zero, zero_mul]
      · filter_upwards [Ioi_mem_nhds hhi] with t ht
        rw [scsBumpLog_eq_zero (Or.inr (by linarith [Set.mem_Ioi.mp ht])), Complex.ofReal_zero, zero_mul]
    rw [hev.iteratedDeriv_eq r]
    have hz : ∀ (j : ℕ) (t : ℝ), iteratedDeriv j (fun _ : ℝ => (0 : ℂ)) t = 0 := fun j => by
      induction j with
      | zero => intro _; simp
      | succ j' ihj => intro t; rw [iteratedDeriv_succ, show iteratedDeriv j' (fun _ : ℝ => (0 : ℂ)) = fun _ => 0 from funext ihj, deriv_const]
    rw [hz r w, norm_zero]; positivity

/-- Fourier inversion, `L¹` norm, and tail decay for `w ↦ scsBumpLog 4 w * exp(I * α * exp w)`. -/
theorem scs_bumpLog4_osc_fourier_uniform (k : ℕ) (hk : 2 ≤ k) :
    ∃ C_k : ℝ, 0 < C_k ∧ ∀ α : ℝ,
      let f : ℝ → ℂ := fun w => ((scsBumpLog 4 w : ℝ) : ℂ) * Complex.exp (Complex.I * ((α * Real.exp w : ℝ) : ℂ))
      Integrable (𝓕 f) ∧
      (∀ w : ℝ, f w = ∫ ξ : ℝ, Complex.exp (2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (w : ℂ)) * 𝓕 f ξ) ∧
      (∫ ξ : ℝ, ‖𝓕 f ξ‖) ≤ C_k * (1 + |α|) ^ 2 ∧
      (∀ Ξ : ℝ, 1 ≤ Ξ →
        (∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f ξ‖) ≤ C_k * (1 + |α|) ^ k * Ξ ^ (1 - (k : ℝ))) := by
  obtain ⟨C₂, hC2_pos, hC2⟩ := scs_bumpLog4_osc_iteratedDeriv_bound 2
  obtain ⟨Ck, hCk_pos, hCk⟩ := scs_bumpLog4_osc_iteratedDeriv_bound k
  let D : ℝ := 20 * (1 + C₂ + Ck)
  refine ⟨D, by positivity, fun α => ?_⟩
  intro f
  have hf_sm : ContDiff ℝ k f := by
    have h1 : ContDiff ℝ ∞ f := (Complex.ofRealCLM.contDiff.comp (scsBumpLog_contDiff 4)).mul
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Real.contDiff_exp))).cexp)
    exact h1.of_le (WithTop.coe_le_coe.mpr le_top)
  have hf_supp : ∀ w ∉ Set.Icc (-5 : ℝ) 5, f w = 0 := fun w hw => by
    dsimp only [f]
    have hw' : w ∉ Set.Icc (-4 - 1 : ℝ) (4 + 1) := by
      simpa only [show (-4 - 1 : ℝ) = -5 by norm_num, show (4 + 1 : ℝ) = 5 by norm_num] using hw
    rw [scsBumpLog_eq_zero_of_not_mem hw', Complex.ofReal_zero, zero_mul]
  have hb0 : ∀ w : ℝ, ‖f w‖ ≤ 1 := fun w => by
    dsimp only [f]
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (scsBumpLog_nonneg _ _)]
    exact scsBumpLog_le_one _ _
  have hb2 : ∀ w : ℝ, ‖iteratedDeriv 2 f w‖ ≤ C₂ * (1 + |α|) ^ 2 := fun w => hC2 α w
  have hbk : ∀ w : ℝ, ‖iteratedDeriv k f w‖ ≤ Ck * (1 + |α|) ^ k := fun w => hCk α w
  obtain ⟨hint, hinv, hL1, htail⟩ := scs_fourier_L1_and_tail (a := -5) (b := 5) (by norm_num) hk
    zero_le_one (by positivity) (by positivity) hf_sm hf_supp hb0 hb2 hbk
  have h1a : (1 : ℝ) ≤ (1 + |α|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg α])
  have hL1' : (∫ ξ : ℝ, ‖𝓕 f ξ‖) ≤ D * (1 + |α|) ^ 2 := by
    refine hL1.trans ?_
    have hpi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := one_le_pow₀ (by linarith [Real.pi_gt_three])
    calc 2 * (5 - (-5 : ℝ)) * (1 + C₂ * (1 + |α|) ^ 2 / (2 * Real.pi) ^ 2)
        ≤ 20 * ((1 + |α|) ^ 2 + C₂ * (1 + |α|) ^ 2) := by
          have hdiv : C₂ * (1 + |α|) ^ 2 / (2 * Real.pi) ^ 2 ≤ C₂ * (1 + |α|) ^ 2 :=
            div_le_self (by positivity) hpi
          linarith [h1a, hdiv]
      _ = 20 * (1 + C₂) * (1 + |α|) ^ 2 := by ring
      _ ≤ D * (1 + |α|) ^ 2 := by
          dsimp only [D]
          exact mul_le_mul_of_nonneg_right (by linarith [hC2_pos, hCk_pos]) (by positivity)
  have htail' : ∀ Ξ : ℝ, 1 ≤ Ξ →
      (∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f ξ‖) ≤ D * (1 + |α|) ^ k * Ξ ^ (1 - (k : ℝ)) := fun Ξ hΞ => by
    refine (htail Ξ hΞ).trans ?_
    have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (1 : ℝ) ≤ (k : ℝ) - 1 := by linarith
    have hpi_k : (1 : ℝ) ≤ (2 * Real.pi) ^ k := one_le_pow₀ (by linarith [Real.pi_gt_three])
    have hΞ_pos : 0 < Ξ := by linarith
    have hrpow_inv : (Ξ ^ ((k : ℝ) - 1))⁻¹ = Ξ ^ (1 - (k : ℝ)) := by
      rw [← Real.rpow_neg hΞ_pos.le]; congr 1; ring
    have hden : 1 ≤ (2 * Real.pi) ^ k * ((k : ℝ) - 1) := by nlinarith
    have h1 : 2 * (5 - (-5 : ℝ)) * (Ck * (1 + |α|) ^ k) / ((2 * Real.pi) ^ k * ((k : ℝ) - 1) * Ξ ^ ((k : ℝ) - 1)) =
        (20 * Ck * (1 + |α|) ^ k / ((2 * Real.pi) ^ k * ((k : ℝ) - 1))) * Ξ ^ (1 - (k : ℝ)) := by
      rw [← hrpow_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]; ring
    rw [h1]
    have h2 : 20 * Ck * (1 + |α|) ^ k / ((2 * Real.pi) ^ k * ((k : ℝ) - 1)) ≤ D * (1 + |α|) ^ k := by
      calc 20 * Ck * (1 + |α|) ^ k / ((2 * Real.pi) ^ k * ((k : ℝ) - 1))
          ≤ 20 * Ck * (1 + |α|) ^ k := div_le_self (by positivity) hden
        _ ≤ D * (1 + |α|) ^ k := mul_le_mul_of_nonneg_right (by dsimp only [D]; linarith [hC2_pos, hCk_pos]) (by positivity)
    exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hΞ_pos.le _)
  exact ⟨hint, hinv, hL1', htail'⟩

/-- Smooth oscillatory dyadic sub-piece weight `(t / scale)^(-1/2 + I * θ) * scsSubW r (t / scale)`. -/
def scsSubOscW (r : Fin 3) (scale θ t : ℝ) : ℂ :=
  ((scsSubW r (t / scale) : ℝ) : ℂ) *
    Complex.exp ((-1 / 2 : ℂ) * (Real.log (t / scale) : ℂ) + Complex.I * ((θ * Real.log (t / scale) : ℝ) : ℂ))

theorem scsSubOscW_props :
    ∃ C_w : ℝ, 0 < C_w ∧ ∀ (r : Fin 3) {scale θ : ℝ}, (3 / 4 : ℝ) ≤ scale →
      let F' : ℝ := max 1 scale
      ContDiff ℝ 4 (scsSubOscW r scale θ) ∧
      (∀ t ∉ Set.Icc (F' / 2) (2 * F'), scsSubOscW r scale θ t = 0) ∧
      (∀ k ≤ 4, ∀ t : ℝ, ‖iteratedDeriv k (scsSubOscW r scale θ) t‖ ≤
        C_w * (1 + |θ|) ^ 4 * F' ^ (-(k : ℤ))) := by
  let baseFn : Fin 3 → ℝ → ℝ → ℂ := fun r θ s =>
    ((scsSubW r s : ℝ) : ℂ) *
      Complex.exp ((-1 / 2 : ℂ) * (Real.log s : ℂ) + Complex.I * ((θ * Real.log s : ℝ) : ℂ))
  have hinv_pow_deriv : ∀ (n m : ℕ) (s : ℝ), 0 < s → 1 ≤ m →
      iteratedDeriv n (fun u : ℝ => ((u : ℂ)⁻¹) ^ m) s =
        ((-1 : ℂ) ^ n * (∏ j ∈ Finset.range n, ((m + j : ℕ) : ℂ))) * ((s : ℂ)⁻¹) ^ (m + n) := by
    intro n
    induction n with
    | zero => intro m s _ _; simp
    | succ n' ihn =>
      intro m s hs hm
      have hev : (fun u : ℝ => ((u : ℂ)⁻¹) ^ m) =ᶠ[𝓝 s] fun u => ((u : ℂ)⁻¹) ^ m := Eventually.of_forall fun _ => rfl
      have hderiv : deriv (fun u : ℝ => ((u : ℂ)⁻¹) ^ m) =ᶠ[𝓝 s]
          fun u : ℝ => (-(m : ℂ)) * ((u : ℂ)⁻¹) ^ (m + 1) := by
        filter_upwards [Ioi_mem_nhds hs] with u hu
        have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp hu).ne'
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)⁻¹) (-((u : ℂ) ^ 2)⁻¹) u :=
          ((hasDerivAt_inv hu_ne).comp u Complex.ofRealCLM.hasDerivAt).congr_deriv (by simp)
        have h2 := h1.pow m
        have hval : (m : ℂ) * ((u : ℂ)⁻¹) ^ (m - 1) * (-((u : ℂ) ^ 2)⁻¹) = (-(m : ℂ)) * ((u : ℂ)⁻¹) ^ (m + 1) := by
          rcases m with _ | m'
          · omega
          · rw [Nat.add_sub_cancel]
            have hsq : -(((u : ℂ) ^ 2)⁻¹) = -(((u : ℂ)⁻¹) ^ 2) := by rw [inv_pow]
            rw [hsq]; ring_nf
        exact h2.deriv.trans hval
      rw [iteratedDeriv_succ', hderiv.iteratedDeriv_eq n']
      have hcd_pow : ContDiffAt ℝ ∞ (fun u : ℝ => ((u : ℂ)⁻¹) ^ (m + 1)) s :=
        (Complex.ofRealCLM.contDiff.contDiffAt.inv (Complex.ofReal_ne_zero.mpr hs.ne')).pow (m + 1)
      rw [iteratedDeriv_const_mul (c := -(m : ℂ)) (hcd_pow.of_le (WithTop.coe_le_coe.mpr (le_top : (n' : ℕ∞) ≤ ⊤))),
        ihn (m + 1) s hs (by omega)]
      rw [Finset.prod_range_succ']
      have h1 : m + 1 + n' = m + (n' + 1) := by omega
      rw [h1, pow_succ']
      have hprod : (∏ x ∈ Finset.range n', ((m + 1 + x : ℕ) : ℂ)) =
          ∏ x ∈ Finset.range n', ((m + (x + 1) : ℕ) : ℂ) :=
        Finset.prod_congr rfl fun x _ => by congr 1; omega
      rw [hprod]
      have hm0 : ((m + 0 : ℕ) : ℂ) = (m : ℂ) := by simp
      rw [← hm0]; ring
  have hinv_bd : ∀ (i : ℕ) (s : ℝ), s ∈ Set.Icc (1 / 2 : ℝ) 2 →
      ‖iteratedDeriv i (fun u : ℝ => (u : ℂ)⁻¹) s‖ ≤ (i.factorial : ℝ) * (2 : ℝ) ^ (i + 1) := fun i s hs => by
    have hs_pos : 0 < s := by linarith [hs.1]
    have h1 := hinv_pow_deriv i 1 s hs_pos le_rfl
    simp only [pow_one] at h1
    rw [h1, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
      norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
    have hprod_le : ‖∏ j ∈ Finset.range i, ((1 + j : ℕ) : ℂ)‖ ≤ (i.factorial : ℝ) := by
      clear h1 hs_pos hs
      rw [norm_prod]
      have hfac_eq : (∏ j ∈ Finset.range i, ‖((1 + j : ℕ) : ℂ)‖) = (i.factorial : ℝ) := by
        induction i with
        | zero => simp
        | succ i' ihi =>
          rw [Finset.prod_range_succ, ihi, Complex.norm_natCast, Nat.factorial_succ, Nat.cast_mul]
          push_cast; ring
      exact hfac_eq.le
    have hinv_le : (s⁻¹) ^ (i + 1) ≤ (2 : ℝ) ^ (i + 1) := by
      have hs2 : (2 : ℝ)⁻¹ ≤ s := by linarith [hs.1]
      exact pow_le_pow_left₀ (by positivity) ((inv_le_comm₀ hs_pos (by norm_num)).mpr hs2) _
    rw [show 1 + i = i + 1 by omega]
    exact mul_le_mul hprod_le hinv_le (by positivity) (by positivity)
  have hexp_log_bd : ∀ m ≤ 4, ∃ E_m : ℝ, 0 < E_m ∧ ∀ j ≤ m, ∀ θ : ℝ, ∀ s ∈ Set.Icc (1 / 2 : ℝ) 2,
      ‖iteratedDeriv j (fun u : ℝ => Complex.exp ((-1 / 2 : ℂ) * (Real.log u : ℂ) +
        Complex.I * ((θ * Real.log u : ℝ) : ℂ))) s‖ ≤ E_m * (1 + |θ|) ^ j := by
    intro m _hm
    induction m with
    | zero =>
      refine ⟨2, by norm_num, fun j hj θ s hs => ?_⟩
      have hj0 : j = 0 := by omega
      subst hj0
      simp only [iteratedDeriv_zero, pow_zero, mul_one]
      have hrew : (-1 / 2 : ℂ) * (Real.log s : ℂ) + Complex.I * ((θ * Real.log s : ℝ) : ℂ) =
          ((-1 / 2 * Real.log s : ℝ) : ℂ) + Complex.I * ((θ * Real.log s : ℝ) : ℂ) := by
        push_cast; ring
      rw [hrew, Complex.exp_add, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
        ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hlo : -Real.log 2 ≤ Real.log s := by
        have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hs.1
        rwa [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub] at h1
      have hexp : Real.exp (-1 / 2 * Real.log s) ≤ Real.exp (Real.log 2) := by
        apply Real.exp_le_exp.mpr
        nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      exact hexp.trans (by rw [Real.exp_log (by norm_num)])
    | succ m' ihm =>
      obtain ⟨Em, hEm_pos, hEm⟩ := ihm (Nat.le_of_succ_le _hm)
      let C_inv : ℝ := ((m' + 1).factorial : ℝ) * (2 : ℝ) ^ (m' + 2)
      let E_next : ℝ := max Em ((2 : ℝ) ^ m' * C_inv * Em)
      refine ⟨E_next, lt_of_lt_of_le hEm_pos (le_max_left _ _), fun j hj θ s hs => ?_⟩
      rcases lt_or_eq_of_le hj with hlt | rfl
      · exact (hEm j (Nat.lt_succ_iff.mp hlt) θ s hs).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      · have hs_pos : 0 < s := by linarith [hs.1]
        let c : ℂ := (-1 / 2 : ℂ) + Complex.I * (θ : ℂ)
        let f : ℝ → ℂ := fun u => Complex.exp ((-1 / 2 : ℂ) * (Real.log u : ℂ) +
          Complex.I * ((θ * Real.log u : ℝ) : ℂ))
        have hc_bd : ‖c‖ ≤ 1 + |θ| := by
          dsimp only [c]
          calc ‖(-1 / 2 : ℂ) + Complex.I * (θ : ℂ)‖ ≤ ‖(-1 / 2 : ℂ)‖ + ‖Complex.I * (θ : ℂ)‖ := norm_add_le _ _
            _ = 1 / 2 + |θ| := by
                rw [norm_div, norm_neg, norm_one, Complex.norm_ofNat, norm_mul, Complex.norm_I, one_mul,
                  Complex.norm_real, Real.norm_eq_abs]
            _ ≤ 1 + |θ| := by linarith
        have hderiv : deriv f =ᶠ[𝓝 s] fun u : ℝ => c * ((u : ℂ)⁻¹ * f u) := by
          filter_upwards [Ioi_mem_nhds hs_pos] with u hu
          have hu_pos : 0 < u := Set.mem_Ioi.mp hu
          have hlog : HasDerivAt (fun t : ℝ => (Real.log t : ℂ)) ((u : ℂ)⁻¹) u := by
            have := (Real.hasDerivAt_log hu_pos.ne').ofReal_comp
            simpa using this
          have hexp_d : HasDerivAt f (c * (u : ℂ)⁻¹ * f u) u := by
            have hlin : HasDerivAt (fun t : ℝ => c * (Real.log t : ℂ)) (c * (u : ℂ)⁻¹) u := hlog.const_mul c
            have hfn_eq : (fun t : ℝ => c * (Real.log t : ℂ)) =
                fun t : ℝ => (-1 / 2 : ℂ) * (Real.log t : ℂ) + Complex.I * ((θ * Real.log t : ℝ) : ℂ) := by
              funext t; dsimp only [c]; push_cast; ring
            rw [hfn_eq] at hlin
            exact hlin.cexp.congr_deriv (by ring)
          exact hexp_d.deriv.trans (by ring)
        change ‖iteratedDeriv (m' + 1) f s‖ ≤ _
        have hcd1 : ContDiffAt ℝ ∞ (fun u : ℝ => (u : ℂ)⁻¹) s :=
          Complex.ofRealCLM.contDiff.contDiffAt.inv (Complex.ofReal_ne_zero.mpr hs_pos.ne')
        have hcd2 : ContDiffAt ℝ ∞ f s := by
          have hlog_sm : ContDiffAt ℝ ∞ (fun u : ℝ => (Real.log u : ℂ)) s :=
            Complex.ofRealCLM.contDiff.contDiffAt.comp s (Real.contDiffAt_log.mpr hs_pos.ne')
          have hfn_eq : f = fun u : ℝ => Complex.exp (c * (Real.log u : ℂ)) := by
            funext u; dsimp only [f, c]; exact congrArg Complex.exp (by push_cast; ring)
          rw [hfn_eq]
          exact (contDiffAt_const.mul hlog_sm).cexp
        have hcd_mul : ContDiffAt ℝ ∞ (fun u : ℝ => (u : ℂ)⁻¹ * f u) s := hcd1.mul hcd2
        rw [iteratedDeriv_succ', hderiv.iteratedDeriv_eq m']
        rw [iteratedDeriv_const_mul (c := c) (hcd_mul.of_le (WithTop.coe_le_coe.mpr (le_top : (m' : ℕ∞) ≤ ⊤)))]
        rw [norm_mul, show iteratedDeriv m' (fun u : ℝ => (u : ℂ)⁻¹ * f u) s =
            iteratedDeriv m' ((fun u : ℝ => (u : ℂ)⁻¹) * f) s from rfl,
          iteratedDeriv_mul (hcd1.of_le (WithTop.coe_le_coe.mpr (le_top : (m' : ℕ∞) ≤ ⊤)))
            (hcd2.of_le (WithTop.coe_le_coe.mpr (le_top : (m' : ℕ∞) ≤ ⊤)))]
        have h1θ : (1 : ℝ) ≤ 1 + |θ| := by linarith [abs_nonneg θ]
        calc ‖c‖ * ‖∑ i ∈ Finset.range (m' + 1), (m'.choose i : ℂ) *
                iteratedDeriv i (fun u : ℝ => (u : ℂ)⁻¹) s * iteratedDeriv (m' - i) f s‖
            ≤ (1 + |θ|) * ∑ i ∈ Finset.range (m' + 1), (m'.choose i : ℝ) * (C_inv * (Em * (1 + |θ|) ^ m')) := by
              refine mul_le_mul hc_bd ((norm_sum_le _ _).trans ?_) (norm_nonneg _) (by positivity)
              refine Finset.sum_le_sum fun i hi => ?_
              have hi_le : i ≤ m' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              rw [norm_mul, norm_mul, Complex.norm_natCast, mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              have hfac : (i.factorial : ℝ) ≤ ((m' + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_le (by omega)
              have h2le : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ (m' + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
              have ha : ‖iteratedDeriv i (fun u : ℝ => (u : ℂ)⁻¹) s‖ ≤ C_inv := by
                refine (hinv_bd i s hs).trans ?_
                exact mul_le_mul hfac h2le (by positivity) (by positivity)
              have hb := (hEm (m' - i) (Nat.sub_le m' i) θ s hs).trans
                (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1θ (Nat.sub_le m' i)) hEm_pos.le)
              exact mul_le_mul ha hb (norm_nonneg _) (by dsimp only [C_inv]; positivity)
          _ = (1 + |θ|) * ((∑ i ∈ Finset.range (m' + 1), (m'.choose i : ℝ)) * (C_inv * (Em * (1 + |θ|) ^ m'))) := by
              rw [← Finset.sum_mul]
          _ = ((2 : ℝ) ^ m' * C_inv * Em) * (1 + |θ|) ^ (m' + 1) := by
              have hbin : (∑ i ∈ Finset.range (m' + 1), (m'.choose i : ℝ)) = (2 : ℝ) ^ m' := by
                exact_mod_cast Nat.sum_range_choose m'
              rw [hbin, pow_succ']; ring
          _ ≤ E_next * (1 + |θ|) ^ (m' + 1) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  obtain ⟨E4, hE4_pos, hE4⟩ := hexp_log_bd 4 le_rfl
  choose Ms hMs_pos hMs using scsSubW_iteratedDeriv_bound
  let M_sw : ℝ := ∑ j ∈ Finset.range 5, (Ms j + 1)
  have hMsw_pos : 0 < M_sw := Finset.sum_pos (fun j _ => by linarith [hMs_pos j]) ⟨0, Finset.mem_range.mpr (by omega)⟩
  let C_base : ℝ := (2 : ℝ) ^ 4 * M_sw * E4
  let C_w : ℝ := C_base * (4 / 3 : ℝ) ^ 4
  refine ⟨C_w, by positivity, fun r {scale θ} hsc => ?_⟩
  intro F'
  have hsc_pos : 0 < scale := by linarith
  have hF'_pos : 0 < F' := lt_of_lt_of_le zero_lt_one (le_max_left 1 scale)
  have hbase_sm : ContDiff ℝ ∞ (baseFn r θ) := by
    rw [contDiff_iff_contDiffAt]; intro s
    by_cases hs : (1 / 2 : ℝ) < s
    · have hlog_sm : ContDiffAt ℝ ∞ Real.log s := Real.contDiffAt_log.mpr (by linarith)
      have hexp_sm : ContDiffAt ℝ ∞ (fun u : ℝ => Complex.exp ((-1 / 2 : ℂ) * (Real.log u : ℂ) +
          Complex.I * ((θ * Real.log u : ℝ) : ℂ))) s :=
        ((contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp s hlog_sm)).add
          (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp s (contDiffAt_const.mul hlog_sm)))).cexp
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp s (scsSubW_contDiff r).contDiffAt).mul hexp_sm
    · have hev : baseFn r θ =ᶠ[𝓝 s] fun _ => (0 : ℂ) := by
        filter_upwards [Iio_mem_nhds (by linarith : s < 3 / 4)] with u hu
        dsimp only [baseFn]
        rw [scsSubW_zero_of_not_mem r (fun h => not_lt.mpr h.1 (Set.mem_Iio.mp hu)), Complex.ofReal_zero, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hbase_supp : ∀ t ∉ Set.Icc (3 / 4 : ℝ) (4 / 3), baseFn r θ t = 0 := fun t ht => by
    dsimp only [baseFn]; rw [scsSubW_zero_of_not_mem r ht, Complex.ofReal_zero, zero_mul]
  have hscale_rew : scsSubOscW r scale θ = fun t : ℝ => baseFn r θ (scale⁻¹ * t) := by
    funext t; unfold scsSubOscW; dsimp only [baseFn]; rw [div_eq_inv_mul, mul_comm scale⁻¹ t]
  have hsm4 : ContDiff ℝ 4 (scsSubOscW r scale θ) := by
    rw [hscale_rew]
    exact (hbase_sm.of_le (WithTop.coe_le_coe.mpr le_top)).comp (contDiff_const.mul contDiff_id)
  have hsupp' : ∀ t ∉ Set.Icc (F' / 2) (2 * F'), scsSubOscW r scale θ t = 0 := fun t ht => by
    by_cases ht_sc : t / scale ∈ Set.Icc (3 / 4 : ℝ) (4 / 3)
    · exfalso; apply ht
      have h1 : 3 / 4 * scale ≤ t := (le_div_iff₀ hsc_pos).mp ht_sc.1
      have h2 : t ≤ 4 / 3 * scale := (div_le_iff₀ hsc_pos).mp ht_sc.2
      rcases le_total scale 1 with hle | hge
      · have : F' = 1 := max_eq_left hle
        rw [this]; exact ⟨by nlinarith, by linarith⟩
      · have : F' = scale := max_eq_right hge
        rw [this]; exact ⟨by linarith, by linarith⟩
    · unfold scsSubOscW; rw [scsSubW_zero_of_not_mem r ht_sc, Complex.ofReal_zero, zero_mul]
  have hderiv_scale : ∀ (k : ℕ) (a : ℝ) {g : ℝ → ℂ}, ContDiff ℝ ∞ g → ∀ t : ℝ,
      iteratedDeriv k (fun u : ℝ => g (a * u)) t = (a : ℂ) ^ k * iteratedDeriv k g (a * t) := fun k a g hg => by
    induction k generalizing g with
    | zero => intro t; simp
    | succ k' ihk =>
      intro t
      have h1 : deriv (fun u : ℝ => g (a * u)) = fun u : ℝ => (a : ℂ) * deriv g (a * u) := by
        funext u
        have hda : HasDerivAt (fun w : ℝ => a * w) a u := by
          simpa using (hasDerivAt_id u).const_mul a
        have hdg : HasDerivAt g (deriv g (a * u)) (a * u) :=
          (hg.contDiffAt.differentiableAt (by simp)).hasDerivAt
        have hc := hdg.scomp u hda
        simpa [Function.comp_def, Complex.real_smul] using hc.deriv
      have hg_d : ContDiff ℝ ∞ (deriv g) := contDiffOn_univ.mp (hg.contDiffOn.deriv_of_isOpen isOpen_univ (m := ∞) (by simp))
      have hcd_comp : ContDiffAt ℝ ∞ (fun u : ℝ => deriv g (a * u)) t :=
        (hg_d.comp (contDiff_const.mul contDiff_id)).contDiffAt
      rw [iteratedDeriv_succ', h1,
        iteratedDeriv_const_mul (c := (a : ℂ)) (hcd_comp.of_le (WithTop.coe_le_coe.mpr (le_top : (k' : ℕ∞) ≤ ⊤))),
        ihk (g := deriv g) hg_d t, iteratedDeriv_succ', pow_succ]
      ring
  refine ⟨hsm4, hsupp', fun k hk t => ?_⟩
  rw [hscale_rew, hderiv_scale k scale⁻¹ hbase_sm t, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hsc_pos)]
  have hbase_k : ‖iteratedDeriv k (baseFn r θ) (scale⁻¹ * t)‖ ≤ C_base * (1 + |θ|) ^ 4 := by
    by_cases hs : scale⁻¹ * t ∈ Set.Icc (1 / 2 : ℝ) 2
    · have hs_pos : 0 < scale⁻¹ * t := by linarith [hs.1]
      have hsm_a : ContDiffAt ℝ ∞ (fun u : ℝ => ((scsSubW r u : ℝ) : ℂ)) (scale⁻¹ * t) :=
        (Complex.ofRealCLM.contDiff.comp (scsSubW_contDiff r)).contDiffAt
      have hlog_sm : ContDiffAt ℝ ∞ Real.log (scale⁻¹ * t) := Real.contDiffAt_log.mpr hs_pos.ne'
      have hsm_b : ContDiffAt ℝ ∞ (fun u : ℝ => Complex.exp ((-1 / 2 : ℂ) * (Real.log u : ℂ) +
          Complex.I * ((θ * Real.log u : ℝ) : ℂ))) (scale⁻¹ * t) :=
        ((contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _ hlog_sm)).add
          (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _
            (contDiffAt_const.mul hlog_sm)))).cexp
      change ‖iteratedDeriv k ((fun u : ℝ => ((scsSubW r u : ℝ) : ℂ)) *
        (fun u : ℝ => Complex.exp ((-1 / 2 : ℂ) * (Real.log u : ℂ) +
          Complex.I * ((θ * Real.log u : ℝ) : ℂ)))) (scale⁻¹ * t)‖ ≤ _
      rw [iteratedDeriv_mul (hsm_a.of_le (WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤)))
        (hsm_b.of_le (WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤)))]
      refine (norm_sum_le _ _).trans ?_
      have h1θ : (1 : ℝ) ≤ 1 + |θ| := by linarith [abs_nonneg θ]
      calc ∑ i ∈ Finset.range (k + 1),
              ‖(k.choose i : ℂ) *
                iteratedDeriv i (fun u : ℝ => ((scsSubW r u : ℝ) : ℂ)) (scale⁻¹ * t) *
                iteratedDeriv (k - i) (fun u : ℝ => Complex.exp ((-1 / 2 : ℂ) * (Real.log u : ℂ) +
                  Complex.I * ((θ * Real.log u : ℝ) : ℂ))) (scale⁻¹ * t)‖
          ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (M_sw * (E4 * (1 + |θ|) ^ 4)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [norm_mul, norm_mul, Complex.norm_natCast, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have h1 : ‖iteratedDeriv i (fun u : ℝ => ((scsSubW r u : ℝ) : ℂ)) (scale⁻¹ * t)‖ ≤ M_sw := by
              rw [iteratedDeriv_ofReal_smooth i (scsSubW_contDiff r) (scale⁻¹ * t), Complex.norm_real, Real.norm_eq_abs]
              have hm := hMs i r (scale⁻¹ * t)
              have hs_sum := Finset.single_le_sum (f := fun j => Ms j + 1) (fun j _ => by linarith [hMs_pos j])
                (Finset.mem_range.mpr (Nat.lt_succ_of_le (hi_le.trans hk)))
              exact hm.trans (by linarith)
            have h2 := (hE4 (k - i) ((Nat.sub_le k i).trans hk) θ (scale⁻¹ * t) hs).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1θ ((Nat.sub_le k i).trans hk)) hE4_pos.le)
            exact mul_le_mul h1 h2 (norm_nonneg _) hMsw_pos.le
        _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) * (M_sw * (E4 * (1 + |θ|) ^ 4)) := by
            rw [← Finset.sum_mul]
        _ = (2 : ℝ) ^ k * M_sw * E4 * (1 + |θ|) ^ 4 := by
            have hbin : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 : ℝ) ^ k := by
              exact_mod_cast Nat.sum_range_choose k
            rw [hbin]; ring
        _ ≤ C_base * (1 + |θ|) ^ 4 := by
            dsimp only [C_base]
            have h2k : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num) hk
            gcongr
    · have hev : baseFn r θ =ᶠ[𝓝 (scale⁻¹ * t)] fun _ => (0 : ℂ) := by
        have hhor : scale⁻¹ * t < 1 / 2 ∨ 2 < scale⁻¹ * t := by
          simp only [Set.mem_Icc, not_and_or, not_le] at hs; exact hs
        rcases hhor with hlo | hhi
        · filter_upwards [Iio_mem_nhds hlo] with u hu
          exact hbase_supp u (fun h => not_lt.mpr h.1 (by linarith [Set.mem_Iio.mp hu]))
        · filter_upwards [Ioi_mem_nhds hhi] with u hu
          exact hbase_supp u (fun h => not_lt.mpr h.2 (by linarith [Set.mem_Ioi.mp hu]))
      rw [hev.iteratedDeriv_eq k]
      have hz : ∀ (j : ℕ) (u : ℝ), iteratedDeriv j (fun _ : ℝ => (0 : ℂ)) u = 0 := fun j => by
        induction j with
        | zero => intro _; simp
        | succ j' ihj => intro u; rw [iteratedDeriv_succ, show iteratedDeriv j' (fun _ : ℝ => (0 : ℂ)) = fun _ => 0 from funext ihj, deriv_const]
      rw [hz k (scale⁻¹ * t), norm_zero]; positivity
  have hsc_F' : F' ≤ (4 / 3 : ℝ) * scale := by
    dsimp only [F']
    rcases le_total scale 1 with hle | hge
    · rw [max_eq_left hle]; linarith
    · rw [max_eq_right hge]; linarith
  have hinv_F' : (scale⁻¹) ^ k ≤ (4 / 3 : ℝ) ^ 4 * F' ^ (-(k : ℤ)) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    have h1 : scale⁻¹ ≤ (4 / 3 : ℝ) * F'⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hsc_pos hF'_pos]
      linarith
    have h2 : (scale⁻¹) ^ k ≤ ((4 / 3 : ℝ) * F'⁻¹) ^ k := pow_le_pow_left₀ (by positivity) h1 k
    rw [mul_pow] at h2
    refine h2.trans ?_
    have h43 : (4 / 3 : ℝ) ^ k ≤ (4 / 3 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num) hk
    exact mul_le_mul_of_nonneg_right h43 (by positivity)
  calc (scale⁻¹) ^ k * ‖iteratedDeriv k (baseFn r θ) (scale⁻¹ * t)‖
      ≤ ((4 / 3 : ℝ) ^ 4 * F' ^ (-(k : ℤ))) * (C_base * (1 + |θ|) ^ 4) :=
        mul_le_mul hinv_F' hbase_k (norm_nonneg _) (by positivity)
    _ = C_w * (1 + |θ|) ^ 4 * F' ^ (-(k : ℤ)) := by dsimp only [C_w]; ring

/-! ### 2. `A`-Dyadic Partition, `prodCoeff` Sum Identity, & Unified Selberg Step -/

/-- Disjoint 3-piece dyadic partition of `A`-indices in `[A/2, 2A]` covering `scsDyadW0 (a / A) ≠ 0`. -/
def scsADyadSlice (A : ℝ) (j_a : ℕ) : Finset ℕ :=
  let A₀ := max 1 ⌊A / 2⌋₊
  let A_lo := 2 ^ j_a * A₀
  if j_a = 0 then (Finset.Icc A₀ (2 * A₀)).filter (fun a => a ≤ ⌊2 * A⌋₊ ∧ A / 2 ≤ (a : ℝ))
  else (Finset.Icc (A_lo + 1) (2 * A_lo)).filter (fun a => a ≤ ⌊2 * A⌋₊ ∧ A / 2 ≤ (a : ℝ))

theorem scsADyadSlice_props {A : ℝ} (hA : 1 ≤ A) :
    let A₀ := max 1 ⌊A / 2⌋₊
    (∀ j_a ∈ Finset.range 3,
      let A_lo := 2 ^ j_a * A₀
      1 ≤ A_lo ∧ A / 4 ≤ (A_lo : ℝ) ∧ (A_lo : ℝ) ≤ 4 * A ∧
      (∀ a ∈ scsADyadSlice A j_a, A_lo ≤ a ∧ a ≤ 2 * A_lo ∧ 1 ≤ a ∧ a ≤ ⌊2 * A⌋₊ ∧ A / 2 ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2 * A)) ∧
    (∀ f : ℕ → ℂ,
      (∑ a ∈ (Finset.Icc (1 : ℕ) ⌊2 * A⌋₊).filter (fun a : ℕ => scsDyadW0 ((a : ℝ) / A) ≠ 0), f a) =
        ∑ j_a ∈ Finset.range 3, ∑ a ∈ (scsADyadSlice A j_a).filter (fun a : ℕ => scsDyadW0 ((a : ℝ) / A) ≠ 0), f a) := by
  intro A₀
  have hA₀_pos : 1 ≤ A₀ := le_max_left 1 _
  have hA₀_lo : A / 4 ≤ (A₀ : ℝ) := by
    dsimp only [A₀]
    rcases lt_or_ge A 4 with hlt | hge
    · exact (by linarith : A / 4 ≤ 1).trans (by exact_mod_cast le_max_left 1 ⌊A / 2⌋₊)
    · have hfl : A / 4 ≤ (⌊A / 2⌋₊ : ℝ) := by
        have h1 := Nat.lt_floor_add_one (A / 2)
        linarith
      exact hfl.trans (by exact_mod_cast le_max_right 1 ⌊A / 2⌋₊)
  have hA₀_le : (A₀ : ℝ) ≤ A := by
    dsimp only [A₀]
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le hA ((Nat.floor_le (by linarith)).trans (by linarith))
  refine ⟨fun j_a hj_a => ?_, fun f => ?_⟩
  · have hj_lt : j_a < 3 := Finset.mem_range.mp hj_a
    intro A_lo
    have hpow_ge : 1 ≤ 2 ^ j_a := Nat.one_le_pow _ _ (by norm_num)
    have hpow_le : (2 ^ j_a : ℝ) ≤ 4 := by
      have : j_a ≤ 2 := by omega
      exact_mod_cast (Nat.pow_le_pow_right (by norm_num) this : 2 ^ j_a ≤ 2 ^ 2)
    refine ⟨Nat.mul_pos hpow_ge hA₀_pos, ?_, ?_, fun a ha => ?_⟩
    · calc A / 4 ≤ (A₀ : ℝ) := hA₀_lo
        _ ≤ (2 ^ j_a : ℝ) * (A₀ : ℝ) := le_mul_of_one_le_left (by positivity) (by exact_mod_cast hpow_ge)
        _ = (A_lo : ℝ) := by dsimp only [A_lo]; push_cast; rfl
    · calc (A_lo : ℝ) = (2 ^ j_a : ℝ) * (A₀ : ℝ) := by dsimp only [A_lo]; push_cast; rfl
        _ ≤ 4 * A := mul_le_mul hpow_le hA₀_le (by positivity) (by norm_num)
    · unfold scsADyadSlice at ha
      dsimp only at ha
      dsimp only [A_lo]
      split_ifs at ha with h0
      · obtain ⟨hI, ha_fl, ha_half⟩ := Finset.mem_filter.mp ha
        obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hI
        rw [h0, pow_zero, one_mul]
        exact ⟨hlo, hhi, hA₀_pos.trans hlo, ha_fl, ha_half,
          (Nat.cast_le (α := ℝ).mpr ha_fl).trans (Nat.floor_le (by positivity))⟩
      · obtain ⟨hI, ha_fl, ha_half⟩ := Finset.mem_filter.mp ha
        obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hI
        have hpow1 : 1 ≤ 2 ^ j_a := Nat.one_le_pow _ _ (by norm_num)
        have hA0_le : A₀ ≤ 2 ^ j_a * A₀ := Nat.le_mul_of_pos_left A₀ hpow1
        dsimp only [A₀] at hlo ⊢
        exact ⟨by omega, hhi, by omega, ha_fl, ha_half,
          (Nat.cast_le (α := ℝ).mpr ha_fl).trans (Nat.floor_le (by positivity))⟩
  · have hcov : (Finset.Icc (1 : ℕ) ⌊2 * A⌋₊).filter (fun a : ℕ => scsDyadW0 ((a : ℝ) / A) ≠ 0) =
        Finset.biUnion (Finset.range 3) (fun j_a => (scsADyadSlice A j_a).filter (fun a : ℕ => scsDyadW0 ((a : ℝ) / A) ≠ 0)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨⟨ha1, ha_fl⟩, hne⟩
        have ha_half : A / 2 ≤ (a : ℝ) := by
          by_contra hlt; push Not at hlt
          exact hne (scsDyadW0_zero_of_le_half ((div_le_iff₀ (by linarith)).mpr (by linarith)))
        have ha_ge_A₀ : A₀ ≤ a := by
          dsimp only [A₀]; rcases max_choice 1 ⌊A / 2⌋₊ with h | h <;> rw [h]
          · exact ha1
          · exact Nat.floor_le_of_le ha_half |>.trans le_rfl |> fun _ => Nat.le_of_lt_succ (by
              have : (⌊A / 2⌋₊ : ℝ) ≤ (a : ℝ) := (Nat.floor_le (by linarith)).trans ha_half
              exact_mod_cast lt_of_le_of_lt this (lt_add_one (a : ℝ)))
        have ha_le_8A₀ : a ≤ 8 * A₀ := by
          have hfl_a : (a : ℝ) ≤ 2 * A := (Nat.cast_le (α := ℝ).mpr ha_fl).trans (Nat.floor_le (by positivity))
          have h8 : (a : ℝ) ≤ ((8 * A₀ : ℕ) : ℝ) := by push_cast; linarith
          exact_mod_cast h8
        by_cases h0 : a ≤ 2 * A₀
        · refine ⟨0, by omega, ?_, hne⟩
          unfold scsADyadSlice; simp only [↓reduceIte, pow_zero, one_mul, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨ha_ge_A₀, h0⟩, ha_fl, ha_half⟩
        · by_cases h1 : a ≤ 4 * A₀
          · refine ⟨1, by omega, ?_, hne⟩
            unfold scsADyadSlice; simp only [one_ne_zero, ↓reduceIte, pow_one, Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨by omega, by omega⟩, ha_fl, ha_half⟩
          · refine ⟨2, by omega, ?_, hne⟩
            unfold scsADyadSlice; simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨by omega, by omega⟩, ha_fl, ha_half⟩
      · rintro ⟨j_a, hj_a, ha, hne⟩
        unfold scsADyadSlice at ha
        dsimp only at ha
        split_ifs at ha with h0
        · obtain ⟨hI, ha_fl, _⟩ := Finset.mem_filter.mp ha
          exact ⟨⟨hA₀_pos.trans (Finset.mem_Icc.mp hI).1, ha_fl⟩, hne⟩
        · obtain ⟨hI, ha_fl, _⟩ := Finset.mem_filter.mp ha
          have hlo := (Finset.mem_Icc.mp hI).1
          exact ⟨⟨by omega, ha_fl⟩, hne⟩
    rw [hcov, Finset.sum_biUnion]
    intro i hi j hj hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro a hai haj
    simp only [Finset.mem_filter] at hai haj
    have hpair : ∀ i j : ℕ, i < j → a ∈ (scsADyadSlice A i).filter (fun a : ℕ => scsDyadW0 ((a : ℝ) / A) ≠ 0) →
        a ∉ (scsADyadSlice A j).filter (fun a : ℕ => scsDyadW0 ((a : ℝ) / A) ≠ 0) := fun i j hlt hai haj => by
      simp only [Finset.mem_filter] at hai haj
      unfold scsADyadSlice at hai haj
      dsimp only at hai haj
      have hi_hi : a ≤ 2 * (2 ^ i * A₀) := by
        split_ifs at hai with h0
        · rw [h0, pow_zero, one_mul]; exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hai.1).1).2
        · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hai.1).1).2
      have hj_lo : 2 ^ j * A₀ + 1 ≤ a := by
        split_ifs at haj with h0
        · omega
        · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp haj.1).1).1
      have hpow : 2 * (2 ^ i * A₀) ≤ 2 ^ j * A₀ := by
        have h1 : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hlt
        calc 2 * (2 ^ i * A₀) = 2 ^ (i + 1) * A₀ := by rw [pow_succ']; ring
          _ ≤ 2 ^ j * A₀ := Nat.mul_le_mul_right A₀ h1
      omega
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact hpair i j hlt (Finset.mem_filter.mpr hai) (Finset.mem_filter.mpr haj)
    · exact hpair j i hlt (Finset.mem_filter.mpr haj) (Finset.mem_filter.mpr hai)

/-- Exact identity connecting `∑ k, ∑ l, Φ k * W l * G (k * l)` with `prodCoeff 1 Φ W F' M'`. -/
theorem scs_prodCoeff_sum_eq {F' M' : ℝ} (hF' : 1 ≤ F') (hM' : 1 ≤ M')
    {Φ W : ℝ → ℂ} (hΦ_supp : ∀ x ∉ Set.Icc (F' / 2) (2 * F'), Φ x = 0)
    (hW_supp : ∀ x ∉ Set.Icc (M' / 2) (2 * M'), W x = 0) (G : ℕ → ℂ) :
    (∑ k ∈ Finset.Icc 1 ⌊2 * F'⌋₊, ∑ l ∈ Finset.Icc 1 ⌊2 * M'⌋₊, Φ (k : ℝ) * W (l : ℝ) * G (k * l)) =
      ∑ n ∈ Finset.Icc 1 ⌊4 * F' * M'⌋₊, Bfi47Spec.Watt.prodCoeff 1 Φ W F' M' n * G n := by
  unfold Bfi47Spec.Watt.prodCoeff
  simp_rw [Finset.sum_mul, one_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk_le : (k : ℝ) ≤ 2 * F' :=
    (Nat.cast_le (α := ℝ).mpr (Finset.mem_Icc.mp hk).2).trans (Nat.floor_le (by positivity))
  have hfilt : (∑ n ∈ Finset.Icc 1 ⌊4 * F' * M'⌋₊,
      (if k ∣ n then Φ (k : ℝ) * W (((n / k : ℕ) : ℝ)) else 0) * G n) =
      ∑ n ∈ (Finset.Icc 1 ⌊4 * F' * M'⌋₊).filter (fun n => k ∣ n ∧ W (((n / k : ℕ) : ℝ)) ≠ 0),
        Φ (k : ℝ) * W (((n / k : ℕ) : ℝ)) * G n := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hk_dvd : k ∣ n
    · by_cases hW0 : W (((n / k : ℕ) : ℝ)) = 0
      · simp only [hk_dvd, hW0, ne_eq, not_true_eq_false, and_false, ↓reduceIte, mul_zero, zero_mul]
      · simp only [hk_dvd, hW0, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    · simp only [hk_dvd, false_and, ↓reduceIte, zero_mul]
  rw [hfilt]
  by_cases hΦ0 : Φ (k : ℝ) = 0
  · have hsum_l : (∑ l ∈ Finset.Icc (1 : ℕ) ⌊2 * M'⌋₊, Φ (k : ℝ) * W (l : ℝ) * G (k * l)) = 0 := by
      simp [hΦ0]
    have hsum_n : (∑ n ∈ (Finset.Icc 1 ⌊4 * F' * M'⌋₊).filter (fun n => k ∣ n ∧ W (((n / k : ℕ) : ℝ)) ≠ 0),
        Φ (k : ℝ) * W (((n / k : ℕ) : ℝ)) * G n) = 0 := by
      simp [hΦ0]
    rw [hsum_l, hsum_n]
  · have hΦk_mem : (k : ℝ) ∈ Set.Icc (F' / 2) (2 * F') := by
      by_contra hnot; exact hΦ0 (hΦ_supp (k : ℝ) hnot)
    have hfilt_l : (∑ l ∈ Finset.Icc (1 : ℕ) ⌊2 * M'⌋₊, Φ (k : ℝ) * W (l : ℝ) * G (k * l)) =
        ∑ l ∈ (Finset.Icc (1 : ℕ) ⌊2 * M'⌋₊).filter (fun l : ℕ => W (l : ℝ) ≠ 0), Φ (k : ℝ) * W (l : ℝ) * G (k * l) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hW0 : W (l : ℝ) = 0 <;> simp [hW0]
    rw [hfilt_l]
    refine Finset.sum_bij (fun l _ => k * l) (fun l hl => ?_) (fun a _ b _ h => ?_) (fun n hn => ?_) (fun l _ => ?_)
    · obtain ⟨hlI, hWl⟩ := Finset.mem_filter.mp hl
      have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hlI).1
      have hl_le : (l : ℝ) ≤ 2 * M' :=
        (Nat.cast_le (α := ℝ).mpr (Finset.mem_Icc.mp hlI).2).trans (Nat.floor_le (by positivity))
      have hkl_le : ((k * l : ℕ) : ℝ) ≤ 4 * F' * M' := by
        push_cast; nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity, show (0 : ℝ) ≤ (l : ℝ) by positivity]
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hk1 hl1, Nat.le_floor hkl_le⟩,
        dvd_mul_right k l, by simpa [Nat.mul_div_cancel_left l hk1] using hWl⟩
    · exact Nat.eq_of_mul_eq_mul_left hk1 h
    · obtain ⟨hnI, hkn, hWn⟩ := Finset.mem_filter.mp hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
      have hnk_pos : 1 ≤ n / k := Nat.div_pos (Nat.le_of_dvd hn1 hkn) hk1
      have hWm_mem : ((n / k : ℕ) : ℝ) ∈ Set.Icc (M' / 2) (2 * M') := by
        by_contra hnot; exact hWn (hW_supp _ hnot)
      have hnk_le : n / k ≤ ⌊2 * M'⌋₊ := Nat.le_floor hWm_mem.2
      exact ⟨n / k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hnk_pos, hnk_le⟩, hWn⟩,
        Nat.mul_div_cancel' hkn⟩
    · simp only [Nat.mul_div_cancel_left _ hk1]

set_option maxHeartbeats 1200000 in
/-- Unified Selberg + `h₁`-coprimality + `A`-dyadic separation of `scsShellSum`. -/
theorem scsShellSum_selberg_eq {x : ℝ} {h : ℕ} (p : ScsSmoothBoxParams x h)
    {K L : ℝ} {sk sl : ℤ} (ry rz rk rl : Fin 3)
    (hh : 1 ≤ h) (hK : 1 ≤ K) (hL : 1 ≤ L) (hsk : |sk| = 1) (hsl : |sl| = 1) :
    let h₁ := p.h₁
    let R := ∏ pr ∈ h₁.primeFactors, pr
    let K_r := scsSubCenter rk * K
    let L_r := scsSubCenter rl * L
    let ε : ℤ := -(sk * sl)
    scsShellSum x p K L sk sl ry rz rk rl =
      ∑ j_a ∈ Finset.range 3,
        ∑ r₃ ∈ R.divisors.filter (fun r₃ => r₃.Coprime p.j),
          ∑ r_k ∈ (R / r₃).divisors.filter (fun r_k => r_k.Coprime p.j),
            ∑ r_l ∈ (R / r₃).divisors.filter (fun r_l => r_l.Coprime p.j ∧ r_k * r_l ∣ h₁ / r₃),
              ((ArithmeticFunction.moebius r_k * ArithmeticFunction.moebius r_l : ℤ) : ℂ) * ((r_k * r_l : ℕ) : ℂ) *
              ∑ d ∈ (Finset.Icc 1 ⌊2 * K⌋₊).filter (fun d =>
                  d.Coprime (p.j * r₃) ∧
                  ((d * r_k : ℕ) : ℝ) ≤ 4 / 3 * K_r ∧
                  ((d * r_l : ℕ) : ℝ) ≤ 4 / 3 * L_r),
                (d : ℂ) *
                let F' : ℝ := max 1 (K_r / ((d * r_k : ℕ) : ℝ))
                let M' : ℝ := max 1 (L_r / ((d * r_l : ℕ) : ℝ))
                ∑ a ∈ (scsADyadSlice p.A j_a).filter (fun a : ℕ =>
                    scsDyadW0 ((a : ℝ) / p.A) ≠ 0 ∧ a.Coprime (r₃ * r_k * r_l * d)),
                  ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
                  ∑ k' ∈ Finset.Icc 1 ⌊2 * F'⌋₊, ∑ l' ∈ Finset.Icc 1 ⌊2 * M'⌋₊,
                    ((scsSubW rk (((d * r_k * k' : ℕ) : ℝ) / K_r) *
                      scsSubW rl (((d * r_l * l' : ℕ) : ℝ) / L_r) : ℝ) : ℂ) *
                    scsKlUnitSum (⌊2 * p.Q₀⌋₊ / (d * r_k * r_l * r₃)) (a * p.j * r₃) (h₁ / (r_k * r_l * r₃))
                      ε k' l' (fun c =>
                        let q' := d * r_k * r_l * r₃ * c
                        ((p.Wq ((q' : ℝ) / p.Q₀) : ℝ) : ℂ) * ((q' : ℂ) ^ 2)⁻¹ *
                        scsFhat2D (scsBoxSubF x p ry rz a q')
                          (((sk * ((d * r_k * k' : ℕ) : ℤ) : ℤ) : ℝ) / (q' : ℝ))
                          (((sl * ((d * r_l * l' : ℕ) : ℤ) : ℤ) : ℝ) / (q' : ℝ))) := by
  intro h₁ R K_r L_r ε
  have hh₁_pos : 1 ≤ h₁ := Nat.div_pos (Nat.le_of_dvd hh p.hg_dvd) p.hg_pos
  have hKr_pos : 0 < K_r := mul_pos (scsSubCenter_pos rk) (by linarith)
  have hLr_pos : 0 < L_r := mul_pos (scsSubCenter_pos rl) (by linarith)
  unfold scsShellSum
  -- Step 1: Swap `∑ q'` and `∑ a`, filter `scsDyadW0 (a / p.A) ≠ 0`, and apply `scsADyadSlice_props`!
  let Qset := (Finset.Icc (1 : ℕ) ⌊2 * p.Q₀⌋₊).filter (fun q' => q'.Coprime h₁ ∧ q'.Coprime p.j)
  let Aall := (Finset.Icc (1 : ℕ) ⌊2 * p.A⌋₊).filter (fun a : ℕ => scsDyadW0 ((a : ℝ) / p.A) ≠ 0)
  let termAQKL : ℕ → ℕ → ℕ → ℕ → ℂ := fun a q' k l =>
    ((scsSubW rk ((k : ℝ) / K_r) * scsSubW rl ((l : ℝ) / L_r) : ℝ) : ℂ) *
    ((p.Wq ((q' : ℝ) / p.Q₀) : ℝ) : ℂ) * ((q' : ℂ) ^ 2)⁻¹ *
    scsFhat2D (scsBoxSubF x p ry rz a q')
      (((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) *
    if hq' : 0 < q' then
      have : NeZero q' := ⟨hq'.ne'⟩
      kloostermanSum q' ((sk * (k : ℤ) : ℤ) : ZMod q')
        (-(((sl * (l : ℤ) : ℤ) : ZMod q') * (h₁ : ZMod q') * (((p.j * a : ℕ) : ZMod q')⁻¹)))
    else 0
  have hstep1 : (∑ q' ∈ Qset, ((p.Wq ((q' : ℝ) / p.Q₀) : ℝ) : ℂ) * ((q' : ℂ) ^ 2)⁻¹ *
      ∑ a ∈ (Finset.Icc 1 ⌊2 * p.A⌋₊).filter (fun a => a.Coprime q'),
        ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
        ∑ k ∈ Finset.Icc 1 ⌊2 * K⌋₊, ∑ l ∈ Finset.Icc 1 ⌊2 * L⌋₊,
          ((scsSubW rk ((k : ℝ) / K_r) * scsSubW rl ((l : ℝ) / L_r) : ℝ) : ℂ) *
          scsFhat2D (scsBoxSubF x p ry rz a q')
            (((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) *
          if hq' : 0 < q' then
            have : NeZero q' := ⟨hq'.ne'⟩
            kloostermanSum q' ((sk * (k : ℤ) : ℤ) : ZMod q')
              (-(((sl * (l : ℤ) : ℤ) : ZMod q') * (h₁ : ZMod q') * (((p.j * a : ℕ) : ZMod q')⁻¹)))
          else 0) =
      ∑ a ∈ Aall, ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
        ∑ k ∈ Finset.Icc 1 ⌊2 * K⌋₊, ∑ l ∈ Finset.Icc 1 ⌊2 * L⌋₊,
          ∑ q' ∈ (Finset.Icc 1 ⌊2 * p.Q₀⌋₊).filter (fun q' => q'.Coprime h₁ ∧ q'.Coprime (a * p.j)),
            termAQKL a q' k l := by
    have hLHS_sig : (∑ q' ∈ Qset, ((p.Wq ((q' : ℝ) / p.Q₀) : ℝ) : ℂ) * ((q' : ℂ) ^ 2)⁻¹ *
        ∑ a ∈ (Finset.Icc 1 ⌊2 * p.A⌋₊).filter (fun a => a.Coprime q'),
          ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
          ∑ k ∈ Finset.Icc 1 ⌊2 * K⌋₊, ∑ l ∈ Finset.Icc 1 ⌊2 * L⌋₊,
            ((scsSubW rk ((k : ℝ) / K_r) * scsSubW rl ((l : ℝ) / L_r) : ℝ) : ℂ) *
            scsFhat2D (scsBoxSubF x p ry rz a q')
              (((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) *
            if hq' : 0 < q' then
              have : NeZero q' := ⟨hq'.ne'⟩
              kloostermanSum q' ((sk * (k : ℤ) : ℤ) : ZMod q')
                (-(((sl * (l : ℤ) : ℤ) : ZMod q') * (h₁ : ZMod q') * (((p.j * a : ℕ) : ZMod q')⁻¹)))
            else 0) =
        ∑ p' ∈ Qset.sigma (fun q' => Aall.filter (fun a => a.Coprime q')),
          ((scsDyadW0 ((p'.2 : ℝ) / p.A) : ℝ) : ℂ) *
            ∑ k ∈ Finset.Icc 1 ⌊2 * K⌋₊, ∑ l ∈ Finset.Icc 1 ⌊2 * L⌋₊, termAQKL p'.2 p'.1 k l := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun q' _ => ?_
      have hfilt_a : (Finset.Icc (1 : ℕ) ⌊2 * p.A⌋₊).filter (fun a : ℕ => a.Coprime q') =
          Aall.filter (fun a : ℕ => a.Coprime q') ∪
          ((Finset.Icc (1 : ℕ) ⌊2 * p.A⌋₊).filter (fun a : ℕ => scsDyadW0 ((a : ℝ) / p.A) = 0 ∧ a.Coprime q')) := by
        ext a; simp only [Finset.mem_union, Finset.mem_filter, Aall]; tauto
      have hdisj_a : Disjoint (Aall.filter (fun a : ℕ => a.Coprime q'))
          ((Finset.Icc (1 : ℕ) ⌊2 * p.A⌋₊).filter (fun a : ℕ => scsDyadW0 ((a : ℝ) / p.A) = 0 ∧ a.Coprime q')) := by
        rw [Finset.disjoint_left]; intro a ha1 ha2
        simp only [Finset.mem_filter, Aall] at ha1 ha2; exact ha1.1.2 ha2.2.1
      rw [hfilt_a, Finset.sum_union hdisj_a]
      have hzero_a : (∑ a ∈ (Finset.Icc (1 : ℕ) ⌊2 * p.A⌋₊).filter (fun a : ℕ => scsDyadW0 ((a : ℝ) / p.A) = 0 ∧ a.Coprime q'),
          ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
          ∑ k ∈ Finset.Icc (1 : ℕ) ⌊2 * K⌋₊, ∑ l ∈ Finset.Icc (1 : ℕ) ⌊2 * L⌋₊,
            ((scsSubW rk ((k : ℝ) / K_r) * scsSubW rl ((l : ℝ) / L_r) : ℝ) : ℂ) *
            scsFhat2D (scsBoxSubF x p ry rz a q')
              (((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) *
            if hq' : 0 < q' then
              have : NeZero q' := ⟨hq'.ne'⟩
              kloostermanSum q' ((sk * (k : ℤ) : ℤ) : ZMod q')
                (-(((sl * (l : ℤ) : ℤ) : ZMod q') * (h₁ : ZMod q') * (((p.j * a : ℕ) : ZMod q')⁻¹)))
            else 0) = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        rw [(Finset.mem_filter.mp ha).2.1, Complex.ofReal_zero, zero_mul]
      rw [hzero_a, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      dsimp only [termAQKL]; ring
    rw [hLHS_sig]
    have hRHS_sig : (∑ a ∈ Aall, ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
        ∑ k ∈ Finset.Icc (1 : ℕ) ⌊2 * K⌋₊, ∑ l ∈ Finset.Icc (1 : ℕ) ⌊2 * L⌋₊,
          ∑ q' ∈ (Finset.Icc (1 : ℕ) ⌊2 * p.Q₀⌋₊).filter (fun q' => q'.Coprime h₁ ∧ q'.Coprime (a * p.j)),
            termAQKL a q' k l) =
        ∑ p' ∈ Aall.sigma (fun a => (Finset.Icc (1 : ℕ) ⌊2 * p.Q₀⌋₊).filter (fun q' => q'.Coprime h₁ ∧ q'.Coprime (a * p.j))),
          ((scsDyadW0 ((p'.1 : ℝ) / p.A) : ℝ) : ℂ) *
            ∑ k ∈ Finset.Icc (1 : ℕ) ⌊2 * K⌋₊, ∑ l ∈ Finset.Icc (1 : ℕ) ⌊2 * L⌋₊, termAQKL p'.1 p'.2 k l := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hpull : (∑ q' ∈ (Finset.Icc (1 : ℕ) ⌊2 * p.Q₀⌋₊).filter (fun q' => q'.Coprime h₁ ∧ q'.Coprime (a * p.j)),
          ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
            ∑ k ∈ Finset.Icc (1 : ℕ) ⌊2 * K⌋₊, ∑ l ∈ Finset.Icc (1 : ℕ) ⌊2 * L⌋₊, termAQKL a q' k l) =
          ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
            ∑ q' ∈ (Finset.Icc (1 : ℕ) ⌊2 * p.Q₀⌋₊).filter (fun q' => q'.Coprime h₁ ∧ q'.Coprime (a * p.j)),
              ∑ k ∈ Finset.Icc (1 : ℕ) ⌊2 * K⌋₊, ∑ l ∈ Finset.Icc (1 : ℕ) ⌊2 * L⌋₊, termAQKL a q' k l :=
        (Finset.mul_sum _ _ _).symm
      rw [hpull]
      refine congrArg (((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) * ·) ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact Finset.sum_comm.symm
    rw [hRHS_sig]
    refine Finset.sum_bij (fun p' _ => ⟨p'.2, p'.1⟩) (fun p' hp' => ?_) (fun a _ b _ h => ?_) (fun p' hp' => ?_) (fun _ _ => rfl)
    · obtain ⟨hq', ha⟩ := Finset.mem_sigma.mp hp'
      obtain ⟨hqI, hqh, hqj⟩ := Finset.mem_filter.mp hq'
      obtain ⟨haA, haq⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_sigma.mpr ⟨haA, Finset.mem_filter.mpr ⟨hqI, hqh, Nat.Coprime.mul_right haq.symm hqj⟩⟩
    · have h1 : a.1 = b.1 := congrArg Sigma.snd h
      have h2 : a.2 = b.2 := congrArg Sigma.fst h
      rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; dsimp only at h1 h2; rw [h1, h2]
    · obtain ⟨haA, hq'⟩ := Finset.mem_sigma.mp hp'
      obtain ⟨hqI, hqh, hqaj⟩ := Finset.mem_filter.mp hq'
      have hqa : p'.2.Coprime p'.1 := hqaj.coprime_dvd_right (dvd_mul_right _ _)
      have hqj : p'.2.Coprime p.j := hqaj.coprime_dvd_right (dvd_mul_left _ _)
      exact ⟨⟨p'.2, p'.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hqI, hqh, hqj⟩,
        Finset.mem_filter.mpr ⟨haA, hqa.symm⟩⟩, rfl⟩
  rw [hstep1]
  -- Step 2: Apply `scs_selberg_coprime_global` at each `(a, k, l)`!
  have hstep2 : ∀ a ∈ Aall, ∀ k ∈ Finset.Icc 1 ⌊2 * K⌋₊, ∀ l ∈ Finset.Icc 1 ⌊2 * L⌋₊,
      (∑ q' ∈ (Finset.Icc 1 ⌊2 * p.Q₀⌋₊).filter (fun q' => q'.Coprime h₁ ∧ q'.Coprime (a * p.j)),
        termAQKL a q' k l) =
      ((scsSubW rk ((k : ℝ) / K_r) * scsSubW rl ((l : ℝ) / L_r) : ℝ) : ℂ) *
      ∑ r₃ ∈ R.divisors.filter (fun r₃ => r₃.Coprime (a * p.j)),
        ∑ r_k ∈ (R / r₃).divisors.filter (fun r_k => r_k.Coprime (a * p.j) ∧ r_k ∣ k),
          ∑ r_l ∈ (R / r₃).divisors.filter (fun r_l => r_l.Coprime (a * p.j) ∧ r_l ∣ l ∧ r_k * r_l ∣ h₁ / r₃),
            ((ArithmeticFunction.moebius r_k * ArithmeticFunction.moebius r_l : ℤ) : ℂ) * ((r_k * r_l : ℕ) : ℂ) *
            ∑ d ∈ (Finset.Icc 1 k).filter (fun d => d.Coprime (a * p.j * r₃) ∧ d ∣ k / r_k ∧ d ∣ l / r_l),
              (d : ℂ) *
              scsKlUnitSum (⌊2 * p.Q₀⌋₊ / (d * r_k * r_l * r₃)) (a * p.j * r₃) (h₁ / (r_k * r_l * r₃))
                ε (k / r_k / d) (l / r_l / d)
                (fun c =>
                  let q' := d * r_k * r_l * r₃ * c
                  ((p.Wq ((q' : ℝ) / p.Q₀) : ℝ) : ℂ) * ((q' : ℂ) ^ 2)⁻¹ *
                  scsFhat2D (scsBoxSubF x p ry rz a q')
                    (((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ))) := fun a ha k hk l hl => by
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    have hε : |ε| = 1 := by dsimp only [ε]; rw [abs_neg, abs_mul, hsk, hsl, mul_one]
    let g_fn : ℕ → ℂ := fun q' =>
      ((p.Wq ((q' : ℝ) / p.Q₀) : ℝ) : ℂ) * ((q' : ℂ) ^ 2)⁻¹ *
      scsFhat2D (scsBoxSubF x p ry rz a q')
        (((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ))
    have hkl_sel : (∑ q' ∈ (Finset.Icc 1 ⌊2 * p.Q₀⌋₊).filter (fun q' => q'.Coprime h₁ ∧ q'.Coprime (a * p.j)),
        termAQKL a q' k l) =
        ((scsSubW rk ((k : ℝ) / K_r) * scsSubW rl ((l : ℝ) / L_r) : ℝ) : ℂ) *
        ∑ q' ∈ (Finset.Icc 1 ⌊2 * p.Q₀⌋₊).filter (fun q' => q'.Coprime h₁ ∧ q'.Coprime (a * p.j)),
          g_fn q' * ∑ d ∈ (Nat.gcd (Nat.gcd k l) q').divisors,
            if hd : d ∣ q' ∧ 0 < d ∧ 0 < q' / d ∧ (a * p.j).Coprime (q' / d) then
              have : NeZero (q' / d) := ⟨hd.2.2.1.ne'⟩
              have hcop : (a * p.j).Coprime (q' / d) := hd.2.2.2
              (d : ℂ) * kloostermanSum (q' / d) (h₁ : ZMod (q' / d))
                ((↑(ZMod.unitOfCoprime (a * p.j) hcop)⁻¹ : ZMod (q' / d)) *
                  ((ε : ZMod (q' / d)) * (((k / d) * (l / d) : ℕ) : ZMod (q' / d))))
            else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q' hq' => ?_
      obtain ⟨hqI, hqh, hqaj⟩ := Finset.mem_filter.mp hq'
      have hq'_pos : 0 < q' := (Finset.mem_Icc.mp hqI).1
      have : NeZero q' := ⟨hq'_pos.ne'⟩
      have hqa : a.Coprime q' := (hqaj.coprime_dvd_right (dvd_mul_right _ _)).symm
      have hqj : q'.Coprime p.j := hqaj.coprime_dvd_right (dvd_mul_left _ _)
      have hsel := kloostermanSum_selberg_scs hqh hqj hqa (sk * (k : ℤ)) (sl * (l : ℤ))
      have hnat_k : (sk * (k : ℤ)).natAbs = k := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]; exact_mod_cast (by have := hsk; rcases abs_eq (zero_le_one' ℤ) |>.mp hsk with rfl | rfl <;> simp)
      have hnat_l : (sl * (l : ℤ)).natAbs = l := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]; exact_mod_cast (by rcases abs_eq (zero_le_one' ℤ) |>.mp hsl with rfl | rfl <;> simp)
      have hsgn : -(Int.sign (sk * (k : ℤ)) * Int.sign (sl * (l : ℤ))) = ε := by
        dsimp only [ε]
        have hk_sgn : Int.sign (k : ℤ) = 1 := Int.sign_eq_one_iff_pos.mpr (by exact_mod_cast hk1)
        have hl_sgn : Int.sign (l : ℤ) = 1 := Int.sign_eq_one_iff_pos.mpr (by exact_mod_cast hl1)
        have hsk_sgn : Int.sign sk = sk := by rcases abs_eq (zero_le_one' ℤ) |>.mp hsk with rfl | rfl <;> simp
        have hsl_sgn : Int.sign sl = sl := by rcases abs_eq (zero_le_one' ℤ) |>.mp hsl with rfl | rfl <;> simp
        rw [Int.sign_mul, Int.sign_mul, hk_sgn, hl_sgn, hsk_sgn, hsl_sgn, mul_one, mul_one]
      have hZ : (((p.j * a : ℕ) : ZMod q')⁻¹) = (((p.j : ZMod q') * (a : ZMod q'))⁻¹) := by push_cast; rfl
      dsimp only [termAQKL, g_fn]
      rw [dif_pos hq'_pos]
      rw [← hZ] at hsel
      rw [hsel, hnat_k, hnat_l, hsgn]
      have hsum_eq : (∑ d ∈ (Nat.gcd (Nat.gcd k l) q').divisors,
          if hd : d ∣ q' ∧ 0 < d then
            have : NeZero (q' / d) := ⟨(Nat.div_pos (Nat.le_of_dvd hq'_pos hd.1) hd.2).ne'⟩
            have hcop_aj : (a * p.j).Coprime (q' / d) := (hqa.mul_left hqj.symm).coprime_dvd_right (Nat.div_dvd_of_dvd hd.1)
            (d : ℂ) * kloostermanSum (q' / d) (h₁ : ZMod (q' / d))
              ((↑(ZMod.unitOfCoprime (a * p.j) hcop_aj)⁻¹ : ZMod (q' / d)) *
                ((ε : ZMod (q' / d)) * (((k / d) * (l / d) : ℕ) : ZMod (q' / d))))
          else 0) =
          ∑ d ∈ (Nat.gcd (Nat.gcd k l) q').divisors,
          if hd : d ∣ q' ∧ 0 < d ∧ 0 < q' / d ∧ (a * p.j).Coprime (q' / d) then
            have : NeZero (q' / d) := ⟨hd.2.2.1.ne'⟩
            (d : ℂ) * kloostermanSum (q' / d) (h₁ : ZMod (q' / d))
              ((↑(ZMod.unitOfCoprime (a * p.j) hd.2.2.2)⁻¹ : ZMod (q' / d)) *
                ((ε : ZMod (q' / d)) * (((k / d) * (l / d) : ℕ) : ZMod (q' / d))))
          else 0 := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdq : d ∣ q' := (Nat.dvd_of_mem_divisors hd).trans (Nat.gcd_dvd_right _ _)
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        have hqd_pos : 0 < q' / d := Nat.div_pos (Nat.le_of_dvd hq'_pos hdq) hd_pos
        have hcop_aj : (a * p.j).Coprime (q' / d) := (hqa.mul_left hqj.symm).coprime_dvd_right (Nat.div_dvd_of_dvd hdq)
        rw [dif_pos ⟨hdq, hd_pos⟩, dif_pos ⟨hdq, hd_pos, hqd_pos, hcop_aj⟩]
      rw [hsum_eq]; ring
    rw [hkl_sel, scs_selberg_coprime_global ha1 p.hj_pos hh₁_pos hk1 hl1 hε]
  have hstep2_sum : (∑ a ∈ Aall, ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
      ∑ k ∈ Finset.Icc 1 ⌊2 * K⌋₊, ∑ l ∈ Finset.Icc 1 ⌊2 * L⌋₊,
        ∑ q' ∈ (Finset.Icc 1 ⌊2 * p.Q₀⌋₊).filter (fun q' => q'.Coprime h₁ ∧ q'.Coprime (a * p.j)), termAQKL a q' k l) =
      ∑ a ∈ Aall, ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
        ∑ k ∈ Finset.Icc 1 ⌊2 * K⌋₊, ∑ l ∈ Finset.Icc 1 ⌊2 * L⌋₊,
          ((scsSubW rk ((k : ℝ) / K_r) * scsSubW rl ((l : ℝ) / L_r) : ℝ) : ℂ) *
          ∑ r₃ ∈ R.divisors.filter (fun r₃ => r₃.Coprime (a * p.j)),
            ∑ r_k ∈ (R / r₃).divisors.filter (fun r_k => r_k.Coprime (a * p.j) ∧ r_k ∣ k),
              ∑ r_l ∈ (R / r₃).divisors.filter (fun r_l => r_l.Coprime (a * p.j) ∧ r_l ∣ l ∧ r_k * r_l ∣ h₁ / r₃),
                ((ArithmeticFunction.moebius r_k * ArithmeticFunction.moebius r_l : ℤ) : ℂ) * ((r_k * r_l : ℕ) : ℂ) *
                ∑ d ∈ (Finset.Icc 1 k).filter (fun d => d.Coprime (a * p.j * r₃) ∧ d ∣ k / r_k ∧ d ∣ l / r_l),
                  (d : ℂ) *
                  scsKlUnitSum (⌊2 * p.Q₀⌋₊ / (d * r_k * r_l * r₃)) (a * p.j * r₃) (h₁ / (r_k * r_l * r₃))
                    ε (k / r_k / d) (l / r_l / d)
                    (fun c =>
                      let q' := d * r_k * r_l * r₃ * c
                      ((p.Wq ((q' : ℝ) / p.Q₀) : ℝ) : ℂ) * ((q' : ℂ) ^ 2)⁻¹ *
                      scsFhat2D (scsBoxSubF x p ry rz a q')
                        (((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ))) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    refine congrArg (((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) * ·) ?_
    refine Finset.sum_congr rfl fun k hk =>
      Finset.sum_congr rfl fun l hl => hstep2 a ha k hk l hl
  rw [hstep2_sum]
  -- Step 3: Partition `Aall` into 3 `scsADyadSlice`s and pull `(r₃, r_k, r_l, d)` outside `(a, k, l)` via `(k, l) ↔ (k', l')`!
  rw [(scsADyadSlice_props p.hA_ge).2]
  refine Finset.sum_congr rfl fun j_a _ => ?_
  let A_ja := (scsADyadSlice p.A j_a).filter (fun a : ℕ => scsDyadW0 ((a : ℝ) / p.A) ≠ 0)
  let R3_set := R.divisors.filter (fun r₃ => r₃.Coprime p.j)
  let Rk_set (r₃ : ℕ) := (R / r₃).divisors.filter (fun r_k => r_k.Coprime p.j)
  let Rl_set (r₃ r_k : ℕ) := (R / r₃).divisors.filter (fun r_l => r_l.Coprime p.j ∧ r_k * r_l ∣ h₁ / r₃)
  let D_all := Finset.Icc 1 ⌊2 * K⌋₊
  let D_set (r₃ r_k r_l : ℕ) := D_all.filter (fun d =>
    d.Coprime (p.j * r₃) ∧ ((d * r_k : ℕ) : ℝ) ≤ 4 / 3 * K_r ∧ ((d * r_l : ℕ) : ℝ) ≤ 4 / 3 * L_r)
  let K_set := Finset.Icc 1 ⌊2 * K⌋₊
  let L_set := Finset.Icc 1 ⌊2 * L⌋₊
  have hpush_ind : (∑ a ∈ A_ja, ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
      ∑ k ∈ K_set, ∑ l ∈ L_set,
        ((scsSubW rk ((k : ℝ) / K_r) * scsSubW rl ((l : ℝ) / L_r) : ℝ) : ℂ) *
        ∑ r₃ ∈ R.divisors.filter (fun r₃ => r₃.Coprime (a * p.j)),
          ∑ r_k ∈ (R / r₃).divisors.filter (fun r_k => r_k.Coprime (a * p.j) ∧ r_k ∣ k),
            ∑ r_l ∈ (R / r₃).divisors.filter (fun r_l => r_l.Coprime (a * p.j) ∧ r_l ∣ l ∧ r_k * r_l ∣ h₁ / r₃),
              ((ArithmeticFunction.moebius r_k * ArithmeticFunction.moebius r_l : ℤ) : ℂ) * ((r_k * r_l : ℕ) : ℂ) *
              ∑ d ∈ (Finset.Icc 1 k).filter (fun d => d.Coprime (a * p.j * r₃) ∧ d ∣ k / r_k ∧ d ∣ l / r_l),
                (d : ℂ) *
                scsKlUnitSum (⌊2 * p.Q₀⌋₊ / (d * r_k * r_l * r₃)) (a * p.j * r₃) (h₁ / (r_k * r_l * r₃))
                  ε (k / r_k / d) (l / r_l / d)
                  (fun c =>
                    let q' := d * r_k * r_l * r₃ * c
                    ((p.Wq ((q' : ℝ) / p.Q₀) : ℝ) : ℂ) * ((q' : ℂ) ^ 2)⁻¹ *
                    scsFhat2D (scsBoxSubF x p ry rz a q')
                      (((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)))) =
      ∑ r₃ ∈ R3_set, ∑ r_k ∈ Rk_set r₃, ∑ r_l ∈ Rl_set r₃ r_k,
        ((ArithmeticFunction.moebius r_k * ArithmeticFunction.moebius r_l : ℤ) : ℂ) * ((r_k * r_l : ℕ) : ℂ) *
        ∑ d ∈ D_all, (d : ℂ) *
          if _hd_j : d.Coprime (p.j * r₃) then
            ∑ a ∈ A_ja.filter (fun a => a.Coprime (r₃ * r_k * r_l * d)),
              ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
              ∑ k ∈ K_set.filter (fun k => (d * r_k) ∣ k),
                ∑ l ∈ L_set.filter (fun l => (d * r_l) ∣ l),
                  ((scsSubW rk ((k : ℝ) / K_r) * scsSubW rl ((l : ℝ) / L_r) : ℝ) : ℂ) *
                  scsKlUnitSum (⌊2 * p.Q₀⌋₊ / (d * r_k * r_l * r₃)) (a * p.j * r₃) (h₁ / (r_k * r_l * r₃))
                    ε (k / (d * r_k)) (l / (d * r_l))
                    (fun c =>
                      let q' := d * r_k * r_l * r₃ * c
                      ((p.Wq ((q' : ℝ) / p.Q₀) : ℝ) : ℂ) * ((q' : ℂ) ^ 2)⁻¹ *
                      scsFhat2D (scsBoxSubF x p ry rz a q')
                        (((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)))
          else 0 := by
    let term7 (a k l r₃ r_k r_l d : ℕ) : ℂ :=
      if a.Coprime (r₃ * r_k * r_l * d) ∧ d.Coprime (p.j * r₃) ∧ (d * r_k) ∣ k ∧ (d * r_l) ∣ l then
        ((ArithmeticFunction.moebius r_k * ArithmeticFunction.moebius r_l : ℤ) : ℂ) * ((r_k * r_l : ℕ) : ℂ) *
        (d : ℂ) * ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
        ((scsSubW rk ((k : ℝ) / K_r) * scsSubW rl ((l : ℝ) / L_r) : ℝ) : ℂ) *
        scsKlUnitSum (⌊2 * p.Q₀⌋₊ / (d * r_k * r_l * r₃)) (a * p.j * r₃) (h₁ / (r_k * r_l * r₃))
          ε (k / (d * r_k)) (l / (d * r_l))
          (fun c =>
            let q' := d * r_k * r_l * r₃ * c
            ((p.Wq ((q' : ℝ) / p.Q₀) : ℝ) : ℂ) * ((q' : ℂ) ^ 2)⁻¹ *
            scsFhat2D (scsBoxSubF x p ry rz a q')
              (((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)))
      else 0
    have hLHS_rew : (∑ a ∈ A_ja, ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
        ∑ k ∈ K_set, ∑ l ∈ L_set,
          ((scsSubW rk ((k : ℝ) / K_r) * scsSubW rl ((l : ℝ) / L_r) : ℝ) : ℂ) *
          ∑ r₃ ∈ R.divisors.filter (fun r₃ => r₃.Coprime (a * p.j)),
            ∑ r_k ∈ (R / r₃).divisors.filter (fun r_k => r_k.Coprime (a * p.j) ∧ r_k ∣ k),
              ∑ r_l ∈ (R / r₃).divisors.filter (fun r_l => r_l.Coprime (a * p.j) ∧ r_l ∣ l ∧ r_k * r_l ∣ h₁ / r₃),
                ((ArithmeticFunction.moebius r_k * ArithmeticFunction.moebius r_l : ℤ) : ℂ) * ((r_k * r_l : ℕ) : ℂ) *
                ∑ d ∈ (Finset.Icc 1 k).filter (fun d => d.Coprime (a * p.j * r₃) ∧ d ∣ k / r_k ∧ d ∣ l / r_l),
                  (d : ℂ) *
                  scsKlUnitSum (⌊2 * p.Q₀⌋₊ / (d * r_k * r_l * r₃)) (a * p.j * r₃) (h₁ / (r_k * r_l * r₃))
                    ε (k / r_k / d) (l / r_l / d)
                    (fun c =>
                      let q' := d * r_k * r_l * r₃ * c
                      ((p.Wq ((q' : ℝ) / p.Q₀) : ℝ) : ℂ) * ((q' : ℂ) ^ 2)⁻¹ *
                      scsFhat2D (scsBoxSubF x p ry rz a q')
                        (((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)))) =
        ∑ a ∈ A_ja, ∑ k ∈ K_set, ∑ l ∈ L_set,
          ∑ r₃ ∈ R3_set, ∑ r_k ∈ Rk_set r₃, ∑ r_l ∈ Rl_set r₃ r_k, ∑ d ∈ D_all, term7 a k l r₃ r_k r_l d := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
      have hk_le : k ≤ ⌊2 * K⌋₊ := (Finset.mem_Icc.mp hk).2
      have hr3_filt : R.divisors.filter (fun r₃ => r₃.Coprime (a * p.j)) =
          R3_set.filter (fun r₃ => a.Coprime r₃) := by
        ext r₃; simp only [Finset.mem_filter, R3_set, Nat.coprime_mul_iff_right, Nat.coprime_comm]; tauto
      rw [hr3_filt, Finset.sum_filter, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₃ _ => ?_
      by_cases har3 : a.Coprime r₃
      · rw [if_pos har3]
        have hrk_filt : (R / r₃).divisors.filter (fun r_k => r_k.Coprime (a * p.j) ∧ r_k ∣ k) =
            (Rk_set r₃).filter (fun r_k => a.Coprime r_k ∧ r_k ∣ k) := by
          ext r_k; simp only [Finset.mem_filter, Rk_set, Nat.coprime_mul_iff_right, Nat.coprime_comm]; tauto
        rw [hrk_filt, Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r_k _ => ?_
        by_cases hark : a.Coprime r_k ∧ r_k ∣ k
        · rw [if_pos hark]
          have hrl_filt : (R / r₃).divisors.filter (fun r_l => r_l.Coprime (a * p.j) ∧ r_l ∣ l ∧ r_k * r_l ∣ h₁ / r₃) =
              (Rl_set r₃ r_k).filter (fun r_l => a.Coprime r_l ∧ r_l ∣ l) := by
            ext r_l; simp only [Finset.mem_filter, Rl_set, Nat.coprime_mul_iff_right, Nat.coprime_comm]; tauto
          rw [hrl_filt, Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r_l _ => ?_
          by_cases harl : a.Coprime r_l ∧ r_l ∣ l
          · rw [if_pos harl]
            have hd_filt : (Finset.Icc 1 k).filter (fun d => d.Coprime (a * p.j * r₃) ∧ d ∣ k / r_k ∧ d ∣ l / r_l) =
                D_all.filter (fun d => d.Coprime (a * p.j * r₃) ∧ d ∣ k / r_k ∧ d ∣ l / r_l) := by
              ext d; simp only [Finset.mem_filter, Finset.mem_Icc, D_all]
              constructor
              · rintro ⟨⟨hd1, hdk⟩, h⟩; exact ⟨⟨hd1, hdk.trans hk_le⟩, h⟩
              · rintro ⟨⟨hd1, _⟩, hd_c, hdk', hdl'⟩
                have hk_pos : 0 < k := (Finset.mem_Icc.mp hk).1
                have hrk_pos : 0 < r_k := Nat.pos_of_dvd_of_pos hark.2 hk_pos
                have hdk_full : d * r_k ∣ k := by rw [mul_comm]; exact (Nat.dvd_div_iff_mul_dvd hark.2).mp hdk'
                have hdk_le : d ≤ k := (Nat.le_mul_of_pos_right d hrk_pos).trans (Nat.le_of_dvd hk_pos hdk_full)
                exact ⟨⟨hd1, hdk_le⟩, hd_c, hdk', hdl'⟩
            rw [hd_filt, Finset.sum_filter, ← mul_assoc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => ?_
            dsimp only [term7]
            have hcond : (d.Coprime (a * p.j * r₃) ∧ d ∣ k / r_k ∧ d ∣ l / r_l) ↔
                (a.Coprime (r₃ * r_k * r_l * d) ∧ d.Coprime (p.j * r₃) ∧ (d * r_k) ∣ k ∧ (d * r_l) ∣ l) := by
              have h1 : d.Coprime (a * p.j * r₃) ↔ a.Coprime d ∧ d.Coprime (p.j * r₃) := by
                rw [mul_assoc, Nat.coprime_mul_iff_right]; exact and_congr Nat.coprime_comm Iff.rfl
              have h2 : d ∣ k / r_k ↔ d * r_k ∣ k := by rw [Nat.dvd_div_iff_mul_dvd hark.2, mul_comm]
              have h3 : d ∣ l / r_l ↔ d * r_l ∣ l := by rw [Nat.dvd_div_iff_mul_dvd harl.2, mul_comm]
              have ha4 : a.Coprime (r₃ * r_k * r_l * d) ↔ a.Coprime r₃ ∧ a.Coprime r_k ∧ a.Coprime r_l ∧ a.Coprime d := by
                simp only [Nat.coprime_mul_iff_right, and_assoc]
              rw [h1, h2, h3, ha4]; tauto
            by_cases hA : d.Coprime (a * p.j * r₃) ∧ d ∣ k / r_k ∧ d ∣ l / r_l
            · rw [if_pos hA, if_pos (hcond.mp hA)]
              have hkd : k / r_k / d = k / (d * r_k) := by rw [Nat.div_div_eq_div_mul, mul_comm]
              have hld : l / r_l / d = l / (d * r_l) := by rw [Nat.div_div_eq_div_mul, mul_comm]
              rw [hkd, hld]; ring
            · rw [if_neg hA, if_neg (mt hcond.mpr hA), mul_zero]
          · rw [if_neg harl, mul_zero]
            refine (Finset.sum_eq_zero fun d _ => ?_).symm
            dsimp only [term7]; rw [if_neg]; rintro ⟨ha4, _, _, hdl⟩
            simp only [Nat.coprime_mul_iff_right] at ha4
            exact harl ⟨ha4.1.2, (dvd_mul_left r_l d).trans hdl⟩
        · rw [if_neg hark, mul_zero]
          refine (Finset.sum_eq_zero fun r_l _ => Finset.sum_eq_zero fun d _ => ?_).symm
          dsimp only [term7]; rw [if_neg]; rintro ⟨ha4, _, hdk, _⟩
          simp only [Nat.coprime_mul_iff_right] at ha4
          exact hark ⟨ha4.1.1.2, (dvd_mul_left r_k d).trans hdk⟩
      · rw [if_neg har3, mul_zero]
        refine (Finset.sum_eq_zero fun r_k _ => Finset.sum_eq_zero fun r_l _ => Finset.sum_eq_zero fun d _ => ?_).symm
        dsimp only [term7]; rw [if_neg]; rintro ⟨ha4, _⟩
        simp only [Nat.coprime_mul_iff_right] at ha4
        exact har3 ha4.1.1.1
    have hRHS_rew : (∑ r₃ ∈ R3_set, ∑ r_k ∈ Rk_set r₃, ∑ r_l ∈ Rl_set r₃ r_k,
        ((ArithmeticFunction.moebius r_k * ArithmeticFunction.moebius r_l : ℤ) : ℂ) * ((r_k * r_l : ℕ) : ℂ) *
        ∑ d ∈ D_all, (d : ℂ) *
          if _hd_j : d.Coprime (p.j * r₃) then
            ∑ a ∈ A_ja.filter (fun a => a.Coprime (r₃ * r_k * r_l * d)),
              ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
              ∑ k ∈ K_set.filter (fun k => (d * r_k) ∣ k),
                ∑ l ∈ L_set.filter (fun l => (d * r_l) ∣ l),
                  ((scsSubW rk ((k : ℝ) / K_r) * scsSubW rl ((l : ℝ) / L_r) : ℝ) : ℂ) *
                  scsKlUnitSum (⌊2 * p.Q₀⌋₊ / (d * r_k * r_l * r₃)) (a * p.j * r₃) (h₁ / (r_k * r_l * r₃))
                    ε (k / (d * r_k)) (l / (d * r_l))
                    (fun c =>
                      let q' := d * r_k * r_l * r₃ * c
                      ((p.Wq ((q' : ℝ) / p.Q₀) : ℝ) : ℂ) * ((q' : ℂ) ^ 2)⁻¹ *
                      scsFhat2D (scsBoxSubF x p ry rz a q')
                        (((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)))
          else 0) =
        ∑ r₃ ∈ R3_set, ∑ r_k ∈ Rk_set r₃, ∑ r_l ∈ Rl_set r₃ r_k, ∑ d ∈ D_all,
          ∑ a ∈ A_ja, ∑ k ∈ K_set, ∑ l ∈ L_set, term7 a k l r₃ r_k r_l d := by
      refine Finset.sum_congr rfl fun r₃ _ => Finset.sum_congr rfl fun r_k _ =>
        Finset.sum_congr rfl fun r_l _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs with hd_j
      · rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha_cop : a.Coprime (r₃ * r_k * r_l * d)
        · rw [if_pos ha_cop, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hdk : d * r_k ∣ k
          · rw [if_pos hdk, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            by_cases hdl : d * r_l ∣ l
            · rw [if_pos hdl]; dsimp only [term7]; rw [if_pos ⟨ha_cop, hd_j, hdk, hdl⟩]; ring
            · rw [if_neg hdl]; simp only [mul_zero]; dsimp only [term7]; simp [hdl]
          · rw [if_neg hdk]; simp only [mul_zero]; symm
            exact Finset.sum_eq_zero fun l _ => by dsimp only [term7]; simp [hdk]
        · rw [if_neg ha_cop]; simp only [mul_zero]; symm
          exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
            dsimp only [term7]; simp [ha_cop]
      · simp only [mul_zero]; symm
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
        dsimp only [term7]; simp [hd_j]
    rw [hLHS_rew, hRHS_rew]
    have hsw : ∀ (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ),
        (∑ a ∈ A_ja, ∑ k ∈ K_set, ∑ l ∈ L_set,
          ∑ r₃ ∈ R3_set, ∑ r_k ∈ Rk_set r₃, ∑ r_l ∈ Rl_set r₃ r_k, ∑ d ∈ D_all, f a k l r₃ r_k r_l d) =
        ∑ r₃ ∈ R3_set, ∑ r_k ∈ Rk_set r₃, ∑ r_l ∈ Rl_set r₃ r_k, ∑ d ∈ D_all,
          ∑ a ∈ A_ja, ∑ k ∈ K_set, ∑ l ∈ L_set, f a k l r₃ r_k r_l d := fun f => by
      have s1 : ∀ g : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ,
          (∑ l ∈ L_set, ∑ r₃ ∈ R3_set, ∑ r_k ∈ Rk_set r₃, ∑ r_l ∈ Rl_set r₃ r_k, ∑ d ∈ D_all, g l r₃ r_k r_l d) =
          ∑ r₃ ∈ R3_set, ∑ r_k ∈ Rk_set r₃, ∑ r_l ∈ Rl_set r₃ r_k, ∑ d ∈ D_all, ∑ l ∈ L_set, g l r₃ r_k r_l d := fun g => by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r₃ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r_k _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r_l _ => Finset.sum_comm
      have s2 : ∀ g : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ,
          (∑ k ∈ K_set, ∑ r₃ ∈ R3_set, ∑ r_k ∈ Rk_set r₃, ∑ r_l ∈ Rl_set r₃ r_k, ∑ d ∈ D_all, g k r₃ r_k r_l d) =
          ∑ r₃ ∈ R3_set, ∑ r_k ∈ Rk_set r₃, ∑ r_l ∈ Rl_set r₃ r_k, ∑ d ∈ D_all, ∑ k ∈ K_set, g k r₃ r_k r_l d := fun g => by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r₃ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r_k _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r_l _ => Finset.sum_comm
      have s3 : ∀ g : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ,
          (∑ a ∈ A_ja, ∑ r₃ ∈ R3_set, ∑ r_k ∈ Rk_set r₃, ∑ r_l ∈ Rl_set r₃ r_k, ∑ d ∈ D_all, g a r₃ r_k r_l d) =
          ∑ r₃ ∈ R3_set, ∑ r_k ∈ Rk_set r₃, ∑ r_l ∈ Rl_set r₃ r_k, ∑ d ∈ D_all, ∑ a ∈ A_ja, g a r₃ r_k r_l d := fun g => by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r₃ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r_k _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r_l _ => Finset.sum_comm
      simp_rw [fun a k => s1 (fun l r₃ r_k r_l d => f a k l r₃ r_k r_l d)]
      simp_rw [fun a => s2 (fun k r₃ r_k r_l d => ∑ l ∈ L_set, f a k l r₃ r_k r_l d)]
      exact s3 _
    exact hsw term7
  rw [hpush_ind]
  refine Finset.sum_congr rfl fun r₃ _ => Finset.sum_congr rfl fun r_k hrk =>
    Finset.sum_congr rfl fun r_l hrl => ?_
  have hrk_pos : 1 ≤ r_k := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hrk).1
  have hrl_pos : 1 ≤ r_l := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hrl).1
  congr 1
  have hsum_dr : ∀ {K_raw : ℝ} {rk_f : Fin 3} (dr : ℕ) (hdr : 1 ≤ dr) (hK_raw : 0 < K_raw) (G : ℕ → ℂ),
      (∑ k ∈ (Finset.Icc 1 ⌊2 * K_raw⌋₊).filter (fun k => dr ∣ k),
        ((scsSubW rk_f ((k : ℝ) / (scsSubCenter rk_f * K_raw)) : ℝ) : ℂ) * G k) =
      ∑ k' ∈ Finset.Icc 1 ⌊2 * max 1 ((scsSubCenter rk_f * K_raw) / (dr : ℝ))⌋₊,
        ((scsSubW rk_f (((dr * k' : ℕ) : ℝ) / (scsSubCenter rk_f * K_raw)) : ℝ) : ℂ) * G (dr * k') := by
    intro K_raw rk_f dr hdr hK_raw G
    let K_r' := scsSubCenter rk_f * K_raw
    let F'' := max 1 (K_r' / (dr : ℝ))
    have hfilt_k : (∑ k ∈ (Finset.Icc 1 ⌊2 * K_raw⌋₊).filter (fun k => dr ∣ k),
        ((scsSubW rk_f ((k : ℝ) / K_r') : ℝ) : ℂ) * G k) =
        ∑ k ∈ (Finset.Icc 1 ⌊2 * K_raw⌋₊).filter (fun k => dr ∣ k ∧ scsSubW rk_f ((k : ℝ) / K_r') ≠ 0),
          ((scsSubW rk_f ((k : ℝ) / K_r') : ℝ) : ℂ) * G k := by
      rw [Finset.sum_filter, Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hdvd : dr ∣ k <;> by_cases h0 : scsSubW rk_f ((k : ℝ) / K_r') = 0 <;> simp [hdvd, h0]
    have hfilt_k' : (∑ k' ∈ Finset.Icc 1 ⌊2 * F''⌋₊,
        ((scsSubW rk_f (((dr * k' : ℕ) : ℝ) / K_r') : ℝ) : ℂ) * G (dr * k')) =
        ∑ k' ∈ (Finset.Icc 1 ⌊2 * F''⌋₊).filter (fun k' => scsSubW rk_f (((dr * k' : ℕ) : ℝ) / K_r') ≠ 0),
          ((scsSubW rk_f (((dr * k' : ℕ) : ℝ) / K_r') : ℝ) : ℂ) * G (dr * k') := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k' _ => ?_
      by_cases h0 : scsSubW rk_f (((dr * k' : ℕ) : ℝ) / K_r') = 0
      · simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte, Complex.ofReal_zero, zero_mul]
      · simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [hfilt_k, hfilt_k']
    refine Finset.sum_bij (fun k _ => k / dr) (fun k hk => ?_) (fun a ha b hb h => ?_) (fun k' hk' => ?_) (fun k hk => ?_)
    · obtain ⟨hkI, hdk, hW⟩ := Finset.mem_filter.mp hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hkI).1
      have hk'_pos : 1 ≤ k / dr := Nat.div_pos (Nat.le_of_dvd hk1 hdk) hdr
      have hmem : (k : ℝ) / K_r' ∈ Set.Icc (3 / 4 : ℝ) (4 / 3) := by
        by_contra hnot; exact hW (scsSubW_zero_of_not_mem rk_f hnot)
      have hKr'_pos : 0 < K_r' := mul_pos (scsSubCenter_pos rk_f) hK_raw
      have hk_le : (k : ℝ) ≤ 4 / 3 * K_r' := (div_le_iff₀ hKr'_pos).mp hmem.2
      have hk'_le : ((k / dr : ℕ) : ℝ) ≤ 2 * F'' := by
        rw [Nat.cast_div hdk (by exact_mod_cast (by omega : dr ≠ 0))]
        have hdr_pos : (0 : ℝ) < (dr : ℝ) := by exact_mod_cast hdr
        have hmx : K_r' / (dr : ℝ) ≤ F'' := le_max_right 1 (K_r' / (dr : ℝ))
        have hF''_nn : 0 ≤ F'' := by positivity
        calc (k : ℝ) / (dr : ℝ) ≤ (4 / 3 * K_r') / (dr : ℝ) := div_le_div_of_nonneg_right hk_le hdr_pos.le
          _ = 4 / 3 * (K_r' / (dr : ℝ)) := by ring
          _ ≤ 2 * F'' := by linarith
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk'_pos, Nat.le_floor hk'_le⟩, ?_⟩
      rwa [Nat.mul_div_cancel' hdk]
    · have ha_d := (Finset.mem_filter.mp ha).2.1
      have hb_d := (Finset.mem_filter.mp hb).2.1
      rw [← Nat.mul_div_cancel' ha_d, ← Nat.mul_div_cancel' hb_d, h]
    · obtain ⟨hk'I, hW⟩ := Finset.mem_filter.mp hk'
      have hk'1 : 1 ≤ k' := (Finset.mem_Icc.mp hk'I).1
      have hdyad_mem : scsSubCenter rk_f * (((dr * k' : ℕ) : ℝ) / K_r') ∈ Set.Icc (1 / 2 : ℝ) 2 := by
        by_contra hnot; exact hW (scsSubW_zero_of_dyad_not_mem rk_f hnot)
      have hdiv_le2 : ((dr * k' : ℕ) : ℝ) / K_raw ≤ 2 := by
        have hsc_ne := (scsSubCenter_pos rk_f).ne'
        have : scsSubCenter rk_f * (((dr * k' : ℕ) : ℝ) / (scsSubCenter rk_f * K_raw)) =
            ((dr * k' : ℕ) : ℝ) / K_raw := by field_simp [hsc_ne, hK_raw.ne']
        rw [← this]; exact hdyad_mem.2
      refine ⟨dr * k', Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hdr hk'1,
        Nat.le_floor ((div_le_iff₀ hK_raw).mp hdiv_le2)⟩, dvd_mul_right dr k', hW⟩,
        Nat.mul_div_cancel_left k' hdr⟩
    · rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hk).2.1]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  by_cases hd_j : d.Coprime (p.j * r₃)
  · by_cases hdk_le : ((d * r_k : ℕ) : ℝ) ≤ 4 / 3 * K_r ∧ ((d * r_l : ℕ) : ℝ) ≤ 4 / 3 * L_r
    · rw [dif_pos hd_j, if_pos ⟨hd_j, hdk_le⟩]
      have hA_filt_eq : A_ja.filter (fun a : ℕ => a.Coprime (r₃ * r_k * r_l * d)) =
          (scsADyadSlice p.A j_a).filter (fun a : ℕ => scsDyadW0 ((a : ℝ) / p.A) ≠ 0 ∧ a.Coprime (r₃ * r_k * r_l * d)) := by
        ext a; simp only [Finset.mem_filter, A_ja]; tauto
      rw [hA_filt_eq]
      refine congrArg ((d : ℂ) * ·) (Finset.sum_congr rfl fun a _ => congrArg (((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) * ·) ?_)
      let innerKL : ℕ → ℕ → ℂ := fun k l =>
        scsKlUnitSum (⌊2 * p.Q₀⌋₊ / (d * r_k * r_l * r₃)) (a * p.j * r₃) (h₁ / (r_k * r_l * r₃))
          ε (k / (d * r_k)) (l / (d * r_l))
          (fun c =>
            let q' := d * r_k * r_l * r₃ * c
            ((p.Wq ((q' : ℝ) / p.Q₀) : ℝ) : ℂ) * ((q' : ℂ) ^ 2)⁻¹ *
            scsFhat2D (scsBoxSubF x p ry rz a q')
              (((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)))
      have h1 := hsum_dr (K_raw := K) (rk_f := rk) (d * r_k) (Nat.mul_pos hd_pos hrk_pos) (by linarith) fun k =>
        ∑ l ∈ L_set.filter (fun l => (d * r_l) ∣ l),
          ((scsSubW rl ((l : ℝ) / L_r) : ℝ) : ℂ) * innerKL k l
      have h1' : (∑ k ∈ K_set.filter (fun k => (d * r_k) ∣ k),
          ∑ l ∈ L_set.filter (fun l => (d * r_l) ∣ l),
            ((scsSubW rk ((k : ℝ) / K_r) * scsSubW rl ((l : ℝ) / L_r) : ℝ) : ℂ) * innerKL k l) =
          ∑ k ∈ K_set.filter (fun k => (d * r_k) ∣ k),
            ((scsSubW rk ((k : ℝ) / K_r) : ℝ) : ℂ) *
            ∑ l ∈ L_set.filter (fun l => (d * r_l) ∣ l),
              ((scsSubW rl ((l : ℝ) / L_r) : ℝ) : ℂ) * innerKL k l := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_; push_cast; ring
      rw [h1', h1]
      refine Finset.sum_congr rfl fun k' _ => ?_
      have h2 := hsum_dr (K_raw := L) (rk_f := rl) (d * r_l) (Nat.mul_pos hd_pos hrl_pos) (by linarith) fun l =>
        scsKlUnitSum (⌊2 * p.Q₀⌋₊ / (d * r_k * r_l * r₃)) (a * p.j * r₃) (h₁ / (r_k * r_l * r₃))
          ε k' (l / (d * r_l))
          (fun c =>
            let q' := d * r_k * r_l * r₃ * c
            ((p.Wq ((q' : ℝ) / p.Q₀) : ℝ) : ℂ) * ((q' : ℂ) ^ 2)⁻¹ *
            scsFhat2D (scsBoxSubF x p ry rz a q')
              (((sk * ((d * r_k * k' : ℕ) : ℤ) : ℤ) : ℝ) / (q' : ℝ)) (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)))
      dsimp only [innerKL]
      simp_rw [Nat.mul_div_cancel_left k' (Nat.mul_pos hd_pos hrk_pos)]
      rw [h2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l' _ => ?_
      rw [Nat.mul_div_cancel_left l' (Nat.mul_pos hd_pos hrl_pos)]
      push_cast; ring
    · rw [dif_pos hd_j, if_neg (by tauto)]
      have hnot : (4 / 3 * K_r < ((d * r_k : ℕ) : ℝ)) ∨ (4 / 3 * L_r < ((d * r_l : ℕ) : ℝ)) := by
        by_contra hcon; push Not at hcon; exact hdk_le hcon
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ => mul_eq_zero_of_right _ ?_)
      rcases hnot with hdk_gt | hdl_gt
      · refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun l _ => ?_
        have hdk := (Finset.mem_filter.mp hk).2
        have hk_ge : (d * r_k : ℕ) ≤ k := Nat.le_of_dvd (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1 hdk
        have hk_gt : 4 / 3 < (k : ℝ) / K_r := (lt_div_iff₀ hKr_pos).mpr (hdk_gt.trans_le (by exact_mod_cast hk_ge))
        rw [scsSubW_zero_of_not_mem rk (fun h => not_lt.mpr h.2 hk_gt), zero_mul, Complex.ofReal_zero, zero_mul]
      · refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l hl => ?_
        have hdl := (Finset.mem_filter.mp hl).2
        have hl_ge : (d * r_l : ℕ) ≤ l := Nat.le_of_dvd (Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1).1 hdl
        have hl_gt : 4 / 3 < (l : ℝ) / L_r := (lt_div_iff₀ hLr_pos).mpr (hdl_gt.trans_le (by exact_mod_cast hl_ge))
        rw [scsSubW_zero_of_not_mem rl (fun h => not_lt.mpr h.2 hl_gt), mul_zero, Complex.ofReal_zero, zero_mul]
  · simp only [hd_j, ↓reduceDIte, false_and, ↓reduceIte, mul_zero]




