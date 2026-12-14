import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part2DispStage2B
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part2WattShift
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.SparseBilinearGenScale
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part054

/-!
`Part2Kuznetsov`: Grouped dyadic-`g_vv` spectral Kuznetsov closure for `stage2GeomBlockGrouped`:
- `stage2GeomBlockGrouped_trivial_bound`: 15-line trivial bound for `M_dy > Q_min` (killed by `(1 + |y₀|)^{-4}`),
- `stage2GeomBlockGrouped_kuznetsov_bound`: groups `(g_vv, p)` by `q = (g_k * g_kv * g_vv * p.1, p.2)`
  on the left (6 dyadic boxes + divisor multiplicity `τ(q.1)` into `watt_smooth_sieve_shifted`, NO `G` factor!)
  and sums `bilDiff_sieve_pairs_level_kb_scale` over `g_vv ∈ Gset` on the right (`G` factor only inside `√`),
  with exact Deshouillers–Iwaniec `Y₀^(2a) ≤ Y_rem^(1/4) * Y₁^a * Y₂^a` split on `j = 0` and
  `ExceptionalSide` (`Y = 1`) + `R15Spec.ordinary_bound` on `j ≥ 1`.
-/

noncomputable section

namespace MaynardPascadi.Part2Kuznetsov

open MeasureTheory Complex Filter Set
open scoped ComplexConjugate ContDiff Real
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
open Goldbach.Dyadic2k.HighModulus.R15Spec
open PascadiTwf.Exc
open PascadiTwf.Weighted
open PascadiTwf.Bilinear
open MaynardPascadi.Smooth
open MaynardPascadi.Part2Stage1B
open MaynardPascadi.Part2Stage2Smooth
open MaynardPascadi.Part2DispStage2B
open MaynardPascadi.Part2WattShift

/-! ### 1. Conjugation, `C^k` smooth weight bounds, and elementary Cauchy–Schwarz helpers -/

theorem star_bilDiffCoeff_zero (χ W₁ W₂ : ℝ → ℂ) (B N₀ : ℝ) (scale u v n : ℕ) :
    starRingEnd ℂ (bilDiffCoeff χ W₁ W₂ B N₀ 0 0 scale u v n) =
      bilDiffCoeff (fun t => starRingEnd ℂ (χ t)) (fun x => starRingEnd ℂ (W₁ x))
        (fun x => starRingEnd ℂ (W₂ x)) B N₀ 0 0 scale u v n := by
  unfold bilDiffCoeff
  simp only [map_mul, map_sum, sub_self, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
    mul_one]
  congr 1
  refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
  split_ifs
  · simp only [map_mul]
  · simp only [map_zero]

theorem contDiff_star_comp {n : WithTop ℕ∞} {f : ℝ → ℂ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x => starRingEnd ℂ (f x)) :=
  Complex.conjCLE.contDiff.comp hf

theorem iteratedDeriv_star_comp (f : ℝ → ℂ) :
    ∀ (k : ℕ) (x : ℝ),
      iteratedDeriv k (fun t => starRingEnd ℂ (f t)) x = starRingEnd ℂ (iteratedDeriv k f x) := by
  intro k
  induction k with
  | zero => intro x; simp [iteratedDeriv_zero]
  | succ k ih =>
    intro x
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun t => starRingEnd ℂ (f t)) =
        fun t => starRingEnd ℂ (iteratedDeriv k f t) := funext ih
    rw [hfun]
    change deriv (Complex.conjCLE ∘ iteratedDeriv k f) x = Complex.conjCLE (deriv (iteratedDeriv k f) x)
    by_cases hd : DifferentiableAt ℝ (iteratedDeriv k f) x
    · exact (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt).deriv
    · have hnd : ¬ DifferentiableAt ℝ (Complex.conjCLE ∘ iteratedDeriv k f) x := by
        intro hcomp
        have hback : DifferentiableAt ℝ (Complex.conjCLE ∘ (Complex.conjCLE ∘ iteratedDeriv k f)) x :=
          Complex.conjCLE.differentiableAt.comp x hcomp
        have heq : (Complex.conjCLE ∘ (Complex.conjCLE ∘ iteratedDeriv k f)) = iteratedDeriv k f := by
          funext t; exact Complex.conj_conj _
        exact hd (heq ▸ hback)
      rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd, map_zero]

theorem stage2WeightUnit_contDiff (ξ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (stage2WeightUnit ξ) := by
  unfold stage2WeightUnit crossCuspExp
  exact (Complex.ofRealCLM.contDiff.comp dyadicBump_contDiff).mul
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
      (ContDiff.log (uSafe_contDiff.div_const 2) (fun u => by linarith [uSafe_ge u]))))).cexp)

theorem stage2WeightB_contDiff {B : ℝ} (_hB : 0 < B) (ξ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (stage2WeightB B ξ) := by
  have hfun : stage2WeightB B ξ = fun x => stage2WeightUnit ξ (x / B) := rfl
  rw [hfun]
  exact (stage2WeightUnit_contDiff ξ).comp (contDiff_id.div_const B)

theorem stage2WeightB_eq_zero_of_not_mem {B : ℝ} (hB : 0 < B) (ξ : ℝ) {x : ℝ}
    (hx : x ∉ Set.Icc (B / 2) (2 * B)) : stage2WeightB B ξ x = 0 := by
  apply stage2WeightUnit_eq_zero_of_not_mem
  intro hmem
  apply hx
  exact ⟨(le_div_iff₀ hB).mp hmem.1 |>.trans_eq' (by ring), (div_le_iff₀ hB).mp hmem.2⟩

theorem integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ}
    (hf_nn : ∀ᵐ i ∂μ, 0 ≤ f i) (hg_nn : ∀ᵐ i ∂μ, 0 ≤ g i)
    (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun i => f i ^ 2) μ) (hg2 : Integrable (fun i => g i ^ 2) μ) :
    Integrable (fun i => f i * g i) μ ∧
      (∫ i, f i * g i ∂μ) ≤ Real.sqrt (∫ i, f i ^ 2 ∂μ) * Real.sqrt (∫ i, g i ^ 2 ∂μ) := by
  have hint : Integrable (fun i => f i * g i) μ := by
    refine ((hf2.add hg2).div_const 2).mono' (hf_meas.mul hg_meas) ?_
    filter_upwards [hf_nn, hg_nn] with i hfi hgi
    rw [Real.norm_of_nonneg (mul_nonneg hfi hgi)]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (f i - g i)]
  refine ⟨hint, ?_⟩
  set A : ℝ := ∫ i, f i ^ 2 ∂μ
  set B : ℝ := ∫ i, g i ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have hquad : ∀ t : ℝ, 0 < t → (∫ i, f i * g i ∂μ) ≤ (t * A + t⁻¹ * B) / 2 := fun t ht => by
    have hdom : Integrable (fun i => (t * f i ^ 2 + t⁻¹ * g i ^ 2) / 2) μ :=
      ((hf2.const_mul t).add (hg2.const_mul t⁻¹)).div_const 2
    have hle : (∫ i, f i * g i ∂μ) ≤ ∫ i, (t * f i ^ 2 + t⁻¹ * g i ^ 2) / 2 ∂μ := by
      refine integral_mono_ae hint hdom ?_
      filter_upwards with i
      have hsq : 0 ≤ (Real.sqrt t * f i - (Real.sqrt t)⁻¹ * g i) ^ 2 := sq_nonneg _
      have hrt : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
      have hrti : ((Real.sqrt t)⁻¹) ^ 2 = t⁻¹ := by rw [inv_pow, hrt]
      have hprod : Real.sqrt t * (Real.sqrt t)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr ht).ne'
      have hexp : (Real.sqrt t * f i - (Real.sqrt t)⁻¹ * g i) ^ 2 =
          t * f i ^ 2 + t⁻¹ * g i ^ 2 - 2 * (f i * g i) := by
        linear_combination f i ^ 2 * hrt + g i ^ 2 * hrti - 2 * (f i * g i) * hprod
      linarith
    refine hle.trans_eq ?_
    rw [integral_div, integral_add (hf2.const_mul t) (hg2.const_mul t⁻¹),
      integral_const_mul, integral_const_mul]
  by_cases hA0 : A = 0
  · have hzero : (∫ i, f i * g i ∂μ) ≤ 0 := by
      by_contra hpos; push Not at hpos
      have ht : 0 < (B + 1) / (∫ i, f i * g i ∂μ) := by positivity
      have hq := hquad _ ht
      rw [hA0, mul_zero, zero_add] at hq
      have hinv : ((B + 1) / (∫ i, f i * g i ∂μ))⁻¹ * B / 2 < ∫ i, f i * g i ∂μ := by
        rw [inv_div, div_mul_eq_mul_div, div_div]
        exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
      linarith
    exact hzero.trans (by positivity)
  · by_cases hB0 : B = 0
    · have hzero : (∫ i, f i * g i ∂μ) ≤ 0 := by
        by_contra hpos; push Not at hpos
        have ht : 0 < (∫ i, f i * g i ∂μ) / (A + 1) := by positivity
        have hq := hquad _ ht
        rw [hB0, mul_zero, add_zero] at hq
        have hlt : (∫ i, f i * g i ∂μ) / (A + 1) * A / 2 < ∫ i, f i * g i ∂μ := by
          rw [div_mul_eq_mul_div, div_div]
          exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
        linarith
      exact hzero.trans (by positivity)
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have ht : 0 < Real.sqrt B / Real.sqrt A := div_pos (Real.sqrt_pos.mpr hBpos) (Real.sqrt_pos.mpr hApos)
      refine (hquad _ ht).trans_eq ?_
      have h1 : Real.sqrt B / Real.sqrt A * A = Real.sqrt A * Real.sqrt B := by
        rw [div_mul_eq_mul_div, div_eq_iff (Real.sqrt_pos.mpr hApos).ne']
        linear_combination -(Real.sqrt B) * Real.mul_self_sqrt hApos.le
      have h2 : (Real.sqrt B / Real.sqrt A)⁻¹ * B = Real.sqrt A * Real.sqrt B := by
        rw [inv_div, div_mul_eq_mul_div, div_eq_iff (Real.sqrt_pos.mpr hBpos).ne']
        linear_combination -(Real.sqrt A) * Real.mul_self_sqrt hBpos.le
      rw [h1, h2]; ring

theorem finset_sum_sqrt_mul_sqrt_le {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    (∑ i ∈ s, Real.sqrt (a i) * Real.sqrt (b i)) ≤
      Real.sqrt (∑ i ∈ s, a i) * Real.sqrt (∑ i ∈ s, b i) := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (a i)) (fun i => Real.sqrt (b i))
  have ha_sq : (∑ i ∈ s, Real.sqrt (a i) ^ 2) = ∑ i ∈ s, a i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (ha i hi)
  have hb_sq : (∑ i ∈ s, Real.sqrt (b i) ^ 2) = ∑ i ∈ s, b i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hb i hi)
  rw [ha_sq, hb_sq] at h1
  have hsum_nn : 0 ≤ ∑ i ∈ s, Real.sqrt (a i) * Real.sqrt (b i) :=
    Finset.sum_nonneg fun _ _ => by positivity
  rw [← Real.sqrt_sq hsum_nn, ← Real.sqrt_mul (Finset.sum_nonneg ha)]
  exact Real.sqrt_le_sqrt h1

/-! ### 2. All-`N₀` diagonal `coeffSq` bound, `bilDiffCoeff` vanishing for huge `N₀`, and `j ≥ 1` vanishing -/

theorem bilDiff_eq_zero_of_large_N0 {χ W₁ W₂ : ℝ → ℂ} {B N₀ : ℝ} {U₀ scale u v n : ℕ}
    (hB : 0 < B) (hN : 0 < N₀) (hu : u ≤ 4 * U₀) (hN_gt : 16 * (scale : ℝ) * B * (U₀ : ℝ) < N₀)
    (hχ_supp : ∀ t ∉ Set.Icc (1 / 2 : ℝ) 2, χ t = 0) :
    bilDiffCoeff χ W₁ W₂ B N₀ 0 0 scale u v n = 0 := by
  unfold bilDiffCoeff
  by_cases hn_lo : N₀ / 2 ≤ (n : ℝ)
  · rw [mul_eq_zero]; right
    refine Finset.sum_eq_zero fun h₁ hh₁ => Finset.sum_eq_zero fun h₂ _ => ?_
    rw [ite_eq_right]
    intro hEq
    have hh1_le : (h₁ : ℝ) ≤ 2 * B := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hh₁).2
    have huR : (u : ℝ) ≤ 4 * (U₀ : ℝ) := by exact_mod_cast hu
    have hlt : ((scale * u * h₁ : ℕ) : ℝ) < (n : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul]
      calc (scale : ℝ) * (u : ℝ) * (h₁ : ℝ) ≤ (scale : ℝ) * (4 * (U₀ : ℝ)) * (2 * B) := by gcongr
        _ = 8 * (scale : ℝ) * B * (U₀ : ℝ) := by ring
        _ < N₀ / 2 := by linarith
        _ ≤ (n : ℝ) := hn_lo
    have hge : (n : ℝ) ≤ ((scale * u * h₁ : ℕ) : ℝ) := by
      have : n ≤ scale * u * h₁ := by omega
      exact_mod_cast this
    linarith
  · have h0 : χ ((n : ℝ) / N₀) = 0 := hχ_supp _ fun h => hn_lo ((le_div_iff₀ hN).mp h.1 |>.trans_eq' (by ring))
    rw [h0, zero_mul]

theorem bilDiff_diag_pairs_kb_scale_all {χ W₁ W₂ : ℝ → ℂ} {B N₀ Kχ Kw K_B : ℝ} {U₀ scale : ℕ}
    (hU₀ : 1 ≤ U₀) (hscale : 1 ≤ scale) (hB1 : 1 ≤ B) (hKB : 1 ≤ K_B) (hB2 : B ≤ K_B * (U₀ : ℝ))
    (hN1 : 1 ≤ N₀) (hKχ : 0 ≤ Kχ) (hKw : 0 ≤ Kw)
    (hχ_bd : ∀ t, ‖χ t‖ ≤ Kχ)
    (hW₁_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), W₁ x = 0)
    (hW₁_bd : ∀ x, ‖W₁ x‖ ≤ Kw)
    (hW₂_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), W₂ x = 0)
    (hW₂_bd : ∀ x, ‖W₂ x‖ ≤ Kw)
    (Pairs : Finset (ℕ × ℕ))
    (hPairs : ∀ p ∈ Pairs, U₀ ≤ p.1 ∧ p.1 ≤ 4 * U₀ ∧ U₀ ≤ p.2 ∧ p.2 ≤ 4 * U₀ ∧ p.1.Coprime p.2) :
    (∑ p ∈ Pairs, coeffSq (Finset.Icc 1 ⌊2 * N₀⌋₊) (bilDiffCoeff χ W₁ W₂ B N₀ 0 0 scale p.1 p.2)) ≤
      432 * K_B ^ 2 * Kχ ^ 2 * Kw ^ 4 * (1 + Real.log (2 * B)) *
        ((U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ)))) := by
  have hkb_c : (2 * K_B + 1) * (8 * (8 + K_B)) ≤ 216 * K_B ^ 2 := by
    have h1 : 2 * K_B + 1 ≤ 3 * K_B := by linarith
    have h2 : 8 + K_B ≤ 9 * K_B := by linarith
    calc (2 * K_B + 1) * (8 * (8 + K_B)) ≤ (3 * K_B) * (8 * (9 * K_B)) := by gcongr
      _ = 216 * K_B ^ 2 := by ring
  have hlog_nn : 0 ≤ 1 + Real.log (2 * B) := add_nonneg zero_le_one (Real.log_nonneg (by linarith))
  have hT1_nn : 0 ≤ (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) :=
    mul_nonneg (by positivity) (le_min zero_le_one (by positivity))
  by_cases hNsc : (scale : ℝ) ≤ N₀
  · have hdiag := bilDiff_diag_pairs_kb_scale_le (α := 0) (β := 0) hU₀ hscale hB1 hKB hB2 hNsc hKχ hKw
      hχ_bd hW₁_supp hW₁_bd hW₂_supp hW₂_bd Pairs hPairs
    refine hdiag.trans ?_
    have h432 : (2 * K_B + 1) * (8 * (8 + K_B)) ≤ 432 * K_B ^ 2 := by linarith [sq_nonneg K_B]
    have hmul := mul_le_mul_of_nonneg_right h432
      (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg Kχ) (pow_nonneg hKw 4)) hlog_nn) hT1_nn)
    linarith [show ((2 * K_B + 1) * (8 * (8 + K_B))) * Kχ ^ 2 * Kw ^ 4 * (1 + Real.log (2 * B)) *
        (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) =
        ((2 * K_B + 1) * (8 * (8 + K_B))) * (Kχ ^ 2 * Kw ^ 4 * (1 + Real.log (2 * B)) *
        ((U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))))) by ring,
      show 432 * K_B ^ 2 * Kχ ^ 2 * Kw ^ 4 * (1 + Real.log (2 * B)) *
        ((U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ)))) =
        432 * K_B ^ 2 * (Kχ ^ 2 * Kw ^ 4 * (1 + Real.log (2 * B)) *
        ((U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))))) by ring]
  · push Not at hNsc
    by_cases hNhalf : (scale : ℝ) ≤ 2 * N₀
    · have hsc_mem : scale ∈ Finset.Icc 1 ⌊2 * N₀⌋₊ :=
        Finset.mem_Icc.mpr ⟨hscale, Nat.le_floor hNhalf⟩
      let χ₁ : ℝ → ℂ := fun _ => χ ((scale : ℝ) / N₀)
      have hχ₁_bd : ∀ t, ‖χ₁ t‖ ≤ Kχ := fun _ => hχ_bd _
      have hper_p : ∀ p ∈ Pairs,
          coeffSq (Finset.Icc 1 ⌊2 * N₀⌋₊) (bilDiffCoeff χ W₁ W₂ B N₀ 0 0 scale p.1 p.2) ≤
          coeffSq (Finset.Icc 1 ⌊2 * (1 : ℝ)⌋₊) (bilDiffCoeff χ₁ W₁ W₂ B 1 0 0 1 p.1 p.2) := by
        intro p _
        unfold coeffSq
        rw [Finset.sum_eq_single scale]
        · have heq : bilDiffCoeff χ W₁ W₂ B N₀ 0 0 scale p.1 p.2 scale =
              bilDiffCoeff χ₁ W₁ W₂ B 1 0 0 1 p.1 p.2 1 := by
            unfold bilDiffCoeff χ₁
            congr 1
            refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
            have hcond : (scale * p.1 * h₁ = scale + scale * p.2 * h₂) ↔ (1 * p.1 * h₁ = 1 + 1 * p.2 * h₂) := by
              have h1 : scale * p.1 * h₁ = scale * (p.1 * h₁) := by ring
              have h2 : scale + scale * p.2 * h₂ = scale * (1 + p.2 * h₂) := by ring
              rw [h1, h2, one_mul, one_mul]
              exact ⟨fun h => Nat.eq_of_mul_eq_mul_left hscale h, fun h => by rw [h]⟩
            by_cases hc : 1 * p.1 * h₁ = 1 + 1 * p.2 * h₂
            · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc]
            · rw [ite_eq_right (mt hcond.mp hc), ite_eq_right hc]
          rw [heq]
          have h1mem : (1 : ℕ) ∈ Finset.Icc 1 ⌊2 * (1 : ℝ)⌋₊ :=
            Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by norm_num)⟩
          exact Finset.single_le_sum (f := fun n => ‖bilDiffCoeff χ₁ W₁ W₂ B 1 0 0 1 p.1 p.2 n‖ ^ 2)
            (fun _ _ => sq_nonneg _) h1mem
        · intro n hn hne
          have hndvd : ¬ scale ∣ n := by
            rintro ⟨k, hk⟩
            have hni := Finset.mem_Icc.mp hn
            have hle : (n : ℝ) ≤ 2 * N₀ := (Nat.le_floor_iff (by linarith)).mp hni.2
            have hlt2 : n < 2 * scale := by
              have : (n : ℝ) < ((2 * scale : ℕ) : ℝ) := by push_cast; linarith
              exact_mod_cast this
            have hk1 : 1 ≤ k := by
              rcases k with _ | k'
              · simp at hk; omega
              · omega
            have hk2 : k < 2 := by nlinarith
            have : k = 1 := by omega
            subst this; exact hne (by simpa using hk)
          rw [bilDiffCoeff_scale_eq_zero_of_not_dvd hndvd, norm_zero, zero_pow (by decide)]
        · intro hnot; exact absurd hsc_mem hnot
      have hdiag1 := bilDiff_diag_pairs_kb_scale_le (α := 0) (β := 0) (N₀ := 1) (scale := 1)
        hU₀ le_rfl hB1 hKB hB2 (by norm_num) hKχ hKw hχ₁_bd hW₁_supp hW₁_bd hW₂_supp hW₂_bd Pairs hPairs
      have hmin_le : min (1 : ℝ) (1 / (((1 : ℕ) : ℝ) * B * (U₀ : ℝ))) ≤
          2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) := by
        rw [Nat.cast_one, one_mul]
        have hfrac : 1 / (B * (U₀ : ℝ)) ≤ 2 * (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) := by
          have hscpos : (0 : ℝ) < (scale : ℝ) := Nat.cast_pos.mpr hscale
          have hBUpos : (0 : ℝ) < B * (U₀ : ℝ) := by positivity
          rw [show 2 * (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) = (2 * N₀ / (scale : ℝ)) / (B * (U₀ : ℝ)) by
            field_simp [hscpos.ne', hBUpos.ne']]
          exact div_le_div_of_nonneg_right ((one_le_div hscpos).mpr hNhalf) hBUpos.le
        rcases le_total 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) with h1 | h1
        · rw [min_eq_left h1]; linarith [min_le_left (1 : ℝ) (1 / (B * (U₀ : ℝ)))]
        · rw [min_eq_right h1]; exact (min_le_right _ _).trans hfrac
      refine (Finset.sum_le_sum hper_p).trans (hdiag1.trans ?_)
      have hmin1_nn : 0 ≤ min (1 : ℝ) (1 / (((1 : ℕ) : ℝ) * B * (U₀ : ℝ))) :=
        le_min zero_le_one (by positivity)
      have hkb_nn : 0 ≤ (2 * K_B + 1) * (8 * (8 + K_B)) := by positivity
      calc ((2 * K_B + 1) * (8 * (8 + K_B))) * Kχ ^ 2 * Kw ^ 4 * (1 + Real.log (2 * B)) *
            (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (1 / (((1 : ℕ) : ℝ) * B * (U₀ : ℝ)))
          ≤ (216 * K_B ^ 2) * Kχ ^ 2 * Kw ^ 4 * (1 + Real.log (2 * B)) *
            (U₀ : ℝ) ^ 2 * B ^ 2 * (2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ)))) := by gcongr
        _ = 432 * K_B ^ 2 * Kχ ^ 2 * Kw ^ 4 * (1 + Real.log (2 * B)) *
            ((U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ)))) := by ring
    · push Not at hNhalf
      have hzero : (∑ p ∈ Pairs, coeffSq (Finset.Icc 1 ⌊2 * N₀⌋₊) (bilDiffCoeff χ W₁ W₂ B N₀ 0 0 scale p.1 p.2)) = 0 := by
        refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun n hn => ?_
        have hni := Finset.mem_Icc.mp hn
        have hlt : n < scale := by
          have h1 : (n : ℝ) ≤ 2 * N₀ := (Nat.le_floor_iff (by linarith)).mp hni.2
          exact_mod_cast h1.trans_lt hNhalf
        rw [bilDiffCoeff_scale_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt hni.1 hlt),
          norm_zero, zero_pow (by decide)]
      rw [hzero]; positivity

theorem ae_exc_packet_zero_of_j_ge_one {Ω : Type} [MeasurableSpace Ω] {N : ℕ} {ε : ℤ}
    {μ : ℕ → Measure Ω} {B : Ω → ℕ → ℂ} {a : Ω → ℝ}
    (hE : ExceptionalSide N ε μ B a)
    {j : ℕ} (hj : 1 ≤ j) (S : Finset ℕ) (hS : ∀ n ∈ S, 0 < n) (c : ℕ → ℂ) :
    ∀ᵐ i ∂(μ j), 0 < a i → packet B S c 0 i = 0 := by
  have he := hE 1 le_rfl j S hS c
  have hj0 : j ≠ 0 := by omega
  rw [ite_eq_right hj0] at he
  have hnn : 0 ≤ᵐ[μ j] fun i => if 0 < a i then (1 : ℝ) ^ (2 * a i) * ‖packet B S c 0 i‖ ^ 2 else 0 :=
    Filter.Eventually.of_forall fun i => by dsimp only [Pi.zero_apply]; split_ifs <;> positivity
  have hint_zero : (∫ i, (if 0 < a i then (1 : ℝ) ^ (2 * a i) * ‖packet B S c 0 i‖ ^ 2 else 0) ∂(μ j)) = 0 :=
    le_antisymm he.2 (integral_nonneg_of_ae hnn)
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn he.1).mp hint_zero
  filter_upwards [hae] with i hi hpos
  rw [ite_eq_left hpos, Real.one_rpow, one_mul] at hi
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)

/-! ### 3. 6-box grouped shifted Watt sieve (ZERO `G` factor!) -/

set_option maxHeartbeats 800000 in
theorem watt_smooth_sieve_shifted_grouped {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (g_k g_kv r_nat : ℕ) (b : ℤ) (V_eff G_lo G_hi M Y₁ K : ℝ) (W : ℝ → ℂ),
        1 ≤ g_k → 1 ≤ g_kv → 1 ≤ r_nat → 1 ≤ V_eff →
        0 < G_lo → G_lo ≤ G_hi → G_hi ≤ (3 / 2 : ℝ) * G_lo → G_hi ≤ 3 * V_eff →
        let S_ref : ℝ := ((g_k * g_kv : ℕ) : ℝ) * V_eff ^ 2 / G_hi
        let Q_min : ℝ := max 1 (S_ref / 4)
        (r_nat : ℝ) ≤ Q_min → 1 ≤ M → M ≤ Q_min → 1 ≤ Y₁ → Y₁ ≤ Q_min → 0 ≤ K →
        ContDiff ℝ 2 W →
        (∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0) →
        (∀ k : ℕ, k ≤ 2 → ∀ x, ‖iteratedDeriv k W x‖ ≤ K * M ^ (-(k : ℤ))) →
        ∀ (Gset : Finset ℕ) (PairsOf : ℕ → Finset (ℕ × ℕ)),
          (∀ g_vv ∈ Gset, 1 ≤ g_vv ∧ G_lo ≤ (g_vv : ℝ) ∧ (g_vv : ℝ) ≤ G_hi) →
          (∀ g_vv ∈ Gset, ∀ p ∈ PairsOf g_vv,
            V_eff ≤ ((g_vv * p.1 : ℕ) : ℝ) ∧ ((g_vv * p.1 : ℕ) : ℝ) ≤ 2 * V_eff ∧
            V_eff ≤ ((g_vv * p.2 : ℕ) : ℝ) ∧ ((g_vv * p.2 : ℕ) : ℝ) ≤ 2 * V_eff) →
        ∀ (Ω : (ℕ × ℕ) → Type) [∀ q, MeasurableSpace (Ω q)]
          (μ : ∀ q, ℕ → Measure (Ω q))
          (B : ∀ q, Ω q → ℕ → ℂ) (a : ∀ q, Ω q → ℝ) (εq : (ℕ × ℕ) → ℤ),
          let qOf : (Σ _ : ℕ, ℕ × ℕ) → ℕ × ℕ := fun x => (g_k * g_kv * x.1 * x.2.1, x.2.2)
          let Qset : Finset (ℕ × ℕ) := (Gset.sigma PairsOf).image qOf
          (∀ q ∈ Qset, |εq q| = 1) →
          (∀ q ∈ Qset, WeightedSide (q.1 * q.2) (εq q) (μ q) (B q) (a q)) →
        (∑ g_vv ∈ Gset, ∑ p ∈ PairsOf g_vv,
          let q := (g_k * g_kv * g_vv * p.1, p.2)
          ∫ i, Y₁ ^ (2 * a q i) *
            ‖∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊,
              W (m : ℝ) * crossCuspExp ((b : ℝ) * (m : ℝ) / (r_nat : ℝ)) * B q i m‖ ^ 2 ∂(μ q 0)) ≤
          C * K ^ 2 * (max 1 S_ref) ^ δ * (S_ref + (r_nat : ℝ) * M + (r_nat : ℝ) ^ 2 * Y₁) * M := by
  obtain ⟨Cw, hCw, hwatt⟩ := watt_smooth_sieve_shifted (δ := δ / 2) (by linarith)
  obtain ⟨Cτ, hCτ, hτ⟩ := divisor_card_le_rpow (δ := δ / 2) (by linarith)
  refine ⟨Cτ * (12 : ℝ) ^ (δ / 2) * (6 * 48 * (48 : ℝ) ^ (δ / 2) * Cw), by positivity, ?_⟩
  intro g_k g_kv r_nat b V_eff G_lo G_hi M Y₁ K W hgk hgkv hr hV1 hGlo hG_le hG_rat hG_3V
    S_ref Q_min hrQ hM1 hMQ hY1 hYQ hK hW hsupp hderiv Gset PairsOf hG hP Ω _ μ B a εq qOf Qset hεq hWside
  have hGhi_pos : 0 < G_hi := lt_of_lt_of_le hGlo hG_le
  have hSref_pos : 0 < S_ref := by dsimp only [S_ref]; positivity
  -- Group `(g_vv, p)` by `q = (g_k * g_kv * g_vv * p.1, p.2)`!
  let Fq : ℕ × ℕ → ℝ := fun q =>
    ∫ i, Y₁ ^ (2 * a q i) *
      ‖∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊,
        W (m : ℝ) * crossCuspExp ((b : ℝ) * (m : ℝ) / (r_nat : ℝ)) * B q i m‖ ^ 2 ∂(μ q 0)
  have hFq_nn : ∀ q, 0 ≤ Fq q := fun q => integral_nonneg fun _ => by positivity
  -- Bounds on `q.1` and `q.2` for all `q ∈ Qset`:
  set V₀ : ℕ := max 1 ⌊V_eff⌋₊
  set R₁ : ℕ := g_k * g_kv * V₀
  set U₀_lo : ℕ := max 1 ⌊V_eff / G_hi⌋₊
  have hV₀_pos : 1 ≤ V₀ := le_max_left 1 _
  have hR₁_pos : 1 ≤ R₁ := Nat.mul_pos (Nat.mul_pos hgk hgkv) hV₀_pos
  have hU₀_pos : 1 ≤ U₀_lo := le_max_left 1 _
  have hV₀_le : (V₀ : ℝ) ≤ V_eff := by
    dsimp only [V₀]; rcases le_total 1 ⌊V_eff⌋₊ with h | h
    · rw [max_eq_right h]; exact Nat.floor_le (by positivity)
    · rw [max_eq_left h]; exact_mod_cast hV1
  have hV_le_2V₀ : V_eff ≤ 2 * (V₀ : ℝ) := by
    have h1 : V_eff < (⌊V_eff⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one V_eff
    have hfl1 : (1 : ℝ) ≤ (⌊V_eff⌋₊ : ℝ) := by exact_mod_cast (Nat.le_floor (by exact_mod_cast hV1))
    have hle : (⌊V_eff⌋₊ : ℝ) ≤ (V₀ : ℝ) := by exact_mod_cast le_max_right 1 ⌊V_eff⌋₊
    linarith
  have hU₀_ge : V_eff / G_hi / 2 ≤ (U₀_lo : ℝ) := by
    by_cases h1 : 1 ≤ V_eff / G_hi
    · have hfl : V_eff / G_hi < (⌊V_eff / G_hi⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hfl1 : (1 : ℝ) ≤ (⌊V_eff / G_hi⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by exact_mod_cast h1)
      have hle : (⌊V_eff / G_hi⌋₊ : ℝ) ≤ (U₀_lo : ℝ) := by exact_mod_cast le_max_right 1 _
      linarith
    · push Not at h1
      have hge1 : (1 : ℝ) ≤ (U₀_lo : ℝ) := by exact_mod_cast hU₀_pos
      linarith
  have hU₀_le : (U₀_lo : ℝ) ≤ 3 * (V_eff / G_hi) := by
    have hthird : (1 / 3 : ℝ) ≤ V_eff / G_hi := (le_div_iff₀ (by positivity)).mpr (by linarith)
    dsimp only [U₀_lo]
    rcases le_total 1 ⌊V_eff / G_hi⌋₊ with h | h
    · rw [max_eq_right h]
      exact (Nat.floor_le (by positivity)).trans (by linarith)
    · rw [max_eq_left h]; push_cast; linarith
  have hQ0_ge : Q_min ≤ ((R₁ : ℕ) : ℝ) * (U₀_lo : ℝ) := by
    dsimp only [Q_min]
    refine max_le (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hR₁_pos) (by exact_mod_cast hU₀_pos)) ?_
    dsimp only [R₁, S_ref]
    have h1 : V_eff / 2 ≤ (V₀ : ℝ) := by linarith
    calc ((g_k * g_kv : ℕ) : ℝ) * V_eff ^ 2 / G_hi / 4
        = ((g_k : ℝ) * (g_kv : ℝ)) * (V_eff / 2) * (V_eff / G_hi / 2) := by push_cast; ring
      _ ≤ ((g_k : ℝ) * (g_kv : ℝ)) * (V₀ : ℝ) * (U₀_lo : ℝ) := by gcongr
      _ = ((g_k * g_kv * V₀ : ℕ) : ℝ) * (U₀_lo : ℝ) := by push_cast; ring
  have hQ0_le : ((R₁ : ℕ) : ℝ) * (U₀_lo : ℝ) ≤ 3 * S_ref := by
    dsimp only [R₁, S_ref]
    calc ((g_k * g_kv * V₀ : ℕ) : ℝ) * (U₀_lo : ℝ)
        = (g_k : ℝ) * (g_kv : ℝ) * (V₀ : ℝ) * (U₀_lo : ℝ) := by push_cast; ring
      _ ≤ (g_k : ℝ) * (g_kv : ℝ) * V_eff * (3 * (V_eff / G_hi)) := by gcongr
      _ = 3 * (((g_k * g_kv : ℕ) : ℝ) * V_eff ^ 2 / G_hi) := by push_cast; ring
  have hQset_bounds : ∀ q ∈ Qset,
      R₁ ≤ q.1 ∧ q.1 ≤ 4 * R₁ ∧ U₀_lo ≤ q.2 ∧ q.2 ≤ 8 * U₀_lo := by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hg_m, hp_m⟩ := Finset.mem_sigma.mp hx
    have hgp := hG x.1 hg_m
    have hpp := hP x.1 hg_m x.2 hp_m
    dsimp only [qOf]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hv1 : V₀ ≤ x.1 * x.2.1 := by
        exact_mod_cast hV₀_le.trans hpp.1
      calc R₁ = g_k * g_kv * V₀ := rfl
        _ ≤ g_k * g_kv * (x.1 * x.2.1) := Nat.mul_le_mul_left _ hv1
        _ = g_k * g_kv * x.1 * x.2.1 := by ring
    · have hv1 : x.1 * x.2.1 ≤ 4 * V₀ := by
        have h1 : ((x.1 * x.2.1 : ℕ) : ℝ) ≤ 4 * (V₀ : ℝ) := hpp.2.1.trans (by linarith)
        exact_mod_cast h1
      calc g_k * g_kv * x.1 * x.2.1 = g_k * g_kv * (x.1 * x.2.1) := by ring
        _ ≤ g_k * g_kv * (4 * V₀) := Nat.mul_le_mul_left _ hv1
        _ = 4 * R₁ := by dsimp only [R₁]; ring
    · have hp2_ge : V_eff / G_hi ≤ (x.2.2 : ℝ) := by
        have h1 : V_eff ≤ (x.1 : ℝ) * (x.2.2 : ℝ) := by exact_mod_cast hpp.2.2.1
        have h2 : V_eff ≤ G_hi * (x.2.2 : ℝ) := h1.trans (mul_le_mul_of_nonneg_right hgp.2.2 (Nat.cast_nonneg _))
        exact (div_le_iff₀ (by positivity)).mpr (by linarith)
      have hp2_pos : 1 ≤ x.2.2 := by
        exact_mod_cast (show (0 : ℝ) < (x.2.2 : ℝ) by linarith [show (0 : ℝ) < V_eff / G_hi by positivity])
      dsimp only [U₀_lo]; exact max_le hp2_pos (Nat.floor_le_of_le hp2_ge)
    · have hp2_le : (x.2.2 : ℝ) ≤ 3 * (V_eff / G_hi) := by
        have h1 : (x.1 : ℝ) * (x.2.2 : ℝ) ≤ 2 * V_eff := by exact_mod_cast hpp.2.2.2
        have h2 : G_lo * (x.2.2 : ℝ) ≤ 2 * V_eff :=
          (mul_le_mul_of_nonneg_right hgp.2.1 (Nat.cast_nonneg _)).trans h1
        have h3 : (x.2.2 : ℝ) ≤ 2 * V_eff / G_lo := (le_div_iff₀ hGlo).mpr (by linarith)
        refine h3.trans ?_
        rw [show 3 * (V_eff / G_hi) = (3 * V_eff) / G_hi by ring, div_le_div_iff₀ hGlo (by positivity)]
        nlinarith
      have h8 : (x.2.2 : ℝ) ≤ 8 * (U₀_lo : ℝ) := by linarith
      exact_mod_cast h8
  -- Multiplicity of `qOf` on `Gset.sigma PairsOf` is bounded by `q.1.divisors.card ≤ Cτ * (12 * S_ref)^(δ/2)`!
  have hmult : ∀ q ∈ Qset,
      (((Gset.sigma PairsOf).filter (fun x => qOf x = q)).card : ℝ) ≤
        Cτ * (12 : ℝ) ^ (δ / 2) * (max 1 S_ref) ^ (δ / 2) := by
    intro q hq
    have hqb := hQset_bounds q hq
    have hq1_pos : 1 ≤ q.1 := hR₁_pos.trans hqb.1
    have hcard_le : ((Gset.sigma PairsOf).filter (fun x => qOf x = q)).card ≤ q.1.divisors.card := by
      refine Finset.card_le_card_of_injOn (fun x => x.1) ?_ ?_
      · intro x hx
        have hf := Finset.mem_filter.mp hx
        have hEq1 : g_k * g_kv * x.1 * x.2.1 = q.1 := congrArg Prod.fst hf.2
        refine Nat.mem_divisors.mpr ⟨⟨g_k * g_kv * x.2.1, by rw [← hEq1]; ring⟩, by omega⟩
      · intro x hx y hy hEqg
        have hfx := Finset.mem_filter.mp hx
        have hfy := Finset.mem_filter.mp hy
        have hgx := (hG x.1 (Finset.mem_sigma.mp hfx.1).1).1
        have hx1 : g_k * g_kv * x.1 * x.2.1 = q.1 := congrArg Prod.fst hfx.2
        have hy1 : g_k * g_kv * y.1 * y.2.1 = q.1 := congrArg Prod.fst hfy.2
        have hx2 : x.2.2 = q.2 := by simpa [qOf] using congrArg Prod.snd hfx.2
        have hy2 : y.2.2 = q.2 := by simpa [qOf] using congrArg Prod.snd hfy.2
        rcases x with ⟨g1, ⟨a1, b1⟩⟩
        rcases y with ⟨g2, ⟨a2, b2⟩⟩
        dsimp only at hEqg hx1 hy1 hx2 hy2 hgx
        subst hEqg
        have ha_eq : a1 = a2 := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.mul_pos hgk hgkv) hgx) (hx1.trans hy1.symm)
        rw [ha_eq, hx2, hy2]
    have hq1_le : (q.1 : ℝ) ≤ 12 * max 1 S_ref := by
      have h1 : (q.1 : ℝ) ≤ 4 * (R₁ : ℝ) := by exact_mod_cast hqb.2.1
      have h2 : (R₁ : ℝ) ≤ (R₁ : ℝ) * (U₀_lo : ℝ) := le_mul_of_one_le_right (by positivity) (by exact_mod_cast hU₀_pos)
      calc (q.1 : ℝ) ≤ 4 * ((R₁ : ℝ) * (U₀_lo : ℝ)) := by linarith
        _ ≤ 4 * (3 * S_ref) := by linarith
        _ = 12 * S_ref := by ring
        _ ≤ 12 * max 1 S_ref := by gcongr; exact le_max_right _ _
    refine (by exact_mod_cast hcard_le : (((Gset.sigma PairsOf).filter (fun x => qOf x = q)).card : ℝ) ≤
        (q.1.divisors.card : ℝ)).trans ((hτ q.1 hq1_pos).trans ?_)
    have hrp : (q.1 : ℝ) ^ (δ / 2) ≤ (12 : ℝ) ^ (δ / 2) * (max 1 S_ref) ^ (δ / 2) := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) hq1_le (by positivity)
    exact (mul_le_mul_of_nonneg_left hrp hCτ.le).trans_eq (by ring)
  have hgroup :
      (∑ g_vv ∈ Gset, ∑ p ∈ PairsOf g_vv, Fq (g_k * g_kv * g_vv * p.1, p.2)) ≤
      (Cτ * (12 : ℝ) ^ (δ / 2) * (max 1 S_ref) ^ (δ / 2)) * ∑ q ∈ Qset, Fq q := by
    rw [← Finset.sum_sigma Gset PairsOf (fun x => Fq (qOf x))]
    rw [← Finset.sum_fiberwise_of_maps_to (g := qOf) (t := Qset) (fun x hx => Finset.mem_image_of_mem qOf hx)]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    have hconst : (∑ x ∈ (Gset.sigma PairsOf).filter (fun x => qOf x = q), Fq (qOf x)) =
        (((Gset.sigma PairsOf).filter (fun x => qOf x = q)).card : ℝ) * Fq q := by
      rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]), Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    exact mul_le_mul_of_nonneg_right (hmult q hq) (hFq_nn q)
  -- Partition `Qset` into `2 × 3 = 6` dyadic boxes and apply `watt_smooth_sieve_shifted` to each!
  have hbox : ∀ (Sub : Finset (ℕ × ℕ)) (Ra Sb : ℕ),
      Sub ⊆ Qset → R₁ ≤ Ra → U₀_lo ≤ Sb →
      ((Ra : ℕ) : ℝ) * (Sb : ℝ) ≤ 48 * S_ref →
      (∀ q ∈ Sub, Ra ≤ q.1 ∧ q.1 ≤ 2 * Ra ∧ Sb ≤ q.2 ∧ q.2 ≤ 2 * Sb) →
      (∑ q ∈ Sub, Fq q) ≤
        48 * (48 : ℝ) ^ (δ / 2) * Cw * K ^ 2 * (max 1 S_ref) ^ (δ / 2) *
          (S_ref + (r_nat : ℝ) * M + (r_nat : ℝ) ^ 2 * Y₁) * M := by
    intro Sub Ra Sb hsub hRa hSb hQhi hbox_q
    have hRa1 : 1 ≤ Ra := hR₁_pos.trans hRa
    have hSb1 : 1 ≤ Sb := hU₀_pos.trans hSb
    have hQlo : Q_min ≤ (Ra : ℝ) * (Sb : ℝ) :=
      hQ0_ge.trans (mul_le_mul (by exact_mod_cast hRa) (by exact_mod_cast hSb) (by positivity) (by positivity))
    have hw := hwatt Ra Sb r_nat b M Y₁ K W hRa1 hSb1 hr
      (hrQ.trans hQlo) hM1 (hMQ.trans hQlo) hY1 (hYQ.trans hQlo) hK hW hsupp hderiv Sub hbox_q
      Ω μ B a εq (fun q hq => hεq q (hsub hq)) (fun q hq => hWside q (hsub hq))
    refine hw.trans ?_
    set Q' : ℝ := (Ra : ℝ) * (Sb : ℝ)
    have hQ'δ : Q' ^ (δ / 2) ≤ (48 : ℝ) ^ (δ / 2) * (max 1 S_ref) ^ (δ / 2) := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (hQhi.trans (mul_le_mul_of_nonneg_left (le_max_right 1 S_ref) (by norm_num)))
        (by positivity)
    have hlin : Q' + (r_nat : ℝ) * M + (r_nat : ℝ) ^ 2 * Y₁ ≤
        48 * (S_ref + (r_nat : ℝ) * M + (r_nat : ℝ) ^ 2 * Y₁) := by
      have : 0 ≤ (r_nat : ℝ) * M + (r_nat : ℝ) ^ 2 * Y₁ := by positivity
      linarith
    calc Cw * K ^ 2 * Q' ^ (δ / 2) * (Q' + (r_nat : ℝ) * M + (r_nat : ℝ) ^ 2 * Y₁) * M
        ≤ Cw * K ^ 2 * ((48 : ℝ) ^ (δ / 2) * (max 1 S_ref) ^ (δ / 2)) *
            (48 * (S_ref + (r_nat : ℝ) * M + (r_nat : ℝ) ^ 2 * Y₁)) * M := by gcongr
      _ = 48 * (48 : ℝ) ^ (δ / 2) * Cw * K ^ 2 * (max 1 S_ref) ^ (δ / 2) *
            (S_ref + (r_nat : ℝ) * M + (r_nat : ℝ) ^ 2 * Y₁) * M := by ring
  -- Split `Qset` into `Q_a` (`a ∈ {0, 1}` for `q.1`), then each into 3 boxes for `q.2` (`≤ 2 U₀_lo`, `(2, 4]`, `(4, 8]`)!
  have hsplit3 : ∀ (Qa : Finset (ℕ × ℕ)) (Ra : ℕ),
      Qa ⊆ Qset → R₁ ≤ Ra → Ra ≤ 2 * R₁ →
      (∀ q ∈ Qa, Ra ≤ q.1 ∧ q.1 ≤ 2 * Ra) →
      (∑ q ∈ Qa, Fq q) ≤
        3 * (48 * (48 : ℝ) ^ (δ / 2) * Cw * K ^ 2 * (max 1 S_ref) ^ (δ / 2) *
          (S_ref + (r_nat : ℝ) * M + (r_nat : ℝ) ^ 2 * Y₁) * M) := by
    intro Qa Ra hsub hRa_lo hRa_hi hQa1
    let B1 := Qa.filter fun q => q.2 ≤ 2 * U₀_lo
    let B2 := (Qa.filter fun q => ¬ q.2 ≤ 2 * U₀_lo).filter fun q => q.2 ≤ 4 * U₀_lo
    let B3 := (Qa.filter fun q => ¬ q.2 ≤ 2 * U₀_lo).filter fun q => ¬ q.2 ≤ 4 * U₀_lo
    have hsp : (∑ q ∈ Qa, Fq q) = (∑ q ∈ B1, Fq q) + (∑ q ∈ B2, Fq q) + (∑ q ∈ B3, Fq q) := by
      have h1 := (Finset.sum_filter_add_sum_filter_not Qa (fun q => q.2 ≤ 2 * U₀_lo) Fq).symm
      have h2 := (Finset.sum_filter_add_sum_filter_not (Qa.filter fun q => ¬ q.2 ≤ 2 * U₀_lo)
        (fun q => q.2 ≤ 4 * U₀_lo) Fq).symm
      rw [h1, h2]; ring
    have hRaR : (Ra : ℝ) ≤ 2 * (R₁ : ℝ) := by exact_mod_cast hRa_hi
    have hb1 := hbox B1 Ra U₀_lo ((Finset.filter_subset _ _).trans hsub) hRa_lo le_rfl
      (by calc (Ra : ℝ) * (U₀_lo : ℝ) ≤ (2 * (R₁ : ℝ)) * (U₀_lo : ℝ) := by gcongr
            _ = 2 * ((R₁ : ℝ) * (U₀_lo : ℝ)) := by ring
            _ ≤ 2 * (3 * S_ref) := by linarith
            _ ≤ 48 * S_ref := by linarith)
      (fun q hq => by
        have hf := Finset.mem_filter.mp hq; have hqb := hQset_bounds q (hsub hf.1)
        exact ⟨(hQa1 q hf.1).1, (hQa1 q hf.1).2, hqb.2.2.1, hf.2⟩)
    have hb2 := hbox B2 Ra (2 * U₀_lo) (((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)).trans hsub)
      hRa_lo (by omega)
      (by push_cast
          calc (Ra : ℝ) * (2 * (U₀_lo : ℝ)) ≤ (2 * (R₁ : ℝ)) * (2 * (U₀_lo : ℝ)) := by gcongr
            _ = 4 * ((R₁ : ℝ) * (U₀_lo : ℝ)) := by ring
            _ ≤ 4 * (3 * S_ref) := by linarith
            _ ≤ 48 * S_ref := by linarith)
      (fun q hq => by
        have hf := Finset.mem_filter.mp hq; have hf0 := Finset.mem_filter.mp hf.1
        exact ⟨(hQa1 q hf0.1).1, (hQa1 q hf0.1).2, by omega, by omega⟩)
    have hb3 := hbox B3 Ra (4 * U₀_lo) (((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)).trans hsub)
      hRa_lo (by omega)
      (by push_cast
          calc (Ra : ℝ) * (4 * (U₀_lo : ℝ)) ≤ (2 * (R₁ : ℝ)) * (4 * (U₀_lo : ℝ)) := by gcongr
            _ = 8 * ((R₁ : ℝ) * (U₀_lo : ℝ)) := by ring
            _ ≤ 8 * (3 * S_ref) := by linarith
            _ ≤ 48 * S_ref := by linarith)
      (fun q hq => by
        have hf := Finset.mem_filter.mp hq; have hf0 := Finset.mem_filter.mp hf.1
        have hqb := hQset_bounds q (hsub hf0.1)
        exact ⟨(hQa1 q hf0.1).1, (hQa1 q hf0.1).2, by omega, by omega⟩)
    rw [hsp]; linarith
  have hQset_sum : (∑ q ∈ Qset, Fq q) ≤
      6 * (48 * (48 : ℝ) ^ (δ / 2) * Cw * K ^ 2 * (max 1 S_ref) ^ (δ / 2) *
        (S_ref + (r_nat : ℝ) * M + (r_nat : ℝ) ^ 2 * Y₁) * M) := by
    rw [← Finset.sum_filter_add_sum_filter_not Qset (fun q => q.1 ≤ 2 * R₁) Fq]
    have ha0 := hsplit3 (Qset.filter fun q => q.1 ≤ 2 * R₁) R₁ (Finset.filter_subset _ _) le_rfl (by omega)
      (fun q hq => by have hf := Finset.mem_filter.mp hq; exact ⟨(hQset_bounds q hf.1).1, hf.2⟩)
    have ha1 := hsplit3 (Qset.filter fun q => ¬ q.1 ≤ 2 * R₁) (2 * R₁) (Finset.filter_subset _ _) (by omega) le_rfl
      (fun q hq => by have hf := Finset.mem_filter.mp hq; have hqb := hQset_bounds q hf.1; exact ⟨by omega, by omega⟩)
    linarith
  have hfin := hgroup.trans (mul_le_mul_of_nonneg_left hQset_sum (by positivity))
  refine hfin.trans_eq ?_
  have hpow_add : (max 1 S_ref) ^ (δ / 2) * (max 1 S_ref) ^ (δ / 2) = (max 1 S_ref) ^ δ := by
    rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one (le_max_left 1 S_ref))]
    congr 1; ring
  calc Cτ * (12 : ℝ) ^ (δ / 2) * (max 1 S_ref) ^ (δ / 2) *
        (6 * (48 * (48 : ℝ) ^ (δ / 2) * Cw * K ^ 2 * (max 1 S_ref) ^ (δ / 2) *
          (S_ref + (r_nat : ℝ) * M + (r_nat : ℝ) ^ 2 * Y₁) * M))
      = Cτ * (12 : ℝ) ^ (δ / 2) * (6 * 48 * (48 : ℝ) ^ (δ / 2) * Cw) * K ^ 2 *
          ((max 1 S_ref) ^ (δ / 2) * (max 1 S_ref) ^ (δ / 2)) *
          (S_ref + (r_nat : ℝ) * M + (r_nat : ℝ) ^ 2 * Y₁) * M := by ring
    _ = _ := by rw [hpow_add]

/-! ### 4. Trivial bound for `stage2GeomBlockGrouped` (used when `M_dy > Q_min`, killed by `(1 + |y₀|)^{-4}`) -/

theorem stage2GeomBlockGrouped_trivial_bound
    {g_k g_kv r_eff scale : ℕ} {b_eff ε_kuz : ℤ} {B M_dy N_dy U_eff V_eff G_lo G_hi η ζ : ℝ}
    {W₁ W₂ : ℝ → ℂ} {Gset : Finset ℕ} {PairsOf : ℕ → Finset (ℕ × ℕ)}
    {α_gp : ℕ → (ℕ × ℕ) → ℂ}
    (hgk : 1 ≤ g_k) (hgkv : 1 ≤ g_kv) (hU : 1 ≤ U_eff) (hV1 : 1 ≤ V_eff)
    (hGlo : 0 < G_lo) (hG_le : G_lo ≤ G_hi) (hG_rat : G_hi ≤ (3 / 2 : ℝ) * G_lo)
    (hB : 1 ≤ B) (hM : 1 ≤ M_dy) (hN : 1 ≤ N_dy)
    (hW₁ : ∀ x, ‖W₁ x‖ ≤ 1) (hW₂ : ∀ x, ‖W₂ x‖ ≤ 1)
    (hG : ∀ g_vv ∈ Gset, 1 ≤ g_vv ∧ G_lo ≤ (g_vv : ℝ) ∧ (g_vv : ℝ) ≤ G_hi)
    (hP : ∀ g_vv ∈ Gset, ∀ p ∈ PairsOf g_vv,
      V_eff ≤ ((g_vv * p.1 : ℕ) : ℝ) ∧ ((g_vv * p.1 : ℕ) : ℝ) ≤ 2 * V_eff ∧
      V_eff ≤ ((g_vv * p.2 : ℕ) : ℝ) ∧ ((g_vv * p.2 : ℕ) : ℝ) ≤ 2 * V_eff)
    (hα : ∀ g_vv ∈ Gset, ∀ p ∈ PairsOf g_vv, ‖α_gp g_vv p‖ ≤ 1) :
    let S_ref : ℝ := ((g_k * g_kv : ℕ) : ℝ) * V_eff ^ 2 / G_hi
    let X_geom : ℝ := 4 * Real.pi * Real.sqrt (M_dy * N_dy) / (S_ref * U_eff)
    let U_ref : ℝ := max 1 (V_eff / G_hi)
    ‖stage2GeomBlockGrouped g_k g_kv r_eff scale b_eff ε_kuz B M_dy N_dy X_geom η ζ W₁ W₂
        Gset PairsOf α_gp‖ ≤
      2000000 * (Gset.card : ℝ) * U_ref ^ 2 * M_dy * B ^ 2 * U_eff := by
  intro S_ref X_geom U_ref
  have hGhi_pos : 0 < G_hi := lt_of_lt_of_le hGlo hG_le
  have hSref_pos : 0 < S_ref := by dsimp only [S_ref]; positivity
  have hMpos : 0 < M_dy := by linarith
  have hNpos : 0 < N_dy := by linarith
  unfold stage2GeomBlockGrouped
  rw [norm_mul, crossCuspExp_norm, one_mul]
  refine (norm_sum_le _ _).trans ?_
  have hper_g : ∀ g_vv ∈ Gset,
      ‖∑ p ∈ PairsOf g_vv, α_gp g_vv p *
        ∑ m_L ∈ Finset.Icc 1 ⌊2 * M_dy⌋₊, ∑ n_R ∈ Finset.Icc 1 ⌊2 * N_dy⌋₊,
          (stage2WeightB M_dy (η - ζ / 2) (m_L : ℝ) *
            crossCuspExp (((b_eff : ℝ) * (m_L : ℝ)) / (r_eff : ℝ))) *
          bilDiffCoeff (stage2WeightUnit (-ζ / 2)) W₁ W₂ B N_dy 0 0 scale p.1 p.2 n_R *
          geom 1 (g_k * g_kv * g_vv * p.1 * p.2) ε_kuz
            (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) m_L n_R‖ ≤
      2000000 * U_ref ^ 2 * M_dy * B ^ 2 * U_eff := by
    intro g_vv hg_vv
    have hgp := hG g_vv hg_vv
    have hg_posR : (0 : ℝ) < (g_vv : ℝ) := Nat.cast_pos.mpr hgp.1
    refine (norm_sum_le _ _).trans ?_
    have hper_p : ∀ p ∈ PairsOf g_vv,
        ‖α_gp g_vv p * ∑ m_L ∈ Finset.Icc 1 ⌊2 * M_dy⌋₊, ∑ n_R ∈ Finset.Icc 1 ⌊2 * N_dy⌋₊,
          (stage2WeightB M_dy (η - ζ / 2) (m_L : ℝ) *
            crossCuspExp (((b_eff : ℝ) * (m_L : ℝ)) / (r_eff : ℝ))) *
          bilDiffCoeff (stage2WeightUnit (-ζ / 2)) W₁ W₂ B N_dy 0 0 scale p.1 p.2 n_R *
          geom 1 (g_k * g_kv * g_vv * p.1 * p.2) ε_kuz
            (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) m_L n_R‖ ≤
        (2 * M_dy) * (4 * B ^ 2) * (2001 * U_eff) := by
      intro p hp
      have hpp := hP g_vv hg_vv p hp
      have hs_bd : S_ref ≤ ((g_k * g_kv * g_vv * p.1 * p.2 : ℕ) : ℝ) ∧
          ((g_k * g_kv * g_vv * p.1 * p.2 : ℕ) : ℝ) ≤ 6 * S_ref := by
        have hrew : ((g_k * g_kv * g_vv * p.1 * p.2 : ℕ) : ℝ) =
            ((g_k * g_kv : ℕ) : ℝ) * (((g_vv * p.1 : ℕ) : ℝ) * ((g_vv * p.2 : ℕ) : ℝ)) / (g_vv : ℝ) := by
          push_cast; field_simp [hg_posR.ne']
        rw [hrew]; dsimp only [S_ref]
        constructor
        · have hnum : V_eff ^ 2 ≤ ((g_vv * p.1 : ℕ) : ℝ) * ((g_vv * p.2 : ℕ) : ℝ) := by
            rw [sq]; exact mul_le_mul hpp.1 hpp.2.2.1 (by positivity) (by positivity)
          exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by positivity)) hg_posR hgp.2.2
        · have hnum : ((g_vv * p.1 : ℕ) : ℝ) * ((g_vv * p.2 : ℕ) : ℝ) ≤ 4 * V_eff ^ 2 := by
            have := mul_le_mul hpp.2.1 hpp.2.2.2 (by positivity) (by positivity); linarith
          calc ((g_k * g_kv : ℕ) : ℝ) * (((g_vv * p.1 : ℕ) : ℝ) * ((g_vv * p.2 : ℕ) : ℝ)) / (g_vv : ℝ)
              ≤ ((g_k * g_kv : ℕ) : ℝ) * (4 * V_eff ^ 2) / G_lo :=
                div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by positivity)) hGlo hgp.2.1
            _ ≤ 6 * (((g_k * g_kv : ℕ) : ℝ) * V_eff ^ 2 / G_hi) := by
                rw [show 6 * (((g_k * g_kv : ℕ) : ℝ) * V_eff ^ 2 / G_hi) =
                    ((g_k * g_kv : ℕ) : ℝ) * (4 * V_eff ^ 2) * (3 / 2) / G_hi by ring,
                  div_le_div_iff₀ hGlo hGhi_pos]
                have hnn : (0 : ℝ) ≤ ((g_k * g_kv : ℕ) : ℝ) * (4 * V_eff ^ 2) := by positivity
                calc ((g_k * g_kv : ℕ) : ℝ) * (4 * V_eff ^ 2) * G_hi
                    ≤ ((g_k * g_kv : ℕ) : ℝ) * (4 * V_eff ^ 2) * ((3 / 2 : ℝ) * G_lo) :=
                      mul_le_mul_of_nonneg_left hG_rat hnn
                  _ = _ := by ring
      have hs_pos : 1 ≤ g_k * g_kv * g_vv * p.1 * p.2 := by
        exact_mod_cast (show (0 : ℝ) < ((g_k * g_kv * g_vv * p.1 * p.2 : ℕ) : ℝ) by linarith [hs_bd.1])
      rw [norm_mul]
      refine (mul_le_mul (hα g_vv hg_vv p hp) (norm_sum_le _ _) (norm_nonneg _) zero_le_one).trans ?_
      rw [one_mul]
      have hper_m : ∀ m_L ∈ Finset.Icc 1 ⌊2 * M_dy⌋₊,
          ‖∑ n_R ∈ Finset.Icc 1 ⌊2 * N_dy⌋₊,
            (stage2WeightB M_dy (η - ζ / 2) (m_L : ℝ) *
              crossCuspExp (((b_eff : ℝ) * (m_L : ℝ)) / (r_eff : ℝ))) *
            bilDiffCoeff (stage2WeightUnit (-ζ / 2)) W₁ W₂ B N_dy 0 0 scale p.1 p.2 n_R *
            geom 1 (g_k * g_kv * g_vv * p.1 * p.2) ε_kuz
              (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) m_L n_R‖ ≤
          (4 * B ^ 2) * (2001 * U_eff) := by
        intro m_L hm_L
        by_cases hm_lo : M_dy / 2 ≤ (m_L : ℝ)
        · have hmL_p : M_dy / 2 ≤ (m_L : ℝ) ∧ (m_L : ℝ) ≤ 2 * M_dy :=
            ⟨hm_lo, (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hm_L).2⟩
          refine (norm_sum_le _ _).trans ?_
          have hper_n : ∀ n_R ∈ Finset.Icc 1 ⌊2 * N_dy⌋₊,
              ‖(stage2WeightB M_dy (η - ζ / 2) (m_L : ℝ) *
                crossCuspExp (((b_eff : ℝ) * (m_L : ℝ)) / (r_eff : ℝ))) *
                bilDiffCoeff (stage2WeightUnit (-ζ / 2)) W₁ W₂ B N_dy 0 0 scale p.1 p.2 n_R *
                geom 1 (g_k * g_kv * g_vv * p.1 * p.2) ε_kuz
                  (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) m_L n_R‖ ≤
              (2001 * U_eff) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if scale * p.1 * h₁ = n_R + scale * p.2 * h₂ then (1 : ℝ) else 0 := by
            intro n_R hn_R
            by_cases hn_lo : N_dy / 2 ≤ (n_R : ℝ)
            · have hnR_p : N_dy / 2 ≤ (n_R : ℝ) ∧ (n_R : ℝ) ≤ 2 * N_dy :=
                ⟨hn_lo, (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hn_R).2⟩
              have hwtM : ‖stage2WeightB M_dy (η - ζ / 2) (m_L : ℝ) *
                  crossCuspExp (((b_eff : ℝ) * (m_L : ℝ)) / (r_eff : ℝ))‖ ≤ 1 := by
                unfold stage2WeightB stage2WeightUnit
                rw [norm_mul, norm_mul, crossCuspExp_norm, crossCuspExp_norm, mul_one, mul_one,
                  Complex.norm_real, Real.norm_eq_abs]
                exact abs_dyadicBump_le_one _
              have hbil : ‖bilDiffCoeff (stage2WeightUnit (-ζ / 2)) W₁ W₂ B N_dy 0 0 scale p.1 p.2 n_R‖ ≤
                  ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                    if scale * p.1 * h₁ = n_R + scale * p.2 * h₂ then (1 : ℝ) else 0 := by
                unfold bilDiffCoeff; rw [norm_mul]
                have hχ1 : ‖stage2WeightUnit (-ζ / 2) ((n_R : ℝ) / N_dy)‖ ≤ 1 := by
                  unfold stage2WeightUnit
                  rw [norm_mul, crossCuspExp_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
                  exact abs_dyadicBump_le_one _
                refine (mul_le_mul hχ1 ((norm_sum_le _ _).trans (Finset.sum_le_sum fun h₁ _ =>
                  (norm_sum_le _ _).trans (Finset.sum_le_sum fun h₂ _ => ?_)))
                  (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
                split_ifs
                · simp only [sub_self, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, norm_mul]
                  exact (mul_le_mul (hW₁ _) (hW₂ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
                · rw [norm_zero]
              have hgeom : ‖geom 1 (g_k * g_kv * g_vv * p.1 * p.2) ε_kuz
                  (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) m_L n_R‖ ≤ 2001 * U_eff := by
                rw [geom_kuzPhiLog_eq_finset_sum_gen hs_pos hU hSref_pos hM hN hs_bd hmL_p hnR_p]
                refine (norm_sum_le _ _).trans ?_
                have hce : ∀ c ∈ Finset.Icc 1 ⌈2000 * U_eff⌉₊,
                    ‖kuzPhiLog ζ (Real.log ((4 * Real.pi * Real.sqrt ((m_L : ℝ) * (n_R : ℝ)) /
                      ((g_k * g_kv * g_vv * p.1 * p.2 * c : ℕ) : ℝ)) / X_geom)) *
                      kloostermanSumSafe (g_k * g_kv * g_vv * p.1 * p.2 * c) (m_L : ℤ) (ε_kuz * (n_R : ℤ)) /
                      (((g_k * g_kv * g_vv * p.1 * p.2 * c : ℕ) : ℝ) : ℂ)‖ ≤ 1 := by
                  intro c hc
                  have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
                  have hsc_pos : (0 : ℝ) < ((g_k * g_kv * g_vv * p.1 * p.2 * c : ℕ) : ℝ) := by positivity
                  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le, div_le_one hsc_pos]
                  have hk1 : ‖kuzPhiLog ζ (Real.log ((4 * Real.pi * Real.sqrt ((m_L : ℝ) * (n_R : ℝ)) /
                      ((g_k * g_kv * g_vv * p.1 * p.2 * c : ℕ) : ℝ)) / X_geom))‖ ≤ 1 := by
                    unfold kuzPhiLog kuzLogBox
                    rw [norm_mul, crossCuspExp_norm, mul_one, Complex.norm_real,
                      Real.norm_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))]
                    exact (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
                      (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul 1)
                  exact (mul_le_mul hk1 (norm_kloostermanSumSafe_le _ _ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
                refine (Finset.sum_le_sum hce).trans ?_
                rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel]
                have hlt : (⌈2000 * U_eff⌉₊ : ℝ) < 2000 * U_eff + 1 := Nat.ceil_lt_add_one (by positivity)
                linarith
              rw [norm_mul, norm_mul]
              exact (mul_le_mul (mul_le_mul hwtM hbil (norm_nonneg _) zero_le_one) hgeom
                (norm_nonneg _) (by positivity)).trans_eq (by ring)
            · have hn0 : dyadicBump ((n_R : ℝ) / N_dy) = 0 :=
                dyadicBump_eq_zero_of_not_mem fun hm =>
                  hn_lo ((le_div_iff₀ hNpos).mp hm.1 |>.trans_eq' (by ring))
              have hbil0 : bilDiffCoeff (stage2WeightUnit (-ζ / 2)) W₁ W₂ B N_dy 0 0 scale p.1 p.2 n_R = 0 := by
                unfold bilDiffCoeff stage2WeightUnit; rw [hn0, Complex.ofReal_zero]; ring
              rw [hbil0, mul_zero, zero_mul, norm_zero]
              exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
          refine (Finset.sum_le_sum hper_n).trans ?_
          rw [← Finset.mul_sum, Finset.sum_comm]
          have hswap : (∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ n_R ∈ Finset.Icc 1 ⌊2 * N_dy⌋₊,
                ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊, if scale * p.1 * h₁ = n_R + scale * p.2 * h₂ then (1 : ℝ) else 0) ≤
              4 * B ^ 2 := by
            have heach : ∀ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                (∑ n_R ∈ Finset.Icc 1 ⌊2 * N_dy⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if scale * p.1 * h₁ = n_R + scale * p.2 * h₂ then (1 : ℝ) else 0) ≤ 2 * B := by
              intro h₁ _
              rw [Finset.sum_comm]
              have hh2 : ∀ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  (∑ n_R ∈ Finset.Icc 1 ⌊2 * N_dy⌋₊,
                    if scale * p.1 * h₁ = n_R + scale * p.2 * h₂ then (1 : ℝ) else 0) ≤ 1 := by
                intro h₂ _
                by_cases hex : ∃ n₀ ∈ Finset.Icc 1 ⌊2 * N_dy⌋₊, scale * p.1 * h₁ = n₀ + scale * p.2 * h₂
                · obtain ⟨n₀, hn₀, hEq⟩ := hex
                  rw [Finset.sum_eq_single n₀]
                  · rw [ite_eq_left hEq]
                  · intro n _ hne; rw [ite_eq_right (by omega)]
                  · intro hnot; exact absurd hn₀ hnot
                · push Not at hex
                  rw [Finset.sum_eq_zero fun n hn => ite_eq_right (hex n hn)]; norm_num
              refine (Finset.sum_le_sum hh2).trans ?_
              rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel]
              exact Nat.floor_le (by positivity)
            refine (Finset.sum_le_sum heach).trans ?_
            rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
            calc (⌊2 * B⌋₊ : ℝ) * (2 * B) ≤ (2 * B) * (2 * B) :=
                  mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
              _ = 4 * B ^ 2 := by ring
          exact (mul_le_mul_of_nonneg_left hswap (by positivity)).trans_eq (mul_comm _ _)
        · have hm0 : dyadicBump ((m_L : ℝ) / M_dy) = 0 :=
            dyadicBump_eq_zero_of_not_mem fun hm =>
              hm_lo ((le_div_iff₀ hMpos).mp hm.1 |>.trans_eq' (by ring))
          have hzero : (∑ n_R ∈ Finset.Icc 1 ⌊2 * N_dy⌋₊,
              (stage2WeightB M_dy (η - ζ / 2) (m_L : ℝ) *
                crossCuspExp (((b_eff : ℝ) * (m_L : ℝ)) / (r_eff : ℝ))) *
              bilDiffCoeff (stage2WeightUnit (-ζ / 2)) W₁ W₂ B N_dy 0 0 scale p.1 p.2 n_R *
              geom 1 (g_k * g_kv * g_vv * p.1 * p.2) ε_kuz
                (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) m_L n_R) = 0 :=
            Finset.sum_eq_zero fun _ _ => by
              unfold stage2WeightB stage2WeightUnit; rw [hm0, Complex.ofReal_zero]; ring
          rw [hzero, norm_zero]; positivity
      refine (Finset.sum_le_sum hper_m).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      exact (mul_le_mul_of_nonneg_right (Nat.floor_le (show (0 : ℝ) ≤ 2 * M_dy by positivity))
        (show (0 : ℝ) ≤ (4 * B ^ 2) * (2001 * U_eff) by positivity)).trans_eq (by ring)
    have hPcard : ((PairsOf g_vv).card : ℝ) ≤ 9 * U_ref ^ 2 := by
      have hsub : PairsOf g_vv ⊆ (Finset.Icc 1 ⌊3 * U_ref⌋₊) ×ˢ (Finset.Icc 1 ⌊3 * U_ref⌋₊) := fun p hp => by
        have hpp := hP g_vv hg_vv p hp
        have h1 : (p.1 : ℝ) ≤ 3 * U_ref := by
          have ha : (g_vv : ℝ) * (p.1 : ℝ) ≤ 2 * V_eff := by exact_mod_cast hpp.2.1
          have hb : G_lo * (p.1 : ℝ) ≤ 2 * V_eff := (mul_le_mul_of_nonneg_right hgp.2.1 (Nat.cast_nonneg _)).trans ha
          have hc : (p.1 : ℝ) ≤ 2 * V_eff / G_lo := (le_div_iff₀ hGlo).mpr (by linarith)
          have hd : 2 * V_eff / G_lo ≤ 3 * (V_eff / G_hi) := by
            rw [show 3 * (V_eff / G_hi) = 3 * V_eff / G_hi by ring, div_le_div_iff₀ hGlo (by positivity)]
            nlinarith
          exact hc.trans (hd.trans (mul_le_mul_of_nonneg_left (le_max_right 1 _) (by norm_num)))
        have h2 : (p.2 : ℝ) ≤ 3 * U_ref := by
          have ha : (g_vv : ℝ) * (p.2 : ℝ) ≤ 2 * V_eff := by exact_mod_cast hpp.2.2.2
          have hb : G_lo * (p.2 : ℝ) ≤ 2 * V_eff := (mul_le_mul_of_nonneg_right hgp.2.1 (Nat.cast_nonneg _)).trans ha
          have hc : (p.2 : ℝ) ≤ 2 * V_eff / G_lo := (le_div_iff₀ hGlo).mpr (by linarith)
          have hd : 2 * V_eff / G_lo ≤ 3 * (V_eff / G_hi) := by
            rw [show 3 * (V_eff / G_hi) = 3 * V_eff / G_hi by ring, div_le_div_iff₀ hGlo (by positivity)]
            nlinarith
          exact hc.trans (hd.trans (mul_le_mul_of_nonneg_left (le_max_right 1 _) (by norm_num)))
        have hp1 : 1 ≤ p.1 := by
          have hmul : (g_vv : ℝ) * (p.1 : ℝ) = ((g_vv * p.1 : ℕ) : ℝ) := by push_cast; rfl
          exact_mod_cast (show (0 : ℝ) < (p.1 : ℝ) by nlinarith [hpp.1, hV1, hg_posR])
        have hp2 : 1 ≤ p.2 := by
          have hmul : (g_vv : ℝ) * (p.2 : ℝ) = ((g_vv * p.2 : ℕ) : ℝ) := by push_cast; rfl
          exact_mod_cast (show (0 : ℝ) < (p.2 : ℝ) by nlinarith [hpp.2.2.1, hV1, hg_posR])
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp1, Nat.le_floor h1⟩,
          Finset.mem_Icc.mpr ⟨hp2, Nat.le_floor h2⟩⟩
      calc ((PairsOf g_vv).card : ℝ) ≤ (((Finset.Icc 1 ⌊3 * U_ref⌋₊) ×ˢ (Finset.Icc 1 ⌊3 * U_ref⌋₊)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ = (⌊3 * U_ref⌋₊ : ℝ) * (⌊3 * U_ref⌋₊ : ℝ) := by
            rw [Finset.card_product, Nat.cast_mul, Nat.card_Icc, Nat.add_sub_cancel]
        _ ≤ (3 * U_ref) * (3 * U_ref) :=
            mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity)) (by positivity) (by positivity)
        _ = 9 * U_ref ^ 2 := by ring
    refine (Finset.sum_le_sum hper_p).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    calc ((PairsOf g_vv).card : ℝ) * (2 * M_dy * (4 * B ^ 2) * (2001 * U_eff))
        ≤ (9 * U_ref ^ 2) * (2 * M_dy * (4 * B ^ 2) * (2001 * U_eff)) :=
          mul_le_mul_of_nonneg_right hPcard (by positivity)
      _ = 144072 * U_ref ^ 2 * M_dy * B ^ 2 * U_eff := by ring
      _ ≤ 2000000 * U_ref ^ 2 * M_dy * B ^ 2 * U_eff := by gcongr; norm_num
  refine (Finset.sum_le_sum hper_g).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]; ring_nf; exact le_rfl

end MaynardPascadi.Part2Kuznetsov
end
