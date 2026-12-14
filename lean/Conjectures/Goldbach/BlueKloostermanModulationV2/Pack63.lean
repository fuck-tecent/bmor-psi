import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack05
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack11
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack22
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack32
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack34
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack39
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack41
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack47
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack51
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack55
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack56
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack57
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack59
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack60
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack61

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 63 of 64).
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/ChainKuzOpp2.lean (this project)
section
namespace BlueMod.FI.KuzOpp

noncomputable section

open MeasureTheory Set Filter
open Erdos287 Erdos287.KuznetsovRadial Erdos287.SpectralResolution Erdos287.MaassPoincare
  Erdos287.SpectralProbe
open scoped Topology ContDiff

lemma spectralOrder_eq (r : ℝ) :
    spectralOrder r = (thpar r : ℂ) + (tpar r : ℂ) * Complex.I := rfl

lemma cosh_order (r v : ℝ) :
    Complex.cosh (2 * spectralOrder r * (v : ℂ)) =
      ((Real.cosh (2 * thpar r * v) * Real.cos (2 * tpar r * v) : ℝ) : ℂ) := by
  have h1 : 2 * spectralOrder r * (v : ℂ) =
      ((2 * thpar r * v : ℝ) : ℂ) + ((2 * tpar r * v : ℝ) : ℂ) * Complex.I := by
    rw [spectralOrder_eq]; push_cast; ring
  have h0 : Real.sinh (2 * thpar r * v) * Real.sin (2 * tpar r * v) = 0 := by
    rcases le_total r (1 / 4) with h | h
    · have ht : tpar r = 0 := Real.sqrt_eq_zero'.mpr (by linarith)
      simp [ht]
    · have ht : thpar r = 0 := Real.sqrt_eq_zero'.mpr (by linarith)
      simp [ht]
  rw [h1, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 : (Real.sinh (2 * thpar r * v) : ℂ) * ((Real.sin (2 * tpar r * v) : ℂ) * Complex.I) = 0 := by
    rw [← mul_assoc, ← Complex.ofReal_mul, h0]; simp
  rw [h2, add_zero]
  push_cast; ring

lemma K_eq_kerK (r x : ℝ) :
    Erdos287.BesselTransform.K (2 * spectralOrder r) x = (kerK r x : ℂ) := by
  unfold Erdos287.BesselTransform.K kerK
  rw [integral_Ici_eq_integral_Ioi, ← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v _
  simp only [Erdos287.BesselTransform.kIntegrand, cosh_order, neg_mul]
  push_cast; ring

lemma diTestProfile_eq_multOpp {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]
    (q : C(KSpace, ℝ)) {ψ : ℝ → ℂ} (hψ : Continuous ψ) {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ P, ψ P ≠ 0 → l ≤ P ∧ P ≤ U) (r : KSpace) :
    diTestProfile q ψ r = multOpp ψ (q r) := by
  rw [diTestProfile_apply q hψ hl hcut r]
  unfold multOpp
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro P _
  simp only [K_eq_kerK]
  push_cast; ring

lemma dilateDITest_eq_dil (φ : ℝ → ℂ) (s : ℝ) :
    dilateDITest φ s = dil (inverseWatsonRoot s) φ := by
  funext x; simp only [dilateDITest, dil, Complex.real_smul]

def watsonMoment : ℝ := ∫ s : ℝ, (1 + |s|) ^ 6 * ‖watsonCutoffDensity s‖

lemma watsonMoment_nonneg : 0 ≤ watsonMoment := integral_nonneg (fun s => by positivity)

theorem cutoff_multiplier_bound {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]
    (q : C(KSpace, ℝ)) {φ : ℝ → ℂ} (hφ : Continuous φ) {l U D : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (hD : 1 ≤ D) {ρ : ℝ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hρ : ∀ r, 0 ≤ ρ r)
    (hmult : ∀ lam : ℝ, 1 ≤ lam → ∀ r : ℝ, 3 / 16 ≤ r → ‖multOpp (dil lam φ) r‖ ≤ B * lam ^ 6 * ρ r)
    (r : KSpace) (hr : 3 / 16 ≤ q r) :
    ‖cutoffDITestProfile q φ D r‖ ≤ watsonMoment * B * ρ (q r) := by
  have hi := integrable_kTestProfile_dilation_average q hφ hl hcut D
  rw [cutoffDITestProfile_eq_dilation_average q hφ hl hcut (by linarith), ← integral_smul]
  have htwo : (fun s : ℝ => (2 : ℝ) • (watsonCutoffDensity s •
      kTestProfile (doubleOrderCoordinate q) (dilateDITest φ (s / D)))) =
      fun s : ℝ => watsonCutoffDensity s • diTestProfile q (dilateDITest φ (s / D)) := by
    funext s
    exact smul_comm _ _ _
  have hi2 := hi.smul (2 : ℝ)
  change Integrable (fun s : ℝ => (2 : ℝ) • (watsonCutoffDensity s •
    kTestProfile (doubleOrderCoordinate q) (dilateDITest φ (s / D)))) at hi2
  rw [htwo] at hi2
  rw [htwo, ContinuousMap.integral_apply hi2]
  set C := B * ρ (q r) with hCdef
  have hC : 0 ≤ C := mul_nonneg hB (hρ _)
  calc
    _ ≤ ∫ s : ℝ, ((1 + |s|) ^ 6 * ‖watsonCutoffDensity s‖) * C := by
      apply norm_integral_le_of_norm_le ((watsonCutoffDensity_polynomial_integrable 6).mul_const C)
      apply Eventually.of_forall
      intro s
      simp only [ContinuousMap.smul_apply, norm_mul, smul_eq_mul]
      have hroot := inverseWatsonRoot_pos (s / D)
      have hb : ‖diTestProfile q (dilateDITest φ (s / D)) r‖ ≤
          C * inverseWatsonRoot (s / D) ^ 6 := by
        rw [diTestProfile_eq_multOpp q (dilateDITest_continuous hφ (s / D)) (mul_pos hl hroot)
          (dilateDITest_support hcut (s / D)) r, dilateDITest_eq_dil]
        have h := hmult (inverseWatsonRoot (s / D)) (inverseWatsonRoot_ge_one _) (q r) hr
        calc _ ≤ _ := h
          _ = C * inverseWatsonRoot (s / D) ^ 6 := by rw [hCdef]; ring
      have hp := pow_le_pow_left₀ hroot.le (inverseWatsonRoot_div_le hD s) 6
      calc
        _ ≤ ‖watsonCutoffDensity s‖ * (C * inverseWatsonRoot (s / D) ^ 6) :=
          mul_le_mul_of_nonneg_left hb (norm_nonneg _)
        _ ≤ ‖watsonCutoffDensity s‖ * (C * (1 + |s|) ^ 6) := by gcongr
        _ = _ := by ring
    _ = _ := by rw [integral_mul_const, hCdef]; unfold watsonMoment; ring

theorem weighted_cs {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (L : H →L[ℂ] H) (hL : IsSelfAdjoint L) (F : C(spectrum ℝ L, ℂ)) (ρ : ℝ → ℝ)
    (hρm : Measurable ρ) (hρ0 : ∀ r, 0 ≤ ρ r) (hρ1 : ∀ r, ρ r ≤ 1) {κ : ℝ} (hκ : 0 ≤ κ) (u v : H)
    (hu : ∀ᵐ r ∂scalarMeasure L hL u, ‖F r‖ ≤ κ * ρ r)
    (hv : ∀ᵐ r ∂scalarMeasure L hL v, ‖F r‖ ≤ κ * ρ r) :
    ‖Inner.inner ℂ u (complexContinuousCalculus L hL F v)‖ ≤
      κ * Real.sqrt (∫ r, ρ r ∂scalarMeasure L hL u) *
        Real.sqrt (∫ r, ρ r ∂scalarMeasure L hL v) := by
  set a := ∫ r, ρ r ∂scalarMeasure L hL u with ha_def
  set b := ∫ r, ρ r ∂scalarMeasure L hL v with hb_def
  set c := (scalarMeasure L hL u).real univ with hc_def
  set d := (scalarMeasure L hL v).real univ with hd_def
  set X := ‖Inner.inner ℂ u (complexContinuousCalculus L hL F v)‖ with hX_def
  have ha : 0 ≤ a := integral_nonneg (fun r => hρ0 _)
  have hb : 0 ≤ b := integral_nonneg (fun r => hρ0 _)
  have hint : ∀ (w : H) (ε : ℝ), 0 < ε → (∀ᵐ r ∂scalarMeasure L hL w, ‖F r‖ ≤ κ * ρ r) →
      ∫ r, (‖F r‖ / (κ + ε) + ε) ∂scalarMeasure L hL w ≤
        (∫ r, ρ r ∂scalarMeasure L hL w) + ε * (scalarMeasure L hL w).real univ := by
    intro w ε hε hw
    have hκε : 0 < κ + ε := by linarith
    have hρi : Integrable (fun r : spectrum ℝ L => ρ r) (scalarMeasure L hL w) := by
      apply (integrable_const (1 : ℝ)).mono' (hρm.comp measurable_subtype_coe).aestronglyMeasurable
      apply Eventually.of_forall
      intro r
      simp only [Function.comp_apply, Real.norm_eq_abs]
      rw [abs_of_nonneg (hρ0 _)]
      exact hρ1 _
    have hFc : Continuous (fun r : spectrum ℝ L => ‖F r‖ / (κ + ε) + ε) := by fun_prop
    have hFi : Integrable (fun r : spectrum ℝ L => ‖F r‖ / (κ + ε) + ε) (scalarMeasure L hL w) :=
      hFc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc
      _ ≤ ∫ r, (ρ r + ε) ∂scalarMeasure L hL w := by
        apply integral_mono_ae hFi (hρi.add (integrable_const ε))
        filter_upwards [hw] with r hr
        have h1 : ‖F r‖ / (κ + ε) ≤ ρ r := by
          rw [div_le_iff₀ hκε]
          nlinarith [hρ0 r]
        show ‖F r‖ / (κ + ε) + ε ≤ ρ r + ε
        linarith
      _ = _ := by
        rw [integral_add hρi (integrable_const ε), integral_const, smul_eq_mul, mul_comm]
  have key : ∀ ε : ℝ, 0 < ε → X ^ 2 ≤ (κ + ε) ^ 2 * ((a + ε * c) * (b + ε * d)) := by
    intro ε hε
    have hκε : 0 < κ + ε := by linarith
    let s : C(spectrum ℝ L, ℝ) := ⟨fun r => Real.sqrt (‖F r‖ / (κ + ε) + ε), by fun_prop⟩
    have hs : ∀ r, 0 < s r := fun r => Real.sqrt_pos.mpr (by positivity)
    have hsq : ∀ r, s r ^ 2 = ‖F r‖ / (κ + ε) + ε := fun r => Real.sq_sqrt (by positivity)
    have hpoint : ∀ᵐ r ∂scalarMeasure L hL v, ‖F r‖ ≤ (κ + ε) * s r * s r := by
      apply Eventually.of_forall
      intro r
      rw [mul_assoc, ← sq, hsq, mul_add, mul_div_cancel₀ _ hκε.ne']
      nlinarith
    have h := complexContinuousCalculus_weighted_cauchy L hL F s s hs u v hpoint
    have hsu : ∫ r, s r ^ 2 ∂scalarMeasure L hL u ≤ a + ε * c := by
      simp only [hsq]; exact hint u ε hε hu
    have hsv : ∫ r, s r ^ 2 ∂scalarMeasure L hL v ≤ b + ε * d := by
      simp only [hsq]; exact hint v ε hε hv
    have hsu0 : 0 ≤ ∫ r, s r ^ 2 ∂scalarMeasure L hL u := integral_nonneg (fun r => sq_nonneg _)
    have hsv0 : 0 ≤ ∫ r, s r ^ 2 ∂scalarMeasure L hL v := integral_nonneg (fun r => sq_nonneg _)
    calc
      X ^ 2 ≤ (κ + ε) ^ 2 * (∫ r, s r ^ 2 ∂scalarMeasure L hL u) *
          ∫ r, s r ^ 2 ∂scalarMeasure L hL v := h
      _ ≤ (κ + ε) ^ 2 * (a + ε * c) * (b + ε * d) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hsu (sq_nonneg _)) hsv hsv0
        exact mul_nonneg (sq_nonneg _) (hsu0.trans hsu)
      _ = _ := by ring
  have hlim : Tendsto (fun ε : ℝ => (κ + ε) ^ 2 * ((a + ε * c) * (b + ε * d))) (𝓝[>] 0)
      (𝓝 (κ ^ 2 * (a * b))) := by
    have hcont : Continuous (fun ε : ℝ => (κ + ε) ^ 2 * ((a + ε * c) * (b + ε * d))) := by
      fun_prop
    have h0 := hcont.tendsto 0
    simp only [add_zero, zero_mul] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hX2 : X ^ 2 ≤ κ ^ 2 * (a * b) :=
    ge_of_tendsto hlim (eventually_nhdsWithin_of_forall (fun ε hε => key ε hε))
  have h1 : κ * Real.sqrt a * Real.sqrt b = Real.sqrt (κ ^ 2 * (a * b)) := by
    rw [Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq hκ, Real.sqrt_mul ha, mul_assoc]
  rw [h1]
  exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr hX2

lemma integral_band_scalar {N : ℕ} (hN : 0 < N) (T : ℝ) (u : Lp ℂ 2 (quotientArea N))
    (hu : surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u = u) {g : ℝ → ℝ}
    (hg : Measurable g) :
    ∫ r, g r ∂scalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T) u =
      ∫ r, g r ∂surfaceSpectralMeasure hN u := by
  have h : realScalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T) u =
      surfaceSpectralMeasure hN u :=
    surface_band_realScalarMeasure hN T u hu (bandLaplacian_isSelfAdjoint hN T)
  have h2 : ∫ r, g r ∂realScalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T) u =
      ∫ r, g r ∂scalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T) u :=
    integral_map measurable_subtype_coe.aemeasurable hg.aestronglyMeasurable
  exact h2.symm.trans (by rw [h])

theorem bandCoefficientVector_selberg_support {N : ℕ} (hN : 0 < N) (T : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    ∀ᵐ e : spectrum ℝ (bandLaplacian hN T) ∂scalarMeasure (bandLaplacian hN T)
      (bandLaplacian_isSelfAdjoint hN T) (bandCoefficientVector hN T I a hn0),
        (e : ℝ) ∈ Icc (3 / 16) T :=
  Erdos287.ClassicalDI.Selberg.bandCoefficientVector_selberg_support hN T I a hn0

lemma bcv_eq_sum {N : ℕ} (hN : 0 < N) (T : ℝ) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) :
    bandCoefficientVector hN T I a hn0 =
      ∑ n ∈ I, if h : n ≠ 0 then a n • bandRadialCoefficient hN T n h else 0 := by
  unfold bandCoefficientVector
  rw [← Finset.sum_coe_sort I]
  apply Finset.sum_congr rfl
  intro n _
  rw [dite_eq_left (hn0 n n.property)]

lemma bcv_singleton {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (hn : n ≠ 0)
    (h : ∀ k ∈ ({n} : Finset ℤ), k ≠ 0) :
    bandCoefficientVector hN T {n} one h = bandRadialCoefficient hN T n hn := by
  rw [bcv_eq_sum, Finset.sum_singleton, dite_eq_left hn]
  simp [one]

lemma bcv_jSet {N : ℕ} (hN : 0 < N) (T : ℝ) (I : Finset ℕ) (b : ℕ → ℂ)
    (h : ∀ n ∈ jSet I, n ≠ 0) :
    bandCoefficientVector hN T (jSet I) (jCoef b) h =
      ∑ j ∈ I, b j • (if hj : ((j : ℕ) : ℤ) ≠ 0 then bandRadialCoefficient hN T j hj else 0) := by
  rw [bcv_eq_sum, jSet, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : ((j : ℕ) : ℤ) = 0
  · have hj' : (Nat.castEmbedding j : ℤ) = 0 := by simpa using hj
    rw [dite_eq_right (not_not.mpr hj'), dite_eq_right (not_not.mpr hj), smul_zero]
  · have hj' : (Nat.castEmbedding j : ℤ) ≠ 0 := by simpa using hj
    rw [dite_eq_left hj', dite_eq_left hj]
    simp [jCoef]

lemma jSet_ne_zero (I : Finset ℕ) (hI : ∀ j ∈ I, 0 < j) : ∀ n ∈ jSet I, n ≠ 0 := by
  intro n hn
  simp only [jSet, Finset.mem_map, Nat.castEmbedding_apply] at hn
  obtain ⟨j, hj, rfl⟩ := hn
  have := hI j hj
  omega

lemma surface_bcv_level {N N' : ℕ} (e : N = N') (hN : 0 < N) (hN' : 0 < N') (T : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (h : ∀ n ∈ I, n ≠ 0) :
    surfaceSpectralMeasure hN (bandCoefficientVector hN T I a h) =
      surfaceSpectralMeasure hN' (bandCoefficientVector hN' T I a h) := by
  subst e; rfl

lemma specModel_mu {R N : ℕ} (e : N = R) (hN : 0 < N) (I : Finset ℤ) (a : ℤ → ℂ)
    (h : ∀ n ∈ I, n ≠ 0) (U : ℝ) :
    specModel.μ R I a U = surfaceSpectralMeasure hN (bandCoefficientVector hN U I a h) := by
  have hR : 0 < R := e ▸ hN
  show repoMu R I a U = _
  rw [repoMu, dite_eq_left ⟨hR, h⟩]
  exact surface_bcv_level e.symm _ _ _ _ _ _

lemma operatorCoordinate_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : H →L[ℂ] H) (r : spectrum ℝ M) : operatorCoordinate M r = (r : ℝ) := rfl

theorem cs_cutoff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) {φ : ℝ → ℂ} (hφ : Continuous φ) {l U D : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (hD : 1 ≤ D) {ρ : ℝ → ℝ} (hρm : Measurable ρ)
    (hρ0 : ∀ r, 0 ≤ ρ r) (hρ1 : ∀ r, ρ r ≤ 1) {B : ℝ} (hB : 0 ≤ B)
    (hmult : ∀ lam : ℝ, 1 ≤ lam → ∀ r : ℝ, 3 / 16 ≤ r → ‖multOpp (dil lam φ) r‖ ≤ B * lam ^ 6 * ρ r)
    (u v : H) (hu : ∀ᵐ r : spectrum ℝ M ∂scalarMeasure M hM u, 3 / 16 ≤ (r : ℝ))
    (hv : ∀ᵐ r : spectrum ℝ M ∂scalarMeasure M hM v, 3 / 16 ≤ (r : ℝ)) :
    ‖Inner.inner ℂ u (complexContinuousCalculus M hM (cutoffDITestProfile (operatorCoordinate M) φ D) v)‖ ≤
      watsonMoment * B * Real.sqrt (∫ r, ρ r ∂scalarMeasure M hM u) *
        Real.sqrt (∫ r, ρ r ∂scalarMeasure M hM v) := by
  have hb : ∀ r : spectrum ℝ M, 3 / 16 ≤ (r : ℝ) →
      ‖cutoffDITestProfile (operatorCoordinate M) φ D r‖ ≤ watsonMoment * B * ρ r := by
    intro r hr
    have h := cutoff_multiplier_bound (operatorCoordinate M) hφ hl hcut hD hB hρ0 hmult r
      (by rw [operatorCoordinate_apply]; exact hr)
    rwa [operatorCoordinate_apply] at h
  exact weighted_cs M hM _ ρ hρm hρ0 hρ1 (mul_nonneg watsonMoment_nonneg hB) u v
    (hu.mono hb) (hv.mono hb)

lemma lin_tendsto {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : Type*}
    (s : Finset ι) (c : ι → ℂ) (x : ℕ → H) (T : ℕ → H →L[ℂ] H) (v : ℕ → H) (y : ℕ → ι → H)
    (g : ι → ℂ) (hv : ∀ k, v k = ∑ j ∈ s, c j • y k j)
    (h : ∀ j ∈ s, Tendsto (fun k => Inner.inner ℂ (x k) (T k (y k j))) atTop (𝓝 (g j))) :
    Tendsto (fun k => Inner.inner ℂ (x k) (T k (v k))) atTop (𝓝 (∑ j ∈ s, c j * g j)) := by
  have he : ∀ k, Inner.inner ℂ (x k) (T k (v k)) =
      ∑ j ∈ s, c j * Inner.inner ℂ (x k) (T k (y k j)) := by
    intro k
    rw [hv k, map_sum, inner_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, inner_smul_right]
  simp only [he]
  exact tendsto_finsetSum s (fun j hj => (h j hj).const_mul (c j))

lemma ae_of_measure_eq {α : Type*} [MeasurableSpace α] {μ ν : Measure α} (h : μ = ν)
    {p : α → Prop} (hp : ∀ᵐ x ∂ν, p x) : ∀ᵐ x ∂μ, p x := h ▸ hp

lemma integral_congr_measure {α : Type*} [MeasurableSpace α] {μ ν : Measure α} (h : μ = ν)
    (f : α → ℝ) : ∫ x, f x ∂μ = ∫ x, f x ∂ν := h ▸ rfl

lemma bcv_attach {N : ℕ} (hN : 0 < N) (T : ℝ) (I : Finset ℕ) (b : ℕ → ℂ)
    (hI : ∀ j ∈ I, ((j : ℕ) : ℤ) ≠ 0) (h : ∀ n ∈ jSet I, n ≠ 0) :
    bandCoefficientVector hN T (jSet I) (jCoef b) h =
      ∑ j ∈ I.attach, b j • bandRadialCoefficient hN T (j : ℤ) (hI j j.2) := by
  rw [bcv_jSet, ← Finset.sum_attach I]
  apply Finset.sum_congr rfl
  intro j _
  rw [dite_eq_left (hI j j.2)]

end

end BlueMod.FI.KuzOpp
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/ChainKuzOpp.lean (this project)
section
namespace BlueMod.FI.KuzOpp

noncomputable section

open MeasureTheory Set Filter
open Erdos287 Erdos287.KuznetsovRadial Erdos287.SpectralResolution Erdos287.MaassPoincare
  Erdos287.SpectralProbe Erdos287.DoubleHeight
open scoped Topology ContDiff

theorem generic_bound {N : ℕ} (hN : 0 < N) (I : Finset ℕ) (b : ℕ → ℂ) {φ : ℝ → ℂ}
    (hφ : Continuous φ) {l U : ℝ} (hl : 0 < l) (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U)
    {ρ : ℝ → ℝ} (hρm : Measurable ρ) (hρ0 : ∀ r, 0 ≤ ρ r) (hρ1 : ∀ r, ρ r ≤ 1)
    {B ΛM ΛV : ℝ} (hB : 0 ≤ B)
    (hmult : ∀ lam : ℝ, 1 ≤ lam → ∀ r : ℝ, 3 / 16 ≤ r → ‖multOpp (dil lam φ) r‖ ≤ B * lam ^ 6 * ρ r)
    (hI : ∀ j ∈ I, ((j : ℕ) : ℤ) ≠ 0) (hI' : ∀ n ∈ jSet I, n ≠ 0)
    (X : ℕ → Lp ℂ 2 (quotientArea N))
    (hXsupp : ∀ k : ℕ, ∀ᵐ r : spectrum ℝ (bandLaplacian hN (k : ℝ)) ∂scalarMeasure
      (bandLaplacian hN (k : ℝ)) (bandLaplacian_isSelfAdjoint hN (k : ℝ)) (X k), 3 / 16 ≤ (r : ℝ))
    (hXmass : ∀ k : ℕ, ∫ r, ρ r ∂scalarMeasure (bandLaplacian hN (k : ℝ))
      (bandLaplacian_isSelfAdjoint hN (k : ℝ)) (X k) ≤ ΛM)
    (hV : ∀ k : ℕ, ∫ r, ρ r ∂surfaceSpectralMeasure hN
      (bandCoefficientVector hN (k : ℝ) (jSet I) (jCoef b) hI') ≤ ΛV)
    (G : (j : ℕ) → ((j : ℕ) : ℤ) ≠ 0 → ℝ → ℂ) (G' : (j : ℕ) → ((j : ℕ) : ℤ) ≠ 0 → ℂ)
    (htrace : ∀ j ∈ I, ∀ D : ℝ, 1 ≤ D → ∀ hj : ((j : ℕ) : ℤ) ≠ 0,
      Tendsto (fun k : ℕ => Inner.inner ℂ (X k)
        (complexContinuousCalculus (bandLaplacian hN (k : ℝ)) (bandLaplacian_isSelfAdjoint hN (k : ℝ))
          (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN (k : ℝ))) φ D)
          (bandRadialCoefficient hN (k : ℝ) (j : ℤ) hj))) atTop (𝓝 (G j hj D)))
    (hgeo : ∀ j ∈ I, ∀ hj : ((j : ℕ) : ℤ) ≠ 0, Tendsto (G j hj) atTop (𝓝 (G' j hj))) :
    ‖∑ j ∈ I.attach, b j * G' j (hI j j.2)‖ ≤ watsonMoment * B * Real.sqrt ΛM * Real.sqrt ΛV := by
  have hκ : 0 ≤ watsonMoment * B := mul_nonneg watsonMoment_nonneg hB
  have hDb : ∀ D : ℝ, 1 ≤ D → ‖∑ j ∈ I.attach, b j * G j (hI j j.2) D‖ ≤
      watsonMoment * B * Real.sqrt ΛM * Real.sqrt ΛV := by
    intro D hD
    have hlim := lin_tendsto I.attach (fun j => b j) X
      (fun k => complexContinuousCalculus (bandLaplacian hN (k : ℝ))
        (bandLaplacian_isSelfAdjoint hN (k : ℝ))
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN (k : ℝ))) φ D))
      (fun k => bandCoefficientVector hN (k : ℝ) (jSet I) (jCoef b) hI')
      (fun k j => bandRadialCoefficient hN (k : ℝ) (j : ℤ) (hI j j.2))
      (fun j => G j (hI j j.2) D)
      (fun k => bcv_attach hN (k : ℝ) I b hI hI')
      (fun j _ => htrace j j.2 D hD (hI j j.2))
    refine le_of_tendsto' hlim.norm (fun k => ?_)
    have hc := cs_cutoff (bandLaplacian hN (k : ℝ)) (bandLaplacian_isSelfAdjoint hN (k : ℝ)) hφ hl hcut
      hD hρm hρ0 hρ1 hB hmult (X k) (bandCoefficientVector hN (k : ℝ) (jSet I) (jCoef b) hI')
      (hXsupp k)
      ((bandCoefficientVector_selberg_support hN (k : ℝ) (jSet I) (jCoef b) hI').mono
        (fun r hr => hr.1))
    have hVk : ∫ r, ρ r ∂scalarMeasure (bandLaplacian hN (k : ℝ)) (bandLaplacian_isSelfAdjoint hN (k : ℝ))
        (bandCoefficientVector hN (k : ℝ) (jSet I) (jCoef b) hI') ≤ ΛV :=
      (integral_band_scalar hN (k : ℝ) _
        (bandCoefficientVector_projection hN (k : ℝ) (jSet I) (jCoef b) hI') hρm).trans_le (hV k)
    exact hc.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hXmass k)) hκ)
      (Real.sqrt_le_sqrt hVk) (Real.sqrt_nonneg _) (mul_nonneg hκ (Real.sqrt_nonneg _)))
  have hlimD : Tendsto (fun D => ∑ j ∈ I.attach, b j * G j (hI j j.2) D) atTop
      (𝓝 (∑ j ∈ I.attach, b j * G' j (hI j j.2))) :=
    tendsto_finsetSum I.attach (fun j _ => (hgeo j j.2 (hI j j.2)).const_mul (b j))
  exact le_of_tendsto hlimD.norm (eventually_atTop.mpr ⟨1, hDb⟩)

def fricke (R : ℕ) : CuspNormalizer.Data R 1 := ⟨0, -1, 1, 0, by norm_num⟩

theorem kuz_mixed {R m : ℕ} (hR : 1 < R) (hm : 0 < m) (I : Finset ℕ) (hI0 : ∀ j ∈ I, 0 < j)
    (b : ℕ → ℂ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) {l U : ℝ} (hl : 0 < l) (hlU : l ≤ U)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U)
    {ρ : ℝ → ℝ} (hρm : Measurable ρ) (hρ0 : ∀ r, 0 ≤ ρ r) (hρ1 : ∀ r, ρ r ≤ 1)
    {B ΛM ΛV : ℝ} (hB : 0 ≤ B)
    (hmult : ∀ lam : ℝ, 1 ≤ lam → ∀ r : ℝ, 3 / 16 ≤ r → ‖multOpp (dil lam φ) r‖ ≤ B * lam ^ 6 * ρ r)
    (hM : ∀ U : ℝ, ∫ r, ρ r ∂(specModel.μ R {-(m : ℤ)} one U) ≤ ΛM)
    (hV : ∀ U : ℝ, ∫ r, ρ r ∂(specModel.μ R (jSet I) (jCoef b) U) ≤ ΛV) :
    ‖geo (-1) R m I b φ‖ ≤ watsonMoment * B * Real.sqrt ΛM * Real.sqrt ΛV := by
  have hu0 : 0 < R := by omega
  have hN : 0 < R * 1 := Nat.mul_pos hu0 one_pos
  have hm0 : (-(m : ℤ)) ≠ 0 := by omega
  have hmneg : (-(m : ℤ)) < 0 := by omega
  have hI : ∀ j ∈ I, ((j : ℕ) : ℤ) ≠ 0 := fun j hj => by have := hI0 j hj; omega
  have hI' := jSet_ne_zero I hI0
  have hsingle : ∀ k ∈ ({-(m : ℤ)} : Finset ℤ), k ≠ 0 := by
    intro k hk
    rw [Finset.mem_singleton] at hk
    rw [hk]
    exact hm0
  have hgeo : geo (-1) R m I b φ =
      ∑ j ∈ I.attach, b j * mixedPhysicalGeometricSum hu0 one_pos (hI j j.2) hm0 hl φ := by
    unfold geo
    rw [← Finset.sum_attach I]
    apply Finset.sum_congr rfl
    intro j _
    rw [geoJ_eq_mixed hu0 hm0 (hI j j.2) hl hcut]
  rw [hgeo]
  have hU : ∀ k : ℕ, scalarMeasure (bandLaplacian hN (k : ℝ)) (bandLaplacian_isSelfAdjoint hN (k : ℝ))
      (CuspTransport.unitary (fricke R) hu0 (bandRadialCoefficient hN (k : ℝ) (-(m : ℤ)) hm0)) =
      scalarMeasure (bandLaplacian hN (k : ℝ)) (bandLaplacian_isSelfAdjoint hN (k : ℝ))
        (bandCoefficientVector hN (k : ℝ) {-(m : ℤ)} one hsingle) := fun k =>
    (band_scalarMeasure_unitary (fricke R) hu0 one_pos (k : ℝ) (bandLaplacian_isSelfAdjoint hN (k : ℝ))
      _ (bandRadialCoefficient_projection hN (k : ℝ) _ hm0)).trans
      (congrArg (scalarMeasure (bandLaplacian hN (k : ℝ)) (bandLaplacian_isSelfAdjoint hN (k : ℝ)))
        (bcv_singleton hN (k : ℝ) (-(m : ℤ)) hm0 hsingle).symm)
  have hMb : ∀ k : ℕ, ∫ r, ρ r ∂surfaceSpectralMeasure hN
      (bandCoefficientVector hN (k : ℝ) {-(m : ℤ)} one hsingle) ≤ ΛM := by
    intro k
    rw [← specModel_mu (mul_one R) hN]
    exact hM k
  have hVb : ∀ k : ℕ, ∫ r, ρ r ∂surfaceSpectralMeasure hN
      (bandCoefficientVector hN (k : ℝ) (jSet I) (jCoef b) hI') ≤ ΛV := by
    intro k
    rw [← specModel_mu (mul_one R) hN]
    exact hV k
  exact generic_bound hN I b hφ.continuous hl hcut hρm hρ0 hρ1 hB hmult hI hI'
    (fun k => CuspTransport.unitary (fricke R) hu0 (bandRadialCoefficient hN (k : ℝ) (-(m : ℤ)) hm0))
    (fun k => ae_of_measure_eq (hU k)
      ((bandCoefficientVector_selberg_support hN (k : ℝ) _ one hsingle).mono (fun r hr => hr.1)))
    (fun k => (integral_congr_measure (hU k) (fun r => ρ r)).trans_le
      ((integral_band_scalar hN (k : ℝ) _
        (bandCoefficientVector_projection hN (k : ℝ) _ one hsingle) hρm).trans_le (hMb k)))
    hVb
    (fun j hj D => mixedCutoffGeometricSum hu0 one_pos hj hm0 hl φ D)
    (fun j hj => mixedPhysicalGeometricSum hu0 one_pos hj hm0 hl φ)
    (fun j hj D hD _ => nAtiveDI_mixed_cutoff_trace (fricke R) hR one_pos
      (by have := hI0 j hj; omega) hmneg hφ hl hlU (by linarith) hcut)
    (fun j _ hj0 => mixedCutoffGeometricSum_tendsto hu0 one_pos hj0 hm0 hφ.continuous hl hcut)

theorem kuz_ord {m : ℕ} (hm : 0 < m) (I : Finset ℕ) (hI0 : ∀ j ∈ I, 0 < j)
    (b : ℕ → ℂ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) {l U : ℝ} (hl : 0 < l) (hlU : l ≤ U)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U)
    {ρ : ℝ → ℝ} (hρm : Measurable ρ) (hρ0 : ∀ r, 0 ≤ ρ r) (hρ1 : ∀ r, ρ r ≤ 1)
    {B ΛM ΛV : ℝ} (hB : 0 ≤ B)
    (hmult : ∀ lam : ℝ, 1 ≤ lam → ∀ r : ℝ, 3 / 16 ≤ r → ‖multOpp (dil lam φ) r‖ ≤ B * lam ^ 6 * ρ r)
    (hM : ∀ U : ℝ, ∫ r, ρ r ∂(specModel.μ 1 {-(m : ℤ)} one U) ≤ ΛM)
    (hV : ∀ U : ℝ, ∫ r, ρ r ∂(specModel.μ 1 (jSet I) (jCoef b) U) ≤ ΛV) :
    ‖geo (-1) 1 m I b φ‖ ≤ watsonMoment * B * Real.sqrt ΛM * Real.sqrt ΛV := by
  have hN : 0 < 1 := one_pos
  have hm0 : (-(m : ℤ)) ≠ 0 := by omega
  have hmneg : (-(m : ℤ)) < 0 := by omega
  have hI : ∀ j ∈ I, ((j : ℕ) : ℤ) ≠ 0 := fun j hj => by have := hI0 j hj; omega
  have hI' := jSet_ne_zero I hI0
  have hsingle : ∀ k ∈ ({-(m : ℤ)} : Finset ℤ), k ≠ 0 := by
    intro k hk
    rw [Finset.mem_singleton] at hk
    rw [hk]
    exact hm0
  have hgeo : geo (-1) 1 m I b φ =
      ∑ j ∈ I.attach, b j * ordinaryPhysicalGeometricSum 1 (hI j j.2) hm0 hl φ := by
    unfold geo
    rw [← Finset.sum_attach I]
    apply Finset.sum_congr rfl
    intro j _
    rw [geoJ_eq_ord hm0 (hI j j.2) hl hcut]
  rw [hgeo]
  have hU : ∀ k : ℕ, scalarMeasure (bandLaplacian hN (k : ℝ)) (bandLaplacian_isSelfAdjoint hN (k : ℝ))
      (bandRadialCoefficient hN (k : ℝ) (-(m : ℤ)) hm0) =
      scalarMeasure (bandLaplacian hN (k : ℝ)) (bandLaplacian_isSelfAdjoint hN (k : ℝ))
        (bandCoefficientVector hN (k : ℝ) {-(m : ℤ)} one hsingle) := fun k =>
    congrArg (scalarMeasure (bandLaplacian hN (k : ℝ)) (bandLaplacian_isSelfAdjoint hN (k : ℝ)))
      (bcv_singleton hN (k : ℝ) (-(m : ℤ)) hm0 hsingle).symm
  have hMb : ∀ k : ℕ, ∫ r, ρ r ∂surfaceSpectralMeasure hN
      (bandCoefficientVector hN (k : ℝ) {-(m : ℤ)} one hsingle) ≤ ΛM := by
    intro k
    rw [← specModel_mu rfl hN]
    exact hM k
  have hVb : ∀ k : ℕ, ∫ r, ρ r ∂surfaceSpectralMeasure hN
      (bandCoefficientVector hN (k : ℝ) (jSet I) (jCoef b) hI') ≤ ΛV := by
    intro k
    rw [← specModel_mu rfl hN]
    exact hV k
  exact generic_bound hN I b hφ.continuous hl hcut hρm hρ0 hρ1 hB hmult hI hI'
    (fun k => bandRadialCoefficient hN (k : ℝ) (-(m : ℤ)) hm0)
    (fun k => ae_of_measure_eq (hU k)
      ((bandCoefficientVector_selberg_support hN (k : ℝ) _ one hsingle).mono (fun r hr => hr.1)))
    (fun k => (integral_congr_measure (hU k) (fun r => ρ r)).trans_le
      ((integral_band_scalar hN (k : ℝ) _
        (bandCoefficientVector_projection hN (k : ℝ) _ one hsingle) hρm).trans_le (hMb k)))
    hVb
    (fun j hj D => ordinaryCutoffGeometricSum 1 hj hm0 hl φ D)
    (fun j hj => ordinaryPhysicalGeometricSum 1 hj hm0 hl φ)
    (fun j hj D hD _ => nAtiveDI_ordinary_cutoff_trace hN
      (by have := hI0 j hj; omega) hmneg hφ hl hlU (by linarith) hcut)
    (fun j _ hj0 => ordinaryCutoffGeometricSum_tendsto 1 hj0 hm0 hφ.continuous hl hcut)

end

end BlueMod.FI.KuzOpp

namespace BlueMod.FI

open MeasureTheory Set
open scoped ContDiff

theorem kuzOpp_cs' : KuzOppCS specModel := by
  refine ⟨KuzOpp.watsonMoment + 1, by linarith [KuzOpp.watsonMoment_nonneg], ?_⟩
  intro R m I b φ ρ B ΛM ΛV hR hm hI hφ hsupp hρm hρ0 hρ1 hB hmult hM hV
  obtain ⟨l, u, hl, hsu⟩ := hsupp
  have hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ max l u := fun P hP =>
    ⟨(hsu hP).1, le_max_of_le_right (hsu hP).2⟩
  have hlU : l ≤ max l u := le_max_left l u
  have key : ‖geo (-1) R m I b φ‖ ≤ KuzOpp.watsonMoment * B * Real.sqrt ΛM * Real.sqrt ΛV := by
    rcases Nat.lt_or_ge 1 R with h1 | h1
    · exact KuzOpp.kuz_mixed h1 hm I hI b hφ hl hlU hcut hρm hρ0 hρ1 hB hmult hM hV
    · obtain rfl : R = 1 := by omega
      exact KuzOpp.kuz_ord hm I hI b hφ hl hlU hcut hρm hρ0 hρ1 hB hmult hM hV
  have h0 : 0 ≤ B * Real.sqrt ΛM * Real.sqrt ΛV :=
    mul_nonneg (mul_nonneg hB (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have he : (KuzOpp.watsonMoment + 1) * B * Real.sqrt ΛM * Real.sqrt ΛV =
      KuzOpp.watsonMoment * B * Real.sqrt ΛM * Real.sqrt ΛV + B * Real.sqrt ΛM * Real.sqrt ΛV := by ring
  rw [he]
  linarith

end BlueMod.FI
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/ChainBridgeWire.lean (this project)
section
namespace BlueMod.FI

open Sieve

theorem fiMassWindow : MassFixedWindow specModel :=
  massFixedWindow_of_parts specModel bMaassProbeBessel

theorem fiSieve_sum' : SieveSum specModel :=
  sieveSum_of_parts specModel bMaassProduct bMaassLevelRaise
    (maassClean_of_parts specModel bMaassSignSplit bMaassProbeBessel)

theorem fiSieve_hol' : SieveSumHol specModel :=
  sieveSumHol_of_parts specModel bHolPerWeight bHolLevelRaise
    (holCoherent_of_parts specModel bHolPeterssonCoherent)

theorem fiMass_fixed' : MassFixed specModel :=
  massFixed_of_parts specModel bMassProductFixed fiMassWindow

theorem fiMass_fixedHol' : MassFixedHol specModel :=
  massFixedHol_of_parts specModel bHolPeterssonCoherent bHolPerWeightFixed

end BlueMod.FI
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/InverseHolDict.lean (this project)
section
namespace BlueMod.FI

noncomputable section

namespace InvHol

open Erdos287.MaassPoincare (Modulus MixedModulus kloostermanSum mixedKloostermanSum mixedRealModulus)

lemma S_swap (N : ℕ) [NeZero N] (a b : ZMod N) (W : (ZMod N)ˣ) :
    BlueMod.S N b (a * (W : ZMod N)) = BlueMod.S N a (b * (W : ZMod N)) := by
  unfold BlueMod.S
  apply Fintype.sum_equiv ((Equiv.inv _).trans (Equiv.mulLeft W))
  intro u
  congr 1
  simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulLeft, Units.val_mul, mul_inv_rev, inv_inv]
  linear_combination (-(b * (u : ZMod N))) * Units.mul_inv W

lemma klSum_eq_S (c : ℕ) [NeZero c] (x y : ℤ) :
    kloostermanSum c x y = BlueMod.S c (x : ZMod c) (y : ZMod c) := rfl

lemma ordKl (m j c : ℕ) [NeZero c] : kloostermanSum c (j : ℤ) (m : ℤ) = klR 1 m ((1 : ℤ) * j) c := by
  rw [klSum_eq_S]
  unfold klR
  rw [dif_neg (NeZero.ne c)]
  have e1 : (((1 : ℤ) * (j : ℤ) : ℤ) : ZMod c) * ((1 : ℕ) : ZMod c)⁻¹ =
      (j : ZMod c) * ((1 : (ZMod c)ˣ) : ZMod c) := by simp
  have e2 : ((j : ℤ) : ZMod c) = (j : ZMod c) := Int.cast_natCast j
  have e3 : ((m : ℤ) : ZMod c) = (m : ZMod c) * ((1 : (ZMod c)ˣ) : ZMod c) := by simp
  rw [e1, e2, e3, S_swap]

lemma mixedKl_aux (N : ℕ) [NeZero N] (R m j : ℕ) (W : (ZMod N)ˣ) (hW : (R : ZMod N) * W = 1) :
    kloostermanSum N (j : ℤ) ((m : ℤ) * (((W : ZMod N).val : ℕ) : ℤ)) = klR R m ((1 : ℤ) * j) N := by
  rw [klSum_eq_S]
  unfold klR
  rw [dif_neg (NeZero.ne N), ZMod.inv_eq_of_mul_eq_one N _ _ hW]
  have h := S_swap N (m : ZMod N) (j : ZMod N) W
  simp only [Int.cast_natCast, Int.cast_mul, ZMod.natCast_zmod_val, Int.cast_one, one_mul]
  exact h

lemma mixedKl (R m j : ℕ) (q : MixedModulus R 1) :
    mixedKloostermanSum q (m : ℤ) (j : ℤ) = klR R m ((1 : ℤ) * j) q.val := by
  have hW : ((R : ℕ) : ZMod (1 * q.val)) *
      (((ZMod.unitOfIsCoprime (R : ℤ) q.property.2)⁻¹ : (ZMod (1 * q.val))ˣ) : ZMod (1 * q.val)) = 1 := by
    have h := Units.mul_inv (ZMod.unitOfIsCoprime (R : ℤ) q.property.2)
    rwa [ZMod.coe_unitOfIsCoprime, Int.cast_natCast] at h
  calc mixedKloostermanSum q (m : ℤ) (j : ℤ) = klR R m ((1 : ℤ) * j) (1 * q.val) :=
        mixedKl_aux (1 * q.val) R m j _ hW
    _ = klR R m ((1 : ℤ) * j) q.val := by rw [Nat.one_mul]

lemma neumannProjection_eq (φ : SlabTest) (z : ℂ) :
    BlueMod.SearsW.KuznetsovRadial.neumannProjection φ.toWin z = neumannPart φ.f z := by
  simp only [BlueMod.SearsW.KuznetsovRadial.neumannProjection, BlueMod.SearsW.KuznetsovRadial.neumannTerm,
    φ.toWin_physical, neumannPart, neumannTerm]

lemma sqrt_comm (m j : ℕ) : Real.sqrt ((m : ℝ) * j) = Real.sqrt ((j : ℝ) * m) := by rw [mul_comm]

lemma geoTerm_ord (φ : SlabTest) (m j : ℕ) (q : Modulus 1) :
    geoTerm 1 1 m j (fun x : ℝ => neumannPart φ.f (x : ℂ)) q.val =
      kloostermanSum q.val (j : ℤ) (m : ℤ) / (q.val : ℂ) *
        BlueMod.SearsW.KuznetsovRadial.neumannProjection φ.toWin
          (((4 * Real.pi * Real.sqrt ((j : ℝ) * m)) : ℂ) / (q.val : ℂ)) := by
  have hq0 : q.val ≠ 0 := q.property.1.ne'
  unfold geoTerm
  rw [if_pos ⟨hq0, Nat.coprime_one_right _⟩, ordKl, neumannProjection_eq]
  dsimp only
  have hx : ((xarg 1 m j q.val : ℝ) : ℂ) =
      ((4 * Real.pi * Real.sqrt ((j : ℝ) * m)) : ℂ) / (q.val : ℂ) := by
    unfold xarg
    rw [Nat.cast_one, Real.sqrt_one, mul_one, sqrt_comm]
    push_cast
    ring
  rw [hx, Nat.cast_one, Real.sqrt_one, mul_one]
  push_cast
  ring

lemma geoTerm_mixed (φ : SlabTest) (R m j : ℕ) (q : MixedModulus R 1) :
    geoTerm 1 R m j (fun x : ℝ => neumannPart φ.f (x : ℂ)) q.val =
      mixedKloostermanSum q (m : ℤ) (j : ℤ) / (mixedRealModulus q : ℂ) *
        BlueMod.SearsW.KuznetsovRadial.neumannProjection φ.toWin
          ((((4 * Real.pi * Real.sqrt ((j : ℝ) * m)) : ℝ) : ℂ) / (mixedRealModulus q : ℂ)) := by
  have hq0 : q.val ≠ 0 := by have := q.property.1; omega
  have hcop : q.val.Coprime R := by
    have h := Nat.isCoprime_iff_coprime.mp q.property.2
    rw [one_mul] at h
    exact h.symm
  have hmr : mixedRealModulus q = (q.val : ℝ) * Real.sqrt R := by
    unfold mixedRealModulus
    rw [Nat.one_mul, mul_comm]
  unfold geoTerm
  rw [if_pos ⟨hq0, hcop⟩, mixedKl, neumannProjection_eq, hmr]
  dsimp only
  have hx : ((xarg R m j q.val : ℝ) : ℂ) =
      (((4 * Real.pi * Real.sqrt ((j : ℝ) * m)) : ℝ) : ℂ) / (((q.val : ℝ) * Real.sqrt R : ℝ) : ℂ) := by
    unfold xarg
    rw [sqrt_comm, Complex.ofReal_div]
  rw [hx]
  push_cast
  ring

lemma summable_tsum_of_embed {α : Type*} (e : α → ℕ) (he : Function.Injective e) (G : ℕ → ℂ) (F : α → ℂ)
    (hGF : ∀ a, G (e a) = F a) (hzero : ∀ c, c ∉ Set.range e → G c = 0) (hF : Summable F) :
    Summable G ∧ ∑' c, G c = ∑' a, F a := by
  have hcomp : G ∘ e = F := funext hGF
  refine ⟨(he.summable_iff hzero).mp (by rw [hcomp]; exact hF), ?_⟩
  rw [← he.tsum_eq (f := G) ?_]
  · exact tsum_congr hGF
  · intro c hc
    by_contra h
    exact hc (hzero c h)

lemma summable_F_ord {a b : ℝ} (g : BlueMod.CRK.WinTest a b) (j m : ℕ) (hm : 0 < m) :
    Summable (fun q : Modulus 1 => kloostermanSum q.val (j : ℤ) (m : ℤ) / (q.val : ℂ) *
      BlueMod.SearsW.KuznetsovRadial.neumannProjection g
        (((4 * Real.pi * Real.sqrt ((j : ℝ) * m)) : ℂ) / (q.val : ℂ))) := by
  have hs := (BlueMod.SearsW.KuznetsovRadial.summable_norm_neumannArithmeticTerm g (N := 1) j m hm).of_norm
  refine hs.prod_symm.prod.congr fun q => ?_
  show ∑' k, BlueMod.SearsW.KuznetsovRadial.neumannArithmeticTerm g j m k q = _
  rw [BlueMod.SearsW.KuznetsovRadial.neumannProjection, ← tsum_mul_left]
  rfl

lemma summable_F_mixed {R : ℕ} (hR : 0 < R) {a b : ℝ} (g : BlueMod.CRK.WinTest a b) (j m : ℕ) (hm : 0 < m) :
    Summable (fun q : MixedModulus R 1 => mixedKloostermanSum q (m : ℤ) (j : ℤ) / (mixedRealModulus q : ℂ) *
      BlueMod.SearsW.KuznetsovRadial.neumannProjection g
        ((((4 * Real.pi * Real.sqrt ((j : ℝ) * m)) : ℝ) : ℂ) / (mixedRealModulus q : ℂ))) := by
  have hs := (BlueMod.SearsW.DoubleHeight.summable_norm_mixedNeumannArithmeticTerm hR Nat.one_pos g j m
    hm).of_norm
  refine hs.prod_symm.prod.congr fun q => ?_
  show ∑' k, BlueMod.SearsW.DoubleHeight.mixedNeumannArithmeticTerm g j m k q = _
  rw [BlueMod.SearsW.KuznetsovRadial.neumannProjection, ← tsum_mul_left]
  rfl

theorem col_ord (φ : SlabTest) {m j : ℕ} (hm : 0 < m) (hj : 0 < j) :
    Summable (geoTerm 1 1 m j (fun x : ℝ => neumannPart φ.f (x : ℂ))) ∧
      geoJ 1 1 m j (fun x : ℝ => neumannPart φ.f (x : ℂ)) =
        BlueMod.SearsW.KuznetsovRadial.neumannHolomorphicSpectrum φ.toWin 1 j m -
          (if j = m then BlueMod.SearsW.KuznetsovRadial.neumannDiagonal φ.toWin else 0) := by
  have hzero : ∀ c, c ∉ Set.range (fun q : Modulus 1 => q.val) →
      geoTerm 1 1 m j (fun x : ℝ => neumannPart φ.f (x : ℂ)) c = 0 := by
    intro c hc
    unfold geoTerm
    rw [if_neg]
    rintro ⟨hc0, -⟩
    exact hc ⟨⟨c, Nat.pos_of_ne_zero hc0, one_dvd c⟩, rfl⟩
  obtain ⟨hsum, htsum⟩ := summable_tsum_of_embed (fun q : Modulus 1 => q.val) Subtype.val_injective
    (geoTerm 1 1 m j (fun x : ℝ => neumannPart φ.f (x : ℂ))) _ (geoTerm_ord φ m j) hzero
    (summable_F_ord φ.toWin j m hm)
  refine ⟨hsum, ?_⟩
  rw [geoJ_eq_tsum, htsum, BlueMod.SearsW.KuznetsovRadial.neumannHolomorphicSpectrum_eq φ.toWin hj hm]
  ring

theorem col_mixed (φ : SlabTest) {R m j : ℕ} (hR : 1 < R) (hm : 0 < m) (hj : 0 < j)
    (A : Erdos287.CuspNormalizer.Data R 1) [NeZero (R * 1)] :
    Summable (geoTerm 1 R m j (fun x : ℝ => neumannPart φ.f (x : ℂ))) ∧
      geoJ 1 R m j (fun x : ℝ => neumannPart φ.f (x : ℂ)) =
        BlueMod.SearsW.DoubleHeight.mixedNeumannHolomorphicSpectrum A (by omega) φ.toWin j m := by
  have hzero : ∀ c, c ∉ Set.range (fun q : MixedModulus R 1 => q.val) →
      geoTerm 1 R m j (fun x : ℝ => neumannPart φ.f (x : ℂ)) c = 0 := by
    intro c hc
    unfold geoTerm
    rw [if_neg]
    rintro ⟨hc0, hcop⟩
    have hpos : 0 < 1 * c := by have := Nat.pos_of_ne_zero hc0; omega
    have hcop' : IsCoprime (R : ℤ) ((1 * c : ℕ) : ℤ) := by
      rw [Nat.isCoprime_iff_coprime, one_mul]
      exact hcop.symm
    exact hc ⟨⟨c, hpos, hcop'⟩, rfl⟩
  obtain ⟨hsum, htsum⟩ := summable_tsum_of_embed (fun q : MixedModulus R 1 => q.val) Subtype.val_injective
    (geoTerm 1 R m j (fun x : ℝ => neumannPart φ.f (x : ℂ))) _ (geoTerm_mixed φ R m j) hzero
    (summable_F_mixed (by omega) φ.toWin j m hm)
  refine ⟨hsum, ?_⟩
  rw [geoJ_eq_tsum, htsum,
    BlueMod.SearsW.DoubleHeight.mixedNeumannHolomorphicSpectrum_eq A hR Nat.one_pos φ.toWin hj hm]

end InvHol

end

end BlueMod.FI
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/InverseHol.lean (this project)
section
namespace BlueMod.FI

noncomputable section

namespace InvHol

open scoped ComplexConjugate
open Erdos287.HolomorphicSieve (Forms qCoefficient peterssonVector cuspTranslate)
open Erdos287.HolomorphicPoincare (nAtiveSpectralBasis NativeSpectralBasis spectralCoefficient)
open BlueMod.SearsW.KuznetsovRadial (neumannPeterssonWeight)


set_option maxHeartbeats 800000 in
lemma inner_mul_inner_swap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x y : E) :
    Inner.inner ℂ x y * Inner.inner ℂ y x = ((‖Inner.inner ℂ x y‖ ^ 2 : ℝ) : ℂ) := by
  rw [← inner_conj_symm y x, Complex.mul_conj', Complex.ofReal_pow]

set_option maxHeartbeats 800000 in
lemma norm_qCoefficient_eq {N k : ℕ} (h : Forms N k) {n : ℕ} (hn : 0 < n) :
    ‖qCoefficient h n‖ = (4 * Real.pi * n) ^ (((k - 1 : ℕ) : ℝ) / 2) * ‖spectralCoefficient h n‖ := by
  have hp : (0 : ℝ) < 4 * Real.pi * n := mul_pos (by positivity) (by exact_mod_cast hn)
  have hd : 0 < (4 * Real.pi * n) ^ (((k - 1 : ℕ) : ℝ) / 2) := Real.rpow_pos_of_pos hp _
  rw [spectralCoefficient, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
  field_simp

set_option maxHeartbeats 800000 in
lemma fricke_hasSum {u v w m : ℕ} [NeZero (u * v)] (A : Erdos287.CuspNormalizer.Data u v) (hu : 0 < u)
    (hw : 1 ≤ w) (hm : 0 < m) (B : NativeSpectralBasis (u * v) (2 * w)) :
    ∃ X : ℝ, HasSum (fun i => ‖spectralCoefficient (cuspTranslate A.inverse hu (B.forms i)) m‖ ^ 2) X ∧
      HasSum (fun i => ‖spectralCoefficient (B.forms i) m‖ ^ 2) X := by
  set P := Erdos287.HolomorphicPoincare.evenWeightCuspForm (N := u * v) hw hm with hP
  set s : ℝ := ((2 * w - 2).factorial : ℝ) / (4 * Real.pi * m) ^ (2 * w - 1) with hs
  set d : ℝ := (4 * Real.pi * m) ^ (((2 * w - 1 : ℕ) : ℝ) / 2) with hd
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hs0 : 0 < s := by rw [hs]; positivity
  have hd0 : 0 < d := Real.rpow_pos_of_pos (by positivity) _
  have hnorm : ∀ h : Forms (u * v) (2 * w),
      ‖Inner.inner ℂ (peterssonVector P) (peterssonVector h)‖ ^ 2 = (s * d) ^ 2 * ‖spectralCoefficient h m‖ ^ 2 := by
    intro h
    rw [Erdos287.HolomorphicPoincare.peterssonVector_inner_evenWeight_eq_qCoefficient hw hm h, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0, norm_qCoefficient_eq h hm]
    ring
  have hreal : ∀ {F : B.index → ℝ} {z : ℂ}, HasSum (fun i => ((F i : ℝ) : ℂ)) z → HasSum F z.re := by
    intro F z h
    have := Complex.reCLM.hasSum h
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using this
  have h1 : HasSum (fun i => (s * d) ^ 2 * ‖spectralCoefficient (B.forms i) m‖ ^ 2)
      (Inner.inner ℂ (peterssonVector P) (peterssonVector P)).re := by
    have h := B.hasSum_inner P P
    have e : (fun i => Inner.inner ℂ (peterssonVector P) (peterssonVector (B.forms i)) *
        Inner.inner ℂ (peterssonVector (B.forms i)) (peterssonVector P)) =
        fun i => (((s * d) ^ 2 * ‖spectralCoefficient (B.forms i) m‖ ^ 2 : ℝ) : ℂ) := by
      funext i
      rw [inner_mul_inner_swap, hnorm]
    rw [e] at h
    exact hreal h
  have h2 : HasSum (fun i => (s * d) ^ 2 *
      ‖spectralCoefficient (cuspTranslate A.inverse hu (B.forms i)) m‖ ^ 2)
      (Inner.inner ℂ (peterssonVector P) (peterssonVector P)).re := by
    have h := B.hasSum_inner (cuspTranslate A hu P) (cuspTranslate A hu P)
    rw [Erdos287.HolomorphicSieve.peterssonVector_inner_cuspTranslate A hu P P] at h
    have e : (fun i => Inner.inner ℂ (peterssonVector (cuspTranslate A hu P)) (peterssonVector (B.forms i)) *
        Inner.inner ℂ (peterssonVector (B.forms i)) (peterssonVector (cuspTranslate A hu P))) =
        fun i => (((s * d) ^ 2 * ‖spectralCoefficient (cuspTranslate A.inverse hu (B.forms i)) m‖ ^ 2 : ℝ) :
          ℂ) := by
      funext i
      rw [inner_mul_inner_swap,
        Erdos287.HolomorphicSieve.peterssonVector_inner_cuspTranslate_left A hu P (B.forms i), hnorm]
    rw [e] at h
    exact hreal h
  have hK : (s * d) ^ 2 ≠ 0 := by positivity
  refine ⟨(Inner.inner ℂ (peterssonVector P) (peterssonVector P)).re / (s * d) ^ 2, ?_, ?_⟩
  · have := h2.div_const ((s * d) ^ 2)
    refine this.congr_fun ?_
    intro i
    field_simp
  · have := h1.div_const ((s * d) ^ 2)
    refine this.congr_fun ?_
    intro i
    field_simp

set_option maxHeartbeats 800000 in
lemma sieve_summable {ι : Type*} {N w : ℕ} [NeZero N] (hw : 2 ≤ w) (f : ι → Forms N w)
    (hf : Orthonormal ℂ (fun i => peterssonVector (f i))) (I : Finset ℕ) (hI : ∀ n ∈ I, 0 < n) (b : ℕ → ℂ) :
    Summable fun i => ((w - 2).factorial : ℝ) * ‖∑ j ∈ I, b j * spectralCoefficient (f i) j‖ ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 2 := ⟨w - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  set P : ℝ := ((I.sup id : ℕ) : ℝ) + 1 with hP
  have hP0 : 0 < P := by positivity
  have hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P := by
    intro n hn
    have h1 : n ≤ I.sup id := Finset.le_sup (f := id) hn
    have h2 : (n : ℝ) ≤ ((I.sup id : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 : (0 : ℝ) ≤ ((I.sup id : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  exact summable_of_sum_le (fun i => by positivity)
    (fun S => BlueMod.CRK.hg_sieve_sum f hf I b hP0 hI hnP S)

set_option maxHeartbeats 800000 in
lemma perk {ι : Type*} {N w : ℕ} [NeZero N] (hw : 2 ≤ w) (f g : ι → Forms N w)
    (hf : Orthonormal ℂ (fun i => peterssonVector (f i))) (m : ℕ) (I : Finset ℕ) (hI : ∀ n ∈ I, 0 < n)
    (b : ℕ → ℂ) (hgs : Summable fun i => ((w - 2).factorial : ℝ) * ‖spectralCoefficient (g i) m‖ ^ 2) :
    ‖∑ j ∈ I, b j * ∑' i, ((w - 2).factorial : ℂ) *
        (spectralCoefficient (f i) j * conj (spectralCoefficient (g i) m))‖ ≤
      Real.sqrt (∑' i, ((w - 2).factorial : ℝ) * ‖spectralCoefficient (g i) m‖ ^ 2) *
        Real.sqrt (∑' i, ((w - 2).factorial : ℝ) * ‖∑ j ∈ I, b j * spectralCoefficient (f i) j‖ ^ 2) := by
  set c : ℝ := ((w - 2).factorial : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have gen : ∀ (I' : Finset ℕ) (b' : ℕ → ℂ), (∀ n ∈ I', 0 < n) →
      Summable (fun i => ‖((w - 2).factorial : ℂ) *
        ((∑ j ∈ I', b' j * spectralCoefficient (f i) j) * conj (spectralCoefficient (g i) m))‖) ∧
      ∑' i, ‖((w - 2).factorial : ℂ) *
        ((∑ j ∈ I', b' j * spectralCoefficient (f i) j) * conj (spectralCoefficient (g i) m))‖ ≤
        Real.sqrt (∑' i, c * ‖spectralCoefficient (g i) m‖ ^ 2) *
          Real.sqrt (∑' i, c * ‖∑ j ∈ I', b' j * spectralCoefficient (f i) j‖ ^ 2) := by
    intro I' b' hI'
    have hBs := sieve_summable hw f hf I' hI' b'
    have h := BlueMod.CRK.hg_cs_real c hc0 (fun i => ‖spectralCoefficient (g i) m‖)
      (fun i => ‖∑ j ∈ I', b' j * spectralCoefficient (f i) j‖) (fun _ => norm_nonneg _)
      (fun _ => norm_nonneg _) hgs _ (fun S => hBs.sum_le_tsum S (fun i _ => by positivity))
    have e : ∀ i, ‖((w - 2).factorial : ℂ) *
        ((∑ j ∈ I', b' j * spectralCoefficient (f i) j) * conj (spectralCoefficient (g i) m))‖ =
        c * (‖spectralCoefficient (g i) m‖ * ‖∑ j ∈ I', b' j * spectralCoefficient (f i) j‖) := by
      intro i
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_conj, hc]
      ring
    refine ⟨h.1.congr (fun i => (e i).symm), ?_⟩
    rw [tsum_congr e]
    exact h.2
  have hcol : ∀ j ∈ I, Summable fun i => b j * (((w - 2).factorial : ℂ) *
      (spectralCoefficient (f i) j * conj (spectralCoefficient (g i) m))) := by
    intro j hj
    have h := (gen {j} (fun _ => 1) (by simpa using hI j hj)).1
    simp only [Finset.sum_singleton, one_mul] at h
    exact h.of_norm.mul_left (b j)
  have hswap : ∑ j ∈ I, b j * ∑' i, ((w - 2).factorial : ℂ) *
        (spectralCoefficient (f i) j * conj (spectralCoefficient (g i) m)) =
      ∑' i, ((w - 2).factorial : ℂ) *
        ((∑ j ∈ I, b j * spectralCoefficient (f i) j) * conj (spectralCoefficient (g i) m)) := by
    calc _ = ∑ j ∈ I, ∑' i, b j * (((w - 2).factorial : ℂ) *
          (spectralCoefficient (f i) j * conj (spectralCoefficient (g i) m))) :=
          Finset.sum_congr rfl (fun j _ => tsum_mul_left.symm)
      _ = ∑' i, ∑ j ∈ I, b j * (((w - 2).factorial : ℂ) *
          (spectralCoefficient (f i) j * conj (spectralCoefficient (g i) m))) :=
          (Summable.tsum_finsetSum hcol).symm
      _ = _ := by
          refine tsum_congr fun i => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  rw [hswap]
  exact (norm_tsum_le_tsum_norm (gen I b hI).1).trans (gen I b hI).2

set_option maxHeartbeats 800000 in
lemma main_gen {N : ℕ} [NeZero N] (ι : ℕ → Type) (f g : ∀ k, ι k → Forms N (2 * (k + 1)))
    (hf : ∀ k, Orthonormal ℂ (fun i => peterssonVector (f k i)))
    (w : ℕ → ℂ) (m : ℕ) (I : Finset ℕ) (hI : ∀ j ∈ I, 0 < j) (b : ℕ → ℂ)
    (hcol : ∀ j ∈ I, Summable fun k => w k * BlueMod.CRK.hgCol f g j m k)
    (hgs : ∀ k, Summable fun i => ((2 * (k + 1) - 2).factorial : ℝ) * ‖spectralCoefficient (g k i) m‖ ^ 2)
    (M : ℕ → ℝ)
    (hM : ∀ k, ‖w k‖ * (Real.sqrt (∑' i, ((2 * (k + 1) - 2).factorial : ℝ) * ‖spectralCoefficient (g k i) m‖ ^ 2) *
        Real.sqrt (∑' i, ((2 * (k + 1) - 2).factorial : ℝ) *
          ‖∑ j ∈ I, b j * spectralCoefficient (f k i) j‖ ^ 2)) ≤ M k)
    (S : ℝ) (hS : ∀ Kh : ℕ, ∑ k ∈ Finset.range Kh, M k ≤ S) :
    ‖∑ j ∈ I, b j * ∑' k, w k * BlueMod.CRK.hgCol f g j m k‖ ≤ S := by
  have hswap : ∑ j ∈ I, b j * ∑' k, w k * BlueMod.CRK.hgCol f g j m k =
      ∑' k, w k * ∑ j ∈ I, b j * BlueMod.CRK.hgCol f g j m k := by
    calc _ = ∑ j ∈ I, ∑' k, b j * (w k * BlueMod.CRK.hgCol f g j m k) :=
          Finset.sum_congr rfl (fun j _ => tsum_mul_left.symm)
      _ = ∑' k, ∑ j ∈ I, b j * (w k * BlueMod.CRK.hgCol f g j m k) :=
          (Summable.tsum_finsetSum (fun j hj => (hcol j hj).mul_left (b j))).symm
      _ = _ := by
          refine tsum_congr fun k => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  rw [hswap]
  have hle : ∀ k, ‖w k * ∑ j ∈ I, b j * BlueMod.CRK.hgCol f g j m k‖ ≤ M k := by
    intro k
    rw [norm_mul]
    refine le_trans ?_ (hM k)
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact perk (by omega) (f k) (g k) (hf k) m I hI b (hgs k)
  have hM0 : ∀ k, 0 ≤ M k := fun k => (norm_nonneg _).trans (hle k)
  have hMs : Summable M := summable_of_sum_range_le hM0 hS
  have hs : Summable fun k => ‖w k * ∑ j ∈ I, b j * BlueMod.CRK.hgCol f g j m k‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hMs
  calc _ ≤ ∑' k, ‖w k * ∑ j ∈ I, b j * BlueMod.CRK.hgCol f g j m k‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' k, M k := Summable.tsum_le_tsum hle hs hMs
    _ ≤ S := Real.tsum_le_of_sum_range_le hM0 hS

set_option maxHeartbeats 800000 in
lemma summable_col_ord {a b : ℝ} (g : BlueMod.CRK.WinTest a b) {j m : ℕ} (hj : 0 < j) (hm : 0 < m) :
    Summable fun k => neumannPeterssonWeight g k *
      BlueMod.CRK.hgCol (N := 1) (fun k => (nAtiveSpectralBasis 1 (2 * (k + 1))).forms)
        (fun k => (nAtiveSpectralBasis 1 (2 * (k + 1))).forms) j m k := by
  have hs := (BlueMod.SearsW.KuznetsovRadial.summable_norm_neumannArithmeticTerm g (N := 1) j m hm).of_norm
  have hdiag : Summable (fun k => neumannPeterssonWeight g k * (if j = m then (1 : ℂ) else 0)) :=
    (BlueMod.SearsW.KuznetsovRadial.summable_norm_neumannPeterssonWeight g).of_norm.mul_right _
  have e : ∀ k, neumannPeterssonWeight g k * (if j = m then (1 : ℂ) else 0) +
      ∑' q : Erdos287.MaassPoincare.Modulus 1, BlueMod.SearsW.KuznetsovRadial.neumannArithmeticTerm g j m k q =
      neumannPeterssonWeight g k *
        BlueMod.CRK.hgCol (N := 1) (fun k => (nAtiveSpectralBasis 1 (2 * (k + 1))).forms)
          (fun k => (nAtiveSpectralBasis 1 (2 * (k + 1))).forms) j m k := by
    intro k
    have ht := Erdos287.HolomorphicPoincare.holomorphic_petersson_trace (N := 1) (by omega : 1 ≤ k + 1) hj hm
    have hq : ∑' q : Erdos287.MaassPoincare.Modulus 1,
        BlueMod.SearsW.KuznetsovRadial.neumannArithmeticTerm g j m k q =
        neumannPeterssonWeight g k * ∑' q : Erdos287.MaassPoincare.Modulus 1,
          Erdos287.MaassPoincare.kloostermanSum q.val j m *
            Erdos287.HolomorphicPoincare.normalizedBesselKernel (2 * (k + 1)) j m q.val := by
      rw [← tsum_mul_left]
      exact tsum_congr fun q =>
        (BlueMod.SearsW.KuznetsovRadial.neumannPeterssonWeight_mul_kernel g j m k q).symm
    rw [hq, ← mul_add, ← ht]
    rfl
  exact (hdiag.add hs.prod).congr e

set_option maxHeartbeats 800000 in
lemma summable_col_mixed {R : ℕ} (hR : 1 < R) [NeZero (R * 1)] (A : Erdos287.CuspNormalizer.Data R 1)
    {a b : ℝ} (g : BlueMod.CRK.WinTest a b) {j m : ℕ} (hj : 0 < j) (hm : 0 < m) :
    Summable fun k => neumannPeterssonWeight g k *
      BlueMod.CRK.hgCol (N := R * 1) (fun k => (nAtiveSpectralBasis (R * 1) (2 * (k + 1))).forms)
        (fun k i => cuspTranslate A.inverse (by omega) ((nAtiveSpectralBasis (R * 1) (2 * (k + 1))).forms i))
        j m k := by
  have hs := (BlueMod.SearsW.DoubleHeight.summable_norm_mixedNeumannArithmeticTerm (by omega : 0 < R)
    Nat.one_pos g j m hm).of_norm
  have e : ∀ k, ∑' q : Erdos287.MaassPoincare.MixedModulus R 1,
      BlueMod.SearsW.DoubleHeight.mixedNeumannArithmeticTerm g j m k q =
      neumannPeterssonWeight g k *
        BlueMod.CRK.hgCol (N := R * 1) (fun k => (nAtiveSpectralBasis (R * 1) (2 * (k + 1))).forms)
          (fun k i => cuspTranslate A.inverse (by omega) ((nAtiveSpectralBasis (R * 1) (2 * (k + 1))).forms i))
          j m k := by
    intro k
    have ht := Erdos287.HolomorphicPoincare.holomorphic_mixed_petersson_trace A hR Nat.one_pos
      (by omega : 1 ≤ k + 1) hj hm
    have hq : ∑' q : Erdos287.MaassPoincare.MixedModulus R 1,
        BlueMod.SearsW.DoubleHeight.mixedNeumannArithmeticTerm g j m k q =
        neumannPeterssonWeight g k * ∑' q : Erdos287.MaassPoincare.MixedModulus R 1,
          Erdos287.MaassPoincare.mixedKloostermanSum q m j *
            Erdos287.HolomorphicPoincare.normalizedBesselKernel (2 * (k + 1)) j m
              (Erdos287.MaassPoincare.mixedRealModulus q) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun q =>
        (BlueMod.SearsW.DoubleHeight.neumannPeterssonWeight_mul_mixed_kernel (by omega : 0 < R) g j m k q).symm
    rw [hq, ← ht]
    rfl
  exact hs.prod.congr e

set_option maxHeartbeats 800000 in
lemma neumannDiagonal_eq (φ : SlabTest) :
    BlueMod.SearsW.KuznetsovRadial.neumannDiagonal φ.toWin = -diagHol φ.f := by
  unfold BlueMod.SearsW.KuznetsovRadial.neumannDiagonal diagHol
  simp only [neumannPeterssonWeight, φ.toWin_physical]
  rw [← tsum_mul_left, ← tsum_neg]
  refine tsum_congr fun k => ?_
  have h : (-Complex.I) ^ (2 * (k + 1)) = -(-1 : ℂ) ^ k := by
    rw [pow_mul, neg_sq, Complex.I_sq, pow_succ]
    ring
  rw [h]
  ring

set_option maxHeartbeats 800000 in
lemma multHol_eq (f : ℝ → ℂ) (k : ℕ) :
    multHol f (2 * (k + 1)) = Erdos287.BesselTransform.holomorphicTransform f (2 * k + 1) := by
  unfold multHol Erdos287.BesselTransform.holomorphicTransform
  rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  congr 1
  funext x
  ring

set_option maxHeartbeats 800000 in
lemma norm_weight (φ : SlabTest) (k : ℕ) :
    ‖neumannPeterssonWeight φ.toWin k‖ = ((2 * k + 1 : ℕ) : ℝ) / Real.pi * ‖multHol φ.f (2 * (k + 1))‖ := by
  rw [neumannPeterssonWeight, norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_natCast, norm_neg,
    Complex.norm_I, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    φ.toWin_physical, multHol_eq]

set_option maxHeartbeats 800000 in
lemma hol_eq (R : ℕ) [NeZero R] (I : Finset ℤ) (a : ℤ → ℂ) (k : ℕ) :
    specModel.hol R I a (2 * (k + 1)) = ((2 * k + 1 : ℕ) : ℝ) *
      ∑' i : (nAtiveSpectralBasis R (2 * (k + 1))).index, ((2 * (k + 1) - 2).factorial : ℝ) *
        ‖∑ n ∈ I, a n * spectralCoefficient ((nAtiveSpectralBasis R (2 * (k + 1))).forms i) n.toNat‖ ^ 2 := by
  show repoHol R I a (2 * (k + 1)) = _
  unfold repoHol
  rw [dif_pos ⟨NeZero.pos R, by omega, ⟨k + 1, by ring⟩⟩, tsum_mul_left,
    show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  ring

set_option maxHeartbeats 800000 in
lemma sum_one_eq {N k : ℕ} (h : Forms N k) (m : ℕ) :
    ∑ n ∈ ({(m : ℤ)} : Finset ℤ), one n * spectralCoefficient h n.toNat = spectralCoefficient h m := by
  rw [Finset.sum_singleton, one, one_mul, Int.toNat_natCast]

set_option maxHeartbeats 800000 in
lemma sum_jSet_eq {N k : ℕ} (h : Forms N k) (I : Finset ℕ) (b : ℕ → ℂ) :
    ∑ n ∈ jSet I, jCoef b n * spectralCoefficient h n.toNat = ∑ j ∈ I, b j * spectralCoefficient h j := by
  unfold jSet jCoef
  rw [Finset.sum_map]
  simp only [Nat.castEmbedding_apply, Int.toNat_natCast]

set_option maxHeartbeats 800000 in
lemma weight_identity (φ : SlabTest) (k : ℕ) (A B hm hb : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hhm : hm = ((2 * k + 1 : ℕ) : ℝ) * A) (hhb : hb = ((2 * k + 1 : ℕ) : ℝ) * B) :
    ‖neumannPeterssonWeight φ.toWin k‖ * (Real.sqrt A * Real.sqrt B) =
      1 / Real.pi * (‖multHol φ.f (2 * (k + 1))‖ * (Real.sqrt hm * Real.sqrt hb)) := by
  have hc : (0 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [norm_weight, hhm, hhb, Real.sqrt_mul hc, Real.sqrt_mul hc]
  rw [show Real.sqrt ((2 * k + 1 : ℕ) : ℝ) * Real.sqrt A * (Real.sqrt ((2 * k + 1 : ℕ) : ℝ) * Real.sqrt B) =
      (Real.sqrt ((2 * k + 1 : ℕ) : ℝ) * Real.sqrt ((2 * k + 1 : ℕ) : ℝ)) * (Real.sqrt A * Real.sqrt B) by ring,
    Real.mul_self_sqrt hc]
  ring

end InvHol

open InvHol in
open scoped ComplexConjugate in
open Erdos287.HolomorphicSieve (Forms peterssonVector cuspTranslate) in
open Erdos287.HolomorphicPoincare (nAtiveSpectralBasis spectralCoefficient) in
open BlueMod.SearsW.KuznetsovRadial (neumannPeterssonWeight) in

theorem inv_holPart' : HolPartCS specModel := by
  refine ⟨1 / Real.pi, by positivity, ?_⟩
  intro R m I b φ hR hm hI
  by_cases hR1 : R = 1
  · subst hR1
    refine ⟨fun j hj => (col_ord φ hm (hI j hj)).1, ?_⟩
    intro S hS
    set f : ∀ k, (nAtiveSpectralBasis 1 (2 * (k + 1))).index → Forms 1 (2 * (k + 1)) :=
      fun k => (nAtiveSpectralBasis 1 (2 * (k + 1))).forms with hfdef
    have hgeo : geo 1 1 m I b (fun x : ℝ => neumannPart φ.f (x : ℂ)) - diagTerm 1 m I b φ.f =
        ∑ j ∈ I, b j * ∑' k, neumannPeterssonWeight φ.toWin k * BlueMod.CRK.hgCol f f j m k := by
      have hcols : ∀ j ∈ I, b j * geoJ 1 1 m j (fun x : ℝ => neumannPart φ.f (x : ℂ)) =
          b j * ∑' k, neumannPeterssonWeight φ.toWin k * BlueMod.CRK.hgCol f f j m k -
            b j * (if j = m then BlueMod.SearsW.KuznetsovRadial.neumannDiagonal φ.toWin else 0) := by
        intro j hj
        rw [(col_ord φ hm (hI j hj)).2, mul_sub]
        rfl
      unfold geo diagTerm
      rw [Finset.sum_congr rfl hcols, Finset.sum_sub_distrib]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', neumannDiagonal_eq, true_and]
      split_ifs <;> ring
    rw [hgeo]
    have hgs : ∀ k, Summable fun i => ((2 * (k + 1) - 2).factorial : ℝ) * ‖spectralCoefficient (f k i) m‖ ^ 2 := by
      intro k
      have h := sieve_summable (by omega : 2 ≤ 2 * (k + 1)) (f k)
        (nAtiveSpectralBasis 1 (2 * (k + 1))).orthonormal {m} (by simpa using hm) (fun _ => 1)
      simpa only [Finset.sum_singleton, one_mul] using h
    refine (main_gen (N := 1) _ f f (fun k => (nAtiveSpectralBasis 1 (2 * (k + 1))).orthonormal)
      (neumannPeterssonWeight φ.toWin) m I hI b (fun j hj => summable_col_ord φ.toWin (hI j hj) hm) hgs
      (fun k => 1 / Real.pi * (‖multHol φ.f (2 * (k + 1))‖ *
        (Real.sqrt (specModel.hol 1 {(m : ℤ)} one (2 * (k + 1))) *
          Real.sqrt (specModel.hol 1 (jSet I) (jCoef b) (2 * (k + 1)))))) ?_ (1 / Real.pi * S) ?_).trans
      (le_of_eq rfl)
    · intro k
      refine le_of_eq (weight_identity φ k _ _ _ _ (tsum_nonneg fun _ => by positivity)
        (tsum_nonneg fun _ => by positivity) ?_ ?_)
      · rw [hol_eq]
        simp only [sum_one_eq]
        rfl
      · rw [hol_eq]
        simp only [sum_jSet_eq]
        rfl
    · intro Kh
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h := hS Kh
      simpa only [show ∀ k : ℕ, 2 * k + 2 = 2 * (k + 1) from fun k => by ring] using h
  · have hR2 : 1 < R := by omega
    have : NeZero (R * 1) := ⟨by omega⟩
    have hR0 : 0 < R := by omega
    set A := BlueMod.Exc.frickeData R
    refine ⟨fun j hj => (col_mixed φ hR2 hm (hI j hj) A).1, ?_⟩
    intro S hS
    set f : ∀ k, (nAtiveSpectralBasis (R * 1) (2 * (k + 1))).index → Forms (R * 1) (2 * (k + 1)) :=
      fun k => (nAtiveSpectralBasis (R * 1) (2 * (k + 1))).forms with hfdef
    set g : ∀ k, (nAtiveSpectralBasis (R * 1) (2 * (k + 1))).index → Forms (R * 1) (2 * (k + 1)) :=
      fun k i => cuspTranslate A.inverse hR0 ((nAtiveSpectralBasis (R * 1) (2 * (k + 1))).forms i) with hgdef
    have hgeo : geo 1 R m I b (fun x : ℝ => neumannPart φ.f (x : ℂ)) - diagTerm R m I b φ.f =
        ∑ j ∈ I, b j * ∑' k, neumannPeterssonWeight φ.toWin k * BlueMod.CRK.hgCol f g j m k := by
      unfold geo diagTerm
      rw [if_neg (fun h => hR1 h.1), sub_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [(col_mixed φ hR2 hm (hI j hj) A).2]
      rfl
    rw [hgeo]
    have hfr : ∀ k, ∃ X : ℝ, HasSum (fun i => ‖spectralCoefficient (g k i) m‖ ^ 2) X ∧
        HasSum (fun i => ‖spectralCoefficient (f k i) m‖ ^ 2) X := fun k =>
      fricke_hasSum A hR0 (by omega : 1 ≤ k + 1) hm (nAtiveSpectralBasis (R * 1) (2 * (k + 1)))
    have hgs : ∀ k, Summable fun i => ((2 * (k + 1) - 2).factorial : ℝ) * ‖spectralCoefficient (g k i) m‖ ^ 2 :=
      fun k => (hfr k).choose_spec.1.summable.mul_left _
    have hgsum : ∀ k, ∑' i, ((2 * (k + 1) - 2).factorial : ℝ) * ‖spectralCoefficient (g k i) m‖ ^ 2 =
        ∑' i, ((2 * (k + 1) - 2).factorial : ℝ) * ‖spectralCoefficient (f k i) m‖ ^ 2 := by
      intro k
      rw [tsum_mul_left, tsum_mul_left, (hfr k).choose_spec.1.tsum_eq, (hfr k).choose_spec.2.tsum_eq]
    have hholR : ∀ (J : Finset ℤ) (a : ℤ → ℂ) (k : ℕ), specModel.hol R J a k = specModel.hol (R * 1) J a k := by
      intro J a k
      rw [Nat.mul_one]
    refine (main_gen (N := R * 1) _ f g (fun k => (nAtiveSpectralBasis (R * 1) (2 * (k + 1))).orthonormal)
      (neumannPeterssonWeight φ.toWin) m I hI b
      (fun j hj => summable_col_mixed hR2 A φ.toWin (hI j hj) hm) hgs
      (fun k => 1 / Real.pi * (‖multHol φ.f (2 * (k + 1))‖ *
        (Real.sqrt (specModel.hol R {(m : ℤ)} one (2 * (k + 1))) *
          Real.sqrt (specModel.hol R (jSet I) (jCoef b) (2 * (k + 1)))))) ?_ (1 / Real.pi * S) ?_).trans
      (le_of_eq rfl)
    · intro k
      refine le_of_eq (weight_identity φ k _ _ _ _ (tsum_nonneg fun _ => by positivity)
        (tsum_nonneg fun _ => by positivity) ?_ ?_)
      · rw [hgsum, hholR, hol_eq]
        simp only [sum_one_eq]
        rfl
      · rw [hholR, hol_eq]
        simp only [sum_jSet_eq]
        rfl
    · intro Kh
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h := hS Kh
      simpa only [show ∀ k : ℕ, 2 * k + 2 = 2 * (k + 1) from fun k => by ring] using h

end

end BlueMod.FI
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/InverseMaass.lean (this project)
section
namespace BlueMod.FI.InvMaass

noncomputable section

open MeasureTheory Set Filter
open Erdos287 Erdos287.KuznetsovRadial Erdos287.SpectralResolution Erdos287.MaassPoincare
  Erdos287.SpectralProbe
open scoped Topology ContDiff


set_option maxHeartbeats 800000 in
lemma radial_supp {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (hn : n ≠ 0) :
    ∀ᵐ r : spectrum ℝ (bandLaplacian hN T) ∂scalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
      (bandRadialCoefficient hN T n hn), 3 / 16 ≤ (r : ℝ) := by
  have hs : ∀ k ∈ ({n} : Finset ℤ), k ≠ 0 := by
    intro k hk
    rw [Finset.mem_singleton.mp hk]
    exact hn
  have h := (KuzOpp.bandCoefficientVector_selberg_support hN T {n} one hs).mono (fun r hr => hr.1)
  rwa [KuzOpp.bcv_singleton hN T n hn hs] at h

set_option maxHeartbeats 800000 in
lemma radial_mass {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (hn : n ≠ 0) (hs : ∀ k ∈ ({n} : Finset ℤ), k ≠ 0)
    {ρ : ℝ → ℝ} (hρm : Measurable ρ) :
    ∫ r, ρ r ∂scalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
      (bandRadialCoefficient hN T n hn) =
      ∫ r, ρ r ∂surfaceSpectralMeasure hN (bandCoefficientVector hN T {n} one hs) := by
  rw [← KuzOpp.bcv_singleton hN T n hn hs]
  exact KuzOpp.integral_band_scalar hN T _ (bandCoefficientVector_projection hN T _ one hs) hρm

set_option maxHeartbeats 800000 in
theorem same_bound {N : ℕ} (hN : 0 < N) (I : Finset ℕ) (b : ℕ → ℂ)
    {ρ : ℝ → ℝ} (hρm : Measurable ρ) (hρ0 : ∀ r, 0 ≤ ρ r) (hρ1 : ∀ r, ρ r ≤ 1)
    {κ ΛM ΛV : ℝ} (hκ : 0 ≤ κ)
    (hI : ∀ j ∈ I, ((j : ℕ) : ℤ) ≠ 0) (hI' : ∀ n ∈ jSet I, n ≠ 0)
    (F : ∀ k : ℕ, C(spectrum ℝ (bandLaplacian hN (k : ℝ)), ℂ))
    (hF : ∀ (k : ℕ) (r : spectrum ℝ (bandLaplacian hN (k : ℝ))), 3 / 16 ≤ (r : ℝ) → ‖F k r‖ ≤ κ * ρ r)
    (X : ℕ → Lp ℂ 2 (quotientArea N))
    (hXsupp : ∀ k : ℕ, ∀ᵐ r : spectrum ℝ (bandLaplacian hN (k : ℝ)) ∂scalarMeasure
      (bandLaplacian hN (k : ℝ)) (bandLaplacian_isSelfAdjoint hN (k : ℝ)) (X k), 3 / 16 ≤ (r : ℝ))
    (hXmass : ∀ k : ℕ, ∫ r, ρ r ∂scalarMeasure (bandLaplacian hN (k : ℝ))
      (bandLaplacian_isSelfAdjoint hN (k : ℝ)) (X k) ≤ ΛM)
    (hV : ∀ k : ℕ, ∫ r, ρ r ∂surfaceSpectralMeasure hN
      (bandCoefficientVector hN (k : ℝ) (jSet I) (jCoef b) hI') ≤ ΛV)
    (G : ℕ → ℂ)
    (htrace : ∀ j ∈ I, ∀ hj : ((j : ℕ) : ℤ) ≠ 0,
      Tendsto (fun k : ℕ => Inner.inner ℂ (X k)
        (complexContinuousCalculus (bandLaplacian hN (k : ℝ)) (bandLaplacian_isSelfAdjoint hN (k : ℝ)) (F k)
          (bandRadialCoefficient hN (k : ℝ) (j : ℤ) hj))) atTop (𝓝 (G j))) :
    ‖∑ j ∈ I.attach, b j * G j‖ ≤ κ * Real.sqrt ΛM * Real.sqrt ΛV := by
  have hlim := KuzOpp.lin_tendsto I.attach (fun j => b j) X
    (fun k => complexContinuousCalculus (bandLaplacian hN (k : ℝ))
      (bandLaplacian_isSelfAdjoint hN (k : ℝ)) (F k))
    (fun k => bandCoefficientVector hN (k : ℝ) (jSet I) (jCoef b) hI')
    (fun k j => bandRadialCoefficient hN (k : ℝ) (j : ℤ) (hI j j.2))
    (fun j => G j)
    (fun k => KuzOpp.bcv_attach hN (k : ℝ) I b hI hI')
    (fun j _ => htrace j j.2 (hI j j.2))
  refine le_of_tendsto' hlim.norm (fun k => ?_)
  have hc := KuzOpp.weighted_cs (bandLaplacian hN (k : ℝ)) (bandLaplacian_isSelfAdjoint hN (k : ℝ)) (F k) ρ
    hρm hρ0 hρ1 hκ (X k) (bandCoefficientVector hN (k : ℝ) (jSet I) (jCoef b) hI')
    ((hXsupp k).mono (fun r hr => hF k r hr))
    ((KuzOpp.bandCoefficientVector_selberg_support hN (k : ℝ) (jSet I) (jCoef b) hI').mono
      (fun r hr => hF k r hr.1))
  have hVk : ∫ r, ρ r ∂scalarMeasure (bandLaplacian hN (k : ℝ)) (bandLaplacian_isSelfAdjoint hN (k : ℝ))
      (bandCoefficientVector hN (k : ℝ) (jSet I) (jCoef b) hI') ≤ ΛV :=
    (KuzOpp.integral_band_scalar hN (k : ℝ) _
      (bandCoefficientVector_projection hN (k : ℝ) (jSet I) (jCoef b) hI') hρm).trans_le (hV k)
  exact hc.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hXmass k)) hκ)
    (Real.sqrt_le_sqrt hVk) (Real.sqrt_nonneg _) (mul_nonneg hκ (Real.sqrt_nonneg _)))

set_option maxHeartbeats 800000 in
lemma dil_one (f : ℝ → ℂ) : dil 1 f = f := by
  funext x
  simp [dil]

set_option maxHeartbeats 800000 in
lemma Fm_bound (φ : SlabTest) {ρ : ℝ → ℝ} {B : ℝ}
    (hmult : ∀ r : ℝ, 3 / 16 ≤ r → ‖multSame φ.f r‖ ≤ B * ρ r)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : H →L[ℂ] H)
    (r : spectrum ℝ M) (hr : 3 / 16 ≤ (r : ℝ)) :
    ‖Fm φ.toWin φ.ha M r‖ ≤ Real.pi / 2 * B * ρ r := by
  rw [Fm_apply, max_eq_left hr]
  have h := multSame_eq φ.toWin φ.ha hr
  rw [φ.toWin_physical] at h ⊢
  have e : tb φ.f r = ((Real.pi / 2 : ℝ) : ℂ) * multSame φ.f r := by
    rw [h]
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hmult r hr) (by positivity)

set_option maxHeartbeats 800000 in
theorem maass_ord {m : ℕ} (hm : 0 < m) (I : Finset ℕ) (hI0 : ∀ j ∈ I, 0 < j) (b : ℕ → ℂ) (φ : SlabTest)
    {ρ : ℝ → ℝ} (hρm : Measurable ρ) (hρ0 : ∀ r, 0 ≤ ρ r) (hρ1 : ∀ r, ρ r ≤ 1) {B ΛM ΛV : ℝ} (hB : 0 ≤ B)
    (hmult : ∀ r : ℝ, 3 / 16 ≤ r → ‖multSame φ.f r‖ ≤ B * ρ r)
    (hM : ∀ U : ℝ, ∫ r, ρ r ∂(specModel.μ 1 {(m : ℤ)} one U) ≤ ΛM)
    (hV : ∀ U : ℝ, ∫ r, ρ r ∂(specModel.μ 1 (jSet I) (jCoef b) U) ≤ ΛV) :
    ‖geo 1 1 m I b (fun x : ℝ => searsPart φ.f x) + diagTerm 1 m I b φ.f‖ ≤
      Real.pi / 2 * B * Real.sqrt ΛM * Real.sqrt ΛV := by
  have hN : 0 < 1 := one_pos
  set g := φ.toWin with hg
  have ha := φ.ha
  have hm0 : ((m : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have hI : ∀ j ∈ I, ((j : ℕ) : ℤ) ≠ 0 := fun j hj => by have := hI0 j hj; omega
  have hI' := KuzOpp.jSet_ne_zero I hI0
  have hsingle : ∀ k ∈ ({(m : ℤ)} : Finset ℤ), k ≠ 0 := by
    intro k hk
    rw [Finset.mem_singleton.mp hk]
    exact hm0
  set D : ℂ := BlueMod.SearsW.KuznetsovRadial.hankelSourceTransform g 1 / (2 * Real.pi : ℂ) with hD
  have hDe : D = diagHol φ.f := by rw [hD, hankel_diag, φ.toWin_physical]
  let G : ℕ → ℂ := fun j => -((if j = m then D else 0) +
    ∑' q : Modulus 1, ordinaryLinearGeometricTerm j m
      (fun x => g.physical x - BlueMod.SearsW.KuznetsovRadial.neumannProjection g x) q)
  have hbound := same_bound hN I b hρm hρ0 hρ1 (by positivity : 0 ≤ Real.pi / 2 * B) hI hI'
    (fun k => Fm g ha (bandLaplacian hN (k : ℝ)))
    (fun k r hr => Fm_bound φ hmult _ r hr)
    (fun k => bandRadialCoefficient hN (k : ℝ) (m : ℤ) hm0)
    (fun k => radial_supp hN (k : ℝ) (m : ℤ) hm0)
    (fun k => by
      rw [radial_mass hN (k : ℝ) (m : ℤ) hm0 hsingle hρm, ← KuzOpp.specModel_mu rfl hN]
      exact hM k)
    (fun k => by
      rw [← KuzOpp.specModel_mu rfl hN]
      exact hV k)
    G
    (fun j hj hj0 => by
      have ht := (BlueMod.SearsW.KuznetsovRadial.nAtive_sameSign_ordinary_source_matrix_trace hN
        (hI0 j hj) hm g ha).neg
      refine ht.congr (fun k => ?_)
      rw [src_pair _ _ g ha _ _ (radial_supp hN (k : ℝ) (m : ℤ) hm0) (radial_supp hN (k : ℝ) (j : ℤ) hj0),
        neg_neg])
  have hsum : ∑ j ∈ I.attach, b j * G j =
      -(geo 1 1 m I b (fun x : ℝ => searsPart φ.f x) + diagTerm 1 m I b φ.f) := by
    rw [Finset.sum_attach I (fun j => b j * G j)]
    have hcol : ∀ j ∈ I, b j * G j =
        -(b j * geoJ 1 1 m j (fun x : ℝ => searsPart φ.f x) + (if j = m then b j * diagHol φ.f else 0)) := by
      intro j hj
      simp only [G]
      rw [dict_ord_col hm (hI0 j hj) _ (fun x : ℝ => searsPart φ.f x) (fun x hx => sears_eq φ hx), hDe]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hcol, Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
    unfold geo diagTerm
    simp only [true_and]
  rw [← norm_neg, ← hsum]
  exact hbound

set_option maxHeartbeats 800000 in
theorem maass_mixed {R m : ℕ} (hR : 1 < R) (hm : 0 < m) (I : Finset ℕ) (hI0 : ∀ j ∈ I, 0 < j) (b : ℕ → ℂ)
    (φ : SlabTest)
    {ρ : ℝ → ℝ} (hρm : Measurable ρ) (hρ0 : ∀ r, 0 ≤ ρ r) (hρ1 : ∀ r, ρ r ≤ 1) {B ΛM ΛV : ℝ} (hB : 0 ≤ B)
    (hmult : ∀ r : ℝ, 3 / 16 ≤ r → ‖multSame φ.f r‖ ≤ B * ρ r)
    (hM : ∀ U : ℝ, ∫ r, ρ r ∂(specModel.μ R {(m : ℤ)} one U) ≤ ΛM)
    (hV : ∀ U : ℝ, ∫ r, ρ r ∂(specModel.μ R (jSet I) (jCoef b) U) ≤ ΛV) :
    ‖geo 1 R m I b (fun x : ℝ => searsPart φ.f x) + diagTerm R m I b φ.f‖ ≤
      Real.pi / 2 * B * Real.sqrt ΛM * Real.sqrt ΛV := by
  have hu0 : 0 < R := by omega
  have hN : 0 < R * 1 := Nat.mul_pos hu0 one_pos
  set g := φ.toWin with hg
  have ha := φ.ha
  have hm0 : ((m : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have hI : ∀ j ∈ I, ((j : ℕ) : ℤ) ≠ 0 := fun j hj => by have := hI0 j hj; omega
  have hI' := KuzOpp.jSet_ne_zero I hI0
  have hsingle : ∀ k ∈ ({(m : ℤ)} : Finset ℤ), k ≠ 0 := by
    intro k hk
    rw [Finset.mem_singleton.mp hk]
    exact hm0
  have hU : ∀ k : ℕ, scalarMeasure (bandLaplacian hN (k : ℝ)) (bandLaplacian_isSelfAdjoint hN (k : ℝ))
      (CuspTransport.unitary (KuzOpp.fricke R) hu0 (bandRadialCoefficient hN (k : ℝ) (m : ℤ) hm0)) =
      scalarMeasure (bandLaplacian hN (k : ℝ)) (bandLaplacian_isSelfAdjoint hN (k : ℝ))
        (bandRadialCoefficient hN (k : ℝ) (m : ℤ) hm0) := fun k =>
    band_scalarMeasure_unitary (KuzOpp.fricke R) hu0 one_pos (k : ℝ) (bandLaplacian_isSelfAdjoint hN (k : ℝ))
      _ (bandRadialCoefficient_projection hN (k : ℝ) _ hm0)
  have hXsupp : ∀ k : ℕ, ∀ᵐ r : spectrum ℝ (bandLaplacian hN (k : ℝ)) ∂scalarMeasure (bandLaplacian hN (k : ℝ))
      (bandLaplacian_isSelfAdjoint hN (k : ℝ))
      (CuspTransport.unitary (KuzOpp.fricke R) hu0 (bandRadialCoefficient hN (k : ℝ) (m : ℤ) hm0)),
        3 / 16 ≤ (r : ℝ) := fun k =>
    KuzOpp.ae_of_measure_eq (hU k) (radial_supp hN (k : ℝ) (m : ℤ) hm0)
  let G : ℕ → ℂ := fun j => -(∑' q : MixedModulus R 1, mixedLinearGeometricTerm j m
      (fun x => g.physical x - BlueMod.SearsW.KuznetsovRadial.neumannProjection g x) q)
  have hbound := same_bound hN I b hρm hρ0 hρ1 (by positivity : 0 ≤ Real.pi / 2 * B) hI hI'
    (fun k => Fm g ha (bandLaplacian hN (k : ℝ)))
    (fun k r hr => Fm_bound φ hmult _ r hr)
    (fun k => CuspTransport.unitary (KuzOpp.fricke R) hu0 (bandRadialCoefficient hN (k : ℝ) (m : ℤ) hm0))
    hXsupp
    (fun k => by
      rw [KuzOpp.integral_congr_measure (hU k), radial_mass hN (k : ℝ) (m : ℤ) hm0 hsingle hρm,
        ← KuzOpp.specModel_mu (mul_one R) hN]
      exact hM k)
    (fun k => by
      rw [← KuzOpp.specModel_mu (mul_one R) hN]
      exact hV k)
    G
    (fun j hj hj0 => by
      have ht := (BlueMod.SearsW.KuznetsovRadial.nAtive_sameSign_mixed_source_matrix_trace (KuzOpp.fricke R)
        hR one_pos (hI0 j hj) hm g ha).neg
      refine ht.congr (fun k => ?_)
      rw [src_pair _ _ g ha _ _ (hXsupp k) (radial_supp hN (k : ℝ) (j : ℤ) hj0), neg_neg])
  have hsum : ∑ j ∈ I.attach, b j * G j =
      -(geo 1 R m I b (fun x : ℝ => searsPart φ.f x) + diagTerm R m I b φ.f) := by
    rw [Finset.sum_attach I (fun j => b j * G j)]
    have hdiag : diagTerm R m I b φ.f = 0 := by
      unfold diagTerm
      rw [if_neg (fun h => by omega)]
    rw [hdiag, add_zero]
    unfold geo
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [G]
    rw [dict_mix_col hu0 hm (hI0 j hj) _ (fun x : ℝ => searsPart φ.f x) (fun x hx => sears_eq φ hx)]
    ring
  rw [← norm_neg, ← hsum]
  exact hbound

end

end BlueMod.FI.InvMaass

namespace BlueMod.FI

set_option maxHeartbeats 800000 in
theorem inv_maassPart' : MaassPartCS specModel := by
  refine ⟨Real.pi / 2, by positivity, ?_⟩
  intro R m I b φ ρ B ΛM ΛV hR hm hI hρm hρ0 hρ1 hB hmult hM hV
  have hmult1 : ∀ r : ℝ, 3 / 16 ≤ r → ‖multSame φ.f r‖ ≤ B * ρ r := by
    intro r hr
    have h := hmult 1 le_rfl r hr
    rwa [InvMaass.dil_one, one_pow, mul_one] at h
  rcases Nat.lt_or_ge 1 R with h1 | h1
  · exact InvMaass.maass_mixed h1 hm I hI b φ hρm hρ0 hρ1 hB hmult1 hM hV
  · obtain rfl : R = 1 := by omega
    exact InvMaass.maass_ord hm I hI b φ hρm hρ0 hρ1 hB hmult1 hM hV

end BlueMod.FI
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/InverseTop.lean (this project)
section
namespace BlueMod.FI

theorem fiInverse_csTop : KuzSameCS specModel :=
  kuzSameCSNN_of specModel slabInversion_proof inv_holPart' inv_maassPart'

end BlueMod.FI
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/Interfaces.lean (this project)
section
namespace BlueMod.FI

theorem fiBessel_opp (c1 : ℝ) (hc1 : 1 ≤ c1) : ∃ K : ℝ, 0 < K ∧
    ∀ (y0 N : ℝ) (φ : ℝ → ℂ), 1 ≤ y0 → TestClass y0 c1 N φ →
      ∀ r : ℝ, 3 / 16 ≤ r → ‖multOpp φ r‖ ≤ K * N / y0 * rho y0 r :=
  fiBessel_opp' c1 hc1

theorem fiBessel_hol (c1 : ℝ) (hc1 : 1 ≤ c1) : ∃ K : ℝ, 0 < K ∧
    ∀ (y0 N : ℝ) (φ : ℝ → ℂ), 1 ≤ y0 → TestClass y0 c1 N φ →
      ∀ k : ℕ, 2 ≤ k → ‖multHol φ k‖ ≤ K * N / y0 * wdec y0 k :=
  fiBessel_hol' c1 hc1

theorem fiBessel_same (c1 : ℝ) (hc1 : 1 ≤ c1) : ∃ K : ℝ, 0 < K ∧
    ∀ (y0 N : ℝ) (φ : ℝ → ℂ), 1 ≤ y0 → TestClass y0 c1 N φ →
      ∀ r : ℝ, 3 / 16 ≤ r → ‖multSame φ r‖ ≤ K * N / y0 * rho y0 r :=
  fiBessel_same' c1 hc1

theorem fiSieve_sum : SieveSum specModel := fiSieve_sum'

theorem fiSieve_hol : SieveSumHol specModel := fiSieve_hol'

theorem fiInverse_cs : KuzSameCS specModel :=
  fiInverse_csTop

theorem fiMass_fixed : MassFixed specModel := fiMass_fixed'

theorem fiMass_fixedHol : MassFixedHol specModel := fiMass_fixedHol'

end BlueMod.FI
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/ChainKuznetsov.lean (this project)
section
namespace BlueMod.FI

open MeasureTheory Set
open scoped ContDiff

theorem kuzOpp_cs : KuzOppCS specModel :=
  kuzOpp_cs'

lemma euler_dil (lam : ℝ) (φ : ℝ → ℂ) (a : ℕ) :
    euler a (dil lam φ) = fun x => ((1 / lam : ℝ) : ℂ) * euler a φ (x / lam) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    funext x
    show (x : ℂ) * deriv (euler a (dil lam φ)) x = ((1 / lam : ℝ) : ℂ) * ((x / lam : ℝ) * deriv (euler a φ) (x / lam))
    rw [ih, deriv_const_mul_field]
    have h1 : (fun y : ℝ => euler a φ (y / lam)) = fun y => euler a φ (lam⁻¹ * y) := by
      funext y; rw [div_eq_inv_mul]
    rw [h1, deriv_comp_mul_left, div_eq_inv_mul x lam, Complex.real_smul]
    push_cast
    ring

lemma testClass_dil {y0 N lam : ℝ} {φ : ℝ → ℂ} (hlam : 0 < lam) (hφ : TestClass y0 4 N φ) :
    TestClass (lam * y0) 4 (N / lam) (dil lam φ) := by
  obtain ⟨hs, hsupp, hb⟩ := hφ
  refine ⟨?_, ?_, ?_⟩
  · exact contDiff_const.mul (hs.comp (contDiff_id.div_const lam))
  · intro x hx
    have hx' : φ (x / lam) ≠ 0 := by
      intro h; apply hx; simp [dil, h]
    obtain ⟨h1, h2⟩ := hsupp hx'
    constructor
    · have := mul_le_mul_of_nonneg_left h1 hlam.le
      rw [mul_div_cancel₀ x hlam.ne'] at this
      calc lam * y0 / 4 = lam * (y0 / 4) := by ring
        _ ≤ x := this
    · have := mul_le_mul_of_nonneg_left h2 hlam.le
      rw [mul_div_cancel₀ x hlam.ne'] at this
      calc x ≤ lam * (4 * y0) := this
        _ = 4 * (lam * y0) := by ring
  · intro a ha x
    rw [euler_dil, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc 1 / lam * ‖euler a φ (x / lam)‖ ≤ 1 / lam * N :=
          mul_le_mul_of_nonneg_left (hb a ha _) (by positivity)
      _ = N / lam := by ring

lemma wdec_nonneg {y0 : ℝ} (hy0 : 0 ≤ y0) (y : ℝ) (hy : 0 ≤ y) : 0 ≤ wdec y0 y := by
  unfold wdec; positivity

lemma wdec_le_one {y0 : ℝ} (hy0 : 0 ≤ y0) (y : ℝ) (hy : 0 ≤ y) : wdec y0 y ≤ 1 := by
  unfold wdec
  have hm : 0 ≤ max y0 y := le_trans hy0 (le_max_left _ _)
  apply pow_le_one₀ (by positivity)
  exact div_le_one_of_le₀ (le_max_left _ _) hm

lemma rho_nonneg {y0 : ℝ} (hy0 : 0 ≤ y0) (r : ℝ) : 0 ≤ rho y0 r := by
  unfold rho
  have := wdec_nonneg hy0 (tpar r) (Real.sqrt_nonneg _)
  have hc : 0 < Real.cosh (Real.pi * tpar r) := Real.cosh_pos _
  positivity

lemma rho_le_one {y0 : ℝ} (hy0 : 0 ≤ y0) (r : ℝ) : rho y0 r ≤ 1 := by
  unfold rho
  have h1 := wdec_le_one hy0 (tpar r) (Real.sqrt_nonneg _)
  have h2 := wdec_nonneg hy0 (tpar r) (Real.sqrt_nonneg _)
  have hc : 1 ≤ Real.cosh (Real.pi * tpar r) := Real.one_le_cosh _
  have h3 : 1 / Real.cosh (Real.pi * tpar r) ≤ 1 := by
    rw [div_le_one (by linarith)]; exact hc
  have h4 : 0 ≤ 1 / Real.cosh (Real.pi * tpar r) := by positivity
  calc 1 / Real.cosh (Real.pi * tpar r) * wdec y0 (tpar r) ≤ 1 * 1 := mul_le_mul h3 h1 h2 zero_le_one
    _ = 1 := one_mul 1

lemma measurable_rho (y0 : ℝ) : Measurable (rho y0) := by
  unfold rho wdec tpar
  fun_prop

lemma wdec_dil {y0 lam : ℝ} (hy0 : 0 < y0) (hlam : 1 ≤ lam) (y : ℝ) (hy : 0 ≤ y) :
    wdec (lam * y0) y ≤ lam ^ 3 * wdec y0 y := by
  unfold wdec
  have hl0 : 0 < lam := by linarith
  have hm1 : 0 < max y0 y := lt_of_lt_of_le hy0 (le_max_left _ _)
  have hm2 : 0 < max (lam * y0) y := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hmax : max y0 y ≤ max (lam * y0) y :=
    max_le_max (by nlinarith) le_rfl
  have hq : lam * y0 / max (lam * y0) y ≤ lam * (y0 / max y0 y) := by
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hl0.le
    exact div_le_div_of_nonneg_left hy0.le hm1 hmax
  calc (lam * y0 / max (lam * y0) y) ^ 3 ≤ (lam * (y0 / max y0 y)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hq 3
    _ = lam ^ 3 * (y0 / max y0 y) ^ 3 := by ring

lemma rho_dil {y0 lam : ℝ} (hy0 : 0 < y0) (hlam : 1 ≤ lam) (r : ℝ) :
    rho (lam * y0) r ≤ lam ^ 3 * rho y0 r := by
  unfold rho
  have h := wdec_dil hy0 hlam (tpar r) (Real.sqrt_nonneg _)
  have hc : 0 ≤ 1 / Real.cosh (Real.pi * tpar r) := by
    have := Real.cosh_pos (Real.pi * tpar r); positivity
  calc 1 / Real.cosh (Real.pi * tpar r) * wdec (lam * y0) (tpar r)
      ≤ 1 / Real.cosh (Real.pi * tpar r) * (lam ^ 3 * wdec y0 (tpar r)) :=
        mul_le_mul_of_nonneg_left h hc
    _ = lam ^ 3 * (1 / Real.cosh (Real.pi * tpar r) * wdec y0 (tpar r)) := by ring

lemma testClass_N_nonneg {y0 c1 N : ℝ} {φ : ℝ → ℂ} (hφ : TestClass y0 c1 N φ) : 0 ≤ N :=
  (norm_nonneg _).trans (hφ.2.2 0 (Nat.zero_le _) 0)

lemma dil_mult_bound {F : (ℝ → ℂ) → ℝ → ℂ} {KB y0 N : ℝ} {φ : ℝ → ℂ} (hKB : 0 < KB) (hy0 : 1 ≤ y0)
    (hφ : TestClass y0 4 N φ)
    (hB : ∀ (y0' N' : ℝ) (ψ : ℝ → ℂ), 1 ≤ y0' → TestClass y0' 4 N' ψ →
      ∀ r : ℝ, 3 / 16 ≤ r → ‖F ψ r‖ ≤ KB * N' / y0' * rho y0' r) :
    ∀ lam : ℝ, 1 ≤ lam → ∀ r : ℝ, 3 / 16 ≤ r →
      ‖F (dil lam φ) r‖ ≤ KB * N / y0 * lam ^ 6 * rho y0 r := by
  intro lam hlam r hr
  have hl0 : 0 < lam := by linarith
  have hy00 : 0 < y0 := by linarith
  have hN := testClass_N_nonneg hφ
  have hT := testClass_dil hl0 hφ
  have h1 := hB (lam * y0) (N / lam) (dil lam φ) (by nlinarith) hT r hr
  have h2 := rho_dil hy00 hlam r
  have hr0 := rho_nonneg hy00.le r
  have hc : 0 ≤ KB * (N / lam) / (lam * y0) := by positivity
  have e : KB * (N / lam) / (lam * y0) * (lam ^ 3 * rho y0 r) = KB * N / y0 * lam * rho y0 r := by
    field_simp
  have hlam6 : lam ≤ lam ^ 6 := by
    calc lam = lam ^ 1 := (pow_one lam).symm
      _ ≤ lam ^ 6 := pow_le_pow_right₀ hlam (by norm_num)
  have hK0 : 0 ≤ KB * N / y0 * rho y0 r := by positivity
  calc ‖F (dil lam φ) r‖ ≤ KB * (N / lam) / (lam * y0) * rho (lam * y0) r := h1
    _ ≤ KB * (N / lam) / (lam * y0) * (lam ^ 3 * rho y0 r) := mul_le_mul_of_nonneg_left h2 hc
    _ = KB * N / y0 * lam * rho y0 r := e
    _ ≤ KB * N / y0 * lam ^ 6 * rho y0 r := by nlinarith

theorem oppPost_of (Mo : SpecModel) (hK : KuzOppCS Mo) : OppPost Mo := by
  obtain ⟨K, hK0, hKz⟩ := hK
  obtain ⟨KB, hKB0, hB⟩ := fiBessel_opp 4 (by norm_num)
  refine ⟨K * KB, by positivity, ?_⟩
  intro R m I b φ y0 N ΛM ΛV hR hm hI hy0 hφ hM hV
  have hy00 : 0 < y0 := by linarith
  have hN := testClass_N_nonneg hφ
  have key := hKz R m I b φ (rho y0) (KB * N / y0) ΛM ΛV hR hm hI hφ.1
    ⟨y0 / 4, 4 * y0, by positivity, hφ.2.1⟩ (measurable_rho y0) (rho_nonneg hy00.le)
    (rho_le_one hy00.le) (by positivity) (dil_mult_bound hKB0 hy0 hφ hB) hM hV
  calc ‖geo (-1) R m I b φ‖ ≤ K * (KB * N / y0) * Real.sqrt ΛM * Real.sqrt ΛV := key
    _ = K * KB * N / y0 * Real.sqrt ΛM * Real.sqrt ΛV := by ring

lemma massM_nonneg (Mo : SpecModel) (R : ℕ) (I : Finset ℤ) (a : ℤ → ℂ) (U : ℝ) {y0 : ℝ} (hy0 : 0 ≤ y0) :
    0 ≤ massM Mo R I a U y0 :=
  integral_nonneg (fun r => rho_nonneg hy0 r)

lemma massH_nonneg (Mo : SpecModel) (R : ℕ) (I : Finset ℤ) (a : ℤ → ℂ) (Kh : ℕ) {y0 : ℝ} (hy0 : 0 ≤ y0) :
    0 ≤ massH Mo R I a Kh y0 :=
  Finset.sum_nonneg (fun k _ => mul_nonneg (wdec_nonneg hy0 _ (Nat.cast_nonneg k)) (Mo.hol_nonneg _ _ _ _))

theorem samePost_of_cs (Mo : SpecModel) (hK : KuzSameCS Mo) : SamePost Mo := by
  obtain ⟨K, hK0, hKz⟩ := hK
  obtain ⟨KS, hKS0, hS⟩ := fiBessel_same 4 (by norm_num)
  obtain ⟨KH, hKH0, hH⟩ := fiBessel_hol 4 (by norm_num)
  refine ⟨K * (KS + KH), by positivity, ?_⟩
  intro R m I b φ y0 N ΛM ΛV hR hm hI hy0 hφ hM hV
  have hy00 : 0 < y0 := by linarith
  have hN := testClass_N_nonneg hφ
  have hM1 : ∀ U : ℝ, ∫ r, rho y0 r ∂(Mo.μ R {(m : ℤ)} one U) ≤ ΛM := fun U =>
    le_trans (le_add_of_nonneg_right (massH_nonneg Mo R _ one 0 hy00.le)) (hM U 0)
  have hV1 : ∀ U : ℝ, ∫ r, rho y0 r ∂(Mo.μ R (jSet I) (jCoef b) U) ≤ ΛV := fun U =>
    le_trans (le_add_of_nonneg_right (massH_nonneg Mo R _ _ 0 hy00.le)) (hV U 0)
  have hM2 : ∀ Kh : ℕ, ∑ k ∈ Finset.range Kh, wdec y0 k * Mo.hol R {(m : ℤ)} one k ≤ ΛM := fun Kh =>
    le_trans (le_add_of_nonneg_left (massM_nonneg Mo R _ one 0 hy00.le)) (hM 0 Kh)
  have hV2 : ∀ Kh : ℕ, ∑ k ∈ Finset.range Kh, wdec y0 k * Mo.hol R (jSet I) (jCoef b) k ≤ ΛV := fun Kh =>
    le_trans (le_add_of_nonneg_left (massM_nonneg Mo R _ _ 0 hy00.le)) (hV 0 Kh)
  have key := hKz R m I b φ (rho y0) (fun k : ℕ => wdec y0 k) (KS * N / y0) (KH * N / y0) ΛM ΛV ΛM ΛV hR hm hI hφ.1
    ⟨y0 / 4, 4 * y0, by positivity, hφ.2.1⟩ (measurable_rho y0) (rho_nonneg hy00.le)
    (rho_le_one hy00.le) (fun k => wdec_nonneg hy00.le _ (Nat.cast_nonneg k))
    (fun k => wdec_le_one hy00.le _ (Nat.cast_nonneg k)) (by positivity) (by positivity)
    (dil_mult_bound hKS0 hy0 hφ hS)
    (fun k hk => hH y0 N φ hy0 hφ k hk) hM1 hV1 hM2 hV2
  calc ‖geo 1 R m I b φ‖
      ≤ K * (KS * N / y0 * Real.sqrt ΛM * Real.sqrt ΛV + KH * N / y0 * Real.sqrt ΛM * Real.sqrt ΛV) := key
    _ = K * (KS + KH) * N / y0 * Real.sqrt ΛM * Real.sqrt ΛV := by ring

end BlueMod.FI
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/ChainDyadic.lean (this project)
section
namespace BlueMod.FI

open MeasureTheory Set

theorem dyadic_maass (μ : Measure ℝ) [IsFiniteMeasure μ] {y0 Q K ε L : ℝ} (hy0 : 1 ≤ y0) (hQ : 0 ≤ Q)
    (hK : 0 ≤ K) (hε : 0 ≤ ε) (hε2 : ε ≤ 1 / 2) (hL : 1 ≤ L)
    (h : ∀ T : ℝ, 1 ≤ T →
      ∫ r in Set.Iic (1 / 4 + T ^ 2), 1 / Real.cosh (Real.pi * tpar r) ∂μ ≤ K * (T ^ 2 + Q) * (L * T) ^ ε) :
    ∫ r, rho y0 r ∂μ ≤ 32 * K * (y0 ^ 2 + Q) * (L * y0) ^ ε :=
  dyadic_maass' μ hy0 hQ hK hε hε2 hL h

theorem dyadic_hol (hl : ℕ → ℝ) (hhl : ∀ k, 0 ≤ hl k) {y0 Q K ε L : ℝ} (hy0 : 1 ≤ y0) (hQ : 0 ≤ Q)
    (hK : 0 ≤ K) (hε : 0 ≤ ε) (hε2 : ε ≤ 1 / 2) (hL : 1 ≤ L)
    (h : ∀ T : ℝ, 1 ≤ T → ∑ k ∈ Finset.range (⌊T⌋₊ + 1), hl k ≤ K * (T ^ 2 + Q) * (L * T) ^ ε) :
    ∀ Kh : ℕ, ∑ k ∈ Finset.range Kh, wdec y0 k * hl k ≤ 32 * K * (y0 ^ 2 + Q) * (L * y0) ^ ε :=
  dyadic_hol' hl hhl hy0 hQ hK hε hε2 hL h

theorem mside_maass {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) : ∃ K : ℝ, 0 < K ∧
    ∀ (R : ℕ) (n : ℤ) (U y0 : ℝ), 0 < R → n ≠ 0 → 1 ≤ y0 →
      massM specModel R {n} one U y0 ≤
        K * (y0 ^ 2 + Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R) * ((R : ℝ) * n.natAbs * y0) ^ δ := by
  obtain ⟨K, hK, hM⟩ := fiMass_fixed δ hδ
  refine ⟨32 * K, by positivity, ?_⟩
  intro R n U y0 hR hn hy0
  have := specModel.finite R {n} one U
  have hL : (1 : ℝ) ≤ (R : ℝ) * n.natAbs := by
    have h1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
    have h2 : (1 : ℝ) ≤ n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
    nlinarith
  have hQ : 0 ≤ Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R := by positivity
  have := dyadic_maass (specModel.μ R {n} one U) hy0 hQ hK.le hδ.le hδ2 hL (fun T hT => by
    have := hM R n T U hR hn hT
    calc _ ≤ _ := this
      _ = K * (T ^ 2 + Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R) *
            ((R : ℝ) * n.natAbs * T) ^ δ := rfl)
  unfold massM
  calc ∫ r, rho y0 r ∂specModel.μ R {n} one U
      ≤ 32 * K * (y0 ^ 2 + Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R) *
          ((R : ℝ) * n.natAbs * y0) ^ δ := this
    _ = _ := by ring

theorem mside_hol {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) : ∃ K : ℝ, 0 < K ∧
    ∀ (R m : ℕ) (Kh : ℕ) (y0 : ℝ), 0 < R → 0 < m → 1 ≤ y0 →
      massH specModel R {(m : ℤ)} one Kh y0 ≤
        K * (y0 ^ 2 + Real.sqrt ((Nat.gcd R m : ℝ) * m) / R) * ((R : ℝ) * m * y0) ^ δ := by
  obtain ⟨K, hK, hM⟩ := fiMass_fixedHol δ hδ
  refine ⟨32 * K, by positivity, ?_⟩
  intro R m Kh y0 hR hm hy0
  have hL : (1 : ℝ) ≤ (R : ℝ) * m := by
    have h1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
    have h2 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  have hQ : 0 ≤ Real.sqrt ((Nat.gcd R m : ℝ) * m) / R := by positivity
  have := dyadic_hol (fun k => specModel.hol R {(m : ℤ)} one k) (fun k => specModel.hol_nonneg _ _ _ _)
    hy0 hQ hK.le hδ.le hδ2 hL (fun T hT => hM R m T hR hm hT) Kh
  exact this

lemma sum_jCoef (I : Finset ℕ) (b : ℕ → ℂ) :
    ∑ n ∈ jSet I, ‖jCoef b n‖ ^ 2 = ∑ j ∈ I, ‖b j‖ ^ 2 := by
  unfold jSet jCoef
  rw [Finset.sum_map]
  simp

lemma jSet_bound {I : Finset ℕ} {P : ℝ} (hI : ∀ j ∈ I, 0 < j ∧ (j : ℝ) ≤ 2 * P) :
    ∀ n ∈ jSet I, n ≠ 0 ∧ (n.natAbs : ℝ) ≤ 2 * P := by
  intro n hn
  unfold jSet at hn
  rw [Finset.mem_map] at hn
  obtain ⟨j, hj, rfl⟩ := hn
  obtain ⟨h1, h2⟩ := hI j hj
  refine ⟨by simp; omega, ?_⟩
  simpa using h2

lemma jSet_pos {I : Finset ℕ} {P : ℝ} (hI : ∀ j ∈ I, 0 < j ∧ (j : ℝ) ≤ 2 * P) :
    ∀ n ∈ jSet I, 0 < n ∧ (n : ℝ) ≤ 2 * P := by
  intro n hn
  unfold jSet at hn
  rw [Finset.mem_map] at hn
  obtain ⟨j, hj, rfl⟩ := hn
  obtain ⟨h1, h2⟩ := hI j hj
  refine ⟨by simp; omega, ?_⟩
  simpa using h2

theorem jside_maass {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) : ∃ K : ℝ, 0 < K ∧
    ∀ (R : ℕ) (P U y0 : ℝ) (I : Finset ℕ) (b : ℕ → ℂ), 0 < R → 0 < P → 1 ≤ y0 →
      (∀ j ∈ I, 0 < j ∧ (j : ℝ) ≤ 2 * P) →
      massM specModel R (jSet I) (jCoef b) U y0 ≤
        K * (y0 ^ 2 + P / R) * ((R : ℝ) * (P + 1) * y0) ^ δ * ∑ j ∈ I, ‖b j‖ ^ 2 := by
  obtain ⟨K, hK, hS⟩ := fiSieve_sum δ hδ
  refine ⟨32 * K, by positivity, ?_⟩
  intro R P U y0 I b hR hP hy0 hI
  have := specModel.finite R (jSet I) (jCoef b) U
  set A2 := ∑ j ∈ I, ‖b j‖ ^ 2 with hA2
  have hA0 : 0 ≤ A2 := Finset.sum_nonneg (fun j _ => by positivity)
  have hL : (1 : ℝ) ≤ (R : ℝ) * (P + 1) := by
    have h1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
    nlinarith
  have hQ : 0 ≤ P / R := by positivity
  have := dyadic_maass (specModel.μ R (jSet I) (jCoef b) U) (K := K * A2) hy0 hQ (by positivity) hδ.le hδ2 hL
    (fun T hT => by
      have := hS R P T U (jSet I) (jCoef b) hR hP hT (jSet_bound hI)
      rw [sum_jCoef] at this
      calc _ ≤ _ := this
        _ = K * A2 * (T ^ 2 + P / R) * ((R : ℝ) * (P + 1) * T) ^ δ := by ring)
  unfold massM
  calc ∫ r, rho y0 r ∂specModel.μ R (jSet I) (jCoef b) U
      ≤ 32 * (K * A2) * (y0 ^ 2 + P / R) * ((R : ℝ) * (P + 1) * y0) ^ δ := this
    _ = 32 * K * (y0 ^ 2 + P / R) * ((R : ℝ) * (P + 1) * y0) ^ δ * A2 := by ring

theorem jside_hol {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) : ∃ K : ℝ, 0 < K ∧
    ∀ (R : ℕ) (P y0 : ℝ) (Kh : ℕ) (I : Finset ℕ) (b : ℕ → ℂ), 0 < R → 0 < P → 1 ≤ y0 →
      (∀ j ∈ I, 0 < j ∧ (j : ℝ) ≤ 2 * P) →
      massH specModel R (jSet I) (jCoef b) Kh y0 ≤
        K * (y0 ^ 2 + P / R) * ((R : ℝ) * (P + 1) * y0) ^ δ * ∑ j ∈ I, ‖b j‖ ^ 2 := by
  obtain ⟨K, hK, hS⟩ := fiSieve_hol δ hδ
  refine ⟨32 * K, by positivity, ?_⟩
  intro R P y0 Kh I b hR hP hy0 hI
  set A2 := ∑ j ∈ I, ‖b j‖ ^ 2 with hA2
  have hA0 : 0 ≤ A2 := Finset.sum_nonneg (fun j _ => by positivity)
  have hL : (1 : ℝ) ≤ (R : ℝ) * (P + 1) := by
    have h1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
    nlinarith
  have hQ : 0 ≤ P / R := by positivity
  have := dyadic_hol (fun k => specModel.hol R (jSet I) (jCoef b) k) (fun k => specModel.hol_nonneg _ _ _ _)
    (K := K * A2) hy0 hQ (by positivity) hδ.le hδ2 hL (fun T hT => by
      have := hS R P T (jSet I) (jCoef b) hR hP hT (jSet_pos hI)
      rw [sum_jCoef] at this
      calc _ ≤ _ := this
        _ = K * A2 * (T ^ 2 + P / R) * ((R : ℝ) * (P + 1) * T) ^ δ := by ring) Kh
  unfold massH
  calc ∑ k ∈ Finset.range Kh, wdec y0 k * specModel.hol R (jSet I) (jCoef b) k
      ≤ 32 * (K * A2) * (y0 ^ 2 + P / R) * ((R : ℝ) * (P + 1) * y0) ^ δ := this
    _ = 32 * K * (y0 ^ 2 + P / R) * ((R : ℝ) * (P + 1) * y0) ^ δ * A2 := by ring

end BlueMod.FI
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/ChainMellin.lean (this project)
section
namespace BlueMod.FI

theorem mellin_step (ω : ℝ → ℂ) (hω : GoodWeight ω) : ∃ K : ℝ, 0 < K ∧
    ∀ (R m : ℕ) (H J τ : ℝ) (s : ℤ) (γ : ℕ → ℂ), Admissible R m H J s →
      ∃ φ : ℝ → ℝ → ℂ, (∀ t : ℝ, TestClass (x0 R m H J) 4 (K * (1 + |t|) ^ 6) (φ t)) ∧
        ∀ Q : ℝ, 0 ≤ Q → (∀ t : ℝ, ‖geo s R m (Jd J) (twist γ J t) (φ t)‖ ≤ Q * (1 + |t|) ^ 6) →
          LHS ω R m H J τ s γ ≤ K * (H * Real.sqrt R) * (1 + |τ|) ^ 7 * Q :=
  mellin_step' ω hω

end BlueMod.FI
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/ChainAssembly.lean (this project)
section
namespace BlueMod.FI

open MeasureTheory Set

lemma norm_twist {J : ℝ} (hJ : 0 < J) (γ : ℕ → ℂ) (t : ℝ) {j : ℕ} (hj : 0 < j) :
    ‖twist γ J t j‖ = ‖γ j‖ := by
  unfold twist
  have hpos : (0 : ℝ) < (j : ℝ) / J := div_pos (by exact_mod_cast hj) hJ
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
  have hre : (-(t : ℂ) * Complex.I / 2).re = 0 := by simp
  rw [hre, Real.rpow_zero, mul_one]

lemma Jd_bound {J : ℝ} (hJ : 0 < J) : ∀ j ∈ Jd J, 0 < j ∧ (j : ℝ) ≤ 2 * J := by
  intro j hj
  unfold Jd at hj
  rw [Finset.mem_Ioc] at hj
  refine ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) hj.1, ?_⟩
  have h1 : (j : ℝ) ≤ (⌊2 * J⌋₊ : ℝ) := by exact_mod_cast hj.2
  exact h1.trans (Nat.floor_le (by linarith))

private lemma pkea5f66_mass_aux1 {x k k' a b : ℝ} (hx : x ≤ k * a * b) (hk : k ≤ k') (ha : 0 ≤ a) (hb : 0 ≤ b) :
    x ≤ k' * (a * b) := by
  calc x ≤ k * a * b := hx
    _ ≤ k' * a * b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk ha) hb
    _ = k' * (a * b) := by ring

private lemma pkea5f66_mass_aux2 {x k k' a b s : ℝ} (hx : x ≤ k * a * b * s) (hk : k ≤ k') (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hs : 0 ≤ s) : x ≤ k' * (a * b) * s := by
  calc x ≤ k * a * b * s := hx
    _ ≤ k' * a * b * s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk ha) hb) hs
    _ = k' * (a * b) * s := by ring

private lemma pkea5f66_mass_aux3 {x y k k' a b : ℝ} (hx : x ≤ k * a * b) (hy : y ≤ k' * a * b) :
    x + y ≤ (k + k') * (a * b) := by
  calc x + y ≤ k * a * b + k' * a * b := add_le_add hx hy
    _ = (k + k') * (a * b) := by ring

private lemma pkea5f66_mass_aux4 {x y k k' a b s : ℝ} (hx : x ≤ k * a * b * s) (hy : y ≤ k' * a * b * s) :
    x + y ≤ (k + k') * (a * b) * s := by
  calc x + y ≤ k * a * b * s + k' * a * b * s := add_le_add hx hy
    _ = (k + k') * (a * b) * s := by ring

private lemma pkea5f66_post_combine {g K KO KS KM KV N y0 Xm Xj S : ℝ} (hK : K ≤ KO + KS)
    (hKM : 0 ≤ KM) (hKV : 0 ≤ KV) (hN : 0 ≤ N) (hy0 : 0 < y0) (hXj : 0 ≤ Xj)
    (hg : g ≤ K * N / y0 * Real.sqrt (KM * Xm) * Real.sqrt (KV * Xj * S)) :
    g ≤ (KO + KS) * Real.sqrt KM * Real.sqrt KV * N / y0 * Real.sqrt Xm * Real.sqrt Xj *
      Real.sqrt S := by
  rw [Real.sqrt_mul hKM, Real.sqrt_mul (mul_nonneg hKV hXj), Real.sqrt_mul hKV] at hg
  have h1 : 0 ≤ Real.sqrt KM * Real.sqrt Xm := by positivity
  have h2 : 0 ≤ Real.sqrt KV * Real.sqrt Xj * Real.sqrt S := by positivity
  have h3 : K * N / y0 ≤ (KO + KS) * N / y0 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK hN) hy0.le
  calc g ≤ K * N / y0 * (Real.sqrt KM * Real.sqrt Xm) *
        (Real.sqrt KV * Real.sqrt Xj * Real.sqrt S) := hg
    _ ≤ (KO + KS) * N / y0 * (Real.sqrt KM * Real.sqrt Xm) *
        (Real.sqrt KV * Real.sqrt Xj * Real.sqrt S) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 h1) h2
    _ = _ := by ring

theorem post_bound (hO : OppPost specModel) (hS : SamePost specModel) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ∃ KP : ℝ, 0 < KP ∧ ∀ (R m : ℕ) (H J τ : ℝ) (s : ℤ) (γ : ℕ → ℂ), Admissible R m H J s →
      RegST4 R m H J τ → ∀ (t N : ℝ) (φ : ℝ → ℂ), TestClass (x0 R m H J) 4 N φ →
        ‖geo s R m (Jd J) (twist γ J t) φ‖ ≤
          KP * N / x0 R m H J *
            Real.sqrt ((x0 R m H J ^ 2 + Real.sqrt ((Nat.gcd R m : ℝ) * m) / R) *
              ((R : ℝ) * m * x0 R m H J) ^ δ) *
            Real.sqrt ((x0 R m H J ^ 2 + J / R) * ((R : ℝ) * (J + 1) * x0 R m H J) ^ δ) * Anorm J γ := by
  obtain ⟨KO, hKO, hOp⟩ := hO
  obtain ⟨KS, hKS, hSp⟩ := hS
  obtain ⟨KMa, hKMa, hMa⟩ := mside_maass hδ hδ2
  obtain ⟨KMh, hKMh, hMh⟩ := mside_hol hδ hδ2
  obtain ⟨KVa, hKVa, hVa⟩ := jside_maass hδ hδ2
  obtain ⟨KVh, hKVh, hVh⟩ := jside_hol hδ hδ2
  refine ⟨(KO + KS) * Real.sqrt (KMa + KMh) * Real.sqrt (KVa + KVh), ?_, ?_⟩
  · have h1 : 0 < Real.sqrt (KMa + KMh) := Real.sqrt_pos.mpr (by linarith)
    have h2 : 0 < Real.sqrt (KVa + KVh) := Real.sqrt_pos.mpr (by linarith)
    have h3 : 0 < KO + KS := by linarith
    positivity
  intro R m H J τ s γ hA hP t N φ hφ
  obtain ⟨-, -, hx0, -⟩ := st4_facts hA hP
  obtain ⟨hR, hm, hH, hJ, hs⟩ := hA
  have hy0 : 1 ≤ x0 R m H J := by linarith [Real.pi_gt_three]
  have hy00 : 0 < x0 R m H J := by linarith
  have hJ0 : 0 < J := by linarith
  have hN := testClass_N_nonneg hφ
  have hI := Jd_bound hJ0
  have hI0 : ∀ j ∈ Jd J, 0 < j := fun j hj => (hI j hj).1
  have hbS : ∑ j ∈ Jd J, ‖twist γ J t j‖ ^ 2 = ∑ j ∈ Jd J, ‖γ j‖ ^ 2 :=
    Finset.sum_congr rfl (fun j hj => by rw [norm_twist hJ0 γ t (hI0 j hj)])
  have hS0 : 0 ≤ ∑ j ∈ Jd J, ‖γ j‖ ^ 2 := Finset.sum_nonneg (fun j _ => by positivity)
  have ha0 : 0 ≤ x0 R m H J ^ 2 + Real.sqrt ((Nat.gcd R m : ℝ) * m) / R := by positivity
  have hb0 : 0 ≤ ((R : ℝ) * m * x0 R m H J) ^ δ := by positivity
  have hc0 : 0 ≤ x0 R m H J ^ 2 + J / R := add_nonneg (sq_nonneg _) (div_nonneg hJ0.le (Nat.cast_nonneg _))
  have hd0 : 0 ≤ ((R : ℝ) * (J + 1) * x0 R m H J) ^ δ := by
    apply Real.rpow_nonneg
    have : 0 ≤ J + 1 := by linarith
    positivity
  have hKM : 0 ≤ KMa + KMh := by linarith
  have hKV : 0 ≤ KVa + KVh := by linarith
  have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'

  have hV1 : ∀ U : ℝ, massM specModel R (jSet (Jd J)) (jCoef (twist γ J t)) U (x0 R m H J) ≤
      KVa * (x0 R m H J ^ 2 + J / R) * ((R : ℝ) * (J + 1) * x0 R m H J) ^ δ *
        ∑ j ∈ Jd J, ‖γ j‖ ^ 2 := by
    intro U
    have h := hVa R J U (x0 R m H J) (Jd J) (twist γ J t) hR hJ0 hy0 hI
    rwa [hbS] at h
  have hV2 : ∀ Kh : ℕ, massH specModel R (jSet (Jd J)) (jCoef (twist γ J t)) Kh (x0 R m H J) ≤
      KVh * (x0 R m H J ^ 2 + J / R) * ((R : ℝ) * (J + 1) * x0 R m H J) ^ δ *
        ∑ j ∈ Jd J, ‖γ j‖ ^ 2 := by
    intro Kh
    have h := hVh R J (x0 R m H J) Kh (Jd J) (twist γ J t) hR hJ0 hy0 hI
    rwa [hbS] at h
  rcases hs with rfl | rfl
  ·
    have hM : ∀ (U : ℝ) (Kh : ℕ), massM specModel R {(m : ℤ)} one U (x0 R m H J) +
        massH specModel R {(m : ℤ)} one Kh (x0 R m H J) ≤
        (KMa + KMh) * ((x0 R m H J ^ 2 + Real.sqrt ((Nat.gcd R m : ℝ) * m) / R) *
          ((R : ℝ) * m * x0 R m H J) ^ δ) := by
      intro U Kh
      have h1 := hMa R (m : ℤ) U (x0 R m H J) hR hm0 hy0
      rw [Int.natAbs_natCast] at h1
      exact pkea5f66_mass_aux3 h1 (hMh R m Kh (x0 R m H J) hR hm hy0)
    have hV : ∀ (U : ℝ) (Kh : ℕ), massM specModel R (jSet (Jd J)) (jCoef (twist γ J t)) U (x0 R m H J) +
        massH specModel R (jSet (Jd J)) (jCoef (twist γ J t)) Kh (x0 R m H J) ≤
        (KVa + KVh) * ((x0 R m H J ^ 2 + J / R) * ((R : ℝ) * (J + 1) * x0 R m H J) ^ δ) *
          ∑ j ∈ Jd J, ‖γ j‖ ^ 2 :=
      fun U Kh => pkea5f66_mass_aux4 (hV1 U) (hV2 Kh)
    have key := hSp R m (Jd J) (twist γ J t) φ (x0 R m H J) N _ _ hR hm hI0 hy0 hφ hM hV
    exact pkea5f66_post_combine (KO := KO) (S := ∑ j ∈ Jd J, ‖γ j‖ ^ 2) (by linarith) hKM hKV hN hy00
      (mul_nonneg hc0 hd0) key
  ·
    have hM : ∀ U : ℝ, massM specModel R {-(m : ℤ)} one U (x0 R m H J) ≤
        (KMa + KMh) * ((x0 R m H J ^ 2 + Real.sqrt ((Nat.gcd R m : ℝ) * m) / R) *
          ((R : ℝ) * m * x0 R m H J) ^ δ) := by
      intro U
      have h1 := hMa R (-(m : ℤ)) U (x0 R m H J) hR (neg_ne_zero.mpr hm0) hy0
      rw [Int.natAbs_neg, Int.natAbs_natCast] at h1
      exact pkea5f66_mass_aux1 h1 (by linarith) ha0 hb0
    have hV : ∀ U : ℝ, massM specModel R (jSet (Jd J)) (jCoef (twist γ J t)) U (x0 R m H J) ≤
        (KVa + KVh) * ((x0 R m H J ^ 2 + J / R) * ((R : ℝ) * (J + 1) * x0 R m H J) ^ δ) *
          ∑ j ∈ Jd J, ‖γ j‖ ^ 2 :=
      fun U => pkea5f66_mass_aux2 (hV1 U) (by linarith) hc0 hd0 hS0
    have key := hOp R m (Jd J) (twist γ J t) φ (x0 R m H J) N _ _ hR hm hI0 hy0 hφ hM hV
    exact pkea5f66_post_combine (KS := KS) (S := ∑ j ∈ Jd J, ‖γ j‖ ^ 2) (by linarith) hKM hKV hN hy00
      (mul_nonneg hc0 hd0) key

private lemma pkea5f66_eps_sqrt {a b Bb δ ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hB : 1 ≤ Bb) (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hδε : 2 * δ ≤ ε) (hab : a * b ≤ 2000 * Bb ^ 4) :
    Real.sqrt (a ^ δ) * Real.sqrt (b ^ δ) ≤ 2000 * Bb ^ ε := by
  have hB0 : 0 < Bb := by linarith
  rw [← Real.sqrt_mul (Real.rpow_nonneg ha δ), ← Real.mul_rpow ha hb]
  have h1 : (a * b) ^ δ ≤ (2000 * Bb ^ 4) ^ δ := Real.rpow_le_rpow (mul_nonneg ha hb) hab hδ
  have h2 : (2000 * Bb ^ 4) ^ δ = (2000 : ℝ) ^ δ * Bb ^ (4 * δ) := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    congr 1
    rw [show (4 : ℝ) * δ = ((4 : ℕ) : ℝ) * δ by norm_num, Real.rpow_natCast_mul hB0.le]
  have h3 : (2000 : ℝ) ^ δ ≤ 2000 ^ 2 := by
    calc (2000 : ℝ) ^ δ ≤ (2000 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ1
      _ = 2000 := Real.rpow_one _
      _ ≤ 2000 ^ 2 := by norm_num
  have h4 : Bb ^ (4 * δ) ≤ (Bb ^ ε) ^ 2 := by
    calc Bb ^ (4 * δ) ≤ Bb ^ (ε + ε) := Real.rpow_le_rpow_of_exponent_le hB (by linarith)
      _ = (Bb ^ ε) ^ 2 := by rw [Real.rpow_add hB0, sq]
  have h5 : (a * b) ^ δ ≤ (2000 * Bb ^ ε) ^ 2 := by
    calc (a * b) ^ δ ≤ (2000 : ℝ) ^ δ * Bb ^ (4 * δ) := h1.trans_eq h2
      _ ≤ 2000 ^ 2 * (Bb ^ ε) ^ 2 :=
          mul_le_mul h3 h4 (by positivity) (by positivity)
      _ = (2000 * Bb ^ ε) ^ 2 := by ring
  calc Real.sqrt ((a * b) ^ δ) ≤ Real.sqrt ((2000 * Bb ^ ε) ^ 2) := Real.sqrt_le_sqrt h5
    _ = 2000 * Bb ^ ε := Real.sqrt_sq (by positivity)

private lemma pkea5f66_final_real {L K1 KP C P7 x A U V E F Bε p sh : ℝ}
    (hL : L ≤ K1 * C * P7 * (KP * K1 / x * Real.sqrt (U * E) * Real.sqrt (V * F) * A))
    (hK1 : 0 ≤ K1) (hKP : 0 ≤ KP) (hC : 0 ≤ C) (hP7 : 0 ≤ P7) (hx : 0 ≤ x) (hA : 0 ≤ A)
    (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hEF : Real.sqrt E * Real.sqrt F ≤ 2000 * Bε)
    (hsh : C / x * Real.sqrt U * Real.sqrt V * A * P7 * Bε ≤ p * sh) :
    L ≤ K1 * K1 * KP * 2000 * p * sh := by
  rw [Real.sqrt_mul hU, Real.sqrt_mul hV] at hL
  have hZ : 0 ≤ C / x * Real.sqrt U * Real.sqrt V * A * P7 := by positivity
  have hK : 0 ≤ K1 * K1 * KP := by positivity
  have hK' : 0 ≤ K1 * K1 * KP * 2000 := by positivity
  calc L ≤ K1 * C * P7 * (KP * K1 / x * (Real.sqrt U * Real.sqrt E) *
        (Real.sqrt V * Real.sqrt F) * A) := hL
    _ = (K1 * K1 * KP) * (Real.sqrt E * Real.sqrt F) *
        (C / x * Real.sqrt U * Real.sqrt V * A * P7) := by ring
    _ ≤ (K1 * K1 * KP) * (2000 * Bε) * (C / x * Real.sqrt U * Real.sqrt V * A * P7) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEF hK) hZ
    _ = (K1 * K1 * KP * 2000) * (C / x * Real.sqrt U * Real.sqrt V * A * P7 * Bε) := by ring
    _ ≤ (K1 * K1 * KP * 2000) * (p * sh) := mul_le_mul_of_nonneg_left hsh hK'
    _ = K1 * K1 * KP * 2000 * p * sh := by ring

theorem chain_main (hO : OppPost specModel) (hS : SamePost specModel) : RegionBound RegST4 (1 / 2) := by
  intro ω hω ε hε
  obtain ⟨δ, hδ, hδ2, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 2 * δ ≤ ε := by
    refine ⟨min ε 1 / 2, half_pos (lt_min hε one_pos), ?_, ?_⟩
    · have := min_le_right ε 1; linarith
    · have := min_le_left ε 1; linarith
  obtain ⟨K1, hK1, hMel⟩ := mellin_step ω hω
  obtain ⟨KP, hKP, hPost⟩ := post_bound hO hS hδ hδ2
  refine ⟨K1 * K1 * KP * 2000 * (8 * Real.pi), by positivity, ?_⟩
  intro R m H J τ s γ hA hP
  obtain ⟨φ, hφ, himp⟩ := hMel R m H J τ s γ hA
  obtain ⟨hC1, -, hx0, hB1⟩ := st4_facts hA hP
  have hA' := hA
  obtain ⟨hR, hm, hH, hJ, -⟩ := hA'
  have hy00 : 0 < x0 R m H J := by linarith [Real.pi_pos]
  have hJ0 : 0 < J := by linarith
  have hAn : 0 ≤ Anorm J γ := Real.sqrt_nonneg _
  have hQ0 : 0 ≤ KP * K1 / x0 R m H J *
      Real.sqrt ((x0 R m H J ^ 2 + Real.sqrt ((Nat.gcd R m : ℝ) * m) / R) *
        ((R : ℝ) * m * x0 R m H J) ^ δ) *
      Real.sqrt ((x0 R m H J ^ 2 + J / R) * ((R : ℝ) * (J + 1) * x0 R m H J) ^ δ) * Anorm J γ := by
    positivity
  have hgeo : ∀ t : ℝ, ‖geo s R m (Jd J) (twist γ J t) (φ t)‖ ≤
      (KP * K1 / x0 R m H J *
        Real.sqrt ((x0 R m H J ^ 2 + Real.sqrt ((Nat.gcd R m : ℝ) * m) / R) *
          ((R : ℝ) * m * x0 R m H J) ^ δ) *
        Real.sqrt ((x0 R m H J ^ 2 + J / R) * ((R : ℝ) * (J + 1) * x0 R m H J) ^ δ) * Anorm J γ) *
        (1 + |t|) ^ 6 := by
    intro t
    have h := hPost R m H J τ s γ hA hP t (K1 * (1 + |t|) ^ 6) (φ t) (hφ t)
    calc _ ≤ _ := h
      _ = _ := by ring
  have hL := himp _ hQ0 hgeo
  have hsh := shape_lower_st4 (τ := τ) (ε := ε) γ hA hP hε.le
  have hRr : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hJ1 : 0 ≤ J + 1 := by linarith
  have ha0 : 0 ≤ (R : ℝ) * m * x0 R m H J := by positivity
  have hb0 : 0 ≤ (R : ℝ) * (J + 1) * x0 R m H J := by positivity
  have hEF := pkea5f66_eps_sqrt (a := (R : ℝ) * m * x0 R m H J) (b := (R : ℝ) * (J + 1) * x0 R m H J)
    ha0 hb0
    hB1.le hδ.le (by linarith) hδε (eps_book hR hm hH hJ)
  have hC0 : 0 ≤ H * Real.sqrt R := by linarith
  exact pkea5f66_final_real hL hK1.le hKP.le hC0 (by positivity) hy00.le hAn (by positivity)
    (add_nonneg (sq_nonneg _) (div_nonneg hJ0.le hRr)) hEF hsh

end BlueMod.FI
end

