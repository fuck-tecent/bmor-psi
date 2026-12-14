import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart004
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart005
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart006
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart007

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryFourierIntegral

noncomputable section

open MeasureTheory Set

open scoped FourierTransform SchwartzMap

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem dyadicCutoffMass_eq_integral :
    dyadicCutoffMass = ∫ x : ℝ, dyadicCutoff x := by
  unfold dyadicCutoffMass
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq]
  simp [dyadicCutoffSchwartz_apply, integral_complex_ofReal]

theorem scaledDyadicCutoff_integral {M : ℝ} (hM : 0 < M) :
    (∫ x : ℝ, scaledDyadicCutoff M x) = M * dyadicCutoffMass := by
  simpa only [scaledDyadicCutoff, abs_of_pos hM, smul_eq_mul,
    ← dyadicCutoffMass_eq_integral] using
    (Measure.integral_comp_div dyadicCutoff M)

theorem dyadicCutoffMass_nonneg : 0 ≤ dyadicCutoffMass := by
  rw [dyadicCutoffMass_eq_integral]
  exact integral_nonneg dyadicCutoff_nonneg

theorem dyadicCutoffMass_le_three : dyadicCutoffMass ≤ 3 := by
  have he : (∫ x in Icc (1 / 2 : ℝ) 3, dyadicCutoff x) = dyadicCutoffMass := by
    rw [dyadicCutoffMass_eq_integral]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    by_contra hn
    exact hx (dyadicCutoff_tsupport_subset (subset_closure hn))
  have hb := norm_setIntegral_le_of_norm_le_const
    (μ := volume) (s := Icc (1 / 2 : ℝ) 3) (C := 1)
    isCompact_Icc.measure_lt_top
    (fun x _ ↦ show ‖dyadicCutoff x‖ ≤ 1 by
      rw [Real.norm_eq_abs, abs_of_nonneg (dyadicCutoff_nonneg x)]
      exact dyadicCutoff_le_one x)
  rw [he, Real.norm_eq_abs, abs_of_nonneg dyadicCutoffMass_nonneg] at hb
  norm_num [Real.volume_real_Icc] at hb
  linarith

theorem scaledDyadicCutoff_mul_integrable {M : ℝ} (hM : 0 < M)
    {F : ℝ → ℂ} (hF : Continuous F) :
    Integrable (fun x ↦ (scaledDyadicCutoff M x : ℂ) * F x) := by
  have hc : Continuous (fun x ↦ (scaledDyadicCutoff M x : ℂ)) :=
    Complex.continuous_ofReal.comp (scaledDyadicCutoff_contDiff M).continuous
  have hs : HasCompactSupport (fun x ↦ (scaledDyadicCutoff M x : ℂ)) :=
    (scaledDyadicCutoff_hasCompactSupport hM).comp_left
      (g := Complex.ofRealCLM) (map_zero _)
  exact (hc.mul hF).integrable_of_hasCompactSupport hs.mul_right

def wFourierExponential (a : ℤ) (q r n₁ n₂ : ℕ) (h : ℤ) (x : ℝ) : ℂ :=
  (((q.lcm r : ℝ)⁻¹ : ℝ) : ℂ) *
    (Real.fourierChar (-(x * ((h : ℝ) / (q.lcm r : ℝ)))) : ℂ) *
    fourier h ((productCRTResidue q r n₁ n₂ a : ℝ) / (q.lcm r : ℝ) : UnitAddCircle)

theorem wFourierExponential_continuous
    (a : ℤ) (q r n₁ n₂ : ℕ) (h : ℤ) :
    Continuous (wFourierExponential a q r n₁ n₂ h) := by
  unfold wFourierExponential
  fun_prop

theorem wPoissonFrequency_eq_integral {M : ℝ} (hM : 0 < M)
    (a : ℤ) (q r n₁ n₂ : ℕ) {h : ℤ} (hh : h ≠ 0) :
    wPoissonFrequency M a q r n₁ n₂ h =
      ∫ x : ℝ, (scaledDyadicCutoff M x : ℂ) *
        wFourierExponential a q r n₁ n₂ h x := by
  unfold wPoissonFrequency dyadicCutoffPoissonRemainder
  rw [ite_eq_right hh]
  have hfreq : M / (q.lcm r : ℝ) * (h : ℝ) =
      M * ((h : ℝ) / (q.lcm r : ℝ)) := by ring
  rw [hfreq]
  have hscale := scaledDyadicCutoff_fourier hM ((h : ℝ) / (q.lcm r : ℝ))
  have he :
      (M / (q.lcm r : ℝ)) • (𝓕 dyadicCutoffSchwartz)
          (M * ((h : ℝ) / (q.lcm r : ℝ))) =
        (q.lcm r : ℝ)⁻¹ •
          𝓕 (fun x ↦ (scaledDyadicCutoff M x : ℂ)) ((h : ℝ) / (q.lcm r : ℝ)) := by
    rw [hscale, smul_smul]
    congr 1
    ring
  rw [he, Real.fourier_real_eq, ← integral_smul, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [wFourierExponential, Circle.smul_def, smul_eq_mul, Complex.real_smul]
  ring

def wFourierExponentialSum {ι : Type*} (T : Finset ι) (A : ι → ℝ)
    (a : ℤ) (q r n₁ n₂ : ι → ℕ) (h : ι → ℤ) (x : ℝ) : ℂ :=
  ∑ i ∈ T, (A i : ℂ) * wFourierExponential a (q i) (r i) (n₁ i) (n₂ i) (h i) x

theorem wFourierExponentialSum_continuous {ι : Type*} (T : Finset ι)
    (A : ι → ℝ) (a : ℤ) (q r n₁ n₂ : ι → ℕ) (h : ι → ℤ) :
    Continuous (wFourierExponentialSum T A a q r n₁ n₂ h) := by
  unfold wFourierExponentialSum
  exact continuous_finsetSum T fun i _ ↦
    continuous_const.mul (wFourierExponential_continuous a (q i) (r i) (n₁ i) (n₂ i) (h i))

theorem sum_wPoissonFrequency_eq_integral {ι : Type*} {M : ℝ} (hM : 0 < M)
    (T : Finset ι) (A : ι → ℝ) (a : ℤ) (q r n₁ n₂ : ι → ℕ)
    (h : ι → ℤ) (hh : ∀ i ∈ T, h i ≠ 0) :
    (∑ i ∈ T, (A i : ℂ) * wPoissonFrequency M a (q i) (r i) (n₁ i) (n₂ i) (h i)) =
      ∫ x : ℝ, (scaledDyadicCutoff M x : ℂ) *
        wFourierExponentialSum T A a q r n₁ n₂ h x := by
  classical
  unfold wFourierExponentialSum
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum T]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [wPoissonFrequency_eq_integral hM a _ _ _ _ (hh i hi), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    ring
  · intro i _
    exact scaledDyadicCutoff_mul_integrable hM
      (continuous_const.mul (wFourierExponential_continuous a (q i) (r i) (n₁ i) (n₂ i) (h i)))

theorem norm_scaledDyadicCutoff_integral_le {M : ℝ} (hM : 0 < M)
    (F : ℝ → ℂ) (B : ℝ)
    (hB : ∀ x ∈ Icc (M / 2) (3 * M), ‖F x‖ ≤ B) :
    ‖∫ x : ℝ, (scaledDyadicCutoff M x : ℂ) * F x‖ ≤
      (M * dyadicCutoffMass) * B := by
  have hint : Integrable (scaledDyadicCutoff M) :=
    (scaledDyadicCutoff_contDiff M).continuous.integrable_of_hasCompactSupport
      (scaledDyadicCutoff_hasCompactSupport hM)
  calc
    _ ≤ ∫ x : ℝ, scaledDyadicCutoff M x * B := by
      apply norm_integral_le_of_norm_le (hint.mul_const B)
      filter_upwards [] with x
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (scaledDyadicCutoff_nonneg M x)]
      by_cases hx : scaledDyadicCutoff M x = 0
      · simp [hx]
      · exact mul_le_mul_of_nonneg_left
          (hB x (scaledDyadicCutoff_mem_Icc_of_ne_zero hM hx))
          (scaledDyadicCutoff_nonneg M x)
    _ = _ := by rw [integral_mul_const, scaledDyadicCutoff_integral hM]

theorem norm_sum_wPoissonFrequency_le {ι : Type*} {M : ℝ} (hM : 0 < M)
    (T : Finset ι) (A : ι → ℝ) (a : ℤ) (q r n₁ n₂ : ι → ℕ)
    (h : ι → ℤ) (hh : ∀ i ∈ T, h i ≠ 0) (B : ℝ)
    (hB : ∀ x ∈ Icc (M / 2) (3 * M),
      ‖wFourierExponentialSum T A a q r n₁ n₂ h x‖ ≤ B) :
    ‖∑ i ∈ T, (A i : ℂ) * wPoissonFrequency M a (q i) (r i) (n₁ i) (n₂ i) (h i)‖ ≤
      (M * dyadicCutoffMass) * B := by
  rw [sum_wPoissonFrequency_eq_integral hM T A a q r n₁ n₂ h hh]
  exact norm_scaledDyadicCutoff_integral_le hM _ B hB

def wFourierExponentialSup {ι : Type*} (M : ℝ) (T : Finset ι) (A : ι → ℝ)
    (a : ℤ) (q r n₁ n₂ : ι → ℕ) (h : ι → ℤ) : ℝ :=
  sSup ((fun x ↦ ‖wFourierExponentialSum T A a q r n₁ n₂ h x‖) ''
    Icc (M / 2) (3 * M))

theorem wFourierExponentialSum_le_sup {ι : Type*} (M : ℝ) (T : Finset ι)
    (A : ι → ℝ) (a : ℤ) (q r n₁ n₂ : ι → ℕ) (h : ι → ℤ)
    {x : ℝ} (hx : x ∈ Icc (M / 2) (3 * M)) :
    ‖wFourierExponentialSum T A a q r n₁ n₂ h x‖ ≤
      wFourierExponentialSup M T A a q r n₁ n₂ h := by
  apply le_csSup
  · exact isCompact_Icc.bddAbove_image
      (wFourierExponentialSum_continuous T A a q r n₁ n₂ h).norm.continuousOn
  · exact mem_image_of_mem _ hx

theorem wFourierExponentialSup_attained {ι : Type*} {M : ℝ} (hM : 0 < M)
    (T : Finset ι) (A : ι → ℝ) (a : ℤ) (q r n₁ n₂ : ι → ℕ) (h : ι → ℤ) :
    ∃ x ∈ Icc (M / 2) (3 * M),
      wFourierExponentialSup M T A a q r n₁ n₂ h =
        ‖wFourierExponentialSum T A a q r n₁ n₂ h x‖ := by
  have hne : (Icc (M / 2) (3 * M)).Nonempty := ⟨M, by constructor <;> linarith⟩
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn hne
    (wFourierExponentialSum_continuous T A a q r n₁ n₂ h).norm.continuousOn
  refine ⟨x, hx, le_antisymm ?_ (wFourierExponentialSum_le_sup M T A a q r n₁ n₂ h hx)⟩
  apply csSup_le (hne.image _)
  rintro _ ⟨y, hy, rfl⟩
  exact hmax hy

theorem norm_sum_wPoissonFrequency_le_sup {ι : Type*} {M : ℝ} (hM : 0 < M)
    (T : Finset ι) (A : ι → ℝ) (a : ℤ) (q r n₁ n₂ : ι → ℕ)
    (h : ι → ℤ) (hh : ∀ i ∈ T, h i ≠ 0) :
    ‖∑ i ∈ T, (A i : ℂ) * wPoissonFrequency M a (q i) (r i) (n₁ i) (n₂ i) (h i)‖ ≤
      (M * dyadicCutoffMass) * wFourierExponentialSup M T A a q r n₁ n₂ h :=
  norm_sum_wPoissonFrequency_le hM T A a q r n₁ n₂ h hh _
    (fun _ hx ↦ wFourierExponentialSum_le_sup M T A a q r n₁ n₂ h hx)

theorem norm_sum_wPoissonFrequency_le_three_mul_max {ι : Type*} {M : ℝ}
    (hM : 0 < M) (T : Finset ι) (A : ι → ℝ) (a : ℤ)
    (q r n₁ n₂ : ι → ℕ) (h : ι → ℤ) (hh : ∀ i ∈ T, h i ≠ 0) :
    ∃ y ∈ Icc (1 / 2 : ℝ) 3,
      (∀ z ∈ Icc (1 / 2 : ℝ) 3,
        ‖wFourierExponentialSum T A a q r n₁ n₂ h (M * z)‖ ≤
          ‖wFourierExponentialSum T A a q r n₁ n₂ h (M * y)‖) ∧
      ‖∑ i ∈ T, (A i : ℂ) * wPoissonFrequency M a (q i) (r i) (n₁ i) (n₂ i) (h i)‖ ≤
        3 * M * ‖wFourierExponentialSum T A a q r n₁ n₂ h (M * y)‖ := by
  obtain ⟨x, hx, he⟩ := wFourierExponentialSup_attained hM T A a q r n₁ n₂ h
  have hxy : M * (x / M) = x := by field_simp
  refine ⟨x / M, ⟨(le_div_iff₀ hM).mpr (by linarith [hx.1]),
    (div_le_iff₀ hM).mpr hx.2⟩, ?_, ?_⟩
  · intro z hz
    rw [hxy, ← he]
    apply wFourierExponentialSum_le_sup
    constructor <;> nlinarith [hz.1, hz.2]
  · rw [hxy]
    calc
      _ ≤ (M * dyadicCutoffMass) * ‖wFourierExponentialSum T A a q r n₁ n₂ h x‖ := by
        rw [← he]
        exact norm_sum_wPoissonFrequency_le_sup hM T A a q r n₁ n₂ h hh
      _ ≤ (M * 3) * ‖wFourierExponentialSum T A a q r n₁ n₂ h x‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left dyadicCutoffMass_le_three hM.le) (norm_nonneg _)
      _ = _ := by ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryHarcosEulerSeries

noncomputable section

open Finset

open scoped Polynomial

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def harcosEulerGeometric (d : ℕ) (c : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ if d ∣ n then c ^ (n / d) else 0

theorem harcosEulerGeometric_step (d : ℕ) (hd : 0 < d) (c : ℂ) :
    harcosEulerGeometric d c =
      1 + PowerSeries.C c * PowerSeries.X ^ d * harcosEulerGeometric d c := by
  apply PowerSeries.ext
  intro n
  rw [map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  by_cases hn : d ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hne : d + m ≠ 0 := by omega
    simp only [harcosEulerGeometric, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      ite_eq_right hne, zero_add, Nat.le_add_right, ite_true, Nat.add_sub_cancel_left,
      Nat.dvd_add_self_left, Nat.add_div_left _ hd]
    split_ifs <;> simp [pow_succ, mul_comm]
  · have hlt : n < d := by omega
    simp only [ite_eq_right hn, mul_zero, add_zero, harcosEulerGeometric,
      PowerSeries.coeff_mk, PowerSeries.coeff_one]
    by_cases hz : n = 0
    · simp [hz]
    · rw [ite_eq_right hz, ite_eq_right]
      exact fun h ↦ (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) h).not_gt hlt

theorem harcosEulerGeometric_mul (d : ℕ) (hd : 0 < d) (c : ℂ) :
    (1 - PowerSeries.C c * PowerSeries.X ^ d) * harcosEulerGeometric d c = 1 := by
  have h := harcosEulerGeometric_step d hd c
  linear_combination h

variable {p : ℕ} [Fact p.Prime]

def harcosEulerSeries (η : (ZMod p)[X] →* ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (harcosEulerCoefficient η)

private def wu1563_eulerMarkedSeries (η : (ZMod p)[X] →* ℂ) (k : (ZMod p)[X]) :
    PowerSeries ℂ :=
  PowerSeries.mk (harcosEulerMarked η k)

private theorem wu1563_eulerMarkedSeries_step (η : (ZMod p)[X] →* ℂ)
    (k : (ZMod p)[X]) (hk : k.Monic) (hi : Irreducible k) :
    wu1563_eulerMarkedSeries η k = PowerSeries.C (η k) * PowerSeries.X ^ k.natDegree *
      (harcosEulerSeries η + wu1563_eulerMarkedSeries η k) := by
  apply PowerSeries.ext
  intro n
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  by_cases hn : k.natDegree ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    simp only [Nat.le_add_right, ite_true, Nat.add_sub_cancel_left,
      map_add, wu1563_eulerMarkedSeries, harcosEulerSeries, PowerSeries.coeff_mk]
    exact harcosEulerMarked_add_degree η k hk hi m
  · simp only [ite_eq_right hn, mul_zero, wu1563_eulerMarkedSeries, PowerSeries.coeff_mk]
    exact harcosEulerMarked_eq_zero η k n (by omega)

theorem harcosEulerMarked_series (η : (ZMod p)[X] →* ℂ)
    (k : (ZMod p)[X]) (hk : k.Monic) (hi : Irreducible k) :
    PowerSeries.mk (harcosEulerMarked η k) =
      (harcosEulerGeometric k.natDegree (η k) - 1) * harcosEulerSeries η := by
  have hd : 0 < k.natDegree := hi.natDegree_pos
  have hs := wu1563_eulerMarkedSeries_step η k hk hi
  have hg := harcosEulerGeometric_mul k.natDegree hd (η k)
  change wu1563_eulerMarkedSeries η k = _
  calc
    wu1563_eulerMarkedSeries η k =
        ((1 - PowerSeries.C (η k) * PowerSeries.X ^ k.natDegree) *
          harcosEulerGeometric k.natDegree (η k)) * wu1563_eulerMarkedSeries η k := by rw [hg, one_mul]
    _ = (harcosEulerGeometric k.natDegree (η k) - 1) * harcosEulerSeries η := by
      linear_combination harcosEulerGeometric k.natDegree (η k) * hs -
        harcosEulerSeries η * hg

def harcosEulerLog (η : (ZMod p)[X] →* ℂ) (N : ℕ) : PowerSeries ℂ :=
  ∑ k ∈ harcosEulerPrimes p N, PowerSeries.C (k.natDegree : ℂ) *
    (harcosEulerGeometric k.natDegree (η k) - 1)

theorem harcosEulerLog_mul_coeff (η : (ZMod p)[X] →* ℂ) (N n : ℕ) (hn : n ≤ N) :
    PowerSeries.coeff n (harcosEulerLog η N * harcosEulerSeries η) =
      (n : ℂ) * harcosEulerCoefficient η n := by
  classical
  rw [harcosEulerLog, sum_mul, map_sum]
  calc
    _ = ∑ k ∈ harcosEulerPrimes p N,
        (k.natDegree : ℂ) * harcosEulerMarked η k n := by
      apply sum_congr rfl
      intro k hk
      obtain ⟨hkm, hki, _⟩ := (mem_harcosEulerPrimes N k).mp hk
      rw [mul_assoc, ← harcosEulerMarked_series η k hkm hki,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    _ = _ := by
      rw [harcosEuler_degree_marked η n]
      symm
      apply sum_subset
      · intro k hk
        obtain ⟨hkm, hki, hkd⟩ := (mem_harcosEulerPrimes n k).mp hk
        exact (mem_harcosEulerPrimes N k).mpr ⟨hkm, hki, hkd.trans hn⟩
      · intro k hk hkn
        obtain ⟨hkm, hki, _⟩ := (mem_harcosEulerPrimes N k).mp hk
        have hd : n < k.natDegree := by
          by_contra! h
          exact hkn ((mem_harcosEulerPrimes n k).mpr ⟨hkm, hki, h⟩)
        rw [harcosEulerMarked_eq_zero η k n hd, mul_zero]

def harcosEulerLogCoefficient (η : (ZMod p)[X] →* ℂ) (n : ℕ) : ℂ := by
  classical
  exact ∑ d ∈ n.divisors, (d : ℂ) *
    ∑ k ∈ (harcosMonicPolynomials p d).filter Irreducible, η k ^ (n / d)

theorem harcosEulerLog_coeff (η : (ZMod p)[X] →* ℂ) (N n : ℕ) (hn : n ≤ N) :
    PowerSeries.coeff n (harcosEulerLog η N) = harcosEulerLogCoefficient η n := by
  classical
  by_cases hz : n = 0
  · subst n
    simp [harcosEulerLog, harcosEulerGeometric, harcosEulerLogCoefficient]
  rw [harcosEulerLog, map_sum]
  simp_rw [PowerSeries.coeff_C_mul, map_sub, harcosEulerGeometric,
    PowerSeries.coeff_mk, PowerSeries.coeff_one, ite_eq_right hz, sub_zero]
  rw [harcosEulerPrimes, sum_biUnion]
  · have hfilter : (range (N + 1)).filter (· ∣ n) = n.divisors := by
      ext d
      simp only [mem_filter, mem_range, Nat.mem_divisors]
      constructor
      · exact fun h ↦ ⟨h.2, hz⟩
      · intro h
        exact ⟨by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) h.1; omega, h.1⟩
    calc
      _ = ∑ d ∈ range (N + 1), if d ∣ n then (d : ℂ) *
          ∑ k ∈ (harcosMonicPolynomials p d).filter Irreducible,
            η k ^ (n / d) else 0 := by
        apply sum_congr rfl
        intro d _
        by_cases hd : d ∣ n
        · rw [ite_eq_left hd, mul_sum]
          apply sum_congr rfl
          intro k hk
          have hkdeg := ((mem_harcosMonicPolynomials d k).mp (mem_filter.mp hk).1).2
          rw [hkdeg, ite_eq_left hd]
        · rw [ite_eq_right hd]
          apply sum_eq_zero
          intro k hk
          have hkdeg := ((mem_harcosMonicPolynomials d k).mp (mem_filter.mp hk).1).2
          rw [hkdeg, ite_eq_right hd, mul_zero]
      _ = _ := by rw [← sum_filter, hfilter]; rfl
  · intro d _ e _ hde
    apply disjoint_left.mpr
    intro k hk hk'
    have hd := ((mem_harcosMonicPolynomials d k).mp (mem_filter.mp hk).1).2
    have he := ((mem_harcosMonicPolynomials e k).mp (mem_filter.mp hk').1).2
    exact hde (hd.symm.trans he)

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryHarcosEulerRoots

noncomputable section

open Finset

open scoped Polynomial

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

private theorem wu1564_euler_coeff_cancel (A F G : PowerSeries ℂ)
    (hA : PowerSeries.constantCoeff A = 1) (N : ℕ)
    (h : ∀ n ≤ N, PowerSeries.coeff n (F * A) = PowerSeries.coeff n (G * A)) :
    PowerSeries.coeff N F = PowerSeries.coeff N G := by
  obtain ⟨u, hu⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr
    (show IsUnit (PowerSeries.constantCoeff A) by rw [hA]; exact isUnit_one)
  have he : PowerSeries.coeff N ((F * A) * (↑u⁻¹ : PowerSeries ℂ)) =
      PowerSeries.coeff N ((G * A) * (↑u⁻¹ : PowerSeries ℂ)) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    apply sum_congr rfl
    intro ij hij
    rw [h ij.1 (by have := mem_antidiagonal.mp hij; omega)]
  simpa [mul_assoc, ← hu] using he

private def wu1564_eulerRootLog (α β : ℂ) : PowerSeries ℂ :=
  -((harcosEulerGeometric 1 α - 1) + (harcosEulerGeometric 1 β - 1))

private theorem wu1564_eulerRootLog_mul (α β : ℂ) :
    wu1564_eulerRootLog α β *
        ((1 - PowerSeries.C α * PowerSeries.X) * (1 - PowerSeries.C β * PowerSeries.X)) =
      PowerSeries.X * PowerSeries.derivative
        ((1 - PowerSeries.C α * PowerSeries.X) * (1 - PowerSeries.C β * PowerSeries.X)) := by
  have ha := harcosEulerGeometric_mul 1 (by omega) α
  have hb := harcosEulerGeometric_mul 1 (by omega) β
  simp only [pow_one] at ha hb
  simp only [wu1564_eulerRootLog, Derivation.leibniz, map_sub, PowerSeries.derivative_one,
    PowerSeries.derivative_C, PowerSeries.derivative_X, smul_eq_mul,
    mul_zero, mul_one, zero_sub]
  linear_combination
    -(1 - PowerSeries.C β * PowerSeries.X) * ha -
    (1 - PowerSeries.C α * PowerSeries.X) * hb

private theorem wu1564_eulerRootLog_coeff (α β : ℂ) (n : ℕ) (hn : n ≠ 0) :
    PowerSeries.coeff n (wu1564_eulerRootLog α β) = -(α ^ n + β ^ n) := by
  simp [wu1564_eulerRootLog, harcosEulerGeometric, PowerSeries.coeff_one, hn]

variable {p : ℕ} [Fact p.Prime]

theorem harcosEulerCoefficient_zero (η : (ZMod p)[X] →* ℂ) :
    harcosEulerCoefficient η 0 = 1 := by
  classical
  simp [harcosEulerCoefficient, harcosMonicPolynomials, harcosMonic_zero]

theorem harcosEulerLogCoefficient_eq_powerSum (η : (ZMod p)[X] →* ℂ) (α β : ℂ)
    (hA : harcosEulerSeries η =
      (1 - PowerSeries.C α * PowerSeries.X) * (1 - PowerSeries.C β * PowerSeries.X))
    (n : ℕ) (hn : n ≠ 0) :
    harcosEulerLogCoefficient η n = -(α ^ n + β ^ n) := by
  have h0 : PowerSeries.constantCoeff (harcosEulerSeries η) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, harcosEulerSeries,
      PowerSeries.coeff_mk, harcosEulerCoefficient_zero]
  have he := wu1564_euler_coeff_cancel (harcosEulerSeries η)
    (harcosEulerLog η n) (wu1564_eulerRootLog α β) h0 n (by
      intro j hj
      rw [harcosEulerLog_mul_coeff η n j hj, hA, wu1564_eulerRootLog_mul, ← hA]
      cases j with
      | zero => simp
      | succ j =>
          rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
            harcosEulerSeries, PowerSeries.coeff_mk]
          push_cast
          ring)
  rw [harcosEulerLog_coeff η n n le_rfl, wu1564_eulerRootLog_coeff α β n hn] at he
  exact he

theorem harcosEulerSeries_character (a b : ZMod p) :
    harcosEulerSeries (harcosEtaHom a b).toMonoidHom = harcosLSeries a b := by
  apply PowerSeries.ext
  intro n
  rw [harcosEulerSeries, harcosLSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    harcosCoefficient_eq_sum_monic]
  rfl

theorem harcosEuler_character_reciprocalRoots (a b : ZMod p) (ha : a ≠ 0)
    (n : ℕ) (hn : n ≠ 0) :
    harcosEulerLogCoefficient (harcosEtaHom a b).toMonoidHom n =
      -(harcosReciprocalRootPlus a b ^ n + harcosReciprocalRootMinus a b ^ n) := by
  apply harcosEulerLogCoefficient_eq_powerSum _ _ _ _ n hn
  rw [harcosEulerSeries_character]
  exact harcosLSeries_factorization a b ha

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryHarcosEulerIndex

noncomputable section

open Finset

open scoped Polynomial

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

variable {p : ℕ} [Fact p.Prime]

def harcosEulerNonzeroPrimes (p n : ℕ) [Fact p.Prime] : Finset (ZMod p)[X] := by
  classical
  exact (harcosEulerPrimes p n).filter fun k ↦ k.coeff 0 ≠ 0 ∧ k.natDegree ∣ n

theorem mem_harcosEulerNonzeroPrimes (n : ℕ) (hn : n ≠ 0) (k : (ZMod p)[X]) :
    k ∈ harcosEulerNonzeroPrimes p n ↔
      k.Monic ∧ Irreducible k ∧ k.coeff 0 ≠ 0 ∧ k.natDegree ∣ n := by
  classical
  simp only [harcosEulerNonzeroPrimes, mem_filter, mem_harcosEulerPrimes]
  constructor
  · exact fun ⟨⟨hm, hi, _⟩, hc, hd⟩ ↦ ⟨hm, hi, hc, hd⟩
  · rintro ⟨hm, hi, hc, hd⟩
    exact ⟨⟨hm, hi, Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd⟩, hc, hd⟩

theorem harcosEulerLogCoefficient_eq_flat (η : (ZMod p)[X] →* ℂ) (n : ℕ) (hn : n ≠ 0) :
    harcosEulerLogCoefficient η n =
      ∑ k ∈ (harcosEulerPrimes p n).filter (fun k ↦ k.natDegree ∣ n),
        (k.natDegree : ℂ) * η k ^ (n / k.natDegree) := by
  classical
  rw [← harcosEulerLog_coeff η n n le_rfl, harcosEulerLog, map_sum, sum_filter]
  apply sum_congr rfl
  intro k _
  simp only [PowerSeries.coeff_C_mul, map_sub, harcosEulerGeometric,
    PowerSeries.coeff_mk, PowerSeries.coeff_one, ite_eq_right hn, sub_zero]
  split_ifs <;> simp

theorem harcosEuler_character_eq_nonzeroPrime_sum (a b : ZMod p)
    (n : ℕ) (hn : n ≠ 0) :
    harcosEulerLogCoefficient (harcosEtaHom a b).toMonoidHom n =
      ∑ k ∈ harcosEulerNonzeroPrimes p n,
        (k.natDegree : ℂ) * harcosEta a b k ^ (n / k.natDegree) := by
  classical
  rw [harcosEulerLogCoefficient_eq_flat _ n hn]
  change (∑ k ∈ (harcosEulerPrimes p n).filter (fun k ↦ k.natDegree ∣ n),
    (k.natDegree : ℂ) * harcosEta a b k ^ (n / k.natDegree)) = _
  symm
  apply sum_subset
  · intro k hk
    obtain ⟨hkm, hki, hc, hd⟩ := (mem_harcosEulerNonzeroPrimes n hn k).mp hk
    exact mem_filter.mpr ⟨(mem_harcosEulerPrimes n k).mpr
      ⟨hkm, hki, Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd⟩, hd⟩
  · intro k hk hkn
    obtain ⟨hkp, hd⟩ := mem_filter.mp hk
    obtain ⟨hkm, hki, hle⟩ := (mem_harcosEulerPrimes n k).mp hkp
    have hc : k.coeff 0 = 0 := by
      by_contra h
      exact hkn ((mem_harcosEulerNonzeroPrimes n hn k).mpr ⟨hkm, hki, h, hd⟩)
    have he : n / k.natDegree ≠ 0 := by
      have := Nat.div_pos hle hki.natDegree_pos
      omega
    simp [harcosEta, hc, he]

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryHarcosCharacter

noncomputable section

open Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

variable (p : ℕ) [Fact p.Prime]

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F]

def harcosTraceKloosterman (a b m : ZMod p) : ℂ :=
  ∑ t : Fˣ, ZMod.stdAddChar (m * Algebra.trace (ZMod p) F
    (algebraMap (ZMod p) F a * (t : F) +
      algebraMap (ZMod p) F b * (t : F)⁻¹))

theorem harcosTraceKloosterman_zero (a b : ZMod p) :
    harcosTraceKloosterman p F a b 0 = Fintype.card Fˣ := by
  simp [harcosTraceKloosterman]

theorem harcosTraceKloosterman_frequency_sum (a b : ZMod p) :
    ∑ m : ZMod p, harcosTraceKloosterman p F a b m =
      (p : ℂ) * ((univ.filter fun t : Fˣ =>
        Algebra.trace (ZMod p) F
          (algebraMap (ZMod p) F a * (t : F) +
            algebraMap (ZMod p) F b * (t : F)⁻¹) = 0).card : ℂ) := by
  unfold harcosTraceKloosterman
  rw [sum_comm]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card]
  rw [card_filter, Nat.cast_sum, mul_sum]
  apply sum_congr rfl
  intro t _
  split_ifs <;> simp

theorem harcosTraceKloosterman_sum_eq_curve [CharP F p]
    (hp2 : p ≠ 2) (a b : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∑ m : ZMod p, harcosTraceKloosterman p F a b m =
      (harcosCurvePointCount p (algebraMap (ZMod p) F a)
        (algebraMap (ZMod p) F b) : ℂ) := by
  rw [harcosTraceKloosterman_frequency_sum,
    harcosCurvePointCount_eq_prime_mul_traceZero p hp2 _ _
      (fun h => ha ((algebraMap (ZMod p) F).injective (h.trans (map_zero _).symm)))
      (fun h => hb ((algebraMap (ZMod p) F).injective (h.trans (map_zero _).symm))),
    Nat.cast_mul]

theorem harcosTraceKloosterman_nonzero_sum_eq_curve [CharP F p]
    (hp2 : p ≠ 2) (a b : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∑ m ∈ (univ : Finset (ZMod p)).erase 0, harcosTraceKloosterman p F a b m =
      (harcosCurvePointCount p (algebraMap (ZMod p) F a)
        (algebraMap (ZMod p) F b) : ℂ) - (Fintype.card F : ℂ) + 1 := by
  have h := sum_erase_add (univ : Finset (ZMod p))
    (fun m => harcosTraceKloosterman p F a b m) (mem_univ 0)
  rw [harcosTraceKloosterman_sum_eq_curve p F hp2 a b ha hb,
    harcosTraceKloosterman_zero, Fintype.card_units,
    Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Fintype.card F))),
    Nat.cast_one] at h
  linear_combination h

theorem harcosTraceKloosterman_nonzero_sum_bound [CharP F p]
    (hp2 : p ≠ 2) (a b : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0)
    (n : ℕ) (hcard : Fintype.card F = p ^ n) (hn : 4 ≤ n) :
    ‖∑ m ∈ (univ : Finset (ZMod p)).erase 0,
      harcosTraceKloosterman p F a b m‖ ≤
        8 * (p : ℝ) * ⌈Real.sqrt ((p : ℝ) ^ n)⌉₊ + 1 := by
  have ha' : algebraMap (ZMod p) F a ≠ 0 :=
    fun h => ha ((algebraMap (ZMod p) F).injective (h.trans (map_zero _).symm))
  have hb' : algebraMap (ZMod p) F b ≠ 0 :=
    fun h => hb ((algebraMap (ZMod p) F).injective (h.trans (map_zero _).symm))
  have h := harcos_curve_pointCount_bound_of_card_eq_pow p n
    (Fact.out : p.Prime) hp2 _ _ ha' hb' hcard hn
  rw [harcosTraceKloosterman_nonzero_sum_eq_curve p F hp2 a b ha hb, hcard,
    Nat.cast_pow]
  calc
    _ ≤ ‖(harcosCurvePointCount p (algebraMap (ZMod p) F a)
      (algebraMap (ZMod p) F b) : ℂ) - (p : ℂ) ^ n‖ + ‖(1 : ℂ)‖ :=
        norm_add_le _ _
    _ = |(harcosCurvePointCount p (algebraMap (ZMod p) F a)
      (algebraMap (ZMod p) F b) : ℝ) - (p : ℝ) ^ n| + 1 := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast p,
          ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, norm_one]
    _ ≤ _ := by linarith

def harcosExtensionKloosterman (a b m : ZMod p) (n : ℕ) : ℂ := by
  letI := Fintype.ofFinite (GaloisField p n)
  letI := Classical.decEq (GaloisField p n)
  exact harcosTraceKloosterman p (GaloisField p n) a b m

theorem harcosExtensionKloosterman_nonzero_sum_bound
    (hp2 : p ≠ 2) (a b : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0)
    (n : ℕ) (hn : 4 ≤ n) :
    ‖∑ m ∈ (univ : Finset (ZMod p)).erase 0,
      harcosExtensionKloosterman p a b m n‖ ≤
        8 * (p : ℝ) * ⌈Real.sqrt ((p : ℝ) ^ n)⌉₊ + 1 := by
  let := Fintype.ofFinite (GaloisField p n)
  let := Classical.decEq (GaloisField p n)
  apply harcosTraceKloosterman_nonzero_sum_bound p (GaloisField p n) hp2 a b ha hb n
  · simpa only [Nat.card_eq_fintype_card] using GaloisField.card p n (by omega)
  · exact hn

theorem harcosExtensionKloosterman_total_growth
    (hp2 : p ≠ 2) (a b : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0)
    (n : ℕ) (hn : 4 ≤ n) :
    ‖∑ m ∈ (univ : Finset (ZMod p)).erase 0,
      harcosExtensionKloosterman p a b m n‖ ≤
        (16 * (p : ℝ) + 1) * Real.sqrt (p : ℝ) ^ n := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hroot : 1 ≤ Real.sqrt (p : ℝ) ^ n :=
    one_le_pow₀ (Real.one_le_sqrt.mpr hp)
  have hsqrt : Real.sqrt ((p : ℝ) ^ n) = Real.sqrt (p : ℝ) ^ n := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity), ← pow_mul, mul_comm n 2, pow_mul,
      Real.sq_sqrt (by positivity)]
  have hceil := Nat.ceil_lt_add_one (Real.sqrt_nonneg ((p : ℝ) ^ n))
  rw [hsqrt] at hceil
  have h := harcosExtensionKloosterman_nonzero_sum_bound p hp2 a b ha hb n hn
  rw [hsqrt] at h
  have hpay : (⌈Real.sqrt (p : ℝ) ^ n⌉₊ : ℝ) ≤ 2 * Real.sqrt (p : ℝ) ^ n := by
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hpay (show 0 ≤ 8 * (p : ℝ) by positivity)]

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryHarcosMinpoly

noncomputable section

open Polynomial IntermediateField Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

section General

variable (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L]

omit [FiniteDimensional K L] in

private theorem wu1566_adjoin_inv_eq (t : L) : K⟮t⁻¹⟯ = K⟮t⟯ := by
  apply le_antisymm
  · exact adjoin_simple_le_iff.mpr ((K⟮t⟯).inv_mem (mem_adjoin_simple_self K t))
  · apply adjoin_simple_le_iff.mpr
    simpa only [inv_inv] using
      (K⟮t⁻¹⟯).inv_mem (mem_adjoin_simple_self K t⁻¹)

theorem harcos_minpoly_inv_natDegree (t : L) :
    (minpoly K t⁻¹).natDegree = (minpoly K t).natDegree := by
  rw [← adjoin.finrank (IsIntegral.of_finite K t⁻¹),
    ← adjoin.finrank (IsIntegral.of_finite K t), wu1566_adjoin_inv_eq]

theorem harcos_minpoly_inv (t : L) (ht : t ≠ 0) :
    minpoly K t⁻¹ = (minpoly K t).reverse * C ((minpoly K t).coeff 0)⁻¹ := by
  have hc := minpoly.coeff_zero_ne_zero (IsIntegral.of_finite K t) ht
  have hl : (minpoly K t).reverse.leadingCoeff = (minpoly K t).coeff 0 := by
    rw [reverse_leadingCoeff, trailingCoeff_eq_coeff_zero hc]
  apply Eq.symm
  apply eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (IsIntegral.of_finite K t⁻¹))
  · rw [← hl]
    exact monic_mul_leadingCoeff_inv
      (reverse_eq_zero.not.mpr (minpoly.ne_zero (IsIntegral.of_finite K t)))
  · apply minpoly.dvd
    rw [map_mul]
    have hr : aeval t⁻¹ (minpoly K t).reverse = 0 := by
      let : Invertible t := invertibleOfNonzero ht
      simpa only [invOf_eq_inv, ← aeval_def] using
        (eval₂_reverse_eq_zero_iff (algebraMap K L) t (minpoly K t)).mpr
          (minpoly.aeval K t)
    rw [hr, zero_mul]
  · rw [natDegree_mul_C (inv_ne_zero hc), harcos_minpoly_inv_natDegree]
    exact reverse_natDegree_le _

theorem harcos_minpoly_inv_nextCoeff (t : L) (ht : t ≠ 0) :
    (minpoly K t⁻¹).nextCoeff = (minpoly K t).coeff 1 / (minpoly K t).coeff 0 := by
  have hc := minpoly.coeff_zero_ne_zero (IsIntegral.of_finite K t) ht
  have hd : (minpoly K t).reverse.natDegree = (minpoly K t).natDegree := by
    rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (Or.inr hc), Nat.sub_zero]
  have hp := minpoly.natDegree_pos (IsIntegral.of_finite K t)
  rw [harcos_minpoly_inv K t ht, nextCoeff_mul_C,
    nextCoeff_of_natDegree_pos (hd.symm ▸ hp), hd, coeff_reverse,
    revAt_le (Nat.sub_le _ _)]
  have hi : (minpoly K t).natDegree - ((minpoly K t).natDegree - 1) = 1 := by omega
  rw [hi, div_eq_mul_inv]

theorem harcos_minpoly_extension_index (t : L) :
    Module.finrank K⟮t⟯ L = Module.finrank K L / (minpoly K t).natDegree := by
  rw [← Module.finrank_mul_finrank K K⟮t⟯ L,
    adjoin.finrank (IsIntegral.of_finite K t),
    Nat.mul_div_right _ (minpoly.natDegree_pos (IsIntegral.of_finite K t))]

theorem harcos_trace_inv_minpoly (t : L) (ht : t ≠ 0) :
    Algebra.trace K L t⁻¹ =
      ((Module.finrank K L / (minpoly K t).natDegree : ℕ) : K) *
        (-(minpoly K t).coeff 1 / (minpoly K t).coeff 0) := by
  rw [trace_eq_finrank_mul_minpoly_nextCoeff,
    harcos_minpoly_extension_index, harcos_minpoly_inv_natDegree,
    harcos_minpoly_inv_nextCoeff K t ht, neg_div]

theorem harcos_trace_minpoly_phase (a b : K) (t : L) (ht : t ≠ 0) :
    Algebra.trace K L (algebraMap K L a * t + algebraMap K L b / t) =
      ((Module.finrank K L / (minpoly K t).natDegree : ℕ) : K) *
        (-a * (minpoly K t).nextCoeff -
          b * (minpoly K t).coeff 1 / (minpoly K t).coeff 0) := by
  rw [div_eq_mul_inv, ← Algebra.smul_def, ← Algebra.smul_def, map_add,
    map_smul, map_smul, trace_eq_finrank_mul_minpoly_nextCoeff,
    harcos_minpoly_extension_index, harcos_trace_inv_minpoly K t ht,
    smul_eq_mul, smul_eq_mul]
  ring

end General

section PrimeField

variable (p : ℕ) [Fact p.Prime]

variable (F : Type*) [Field F] [Fintype F] [Algebra (ZMod p) F]

theorem harcos_minpoly_eta_power (a b : ZMod p) (m : ℕ) (t : F) (ht : t ≠ 0) :
    ZMod.stdAddChar ((m : ZMod p) * Algebra.trace (ZMod p) F
      (algebraMap (ZMod p) F a * t + algebraMap (ZMod p) F b / t)) =
      harcosEta a b (minpoly (ZMod p) t) ^
        (m * (Module.finrank (ZMod p) F / (minpoly (ZMod p) t).natDegree)) := by
  have hc := minpoly.coeff_zero_ne_zero (IsIntegral.of_finite (ZMod p) t) ht
  rw [harcos_trace_minpoly_phase (ZMod p) a b t ht]
  simp only [harcosEta, hc, ite_false,
    (minpoly.monic (IsIntegral.of_finite (ZMod p) t)).leadingCoeff, div_one]
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_mul]
  congr 1
  ring

def harcosMinpolyOrbits : Finset (ZMod p)[X] := by
  classical
  exact univ.image fun t : Fˣ => minpoly (ZMod p) (t : F)

def harcosMinpolyFiber (k : (ZMod p)[X]) : Finset Fˣ := by
  classical
  exact univ.filter fun t : Fˣ => minpoly (ZMod p) (t : F) = k

theorem harcos_mem_minpolyOrbits (k : (ZMod p)[X]) :
    k ∈ harcosMinpolyOrbits p F ↔ ∃ t : Fˣ, minpoly (ZMod p) (t : F) = k := by
  classical
  simp [harcosMinpolyOrbits]

theorem harcos_mem_minpolyFiber (k : (ZMod p)[X]) (t : Fˣ) :
    t ∈ harcosMinpolyFiber p F k ↔ minpoly (ZMod p) (t : F) = k := by
  classical
  simp [harcosMinpolyFiber]

private theorem wu1566_irreducible_splits_of_degree_dvd (k : (ZMod p)[X])
    (hi : Irreducible k) (hd : k.natDegree ∣ Module.finrank (ZMod p) F) :
    (k.map (algebraMap (ZMod p) F)).Splits := by
  have hdiv := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hd
  have hc : Nat.card (ZMod p) ^ Module.finrank (ZMod p) F = Fintype.card F := by
    simpa only [Nat.card_eq_fintype_card] using
      (Module.card_eq_pow_finrank (K := ZMod p) (V := F)).symm
  rw [hc] at hdiv
  apply (FiniteField.splits_X_pow_card_sub_X p (K := F)).of_dvd
  · simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X] using
      Polynomial.X_pow_sub_X_ne_zero (R := F) (Fintype.one_lt_card (α := F))
  · exact Polynomial.map_dvd (algebraMap (ZMod p) F) hdiv

omit [Fintype F] in

private theorem wu1566_root_ne_zero (k : (ZMod p)[X]) (hc : k.coeff 0 ≠ 0)
    (x : F) (hx : aeval x k = 0) : x ≠ 0 := by
  intro he
  subst x
  apply hc
  apply (algebraMap (ZMod p) F).injective
  simpa only [aeval_def, eval₂_at_zero, map_zero] using hx

theorem harcos_mem_minpolyOrbits_iff (k : (ZMod p)[X]) :
    k ∈ harcosMinpolyOrbits p F ↔ k.Monic ∧ Irreducible k ∧ k.coeff 0 ≠ 0 ∧
      k.natDegree ∣ Module.finrank (ZMod p) F := by
  rw [harcos_mem_minpolyOrbits]
  constructor
  · rintro ⟨t, rfl⟩
    have hi := IsIntegral.of_finite (ZMod p) (t : F)
    exact ⟨minpoly.monic hi, minpoly.irreducible hi,
      minpoly.coeff_zero_ne_zero hi t.ne_zero, minpoly.degree_dvd hi⟩
  · rintro ⟨hm, hi, hc, hd⟩
    have hs := wu1566_irreducible_splits_of_degree_dvd p F k hi hd
    have hdeg : (k.map (algebraMap (ZMod p) F)).degree ≠ 0 := by
      rw [degree_map]
      exact hi.degree_pos.ne'
    obtain ⟨x, hx⟩ := hs.exists_eval_eq_zero hdeg
    rw [eval_map_algebraMap] at hx
    refine ⟨Units.mk0 x (wu1566_root_ne_zero p F k hc x hx), ?_⟩
    exact (minpoly.eq_of_irreducible_of_monic hi hx hm).symm

theorem harcos_minpolyFiber_card (k : (ZMod p)[X])
    (hk : k ∈ harcosMinpolyOrbits p F) :
    (harcosMinpolyFiber p F k).card = k.natDegree := by
  classical
  obtain ⟨hm, hi, hc, hd⟩ := (harcos_mem_minpolyOrbits_iff p F k).mp hk
  let e : ↥(harcosMinpolyFiber p F k) ≃ k.rootSet F :=
    { toFun := fun t =>
        ⟨(t.1 : F), (mem_rootSet_of_ne hi.ne_zero).mpr (by
          have ht := (harcos_mem_minpolyFiber p F k t.1).mp t.2
          exact (congrArg (aeval (t.1 : F)) ht).symm.trans
            (minpoly.aeval (ZMod p) (t.1 : F)))⟩
      invFun := fun x =>
        ⟨Units.mk0 x.1 (wu1566_root_ne_zero p F k hc x.1
          ((mem_rootSet_of_ne hi.ne_zero).mp x.2)),
          (harcos_mem_minpolyFiber p F k _).mpr
            (minpoly.eq_of_irreducible_of_monic hi
              ((mem_rootSet_of_ne hi.ne_zero).mp x.2) hm).symm⟩
      left_inv := fun t => by apply Subtype.ext; apply Units.ext; rfl
      right_inv := fun x => by apply Subtype.ext; rfl }
  calc
    (harcosMinpolyFiber p F k).card = Fintype.card ↥(harcosMinpolyFiber p F k) :=
      (Fintype.card_coe _).symm
    _ = Fintype.card (k.rootSet F) := Fintype.card_congr e
    _ = k.natDegree := card_rootSet_eq_natDegree (PerfectField.separable_of_irreducible hi)
      (wu1566_irreducible_splits_of_degree_dvd p F k hi hd)

theorem harcos_minpolyFiber_character_sum (a b : ZMod p) (m : ℕ)
    (k : (ZMod p)[X]) (hk : k ∈ harcosMinpolyOrbits p F) :
    ∑ t ∈ harcosMinpolyFiber p F k,
      ZMod.stdAddChar ((m : ZMod p) * Algebra.trace (ZMod p) F
        (algebraMap (ZMod p) F a * (t : F) + algebraMap (ZMod p) F b / (t : F))) =
      (k.natDegree : ℂ) *
        harcosEta a b k ^ (m * (Module.finrank (ZMod p) F / k.natDegree)) := by
  classical
  calc
    _ = ∑ _t ∈ harcosMinpolyFiber p F k,
        harcosEta a b k ^ (m * (Module.finrank (ZMod p) F / k.natDegree)) := by
      apply sum_congr rfl
      intro t ht
      rw [harcos_minpoly_eta_power p F a b m (t : F) t.ne_zero,
        (harcos_mem_minpolyFiber p F k t).mp ht]
    _ = _ := by rw [sum_const, harcos_minpolyFiber_card p F k hk, nsmul_eq_mul]

theorem harcos_trace_character_minpoly_sum [DecidableEq F] (a b : ZMod p) (m : ℕ) :
    ∑ t : Fˣ, ZMod.stdAddChar ((m : ZMod p) * Algebra.trace (ZMod p) F
      (algebraMap (ZMod p) F a * (t : F) + algebraMap (ZMod p) F b / (t : F))) =
      ∑ k ∈ harcosMinpolyOrbits p F, (k.natDegree : ℂ) *
        harcosEta a b k ^ (m * (Module.finrank (ZMod p) F / k.natDegree)) := by
  classical
  calc
    _ = ∑ k ∈ harcosMinpolyOrbits p F, ∑ t ∈ harcosMinpolyFiber p F k,
        ZMod.stdAddChar ((m : ZMod p) * Algebra.trace (ZMod p) F
          (algebraMap (ZMod p) F a * (t : F) +
            algebraMap (ZMod p) F b / (t : F))) := by
      have h := (sum_fiberwise_of_maps_to
        (s := univ) (t := harcosMinpolyOrbits p F)
        (g := fun t : Fˣ => minpoly (ZMod p) (t : F))
        (fun t _ => (harcos_mem_minpolyOrbits p F _).mpr ⟨t, rfl⟩)
        (fun t => ZMod.stdAddChar ((m : ZMod p) * Algebra.trace (ZMod p) F
          (algebraMap (ZMod p) F a * (t : F) +
            algebraMap (ZMod p) F b / (t : F))))).symm
      refine h.trans (sum_congr rfl fun k _ => sum_congr ?_ fun _ _ => rfl)
      ext t
      simp [harcos_mem_minpolyFiber]
    _ = _ := sum_congr rfl fun k hk => harcos_minpolyFiber_character_sum p F a b m k hk

theorem harcosTraceKloosterman_minpoly_sum [DecidableEq F] (a b m : ZMod p) :
    harcosTraceKloosterman p F a b m =
      ∑ k ∈ harcosMinpolyOrbits p F, (k.natDegree : ℂ) *
        harcosEta a b k ^ (m.val * (Module.finrank (ZMod p) F / k.natDegree)) := by
  simpa only [harcosTraceKloosterman, ZMod.natCast_zmod_val, div_eq_mul_inv] using
    harcos_trace_character_minpoly_sum p F a b m.val

end PrimeField

section ExtensionSequence

variable (p : ℕ) [Fact p.Prime]

theorem harcosEta_frequency_of_coeff_zero_ne (a b m : ZMod p)
    (k : (ZMod p)[X]) (hk : k.coeff 0 ≠ 0) :
    harcosEta (m * a) (m * b) k = harcosEta a b k ^ m.val := by
  simp only [harcosEta, hk, ite_false]
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
  congr 1
  ring

def harcosExtensionMinpolyOrbits (n : ℕ) : Finset (ZMod p)[X] := by
  letI := Fintype.ofFinite (GaloisField p n)
  exact harcosMinpolyOrbits p (GaloisField p n)

theorem harcos_mem_extensionMinpolyOrbits_iff (n : ℕ) (hn : 0 < n)
    (k : (ZMod p)[X]) :
    k ∈ harcosExtensionMinpolyOrbits p n ↔
      k.Monic ∧ Irreducible k ∧ k.coeff 0 ≠ 0 ∧ k.natDegree ∣ n := by
  let := Fintype.ofFinite (GaloisField p n)
  simpa only [harcosExtensionMinpolyOrbits, GaloisField.finrank p hn.ne'] using
    harcos_mem_minpolyOrbits_iff p (GaloisField p n) k

theorem harcosExtensionKloosterman_minpoly_sum (a b m : ZMod p)
    (n : ℕ) (hn : 0 < n) :
    harcosExtensionKloosterman p a b m n =
      ∑ k ∈ harcosExtensionMinpolyOrbits p n, (k.natDegree : ℂ) *
        harcosEta a b k ^ (m.val * (n / k.natDegree)) := by
  let := Fintype.ofFinite (GaloisField p n)
  let := Classical.decEq (GaloisField p n)
  simpa only [harcosExtensionKloosterman, harcosExtensionMinpolyOrbits,
    GaloisField.finrank p hn.ne'] using
    harcosTraceKloosterman_minpoly_sum p (GaloisField p n) a b m

theorem harcosExtensionKloosterman_minpoly_sum_scaled (a b m : ZMod p)
    (n : ℕ) (hn : 0 < n) :
    harcosExtensionKloosterman p a b m n =
      ∑ k ∈ harcosExtensionMinpolyOrbits p n, (k.natDegree : ℂ) *
        harcosEta (m * a) (m * b) k ^ (n / k.natDegree) := by
  rw [harcosExtensionKloosterman_minpoly_sum p a b m n hn]
  apply sum_congr rfl
  intro k hk
  have hc := ((harcos_mem_extensionMinpolyOrbits_iff p n hn k).mp hk).2.2.1
  rw [harcosEta_frequency_of_coeff_zero_ne p a b m k hc, pow_mul]

theorem harcosExtensionMinpolyOrbits_eq_euler (n : ℕ) (hn : 0 < n) :
    harcosExtensionMinpolyOrbits p n = harcosEulerNonzeroPrimes p n := by
  ext k
  rw [harcos_mem_extensionMinpolyOrbits_iff p n hn k,
    mem_harcosEulerNonzeroPrimes n hn.ne' k]

theorem harcosExtensionKloosterman_eq_eulerLogCoefficient (a b m : ZMod p)
    (n : ℕ) (hn : 0 < n) :
    harcosExtensionKloosterman p a b m n =
      harcosEulerLogCoefficient (harcosEtaHom (m * a) (m * b)).toMonoidHom n := by
  rw [harcosExtensionKloosterman_minpoly_sum_scaled p a b m n hn,
    harcosExtensionMinpolyOrbits_eq_euler p n hn,
    harcosEuler_character_eq_nonzeroPrime_sum (m * a) (m * b) n hn.ne']

theorem harcosExtensionKloosterman_eq_reciprocalRoots (a b m : ZMod p)
    (ha : a ≠ 0) (hm : m ≠ 0) (n : ℕ) (hn : 0 < n) :
    harcosExtensionKloosterman p a b m n =
      -(harcosReciprocalRootPlus (m * a) (m * b) ^ n +
        harcosReciprocalRootMinus (m * a) (m * b) ^ n) := by
  rw [harcosExtensionKloosterman_eq_eulerLogCoefficient p a b m n hn]
  exact harcosEuler_character_reciprocalRoots (m * a) (m * b) (mul_ne_zero hm ha) n hn.ne'

end ExtensionSequence

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryTwoPower

noncomputable section

open Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

private theorem wu1571_two_power_modulus_congr (q r : ℕ) [NeZero q] [NeZero r]
    (h : q = r) (a d : ℤ) :
    completeKloosterman q (a : ZMod q) d =
      completeKloosterman r (a : ZMod r) d := by
  subst r
  rfl

private theorem wu1571_two_power_layer_norm_le (q r : ℕ) [NeZero q] [NeZero r]
    (hqr : q ∣ r) (a d : ℤ) :
    ‖completeKloosterman (q * r) (a : ZMod (q * r)) d‖ ≤
      (r : ℝ) * ((univ.filter fun v : ZMod q ↦
        IsUnit v ∧ (a : ZMod q) * v ^ 2 = (d : ZMod q)).card : ℝ) := by
  classical
  let f := ZMod.castHom (Nat.dvd_mul_right q r) (ZMod q)
  let s := univ.filter fun v : ZMod q ↦
    IsUnit v ∧ (a : ZMod q) * v ^ 2 = (d : ZMod q)
  have ht : (r : ZMod (q * r)) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    obtain ⟨c, hc⟩ := hqr
    exact ⟨c, by rw [hc]; ring⟩
  have hloc := completeKloosterman_square_zero_localization (q * r)
    (a : ZMod (q * r)) (r : ZMod (q * r)) d ht
  simp only [zmod_mul_modulus_eq_zero_iff, map_sub, map_mul, map_pow, map_intCast,
    sub_eq_zero] at hloc
  have hnorm :
      ‖completeKloosterman (q * r) (a : ZMod (q * r)) d‖ ≤
        ((univ.filter fun u : ZMod (q * r) ↦
          IsUnit u ∧ (a : ZMod q) * (f u) ^ 2 = (d : ZMod q)).card : ℝ) := by
    rw [hloc]
    convert norm_sum_le univ (fun u : ZMod (q * r) ↦
      if IsUnit u ∧ (a : ZMod q) * (f u) ^ 2 = (d : ZMod q)
      then ZMod.stdAddChar ((a : ZMod (q * r)) * u + (d : ZMod (q * r)) * u⁻¹)
      else 0) using 1
    simp only [apply_ite norm, stdAddChar_norm, norm_zero, sum_boole]
  have hcard :
      (univ.filter fun u : ZMod (q * r) ↦
        IsUnit u ∧ (a : ZMod q) * (f u) ^ 2 = (d : ZMod q)).card ≤ s.card * r := by
    rw [← zmod_reduction_preimage_card]
    apply card_le_card
    intro u hu
    simp only [mem_filter, mem_univ, true_and, s] at hu ⊢
    exact ⟨hu.1.map f, hu.2⟩
  exact hnorm.trans (by exact_mod_cast hcard.trans_eq (Nat.mul_comm s.card r))

private theorem wu1571_two_power_stationary_bound (n m : ℕ) (hn : 0 < n) (hnm : n ≤ m)
    (a d : ℤ) (ha : ¬ (2 : ℤ) ∣ a) :
    ‖completeKloosterman (2 ^ (n + m)) (a : ZMod (2 ^ (n + m))) d‖ ≤
      4 * (2 : ℝ) ^ m := by
  have hroot :
      (univ.filter fun v : ZMod (2 ^ n) ↦
        IsUnit v ∧ (a : ZMod (2 ^ n)) * v ^ 2 = (d : ZMod (2 ^ n))).card ≤ 4 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    convert! two_power_unit_quadratic_root_card_le_four j a d ha using 1
  have hl := wu1571_two_power_layer_norm_le (2 ^ n) (2 ^ m) (pow_dvd_pow 2 hnm) a d
  suffices h : ‖completeKloosterman (2 ^ n * 2 ^ m)
      (a : ZMod (2 ^ n * 2 ^ m)) d‖ ≤ 4 * (2 : ℝ) ^ m by
    convert! h using 1
    exact congrArg norm (wu1571_two_power_modulus_congr _ _ (pow_add 2 n m) a d)
  refine hl.trans ?_
  have hr : ((univ.filter fun v : ZMod (2 ^ n) ↦
      IsUnit v ∧ (a : ZMod (2 ^ n)) * v ^ 2 = (d : ZMod (2 ^ n))).card : ℝ) ≤ 4 :=
    by exact_mod_cast hroot
  simpa only [Nat.cast_pow, Nat.cast_ofNat, mul_comm] using
    mul_le_mul_of_nonneg_left hr (show (0 : ℝ) ≤ (2 ^ m : ℕ) by positivity)

private theorem wu1571_two_power_trivial_norm_le (q : ℕ) [NeZero q] (a d : ℤ) :
    ‖completeKloosterman q (a : ZMod q) d‖ ≤ (q : ℝ) := by
  classical
  rw [completeKloosterman_eq]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _u : ZMod q, (1 : ℝ) := by
      apply sum_le_sum
      intro u _
      split_ifs <;> simp
    _ = (q : ℝ) := by simp

private theorem wu1571_two_power_sqrt_even (n : ℕ) :
    Real.sqrt ((2 : ℝ) ^ (2 * n)) = (2 : ℝ) ^ n := by
  rw [mul_comm 2 n, pow_mul, Real.sqrt_sq (by positivity)]

private theorem wu1571_two_power_sqrt_odd (n : ℕ) :
    Real.sqrt ((2 : ℝ) ^ (2 * n + 1)) = (2 : ℝ) ^ n * Real.sqrt 2 := by
  rw [pow_succ, Real.sqrt_mul (by positivity), wu1571_two_power_sqrt_even]

private theorem wu1571_two_power_odd_coefficient_bound :
    (8 : ℝ) ≤ 6 * Real.sqrt 2 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hp := Real.sqrt_nonneg (2 : ℝ)
  nlinarith

private theorem wu1571_two_power_primitive_odd_left (k : ℕ) (a d : ℤ)
    (ha : ¬ (2 : ℤ) ∣ a) :
    ‖completeKloosterman (2 ^ k) (a : ZMod (2 ^ k)) d‖ ≤
      ((k + 1 : ℕ) : ℝ) * Real.sqrt ((2 : ℝ) ^ k) := by
  by_cases hk : k < 4
  · have ht := wu1571_two_power_trivial_norm_le (2 ^ k) a d
    have hs : (2 : ℝ) ^ k ≤ ((k + 1 : ℕ) : ℝ) * Real.sqrt ((2 : ℝ) ^ k) := by
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk' with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num only [pow_one, Nat.cast_add, Nat.cast_one]
        have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
        have hp := Real.sqrt_nonneg (2 : ℝ)
        nlinarith
      · norm_num [show Real.sqrt (4 : ℝ) = 2 from by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      · norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, pow_succ,
          pow_zero, one_mul]
        have h := Real.sq_sqrt (show (0 : ℝ) ≤ 8 by norm_num)
        have hp := Real.sqrt_nonneg (8 : ℝ)
        nlinarith
    exact ht.trans (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hs)
  · have hk4 : 4 ≤ k := by omega
    obtain ⟨n, he | ho⟩ := Nat.even_or_odd' k
    · subst k
      have hn : 2 ≤ n := by omega
      have ht := wu1571_two_power_stationary_bound n n (by omega) le_rfl a d ha
      rw [show n + n = 2 * n by omega] at ht
      rw [wu1571_two_power_sqrt_even]
      refine ht.trans ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (show 4 ≤ 2 * n + 1 by omega)
    · subst k
      have hn : 2 ≤ n := by omega
      have ht := wu1571_two_power_stationary_bound n (n + 1) (by omega) (by omega) a d ha
      rw [show n + (n + 1) = 2 * n + 1 by omega] at ht
      rw [wu1571_two_power_sqrt_odd]
      refine ht.trans ?_
      have hc : (6 : ℝ) ≤ ((2 * n + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 6 ≤ 2 * n + 1 + 1)
      have hcoef := wu1571_two_power_odd_coefficient_bound.trans
        (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg 2))
      calc
        4 * (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n * 8 := by rw [pow_succ]; ring
        _ ≤ (2 : ℝ) ^ n * (((2 * n + 1 + 1 : ℕ) : ℝ) * Real.sqrt 2) :=
          mul_le_mul_of_nonneg_left hcoef (by positivity)
        _ = _ := by ring

theorem completeKloosterman_two_power_primitive_weil (k : ℕ) (a d : ℤ)
    (hprimitive : ¬ (2 : ℤ) ∣ a ∨ ¬ (2 : ℤ) ∣ d) :
    ‖completeKloosterman (2 ^ k) (a : ZMod (2 ^ k)) d‖ ≤
      ((k + 1 : ℕ) : ℝ) * Real.sqrt ((2 : ℝ) ^ k) := by
  rcases hprimitive with ha | hd
  · exact wu1571_two_power_primitive_odd_left k a d ha
  · rw [completeKloosterman_symm]
    exact wu1571_two_power_primitive_odd_left k d a hd

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryLocalGlobal

noncomputable section

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem localGlobal_bezout_coprime (m n : ℕ) (h : m.Coprime n) :
    m.Coprime (m.gcdB n).natAbs ∧ n.Coprime (m.gcdA n).natAbs := by
  have he : (m : ℤ) * m.gcdA n + (n : ℤ) * m.gcdB n = 1 := by
    simpa only [h.gcd_eq_one, Nat.cast_one] using (Nat.gcd_eq_gcd_ab m n).symm
  have hb : IsCoprime (m : ℤ) (m.gcdB n) :=
    ⟨m.gcdA n, (n : ℤ), by simpa only [mul_comm] using he⟩
  have ha : IsCoprime (n : ℤ) (m.gcdA n) :=
    ⟨m.gcdB n, (m : ℤ), by simpa only [mul_comm, add_comm] using he⟩
  constructor
  · simpa only [Nat.coprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast] using
      Int.isCoprime_iff_gcd_eq_one.mp hb
  · simpa only [Nat.coprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast] using
      Int.isCoprime_iff_gcd_eq_one.mp ha

theorem localGlobal_gcd_twist (q : ℕ) (b a d : ℤ) (hb : q.Coprime b.natAbs) :
    q.gcd ((a * b).natAbs.gcd (d * b).natAbs) = q.gcd (a.natAbs.gcd d.natAbs) := by
  rw [Int.natAbs_mul, Int.natAbs_mul, Nat.gcd_mul_right]
  exact hb.symm.gcd_mul_right_cancel_right _

theorem localGlobal_gcd_coprime_mul (m n g : ℕ) (h : m.Coprime n) :
    (m * n).gcd g = m.gcd g * n.gcd g := by
  simpa only [Nat.gcd_comm] using h.gcd_mul g

theorem localGlobal_weil_envelope_mul (m n g : ℕ) (h : m.Coprime n) :
    ((m * n).divisors.card : ℝ) * Real.sqrt ((m * n).gcd g) * Real.sqrt (m * n : ℕ) =
      ((m.divisors.card : ℝ) * Real.sqrt (m.gcd g) * Real.sqrt m) *
        ((n.divisors.card : ℝ) * Real.sqrt (n.gcd g) * Real.sqrt n) := by
  rw [h.card_divisors_mul, localGlobal_gcd_coprime_mul m n g h]
  simp only [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg (m.gcd g)),
    Real.sqrt_mul (Nat.cast_nonneg m)]
  ring

theorem completeKloosterman_weil_of_primitive_prime_power
    (hlocal : ∀ (p k : ℕ) (_ : Fact p.Prime) (a d : ℤ),
      (¬ (p : ℤ) ∣ a ∨ ¬ (p : ℤ) ∣ d) →
      ‖completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d‖ ≤
        ((k + 1 : ℕ) : ℝ) * Real.sqrt (p ^ k : ℕ))
    (q : ℕ) [NeZero q] (a d : ℤ) :
    ‖completeKloosterman q (a : ZMod q) d‖ ≤
      (q.divisors.card : ℝ) * Real.sqrt (q.gcd (a.natAbs.gcd d.natAbs)) * Real.sqrt q := by
  have hall : ∀ (q : ℕ) (_ : NeZero q) (a d : ℤ),
      ‖completeKloosterman q (a : ZMod q) d‖ ≤
        (q.divisors.card : ℝ) * Real.sqrt (q.gcd (a.natAbs.gcd d.natAbs)) *
          Real.sqrt q := by
    refine Nat.recOnPrimeCoprime ?_ ?_ ?_
    · intro hq
      exact False.elim (hq.out rfl)
    · intro p k hp hq a d
      let : Fact p.Prime := ⟨hp⟩
      rw [localGlobal_card_divisors_prime_power]
      exact completeKloosterman_prime_power_weil_of_primitive p
        (fun k a d ↦ hlocal p k inferInstance a d) k a d
    · intro m n hm hn hmn hmBound hnBound hq a d
      let : NeZero m := ⟨by omega⟩
      let : NeZero n := ⟨by omega⟩
      have htwist := localGlobal_bezout_coprime m n hmn
      rw [completeKloosterman_crt m n hmn, norm_mul]
      have hleft := hmBound inferInstance (a * m.gcdB n) (d * m.gcdB n)
      have hright := hnBound inferInstance (a * m.gcdA n) (d * m.gcdA n)
      rw [localGlobal_gcd_twist m _ a d htwist.1] at hleft
      rw [localGlobal_gcd_twist n _ a d htwist.2] at hright
      rw [localGlobal_weil_envelope_mul m n _ hmn]
      exact mul_le_mul hleft hright (norm_nonneg _) (by positivity)
  exact hall q inferInstance a d

theorem completeKloosterman_weil_zmod_of_primitive_prime_power
    (hlocal : ∀ (p k : ℕ) (_ : Fact p.Prime) (a d : ℤ),
      (¬ (p : ℤ) ∣ a ∨ ¬ (p : ℤ) ∣ d) →
      ‖completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d‖ ≤
        ((k + 1 : ℕ) : ℝ) * Real.sqrt (p ^ k : ℕ))
    (q : ℕ) [NeZero q] (m : ZMod q) (d : ℤ) :
    ‖completeKloosterman q m d‖ ≤
      (q.divisors.card : ℝ) * Real.sqrt (q.gcd (m.val.gcd d.natAbs)) * Real.sqrt q := by
  simpa only [Int.natAbs_natCast, Int.cast_natCast, ZMod.natCast_zmod_val] using
    completeKloosterman_weil_of_primitive_prime_power hlocal q (m.val : ℤ) d

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryOddPrimePowerStationary

noncomputable section

open Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

private theorem wu1549_oddPrimePower_annihilator (q m n : ℕ) [NeZero q] [NeZero m]
    [NeZero n] (hq : q = m * n) (h : m ∣ q) (z : ZMod q) :
    (n : ZMod q) * z = 0 ↔ ZMod.castHom h (ZMod m) z = 0 := by
  subst q
  exact zmod_mul_modulus_eq_zero_iff m n z

theorem oddPrimePower_localization (p m : ℕ) [NeZero p] [NeZero m] (a d : ℤ) :
    completeKloosterman (p * (m * m)) (a : ZMod (p * (m * m))) d =
      ∑ u : ZMod (p * (m * m)),
        if IsUnit u ∧ (a : ZMod m) *
          (ZMod.castHom (show m ∣ p * (m * m) from ⟨p * m, by ring⟩) (ZMod m) u) ^ 2 =
            (d : ZMod m)
        then ZMod.stdAddChar ((a : ZMod (p * (m * m))) * u +
          (d : ZMod (p * (m * m))) * u⁻¹) else 0 := by
  have ht : ((p * m : ℕ) : ZMod (p * (m * m))) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact ⟨p, by ring⟩
  rw [completeKloosterman_square_zero_localization _ _ (p * m : ℕ) _ ht]
  simp only [wu1549_oddPrimePower_annihilator _ m (p * m) (by ring)
    (show m ∣ p * (m * m) from ⟨p * m, by ring⟩),
    map_sub, map_mul, map_pow, map_intCast, sub_eq_zero]

theorem oddPrimePower_layer_cube_zero (p m : ℕ) [NeZero p] [NeZero m]
    (hpm : p ∣ m) : (m : ZMod (p * (m * m))) ^ 3 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  obtain ⟨n, hn⟩ := hpm
  exact ⟨n, by rw [hn]; ring⟩

theorem oddPrimePower_stationary_shift (p m : ℕ) [NeZero p] [NeZero m]
    (hpm : p ∣ m) (a d : ℤ) (u t : ZMod (p * (m * m))) :
    (IsUnit (u + (m : ZMod (p * (m * m))) * t) ∧
      (a : ZMod m) *
        (ZMod.castHom (show m ∣ p * (m * m) from ⟨p * m, by ring⟩) (ZMod m)
          (u + (m : ZMod (p * (m * m))) * t)) ^ 2 = (d : ZMod m)) ↔
    (IsUnit u ∧ (a : ZMod m) *
      (ZMod.castHom (show m ∣ p * (m * m) from ⟨p * m, by ring⟩) (ZMod m) u) ^ 2 =
        (d : ZMod m)) := by
  have ht : ((m : ZMod (p * (m * m))) * t) ^ 3 = 0 := by
    rw [mul_pow, oddPrimePower_layer_cube_zero p m hpm, zero_mul]
  rw [oddPrimePower_isUnit_add_cube_zero _ _ ht]
  simp only [map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero]

theorem oddPrimePower_stationary_linear_coefficient (p m : ℕ) [NeZero p] [NeZero m]
    (a d : ℤ) (u : ZMod (p * (m * m))) (hu : IsUnit u)
    (hs : (a : ZMod m) *
      (ZMod.castHom (show m ∣ p * (m * m) from ⟨p * m, by ring⟩) (ZMod m) u) ^ 2 =
        (d : ZMod m)) :
    ∃ c : ℕ, (a : ZMod (p * (m * m))) - (d : ZMod (p * (m * m))) * (u⁻¹) ^ 2 =
      (m : ZMod (p * (m * m))) * (c : ZMod (p * (m * m))) := by
  let f := ZMod.castHom (show m ∣ p * (m * m) from ⟨p * m, by ring⟩) (ZMod m)
  let L : ZMod (p * (m * m)) := (a : ZMod (p * (m * m))) -
    (d : ZMod (p * (m * m))) * (u⁻¹) ^ 2
  have hi : f u * f u⁻¹ = 1 := by
    rw [← map_mul, ZMod.mul_inv_of_unit u hu, map_one]
  have hL : f L = 0 := by
    simp only [L, map_sub, map_mul, map_pow, map_intCast]
    change (a : ZMod m) * f u ^ 2 = (d : ZMod m) at hs
    linear_combination (f u⁻¹) ^ 2 * hs - (a : ZMod m) * (f u * f u⁻¹ + 1) * hi
  have hval : m ∣ L.val := by
    apply (ZMod.natCast_eq_zero_iff L.val m).mp
    rw [← map_natCast f, ZMod.natCast_zmod_val]
    exact hL
  obtain ⟨c, hc⟩ := hval
  refine ⟨c, ?_⟩
  change L = _
  rw [← ZMod.natCast_zmod_val L, hc, Nat.cast_mul]

theorem oddPrimePower_stationary_phase (p m : ℕ) [NeZero p] [NeZero m]
    (hpm : p ∣ m) (a d : ℤ) (u t : ZMod (p * (m * m))) (hu : IsUnit u)
    (c : ℕ) (hc : (a : ZMod (p * (m * m))) -
      (d : ZMod (p * (m * m))) * (u⁻¹) ^ 2 =
        (m : ZMod (p * (m * m))) * (c : ZMod (p * (m * m)))) :
    ZMod.stdAddChar ((a : ZMod (p * (m * m))) * (u + (m : ZMod (p * (m * m))) * t) +
      (d : ZMod (p * (m * m))) * (u + (m : ZMod (p * (m * m))) * t)⁻¹) =
    ZMod.stdAddChar ((a : ZMod (p * (m * m))) * u +
      (d : ZMod (p * (m * m))) * u⁻¹) *
    ZMod.stdAddChar
      (ZMod.castHom (Nat.dvd_mul_right p (m * m)) (ZMod p)
          ((d : ZMod (p * (m * m))) * (u⁻¹) ^ 3) *
        (ZMod.castHom (Nat.dvd_mul_right p (m * m)) (ZMod p) t) ^ 2 +
      (c : ZMod p) * ZMod.castHom (Nat.dvd_mul_right p (m * m)) (ZMod p) t) := by
  have ht : ((m : ZMod (p * (m * m))) * t) ^ 3 = 0 := by
    rw [mul_pow, oddPrimePower_layer_cube_zero p m hpm, zero_mul]
  rw [oddPrimePower_inv_add_cube_zero u _ hu ht]
  have he :
      (a : ZMod (p * (m * m))) * (u + (m : ZMod (p * (m * m))) * t) +
        (d : ZMod (p * (m * m))) *
          (u⁻¹ - ((m : ZMod (p * (m * m))) * t) * (u⁻¹) ^ 2 +
            ((m : ZMod (p * (m * m))) * t) ^ 2 * (u⁻¹) ^ 3) =
      ((a : ZMod (p * (m * m))) * u + (d : ZMod (p * (m * m))) * u⁻¹) +
        ((m * m : ℕ) : ZMod (p * (m * m))) *
          ((d : ZMod (p * (m * m))) * (u⁻¹) ^ 3 * t ^ 2 +
            (c : ZMod (p * (m * m))) * t) := by
    push_cast
    linear_combination (m : ZMod (p * (m * m))) * t * hc
  rw [he, AddChar.map_add_eq_mul, stdAddChar_mul_modulus_cast]
  simp only [map_add, map_mul, map_pow, map_natCast]

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryOddPrimePowerNorm

noncomputable section

open Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem oddPrimePower_stationary_orbit_norm (p m : ℕ) [Fact p.Prime] [NeZero m]
    (hp2 : p ≠ 2) (hpm : p ∣ m) (a d : ℤ) (hd : ¬ (p : ℤ) ∣ d)
    (u : ZMod (p * (m * m))) (hu : IsUnit u)
    (hs : (a : ZMod m) *
      (ZMod.castHom (show m ∣ p * (m * m) from ⟨p * m, by ring⟩) (ZMod m) u) ^ 2 =
        (d : ZMod m)) :
    ‖∑ t : ZMod (p * (m * m)),
      ZMod.stdAddChar ((a : ZMod (p * (m * m))) *
        (u + (m : ZMod (p * (m * m))) * t) +
        (d : ZMod (p * (m * m))) * (u + (m : ZMod (p * (m * m))) * t)⁻¹)‖ =
      ((m * m : ℕ) : ℝ) * Real.sqrt (p : ℝ) := by
  obtain ⟨c, hc⟩ := oddPrimePower_stationary_linear_coefficient p m a d u hu hs
  let f := ZMod.castHom (Nat.dvd_mul_right p (m * m)) (ZMod p)
  let A : ZMod p := f ((d : ZMod (p * (m * m))) * (u⁻¹) ^ 3)
  have hui : IsUnit u⁻¹ := by
    obtain ⟨v, rfl⟩ := hu
    simpa only [ZMod.inv_coe_unit] using (v⁻¹).isUnit
  have hA : A ≠ 0 := by
    simp only [A, map_mul, map_pow, map_intCast]
    exact mul_ne_zero
      (fun h ↦ hd ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp h))
      (pow_ne_zero _ ((hui.map f).ne_zero))
  simp_rw [oddPrimePower_stationary_phase p m hpm a d u _ hu c hc]
  change ‖∑ t : ZMod (p * (m * m)),
    ZMod.stdAddChar ((a : ZMod (p * (m * m))) * u +
      (d : ZMod (p * (m * m))) * u⁻¹) *
    ZMod.stdAddChar (A * f t ^ 2 + (c : ZMod p) * f t)‖ = _
  rw [← mul_sum, oddPrimePower_sum_reduction p (m * m)
    (fun t ↦ ZMod.stdAddChar (A * t ^ 2 + (c : ZMod p) * t))]
  rw [norm_mul, stdAddChar_norm, one_mul, norm_mul, Complex.norm_natCast,
    oddPrimePower_quadratic_gauss_norm p hp2 A (c : ZMod p) hA]

private theorem wu1550_oddPrimePower_preimage_card (q m n : ℕ) [NeZero q] [NeZero m]
    [NeZero n] (hq : q = m * n) (h : m ∣ q) (s : Finset (ZMod m)) :
    (univ.filter fun u : ZMod q ↦ ZMod.castHom h (ZMod m) u ∈ s).card = s.card * n := by
  subst q
  exact zmod_reduction_preimage_card m n s

theorem completeKloosterman_odd_square_layer_norm_le_roots (p m : ℕ)
    [Fact p.Prime] [NeZero m] (hp2 : p ≠ 2) (hpm : p ∣ m)
    (a d : ℤ) (hd : ¬ (p : ℤ) ∣ d) :
    ‖completeKloosterman (p * (m * m)) (a : ZMod (p * (m * m))) d‖ ≤
      (m : ℝ) * Real.sqrt (p : ℝ) *
        ((univ.filter fun v : ZMod m ↦ (a : ZMod m) * v ^ 2 = (d : ZMod m)).card : ℝ) := by
  classical
  let q := p * (m * m)
  let f := ZMod.castHom (show m ∣ q from ⟨p * m, by dsimp [q]; ring⟩) (ZMod m)
  let S : ZMod q → Prop := fun u ↦ IsUnit u ∧ (a : ZMod m) * f u ^ 2 = (d : ZMod m)
  let F : ZMod q → ℂ := fun u ↦ if S u then
    ZMod.stdAddChar ((a : ZMod q) * u + (d : ZMod q) * u⁻¹) else 0
  let R := univ.filter fun v : ZMod m ↦ (a : ZMod m) * v ^ 2 = (d : ZMod m)
  have hloc : completeKloosterman q (a : ZMod q) d = ∑ u, F u :=
    oddPrimePower_localization p m a d
  have hS (u t : ZMod q) : S (u + (m : ZMod q) * t) ↔ S u :=
    oddPrimePower_stationary_shift p m hpm a d u t
  have horbit (u : ZMod q) :
      ‖∑ t : ZMod q, F (u + (m : ZMod q) * t)‖ =
        if S u then ((m * m : ℕ) : ℝ) * Real.sqrt (p : ℝ) else 0 := by
    simp only [F, hS]
    by_cases hu : S u
    · simp only [hu, ite_true]
      exact oddPrimePower_stationary_orbit_norm p m hp2 hpm a d hd u hu.1 hu.2
    · simp only [hu, ite_false, sum_const_zero, norm_zero]
  have havg : (q : ℂ) * completeKloosterman q (a : ZMod q) d =
      ∑ u : ZMod q, ∑ t : ZMod q, F (u + (m : ZMod q) * t) := by
    have ht (t : ZMod q) :
        ∑ u : ZMod q, F (u + (m : ZMod q) * t) =
          completeKloosterman q (a : ZMod q) d :=
      (Equiv.sum_comp (Equiv.addRight ((m : ZMod q) * t)) F).trans hloc.symm
    rw [sum_comm]
    simp only [ht, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  have hN : (q : ℝ) * ‖completeKloosterman q (a : ZMod q) d‖ ≤
      ((univ.filter S).card : ℝ) * (((m * m : ℕ) : ℝ) * Real.sqrt (p : ℝ)) := by
    have hn := norm_sum_le univ (fun u : ZMod q ↦ ∑ t : ZMod q,
      F (u + (m : ZMod q) * t))
    rw [← havg, norm_mul, Complex.norm_natCast] at hn
    simp_rw [horbit] at hn
    have he : (∑ u : ZMod q,
        if S u then ((m * m : ℕ) : ℝ) * Real.sqrt (p : ℝ) else 0) =
        ((univ.filter S).card : ℝ) * (((m * m : ℕ) : ℝ) * Real.sqrt (p : ℝ)) := by
      calc
        _ = (∑ u : ZMod q, if S u then (1 : ℝ) else 0) *
            (((m * m : ℕ) : ℝ) * Real.sqrt (p : ℝ)) := by
          rw [sum_mul]
          apply sum_congr rfl
          intro u _
          split_ifs <;> simp
        _ = _ := by rw [sum_boole]
    exact hn.trans_eq he
  have hcard : (univ.filter S).card ≤ R.card * (p * m) := by
    calc
      _ ≤ (univ.filter fun u : ZMod q ↦ f u ∈ R).card := by
        apply card_le_card
        intro u hu
        simp only [mem_filter, mem_univ, true_and, S, R] at hu ⊢
        exact hu.2
      _ = _ := wu1550_oddPrimePower_preimage_card q m (p * m) (by dsimp [q]; ring) _ R
  have hbound : (q : ℝ) * ‖completeKloosterman q (a : ZMod q) d‖ ≤
      (q : ℝ) * ((m : ℝ) * Real.sqrt (p : ℝ) * (R.card : ℝ)) := by
    calc
      _ ≤ ((univ.filter S).card : ℝ) *
          (((m * m : ℕ) : ℝ) * Real.sqrt (p : ℝ)) := hN
      _ ≤ ((R.card * (p * m) : ℕ) : ℝ) *
          (((m * m : ℕ) : ℝ) * Real.sqrt (p : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = _ := by dsimp [q]; push_cast; ring
  exact le_of_mul_le_mul_left hbound (show (0 : ℝ) < q by exact_mod_cast (NeZero.pos q))

theorem completeKloosterman_odd_odd_power_norm_le (p r : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (hr : 1 ≤ r) (a d : ℤ)
    (ha : ¬ (p : ℤ) ∣ a) (hd : ¬ (p : ℤ) ∣ d) :
    ‖completeKloosterman (p * (p ^ r * p ^ r)) (a : ZMod (p * (p ^ r * p ^ r))) d‖ ≤
      2 * (p : ℝ) ^ r * Real.sqrt (p : ℝ) := by
  have hroot := oddPrimePower_quadratic_root_card_le_two p r hp2 hr
    (a : ZMod (p ^ r)) (d : ZMod (p ^ r))
    (oddPrimePower_intCast_isUnit p r a ha) (oddPrimePower_intCast_isUnit p r d hd)
  have hR : ((univ.filter fun u : ZMod (p ^ r) ↦ (a : ZMod (p ^ r)) * u ^ 2 =
      (d : ZMod (p ^ r))).card : ℝ) ≤ 2 := by exact_mod_cast hroot
  refine (completeKloosterman_odd_square_layer_norm_le_roots p (p ^ r) hp2
    (dvd_pow_self p (by omega)) a d hd).trans ?_
  calc
    _ ≤ ((p ^ r : ℕ) : ℝ) * Real.sqrt (p : ℝ) * 2 :=
      mul_le_mul_of_nonneg_left hR (by positivity)
    _ = _ := by push_cast; ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryCoprimePartitionCost

open Filter Asymptotics

open scoped Topology

namespace LiLiuPrereqFouvry.CoprimePartition

theorem partition_cost_isLittleO :
    (fun u : ℝ => u ^ (2 / 5 : ℝ) * Real.log (partitionConstant * u)) =o[atTop]
      (fun u : ℝ => u) := by
  have hconst :
      (fun _ : ℝ => Real.log partitionConstant) =o[atTop]
        (fun u : ℝ => u ^ (3 / 5 : ℝ)) :=
    (isLittleO_const_id_atTop (Real.log partitionConstant)).comp_tendsto
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 5))
  have hlog := hconst.add (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 5))
  have hmul := (isBigO_refl (fun u : ℝ => u ^ (2 / 5 : ℝ)) atTop).mul_isLittleO hlog
  refine hmul.congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    simp only [Real.log_mul partitionConstant_pos.ne' hu.ne']
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [← Real.rpow_add hu]
    norm_num

theorem eventually_partition_log_cost {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      Real.log x ^ (2 / 5 : ℝ) * Real.log (partitionConstant * Real.log x) ≤
        ε * Real.log x := by
  have h := Real.tendsto_log_atTop.eventually (partition_cost_isLittleO.bound hε)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx₁
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx₁
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, abs_of_nonneg hlog] using hx)

theorem eventually_card_realPartition_le_rpow_of_factor
    {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ T : ℝ, 2 ≤ T → T ≤ x → ∀ ω : ℕ,
      (ω : ℝ) ≤ C * Real.log x ^ (1 / 5 : ℝ) →
        ((realPartition T ω).card : ℝ) ≤ x ^ ε := by
  filter_upwards [eventually_partition_log_cost
    (show 0 < ε / C ^ 2 by positivity), eventually_ge_atTop (2 : ℝ)] with x hx hx₂
  intro T hT hTx ω hω
  have hx₀ : 0 < x := by linarith
  have hT₀ : 0 < T := by linarith
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlog₂ : Real.log 2 ≤ Real.log x :=
    Real.log_le_log (by norm_num) hx₂
  have hbase : 1 ≤ partitionConstant * Real.log x := by
    have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hc : partitionConstant * Real.log 2 = 4 := by
      simp [partitionConstant, htwo.ne']
    have hm := mul_le_mul_of_nonneg_left hlog₂ partitionConstant_pos.le
    linarith
  have hω₂ : ((ω ^ 2 : ℕ) : ℝ) ≤ C ^ 2 * Real.log x ^ (2 / 5 : ℝ) := by
    have hs := pow_le_pow_left₀ (Nat.cast_nonneg ω) hω 2
    have heq : (Real.log x ^ (1 / 5 : ℝ)) ^ (2 : ℕ) =
        Real.log x ^ (2 / 5 : ℝ) := by
      rw [← Real.rpow_mul_natCast hlogx]
      norm_num
    simpa only [Nat.cast_pow, mul_pow, heq] using hs
  have hlogbase : 0 ≤ Real.log (partitionConstant * Real.log x) := Real.log_nonneg hbase
  have hpay : C ^ 2 *
      (Real.log x ^ (2 / 5 : ℝ) * Real.log (partitionConstant * Real.log x)) ≤
        ε * Real.log x := by
    apply (mul_le_mul_of_nonneg_left hx (sq_nonneg C)).trans_eq
    field_simp
  have hexponent :
      Real.log (partitionConstant * Real.log x) * ((ω ^ 2 : ℕ) : ℝ) ≤
        Real.log x * ε := by
    have hm := mul_le_mul_of_nonneg_right hω₂ hlogbase
    nlinarith
  calc
    ((realPartition T ω).card : ℝ) ≤ (partitionConstant * Real.log T) ^ (ω ^ 2) :=
      card_realPartition_le_log hT ω
    _ ≤ (partitionConstant * Real.log x) ^ (ω ^ 2) :=
      pow_le_pow_left₀
        (mul_nonneg partitionConstant_pos.le (Real.log_nonneg (by linarith)))
        (mul_le_mul_of_nonneg_left (Real.log_le_log hT₀ hTx) partitionConstant_pos.le) _
    _ = Real.exp (Real.log (partitionConstant * Real.log x) * ((ω ^ 2 : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]
    _ ≤ Real.exp (Real.log x * ε) := Real.exp_le_exp.mpr hexponent
    _ = x ^ ε := (Real.rpow_def_of_pos hx₀ ε).symm

end LiLiuPrereqFouvry.CoprimePartition

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFCoordinateShift

noncomputable section

open Set

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

namespace MathlibNt.SieveTheory.LiLiuPrereqWF.CoordinateShift

theorem delayConstant_pos : 0 < jr1965DelayConstant := by
  unfold jr1965DelayConstant
  positivity

theorem upper_sub_le_relative_length {s t : ℝ} (hs : 2 ≤ s) (hst : s ≤ t) :
    jr1965F s - jr1965F t ≤ jr1965DelayConstant / s * (t - s) := by
  have hbound (u : ℝ) (hu : u ∈ interior (Icc s t)) :
      -(jr1965DelayConstant / s) ≤ deriv jr1965F u := by
    rw [interior_Icc] at hu
    have hu2 : 2 < u := lt_of_le_of_lt hs hu.1
    have hs0 : 0 < s := by linarith
    have hu0 : 0 < u := by linarith
    rw [(hasDerivAt_jr1965F hu2).deriv]
    have hnum : -jr1965DelayConstant ≤ jr1965f (u - 1) - jr1965F u := by
      have := jr1965f_nonneg (show 0 < u - 1 by linarith)
      have := jr1965F_le_delayConstant (show 1 ≤ u by linarith)
      linarith
    have hdiv := div_le_div_of_nonneg_left delayConstant_pos.le hs0 hu.1.le
    have hnumdiv := div_le_div_of_nonneg_right hnum hu0.le
    rw [neg_div] at hnumdiv
    linarith
  have h := (convex_Icc s t).mul_sub_le_image_sub_of_le_deriv
    (continuousOn_jr1965F.mono (fun u hu => by
      change (0 : ℝ) < u
      linarith [hu.1]))
    (fun u hu => (hasDerivAt_jr1965F (by
      rw [interior_Icc] at hu
      linarith [hu.1])).differentiableAt.differentiableWithinAt)
    hbound s ⟨le_rfl, hst⟩ t ⟨hst, le_rfl⟩ hst
  linarith

theorem lower_sub_le_relative_length {s t : ℝ} (hs : 2 ≤ s) (hst : s ≤ t) :
    jr1965f t - jr1965f s ≤ jr1965DelayConstant / s * (t - s) := by
  have hbound (u : ℝ) (hu : u ∈ interior (Icc s t)) :
      deriv jr1965f u ≤ jr1965DelayConstant / s := by
    rw [interior_Icc] at hu
    have hu2 : 2 < u := lt_of_le_of_lt hs hu.1
    rw [(hasDerivAt_jr1965f hu2).deriv]
    have hnum : jr1965F (u - 1) - jr1965f u ≤ jr1965DelayConstant := by
      have := jr1965f_nonneg (show 0 < u by linarith)
      have := jr1965F_le_delayConstant (show 1 ≤ u - 1 by linarith)
      linarith
    exact (div_le_div_of_nonneg_right hnum (by linarith)).trans
      (div_le_div_of_nonneg_left delayConstant_pos.le (by linarith) hu.1.le)
  exact (convex_Icc s t).image_sub_le_mul_sub_of_deriv_le
    (continuousOn_jr1965f.mono (fun u hu => by
      change (0 : ℝ) < u
      linarith [hu.1]))
    (fun u hu => (hasDerivAt_jr1965f (by
      rw [interior_Icc] at hu
      linarith [hu.1])).differentiableAt.differentiableWithinAt)
    hbound s ⟨le_rfl, hst⟩ t ⟨hst, le_rfl⟩ hst

theorem scale_bounds {ε : ℝ} (hε : 0 < ε) (hε8 : ε < 1 / 8) :
    1 ≤ 1 + ε + ε ^ 9 ∧
      1 + ε + ε ^ 9 ≤ 1 + 2 * ε ∧ 2 * (1 + ε + ε ^ 9) < 3 := by
  have hp0 : 0 ≤ ε ^ 9 := pow_nonneg hε.le 9
  have hp8 : ε ^ 8 ≤ 1 := pow_le_one₀ hε.le (by linarith)
  have hp9 : ε ^ 9 ≤ ε := by
    calc
      ε ^ 9 = ε * ε ^ 8 := by ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hp8 hε.le
      _ = ε := mul_one _
  constructor
  · linarith
  constructor <;> linarith

theorem abs_shifts_le {ε s : ℝ} (hε : 0 < ε) (hε8 : ε < 1 / 8) (hs : 2 ≤ s) :
    |jr1965F s - jr1965F ((1 + ε + ε ^ 9) * s)| ≤
        (2 * jr1965DelayConstant) * ε ∧
      |jr1965f ((1 + ε + ε ^ 9) * s) - jr1965f s| ≤
        (2 * jr1965DelayConstant) * ε := by
  have hc := scale_bounds hε hε8
  have hs0 : 0 < s := by linarith
  have hst : s ≤ (1 + ε + ε ^ 9) * s := by nlinarith [hc.1]
  have ht0 : 0 < (1 + ε + ε ^ 9) * s := hs0.trans_le hst
  have hbudget :
      jr1965DelayConstant / s * ((1 + ε + ε ^ 9) * s - s) ≤
        (2 * jr1965DelayConstant) * ε := by
    calc
      _ = jr1965DelayConstant * ((1 + ε + ε ^ 9) - 1) := by
        field_simp
      _ ≤ (2 * jr1965DelayConstant) * ε := by
        nlinarith [mul_le_mul_of_nonneg_left hc.2.1 delayConstant_pos.le]
  constructor
  · have hab : jr1965F ((1 + ε + ε ^ 9) * s) ≤ jr1965F s := antitoneOn_jr1965F hs0 ht0 hst
    rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    exact (upper_sub_le_relative_length hs hst).trans hbudget
  · have hab : jr1965f s ≤ jr1965f ((1 + ε + ε ^ 9) * s) := monotoneOn_jr1965f hs0 ht0 hst
    rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    exact (lower_sub_le_relative_length hs hst).trans hbudget

theorem exists_uniform_coordinate_shift :
    ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε < 1 / 8 → ∀ s : ℝ, 2 ≤ s →
      jr1965F s ≤ jr1965F ((1 + ε + ε ^ 9) * s) + C * ε ∧
        jr1965f ((1 + ε + ε ^ 9) * s) ≤ jr1965f s + C * ε := by
  refine ⟨2 * jr1965DelayConstant, mul_pos (by norm_num) delayConstant_pos, ?_⟩
  intro ε hε hε8 s hs
  obtain ⟨hF, hf⟩ := abs_shifts_le hε hε8 hs
  exact ⟨by linarith [(le_abs_self _).trans hF],
    by linarith [(le_abs_self _).trans hf]⟩

theorem lower_edge_le {ε sQ : ℝ} (hε : 0 < ε) (hε8 : ε < 1 / 8)
    (hsQ : 2 ≤ sQ) (hsQc : sQ ≤ 2 * (1 + ε + ε ^ 9)) :
    jr1965f sQ ≤ (2 * jr1965DelayConstant) * ε := by
  have h := lower_sub_le_relative_length (s := 2) le_rfl hsQ
  rw [jr1965f_initial (u := 2) (by norm_num), sub_zero] at h
  have hc := (scale_bounds hε hε8).2.1
  calc
    jr1965f sQ ≤ jr1965DelayConstant / 2 * (sQ - 2) := h
    _ ≤ (2 * jr1965DelayConstant) * ε := by
      nlinarith [mul_le_mul_of_nonneg_left
        (show sQ - 2 ≤ 4 * ε by linarith) delayConstant_pos.le]

theorem upper_edge_exact {c sQ : ℝ} (_hsQ : 2 ≤ sQ)
    (hsQc : sQ ≤ 2 * c) (hc3 : 2 * c < 3) :
    jr1965F 2 * (2 * c / sQ) = jr1965F sQ * c := by
  rw [jr1965F_eq_of_le_three (by norm_num),
    jr1965F_eq_of_le_three (by linarith)]
  ring

end MathlibNt.SieveTheory.LiLiuPrereqWF.CoordinateShift

end

end

section

-- Source: Wu08Staircase

open Set MeasureTheory

namespace Wu08Staircase

noncomputable def table : List (ℝ × ℝ × ℝ) := [
  (20 / 10, 21 / 10, 211041 / 10000000),
  (21 / 10, 22 / 10, 191556 / 10000000),
  (22 / 10, 23 / 10, 173631 / 10000000),
  (23 / 10, 24 / 10, 157035 / 10000000),
  (24 / 10, 25 / 10, 141585 / 10000000),
  (25 / 10, 26 / 10, 127132 / 10000000),
  (26 / 10, 27 / 10, 113556 / 10000000),
  (27 / 10, 28 / 10, 100756 / 10000000),
  (28 / 10, 29 / 10, 88648 / 10000000),
  (29 / 10, 30 / 10, 77162 / 10000000),
  (30 / 10, 31 / 10, 66236 / 10000000),
  (31 / 10, 32 / 10, 55818 / 10000000),
  (32 / 10, 33 / 10, 46164 / 10000000),
  (33 / 10, 34 / 10, 37529 / 10000000),
  (34 / 10, 35 / 10, 30123 / 10000000),
  (35 / 10, 36 / 10, 23901 / 10000000),
  (36 / 10, 37 / 10, 18997 / 10000000),
  (37 / 10, 38 / 10, 15336 / 10000000),
  (38 / 10, 39 / 10, 12593 / 10000000),
  (39 / 10, 40 / 10, 10120 / 10000000),
  (40 / 10, 41 / 10, 8099 / 10000000)]

noncomputable def eval : List (ℝ × ℝ × ℝ) → ℝ → ℝ
  | [], _ => 0
  | (a,b,c) :: rest, t => if a < t ∧ t ≤ b then c else eval rest t

noncomputable def profile : ℝ → ℝ := eval table

theorem eval_bounds (L : List (ℝ × ℝ × ℝ))
    (hL : ∀ r ∈ L, 0 ≤ r.2.2 ∧ r.2.2 ≤ QuarterTrim.q) (t : ℝ) :
    0 ≤ eval L t ∧ eval L t ≤ QuarterTrim.q := by
  induction L with
  | nil => simpa [eval] using le_of_lt QuarterTrim.q_pos
  | cons r L ih =>
    rcases r with ⟨a, b, c⟩
    simp only [eval]
    split
    · exact hL _ (List.mem_cons_self ..)
    · exact ih (fun r hr => hL r (List.mem_cons_of_mem _ hr))

theorem table_bounds : ∀ r ∈ table, 0 ≤ r.2.2 ∧ r.2.2 ≤ QuarterTrim.q := by
  intro r hr
  simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals subst r; norm_num [QuarterTrim.q]

theorem profile_bounds (t : ℝ) : 0 ≤ profile t ∧ profile t ≤ QuarterTrim.q :=
  eval_bounds table table_bounds t

theorem measurable_eval (L : List (ℝ × ℝ × ℝ)) : Measurable (eval L) := by
  induction L with
  | nil => exact measurable_const
  | cons r L ih =>
    rcases r with ⟨a, b, c⟩
    exact Measurable.ite measurableSet_Ioc measurable_const ih

theorem measurable_profile : Measurable profile := measurable_eval table

end Wu08Staircase

end

section

-- Source: Wu08StaircaseIntegral

open Set MeasureTheory QuarterTrim

namespace Wu08Staircase

theorem measurable_kernel : Measurable (fun v : ℝ × ℝ => kernel profile v.1 v.2) := by
  unfold kernel
  apply Measurable.div
  · apply measurable_profile.comp
    unfold u
    fun_prop
  · have hf : Measurable (fun v : ℝ × ℝ ↦ (1 / 2 : ℝ) - v.1 - v.2) :=
      (measurable_const.sub measurable_fst).sub measurable_snd
    exact (measurable_fst.mul measurable_snd).mul hf

theorem inner_integrable (x : ℝ) (hx : x ∈ Icc alpha (alpha + d)) :
    IntervalIntegrable (kernel profile x) volume (1 / 4) (top x) := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le (top_ge hx)).2
  apply Measure.integrableOn_of_bounded (M := 2 * q / alpha ^ 2)
    (measure_Icc_lt_top.ne)
    ((measurable_kernel.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  change ‖kernel profile x y‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (kernel_bounds ⟨hx, hy⟩ (profile_bounds _)).1]
  exact (kernel_bounds ⟨hx, hy⟩ (profile_bounds _)).2

noncomputable def sectionIntegral (x : ℝ) : ℝ :=
  ∫ y : ℝ, (Ioc (1 / 4) (top x)).indicator (kernel profile x) y

theorem measurable_sectionIntegral : Measurable sectionIntegral := by
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  classical
  unfold Function.uncurry Set.indicator
  apply Measurable.ite _ measurable_kernel measurable_const
  have ht : Measurable (fun v : ℝ × ℝ ↦ top v.1) :=
    measurable_const.sub measurable_fst
  change MeasurableSet ({v : ℝ × ℝ | (1 / 4 : ℝ) < v.2} ∩ {v : ℝ × ℝ | v.2 ≤ top v.1})
  exact (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd ht)

theorem sectionIntegral_eq (x : ℝ) (hx : x ∈ Icc alpha (alpha + d)) :
    sectionIntegral x = ∫ y in (1 / 4)..top x, kernel profile x y := by
  rw [intervalIntegral.integral_of_le (top_ge hx)]
  exact integral_indicator measurableSet_Ioc

theorem sectionIntegral_bounds (x : ℝ) (hx : x ∈ Icc alpha (alpha + d)) :
    0 ≤ sectionIntegral x ∧ sectionIntegral x ≤ d * (2 * q / alpha ^ 2) := by
  rw [sectionIntegral_eq x hx]
  constructor
  · apply intervalIntegral.integral_nonneg (top_ge hx)
    intro y hy
    exact (kernel_bounds ⟨hx, hy⟩ (profile_bounds _)).1
  · have hb := intervalIntegral.integral_mono_on (top_ge hx)
      (inner_integrable x hx) (intervalIntegrable_const (c := 2 * q / alpha ^ 2))
      (fun y hy => (kernel_bounds ⟨hx, hy⟩ (profile_bounds _)).2)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hb
    have hl : top x - 1 / 4 ≤ d := by
      dsimp [top, d]
      linarith [hx.1]
    exact hb.trans (mul_le_mul_of_nonneg_right hl
      (div_nonneg (mul_nonneg (by norm_num) (le_of_lt q_pos)) (sq_nonneg alpha)))

theorem outer_integrable : IntervalIntegrable
    (fun x => ∫ y in (1 / 4)..top x, kernel profile x y) volume alpha (alpha + d) := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le
    (by linarith [d_pos] : alpha ≤ alpha + d)).2
  have hi : IntegrableOn sectionIntegral (Icc alpha (alpha + d)) volume := by
    apply Measure.integrableOn_of_bounded (M := d * (2 * q / alpha ^ 2))
      measure_Icc_lt_top.ne measurable_sectionIntegral.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sectionIntegral_bounds x hx).1]
    exact (sectionIntegral_bounds x hx).2
  apply hi.congr_fun _ measurableSet_Icc
  intro x hx
  exact sectionIntegral_eq x hx

end Wu08Staircase

end

section

-- Source: ShrinkGeometry

open Set MeasureTheory QuarterTrim

namespace StaircaseShrink

noncomputable def upper (t x : ℝ) : ℝ :=
  min ((1 / 2 - t) / 2) (1 / 2 - t - 2 * alpha - x)

def domain (t : ℝ) : Set (ℝ × ℝ) :=
  {v | v.1 ∈ Icc alpha beta ∧ v.2 ∈ Icc beta (upper t v.1)}

noncomputable def shiftedU (delta x y : ℝ) : ℝ :=
  (1 / 2 - delta - x - y) / alpha

noncomputable def bound : ℝ := q / (2 * alpha ^ 2 * beta)

theorem fixed_bounds : 0 < beta ∧ alpha < beta ∧ beta < 2 * alpha := by
  norm_num [alpha, beta]

theorem bound_pos : 0 < bound := by
  unfold bound
  exact div_pos q_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos alpha_pos)) fixed_bounds.1)

theorem upper_ge {t x : ℝ} (ht : t ≤ 1 / 1000) (hx : x ≤ beta) :
    beta ≤ upper t x := by
  apply le_min
  · norm_num [beta] at *
    linarith
  · norm_num [alpha, beta] at *
    linarith

theorem upper_mono {t x : ℝ} (ht : 0 ≤ t) : upper t x ≤ upper 0 x := by
  apply min_le_min <;> linarith

theorem upper_loss {t x : ℝ} (ht : 0 ≤ t) :
    0 ≤ upper 0 x - upper t x ∧ upper 0 x - upper t x ≤ t := by
  refine ⟨sub_nonneg.mpr (upper_mono ht), ?_⟩
  have h₁ := min_le_left ((1 / 2 - (0 : ℝ)) / 2) (1 / 2 - 0 - 2 * alpha - x)
  have h₂ := min_le_right ((1 / 2 - (0 : ℝ)) / 2) (1 / 2 - 0 - 2 * alpha - x)
  have h : upper 0 x - t ≤ upper t x := by
    apply le_min <;> dsimp [upper] at * <;> linarith
  linarith

theorem domain_iff (t x y : ℝ) : (x, y) ∈ domain t ↔
    alpha ≤ x ∧ x ≤ beta ∧ beta ≤ y ∧ y ≤ (1 / 2 - t) / 2 ∧
      x + y ≤ 1 / 2 - t - 2 * alpha := by
  simp only [domain, mem_ofPred_eq, mem_Icc, upper, le_min_iff]
  constructor
  · rintro ⟨⟨ha,hb⟩, hc, hd, he⟩
    exact ⟨ha,hb,hc,hd,by linarith⟩
  · rintro ⟨ha,hb,hc,hd,he⟩
    exact ⟨⟨ha,hb⟩,hc,hd,by linarith⟩

theorem domain_subset {t : ℝ} (ht : 0 ≤ t) : domain t ⊆ domain 0 := by
  intro v hv
  exact ⟨hv.1,hv.2.1,hv.2.2.trans (upper_mono ht)⟩

theorem source_budgets {t delta x y : ℝ} (_ht : 0 < t)
    (hd : 0 < delta) (hdt : delta ≤ t / 2) (h : (x,y) ∈ domain t) :
    x ≤ y ∧ 2 * y ≤ 1 / 2 - t ∧ 2 * y < 1 / 2 - delta ∧
    2 * x + y ≤ 1 / 2 - t - 2 * alpha + beta ∧
    2 * x + y < 1 / 2 - delta ∧
    x + y + alpha ≤ 1 / 2 - t - alpha ∧
    2 ≤ shiftedU delta x y ∧ shiftedU delta x y ≤ u x y := by
  obtain ⟨ha,hb,hc,hd',he⟩ := (domain_iff t x y).1 h
  have hab := fixed_bounds.2.2
  refine ⟨hb.trans hc, by linarith, by linarith, by linarith,
    by linarith, by linarith, ?_, ?_⟩
  · apply (le_div_iff₀ alpha_pos).2
    linarith
  · apply (div_le_div_iff_of_pos_right alpha_pos).2
    linarith

theorem kernel_bounds {x y : ℝ} (h : (x,y) ∈ domain 0) :
    0 ≤ kernel Wu08Staircase.profile x y ∧
      kernel Wu08Staircase.profile x y ≤ bound := by
  obtain ⟨ha,hb,hc,hd,he⟩ := (domain_iff 0 x y).1 h
  have hx0 := lt_of_lt_of_le alpha_pos ha
  have hy0 := lt_of_lt_of_le fixed_bounds.1 hc
  have hz : 2 * alpha ≤ 1 / 2 - x - y := by linarith
  have hz0 : 0 < 1 / 2 - x - y := lt_of_lt_of_le (mul_pos (by norm_num) alpha_pos) hz
  have hden0 : 0 < x * y * (1 / 2 - x - y) := mul_pos (mul_pos hx0 hy0) hz0
  have hxy : alpha * beta ≤ x * y := mul_le_mul ha hc (le_of_lt fixed_bounds.1) (le_of_lt hx0)
  have hden : 2 * alpha ^ 2 * beta ≤ x * y * (1 / 2 - x - y) := by
    have hm := mul_le_mul hxy hz (le_of_lt (mul_pos (by norm_num) alpha_pos))
      (le_of_lt (mul_pos hx0 hy0))
    nlinarith
  have hp := Wu08Staircase.profile_bounds (u x y)
  refine ⟨div_nonneg hp.1 (le_of_lt hden0), ?_⟩
  apply (div_le_iff₀ hden0).2
  have heq : bound * (2 * alpha ^ 2 * beta) = q := by
    unfold bound
    exact div_mul_cancel₀ _ (ne_of_gt (mul_pos (mul_pos (by norm_num)
      (sq_pos_of_pos alpha_pos)) fixed_bounds.1))
  exact hp.2.trans (heq ▸ mul_le_mul_of_nonneg_left hden (le_of_lt bound_pos))

end StaircaseShrink

end

section

-- Source: ShrinkNodeTransfer

open Set QuarterTrim

namespace StaircaseShrink

theorem original_u_upper {t x y : ℝ} (h : (x,y) ∈ domain t) : u x y ≤ 41 / 10 := by
  apply (div_le_iff₀ alpha_pos).2
  have hx := h.1.1
  have hy := h.2.1
  norm_num [alpha, beta] at hx hy ⊢
  linarith

theorem table_right_endpoints : ∀ r ∈ Wu08Staircase.table,
    r.2.1 ∈ Icc (2 : ℝ) (41 / 10) := by
  intro r hr
  simp only [Wu08Staircase.table, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals subst r; norm_num [mem_Icc]

theorem eval_le_of_nodes (L : List (ℝ × ℝ × ℝ)) (h : ℝ → ℝ)
    (hm : AntitoneOn h (Icc 2 (41 / 10)))
    (hn : ∀ r ∈ L, r.2.1 ∈ Icc 2 (41 / 10) ∧ r.2.2 ≤ h r.2.1)
    {s v : ℝ} (hs : s ∈ Icc 2 (41 / 10)) (hsv : s ≤ v) (hs0 : 0 ≤ h s) :
    Wu08Staircase.eval L v ≤ h s := by
  induction L with
  | nil => exact hs0
  | cons r L ih =>
    rcases r with ⟨a,b,c⟩
    dsimp only [Wu08Staircase.eval]
    split
    · rename_i hv
      obtain ⟨hb,hc⟩ := hn _ (List.mem_cons_self ..)
      exact hc.trans (hm hs hb (hsv.trans hv.2))
    · exact ih (fun r hr => hn r (List.mem_cons_of_mem _ hr))

theorem profile_le_shifted_h (h : ℝ → ℝ)
    (hm : AntitoneOn h (Icc 2 (41 / 10)))
    (hnonneg : ∀ s ∈ Icc 2 (41 / 10), 0 ≤ h s)
    (hnodes : ∀ r ∈ Wu08Staircase.table, r.2.2 ≤ h r.2.1)
    {t delta x y : ℝ} (ht : 0 < t) (hd : 0 < delta) (hdt : delta ≤ t / 2)
    (hP : (x,y) ∈ domain t) : Wu08Staircase.profile (u x y) ≤ h (shiftedU delta x y) := by
  have hb := source_budgets ht hd hdt hP
  have hsu := hb.2.2.2.2.2.2.2
  have hs : shiftedU delta x y ∈ Icc 2 (41 / 10) :=
    ⟨hb.2.2.2.2.2.2.1, hsu.trans (original_u_upper hP)⟩
  exact eval_le_of_nodes Wu08Staircase.table h hm
    (fun r hr => ⟨table_right_endpoints r hr, hnodes r hr⟩) hs hsu (hnonneg _ hs)

end StaircaseShrink

end

section

-- Source: ShrinkIntegral

open Set MeasureTheory QuarterTrim

namespace StaircaseShrink

noncomputable def fibre (t x : ℝ) : ℝ :=
  ∫ y in beta..upper t x, kernel Wu08Staircase.profile x y

noncomputable def strip (t x : ℝ) : ℝ :=
  ∫ y in upper t x..upper 0 x, kernel Wu08Staircase.profile x y

theorem segment_integrable {x a b : ℝ} (hx : x ∈ Icc alpha beta)
    (ha : beta ≤ a) (hab : a ≤ b) (hb : b ≤ upper 0 x) :
    IntervalIntegrable (kernel Wu08Staircase.profile x) volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
  apply Measure.integrableOn_of_bounded (M := bound) measure_Icc_lt_top.ne
    ((Wu08Staircase.measurable_kernel.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  have h := kernel_bounds (show (x,y) ∈ domain 0 from
    ⟨hx,ha.trans hy.1,hy.2.trans hb⟩)
  change ‖kernel Wu08Staircase.profile x y‖ ≤ bound
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

theorem inner_integrable {t x : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 1000)
    (hx : x ∈ Icc alpha beta) :
    IntervalIntegrable (kernel Wu08Staircase.profile x) volume beta (upper t x) :=
  segment_integrable hx le_rfl (upper_ge ht' hx.2) (upper_mono ht)

theorem strip_integrable {t x : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 1000)
    (hx : x ∈ Icc alpha beta) :
    IntervalIntegrable (kernel Wu08Staircase.profile x) volume (upper t x) (upper 0 x) :=
  segment_integrable hx (upper_ge ht' hx.2) (upper_mono ht) le_rfl

theorem fibre_sub_eq_strip {t x : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 1000)
    (hx : x ∈ Icc alpha beta) : fibre 0 x - fibre t x = strip t x := by
  have he := intervalIntegral.integral_add_adjacent_intervals
    (inner_integrable ht ht' hx) (strip_integrable ht ht' hx)
  dsimp [fibre, strip]
  linarith

theorem strip_bounds {t x : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 1000)
    (hx : x ∈ Icc alpha beta) : 0 ≤ strip t x ∧ strip t x ≤ bound * t := by
  have hbounds : ∀ y ∈ Icc (upper t x) (upper 0 x),
      0 ≤ kernel Wu08Staircase.profile x y ∧ kernel Wu08Staircase.profile x y ≤ bound := by
    intro y hy
    exact kernel_bounds ⟨hx, (upper_ge ht' hx.2).trans hy.1, hy.2⟩
  constructor
  · exact intervalIntegral.integral_nonneg (upper_mono ht) (fun y hy => (hbounds y hy).1)
  · have hm := intervalIntegral.integral_mono_on (upper_mono ht)
      (strip_integrable ht ht' hx) (intervalIntegrable_const (c := bound))
      (fun y hy => (hbounds y hy).2)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hm
    exact hm.trans (by nlinarith [(upper_loss (x := x) ht).2, bound_pos])

noncomputable def measurableFibre (t x : ℝ) : ℝ :=
  ∫ y : ℝ, (Ioc beta (upper t x)).indicator (kernel Wu08Staircase.profile x) y

theorem measurable_fibre (t : ℝ) : Measurable (measurableFibre t) := by
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  classical
  unfold Function.uncurry Set.indicator
  apply Measurable.ite _ Wu08Staircase.measurable_kernel measurable_const
  have hu : Measurable (fun v : ℝ × ℝ ↦ upper t v.1) := by
    unfold upper
    fun_prop
  change MeasurableSet ({v : ℝ × ℝ | beta < v.2} ∩ {v : ℝ × ℝ | v.2 ≤ upper t v.1})
  exact (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd hu)

theorem measurableFibre_eq {t x : ℝ} (ht' : t ≤ 1 / 1000)
    (hx : x ∈ Icc alpha beta) : measurableFibre t x = fibre t x := by
  unfold fibre measurableFibre
  rw [intervalIntegral.integral_of_le (upper_ge ht' hx.2)]
  exact integral_indicator measurableSet_Ioc

theorem fibre_bounds {t x : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 1000)
    (hx : x ∈ Icc alpha beta) : 0 ≤ fibre t x ∧ fibre t x ≤ bound := by
  have hbounds : ∀ y ∈ Icc beta (upper t x),
      0 ≤ kernel Wu08Staircase.profile x y ∧ kernel Wu08Staircase.profile x y ≤ bound := by
    intro y hy
    exact kernel_bounds (domain_subset ht ⟨hx,hy⟩)
  constructor
  · exact intervalIntegral.integral_nonneg (upper_ge ht' hx.2) (fun y hy => (hbounds y hy).1)
  · have hm := intervalIntegral.integral_mono_on (upper_ge ht' hx.2)
      (inner_integrable ht ht' hx) (intervalIntegrable_const (c := bound))
      (fun y hy => (hbounds y hy).2)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hm
    have hu : upper t x ≤ (1 / 2 - t) / 2 := min_le_left _ _
    have hl : upper t x - beta ≤ 1 := by linarith [fixed_bounds.1]
    exact hm.trans (by nlinarith [bound_pos])

theorem outer_integrable {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 1000) :
    IntervalIntegrable (fibre t) volume alpha beta := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le fixed_bounds.2.1.le).2
  have hi : IntegrableOn (measurableFibre t) (Icc alpha beta) volume := by
    apply Measure.integrableOn_of_bounded (M := bound) measure_Icc_lt_top.ne
      (measurable_fibre t).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [measurableFibre_eq ht' hx, Real.norm_eq_abs,
      abs_of_nonneg (fibre_bounds ht ht' hx).1]
    exact (fibre_bounds ht ht' hx).2
  exact hi.congr_fun (fun x hx => measurableFibre_eq ht' hx) measurableSet_Icc

theorem outer_strip_integrable {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 1000) :
    IntervalIntegrable (strip t) volume alpha beta := by
  apply ((outer_integrable (t := 0) le_rfl (by norm_num)).sub
    (outer_integrable ht ht')).congr
  intro x hx
  apply fibre_sub_eq_strip ht ht'
  rw [uIoc_of_le fixed_bounds.2.1.le] at hx
  exact ⟨hx.1.le,hx.2⟩

end StaircaseShrink

end
