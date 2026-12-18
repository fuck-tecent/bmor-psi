import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.TriangleLogSaving.F05cV2.Arith

namespace Conjectures.TriangleLogSaving.F05cV2

open Finset Real MeasureTheory
open scoped FourierTransform SchwartzMap ContDiff

noncomputable section

def phiHat (Φ : ℝ → ℝ) (ξ : ℝ) : ℂ :=
  ∫ t : ℝ, (Φ t : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ))

def sampleFn (Φ : ℝ → ℝ) (N : ℕ) (y t : ℝ) : ℂ :=
  (Φ (t / (N : ℝ)) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (y : ℂ))

lemma phi_hasCompactSupport {Φ : ℝ → ℝ} (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0) :
    HasCompactSupport (fun t : ℝ => (Φ t : ℂ)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 : ℝ)) (b := 2)) ?_
  intro t ht
  by_contra hnot
  have hnotoo : t ∉ Set.Ioo (1 : ℝ) 2 := fun h => hnot ⟨h.1.le, h.2.le⟩
  exact ht (by simp [hsupp t hnotoo])

lemma phi_contDiff_complex {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ) :
    ContDiff ℝ ∞ (fun t : ℝ => (Φ t : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_infty.mpr hΦ)

lemma phiHat_eq_fourier {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0) (ξ : ℝ) :
    let g : 𝓢(ℝ, ℂ) := (phi_hasCompactSupport hsupp).toSchwartzMap (phi_contDiff_complex hΦ)
    (𝓕 g) ξ = phiHat Φ ξ := by
  intro g
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
  dsimp only
  have hi : inner ℝ t ξ = t * ξ := by simp [inner, mul_comm]
  rw [hi, smul_eq_mul, mul_comm]
  change (Φ t : ℂ) * Complex.exp (↑(-2 * Real.pi * (t * ξ)) * Complex.I) =
    (Φ t : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ))
  congr 2
  push_cast
  ring

lemma phiHat_continuous {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0) :
    Continuous (phiHat Φ) := by
  let g : 𝓢(ℝ, ℂ) := (phi_hasCompactSupport hsupp).toSchwartzMap (phi_contDiff_complex hΦ)
  have heq : phiHat Φ = fun ξ => (𝓕 g) ξ := funext (fun ξ => (phiHat_eq_fourier hΦ hsupp ξ).symm)
  rw [heq]
  exact (𝓕 g).continuous

lemma phiHat_decay {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0) (A : ℕ) :
    ∃ CΦ : ℝ, 0 < CΦ ∧ ∀ u : ℝ, ‖phiHat Φ u‖ ≤ CΦ / (1 + |u|) ^ A := by
  let g : 𝓢(ℝ, ℂ) := (phi_hasCompactSupport hsupp).toSchwartzMap (phi_contDiff_complex hΦ)
  obtain ⟨C0, hC0, hb0⟩ := (𝓕 g).decay 0 0
  obtain ⟨CA, hCA, hbA⟩ := (𝓕 g).decay A 0
  refine ⟨(2 : ℝ) ^ A * (C0 + CA), by positivity, fun u => ?_⟩
  have heq : (𝓕 g) u = phiHat Φ u := phiHat_eq_fourier hΦ hsupp u
  have h0 : ‖phiHat Φ u‖ ≤ C0 := by
    have := hb0 u
    simpa [norm_iteratedFDeriv_zero, heq] using this
  have hA : |u| ^ A * ‖phiHat Φ u‖ ≤ CA := by
    have := hbA u
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, heq] using this
  have hpow : (1 + |u|) ^ A ≤ (2 : ℝ) ^ A * (1 + |u| ^ A) := by
    have h1 : 1 + |u| ≤ 2 * max 1 |u| := by
      have := le_max_left (1 : ℝ) |u|
      have := le_max_right (1 : ℝ) |u|
      linarith
    have h2 : (1 + |u|) ^ A ≤ (2 * max 1 |u|) ^ A := pow_le_pow_left₀ (by positivity) h1 A
    rw [mul_pow] at h2
    have h3 : (max (1 : ℝ) |u|) ^ A ≤ 1 + |u| ^ A := by
      rcases le_total (1 : ℝ) |u| with h | h
      · rw [max_eq_right h]; linarith [pow_nonneg (abs_nonneg u) A]
      · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (abs_nonneg u) A]
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ A by positivity]
  rw [le_div_iff₀ (by positivity)]
  calc ‖phiHat Φ u‖ * (1 + |u|) ^ A
      ≤ ‖phiHat Φ u‖ * ((2 : ℝ) ^ A * (1 + |u| ^ A)) :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = (2 : ℝ) ^ A * (‖phiHat Φ u‖ + |u| ^ A * ‖phiHat Φ u‖) := by ring
    _ ≤ (2 : ℝ) ^ A * (C0 + CA) :=
        mul_le_mul_of_nonneg_left (add_le_add h0 hA) (by positivity)

lemma sampleFn_support {Φ : ℝ → ℝ} (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0)
    {N : ℕ} (hN : 1 ≤ N) (y : ℝ) :
    HasCompactSupport (sampleFn Φ N y) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * (N : ℝ))) ?_
  intro t ht
  by_contra hnot
  have hnotoo : t / (N : ℝ) ∉ Set.Ioo (1 : ℝ) 2 := by
    rintro ⟨h1, h2⟩
    apply hnot
    constructor
    · have := (lt_div_iff₀ hN0).mp h1
      linarith
    · exact ((div_lt_iff₀ hN0).mp h2).le
  exact ht (by simp [sampleFn, hsupp _ hnotoo])

lemma sampleFn_smooth {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ) (N : ℕ) (y : ℝ) :
    ContDiff ℝ ∞ (sampleFn Φ N y) := by
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => (Φ (t / (N : ℝ)) : ℂ)) :=
    (phi_contDiff_complex hΦ).comp (contDiff_id.div_const (N : ℝ))
  have h2 : ContDiff ℝ ∞ (fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (y : ℂ))) := by
    have hi : ContDiff ℝ ∞ (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
    fun_prop
  exact h1.mul h2

lemma sampleFn_dual {Φ : ℝ → ℝ} {N : ℕ} (hN : 1 ≤ N) (y m : ℝ) :
    𝓕 (sampleFn Φ N y) m = (N : ℂ) * phiHat Φ ((N : ℝ) * (m - y)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  let g := fun t : ℝ => (Φ t : ℂ) * Complex.exp (-2 * Real.pi * Complex.I *
    (((N : ℝ) * (m - y) : ℝ) : ℂ) * (t : ℂ))
  have he := Measure.integral_comp_div g (N : ℝ)
  rw [abs_of_pos hN0, Complex.real_smul] at he
  rw [Real.fourier_eq']
  refine Eq.trans ?_ he
  refine integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
  dsimp only
  have hi : inner ℝ t m = t * m := by simp [inner, mul_comm]
  rw [hi, smul_eq_mul, sampleFn, mul_comm, mul_assoc, ← Complex.exp_add]
  unfold g
  congr 2
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
  push_cast
  field_simp [hNC]
  ring

/-- 1D Poisson summation on `Icc 1 (2 * N)` for smooth `Φ` supported in `(1, 2)`. -/
lemma poisson_sum_Icc {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0)
    {N : ℕ} (hN : 1 ≤ N) (y : ℝ) :
    Summable (fun k : ℤ => ‖phiHat Φ ((N : ℝ) * ((k : ℝ) - y))‖) ∧
    (∑ n ∈ Finset.Icc 1 (2 * N),
      (Φ ((n : ℝ) / (N : ℝ)) : ℂ) *
        Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) * y : ℝ) : ℂ))) =
      (N : ℂ) * ∑' k : ℤ, phiHat Φ ((N : ℝ) * ((k : ℝ) - y)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  let f : 𝓢(ℝ, ℂ) := (sampleFn_support hsupp hN y).toSchwartzMap (sampleFn_smooth hΦ N y)
  have hf (k : ℤ) : (𝓕 f) (k : ℝ) = (N : ℂ) * phiHat Φ ((N : ℝ) * ((k : ℝ) - y)) := by
    rw [SchwartzMap.fourier_coe]
    exact sampleFn_dual hN y k
  have hlat : Summable (fun k : ℤ => ‖(𝓕 f) (k : ℝ)‖) := by
    have hd := ((𝓕 f).isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite
    exact summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2)) hd.norm_left
  have hsum : Summable (fun k : ℤ => ‖phiHat Φ ((N : ℝ) * ((k : ℝ) - y))‖) := by
    have h := hlat.mul_left (N : ℝ)⁻¹
    refine h.congr (fun k => ?_)
    rw [hf, norm_mul, Complex.norm_natCast, inv_mul_cancel_left₀ hN0.ne']
  refine ⟨hsum, ?_⟩
  have hpois := SchwartzMap.tsum_eq_tsum_fourier f 0
  change (∑' k : ℤ, sampleFn Φ N y (0 + (k : ℝ))) = _ at hpois
  have hpois' : (∑' k : ℤ, sampleFn Φ N y (k : ℝ)) =
      (N : ℂ) * ∑' k : ℤ, phiHat Φ ((N : ℝ) * ((k : ℝ) - y)) := by
    rw [← tsum_mul_left]
    simpa only [zero_add, AddCircle.coe_zero, fourier_eval_zero, mul_one, hf] using hpois
  have hsuppZ : ∀ k : ℤ, k ∉ (Finset.Icc 1 (2 * N)).image Int.ofNat → sampleFn Φ N y (k : ℝ) = 0 := by
    intro k hk
    have hnot : (k : ℝ) / (N : ℝ) ∉ Set.Ioo (1 : ℝ) 2 := by
      rintro ⟨h1, h2⟩
      apply hk
      have hk1 : (N : ℝ) < (k : ℝ) := by linarith [(lt_div_iff₀ hN0).mp h1]
      have hk2 : (k : ℝ) < 2 * (N : ℝ) := (div_lt_iff₀ hN0).mp h2
      have hk1Z : (N : ℤ) < k := by exact_mod_cast hk1
      have hk2Z : k < 2 * (N : ℤ) := by exact_mod_cast hk2
      refine Finset.mem_image.mpr ⟨k.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      exact Int.toNat_of_nonneg (by omega)
    simp [sampleFn, hsupp _ hnot]
  rw [← hpois', tsum_eq_sum hsuppZ]
  rw [Finset.sum_image (fun a _ b _ h => Int.ofNat.inj h)]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  unfold sampleFn
  simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
  congr 2
  push_cast
  ring

/-- Spacing sum on one side (from F03b pattern). -/

def indexPair (u v : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc u v) ×ˢ (Finset.range v)).filter
    (fun p => 0 < p.2 ∧ p.2 < p.1 ∧ Nat.Coprime p.2 p.1)

def termP (Φ : ℝ → ℝ) (N q r : ℕ) (x : ℝ) : ℂ :=
  (coeffA q : ℂ) * ∑ n ∈ Finset.Icc 1 (2 * N),
    (Φ ((n : ℝ) / (N : ℝ)) : ℂ) *
      Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) * (x - (r : ℝ) / (q : ℝ)) : ℝ) : ℂ))

def blockSum (Φ : ℝ → ℝ) (N u v : ℕ) (x : ℝ) : ℂ :=
  ∑ p ∈ indexPair u v, termP Φ N p.1 p.2 x

lemma blockSum_continuous {Φ : ℝ → ℝ} (N u v : ℕ) :
    Continuous (blockSum Φ N u v) := by
  unfold blockSum termP
  fun_prop

/-- Reduce `∫ x in Icc 0 1, W (x / θ) * g x` to `∫ x in θ..(2 * θ), W (x / θ) * g x`. -/
lemma setIntegral_Icc_zero_one_eq_theta {W : ℝ → ℝ} (g : ℝ → ℝ) {θ : ℝ}
    (hθ : 0 < θ) (hθ8 : θ ≤ 1 / 8)
    (hW0 : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → W x = 0) :
    (∫ x in Set.Icc (0 : ℝ) 1, W (x / θ) * g x) =
      ∫ x in θ..(2 * θ), W (x / θ) * g x := by
  rw [intervalIntegral.integral_of_le (by linarith : θ ≤ 2 * θ),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [← MeasureTheory.integral_indicator measurableSet_Icc,
    ← MeasureTheory.integral_indicator measurableSet_Icc]
  congr 1
  funext x
  by_cases hx : x ∈ Set.Icc θ (2 * θ)
  · have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simp [Set.indicator, hx, hx01]
  · have hnot : x / θ ∉ Set.Ioo (1 : ℝ) 2 := by
      rintro ⟨h1, h2⟩
      apply hx
      exact ⟨by linarith [(lt_div_iff₀ hθ).mp h1], ((div_lt_iff₀ hθ).mp h2).le⟩
    simp [Set.indicator, hx, hW0 (x / θ) hnot]

/-- Positivity of `∫ Φ^2` for continuous compactly supported nonzero `Φ`. -/
lemma integral_phi_sq_pos {Φ : ℝ → ℝ} (hΦc : Continuous Φ)
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0) (hne : ∃ x, Φ x ≠ 0) :
    0 < ∫ t : ℝ, (Φ t) ^ 2 := by
  have hsqc : Continuous (fun t : ℝ => (Φ t) ^ 2) := hΦc.pow 2
  have hsqsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → (Φ x) ^ 2 = 0 := fun x hx => by
    rw [hsupp x hx]; ring
  have hsqpos : ∃ x, 0 < (Φ x) ^ 2 := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, sq_pos_of_ne_zero hx⟩
  obtain ⟨α, β, w₀, _, hαβ, _, hw₀, hlb⟩ :=
    exists_pos_interval_of_continuous hsqc hsqsupp hsqpos
  have hcs : HasCompactSupport (fun t : ℝ => (Φ t) ^ 2) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 : ℝ)) (b := 2)) ?_
    intro t ht
    by_contra hnot
    exact ht (hsqsupp t (fun h => hnot ⟨h.1.le, h.2.le⟩))
  have hint : Integrable (fun t : ℝ => (Φ t) ^ 2) := hsqc.integrable_of_hasCompactSupport hcs
  have hle1 : (β - α) * w₀ ≤ ∫ t in Set.Icc α β, (Φ t) ^ 2 := by
    have hconst : ∫ _t in Set.Icc α β, w₀ = (β - α) * w₀ := by
      rw [MeasureTheory.setIntegral_const, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    rw [← hconst]
    refine MeasureTheory.setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      hint.integrableOn measurableSet_Icc hlb
  have hle2 : ∫ t in Set.Icc α β, (Φ t) ^ 2 ≤ ∫ t : ℝ, (Φ t) ^ 2 :=
    MeasureTheory.setIntegral_le_integral hint (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
  have hpos : 0 < (β - α) * w₀ := mul_pos (by linarith) hw₀
  linarith

lemma phiHat_contDiff {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0) (n : ℕ) :
    ContDiff ℝ n (phiHat Φ) := by
  let g : 𝓢(ℝ, ℂ) := (phi_hasCompactSupport hsupp).toSchwartzMap (phi_contDiff_complex hΦ)
  have heq : phiHat Φ = fun ξ => (𝓕 g) ξ := funext (fun ξ => (phiHat_eq_fourier hΦ hsupp ξ).symm)
  rw [heq]
  exact (𝓕 g).smooth n

lemma phiHat_iteratedDeriv_decay {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0) (k A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, ‖iteratedDeriv k (phiHat Φ) u‖ ≤ C / (1 + |u|) ^ A := by
  let g : 𝓢(ℝ, ℂ) := (phi_hasCompactSupport hsupp).toSchwartzMap (phi_contDiff_complex hΦ)
  let fg : 𝓢(ℝ, ℂ) := 𝓕 g
  have heq : phiHat Φ = (fg : ℝ → ℂ) := funext (fun ξ => (phiHat_eq_fourier hΦ hsupp ξ).symm)
  obtain ⟨C0, hC0, hb0⟩ := fg.decay 0 k
  obtain ⟨CA, hCA, hbA⟩ := fg.decay A k
  refine ⟨(2 : ℝ) ^ A * (C0 + CA) + 1, by positivity, fun u => ?_⟩
  have hnorm : ‖iteratedDeriv k (phiHat Φ) u‖ = ‖iteratedFDeriv ℝ k (fg : ℝ → ℂ) u‖ := by
    rw [heq, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have h0 : ‖iteratedDeriv k (phiHat Φ) u‖ ≤ C0 := by
    rw [hnorm]
    have := hb0 u
    simpa using this
  have hA : |u| ^ A * ‖iteratedDeriv k (phiHat Φ) u‖ ≤ CA := by
    rw [hnorm]
    have := hbA u
    simpa [Real.norm_eq_abs] using this
  have hden : 0 < (1 + |u|) ^ A := by positivity
  rw [le_div_iff₀ hden]
  have hpow : (1 + |u|) ^ A ≤ (2 : ℝ) ^ A * (1 + |u| ^ A) := by
    by_cases hu : |u| ≤ 1
    · have h1 : (1 + |u|) ^ A ≤ (2 : ℝ) ^ A :=
        pow_le_pow_left₀ (by positivity) (by linarith) A
      have h2 : (1 : ℝ) ≤ 1 + |u| ^ A := le_add_of_nonneg_right (by positivity)
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) A]
    · push Not at hu
      have h1 : 1 + |u| ≤ 2 * |u| := by linarith
      have h2 : (1 + |u|) ^ A ≤ (2 * |u|) ^ A := pow_le_pow_left₀ (by positivity) h1 A
      rw [mul_pow] at h2
      have h3 : (2 : ℝ) ^ A * |u| ^ A ≤ (2 : ℝ) ^ A * (1 + |u| ^ A) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
      exact h2.trans h3
  have hsum : (1 + |u| ^ A) * ‖iteratedDeriv k (phiHat Φ) u‖ ≤ C0 + CA := by
    rw [add_mul, one_mul]
    linarith
  have hnonneg : 0 ≤ ‖iteratedDeriv k (phiHat Φ) u‖ := norm_nonneg _
  calc ‖iteratedDeriv k (phiHat Φ) u‖ * (1 + |u|) ^ A
      = (1 + |u|) ^ A * ‖iteratedDeriv k (phiHat Φ) u‖ := mul_comm _ _
    _ ≤ ((2 : ℝ) ^ A * (1 + |u| ^ A)) * ‖iteratedDeriv k (phiHat Φ) u‖ :=
        mul_le_mul_of_nonneg_right hpow hnonneg
    _ = (2 : ℝ) ^ A * ((1 + |u| ^ A) * ‖iteratedDeriv k (phiHat Φ) u‖) := by ring
    _ ≤ (2 : ℝ) ^ A * (C0 + CA) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (2 : ℝ) ^ A * (C0 + CA) + 1 := by linarith

lemma phiHat_deriv_decay {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, ‖deriv (phiHat Φ) u‖ ≤ C / (1 + |u|) ^ A := by
  obtain ⟨C, hC, hb⟩ := phiHat_iteratedDeriv_decay hΦ hsupp 1 A
  refine ⟨C, hC, fun u => ?_⟩
  simpa [iteratedDeriv_one] using hb u

lemma phiHat_deriv2_decay {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, ‖deriv (deriv (phiHat Φ)) u‖ ≤ C / (1 + |u|) ^ A := by
  obtain ⟨C, hC, hb⟩ := phiHat_iteratedDeriv_decay hΦ hsupp 2 A
  refine ⟨C, hC, fun u => ?_⟩
  have h2 : iteratedDeriv 2 (phiHat Φ) u = deriv (deriv (phiHat Φ)) u := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  simpa [h2] using hb u

lemma phiHat_lip {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t t' : ℝ, |t' - t| ≤ 1 →
      ‖phiHat Φ t' - phiHat Φ t‖ ≤ C * |t' - t| / (1 + |t|) ^ A := by
  obtain ⟨C1, hC1, hb⟩ := phiHat_deriv_decay hΦ hsupp A
  refine ⟨(2 : ℝ) ^ A * C1, by positivity, fun t t' hdt => ?_⟩
  have hdiff : ∀ x ∈ Set.Icc (min t t') (max t t'), DifferentiableAt ℝ (phiHat Φ) x :=
    fun x _ => (phiHat_contDiff hΦ hsupp 1).differentiable (by norm_num) x
  have hbound : ∀ x ∈ Set.Icc (min t t') (max t t'),
      ‖deriv (phiHat Φ) x‖ ≤ (2 : ℝ) ^ A * C1 / (1 + |t|) ^ A := by
    intro x hx
    have hxt : |x - t| ≤ 1 := by
      rw [abs_le] at hdt ⊢
      rcases le_total t t' with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at hx; constructor <;> linarith [hx.1, hx.2]
      · rw [min_eq_right hle, max_eq_left hle] at hx; constructor <;> linarith [hx.1, hx.2]
    have htri : |t| ≤ |x| + |x - t| := by
      have hteq : t = x - (x - t) := by ring
      conv_lhs => rw [hteq]
      exact abs_sub x (x - t)
    have h12 : 1 + |t| ≤ 2 * (1 + |x|) := by linarith [abs_nonneg x]
    have hpow : (1 + |t|) ^ A ≤ (2 : ℝ) ^ A * (1 + |x|) ^ A := by
      calc (1 + |t|) ^ A ≤ (2 * (1 + |x|)) ^ A := pow_le_pow_left₀ (by positivity) h12 A
        _ = (2 : ℝ) ^ A * (1 + |x|) ^ A := mul_pow _ _ _
    calc ‖deriv (phiHat Φ) x‖ ≤ C1 / (1 + |x|) ^ A := hb x
      _ ≤ (2 : ℝ) ^ A * C1 / (1 + |t|) ^ A := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [hpow]
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := phiHat Φ)
    (fun x hx => hdiff x hx) hbound (convex_Icc _ _)
    (show t ∈ Set.Icc (min t t') (max t t') from ⟨min_le_left _ _, le_max_left _ _⟩)
    (show t' ∈ Set.Icc (min t t') (max t t') from ⟨min_le_right _ _, le_max_right _ _⟩)
  rw [Real.norm_eq_abs] at hmv
  calc ‖phiHat Φ t' - phiHat Φ t‖
      ≤ (2 : ℝ) ^ A * C1 / (1 + |t|) ^ A * |t' - t| := hmv
    _ = (2 : ℝ) ^ A * C1 * |t' - t| / (1 + |t|) ^ A := by ring

lemma phiHat_integral_zero {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0) :
    (∫ u : ℝ, phiHat Φ u) = 0 := by
  let g : 𝓢(ℝ, ℂ) := (phi_hasCompactSupport hsupp).toSchwartzMap (phi_contDiff_complex hΦ)
  have heq : phiHat Φ = fun ξ => (𝓕 g) ξ := funext (fun ξ => (phiHat_eq_fourier hΦ hsupp ξ).symm)
  rw [heq]
  let fg : 𝓢(ℝ, ℂ) := 𝓕 g
  have hfg_int : Integrable (𝓕 (g : ℝ → ℂ)) := by
    rw [← SchwartzMap.fourier_coe g]; exact fg.integrable
  have hinv := congrFun (g.continuous.fourierInv_fourier_eq g.integrable hfg_int) 0
  have hlhs : (𝓕⁻ (𝓕 (g : ℝ → ℂ))) 0 = ∫ u : ℝ, (𝓕 g) u := by
    rw [Real.fourierInv_eq']
    simp [SchwartzMap.fourier_coe]
  rw [hlhs] at hinv
  have hg0 : g 0 = (Φ 0 : ℂ) := rfl
  rw [hinv, hg0]
  have h0not : (0 : ℝ) ∉ Set.Ioo (1 : ℝ) 2 := by intro h; linarith [h.1]
  simp [hsupp 0 h0not]

lemma inv_one_add_abs_sq_le (u : ℝ) : (1 : ℝ) / (1 + |u|) ^ 2 ≤ (1 + u ^ 2)⁻¹ := by
  rw [one_div]
  refine inv_anti₀ (by positivity) ?_
  have : (1 + |u|) ^ 2 = 1 + 2 * |u| + u ^ 2 := by
    have : |u| ^ 2 = u ^ 2 := sq_abs u
    nlinarith
  linarith [abs_nonneg u]

lemma integral_inv_one_add_abs_sq_le :
    Integrable (fun u : ℝ => (1 : ℝ) / (1 + |u|) ^ 2) ∧
    (∫ u : ℝ, (1 : ℝ) / (1 + |u|) ^ 2) ≤ Real.pi := by
  have hint : Integrable (fun u : ℝ => (1 : ℝ) / (1 + |u|) ^ 2) := by
    have hcont : Continuous (fun u : ℝ => (1 : ℝ) / (1 + |u|) ^ 2) :=
      continuous_const.div ((continuous_const.add continuous_abs).pow 2)
        (fun u => pow_ne_zero 2 (show (1 : ℝ) + |u| ≠ 0 by positivity))
    refine integrable_inv_one_add_sq.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall (fun u => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_one_add_abs_sq_le u
  refine ⟨hint, ?_⟩
  calc (∫ u : ℝ, (1 : ℝ) / (1 + |u|) ^ 2)
      ≤ ∫ u : ℝ, (1 + u ^ 2)⁻¹ := integral_mono hint integrable_inv_one_add_sq inv_one_add_abs_sq_le
    _ = Real.pi := integral_univ_inv_one_add_sq

/-- Second-order trapezoid error bound on `[c, c + 1]` via FTC. -/
lemma trapezoid_unit_bound {f f1 f2 : ℝ → ℂ} {c : ℝ}
    (hf1 : ∀ t ∈ Set.uIcc c (c + 1), HasDerivAt f (f1 t) t)
    (hf2 : ∀ t ∈ Set.uIcc c (c + 1), HasDerivAt f1 (f2 t) t)
    (hf2c : ContinuousOn f2 (Set.uIcc c (c + 1))) :
    ‖(f c + f (c + 1)) / 2 - ∫ t in c..(c + 1), f t‖ ≤
      (1 / 8 : ℝ) * ∫ t in c..(c + 1), ‖f2 t‖ := by
  let B : ℝ → ℂ := fun t => (((t - c) * (c + 1 - t) : ℝ) : ℂ)
  let B' : ℝ → ℂ := fun t => ((2 * c + 1 - 2 * t : ℝ) : ℂ)
  let G : ℝ → ℂ := fun t => (1 / 2 : ℂ) * (B t * f1 t - B' t * f t)
  have hB (t : ℝ) : HasDerivAt B (B' t) t := by
    have h1 : HasDerivAt (fun s : ℝ => (s - c) * (c + 1 - s)) (2 * c + 1 - 2 * t) t := by
      have ha : HasDerivAt (fun s : ℝ => s - c) 1 t := (hasDerivAt_id t).sub_const c
      have hb : HasDerivAt (fun s : ℝ => c + 1 - s) (-1) t := by
        have h := (hasDerivAt_const t (c + 1)).sub (hasDerivAt_id t)
        have hf : (fun s : ℝ => c + 1 - s) = (fun x => c + 1) - id := rfl
        rw [hf]; simpa using h
      convert ha.mul hb using 1
      ring
    exact h1.ofReal_comp
  have hB' (t : ℝ) : HasDerivAt B' (-2 : ℂ) t := by
    have h1 : HasDerivAt (fun s : ℝ => 2 * c + 1 - 2 * s) (-2) t := by
      have ha : HasDerivAt (fun _ : ℝ => 2 * c + 1) 0 t := hasDerivAt_const t (2 * c + 1)
      have hb : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have h := ha.sub hb
      have hf : (fun s : ℝ => 2 * c + 1 - 2 * s) = (fun _ => 2 * c + 1) - (fun s => 2 * s) := rfl
      rw [hf]; simpa using h
    have h2 : HasDerivAt B' (((-2 : ℝ) : ℂ)) t := h1.ofReal_comp
    simpa using h2
  have hG : ∀ t ∈ Set.uIcc c (c + 1),
      HasDerivAt G ((1 / 2 : ℂ) * B t * f2 t + f t) t := by
    intro t ht
    have h1 := ((hB t).mul (hf2 t ht)).sub ((hB' t).mul (hf1 t ht))
    have h2 := h1.const_mul (1 / 2 : ℂ)
    convert h2 using 1
    ring
  have hfc : ContinuousOn f (Set.uIcc c (c + 1)) :=
    fun t ht => (hf1 t ht).continuousAt.continuousWithinAt
  have hBc : ContinuousOn B (Set.uIcc c (c + 1)) := by
    have : Continuous B := by unfold B; fun_prop
    exact this.continuousOn
  have hint_f : IntervalIntegrable f volume c (c + 1) := hfc.intervalIntegrable
  have hint_r : IntervalIntegrable (fun t => (1 / 2 : ℂ) * B t * f2 t) volume c (c + 1) :=
    ((continuousOn_const.mul hBc).mul hf2c).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hint_r.add hint_f)
  rw [intervalIntegral.integral_add hint_r hint_f] at hftc
  have hGend : G (c + 1) - G c = (f c + f (c + 1)) / 2 := by
    unfold G B B'
    have h1 : (2 * c + 1 - 2 * (c + 1) : ℝ) = -1 := by ring
    have h2 : (2 * c + 1 - 2 * c : ℝ) = 1 := by ring
    have h3 : ((c + 1 - c) * (c + 1 - (c + 1)) : ℝ) = 0 := by ring
    have h4 : ((c - c) * (c + 1 - c) : ℝ) = 0 := by ring
    rw [h1, h2, h3, h4]
    push_cast
    ring
  rw [hGend] at hftc
  have hdiff : (f c + f (c + 1)) / 2 - ∫ t in c..(c + 1), f t =
      ∫ t in c..(c + 1), (1 / 2 : ℂ) * B t * f2 t := by
    linear_combination -hftc
  rw [hdiff]
  have hle : c ≤ c + 1 := by linarith
  calc ‖∫ t in c..(c + 1), (1 / 2 : ℂ) * B t * f2 t‖
      ≤ ∫ t in c..(c + 1), ‖(1 / 2 : ℂ) * B t * f2 t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hle
    _ ≤ ∫ t in c..(c + 1), (1 / 8 : ℝ) * ‖f2 t‖ := by
        refine intervalIntegral.integral_mono_on hle hint_r.norm
          (hf2c.norm.intervalIntegrable.const_mul _) (fun t ht => ?_)
        rw [norm_mul, norm_mul]
        have hn1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        have hBnn : 0 ≤ (t - c) * (c + 1 - t) := mul_nonneg (by linarith [ht.1]) (by linarith [ht.2])
        have hBle : (t - c) * (c + 1 - t) ≤ 1 / 4 := by
          nlinarith [sq_nonneg (t - c - 1 / 2)]
        have hnB : ‖B t‖ = (t - c) * (c + 1 - t) := by
          unfold B
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hBnn]
        rw [hn1, hnB]
        have hf2nn : 0 ≤ ‖f2 t‖ := norm_nonneg _
        nlinarith
    _ = (1 / 8 : ℝ) * ∫ t in c..(c + 1), ‖f2 t‖ := intervalIntegral.integral_const_mul _ _

/-- Second-order Euler-Maclaurin bound on `Icc 1 M` for `M ≥ 1`. -/
lemma trapezoid_Icc_bound {f f1 f2 : ℝ → ℂ} {M : ℕ} (hM : 1 ≤ M)
    (hf1 : ∀ t, (1 : ℝ) ≤ t → HasDerivAt f (f1 t) t)
    (hf2 : ∀ t, (1 : ℝ) ≤ t → HasDerivAt f1 (f2 t) t)
    (hf2c : ContinuousOn f2 (Set.Ici (1 : ℝ))) :
    ‖(∑ n ∈ Finset.Icc 1 M, f n) - ∫ t in (1 : ℝ)..(M : ℝ), f t‖ ≤
      ‖f 1‖ / 2 + ‖f M‖ / 2 + (1 / 8 : ℝ) * ∫ t in (1 : ℝ)..(M : ℝ), ‖f2 t‖ := by
  have hfc : ContinuousOn f (Set.Ici (1 : ℝ)) :=
    fun t ht => (hf1 t ht).continuousAt.continuousWithinAt
  -- Induct on M ≥ 1
  have hmain : ∀ m : ℕ, 1 ≤ m →
      ‖(∑ n ∈ Finset.Icc 1 m, f n) - f 1 / 2 - f m / 2 - ∫ t in (1 : ℝ)..(m : ℝ), f t‖ ≤
        (1 / 8 : ℝ) * ∫ t in (1 : ℝ)..(m : ℝ), ‖f2 t‖ := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk
        simp only [zero_add, Nat.cast_one, Finset.Icc_self, Finset.sum_singleton,
          intervalIntegral.integral_same, mul_zero]
        have : f 1 - f 1 / 2 - f 1 / 2 - 0 = 0 := by ring
        rw [this, norm_zero]
      · have hk1 : 1 ≤ k := by omega
        have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have hstep := trapezoid_unit_bound (c := (k : ℝ))
          (fun t ht => hf1 t (by
            rw [Set.uIcc_of_le (by linarith)] at ht; linarith [ht.1]))
          (fun t ht => hf2 t (by
            rw [Set.uIcc_of_le (by linarith)] at ht; linarith [ht.1]))
          (hf2c.mono (fun t ht => by
            rw [Set.uIcc_of_le (by linarith)] at ht; exact le_trans hkR ht.1))
        have hsum_succ : (∑ n ∈ Finset.Icc 1 (k + 1), f (n : ℝ)) =
            (∑ n ∈ Finset.Icc 1 k, f (n : ℝ)) + f ((k + 1 : ℕ) : ℝ) :=
          Finset.sum_Icc_succ_top (f := fun n : ℕ => f (n : ℝ)) (by omega)
        have hint_split : (∫ t in (1 : ℝ)..((k + 1 : ℕ) : ℝ), f t) =
            (∫ t in (1 : ℝ)..(k : ℝ), f t) + ∫ t in (k : ℝ)..((k : ℝ) + 1), f t := by
          push_cast
          refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
          · exact (hfc.mono (fun t ht => by rw [Set.uIcc_of_le hkR] at ht; exact ht.1)).intervalIntegrable
          · exact (hfc.mono (fun t ht => by
              rw [Set.uIcc_of_le (by linarith)] at ht; exact hkR.trans ht.1)).intervalIntegrable
        have hint2_split : (∫ t in (1 : ℝ)..((k + 1 : ℕ) : ℝ), ‖f2 t‖) =
            (∫ t in (1 : ℝ)..(k : ℝ), ‖f2 t‖) + ∫ t in (k : ℝ)..((k : ℝ) + 1), ‖f2 t‖ := by
          push_cast
          refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
          · exact (hf2c.norm.mono (fun t ht => by rw [Set.uIcc_of_le hkR] at ht; exact ht.1)).intervalIntegrable
          · exact (hf2c.norm.mono (fun t ht => by
              rw [Set.uIcc_of_le (by linarith)] at ht; exact hkR.trans ht.1)).intervalIntegrable
        have halg : (∑ n ∈ Finset.Icc 1 (k + 1), f n) - f 1 / 2 - f ((k + 1 : ℕ) : ℝ) / 2 -
            ∫ t in (1 : ℝ)..((k + 1 : ℕ) : ℝ), f t =
            ((∑ n ∈ Finset.Icc 1 k, f n) - f 1 / 2 - f (k : ℝ) / 2 -
              ∫ t in (1 : ℝ)..(k : ℝ), f t) +
            ((f (k : ℝ) + f ((k : ℝ) + 1)) / 2 - ∫ t in (k : ℝ)..((k : ℝ) + 1), f t) := by
          rw [hsum_succ, hint_split]
          push_cast
          ring
        rw [halg, hint2_split]
        calc ‖((∑ n ∈ Finset.Icc 1 k, f n) - f 1 / 2 - f (k : ℝ) / 2 -
                ∫ t in (1 : ℝ)..(k : ℝ), f t) +
              ((f (k : ℝ) + f ((k : ℝ) + 1)) / 2 - ∫ t in (k : ℝ)..((k : ℝ) + 1), f t)‖
            ≤ ‖(∑ n ∈ Finset.Icc 1 k, f n) - f 1 / 2 - f (k : ℝ) / 2 -
                ∫ t in (1 : ℝ)..(k : ℝ), f t‖ +
              ‖(f (k : ℝ) + f ((k : ℝ) + 1)) / 2 - ∫ t in (k : ℝ)..((k : ℝ) + 1), f t‖ :=
              norm_add_le _ _
          _ ≤ (1 / 8 : ℝ) * (∫ t in (1 : ℝ)..(k : ℝ), ‖f2 t‖) +
              (1 / 8 : ℝ) * (∫ t in (k : ℝ)..((k : ℝ) + 1), ‖f2 t‖) := add_le_add (ih hk1) hstep
          _ = (1 / 8 : ℝ) * ((∫ t in (1 : ℝ)..(k : ℝ), ‖f2 t‖) +
              ∫ t in (k : ℝ)..((k : ℝ) + 1), ‖f2 t‖) := by ring
  have hM' := hmain M hM
  have halg : (∑ n ∈ Finset.Icc 1 M, f n) - ∫ t in (1 : ℝ)..(M : ℝ), f t =
      ((∑ n ∈ Finset.Icc 1 M, f n) - f 1 / 2 - f (M : ℝ) / 2 - ∫ t in (1 : ℝ)..(M : ℝ), f t) +
      (f 1 / 2 + f (M : ℝ) / 2) := by ring
  rw [halg]
  calc ‖((∑ n ∈ Finset.Icc 1 M, f n) - f 1 / 2 - f (M : ℝ) / 2 - ∫ t in (1 : ℝ)..(M : ℝ), f t) +
        (f 1 / 2 + f (M : ℝ) / 2)‖
      ≤ ‖(∑ n ∈ Finset.Icc 1 M, f n) - f 1 / 2 - f (M : ℝ) / 2 - ∫ t in (1 : ℝ)..(M : ℝ), f t‖ +
        ‖f 1 / 2 + f (M : ℝ) / 2‖ := norm_add_le _ _
    _ ≤ (1 / 8 : ℝ) * (∫ t in (1 : ℝ)..(M : ℝ), ‖f2 t‖) + (‖f 1 / 2‖ + ‖f (M : ℝ) / 2‖) := by
        exact add_le_add hM' (norm_add_le _ _)
    _ = ‖f 1‖ / 2 + ‖f (M : ℝ)‖ / 2 + (1 / 8 : ℝ) * ∫ t in (1 : ℝ)..(M : ℝ), ‖f2 t‖ := by
        rw [norm_div, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]; ring

end
end Conjectures.TriangleLogSaving.F05cV2
