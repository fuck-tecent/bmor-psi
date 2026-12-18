import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.TriangleLogSaving.SF4V2.Arith

namespace Conjectures.TriangleLogSaving.SF4V2

open Finset Real MeasureTheory
open scoped FourierTransform SchwartzMap ContDiff

noncomputable section

private lemma sf4_phi_hasCompactSupport {Φ : ℝ → ℝ}
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0) :
    HasCompactSupport (fun t : ℝ => (Φ t : ℂ)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 : ℝ)) (b := 2)) ?_
  intro t ht
  by_contra hnot
  have hnotoo : t ∉ Set.Ioo (1 : ℝ) 2 := fun h => hnot ⟨h.1.le, h.2.le⟩
  exact ht (by simp [hsupp t hnotoo])

private lemma sf4_phi_contDiff_complex {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ) :
    ContDiff ℝ ∞ (fun t : ℝ => (Φ t : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_infty.mpr hΦ)

lemma sf4F_eq_fourier {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0) (ξ : ℝ) :
    let g : 𝓢(ℝ, ℂ) := (sf4_phi_hasCompactSupport hsupp).toSchwartzMap (sf4_phi_contDiff_complex hΦ)
    (𝓕 g) ξ = sf4F Φ ξ := by
  intro g
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
  dsimp only
  have hi : inner ℝ t ξ = t * ξ := by simp [inner, mul_comm]
  rw [hi, smul_eq_mul, mul_comm]
  unfold sf4E
  change (Φ t : ℂ) * Complex.exp (↑(-2 * Real.pi * (t * ξ)) * Complex.I) =
    (Φ t : ℂ) * Complex.exp (Complex.I * ((-2 * Real.pi * t * ξ : ℝ) : ℂ))
  congr 2; push_cast; ring

lemma sf4F_contDiff {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0) (n : ℕ) :
    ContDiff ℝ n (sf4F Φ) := by
  let g : 𝓢(ℝ, ℂ) := (sf4_phi_hasCompactSupport hsupp).toSchwartzMap (sf4_phi_contDiff_complex hΦ)
  have heq : sf4F Φ = fun ξ => (𝓕 g) ξ := funext (fun ξ => (sf4F_eq_fourier hΦ hsupp ξ).symm)
  rw [heq]; exact (𝓕 g).smooth n

lemma sf4F_continuous {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0) :
    Continuous (sf4F Φ) :=
  (sf4F_contDiff hΦ hsupp 0).continuous

lemma sf4F_iteratedDeriv_decay {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0) (k A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, ‖iteratedDeriv k (sf4F Φ) u‖ ≤ C / (1 + |u|) ^ A := by
  let g : 𝓢(ℝ, ℂ) := (sf4_phi_hasCompactSupport hsupp).toSchwartzMap (sf4_phi_contDiff_complex hΦ)
  let fg : 𝓢(ℝ, ℂ) := 𝓕 g
  have heq : sf4F Φ = (fg : ℝ → ℂ) := funext (fun ξ => (sf4F_eq_fourier hΦ hsupp ξ).symm)
  obtain ⟨C0, hC0, hb0⟩ := fg.decay 0 k
  obtain ⟨CA, hCA, hbA⟩ := fg.decay A k
  refine ⟨(2 : ℝ) ^ A * (C0 + CA) + 1, by positivity, fun u => ?_⟩
  have hnorm : ‖iteratedDeriv k (sf4F Φ) u‖ = ‖iteratedFDeriv ℝ k (fg : ℝ → ℂ) u‖ := by
    rw [heq, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have h0 : ‖iteratedDeriv k (sf4F Φ) u‖ ≤ C0 := by
    rw [hnorm]; simpa using hb0 u
  have hA : |u| ^ A * ‖iteratedDeriv k (sf4F Φ) u‖ ≤ CA := by
    rw [hnorm]; simpa [Real.norm_eq_abs] using hbA u
  rw [le_div_iff₀ (by positivity)]
  have hpow : (1 + |u|) ^ A ≤ (2 : ℝ) ^ A * (1 + |u| ^ A) := by
    by_cases hu : |u| ≤ 1
    · have h1 : (1 + |u|) ^ A ≤ (2 : ℝ) ^ A := pow_le_pow_left₀ (by positivity) (by linarith) A
      have h2 : (1 : ℝ) ≤ 1 + |u| ^ A := le_add_of_nonneg_right (by positivity)
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) A]
    · push Not at hu
      have h1 : (1 + |u|) ^ A ≤ (2 * |u|) ^ A := pow_le_pow_left₀ (by positivity) (by linarith) A
      rw [mul_pow] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hsum : (1 + |u| ^ A) * ‖iteratedDeriv k (sf4F Φ) u‖ ≤ C0 + CA := by
    rw [add_mul, one_mul]; linarith
  calc ‖iteratedDeriv k (sf4F Φ) u‖ * (1 + |u|) ^ A
      = (1 + |u|) ^ A * ‖iteratedDeriv k (sf4F Φ) u‖ := mul_comm _ _
    _ ≤ ((2 : ℝ) ^ A * (1 + |u| ^ A)) * ‖iteratedDeriv k (sf4F Φ) u‖ :=
        mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = (2 : ℝ) ^ A * ((1 + |u| ^ A) * ‖iteratedDeriv k (sf4F Φ) u‖) := by ring
    _ ≤ (2 : ℝ) ^ A * (C0 + CA) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (2 : ℝ) ^ A * (C0 + CA) + 1 := by linarith

lemma sf4F_decay {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, ‖sf4F Φ u‖ ≤ C / (1 + |u|) ^ A := by
  obtain ⟨C, hC, hb⟩ := sf4F_iteratedDeriv_decay hΦ hsupp 0 A
  exact ⟨C, hC, fun u => by simpa [iteratedDeriv_zero] using hb u⟩

lemma sf4F_deriv_decay {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, ‖deriv (sf4F Φ) u‖ ≤ C / (1 + |u|) ^ A := by
  obtain ⟨C, hC, hb⟩ := sf4F_iteratedDeriv_decay hΦ hsupp 1 A
  exact ⟨C, hC, fun u => by simpa [iteratedDeriv_one] using hb u⟩

lemma sf4F_integral_zero {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0) :
    (∫ u : ℝ, sf4F Φ u) = 0 := by
  let g : 𝓢(ℝ, ℂ) := (sf4_phi_hasCompactSupport hsupp).toSchwartzMap (sf4_phi_contDiff_complex hΦ)
  have heq : sf4F Φ = fun ξ => (𝓕 g) ξ := funext (fun ξ => (sf4F_eq_fourier hΦ hsupp ξ).symm)
  rw [heq]
  let fg : 𝓢(ℝ, ℂ) := 𝓕 g
  have hfg_int : Integrable (𝓕 (g : ℝ → ℂ)) := by
    rw [← SchwartzMap.fourier_coe g]; exact fg.integrable
  have hinv := congrFun (g.continuous.fourierInv_fourier_eq g.integrable hfg_int) 0
  have hlhs : (𝓕⁻ (𝓕 (g : ℝ → ℂ))) 0 = ∫ u : ℝ, (𝓕 g) u := by
    rw [Real.fourierInv_eq']; simp [SchwartzMap.fourier_coe]
  rw [hlhs] at hinv
  have hg0 : g 0 = (Φ 0 : ℂ) := rfl
  rw [hinv, hg0]
  have h0not : (0 : ℝ) ∉ Set.Ioo (1 : ℝ) 2 := fun h => by linarith [h.1]
  simp [hsupp 0 h0not]

lemma sf4_inv_one_add_abs_sq_le (u : ℝ) : (1 : ℝ) / (1 + |u|) ^ 2 ≤ (1 + u ^ 2)⁻¹ := by
  rw [one_div]
  refine inv_anti₀ (by positivity) ?_
  have : (1 + |u|) ^ 2 = 1 + 2 * |u| + u ^ 2 := by
    have : |u| ^ 2 = u ^ 2 := sq_abs u
    nlinarith
  linarith [abs_nonneg u]

lemma sf4_integral_inv_one_add_abs_pow {m : ℕ} (hm : 2 ≤ m) :
    Integrable (fun u : ℝ => (1 : ℝ) / (1 + |u|) ^ m) ∧
    (∫ u : ℝ, (1 : ℝ) / (1 + |u|) ^ m) ≤ Real.pi := by
  have hle : ∀ u : ℝ, (1 : ℝ) / (1 + |u|) ^ m ≤ (1 + u ^ 2)⁻¹ := fun u =>
    (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_right₀ (by linarith [abs_nonneg u]) hm)).trans (sf4_inv_one_add_abs_sq_le u)
  have hint : Integrable (fun u : ℝ => (1 : ℝ) / (1 + |u|) ^ m) := by
    have hcont : Continuous (fun u : ℝ => (1 : ℝ) / (1 + |u|) ^ m) :=
      continuous_const.div ((continuous_const.add continuous_abs).pow m)
        (fun u => pow_ne_zero m (by positivity))
    refine integrable_inv_one_add_sq.mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun u => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hle u
  refine ⟨hint, (integral_mono hint integrable_inv_one_add_sq hle).trans_eq integral_univ_inv_one_add_sq⟩

/-- Elementary sum bound: `∑' n : ℤ, 1 / (1 + |a - s * n|)^2` is summable and bounded. -/
lemma sf4_summable_int_inv_pow {x s : ℝ} (hs : 0 < s) {m : ℕ} (hm : 2 ≤ m) :
    Summable (fun n : ℤ => (1 : ℝ) / (1 + |x - s * (n : ℝ)|) ^ m) := by
  have h2 : Summable (fun n : ℤ => (1 : ℝ) / (1 + |x - s * (n : ℝ)|) ^ 2) := by
    have hbase : Summable (fun n : ℤ => |(n : ℝ)| ^ (-(2 : ℝ))) :=
      Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2)
    have hconst : Summable (fun n : ℤ => (4 / s ^ 2) * |(n : ℝ)| ^ (-(2 : ℝ))) :=
      hbase.mul_left (4 / s ^ 2)
    let B : ℤ := ⌈2 * |x| / s⌉ + 2
    have hfin : Summable (fun n : ℤ => if |n| ≤ B then (1 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := Finset.Icc (-B) B) (fun n hn => by
        have hnot : ¬ |n| ≤ B := fun hle => hn (Finset.mem_Icc.mpr ⟨by linarith [(abs_le.mp hle).1], (abs_le.mp hle).2⟩)
        exact ite_eq_right hnot)
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (hfin.add hconst)
    by_cases hle : |n| ≤ B
    · rw [ite_eq_left hle]
      have h1 : (1 : ℝ) / (1 + |x - s * (n : ℝ)|) ^ 2 ≤ 1 :=
        div_le_one_of_le₀ (one_le_pow₀ (by linarith [abs_nonneg (x - s * (n : ℝ))])) (by positivity)
      linarith [show 0 ≤ (4 / s ^ 2) * |(n : ℝ)| ^ (-(2 : ℝ)) by positivity]
    · rw [ite_eq_right hle, zero_add]
      have hgt : B < |n| := lt_of_not_ge hle
      have hB : 2 * |x| / s + 2 ≤ (B : ℝ) := by
        unfold B; push_cast; linarith [Int.le_ceil (2 * |x| / s)]
      have hnR : (B : ℝ) < |(n : ℝ)| := by
        have : (B : ℝ) < ((|n| : ℤ) : ℝ) := by exact_mod_cast hgt
        simpa [Int.cast_abs] using this
      have hn0 : 0 < |(n : ℝ)| := by linarith [show 0 ≤ 2 * |x| / s by positivity]
      have hx_le : |x| ≤ s * |(n : ℝ)| / 2 := by
        have h1 : 2 * |x| / s ≤ |(n : ℝ)| := by linarith
        have h2 := (div_le_iff₀ hs).mp h1
        linarith
      have htri : s * |(n : ℝ)| / 2 ≤ |x - s * (n : ℝ)| := by
        have h1 : |s * (n : ℝ)| - |x| ≤ |s * (n : ℝ) - x| := abs_sub_abs_le_abs_sub _ _
        rw [abs_sub_comm, abs_mul, abs_of_pos hs] at h1
        linarith
      have hsq : (s * |(n : ℝ)| / 2) ^ 2 ≤ (1 + |x - s * (n : ℝ)|) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have hrw : (4 / s ^ 2) * |(n : ℝ)| ^ (-(2 : ℝ)) = 1 / (s * |(n : ℝ)| / 2) ^ 2 := by
        rw [Real.rpow_neg (abs_nonneg _), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp [hs.ne', hn0.ne']; ring
      rw [hrw]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) hsq
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) h2
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (pow_le_pow_right₀ (by linarith [abs_nonneg (x - s * (n : ℝ))]) hm)

/-- Summability of `‖(sf4V a (q+1) - sf4M a) * sf4K Φ a h Y y (q+1)‖` (conjunct 1 of `SF4V2`). -/
lemma sf4K_weighted_summable {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0)
    {a : ℕ} (ha : 1 ≤ a) {h Y y : ℝ} (hh : 0 < h) (hy : y ∈ Set.Icc (1 : ℝ) (3 / 2)) :
    Summable (fun q : ℕ =>
      ‖((sf4V a (q + 1) - sf4M a : ℝ) : ℂ) * sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)‖) := by
  obtain ⟨C5, hC5, hb5⟩ := sf4F_decay hΦ hsupp 5
  have hHpos : 0 < sf4H a h y := by
    unfold sf4H
    have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    have hy0 : 0 < y := by linarith [hy.1]
    positivity
  have hsum_int : Summable (fun q : ℕ => (1 : ℝ) / (1 + |((a : ℝ) * Y / y) / sf4H a h y -
      (1 / sf4H a h y) * ((q + 1 : ℕ) : ℝ)|) ^ 2) := by
    let x0 : ℝ := ((a : ℝ) * Y / y) / sf4H a h y
    let s0 : ℝ := 1 / sf4H a h y
    have hs0 : 0 < s0 := div_pos zero_lt_one hHpos
    have hz := sf4_summable_int_inv_pow (x := x0) (s := s0) hs0 (m := 2) le_rfl
    have hinj : Function.Injective (fun q : ℕ => ((q + 1 : ℕ) : ℤ)) := fun _ _ h => by
      have : _ + 1 = _ + 1 := Int.ofNat.inj h; omega
    exact (hz.comp_injective hinj).congr (fun q => by simp [x0, s0])
  let M : ℝ := 1 + |sf4M a| + 2 * sf4H a h y ^ 2 + 2 * ((a : ℝ) * Y / y) ^ 2
  have hMpos : 0 < M := by unfold M; positivity
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_)
    (hsum_int.mul_left (C5 * (4 * M)))
  have harg : (((a : ℝ) * Y / y - ((q + 1 : ℕ) : ℝ)) / sf4H a h y) =
      ((a : ℝ) * Y / y) / sf4H a h y - (1 / sf4H a h y) * ((q + 1 : ℕ) : ℝ) := by ring
  let u : ℝ := (((a : ℝ) * Y / y - ((q + 1 : ℕ) : ℝ)) / sf4H a h y)
  have hq_le : (((q + 1 : ℕ) : ℝ)) ^ 2 ≤ 2 * ((a : ℝ) * Y / y) ^ 2 + 2 * sf4H a h y ^ 2 * |u| ^ 2 := by
    have h1 : (((q + 1 : ℕ) : ℝ)) = (a : ℝ) * Y / y - sf4H a h y * u := by
      unfold u; field_simp [hHpos.ne']; ring
    have h2 : (((q + 1 : ℕ) : ℝ)) ^ 2 ≤ 2 * ((a : ℝ) * Y / y) ^ 2 + 2 * (sf4H a h y * u) ^ 2 := by
      rw [h1]; nlinarith [sq_nonneg ((a : ℝ) * Y / y + sf4H a h y * u)]
    rw [mul_pow, ← sq_abs u] at h2
    linarith
  have hcoef : |sf4V a (q + 1) - sf4M a| ≤ M * (1 + |u|) ^ 2 := by
    have hv := sf4V_le_sq a (q + 1)
    have hv0 := sf4V_nonneg a (q + 1)
    have h1 : |sf4V a (q + 1) - sf4M a| ≤ sf4V a (q + 1) + |sf4M a| := by
      rw [abs_le]; constructor <;> linarith [neg_abs_le (sf4M a), le_abs_self (sf4M a)]
    have h2 : (1 : ℝ) + |u| ^ 2 ≤ (1 + |u|) ^ 2 := by nlinarith [abs_nonneg u]
    have h3 : 1 ≤ (1 + |u|) ^ 2 := by nlinarith [abs_nonneg u]
    have h4 : |u| ^ 2 ≤ (1 + |u|) ^ 2 := by nlinarith [abs_nonneg u]
    have hM1 : 2 * ((a : ℝ) * Y / y) ^ 2 + |sf4M a| ≤ M := by unfold M; linarith [sq_nonneg (sf4H a h y)]
    have hM2 : 2 * sf4H a h y ^ 2 ≤ M := by unfold M; linarith [abs_nonneg (sf4M a), sq_nonneg ((a : ℝ) * Y / y)]
    nlinarith [sq_nonneg (1 + |u|)]
  have hpow5 : (1 + |u|) ^ 5 = (1 + |u|) ^ 2 * (1 + |u|) ^ 2 * (1 + |u|) := by ring
  have h1u : 1 ≤ 1 + |u| := by linarith [abs_nonneg u]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  change |sf4V a (q + 1) - sf4M a| * ‖sf4F Φ u‖ ≤ _
  calc |sf4V a (q + 1) - sf4M a| * ‖sf4F Φ u‖
      ≤ (M * (1 + |u|) ^ 2) * (C5 / (1 + |u|) ^ 5) :=
        mul_le_mul hcoef (hb5 u) (norm_nonneg _) (by positivity)
    _ = C5 * M / ((1 + |u|) ^ 2 * (1 + |u|)) := by
        have hne : (1 + |u|) ≠ 0 := by positivity
        field_simp [hne]
    _ ≤ C5 * (4 * M) * (1 / (1 + |u|) ^ 2) := by
        have hden : (1 + |u|) ^ 2 ≤ (1 + |u|) ^ 2 * (1 + |u|) := by nlinarith [sq_nonneg (1 + |u|)]
        have hdiv : C5 * M / ((1 + |u|) ^ 2 * (1 + |u|)) ≤ C5 * M / (1 + |u|) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        have hnn : 0 ≤ C5 * M / (1 + |u|) ^ 2 := by positivity
        linarith [show C5 * (4 * M) * (1 / (1 + |u|) ^ 2) = 4 * (C5 * M / (1 + |u|) ^ 2) by ring]
    _ = C5 * (4 * M) * (1 / (1 + |((a : ℝ) * Y / y) / sf4H a h y -
          (1 / sf4H a h y) * ((q + 1 : ℕ) : ℝ)|) ^ 2) := by rw [← harg]

/-- Exact Poisson vanishing: if `2 * M ≤ H` then `∑' n : ℤ, sf4F Φ ((x - M * n) / H) = 0`. -/
lemma sf4F_tsum_int_eq_zero {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0)
    {H x : ℝ} (hH : 0 < H) {M : ℕ} (hM : 1 ≤ M) (h2MH : 2 * (M : ℝ) ≤ H) :
    Summable (fun n : ℤ => ‖sf4F Φ ((x - (M : ℝ) * (n : ℝ)) / H)‖) ∧
    (∑' n : ℤ, sf4F Φ ((x - (M : ℝ) * (n : ℝ)) / H)) = 0 := by
  have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hs : 0 < (M : ℝ) / H := div_pos hM0 hH
  obtain ⟨C2, hC2, hb2⟩ := sf4F_decay hΦ hsupp 2
  have hsum : Summable (fun n : ℤ => ‖sf4F Φ ((x - (M : ℝ) * (n : ℝ)) / H)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      ((sf4_summable_int_inv_pow (x := x / H) hs (m := 2) le_rfl).mul_left C2)
    have harg : (x - (M : ℝ) * (n : ℝ)) / H = x / H - ((M : ℝ) / H) * (n : ℝ) := by ring
    rw [harg]
    exact (hb2 _).trans_eq (by ring)
  refine ⟨hsum, ?_⟩
  let g_fn : ℝ → ℂ := fun t =>
    (Φ (H * t / (M : ℝ)) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((x / (M : ℝ)) : ℂ) * (t : ℂ))
  have hg_supp : HasCompactSupport g_fn := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := (0 : ℝ)) (b := 2 * (M : ℝ) / H)) ?_
    intro t ht
    by_contra hnot
    have hnotoo : H * t / (M : ℝ) ∉ Set.Ioo (1 : ℝ) 2 := by
      rintro ⟨h1, h2⟩
      apply hnot
      have ht1 : (M : ℝ) < H * t := by linarith [(lt_div_iff₀ hM0).mp h1]
      have ht2 : H * t < 2 * (M : ℝ) := (div_lt_iff₀ hM0).mp h2
      exact ⟨by nlinarith, (le_div_iff₀ hH).mpr (by linarith)⟩
    exact ht (by simp [g_fn, hsupp _ hnotoo])
  have hg_smooth : ContDiff ℝ ∞ g_fn := by
    have h1 : ContDiff ℝ ∞ (fun t : ℝ => (Φ (H * t / (M : ℝ)) : ℂ)) :=
      (sf4_phi_contDiff_complex hΦ).comp ((contDiff_const.mul contDiff_id).div_const (M : ℝ))
    have h2 : ContDiff ℝ ∞ (fun t : ℝ => Complex.exp (-2 * Real.pi * Complex.I * ((x / (M : ℝ)) : ℂ) * (t : ℂ))) := by
      have hi : ContDiff ℝ ∞ (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
      fun_prop
    exact h1.mul h2
  let g : 𝓢(ℝ, ℂ) := hg_supp.toSchwartzMap hg_smooth
  have hg_app : ∀ t : ℝ, g t = g_fn t := fun _ => rfl
  have hfg : ∀ n : ℤ, (𝓕 g) (n : ℝ) = (((M : ℝ) / H : ℝ) : ℂ) * sf4F Φ ((x + (M : ℝ) * (n : ℝ)) / H) := by
    intro n
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    let h_int : ℝ → ℂ := fun z => (Φ z : ℂ) * sf4E (-2 * Real.pi * z * ((x + (M : ℝ) * (n : ℝ)) / H))
    have hcomp := Measure.integral_comp_mul_left h_int (H / (M : ℝ))
    have habs : |(H / (M : ℝ))⁻¹| = (M : ℝ) / H := by
      rw [abs_inv, abs_of_pos (div_pos hH hM0), inv_div]
    rw [habs, Complex.real_smul] at hcomp
    refine Eq.trans ?_ hcomp
    refine integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
    dsimp only
    rw [hg_app t]
    dsimp only [g_fn, h_int, sf4E]
    have hi : inner ℝ t (n : ℝ) = t * (n : ℝ) := by simp [inner, mul_comm]
    rw [hi, smul_eq_mul, mul_comm, show H * t / (M : ℝ) = H / (M : ℝ) * t by ring,
      mul_assoc, ← Complex.exp_add]
    congr 2
    have hHC : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
    have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast hM0.ne'
    push_cast
    field_simp [hHC, hMC]
    ring
  have hpois := SchwartzMap.tsum_eq_tsum_fourier g 0
  have hlhs0 : (∑' j : ℤ, g (0 + (j : ℝ))) = 0 := by
    have hz : (fun j : ℤ => g (0 + (j : ℝ))) = fun _ => 0 := by
      ext j
      rw [hg_app]
      dsimp only [g_fn]
      rw [zero_add]
      have hnot : H * (j : ℝ) / (M : ℝ) ∉ Set.Ioo (1 : ℝ) 2 := by
        rintro ⟨h1, h2⟩
        by_cases hj : j ≤ 0
        · have hjR : (j : ℝ) ≤ 0 := by exact_mod_cast hj
          have : H * (j : ℝ) / (M : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith) hM0.le
          linarith
        · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
          have : 2 ≤ H * (j : ℝ) / (M : ℝ) := by
            rw [le_div_iff₀ hM0]; nlinarith
          linarith
      rw [hsupp _ hnot, Complex.ofReal_zero, zero_mul]
    rw [hz, tsum_zero]
  have hrhs_eq : (∑' n : ℤ, (𝓕 g) (n : ℝ)) =
      (((M : ℝ) / H : ℝ) : ℂ) * ∑' n : ℤ, sf4F Φ ((x - (M : ℝ) * (n : ℝ)) / H) := by
    have hneg : (∑' n : ℤ, sf4F Φ ((x + (M : ℝ) * (n : ℝ)) / H)) =
        ∑' n : ℤ, sf4F Φ ((x - (M : ℝ) * (n : ℝ)) / H) := by
      rw [← Equiv.tsum_eq (Equiv.neg ℤ)]
      refine tsum_congr (fun n => ?_)
      simp [sub_eq_add_neg]
    rw [← hneg, ← tsum_mul_left]
    refine tsum_congr (fun n => hfg n)
  have h0 : (((M : ℝ) / H : ℝ) : ℂ) * ∑' n : ℤ, sf4F Φ ((x - (M : ℝ) * (n : ℝ)) / H) = 0 := by
    rw [← hrhs_eq]
    have hpois' : (∑' j : ℤ, g (0 + (j : ℝ))) = ∑' n : ℤ, (𝓕 g) (n : ℝ) := by
      simpa only [AddCircle.coe_zero, fourier_eval_zero, mul_one] using hpois
    rw [← hpois', hlhs0]
  have hcoef_ne : (((M : ℝ) / H : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  exact (mul_eq_zero.mp h0).resolve_left hcoef_ne

/-- Rapid-decay tail bound for `n ≤ 0` terms: `∑' n : ℕ, ‖sf4F Φ ((x + M * n) / H)‖ ≤ C * (H / x)^10`. -/
lemma sf4F_nonpos_tail_bound {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x H : ℝ) (M : ℕ), 0 < H → 1 ≤ M → 2 * H ≤ x →
      Summable (fun n : ℕ => ‖sf4F Φ ((x + (M : ℝ) * (n : ℝ)) / H)‖) ∧
      (∑' n : ℕ, ‖sf4F Φ ((x + (M : ℝ) * (n : ℝ)) / H)‖) ≤ C * (1 + H / (M : ℝ)) * (H / x) ^ 12 := by
  obtain ⟨C14, hC14, hb14⟩ := sf4F_decay hΦ hsupp 14
  refine ⟨4 * C14, by positivity, ?_⟩
  intro x H M hH hM hx2H
  have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hx0 : 0 < x := by linarith
  have hsum_step : Summable (fun n : ℕ => (1 : ℝ) / (1 + ((M : ℝ) / H) * (n : ℝ)) ^ 2) := by
    have hz := sf4_summable_int_inv_pow (x := 0) (div_pos hM0 hH) (m := 2) le_rfl
    have hnat := hz.comp_injective (show Function.Injective (fun n : ℕ => (n : ℤ)) from Nat.cast_injective)
    refine hnat.congr (fun n => ?_)
    simp only [Function.comp_apply, Int.cast_natCast, zero_sub, abs_neg]
    rw [abs_of_nonneg (by positivity)]
  have hterm : ∀ n : ℕ, ‖sf4F Φ ((x + (M : ℝ) * (n : ℝ)) / H)‖ ≤
      C14 * (H / x) ^ 12 * (1 / (1 + ((M : ℝ) / H) * (n : ℝ)) ^ 2) := by
    intro n
    have harg_nn : 0 ≤ (x + (M : ℝ) * (n : ℝ)) / H := by positivity
    have hge_x : x / H ≤ 1 + |(x + (M : ℝ) * (n : ℝ)) / H| := by
      rw [abs_of_nonneg harg_nn]
      have : x / H ≤ (x + (M : ℝ) * (n : ℝ)) / H := div_le_div_of_nonneg_right (by linarith [show 0 ≤ (M : ℝ) * (n : ℝ) by positivity]) hH.le
      linarith
    have hge_n : 1 + ((M : ℝ) / H) * (n : ℝ) ≤ 1 + |(x + (M : ℝ) * (n : ℝ)) / H| := by
      rw [abs_of_nonneg harg_nn]
      have : ((M : ℝ) / H) * (n : ℝ) ≤ (x + (M : ℝ) * (n : ℝ)) / H := by
        rw [add_div]; linarith [div_nonneg hx0.le hH.le, show (M : ℝ) * (n : ℝ) / H = ((M : ℝ) / H) * (n : ℝ) by ring]
      linarith
    have hp12 : (x / H) ^ 12 ≤ (1 + |(x + (M : ℝ) * (n : ℝ)) / H|) ^ 12 :=
      pow_le_pow_left₀ (by positivity) hge_x 12
    have hp2 : (1 + ((M : ℝ) / H) * (n : ℝ)) ^ 2 ≤ (1 + |(x + (M : ℝ) * (n : ℝ)) / H|) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hge_n 2
    calc ‖sf4F Φ ((x + (M : ℝ) * (n : ℝ)) / H)‖
        ≤ C14 / (1 + |(x + (M : ℝ) * (n : ℝ)) / H|) ^ 14 := hb14 _
      _ = C14 / ((1 + |(x + (M : ℝ) * (n : ℝ)) / H|) ^ 12 * (1 + |(x + (M : ℝ) * (n : ℝ)) / H|) ^ 2) := by
          rw [← pow_add]
      _ ≤ C14 / ((x / H) ^ 12 * (1 + ((M : ℝ) / H) * (n : ℝ)) ^ 2) :=
          div_le_div_of_nonneg_left hC14.le (by positivity) (mul_le_mul hp12 hp2 (by positivity) (by positivity))
      _ = C14 * (H / x) ^ 12 * (1 / (1 + ((M : ℝ) / H) * (n : ℝ)) ^ 2) := by
          field_simp [hH.ne', hx0.ne']
  have hsum : Summable (fun n : ℕ => ‖sf4F Φ ((x + (M : ℝ) * (n : ℝ)) / H)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hsum_step.mul_left _)
  refine ⟨hsum, ?_⟩
  -- Bound `∑' n : ℕ, 1 / (1 + s * n)^2 ≤ 1 + 2 / s` via integral comparison!
  let s : ℝ := (M : ℝ) / H
  have hs : 0 < s := div_pos hM0 hH
  have hstep_le : (∑' n : ℕ, (1 : ℝ) / (1 + s * (n : ℝ)) ^ 2) ≤ 4 * (1 + 1 / s) := by
    refine Real.tsum_le_of_sum_range_le (fun _ => by positivity) (fun K => ?_)
    -- Elementary: `1 / (1 + s * (n + 1))^2 ≤ (1/s) * (1/(1 + s*n) - 1/(1 + s*(n+1)))`!
    cases K with
    | zero => simp; positivity
    | succ K =>
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, mul_zero, add_zero, one_pow, div_one]
        have htele : ∀ m : ℕ, (∑ n ∈ Finset.range m, (1 : ℝ) / (1 + s * ((n + 1 : ℕ) : ℝ)) ^ 2) ≤
            (1 / s) * (1 - 1 / (1 + s * (m : ℝ))) := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
              rw [Finset.sum_range_succ]
              have hstep1 : (1 : ℝ) / (1 + s * ((m + 1 : ℕ) : ℝ)) ^ 2 ≤
                  (1 / s) * (1 / (1 + s * (m : ℝ)) - 1 / (1 + s * ((m + 1 : ℕ) : ℝ))) := by
                have hdiff : (1 / s) * (1 / (1 + s * (m : ℝ)) - 1 / (1 + s * ((m + 1 : ℕ) : ℝ))) =
                    1 / ((1 + s * (m : ℝ)) * (1 + s * ((m + 1 : ℕ) : ℝ))) := by
                  push_cast
                  field_simp [hs.ne', (show (1 : ℝ) + s * (m : ℝ) ≠ 0 by positivity),
                    (show (1 : ℝ) + s * ((m : ℝ) + 1) ≠ 0 by positivity)]
                  ring
                rw [hdiff]
                refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
                have hle : 1 + s * (m : ℝ) ≤ 1 + s * ((m + 1 : ℕ) : ℝ) := by push_cast; nlinarith
                nlinarith [show 0 ≤ 1 + s * ((m + 1 : ℕ) : ℝ) by positivity]
              linarith [ih, hstep1]
        have h1 := htele K
        have h2 : (1 / s) * (1 - 1 / (1 + s * (K : ℝ))) ≤ 1 / s := by
          have : 0 ≤ 1 / (1 + s * (K : ℝ)) := by positivity
          nlinarith [show 0 ≤ 1 / s by positivity]
        have hpos : 0 ≤ 1 + 1 / s := by positivity
        linarith
  calc (∑' n : ℕ, ‖sf4F Φ ((x + (M : ℝ) * (n : ℝ)) / H)‖)
      ≤ ∑' n : ℕ, C14 * (H / x) ^ 12 * (1 / (1 + s * (n : ℝ)) ^ 2) :=
        hsum.tsum_le_tsum hterm (hsum_step.mul_left _)
    _ = C14 * (H / x) ^ 12 * ∑' n : ℕ, (1 : ℝ) / (1 + s * (n : ℝ)) ^ 2 := tsum_mul_left
    _ ≤ C14 * (H / x) ^ 12 * (4 * (1 + 1 / s)) :=
        mul_le_mul_of_nonneg_left hstep_le (by positivity)
    _ = 4 * C14 * (1 + H / (M : ℝ)) * (H / x) ^ 12 := by
        unfold s; rw [one_div_div]; ring
private lemma sf4_inv_pow4_summable_and_le :
    let f : ℤ → ℝ := fun k => if k = 0 then 0 else 1 / (k : ℝ) ^ 4
    Summable f ∧ (∑' k : ℤ, f k) ≤ 4 := by
  intro f
  have hbase4 : Summable f := by
    have h1 : Summable (fun k : ℤ => |(k : ℝ)| ^ (-(4 : ℝ))) :=
      Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 4)
    refine Summable.of_nonneg_of_le (fun k => by dsimp [f]; split_ifs <;> positivity) (fun k => ?_) h1
    dsimp only [f]
    split_ifs with hk
    · positivity
    · rw [Real.rpow_neg (abs_nonneg _), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
      have : |(k : ℝ)| ^ 4 = (k : ℝ) ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]
      rw [this]
  refine ⟨hbase4, ?_⟩
  have hnat2 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    have h1 := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
    refine h1.congr (fun n => by push_cast; rw [one_div])
  have hnat2_le : (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 2) ≤ 2 := by
    refine Real.tsum_le_of_sum_range_le (fun _ => by positivity) (fun K => ?_)
    cases K with
    | zero => simp
    | succ K =>
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_add, one_pow, div_one]
        have ht : ∀ m : ℕ, (∑ n ∈ Finset.range m, (1 : ℝ) / ((n + 1 : ℕ) + 1 : ℝ) ^ 2) ≤
            1 - 1 / ((m : ℝ) + 1) := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
              rw [Finset.sum_range_succ]
              have hst : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
                  1 / ((m : ℝ) + 1) - 1 / (((m + 1 : ℕ) : ℝ) + 1) := by
                have hd : 1 / ((m : ℝ) + 1) - 1 / (((m + 1 : ℕ) : ℝ) + 1) =
                    1 / (((m : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 1)) := by
                  push_cast; field_simp; ring
                rw [hd]
                exact div_le_div_of_nonneg_left zero_le_one (by positivity)
                  (by push_cast; nlinarith)
              linarith
        have h1 := ht K
        have h2 : 0 ≤ 1 / ((K : ℝ) + 1) := by positivity
        push_cast at h1 ⊢
        linarith
  have hcomp0 : Summable (fun n : ℕ => f (n : ℤ)) :=
    hbase4.comp_injective (show Function.Injective (fun n : ℕ => (n : ℤ)) from Nat.cast_injective)
  have hcomp_neg : Summable (fun n : ℕ => f (-((n : ℤ) + 1))) :=
    hbase4.comp_injective (show Function.Injective (fun n : ℕ => -((n : ℤ) + 1)) from
      fun m₁ m₂ h => by
        dsimp only at h
        have hz : (m₁ : ℤ) = (m₂ : ℤ) := by linarith
        exact Nat.cast_injective hz)
  have hsplitZ : (∑' k : ℤ, f k) = (∑' n : ℕ, f (n : ℤ)) + ∑' n : ℕ, f (-((n : ℤ) + 1)) :=
    tsum_of_nat_of_neg_add_one (f := f) hcomp0 hcomp_neg
  rw [hsplitZ]
  have hpos_le : (∑' n : ℕ, f (n : ℤ)) ≤ 2 := by
    rw [hcomp0.tsum_eq_zero_add]
    have hf0 : f (0 : ℤ) = 0 := by simp [f]
    rw [Nat.cast_zero, hf0, zero_add]
    have hcomp : Summable (fun n : ℕ => f ((n + 1 : ℕ) : ℤ)) :=
      (summable_nat_add_iff 1).mpr hcomp0
    refine (hcomp.tsum_le_tsum (fun n => ?_) hnat2).trans hnat2_le
    have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
    dsimp only [f]
    rw [ite_eq_right hne, Int.cast_natCast, Nat.cast_add, Nat.cast_one]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num))
  have hneg_le : (∑' n : ℕ, f (-((n : ℤ) + 1))) ≤ 2 := by
    refine (hcomp_neg.tsum_le_tsum (fun n => ?_) hnat2).trans hnat2_le
    have hne : (-((n : ℤ) + 1)) ≠ 0 := by omega
    dsimp only [f]
    rw [ite_eq_right hne, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, neg_pow,
      show (-1 : ℝ) ^ 4 = 1 by norm_num, one_mul]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num))
  linarith

/-- Pointwise majorant for `∑' n, ‖sf4K Φ a h Y y (d*(n+1))‖` when `d > 2 * a * h`. -/
private lemma sf4_large_d_pt {Φ : ℝ → ℝ} {C4 : ℝ} (hC4 : 0 < C4)
    (hb4 : ∀ u : ℝ, ‖sf4F Φ u‖ ≤ C4 / (1 + |u|) ^ 4)
    {a d : ℕ} {h Y : ℝ} (ha : 1 ≤ a) (hh : 2 ≤ h) (hd : 2 * (a : ℝ) * h < (d : ℝ)) :
    let Hmax : ℝ := (a : ℝ) * h
    ∀ y ∈ Set.Icc (1 : ℝ) (3 / 2),
      Summable (fun n : ℕ => ‖sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖) ∧
      (∑' n : ℕ, ‖sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖) ≤
        C4 * (1 / (1 + |((a : ℝ) * Y / y) - (d : ℝ) * (round (((a : ℝ) * Y / y) / (d : ℝ)) : ℝ)| / Hmax) ^ 4 +
          64 * (Hmax / (d : ℝ)) ^ 4) := by
  intro Hmax
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hh0 : 0 < h := by linarith
  have hd0 : (0 : ℝ) < (d : ℝ) := by linarith [show 0 < 2 * (a : ℝ) * h by positivity]
  have hHmax0 : 0 < Hmax := mul_pos ha0 hh0
  intro y hy
  have hy0 : 0 < y := by linarith [hy.1]
  have hHy0 : 0 < sf4H a h y := by unfold sf4H; positivity
  have hHy_le : sf4H a h y ≤ Hmax := by
    unfold sf4H Hmax
    have hy2 : 1 ≤ y ^ 2 := by nlinarith [hy.1]
    exact div_le_self (by positivity) hy2
  let x : ℝ := (a : ℝ) * Y / y
  have hdom : ∀ n : ℕ, ‖sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖ ≤
      C4 / (1 + |x - (d : ℝ) * ((n + 1 : ℕ) : ℝ)| / Hmax) ^ 4 := by
    intro n
    have harg : |((a : ℝ) * Y / y - ((d * (n + 1) : ℕ) : ℝ)) / sf4H a h y| ≥
        |x - (d : ℝ) * ((n + 1 : ℕ) : ℝ)| / Hmax := by
      rw [abs_div, abs_of_pos hHy0]
      change |x - ((d * (n + 1) : ℕ) : ℝ)| / sf4H a h y ≥ _
      rw [Nat.cast_mul]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hHy0 hHy_le
    exact (hb4 _).trans (div_le_div_of_nonneg_left hC4.le (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) 4))
  have hsum_dom : Summable (fun n : ℕ => C4 / (1 + |x - (d : ℝ) * ((n + 1 : ℕ) : ℝ)| / Hmax) ^ 4) := by
    have hz := sf4_summable_int_inv_pow (x := x / Hmax) (s := (d : ℝ) / Hmax) (div_pos hd0 hHmax0) (m := 4) (by norm_num)
    have hnat := ((summable_nat_add_iff 1).mpr
      (hz.comp_injective (show Function.Injective (fun n : ℕ => (n : ℤ)) from Nat.cast_injective))).mul_left C4
    refine hnat.congr (fun n => ?_)
    simp only [Function.comp_apply, Int.cast_natCast]
    have heq : |x / Hmax - (d : ℝ) / Hmax * ((n + 1 : ℕ) : ℝ)| =
        |x - (d : ℝ) * ((n + 1 : ℕ) : ℝ)| / Hmax := by
      rw [show x / Hmax - (d : ℝ) / Hmax * ((n + 1 : ℕ) : ℝ) = (x - (d : ℝ) * ((n + 1 : ℕ) : ℝ)) / Hmax by ring,
        abs_div, abs_of_pos hHmax0]
    rw [heq]; ring
  have hsum : Summable (fun n : ℕ => ‖sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdom hsum_dom
  refine ⟨hsum, ?_⟩
  -- Compare against integer sum shifted by `m₀ = round (x / d)`!
  let m₀ : ℤ := round (x / (d : ℝ))
  have hshift_sum : Summable (fun k : ℤ => (1 : ℝ) / (1 + |x - (d : ℝ) * ((m₀ + k : ℤ) : ℝ)| / Hmax) ^ 4) := by
    have hz := sf4_summable_int_inv_pow (x := (x - (d : ℝ) * (m₀ : ℝ)) / Hmax)
      (s := (d : ℝ) / Hmax) (div_pos hd0 hHmax0) (m := 4) (by norm_num)
    refine hz.congr (fun k => ?_)
    have heq : |(x - (d : ℝ) * (m₀ : ℝ)) / Hmax - (d : ℝ) / Hmax * (k : ℝ)| =
        |x - (d : ℝ) * ((m₀ + k : ℤ) : ℝ)| / Hmax := by
      push_cast
      rw [show (x - (d : ℝ) * (m₀ : ℝ)) / Hmax - (d : ℝ) / Hmax * (k : ℝ) =
        (x - (d : ℝ) * ((m₀ : ℝ) + (k : ℝ))) / Hmax by ring, abs_div, abs_of_pos hHmax0]
    rw [heq]
  have hnat_le_int : (∑' n : ℕ, (1 : ℝ) / (1 + |x - (d : ℝ) * ((n + 1 : ℕ) : ℝ)| / Hmax) ^ 4) ≤
      ∑' k : ℤ, (1 : ℝ) / (1 + |x - (d : ℝ) * ((m₀ + k : ℤ) : ℝ)| / Hmax) ^ 4 := by
    have hre : (∑' k : ℤ, (1 : ℝ) / (1 + |x - (d : ℝ) * ((m₀ + k : ℤ) : ℝ)| / Hmax) ^ 4) =
        ∑' m : ℤ, (1 : ℝ) / (1 + |x - (d : ℝ) * (m : ℝ)| / Hmax) ^ 4 :=
      Equiv.tsum_eq (Equiv.addLeft m₀) (fun m : ℤ => (1 : ℝ) / (1 + |x - (d : ℝ) * (m : ℝ)| / Hmax) ^ 4)
    rw [hre]
    have hz_all : Summable (fun m : ℤ => (1 : ℝ) / (1 + |x - (d : ℝ) * (m : ℝ)| / Hmax) ^ 4) :=
      ((Equiv.addLeft m₀).summable_iff (f := fun m : ℤ => (1 : ℝ) / (1 + |x - (d : ℝ) * (m : ℝ)| / Hmax) ^ 4)).mp hshift_sum
    refine Real.tsum_le_of_sum_range_le (fun _ => by positivity) (fun K => ?_)
    let emb : ℕ ↪ ℤ := ⟨fun n => ((n + 1 : ℕ) : ℤ), fun a b h => by
      have : a + 1 = b + 1 := Int.ofNat.inj h; omega⟩
    have h1 : (∑ n ∈ Finset.range K, (1 : ℝ) / (1 + |x - (d : ℝ) * ((n + 1 : ℕ) : ℝ)| / Hmax) ^ 4) =
        ∑ m ∈ (Finset.range K).map emb, (1 : ℝ) / (1 + |x - (d : ℝ) * (m : ℝ)| / Hmax) ^ 4 := by
      rw [Finset.sum_map]; refine Finset.sum_congr rfl (fun n _ => by simp [emb])
    rw [h1]
    exact hz_all.sum_le_tsum _ (fun _ _ => by positivity)
  -- Split `k = 0` and `k ≠ 0`: for `k ≠ 0`, `|x - d*(m₀ + k)| ≥ (|k|/2) * d`!
  have hsplit_k0 : (∑' k : ℤ, (1 : ℝ) / (1 + |x - (d : ℝ) * ((m₀ + k : ℤ) : ℝ)| / Hmax) ^ 4) ≤
      1 / (1 + |x - (d : ℝ) * (m₀ : ℝ)| / Hmax) ^ 4 + 64 * (Hmax / (d : ℝ)) ^ 4 := by
    have hs0 : Summable (fun k : ℤ => if k = 0 then (1 : ℝ) / (1 + |x - (d : ℝ) * (m₀ : ℝ)| / Hmax) ^ 4 else 0) :=
      summable_of_ne_finset_zero (s := {0}) (fun k hk => by simp at hk; simp [hk])
    have hts : (∑' k : ℤ, (1 : ℝ) / (1 + |x - (d : ℝ) * ((m₀ + k : ℤ) : ℝ)| / Hmax) ^ 4) -
        1 / (1 + |x - (d : ℝ) * (m₀ : ℝ)| / Hmax) ^ 4 =
        ∑' k : ℤ, if k = 0 then 0 else (1 : ℝ) / (1 + |x - (d : ℝ) * ((m₀ + k : ℤ) : ℝ)| / Hmax) ^ 4 := by
      have h0 : (∑' k : ℤ, if k = 0 then (1 : ℝ) / (1 + |x - (d : ℝ) * (m₀ : ℝ)| / Hmax) ^ 4 else 0) =
          1 / (1 + |x - (d : ℝ) * (m₀ : ℝ)| / Hmax) ^ 4 := by simp
      rw [← h0, ← hshift_sum.tsum_sub hs0]
      refine tsum_congr (fun k => ?_)
      by_cases hk : k = 0 <;> simp [hk]
    obtain ⟨hbase4, hbase4_le⟩ := sf4_inv_pow4_summable_and_le
    have hterm_k : ∀ k : ℤ,
        (if k = 0 then (0 : ℝ) else 1 / (1 + |x - (d : ℝ) * ((m₀ + k : ℤ) : ℝ)| / Hmax) ^ 4) ≤
        16 * (Hmax / (d : ℝ)) ^ 4 * (if k = 0 then (0 : ℝ) else 1 / (k : ℝ) ^ 4) := by
      intro k
      by_cases hk : k = 0
      · simp [hk]
      · rw [ite_eq_right hk, ite_eq_right hk]
        have hround : |x / (d : ℝ) - (m₀ : ℝ)| ≤ 1 / 2 := abs_sub_round (x / (d : ℝ))
        have hrm : |x - (d : ℝ) * (m₀ : ℝ)| ≤ (d : ℝ) / 2 := by
          have heq : x - (d : ℝ) * (m₀ : ℝ) = (d : ℝ) * (x / (d : ℝ) - (m₀ : ℝ)) := by
            field_simp [hd0.ne']
          rw [heq, abs_mul, abs_of_pos hd0]; nlinarith
        have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
        have hge : |(k : ℝ)| * (d : ℝ) / 2 ≤ |x - (d : ℝ) * ((m₀ + k : ℤ) : ℝ)| := by
          have heq : x - (d : ℝ) * ((m₀ + k : ℤ) : ℝ) = (x - (d : ℝ) * (m₀ : ℝ)) - (d : ℝ) * (k : ℝ) := by
            push_cast; ring
          rw [heq]
          have h1 : |(d : ℝ) * (k : ℝ)| - |x - (d : ℝ) * (m₀ : ℝ)| ≤ |(d : ℝ) * (k : ℝ) - (x - (d : ℝ) * (m₀ : ℝ))| :=
            abs_sub_abs_le_abs_sub _ _
          rw [abs_sub_comm ((d : ℝ) * (k : ℝ)) _, abs_mul, abs_of_pos hd0] at h1
          nlinarith
        have hpow4 : (|(k : ℝ)| * (d : ℝ) / (2 * Hmax)) ^ 4 ≤ (1 + |x - (d : ℝ) * ((m₀ + k : ℤ) : ℝ)| / Hmax) ^ 4 := by
          refine pow_le_pow_left₀ (by positivity) ?_ 4
          have hdiv : |(k : ℝ)| * (d : ℝ) / (2 * Hmax) ≤ |x - (d : ℝ) * ((m₀ + k : ℤ) : ℝ)| / Hmax := by
            rw [show |(k : ℝ)| * (d : ℝ) / (2 * Hmax) = (|(k : ℝ)| * (d : ℝ) / 2) / Hmax by ring]
            exact div_le_div_of_nonneg_right hge hHmax0.le
          linarith
        have hk4 : |(k : ℝ)| ^ 4 = (k : ℝ) ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]
        have hrw : 16 * (Hmax / (d : ℝ)) ^ 4 * (1 / (k : ℝ) ^ 4) =
            1 / (|(k : ℝ)| * (d : ℝ) / (2 * Hmax)) ^ 4 := by
          rw [← hk4]; field_simp [hd0.ne', hHmax0.ne', (show |(k : ℝ)| ≠ 0 by linarith)]; ring
        rw [hrw]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) hpow4
    have hne0_sum : Summable (fun k : ℤ => if k = 0 then (0 : ℝ) else 1 / (1 + |x - (d : ℝ) * ((m₀ + k : ℤ) : ℝ)| / Hmax) ^ 4) :=
      Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity) hterm_k (hbase4.mul_left _)
    have hne0_le : (∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / (1 + |x - (d : ℝ) * ((m₀ + k : ℤ) : ℝ)| / Hmax) ^ 4) ≤
        64 * (Hmax / (d : ℝ)) ^ 4 := by
      calc (∑' k : ℤ, _) ≤ ∑' k : ℤ, 16 * (Hmax / (d : ℝ)) ^ 4 * (if k = 0 then (0 : ℝ) else 1 / (k : ℝ) ^ 4) :=
            hne0_sum.tsum_le_tsum hterm_k (hbase4.mul_left _)
        _ = 16 * (Hmax / (d : ℝ)) ^ 4 * ∑' k : ℤ, (if k = 0 then (0 : ℝ) else 1 / (k : ℝ) ^ 4) := tsum_mul_left
        _ ≤ 16 * (Hmax / (d : ℝ)) ^ 4 * 4 := mul_le_mul_of_nonneg_left hbase4_le (by positivity)
        _ = 64 * (Hmax / (d : ℝ)) ^ 4 := by ring
    linarith [hts, hne0_le]
  calc (∑' n : ℕ, ‖sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖)
      ≤ ∑' n : ℕ, C4 / (1 + |x - (d : ℝ) * ((n + 1 : ℕ) : ℝ)| / Hmax) ^ 4 :=
        hsum.tsum_le_tsum hdom hsum_dom
    _ = C4 * ∑' n : ℕ, (1 : ℝ) / (1 + |x - (d : ℝ) * ((n + 1 : ℕ) : ℝ)| / Hmax) ^ 4 := by
        rw [← tsum_mul_left]; refine tsum_congr (fun n => by ring)
    _ ≤ C4 * (1 / (1 + |x - (d : ℝ) * (m₀ : ℝ)| / Hmax) ^ 4 + 64 * (Hmax / (d : ℝ)) ^ 4) :=
        mul_le_mul_of_nonneg_left (hnat_le_int.trans hsplit_k0) hC4.le


private def sf4G (d : ℕ) (Hmax x : ℝ) : ℝ :=
  1 / (1 + |x - (d : ℝ) * (round (x / (d : ℝ)) : ℝ)| / Hmax) ^ 8

private lemma sf4G_meas_and_bounds {d : ℕ} {Hmax : ℝ} (hHmax0 : 0 < Hmax) :
    Measurable (sf4G d Hmax) ∧ ∀ x : ℝ, 0 ≤ sf4G d Hmax x ∧ sf4G d Hmax x ≤ 1 := by
  have hG_meas : Measurable (sf4G d Hmax) := by
    unfold sf4G
    have hrm : Measurable (fun x : ℝ => (round (x / (d : ℝ)) : ℝ)) := by
      simp_rw [round_eq]
      exact (measurable_from_top : Measurable (Int.cast : ℤ → ℝ)).comp
        (Int.measurable_floor.comp ((measurable_id.div_const (d : ℝ)).add_const (1 / 2 : ℝ)))
    exact measurable_const.div
      ((measurable_const.add ((continuous_abs.measurable.comp
        (measurable_id.sub (measurable_const.mul hrm))).div_const Hmax)).pow_const 8)
  refine ⟨hG_meas, fun x => ?_⟩
  unfold sf4G
  refine ⟨by positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
  exact one_le_pow₀ (by linarith [show 0 ≤ |x - (d : ℝ) * (round (x / (d : ℝ)) : ℝ)| / Hmax by positivity])

private lemma sf4G_period_one {d : ℕ} {Hmax : ℝ} (hd0 : (0 : ℝ) < (d : ℝ)) (hHmax0 : 0 < Hmax) (m : ℕ) :
    (∫ x in Set.Icc ((d : ℝ) * (m : ℝ) - (d : ℝ) / 2) ((d : ℝ) * (m : ℝ) + (d : ℝ) / 2), sf4G d Hmax x) ≤
      Real.pi * Hmax := by
  obtain ⟨hG_meas, hG_le1⟩ := sf4G_meas_and_bounds (d := d) hHmax0
  have hG_m : ∀ x ∈ Set.Icc ((d : ℝ) * (m : ℝ) - (d : ℝ) / 2) ((d : ℝ) * (m : ℝ) + (d : ℝ) / 2),
      sf4G d Hmax x ≤ 1 / (1 + |x - (d : ℝ) * (m : ℝ)| / Hmax) ^ 2 := by
    intro x hx
    by_cases hlt : |x - (d : ℝ) * (m : ℝ)| < (d : ℝ) / 2
    · have hrm : round (x / (d : ℝ)) = (m : ℤ) := by
        rw [round_eq]
        have h1 : (m : ℝ) - 1 / 2 < x / (d : ℝ) ∧ x / (d : ℝ) < (m : ℝ) + 1 / 2 := by
          have := abs_lt.mp hlt
          exact ⟨by rw [lt_div_iff₀ hd0]; linarith, by rw [div_lt_iff₀ hd0]; linarith⟩
        exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      unfold sf4G; rw [hrm, Int.cast_natCast]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_right₀ (by linarith [show 0 ≤ |x - (d : ℝ) * (m : ℝ)| / Hmax by positivity]) (by norm_num))
    · have heq_b : |x - (d : ℝ) * (m : ℝ)| = (d : ℝ) / 2 := by
        have hle : |x - (d : ℝ) * (m : ℝ)| ≤ (d : ℝ) / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
        linarith [not_lt.mp hlt]
      have hxr : x / (d : ℝ) = (m : ℝ) + 1 / 2 ∨ x / (d : ℝ) = (m : ℝ) - 1 / 2 := by
        rcases eq_or_eq_neg_of_abs_eq heq_b with h | h
        · left; rw [div_eq_iff hd0.ne']; linarith
        · right; rw [div_eq_iff hd0.ne']; linarith
      have hdist_r : |x - (d : ℝ) * (round (x / (d : ℝ)) : ℝ)| = (d : ℝ) / 2 := by
        rcases hxr with h | h
        · rw [h, round_eq]
          have hfl : ⌊(m : ℝ) + 1 / 2 + 1 / 2⌋ = (m : ℤ) + 1 := by
            have : (m : ℝ) + 1 / 2 + 1 / 2 = ((m + 1 : ℤ) : ℝ) := by push_cast; ring
            rw [this, Int.floor_intCast]
          rw [hfl]
          have hx' : x = (d : ℝ) * ((m : ℝ) + 1 / 2) := by rw [← h]; field_simp [hd0.ne']
          rw [hx']; push_cast
          have : (d : ℝ) * ((m : ℝ) + 1 / 2) - (d : ℝ) * ((m : ℝ) + 1) = -((d : ℝ) / 2) := by ring
          rw [this, abs_neg, abs_of_pos (by positivity)]
        · rw [h, round_eq]
          have hfl : ⌊(m : ℝ) - 1 / 2 + 1 / 2⌋ = (m : ℤ) := by
            have : (m : ℝ) - 1 / 2 + 1 / 2 = ((m : ℤ) : ℝ) := by push_cast; ring
            rw [this, Int.floor_intCast]
          rw [hfl]
          have hx' : x = (d : ℝ) * ((m : ℝ) - 1 / 2) := by rw [← h]; field_simp [hd0.ne']
          rw [hx']; push_cast
          have : (d : ℝ) * ((m : ℝ) - 1 / 2) - (d : ℝ) * (m : ℝ) = -((d : ℝ) / 2) := by ring
          rw [this, abs_neg, abs_of_pos (by positivity)]
      unfold sf4G; rw [hdist_r, ← heq_b]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_right₀ (by linarith [show 0 ≤ |x - (d : ℝ) * (m : ℝ)| / Hmax by positivity]) (by norm_num))
  have hint_dom : Integrable (fun x : ℝ => (1 : ℝ) / (1 + |x - (d : ℝ) * (m : ℝ)| / Hmax) ^ 2) := by
    have h1 := (sf4_integral_inv_one_add_abs_pow (m := 2) le_rfl).1
    have h2 := (h1.comp_div hHmax0.ne').comp_sub_right ((d : ℝ) * (m : ℝ))
    refine h2.congr (Filter.Eventually.of_forall (fun x => by simp only [abs_div, abs_of_pos hHmax0]))
  have hint_val : (∫ x : ℝ, (1 : ℝ) / (1 + |x - (d : ℝ) * (m : ℝ)| / Hmax) ^ 2) ≤ Real.pi * Hmax := by
    have heq : (∫ x : ℝ, (1 : ℝ) / (1 + |x - (d : ℝ) * (m : ℝ)| / Hmax) ^ 2) =
        Hmax * ∫ u : ℝ, (1 : ℝ) / (1 + |u|) ^ 2 := by
      have h1 := MeasureTheory.integral_sub_right_eq_self (μ := volume)
        (fun t : ℝ => (1 : ℝ) / (1 + |t| / Hmax) ^ 2) ((d : ℝ) * (m : ℝ))
      have h2 := Measure.integral_comp_div (fun u : ℝ => (1 : ℝ) / (1 + |u|) ^ 2) Hmax
      rw [abs_of_pos hHmax0, smul_eq_mul] at h2
      rw [h1, ← h2]
      exact integral_congr_ae (Filter.Eventually.of_forall (fun x => by dsimp only; rw [abs_div, abs_of_pos hHmax0]))
    rw [heq, mul_comm]
    exact mul_le_mul_of_nonneg_right (sf4_integral_inv_one_add_abs_pow (m := 2) le_rfl).2 hHmax0.le
  have hG_m_int : IntegrableOn (sf4G d Hmax) (Set.Icc ((d : ℝ) * (m : ℝ) - (d : ℝ) / 2) ((d : ℝ) * (m : ℝ) + (d : ℝ) / 2)) :=
    Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne))
      hG_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hG_le1 x).1]; exact (hG_le1 x).2))
  calc (∫ x in Set.Icc ((d : ℝ) * (m : ℝ) - (d : ℝ) / 2) ((d : ℝ) * (m : ℝ) + (d : ℝ) / 2), sf4G d Hmax x)
      ≤ ∫ x in Set.Icc ((d : ℝ) * (m : ℝ) - (d : ℝ) / 2) ((d : ℝ) * (m : ℝ) + (d : ℝ) / 2),
          (1 : ℝ) / (1 + |x - (d : ℝ) * (m : ℝ)| / Hmax) ^ 2 :=
        MeasureTheory.setIntegral_mono_on hG_m_int hint_dom.integrableOn measurableSet_Icc hG_m
    _ ≤ ∫ x : ℝ, (1 : ℝ) / (1 + |x - (d : ℝ) * (m : ℝ)| / Hmax) ^ 2 :=
        MeasureTheory.setIntegral_le_integral hint_dom (Filter.Eventually.of_forall (fun _ => by positivity))
    _ ≤ Real.pi * Hmax := hint_val

/-- Periodic bump integral on `[(2/3) A0, A0]` covered by `Kper` intervals of length `d`. -/
private lemma sf4_G_cover_integral {d : ℕ} {Hmax A0 : ℝ}
    (hd0 : (0 : ℝ) < (d : ℝ)) (hHmax0 : 0 < Hmax) (hA0 : 0 < A0) (hdA : (d : ℝ) ≤ 2 * A0) :
    Measurable (sf4G d Hmax) ∧
    (∀ x : ℝ, 0 ≤ sf4G d Hmax x ∧ sf4G d Hmax x ≤ 1) ∧
    (∫ x in Set.Icc ((2 / 3 : ℝ) * A0) A0, sf4G d Hmax x) ≤ (5 * A0 / (d : ℝ)) * (Real.pi * Hmax) := by
  obtain ⟨hG_meas, hG_le1⟩ := sf4G_meas_and_bounds (d := d) hHmax0
  refine ⟨hG_meas, hG_le1, ?_⟩
  let G : ℝ → ℝ := sf4G d Hmax
  let Im : ℕ → Set ℝ := fun m => Set.Icc ((d : ℝ) * (m : ℝ) - (d : ℝ) / 2) ((d : ℝ) * (m : ℝ) + (d : ℝ) / 2)
  have hG_int_x : IntegrableOn G (Set.Icc ((2 / 3 : ℝ) * A0) A0) :=
    Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne))
      hG_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hG_le1 x).1]; exact (hG_le1 x).2))
  let Kper : ℕ := ⌈A0 / (d : ℝ)⌉₊ + 1
  have hKper_le : (Kper : ℝ) ≤ 5 * A0 / (d : ℝ) := by
    have h1 : (1 / 2 : ℝ) ≤ A0 / (d : ℝ) := by rw [le_div_iff₀ hd0]; linarith
    have h2 : (⌈A0 / (d : ℝ)⌉₊ : ℝ) < A0 / (d : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h5 : 5 * A0 / (d : ℝ) = 5 * (A0 / (d : ℝ)) := by ring
    unfold Kper; push_cast; linarith
  have hcov : ∀ x ∈ Set.Icc ((2 / 3 : ℝ) * A0) A0, ∃ m ∈ Finset.range Kper, x ∈ Im m := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith [hx.1]
    let m : ℕ := (round (x / (d : ℝ))).toNat
    have hmr_nn : 0 ≤ round (x / (d : ℝ)) := by
      rw [round_eq]; exact Int.floor_nonneg.mpr (by positivity)
    have hmr_R : (m : ℝ) = (round (x / (d : ℝ)) : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hmr_nn
    have hm_lt : m < Kper := by
      have h1 : (m : ℝ) ≤ x / (d : ℝ) + 1 / 2 := by
        rw [hmr_R]; linarith [(abs_le.mp (abs_sub_round (x / (d : ℝ)))).1]
      have h2 : x / (d : ℝ) ≤ A0 / (d : ℝ) := div_le_div_of_nonneg_right hx.2 hd0.le
      have h3 : (m : ℝ) < (Kper : ℝ) := by
        unfold Kper; push_cast; linarith [Nat.le_ceil (A0 / (d : ℝ))]
      exact_mod_cast h3
    refine ⟨m, Finset.mem_range.mpr hm_lt, ?_⟩
    have hdist : |x - (d : ℝ) * (m : ℝ)| ≤ (d : ℝ) / 2 := by
      rw [hmr_R, show x - (d : ℝ) * (round (x / (d : ℝ)) : ℝ) = (d : ℝ) * (x / (d : ℝ) - (round (x / (d : ℝ)) : ℝ)) by
        field_simp [hd0.ne'], abs_mul, abs_of_pos hd0]
      nlinarith [abs_sub_round (x / (d : ℝ))]
    exact ⟨by linarith [(abs_le.mp hdist).1], by linarith [(abs_le.mp hdist).2]⟩
  have hind_int_m : ∀ m ∈ Finset.range Kper, Integrable ((Im m).indicator G) :=
    fun m _ => (integrable_indicator_iff measurableSet_Icc).mpr
      (Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne))
        hG_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall (fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hG_le1 x).1]; exact (hG_le1 x).2)))
  have hind_le : ∀ x : ℝ, (Set.Icc ((2 / 3 : ℝ) * A0) A0).indicator G x ≤
      ∑ m ∈ Finset.range Kper, (Im m).indicator G x := by
    intro x
    by_cases hx : x ∈ Set.Icc ((2 / 3 : ℝ) * A0) A0
    · rw [Set.indicator_of_mem hx]
      obtain ⟨m, hm, hxm⟩ := hcov x hx
      calc G x = (Im m).indicator G x := (Set.indicator_of_mem hxm G).symm
        _ ≤ ∑ m' ∈ Finset.range Kper, (Im m').indicator G x :=
            Finset.single_le_sum (f := fun m' => (Im m').indicator G x)
              (fun m' _ => Set.indicator_nonneg (fun _ _ => (hG_le1 _).1) _) hm
    · rw [Set.indicator_of_notMem hx]
      exact Finset.sum_nonneg (fun m' _ => Set.indicator_nonneg (fun _ _ => (hG_le1 _).1) _)
  have h12 : (∫ x in Set.Icc ((2 / 3 : ℝ) * A0) A0, G x) ≤
      ∑ m ∈ Finset.range Kper, ∫ x in Im m, G x := by
    rw [← MeasureTheory.integral_indicator measurableSet_Icc]
    calc (∫ x : ℝ, (Set.Icc ((2 / 3 : ℝ) * A0) A0).indicator G x)
        ≤ ∫ x : ℝ, ∑ m ∈ Finset.range Kper, (Im m).indicator G x :=
          integral_mono ((integrable_indicator_iff measurableSet_Icc).mpr hG_int_x)
            (MeasureTheory.integrable_finsetSum (Finset.range Kper) hind_int_m) hind_le
      _ = ∑ m ∈ Finset.range Kper, ∫ x : ℝ, (Im m).indicator G x :=
          MeasureTheory.integral_finsetSum (Finset.range Kper) hind_int_m
      _ = ∑ m ∈ Finset.range Kper, ∫ x in Im m, G x :=
          Finset.sum_congr rfl (fun m _ => MeasureTheory.integral_indicator measurableSet_Icc)
  calc (∫ x in Set.Icc ((2 / 3 : ℝ) * A0) A0, G x)
      ≤ ∑ m ∈ Finset.range Kper, ∫ x in Im m, G x := h12
    _ ≤ ∑ _m ∈ Finset.range Kper, (Real.pi * Hmax) := Finset.sum_le_sum (fun m _ => sf4G_period_one hd0 hHmax0 m)
    _ = (Kper : ℝ) * (Real.pi * Hmax) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (5 * A0 / (d : ℝ)) * (Real.pi * Hmax) := mul_le_mul_of_nonneg_right hKper_le (by positivity)

/-- Large-`d` L² bound: for `d > 2 * a * h`, `∫_{1}^{3/2} (∑' n ≥ 1, ‖sf4K Φ a h Y y (d * n)‖)^2 dy ≤ C * (a * h / d)`. -/
lemma sf4_large_d_L2 {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a d : ℕ) (h Y : ℝ), 1 ≤ a → 2 ≤ h → h ^ (5 / 2 : ℝ) ≤ Y →
      2 * (a : ℝ) * h < (d : ℝ) →
      (∀ y ∈ Set.Icc (1 : ℝ) (3 / 2),
        Summable (fun n : ℕ => ‖sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖)) ∧
      IntegrableOn (fun y : ℝ => (∑' n : ℕ, ‖sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖) ^ 2)
        (Set.Icc (1 : ℝ) (3 / 2)) ∧
      (∫ y in Set.Icc (1 : ℝ) (3 / 2),
        (∑' n : ℕ, ‖sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖) ^ 2) ≤ C * ((a : ℝ) * h / (d : ℝ)) := by
  obtain ⟨C4, hC4, hb4⟩ := sf4F_decay hΦ hsupp 4
  refine ⟨1000000 * C4 ^ 2, by positivity, ?_⟩
  intro a d h Y ha hh hY hd
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have ha0 : (0 : ℝ) < (a : ℝ) := by linarith
  have hh0 : 0 < h := by linarith
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.rpow_pos_of_pos hh0 _) hY
  have hd0 : (0 : ℝ) < (d : ℝ) := by linarith [show 0 < 2 * (a : ℝ) * h by positivity]
  have hd1 : 1 ≤ d := by
    have : (1 : ℝ) < (d : ℝ) := by nlinarith
    exact_mod_cast this.le
  -- Uniform majorant via `H_max = a * h`: for all `y ∈ [1, 3/2]`, `H(y) ≤ a * h < d / 2`!
  let Hmax : ℝ := (a : ℝ) * h
  have hHmax0 : 0 < Hmax := mul_pos ha0 hh0
  have hHmax_lt : 2 * Hmax < (d : ℝ) := by unfold Hmax; linarith
  -- Pointwise bound for every `y ∈ [1, 3/2]`: let `x = a * Y / y`, split off nearest `n₀` to `x / d`!
  have hpt : ∀ y ∈ Set.Icc (1 : ℝ) (3 / 2),
      Summable (fun n : ℕ => ‖sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖) ∧
      (∑' n : ℕ, ‖sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖) ≤
        C4 * (1 / (1 + |((a : ℝ) * Y / y) - (d : ℝ) * (round (((a : ℝ) * Y / y) / (d : ℝ)) : ℝ)| / Hmax) ^ 4 +
          64 * (Hmax / (d : ℝ)) ^ 4) :=
    sf4_large_d_pt hC4 hb4 ha hh hd
  have hmeas_sum : Measurable (fun y : ℝ => (∑' n : ℕ, ‖sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖) ^ 2) := by
    refine (Measurable.tsum (fun n => ?_)).pow_const 2
    exact ((sf4F_continuous hΦ hsupp).measurable.comp
      ((((measurable_const.div measurable_id).sub measurable_const).div
        (measurable_const.div (measurable_id.pow_const 2))))).norm
  have hbd_unif : ∀ y ∈ Set.Icc (1 : ℝ) (3 / 2),
      (∑' n : ℕ, ‖sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖) ^ 2 ≤ (65 * C4) ^ 2 := by
    intro y hy
    have h1 := (hpt y hy).2
    have h2 : (1 : ℝ) / (1 + |((a : ℝ) * Y / y) - (d : ℝ) * (round (((a : ℝ) * Y / y) / (d : ℝ)) : ℝ)| / Hmax) ^ 4 ≤ 1 :=
      div_le_one_of_le₀ (one_le_pow₀ (by linarith [show 0 ≤ |((a : ℝ) * Y / y) - (d : ℝ) * (round (((a : ℝ) * Y / y) / (d : ℝ)) : ℝ)| / Hmax by positivity])) (by positivity)
    have h3 : (Hmax / (d : ℝ)) ^ 4 ≤ 1 := by
      have : Hmax / (d : ℝ) ≤ 1 := (div_le_one hd0).mpr (by linarith)
      exact pow_le_one₀ (by positivity) this
    have h4 : (∑' n : ℕ, ‖sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖) ≤ 65 * C4 := by
      calc _ ≤ C4 * (1 + 64 * 1) := h1.trans (mul_le_mul_of_nonneg_left (by linarith) hC4.le)
        _ = 65 * C4 := by ring
    exact pow_le_pow_left₀ (tsum_nonneg (fun _ => norm_nonneg _)) h4 2
  have hint_sq : IntegrableOn (fun y : ℝ => (∑' n : ℕ, ‖sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖) ^ 2)
      (Set.Icc (1 : ℝ) (3 / 2)) := by
    refine Integrable.mono' (integrableOn_const (C := (65 * C4) ^ 2) (hs := measure_Icc_lt_top.ne))
      hmeas_sum.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hbd_unif y hy
  refine ⟨fun y hy => (hpt y hy).1, hint_sq, ?_⟩
  -- Split into `d > 2 * a * Y` (pointwise bound!) vs `d ≤ 2 * a * Y` (period integration on `x ∈ [(2/3) a Y, a Y]`)!
  by_cases hdY : 2 * (a : ℝ) * Y < (d : ℝ)
  · -- Pointwise: for every `y ∈ [1, 3/2]` and `n ≥ 1`, `d * n - a * Y / y ≥ d * n / 2`!
    have hpt_big : ∀ y ∈ Set.Icc (1 : ℝ) (3 / 2),
        (∑' n : ℕ, ‖sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖) ^ 2 ≤ (64 * C4 * (Hmax / (d : ℝ)) ^ 4) ^ 2 := by
      intro y hy
      have hy0 : 0 < y := by linarith [hy.1]
      have hHy0 : 0 < sf4H a h y := by unfold sf4H; positivity
      have hHy_le : sf4H a h y ≤ Hmax := by
        unfold sf4H Hmax; exact div_le_self (by positivity) (by nlinarith [hy.1])
      have hx_le : (a : ℝ) * Y / y ≤ (d : ℝ) / 2 := by
        have h1 : (a : ℝ) * Y / y ≤ (a : ℝ) * Y := div_le_self (by positivity) hy.1
        linarith
      have hbase4 : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 4) := by
        have h1 := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 4))
        exact h1.congr (fun n => by rw [one_div])
      have hbase4_le : (∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 4) ≤ 2 := by
        have hnat2 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
          have h1 := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
          exact h1.congr (fun n => by push_cast; rw [one_div])
        have hnat2_le : (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 2) ≤ 2 := by
          refine Real.tsum_le_of_sum_range_le (fun _ => by positivity) (fun K => ?_)
          cases K with
          | zero => simp
          | succ K =>
              rw [Finset.sum_range_succ']
              simp only [Nat.cast_zero, zero_add, one_pow, div_one]
              have ht : ∀ m : ℕ, (∑ n ∈ Finset.range m, (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) ^ 2) ≤
                  1 - 1 / ((m : ℝ) + 1) := by
                intro m; induction m with
                | zero => simp
                | succ m ih =>
                    rw [Finset.sum_range_succ]
                    have hst : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
                        1 / ((m : ℝ) + 1) - 1 / (((m + 1 : ℕ) : ℝ) + 1) := by
                      have hd' : 1 / ((m : ℝ) + 1) - 1 / (((m + 1 : ℕ) : ℝ) + 1) =
                          1 / (((m : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 1)) := by push_cast; field_simp; ring
                      rw [hd']; exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by push_cast; nlinarith)
                    linarith
              have h1 := ht K; push_cast at h1 ⊢; linarith [show 0 ≤ 1 / ((K : ℝ) + 1) by positivity]
        refine (hbase4.tsum_le_tsum (fun n => ?_) hnat2).trans hnat2_le
        push_cast
        exact div_le_div_of_nonneg_left zero_le_one (by positivity)
          (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num))
      have hterm : ∀ n : ℕ, ‖sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖ ≤
          16 * C4 * (Hmax / (d : ℝ)) ^ 4 * (1 / ((n + 1 : ℕ) : ℝ) ^ 4) := by
        intro n
        have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        have hdiff : (d : ℝ) * ((n + 1 : ℕ) : ℝ) / 2 ≤ ((d * (n + 1) : ℕ) : ℝ) - (a : ℝ) * Y / y := by
          rw [Nat.cast_mul]; nlinarith
        have hdiff_nn : 0 ≤ ((d * (n + 1) : ℕ) : ℝ) - (a : ℝ) * Y / y := le_trans (by positivity) hdiff
        have harg : (d : ℝ) * ((n + 1 : ℕ) : ℝ) / (2 * Hmax) ≤
            |((a : ℝ) * Y / y - ((d * (n + 1) : ℕ) : ℝ)) / sf4H a h y| := by
          rw [abs_div, abs_of_pos hHy0, abs_sub_comm, abs_of_nonneg hdiff_nn]
          calc (d : ℝ) * ((n + 1 : ℕ) : ℝ) / (2 * Hmax)
              = ((d : ℝ) * ((n + 1 : ℕ) : ℝ) / 2) / Hmax := by ring
            _ ≤ (((d * (n + 1) : ℕ) : ℝ) - (a : ℝ) * Y / y) / Hmax :=
                div_le_div_of_nonneg_right hdiff hHmax0.le
            _ ≤ (((d * (n + 1) : ℕ) : ℝ) - (a : ℝ) * Y / y) / sf4H a h y :=
                div_le_div_of_nonneg_left hdiff_nn hHy0 hHy_le
        have hpow : ((d : ℝ) * ((n + 1 : ℕ) : ℝ) / (2 * Hmax)) ^ 4 ≤
            (1 + |((a : ℝ) * Y / y - ((d * (n + 1) : ℕ) : ℝ)) / sf4H a h y|) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 4
        calc ‖sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖
            ≤ C4 / (1 + |((a : ℝ) * Y / y - ((d * (n + 1) : ℕ) : ℝ)) / sf4H a h y|) ^ 4 := hb4 _
          _ ≤ C4 / ((d : ℝ) * ((n + 1 : ℕ) : ℝ) / (2 * Hmax)) ^ 4 :=
              div_le_div_of_nonneg_left hC4.le (by positivity) hpow
          _ = 16 * C4 * (Hmax / (d : ℝ)) ^ 4 * (1 / ((n + 1 : ℕ) : ℝ) ^ 4) := by
              field_simp [hd0.ne', hHmax0.ne', (show ((n + 1 : ℕ) : ℝ) ≠ 0 by positivity)]; ring
      have hts : (∑' n : ℕ, ‖sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖) ≤ 64 * C4 * (Hmax / (d : ℝ)) ^ 4 := by
        calc (∑' n : ℕ, ‖sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖)
            ≤ ∑' n : ℕ, 16 * C4 * (Hmax / (d : ℝ)) ^ 4 * (1 / ((n + 1 : ℕ) : ℝ) ^ 4) :=
              (hpt y hy).1.tsum_le_tsum hterm (hbase4.mul_left _)
          _ = 16 * C4 * (Hmax / (d : ℝ)) ^ 4 * ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 4 := tsum_mul_left
          _ ≤ 16 * C4 * (Hmax / (d : ℝ)) ^ 4 * 2 := mul_le_mul_of_nonneg_left hbase4_le (by positivity)
          _ ≤ 64 * C4 * (Hmax / (d : ℝ)) ^ 4 := by
              have : 0 ≤ C4 * (Hmax / (d : ℝ)) ^ 4 := by positivity
              linarith
      exact pow_le_pow_left₀ (tsum_nonneg (fun _ => norm_nonneg _)) hts 2
    have hvol : (MeasureTheory.volume (Set.Icc (1 : ℝ) (3 / 2))).toReal = 1 / 2 := by
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; norm_num
    calc (∫ y in Set.Icc (1 : ℝ) (3 / 2), (∑' n : ℕ, ‖sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖) ^ 2)
        ≤ ∫ _y in Set.Icc (1 : ℝ) (3 / 2), (64 * C4 * (Hmax / (d : ℝ)) ^ 4) ^ 2 :=
          MeasureTheory.setIntegral_mono_on hint_sq (integrableOn_const (hs := measure_Icc_lt_top.ne))
            measurableSet_Icc hpt_big
      _ = (1 / 2 : ℝ) * (64 * C4 * (Hmax / (d : ℝ)) ^ 4) ^ 2 := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, hvol]
      _ ≤ 1000000 * C4 ^ 2 * ((a : ℝ) * h / (d : ℝ)) := by
          have hr1 : Hmax / (d : ℝ) ≤ 1 := (div_le_one hd0).mpr (by linarith)
          have hr7 : (Hmax / (d : ℝ)) ^ 7 ≤ 1 := pow_le_one₀ (by positivity) hr1
          have hr8 : (Hmax / (d : ℝ)) ^ 8 ≤ Hmax / (d : ℝ) := by
            rw [show (8 : ℕ) = 7 + 1 by norm_num, pow_succ]
            exact mul_le_of_le_one_left (by positivity) hr7
          have hnn : 0 ≤ C4 ^ 2 * (Hmax / (d : ℝ)) := by positivity
          calc (1 / 2 : ℝ) * (64 * C4 * (Hmax / (d : ℝ)) ^ 4) ^ 2
              = 2048 * C4 ^ 2 * (Hmax / (d : ℝ)) ^ 8 := by ring
            _ ≤ 2048 * C4 ^ 2 * (Hmax / (d : ℝ)) := mul_le_mul_of_nonneg_left hr8 (by positivity)
            _ ≤ 1000000 * C4 ^ 2 * ((a : ℝ) * h / (d : ℝ)) := by unfold Hmax; linarith
  · -- Case `2 * a * h < d ≤ 2 * a * Y`: cover `[1, 3/2]` via `x = a * Y / y ∈ [(2/3) a Y, a Y]`!
    push Not at hdY
    let A0 : ℝ := (a : ℝ) * Y
    have hA0 : 0 < A0 := mul_pos ha0 hY0
    have hdA : (d : ℝ) ≤ 2 * A0 := by unfold A0; linarith
    obtain ⟨hG_meas, hG_le1, hGx_le⟩ := sf4_G_cover_integral hd0 hHmax0 hA0 hdA
    let G : ℝ → ℝ := sf4G d Hmax
    have hpt2 : ∀ y ∈ Set.Icc (1 : ℝ) (3 / 2),
        (∑' n : ℕ, ‖sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖) ^ 2 ≤
          2 * C4 ^ 2 * G ((a : ℝ) * Y / y) + 2 * (64 * C4) ^ 2 * (Hmax / (d : ℝ)) ^ 8 := by
      intro y hy
      have h1 := (hpt y hy).2
      have hsq := pow_le_pow_left₀ (tsum_nonneg (fun _ => norm_nonneg _)) h1 2
      have h2 : (C4 * (1 / (1 + |((a : ℝ) * Y / y) - (d : ℝ) * (round (((a : ℝ) * Y / y) / (d : ℝ)) : ℝ)| / Hmax) ^ 4 +
          64 * (Hmax / (d : ℝ)) ^ 4)) ^ 2 ≤
          2 * C4 ^ 2 * G ((a : ℝ) * Y / y) + 2 * (64 * C4) ^ 2 * (Hmax / (d : ℝ)) ^ 8 := by
        unfold G sf4G
        have hpow8 : (1 / (1 + |((a : ℝ) * Y / y) - (d : ℝ) * (round (((a : ℝ) * Y / y) / (d : ℝ)) : ℝ)| / Hmax) ^ 4) ^ 2 =
            1 / (1 + |((a : ℝ) * Y / y) - (d : ℝ) * (round (((a : ℝ) * Y / y) / (d : ℝ)) : ℝ)| / Hmax) ^ 8 := by
          rw [div_pow, one_pow, ← pow_mul]
        nlinarith [sq_nonneg (C4 * (1 / (1 + |((a : ℝ) * Y / y) - (d : ℝ) * (round (((a : ℝ) * Y / y) / (d : ℝ)) : ℝ)| / Hmax) ^ 4) -
            64 * C4 * (Hmax / (d : ℝ)) ^ 4), hpow8]
      exact hsq.trans h2
    have hG_int_x : IntegrableOn G (Set.Icc ((2 / 3 : ℝ) * A0) A0) :=
      Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne))
        hG_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall (fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hG_le1 x).1]; exact (hG_le1 x).2))
    have hpull : (∫ y in Set.Icc (1 : ℝ) (3 / 2), G (A0 / y)) ≤
        (9 / (4 * A0)) * ∫ x in Set.Icc ((2 / 3 : ℝ) * A0) A0, G x := by
      have himg : (fun y : ℝ => A0 / y) '' Set.Icc (1 : ℝ) (3 / 2) = Set.Icc ((2 / 3 : ℝ) * A0) A0 := by
        ext x; simp only [Set.mem_image, Set.mem_Icc]
        constructor
        · rintro ⟨y, ⟨hy1, hy32⟩, rfl⟩
          exact ⟨by rw [le_div_iff₀ (by linarith)]; nlinarith, div_le_self hA0.le hy1⟩
        · rintro ⟨hxlo, hxhi⟩
          have hx0 : 0 < x := by linarith
          refine ⟨A0 / x, ⟨(one_le_div hx0).mpr hxhi, (div_le_iff₀ hx0).mpr (by linarith)⟩, ?_⟩
          field_simp [hx0.ne']
      have hinj : Set.InjOn (fun y : ℝ => A0 / y) (Set.Icc (1 : ℝ) (3 / 2)) := by
        intro y₁ hy₁ y₂ hy₂ heq
        have hy₁0 : y₁ ≠ 0 := by linarith [hy₁.1]
        have hy₂0 : y₂ ≠ 0 := by linarith [hy₂.1]
        have h1 : A0 * y₂ = A0 * y₁ := (div_eq_div_iff hy₁0 hy₂0).mp heq
        exact (mul_left_cancel₀ hA0.ne' h1).symm
      have hderiv : ∀ y ∈ Set.Icc (1 : ℝ) (3 / 2),
          HasDerivWithinAt (fun y : ℝ => A0 / y) (-A0 / y ^ 2) (Set.Icc (1 : ℝ) (3 / 2)) y := by
        intro y hy
        have hy0 : y ≠ 0 := by linarith [hy.1]
        have hd1 := ((hasDerivAt_id y).inv hy0).const_mul A0
        have heq : (fun y : ℝ => A0 / y) = fun y => A0 * y⁻¹ := by ext t; rw [div_eq_mul_inv]
        rw [heq]
        refine (hd1.hasDerivWithinAt).congr_deriv ?_
        dsimp only [id]; ring
      have heq_int := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hderiv hinj G
      rw [himg] at heq_int
      have hGcomp_int : IntegrableOn (fun y => G (A0 / y)) (Set.Icc (1 : ℝ) (3 / 2)) :=
        Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne))
          (hG_meas.comp (measurable_const.div measurable_id)).aestronglyMeasurable
          (Filter.Eventually.of_forall (fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hG_le1 _).1]; exact (hG_le1 _).2))
      have hjac_int : IntegrableOn (fun y => |-A0 / y ^ 2| • G (A0 / y)) (Set.Icc (1 : ℝ) (3 / 2)) :=
        (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul (g := G)
          measurableSet_Icc hderiv hinj).mp (by rwa [himg])
      have hpt_jac : ∀ y ∈ Set.Icc (1 : ℝ) (3 / 2),
          G (A0 / y) ≤ (9 / (4 * A0)) * (|-A0 / y ^ 2| • G (A0 / y)) := by
        intro y hy
        have hy0 : 0 < y := by linarith [hy.1]
        have hy2 : y ^ 2 ≤ 9 / 4 := by nlinarith [hy.1, hy.2]
        rw [smul_eq_mul, abs_div, abs_neg, abs_of_pos hA0, abs_of_pos (sq_pos_of_pos hy0)]
        have h1 : (1 : ℝ) ≤ (9 / (4 * A0)) * (A0 / y ^ 2) := by
          have : (9 / (4 * A0)) * (A0 / y ^ 2) = (9 / 4) / y ^ 2 := by field_simp [hA0.ne', hy0.ne']
          rw [this, one_le_div (sq_pos_of_pos hy0)]; exact hy2
        calc G (A0 / y) = 1 * G (A0 / y) := (one_mul _).symm
          _ ≤ ((9 / (4 * A0)) * (A0 / y ^ 2)) * G (A0 / y) := mul_le_mul_of_nonneg_right h1 (hG_le1 _).1
          _ = (9 / (4 * A0)) * (A0 / y ^ 2 * G (A0 / y)) := by ring
      calc (∫ y in Set.Icc (1 : ℝ) (3 / 2), G (A0 / y))
          ≤ ∫ y in Set.Icc (1 : ℝ) (3 / 2), (9 / (4 * A0)) * (|-A0 / y ^ 2| • G (A0 / y)) :=
            MeasureTheory.setIntegral_mono_on hGcomp_int (hjac_int.const_mul _) measurableSet_Icc hpt_jac
        _ = (9 / (4 * A0)) * ∫ y in Set.Icc (1 : ℝ) (3 / 2), |-A0 / y ^ 2| • G (A0 / y) := integral_const_mul _ _
        _ = (9 / (4 * A0)) * ∫ x in Set.Icc ((2 / 3 : ℝ) * A0) A0, G x := by rw [heq_int]
    have hGy_le : (∫ y in Set.Icc (1 : ℝ) (3 / 2), G (A0 / y)) ≤ 45 * (Hmax / (d : ℝ)) := by
      have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
      calc (∫ y in Set.Icc (1 : ℝ) (3 / 2), G (A0 / y))
          ≤ (9 / (4 * A0)) * ((5 * A0 / (d : ℝ)) * (Real.pi * Hmax)) :=
            hpull.trans (mul_le_mul_of_nonneg_left hGx_le (by positivity))
        _ ≤ (9 / (4 * A0)) * ((5 * A0 / (d : ℝ)) * (4 * Hmax)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hpi4 hHmax0.le) (by positivity)) (by positivity)
        _ = 45 * (Hmax / (d : ℝ)) := by field_simp [hA0.ne', hd0.ne']; ring
    have hGcomp_int : IntegrableOn (fun y => G (A0 / y)) (Set.Icc (1 : ℝ) (3 / 2)) :=
      Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne))
        (hG_meas.comp (measurable_const.div measurable_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall (fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hG_le1 _).1]; exact (hG_le1 _).2))
    have hvol : (MeasureTheory.volume (Set.Icc (1 : ℝ) (3 / 2))).toReal = 1 / 2 := by
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; norm_num
    have hr8 : (Hmax / (d : ℝ)) ^ 8 ≤ Hmax / (d : ℝ) := by
      rw [show (8 : ℕ) = 7 + 1 by norm_num, pow_succ]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) ((div_le_one hd0).mpr (by linarith)))
    have hrhs_int : IntegrableOn (fun y : ℝ => 2 * C4 ^ 2 * G (A0 / y) + 2 * (64 * C4) ^ 2 * (Hmax / (d : ℝ)) ^ 8)
        (Set.Icc (1 : ℝ) (3 / 2)) :=
      (hGcomp_int.const_mul (2 * C4 ^ 2)).add (integrableOn_const (C := 2 * (64 * C4) ^ 2 * (Hmax / (d : ℝ)) ^ 8) (hs := measure_Icc_lt_top.ne))
    calc (∫ y in Set.Icc (1 : ℝ) (3 / 2), (∑' n : ℕ, ‖sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖) ^ 2)
        ≤ ∫ y in Set.Icc (1 : ℝ) (3 / 2),
            (2 * C4 ^ 2 * G (A0 / y) + 2 * (64 * C4) ^ 2 * (Hmax / (d : ℝ)) ^ 8) :=
          MeasureTheory.setIntegral_mono_on hint_sq hrhs_int measurableSet_Icc hpt2
      _ = 2 * C4 ^ 2 * (∫ y in Set.Icc (1 : ℝ) (3 / 2), G (A0 / y)) +
            (1 / 2 : ℝ) * (2 * (64 * C4) ^ 2 * (Hmax / (d : ℝ)) ^ 8) := by
          rw [MeasureTheory.integral_add (hGcomp_int.const_mul _) (integrableOn_const (hs := measure_Icc_lt_top.ne)),
            integral_const_mul, MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, hvol]
      _ ≤ 2 * C4 ^ 2 * (45 * (Hmax / (d : ℝ))) + (1 / 2 : ℝ) * (2 * (64 * C4) ^ 2 * (Hmax / (d : ℝ))) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hGy_le (by positivity))
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr8 (by positivity)) (by norm_num))
      _ ≤ 1000000 * C4 ^ 2 * ((a : ℝ) * h / (d : ℝ)) := by
          unfold Hmax
          have hnn : 0 ≤ C4 ^ 2 * ((a : ℝ) * h / (d : ℝ)) := by positivity
          linarith [show 2 * C4 ^ 2 * (45 * ((a : ℝ) * h / (d : ℝ))) +
              (1 / 2 : ℝ) * (2 * (64 * C4) ^ 2 * ((a : ℝ) * h / (d : ℝ))) =
              4186 * (C4 ^ 2 * ((a : ℝ) * h / (d : ℝ))) by ring,
            show 1000000 * C4 ^ 2 * ((a : ℝ) * h / (d : ℝ)) =
              1000000 * (C4 ^ 2 * ((a : ℝ) * h / (d : ℝ))) by ring]

end
end Conjectures.TriangleLogSaving.SF4V2
