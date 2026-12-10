import Mathlib
import Conjectures.TwinPrimes.GouQualitativeRatiosSquareIntervals.ZetaBounds

open Complex Filter MeasureTheory Set
open scoped Topology Interval

noncomputable section

namespace GouQualitativeRatiosSquareIntervals

open AnalyticNumberTheory.AnalyticTools.Gamma
open AnalyticNumberTheory.DirichletSeries
open AnalyticNumberTheory.RiemannZeta

def Pfn (p : ℕ) (z : ℂ) : ℂ :=
  (p : ℂ) ^ (-1 - z)

def Afn (a b c d : ℂ) : ℂ :=
  ∏' p : ℕ, if Nat.Prime p then
    ((1 - Pfn p (c + d)) * (1 - Pfn p (b + c) - Pfn p (a + d) + Pfn p (c + d))) /
      ((1 - Pfn p (b + c)) * (1 - Pfn p (a + d))) else 1

def Yfn (a b c d : ℂ) : ℂ :=
  riemannZeta (1 + a + b) * riemannZeta (1 + c + d) *
    riemannZetaInv (1 + a + d) * riemannZetaInv (1 + b + c) * Afn a b c d

def Zfn (a : ℂ) (x : ℝ) : ℂ :=
  riemannZeta (1 / 2 + a + (x : ℂ) * I)

/-- Raw qualitative Ratios main term `raw Q a b u v`. -/
def rawFn (Q : ℝ) (a b u v : ℂ) : ℂ :=
  let w := a + b + u + v
  (Q : ℂ) * Yfn (a + u) (b + v) a b +
    (2 * (Real.pi : ℂ)) ^ w * (Q : ℂ) ^ (1 - w) / (1 - w) * Yfn (-b - v) (-a - u) a b

/-- Qualitative Ratios hypothesis `R` from the frozen target statement. -/
def QualRatiosHyp : Prop :=
  ∀ A ε : ℝ, 0 < A → 0 < ε → ∃ Q₀ : ℝ, 2 ≤ Q₀ ∧
    ∀ Q : ℝ, Q₀ ≤ Q → ∀ a b u v : ℂ,
      1 / Real.log Q ≤ a.re → a.re ≤ 8 / Real.log Q →
      1 / Real.log Q ≤ b.re → b.re ≤ 8 / Real.log Q →
      |a.im| ≤ A * Real.log Q → |b.im| ≤ A * Real.log Q → ‖u‖ ≤ 1 / 100 → ‖v‖ ≤ 1 / 100 →
      let f := fun x : ℝ ↦ Zfn (a + u) x * Zfn (b + v) (-x) / (Zfn a x * Zfn b (-x))
      ∃ m : ℂ,
        (if a + b + u + v = 0 then Filter.Tendsto (fun z ↦ rawFn Q a b z v) (nhdsWithin u {u}ᶜ) (nhds m)
          else m = rawFn Q a b u v) ∧
        IntervalIntegrable f volume 0 Q ∧
        ‖(∫ x in (0 : ℝ)..Q, f x) - m‖ ≤ ε * Q

/-- First main-term Dirichlet series `M₁(δ, τ) = ∑_{k ≥ 1} Λ(k)^2 k^{-(1 + 2δ + iτ)}`. -/
def M1 (δ τ : ℝ) : ℂ :=
  ∑' k : ℕ, ((ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 : ℂ) *
    (k : ℂ) ^ (-((1 + 2 * δ : ℝ) : ℂ) - (τ : ℂ) * I)

/-- Second main-term coefficient `M₂(δ, τ) = ζ(1 - 2δ - iτ) ζ(1 + 2δ + iτ) A(-δ, -δ - iτ, δ + iτ, δ)`. -/
def M2 (δ τ : ℝ) : ℂ :=
  riemannZeta (1 - 2 * (δ : ℂ) - (τ : ℂ) * I) *
  riemannZeta (1 + 2 * (δ : ℂ) + (τ : ℂ) * I) *
  Afn (-(δ : ℂ)) (-(δ : ℂ) - (τ : ℂ) * I) ((δ : ℂ) + (τ : ℂ) * I) (δ : ℂ)

/-- Single Cauchy derivative operator `(1 / (2π)) ∫_0^{2π} f(r e^{iθ}) / (r e^{iθ}) dθ`. -/
def cauchyDeriv (r : ℝ) (f : ℂ → ℂ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) *
    ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), f (circleMap 0 r θ) / circleMap 0 r θ

/-- Double Cauchy mixed derivative operator at `(0, 0)`. -/
def cauchyMixed (r : ℝ) (F : ℂ → ℂ → ℂ) : ℂ :=
  cauchyDeriv r fun u ↦ cauchyDeriv r fun v ↦ F u v

/-- `cauchyDeriv r f = deriv f 0` for `f` differentiable on `closedBall 0 r`. -/
theorem cauchyDeriv_eq_deriv_zero {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 r)) :
    cauchyDeriv r f = deriv f 0 := by
  have hc := hf.circleIntegral_one_div_sub_center_pow_smul hr 1 (c := 0)
  rw [Nat.factorial_one, Nat.cast_one, div_one, iteratedDeriv_one] at hc
  have hci : (∮ z in C((0 : ℂ), r), (1 / (z - 0) ^ (1 + 1)) • f z) =
      I * ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), f (circleMap 0 r θ) / circleMap 0 r θ := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hcm_ne : circleMap (0 : ℂ) r θ ≠ 0 := by
      simp [circleMap, hr.ne', Complex.exp_ne_zero]
    rw [deriv_circleMap, smul_eq_mul, smul_eq_mul, sub_zero, one_div]
    have hder : circleMap (0 : ℂ) r θ * I = I * circleMap (0 : ℂ) r θ := mul_comm _ _
    field_simp [hcm_ne]
  rw [hci, smul_eq_mul] at hc
  have h2piI : (2 * Real.pi : ℂ) * I ≠ 0 := by
    have : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
    exact mul_ne_zero this Complex.I_ne_zero
  unfold cauchyDeriv
  apply mul_left_cancel₀ h2piI
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  calc (2 * Real.pi : ℂ) * I * ((1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap 0 r θ) / circleMap 0 r θ)
      = I * ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap 0 r θ) / circleMap 0 r θ := by
        field_simp [h2pi]
    _ = 2 * Real.pi * I * deriv f 0 := hc

/-- `cauchyDeriv r f = 0` if `f` is constant. -/
theorem cauchyDeriv_const {r : ℝ} (hr : 0 < r) (c : ℂ) :
    cauchyDeriv r (fun _ ↦ c) = 0 := by
  rw [cauchyDeriv_eq_deriv_zero hr (differentiableOn_const c), deriv_const]

/-- Norm bound for `cauchyDeriv`: `‖cauchyDeriv r f‖ ≤ M / r` if `‖f z‖ ≤ M` on `sphere 0 r`. -/
theorem norm_cauchyDeriv_le {r M : ℝ} (hr : 0 < r) (_hM : 0 ≤ M) {f : ℂ → ℂ}
    (hf : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖f z‖ ≤ M) :
    ‖cauchyDeriv r f‖ ≤ M / r := by
  unfold cauchyDeriv
  rw [norm_mul, norm_div, norm_one, Complex.norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hpt : ∀ θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
      ‖f (circleMap 0 r θ) / circleMap 0 r θ‖ ≤ M / r := by
    intro θ _
    rw [norm_div, norm_circleMap_zero, abs_of_pos hr]
    have hmem : circleMap (0 : ℂ) r θ ∈ Metric.sphere (0 : ℂ) r := by
      simp [norm_circleMap_zero, abs_of_pos hr]
    exact div_le_div_of_nonneg_right (hf _ hmem) hr.le
  have hni := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [sub_zero, abs_of_pos (mul_pos two_pos Real.pi_pos)] at hni
  have h2pi : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  calc 1 / (2 * Real.pi) * ‖∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap 0 r θ) / circleMap 0 r θ‖
      ≤ 1 / (2 * Real.pi) * (M / r * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hni (by positivity)
    _ = M / r := by field_simp [h2pi.ne']

/-- Norm bound for `cauchyMixed`: `‖cauchyMixed r F‖ ≤ M / r ^ 2`. -/
theorem norm_cauchyMixed_le {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M) {F : ℂ → ℂ → ℂ}
    (hF : ∀ u ∈ Metric.sphere (0 : ℂ) r, ∀ v ∈ Metric.sphere (0 : ℂ) r, ‖F u v‖ ≤ M) :
    ‖cauchyMixed r F‖ ≤ M / r ^ 2 := by
  unfold cauchyMixed
  have hinner : ∀ u ∈ Metric.sphere (0 : ℂ) r, ‖cauchyDeriv r (fun v ↦ F u v)‖ ≤ M / r :=
    fun u hu ↦ norm_cauchyDeriv_le hr hM fun v hv ↦ hF u hu v hv
  calc ‖cauchyDeriv r (fun u ↦ cauchyDeriv r (fun v ↦ F u v))‖
      ≤ (M / r) / r := norm_cauchyDeriv_le hr (div_nonneg hM hr.le) hinner
    _ = M / r ^ 2 := by rw [div_div, sq]

/-- Congruence of `cauchyDeriv` on `sphere 0 r`. -/
theorem cauchyDeriv_congr {r : ℝ} (hr : 0 < r) {f g : ℂ → ℂ}
    (h : ∀ z ∈ Metric.sphere (0 : ℂ) r, f z = g z) :
    cauchyDeriv r f = cauchyDeriv r g := by
  unfold cauchyDeriv
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hmem : circleMap (0 : ℂ) r θ ∈ Metric.sphere (0 : ℂ) r := by
    simp [norm_circleMap_zero, abs_of_pos hr]
  rw [h _ hmem]

/-- Double Cauchy mixed derivative operator with independent radii `r₁, r₂` (differentiating in `u` then `v`). -/
def cauchyMixed2 (r₁ r₂ : ℝ) (F : ℂ → ℂ → ℂ) : ℂ :=
  cauchyDeriv r₂ fun v ↦ cauchyDeriv r₁ fun u ↦ F u v

/-- Norm bound for `cauchyMixed2`: `‖cauchyMixed2 r₁ r₂ F‖ ≤ M / (r₁ * r₂)`. -/
theorem norm_cauchyMixed2_le {r₁ r₂ M : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hM : 0 ≤ M)
    {F : ℂ → ℂ → ℂ}
    (hF : ∀ u ∈ Metric.sphere (0 : ℂ) r₁, ∀ v ∈ Metric.sphere (0 : ℂ) r₂, ‖F u v‖ ≤ M) :
    ‖cauchyMixed2 r₁ r₂ F‖ ≤ M / (r₁ * r₂) := by
  unfold cauchyMixed2
  have hinner : ∀ v ∈ Metric.sphere (0 : ℂ) r₂, ‖cauchyDeriv r₁ (fun u ↦ F u v)‖ ≤ M / r₁ :=
    fun v hv ↦ norm_cauchyDeriv_le hr₁ hM fun u hu ↦ hF u hu v hv
  calc ‖cauchyDeriv r₂ (fun v ↦ cauchyDeriv r₁ (fun u ↦ F u v))‖
      ≤ (M / r₁) / r₂ := norm_cauchyDeriv_le hr₂ (div_nonneg hM hr₁.le) hinner
    _ = M / (r₁ * r₂) := by rw [div_div]

/-- Congruence of `cauchyMixed2` on `sphere 0 r₁ × sphere 0 r₂`. -/
theorem cauchyMixed2_congr {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) {F G : ℂ → ℂ → ℂ}
    (h : ∀ u ∈ Metric.sphere (0 : ℂ) r₁, ∀ v ∈ Metric.sphere (0 : ℂ) r₂, F u v = G u v) :
    cauchyMixed2 r₁ r₂ F = cauchyMixed2 r₁ r₂ G := by
  unfold cauchyMixed2
  exact cauchyDeriv_congr hr₂ fun v hv ↦ cauchyDeriv_congr hr₁ fun u hu ↦ h u hu v hv

/-- Additivity of `cauchyDeriv` on continuous functions on `sphere 0 r`. -/
theorem cauchyDeriv_add {r : ℝ} (hr : 0 < r) {f g : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.sphere 0 r)) (hg : ContinuousOn g (Metric.sphere 0 r)) :
    cauchyDeriv r (fun z ↦ f z + g z) = cauchyDeriv r f + cauchyDeriv r g := by
  have hcm_cont : Continuous (circleMap (0 : ℂ) r) := continuous_circleMap 0 r
  have hcm_ne : ∀ θ : ℝ, circleMap (0 : ℂ) r θ ≠ 0 := fun θ ↦ by
    simp [circleMap, hr.ne', Complex.exp_ne_zero]
  have hmem : ∀ θ : ℝ, circleMap (0 : ℂ) r θ ∈ Metric.sphere (0 : ℂ) r := fun θ ↦ by
    simp [norm_circleMap_zero, abs_of_pos hr]
  have hf_int : IntervalIntegrable (fun θ ↦ f (circleMap 0 r θ) / circleMap 0 r θ) volume 0 (2 * Real.pi) :=
    ((hf.comp hcm_cont.continuousOn fun θ _ ↦ hmem θ).div hcm_cont.continuousOn
      fun θ _ ↦ hcm_ne θ).intervalIntegrable
  have hg_int : IntervalIntegrable (fun θ ↦ g (circleMap 0 r θ) / circleMap 0 r θ) volume 0 (2 * Real.pi) :=
    ((hg.comp hcm_cont.continuousOn fun θ _ ↦ hmem θ).div hcm_cont.continuousOn
      fun θ _ ↦ hcm_ne θ).intervalIntegrable
  unfold cauchyDeriv
  have hpt : ∀ θ : ℝ, (f (circleMap 0 r θ) + g (circleMap 0 r θ)) / circleMap 0 r θ =
      f (circleMap 0 r θ) / circleMap 0 r θ + g (circleMap 0 r θ) / circleMap 0 r θ :=
    fun θ ↦ add_div _ _ _
  simp_rw [hpt]
  rw [intervalIntegral.integral_add hf_int hg_int, mul_add]

theorem cauchyDeriv_sub {r : ℝ} (hr : 0 < r) {f g : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.sphere 0 r)) (hg : ContinuousOn g (Metric.sphere 0 r)) :
    cauchyDeriv r (fun z ↦ f z - g z) = cauchyDeriv r f - cauchyDeriv r g := by
  have hg' : ContinuousOn (fun z ↦ -g z) (Metric.sphere 0 r) := hg.neg
  have h := cauchyDeriv_add hr hf hg'
  have hneg : cauchyDeriv r (fun z ↦ -g z) = -cauchyDeriv r g := by
    unfold cauchyDeriv
    simp_rw [neg_div]
    rw [intervalIntegral.integral_neg, mul_neg]
  simpa [sub_eq_add_neg, hneg] using h

theorem cauchyDeriv_const_mul {r : ℝ} (c : ℂ) (f : ℂ → ℂ) :
    cauchyDeriv r (fun z ↦ c * f z) = c * cauchyDeriv r f := by
  unfold cauchyDeriv
  simp_rw [mul_div_assoc]
  rw [intervalIntegral.integral_const_mul]
  ring

theorem cauchyMixed_sub {r : ℝ} (hr : 0 < r) {F G : ℂ → ℂ → ℂ}
    (hF : ContinuousOn (fun p : ℂ × ℂ ↦ F p.1 p.2) (Metric.sphere (0 : ℂ) r ×ˢ Metric.sphere (0 : ℂ) r))
    (hG : ContinuousOn (fun p : ℂ × ℂ ↦ G p.1 p.2) (Metric.sphere (0 : ℂ) r ×ˢ Metric.sphere (0 : ℂ) r)) :
    cauchyMixed r (fun u v ↦ F u v - G u v) = cauchyMixed r F - cauchyMixed r G := by
  have hinner : ∀ u ∈ Metric.sphere (0 : ℂ) r,
      cauchyDeriv r (fun v ↦ F u v - G u v) = cauchyDeriv r (F u) - cauchyDeriv r (G u) := by
    intro u hu
    exact cauchyDeriv_sub hr
      (hF.comp (continuousOn_const.prodMk continuousOn_id) fun v hv ↦ ⟨hu, hv⟩)
      (hG.comp (continuousOn_const.prodMk continuousOn_id) fun v hv ↦ ⟨hu, hv⟩)
  have hcont_c (H : ℂ → ℂ → ℂ)
      (hH : ContinuousOn (fun p : ℂ × ℂ ↦ H p.1 p.2) (Metric.sphere (0 : ℂ) r ×ˢ Metric.sphere (0 : ℂ) r)) :
      ContinuousOn (fun u ↦ cauchyDeriv r (H u)) (Metric.sphere (0 : ℂ) r) := by
    unfold cauchyDeriv
    refine continuousOn_const.mul ?_
    have hcm_cont : Continuous (circleMap (0 : ℂ) r) := continuous_circleMap 0 r
    have hcm_ne : ∀ θ : ℝ, circleMap (0 : ℂ) r θ ≠ 0 := fun θ ↦ by
      simp [circleMap, hr.ne', Complex.exp_ne_zero]
    have hmem : ∀ θ : ℝ, circleMap (0 : ℂ) r θ ∈ Metric.sphere (0 : ℂ) r := fun θ ↦ by
      simp [norm_circleMap_zero, abs_of_pos hr]
    let K : ℂ × ℝ → ℂ := fun p ↦ H p.1 (circleMap 0 r p.2) / circleMap 0 r p.2
    have hjoint : ContinuousOn K (Metric.sphere (0 : ℂ) r ×ˢ Set.Icc 0 (2 * Real.pi)) := by
      have h1 : ContinuousOn (fun p : ℂ × ℝ ↦ H p.1 (circleMap 0 r p.2))
          (Metric.sphere (0 : ℂ) r ×ˢ Set.Icc 0 (2 * Real.pi)) :=
        hH.comp (continuousOn_fst.prodMk (hcm_cont.comp continuous_snd).continuousOn)
          fun p hp ↦ ⟨hp.1, hmem p.2⟩
      exact h1.div (hcm_cont.comp continuous_snd).continuousOn fun p _ ↦ hcm_ne p.2
    obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) r |>.prod isCompact_Icc).exists_bound_of_continuousOn hjoint
    have hcont_set : ContinuousOn
        (fun u : ℂ ↦ ∫ θ : ℝ in Set.Ioc 0 (2 * Real.pi), K (u, θ))
        (Metric.sphere (0 : ℂ) r) := by
      refine MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ M) ?_ ?_ ?_ ?_
      · intro u hu
        have hcu : ContinuousOn (fun θ : ℝ ↦ K (u, θ)) (Set.Icc 0 (2 * Real.pi)) :=
          hjoint.comp (continuousOn_const.prodMk continuousOn_id) fun θ hθ ↦ ⟨hu, hθ⟩
        exact (hcu.aestronglyMeasurable measurableSet_Icc).mono_set Set.Ioc_subset_Icc_self
      · intro u hu
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
        exact hM (u, θ) ⟨hu, Set.Ioc_subset_Icc_self hθ⟩
      · exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
        exact hjoint.comp (continuousOn_id.prodMk continuousOn_const)
          fun u hu ↦ ⟨hu, Set.Ioc_subset_Icc_self hθ⟩
    have heq_int : (fun u : ℂ ↦ ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), H u (circleMap 0 r θ) / circleMap 0 r θ) =
        (fun u : ℂ ↦ ∫ θ : ℝ in Set.Ioc 0 (2 * Real.pi), K (u, θ)) := by
      ext u
      exact intervalIntegral.integral_of_le (mul_pos two_pos Real.pi_pos).le
    rw [heq_int]
    exact hcont_set
  unfold cauchyMixed
  rw [cauchyDeriv_congr hr hinner]
  exact cauchyDeriv_sub hr (hcont_c F hF) (hcont_c G hG)

/-- Additivity of `cauchyMixed` for products `F * G` when `F u 0 = 1` and `G u 0 = 1`. -/
theorem cauchyMixed_mul_of_eq_one_right {r : ℝ} (hr : 0 < r) {F G : ℂ → ℂ → ℂ}
    (hFv : ∀ u ∈ Metric.sphere (0 : ℂ) r, DifferentiableOn ℂ (fun v ↦ F u v) (Metric.closedBall 0 r))
    (hGv : ∀ u ∈ Metric.sphere (0 : ℂ) r, DifferentiableOn ℂ (fun v ↦ G u v) (Metric.closedBall 0 r))
    (hFc : ContinuousOn (fun u ↦ deriv (fun v ↦ F u v) 0) (Metric.sphere 0 r))
    (hGc : ContinuousOn (fun u ↦ deriv (fun v ↦ G u v) 0) (Metric.sphere 0 r))
    (hF0 : ∀ u ∈ Metric.sphere (0 : ℂ) r, F u 0 = 1)
    (hG0 : ∀ u ∈ Metric.sphere (0 : ℂ) r, G u 0 = 1) :
    cauchyMixed r (fun u v ↦ F u v * G u v) = cauchyMixed r F + cauchyMixed r G := by
  have hinner (u : ℂ) (hu : u ∈ Metric.sphere (0 : ℂ) r) :
      cauchyDeriv r (fun v ↦ F u v * G u v) =
      deriv (fun v ↦ F u v) 0 + deriv (fun v ↦ G u v) 0 := by
    have hprod : DifferentiableOn ℂ (fun v ↦ F u v * G u v) (Metric.closedBall 0 r) :=
      fun v hv ↦ (hFv u hu v hv).mul (hGv u hu v hv)
    rw [cauchyDeriv_eq_deriv_zero hr hprod]
    have hFd : DifferentiableAt ℂ (fun v ↦ F u v) 0 :=
      (hFv u hu).differentiableAt (Metric.closedBall_mem_nhds 0 hr)
    have hGd : DifferentiableAt ℂ (fun v ↦ G u v) 0 :=
      (hGv u hu).differentiableAt (Metric.closedBall_mem_nhds 0 hr)
    rw [deriv_fun_mul hFd hGd, hF0 u hu, hG0 u hu, mul_one, one_mul]
  have hcongr : cauchyMixed r (fun u v ↦ F u v * G u v) =
      cauchyDeriv r (fun u ↦ deriv (fun v ↦ F u v) 0 + deriv (fun v ↦ G u v) 0) :=
    cauchyDeriv_congr hr hinner
  have hF_eq : cauchyMixed r F = cauchyDeriv r (fun u ↦ deriv (fun v ↦ F u v) 0) :=
    cauchyDeriv_congr hr fun u hu ↦ cauchyDeriv_eq_deriv_zero hr (hFv u hu)
  have hG_eq : cauchyMixed r G = cauchyDeriv r (fun u ↦ deriv (fun v ↦ G u v) 0) :=
    cauchyDeriv_congr hr fun u hu ↦ cauchyDeriv_eq_deriv_zero hr (hGv u hu)
  rw [hcongr, cauchyDeriv_add hr hFc hGc, ← hF_eq, ← hG_eq]

/-- For a product `f₁(u) * f₂(v) * H(u, v)` with `f₁(0) = f₂(0) = 0`, `cauchyMixed` extracts
`deriv f₁ 0 * deriv f₂ 0 * H 0 0`. -/
theorem cauchyMixed_vanish_mul {r : ℝ} (hr : 0 < r) {f₁ f₂ : ℂ → ℂ} {H : ℂ → ℂ → ℂ}
    (hf₁ : DifferentiableOn ℂ f₁ (Metric.closedBall 0 r))
    (hf₂ : DifferentiableOn ℂ f₂ (Metric.closedBall 0 r))
    (hHu : DifferentiableOn ℂ (fun u ↦ H u 0) (Metric.closedBall 0 r))
    (hHv : ∀ u ∈ Metric.sphere (0 : ℂ) r, DifferentiableOn ℂ (fun v ↦ H u v) (Metric.closedBall 0 r))
    (h10 : f₁ 0 = 0) (h20 : f₂ 0 = 0) :
    cauchyMixed r (fun u v ↦ f₁ u * f₂ v * H u v) = deriv f₁ 0 * deriv f₂ 0 * H 0 0 := by
  have hinner (u : ℂ) (hu : u ∈ Metric.sphere (0 : ℂ) r) :
      cauchyDeriv r (fun v ↦ f₁ u * f₂ v * H u v) = f₁ u * deriv f₂ 0 * H u 0 := by
    have hd : DifferentiableOn ℂ (fun v ↦ f₁ u * f₂ v * H u v) (Metric.closedBall 0 r) :=
      ((differentiableOn_const (f₁ u)).mul hf₂).mul (hHv u hu)
    rw [cauchyDeriv_eq_deriv_zero hr hd]
    have hd2 : DifferentiableAt ℂ f₂ 0 := hf₂.differentiableAt (Metric.closedBall_mem_nhds 0 hr)
    have hdH : DifferentiableAt ℂ (fun v ↦ H u v) 0 :=
      (hHv u hu).differentiableAt (Metric.closedBall_mem_nhds 0 hr)
    have hmul : HasDerivAt (fun v ↦ f₁ u * f₂ v * H u v)
        ((f₁ u * deriv f₂ 0) * H u 0 + (f₁ u * f₂ 0) * deriv (fun v ↦ H u v) 0) 0 :=
      ((hd2.hasDerivAt.const_mul (f₁ u)).mul hdH.hasDerivAt)
    rw [hmul.deriv, h20, mul_zero, zero_mul, add_zero]
  have hcongr : cauchyMixed r (fun u v ↦ f₁ u * f₂ v * H u v) =
      cauchyDeriv r (fun u ↦ f₁ u * deriv f₂ 0 * H u 0) :=
    cauchyDeriv_congr hr hinner
  rw [hcongr]
  have hd_u : DifferentiableOn ℂ (fun u ↦ f₁ u * deriv f₂ 0 * H u 0) (Metric.closedBall 0 r) :=
    (hf₁.mul (differentiableOn_const (deriv f₂ 0))).mul hHu
  rw [cauchyDeriv_eq_deriv_zero hr hd_u]
  have hd1 : DifferentiableAt ℂ f₁ 0 := hf₁.differentiableAt (Metric.closedBall_mem_nhds 0 hr)
  have hdH0 : DifferentiableAt ℂ (fun u ↦ H u 0) 0 :=
    hHu.differentiableAt (Metric.closedBall_mem_nhds 0 hr)
  have hmul : HasDerivAt (fun u ↦ f₁ u * deriv f₂ 0 * H u 0)
      ((deriv f₁ 0 * deriv f₂ 0) * H 0 0 + (f₁ 0 * deriv f₂ 0) * deriv (fun u ↦ H u 0) 0) 0 :=
    ((hd1.hasDerivAt.mul_const (deriv f₂ 0)).mul hdH0.hasDerivAt)
  rw [hmul.deriv, h10, zero_mul, zero_mul, add_zero]

/-- Uniform bound on `‖Pfn p z‖ = p ^ (-1 - z.re)` for prime `p ≥ 2`. -/
theorem norm_Pfn_eq {p : ℕ} (hp : 0 < p) (z : ℂ) :
    ‖Pfn p z‖ = (p : ℝ) ^ (-1 - z.re) := by
  unfold Pfn
  rw [Complex.norm_natCast_cpow_of_pos hp]
  simp

/-- Summability of `p ↦ (p : ℝ) ^ (-α)` for `α > 1`. -/
theorem summable_rpow_neg {α : ℝ} (hα : 1 < α) :
    Summable fun p : ℕ ↦ (p : ℝ) ^ (-α) := by
  have h := Real.summable_nat_rpow_inv.mpr hα
  refine h.congr fun p ↦ ?_
  rw [Real.rpow_neg (Nat.cast_nonneg p)]

/-- Prime Euler factor for `Yfn (a+u) (b+v) a b` with `s = 1 + a + b`. -/
def cTerm (s : ℂ) (p : ℕ) (u v : ℂ) : ℂ :=
  if p.Prime then
    (p : ℂ) ^ (-s) * (1 - (p : ℂ) ^ (-u)) * (1 - (p : ℂ) ^ (-v)) / (1 - (p : ℂ) ^ (-s - u - v))
  else 0

theorem norm_cTerm_le {s u v : ℂ} {δ : ℝ} (hδ : 0 < δ) (hs : 1 + 2 * δ ≤ s.re)
    (hu : ‖u‖ ≤ 3 * δ / 4) (hv : ‖v‖ ≤ 3 * δ / 4) (p : ℕ) :
    ‖cTerm s p u v‖ ≤ 18 * (p : ℝ) ^ (-(1 + δ / 2)) := by
  unfold cTerm
  split_ifs with hp
  · have hp2 : 2 ≤ p := hp.two_le
    have hppos : 0 < p := hp.pos
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have hre_u : |u.re| ≤ 3 * δ / 4 := (Complex.abs_re_le_norm u).trans hu
    have hre_v : |v.re| ≤ 3 * δ / 4 := (Complex.abs_re_le_norm v).trans hv
    have h1 : ‖(p : ℂ) ^ (-s)‖ ≤ (p : ℝ) ^ (-(1 + 2 * δ)) := by
      rw [Complex.norm_natCast_cpow_of_pos hppos]
      have hre : (-s).re ≤ -(1 + 2 * δ) := by simp; linarith
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hre
    have h2 : ‖1 - (p : ℂ) ^ (-u)‖ ≤ 2 * (p : ℝ) ^ (3 * δ / 4) := by
      calc ‖1 - (p : ℂ) ^ (-u)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-u)‖ := norm_sub_le _ _
        _ = 1 + (p : ℝ) ^ (-u.re) := by rw [norm_one, Complex.norm_natCast_cpow_of_pos hppos]; simp
        _ ≤ (p : ℝ) ^ (3 * δ / 4) + (p : ℝ) ^ (3 * δ / 4) := by
            have ha1 : (1 : ℝ) ≤ (p : ℝ) ^ (3 * δ / 4) := Real.one_le_rpow (by linarith) (by linarith)
            have ha2 : (p : ℝ) ^ (-u.re) ≤ (p : ℝ) ^ (3 * δ / 4) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [(abs_le.mp hre_u).1])
            linarith
        _ = 2 * (p : ℝ) ^ (3 * δ / 4) := by ring
    have h3 : ‖1 - (p : ℂ) ^ (-v)‖ ≤ 2 * (p : ℝ) ^ (3 * δ / 4) := by
      calc ‖1 - (p : ℂ) ^ (-v)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-v)‖ := norm_sub_le _ _
        _ = 1 + (p : ℝ) ^ (-v.re) := by rw [norm_one, Complex.norm_natCast_cpow_of_pos hppos]; simp
        _ ≤ (p : ℝ) ^ (3 * δ / 4) + (p : ℝ) ^ (3 * δ / 4) := by
            have ha1 : (1 : ℝ) ≤ (p : ℝ) ^ (3 * δ / 4) := Real.one_le_rpow (by linarith) (by linarith)
            have ha2 : (p : ℝ) ^ (-v.re) ≤ (p : ℝ) ^ (3 * δ / 4) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [(abs_le.mp hre_v).1])
            linarith
        _ = 2 * (p : ℝ) ^ (3 * δ / 4) := by ring
    have hden_ge : 1 / 2 ≤ ‖1 - (p : ℂ) ^ (-s - u - v)‖ := by
      have hsub : ‖(p : ℂ) ^ (-s - u - v)‖ ≤ 1 / 2 := by
        rw [Complex.norm_natCast_cpow_of_pos hppos]
        have hre : (-s - u - v).re ≤ -1 := by
          simp; linarith [(abs_le.mp hre_u).1, (abs_le.mp hre_v).1]
        calc (p : ℝ) ^ (-s - u - v).re ≤ (p : ℝ) ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) hre
          _ = (p : ℝ)⁻¹ := Real.rpow_neg_one _
          _ ≤ 2⁻¹ := inv_anti₀ two_pos hpR
          _ = 1 / 2 := by norm_num
      have htri : ‖(1 : ℂ)‖ - ‖(p : ℂ) ^ (-s - u - v)‖ ≤ ‖1 - (p : ℂ) ^ (-s - u - v)‖ :=
        norm_sub_norm_le _ _
      rw [norm_one] at htri
      linarith
    rw [norm_div, norm_mul, norm_mul]
    calc ‖(p : ℂ) ^ (-s)‖ * ‖1 - (p : ℂ) ^ (-u)‖ * ‖1 - (p : ℂ) ^ (-v)‖ / ‖1 - (p : ℂ) ^ (-s - u - v)‖
        ≤ ((p : ℝ) ^ (-(1 + 2 * δ)) * (2 * (p : ℝ) ^ (3 * δ / 4)) * (2 * (p : ℝ) ^ (3 * δ / 4))) / (1 / 2) :=
          div_le_div₀ (by positivity)
            (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h3 (norm_nonneg _) (by positivity))
            (by norm_num) hden_ge
      _ = 8 * ((p : ℝ) ^ (-(1 + 2 * δ)) * (p : ℝ) ^ (3 * δ / 4) * (p : ℝ) ^ (3 * δ / 4)) := by ring
      _ = 8 * (p : ℝ) ^ (-(1 + δ / 2)) := by
          rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
          congr 2; ring
      _ ≤ 18 * (p : ℝ) ^ (-(1 + δ / 2)) := by gcongr; norm_num
  · simp only [norm_zero]
    positivity

/-- Euler product identity for `Yfn (a+u) (b+v) a b` in the region of absolute convergence. -/
theorem Yfn_first_eq_tprod {a b u v : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (ha : a.re = δ) (hb : b.re = δ) (hu : ‖u‖ ≤ 3 * δ / 4) (hv : ‖v‖ ≤ 3 * δ / 4) :
    Yfn (a + u) (b + v) a b = ∏' p : ℕ, (1 + cTerm (1 + a + b) p u v) := by
  set s : ℂ := 1 + a + b
  have hs_re : s.re = 1 + 2 * δ := by dsimp [s]; simp [ha, hb]; ring
  have hre_u : |u.re| ≤ 3 * δ / 4 := (Complex.abs_re_le_norm u).trans hu
  have hre_v : |v.re| ≤ 3 * δ / 4 := (Complex.abs_re_le_norm v).trans hv
  have h1 : 1 < (s + u + v).re := by simp [hs_re]; linarith [(abs_le.mp hre_u).1, (abs_le.mp hre_v).1]
  have h2 : 1 < s.re := by linarith
  have h3 : 1 < (s + u).re := by simp [hs_re]; linarith [(abs_le.mp hre_u).1]
  have h4 : 1 < (s + v).re := by simp [hs_re]; linarith [(abs_le.mp hre_v).1]
  -- Helper: riemannZeta z as a HasProd over ℕ with if p.Prime
  have hzeta_hp (z : ℂ) (hz : 1 < z.re) :
      HasProd (fun p : ℕ ↦ if p.Prime then (1 - (p : ℂ) ^ (-z))⁻¹ else 1) (riemannZeta z) := by
    have h0 : HasProd ((fun p : ℕ ↦ (1 - (p : ℂ) ^ (-z))⁻¹) ∘ (Subtype.val : {p : ℕ | p.Prime} → ℕ))
        (riemannZeta z) := AnalyticNumberTheory.DirichletSeries.riemannZeta_eulerProduct_hasProd hz
    have hsub : HasProd ({p : ℕ | p.Prime}.mulIndicator (fun p : ℕ ↦ (1 - (p : ℂ) ^ (-z))⁻¹))
        (riemannZeta z) := hasProd_subtype_iff_mulIndicator.mp h0
    refine hsub.congr_fun fun p ↦ ?_
    by_cases hp : p.Prime <;> simp [Set.mulIndicator, hp]
  have hzeta_inv_hp (z : ℂ) (hz : 1 < z.re) :
      HasProd (fun p : ℕ ↦ if p.Prime then 1 - (p : ℂ) ^ (-z) else 1) (riemannZeta z)⁻¹ := by
    refine ((hzeta_hp z hz).inv₀ (AnalyticNumberTheory.RiemannZeta.riemannZeta_ne_zero_of_one_lt_re hz)).congr_fun fun p ↦ ?_
    by_cases hp : p.Prime <;> simp [hp]
  -- HasProd for Afn (a+u) (b+v) a b
  have hA_mult : Multipliable (fun p : ℕ ↦ if Nat.Prime p then
      ((1 - Pfn p (a + b)) * (1 - Pfn p (b + v + a) - Pfn p (a + u + b) + Pfn p (a + b))) /
        ((1 - Pfn p (b + v + a)) * (1 - Pfn p (a + u + b))) else 1) := by
    refine multipliable_of_summable_norm_sub_one ?_
    refine ((summable_rpow_neg (by linarith : 1 < 1 + δ / 2)).mul_left 32).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun p ↦ ?_
    split_ifs with hp
    · have hp2 : 2 ≤ p := hp.two_le
      have hppos : 0 < p := hp.pos
      have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      set X : ℂ := Pfn p (b + v + a)
      set Yp : ℂ := Pfn p (a + u + b)
      set Zp : ℂ := Pfn p (a + b)
      have hX : ‖X‖ ≤ (p : ℝ) ^ (-(1 + δ)) := by
        dsimp [X]; rw [norm_Pfn_eq hppos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by simp [ha, hb]; linarith [(abs_le.mp hre_v).1])
      have hYp : ‖Yp‖ ≤ (p : ℝ) ^ (-(1 + δ)) := by
        dsimp [Yp]; rw [norm_Pfn_eq hppos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by simp [ha, hb]; linarith [(abs_le.mp hre_u).1])
      have hZp : ‖Zp‖ ≤ (p : ℝ) ^ (-(1 + δ)) := by
        dsimp [Zp]; rw [norm_Pfn_eq hppos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by simp [ha, hb]; linarith)
      have hX_half : ‖X‖ ≤ 1 / 2 := hX.trans (by
        calc (p : ℝ) ^ (-(1 + δ)) ≤ (p : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = (p : ℝ)⁻¹ := Real.rpow_neg_one _
          _ ≤ 2⁻¹ := inv_anti₀ two_pos hpR
          _ = 1 / 2 := by norm_num)
      have hYp_half : ‖Yp‖ ≤ 1 / 2 := hYp.trans (by
        calc (p : ℝ) ^ (-(1 + δ)) ≤ (p : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = (p : ℝ)⁻¹ := Real.rpow_neg_one _
          _ ≤ 2⁻¹ := inv_anti₀ two_pos hpR
          _ = 1 / 2 := by norm_num)
      have h1X : 1 / 2 ≤ ‖1 - X‖ := by
        have := norm_sub_norm_le (1 : ℂ) X; rw [norm_one] at this; linarith
      have h1Yp : 1 / 2 ≤ ‖1 - Yp‖ := by
        have := norm_sub_norm_le (1 : ℂ) Yp; rw [norm_one] at this; linarith
      have hne1 : 1 - X ≠ 0 := by intro h; rw [h, norm_zero] at h1X; linarith
      have hne2 : 1 - Yp ≠ 0 := by intro h; rw [h, norm_zero] at h1Yp; linarith
      have hdiff : ((1 - Zp) * (1 - X - Yp + Zp)) / ((1 - X) * (1 - Yp)) - 1 =
          (Zp * X + Zp * Yp - X * Yp - Zp * Zp) / ((1 - X) * (1 - Yp)) := by
        field_simp [hne1, hne2]; ring
      rw [hdiff, norm_div, norm_mul]
      have hnum : ‖Zp * X + Zp * Yp - X * Yp - Zp * Zp‖ ≤ 4 * (p : ℝ) ^ (-(2 + 2 * δ)) := by
        have hsq : (p : ℝ) ^ (-(1 + δ)) * (p : ℝ) ^ (-(1 + δ)) = (p : ℝ) ^ (-(2 + 2 * δ)) := by
          rw [← Real.rpow_add (by positivity)]; congr 1; ring
        have hp1 : ‖Zp * X‖ ≤ (p : ℝ) ^ (-(2 + 2 * δ)) := by
          rw [norm_mul, ← hsq]; exact mul_le_mul hZp hX (norm_nonneg _) (by positivity)
        have hp2' : ‖Zp * Yp‖ ≤ (p : ℝ) ^ (-(2 + 2 * δ)) := by
          rw [norm_mul, ← hsq]; exact mul_le_mul hZp hYp (norm_nonneg _) (by positivity)
        have hp3 : ‖X * Yp‖ ≤ (p : ℝ) ^ (-(2 + 2 * δ)) := by
          rw [norm_mul, ← hsq]; exact mul_le_mul hX hYp (norm_nonneg _) (by positivity)
        have hp4 : ‖Zp * Zp‖ ≤ (p : ℝ) ^ (-(2 + 2 * δ)) := by
          rw [norm_mul, ← hsq]; exact mul_le_mul hZp hZp (norm_nonneg _) (by positivity)
        have ht1 := norm_sub_le (Zp * X + Zp * Yp - X * Yp) (Zp * Zp)
        have ht2 := norm_sub_le (Zp * X + Zp * Yp) (X * Yp)
        have ht3 := norm_add_le (Zp * X) (Zp * Yp)
        linarith
      calc ‖Zp * X + Zp * Yp - X * Yp - Zp * Zp‖ / (‖1 - X‖ * ‖1 - Yp‖)
          ≤ (4 * (p : ℝ) ^ (-(2 + 2 * δ))) / ((1 / 2) * (1 / 2)) :=
            div_le_div₀ (by positivity) hnum (by norm_num) (mul_le_mul h1X h1Yp (by norm_num) (norm_nonneg _))
        _ = 16 * (p : ℝ) ^ (-(2 + 2 * δ)) := by ring
        _ ≤ 32 * (p : ℝ) ^ (-(1 + δ / 2)) := by
            have hle : (p : ℝ) ^ (-(2 + 2 * δ)) ≤ (p : ℝ) ^ (-(1 + δ / 2)) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
            linarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) p) (-(1 + δ / 2))]
    · simp only [sub_self, norm_zero]; positivity
  -- Multiply the five HasProds!
  have hprod_all :=
    ((((hzeta_hp (s + u + v) h1).mul (hzeta_hp s h2)).mul (hzeta_inv_hp (s + u) h3)).mul
      (hzeta_inv_hp (s + v) h4)).mul hA_mult.hasProd
  have hYeq : riemannZeta (s + u + v) * riemannZeta s * (riemannZeta (s + u))⁻¹ *
      (riemannZeta (s + v))⁻¹ * Afn (a + u) (b + v) a b = Yfn (a + u) (b + v) a b := by
    unfold Yfn
    have hsu1 : 1 + (a + u) + b ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp [ha, hb] at this; linarith [(abs_le.mp hre_u).1]
    have hsv1 : 1 + (b + v) + a ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp [ha, hb] at this; linarith [(abs_le.mp hre_v).1]
    rw [riemannZetaInv_eq_inv_of_ne_one hsu1, riemannZetaInv_eq_inv_of_ne_one hsv1]
    have e1 : s + u + v = 1 + (a + u) + (b + v) := by dsimp [s]; ring
    have e2 : s = 1 + a + b := rfl
    have e3 : s + u = 1 + (a + u) + b := by dsimp [s]; ring
    have e4 : s + v = 1 + (b + v) + a := by dsimp [s]; ring
    rw [e1, e2, e3, e4]
  change HasProd _ (riemannZeta (s + u + v) * riemannZeta s * (riemannZeta (s + u))⁻¹ *
    (riemannZeta (s + v))⁻¹ * Afn (a + u) (b + v) a b) at hprod_all
  rw [hYeq] at hprod_all
  refine (hprod_all.congr_fun fun p ↦ ?_).tprod_eq.symm
  dsimp only [cTerm]
  split_ifs with hp
  · have hppos : 0 < p := hp.pos
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hne_z (z : ℂ) (hz : 1 < z.re) : 1 - (p : ℂ) ^ (-z) ≠ 0 := by
      intro h0
      have h1' : (p : ℂ) ^ (-z) = 1 := (sub_eq_zero.mp h0).symm
      have hn := congrArg norm h1'
      rw [Complex.norm_natCast_cpow_of_pos hppos, norm_one] at hn
      have hlt : (p : ℝ) ^ (-z).re < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by simp; linarith)
      linarith
    have hP_s : Pfn p (a + b) = (p : ℂ) ^ (-s) := by unfold Pfn; dsimp [s]; congr 1; ring
    have hP_su : Pfn p (a + u + b) = (p : ℂ) ^ (-(s + u)) := by unfold Pfn; dsimp [s]; congr 1; ring
    have hP_sv : Pfn p (b + v + a) = (p : ℂ) ^ (-(s + v)) := by unfold Pfn; dsimp [s]; congr 1; ring
    have hcp_u : (p : ℂ) ^ (-(s + u)) = (p : ℂ) ^ (-s) * (p : ℂ) ^ (-u) := by
      rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hppos.ne')]; congr 1; ring
    have hcp_v : (p : ℂ) ^ (-(s + v)) = (p : ℂ) ^ (-s) * (p : ℂ) ^ (-v) := by
      rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hppos.ne')]; congr 1; ring
    have hcp_uv : (p : ℂ) ^ (-(s + u + v)) = (p : ℂ) ^ (-s) * (p : ℂ) ^ (-u) * (p : ℂ) ^ (-v) := by
      rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hppos.ne'),
        ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hppos.ne')]; congr 1; ring
    have hexp_eq : -s - u - v = -(s + u + v) := by ring
    rw [hP_s, hP_su, hP_sv, hexp_eq]
    have d1 := hne_z (s + u + v) h1
    have d2 := hne_z s h2
    have d3 := hne_z (s + u) h3
    have d4 := hne_z (s + v) h4
    field_simp [d1, d2, d3, d4]
    rw [hcp_u, hcp_v, hcp_uv]
    ring
  · simp

/-- `cauchyMixed` of one prime factor `1 + cTerm s p u v` is `(log p)^2 * p^{-s} / (1 - p^{-s})`. -/
theorem cauchyMixed_one_add_cTerm {s : ℂ} {δ : ℝ} (hδ : 0 < δ) (hs : 1 + 2 * δ ≤ s.re) (p : ℕ) :
    cauchyMixed (δ / 2) (fun u v ↦ 1 + cTerm s p u v) =
      if p.Prime then ((Real.log (p : ℝ) : ℝ) : ℂ) ^ 2 * (p : ℂ) ^ (-s) / (1 - (p : ℂ) ^ (-s)) else 0 := by
  have hr : 0 < δ / 2 := by positivity
  unfold cTerm
  split_ifs with hp
  · have hppos : 0 < p := hp.pos
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hpne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hppos.ne'
    have hden_ne (u v : ℂ) (hu : u ∈ Metric.closedBall (0 : ℂ) (δ / 2))
        (hv : v ∈ Metric.closedBall (0 : ℂ) (δ / 2)) : 1 - (p : ℂ) ^ (-s - u - v) ≠ 0 := by
      have hu' : ‖u‖ ≤ δ / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
      have hv' : ‖v‖ ≤ δ / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hv
      have hre : (-s - u - v).re ≤ -1 := by
        have h1 := (Complex.abs_re_le_norm u).trans hu'
        have h2 := (Complex.abs_re_le_norm v).trans hv'
        simp; linarith [(abs_le.mp h1).1, (abs_le.mp h2).1]
      intro h0
      have hn := congrArg norm (sub_eq_zero.mp h0).symm
      rw [Complex.norm_natCast_cpow_of_pos hppos, norm_one] at hn
      have hlt : (p : ℝ) ^ (-s - u - v).re < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
      linarith
    -- Write 1 + cTerm = 1 + f1(u) * f2(v) * H(u, v) with f1(0) = f2(0) = 0
    let f₁ : ℂ → ℂ := fun u ↦ 1 - (p : ℂ) ^ (-u)
    let f₂ : ℂ → ℂ := fun v ↦ 1 - (p : ℂ) ^ (-v)
    let H : ℂ → ℂ → ℂ := fun u v ↦ (p : ℂ) ^ (-s) / (1 - (p : ℂ) ^ (-s - u - v))
    have hf_deriv (z : ℂ) : HasDerivAt (fun w : ℂ ↦ 1 - (p : ℂ) ^ (-w))
        ((p : ℂ) ^ (-z) * Complex.log (p : ℂ)) z := by
      have h1 := (hasDerivAt_id z).neg.const_cpow (Or.inl hpne)
      have h2 := (hasDerivAt_const z (1 : ℂ)).fun_sub h1
      simpa [mul_assoc, mul_left_comm, mul_comm] using h2
    have hf1_diff : DifferentiableOn ℂ f₁ (Metric.closedBall 0 (δ / 2)) :=
      fun z _ ↦ (hf_deriv z).differentiableAt.differentiableWithinAt
    have hf2_diff : DifferentiableOn ℂ f₂ (Metric.closedBall 0 (δ / 2)) :=
      fun z _ ↦ (hf_deriv z).differentiableAt.differentiableWithinAt
    have hH_diff_u : DifferentiableOn ℂ (fun u ↦ H u 0) (Metric.closedBall 0 (δ / 2)) := by
      intro u hu
      have hd_pow : DifferentiableAt ℂ (fun w : ℂ ↦ (p : ℂ) ^ (-s - w - 0)) u :=
        ((((hasDerivAt_const u (-s)).fun_sub (hasDerivAt_id u)).sub_const 0).const_cpow (Or.inl hpne)).differentiableAt
      exact ((differentiableAt_const _).div ((differentiableAt_const 1).sub hd_pow)
        (hden_ne u 0 hu (Metric.mem_closedBall_self hr.le))).differentiableWithinAt
    have hH_diff_v (u : ℂ) (hu : u ∈ Metric.sphere (0 : ℂ) (δ / 2)) :
        DifferentiableOn ℂ (fun v ↦ H u v) (Metric.closedBall 0 (δ / 2)) := by
      intro v hv
      have hu' : u ∈ Metric.closedBall (0 : ℂ) (δ / 2) := Metric.sphere_subset_closedBall hu
      have hd_pow : DifferentiableAt ℂ (fun w : ℂ ↦ (p : ℂ) ^ (-s - u - w)) v :=
        (((hasDerivAt_const v (-s - u)).fun_sub (hasDerivAt_id v)).const_cpow (Or.inl hpne)).differentiableAt
      exact ((differentiableAt_const _).div ((differentiableAt_const 1).sub hd_pow)
        (hden_ne u v hu' hv)).differentiableWithinAt
    have hvan := cauchyMixed_vanish_mul hr hf1_diff hf2_diff hH_diff_u hH_diff_v
      (by simp [f₁]) (by simp [f₂])
    -- Add back the constant 1 (whose cauchyMixed is 0)
    have hEq_fun : (fun u v ↦ (1 : ℂ) + (p : ℂ) ^ (-s) * (1 - (p : ℂ) ^ (-u)) * (1 - (p : ℂ) ^ (-v)) /
        (1 - (p : ℂ) ^ (-s - u - v))) = fun u v ↦ 1 + f₁ u * f₂ v * H u v := by
      ext u v; dsimp [f₁, f₂, H]; ring
    rw [hEq_fun]
    have hinner (u : ℂ) (hu : u ∈ Metric.sphere (0 : ℂ) (δ / 2)) :
        cauchyDeriv (δ / 2) (fun v ↦ 1 + f₁ u * f₂ v * H u v) =
        cauchyDeriv (δ / 2) (fun v ↦ f₁ u * f₂ v * H u v) := by
      have hc2 : ContinuousOn (fun v ↦ f₁ u * f₂ v * H u v) (Metric.sphere 0 (δ / 2)) :=
        (((continuousOn_const.mul hf2_diff.continuousOn).mul (hH_diff_v u hu).continuousOn).mono
          Metric.sphere_subset_closedBall)
      rw [cauchyDeriv_add hr continuousOn_const hc2, cauchyDeriv_const hr, zero_add]
    have hcongr : cauchyMixed (δ / 2) (fun u v ↦ 1 + f₁ u * f₂ v * H u v) =
        cauchyMixed (δ / 2) (fun u v ↦ f₁ u * f₂ v * H u v) :=
      cauchyDeriv_congr hr hinner
    rw [hcongr, hvan]
    have hd0 : deriv f₁ 0 = Complex.log (p : ℂ) := by simpa [f₁] using (hf_deriv 0).deriv
    have hlogp : Complex.log (p : ℂ) = ((Real.log (p : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg p)]
    rw [hd0, hlogp]
    dsimp [H]
    simp only [sub_zero]
    ring
  · simp only [add_zero]
    unfold cauchyMixed
    simp_rw [cauchyDeriv_const hr]

/-- Identity `∑' p, if p.Prime then (log p)^2 * p^(-s) / (1 - p^(-s)) else 0 = ∑' k, Λ(k)^2 * k^(-s)`. -/
theorem tsum_prime_log_sq_eq_M1 {δ τ : ℝ} (hδ : 0 < δ) :
    (∑' p : ℕ, if p.Prime then
      ((Real.log (p : ℝ) : ℝ) : ℂ) ^ 2 * (p : ℂ) ^ (-(((1 + 2 * δ : ℝ) : ℂ) + (τ : ℂ) * I)) /
        (1 - (p : ℂ) ^ (-(((1 + 2 * δ : ℝ) : ℂ) + (τ : ℂ) * I))) else 0) = M1 δ τ := by
  set s : ℂ := ((1 + 2 * δ : ℝ) : ℂ) + (τ : ℂ) * I
  have hs_re : s.re = 1 + 2 * δ := by dsimp [s]; simp
  have hM1_sum : Summable (fun k : ℕ ↦ ((ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 : ℂ) * (k : ℂ) ^ (-s)) := by
    refine Summable.of_norm ?_
    have hlog_bd : ∀ k : ℕ, 1 ≤ k → (Real.log (k : ℝ)) ^ 2 ≤ (4 / δ ^ 2) * (k : ℝ) ^ δ := by
      intro k hk
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have h1 : Real.log ((k : ℝ) ^ (δ / 2)) ≤ (k : ℝ) ^ (δ / 2) :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hkpos _)).trans (by linarith)
      rw [Real.log_rpow hkpos] at h1
      have h2 : Real.log (k : ℝ) ≤ (2 / δ) * (k : ℝ) ^ (δ / 2) := by
        have hδ2 : 0 < δ / 2 := by positivity
        have := (le_div_iff₀' hδ2).mpr h1
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
      have hnn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
      calc (Real.log (k : ℝ)) ^ 2 ≤ ((2 / δ) * (k : ℝ) ^ (δ / 2)) ^ 2 :=
            pow_le_pow_left₀ hnn h2 2
        _ = (4 / δ ^ 2) * ((k : ℝ) ^ (δ / 2) * (k : ℝ) ^ (δ / 2)) := by ring
        _ = (4 / δ ^ 2) * (k : ℝ) ^ δ := by rw [← Real.rpow_add hkpos]; congr 2; ring
    refine ((summable_rpow_neg (by linarith : 1 < 1 + δ)).mul_left (4 / δ ^ 2)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk0
    · simp; positivity
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos hkpos]
      have hre : (-s).re = -(1 + 2 * δ) := by simp [hs_re]
      rw [hre]
      have hlam : (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 ≤ (Real.log (k : ℝ)) ^ 2 :=
        pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_le_log 2
      calc (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ))
          ≤ ((4 / δ ^ 2) * (k : ℝ) ^ δ) * (k : ℝ) ^ (-(1 + 2 * δ)) :=
            mul_le_mul_of_nonneg_right (hlam.trans (hlog_bd k hkpos)) (by positivity)
        _ = (4 / δ ^ 2) * ((k : ℝ) ^ δ * (k : ℝ) ^ (-(1 + 2 * δ))) := by ring
        _ = (4 / δ ^ 2) * (k : ℝ) ^ (-(1 + δ)) := by
            rw [← Real.rpow_add (Nat.cast_pos.mpr hkpos)]; congr 2; ring
  -- Reindex nonzero vonMangoldt terms as (p, j) with p prime, j ≥ 1, k = p^j
  let g : ℕ × ℕ → ℂ := fun q ↦
    if q.1.Prime ∧ 1 ≤ q.2 then
      ((Real.log (q.1 : ℝ) : ℝ) : ℂ) ^ 2 * (q.1 : ℂ) ^ (-(q.2 : ℂ) * s)
    else 0
  have hsum_pair : Summable g := by
    refine Summable.of_norm ?_
    -- Map (p, j) with p prime, j ≥ 1 injectively to p^j via k ↦ term k
    let φ : {q : ℕ × ℕ // q.1.Prime ∧ 1 ≤ q.2} → ℕ := fun q ↦ q.1.1 ^ q.1.2
    have hφ_inj : Function.Injective φ := by
      intro ⟨⟨p₁, j₁⟩, hp₁, hj₁⟩ ⟨⟨p₂, j₂⟩, hp₂, hj₂⟩ heq
      dsimp [φ] at heq
      have hp_eq : p₁ = p₂ := by
        have h1 : p₁ ∣ p₂ ^ j₂ := heq ▸ dvd_pow_self p₁ (by omega)
        exact (Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp (hp₁.dvd_of_dvd_pow h1)
      subst hp_eq
      have hj_eq : j₁ = j₂ := Nat.pow_right_injective hp₁.two_le heq
      exact Subtype.ext (Prod.ext rfl hj_eq)
    have hsub_sum : Summable (fun q : {q : ℕ × ℕ // q.1.Prime ∧ 1 ≤ q.2} ↦ ‖g q.1‖) := by
      have hcomp := hM1_sum.norm.comp_injective hφ_inj
      refine hcomp.congr fun ⟨⟨p, j⟩, hp, hj⟩ ↦ ?_
      dsimp [g, φ]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hp, hj⟩ h),
        ArithmeticFunction.vonMangoldt_apply_pow (by omega : j ≠ 0),
        ArithmeticFunction.vonMangoldt_apply_prime hp]
      have hppos : 0 < p := hp.pos
      rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos (pow_pos hppos j),
        Complex.norm_natCast_cpow_of_pos hppos, Nat.cast_pow,
        ← Real.rpow_natCast (p : ℝ) j, ← Real.rpow_mul (Nat.cast_nonneg p)]
      congr 2
      simp [hs_re]; ring
    have hsub_ind : Summable ({q : ℕ × ℕ | q.1.Prime ∧ 1 ≤ q.2}.indicator (fun q ↦ ‖g q‖)) :=
      (summable_subtype_iff_indicator (s := {q : ℕ × ℕ | q.1.Prime ∧ 1 ≤ q.2}) (f := fun q ↦ ‖g q‖)).mp hsub_sum
    refine hsub_ind.congr fun q ↦ ?_
    by_cases hq : q.1.Prime ∧ 1 ≤ q.2 <;> simp [Set.indicator, g, hq]
  -- Sum over j first gives the prime geometric series; sum over k gives M1 δ τ
  have h1 : (∑' p : ℕ, ∑' j : ℕ, g (p, j)) =
      ∑' p : ℕ, if p.Prime then
        ((Real.log (p : ℝ) : ℝ) : ℂ) ^ 2 * (p : ℂ) ^ (-s) / (1 - (p : ℂ) ^ (-s)) else 0 := by
    refine tsum_congr fun p ↦ ?_
    by_cases hp : p.Prime
    · simp only [hp, ↓reduceIte]
      have hppos : 0 < p := hp.pos
      have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      set r : ℂ := (p : ℂ) ^ (-s)
      have hr_lt : ‖r‖ < 1 := by
        dsimp [r]; rw [Complex.norm_natCast_cpow_of_pos hppos]
        exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by simp [hs_re]; linarith)
      have hgeom : (∑' j : ℕ, r ^ (j + 1)) = r / (1 - r) := by
        have h := tsum_geometric_of_norm_lt_one hr_lt
        have hshift : (∑' j : ℕ, r ^ (j + 1)) = r * ∑' j : ℕ, r ^ j := by
          rw [← tsum_mul_left]; refine tsum_congr fun j ↦ by ring
        rw [hshift, h, div_eq_mul_inv]
      have hterm (j : ℕ) : g (p, j + 1) = ((Real.log (p : ℝ) : ℝ) : ℂ) ^ 2 * r ^ (j + 1) := by
        dsimp [g, r]
        simp only [hp, Nat.succ_le_succ_iff, zero_le, and_self, ↓reduceIte]
        congr 1
        have hpow : (p : ℂ) ^ (-((j + 1 : ℕ) : ℂ) * s) = ((p : ℂ) ^ (-s)) ^ (j + 1) := by
          rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hppos.ne'),
            Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hppos.ne'), ← Complex.exp_nat_mul]
          congr 1; push_cast; ring
        exact hpow
      have hsum_succ : Summable (fun j : ℕ ↦ g (p, j + 1)) :=
        (hsum_pair.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2)).comp_injective Nat.succ_injective
      have hts : (∑' j : ℕ, g (p, j)) = g (p, 0) + ∑' j : ℕ, g (p, j + 1) :=
        hsum_succ.hasSum.zero_add.tsum_eq
      have hg0 : g (p, 0) = 0 := by simp [g]
      rw [hts, hg0, zero_add]
      simp_rw [hterm]
      rw [tsum_mul_left, hgeom, mul_div_assoc]
    · simp only [hp, ↓reduceIte]
      simp [g, hp]
  have h2 : (∑' q : ℕ × ℕ, g q) = M1 δ τ := by
    unfold M1
    let Sset : Set (ℕ × ℕ) := {q : ℕ × ℕ | q.1.Prime ∧ 1 ≤ q.2}
    have hse : (∑' q : ℕ × ℕ, g q) = ∑' q : Sset, g q.1 := by
      symm
      rw [tsum_subtype Sset g]
      refine tsum_congr fun q ↦ ?_
      by_cases hq : q.1.Prime ∧ 1 ≤ q.2 <;> simp [Sset, Set.indicator, g, hq]
    rw [hse]
    let φ : Sset → ℕ := fun q ↦ q.1.1 ^ q.1.2
    have hφ_inj : Function.Injective φ := by
      intro ⟨⟨p₁, j₁⟩, hp₁, hj₁⟩ ⟨⟨p₂, j₂⟩, hp₂, hj₂⟩ heq
      dsimp [φ] at heq
      have hp_eq : p₁ = p₂ :=
        (Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp (hp₁.dvd_of_dvd_pow (heq ▸ dvd_pow_self p₁ (by omega)))
      subst hp_eq
      exact Subtype.ext (Prod.ext rfl (Nat.pow_right_injective hp₁.two_le heq))
    have htsum_eq := tsum_eq_tsum_of_ne_zero_bij (i := fun q ↦ φ q.1)
      (f := fun k ↦ ((ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 : ℂ) *
        (k : ℂ) ^ (-((1 + 2 * δ : ℝ) : ℂ) - (τ : ℂ) * I))
      (g := fun q : Sset ↦ g q.1)
    symm
    apply htsum_eq
    · intro a b hab; exact Subtype.ext (hφ_inj hab)
    · intro k hk
      simp only [Function.mem_support, ne_eq] at hk
      have hlam_ne : ArithmeticFunction.vonMangoldt k ≠ 0 := by
        intro h0; apply hk; simp [h0]
      have hpp : IsPrimePow k := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hlam_ne
      rw [isPrimePow_nat_iff] at hpp
      obtain ⟨p, j, hp, hj, rfl⟩ := hpp
      have hj1 : 1 ≤ j := hj
      refine ⟨⟨⟨⟨p, j⟩, hp, hj1⟩, ?_⟩, rfl⟩
      simp only [Function.mem_support, ne_eq, g, hp, hj1, and_self, ↓reduceIte]
      intro h0
      have hpR : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
      have hlog_ne : ((Real.log (p : ℝ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.log_pos hpR).ne'
      have hpow_ne : (p : ℂ) ^ (-(j : ℂ) * s) ≠ 0 := by
        rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero)]
        exact Complex.exp_ne_zero _
      exact mul_ne_zero (pow_ne_zero 2 hlog_ne) hpow_ne h0
    · intro ⟨⟨⟨p, j⟩, hp, hj⟩, _⟩
      dsimp [φ, g]
      simp only [hp, hj, and_self, ↓reduceIte]
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega : j ≠ 0),
        ArithmeticFunction.vonMangoldt_apply_prime hp]
      have hexp : -((1 + 2 * δ : ℝ) : ℂ) - (τ : ℂ) * I = -s := by dsimp [s]; ring
      rw [hexp]
      congr 1
      rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (pow_pos hp.pos j).ne'),
        Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp.pos.ne')]
      congr 1
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
        ← Complex.ofReal_log (Nat.cast_nonneg _), ← Complex.ofReal_log (Nat.cast_nonneg _),
        Nat.cast_pow, Real.log_pow]
      push_cast; ring
  rw [← h1, ← h2, hsum_pair.tsum_prod' (fun p ↦ hsum_pair.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2))]

/-- Uniform constant bound on `‖Afn (-δ) (-δ - τ*I) (δ + τ*I) δ‖` for all `δ > 0, τ : ℝ`. -/
theorem norm_Afn_second_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃δ τ : ℝ⦄, 0 < δ →
      ‖Afn (-(δ : ℂ)) (-(δ : ℂ) - (τ : ℂ) * I) ((δ : ℂ) + (τ : ℂ) * I) (δ : ℂ)‖ ≤ C := by
  have hsum2 : Summable fun p : ℕ ↦ (16 : ℝ) * (p : ℝ) ^ (-(2 : ℝ)) :=
    (summable_rpow_neg (by norm_num : (1 : ℝ) < 2)).mul_left 16
  refine ⟨Real.exp (∑' p : ℕ, (16 : ℝ) * (p : ℝ) ^ (-(2 : ℝ))), Real.exp_pos _, fun δ τ hδ ↦ ?_⟩
  unfold Afn
  have hterm (p : ℕ) :
      ‖(if Nat.Prime p then
          ((1 - Pfn p (((δ : ℂ) + (τ : ℂ) * I) + (δ : ℂ))) *
            (1 - Pfn p ((-(δ : ℂ) - (τ : ℂ) * I) + ((δ : ℂ) + (τ : ℂ) * I)) -
              Pfn p (-(δ : ℂ) + (δ : ℂ)) + Pfn p (((δ : ℂ) + (τ : ℂ) * I) + (δ : ℂ)))) /
          ((1 - Pfn p ((-(δ : ℂ) - (τ : ℂ) * I) + ((δ : ℂ) + (τ : ℂ) * I))) *
            (1 - Pfn p (-(δ : ℂ) + (δ : ℂ))))
        else (1 : ℂ)) - 1‖ ≤ (16 : ℝ) * (p : ℝ) ^ (-(2 : ℝ)) := by
    split_ifs with hp
    · have hppos : 0 < p := hp.pos
      have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have h0a : (-(δ : ℂ) - (τ : ℂ) * I) + ((δ : ℂ) + (τ : ℂ) * I) = 0 := by ring
      have h0b : -(δ : ℂ) + (δ : ℂ) = 0 := by ring
      rw [h0a, h0b]
      set X : ℂ := Pfn p 0
      set Zp : ℂ := Pfn p (((δ : ℂ) + (τ : ℂ) * I) + (δ : ℂ))
      have hXn : ‖X‖ = (p : ℝ)⁻¹ := by
        dsimp [X]; rw [norm_Pfn_eq hppos]; simp [Real.rpow_neg_one]
      have hZn : ‖Zp‖ ≤ (p : ℝ)⁻¹ := by
        dsimp [Zp]; rw [norm_Pfn_eq hppos]
        have hre : -1 - (((δ : ℂ) + (τ : ℂ) * I) + (δ : ℂ)).re ≤ -1 := by simp; linarith
        exact (Real.rpow_le_rpow_of_exponent_le (by linarith) hre).trans_eq (Real.rpow_neg_one _)
      have h1X : 1 / 2 ≤ ‖1 - X‖ := by
        have := norm_sub_norm_le (1 : ℂ) X
        rw [norm_one, hXn] at this
        have : (p : ℝ)⁻¹ ≤ 1 / 2 := (inv_anti₀ two_pos hpR).trans_eq (by norm_num)
        linarith
      have hne : 1 - X ≠ 0 := by intro h; rw [h, norm_zero] at h1X; linarith
      have halg : ((1 - Zp) * (1 - X - X + Zp)) / ((1 - X) * (1 - X)) - 1 =
          (2 * Zp * X - X * X - Zp * Zp) / ((1 - X) * (1 - X)) := by
        field_simp [hne]; ring
      rw [halg, norm_div, norm_mul]
      have hp2inv : (p : ℝ)⁻¹ * (p : ℝ)⁻¹ = (p : ℝ) ^ (-(2 : ℝ)) := by
        rw [← sq, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (Nat.cast_nonneg p)]; norm_cast
      have hnum : ‖2 * Zp * X - X * X - Zp * Zp‖ ≤ 4 * (p : ℝ) ^ (-(2 : ℝ)) := by
        have h1' : ‖2 * Zp * X‖ ≤ 2 * (p : ℝ) ^ (-(2 : ℝ)) := by
          rw [norm_mul, norm_mul, Complex.norm_ofNat, hXn, ← hp2inv, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hZn (by positivity)) (by norm_num)
        have h2' : ‖X * X‖ ≤ (p : ℝ) ^ (-(2 : ℝ)) := by rw [norm_mul, hXn, hp2inv]
        have h3' : ‖Zp * Zp‖ ≤ (p : ℝ) ^ (-(2 : ℝ)) := by
          rw [norm_mul, ← hp2inv]; exact mul_le_mul hZn hZn (norm_nonneg _) (by positivity)
        have ht1 := norm_sub_le (2 * Zp * X - X * X) (Zp * Zp)
        have ht2 := norm_sub_le (2 * Zp * X) (X * X)
        linarith
      calc ‖2 * Zp * X - X * X - Zp * Zp‖ / (‖1 - X‖ * ‖1 - X‖)
          ≤ (4 * (p : ℝ) ^ (-(2 : ℝ))) / ((1 / 2) * (1 / 2)) :=
            div_le_div₀ (by positivity) hnum (by norm_num) (mul_le_mul h1X h1X (by norm_num) (norm_nonneg _))
        _ = 16 * (p : ℝ) ^ (-(2 : ℝ)) := by ring
    · simp only [sub_self, norm_zero]; positivity
  set f : ℕ → ℂ := fun p ↦ if Nat.Prime p then
    ((1 - Pfn p (((δ : ℂ) + (τ : ℂ) * I) + (δ : ℂ))) *
      (1 - Pfn p ((-(δ : ℂ) - (τ : ℂ) * I) + ((δ : ℂ) + (τ : ℂ) * I)) -
        Pfn p (-(δ : ℂ) + (δ : ℂ)) + Pfn p (((δ : ℂ) + (τ : ℂ) * I) + (δ : ℂ)))) /
    ((1 - Pfn p ((-(δ : ℂ) - (τ : ℂ) * I) + ((δ : ℂ) + (τ : ℂ) * I))) *
      (1 - Pfn p (-(δ : ℂ) + (δ : ℂ)))) else 1
  have hmult : Multipliable f :=
    multipliable_of_summable_norm_sub_one (hsum2.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm)
  have h1 : ∀ s : Finset ℕ, ∏ p ∈ s, ‖f p‖ ≤ Real.exp (∑' p : ℕ, (16 : ℝ) * (p : ℝ) ^ (-(2 : ℝ))) := by
    intro s
    calc ∏ p ∈ s, ‖f p‖
        ≤ ∏ p ∈ s, (1 + (16 : ℝ) * (p : ℝ) ^ (-(2 : ℝ))) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p _ ↦ ?_
          have := norm_sub_norm_le (f p) 1
          rw [norm_one] at this
          linarith [hterm p]
      _ ≤ Real.exp (∑ p ∈ s, (16 : ℝ) * (p : ℝ) ^ (-(2 : ℝ))) :=
          prod_one_add_le_rexp_sum_of_nonneg s (fun p _ ↦ by positivity)
      _ ≤ Real.exp (∑' p : ℕ, (16 : ℝ) * (p : ℝ) ^ (-(2 : ℝ))) :=
          Real.exp_le_exp.mpr (hsum2.sum_le_tsum s (fun p _ ↦ by positivity))
  exact le_of_tendsto hmult.hasProd.norm (Eventually.of_forall h1)

end GouQualitativeRatiosSquareIntervals
