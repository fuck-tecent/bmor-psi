import Mathlib
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.Step0
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.ContourShift

/-!
# The contour shift of the X < 1 case (assembly Section 2, eq. (2.1))

Written for an abstract continuation `F` of `Fser`: `F = Fser` on `Re s > 1`, `F` holomorphic on
`1/2 < Re s < 2`, and `F` of polynomial growth `(1 + |Im s|)^p`, `p < 3`, on `1/2 + δ <= Re s <= 3/2`.
Route: `Kfull_eq_integral` on the line `Re w = σ := max (2 δ) (3/2)`, replace `Fser` by `F`,
shift to `Re w = 2 δ` with `integral_vertical_eq_of_strip`, then substitute `w = 2 δ + 2 i t`.
-/

namespace DISoft.SR

open MeasureTheory Complex

/-- The integrand of the contour shift: `G w = Phi(w) (4 pi/X)^w F((1+w)/2)`. -/
noncomputable def cs_G (X : ℝ) (φ : ℝ → ℝ) (F : ℂ → ℂ) (w : ℂ) : ℂ :=
  Phi X φ w * ((4 * Real.pi / X : ℝ) : ℂ) ^ w * F ((1 + w) / 2)

theorem cs_rpow_le_add {B a b x : ℝ} (hB : 0 < B) (ha : a ≤ x) (hb : x ≤ b) :
    B ^ x ≤ B ^ a + B ^ b := by
  rcases le_total 1 B with h | h
  · have := Real.rpow_le_rpow_of_exponent_le h hb
    linarith [Real.rpow_nonneg hB.le a]
  · have := Real.rpow_le_rpow_of_exponent_ge hB h ha
    linarith [Real.rpow_nonneg hB.le b]

/-- Pointwise bound for the integrand on the strip `2 δ <= Re w <= 2`. -/
theorem cs_norm_G_le {X δ p CΦ CF : ℝ} {φ : ℝ → ℝ} {F : ℂ → ℂ} (hX : 0 < X)
    (hp : 0 ≤ p) (hCΦ : 0 ≤ CΦ) (hCF : 0 ≤ CF)
    (hPhi : ∀ w : ℂ, |w.re| ≤ 2 → ‖Phi X φ w‖ ≤ CΦ / (1 + ‖w‖) ^ 4)
    (hF : ∀ s : ℂ, 1/2 + δ ≤ s.re → s.re ≤ 3/2 → ‖F s‖ ≤ CF * (1 + |s.im|) ^ p)
    (hδ : 0 < δ) (w : ℂ) (h1 : 2 * δ ≤ w.re) (h2 : w.re ≤ 2) :
    ‖cs_G X φ F w‖ ≤ CΦ * ((4 * Real.pi / X) ^ (2 * δ) + (4 * Real.pi / X) ^ (2 : ℝ)) * CF *
      (1 + |w.im|) ^ (p - 4) := by
  have hA : 0 < 4 * Real.pi / X := by positivity
  unfold cs_G
  rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hA]
  have hw1 : |w.re| ≤ 2 := abs_le.mpr ⟨by linarith, h2⟩
  have hP := hPhi w hw1
  have hs1 : ((1 + w) / 2).re = (1 + w.re) / 2 := by simp
  have hs2 : ((1 + w) / 2).im = w.im / 2 := by simp
  have hFw := hF ((1 + w) / 2) (by rw [hs1]; linarith) (by rw [hs1]; linarith)
  rw [hs2] at hFw
  have hcp : (4 * Real.pi / X) ^ w.re ≤ (4 * Real.pi / X) ^ (2 * δ) + (4 * Real.pi / X) ^ (2 : ℝ) :=
    cs_rpow_le_add hA h1 h2
  have hy0 : 0 ≤ |w.im| := abs_nonneg _
  have hyw : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  have h1y : 0 < 1 + |w.im| := by linarith
  have hP' : ‖Phi X φ w‖ ≤ CΦ * (1 + |w.im|) ^ (-(4:ℝ)) := by
    refine hP.trans ?_
    rw [Real.rpow_neg h1y.le, show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast,
      ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hCΦ (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) 4)
  have hF' : ‖F ((1 + w) / 2)‖ ≤ CF * (1 + |w.im|) ^ p := by
    refine hFw.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hp) hCF)
    rw [abs_div, abs_two]
    linarith
  have hsplit : (1 + |w.im|) ^ (p - 4) = (1 + |w.im|) ^ p * (1 + |w.im|) ^ (-(4:ℝ)) := by
    rw [sub_eq_add_neg, Real.rpow_add h1y]
  rw [hsplit]
  have hB0 : 0 ≤ (4 * Real.pi / X) ^ w.re := Real.rpow_nonneg hA.le _
  have hq0 : 0 ≤ CΦ * (1 + |w.im|) ^ (-(4:ℝ)) := mul_nonneg hCΦ (Real.rpow_nonneg h1y.le _)
  calc ‖Phi X φ w‖ * (4 * Real.pi / X) ^ w.re * ‖F ((1 + w) / 2)‖
      ≤ (CΦ * (1 + |w.im|) ^ (-(4:ℝ))) *
          ((4 * Real.pi / X) ^ (2 * δ) + (4 * Real.pi / X) ^ (2 : ℝ)) *
          (CF * (1 + |w.im|) ^ p) :=
        mul_le_mul (mul_le_mul hP' hcp hB0 hq0) hF' (norm_nonneg _)
          (mul_nonneg hq0 (by positivity))
    _ = CΦ * ((4 * Real.pi / X) ^ (2 * δ) + (4 * Real.pi / X) ^ (2 : ℝ)) * CF *
          ((1 + |w.im|) ^ p * (1 + |w.im|) ^ (-(4:ℝ))) := by ring

theorem cs_integrable_line {K p x0 : ℝ} {f : ℂ → ℂ} (hp : p < 3)
    (hcont : Continuous (fun t : ℝ => f (x0 + t * Complex.I)))
    (hb : ∀ t : ℝ, ‖f (x0 + t * Complex.I)‖ ≤ K * (1 + |t|) ^ (p - 4)) :
    Integrable (fun t : ℝ => f (x0 + t * Complex.I)) := by
  have hint : Integrable (fun t : ℝ => K * (1 + ‖t‖) ^ (-(4 - p))) :=
    (integrable_one_add_norm (by rw [Module.finrank_self]; push_cast; linarith)).const_mul K
  refine hint.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall (fun t => ?_))
  rw [Real.norm_eq_abs, neg_sub]
  exact hb t

theorem cs_decay {K p a b : ℝ} {f : ℂ → ℂ} (hp : p < 3) (hK : 0 ≤ K)
    (hbd : ∀ x ∈ Set.Icc a b, ∀ T : ℝ, ‖f (x + T * Complex.I)‖ ≤ K * (1 + |T|) ^ (p - 4)) :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ |T| → ∀ x ∈ Set.Icc a b,
      ‖f (x + T * Complex.I)‖ ≤ ε := by
  intro ε hε
  refine ⟨K / ε, fun T hT x hx => ?_⟩
  have h0 : 0 ≤ |T| := abs_nonneg T
  have h1 : 1 ≤ 1 + |T| := by linarith
  have h2 : (1 + |T|) ^ (p - 4) ≤ (1 + |T|) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  have h3 : (1 + |T|) ^ (-1 : ℝ) = 1 / (1 + |T|) := by rw [Real.rpow_neg_one, one_div]
  refine (hbd x hx T).trans ?_
  have hKT : K ≤ ε * |T| := by
    rw [div_le_iff₀ hε] at hT
    linarith
  calc K * (1 + |T|) ^ (p - 4) ≤ K * (1 / (1 + |T|)) := by
        rw [← h3]; exact mul_le_mul_of_nonneg_left h2 hK
    _ = K / (1 + |T|) := by ring
    _ ≤ ε := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith

theorem cs_G_differentiableOn {X δ : ℝ} {φ : ℝ → ℝ} {F : ℂ → ℂ} (hX : 0 < X)
    (hφ : ContDiff ℝ 4 φ) (hsupp : Function.support φ ⊆ Set.Icc (X / 2) (2 * X)) (hδ : 0 < δ)
    (h2 : DifferentiableOn ℂ F {s : ℂ | 1/2 < s.re ∧ s.re < 2}) :
    DifferentiableOn ℂ (cs_G X φ F) {z : ℂ | 2 * δ ≤ z.re ∧ z.re ≤ 2} := by
  have hA : ((4 * Real.pi / X : ℝ) : ℂ) ≠ 0 := by
    have : 0 < 4 * Real.pi / X := by positivity
    exact_mod_cast this.ne'
  have hPhi : DifferentiableOn ℂ (Phi X φ) {z : ℂ | 2 * δ ≤ z.re ∧ z.re ≤ 2} :=
    (DISoft.Phi_differentiable X φ hX hφ hsupp).differentiableOn
  have hcp : DifferentiableOn ℂ (fun w : ℂ => ((4 * Real.pi / X : ℝ) : ℂ) ^ w)
      {z : ℂ | 2 * δ ≤ z.re ∧ z.re ≤ 2} :=
    fun w _ => (differentiableAt_id.const_cpow (Or.inl hA)).differentiableWithinAt
  have haff : DifferentiableOn ℂ (fun w : ℂ => (1 + w) / 2) {z : ℂ | 2 * δ ≤ z.re ∧ z.re ≤ 2} :=
    (((differentiable_const _).add differentiable_id).div_const 2).differentiableOn
  have hmaps : Set.MapsTo (fun w : ℂ => (1 + w) / 2) {z : ℂ | 2 * δ ≤ z.re ∧ z.re ≤ 2}
      {s : ℂ | 1/2 < s.re ∧ s.re < 2} := by
    intro w hw
    simp only [Set.mem_ofPred_eq] at hw ⊢
    have : ((1 + w) / 2).re = (1 + w.re) / 2 := by simp
    rw [this]
    constructor <;> linarith [hw.1, hw.2]
  have hFc := h2.comp haff hmaps
  have hG : cs_G X φ F = fun w => Phi X φ w * ((4 * Real.pi / X : ℝ) : ℂ) ^ w *
      (F ∘ fun w : ℂ => (1 + w) / 2) w := rfl
  rw [hG]
  exact (hPhi.mul hcp).mul hFc

/-- (2.1) for an abstract continuation `F` of `Fser`, growth exponent `p` with `0 <= p < 3`. -/
theorem Kfull_eq_shifted_of {δ p : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hp0 : 0 ≤ p) (hp : p < 3)
    {X : ℝ} {φ : ℝ → ℝ} {M N : ℕ} (a b : ℕ → ℂ) (F : ℂ → ℂ)
    (hX : 0 < X) (hφ : ContDiff ℝ 4 φ)
    (hsupp : Function.support φ ⊆ Set.Icc (X / 2) (2 * X))
    (hder : ∀ j : ℕ, j ≤ 4 → ∀ x : ℝ, |iteratedDeriv j φ x| ≤ X ^ (-(j : ℤ)))
    (h1 : ∀ s : ℂ, 1 < s.re → F s = Fser M N a b s)
    (h2 : DifferentiableOn ℂ F {s : ℂ | 1/2 < s.re ∧ s.re < 2})
    (h3 : ∃ C : ℝ, ∀ s : ℂ, 1/2 + δ ≤ s.re → s.re ≤ 3/2 → ‖F s‖ ≤ C * (1 + |s.im|) ^ p) :
    Kfull X φ M N a b = (1 / Real.pi) * ∫ t : ℝ,
      Phi X φ (2 * δ + 2 * t * Complex.I) *
        ((4 * Real.pi / X : ℝ) : ℂ) ^ ((2 * δ : ℂ) + 2 * t * Complex.I)
        * F (1/2 + δ + t * Complex.I) := by
  obtain ⟨CF, hCF⟩ := h3
  obtain ⟨CΦ, hCΦ⟩ := DISoft.Phi_decay 2
  have hPhi := hCΦ X φ hX hφ hsupp hder
  have hCΦ0 : 0 ≤ CΦ := by
    have h := le_trans (norm_nonneg _) (hPhi 0 (by simp))
    simpa using h
  have hF : ∀ s : ℂ, 1/2 + δ ≤ s.re → s.re ≤ 3/2 → ‖F s‖ ≤ max CF 0 * (1 + |s.im|) ^ p :=
    fun s hs1 hs2 => (hCF s hs1 hs2).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _))
  obtain ⟨σ, hσ1, hσ2, hσδ⟩ : ∃ σ : ℝ, 1 < σ ∧ σ ≤ 2 ∧ 2 * δ ≤ σ :=
    ⟨max (2 * δ) (3/2), lt_of_lt_of_le (by norm_num) (le_max_right _ _),
      max_le (by linarith) (by norm_num), le_max_left _ _⟩
  have hA : 0 < 4 * Real.pi / X := by positivity
  obtain ⟨K, hK0, hbd⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Set.Icc (2 * δ) σ, ∀ T : ℝ,
      ‖cs_G X φ F (x + T * Complex.I)‖ ≤ K * (1 + |T|) ^ (p - 4) := by
    refine ⟨CΦ * ((4 * Real.pi / X) ^ (2 * δ) + (4 * Real.pi / X) ^ (2 : ℝ)) * max CF 0,
      mul_nonneg (mul_nonneg hCΦ0 (by positivity)) (le_max_right _ _), fun x hx T => ?_⟩
    have hre : ((x : ℂ) + T * Complex.I).re = x := by simp
    have him : ((x : ℂ) + T * Complex.I).im = T := by simp
    have := cs_norm_G_le hX hp0 hCΦ0 (le_max_right _ _) hPhi hF hδ ((x : ℂ) + T * Complex.I)
      (by rw [hre]; exact hx.1) (by rw [hre]; linarith [hx.2])
    rw [him] at this
    exact this
  have hdiff : DifferentiableOn ℂ (cs_G X φ F) {z : ℂ | 2 * δ ≤ z.re ∧ z.re ≤ σ} :=
    (cs_G_differentiableOn hX hφ hsupp hδ h2).mono (fun z hz => ⟨hz.1, hz.2.trans hσ2⟩)
  have hcontLine : ∀ x ∈ Set.Icc (2 * δ) σ,
      Continuous (fun t : ℝ => cs_G X φ F (x + t * Complex.I)) := by
    intro x hx
    refine hdiff.continuousOn.comp_continuous (by fun_prop) (fun t => ?_)
    have hre : ((x : ℂ) + t * Complex.I).re = x := by simp
    show 2 * δ ≤ ((x : ℂ) + t * Complex.I).re ∧ ((x : ℂ) + t * Complex.I).re ≤ σ
    rw [hre]
    exact hx
  have hint : ∀ x ∈ Set.Icc (2 * δ) σ,
      Integrable (fun t : ℝ => cs_G X φ F (x + t * Complex.I)) :=
    fun x hx => cs_integrable_line hp (hcontLine x hx) (hbd x hx)
  have hshift := integral_vertical_eq_of_strip hσδ hdiff (hint _ ⟨le_rfl, hσδ⟩)
    (hint _ ⟨hσδ, le_rfl⟩) (cs_decay hp hK0 hbd)
  rw [Kfull_eq_integral a b hX hφ hsupp hder hσ1]
  have hstep : (∫ t : ℝ, Phi X φ ((σ : ℂ) + t * Complex.I) *
      ((4 * Real.pi / X : ℝ) : ℂ) ^ ((σ : ℂ) + t * Complex.I)
        * Fser M N a b ((1 + ((σ : ℂ) + t * Complex.I)) / 2)) =
      ∫ t : ℝ, cs_G X φ F (σ + t * Complex.I) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [cs_G]
    rw [h1]
    have : ((1 + ((σ : ℂ) + t * Complex.I)) / 2).re = (1 + σ) / 2 := by simp
    rw [this]
    linarith
  rw [hstep, ← hshift]
  have hcv : (∫ t : ℝ, cs_G X φ F (((2 * δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
      2 * ∫ t : ℝ, cs_G X φ F (((2 * δ : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) := by
    have h : (∫ t : ℝ, cs_G X φ F (((2 * δ : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)) =
        |(2:ℝ)⁻¹| • ∫ t : ℝ, cs_G X φ F (((2 * δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) :=
      MeasureTheory.Measure.integral_comp_mul_left
        (fun y : ℝ => cs_G X φ F (((2 * δ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) 2
    rw [h, abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹), Complex.real_smul]
    push_cast
    ring
  rw [hcv]
  have hfun : (fun t : ℝ => cs_G X φ F (((2 * δ : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)) =
      fun t : ℝ => Phi X φ (2 * δ + 2 * t * Complex.I) *
        ((4 * Real.pi / X : ℝ) : ℂ) ^ ((2 * δ : ℂ) + 2 * t * Complex.I)
        * F (1/2 + δ + t * Complex.I) := by
    funext t
    have e1 : (((2 * δ : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) =
        2 * (δ : ℂ) + 2 * (t : ℂ) * Complex.I := by push_cast; ring
    have e2 : (1 + (2 * (δ : ℂ) + 2 * (t : ℂ) * Complex.I)) / 2 =
        1/2 + (δ : ℂ) + (t : ℂ) * Complex.I := by ring
    rw [e1]
    unfold cs_G
    rw [e2]
  rw [hfun]
  ring

/-- (2.1) with the growth exponent `3/2` of `norm_Fstar_le`. -/
theorem Kfull_eq_shifted_abstract {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {X : ℝ} {φ : ℝ → ℝ} {M N : ℕ} (a b : ℕ → ℂ) (F : ℂ → ℂ)
    (hX : 0 < X) (hφ : ContDiff ℝ 4 φ)
    (hsupp : Function.support φ ⊆ Set.Icc (X / 2) (2 * X))
    (hder : ∀ j : ℕ, j ≤ 4 → ∀ x : ℝ, |iteratedDeriv j φ x| ≤ X ^ (-(j : ℤ)))
    (h1 : ∀ s : ℂ, 1 < s.re → F s = Fser M N a b s)
    (h2 : DifferentiableOn ℂ F {s : ℂ | 1/2 < s.re ∧ s.re < 2})
    (h3 : ∃ C : ℝ, ∀ s : ℂ, 1/2 + δ ≤ s.re → s.re ≤ 3/2 →
      ‖F s‖ ≤ C * (1 + |s.im|) ^ (3/2 : ℝ)) :
    Kfull X φ M N a b = (1 / Real.pi) * ∫ t : ℝ,
      Phi X φ (2 * δ + 2 * t * Complex.I) *
        ((4 * Real.pi / X : ℝ) : ℂ) ^ ((2 * δ : ℂ) + 2 * t * Complex.I)
        * F (1/2 + δ + t * Complex.I) :=
  Kfull_eq_shifted_of hδ hδ1 (by norm_num) (by norm_num) a b F hX hφ hsupp hder h1 h2 h3

/-- Bound for the kernel factor on the shifted line, uniform in `X`, `φ`, `δ`, `t`. -/
theorem norm_Phi_cpow_shifted_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : ℝ) (φ : ℝ → ℝ), 0 < X →
    ContDiff ℝ 4 φ → Function.support φ ⊆ Set.Icc (X / 2) (2 * X) →
    (∀ j : ℕ, j ≤ 4 → ∀ x : ℝ, |iteratedDeriv j φ x| ≤ X ^ (-(j : ℤ))) →
    ∀ δ t : ℝ, |δ| ≤ 1 →
    ‖Phi X φ (2 * δ + 2 * t * Complex.I) *
        ((4 * Real.pi / X : ℝ) : ℂ) ^ ((2 * δ : ℂ) + 2 * t * Complex.I)‖
      ≤ C * (4 * Real.pi / X) ^ (2 * δ) * (1 + |t|) ^ (-4 : ℝ) := by
  obtain ⟨C, hC⟩ := DISoft.Phi_decay 2
  refine ⟨max C 0, le_max_right _ _, fun X φ hX hφ hsupp hder δ t hδ => ?_⟩
  have hA : 0 < 4 * Real.pi / X := by positivity
  have hre : ((2 * δ : ℂ) + 2 * t * Complex.I).re = 2 * δ := by simp
  have him : ((2 * δ : ℂ) + 2 * t * Complex.I).im = 2 * t := by simp
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hA, hre]
  have hP := hC X φ hX hφ hsupp hder ((2 * δ : ℂ) + 2 * t * Complex.I)
    (by rw [hre, abs_mul, abs_two]; linarith)
  have ht0 : 0 ≤ |t| := abs_nonneg t
  have h1t : 0 < 1 + |t| := by linarith
  have hyw : |t| ≤ ‖(2 * δ : ℂ) + 2 * t * Complex.I‖ := by
    have := Complex.abs_im_le_norm ((2 * δ : ℂ) + 2 * t * Complex.I)
    rw [him, abs_mul, abs_two] at this
    linarith
  have hP' : ‖Phi X φ ((2 * δ : ℂ) + 2 * t * Complex.I)‖ ≤ max C 0 * (1 + |t|) ^ (-4 : ℝ) := by
    refine hP.trans ?_
    rw [Real.rpow_neg h1t.le, show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast,
      ← div_eq_mul_inv]
    refine (div_le_div_of_nonneg_right (le_max_left C 0) (by positivity)).trans ?_
    exact div_le_div_of_nonneg_left (le_max_right _ _) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) 4)
  have hB0 : 0 ≤ (4 * Real.pi / X) ^ (2 * δ) := Real.rpow_nonneg hA.le _
  calc ‖Phi X φ ((2 * δ : ℂ) + 2 * t * Complex.I)‖ * (4 * Real.pi / X) ^ (2 * δ)
      ≤ max C 0 * (1 + |t|) ^ (-4 : ℝ) * (4 * Real.pi / X) ^ (2 * δ) :=
        mul_le_mul_of_nonneg_right hP' hB0
    _ = max C 0 * (4 * Real.pi / X) ^ (2 * δ) * (1 + |t|) ^ (-4 : ℝ) := by ring

end DISoft.SR
