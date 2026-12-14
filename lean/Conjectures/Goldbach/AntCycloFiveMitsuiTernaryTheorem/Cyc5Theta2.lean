import Mathlib
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Arithmetic
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Characters
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Lattice3
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5HeckeL1
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Theta1

/-!
# Hecke Theta Mellin–Gamma Identities and Unit Fundamental-Domain Unfolding

Provides the 1D/2D Mellin–Gamma identities and the fundamental-domain unfolding
`theta_mellin_eq_LSeries` expressing `10 * π^(-2s) * Γ(s)^2 * hecke_LSeries q χ 0 0 0 s`
as the Mellin transform of `heckeTheta q χ` on `Re(s) > 1`.
-/

namespace Cyc5Mitsui

open Complex Real MeasureTheory Filter Topology

private instance : Countable Cyc5 := Countable.of_equiv (Fin 4 → ℤ) thetaCyc5Equiv.symm

/-! ### Section 1: 1D and 2D Mellin–Gamma Identities -/

private lemma theta_gamma_scale_real {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    IntegrableOn (fun t : ℝ => Real.exp (-(a * t)) * t ^ (σ - 1)) (Set.Ioi 0) ∧
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(a * t)) * t ^ (σ - 1) = a ^ (-σ) * Real.Gamma σ := by
  let f : ℝ → ℝ := fun t => a * t
  have himg : f '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext y; simp only [Set.mem_image, Set.mem_Ioi, f]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact mul_pos ha ht
    · intro hy; exact ⟨y / a, div_pos hy ha, mul_div_cancel₀ y ha.ne'⟩
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt f a (Set.Ioi 0) t := fun t _ => by
    simpa [f] using ((hasDerivAt_id t).const_mul a).hasDerivWithinAt
  have hinj : Set.InjOn f (Set.Ioi 0) := fun x _ y _ h => mul_left_cancel₀ ha.ne' h
  have hg_int : IntegrableOn (fun y : ℝ => Real.exp (-y) * y ^ (σ - 1)) (f '' Set.Ioi 0) := by
    rw [himg]; exact Real.GammaIntegral_convergent hσ
  have hint_pull := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    hderiv hinj (fun y : ℝ => Real.exp (-y) * y ^ (σ - 1))).mp hg_int
  have hcongr : ∀ t ∈ Set.Ioi (0 : ℝ),
      |a| • (Real.exp (-f t) * (f t) ^ (σ - 1)) =
      a ^ σ * (Real.exp (-(a * t)) * t ^ (σ - 1)) := by
    intro t ht
    rw [Set.mem_Ioi] at ht
    rw [smul_eq_mul, abs_of_pos ha]
    dsimp [f]
    rw [Real.mul_rpow ha.le ht.le]
    have ha_pow : a * a ^ (σ - 1) = a ^ σ := by
      conv_lhs => arg 1; rw [← Real.rpow_one a]
      rw [← Real.rpow_add ha]; ring_nf
    linear_combination (Real.exp (-(a * t)) * t ^ (σ - 1)) * ha_pow
  have hint_sc : IntegrableOn (fun t : ℝ => a ^ σ * (Real.exp (-(a * t)) * t ^ (σ - 1))) (Set.Ioi 0) :=
    hint_pull.congr_fun hcongr measurableSet_Ioi
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-(a * t)) * t ^ (σ - 1)) (Set.Ioi 0) := by
    have h1 := hint_sc.const_mul (a ^ σ)⁻¹
    refine h1.congr (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos ha σ).ne', one_mul]
  refine ⟨hint, ?_⟩
  have hch := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun y : ℝ => Real.exp (-y) * y ^ (σ - 1))
  rw [himg, ← Real.Gamma_eq_integral hσ] at hch
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul] at hch
  have hne : a ^ σ ≠ 0 := (Real.rpow_pos_of_pos ha σ).ne'
  rw [Real.rpow_neg ha.le, hch, inv_mul_cancel_left₀ hne]

private lemma theta_gamma_scale {a : ℝ} {s : ℂ} (ha : 0 < a) (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => ((Real.exp (-(a * t)) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)) (Set.Ioi 0) ∧
    ∫ t in Set.Ioi (0 : ℝ), ((Real.exp (-(a * t)) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1) =
      (a : ℂ) ^ (-s) * Complex.Gamma s := by
  let f : ℝ → ℝ := fun t => a * t
  have himg : f '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext y; simp only [Set.mem_image, Set.mem_Ioi, f]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact mul_pos ha ht
    · intro hy; exact ⟨y / a, div_pos hy ha, mul_div_cancel₀ y ha.ne'⟩
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt f a (Set.Ioi 0) t := fun t _ => by
    simpa [f] using ((hasDerivAt_id t).const_mul a).hasDerivWithinAt
  have hinj : Set.InjOn f (Set.Ioi 0) := fun x _ y _ h => mul_left_cancel₀ ha.ne' h
  have hg_int : IntegrableOn (fun y : ℝ => ((Real.exp (-y) : ℝ) : ℂ) * (y : ℂ) ^ (s - 1))
      (f '' Set.Ioi 0) := by
    rw [himg]; exact Complex.GammaIntegral_convergent hs
  have hint_pull := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    hderiv hinj (fun y : ℝ => ((Real.exp (-y) : ℝ) : ℂ) * (y : ℂ) ^ (s - 1))).mp hg_int
  have hcongr : ∀ t ∈ Set.Ioi (0 : ℝ),
      |a| • (((Real.exp (-f t) : ℝ) : ℂ) * (f t : ℂ) ^ (s - 1)) =
      (a : ℂ) ^ s * (((Real.exp (-(a * t)) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)) := by
    intro t ht
    rw [Set.mem_Ioi] at ht
    rw [Complex.real_smul, abs_of_pos ha]
    dsimp [f]
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ha.le ht.le]
    have ha_pow : (a : ℂ) * (a : ℂ) ^ (s - 1) = (a : ℂ) ^ s := by
      conv_lhs => arg 1; rw [← Complex.cpow_one (a : ℂ)]
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ha.ne')]
      ring_nf
    linear_combination (((Real.exp (-(a * t)) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)) * ha_pow
  have hint_sc : IntegrableOn
      (fun t : ℝ => (a : ℂ) ^ s * (((Real.exp (-(a * t)) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)))
      (Set.Ioi 0) :=
    hint_pull.congr_fun hcongr measurableSet_Ioi
  have hne : (a : ℂ) ^ s ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne')]
    exact Complex.exp_ne_zero _
  have hint : IntegrableOn
      (fun t : ℝ => ((Real.exp (-(a * t)) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)) (Set.Ioi 0) := by
    have h1 := hint_sc.const_mul ((a : ℂ) ^ s)⁻¹
    refine h1.congr (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  refine ⟨hint, ?_⟩
  have hch := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun y : ℝ => ((Real.exp (-y) : ℝ) : ℂ) * (y : ℂ) ^ (s - 1))
  rw [himg, show (∫ y in Set.Ioi (0 : ℝ), ((Real.exp (-y) : ℝ) : ℂ) * (y : ℂ) ^ (s - 1)) =
      Complex.GammaIntegral s from rfl, ← Complex.Gamma_eq_integral hs] at hch
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul] at hch
  rw [Complex.cpow_neg, hch, inv_mul_cancel_left₀ hne]

private lemma theta_inner_l_eq {a₁ a₂ u : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hu : 0 < u) :
    Integrable (fun l : ℝ => Real.exp (-(a₁ * u * Real.exp (l / 2) + a₂ * u * Real.exp (-(l / 2))))) ∧
    IntegrableOn (fun t₁ : ℝ => (2 / t₁) * Real.exp (-(a₁ * t₁ + a₂ * u ^ 2 / t₁))) (Set.Ioi 0) ∧
    (∫ l : ℝ, Real.exp (-(a₁ * u * Real.exp (l / 2) + a₂ * u * Real.exp (-(l / 2))))) =
      ∫ t₁ in Set.Ioi (0 : ℝ), (2 / t₁) * Real.exp (-(a₁ * t₁ + a₂ * u ^ 2 / t₁)) := by
  let f : ℝ → ℝ := fun l => u * Real.exp (l / 2)
  have himg : f '' Set.univ = Set.Ioi (0 : ℝ) := by
    ext y; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioi, f]
    constructor
    · rintro ⟨l, rfl⟩; exact mul_pos hu (Real.exp_pos _)
    · intro hy; refine ⟨2 * Real.log (y / u), ?_⟩
      rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.exp_log (div_pos hy hu),
        mul_div_cancel₀ _ hu.ne']
  have hderiv : ∀ l ∈ (Set.univ : Set ℝ), HasDerivWithinAt f ((1 / 2) * f l) Set.univ l := fun l _ => by
    have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) l := by
      simpa using (hasDerivAt_id l).div_const (2 : ℝ)
    have h2 := (Real.hasDerivAt_exp (l / 2)).comp l h1
    have h3 := h2.const_mul u
    refine (h3.congr_deriv ?_).hasDerivWithinAt
    dsimp [f]; ring
  have hinj : Set.InjOn f Set.univ := fun x _ y _ h => by
    have h1 : Real.exp (x / 2) = Real.exp (y / 2) := mul_left_cancel₀ hu.ne' h
    have h2 : x / 2 = y / 2 := Real.exp_injective h1
    linarith
  have hcongr : ∀ l ∈ (Set.univ : Set ℝ),
      |(1 / 2) * f l| • ((2 / f l) * Real.exp (-(a₁ * f l + a₂ * u ^ 2 / f l))) =
      Real.exp (-(a₁ * u * Real.exp (l / 2) + a₂ * u * Real.exp (-(l / 2)))) := by
    intro l _
    have hfpos : 0 < f l := mul_pos hu (Real.exp_pos _)
    rw [smul_eq_mul, abs_of_pos (mul_pos (by norm_num) hfpos)]
    have h1 : (1 / 2) * f l * (2 / f l) = 1 := by field_simp [hfpos.ne']
    have h2 : a₂ * u ^ 2 / f l = a₂ * u * Real.exp (-(l / 2)) := by
      dsimp [f]; rw [Real.exp_neg]; field_simp [hu.ne', (Real.exp_pos (l / 2)).ne']
    rw [← mul_assoc, h1, one_mul, h2]
    dsimp [f]; ring_nf
  -- Prove integrability of the l-side directly via exp(-c * exp(|l|/2))
  have hint_l : Integrable
      (fun l : ℝ => Real.exp (-(a₁ * u * Real.exp (l / 2) + a₂ * u * Real.exp (-(l / 2))))) := by
    have hcont : Continuous
        (fun l : ℝ => Real.exp (-(a₁ * u * Real.exp (l / 2) + a₂ * u * Real.exp (-(l / 2))))) := by
      fun_prop
    set c : ℝ := min (a₁ * u) (a₂ * u)
    have hc : 0 < c := lt_min (mul_pos ha₁ hu) (mul_pos ha₂ hu)
    -- Bound on [0, ∞) by exp(-c * (l/2)) and on (-∞, 0] by exp(c * (l/2))
    have hdom_pos : IntegrableOn (fun l : ℝ => Real.exp (-(c / 2) * l)) (Set.Ioi 0) :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    have hdom_neg : IntegrableOn (fun l : ℝ => Real.exp ((c / 2) * l)) (Set.Iic 0) :=
      integrableOn_exp_mul_Iic (by linarith) 0
    have hle_pos : ∀ l ∈ Set.Ioi (0 : ℝ),
        ‖Real.exp (-(a₁ * u * Real.exp (l / 2) + a₂ * u * Real.exp (-(l / 2))))‖ ≤
        Real.exp (-(c / 2) * l) := by
      intro l hl
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      have h1 : l / 2 ≤ Real.exp (l / 2) := by linarith [Real.add_one_le_exp (l / 2)]
      have h2 : c ≤ a₁ * u := min_le_left _ _
      have h3 : 0 ≤ a₂ * u * Real.exp (-(l / 2)) := by positivity
      have h4 : c * (l / 2) ≤ a₁ * u * Real.exp (l / 2) :=
        mul_le_mul h2 h1 (by linarith [Set.mem_Ioi.mp hl]) (by positivity)
      linarith
    have hle_neg : ∀ l ∈ Set.Iic (0 : ℝ),
        ‖Real.exp (-(a₁ * u * Real.exp (l / 2) + a₂ * u * Real.exp (-(l / 2))))‖ ≤
        Real.exp ((c / 2) * l) := by
      intro l hl
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      have h1 : -(l / 2) ≤ Real.exp (-(l / 2)) := by linarith [Real.add_one_le_exp (-(l / 2))]
      have h2 : c ≤ a₂ * u := min_le_right _ _
      have h3 : 0 ≤ a₁ * u * Real.exp (l / 2) := by positivity
      have h4 : c * (-(l / 2)) ≤ a₂ * u * Real.exp (-(l / 2)) :=
        mul_le_mul h2 h1 (by linarith [Set.mem_Iic.mp hl]) (by positivity)
      linarith
    have hi1 : IntegrableOn
        (fun l : ℝ => Real.exp (-(a₁ * u * Real.exp (l / 2) + a₂ * u * Real.exp (-(l / 2)))))
        (Set.Ioi 0) :=
      hdom_pos.mono' hcont.aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hle_pos))
    have hi2 : IntegrableOn
        (fun l : ℝ => Real.exp (-(a₁ * u * Real.exp (l / 2) + a₂ * u * Real.exp (-(l / 2)))))
        (Set.Iic 0) :=
      hdom_neg.mono' hcont.aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall hle_neg))
    have hunion : Set.Iic (0 : ℝ) ∪ Set.Ioi (0 : ℝ) = Set.univ := Set.Iic_union_Ioi
    rw [← integrableOn_univ, ← hunion]
    exact hi2.union hi1
  have hint_t₁ : IntegrableOn
      (fun t₁ : ℝ => (2 / t₁) * Real.exp (-(a₁ * t₁ + a₂ * u ^ 2 / t₁))) (Set.Ioi 0) := by
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hderiv hinj]
    exact (integrableOn_univ.mpr hint_l).congr_fun (fun l hl => (hcongr l hl).symm) MeasurableSet.univ
  refine ⟨hint_l, hint_t₁, ?_⟩
  have hch := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hderiv hinj
    (fun t₁ : ℝ => (2 / t₁) * Real.exp (-(a₁ * t₁ + a₂ * u ^ 2 / t₁)))
  rw [himg, setIntegral_congr_fun MeasurableSet.univ hcongr, Measure.restrict_univ] at hch
  exact hch.symm

private lemma theta_u_inner_real {a₂ t₁ σ : ℝ} (ha₂ : 0 < a₂) (ht₁ : 0 < t₁) (hσ : 0 < σ) :
    IntegrableOn (fun u : ℝ => (2 / t₁) * Real.exp (-(a₂ * u ^ 2 / t₁)) * u ^ (2 * σ - 1)) (Set.Ioi 0) ∧
    ∫ u in Set.Ioi (0 : ℝ), (2 / t₁) * Real.exp (-(a₂ * u ^ 2 / t₁)) * u ^ (2 * σ - 1) =
      t₁ ^ (σ - 1) * a₂ ^ (-σ) * Real.Gamma σ := by
  let h : ℝ → ℝ := fun u => u ^ 2 / t₁
  have himg : h '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext y; simp only [Set.mem_image, Set.mem_Ioi, h]
    constructor
    · rintro ⟨u, hu, rfl⟩; positivity
    · intro hy; refine ⟨Real.sqrt (y * t₁), Real.sqrt_pos.mpr (mul_pos hy ht₁), ?_⟩
      rw [Real.sq_sqrt (mul_pos hy ht₁).le, mul_div_cancel_right₀ _ ht₁.ne']
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt h (2 * u / t₁) (Set.Ioi 0) u := fun u _ => by
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
      simpa using hasDerivAt_pow 2 u
    simpa [h, mul_div_assoc] using (h1.div_const t₁).hasDerivWithinAt
  have hinj : Set.InjOn h (Set.Ioi 0) := fun x hx y hy heq => by
    have h1 : x ^ 2 = y ^ 2 := by
      have := congrArg (· * t₁) heq
      simpa [h, div_mul_cancel₀ _ ht₁.ne'] using this
    nlinarith [Set.mem_Ioi.mp hx, Set.mem_Ioi.mp hy]
  have hcongr : ∀ u ∈ Set.Ioi (0 : ℝ),
      |2 * u / t₁| • (Real.exp (-(a₂ * h u)) * (h u) ^ (σ - 1)) =
      t₁ ^ (1 - σ) * ((2 / t₁) * Real.exp (-(a₂ * u ^ 2 / t₁)) * u ^ (2 * σ - 1)) := by
    intro u hu
    rw [Set.mem_Ioi] at hu
    rw [smul_eq_mul, abs_of_pos (by positivity)]
    dsimp [h]
    have hpow2 : (u ^ 2) ^ (σ - 1) = u ^ ((2 : ℝ) * (σ - 1)) := by
      rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu.le]; norm_cast
    rw [Real.div_rpow (sq_nonneg u) ht₁.le, hpow2]
    have hpow_u : u * u ^ ((2 : ℝ) * (σ - 1)) = u ^ (2 * σ - 1) := by
      conv_lhs => arg 1; rw [← Real.rpow_one u]
      rw [← Real.rpow_add hu]; congr 1; ring
    have hpow_t : t₁ ^ (1 - σ) = (t₁ ^ (σ - 1))⁻¹ := by
      rw [← Real.rpow_neg ht₁.le]; congr 1; ring
    have harg : a₂ * (u ^ 2 / t₁) = a₂ * u ^ 2 / t₁ := by ring
    rw [harg, hpow_t]
    have hne : t₁ ^ (σ - 1) ≠ 0 := (Real.rpow_pos_of_pos ht₁ _).ne'
    calc 2 * u / t₁ * (Real.exp (-(a₂ * u ^ 2 / t₁)) * (u ^ ((2 : ℝ) * (σ - 1)) / t₁ ^ (σ - 1)))
        = (t₁ ^ (σ - 1))⁻¹ * ((2 / t₁) * Real.exp (-(a₂ * u ^ 2 / t₁)) * (u * u ^ ((2 : ℝ) * (σ - 1)))) := by
          field_simp [ht₁.ne', hne]
      _ = (t₁ ^ (σ - 1))⁻¹ * ((2 / t₁) * Real.exp (-(a₂ * u ^ 2 / t₁)) * u ^ (2 * σ - 1)) := by
          rw [hpow_u]
  have hbase := theta_gamma_scale_real ha₂ hσ
  have hint_pull := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    hderiv hinj (fun y : ℝ => Real.exp (-(a₂ * y)) * y ^ (σ - 1))).mp (by rw [himg]; exact hbase.1)
  have hint_sc : IntegrableOn
      (fun u : ℝ => t₁ ^ (1 - σ) * ((2 / t₁) * Real.exp (-(a₂ * u ^ 2 / t₁)) * u ^ (2 * σ - 1)))
      (Set.Ioi 0) :=
    hint_pull.congr_fun hcongr measurableSet_Ioi
  have hne : t₁ ^ (1 - σ) ≠ 0 := (Real.rpow_pos_of_pos ht₁ _).ne'
  have hint : IntegrableOn
      (fun u : ℝ => (2 / t₁) * Real.exp (-(a₂ * u ^ 2 / t₁)) * u ^ (2 * σ - 1)) (Set.Ioi 0) := by
    refine (hint_sc.const_mul (t₁ ^ (1 - σ))⁻¹).congr (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  refine ⟨hint, ?_⟩
  have hch := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun y : ℝ => Real.exp (-(a₂ * y)) * y ^ (σ - 1))
  rw [himg, hbase.2, setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul] at hch
  have hinv : (t₁ ^ (1 - σ))⁻¹ = t₁ ^ (σ - 1) := by
    rw [← Real.rpow_neg ht₁.le]; congr 1; ring
  calc ∫ u in Set.Ioi (0 : ℝ), (2 / t₁) * Real.exp (-(a₂ * u ^ 2 / t₁)) * u ^ (2 * σ - 1)
      = (t₁ ^ (1 - σ))⁻¹ * (t₁ ^ (1 - σ) *
          ∫ u in Set.Ioi (0 : ℝ), (2 / t₁) * Real.exp (-(a₂ * u ^ 2 / t₁)) * u ^ (2 * σ - 1)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    _ = t₁ ^ (σ - 1) * (a₂ ^ (-σ) * Real.Gamma σ) := by rw [← hch, hinv]
    _ = t₁ ^ (σ - 1) * a₂ ^ (-σ) * Real.Gamma σ := by ring

private lemma theta_u_inner_complex {a₂ t₁ : ℝ} {s : ℂ} (ha₂ : 0 < a₂) (ht₁ : 0 < t₁) (hs : 0 < s.re) :
    IntegrableOn (fun u : ℝ => ((2 / t₁ : ℝ) : ℂ) * ((Real.exp (-(a₂ * u ^ 2 / t₁)) : ℝ) : ℂ) *
      (u : ℂ) ^ (2 * s - 1)) (Set.Ioi 0) ∧
    ∫ u in Set.Ioi (0 : ℝ), ((2 / t₁ : ℝ) : ℂ) * ((Real.exp (-(a₂ * u ^ 2 / t₁)) : ℝ) : ℂ) *
      (u : ℂ) ^ (2 * s - 1) =
      (t₁ : ℂ) ^ (s - 1) * (a₂ : ℂ) ^ (-s) * Complex.Gamma s := by
  let h : ℝ → ℝ := fun u => u ^ 2 / t₁
  have himg : h '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext y; simp only [Set.mem_image, Set.mem_Ioi, h]
    constructor
    · rintro ⟨u, hu, rfl⟩; positivity
    · intro hy; refine ⟨Real.sqrt (y * t₁), Real.sqrt_pos.mpr (mul_pos hy ht₁), ?_⟩
      rw [Real.sq_sqrt (mul_pos hy ht₁).le, mul_div_cancel_right₀ _ ht₁.ne']
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt h (2 * u / t₁) (Set.Ioi 0) u := fun u _ => by
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    simpa [h, mul_div_assoc] using (h1.div_const t₁).hasDerivWithinAt
  have hinj : Set.InjOn h (Set.Ioi 0) := fun x hx y hy heq => by
    have h1 : x ^ 2 = y ^ 2 := by
      have := congrArg (· * t₁) heq
      simpa [h, div_mul_cancel₀ _ ht₁.ne'] using this
    nlinarith [Set.mem_Ioi.mp hx, Set.mem_Ioi.mp hy]
  have hcongr : ∀ u ∈ Set.Ioi (0 : ℝ),
      |2 * u / t₁| • (((Real.exp (-(a₂ * h u)) : ℝ) : ℂ) * (h u : ℂ) ^ (s - 1)) =
      (t₁ : ℂ) ^ (1 - s) * (((2 / t₁ : ℝ) : ℂ) * ((Real.exp (-(a₂ * u ^ 2 / t₁)) : ℝ) : ℂ) *
        (u : ℂ) ^ (2 * s - 1)) := by
    intro u hu
    rw [Set.mem_Ioi] at hu
    rw [Complex.real_smul, abs_of_pos (by positivity)]
    dsimp [h]
    have hdiv : ((u ^ 2 / t₁ : ℝ) : ℂ) ^ (s - 1) = (u : ℂ) ^ (2 * (s - 1)) * (t₁ : ℂ) ^ (1 - s) := by
      have hpos : 0 < u ^ 2 / t₁ := by positivity
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht₁.ne'),
        ← Complex.exp_add, ← Complex.ofReal_log hpos.le, ← Complex.ofReal_log hu.le,
        ← Complex.ofReal_log ht₁.le, Real.log_div (pow_pos hu 2).ne' ht₁.ne', Real.log_pow]
      congr 1; push_cast; ring
    have hu_pow : (u : ℂ) * (u : ℂ) ^ (2 * (s - 1)) = (u : ℂ) ^ (2 * s - 1) := by
      conv_lhs => arg 1; rw [← Complex.cpow_one (u : ℂ)]
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu.ne')]; ring_nf
    have harg : a₂ * (u ^ 2 / t₁) = a₂ * u ^ 2 / t₁ := by ring
    rw [harg, hdiv]
    have hcast : ((2 * u / t₁ : ℝ) : ℂ) = ((2 / t₁ : ℝ) : ℂ) * (u : ℂ) := by push_cast; ring
    rw [hcast]
    linear_combination (t₁ : ℂ) ^ (1 - s) * ((2 / t₁ : ℝ) : ℂ) *
      ((Real.exp (-(a₂ * u ^ 2 / t₁)) : ℝ) : ℂ) * hu_pow
  have hbase := theta_gamma_scale ha₂ hs
  have hint_pull := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    hderiv hinj (fun y : ℝ => ((Real.exp (-(a₂ * y)) : ℝ) : ℂ) * (y : ℂ) ^ (s - 1))).mp
    (by rw [himg]; exact hbase.1)
  have hint_sc : IntegrableOn (fun u : ℝ => (t₁ : ℂ) ^ (1 - s) *
      (((2 / t₁ : ℝ) : ℂ) * ((Real.exp (-(a₂ * u ^ 2 / t₁)) : ℝ) : ℂ) * (u : ℂ) ^ (2 * s - 1)))
      (Set.Ioi 0) :=
    hint_pull.congr_fun hcongr measurableSet_Ioi
  have hne : (t₁ : ℂ) ^ (1 - s) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht₁.ne')]; exact Complex.exp_ne_zero _
  have hint : IntegrableOn (fun u : ℝ => ((2 / t₁ : ℝ) : ℂ) *
      ((Real.exp (-(a₂ * u ^ 2 / t₁)) : ℝ) : ℂ) * (u : ℂ) ^ (2 * s - 1)) (Set.Ioi 0) := by
    refine (hint_sc.const_mul ((t₁ : ℂ) ^ (1 - s))⁻¹).congr (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  refine ⟨hint, ?_⟩
  have hch := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun y : ℝ => ((Real.exp (-(a₂ * y)) : ℝ) : ℂ) * (y : ℂ) ^ (s - 1))
  rw [himg, hbase.2, setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul] at hch
  have hinv : ((t₁ : ℂ) ^ (1 - s))⁻¹ = (t₁ : ℂ) ^ (s - 1) := by
    rw [← Complex.cpow_neg]; congr 1; ring
  calc ∫ u in Set.Ioi (0 : ℝ), ((2 / t₁ : ℝ) : ℂ) *
          ((Real.exp (-(a₂ * u ^ 2 / t₁)) : ℝ) : ℂ) * (u : ℂ) ^ (2 * s - 1)
      = ((t₁ : ℂ) ^ (1 - s))⁻¹ * ((t₁ : ℂ) ^ (1 - s) *
          ∫ u in Set.Ioi (0 : ℝ), ((2 / t₁ : ℝ) : ℂ) *
            ((Real.exp (-(a₂ * u ^ 2 / t₁)) : ℝ) : ℂ) * (u : ℂ) ^ (2 * s - 1)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    _ = (t₁ : ℂ) ^ (s - 1) * ((a₂ : ℂ) ^ (-s) * Complex.Gamma s) := by rw [← hch, hinv]
    _ = (t₁ : ℂ) ^ (s - 1) * (a₂ : ℂ) ^ (-s) * Complex.Gamma s := by ring

set_option maxHeartbeats 400000 in
/-- Single-primary 2D Mellin–Gamma identity (real positive and complex versions). -/
private lemma theta_mellin_single_primary {a₁ a₂ : ℝ} {s : ℂ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hs : 0 < s.re) :
    (IntegrableOn (fun u : ℝ =>
        (∫ l : ℝ, Real.exp (-(a₁ * u * Real.exp (l / 2) + a₂ * u * Real.exp (-(l / 2))))) *
          u ^ (2 * s.re - 1)) (Set.Ioi 0)) ∧
    (∫ u in Set.Ioi (0 : ℝ),
        (∫ l : ℝ, Real.exp (-(a₁ * u * Real.exp (l / 2) + a₂ * u * Real.exp (-(l / 2))))) *
          u ^ (2 * s.re - 1) =
        (a₁ * a₂) ^ (-s.re) * (Real.Gamma s.re) ^ 2) ∧
    (∫ u in Set.Ioi (0 : ℝ),
        ((∫ l : ℝ, Real.exp (-(a₁ * u * Real.exp (l / 2) + a₂ * u * Real.exp (-(l / 2)))) : ℝ) : ℂ) *
          (u : ℂ) ^ (2 * s - 1) =
        ((a₁ * a₂ : ℝ) : ℂ) ^ (-s) * (Complex.Gamma s) ^ 2) := by
  let μ := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))
  let F : ℝ × ℝ → ℂ := fun p =>
    ((2 / p.1 : ℝ) : ℂ) * ((Real.exp (-(a₁ * p.1 + a₂ * p.2 ^ 2 / p.1)) : ℝ) : ℂ) *
      (p.2 : ℂ) ^ (2 * s - 1)
  let Fr : ℝ × ℝ → ℝ := fun p =>
    (2 / p.1) * Real.exp (-(a₁ * p.1 + a₂ * p.2 ^ 2 / p.1)) * p.2 ^ (2 * s.re - 1)
  have hF_meas : AEStronglyMeasurable F (μ.prod μ) := by
    have hcont : ContinuousOn F (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
      refine ContinuousOn.mul ?_ ?_
      · refine ContinuousOn.mul ?_ ?_
        · exact Complex.continuous_ofReal.continuousOn.comp
            (continuousOn_const.div continuousOn_fst fun p hp => hp.1.ne') (Set.mapsTo_univ _ _)
        · refine Complex.continuous_ofReal.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
          refine Real.continuous_exp.continuousOn.comp (ContinuousOn.neg ?_) (Set.mapsTo_univ _ _)
          exact (continuousOn_const.mul continuousOn_fst).add
            ((continuousOn_const.mul (continuousOn_snd.pow 2)).div continuousOn_fst fun p hp => hp.1.ne')
      · exact (Complex.continuous_ofReal.continuousOn.comp continuousOn_snd
          (Set.mapsTo_univ _ _)).cpow_const fun p hp => Complex.ofReal_mem_slitPlane.mpr hp.2
    have hprod_eq : μ.prod μ = (volume.prod volume).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
      Measure.prod_restrict (Set.Ioi 0) (Set.Ioi 0)
    rw [hprod_eq]
    exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
  have hFr_meas : AEStronglyMeasurable Fr (μ.prod μ) := by
    have hcont : ContinuousOn Fr (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
      refine ContinuousOn.mul ?_ ?_
      · refine ContinuousOn.mul ?_ ?_
        · exact continuousOn_const.div continuousOn_fst fun p hp => hp.1.ne'
        · refine Real.continuous_exp.continuousOn.comp (ContinuousOn.neg ?_) (Set.mapsTo_univ _ _)
          exact (continuousOn_const.mul continuousOn_fst).add
            ((continuousOn_const.mul (continuousOn_snd.pow 2)).div continuousOn_fst fun p hp => hp.1.ne')
      · exact continuousOn_snd.rpow_const fun p hp => Or.inl hp.2.ne'
    have hprod_eq : μ.prod μ = (volume.prod volume).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
      Measure.prod_restrict (Set.Ioi 0) (Set.Ioi 0)
    rw [hprod_eq]
    exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
  have hnorm_eq : ∀ t₁ ∈ Set.Ioi (0 : ℝ), ∀ u ∈ Set.Ioi (0 : ℝ),
      ‖F (t₁, u)‖ = Fr (t₁, u) := by
    intro t₁ ht₁ u hu
    rw [Set.mem_Ioi] at ht₁ hu
    dsimp [F, Fr]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_cpow_eq_rpow_re_of_pos hu]
    simp
  have hsplit_exp_r : ∀ t₁ u : ℝ,
      Fr (t₁, u) = Real.exp (-(a₁ * t₁)) * ((2 / t₁) * Real.exp (-(a₂ * u ^ 2 / t₁)) * u ^ (2 * s.re - 1)) := by
    intro t₁ u; dsimp [Fr]
    rw [show -(a₁ * t₁ + a₂ * u ^ 2 / t₁) = -(a₁ * t₁) + -(a₂ * u ^ 2 / t₁) by ring, Real.exp_add]
    ring
  have hsplit_exp_c : ∀ t₁ u : ℝ,
      F (t₁, u) = ((Real.exp (-(a₁ * t₁)) : ℝ) : ℂ) *
        (((2 / t₁ : ℝ) : ℂ) * ((Real.exp (-(a₂ * u ^ 2 / t₁)) : ℝ) : ℂ) * (u : ℂ) ^ (2 * s - 1)) := by
    intro t₁ u; dsimp [F]
    rw [show -(a₁ * t₁ + a₂ * u ^ 2 / t₁) = -(a₁ * t₁) + -(a₂ * u ^ 2 / t₁) by ring, Real.exp_add,
      Complex.ofReal_mul]
    ring
  have hFr_int : Integrable Fr (μ.prod μ) := by
    rw [integrable_prod_iff hFr_meas]
    constructor
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t₁ ht₁ => ?_)
      have h1 := (theta_u_inner_real ha₂ ht₁ hs).1.const_mul (Real.exp (-(a₁ * t₁)))
      exact h1.congr (Eventually.of_forall fun u => (hsplit_exp_r t₁ u).symm)
    · have h1 := (theta_gamma_scale_real ha₁ hs).1.mul_const (a₂ ^ (-s.re) * Real.Gamma s.re)
      refine h1.congr ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t₁ ht₁ => ?_))
      rw [Set.mem_Ioi] at ht₁
      have hnonneg : ∀ u ∈ Set.Ioi (0 : ℝ), ‖Fr (t₁, u)‖ = Fr (t₁, u) := fun u hu => by
        rw [Set.mem_Ioi] at hu; dsimp [Fr]; exact Real.norm_of_nonneg (by positivity)
      change _ = ∫ u in Set.Ioi (0 : ℝ), ‖Fr (t₁, u)‖
      rw [setIntegral_congr_fun measurableSet_Ioi hnonneg]
      simp_rw [hsplit_exp_r t₁]
      rw [integral_const_mul, (theta_u_inner_real ha₂ ht₁ hs).2]
      ring
  have hF_int : Integrable F (μ.prod μ) := by
    refine hFr_int.mono' hF_meas ?_
    have hprod_eq : μ.prod μ = (volume.prod volume).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
      Measure.prod_restrict (Set.Ioi 0) (Set.Ioi 0)
    rw [hprod_eq, ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)]
    exact Eventually.of_forall fun ⟨t₁, u⟩ ⟨ht₁, hu⟩ => (hnorm_eq t₁ ht₁ u hu).le
  have hinner_u_r : ∀ u ∈ Set.Ioi (0 : ℝ),
      (∫ t₁, Fr (t₁, u) ∂μ) =
      (∫ l : ℝ, Real.exp (-(a₁ * u * Real.exp (l / 2) + a₂ * u * Real.exp (-(l / 2))))) *
        u ^ (2 * s.re - 1) := by
    intro u hu
    rw [Set.mem_Ioi] at hu
    change (∫ t₁ in Set.Ioi (0 : ℝ), (2 / t₁) * Real.exp (-(a₁ * t₁ + a₂ * u ^ 2 / t₁)) *
      u ^ (2 * s.re - 1)) = _
    rw [integral_mul_const, (theta_inner_l_eq ha₁ ha₂ hu).2.2]
  have hinner_u_c : ∀ u ∈ Set.Ioi (0 : ℝ),
      (∫ t₁, F (t₁, u) ∂μ) =
      ((∫ l : ℝ, Real.exp (-(a₁ * u * Real.exp (l / 2) + a₂ * u * Real.exp (-(l / 2)))) : ℝ) : ℂ) *
        (u : ℂ) ^ (2 * s - 1) := by
    intro u hu
    rw [Set.mem_Ioi] at hu
    change (∫ t₁ in Set.Ioi (0 : ℝ), ((2 / t₁ : ℝ) : ℂ) *
      ((Real.exp (-(a₁ * t₁ + a₂ * u ^ 2 / t₁)) : ℝ) : ℂ) * (u : ℂ) ^ (2 * s - 1)) = _
    rw [integral_mul_const]
    congr 1
    have hreal : (∫ t₁ in Set.Ioi (0 : ℝ), ((2 / t₁ : ℝ) : ℂ) *
        ((Real.exp (-(a₁ * t₁ + a₂ * u ^ 2 / t₁)) : ℝ) : ℂ)) =
        (((∫ t₁ in Set.Ioi (0 : ℝ), (2 / t₁) * Real.exp (-(a₁ * t₁ + a₂ * u ^ 2 / t₁))) : ℝ) : ℂ) := by
      simp_rw [← Complex.ofReal_mul]
      exact integral_ofReal
    rw [hreal, (theta_inner_l_eq ha₁ ha₂ hu).2.2]
  have hreal_int : IntegrableOn (fun u : ℝ =>
      (∫ l : ℝ, Real.exp (-(a₁ * u * Real.exp (l / 2) + a₂ * u * Real.exp (-(l / 2))))) *
        u ^ (2 * s.re - 1)) (Set.Ioi 0) :=
    (hFr_int.swap.integral_prod_left).congr
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hinner_u_r))
  have hreal_eq : ∫ u in Set.Ioi (0 : ℝ),
      (∫ l : ℝ, Real.exp (-(a₁ * u * Real.exp (l / 2) + a₂ * u * Real.exp (-(l / 2))))) *
        u ^ (2 * s.re - 1) = (a₁ * a₂) ^ (-s.re) * (Real.Gamma s.re) ^ 2 := by
    rw [← setIntegral_congr_fun measurableSet_Ioi hinner_u_r]
    change (∫ u, (∫ t₁, Fr (t₁, u) ∂μ) ∂μ) = _
    rw [← integral_integral_swap hFr_int]
    have hinner : ∀ t₁ ∈ Set.Ioi (0 : ℝ),
        (∫ u, Fr (t₁, u) ∂μ) =
        (Real.exp (-(a₁ * t₁)) * t₁ ^ (s.re - 1)) * (a₂ ^ (-s.re) * Real.Gamma s.re) := by
      intro t₁ ht₁
      change (∫ u in Set.Ioi (0 : ℝ), Fr (t₁, u)) = _
      simp_rw [hsplit_exp_r t₁]
      rw [integral_const_mul, (theta_u_inner_real ha₂ ht₁ hs).2]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_mul_const,
      (theta_gamma_scale_real ha₁ hs).2, Real.mul_rpow ha₁.le ha₂.le]
    ring
  have hcomp_eq : ∫ u in Set.Ioi (0 : ℝ),
      ((∫ l : ℝ, Real.exp (-(a₁ * u * Real.exp (l / 2) + a₂ * u * Real.exp (-(l / 2)))) : ℝ) : ℂ) *
        (u : ℂ) ^ (2 * s - 1) = ((a₁ * a₂ : ℝ) : ℂ) ^ (-s) * (Complex.Gamma s) ^ 2 := by
    rw [← setIntegral_congr_fun measurableSet_Ioi hinner_u_c]
    change (∫ u, (∫ t₁, F (t₁, u) ∂μ) ∂μ) = _
    rw [← integral_integral_swap hF_int]
    have hinner : ∀ t₁ ∈ Set.Ioi (0 : ℝ),
        (∫ u, F (t₁, u) ∂μ) =
        (((Real.exp (-(a₁ * t₁)) : ℝ) : ℂ) * (t₁ : ℂ) ^ (s - 1)) *
          ((a₂ : ℂ) ^ (-s) * Complex.Gamma s) := by
      intro t₁ ht₁
      change (∫ u in Set.Ioi (0 : ℝ), F (t₁, u)) = _
      simp_rw [hsplit_exp_c t₁]
      rw [integral_const_mul, (theta_u_inner_complex ha₂ ht₁ hs).2]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_mul_const,
      (theta_gamma_scale ha₁ hs).2, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg ha₁.le ha₂.le]
    ring
  exact ⟨hreal_int, hreal_eq, hcomp_eq⟩

/-! ### Section 2: Unit Fundamental-Domain Decomposition and Mellin Representation -/

/-- Canonical bijection `Fin 10 × ℤ × {x // IsPrimary x} ≃ {x // x ≠ 0}` via `unit_classification`. -/
private noncomputable def thetaUnitPrimaryEquiv :
    (Fin 10 × ℤ × {x : Cyc5 // IsPrimary x}) ≃ {x : Cyc5 // x ≠ 0} := by
  refine Equiv.ofBijective
    (fun p => ⟨negZeta ^ p.1.val * phiZpow p.2.1 * p.2.2.1,
      mul_ne_zero (mul_ne_zero (isUnit_negZeta.pow p.1.val).ne_zero (isUnit_phiZpow p.2.1).ne_zero)
        p.2.2.2.1⟩) ?_
  constructor
  · rintro ⟨r1, k1, ⟨x1, hx1⟩⟩ ⟨r2, k2, ⟨x2, hx2⟩⟩ h
    have hv : negZeta ^ r1.val * phiZpow k1 * x1 = negZeta ^ r2.val * phiZpow k2 * x2 :=
      congrArg Subtype.val h
    have hu1 : IsUnit (negZeta ^ r1.val * phiZpow k1) :=
      (isUnit_negZeta.pow r1.val).mul (isUnit_phiZpow k1)
    have hu2 : IsUnit (negZeta ^ r2.val * phiZpow k2) :=
      (isUnit_negZeta.pow r2.val).mul (isUnit_phiZpow k2)
    have hass : Associated x1 x2 := by
      refine ⟨hu1.unit * hu2.unit⁻¹, ?_⟩
      have hmul : x1 * (hu1.unit : Cyc5) = x2 * (hu2.unit : Cyc5) := by
        simpa [hu1.unit_spec, hu2.unit_spec, mul_comm] using hv
      calc x1 * ((hu1.unit * hu2.unit⁻¹ : Cyc5ˣ) : Cyc5)
          = x1 * (hu1.unit : Cyc5) * ((hu2.unit⁻¹ : Cyc5ˣ) : Cyc5) := by
            rw [Units.val_mul, mul_assoc]
        _ = x2 * (hu2.unit : Cyc5) * ((hu2.unit⁻¹ : Cyc5ˣ) : Cyc5) := by rw [hmul]
        _ = x2 * ((hu2.unit * hu2.unit⁻¹ : Cyc5ˣ) : Cyc5) := by rw [Units.val_mul, mul_assoc]
        _ = x2 := by simp
    have hx_eq : x1 = x2 := by
      have htp := toPrimary_eq_of_associated hass
      rwa [toPrimary_eq_self hx1, toPrimary_eq_self hx2] at htp
    subst hx_eq
    have hu_eq : negZeta ^ r1.val * phiZpow k1 = negZeta ^ r2.val * phiZpow k2 :=
      mul_right_cancel₀ hx1.1 hv
    have hk_eq : k1 = k2 := by
      have hn := congrArg (fun z : Cyc5 => ‖emb1 z‖) hu_eq
      simp only [map_mul, norm_mul, norm_emb1_negZeta_pow, one_mul, norm_emb1_phiZpow] at hn
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (zpow_lt_zpow_right₀ phi_gt_one hlt).ne hn
      · exact (zpow_lt_zpow_right₀ phi_gt_one hgt).ne hn.symm
    subst hk_eq
    have hr_eq : negZeta ^ r1.val = negZeta ^ r2.val :=
      mul_right_cancel₀ (isUnit_phiZpow k1).ne_zero hu_eq
    have hr_fin : r1 = r2 := by
      have hex := exists_unique_negZeta_arg (emb1 (negZeta ^ r1.val))⁻¹
        (inv_ne_zero (emb1_ne_zero (isUnit_negZeta.pow r1.val).ne_zero))
      have h1 : arg2Pi ((emb1 (negZeta ^ r1.val))⁻¹ * emb1 (negZeta ^ r1.val)) < 2 * Real.pi / 10 := by
        rw [inv_mul_cancel₀ (emb1_ne_zero (isUnit_negZeta.pow r1.val).ne_zero)]
        have : arg2Pi (1 : ℂ) = 0 := by unfold arg2Pi; simp [Complex.arg_one]
        rw [this]; positivity
      have h2 : arg2Pi ((emb1 (negZeta ^ r1.val))⁻¹ * emb1 (negZeta ^ r2.val)) < 2 * Real.pi / 10 := by
        rw [← hr_eq]; exact h1
      exact hex.unique h1 h2
    subst hr_fin; rfl
  · rintro ⟨x, hx⟩
    let x0 := toPrimary x
    have hx0 : IsPrimary x0 := isPrimary_toPrimary hx
    have hass : Associated x0 x := (toPrimary_associated hx).symm
    rcases hass with ⟨u, hu⟩
    obtain ⟨r, k, huk⟩ := unit_classification u.isUnit
    refine ⟨(r, k, ⟨x0, hx0⟩), Subtype.ext ?_⟩
    change negZeta ^ r.val * phiZpow k * x0 = x
    rw [← huk, mul_comm, hu]

private lemma theta_integral_real_eq_tsum_Ioc {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg : Integrable g) :
    (∑' k : ℤ, ∫ l in Set.Ioc 0 L, g (l + (k : ℝ) * L)) = ∫ y : ℝ, g y := by
  let S : ℤ → Set ℝ := fun k => Set.Ioc ((k : ℝ) * L) (((k : ℝ) + 1) * L)
  have hmeas : ∀ k : ℤ, MeasurableSet (S k) := fun _ => measurableSet_Ioc
  have hdisj : Pairwise (Function.onFun Disjoint S) := by
    intro k1 k2 hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy1 hy2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk : (k1 : ℝ) + 1 ≤ (k2 : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      have hmul : ((k1 : ℝ) + 1) * L ≤ (k2 : ℝ) * L := mul_le_mul_of_nonneg_right hk hL.le
      linarith [hy1.2, hy2.1]
    · have hk : (k2 : ℝ) + 1 ≤ (k1 : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      have hmul : ((k2 : ℝ) + 1) * L ≤ (k1 : ℝ) * L := mul_le_mul_of_nonneg_right hk hL.le
      linarith [hy2.2, hy1.1]
  have hunion : (⋃ k : ℤ, S k) = Set.univ := by
    ext y; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, S, Set.mem_Ioc]
    refine ⟨⌈y / L⌉ - 1, ?_, ?_⟩
    · have h1 := Int.ceil_lt_add_one (y / L)
      have h2 : (((⌈y / L⌉ - 1 : ℤ) : ℝ)) < y / L := by push_cast; linarith
      exact (lt_div_iff₀ hL).mp h2
    · have h1 := Int.le_ceil (y / L)
      have h2 : y / L ≤ (((⌈y / L⌉ - 1 : ℤ) : ℝ) + 1) := by push_cast; linarith
      exact (div_le_iff₀ hL).mp h2
  have htsum := integral_iUnion hmeas hdisj (by rw [hunion]; exact hg.integrableOn)
  rw [hunion, Measure.restrict_univ] at htsum
  rw [htsum]
  refine tsum_congr fun k => ?_
  have hle : (k : ℝ) * L ≤ ((k : ℝ) + 1) * L := by nlinarith
  rw [← intervalIntegral.integral_of_le hL.le, ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_comp_add_right]
  have h1 : (0 : ℝ) + (k : ℝ) * L = (k : ℝ) * L := zero_add _
  have h2 : L + (k : ℝ) * L = ((k : ℝ) + 1) * L := by ring
  rw [h1, h2]

private lemma theta_unfold_pointwise (q : ℕ) [NeZero q] (χ : hecke_Char q)
    (hunit : ∀ u : Cyc5, IsUnit u → hecke_charEval χ u = 1) {u : ℝ} (hu : 0 < u) (l : ℝ) :
    heckeTheta q χ (u * Real.exp (l / 2)) (u * Real.exp (-(l / 2))) - hecke_charEval χ 0 =
    10 * ∑' p : {x : Cyc5 // IsPrimary x} × ℤ, hecke_charEval χ p.1.1 *
      ((Real.exp (-(Real.pi * ‖emb1 p.1.1‖ ^ 2 * u * Real.exp ((l + (p.2 : ℝ) * (4 * Real.log phi)) / 2) +
        Real.pi * ‖emb2 p.1.1‖ ^ 2 * u * Real.exp (-((l + (p.2 : ℝ) * (4 * Real.log phi)) / 2)))) : ℝ) : ℂ) := by
  set L : ℝ := 4 * Real.log phi
  set t₁ : ℝ := u * Real.exp (l / 2)
  set t₂ : ℝ := u * Real.exp (-(l / 2))
  have ht₁ : 0 < t₁ := mul_pos hu (Real.exp_pos _)
  have ht₂ : 0 < t₂ := mul_pos hu (Real.exp_pos _)
  have hsum := theta_summable_heckeTheta q χ ht₁ ht₂
  have hsub : heckeTheta q χ t₁ t₂ - hecke_charEval χ 0 =
      ∑' x : {x : Cyc5 // x ≠ 0}, hecke_charEval χ x.1 *
        Complex.exp (-Real.pi * ((t₁ * ‖emb1 x.1‖ ^ 2 + t₂ * ‖emb2 x.1‖ ^ 2 : ℝ) : ℂ)) := by
    unfold heckeTheta
    have h0 : hecke_charEval χ 0 =
        hecke_charEval χ 0 * Complex.exp (-Real.pi * ((t₁ * ‖emb1 0‖ ^ 2 + t₂ * ‖emb2 0‖ ^ 2 : ℝ) : ℂ)) := by
      simp
    have hsp := hsum.tsum_eq_add_tsum_ite (0 : Cyc5)
    rw [hsp, ← h0, add_sub_cancel_left]
    change _ = ∑' x : ({x : Cyc5 | x ≠ 0} : Set Cyc5), hecke_charEval χ x.1 *
        Complex.exp (-Real.pi * ((t₁ * ‖emb1 x.1‖ ^ 2 + t₂ * ‖emb2 x.1‖ ^ 2 : ℝ) : ℂ))
    rw [tsum_subtype (s := {x : Cyc5 | x ≠ 0}) (f := fun x : Cyc5 => hecke_charEval χ x *
        Complex.exp (-Real.pi * ((t₁ * ‖emb1 x‖ ^ 2 + t₂ * ‖emb2 x‖ ^ 2 : ℝ) : ℂ)))]
    refine tsum_congr fun x => ?_
    by_cases hx : x = 0 <;> simp [Set.indicator, hx]
  rw [hsub, ← thetaUnitPrimaryEquiv.tsum_eq]
  have hterm : ∀ p : Fin 10 × ℤ × {x : Cyc5 // IsPrimary x},
      hecke_charEval χ (thetaUnitPrimaryEquiv p).1 *
        Complex.exp (-Real.pi * ((t₁ * ‖emb1 (thetaUnitPrimaryEquiv p).1‖ ^ 2 +
          t₂ * ‖emb2 (thetaUnitPrimaryEquiv p).1‖ ^ 2 : ℝ) : ℂ)) =
      hecke_charEval χ p.2.2.1 *
        ((Real.exp (-(Real.pi * ‖emb1 p.2.2.1‖ ^ 2 * u * Real.exp ((l + (p.2.1 : ℝ) * L) / 2) +
          Real.pi * ‖emb2 p.2.2.1‖ ^ 2 * u * Real.exp (-((l + (p.2.1 : ℝ) * L) / 2)))) : ℝ) : ℂ) := by
    rintro ⟨r, k, ⟨x, hx⟩⟩
    change hecke_charEval χ (negZeta ^ r.val * phiZpow k * x) *
        Complex.exp (-Real.pi * ((t₁ * ‖emb1 (negZeta ^ r.val * phiZpow k * x)‖ ^ 2 +
          t₂ * ‖emb2 (negZeta ^ r.val * phiZpow k * x)‖ ^ 2 : ℝ) : ℂ)) = _
    have hcu : hecke_charEval χ (negZeta ^ r.val * phiZpow k * x) = hecke_charEval χ x := by
      rw [hecke_charEval_mul, hunit _ ((isUnit_negZeta.pow r.val).mul (isUnit_phiZpow k)), one_mul]
    rw [hcu, Complex.ofReal_exp]
    congr 1
    have harg : -Real.pi * ((t₁ * ‖emb1 (negZeta ^ r.val * phiZpow k * x)‖ ^ 2 +
        t₂ * ‖emb2 (negZeta ^ r.val * phiZpow k * x)‖ ^ 2 : ℝ) : ℂ) =
        ((-(Real.pi * ‖emb1 x‖ ^ 2 * u * Real.exp ((l + (k : ℝ) * L) / 2) +
          Real.pi * ‖emb2 x‖ ^ 2 * u * Real.exp (-((l + (k : ℝ) * L) / 2))) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul]
      congr 1
      simp only [map_mul, norm_mul, norm_emb1_negZeta_pow, norm_emb2_negZeta_pow, one_mul,
        norm_emb1_phiZpow, norm_emb2_phiZpow, mul_pow]
      have hp1 : (phi ^ k) ^ 2 = Real.exp ((k : ℝ) * L / 2) := by
        rw [← Real.rpow_intCast phi k, ← Real.rpow_natCast _ 2, ← Real.rpow_mul phi_pos.le,
          Real.rpow_def_of_pos phi_pos]
        congr 1; dsimp [L]; ring
      have hp2 : (phi ^ (-k)) ^ 2 = Real.exp (-((k : ℝ) * L / 2)) := by
        rw [← Real.rpow_intCast phi (-k), ← Real.rpow_natCast _ 2, ← Real.rpow_mul phi_pos.le,
          Real.rpow_def_of_pos phi_pos]
        congr 1; dsimp [L]; push_cast; ring
      have he1 : Real.exp ((l + (k : ℝ) * L) / 2) = Real.exp (l / 2) * Real.exp ((k : ℝ) * L / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (-((l + (k : ℝ) * L) / 2)) =
          Real.exp (-(l / 2)) * Real.exp (-((k : ℝ) * L / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hp1, hp2, he1, he2]; dsimp [t₁, t₂]; ring
    rw [harg]
  simp_rw [hterm]
  have hsum_all : Summable (fun p : Fin 10 × ℤ × {x : Cyc5 // IsPrimary x} =>
      hecke_charEval χ p.2.2.1 *
        ((Real.exp (-(Real.pi * ‖emb1 p.2.2.1‖ ^ 2 * u * Real.exp ((l + (p.2.1 : ℝ) * L) / 2) +
          Real.pi * ‖emb2 p.2.2.1‖ ^ 2 * u * Real.exp (-((l + (p.2.1 : ℝ) * L) / 2)))) : ℝ) : ℂ)) := by
    simp_rw [← hterm]
    exact thetaUnitPrimaryEquiv.summable_iff.mpr (hsum.subtype _)
  rw [hsum_all.tsum_prod' (fun r => hsum_all.comp_injective (fun _ _ h => congrArg Prod.snd h))]
  dsimp only
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat]
  exact congrArg ((10 : ℂ) * ·) ((Equiv.prodComm ℤ {x : Cyc5 // IsPrimary x}).tsum_eq
    (fun p : {x : Cyc5 // IsPrimary x} × ℤ => hecke_charEval χ p.1.1 *
      ((Real.exp (-(Real.pi * ‖emb1 p.1.1‖ ^ 2 * u * Real.exp ((l + (p.2 : ℝ) * L) / 2) +
        Real.pi * ‖emb2 p.1.1‖ ^ 2 * u * Real.exp (-((l + (p.2 : ℝ) * L) / 2)))) : ℝ) : ℂ)))

private lemma theta_unfold_dom_summable {u : ℝ} (hu : 0 < u) :
    Summable (fun p : {x : Cyc5 // IsPrimary x} × ℤ =>
      Real.exp (-(Real.pi * (u / phi ^ 2) * (‖emb1 (phiZpow p.2 * p.1.1)‖ ^ 2 +
        ‖emb2 (phiZpow p.2 * p.1.1)‖ ^ 2)))) := by
  have hbase := theta_summable_heckeTheta 1 1 (div_pos hu (pow_pos phi_pos 2))
    (div_pos hu (pow_pos phi_pos 2))
  have hnorm := hbase.norm
  have hinj : Function.Injective (fun p : {x : Cyc5 // IsPrimary x} × ℤ => phiZpow p.2 * p.1.1) := by
    rintro ⟨x1, k1⟩ ⟨x2, k2⟩ h
    have h1 : thetaUnitPrimaryEquiv (0, k1, x1) = thetaUnitPrimaryEquiv (0, k2, x2) := by
      apply Subtype.ext
      change negZeta ^ (0 : ℕ) * phiZpow k1 * x1.1 = negZeta ^ (0 : ℕ) * phiZpow k2 * x2.1
      rw [pow_zero, one_mul, one_mul]; exact h
    have h2 := thetaUnitPrimaryEquiv.injective h1
    exact Prod.ext (congrArg (fun q => q.2.2) h2) (congrArg (fun q => q.2.1) h2)
  refine (hnorm.comp_injective hinj).congr fun p => ?_
  dsimp [Function.comp_apply]
  have h1 : hecke_charEval (1 : hecke_Char 1) (phiZpow p.2 * p.1.1) = 1 := by
    rw [hecke_charEval_principal]; simp [isCoprime_one_right]
  rw [h1, one_mul, Complex.norm_exp]
  have hre : (-Real.pi * ((u / phi ^ 2 * ‖emb1 (phiZpow p.2 * p.1.1)‖ ^ 2 +
      u / phi ^ 2 * ‖emb2 (phiZpow p.2 * p.1.1)‖ ^ 2 : ℝ) : ℂ)).re =
      -(Real.pi * (u / phi ^ 2) * (‖emb1 (phiZpow p.2 * p.1.1)‖ ^ 2 +
        ‖emb2 (phiZpow p.2 * p.1.1)‖ ^ 2)) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
  rw [hre]

private lemma theta_unfold_pt_bound (q : ℕ) [NeZero q] (χ : hecke_Char q)
    {u : ℝ} (hu : 0 < u) (p : {x : Cyc5 // IsPrimary x} × ℤ)
    {l : ℝ} (hl : l ∈ Set.Ioc (0 : ℝ) (4 * Real.log phi)) :
    ‖hecke_charEval χ p.1.1 *
      ((Real.exp (-(Real.pi * ‖emb1 p.1.1‖ ^ 2 * u * Real.exp ((l + (p.2 : ℝ) * (4 * Real.log phi)) / 2) +
        Real.pi * ‖emb2 p.1.1‖ ^ 2 * u * Real.exp (-((l + (p.2 : ℝ) * (4 * Real.log phi)) / 2)))) : ℝ) : ℂ)‖ ≤
    Real.exp (-(Real.pi * (u / phi ^ 2) * (‖emb1 (phiZpow p.2 * p.1.1)‖ ^ 2 +
      ‖emb2 (phiZpow p.2 * p.1.1)‖ ^ 2))) := by
  rcases p with ⟨⟨x, hx⟩, k⟩
  rcases hl with ⟨hl0, hl1⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc ‖hecke_charEval χ x‖ * _
      ≤ 1 * _ := mul_le_mul_of_nonneg_right (hecke_norm_charEval_le_one χ x) (Real.exp_pos _).le
    _ ≤ _ := by
        rw [one_mul]; apply Real.exp_le_exp.mpr
        have he1 : (phi ^ 2)⁻¹ ≤ Real.exp (l / 2) :=
          (inv_le_one_of_one_le₀ (by nlinarith [phi_gt_one])).trans (Real.one_le_exp (by linarith))
        have he2 : (phi ^ 2)⁻¹ ≤ Real.exp (-(l / 2)) := by
          rw [← Real.exp_log (pow_pos phi_pos 2), ← Real.exp_neg]
          apply Real.exp_le_exp.mpr
          rw [Real.log_pow]; push_cast; linarith
        have hp1 : Real.exp ((l + (k : ℝ) * (4 * Real.log phi)) / 2) = Real.exp (l / 2) * (phi ^ k) ^ 2 := by
          rw [← Real.rpow_intCast phi k, ← Real.rpow_natCast _ 2, ← Real.rpow_mul phi_pos.le,
            Real.rpow_def_of_pos phi_pos, ← Real.exp_add]
          congr 1; push_cast; ring
        have hp2 : Real.exp (-((l + (k : ℝ) * (4 * Real.log phi)) / 2)) = Real.exp (-(l / 2)) * (phi ^ (-k)) ^ 2 := by
          rw [← Real.rpow_intCast phi (-k), ← Real.rpow_natCast _ 2, ← Real.rpow_mul phi_pos.le,
            Real.rpow_def_of_pos phi_pos, ← Real.exp_add]
          congr 1; push_cast; ring
        rw [hp1, hp2]
        simp only [map_mul, norm_mul, norm_emb1_phiZpow, norm_emb2_phiZpow, mul_pow]
        have ht1 : u / phi ^ 2 ≤ u * Real.exp (l / 2) := by
          rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left he1 hu.le
        have ht2 : u / phi ^ 2 ≤ u * Real.exp (-(l / 2)) := by
          rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left he2 hu.le
        have hnn1 : 0 ≤ Real.pi * ‖emb1 x‖ ^ 2 * (phi ^ k) ^ 2 := by positivity
        have hnn2 : 0 ≤ Real.pi * ‖emb2 x‖ ^ 2 * (phi ^ (-k)) ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left ht1 hnn1, mul_le_mul_of_nonneg_left ht2 hnn2]

set_option maxHeartbeats 400000 in
private lemma theta_unfold_l_integral (q : ℕ) [NeZero q] (χ : hecke_Char q)
    (hunit : ∀ u : Cyc5, IsUnit u → hecke_charEval χ u = 1) {u : ℝ} (hu : 0 < u) :
    (∫ l in Set.Ioc (0 : ℝ) (4 * Real.log phi),
      (heckeTheta q χ (u * Real.exp (l / 2)) (u * Real.exp (-(l / 2))) - hecke_charEval χ 0)) =
    10 * ∑' x : {x : Cyc5 // IsPrimary x}, hecke_charEval χ x.1 *
      ((∫ y : ℝ, Real.exp (-(Real.pi * ‖emb1 x.1‖ ^ 2 * u * Real.exp (y / 2) +
        Real.pi * ‖emb2 x.1‖ ^ 2 * u * Real.exp (-(y / 2)))) : ℝ) : ℂ) := by
  set L : ℝ := 4 * Real.log phi
  have hL : 0 < L := by dsimp [L]; linarith [Real.log_pos phi_gt_one]
  have hsum_dom := theta_unfold_dom_summable hu
  have hpt_bd : ∀ p : {x : Cyc5 // IsPrimary x} × ℤ, ∀ l ∈ Set.Ioc (0 : ℝ) L,
      ‖hecke_charEval χ p.1.1 *
        ((Real.exp (-(Real.pi * ‖emb1 p.1.1‖ ^ 2 * u * Real.exp ((l + (p.2 : ℝ) * L) / 2) +
          Real.pi * ‖emb2 p.1.1‖ ^ 2 * u * Real.exp (-((l + (p.2 : ℝ) * L) / 2)))) : ℝ) : ℂ)‖ ≤
      Real.exp (-(Real.pi * (u / phi ^ 2) * (‖emb1 (phiZpow p.2 * p.1.1)‖ ^ 2 +
        ‖emb2 (phiZpow p.2 * p.1.1)‖ ^ 2))) :=
    fun p _ hl => theta_unfold_pt_bound q χ hu p hl
  -- Swap ∫_{Ioc 0 L} and ∑'_p via integral_tsum
  rw [setIntegral_congr_fun measurableSet_Ioc (fun l _ => theta_unfold_pointwise q χ hunit hu l),
    integral_const_mul]
  refine congrArg ((10 : ℂ) * ·) ?_
  have hcont_p : ∀ p : {x : Cyc5 // IsPrimary x} × ℤ, Continuous (fun l : ℝ =>
      hecke_charEval χ p.1.1 *
        ((Real.exp (-(Real.pi * ‖emb1 p.1.1‖ ^ 2 * u * Real.exp ((l + (p.2 : ℝ) * L) / 2) +
          Real.pi * ‖emb2 p.1.1‖ ^ 2 * u * Real.exp (-((l + (p.2 : ℝ) * L) / 2)))) : ℝ) : ℂ)) := by
    intro p
    refine continuous_const.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp ?_))
    refine Continuous.neg (Continuous.add ?_ ?_)
    · exact continuous_const.mul (Real.continuous_exp.comp ((continuous_id.add continuous_const).div_const 2))
    · exact continuous_const.mul (Real.continuous_exp.comp ((continuous_id.add continuous_const).div_const 2).neg)
  have htsum_int :
      (∫ l in Set.Ioc (0 : ℝ) L, ∑' p : {x : Cyc5 // IsPrimary x} × ℤ, hecke_charEval χ p.1.1 *
        ((Real.exp (-(Real.pi * ‖emb1 p.1.1‖ ^ 2 * u * Real.exp ((l + (p.2 : ℝ) * L) / 2) +
          Real.pi * ‖emb2 p.1.1‖ ^ 2 * u * Real.exp (-((l + (p.2 : ℝ) * L) / 2)))) : ℝ) : ℂ)) =
      ∑' p : {x : Cyc5 // IsPrimary x} × ℤ,
        ∫ l in Set.Ioc (0 : ℝ) L, hecke_charEval χ p.1.1 *
          ((Real.exp (-(Real.pi * ‖emb1 p.1.1‖ ^ 2 * u * Real.exp ((l + (p.2 : ℝ) * L) / 2) +
            Real.pi * ‖emb2 p.1.1‖ ^ 2 * u * Real.exp (-((l + (p.2 : ℝ) * L) / 2)))) : ℝ) : ℂ) := by
    refine integral_tsum (fun p => (hcont_p p).aestronglyMeasurable) ?_
    have hle : ∀ p : {x : Cyc5 // IsPrimary x} × ℤ,
          (∫⁻ l in Set.Ioc (0 : ℝ) L, ‖hecke_charEval χ p.1.1 *
            ((Real.exp (-(Real.pi * ‖emb1 p.1.1‖ ^ 2 * u * Real.exp ((l + (p.2 : ℝ) * L) / 2) +
              Real.pi * ‖emb2 p.1.1‖ ^ 2 * u * Real.exp (-((l + (p.2 : ℝ) * L) / 2)))) : ℝ) : ℂ)‖ₑ) ≤
          ENNReal.ofReal (L * Real.exp (-(Real.pi * (u / phi ^ 2) *
            (‖emb1 (phiZpow p.2 * p.1.1)‖ ^ 2 + ‖emb2 (phiZpow p.2 * p.1.1)‖ ^ 2)))) := by
        intro p
        calc _ ≤ ∫⁻ _l in Set.Ioc (0 : ℝ) L,
              ENNReal.ofReal (Real.exp (-(Real.pi * (u / phi ^ 2) *
                (‖emb1 (phiZpow p.2 * p.1.1)‖ ^ 2 + ‖emb2 (phiZpow p.2 * p.1.1)‖ ^ 2)))) := by
              refine setLIntegral_mono_ae (by simp) (Eventually.of_forall fun l hl => ?_)
              rw [← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal (hpt_bd p l hl)
          _ = ENNReal.ofReal (Real.exp (-(Real.pi * (u / phi ^ 2) *
                (‖emb1 (phiZpow p.2 * p.1.1)‖ ^ 2 + ‖emb2 (phiZpow p.2 * p.1.1)‖ ^ 2)))) *
                volume (Set.Ioc (0 : ℝ) L) := setLIntegral_const _ _
          _ = ENNReal.ofReal (L * Real.exp (-(Real.pi * (u / phi ^ 2) *
                (‖emb1 (phiZpow p.2 * p.1.1)‖ ^ 2 + ‖emb2 (phiZpow p.2 * p.1.1)‖ ^ 2)))) := by
              rw [Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
    have hfin : (∑' p : {x : Cyc5 // IsPrimary x} × ℤ,
        ENNReal.ofReal (L * Real.exp (-(Real.pi * (u / phi ^ 2) *
          (‖emb1 (phiZpow p.2 * p.1.1)‖ ^ 2 + ‖emb2 (phiZpow p.2 * p.1.1)‖ ^ 2))))) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hsum_dom.mul_left L)]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hfin (tsum_le_tsum hle)
  rw [htsum_int]
  -- Split ∑' (x, k) into ∑' x, ∑' k and unfold k via theta_integral_real_eq_tsum_Ioc
  have hsum_pair : Summable (fun p : {x : Cyc5 // IsPrimary x} × ℤ =>
      ∫ l in Set.Ioc (0 : ℝ) L, hecke_charEval χ p.1.1 *
        ((Real.exp (-(Real.pi * ‖emb1 p.1.1‖ ^ 2 * u * Real.exp ((l + (p.2 : ℝ) * L) / 2) +
          Real.pi * ‖emb2 p.1.1‖ ^ 2 * u * Real.exp (-((l + (p.2 : ℝ) * L) / 2)))) : ℝ) : ℂ)) := by
    refine Summable.of_norm_bounded (hsum_dom.mul_left L) fun p => ?_
    calc ‖∫ l in Set.Ioc (0 : ℝ) L, _‖
        ≤ ∫ l in Set.Ioc (0 : ℝ) L, ‖hecke_charEval χ p.1.1 * _‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _l in Set.Ioc (0 : ℝ) L, Real.exp (-(Real.pi * (u / phi ^ 2) *
            (‖emb1 (phiZpow p.2 * p.1.1)‖ ^ 2 + ‖emb2 (phiZpow p.2 * p.1.1)‖ ^ 2))) := by
          refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Ioc (hpt_bd p)
          exact (hcont_p p).norm.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      _ = L * Real.exp (-(Real.pi * (u / phi ^ 2) *
            (‖emb1 (phiZpow p.2 * p.1.1)‖ ^ 2 + ‖emb2 (phiZpow p.2 * p.1.1)‖ ^ 2))) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hL.le,
            smul_eq_mul]
  rw [hsum_pair.tsum_prod' (fun x => hsum_pair.comp_injective (fun _ _ h => congrArg Prod.snd h))]
  refine tsum_congr fun x => ?_
  have hpull : ∀ k : ℤ,
      (∫ l in Set.Ioc (0 : ℝ) L, hecke_charEval χ x.1 *
        ((Real.exp (-(Real.pi * ‖emb1 x.1‖ ^ 2 * u * Real.exp ((l + (k : ℝ) * L) / 2) +
          Real.pi * ‖emb2 x.1‖ ^ 2 * u * Real.exp (-((l + (k : ℝ) * L) / 2)))) : ℝ) : ℂ)) =
      hecke_charEval χ x.1 *
        (((∫ l in Set.Ioc (0 : ℝ) L, Real.exp (-(Real.pi * ‖emb1 x.1‖ ^ 2 * u *
          Real.exp ((l + (k : ℝ) * L) / 2) +
          Real.pi * ‖emb2 x.1‖ ^ 2 * u * Real.exp (-((l + (k : ℝ) * L) / 2))))) : ℝ) : ℂ) := fun k => by
    rw [integral_const_mul]
    congr 1
    exact integral_ofReal
  simp_rw [hpull, tsum_mul_left, ← Complex.ofReal_tsum]
  have ha1 : 0 < Real.pi * ‖emb1 x.1‖ ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos (norm_pos_iff.mpr (emb1_ne_zero x.2.1)))
  have ha2 : 0 < Real.pi * ‖emb2 x.1‖ ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos (norm_pos_iff.mpr (emb2_ne_zero x.2.1)))
  have hunf := theta_integral_real_eq_tsum_Ioc hL (theta_inner_l_eq ha1 ha2 hu).1
  rw [hunf]

set_option maxHeartbeats 400000 in
/-- **Mellin Transform Representation of `hecke_LSeries q χ 0 0 0` on `Re(s) > 1`**:
For unit-trivial `χ` and `Re(s) > 1`,
`∫_{u > 0} (∫_{l ∈ (0, 4 log φ]} (Θ(q, χ; u e^(l/2), u e^(-l/2)) - χ(0)) dl) u^(2s - 1) du = 10 * π^(-2s) * Γ(s)^2 * L(s, χ)`. -/
theorem theta_mellin_eq_LSeries (q : ℕ) [NeZero q] (χ : hecke_Char q)
    (hunit : ∀ u : Cyc5, IsUnit u → hecke_charEval χ u = 1) {s : ℂ} (hs : 1 < s.re) :
    (∫ u in Set.Ioi (0 : ℝ),
      (∫ l in Set.Ioc (0 : ℝ) (4 * Real.log phi),
        (heckeTheta q χ (u * Real.exp (l / 2)) (u * Real.exp (-(l / 2))) - hecke_charEval χ 0)) *
      (u : ℂ) ^ (2 * s - 1)) =
    10 * (Real.pi : ℂ) ^ (-2 * s) * (Complex.Gamma s) ^ 2 * hecke_LSeries q χ 0 0 0 s := by
  have hs0 : 0 < s.re := by linarith
  have hcongr : ∀ u ∈ Set.Ioi (0 : ℝ),
      (∫ l in Set.Ioc (0 : ℝ) (4 * Real.log phi),
        (heckeTheta q χ (u * Real.exp (l / 2)) (u * Real.exp (-(l / 2))) - hecke_charEval χ 0)) *
        (u : ℂ) ^ (2 * s - 1) =
      10 * ∑' x : {x : Cyc5 // IsPrimary x}, hecke_charEval χ x.1 *
        (((∫ y : ℝ, Real.exp (-(Real.pi * ‖emb1 x.1‖ ^ 2 * u * Real.exp (y / 2) +
          Real.pi * ‖emb2 x.1‖ ^ 2 * u * Real.exp (-(y / 2)))) : ℝ) : ℂ) * (u : ℂ) ^ (2 * s - 1)) := by
    intro u hu
    rw [theta_unfold_l_integral q χ hunit hu, mul_assoc, ← tsum_mul_right]
    congr 1; refine tsum_congr fun x => by ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
  -- Swap ∫_{Ioi 0} and ∑'_{x primary} via integral_tsum
  have hswap :
      (∫ u in Set.Ioi (0 : ℝ), ∑' x : {x : Cyc5 // IsPrimary x}, hecke_charEval χ x.1 *
        (((∫ y : ℝ, Real.exp (-(Real.pi * ‖emb1 x.1‖ ^ 2 * u * Real.exp (y / 2) +
          Real.pi * ‖emb2 x.1‖ ^ 2 * u * Real.exp (-(y / 2)))) : ℝ) : ℂ) * (u : ℂ) ^ (2 * s - 1))) =
      ∑' x : {x : Cyc5 // IsPrimary x},
        ∫ u in Set.Ioi (0 : ℝ), hecke_charEval χ x.1 *
          (((∫ y : ℝ, Real.exp (-(Real.pi * ‖emb1 x.1‖ ^ 2 * u * Real.exp (y / 2) +
            Real.pi * ‖emb2 x.1‖ ^ 2 * u * Real.exp (-(y / 2)))) : ℝ) : ℂ) * (u : ℂ) ^ (2 * s - 1)) := by
    refine integral_tsum (fun x => ?_) ?_
    · have ha1 : 0 < Real.pi * ‖emb1 x.1‖ ^ 2 :=
        mul_pos Real.pi_pos (sq_pos_of_pos (norm_pos_iff.mpr (emb1_ne_zero x.2.1)))
      have ha2 : 0 < Real.pi * ‖emb2 x.1‖ ^ 2 :=
        mul_pos Real.pi_pos (sq_pos_of_pos (norm_pos_iff.mpr (emb2_ne_zero x.2.1)))
      have hreal_m := (theta_mellin_single_primary ha1 ha2 hs0).1.aestronglyMeasurable
      -- Extract measurability of u ↦ ∫ y, exp(...) from hreal_m by dividing by u^(2 s.re - 1)
      have hmeas_int : AEStronglyMeasurable
          (fun u : ℝ => ∫ y : ℝ, Real.exp (-(Real.pi * ‖emb1 x.1‖ ^ 2 * u * Real.exp (y / 2) +
            Real.pi * ‖emb2 x.1‖ ^ 2 * u * Real.exp (-(y / 2)))))
          ((volume : Measure ℝ).restrict (Set.Ioi 0)) := by
        have hpow_m : AEStronglyMeasurable (fun u : ℝ => u ^ (-(2 * s.re - 1)))
            ((volume : Measure ℝ).restrict (Set.Ioi 0)) :=
          (continuousOn_id.rpow_const fun u hu => Or.inl (Set.mem_Ioi.mp hu).ne').aestronglyMeasurable
            measurableSet_Ioi
        refine (hreal_m.mul hpow_m).congr ((ae_restrict_iff' measurableSet_Ioi).mpr
          (Eventually.of_forall fun u hu => ?_))
        rw [Set.mem_Ioi] at hu
        dsimp only [Pi.mul_apply]
        rw [mul_assoc, ← Real.rpow_add hu, add_neg_cancel, Real.rpow_zero, mul_one]
      have hcpow_m : AEStronglyMeasurable (fun u : ℝ => (u : ℂ) ^ (2 * s - 1))
          ((volume : Measure ℝ).restrict (Set.Ioi 0)) :=
        (Complex.continuous_ofReal.continuousOn.cpow_const
          fun u hu => Complex.ofReal_mem_slitPlane.mpr hu).aestronglyMeasurable measurableSet_Ioi
      exact ((Complex.continuous_ofReal.comp_aestronglyMeasurable hmeas_int).mul hcpow_m).const_mul _
    · have hterm_le : ∀ x : {x : Cyc5 // IsPrimary x},
          (∫⁻ u in Set.Ioi (0 : ℝ), ‖hecke_charEval χ x.1 *
            (((∫ y : ℝ, Real.exp (-(Real.pi * ‖emb1 x.1‖ ^ 2 * u * Real.exp (y / 2) +
              Real.pi * ‖emb2 x.1‖ ^ 2 * u * Real.exp (-(y / 2)))) : ℝ) : ℂ) *
              (u : ℂ) ^ (2 * s - 1))‖ₑ) ≤
          ENNReal.ofReal ((Real.pi ^ 2) ^ (-s.re) * (Real.Gamma s.re) ^ 2 *
            (cyc5Norm x.1 : ℝ) ^ (-s.re)) := by
        intro x
        have ha1 : 0 < Real.pi * ‖emb1 x.1‖ ^ 2 :=
          mul_pos Real.pi_pos (sq_pos_of_pos (norm_pos_iff.mpr (emb1_ne_zero x.2.1)))
        have ha2 : 0 < Real.pi * ‖emb2 x.1‖ ^ 2 :=
          mul_pos Real.pi_pos (sq_pos_of_pos (norm_pos_iff.mpr (emb2_ne_zero x.2.1)))
        have hm := theta_mellin_single_primary ha1 ha2 hs0
        have hle_pt : ∀ u ∈ Set.Ioi (0 : ℝ),
            ‖hecke_charEval χ x.1 *
              (((∫ y : ℝ, Real.exp (-(Real.pi * ‖emb1 x.1‖ ^ 2 * u * Real.exp (y / 2) +
                Real.pi * ‖emb2 x.1‖ ^ 2 * u * Real.exp (-(y / 2)))) : ℝ) : ℂ) *
                (u : ℂ) ^ (2 * s - 1))‖ ≤
            (∫ y : ℝ, Real.exp (-(Real.pi * ‖emb1 x.1‖ ^ 2 * u * Real.exp (y / 2) +
              Real.pi * ‖emb2 x.1‖ ^ 2 * u * Real.exp (-(y / 2))))) * u ^ (2 * s.re - 1) := by
          intro u hu
          rw [Set.mem_Ioi] at hu
          rw [norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le),
            Complex.norm_cpow_eq_rpow_re_of_pos hu]
          have hre : (2 * s - 1).re = 2 * s.re - 1 := by simp
          rw [hre]
          calc ‖hecke_charEval χ x.1‖ * _
              ≤ 1 * _ := mul_le_mul_of_nonneg_right (hecke_norm_charEval_le_one χ x.1)
                (mul_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le) (Real.rpow_nonneg hu.le _))
            _ = _ := one_mul _
        calc _ ≤ ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal
              ((∫ y : ℝ, Real.exp (-(Real.pi * ‖emb1 x.1‖ ^ 2 * u * Real.exp (y / 2) +
                Real.pi * ‖emb2 x.1‖ ^ 2 * u * Real.exp (-(y / 2))))) * u ^ (2 * s.re - 1)) := by
              refine setLIntegral_mono_ae (hm.1.aemeasurable.ennreal_ofReal)
                (Eventually.of_forall fun u hu => ?_)
              rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hle_pt u hu)
          _ = ENNReal.ofReal (∫ u in Set.Ioi (0 : ℝ),
              (∫ y : ℝ, Real.exp (-(Real.pi * ‖emb1 x.1‖ ^ 2 * u * Real.exp (y / 2) +
                Real.pi * ‖emb2 x.1‖ ^ 2 * u * Real.exp (-(y / 2))))) * u ^ (2 * s.re - 1)) :=
              (ofReal_integral_eq_lintegral_ofReal hm.1
                ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu =>
                  mul_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le)
                    (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _)))).symm
          _ = ENNReal.ofReal ((Real.pi ^ 2) ^ (-s.re) * (Real.Gamma s.re) ^ 2 *
                (cyc5Norm x.1 : ℝ) ^ (-s.re)) := by
              rw [hm.2.1]; congr 1
              have hprod : Real.pi * ‖emb1 x.1‖ ^ 2 * (Real.pi * ‖emb2 x.1‖ ^ 2) =
                  Real.pi ^ 2 * (cyc5Norm x.1 : ℝ) := by
                rw [cyc5Norm_cast]; ring
              rw [hprod, Real.mul_rpow (sq_nonneg Real.pi) (Nat.cast_nonneg _)]; ring
      have hsum_bd : Summable (fun x : {x : Cyc5 // IsPrimary x} =>
          (Real.pi ^ 2) ^ (-s.re) * (Real.Gamma s.re) ^ 2 * (cyc5Norm x.1 : ℝ) ^ (-s.re)) :=
        (hecke_summable_primary_norm hs).mul_left _
      have hfin : (∑' x : {x : Cyc5 // IsPrimary x},
          ENNReal.ofReal ((Real.pi ^ 2) ^ (-s.re) * (Real.Gamma s.re) ^ 2 *
            (cyc5Norm x.1 : ℝ) ^ (-s.re))) ≠ ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum_bd]
        exact ENNReal.ofReal_ne_top
      exact ne_top_of_le_ne_top hfin (tsum_le_tsum hterm_le)
  rw [hswap]
  have hterm_eq : ∀ x : {x : Cyc5 // IsPrimary x},
      (∫ u in Set.Ioi (0 : ℝ), hecke_charEval χ x.1 *
        (((∫ y : ℝ, Real.exp (-(Real.pi * ‖emb1 x.1‖ ^ 2 * u * Real.exp (y / 2) +
          Real.pi * ‖emb2 x.1‖ ^ 2 * u * Real.exp (-(y / 2)))) : ℝ) : ℂ) * (u : ℂ) ^ (2 * s - 1))) =
      ((Real.pi : ℂ) ^ (-2 * s) * (Complex.Gamma s) ^ 2) *
        (hecke_grossen q χ 0 0 0 x.1 * (cyc5Norm x.1 : ℂ) ^ (-s)) := by
    intro x
    have ha1 : 0 < Real.pi * ‖emb1 x.1‖ ^ 2 :=
      mul_pos Real.pi_pos (sq_pos_of_pos (norm_pos_iff.mpr (emb1_ne_zero x.2.1)))
    have ha2 : 0 < Real.pi * ‖emb2 x.1‖ ^ 2 :=
      mul_pos Real.pi_pos (sq_pos_of_pos (norm_pos_iff.mpr (emb2_ne_zero x.2.1)))
    rw [integral_const_mul, (theta_mellin_single_primary ha1 ha2 hs0).2.2]
    have hprod : Real.pi * ‖emb1 x.1‖ ^ 2 * (Real.pi * ‖emb2 x.1‖ ^ 2) =
        Real.pi ^ 2 * (cyc5Norm x.1 : ℝ) := by
      rw [cyc5Norm_cast]; ring
    rw [hprod, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (sq_nonneg Real.pi) (Nat.cast_nonneg _),
      Complex.ofReal_natCast]
    have hpi2 : ((Real.pi ^ 2 : ℝ) : ℂ) ^ (-s) = (Real.pi : ℂ) ^ (-2 * s) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (pow_pos Real.pi_pos 2).ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'),
        ← Complex.ofReal_log (sq_nonneg Real.pi), ← Complex.ofReal_log Real.pi_pos.le,
        Real.log_pow]
      congr 1; push_cast; ring
    have hgr : hecke_grossen q χ 0 0 0 x.1 = hecke_charEval χ x.1 :=
      hecke_grossen_unit_trivial χ (hunit _ isUnit_negZeta) (hunit _ isUnit_phiUnit) x.2.1
    rw [hpi2, hgr]; ring
  simp_rw [hterm_eq, tsum_mul_left, ← hecke_LSeries_eq_tsum_primary q χ 0 0 0 hs]
  ring


end Cyc5Mitsui
