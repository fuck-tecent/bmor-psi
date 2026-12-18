import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open MeasureTheory Set

theorem Conjectures.TriangleLogSaving.B061 : (∀ (C θ σj Tj : ℝ) (M : ℕ) (NP : ℝ → ℝ),
  0 ≤ C → 0 < θ → θ < σj → σj ≤ 2 → 0 < Tj → 2 ≤ M →
  (∀ x : ℝ, 1 ≤ x → |NP x - x| ≤ C * Real.rpow x θ) →
  (∀ s : ℂ, σj ≤ s.re → MeasureTheory.IntegrableOn (fun x : ℝ => ((NP x - x : ℝ) : ℂ) * Complex.cpow (x : ℂ) (-s - 1)) (Set.Ici 1)) →
  let FP : ℂ → ℂ := fun s =>
    s + s * (s - 1) * ∫ x in Set.Ici (1 : ℝ), ((NP x - x : ℝ) : ℂ) * Complex.cpow (x : ℂ) (-s - 1)
  let FM : ℂ → ℂ := fun s =>
    s + s * (s - 1) * ∫ x in Set.Icc (1 : ℝ) (M : ℝ), ((NP x - x : ℝ) : ℂ) * Complex.cpow (x : ℂ) (-s - 1)
  FP 1 = 1 ∧
  ∀ s : ℂ, σj ≤ s.re → s.re ≤ 2 → |s.im| ≤ Tj →
    ‖FP s - FM s‖ ≤ C * ‖s * (s - 1)‖ * Real.rpow (M : ℝ) (θ - σj) / (σj - θ)) := by
  intro C θ σj Tj M NP hC _ hθ _ _ hM hNP hint FP FM
  constructor
  · simp [FP]
  intro s hs _ _
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hM0 : (0 : ℝ) < M := zero_lt_one.trans_le hM1
  let g (x : ℝ) : ℂ := ((NP x - x : ℝ) : ℂ) * Complex.cpow (x : ℂ) (-s - 1)
  have hg : IntegrableOn g (Ici 1) := hint s hs
  -- Use a disjoint partition, with the endpoint M in the finite integral.
  have split : (∫ x in Ici 1, g x) =
      (∫ x in Icc 1 (M : ℝ), g x) + ∫ x in Ioi (M : ℝ), g x := by
    rw [← Icc_union_Ioi_eq_Ici hM1]
    exact setIntegral_union (Set.disjoint_left.mpr (fun _ hx hy => hx.2.not_gt hy))
      measurableSet_Ioi (hg.mono_set Icc_subset_Ici_self) (hg.mono_set (Ioi_subset_Ici hM1))
  have err : FP s - FM s = s * (s - 1) * ∫ x in Ioi (M : ℝ), g x := by
    change (s + s * (s - 1) * ∫ x in Ici 1, g x) -
      (s + s * (s - 1) * ∫ x in Icc 1 (M : ℝ), g x) = _
    rw [split]
    ring
  -- A single integrable power controls every s in the given strip.
  have ha : θ - σj - 1 < -1 := by linarith
  have bound (x : ℝ) (hx : x ∈ Ioi (M : ℝ)) :
      ‖g x‖ ≤ C * x ^ (θ - σj - 1) := by
    have hx1 : 1 ≤ x := hM1.trans (le_of_lt hx)
    have hxp : 0 < x := zero_lt_one.trans_le hx1
    dsimp only [g]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.cpow_eq_pow,
      Complex.norm_cpow_eq_rpow_re_of_pos hxp, Complex.sub_re, Complex.neg_re, Complex.one_re]
    calc
      _ ≤ C * x ^ θ * x ^ (-s.re - 1) :=
        mul_le_mul_of_nonneg_right (hNP x hx1) (Real.rpow_nonneg hxp.le _)
      _ = C * x ^ (θ + (-s.re - 1)) := by rw [mul_assoc, Real.rpow_add hxp]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) hC
  have tail : ‖∫ x in Ioi (M : ℝ), g x‖ ≤
      C * ((M : ℝ) ^ (θ - σj) / (σj - θ)) := by
    calc
      _ ≤ ∫ x in Ioi (M : ℝ), C * x ^ (θ - σj - 1) := by
        apply norm_integral_le_of_norm_le
          ((integrableOn_Ioi_rpow_of_lt ha hM0).const_mul C)
        exact ae_restrict_of_forall_mem measurableSet_Ioi bound
      _ = _ := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt ha hM0, sub_add_cancel,
          neg_div, ← div_neg, neg_sub]
  rw [err, norm_mul, Real.rpow_eq_pow]
  exact (mul_le_mul_of_nonneg_left tail (norm_nonneg (s * (s - 1)))).trans_eq (by ring)
